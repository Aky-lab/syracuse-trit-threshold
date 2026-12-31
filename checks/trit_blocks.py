"""Exact block, omission, lattice, and source tests for relative trit errors."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb


def wave(word):
    s, w, q = 0, 0, 1
    for a in word:
        s += a
        w = (w << a) + q
        q *= 3
    return s, w


@lru_cache(None)
def compositions(n, s):
    if n == 0:
        return ((),) if s == 0 else ()
    return tuple((a,)+xs for a in range(1, s-n+2)
                 for xs in compositions(n-1, s-a))


def lattice_test(Z, V, D, B):
    points = []
    for z in range(-Z, Z+1):
        v0 = (-B*z+V) % D-V
        points.extend((z, v) for v in range(v0, V+1, D))
    assert (0, 0) in points
    if len(points) == 1:
        return 0
    u, w = min((p for p in points if p != (0, 0)),
               key=lambda p: max(abs(p[0])*V, abs(p[1])*Z))
    if abs(u)*V < abs(w)*Z:
        points = [(v, z) for z, v in points]
        u, w, Z, V = w, u, V, Z
    if u < 0:
        u, w = -u, -w
    assert u > 0 and u*V >= abs(w)*Z
    det = [u*v-w*z for z, v in points]
    assert all(x % D == 0 and abs(x) <= 2*u*V for x in det)
    code = [((line+2*u*V)//D, (z+Z)//u)
            for line, (z, v) in zip(det, points)]
    assert len(set(code)) == len(points)
    assert len(points) <= (4*u*V//D+1)*(2*Z//u+1)
    if D <= u*V:
        assert len(points)*D <= 15*Z*V
        return 1
    return 2


def check_lattice():
    counts = Counter(lattice_test(Z, V, D, B)
                     for Z in (2, 4, 9, 15, 23)
                     for V in (1, 3, 5, 11, 17)
                     for D in (3, 9, 27, 81, 243)
                     for B in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512))
    print("Lattice boxes (singleton, spaced, short vector):",
          [counts[j] for j in range(3)])


def check_blocks():
    total, same = 0, 0
    for n in range(1, 9):
        for s in range(n, 2*n+3):
            values = [wave(w) for w in compositions(n, s)]
            assert len(values) == len(set(values)) == comb(s-1, n-1)
            total += len(values)
    print("Fixed-clock words decoded:", total)
    for m, r, p in ((2, 1, 2), (4, 2, 2), (5, 1, 1), (6, 2, 0), (7, 1, 2)):
        for sm, sr, sp in ((2*m, 2*r, 2*p), (2*m+2, 2*r+1, 3*p)):
            B, C = 2**sp, 2**sr
            R = 3**(m+r)
            xs = compositions(m, sm)
            ys = compositions(p, sp)
            mid = compositions(r, sr)[0]
            cut = B*3**m*wave(mid)[1]
            for h in range(1, 4):
                D = 3**(p+h)
                data = defaultdict(list)
                for x, y in product(xs, ys):
                    U, V = wave(x)[1], wave(y)[1]
                    num = B*C*U + R*V
                    assert wave(x+mid+y) == (sm+sr+sp, num+cut)
                    key = num % (R*D)
                    for a, b in data[key]:
                        z, rem = divmod(U-a, R)
                        assert rem == 0 and (B*C*z+V-b) % D == 0
                        same += 1
                    data[key].append((U, V))
    print("Colliding pairs after a block omission:", same)
    assert same > 100


def odd_path(x, n):
    vals = []
    for _ in range(n):
        k = 3*x+1
        e = (k & -k).bit_length()-1
        x = k >> e
        vals.append(e)
    return sum(vals), x, tuple(reversed(vals))


def ceil_div(x, d):
    return -((-x)//d)


def check_translates():
    total = 0
    for a, size in ((1, 5000), (198638, 5311), (10**45+1, 3800)):
        for n in (1, 2, 4):
            cap = 2*n+3
            for h in (1, 2, 3):
                q = 3**(n+h)
                actual, exact, common = Counter(), Counter(), Counter()
                for x in range(a | 1, a+size, 2):
                    s, y, w = odd_path(x, n)
                    if s <= cap:
                        assert wave(w) == (s, (y << s)-3**n*x)
                        actual[x % (3**h), s, y] += 1
                        total += 1
                for s in range(n, cap+1):
                    for word in compositions(n, s):
                        _, w = wave(word)
                        for u in range(3**h):
                            l = (w+3**n*u)*pow(2, -s, q) % q
                            l += (l % 2 == 0)*q
                            for cnt, offset in ((exact, w), (common, 0)):
                                start = ceil_div(3**n*a+offset, 1 << s)
                                end = ceil_div(3**n*(a+size)+offset, 1 << s)
                                first = start+(l-start) % (2*q)
                                for y in range(first, end, 2*q):
                                    cnt[u, s, y] += 1
                assert actual == exact
                loss = Counter()
                for key in exact.keys() | common.keys():
                    loss[key[0]] += abs(exact[key]-common[key])
                assert max(loss.values(), default=0) <= 2*comb(cap, n)
                assert sum(loss.values()) <= 2*comb(cap, n)
                check_joint(common, a, size, cap, n, h)
    print("Integer interval paths matched, all trit classes:", total)


def check_joint(common, start, size, cap, n, h):
    """Keep the classes separate and allow incomplete shifted output periods."""
    R, q = 3**n, 3**h
    for s in range(n, cap+1):
        waves = Counter(wave(w)[1] % (R*q) for w in compositions(n, s))
        projected = Counter()
        for w, count in waves.items():
            projected[w % R] += count
        diff = [abs(q*waves[z]-projected[z % R]) for z in range(R*q)]
        left = ceil_div(R*start, 1 << s)
        right = ceil_div(R*(start+size), 1 << s)
        joint = 0
        visits = Counter()
        for y in range(left | 1, right, 2):
            tot = sum(common[u, s, y] for u in range(q))
            for u in range(q):
                z = ((y << s)-R*u) % (R*q)
                visits[z] += 1
                d = abs(q*common[u, s, y]-tot)
                assert d == diff[z]
                joint += d
        assert max(visits.values(), default=0) <= (right-left)//R+1
        assert joint <= ((right-left)//R+1)*sum(diff)


if __name__ == "__main__":
    check_lattice()
    check_blocks()
    check_translates()
