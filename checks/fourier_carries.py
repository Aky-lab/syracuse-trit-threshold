"""Exact controls for fourier carries. No dependency outside Python."""

from collections import Counter
from itertools import product
from math import comb
from random import Random


def v2(x):
    assert x
    return (abs(x) & -abs(x)).bit_length()-1


def center(x, q):
    assert q % 2 == 1
    return (x + q//2) % q - q//2


def walk(n, xi, rows):
    """The first pair uses the shift 2^-2 for its swap phase."""
    assert n > 2*len(rows) and xi % 3
    q = 3**n
    x = center(xi * pow(4, -1, q), q)
    out = [(x, q, 0, 0)]
    clock = 0
    for h in rows:
        s = v2(x)
        assert h >= 2
        q //= 9
        clock += h
        y = center(xi * pow(2, -clock-2, q), q)
        c, rem = divmod((y << h)-x, q)
        assert rem == 0 and abs(c) <= 1 << (h+1)
        if c and h <= s:
            assert 100*abs(x) > 9*q
        if h > s:
            assert v2(c) == s
            if (h == max(2, s+1)) and 100*abs(x) <= 9*q:
                assert 100*abs(y) > q
        if not c:
            assert x == (y << h)
        out.append((y, q, clock, c))
        x = y
    return out


def segment(w, a, b):
    x, q, start, _ = w[a]
    y, r, end, _ = w[b]
    assert q == 9**(b-a)*r
    c = sum((w[i+1][3] << (w[i][2]-start)) * 9**(b-i-1)
            for i in range(a, b))
    assert y << (end-start) == x + c*r
    if end-start > v2(x):
        assert v2(c) == v2(x)
    return c


def compressed(w, gap):
    jumps = [i for i in range(len(w)-1) if w[i+1][3]]
    groups = []
    for i in jumps:
        if not groups or i-groups[-1][-1] > gap:
            groups.append([i])
        else:
            groups[-1].append(i)
    # Discard the first group and any group beginning at a wrap.
    # The proof ensures that later groups begin at overshoots.
    a = 0
    lastbad = -1
    for k, g in enumerate(groups):
        u = g[0]
        if w[u+1][2]-w[u][2] <= v2(w[u][0]):
            lastbad = k
    if groups:
        a = groups[max(lastbad, 0)][-1]+1
    terms = [w[a][0]]
    d = w[-1][2]-w[a][2]
    for g in groups[max(lastbad, 0)+1:]:
        u, b = g[0], g[-1]+1
        c = segment(w, u, b)
        terms.append((c*w[b][1]) << (w[u][2]-w[a][2]))
    assert sum(terms) == w[-1][0] << d
    assert all(v2(h) < d for h in terms[1:])
    assert len(set(map(v2, terms[1:]))) == len(terms)-1
    if len(terms) <= 9:
        sums = [0]
        for x in terms:
            add = [z+x for z in sums]
            assert 0 not in add
            sums.extend(add)
    return (len(groups), len(terms)-1, int(lastbad >= 0))


def exit_test(w, a, M):
    x, Q, start, _ = w[a]
    s = v2(x)
    t = a
    while t < len(w)-1 and w[t+1][2]-start <= s:
        if w[t+1][3]:
            return None
        t += 1
    t += 1
    if t+M >= len(w):
        return None
    d = w[t][2]-start-s
    v = x >> s
    c = w[t][3] >> v2(w[t-1][0])
    assert d > 0 and v % 2 == c % 2 == 1
    assert abs(c) <= 1 << (d+2)
    assert w[t][0] << d == v+c*w[t][1]
    D = w[t+M][2]-w[t][2]
    W = segment(w, t, t+M)
    code = c*9**M+(W << d)
    lhs = v*9**(t-a+M)+Q*code
    assert lhs == (9**(t-a+M)*w[t+M][0]) << (d+D)
    assert lhs % (1 << (2*M)) == 0
    return (v, Q, code, t-a)


def deterministic_checks():
    rng = Random(672914)
    stats = Counter()
    for _ in range(2500):
        n = rng.randrange(68, 109)
        xi = rng.randrange(1, 3**n)
        if xi % 3 == 0:
            xi -= 1
        if rng.randrange(2):
            # Force an exact run, with varying widths and signs.
            xi = (2*rng.randrange(1, 100)*3+1) << rng.randrange(10, 70)
            xi *= rng.choice((-1, 1))
        rows = [rng.randrange(2, 8) for _ in range(31)]
        w = walk(n, xi, rows)
        segment(w, 0, len(rows))
        for gap in (1, 2, 4):
            groups, retained, wrap = compressed(w, gap)
            stats["groups"] += groups
            stats["retained"] += retained
            stats["wrap controls"] += wrap
        for a in range(20):
            for m in (2, 4, 6):
                result = exit_test(w, a, m)
                if result:
                    v, Q, code, t = result
                    period = 1 << (2*m-3)
                    for shift in (-1, 1, period, 2*period):
                        valid = (v*pow(9, t+shift+m, 1 << (2*m))+Q*code) % (1 << (2*m)) == 0
                        assert valid == (shift % period == 0)
                    stats["exits"] += 1
    print("Centered walks, 2500 samples with 31 rows:", dict(stats))


def probability_checks():
    for s in range(17):
        tick = Counter()
        for bits in product((0, 1), repeat=s):
            completed = 0
            singles = 0
            for b in bits:
                if b:
                    singles += 1
                    if singles == 2:
                        completed += 1
                        singles = 0
            tick[completed+1] += 1
        assert tick == Counter({j+1: comb(s, 2*j)+comb(s, 2*j+1)
                                for j in range(s//2+1)})
    print("Exit time equals 1+floor(Bin(s,1/2)/2) on every fair tape through s=16")
    for s in (100, 500, 3000):
        counts = [comb(s, 2*j)+comb(s, 2*j+1) for j in range(s//2+1)]
        for m in range(2, 9):
            b = 1 << (2*m-3)
            residues = [sum(counts[j::b]) for j in range(b)]
            assert sum(residues) == 1 << s
            assert b*max(residues) <= (1 << s)+2*b*max(counts)
    print("Exit residue masses checked at s=100,500,3000 and 2<=M<=8")


def swap_checks():
    for n in range(2, 13):
        q = 3**n
        for j in range(n//2):
            for h in range(2*j, 6*j+3):
                x = (3**(2*j) * pow(2, -h-1, q)) % q
                y = (3**(2*j) * pow(2, -h-2, q)) % q
                # Pair (1,2) versus (2,1) leaves its second contribution fixed.
                assert (x-y) % q == y
    print("Checked the phase of pair swaps at every position through n=12")


if __name__ == "__main__":
    swap_checks()
    probability_checks()
    deterministic_checks()
