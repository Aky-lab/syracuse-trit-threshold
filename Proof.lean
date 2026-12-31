

namespace CollatzResearch
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs U : List α), xs.Nodup → (∀ x ∈ xs, x ∈ U) → xs.length ≤ U.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, U, hnodup, hsub => by
    rw [List.nodup_cons] at hnodup
    obtain ⟨hx_not, hxs_nodup⟩ := hnodup
    have hxU : x ∈ U := hsub x (by simp)
    have hsub' : ∀ y ∈ xs, y ∈ U.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hx_not (h ▸ hy)
      exact List.mem_erase_of_ne hne |>.mpr (hsub y (by simp [hy]))
    have ih := nodup_length_le_of_subset xs (U.erase x) hxs_nodup hsub'
    have hlen : (U.erase x).length = U.length - 1 := List.length_erase_of_mem hxU
    have hpos : 0 < U.length := by
      cases U with
      | nil => simp at hxU
      | cons _ _ => simp
    simp only [List.length_cons]
    omega

theorem nodup_of_getElem_inj {α : Type} :
    ∀ (xs : List α),
      (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i] ≠ xs[j]) →
      xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons]
    constructor
    · intro hx
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hx
      have hne := h 0 (j + 1) (by simp) (by simp [hj]) (Nat.zero_lt_succ j)
      exact hne (by simpa using heq.symm)
    · apply nodup_of_getElem_inj xs
      intro i j hi hj hij
      exact h (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (Nat.add_lt_add_right hij 1)

theorem nodup_map_range {α : Type} (f : Nat → α) (M : Nat)
    (hinj : ∀ i j, i < M → j < M → f i = f j → i = j) :
    ((List.range M).map f).Nodup := by
  apply nodup_of_getElem_inj
  intro i j hi hj hij heq
  have hlen : ((List.range M).map f).length = M := by simp
  have hiM : i < M := by omega
  have hjM : j < M := by omega
  simp only [List.getElem_map, List.getElem_range] at heq
  have := hinj i j hiM hjM heq
  omega


/-- Letters are in reverse order, stored one below their positive values. -/
def tritBlockClock : List Nat → Nat
  | [] => 0
  | a::xs => (a+1)+tritBlockClock xs

def tritBlockWave : List Nat → Nat
  | [] => 0
  | a::xs => 2^(a+1)*tritBlockWave xs+3^xs.length

theorem trit_block_concatenate (xs ys : List Nat) :
    tritBlockWave (ys++xs) =
      2^tritBlockClock ys * tritBlockWave xs + 3^xs.length * tritBlockWave ys := by
  induction ys with
  | nil => simp [tritBlockWave,tritBlockClock]
  | cons a ys ih =>
    rw [List.cons_append,tritBlockWave,List.length_append,ih,tritBlockClock,
        tritBlockWave,Nat.pow_add,Nat.pow_add]
    grind only

private theorem trit_wave_odd (xs : List Nat) (ne : xs≠[]) :
    tritBlockWave xs%2=1 := by
  have po (k : Nat) : 3^k%2=1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ]; omega
  cases xs with
  | nil => contradiction
  | cons a xs =>
    rw [tritBlockWave,Nat.pow_succ',Nat.mul_assoc]
    have := po xs.length
    omega

private theorem trit_clock_unique (a b u v : Nat) (ou : u%2=1) (ov : v%2=1)
    (eq : 2^a*u=2^b*v) : a=b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at eq; omega
  | succ a ih =>
    cases b with
    | zero => rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at eq; omega
    | succ b =>
      rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at eq
      exact congrArg Nat.succ (ih b (by omega))

theorem trit_block_decode (xs ys : List Nat) (len : xs.length=ys.length)
    (clock : tritBlockClock xs=tritBlockClock ys)
    (wave : tritBlockWave xs=tritBlockWave ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => simpa using len.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [tritBlockClock,tritBlockClock] at clock
      rw [tritBlockWave,tritBlockWave,len] at wave
      have prod := Nat.add_right_cancel wave
      by_cases nx : xs=[]
      · subst xs
        have ny : ys=[] := by simpa using len.symm
        subst ys
        rw [show a=b by omega]
      have ny : ys≠[] := by
        intro e
        apply nx
        rw [e] at len
        simpa using len
      have k := trit_clock_unique _ _ _ _ (trit_wave_odd _ nx) (trit_wave_odd _ ny) prod
      have eq : a=b := by omega
      subst b
      exact congrArg (List.cons a) (ih ys len (by omega)
        (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) prod))

/-- After omitting the middle block, two representations in one cell
give a lattice point. The coprimality input is expressed by Bezout. -/
theorem trit_block_collision (B C R D U V f g : Int) (pos : R≠0)
    (bez : f*(B*C)+g*R=1)
    (same : R*D ∣ B*C*U+R*V) : ∃ z, U=R*z ∧ D ∣ B*C*z+V := by
  obtain ⟨t,eq⟩ := same
  have mul := congrArg (fun x : Int => x*U) bez
  have main := congrArg (fun x : Int => f*x) eq
  have first : U=R*(f*(D*t-V)+g*U) := by grind only
  generalize he : f*(D*t-V)+g*U=z at first
  refine ⟨z,first,t,?_⟩
  rw [first] at eq
  apply Int.eq_of_mul_eq_mul_left pos
  grind only

theorem trit_block_determinant (B D z v u w : Int)
    (a : D ∣ B*z+v) (b : D ∣ B*u+w) : D ∣ u*v-w*z := by
  obtain ⟨i,ei⟩ := a
  obtain ⟨j,ej⟩ := b
  refine ⟨u*i-j*z,?_⟩
  have x := congrArg (fun t : Int => u*t) ei
  have y := congrArg (fun t : Int => t*z) ej
  grind only


private theorem trit_bin_gap (x y b : Nat) (bp : 0<b) (e : x/b=y/b) :
    x<y+b := by
  have xa := (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self (x/b))
  rw [e,Nat.succ_mul] at xa
  have low := Nat.div_mul_le_self y b
  omega

/-- Count by determinant lines. The shifted line coordinate is a
common residue modulo D. In each line the shifted major coordinate
has spacing U by shortest-vector minimality. -/
theorem trit_lattice_count (N D U Z V : Nat) (line pos : Nat → Nat)
    (dp : 0<D) (up : 0<U) (inside : U≤Z) (room : D≤U*V)
    (cap : ∀ i<N, line i≤4*U*V ∧ pos i≤2*Z)
    (res : ∀ i<N, ∀ j<N, (D:Int) ∣ (line i:Int)-line j)
    (sep : ∀ i<N, ∀ j<N, i<j → line i=line j →
      pos i+U≤pos j ∨ pos j+U≤pos i) : N*D≤15*Z*V := by
  let L := 4*U*V/D+1
  let P := 2*Z/U+1
  let f (i : Nat) := (line i/D)*P+pos i/U
  have size (i : Nat) (hi : i<N) : line i/D<L ∧ pos i/U<P := by
    obtain ⟨hl,hp⟩ := cap i hi
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hl),
           Nat.lt_succ_of_le (Nat.div_le_div_right hp)⟩
  have inj (i j : Nat) (hi : i<N) (hj : j<N) (eq : f i=f j) : i=j := by
    have low (a b : Nat) (ha : a<N) (e : f a=f b) : line b/D ≤ line a/D := by
      apply Classical.byContradiction
      intro ng
      have mul := Nat.mul_le_mul_right P (show line a/D+1≤line b/D by omega)
      rw [Nat.add_mul,Nat.one_mul] at mul
      have := (size a ha).2
      unfold f at e
      exact (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left this (line a/D*P))
          (Nat.le_trans mul (Nat.le_add_right _ (pos b/U))))) (Nat.le_of_eq e.symm)
    have same := Nat.le_antisymm (low j i hj eq.symm) (low i j hi eq)
    have l1 := trit_bin_gap _ _ _ dp same
    have l2 := trit_bin_gap _ _ _ dp same.symm
    obtain ⟨k,hk⟩ := res i hi j hj
    have full : line i=line j := by
      by_cases nk : k=0
      · rw [nk,Int.mul_zero] at hk; omega
      rcases Int.lt_or_gt_of_ne nk with neg|posk
      · have := Int.mul_le_mul_of_nonneg_left (show k≤ -1 by omega)
            (show 0≤(D:Int) by omega)
        omega
      · have := Int.mul_le_mul_of_nonneg_left (show 1≤k by omega)
            (show 0≤(D:Int) by omega)
        omega
    unfold f at eq
    rw [same] at eq
    have peq := Nat.add_left_cancel eq
    have := trit_bin_gap _ _ _ up peq
    have := trit_bin_gap _ _ _ up peq.symm
    by_cases small : i<j
    · have := sep i hi j hj small full
      omega
    by_cases large : j<i
    · have := sep j hj i hi large full.symm
      omega
    omega
  have nodup := nodup_map_range f N inj
  have within : ∀ x∈(List.range N).map f, x∈List.range (L*P) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,b⟩ := size i (List.mem_range.mp hi)
    have mul := Nat.mul_le_mul_right P a
    rw [Nat.succ_mul] at mul
    apply List.mem_range.mpr
    unfold f
    omega
  have count := nodup_length_le_of_subset _ _ nodup within
  rw [List.length_map,List.length_range,List.length_range] at count
  have left : L*D≤5*U*V := by
    unfold L
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self (4*U*V) D
    grind only
  have right : P*U≤3*Z := by
    unfold P
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self (2*Z) U
    omega
  have estimate := Nat.mul_le_mul left right
  have scale := Nat.mul_le_mul_right (D*U) count
  apply Nat.le_of_mul_le_mul_right _ up
  grind only


private theorem trit_small_dvd (R z : Int) (pos : 0<R) (div : R∣z)
    (lo : -R<z) (hi : z<R) : z=0 := by
  obtain ⟨k,rfl⟩ := div
  rcases Int.lt_trichotomy k 0 with neg|eq|gt
  · have := Int.mul_le_mul_of_nonneg_left (show k≤ -1 by omega) (Int.le_of_lt pos)
    omega
  · rw [eq,Int.mul_zero]
  · have := Int.mul_le_mul_of_nonneg_left (show 1≤k by omega) (Int.le_of_lt pos)
    omega

/-- After permuting the input classes by the inverse halving factor,
one strip of R consecutive outputs times q classes covers R*q residues. -/
theorem trit_strip_injective (R q y z a b : Int) (rp : 0<R) (qp : 0<q)
    (lt : -R < y-z ∧ y-z < R)
    (aa : 0≤a ∧ a<q) (bb : 0≤b ∧ b<q)
    (same : R*q ∣ (y-R*a)-(z-R*b)) : y=z ∧ a=b := by
  obtain ⟨k,h⟩ := same
  have dz : R ∣ y-z := ⟨q*k+a-b, by grind only⟩
  have equal := trit_small_dvd R _ rp dz lt.1 lt.2
  have da : q ∣ b-a := by
    refine ⟨k, Int.eq_of_mul_eq_mul_left (show R≠0 by omega) ?_⟩
    grind only
  have := trit_small_dvd q _ qp da (by omega) (by omega)
  omega

/-- In a translated interval, count how often any one wave residue
can occur when all input classes are kept simultaneously. -/
theorem trit_strip_count (R q N length : Nat) (base : Int)
    (offset label : Nat → Nat) (rp : 0<R) (qp : 0<q)
    (inside : ∀ i<N, offset i<length ∧ label i<q)
    (same : ∀ i<N, ∀ j<N, (R:Int)*q ∣
        (base+offset i-(R:Int)*label i)-(base+offset j-(R:Int)*label j))
    (distinct : ∀ i<N, ∀ j<N, offset i=offset j → label i=label j → i=j) :
    N≤length/R+1 := by
  let f (i : Nat) := offset i/R
  have inj (i j : Nat) (hi : i<N) (hj : j<N) (eq : f i=f j) : i=j := by
    have := trit_bin_gap _ _ _ rp eq
    have := trit_bin_gap _ _ _ rp eq.symm
    obtain ⟨_,li⟩ := inside i hi
    obtain ⟨_,lj⟩ := inside j hj
    have both := trit_strip_injective R q (base+offset i) (base+offset j)
      (label i) (label j) (by omega) (by omega) (by omega) (by omega)
      (by omega) (same i hi j hj)
    exact distinct i hi j hj (by omega) (by omega)
  have nodup := nodup_map_range f N inj
  have within : ∀ x∈(List.range N).map f, x∈List.range (length/R+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have small := (inside i (List.mem_range.mp hi)).1
    exact List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt small)))
  have count := nodup_length_le_of_subset _ _ nodup within
  simpa only [List.length_map,List.length_range] using count

end CollatzResearch

#print axioms CollatzResearch.trit_block_concatenate
#print axioms CollatzResearch.trit_block_decode
#print axioms CollatzResearch.trit_block_collision
#print axioms CollatzResearch.trit_block_determinant
#print axioms CollatzResearch.trit_lattice_count
#print axioms CollatzResearch.trit_strip_injective
#print axioms CollatzResearch.trit_strip_count
