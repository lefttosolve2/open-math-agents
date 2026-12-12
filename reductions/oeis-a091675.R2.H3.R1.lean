import OMAReductions.R_oeis_a091675_R2

/-!
## Two possible shapes of a first collision

This extends the first-visit certificate in the parent reduction. We
compare the two ordinary predecessors of a first collision, which need
not occur at equal times. Both have reached length at least 2046, they
are distinct multiples of five and have the same nonzero residue mod 3.

For equal lengths, equality of all the raw mirror sums is necessary, even
before base-four carries. For different lengths, the shorter word has
outer sum five and the longer starts in one and ends in zero. The two
interior reverse-add values differ by exactly a power of four plus one.

Lists of digits below are in least-significant-first order.
-/


-- Reduction oeis-a091675.R2.H3.R1 of step oeis-a091675.R2.H3
-- Credit: @vovakirdan

namespace OMA.R_oeis_a091675_R2_H3_R1

open OMA.S_oeis_a091675 OMA.R_oeis_a091675_R2
open scoped Classical

/-- Equal-length obstruction on actual trajectories. -/
def H1 : Prop :=
  ∀ a ∈ terms, ∀ b ∈ terms, a ≠ b →
    ∀ i j : ℕ, 4328 ≤ i → 4328 ≤ j →
    let x := R^[i] a
    let y := R^[j] b
    x ≠ y → x%5 = 0 → y%5 = 0 → x%3 ≠ 0 → x%3 = y%3 →
    let u := Nat.digits 4 x
    let v := Nat.digits 4 y
    2046 ≤ u.length → u.length = v.length →
    List.zipWith (· + ·) u u.reverse ≠ List.zipWith (· + ·) v v.reverse

/-- Unequal lengths: fixed boundary digits and an interior difference. -/
def H2 : Prop :=
  ∀ a ∈ terms, ∀ b ∈ terms, a ≠ b →
    ∀ i j : ℕ, 4328 ≤ i → 4328 ≤ j →
    let x := R^[i] a
    let y := R^[j] b
    x%5 = 0 → y%5 = 0 → x%3 ≠ 0 → x%3 = y%3 →
    ∀ (c e : ℕ) (u v : List ℕ), c + e = 5 →
      Nat.digits 4 x = c :: (u ++ [e]) → Nat.digits 4 y = 0 :: (v ++ [1]) →
      2044 ≤ u.length → v.length = u.length + 1 →
      Nat.ofDigits 4 v + Nat.ofDigits 4 v.reverse ≠
        Nat.ofDigits 4 u + Nat.ofDigits 4 u.reverse + 4^u.length + 1

lemma end_digits (a b : ℕ) (u : List ℕ) :
    (a :: (u ++ [b])).reverse = b :: (u.reverse ++ [a]) := by
  rw [List.reverse_cons,List.reverse_append,List.reverse_singleton]
  rfl

lemma outside_sum (a b : ℕ) (u : List ℕ) :
    Nat.ofDigits 4 (a :: (u ++ [b])) + Nat.ofDigits 4 (a :: (u ++ [b])).reverse =
      (a+b)+4*(4^u.length*(a+b)+(Nat.ofDigits 4 u+Nat.ofDigits 4 u.reverse)) := by
  rw [end_digits,Nat.ofDigits_cons,Nat.ofDigits_cons,Nat.ofDigits_append,
      Nat.ofDigits_append,List.length_reverse,Nat.ofDigits_singleton,Nat.ofDigits_singleton]
  ring

lemma inner_small (u : List ℕ) (h : ∀ a ∈ u, a < 4) :
    Nat.ofDigits 4 u + Nat.ofDigits 4 u.reverse < 2 * 4^u.length := by
  have a := Nat.ofDigits_lt_base_pow_length (l:=u) (by decide : 1 < 4) h
  have b := Nat.ofDigits_lt_base_pow_length (l:=u.reverse) (by decide : 1 < 4)
    (fun t ht => h t (List.mem_reverse.mp ht))
  rw [List.length_reverse] at b
  omega

lemma strip_ends (a b u v M : ℕ) (hu : u < 2*M) (hv : v < 2*M)
    (e : a+4*(M*a+u) = b+4*(M*b+v)) : a = b ∧ u = v := by
  have ne : a = b := by
    rcases lt_trichotomy a b with h|h|h
    · have h4 : a+4 ≤ b := by omega
      nlinarith only [Nat.mul_le_mul_left M h4,hu,e]
    · exact h
    · have h4 : b+4 ≤ a := by omega
      nlinarith only [Nat.mul_le_mul_left M h4,hv,e]
  subst b
  exact ⟨rfl,by omega⟩

/-- Although the raw digit sums can be as large as six, their symmetric
word is unique. The end difference has to be a multiple of four while
the entire interior can absorb strictly less than two leading units. -/
theorem symmetric_unique (u v : List ℕ) (hu : ∀ a ∈ u, a < 4) (hv : ∀ a ∈ v, a < 4)
    (hl : u.length = v.length)
    (eq : Nat.ofDigits 4 u + Nat.ofDigits 4 u.reverse =
      Nat.ofDigits 4 v + Nat.ofDigits 4 v.reverse) :
    List.zipWith (· + ·) u u.reverse = List.zipWith (· + ·) v v.reverse := by
  induction u using List.bidirectionalRec generalizing v with
  | nil =>
    have : v = [] := List.length_eq_zero_iff.mp hl.symm
    rw [this]
  | singleton a =>
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hl.symm
    simp at eq ⊢
    omega
  | cons_append a u b ih =>
    cases v with
    | nil => simp at hl
    | cons c v =>
      rcases List.eq_nil_or_concat v with h|⟨w,d,h⟩
      · simp [h] at hl
      rw [h,List.concat_eq_append] at hl eq hv ⊢
      simp only [List.length_cons,List.length_append] at hl
      have hw : u.length = w.length := by omega
      have iu : ∀ t ∈ u, t < 4 := fun t ht => hu t (by simp [ht])
      have iw : ∀ t ∈ w, t < 4 := fun t ht => hv t (by simp [ht])
      rw [outside_sum,outside_sum,hw] at eq
      have low := inner_small u iu
      rw [hw] at low
      obtain ⟨sum,core⟩ := strip_ends _ _ _ _ _ low (inner_small w iw) eq
      have same := ih w iu iw hw core
      rw [end_digits,end_digits,List.zipWith_cons_cons,List.zipWith_cons_cons,
        List.zipWith_append (show u.length = u.reverse.length by simp),
        List.zipWith_append (show w.length = w.reverse.length by simp),same,sum,
        List.zipWith_cons_cons,List.zipWith_cons_cons,show b+a = d+c by omega]

lemma raw_sums {x y : ℕ} (h : (Nat.digits 4 x).length = (Nat.digits 4 y).length)
    (e : R x = R y) :
    List.zipWith (· + ·) (Nat.digits 4 x) (Nat.digits 4 x).reverse =
    List.zipWith (· + ·) (Nat.digits 4 y) (Nat.digits 4 y).reverse := by
  apply symmetric_unique _ _ (fun _ hm => Nat.digits_lt_base (by decide) hm)
    (fun _ hm => Nat.digits_lt_base (by decide) hm) h
  rw [Nat.ofDigits_digits,Nat.ofDigits_digits]
  exact e


lemma decompose {x d : ℕ} (h : (Nat.digits 4 x).length = d+2) :
    ∃ (a b : ℕ) (u : List ℕ), Nat.digits 4 x = a :: (u ++ [b]) ∧ u.length = d ∧
      0 < b ∧ a+b ≤ 6 ∧
      Nat.ofDigits 4 u + Nat.ofDigits 4 u.reverse + 1 < 2 * 4^d ∧
      R x = (a+b)+4*(4^d*(a+b)+(Nat.ofDigits 4 u+Nat.ofDigits 4 u.reverse)) := by
  obtain ⟨a,l,hx⟩ := List.exists_cons_of_ne_nil (show Nat.digits 4 x ≠ [] by
    intro he; simp [he] at h)
  rcases List.eq_nil_or_concat l with hl|⟨u,b,hl⟩
  · simp [hx,hl] at h
  rw [hl,List.concat_eq_append] at hx
  have lu : u.length = d := by simp [hx] at h; omega
  have good (t : ℕ) (ht : t ∈ u) : t < 4 :=
    Nat.digits_lt_base (m:=x) (by decide : 1 < 4) (by simp [hx,ht])
  have ha := Nat.digits_lt_base (m:=x) (by decide : 1 < 4) (show a ∈ _ by simp [hx])
  have hb := Nat.digits_lt_base (m:=x) (by decide : 1 < 4) (show b ∈ _ by simp [hx])
  have bp : 0 < b := by
    by_contra! hz
    have low : 4^(d+1) ≤ x := (Nat.lt_digits_length_iff (by decide : 1 < 4) x).mp (by omega)
    have val := Nat.ofDigits_digits 4 x
    rw [hx,Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_singleton,show b=0 by omega] at val
    have hi := Nat.ofDigits_lt_base_pow_length (l:=u) (by decide : 1 < 4) good
    rw [lu] at hi
    rw [pow_succ] at low
    simp only [mul_zero,add_zero] at val
    omega
  refine ⟨a,b,u,hx,lu,bp,by omega,?_,?_⟩
  · have s := Nat.ofDigits_lt_base_pow_length (l:=u) (by decide : 1 < 4) good
    have t := Nat.ofDigits_lt_base_pow_length (l:=u.reverse) (by decide : 1 < 4)
      (fun z hz => good z (List.mem_reverse.mp hz))
    rw [List.length_reverse] at t
    rw [lu] at s t
    omega
  have eq := outside_sum a b u
  rw [← hx,Nat.ofDigits_digits,lu] at eq
  exact eq

lemma adjacent_arithmetic (M A B u v : ℕ) (hm : 0 < M) (ha : A ≤ 6) (hb : 0 < B)
    (hu : u + 1 < 2*M) (e : A + 4*(M*A + u) = B + 4*(4*M*B + v)) :
    A = 5 ∧ B = 1 ∧ v = u + M + 1 := by
  have high : B = 1 := by
    by_contra! h
    have hmA := Nat.mul_le_mul_left M ha
    have hmB := Nat.mul_le_mul_left M (show 2 ≤ B by omega)
    nlinarith [show 2 ≤ B by omega, Nat.zero_le v]
  subst B
  have low : A = 5 := by
    have choices : A = 1 ∨ A = 5 := by omega
    rcases choices with h|h
    · subst A; nlinarith
    exact h
  subst A
  exact ⟨rfl,rfl,by nlinarith⟩

theorem mixed_collision {x y d : ℕ}
    (hx : (Nat.digits 4 x).length = d+2) (hy : (Nat.digits 4 y).length = d+3)
    (e : R x = R y) :
    ∃ (a b : ℕ) (u v : List ℕ),
      Nat.digits 4 x = a :: (u ++ [b]) ∧ Nat.digits 4 y = 0 :: (v ++ [1]) ∧
      u.length = d ∧ v.length = d+1 ∧ a+b = 5 ∧
      Nat.ofDigits 4 v + Nat.ofDigits 4 v.reverse =
        Nat.ofDigits 4 u + Nat.ofDigits 4 u.reverse + 4^d + 1 := by
  obtain ⟨a,b,u,hx',lu,_,ab,hu,ex⟩ := decompose hx
  obtain ⟨c,f,v,hy',lv,hf,_,_,ey⟩ := decompose (d:=d+1) hy
  rw [ex,ey,pow_succ'] at e
  obtain ⟨s,t,w⟩ := adjacent_arithmetic _ _ _ _ _ (by positivity) ab (by omega) hu e
  rw [show c=0 by omega,show f=1 by omega] at hy'
  exact ⟨a,b,u,v,hx',hy',lu,lv,s,w⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a091675.R2.lean (via LTS Wiki)
-- Extends the parent certificate with new crossing times and residues.
set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_block_0 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 1 4 4386 58946 ∧
    P 3 4 6119 31733 ∧
    P 21 64 4454 60484 ∧
    P 22 64 4418 32940 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 1 4 4386 58946 (by decide +kernel), ?_⟩
  refine ⟨cert 3 4 6119 31733 (by decide +kernel), ?_⟩
  refine ⟨cert 21 64 4454 60484 (by decide +kernel), ?_⟩
  exact cert 22 64 4418 32940 (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_block_4 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 26 64 4532 59721 ∧
    P 29 64 4448 30510 ∧
    P 31 64 4450 6346 ∧
    P 55 64 4402 5717 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 26 64 4532 59721 (by decide +kernel), ?_⟩
  refine ⟨cert 29 64 4448 30510 (by decide +kernel), ?_⟩
  refine ⟨cert 31 64 4450 6346 (by decide +kernel), ?_⟩
  exact cert 55 64 4402 5717 (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_block_8 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 256 1024 4336 29170 ∧
    P 258 1024 4442 51211 ∧
    P 262 1024 4489 32091 ∧
    P 266 1024 4488 54350 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 256 1024 4336 29170 (by decide +kernel), ?_⟩
  refine ⟨cert 258 1024 4442 51211 (by decide +kernel), ?_⟩
  refine ⟨cert 262 1024 4489 32091 (by decide +kernel), ?_⟩
  exact cert 266 1024 4488 54350 (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_block_12 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 269 1024 4425 19600 ∧
    P 271 1024 4409 50760 ∧
    P 282 1024 4460 44704 ∧
    P 286 1024 4355 45903 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 269 1024 4425 19600 (by decide +kernel), ?_⟩
  refine ⟨cert 271 1024 4409 50760 (by decide +kernel), ?_⟩
  refine ⟨cert 282 1024 4460 44704 (by decide +kernel), ?_⟩
  exact cert 286 1024 4355 45903 (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_block_16 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 287 1024 4396 31114 ∧
    P 302 1024 4520 56915 ∧
    P 312 1024 4340 45963 ∧
    P 413 1024 4377 12091 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 287 1024 4396 31114 (by decide +kernel), ?_⟩
  refine ⟨cert 302 1024 4520 56915 (by decide +kernel), ?_⟩
  refine ⟨cert 312 1024 4340 45963 (by decide +kernel), ?_⟩
  exact cert 413 1024 4377 12091 (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_block_20 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 479 1024 4328 3029 ∧
    P 511 1024 4447 22565 ∧
    P 519 1024 4366 43867 ∧
    P 551 1024 4527 65210 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 479 1024 4328 3029 (by decide +kernel), ?_⟩
  refine ⟨cert 511 1024 4447 22565 (by decide +kernel), ?_⟩
  refine ⟨cert 519 1024 4366 43867 (by decide +kernel), ?_⟩
  exact cert 551 1024 4527 65210 (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_block_24 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 555 1024 4452 61700 ∧
    P 719 1024 4441 25193 ∧
    P 795 1024 4429 45010 ∧
    P 799 1024 4347 45992 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 555 1024 4452 61700 (by decide +kernel), ?_⟩
  refine ⟨cert 719 1024 4441 25193 (by decide +kernel), ?_⟩
  refine ⟨cert 795 1024 4429 45010 (by decide +kernel), ?_⟩
  exact cert 799 1024 4347 45992 (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_block_28 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 1026 4096 4394 32279 ∧
    P 1029 4096 4384 18456 ∧
    P 1034 4096 4384 13112 ∧
    P 1037 4096 4401 42942 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 1026 4096 4394 32279 (by decide +kernel), ?_⟩
  refine ⟨cert 1029 4096 4384 18456 (by decide +kernel), ?_⟩
  refine ⟨cert 1034 4096 4384 13112 (by decide +kernel), ?_⟩
  exact cert 1037 4096 4401 42942 (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_block_32 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 1066 4096 4472 16692 ∧
    P 1549 4096 4397 28858 ∧
    P 1790 4096 4538 35443 ∧
    P 2863 4096 4454 62375 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 1066 4096 4472 16692 (by decide +kernel), ?_⟩
  refine ⟨cert 1549 4096 4397 28858 (by decide +kernel), ?_⟩
  refine ⟨cert 1790 4096 4538 35443 (by decide +kernel), ?_⟩
  exact cert 2863 4096 4454 62375 (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_block_36 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 3087 4096 4345 55061 ∧
    P 3119 4096 4422 15830 ∧
    P 4096 16384 4420 26772 ∧
    P 4098 16384 4433 27271 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 3087 4096 4345 55061 (by decide +kernel), ?_⟩
  refine ⟨cert 3119 4096 4422 15830 (by decide +kernel), ?_⟩
  refine ⟨cert 4096 16384 4420 26772 (by decide +kernel), ?_⟩
  exact cert 4098 16384 4433 27271 (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_block_40 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 4102 16384 4414 48257 ∧
    P 4104 16384 4434 40378 ∧
    P 4106 16384 4422 19240 ∧
    P 4108 16384 4372 1759 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 4102 16384 4414 48257 (by decide +kernel), ?_⟩
  refine ⟨cert 4104 16384 4434 40378 (by decide +kernel), ?_⟩
  refine ⟨cert 4106 16384 4422 19240 (by decide +kernel), ?_⟩
  exact cert 4108 16384 4372 1759 (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_block_44 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 4109 16384 4430 582 ∧
    P 4113 16384 4384 16451 ∧
    P 4114 16384 4499 53418 ∧
    P 4116 16384 4430 47313 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  refine ⟨cert 4109 16384 4430 582 (by decide +kernel), ?_⟩
  refine ⟨cert 4113 16384 4384 16451 (by decide +kernel), ?_⟩
  refine ⟨cert 4114 16384 4499 53418 (by decide +kernel), ?_⟩
  exact cert 4116 16384 4430 47313 (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_block_48 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    P 4117 16384 4406 22329 := by
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  have cert (a u i b : ℕ)
      (h : let x := J^[i] (a,u)
           4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
             x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) :
      P a u i b := ok a u i b h
  exact cert 4117 16384 4406 22329 (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_combine_rows (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (ok : ∀ a u i b : ℕ, (
      let S (k x i : ℕ) :=
        let u := 4^(2^i)
        let mask := (4^(2^k)-1)/(u+1)
        (x &&& mask)*u + ((x/u) &&& mask)
      let J (v : ℕ × ℕ) :=
        if v.1 < 4^(2^11) then
          let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
          (y, if y < v.2 then v.2 else 4*v.2)
        else v
      let x := J^[i] (a,u)
      4328 ≤ i ∧ u = 4^(Nat.digits 4 a).length ∧
        x.1 < 4^2046 ∧ 4^2046 ≤ (J x).1 ∧ (J (J x)).1 % 65537 = b) → P a u i b) :
    ∃ l : List (ℕ × ℕ × ℕ × ℕ), l.map Prod.fst = terms ∧
    (l.map fun z => z.2.2.2).Nodup ∧ ∀ z ∈ l, P z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  let l : List (ℕ × ℕ × ℕ × ℕ) :=
    [(1, 4, 4386, 58946),
     (3, 4, 6119, 31733),
     (21, 64, 4454, 60484),
     (22, 64, 4418, 32940),
     (26, 64, 4532, 59721),
     (29, 64, 4448, 30510),
     (31, 64, 4450, 6346),
     (55, 64, 4402, 5717),
     (256, 1024, 4336, 29170),
     (258, 1024, 4442, 51211),
     (262, 1024, 4489, 32091),
     (266, 1024, 4488, 54350),
     (269, 1024, 4425, 19600),
     (271, 1024, 4409, 50760),
     (282, 1024, 4460, 44704),
     (286, 1024, 4355, 45903),
     (287, 1024, 4396, 31114),
     (302, 1024, 4520, 56915),
     (312, 1024, 4340, 45963),
     (413, 1024, 4377, 12091),
     (479, 1024, 4328, 3029),
     (511, 1024, 4447, 22565),
     (519, 1024, 4366, 43867),
     (551, 1024, 4527, 65210),
     (555, 1024, 4452, 61700),
     (719, 1024, 4441, 25193),
     (795, 1024, 4429, 45010),
     (799, 1024, 4347, 45992),
     (1026, 4096, 4394, 32279),
     (1029, 4096, 4384, 18456),
     (1034, 4096, 4384, 13112),
     (1037, 4096, 4401, 42942),
     (1066, 4096, 4472, 16692),
     (1549, 4096, 4397, 28858),
     (1790, 4096, 4538, 35443),
     (2863, 4096, 4454, 62375),
     (3087, 4096, 4345, 55061),
     (3119, 4096, 4422, 15830),
     (4096, 16384, 4420, 26772),
     (4098, 16384, 4433, 27271),
     (4102, 16384, 4414, 48257),
     (4104, 16384, 4434, 40378),
     (4106, 16384, 4422, 19240),
     (4108, 16384, 4372, 1759),
     (4109, 16384, 4430, 582),
     (4113, 16384, 4384, 16451),
     (4114, 16384, 4499, 53418),
     (4116, 16384, 4430, 47313),
     (4117, 16384, 4406, 22329)]

  refine ⟨l, by decide +kernel, by decide +kernel, ?_⟩
  unfold l
  simp only [List.forall_mem_cons]
  obtain ⟨v1, v3, v21, v22⟩ := new_block_0 P ok
  refine ⟨v1, v3, v21, v22, ?_⟩
  obtain ⟨v26, v29, v31, v55⟩ := new_block_4 P ok
  refine ⟨v26, v29, v31, v55, ?_⟩
  obtain ⟨v256, v258, v262, v266⟩ := new_block_8 P ok
  refine ⟨v256, v258, v262, v266, ?_⟩
  obtain ⟨v269, v271, v282, v286⟩ := new_block_12 P ok
  refine ⟨v269, v271, v282, v286, ?_⟩
  obtain ⟨v287, v302, v312, v413⟩ := new_block_16 P ok
  refine ⟨v287, v302, v312, v413, ?_⟩
  obtain ⟨v479, v511, v519, v551⟩ := new_block_20 P ok
  refine ⟨v479, v511, v519, v551, ?_⟩
  obtain ⟨v555, v719, v795, v799⟩ := new_block_24 P ok
  refine ⟨v555, v719, v795, v799, ?_⟩
  obtain ⟨v1026, v1029, v1034, v1037⟩ := new_block_28 P ok
  refine ⟨v1026, v1029, v1034, v1037, ?_⟩
  obtain ⟨v1066, v1549, v1790, v2863⟩ := new_block_32 P ok
  refine ⟨v1066, v1549, v1790, v2863, ?_⟩
  obtain ⟨v3087, v3119, v4096, v4098⟩ := new_block_36 P ok
  refine ⟨v3087, v3119, v4096, v4098, ?_⟩
  obtain ⟨v4102, v4104, v4106, v4108⟩ := new_block_40 P ok
  refine ⟨v4102, v4104, v4106, v4108, ?_⟩
  obtain ⟨v4109, v4113, v4114, v4116⟩ := new_block_44 P ok
  refine ⟨v4109, v4113, v4114, v4116, ?_⟩
  have v4117 := new_block_48 P ok
  refine ⟨v4117, ?_⟩
  simp


/- The four columns are seed, initial power of four, last index below
the threshold, and the residue after two more ordinary updates. -/
set_option maxRecDepth 80000 in
set_option maxHeartbeats 60000000 in
lemma new_finite_table :
    ∃ l : List (ℕ × ℕ × ℕ × ℕ), l.map Prod.fst = terms ∧
    (l.map fun z => z.2.2.2).Nodup ∧
    ∀ z ∈ l, 4328 ≤ z.2.2.1 ∧
      (Nat.digits 4 (R^[z.2.2.1] z.1)).length = 2046 ∧
      (Nat.digits 4 (R (R^[z.2.2.1] z.1))).length = 2047 ∧
      R (R (R^[z.2.2.1] z.1)) % 65537 = z.2.2.2 := by

  refine new_combine_rows (fun a _ i b =>
    4328 ≤ i ∧ (Nat.digits 4 (R^[i] a)).length = 2046 ∧
    (Nat.digits 4 (R (R^[i] a))).length = 2047 ∧ R (R (R^[i] a)) % 65537 = b) ?_
  intro a u i b h
  let S (k x i : ℕ) :=
    let u := 4^(2^i)
    let mask := (4^(2^k)-1)/(u+1)
    (x &&& mask)*u + ((x/u) &&& mask)
  let J (v : ℕ × ℕ) :=
    if v.1 < 4^(2^11) then
      let y := v.1 + (List.range 11).foldl (S 11) v.1 / (4^(2^11) / v.2)
      (y, if y < v.2 then v.2 else 4*v.2)
    else v
  obtain ⟨hi, hu, he⟩ := h
  exact ⟨hi, fast_crossing S (fun _ _ _ => rfl) 11 J (fun _ => rfl)
    (d := 2046) (x := a) (i := i) (b := b) (u := u) (by decide) hu he⟩

/-- The verified crossing table gives both a bound on all earlier
visits and an injection at the first visit to the chosen length. -/
lemma new_certified_level (J : ℕ → ℕ)
    (hJ : ∀ x, J x = if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))) :
    let V (a : ℕ) := J^[2047 - (Nat.digits 4 a).length] a
    (∀ x ∈ terms, ∀ i : ℕ, i ≤ 4328 → (Nat.digits 4 (R^[i] x)).length < 2047) ∧
    (∀ x ∈ terms, ∀ y ∈ terms, x ≠ y → R (V x) ≠ R (V y)) := by
  obtain ⟨l, hmap, hnod, hrows⟩ := new_finite_table
  have mem (z) (hz : z ∈ l) : z.1 ∈ terms := by
    rw [← hmap]
    exact List.mem_map.mpr ⟨z, hz, rfl⟩
  have value : ∀ z ∈ l, R (J^[2047 - (Nat.digits 4 z.1).length] z.1) % 65537 = z.2.2.2 := by
    intro z hz
    obtain ⟨_, hp, hq, hr⟩ := hrows z hz
    have hv := align_iterate J hJ (seed_bounds _ (mem z hz)).1 z.2.2.1 (d := 2047) (by omega)
    have hlt : (Nat.digits 4 (R^[z.2.2.1] z.1)).length <
        (Nat.digits 4 (R (R^[z.2.2.1] z.1))).length := by omega
    rw [hv, hp, show (2047 : ℕ) - 2046 = 1 by decide, Function.iterate_one, hJ, if_pos hlt]
    exact hr
  constructor
  · intro x hx i hi
    rw [← hmap] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have hle : ∀ j : ℕ, i ≤ j → R^[i] z.1 ≤ R^[j] z.1 := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (R_ge _)
    have hlen := Nat.le_length_digits_le 4 _ _ (hle _ (hi.trans (hrows z hz).1))
    exact hlen.trans_lt (by rw [(hrows z hz).2.1]; decide)
  · intro x hx y hy hne he
    rw [← hmap] at hx hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    have eq : z.2.2.2 = w.2.2.2 := (value z hz).symm.trans
      ((congrArg (fun t : ℕ => t % 65537) he).trans (value w hw))
    exact hne (congrArg Prod.fst (List.inj_on_of_nodup_map hnod hz hw eq))

/-- A collision anywhere below the certified length would identify
the two entries at the certified length, even with unrelated times. -/
lemma new_short_disjoint {a b i j : ℕ} (ha : a ∈ terms) (hb : b ∈ terms) (hne : a ≠ b)
    (hi : (Nat.digits 4 (R^[i] a)).length < 2047) : R^[i] a ≠ R^[j] b := by
  let J (x : ℕ) :=
    if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))
  intro he
  apply (new_certified_level J (fun _ => rfl)).2 a ha b hb hne
  exact congrArg R (align_collision J (fun _ => rfl) (seed_bounds _ ha).1
    (seed_bounds _ hb).1 he hi)

/-- Unconditional. If even one of two orbits is within its first
4328 steps, it cannot meet the other orbit at any time. -/
lemma new_initial_disjoint : ∀ a ∈ terms, ∀ b ∈ terms, a ≠ b →
    ∀ i : ℕ, i ≤ 4328 → ∀ j : ℕ, R^[i] a ≠ R^[j] b := by
  let J (x : ℕ) :=
    if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))
  intro a ha b hb hne i hi j
  exact new_short_disjoint ha hb hne ((new_certified_level J (fun _ => rfl)).1 a ha i hi)



lemma same_mod_three {x y : ℕ} (e : R x = R y) : x%3 = y%3 := by
  have aux (w : List ℕ) : Nat.ofDigits 4 w % 3 = w.sum % 3 := by
    rw [Nat.ofDigits_mod 4 3,show 4%3 = 1 by decide,Nat.ofDigits_one]
  have rev (n : ℕ) : Nat.ofDigits 4 (Nat.digits 4 n).reverse % 3 = n%3 := by
    have h := aux (Nat.digits 4 n).reverse
    have h' := aux (Nat.digits 4 n)
    rw [List.sum_reverse] at h
    rw [Nat.ofDigits_digits] at h'
    exact h.trans h'.symm
  have := rev x
  have := rev y
  unfold R at e
  omega

lemma after_eight {a : ℕ} (ha : a ∈ terms) (i : ℕ)
    (hi : 9 ≤ (Nat.digits 4 (R^[i] a)).length) : R^[i] a % 5 = 0 := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply] at hi
    have := seed_len ha
    omega
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at hi ⊢
    have h := next_length (R^[i] a)
    by_cases h9 : 9 ≤ (Nat.digits 4 (R^[i] a)).length
    · exact preserve_five (ih h9)
    exact even_five (m:=4) (by omega)

lemma reject_shorter (mixed : H2) {a b i j : ℕ} (ha : a ∈ terms) (hb : b ∈ terms)
    (ne : a ≠ b) (hi : 4328 ≤ i) (hj : 4328 ≤ j) (ma : a%3 ≠ 0)
    (low : 2046 ≤ (Nat.digits 4 (R^[i] a)).length)
    (lt : (Nat.digits 4 (R^[i] a)).length < (Nat.digits 4 (R^[j] b)).length)
    (e : R (R^[i] a) = R (R^[j] b)) : False := by
  let d := (Nat.digits 4 (R^[i] a)).length - 2
  have h₁ := next_length (R^[i] a)
  have h₂ := next_length (R^[j] b)
  rw [← e] at h₂
  have la : (Nat.digits 4 (R^[i] a)).length = d+2 := by dsimp [d]; omega
  have lb : (Nat.digits 4 (R^[j] b)).length = d+3 := by omega
  obtain ⟨c,f,u,v,xu,yv,lu,lv,cf,diff⟩ := mixed_collision la lb e
  have m := mt (triple_invariant a i).mp ma
  apply mixed a ha b hb ne i j hi hj (after_eight ha i (by omega))
    (after_eight hb j (by omega)) m (same_mod_three e) c f u v cf xu yv (by omega) (by omega)
  rwa [lu]

theorem exclude (equal : H1) (mixed : H2) {a b : ℕ} (ha : a ∈ terms) (hb : b ∈ terms)
    (ne : a ≠ b) (ma : a%3 ≠ 0) (mb : b%3 ≠ 0) :
    ¬ ∃ i j : ℕ, R^[i] a = R^[j] b := by
  intro meet
  let P (k : ℕ) := ∃ i j : ℕ, i+j=k ∧ R^[i] a = R^[j] b
  have ex : ∃ k, P k := by
    obtain ⟨i,j,h⟩ := meet
    exact ⟨i+j,i,j,rfl,h⟩
  obtain ⟨u,v,sum,eq⟩ := Nat.find_spec ex
  have hu : 4328 < u := lt_of_not_ge (fun h => new_initial_disjoint a ha b hb ne u h v eq)
  have hv : 4328 < v := lt_of_not_ge (fun h => new_initial_disjoint b hb a ha ne.symm v h u eq.symm)
  have len₁ : 2046+1 ≤ (Nat.digits 4 (R^[u] a)).length :=
    le_of_not_gt (fun h => new_short_disjoint ha hb ne h eq)
  have len₂ : 2046+1 ≤ (Nat.digits 4 (R^[v] b)).length :=
    le_of_not_gt (fun h => new_short_disjoint hb ha ne.symm h eq.symm)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v ≠ 0 by omega)
  have prior : R^[i] a ≠ R^[j] b :=
    fun h => Nat.find_min ex (show i+j < Nat.find ex by omega) ⟨i,j,rfl,h⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at eq
  rw [Function.iterate_succ_apply'] at len₁ len₂
  have h₁ := next_length (R^[i] a)
  have h₂ := next_length (R^[j] b)
  rcases lt_trichotomy (Nat.digits 4 (R^[i] a)).length (Nat.digits 4 (R^[j] b)).length with h|h|h
  · exact reject_shorter mixed ha hb ne (by omega) (by omega) ma (by omega) h eq
  · exact equal a ha b hb ne i j (by omega) (by omega) prior (after_eight ha i (by omega))
      (after_eight hb j (by omega)) (mt (triple_invariant a i).mp ma) (same_mod_three eq)
      (by omega) h (raw_sums h eq)
  · exact reject_shorter mixed hb ha ne.symm (by omega) (by omega) mb (by omega) h eq.symm

theorem main : H1 → H2 → OMA.R_oeis_a091675_R2.H3 := by
  intro eq mix
  let J (x : ℕ) :=
    if (Nat.digits 4 x).length < (Nat.digits 4 (R x)).length then R x
      else if (Nat.digits 4 x).length < (Nat.digits 4 (R (R x))).length then R (R x)
      else R (R (R x))
  let key (k a : ℕ) :=
    let w := Nat.digits 4 (J^[15+2*k - (Nat.digits 4 a).length] a)
    List.zipWith (· + ·) (w.take (k+7)) (w.reverse.take (k+7))
  change ∀ a ∈ terms, ∀ b ∈ terms, a%3 ≠ 0 → b%3 ≠ 0 →
    ∀ k : ℕ, 248 ≤ k → key (k+1) a = key (k+1) b → key k a = key k b
  intro a ha b hb ma mb k hk he
  by_cases ne : a = b
  · rw [ne]
  by_contra diff
  exact exclude eq mix ha hb ne ma mb
    ((local_witness_iff J (fun _ => rfl) ha hb ne).mpr ⟨k,hk,diff,he⟩)

end OMA.R_oeis_a091675_R2_H3_R1
