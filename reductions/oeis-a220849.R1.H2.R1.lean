import OMAReductions.R_oeis_a220849_R1

/-!
# Cube-free uniqueness and divisor counts for A220849

For a prime of exponent A in an input with t divisors, the valuation of
the output lies between two explicit polynomials after clearing denominators.
The upper bound sums prefixes of each prime-power row. For the lower bound,
each unordered divisor pair contributes its smaller member. Its prime exponent
is at least the smaller of the two exponents.

A collision with a cube-free input could increase only exponents from 2 to 3
on the side with more divisors. Two such increases are incompatible: the
joint lower bound counts the 256 ordered pairs in a four-by-four grid.
A single increase cannot offset any exponent decrease in the divisor count.
The remaining cases have a prime cube in each input and close divisor counts.

Credit: @sknowledge1
-/

namespace OMA.R_oeis_a220849_R1_H2_R1
open Finset OMA.S_oeis_a220849

/-- Separate equal divisor counts among inputs containing prime cubes.
The exponent bounds hold in both directions. -/
def H1 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → ¬m ∣ n → ¬n ∣ m →
    m.primeFactors = n.primeFactors → 3 ≤ m.primeFactors.card →
    m.divisors.card = n.divisors.card →
    (∃ p, p.Prime ∧ 3 ≤ m.factorization p) →
    (∃ q, q.Prime ∧ 3 ≤ n.factorization q) →
    (∀ p, p.Prime → 2*n.factorization p ≤ 3*m.factorization p ∧
      2*m.factorization p ≤ 3*n.factorization p) → a m ≠ a n

/-- Separate unequal divisor counts within the remaining window. -/
def H2 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → ¬m ∣ n → ¬n ∣ m →
    m.primeFactors = n.primeFactors → 3 ≤ m.primeFactors.card →
    m.divisors.card < n.divisors.card → 2*n.divisors.card^2 < 3*m.divisors.card^2 →
    (∃ p, p.Prime ∧ 3 ≤ m.factorization p) →
    (∃ q, q.Prime ∧ 3 ≤ n.factorization q) →
    (∀ p, p.Prime → 2*n.factorization p ≤ 3*m.factorization p) → a m ≠ a n


theorem pair_identity (S : Finset ℕ) (f : ℕ → ℕ) :
    2 * (∑ x ∈ S, ∑ y ∈ S, if x ≤ y then f x else 0) =
    (∑ x ∈ S, ∑ y ∈ S, f (min x y)) + ∑ x ∈ S, f x := by
  have single (x y : ℕ) :
      (if x ≤ y then f x else 0) + (if y ≤ x then f y else 0) =
      f (min x y) + (if y = x then f x else 0) := by
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h.le, not_le.mpr h, h.ne']
    · simp
    · simp [h.le, not_le.mpr h, h.ne]
  conv_lhs => rw [two_mul]; rhs; rw [sum_comm]
  simp_rw [← sum_add_distrib, single, sum_add_distrib]
  simp

theorem pair_count (S : Finset ℕ) :
    2 * (∑ x ∈ S, ∑ y ∈ S, if x ≤ y then 1 else 0) = S.card * (S.card+1) := by
  simpa [mul_add] using pair_identity S (fun _ => 1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a220849.R1.H1.lean (via LTS Wiki)
theorem prefix_weight (n p : ℕ) :
    (a n).factorization p =
    ∑ x ∈ n.divisors, ∑ y ∈ n.divisors, if x ≤ y then x.factorization p else 0 := by
  unfold a
  rw [Nat.factorization_prod (fun d _ => (OMA.R_oeis_a220849_R1.prefix_pos n d).ne'), Finset.sum_apply', sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [Nat.factorization_prod (fun e he => (Nat.pos_of_mem_divisors (mem_filter.mp he).1).ne'),
    Finset.sum_apply', sum_filter]

theorem row_exp {p c : ℕ} (hp : p.Prime) (hc : c ≠ 0) (hn : ¬p ∣ c) (i : ℕ) :
    (p^i*c).factorization p = i := by
  simp [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hc, hp.factorization,
    Nat.factorization_eq_zero_of_not_dvd hn]

theorem grid_sum {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A : ℕ) (f : ℕ → ℕ) :
    ∑ d ∈ (p^A*r).divisors, f d =
    ∑ c ∈ r.divisors, ∑ i ∈ range (A+1), f (p^i*c) := by
  let box := r.divisors ×ˢ range (A+1)
  let v (z : ℕ × ℕ) := p^z.2*z.1
  have e : (p^A*r).divisors = box.image v := by
    ext d
    simp only [Nat.divisors_mul, Finset.mem_mul, Nat.mem_divisors_prime_pow hp, box, v,
      Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,c,hc,rfl⟩
      exact ⟨(c,i),⟨hc,by omega⟩,rfl⟩
    · rintro ⟨⟨c,i⟩,⟨hc,hi⟩,rfl⟩
      exact ⟨p^i,⟨i,by omega,rfl⟩,c,hc,rfl⟩
  rw [e, sum_image]
  · exact sum_product _ _ _
  · rintro ⟨c,i⟩ h ⟨d,j⟩ h' eq
    have hc := (mem_product.mp h).1
    have hd := (mem_product.mp h').1
    change p^i*c = p^j*d at eq
    have val := congrArg (fun x : ℕ => x.factorization p) eq
    change (p^i*c).factorization p = (p^j*d).factorization p at val
    rw [row_exp hp (Nat.pos_of_mem_divisors hc).ne' (fun he => nr (he.trans (Nat.dvd_of_mem_divisors hc))),
      row_exp hp (Nat.pos_of_mem_divisors hd).ne' (fun he => nr (he.trans (Nat.dvd_of_mem_divisors hd)))] at val
    subst j
    have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) eq
    subst d
    rfl

theorem row_card {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A : ℕ) :
    (p^A*r).divisors.card = r.divisors.card * (A+1) := by
  simpa using grid_sum hp nr A (fun _ => 1)

theorem row_triangle (n : ℕ) : 2 * (∑ i ∈ range (n+1), i) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, Nat.mul_add, ih]; ring

theorem row_prefix (p c d A : ℕ) (hp : 0 < p) :
    2 * (∑ i ∈ range (A+1), if p^i*c ≤ d then i else 0) ≤
      A * (∑ i ∈ range (A+1), if p^i*c ≤ d then 1 else 0) := by
  induction A with
  | zero => simp
  | succ A ih =>
    by_cases hb : p^(A+1)*c ≤ d
    · have h (i : ℕ) (hi : i ∈ range (A+1+1)) : p^i*c ≤ d :=
        (Nat.mul_le_mul_right c (Nat.pow_le_pow_right hp (by simpa using hi : i ≤ A+1))).trans hb
      simp only [sum_congr rfl (fun i hi => if_pos (h i hi) : ∀ i ∈ range (A+1+1), (if p^i*c ≤ d then i else 0) = i)]
      have ones : (∑ i ∈ range (A+1+1), if p^i*c ≤ d then 1 else 0) = A+1+1 :=
        by rw [sum_congr rfl (fun i hi => if_pos (h i hi) : ∀ i ∈ range (A+1+1), (if p^i*c ≤ d then 1 else 0) = 1)]; simp
      rw [ones, row_triangle]
    · simp only [sum_range_succ (n:=A+1), if_neg hb, add_zero]
      exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem row_not_dvd {p c r : ℕ} (nr : ¬p ∣ r) (hc : c ∈ r.divisors) : ¬p ∣ c :=
  fun h => nr (h.trans (Nat.dvd_of_mem_divisors hc))

theorem upper {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A : ℕ) :
    4 * (a (p^A*r)).factorization p ≤
      A * ((p^A*r).divisors.card * ((p^A*r).divisors.card+1)) := by
  let D := (p^A*r).divisors
  have cut (d : ℕ) :
      2 * (∑ x ∈ D, if x ≤ d then x.factorization p else 0) ≤
        A * (∑ x ∈ D, if x ≤ d then 1 else 0) := by
    dsimp only [D]
    rw [grid_sum hp nr, grid_sum hp nr, mul_sum, mul_sum]
    refine sum_le_sum fun c hc => ?_
    simp_rw [row_exp hp (Nat.pos_of_mem_divisors hc).ne' (row_not_dvd nr hc)]
    exact row_prefix p c d A hp.pos
  have h := sum_le_sum (s:=D) (fun d _ => cut d)
  simp only [← mul_sum] at h
  rw [sum_comm, ← prefix_weight] at h
  have cnt := pair_count D
  rw [sum_comm] at cnt
  change 4 * (a (p^A*r)).factorization p ≤ A * (D.card * (D.card+1))
  rw [← cnt]
  nlinarith only [h]

theorem min_sum (A : ℕ) :
    6 * (∑ i ∈ range (A+1), ∑ j ∈ range (A+1), min i j) = A*(A+1)*(2*A+1) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [sum_range_succ']
    simp only [sum_range_succ' (n:=A+1), Nat.min_zero, Nat.zero_min,
      min_add_add_right, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
      add_zero, Nat.mul_zero]
    nlinarith only [ih]

theorem min_total {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A : ℕ) :
    r.divisors.card^2 * (∑ i ∈ range (A+1), ∑ j ∈ range (A+1), min i j) ≤
      ∑ x ∈ (p^A*r).divisors, ∑ y ∈ (p^A*r).divisors, (min x y).factorization p := by
  rw [grid_sum hp nr]
  simp_rw [grid_sum hp nr]
  calc
    _ = ∑ c ∈ r.divisors, ∑ i ∈ range (A+1), ∑ d ∈ r.divisors,
          ∑ j ∈ range (A+1), min i j := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun c hc => sum_le_sum fun i _ => sum_le_sum fun d hd => sum_le_sum fun j _ => ?_
      rcases le_total (p^i*c) (p^j*d) with h | h
      · rw [min_eq_left h, row_exp hp (Nat.pos_of_mem_divisors hc).ne' (row_not_dvd nr hc)]
        exact min_le_left _ _
      · rw [min_eq_right h, row_exp hp (Nat.pos_of_mem_divisors hd).ne' (row_not_dvd nr hd)]
        exact min_le_right _ _

theorem diag_sum {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A : ℕ) :
    2 * (∑ x ∈ (p^A*r).divisors, x.factorization p) = r.divisors.card*(A*(A+1)) := by
  rw [grid_sum hp nr, mul_sum]
  calc
    _ = ∑ _c ∈ r.divisors, A*(A+1) := by
      refine sum_congr rfl fun c hc => ?_
      simp_rw [row_exp hp (Nat.pos_of_mem_divisors hc).ne' (row_not_dvd nr hc)]
      exact row_triangle A
    _ = _ := by simp

theorem lower {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A : ℕ) :
    A*(2*A+1)*(p^A*r).divisors.card^2 + 3*(A+1)*A*(p^A*r).divisors.card ≤
      12*(A+1)*(a (p^A*r)).factorization p := by
  let D := (p^A*r).divisors
  have pair := pair_identity D (fun x => x.factorization p)
  rw [← prefix_weight] at pair
  have small := min_total hp nr A
  have diag := diag_sum hp nr A
  have s := min_sum A
  have amplified := Nat.mul_le_mul_left 6 small
  rw [show 6 * (r.divisors.card^2 * (∑ i ∈ range (A+1), ∑ j ∈ range (A+1), min i j)) =
      r.divisors.card^2 * (6 * (∑ i ∈ range (A+1), ∑ j ∈ range (A+1), min i j)) by ring, s] at amplified
  dsimp only [D] at pair
  rw [row_card hp nr]
  have bound : r.divisors.card^2 * (A*(A+1)*(2*A+1)) + 3 * (r.divisors.card * (A*(A+1))) ≤
      12 * (a (p^A*r)).factorization p := by omega
  exact (by nlinarith only [Nat.mul_le_mul_left (A+1) bound])

theorem bands {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    4*(a n).factorization p ≤ n.factorization p*(n.divisors.card*(n.divisors.card+1)) ∧
    n.factorization p*(2*n.factorization p+1)*n.divisors.card^2 +
        3*(n.factorization p+1)*n.factorization p*n.divisors.card ≤
      12*(n.factorization p+1)*(a n).factorization p := by
  have eq := Nat.ordProj_mul_ordCompl_eq_self n p
  have hi := upper hp (Nat.not_dvd_ordCompl hp hn) (n.factorization p)
  have lo := lower hp (Nat.not_dvd_ordCompl hp hn) (n.factorization p)
  rw [eq] at hi lo
  exact ⟨hi,lo⟩

theorem divisor_count_pos {n : ℕ} (hn : n ≠ 0) : 0 < n.divisors.card :=
  Finset.card_pos.mpr ⟨n, Nat.mem_divisors_self n hn⟩

theorem exponent_bound {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime)
    (ht : m.divisors.card ≤ n.divisors.card) (eq : a m = a n) :
    2*n.factorization p ≤ 3*m.factorization p := by
  let b := m.factorization p
  let A := n.factorization p
  let s := m.divisors.card
  let t := n.divisors.card
  have ub := (bands hm hp).1
  rw [eq] at ub
  change 4*(a n).factorization p ≤ b*(s*(s+1)) at ub
  have lb := (bands hn hp).2
  change A*(2*A+1)*t^2 + 3*(A+1)*A*t ≤ 12*(A+1)*(a n).factorization p at lb
  have hst : s*(s+1) ≤ t*(t+1) := Nat.mul_le_mul ht (Nat.succ_le_succ ht)
  have h := Nat.mul_le_mul_left (3*(A+1)) (ub.trans (Nat.mul_le_mul_left b hst))
  have pos : 0 < t := divisor_count_pos hn
  change 2*A ≤ 3*b
  by_contra! bad
  have hb : 3*b*(A+1) < A*(2*A+1) := by nlinarith only [Nat.mul_le_mul_right (A+1) (show 3*b+1 ≤ 2*A by omega)]
  have hbig := Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos pos (n:=2))
  have hlin := Nat.mul_le_mul_left (3*(A+1)*t) (show b ≤ A by omega)
  nlinarith only [lb,h,hbig,hlin]

theorem count_band {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime)
    (ht : m.divisors.card ≤ n.divisors.card) (inc : m.factorization p < n.factorization p)
    (eq : a m = a n) : 2*n.divisors.card^2 < 3*m.divisors.card^2 := by
  let b := m.factorization p
  let A := n.factorization p
  let s := m.divisors.card
  let t := n.divisors.card
  change b < A at inc
  have ub := (bands hm hp).1
  rw [eq] at ub
  change 4*(a n).factorization p ≤ b*(s*(s+1)) at ub
  have lb := (bands hn hp).2
  change A*(2*A+1)*t^2 + 3*(A+1)*A*t ≤ 12*(A+1)*(a n).factorization p at lb
  have h := Nat.mul_le_mul_left (3*(A+1)) ub
  have lin := Nat.mul_le_mul_left (3*(A+1)) (Nat.mul_le_mul inc.le ht)
  have hc : 2*((A+1)*b) < A*(2*A+1) := by
    nlinarith only [Nat.mul_le_mul_left (2*(A+1)) (show b+1 ≤ A by omega)]
  have hs := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (divisor_count_pos hn) (n:=2))
  change 2*t^2 < 3*s^2
  by_contra! bad
  have imp := Nat.mul_le_mul_left ((A+1)*b) bad
  nlinarith only [h, lb, lin, hs, imp]

theorem two_decomp {p q n : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q) :
    ∃ r : ℕ, r ≠ 0 ∧ ¬p ∣ r ∧ ¬q ∣ r ∧
      n = p^(n.factorization p)*(q^(n.factorization q)*r) ∧
      ∀ k, r.factorization k = if k = p ∨ k = q then 0 else n.factorization k := by
  let s := ordCompl[p] n
  let r := ordCompl[q] s
  have sn : s ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  have sv : s.factorization q = n.factorization q := by simp [s, Nat.factorization_ordCompl, pq.symm]
  refine ⟨r,(Nat.ordCompl_pos q sn).ne', (fun h => Nat.not_dvd_ordCompl hp hn (h.trans (Nat.ordCompl_dvd s q))),
    Nat.not_dvd_ordCompl hq sn, ?_, ?_⟩
  · have u := Nat.ordProj_mul_ordCompl_eq_self s q
    change q^(s.factorization q)*r=s at u
    rw [sv] at u
    rw [u]
    exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  · intro k
    change (ordCompl[q] s).factorization k = _
    rw [Nat.factorization_ordCompl, show s.factorization = n.factorization.erase p from Nat.factorization_ordCompl n p]
    by_cases h : k = p
    · subst k; simp [pq]
    · by_cases hh : k = q
      · subst k; simp
      · simp [h,hh]

theorem two_profile {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    (pr : ¬p ∣ r) (qr : ¬q ∣ r) (A B : ℕ) (he : n = p^A*(q^B*r)) (f : ℕ → ℕ → ℕ) :
    ∑ x ∈ n.divisors, f (x.factorization p) (x.factorization q) =
      r.divisors.card * ∑ j ∈ range (B+1), ∑ i ∈ range (A+1), f i j := by
  have npq : ¬p ∣ q^B*r := by
    exact fun h => (hp.dvd_mul.mp h).elim
        (fun u => pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow u))) pr
  rw [he, grid_sum hp npq, grid_sum hq qr]
  calc
    _ = ∑ _c ∈ r.divisors, ∑ j ∈ range (B+1), ∑ i ∈ range (A+1), f i j := by
      refine sum_congr rfl fun c hc => sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      have cp := row_not_dvd pr hc
      have cq := row_not_dvd qr hc
      have cn := (Nat.pos_of_mem_divisors hc).ne'
      have sn := mul_ne_zero (pow_ne_zero j hq.ne_zero) cn
      have sp : ¬p ∣ q^j*c := fun h => (hp.dvd_mul.mp h).elim
        (fun u => pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow u))) cp
      rw [row_exp hp sn sp, Nat.factorization_mul (pow_ne_zero i hp.ne_zero) sn]
      simp [hp.factorization_pow, pq.symm, row_exp hq cn cq]
    _ = _ := by simp

theorem two_card {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    (pr : ¬p ∣ r) (qr : ¬q ∣ r) (A B : ℕ) (he : n = p^A*(q^B*r)) :
    n.divisors.card = r.divisors.card*((B+1)*(A+1)) := by
  simpa using two_profile hp hq pq pr qr A B he (fun _ _ => 1)

theorem joint_three {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    (pr : ¬p ∣ r) (qr : ¬q ∣ r) (he : n = p^3*(q^3*r)) :
    540*r.divisors.card^2+48*r.divisors.card ≤
      2*((a n).factorization p + (a n).factorization q) := by
  let w (x : ℕ) := x.factorization p + x.factorization q
  have pair := pair_identity n.divisors w
  have eq (x y : ℕ) : (if x ≤ y then w x else 0) =
      (if x ≤ y then x.factorization p else 0) + (if x ≤ y then x.factorization q else 0) := by
    by_cases h : x ≤ y <;> simp [h,w]
  simp_rw [eq,sum_add_distrib,←prefix_weight] at pair
  have diag := two_profile hp hq pq pr qr 3 3 he (fun i j => i+j)
  have dc : (∑ j ∈ range (3+1), ∑ i ∈ range (3+1), (i+j)) = 48 := by decide
  rw [dc] at diag
  have hmin : (∑ x ∈ n.divisors, ∑ y ∈ n.divisors, min (w x) (w y)) ≤
      ∑ x ∈ n.divisors, ∑ y ∈ n.divisors, w (min x y) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => by
      rcases le_total x y with h|h
      · rw [min_eq_left h]; exact min_le_left _ _
      · rw [min_eq_right h]; exact min_le_right _ _
  let U := range (3+1)
  have single (x : ℕ) := two_profile hp hq pq pr qr 3 3 he (fun i j => min (w x) (i+j))
  change ∀ x, (∑ y ∈ n.divisors, min (w x) (w y)) =
    r.divisors.card*(∑ j ∈ U, ∑ i ∈ U, min (w x) (i+j)) at single
  simp_rw [single] at hmin
  rw [←mul_sum] at hmin
  have outer := two_profile hp hq pq pr qr 3 3 he
    (fun i j => ∑ l ∈ U, ∑ k ∈ U, min (i+j) (k+l))
  change (∑ x ∈ n.divisors, ∑ l ∈ U, ∑ k ∈ U, min (w x) (k+l)) = _ at outer
  rw [outer] at hmin
  have mc : (∑ j ∈ U, ∑ i ∈ U, ∑ l ∈ U, ∑ k ∈ U, min (i+j) (k+l)) = 540 := by decide
  change r.divisors.card*(r.divisors.card*(∑ j ∈ U, ∑ i ∈ U, ∑ l ∈ U, ∑ k ∈ U, min (i+j) (k+l))) ≤ _ at hmin
  rw [mc] at hmin
  change (∑ x ∈ n.divisors, w x) = r.divisors.card*48 at diag
  nlinarith only [hmin,pair,diag]

theorem increasing_prime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hd : ¬n ∣ m) :
    ∃ p, p.Prime ∧ m.factorization p < n.factorization p := by
  by_contra! h
  apply hd
  apply (Nat.factorization_le_iff_dvd hn hm).mp
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]

theorem no_double_gain {m n p q : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (pq : p ≠ q) (pm : m.factorization p ≤ 2) (qm : m.factorization q ≤ 2)
    (pn : n.factorization p = 3) (qn : n.factorization q = 3)
    (ht : m.divisors.card ≤ n.divisors.card) (eq : a m = a n) : False := by
  obtain ⟨r,rn,pr,qr,he,_⟩ := two_decomp hn hp hq pq
  rw [pn,qn] at he
  have cnt := two_card hp hq pq pr qr 3 3 he
  have lower := joint_three hp hq pq pr qr he
  have u := (bands hm hp).1
  have v := (bands hm hq).1
  rw [eq] at u v
  have cmp := Nat.mul_le_mul ht (Nat.succ_le_succ ht)
  have up := u.trans (Nat.mul_le_mul pm cmp)
  have uq := v.trans (Nat.mul_le_mul qm cmp)
  rw [cnt] at up uq
  have pos := divisor_count_pos rn
  nlinarith only [lower,up,uq,pos,sq_nonneg r.divisors.card]

theorem collision_cubes {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : ¬m ∣ n) (hnm : ¬n ∣ m)
    (ht : m.divisors.card ≤ n.divisors.card) (eq : a m = a n) :
    (∃ p, p.Prime ∧ 3 ≤ m.factorization p) ∧ (∃ p, p.Prime ∧ 3 ≤ n.factorization p) := by
  obtain ⟨p,hp,inc⟩ := increasing_prime hm hn hnm
  have ep := exponent_bound hm hn hp ht eq
  refine ⟨?_,⟨p,hp,by omega⟩⟩
  by_contra! small
  have pm := small p hp
  have pn : n.factorization p = 3 := by omega
  have p2 : m.factorization p = 2 := by omega
  have rest (k : ℕ) (kp : k ≠ p) : n.factorization k ≤ m.factorization k := by
    by_contra! hi
    have hk : k.Prime := by
      by_contra h
      simp [Nat.factorization_eq_zero_of_not_prime n h] at hi
    have km := small k hk
    have kn := exponent_bound hm hn hk ht eq
    exact no_double_gain hm hn hp hk kp.symm (by omega) (by omega) pn (by omega) ht eq
  obtain ⟨q,hq,dec⟩ := increasing_prime hn hm hmn
  have pq : p ≠ q := by rintro rfl; omega
  obtain ⟨r,rn,pr,qr,he,hv⟩ := two_decomp hn hp hq pq
  obtain ⟨s,sn,ps,qs,hf,hw⟩ := two_decomp hm hp hq pq
  have rs : r ∣ s := by
    apply (Nat.factorization_le_iff_dvd rn sn).mp
    intro k
    rw [hv,hw]
    split_ifs with h
    · rfl
    · exact rest k (fun e => h (Or.inl e))
  have cards := card_le_card (Nat.divisors_subset_of_dvd sn rs)
  have cn := two_card hp hq pq pr qr _ _ he
  have cm := two_card hp hq pq ps qs _ _ hf
  rw [pn] at cn
  rw [p2] at cm
  have qm := small q hq
  have ratio : (n.factorization q + 1)*(3+1) < (m.factorization q+1)*(2+1) := by omega
  have pos := divisor_count_pos rn
  have lt := Nat.mul_lt_mul_of_pos_left ratio pos
  have le := Nat.mul_le_mul_right ((m.factorization q+1)*(2+1)) cards
  omega

/-- A cube-free positive integer is the unique input with its output. -/
theorem cube_free_input {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (free : ∀ p, p.Prime → m.factorization p ≤ 2) (eq : a m = a n) : m = n := by
  by_contra h
  have nd {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (ne : u ≠ v) (same : a u = a v) : ¬ u ∣ v := by
    intro hd
    have lt := lt_of_le_of_ne (Nat.le_of_dvd hv hd) ne
    exact (OMA.R_oeis_a220849_R1.strict_of_dvd hu lt hd).ne same
  have mn := nd hm hn h eq
  have nm := nd hn hm (Ne.symm h) eq.symm
  rcases le_total m.divisors.card n.divisors.card with ht|ht
  · obtain ⟨p,hp,hv⟩ := (collision_cubes hm.ne' hn.ne' mn nm ht eq).1
    have := free p hp
    omega
  · obtain ⟨p,hp,hv⟩ := (collision_cubes hn.ne' hm.ne' nm mn ht eq.symm).2
    have := free p hp
    omega

theorem ordered (h1 : H1) (h2 : H2) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (mn : ¬m ∣ n) (nm : ¬n ∣ m) (supp : m.primeFactors = n.primeFactors)
    (many : 3 ≤ m.primeFactors.card) (ht : m.divisors.card ≤ n.divisors.card)
    (eq : a m = a n) : False := by
  obtain ⟨mc,nc⟩ := collision_cubes hm.ne' hn.ne' mn nm ht eq
  have eb := fun (p : ℕ) (hp : p.Prime) => exponent_bound hm.ne' hn.ne' hp ht eq
  rcases lt_or_eq_of_le ht with lt|same
  · obtain ⟨p,hp,inc⟩ := increasing_prime hm.ne' hn.ne' nm
    exact h2 m n hm hn mn nm supp many lt (count_band hm.ne' hn.ne' hp ht inc eq) mc nc eb eq
  · exact h1 m n hm hn mn nm supp many same mc nc
      (fun p hp => ⟨eb p hp, exponent_bound hn.ne' hm.ne' hp same.ge eq.symm⟩) eq

theorem main : H1 → H2 → OMA.R_oeis_a220849_R1.H2 := by
  intro h1 h2 m n hm lt mn supp many _ _ eq
  have hn := hm.trans lt
  have nm : ¬n ∣ m := fun hd => lt.not_ge (Nat.le_of_dvd hm hd)
  rcases le_total m.divisors.card n.divisors.card with ht|ht
  · exact ordered h1 h2 hm hn mn nm supp many ht eq
  · exact ordered h1 h2 hn hm nm mn supp.symm (supp ▸ many) ht eq.symm

end OMA.R_oeis_a220849_R1_H2_R1
