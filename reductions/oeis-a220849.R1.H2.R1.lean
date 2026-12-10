import OMAReductions.R_oeis_a220849_R1

/-!
# Fourth-power-free uniqueness and divisor counts for A220849

For a prime of exponent A in an input with t divisors, the valuation of
the output lies between two explicit polynomials after clearing denominators.
The upper bound sums prefixes of each prime-power row. For the lower bound,
each unordered divisor pair contributes its smaller member. Its prime exponent
is at least the smaller of the two exponents.

A collision with a cube-free input could increase only exponents from 2 to 3
on the side with more divisors. Two such increases are incompatible: the
joint lower bound counts the 256 ordered pairs in a four-by-four grid.
A single increase cannot offset any exponent decrease in the divisor count.
To reach exponent four, compare two output valuations as one input exponent grows.
A common cofactor contributes an error with nonpositive total over its divisor
pairs. Thus changing only two prime exponents cannot produce a collision.
Counting joint divisors for three increasing exponents then shows that any
collision requires a prime fourth power in each input. Grouping ordered divisor
pairs by their reduced ratio gives a further bound that uses the common order
of those ratios in both inputs.

Credit: @sknowledge1
-/

namespace OMA.R_oeis_a220849_R1_H2_R1
open Finset OMA.S_oeis_a220849

/-- Separate equal divisor counts among inputs containing prime fourth powers.
The exponent bounds hold in both directions. -/
def H1 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → ¬m ∣ n → ¬n ∣ m →
    m.primeFactors = n.primeFactors → 3 ≤ m.primeFactors.card →
    m.divisors.card = n.divisors.card →
    (∃ p, p.Prime ∧ 4 ≤ m.factorization p) →
    (∃ q, q.Prime ∧ 4 ≤ n.factorization q) →
    (∀ p, p.Prime → 2*n.factorization p ≤ 3*m.factorization p ∧
      2*m.factorization p ≤ 3*n.factorization p) →
    (∀ u v : ℕ, ∃ k, k ≠ u ∧ k ≠ v ∧ m.factorization k ≠ n.factorization k) →
    (∀ p, p.Prime →
      let key (z : ℕ × ℕ) := (z.1 / z.1.gcd z.2, z.2 / z.1.gcd z.2)
      let pairs (v : ℕ) := v.divisors ×ˢ v.divisors
      let multiplicity (v : ℕ) (z : ℕ × ℕ) : ℤ := ((pairs v).filter (fun u => key u = z)).card
      let centre (v q : ℕ) : ℤ := (v.divisors.card : ℤ) * (v.divisors.card + 1) * (v.factorization q : ℤ)
      let s := (pairs m).image key ∪ (pairs n).image key
      |centre n p - centre m p| ≤ ∑ z ∈ s, |multiplicity n z - multiplicity m z| *
        |(z.1.factorization p : ℤ) - z.2.factorization p|) → a m ≠ a n

/-- Separate unequal divisor counts within the remaining window. -/
def H2 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → ¬m ∣ n → ¬n ∣ m →
    m.primeFactors = n.primeFactors → 3 ≤ m.primeFactors.card →
    m.divisors.card < n.divisors.card → 2*n.divisors.card^2 < 3*m.divisors.card^2 →
    (∃ p, p.Prime ∧ 4 ≤ m.factorization p) →
    (∃ q, q.Prime ∧ 4 ≤ n.factorization q) →
    (∀ p, p.Prime → 2*n.factorization p ≤ 3*m.factorization p) →
    (∀ u v : ℕ, ∃ k, k ≠ u ∧ k ≠ v ∧ m.factorization k ≠ n.factorization k) →
    (∀ p, p.Prime →
      let key (z : ℕ × ℕ) := (z.1 / z.1.gcd z.2, z.2 / z.1.gcd z.2)
      let pairs (v : ℕ) := v.divisors ×ˢ v.divisors
      let multiplicity (v : ℕ) (z : ℕ × ℕ) : ℤ := ((pairs v).filter (fun u => key u = z)).card
      let centre (v q : ℕ) : ℤ := (v.divisors.card : ℤ) * (v.divisors.card + 1) * (v.factorization q : ℤ)
      let s := (pairs m).image key ∪ (pairs n).image key
      |centre n p - centre m p| ≤ ∑ z ∈ s, |multiplicity n z - multiplicity m z| *
        |(z.1.factorization p : ℤ) - z.2.factorization p|) → a m ≠ a n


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

theorem grid_sum {M : Type*} [AddCommMonoid M] {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A : ℕ) (f : ℕ → M) :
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
  simpa using grid_sum hp nr A (fun _ => (1:ℕ))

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a220849.R1.H1.lean (via LTS Wiki)
-- The prime-power row and switch formulas below are due to @kelanok.
theorem first_sum (k : ℕ) : ∑ i ∈ range k, (i:ℚ) = (k:ℚ)*(k-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; push_cast; ring

theorem cut_sum (f : ℕ → ℚ) {r t : ℕ} (hr : r ≤ t) :
    (∑ i ∈ range t, if i < r then f i else 0) = ∑ i ∈ range r, f i := by
  rw [← sum_filter]
  have eq : (range t).filter (· < r)=range r := by ext i; simp; omega
  rw [eq]

theorem switch_subsum (t i h : ℕ) (hi : i < t) :
    (∑ l ∈ range t, if l+h < i then (1:ℚ) else 0) = (i-h : ℕ) := by
  simp_rw [show ∀ l, l+h < i ↔ l < i-h from by intro; omega]
  rw [cut_sum (fun _ => 1) (by omega)]
  simp

theorem loss_subsum (t i h : ℕ) (hi : i < t) :
    (∑ l ∈ range t, if l+h < i then (i:ℚ)-l else 0) =
      (i-h : ℕ)*(i:ℚ)-(i-h : ℕ)*(((i-h : ℕ):ℚ)-1)/2 := by
  simp_rw [show ∀ l, l+h < i ↔ l < i-h from by intro; omega]
  rw [cut_sum (fun l => (i:ℚ)-l) (by omega),sum_sub_distrib,first_sum]
  simp


/- Growing one prime-power row increases its own valuation faster than any other prime valuation at the displayed common rate. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
theorem coordinate_growth {p₀ q₀ r₀ : ℕ} (hp₀ : p₀.Prime) (hq₀ : q₀.Prime) (pq₀ : p₀ ≠ q₀)
    (r₀nz : r₀ ≠ 0) (pr₀ : ¬p₀ ∣ r₀) (A₀ : ℕ) :
    let t : ℚ := A₀+1
    (t+1)^2*(2*t+1)*((a (p₀^A₀*r₀)).factorization p₀:ℚ) <
      2*t^3*((a (p₀^(A₀+1)*r₀)).factorization p₀:ℚ) ∧
    2*t^3*((a (p₀^(A₀+1)*r₀)).factorization q₀:ℚ) ≤
      (t+1)^2*(2*t+1)*((a (p₀^A₀*r₀)).factorization q₀:ℚ) := by
  let leftScale (t : ℚ) := (t+1)^2*(2*t+1)
  let rightScale (t : ℚ) := 2*t^3
  let switches (K : ℚ) := K*(K+1)/2
  let own (t K : ℚ) := t^2*(t-1)/2-t*switches K+K*(K+1)*(2*K+1)/6
  let diag (t : ℚ) := t*(t-1)*(t+1)/6

  have own_active (u s : ℚ) (hu : 0 ≤ u) (hs : 0 ≤ s) :
      0 < rightScale (u+s+1)*own (u+s+1+1) (u+1)-leftScale (u+s+1)*own (u+s+1) u := by
    have eq : 6*(rightScale (u+s+1)*own (u+s+1+1) (u+1)-leftScale (u+s+1)*own (u+s+1) u) = 3*s^5 + 3*s^4*u + 12*s^4 + 3*s^3*u^2 + 21*s^3*u + 27*s^3 + 11*s^2*u^3 + 51*s^2*u^2 + 79*s^2*u + 42*s^2 + 10*s*u^4 + 59*s*u^3 + 125*s*u^2 + 112*s*u + 36*s + 2*u^5 + 17*u^4 + 53*u^3 + 76*u^2 + 50*u + 12 := by
      unfold leftScale rightScale own switches
      ring
    have pos : 0 < 3*s^5 + 3*s^4*u + 12*s^4 + 3*s^3*u^2 + 21*s^3*u + 27*s^3 + 11*s^2*u^3 + 51*s^2*u^2 + 79*s^2*u + 42*s^2 + 10*s*u^4 + 59*s*u^3 + 125*s*u^2 + 112*s*u + 36*s + 2*u^5 + 17*u^4 + 53*u^3 + 76*u^2 + 50*u + 12 := by positivity
    linarith only [eq,pos]

  have own_inactive (s : ℚ) (hs : 0 ≤ s) :
      0 < rightScale (s+1)*own (s+1+1) 0-leftScale (s+1)*own (s+1) 0 := by
    have eq : 6*(rightScale (s+1)*own (s+1+1) 0-leftScale (s+1)*own (s+1) 0) = 3*s^5 + 24*s^4 + 75*s^3 + 114*s^2 + 84*s + 24 := by
      unfold leftScale rightScale own switches
      ring
    have pos : 0 < 3*s^5 + 24*s^4 + 75*s^3 + 114*s^2 + 84*s + 24 := by positivity
    linarith only [eq,pos]

  have diag_gap (s : ℚ) (hs : 0 ≤ s) :
      0 < rightScale (s+1)*diag (s+1+1)-leftScale (s+1)*diag (s+1) := by
    have eq : 6*(rightScale (s+1)*diag (s+1+1)-leftScale (s+1)*diag (s+1)) = s^5 + 7*s^4 + 22*s^3 + 38*s^2 + 34*s + 12 := by
      unfold leftScale rightScale diag
      ring
    have pos : 0 < s^5 + 7*s^4 + 22*s^3 + 38*s^2 + 34*s + 12 := by positivity
    linarith only [eq,pos]

  have switch_low (u v : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ (2*u + v + 1)*((2*u + v + 1)+1)^2-4*((2*u + v + 1)^2*switches ((u)+1)-((2*u + v + 1)+1)^2*switches (u)) := by
    have eq : 1*((2*u + v + 1)*((2*u + v + 1)+1)^2-4*((2*u + v + 1)^2*switches ((u)+1)-((2*u + v + 1)+1)^2*switches (u))) = 2*u^2 + 2*u*v^2 + 2*u + v^3 + v^2 := by
      unfold switches
      ring
    have pos : 0 ≤ 2*u^2 + 2*u*v^2 + 2*u + v^3 + v^2 := by positivity
    linarith only [eq,pos]

  have switch_high (u v : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ (2*u + v + 1)*((2*u + v + 1)+1)^2-4*((2*u + v + 1)^2*switches ((u + v)+1)-((2*u + v + 1)+1)^2*switches (u + v)) := by
    have eq : 1*((2*u + v + 1)*((2*u + v + 1)+1)^2-4*((2*u + v + 1)^2*switches ((u + v)+1)-((2*u + v + 1)+1)^2*switches (u + v))) = 2*u^2 + 2*u*v^2 + 4*u*v + 2*u + v^3 + 3*v^2 + 2*v := by
      unfold switches
      ring
    have pos : 0 ≤ 2*u^2 + 2*u*v^2 + 4*u*v + 2*u + v^3 + 3*v^2 + 2*v := by positivity
    linarith only [eq,pos]


  let sw (t h : ℕ) : ℚ := switches (t-(h+1) : ℕ)
  let ow (t h : ℕ) : ℚ := own t (t-(h+1) : ℕ)
  have sw_nonneg (t h : ℕ) : 0 ≤ sw t h := by unfold sw switches; positivity

  have ow_rate {t : ℕ} (ht : 0<t) (h : ℕ) :
      leftScale t * ow t h < rightScale t * ow (t+1) h := by
    unfold ow
    by_cases active : h<t
    · let u := t-(h+1)
      have A : t=u+h+1 := by dsimp [u]; omega
      have B : t+1-(h+1)=u+1 := by omega
      change _*own _ (u:ℚ) < _
      rw [B]
      have e : (t:ℚ)=(u:ℚ)+h+1 := by exact_mod_cast A
      have z := own_active (u:ℚ) h (by positivity) (by positivity)
      dsimp only [leftScale,rightScale,own,switches] at z ⊢
      push_cast
      rw [e]
      linarith only [z]
    · have a : t-(h+1)=0 := by omega
      have b : t+1-(h+1)=0 := by omega
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      rw [a,b]
      have z := own_inactive (s:ℚ) (by positivity)
      dsimp only [leftScale,rightScale,own,switches] at z ⊢
      push_cast
      linarith only [z]

  have diag_rate {t : ℕ} (ht : 0<t) :
      leftScale t * diag t < rightScale t * diag (t+1 : ℕ) := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have z := diag_gap (s:ℚ) (by positivity)
    dsimp only [leftScale,rightScale,diag] at z ⊢
    push_cast
    linarith only [z]

  have sw_rate {t : ℕ} (ht : 0<t) (h : ℕ) :
      4*((t:ℚ)^2 * sw (t+1) h - (t+1:ℚ)^2 * sw t h) ≤ t*(t+1:ℚ)^2 := by
    unfold sw
    by_cases active : h<t
    · let u := t-(h+1)
      have a : t=u+h+1 := by dsimp [u]; omega
      have b : t+1-(h+1)=u+1 := by omega
      change 4*(_*switches _ - _*switches (u:ℚ)) ≤ _
      rw [b]
      push_cast
      rcases le_total u h with low | high
      · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le low
        have e : (t:ℚ)=2*(u:ℚ)+v+1 := by exact_mod_cast (by omega : t=2*u+v+1)
        rw [e]
        linarith only [switch_low (u:ℚ) v (by positivity) (by positivity)]
      · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le high
        have e : (t:ℚ)=2*(h:ℚ)+v+1 := by exact_mod_cast (by omega : t=2*h+v+1)
        have f : (u:ℚ)=h+(v:ℚ) := by exact_mod_cast hv
        rw [e,f]
        linarith only [switch_high (h:ℚ) v (by positivity) (by positivity)]
    · have a : t-(h+1)=0 := by omega
      have b : t+1-(h+1)=0 := by omega
      simp only [a,b,Nat.cast_zero,switches,zero_mul,zero_div,mul_zero,sub_self]
      positivity

  let loss (t K : ℚ) := t*switches K-K*(K+1)*(2*K+1)/6

  have triangular_switch (t h : ℕ) :
      (∑ i ∈ range t, ((i-h : ℕ):ℚ))=switches ((t-(h+1):ℕ):ℚ) := by
    induction t with
    | zero => simp [switches]
    | succ t ih =>
      rw [sum_range_succ,ih]
      by_cases hi : h < t
      · have a : t-h=t-(h+1)+1 := by omega
        have b : t+1-(h+1)=t-h := by omega
        rw [b,a]
        push_cast
        unfold switches
        ring
      · simp [show t-h=0 by omega, show t+1-(h+1)=0 by omega,
          show t-(h+1)=0 by omega,switches]

  have triangular_loss (t h : ℕ) :
      (∑ i ∈ range t, (((i-h : ℕ):ℚ)*i-((i-h : ℕ):ℚ)*(((i-h : ℕ):ℚ)-1)/2)) =
        loss t ((t-(h+1):ℕ):ℚ) := by
    induction t with
    | zero => simp [loss,switches]
    | succ t ih =>
      rw [sum_range_succ,ih]
      by_cases hi : h < t
      · have a : t-h=t-(h+1)+1 := by omega
        have b : t+1-(h+1)=t-h := by omega
        rw [b,a]
        push_cast
        unfold loss switches
        ring
      · simp [show t-h=0 by omega,show t+1-(h+1)=0 by omega,
          show t-(h+1)=0 by omega,loss,switches]

  have pair_own (t h : ℕ) :
      (∑ i ∈ range t, ∑ l ∈ range t, if l+h < i then (l:ℚ) else i) =
      own t ((t-(h+1):ℕ):ℚ) := by
    have eq (i l : ℕ) : (if l+h < i then (l:ℚ) else i) =
        i-(if l+h < i then (i:ℚ)-l else 0) := by split <;> ring
    simp_rw [eq,sum_sub_distrib]
    rw [sum_congr rfl (g:=fun i => ((i-h : ℕ):ℚ)*i-((i-h : ℕ):ℚ)*(((i-h : ℕ):ℚ)-1)/2)
      (fun i hi => loss_subsum t i h (mem_range.mp hi)),triangular_loss]
    simp only [sum_const,card_range,nsmul_eq_mul]
    rw [←mul_sum,first_sum]
    unfold own loss
    ring

  have pair_other (t h j k : ℕ) :
      (∑ i ∈ range t, ∑ l ∈ range t, if l+h < i then (k:ℚ) else j) =
        j*(t:ℚ)^2+((k:ℚ)-j)*switches ((t-(h+1):ℕ):ℚ) := by
    have eq (i l : ℕ) : (if l+h < i then (k:ℚ) else j) =
        (j:ℚ)+((k:ℚ)-j)*(if l+h < i then (1:ℚ) else 0) := by split <;> ring
    simp_rw [eq,sum_add_distrib,←mul_sum]
    rw [sum_congr rfl (g:=fun i => ((i-h : ℕ):ℚ))
      (fun i hi => switch_subsum t i h (mem_range.mp hi)),triangular_switch]
    simp only [sum_const,card_range,nsmul_eq_mul]
    ring

  have same_own (t : ℕ) :
      (∑ l ∈ range t, ∑ i ∈ range t, if i ≤ l then (i:ℚ) else 0)=diag t := by
    have g (l : ℕ) (hl : l∈range t) : (∑ i ∈ range t, if i ≤ l then (i:ℚ) else 0) =
        (l:ℚ)*(l+1)/2 := by
      simp_rw [← Nat.lt_succ_iff]
      rw [cut_sum (fun i => (i:ℚ)) (by have := mem_range.mp hl; omega),first_sum]
      push_cast
      ring
    rw [sum_congr rfl g]
    clear g
    induction t with
    | zero => simp [diag]
    | succ t ih => rw [sum_range_succ,ih]; unfold diag; push_cast; ring

  have same_other (t k : ℕ) :
      (∑ l ∈ range t, ∑ i ∈ range t, if i ≤ l then (k:ℚ) else 0) = (k:ℚ)*t*(t+1)/2 := by
    have g (l : ℕ) (hl : l∈range t) : (∑ i ∈ range t, if i ≤ l then (k:ℚ) else 0) =
        (l+1:ℚ)*k := by
      simp_rw [← Nat.lt_succ_iff]
      rw [cut_sum (fun _ => (k:ℚ)) (by have := mem_range.mp hl; omega)]
      simp
    rw [sum_congr rfl g]
    clear g
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ,ih]; push_cast; ring

  let block (p t c d : ℕ) (w : ℕ → ℕ → ℚ) : ℚ :=
    ∑ i ∈ range t, ∑ l ∈ range t, if p^i*c ≤ p^l*d then w i c else 0

  let total (p t c d : ℕ) (w : ℕ → ℕ → ℚ) : ℚ :=
    block p t c d w + block p t d c w

  have total_symm (p t c d : ℕ) (w : ℕ → ℕ → ℚ) :
      total p t c d w = total p t d c w := add_comm _ _

  have cutoff_test {p c d : ℕ} (hp : p.Prime) (hc : 0 < c) (cd : c ≤ d) (i l : ℕ) :
      p^l*d < p^i*c ↔ l + Nat.log p (d/c) < i := by
    have df : 0 < d/c := Nat.div_pos cd hc
    by_cases li : l ≤ i
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le li
      rw [pow_add,Nat.mul_assoc,Nat.mul_lt_mul_left (pow_pos hp.pos l),
        Nat.add_lt_add_iff_left, Nat.log_lt_iff_lt_pow hp.one_lt df.ne', Nat.div_lt_iff_lt_mul hc]
    · have pl : p^i ≤ p^l := Nat.pow_le_pow_right hp.pos (by omega)
      have := Nat.mul_le_mul pl cd
      omega

  have cross {p c d : ℕ} (hp : p.Prime) (hc : 0 < c) (cd : c < d) (pc : ¬p ∣ c)
      (pd : ¬p ∣ d) (t : ℕ) (w : ℕ → ℕ → ℚ) :
      total p t c d w = ∑ i ∈ range t, ∑ l ∈ range t,
        if l + Nat.log p (d/c) < i then w l d else w i c := by
    unfold total block
    conv_lhs => rhs; rw [sum_comm]
    rw [←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [←sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    have ne : p^i*c ≠ p^l*d := by
      intro eq
      have e := congrArg (fun k : ℕ => k.factorization p) eq
      change (p^i*c).factorization p = (p^l*d).factorization p at e
      rw [row_exp hp hc.ne' pc,row_exp hp (hc.trans cd).ne' pd] at e
      subst l
      exact cd.ne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) eq)
    have e := cutoff_test hp hc cd.le i l
    by_cases h : p^l*d < p^i*c
    · simp [h.le,h.not_ge,e.mp h]
    · have h' := lt_of_le_of_ne (le_of_not_gt h) ne
      simp [h'.le,h'.not_ge,mt e.mpr h]

  have diagonal {p c : ℕ} (hp : p.Prime) (hc : 0 < c) (t : ℕ) (w : ℕ → ℕ → ℚ) :
      block p t c c w = ∑ l ∈ range t, ∑ i ∈ range t, if i ≤ l then w i c else 0 := by
    unfold block
    rw [sum_comm]
    simp_rw [Nat.mul_le_mul_right_iff hc, pow_le_pow_iff_right₀ hp.one_lt]

  have own_rate {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : 0 < t) {c d : ℕ}
      (hc : 0 < c) (hd : 0 < d) (pc : ¬p ∣ c) (pd : ¬p ∣ d) :
      leftScale t * total p t c d (fun i _ => i) <
        rightScale t * total p (t+1) c d (fun i _ => i) := by
    have ltcase {u v : ℕ} (hu : 0 < u) (uv : u < v) (pu : ¬p ∣ u) (pv : ¬p ∣ v) :
        leftScale t * total p t u v (fun i _ => i) <
          rightScale t * total p (t+1) u v (fun i _ => i) := by
      simp_rw [cross hp hu uv pu pv,pair_own]
      exact ow_rate ht _
    rcases lt_trichotomy c d with h|rfl|h
    · exact ltcase hc h pc pd
    · simp_rw [total,diagonal hp hc,same_own,mul_add]
      exact add_lt_add (diag_rate ht) (diag_rate ht)
    · rw [total_symm p t c d (fun i _ => i), total_symm p (t+1) c d (fun i _ => i)]
      exact ltcase hd h pd pc

  have switch_step_lower {t : ℕ} (_ht : 0<t) (h : ℕ) :
      -(t:ℚ)^2*(t+1)^2/2 ≤ rightScale t*sw (t+1) h - leftScale t*sw t h := by
    by_cases hh : h < t
    · let u := t-(h+1)
      have tu : t=u+h+1 := by dsimp [u]; omega
      have un : t+1-(h+1)=u+1 := by omega
      unfold sw
      rw [un,show t-(h+1)=u from rfl]
      push_cast
      have te : (t:ℚ)=(u:ℚ)+h+1 := by exact_mod_cast tu
      unfold rightScale leftScale switches
      rw [te]
      apply sub_nonneg.mp
      ring_nf
      positivity
    · have a : t-(h+1)=0 := by omega
      have b : t+1-(h+1)=0 := by omega
      simp only [sw,a,b,Nat.cast_zero,switches,zero_mul,zero_div,mul_zero,sub_self]
      nlinarith only [sq_nonneg ((t:ℚ)*(t+1))]

  have switch_step_upper {t : ℕ} (ht : 0<t) (h : ℕ) :
      rightScale t*sw (t+1) h - leftScale t*sw t h ≤ (t:ℚ)^2*(t+1)^2/2 := by
    have v := sw_rate (t:=t) ht h
    have hx := mul_nonneg (sq_nonneg ((t:ℚ)+1)) (sw_nonneg t h)
    unfold rightScale leftScale
    nlinarith only [mul_nonneg (show 0 ≤ (t:ℚ) by positivity) (sub_nonneg.mpr v),hx]

  let penalty (u v : ℚ) := |v-u|/2 - min u v

  have cross_bound {t : ℕ} (ht : 0<t) (h b e : ℕ) :
      rightScale t*(b*(t+1:ℚ)^2 + ((e:ℚ)-b)*sw (t+1) h) -
        leftScale t*(b*(t:ℚ)^2 + ((e:ℚ)-b)*sw t h) ≤ (t:ℚ)^2*(t+1)^2*penalty b e := by
    let D := (t:ℚ)^2*(t+1)^2
    have base : rightScale t*(t+1:ℚ)^2-leftScale t*(t:ℚ)^2 = -D := by
      unfold rightScale leftScale D
      ring
    have v : -(D/2) ≤ rightScale t*sw (t+1) h-leftScale t*sw t h := by
      dsimp [D]
      linarith only [switch_step_lower ht h]
    have u := switch_step_upper ht h
    change _ ≤ D/2 at u
    by_cases be : (b:ℚ) ≤ e
    · simp only [penalty,abs_of_nonneg (sub_nonneg.mpr be),min_eq_left be]
      nlinarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr be), congrArg (fun z : ℚ => (b:ℚ)*z) base]
    · have eb := le_of_not_ge be
      simp only [penalty,abs_of_nonpos (sub_nonpos.mpr eb),min_eq_right eb]
      have w := mul_le_mul_of_nonpos_left v (sub_nonpos.mpr eb)
      have de := mul_nonneg (show 0 ≤ D by dsimp [D]; positivity) (sub_nonneg.mpr eb)
      nlinarith only [w,de,congrArg (fun z : ℚ => (b:ℚ)*z) base]

  have other_rate {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : 0 < t) {c d : ℕ}
      (hc : 0 < c) (hd : 0 < d) (pc : ¬p ∣ c) (pd : ¬p ∣ d) (v : ℕ → ℕ) :
      rightScale t*total p (t+1) c d (fun _ k => v k) - leftScale t*total p t c d (fun _ k => v k) ≤
        (t:ℚ)^2*(t+1)^2*penalty (v c) (v d) := by
    have ltcase {u z : ℕ} (hu : 0<u) (uz : u < z) (pu : ¬p ∣ u) (pz : ¬p ∣ z) :
        rightScale t*total p (t+1) u z (fun _ k => v k) - leftScale t*total p t u z (fun _ k => v k) ≤
          (t:ℚ)^2*(t+1)^2*penalty (v u) (v z) := by
      rw [cross hp hu uz pu pz (t+1) (fun _ k => v k),cross hp hu uz pu pz t (fun _ k => v k)]
      rw [pair_other,pair_other]
      push_cast
      simpa only [sw, Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right] using cross_bound ht (Nat.log p (z/u)) (v u) (v z)
    rcases lt_trichotomy c d with h|rfl|h
    · exact ltcase hc h pc pd
    · simp_rw [total,diagonal hp hc,same_other]
      simp only [penalty,sub_self,abs_zero,zero_div,min_self,zero_sub]
      unfold leftScale rightScale
      push_cast
      have hb : 0 ≤ (v c:ℚ) * t * (t+1) * (3*t+1) := by positivity
      nlinarith only [hb]
    · rw [total_symm p t c d (fun _ k => v k),total_symm p (t+1) c d (fun _ k => v k)]
      have hs : penalty (v c) (v d) = penalty (v d) (v c) := by unfold penalty; rw [abs_sub_comm,min_comm]
      rw [hs]
      exact ltcase hd h pd pc

  have factor_total {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A z : ℕ)
      (w : ℕ → ℕ → ℚ) (hw : ∀ c ∈ r.divisors, ∀ i, ((p^i*c).factorization z:ℚ) = w i c) :
      2*((a (p^A*r)).factorization z:ℚ) =
        ∑ c ∈ r.divisors, ∑ d ∈ r.divisors, total p (A+1) c d w := by
    have baseSum : ((a (p^A*r)).factorization z:ℚ) =
        ∑ x ∈ (p^A*r).divisors, ∑ y ∈ (p^A*r).divisors, if x ≤ y then (x.factorization z:ℚ) else 0 := by
      exact_mod_cast prefix_weight (p^A*r) z
    rw [grid_sum hp nr] at baseSum
    simp_rw [grid_sum hp nr] at baseSum
    have one : ((a (p^A*r)).factorization z:ℚ) =
        ∑ c ∈ r.divisors, ∑ d ∈ r.divisors, block p (A+1) c d w := by
      rw [baseSum]
      refine sum_congr rfl fun c hc => ?_
      rw [sum_comm]
      unfold block
      simp_rw [hw c hc]
    rw [two_mul,one]
    conv_lhs => rhs; rw [sum_comm]
    simp_rw [←sum_add_distrib,total]

  have uniform_penalty (B : ℕ) :
      (∑ i ∈ range (B+1), ∑ j ∈ range (B+1), penalty i j) ≤ 0 := by
    have ev (i j : ℕ) : penalty i j = ((i:ℚ)+j)/2-2*(min i j:ℕ) := by
      rcases le_total i j with h|h
      · have le : (i:ℚ) ≤ j := by exact_mod_cast h
        simp [penalty,abs_of_nonneg (sub_nonneg.mpr le),min_eq_left le,min_eq_left h]
        ring
      · have le : (j:ℚ) ≤ i := by exact_mod_cast h
        simp [penalty,abs_of_nonpos (sub_nonpos.mpr le),min_eq_right le,min_eq_right h]
        ring
    have mi : 6*(∑ i ∈ range (B+1), ∑ j ∈ range (B+1), (min i j : ℕ) : ℚ) =
        B*(B+1:ℚ)*(2*B+1) := by exact_mod_cast min_sum B
    have tr := first_sum (B+1)
    push_cast at tr
    simp_rw [ev,add_div,sum_sub_distrib,sum_add_distrib,←sum_div,←mul_sum]
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [←mul_sum]
    have sign : 0 ≤ (B:ℚ)*(B+1)*((B:ℚ)-1) := by
      rcases B with _|B
      · simp
      · push_cast; ring_nf; positivity
    nlinarith only [mi, congrArg (fun z : ℚ => z*((B:ℚ)+1)) tr,sign]

  have sum_penalty {r q : ℕ} (hr : r ≠ 0) (hq : q.Prime) :
      (∑ c ∈ r.divisors, ∑ d ∈ r.divisors, penalty (c.factorization q) (d.factorization q)) ≤ 0 := by
    let v := ordCompl[q] r
    let B := r.factorization q
    have eq : q^B*v = r := Nat.ordProj_mul_ordCompl_eq_self r q
    have nd : ¬q ∣ v := Nat.not_dvd_ordCompl hq hr
    have uniform (f : ℕ → ℚ) : (∑ c ∈ r.divisors, f (c.factorization q)) =
        v.divisors.card * ∑ i ∈ range (B+1), f i := by
      conv_lhs => rw [←eq]
      rw [grid_sum hq nd]
      calc
        _ = ∑ _c ∈ v.divisors, ∑ i ∈ range (B+1), f i := by
          exact sum_congr rfl fun c hc => sum_congr rfl fun i _ => congrArg f
            (row_exp hq (Nat.pos_of_mem_divisors hc).ne' (row_not_dvd nd hc) i)
        _ = _ := by simp
    have inner (c : ℕ) := uniform (fun j => penalty (c.factorization q) j)
    simp_rw [inner,←mul_sum]
    rw [uniform (fun i => ∑ j ∈ range (B+1), penalty i j)]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (uniform_penalty B))

  have rates {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
      (hr : r ≠ 0) (pr : ¬p ∣ r) (A : ℕ) :
      leftScale (A+1:ℚ)*((a (p^A*r)).factorization p:ℚ) <
        rightScale (A+1:ℚ)*((a (p^(A+1)*r)).factorization p:ℚ) ∧
      rightScale (A+1:ℚ)*((a (p^(A+1)*r)).factorization q:ℚ) ≤
        leftScale (A+1:ℚ)*((a (p^A*r)).factorization q:ℚ) := by
    let t := A+1
    have ht : 0<t := Nat.succ_pos _
    let D := r.divisors
    have ne : D.Nonempty := ⟨r,Nat.mem_divisors_self r hr⟩
    have wc (c : ℕ) (hc : c ∈ D) (i : ℕ) : ((p^i*c).factorization p:ℚ) = i := by
      exact_mod_cast row_exp hp (Nat.pos_of_mem_divisors hc).ne' (row_not_dvd pr hc) i
    have wd (c : ℕ) (hc : c ∈ D) (i : ℕ) : ((p^i*c).factorization q:ℚ) = (c.factorization q:ℚ) := by
      simp [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.pos_of_mem_divisors hc).ne',
        hp.factorization_pow,pq.symm]
    have toP (k : ℕ) := factor_total hp pr k p _ wc
    have toQ (k : ℕ) := factor_total hp pr k q _ wd
    constructor
    · have a1 := sum_lt_sum_of_nonempty ne (fun c hc => sum_lt_sum_of_nonempty ne (fun d hd =>
        own_rate hp ht (Nat.pos_of_mem_divisors hc) (Nat.pos_of_mem_divisors hd)
          (row_not_dvd pr hc) (row_not_dvd pr hd)))
      simp only [←mul_sum] at a1
      dsimp only [t,D] at a1
      rw [←toP,←toP] at a1
      dsimp only [leftScale,rightScale] at a1 ⊢
      push_cast at a1
      linarith only [a1]
    · let v := fun c : ℕ => c.factorization q
      have a2 := sum_le_sum (s:=D) (fun c hc => sum_le_sum (s:=D) (fun d hd =>
        other_rate hp ht (Nat.pos_of_mem_divisors hc) (Nat.pos_of_mem_divisors hd)
          (row_not_dvd pr hc) (row_not_dvd pr hd) v))
      simp only [sum_sub_distrib,←mul_sum] at a2
      have sign := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (t:ℚ)^2*(t+1)^2 by positivity) (sum_penalty hr hq)
      dsimp only [t,D,v] at a2 sign
      rw [←toQ,←toQ] at a2
      dsimp only [leftScale,rightScale] at a2 ⊢
      push_cast at a2 sign
      linarith only [a2,sign]

  exact rates hp₀ hq₀ pq₀ r₀nz pr₀ A₀

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a220849.R1.H1.lean (via LTS Wiki)
-- The prime-power row and switch formulas below are due to @kelanok.
theorem compare_ratios {L R x y X Y : ℚ} (hr : 0 < R) (hx : 0 ≤ x)
    (hy : 0 < y) (hY : 0 < Y) (grow : L*x < R*X) (bound : R*Y ≤ L*y) : x/y < X/Y := by
  apply (div_lt_div_iff₀ hy hY).mpr
  apply (mul_lt_mul_iff_right₀ hr).mp
  linarith only [mul_lt_mul_of_pos_right grow hy, mul_le_mul_of_nonneg_left bound hx]


theorem separate_two {p q r A B C D : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    (hr : r ≠ 0) (pr : ¬p ∣ r) (qr : ¬q ∣ r) (ac : A < C) (db : D < B)
    (hD : 0 < D) :
    a (p^A*(q^B*r)) ≠ a (p^C*(q^D*r)) := by
  let ratioAt (p q n : ℕ) : ℚ :=
    ((a n).factorization p:ℚ) / ((a n).factorization q:ℚ)

  have denominator {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (qd : q ∣ n) :
      0 < ((a n).factorization q:ℚ) := by
    have mem : q ∈ (a n).primeFactors := by
      rw [OMA.R_oeis_a220849_R1.support (Nat.pos_of_ne_zero hn)]
      exact hq.mem_primeFactors qd hn
    rw [←Nat.support_factorization, Finsupp.mem_support_iff] at mem
    exact_mod_cast Nat.pos_of_ne_zero mem

  have rise {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
      (hr : r ≠ 0) (pr : ¬p ∣ r) (qr : q ∣ r) :
      StrictMono (fun A => ratioAt p q (p^A*r)) := by
    apply strictMono_nat_of_lt_succ
    intro A
    obtain ⟨grow,bound⟩ := coordinate_growth hp hq pq hr pr A
    have pos (k : ℕ) := denominator (mul_ne_zero (pow_ne_zero k hp.ne_zero) hr) hq
      (qr.trans (dvd_mul_left r (p^k)))
    exact compare_ratios (by positivity) (by positivity) (pos A) (pos (A+1)) grow bound

  have nondiv {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q) (nr : ¬p ∣ r)
      (B : ℕ) : ¬p ∣ q^B*r := fun h => (hp.dvd_mul.mp h).elim
        (fun u => pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow u))) nr

  have hpp := hp.pos
  have hqq := hq.pos
  have hrp := Nat.pos_of_ne_zero hr
  let m := p^A*(q^B*r)
  let n := p^C*(q^D*r)
  let v := p^C*(q^B*r)
  have qrB := (dvd_pow_self q (show B ≠ 0 by omega)).trans (dvd_mul_right (q^B) r)
  have prC := (dvd_pow_self p (show C ≠ 0 by omega)).trans (dvd_mul_right (p^C) r)
  have h1 : ratioAt p q m < ratioAt p q v :=
    rise hp hq pq (mul_ne_zero (pow_ne_zero _ hq.ne_zero) hr) (nondiv hp hq pq pr _) qrB ac
  have h2 := rise hq hp pq.symm (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hr)
    (nondiv hq hp pq.symm qr _) prC db
  change ratioAt q p (q^D*(p^C*r)) < ratioAt q p (q^B*(p^C*r)) at h2
  rw [show q^D*(p^C*r)=n by dsimp [n]; ring,show q^B*(p^C*r)=v by dsimp [v]; ring] at h2
  have pn : 0 < ((a n).factorization p:ℚ) := by
    apply denominator (by dsimp [n]; positivity) hp
    exact (dvd_pow_self p (by omega : C≠0)).trans (dvd_mul_right _ _)
  have pv : 0 < ((a v).factorization p:ℚ) := by
    apply denominator (by dsimp [v]; positivity) hp
    exact (dvd_pow_self p (by omega : C≠0)).trans (dvd_mul_right _ _)
  have qn : 0 < ((a n).factorization q:ℚ) := by
    apply denominator (by dsimp [n]; positivity) hq
    exact ((dvd_pow_self q hD.ne').trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
  have qv : 0 < ((a v).factorization q:ℚ) :=
    denominator (by dsimp [v]; positivity) hq (qrB.trans (dvd_mul_left _ _))
  have rev : ratioAt p q v < ratioAt p q n := by
    have xy := (div_lt_div_iff₀ pn pv).mp h2
    apply (div_lt_div_iff₀ qv qn).mpr
    linarith only [xy]
  intro eq
  change a m = a n at eq
  have impossible := h1.trans rev
  unfold ratioAt at impossible
  rw [eq] at impossible
  exact (lt_irrefl _ impossible)

theorem single_pair {m n p q : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (inc : m.factorization p < n.factorization p) (dec : n.factorization q < m.factorization q)
    (support : m.primeFactors = n.primeFactors)
    (rest : ∀ k, k ≠ p → k ≠ q → n.factorization k = m.factorization k) : a m ≠ a n := by
  have pq : p ≠ q := by rintro rfl; omega
  obtain ⟨r,hr,pr,qr,em,wm⟩ := two_decomp hm hp hq pq
  obtain ⟨s,hs,ps,qs,en,wn⟩ := two_decomp hn hp hq pq
  have sr : s=r := Nat.eq_of_factorization_eq hs hr (fun k => by
    rw [wm,wn]
    by_cases h : k=p ∨ k=q
    · simp [h]
    · exact (if_neg h).trans ((rest k (fun e => h (Or.inl e)) (fun e => h (Or.inr e))).trans (if_neg h).symm))
  subst s
  have hqm : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  rw [support,← Nat.support_factorization,Finsupp.mem_support_iff] at hqm
  have h := separate_two hp hq pq hr pr qr inc dec (Nat.pos_of_ne_zero hqm)
  rwa [←em,←en] at h

theorem gain_prime {m n p : ℕ} (inc : m.factorization p < n.factorization p) : p.Prime := by
  by_contra h
  simp [Nat.factorization_eq_zero_of_not_prime n h] at inc


/- Every positive fourth-power-free input is determined by its output, even among unrestricted inputs. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem fourth_power_free_input {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (free : ∀ p, p.Prime → m.factorization p ≤ 3) (eq : a m = a n) : m=n := by
  let weight (ps : List ℕ) (x : ℕ) := (ps.map (fun p => x.factorization p)).sum

  let box (as : List ℕ) (f : ℕ → ℕ) : ℕ :=
    as.foldr (fun (a : ℕ) (next : (ℕ → ℕ) → ℕ) g =>
      ∑ i ∈ range (a+1), next (fun j => g (i+j))) (fun g => g 0) f

  have weight_mul {p c : ℕ} (hp : p.Prime) (hc : c ≠ 0) (ps : List ℕ) (out : p ∉ ps) (i : ℕ) :
      weight ps (p^i*c) = weight ps c := by
    unfold weight
    congr 1
    apply List.map_congr_left
    intro q hq
    have ne : q ≠ p := fun he => out (he ▸ hq)
    simp [Nat.factorization_mul (pow_ne_zero i hp.ne_zero) hc, hp.factorization_pow, ne]

  have profile {n : ℕ} (hn : n ≠ 0) (ps : List ℕ) (nd : ps.Nodup) (pr : ∀ p ∈ ps, p.Prime) :
      ∃ r : ℕ, 0 < r ∧ ∀ f : ℕ → ℕ, (∑ d ∈ n.divisors, f (weight ps d)) =
        r * box (ps.map (fun p => n.factorization p)) f := by
    induction ps generalizing n with
    | nil =>
      refine ⟨n.divisors.card,divisor_count_pos hn,?_⟩
      simp [weight,box]
    | cons p ps ih =>
      have hp := pr p (by simp)
      let c := ordCompl[p] n
      let A := n.factorization p
      have eq : p^A*c=n := Nat.ordProj_mul_ordCompl_eq_self n p
      have pc := Nat.not_dvd_ordCompl hp hn
      have nc := (Nat.ordCompl_pos p hn).ne'
      obtain ⟨r,hr,he⟩ := ih nc nd.of_cons (fun q hq => pr q (by simp [hq]))
      have coeff : ps.map (fun q => c.factorization q) = ps.map (fun q => n.factorization q) := by
        apply List.map_congr_left
        intro q hq
        have ne : q ≠ p := fun h => nd.notMem (h ▸ hq)
        simp [c,Nat.factorization_ordCompl,ne]
      refine ⟨r,hr,fun f => ?_⟩
      conv_lhs => rw [←eq]
      rw [grid_sum hp pc]
      rw [sum_comm]
      simp only [List.map_cons,box,List.foldr_cons,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      calc
        _ = ∑ d ∈ c.divisors, f (i + weight ps d) := by
          refine sum_congr rfl fun d hd => ?_
          change f ((p^i*d).factorization p + weight ps (p^i*d)) = _
          rw [row_exp hp (Nat.pos_of_mem_divisors hd).ne' (row_not_dvd pc hd),
            weight_mul hp (Nat.pos_of_mem_divisors hd).ne' ps nd.notMem]
        _ = _ := by rw [←coeff]; exact he (fun j => f (i+j))

  have prefix_formula (ps : List ℕ) (n : ℕ) :
      weight ps (a n) =
        ∑ d ∈ n.divisors, ∑ e ∈ n.divisors, if d ≤ e then weight ps d else 0 := by
    induction ps with
    | nil => simp [weight]
    | cons p ps ih =>
      change (a n).factorization p + weight ps (a n) = _
      rw [prefix_weight, ih, ←sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [←sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      split <;> simp [*,weight]

  have upper_list {n : ℕ} (hn : n ≠ 0) (ps : List ℕ) (pr : ∀ p ∈ ps, p.Prime) :
      4*weight ps (a n) ≤ weight ps n*(n.divisors.card*(n.divisors.card+1)) := by
    induction ps with
    | nil => simp [weight]
    | cons p ps ih =>
      have h := ih (fun q hq => pr q (by simp [hq]))
      have b := (bands hn (pr p (by simp))).1
      change 4*((a n).factorization p+weight ps (a n)) ≤ (n.factorization p+weight ps n)*_
      nlinarith only [b,h]

  have collision_bound {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (eq : a m = a n)
      (ps : List ℕ) (nd : ps.Nodup) (pr : ∀ p ∈ ps, p.Prime) :
      let as := ps.map (fun p => n.factorization p)
      ∃ R : ℕ, 0<R ∧ n.divisors.card = R * box as (fun _ => 1) ∧
        2*(R^2*box as (fun i => box as (min i)) + R*box as id) ≤
          weight ps m*(m.divisors.card*(m.divisors.card+1)) := by
    dsimp only
    obtain ⟨R,hR,h⟩ := profile hn ps nd pr
    refine ⟨R,hR,by simpa using h (fun _ => 1),?_⟩
    have h1 := pair_identity n.divisors (weight ps)
    rw [←prefix_formula] at h1
    have v (d e : ℕ) : min (weight ps d) (weight ps e) ≤ weight ps (min d e) := by
      rcases le_total d e with hh|hh
      · rw [min_eq_left hh]; exact min_le_left _ _
      · rw [min_eq_right hh]; exact min_le_right _ _
    have h2 := sum_le_sum (s:=n.divisors) fun d _ => sum_le_sum (s:=n.divisors) fun e _ => v d e
    have inner (d : ℕ) := h (min (weight ps d))
    simp_rw [inner,←mul_sum] at h2
    have outer := h (fun i => box (ps.map fun p => n.factorization p) (min i))
    rw [outer] at h2
    have diag := h id
    change (∑ d ∈ n.divisors, weight ps d) = _ at diag
    rw [diag] at h1
    have u := upper_list hm ps pr
    rw [eq] at u
    nlinarith only [u,h1,h2]

  let volume (ps : List ℕ) (x : ℕ) := (ps.map (fun p => x.factorization p + 1)).prod

  have project_count {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (ps : List ℕ)
      (nd : ps.Nodup) (pr : ∀ p ∈ ps, p.Prime)
      (rest : ∀ k, k ∉ ps → n.factorization k ≤ m.factorization k) :
      n.divisors.card * volume ps m ≤ m.divisors.card * volume ps n := by
    induction ps generalizing m n with
    | nil =>
      have hd : n ∣ m := (Nat.factorization_le_iff_dvd hn hm).mp fun k => rest k (by simp)
      simpa [volume] using card_le_card (Nat.divisors_subset_of_dvd hm hd)
    | cons p ps ih =>
      have hp := pr p (by simp)
      have aux (x : ℕ) (hx : x ≠ 0) : x.divisors.card =
          (ordCompl[p] x).divisors.card*(x.factorization p+1) := by
        have h := row_card hp (Nat.not_dvd_ordCompl hp hx) (x.factorization p)
        rwa [Nat.ordProj_mul_ordCompl_eq_self] at h
      have as (x : ℕ) : volume ps (ordCompl[p] x) = volume ps x := by
        unfold volume
        congr 1
        apply List.map_congr_left
        intro k hk
        have ne : k ≠ p := fun h => nd.notMem (h ▸ hk)
        simp [Nat.factorization_ordCompl,ne]
      have inc (k : ℕ) (hk : k ∉ ps) :
          (ordCompl[p] n).factorization k ≤ (ordCompl[p] m).factorization k := by
        by_cases e : k=p
        · simp [Nat.factorization_ordCompl,e]
        · simpa [Nat.factorization_ordCompl,e] using rest k (by simp [e,hk])
      have h := ih (Nat.ordCompl_pos p hm).ne' (Nat.ordCompl_pos p hn).ne' nd.of_cons
        (fun q hq => pr q (by simp [hq])) inc
      rw [as,as] at h
      rw [aux n hn,aux m hm]
      change _ * ((m.factorization p+1)*volume ps m) ≤ _ * ((n.factorization p+1)*volume ps n)
      nlinarith only [Nat.mul_le_mul_right ((n.factorization p+1)*(m.factorization p+1)) h]

  have two_big {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (eq : a m = a n)
      (ht : m.divisors.card ≤ n.divisors.card) (cap : ∀ p, p.Prime → n.factorization p ≤ 3)
      (mn : ¬m ∣ n) (nm : ¬n ∣ m) (supp : m.primeFactors = n.primeFactors) : False := by
    obtain ⟨p,hp,inc⟩ := increasing_prime hm hn nm
    have classify {k : ℕ} (gain : m.factorization k < n.factorization k) :
        m.factorization k = 2 ∧ n.factorization k = 3 := by
      have hh := exponent_bound hm hn (gain_prime gain) ht eq
      have := cap k (gain_prime gain)
      omega
    obtain ⟨pm,pn⟩ := classify inc
    have no_gain (k : ℕ) (kp : k ≠ p) : n.factorization k ≤ m.factorization k := by
      by_contra! gain
      obtain ⟨km,kn⟩ := classify gain
      exact no_double_gain hm hn hp (gain_prime gain) kp.symm pm.le km.le pn kn ht eq
    obtain ⟨q,hq,loss⟩ := increasing_prime hn hm mn
    have pq : p ≠ q := by rintro rfl; omega
    apply single_pair hm hn hp hq inc loss supp _ eq
    intro k kp kq
    have le := no_gain k kp
    by_contra! ne
    have loss2 : n.factorization k < m.factorization k := lt_of_le_of_ne le ne
    have hk := gain_prime loss2
    have h := project_count hm hn [p,q,k] (by simp [pq,kp.symm,kq.symm])
      (by simp [hp,hq,hk]) (fun z hz => no_gain z (by intro e; subst z; simp at hz))
    simp only [volume,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,pm,pn] at h
    have hq3 := cap q hq
    have hk3 := cap k hk
    let mQ := m.factorization q
    let nQ := n.factorization q
    let mK := m.factorization k
    let nK := n.factorization k
    have q5 : 5*(nQ+1) ≤ 4*(mQ+1) := by dsimp [nQ,mQ]; omega
    have k5 : 5*(nK+1) ≤ 4*(mK+1) := by dsimp [nK,mK]; omega
    have prod := Nat.mul_le_mul q5 k5
    have mt := Nat.mul_le_mul_right ((2+1)*((mQ+1)*(mK+1))) ht
    have pos : 0 < m.divisors.card*((nQ+1)*(nK+1)) := by
      have := divisor_count_pos hm; positivity
    change n.divisors.card * ((2+1)*((mQ+1)*(mK+1))) ≤ m.divisors.card * ((3+1)*((nQ+1)*(nK+1))) at h
    nlinarith only [h,mt,Nat.mul_le_mul_left m.divisors.card prod,pos]

  /- Exact finite certificates for three increased exponents, each rising from 2 to 3 or from 3 to 4. -/
  have three_values (a b c : ℕ) (aa : a=3 ∨ a=4) (bb : b=3 ∨ b=4) (cc : c=3 ∨ c=4) :
      let L := [a,b,c]
      (a+b+c-3)*(box L (fun _ => 1))^2 <
          2*box L (fun i => box L (min i)) ∧
        (a+b+c-3)*box L (fun _ => 1) ≤ 2*box L id := by
    rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;> rcases cc with rfl|rfl <;> dsimp only [box] <;> decide

  have gain_type {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (eq : a m = a n)
      (ht : m.divisors.card ≤ n.divisors.card) (cap : ∀ p, p.Prime → m.factorization p ≤ 3)
      {p : ℕ} (inc : m.factorization p < n.factorization p) :
      (m.factorization p = 2 ∧ n.factorization p = 3) ∨ (m.factorization p = 3 ∧ n.factorization p = 4) := by
    have hp := gain_prime inc
    have := exponent_bound hm hn hp ht eq
    have := cap p hp
    omega

  have exclude_three {m n p q k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (eq : a m = a n)
      (ht : m.divisors.card ≤ n.divisors.card) (cap : ∀ p, p.Prime → m.factorization p ≤ 3)
      (pq : p ≠ q) (pk : p ≠ k) (qk : q ≠ k)
      (gp : m.factorization p < n.factorization p) (gq : m.factorization q < n.factorization q)
      (gk : m.factorization k < n.factorization k) : False := by
    have P := gain_type hm hn eq ht cap gp
    have Q := gain_type hm hn eq ht cap gq
    have K := gain_type hm hn eq ht cap gk
    let L := [n.factorization p,n.factorization q,n.factorization k]
    let V := box L fun _ => 1
    let M := box L fun i => box L (min i)
    let E := box L id
    let W := m.factorization p + m.factorization q + m.factorization k
    have B := three_values (n.factorization p) (n.factorization q) (n.factorization k)
      (by omega) (by omega) (by omega)
    dsimp only at B
    rw [show n.factorization p+n.factorization q+n.factorization k-3=W by dsimp [W]; omega] at B
    change W*V^2 < 2*M ∧ W*V ≤ 2*E at B
    obtain ⟨R,hR,t,mat⟩ := collision_bound hm hn eq [p,q,k] (by simp [pq,pk,qk])
      (by simp [gain_prime gp,gain_prime gq,gain_prime gk])
    change n.divisors.card = R*V at t
    change 2*(R^2*M+R*E) ≤ (m.factorization p+(m.factorization q+(m.factorization k+0)))*_ at mat
    rw [show m.factorization p+(m.factorization q+(m.factorization k+0))=W by dsimp [W]; ring] at mat
    have hs := Nat.mul_le_mul_left W (Nat.mul_le_mul ht (Nat.succ_le_succ ht))
    rw [t] at hs
    have big := Nat.mul_lt_mul_of_pos_left B.1 (pow_pos hR 2)
    have lin := Nat.mul_le_mul_left R B.2
    nlinarith only [big,lin,hs,mat]

  have one_loss {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
      (ht : m.divisors.card ≤ n.divisors.card) (cap : ∀ p, p.Prime → m.factorization p ≤ 3)
      (gs : List ℕ) (nd : gs.Nodup) (gp : ∀ p ∈ gs, m.factorization p < n.factorization p)
      (outside : ∀ p, p ∉ gs → n.factorization p ≤ m.factorization p)
      (bound : 3*volume gs n ≤ 5*volume gs m) {u v : ℕ}
      (lu : n.factorization u < m.factorization u) (lv : n.factorization v < m.factorization v) : u=v := by
    by_contra uv
    have ux : u ∉ gs := fun he => lu.not_ge (gp u he).le
    have vx : v ∉ gs := fun he => lv.not_ge (gp v he).le
    have hu := gain_prime lu
    have hv := gain_prime lv
    have U := cap u hu
    have V := cap v hv
    have proj := project_count hm hn (u::v::gs) (by simp [uv,ux,vx,nd])
      (by simpa [hu,hv] using (show ∀ p ∈ gs, p.Prime from fun p h => gain_prime (gp p h)))
      (fun k h => outside k (fun e => h (by simp [e])))
    let X := (m.factorization u+1)*(m.factorization v+1)*volume gs m
    let Y := (n.factorization u+1)*(n.factorization v+1)*volume gs n
    have ub : n.divisors.card*X ≤ m.divisors.card*Y := by
      simpa only [X,Y,volume,List.map_cons,List.prod_cons,Nat.mul_assoc] using proj
    have rat : 48*Y ≤ 45*X := by
      have z := Nat.mul_le_mul (Nat.mul_le_mul (show 4*(n.factorization u+1) ≤ 3*(m.factorization u+1) by omega)
        (show 4*(n.factorization v+1) ≤ 3*(m.factorization v+1) by omega)) bound
      dsimp only [X,Y]
      nlinarith only [z]
    have xh : 0<X := by
      have ez : 0<volume gs m := by
        unfold volume
        apply List.prod_pos
        intro i hi
        rw [List.mem_map] at hi
        obtain ⟨k,_,rfl⟩ := hi
        omega
      dsimp only [X]
      positivity
    have pos := Nat.mul_pos (divisor_count_pos hm) xh
    have low := Nat.mul_le_mul_right X ht
    nlinarith only [ub,low,Nat.mul_le_mul_left m.divisors.card rat,pos]

  have two_values {a b x y u v : ℕ}
      (ga : a=2 ∧ x=3 ∨ a=3 ∧ x=4) (gb : b=2 ∧ y=3 ∨ b=3 ∧ y=4)
      (hu : u ≤ 3) (hv : v < u) :
      let L := [x,y]
      let V := (a+1)*(b+1)*(u+1)
      let J := v+1
      let K := box L (fun _ => 1)
      V > K*J ∨ (a+b)*V^2 < 2*box L (fun i => box L (min i))*J^2 ∧
        (a+b)*V ≤ 2*box L id*J := by
    rcases ga with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases gb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      interval_cases u <;> interval_cases v <;> dsimp only [box] <;> decide

  have exclude_two {m n p q k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (eq : a m = a n)
      (ht : m.divisors.card ≤ n.divisors.card) (cap : ∀ p, p.Prime → m.factorization p ≤ 3)
      (pq : p ≠ q) (gp : m.factorization p < n.factorization p) (gq : m.factorization q < n.factorization q)
      (lk : n.factorization k < m.factorization k)
      (rest : ∀ z, z ∉ [p,q,k] → n.factorization z = m.factorization z) : False := by
    have P := gain_type hm hn eq ht cap gp
    have Q := gain_type hm hn eq ht cap gq
    have pk : p ≠ k := by rintro rfl; omega
    have qk : q ≠ k := by rintro rfl; omega
    have nd : [p,q,k].Nodup := by simp [pq,pk,qk]
    have pr : ∀ z ∈ [p,q,k], z.Prime := by simp [gain_prime gp,gain_prime gq,gain_prime lk]
    have cnt := le_antisymm (project_count hm hn _ nd pr (fun z h => (rest z h).le))
      (project_count hn hm _ nd pr (fun z h => (rest z h).ge))
    let x := n.factorization p
    let y := n.factorization q
    let V := (m.factorization p+1)*(m.factorization q+1)*(m.factorization k+1)
    let J := n.factorization k+1
    let K := box [x,y] (fun _ => 1)
    let M := box [x,y] (fun i => box [x,y] (min i))
    let E := box [x,y] id
    let W := m.factorization p+m.factorization q
    have kc : K = (x+1)*(y+1) := by simp [K,box]
    have ct : n.divisors.card*V = m.divisors.card*(K*J) := by
      rw [kc]
      simpa only [volume,V,x,y,J,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc] using cnt
    obtain ⟨R,hR,t,mat⟩ := collision_bound hm hn eq [p,q] (by simp [pq]) (by simp [gain_prime gp,gain_prime gq])
    change n.divisors.card = R*K at t
    change 2*(R^2*M+R*E) ≤ (m.factorization p+(m.factorization q+0))*_ at mat
    rw [add_zero] at mat
    change 2*(R^2*M+R*E) ≤ W*(m.divisors.card*(m.divisors.card+1)) at mat
    rw [t] at ct
    have kp : 0<K := by rw [kc]; positivity
    have exactRatio : m.divisors.card*J=R*V := by
      apply Nat.eq_of_mul_eq_mul_left kp
      nlinarith only [ct]
    have test := two_values P Q (cap k (gain_prime lk)) lk
    change V>K*J ∨ W*V^2 < 2*M*J^2 ∧ W*V ≤ 2*E*J at test
    rcases test with small|big
    · have s := Nat.mul_le_mul_right J ht
      rw [t] at s
      nlinarith only [s,exactRatio,Nat.mul_lt_mul_of_pos_left small hR]
    · have h1 := Nat.mul_lt_mul_of_pos_left big.1 (pow_pos hR 2)
      have h2 := Nat.mul_le_mul_left (R*J) big.2
      have sqr := congrArg (fun z : ℕ => W*z^2) exactRatio
      have lin := congrArg (fun z : ℕ => W*z*J) exactRatio
      nlinarith only [h1,h2,sqr,lin,Nat.mul_le_mul_right (J^2) mat]

  have small_side {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (eq : a m = a n)
      (ht : m.divisors.card ≤ n.divisors.card) (cap : ∀ p, p.Prime → m.factorization p ≤ 3)
      (mn : ¬m ∣ n) (nm : ¬n ∣ m) (supp : m.primeFactors = n.primeFactors) : False := by
    obtain ⟨p,hp,gp⟩ := increasing_prime hm hn nm
    obtain ⟨k,hk,lk⟩ := increasing_prime hn hm mn
    by_cases more : ∃ q, q ≠ p ∧ m.factorization q < n.factorization q
    · obtain ⟨q,qp,gq⟩ := more
      have outside (z : ℕ) (hz : z ∉ [p,q]) : n.factorization z ≤ m.factorization z := by
        by_contra! gz
        have zz : p ≠ z ∧ q ≠ z := by simpa [ne_comm] using hz
        exact exclude_three hm hn eq ht cap qp.symm zz.1 zz.2 gp gq gz
      have bound : 3*volume [p,q] n ≤ 5*volume [p,q] m := by
        simp only [volume,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
        rcases gain_type hm hn eq ht cap gp with ⟨mp,np⟩|⟨mp,np⟩ <;>
          rcases gain_type hm hn eq ht cap gq with ⟨mq,nq⟩|⟨mq,nq⟩
        · exact False.elim (no_double_gain hm hn hp (gain_prime gq) qp.symm mp.le mq.le np nq ht eq)
        all_goals rw [mp,mq,np,nq] <;> decide
      have loss {z : ℕ} (hz : n.factorization z < m.factorization z) : k=z := one_loss hm hn ht cap [p,q] (by simp [qp.symm])
        (by simpa using And.intro gp gq) outside bound lk hz
      apply exclude_two hm hn eq ht cap qp.symm gp gq lk
      intro z hz
      have nmem : z ∉ [p,q] := fun h => hz (by simp only [List.mem_cons] at h ⊢; tauto)
      have le := outside z nmem
      by_contra! h
      have kz := loss (lt_of_le_of_ne le h)
      apply hz
      simp [←kz]
    · have outside (z : ℕ) (hz : z ∉ [p]) : n.factorization z ≤ m.factorization z := by
        by_contra! gz
        exact more ⟨z,by simpa using hz,gz⟩
      have bound : 3*volume [p] n ≤ 5*volume [p] m := by
        simp only [volume,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
        rcases gain_type hm hn eq ht cap gp with ⟨mp,np⟩|⟨mp,np⟩ <;> omega
      apply single_pair hm hn hp hk gp lk supp _ eq
      intro z zp zk
      have le := outside z (by simpa using zp)
      by_contra! h
      exact zk (one_loss hm hn ht cap [p] (by simp) (by simpa using gp) outside bound (lt_of_le_of_ne le h) lk)

  by_contra ne
  have not_dvd {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (ne : x≠y) (eq : a x = a y) : ¬x ∣ y := by
    intro h
    exact (OMA.R_oeis_a220849_R1.strict_of_dvd hx (lt_of_le_of_ne (Nat.le_of_dvd hy h) ne) h).ne eq
  have mn := not_dvd hm hn ne eq
  have nm := not_dvd hn hm (Ne.symm ne) eq.symm
  have supp : m.primeFactors=n.primeFactors := by
    rw [←OMA.R_oeis_a220849_R1.support hm,eq,OMA.R_oeis_a220849_R1.support hn]
  rcases le_total m.divisors.card n.divisors.card with ht|ht
  · exact small_side hm.ne' hn.ne' eq ht free mn nm supp
  · exact two_big hn.ne' hm.ne' eq.symm ht free nm mn supp.symm

/- A collision bounds the difference of the centred prime exponents by the
weighted difference of the two divisor-ratio histograms. -/
set_option maxHeartbeats 1800000 in
theorem collision_necessary {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime)
    (eq : a m = a n) :
    let key (z : ℕ × ℕ) := (z.1 / z.1.gcd z.2, z.2 / z.1.gcd z.2)
    let pairs (v : ℕ) := v.divisors ×ˢ v.divisors
    let multiplicity (v : ℕ) (z : ℕ × ℕ) : ℤ := ((pairs v).filter (fun u => key u = z)).card
    let centre (v q : ℕ) : ℤ := (v.divisors.card : ℤ) * (v.divisors.card + 1) * (v.factorization q : ℤ)
    let s := (pairs m).image key ∪ (pairs n).image key
    |centre n p - centre m p| ≤ ∑ z ∈ s, |multiplicity n z - multiplicity m z| *
      |(z.1.factorization p : ℤ) - z.2.factorization p| := by
  intro key pairs multiplicity centre s
  let tilt (p x y : ℕ) : ℤ :=
    if x ≤ y then (y.factorization p : ℤ) - x.factorization p
    else (x.factorization p : ℤ) - y.factorization p
  have centred {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
      4 * ((a n).factorization p : ℤ) =
        (n.divisors.card : ℤ) * (n.divisors.card + 1) * (n.factorization p : ℤ) -
        ∑ x ∈ n.divisors, ∑ y ∈ n.divisors, tilt p x y := by
    let D := n.divisors
    let f (d : ℕ) : ℤ := d.factorization p
    have dr : 2 * (∑ x ∈ n.divisors, x.factorization p) =
        n.divisors.card * n.factorization p := by
      let c := ordCompl[p] n
      let e := n.factorization p
      have h : p^e*c=n := Nat.ordProj_mul_ordCompl_eq_self n p
      have nd : ¬p ∣ c := Nat.not_dvd_ordCompl hp hn
      have ds := diag_sum hp nd e
      have dc := row_card hp nd e
      rw [h] at ds dc
      rw [ds, dc]
      dsimp only [e]
      ring
    have diag : 2 * (∑ x ∈ D, f x) = (D.card : ℤ)*f n := by
      dsimp only [D, f]
      exact_mod_cast dr
    have pn := pair_identity D (fun x => x.factorization p)
    change 2 * (∑ x ∈ n.divisors, ∑ y ∈ n.divisors,
      if x ≤ y then x.factorization p else 0) = _ at pn
    rw [← prefix_weight] at pn
    have pair : 2*((a n).factorization p : ℤ) =
        (∑ x ∈ D, ∑ y ∈ D, f (min x y)) + ∑ x ∈ D, f x := by
      dsimp only [f]
      exact_mod_cast pn
    have cell (x y : ℕ) : tilt p x y = f x + f y - 2 * f (min x y) := by
      rcases le_total x y with h|h
      · rw [min_eq_left h]; simp only [tilt, if_pos h]; dsimp [f]; ring
      · rw [min_eq_right h]; dsimp only [tilt]
        split_ifs with h'
        · have := le_antisymm h h'; subst y; ring
        · dsimp [f]; ring
    have sumTilt : (∑ x ∈ D, ∑ y ∈ D, tilt p x y) =
        2 * D.card * (∑ x ∈ D, f x) - 2 * (∑ x ∈ D, ∑ y ∈ D, f (min x y)) := by
      simp only [cell, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
        nsmul_eq_mul]
      ring
    change _ = (D.card : ℤ) * (D.card + 1) * f n - _
    rw [show n.divisors = D from rfl, sumTilt]
    nlinarith only [pair,diag,congrArg (fun x : ℤ => (D.card : ℤ)*x) diag]
  have tilt_scale {c x y : ℕ} (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (p : ℕ) :
      tilt p (c*x) (c*y) = tilt p x y := by
    simp only [tilt, Nat.mul_le_mul_left_iff (Nat.pos_of_ne_zero hc),
      Nat.factorization_mul hc hx, Nat.factorization_mul hc hy, Finsupp.add_apply, Nat.cast_add]
    split <;> ring
  have tilt_key {z : ℕ × ℕ} (hx : 0 < z.1) (hy : 0 < z.2) (p : ℕ) :
      tilt p (key z).1 (key z).2 = tilt p z.1 z.2 := by
    let c := z.1.gcd z.2
    have a : c * (key z).1 = z.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have b : c * (key z).2 = z.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have pos : c ≠ 0 := (Nat.gcd_pos_of_pos_left _ hx).ne'
    have px : (key z).1 ≠ 0 := fun h => by rw [h, mul_zero] at a; omega
    have py : (key z).2 ≠ 0 := fun h => by rw [h, mul_zero] at b; omega
    simpa only [a,b] using (tilt_scale pos px py p).symm
  have grouped {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (s : Finset (ℕ × ℕ))
      (cover : ∀ u ∈ pairs n, key u ∈ s) :
      4 * ((a n).factorization p : ℤ) = centre n p -
        ∑ z ∈ s, multiplicity n z * tilt p z.1 z.2 := by
    rw [centred hn hp]
    apply congrArg (fun v : ℤ => centre n p - v)
    have hh := sum_fiberwise_of_maps_to' cover (fun z => tilt p z.1 z.2)
    simp only [sum_const, nsmul_eq_mul] at hh
    change _ = ∑ z ∈ s, _ * _
    rw [show (∑ z ∈ s, multiplicity n z * tilt p z.1 z.2) = _ from hh]
    rw [← sum_product']
    apply sum_congr rfl
    intro z hz
    exact (tilt_key (Nat.pos_of_mem_divisors (mem_product.mp hz).1)
      (Nat.pos_of_mem_divisors (mem_product.mp hz).2) p).symm
  have M := grouped hm hp s (fun u h => mem_union_left _ (mem_image_of_mem key h))
  have N := grouped hn hp s (fun u h => mem_union_right _ (mem_image_of_mem key h))
  rw [eq] at M
  have e : centre n p - centre m p =
      ∑ z ∈ s, (multiplicity n z - multiplicity m z) * tilt p z.1 z.2 := by
    simp only [sub_mul, sum_sub_distrib]
    omega
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro z hz
  rw [abs_mul]
  have t : |tilt p z.1 z.2| = |(z.1.factorization p : ℤ) - z.2.factorization p| := by
    unfold tilt
    split
    · exact abs_sub_comm _ _
    · rfl
  rw [t]

theorem ordered (h1 : H1) (h2 : H2) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (mn : ¬m ∣ n) (nm : ¬n ∣ m) (supp : m.primeFactors = n.primeFactors)
    (many : 3 ≤ m.primeFactors.card) (ht : m.divisors.card ≤ n.divisors.card)
    (eq : a m = a n) : False := by
  have changes : ∀ u v : ℕ, ∃ k, k ≠ u ∧ k ≠ v ∧ m.factorization k ≠ n.factorization k := by
    intro u v
    by_contra! same
    obtain ⟨p,hp,gp⟩ := increasing_prime hm.ne' hn.ne' nm
    obtain ⟨q,hq,lq⟩ := increasing_prime hn.ne' hm.ne' mn
    have pq : p ≠ q := by rintro rfl; omega
    have pmem : p=u ∨ p=v := by
      by_contra! h
      exact gp.ne (same p h.1 h.2)
    have qmem : q=u ∨ q=v := by
      by_contra! h
      exact lq.ne' (same q h.1 h.2)
    apply single_pair hm.ne' hn.ne' hp hq gp lq supp _ eq
    intro k kp kq
    rcases pmem with rfl|rfl <;> rcases qmem with h|h <;> subst_vars <;>
      first | contradiction | exact (same k kp kq).symm | exact (same k kq kp).symm
  have mc : ∃ p, p.Prime ∧ 4 ≤ m.factorization p := by
    by_contra! h
    exact mn ((fourth_power_free_input hm hn (fun p hp => by have := h p hp; omega) eq) ▸ dvd_rfl)
  have nc : ∃ p, p.Prime ∧ 4 ≤ n.factorization p := by
    by_contra! h
    exact nm ((fourth_power_free_input hn hm (fun p hp => by have := h p hp; omega) eq.symm) ▸ dvd_rfl)
  have eb := fun (p : ℕ) (hp : p.Prime) => exponent_bound hm.ne' hn.ne' hp ht eq
  rcases lt_or_eq_of_le ht with lt|same
  · obtain ⟨p,hp,inc⟩ := increasing_prime hm.ne' hn.ne' nm
    exact h2 m n hm hn mn nm supp many lt (count_band hm.ne' hn.ne' hp ht inc eq) mc nc eb changes (fun _ hp => collision_necessary hm.ne' hn.ne' hp eq) eq
  · exact h1 m n hm hn mn nm supp many same mc nc
      (fun p hp => ⟨eb p hp, exponent_bound hn.ne' hm.ne' hp same.ge eq.symm⟩) changes (fun _ hp => collision_necessary hm.ne' hn.ne' hp eq) eq

theorem main : H1 → H2 → OMA.R_oeis_a220849_R1.H2 := by
  intro h1 h2 m n hm lt mn supp many _ _ eq
  have hn := hm.trans lt
  have nm : ¬n ∣ m := fun hd => lt.not_ge (Nat.le_of_dvd hm hd)
  rcases le_total m.divisors.card n.divisors.card with ht|ht
  · exact ordered h1 h2 hm hn mn nm supp many ht eq
  · exact ordered h1 h2 hn hm nm mn supp.symm (supp ▸ many) ht eq.symm

end OMA.R_oeis_a220849_R1_H2_R1
