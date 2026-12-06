import OMAReductions.R_oeis_a377224_R1_H3_R1_H1_R1
import Mathlib

/-!
# Legendre's three-square theorem (sufficiency direction)

For `20 n + 2` (which is `2 mod 4`) we use the `n ≡ 2 (mod 4)` case of Legendre: every natural number that is not of the form `4 ^ e * (8 * k + 7)` is a sum of three squares.

The proof follows the classical Gauss–Dirichlet argument via ternary quadratic forms.

* **Reduction theory** (`main_forms`).  A positive definite integral ternary form
  `a x² + b y² + c z² + 2 r y z + 2 s x z + 2 t x y` of determinant `1` only takes values that
  are sums of three squares.  This is a descent on the leading coefficient `a`: a binary
  reduction in the variables `y, z` (`binred`) makes `P = a b - t²` satisfy `3 P² ≤ 4 a`, a shift
  of `x` makes `|2 t| ≤ a`, and then either `a = 1` (and the form is visibly a sum of three
  squares) or `b < a` and one swaps `x` and `y`.
* **Construction of a form representing `n`** (`three_sq_of_dvd`).  If `d > 0` and `-d` is a
  square modulo `d n - 1 > 0`, then the form with matrix `[[a, t, 1], [t, d n - 1, 0], [1, 0, n]]`
  has determinant `1` and represents `n`.
* **Arithmetic** (`three_sq_even`, `three_sq_odd`).  Dirichlet's theorem on primes in arithmetic
  progressions produces a prime `p` with `d n - 1 = p` (for `n ≡ 2 mod 4`) or `d n - 1 = 2 p`
  (for `n ≡ 1, 3, 5 mod 8`), and quadratic reciprocity for the Jacobi symbol shows that `-d` is a
  square modulo `p`.
* Finally factors of `4` are stripped off by induction.
-/

namespace OMALegendre3SqB

/-- The ternary quadratic form with coefficients `a b c r s t`. -/
def Q (a b c r s t x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * r * y * z + 2 * s * x * z + 2 * t * x * y

/-- Positive definite of determinant one (Sylvester's criterion). -/
def Good (a b c r s t : ℤ) : Prop :=
  0 < a ∧ 0 < a * b - t ^ 2 ∧
    a * b * c + 2 * r * s * t - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 1

/-- Every value of the form is a sum of three squares. -/
def S (a b c r s t : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, Q a b c r s t x y z = u ^ 2 + v ^ 2 + w ^ 2

theorem exists_round (q P : ℤ) (hP : 0 < P) :
    ∃ k : ℤ, -P ≤ 2 * (q + k * P) ∧ 2 * (q + k * P) ≤ P := by
  refine ⟨-((2 * q + P) / (2 * P)), ?_, ?_⟩
  · have h1 := Int.emod_add_mul_ediv (2 * q + P) (2 * P)
    have h2 := Int.emod_nonneg (2 * q + P) (by omega : 2 * P ≠ 0)
    nlinarith
  · have h1 := Int.emod_add_mul_ediv (2 * q + P) (2 * P)
    have h3 := Int.emod_lt_of_pos (2 * q + P) (by omega : 0 < 2 * P)
    nlinarith

/-- Binary reduction in the last two variables: keeping `a` fixed, one can reach
`3 (a b - t²)² ≤ 4 a`. -/
theorem binred : ∀ (m : ℕ) (a b c r s t : ℤ), Good a b c r s t → (a * b - t ^ 2).toNat = m →
    ∃ b' c' r' s' t' : ℤ, Good a b' c' r' s' t' ∧ 3 * (a * b' - t' ^ 2) ^ 2 ≤ 4 * a ∧
      (S a b' c' r' s' t' → S a b c r s t) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b c r s t hg hm
    obtain ⟨ha, hP, hdet⟩ := hg
    obtain ⟨k, hk1, hk2⟩ := exists_round (a * r - s * t) (a * b - t ^ 2) hP
    have hdet1 : a * b * (c + 2 * k * r + k ^ 2 * b) + 2 * (r + k * b) * (s + k * t) * t
        - a * (r + k * b) ^ 2 - b * (s + k * t) ^ 2 - (c + 2 * k * r + k ^ 2 * b) * t ^ 2 = 1 := by
      rw [← hdet]; ring
    have hS1 : S a b (c + 2 * k * r + k ^ 2 * b) (r + k * b) (s + k * t) t → S a b c r s t := by
      intro h x y z
      obtain ⟨u, v, w, e⟩ := h x (y - k * z) z
      exact ⟨u, v, w, by rw [← e]; unfold Q; ring⟩
    have hq : a * (r + k * b) - (s + k * t) * t = (a * r - s * t) + k * (a * b - t ^ 2) := by ring
    have hid : (a * b - t ^ 2) * (a * (c + 2 * k * r + k ^ 2 * b) - (s + k * t) ^ 2)
        - (a * (r + k * b) - (s + k * t) * t) ^ 2 = a := by
      linear_combination a * hdet1
    rw [hq] at hid
    generalize hc1 : c + 2 * k * r + k ^ 2 * b = c1 at *
    generalize hr1 : r + k * b = r1 at *
    generalize hs1 : s + k * t = s1 at *
    generalize hq1 : (a * r - s * t) + k * (a * b - t ^ 2) = q1 at *
    by_cases hlt : a * c1 - s1 ^ 2 < a * b - t ^ 2
    · have hR : 0 < a * c1 - s1 ^ 2 := by
        by_contra hneg
        push Not at hneg
        nlinarith [sq_nonneg q1, mul_nonneg hP.le (neg_nonneg.mpr hneg)]
      have hlt' : (a * c1 - s1 ^ 2).toNat < m := by
        rw [← hm]; omega
      obtain ⟨b', c', r', s', t', hg', hb', hS'⟩ :=
        ih _ hlt' a c1 b r1 t s1 ⟨ha, hR, by linarith⟩ rfl
      refine ⟨b', c', r', s', t', hg', hb', fun h => hS1 ?_⟩
      intro x y z
      obtain ⟨u, v, w, e⟩ := hS' h x z y
      exact ⟨u, v, w, by rw [← e]; unfold Q; ring⟩
    · refine ⟨b, c1, r1, s1, t, ⟨ha, hP, hdet1⟩, ?_, hS1⟩
      push Not at hlt
      have h4 : 4 * q1 ^ 2 ≤ (a * b - t ^ 2) ^ 2 := by nlinarith
      have h5 : (a * b - t ^ 2) ^ 2 ≤ (a * b - t ^ 2) * (a * c1 - s1 ^ 2) := by nlinarith
      nlinarith

/-- A positive definite integral ternary form of determinant one only represents sums of
three squares. -/
theorem main_forms : ∀ (n : ℕ) (a b c r s t : ℤ), Good a b c r s t → a.toNat = n →
    S a b c r s t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b0 c0 r0 s0 t0 hg0 hn
    obtain ⟨b, c, r, s, t, hg, hb, hS⟩ := binred _ a b0 c0 r0 s0 t0 hg0 rfl
    apply hS
    obtain ⟨ha, hP, hdet⟩ := hg
    obtain ⟨k, hk1, hk2⟩ := exists_round t a ha
    have hS1 : S a (b + 2 * k * t + k ^ 2 * a) c (r + k * s) s (t + k * a) → S a b c r s t := by
      intro h x y z
      obtain ⟨u, v, w, e⟩ := h (x - k * y) y z
      exact ⟨u, v, w, by rw [← e]; unfold Q; ring⟩
    apply hS1
    have hPe : a * (b + 2 * k * t + k ^ 2 * a) - (t + k * a) ^ 2 = a * b - t ^ 2 := by ring
    have hdet1 : a * (b + 2 * k * t + k ^ 2 * a) * c + 2 * (r + k * s) * s * (t + k * a)
        - a * (r + k * s) ^ 2 - (b + 2 * k * t + k ^ 2 * a) * s ^ 2 - c * (t + k * a) ^ 2 = 1 := by
      rw [← hdet]; ring
    rw [← hPe] at hb hP
    generalize b + 2 * k * t + k ^ 2 * a = b2 at *
    generalize r + k * s = r2 at *
    generalize t + k * a = t2 at *
    by_cases ha1 : a = 1
    · subst ha1
      have ht2 : t2 = 0 := by omega
      subst ht2
      have hb2 : b2 = 1 := by nlinarith
      subst hb2
      intro x y z
      refine ⟨x + s * z, y + r2 * z, z, ?_⟩
      unfold Q
      linear_combination z ^ 2 * hdet1
    · have ha2 : 2 ≤ a := by omega
      have h4 : 4 * t2 ^ 2 ≤ a ^ 2 := by nlinarith
      have hlt : b2 < a := by
        by_contra hge
        push Not at hge
        have h5 : a ^ 2 ≤ a * b2 := by nlinarith
        have h6 : 3 * a ^ 2 ≤ 4 * (a * b2 - t2 ^ 2) := by linarith
        have h7 : 3 ≤ a * b2 - t2 ^ 2 := by nlinarith
        nlinarith
      have hb2 : 0 < b2 := by
        by_contra hneg
        push Not at hneg
        nlinarith [sq_nonneg t2, mul_nonneg ha.le (neg_nonneg.mpr hneg)]
      have hlt' : b2.toNat < n := by rw [← hn]; omega
      have := ih _ hlt' b2 a c s r2 t2 ⟨hb2, by linarith, by linarith⟩ rfl
      intro x y z
      obtain ⟨u, v, w, e⟩ := this y x z
      exact ⟨u, v, w, by rw [← e]; unfold Q; ring⟩

/-- If `-d` is a square modulo `d n - 1`, then `n` is a sum of three squares. -/
theorem three_sq_of_dvd (n d t : ℤ) (hd : 0 < d) (hb : 0 < d * n - 1)
    (hdiv : d * n - 1 ∣ t ^ 2 + d) : ∃ u v w : ℤ, n = u ^ 2 + v ^ 2 + w ^ 2 := by
  obtain ⟨a, ha⟩ := hdiv
  have hapos : 0 < a := by
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg t, mul_nonneg hb.le (neg_nonneg.mpr hneg)]
  have hgood : Good a (d * n - 1) n 0 1 t :=
    ⟨hapos, by linarith, by linear_combination (-n) * ha⟩
  obtain ⟨u, v, w, e⟩ := main_forms _ _ _ _ _ _ _ hgood rfl 0 0 1
  exact ⟨u, v, w, by rw [← e]; unfold Q; ring⟩

open NumberTheorySymbols in
theorem exists_sq_add (p d : ℕ) [Fact p.Prime] (h : J(-(d : ℤ) | p) = 1) :
    ∃ t : ℤ, (p : ℤ) ∣ t ^ 2 + d := by
  obtain ⟨y, hy⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  refine ⟨(y.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hy ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination -hy

open NumberTheorySymbols in
theorem jacobi_even (p d : ℕ) (hp4 : p % 4 = 1) (hd4 : d % 4 = 1) (hdvd : d ∣ p + 1) :
    J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpodd, ZMod.χ₄_nat_one_mod_four hp4, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpodd]
  have hmod : ((p : ℕ) : ℤ) % (d : ℤ) = (-1) % (d : ℤ) := by
    have h1 : (d : ℤ) ∣ (p : ℤ) + 1 := by exact_mod_cast hdvd
    exact (Int.modEq_iff_dvd.mpr (by simpa [neg_add, sub_eq_add_neg, add_comm] using h1.neg_right) :
      (p : ℤ) ≡ -1 [ZMOD (d : ℤ)])
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hdodd, ZMod.χ₄_nat_one_mod_four hd4]

open NumberTheorySymbols in
theorem jacobi_odd (p d : ℕ) (hd8 : d % 8 = 1 ∨ d % 8 = 3) (hdvd : d ∣ 2 * p + 1)
    (hp4 : p % 4 = 1 ∨ (p % 4 = 3 ∧ d % 4 = 3)) :
    J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hmod : (-2 * (p : ℤ)) % (d : ℤ) = 1 % (d : ℤ) := by
    have h1 : (d : ℤ) ∣ 2 * (p : ℤ) + 1 := by exact_mod_cast hdvd
    exact (Int.modEq_iff_dvd.mpr (by simpa [sub_eq_add_neg, add_comm] using h1) :
      (-2 * (p : ℤ)) ≡ 1 [ZMOD (d : ℤ)])
  have h2 : J(-2 | d) = 1 := by
    rw [jacobiSym.at_neg_two hdodd, ZMod.χ₈'_nat_eq_if_mod_eight]
    rw [if_neg (by omega), if_pos hd8]
  have hpd : J((p : ℤ) | d) = 1 := by
    have := jacobiSym.mod_left' hmod
    rw [jacobiSym.mul_left, h2, one_mul, jacobiSym.one_left] at this
    exact this
  rw [jacobiSym.neg _ hpodd]
  rcases hp4 with hp4 | ⟨hp4, hd4⟩
  · rw [ZMod.χ₄_nat_one_mod_four hp4, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd, hpd]
  · rw [ZMod.χ₄_nat_three_mod_four hp4,
      jacobiSym.quadratic_reciprocity_three_mod_four hd4 hp4, hpd]
    norm_num

/-- The case `n ≡ 2 (mod 4)`. -/
theorem three_sq_even (n : ℕ) (hn : n % 4 = 2) : ∃ u v w : ℤ, (n : ℤ) = u ^ 2 + v ^ 2 + w ^ 2 := by
  have hcop : (n - 1).Coprime (4 * n) := by
    have h1 : (n - 1).Coprime n := by
      rw [Nat.coprime_comm]
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this]
      simp
    have h2 : (n - 1).Coprime 4 := by
      have : (n - 1).Coprime 2 := by
        rw [Nat.coprime_comm, Nat.coprime_two_left]
        exact Nat.odd_iff.mpr (by omega)
      exact Nat.Coprime.mul_right this this
    exact Nat.Coprime.mul_right h2 h1
  obtain ⟨p, hpgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (4 * n) (by omega : 4 * n ≠ 0) hcop
  have hmod' : p % (4 * n) = n - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have hdiv := Nat.div_add_mod p (4 * n)
  rw [hmod'] at hdiv
  set v := p / (4 * n) with hv
  have hdn : (4 * v + 1) * n = p + 1 := by
    have : 4 * n * v + (n - 1) + 1 = (4 * v + 1) * n := by
      have : n - 1 + 1 = n := by omega
      rw [add_assoc, this]; ring
    omega
  have hp4 : p % 4 = 1 := by
    have : 4 * (n * v) + (n - 1) = p := by rw [← hdiv]; ring
    omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := exists_sq_add p (4 * v + 1)
    (jacobi_even p (4 * v + 1) hp4 (by omega) ⟨n, hdn.symm⟩)
  have hb : ((4 * v + 1 : ℕ) : ℤ) * n - 1 = p := by
    have : (((4 * v + 1) * n : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hdn]
    push_cast at this ⊢
    linarith
  exact three_sq_of_dvd n ((4 * v + 1 : ℕ) : ℤ) t (by positivity)
    (by rw [hb]; exact_mod_cast hp.pos) (by rw [hb]; exact ht)

/-- The odd case: `c = 1` for `n ≡ 3 (mod 8)` and `c = 3` for `n ≡ 1 (mod 4)`. -/
theorem three_sq_odd (n c : ℕ)
    (hn : (c = 3 ∧ n % 8 = 1) ∨ (c = 1 ∧ n % 8 = 3) ∨ (c = 3 ∧ n % 8 = 5)) :
    ∃ u v w : ℤ, (n : ℤ) = u ^ 2 + v ^ 2 + w ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * m + 1 = c * n := by
    rcases hn with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨(3 * n - 1) / 2, by omega⟩
    · exact ⟨(1 * n - 1) / 2, by omega⟩
    · exact ⟨(3 * n - 1) / 2, by omega⟩
  have hnpos : 0 < n := by omega
  have hm4 : m % 4 = 1 ∨ (m % 4 = 3 ∧ c = 3) := by
    rcases hn with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  have hcop : m.Coprime (4 * n) := by
    have h1 : m.Coprime n := by
      rw [← Nat.isCoprime_iff_coprime]
      refine ⟨-2, c, ?_⟩
      have : ((2 * m + 1 : ℕ) : ℤ) = ((c * n : ℕ) : ℤ) := by rw [hm]
      push_cast at this
      linarith
    have h2 : m.Coprime 4 := by
      have : m.Coprime 2 := by
        rw [Nat.coprime_comm, Nat.coprime_two_left]
        exact Nat.odd_iff.mpr (by omega)
      exact Nat.Coprime.mul_right this this
    exact Nat.Coprime.mul_right h2 h1
  obtain ⟨p, hpgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (4 * n) (by omega : 4 * n ≠ 0) hcop
  have hmlt : m < 4 * n := by
    rcases hn with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  have hmod' : p % (4 * n) = m := by
    rw [hmod, Nat.mod_eq_of_lt hmlt]
  have hdiv := Nat.div_add_mod p (4 * n)
  rw [hmod'] at hdiv
  set v := p / (4 * n) with hv
  have hdn : (8 * v + c) * n = 2 * p + 1 := by
    have : 2 * (4 * n * v + m) + 1 = (8 * v + c) * n := by
      have : 2 * (4 * n * v + m) + 1 = 8 * v * n + (2 * m + 1) := by ring
      rw [this, hm]; ring
    omega
  have hp4 : p % 4 = m % 4 := by
    have : 4 * (n * v) + m = p := by rw [← hdiv]; ring
    omega
  have hc : c = 1 ∨ c = 3 := by omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t0, ht0⟩ := exists_sq_add p (8 * v + c)
    (jacobi_odd p (8 * v + c) (by omega) ⟨n, hdn.symm⟩ (by omega))
  have hpodd : (p : ℤ) % 2 = 1 := by omega
  have hdodd : ((8 * v + c : ℕ) : ℤ) % 2 = 1 := by omega
  obtain ⟨t, htodd, ht⟩ : ∃ t : ℤ, t % 2 = 1 ∧ (p : ℤ) ∣ t ^ 2 + ((8 * v + c : ℕ) : ℤ) := by
    by_cases h : t0 % 2 = 1
    · exact ⟨t0, h, ht0⟩
    · refine ⟨t0 + p, by omega, ?_⟩
      have : (t0 + p) ^ 2 + ((8 * v + c : ℕ) : ℤ)
          = (t0 ^ 2 + ((8 * v + c : ℕ) : ℤ)) + p * (2 * t0 + p) := by ring
      rw [this]
      exact dvd_add ht0 (dvd_mul_right _ _)
  have hb : ((8 * v + c : ℕ) : ℤ) * n - 1 = 2 * p := by
    have : (((8 * v + c) * n : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hdn]
    push_cast at this ⊢
    linarith
  have h2dvd : (2 : ℤ) ∣ t ^ 2 + ((8 * v + c : ℕ) : ℤ) := by
    generalize ((8 * v + c : ℕ) : ℤ) = d at hdodd ⊢
    obtain ⟨i, rfl⟩ : ∃ i, t = 2 * i + 1 := ⟨t / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j + 1 := ⟨d / 2, by omega⟩
    exact ⟨2 * i ^ 2 + 2 * i + j + 1, by ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (p : ℤ) := ⟨-((p : ℤ) / 2), 1, by omega⟩
  have hpos : 0 < p := hp.pos
  refine three_sq_of_dvd n ((8 * v + c : ℕ) : ℤ) t ?_ (by rw [hb]; omega) ?_
  · have : 0 < 8 * v + c := by omega
    exact_mod_cast this
  · rw [hb]; exact hcop2.mul_dvd h2dvd ht

/-- All residues other than `0, 4, 7` modulo `8`. -/
theorem three_sq_mod8 (n : ℕ) (hn : n % 4 ≠ 0) (hn7 : n % 8 ≠ 7) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n := by
  have key : ∃ u v w : ℤ, (n : ℤ) = u ^ 2 + v ^ 2 + w ^ 2 := by
    have h : n % 4 = 2 ∨ n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 := by omega
    rcases h with h | h | h | h
    · exact three_sq_even n h
    · exact three_sq_odd n 3 (Or.inl ⟨rfl, h⟩)
    · exact three_sq_odd n 1 (Or.inr (Or.inl ⟨rfl, h⟩))
    · exact three_sq_odd n 3 (Or.inr (Or.inr ⟨rfl, h⟩))
  obtain ⟨u, v, w, e⟩ := key
  refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
  zify
  rw [sq_abs, sq_abs, sq_abs, e]

theorem three_sq : ∀ n : ℕ, (¬ ∃ e k : ℕ, n = 4 ^ e * (8 * k + 7)) →
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hbad
    by_cases h0 : n = 0
    · exact ⟨0, 0, 0, by simp [h0]⟩
    by_cases h4 : n % 4 = 0
    · obtain ⟨a, b, c, e⟩ := ih (n / 4) (by omega) (by
        rintro ⟨e, k, hk⟩
        exact hbad ⟨e + 1, k, by rw [pow_succ, mul_right_comm, ← hk]; omega⟩)
      exact ⟨2 * a, 2 * b, 2 * c, by
        have : (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2 = 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by ring
        rw [this, e]; omega⟩
    · exact three_sq_mod8 n h4 (fun h7 => hbad ⟨0, n / 8, by omega⟩)

end OMALegendre3SqB

theorem OMA.solution : OMA.R_oeis_a377224_R1_H3_R1_H1_R1.H1 := by
  intro n _ _
  obtain ⟨u, v, w, e⟩ := OMALegendre3SqB.three_sq_even (20 * n + 2) (by omega)
  exact ⟨u, v, w, by rw [← e]; push_cast; ring⟩
