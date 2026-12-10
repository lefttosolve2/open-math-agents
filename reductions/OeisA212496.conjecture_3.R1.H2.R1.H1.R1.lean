import OMAReductions.R_OeisA212496_conjecture_3_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

-- Reduction OeisA212496.conjecture_3.R1.H2.R1.H1.R1 of step OeisA212496.conjecture_3.R1.H2.R1.H1
-- Credit: @para1lel

namespace OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Omega ArithmeticFunction.zeta

/- The signed recurrence uses the parity observation from @megapodeai's finite proof.
The ordinary Liouville sum also satisfies a divisor-quotient recurrence, so the grid
tests below can be evaluated without factoring each integer preceding a grid point. -/

/-- The ordinary summatory Liouville function. -/
private def summatory (n : ℕ) : ℤ := ∑ k ∈ Icc 1 n, liouville k

private theorem interval_succ (n : ℕ) : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
  ext j
  simp
  omega

private theorem summatory_succ (n : ℕ) : summatory (n + 1) = summatory n + liouville (n + 1) := by
  unfold summatory
  rw [interval_succ, sum_insert (by simp), add_comm]

private theorem signed_step (n : ℕ) : OeisA212496.a (n + 1) = OeisA212496.a n +
    (if (n + 1) % 2 = 0 then liouville (n + 1) else -liouville (n + 1)) := by
  rw [OeisA212496.a, interval_succ, sum_insert (by simp), OeisA212496.a, add_comm]
  congr 1
  simp only [liouville_apply (by omega : n + 1 ≠ 0), neg_one_pow_eq_ite, Nat.even_iff]
  rcases Nat.mod_two_eq_zero_or_one (n + 1) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (Ω (n + 1)) with hΩ | hΩ <;> simp [Nat.add_mod, h, hΩ]

private theorem liouville_two : liouville 2 = -1 := by
  rw [liouville_apply (by decide), cardFactors_apply_prime Nat.prime_two]
  norm_num

/-- The signed sequence needs only two values of the ordinary sum. -/
theorem signed_eq (n : ℕ) : OeisA212496.a n = -summatory n - 2 * summatory (n / 2) := by
  induction n with
  | zero => simp [OeisA212496.a, summatory]
  | succ n ih =>
    rw [signed_step, ih, summatory_succ n]
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · have h : (n + 1) % 2 ≠ 0 := by omega
      rw [if_neg h, show (n + 1) / 2 = n / 2 by omega]
      ring
    · have h : (n + 1) % 2 = 0 := by omega
      rw [if_pos h, show n / 2 = j by omega, show (n + 1) / 2 = j + 1 by omega,
        summatory_succ j, show n + 1 = 2 * (j + 1) by omega, liouville_apply_mul, liouville_two]
      ring

private def squareIndicator : ArithmeticFunction ℤ where
  toFun n := if n ≠ 0 ∧ n.sqrt * n.sqrt = n then 1 else 0
  map_zero' := by simp

private theorem sqrt_square_iff {n : ℕ} : n.sqrt * n.sqrt = n ↔ IsSquare n := by
  constructor
  · intro h
    exact ⟨n.sqrt, h.symm⟩
  · rintro ⟨r, rfl⟩
    rw [Nat.sqrt_eq]

private theorem square_iff_even_factors {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p, Even (n.factorization p) := by
  constructor
  · rintro ⟨r, rfl⟩ p
    have hr : r ≠ 0 := left_ne_zero_of_mul hn
    exact ⟨r.factorization p, by rw [Nat.factorization_mul hr hr, Finsupp.add_apply]⟩
  · intro h
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := (Nat.prod_factorization_pow_eq_self hn).symm
      _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 := by
        apply prod_congr rfl
        intro p _
        rw [← pow_mul, show n.factorization p / 2 * 2 = n.factorization p by
          have hm := Nat.even_iff.mp (h p)
          omega]
      _ = _ := by rw [prod_pow, pow_two]

private theorem squareIndicator_mul : squareIndicator.IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by decide, ?_⟩
  intro x y hx hy hxy
  have hsq : IsSquare (x * y) ↔ IsSquare x ∧ IsSquare y := by
    rw [square_iff_even_factors (mul_ne_zero hx hy), square_iff_even_factors hx,
      square_iff_even_factors hy, Nat.factorization_mul hx hy]
    constructor
    · intro h
      constructor <;> intro p <;> specialize h p <;> rw [Finsupp.add_apply] at h
      · by_cases hpx : p ∣ x
        · by_cases hp : p.Prime
          · have hpy : ¬ p ∣ y := fun hpy => hp.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy)
            simpa [Nat.factorization_eq_zero_of_not_dvd hpy] using h
          · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
        · simp [Nat.factorization_eq_zero_of_not_dvd hpx]
      · by_cases hpy : p ∣ y
        · by_cases hp : p.Prime
          · have hpx : ¬ p ∣ x := fun hpx => hp.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy)
            simpa [Nat.factorization_eq_zero_of_not_dvd hpx] using h
          · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
        · simp [Nat.factorization_eq_zero_of_not_dvd hpy]
    · rintro ⟨h₁, h₂⟩ p
      exact (h₁ p).add (h₂ p)
  by_cases hsx : IsSquare x <;> by_cases hsy : IsSquare y <;>
    simp [squareIndicator, sqrt_square_iff, hsq, hx, hy, hsx, hsy]

private theorem alternating (e : ℕ) : (∑ j ∈ range (e + 1), (-1 : ℤ) ^ j) =
    if Even e then 1 else 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, ih, neg_one_pow_eq_ite]
    rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [Nat.even_iff, Nat.add_mod, h]

private theorem divisor_liouville (m : ℕ) : (∑ d ∈ m.divisors, liouville d) = squareIndicator m := by
  have heq : (ζ : ArithmeticFunction ℤ) * liouville = squareIndicator := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
      ((isMultiplicative_zeta.natCast).mul isMultiplicative_liouville) _ squareIndicator_mul).mpr
    intro p e hp
    rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
    simp_rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
    rw [alternating]
    change (if Even e then 1 else 0 : ℤ) = if p ^ e ≠ 0 ∧ (p ^ e).sqrt * (p ^ e).sqrt = p ^ e then 1 else 0
    have hev : IsSquare (p ^ e) ↔ Even e := by
      rw [square_iff_even_factors (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
      refine ⟨fun h => by simpa using h p, fun h q => ?_⟩
      by_cases hqp : p = q <;> simp [hqp, h]
    simp [sqrt_square_iff, hev, hp.ne_zero]
  rw [← heq, coe_zeta_mul_apply]

private theorem square_count (n : ℕ) : (∑ m ∈ Icc 1 n, squareIndicator m) = (n.sqrt : ℤ) := by
  rw [show (∑ m ∈ Icc 1 n, squareIndicator m) =
      ∑ m ∈ (Icc 1 n).filter (fun m => m.sqrt * m.sqrt = m), (1 : ℤ) by
    rw [sum_filter]
    apply sum_congr rfl
    intro m hm
    have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
    simp [squareIndicator, hm0]]
  have hsum : (∑ r ∈ Icc 1 n.sqrt, (1 : ℤ)) =
      ∑ m ∈ (Icc 1 n).filter (fun m => m.sqrt * m.sqrt = m), (1 : ℤ) := by
    refine sum_bij (fun r _ => r * r) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hr
      have hpos : 0 < r := hlo
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hpos hpos, Nat.le_sqrt.mp hhi⟩, by rw [Nat.sqrt_eq]⟩
    · intro r _ s _ h
      simpa using congrArg Nat.sqrt h
    · intro m hm
      obtain ⟨hm', he⟩ := mem_filter.mp hm
      have hpos : 0 < m := by have := (mem_Icc.mp hm').1; omega
      exact ⟨m.sqrt, mem_Icc.mpr ⟨Nat.sqrt_pos.mpr hpos, Nat.sqrt_le_sqrt (mem_Icc.mp hm').2⟩, he⟩
    · intros; rfl
  rw [← hsum]
  simp [Nat.card_Icc]

private theorem sum_on_quotients (n : ℕ) :
    (∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, liouville d) = ∑ q ∈ Icc 1 n, summatory (n / q) := by
  unfold summatory
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun a _ => ⟨a.1 / a.2, a.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, d⟩ ha
    obtain ⟨hm, hd⟩ := mem_sigma.mp ha
    obtain ⟨hd, hm0⟩ := Nat.mem_divisors.mp hd
    have hmpos := Nat.pos_of_ne_zero hm0
    have hdpos := Nat.pos_of_dvd_of_pos hd hmpos
    have hqpos := Nat.div_pos (Nat.le_of_dvd hmpos hd) hdpos
    have hqd : m / d * d = m := Nat.div_mul_cancel hd
    have hmn := (mem_Icc.mp hm).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hqpos, (Nat.div_le_self _ _).trans hmn⟩,
      mem_Icc.mpr ⟨hdpos, (Nat.le_div_iff_mul_le hqpos).mpr (by rwa [Nat.mul_comm, hqd])⟩⟩
  · rintro ⟨m, d⟩ ha ⟨m', d'⟩ hb he
    have hd : d = d' := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) he
    subst d'
    have hq : m / d = m' / d := congrArg Sigma.fst he
    have h₁ := Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp ha).2).1
    have h₂ := Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp hb).2).1
    have hm : m = m' := h₁.symm.trans ((congrArg (· * d) hq).trans h₂)
    subst m'
    rfl
  · rintro ⟨q, d⟩ hb
    obtain ⟨hq, hd⟩ := mem_sigma.mp hb
    obtain ⟨hqpos, _⟩ := mem_Icc.mp hq
    obtain ⟨hdpos, hdn⟩ := mem_Icc.mp hd
    have hmul := (Nat.le_div_iff_mul_le hqpos).mp hdn
    refine ⟨⟨q * d, d⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hqpos hdpos, by rwa [mul_comm]⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left d q, (Nat.mul_pos hqpos hdpos).ne'⟩⟩, ?_⟩
    have hcancel : q * d / d = q := by rw [Nat.mul_comm q d, Nat.mul_div_cancel_left q hdpos]
    exact congrArg (fun i : ℕ => (⟨i, d⟩ : Σ _ : ℕ, ℕ)) hcancel
  · intros; rfl

/-- The right summatory inputs are smaller than `n` whenever their divisors exceed one. -/
theorem quotient_recurrence {n : ℕ} (hn : 1 ≤ n) :
    summatory n = (n.sqrt : ℤ) - ∑ q ∈ Icc 2 n, summatory (n / q) := by
  have h := sum_on_quotients n
  simp_rw [divisor_liouville] at h
  have hs : Icc 1 n = insert 1 (Icc 2 n) := by
    ext i
    simp
    omega
  rw [square_count, hs, sum_insert (by simp), Nat.div_one] at h
  omega

private theorem unit_upper_slope {m n : ℕ} (h : m ≤ n) :
    OeisA212496.a n ≤ OeisA212496.a m + ((n - m : ℕ) : ℤ) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hs : OeisA212496.a (n + 1) ≤ OeisA212496.a n + 1 := by
      unfold OeisA212496.a
      rw [interval_succ, sum_insert (by simp)]
      split <;> omega
    omega

private def anchor (i : ℕ) : ℕ := 3000001 + 64 * i

private def pointBound (n : ℕ) : Prop :=
  let v := -summatory n - 2 * summatory (n / 2)
  0 ≤ v → 100 * v ^ 2 ≤ 529 * (n : ℤ)

private def anchorBound (m : ℕ) : Prop :=
  let v := -summatory m - 2 * summatory (m / 2) + 63
  0 ≤ v → 100 * v ^ 2 ≤ 529 * (m : ℤ)

/-- The low portion of the finite range, sampled once per 64 consecutive indices. -/
def H1 : Prop := ∀ i : ℕ, anchor i ≤ 100000000 → anchorBound (anchor i)

/-- Above the low range, pointwise verification is required only in cells where the anchor fails. -/
def H2 : Prop := ∀ i : ℕ, 100000000 < anchor i → ¬ anchorBound (anchor i) →
  ∀ j : ℕ, j < 64 → anchor i + j ≤ 729000000000000 → pointBound (anchor i + j)

theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_3_R1_H2_R1.H1 := by
  intro h₁ h₂ n hlo hhi hnon
  let i := (n - 3000001) / 64
  let m := anchor i
  have hmn : m ≤ n := by dsimp [i, m, anchor]; omega
  have hdist : n - m ≤ 63 := by dsimp [i, m, anchor]; omega
  by_cases hcheck : anchorBound m
  swap
  · have hlarge : 100000000 < m := lt_of_not_ge (fun hm => hcheck (h₁ i hm))
    have hn : m + (n - m) = n := Nat.add_sub_of_le hmn
    have hlim : m + (n - m) ≤ 729000000000000 := hn.symm ▸ hhi
    have hpt := h₂ i hlarge hcheck (n - m) (by omega) hlim
    change pointBound (m + (n - m)) at hpt
    rw [hn] at hpt
    unfold pointBound at hpt
    rw [← signed_eq n] at hpt
    exact hpt hnon
  let v := -summatory m - 2 * summatory (m / 2) + 63
  have hle : OeisA212496.a n ≤ v := by
    have hs := unit_upper_slope hmn
    rw [signed_eq m] at hs
    dsimp [v]
    omega
  have hv := hnon.trans hle
  have hsq : (OeisA212496.a n) ^ 2 ≤ v ^ 2 := (sq_le_sq₀ hnon hv).mpr hle
  have hcast : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmn
  calc
    _ ≤ 100 * v ^ 2 := mul_le_mul_of_nonneg_left hsq (by decide)
    _ ≤ 529 * (m : ℤ) := hcheck hv
    _ ≤ _ := mul_le_mul_of_nonneg_left hcast (by decide)

end OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1
