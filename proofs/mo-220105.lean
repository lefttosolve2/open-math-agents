import OMAStatements.S_mo_220105
import Mathlib

/-! The product of the prime factors with multiplicity is n and their number is Ω(n); for 6500 = 2²·5³·13 that
number is 6, and 4⁶ = 4096 ≤ 6500 < 15625 = 5⁶. -/

theorem OMA.solution : type_of% @OMA.S_mo_220105.main := by
  have h4 : ∀ n : ℕ, 2 ≤ n → OMA.S_mo_220105.meanPrimeFactor n =
      ⌊(n : ℝ) ^ ((1 : ℝ) / (ArithmeticFunction.cardFactors n : ℝ))⌋₊ := by
    intro n hn
    unfold OMA.S_mo_220105.meanPrimeFactor
    rw [Nat.prod_primeFactorsList (show n ≠ 0 by omega), ArithmeticFunction.cardFactors_apply]
  refine ⟨?_, ?_, ?_, h4⟩
  · have hΩ : ArithmeticFunction.cardFactors 6500 = 6 := by
      have h1 : ArithmeticFunction.cardFactors (2 ^ 2 * 5 ^ 3 * 13) =
          ArithmeticFunction.cardFactors (2 ^ 2 * 5 ^ 3) + ArithmeticFunction.cardFactors 13 :=
        ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num)
      have h2 : ArithmeticFunction.cardFactors (2 ^ 2 * 5 ^ 3) =
          ArithmeticFunction.cardFactors (2 ^ 2) + ArithmeticFunction.cardFactors (5 ^ 3) :=
        ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num)
      have h3 : ArithmeticFunction.cardFactors (2 ^ 2) = 2 :=
        ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)
      have h5 : ArithmeticFunction.cardFactors (5 ^ 3) = 3 :=
        ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)
      have h13 : ArithmeticFunction.cardFactors 13 = 1 :=
        ArithmeticFunction.cardFactors_apply_prime (by norm_num)
      have e : (6500 : ℕ) = 2 ^ 2 * 5 ^ 3 * 13 := by norm_num
      rw [e, h1, h2, h3, h5, h13]
    rw [h4 6500 (by norm_num), hΩ]
    have e6 : (1 : ℝ) / ((6 : ℕ) : ℝ) = (6 : ℝ)⁻¹ := by norm_num
    rw [e6, Nat.floor_eq_iff]
    · constructor
      · rw [Real.le_rpow_inv_iff_of_pos] <;> norm_num
      · rw [Real.rpow_inv_lt_iff_of_pos] <;> norm_num
    · positivity
  · intro p hp
    unfold OMA.S_mo_220105.meanPrimeFactor
    rw [Nat.primeFactorsList_prime hp]
    simp
  · intro p k hp hk
    unfold OMA.S_mo_220105.meanPrimeFactor
    rw [hp.primeFactorsList_pow k, List.prod_replicate, List.length_replicate]
    push_cast
    rw [one_div, Real.pow_rpow_inv_natCast]
    · exact Nat.floor_natCast p
    · positivity
    · omega
