import OMAStatements.S_mo_480673
import Mathlib

open Real

lemma OMA.key480673 (n m : ℕ) :
    ∫ x in (0 : ℝ)..1,
      Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ m * x : ℝ) : ℂ))) =
      if n = m then 1 else 0 := by
  have h : ∀ x : ℝ,
      Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ m * x : ℝ) : ℂ))) =
      Complex.exp ((((((2 : ℤ) ^ n - (2 : ℤ) ^ m : ℤ)) : ℂ) * (2 * π * Complex.I)) * (x : ℂ)) := by
    intro x
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring
  simp_rw [h]
  split_ifs with hnm
  · subst hnm
    simp
  · have hk : ((2 : ℤ) ^ n - (2 : ℤ) ^ m : ℤ) ≠ 0 := by
      intro h0
      apply hnm
      have h1 : (2 : ℤ) ^ n = 2 ^ m := by linarith
      have h2 : (2 : ℕ) ^ n = 2 ^ m := by exact_mod_cast h1
      exact Nat.pow_right_injective le_rfl h2
    have hc : ((((2 : ℤ) ^ n - (2 : ℤ) ^ m : ℤ) : ℂ) * (2 * π * Complex.I)) ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast hk) ?_
      exact Complex.two_pi_I_ne_zero
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [Complex.exp_int_mul_two_pi_mul_I]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  have hC : ((∫ x in (0 : ℝ)..1,
      ‖∑ n ∈ Finset.range (N + 1),
        Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ((N + 1 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have h : ∀ x : ℝ,
        ((‖∑ n ∈ Finset.range (N + 1),
          Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
          Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ)) *
            (starRingEnd ℂ) (Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ m * x : ℝ) : ℂ))) := by
      intro x
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    simp_rw [h]
    rw [intervalIntegral.integral_finsetSum]
    · have h2 : ∀ n ∈ Finset.range (N + 1),
          ∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.range (N + 1),
            Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ)) *
              (starRingEnd ℂ) (Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ m * x : ℝ) : ℂ))) =
          1 := by
        intro n hn
        rw [intervalIntegral.integral_finsetSum]
        · simp_rw [OMA.key480673]
          simp only [Finset.sum_ite_eq, hn, if_true]
        · intro m _
          apply Continuous.intervalIntegrable
          fun_prop
      rw [Finset.sum_congr rfl h2]
      simp
    · intro n _
      apply Continuous.intervalIntegrable
      fun_prop
  exact_mod_cast hC
