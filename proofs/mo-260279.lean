import OMAStatements.S_mo_260279
import Mathlib

open PowerSeries OMA.S_mo_260279

private theorem prod_ne (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, ((4 * (k : ℚ) - 1) * (4 * k)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  have : (1 : ℚ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
  have h1 : (0 : ℚ) < 4 * k - 1 := by linarith
  have h2 : (0 : ℚ) < 4 * k := by linarith
  positivity

private theorem rec (m : ℕ) : coef (m + 4) = -coef m / ((m + 3) * (m + 4)) := by
  by_cases h : 4 ∣ m
  · obtain ⟨n, rfl⟩ := h
    unfold coef
    rw [if_pos (by omega), if_pos (by omega), show (4 * n + 4) / 4 = n + 1 by omega,
      show 4 * n / 4 = n by omega, Finset.prod_Icc_succ_top (by omega), pow_succ]
    have := prod_ne n
    have h3 : ((4 * n : ℕ) : ℚ) + 3 ≠ 0 := by positivity
    have h4 : ((4 * n : ℕ) : ℚ) + 4 ≠ 0 := by positivity
    push_cast
    have e : (4 * ((n : ℚ) + 1) - 1) * (4 * ((n : ℚ) + 1)) = (4 * n + 3) * (4 * n + 4) := by ring
    rw [e, div_mul_eq_div_div]
    ring
  · unfold coef
    rw [if_neg (by omega), if_neg h]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_260279.main := by
  have h1 : d⁄dX ℚ (d⁄dX ℚ z) = -(X ^ 2 * z) := by
    ext m
    rw [coeff_derivative, coeff_derivative, map_neg, coeff_X_pow_mul']
    simp only [z, coeff_mk]
    rcases Nat.lt_or_ge m 2 with hm | hm
    · rw [if_neg (by omega)]
      interval_cases m <;> simp [coef]
    · rw [if_pos hm]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      rw [show m' + 2 + 1 + 1 = m' + 4 by omega, show m' + 2 - 2 = m' by omega, rec]
      push_cast
      have h3 : (m' : ℚ) + 3 ≠ 0 := by positivity
      have h4 : (m' : ℚ) + 4 ≠ 0 := by positivity
      field_simp
      ring
  have hc : constantCoeff z ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, z, coeff_mk]
    simp [coef]
  have hw : z * z⁻¹ = 1 := PowerSeries.mul_inv_cancel z hc
  have hd : d⁄dX ℚ z * z⁻¹ + z * d⁄dX ℚ z⁻¹ = 0 := by
    have := congrArg (d⁄dX ℚ) hw
    rw [Derivation.leibniz, derivative_one, smul_eq_mul, smul_eq_mul] at this
    linear_combination this
  refine ⟨h1, ?_, ?_⟩
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_neg, h1]
    linear_combination (-(d⁄dX ℚ z) * z⁻¹) * hd + (X ^ 2 + d⁄dX ℚ z * d⁄dX ℚ z⁻¹) * hw
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp only [z, coeff_mk, coef] <;> norm_num [Finset.prod_Icc_succ_top]
