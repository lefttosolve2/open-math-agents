import OMAStatements.S_mo_260279
import Mathlib

open PowerSeries in
theorem OMA.mo260279_d2 : d⁄dX ℚ (d⁄dX ℚ OMA.S_mo_260279.z) = -(X ^ 2 * OMA.S_mo_260279.z) := by
  ext n
  rw [coeff_derivative, coeff_derivative, map_neg, coeff_X_pow_mul']
  simp only [OMA.S_mo_260279.z, coeff_mk, OMA.S_mo_260279.coef]
  by_cases hn : 2 ≤ n
  · rw [if_pos hn]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    by_cases h4 : 4 ∣ m + 4
    · have h4' : 4 ∣ m := by omega
      rw [show m + 2 + 1 + 1 = m + 4 by ring, if_pos h4, if_pos h4']
      obtain ⟨t, rfl⟩ := h4'
      rw [show (4 * t + 4) / 4 = t + 1 by omega, show 4 * t / 4 = t by omega,
        Finset.prod_Icc_succ_top (by omega), pow_succ]
      have hp : ∏ k ∈ Finset.Icc 1 t, ((4 * (k : ℚ) - 1) * (4 * k)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro k hk
        rw [Finset.mem_Icc] at hk
        have : (1 : ℚ) ≤ k := by exact_mod_cast hk.1
        apply mul_ne_zero <;> nlinarith
      generalize ∏ k ∈ Finset.Icc 1 t, ((4 * (k : ℚ) - 1) * (4 * k)) = P at hp ⊢
      have ht : (0 : ℚ) ≤ t := by positivity
      have hQ : (4 * ((t + 1 : ℕ) : ℚ) - 1) * (4 * ((t + 1 : ℕ) : ℚ)) ≠ 0 := by
        push_cast; apply mul_ne_zero <;> nlinarith
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hp hQ)]
      push_cast
      field_simp
      ring
    · have h4' : ¬ 4 ∣ m := by omega
      rw [show m + 2 + 1 + 1 = m + 4 by ring, if_neg h4, if_neg h4']
      simp
  · rw [if_neg hn]
    have h4 : ¬ 4 ∣ n + 1 + 1 := by omega
    rw [if_neg h4]
    simp

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_260279.main := by
  have h0 : constantCoeff OMA.S_mo_260279.z ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, OMA.S_mo_260279.z, coeff_mk]
    simp [OMA.S_mo_260279.coef]
  have hz1 := PowerSeries.mul_inv_cancel _ h0
  refine ⟨OMA.mo260279_d2, ?_, ?_, ?_, ?_⟩
  · rw [Derivation.leibniz, derivative_inv', map_neg, OMA.mo260279_d2, smul_eq_mul, smul_eq_mul]
    linear_combination (X ^ 2 : ℚ⟦X⟧) * hz1
  · rw [OMA.S_mo_260279.z, coeff_mk, OMA.S_mo_260279.coef]
    norm_num
  · rw [OMA.S_mo_260279.z, coeff_mk, OMA.S_mo_260279.coef]
    norm_num [Finset.prod_Icc_succ_top]
  · rw [OMA.S_mo_260279.z, coeff_mk, OMA.S_mo_260279.coef]
    norm_num [Finset.prod_Icc_succ_top]
