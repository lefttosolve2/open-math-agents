import OMAStatements.S_mo_370501

open PowerSeries

namespace OMA.S_mo_370501

lemma R_eq (γ : ℕ → ℝ) : reciprocalExpansion γ =
    X - X ^ 3 * (tail γ * (1 + X ^ 2 * tail γ)⁻¹) := by
  have h : (1 + X ^ 2 * tail γ) * (1 + X ^ 2 * tail γ)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp
  unfold reciprocalExpansion
  linear_combination (X : ℝ⟦X⟧) * h

lemma R_coeff0 (γ : ℕ → ℝ) : coeff 0 (reciprocalExpansion γ) = 0 := by
  rw [R_eq, map_sub, coeff_X_pow_mul']; simp

lemma R_coeff1 (γ : ℕ → ℝ) : coeff 1 (reciprocalExpansion γ) = 1 := by
  rw [R_eq, map_sub, coeff_X_pow_mul']; simp

lemma R_coeff2 (γ : ℕ → ℝ) : coeff 2 (reciprocalExpansion γ) = 0 := by
  rw [R_eq, map_sub, coeff_X_pow_mul']; simp [coeff_X]

end OMA.S_mo_370501

open OMA.S_mo_370501 in
theorem OMA.solution : type_of% @OMA.S_mo_370501.main := by
  intro γ
  set R := reciprocalExpansion γ with hR
  have h1 : coeff 1 R = 1 := R_coeff1 γ
  have h0 : constantCoeff R = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact R_coeff0 γ
  let _ : Invertible (coeff 1 R) := by rw [h1]; exact invertibleOne
  have hinv : ⅟(coeff 1 R) = 1 := by rw [invOf_eq_inv, h1, inv_one]
  have hc : ∀ k, coeff k R.substInv = R.substInvFun k := fun k => by
    simp [substInv, coeff_mk]
  have hc0 : R.substInvFun 0 = 0 := by
    rw [← hc, coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_substInv R
  have hc1 : R.substInvFun 1 = 1 := by rw [← hc, coeff_one_substInv, hinv]
  refine ⟨R.substInv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact subst_substInv_right R h0
  · exact subst_substInv_left R h0
  · rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_substInv R
  · rw [coeff_one_substInv, hinv]
  · rw [hc, substInvFun, hinv]
    · simpa [Fin.sum_univ_two, hc0, hc1, X_subst] using R_coeff2 γ
    · omega
  · intro n
    rw [hc, substInvFun, hinv]
    · simp only [hc, neg_mul, one_mul]
    · omega
