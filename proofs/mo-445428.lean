import OMAStatements.S_mo_445428
import Mathlib

open OMA.S_mo_445428

theorem OMA.P445428.alg (s : ℂ) (h0 : s ≠ 0) (h1' : 1 - s ≠ 0) (P1 P2 G1 G2 L : ℂ) :
    P1 / (s / 2 * G1) * (-s * (L / (P2⁻¹ * G2))) =
      P2 / ((1 - s) / 2 * G2) * (-(1 - s) * (L / (P1⁻¹ * G1))) := by
  have e1 : s * s⁻¹ = 1 := mul_inv_cancel₀ h0
  have e2 : (1 - s) * (1 - s)⁻¹ = 1 := mul_inv_cancel₀ h1'
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  linear_combination (-2 * P1 * P2 * G1⁻¹ * G2⁻¹ * L) * e1 -
    (-2 * P1 * P2 * G1⁻¹ * G2⁻¹ * L) * e2

theorem OMA.solution : type_of% @OMA.S_mo_445428.main := by
  intro s h0 h1
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  unfold V Bplus
  rw [sub_sub_cancel, riemannZeta_def_of_ne_zero h1', riemannZeta_def_of_ne_zero h0,
    completedRiemannZeta_one_sub, Complex.Gamma_add_one _ (div_ne_zero h0 two_ne_zero),
    Complex.Gamma_add_one _ (div_ne_zero h1' two_ne_zero), Complex.Gammaℝ_def,
    Complex.Gammaℝ_def]
  simp only [neg_div, Complex.cpow_neg]
  exact OMA.P445428.alg s h0 h1' _ _ _ _ _
