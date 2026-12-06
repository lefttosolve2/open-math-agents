import OMAStatements.S_mo_438422

open OMA.S_mo_438422

/-- Proof of nonnegativity and strict majorization for the half-line method-of-images
Dirichlet heat kernel `G t (x - y) - G t (x + y)` when `x, y, t > 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hsqrt : 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ := by positivity
  refine ⟨sub_nonneg.mpr ?_, sub_lt_self _ (mul_pos hsqrt (Real.exp_pos _))⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hsqrt)
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
