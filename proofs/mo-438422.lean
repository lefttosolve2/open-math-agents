import OMAStatements.S_mo_438422
import Mathlib

/-!
For x, y > 0 we have (x+y)^2 > (x-y)^2, so the Gaussian factor at x+y is smaller than at
x-y; multiplying by the positive normalising constant gives G t (x+y) < G t (x-y).
Both claims follow since G t (x+y) > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hc : 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hlt : OMA.S_mo_438422.G t (x + y) < OMA.S_mo_438422.G t (x - y) := by
    unfold OMA.S_mo_438422.G
    apply mul_lt_mul_of_pos_left _ hc
    apply Real.exp_lt_exp.mpr
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith [mul_pos hx hy]
  have hpos : 0 < OMA.S_mo_438422.G t (x + y) := by
    unfold OMA.S_mo_438422.G
    exact mul_pos hc (Real.exp_pos _)
  exact ⟨by linarith, by linarith⟩
