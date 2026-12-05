import OMAStatements.S_mo_438422

namespace OMA.P_mo_438422

open OMA.S_mo_438422

theorem solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hpos : 0 < G t (x + y) := by
    dsimp only [G]
    have hsq : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos (inv_pos.mpr hsq) (Real.exp_pos _)
  have hle : G t (x + y) ≤ G t (x - y) := by
    dsimp only [G]
    have hsq : 0 ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ := by positivity
    apply mul_le_mul_of_nonneg_left _ hsq
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  exact ⟨by linarith, by linarith⟩

end OMA.P_mo_438422

theorem OMA.solution : type_of% @OMA.S_mo_438422.main :=
  OMA.P_mo_438422.solution
