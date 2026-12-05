import OMAStatements.S_mo_212259

namespace OMA.P_mo_212259

open MeasureTheory

theorem solution : type_of% @OMA.S_mo_212259.main := by
  constructor
  · intro x y hxy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    field_simp [hne]
    ring
  · have h1 : (fun t : ℝ => t + (1 - t)) = fun _ => (1 : ℝ) := funext fun t => by ring
    rw [h1]
    simp

end OMA.P_mo_212259

theorem OMA.solution : type_of% @OMA.S_mo_212259.main :=
  OMA.P_mo_212259.solution
