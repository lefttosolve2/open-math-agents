import OMAStatements.S_mo_334521

namespace OMA.P_mo_334521

open OMA.S_mo_334521

theorem solution : type_of% @OMA.S_mo_334521.main := by
  intro f l
  have heq : ∀ x : ℝ, osc f l x = osc f 0 (x + l) := by
    intro x
    dsimp only [osc]
    congr 1
    funext y
    congr 3
    ring
  simp_rw [heq]
  exact MeasureTheory.integral_add_right_eq_self (fun x : ℝ => ‖osc f 0 x‖) l

end OMA.P_mo_334521

theorem OMA.solution : type_of% @OMA.S_mo_334521.main :=
  OMA.P_mo_334521.solution
