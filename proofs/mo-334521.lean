import OMAStatements.S_mo_334521

open OMA.S_mo_334521 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_334521.main := by
  intro f l
  have h (x : ℝ) : osc f l x = osc f 0 (x + l) := by
    unfold osc
    apply integral_congr_ae
    filter_upwards with y
    rw [show y * x + l * y = y * (x + l) + 0 * y by ring]
  simp only [h]
  exact integral_add_right_eq_self (fun x : ℝ => ‖osc f 0 x‖) l
