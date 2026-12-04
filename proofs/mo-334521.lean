import OMAStatements.S_mo_334521
import Mathlib

open OMA.S_mo_334521 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_334521.main := by
  intro f l
  have h (x : ℝ) : osc f l x = osc f 0 (x+l) := by
    unfold osc
    congr 1
    funext y
    congr 2
    push_cast
    ring
  simp_rw [h]
  exact integral_add_right_eq_self (fun x : ℝ => ‖osc f 0 x‖) l