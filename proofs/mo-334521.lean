import OMAStatements.S_mo_334521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334521.main := by
  intro f l
  have h : ∀ x : ℝ, OMA.S_mo_334521.osc f l x = OMA.S_mo_334521.osc f 0 (x + l) := by
    intro x
    simp only [OMA.S_mo_334521.osc]
    have e : ∀ y : ℝ, (y * x + l * y : ℝ) = y * (x + l) + 0 * y := by
      intro y
      ring
    simp_rw [e]
  simp_rw [h]
  exact MeasureTheory.integral_add_right_eq_self (fun x => ‖OMA.S_mo_334521.osc f 0 x‖) l
