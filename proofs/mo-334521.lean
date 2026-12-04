import OMAStatements.S_mo_334521
import Mathlib

open MeasureTheory OMA.S_mo_334521

private lemma osc_shift (f : ℝ → ℂ) (l x : ℝ) : osc f l x = osc f 0 (x + l) := by
  simp only [osc, mul_add, zero_mul, add_zero, mul_comm l]

theorem OMA.solution : type_of% @OMA.S_mo_334521.main := by
  intro f l
  simp_rw [osc_shift f l]
  exact integral_add_right_eq_self (fun x : ℝ => ‖osc f 0 x‖) l
