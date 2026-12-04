import OMAStatements.S_mo_396056
import Mathlib

/- Take `ε₁ = ε / 2`. On the annulus `x ≠ 0`, and the derivative of the absolute value is `±1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_396056.main := by
  intro ε hε
  refine ⟨ε / 2, by linarith, by linarith, fun x hx _ => ?_⟩
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, abs_zero] at hx
    linarith
  rcases lt_or_gt_of_ne hx0 with h | h
  · rw [(hasDerivAt_abs_neg h).deriv]
    norm_num
  · rw [(hasDerivAt_abs_pos h).deriv]
    norm_num
