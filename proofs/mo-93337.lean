import OMAStatements.S_mo_93337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d h k
  have hp : 0 ≤ (a*b)*(c*d) := by rw [h]; exact mul_self_nonneg _
  have hs := congrArg (fun x : ℝ => x^2) k
  apply sq_eq_zero_iff.mp
  nlinarith [sq_nonneg (a*d-b*c)]
