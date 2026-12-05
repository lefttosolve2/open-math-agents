import OMAStatements.S_mo_282319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282319.main := by
  intro N
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have e : ((n:ℝ)+2)^2 - 1 = ((n:ℝ)+1) * ((n:ℝ)+3) := by ring
    rw [e]
    rw [show ((n:ℝ)+1+1) = (n:ℝ)+2 by ring, show ((n:ℝ)+1+2) = (n:ℝ)+3 by ring]
    have h1 : ((n:ℝ)+1) ≠ 0 := by positivity
    have h2 : ((n:ℝ)+2) ≠ 0 := by positivity
    have h3 : ((n:ℝ)+3) ≠ 0 := by positivity
    field_simp
    ring
