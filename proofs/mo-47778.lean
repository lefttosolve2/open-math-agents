import OMAStatements.S_mo_47778
import Mathlib

-- Credit: the trivial solution u = 0 (with Ψ = 0, w = 0) was noted by Per Alexandersson
-- in the comments on https://mathoverflow.net/questions/47778
-- The statement as formalized is therefore true, so this file proves it
-- (OMA.solution) rather than disproving it.

theorem OMA.solution : type_of% @OMA.S_mo_47778.main := by
  intro f _
  refine ⟨fun _ => 0, fun _ _ => 0, fun _ => 0, contDiff_const, ?_, contDiff_const, ?_, ?_, ?_⟩
  · show ContDiff ℝ 1 (fun _ : ℝ × ℝ => (0:ℝ))
    exact contDiff_const
  · intro x
    simp
  · intro x y
    simp
  · intro x y
    simp
