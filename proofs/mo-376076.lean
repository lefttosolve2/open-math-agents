import OMAStatements.S_mo_376076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376076.main := by
  intro c hc
  refine ⟨-c, by linarith, fun _ => 1, fun _ => 0, rfl, fun x => ⟨hasDerivAt_const _ _, ?_⟩, rfl, rfl⟩
  have h : -(-c) * (1:ℝ) - c * (1:ℝ) = 0 := by ring
  show HasDerivAt (fun _ => (0:ℝ)) (-(-c) * 1 - c * 1) x
  rw [h]
  exact hasDerivAt_const x 0
