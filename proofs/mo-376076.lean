import OMAStatements.S_mo_376076
import Mathlib

open OMA.S_mo_376076

theorem OMA.solution : type_of% @OMA.S_mo_376076.main := by
  intro c hc
  refine ⟨-c, by linarith, fun _ => 1, fun _ => 0, rfl, fun x => ⟨hasDerivAt_const x (1:ℝ), ?_⟩, rfl, rfl⟩
  have : -(-c) * (1:ℝ) - c * 1 = 0 := by ring
  rw [this]; exact hasDerivAt_const x (0:ℝ)
