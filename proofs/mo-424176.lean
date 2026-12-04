import OMAStatements.S_mo_424176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424176.main := by
  intro c hc
  refine ⟨fun x => ⟨Real.hasDerivAt_sin x, Real.hasDerivAt_cos x, ?_, ?_⟩, Real.sin_periodic⟩
  · have h1 := Real.neg_one_le_sin x
    exact mul_pos (by linarith) (Real.exp_pos _)
  · rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
