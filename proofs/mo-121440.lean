import OMAStatements.S_mo_121440
import Mathlib

open scoped TensorProduct ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_121440.main := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Module.finrank_prod]; simp
  · rw [Module.finrank_tensorProduct]; simp
  · rintro ⟨e⟩
    have := e.finrank_eq
    rw [Module.finrank_prod, Module.finrank_tensorProduct] at this
    simp at this
