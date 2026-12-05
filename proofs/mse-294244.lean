import OMAStatements.S_mse_294244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_294244.main := by
  ext ⟨x, y⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega
