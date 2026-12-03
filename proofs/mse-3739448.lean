import OMAStatements.S_mse_3739448
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3739448.main := by
  apply Set.eq_univ_of_forall
  intro x
  simp only [Set.mem_setOf_eq]
  exact ⟨x, -2 * x, by ring⟩
