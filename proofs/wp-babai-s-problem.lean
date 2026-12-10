import OMAStatements.S_wp_babai_s_problem
import Mathlib

theorem bb_four : ∀ S : Finset (Fin 5), 0 ∉ S → OMA.S_wp_babai_s_problem.symmetric S →
    S = ∅ ∨ S = {1, 4} ∨ S = {2, 3} ∨ S = {1, 2, 3, 4} := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_wp_babai_s_problem.main := by
  intro S T hS hT sS sT f hf
  have h1 := bb_four S hS sS
  have h2 := bb_four T hT sT
  clear sS sT hS hT
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    (revert f; decide +kernel)
