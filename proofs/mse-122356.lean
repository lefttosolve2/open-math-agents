import OMAStatements.S_mse_122356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_122356.main := by
  intro h
  exact h ∅ {0} ∅ (Set.empty_subset _) (fun hs => by simpa using hs (Set.mem_singleton 0)) (Set.empty_subset _)
