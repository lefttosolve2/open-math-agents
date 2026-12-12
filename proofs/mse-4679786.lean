import OMAStatements.S_mse_4679786
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4679786.main := by
  intro α A
  ext x
  simp only [Set.mem_sInter, Set.mem_powerset_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  exact h ∅ (Set.empty_subset A)
