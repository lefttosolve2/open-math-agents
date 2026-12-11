import OMAStatements.S_mse_89079
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_89079.main := by
  intro G _ a
  refine ⟨Subgroup.centralizer {a}, fun x => ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    exact (h a (Set.mem_singleton a)).symm
  · intro h b hb
    rw [Set.mem_singleton_iff.1 hb]
    exact h.symm
