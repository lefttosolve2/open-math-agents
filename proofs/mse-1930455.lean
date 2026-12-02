import OMAStatements.S_mse_1930455
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1930455.main := by
  intro α A n X hA hs
  by_contra h
  push_neg at h
  apply hA
  refine Set.Finite.subset (Set.finite_iUnion (fun k => h k)) ?_
  intro a ha
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hs ha)
  exact Set.mem_iUnion.2 ⟨k, hk, ha⟩
