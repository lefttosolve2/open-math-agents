import OMAStatements.S_mse_2631056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2631056.main := by
  rintro ⟨H, hH⟩
  have h1 : Equiv.swap (0 : Fin 3) 1 ∈ H := by
    rw [← SetLike.mem_coe, hH]
    exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have h2 : Equiv.swap (1 : Fin 3) 2 ∈ H := by
    rw [← SetLike.mem_coe, hH]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h3 := H.mul_mem h1 h2
  rw [← SetLike.mem_coe, hH] at h3
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3
  revert h3
  decide
