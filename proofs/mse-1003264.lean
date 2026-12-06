import OMAStatements.S_mse_1003264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1003264.main := by
  refine ⟨{0}, {1}, fun h => ?_⟩
  have hm : ({0, 1} : Set ℕ) ∈ (({0} : Set ℕ) ∪ {1}).powerset := by
    rw [Set.mem_powerset_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [Set.mem_union, Set.mem_singleton_iff]
    tauto
  rw [h] at hm
  rcases hm with h1 | h1
  · have h2 := (Set.mem_powerset_iff _ _).mp h1 (show (1 : ℕ) ∈ ({0, 1} : Set ℕ) by simp)
    simp at h2
  · have h2 := (Set.mem_powerset_iff _ _).mp h1 (show (0 : ℕ) ∈ ({0, 1} : Set ℕ) by simp)
    simp at h2
