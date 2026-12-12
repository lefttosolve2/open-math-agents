import OMAStatements.S_mse_2485862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2485862.main := by
  intro p hp
  have hT : {q : ℕ × ℕ × ℕ | Even (q.1 + q.2.1 + q.2.2)} ∈ {T : Set (ℕ × ℕ × ℕ) | (0, 0, 2) ∈ T ∧ ∀ a b c : ℕ, (a, b, c) ∈ T → (a + 1, b + 1, c) ∈ T ∧ (a + 1, b, c + 1) ∈ T} := by
    refine ⟨show Even ((0:ℕ) + 0 + 2) from ⟨1, rfl⟩, fun a b c h => ?_⟩
    have h' : Even (a + b + c) := h
    obtain ⟨k, hk⟩ := h'
    exact ⟨show Even (a + 1 + (b + 1) + c) from ⟨k + 1, by omega⟩, show Even (a + 1 + b + (c + 1)) from ⟨k + 1, by omega⟩⟩
  exact Set.mem_sInter.1 hp _ hT
