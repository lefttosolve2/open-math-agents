import OMAStatements.S_mo_424366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  intro G
  have key : ∀ a b : Fin 4, ∃ c : Fin 4, a ≠ c ∧ b ≠ c := by decide
  by_cases h : ∀ a b, a ≠ b → G.Adj a b
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨a, b, hab, hn⟩ := h
    obtain ⟨c, hac, hbc⟩ := key a b
    exact ⟨a, b, c, hab, hac, hbc, fun h => hn h.1⟩
