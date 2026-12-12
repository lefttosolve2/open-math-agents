import OMAStatements.S_mo_424366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  intro G
  by_cases h : ∀ a b, a ≠ b → G.Adj a b
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨a, b, hab, hn⟩ := h
    have hc : ∀ a b : Fin 4, a ≠ b → ∃ c : Fin 4, a ≠ c ∧ b ≠ c := by decide
    obtain ⟨c, hac, hbc⟩ := hc a b hab
    exact ⟨a, b, c, hab, hac, hbc, fun h3 => hn h3.1⟩
