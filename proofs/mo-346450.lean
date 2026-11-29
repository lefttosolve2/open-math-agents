import OMAStatements.S_mo_346450
import Mathlib

open OMA.S_mo_346450

lemma mono {p q : ℕ → Prop} (h : ∀ n, p n → q n) : leastSize q ≤ leastSize p := by
  unfold leastSize
  apply sInf_le_sInf
  rintro k ⟨n, rfl, hn⟩
  exact ⟨n, rfl, h n hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_346450.main := by
  refine ⟨mono ?_, mono ?_⟩
  · intro n h G
    rcases h G with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  · intro n h G
    rcases h G with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
