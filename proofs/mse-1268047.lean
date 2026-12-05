import OMAStatements.S_mse_1268047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1268047.main := by
  intro α A B C
  constructor
  · intro h x hx
    by_cases hb : x ∈ B
    · exact Or.inr (h ⟨hx, hb⟩)
    · exact Or.inl hb
  · rintro h x ⟨ha, hb⟩
    rcases h ha with h1 | h1
    · exact absurd hb h1
    · exact h1
