import OMAStatements.S_mo_160467
import Mathlib

open OMA.S_mo_160467

namespace AM33_160467

lemma key (a b c d : ℂ) :
    (a * d - b * c = 0) ↔ ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ * a + c₂ * b = 0 ∧ c₁ * c + c₂ * d = 0 := by
  constructor
  · intro h
    by_cases h1 : a ≠ 0 ∨ b ≠ 0
    · refine ⟨b, -a, ?_, by ring, by linear_combination (-1 : ℂ) * h⟩
      rcases h1 with h1 | h1
      · right; simpa using h1
      · left; exact h1
    · push_neg at h1
      obtain ⟨rfl, rfl⟩ := h1
      by_cases h2 : c ≠ 0 ∨ d ≠ 0
      · refine ⟨d, -c, ?_, by ring, by ring⟩
        rcases h2 with h2 | h2
        · right; simpa using h2
        · left; exact h2
      · refine ⟨1, 0, Or.inl one_ne_zero, by ring, ?_⟩
        push_neg at h2
        simp [h2.1]
  · rintro ⟨c₁, c₂, hne, h1, h2⟩
    rcases hne with hne | hne
    · apply mul_left_cancel₀ hne
      linear_combination d * h1 - b * h2
    · apply mul_left_cancel₀ hne
      linear_combination (-c) * h1 + a * h2

end AM33_160467

theorem OMA.solution : type_of% @OMA.S_mo_160467.main := by
  intro α β i j _ _ _ _ _
  have e : α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
      (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1) := by ring
  refine ⟨e, ?_⟩
  rw [e, AM33_160467.key]
  constructor
  · rintro ⟨c₁, c₂, hne, h1, h2⟩
    exact ⟨c₁, c₂, hne, by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨c₁, c₂, hne, h1, h2⟩
    exact ⟨c₁, c₂, hne, by linear_combination h1, by linear_combination h2⟩
