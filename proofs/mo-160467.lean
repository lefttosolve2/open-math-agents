import OMAStatements.S_mo_160467
import Mathlib

namespace MO160467Aux

theorem det_iff (A B C E : ℂ) :
    A * E - B * C = 0 ↔
      ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ * A + c₂ * B = 0 ∧ c₁ * C + c₂ * E = 0 := by
  constructor
  · intro h
    by_cases hAB : A = 0 ∧ B = 0
    · obtain ⟨hA, hB⟩ := hAB
      by_cases hCE : C = 0 ∧ E = 0
      · obtain ⟨hC, hE⟩ := hCE
        exact ⟨1, 0, Or.inl one_ne_zero, by rw [hA, hB]; ring, by rw [hC, hE]; ring⟩
      · refine ⟨E, -C, ?_, by rw [hA, hB]; ring, by ring⟩
        by_contra hc
        push Not at hc
        exact hCE ⟨by simpa using hc.2, hc.1⟩
    · refine ⟨B, -A, ?_, by ring, by linear_combination -h⟩
      by_contra hc
      push Not at hc
      exact hAB ⟨by simpa using hc.2, hc.1⟩
  · rintro ⟨c₁, c₂, hc, h1, h2⟩
    have k1 : c₁ * (A * E - B * C) = 0 := by linear_combination E * h1 - B * h2
    have k2 : c₂ * (A * E - B * C) = 0 := by linear_combination A * h2 - C * h1
    rcases hc with hc | hc
    · exact (mul_eq_zero.mp k1).resolve_left hc
    · exact (mul_eq_zero.mp k2).resolve_left hc

end MO160467Aux

theorem OMA.solution : type_of% @OMA.S_mo_160467.main := by
  intro α β i j _ _ _ _ _
  have hid : α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
      (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1) := by ring
  refine ⟨hid, ?_⟩
  rw [hid, MO160467Aux.det_iff]
  constructor
  · rintro ⟨c₁, c₂, hc, h1, h2⟩
    exact ⟨c₁, c₂, hc, by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨c₁, c₂, hc, h1, h2⟩
    exact ⟨c₁, c₂, hc, by linear_combination h1, by linear_combination h2⟩
