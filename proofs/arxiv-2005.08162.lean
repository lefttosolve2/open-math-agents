import OMAStatements.S_arxiv_2005_08162
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08162.main := by
  intro K _ δ t₁ t₂ l₁ l₂ hδ ht det x
  have hd : (δ ^ 2 - 1) * (t₁.1 * t₂.2 - t₁.2 * t₂.1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 hδ) ht
  show (_ ∧ _) ↔ x = ((l₁ * (t₂.1 + t₂.2 * δ) - (t₁.1 + t₁.2 * δ) * l₂) / ((δ ^ 2 - 1) * (t₁.1 * t₂.2 - t₁.2 * t₂.1)),
        ((t₁.1 * δ + t₁.2) * l₂ - l₁ * (t₂.1 * δ + t₂.2)) / ((δ ^ 2 - 1) * (t₁.1 * t₂.2 - t₁.2 * t₂.1)))
  unfold OMA.S_arxiv_2005_08162.closureBracket
  obtain ⟨x1, x2⟩ := x
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [eq_div_iff hd]
      linear_combination (t₂.1 + t₂.2 * δ) * h1 - (t₁.1 + t₁.2 * δ) * h2
    · rw [eq_div_iff hd]
      linear_combination (t₁.1 * δ + t₁.2) * h2 - (t₂.1 * δ + t₂.2) * h1
  · rintro ⟨rfl, rfl⟩
    constructor
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hd]
      ring
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hd]
      ring
