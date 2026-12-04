import OMAStatements.S_arxiv_2005_08162
import Mathlib

/-!
Cramer's rule for a 2 by 2 linear system whose determinant is
(δ ^ 2 - 1) * (t₁.1 * t₂.2 - t₁.2 * t₂.1), which is nonzero by the hypotheses.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08162.main := by
  intro K _ δ t₁ t₂ l₁ l₂ hδ ht det x
  simp only [det, OMA.S_arxiv_2005_08162.closureBracket]
  have hdet : (δ ^ 2 - 1) * (t₁.1 * t₂.2 - t₁.2 * t₂.1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hδ) ht
  constructor
  · rintro ⟨h₁, h₂⟩
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [eq_div_iff hdet]
      linear_combination (t₂.1 + t₂.2 * δ) * h₁ - (t₁.1 + t₁.2 * δ) * h₂
    · dsimp only
      rw [eq_div_iff hdet]
      linear_combination (t₁.1 * δ + t₁.2) * h₂ - (t₂.1 * δ + t₂.2) * h₁
  · intro hx
    subst hx
    refine ⟨?_, ?_⟩
    · dsimp only
      linear_combination l₁ * (mul_inv_cancel₀ hdet)
    · dsimp only
      linear_combination l₂ * (mul_inv_cancel₀ hdet)
