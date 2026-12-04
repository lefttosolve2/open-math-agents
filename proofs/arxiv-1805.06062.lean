import OMAStatements.S_arxiv_1805_06062
import Mathlib

open OMA.S_arxiv_1805_06062


theorem X_main : ∀ (n₁ d₁ n₂ d₂ p q : ℚ), 0 < d₁ → 0 < d₂ → 0 < q →
    |n₂ * q - d₂ * p| ≤
        (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| ∧
      (|n₂ * d₁ - n₁ * d₂| = 1 → |n₁ * q - d₁ * p| ≤ d₁ → q ≤ d₁ →
        |n₂ * q - d₂ * p| ≤ 1 + d₂) := by
  intro n₁ d₁ n₂ d₂ p q h1 h2 hq
  have key : n₂ * q - d₂ * p = (q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p) := by
    field_simp; ring
  have part1 : |n₂ * q - d₂ * p| ≤
      (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    rw [key]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hq h1), abs_of_pos (div_pos h2 h1)]
  refine ⟨part1, fun e1 e2 e3 => ?_⟩
  refine le_trans part1 ?_
  rw [e1, mul_one]
  have : q / d₁ ≤ 1 := (div_le_one h1).mpr e3
  have : d₂ / d₁ * |n₁ * q - d₁ * p| ≤ d₂ / d₁ * d₁ :=
    mul_le_mul_of_nonneg_left e2 (div_pos h2 h1).le
  rw [div_mul_cancel₀ _ h1.ne'] at this
  linarith


theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062.main := X_main
