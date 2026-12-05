import OMAStatements.S_arxiv_1805_06062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062.main := by
  intro n₁ d₁ n₂ d₂ p q hd₁ hd₂ hq
  have key : |n₂ * q - d₂ * p| ≤
      (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    have e : n₂ * q - d₂ * p =
        (q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p) := by
      field_simp
      ring
    have h1 : |(q / d₁) * (n₂ * d₁ - n₁ * d₂)| = (q / d₁) * |n₂ * d₁ - n₁ * d₂| := by
      rw [abs_mul, abs_of_pos (div_pos hq hd₁)]
    have h2 : |(d₂ / d₁) * (n₁ * q - d₁ * p)| = (d₂ / d₁) * |n₁ * q - d₁ * p| := by
      rw [abs_mul, abs_of_pos (div_pos hd₂ hd₁)]
    rw [e]
    calc |(q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p)|
        ≤ |(q / d₁) * (n₂ * d₁ - n₁ * d₂)| + |(d₂ / d₁) * (n₁ * q - d₁ * p)| := abs_add_le _ _
      _ = (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by rw [h1, h2]
  refine ⟨key, fun h1 h2 h3 => ?_⟩
  rw [h1] at key
  have a1 : q / d₁ ≤ 1 := (div_le_one hd₁).2 h3
  have a2 : (d₂ / d₁) * |n₁ * q - d₁ * p| ≤ d₂ := by
    calc (d₂ / d₁) * |n₁ * q - d₁ * p| ≤ (d₂ / d₁) * d₁ :=
          mul_le_mul_of_nonneg_left h2 (div_pos hd₂ hd₁).le
      _ = d₂ := by field_simp
  linarith
