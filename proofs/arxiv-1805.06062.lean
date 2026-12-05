import OMAStatements.S_arxiv_1805_06062
import Mathlib

/-!
The identity `n₂ q - d₂ p = (q / d₁) (n₂ d₁ - n₁ d₂) + (d₂ / d₁) (n₁ q - d₁ p)` and the triangle
inequality give the first bound. Under the extra hypotheses the right side is at most
`q / d₁ + (d₂ / d₁) d₁ ≤ 1 + d₂`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062.main := by
  intro n₁ d₁ n₂ d₂ p q hd₁ hd₂ hq
  have key : |n₂ * q - d₂ * p| ≤
      (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    have e : n₂ * q - d₂ * p =
        (q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p) := by
      linear_combination (-(n₂ * q - d₂ * p)) * (mul_inv_cancel₀ hd₁.ne')
    have h := abs_add_le ((q / d₁) * (n₂ * d₁ - n₁ * d₂)) ((d₂ / d₁) * (n₁ * q - d₁ * p))
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hq hd₁), abs_of_pos (div_pos hd₂ hd₁)] at h
    rw [e]
    exact h
  refine ⟨key, fun h1 h2 h3 => ?_⟩
  rw [h1, mul_one] at key
  have h4 : q / d₁ ≤ 1 := (div_le_one hd₁).mpr h3
  have h5 : d₂ / d₁ * |n₁ * q - d₁ * p| ≤ d₂ / d₁ * d₁ :=
    mul_le_mul_of_nonneg_left h2 (div_pos hd₂ hd₁).le
  have h6 : d₂ / d₁ * d₁ = d₂ := div_mul_cancel₀ d₂ hd₁.ne'
  linarith
