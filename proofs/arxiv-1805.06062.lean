import OMAStatements.S_arxiv_1805_06062
import Mathlib

-- Problem: arxiv-1805.06062
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062.main := by
  intro n₁ d₁ n₂ d₂ p q hd₁ hd₂ hq
  have key : n₂ * q - d₂ * p
      = (q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p) := by
    field_simp
    ring
  have e1 : |(q / d₁) * (n₂ * d₁ - n₁ * d₂)| = (q / d₁) * |n₂ * d₁ - n₁ * d₂| := by
    rw [abs_mul, abs_of_pos (div_pos hq hd₁)]
  have e2 : |(d₂ / d₁) * (n₁ * q - d₁ * p)| = (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    rw [abs_mul, abs_of_pos (div_pos hd₂ hd₁)]
  have h1 : |n₂ * q - d₂ * p|
      ≤ (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    have h0 := abs_add_le ((q / d₁) * (n₂ * d₁ - n₁ * d₂)) ((d₂ / d₁) * (n₁ * q - d₁ * p))
    rw [← key, e1, e2] at h0
    exact h0
  refine ⟨h1, fun h2 h3 h4 => ?_⟩
  refine h1.trans ?_
  rw [h2, mul_one]
  have h5 : q / d₁ ≤ 1 := (div_le_one hd₁).2 h4
  have h6 : (d₂ / d₁) * |n₁ * q - d₁ * p| ≤ (d₂ / d₁) * d₁ :=
    mul_le_mul_of_nonneg_left h3 (div_pos hd₂ hd₁).le
  have h7 : (d₂ / d₁) * d₁ = d₂ := div_mul_cancel₀ _ hd₁.ne'
  linarith
