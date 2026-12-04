import OMAStatements.S_arxiv_1805_06062

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062.main := by
  intro n₁ d₁ n₂ d₂ p q hd₁ hd₂ hq
  have key : n₂ * q - d₂ * p = (q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p) := by
    field_simp; ring
  have h1 : |n₂ * q - d₂ * p| ≤ (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    rw [key]
    calc _ ≤ |(q / d₁) * (n₂ * d₁ - n₁ * d₂)| + |(d₂ / d₁) * (n₁ * q - d₁ * p)| := abs_add_le _ _
      _ = _ := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos hq hd₁), abs_of_pos (div_pos hd₂ hd₁)]
  refine ⟨h1, fun e1 e2 e3 => ?_⟩
  rw [e1] at h1
  have : q / d₁ ≤ 1 := (div_le_one hd₁).2 e3
  have h4 : (d₂ / d₁) * |n₁ * q - d₁ * p| ≤ (d₂ / d₁) * d₁ :=
    mul_le_mul_of_nonneg_left e2 (div_pos hd₂ hd₁).le
  rw [div_mul_cancel₀ _ hd₁.ne'] at h4
  linarith
