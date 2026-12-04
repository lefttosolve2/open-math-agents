import OMAStatements.S_arxiv_1805_06062

namespace OMA.P_arxiv_1805_06062

open OMA.S_arxiv_1805_06062

theorem solution : type_of% @OMA.S_arxiv_1805_06062.main := by
  intro n₁ d₁ n₂ d₂ p q hd₁ hd₂ hq
  have h1 : |n₂ * q - d₂ * p| ≤
      (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    have hid : n₂ * q - d₂ * p =
        (q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p) := by
      field_simp [hd₁.ne']
      ring
    rw [hid]
    calc |(q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p)|
        ≤ |(q / d₁) * (n₂ * d₁ - n₁ * d₂)| + |(d₂ / d₁) * (n₁ * q - d₁ * p)| := abs_add_le _ _
      _ = (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
          rw [abs_mul, abs_mul, abs_of_pos (div_pos hq hd₁), abs_of_pos (div_pos hd₂ hd₁)]
  refine ⟨h1, fun hdet hnp hqd => ?_⟩
  have hq_div : q / d₁ ≤ 1 := (div_le_one hd₁).mpr hqd
  have hnp_div : (d₂ / d₁) * |n₁ * q - d₁ * p| ≤ d₂ := by
    calc (d₂ / d₁) * |n₁ * q - d₁ * p| ≤ (d₂ / d₁) * d₁ :=
          mul_le_mul_of_nonneg_left hnp (div_pos hd₂ hd₁).le
      _ = d₂ := div_mul_cancel₀ d₂ hd₁.ne'
  rw [hdet, mul_one] at h1
  linarith

end OMA.P_arxiv_1805_06062

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062.main :=
  OMA.P_arxiv_1805_06062.solution
