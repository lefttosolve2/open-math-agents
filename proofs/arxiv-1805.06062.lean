import OMAStatements.S_arxiv_1805_06062
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062.main := by
  intro n₁ d₁ n₂ d₂ p q hd₁ hd₂ hq
  have hident : d₁ * (n₂ * q - d₂ * p) = q * (n₂ * d₁ - n₁ * d₂) + d₂ * (n₁ * q - d₁ * p) := by ring
  have hbase : |n₂ * q - d₂ * p| ≤
      (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    calc
      |n₂ * q - d₂ * p| =
          |q * (n₂ * d₁ - n₁ * d₂) + d₂ * (n₁ * q - d₁ * p)| / d₁ := by
            rw [← hident, abs_mul, abs_of_pos hd₁]
            field_simp
      _ ≤ (|q * (n₂ * d₁ - n₁ * d₂)| +
          |d₂ * (n₁ * q - d₁ * p)|) / d₁ := by
            gcongr
            exact abs_add_le _ _
      _ = (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
        rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_pos hd₂]
        field_simp
  constructor
  · exact hbase
  · intro hA hB hqle
    have hqratio : q / d₁ ≤ 1 := (div_le_iff₀ hd₁).2 (by linarith)
    have hbound : (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| ≤ 1 + d₂ := by
      rw [hA] at *
      have hratio : d₂ / d₁ * |n₁ * q - d₁ * p| ≤ d₂ := by
        have hh : d₂ * |n₁ * q - d₁ * p| ≤ d₂ * d₁ :=
          mul_le_mul_of_nonneg_left hB (le_of_lt hd₂)
        calc
          d₂ / d₁ * |n₁ * q - d₁ * p| =
              (d₂ * |n₁ * q - d₁ * p|) / d₁ := by ring
          _ ≤ d₂ := (div_le_iff₀ hd₁).2 hh
      nlinarith
    exact le_trans hbase hbound
