import OMAStatements.S_arxiv_2311_06526
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_06526.main := by
  intro d₁ d₂ hd₁ hd₂ hd ε hε
  have hd3 : 0 < 1 - d₁ - d₂ := by linarith
  set d₃ := 1 - d₁ - d₂ with hd₃def
  set M : ℝ := ε ^ (-1 / d₃) with hM
  have hMpos : 0 < M := Real.rpow_pos_of_pos hε _
  have hMd : M ^ d₃ = ε⁻¹ := by
    rw [hM, ← Real.rpow_mul hε.le]
    have : -1 / d₃ * d₃ = -1 := by field_simp
    rw [this, Real.rpow_neg_one]
  refine ⟨ε * M, mul_pos hε hMpos, ?_⟩
  intro A B hA hB
  have key := Real.geom_mean_le_arith_mean3_weighted hd₁.le hd₂.le hd3.le hA hB hMpos.le
    (by rw [hd₃def]; ring)
  rw [hMd] at key
  have h1 : d₁ * A ≤ A := by nlinarith
  have h2 : d₂ * B ≤ B := by nlinarith
  have h3 : d₃ * M ≤ M := by nlinarith
  have hX : A ^ d₁ * B ^ d₂ * ε⁻¹ ≤ A + B + M := by linarith
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
  have := mul_le_mul_of_nonneg_left hX hε.le
  have e : ε * (A ^ d₁ * B ^ d₂ * ε⁻¹) = A ^ d₁ * B ^ d₂ := by field_simp
  rw [e] at this
  linarith
