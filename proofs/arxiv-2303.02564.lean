import OMAStatements.S_arxiv_2303_02564
import Mathlib

open OMA.S_arxiv_2303_02564

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02564.main := by
  intro β α hβ hα
  obtain ⟨hα0, hα1⟩ := hα
  refine ⟨grading * 3 / (α * β), by unfold grading; positivity, ?_⟩
  intro N ε hN _ hε hεN _ _
  have hNr : (4:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hNinv : (0:ℝ) < (N:ℝ)⁻¹ := inv_pos.mpr hNpos
  have hNinv1 : (N:ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    linarith
  have hε1 : ε ≤ 1 := by linarith
  have hεinv : (0:ℝ) < ε⁻¹ := inv_pos.mpr hε
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ε + 2 * (1 - ε) * (N:ℝ)⁻¹ := ⟨_, rfl⟩
  have hBpos : 0 < B := by
    rw [hB]
    have : 0 ≤ 2 * (1 - ε) * (N:ℝ)⁻¹ := mul_nonneg (by linarith) hNinv.le
    linarith
  have hBle : B ≤ 3 * (N:ℝ)⁻¹ := by
    rw [hB]
    nlinarith [mul_nonneg hε.le hNinv.le]
  have hdiff : xLayer ε β (1 / 2) - xLayer ε β (1 / 2 - (N : ℝ)⁻¹)
      = grading * ε / β * Real.log (B / ε) := by
    unfold xLayer
    have e1 : 1 - 2 * (1 - ε) * (1 / 2) = ε := by ring
    have e2 : 1 - 2 * (1 - ε) * (1 / 2 - (N:ℝ)⁻¹) = B := by rw [hB]; ring
    rw [e1, e2, Real.log_div hBpos.ne' hε.ne']
    ring
  rw [hdiff]
  have hz : B / ε ≤ 3 * ((N:ℝ)⁻¹ * ε⁻¹) := by
    rw [div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_right hBle hεinv.le
    linarith
  have hzpos : 0 < B / ε := div_pos hBpos hε
  have hNa : (0:ℝ) < (N:ℝ) ^ (-α) := Real.rpow_pos_of_pos hNpos _
  have hεa : (0:ℝ) < ε ^ (-α) := Real.rpow_pos_of_pos hε _
  have h3 : (3:ℝ) ^ α ≤ 3 := by
    calc (3:ℝ) ^ α ≤ 3 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = 3 := Real.rpow_one 3
  have hlog : Real.log (B / ε) ≤ 3 * ((N:ℝ) ^ (-α) * ε ^ (-α)) / α := by
    calc Real.log (B / ε) ≤ (B / ε) ^ α / α := Real.log_le_rpow_div hzpos.le hα0
      _ ≤ (3 * ((N:ℝ)⁻¹ * ε⁻¹)) ^ α / α :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hzpos.le hz hα0.le) hα0.le
      _ = 3 ^ α * ((N:ℝ) ^ (-α) * ε ^ (-α)) / α := by
          rw [Real.mul_rpow (by norm_num) (mul_pos hNinv hεinv).le,
            Real.mul_rpow hNinv.le hεinv.le, Real.inv_rpow hNpos.le, Real.inv_rpow hε.le,
            Real.rpow_neg hNpos.le, Real.rpow_neg hε.le]
      _ ≤ 3 * ((N:ℝ) ^ (-α) * ε ^ (-α)) / α :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right h3 (mul_pos hNa hεa).le) hα0.le
  have hpow : ε ^ (1 - α) = ε * ε ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_one]
  rw [hpow]
  have hg : 0 ≤ grading * ε / β := by unfold grading; positivity
  calc grading * ε / β * Real.log (B / ε)
      ≤ grading * ε / β * (3 * ((N:ℝ) ^ (-α) * ε ^ (-α)) / α) :=
        mul_le_mul_of_nonneg_left hlog hg
    _ = grading * 3 / (α * β) * (ε * ε ^ (-α)) * (N:ℝ) ^ (-α) := by
        field_simp
