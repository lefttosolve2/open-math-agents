import OMAStatements.S_arxiv_2303_02564

open OMA.S_arxiv_2303_02564 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02564.main := by
  intro β α hβ hα
  obtain ⟨hα0, hα1⟩ := hα
  have hg : grading = 5 / 2 := rfl
  refine ⟨grading * 3 / (α * β), by rw [hg]; positivity, ?_⟩
  intro N ε hN _ hε hεN _ _
  have hNr : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hεN' : ε * N ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hεN hNpos.le
    rwa [inv_mul_cancel₀ hNpos.ne'] at this
  have hε1 : ε < 1 := by nlinarith
  set y := ε + 2 * (1 - ε) / N with hy
  have hypos : 0 < y := by rw [hy]; have : 0 < 2 * (1 - ε) / N := by apply div_pos <;> linarith
                           linarith
  have h1 : (1:ℝ) - 2 * (1 - ε) * (1/2) = ε := by ring
  have h2 : (1:ℝ) - 2 * (1 - ε) * (1/2 - (N:ℝ)⁻¹) = y := by rw [hy]; field_simp; ring
  have hdiff : xLayer ε β (1 / 2) - xLayer ε β (1 / 2 - (N : ℝ)⁻¹)
      = grading * ε / β * Real.log (y / ε) := by
    unfold xLayer
    rw [h1, h2, Real.log_div hypos.ne' hε.ne']
    ring
  rw [hdiff]
  have hyle : y / ε ≤ 3 / N * ε⁻¹ := by
    rw [div_le_iff₀ hε, hy]
    have : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
    have h3 : 2 * (1 - ε) / N ≤ 2 / N := by
      apply div_le_div_of_nonneg_right _ hNpos.le; linarith
    have h4 : ε ≤ 1 / N := by rw [one_div]; exact hεN
    calc ε + 2 * (1 - ε) / N ≤ 3 / N := by
          have : 3 / (N:ℝ) = 1 / N + 2 / N := by ring
          linarith
      _ = 3 / N * ε⁻¹ * ε := by rw [mul_assoc, this, mul_one]
  have hlog : Real.log (y / ε) ≤ (y / ε) ^ α / α :=
    Real.log_le_rpow_div (by positivity) hα0
  have hpow : (y / ε) ^ α ≤ (3 / N * ε⁻¹) ^ α :=
    Real.rpow_le_rpow (by positivity) hyle hα0.le
  have hsplit : (3 / N * ε⁻¹) ^ α = 3 ^ α * (N:ℝ) ^ (-α) * ε ^ (-α) := by
    rw [Real.mul_rpow (by positivity) (by positivity), div_eq_mul_inv,
      Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg hNpos.le,
      Real.rpow_neg hε.le, Real.inv_rpow hNpos.le, Real.inv_rpow hε.le]
  have h3a : (3:ℝ) ^ α ≤ 3 := by
    calc (3:ℝ) ^ α ≤ 3 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = 3 := Real.rpow_one 3
  have hεsplit : ε ^ (1 - α) = ε * ε ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_one]
  rw [hεsplit]
  have hA : 0 ≤ grading * ε / β := by rw [hg]; positivity
  have hNa : 0 ≤ (N:ℝ) ^ (-α) := by positivity
  have hEa : 0 ≤ ε ^ (-α) := by positivity
  calc grading * ε / β * Real.log (y / ε)
      ≤ grading * ε / β * ((3 / N * ε⁻¹) ^ α / α) := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact hlog.trans (div_le_div_of_nonneg_right hpow hα0.le)
    _ = grading * ε / β * (3 ^ α * (N:ℝ) ^ (-α) * ε ^ (-α)) / α := by rw [hsplit]; ring
    _ ≤ grading * ε / β * (3 * (N:ℝ) ^ (-α) * ε ^ (-α)) / α := by
        apply div_le_div_of_nonneg_right _ hα0.le
        apply mul_le_mul_of_nonneg_left _ hA
        apply mul_le_mul_of_nonneg_right _ hEa
        exact mul_le_mul_of_nonneg_right h3a hNa
    _ = grading * 3 / (α * β) * (ε * ε ^ (-α)) * (N:ℝ) ^ (-α) := by
        field_simp
