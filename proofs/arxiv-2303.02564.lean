import OMAStatements.S_arxiv_2303_02564
import Mathlib

open OMA.S_arxiv_2303_02564 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02564.main := by
  intro β α hβ ⟨hα0, hα1⟩
  have hg : (0 : ℝ) < grading := by unfold grading; norm_num
  refine ⟨grading * 3 / (α * β), by positivity, ?_⟩
  intro N ε hN _ hε hεN _ _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hε1 : ε ≤ 1 := hεN.trans (inv_le_one_of_one_le₀ hN1)
  have hNε : (N : ℝ) * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hεN hNpos.le
    rwa [mul_inv_cancel₀ hNpos.ne'] at this
  set A := ε + 2 * (1 - ε) / N with hA
  have hApos : 0 < A := by
    have : 0 ≤ 2 * (1 - ε) / N := div_nonneg (by linarith) hNpos.le
    linarith
  have h1 : 1 - 2 * (1 - ε) * (1 / 2) = ε := by ring
  have h2 : 1 - 2 * (1 - ε) * (1 / 2 - (N : ℝ)⁻¹) = A := by rw [hA]; field_simp; ring
  have hD : xLayer ε β (1 / 2) - xLayer ε β (1 / 2 - (N : ℝ)⁻¹) =
      grading * ε / β * Real.log (A / ε) := by
    unfold xLayer
    rw [h1, h2, Real.log_div hApos.ne' hε.ne']
    ring
  rw [hD]
  have hAle : A / ε ≤ 3 / (N * ε) := by
    rw [div_le_div_iff₀ hε (by positivity)]
    have : A * N ≤ 3 := by
      rw [hA]; field_simp
      nlinarith
    nlinarith
  have hlog : Real.log (A / ε) ≤ (3 / (N * ε)) ^ α / α :=
    (Real.log_le_rpow_div (by positivity) hα0).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hAle hα0.le) hα0.le)
  have hsplit : (3 / (N * ε)) ^ α = 3 ^ α * ((N : ℝ) ^ (-α) * ε ^ (-α)) := by
    rw [Real.div_rpow (by norm_num) (by positivity), Real.mul_rpow hNpos.le hε.le,
      Real.rpow_neg hNpos.le, Real.rpow_neg hε.le]
    field_simp
  have h3 : (3 : ℝ) ^ α ≤ 3 := by
    calc (3 : ℝ) ^ α ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = 3 := Real.rpow_one 3
  have hεα : ε * ε ^ (-α) = ε ^ (1 - α) := by
    rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_one]
  have hcoef : 0 ≤ grading * ε / β := by positivity
  calc grading * ε / β * Real.log (A / ε) ≤ grading * ε / β * ((3 / (N * ε)) ^ α / α) :=
        mul_le_mul_of_nonneg_left hlog hcoef
    _ = grading / (α * β) * 3 ^ α * (ε * ε ^ (-α)) * (N : ℝ) ^ (-α) := by
        rw [hsplit]; field_simp
    _ ≤ grading / (α * β) * 3 * (ε * ε ^ (-α)) * (N : ℝ) ^ (-α) := by
        gcongr
    _ = grading * 3 / (α * β) * ε ^ (1 - α) * (N : ℝ) ^ (-α) := by
        rw [hεα]; ring
