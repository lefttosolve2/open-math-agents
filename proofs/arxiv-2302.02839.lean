import OMAStatements.S_arxiv_2302_02839
import Mathlib

/-!
Write D = alpha + (1 - alpha) sigma^2. The power of the density ratio is
sigma^(-alpha) exp(alpha (1/2 - 1/(2 sigma^2)) y^2), the new variance is sigma^2 / D,
the exponents add up to -y^2 / (2 sigma^2 / D) and the prefactors match since
sqrt (2 pi sigma^2 / D) = sqrt (2 pi) sigma / sqrt D.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_02839.main := by
  intro σ α hσ _ hD y
  have hσ0 : 0 < σ := by linarith
  have hσne : σ ≠ 0 := hσ0.ne'
  have hP : σ ^ α ≠ 0 := (Real.rpow_pos_of_pos hσ0 α).ne'
  have hv : ((Real.toNNReal (OMA.S_arxiv_2302_02839.adjustedSD σ α ^ 2)) : ℝ)
      = σ ^ 2 / (α + (1 - α) * σ ^ 2) := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), OMA.S_arxiv_2302_02839.adjustedSD, div_pow,
      Real.sq_sqrt hD.le]
  have hexp : -y ^ 2 / (2 * (σ ^ 2 / (α + (1 - α) * σ ^ 2)))
      = (1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α + -y ^ 2 / 2 := by
    rw [mul_div_assoc', div_div_eq_mul_div]
    linear_combination (-(y ^ 2 / 2) * (1 - α) * (σ * σ⁻¹ + 1)) * mul_inv_cancel₀ hσne
  have hsq : Real.sqrt (2 * Real.pi * (σ ^ 2 / (α + (1 - α) * σ ^ 2)))
      = Real.sqrt (2 * Real.pi) * σ / Real.sqrt (α + (1 - α) * σ ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ hD.le, Real.sqrt_sq hσ0.le,
      mul_div_assoc]
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, hv]
  simp only [OMA.S_arxiv_2302_02839.densityRatio, OMA.S_arxiv_2302_02839.adjustedSD]
  rw [Real.mul_rpow (one_div_pos.2 hσ0).le (Real.exp_pos _).le,
    Real.div_rpow zero_le_one hσ0.le, Real.one_rpow, ← Real.exp_mul, hexp, Real.exp_add, hsq,
    div_div_eq_mul_div, inv_div]
  linear_combination (Real.sqrt (α + (1 - α) * σ ^ 2) / σ * (Real.sqrt (2 * Real.pi))⁻¹ *
    Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α) * Real.exp (-y ^ 2 / 2)) *
    mul_inv_cancel₀ hP
