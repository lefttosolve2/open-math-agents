import OMAStatements.S_arxiv_2302_02839
import Mathlib

open OMA.S_arxiv_2302_02839

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_02839.main := by
  intro σ α hσ hα hD y
  have hσ0 : 0 < σ := by linarith
  have hsD : 0 < Real.sqrt (α + (1 - α) * σ ^ 2) := Real.sqrt_pos.2 hD
  have hv : ((Real.toNNReal (adjustedSD σ α ^ 2) : ℝ)) = σ ^ 2 / (α + (1 - α) * σ ^ 2) := by
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    unfold adjustedSD
    rw [div_pow, Real.sq_sqrt hD.le]
  have hdr : densityRatio σ y ^ α =
      (σ ^ α)⁻¹ * Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α) := by
    unfold densityRatio
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, one_div,
      Real.inv_rpow hσ0.le]
  have hsq : Real.sqrt (2 * Real.pi * (σ ^ 2 / (α + (1 - α) * σ ^ 2))) =
      Real.sqrt (2 * Real.pi) * σ / Real.sqrt (α + (1 - α) * σ ^ 2) := by
    rw [show 2 * Real.pi * (σ ^ 2 / (α + (1 - α) * σ ^ 2)) =
        (2 * Real.pi) * σ ^ 2 / (α + (1 - α) * σ ^ 2) by ring,
      Real.sqrt_div' _ hD.le, Real.sqrt_mul' _ (sq_nonneg σ), Real.sqrt_sq hσ0.le]
  have hexp : Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α) *
      Real.exp (-y ^ 2 / 2) =
      Real.exp (-y ^ 2 / (2 * (σ ^ 2 / (α + (1 - α) * σ ^ 2)))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hpow : 0 < σ ^ α := Real.rpow_pos_of_pos hσ0 α
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  simp only [ProbabilityTheory.gaussianPDFReal, hv, NNReal.coe_one, hdr, sub_zero, mul_one]
  rw [hsq]
  rw [← hexp]
  unfold adjustedSD
  field_simp
