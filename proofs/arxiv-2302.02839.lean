import OMAStatements.S_arxiv_2302_02839
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_02839.main := by
  intro σ α hσ hα hD y
  have hσ0 : 0 < σ := by linarith
  have hDne : α + (1 - α) * σ ^ 2 ≠ 0 := hD.ne'
  have hsD : 0 < Real.sqrt (α + (1 - α) * σ ^ 2) := Real.sqrt_pos.mpr hD
  have hsq : Real.sqrt (α + (1 - α) * σ ^ 2) ^ 2 = α + (1 - α) * σ ^ 2 := Real.sq_sqrt hD.le
  have hs : 0 < σ / Real.sqrt (α + (1 - α) * σ ^ 2) := div_pos hσ0 hsD
  have hpow : 0 < σ ^ α := Real.rpow_pos_of_pos hσ0 α
  have hpi : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h1 : OMA.S_arxiv_2302_02839.densityRatio σ y ^ α
      = (σ ^ α)⁻¹ * Real.exp (α * ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2)) := by
    unfold OMA.S_arxiv_2302_02839.densityRatio
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, one_div, Real.inv_rpow hσ0.le,
      ← Real.exp_mul, mul_comm α]
  have h2 : Real.sqrt (2 * Real.pi * (σ / Real.sqrt (α + (1 - α) * σ ^ 2)) ^ 2)
      = Real.sqrt (2 * Real.pi) * (σ / Real.sqrt (α + (1 - α) * σ ^ 2)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have h3 : Real.exp (α * ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2)) * Real.exp (-y ^ 2 / 2)
      = Real.exp (-y ^ 2 / (2 * (σ / Real.sqrt (α + (1 - α) * σ ^ 2)) ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, hsq]
    field_simp
    ring
  unfold OMA.S_arxiv_2302_02839.adjustedSD
  rw [h1]
  unfold ProbabilityTheory.gaussianPDFReal
  rw [Real.coe_toNNReal _ (sq_nonneg _), h2]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [← h3]
  field_simp
