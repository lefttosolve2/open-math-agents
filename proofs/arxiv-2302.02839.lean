import OMAStatements.S_arxiv_2302_02839
import Mathlib

open OMA.S_arxiv_2302_02839

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_02839.main := by
  intro σ α hσ1 hα hD y
  have hσ : 0 < σ := by linarith
  set D := α + (1 - α) * σ ^ 2 with hDdef
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hτ : adjustedSD σ α = σ / Real.sqrt D := rfl
  have hτpos : 0 < adjustedSD σ α := by rw [hτ]; positivity
  have hτ2 : adjustedSD σ α ^ 2 = σ ^ 2 / D := by
    rw [hτ, div_pow, Real.sq_sqrt hD.le]
  have hpow : densityRatio σ y ^ α =
      (σ ^ α)⁻¹ * Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α) := by
    unfold densityRatio
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, one_div, Real.inv_rpow hσ.le,
      ← Real.exp_mul]
  have hσα : 0 < σ ^ α := Real.rpow_pos_of_pos hσ α
  rw [hpow]
  unfold ProbabilityTheory.gaussianPDFReal
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [hτ2]
  have hs2 : Real.sqrt (2 * Real.pi * (σ ^ 2 / D)) = Real.sqrt (2 * Real.pi) * σ / Real.sqrt D := by
    rw [mul_div_assoc', Real.sqrt_div' _ hD.le, Real.sqrt_mul' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
  rw [hs2, hτ]
  have hexp : Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α) * Real.exp (-y ^ 2 / 2) =
      Real.exp (-y ^ 2 / (2 * (σ ^ 2 / D))) := by
    rw [← Real.exp_add]
    congr 1
    rw [hDdef]
    field_simp
    ring
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  calc σ ^ α / (σ / Real.sqrt D) * ((σ ^ α)⁻¹ * Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2))
      = (Real.sqrt (2 * Real.pi) * σ / Real.sqrt D)⁻¹ *
        (Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α) * Real.exp (-y ^ 2 / 2)) := by
        field_simp
    _ = _ := by rw [hexp]
