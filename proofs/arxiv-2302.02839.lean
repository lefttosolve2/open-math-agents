import OMAStatements.S_arxiv_2302_02839

open OMA.S_arxiv_2302_02839 Real ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_02839.main := by
  intro σ α hσ _ hA y
  let A := α + (1-α)*σ^2
  let s := adjustedSD σ α
  have hσ0 : 0 < σ := zero_lt_one.trans_le hσ
  have hs : 0 < s := div_pos hσ0 (Real.sqrt_pos.mpr hA)
  have hsq : s^2 = σ^2 / A := by
    change (σ / Real.sqrt A)^2 = _
    rw [div_pow, Real.sq_sqrt hA.le]
  let E := (1/2-1/(2*σ^2))*y^2
  have hpow : densityRatio σ y ^ α = (σ^α)⁻¹ * Real.exp (E*α) := by
    change (1/σ * Real.exp E)^α = _
    rw [one_div, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.inv_rpow hσ0.le, ← Real.exp_mul]
  have hexp : E*α + -(y^2)/2 = -(y^2)/(2*s^2) := by
    rw [hsq]
    dsimp [E,A]
    field_simp [hσ0.ne', hA.ne'] <;> ring
  have hrad : Real.sqrt (2*Real.pi*s^2) = Real.sqrt (2*Real.pi)*s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  change (σ ^ α / s) * densityRatio σ y ^ α * gaussianPDFReal 0 1 y =
    gaussianPDFReal 0 (Real.toNNReal (s ^ 2)) y
  rw [hpow]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, Real.coe_toNNReal _ (sq_nonneg s),
    sub_zero, hrad]
  calc
    _ = (Real.sqrt (2*Real.pi)*s)⁻¹ *
        (Real.exp (E*α) * Real.exp (-(y^2)/2)) := by
      field_simp [hs.ne', (Real.rpow_pos_of_pos hσ0 α).ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < 2*Real.pi)).ne'] <;> ring
    _ = _ := by rw [← Real.exp_add, hexp]
