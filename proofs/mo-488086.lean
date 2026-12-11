import OMAStatements.S_mo_488086

open OMA.S_mo_488086 in
theorem OMA.solution : type_of% @OMA.S_mo_488086.main := by
  intro k l r m _ _ _ f g n
  have hb : PowerSeries.coeff n (bracket k l r f g) =
      ∑ j ∈ Finset.range (r+1), weight k l r j *
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((p.1 : ℂ)^j * PowerSeries.coeff p.1 f) *
          ((p.2 : ℂ)^(r-j) * PowerSeries.coeff p.2 g) := by
    simp only [bracket, map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_mul, Dpow,
      PowerSeries.coeff_mk, smul_eq_mul]
  simp only [U, PowerSeries.coeff_smul, map_sum, OMA.S_mo_488086.translate,
    PowerSeries.coeff_mk, smul_eq_mul, hb]
  rw [mul_assoc ((m:ℂ)⁻¹), Finset.sum_mul]
