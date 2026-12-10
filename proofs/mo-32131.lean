import OMAStatements.S_mo_32131

open OMA.S_mo_32131

namespace OMA.P_mo_32131

lemma cc_zeta : MvPowerSeries.constantCoeff zeta = 1 := rfl

lemma coeff_zeta (n : {p : ℕ // p.Prime} →₀ ℕ) : MvPowerSeries.coeff n zeta = 1 := rfl

end OMA.P_mo_32131

theorem OMA.solution : type_of% @OMA.S_mo_32131.main := by
  classical
  set p2 : {p : ℕ // p.Prime} := ⟨2, Nat.prime_two⟩
  set D0 : Derivation ℚ Series Series := MvPowerSeries.pderiv ℚ p2
  set u : Series := D0 zeta
  have hu : MvPowerSeries.constantCoeff u ≠ 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [u, D0, MvPowerSeries.coeff_pderiv]
    rw [OMA.P_mo_32131.coeff_zeta]
    simp
  set D : Derivation ℚ Series Series := u⁻¹ • D0
  have hD : D zeta = 1 := by
    simp only [D, Derivation.smul_apply, smul_eq_mul]
    exact MvPowerSeries.inv_mul_cancel u hu
  set h : Series := zeta - 1
  have hh : MvPowerSeries.constantCoeff h = 0 := by
    simp [h, OMA.P_mo_32131.cc_zeta]
  have ha : PowerSeries.HasSubst h := PowerSeries.HasSubst.of_constantCoeff_zero hh
  set B : PowerSeries ℚ := PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
  have hB : B ^ 2 = 1 + PowerSeries.X := by
    have : (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) := by norm_num
    rw [sq, ← PowerSeries.binomialSeries_add, this, PowerSeries.binomialSeries_nat, pow_one]
  set f : Series := PowerSeries.subst h B
  have hf2 : f ^ 2 = zeta := by
    simp only [f]
    rw [← PowerSeries.subst_pow ha, hB, PowerSeries.subst_add ha, PowerSeries.subst_X ha]
    rw [← PowerSeries.coe_substAlgHom ha, map_one]
    simp [h]
  have hf0 : MvPowerSeries.constantCoeff f = 1 := by
    simp only [f]
    rw [PowerSeries.constantCoeff_subst ha]
    rw [finsum_eq_single _ 0]
    · simp [B]
    · intro d hd
      simp [map_pow, hh, zero_pow hd]
  refine ⟨D, f, ?_, hf0, hf2, ?_⟩
  · intro k
    rw [Derivation.leibniz_pow, hD, smul_eq_mul, mul_one, nsmul_eq_mul]
  · have := congrArg D hf2
    rw [Derivation.leibniz_pow, hD] at this
    simpa [smul_eq_mul, nsmul_eq_mul, mul_assoc] using this
