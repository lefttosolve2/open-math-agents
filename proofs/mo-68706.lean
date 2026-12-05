import OMAStatements.S_mo_68706

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_68706.main := by
  refine ⟨?_, ?_⟩
  · intro R S _ _ _ _ x hx
    rw [← Polynomial.ringKrullDim_of_isNoetherianRing]
    exact ringKrullDim_le_of_surjective (aeval x).toRingHom hx
  · intro R _ _ _
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R := R)
    have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
    set K := FractionRing R
    have hϖK : algebraMap R K ϖ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hϖ0
    refine ⟨(algebraMap R K ϖ)⁻¹, IsFractionRing.injective R K, ?_, ?_, ?_,
      ringKrullDim_eq_zero_of_field _, IsDiscreteValuationRing.ringKrullDim_eq_one R⟩
    · intro z
      obtain ⟨⟨a, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z
      have hd : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.2
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd hϖ
      refine ⟨C (a * ↑u⁻¹) * X ^ n, ?_⟩
      show _ = IsLocalization.mk' K a d
      rw [IsFractionRing.mk'_eq_div, hu]
      have hu' : algebraMap R K (u : R) * algebraMap R K (↑u⁻¹ : R) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hu0 : algebraMap R K (u : R) ≠ 0 := by
        intro h; rw [h, zero_mul] at hu'; exact zero_ne_one hu'
      have hden : algebraMap R K ((u : R) * ϖ ^ n) ≠ 0 := by
        rw [map_mul, map_pow]; exact mul_ne_zero hu0 (pow_ne_zero _ hϖK)
      have hp : ((algebraMap R K ϖ)⁻¹) ^ n * (algebraMap R K ϖ) ^ n = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hϖK, one_pow]
      rw [eq_div_iff hden]
      simp only [map_mul, aeval_C, map_pow, aeval_X]
      linear_combination (algebraMap R K a) * (((algebraMap R K ϖ)⁻¹) ^ n * (algebraMap R K ϖ) ^ n) * hu' + (algebraMap R K a) * hp
    · refine ⟨C ϖ * X - 1, ?_, ?_⟩
      · intro h
        have := congrArg (Polynomial.eval 0) h
        simp at this
      · simp only [map_sub, map_mul, aeval_C, aeval_X, map_one]
        exact sub_eq_zero.mpr (mul_inv_cancel₀ hϖK)
    · intro hint
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      apply hϖ.not_isUnit
      refine IsUnit.of_mul_eq_one r (IsFractionRing.injective R K ?_)
      rw [map_mul, hr, map_one, mul_inv_cancel₀ hϖK]
