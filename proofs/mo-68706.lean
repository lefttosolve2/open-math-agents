import OMAStatements.S_mo_68706
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_68706.main := by
  refine ⟨?_, ?_⟩
  · intro R S _ _ _ _ x hx
    have h1 := ringKrullDim_le_of_surjective
      (Polynomial.aeval (R := R) x : Polynomial R →ₐ[R] S).toRingHom (by exact hx)
    rwa [Polynomial.ringKrullDim_of_isNoetherianRing] at h1
  · intro R _ _ _
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hinj : Function.Injective (algebraMap R (FractionRing R)) :=
      IsFractionRing.injective R _
    have hϖ0 : algebraMap R (FractionRing R) ϖ ≠ 0 := by
      intro h
      exact hϖ.ne_zero (hinj (by rw [h, map_zero]))
    refine ⟨(algebraMap R (FractionRing R) ϖ)⁻¹, hinj, ?_, ?_, ?_,
      ringKrullDim_eq_zero_of_field _, IsDiscreteValuationRing.ringKrullDim_eq_one R⟩
    · intro z
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb0 hϖ
      have hb' : algebraMap R (FractionRing R) b ≠ 0 := by
        intro h
        exact hb0 (hinj (by rw [h, map_zero]))
      have hu' : algebraMap R (FractionRing R) b * algebraMap R (FractionRing R) (u : R) =
          (algebraMap R (FractionRing R) ϖ) ^ n := by
        rw [← map_mul, hu, map_pow]
      have hu0 : algebraMap R (FractionRing R) (u : R) ≠ 0 := by
        intro h
        rw [h, mul_zero] at hu'
        exact pow_ne_zero n hϖ0 hu'.symm
      refine ⟨Polynomial.C (a * (u : R)) * Polynomial.X ^ n, ?_⟩
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rw [inv_pow, ← hu']
      first
        | (field_simp; done)
        | (field_simp; ring)
    · haveI := IsLocalization.isAlgebraic (S := FractionRing R) (nonZeroDivisors R)
      exact Algebra.IsAlgebraic.isAlgebraic _
    · intro hint
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      have h1 : algebraMap R (FractionRing R) (y * ϖ) = 1 := by
        rw [map_mul, hy, inv_mul_cancel₀ hϖ0]
      have h2 : y * ϖ = 1 := hinj (by rw [h1, map_one])
      exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨y, by rw [mul_comm]; exact h2⟩)
