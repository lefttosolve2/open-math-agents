import OMAStatements.S_mo_68706
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_68706.main := by
  refine ⟨?_, ?_⟩
  · intro R S _ _ _ _ x hx
    have h := ringKrullDim_le_of_surjective (aeval (R := R) x).toRingHom hx
    rwa [Polynomial.ringKrullDim_of_isNoetherianRing] at h
  · intro R _ _ _
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hinj : Function.Injective (algebraMap R (FractionRing R)) :=
      IsFractionRing.injective R (FractionRing R)
    have hϖ0 : algebraMap R (FractionRing R) ϖ ≠ 0 := by
      intro h
      exact hϖ.ne_zero (hinj (by rw [h, map_zero]))
    refine ⟨(algebraMap R (FractionRing R) ϖ)⁻¹, hinj, ?_, ?_, ?_,
      ringKrullDim_eq_zero_of_field _, IsDiscreteValuationRing.ringKrullDim_eq_one R⟩
    · intro y
      obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) y
      have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
      obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hϖ
      refine ⟨C (a * ((u⁻¹ : Rˣ) : R)) * X ^ n, ?_⟩
      have hu : algebraMap R (FractionRing R) (u : R) *
          algebraMap R (FractionRing R) ((u⁻¹ : Rˣ) : R) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hu0 : algebraMap R (FractionRing R) (u : R) ≠ 0 := by
        intro h
        rw [h, zero_mul] at hu
        exact zero_ne_one hu
      have hu' : algebraMap R (FractionRing R) ((u⁻¹ : Rˣ) : R) =
          (algebraMap R (FractionRing R) (u : R))⁻¹ := eq_inv_of_mul_eq_one_right hu
      simp only [map_mul, map_pow, aeval_C, aeval_X, hu']
      rw [inv_pow, div_eq_mul_inv, mul_inv, mul_assoc]
    · refine ⟨C ϖ * X - 1, ?_, ?_⟩
      · intro h0
        have := congrArg (fun p => Polynomial.coeff p 0) h0
        simp at this
      · simp only [map_sub, map_mul, map_one, aeval_C, aeval_X]
        rw [mul_inv_cancel₀ hϖ0, sub_self]
    · intro hint
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      have h1 : algebraMap R (FractionRing R) (ϖ * y) = algebraMap R (FractionRing R) 1 := by
        rw [map_mul, hy, mul_inv_cancel₀ hϖ0, map_one]
      exact hϖ.not_isUnit (IsUnit.of_mul_eq_one y (hinj h1))
