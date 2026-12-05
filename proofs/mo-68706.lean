import OMAStatements.S_mo_68706

-- Problem: Krull dimension of non-integral extensions
-- Upstream: formal-conjectures statements/mo-68706.lean (declaration OMA.S_mo_68706.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

open Polynomial

namespace OMA.S_mo_68706

theorem part1 (R S : Type*) [CommRing R] [IsNoetherianRing R] [CommRing S]
    [Algebra R S] (x : S) (hx : Function.Surjective (aeval (R := R) x)) :
    ringKrullDim S ≤ ringKrullDim R + 1 := by
  rw [← Polynomial.ringKrullDim_of_isNoetherianRing]
  exact ringKrullDim_le_of_surjective (aeval x).toRingHom hx

theorem part2 (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    ∃ x : FractionRing R, Function.Injective (algebraMap R (FractionRing R)) ∧
      Function.Surjective (aeval (R := R) x) ∧ IsAlgebraic R x ∧ ¬ IsIntegral R x ∧
      ringKrullDim (FractionRing R) = 0 ∧ ringKrullDim R = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπK : algebraMap R (FractionRing R) π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hπ0
  refine ⟨(algebraMap R (FractionRing R) π)⁻¹, IsFractionRing.injective R (FractionRing R),
    ?_, ?_, ?_, ringKrullDim_eq_zero_of_field (FractionRing R),
    IsDiscreteValuationRing.ringKrullDim_eq_one R⟩
  · intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hπ
    refine ⟨C (a * ↑u⁻¹) * X ^ n, ?_⟩
    have hu' : algebraMap R (FractionRing R) (u : R) * algebraMap R (FractionRing R) (↑u⁻¹ : R) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have huK : algebraMap R (FractionRing R) (u : R) ≠ 0 := by
      intro h; rw [h, zero_mul] at hu'; exact zero_ne_one hu'
    rw [hu]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    rw [eq_inv_of_mul_eq_one_right hu', div_eq_mul_inv, mul_inv, inv_pow, mul_assoc]
  · exact (IsLocalization.isAlgebraic (FractionRing R) (nonZeroDivisors R)).isAlgebraic _
  · intro hint
    obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := FractionRing R)).mp hint
    apply hπ.not_isUnit
    have : algebraMap R (FractionRing R) (r * π) = algebraMap R (FractionRing R) 1 := by
      rw [map_mul, hr, inv_mul_cancel₀ hπK, map_one]
    exact IsUnit.of_mul_eq_one_right r (IsFractionRing.injective R (FractionRing R) this)

end OMA.S_mo_68706

theorem OMA.solution : type_of% @OMA.S_mo_68706.main :=
  ⟨fun R S _ _ _ _ x hx => OMA.S_mo_68706.part1 R S x hx, fun R _ _ _ => OMA.S_mo_68706.part2 R⟩
