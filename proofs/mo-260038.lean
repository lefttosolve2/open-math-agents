import OMAStatements.S_mo_260038
import Mathlib

open OMA.S_mo_260038 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260038.main) := by
  intro h
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime (⊥ : Ideal ℚ)) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
  have hH : IsHausdorff (IsLocalRing.maximalIdeal (Localization.AtPrime (⊥ : Ideal ℚ)))
      (Localization.AtPrime (⊥ : Ideal ℚ)) := by rw [hmax]; infer_instance
  have hP : IsPrecomplete (IsLocalRing.maximalIdeal (Localization.AtPrime (⊥ : Ideal ℚ)))
      (Localization.AtPrime (⊥ : Ideal ℚ)) := by rw [hmax]; infer_instance
  have hbij : Function.Bijective (algebraMap (Localization.AtPrime (⊥ : Ideal ℚ))
      (CompletedAtPrime (⊥ : Ideal ℚ))) := by
    constructor
    · intro a b hab
      rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply] at hab
      simpa using AdicCompletion.of_injective _ _ hab
    · intro c
      obtain ⟨l, hl⟩ := AdicCompletion.of_surjective _ _ c
      exact ⟨l, by rw [AdicCompletion.algebraMap_apply]; simpa using hl⟩
  have hLfield : IsField (Localization.AtPrime (⊥ : Ideal ℚ)) :=
    IsLocalRing.isField_iff_maximalIdeal_eq.2 hmax
  have hCfield : IsField (CompletedAtPrime (⊥ : Ideal ℚ)) :=
    (RingEquiv.ofBijective _ hbij).symm.toMulEquiv.isField hLfield
  have hdom : IsDomain (CompletedAtPrime (⊥ : Ideal ℚ)) := hCfield.isDomain
  obtain ⟨-, i, hinj, -⟩ := h ℚ ⊥
  have hsurj : Function.Surjective (algebraMap (CompletedAtPrime (⊥ : Ideal ℚ))
      (FractionRing (CompletedAtPrime (⊥ : Ideal ℚ)))) :=
    IsFractionRing.surjective_iff_isField.2 hCfield
  have hq : ∀ q : FractionQuotient (⊥ : Ideal ℚ), q = 0 := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨c, hc⟩ := hsurj x
    exact ⟨c, hc⟩
  exact one_ne_zero (hinj ((hq (i 1)).trans (hq (i 0)).symm))
