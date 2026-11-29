import OMAStatements.S_mse_2136608

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mse_2136608.main := by
  intro k _ n f
  dsimp only
  refine ⟨inferInstance, inferInstance, fun hp => ?_⟩
  have : IsGalois (FractionRing (MvPolynomial (Fin (n + 1)) k))
      (((MvPolynomial.finSuccEquiv k (n + 1) f).map
        (algebraMap (MvPolynomial (Fin (n + 1)) k)
          (FractionRing (MvPolynomial (Fin (n + 1)) k)))).SplittingField) :=
    IsGalois.of_separable_splitting_field hp
  exact ⟨inferInstance, IsGalois.intermediateFieldEquivSubgroup, fun _ => rfl⟩
