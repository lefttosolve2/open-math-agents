import OMAStatements.S_mo_63910
import Mathlib

theorem Yfin {R N : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup N] [Module R N]
    [Module.Finite R N] : Module.Finite R (Module.Dual R N) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R N
  haveI : IsNoetherian R (Module.Dual R (Fin n → R)) := inferInstance
  exact Module.Finite.of_injective π.dualMap (LinearMap.dualMap_injective_of_surjective hπ)

theorem Yproj {R N : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Flat R N] : Module.Projective R N := by
  haveI := Module.finitePresentation_of_finite R N
  exact Module.Flat.projective_of_finitePresentation

theorem OMA.solution : type_of% @OMA.S_mo_63910.main := by
  intro R M _ _ _ _ _
  haveI h1 : Module.Finite R (Module.Dual R M) := Yfin
  haveI h2 : Module.Finite R (Module.Dual R (Module.Dual R M)) := Yfin
  constructor
  · intro hf
    haveI : Module.Projective R (Module.Dual R M) := Yproj
    infer_instance
  · intro hf
    haveI : Module.Projective R (Module.Dual R (Module.Dual R M)) := Yproj
    haveI : Module.Projective R (Module.Dual R (Module.Dual R (Module.Dual R M))) :=
      inferInstance
    haveI : Module.Projective R (Module.Dual R M) :=
      Module.Projective.of_split (Module.Dual.eval R (Module.Dual R M))
        (Module.Dual.eval R M).dualMap (by ext φ m; rfl)
    infer_instance
