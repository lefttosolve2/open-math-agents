import OMAStatements.S_mo_63910
import Mathlib

/-!
Over a Noetherian ring the duals of finite modules are finite (they embed into the dual of a
finite free module), hence finitely presented, and a finitely presented flat module is
projective. (→) `Dual M` projective gives `Dual (Dual M)` projective, hence flat.
(←) `Dual (Dual M)` projective gives `Dual (Dual (Dual M))` projective, and `Dual M` is a
retract of it (evaluation, with retraction the transpose of evaluation), hence projective,
hence flat.
-/

theorem OMA.solution : type_of% @OMA.S_mo_63910.main := by
  intro R M _ _ _ _ _
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have h1 : Module.Finite R (Module.Dual R M) :=
    Module.Finite.of_injective f.dualMap (LinearMap.dualMap_injective_of_surjective hf)
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' R (Module.Dual R M)
  have h2 : Module.Finite R (Module.Dual R (Module.Dual R M)) :=
    Module.Finite.of_injective g.dualMap (LinearMap.dualMap_injective_of_surjective hg)
  constructor
  · intro h
    have _ : Module.FinitePresentation R (Module.Dual R M) :=
      Module.finitePresentation_of_finite R (Module.Dual R M)
    have _ : Module.Projective R (Module.Dual R M) :=
      Module.Flat.projective_of_finitePresentation
    infer_instance
  · intro h
    have _ : Module.FinitePresentation R (Module.Dual R (Module.Dual R M)) :=
      Module.finitePresentation_of_finite R (Module.Dual R (Module.Dual R M))
    have _ : Module.Projective R (Module.Dual R (Module.Dual R M)) :=
      Module.Flat.projective_of_finitePresentation
    have _ : Module.Projective R (Module.Dual R M) :=
      Module.Projective.of_split (Module.Dual.eval R (Module.Dual R M))
        (Module.Dual.eval R M).dualMap (by ext φ x; rfl)
    infer_instance
