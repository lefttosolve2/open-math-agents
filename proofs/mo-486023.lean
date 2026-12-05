import OMAStatements.S_mo_486023
import Mathlib

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_486023.main := by
  intro T _
  constructor
  · intro hbal A B f hinj hns
    by_contra hcon
    push Not at hcon
    have heq : pushout.inl f f = pushout.inr f f := by
      apply Monad.Algebra.Hom.ext
      ext b
      exact hcon b
    have hepi : Epi f := by
      constructor
      intro Z g h hgh
      have h1 : pushout.inl f f ≫ pushout.desc g h hgh = g := pushout.inl_desc _ _ _
      have h2 : pushout.inr f f ≫ pushout.desc g h hgh = h := pushout.inr_desc _ _ _
      exact h1.symm.trans ((congrArg (fun k => k ≫ pushout.desc g h hgh) heq).trans h2)
    have hmono : Mono f := by
      have : Mono f.f := (mono_iff_injective f.f).mpr hinj
      exact Monad.algebra_mono_of_mono T f
    have hiso : IsIso f := hbal.isIso_of_mono_of_epi f
    have hiso2 : IsIso ((Monad.forget T).map f) := inferInstance
    exact hns ((isIso_iff_bijective f.f).mp hiso2).2
  · intro hcond
    constructor
    intro A B f hmono hepi
    have hinj : Function.Injective f.f := by
      have hm : Mono ((Monad.forget T).map f) := inferInstance
      exact (mono_iff_injective f.f).mp hm
    have hsurj : Function.Surjective f.f := by
      by_contra hns
      obtain ⟨b, hb⟩ := hcond f hinj hns
      apply hb
      have hpp : pushout.inl f f = pushout.inr f f := by
        rw [← cancel_epi f]
        exact pushout.condition
      rw [hpp]
    have : IsIso f.f := (isIso_iff_bijective f.f).mpr ⟨hinj, hsurj⟩
    exact Monad.algebra_iso_of_iso T f
