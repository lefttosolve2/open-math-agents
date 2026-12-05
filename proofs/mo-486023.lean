import OMAStatements.S_mo_486023
open OMA.S_mo_486023
open CategoryTheory Limits
namespace OMAAux_S_mo_486023
open CategoryTheory Limits
theorem main_aux : ∀ (T : CategoryTheory.Monad (Type*))
    [HasPushouts (CategoryTheory.Monad.Algebra T)],
    Balanced (CategoryTheory.Monad.Algebra T) ↔
      ∀ {A B : CategoryTheory.Monad.Algebra T} (f : A ⟶ B),
        Function.Injective f.f → ¬ Function.Surjective f.f →
        ∃ b : B.A, (pushout.inl f f).f b ≠ (pushout.inr f f).f b  := by
  intro T _
  have hmono : ∀ {A B : CategoryTheory.Monad.Algebra T} (f : A ⟶ B),
      Mono f ↔ Function.Injective f.f := by
    intro A B f
    constructor
    · intro _
      have : Mono ((Monad.forget T).map f) := inferInstance
      exact (mono_iff_injective _).mp this
    · intro h
      have : Mono ((Monad.forget T).map f) := (mono_iff_injective _).mpr h
      exact (Monad.forget T).mono_of_mono_map this
  have hiso : ∀ {A B : CategoryTheory.Monad.Algebra T} (f : A ⟶ B),
      Function.Injective f.f → Function.Surjective f.f → IsIso f := by
    intro A B f hi hs
    have : IsIso ((Monad.forget T).map f) := (isIso_iff_bijective _).mpr ⟨hi, hs⟩
    exact isIso_of_reflects_iso f (Monad.forget T)
  have hepi : ∀ {A B : CategoryTheory.Monad.Algebra T} (f : A ⟶ B),
      Epi f ↔ ∀ b : B.A, (pushout.inl f f).f b = (pushout.inr f f).f b := by
    intro A B f
    constructor
    · intro _ b
      have h : pushout.inl f f = pushout.inr f f := by
        rw [← cancel_epi f]
        exact pushout.condition
      rw [h]
    · intro h
      have he : pushout.inl f f = pushout.inr f f := by
        apply Monad.Algebra.Hom.ext
        exact ConcreteCategory.hom_ext _ _ h
      constructor
      intro Z g k hgk
      have h1 : pushout.inl f f ≫ pushout.desc g k hgk = g := pushout.inl_desc _ _ _
      have h2 : pushout.inr f f ≫ pushout.desc g k hgk = k := pushout.inr_desc _ _ _
      exact h1.symm.trans ((congrArg (· ≫ pushout.desc g k hgk) he).trans h2)
  constructor
  · intro _ A B f hi hs
    by_contra hc
    push Not at hc
    have : Mono f := (hmono f).mpr hi
    have : Epi f := (hepi f).mpr hc
    have : IsIso f := isIso_of_mono_of_epi f
    apply hs
    have : IsIso ((Monad.forget T).map f) := inferInstance
    exact ((isIso_iff_bijective _).mp this).2
  · intro h
    constructor
    intro A B f _ _
    have hi : Function.Injective f.f := (hmono f).mp inferInstance
    apply hiso f hi
    by_contra hs
    obtain ⟨b, hb⟩ := h f hi hs
    exact hb ((hepi f).mp inferInstance b)
end OMAAux_S_mo_486023

theorem OMA.solution : type_of% @OMA.S_mo_486023.main := by exact @OMAAux_S_mo_486023.main_aux
