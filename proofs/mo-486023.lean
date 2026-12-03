import OMAStatements.S_mo_486023

namespace OMA.P_mo_486023
open OMA.S_mo_486023 CategoryTheory Limits

theorem solution : ∀ (T : CategoryTheory.Monad (Type*))
    [HasPushouts (CategoryTheory.Monad.Algebra T)],
    Balanced (CategoryTheory.Monad.Algebra T) ↔
      ∀ {A B : CategoryTheory.Monad.Algebra T} (f : A ⟶ B),
        Function.Injective f.f → ¬ Function.Surjective f.f →
        ∃ b : B.A, (pushout.inl f f).f b ≠ (pushout.inr f f).f b := by
  intro T _
  have hmono_iff : ∀ {A B : CategoryTheory.Monad.Algebra T} (f : A ⟶ B),
      Mono f ↔ Function.Injective f.f := by
    intro A B f
    constructor
    · intro hf
      have hm : Mono ((CategoryTheory.Monad.forget T).map f) := inferInstance
      exact (mono_iff_injective f.f).mp hm
    · intro hinj
      have hm : Mono ((CategoryTheory.Monad.forget T).map f) := (mono_iff_injective f.f).mpr hinj
      exact (CategoryTheory.Monad.forget T).mono_of_mono_map hm
  have hiso_iff : ∀ {A B : CategoryTheory.Monad.Algebra T} (f : A ⟶ B),
      IsIso f ↔ Function.Bijective f.f := by
    intro A B f
    constructor
    · intro hf
      have hi : IsIso ((CategoryTheory.Monad.forget T).map f) := inferInstance
      exact (isIso_iff_bijective f.f).mp hi
    · intro hbij
      have hi : IsIso ((CategoryTheory.Monad.forget T).map f) := (isIso_iff_bijective f.f).mpr hbij
      exact isIso_of_reflects_iso f (CategoryTheory.Monad.forget T)
  have hepi_iff : ∀ {A B : CategoryTheory.Monad.Algebra T} (f : A ⟶ B),
      Epi f ↔ pushout.inl f f = pushout.inr f f := by
    intro A B f
    constructor
    · intro hf
      exact (cancel_epi f).mp pushout.condition
    · intro heq
      refine ⟨fun {Z} g h hgh => ?_⟩
      let k := pushout.desc g h hgh
      calc g = pushout.inl f f ≫ k := (pushout.inl_desc g h hgh).symm
        _ = pushout.inr f f ≫ k := by rw [heq]
        _ = h := pushout.inr_desc g h hgh
  constructor
  · intro hbal A B f hinj hnsurj
    by_contra hall
    push Not at hall
    have heq : pushout.inl f f = pushout.inr f f := by
      ext b
      exact hall b
    have hmono : Mono f := (hmono_iff f).mpr hinj
    have hepi : Epi f := (hepi_iff f).mpr heq
    have hiso : IsIso f := isIso_of_mono_of_epi f
    exact hnsurj ((hiso_iff f).mp hiso).2
  · intro htest
    refine ⟨fun {A B} f hmono hepi => ?_⟩
    have hinj : Function.Injective f.f := (hmono_iff f).mp hmono
    have heq : pushout.inl f f = pushout.inr f f := (hepi_iff f).mp hepi
    have hsurj : Function.Surjective f.f := by
      by_contra hnsurj
      obtain ⟨b, hb⟩ := htest f hinj hnsurj
      exact hb (congrArg (fun g : B ⟶ pushout f f => g.f b) heq)
    exact (hiso_iff f).mpr ⟨hinj, hsurj⟩

end OMA.P_mo_486023

theorem OMA.solution : type_of% @OMA.S_mo_486023.main := OMA.P_mo_486023.solution
