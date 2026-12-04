import OMAStatements.S_mo_486023

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_486023.main := by
  classical
  intro T _
  have hm {A B : T.Algebra} (f : A ⟶ B) : Mono f ↔ Function.Injective f.f := by
    constructor
    · intro h
      exact (mono_iff_injective (T.forget.map f)).mp inferInstance
    · intro h
      letI : Mono (T.forget.map f) := (mono_iff_injective _).mpr h
      exact Functor.mono_of_mono_map T.forget inferInstance
  have hsur {A B : T.Algebra} (f : A ⟶ B) (h : IsIso f) : Function.Surjective f.f :=
    ((isIso_iff_bijective _).mp (inferInstance : IsIso (T.forget.map f))).2
  constructor
  · intro h A B f hi hn
    letI : Mono f := (hm f).mpr hi
    by_contra! he
    have hEq : pushout.inl f f = pushout.inr f f := by
      ext b
      exact he b
    haveI : Epi f := ⟨fun g h hgh => by
      let d := pushout.desc g h hgh
      calc
        g = pushout.inl f f ≫ d := (pushout.inl_desc g h hgh).symm
        _ = pushout.inr f f ≫ d := congrArg (· ≫ d) hEq
        _ = h := pushout.inr_desc g h hgh⟩
    exact hn (hsur f (Balanced.isIso_of_mono_of_epi f))
  · intro h
    constructor
    intro A B f hmono hepi
    have hi := (hm f).mp hmono
    have hs : Function.Surjective f.f := by
      by_contra hn
      obtain ⟨b,hb⟩ := h f hi hn
      exact hb (congrArg (fun k : B ⟶ pushout f f => k.f b) (inl_eq_inr_of_epi_eq f))
    letI : IsIso (T.forget.map f) := (isIso_iff_bijective _).mpr ⟨hi,hs⟩
    exact isIso_of_reflects_iso f T.forget
