import OMAStatements.S_mo_486023

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_486023.main := by
  intro T _
  constructor
  · intro h A B f hi hns
    by_contra! hall
    have heq : pushout.inl f f = pushout.inr f f := by
      apply T.forget.map_injective
      ext b
      exact hall b
    have : Epi f := by
      constructor
      intro D g h hcomp
      calc
        g = pushout.inl f f ≫ pushout.desc g h hcomp := (pushout.inl_desc _ _ _).symm
        _ = pushout.inr f f ≫ pushout.desc g h hcomp := by rw [heq]
        _ = h := pushout.inr_desc _ _ _
    have : Mono f.f := (mono_iff_injective _).mpr hi
    have : Mono f := CategoryTheory.Monad.algebra_mono_of_mono T f
    have : IsIso f := isIso_of_mono_of_epi f
    have hb := (isIso_iff_bijective (T.forget.map f)).mp inferInstance
    exact hns hb.2
  · intro h
    constructor
    intro A B f hm he
    have hi : Function.Injective f.f := (mono_iff_injective (T.forget.map f)).mp inferInstance
    have hs : Function.Surjective f.f := by
      by_contra hns
      obtain ⟨b, hb⟩ := h f hi hns
      exact hb (congrArg (fun g : B ⟶ pushout f f => g.f b)
        (inl_eq_inr_of_epi_eq f))
    have : IsIso f.f := (isIso_iff_bijective _).mpr ⟨hi, hs⟩
    exact CategoryTheory.Monad.algebra_iso_of_iso T f
