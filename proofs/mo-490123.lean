import OMAStatements.S_mo_490123

open OMA.S_mo_490123 CategoryTheory Limits Opposite

namespace OMA.P_mo_490123

universe v u

noncomputable def yonedaIsoPresheafToSheaf
    {C : Type u} [Category.{max u v} C] (J : GrothendieckTopology C) [J.Subcanonical] :
    J.yoneda ≅ CategoryTheory.yoneda ⋙ presheafToSheaf J (Type (max u v)) :=
  J.yoneda.rightUnitor.symm.trans
    ((Functor.isoWhiskerLeft J.yoneda (sheafificationNatIso J (Type (max u v)))).trans
      ((Functor.associator _ _ _).symm.trans
        (Functor.isoWhiskerRight J.yonedaCompSheafToPresheaf
          (presheafToSheaf J (Type (max u v))))))

lemma sieve_ofTwoArrows_mem_of_isPushout
    {C : Type u} [Category.{max u v} C] (J : GrothendieckTopology C) [J.Subcanonical]
    (s : Square C) (hs : (s.map J.yoneda).IsPushout) :
    Sieve.ofTwoArrows s.f₂₄ s.f₃₄ ∈ J s.X₄ := by
  let S : Sieve s.X₄ := Sieve.ofTwoArrows s.f₂₄ s.f₃₄
  let h₂ : S s.f₂₄ := Sieve.ofArrows_mk _ _ WalkingPair.left
  let h₃ : S s.f₃₄ := Sieve.ofArrows_mk _ _ WalkingPair.right
  let u₂ : CategoryTheory.yoneda.obj s.X₂ ⟶ S.functor := S.toFunctor s.f₂₄ h₂
  let u₃ : CategoryTheory.yoneda.obj s.X₃ ⟶ S.functor := S.toFunctor s.f₃₄ h₃
  have hu₂ : u₂ ≫ S.functorInclusion = CategoryTheory.yoneda.map s.f₂₄ := rfl
  have hu₃ : u₃ ≫ S.functorInclusion = CategoryTheory.yoneda.map s.f₃₄ := rfl
  have hu : CategoryTheory.yoneda.map s.f₁₂ ≫ u₂ = CategoryTheory.yoneda.map s.f₁₃ ≫ u₃ := by
    rw [← cancel_mono S.functorInclusion, Category.assoc, Category.assoc, hu₂, hu₃,
      ← Functor.map_comp, ← Functor.map_comp, s.fac]
  let φ : (presheafToSheaf J (Type (max u v))).obj S.functor ⟶ J.yoneda.obj s.X₄ :=
    ((sheafificationAdjunction J (Type (max u v))).homEquiv S.functor (J.yoneda.obj s.X₄)).symm
      S.functorInclusion
  have hφ : toSheafify J S.functor ≫ φ.hom = S.functorInclusion :=
    ((sheafificationAdjunction J (Type (max u v))).homEquiv S.functor
      (J.yoneda.obj s.X₄)).apply_symm_apply S.functorInclusion
  let g₂ : J.yoneda.obj s.X₂ ⟶ (presheafToSheaf J (Type (max u v))).obj S.functor :=
    ⟨u₂ ≫ toSheafify J S.functor⟩
  let g₃ : J.yoneda.obj s.X₃ ⟶ (presheafToSheaf J (Type (max u v))).obj S.functor :=
    ⟨u₃ ≫ toSheafify J S.functor⟩
  have hg : J.yoneda.map s.f₁₂ ≫ g₂ = J.yoneda.map s.f₁₃ ≫ g₃ := by
    ext : 1
    dsimp [g₂, g₃]
    rw [← Category.assoc, ← Category.assoc, hu]
  let r : J.yoneda.obj s.X₄ ⟶ (presheafToSheaf J (Type (max u v))).obj S.functor :=
    hs.desc g₂ g₃ hg
  have hr₂ : J.yoneda.map s.f₂₄ ≫ r = g₂ := hs.inl_desc g₂ g₃ hg
  have hr₃ : J.yoneda.map s.f₃₄ ≫ r = g₃ := hs.inr_desc g₂ g₃ hg
  have hrφ : r ≫ φ = 𝟙 (J.yoneda.obj s.X₄) := by
    apply hs.hom_ext
    · change J.yoneda.map s.f₂₄ ≫ r ≫ φ = J.yoneda.map s.f₂₄ ≫ 𝟙 _
      rw [Category.comp_id, ← Category.assoc, hr₂]
      ext : 1
      change u₂ ≫ toSheafify J S.functor ≫ φ.hom = CategoryTheory.yoneda.map s.f₂₄
      rw [hφ, hu₂]
    · change J.yoneda.map s.f₃₄ ≫ r ≫ φ = J.yoneda.map s.f₃₄ ≫ 𝟙 _
      rw [Category.comp_id, ← Category.assoc, hr₃]
      ext : 1
      change u₃ ≫ toSheafify J S.functor ≫ φ.hom = CategoryTheory.yoneda.map s.f₃₄
      rw [hφ, hu₃]
  have : Epi φ := epi_of_epi_fac hrφ
  have : Sheaf.IsLocallySurjective φ := (Sheaf.isLocallySurjective_iff_epi φ).2 inferInstance
  have : Presheaf.IsLocallySurjective J φ.hom := this
  have : Presheaf.IsLocallySurjective J S.functorInclusion := by
    rw [← hφ]
    exact Presheaf.isLocallySurjective_comp J (toSheafify J S.functor) φ.hom
  have himg : Presheaf.imageSieve S.functorInclusion (𝟙 s.X₄) = S := by
    ext V i
    simp only [Presheaf.imageSieve_apply, Sieve.functor_obj, Sieve.functorInclusion_app,
      CategoryTheory.yoneda_obj_map, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk,
      Quiver.Hom.unop_op, Category.comp_id]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.2, fun hi ↦ ⟨⟨i, hi⟩, rfl⟩⟩
  change S ∈ J s.X₄
  rw [← himg]
  exact Presheaf.imageSieve_mem J S.functorInclusion (U := op s.X₄) (𝟙 s.X₄)

end OMA.P_mo_490123

theorem OMA.solution : type_of% @OMA.S_mo_490123.main := by
  intro C _ J _ s _ _
  constructor
  · intro hs
    have : Mono (s.map J.yoneda).f₁₂ := inferInstanceAs (Mono (J.yoneda.map s.f₁₂))
    have : Mono (s.map J.yoneda).f₁₃ := inferInstanceAs (Mono (J.yoneda.map s.f₁₃))
    have h₂₄' : Mono (J.yoneda.map s.f₂₄) := Adhesive.mono_of_isPushout_of_mono_right hs
    have h₃₄' : Mono (J.yoneda.map s.f₃₄) := Adhesive.mono_of_isPushout_of_mono_left hs
    have hpb' : (s.map J.yoneda).IsPullback := Adhesive.isPullback_of_isPushout_of_mono_left hs
    have : J.yoneda.Full := J.yonedaFullyFaithful.full
    have : J.yoneda.Faithful := J.yonedaFullyFaithful.faithful
    refine ⟨J.yoneda.mono_of_mono_map h₂₄', J.yoneda.mono_of_mono_map h₃₄', ?_,
      OMA.P_mo_490123.sieve_ofTwoArrows_mem_of_isPushout J s hs⟩
    exact Square.IsPullback.of_map J.yoneda hpb'
  · rintro ⟨h₂₄, h₃₄, hpb, hcov⟩
    let mv := GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback s hpb hcov
    exact mv.isPushout.of_iso
      (((Square.mapFunctor.mapIso (OMA.P_mo_490123.yonedaIsoPresheafToSheaf J)).app s).symm)
