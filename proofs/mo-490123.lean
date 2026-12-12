import OMAStatements.S_mo_490123

open CategoryTheory Limits Opposite

universe v u

namespace OMA.S_mo_490123

variable {C : Type u} [Category.{max u v} C] (J : GrothendieckTopology C)
  [J.Subcanonical]

private noncomputable def comparison :
    yoneda ⋙ presheafToSheaf J (Type (max u v)) ≅ J.yoneda :=
  Functor.isoWhiskerRight J.yonedaCompSheafToPresheaf.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft J.yoneda (asIso (sheafificationAdjunction J (Type (max u v))).counit) ≪≫
    Functor.rightUnitor _

omit [J.Subcanonical] in
/-- Joint epimorphy after sheafification forces the generated sieve to cover. -/
private lemma covers (s : Square C)
    (h : (s.map (yoneda ⋙ presheafToSheaf J (Type (max u v)))).IsPushout) :
    Sieve.ofTwoArrows s.f₂₄ s.f₃₄ ∈ J s.X₄ := by
  let S := Sieve.ofTwoArrows s.f₂₄ s.f₃₄
  let L := presheafToSheaf J (Type (max u v))
  have hl : S s.f₂₄ := Sieve.ofArrows_mk (pairFunction s.X₂ s.X₃)
    (fun k => WalkingPair.casesOn k s.f₂₄ s.f₃₄) WalkingPair.left
  have hr : S s.f₃₄ := Sieve.ofArrows_mk (pairFunction s.X₂ s.X₃)
    (fun k => WalkingPair.casesOn k s.f₂₄ s.f₃₄) WalkingPair.right
  have fac {T : C} (f : T ⟶ s.X₄) (hf : S f) :
      L.map (yoneda.map f) = L.map (S.toFunctor f hf) ≫ L.map S.functorInclusion := by
    rw [← L.map_comp]
    rfl
  have he : Epi (L.map S.functorInclusion) := by
    constructor
    intro W a b hab
    apply IsPushout.hom_ext h
    · change L.map (yoneda.map s.f₂₄) ≫ a = L.map (yoneda.map s.f₂₄) ≫ b
      rw [fac _ hl, Category.assoc, hab, Category.assoc]
    · change L.map (yoneda.map s.f₃₄) ≫ a = L.map (yoneda.map s.f₃₄) ≫ b
      rw [fac _ hr, Category.assoc, hab, Category.assoc]
  have : Presheaf.IsLocallySurjective J S.functorInclusion :=
    (Presheaf.isLocallySurjective_presheafToSheaf_map_iff J _).mp
      ((Sheaf.isLocallySurjective_iff_epi _).mpr he)
  apply J.superset_covering _ (Presheaf.imageSieve_mem J S.functorInclusion
    (U := op s.X₄) (𝟙 s.X₄))
  intro T f hf
  obtain ⟨t, ht⟩ := hf
  change t.val = f ≫ 𝟙 s.X₄ at ht
  rw [Category.comp_id] at ht
  exact ht ▸ t.property

end OMA.S_mo_490123

open OMA.S_mo_490123

theorem OMA.solution : type_of% @OMA.S_mo_490123.main := by
  intro C inst J sub s m n
  let e : s.map (yoneda ⋙ presheafToSheaf J _) ≅ s.map J.yoneda :=
    (Square.mapFunctor.mapIso (comparison J)).app s
  constructor
  · intro h
    have hl := J.yoneda.map_mono s.f₁₂
    have hr := J.yoneda.map_mono s.f₁₃
    have hc := covers J s (h.of_iso e.symm)
    change IsPushout (J.yoneda.map s.f₁₂) (J.yoneda.map s.f₁₃)
      (J.yoneda.map s.f₂₄) (J.yoneda.map s.f₃₄) at h
    have hp := Adhesive.isPullback_of_isPushout_of_mono_left h
    exact ⟨J.yoneda.mono_of_mono_map (Adhesive.mono_of_isPushout_of_mono_right h),
      J.yoneda.mono_of_mono_map (Adhesive.mono_of_isPushout_of_mono_left h),
      Square.IsPullback.of_map J.yoneda hp, hc⟩
  · rintro ⟨hl, hr, hp, hc⟩
    exact Square.IsPushout.of_iso
      (GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback s hp hc).isPushout e
