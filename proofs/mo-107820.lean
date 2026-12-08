import OMAStatements.S_mo_107820

open CategoryTheory CategoryTheory.Limits OMA.S_mo_107820
open ZeroObject HomologicalComplex

namespace PullbackTest

open CochainComplex.mappingCocone in
lemma overZero {A B C : IntCochain} (f : A ⟶ C) (g : B ⟶ C) (hC : IsZero C) :
    Nonempty (homotopyPullback f g ≅ A ⊞ B) := by
  let φ := biprod.desc f (-g)
  have hc (p : ℤ) : IsIso ((fst φ).f p) := by
    refine ⟨⟨(inl φ).v p p (add_zero p), ?_, inl_v_fst_f φ p⟩⟩
    have hz : IsZero (C.X (p + -1)) := (HomologicalComplex.eval _ _ (p + -1)).map_isZero hC
    have he := id_X φ p (p + -1) rfl
    rw [hz.eq_of_tgt ((snd φ).v p (p + -1) rfl) 0, zero_comp, add_zero] at he
    exact he
  have hφ : IsIso (fst φ) := HomologicalComplex.Hom.isIso_of_components _
  exact ⟨@asIso _ _ _ _ (fst φ) hφ⟩

lemma tensorZero (K : IntCochain) : IsZero (tensorObj K (0 : IntCochain)) := by
  rw [IsZero.iff_id_eq_zero]
  ext j : 1
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := (0 : IntCochain)) (F := MonoidalCategory.curriedTensor (ModuleCat ℤ))
  intro i k h
  exact (((MonoidalCategory.curriedTensor (ModuleCat ℤ)).obj (K.X i)).map_isZero ((HomologicalComplex.eval _ _ k).map_isZero (isZero_zero IntCochain))).eq_of_src _ _

lemma unitNonzero : ¬ IsZero ((tensorUnit (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).homology 0) := by
  intro h
  have hz : IsZero (ModuleCat.of ℤ ℤ) := h.of_iso (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm
  have he := hz.eq_of_src (𝟙 (ModuleCat.of ℤ ℤ)) 0
  have h10 : (1 : ℤ) = 0 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1) he
  exact one_ne_zero h10

lemma classEq {K L : IntCochain} (e : K ≅ L) :
    Quot.mk sameQuasiIsoType K = Quot.mk sameQuasiIsoType L := by
  apply Quot.sound
  letI := HasDerivedCategory.standard (ModuleCat.{0} ℤ)
  exact ⟨DerivedCategory.Q.mapIso e⟩

end PullbackTest

open PullbackTest

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_107820.main := by
  rintro ⟨F, hF⟩
  let U : IntCochain := tensorUnit (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
  let Z : IntCochain := 0
  let a : U ⟶ Z := 0
  let b : Z ⟶ Z := 0
  have hz : IsZero Z := isZero_zero _
  obtain ⟨el⟩ := overZero a b hz
  obtain ⟨er⟩ := overZero b a hz
  have eqc := classEq (el ≪≫ (isoBiprodZero hz).symm ≪≫ isoZeroBiprod hz ≪≫ er.symm)
  obtain ⟨e₁⟩ := hF U Z Z U Z Z a b a b 0
  obtain ⟨e₂⟩ := hF U Z Z Z U Z a b b a 0
  rw [← eqc] at e₂
  have htt : IsZero (tensorObj Z Z) := tensorZero Z
  obtain ⟨p⟩ := overZero (tensorHom a a) (tensorHom b b) htt
  obtain ⟨q⟩ := overZero (tensorHom a b) (tensorHom b a) htt
  let H := homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) (0 : ℤ)
  have hp : homotopyPullback (tensorHom a a) (tensorHom b b) ≅ U :=
    p ≪≫ (isoBiprodZero htt).symm ≪≫ HomologicalComplex.leftUnitor U
  have hq : IsZero (homotopyPullback (tensorHom a b) (tensorHom b a)) :=
    ((biprod_isZero_iff _ _).mpr ⟨tensorZero U, hz.of_iso (HomologicalComplex.rightUnitor Z)⟩).of_iso q
  exact unitNonzero ((H.map_isZero hq).of_iso ((H.mapIso hp).symm ≪≫ e₁.symm ≪≫ e₂))