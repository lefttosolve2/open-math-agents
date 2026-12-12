import OMAStatements.S_mo_270348

namespace OMA_mo_270348_Proof

open OMA.S_mo_270348 CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

noncomputable section

local instance instPerfRetract (R : Type) [CommRing R] :
    (perfProp R).IsStableUnderRetracts := by
  dsimp only [perfProp]
  infer_instance

lemma eq_zero_of_pow_zero {M : Type*} [MonoidWithZero M] [NoZeroDivisors M] [Nontrivial M]
    {a : M} {n : ℕ} (h : a ^ n = 0) : a = 0 := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [pow_succ] at h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact ih h1
    · exact h2

/-! Part 1: Triangulated equivalence of `Perf` preserves non-nilpotent zero divisors -/

def single0 (R : Type) [CommRing R] : Perf R :=
  ⟨(HomotopyCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R),
    ObjectProperty.le_triangEnvelope _ _ ((ObjectProperty.singleton_iff _ _).mpr rfl)⟩

lemma homotopy_single_eq {R : Type} [CommRing R]
    {φ ψ : (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R) ⟶
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)}
    (h : Homotopy φ ψ) : φ = ψ := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst hi
    have h0 := h.comm 0
    rw [_root_.dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by show (0 : ℤ) + 1 = 1; rfl),
      _root_.prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by show (-1 : ℤ) + 1 = 0; omega),
      CochainComplex.singleFunctor_obj_d, CochainComplex.singleFunctor_obj_d,
      zero_comp, comp_zero, zero_add, zero_add] at h0
    exact h0
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _

private lemma singleFunctor_quot_eq_iff {R : Type} [CommRing R]
    {φ ψ : (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R) ⟶
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)}
    (h : (HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)).map φ =
      (HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)).map ψ) : φ = ψ :=
  homotopy_single_eq (HomotopyCategory.homotopyOfEq _ _ h)

private noncomputable def quotRep {R : Type} [CommRing R]
    (f : (single0 R).obj ⟶ (single0 R).obj) :=
  ((HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)).map_surjective f).choose

private lemma quotRep_spec {R : Type} [CommRing R]
    (f : (single0 R).obj ⟶ (single0 R).obj) :
    (HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)).map (quotRep f) = f :=
  ((HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)).map_surjective f).choose_spec

private lemma quot_single_map_preimage {R : Type} [CommRing R]
    (f : (single0 R).obj ⟶ (single0 R).obj) :
    (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
      ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage (quotRep f)) = quotRep f :=
  (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_preimage (quotRep f)

noncomputable def evalHom0 (R : Type) [CommRing R] :
    ((single0 R).obj ⟶ (single0 R).obj) →+ R where
  toFun f := ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage (quotRep f)).hom (1 : R)
  map_zero' := by
    have hz : (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage
        (quotRep (0 : (single0 R).obj ⟶ (single0 R).obj)) = 0 := by
      apply (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_injective
      apply singleFunctor_quot_eq_iff
      rw [quot_single_map_preimage, quotRep_spec, Functor.map_zero, Functor.map_zero]
      rfl
    rw [hz, ModuleCat.hom_zero, LinearMap.zero_apply]
  map_add' f g := by
    have hadd : (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage (quotRep (f + g)) =
        (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage (quotRep f) +
        (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage (quotRep g) := by
      apply (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_injective
      apply singleFunctor_quot_eq_iff
      rw [Functor.map_add, quot_single_map_preimage, quotRep_spec,
        (HomotopyCategory.quotient _ _).map_add,
        quot_single_map_preimage, quot_single_map_preimage,
        quotRep_spec, quotRep_spec]
      rfl
    rw [hadd, ModuleCat.hom_add, LinearMap.add_apply]

lemma evalHom0_smul_id (R : Type) [CommRing R] (r : R) :
    evalHom0 R (r • 𝟙 (single0 R).obj) = r := by
  have hs : (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage
      (quotRep (r • 𝟙 (single0 R).obj)) = r • 𝟙 (ModuleCat.of R R) := by
    apply (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_injective
    apply singleFunctor_quot_eq_iff
    rw [quot_single_map_preimage, quotRep_spec,
      Functor.map_smul, (HomotopyCategory.quotient _ _).map_smul,
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_id,
      (HomotopyCategory.quotient _ _).map_id]
    rfl
  rw [evalHom0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hs, ModuleCat.hom_smul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]

lemma evalHom0_comp (R : Type) [CommRing R] (f g : (single0 R).obj ⟶ (single0 R).obj) :
    evalHom0 R (f ≫ g) = evalHom0 R f * evalHom0 R g := by
  have hc : (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage (quotRep (f ≫ g)) =
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage (quotRep f) ≫
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage (quotRep g) := by
    apply (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_injective
    apply singleFunctor_quot_eq_iff
    rw [Functor.map_comp, quot_single_map_preimage, quotRep_spec,
      (HomotopyCategory.quotient _ _).map_comp,
      quot_single_map_preimage, quot_single_map_preimage,
      quotRep_spec, quotRep_spec]
    rfl
  dsimp [evalHom0]
  rw [hc, ModuleCat.hom_comp, LinearMap.comp_apply]
  let f' := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage (quotRep f)
  let g' := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage (quotRep g)
  change g'.hom (f'.hom 1) = f'.hom 1 * g'.hom 1
  simpa [smul_eq_mul] using g'.hom.map_smul (f'.hom 1) (1 : R)

lemma evalHom0_eq_zero_iff (R : Type) [CommRing R] (f : (single0 R).obj ⟶ (single0 R).obj) :
    evalHom0 R f = 0 ↔ f = 0 := by
  constructor
  · intro hf
    have hp : (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage (quotRep f) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hx : x = x • (1 : R) := by simp
      rw [hx, LinearMap.map_smul]
      change x • evalHom0 R f = (0 : ModuleCat.of R R →ₗ[R] ModuleCat.of R R) (x • 1)
      rw [hf, smul_zero, LinearMap.zero_apply]
    have hq : (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).preimage (quotRep f)) = 0 := by
      rw [hp, Functor.map_zero]
    rw [quot_single_map_preimage] at hq
    rw [← quotRep_spec f, hq, (HomotopyCategory.quotient _ _).map_zero]
    rfl
  · intro hf
    rw [hf, map_zero]

lemma not_triangEquiv_of_nonNilpotent_zeroDiv {R₁ R₂ : Type} [CommRing R₁] [IsDomain R₁]
    [CommRing R₂]
    (e : Perf R₂ ≌ Perf R₁) [e.functor.CommShift ℤ] [e.inverse.CommShift ℤ] [e.CommShift ℤ]
    [e.IsTriangulated]
    (p q : R₂) (hpq : p ^ 3 * q = 0) (hp : ¬ IsNilpotent p) (hq : ¬ IsNilpotent q) : False := by
  let F := e.inverse
  have hF_tri : F.IsTriangulated := inferInstance
  let K₁ := HomotopyCategory (ModuleCat.{0} R₁) (ComplexShape.up ℤ)
  let K₂ := HomotopyCategory (ModuleCat.{0} R₂) (ComplexShape.up ℤ)
  let X₀ := F.obj (single0 R₁)
  let Φ_hom (r : R₂) : (single0 R₁).obj ⟶ (single0 R₁).obj :=
    (e.counitIso.inv.app (single0 R₁)).hom ≫
      (e.functor.map (ObjectProperty.homMk (r • 𝟙 X₀.obj))).hom ≫
      (e.counitIso.hom.app (single0 R₁)).hom
  have hcid : (e.counitIso.hom.app (single0 R₁)).hom ≫
      (e.counitIso.inv.app (single0 R₁)).hom = 𝟙 (e.functor.obj X₀).obj := by
    have hc := (perfProp R₁).ι.congr_map (e.counitIso.hom_inv_id_app (single0 R₁))
    simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.id_hom] at hc
    dsimp only [ObjectProperty.ι_obj, Functor.comp_obj, Functor.id_obj] at hc
    exact hc
  have hcid2 : (e.counitIso.inv.app (single0 R₁)).hom ≫
      (e.counitIso.hom.app (single0 R₁)).hom = 𝟙 (single0 R₁).obj := by
    have hc := (perfProp R₁).ι.congr_map (e.counitIso.inv_hom_id_app (single0 R₁))
    simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.id_hom] at hc
    dsimp only [ObjectProperty.ι_obj, Functor.comp_obj, Functor.id_obj] at hc
    exact hc
  have hcid_f : ∀ (g : (e.functor.obj X₀).obj ⟶ (e.functor.obj X₀).obj),
      (e.counitIso.hom.app (single0 R₁)).hom ≫
        (e.counitIso.inv.app (single0 R₁)).hom ≫ g = g := fun g => by
    rw [← Category.assoc, hcid]
    exact Category.id_comp g
  have hΦ_mul : ∀ r s : R₂, Φ_hom (r * s) = Φ_hom r ≫ Φ_hom s := by
    intro r s
    dsimp [Φ_hom]
    have hmul : (r * s) • 𝟙 X₀.obj = (r • 𝟙 X₀.obj) ≫ (s • 𝟙 X₀.obj) := by
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, mul_smul]
    have h1 : ObjectProperty.homMk ((r * s) • 𝟙 X₀.obj) =
        ObjectProperty.homMk (r • 𝟙 X₀.obj) ≫ ObjectProperty.homMk (s • 𝟙 X₀.obj) := by
      ext; exact hmul
    rw [h1, e.functor.map_comp]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    congr 2
    rw [← Category.assoc, hcid]
    exact (Category.id_comp _).symm
  let Φ (r : R₂) : R₁ := evalHom0 R₁ (Φ_hom r)
  have key_nilp : ∀ r : R₂, Φ r = 0 → IsNilpotent r := by
    intro r hr
    have hΦ0 : Φ_hom r = 0 := (evalHom0_eq_zero_iff R₁ (Φ_hom r)).mp hr
    have hmap0 : e.functor.map (ObjectProperty.homMk (r • 𝟙 X₀.obj)) = 0 := by
      ext
      have h1 : (e.counitIso.hom.app (single0 R₁)).hom ≫ Φ_hom r ≫
          (e.counitIso.inv.app (single0 R₁)).hom =
          (e.functor.map (ObjectProperty.homMk (r • 𝟙 X₀.obj))).hom := by
        dsimp [Φ_hom]
        simp only [Category.assoc, reassoc_of% hcid, hcid, Category.comp_id]
        erw [Category.id_comp]
      rw [← h1, hΦ0, zero_comp, comp_zero]
      rfl
    have hr0 : r • 𝟙 X₀.obj = 0 := by
      have h0 : ObjectProperty.homMk (r • 𝟙 X₀.obj) = (0 : X₀ ⟶ X₀) :=
        e.functor.map_injective (hmap0.trans (e.functor.map_zero (X := X₀) (Y := X₀)).symm)
      simpa using (perfProp R₂).ι.congr_map h0
    let Pr : ObjectProperty K₁ := fun X =>
      ∃ (hX : perfProp R₁ X) (m : ℕ), (r ^ m : R₂) • 𝟙 (F.obj ⟨X, hX⟩).obj = 0
    have hPr_ret : Pr.IsStableUnderRetracts := {
      of_retract := by
        intro X Y ret ⟨hY, m, hm⟩
        have hX : perfProp R₁ X := ObjectProperty.IsStableUnderRetracts.of_retract ret hY
        refine ⟨hX, m, ?_⟩
        let i1 : (⟨X, hX⟩ : Perf R₁) ⟶ ⟨Y, hY⟩ := ObjectProperty.homMk ret.i
        let r1 : (⟨Y, hY⟩ : Perf R₁) ⟶ ⟨X, hX⟩ := ObjectProperty.homMk ret.r
        have hir : (F.map i1).hom ≫ (F.map r1).hom = 𝟙 _ := by
          have : F.map i1 ≫ F.map r1 = 𝟙 _ := by
            rw [← F.map_comp, show i1 ≫ r1 = 𝟙 _ from by ext; exact ret.retract, F.map_id]
          simpa using (perfProp R₂).ι.congr_map this
        calc (r ^ m : R₂) • 𝟙 (F.obj ⟨X, hX⟩).obj
            = (r ^ m : R₂) • ((F.map i1).hom ≫ (F.map r1).hom) := by rw [hir]
          _ = (F.map i1).hom ≫ ((r ^ m : R₂) • 𝟙 (F.obj ⟨Y, hY⟩).obj) ≫ (F.map r1).hom := by
              simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp]
          _ = 0 := by rw [hm, zero_comp, comp_zero] }
    have hPr_zero : Pr.ContainsZero := ⟨⟨(0 : Perf R₁).obj,
      (perfProp R₁).ι.map_isZero (isZero_zero _),
      ⟨(0 : Perf R₁).2, 0, by
        have hfp : F.obj ⟨(0 : Perf R₁).obj, (0 : Perf R₁).2⟩ = F.obj 0 := rfl
        have hz : IsZero (F.obj ⟨(0 : Perf R₁).obj, (0 : Perf R₁).2⟩).obj := by
          rw [hfp]
          exact (perfProp R₂).ι.map_isZero (F.map_isZero (isZero_zero _))
        exact hz.eq_of_src _ _⟩⟩⟩
    have hPr_shift : Pr.IsStableUnderShift ℤ := {
      isStableUnderShiftBy := fun n => {
        le_shift := by
          intro X ⟨hX, m, hm⟩
          have hXn : perfProp R₁ (X⟦n⟧) := (perfProp R₁).le_shift n X hX
          refine ⟨hXn, m, ?_⟩
          let eObj : (⟨X, hX⟩ : Perf R₁)⟦n⟧ ≅ ⟨X⟦n⟧, hXn⟩ :=
            (perfProp R₁).fullyFaithfulι.preimageIso
              (((perfProp R₁).ι.commShiftIso n).app ⟨X, hX⟩)
          let shIso := (F.mapIso eObj.symm).trans ((F.commShiftIso n).app ⟨X, hX⟩)
          let eS : (F.obj ⟨X⟦n⟧, hXn⟩).obj ≅ (F.obj ⟨X, hX⟩).obj⟦n⟧ :=
            (perfProp R₂).ι.mapIso shIso ≪≫ (((perfProp R₂).ι.commShiftIso n).app _)
          have hsm : (r ^ m : R₂) • 𝟙 ((F.obj ⟨X, hX⟩).obj⟦n⟧) = 0 := by
            rw [← (shiftFunctor K₂ n).map_id, ← (shiftFunctor K₂ n).map_smul, hm,
              (shiftFunctor K₂ n).map_zero]
          calc (r ^ m : R₂) • 𝟙 (F.obj ⟨X⟦n⟧, hXn⟩).obj
              = (r ^ m : R₂) • (eS.hom ≫ eS.inv) := by rw [eS.hom_inv_id]
            _ = eS.hom ≫ ((r ^ m : R₂) • 𝟙 _) ≫ eS.inv := by
                simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp]
            _ = 0 := by rw [hsm, zero_comp, comp_zero] } }
    have hPr_tri2 : Pr.IsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' (by
      intro T hT ⟨h₁, a, ha⟩ ⟨h₃, b, hb⟩
      have h₂ : perfProp R₁ T.obj₂ := (perfProp R₁).ext_of_isTriangulatedClosed₂ T hT h₁ h₃
      refine ⟨h₂, b + a, ?_⟩
      let m3' : (⟨T.obj₃, h₃⟩ : Perf R₁) ⟶ (⟨T.obj₁, h₁⟩ : Perf R₁)⟦(1 : ℤ)⟧ :=
        (perfProp R₁).fullyFaithfulι.preimage
          (T.mor₃ ≫ (((perfProp R₁).ι.commShiftIso (1 : ℤ)).inv.app ⟨T.obj₁, h₁⟩))
      let T' : Triangle (Perf R₁) :=
        Triangle.mk (ObjectProperty.homMk T.mor₁ : (⟨T.obj₁, h₁⟩ : Perf R₁) ⟶ ⟨T.obj₂, h₂⟩)
          (ObjectProperty.homMk T.mor₂ : (⟨T.obj₂, h₂⟩ : Perf R₁) ⟶ ⟨T.obj₃, h₃⟩) m3'
      have hm3 : (perfProp R₁).ι.map m3' ≫
          ((perfProp R₁).ι.commShiftIso (1 : ℤ)).hom.app ⟨T.obj₁, h₁⟩ = T.mor₃ := by
        rw [(perfProp R₁).fullyFaithfulι.map_preimage]
        simp only [Category.assoc, Iso.inv_hom_id_app]
        exact Category.comp_id _
      have hT_eq : (perfProp R₁).ι.mapTriangle.obj T' = T :=
        congrArg (Triangle.mk' T.obj₁ T.obj₂ T.obj₃ T.mor₁ T.mor₂) hm3
      have hT' : T' ∈ distTriang (Perf R₁) :=
        show (perfProp R₁).ι.mapTriangle.obj T' ∈ distTriang K₁ from hT_eq.symm ▸ hT
      let T₂ : Triangle K₂ := (perfProp R₂).ι.mapTriangle.obj (F.mapTriangle.obj T')
      have hT₂ : T₂ ∈ distTriang K₂ :=
        (perfProp R₂).ι.map_distinguished _ (F.map_distinguished _ hT')
      have ha' : (r ^ a : R₂) • 𝟙 T₂.obj₁ = 0 := ha
      have hb' : (r ^ b : R₂) • 𝟙 T₂.obj₃ = 0 := hb
      have hmor2 : ((r ^ b : R₂) • 𝟙 T₂.obj₂) ≫ T₂.mor₂ = 0 := by
        calc ((r ^ b : R₂) • 𝟙 T₂.obj₂) ≫ T₂.mor₂
            = T₂.mor₂ ≫ ((r ^ b : R₂) • 𝟙 T₂.obj₃) := by
              simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
          _ = 0 := by rw [hb', comp_zero]
      obtain ⟨s, hs⟩ := T₂.coyoneda_exact₂ hT₂ ((r ^ b : R₂) • 𝟙 T₂.obj₂) hmor2
      have hfin2 : (r ^ (b + a) : R₂) • 𝟙 T₂.obj₂ = 0 := by
        calc (r ^ (b + a) : R₂) • 𝟙 T₂.obj₂
            = ((r ^ b : R₂) • 𝟙 T₂.obj₂) ≫ ((r ^ a : R₂) • 𝟙 T₂.obj₂) := by
              simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, pow_add,
                mul_comm]
          _ = (s ≫ T₂.mor₁) ≫ ((r ^ a : R₂) • 𝟙 T₂.obj₂) := by rw [← hs]
          _ = s ≫ ((r ^ a : R₂) • 𝟙 T₂.obj₁) ≫ T₂.mor₁ := by
              simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
          _ = 0 := by rw [ha', zero_comp, comp_zero]
      exact hfin2)
    have hPr_tri : Pr.IsTriangulated := {}
    have hle : perfProp R₁ ≤ Pr :=
      (ObjectProperty.triangEnvelope_le_iff (P := ObjectProperty.singleton (single0 R₁).obj)
        (Q := Pr)).mpr (by
          rw [ObjectProperty.singleton_le_iff]
          exact ⟨(single0 R₁).2, 1, by simpa using hr0⟩)
    obtain ⟨hY, m, hm⟩ := hle _ (e.functor.obj (single0 R₂)).2
    have hobjEq : e.functor.obj (single0 R₂) = ⟨(e.functor.obj (single0 R₂)).obj, hY⟩ := rfl
    let uIso : (single0 R₂).obj ≅ (F.obj ⟨(e.functor.obj (single0 R₂)).obj, hY⟩).obj :=
      (perfProp R₂).ι.mapIso ((e.unitIso.app (single0 R₂)).trans (eqToIso (congrArg F.obj hobjEq)))
    have hsm : (r ^ m : R₂) • 𝟙 (single0 R₂).obj = 0 := by
      calc (r ^ m : R₂) • 𝟙 (single0 R₂).obj
          = (r ^ m : R₂) • (uIso.hom ≫ uIso.inv) := by rw [uIso.hom_inv_id]
        _ = uIso.hom ≫ ((r ^ m : R₂) • 𝟙 _) ≫ uIso.inv := by
            simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp]
        _ = 0 := by rw [hm, zero_comp, comp_zero]
    have heval := congrArg (evalHom0 R₂) hsm
    rw [evalHom0_smul_id, map_zero] at heval
    exact ⟨m, heval⟩
  have hprod : Φ p ^ 3 * Φ q = 0 := by
    have h0 : Φ (p ^ 3 * q) = 0 := by
      rw [hpq]
      dsimp [Φ, Φ_hom]
      have hz : ObjectProperty.homMk ((0 : R₂) • 𝟙 X₀.obj) = (0 : X₀ ⟶ X₀) := by
        ext; exact zero_smul R₂ _
      rw [hz, e.functor.map_zero]
      simp [map_zero]
    have hmul : ∀ a b : R₂, Φ (a * b) = Φ a * Φ b := fun a b => by
      dsimp [Φ]; rw [hΦ_mul, evalHom0_comp]
    rw [pow_succ, pow_succ, pow_one, hmul, hmul, hmul] at h0
    ring_nf at h0 ⊢
    exact h0
  rcases mul_eq_zero.mp hprod with hp3 | hq0
  · exact hp (key_nilp p (eq_zero_of_pow_zero hp3))
  · exact hq (key_nilp q hq0)

/-! Part 2: The cuspidal cubic `CuspRing ⊂ ℂ[X]` -/

lemma poly_coeff1_mul_zero {f g : Polynomial ℂ} (hf : f.coeff 1 = 0) (hg : g.coeff 1 = 0) :
    (f * g).coeff 1 = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j)]
  simp [Finset.sum_range_succ, hf, hg]

def CuspRing : Subalgebra ℂ (Polynomial ℂ) where
  carrier := {f : Polynomial ℂ | f.coeff 1 = 0}
  mul_mem' {f g} hf hg := poly_coeff1_mul_zero hf hg
  one_mem' := by simp [Polynomial.coeff_one]
  add_mem' {f g} hf hg := by
    have hf' : f.coeff 1 = 0 := hf
    have hg' : g.coeff 1 = 0 := hg
    change (f + g).coeff 1 = 0
    simp [Polynomial.coeff_add, hf', hg']
  zero_mem' := by simp
  algebraMap_mem' c := by simp

def xCusp : CuspRing := ⟨Polynomial.X ^ 2, by change (Polynomial.X ^ 2).coeff 1 = 0; simp [Polynomial.coeff_X_pow]⟩
def yCusp : CuspRing := ⟨Polynomial.X ^ 3, by change (Polynomial.X ^ 3).coeff 1 = 0; simp [Polynomial.coeff_X_pow]⟩

lemma cusp_rel : yCusp ^ 2 = xCusp ^ 3 := by
  apply Subtype.ext
  change (Polynomial.X ^ 3) ^ 2 = (Polynomial.X ^ 2) ^ 3
  ring

lemma mon_mem_adjoin_cusp (n : ℕ) (hn : n ≠ 1) :
    (⟨Polynomial.X ^ n, by
      change (Polynomial.X ^ n).coeff 1 = 0
      rw [Polynomial.coeff_X_pow, if_neg (fun h => hn h.symm)]⟩ : CuspRing) ∈
      Algebra.adjoin ℂ ({xCusp, yCusp} : Set CuspRing) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact (show (⟨Polynomial.X ^ 0, by simp⟩ : CuspRing) = 1 from Subtype.ext (by simp)) ▸
        (Algebra.adjoin ℂ ({xCusp, yCusp} : Set CuspRing)).one_mem
    | 1 => exact absurd rfl hn
    | 2 => exact Algebra.subset_adjoin (Set.mem_insert xCusp _)
    | 3 => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton yCusp))
    | k + 4 =>
      have hk : k + 2 ≠ 1 := by omega
      have hprev := ih (k + 2) (by omega) hk
      have heq : (⟨Polynomial.X ^ (k + 4), by
          change (Polynomial.X ^ (k + 4)).coeff 1 = 0
          rw [Polynomial.coeff_X_pow]; simp⟩ : CuspRing) =
          xCusp * ⟨Polynomial.X ^ (k + 2), by
            change (Polynomial.X ^ (k + 2)).coeff 1 = 0
            rw [Polynomial.coeff_X_pow, if_neg (fun h => hk h.symm)]⟩ := by
        apply Subtype.ext
        change Polynomial.X ^ (k + 4) = Polynomial.X ^ 2 * Polynomial.X ^ (k + 2)
        ring
      rw [heq]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_insert xCusp _)) hprev

lemma cusp_finiteType : Algebra.FiniteType ℂ CuspRing := by
  refine ⟨⟨{xCusp, yCusp}, ?_⟩⟩
  rw [eq_top_iff]
  intro ⟨f, hf⟩ _
  change f.coeff 1 = 0 at hf
  have hS : (({xCusp, yCusp} : Finset CuspRing) : Set CuspRing) = {xCusp, yCusp} := by simp
  rw [hS]
  have hterm : ∀ i : ℕ, ((if hi : i = 1 then (0 : CuspRing) else
      (f.coeff i) • ⟨Polynomial.X ^ i, by
        change (Polynomial.X ^ i).coeff 1 = 0
        rw [Polynomial.coeff_X_pow, if_neg (fun h => hi h.symm)]⟩ : CuspRing) : Polynomial ℂ) =
      Polynomial.monomial i (f.coeff i) := by
    intro i
    by_cases hi : i = 1
    · rw [dif_pos hi]; subst hi; simp [hf]
    · rw [dif_neg hi]
      change f.coeff i • Polynomial.X ^ i = Polynomial.monomial i (f.coeff i)
      rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  have heq : (⟨f, hf⟩ : CuspRing) =
      ∑ i ∈ Finset.range (f.natDegree + 1), if hi : i = 1 then 0 else
        (f.coeff i) • ⟨Polynomial.X ^ i, by
          change (Polynomial.X ^ i).coeff 1 = 0
          rw [Polynomial.coeff_X_pow, if_neg (fun h => hi h.symm)]⟩ := by
    apply Subtype.ext
    dsimp only
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [Polynomial.as_sum_range' f (f.natDegree + 1) (Nat.lt_succ_self _)]
    exact Finset.sum_congr rfl fun i _ => (hterm i).symm
  rw [heq]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  by_cases hi : i = 1
  · rw [dif_pos hi]
    exact Subalgebra.zero_mem _
  · rw [dif_neg hi, Algebra.smul_def]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (f.coeff i))
      (mon_mem_adjoin_cusp i hi)

lemma cusp_integral_poly : Algebra.IsIntegral CuspRing (Polynomial ℂ) := by
  have hx : IsIntegral CuspRing (Polynomial.X : Polynomial ℂ) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C xCusp, Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [xCusp]
  have hgen : Algebra.adjoin CuspRing ({(Polynomial.X : Polynomial ℂ)} : Set (Polynomial ℂ)) = ⊤ := by
    rw [eq_top_iff]
    suffices ∀ f : Polynomial ℂ,
        f ∈ Algebra.adjoin CuspRing ({(Polynomial.X : Polynomial ℂ)} : Set (Polynomial ℂ)) from
      fun f _ => this f
    intro f
    induction f using Polynomial.induction_on with
    | C c =>
      have hc : (Polynomial.C c : Polynomial ℂ) =
          algebraMap CuspRing (Polynomial ℂ) (algebraMap ℂ CuspRing c) := rfl
      rw [hc]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => exact Subalgebra.add_mem _ hp hq
    | monomial n a ha =>
      have hterm : (Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℂ) =
          algebraMap CuspRing (Polynomial ℂ) (algebraMap ℂ CuspRing a) *
            (Polynomial.X : Polynomial ℂ) ^ (n + 1) := rfl
      rw [hterm]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  have hAdm : Algebra.IsIntegral CuspRing
      (Algebra.adjoin CuspRing ({(Polynomial.X : Polynomial ℂ)} : Set (Polynomial ℂ))) :=
    Algebra.IsIntegral.adjoin (by rintro _ rfl; exact hx)
  refine ⟨fun x => ?_⟩
  have hxmem : x ∈ Algebra.adjoin CuspRing ({(Polynomial.X : Polynomial ℂ)} : Set (Polynomial ℂ)) :=
    hgen ▸ Algebra.mem_top
  exact (hAdm.isIntegral ⟨x, hxmem⟩).map
    (Algebra.adjoin CuspRing ({(Polynomial.X : Polynomial ℂ)} : Set (Polynomial ℂ))).val

lemma cusp_krullDim : ringKrullDim CuspRing = 1 := by
  have : Algebra.IsIntegral CuspRing (Polynomial ℂ) := cusp_integral_poly
  have hle1 : Ring.KrullDimLE 1 CuspRing := by
    rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
    intro I hI0 hIp
    have hker : RingHom.ker (algebraMap CuspRing (Polynomial ℂ)) ≤ I := by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have : x = 0 := Subtype.ext hx
      rw [this]
      exact I.zero_mem
    obtain ⟨Q, hQp, hQI⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain I hker
    have hQ0 : Q ≠ ⊥ := by
      intro hQbot
      apply hI0
      rw [eq_bot_iff]
      intro x hx
      have hxQ : algebraMap CuspRing (Polynomial ℂ) x ∈ Q := by
        rw [← hQI] at hx
        exact hx
      rw [hQbot, Ideal.mem_bot] at hxQ
      exact Subtype.ext hxQ
    have hQm : Q.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot Q hQ0
    rw [← hQI]
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
  refine eq_of_le_of_not_lt (by rw [← Nat.cast_one, ← Ring.krullDimLE_iff]; exact hle1) ?_
  intro hlt
  have hle0 : ringKrullDim CuspRing ≤ 0 := Order.le_of_lt_succ hlt
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at hle0
  have hfield : IsField CuspRing := Ring.KrullDimLE.isField_of_isDomain
  have hx0 : xCusp ≠ 0 := by
    intro h
    have h1 := congrArg (fun z : CuspRing => (z : Polynomial ℂ).coeff 2) h
    simp [xCusp] at h1
  obtain ⟨inv, hinv⟩ := hfield.mul_inv_cancel hx0
  have h0 := congrArg (fun z : CuspRing => (z : Polynomial ℂ).coeff 0) hinv
  simp [xCusp, Polynomial.mul_coeff_zero] at h0

def eval0Cusp : CuspRing →ₐ[ℂ] ℂ where
  toFun f := (f : Polynomial ℂ).coeff 0
  map_one' := by simp
  map_mul' f g := by simp [Polynomial.mul_coeff_zero]
  map_zero' := by simp
  map_add' f g := by simp
  commutes' c := by simp

def pOrigin : PrimeSpectrum CuspRing where
  asIdeal := RingHom.ker eval0Cusp.toRingHom
  isPrime := RingHom.ker_isPrime _

lemma cusp_coeff0_C (c : ℂ) : ((algebraMap ℂ CuspRing c : CuspRing) : Polynomial ℂ).coeff 0 = c := by
  change (Polynomial.C c).coeff 0 = c
  simp

lemma poly_cusp_coeff3 (u v : CuspRing) :
    ((u : Polynomial ℂ) * (v : Polynomial ℂ)).coeff 3 =
      (u : Polynomial ℂ).coeff 0 * (v : Polynomial ℂ).coeff 3 +
      (u : Polynomial ℂ).coeff 3 * (v : Polynomial ℂ).coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (u : Polynomial ℂ).coeff i * (v : Polynomial ℂ).coeff j)]
  have hu1 : (u : Polynomial ℂ).coeff 1 = 0 := u.2
  have hv1 : (v : Polynomial ℂ).coeff 1 = 0 := v.2
  simp [Finset.sum_range_succ, hu1, hv1]

/-! Part 3: Abstract `Sym(Omega^1)` zero-divisor & non-nilpotency lemmas -/

lemma cusp_sym_rel_zero {R : Type} [CommRing R] [Algebra ℂ R] (x y : R) (hyx : y ^ 2 = x ^ 3) :
    let pB : SymmetricAlgebra R (KaehlerDifferential ℂ R) := algebraMap R _ x
    let qB : SymmetricAlgebra R (KaehlerDifferential ℂ R) :=
      4 * (SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℂ R y)) ^ 2 -
        9 * pB * (SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℂ R x)) ^ 2
    pB ^ 3 * qB = 0 := by
  intro pB qB
  have hd2 : KaehlerDifferential.D ℂ R (y ^ 2) = KaehlerDifferential.D ℂ R (x ^ 3) :=
    congrArg (KaehlerDifferential.D ℂ R) hyx
  have hL : KaehlerDifferential.D ℂ R (y ^ 2) =
      (2 * y) • KaehlerDifferential.D ℂ R y := by
    rw [sq, Derivation.leibniz, two_mul, add_smul]
  have hR : KaehlerDifferential.D ℂ R (x ^ 3) =
      (3 * x ^ 2) • KaehlerDifferential.D ℂ R x := by
    rw [show x ^ 3 = x * (x * x) by ring, Derivation.leibniz, Derivation.leibniz,
      smul_add, ← mul_smul]
    rw [show (3 : R) * x ^ 2 = x * x + (x * x + x * x) by ring, add_smul, add_smul]
    abel
  rw [hL, hR] at hd2
  have hι := congrArg (SymmetricAlgebra.ι R (KaehlerDifferential ℂ R)) hd2
  simp only [LinearMap.map_smul] at hι
  have hsq := congrArg (· ^ 2) hι
  have hpow2 : (algebraMap R (SymmetricAlgebra R (KaehlerDifferential ℂ R)) y) ^ 2 = pB ^ 3 := by
    rw [← map_pow, hyx, map_pow]
  have hcalc : 4 * pB ^ 3 * (SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℂ R y)) ^ 2 =
      9 * pB ^ 4 * (SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℂ R x)) ^ 2 := by
    calc 4 * pB ^ 3 * (SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℂ R y)) ^ 2
        = ((2 : SymmetricAlgebra R (KaehlerDifferential ℂ R)) *
            (algebraMap R _ y * SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℂ R y))) ^ 2 := by
            rw [mul_pow, mul_pow, hpow2]; ring
      _ = ((2 * y) • SymmetricAlgebra.ι R (KaehlerDifferential ℂ R) (KaehlerDifferential.D ℂ R y)) ^ 2 := by
            rw [Algebra.smul_def, map_mul, map_ofNat, mul_assoc]
      _ = ((3 * x ^ 2) • SymmetricAlgebra.ι R (KaehlerDifferential ℂ R) (KaehlerDifferential.D ℂ R x)) ^ 2 := hsq
      _ = ((3 : SymmetricAlgebra R (KaehlerDifferential ℂ R)) *
            (algebraMap R _ x ^ 2 * SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℂ R x))) ^ 2 := by
            rw [Algebra.smul_def, map_mul, map_ofNat, map_pow, mul_assoc]
      _ = 9 * pB ^ 4 * (SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℂ R x)) ^ 2 := by
            dsimp [pB]; ring
  dsimp [qB]
  linear_combination hcalc

lemma cusp_sym_not_nilp_p {R S : Type} [CommRing R] [Algebra ℂ R]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra ℂ S] [IsScalarTower ℂ R S]
    (x : R) (hx : algebraMap R S x ≠ 0) :
    ¬ IsNilpotent (algebraMap R (SymmetricAlgebra R (KaehlerDifferential ℂ R)) x) := by
  intro ⟨m, hm⟩
  let α₁ : SymmetricAlgebra R (KaehlerDifferential ℂ R) →ₐ[R] S :=
    SymmetricAlgebra.lift ((0 : Derivation ℂ R S).liftKaehlerDifferential)
  have h0 := congrArg α₁ hm
  rw [map_pow, map_zero, AlgHom.commutes] at h0
  exact hx (eq_zero_of_pow_zero h0)

lemma cusp_sym_not_nilp_q {R : Type} [CommRing R] [Algebra ℂ R]
    [Algebra R ℂ] [IsScalarTower ℂ R ℂ]
    (x y : R) (D : Derivation ℂ R ℂ) (hx : algebraMap R ℂ x = 0) (hDy : D y = 1) :
    ¬ IsNilpotent (4 * (SymmetricAlgebra.ι R (KaehlerDifferential ℂ R) (KaehlerDifferential.D ℂ R y)) ^ 2 -
      9 * algebraMap R (SymmetricAlgebra R (KaehlerDifferential ℂ R)) x *
        (SymmetricAlgebra.ι R (KaehlerDifferential ℂ R) (KaehlerDifferential.D ℂ R x)) ^ 2) := by
  intro ⟨m, hm⟩
  let α₂ : SymmetricAlgebra R (KaehlerDifferential ℂ R) →ₐ[R] ℂ :=
    SymmetricAlgebra.lift D.liftKaehlerDifferential
  have hx_eval : α₂ (algebraMap R _ x) = 0 := by
    rw [AlgHom.commutes, hx]
  have hdy_eval : α₂ (SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℂ R y)) = 1 := by
    rw [SymmetricAlgebra.lift_ι_apply, Derivation.liftKaehlerDifferential_comp_D, hDy]
  have hq_eval : α₂ (4 * (SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℂ R y)) ^ 2 -
      9 * algebraMap R _ x * (SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℂ R x)) ^ 2) = 4 := by
    rw [map_sub, map_mul, map_ofNat, map_pow, hdy_eval, map_mul, map_mul, map_ofNat, hx_eval]
    norm_num
  have h0 := congrArg α₂ hm
  rw [map_pow, map_zero, hq_eval] at h0
  exact absurd (eq_zero_of_pow_zero h0) (by norm_num)

lemma sectionRing_coeff_invar (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing))
    {r : sectionRing ℂ CuspRing U}
    {a₁ s₁ a₂ s₂ : CuspRing}
    (heq₁ : algebraMap CuspRing (FractionRing CuspRing) s₁ * (r : FractionRing CuspRing) =
      algebraMap CuspRing (FractionRing CuspRing) a₁)
    (heq₂ : algebraMap CuspRing (FractionRing CuspRing) s₂ * (r : FractionRing CuspRing) =
      algebraMap CuspRing (FractionRing CuspRing) a₂) :
    (a₁ : Polynomial ℂ).coeff 0 * (s₂ : Polynomial ℂ).coeff 0 =
      (a₂ : Polynomial ℂ).coeff 0 * (s₁ : Polynomial ℂ).coeff 0 ∧
    (a₁ : Polynomial ℂ).coeff 3 * (s₂ : Polynomial ℂ).coeff 0 +
      (a₁ : Polynomial ℂ).coeff 0 * (s₂ : Polynomial ℂ).coeff 3 =
    (a₂ : Polynomial ℂ).coeff 3 * (s₁ : Polynomial ℂ).coeff 0 +
      (a₂ : Polynomial ℂ).coeff 0 * (s₁ : Polynomial ℂ).coeff 3 := by
  have hfrac : algebraMap CuspRing (FractionRing CuspRing) (a₁ * s₂) =
      algebraMap CuspRing (FractionRing CuspRing) (a₂ * s₁) := by
    calc algebraMap CuspRing (FractionRing CuspRing) (a₁ * s₂)
        = (algebraMap CuspRing (FractionRing CuspRing) s₁ * (r : FractionRing CuspRing)) *
            algebraMap CuspRing (FractionRing CuspRing) s₂ := by rw [map_mul, heq₁]
      _ = (algebraMap CuspRing (FractionRing CuspRing) s₂ * (r : FractionRing CuspRing)) *
            algebraMap CuspRing (FractionRing CuspRing) s₁ := by ring
      _ = algebraMap CuspRing (FractionRing CuspRing) (a₂ * s₁) := by rw [heq₂, map_mul]
  have hring : a₁ * s₂ = a₂ * s₁ := IsFractionRing.injective CuspRing (FractionRing CuspRing) hfrac
  have hpoly : (a₁ : Polynomial ℂ) * (s₂ : Polynomial ℂ) = (a₂ : Polynomial ℂ) * (s₁ : Polynomial ℂ) :=
    congrArg Subtype.val hring
  constructor
  · have h0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) hpoly
    simpa [Polynomial.mul_coeff_zero] using h0
  · have h3 := congrArg (fun p : Polynomial ℂ => p.coeff 3) hpoly
    rw [poly_cusp_coeff3 a₁ s₂, poly_cusp_coeff3 a₂ s₁] at h3
    linear_combination h3

lemma cusp_alg_disproof_abstract {R : Type} [CommRing R] [Algebra ℂ R]
    {S : Type} [CommRing S] [IsDomain S] [Algebra R S] [Algebra ℂ S] [IsScalarTower ℂ R S]
    {R₁ : Type} [CommRing R₁] [IsDomain R₁]
    (e : Perf (SymmetricAlgebra R (KaehlerDifferential ℂ R)) ≌ Perf R₁)
    [e.functor.CommShift ℤ] [e.inverse.CommShift ℤ] [e.CommShift ℤ] [e.IsTriangulated]
    [Algebra R ℂ] [IsScalarTower ℂ R ℂ]
    (x y : R) (hyx : y ^ 2 = x ^ 3)
    (hxS : algebraMap R S x ≠ 0) (hx0 : algebraMap R ℂ x = 0)
    (D : Derivation ℂ R ℂ) (hDy : D y = 1) : False := by
  let pB : SymmetricAlgebra R (KaehlerDifferential ℂ R) := algebraMap R _ x
  let qB : SymmetricAlgebra R (KaehlerDifferential ℂ R) :=
    4 * (SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℂ R y)) ^ 2 -
      9 * pB * (SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℂ R x)) ^ 2
  exact not_triangEquiv_of_nonNilpotent_zeroDiv e pB qB
    (cusp_sym_rel_zero x y hyx) (cusp_sym_not_nilp_p x hxS) (cusp_sym_not_nilp_q x y D hx0 hDy)

private noncomputable def sectionRepNum (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing))
    (hp0 : pOrigin ∈ U) (r : sectionRing ℂ CuspRing U) : CuspRing :=
  (r.2 pOrigin hp0).choose

private noncomputable def sectionRepDen (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing))
    (hp0 : pOrigin ∈ U) (r : sectionRing ℂ CuspRing U) : CuspRing :=
  (r.2 pOrigin hp0).choose_spec.choose

private lemma sectionRepDen_nmem (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing))
    (hp0 : pOrigin ∈ U) (r : sectionRing ℂ CuspRing U) :
    sectionRepDen U hp0 r ∉ pOrigin.asIdeal :=
  (r.2 pOrigin hp0).choose_spec.choose_spec.1

private lemma sectionRepDen_coeff0_ne (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing))
    (hp0 : pOrigin ∈ U) (r : sectionRing ℂ CuspRing U) :
    (sectionRepDen U hp0 r : Polynomial ℂ).coeff 0 ≠ 0 := by
  intro hr
  exact sectionRepDen_nmem U hp0 r (by change eval0Cusp (sectionRepDen U hp0 r) = 0; exact hr)

private lemma sectionRep_eq (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing))
    (hp0 : pOrigin ∈ U) (r : sectionRing ℂ CuspRing U) :
    algebraMap CuspRing (FractionRing CuspRing) (sectionRepDen U hp0 r) *
      (r : FractionRing CuspRing) =
      algebraMap CuspRing (FractionRing CuspRing) (sectionRepNum U hp0 r) :=
  (r.2 pOrigin hp0).choose_spec.choose_spec.2

private noncomputable def c0U (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing))
    (hp0 : pOrigin ∈ U) (r : sectionRing ℂ CuspRing U) : ℂ :=
  ((sectionRepNum U hp0 r : Polynomial ℂ).coeff 0) /
    ((sectionRepDen U hp0 r : Polynomial ℂ).coeff 0)

private noncomputable def c3U (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing))
    (hp0 : pOrigin ∈ U) (r : sectionRing ℂ CuspRing U) : ℂ :=
  (((sectionRepNum U hp0 r : Polynomial ℂ).coeff 3) *
    ((sectionRepDen U hp0 r : Polynomial ℂ).coeff 0) -
   ((sectionRepNum U hp0 r : Polynomial ℂ).coeff 0) *
    ((sectionRepDen U hp0 r : Polynomial ℂ).coeff 3)) /
  (((sectionRepDen U hp0 r : Polynomial ℂ).coeff 0) ^ 2)

private lemma hc0_eq (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing)) (hp0 : pOrigin ∈ U)
    (r : sectionRing ℂ CuspRing U) (a s : CuspRing) (hs : s ∉ pOrigin.asIdeal)
    (heq : algebraMap CuspRing (FractionRing CuspRing) s * (r : FractionRing CuspRing) =
      algebraMap CuspRing (FractionRing CuspRing) a) :
    c0U U hp0 r = (a : Polynomial ℂ).coeff 0 / (s : Polynomial ℂ).coeff 0 := by
  have hs0 : (s : Polynomial ℂ).coeff 0 ≠ 0 := fun hz => hs (by change eval0Cusp s = 0; exact hz)
  have hd0 : (sectionRepDen U hp0 r : Polynomial ℂ).coeff 0 ≠ 0 :=
    sectionRepDen_coeff0_ne U hp0 r
  have hinv := (sectionRing_coeff_invar U (sectionRep_eq U hp0 r) heq).1
  dsimp [c0U]
  field_simp
  linear_combination hinv

private lemma hc3_eq (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing)) (hp0 : pOrigin ∈ U)
    (r : sectionRing ℂ CuspRing U) (a s : CuspRing) (hs : s ∉ pOrigin.asIdeal)
    (heq : algebraMap CuspRing (FractionRing CuspRing) s * (r : FractionRing CuspRing) =
      algebraMap CuspRing (FractionRing CuspRing) a) :
    c3U U hp0 r = ((a : Polynomial ℂ).coeff 3 * (s : Polynomial ℂ).coeff 0 -
      (a : Polynomial ℂ).coeff 0 * (s : Polynomial ℂ).coeff 3) /
      ((s : Polynomial ℂ).coeff 0) ^ 2 := by
  have hs0 : (s : Polynomial ℂ).coeff 0 ≠ 0 := fun hz => hs (by change eval0Cusp s = 0; exact hz)
  have hd0 : (sectionRepDen U hp0 r : Polynomial ℂ).coeff 0 ≠ 0 :=
    sectionRepDen_coeff0_ne U hp0 r
  have hinv := sectionRing_coeff_invar U (sectionRep_eq U hp0 r) heq
  dsimp [c3U]
  field_simp
  linear_combination (sectionRepDen U hp0 r : Polynomial ℂ).coeff 0 *
      (s : Polynomial ℂ).coeff 0 * hinv.2 -
    ((sectionRepDen U hp0 r : Polynomial ℂ).coeff 3 * (s : Polynomial ℂ).coeff 0 +
     (s : Polynomial ℂ).coeff 3 * (sectionRepDen U hp0 r : Polynomial ℂ).coeff 0) * hinv.1

private lemma section_mul_eq (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing))
    (hp0 : pOrigin ∈ U) (r₁ r₂ : sectionRing ℂ CuspRing U) :
    algebraMap CuspRing (FractionRing CuspRing)
        (sectionRepDen U hp0 r₁ * sectionRepDen U hp0 r₂) *
      ((r₁ * r₂ : sectionRing ℂ CuspRing U) : FractionRing CuspRing) =
      algebraMap CuspRing (FractionRing CuspRing)
        (sectionRepNum U hp0 r₁ * sectionRepNum U hp0 r₂) := by
  calc algebraMap CuspRing (FractionRing CuspRing)
          (sectionRepDen U hp0 r₁ * sectionRepDen U hp0 r₂) *
        ((r₁ : FractionRing CuspRing) * (r₂ : FractionRing CuspRing))
      = (algebraMap CuspRing (FractionRing CuspRing) (sectionRepDen U hp0 r₁) *
          (r₁ : FractionRing CuspRing)) *
        (algebraMap CuspRing (FractionRing CuspRing) (sectionRepDen U hp0 r₂) *
          (r₂ : FractionRing CuspRing)) := by rw [map_mul]; ring
    _ = algebraMap CuspRing (FractionRing CuspRing)
          (sectionRepNum U hp0 r₁ * sectionRepNum U hp0 r₂) := by
        rw [sectionRep_eq U hp0 r₁, sectionRep_eq U hp0 r₂, map_mul]

private lemma section_add_eq (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing))
    (hp0 : pOrigin ∈ U) (r₁ r₂ : sectionRing ℂ CuspRing U) :
    algebraMap CuspRing (FractionRing CuspRing)
        (sectionRepDen U hp0 r₁ * sectionRepDen U hp0 r₂) *
      ((r₁ + r₂ : sectionRing ℂ CuspRing U) : FractionRing CuspRing) =
      algebraMap CuspRing (FractionRing CuspRing)
        (sectionRepDen U hp0 r₂ * sectionRepNum U hp0 r₁ +
          sectionRepDen U hp0 r₁ * sectionRepNum U hp0 r₂) := by
  calc algebraMap CuspRing (FractionRing CuspRing)
          (sectionRepDen U hp0 r₁ * sectionRepDen U hp0 r₂) *
        ((r₁ : FractionRing CuspRing) + (r₂ : FractionRing CuspRing))
      = algebraMap CuspRing (FractionRing CuspRing) (sectionRepDen U hp0 r₂) *
          (algebraMap CuspRing (FractionRing CuspRing) (sectionRepDen U hp0 r₁) *
            (r₁ : FractionRing CuspRing)) +
        algebraMap CuspRing (FractionRing CuspRing) (sectionRepDen U hp0 r₁) *
          (algebraMap CuspRing (FractionRing CuspRing) (sectionRepDen U hp0 r₂) *
            (r₂ : FractionRing CuspRing)) := by rw [map_mul]; ring
    _ = algebraMap CuspRing (FractionRing CuspRing)
          (sectionRepDen U hp0 r₂ * sectionRepNum U hp0 r₁ +
            sectionRepDen U hp0 r₁ * sectionRepNum U hp0 r₂) := by
        rw [sectionRep_eq U hp0 r₁, sectionRep_eq U hp0 r₂, map_add, map_mul, map_mul]

private noncomputable def sectionEval0 (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing))
    (hp0 : pOrigin ∈ U) : sectionRing ℂ CuspRing U →ₐ[ℂ] ℂ where
  toFun := c0U U hp0
  map_one' := by
    rw [hc0_eq U hp0 1 1 1 pOrigin.asIdeal.primeCompl.one_mem (by simp)]
    simp
  map_mul' r₁ r₂ := by
    rw [hc0_eq U hp0 (r₁ * r₂) (sectionRepNum U hp0 r₁ * sectionRepNum U hp0 r₂)
      (sectionRepDen U hp0 r₁ * sectionRepDen U hp0 r₂)
      (pOrigin.asIdeal.primeCompl.mul_mem (sectionRepDen_nmem U hp0 r₁)
        (sectionRepDen_nmem U hp0 r₂))
      (section_mul_eq U hp0 r₁ r₂)]
    dsimp [c0U]
    simp only [Polynomial.mul_coeff_zero]
    have h1 := sectionRepDen_coeff0_ne U hp0 r₁
    have h2 := sectionRepDen_coeff0_ne U hp0 r₂
    field_simp
  map_zero' := by
    rw [hc0_eq U hp0 0 0 1 pOrigin.asIdeal.primeCompl.one_mem (by simp)]
    simp
  map_add' r₁ r₂ := by
    rw [hc0_eq U hp0 (r₁ + r₂)
      (sectionRepDen U hp0 r₂ * sectionRepNum U hp0 r₁ +
        sectionRepDen U hp0 r₁ * sectionRepNum U hp0 r₂)
      (sectionRepDen U hp0 r₁ * sectionRepDen U hp0 r₂)
      (pOrigin.asIdeal.primeCompl.mul_mem (sectionRepDen_nmem U hp0 r₁)
        (sectionRepDen_nmem U hp0 r₂))
      (section_add_eq U hp0 r₁ r₂)]
    dsimp [c0U]
    simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero]
    have h1 := sectionRepDen_coeff0_ne U hp0 r₁
    have h2 := sectionRepDen_coeff0_ne U hp0 r₂
    field_simp
  commutes' c := by
    have hc_eq : algebraMap CuspRing (FractionRing CuspRing) (1 : CuspRing) *
        ((algebraMap ℂ (sectionRing ℂ CuspRing U) c : sectionRing ℂ CuspRing U) :
          FractionRing CuspRing) =
        algebraMap CuspRing (FractionRing CuspRing) (algebraMap ℂ CuspRing c) := by
      rw [map_one, one_mul]
      exact IsScalarTower.algebraMap_apply ℂ CuspRing (FractionRing CuspRing) c
    rw [hc0_eq U hp0 (algebraMap ℂ (sectionRing ℂ CuspRing U) c) (algebraMap ℂ CuspRing c) 1
      pOrigin.asIdeal.primeCompl.one_mem hc_eq, cusp_coeff0_C]
    simp

private noncomputable def sectionDeriv0 (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing))
    (hp0 : pOrigin ∈ U) :
    letI : Algebra (sectionRing ℂ CuspRing U) ℂ := RingHom.toAlgebra (sectionEval0 U hp0).toRingHom
    Derivation ℂ (sectionRing ℂ CuspRing U) ℂ :=
  let _ : Algebra (sectionRing ℂ CuspRing U) ℂ := RingHom.toAlgebra (sectionEval0 U hp0).toRingHom
  have _ : IsScalarTower ℂ (sectionRing ℂ CuspRing U) ℂ :=
    IsScalarTower.of_algebraMap_eq fun c => ((sectionEval0 U hp0).commutes c).symm
  { toFun := c3U U hp0
    map_add' := fun r₁ r₂ => by
      rw [hc3_eq U hp0 (r₁ + r₂)
        (sectionRepDen U hp0 r₂ * sectionRepNum U hp0 r₁ +
          sectionRepDen U hp0 r₁ * sectionRepNum U hp0 r₂)
        (sectionRepDen U hp0 r₁ * sectionRepDen U hp0 r₂)
        (pOrigin.asIdeal.primeCompl.mul_mem (sectionRepDen_nmem U hp0 r₁)
          (sectionRepDen_nmem U hp0 r₂))
        (section_add_eq U hp0 r₁ r₂)]
      dsimp [c3U]
      simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero, poly_cusp_coeff3]
      have h1 := sectionRepDen_coeff0_ne U hp0 r₁
      have h2 := sectionRepDen_coeff0_ne U hp0 r₂
      field_simp
      ring
    map_smul' := fun c r => by
      have heqc : algebraMap CuspRing (FractionRing CuspRing) (sectionRepDen U hp0 r) *
          ((c • r : sectionRing ℂ CuspRing U) : FractionRing CuspRing) =
          algebraMap CuspRing (FractionRing CuspRing) (c • sectionRepNum U hp0 r) := by
        calc algebraMap CuspRing (FractionRing CuspRing) (sectionRepDen U hp0 r) *
              (c • (r : FractionRing CuspRing))
            = c • (algebraMap CuspRing (FractionRing CuspRing) (sectionRepDen U hp0 r) *
                (r : FractionRing CuspRing)) := Algebra.mul_smul_comm _ _ _
          _ = c • algebraMap CuspRing (FractionRing CuspRing) (sectionRepNum U hp0 r) := by
              rw [sectionRep_eq U hp0 r]
          _ = algebraMap CuspRing (FractionRing CuspRing) (c • sectionRepNum U hp0 r) := by
              rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
      rw [hc3_eq U hp0 (c • r) (c • sectionRepNum U hp0 r) (sectionRepDen U hp0 r)
        (sectionRepDen_nmem U hp0 r) heqc]
      dsimp [c3U]
      simp only [Polynomial.coeff_smul, smul_eq_mul]
      have h1 := sectionRepDen_coeff0_ne U hp0 r
      field_simp
    map_one_eq_zero' := by
      change c3U U hp0 1 = 0
      rw [hc3_eq U hp0 1 1 1 pOrigin.asIdeal.primeCompl.one_mem (by simp)]
      simp
    leibniz' := fun r₁ r₂ => by
      change c3U U hp0 (r₁ * r₂) =
        c0U U hp0 r₁ * c3U U hp0 r₂ + c0U U hp0 r₂ * c3U U hp0 r₁
      rw [hc3_eq U hp0 (r₁ * r₂) (sectionRepNum U hp0 r₁ * sectionRepNum U hp0 r₂)
        (sectionRepDen U hp0 r₁ * sectionRepDen U hp0 r₂)
        (pOrigin.asIdeal.primeCompl.mul_mem (sectionRepDen_nmem U hp0 r₁)
          (sectionRepDen_nmem U hp0 r₂))
        (section_mul_eq U hp0 r₁ r₂)]
      dsimp [c0U, c3U]
      simp only [Polynomial.mul_coeff_zero, poly_cusp_coeff3]
      have h1 := sectionRepDen_coeff0_ne U hp0 r₁
      have h2 := sectionRepDen_coeff0_ne U hp0 r₂
      field_simp
      ring }

lemma cusp_alg_disproof (U : TopologicalSpace.Opens (PrimeSpectrum CuspRing)) (hp0 : pOrigin ∈ U)
    {R₁ : Type} [CommRing R₁] [IsDomain R₁]
    (e : Perf (SymmetricAlgebra (sectionRing ℂ CuspRing U)
          (KaehlerDifferential ℂ (sectionRing ℂ CuspRing U))) ≌ Perf R₁)
    [e.functor.CommShift ℤ] [e.inverse.CommShift ℤ] [e.CommShift ℤ] [e.IsTriangulated] : False := by
  let iA : CuspRing →ₐ[ℂ] sectionRing ℂ CuspRing U :=
    { toFun := fun a => ⟨algebraMap CuspRing (FractionRing CuspRing) a,
        fun q _ => ⟨a, 1, q.asIdeal.primeCompl.one_mem, by simp⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      commutes' := fun c => Subtype.ext (IsScalarTower.algebraMap_apply ℂ CuspRing _ c) }
  let xU : sectionRing ℂ CuspRing U := iA xCusp
  let yU : sectionRing ℂ CuspRing U := iA yCusp
  have hyx : yU ^ 2 = xU ^ 3 := by
    rw [← map_pow, ← map_pow, cusp_rel]
  have hxS : algebraMap (sectionRing ℂ CuspRing U) (FractionRing CuspRing) xU ≠ 0 := by
    intro hxz
    have : xCusp = 0 := IsFractionRing.injective CuspRing (FractionRing CuspRing) (by simpa [xU, iA] using hxz)
    have h2 := congrArg (fun z : CuspRing => (z : Polynomial ℂ).coeff 2) this
    simp [xCusp] at h2
  let _ : Algebra (sectionRing ℂ CuspRing U) ℂ := RingHom.toAlgebra (sectionEval0 U hp0).toRingHom
  have _ : IsScalarTower ℂ (sectionRing ℂ CuspRing U) ℂ :=
    IsScalarTower.of_algebraMap_eq fun c => ((sectionEval0 U hp0).commutes c).symm
  have hx_eval : algebraMap (sectionRing ℂ CuspRing U) ℂ xU = 0 := by
    change c0U U hp0 xU = 0
    rw [hc0_eq U hp0 xU xCusp 1 pOrigin.asIdeal.primeCompl.one_mem (by simp [xU, iA])]
    simp [xCusp]
  have hdy_eval : sectionDeriv0 U hp0 yU = 1 := by
    change c3U U hp0 yU = 1
    rw [hc3_eq U hp0 yU yCusp 1 pOrigin.asIdeal.primeCompl.one_mem (by simp [yU, iA])]
    simp [yCusp]
  exact cusp_alg_disproof_abstract e xU yU hyx hxS hx_eval (sectionDeriv0 U hp0) hdy_eval

theorem main : ¬ (type_of% @OMA.S_mo_270348.main) := by
  intro h
  have : Algebra.FiniteType ℂ CuspRing := cusp_finiteType
  obtain ⟨U, hp0, e, h1, h2, h3, he⟩ := h ℂ 1 CuspRing cusp_krullDim pOrigin
  exact cusp_alg_disproof U hp0 e

end
end OMA_mo_270348_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270348.main) :=
  OMA_mo_270348_Proof.main
