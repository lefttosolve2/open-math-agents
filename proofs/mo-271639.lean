import OMAStatements.S_mo_271639
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open OMA.S_mo_271639

namespace Mo271639Proof

section DerivedEngine

variable (T : TopCat.{0})

abbrev Sh := TopCat.Sheaf (ModuleCat.{0} ℂ) T
abbrev ModC := ModuleCat.{0} ℂ

instance globalSections_additive : (globalSectionsFunctor T).Additive where
  map_add := rfl

instance globalSections_preservesZero :
    (globalSectionsFunctor T).PreservesZeroMorphisms := inferInstance

instance globalSections_preservesFiniteLimits :
    PreservesFiniteLimits (globalSectionsFunctor T) :=
  have : PreservesFiniteLimits
      (sheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat.{0} ℂ)) :=
    ⟨fun _ _ _ =>
      (preservesLimitsOfSize_shrink.{0, 0, 0, 0}
        (sheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat.{0} ℂ))).preservesLimitsOfShape⟩
  @comp_preservesFiniteLimits _ _ _ _ _ _
    (sheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat.{0} ℂ))
    ((evaluation (Opens T)ᵒᵖ (ModuleCat.{0} ℂ)).obj (Opposite.op ⊤)) this inferInstance

noncomputable def plusSingle (F : Sh T) (p : ℤ) : CochainComplex.Plus (Sh T) :=
  ⟨(CochainComplex.singleFunctor (Sh T) p).obj F,
    ⟨p, ⟨fun i hi =>
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) p F i
        (fun h => hi 0 (by change p + (0 : ℤ) = i; omega))⟩⟩⟩

noncomputable def plusShift1 (K : CochainComplex.Plus (Sh T)) :
    CochainComplex.Plus (Sh T) :=
  ⟨K.obj⟦(1 : ℤ)⟧, by
    obtain ⟨a, ha⟩ := K.property
    refine ⟨a - 1, ⟨fun p hp => ha.isZero (p + 1) fun i hi => hp i ?_⟩⟩
    change (a - 1) + (i : ℤ) = p; change a + (i : ℤ) = p + 1 at hi; omega⟩

noncomputable def plusBiprod (K₁ K₂ : CochainComplex.Plus (Sh T)) :
    CochainComplex.Plus (Sh T) :=
  ⟨K₁.obj ⊞ K₂.obj, by
    obtain ⟨a₁, h₁⟩ := K₁.property
    obtain ⟨a₂, h₂⟩ := K₂.property
    refine ⟨min a₁ a₂, ⟨fun p hp => ?_⟩⟩
    have hz₁ : IsZero (K₁.obj.X p) := h₁.isZero p fun i hi =>
      hp (i + (a₁ - min a₁ a₂).toNat)
        (by change min a₁ a₂ + _ = p; change a₁ + i = p at hi; omega)
    have hz₂ : IsZero (K₂.obj.X p) := h₂.isZero p fun i hi =>
      hp (i + (a₂ - min a₁ a₂).toNat)
        (by change min a₁ a₂ + _ = p; change a₂ + i = p at hi; omega)
    refine IsZero.of_iso ?_ (HomologicalComplex.biprodXIso K₁.obj K₂.obj p)
    rw [IsZero.iff_id_eq_zero]; ext
    · exact hz₁.eq_of_src _ _
    · exact hz₁.eq_of_src _ _
    · exact hz₂.eq_of_src _ _
    · exact hz₂.eq_of_src _ _⟩

private noncomputable def evalInjPlus (J : CochainComplex.Plus (InjectiveObject (Sh T))) (m : ℤ) :
    hypercohomology T
      ((InjectiveObject.ι (Sh T)).mapCochainComplexPlus.obj J) m ≅
    (((globalSectionsFunctor T).mapCochainComplexPlus.obj
      ((InjectiveObject.ι (Sh T)).mapCochainComplexPlus.obj J)).obj).homology m := by
  letI := HasDerivedCategory.standard (Sh T)
  letI := HasDerivedCategory.standard ModC
  let F := globalSectionsFunctor T
  let K := (InjectiveObject.ι (Sh T)).mapCochainComplexPlus.obj J
  let hK := (HomotopyCategory.Plus.quotient (Sh T)).obj K
  have : IsIso (F.rightDerivedFunctorPlusUnit.app hK) := inferInstance
  let e1 : F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ≅
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj hK :=
    (asIso (F.rightDerivedFunctorPlusUnit.app hK)).symm
  let L := F.mapCochainComplexPlus.obj K
  let eQh : DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj L) ≅
      DerivedCategory.Q.obj L.obj :=
    (DerivedCategory.Plus.QhCompιIsoιCompQh (C := ModC)).app
      ((HomotopyCategory.Plus.quotient ModC).obj L)
  let e2 : (DerivedCategory.Plus.homologyFunctor ModC m).obj (DerivedCategory.Plus.Q.obj L) ≅
      L.obj.homology m :=
    ((DerivedCategory.homologyFunctor ModC m).mapIso eQh).trans
      ((DerivedCategory.homologyFunctorFactors ModC m).app L.obj)
  exact ((DerivedCategory.Plus.homologyFunctor ModC m).mapIso e1).trans e2

noncomputable def hyperIsoOfQuasiIso {K₁ K₂ : CochainComplex.Plus (Sh T)}
    (φ : K₁.obj ⟶ K₂.obj) [QuasiIso φ] (m : ℤ) :
    hypercohomology T K₁ m ≅ hypercohomology T K₂ m := by
  letI := HasDerivedCategory.standard (Sh T)
  letI := HasDerivedCategory.standard ModC
  let φP : K₁ ⟶ K₂ := ObjectProperty.homMk φ
  have hq : HomotopyCategory.Plus.quasiIso (Sh T)
      ((HomotopyCategory.Plus.quotient (Sh T)).map φP) := by
    change HomotopyCategory.quasiIso (Sh T) (.up ℤ)
      ((HomotopyCategory.quotient (Sh T) (.up ℤ)).map φ)
    rw [HomotopyCategory.mem_quasiIso_iff]
    intro n
    have : IsIso (HomologicalComplex.homologyMap φ n) :=
      (quasiIsoAt_iff_isIso_homologyMap φ n).mp inferInstance
    have : IsIso ((HomologicalComplex.homologyFunctor (Sh T) (.up ℤ) n).map φ) := this
    let α := HomotopyCategory.homologyFunctorFactors (Sh T) (.up ℤ) n
    have hnat := α.hom.naturality φ
    dsimp at hnat
    have heq : (HomotopyCategory.homologyFunctor (Sh T) (.up ℤ) n).map
        ((HomotopyCategory.quotient (Sh T) (.up ℤ)).map φ) =
        (α.app K₁.obj).hom ≫ (HomologicalComplex.homologyFunctor (Sh T) (.up ℤ) n).map φ ≫
          (α.app K₂.obj).inv := by
      change _ ≫ (α.app K₂.obj).hom = (α.app K₁.obj).hom ≫ _ at hnat
      rw [← Iso.eq_comp_inv, Category.assoc] at hnat
      exact hnat
    rw [heq]; infer_instance
  have : IsIso (DerivedCategory.Plus.Q.map φP) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso (Sh T)) _ hq
  exact (DerivedCategory.Plus.homologyFunctor ModC m).mapIso
    ((globalSectionsFunctor T).rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map φP)))

private noncomputable def injResComplex {F : Sh T} (I : InjectiveResolution F) :
    CochainComplex (Sh T) ℤ :=
  I.cocomplex.extend ComplexShape.embeddingUpNat

private lemma isStrictlyGE_injResComplex {F : Sh T} (I : InjectiveResolution F) :
    (injResComplex T I).IsStrictlyGE 0 :=
  ⟨fun p hp => I.cocomplex.isZero_extend_X ComplexShape.embeddingUpNat p
    (fun n hn => hp n (by change (0 : ℤ) + n = p; change (n : ℤ) = p at hn; omega))⟩

private noncomputable def liftToInjObj (K : CochainComplex (Sh T) ℤ)
    (hK : ∀ p : ℤ, Injective (K.X p)) {a : ℤ} (ha : K.IsStrictlyGE a) :
    CochainComplex.Plus (InjectiveObject (Sh T)) :=
  ⟨{ X := fun p => ⟨K.X p, hK p⟩
     d := fun p q => ObjectProperty.homMk (K.d p q)
     shape := fun p q h => ObjectProperty.hom_ext _ (K.shape p q h)
     d_comp_d' := fun p q r h₁ h₂ => ObjectProperty.hom_ext _ (K.d_comp_d' p q r h₁ h₂) },
   ⟨a, ⟨fun p hp => by
     rw [IsZero.iff_id_eq_zero]
     exact ObjectProperty.hom_ext _ ((ha.isZero p hp).eq_of_src _ _)⟩⟩⟩

private lemma injective_injResComplex {F : Sh T} (I : InjectiveResolution F) (p : ℤ) :
    Injective ((injResComplex T I).X p) := by
  by_cases hp : 0 ≤ p
  · have e : (injResComplex T I).X p ≅ I.cocomplex.X p.toNat :=
      I.cocomplex.extendXIso ComplexShape.embeddingUpNat (show (p.toNat : ℤ) = p by omega)
    have : Injective (I.cocomplex.X p.toNat) := I.injective p.toNat
    exact Injective.of_iso e.symm inferInstance
  · exact (I.cocomplex.isZero_extend_X ComplexShape.embeddingUpNat p
      (fun n hn => hp (by change (n : ℤ) = p at hn; omega))).injective

private noncomputable def augInjRes {F : Sh T} (I : InjectiveResolution F) :
    (plusSingle T F 0).obj ⟶ injResComplex T I :=
  (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat F 0 0 rfl).inv ≫
    HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat

private instance quasiIso_augInjRes {F : Sh T} (I : InjectiveResolution F) :
    QuasiIso (augInjRes T I) := by
  have : QuasiIso I.ι := I.quasiIso
  have h2 : QuasiIso (HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat) := by
    rw [HomologicalComplex.quasiIso_extendMap_iff]; infer_instance
  have h1 : QuasiIso
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat F 0 0 rfl).inv := by
    rw [quasiIso_iff]; intro p; rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso ((HomologicalComplex.homologyFunctor (Sh T) (.up ℤ) p).map _); infer_instance
  exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2

private noncomputable def mapExtendXIso (K : CochainComplex (Sh T) ℕ) (p : ℤ) :
    (((globalSectionsFunctor T).mapHomologicalComplex (.up ℤ)).obj
      (K.extend ComplexShape.embeddingUpNat)).X p ≅
    ((((globalSectionsFunctor T).mapHomologicalComplex (.up ℕ)).obj K).extend
      ComplexShape.embeddingUpNat).X p :=
  if hp : 0 ≤ p then
    ((globalSectionsFunctor T).mapIso
      (K.extendXIso ComplexShape.embeddingUpNat (Int.toNat_of_nonneg hp))).trans
      ((((globalSectionsFunctor T).mapHomologicalComplex (.up ℕ)).obj K).extendXIso
        ComplexShape.embeddingUpNat (Int.toNat_of_nonneg hp)).symm
  else
    IsZero.iso
      ((globalSectionsFunctor T).map_isZero
        (K.isZero_extend_X ComplexShape.embeddingUpNat p
          (fun n hn => hp (by change (n : ℤ) = p at hn; omega))))
      ((((globalSectionsFunctor T).mapHomologicalComplex (.up ℕ)).obj K).isZero_extend_X
        ComplexShape.embeddingUpNat p
        (fun n hn => hp (by change (n : ℤ) = p at hn; omega)))

private noncomputable def mapExtendNatIso (K : CochainComplex (Sh T) ℕ) :
    ((globalSectionsFunctor T).mapHomologicalComplex (.up ℤ)).obj
      (K.extend ComplexShape.embeddingUpNat) ≅
    (((globalSectionsFunctor T).mapHomologicalComplex (.up ℕ)).obj K).extend
      ComplexShape.embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents (mapExtendXIso T K) (fun p q hpq => by
    change p + 1 = q at hpq
    by_cases hp : 0 ≤ p
    · have hq : 0 ≤ q := by omega
      have hp' : ComplexShape.embeddingUpNat.f p.toNat = p := Int.toNat_of_nonneg hp
      have hq' : ComplexShape.embeddingUpNat.f q.toNat = q := Int.toNat_of_nonneg hq
      have h1 : (mapExtendXIso T K p).hom =
          (globalSectionsFunctor T).map (K.extendXIso ComplexShape.embeddingUpNat hp').hom ≫
            ((((globalSectionsFunctor T).mapHomologicalComplex (.up ℕ)).obj K).extendXIso
              ComplexShape.embeddingUpNat hp').inv := by
        exact congrArg Iso.hom (dif_pos hp)
      have h2 : (mapExtendXIso T K q).hom =
          (globalSectionsFunctor T).map (K.extendXIso ComplexShape.embeddingUpNat hq').hom ≫
            ((((globalSectionsFunctor T).mapHomologicalComplex (.up ℕ)).obj K).extendXIso
              ComplexShape.embeddingUpNat hq').inv := by
        exact congrArg Iso.hom (dif_pos hq)
      rw [h1, h2, HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat hp' hq']
      change _ = (globalSectionsFunctor T).map ((K.extend ComplexShape.embeddingUpNat).d p q) ≫ _
      rw [HomologicalComplex.extend_d_eq K ComplexShape.embeddingUpNat hp' hq']
      let G := globalSectionsFunctor T
      let GK := (G.mapHomologicalComplex (.up ℕ)).obj K
      let ep := GK.extendXIso ComplexShape.embeddingUpNat hp'
      let eq := GK.extendXIso ComplexShape.embeddingUpNat hq'
      let kp := K.extendXIso ComplexShape.embeddingUpNat hp'
      let kq := K.extendXIso ComplexShape.embeddingUpNat hq'
      have lhs : (G.map kp.hom ≫ ep.inv) ≫ ep.hom ≫ GK.d p.toNat q.toNat ≫ eq.inv =
          G.map kp.hom ≫ G.map (K.d p.toNat q.toNat) ≫ eq.inv := by
        exact (Category.assoc (G.map kp.hom) ep.inv _).trans
          (congrArg (G.map kp.hom ≫ ·) (ep.inv_hom_id_assoc _))
      have rhs : G.map (kp.hom ≫ K.d p.toNat q.toNat ≫ kq.inv) ≫ G.map kq.hom ≫ eq.inv =
          G.map kp.hom ≫ G.map (K.d p.toNat q.toNat) ≫ eq.inv := by
        simp only [Functor.map_comp, Category.assoc]
        exact congrArg (G.map kp.hom ≫ ·) (congrArg (G.map (K.d p.toNat q.toNat) ≫ ·)
          ((G.map_comp_assoc kq.inv kq.hom eq.inv).symm.trans
            ((congrArg (fun u => G.map u ≫ eq.inv) kq.inv_hom_id).trans
              ((congrArg (· ≫ eq.inv) (G.map_id _)).trans (Category.id_comp eq.inv)))))
      exact lhs.trans rhs.symm

    · exact ((globalSectionsFunctor T).map_isZero
        (K.isZero_extend_X ComplexShape.embeddingUpNat p
          (fun n hn => hp (by change (n : ℤ) = p at hn; omega)))).eq_of_src _ _)

/-- Cohomology in degree `0` of a single sheaf in degree `0` is global sections. -/
private noncomputable def hyperSingleZeroIso (F : Sh T) :
    hypercohomology T (plusSingle T F 0) 0 ≅ (globalSectionsFunctor T).obj F := by
  let I : InjectiveResolution F := InjectiveResolution.of F
  let J := liftToInjObj T (injResComplex T I) (injective_injResComplex T I)
    (isStrictlyGE_injResComplex T I)
  let KJ := (InjectiveObject.ι (Sh T)).mapCochainComplexPlus.obj J
  let G := globalSectionsFunctor T
  let L := (G.mapCochainComplexPlus.obj KJ).obj
  let eExt : L ≅ ((G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend
      ComplexShape.embeddingUpNat :=
    mapExtendNatIso T I.cocomplex
  let LN := (G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let eH0 : L.homology 0 ≅ LN.homology 0 :=
    ((HomologicalComplex.homologyFunctor ModC (.up ℤ) 0).mapIso eExt).trans
      (LN.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl)
  have hcond : G.map (I.ι.f 0) ≫ LN.d 0 1 = 0 := by
    change G.map (I.ι.f 0) ≫ G.map (I.cocomplex.d 0 1) = 0
    rw [← G.map_comp, InjectiveResolution.ι_f_zero_comp_complex_d, G.map_zero]
  have : PreservesLimit (parallelPair (I.cocomplex.d 0 1) 0) G := inferInstance
  have hkf : IsLimit (KernelFork.ofι (I.ι.f 0) I.ι_f_zero_comp_complex_d) := I.isLimitKernelFork
  let hfk1 := isLimitForkMapOfIsLimit G _ hkf
  let hfk : IsLimit (KernelFork.ofι (G.map (I.ι.f 0)) hcond) :=
    KernelFork.IsLimit.ofι _ _
      (fun g hg => hfk1.lift (Fork.ofι g (by rw [G.map_zero, comp_zero]; exact hg)))
      (fun g hg => hfk1.fac (Fork.ofι g (by rw [G.map_zero, comp_zero]; exact hg)) .zero)
      (fun g hg m hm => Fork.IsLimit.hom_ext hfk1
        (hm.trans (hfk1.fac (Fork.ofι g (by rw [G.map_zero, comp_zero]; exact hg)) .zero).symm))
  let eSc0 := LN.isoSc' 0 0 1 (by simp) (by simp)
  have hzeroL : (LN.sc' 0 0 1).f = 0 := LN.shape 0 0 (by change ¬ 0 + 1 = 0; omega)
  let eKer : LN.homology 0 ≅ G.obj F :=
    (ShortComplex.homologyMapIso eSc0).trans
      ((have : IsIso (LN.sc' 0 0 1).homologyπ := (LN.sc' 0 0 1).isIso_homologyπ hzeroL
        asIso (LN.sc' 0 0 1).homologyπ).symm.trans
        (IsLimit.conePointUniqueUpToIso (LN.sc' 0 0 1).cyclesIsKernel hfk))
  exact (@hyperIsoOfQuasiIso T (plusSingle T F 0) KJ (augInjRes T I) (quasiIso_augInjRes T I)
    0).trans
    ((evalInjPlus T J 0).trans (eH0.trans eKer))

/-- Also `sheafCohomology X π 0 ≅ Γ(X, 𝒪_X)`. -/
noncomputable def sheafCohomologyZeroIso (X : Scheme.{0})
    (π : X ⟶ Spec (CommRingCat.of ℂ)) :
    sheafCohomology X π 0 ≅ (globalSectionsFunctor X).obj (structureModuleSheaf X π) :=
  letI := HasDerivedCategory.standard (Sh X)
  letI := HasDerivedCategory.standard ModC
  let F := structureModuleSheaf X π
  let e : (DerivedCategory.Plus.singleFunctor (Sh X) 0).obj F ≅
      DerivedCategory.Plus.Q.obj (plusSingle X F 0) :=
    DerivedCategory.Plus.ι.preimageIso
      (((DerivedCategory.Plus.singleFunctorιIso (C := Sh X) 0).app F).trans
        (((DerivedCategory.singleFunctorIsoCompQ (Sh X) 0).app F).trans
          (((DerivedCategory.Plus.QhCompιIsoιCompQh (C := Sh X)).app
            ((HomotopyCategory.Plus.quotient (Sh X)).obj (plusSingle X F 0))).symm)))
  ((DerivedCategory.Plus.homologyFunctor ModC 0).mapIso
    ((globalSectionsFunctor X).rightDerivedFunctorPlus.mapIso e)).trans (hyperSingleZeroIso X F)

/-- `ℍ⁰(T, K₁⟦1⟧ ⊞ K₀) ≅ H¹(Γ(T, I₁•)) ⊞ Γ(T, F₀)` whenever `K₁ ≃ F₁[0]` and `K₀ ≃ F₀[0]`. -/
private lemma isIso_map_biprodMap {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F] {X₁ Y₁ X₂ Y₂ : C} (f₁ : X₁
      ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    [IsIso (F.map f₁)] [IsIso (F.map f₂)] : IsIso (F.map (biprod.map f₁ f₂)) := by
  let e : F.obj (X₁ ⊞ X₂) ≅ F.obj (Y₁ ⊞ Y₂) :=
    (F.mapBiprod X₁ X₂).trans
      ((biprod.mapIso (asIso (F.map f₁)) (asIso (F.map f₂))).trans (F.mapBiprod Y₁ Y₂).symm)
  have heq : F.map (biprod.map f₁ f₂) = e.hom := by
    dsimp [e]; rw [← Category.assoc, Iso.eq_comp_inv]
    apply biprod.hom_ext
    · rw [Category.assoc, Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst,
        biprod.mapIso_hom, biprod.map_fst, asIso_hom, ← Category.assoc,
        Functor.mapBiprod_hom, biprod.lift_fst, ← F.map_comp, biprod.map_fst, F.map_comp]
    · rw [Category.assoc, Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd,
        biprod.mapIso_hom, biprod.map_snd, asIso_hom, ← Category.assoc,
        Functor.mapBiprod_hom, biprod.lift_snd, ← F.map_comp, biprod.map_snd, F.map_comp]
  rw [heq]; exact e.isIso_hom

noncomputable def hyperShiftBiprodZeroIso
    (K₁ K₀ : CochainComplex.Plus (Sh T)) (F₁ F₀ : Sh T) (I₁ : InjectiveResolution F₁)
    (φ₁ : K₁.obj ⟶ (plusSingle T F₁ 0).obj) [QuasiIso φ₁]
    (φ₀ : K₀.obj ⟶ (plusSingle T F₀ 0).obj) [QuasiIso φ₀] :
    hypercohomology T (plusBiprod T (plusShift1 T K₁) K₀) 0 ≅
      (((globalSectionsFunctor T).mapHomologicalComplex (.up ℕ)).obj I₁.cocomplex).homology 1 ⊞
      (globalSectionsFunctor T).obj F₀ := by
  let I₀ : InjectiveResolution F₀ := InjectiveResolution.of F₀
  let R₁ : CochainComplex (Sh T) ℤ := (injResComplex T I₁)⟦(1 : ℤ)⟧
  let R₀ : CochainComplex (Sh T) ℤ := injResComplex T I₀
  have hRB_inj : ∀ p : ℤ, Injective ((R₁ ⊞ R₀).X p) := fun p => by
    have : Injective (R₁.X p) := injective_injResComplex T I₁ (p + 1)
    have : Injective (R₀.X p) := injective_injResComplex T I₀ p
    have hbp : Injective (R₁.X p ⊞ R₀.X p) :=
      ⟨fun g f _ => ⟨biprod.lift (Injective.factorThru (g ≫ biprod.fst) f)
        (Injective.factorThru (g ≫ biprod.snd) f), by
        ext
        · simp
        · simp⟩⟩
    exact Injective.of_iso (HomologicalComplex.biprodXIso R₁ R₀ p).symm hbp
  have hRB_ge : (R₁ ⊞ R₀).IsStrictlyGE (-1) := ⟨fun p hp => by
    have hp1 : p + 1 < 0 := by
      by_contra hle
      exact hp (p + 1).toNat (by change (-1 : ℤ) + (p + 1).toNat = p; omega)
    have hz₁ : IsZero (R₁.X p) :=
      I₁.cocomplex.isZero_extend_X ComplexShape.embeddingUpNat (p + 1)
        (fun n hn => by change (n : ℤ) = p + 1 at hn; omega)
    have hz₀ : IsZero (R₀.X p) :=
      I₀.cocomplex.isZero_extend_X ComplexShape.embeddingUpNat p
        (fun n hn => by change (n : ℤ) = p at hn; omega)
    refine IsZero.of_iso ?_ (HomologicalComplex.biprodXIso R₁ R₀ p)
    rw [IsZero.iff_id_eq_zero]; ext
    · exact hz₁.eq_of_src _ _
    · exact hz₁.eq_of_src _ _
    · exact hz₀.eq_of_src _ _
    · exact hz₀.eq_of_src _ _⟩
  let JB := liftToInjObj T (R₁ ⊞ R₀) hRB_inj hRB_ge
  let KJB := (InjectiveObject.ι (Sh T)).mapCochainComplexPlus.obj JB
  have : QuasiIso (φ₁ ≫ augInjRes T I₁) := quasiIso_comp _ _
  let ψ₁ : (plusShift1 T K₁).obj ⟶ R₁ := (φ₁ ≫ augInjRes T I₁)⟦(1 : ℤ)⟧'
  let ψ₀ : K₀.obj ⟶ R₀ := φ₀ ≫ augInjRes T I₀
  have : QuasiIso ψ₁ := inferInstanceAs (QuasiIso ((φ₁ ≫ augInjRes T I₁)⟦(1 : ℤ)⟧'))
  have : QuasiIso ψ₀ := quasiIso_comp _ _
  let ψ : (plusBiprod T (plusShift1 T K₁) K₀).obj ⟶ KJB.obj := biprod.map ψ₁ ψ₀
  have : QuasiIso ψ := by
    rw [quasiIso_iff]; intro p; rw [quasiIsoAt_iff_isIso_homologyMap]
    have : IsIso ((HomologicalComplex.homologyFunctor (Sh T) (.up ℤ) p).map ψ₁) :=
      (quasiIsoAt_iff_isIso_homologyMap ψ₁ p).mp inferInstance
    have : IsIso ((HomologicalComplex.homologyFunctor (Sh T) (.up ℤ) p).map ψ₀) :=
      (quasiIsoAt_iff_isIso_homologyMap ψ₀ p).mp inferInstance
    change IsIso ((HomologicalComplex.homologyFunctor (Sh T) (.up ℤ) p).map (biprod.map ψ₁ ψ₀))
    let Fp := HomologicalComplex.homologyFunctor (Sh T) (.up ℤ) p
    have : PreservesBinaryBiproducts Fp := preservesBinaryBiproducts_of_preservesBinaryProducts Fp
    exact isIso_map_biprodMap Fp ψ₁ ψ₀
  let G := globalSectionsFunctor T
  let Fh := G.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor ModC (.up ℤ) 0
  have : PreservesBinaryBiproducts Fh := preservesBinaryBiproducts_of_preservesBinaryProducts Fh
  let eB : Fh.obj (R₁ ⊞ R₀) ≅ Fh.obj R₁ ⊞ Fh.obj R₀ := Fh.mapBiprod R₁ R₀
  let LN₁ := (G.mapHomologicalComplex (.up ℕ)).obj I₁.cocomplex
  let eShift : (G.mapHomologicalComplex (.up ℤ)).obj R₁ ≅
      ((G.mapHomologicalComplex (.up ℤ)).obj (injResComplex T I₁))⟦(1 : ℤ)⟧ :=
    ((G.mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).app (injResComplex T I₁)
  let eR₁ : Fh.obj R₁ ≅ LN₁.homology 1 :=
    ((HomologicalComplex.homologyFunctor ModC (.up ℤ) 0).mapIso eShift).trans
      ((((HomologicalComplex.homologyFunctor ModC (.up ℤ) 0).shiftIso (1 : ℤ) 0 1
          (by omega)).app ((G.mapHomologicalComplex (.up ℤ)).obj (injResComplex T I₁))).trans
        (((HomologicalComplex.homologyFunctor ModC (.up ℤ) 1).mapIso
          (mapExtendNatIso T I₁.cocomplex)).trans
          (LN₁.extendHomologyIso ComplexShape.embeddingUpNat (j := 1) (j' := 1) rfl)))
  let J₀ := liftToInjObj T R₀ (injective_injResComplex T I₀) (isStrictlyGE_injResComplex T I₀)
  let eR₀ : Fh.obj R₀ ≅ G.obj F₀ :=
    (evalInjPlus T J₀ 0).symm.trans
      ((@hyperIsoOfQuasiIso T (plusSingle T F₀ 0)
        ((InjectiveObject.ι (Sh T)).mapCochainComplexPlus.obj J₀)
        (augInjRes T I₀) (quasiIso_augInjRes T I₀) 0).symm.trans (hyperSingleZeroIso T F₀))
  exact (hyperIsoOfQuasiIso T (K₁ := plusBiprod T (plusShift1 T K₁) K₀) (K₂ := KJB) ψ 0).trans
    ((evalInjPlus T JB 0).trans (eB.trans (biprod.mapIso eR₁ eR₀)))

private lemma isPullback_of_shortExact_kernel {C : Type*} [Category* C] [Abelian C]
    {A B E I0 I1 : C} {f : A ⟶ B} {g : B ⟶ E} {j : A ⟶ I0} {d0 : I0 ⟶ I1}
    {u : B ⟶ I0} {v : E ⟶ I1}
    (w : f ≫ g = 0) (wj : j ≫ d0 = 0)
    (kerF : IsLimit (KernelFork.ofι f w)) [Epi g]
    (kerJ : IsLimit (KernelFork.ofι j wj))
    (hfu : f ≫ u = j) (hgv : g ≫ v = u ≫ d0) :
    IsPullback g u v d0 := by
  have : Mono j := mono_of_isLimit_fork kerJ
  have huniq : ∀ {Z : C} (m₁ m₂ : Z ⟶ B), m₁ ≫ g = m₂ ≫ g → m₁ ≫ u = m₂ ≫ u → m₁ = m₂ := by
    intro Z m₁ m₂ h1 h2
    have hsub : (m₁ - m₂) ≫ g = 0 := by rw [Preadditive.sub_comp, sub_eq_zero]; exact h1
    let t : Z ⟶ A := kerF.lift (KernelFork.ofι (m₁ - m₂) hsub)
    have htf : t ≫ f = m₁ - m₂ := kerF.fac (KernelFork.ofι (m₁ - m₂) hsub) .zero
    have ht0 : t = 0 := by
      rw [← cancel_mono j, zero_comp, ← hfu, ← Category.assoc, htf,
        Preadditive.sub_comp, sub_eq_zero]; exact h2
    rw [ht0, zero_comp] at htf; exact sub_eq_zero.mp htf.symm
  have hlift : ∀ s : PullbackCone v d0, ∃ l : s.pt ⟶ B, l ≫ g = s.fst ∧ l ≫ u = s.snd := by
    intro s
    let p1 : pullback s.fst g ⟶ s.pt := pullback.fst s.fst g
    let p2 : pullback s.fst g ⟶ B := pullback.snd s.fst g
    have : Epi p1 := Abelian.epi_pullback_of_epi_g s.fst g
    have hδ : (p1 ≫ s.snd - p2 ≫ u) ≫ d0 = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, ← s.condition, ← Category.assoc,
        pullback.condition, Category.assoc, hgv, Category.assoc, sub_self]
    let k : pullback s.fst g ⟶ A := kerJ.lift (KernelFork.ofι _ hδ)
    have hkj : k ≫ j = p1 ≫ s.snd - p2 ≫ u := kerJ.fac (KernelFork.ofι _ hδ) .zero
    let θ : pullback s.fst g ⟶ B := p2 + k ≫ f
    have hθg : θ ≫ g = p1 ≫ s.fst := by
      rw [Preadditive.add_comp, Category.assoc, w, comp_zero, add_zero]
      exact pullback.condition.symm
    have hθu : θ ≫ u = p1 ≫ s.snd := by
      rw [Preadditive.add_comp, Category.assoc, hfu, hkj, add_sub_cancel]
    have hkerp1 : kernel.ι p1 ≫ θ = 0 :=
      huniq (kernel.ι p1 ≫ θ) 0
        (by rw [Category.assoc, hθg, ← Category.assoc, kernel.condition, zero_comp, zero_comp])
        (by rw [Category.assoc, hθu, ← Category.assoc, kernel.condition, zero_comp, zero_comp])
    let hcok := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel p1)
    let l : s.pt ⟶ B := hcok.desc (CokernelCofork.ofπ θ hkerp1)
    have hpl : p1 ≫ l = θ := hcok.fac (CokernelCofork.ofπ θ hkerp1) .one
    exact ⟨l, by rw [← cancel_epi p1, ← Category.assoc, hpl, hθg],
      by rw [← cancel_epi p1, ← Category.assoc, hpl, hθu]⟩
  exact ⟨⟨hgv⟩, ⟨PullbackCone.IsLimit.mk hgv
    (fun s => (hlift s).choose) (fun s => (hlift s).choose_spec.1)
    (fun s => (hlift s).choose_spec.2)
    (fun s m h1 h2 =>
      huniq m _ (h1.trans (hlift s).choose_spec.1.symm)
        (h2.trans (hlift s).choose_spec.2.symm))⟩⟩

/-- Connecting-map nonvanishing for a short exact sequence `0 ⟶ A ⟶ B ⟶ E ⟶ 0`. -/
lemma h1_not_isZero_of_shortExact {C : Type*} [Category* C] [Abelian C]
    (G : C ⥤ ModC) [G.Additive] [PreservesFiniteLimits G]
    {A B E : C} {f : A ⟶ B} {g : B ⟶ E}
    (w : f ≫ g = 0) (hs : (ShortComplex.mk f g w).ShortExact)
    (hB : IsZero (G.obj B)) (hE : ¬ IsZero (G.obj E))
    (I : InjectiveResolution A) :
    ¬ IsZero (((G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology 1) := by
  have : Mono f := hs.mono_f
  have : Epi g := hs.epi_g
  have : Injective (I.cocomplex.X 0) := I.injective 0
  let j : A ⟶ I.cocomplex.X 0 := I.ι.f 0
  have hjd0 : j ≫ I.cocomplex.d 0 1 = 0 := InjectiveResolution.ι_f_zero_comp_complex_d I
  let kerJ : IsLimit (KernelFork.ofι j hjd0) := InjectiveResolution.isLimitKernelFork I
  let d0 : I.cocomplex.X 0 ⟶ I.cocomplex.X 1 := I.cocomplex.d 0 1
  let d1 : I.cocomplex.X 1 ⟶ I.cocomplex.X 2 := I.cocomplex.d 1 2
  let u : B ⟶ I.cocomplex.X 0 := Injective.factorThru j f
  have hfu : f ≫ u = j := Injective.comp_factorThru j f
  have hfud : f ≫ (u ≫ d0) = 0 := by rw [← Category.assoc, hfu, hjd0]
  let cokerF := hs.gIsCokernel
  let v : E ⟶ I.cocomplex.X 1 := cokerF.desc (CokernelCofork.ofπ (u ≫ d0) hfud)
  have hgv : g ≫ v = u ≫ d0 := cokerF.fac (CokernelCofork.ofπ (u ≫ d0) hfud) .one
  have hvd1 : v ≫ d1 = 0 := by
    rw [← cancel_epi g, comp_zero, ← Category.assoc, hgv, Category.assoc,
      I.cocomplex.d_comp_d' 0 1 2 rfl rfl, comp_zero]
  have hne : ∃ e : G.obj E, e ≠ 0 := by
    by_contra hall; refine hE ?_
    rw [IsZero.iff_id_eq_zero]; ext x
    exact Classical.not_not.mp fun hx => hall ⟨x, hx⟩
  obtain ⟨e, he⟩ := hne
  have hpb : IsPullback g u v d0 :=
    isPullback_of_shortExact_kernel w hjd0 hs.fIsKernel kerJ hfu hgv
  have hpbG : IsPullback (G.map g) (G.map u) (G.map v) (G.map d0) :=
    Functor.map_isPullback G hpb
  intro hz
  let L := (G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  have hex : (L.sc 1).Exact := (L.sc 1).exact_iff_isZero_homology.mpr hz
  have hex' : (L.sc' 0 1 2).Exact :=
    ShortComplex.exact_of_iso (L.isoSc' 0 1 2 (by simp) (by simp)) hex
  rw [ShortComplex.moduleCat_exact_iff] at hex'
  have hker : (G.map d1).hom ((G.map v).hom e) = 0 := by
    change (G.map v ≫ G.map d1).hom e = 0
    rw [← G.map_comp, hvd1, G.map_zero]; rfl
  obtain ⟨w0, hw0⟩ := hex' ((G.map v).hom e) hker
  let oneC : ModC := ModuleCat.of ℂ ℂ
  let α : oneC ⟶ G.obj E := ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ (G.obj E) e)
  let β : oneC ⟶ G.obj (I.cocomplex.X 0) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ (G.obj (I.cocomplex.X 0)) w0)
  have hcomm : α ≫ G.map v = β ≫ G.map d0 :=
    ModuleCat.hom_ext (LinearMap.ext_ring (by
      change (G.map v).hom ((1 : ℂ) • e) = (G.map d0).hom ((1 : ℂ) • w0)
      rw [one_smul, one_smul]; exact hw0.symm))
  let γ : oneC ⟶ G.obj B := hpbG.lift α β hcomm
  have hγ : γ ≫ G.map g = α := hpbG.lift_fst α β hcomm
  rw [hB.eq_of_tgt γ 0, zero_comp] at hγ
  have he0 : α.hom 1 = 0 := by rw [← hγ]; rfl
  change (1 : ℂ) • e = 0 at he0; rw [one_smul] at he0; exact he he0

/-- No isomorphism `A ≅ V ⊞ B` in `ModuleCat ℂ` when `A ≅ ℂ`, `B ≅ ℂ`, and `¬ IsZero V`. -/
lemma not_iso_biprod_of_one_dim {A B V : ModC}
    (eA : A ≅ ModuleCat.of ℂ ℂ) (eB : B ≅ ModuleCat.of ℂ ℂ) (hV : ¬ IsZero V) :
    ¬ Nonempty (A ≅ V ⊞ B) := by
  rintro ⟨e⟩
  have hne : ∃ v : V, v ≠ 0 := by
    by_contra hall; apply hV
    rw [IsZero.iff_id_eq_zero]; ext x
    exact Classical.not_not.mp fun hx => hall ⟨x, hx⟩
  obtain ⟨v, hv⟩ := hne
  let C1 : ModC := ModuleCat.of ℂ ℂ
  let VB : ModC := V ⊞ C1
  let φ : VB ≅ C1 := (biprod.mapIso (Iso.refl V) eB.symm).trans (e.symm.trans eA)
  let inlV : V ⟶ VB := biprod.inl
  let inrC : C1 ⟶ VB := biprod.inr
  let fstV : VB ⟶ V := biprod.fst
  let sndC : VB ⟶ C1 := biprod.snd
  let x : VB := inlV.hom v
  let y : VB := inrC.hom (1 : ℂ)
  have hrel : φ.hom.hom y • φ.hom.hom x + (-φ.hom.hom x) • φ.hom.hom y = 0 := by
    change φ.hom.hom y * φ.hom.hom x + -φ.hom.hom x * φ.hom.hom y = 0; ring
  have hinj : φ.hom.hom y • x + (-φ.hom.hom x) • y = 0 := by
    apply (ModuleCat.mono_iff_injective φ.hom).mp inferInstance
    rw [map_add, map_smul, map_smul, map_zero]; exact hrel
  have hfst : φ.hom.hom y • v = 0 := by
    have h0 := congrArg fstV.hom hinj
    rw [map_add, map_smul, map_smul, map_zero] at h0
    have h1 : fstV.hom x = v := by change (inlV ≫ fstV).hom v = v; simp [inlV, fstV]
    have h2 : fstV.hom y = 0 := by change (inrC ≫ fstV).hom (1 : ℂ) = 0; simp [inrC, fstV]
    simpa [h1, h2] using h0
  have hfy : φ.hom.hom y = 0 := (smul_eq_zero.mp hfst).resolve_right hv
  have hy0 : y = 0 := (ModuleCat.mono_iff_injective φ.hom).mp inferInstance
    (by rw [map_zero]; exact hfy)
  have h10 : (1 : ℂ) = 0 := by
    have h0 := congrArg sndC.hom hy0
    rw [map_zero] at h0
    have h2 : sndC.hom y = (1 : ℂ) := by change (inrC ≫ sndC).hom (1 : ℂ) = 1; simp [inrC, sndC]
    rwa [h2] at h0
  exact one_ne_zero h10

end DerivedEngine

/-! ### 1. Local exactness criteria for sheaves of `ℂ`-vector spaces -/

section LocalSheafExact

variable {T : TopCat.{0}}

lemma sheaf_mono_of_injective {A B : Sh T} (f : A ⟶ B)
    (hinj : ∀ U : Opens T, Function.Injective (f.hom.app (Opposite.op U)).hom) :
    Mono f :=
  ⟨fun {Z} α₁ α₂ h => Sheaf.hom_ext <| NatTrans.ext <| funext fun U =>
    ModuleCat.hom_ext <| LinearMap.ext fun z =>
      hinj U.unop <| by
        have := congrArg (fun θ : Z ⟶ B => (θ.hom.app U).hom z) h
        exact this⟩

lemma sheaf_section_eq_of_local {Z : Sh T} {U : Opens T} (s₁ s₂ : Z.obj.obj (Opposite.op U))
    (hloc : ∀ x : U, ∃ (V : Opens T) (_ : x.1 ∈ V) (hVU : V ≤ U),
      (Z.obj.map (homOfLE hVU).op).hom s₁ = (Z.obj.map (homOfLE hVU).op).hom s₂) :
    s₁ = s₂ := by
  choose V hxV hVU heq using hloc
  have hsup : (⨆ x : U, V x) = U :=
    le_antisymm (iSup_le hVU) (fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩)
  have hug := ((TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mp
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget ModC) Z.obj).mp Z.property))
  let sf : ∀ x : U, Z.obj.obj (Opposite.op (V x)) :=
    fun x => (Z.obj.map (homOfLE (hVU x)).op).hom s₁
  have hcomp : TopCat.Presheaf.IsCompatible (Z.obj ⋙ forget ModC) V sf := by
    intro x y
    change (Z.obj.map (homOfLE inf_le_left).op).hom (sf x) =
      (Z.obj.map (homOfLE inf_le_right).op).hom (sf y)
    simp only [sf, ← ModuleCat.comp_apply, ← Z.obj.map_comp]
    rfl
  obtain ⟨_, _, huniq⟩ := hug V sf hcomp
  let r : Z.obj.obj (Opposite.op U) → Z.obj.obj (Opposite.op (⨆ x : U, V x)) :=
    (Z.obj.map (homOfLE hsup.le).op).hom
  have hr1 : r s₁ = r s₂ := by
    have h1 : ∀ x : U, (Z.obj.map (homOfLE (le_iSup V x)).op).hom (r s₁) = sf x := fun x => by
      simp only [r, sf, ← ModuleCat.comp_apply, ← Z.obj.map_comp]; rfl
    have h2 : ∀ x : U, (Z.obj.map (homOfLE (le_iSup V x)).op).hom (r s₂) = sf x := fun x => by
      have : (Z.obj.map (homOfLE (le_iSup V x)).op).hom (r s₂) =
          (Z.obj.map (homOfLE (hVU x)).op).hom s₂ := by
        simp only [r, ← ModuleCat.comp_apply, ← Z.obj.map_comp]; rfl
      exact this.trans (heq x).symm
    exact (huniq (r s₁) h1).trans (huniq (r s₂) h2).symm
  have hback : ∀ t : Z.obj.obj (Opposite.op U),
      (Z.obj.map (homOfLE hsup.ge).op).hom (r t) = t := fun t => by
    simp only [r, ← ModuleCat.comp_apply, ← Z.obj.map_comp, ← op_comp, homOfLE_comp,
      homOfLE_refl, op_id, Z.obj.map_id, ModuleCat.id_apply]
  rw [← hback s₁, ← hback s₂, hr1]

lemma sheaf_epi_of_locally_surjective {B C : Sh T} (g : B ⟶ C)
    (hsurj : ∀ (U : Opens T) (c : C.obj.obj (Opposite.op U)) (x : U),
      ∃ (V : Opens T) (_ : x.1 ∈ V) (hVU : V ≤ U) (b : B.obj.obj (Opposite.op V)),
        (g.hom.app (Opposite.op V)).hom b = (C.obj.map (homOfLE hVU).op).hom c) :
    Epi g := by
  refine ⟨fun {Z} β₁ β₂ h => Sheaf.hom_ext <| NatTrans.ext <| funext fun U =>
    ModuleCat.hom_ext <| LinearMap.ext fun c => sheaf_section_eq_of_local _ _ fun x => ?_⟩
  obtain ⟨V, hxV, hVU, b, hb⟩ := hsurj U.unop c x
  refine ⟨V, hxV, hVU, ?_⟩
  have nat1 := congrArg (fun φ => φ.hom c) (β₁.hom.naturality (homOfLE hVU).op)
  have nat2 := congrArg (fun φ => φ.hom c) (β₂.hom.naturality (homOfLE hVU).op)
  dsimp at nat1 nat2
  rw [← nat1, ← nat2, ← hb]
  exact congrArg (fun θ : B ⟶ Z => (θ.hom.app (Opposite.op V)).hom b) h

private noncomputable def kerPresheaf {B C : Sh T} (g : B ⟶ C) : TopCat.Presheaf ModC T where
  obj U := ModuleCat.of ℂ (LinearMap.ker (g.hom.app U).hom)
  map {U V} i := ModuleCat.ofHom
    { toFun := fun b => ⟨(B.obj.map i).hom b.1, by
        change (B.obj.map i ≫ g.hom.app V).hom b.1 = 0
        rw [g.hom.naturality i]
        change (C.obj.map i).hom ((g.hom.app U).hom b.1) = 0
        rw [b.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  map_id U := ModuleCat.hom_ext <| LinearMap.ext fun b =>
    Subtype.ext (congrArg (fun φ => φ.hom b.1) (B.obj.map_id U))
  map_comp i j := ModuleCat.hom_ext <| LinearMap.ext fun b =>
    Subtype.ext (congrArg (fun φ => φ.hom b.1) (B.obj.map_comp i j))

lemma sheaf_exact_of_locally_exact {A B C : Sh T} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
    (hex : ∀ (U : Opens T) (b : B.obj.obj (Opposite.op U)),
      (g.hom.app (Opposite.op U)).hom b = 0 → ∀ x : U,
      ∃ (V : Opens T) (_ : x.1 ∈ V) (hVU : V ≤ U) (a : A.obj.obj (Opposite.op V)),
        (f.hom.app (Opposite.op V)).hom a = (B.obj.map (homOfLE hVU).op).hom b) :
    (ShortComplex.mk f g w).Exact := by
  let S := ShortComplex.mk f g w
  rw [S.exact_iff_epi_toCycles]
  let K : Sh T :=
    { obj := kerPresheaf g
      property :=
        (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget ModC) (kerPresheaf g)).mpr <|
          (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mpr fun ι U sf hsf => by
            have hugB := ((TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mp
              ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget ModC) B.obj).mp B.property))
            have hcompB : TopCat.Presheaf.IsCompatible (B.obj ⋙ forget ModC) U
                (fun i => (sf i).1) := fun i j => congrArg Subtype.val (hsf i j)
            obtain ⟨b, hb, huniqB⟩ := hugB U (fun i => (sf i).1) hcompB
            have hgb : (g.hom.app (Opposite.op (⨆ i, U i))).hom b = 0 := by
              refine sheaf_section_eq_of_local _ _ fun x => ?_
              obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp x.2
              refine ⟨U i, hxi, le_iSup U i, ?_⟩
              rw [map_zero]
              change (g.hom.app _ ≫ C.obj.map (homOfLE (le_iSup U i)).op).hom b = 0
              rw [← g.hom.naturality]
              change (g.hom.app (Opposite.op (U i))).hom
                ((B.obj.map (homOfLE (le_iSup U i)).op).hom b) = 0
              rw [show (B.obj.map (homOfLE (le_iSup U i)).op).hom b = (sf i).1 from hb i]
              exact (sf i).2
            exact ⟨⟨b, hgb⟩, fun i => Subtype.ext (hb i),
              fun t ht => Subtype.ext (huniqB t.1 fun i => congrArg Subtype.val (ht i))⟩ }
  let kι : K ⟶ B :=
    { hom := { app := fun U => ModuleCat.ofHom (Submodule.subtype _)
               naturality := fun _ _ _ => rfl } }
  have hkιg : kι ≫ g = 0 := Sheaf.hom_ext <| NatTrans.ext <| funext fun U =>
    ModuleCat.hom_ext <| LinearMap.ext fun b => b.2
  let hkLim : IsLimit (KernelFork.ofι kι hkιg) :=
    KernelFork.IsLimit.ofι _ _
      (fun {Z} m hm =>
        { hom :=
            { app := fun U => ModuleCat.ofHom
                { toFun := fun z => ⟨(m.hom.app U).hom z,
                    congrArg (fun θ : Z ⟶ C => (θ.hom.app U).hom z) hm⟩
                  map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
                  map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
              naturality := fun U V i => ModuleCat.hom_ext <| LinearMap.ext fun z =>
                Subtype.ext (congrArg (fun φ => φ.hom z) (m.hom.naturality i)) } })
      (fun _ _ => rfl)
      (fun {Z} _ _ l hl => Sheaf.hom_ext <| NatTrans.ext <| funext fun U =>
        ModuleCat.hom_ext <| LinearMap.ext fun z =>
          Subtype.ext (congrArg (fun θ : Z ⟶ B => (θ.hom.app U).hom z) hl))
  let toK : A ⟶ K := hkLim.lift (KernelFork.ofι f w)
  have htoK_fac : toK ≫ kι = f := hkLim.fac (KernelFork.ofι f w) .zero
  have htoK_epi : Epi toK := sheaf_epi_of_locally_surjective toK fun U b x => by
    obtain ⟨V, hxV, hVU, a, ha⟩ := hex U b.1 b.2 x
    refine ⟨V, hxV, hVU, a, Subtype.ext ?_⟩
    exact (congrArg (fun θ : A ⟶ B => (θ.hom.app (Opposite.op V)).hom a) htoK_fac).trans ha
  let eKC : K ≅ S.cycles := IsLimit.conePointUniqueUpToIso hkLim S.cyclesIsKernel
  have hfac : toK ≫ eKC.hom = S.toCycles := by
    rw [← cancel_mono S.iCycles, Category.assoc, S.toCycles_i]
    have he : eKC.hom ≫ S.iCycles = kι :=
      IsLimit.conePointUniqueUpToIso_hom_comp hkLim S.cyclesIsKernel .zero
    rw [he, htoK_fac]
  rw [← hfac]; exact epi_comp toK eKC.hom

/-- Quasi-isomorphism criterion for a 3-term cochain complex in degrees `-2, -1, 0` augmented to
a single sheaf `Q` in degree `0`. -/
lemma quasiIso_three_term_resolution (K : CochainComplex (Sh T) ℤ) (Q : Sh T)
    (ε : K.X 0 ⟶ Q) (hε : K.d (-1) 0 ≫ ε = 0)
    (hz : ∀ p : ℤ, p ≠ -2 → p ≠ -1 → p ≠ 0 → IsZero (K.X p))
    (hm2 : Mono (K.d (-2) (-1)))
    (hex1 : (ShortComplex.mk (K.d (-2) (-1)) (K.d (-1) 0) (K.d_comp_d (-2) (-1) 0)).Exact)
    (hex0 : (ShortComplex.mk (K.d (-1) 0) ε hε).Exact)
    (hepi : Epi ε) :
    QuasiIso (HomologicalComplex.mkHomToSingle ε (by
      intro p hp
      by_cases h1 : p = -1
      · subst h1; exact hε
      · rw [K.shape p 0 (by change ¬ p + 1 = 0; omega), zero_comp]) :
      K ⟶ (CochainComplex.singleFunctor (Sh T) 0).obj Q) := by
  have hε' : ∀ (p : ℤ), (ComplexShape.up ℤ).Rel p 0 → K.d p 0 ≫ ε = 0 := by
    intro p _
    by_cases h1 : p = -1
    · subst h1; exact hε
    · rw [K.shape p 0 (by change ¬ p + 1 = 0; omega), zero_comp]
  let φ : K ⟶ (CochainComplex.singleFunctor (Sh T) 0).obj Q :=
    HomologicalComplex.mkHomToSingle ε hε'
  rw [quasiIso_iff]
  intro p
  by_cases hp0 : p = 0
  · subst hp0
    have : Epi (ShortComplex.mk (K.d (-1) 0) ε hε).g := hepi
    let hs : IsColimit (CokernelCofork.ofπ ε hε) := hex0.gIsCokernel
    rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp),
      ShortComplex.quasiIso_iff]
    let S1 := K.sc' (-1) 0 1
    let S2 := ((CochainComplex.singleFunctor (Sh T) 0).obj Q).sc' (-1) 0 1
    let ψ : S1 ⟶ S2 := (HomologicalComplex.shortComplexFunctor' (Sh T) (.up ℤ) (-1) 0 1).map φ
    have h1g : S1.g = 0 := (hz 1 (by omega) (by omega) (by omega)).eq_of_tgt _ _
    have h2f : S2.f = 0 :=
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Q (-1) (by omega)).eq_of_src _ _
    have h2g : S2.g = 0 :=
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Q 1 (by omega)).eq_of_tgt _ _
    have : IsIso S1.homologyι := S1.isIso_homologyι h1g
    have : IsIso S2.homologyι := S2.isIso_homologyι h2g
    let eQ : S2.X₂ ≅ Q := HomologicalComplex.singleObjXSelf (.up ℤ) 0 Q
    have hψ2 : ψ.τ₂ ≫ eQ.hom = ε :=
      (congrArg (· ≫ eQ.hom) (HomologicalComplex.mkHomToSingle_f ε hε')).trans
        ((Category.assoc ε eQ.inv eQ.hom).trans
          ((congrArg (ε ≫ ·) eQ.inv_hom_id).trans (Category.comp_id ε)))
    let hcok2 :
        IsColimit (CokernelCofork.ofπ (𝟙 S2.X₂) (by rw [h2f, zero_comp] : S2.f ≫ 𝟙 _ = 0)) :=
      CokernelCofork.IsColimit.ofπ _ _ (fun x _ => x) (fun _ _ => Category.id_comp _)
        (fun _ _ _ hm => (Category.id_comp _).symm.trans hm)
    let eOp1 : S1.opcycles ≅ Q := IsColimit.coconePointUniqueUpToIso S1.opcyclesIsCokernel hs
    let eOp2 : S2.opcycles ≅ S2.X₂ :=
      IsColimit.coconePointUniqueUpToIso S2.opcyclesIsCokernel hcok2
    have hop : ShortComplex.opcyclesMap ψ ≫ eOp2.hom ≫ eQ.hom = eOp1.hom := by
      have he2 : S2.pOpcycles ≫ eOp2.hom = 𝟙 S2.X₂ :=
        IsColimit.comp_coconePointUniqueUpToIso_hom S2.opcyclesIsCokernel hcok2 .one
      have he1 : S1.pOpcycles ≫ eOp1.hom = ε :=
        IsColimit.comp_coconePointUniqueUpToIso_hom S1.opcyclesIsCokernel hs .one
      rw [← cancel_epi S1.pOpcycles, ShortComplex.p_opcyclesMap_assoc,
        reassoc_of% he2, hψ2, he1]
    have : IsIso (ShortComplex.opcyclesMap ψ) := by
      have : ShortComplex.opcyclesMap ψ = eOp1.hom ≫ eQ.inv ≫ eOp2.inv := by
        rw [← hop]; simp [Category.assoc]
      rw [this]; infer_instance
    have hcomm := ShortComplex.homologyι_naturality ψ
    have hhm : ShortComplex.homologyMap ψ =
        S1.homologyι ≫ ShortComplex.opcyclesMap ψ ≫ inv S2.homologyι := by
      rw [← Category.assoc, ← hcomm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    change IsIso (ShortComplex.homologyMap ψ)
    rw [hhm]; infer_instance
  · have hKex : K.ExactAt p := by
      by_cases hm1 : p = -1
      · subst hm1
        rw [HomologicalComplex.exactAt_iff' K (-2) (-1) 0 (by simp) (by simp)]
        exact hex1
      · by_cases hm2p : p = -2
        · subst hm2p
          rw [HomologicalComplex.exactAt_iff' K (-3) (-2) (-1) (by simp) (by simp)]
          have hz3 : (K.sc' (-3) (-2) (-1)).f = 0 :=
            (hz (-3) (by omega) (by omega) (by omega)).eq_of_src _ _
          exact ((K.sc' (-3) (-2) (-1)).exact_iff_mono hz3).mpr hm2
        · exact ShortComplex.exact_of_isZero_X₂ _ (hz p hm2p hm1 hp0)
    have hSex : ((CochainComplex.singleFunctor (Sh T) 0).obj Q).ExactAt p :=
      ShortComplex.exact_of_isZero_X₂ _
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Q p hp0)
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ⟨⟨0, hKex.isZero_homology.eq_of_src _ _, hSex.isZero_homology.eq_of_src _ _⟩⟩

end LocalSheafExact

/-! ### 2. Counterexample polynomials `f = (x₂, x₃, x₀x₂ + x₁x₃)` and Koszul splitting -/

def dEx : Fin 3 → ℕ := ![1, 1, 2]

noncomputable def fEx : Fin 3 → CoordRing 3 :=
  ![MvPolynomial.X 2, MvPolynomial.X 3,
    MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3]

lemma hdEx : ∀ j : Fin 3, 0 < dEx j := by
  intro j; fin_cases j <;> norm_num [dEx]

lemma hfEx : ∀ j : Fin 3, (fEx j).IsHomogeneous (dEx j) := by
  intro j; fin_cases j
  · exact MvPolynomial.isHomogeneous_X ℂ 2
  · exact MvPolynomial.isHomogeneous_X ℂ 3
  · change (MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.X 1 * MvPolynomial.X 3 : CoordRing 3).IsHomogeneous (1 + 1)
    exact ((MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 2)).add
      ((MvPolynomial.isHomogeneous_X ℂ 1).mul (MvPolynomial.isHomogeneous_X ℂ 3))

private lemma not_dvd_of_eval_zero_one {p q : CoordRing 3} (v : Fin 4 → ℂ)
    (hp : MvPolynomial.eval v p = 0) (hq : MvPolynomial.eval v q ≠ 0) : ¬ (p ∣ q) := by
  rintro ⟨r, rfl⟩; apply hq; simp [map_mul, hp]

lemma hf0Ex : ∀ j : Fin 3, fEx j ≠ 0 := by
  intro j; fin_cases j
  · intro h
    have := congrArg (MvPolynomial.eval (![0, 0, 1, 0] : Fin 4 → ℂ)) h
    simp [fEx] at this
  · intro h
    have := congrArg (MvPolynomial.eval (![0, 0, 0, 1] : Fin 4 → ℂ)) h
    simp [fEx] at this
  · intro h
    have := congrArg (MvPolynomial.eval (![1, 0, 1, 0] : Fin 4 → ℂ)) h
    simp [fEx] at this

lemma irreducible_X_coord {n : ℕ} (i : Fin (n + 1)) :
    Irreducible (MvPolynomial.X i : CoordRing n) := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · obtain ⟨u, hu⟩ := hu
    have h1 := congrArg MvPolynomial.totalDegree hu.symm
    have h2 := congrArg MvPolynomial.totalDegree u.val_inv
    have h0 : u.val ≠ 0 := u.ne_zero
    have h0' : u.inv ≠ 0 := u⁻¹.ne_zero
    rw [MvPolynomial.totalDegree_mul_of_isDomain h0 h0', MvPolynomial.totalDegree_one] at h2
    rw [MvPolynomial.totalDegree_X] at h1
    omega
  · have ha : a ≠ 0 := fun h => MvPolynomial.X_ne_zero i (by rw [hab, h, zero_mul])
    have hb : b ≠ 0 := fun h => MvPolynomial.X_ne_zero i (by rw [hab, h, mul_zero])
    have hd := congrArg MvPolynomial.totalDegree hab
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_mul_of_isDomain ha hb] at hd
    have uof : ∀ q : CoordRing n, q ≠ 0 → q.totalDegree = 0 → IsUnit q := fun q hq hqd => by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hqd]
      have hc : MvPolynomial.coeff 0 q ≠ 0 := fun h =>
        hq ((MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hqd).trans (by rw [h, map_zero]))
      exact (IsUnit.mk0 _ hc).map MvPolynomial.C
    rcases (show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega) with ha0 | hb0
    · exact Or.inl (uof a ha ha0)
    · exact Or.inr (uof b hb hb0)

lemma hcopEx : Pairwise fun a b : Fin 3 => IsRelPrime (fEx a) (fEx b) := by
  have hi2 : Irreducible (MvPolynomial.X 2 : CoordRing 3) := irreducible_X_coord 2
  have hi3 : Irreducible (MvPolynomial.X 3 : CoordRing 3) := irreducible_X_coord 3
  have h01 : IsRelPrime (fEx 0) (fEx 1) :=
    hi2.isRelPrime_iff_not_dvd.mpr <|
      not_dvd_of_eval_zero_one ![0, 0, 0, 1] (by dsimp [fEx]; simp) (by dsimp [fEx]; simp)
  have h02 : IsRelPrime (fEx 0) (fEx 2) :=
    hi2.isRelPrime_iff_not_dvd.mpr <|
      not_dvd_of_eval_zero_one ![0, 1, 0, 1] (by dsimp [fEx]; simp) (by dsimp [fEx]; simp)
  have h12 : IsRelPrime (fEx 1) (fEx 2) :=
    hi3.isRelPrime_iff_not_dvd.mpr <|
      not_dvd_of_eval_zero_one ![1, 0, 1, 0] (by dsimp [fEx]; simp) (by dsimp [fEx]; simp)
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · exact h01
  · exact h02
  · exact h01.symm
  · exact (hab rfl).elim
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact (hab rfl).elim

/-- Sheaf `𝒪_{ℙⁿ}(-e)` packaged directly as a `Sh (projSpace n)`. -/
noncomputable def oTwist (n e : ℕ) : Sh (projSpace n) where
  obj :=
    { obj := fun U => ModuleCat.of ℂ (twistSubmodule n e U.unop)
      map := fun i => ModuleCat.ofHom (twistRes n e (leOfHom i.unop))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  property :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget ModC) _).mpr <|
      (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mpr fun ι U s hs => by
        let idx : (⨆ i, U i : Opens (projSpace n)) → ι :=
          fun x => Classical.choose (Opens.mem_iSup.mp x.2)
        have hidx : ∀ x : (⨆ i, U i : Opens (projSpace n)), x.1 ∈ U (idx x) :=
          fun x => Classical.choose_spec (Opens.mem_iSup.mp x.2)
        let glued : ∀ x : (⨆ i, U i : Opens (projSpace n)), StalkLoc n x.1 :=
          fun x => (s (idx x)).1 ⟨x.1, hidx x⟩
        have hagree : ∀ (i : ι) (x : U i),
            glued ⟨x.1, Opens.mem_iSup.mpr ⟨i, x.2⟩⟩ = (s i).1 x := fun i x => by
          let x' : (⨆ j, U j : Opens (projSpace n)) := ⟨x.1, Opens.mem_iSup.mpr ⟨i, x.2⟩⟩
          exact congrFun (congrArg Subtype.val (hs (idx x') i)) ⟨x.1, ⟨hidx x', x.2⟩⟩
        have hmem : IsTwistedSection n e glued := fun x => by
          obtain ⟨V, hxV, hVU, r, a, b, ha, hb, hV⟩ := (s (idx x)).2 ⟨x.1, hidx x⟩
          refine ⟨V, hxV, hVU.trans (le_iSup U (idx x)), r, a, b, ha, hb, fun y => ?_⟩
          obtain ⟨hy, eqy⟩ := hV y
          exact ⟨hy, (hagree (idx x) ⟨y.1, hVU y.2⟩).trans eqy⟩
        refine ⟨⟨glued, hmem⟩, fun i => Subtype.ext (funext (hagree i)), fun t ht =>
          Subtype.ext (funext fun x => ?_)⟩
        exact (congrFun (congrArg Subtype.val (ht (idx x))) ⟨x.1, hidx x⟩).trans
          (hagree (idx x) ⟨x.1, hidx x⟩).symm

noncomputable def oMul (n : ℕ) {e e' d : ℕ} (he : e' = e + d) (g : CoordRing n)
    (hg : g.IsHomogeneous d) : oTwist n e' ⟶ oTwist n e where
  hom :=
    { app := fun U => ModuleCat.ofHom (twistMulLin n he g hg U.unop)
      naturality := fun _ _ _ => rfl }

/-- The 2-variable twisted Koszul complex `0 → 𝒪(-e-2) → 𝒪(-e-1)² → 𝒪(-e) → 0` of `(x₂, x₃)` on
`ℙ³_ℂ` in cohomological degrees `-2, -1, 0`. -/
noncomputable def K2Obj (e : ℕ) (p : ℤ) : Sh (projSpace 3) :=
  if p = 0 then oTwist 3 e
  else if p = -1 then oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1)
  else if p = -2 then oTwist 3 (e + 2)
  else ⊥_ (Sh (projSpace 3))

noncomputable def K2d2 (e : ℕ) : oTwist 3 (e + 2) ⟶ oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1) :=
  biprod.lift
    (-oMul 3 (show e + 2 = (e + 1) + 1 by omega) (MvPolynomial.X 3)
      (MvPolynomial.isHomogeneous_X ℂ 3))
    (oMul 3 (show e + 2 = (e + 1) + 1 by omega) (MvPolynomial.X 2)
      (MvPolynomial.isHomogeneous_X ℂ 2))

noncomputable def K2d1 (e : ℕ) : oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1) ⟶ oTwist 3 e :=
  biprod.desc
    (oMul 3 rfl (MvPolynomial.X 2) (MvPolynomial.isHomogeneous_X ℂ 2))
    (oMul 3 rfl (MvPolynomial.X 3) (MvPolynomial.isHomogeneous_X ℂ 3))

lemma K2d2_comp_K2d1 (e : ℕ) : K2d2 e ≫ K2d1 e = 0 := by
  dsimp [K2d2, K2d1]
  rw [biprod.lift_desc, Preadditive.neg_comp]
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
  apply Subtype.ext; funext x
  let φ := algebraMap (CoordRing 3) (StalkLoc 3 x.1)
  change -(φ (MvPolynomial.X 2) * (φ (MvPolynomial.X 3) * s.1 x)) +
    φ (MvPolynomial.X 3) * (φ (MvPolynomial.X 2) * s.1 x) = 0
  ring

noncomputable def K2 (e : ℕ) : CochainComplex.Plus (Sh (projSpace 3)) where
  obj :=
    { X := K2Obj e
      d := fun p q =>
        if h2 : p = -2 ∧ q = -1 then
          eqToHom (by simp [K2Obj, h2.1]) ≫ K2d2 e ≫ eqToHom (by simp [K2Obj, h2.2])
        else if h1 : p = -1 ∧ q = 0 then
          eqToHom (by simp [K2Obj, h1.1]) ≫ K2d1 e ≫ eqToHom (by simp [K2Obj, h1.2])
        else 0
      shape := fun p q hpq => by
        change ¬ p + 1 = q at hpq
        rw [dif_neg (by omega), dif_neg (by omega)]
      d_comp_d' := fun p q r hpq hqr => by
        change p + 1 = q at hpq; change q + 1 = r at hqr
        by_cases hp : p = -2
        · have hq : q = -1 := by omega
          have hr : r = 0 := by omega
          rw [dif_pos ⟨hp, hq⟩, dif_neg (by omega), dif_pos ⟨hq, hr⟩]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [reassoc_of% (K2d2_comp_K2d1 e), zero_comp, comp_zero]
        · have h1 : ¬ (p = -2 ∧ q = -1) := by omega
          by_cases hq : p = -1
          · have hq0 : q = 0 := by omega
            rw [dif_neg h1, dif_pos ⟨hq, hq0⟩, dif_neg (by omega), dif_neg (by omega), comp_zero]
          · rw [dif_neg h1, dif_neg (by omega), zero_comp] }
  property :=
    ⟨-2, ⟨fun p hp => by
      have h0 : p ≠ 0 := fun h => hp 2 (by change (-2 : ℤ) + (2 : ℕ) = p; omega)
      have h1 : p ≠ -1 := fun h => hp 1 (by change (-2 : ℤ) + (1 : ℕ) = p; omega)
      have h2 : p ≠ -2 := fun h => hp 0 (by change (-2 : ℤ) + (0 : ℕ) = p; omega)
      change IsZero (K2Obj e p)
      dsimp [K2Obj]
      rw [if_neg h0, if_neg h1, if_neg h2]
      exact initialIsInitial.isZero⟩⟩

/-! Explicit isomorphism `koszulComplex 3 dEx fEx hfEx ≅ (K2 2)⟦1⟧ ⊞ K2 0`. -/

private lemma koszulSign_val (I : Finset (Fin 3)) (j : Fin 3) :
    koszulSign I j = (-1 : ℂ) ^ (I.filter (· < j)).card := rfl

private lemma koszulDiff_eval {p q : ℤ} (hpq : p + 1 = q) (U : Opens (projSpace 3))
    (s : ∀ J : KoszulIdx 3 p, twistSubmodule 3 (∑ i ∈ J.1, dEx i) U)
    (I : KoszulIdx 3 q) (x : U) :
    (((koszulDiff 3 dEx fEx hfEx p q).hom.app (Opposite.op U)).hom s I).1 x =
      ∑ j : Fin 3, if hj : j ∉ I.1 then
        koszulSign I.1 j • (algebraMap (CoordRing 3) (StalkLoc 3 x.1) (fEx j) *
          (s ⟨insert j I.1, by
            rw [Finset.card_insert_of_notMem hj]; push_cast; have := I.2; omega⟩).1 x)
      else 0 := by
  have hd : koszulDiff 3 dEx fEx hfEx p q = koszulDiffHom 3 dEx fEx hfEx hpq := dif_pos hpq
  rw [hd]
  change (∑ j : Fin 3, koszulSummandLin 3 dEx fEx hfEx hpq U I j s).1 x = _
  rw [Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∉ I.1
  · simp [koszulSummandLin, hj, twistMulLin]
  · simp [koszulSummandLin, hj]

private noncomputable def idx0 : KoszulIdx 3 0 := ⟨∅, rfl⟩
private noncomputable def idx1_0 : KoszulIdx 3 (-1) := ⟨{0}, rfl⟩
private noncomputable def idx1_1 : KoszulIdx 3 (-1) := ⟨{1}, rfl⟩
private noncomputable def idx1_2 : KoszulIdx 3 (-1) := ⟨{2}, rfl⟩
private noncomputable def idx2_01 : KoszulIdx 3 (-2) := ⟨{0, 1}, rfl⟩
private noncomputable def idx2_02 : KoszulIdx 3 (-2) := ⟨{0, 2}, rfl⟩
private noncomputable def idx2_12 : KoszulIdx 3 (-2) := ⟨{1, 2}, rfl⟩
private noncomputable def idx3_012 : KoszulIdx 3 (-3) := ⟨{0, 1, 2}, rfl⟩

private lemma fin3_ne {a b : Fin 3} (h : a.1 ≠ b.1) : a ≠ b := fun e => h (congrArg Fin.val e)
private lemma ins_0_idx0 : (⟨insert 0 idx0.1, rfl⟩ : KoszulIdx 3 (-1)) = idx1_0 :=
  Subtype.ext (Finset.ext fun k => by fin_cases k <;> simp [idx0, idx1_0])
private lemma ins_0_idx1_1 : (⟨insert 0 idx1_1.1, rfl⟩ : KoszulIdx 3 (-2)) = idx2_01 :=
  Subtype.ext (Finset.ext fun k => by fin_cases k <;> simp [idx1_1, idx2_01])
private lemma ins_0_idx1_2 : (⟨insert 0 idx1_2.1, rfl⟩ : KoszulIdx 3 (-2)) = idx2_02 :=
  Subtype.ext (Finset.ext fun k => by fin_cases k <;> simp [idx1_2, idx2_02])
private lemma ins_0_idx2_12 : (⟨insert 0 idx2_12.1, rfl⟩ : KoszulIdx 3 (-3)) = idx3_012 :=
  Subtype.ext (Finset.ext fun k => by fin_cases k <;> simp [idx2_12, idx3_012])
private lemma ins_1_idx0 : (⟨insert 1 idx0.1, rfl⟩ : KoszulIdx 3 (-1)) = idx1_1 :=
  Subtype.ext (Finset.ext fun k => by fin_cases k <;> simp [idx0, idx1_1])
private lemma ins_1_idx1_0 : (⟨insert 1 idx1_0.1, rfl⟩ : KoszulIdx 3 (-2)) = idx2_01 :=
  Subtype.ext (Finset.ext fun k => by fin_cases k <;> simp [idx1_0, idx2_01])
private lemma ins_1_idx1_2 : (⟨insert 1 idx1_2.1, rfl⟩ : KoszulIdx 3 (-2)) = idx2_12 :=
  Subtype.ext (Finset.ext fun k => by fin_cases k <;> simp [idx1_2, idx2_12])
private lemma ins_1_idx2_02 : (⟨insert 1 idx2_02.1, rfl⟩ : KoszulIdx 3 (-3)) = idx3_012 :=
  Subtype.ext (Finset.ext fun k => by fin_cases k <;> simp [idx2_02, idx3_012])
private lemma ins_2_idx0 : (⟨insert 2 idx0.1, rfl⟩ : KoszulIdx 3 (-1)) = idx1_2 :=
  Subtype.ext (Finset.ext fun k => by fin_cases k <;> simp [idx0, idx1_2])
private lemma ins_2_idx1_0 : (⟨insert 2 idx1_0.1, rfl⟩ : KoszulIdx 3 (-2)) = idx2_02 :=
  Subtype.ext (Finset.ext fun k => by fin_cases k <;> simp [idx1_0, idx2_02])
private lemma ins_2_idx1_1 : (⟨insert 2 idx1_1.1, rfl⟩ : KoszulIdx 3 (-2)) = idx2_12 :=
  Subtype.ext (Finset.ext fun k => by fin_cases k <;> simp [idx1_1, idx2_12])
private lemma ins_2_idx2_01 : (⟨insert 2 idx2_01.1, rfl⟩ : KoszulIdx 3 (-3)) = idx3_012 :=
  Subtype.ext (Finset.ext fun k => by fin_cases k <;> simp [idx2_01, idx3_012])
private lemma idx_ne_of {p : ℤ} {I J : KoszulIdx 3 p} (k : Fin 3) (h1 : k ∈ I.1) (h2 : k ∉ J.1) :
    I ≠ J := fun e => h2 (e ▸ h1)
private lemma not_mem_s1 {a b : Fin 3} (h : a.1 ≠ b.1) : a ∉ ({b} : Finset (Fin 3)) := by
  simp [fin3_ne h]
private lemma not_mem_s2 {a b c : Fin 3} (h1 : a.1 ≠ b.1) (h2 : a.1 ≠ c.1) :
    a ∉ ({b, c} : Finset (Fin 3)) := by simp [fin3_ne h1, fin3_ne h2]
private lemma dsum_1_0 : ∑ i ∈ idx1_0.1, dEx i = 1 := by simp [idx1_0, dEx]
private lemma dsum_1_1 : ∑ i ∈ idx1_1.1, dEx i = 1 := by simp [idx1_1, dEx]
private lemma dsum_1_2 : ∑ i ∈ idx1_2.1, dEx i = 2 := by simp [idx1_2, dEx]
private lemma dsum_2_01 : ∑ i ∈ idx2_01.1, dEx i = 2 := by
  rw [show idx2_01.1 = insert 0 {1} from rfl, Finset.sum_insert (not_mem_s1 (by norm_num))]
  simp [dEx]
private lemma dsum_2_02 : ∑ i ∈ idx2_02.1, dEx i = 3 := by
  rw [show idx2_02.1 = insert 0 {2} from rfl, Finset.sum_insert (not_mem_s1 (by norm_num))]
  simp [dEx]
private lemma dsum_2_12 : ∑ i ∈ idx2_12.1, dEx i = 3 := by
  rw [show idx2_12.1 = insert 1 {2} from rfl, Finset.sum_insert (not_mem_s1 (by norm_num))]
  simp [dEx]
private lemma dsum_3_012 : ∑ i ∈ idx3_012.1, dEx i = 4 := by
  rw [show idx3_012.1 = insert 0 (insert 1 {2}) from rfl,
    Finset.sum_insert (not_mem_s2 (by norm_num) (by norm_num)),
    Finset.sum_insert (not_mem_s1 (by norm_num))]
  simp [dEx]

private noncomputable def tCast {n a b : ℕ} (h : a = b) : oTwist n a ≅ oTwist n b :=
  eqToIso (by subst h; rfl)

private noncomputable def projTerm (p : ℤ) (J : KoszulIdx 3 p) (e : ℕ)
    (he : ∑ i ∈ J.1, dEx i = e) :
    koszulTerm 3 dEx p ⟶ oTwist 3 e :=
  { hom :=
      { app := fun U => ModuleCat.ofHom
          (LinearMap.proj (R := ℂ)
            (φ := fun K : KoszulIdx 3 p => twistSubmodule 3 (∑ i ∈ K.1, dEx i) U.unop) J)
        naturality := fun _ _ _ => rfl } } ≫ (tCast he).hom

private noncomputable def injTerm (p : ℤ) (J : KoszulIdx 3 p) (e : ℕ)
    (he : ∑ i ∈ J.1, dEx i = e) :
    oTwist 3 e ⟶ koszulTerm 3 dEx p :=
  (tCast he).inv ≫
    { hom :=
        { app := fun U => ModuleCat.ofHom
            { toFun := fun s K => if h : K = J then h ▸ s else 0
              map_add' := fun a b => funext fun K => by
                by_cases h : K = J
                · subst h; simp
                · simp [h]
              map_smul' := fun c a => funext fun K => by
                by_cases h : K = J
                · subst h; simp
                · simp [h] }
          naturality := fun U V i => ModuleCat.hom_ext <| LinearMap.ext fun s => funext fun K => by
            let s' : twistSubmodule 3 (∑ r ∈ J.1, dEx r) U.unop := s
            change (if h : K = J then h ▸ twistRes 3 _ (leOfHom i.unop) s' else 0) =
              twistRes 3 _ (leOfHom i.unop) (if h : K = J then h ▸ s' else 0)
            by_cases h : K = J
            · subst h; rw [dif_pos rfl, dif_pos rfl]
            · rw [dif_neg h, dif_neg h, map_zero] } }

private lemma koszulIdx_cases_0 (J : KoszulIdx 3 0) : J = idx0 := by
  apply Subtype.ext
  have hc : J.1.card = 0 := by have := J.2; omega
  exact Finset.card_eq_zero.mp hc

private lemma koszulIdx_cases_1 (J : KoszulIdx 3 (-1)) :
    J = idx1_0 ∨ J = idx1_1 ∨ J = idx1_2 := by
  have hc : J.1.card = 1 := by have := J.2; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  fin_cases a
  · exact Or.inl (Subtype.ext ha)
  · exact Or.inr (Or.inl (Subtype.ext ha))
  · exact Or.inr (Or.inr (Subtype.ext ha))

private lemma koszulIdx_cases_2 (J : KoszulIdx 3 (-2)) :
    J = idx2_01 ∨ J = idx2_02 ∨ J = idx2_12 := by
  have hc : J.1.card = 2 := by have := J.2; omega
  have hcc : J.1ᶜ.card = 1 := by
    have := Finset.card_compl J.1; rw [Fintype.card_fin] at this; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcc
  have hJ : J.1 = ({a} : Finset (Fin 3))ᶜ := by rw [← ha, compl_compl]
  fin_cases a
  · exact Or.inr (Or.inr (Subtype.ext (hJ.trans (Finset.ext fun k => by fin_cases k <;> simp
    [idx2_12]))))
  · exact Or.inr (Or.inl (Subtype.ext (hJ.trans (Finset.ext fun k => by fin_cases k <;> simp
    [idx2_02]))))
  · exact Or.inl (Subtype.ext (hJ.trans (Finset.ext fun k => by fin_cases k <;> simp [idx2_01])))

private lemma koszulIdx_cases_3 (J : KoszulIdx 3 (-3)) : J = idx3_012 := by
  apply Subtype.ext
  have hc : J.1.card = 3 := by have := J.2; omega
  have hu : J.1 = Finset.univ := Finset.eq_univ_of_card J.1 (by simpa using hc)
  exact hu.trans (Finset.ext fun k => by fin_cases k <;> simp [idx3_012])

private lemma proj_eval {p : ℤ} (J : KoszulIdx 3 p) {e : ℕ} (he : ∑ i ∈ J.1, dEx i = e)
    (U : Opens (projSpace 3)) (s : (koszulTerm 3 dEx p).obj.obj (Opposite.op U)) (x : U) :
    (((projTerm p J e he).hom.app (Opposite.op U)).hom s).1 x = (s J).1 x := by
  subst he; rfl

private lemma inj_eval_eq {p : ℤ} (J : KoszulIdx 3 p) {e : ℕ} (he : ∑ i ∈ J.1, dEx i = e)
    (U : Opens (projSpace 3)) (s : twistSubmodule 3 e U) (x : U) :
    (((injTerm p J e he).hom.app (Opposite.op U)).hom s J).1 x = s.1 x := by
  subst he; exact congrFun (congrArg Subtype.val (dif_pos rfl)) x

private lemma inj_eval_ne {p : ℤ} (J K : KoszulIdx 3 p) (h : K ≠ J) {e : ℕ}
    (he : ∑ i ∈ J.1, dEx i = e) (U : Opens (projSpace 3)) (s : twistSubmodule 3 e U) (x : U) :
    (((injTerm p J e he).hom.app (Opposite.op U)).hom s K).1 x = 0 := by
  subst he
  change ((if h' : K = J then h' ▸ s else (0 : twistSubmodule 3 _ U))).1 x = 0
  rw [dif_neg h]; rfl

private lemma oMul_eval {e e' d : ℕ} (he : e' = e + d) (g : CoordRing 3)
    (hg : g.IsHomogeneous d) (U : Opens (projSpace 3))
    (s : (oTwist 3 e').obj.obj (Opposite.op U)) (x : U) :
    (((oMul 3 he g hg).hom.app (Opposite.op U)).hom s).1 x =
      algebraMap (CoordRing 3) (StalkLoc 3 x.1) g * s.1 x := rfl

private lemma proj_eval' {p : ℤ} (J : KoszulIdx 3 p) {e : ℕ} (he : ∑ i ∈ J.1, dEx i = e)
    (U : Opens (projSpace 3))
    (s : (koszulTerm 3 dEx p).obj.obj (Opposite.op U)) (x : U) :
    (((projTerm p J e he).hom.app (Opposite.op U)).hom s).1 x = (s J).1 x := by
  subst he; rfl

private lemma comp_oMul_eval {A : Sh (projSpace 3)} {e e' d : ℕ} (u : A ⟶ oTwist 3 e')
    (he : e' = e + d) (g : CoordRing 3) (hg : g.IsHomogeneous d)
    (U : Opens (projSpace 3)) (s : A.obj.obj (Opposite.op U)) (x : U) :
    (((u ≫ oMul 3 he g hg).hom.app (Opposite.op U)).hom s).1 x =
      algebraMap (CoordRing 3) (StalkLoc 3 x.1) g * ((u.hom.app (Opposite.op U)).hom s).1 x := rfl

private lemma comp_proj_eval {A : Sh (projSpace 3)} {p : ℤ} (u : A ⟶ koszulTerm 3 dEx p)
    (J : KoszulIdx 3 p) {e : ℕ} (he : ∑ i ∈ J.1, dEx i = e)
    (U : Opens (projSpace 3)) (s : A.obj.obj (Opposite.op U)) (x : U) :
    (((u ≫ projTerm p J e he).hom.app (Opposite.op U)).hom s).1 x =
      (((u.hom.app (Opposite.op U)).hom s) J).1 x := by
  subst he; rfl

private lemma comp_add_eval {A B : Sh (projSpace 3)} {e : ℕ} (w : A ⟶ B)
    (u v : B ⟶ oTwist 3 e) (U : Opens (projSpace 3)) (s : A.obj.obj (Opposite.op U)) (x : U) :
    (((w ≫ (u + v)).hom.app (Opposite.op U)).hom s).1 x =
      (((w ≫ u).hom.app (Opposite.op U)).hom s).1 x +
        (((w ≫ v).hom.app (Opposite.op U)).hom s).1 x := rfl

private lemma comp_sub_eval {A B : Sh (projSpace 3)} {e : ℕ} (w : A ⟶ B)
    (u v : B ⟶ oTwist 3 e) (U : Opens (projSpace 3)) (s : A.obj.obj (Opposite.op U)) (x : U) :
    (((w ≫ (u - v)).hom.app (Opposite.op U)).hom s).1 x =
      (((w ≫ u).hom.app (Opposite.op U)).hom s).1 x -
        (((w ≫ v).hom.app (Opposite.op U)).hom s).1 x := rfl

private lemma shev_add {A : Sh (projSpace 3)} {e : ℕ} (u v : A ⟶ oTwist 3 e)
    (U : Opens (projSpace 3)) (s : A.obj.obj (Opposite.op U)) (x : U) :
    (((u + v).hom.app (Opposite.op U)).hom s).1 x =
      ((u.hom.app (Opposite.op U)).hom s).1 x + ((v.hom.app (Opposite.op U)).hom s).1 x := rfl

private lemma shev_sub {A : Sh (projSpace 3)} {e : ℕ} (u v : A ⟶ oTwist 3 e)
    (U : Opens (projSpace 3)) (s : A.obj.obj (Opposite.op U)) (x : U) :
    (((u - v).hom.app (Opposite.op U)).hom s).1 x =
      ((u.hom.app (Opposite.op U)).hom s).1 x - ((v.hom.app (Opposite.op U)).hom s).1 x := rfl

private lemma shev_neg {A : Sh (projSpace 3)} {e : ℕ} (u : A ⟶ oTwist 3 e)
    (U : Opens (projSpace 3)) (s : A.obj.obj (Opposite.op U)) (x : U) :
    (((-u).hom.app (Opposite.op U)).hom s).1 x = -((u.hom.app (Opposite.op U)).hom s).1 x := rfl

private lemma inj_comp_proj_eq {p : ℤ} (J : KoszulIdx 3 p) (e : ℕ) (he : ∑ i ∈ J.1, dEx i = e) :
    injTerm p J e he ≫ projTerm p J e he = 𝟙 _ := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; apply Subtype.ext; funext x
  exact (proj_eval J he U.unop _ x).trans (inj_eval_eq J he U.unop s x)

private lemma inj_comp_proj_ne {p : ℤ} (J K : KoszulIdx 3 p) (h : K ≠ J) (eJ eK : ℕ)
    (heJ : ∑ i ∈ J.1, dEx i = eJ) (heK : ∑ i ∈ K.1, dEx i = eK) :
    injTerm p J eJ heJ ≫ projTerm p K eK heK = 0 := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; apply Subtype.ext; funext x
  exact (proj_eval K heK U.unop _ x).trans (inj_eval_ne J K h heJ U.unop s x)

private noncomputable def mx0 (e : ℕ) : oTwist 3 (e + 1) ⟶ oTwist 3 e :=
  oMul 3 rfl (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X ℂ 0)

private noncomputable def mx1 (e : ℕ) : oTwist 3 (e + 1) ⟶ oTwist 3 e :=
  oMul 3 rfl (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X ℂ 1)

private noncomputable def splitIso0 : koszulTerm 3 dEx 0 ≅ oTwist 3 0 where
  hom := projTerm 0 idx0 0 rfl
  inv := injTerm 0 idx0 0 rfl
  hom_inv_id := by
    apply Sheaf.hom_ext; apply NatTrans.ext; funext U
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; funext J
    rcases koszulIdx_cases_0 J with rfl; apply Subtype.ext; funext x
    exact (inj_eval_eq idx0 rfl U.unop _ x).trans (proj_eval idx0 rfl U.unop s x)
  inv_hom_id := inj_comp_proj_eq idx0 0 rfl

private lemma proj_inj_sum_1 :
    projTerm (-1) idx1_2 2 dsum_1_2 ≫ injTerm (-1) idx1_2 2 dsum_1_2 +
      projTerm (-1) idx1_0 1 dsum_1_0 ≫ injTerm (-1) idx1_0 1 dsum_1_0 +
      projTerm (-1) idx1_1 1 dsum_1_1 ≫ injTerm (-1) idx1_1 1 dsum_1_1 = 𝟙 _ := by
  have d0 : ∑ i ∈ idx1_0.1, dEx i = 1 := dsum_1_0
  have d1 : ∑ i ∈ idx1_1.1, dEx i = 1 := dsum_1_1
  have d2 : ∑ i ∈ idx1_2.1, dEx i = 2 := dsum_1_2
  have h01 : idx1_0 ≠ idx1_1 := idx_ne_of 0 (by simp [idx1_0]) (not_mem_s1 (by norm_num))
  have h02 : idx1_0 ≠ idx1_2 := idx_ne_of 0 (by simp [idx1_0]) (not_mem_s1 (by norm_num))
  have h12 : idx1_1 ≠ idx1_2 := idx_ne_of 1 (by simp [idx1_1]) (not_mem_s1 (by norm_num))
  apply Sheaf.hom_ext; apply NatTrans.ext; funext ⟨U⟩
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; funext J
  apply Subtype.ext; funext (x : U)
  have r1 : ∀ (K L : KoszulIdx 3 (-1)) (h : L ≠ K) (e : ℕ) (he : ∑ i ∈ K.1, dEx i = e),
      (((injTerm (-1) K e he).hom.app (Opposite.op U)).hom
        (((projTerm (-1) K e he).hom.app (Opposite.op U)).hom s) L).1 x = 0 :=
    fun K L h e he => inj_eval_ne K L h he U _ x
  have r0 : ∀ (K : KoszulIdx 3 (-1)) (e : ℕ) (he : ∑ i ∈ K.1, dEx i = e),
      (((injTerm (-1) K e he).hom.app (Opposite.op U)).hom
        (((projTerm (-1) K e he).hom.app (Opposite.op U)).hom s) K).1 x = (s K).1 x :=
    fun K e he => (inj_eval_eq K he U _ x).trans (proj_eval K he U s x)
  rcases koszulIdx_cases_1 J with rfl | rfl | rfl
  · exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (r1 _ _ h02 2 d2) (r0 _ 1 d0))
      (r1 _ _ h01 1 d1)).trans (by ring)
  · exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (r1 _ _ h12 2 d2) (r1 _ _ h01.symm 1 d0))
      (r0 _ 1 d1)).trans (by ring)
  · exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (r0 _ 2 d2) (r1 _ _ h02.symm 1 d0))
      (r1 _ _ h12.symm 1 d1)).trans (by ring)

private noncomputable def splitIso1 :
    koszulTerm 3 dEx (-1) ≅ oTwist 3 2 ⊞ (oTwist 3 1 ⊞ oTwist 3 1) :=
  let p0 := projTerm (-1) idx1_0 1 dsum_1_0
  let p1 := projTerm (-1) idx1_1 1 dsum_1_1
  let p2 := projTerm (-1) idx1_2 2 dsum_1_2
  let i0 := injTerm (-1) idx1_0 1 dsum_1_0
  let i1 := injTerm (-1) idx1_1 1 dsum_1_1
  let i2 := injTerm (-1) idx1_2 2 dsum_1_2
  { hom := biprod.lift p2 (biprod.lift (p0 + p2 ≫ mx0 1) (p1 + p2 ≫ mx1 1))
    inv := biprod.desc (i2 - mx0 1 ≫ i0 - mx1 1 ≫ i1) (biprod.desc i0 i1)
    hom_inv_id := by
      simp only [biprod.lift_desc, Preadditive.comp_sub, Preadditive.add_comp, Category.assoc]
      have hsum : p2 ≫ i2 + p0 ≫ i0 + p1 ≫ i1 = 𝟙 _ := proj_inj_sum_1
      rw [← hsum]; abel
    inv_hom_id := by
      have h01 : idx1_0 ≠ idx1_1 := idx_ne_of 0 (by simp [idx1_0]) (not_mem_s1 (by norm_num))
      have h02 : idx1_0 ≠ idx1_2 := idx_ne_of 0 (by simp [idx1_0]) (not_mem_s1 (by norm_num))
      have h12 : idx1_1 ≠ idx1_2 := idx_ne_of 1 (by simp [idx1_1]) (not_mem_s1 (by norm_num))
      have eq0 : i0 ≫ p0 = 𝟙 _ := inj_comp_proj_eq _ _ _
      have eq1 : i1 ≫ p1 = 𝟙 _ := inj_comp_proj_eq _ _ _
      have eq2 : i2 ≫ p2 = 𝟙 _ := inj_comp_proj_eq _ _ _
      have z01 : i0 ≫ p1 = 0 := inj_comp_proj_ne _ _ h01.symm _ _ _ _
      have z10 : i1 ≫ p0 = 0 := inj_comp_proj_ne _ _ h01 _ _ _ _
      have z02 : i0 ≫ p2 = 0 := inj_comp_proj_ne _ _ h02.symm _ _ _ _
      have z20 : i2 ≫ p0 = 0 := inj_comp_proj_ne _ _ h02 _ _ _ _
      have z12 : i1 ≫ p2 = 0 := inj_comp_proj_ne _ _ h12.symm _ _ _ _
      have z21 : i2 ≫ p1 = 0 := inj_comp_proj_ne _ _ h12 _ _ _ _
      apply biprod.hom_ext' <;> [skip; apply biprod.hom_ext'] <;>
        (apply biprod.hom_ext <;> [skip; apply biprod.hom_ext])
      all_goals
        simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
          biprod.lift_fst, biprod.lift_snd, biprod.inl_fst, biprod.inl_snd,
          biprod.inr_fst, biprod.inr_snd, Preadditive.sub_comp, Preadditive.comp_add,
          eq0, eq1, eq2, reassoc_of% eq2, z01, z10, z02, z20, z12, z21,
          reassoc_of% z02, reassoc_of% z12, Category.comp_id,
          comp_zero, zero_comp, add_zero, zero_add, sub_zero, sub_self] }

private lemma proj_inj_sum_2 :
    projTerm (-2) idx2_02 3 dsum_2_02 ≫ injTerm (-2) idx2_02 3 dsum_2_02 +
      projTerm (-2) idx2_12 3 dsum_2_12 ≫ injTerm (-2) idx2_12 3 dsum_2_12 +
      projTerm (-2) idx2_01 2 dsum_2_01 ≫ injTerm (-2) idx2_01 2 dsum_2_01 = 𝟙 _ := by
  have d01 : ∑ i ∈ idx2_01.1, dEx i = 2 := dsum_2_01
  have d02 : ∑ i ∈ idx2_02.1, dEx i = 3 := dsum_2_02
  have d12 : ∑ i ∈ idx2_12.1, dEx i = 3 := dsum_2_12
  have h1 : idx2_01 ≠ idx2_02 :=
    idx_ne_of 1 (by simp [idx2_01]) (not_mem_s2 (by norm_num) (by norm_num))
  have h2 : idx2_01 ≠ idx2_12 :=
    idx_ne_of 0 (by simp [idx2_01]) (not_mem_s2 (by norm_num) (by norm_num))
  have h3 : idx2_02 ≠ idx2_12 :=
    idx_ne_of 0 (by simp [idx2_02]) (not_mem_s2 (by norm_num) (by norm_num))
  apply Sheaf.hom_ext; apply NatTrans.ext; funext ⟨U⟩
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; funext J
  apply Subtype.ext; funext (x : U)
  have r1 : ∀ (K L : KoszulIdx 3 (-2)) (h : L ≠ K) (e : ℕ) (he : ∑ i ∈ K.1, dEx i = e),
      (((injTerm (-2) K e he).hom.app (Opposite.op U)).hom
        (((projTerm (-2) K e he).hom.app (Opposite.op U)).hom s) L).1 x = 0 :=
    fun K L h e he => inj_eval_ne K L h he U _ x
  have r0 : ∀ (K : KoszulIdx 3 (-2)) (e : ℕ) (he : ∑ i ∈ K.1, dEx i = e),
      (((injTerm (-2) K e he).hom.app (Opposite.op U)).hom
        (((projTerm (-2) K e he).hom.app (Opposite.op U)).hom s) K).1 x = (s K).1 x :=
    fun K e he => (inj_eval_eq K he U _ x).trans (proj_eval K he U s x)
  rcases koszulIdx_cases_2 J with rfl | rfl | rfl
  · exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (r1 _ _ h1 3 d02) (r1 _ _ h2 3 d12))
      (r0 _ 2 d01)).trans (by ring)
  · exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (r0 _ 3 d02) (r1 _ _ h3 3 d12))
      (r1 _ _ h1.symm 2 d01)).trans (by ring)
  · exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (r1 _ _ h3.symm 3 d02) (r0 _ 3 d12))
      (r1 _ _ h2.symm 2 d01)).trans (by ring)

private noncomputable def splitIso2 :
    koszulTerm 3 dEx (-2) ≅ (oTwist 3 3 ⊞ oTwist 3 3) ⊞ oTwist 3 2 :=
  let p01 := projTerm (-2) idx2_01 2 dsum_2_01
  let p02 := projTerm (-2) idx2_02 3 dsum_2_02
  let p12 := projTerm (-2) idx2_12 3 dsum_2_12
  let i01 := injTerm (-2) idx2_01 2 dsum_2_01
  let i02 := injTerm (-2) idx2_02 3 dsum_2_02
  let i12 := injTerm (-2) idx2_12 3 dsum_2_12
  { hom := biprod.lift (biprod.lift (-p02) (-p12)) (p01 + p02 ≫ mx1 2 - p12 ≫ mx0 2)
    inv := biprod.desc (biprod.desc (-i02 + mx1 2 ≫ i01) (-i12 - mx0 2 ≫ i01)) i01
    hom_inv_id := by
      simp only [biprod.lift_desc, Preadditive.neg_comp, Preadditive.comp_add,
        Preadditive.comp_sub, Preadditive.comp_neg, Preadditive.add_comp, Preadditive.sub_comp,
        Category.assoc, neg_neg]
      have p02_i02 : p02 ≫ i02 + p12 ≫ i12 + p01 ≫ i01 = 𝟙 _ := proj_inj_sum_2
      rw [← p02_i02]; abel
    inv_hom_id := by
      have h1 : idx2_01 ≠ idx2_02 :=
        idx_ne_of 1 (by simp [idx2_01]) (not_mem_s2 (by norm_num) (by norm_num))
      have h2 : idx2_01 ≠ idx2_12 :=
        idx_ne_of 0 (by simp [idx2_01]) (not_mem_s2 (by norm_num) (by norm_num))
      have h3 : idx2_02 ≠ idx2_12 :=
        idx_ne_of 0 (by simp [idx2_02]) (not_mem_s2 (by norm_num) (by norm_num))
      have e01 : i01 ≫ p01 = 𝟙 _ := inj_comp_proj_eq _ _ _
      have e02 : i02 ≫ p02 = 𝟙 _ := inj_comp_proj_eq _ _ _
      have e12 : i12 ≫ p12 = 𝟙 _ := inj_comp_proj_eq _ _ _
      have z12' : i01 ≫ p02 = 0 := inj_comp_proj_ne _ _ h1.symm _ _ _ _
      have z21' : i02 ≫ p01 = 0 := inj_comp_proj_ne _ _ h1 _ _ _ _
      have z13' : i01 ≫ p12 = 0 := inj_comp_proj_ne _ _ h2.symm _ _ _ _
      have z31' : i12 ≫ p01 = 0 := inj_comp_proj_ne _ _ h2 _ _ _ _
      have z23' : i02 ≫ p12 = 0 := inj_comp_proj_ne _ _ h3.symm _ _ _ _
      have z32' : i12 ≫ p02 = 0 := inj_comp_proj_ne _ _ h3 _ _ _ _
      apply biprod.hom_ext' <;> [apply biprod.hom_ext'; skip] <;>
        (apply biprod.hom_ext <;> [apply biprod.hom_ext; skip])
      all_goals
        simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
          biprod.lift_fst, biprod.lift_snd, biprod.inl_fst, biprod.inl_snd,
          biprod.inr_fst, biprod.inr_snd, Preadditive.add_comp, Preadditive.sub_comp,
          Preadditive.neg_comp, Preadditive.comp_add, Preadditive.comp_sub, Preadditive.comp_neg,
          e01, e02, e12, reassoc_of% e02, reassoc_of% e12,
          z12', z21', z13', z31', z23', z32',
          reassoc_of% z12', reassoc_of% z13', reassoc_of% z23', reassoc_of% z32',
          Category.comp_id, comp_zero, zero_comp,
          neg_neg, neg_zero, add_zero, zero_add, sub_zero, zero_sub,
          neg_add_cancel, sub_self] }

private noncomputable def splitIso3 : koszulTerm 3 dEx (-3) ≅ oTwist 3 4 where
  hom := projTerm (-3) idx3_012 4 dsum_3_012
  inv := injTerm (-3) idx3_012 4 dsum_3_012
  hom_inv_id := by
    apply Sheaf.hom_ext; apply NatTrans.ext; funext U
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; funext J
    rcases koszulIdx_cases_3 J with rfl; apply Subtype.ext; funext x
    exact (inj_eval_eq idx3_012 dsum_3_012 U.unop _ x).trans
      (proj_eval idx3_012 dsum_3_012 U.unop s x)
  inv_hom_id := inj_comp_proj_eq idx3_012 4 dsum_3_012

private noncomputable def biprodZeroLeft {C : Type*} [Category* C] [Abelian C]
    {Z A : C} (hZ : IsZero Z) : A ≅ Z ⊞ A where
  hom := biprod.inr
  inv := biprod.snd
  hom_inv_id := biprod.inr_snd
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · exact hZ.eq_of_src _ _
    · exact hZ.eq_of_src _ _
    · exact hZ.eq_of_tgt _ _
    · simp

private noncomputable def biprodZeroRight {C : Type*} [Category* C] [Abelian C]
    {A Z : C} (hZ : IsZero Z) : A ≅ A ⊞ Z where
  hom := biprod.inl
  inv := biprod.fst
  hom_inv_id := biprod.inl_fst
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp
    · exact hZ.eq_of_tgt _ _
    · exact hZ.eq_of_src _ _
    · exact hZ.eq_of_src _ _

private lemma isZero_K2_other (e : ℕ) (p : ℤ) (h0 : p ≠ 0) (h1 : p ≠ -1) (h2 : p ≠ -2) :
    IsZero ((K2 e).obj.X p) := by
  change IsZero (K2Obj e p); dsimp [K2Obj]
  rw [if_neg h0, if_neg h1, if_neg h2]; exact initialIsInitial.isZero

private lemma isZero_koszul_other (p : ℤ) (h0 : p ≠ 0) (h1 : p ≠ -1) (h2 : p ≠ -2) (h3 : p ≠ -3) :
    IsZero (koszulTerm 3 dEx p) := by
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; funext J
  have hle : J.1.card ≤ 3 := (Finset.card_le_univ J.1).trans_eq (Fintype.card_fin 3)
  have := J.2; omega

noncomputable def koszulSplitXIso (p : ℤ) :
    ((koszulComplex 3 dEx fEx hfEx).obj).X p ≅
      ((plusBiprod (projSpace 3) (plusShift1 (projSpace 3) (K2 2)) (K2 0)).obj).X p :=
  let M := (plusBiprod (projSpace 3) (plusShift1 (projSpace 3) (K2 2)) (K2 0)).obj
  let eB : M.X p ≅ (K2 2).obj.X (p + 1) ⊞ (K2 0).obj.X p :=
    HomologicalComplex.biprodXIso ((K2 2).obj⟦(1 : ℤ)⟧) (K2 0).obj p
  if h0 : p = 0 then
    eqToIso (by subst h0; rfl) ≪≫ splitIso0 ≪≫
      biprodZeroLeft (isZero_K2_other 2 (p + 1) (by omega) (by omega) (by omega)) ≪≫
      biprod.mapIso (Iso.refl _) (eqToIso (by subst h0; rfl)) ≪≫ eB.symm
  else if h1 : p = -1 then
    eqToIso (by subst h1; rfl) ≪≫ splitIso1 ≪≫
      biprod.mapIso (eqToIso (by subst h1; rfl)) (eqToIso (by subst h1; rfl)) ≪≫ eB.symm
  else if h2 : p = -2 then
    eqToIso (by subst h2; rfl) ≪≫ splitIso2 ≪≫
      biprod.mapIso (eqToIso (by subst h2; rfl)) (eqToIso (by subst h2; rfl)) ≪≫ eB.symm
  else if h3 : p = -3 then
    eqToIso (by subst h3; rfl) ≪≫ splitIso3 ≪≫
      biprodZeroRight (isZero_K2_other 0 p h0 h1 h2) ≪≫
      biprod.mapIso (eqToIso (by subst h3; rfl)) (Iso.refl _) ≪≫ eB.symm
  else
    have hzL : IsZero (koszulTerm 3 dEx p) := isZero_koszul_other p h0 h1 h2 h3
    have hz1 : IsZero ((K2 2).obj.X (p + 1)) :=
      isZero_K2_other 2 (p + 1) (by omega) (by omega) (by omega)
    have hz0 : IsZero ((K2 0).obj.X p) := isZero_K2_other 0 p h0 h1 h2
    have hzR : IsZero (M.X p) := by
      refine IsZero.of_iso ?_ eB
      rw [IsZero.iff_id_eq_zero]; apply biprod.hom_ext' <;> apply biprod.hom_ext
      · exact hz1.eq_of_src _ _
      · exact hz1.eq_of_src _ _
      · exact hz0.eq_of_src _ _
      · exact hz0.eq_of_src _ _
    IsZero.iso hzL hzR

private lemma sheq_ext {A : Sh (projSpace 3)} {e : ℕ} {u v : A ⟶ oTwist 3 e}
    (h : ∀ (U : Opens (projSpace 3)) (s : A.obj.obj (Opposite.op U)) (x : U),
      ((u.hom.app (Opposite.op U)).hom s).1 x = ((v.hom.app (Opposite.op U)).hom s).1 x) :
    u = v :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun U =>
    ModuleCat.hom_ext <| LinearMap.ext fun s => Subtype.ext <| funext fun x => h U.unop s x

private lemma smul_neg1_stalk {x : projSpace 3} (z : StalkLoc 3 x) : (-1 : ℂ) • z = -z :=
  neg_one_smul ℂ z

private lemma smul_one_stalk {x : projSpace 3} (z : StalkLoc 3 x) : (1 : ℂ) • z = z :=
  one_smul ℂ z

private lemma fEx_0 : fEx 0 = MvPolynomial.X 2 := rfl
private lemma fEx_1 : fEx 1 = MvPolynomial.X 3 := rfl
private lemma fEx_2 : fEx 2 =
    MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3 := rfl

private lemma koszulSplit_d1 :
    splitIso1.hom ≫ biprod.map (0 : oTwist 3 2 ⟶ ⊥_ _) (K2d1 0) =
      koszulDiff 3 dEx fEx hfEx (-1) 0 ≫ splitIso0.hom ≫ biprod.inr := by
  apply biprod.hom_ext
  · exact initialIsInitial.isZero.eq_of_tgt _ _
  · simp only [Category.assoc, biprod.map_snd, biprod.inr_snd, Category.comp_id]
    dsimp only [splitIso1, splitIso0, K2d1, mx0, mx1]
    rw [biprod.lift_snd_assoc, biprod.lift_desc]
    refine sheq_ext fun U s x => ?_
    simp only [shev_add, comp_oMul_eval, proj_eval']
    refine Eq.trans ?_ (comp_proj_eval (koszulDiff 3 dEx fEx hfEx (-1) 0) idx0 rfl U s x).symm
    rw [koszulDiff_eval (p := -1) (q := 0) (by omega) U s idx0 x, Fin.sum_univ_three,
      dif_pos (by simp [idx0] : (0 : Fin 3) ∉ idx0.1),
      dif_pos (by simp [idx0] : (1 : Fin 3) ∉ idx0.1),
      dif_pos (by simp [idx0] : (2 : Fin 3) ∉ idx0.1)]
    have hs0 : koszulSign idx0.1 0 = 1 := by simp [koszulSign]
    have hs1 : koszulSign idx0.1 1 = 1 := by simp [koszulSign, idx0]
    have hs2 : koszulSign idx0.1 2 = 1 := by simp [koszulSign, idx0]
    rw [hs0, hs1, hs2, smul_one_stalk, smul_one_stalk, smul_one_stalk,
      ins_0_idx0,
      ins_1_idx0,
      ins_2_idx0]
    simp only [fEx_0, fEx_1, fEx_2, map_add, map_mul]
    ring

private lemma koszulSplit_d2 :
    splitIso2.hom ≫ biprod.map (-K2d1 2) (K2d2 0) =
      koszulDiff 3 dEx fEx hfEx (-2) (-1) ≫ splitIso1.hom := by
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.map_fst]
    dsimp only [splitIso2, splitIso1, K2d1]
    simp only [biprod.lift_fst_assoc, biprod.lift_fst, Preadditive.comp_neg, biprod.lift_desc,
      Preadditive.neg_comp, neg_add_rev, neg_neg]
    refine sheq_ext fun U s x => ?_
    simp only [shev_add, comp_oMul_eval, comp_proj_eval, proj_eval']
    rw [koszulDiff_eval (p := -2) (q := -1) (by omega) U s idx1_2 x, Fin.sum_univ_three,
      dif_pos (by simp [idx1_2] : (0 : Fin 3) ∉ idx1_2.1),
      dif_pos (by simp [idx1_2] : (1 : Fin 3) ∉ idx1_2.1),
      dif_neg (by simp [idx1_2] : ¬ (2 : Fin 3) ∉ idx1_2.1)]
    have hs0 : koszulSign idx1_2.1 0 = 1 := by
      rw [koszulSign_val, show (idx1_2.1.filter (· < 0)).card = 0 from rfl]; norm_num
    have hs1 : koszulSign idx1_2.1 1 = 1 := by
      rw [koszulSign_val, show (idx1_2.1.filter (· < 1)).card = 0 from rfl]; norm_num
    rw [hs0, hs1, one_smul, one_smul, add_zero,
      ins_0_idx1_2,
      ins_1_idx1_2]
    simp only [fEx_0, fEx_1]; ring
  · apply biprod.hom_ext
    · simp only [Category.assoc, biprod.map_snd]
      dsimp only [splitIso2, splitIso1, K2d2, mx0, mx1]
      simp only [biprod.lift_snd, biprod.lift_fst, Preadditive.comp_neg,
        Preadditive.comp_add, ← Category.assoc]
      refine sheq_ext fun U s x => ?_
      simp only [shev_neg, shev_add, shev_sub, comp_oMul_eval, comp_proj_eval, proj_eval']
      rw [koszulDiff_eval (p := -2) (q := -1) (by omega) U s idx1_0 x,
        koszulDiff_eval (p := -2) (q := -1) (by omega) U s idx1_2 x,
        Fin.sum_univ_three, Fin.sum_univ_three,
        dif_neg (by simp [idx1_0] : ¬ (0 : Fin 3) ∉ idx1_0.1),
        dif_pos (by simp [idx1_0] : (1 : Fin 3) ∉ idx1_0.1),
        dif_pos (by simp [idx1_0] : (2 : Fin 3) ∉ idx1_0.1),
        dif_pos (by simp [idx1_2] : (0 : Fin 3) ∉ idx1_2.1),
        dif_pos (by simp [idx1_2] : (1 : Fin 3) ∉ idx1_2.1),
        dif_neg (by simp [idx1_2] : ¬ (2 : Fin 3) ∉ idx1_2.1)]
      have s01 : koszulSign idx1_0.1 1 = -1 := by
        rw [koszulSign_val, show (idx1_0.1.filter (· < 1)).card = 1 from rfl]; norm_num
      have s02 : koszulSign idx1_0.1 2 = -1 := by
        rw [koszulSign_val, show (idx1_0.1.filter (· < 2)).card = 1 from rfl]; norm_num
      have s20 : koszulSign idx1_2.1 0 = 1 := by
        rw [koszulSign_val, show (idx1_2.1.filter (· < 0)).card = 0 from rfl]; norm_num
      have s21 : koszulSign idx1_2.1 1 = 1 := by
        rw [koszulSign_val, show (idx1_2.1.filter (· < 1)).card = 0 from rfl]; norm_num
      rw [s01, s02, s20, s21, smul_neg1_stalk, smul_neg1_stalk, smul_one_stalk, smul_one_stalk,
        zero_add, add_zero,
        ins_1_idx1_0,
        ins_2_idx1_0,
        ins_0_idx1_2,
        ins_1_idx1_2]
      simp only [fEx_0, fEx_1, fEx_2, map_add, map_mul]; ring
    · simp only [Category.assoc, biprod.map_snd]
      dsimp only [splitIso2, splitIso1, K2d2, mx0, mx1]
      simp only [biprod.lift_snd, Preadditive.comp_add, ← Category.assoc]
      refine sheq_ext fun U s x => ?_
      simp only [shev_add, shev_sub, comp_oMul_eval, comp_proj_eval, proj_eval']
      rw [koszulDiff_eval (p := -2) (q := -1) (by omega) U s idx1_1 x,
        koszulDiff_eval (p := -2) (q := -1) (by omega) U s idx1_2 x,
        Fin.sum_univ_three, Fin.sum_univ_three,
        dif_pos (by simp [idx1_1] : (0 : Fin 3) ∉ idx1_1.1),
        dif_neg (by simp [idx1_1] : ¬ (1 : Fin 3) ∉ idx1_1.1),
        dif_pos (by simp [idx1_1] : (2 : Fin 3) ∉ idx1_1.1),
        dif_pos (by simp [idx1_2] : (0 : Fin 3) ∉ idx1_2.1),
        dif_pos (by simp [idx1_2] : (1 : Fin 3) ∉ idx1_2.1),
        dif_neg (by simp [idx1_2] : ¬ (2 : Fin 3) ∉ idx1_2.1)]
      have s10 : koszulSign idx1_1.1 0 = 1 := by
        rw [koszulSign_val, show (idx1_1.1.filter (· < 0)).card = 0 from rfl]; norm_num
      have s12 : koszulSign idx1_1.1 2 = -1 := by
        rw [koszulSign_val, show (idx1_1.1.filter (· < 2)).card = 1 from rfl]; norm_num
      have s20 : koszulSign idx1_2.1 0 = 1 := by
        rw [koszulSign_val, show (idx1_2.1.filter (· < 0)).card = 0 from rfl]; norm_num
      have s21 : koszulSign idx1_2.1 1 = 1 := by
        rw [koszulSign_val, show (idx1_2.1.filter (· < 1)).card = 0 from rfl]; norm_num
      rw [s10, s12, s20, s21, smul_one_stalk, smul_neg1_stalk, smul_one_stalk, smul_one_stalk,
        add_zero, add_zero,
        ins_0_idx1_1,
        ins_2_idx1_1,
        ins_0_idx1_2,
        ins_1_idx1_2]
      simp only [fEx_0, fEx_1, fEx_2, map_add, map_mul]; ring

private lemma koszulSplit_d3 :
    splitIso3.hom ≫ biprod.inl ≫ biprod.map (-K2d2 2) (0 : ⊥_ _ ⟶ oTwist 3 2) =
      koszulDiff 3 dEx fEx hfEx (-3) (-2) ≫ splitIso2.hom := by
  have s01_2 : koszulSign idx2_01.1 2 = 1 := by
    rw [koszulSign_val, show (idx2_01.1.filter (· < 2)).card = 2 from rfl]; norm_num
  have s02_1 : koszulSign idx2_02.1 1 = -1 := by
    rw [koszulSign_val, show (idx2_02.1.filter (· < 1)).card = 1 from rfl]; norm_num
  have s12_0 : koszulSign idx2_12.1 0 = 1 := by
    rw [koszulSign_val, show (idx2_12.1.filter (· < 0)).card = 0 from rfl]; norm_num
  apply biprod.hom_ext
  · apply biprod.hom_ext
    · simp only [Category.assoc, biprod.map_fst, biprod.inl_fst_assoc, Preadditive.comp_neg]
      dsimp only [K2d2, splitIso2, splitIso3]
      simp only [Category.assoc, biprod.lift_fst_assoc, biprod.lift_fst,
        Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
      refine sheq_ext fun U s x => ?_
      simp only [shev_neg, comp_oMul_eval, comp_proj_eval, proj_eval']
      rw [koszulDiff_eval (p := -3) (q := -2) (by omega) U s idx2_02 x, Fin.sum_univ_three,
        dif_neg (by simp [idx2_02] : ¬ (0 : Fin 3) ∉ idx2_02.1),
        dif_pos (by simp [idx2_02] : (1 : Fin 3) ∉ idx2_02.1),
        dif_neg (by simp [idx2_02] : ¬ (2 : Fin 3) ∉ idx2_02.1),
        s02_1, smul_neg1_stalk, zero_add, add_zero,
        ins_1_idx2_02, fEx_1, neg_neg]
    · simp only [Category.assoc, biprod.map_fst, biprod.inl_fst_assoc, Preadditive.comp_neg]
      dsimp only [K2d2, splitIso2, splitIso3]
      simp only [Category.assoc, biprod.lift_fst_assoc, biprod.lift_snd,
        Preadditive.neg_comp, Preadditive.comp_neg]
      refine sheq_ext fun U s x => ?_
      simp only [shev_neg, comp_oMul_eval, comp_proj_eval, proj_eval']
      rw [koszulDiff_eval (p := -3) (q := -2) (by omega) U s idx2_12 x, Fin.sum_univ_three,
        dif_pos (by simp [idx2_12] : (0 : Fin 3) ∉ idx2_12.1),
        dif_neg (by simp [idx2_12] : ¬ (1 : Fin 3) ∉ idx2_12.1),
        dif_neg (by simp [idx2_12] : ¬ (2 : Fin 3) ∉ idx2_12.1),
        s12_0, smul_one_stalk, add_zero, add_zero,
        ins_0_idx2_12, fEx_0]
  · simp only [Category.assoc, biprod.map_snd, biprod.inl_snd_assoc, zero_comp]
    dsimp only [splitIso2, mx0, mx1]
    simp only [biprod.lift_snd, Preadditive.comp_add, Preadditive.comp_sub, ← Category.assoc]
    refine sheq_ext fun U s x => ?_
    simp only [shev_add, shev_sub, comp_oMul_eval, comp_proj_eval]
    change (0 : StalkLoc 3 x.1) = _
    rw [koszulDiff_eval (p := -3) (q := -2) (by omega) U s idx2_01 x,
      koszulDiff_eval (p := -3) (q := -2) (by omega) U s idx2_02 x,
      koszulDiff_eval (p := -3) (q := -2) (by omega) U s idx2_12 x,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      dif_neg (by simp [idx2_01] : ¬ (0 : Fin 3) ∉ idx2_01.1),
      dif_neg (by simp [idx2_01] : ¬ (1 : Fin 3) ∉ idx2_01.1),
      dif_pos (by simp [idx2_01] : (2 : Fin 3) ∉ idx2_01.1),
      dif_neg (by simp [idx2_02] : ¬ (0 : Fin 3) ∉ idx2_02.1),
      dif_pos (by simp [idx2_02] : (1 : Fin 3) ∉ idx2_02.1),
      dif_neg (by simp [idx2_02] : ¬ (2 : Fin 3) ∉ idx2_02.1),
      dif_pos (by simp [idx2_12] : (0 : Fin 3) ∉ idx2_12.1),
      dif_neg (by simp [idx2_12] : ¬ (1 : Fin 3) ∉ idx2_12.1),
      dif_neg (by simp [idx2_12] : ¬ (2 : Fin 3) ∉ idx2_12.1),
      s01_2, s02_1, s12_0, smul_one_stalk, smul_neg1_stalk, smul_one_stalk,
      ins_2_idx2_01,
      ins_1_idx2_02,
      ins_0_idx2_12]
    simp only [fEx_0, fEx_1, fEx_2, map_add, map_mul, zero_add, add_zero]; ring

private lemma K2_d_neg1_0 (e : ℕ) : (K2 e).obj.d (-1) 0 = K2d1 e := by
  have h : (K2 e).obj.d (-1) 0 =
      eqToHom (by rfl) ≫ K2d1 e ≫ eqToHom (by rfl) := by
    unfold K2; dsimp only
    rw [dif_neg (by omega), dif_pos ⟨rfl, rfl⟩]
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

private lemma K2_d_neg2_neg1 (e : ℕ) : (K2 e).obj.d (-2) (-1) = K2d2 e := by
  have h : (K2 e).obj.d (-2) (-1) =
      eqToHom (by rfl) ≫ K2d2 e ≫ eqToHom (by rfl) := by
    unfold K2; dsimp only
    rw [dif_pos ⟨rfl, rfl⟩]
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

private lemma biprod_map_id_eq {A B : Sh (projSpace 3)} :
    biprod.map (𝟙 A) (𝟙 B) = 𝟙 (A ⊞ B) := by
  apply biprod.hom_ext <;> simp

private lemma koszulSplitXIso_0 :
    (koszulSplitXIso 0).hom =
      splitIso0.hom ≫ biprod.inr ≫
        (HomologicalComplex.biprodXIso ((K2 2).obj⟦(1 : ℤ)⟧) (K2 0).obj 0).inv := by
  have h : koszulSplitXIso 0 =
      eqToIso (by rfl) ≪≫ splitIso0 ≪≫
        biprodZeroLeft (isZero_K2_other 2 1 (by omega) (by omega) (by omega)) ≪≫
        biprod.mapIso (Iso.refl _) (eqToIso (by rfl)) ≪≫
        (HomologicalComplex.biprodXIso ((K2 2).obj⟦(1 : ℤ)⟧) (K2 0).obj 0).symm := by
    unfold koszulSplitXIso; rw [dif_pos rfl]; rfl
  refine (congrArg Iso.hom h).trans ?_
  dsimp only [Iso.trans_hom, eqToIso.hom, eqToHom_refl, biprod.mapIso_hom, Iso.refl_hom,
    biprodZeroLeft, Iso.symm_hom]
  exact (Category.id_comp _).trans (congrArg (splitIso0.hom ≫ ·)
    (congrArg (biprod.inr ≫ ·)
      ((congrArg (· ≫ _) biprod_map_id_eq).trans (Category.id_comp _))))

private lemma koszulSplitXIso_neg1 :
    (koszulSplitXIso (-1)).hom =
      splitIso1.hom ≫
        (HomologicalComplex.biprodXIso ((K2 2).obj⟦(1 : ℤ)⟧) (K2 0).obj (-1)).inv := by
  have h : koszulSplitXIso (-1) =
      eqToIso (by rfl) ≪≫ splitIso1 ≪≫
        biprod.mapIso (eqToIso (by rfl)) (eqToIso (by rfl)) ≪≫
        (HomologicalComplex.biprodXIso ((K2 2).obj⟦(1 : ℤ)⟧) (K2 0).obj (-1)).symm := by
    unfold koszulSplitXIso; rw [dif_neg (by omega), dif_pos rfl]; rfl
  refine (congrArg Iso.hom h).trans ?_
  dsimp only [Iso.trans_hom, eqToIso.hom, eqToHom_refl, biprod.mapIso_hom, Iso.symm_hom]
  exact (Category.id_comp _).trans (congrArg (splitIso1.hom ≫ ·)
    ((congrArg (· ≫ _) biprod_map_id_eq).trans (Category.id_comp _)))

private lemma koszulSplitXIso_neg2 :
    (koszulSplitXIso (-2)).hom =
      splitIso2.hom ≫
        (HomologicalComplex.biprodXIso ((K2 2).obj⟦(1 : ℤ)⟧) (K2 0).obj (-2)).inv := by
  have h : koszulSplitXIso (-2) =
      eqToIso (by rfl) ≪≫ splitIso2 ≪≫
        biprod.mapIso (eqToIso (by rfl)) (eqToIso (by rfl)) ≪≫
        (HomologicalComplex.biprodXIso ((K2 2).obj⟦(1 : ℤ)⟧) (K2 0).obj (-2)).symm := by
    unfold koszulSplitXIso; rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]; rfl
  refine (congrArg Iso.hom h).trans ?_
  dsimp only [Iso.trans_hom, eqToIso.hom, eqToHom_refl, biprod.mapIso_hom, Iso.symm_hom]
  exact (Category.id_comp _).trans (congrArg (splitIso2.hom ≫ ·)
    ((congrArg (· ≫ _) biprod_map_id_eq).trans (Category.id_comp _)))

private lemma iso_trans_neg3_rfl {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞]
    {A B₀ B C C' D : 𝒞} (hB : B₀ = B) (f : B ≅ C) (hz : IsZero D) (hC : C = C')
    (g : A ≅ C' ⊞ D) :
    (eqToIso hB ≪≫ f ≪≫ biprodZeroRight hz ≪≫
      biprod.mapIso (eqToIso hC) (Iso.refl D) ≪≫ g.symm).hom =
      eqToHom hB ≫ f.hom ≫ eqToHom hC ≫ biprod.inl ≫ g.inv := by
  subst hB; subst hC; simp [biprodZeroRight]

private lemma koszulSplitXIso_neg3 :
    (koszulSplitXIso (-3)).hom =
      splitIso3.hom ≫ biprod.inl ≫
        (HomologicalComplex.biprodXIso ((K2 2).obj⟦(1 : ℤ)⟧) (K2 0).obj (-3)).inv := by
  have hB : koszulTerm 3 dEx (-3) = koszulTerm 3 dEx (-3) := rfl
  have hC : oTwist 3 4 = ((K2 2).obj⟦(1 : ℤ)⟧).X (-3) := rfl
  have hz : IsZero ((K2 0).obj.X (-3)) :=
    isZero_K2_other 0 (-3) (by omega) (by omega) (by omega)
  let g := HomologicalComplex.biprodXIso ((K2 2).obj⟦(1 : ℤ)⟧) (K2 0).obj (-3)
  have h : koszulSplitXIso (-3) =
      eqToIso hB ≪≫ splitIso3 ≪≫ biprodZeroRight hz ≪≫
        biprod.mapIso (eqToIso hC) (Iso.refl _) ≪≫ g.symm := by
    unfold koszulSplitXIso
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos rfl]; rfl
  have h1 := iso_trans_neg3_rfl hB splitIso3 hz hC g
  have h2 : eqToHom hC ≫ biprod.inl ≫ g.inv = biprod.inl ≫ g.inv :=
    Category.id_comp (biprod.inl ≫ g.inv)
  have h3 : eqToHom hB ≫ splitIso3.hom ≫ eqToHom hC ≫ biprod.inl ≫ g.inv =
      splitIso3.hom ≫ biprod.inl ≫ g.inv :=
    (Category.id_comp _).trans (congrArg (splitIso3.hom ≫ ·) h2)
  exact (congrArg Iso.hom h).trans (h1.trans h3)

private lemma mid_iso_eq {A B₁ B₂ C D E : Sh (projSpace 3)}
    (u : A ⟶ B₁) (e₁ : C ≅ B₁) (e₂ : D ≅ B₂) (m : B₁ ⟶ B₂) (v : A ⟶ E) (w : E ⟶ B₂)
    (h1 : u ≫ m = v ≫ w) :
    (u ≫ e₁.inv) ≫ (e₁.hom ≫ m ≫ e₂.inv) = v ≫ (w ≫ e₂.inv) := by
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, h1, Category.assoc]

private lemma S1_d_neg2 : ((K2 2).obj⟦(1 : ℤ)⟧).d (-2) (-1) = -K2d1 2 := by
  change (1 : ℤ).negOnePow • (K2 2).obj.d (-1) 0 = -K2d1 2
  rw [show (1 : ℤ).negOnePow = -1 from rfl, Units.neg_smul, one_smul, K2_d_neg1_0 2]; rfl

private lemma S1_d_neg3 : ((K2 2).obj⟦(1 : ℤ)⟧).d (-3) (-2) = -K2d2 2 := by
  change (1 : ℤ).negOnePow • (K2 2).obj.d (-2) (-1) = -K2d2 2
  rw [show (1 : ℤ).negOnePow = -1 from rfl, Units.neg_smul, one_smul, K2_d_neg2_neg1 2]; rfl

private lemma biprod_complex_d (S1 S0 : CochainComplex (Sh (projSpace 3)) ℤ) (a b : ℤ) :
    (S1 ⊞ S0).d a b =
      (HomologicalComplex.biprodXIso S1 S0 a).hom ≫
        biprod.map (S1.d a b) (S0.d a b) ≫
        (HomologicalComplex.biprodXIso S1 S0 b).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  apply biprod.hom_ext
  · rw [Category.assoc, HomologicalComplex.biprodXIso_hom_fst, Category.assoc,
      biprod.map_fst, HomologicalComplex.biprodXIso_hom_fst_assoc]
    exact ((biprod.fst : S1 ⊞ S0 ⟶ S1).comm a b).symm
  · rw [Category.assoc, HomologicalComplex.biprodXIso_hom_snd, Category.assoc,
      biprod.map_snd, HomologicalComplex.biprodXIso_hom_snd_assoc]
    exact ((biprod.snd : S1 ⊞ S0 ⟶ S0).comm a b).symm

private lemma koszulSplit_comm_neg1 :
    (koszulSplitXIso (-1)).hom ≫
        ((K2 2).obj⟦(1 : ℤ)⟧ ⊞ (K2 0).obj).d (-1) 0 =
      koszulDiff 3 dEx fEx hfEx (-1) 0 ≫ (koszulSplitXIso 0).hom := by
  let S1 : CochainComplex (Sh (projSpace 3)) ℤ := (K2 2).obj⟦(1 : ℤ)⟧
  let S0 : CochainComplex (Sh (projSpace 3)) ℤ := (K2 0).obj
  let eB (a : ℤ) := HomologicalComplex.biprodXIso S1 S0 a
  have hS1z : S1.d (-1) 0 = (0 : oTwist 3 2 ⟶ ⊥_ _) := initialIsInitial.isZero.eq_of_tgt _ _
  have hR : (S1 ⊞ S0).d (-1) 0 =
      (eB (-1)).hom ≫ biprod.map (0 : oTwist 3 2 ⟶ ⊥_ _) (K2d1 0) ≫ (eB 0).inv :=
    (biprod_complex_d S1 S0 (-1) 0).trans
      (congrArg ((eB (-1)).hom ≫ ·) (congrArg (· ≫ (eB 0).inv)
        (congrArg₂ biprod.map hS1z (K2_d_neg1_0 0))))
  exact (congrArg₂ (· ≫ ·) koszulSplitXIso_neg1 hR).trans
    ((mid_iso_eq splitIso1.hom (eB (-1)) (eB 0) _ (koszulDiff 3 dEx fEx hfEx (-1) 0)
        (splitIso0.hom ≫ biprod.inr) koszulSplit_d1).trans
      (congrArg (koszulDiff 3 dEx fEx hfEx (-1) 0 ≫ ·)
        ((Category.assoc splitIso0.hom biprod.inr (eB 0).inv).trans koszulSplitXIso_0.symm)))

private lemma koszulSplit_comm_neg2 :
    (koszulSplitXIso (-2)).hom ≫
        ((K2 2).obj⟦(1 : ℤ)⟧ ⊞ (K2 0).obj).d (-2) (-1) =
      koszulDiff 3 dEx fEx hfEx (-2) (-1) ≫ (koszulSplitXIso (-1)).hom := by
  let S1 : CochainComplex (Sh (projSpace 3)) ℤ := (K2 2).obj⟦(1 : ℤ)⟧
  let S0 : CochainComplex (Sh (projSpace 3)) ℤ := (K2 0).obj
  let eB (a : ℤ) := HomologicalComplex.biprodXIso S1 S0 a
  have hR : (S1 ⊞ S0).d (-2) (-1) =
      (eB (-2)).hom ≫ biprod.map (-K2d1 2) (K2d2 0) ≫ (eB (-1)).inv :=
    (biprod_complex_d S1 S0 (-2) (-1)).trans
      (congrArg ((eB (-2)).hom ≫ ·) (congrArg (· ≫ (eB (-1)).inv)
        (congrArg₂ biprod.map S1_d_neg2 (K2_d_neg2_neg1 0))))
  exact (congrArg₂ (· ≫ ·) koszulSplitXIso_neg2 hR).trans
    ((mid_iso_eq splitIso2.hom (eB (-2)) (eB (-1)) _ (koszulDiff 3 dEx fEx hfEx (-2) (-1))
        splitIso1.hom koszulSplit_d2).trans
      (congrArg (koszulDiff 3 dEx fEx hfEx (-2) (-1) ≫ ·) koszulSplitXIso_neg1.symm))

private lemma koszulSplit_comm_neg3 :
    (koszulSplitXIso (-3)).hom ≫
        ((K2 2).obj⟦(1 : ℤ)⟧ ⊞ (K2 0).obj).d (-3) (-2) =
      koszulDiff 3 dEx fEx hfEx (-3) (-2) ≫ (koszulSplitXIso (-2)).hom := by
  let S1 : CochainComplex (Sh (projSpace 3)) ℤ := (K2 2).obj⟦(1 : ℤ)⟧
  let S0 : CochainComplex (Sh (projSpace 3)) ℤ := (K2 0).obj
  let eB (a : ℤ) := HomologicalComplex.biprodXIso S1 S0 a
  have hdS0 : S0.d (-3) (-2) = (0 : ⊥_ _ ⟶ oTwist 3 2) := initialIsInitial.isZero.eq_of_src _ _
  have hR : (S1 ⊞ S0).d (-3) (-2) =
      (eB (-3)).hom ≫ biprod.map (-K2d2 2) (0 : ⊥_ _ ⟶ oTwist 3 2) ≫ (eB (-2)).inv :=
    (biprod_complex_d S1 S0 (-3) (-2)).trans
      (congrArg ((eB (-3)).hom ≫ ·) (congrArg (· ≫ (eB (-2)).inv)
        (congrArg₂ biprod.map S1_d_neg3 hdS0)))
  have hL : (koszulSplitXIso (-3)).hom = (splitIso3.hom ≫ biprod.inl) ≫ (eB (-3)).inv :=
    koszulSplitXIso_neg3.trans (Category.assoc splitIso3.hom biprod.inl (eB (-3)).inv).symm
  have hd3' : (splitIso3.hom ≫ biprod.inl) ≫ biprod.map (-K2d2 2) (0 : ⊥_ _ ⟶ oTwist 3 2) =
      koszulDiff 3 dEx fEx hfEx (-3) (-2) ≫ splitIso2.hom :=
    (Category.assoc splitIso3.hom biprod.inl _).trans koszulSplit_d3
  exact (congrArg₂ (· ≫ ·) hL hR).trans
    ((mid_iso_eq (splitIso3.hom ≫ biprod.inl) (eB (-3)) (eB (-2)) _
        (koszulDiff 3 dEx fEx hfEx (-3) (-2)) splitIso2.hom hd3').trans
      (congrArg (koszulDiff 3 dEx fEx hfEx (-3) (-2) ≫ ·) koszulSplitXIso_neg2.symm))

noncomputable def koszulSplitIso :
    (koszulComplex 3 dEx fEx hfEx).obj ≅
      (plusBiprod (projSpace 3) (plusShift1 (projSpace 3) (K2 2)) (K2 0)).obj :=
  HomologicalComplex.Hom.isoOfComponents koszulSplitXIso fun p q hpq => by
    change p + 1 = q at hpq
    by_cases h1 : p = -1
    · have hq : q = 0 := by omega
      subst h1; subst hq; exact koszulSplit_comm_neg1
    · by_cases h2 : p = -2
      · have hq : q = -1 := by omega
        subst h2; subst hq; exact koszulSplit_comm_neg2
      · by_cases h3 : p = -3
        · have hq : q = -2 := by omega
          subst h3; subst hq; exact koszulSplit_comm_neg3
        · by_cases h0 : p = 0
          · subst h0
            have hq : q = 1 := by omega
            subst hq
            exact (IsZero.of_iso (isZero_koszul_other 1 (by omega) (by omega) (by omega) (by omega))
              (koszulSplitXIso 1).symm).eq_of_tgt _ _
          · exact (isZero_koszul_other p h0 h1 h2 h3).eq_of_src _ _

noncomputable instance coordGradedAlg (n : ℕ) : GradedAlgebra (coordGrading n) :=
  MvPolynomial.gradedAlgebra

lemma loc_mk_eq_zero_iff {R : Type*} [CommRing R] {M : Submonoid R} (a : R) (b : M) :
    Localization.mk a b = 0 ↔ ∃ c : M, c.1 * a = 0 := by
  rw [← Localization.mk_zero (1 : M), Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  simp

lemma finsupp_prod_four {M : Type*} [CommMonoid M] (p : Fin (3 + 1) →₀ ℕ)
    (f : Fin (3 + 1) → M) :
    p.prod (fun i k => f i ^ k) = f 0 ^ p 0 * f 1 ^ p 1 * f 2 ^ p 2 * f 3 ^ p 3 := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact Fin.prod_univ_four fun i : Fin 4 => f i ^ p i

lemma finsupp_prod_two {M : Type*} [CommMonoid M] (p : Fin (1 + 1) →₀ ℕ)
    (f : Fin (1 + 1) → M) :
    p.prod (fun i k => f i ^ k) = f 0 ^ p 0 * f 1 ^ p 1 := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact Fin.prod_univ_two fun i : Fin 2 => f i ^ p i

/-! ### 3. Graded projection `ℂ[x₀,x₁,x₂,x₃] ↠ ℂ[y₀,y₁]` and closed immersion `ιEx : ℙ¹ ⟶ ℙ³` -/

noncomputable def piAlg : CoordRing 3 →ₐ[ℂ] CoordRing 1 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0, 0]

noncomputable def incAlg : CoordRing 1 →ₐ[ℂ] CoordRing 3 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]

lemma piAlg_X0 : piAlg (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [piAlg]
lemma piAlg_X1 : piAlg (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [piAlg]
lemma piAlg_X2 : piAlg (MvPolynomial.X 2) = 0 := by simp [piAlg]
lemma piAlg_X3 : piAlg (MvPolynomial.X 3) = 0 := by simp [piAlg]

lemma piAlg_incAlg (g : CoordRing 1) : piAlg (incAlg g) = g := by
  change (piAlg.comp incAlg) g = AlgHom.id ℂ (CoordRing 1) g
  congr 1; apply MvPolynomial.algHom_ext; intro i
  fin_cases i <;> simp [piAlg, incAlg]

lemma weight_one_eq_sum {n : ℕ} (p : Fin (n + 1) →₀ ℕ) :
    (Finsupp.weight 1) p = ∑ k : Fin (n + 1), p k := by
  change (Finsupp.linearCombination ℕ (1 : Fin (n + 1) → ℕ)) p = _
  simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype]

lemma piAlg_isHomogeneous {g : CoordRing 3} {m : ℕ} (hg : g.IsHomogeneous m) :
    (piAlg g).IsHomogeneous m := by
  rw [g.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p hp => ?_
  have hsum : p 0 + p 1 + p 2 + p 3 = m := by
    have hdeg := hg (MvPolynomial.mem_support_iff.mp hp)
    rw [weight_one_eq_sum, Fin.sum_univ_four] at hdeg
    omega
  dsimp only [piAlg]
  rw [MvPolynomial.aeval_monomial, finsupp_prod_four, MvPolynomial.algebraMap_eq]
  change (MvPolynomial.C (g.coeff p) *
    ((MvPolynomial.X 0 : CoordRing 1) ^ p 0 * MvPolynomial.X 1 ^ p 1 *
      (0 : CoordRing 1) ^ p 2 * (0 : CoordRing 1) ^ p 3)).IsHomogeneous m
  by_cases h2 : p 2 = 0
  · by_cases h3 : p 3 = 0
    · rw [h2, h3, pow_zero, mul_one, mul_one]
      have hm' : p 0 + p 1 = m := by omega
      rw [← hm']
      have hx01 : ((MvPolynomial.X 0 : CoordRing 1) ^ p 0 *
          MvPolynomial.X 1 ^ p 1).IsHomogeneous (p 0 + p 1) := by
        simpa [one_mul] using ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow (p 0)).mul
          ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow (p 1))
      exact hx01.C_mul _
    · rw [zero_pow h3, mul_zero, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ m
  · rw [zero_pow h2, mul_zero, zero_mul, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ m

lemma incAlg_isHomogeneous {g : CoordRing 1} {m : ℕ} (hg : g.IsHomogeneous m) :
    (incAlg g).IsHomogeneous m := by
  rw [g.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p hp => ?_
  have hdeg : p 0 + p 1 = m := by
    have h := hg (MvPolynomial.mem_support_iff.mp hp)
    rwa [weight_one_eq_sum, Fin.sum_univ_two] at h
  dsimp only [incAlg]
  rw [MvPolynomial.aeval_monomial, finsupp_prod_two, MvPolynomial.algebraMap_eq, ← hdeg]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hx01 : ((MvPolynomial.X 0 : CoordRing 3) ^ p 0 *
      MvPolynomial.X 1 ^ p 1).IsHomogeneous (p 0 + p 1) := by
    simpa [one_mul] using ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 4)).pow (p 0)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 4)).pow (p 1))
  exact hx01.C_mul _

lemma ker_piAlg_homog {g : CoordRing 3} {m : ℕ} (hg : g.IsHomogeneous (m + 1))
    (h0 : piAlg g = 0) :
    ∃ q₂ q₃ : CoordRing 3, q₂.IsHomogeneous m ∧ q₃.IsHomogeneous m ∧
      g = MvPolynomial.X 2 * q₂ + MvPolynomial.X 3 * q₃ := by
  let S2 := g.support.filter fun p => p 2 ≠ 0
  let S3 := g.support.filter fun p => p 2 = 0 ∧ p 3 ≠ 0
  let S0 := g.support.filter fun p => p 2 = 0 ∧ p 3 = 0
  let q₂ : CoordRing 3 := ∑ p ∈ S2, MvPolynomial.monomial (p - Finsupp.single 2 1) (g.coeff p)
  let q₃ : CoordRing 3 := ∑ p ∈ S3, MvPolynomial.monomial (p - Finsupp.single 3 1) (g.coeff p)
  have hmon_factor : ∀ (i : Fin 4) (p : Fin 4 →₀ ℕ), p i ≠ 0 →
      MvPolynomial.X i * MvPolynomial.monomial (p - Finsupp.single i 1) (g.coeff p) =
        MvPolynomial.monomial p (g.coeff p) := fun i p hpi => by
    change MvPolynomial.monomial (Finsupp.single i 1) 1 * _ = _
    rw [MvPolynomial.monomial_mul, one_mul, add_comm,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hpi))]
  have hmon_deg : ∀ (i : Fin 4) (p : Fin 4 →₀ ℕ), p ∈ g.support → p i ≠ 0 →
      (MvPolynomial.monomial (p - Finsupp.single i 1) (g.coeff p)).IsHomogeneous m := by
    intro i p hp hpi
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    have hdeg := hg (MvPolynomial.mem_support_iff.mp hp)
    have heq : p = (p - Finsupp.single i 1) + Finsupp.single i 1 :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hpi))).symm
    rw [heq, map_add, weight_one_eq_sum (Finsupp.single i 1)] at hdeg
    simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hdeg
    have hw : (Finsupp.weight 1) (p - Finsupp.single i 1) = m := by omega
    rwa [Finsupp.degree_eq_weight_one]
  have hq₂ : q₂.IsHomogeneous m := MvPolynomial.IsHomogeneous.sum _ _ _ fun p hp => by
    rw [Finset.mem_filter] at hp; exact hmon_deg 2 p hp.1 hp.2
  have hq₃ : q₃.IsHomogeneous m := MvPolynomial.IsHomogeneous.sum _ _ _ fun p hp => by
    rw [Finset.mem_filter] at hp; exact hmon_deg 3 p hp.1 hp.2.2
  have hrem_eq : ∑ p ∈ S0, MvPolynomial.monomial p (g.coeff p) =
      incAlg (piAlg (∑ p ∈ S0, MvPolynomial.monomial p (g.coeff p))) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨_, hp2, hp3⟩ := Finset.mem_filter.mp hp
    have hpi : piAlg (MvPolynomial.monomial p (g.coeff p)) =
        MvPolynomial.C (g.coeff p) * (MvPolynomial.X 0 ^ p 0 * MvPolynomial.X 1 ^ p 1) := by
      dsimp only [piAlg]
      rw [MvPolynomial.aeval_monomial, finsupp_prod_four, MvPolynomial.algebraMap_eq,
        hp2, hp3, pow_zero, pow_zero, mul_one, mul_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hpi, map_mul, map_mul, map_pow, map_pow]
    dsimp only [incAlg]
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.monomial_eq, finsupp_prod_four,
      hp2, hp3, pow_zero, pow_zero, mul_one, mul_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsplit : g = MvPolynomial.X 2 * q₂ + MvPolynomial.X 3 * q₃ +
      ∑ p ∈ S0, MvPolynomial.monomial p (g.coeff p) := by
    simp only [q₂, q₃, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun p hp => hmon_factor 2 p (Finset.mem_filter.mp hp).2,
        Finset.sum_congr rfl fun p hp => hmon_factor 3 p (Finset.mem_filter.mp hp).2.2]
    conv_lhs => rw [g.as_sum]
    rw [← Finset.sum_filter_add_sum_filter_not g.support (fun p => p 2 ≠ 0), add_assoc]
    congr 1
    have hnot : g.support.filter (fun p => ¬ p 2 ≠ 0) = g.support.filter (fun p => p 2 = 0) :=
      Finset.filter_congr fun _ _ => not_not
    rw [hnot, ← Finset.sum_filter_add_sum_filter_not _ (fun p => p 3 ≠ 0),
      Finset.filter_filter, Finset.filter_filter]
    congr 1
    exact Finset.sum_congr
      (Finset.filter_congr fun _ _ => and_congr_right fun _ => not_not) fun _ _ => rfl
  have hpi_rem : piAlg (∑ p ∈ S0, MvPolynomial.monomial p (g.coeff p)) = 0 := by
    have := congrArg piAlg hsplit
    simpa [h0, map_add, map_mul, piAlg_X2, piAlg_X3] using this.symm
  refine ⟨q₂, q₃, hq₂, hq₃, ?_⟩
  rw [hsplit, hrem_eq, hpi_rem, map_zero, add_zero]

lemma isHomogeneous_of_X_mul {n m : ℕ} (i : Fin (n + 1)) {u : CoordRing n}
    (h : (MvPolynomial.X i * u).IsHomogeneous (m + 1)) : u.IsHomogeneous m := by
  intro p hp
  have hsupp : MvPolynomial.coeff (Finsupp.single i 1 + p) (MvPolynomial.X i * u) ≠ 0 := by
    rwa [MvPolynomial.coeff_X_mul]
  have hdeg := h hsupp
  rw [map_add, weight_one_eq_sum (Finsupp.single i 1)] at hdeg
  simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hdeg
  omega

noncomputable def piGraded : (coordGrading 3) →+*ᵍ (coordGrading 1) :=
  { toRingHom := piAlg.toRingHom
    map_mem := fun hg => piAlg_isHomogeneous hg }

lemma piGraded_irrelevant :
    (HomogeneousIdeal.irrelevant (coordGrading 1)).toIdeal ≤
      (HomogeneousIdeal.irrelevant (coordGrading 3)).toIdeal.map piGraded := by
  intro g hg
  rw [← DirectSum.sum_support_decompose (coordGrading 1) g]
  refine Ideal.sum_mem _ fun m hm => ?_
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : DirectSum.decompose (coordGrading 1) g 0 = 0 :=
      Subtype.ext ((HomogeneousIdeal.mem_irrelevant_iff (coordGrading 1) g).mp hg)
    exact (DFinsupp.mem_support_iff.mp hm h0).elim
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
    let gm := (DirectSum.decompose (coordGrading 1) g m : CoordRing 1)
    have hgm : gm.IsHomogeneous m := (DirectSum.decompose (coordGrading 1) g m).2
    have hmem : incAlg gm ∈ (HomogeneousIdeal.irrelevant (coordGrading 3)).toIdeal :=
      HomogeneousIdeal.mem_irrelevant_of_mem (coordGrading 3) hpos (incAlg_isHomogeneous hgm)
    simpa [gm, show piGraded (incAlg gm) = gm from piAlg_incAlg gm] using
      Ideal.mem_map_of_mem piGraded hmem

noncomputable def iotaEx : projSpace 1 ⟶ projSpace 3 :=
  Proj.map piGraded piGraded_irrelevant

lemma iotaEx_base_ideal (y : projSpace 1) :
    (iotaEx.base y).asHomogeneousIdeal.toIdeal =
      Ideal.comap piAlg.toRingHom y.asHomogeneousIdeal.toIdeal := rfl

lemma exists_coord_notMem (n : ℕ) (x : projSpace n) :
    ∃ i : Fin (n + 1), MvPolynomial.X i ∈ primeComplOf n x := by
  by_contra h
  push Not at h
  apply x.not_irrelevant_le
  intro g hg
  have h0 : g.coeff 0 = 0 := by
    have hdec : (DirectSum.decompose (coordGrading n) g 0 : CoordRing n) = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff (coordGrading n) g).mp hg
    conv_lhs => rw [← DirectSum.sum_support_decompose (coordGrading n) g]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm0 : m = 0
    · subst hm0; rw [hdec, MvPolynomial.coeff_zero]
    · by_contra hc
      exact hm0 ((DirectSum.decompose (coordGrading n) g m).2 hc).symm
  rw [g.as_sum]
  refine Ideal.sum_mem _ fun p hp => ?_
  have hpne : p ≠ 0 := fun hp0 => MvPolynomial.mem_support_iff.mp hp (hp0 ▸ h0)
  have ⟨i, hpi⟩ : ∃ i, p i ≠ 0 := by
    by_contra hall; push Not at hall; exact hpne (Finsupp.ext hall)
  have hxi : MvPolynomial.X i ∈ x.asHomogeneousIdeal.toIdeal := Classical.not_not.mp (h i)
  have hmon : MvPolynomial.monomial p (g.coeff p) =
      MvPolynomial.X i * MvPolynomial.monomial (p - Finsupp.single i 1) (g.coeff p) := by
    change _ = MvPolynomial.monomial (Finsupp.single i 1) 1 * _
    rw [MvPolynomial.monomial_mul, one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hpi))]
  rw [hmon]; exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ hxi

lemma range_iotaEx (x : projSpace 3)
    (hx2 : MvPolynomial.X 2 ∉ primeComplOf 3 x)
    (hx3 : MvPolynomial.X 3 ∉ primeComplOf 3 x) :
    ∃ y : projSpace 1, iotaEx.base y = x := by
  have h2 : (MvPolynomial.X 2 : CoordRing 3) ∈ x.asHomogeneousIdeal.toIdeal :=
    Classical.not_not.mp hx2
  have h3 : (MvPolynomial.X 3 : CoordRing 3) ∈ x.asHomogeneousIdeal.toIdeal :=
    Classical.not_not.mp hx3
  have hker : RingHom.ker piAlg.toRingHom ≤ x.asHomogeneousIdeal.toIdeal := by
    intro g hg
    have hgi : g - incAlg (piAlg g) = g := by rw [show piAlg g = 0 from hg, map_zero, sub_zero]
    rw [← hgi, g.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun p _ => ?_
    by_cases hp2 : p 2 = 0
    · by_cases hp3 : p 3 = 0
      · have heq : incAlg (piAlg (MvPolynomial.monomial p (g.coeff p))) =
            MvPolynomial.monomial p (g.coeff p) := by
          have hpi : piAlg (MvPolynomial.monomial p (g.coeff p)) =
              MvPolynomial.C (g.coeff p) * (MvPolynomial.X 0 ^ p 0 * MvPolynomial.X 1 ^ p 1) := by
            dsimp only [piAlg]
            rw [MvPolynomial.aeval_monomial, finsupp_prod_four, MvPolynomial.algebraMap_eq,
              hp2, hp3, pow_zero, pow_zero, mul_one, mul_one]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hpi, map_mul, map_mul, map_pow, map_pow]
          dsimp only [incAlg]
          rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
            MvPolynomial.aeval_X, MvPolynomial.monomial_eq, finsupp_prod_four,
            hp2, hp3, pow_zero, pow_zero, mul_one, mul_one]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [heq, sub_self]; exact zero_mem _
      · have hpi0 : piAlg (MvPolynomial.monomial p (g.coeff p)) = 0 := by
          dsimp only [piAlg]; rw [MvPolynomial.aeval_monomial, finsupp_prod_four]
          simp [zero_pow hp3]
        rw [hpi0, map_zero, sub_zero]
        have hf : MvPolynomial.monomial p (g.coeff p) =
            MvPolynomial.X 3 * MvPolynomial.monomial (p - Finsupp.single 3 1) (g.coeff p) := by
          change _ = MvPolynomial.monomial (Finsupp.single 3 1) 1 * _
          rw [MvPolynomial.monomial_mul, one_mul,
            add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hp3))]
        rw [hf]; exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ h3
    · have hpi0 : piAlg (MvPolynomial.monomial p (g.coeff p)) = 0 := by
        dsimp only [piAlg]; rw [MvPolynomial.aeval_monomial, finsupp_prod_four]
        simp [zero_pow hp2]
      rw [hpi0, map_zero, sub_zero]
      have hf : MvPolynomial.monomial p (g.coeff p) =
          MvPolynomial.X 2 * MvPolynomial.monomial (p - Finsupp.single 2 1) (g.coeff p) := by
        change _ = MvPolynomial.monomial (Finsupp.single 2 1) 1 * _
        rw [MvPolynomial.monomial_mul, one_mul,
          add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hp2))]
      rw [hf]; exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ h2
  let J : Ideal (CoordRing 1) := Ideal.comap incAlg.toRingHom x.asHomogeneousIdeal.toIdeal
  have hcomap : Ideal.comap piAlg.toRingHom J = x.asHomogeneousIdeal.toIdeal := by
    ext g
    change incAlg (piAlg g) ∈ x.asHomogeneousIdeal.toIdeal ↔ g ∈ x.asHomogeneousIdeal.toIdeal
    have hdiff : g - incAlg (piAlg g) ∈ x.asHomogeneousIdeal.toIdeal :=
      hker (by change piAlg (g - incAlg (piAlg g)) = 0; rw [map_sub, piAlg_incAlg, sub_self])
    constructor
    · intro h; have := x.asHomogeneousIdeal.toIdeal.add_mem hdiff h; rwa [sub_add_cancel] at this
    · intro h; have := x.asHomogeneousIdeal.toIdeal.sub_mem h hdiff; rwa [sub_sub_cancel] at this
  have hJhom : J.IsHomogeneous (coordGrading 1) := by
    intro m g hg
    change incAlg ((DirectSum.decompose (coordGrading 1) g m : CoordRing 1)) ∈
      x.asHomogeneousIdeal.toIdeal
    have hgx : incAlg g ∈ x.asHomogeneousIdeal.toIdeal := hg
    have hhom := x.asHomogeneousIdeal.isHomogeneous m hgx
    have hdec : (DirectSum.decompose (coordGrading 3) (incAlg g) m : CoordRing 3) =
        incAlg (DirectSum.decompose (coordGrading 1) g m : CoordRing 1) := by
      let S := (DirectSum.decompose (coordGrading 1) g).support
      have hsum : incAlg g = ∑ i ∈ S,
          incAlg (DirectSum.decompose (coordGrading 1) g i : CoordRing 1) := by
        rw [← map_sum]; congr 1
        exact (DirectSum.sum_support_decompose (coordGrading 1) g).symm
      have hdm : ∀ (k : ℕ) (u : CoordRing 3), u.IsHomogeneous k →
          (DirectSum.decompose (coordGrading 3) u m : CoordRing 3) = if k = m then u else 0 := by
        intro k u hu
        by_cases hkm : k = m
        · subst hkm; rw [if_pos rfl]
          exact DirectSum.decompose_of_mem_same (coordGrading 3) hu
        · rw [if_neg hkm]
          exact DirectSum.decompose_of_mem_ne (coordGrading 3) hu hkm
      have hdsum : ∀ T : Finset ℕ,
          (DirectSum.decompose (coordGrading 3)
            (∑ i ∈ T, incAlg (DirectSum.decompose (coordGrading 1) g i : CoordRing 1)) m :
            CoordRing 3) =
            ∑ i ∈ T, (DirectSum.decompose (coordGrading 3)
              (incAlg (DirectSum.decompose (coordGrading 1) g i : CoordRing 1)) m : CoordRing 3) :=
                by
        intro T; classical
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.decompose_add,
            DirectSum.add_apply, Submodule.coe_add, ih]
      rw [hsum, hdsum S, Finset.sum_congr rfl fun i _ =>
        hdm i _ (incAlg_isHomogeneous (DirectSum.decompose (coordGrading 1) g i).2)]
      by_cases hmS : m ∈ S
      · rw [Finset.sum_ite_eq' S m, if_pos hmS]
      · rw [Finset.sum_ite_eq' S m, if_neg hmS, DFinsupp.notMem_support_iff.mp hmS,
          Submodule.coe_zero, map_zero]
    rwa [← hdec]
  have hJprime : J.IsPrime := by
    have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    constructor
    · intro htop
      apply this.ne_top
      rw [eq_top_iff]; intro g _
      rw [← hcomap]; change g ∈ Ideal.comap _ J; rw [htop]; trivial
    · intro a b hab
      exact this.mem_or_mem (by simpa [J, map_mul] using hab)
  have hJirr : ¬ HomogeneousIdeal.irrelevant (coordGrading 1) ≤ ⟨J, hJhom⟩ := by
    intro hle
    obtain ⟨i, hi⟩ := exists_coord_notMem 3 x
    fin_cases i
    · have h0 : (MvPolynomial.X 0 : CoordRing 1) ∈ J :=
        hle (HomogeneousIdeal.mem_irrelevant_of_mem (coordGrading 1) one_pos
          (MvPolynomial.isHomogeneous_X ℂ 0))
      exact hi (by simpa [J, incAlg] using h0)
    · have h1 : (MvPolynomial.X 1 : CoordRing 1) ∈ J :=
        hle (HomogeneousIdeal.mem_irrelevant_of_mem (coordGrading 1) one_pos
          (MvPolynomial.isHomogeneous_X ℂ 1))
      exact hi (by simpa [J, incAlg] using h1)
    · exact hx2 hi
    · exact hx3 hi
  exact ⟨⟨⟨J, hJhom⟩, hJprime, hJirr⟩, ProjectiveSpectrum.ext (HomogeneousIdeal.ext hcomap)⟩

/-! ### 4. Standard affine charts, `IsClosedImmersion iotaEx`, `iotaEx.ker`, `IsIntegral`,
  `Smooth` -/

noncomputable def pbo (n : ℕ) (g : CoordRing n) : (projSpace n).Opens :=
  Proj.basicOpen (coordGrading n) g

lemma iSup_pbo_X (n : ℕ) : (⨆ i : Fin (n + 1), pbo n (MvPolynomial.X i)) = ⊤ :=
  top_le_iff.mp fun x _ => Opens.mem_iSup.mpr (exists_coord_notMem n x)

lemma isAffineOpen_pbo_X (n : ℕ) (i : Fin (n + 1)) :
    IsAffineOpen (pbo n (MvPolynomial.X i)) :=
  Proj.isAffineOpen_basicOpen (coordGrading n) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X ℂ i) one_pos

lemma awayMap_piGraded_surjective (i : Fin 4) :
    Function.Surjective
      (HomogeneousLocalization.Away.map piGraded (MvPolynomial.X i : CoordRing 3)) := by
  intro z
  obtain ⟨⟨m, ⟨a, ha⟩, ⟨b, hb⟩, hbm⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  have ⟨k, hbk⟩ := hbm
  dsimp at hbk
  have hcase : ∀ (j : Fin 4) (j' : Fin 2) (hpi : piAlg (MvPolynomial.X j) = MvPolynomial.X j')
      (hbk' : piAlg (MvPolynomial.X j) ^ k = b)
      (hbm' : b ∈ Submonoid.powers (piGraded (MvPolynomial.X j))),
      ∃ w : HomogeneousLocalization.Away (coordGrading 3) (MvPolynomial.X j),
        HomogeneousLocalization.Away.map piGraded (MvPolynomial.X j) w =
          HomogeneousLocalization.mk ⟨m, ⟨a, ha⟩, ⟨b, hb⟩, hbm'⟩ := by
    intro j j' hpi hbk' hbm'
    have hdeg : m = k := by
      rw [← hbk', hpi] at hb
      have hxk : (MvPolynomial.X j' ^ k : CoordRing 1).IsHomogeneous k := by
        simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ j').pow k
      exact MvPolynomial.IsHomogeneous.inj_right hb hxk
        (pow_ne_zero k (MvPolynomial.X_ne_zero j'))
    subst hdeg
    have hxj : (MvPolynomial.X j ^ m : CoordRing 3).IsHomogeneous m := by
      simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ j).pow m
    refine ⟨HomogeneousLocalization.mk ⟨m, ⟨incAlg a, incAlg_isHomogeneous ha⟩,
      ⟨MvPolynomial.X j ^ m, hxj⟩, pow_mem (Submonoid.mem_powers _) m⟩, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hnum : piAlg (incAlg a) = a := piAlg_incAlg a
    have hden : piAlg (MvPolynomial.X j ^ m) = b := (map_pow piAlg _ m).trans hbk'
    change Localization.mk (piAlg (incAlg a))
        ⟨piAlg (MvPolynomial.X j ^ m), hden.symm ▸ hbm'⟩ =
      Localization.mk a ⟨b, hbm'⟩
    simp [hnum, hden]
  fin_cases i
  · exact hcase 0 0 piAlg_X0 hbk hbm
  · exact hcase 1 1 piAlg_X1 hbk hbm
  · have hsub : Subsingleton
        (HomogeneousLocalization.Away (coordGrading 1) (piGraded (MvPolynomial.X 2))) :=
      HomogeneousLocalization.subsingleton _ (by
        change (0 : CoordRing 1) ∈ Submonoid.powers (piGraded (MvPolynomial.X 2))
        rw [show (piGraded (MvPolynomial.X 2) : CoordRing 1) = 0 from piAlg_X2]
        exact ⟨1, pow_one 0⟩)
    exact ⟨0, hsub.elim _ _⟩
  · have hsub : Subsingleton
        (HomogeneousLocalization.Away (coordGrading 1) (piGraded (MvPolynomial.X 3))) :=
      HomogeneousLocalization.subsingleton _ (by
        change (0 : CoordRing 1) ∈ Submonoid.powers (piGraded (MvPolynomial.X 3))
        rw [show (piGraded (MvPolynomial.X 3) : CoordRing 1) = 0 from piAlg_X3]
        exact ⟨1, pow_one 0⟩)
    exact ⟨0, hsub.elim _ _⟩

instance isClosedImmersion_iotaEx : IsClosedImmersion iotaEx := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun i : Fin 4 => pbo 3 (MvPolynomial.X i))
    (iSup_pbo_X 3) fun i => ?_
  have hcase01 : ∀ (j : Fin 4)
      (hj1 : (piGraded (MvPolynomial.X j)).IsHomogeneous 1),
      IsClosedImmersion (iotaEx ∣_ pbo 3 (MvPolynomial.X j)) := fun j hj1 => by
    have heq : iotaEx ⁻¹ᵁ pbo 3 (MvPolynomial.X j) = pbo 1 (piGraded (MvPolynomial.X j)) := by
      ext y; rfl
    let e0 : (iotaEx ⁻¹ᵁ pbo 3 (MvPolynomial.X j) : Scheme) ≅
        (pbo 1 (piGraded (MvPolynomial.X j)) : Scheme) :=
      (projSpace 1).isoOfEq heq
    let e3 : (pbo 3 (MvPolynomial.X j) : Scheme) ≅
        Spec (CommRingCat.of (HomogeneousLocalization.Away (coordGrading 3) (MvPolynomial.X j))) :=
      Proj.basicOpenIsoSpec (coordGrading 3) (MvPolynomial.X j)
        (MvPolynomial.isHomogeneous_X ℂ j) one_pos
    let e1 : (pbo 1 (piGraded (MvPolynomial.X j)) : Scheme) ≅
        Spec (CommRingCat.of
          (HomogeneousLocalization.Away (coordGrading 1) (piGraded (MvPolynomial.X j)))) :=
      Proj.basicOpenIsoSpec (coordGrading 1) (piGraded (MvPolynomial.X j)) hj1 one_pos
    let spMap := Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.Away.map piGraded (MvPolynomial.X j)))
    have : IsClosedImmersion spMap :=
      IsClosedImmersion.spec_of_surjective _ (awayMap_piGraded_surjective j)
    have : IsClosedImmersion e0.hom := inferInstance
    have : IsClosedImmersion e1.hom := inferInstance
    have : IsClosedImmersion e3.inv := inferInstance
    have hfac : (iotaEx ∣_ pbo 3 (MvPolynomial.X j)) =
        e0.hom ≫ e1.hom ≫ spMap ≫ e3.inv := by
      rw [← cancel_mono (pbo 3 (MvPolynomial.X j)).ι, morphismRestrict_ι]
      have haw := Proj.awayι_comp_map piGraded piGraded_irrelevant one_pos (MvPolynomial.X j)
        (MvPolynomial.isHomogeneous_X ℂ j)
      have h1 : e1.hom ≫ spMap ≫ e3.inv ≫ (pbo 3 (MvPolynomial.X j)).ι =
          (pbo 1 (piGraded (MvPolynomial.X j))).ι ≫ iotaEx := by
        rw [← Iso.eq_inv_comp e1]
        exact haw.symm
      simp only [Category.assoc]
      rw [h1, ← Category.assoc, Scheme.isoOfEq_hom_ι]
    rw [hfac]
    have : IsClosedImmersion (spMap ≫ e3.inv) := IsClosedImmersion.comp spMap e3.inv
    have : IsClosedImmersion (e1.hom ≫ spMap ≫ e3.inv) :=
      IsClosedImmersion.comp e1.hom (spMap ≫ e3.inv)
    exact IsClosedImmersion.comp e0.hom (e1.hom ≫ spMap ≫ e3.inv)
  have hcase23 : ∀ (j : Fin 4), piAlg (MvPolynomial.X j) = 0 →
      IsClosedImmersion (iotaEx ∣_ pbo 3 (MvPolynomial.X j)) := fun j hj0 => by
    have : IsEmpty (iotaEx ⁻¹ᵁ pbo 3 (MvPolynomial.X j) : Scheme) :=
      ⟨fun ⟨y, hy⟩ => hy (by
        change piAlg (MvPolynomial.X j) ∈ y.asHomogeneousIdeal.toIdeal
        rw [hj0]; exact y.asHomogeneousIdeal.toIdeal.zero_mem)⟩
    infer_instance
  fin_cases i
  · refine hcase01 0 ?_
    change (piAlg (MvPolynomial.X 0)).IsHomogeneous 1
    rw [piAlg_X0]; exact MvPolynomial.isHomogeneous_X ℂ 0
  · refine hcase01 1 ?_
    change (piAlg (MvPolynomial.X 1)).IsHomogeneous 1
    rw [piAlg_X1]; exact MvPolynomial.isHomogeneous_X ℂ 1
  · exact hcase23 2 piAlg_X2
  · exact hcase23 3 piAlg_X3

noncomputable instance awayP1Algebra (i : Fin 2) :
    Algebra ℂ (HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i)) :=
  RingHom.toAlgebra
    { toFun := fun c => HomogeneousLocalization.mk
        ⟨0, ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩,
          ⟨1, MvPolynomial.isHomogeneous_one _ _⟩, Submonoid.one_mem _⟩
      map_one' := by
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one]
      map_mul' := fun a b => by
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mul, Localization.mk_mul]
      map_zero' := by
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero,
          Localization.mk_zero]
      map_add' := fun a b => by
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_add,
          Localization.add_mk_self, map_add] }

noncomputable def awayP1FromPoly (i : Fin 2) :
    Polynomial ℂ →ₐ[ℂ] HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i) :=
  Polynomial.aeval (HomogeneousLocalization.mk
    ⟨1, ⟨MvPolynomial.X (1 - i), MvPolynomial.isHomogeneous_X ℂ (1 - i)⟩,
      ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩,
      Submonoid.mem_powers _⟩)

lemma awayP1FromPoly_bijective (i : Fin 2) : Function.Bijective (awayP1FromPoly i) := by
  let j : Fin 2 := 1 - i
  have hij : j ≠ i := fun h => by have := congrArg Fin.val h; fin_cases i <;> norm_num [j] at this
  let t : HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i) :=
    HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X ℂ j⟩,
      ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩, Submonoid.mem_powers _⟩
  let fromPoly : Polynomial ℂ →ₐ[ℂ]
      HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i) := awayP1FromPoly i
  let evalPoly : CoordRing 1 →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun k : Fin 2 => if k = i then 1 else Polynomial.X)
  have heval_i : evalPoly (MvPolynomial.X i) = 1 := by simp [evalPoly]
  have heval_j : evalPoly (MvPolynomial.X j) = Polynomial.X := by simp [evalPoly, hij]
  have htr : ∀ r : ℕ, (t ^ r).val =
      Localization.mk (MvPolynomial.X j ^ r)
        ⟨MvPolynomial.X i ^ r, pow_mem (Submonoid.mem_powers _) r⟩ := fun r => by
    induction r with
    | zero => simp [HomogeneousLocalization.val_one]
    | succ u ih =>
      rw [pow_succ, HomogeneousLocalization.val_mul, ih]
      simp [t, HomogeneousLocalization.val_mk, Localization.mk_mul, pow_succ]
  have hval_sum : ∀ {α : Type} (S : Finset α)
      (F : α → HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i)),
      (∑ x ∈ S, F x).val = ∑ x ∈ S, (F x).val := fun S F => by
    classical
    induction S using Finset.induction_on with
    | empty => simp [HomogeneousLocalization.val_zero]
    | insert u S hu ih =>
      rw [Finset.sum_insert hu, Finset.sum_insert hu, HomogeneousLocalization.val_add, ih]
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    have hsub : fromPoly (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    suffices ∀ q : Polynomial ℂ, fromPoly q = 0 → q = 0 from sub_eq_zero.mp (this _ hsub)
    intro q hq0
    let d := q.natDegree
    have hmul : (∑ r ∈ Finset.range (d + 1),
        MvPolynomial.C (q.coeff r) * MvPolynomial.X j ^ r * MvPolynomial.X i ^ (d - r)) = 0 := by
      have hval : (fromPoly q).val = Localization.mk
          (∑ r ∈ Finset.range (d + 1),
            MvPolynomial.C (q.coeff r) * MvPolynomial.X j ^ r * MvPolynomial.X i ^ (d - r))
          ⟨MvPolynomial.X i ^ d, pow_mem (Submonoid.mem_powers _) d⟩ := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
        simp only [d, fromPoly, awayP1FromPoly, map_sum, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X]
        rw [Localization.mk_sum]
        refine (hval_sum (Finset.range (q.natDegree + 1))
          (fun r => algebraMap ℂ _ (q.coeff r) * t ^ r)).trans ?_
        refine Finset.sum_congr rfl fun r hr => ?_
        have hle : r ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [HomogeneousLocalization.val_mul, htr r]
        have halg : (algebraMap ℂ
            (HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i))
            (q.coeff r)).val = Localization.mk (MvPolynomial.C (q.coeff r)) 1 := rfl
        rw [halg, Localization.mk_mul, one_mul,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul]
        have hpow : (MvPolynomial.X i : CoordRing 1) ^ q.natDegree =
            MvPolynomial.X i ^ (q.natDegree - r) * MvPolynomial.X i ^ r := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        conv_lhs => rw [hpow]
        ring
      rw [hq0, HomogeneousLocalization.val_zero, eq_comm, loc_mk_eq_zero_iff] at hval
      obtain ⟨⟨s, k, hsk⟩, hs0⟩ := hval
      dsimp at hsk hs0; subst hsk
      exact (mul_eq_zero.mp hs0).resolve_left (pow_ne_zero k (MvPolynomial.X_ne_zero i))
    have := congrArg evalPoly hmul
    simp only [map_sum, map_mul, map_pow, map_zero, heval_i, heval_j, one_pow, mul_one,
      evalPoly, MvPolynomial.aeval_C, Polynomial.algebraMap_eq] at this
    rwa [← Polynomial.as_sum_range_C_mul_X_pow q] at this
  · intro z
    obtain ⟨⟨m, ⟨a, ha⟩, ⟨b, hb⟩, hbm⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
    obtain ⟨k, hbk⟩ := hbm
    dsimp at hbk; subst hbk
    have hmk : m = k := MvPolynomial.IsHomogeneous.inj_right hb
      (by simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow k)
      (pow_ne_zero k (MvPolynomial.X_ne_zero i))
    subst hmk
    refine ⟨evalPoly a, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hlhs : (fromPoly (evalPoly a)).val =
        ∑ p ∈ a.support,
          (fromPoly (evalPoly (MvPolynomial.monomial p (a.coeff p)))).val := by
      conv_lhs => rw [a.as_sum, map_sum evalPoly, map_sum fromPoly]
      exact hval_sum a.support _
    rw [hlhs, HomogeneousLocalization.val_mk]
    have hterm : ∀ p ∈ a.support,
        (fromPoly (evalPoly (MvPolynomial.monomial p (a.coeff p)))).val =
          Localization.mk (MvPolynomial.monomial p (a.coeff p))
            ⟨MvPolynomial.X i ^ m, pow_mem (Submonoid.mem_powers _) m⟩ := by
      intro p hp
      have hpm : p i + p j = m := by
        have h := ha (MvPolynomial.mem_support_iff.mp hp)
        rw [weight_one_eq_sum, Fin.sum_univ_two] at h
        fin_cases i <;> dsimp [j] <;> omega
      have hev : evalPoly (MvPolynomial.monomial p (a.coeff p)) =
          Polynomial.C (a.coeff p) * Polynomial.X ^ (p j) := by
        dsimp only [evalPoly]
        rw [MvPolynomial.aeval_monomial, finsupp_prod_two, Polynomial.algebraMap_eq]
        fin_cases i <;> simp [j]
      rw [hev, map_mul, show fromPoly (Polynomial.C (a.coeff p)) =
        algebraMap ℂ _ (a.coeff p) from Polynomial.aeval_C _ _, map_pow,
        show fromPoly Polynomial.X = t from Polynomial.aeval_X t,
        HomogeneousLocalization.val_mul, htr (p j)]
      have halg : (algebraMap ℂ
          (HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i))
          (a.coeff p)).val = Localization.mk (MvPolynomial.C (a.coeff p)) 1 := rfl
      rw [halg, Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      have hmon : MvPolynomial.monomial p (a.coeff p) =
          MvPolynomial.C (a.coeff p) * MvPolynomial.X i ^ p i * MvPolynomial.X j ^ p j := by
        rw [MvPolynomial.monomial_eq, finsupp_prod_two]
        fin_cases i <;> simp [j] <;> ring
      rw [hmon, ← hpm, pow_add]; ring
    rw [Finset.sum_congr rfl hterm, ← Localization.mk_sum, ← a.as_sum]

/-- Degree-`0` homogeneous localization `ℂ[y₀, y₁]_{(yᵢ)}` is isomorphic to `Polynomial ℂ`. -/
noncomputable def awayP1AlgEquiv (i : Fin 2) :
    HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i) ≃ₐ[ℂ] Polynomial ℂ :=
  (AlgEquiv.ofBijective (awayP1FromPoly i) (awayP1FromPoly_bijective i)).symm

lemma awayP1AlgEquiv_symm (i : Fin 2) (Q : Polynomial ℂ) :
    (awayP1AlgEquiv i).symm Q = awayP1FromPoly i Q := rfl

lemma dvd_X_of_eval_zero {n : ℕ} (i : Fin (n + 1)) {g : CoordRing n}
    (h0 : MvPolynomial.aeval (fun k : Fin (n + 1) =>
      if k = i then (0 : CoordRing n) else MvPolynomial.X k) g = 0) :
    MvPolynomial.X i ∣ g := by
  let ev : CoordRing n →ₐ[ℂ] CoordRing n :=
    MvPolynomial.aeval fun k => if k = i then 0 else MvPolynomial.X k
  let S1 := g.support.filter fun p => p i ≠ 0
  let S0 := g.support.filter fun p => p i = 0
  have hsplit : g = MvPolynomial.X i *
      (∑ p ∈ S1, MvPolynomial.monomial (p - Finsupp.single i 1) (g.coeff p)) +
      ∑ p ∈ S0, MvPolynomial.monomial p (g.coeff p) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun p hp => by
      have hpi := (Finset.mem_filter.mp hp).2
      change MvPolynomial.monomial (Finsupp.single i 1) 1 * _ = _
      rw [MvPolynomial.monomial_mul, one_mul,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hpi))]]
    conv_lhs => rw [g.as_sum]
    rw [← Finset.sum_filter_add_sum_filter_not g.support (fun p => p i ≠ 0)]
    congr 1
    exact Finset.sum_congr (Finset.filter_congr fun _ _ => not_not) fun _ _ => rfl
  have hrem_fix : ev (∑ p ∈ S0, MvPolynomial.monomial p (g.coeff p)) =
      ∑ p ∈ S0, MvPolynomial.monomial p (g.coeff p) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpi : p i = 0 := (Finset.mem_filter.mp hp).2
    dsimp only [ev]
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
    congr 1
    refine Finsupp.prod_congr fun k hk => ?_
    by_cases hki : k = i
    · subst hki; exact (Finsupp.mem_support_iff.mp hk hpi).elim
    · rw [if_neg hki]
  have hrem0 : ∑ p ∈ S0, MvPolynomial.monomial p (g.coeff p) = 0 := by
    have := congrArg ev hsplit
    have hxi : ev (MvPolynomial.X i) = 0 := by simp [ev]
    rw [h0, map_add, map_mul, hxi, zero_mul, zero_add, hrem_fix] at this
    exact this.symm
  rw [hsplit, hrem0, add_zero]
  exact dvd_mul_right _ _

lemma prime_X_coord {n : ℕ} (i : Fin (n + 1)) : Prime (MvPolynomial.X i : CoordRing n) := by
  let ev : CoordRing n →ₐ[ℂ] CoordRing n :=
    MvPolynomial.aeval fun k => if k = i then 0 else MvPolynomial.X k
  refine ⟨MvPolynomial.X_ne_zero i, (irreducible_X_coord i).not_isUnit, fun a b ⟨c, hc⟩ => ?_⟩
  have hab : ev a * ev b = 0 := by
    rw [← map_mul, hc, map_mul, show ev (MvPolynomial.X i) = 0 by simp [ev], zero_mul]
  exact (mul_eq_zero.mp hab).imp (dvd_X_of_eval_zero i) (dvd_X_of_eval_zero i)

noncomputable def ptP1Lin (c₀ c₁ : ℂ) : CoordRing 1 :=
  MvPolynomial.C c₁ * MvPolynomial.X 0 - MvPolynomial.C c₀ * MvPolynomial.X 1

lemma ptP1Lin_isHomogeneous (c₀ c₁ : ℂ) : (ptP1Lin c₀ c₁).IsHomogeneous 1 :=
  ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).C_mul c₁).sub
    ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).C_mul c₀)

lemma ptP1_isPrime (c₀ c₁ : ℂ) (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) :
    (Ideal.span {ptP1Lin c₀ c₁}).IsPrime := by
  let lin : CoordRing 1 := ptP1Lin c₀ c₁
  have hlin_ne : lin ≠ 0 := by
    intro h0
    rcases hc with h0' | h1'
    · have h := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℂ)) h0
      simp [lin, ptP1Lin] at h; exact h0' h
    · have h := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℂ)) h0
      simp [lin, ptP1Lin] at h; exact h1' h
  rw [Ideal.span_singleton_prime hlin_ne]
  rcases hc with hc0 | hc1
  · let φ : CoordRing 1 →ₐ[ℂ] CoordRing 1 :=
      MvPolynomial.aeval ![MvPolynomial.X 0,
        MvPolynomial.C (-c₀⁻¹) * (MvPolynomial.X 1 - MvPolynomial.C c₁ * MvPolynomial.X 0)]
    let ψ : CoordRing 1 →ₐ[ℂ] CoordRing 1 := MvPolynomial.aeval ![MvPolynomial.X 0, lin]
    have hφψ : φ.comp ψ = AlgHom.id ℂ (CoordRing 1) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [φ, ψ]
      · change φ (ψ (MvPolynomial.X 1)) = MvPolynomial.X 1
        have h1 : ψ (MvPolynomial.X 1) = lin := MvPolynomial.aeval_X _ 1
        rw [h1]; dsimp only [lin, ptP1Lin]
        rw [map_sub, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        have hx0 : φ (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.aeval_X _ 0
        have hx1 : φ (MvPolynomial.X 1) =
            MvPolynomial.C (-c₀⁻¹) * (MvPolynomial.X 1 - MvPolynomial.C c₁ * MvPolynomial.X 0) :=
          MvPolynomial.aeval_X _ 1
        rw [hx0, hx1]
        have hcc : (MvPolynomial.C c₀ : CoordRing 1) * MvPolynomial.C (-c₀⁻¹) = -1 := by
          rw [← MvPolynomial.C_mul, mul_neg, mul_inv_cancel₀ hc0, map_neg, map_one]
        rw [← mul_assoc, hcc]; ring
    have hψφ : ψ.comp φ = AlgHom.id ℂ (CoordRing 1) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [φ, ψ]
      · change ψ (φ (MvPolynomial.X 1)) = MvPolynomial.X 1
        have hx1 : φ (MvPolynomial.X 1) =
            MvPolynomial.C (-c₀⁻¹) * (MvPolynomial.X 1 - MvPolynomial.C c₁ * MvPolynomial.X 0) :=
          MvPolynomial.aeval_X _ 1
        rw [hx1, map_mul, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        have hy0 : ψ (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.aeval_X _ 0
        have hy1 : ψ (MvPolynomial.X 1) = lin := MvPolynomial.aeval_X _ 1
        rw [hy0, hy1]; dsimp only [lin, ptP1Lin]
        have hcc : (MvPolynomial.C (-c₀⁻¹) : CoordRing 1) * MvPolynomial.C c₀ = -1 := by
          rw [← MvPolynomial.C_mul, neg_mul, inv_mul_cancel₀ hc0, map_neg, map_one]
        rw [sub_sub_cancel_left, mul_neg, ← mul_assoc, hcc]; ring
    let e : CoordRing 1 ≃+* CoordRing 1 :=
      { toFun := ψ, invFun := φ,
        left_inv := fun x => AlgHom.congr_fun hφψ x,
        right_inv := fun x => AlgHom.congr_fun hψφ x,
        map_mul' := map_mul ψ, map_add' := map_add ψ }
    have hle : lin = e (MvPolynomial.X (1 : Fin 2)) := by
      change lin = ψ (MvPolynomial.X (1 : Fin 2)); simp [ψ]
    rw [hle]; exact (MulEquiv.prime_iff e).mpr (prime_X_coord 1)
  · let φ : CoordRing 1 →ₐ[ℂ] CoordRing 1 :=
      MvPolynomial.aeval
        ![MvPolynomial.C c₁⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C c₀ * MvPolynomial.X 1),
          MvPolynomial.X 1]
    let ψ : CoordRing 1 →ₐ[ℂ] CoordRing 1 := MvPolynomial.aeval ![lin, MvPolynomial.X 1]
    have hφψ : φ.comp ψ = AlgHom.id ℂ (CoordRing 1) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · change φ (ψ (MvPolynomial.X 0)) = MvPolynomial.X 0
        have hy0 : ψ (MvPolynomial.X 0) = lin := MvPolynomial.aeval_X _ 0
        rw [hy0]; dsimp only [lin, ptP1Lin]
        rw [map_sub, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        have hx0 : φ (MvPolynomial.X 0) =
            MvPolynomial.C c₁⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C c₀ * MvPolynomial.X 1) :=
          MvPolynomial.aeval_X _ 0
        have hx1 : φ (MvPolynomial.X 1) = MvPolynomial.X 1 := MvPolynomial.aeval_X _ 1
        rw [hx0, hx1]
        have hcc : (MvPolynomial.C c₁ : CoordRing 1) * MvPolynomial.C c₁⁻¹ = 1 := by
          rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hc1, map_one]
        rw [← mul_assoc, hcc]; ring
      · simp [φ, ψ]
    have hψφ : ψ.comp φ = AlgHom.id ℂ (CoordRing 1) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · change ψ (φ (MvPolynomial.X 0)) = MvPolynomial.X 0
        have hx0 : φ (MvPolynomial.X 0) =
            MvPolynomial.C c₁⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C c₀ * MvPolynomial.X 1) :=
          MvPolynomial.aeval_X _ 0
        rw [hx0, map_mul, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        have hy0 : ψ (MvPolynomial.X 0) = lin := MvPolynomial.aeval_X _ 0
        have hy1 : ψ (MvPolynomial.X 1) = MvPolynomial.X 1 := MvPolynomial.aeval_X _ 1
        rw [hy0, hy1]; dsimp only [lin, ptP1Lin]
        have hcc : (MvPolynomial.C c₁⁻¹ : CoordRing 1) * MvPolynomial.C c₁ = 1 := by
          rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hc1, map_one]
        rw [sub_add_cancel, ← mul_assoc, hcc, one_mul]
      · simp [φ, ψ]
    let e : CoordRing 1 ≃+* CoordRing 1 :=
      { toFun := ψ, invFun := φ,
        left_inv := fun x => AlgHom.congr_fun hφψ x,
        right_inv := fun x => AlgHom.congr_fun hψφ x,
        map_mul' := map_mul ψ, map_add' := map_add ψ }
    have hle : lin = e (MvPolynomial.X (0 : Fin 2)) := by
      change lin = ψ (MvPolynomial.X (0 : Fin 2)); simp [ψ]
    rw [hle]; exact (MulEquiv.prime_iff e).mpr (prime_X_coord 0)

/-- Closed point `[c₀ : c₁] ∈ ℙ¹_ℂ` for `(c₀, c₁) ≠ (0, 0)`. -/
noncomputable def ptP1 (c₀ c₁ : ℂ) (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) : projSpace 1 where
  asHomogeneousIdeal :=
    ⟨Ideal.span {ptP1Lin c₀ c₁}, Ideal.homogeneous_span _ _ fun x hx => by
      rw [Set.mem_singleton_iff.mp hx]; exact ⟨1, ptP1Lin_isHomogeneous c₀ c₁⟩⟩
  isPrime := ptP1_isPrime c₀ c₁ hc
  not_irrelevant_le := fun hle => by
    have hev : ∀ g ∈ Ideal.span {ptP1Lin c₀ c₁}, MvPolynomial.eval ![c₀, c₁] g = 0 :=
      fun g hg => by
        rw [Ideal.mem_span_singleton] at hg; obtain ⟨r, rfl⟩ := hg
        simp [ptP1Lin, map_mul, map_sub, mul_comm]
    rcases hc with hc0 | hc1
    · have hx0 : (MvPolynomial.X 0 : CoordRing 1) ∈ Ideal.span {ptP1Lin c₀ c₁} :=
        hle (HomogeneousIdeal.mem_irrelevant_of_mem (coordGrading 1) one_pos
          (MvPolynomial.isHomogeneous_X ℂ 0))
      exact hc0 (by simpa using hev (MvPolynomial.X 0) hx0)
    · have hx1 : (MvPolynomial.X 1 : CoordRing 1) ∈ Ideal.span {ptP1Lin c₀ c₁} :=
        hle (HomogeneousIdeal.mem_irrelevant_of_mem (coordGrading 1) one_pos
          (MvPolynomial.isHomogeneous_X ℂ 1))
      exact hc1 (by simpa using hev (MvPolynomial.X 1) hx1)

lemma mem_ptP1_of_eval_zero {c₀ c₁ : ℂ} (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) {g : CoordRing 1} {m : ℕ}
    (hg : g.IsHomogeneous m) (hev : MvPolynomial.eval ![c₀, c₁] g = 0) :
    g ∉ primeComplOf 1 (ptP1 c₀ c₁ hc) := by
  let lin : CoordRing 1 := ptP1Lin c₀ c₁
  suffices lin ∣ g by
    change ¬ (g ∉ Ideal.span {lin}); rw [not_not, Ideal.mem_span_singleton]; exact this
  let Q := CoordRing 1 ⧸ Ideal.span {lin}
  let mk : CoordRing 1 →+* Q := Ideal.Quotient.mk (Ideal.span {lin})
  have hrel : mk (MvPolynomial.C c₁) * mk (MvPolynomial.X 0) =
      mk (MvPolynomial.C c₀) * mk (MvPolynomial.X 1) := by
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  rcases hc with hc0 | hc1
  · have hmul : mk (MvPolynomial.C (c₀ ^ m)) * mk g =
        mk (MvPolynomial.C (MvPolynomial.eval ![c₀, c₁] g)) * mk (MvPolynomial.X 0) ^ m := by
      conv_lhs => rw [g.as_sum, map_sum, Finset.mul_sum]
      conv_rhs => rw [g.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpm : p 0 + p 1 = m := by
        have h := hg (MvPolynomial.mem_support_iff.mp hp)
        rwa [weight_one_eq_sum, Fin.sum_univ_two] at h
      have hmon : MvPolynomial.monomial p (g.coeff p) =
          MvPolynomial.C (g.coeff p) * MvPolynomial.X 0 ^ p 0 * MvPolynomial.X 1 ^ p 1 := by
        rw [MvPolynomial.monomial_eq, finsupp_prod_two]; ring
      rw [hmon, ← hpm, pow_add, MvPolynomial.C_mul]
      simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (mk (MvPolynomial.C c₀) * mk (MvPolynomial.X 1)) ^ p 1 =
          (mk (MvPolynomial.C c₁) * mk (MvPolynomial.X 0)) ^ p 1 := by rw [hrel]
      rw [mul_pow, mul_pow] at h1
      calc mk (MvPolynomial.C c₀) ^ p 0 * mk (MvPolynomial.C c₀) ^ p 1 *
            (mk (MvPolynomial.C (g.coeff p)) * mk (MvPolynomial.X 0) ^ p 0 *
              mk (MvPolynomial.X 1) ^ p 1)
          = mk (MvPolynomial.C (g.coeff p)) * mk (MvPolynomial.C c₀) ^ p 0 *
              mk (MvPolynomial.X 0) ^ p 0 *
              (mk (MvPolynomial.C c₀) ^ p 1 * mk (MvPolynomial.X 1) ^ p 1) := by ring
        _ = mk (MvPolynomial.C (g.coeff p)) * mk (MvPolynomial.C c₀) ^ p 0 *
              mk (MvPolynomial.X 0) ^ p 0 *
              (mk (MvPolynomial.C c₁) ^ p 1 * mk (MvPolynomial.X 0) ^ p 1) := by rw [h1]
        _ = _ := by ring
    rw [hev, map_zero, map_zero, zero_mul] at hmul
    have hu : mk (MvPolynomial.C ((c₀ ^ m)⁻¹)) * (mk (MvPolynomial.C (c₀ ^ m)) * mk g) = 0 := by
      rw [hmul, mul_zero]
    rwa [← mul_assoc, ← map_mul, ← MvPolynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero m hc0),
      map_one, map_one, one_mul] at hu
  · have hmul : mk (MvPolynomial.C (c₁ ^ m)) * mk g =
        mk (MvPolynomial.C (MvPolynomial.eval ![c₀, c₁] g)) * mk (MvPolynomial.X 1) ^ m := by
      conv_lhs => rw [g.as_sum, map_sum, Finset.mul_sum]
      conv_rhs => rw [g.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpm : p 0 + p 1 = m := by
        have h := hg (MvPolynomial.mem_support_iff.mp hp)
        rwa [weight_one_eq_sum, Fin.sum_univ_two] at h
      have hmon : MvPolynomial.monomial p (g.coeff p) =
          MvPolynomial.C (g.coeff p) * MvPolynomial.X 0 ^ p 0 * MvPolynomial.X 1 ^ p 1 := by
        rw [MvPolynomial.monomial_eq, finsupp_prod_two]; ring
      rw [hmon, ← hpm, pow_add, MvPolynomial.C_mul]
      simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (mk (MvPolynomial.C c₁) * mk (MvPolynomial.X 0)) ^ p 0 =
          (mk (MvPolynomial.C c₀) * mk (MvPolynomial.X 1)) ^ p 0 := by rw [hrel]
      rw [mul_pow, mul_pow] at h1
      calc mk (MvPolynomial.C c₁) ^ p 0 * mk (MvPolynomial.C c₁) ^ p 1 *
            (mk (MvPolynomial.C (g.coeff p)) * mk (MvPolynomial.X 0) ^ p 0 *
              mk (MvPolynomial.X 1) ^ p 1)
          = mk (MvPolynomial.C (g.coeff p)) * mk (MvPolynomial.C c₁) ^ p 1 *
              mk (MvPolynomial.X 1) ^ p 1 *
              (mk (MvPolynomial.C c₁) ^ p 0 * mk (MvPolynomial.X 0) ^ p 0) := by ring
        _ = mk (MvPolynomial.C (g.coeff p)) * mk (MvPolynomial.C c₁) ^ p 1 *
              mk (MvPolynomial.X 1) ^ p 1 *
              (mk (MvPolynomial.C c₀) ^ p 0 * mk (MvPolynomial.X 1) ^ p 0) := by rw [h1]
        _ = _ := by ring
    rw [hev, map_zero, map_zero, zero_mul] at hmul
    have hu : mk (MvPolynomial.C ((c₁ ^ m)⁻¹)) * (mk (MvPolynomial.C (c₁ ^ m)) * mk g) = 0 := by
      rw [hmul, mul_zero]
    rwa [← mul_assoc, ← map_mul, ← MvPolynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero m hc1),
      map_one, map_one, one_mul] at hu

lemma isIntegral_projSpace1 : IsIntegral (projSpace 1) := by
  have hcov : ∀ i : Fin 2, IsIntegral (pbo 1 (MvPolynomial.X i) : Scheme) := fun i => by
    let e1 : (pbo 1 (MvPolynomial.X i) : Scheme) ≅
        Spec (CommRingCat.of (HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i))) :=
      Proj.basicOpenIsoSpec (coordGrading 1) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X ℂ i) one_pos
    have : IsDomain (HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i)) :=
      (awayP1AlgEquiv i).toRingEquiv.isDomain_iff.mpr inferInstance
    have : IsIntegral (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i)))) :=
      (affine_isIntegral_iff _).mpr inferInstance
    exact IsIntegral.of_isIso e1.inv
  have hred : IsReduced (projSpace 1) := by
    refine ⟨fun U => ⟨fun s ⟨k, hsk⟩ => ?_⟩⟩
    apply Subtype.ext; funext y; apply HomogeneousLocalization.val_injective
    let evY : Γ(projSpace 1, U) →+* StalkLoc 1 y.1 :=
      { toFun := fun t => (t.1 y).val
        map_one' := HomogeneousLocalization.val_one
        map_mul' := fun a b => HomogeneousLocalization.val_mul (a.1 y) (b.1 y)
        map_zero' := HomogeneousLocalization.val_zero
        map_add' := fun a b => HomogeneousLocalization.val_add (a.1 y) (b.1 y) }
    have hy : evY s ^ k = 0 := by rw [← map_pow, hsk, map_zero]
    have : IsDomain (StalkLoc 1 y.1) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (StalkLoc 1 y.1)
        (M := primeComplOf 1 y.1)
        (fun g hg => mem_nonZeroDivisors_of_ne_zero fun h0 =>
          hg (h0 ▸ y.1.asHomogeneousIdeal.toIdeal.zero_mem))
    exact (eq_zero_of_pow_eq_zero hy).trans HomogeneousLocalization.val_zero.symm
  have hpre : ∀ i : Fin 2, IsPreirreducible (pbo 1 (MvPolynomial.X i) : Set (projSpace 1)) :=
    fun i => by
      have hi : IsIntegral (pbo 1 (MvPolynomial.X i) : Scheme) := hcov i
      have hirr : IrreducibleSpace (pbo 1 (MvPolynomial.X i) : Scheme) :=
        ((isIntegral_iff_irreducibleSpace_and_isReduced _).mp hi).1
      have himg := hirr.isPreirreducible_univ.image
        (Subtype.val : (pbo 1 (MvPolynomial.X i) : Set (projSpace 1)) → projSpace 1)
        continuous_subtype_val.continuousOn
      have hset : (Subtype.val : (pbo 1 (MvPolynomial.X i) : Set (projSpace 1)) → projSpace 1) ''
          Set.univ = (pbo 1 (MvPolynomial.X i) : Set (projSpace 1)) := by
        rw [Set.image_univ, Subtype.range_coe]
      exact hset ▸ himg
  have hp11 : ptP1 1 1 (Or.inl one_ne_zero) ∈
      (pbo 1 (MvPolynomial.X 0) : Set (projSpace 1)) ∩ pbo 1 (MvPolynomial.X 1) := by
    have hev : ∀ g ∈ (ptP1 1 1 (Or.inl one_ne_zero)).asHomogeneousIdeal.toIdeal,
        MvPolynomial.eval ![1, 1] g = 0 := fun g hg => by
      change g ∈ Ideal.span {ptP1Lin 1 1} at hg; rw [Ideal.mem_span_singleton] at hg
      obtain ⟨r, rfl⟩ := hg; simp [ptP1Lin]
    exact ⟨fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using hev (MvPolynomial.X 0) h),
      fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using hev (MvPolynomial.X 1) h)⟩
  have hunion : (pbo 1 (MvPolynomial.X 0) : Set (projSpace 1)) ∪ pbo 1 (MvPolynomial.X 1) =
      Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := exists_coord_notMem 1 x
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have : IrreducibleSpace (projSpace 1) :=
    { isPreirreducible_univ := fun V W hV hW ⟨v, _, hvV⟩ ⟨w, _, hwW⟩ => by
        let U0 : Set (projSpace 1) := pbo 1 (MvPolynomial.X 0)
        let U1 : Set (projSpace 1) := pbo 1 (MvPolynomial.X 1)
        have hV' : (U0 ∩ V).Nonempty ∨ (U1 ∩ V).Nonempty := by
          have : v ∈ U0 ∪ U1 := hunion.symm ▸ Set.mem_univ v
          exact this.imp (fun h => ⟨v, h, hvV⟩) (fun h => ⟨v, h, hvV⟩)
        have hW' : (U0 ∩ W).Nonempty ∨ (U1 ∩ W).Nonempty := by
          have : w ∈ U0 ∪ U1 := hunion.symm ▸ Set.mem_univ w
          exact this.imp (fun h => ⟨w, h, hwW⟩) (fun h => ⟨w, h, hwW⟩)
        rcases hV' with h0V | h1V <;> rcases hW' with h0W | h1W
        · obtain ⟨z, _, hz⟩ := hpre 0 V W hV hW h0V h0W; exact ⟨z, Set.mem_univ z, hz⟩
        · obtain ⟨z, _, hzV, hz1⟩ := hpre 0 V U1 hV (pbo 1 _).2 h0V
            ⟨_, hp11.1, hp11.2⟩
          obtain ⟨q, _, hqV, hqW⟩ := hpre 1 V W hV hW ⟨z, hz1, hzV⟩ h1W
          exact ⟨q, Set.mem_univ q, hqV, hqW⟩
        · obtain ⟨z, _, hzW, hz1⟩ := hpre 0 W U1 hW (pbo 1 _).2 h0W
            ⟨_, hp11.1, hp11.2⟩
          obtain ⟨q, _, hqV, hqW⟩ := hpre 1 V W hV hW h1V ⟨z, hz1, hzW⟩
          exact ⟨q, Set.mem_univ q, hqV, hqW⟩
        · obtain ⟨z, _, hz⟩ := hpre 1 V W hV hW h1V h1W; exact ⟨z, Set.mem_univ z, hz⟩
      toNonempty := ⟨ptP1 1 1 (Or.inl one_ne_zero)⟩ }
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨inferInstance, hred⟩

lemma projToSpec1_chart (i : Fin 2) :
    Proj.awayι (coordGrading 1) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X ℂ i) one_pos ≫ projToSpec 1 =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ
        (HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i)))) := by
  have haw := Proj.awayι_toSpecZero (coordGrading 1) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X ℂ i) one_pos
  have hcomp := haw =≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (coordGrading 1 0)))
  rw [Category.assoc] at hcomp
  refine hcomp.trans ?_
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2

lemma iotaEx_comp_projToSpec : iotaEx ≫ projToSpec 3 = projToSpec 1 := by
  refine ext_to_Spec ?_
  ext c; apply Subtype.ext; funext y
  obtain ⟨i, hi⟩ := exists_coord_notMem 1 y.1
  let Ui : (projSpace 1).Opens := pbo 1 (MvPolynomial.X i)
  have hchart : Ui.ι ≫ iotaEx ≫ projToSpec 3 = Ui.ι ≫ projToSpec 1 := by
    have hj : ∃ j : Fin 4, piAlg (MvPolynomial.X j) = MvPolynomial.X i := by
      fin_cases i
      · exact ⟨0, piAlg_X0⟩
      · exact ⟨1, piAlg_X1⟩
    obtain ⟨j, hj⟩ := hj
    have hx1 : (piGraded (MvPolynomial.X j) : CoordRing 1) ∈ coordGrading 1 1 :=
      hj.symm ▸ MvPolynomial.isHomogeneous_X ℂ i
    have heq : pbo 1 (piGraded (MvPolynomial.X j)) = Ui := congrArg (pbo 1) hj
    rw [← cancel_epi ((projSpace 1).isoOfEq heq).hom, Scheme.isoOfEq_hom_ι_assoc,
      Scheme.isoOfEq_hom_ι_assoc]
    let e1 : (pbo 1 (piGraded (MvPolynomial.X j)) : Scheme) ≅
        Spec (CommRingCat.of
          (HomogeneousLocalization.Away (coordGrading 1) (piGraded (MvPolynomial.X j)))) :=
      Proj.basicOpenIsoSpec (coordGrading 1) _ hx1 one_pos
    rw [← cancel_epi e1.inv]
    have h1 := Proj.awayι_comp_map piGraded piGraded_irrelevant one_pos (MvPolynomial.X j)
      (MvPolynomial.isHomogeneous_X ℂ j)
    have h3 := Proj.awayι_toSpecZero (coordGrading 3) (MvPolynomial.X j)
      (MvPolynomial.isHomogeneous_X ℂ j) one_pos
    have h2 := Proj.awayι_toSpecZero (coordGrading 1) (piGraded (MvPolynomial.X j)) hx1 one_pos
    have hlhs : Proj.awayι (coordGrading 1) (piGraded (MvPolynomial.X j)) hx1 one_pos ≫
        iotaEx ≫ projToSpec 3 =
        Spec.map (CommRingCat.ofHom
          ((HomogeneousLocalization.Away.map piGraded (MvPolynomial.X j)).comp
            ((HomogeneousLocalization.fromZeroRingHom (coordGrading 3) _).comp
              (algebraMap ℂ (coordGrading 3 0))))) := by
      change (Proj.awayι _ _ hx1 one_pos ≫ Proj.map piGraded piGraded_irrelevant) ≫
        Proj.toSpecZero (coordGrading 3) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (coordGrading 3 0))) = _
      rw [h1, Category.assoc, reassoc_of% h3, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    have hrhs : Proj.awayι (coordGrading 1) (piGraded (MvPolynomial.X j)) hx1 one_pos ≫
        projToSpec 1 =
        Spec.map (CommRingCat.ofHom
          ((HomogeneousLocalization.fromZeroRingHom (coordGrading 1) _).comp
            (algebraMap ℂ (coordGrading 1 0)))) := by
      change Proj.awayι _ _ hx1 one_pos ≫ Proj.toSpecZero (coordGrading 1) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (coordGrading 1 0))) = _
      rw [reassoc_of% h2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine hlhs.trans (Eq.trans ?_ hrhs.symm)
    congr 2; ext z
    have h1z : (piGraded (1 : CoordRing 3) : CoordRing 1) ∈
        Submonoid.powers (piGraded (MvPolynomial.X j)) := by
      rw [map_one]; exact one_mem _
    change Localization.mk (piAlg (MvPolynomial.C z)) ⟨piGraded 1, h1z⟩ =
      Localization.mk (MvPolynomial.C z) 1
    simp only [show (piGraded (1 : CoordRing 3) : CoordRing 1) = 1 from map_one _]
    exact congrArg (Localization.mk · 1) (piAlg.commutes z)
  have hres : ∀ φ : projSpace 1 ⟶ Spec (CommRingCat.of ℂ),
      (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ Scheme.Γ.map φ.op).hom c).1 y =
        (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ φ.appTop ≫
          (projSpace 1).presheaf.map (homOfLE (le_top : Ui ≤ ⊤)).op).hom c).1 ⟨y.1, hi⟩ :=
    fun _ => rfl
  rw [hres (iotaEx ≫ projToSpec 3), hres (projToSpec 1)]
  have happ : (iotaEx ≫ projToSpec 3).appTop ≫
        (projSpace 1).presheaf.map (homOfLE (le_top : Ui ≤ ⊤)).op =
      (projToSpec 1).appTop ≫
        (projSpace 1).presheaf.map (homOfLE (le_top : Ui ≤ ⊤)).op := by
    have := congrArg (fun ψ : (Ui : Scheme) ⟶ Spec (CommRingCat.of ℂ) =>
      ψ.appTop ≫ Ui.topIso.hom) hchart
    have hsimp : ∀ φ : projSpace 1 ⟶ Spec (CommRingCat.of ℂ),
        (Ui.ι ≫ φ).appTop ≫ Ui.topIso.hom =
          φ.appTop ≫ (projSpace 1).presheaf.map (homOfLE (le_top : Ui ≤ ⊤)).op := fun φ => by
      simp only [Scheme.Hom.comp_app, Scheme.Opens.topIso_hom, Scheme.Opens.ι_app]
      rfl
    simpa only [hsimp] using this
  rw [happ]

lemma smooth_iotaEx_projToSpec : Smooth (iotaEx ≫ projToSpec 3) := by
  rw [iotaEx_comp_projToSpec]
  have hchart : ∀ i : Fin 2, Smooth ((pbo 1 (MvPolynomial.X i)).ι ≫ projToSpec 1) := fun i => by
    have hx1 : (MvPolynomial.X i : CoordRing 1) ∈ coordGrading 1 1 :=
      MvPolynomial.isHomogeneous_X ℂ i
    let e1 : (pbo 1 (MvPolynomial.X i) : Scheme) ≅
        Spec (CommRingCat.of (HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i))) :=
      Proj.basicOpenIsoSpec (coordGrading 1) (MvPolynomial.X i) hx1 one_pos
    let fPoly : Spec (CommRingCat.of
          (HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i))) ⟶
        Spec (CommRingCat.of (Polynomial ℂ)) :=
      Spec.map (CommRingCat.ofHom (awayP1AlgEquiv i).symm.toRingHom)
    have : IsIso fPoly :=
      ⟨Spec.map (CommRingCat.ofHom (awayP1AlgEquiv i).toRingHom),
        by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
            show (awayP1AlgEquiv i).symm.toRingHom.comp (awayP1AlgEquiv i).toRingHom =
              RingHom.id _ from RingHom.ext (awayP1AlgEquiv i).symm_apply_apply,
            CommRingCat.ofHom_id, Spec.map_id],
        by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
            show (awayP1AlgEquiv i).toRingHom.comp (awayP1AlgEquiv i).symm.toRingHom =
              RingHom.id _ from RingHom.ext (awayP1AlgEquiv i).apply_symm_apply,
            CommRingCat.ofHom_id, Spec.map_id]⟩
    let pMap : Spec (CommRingCat.of (Polynomial ℂ)) ⟶ Spec (CommRingCat.of ℂ) :=
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
    have haw : e1.inv ≫ (pbo 1 (MvPolynomial.X i)).ι ≫ projToSpec 1 = fPoly ≫ pMap := by
      refine (projToSpec1_chart i).trans ?_
      dsimp only [fPoly, pMap]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext c
      exact congrArg HomogeneousLocalization.val ((awayP1AlgEquiv i).symm.commutes c).symm
    have hfac : (pbo 1 (MvPolynomial.X i)).ι ≫ projToSpec 1 = e1.hom ≫ fPoly ≫ pMap := by
      rw [← Iso.inv_comp_eq]; exact haw
    have : Smooth pMap := by
      rw [HasRingHomProperty.Spec_iff (P := @Smooth.{0})]
      have : Algebra.FormallySmooth ℂ (Polynomial ℂ) := Algebra.FormallySmooth.polynomial ℂ
      exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
    have : Smooth e1.hom := HasRingHomProperty.of_isOpenImmersion (P := @Smooth.{0})
      (fun R _ => RingHom.smooth_algebraMap.mpr inferInstance)
    have : Smooth fPoly := HasRingHomProperty.of_isOpenImmersion (P := @Smooth.{0})
      (fun R _ => RingHom.smooth_algebraMap.mpr inferInstance)
    have : Smooth (fPoly ≫ pMap) := @smooth_comp _ _ fPoly _ pMap ‹_› ‹_›
    rw [hfac]
    exact @smooth_comp _ _ e1.hom _ (fPoly ≫ pMap) ‹_› ‹_›
  let 𝒰 := (projSpace 1).openCoverOfIsOpenCover
    (fun i : Fin 2 => pbo 1 (MvPolynomial.X i)) (iSup_pbo_X 1)
  have haff : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) := fun i => isAffineOpen_pbo_X 1 i
  refine (HasRingHomProperty.iff_of_source_openCover (P := @Smooth.{0}) 𝒰).mpr fun i => ?_
  have : IsAffine (𝒰.X i) := haff i
  exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth.{0})).mp (hchart i)

/-! ### 5. Stalk domains, `iotaEx.ker = vanishingIdealSheaf`, and `K2 e ≃ QSheaf e` -/

lemma stalk_isDomain (n : ℕ) (x : projSpace n) : IsDomain (StalkLoc n x) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (StalkLoc n x)
    (M := primeComplOf n x)
    (fun _ hg => mem_nonZeroDivisors_of_ne_zero fun h0 =>
      hg (h0 ▸ x.asHomogeneousIdeal.toIdeal.zero_mem))

lemma algebraMap_stalk_ne_zero (n : ℕ) (x : projSpace n) {g : CoordRing n} (hg : g ≠ 0) :
    algebraMap (CoordRing n) (StalkLoc n x) g ≠ 0 := by
  intro h0
  rw [← Localization.mk_one_eq_algebraMap, loc_mk_eq_zero_iff] at h0
  obtain ⟨⟨s, hs⟩, hsg⟩ := h0
  have hs0 : s ≠ 0 := fun h => hs (h ▸ (by
    exact x.asHomogeneousIdeal.toIdeal.zero_mem))
  exact mul_ne_zero hs0 hg hsg

lemma homog_pow_X {n : ℕ} (i : Fin (n + 1)) (k : ℕ) :
    (MvPolynomial.X i ^ k : CoordRing n).IsHomogeneous k := by
  simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow k

lemma homog_zero_eq_C {n : ℕ} {a : CoordRing n} (ha : a.IsHomogeneous 0) :
    a = MvPolynomial.C (a.coeff 0) :=
  MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by
    by_cases ha0 : a = 0
    · simp [ha0]
    · exact ha.totalDegree ha0)

/-- Homogeneous fraction `X j / X i` in `Away (coordGrading n) (X i)`. -/
noncomputable def awayRatio (n : ℕ) (i j : Fin (n + 1)) :
    HomogeneousLocalization.Away (coordGrading n) (MvPolynomial.X i) :=
  HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X ℂ j⟩,
    ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩, Submonoid.mem_powers _⟩

lemma away_rep_X {n : ℕ} (i : Fin (n + 1))
    (z : HomogeneousLocalization.Away (coordGrading n) (MvPolynomial.X i)) :
    ∃ (m : ℕ) (a : CoordRing n) (ha : a.IsHomogeneous m),
      z = HomogeneousLocalization.mk
        ⟨m, ⟨a, ha⟩, ⟨MvPolynomial.X i ^ m, homog_pow_X i m⟩,
          pow_mem (Submonoid.mem_powers _) (m)⟩ := by
  obtain ⟨⟨m, ⟨a, ha⟩, ⟨b, hb⟩, ⟨k, hbk⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  dsimp at hbk; subst hbk
  have hmk : m = k := MvPolynomial.IsHomogeneous.inj_right hb (homog_pow_X i k)
    (pow_ne_zero k (MvPolynomial.X_ne_zero i))
  subst hmk
  exact ⟨m, a, ha, rfl⟩

lemma away_ratio_dvd_of_dvd_pow (l i : Fin 4)
    (z : HomogeneousLocalization.Away (coordGrading 3) (MvPolynomial.X l))
    {M : ℕ} (hdvd : awayRatio 3 l i ∣ z ^ M) :
    awayRatio 3 l i ∣ z := by
  by_cases hil : i = l
  · subst hil
    refine ⟨z, ?_⟩
    have h1 : awayRatio 3 i i = 1 := by
      apply HomogeneousLocalization.val_injective
      simp only [awayRatio, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one,
        ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp⟩
    rw [h1, one_mul]
  · obtain ⟨w, hw⟩ := hdvd
    obtain ⟨m, a, ha, rfl⟩ := away_rep_X l z
    obtain ⟨mw, c, hc, rfl⟩ := away_rep_X l w
    have hpow : ∀ q : ℕ, (HomogeneousLocalization.mk ⟨m, ⟨a, ha⟩,
        ⟨MvPolynomial.X l ^ m, homog_pow_X l m⟩,
        pow_mem (Submonoid.mem_powers _) (m)⟩ :
        HomogeneousLocalization.Away (coordGrading 3) (MvPolynomial.X l)) ^ q =
        HomogeneousLocalization.mk ⟨m * q, ⟨a ^ q, ha.pow q⟩,
          ⟨MvPolynomial.X l ^ (m * q), homog_pow_X l (m * q)⟩,
          pow_mem (Submonoid.mem_powers _) (m * q)⟩ := fun q => by
      induction q with
      | zero =>
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.val_one, HomogeneousLocalization.val_mk]
      | succ k ih =>
        rw [pow_succ, ih]; apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk,
          Localization.mk_mul, pow_succ, Nat.mul_succ, pow_add]
    have hval := congrArg HomogeneousLocalization.val hw
    rw [hpow M, HomogeneousLocalization.val_mul, awayRatio, HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
    obtain ⟨⟨s, ks, hsk⟩, hseq⟩ := hval
    dsimp at hsk hseq; subst hsk
    have hdvd1 : (MvPolynomial.X i : CoordRing 3) ∣
        MvPolynomial.X l ^ ks * (a ^ M * (MvPolynomial.X l * MvPolynomial.X l ^ mw)) :=
      ⟨MvPolynomial.X l ^ ks * (c * MvPolynomial.X l ^ (m * M)), by
        calc MvPolynomial.X l ^ ks * (a ^ M * (MvPolynomial.X l * MvPolynomial.X l ^ mw))
            = MvPolynomial.X l ^ ks * (MvPolynomial.X l * MvPolynomial.X l ^ mw * a ^ M) := by ring
          _ = MvPolynomial.X l ^ ks * (MvPolynomial.X l ^ (m * M) * (MvPolynomial.X i * c)) := hseq
          _ = MvPolynomial.X i * (MvPolynomial.X l ^ ks * (c * MvPolynomial.X l ^ (m * M))) := by
              ring⟩
    have hnotdvd_l : ¬ (MvPolynomial.X i : CoordRing 3) ∣ MvPolynomial.X l := by
      rintro ⟨u, hu⟩
      have := congrArg (MvPolynomial.eval (fun k : Fin 4 => if k = i then (0 : ℂ) else 1)) hu
      simp [Ne.symm hil] at this
    have hp := prime_X_coord (n := 3) i
    have hdaM : (MvPolynomial.X i : CoordRing 3) ∣ a ^ M := by
      rcases hp.dvd_or_dvd hdvd1 with h1 | h2
      · exact (hnotdvd_l (hp.dvd_of_dvd_pow h1)).elim
      · rcases hp.dvd_or_dvd h2 with h3 | h4
        · exact h3
        · rcases hp.dvd_or_dvd h4 with h5 | h6
          · exact (hnotdvd_l h5).elim
          · exact (hnotdvd_l (hp.dvd_of_dvd_pow h6)).elim
    by_cases hM0 : M = 0
    · subst hM0; simp only [pow_zero] at hdaM
      exact (hp.not_isUnit (isUnit_of_dvd_one hdaM)).elim
    · obtain ⟨a', rfl⟩ := hp.dvd_of_dvd_pow hdaM
      cases m with
      | zero =>
        have ha0 : MvPolynomial.X i * a' = 0 := by
          by_contra hne
          have h1 := MvPolynomial.IsHomogeneous.totalDegree ha hne
          have ha' : a' ≠ 0 := right_ne_zero_of_mul hne
          rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero i) ha',
            MvPolynomial.totalDegree_X] at h1
          omega
        refine ⟨0, ?_⟩
        rw [mul_zero]; apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero, ha0,
          Localization.mk_zero]
      | succ m' =>
        have ha' : a'.IsHomogeneous m' := isHomogeneous_of_X_mul i ha
        refine ⟨HomogeneousLocalization.mk ⟨m', ⟨a', ha'⟩,
          ⟨MvPolynomial.X l ^ m', homog_pow_X l m'⟩, pow_mem (Submonoid.mem_powers _) (m')⟩, ?_⟩
        apply HomogeneousLocalization.val_injective
        simp [awayRatio, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk,
          Localization.mk_mul, pow_succ, mul_comm (MvPolynomial.X l)]

lemma away_ker_piGraded (i : Fin 4) :
    RingHom.ker (HomogeneousLocalization.Away.map piGraded (MvPolynomial.X i)) ≤
      Ideal.span {awayRatio 3 i 2, awayRatio 3 i 3} := by
  intro z hz
  change HomogeneousLocalization.Away.map piGraded (MvPolynomial.X i) z = 0 at hz
  obtain ⟨m, a, ha, rfl⟩ := away_rep_X i z
  have hval := congrArg HomogeneousLocalization.val hz
  rw [HomogeneousLocalization.val_zero] at hval
  have hden_mem : piAlg (MvPolynomial.X i ^ m) ∈
      Submonoid.powers (piGraded (MvPolynomial.X i)) := by
    change piGraded (MvPolynomial.X i ^ m) ∈ _
    rw [map_pow]; exact pow_mem (Submonoid.mem_powers _) m
  have hmk : ((HomogeneousLocalization.Away.map piGraded (MvPolynomial.X i))
      (HomogeneousLocalization.mk ⟨m, ⟨a, ha⟩, ⟨MvPolynomial.X i ^ m, homog_pow_X i m⟩,
        pow_mem (Submonoid.mem_powers _) m⟩)).val =
      Localization.mk (piAlg a) ⟨piAlg (MvPolynomial.X i ^ m), hden_mem⟩ := rfl
  rw [hmk, loc_mk_eq_zero_iff] at hval
  obtain ⟨⟨s, k, hsk⟩, hseq⟩ := hval
  dsimp at hsk hseq; subst hsk
  have hgen2 : awayRatio 3 i 2 ∈ Ideal.span ({awayRatio 3 i 2, awayRatio 3 i 3} : Set _) :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hgen3 : awayRatio 3 i 3 ∈ Ideal.span ({awayRatio 3 i 2, awayRatio 3 i 3} : Set _) :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hsplit_case : piAlg a = 0 →
      HomogeneousLocalization.mk ⟨m, ⟨a, ha⟩, ⟨MvPolynomial.X i ^ m, homog_pow_X i m⟩,
        pow_mem (Submonoid.mem_powers _) (m)⟩ ∈ Ideal.span ({awayRatio 3 i 2,
          awayRatio 3 i 3} : Set _) := fun hpa => by
    cases m with
    | zero =>
      have hac := homog_zero_eq_C ha
      have hpc : piAlg (MvPolynomial.C (a.coeff 0)) = MvPolynomial.C (a.coeff 0) :=
        MvPolynomial.aeval_C _ _
      rw [hac, hpc] at hpa
      have hc0 : a.coeff 0 = 0 := by
        have := congrArg (MvPolynomial.coeff 0) hpa; simpa using this
      have ha0 : a = 0 := by rw [hac, hc0, map_zero]
      convert Ideal.zero_mem _
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero, ha0,
        Localization.mk_zero]
    | succ m' =>
      obtain ⟨q₂, q₃, hq₂, hq₃, haq⟩ := ker_piAlg_homog ha hpa
      let w₂ : HomogeneousLocalization.Away (coordGrading 3) (MvPolynomial.X i) :=
        HomogeneousLocalization.mk ⟨m', ⟨q₂, hq₂⟩,
          ⟨MvPolynomial.X i ^ m', homog_pow_X i m'⟩, pow_mem (Submonoid.mem_powers _) (m')⟩
      let w₃ : HomogeneousLocalization.Away (coordGrading 3) (MvPolynomial.X i) :=
        HomogeneousLocalization.mk ⟨m', ⟨q₃, hq₃⟩,
          ⟨MvPolynomial.X i ^ m', homog_pow_X i m'⟩, pow_mem (Submonoid.mem_powers _) (m')⟩
      have heq : HomogeneousLocalization.mk ⟨m' + 1, ⟨a, ha⟩,
          ⟨MvPolynomial.X i ^ (m' + 1), homog_pow_X i (m' + 1)⟩,
            pow_mem (Submonoid.mem_powers _) (m' + 1)⟩ =
          w₂ * awayRatio 3 i 2 + w₃ * awayRatio 3 i 3 := by
        apply HomogeneousLocalization.val_injective
        simp only [w₂, w₃, awayRatio, HomogeneousLocalization.val_add,
          HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk, Localization.mk_mul,
          Localization.add_mk_self, haq, pow_succ, mul_comm q₂, mul_comm q₃]
        rfl
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ w₂ hgen2) (Ideal.mul_mem_left _ w₃ hgen3)
  fin_cases i
  · have hx0 : (piGraded (MvPolynomial.X 0) : CoordRing 1) ≠ 0 := by
      change piAlg (MvPolynomial.X 0) ≠ 0; rw [piAlg_X0]; exact MvPolynomial.X_ne_zero 0
    exact hsplit_case ((mul_eq_zero.mp hseq).resolve_left (pow_ne_zero k hx0))
  · have hx1 : (piGraded (MvPolynomial.X 1) : CoordRing 1) ≠ 0 := by
      change piAlg (MvPolynomial.X 1) ≠ 0; rw [piAlg_X1]; exact MvPolynomial.X_ne_zero 1
    exact hsplit_case ((mul_eq_zero.mp hseq).resolve_left (pow_ne_zero k hx1))
  · have h1 : awayRatio 3 2 2 = 1 := by
      apply HomogeneousLocalization.val_injective
      simp only [awayRatio, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one,
        ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp⟩
    have := Ideal.mul_mem_left _
      (HomogeneousLocalization.mk ⟨m, ⟨a, ha⟩, ⟨MvPolynomial.X 2 ^ m, homog_pow_X 2 m⟩,
        pow_mem (Submonoid.mem_powers _) m⟩) hgen2
    change _ * awayRatio 3 2 2 ∈ _ at this
    rwa [h1, mul_one] at this
  · have h1 : awayRatio 3 3 3 = 1 := by
      apply HomogeneousLocalization.val_injective
      simp only [awayRatio, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one,
        ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp⟩
    have := Ideal.mul_mem_left _
      (HomogeneousLocalization.mk ⟨m, ⟨a, ha⟩, ⟨MvPolynomial.X 3 ^ m, homog_pow_X 3 m⟩,
        pow_mem (Submonoid.mem_powers _) m⟩) hgen3
    change _ * awayRatio 3 3 3 ∈ _ at this
    rwa [h1, mul_one] at this

private noncomputable def genIdeal (U : (projSpace 3).affineOpens) :
    Ideal Γ(projSpace 3, U.1) :=
  Ideal.span {s : Γ(projSpace 3, U.1) |
    ∃ (j : Fin 3) (t : twistSubmodule 3 (dEx j) U.1),
      ∀ x : U.1,
        (twistMulLin 3 (zero_add (dEx j)).symm (fEx j) (hfEx j) U.1 t).1 x = (s.1 x).val}

lemma section_of_twist0 {n : ℕ} (U : Opens (projSpace n)) (t : twistSubmodule n 0 U) :
    ∃ s : Γ(projSpace n, U), ∀ x : U, (s.1 x).val = t.1 x := by
  have hval : ∀ x : U, ∃ z : @HomogeneousLocalization.AtPrime _ _ _ _ _ (coordGrading n)
      x.1.asHomogeneousIdeal.toIdeal x.1.isPrime, z.val = t.1 x := fun x => by
    obtain ⟨V, hxV, hVU, r, a, b, ha, hb, hV⟩ := t.2 x
    obtain ⟨hy, eqy⟩ := hV ⟨x.1, hxV⟩
    rw [add_zero] at hb
    exact ⟨HomogeneousLocalization.mk ⟨r, ⟨a, ha⟩, ⟨b, hb⟩, hy⟩, eqy.symm⟩
  let sfun : ∀ x : U, @HomogeneousLocalization.AtPrime _ _ _ _ _ (coordGrading n)
      x.1.asHomogeneousIdeal.toIdeal x.1.isPrime := fun x => Classical.choose (hval x)
  have hsfun : ∀ x : U, (sfun x).val = t.1 x := fun x => Classical.choose_spec (hval x)
  have hloc : (ProjectiveSpectrum.StructureSheaf.isLocallyFraction (coordGrading n)).pred sfun := by
    intro x
    obtain ⟨V, hxV, hVU, r, a, b, ha, hb, hV⟩ := t.2 x
    rw [add_zero] at hb
    refine ⟨V, hxV, homOfLE hVU, r, ⟨a, ha⟩, ⟨b, hb⟩, fun y => (hV y).choose, fun y => ?_⟩
    exact HomogeneousLocalization.val_injective _
      ((hsfun ⟨y.1, hVU y.2⟩).trans (hV y).choose_spec)
  exact ⟨⟨sfun, hloc⟩, hsfun⟩

noncomputable def secVal {n : ℕ} {U : Opens (projSpace n)} (s : Γ(projSpace n, U))
    (x : U) : StalkLoc n x.1 := (s.1 x).val

lemma secVal_one {n : ℕ} {U : Opens (projSpace n)} (x : U) :
    secVal (1 : Γ(projSpace n, U)) x = 1 := HomogeneousLocalization.val_one

lemma secVal_zero {n : ℕ} {U : Opens (projSpace n)} (x : U) :
    secVal (0 : Γ(projSpace n, U)) x = 0 := HomogeneousLocalization.val_zero

lemma secVal_add {n : ℕ} {U : Opens (projSpace n)} (a b : Γ(projSpace n, U)) (x : U) :
    secVal (a + b) x = secVal a x + secVal b x := HomogeneousLocalization.val_add _ _

lemma secVal_mul {n : ℕ} {U : Opens (projSpace n)} (a b : Γ(projSpace n, U)) (x : U) :
    secVal (a * b) x = secVal a x * secVal b x := HomogeneousLocalization.val_mul _ _

lemma secVal_pow {n : ℕ} {U : Opens (projSpace n)} (a : Γ(projSpace n, U)) (k : ℕ) (x : U) :
    secVal (a ^ k) x = secVal a x ^ k := by
  induction k with
  | zero => simp only [pow_zero]; exact secVal_one x
  | succ k ih => rw [pow_succ, pow_succ, secVal_mul, ih]

lemma secVal_res {n : ℕ} {U V : Opens (projSpace n)} (h : V ≤ U) (s : Γ(projSpace n, U))
    (x : V) : secVal (((projSpace n).presheaf.map (homOfLE h).op).hom s) x =
      secVal s ⟨x.1, h x.2⟩ := rfl

private lemma twist_smul_section {n e : ℕ} (U : Opens (projSpace n))
    (r : Γ(projSpace n, U)) (t : twistSubmodule n e U) :
    ∃ rt : twistSubmodule n e U, ∀ x : U, rt.1 x = secVal r x * t.1 x := by
  refine ⟨⟨fun x => secVal r x * t.1 x, fun x => ?_⟩, fun _ => rfl⟩
  obtain ⟨V₁, hx1, iV1, m₁, ⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, hnin1, h1⟩ := r.2 x
  have hV1 : V₁ ≤ U := leOfHom iV1
  obtain ⟨V₂, hx2, hV2, m₂, a₂, b₂, ha₂, hb₂, h2⟩ := t.2 x
  refine ⟨V₁ ⊓ V₂, ⟨hx1, hx2⟩, inf_le_left.trans hV1, m₁ + m₂, a₁ * a₂, b₁ * b₂,
    ha₁.mul ha₂, by convert hb₁.mul hb₂ using 1; omega, fun y => ?_⟩
  have hy1 : b₁ ∈ primeComplOf n y.1 := hnin1 ⟨y.1, y.2.1⟩
  obtain ⟨hy2, eq2⟩ := h2 ⟨y.1, y.2.2⟩
  have hmul : b₁ * b₂ ∈ primeComplOf n y.1 := (primeComplOf n y.1).mul_mem hy1 hy2
  refine ⟨hmul, ?_⟩
  have eq1' : secVal r ⟨y.1, hV1 y.2.1⟩ = Localization.mk a₁ ⟨b₁, hy1⟩ :=
    congrArg HomogeneousLocalization.val (h1 ⟨y.1, y.2.1⟩)
  change secVal r ⟨y.1, hV1 y.2.1⟩ * t.1 ⟨y.1, hV2 y.2.2⟩ = _
  rw [eq1', eq2, Localization.mk_mul]; rfl

lemma awayToSection_val (n : ℕ) (l : Fin (n + 1)) {m : ℕ} (a : CoordRing n)
    (ha : a.IsHomogeneous m) (y : pbo n (MvPolynomial.X l)) :
    secVal ((Proj.awayToSection (coordGrading n) (MvPolynomial.X l)).hom
      (HomogeneousLocalization.mk ⟨m, ⟨a, ha⟩,
        ⟨MvPolynomial.X l ^ m, homog_pow_X l m⟩,
        pow_mem (Submonoid.mem_powers _) (m)⟩)) y =
      Localization.mk a ⟨MvPolynomial.X l ^ m,
        (primeComplOf n y.1).pow_mem y.2 m⟩ := by
  have happ := ProjectiveSpectrum.Proj.awayToSection_apply (coordGrading n) (MvPolynomial.X l)
    (HomogeneousLocalization.mk ⟨m, ⟨a, ha⟩,
      ⟨MvPolynomial.X l ^ m, homog_pow_X l m⟩, pow_mem (Submonoid.mem_powers _) m⟩) y
  refine happ.trans ?_
  rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk',
    ← Localization.mk_eq_mk']
  rfl

private lemma basicOpen_awayToSection_mem (n : ℕ) (l : Fin (n + 1)) {m : ℕ} (a : CoordRing n)
    (ha : a.IsHomogeneous m) (y : pbo n (MvPolynomial.X l)) :
    y.1 ∈ (projSpace n).basicOpen ((Proj.awayToSection (coordGrading n) (MvPolynomial.X l)).hom
      (HomogeneousLocalization.mk ⟨m, ⟨a, ha⟩,
        ⟨MvPolynomial.X l ^ m, homog_pow_X l m⟩, pow_mem (Submonoid.mem_powers _) (m)⟩)) ↔
      a ∈ primeComplOf n y.1 := by
  let s : Γ(projSpace n, pbo n (MvPolynomial.X l)) :=
    (Proj.awayToSection (coordGrading n) (MvPolynomial.X l)).hom
      (HomogeneousLocalization.mk ⟨m, ⟨a, ha⟩,
        ⟨MvPolynomial.X l ^ m, homog_pow_X l m⟩, pow_mem (Submonoid.mem_powers _) (m)⟩)
  change y.1 ∈ (projSpace n).basicOpen s ↔ a ∈ primeComplOf n y.1
  rw [(projSpace n).mem_basicOpen s y.1 y.2]
  constructor
  · intro hu
    by_contra ha_not
    have hgerm : IsUnit (s.1 y) := by
      have h1 : (Proj.stalkIso' (coordGrading n) y.1).toRingHom
          (((projSpace n).presheaf.germ _ y.1 y.2).hom s) = s.1 y :=
        Proj.stalkIso'_germ (coordGrading n) (pbo n (MvPolynomial.X l)) y.1 y.2 s
      exact h1 ▸ hu.map (Proj.stalkIso' (coordGrading n) y.1).toRingHom
    obtain ⟨u, hu'⟩ := hgerm
    obtain ⟨⟨mu, ⟨au, hau⟩, ⟨bu, hbu0⟩, hbu⟩, hinv⟩ := HomogeneousLocalization.mk_surjective u.inv
    have hbu' : bu ∈ primeComplOf n y.1 := hbu
    have hmul : secVal s y * Localization.mk au ⟨bu, hbu'⟩ = 1 := by
      have h1 := congrArg HomogeneousLocalization.val u.val_inv
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, hu', ← hinv] at h1
      exact h1
    have hs_eq : secVal s y =
        Localization.mk a ⟨MvPolynomial.X l ^ m, (primeComplOf n y.1).pow_mem y.2 m⟩ :=
      awayToSection_val n l a ha y
    rw [hs_eq, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hmul
    obtain ⟨⟨c, hc⟩, hceq⟩ := hmul
    dsimp at hceq
    have hI : a ∈ y.1.asHomogeneousIdeal.toIdeal := Classical.not_not.mp ha_not
    have hmem : c * (1 * (a * au)) ∈ y.1.asHomogeneousIdeal.toIdeal := by
      rw [one_mul]
      exact y.1.asHomogeneousIdeal.toIdeal.mul_mem_left c
        (y.1.asHomogeneousIdeal.toIdeal.mul_mem_right au hI)
    have hmem' : c * (MvPolynomial.X l ^ m * bu) ∈ y.1.asHomogeneousIdeal.toIdeal := by
      have hceq' : c * (1 * (a * au)) = c * (MvPolynomial.X l ^ m * bu) := by
        rw [hceq, mul_one]
      exact hceq' ▸ hmem
    exact (primeComplOf n y.1).mul_mem hc
      ((primeComplOf n y.1).mul_mem ((primeComplOf n y.1).pow_mem y.2 m) hbu') hmem'
  · intro hay
    have hinv_loc : y.1 ∈ pbo n (MvPolynomial.X l) ⊓ pbo n a := ⟨y.2, hay⟩
    let W : Opens (projSpace n) := pbo n (MvPolynomial.X l) ⊓ pbo n a
    let sinv : Γ(projSpace n, W) :=
      ⟨fun z => HomogeneousLocalization.mk ⟨m, ⟨MvPolynomial.X l ^ m, homog_pow_X l m⟩,
          ⟨a, ha⟩, z.2.2⟩,
       fun z => ⟨W, z.2, homOfLE le_rfl, m, ⟨MvPolynomial.X l ^ m, homog_pow_X l m⟩, ⟨a, ha⟩,
         fun w => w.2.2, fun _ => rfl⟩⟩
    let sW : Γ(projSpace n, W) :=
      ((projSpace n).presheaf.map (homOfLE (inf_le_left : W ≤ _)).op).hom s
    have hmul1 : sW * sinv = 1 := by
      apply Subtype.ext; funext z; apply HomogeneousLocalization.val_injective
      change secVal (sW * sinv) z = secVal (1 : Γ(projSpace n, W)) z
      rw [secVal_mul sW sinv z, secVal_one z]
      have hsW : secVal sW z =
          Localization.mk a ⟨MvPolynomial.X l ^ m, (primeComplOf n z.1).pow_mem z.2.1 m⟩ :=
        awayToSection_val n l a ha ⟨z.1, z.2.1⟩
      have hsinv : secVal sinv z =
          Localization.mk (MvPolynomial.X l ^ m) ⟨a, z.2.2⟩ := rfl
      rw [hsW, hsinv, Localization.mk_mul, ← Localization.mk_one,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm a]⟩
    have hg : ((projSpace n).presheaf.germ W y.1 hinv_loc).hom sW =
        ((projSpace n).presheaf.germ _ y.1 y.2).hom s :=
      TopCat.Presheaf.germ_res_apply (projSpace n).presheaf (homOfLE inf_le_left) y.1 hinv_loc s
    rw [← hg]
    exact IsUnit.of_mul_eq_one (((projSpace n).presheaf.germ W y.1 hinv_loc).hom sinv)
      (by rw [← map_mul, hmul1, map_one])

private lemma section_eq_at_point {n : ℕ} {U : Opens (projSpace n)}
    (s₁ s₂ : Γ(projSpace n, U)) (h : s₁ = s₂) (x : U) : secVal s₁ x = secVal s₂ x :=
  congrArg (fun s : Γ(projSpace n, U) => secVal s x) h

private lemma exists_twist_div_X (U : (projSpace 3).affineOpens) (h : Γ(projSpace 3, U.1))
    (i : Fin 4) (hle : (projSpace 3).basicOpen h ≤ pbo 3 (MvPolynomial.X i)) :
    ∃ τ : twistSubmodule 3 1 U.1,
      ∀ x : U.1, algebraMap (CoordRing 3) (StalkLoc 3 x.1) (MvPolynomial.X i) * τ.1 x =
        secVal h x := by
  have hloc : ∀ x : U.1, ∃ (W : Opens (projSpace 3)) (_ : x.1 ∈ W) (hWU : W ≤ U.1)
      (r : ℕ) (a b : CoordRing 3) (_ : a.IsHomogeneous r) (_ : b.IsHomogeneous (r + 1)),
      ∀ y : W, ∃ hy : b ∈ primeComplOf 3 y.1,
        algebraMap (CoordRing 3) (StalkLoc 3 y.1) (MvPolynomial.X i) *
          Localization.mk a ⟨b, hy⟩ = secVal h ⟨y.1, hWU y.2⟩ := by
    intro x
    obtain ⟨l, hxl⟩ := exists_coord_notMem 3 x.1
    let Ul : Opens (projSpace 3) := pbo 3 (MvPolynomial.X l)
    have hUl : IsAffineOpen Ul := isAffineOpen_pbo_X 3 l
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 hUl x.1 ⟨x.2, hxl⟩
    have hWU : (projSpace 3).basicOpen g ≤ U.1 := hfg ▸ (projSpace 3).basicOpen_le f
    have hWUl : (projSpace 3).basicOpen g ≤ Ul := (projSpace 3).basicOpen_le g
    let resG := ((projSpace 3).presheaf.map (homOfLE hWUl).op).hom
    let hW : Γ(projSpace 3, (projSpace 3).basicOpen g) :=
      ((projSpace 3).presheaf.map (homOfLE hWU).op).hom h
    have hlocG := hUl.isLocalization_basicOpen g
    obtain ⟨⟨u, ⟨s_gk, k, hgk⟩⟩, hu_eq⟩ :=
      @IsLocalization.surj _ _ (Submonoid.powers g) _ _ _ hlocG hW
    dsimp at hgk hu_eq; subst hgk
    let isoAw := Proj.basicOpenIsoAway (coordGrading 3) (MvPolynomial.X l)
      (MvPolynomial.isHomogeneous_X ℂ l) one_pos
    let aw := (Proj.awayToSection (coordGrading 3) (MvPolynomial.X l)).hom
    have haw_iso : ∀ s : Γ(projSpace 3, Ul), aw (isoAw.inv.hom s) = s := fun s =>
      ConcreteCategory.congr_hom isoAw.inv_hom_id s
    let g₀ := isoAw.inv.hom g
    let u₀ := isoAw.inv.hom u
    have hsub : (projSpace 3).basicOpen (g * u) ≤ (projSpace 3).basicOpen (aw (awayRatio 3 l i)) :=
      by
      intro y hy
      rw [Scheme.basicOpen_mul] at hy
      have hyU : y ∈ U.1 := hWU hy.1
      have hyUl : y ∈ Ul := hWUl hy.1
      have hyi : y ∈ pbo 3 (MvPolynomial.X i) := by
        apply hle
        rw [(projSpace 3).mem_basicOpen h y hyU]
        have hu_unit : IsUnit (((projSpace 3).presheaf.germ _ y hy.1).hom (resG u)) := by
          have := ((projSpace 3).mem_basicOpen u y hyUl).mp hy.2
          rwa [← TopCat.Presheaf.germ_res_apply (projSpace 3).presheaf (homOfLE hWUl) y hy.1 u]
            at this
        have hprod : ((projSpace 3).presheaf.germ _ y hy.1).hom hW *
            ((projSpace 3).presheaf.germ _ y hy.1).hom (resG (g ^ k)) =
            ((projSpace 3).presheaf.germ _ y hy.1).hom (resG u) := by
          rw [← map_mul]; exact congrArg _ hu_eq
        have hhW_unit : IsUnit (((projSpace 3).presheaf.germ _ y hy.1).hom hW) := by
          rw [← hprod] at hu_unit; exact isUnit_of_mul_isUnit_left hu_unit
        rwa [TopCat.Presheaf.germ_res_apply (projSpace 3).presheaf (homOfLE hWU) y hy.1 h]
          at hhW_unit
      have hrat : awayRatio 3 l i = HomogeneousLocalization.mk
          ⟨1, ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩,
            ⟨MvPolynomial.X l ^ 1, homog_pow_X l 1⟩,
            pow_mem (Submonoid.mem_powers _) 1⟩ := by
        apply HomogeneousLocalization.val_injective
        simp [awayRatio, HomogeneousLocalization.val_mk]
      rw [hrat]
      exact (basicOpen_awayToSection_mem 3 l (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X ℂ i) ⟨y, hyUl⟩).mpr hyi
    have hsub_spec : PrimeSpectrum.basicOpen (g * u) ≤
        PrimeSpectrum.basicOpen (aw (awayRatio 3 l i)) := by
      intro p hp
      have hpre1 : hUl.fromSpec ⁻¹ᵁ (projSpace 3).basicOpen (g * u) =
          PrimeSpectrum.basicOpen (g * u) := hUl.fromSpec_preimage_basicOpen (g * u)
      have hpre2 : hUl.fromSpec ⁻¹ᵁ (projSpace 3).basicOpen (aw (awayRatio 3 l i)) =
          PrimeSpectrum.basicOpen (aw (awayRatio 3 l i)) :=
        hUl.fromSpec_preimage_basicOpen (aw (awayRatio 3 l i))
      have himg : hUl.fromSpec.base p ∈ (projSpace 3).basicOpen (g * u) :=
        (hpre1.ge : _) hp
      exact (hpre2.le : _) (hsub himg)
    have hrad : g * u ∈ (Ideal.span {aw (awayRatio 3 l i)}).radical := by
      rw [Ideal.radical_eq_sInf (Ideal.span {aw (awayRatio 3 l i)})]
      refine Ideal.mem_sInf.mpr fun P ⟨hP1, hP2⟩ => ?_
      by_contra hgu
      have hp : (⟨P, hP2⟩ : PrimeSpectrum _) ∈ PrimeSpectrum.basicOpen (g * u) := hgu
      exact hsub_spec hp (hP1 (Ideal.subset_span rfl))
    obtain ⟨M, hM⟩ := hrad
    rw [Ideal.mem_span_singleton] at hM
    have hdvd_aw : awayRatio 3 l i ∣ (g₀ * u₀) ^ M := by
      obtain ⟨w, hw⟩ := hM
      refine ⟨isoAw.inv.hom w, ?_⟩
      have hrinv : isoAw.inv.hom (aw (awayRatio 3 l i)) = awayRatio 3 l i :=
        ConcreteCategory.congr_hom isoAw.hom_inv_id (awayRatio 3 l i)
      let invHom : Γ(projSpace 3, Ul) →+*
          HomogeneousLocalization.Away (coordGrading 3) (MvPolynomial.X l) := isoAw.inv.hom
      have hgm : invHom ((g * u) ^ M) = (g₀ * u₀) ^ M := by
        rw [map_pow invHom, map_mul invHom]; rfl
      let rUl : Γ(projSpace 3, Ul) := aw (awayRatio 3 l i)
      let wUl : Γ(projSpace 3, Ul) := w
      calc (g₀ * u₀) ^ M = invHom ((g * u) ^ M) := hgm.symm
        _ = invHom (rUl * wUl) := congrArg invHom hw
        _ = awayRatio 3 l i * invHom wUl := by
          rw [map_mul invHom rUl wUl]; exact congrArg (· * _) hrinv
    obtain ⟨v₀, hv₀⟩ := away_ratio_dvd_of_dvd_pow l i (g₀ * u₀) hdvd_aw
    obtain ⟨d, c, hc, hg₀⟩ := away_rep_X l g₀
    obtain ⟨m, a, ha, hv₀'⟩ := away_rep_X l v₀
    let num : CoordRing 3 := a * (MvPolynomial.X l ^ d) ^ (k + 1)
    let den : CoordRing 3 := MvPolynomial.X l ^ (m + 1) * c ^ (k + 1)
    have hnum : num.IsHomogeneous (m + d * (k + 1)) :=
      ha.mul (by simpa using (homog_pow_X l d).pow (k + 1))
    have hden : den.IsHomogeneous (m + d * (k + 1) + 1) := by
      have := (homog_pow_X l (m + 1)).mul (hc.pow (k + 1))
      convert this using 1; ring
    refine ⟨(projSpace 3).basicOpen g, hfg ▸ hxf, hWU, m + d * (k + 1), num, den, hnum, hden,
      fun y => ?_⟩
    have hyUl : y.1 ∈ Ul := hWUl y.2
    have hcy : c ∈ primeComplOf 3 y.1 := by
      have hg_eq : g = aw (HomogeneousLocalization.mk ⟨d, ⟨c, hc⟩,
          ⟨MvPolynomial.X l ^ d, homog_pow_X l d⟩, pow_mem (Submonoid.mem_powers _) (d)⟩) := by
        rw [← hg₀]; exact (haw_iso g).symm
      exact (basicOpen_awayToSection_mem 3 l c hc ⟨y.1, hyUl⟩).mp (hg_eq ▸ y.2)
    have hdeny : den ∈ primeComplOf 3 y.1 :=
      (primeComplOf 3 y.1).mul_mem ((primeComplOf 3 y.1).pow_mem hyUl (m + 1))
        ((primeComplOf 3 y.1).pow_mem hcy (k + 1))
    refine ⟨hdeny, ?_⟩
    let gAw : Γ(projSpace 3, Ul) := aw (HomogeneousLocalization.mk ⟨d, ⟨c, hc⟩,
      ⟨MvPolynomial.X l ^ d, homog_pow_X l d⟩,
      pow_mem (Submonoid.mem_powers _) d⟩)
    have hg_eq0 : g = gAw := by dsimp only [gAw]; rw [← hg₀]; exact (haw_iso g).symm
    have hg_val : secVal g ⟨y.1, hyUl⟩ =
        Localization.mk c ⟨MvPolynomial.X l ^ d, (primeComplOf 3 y.1).pow_mem hyUl d⟩ := by
      have h1 := section_eq_at_point g gAw hg_eq0 ⟨y.1, hyUl⟩
      have h2 := awayToSection_val 3 l c hc ⟨y.1, hyUl⟩
      exact h1.trans h2
    have hgu_eq : g * u = aw (awayRatio 3 l i) * aw v₀ :=
      (congrArg₂ (· * ·) (haw_iso g).symm (haw_iso u).symm).trans
        (((map_mul aw g₀ u₀).symm.trans (congrArg aw hv₀)).trans (map_mul aw _ _))
    have hgu_val : secVal g ⟨y.1, hyUl⟩ * secVal u ⟨y.1, hyUl⟩ =
        Localization.mk (MvPolynomial.X i) ⟨MvPolynomial.X l, hyUl⟩ *
          Localization.mk a ⟨MvPolynomial.X l ^ m, (primeComplOf 3 y.1).pow_mem hyUl m⟩ := by
      let rSec : Γ(projSpace 3, Ul) := aw (awayRatio 3 l i)
      let vSec : Γ(projSpace 3, Ul) := aw v₀
      have hpt : secVal (g * u) ⟨y.1, hyUl⟩ = secVal (rSec * vSec) ⟨y.1, hyUl⟩ :=
        section_eq_at_point (g * u) (rSec * vSec) hgu_eq ⟨y.1, hyUl⟩
      rw [secVal_mul g u, secVal_mul rSec vSec] at hpt
      have hv_val : secVal vSec ⟨y.1, hyUl⟩ =
          Localization.mk a ⟨MvPolynomial.X l ^ m, (primeComplOf 3 y.1).pow_mem hyUl m⟩ := by
        dsimp only [vSec]; rw [hv₀']; exact awayToSection_val 3 l a ha ⟨y.1, hyUl⟩
      have hr_val : secVal rSec ⟨y.1, hyUl⟩ =
          Localization.mk (MvPolynomial.X i) ⟨MvPolynomial.X l, hyUl⟩ := by
        have hratio : awayRatio 3 l i = HomogeneousLocalization.mk
            ⟨1, ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩,
              ⟨MvPolynomial.X l ^ 1, homog_pow_X l 1⟩,
              pow_mem (Submonoid.mem_powers _) 1⟩ := by
          apply HomogeneousLocalization.val_injective
          simp [awayRatio, HomogeneousLocalization.val_mk]
        dsimp only [rSec, aw]; rw [hratio]
        refine (awayToSection_val 3 l (MvPolynomial.X i)
          (MvPolynomial.isHomogeneous_X ℂ i) ⟨y.1, hyUl⟩).trans ?_
        congr 1; exact Subtype.ext (pow_one _)
      rw [hpt, hr_val, hv_val]
    have hu_pt : secVal h ⟨y.1, hWU y.2⟩ * secVal g ⟨y.1, hyUl⟩ ^ k = secVal u ⟨y.1, hyUl⟩ := by
      have hpt := section_eq_at_point (hW * resG (g ^ k)) (resG u) hu_eq y
      rwa [secVal_mul, secVal_res, secVal_res, secVal_pow, secVal_res] at hpt
    have hgk1 : secVal h ⟨y.1, hWU y.2⟩ * secVal g ⟨y.1, hyUl⟩ ^ (k + 1) =
        Localization.mk (MvPolynomial.X i) ⟨MvPolynomial.X l, hyUl⟩ *
          Localization.mk a ⟨MvPolynomial.X l ^ m, (primeComplOf 3 y.1).pow_mem hyUl m⟩ := by
      rw [pow_succ, ← mul_assoc, hu_pt, mul_comm, hgu_val]
    have : IsDomain (StalkLoc 3 y.1) := stalk_isDomain 3 y.1
    have hgc_ne : secVal g ⟨y.1, hyUl⟩ ^ (k + 1) ≠ 0 := by
      rw [hg_val]
      refine pow_ne_zero (k + 1) fun h0 => ?_
      rw [loc_mk_eq_zero_iff] at h0
      obtain ⟨⟨s, hs⟩, hsc⟩ := h0
      rcases mul_eq_zero.mp hsc with rfl | rfl
      · exact hs (y.1.asHomogeneousIdeal.toIdeal.zero_mem)
      · exact hcy (y.1.asHomogeneousIdeal.toIdeal.zero_mem)
    apply mul_right_cancel₀ hgc_ne
    rw [hgk1, hg_val, ← Localization.mk_one_eq_algebraMap]
    have hpow_mk : ∀ (q : ℕ),
        (Localization.mk c ⟨MvPolynomial.X l ^ d,
          (primeComplOf 3 y.1).pow_mem hyUl d⟩ : StalkLoc 3 y.1) ^ q =
          Localization.mk (c ^ q) ⟨(MvPolynomial.X l ^ d) ^ q,
            (primeComplOf 3 y.1).pow_mem ((primeComplOf 3 y.1).pow_mem hyUl d) q⟩ := fun q => by
      induction q with
      | zero => simp
      | succ q' ih => rw [pow_succ, ih, Localization.mk_mul]; simp [pow_succ]
    rw [hpow_mk (k + 1), Localization.mk_mul, Localization.mk_mul, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, Submonoid.coe_mul, one_mul, num, den,
      pow_succ (MvPolynomial.X l) m]
    ring
  let τfun : ∀ x : U.1, StalkLoc 3 x.1 := fun x => by
    have sp := Classical.choose_spec (hloc x)
    let hxW := sp.choose
    let a := sp.choose_spec.choose_spec.choose_spec.choose
    let b := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hW := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2
    exact Localization.mk a ⟨b, (hW ⟨x.1, hxW⟩).choose⟩
  have hτeq : ∀ x : U.1,
      algebraMap (CoordRing 3) (StalkLoc 3 x.1) (MvPolynomial.X i) * τfun x = secVal h x :=
    fun x => by
      have sp := Classical.choose_spec (hloc x)
      exact (sp.choose_spec.choose_spec.choose_spec.choose_spec
        |>.choose_spec.choose_spec.2 ⟨x.1, sp.choose⟩).choose_spec
  refine ⟨⟨τfun, fun x => ?_⟩, hτeq⟩
  obtain ⟨W, hxW, hWU, r, a, b, ha, hb, hW⟩ := hloc x
  refine ⟨W, hxW, hWU, r, a, b, ha, hb, fun y => ?_⟩
  obtain ⟨hy, eqy⟩ := hW y
  refine ⟨hy, ?_⟩
  have : IsDomain (StalkLoc 3 y.1) := stalk_isDomain 3 y.1
  exact mul_left_cancel₀ (algebraMap_stalk_ne_zero 3 y.1 (MvPolynomial.X_ne_zero i))
    ((hτeq ⟨y.1, hWU y.2⟩).trans eqy.symm)

noncomputable def piStalkMap (y : projSpace 1) :
    StalkLoc 3 (iotaEx.base y) →+* StalkLoc 1 y :=
  IsLocalization.map (M := primeComplOf 3 (iotaEx.base y)) (T := primeComplOf 1 y)
    (StalkLoc 1 y) piAlg.toRingHom (fun _ hg => hg)

lemma piStalkMap_algebraMap (y : projSpace 1) (g : CoordRing 3) :
    piStalkMap y (algebraMap (CoordRing 3) (StalkLoc 3 (iotaEx.base y)) g) =
      algebraMap (CoordRing 1) (StalkLoc 1 y) (piAlg g) :=
  IsLocalization.map_eq (M := primeComplOf 3 (iotaEx.base y)) (T := primeComplOf 1 y) _ g

lemma piStalkMap_mk (y : projSpace 1) (a : CoordRing 3)
    (b : primeComplOf 3 (iotaEx.base y)) :
    piStalkMap y (Localization.mk a b) = Localization.mk (piAlg a) ⟨piAlg b.1, b.2⟩ := by
  have hbmul : (Localization.mk a b : StalkLoc 3 (iotaEx.base y)) *
      algebraMap (CoordRing 3) (StalkLoc 3 (iotaEx.base y)) b.1 =
      algebraMap (CoordRing 3) (StalkLoc 3 (iotaEx.base y)) a := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
  have h1 := congrArg (piStalkMap y) hbmul
  rw [map_mul, piStalkMap_algebraMap, piStalkMap_algebraMap] at h1
  have h2 : (Localization.mk (piAlg a) ⟨piAlg b.1, b.2⟩ : StalkLoc 1 y) *
      algebraMap (CoordRing 1) (StalkLoc 1 y) (piAlg b.1) =
      algebraMap (CoordRing 1) (StalkLoc 1 y) (piAlg a) := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
  have : IsDomain (StalkLoc 1 y) := stalk_isDomain 1 y
  have hbne : piAlg b.1 ≠ 0 := fun h0 => by
    have hz : piAlg b.1 ∈ y.asHomogeneousIdeal.toIdeal := by
      rw [h0]; exact y.asHomogeneousIdeal.toIdeal.zero_mem
    exact b.2 hz
  exact mul_right_cancel₀ (algebraMap_stalk_ne_zero 1 y hbne) (h1.trans h2.symm)

lemma iotaEx_ker_eq : iotaEx.ker = vanishingIdealSheaf 3 dEx fEx hfEx := by
  apply le_antisymm
  · rw [vanishingIdealSheaf, Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U s hs
    change s ∈ genIdeal U
    -- Step 1: on each standard chart `Ui = pbo 3 (X i)`, `iotaEx.ker.ideal Ui` is spanned by
    -- `aw (awayRatio 3 i 2)` and `aw (awayRatio 3 i 3)`.
    have hchart : ∀ i : Fin 4,
        iotaEx.ker.ideal ⟨pbo 3 (MvPolynomial.X i), isAffineOpen_pbo_X 3 i⟩ ≤
          Ideal.span
            {(Proj.awayToSection (coordGrading 3) (MvPolynomial.X i)).hom (awayRatio 3 i 2),
             (Proj.awayToSection (coordGrading 3) (MvPolynomial.X i)).hom (awayRatio 3 i 3)} := by
      intro i
      let Ui : (projSpace 3).affineOpens := ⟨pbo 3 (MvPolynomial.X i), isAffineOpen_pbo_X 3 i⟩
      let iso3 := Proj.basicOpenIsoAway (coordGrading 3) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X ℂ i) one_pos
      have hcomm := Proj.awayToSection_comp_appLE piGraded piGraded_irrelevant
        (MvPolynomial.isHomogeneous_X ℂ i)
      intro t ht
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at ht
      have hker : iso3.inv.hom t ∈
          RingHom.ker (HomogeneousLocalization.Away.map piGraded (MvPolynomial.X i)) := by
        rw [RingHom.mem_ker]
        have h1 : (Proj.awayToSection (coordGrading 1) (piGraded (MvPolynomial.X i))).hom
            (HomogeneousLocalization.Away.map piGraded (MvPolynomial.X i) (iso3.inv.hom t)) = 0 :=
              by
          have hc := ConcreteCategory.congr_hom hcomm (iso3.inv.hom t)
          have hiso : (Proj.awayToSection (coordGrading 3) (MvPolynomial.X i)).hom
              (iso3.inv.hom t) = t :=
            ConcreteCategory.congr_hom iso3.inv_hom_id t
          have hl : (iotaEx.appLE _ _ le_rfl).hom
              ((Proj.awayToSection (coordGrading 3) (MvPolynomial.X i)).hom
                (iso3.inv.hom t)) = 0 := by
            rw [hiso]; apply Subtype.ext; funext y
            exact congrArg (fun z : Γ(projSpace 1, iotaEx ⁻¹ᵁ Ui.1) => z.1 ⟨y.1, y.2⟩) ht
          exact hc.symm.trans hl
        fin_cases i
        · have : IsIso (Proj.awayToSection (coordGrading 1) (piGraded (MvPolynomial.X 0))) :=
            (inferInstance : IsIso (Proj.basicOpenIsoAway (coordGrading 1)
              (piGraded (MvPolynomial.X 0))
              (piAlg_X0.symm ▸ MvPolynomial.isHomogeneous_X ℂ 0) one_pos).hom)
          let e1 := asIso (Proj.awayToSection (coordGrading 1) (piGraded (MvPolynomial.X 0)))
          have := congrArg e1.inv.hom h1
          rw [map_zero] at this
          simpa using (ConcreteCategory.congr_hom e1.hom_inv_id _).symm.trans this
        · have : IsIso (Proj.awayToSection (coordGrading 1) (piGraded (MvPolynomial.X 1))) :=
            (inferInstance : IsIso (Proj.basicOpenIsoAway (coordGrading 1)
              (piGraded (MvPolynomial.X 1))
              (piAlg_X1.symm ▸ MvPolynomial.isHomogeneous_X ℂ 1) one_pos).hom)
          let e1 := asIso (Proj.awayToSection (coordGrading 1) (piGraded (MvPolynomial.X 1)))
          have := congrArg e1.inv.hom h1
          rw [map_zero] at this
          simpa using (ConcreteCategory.congr_hom e1.hom_inv_id _).symm.trans this
        · have hsub : Subsingleton
              (HomogeneousLocalization.Away (coordGrading 1) (piGraded (MvPolynomial.X 2))) :=
            HomogeneousLocalization.subsingleton _ (by
              change (0 : CoordRing 1) ∈ Submonoid.powers (piGraded (MvPolynomial.X 2))
              rw [show (piGraded (MvPolynomial.X 2) : CoordRing 1) = 0 from piAlg_X2]
              exact ⟨1, pow_one 0⟩)
          exact hsub.elim _ _
        · have hsub : Subsingleton
              (HomogeneousLocalization.Away (coordGrading 1) (piGraded (MvPolynomial.X 3))) :=
            HomogeneousLocalization.subsingleton _ (by
              change (0 : CoordRing 1) ∈ Submonoid.powers (piGraded (MvPolynomial.X 3))
              rw [show (piGraded (MvPolynomial.X 3) : CoordRing 1) = 0 from piAlg_X3]
              exact ⟨1, pow_one 0⟩)
          exact hsub.elim _ _
      have hmem := Ideal.mem_map_of_mem
        (Proj.awayToSection (coordGrading 3) (MvPolynomial.X i)).hom (away_ker_piGraded i hker)
      have hiso : (Proj.awayToSection (coordGrading 3) (MvPolynomial.X i)).hom (iso3.inv.hom t) =
          t := ConcreteCategory.congr_hom iso3.inv_hom_id t
      rw [hiso, Ideal.map_span] at hmem
      refine Ideal.span_mono ?_ hmem
      rintro _ ⟨w, rfl | rfl, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    -- Step 2: for every `h ∈ Γ(U)` with `D(h) ≤ pbo 3 (X i)`, some `h^K * s ∈ genIdeal U`.
    have hlocal : ∀ (h : Γ(projSpace 3, U.1)) (i : Fin 4),
        (projSpace 3).basicOpen h ≤ pbo 3 (MvPolynomial.X i) →
        ∃ K : ℕ, h ^ K * s ∈ genIdeal U := by
      intro h i hle
      obtain ⟨τ, hτ⟩ := exists_twist_div_X U h i hle
      let Dh : (projSpace 3).affineOpens := ⟨(projSpace 3).basicOpen h, U.2.basicOpen h⟩
      let Ui : (projSpace 3).affineOpens := ⟨pbo 3 (MvPolynomial.X i), isAffineOpen_pbo_X 3 i⟩
      let resU := ((projSpace 3).presheaf.map (homOfLE ((projSpace 3).basicOpen_le h)).op).hom
      let resI := ((projSpace 3).presheaf.map (homOfLE hle).op).hom
      let g₂ := resI ((Proj.awayToSection (coordGrading 3) (MvPolynomial.X i)).hom
        (awayRatio 3 i 2))
      let g₃ := resI ((Proj.awayToSection (coordGrading 3) (MvPolynomial.X i)).hom
        (awayRatio 3 i 3))
      have hsDh : resU s ∈ iotaEx.ker.ideal Dh := by
        rw [← iotaEx.ker.map_ideal (U := Dh) (V := U) ((projSpace 3).basicOpen_le h)]
        exact Ideal.mem_map_of_mem _ hs
      have hDh_le : iotaEx.ker.ideal Dh ≤ Ideal.span {g₂, g₃} := by
        rw [← iotaEx.ker.map_ideal (U := Dh) (V := Ui) hle]
        refine (Ideal.map_mono (hchart i)).trans (Ideal.map_le_iff_le_comap.mpr
          (Ideal.span_le.mpr ?_))
        rintro _ (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert g₂ _)
        · exact Ideal.subset_span (Set.mem_insert_of_mem g₂ rfl)
      obtain ⟨c₂, c₃, hc⟩ := Ideal.mem_span_pair.mp (hDh_le hsDh)
      have hlocH := U.2.isLocalization_basicOpen h
      obtain ⟨⟨r₂, ⟨_, k₂, hk₂⟩⟩, hr₂⟩ :=
        @IsLocalization.surj _ _ (Submonoid.powers h) _ _ _ hlocH c₂
      obtain ⟨⟨r₃, ⟨_, k₃, hk₃⟩⟩, hr₃⟩ :=
        @IsLocalization.surj _ _ (Submonoid.powers h) _ _ _ hlocH c₃
      dsimp at hk₂ hk₃ hr₂ hr₃; subst hk₂ hk₃
      obtain ⟨t₂, ht₂⟩ := twist_smul_section U.1 (r₂ * h ^ k₃) τ
      obtain ⟨t₃, ht₃⟩ := twist_smul_section U.1 (r₃ * h ^ k₂) τ
      obtain ⟨s₂, hs₂⟩ := section_of_twist0 U.1
        (twistMulLin 3 (zero_add 1).symm (fEx 0) (hfEx 0) U.1 t₂)
      obtain ⟨s₃, hs₃⟩ := section_of_twist0 U.1
        (twistMulLin 3 (zero_add 1).symm (fEx 1) (hfEx 1) U.1 t₃)
      have hs₂_mem : s₂ ∈ genIdeal U :=
        Ideal.subset_span ⟨0, t₂, fun x => (hs₂ x).symm⟩
      have hs₃_mem : s₃ ∈ genIdeal U :=
        Ideal.subset_span ⟨1, t₃, fun x => (hs₃ x).symm⟩
      have hres_eq : resU (h ^ (k₂ + k₃ + 1) * s) = resU (s₂ + s₃) := by
        apply Subtype.ext; funext y; apply HomogeneousLocalization.val_injective
        change secVal (resU (h ^ (k₂ + k₃ + 1) * s)) y = secVal (resU (s₂ + s₃)) y
        have hyU : y.1 ∈ U.1 := (projSpace 3).basicOpen_le h y.2
        have hyi : y.1 ∈ Ui.1 := hle y.2
        have hrat_val : ∀ j : Fin 4,
            secVal ((Proj.awayToSection (coordGrading 3) (MvPolynomial.X i)).hom
              (awayRatio 3 i j)) ⟨y.1, hyi⟩ =
            Localization.mk (MvPolynomial.X j) ⟨MvPolynomial.X i, hyi⟩ := fun j => by
          have hr : awayRatio 3 i j = HomogeneousLocalization.mk
              ⟨1, ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X ℂ j⟩,
                ⟨MvPolynomial.X i ^ 1, homog_pow_X i 1⟩,
                pow_mem (Submonoid.mem_powers _) 1⟩ := by
            apply HomogeneousLocalization.val_injective
            simp [awayRatio, HomogeneousLocalization.val_mk]
          rw [hr]
          refine (awayToSection_val 3 i (MvPolynomial.X j)
            (MvPolynomial.isHomogeneous_X ℂ j) ⟨y.1, hyi⟩).trans ?_
          congr 1; exact Subtype.ext (pow_one _)
        have hg₂_val : secVal g₂ y =
            Localization.mk (MvPolynomial.X 2) ⟨MvPolynomial.X i, hyi⟩ := hrat_val 2
        have hg₃_val : secVal g₃ y =
            Localization.mk (MvPolynomial.X 3) ⟨MvPolynomial.X i, hyi⟩ := hrat_val 3
        have hmul_g : ∀ (j : Fin 4),
            secVal h ⟨y.1, hyU⟩ * Localization.mk (MvPolynomial.X j) ⟨MvPolynomial.X i, hyi⟩ =
              algebraMap (CoordRing 3) (StalkLoc 3 y.1) (MvPolynomial.X j) * τ.1 ⟨y.1, hyU⟩ := by
          intro j
          rw [← hτ ⟨y.1, hyU⟩, ← Localization.mk_one_eq_algebraMap,
            ← Localization.mk_one_eq_algebraMap]
          have h1 : (Localization.mk (MvPolynomial.X i) (1 : primeComplOf 3 y.1) : StalkLoc 3 y.1) *
              Localization.mk (MvPolynomial.X j) ⟨MvPolynomial.X i, hyi⟩ =
              Localization.mk (MvPolynomial.X j) (1 : primeComplOf 3 y.1) := by
            rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp [mul_comm]⟩
          calc (Localization.mk (MvPolynomial.X i) 1 * τ.1 ⟨y.1, hyU⟩) *
                Localization.mk (MvPolynomial.X j) ⟨MvPolynomial.X i, hyi⟩
              = (Localization.mk (MvPolynomial.X i) 1 *
                  Localization.mk (MvPolynomial.X j) ⟨MvPolynomial.X i, hyi⟩) *
                  τ.1 ⟨y.1, hyU⟩ := by ring
            _ = _ := by rw [h1]
        have hc_pt := section_eq_at_point (c₂ * g₂ + c₃ * g₃) (resU s) hc y
        rw [secVal_add (c₂ * g₂) (c₃ * g₃) y, secVal_mul c₂ g₂ y, secVal_mul c₃ g₃ y] at hc_pt
        have hr₂_pt := section_eq_at_point (c₂ * resU (h ^ k₂)) (resU r₂) hr₂ y
        rw [secVal_mul c₂ (resU (h ^ k₂)) y,
          show secVal (resU (h ^ k₂)) y = secVal (h ^ k₂) ⟨y.1, hyU⟩ from rfl,
          secVal_pow h k₂,
          show secVal (resU r₂) y = secVal r₂ ⟨y.1, hyU⟩ from rfl] at hr₂_pt
        have hr₃_pt := section_eq_at_point (c₃ * resU (h ^ k₃)) (resU r₃) hr₃ y
        rw [secVal_mul c₃ (resU (h ^ k₃)) y,
          show secVal (resU (h ^ k₃)) y = secVal (h ^ k₃) ⟨y.1, hyU⟩ from rfl,
          secVal_pow h k₃,
          show secVal (resU r₃) y = secVal r₃ ⟨y.1, hyU⟩ from rfl] at hr₃_pt
        have hs₂y : secVal s₂ ⟨y.1, hyU⟩ =
            algebraMap (CoordRing 3) (StalkLoc 3 y.1) (MvPolynomial.X 2) *
              ((secVal r₂ ⟨y.1, hyU⟩ * secVal h ⟨y.1, hyU⟩ ^ k₃) * τ.1 ⟨y.1, hyU⟩) := by
          have h2 : secVal s₂ ⟨y.1, hyU⟩ =
              (twistMulLin 3 (zero_add 1).symm (fEx 0) (hfEx 0) U.1 t₂).1 ⟨y.1, hyU⟩ :=
            hs₂ ⟨y.1, hyU⟩
          rw [h2]; change algebraMap _ _ (fEx 0) * t₂.1 _ = _
          rw [ht₂, secVal_mul, secVal_pow]; rfl
        have hs₃y : secVal s₃ ⟨y.1, hyU⟩ =
            algebraMap (CoordRing 3) (StalkLoc 3 y.1) (MvPolynomial.X 3) *
              ((secVal r₃ ⟨y.1, hyU⟩ * secVal h ⟨y.1, hyU⟩ ^ k₂) * τ.1 ⟨y.1, hyU⟩) := by
          have h3 : secVal s₃ ⟨y.1, hyU⟩ =
              (twistMulLin 3 (zero_add 1).symm (fEx 1) (hfEx 1) U.1 t₃).1 ⟨y.1, hyU⟩ :=
            hs₃ ⟨y.1, hyU⟩
          rw [h3]; change algebraMap _ _ (fEx 1) * t₃.1 _ = _
          rw [ht₃, secVal_mul, secVal_pow]; rfl
        have hlhs : secVal (resU (h ^ (k₂ + k₃ + 1) * s)) y =
            secVal h ⟨y.1, hyU⟩ ^ (k₂ + k₃ + 1) * secVal (resU s) y := by
          change secVal (h ^ (k₂ + k₃ + 1) * s) ⟨y.1, hyU⟩ = _
          rw [secVal_mul (h ^ (k₂ + k₃ + 1)) s, secVal_pow h (k₂ + k₃ + 1)]; rfl
        have hrhs : secVal (resU (s₂ + s₃)) y =
            secVal s₂ ⟨y.1, hyU⟩ + secVal s₃ ⟨y.1, hyU⟩ :=
          secVal_add s₂ s₃ ⟨y.1, hyU⟩
        rw [hlhs, hrhs, ← hc_pt, hs₂y, hs₃y, hg₂_val, hg₃_val, pow_add, pow_add, pow_one]
        calc secVal h ⟨y.1, hyU⟩ ^ k₂ * secVal h ⟨y.1, hyU⟩ ^ k₃ * secVal h ⟨y.1, hyU⟩ *
              (secVal c₂ y * Localization.mk (MvPolynomial.X 2) ⟨MvPolynomial.X i, hyi⟩ +
               secVal c₃ y * Localization.mk (MvPolynomial.X 3) ⟨MvPolynomial.X i, hyi⟩)
            = (secVal c₂ y * secVal h ⟨y.1, hyU⟩ ^ k₂) * secVal h ⟨y.1, hyU⟩ ^ k₃ *
                (secVal h ⟨y.1, hyU⟩ *
                  Localization.mk (MvPolynomial.X 2) ⟨MvPolynomial.X i, hyi⟩) +
              (secVal c₃ y * secVal h ⟨y.1, hyU⟩ ^ k₃) * secVal h ⟨y.1, hyU⟩ ^ k₂ *
                (secVal h ⟨y.1, hyU⟩ *
                  Localization.mk (MvPolynomial.X 3) ⟨MvPolynomial.X i, hyi⟩) := by ring
          _ = _ := by rw [hr₂_pt, hr₃_pt, hmul_g 2, hmul_g 3]; ring
      obtain ⟨⟨m, hm⟩, hkill⟩ :=
        (@IsLocalization.eq_iff_exists _ _ (Submonoid.powers h) _ _ _ hlocH).mp hres_eq
      obtain ⟨km, rfl⟩ := hm
      refine ⟨km + (k₂ + k₃ + 1), ?_⟩
      have : h ^ (km + (k₂ + k₃ + 1)) * s = h ^ km * (s₂ + s₃) := by
        rw [pow_add, mul_assoc]; exact hkill
      rw [this]
      exact (genIdeal U).mul_mem_left _ ((genIdeal U).add_mem hs₂_mem hs₃_mem)
    -- Step 3: cover `U` by `D(h_x)` contained in standard charts; conclude `s ∈ genIdeal U`.
    let J : Ideal Γ(projSpace 3, U.1) :=
      { carrier := {r | r * s ∈ genIdeal U}
        add_mem' := fun {a b} ha hb => by
          change (a + b) * s ∈ genIdeal U
          rw [add_mul]; exact (genIdeal U).add_mem ha hb
        zero_mem' := by change 0 * s ∈ genIdeal U; rw [zero_mul]; exact (genIdeal U).zero_mem
        smul_mem' := fun c {a} ha => by
          change (c * a) * s ∈ genIdeal U
          rw [mul_assoc]; exact (genIdeal U).mul_mem_left c ha }
    suffices (1 : Γ(projSpace 3, U.1)) ∈ J by simpa [J] using this
    by_contra h1J
    have hJne : J ≠ ⊤ := fun htop => h1J (htop ▸ Submodule.mem_top)
    obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hJne
    have hMp : M.IsPrime := hMmax.isPrime
    let p : PrimeSpectrum Γ(projSpace 3, U.1) := ⟨M, hMp⟩
    let x : projSpace 3 := U.2.fromSpec.base p
    have hxU : x ∈ U.1 := by
      have : x ∈ Set.range U.2.fromSpec.base := Set.mem_range_self p
      rwa [U.2.range_fromSpec] at this
    obtain ⟨i, hxi⟩ := exists_coord_notMem 3 x
    obtain ⟨h, _, hfg, hxh⟩ :=
      exists_basicOpen_le_affine_inter U.2 (isAffineOpen_pbo_X 3 i) x ⟨hxU, hxi⟩
    have hle : (projSpace 3).basicOpen h ≤ pbo 3 (MvPolynomial.X i) :=
      hfg.trans_le ((projSpace 3).basicOpen_le _)
    obtain ⟨K, hK⟩ := hlocal h i hle
    have hhM : h ∈ M := hMp.mem_of_pow_mem K (hJM hK)
    have hpre : U.2.fromSpec ⁻¹ᵁ (projSpace 3).basicOpen h = PrimeSpectrum.basicOpen h :=
      U.2.fromSpec_preimage_basicOpen h
    have hnhM : p ∈ PrimeSpectrum.basicOpen h := (hpre.le : _) hxh
    exact hnhM hhM
  · refine Scheme.IdealSheafData.ofIdeals_mono fun U => Ideal.span_le.mpr ?_
    rintro s ⟨j, t, hst⟩
    change (iotaEx.app U.1).hom s = 0
    apply Subtype.ext; funext y; apply HomogeneousLocalization.val_injective
    obtain ⟨V, hxV, hVU, r, a, b, ha, hb, hV⟩ := t.2 ⟨iotaEx.base y.1, y.2⟩
    obtain ⟨hby, eqy⟩ := hV ⟨iotaEx.base y.1, hxV⟩
    have hsval : secVal s ⟨iotaEx.base y.1, y.2⟩ =
        Localization.mk (fEx j * a) ⟨b, hby⟩ := by
      have h1 : secVal s ⟨iotaEx.base y.1, y.2⟩ =
          (twistMulLin 3 (zero_add (dEx j)).symm (fEx j) (hfEx j) U.1 t).1
            ⟨iotaEx.base y.1, y.2⟩ := (hst ⟨iotaEx.base y.1, y.2⟩).symm
      rw [h1]
      change algebraMap _ _ (fEx j) * t.1 _ = _
      rw [eqy, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
    have hpi_fj : piAlg (fEx j) = 0 := by
      fin_cases j
      · exact piAlg_X2
      · exact piAlg_X3
      · change piAlg (MvPolynomial.X 0 * MvPolynomial.X 2 +
          MvPolynomial.X 1 * MvPolynomial.X 3) = 0
        simp [map_add, map_mul, piAlg_X2, piAlg_X3]
    obtain ⟨⟨ms, ⟨as, has⟩, ⟨bs, hbs⟩, hbs_mem⟩, hs_mk⟩ :=
      HomogeneousLocalization.mk_surjective (s.1 ⟨iotaEx.base y.1, y.2⟩)
    have hsval' : (Localization.mk as ⟨bs, hbs_mem⟩ : StalkLoc 3 (iotaEx.base y.1)) =
        Localization.mk (fEx j * a) ⟨b, hby⟩ := by
      rw [← hsval]; exact congrArg HomogeneousLocalization.val hs_mk
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hsval'
    obtain ⟨⟨c, hc⟩, hceq⟩ := hsval'
    dsimp at hceq
    have hpi_eq := congrArg piAlg hceq
    simp only [map_mul, hpi_fj, zero_mul, mul_zero] at hpi_eq
    have happ_val : secVal ((iotaEx.app U.1).hom s) y =
        Localization.mk (piAlg as) ⟨piAlg bs, hbs_mem⟩ := by
      have : (iotaEx.base y.1).asHomogeneousIdeal.toIdeal.IsPrime := (iotaEx.base y.1).isPrime
      have : y.1.asHomogeneousIdeal.toIdeal.IsPrime := y.1.isPrime
      let fhom := HomogeneousLocalization.localRingHom piGraded
        (iotaEx.base y.1).asHomogeneousIdeal.toIdeal y.1.asHomogeneousIdeal.toIdeal rfl
      let cmk : HomogeneousLocalization.AtPrime (coordGrading 3)
          (iotaEx.base y.1).asHomogeneousIdeal.toIdeal :=
        HomogeneousLocalization.mk ⟨ms, ⟨as, has⟩, ⟨bs, hbs⟩, hbs_mem⟩
      have h1 : ((iotaEx.app U.1).hom s).1 y = fhom cmk := by
        change fhom (s.1 ⟨iotaEx.base y.1, y.2⟩) = fhom cmk
        exact congrArg fhom hs_mk.symm
      have h2 : (fhom cmk).val = Localization.mk (piAlg as) ⟨piAlg bs, hbs_mem⟩ :=
        (HomogeneousLocalization.val_localRingHom
          (f := piGraded) (I := (iotaEx.base y.1).asHomogeneousIdeal.toIdeal)
          (J := y.1.asHomogeneousIdeal.toIdeal) (hIJ := rfl) cmk).trans
          (Localization.localRingHom_mk
            (iotaEx.base y.1).asHomogeneousIdeal.toIdeal
            y.1.asHomogeneousIdeal.toIdeal
            piGraded.toRingHom rfl as ⟨bs, hbs_mem⟩)
      exact (congrArg HomogeneousLocalization.val h1).trans h2
    have hz0 : (0 : Γ(projSpace 1, iotaEx ⁻¹ᵁ U.1)).1 y = 0 := rfl
    rw [hz0, HomogeneousLocalization.val_zero]
    have hmk0 : (Localization.mk (piAlg as) ⟨piAlg bs, hbs_mem⟩ : StalkLoc 1 y.1) = 0 :=
      (loc_mk_eq_zero_iff (piAlg as) (⟨piAlg bs, hbs_mem⟩ : primeComplOf 1 y.1)).mpr
        ⟨⟨piAlg c * piAlg b, (primeComplOf 1 y.1).mul_mem hc hby⟩, by
          dsimp; rw [mul_assoc]; exact hpi_eq⟩
    exact happ_val.trans hmk0

/-! ### 6. Pushforward sheaves `QSheaf e = ιEx_* 𝒪_{ℙ¹}(-e)` and `K2 e ≃ QSheaf e` -/

noncomputable def QSheaf (e : ℕ) : Sh (projSpace 3) where
  obj :=
    { obj := fun U => (oTwist 1 e).obj.obj (Opposite.op (iotaEx ⁻¹ᵁ U.unop))
      map := fun i => (oTwist 1 e).obj.map
        (homOfLE (fun _ hy => leOfHom i.unop hy : iotaEx ⁻¹ᵁ _ ≤ iotaEx ⁻¹ᵁ _)).op
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  property :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget ModC) _).mpr <|
      (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mpr fun ι U sf hsf => by
        have hug := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mp
          ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget ModC) (oTwist 1 e).obj).mp
            (oTwist 1 e).property)
        let V : ι → Opens (projSpace 1) := fun k => iotaEx ⁻¹ᵁ U k
        obtain ⟨g, hg, huniq⟩ := hug V sf hsf
        have hsup : (⨆ k, V k) = iotaEx ⁻¹ᵁ (⨆ k, U k) := by
          ext y; simp [V]
        let g' : twistSubmodule 1 e (iotaEx ⁻¹ᵁ (⨆ k, U k)) := twistRes 1 e hsup.ge g
        refine ⟨g', fun k => Subtype.ext (funext fun y =>
          congrFun (congrArg Subtype.val (hg k)) y), fun t ht => ?_⟩
        have heq : twistRes 1 e hsup.le t = g :=
          huniq (twistRes 1 e hsup.le t) fun k => Subtype.ext (funext fun y =>
            congrFun (congrArg Subtype.val (ht k)) y)
        exact Subtype.ext (funext fun y =>
          congrFun (congrArg Subtype.val heq) ⟨y.1, hsup.ge y.2⟩)

noncomputable def epsK2Lin (e : ℕ) (U : Opens (projSpace 3)) :
    twistSubmodule 3 e U →ₗ[ℂ] twistSubmodule 1 e (iotaEx ⁻¹ᵁ U) where
  toFun s :=
    ⟨fun y => piStalkMap y.1 (s.1 ⟨iotaEx.base y.1, y.2⟩), fun y => by
      obtain ⟨V, hxV, hVU, r, a, b, ha, hb, hV⟩ := s.2 ⟨iotaEx.base y.1, y.2⟩
      refine ⟨iotaEx ⁻¹ᵁ V, hxV, fun _ hz => hVU hz, r, piAlg a, piAlg b,
        piAlg_isHomogeneous ha, piAlg_isHomogeneous hb, fun z => ?_⟩
      obtain ⟨hz, eqz⟩ := hV ⟨iotaEx.base z.1, z.2⟩
      exact ⟨hz, (congrArg (piStalkMap z.1) eqz).trans (piStalkMap_mk z.1 a ⟨b, hz⟩)⟩⟩
  map_add' _ _ := Subtype.ext (funext fun y => map_add (piStalkMap y.1) _ _)
  map_smul' c s := Subtype.ext (funext fun y => by
    have hsm3 : (c • s).1 ⟨iotaEx.base y.1, y.2⟩ =
        algebraMap (CoordRing 3) (StalkLoc 3 (iotaEx.base y.1)) (MvPolynomial.C c) *
          s.1 ⟨iotaEx.base y.1, y.2⟩ := by
      change c • s.1 _ = _; rw [Algebra.smul_def]; rfl
    have hsm1 : ∀ v : StalkLoc 1 y.1,
        c • v = algebraMap (CoordRing 1) (StalkLoc 1 y.1) (MvPolynomial.C c) * v := fun v => by
      rw [Algebra.smul_def]; rfl
    change piStalkMap y.1 ((c • s).1 ⟨iotaEx.base y.1, y.2⟩) =
      c • piStalkMap y.1 (s.1 ⟨iotaEx.base y.1, y.2⟩)
    have hpc : piAlg (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.aeval_C _ _
    rw [hsm3, hsm1, map_mul, piStalkMap_algebraMap, hpc])

noncomputable def epsK2 (e : ℕ) : oTwist 3 e ⟶ QSheaf e where
  hom :=
    { app := fun U => ModuleCat.ofHom (epsK2Lin e U.unop)
      naturality := fun _ _ _ => rfl }

lemma K2d1_comp_epsK2 (e : ℕ) : K2d1 e ≫ epsK2 e = 0 := by
  apply biprod.hom_ext'
  · dsimp [K2d1]; rw [biprod.inl_desc_assoc]
    apply Sheaf.hom_ext; apply NatTrans.ext; funext ⟨U⟩
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; apply Subtype.ext; funext y
    change piStalkMap y.1 (algebraMap (CoordRing 3) _ (MvPolynomial.X 2) * s.1 _) = 0
    rw [map_mul, piStalkMap_algebraMap, piAlg_X2, map_zero, zero_mul]
  · dsimp [K2d1]; rw [biprod.inr_desc_assoc]
    apply Sheaf.hom_ext; apply NatTrans.ext; funext ⟨U⟩
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; apply Subtype.ext; funext y
    change piStalkMap y.1 (algebraMap (CoordRing 3) _ (MvPolynomial.X 3) * s.1 _) = 0
    rw [map_mul, piStalkMap_algebraMap, piAlg_X3, map_zero, zero_mul]

private lemma K2_X0 (e : ℕ) : (K2 e).obj.X 0 = oTwist 3 e := rfl
private lemma K2_X1 (e : ℕ) : (K2 e).obj.X (-1) = (oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1)) := rfl
private lemma K2_X2 (e : ℕ) : (K2 e).obj.X (-2) = oTwist 3 (e + 2) := rfl

private lemma K2_d2_eq (e : ℕ) :
    (K2 e).obj.d (-2) (-1) = eqToHom (K2_X2 e) ≫ K2d2 e ≫ eqToHom (K2_X1 e).symm := by
  dsimp only [K2]; rw [dif_pos ⟨rfl, rfl⟩]

private lemma K2_d1_eq (e : ℕ) :
    (K2 e).obj.d (-1) 0 = eqToHom (K2_X1 e) ≫ K2d1 e ≫ eqToHom (K2_X0 e).symm := by
  dsimp only [K2]; rw [dif_neg (by omega), dif_pos ⟨rfl, rfl⟩]

private lemma K2_d1_eps (e : ℕ) :
    (K2 e).obj.d (-1) 0 ≫ (eqToHom (K2_X0 e) ≫ epsK2 e) = 0 := by
  rw [K2_d1_eq]; simp [Category.assoc, K2d1_comp_epsK2]

noncomputable def augK2 (e : ℕ) :
    (K2 e).obj ⟶ (plusSingle (projSpace 3) (QSheaf e) 0).obj :=
  HomologicalComplex.mkHomToSingle (eqToHom (K2_X0 e) ≫ epsK2 e) (by
    intro p _
    by_cases h1 : p = -1
    · subst h1; exact K2_d1_eps e
    · have hsh : (K2 e).obj.d p 0 = 0 :=
        (K2 e).obj.shape p 0 (by change ¬ p + 1 = 0; omega)
      rw [hsh, Limits.zero_comp])

lemma twist_div_X_on_pbo (n e : ℕ) (i : Fin (n + 1)) (U : Opens (projSpace n))
    (hU : U ≤ pbo n (MvPolynomial.X i)) (s : twistSubmodule n e U) :
    ∃ t : twistSubmodule n (e + 1) U,
      ∀ x : U, algebraMap (CoordRing n) (StalkLoc n x.1) (MvPolynomial.X i) * t.1 x = s.1 x := by
  have hmem : ∀ x : U, MvPolynomial.X i ∈ primeComplOf n x.1 := fun x => hU x.2
  refine ⟨⟨fun x => Localization.mk 1 ⟨MvPolynomial.X i, hmem x⟩ * s.1 x, fun x => ?_⟩,
    fun x => ?_⟩
  · obtain ⟨V, hxV, hVU, r, a, b, ha, hb, hV⟩ := s.2 x
    refine ⟨V, hxV, hVU, r, a, MvPolynomial.X i * b, ha,
      by convert (MvPolynomial.isHomogeneous_X ℂ i).mul hb using 1; omega, fun y => ?_⟩
    obtain ⟨hy, eqy⟩ := hV y
    refine ⟨(primeComplOf n y.1).mul_mem (hmem ⟨y.1, hVU y.2⟩) hy, ?_⟩
    change Localization.mk 1 ⟨MvPolynomial.X i, hmem ⟨y.1, hVU y.2⟩⟩ * s.1 ⟨y.1, hVU y.2⟩ = _
    rw [eqy, Localization.mk_mul, one_mul]; rfl
  · rw [← mul_assoc, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      show (Localization.mk (MvPolynomial.X i * 1)
        (1 * ⟨MvPolynomial.X i, hmem x⟩ : primeComplOf n x.1) : StalkLoc n x.1) = 1 by
        rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩,
      one_mul]

private lemma mono_K2d2 (e : ℕ) : Mono (K2d2 e) := by
  refine sheaf_mono_of_injective (K2d2 e) fun U s₁ s₂ hs => Subtype.ext (funext fun x => ?_)
  have hcomp : K2d2 e ≫ biprod.fst =
      -oMul 3 (show e + 2 = (e + 1) + 1 by omega) (MvPolynomial.X 3)
        (MvPolynomial.isHomogeneous_X ℂ 3) :=
    biprod.lift_fst _ _
  have h1 := congrArg (fun φ : oTwist 3 (e + 2) ⟶ oTwist 3 (e + 1) =>
    ((φ.hom.app (Opposite.op U)).hom s₁).1 x) hcomp
  have h2 := congrArg (fun φ : oTwist 3 (e + 2) ⟶ oTwist 3 (e + 1) =>
    ((φ.hom.app (Opposite.op U)).hom s₂).1 x) hcomp
  have hfst : (((K2d2 e ≫ biprod.fst).hom.app (Opposite.op U)).hom s₁).1 x =
      (((K2d2 e ≫ biprod.fst).hom.app (Opposite.op U)).hom s₂).1 x :=
    congrArg (fun z => (((biprod.fst : oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1) ⟶ _).hom.app
      (Opposite.op U)).hom z).1 x) hs
  rw [h1, h2] at hfst
  change -(algebraMap (CoordRing 3) (StalkLoc 3 x.1) (MvPolynomial.X 3) * s₁.1 x) =
    -(algebraMap (CoordRing 3) (StalkLoc 3 x.1) (MvPolynomial.X 3) * s₂.1 x) at hfst
  have : IsDomain (StalkLoc 3 x.1) := stalk_isDomain 3 x.1
  exact mul_left_cancel₀ (algebraMap_stalk_ne_zero 3 x.1 (MvPolynomial.X_ne_zero 3))
    (neg_inj.mp hfst)

private lemma exact_K2_neg1 (e : ℕ) :
    (ShortComplex.mk (K2d2 e) (K2d1 e) (K2d2_comp_K2d1 e)).Exact := by
  refine sheaf_exact_of_locally_exact (K2d2 e) (K2d1 e) (K2d2_comp_K2d1 e) fun U b hb x => ?_
  let b₁ : twistSubmodule 3 (e + 1) U :=
    ((biprod.fst : oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1) ⟶ _).hom.app (Opposite.op U)).hom b
  let b₂ : twistSubmodule 3 (e + 1) U :=
    ((biprod.snd : oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1) ⟶ _).hom.app (Opposite.op U)).hom b
  have hrel : ∀ y : U,
      algebraMap (CoordRing 3) (StalkLoc 3 y.1) (MvPolynomial.X 2) * b₁.1 y +
      algebraMap (CoordRing 3) (StalkLoc 3 y.1) (MvPolynomial.X 3) * b₂.1 y = 0 := fun y => by
    have hb_eq : b = ((biprod.inl : _ ⟶ oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1)).hom.app
        (Opposite.op U)).hom b₁ +
        ((biprod.inr : _ ⟶ oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1)).hom.app
          (Opposite.op U)).hom b₂ :=
      (congrArg (fun φ : oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1) ⟶ _ =>
        (φ.hom.app (Opposite.op U)).hom b) biprod.total).symm
    have h0 := congrFun (congrArg Subtype.val hb) y
    rw [hb_eq, map_add] at h0
    have h1 : (((biprod.inl ≫ K2d1 e).hom.app (Opposite.op U)).hom b₁).1 y =
        algebraMap (CoordRing 3) (StalkLoc 3 y.1) (MvPolynomial.X 2) * b₁.1 y :=
      congrArg (fun φ : oTwist 3 (e + 1) ⟶ oTwist 3 e =>
        ((φ.hom.app (Opposite.op U)).hom b₁).1 y) (biprod.inl_desc _ _)
    have h2 : (((biprod.inr ≫ K2d1 e).hom.app (Opposite.op U)).hom b₂).1 y =
        algebraMap (CoordRing 3) (StalkLoc 3 y.1) (MvPolynomial.X 3) * b₂.1 y :=
      congrArg (fun φ : oTwist 3 (e + 1) ⟶ oTwist 3 e =>
        ((φ.hom.app (Opposite.op U)).hom b₂).1 y) (biprod.inr_desc _ _)
    rw [← h1, ← h2]; exact h0
  obtain ⟨V₁, hx1, hV1, r₁, a₁, d₁, ha₁, hd₁, h1⟩ := b₁.2 x
  obtain ⟨V₂, hx2, hV2, r₂, a₂, d₂, ha₂, hd₂, h2⟩ := b₂.2 x
  let V : Opens (projSpace 3) := V₁ ⊓ V₂
  have hVU : V ≤ U := inf_le_left.trans hV1
  have hsum0 : MvPolynomial.X 2 * (a₁ * d₂) + MvPolynomial.X 3 * (a₂ * d₁) = 0 := by
    obtain ⟨hd1x, eq1x⟩ := h1 ⟨x.1, hx1⟩
    obtain ⟨hd2x, eq2x⟩ := h2 ⟨x.1, hx2⟩
    have hr := hrel x
    rw [eq1x, eq2x, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_mul, one_mul, one_mul, Localization.add_mk,
      loc_mk_eq_zero_iff] at hr
    obtain ⟨⟨s, hs⟩, hseq⟩ := hr
    dsimp at hseq
    have hs0 : s ≠ 0 := fun h => hs (h ▸ x.1.asHomogeneousIdeal.toIdeal.zero_mem)
    have := (mul_eq_zero.mp hseq).resolve_left hs0
    rw [← this]; ring
  have hdvd3 : (MvPolynomial.X 3 : CoordRing 3) ∣ a₁ * d₂ := by
    have hd3 : (MvPolynomial.X 3 : CoordRing 3) ∣ MvPolynomial.X 2 * (a₁ * d₂) :=
      ⟨-(a₂ * d₁), by rw [mul_neg, eq_neg_iff_add_eq_zero]; exact hsum0⟩
    rcases (prime_X_coord 3).dvd_or_dvd hd3 with h23 | h
    · exfalso; obtain ⟨u, hu⟩ := h23
      have := congrArg (MvPolynomial.eval (![0, 0, 1, 0] : Fin 4 → ℂ)) hu; simp at this
    · exact h
  obtain ⟨c₀, hc₀⟩ := hdvd3
  let c : CoordRing 3 := -c₀
  have hc1 : a₁ * d₂ = -(MvPolynomial.X 3 * c) := by simp [c, hc₀]
  have hc2 : a₂ * d₁ = MvPolynomial.X 2 * c := by
    have h3z : MvPolynomial.X 3 * (a₂ * d₁ - MvPolynomial.X 2 * c) = 0 := by
      calc MvPolynomial.X 3 * (a₂ * d₁ - MvPolynomial.X 2 * c)
          = MvPolynomial.X 2 * -(MvPolynomial.X 3 * c) + MvPolynomial.X 3 * (a₂ * d₁) := by
            ring
        _ = MvPolynomial.X 2 * (a₁ * d₂) + MvPolynomial.X 3 * (a₂ * d₁) := by rw [hc1]
        _ = 0 := hsum0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3z).resolve_left (MvPolynomial.X_ne_zero 3))
  have ha1d2 : (a₁ * d₂).IsHomogeneous (r₁ + r₂ + e + 1) := by
    convert ha₁.mul hd₂ using 1; omega
  have hmc : (MvPolynomial.X 3 * c).IsHomogeneous ((r₁ + r₂ + e) + 1) := by
    have := ha1d2.neg; rwa [hc1, neg_neg] at this
  have hc_hom : c.IsHomogeneous (r₁ + r₂ + e) := isHomogeneous_of_X_mul 3 hmc
  have hd_hom : (d₁ * d₂).IsHomogeneous ((r₁ + r₂ + e) + (e + 2)) := by
    convert hd₁.mul hd₂ using 1; omega
  let a : twistSubmodule 3 (e + 2) V :=
    ⟨fun y => Localization.mk c ⟨d₁ * d₂,
        (primeComplOf 3 y.1).mul_mem (h1 ⟨y.1, y.2.1⟩).choose (h2 ⟨y.1, y.2.2⟩).choose⟩,
     fun y => ⟨V, y.2, le_rfl, r₁ + r₂ + e, c, d₁ * d₂, hc_hom, hd_hom,
       fun z => ⟨(primeComplOf 3 z.1).mul_mem (h1 ⟨z.1, z.2.1⟩).choose
         (h2 ⟨z.1, z.2.2⟩).choose, rfl⟩⟩⟩
  refine ⟨V, ⟨hx1, hx2⟩, hVU, a, ?_⟩
  let P : Sh (projSpace 3) := oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1)
  let inlV := ((biprod.inl : oTwist 3 (e + 1) ⟶ P).hom.app (Opposite.op V)).hom
  let inrV := ((biprod.inr : oTwist 3 (e + 1) ⟶ P).hom.app (Opposite.op V)).hom
  let fstV := ((biprod.fst : P ⟶ oTwist 3 (e + 1)).hom.app (Opposite.op V)).hom
  let sndV := ((biprod.snd : P ⟶ oTwist 3 (e + 1)).hom.app (Opposite.op V)).hom
  have hfst_eq : fstV (((K2d2 e).hom.app (Opposite.op V)).hom a) =
      fstV ((P.obj.map (homOfLE hVU).op).hom b) := by
    have hnat : fstV ((P.obj.map (homOfLE hVU).op).hom b) =
        ((oTwist 3 (e + 1)).obj.map (homOfLE hVU).op).hom b₁ :=
      congrArg (fun φ => φ.hom b)
        ((biprod.fst : P ⟶ oTwist 3 (e + 1)).hom.naturality (homOfLE hVU).op)
    rw [hnat]
    have hkl : fstV (((K2d2 e).hom.app (Opposite.op V)).hom a) =
        (((-oMul 3 (show e + 2 = (e + 1) + 1 by omega) (MvPolynomial.X 3)
          (MvPolynomial.isHomogeneous_X ℂ 3)).hom.app (Opposite.op V)).hom a) :=
      congrArg (fun φ : oTwist 3 (e + 2) ⟶ oTwist 3 (e + 1) =>
        (φ.hom.app (Opposite.op V)).hom a) (biprod.lift_fst _ _)
    rw [hkl]; apply Subtype.ext; funext y
    obtain ⟨_, eq1y⟩ := h1 ⟨y.1, y.2.1⟩
    change -(algebraMap (CoordRing 3) (StalkLoc 3 y.1) (MvPolynomial.X 3) * a.1 y) =
      b₁.1 ⟨y.1, hVU y.2⟩
    rw [eq1y]; dsimp only [a]
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul,
      Localization.neg_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, ← hc1]; ring⟩
  have hsnd_eq : sndV (((K2d2 e).hom.app (Opposite.op V)).hom a) =
      sndV ((P.obj.map (homOfLE hVU).op).hom b) := by
    have hnat : sndV ((P.obj.map (homOfLE hVU).op).hom b) =
        ((oTwist 3 (e + 1)).obj.map (homOfLE hVU).op).hom b₂ :=
      congrArg (fun φ => φ.hom b)
        ((biprod.snd : P ⟶ oTwist 3 (e + 1)).hom.naturality (homOfLE hVU).op)
    rw [hnat]
    have hkl : sndV (((K2d2 e).hom.app (Opposite.op V)).hom a) =
        (((oMul 3 (show e + 2 = (e + 1) + 1 by omega) (MvPolynomial.X 2)
          (MvPolynomial.isHomogeneous_X ℂ 2)).hom.app (Opposite.op V)).hom a) :=
      congrArg (fun φ : oTwist 3 (e + 2) ⟶ oTwist 3 (e + 1) =>
        (φ.hom.app (Opposite.op V)).hom a) (biprod.lift_snd _ _)
    rw [hkl]; apply Subtype.ext; funext y
    obtain ⟨_, eq2y⟩ := h2 ⟨y.1, y.2.2⟩
    change algebraMap (CoordRing 3) (StalkLoc 3 y.1) (MvPolynomial.X 2) * a.1 y =
      b₂.1 ⟨y.1, hVU y.2⟩
    rw [eq2y]; dsimp only [a]
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, ← hc2]; ring⟩
  have htot : ∀ z : P.obj.obj (Opposite.op V), z = inlV (fstV z) + inrV (sndV z) := fun z =>
    (congrArg (fun φ : P ⟶ P => (φ.hom.app (Opposite.op V)).hom z) biprod.total).symm
  rw [htot (((K2d2 e).hom.app (Opposite.op V)).hom a),
    htot ((P.obj.map (homOfLE hVU).op).hom b), hfst_eq, hsnd_eq]

private lemma exact_K2_0 (e : ℕ) :
    (ShortComplex.mk (K2d1 e) (epsK2 e) (K2d1_comp_epsK2 e)).Exact := by
  refine sheaf_exact_of_locally_exact (K2d1 e) (epsK2 e) (K2d1_comp_epsK2 e) fun U s hs x => ?_
  by_cases hx2 : MvPolynomial.X 2 ∈ primeComplOf 3 x.1
  · let V : Opens (projSpace 3) := U ⊓ pbo 3 (MvPolynomial.X 2)
    obtain ⟨t, ht⟩ := twist_div_X_on_pbo 3 e 2 V inf_le_right (twistRes 3 e inf_le_left s)
    refine ⟨V, ⟨x.2, hx2⟩, inf_le_left,
      ((biprod.inl : _ ⟶ oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1)).hom.app (Opposite.op V)).hom t, ?_⟩
    have hcomp : (((biprod.inl ≫ K2d1 e).hom.app (Opposite.op V)).hom t) =
        ((oMul 3 rfl (MvPolynomial.X 2) (MvPolynomial.isHomogeneous_X ℂ 2)).hom.app
          (Opposite.op V)).hom t :=
      congrArg (fun φ : oTwist 3 (e + 1) ⟶ oTwist 3 e => (φ.hom.app (Opposite.op V)).hom t)
        (biprod.inl_desc _ _)
    exact hcomp.trans (Subtype.ext (funext ht))
  · by_cases hx3 : MvPolynomial.X 3 ∈ primeComplOf 3 x.1
    · let V : Opens (projSpace 3) := U ⊓ pbo 3 (MvPolynomial.X 3)
      obtain ⟨t, ht⟩ := twist_div_X_on_pbo 3 e 3 V inf_le_right (twistRes 3 e inf_le_left s)
      refine ⟨V, ⟨x.2, hx3⟩, inf_le_left,
        ((biprod.inr : _ ⟶ oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1)).hom.app (Opposite.op V)).hom t, ?_⟩
      have hcomp : (((biprod.inr ≫ K2d1 e).hom.app (Opposite.op V)).hom t) =
          ((oMul 3 rfl (MvPolynomial.X 3) (MvPolynomial.isHomogeneous_X ℂ 3)).hom.app
            (Opposite.op V)).hom t :=
        congrArg (fun φ : oTwist 3 (e + 1) ⟶ oTwist 3 e => (φ.hom.app (Opposite.op V)).hom t)
          (biprod.inr_desc _ _)
      exact hcomp.trans (Subtype.ext (funext ht))
    · obtain ⟨y, hy⟩ := range_iotaEx x.1 hx2 hx3
      obtain ⟨V, hxV, hVU, r, a, b, ha, hb, hV⟩ := s.2 x
      have hyU : y ∈ iotaEx ⁻¹ᵁ U := by change iotaEx.base y ∈ U; rw [hy]; exact x.2
      have hyV : y ∈ iotaEx ⁻¹ᵁ V := by change iotaEx.base y ∈ V; rw [hy]; exact hxV
      obtain ⟨_, eqx⟩ := hV ⟨iotaEx.base y, hyV⟩
      have hsy : piStalkMap y (s.1 ⟨iotaEx.base y, hyU⟩) = 0 :=
        congrFun (congrArg Subtype.val hs) ⟨y, hyU⟩
      rw [eqx, piStalkMap_mk, loc_mk_eq_zero_iff] at hsy
      obtain ⟨⟨c, hc⟩, hca⟩ := hsy
      have hc0 : c ≠ 0 := fun h => hc (h ▸ y.asHomogeneousIdeal.toIdeal.zero_mem)
      have hpa : piAlg a = 0 := (mul_eq_zero.mp hca).resolve_left hc0
      cases r with
      | zero =>
        have hac := homog_zero_eq_C ha
        have hpc : piAlg (MvPolynomial.C (a.coeff 0)) = MvPolynomial.C (a.coeff 0) :=
          MvPolynomial.aeval_C _ _
        rw [hac, hpc] at hpa
        have hc0' : a.coeff 0 = 0 := by simpa using congrArg (MvPolynomial.coeff 0) hpa
        have ha0 : a = 0 := by rw [hac, hc0', map_zero]
        refine ⟨V, hxV, hVU, 0, ?_⟩
        rw [map_zero]; apply Subtype.ext; funext z
        obtain ⟨_, eqz⟩ := hV z
        change (0 : StalkLoc 3 z.1) = s.1 ⟨z.1, hVU z.2⟩
        rw [eqz, ha0, Localization.mk_zero]
      | succ r' =>
        obtain ⟨q₂, q₃, hq₂, hq₃, haq⟩ := ker_piAlg_homog ha hpa
        have hb' : b.IsHomogeneous (r' + (e + 1)) := by convert hb using 1; omega
        let t₂ : twistSubmodule 3 (e + 1) V :=
          ⟨fun z => Localization.mk q₂ ⟨b, (hV z).choose⟩,
           fun z => ⟨V, z.2, le_rfl, r', q₂, b, hq₂, hb', fun w => ⟨(hV w).choose, rfl⟩⟩⟩
        let t₃ : twistSubmodule 3 (e + 1) V :=
          ⟨fun z => Localization.mk q₃ ⟨b, (hV z).choose⟩,
           fun z => ⟨V, z.2, le_rfl, r', q₃, b, hq₃, hb', fun w => ⟨(hV w).choose, rfl⟩⟩⟩
        let pair :=
          ((biprod.inl : _ ⟶ oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1)).hom.app (Opposite.op V)).hom t₂ +
          ((biprod.inr : _ ⟶ oTwist 3 (e + 1) ⊞ oTwist 3 (e + 1)).hom.app (Opposite.op V)).hom t₃
        refine ⟨V, hxV, hVU, pair, ?_⟩
        have h1 : (((biprod.inl ≫ K2d1 e).hom.app (Opposite.op V)).hom t₂) =
            ((oMul 3 rfl (MvPolynomial.X 2) (MvPolynomial.isHomogeneous_X ℂ 2)).hom.app
              (Opposite.op V)).hom t₂ :=
          congrArg (fun φ : oTwist 3 (e + 1) ⟶ oTwist 3 e => (φ.hom.app (Opposite.op V)).hom t₂)
            (biprod.inl_desc _ _)
        have h2 : (((biprod.inr ≫ K2d1 e).hom.app (Opposite.op V)).hom t₃) =
            ((oMul 3 rfl (MvPolynomial.X 3) (MvPolynomial.isHomogeneous_X ℂ 3)).hom.app
              (Opposite.op V)).hom t₃ :=
          congrArg (fun φ : oTwist 3 (e + 1) ⟶ oTwist 3 e => (φ.hom.app (Opposite.op V)).hom t₃)
            (biprod.inr_desc _ _)
        dsimp only [pair]; rw [map_add]
        change (((biprod.inl ≫ K2d1 e).hom.app _).hom t₂) +
          (((biprod.inr ≫ K2d1 e).hom.app _).hom t₃) = _
        rw [h1, h2]; apply Subtype.ext; funext z
        obtain ⟨hbz, eqz⟩ := hV z
        change algebraMap _ _ (MvPolynomial.X 2) * Localization.mk q₂ ⟨b, hbz⟩ +
          algebraMap _ _ (MvPolynomial.X 3) * Localization.mk q₃ ⟨b, hbz⟩ =
          s.1 ⟨z.1, hVU z.2⟩
        rw [eqz, haq, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, Localization.mk_mul, one_mul]
        exact Localization.add_mk_self (MvPolynomial.X 2 * q₂) ⟨b, hbz⟩ (MvPolynomial.X 3 * q₃)

private lemma epi_epsK2 (e : ℕ) : Epi (epsK2 e) := by
  refine sheaf_epi_of_locally_surjective (epsK2 e) fun U σ x => ?_
  by_cases hxr : x.1 ∈ Set.range iotaEx.base
  · obtain ⟨y, hy⟩ := hxr
    have hyU : y ∈ iotaEx ⁻¹ᵁ U := by change iotaEx.base y ∈ U; rw [hy]; exact x.2
    obtain ⟨W, hyW, hWU, r, a, b, ha, hb, hW⟩ := σ.2 ⟨y, hyU⟩
    obtain ⟨W₀, hW₀_open, hW₀_pre⟩ :=
      iotaEx.isClosedEmbedding.isInducing.isOpen_iff.mp W.2
    have hmemW : ∀ z : projSpace 1, iotaEx.base z ∈ W₀ ↔ z ∈ W := fun z =>
      Set.ext_iff.mp hW₀_pre z
    let V : Opens (projSpace 3) := U ⊓ ⟨W₀, hW₀_open⟩ ⊓ pbo 3 (incAlg b)
    have hxV : x.1 ∈ V := by
      refine ⟨⟨x.2, ?_⟩, ?_⟩
      · rw [← hy]; exact (hmemW y).mpr hyW
      · rw [← hy]; change piAlg (incAlg b) ∈ primeComplOf 1 y
        rw [piAlg_incAlg]; exact (hW ⟨y, hyW⟩).choose
    let t : twistSubmodule 3 e V :=
      ⟨fun z => Localization.mk (incAlg a) ⟨incAlg b, z.2.2⟩,
       fun z => ⟨V, z.2, le_rfl, r, incAlg a, incAlg b, incAlg_isHomogeneous ha,
         incAlg_isHomogeneous hb, fun w => ⟨w.2.2, rfl⟩⟩⟩
    refine ⟨V, hxV, inf_le_left.trans inf_le_left, t, Subtype.ext (funext fun z => ?_)⟩
    have hzW : z.1 ∈ W := (hmemW z.1).mp z.2.1.2
    obtain ⟨_, eqz⟩ := hW ⟨z.1, hzW⟩
    change piStalkMap z.1 (Localization.mk (incAlg a) ⟨incAlg b, z.2.2⟩) = σ.1 ⟨z.1, hWU hzW⟩
    rw [piStalkMap_mk, eqz]; simp only [piAlg_incAlg]
  · let V : Opens (projSpace 3) :=
      U ⊓ ⟨(Set.range iotaEx.base)ᶜ, iotaEx.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    refine ⟨V, ⟨x.2, hxr⟩, inf_le_left, 0, Subtype.ext (funext fun z => ?_)⟩
    exact (z.2.2 (Set.mem_range_self z.1)).elim

instance quasiIso_augK2 (e : ℕ) : QuasiIso (augK2 e) := by
  have hm : Mono ((K2 e).obj.d (-2) (-1)) := by
    rw [K2_d2_eq]; have := mono_K2d2 e
    have : Mono (K2d2 e ≫ eqToHom (K2_X1 e).symm) := mono_comp _ _
    exact mono_comp _ _
  have he1 : (ShortComplex.mk ((K2 e).obj.d (-2) (-1)) ((K2 e).obj.d (-1) 0)
      ((K2 e).obj.d_comp_d (-2) (-1) 0)).Exact :=
    (ShortComplex.exact_iff_of_iso
      (ShortComplex.isoMk (eqToIso (K2_X2 e)) (eqToIso (K2_X1 e)) (eqToIso (K2_X0 e))
        (by
          change (K2 e).obj.d (-2) (-1) ≫ eqToHom (K2_X1 e) = eqToHom (K2_X2 e) ≫ K2d2 e
          rw [K2_d2_eq]; simp)
        (by
          change (K2 e).obj.d (-1) 0 ≫ eqToHom (K2_X0 e) = eqToHom (K2_X1 e) ≫ K2d1 e
          rw [K2_d1_eq]; simp))).mpr
      (exact_K2_neg1 e)
  have he0 : (ShortComplex.mk ((K2 e).obj.d (-1) 0) (eqToHom (K2_X0 e) ≫ epsK2 e)
      (K2_d1_eps e)).Exact :=
    (ShortComplex.exact_iff_of_iso
      (ShortComplex.isoMk (eqToIso (K2_X1 e)) (eqToIso (K2_X0 e)) (Iso.refl (QSheaf e))
        (by
          change (K2 e).obj.d (-1) 0 ≫ eqToHom (K2_X0 e) = eqToHom (K2_X1 e) ≫ K2d1 e
          rw [K2_d1_eq]; simp)
        (by
          change (eqToHom (K2_X0 e) ≫ epsK2 e) ≫ 𝟙 (QSheaf e) = eqToHom (K2_X0 e) ≫ epsK2 e
          simp))).mpr
      (exact_K2_0 e)
  have hep : Epi (eqToHom (K2_X0 e) ≫ epsK2 e) := by
    have h1 : Epi (eqToHom (K2_X0 e)) := inferInstance
    have h2 : Epi (epsK2 e) := epi_epsK2 e
    exact @epi_comp _ _ _ _ _ (eqToHom (K2_X0 e)) h1 (epsK2 e) h2
  exact quasiIso_three_term_resolution (K2 e).obj (QSheaf e)
    (eqToHom (K2_X0 e) ≫ epsK2 e) (K2_d1_eps e)
    (fun p h2 h1 h0 => by
      change IsZero (K2Obj e p); dsimp only [K2Obj]
      rw [if_neg h0, if_neg h1, if_neg h2]; exact initialIsInitial.isZero)
    hm he1 he0 hep

/-! ### 7. Global sections `H⁰(ℙ¹, 𝒪) ≅ ℂ`, `H⁰(ℙ¹, 𝒪(-1)) = 0`, and SES for `𝒪(-2)` -/

lemma eval_ne_zero_of_primeCompl {c₀ c₁ : ℂ} (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) {b : CoordRing 1} {m : ℕ}
    (hb : b.IsHomogeneous m) (hmem : b ∈ primeComplOf 1 (ptP1 c₀ c₁ hc)) :
    MvPolynomial.eval ![c₀, c₁] b ≠ 0 :=
  fun h0 => mem_ptP1_of_eval_zero hc hb h0 hmem

private lemma mk_eq_imp_eval_div {c₀ c₁ : ℂ} (hc : c₀ ≠ 0 ∨ c₁ ≠ 0)
    {r₀ r₁ : ℕ} {a₀ b₀ a₁ b₁ : CoordRing 1}
    (hb₀ : b₀.IsHomogeneous r₀) (hb₁ : b₁.IsHomogeneous r₁)
    (h0 : b₀ ∈ primeComplOf 1 (ptP1 c₀ c₁ hc))
    (h1 : b₁ ∈ primeComplOf 1 (ptP1 c₀ c₁ hc))
    (heq : (Localization.mk a₀ ⟨b₀, h0⟩ : StalkLoc 1 (ptP1 c₀ c₁ hc)) =
      Localization.mk a₁ ⟨b₁, h1⟩) :
    MvPolynomial.eval ![c₀, c₁] a₀ / MvPolynomial.eval ![c₀, c₁] b₀ =
      MvPolynomial.eval ![c₀, c₁] a₁ / MvPolynomial.eval ![c₀, c₁] b₁ := by
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at heq
  obtain ⟨⟨u, hu⟩, hueq⟩ := heq
  have hu0 : u ≠ 0 := fun h => hu (h ▸ (ptP1 c₀ c₁ hc).asHomogeneousIdeal.toIdeal.zero_mem)
  have hab : a₀ * b₁ = a₁ * b₀ := mul_left_cancel₀ hu0 (by
    dsimp at hueq
    calc u * (a₀ * b₁) = u * (b₁ * a₀) := by ring
      _ = u * (b₀ * a₁) := hueq
      _ = u * (a₁ * b₀) := by ring)
  rw [div_eq_div_iff (eval_ne_zero_of_primeCompl hc hb₀ h0)
    (eval_ne_zero_of_primeCompl hc hb₁ h1)]
  simpa [map_mul] using congrArg (MvPolynomial.eval ![c₀, c₁]) hab

noncomputable def evAtPt {c₀ c₁ : ℂ} (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) {U : Opens (projSpace 1)}
    (hp : ptP1 c₀ c₁ hc ∈ U) (s : twistSubmodule 1 0 U) : ℂ :=
  let sp := s.2 ⟨ptP1 c₀ c₁ hc, hp⟩
  let a := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let b := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  MvPolynomial.eval ![c₀, c₁] a / MvPolynomial.eval ![c₀, c₁] b

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := fun h => by
  have := congrArg Fin.val h; norm_num at this

lemma evAtPt_eq {c₀ c₁ : ℂ} (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) {U : Opens (projSpace 1)}
    (hp : ptP1 c₀ c₁ hc ∈ U) (s : twistSubmodule 1 0 U)
    {r : ℕ} {a b : CoordRing 1} (hb : b.IsHomogeneous r)
    (hbp : b ∈ primeComplOf 1 (ptP1 c₀ c₁ hc))
    (heq : s.1 ⟨ptP1 c₀ c₁ hc, hp⟩ = Localization.mk a ⟨b, hbp⟩) :
    evAtPt hc hp s = MvPolynomial.eval ![c₀, c₁] a / MvPolynomial.eval ![c₀, c₁] b := by
  let sp := s.2 ⟨ptP1 c₀ c₁ hc, hp⟩
  let hpV := sp.choose_spec.choose
  let h1 := sp.choose_spec.choose_spec.choose_spec
  let h2 := h1.choose_spec.choose_spec
  have hb₀ : h2.choose.IsHomogeneous h1.choose := by simpa using h2.choose_spec.2.1
  obtain ⟨hb₀p, eq₀⟩ := h2.choose_spec.2.2 ⟨ptP1 c₀ c₁ hc, hpV⟩
  exact mk_eq_imp_eval_div hc hb₀ hb hb₀p hbp (eq₀.symm.trans heq)

private lemma ptP1_mem_pbo0 {z : ℂ} :
    ptP1 1 z (Or.inl one_ne_zero) ∈ pbo 1 (MvPolynomial.X 0) := by
  intro h
  change MvPolynomial.X 0 ∈ Ideal.span {ptP1Lin 1 z} at h
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  have := congrArg (MvPolynomial.eval ![1, z]) hr
  simp [ptP1Lin] at this

private lemma ptP1_mem_pbo1 {z : ℂ} (hz : z ≠ 0) :
    ptP1 1 z (Or.inl one_ne_zero) ∈ pbo 1 (MvPolynomial.X 1) := by
  intro h
  change MvPolynomial.X 1 ∈ Ideal.span {ptP1Lin 1 z} at h
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  have := congrArg (MvPolynomial.eval ![1, z]) hr
  simp [ptP1Lin, hz] at this

private lemma ptP1_mem_pbo_i (i : Fin 2) {z : ℂ} (hz : z ≠ 0) :
    ptP1 1 z (Or.inl one_ne_zero) ∈ pbo 1 (MvPolynomial.X i) := by
  fin_cases i
  · exact ptP1_mem_pbo0
  · exact ptP1_mem_pbo1 hz

private lemma twist0_chart_poly (i : Fin 2) (s : twistSubmodule 1 0 (pbo 1 (MvPolynomial.X i))) :
    ∃ P : Polynomial ℂ,
      (∀ z : ℂ, (hz : z ≠ 0) →
        evAtPt (Or.inl one_ne_zero) (ptP1_mem_pbo_i i hz) s =
          P.eval (if i = 0 then z else z⁻¹)) ∧
      (∀ c : ℂ, P = Polynomial.C c →
        ∀ y : pbo 1 (MvPolynomial.X i),
          s.1 y = algebraMap (CoordRing 1) (StalkLoc 1 y.1) (MvPolynomial.C c)) := by
  obtain ⟨sec, hsec⟩ := section_of_twist0 (pbo 1 (MvPolynomial.X i)) s
  let iso := Proj.basicOpenIsoAway (coordGrading 1) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X ℂ i) one_pos
  let w := iso.inv.hom sec
  let P : Polynomial ℂ := awayP1AlgEquiv i w
  have hwP : (awayP1AlgEquiv i).symm P = w := (awayP1AlgEquiv i).symm_apply_apply w
  have hsymm_val : ∀ (Q : Polynomial ℂ) (y : pbo 1 (MvPolynomial.X i)),
      secVal ((Proj.awayToSection (coordGrading 1) (MvPolynomial.X i)).hom
        ((awayP1AlgEquiv i).symm Q)) y =
        Q.eval₂ (algebraMap ℂ (StalkLoc 1 y.1))
          (Localization.mk (MvPolynomial.X (1 - i)) ⟨MvPolynomial.X i, y.2⟩) := fun Q y => by
    let evY : HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i) →+*
        StalkLoc 1 y.1 :=
      { toFun := fun u =>
          secVal ((Proj.awayToSection (coordGrading 1) (MvPolynomial.X i)).hom u) y
        map_one' := by rw [map_one]; exact secVal_one y
        map_mul' := fun a b => by rw [map_mul]; exact secVal_mul _ _ y
        map_zero' := by rw [map_zero]; exact secVal_zero y
        map_add' := fun a b => by rw [map_add]; exact secVal_add _ _ y }
    change evY ((awayP1AlgEquiv i).symm Q) = _
    refine Polynomial.induction_on' Q
      (fun p q hp hq => by simp [map_add, Polynomial.eval₂_add, hp, hq]) fun k c => ?_
    have hX : (awayP1AlgEquiv i).symm Polynomial.X = awayRatio 1 i (1 - i) := by
      rw [awayP1AlgEquiv_symm]; exact Polynomial.aeval_X _
    have hmon : (awayP1AlgEquiv i).symm (Polynomial.monomial k c) =
        algebraMap ℂ _ c * (awayRatio 1 i (1 - i)) ^ k := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ← Polynomial.algebraMap_eq,
        AlgEquiv.commutes, hX]
    rw [hmon, map_mul, map_pow, Polynomial.eval₂_monomial]
    refine congrArg₂ (· * ·) ?_ (congrArg (· ^ k) ?_)
    · have hcv := awayToSection_val 1 i (MvPolynomial.C c)
        (MvPolynomial.isHomogeneous_C _ c) y
      exact hcv.trans (by simp; rfl)
    · have hxv := awayToSection_val 1 i (MvPolynomial.X (1 - i))
        (MvPolynomial.isHomogeneous_X ℂ (1 - i)) y
      simpa [evY, awayRatio, pow_one] using hxv
  have hs_val : ∀ y : pbo 1 (MvPolynomial.X i),
      s.1 y = P.eval₂ (algebraMap ℂ (StalkLoc 1 y.1))
        (Localization.mk (MvPolynomial.X (1 - i)) ⟨MvPolynomial.X i, y.2⟩) := fun y => by
    rw [← hsec y]
    have hiso : (Proj.awayToSection (coordGrading 1) (MvPolynomial.X i)).hom w = sec :=
      ConcreteCategory.congr_hom iso.inv_hom_id sec
    rw [← hiso, ← hwP]; exact hsymm_val P y
  refine ⟨P, fun z hz => ?_, fun c hPc y => ?_⟩
  · let d := P.natDegree
    let num : CoordRing 1 := ∑ r ∈ Finset.range (d + 1),
      MvPolynomial.C (P.coeff r) * MvPolynomial.X (1 - i) ^ r * MvPolynomial.X i ^ (d - r)
    have hnum_eq : ∀ y : pbo 1 (MvPolynomial.X i),
        s.1 y = Localization.mk num ⟨MvPolynomial.X i ^ d,
          (primeComplOf 1 y.1).pow_mem y.2 d⟩ := fun y => by
      rw [hs_val y]
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
      simp only [d, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, num, Localization.mk_sum]
      have hpow : ∀ r : ℕ, (Localization.mk (MvPolynomial.X (1 - i))
          ⟨MvPolynomial.X i, y.2⟩ : StalkLoc 1 y.1) ^ r =
          Localization.mk (MvPolynomial.X (1 - i) ^ r)
            ⟨MvPolynomial.X i ^ r, (primeComplOf 1 y.1).pow_mem y.2 r⟩ := fun r => by
        induction r with
        | zero => simp
        | succ u ih =>
          rw [pow_succ, ih, Localization.mk_mul]
          exact congrArg (Localization.mk _) (Subtype.ext (by simp [pow_succ]))
      refine Finset.sum_congr rfl fun r hr => ?_
      have hle : r ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      change algebraMap (CoordRing 1) (StalkLoc 1 y.1) (MvPolynomial.C (P.coeff r)) * _ = _
      rw [hpow r, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      have hxp : (MvPolynomial.X i : CoordRing 1) ^ P.natDegree =
          MvPolynomial.X i ^ (P.natDegree - r) * MvPolynomial.X i ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      conv_lhs => rw [hxp]
      ring
    fin_cases i
    · rw [evAtPt_eq (Or.inl one_ne_zero) ptP1_mem_pbo0 s (homog_pow_X 0 d)
        ((primeComplOf 1 _).pow_mem ptP1_mem_pbo0 d) (hnum_eq ⟨_, ptP1_mem_pbo0⟩)]
      simp only [num, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      change (∑ r ∈ Finset.range (d + 1), P.coeff r * z ^ r * 1 ^ (d - r)) / 1 ^ d = P.eval z
      conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
      simp [d, Polynomial.eval_finsetSum]
    · rw [evAtPt_eq (Or.inl one_ne_zero) (ptP1_mem_pbo1 hz) s (homog_pow_X 1 d)
        ((primeComplOf 1 _).pow_mem (ptP1_mem_pbo1 hz) d) (hnum_eq ⟨_, ptP1_mem_pbo1 hz⟩)]
      simp only [num, map_sum, map_mul, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, div_eq_mul_inv, Finset.sum_mul]
      change ∑ r ∈ Finset.range (d + 1),
          P.coeff r * (1 : ℂ) ^ r * z ^ (d - r) * (z ^ d)⁻¹ = P.eval z⁻¹
      conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
      simp only [d, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hle : r ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [mul_assoc]; congr 1
      have : z ^ P.natDegree = z ^ (P.natDegree - r) * z ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [this, mul_inv, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), one_mul]
  · rw [hs_val y, hPc, Polynomial.eval₂_C]; rfl

private noncomputable def revPoly (Q : Polynomial ℂ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range (Q.natDegree + 1),
    Polynomial.C (Q.coeff r) * Polynomial.X ^ (Q.natDegree - r)

private lemma revPoly_eval (Q : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    (revPoly Q).eval z = z ^ Q.natDegree * Q.eval z⁻¹ := by
  let d := Q.natDegree
  change (revPoly Q).eval z = z ^ d * Q.eval z⁻¹
  simp only [revPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hQ : Q.eval z⁻¹ = ∑ r ∈ Finset.range (d + 1), Q.coeff r * (z ^ r)⁻¹ := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow Q]
    simp [d, Polynomial.eval_finsetSum, inv_pow]
  rw [hQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hzpow : z ^ d = z ^ (d - r) * z ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  change Q.coeff r * z ^ (d - r) = z ^ d * (Q.coeff r * (z ^ r)⁻¹)
  rw [hzpow]
  calc Q.coeff r * z ^ (d - r)
      = Q.coeff r * z ^ (d - r) * (z ^ r * (z ^ r)⁻¹) := by
        rw [mul_inv_cancel₀ (pow_ne_zero r hz), mul_one]
    _ = z ^ (d - r) * z ^ r * (Q.coeff r * (z ^ r)⁻¹) := by ring

private lemma revPoly_natDegree_le (Q : Polynomial ℂ) : (revPoly Q).natDegree ≤ Q.natDegree := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

private lemma poly_eq_of_forall_ne_zero {P₁ P₂ : Polynomial ℂ}
    (h : ∀ z : ℂ, z ≠ 0 → P₁.eval z = P₂.eval z) : P₁ = P₂ := by
  by_contra hne
  have hsub : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℂ := (Finset.range ((P₁ - P₂).roots.card + 1)).image
    (fun k : ℕ => ((k + 1 : ℕ) : ℂ))
  have hsub_roots : ∀ z ∈ S, z ∈ (P₁ - P₂).roots := fun z hz => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    have hzne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, h _ hzne, sub_self]
  have hcardS : S.card = (P₁ - P₂).roots.card + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab =>
      Nat.succ.inj (Nat.cast_injective (R := ℂ) hab)), Finset.card_range]
  have hle : S.card ≤ (P₁ - P₂).roots.toFinset.card :=
    Finset.card_le_card fun z hz => Multiset.mem_toFinset.mpr (hsub_roots z hz)
  have hle2 : (P₁ - P₂).roots.toFinset.card ≤ (P₁ - P₂).roots.card :=
    Multiset.toFinset_card_le _
  omega

noncomputable def twist0TopIso :
    ModuleCat.of ℂ (twistSubmodule 1 0 ⊤) ≅ ModuleCat.of ℂ ℂ := by
  let fromC : ℂ →ₗ[ℂ] twistSubmodule 1 0 ⊤ :=
    { toFun := fun c =>
        ⟨fun y => algebraMap (CoordRing 1) (StalkLoc 1 y.1) (MvPolynomial.C c),
         fun y => ⟨⊤, trivial, le_rfl, 0, MvPolynomial.C c, 1,
           MvPolynomial.isHomogeneous_C _ c, MvPolynomial.isHomogeneous_one _ _,
           fun z => ⟨(primeComplOf 1 z.1).one_mem,
             (Localization.mk_one_eq_algebraMap _).symm⟩⟩⟩
      map_add' := fun a b => Subtype.ext (funext fun y => by simp [map_add])
      map_smul' := fun a b => Subtype.ext (funext fun y => by
        change algebraMap (CoordRing 1) (StalkLoc 1 y.1) (MvPolynomial.C (a * b)) =
          a • algebraMap (CoordRing 1) (StalkLoc 1 y.1) (MvPolynomial.C b)
        rw [Algebra.smul_def, map_mul, map_mul]; rfl) }
  have hinj : Function.Injective fromC := fun c₁ c₂ hc => by
    let p := ptP1 1 0 (Or.inl one_ne_zero)
    have h1 := evAtPt_eq (Or.inl one_ne_zero) (trivial : p ∈ ⊤) (fromC c₁)
      (MvPolynomial.isHomogeneous_one _ _) (primeComplOf 1 p).one_mem
      (Localization.mk_one_eq_algebraMap _).symm
    have h2 := evAtPt_eq (Or.inl one_ne_zero) (trivial : p ∈ ⊤) (fromC c₂)
      (MvPolynomial.isHomogeneous_one _ _) (primeComplOf 1 p).one_mem
      (Localization.mk_one_eq_algebraMap _).symm
    rw [hc] at h1
    simpa using h1.symm.trans h2
  have hsurj : Function.Surjective fromC := fun s => by
    obtain ⟨P, hPev, hPc⟩ := twist0_chart_poly 0 (twistRes 1 0 le_top s)
    obtain ⟨Q, hQev, hQc⟩ := twist0_chart_poly 1 (twistRes 1 0 le_top s)
    have heq_ev : ∀ z : ℂ, z ≠ 0 → P.eval z = Q.eval z⁻¹ := fun z hz => by
      have e0 := hPev z hz; simp only [if_true] at e0
      have e1 := hQev z hz; simp only [if_neg fin2_one_ne_zero] at e1
      have hsame : evAtPt (c₀ := 1) (c₁ := z) (Or.inl one_ne_zero)
            ptP1_mem_pbo0 (twistRes 1 0 le_top s) =
          evAtPt (c₀ := 1) (c₁ := z) (Or.inl one_ne_zero)
            (ptP1_mem_pbo1 hz) (twistRes 1 0 le_top s) := by
        obtain ⟨_, hpV, _, r₀, a, b, _, hb, hV⟩ :=
          s.2 ⟨ptP1 1 z (Or.inl one_ne_zero), trivial⟩
        have hb' : b.IsHomogeneous r₀ := by simpa using hb
        obtain ⟨hbp, eqp⟩ := hV ⟨ptP1 1 z (Or.inl one_ne_zero), hpV⟩
        exact (evAtPt_eq (c₀ := 1) (c₁ := z) (Or.inl one_ne_zero) ptP1_mem_pbo0
            (twistRes 1 0 le_top s) hb' hbp eqp).trans
          (evAtPt_eq (c₀ := 1) (c₁ := z) (Or.inl one_ne_zero) (ptP1_mem_pbo1 hz)
            (twistRes 1 0 le_top s) hb' hbp eqp).symm
      exact e0.symm.trans (hsame.trans e1)
    have hpoly : Polynomial.X ^ Q.natDegree * P = revPoly Q :=
      poly_eq_of_forall_ne_zero fun z hz => by
        rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, heq_ev z hz,
          revPoly_eval Q hz]
    have hPdeg : P.natDegree = 0 := by
      by_cases hP0 : P = 0
      · simp [hP0]
      · have hd := congrArg Polynomial.natDegree hpoly
        rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hP0,
          Polynomial.natDegree_X_pow] at hd
        have := revPoly_natDegree_le Q; omega
    let c : ℂ := P.coeff 0
    have hP_C : P = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hPdeg
    have hQ_C : Q = Polynomial.C c :=
      poly_eq_of_forall_ne_zero fun u hu => by
        have := heq_ev u⁻¹ (inv_ne_zero hu)
        rw [inv_inv, hP_C, Polynomial.eval_C] at this
        rw [← this, Polynomial.eval_C]
    refine ⟨c, Subtype.ext (funext fun y => ?_)⟩
    obtain ⟨i, hi⟩ := exists_coord_notMem 1 y.1
    fin_cases i
    · exact (hPc c hP_C ⟨y.1, hi⟩).symm
    · exact (hQc c hQ_C ⟨y.1, hi⟩).symm
  exact (LinearEquiv.ofBijective fromC ⟨hinj, hsurj⟩).toModuleIso.symm

noncomputable def gammaP1Iso :
    (globalSectionsFunctor (projSpace 1)).obj
      (structureModuleSheaf (projSpace 1) (iotaEx ≫ projToSpec 3)) ≅
      ModuleCat.of ℂ ℂ := by
  let M := (globalSectionsFunctor (projSpace 1)).obj
    (structureModuleSheaf (projSpace 1) (iotaEx ≫ projToSpec 3))
  let toTw : M →ₗ[ℂ] twistSubmodule 1 0 ⊤ :=
    { toFun := fun s =>
        ⟨fun y => (s.1 y).val, fun y => by
          obtain ⟨V, hyV, iVU, r, ⟨a, ha⟩, ⟨b, hb⟩, hnin, hV⟩ := s.2 y
          exact ⟨V, hyV, leOfHom iVU, r, a, b, ha, by simpa using hb, fun z =>
            ⟨hnin z, congrArg HomogeneousLocalization.val (hV z)⟩⟩⟩
      map_add' := fun s₁ s₂ => Subtype.ext (funext fun y =>
        HomogeneousLocalization.val_add (s₁.1 y) (s₂.1 y))
      map_smul' := fun c s => Subtype.ext (funext fun y => by
        have hπ : iotaEx ≫ projToSpec 3 = projToSpec 1 := iotaEx_comp_projToSpec
        let toTop : ℂ →+* Γ(projSpace 1, ⊤) :=
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (iotaEx ≫ projToSpec 3).appTop ≫
            (projSpace 1).presheaf.map (homOfLE (le_top : (⊤ : Opens _) ≤ ⊤)).op).hom
        have hcs : ((c • s).1 y).val = ((toTop c).1 y).val * (s.1 y).val :=
          HomogeneousLocalization.val_mul ((toTop c).1 y) (s.1 y)
        change ((c • s).1 y).val = c • ((s.1 y).val : StalkLoc 1 y.1)
        rw [hcs, Algebra.smul_def]
        congr 1
        obtain ⟨i, hi⟩ := exists_coord_notMem 1 y.1
        let Ui : (projSpace 1).Opens := pbo 1 (MvPolynomial.X i)
        have htop_eq : ((toTop c).1 y).val =
            ((((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (projToSpec 1).appTop ≫
              (projSpace 1).presheaf.map (homOfLE (le_top : Ui ≤ ⊤)).op).hom c).1
              ⟨y.1, hi⟩).val := by
          have h1 : toTop =
              ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (projToSpec 1).appTop).hom := by
            simp [toTop, hπ]
          rw [h1]; rfl
        rw [htop_eq]
        let Aw := HomogeneousLocalization.Away (coordGrading 1) (MvPolynomial.X i)
        let cHom : ℂ →+* Aw := @algebraMap ℂ Aw _ _ (awayP1Algebra i)
        have hch := projToSpec1_chart i
        have happ : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (projToSpec 1).appTop ≫
              (projSpace 1).presheaf.map (homOfLE (le_top : Ui ≤ ⊤)).op =
            CommRingCat.ofHom cHom ≫
              Proj.awayToSection (coordGrading 1) (MvPolynomial.X i) := by
          have h2 := congrArg (fun ψ : Spec (CommRingCat.of Aw) ⟶ Spec (CommRingCat.of ℂ) =>
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ ψ.appTop ≫
              (Scheme.ΓSpecIso (CommRingCat.of Aw)).hom ≫
              Proj.awayToSection (coordGrading 1) (MvPolynomial.X i)) hch
          rw [Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc] at h2
          exact Eq.trans (by
            congr 1
            let V := Proj.basicOpen (coordGrading 1) (MvPolynomial.X i)
            let awSec := Proj.awayToSection (coordGrading 1) (MvPolynomial.X i)
            let eV : (V : Scheme) ≅ Spec (CommRingCat.of Aw) :=
              Proj.basicOpenIsoSpec (coordGrading 1) (MvPolynomial.X i)
                (MvPolynomial.isHomogeneous_X ℂ i) one_pos
            have h4 : eV.hom.appTop = (Scheme.ΓSpecIso (CommRingCat.of Aw)).hom ≫
                awSec ≫ V.topIso.inv :=
              Proj.basicOpenToSpec_app_top (coordGrading 1) (MvPolynomial.X i)
            have h5 : (Scheme.ΓSpecIso (CommRingCat.of Aw)).hom ≫ awSec =
                eV.hom.appTop ≫ V.topIso.hom := by
              rw [h4, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
            have he : eV.inv.appTop ≫ eV.hom.appTop = 𝟙 _ := by
              rw [← Scheme.Hom.comp_appTop, eV.hom_inv_id]; rfl
            have h6 : (eV.inv ≫ V.ι ≫ projToSpec 1).appTop ≫ (eV.hom.appTop ≫ V.topIso.hom) =
                (projToSpec 1).appTop ≫
                  (Proj (coordGrading 1)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
              simp only [Scheme.Hom.comp_appTop, Category.assoc, reassoc_of% he]
              rfl
            exact h6.symm.trans (congrArg ((eV.inv ≫ V.ι ≫ projToSpec 1).appTop ≫ ·) h5.symm)) h2
        have hc : (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (projToSpec 1).appTop ≫
              (projSpace 1).presheaf.map (homOfLE (le_top : Ui ≤ ⊤)).op).hom c).1 ⟨y.1, hi⟩ =
            ((Proj.awayToSection (coordGrading 1) (MvPolynomial.X i)).hom (cHom c)).1
              ⟨y.1, hi⟩ := by
          rw [happ]; rfl
        have hcc : cHom c = HomogeneousLocalization.mk
            ⟨0, ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩,
              ⟨MvPolynomial.X i ^ 0, homog_pow_X i 0⟩,
              pow_mem (Submonoid.mem_powers _) 0⟩ :=
          HomogeneousLocalization.val_injective _ (by
            change Localization.mk (MvPolynomial.C c) 1 =
              Localization.mk (MvPolynomial.C c) ⟨MvPolynomial.X i ^ 0, _⟩
            exact congrArg (Localization.mk _) (Subtype.ext (pow_zero _).symm))
        rw [congrArg HomogeneousLocalization.val hc, hcc]
        have hcv := awayToSection_val 1 i (MvPolynomial.C c)
          (MvPolynomial.isHomogeneous_C _ c) ⟨y.1, hi⟩
        have h1 : (Localization.mk (MvPolynomial.C c)
            ⟨MvPolynomial.X i ^ 0, (primeComplOf 1 y.1).pow_mem hi 0⟩ : StalkLoc 1 y.1) =
            algebraMap ℂ (StalkLoc 1 y.1) c := by
          have : (Localization.mk (MvPolynomial.C c)
              ⟨MvPolynomial.X i ^ 0, (primeComplOf 1 y.1).pow_mem hi 0⟩ : StalkLoc 1 y.1) =
              Localization.mk (MvPolynomial.C c) 1 :=
            congrArg (Localization.mk _) (Subtype.ext (pow_zero _))
          rw [this, Localization.mk_one_eq_algebraMap]; rfl
        exact hcv.trans h1) }
  have hbij : Function.Bijective toTw :=
    ⟨fun s₁ s₂ h => Subtype.ext (funext fun y =>
      HomogeneousLocalization.val_injective _ (congrFun (congrArg Subtype.val h) y)),
     fun t => by
      obtain ⟨s, hs⟩ := section_of_twist0 ⊤ t
      exact ⟨s, Subtype.ext (funext hs)⟩⟩
  exact (LinearEquiv.ofBijective toTw hbij).toModuleIso ≪≫ twist0TopIso

noncomputable def gammaQ0Iso :
    (globalSectionsFunctor (projSpace 3)).obj (QSheaf 0) ≅ ModuleCat.of ℂ ℂ :=
  twist0TopIso

lemma isZero_gammaQ1 :
    IsZero ((globalSectionsFunctor (projSpace 3)).obj (QSheaf 1)) := by
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro σ
  change (σ : twistSubmodule 1 1 ⊤) = 0
  let s₀ : twistSubmodule 1 0 (pbo 1 (MvPolynomial.X 0)) :=
    twistMulLin 1 (zero_add 1).symm (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X ℂ 0) _
      (twistRes 1 1 le_top σ)
  let s₁ : twistSubmodule 1 0 (pbo 1 (MvPolynomial.X 1)) :=
    twistMulLin 1 (zero_add 1).symm (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X ℂ 1) _
      (twistRes 1 1 le_top σ)
  obtain ⟨P, hPev, hPc⟩ := twist0_chart_poly 0 s₀
  obtain ⟨Q, hQev, hQc⟩ := twist0_chart_poly 1 s₁
  have hrel : ∀ z : ℂ, z ≠ 0 → z * P.eval z = Q.eval z⁻¹ := fun z hz => by
    have e0 := hPev z hz; simp only [if_true] at e0
    have e1 := hQev z hz; simp only [if_neg fin2_one_ne_zero] at e1
    let pz := ptP1 1 z (Or.inl one_ne_zero)
    obtain ⟨_, hpV, _, r, a, b, _, hb, hV⟩ := σ.2 ⟨pz, trivial⟩
    obtain ⟨hbp, eqp⟩ := hV ⟨pz, hpV⟩
    have eq0 : s₀.1 ⟨pz, ptP1_mem_pbo0⟩ = Localization.mk (MvPolynomial.X 0 * a) ⟨b, hbp⟩ := by
      change algebraMap (CoordRing 1) (StalkLoc 1 pz) (MvPolynomial.X 0) *
        σ.1 ⟨pz, trivial⟩ = _
      rw [eqp, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
    have eq1 : s₁.1 ⟨pz, ptP1_mem_pbo1 hz⟩ = Localization.mk (MvPolynomial.X 1 * a) ⟨b, hbp⟩ := by
      change algebraMap (CoordRing 1) (StalkLoc 1 pz) (MvPolynomial.X 1) *
        σ.1 ⟨pz, trivial⟩ = _
      rw [eqp, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
    rw [← e0, ← e1,
      evAtPt_eq (c₀ := 1) (c₁ := z) (Or.inl one_ne_zero) ptP1_mem_pbo0 s₀ hb hbp eq0,
      evAtPt_eq (c₀ := 1) (c₁ := z) (Or.inl one_ne_zero) (ptP1_mem_pbo1 hz) s₁ hb hbp eq1]
    simp [map_mul, mul_div_assoc]
  have hpoly : Polynomial.X ^ (Q.natDegree + 1) * P = revPoly Q :=
    poly_eq_of_forall_ne_zero fun z hz => by
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, pow_succ, mul_assoc,
        hrel z hz, revPoly_eval Q hz]
  have hP0 : P = 0 := by
    by_contra hPne
    have hd := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hPne,
      Polynomial.natDegree_X_pow] at hd
    have := revPoly_natDegree_le Q; omega
  have hQ0 : Q = 0 :=
    poly_eq_of_forall_ne_zero fun u hu => by
      have := hrel u⁻¹ (inv_ne_zero hu)
      rw [inv_inv, hP0, Polynomial.eval_zero, mul_zero] at this
      simpa using this.symm
  apply Subtype.ext; funext y
  have : IsDomain (StalkLoc 1 y.1) := stalk_isDomain 1 y.1
  obtain ⟨i, hi⟩ := exists_coord_notMem 1 y.1
  fin_cases i
  · have h0 := hPc 0 (by simpa using hP0) ⟨y.1, hi⟩
    rw [map_zero, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left
      (algebraMap_stalk_ne_zero 1 y.1 (MvPolynomial.X_ne_zero 0))
  · have h0 := hQc 0 (by simpa using hQ0) ⟨y.1, hi⟩
    rw [map_zero, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left
      (algebraMap_stalk_ne_zero 1 y.1 (MvPolynomial.X_ne_zero 1))

/-! ### 8. Short exact sequence `0 ⟶ QSheaf 2 ⟶ QSheaf 1 ⟶ skySheaf ⟶ 0` and `OMA.disproof` -/

noncomputable def p01 : projSpace 1 := ptP1 0 1 (Or.inr one_ne_zero)

noncomputable def q01 : projSpace 3 := iotaEx.base p01

lemma p01_mem_pbo1 : p01 ∈ pbo 1 (MvPolynomial.X 1) := by
  intro h
  change MvPolynomial.X 1 ∈ Ideal.span {ptP1Lin 0 1} at h
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  have := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℂ)) hr
  simp [ptP1Lin] at this

lemma eq_p01_of_X0_notMem {y : projSpace 1} (hy : MvPolynomial.X 0 ∉ primeComplOf 1 y) :
    y = p01 := by
  have hx0 : (MvPolynomial.X 0 : CoordRing 1) ∈ y.asHomogeneousIdeal.toIdeal :=
    Classical.not_not.mp hy
  have hp01_id : p01.asHomogeneousIdeal.toIdeal = Ideal.span {MvPolynomial.X 0} := by
    change Ideal.span {MvPolynomial.C (1 : ℂ) * MvPolynomial.X 0 -
      MvPolynomial.C (0 : ℂ) * MvPolynomial.X 1} = _
    simp
  apply ProjectiveSpectrum.ext; apply HomogeneousIdeal.ext
  rw [hp01_id]
  apply le_antisymm
  · intro g hg
    rw [← DirectSum.sum_support_decompose (coordGrading 1) g]
    refine Ideal.sum_mem _ fun m _ => ?_
    have hgm : (DirectSum.decompose (coordGrading 1) g m : CoordRing 1) ∈
        y.asHomogeneousIdeal.toIdeal := y.asHomogeneousIdeal.isHomogeneous m hg
    have hhom : (DirectSum.decompose (coordGrading 1) g m : CoordRing 1).IsHomogeneous m :=
      (DirectSum.decompose (coordGrading 1) g m).2
    set u : CoordRing 1 := (DirectSum.decompose (coordGrading 1) g m : CoordRing 1)
    let c : ℂ := MvPolynomial.eval ![0, 1] u
    have hdiff : MvPolynomial.X 0 ∣ u - MvPolynomial.C c * MvPolynomial.X 1 ^ m := by
      apply dvd_X_of_eval_zero 0
      rw [map_sub, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        if_neg fin2_one_ne_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, u.as_sum, map_sum]
      have hsum : ∑ p ∈ u.support,
          (MvPolynomial.aeval fun k : Fin 2 => if k = 0 then (0 : CoordRing 1)
            else MvPolynomial.X k) (MvPolynomial.monomial p (u.coeff p)) =
          c • MvPolynomial.X 1 ^ m := by
        dsimp only [c]
        conv_rhs => rw [u.as_sum, map_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpm : p 0 + p 1 = m := by
          have h := hhom (MvPolynomial.mem_support_iff.mp hp)
          rwa [weight_one_eq_sum, Fin.sum_univ_two] at h
        rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial,
          finsupp_prod_two, finsupp_prod_two]
        by_cases hp0 : p 0 = 0
        · have hp1 : p 1 = m := by omega
          simp [hp0, hp1, Algebra.smul_def, MvPolynomial.algebraMap_eq]
        · simp [zero_pow hp0]
      rw [hsum, sub_self]
    obtain ⟨q, hq⟩ := hdiff
    have hcx1 : MvPolynomial.C c * MvPolynomial.X 1 ^ m ∈ y.asHomogeneousIdeal.toIdeal := by
      have : MvPolynomial.C c * MvPolynomial.X 1 ^ m = u - MvPolynomial.X 0 * q := by
        rw [← hq]; ring
      rw [this]
      exact y.asHomogeneousIdeal.toIdeal.sub_mem hgm
        (y.asHomogeneousIdeal.toIdeal.mul_mem_right q hx0)
    have hc0 : c = 0 := by
      by_contra hcne
      have hx1m : (MvPolynomial.X 1 : CoordRing 1) ^ m ∈ y.asHomogeneousIdeal.toIdeal := by
        have := y.asHomogeneousIdeal.toIdeal.mul_mem_left (MvPolynomial.C c⁻¹) hcx1
        rwa [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hcne, map_one, one_mul] at this
      have hx1 : (MvPolynomial.X 1 : CoordRing 1) ∈ y.asHomogeneousIdeal.toIdeal :=
        y.isPrime.mem_of_pow_mem m hx1m
      obtain ⟨i, hi⟩ := exists_coord_notMem 1 y
      fin_cases i
      · exact hi hx0
      · exact hi hx1
    rw [hc0, map_zero, zero_mul, sub_zero] at hq
    rw [hq]; exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx0)

lemma isOpen_compl_q01 : IsOpen ({q01}ᶜ : Set (projSpace 3)) := by
  have heq : ({q01}ᶜ : Set (projSpace 3)) =
      (Set.range iotaEx.base)ᶜ ∪ (pbo 3 (MvPolynomial.X 0) : Set (projSpace 3)) := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union]
    constructor
    · intro hne
      by_cases hr : x ∈ Set.range iotaEx.base
      · refine Or.inr ?_
        obtain ⟨y, rfl⟩ := hr
        have hyp : y ≠ p01 := fun h => hne (congrArg iotaEx.base h)
        change piAlg (MvPolynomial.X 0) ∈ primeComplOf 1 y
        rw [piAlg_X0]
        exact fun h => hyp (eq_p01_of_X0_notMem (fun hc => hc h))
      · exact Or.inl hr
    · rintro (hnr | hx0) rfl
      · exact hnr (Set.mem_range_self p01)
      · have hx0' : piAlg (MvPolynomial.X 0) ∈ primeComplOf 1 p01 := hx0
        apply hx0'
        rw [piAlg_X0]
        change MvPolynomial.X 0 ∈ Ideal.span {MvPolynomial.C (1 : ℂ) * MvPolynomial.X 0 -
          MvPolynomial.C (0 : ℂ) * MvPolynomial.X 1}
        simp
  rw [heq]
  exact iotaEx.isClosedEmbedding.isClosed_range.isOpen_compl.union (pbo 3 (MvPolynomial.X 0)).2

abbrev SkySec (U : Opens (projSpace 3)) : Submodule ℂ ℂ where
  carrier := {z : ℂ | q01 ∉ U → z = 0}
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  zero_mem' _ := rfl
  smul_mem' c _ ha h := by rw [ha h, smul_zero]

open scoped Classical in
noncomputable def skySheaf : Sh (projSpace 3) where
  obj :=
    { obj := fun U => ModuleCat.of ℂ (SkySec U.unop)
      map := fun i => ModuleCat.ofHom
        { toFun := fun z => ⟨if q01 ∈ _ then z.1 else 0, fun h => if_neg h⟩
          map_add' := fun a b => Subtype.ext (by split_ifs <;> simp)
          map_smul' := fun c a => Subtype.ext (by split_ifs <;> simp) }
      map_id := fun U => ModuleCat.hom_ext <| LinearMap.ext fun z => Subtype.ext <| by
        change (if q01 ∈ U.unop then z.1 else 0) = z.1
        by_cases h : q01 ∈ U.unop
        · exact if_pos h
        · exact (if_neg h).trans (z.2 h).symm
      map_comp := fun {U V W} i j => ModuleCat.hom_ext <| LinearMap.ext fun z => Subtype.ext <| by
        change (if q01 ∈ W.unop then z.1 else 0) =
          if q01 ∈ W.unop then (if q01 ∈ V.unop then z.1 else 0) else 0
        by_cases hW : q01 ∈ W.unop
        · rw [if_pos hW, if_pos hW, if_pos (leOfHom j.unop hW)]
        · rw [if_neg hW, if_neg hW] }
  property :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget ModC) _).mpr <|
      (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mpr fun ι U sf hsf => by
        classical
        let val : ℂ := if h : q01 ∈ ⨆ k, U k then
          (sf (Classical.choose (Opens.mem_iSup.mp h))).1 else 0
        refine ⟨⟨val, fun h => dif_neg h⟩, fun k => Subtype.ext ?_, fun t ht => Subtype.ext ?_⟩
        · change (if q01 ∈ U k then val else 0) = (sf k).1
          by_cases hk : q01 ∈ U k
          · have hsup : q01 ∈ ⨆ j, U j := Opens.mem_iSup.mpr ⟨k, hk⟩
            let k₀ := Classical.choose (Opens.mem_iSup.mp hsup)
            have hk₀ : q01 ∈ U k₀ := Classical.choose_spec (Opens.mem_iSup.mp hsup)
            rw [if_pos hk]; dsimp [val]; rw [dif_pos hsup]
            have hcompat := congrArg Subtype.val (hsf k₀ k)
            change (if q01 ∈ U k₀ ⊓ U k then (sf k₀).1 else 0) =
              (if q01 ∈ U k₀ ⊓ U k then (sf k).1 else 0) at hcompat
            rwa [if_pos ⟨hk₀, hk⟩, if_pos ⟨hk₀, hk⟩] at hcompat
          · rw [if_neg hk]; exact ((sf k).2 hk).symm
        · by_cases hsup : q01 ∈ ⨆ j, U j
          · let k₀ := Classical.choose (Opens.mem_iSup.mp hsup)
            have hk₀ : q01 ∈ U k₀ := Classical.choose_spec (Opens.mem_iSup.mp hsup)
            have htk := congrArg Subtype.val (ht k₀)
            change (if q01 ∈ U k₀ then t.1 else 0) = (sf k₀).1 at htk
            rw [if_pos hk₀] at htk
            dsimp [val]; rw [dif_pos hsup]; exact htk
          · dsimp [val]; rw [dif_neg hsup]; exact t.2 hsup

noncomputable def mulY0 : QSheaf 2 ⟶ QSheaf 1 where
  hom :=
    { app := fun U => ModuleCat.ofHom
        (twistMulLin 1 rfl (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X ℂ 0)
          (iotaEx ⁻¹ᵁ U.unop))
      naturality := fun _ _ _ => rfl }

private noncomputable def evQ1At (U : Opens (projSpace 3)) (h : q01 ∈ U)
    (σ : twistSubmodule 1 1 (iotaEx ⁻¹ᵁ U)) : ℂ :=
  evAtPt (c₀ := 0) (c₁ := 1) (Or.inr one_ne_zero) (h : p01 ∈ iotaEx ⁻¹ᵁ U)
    (twistMulLin 1 (zero_add 1).symm (MvPolynomial.X 1)
      (MvPolynomial.isHomogeneous_X ℂ 1) (iotaEx ⁻¹ᵁ U) σ)

private lemma evQ1At_eq (U : Opens (projSpace 3)) (h : q01 ∈ U)
    (σ : twistSubmodule 1 1 (iotaEx ⁻¹ᵁ U)) {r : ℕ} {a b : CoordRing 1}
    (hb : b.IsHomogeneous (r + 1)) (hbp : b ∈ primeComplOf 1 p01)
    (heq : σ.1 ⟨p01, h⟩ = Localization.mk a ⟨b, hbp⟩) :
    evQ1At U h σ = MvPolynomial.eval (![0, 1] : Fin 2 → ℂ) a /
      MvPolynomial.eval (![0, 1] : Fin 2 → ℂ) b := by
  have eq1 : (twistMulLin 1 (zero_add 1).symm (MvPolynomial.X 1)
      (MvPolynomial.isHomogeneous_X ℂ 1) (iotaEx ⁻¹ᵁ U) σ).1 ⟨p01, h⟩ =
      Localization.mk (MvPolynomial.X 1 * a) ⟨b, hbp⟩ := by
    change algebraMap (CoordRing 1) (StalkLoc 1 p01) (MvPolynomial.X 1) * σ.1 ⟨p01, h⟩ = _
    rw [heq, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
  have hev := evAtPt_eq (c₀ := 0) (c₁ := 1) (Or.inr one_ne_zero) h _ hb hbp eq1
  simpa [evQ1At, map_mul] using hev

private lemma evQ1At_add (U : Opens (projSpace 3)) (h : q01 ∈ U)
    (σ₁ σ₂ : twistSubmodule 1 1 (iotaEx ⁻¹ᵁ U)) :
    evQ1At U h (σ₁ + σ₂) = evQ1At U h σ₁ + evQ1At U h σ₂ := by
  obtain ⟨_, hp1, _, r₁, a₁, b₁, _, hb₁, h1⟩ := σ₁.2 ⟨p01, h⟩
  obtain ⟨_, hp2, _, r₂, a₂, b₂, _, hb₂, h2⟩ := σ₂.2 ⟨p01, h⟩
  obtain ⟨hb1p, eq1⟩ := h1 ⟨p01, hp1⟩
  obtain ⟨hb2p, eq2⟩ := h2 ⟨p01, hp2⟩
  have eq12 : (σ₁ + σ₂).1 ⟨p01, h⟩ = Localization.mk (a₁ * b₂ + b₁ * a₂)
      ⟨b₁ * b₂, (primeComplOf 1 p01).mul_mem hb1p hb2p⟩ := by
    change σ₁.1 ⟨p01, h⟩ + σ₂.1 ⟨p01, h⟩ = _
    rw [eq1, eq2, Localization.add_mk]
    exact congrArg (fun u => Localization.mk u _) (by dsimp; ring)
  have hbm : (b₁ * b₂).IsHomogeneous (r₁ + r₂ + 1 + 1) := by
    have := hb₁.mul hb₂; rwa [show (r₁ + 1) + (r₂ + 1) = r₁ + r₂ + 1 + 1 by omega] at this
  rw [evQ1At_eq U h (σ₁ + σ₂) hbm _ eq12, evQ1At_eq U h σ₁ hb₁ hb1p eq1,
    evQ1At_eq U h σ₂ hb₂ hb2p eq2,
    div_add_div _ _ (eval_ne_zero_of_primeCompl (Or.inr one_ne_zero) hb₁ hb1p)
      (eval_ne_zero_of_primeCompl (Or.inr one_ne_zero) hb₂ hb2p)]
  simp [map_add, map_mul]

private lemma evQ1At_smul (U : Opens (projSpace 3)) (h : q01 ∈ U)
    (c : ℂ) (σ : twistSubmodule 1 1 (iotaEx ⁻¹ᵁ U)) :
    evQ1At U h (c • σ) = c * evQ1At U h σ := by
  obtain ⟨_, hp1, _, r, a, b, _, hb, h1⟩ := σ.2 ⟨p01, h⟩
  obtain ⟨hbp, eq1⟩ := h1 ⟨p01, hp1⟩
  have eqc : (c • σ).1 ⟨p01, h⟩ = Localization.mk (MvPolynomial.C c * a) ⟨b, hbp⟩ := by
    change c • σ.1 ⟨p01, h⟩ = _
    have halg : algebraMap ℂ (StalkLoc 1 p01) c =
        algebraMap (CoordRing 1) (StalkLoc 1 p01) (MvPolynomial.C c) := rfl
    rw [Algebra.smul_def, halg, eq1, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, one_mul]
  rw [evQ1At_eq U h (c • σ) hb hbp eqc, evQ1At_eq U h σ hb hbp eq1]
  simp [map_mul, mul_div_assoc]

open scoped Classical in
noncomputable def evQ1Lin (U : Opens (projSpace 3)) :
    twistSubmodule 1 1 (iotaEx ⁻¹ᵁ U) →ₗ[ℂ] SkySec U where
  toFun σ := ⟨if h : q01 ∈ U then evQ1At U h σ else 0, fun h => dif_neg h⟩
  map_add' σ₁ σ₂ := Subtype.ext <| by
    change (if h : q01 ∈ U then evQ1At U h (σ₁ + σ₂) else (0 : ℂ)) =
      (if h : q01 ∈ U then evQ1At U h σ₁ else 0) + (if h : q01 ∈ U then evQ1At U h σ₂ else 0)
    by_cases h : q01 ∈ U
    · rw [dif_pos h, dif_pos h, dif_pos h]; exact evQ1At_add U h σ₁ σ₂
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul' c σ := Subtype.ext <| by
    change (if h : q01 ∈ U then evQ1At U h (c • σ) else (0 : ℂ)) =
      c * (if h : q01 ∈ U then evQ1At U h σ else 0)
    by_cases h : q01 ∈ U
    · rw [dif_pos h, dif_pos h]; exact evQ1At_smul U h c σ
    · rw [dif_neg h, dif_neg h, mul_zero]

open scoped Classical in
noncomputable def evQ1 : QSheaf 1 ⟶ skySheaf where
  hom :=
    { app := fun U => ModuleCat.ofHom (evQ1Lin U.unop)
      naturality := fun {U V} i => ModuleCat.hom_ext <| LinearMap.ext fun σ => Subtype.ext <| by
        by_cases hV : q01 ∈ V.unop
        · have hU : q01 ∈ U.unop := leOfHom i.unop hV
          change (if h : q01 ∈ V.unop then evQ1At V.unop h _ else 0) =
            if q01 ∈ V.unop then (if h : q01 ∈ U.unop then evQ1At U.unop h σ else 0) else 0
          rw [dif_pos hV, if_pos hV, dif_pos hU]
          obtain ⟨_, hp1, _, r, a, b, _, hb, h1⟩ := σ.2 ⟨p01, hU⟩
          obtain ⟨hbp, eq1⟩ := h1 ⟨p01, hp1⟩
          exact (evQ1At_eq V.unop hV _ hb hbp eq1).trans
            (evQ1At_eq U.unop hU σ hb hbp eq1).symm
        · change (if h : q01 ∈ V.unop then evQ1At V.unop h _ else 0) =
            if q01 ∈ V.unop then _ else 0
          rw [dif_neg hV, if_neg hV] }

open scoped Classical in
lemma mulY0_comp_evQ1 : mulY0 ≫ evQ1 = 0 := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U; rcases U with ⟨U⟩
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro τ; apply Subtype.ext
  change (if h : q01 ∈ U then evQ1At U h _ else (0 : ℂ)) = 0
  by_cases h : q01 ∈ U
  · rw [dif_pos h]
    obtain ⟨_, hp, _, r, a, b, _, hb, h1⟩ := τ.2 ⟨p01, h⟩
    obtain ⟨hbp, eqp⟩ := h1 ⟨p01, hp⟩
    have eq0 : (twistMulLin 1 rfl (MvPolynomial.X 0)
        (MvPolynomial.isHomogeneous_X ℂ 0) (iotaEx ⁻¹ᵁ U) τ).1 ⟨p01, h⟩ =
        Localization.mk (MvPolynomial.X 0 * a) ⟨b, hbp⟩ := by
      change algebraMap (CoordRing 1) (StalkLoc 1 p01) (MvPolynomial.X 0) * τ.1 ⟨p01, h⟩ = _
      rw [eqp, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
    have hb' : b.IsHomogeneous (r + 1 + 1) := by simpa [add_assoc] using hb
    exact (evQ1At_eq U h (twistMulLin 1 rfl (MvPolynomial.X 0)
      (MvPolynomial.isHomogeneous_X ℂ 0) (iotaEx ⁻¹ᵁ U) τ) hb' hbp eq0).trans
      (by simp [map_mul])
  · exact dif_neg h

open scoped Classical in
lemma shortExact_Q2_Q1_sky :
    (ShortComplex.mk mulY0 evQ1 mulY0_comp_evQ1).ShortExact where
  mono_f := sheaf_mono_of_injective mulY0 fun U τ₁ τ₂ h => Subtype.ext (funext fun y => by
    have : IsDomain (StalkLoc 1 y.1) := stalk_isDomain 1 y.1
    exact mul_left_cancel₀ (algebraMap_stalk_ne_zero 1 y.1 (MvPolynomial.X_ne_zero 0))
      (congrFun (congrArg Subtype.val h) y))
  epi_g := sheaf_epi_of_locally_surjective evQ1 fun U c x => by
    by_cases hx : x.1 = q01
    · have hqU : q01 ∈ U := hx ▸ x.2
      let V : Opens (projSpace 3) := U ⊓ pbo 3 (MvPolynomial.X 1)
      have hqV : q01 ∈ V := ⟨hqU, by
        change piAlg (MvPolynomial.X 1) ∈ primeComplOf 1 p01
        rw [piAlg_X1]; exact p01_mem_pbo1⟩
      have hpre1 : ∀ y : iotaEx ⁻¹ᵁ V, MvPolynomial.X 1 ∈ primeComplOf 1 y.1 := fun y => by
        have : piAlg (MvPolynomial.X 1) ∈ primeComplOf 1 y.1 := y.2.2
        rwa [piAlg_X1] at this
      let σ : twistSubmodule 1 1 (iotaEx ⁻¹ᵁ V) :=
        ⟨fun y => Localization.mk (MvPolynomial.C c.1) ⟨MvPolynomial.X 1, hpre1 y⟩,
         fun y => ⟨iotaEx ⁻¹ᵁ V, y.2, le_rfl, 0, MvPolynomial.C c.1, MvPolynomial.X 1,
           MvPolynomial.isHomogeneous_C _ c.1, MvPolynomial.isHomogeneous_X ℂ 1,
           fun z => ⟨hpre1 z, rfl⟩⟩⟩
      refine ⟨V, hx.symm ▸ hqV, inf_le_left, σ, Subtype.ext ?_⟩
      change (if h : q01 ∈ V then evQ1At V h σ else 0) = if q01 ∈ V then c.1 else 0
      rw [dif_pos hqV, if_pos hqV,
        evQ1At_eq V hqV σ (r := 0) (MvPolynomial.isHomogeneous_X ℂ 1) p01_mem_pbo1 rfl]
      simp
    · let V : Opens (projSpace 3) := U ⊓ ⟨{q01}ᶜ, isOpen_compl_q01⟩
      have hqV : q01 ∉ V := fun h => h.2 rfl
      refine ⟨V, ⟨x.2, hx⟩, inf_le_left, 0, Subtype.ext ?_⟩
      change (if h : q01 ∈ V then _ else (0 : ℂ)) = if q01 ∈ V then c.1 else 0
      rw [dif_neg hqV, if_neg hqV]
  exact := sheaf_exact_of_locally_exact mulY0 evQ1 mulY0_comp_evQ1 fun U σ hσ x => by
    by_cases hx : x.1 = q01
    · have hqU : q01 ∈ U := hx ▸ x.2
      have hev0 : evQ1At U hqU σ = 0 := by
        have := congrArg Subtype.val hσ
        change (if h : q01 ∈ U then evQ1At U h σ else 0) = 0 at this
        rwa [dif_pos hqU] at this
      obtain ⟨W, hpW, hWU, r, a, b, ha, hb, hW⟩ := σ.2 ⟨p01, hqU⟩
      obtain ⟨hbp, eqp⟩ := hW ⟨p01, hpW⟩
      rw [evQ1At_eq U hqU σ hb hbp eqp, div_eq_zero_iff] at hev0
      have ha_ev0 : MvPolynomial.eval (![0, 1] : Fin 2 → ℂ) a = 0 :=
        hev0.resolve_right (eval_ne_zero_of_primeCompl (Or.inr one_ne_zero) hb hbp)
      have ha_aeval0 : (MvPolynomial.aeval fun k : Fin 2 =>
          if k = 0 then (0 : CoordRing 1) else MvPolynomial.X k) a = 0 := by
        rw [a.as_sum, map_sum]
        have : ∑ p ∈ a.support,
            (MvPolynomial.aeval fun k : Fin 2 => if k = 0 then (0 : CoordRing 1)
              else MvPolynomial.X k) (MvPolynomial.monomial p (a.coeff p)) =
            (MvPolynomial.eval (![0, 1] : Fin 2 → ℂ) a) • MvPolynomial.X 1 ^ r := by
          conv_rhs => rw [a.as_sum, map_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpm : p 0 + p 1 = r := by
            have h := ha (MvPolynomial.mem_support_iff.mp hp)
            rwa [weight_one_eq_sum, Fin.sum_univ_two] at h
          rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial,
            finsupp_prod_two, finsupp_prod_two]
          by_cases hp0 : p 0 = 0
          · have hp1 : p 1 = r := by omega
            simp [hp0, hp1, Algebra.smul_def, MvPolynomial.algebraMap_eq]
          · simp [zero_pow hp0]
        rw [this, ha_ev0, zero_smul]
      obtain ⟨W₀, hW₀_open, hW₀_pre⟩ :=
        iotaEx.isClosedEmbedding.isInducing.isOpen_iff.mp W.2
      have hmemW : ∀ z : projSpace 1, iotaEx.base z ∈ W₀ ↔ z ∈ W := fun z =>
        Set.ext_iff.mp hW₀_pre z
      let V : Opens (projSpace 3) := U ⊓ ⟨W₀, hW₀_open⟩
      have hqV : q01 ∈ V := ⟨hqU, (hmemW p01).mpr hpW⟩
      cases r with
      | zero =>
        have hac := homog_zero_eq_C ha
        rw [hac, MvPolynomial.eval_C] at ha_ev0
        have ha0 : a = 0 := by rw [hac, ha_ev0, map_zero]
        refine ⟨V, hx.symm ▸ hqV, inf_le_left, 0, ?_⟩
        rw [map_zero]; apply Subtype.ext; funext y
        have hyW : y.1 ∈ W := (hmemW y.1).mp y.2.2
        obtain ⟨_, eqy⟩ := hW ⟨y.1, hyW⟩
        change (0 : StalkLoc 1 y.1) = σ.1 ⟨y.1, hWU hyW⟩
        rw [eqy, ha0, Localization.mk_zero]
      | succ r' =>
        obtain ⟨a', rfl⟩ := dvd_X_of_eval_zero 0 ha_aeval0
        have ha' : a'.IsHomogeneous r' := isHomogeneous_of_X_mul 0 ha
        have hb' : b.IsHomogeneous (r' + 2) := by convert hb using 1
        let τ : twistSubmodule 1 2 (iotaEx ⁻¹ᵁ V) :=
          ⟨fun y => Localization.mk a' ⟨b, (hW ⟨y.1, (hmemW y.1).mp y.2.2⟩).choose⟩,
           fun y => ⟨iotaEx ⁻¹ᵁ V, y.2, le_rfl, r', a', b, ha', hb',
             fun z => ⟨(hW ⟨z.1, (hmemW z.1).mp z.2.2⟩).choose, rfl⟩⟩⟩
        refine ⟨V, hx.symm ▸ hqV, inf_le_left, τ, Subtype.ext (funext fun y => ?_)⟩
        obtain ⟨hby, eqy⟩ := hW ⟨y.1, (hmemW y.1).mp y.2.2⟩
        change algebraMap _ _ (MvPolynomial.X 0) * Localization.mk a' ⟨b, hby⟩ =
          σ.1 ⟨y.1, y.2.1⟩
        rw [eqy, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
    · let V : Opens (projSpace 3) := U ⊓ ⟨{q01}ᶜ, isOpen_compl_q01⟩
      have hpre0 : iotaEx ⁻¹ᵁ V ≤ pbo 1 (MvPolynomial.X 0) :=
        fun y (hy : iotaEx.base y ∈ V) hx0 =>
          hy.2 (congrArg iotaEx.base (eq_p01_of_X0_notMem (fun hc => hc hx0)))
      have hpreU : iotaEx ⁻¹ᵁ V ≤ iotaEx ⁻¹ᵁ U := fun _ (hy : iotaEx.base _ ∈ V) => hy.1
      obtain ⟨τ, hτ⟩ := twist_div_X_on_pbo 1 1 0 (iotaEx ⁻¹ᵁ V) hpre0
        (twistRes 1 1 hpreU σ)
      exact ⟨V, ⟨x.2, hx⟩, inf_le_left, τ, Subtype.ext (funext hτ)⟩

lemma not_isZero_gammaSky :
    ¬ IsZero ((globalSectionsFunctor (projSpace 3)).obj skySheaf) := by
  intro hz
  have hid := hz.eq_of_src (𝟙 _) 0
  have h0 := congrArg (fun φ => (φ.hom ⟨(1 : ℂ), fun h => (h trivial).elim⟩).1) hid
  exact one_ne_zero h0

end Mo271639Proof

/-- Disproof of MO-271639: on `ℙ³_ℂ`, the pairwise coprime nonzero homogeneous polynomials
`f₀ = x₂` (degree `1`), `f₁ = x₃` (degree `1`), and `f₂ = x₀ x₂ + x₁ x₃` (degree `2`) define the
smooth integral projective line `ιEx : ℙ¹_ℂ ⟶ ℙ³_ℂ`, yet `H⁰(ℙ¹_ℂ, 𝒪_{ℙ¹}) ≅ ℂ` while
`ℍ⁰(ℙ³_ℂ, K•(f)) ≅ H¹(ℙ¹_ℂ, 𝒪_{ℙ¹}(-2)) ⊕ H⁰(ℙ¹_ℂ, 𝒪_{ℙ¹})` with `H¹(ℙ¹_ℂ, 𝒪_{ℙ¹}(-2)) ≠ 0`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271639.main) := by
  open Mo271639Proof OMA.S_mo_271639 CategoryTheory in
  intro hmain
  obtain ⟨eMain⟩ := hmain 3 3 dEx hdEx fEx hfEx hf0Ex hcopEx (projSpace 1) iotaEx
    iotaEx_ker_eq isIntegral_projSpace1 smooth_iotaEx_projToSpec 0
  let I₂ : InjectiveResolution (QSheaf 2) := InjectiveResolution.of (QSheaf 2)
  have hV : ¬ Limits.IsZero
      ((((globalSectionsFunctor (projSpace 3)).mapHomologicalComplex (.up ℕ)).obj
        I₂.cocomplex).homology 1) :=
    h1_not_isZero_of_shortExact (globalSectionsFunctor (projSpace 3)) mulY0_comp_evQ1
      shortExact_Q2_Q1_sky isZero_gammaQ1 not_isZero_gammaSky I₂
  have eHyp : koszulHypercohomology 3 dEx fEx hfEx 0 ≅
      (((globalSectionsFunctor (projSpace 3)).mapHomologicalComplex (.up ℕ)).obj
        I₂.cocomplex).homology 1 ⊞
      (globalSectionsFunctor (projSpace 3)).obj (QSheaf 0) :=
    hyperIsoOfQuasiIso (projSpace 3) koszulSplitIso.hom 0 ≪≫
      hyperShiftBiprodZeroIso (projSpace 3) (K2 2) (K2 0) (QSheaf 2) (QSheaf 0) I₂
        (augK2 2) (augK2 0)
  have eA : sheafCohomology (projSpace 1) (iotaEx ≫ projToSpec 3) 0 ≅ ModuleCat.of ℂ ℂ :=
    sheafCohomologyZeroIso (projSpace 1) (iotaEx ≫ projToSpec 3) ≪≫ gammaP1Iso
  exact not_iso_biprod_of_one_dim eA gammaQ0Iso hV ⟨eMain ≪≫ eHyp⟩
