import OMAStatements.S_mo_479363
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Localization.Triangulated
import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Flat.Basic

/-!
# Solution to MathOverflow 479363

Over any commutative Noetherian ring `R`, we prove that for every perfect complex `G` in
`D^b(mod R)`, the left derived tensor product `(-) ⊗ᴸ_R G` exists on `D^b(mod R)` (constructed via
a strictly bounded complex of finitely generated projective `R`-modules quasi-isomorphic to `G`
together with degreewise-split brutal truncation and full faithfulness of `D^b(mod R) ⥤ D(Mod R)`),
is triangulated and preserves `Perf(R)`, and therefore descends along the Verdier localization
`D^b(mod R) ⥤ D_sg(R) = D^b(mod R) / Perf(R)` to a shift-commuting endofunctor of the singularity
category `D_sg(R)` that preserves all distinguished (exact) triangles.
-/

namespace Mo479363

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory
open ZeroObject HomologicalComplex OMA.S_mo_479363

universe u w₁ w₂

/-! ### Section 1: Projective and flat modules between `FGModuleCat R` and `ModuleCat R` -/

section FGProjectives

variable {R : Type u} [CommRing R]

private abbrev fgForget (R : Type u) [CommRing R] :
    FGModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)

private noncomputable def fgFree (R : Type u) [CommRing R] (m : ℕ) : FGModuleCat.{u} R :=
  FGModuleCat.of R (ULift.{u} (Fin m) → R)

private lemma projective_biprod {C : Type*} [Category* C] [Abelian C]
    (A B : C) [Projective A] [Projective B] : Projective (A ⊞ B) :=
  inferInstance

private lemma projective_of_retract {C : Type*} [Category* C] {X Y : C}
    (h : Retract X Y) [Projective Y] : Projective X where
  factors f e _ :=
    ⟨h.i ≫ Projective.factorThru (h.r ≫ f) e, by
      rw [assoc, Projective.factorThru_comp, ← assoc, h.retract, id_comp]⟩

private lemma projective_fg_of_mod (M : FGModuleCat.{u} R) (hM : Projective M.obj) :
    Projective M where
  factors {E X} f e _ := by
    have : Projective ((fgForget R).obj M) := hM
    have : Epi ((fgForget R).map e) := inferInstance
    refine ⟨(ModuleCat.isFG R).fullyFaithfulι.preimage
      (Projective.factorThru ((fgForget R).map f) ((fgForget R).map e)), ?_⟩
    apply (ModuleCat.isFG R).fullyFaithfulι.map_injective
    exact Projective.factorThru_comp ((fgForget R).map f) ((fgForget R).map e)

private lemma projective_fgFree_obj (R : Type u) [CommRing R] (m : ℕ) :
    Projective (fgFree R m).obj :=
  ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R (ULift.{u} (Fin m) → R))

private lemma exists_epi_fgFree (M : FGModuleCat.{u} R) :
    ∃ (m : ℕ) (π : fgFree R m ⟶ M), Epi π := by
  have : Module.Finite R M.obj := M.2
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M.obj
  let e : (ULift.{u} (Fin m) → R) ≃ₗ[R] (Fin m → R) :=
    (LinearEquiv.funCongrLeft R R Equiv.ulift).symm
  let g : (ULift.{u} (Fin m) → R) →ₗ[R] M.obj := f.comp e.toLinearMap
  have hg : Function.Surjective g := hf.comp e.surjective
  let π : fgFree R m ⟶ M := InducedCategory.homMk (ModuleCat.ofHom g)
  have : Epi ((fgForget R).map π) := (ModuleCat.epi_iff_surjective _).mpr hg
  refine ⟨m, π, ⟨fun u v huv => ?_⟩⟩
  apply (ModuleCat.isFG R).fullyFaithfulι.map_injective
  exact (cancel_epi ((fgForget R).map π)).mp (by
    change (fgForget R).map (π ≫ u) = (fgForget R).map (π ≫ v)
    rw [huv])

private lemma enoughProjectives_fg (R : Type u) [CommRing R] :
    EnoughProjectives (FGModuleCat.{u} R) where
  presentation M := by
    obtain ⟨m, π, _⟩ := exists_epi_fgFree M
    have : Projective (fgFree R m) := projective_fg_of_mod (fgFree R m) (projective_fgFree_obj R m)
    exact ⟨{ p := fgFree R m, f := π }⟩

private lemma projective_mod_of_fg (M : FGModuleCat.{u} R) [Projective M] :
    Projective M.obj := by
  obtain ⟨m, π, _⟩ := exists_epi_fgFree M
  let s : M ⟶ fgFree R m := Projective.factorThru (𝟙 M) π
  have hs : s ≫ π = 𝟙 M := Projective.factorThru_comp (𝟙 M) π
  have : Projective ((fgForget R).obj (fgFree R m)) := projective_fgFree_obj R m
  exact projective_of_retract
    { i := (fgForget R).map s
      r := (fgForget R).map π
      retract := by rw [← CategoryTheory.Functor.map_comp, hs]; rfl }

private lemma preservesHomology_tensorRight_of_projective
    {R : Type u} [CommRing R] (N : ModuleCat.{u} R) [Projective N] :
    (tensorRight N).PreservesHomology := by
  have : Module.Projective R N := ModuleCat.projective_of_module_projective N
  have : Module.Flat R N := Module.Flat.of_projective
  have : Functor.PreservesMonomorphisms (tensorRight N) :=
    ⟨fun {A B} f _ => by
      have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp inferInstance
      rw [ModuleCat.mono_iff_injective]
      exact Module.Flat.rTensor_preserves_injective_linearMap (M := N) f.hom hinj⟩
  have : (tensorLeft N).IsLeftAdjoint := inferInstance
  let eSwap : tensorLeft N ≅ tensorRight N :=
    NatIso.ofComponents (fun M => β_ N M) (fun f => by simp)
  have : (tensorRight N).IsLeftAdjoint := Functor.isLeftAdjoint_of_iso eSwap
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels (tensorRight N)

private lemma isZero_of_id_zero {C : Type*} [Category* C] [Preadditive C]
    (X : C) (h : 𝟙 X = 0) : IsZero X :=
  (Limits.IsZero.iff_id_eq_zero X).mpr h

private lemma cochain_isZero_of_forall {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℤ) (h : ∀ n : ℤ, IsZero (K.X n)) : IsZero K :=
  isZero_of_id_zero K (by ext n; exact (h n).eq_of_src _ _)

private lemma derived_isZero_of_forall {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (X : DerivedCategory C)
    (h : ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor C n).obj X)) : IsZero X := by
  have : IsIso (0 : X ⟶ 0) := by
    rw [DerivedCategory.isIso_iff]
    intro n
    exact (h n).isIso ((DerivedCategory.homologyFunctor C n).map_isZero (Limits.isZero_zero _)) _
  exact Limits.IsZero.of_iso (Limits.isZero_zero _) (asIso (0 : X ⟶ 0))

private lemma homology_isZero_of_X_isZero {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℤ) (n : ℤ) (h : IsZero (K.X n)) : IsZero (K.homology n) :=
  ((K.sc n).exact_iff_isZero_homology).mp ((K.sc n).exact_of_isZero_X₂ h)

private lemma derived_isGE_of_forall {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (X : DerivedCategory C) (a : ℤ)
    (h : ∀ n : ℤ, n < a → IsZero ((DerivedCategory.homologyFunctor C n).obj X)) : X.IsGE a := by
  let K := DerivedCategory.Q.objPreimage X
  let eK : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  have : K.IsGE a := (CochainComplex.isGE_iff K a).mpr fun n hn =>
    (K.exactAt_iff_isZero_homology n).mpr <|
      IsZero.of_iso (h n hn)
        (((DerivedCategory.homologyFunctorFactors C n).app K).symm ≪≫
          (DerivedCategory.homologyFunctor C n).mapIso eK)
  have : (DerivedCategory.Q.obj K).IsGE a := inferInstance
  exact DerivedCategory.TStructure.t.isGE_of_iso eK a

private lemma derived_isLE_of_forall {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (X : DerivedCategory C) (b : ℤ)
    (h : ∀ n : ℤ, b < n → IsZero ((DerivedCategory.homologyFunctor C n).obj X)) : X.IsLE b := by
  let K := DerivedCategory.Q.objPreimage X
  let eK : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  have : K.IsLE b := (CochainComplex.isLE_iff K b).mpr fun n hn =>
    (K.exactAt_iff_isZero_homology n).mpr <|
      IsZero.of_iso (h n hn)
        (((DerivedCategory.homologyFunctorFactors C n).app K).symm ≪≫
          (DerivedCategory.homologyFunctor C n).mapIso eK)
  have : (DerivedCategory.Q.obj K).IsLE b := inferInstance
  exact DerivedCategory.TStructure.t.isLE_of_iso eK b

end FGProjectives

/-! ### Section 2: `tensorRightCochain P` preserves cones and (for bounded projective `P`) qis -/

section TensorTriangulated

variable {R : Type u} [CommRing R]

open CochainComplex

/-- Canonical isomorphism `(mappingCone φ) ⊗ P ≅ mappingCone (φ ⊗ 𝟙 P)`. -/
private lemma units_smul_comp {C : Type*} [Category* C] [Preadditive C]
    {X Y Z : C} (u : ℤˣ) (f : X ⟶ Y) (g : Y ⟶ Z) : (u • f) ≫ g = u • (f ≫ g) :=
  Preadditive.zsmul_comp f g (u : ℤ)

private lemma comp_units_smul {C : Type*} [Category* C] [Preadditive C]
    {X Y Z : C} (u : ℤˣ) (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ (u • g) = u • (f ≫ g) :=
  Preadditive.comp_zsmul f g (u : ℤ)

private lemma units_self_smul {C : Type*} [Category* C] [Preadditive C]
    {X Y : C} (u : ℤˣ) (f : X ⟶ Y) : u • (u • f) = f := by
  rw [smul_smul, Int.units_mul_self, one_smul]

private lemma tensorRight_map_neg_helper {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] {X Y : C} (f : X ⟶ Y) (Z : C) :
    (-f) ▷ Z = -(f ▷ Z) := (tensorRight Z).map_neg

private noncomputable def coneFstV {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p q : ℤ) (hpq : p + 1 = q) :
    (mappingCone φ).X p ⟶ K.X q :=
  (mappingCone.fst φ).1.v p q hpq

@[simp]
private lemma inl_v_coneFstV {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p q : ℤ) (hpq : q + 1 = p) :
    (mappingCone.inl φ).v p q (by omega) ≫ coneFstV φ q p hpq = 𝟙 _ :=
  mappingCone.inl_v_fst_v φ p q hpq

@[simp]
private lemma inl_v_coneFstV_assoc {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p q : ℤ) (hpq : q + 1 = p)
    {Z : C} (g : K.X p ⟶ Z) :
    (mappingCone.inl φ).v p q (by omega) ≫ coneFstV φ q p hpq ≫ g = g := by
  rw [← assoc, inl_v_coneFstV, id_comp]

@[simp]
private lemma inr_f_coneFstV {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p q : ℤ) (hpq : p + 1 = q) :
    (mappingCone.inr φ).f p ≫ coneFstV φ p q hpq = 0 :=
  mappingCone.inr_f_fst_v φ p q hpq

@[simp]
private lemma inr_f_coneFstV_assoc {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p q : ℤ) (hpq : p + 1 = q)
    {Z : C} (g : K.X q ⟶ Z) :
    (mappingCone.inr φ).f p ≫ coneFstV φ p q hpq ≫ g = 0 := by
  rw [← assoc, inr_f_coneFstV, zero_comp]

private lemma d_coneFstV {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) :
    (mappingCone φ).d i j ≫ coneFstV φ j k hjk = -coneFstV φ i j hij ≫ K.d j k :=
  mappingCone.d_fst_v φ i j k hij hjk

private lemma coneFstV_id_X {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p q : ℤ) (hpq : p + 1 = q) :
    coneFstV φ p q hpq ≫ (mappingCone.inl φ).v q p (by omega) +
      (mappingCone.snd φ).v p p (add_zero p) ≫ (mappingCone.inr φ).f p =
      𝟙 ((mappingCone φ).X p) :=
  mappingCone.id_X φ p q hpq

private noncomputable def tensorMappingConeHom
    (P : CochainComplex (ModuleCat.{u} R) ℤ)
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L) :
    (tensorRightCochain P).obj (mappingCone φ) ⟶
      mappingCone ((tensorRightCochain P).map φ) where
  f n :=
    HomologicalComplex.mapBifunctorDesc fun p q hpq =>
      (coneFstV φ p (p + 1) rfl ▷ P.X q) ≫
        ιMapBifunctor K P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) (p + 1) q (n + 1)
          (by change _ + _ = _ at hpq ⊢; omega) ≫
        (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 1) n (by omega) +
      ((mappingCone.snd φ).v p p (add_zero p) ▷ P.X q) ≫
        ιMapBifunctor L P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq ≫
        (mappingCone.inr ((tensorRightCochain P).map φ)).f n
  comm' n n' hnn' := by
    have rfl' : n + 1 = n' := by simpa using hnn'
    subst rfl'
    apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
    have hpq' : p + q = n := hpq
    let F := curriedTensor (ModuleCat.{u} R)
    let c := ComplexShape.up ℤ
    let descF : ∀ m : ℤ, (mapBifunctor (mappingCone φ) P F c).X m ⟶
        (mappingCone ((tensorRightCochain P).map φ)).X m := fun m =>
      HomologicalComplex.mapBifunctorDesc fun p' q' hpq' =>
        (coneFstV φ p' (p' + 1) rfl ▷ P.X q') ≫
          ιMapBifunctor K P F c (p' + 1) q' (m + 1) (by change _ + _ = _ at hpq' ⊢; omega) ≫
          (mappingCone.inl ((tensorRightCochain P).map φ)).v (m + 1) m (by omega) +
        ((mappingCone.snd φ).v p' p' (add_zero p') ▷ P.X q') ≫
          ιMapBifunctor L P F c p' q' m hpq' ≫
          (mappingCone.inr ((tensorRightCochain P).map φ)).f m
    change ιMapBifunctor (mappingCone φ) P F c p q n hpq ≫
        descF n ≫ (mappingCone ((tensorRightCochain P).map φ)).d n (n + 1) =
      ιMapBifunctor (mappingCone φ) P F c p q n hpq ≫
        (mapBifunctor (mappingCone φ) P F c).d n (n + 1) ≫ descF (n + 1)
    rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, Preadditive.add_comp,
      mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add,
      mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc,
      mapBifunctor.d₁_eq _ _ F c (show c.Rel p (p + 1) from rfl) q (n + 1)
        (by change (p + 1) + q = n + 1; omega),
      mapBifunctor.d₂_eq _ _ F c p (show c.Rel q (q + 1) from rfl) (n + 1)
        (by change p + (q + 1) = n + 1; omega)]
    simp only [c, ComplexShape.ε₁, ComplexShape.ε₂, descF, assoc]
    have hD1 := (HomologicalComplex.ι_mapBifunctorDesc (K₁ := mappingCone φ) (K₂ := P) (F := F) (c := c) (j := n + 1)
      (fun p' q' hpq' =>
        (coneFstV φ p' (p' + 1) rfl ▷ P.X q') ≫
          ιMapBifunctor K P F c (p' + 1) q' (n + 1 + 1) (by change _ + _ = _ at hpq' ⊢; omega) ≫
          (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 1 + 1) (n + 1) (by omega) +
        ((mappingCone.snd φ).v p' p' (add_zero p') ▷ P.X q') ≫
          ιMapBifunctor L P F c p' q' (n + 1) hpq' ≫
          (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1))
      (p + 1) q (by change _ + _ = _; omega)).symm
    have hD1' : ιMapBifunctor (mappingCone φ) P F c (p + 1) q (n + 1)
          (by change _ + _ = _; omega) ≫ descF (n + 1) =
        (coneFstV φ (p + 1) (p + 2) (by omega) ▷ P.X q) ≫
          ιMapBifunctor K P F c (p + 2) q (n + 2) (by change _ + _ = _; omega) ≫
          (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 2) (n + 1) (by omega) +
        ((mappingCone.snd φ).v (p + 1) (p + 1) (add_zero _) ▷ P.X q) ≫
          ιMapBifunctor L P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
          (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1) := by
      refine hD1.symm.trans (congrArg (· + _) ?_)
      have he1 : p + 1 + 1 = p + 2 := by omega
      have he2 : n + 1 + 1 = n + 2 := by omega
      have : ∀ (a b : ℤ) (ha : p + 1 + 1 = a) (hb : n + 1 + 1 = b)
          (hab : ComplexShape.π c c c (a, q) = b),
          (coneFstV φ (p + 1) a ha ▷ P.X q) ≫ ιMapBifunctor K P F c a q b hab ≫
            (mappingCone.inl ((tensorRightCochain P).map φ)).v b (n + 1) (by omega) =
          (coneFstV φ (p + 1) (p + 1 + 1) rfl ▷ P.X q) ≫
            ιMapBifunctor K P F c (p + 1 + 1) q (n + 1 + 1) (by change _ + _ = _; omega) ≫
            (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 1 + 1) (n + 1) (by omega) := by
        rintro a b rfl rfl _; rfl
      exact (this (p + 2) (n + 2) he1 he2 _).symm
    have hD2' : ιMapBifunctor (mappingCone φ) P F c p (q + 1) (n + 1)
          (by change _ + _ = _; omega) ≫ descF (n + 1) =
        (coneFstV φ p (p + 1) rfl ▷ P.X (q + 1)) ≫
          ιMapBifunctor K P F c (p + 1) (q + 1) (n + 2) (by change _ + _ = _; omega) ≫
          (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 2) (n + 1) (by omega) +
        ((mappingCone.snd φ).v p p (add_zero _) ▷ P.X (q + 1)) ≫
          ιMapBifunctor L P F c p (q + 1) (n + 1) (by change _ + _ = _; omega) ≫
          (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1) := by
      refine (HomologicalComplex.ι_mapBifunctorDesc (K₁ := mappingCone φ) (K₂ := P)
        (F := F) (c := c) (j := n + 1) _ p (q + 1)
        (by change _ + _ = _; omega)).trans (congrArg (· + _) ?_)
      have : ∀ (b : ℤ) (_ : n + 1 + 1 = b) (hab : ComplexShape.π c c c (p + 1, q + 1) = b),
          (coneFstV φ p (p + 1) rfl ▷ P.X (q + 1)) ≫
            ιMapBifunctor K P F c (p + 1) (q + 1) b hab ≫
            (mappingCone.inl ((tensorRightCochain P).map φ)).v b (n + 1) (by omega) =
          (coneFstV φ p (p + 1) rfl ▷ P.X (q + 1)) ≫
            ιMapBifunctor K P F c (p + 1) (q + 1) (n + 1 + 1) (by change _ + _ = _; omega) ≫
            (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 1 + 1) (n + 1) (by omega) := by
        rintro b rfl _; rfl
      exact (this (n + 2) (by omega) _).symm
    have hRHS :
        ((curriedTensor (ModuleCat.{u} R)).map ((mappingCone φ).d p (p + 1))).app (P.X q) ≫
          (ιMapBifunctor (mappingCone φ) P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
            descF (n + 1)) +
        (p.negOnePow •
          (((curriedTensor (ModuleCat.{u} R)).obj ((mappingCone φ).X p)).map (P.d q (q + 1)) ≫
            (ιMapBifunctor (mappingCone φ) P F c p (q + 1) (n + 1) (by change _ + _ = _; omega) ≫
              descF (n + 1)))) =
        (((mappingCone φ).d p (p + 1) ≫ coneFstV φ (p + 1) (p + 2) (by omega)) ▷ P.X q) ≫
          ιMapBifunctor K P F c (p + 2) q (n + 2) (by change _ + _ = _; omega) ≫
          (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 2) (n + 1) (by omega) +
        (((mappingCone φ).d p (p + 1) ≫ (mappingCone.snd φ).v (p + 1) (p + 1) (add_zero _)) ▷ P.X q) ≫
          ιMapBifunctor L P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
          (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1) +
        (p.negOnePow •
          ((coneFstV φ p (p + 1) rfl ▷ P.X q) ≫ (K.X (p + 1) ◁ P.d q (q + 1)) ≫
            ιMapBifunctor K P F c (p + 1) (q + 1) (n + 2) (by change _ + _ = _; omega) ≫
            (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 2) (n + 1) (by omega)) +
         p.negOnePow •
          (((mappingCone.snd φ).v p p (add_zero _) ▷ P.X q) ≫ (L.X p ◁ P.d q (q + 1)) ≫
            ιMapBifunctor L P F c p (q + 1) (n + 1) (by change _ + _ = _; omega) ≫
            (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1))) := by
      rw [hD1', hD2']
      simp only [curriedTensor_map_app, curriedTensor_obj_map, Preadditive.comp_add, smul_add,
        ← comp_whiskerRight_assoc, MonoidalCategory.whisker_exchange_assoc, add_assoc]
    have hR0 : ((TotalComplexShape.ε₁ c c c (p, q) •
          ((F.map ((mappingCone φ).d p (p + 1))).app (P.X q) ≫
            ιMapBifunctor (mappingCone φ) P F c (p + 1) q (n + 1)
              (by change _ + _ = _; omega))) ≫ descF (n + 1)) +
        ((TotalComplexShape.ε₂ c c c (p, q) •
          ((F.obj ((mappingCone φ).X p)).map (P.d q (q + 1)) ≫
            ιMapBifunctor (mappingCone φ) P F c p (q + 1) (n + 1)
              (by change _ + _ = _; omega))) ≫ descF (n + 1)) =
        ((F.map ((mappingCone φ).d p (p + 1))).app (P.X q) ≫
          (ιMapBifunctor (mappingCone φ) P F c (p + 1) q (n + 1)
            (by change _ + _ = _; omega) ≫ descF (n + 1))) +
        (p.negOnePow •
          ((F.obj ((mappingCone φ).X p)).map (P.d q (q + 1)) ≫
            (ιMapBifunctor (mappingCone φ) P F c p (q + 1) (n + 1)
              (by change _ + _ = _; omega) ≫ descF (n + 1)))) := by
      have hε1 : TotalComplexShape.ε₁ c c c (p, q) = 1 := rfl
      have hε2 : TotalComplexShape.ε₂ c c c (p, q) = p.negOnePow := rfl
      rw [hε1, hε2, one_smul, units_smul_comp, assoc, assoc]
    refine Eq.trans ?_ (hR0.trans hRHS).symm
    have hlinr := (mappingCone.inr ((tensorRightCochain P).map φ)).comm n (n + 1)
    have hLHS1 :
        ιMapBifunctor K P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
          (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 1) n (by omega) ≫
          (mappingCone ((tensorRightCochain P).map φ)).d n (n + 1) =
        -((K.d (p + 1) (p + 2) ▷ P.X q) ≫
            ιMapBifunctor K P F c (p + 2) q (n + 2) (by change _ + _ = _; omega) ≫
            (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 2) (n + 1) (by omega)) -
        ((p + 1).negOnePow •
          ((K.X (p + 1) ◁ P.d q (q + 1)) ≫
            ιMapBifunctor K P F c (p + 1) (q + 1) (n + 2) (by change _ + _ = _; omega) ≫
            (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 2) (n + 1) (by omega))) +
        ((φ.f (p + 1) ▷ P.X q) ≫
          ιMapBifunctor L P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
          (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1)) := by
      refine (congrArg (ιMapBifunctor K P F c (p + 1) q (n + 1)
          (by change _ + _ = _; omega) ≫ ·)
        ((mappingCone.inl_v_d ((tensorRightCochain P).map φ)
          (n + 1) n (n + 2) (by omega) (by omega)).trans
          ((sub_eq_add_neg _ _).trans (add_comm _ _)))).trans ?_
      have hdK : ιMapBifunctor K P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
          (mapBifunctor K P F c).d (n + 1) (n + 2) =
          (K.d (p + 1) (p + 2) ▷ P.X q) ≫
            ιMapBifunctor K P F c (p + 2) q (n + 2) (by change _ + _ = _; omega) +
          (p + 1).negOnePow • ((K.X (p + 1) ◁ P.d q (q + 1)) ≫
            ιMapBifunctor K P F c (p + 1) (q + 1) (n + 2) (by change _ + _ = _; omega)) := by
        rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
          mapBifunctor.d₁_eq _ _ F c (show c.Rel (p + 1) (p + 2) by change (p + 1) + 1 = p + 2; omega)
            q (n + 2) (by change _ + _ = _; omega),
          mapBifunctor.d₂_eq _ _ F c (p + 1) (show c.Rel q (q + 1) from rfl)
            (n + 2) (by change _ + _ = _; omega)]
        have h1e : ComplexShape.ε₁ c c c (p + 1, q) = 1 := rfl
        have h2e : ComplexShape.ε₂ c c c (p + 1, q) = (p + 1).negOnePow := rfl
        rw [h1e, h2e, one_smul]; rfl
      have hφK : ιMapBifunctor K P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
          (((tensorRightCochain P).map φ).f (n + 1)) =
          (φ.f (p + 1) ▷ P.X q) ≫
            ιMapBifunctor L P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) :=
        (ι_mapBifunctorMap φ (𝟙 P) F c (p + 1) q (n + 1) (by change _ + _ = _; omega)).trans
          (congrArg (· ≫ _) ((congrArg ((φ.f (p + 1) ▷ P.X q) ≫ ·)
            (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)))
      refine (Preadditive.comp_add _ _ _ _ _ _).trans ?_
      have h1' : ιMapBifunctor K P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
          (-(((tensorRightCochain P).obj K).d (n + 1) (n + 2) ≫
            (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 2) (n + 1) (by omega))) =
          -((K.d (p + 1) (p + 2) ▷ P.X q) ≫
            ιMapBifunctor K P F c (p + 2) q (n + 2) (by change _ + _ = _; omega) ≫
            (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 2) (n + 1) (by omega)) -
          ((p + 1).negOnePow • ((K.X (p + 1) ◁ P.d q (q + 1)) ≫
            ιMapBifunctor K P F c (p + 1) (q + 1) (n + 2) (by change _ + _ = _; omega) ≫
            (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 2) (n + 1) (by omega))) := by
        have hneg : ιMapBifunctor K P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
            (((tensorRightCochain P).obj K).d (n + 1) (n + 2) ≫
              (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 2) (n + 1) (by omega)) =
            ((K.d (p + 1) (p + 2) ▷ P.X q) ≫
              ιMapBifunctor K P F c (p + 2) q (n + 2) (by change _ + _ = _; omega) ≫
              (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 2) (n + 1) (by omega)) +
            ((p + 1).negOnePow • ((K.X (p + 1) ◁ P.d q (q + 1)) ≫
              ιMapBifunctor K P F c (p + 1) (q + 1) (n + 2) (by change _ + _ = _; omega) ≫
              (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 2) (n + 1) (by omega))) := by
          let gInl : (mapBifunctor K P F c).X (n + 2) ⟶
              (mappingCone ((tensorRightCochain P).map φ)).X (n + 1) :=
            (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 2) (n + 1) (by omega)
          exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ gInl) hdK)).trans
            ((Preadditive.add_comp _ _ _ _ _ gInl).trans
              (congrArg₂ (· + ·) (Category.assoc _ _ gInl)
                ((units_smul_comp _ _ gInl).trans (congrArg _ (Category.assoc _ _ gInl)))))
        refine ((Preadditive.comp_neg _ _).trans (congrArg Neg.neg hneg)).trans ?_
        rw [neg_add, sub_eq_add_neg]
      have h2' : ιMapBifunctor K P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
          ((tensorRightCochain P).map φ).f (n + 1) ≫
          (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1) =
          (φ.f (p + 1) ▷ P.X q) ≫
            ιMapBifunctor L P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
            (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1) :=
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hφK)).trans (Category.assoc _ _ _)
      exact congrArg₂ (· + ·) h1' h2'
    have hLHS2 :
        ιMapBifunctor L P F c p q n hpq ≫
          (mappingCone.inr ((tensorRightCochain P).map φ)).f n ≫
          (mappingCone ((tensorRightCochain P).map φ)).d n (n + 1) =
        ((L.d p (p + 1) ▷ P.X q) ≫
            ιMapBifunctor L P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
            (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1)) +
        (p.negOnePow •
          ((L.X p ◁ P.d q (q + 1)) ≫
            ιMapBifunctor L P F c p (q + 1) (n + 1) (by change _ + _ = _; omega) ≫
            (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1))) := by
      refine (congrArg (ιMapBifunctor L P F c p q n hpq ≫ ·) hlinr).trans ?_
      have hdL : ιMapBifunctor L P F c p q n hpq ≫ (mapBifunctor L P F c).d n (n + 1) =
          (L.d p (p + 1) ▷ P.X q) ≫
            ιMapBifunctor L P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) +
          p.negOnePow • ((L.X p ◁ P.d q (q + 1)) ≫
            ιMapBifunctor L P F c p (q + 1) (n + 1) (by change _ + _ = _; omega)) := by
        rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
          mapBifunctor.d₁_eq _ _ F c (show c.Rel p (p + 1) from rfl)
            q (n + 1) (by change _ + _ = _; omega),
          mapBifunctor.d₂_eq _ _ F c p (show c.Rel q (q + 1) from rfl)
            (n + 1) (by change _ + _ = _; omega)]
        have h1e : ComplexShape.ε₁ c c c (p, q) = 1 := rfl
        have h2e : ComplexShape.ε₂ c c c (p, q) = p.negOnePow := rfl
        rw [h1e, h2e, one_smul]; rfl
      have hst : ιMapBifunctor L P F c p q n hpq ≫
          ((mapBifunctor L P F c).d n (n + 1) ≫
            (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1)) =
          ((L.d p (p + 1) ▷ P.X q) ≫
              ιMapBifunctor L P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
              (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1)) +
          (p.negOnePow •
            ((L.X p ◁ P.d q (q + 1)) ≫
              ιMapBifunctor L P F c p (q + 1) (n + 1) (by change _ + _ = _; omega) ≫
              (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1))) := by
        let gInr : (mapBifunctor L P F c).X (n + 1) ⟶
            (mappingCone ((tensorRightCochain P).map φ)).X (n + 1) :=
          (mappingCone.inr ((tensorRightCochain P).map φ)).f (n + 1)
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ gInr) hdL)).trans
          ((Preadditive.add_comp _ _ _ _ _ gInr).trans
            (congrArg₂ (· + ·) (Category.assoc _ _ gInr)
              ((units_smul_comp _ _ gInr).trans (congrArg _ (Category.assoc _ _ gInr)))))
      exact hst
    have hLtot :
        (coneFstV φ p (p + 1) rfl ▷ P.X q) ≫
          ((ιMapBifunctor K P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
            (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 1) n (by omega)) ≫
            (mappingCone ((tensorRightCochain P).map φ)).d n (n + 1)) +
        ((mappingCone.snd φ).v p p (add_zero p) ▷ P.X q) ≫
          ((ιMapBifunctor L P F c p q n hpq ≫
            (mappingCone.inr ((tensorRightCochain P).map φ)).f n) ≫
            (mappingCone ((tensorRightCochain P).map φ)).d n (n + 1)) =
        (coneFstV φ p (p + 1) rfl ▷ P.X q) ≫
          (ιMapBifunctor K P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
            (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 1) n (by omega) ≫
            (mappingCone ((tensorRightCochain P).map φ)).d n (n + 1)) +
        ((mappingCone.snd φ).v p p (add_zero p) ▷ P.X q) ≫
          (ιMapBifunctor L P F c p q n hpq ≫
            (mappingCone.inr ((tensorRightCochain P).map φ)).f n ≫
            (mappingCone ((tensorRightCochain P).map φ)).d n (n + 1)) :=
      congrArg₂ (· + ·) (congrArg _ (Category.assoc _ _ _)) (congrArg _ (Category.assoc _ _ _))
    refine hLtot.trans ?_
    rw [hLHS1, hLHS2, d_coneFstV φ p (p + 1) (p + 2) rfl (by omega),
      mappingCone.d_snd_v φ p (p + 1) rfl, Int.negOnePow_succ]
    change _ = _ +
      ((coneFstV φ p (p + 1) rfl ≫ φ.f (p + 1) +
        (mappingCone.snd φ).v p p (add_zero p) ≫ L.d p (p + 1)) ▷ P.X q ≫ _ ≫ _) + _
    simp only [Preadditive.comp_add, Preadditive.comp_neg,
      Preadditive.neg_comp, MonoidalPreadditive.add_whiskerRight,
      tensorRight_map_neg_helper, Preadditive.add_comp, comp_units_smul,
      Units.neg_smul, comp_whiskerRight_assoc, sub_eq_add_neg, neg_neg,
      add_assoc]
    abel

private noncomputable def tensorMappingConeInvX
    (P : CochainComplex (ModuleCat.{u} R) ℤ)
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L) (n : ℤ) :
    (mappingCone ((tensorRightCochain P).map φ)).X n ⟶
      ((tensorRightCochain P).obj (mappingCone φ)).X n :=
  (mappingCone.fst ((tensorRightCochain P).map φ)).1.v n (n + 1) rfl ≫
    HomologicalComplex.mapBifunctorDesc (fun p' q hpq =>
      ((mappingCone.inl φ).v p' (p' - 1) (by omega) ▷ P.X q) ≫
        ιMapBifunctor (mappingCone φ) P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)
          (p' - 1) q n (by change _ + _ = _ at hpq ⊢; omega)) +
  (mappingCone.snd ((tensorRightCochain P).map φ)).v n n (add_zero n) ≫
    HomologicalComplex.mapBifunctorDesc (fun p q hpq =>
      ((mappingCone.inr φ).f p ▷ P.X q) ≫
        ιMapBifunctor (mappingCone φ) P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq)

private noncomputable def tensorMappingConeIso
    (P : CochainComplex (ModuleCat.{u} R) ℤ)
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L) :
    (tensorRightCochain P).obj (mappingCone φ) ≅
      mappingCone ((tensorRightCochain P).map φ) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n =>
    { hom := (tensorMappingConeHom P φ).f n
      inv := tensorMappingConeInvX P φ n
      hom_inv_id := ?_
      inv_hom_id := ?_ }) (fun n n' h => (tensorMappingConeHom P φ).comm n n')
  · apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
    refine (Eq.trans ?_ (Category.comp_id _).symm)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ tensorMappingConeInvX P φ n)
      (HomologicalComplex.ι_mapBifunctorDesc _ _ _ _))).trans ?_
    let cφ := (tensorRightCochain P).map φ
    let d1 : ((tensorRightCochain P).obj K).X (n + 1) ⟶
        ((tensorRightCochain P).obj (mappingCone φ)).X n :=
      HomologicalComplex.mapBifunctorDesc fun p' q' hpq' =>
        ((mappingCone.inl φ).v p' (p' - 1) (by omega) ▷ P.X q') ≫
          ιMapBifunctor (mappingCone φ) P (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.up ℤ) (p' - 1) q' n (by change _ + _ = _ at hpq' ⊢; omega)
    let d2 : ((tensorRightCochain P).obj L).X n ⟶
        ((tensorRightCochain P).obj (mappingCone φ)).X n :=
      HomologicalComplex.mapBifunctorDesc fun p' q' hpq' =>
        ((mappingCone.inr φ).f p' ▷ P.X q') ≫
          ιMapBifunctor (mappingCone φ) P (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.up ℤ) p' q' n hpq'
    have hinv_eq : tensorMappingConeInvX P φ n =
        coneFstV cφ n (n + 1) rfl ≫ d1 + (mappingCone.snd cφ).v n n (add_zero n) ≫ d2 := rfl
    have hL : (mappingCone.inl cφ).v (n + 1) n (by omega) ≫ tensorMappingConeInvX P φ n = d1 := by
      rw [hinv_eq, Preadditive.comp_add, inl_v_coneFstV_assoc,
        mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero]
    have hR : (mappingCone.inr cφ).f n ≫ tensorMappingConeInvX P φ n = d2 := by
      rw [hinv_eq, Preadditive.comp_add, inr_f_coneFstV_assoc, zero_add,
        mappingCone.inr_f_snd_v_assoc]
    refine (Preadditive.add_comp _ _ _ _ _ _).trans ?_
    have ha : ((coneFstV φ p (p + 1) rfl ▷ P.X q) ≫
        ιMapBifunctor K P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) (p + 1) q (n + 1)
          (by change _ + _ = _ at hpq ⊢; omega) ≫
        (mappingCone.inl cφ).v (n + 1) n (by omega)) ≫ tensorMappingConeInvX P φ n =
        ((coneFstV φ p (p + 1) rfl ≫ (mappingCone.inl φ).v (p + 1) p (by omega)) ▷ P.X q) ≫
          ιMapBifunctor (mappingCone φ) P (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.up ℤ) p q n hpq := by
      let w1 := coneFstV φ p (p + 1) rfl ▷ P.X q
      refine ((Category.assoc _ _ _).trans (congrArg (w1 ≫ ·)
        (((Category.assoc _ _ _).trans (congrArg _ hL)).trans
          (HomologicalComplex.ι_mapBifunctorDesc _ (p + 1) q _)))).trans ?_
      have h1 : ∀ (p₀ : ℤ) (_ : p + 1 - 1 = p₀)
          (hpq₀ : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
            (ComplexShape.up ℤ) (p₀, q) = n),
          ((mappingCone.inl φ).v (p + 1) p₀ (by omega) ▷ P.X q) ≫
            ιMapBifunctor (mappingCone φ) P (curriedTensor (ModuleCat.{u} R))
              (ComplexShape.up ℤ) p₀ q n hpq₀ =
          ((mappingCone.inl φ).v (p + 1) p (by omega) ▷ P.X q) ≫
            ιMapBifunctor (mappingCone φ) P (curriedTensor (ModuleCat.{u} R))
              (ComplexShape.up ℤ) p q n hpq := by
        rintro p₀ hp₀ hpq₀; cases (show p₀ = p by omega); rfl
      exact (congrArg (w1 ≫ ·) (h1 (p + 1 - 1) rfl _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (MonoidalCategory.comp_whiskerRight _ _ (P.X q)).symm))
    have hb : (((mappingCone.snd φ).v p p (add_zero p) ▷ P.X q) ≫
        ιMapBifunctor L P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq ≫
        (mappingCone.inr cφ).f n) ≫ tensorMappingConeInvX P φ n =
        (((mappingCone.snd φ).v p p (add_zero p) ≫ (mappingCone.inr φ).f p) ▷ P.X q) ≫
          ιMapBifunctor (mappingCone φ) P (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.up ℤ) p q n hpq := by
      let w2 := (mappingCone.snd φ).v p p (add_zero p) ▷ P.X q
      refine ((Category.assoc _ _ _).trans (congrArg (w2 ≫ ·)
        (((Category.assoc _ _ _).trans (congrArg _ hR)).trans
          (HomologicalComplex.ι_mapBifunctorDesc _ p q hpq)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (MonoidalCategory.comp_whiskerRight _ _ (P.X q)).symm)
    refine (congrArg₂ (· + ·) ha hb).trans ((Preadditive.add_comp _ _ _ _ _ _).symm.trans ?_)
    rw [← MonoidalPreadditive.add_whiskerRight, coneFstV_id_X φ p (p + 1) rfl,
      id_whiskerRight, id_comp]
  · let cφ := (tensorRightCochain P).map φ
    let d1 : ((tensorRightCochain P).obj K).X (n + 1) ⟶
        ((tensorRightCochain P).obj (mappingCone φ)).X n :=
      HomologicalComplex.mapBifunctorDesc fun p' q' hpq' =>
        ((mappingCone.inl φ).v p' (p' - 1) (by omega) ▷ P.X q') ≫
          ιMapBifunctor (mappingCone φ) P (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.up ℤ) (p' - 1) q' n (by change _ + _ = _ at hpq' ⊢; omega)
    let d2 : ((tensorRightCochain P).obj L).X n ⟶
        ((tensorRightCochain P).obj (mappingCone φ)).X n :=
      HomologicalComplex.mapBifunctorDesc fun p' q' hpq' =>
        ((mappingCone.inr φ).f p' ▷ P.X q') ≫
          ιMapBifunctor (mappingCone φ) P (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.up ℤ) p' q' n hpq'
    have hinv_eq : tensorMappingConeInvX P φ n =
        coneFstV cφ n (n + 1) rfl ≫ d1 + (mappingCone.snd cφ).v n n (add_zero n) ≫ d2 := rfl
    apply mappingCone.ext_from _ (n + 1) n rfl
    · have hL : (mappingCone.inl cφ).v (n + 1) n (by omega) ≫ tensorMappingConeInvX P φ n = d1 := by
        rw [hinv_eq, Preadditive.comp_add, inl_v_coneFstV_assoc,
          mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero]
      rw [comp_id, ← assoc, hL]
      apply HomologicalComplex.mapBifunctor.hom_ext; intro p' q hpq
      let u1 := (mappingCone.inl φ).v p' (p' - 1) (by omega) ▷ P.X q
      refine ((HomologicalComplex.ι_mapBifunctorDesc_assoc _ p' q hpq _).trans
        ((Category.assoc _ _ _).trans (congrArg (u1 ≫ ·)
          (HomologicalComplex.ι_mapBifunctorDesc (K₁ := mappingCone φ) (K₂ := P)
            (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.up ℤ) (j := n)
            _ (p' - 1) q _)))).trans ?_
      dsimp only [u1]
      simp only [Preadditive.comp_add, ← comp_whiskerRight_assoc,
        mappingCone.inl_v_snd_v, MonoidalPreadditive.zero_whiskerRight, zero_comp, add_zero]
      have h2 : ∀ (p₁ : ℤ) (_ : p' - 1 + 1 = p₁)
          (hpq₁ : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
            (ComplexShape.up ℤ) (p₁, q) = n + 1),
          (((mappingCone.inl φ).v p' (p' - 1) (by omega) ≫
            coneFstV φ (p' - 1) p₁ (by omega)) ▷ P.X q) ≫
            ιMapBifunctor K P (curriedTensor (ModuleCat.{u} R))
              (ComplexShape.up ℤ) p₁ q (n + 1) hpq₁ =
          ιMapBifunctor K P (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.up ℤ) p' q (n + 1) hpq := by
        rintro p₁ hp₁ hpq₁; obtain rfl : p₁ = p' := by omega
        rw [inl_v_coneFstV, id_whiskerRight, id_comp]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (h2 (p' - 1 + 1) rfl _))
    · have hR : (mappingCone.inr cφ).f n ≫ tensorMappingConeInvX P φ n = d2 := by
        rw [hinv_eq, Preadditive.comp_add, inr_f_coneFstV_assoc, zero_add,
          mappingCone.inr_f_snd_v_assoc]
      rw [comp_id, ← assoc, hR]
      apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
      let u2 := (mappingCone.inr φ).f p ▷ P.X q
      refine ((HomologicalComplex.ι_mapBifunctorDesc_assoc _ p q hpq _).trans
        ((Category.assoc _ _ _).trans (congrArg (u2 ≫ ·)
          (HomologicalComplex.ι_mapBifunctorDesc (K₁ := mappingCone φ) (K₂ := P)
            (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.up ℤ) (j := n)
            _ p q hpq)))).trans ?_
      dsimp only [u2]
      simp only [Preadditive.comp_add, ← comp_whiskerRight_assoc, inr_f_coneFstV,
        mappingCone.inr_f_snd_v, MonoidalPreadditive.zero_whiskerRight, id_whiskerRight,
        zero_comp, id_comp, zero_add]

private lemma tensorRight_mapTriangle_mappingCone
    [HasDerivedCategory.{w₂} (ModuleCat.{u} R)]
    (P : CochainComplex (ModuleCat.{u} R) ℤ)
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L) :
    ((tensorRightCochain P ⋙ DerivedCategory.Q).mapTriangle.obj (mappingCone.triangle φ)) ∈
      distTriang (DerivedCategory (ModuleCat.{u} R)) := by
  have hmem : DerivedCategory.Q.mapTriangle.obj
      (mappingCone.triangle ((tensorRightCochain P).map φ)) ∈
      distTriang (DerivedCategory (ModuleCat.{u} R)) :=
    DerivedCategory.mappingCone_triangle_distinguished _
  refine isomorphic_distinguished _ hmem _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (DerivedCategory.Q.mapIso (tensorMappingConeIso P φ))
    (by
      change DerivedCategory.Q.map ((tensorRightCochain P).map φ) ≫ 𝟙 _ =
        𝟙 _ ≫ DerivedCategory.Q.map ((tensorRightCochain P).map φ)
      rw [comp_id, id_comp]) ?_ ?_
  · change DerivedCategory.Q.map ((tensorRightCochain P).map (mappingCone.inr φ)) ≫
        DerivedCategory.Q.map (tensorMappingConeIso P φ).hom =
      𝟙 _ ≫ DerivedCategory.Q.map (mappingCone.inr ((tensorRightCochain P).map φ))
    rw [id_comp, ← DerivedCategory.Q.map_comp]
    congr 1
    refine HomologicalComplex.Hom.ext (funext fun n => ?_)
    apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
    have hm : ιMapBifunctor L P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq ≫
        ((tensorRightCochain P).map (mappingCone.inr φ)).f n =
        ((mappingCone.inr φ).f p ▷ P.X q) ≫
          ιMapBifunctor (mappingCone φ) P (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.up ℤ) p q n hpq :=
      (ι_mapBifunctorMap (mappingCone.inr φ) (𝟙 P) (curriedTensor (ModuleCat.{u} R))
        (ComplexShape.up ℤ) p q n hpq).trans
        (congrArg (· ≫ _) ((congrArg (((mappingCone.inr φ).f p ▷ P.X q) ≫ ·)
          ((tensorLeft _).map_id (P.X q))).trans (Category.comp_id _)))
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm)).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (((mappingCone.inr φ).f p ▷ P.X q) ≫ ·)
      (HomologicalComplex.ι_mapBifunctorDesc (K₁ := mappingCone φ) (K₂ := P)
        (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.up ℤ) (j := n)
        _ p q hpq))).trans ?_
    simp only [Preadditive.comp_add, ← comp_whiskerRight_assoc,
      inr_f_coneFstV, mappingCone.inr_f_snd_v,
      MonoidalPreadditive.zero_whiskerRight, id_whiskerRight, zero_comp, id_comp, zero_add]
  · change (DerivedCategory.Q.map ((tensorRightCochain P).map (mappingCone.triangle φ).mor₃) ≫
        ((tensorRightCochain P ⋙ DerivedCategory.Q).commShiftIso (1 : ℤ)).hom.app K) ≫
        (𝟙 _)⟦(1 : ℤ)⟧' =
      DerivedCategory.Q.map (tensorMappingConeIso P φ).hom ≫
        (DerivedCategory.Q.map (mappingCone.triangle ((tensorRightCochain P).map φ)).mor₃ ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app ((tensorRightCochain P).obj K))
    refine ((congrArg (_ ≫ ·) ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map_id _)).trans
      (Category.comp_id _)).trans ?_
    rw [Functor.commShiftIso_comp_hom_app]
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (DerivedCategory.Q.map_comp _ _).symm)).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (DerivedCategory.Q.map_comp _ _).symm)).symm)
    congr 2
    refine HomologicalComplex.Hom.ext (funext fun n => ?_)
    apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
    have hpq' : p + q = n := hpq
    let F := curriedTensor (ModuleCat.{u} R)
    let c := ComplexShape.up ℤ
    have hL1 : ιMapBifunctor (mappingCone φ) P F c p q n hpq ≫
        (((tensorRightCochain P).map (mappingCone.triangle φ).mor₃).f n ≫
          (((tensorRightCochain P).commShiftIso (1 : ℤ)).hom.app K).f n) =
        (((mappingCone.triangle φ).mor₃.f p) ▷ P.X q) ≫
          ιMapBifunctor K P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) := by
      have hm' : ιMapBifunctor (mappingCone φ) P F c p q n hpq ≫
          ((tensorRightCochain P).map (mappingCone.triangle φ).mor₃).f n =
          (((mappingCone.triangle φ).mor₃.f p) ▷ P.X q) ≫
            ιMapBifunctor (K⟦(1 : ℤ)⟧) P F c p q n hpq :=
        (ι_mapBifunctorMap (mappingCone.triangle φ).mor₃ (𝟙 P) F c p q n hpq).trans
          (congrArg (· ≫ ιMapBifunctor (K⟦(1 : ℤ)⟧) P F c p q n hpq)
            ((congrArg (((mappingCone.triangle φ).mor₃.f p ▷ P.X q) ≫ ·)
              ((tensorLeft _).map_id (P.X q))).trans (Category.comp_id _)))
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm')).trans ?_
      have hs := CochainComplex.ι_mapBifunctorShift₁Iso_hom_f K P F 1 p q n hpq'
        (p + 1) (n + 1) rfl rfl
      have h1 : (K.shiftFunctorObjXIso 1 p (p + 1) rfl).hom = 𝟙 (K.X (p + 1)) :=
        congrArg Iso.hom (HomologicalComplex.XIsoOfEq_rfl _ _)
      have h2 : ((CochainComplex.mapBifunctor K P F).shiftFunctorObjXIso 1 n (n + 1) rfl).inv =
          𝟙 _ := congrArg Iso.inv (HomologicalComplex.XIsoOfEq_rfl _ _)
      have hs' : ιMapBifunctor (K⟦(1 : ℤ)⟧) P F c p q n hpq ≫
          (((tensorRightCochain P).commShiftIso (1 : ℤ)).hom.app K).f n =
          ιMapBifunctor K P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) :=
        hs.trans (by
          rw [h1, h2]
          exact ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _)).trans
            (Category.comp_id _))
      exact (Category.assoc _ _ _).trans (congrArg (((mappingCone.triangle φ).mor₃.f p ▷ P.X q) ≫ ·) hs')
    have hR1 : ιMapBifunctor (mappingCone φ) P F c p q n hpq ≫
        ((tensorMappingConeIso P φ).hom.f n ≫
          (mappingCone.triangle ((tensorRightCochain P).map φ)).mor₃.f n) =
        -(coneFstV φ p (p + 1) rfl ▷ P.X q) ≫
          ιMapBifunctor K P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) := by
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (HomologicalComplex.ι_mapBifunctorDesc _ p q hpq))).trans ?_
      have hz : (((tensorRightCochain P).obj K).shiftFunctorObjXIso 1 n (n + 1) rfl).inv =
          𝟙 _ := congrArg Iso.inv (HomologicalComplex.XIsoOfEq_rfl _ _)
      have ht1 : (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 1) n (by omega) ≫
          (mappingCone.triangle ((tensorRightCochain P).map φ)).mor₃.f n = -𝟙 _ :=
        (mappingCone.inl_v_triangle_mor₃_f ((tensorRightCochain P).map φ) (n + 1) n
          (by omega)).trans (congrArg Neg.neg hz)
      have ht2 := mappingCone.inr_f_triangle_mor₃_f ((tensorRightCochain P).map φ) n
      refine (Preadditive.add_comp _ _ _ _ _ _).trans ?_
      have ha' : ((coneFstV φ p (p + 1) rfl ▷ P.X q) ≫
          ιMapBifunctor K P F c (p + 1) q (n + 1) (by change _ + _ = _; omega) ≫
          (mappingCone.inl ((tensorRightCochain P).map φ)).v (n + 1) n (by omega)) ≫
          (mappingCone.triangle ((tensorRightCochain P).map φ)).mor₃.f n =
          -((coneFstV φ p (p + 1) rfl ▷ P.X q) ≫
            ιMapBifunctor K P F c (p + 1) q (n + 1) (by change _ + _ = _; omega)) := by
        refine ((Category.assoc _ _ _).trans (congrArg _
          ((Category.assoc _ _ _).trans (congrArg _ ht1)))).trans ?_
        exact (congrArg ((coneFstV φ p (p + 1) rfl ▷ P.X q) ≫ ·)
          ((Preadditive.comp_neg _ _).trans (congrArg Neg.neg (Category.comp_id _)))).trans
          (Preadditive.comp_neg _ _)
      have hb' : (((mappingCone.snd φ).v p p (add_zero p) ▷ P.X q) ≫
          ιMapBifunctor L P F c p q n hpq ≫
          (mappingCone.inr ((tensorRightCochain P).map φ)).f n) ≫
          (mappingCone.triangle ((tensorRightCochain P).map φ)).mor₃.f n = 0 := by
        refine ((Category.assoc _ _ _).trans (congrArg _
          ((Category.assoc _ _ _).trans (congrArg _ ht2)))).trans ?_
        exact (congrArg (((mappingCone.snd φ).v p p (add_zero p) ▷ P.X q) ≫ ·)
          Limits.comp_zero).trans Limits.comp_zero
      exact (congrArg₂ (· + ·) ha' hb').trans (add_zero _)
    refine hL1.trans (Eq.trans ?_ hR1.symm)
    have hmor₃ : (mappingCone.triangle φ).mor₃.f p = -coneFstV φ p (p + 1) rfl := by
      apply mappingCone.ext_from φ (p + 1) p rfl
      · have hz : (K.shiftFunctorObjXIso 1 p (p + 1) rfl).inv = 𝟙 _ :=
          congrArg Iso.inv (HomologicalComplex.XIsoOfEq_rfl _ _)
        exact ((mappingCone.inl_v_triangle_mor₃_f φ (p + 1) p (by omega)).trans
          (congrArg Neg.neg hz)).trans
          ((Preadditive.comp_neg _ _).trans (congrArg Neg.neg
            (inl_v_coneFstV φ (p + 1) p rfl))).symm
      · exact (mappingCone.inr_f_triangle_mor₃_f φ p).trans
          ((Preadditive.comp_neg _ _).trans ((congrArg Neg.neg (inr_f_coneFstV φ p (p + 1) rfl)).trans neg_zero)).symm
    have hnw : ((mappingCone.triangle φ).mor₃.f p) ▷ P.X q = -(coneFstV φ p (p + 1) rfl ▷ P.X q) :=
      (congrArg (· ▷ P.X q) hmor₃).trans (tensorRight_map_neg_helper _ _)
    exact (congrArg (· ≫ _) hnw).trans (Preadditive.neg_comp _ _)

private lemma isTriangulated_of_lifting_tensorRight
    [HasDerivedCategory.{w₂} (ModuleCat.{u} R)]
    (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (TM : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R))
    [TM.CommShift ℤ]
    (lift : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
      (tensorRightCochain P ⋙ DerivedCategory.Q) TM)
    [NatTrans.CommShift lift.iso.hom ℤ] :
    TM.IsTriangulated where
  map_distinguished T hT := by
    rw [DerivedCategory.Qh.distTriang_iff] at hT
    obtain ⟨T₁, e₁, hT₁⟩ := hT
    obtain ⟨K, L, φ, ⟨e₂⟩⟩ := hT₁
    let eQ : DerivedCategory.Qh.mapTriangle.obj (mappingCone.triangleh φ) ≅
        DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle φ) :=
      (Functor.mapTriangleCompIso (HomotopyCategory.quotient _ _) DerivedCategory.Qh).symm.app (mappingCone.triangle φ) ≪≫
        (Functor.mapTriangleIso (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R))).app
          (mappingCone.triangle φ)
    let eT : T ≅ DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle φ) :=
      e₁ ≪≫ DerivedCategory.Qh.mapTriangle.mapIso e₂ ≪≫ eQ
    let eMap : TM.mapTriangle.obj T ≅
        (tensorRightCochain P ⋙ DerivedCategory.Q).mapTriangle.obj (mappingCone.triangle φ) :=
      TM.mapTriangle.mapIso eT ≪≫
        (DerivedCategory.Q.mapTriangleCompIso TM).symm.app (mappingCone.triangle φ) ≪≫
        (Functor.mapTriangleIso lift.iso).app (mappingCone.triangle φ)
    exact isomorphic_distinguished _ (tensorRight_mapTriangle_mappingCone P φ) _ eMap

/-- Canonical isomorphism `K ⊗ (single a N) ≅ ((tensorRight N).map K)⟦-a⟧`, natural in `K`. -/
private noncomputable def tensorRightSingleNatIso
    (N : ModuleCat.{u} R) (a : ℤ) :
    tensorRightCochain ((CochainComplex.singleFunctor (ModuleCat.{u} R) a).obj N) ≅
      (tensorRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-a) :=
  let S := (CochainComplex.singleFunctor (ModuleCat.{u} R) a).obj N
  let F := curriedTensor (ModuleCat.{u} R)
  let c := ComplexShape.up ℤ
  let homF : ∀ (K : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ),
      (mapBifunctor K S F c).X m ⟶ K.X (m + -a) ⊗ N := fun K m =>
    HomologicalComplex.mapBifunctorDesc fun p q hpq =>
      if hq : q = a then
        (a * m).negOnePow •
          (((K.X p ◁ (eqToHom (congrArg S.X hq) ≫ (singleObjXSelf c a N).hom)) : K.X p ⊗ S.X q ⟶ K.X p ⊗ N) ≫
            eqToHom (congrArg (fun i => K.X i ⊗ N)
              (by have h' : p + q = m := hpq; change p = m + -a; omega)))
      else 0
  let invF : ∀ (K : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ),
      K.X (m + -a) ⊗ N ⟶ (mapBifunctor K S F c).X m := fun K m =>
    (a * m).negOnePow •
      ((K.X (m + -a) ◁ (singleObjXSelf c a N).inv) ≫
        ιMapBifunctor K S F c (m + -a) a m (by change (m + -a) + a = m; omega))
  NatIso.ofComponents
    (fun K => HomologicalComplex.Hom.isoOfComponents
      (fun n =>
        { hom := homF K n
          inv := invF K n
          hom_inv_id := by
            apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine (HomologicalComplex.ι_mapBifunctorDesc_assoc _ p q hpq _).trans ?_
            by_cases hq : q = a
            · subst hq
              have hp : p = n + -q := by have h' : p + q = n := hpq; omega
              subst hp
              have h1 : eqToHom (rfl : S.X q = _) ≫ (singleObjXSelf c q N).hom =
                  (singleObjXSelf c q N).hom := Category.id_comp _
              rw [dif_pos rfl]
              dsimp only [invF]
              refine ((units_smul_comp _ _ _).trans
                ((congrArg _ (comp_units_smul _ _ _)).trans (units_self_smul _ _))).trans ?_
              have hhi : (eqToHom (rfl : S.X q = _) ≫ (singleObjXSelf c q N).hom) ≫
                  (singleObjXSelf c q N).inv = 𝟙 _ :=
                (congrArg (· ≫ _) h1).trans (singleObjXSelf c q N).hom_inv_id
              exact (congrArg (· ≫ _) (Category.comp_id _)).trans
                (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
                  (MonoidalCategory.whiskerLeft_comp (K.X (n + -q)) _ _).symm)).trans
                  ((congrArg (· ≫ _) ((congrArg (K.X (n + -q) ◁ ·) hhi).trans
                    (MonoidalCategory.whiskerLeft_id _ _))).trans (Category.id_comp _)))
            · rw [dif_neg hq]
              refine (Limits.zero_comp : (0 : (K.X p ⊗ S.X q) ⟶ K.X (n + -a) ⊗ N) ≫
                invF K n = 0).trans ?_
              exact ((tensorLeft (K.X p)).map_isZero
                (HomologicalComplex.isZero_single_obj_X c a N q hq)).eq_of_src _ _
          inv_hom_id := by
            have h : invF K n ≫ homF K n = 𝟙 (K.X (n + -a) ⊗ N) := by
              dsimp only [invF, homF]
              refine (units_smul_comp _ _ _).trans ?_
              refine (congrArg ((a * n).negOnePow • ·) ((Category.assoc _ _ _).trans
                (congrArg ((K.X (n + -a) ◁ (singleObjXSelf c a N).inv) ≫ ·)
                  (HomologicalComplex.ι_mapBifunctorDesc (K₁ := K) (K₂ := S) (F := F) (c := c)
                    (j := n) _ (n + -a) a _)))).trans ?_
              rw [dif_pos rfl]
              refine ((congrArg ((a * n).negOnePow • ·) (comp_units_smul _ _ _)).trans (units_self_smul _ _)).trans ?_
              have h1 : (singleObjXSelf c a N).inv ≫
                  (eqToHom (rfl : S.X a = _) ≫ (singleObjXSelf c a N).hom) = 𝟙 N :=
                (congrArg ((singleObjXSelf c a N).inv ≫ ·) (Category.id_comp _)).trans
                  (singleObjXSelf c a N).inv_hom_id
              exact (congrArg ((K.X (n + -a) ◁ _) ≫ ·) (Category.comp_id _)).trans
                ((MonoidalCategory.whiskerLeft_comp (K.X (n + -a)) _ _).symm.trans
                  ((congrArg (K.X (n + -a) ◁ ·) h1).trans
                    (MonoidalCategory.whiskerLeft_id _ _)))
            exact h })
      (fun n n' hnn' => by
        have rfl' : n + 1 = n' := by simpa using hnn'
        subst rfl'
        apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
        have hpq' : p + q = n := hpq
        have hsd : (((tensorRight N).mapHomologicalComplex c ⋙
            CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-a)).obj K).d
            n (n + 1) = (-a).negOnePow • (K.d (n + -a) (n + 1 + -a) ▷ N) :=
          CochainComplex.shiftFunctor_obj_d' _ (-a) n (n + 1)
        refine (congrArg (ιMapBifunctor K S F c p q n hpq ≫ ·)
          (congrArg (homF K n ≫ ·) hsd)).trans ?_
        show ιMapBifunctor K S F c p q n hpq ≫
            homF K n ≫ ((-a).negOnePow • (K.d (n + -a) (n + 1 + -a) ▷ N)) =
          ιMapBifunctor K S F c p q n hpq ≫ (mapBifunctor K S F c).d n (n + 1) ≫ homF K (n + 1)
        have hd : ιMapBifunctor K S F c p q n hpq ≫ (mapBifunctor K S F c).d n (n + 1) =
            (K.d p (p + 1) ▷ S.X q) ≫
              ιMapBifunctor K S F c (p + 1) q (n + 1) (by change _ + _ = _; omega) := by
          have hd2 : S.d q (q + 1) = 0 := by
            by_cases hq : q = a
            · exact (HomologicalComplex.isZero_single_obj_X c a N (q + 1) (by omega)).eq_of_tgt _ _
            · exact (HomologicalComplex.isZero_single_obj_X c a N q hq).eq_of_src _ _
          rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
            mapBifunctor.d₁_eq _ _ F c (show c.Rel p (p + 1) from rfl) q (n + 1)
              (by change _ + _ = _; omega),
            mapBifunctor.d₂_eq _ _ F c p (show c.Rel q (q + 1) from rfl) (n + 1)
              (by change _ + _ = _; omega)]
          have hε1 : ComplexShape.ε₁ c c c (p, q) = 1 := rfl
          rw [hε1, one_smul, hd2]
          simp only [F, curriedTensor_map_app, curriedTensor_obj_map,
            MonoidalPreadditive.whiskerLeft_zero, zero_comp, smul_zero, add_zero]; rfl
        rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, ← assoc, hd, assoc,
          HomologicalComplex.ι_mapBifunctorDesc]
        by_cases hq : q = a
        · subst hq
          have hp0 : p = n + -q := by omega
          subst hp0
          let hsHom : S.X q ⟶ N := (singleObjXSelf c q N).hom
          have h1 : eqToHom (rfl : S.X q = S.X q) ≫ hsHom = hsHom := Category.id_comp hsHom
          have hsign : (q * n).negOnePow * (-q).negOnePow = (q * (n + 1)).negOnePow := by
            rw [Int.negOnePow_neg, ← Int.negOnePow_add, mul_add, mul_one]
          rw [dif_pos rfl, dif_pos rfl]
          refine ((units_smul_comp _ _ _).trans ((congrArg _ (comp_units_smul _ _ _)).trans
            ((smul_smul _ _ _).trans (congrArg (· • _) hsign)))).trans
            (Eq.trans ?_ (comp_units_smul _ _ _).symm)
          apply congrArg ((q * (n + 1)).negOnePow • ·)
          have heq : ∀ (i₁ : ℤ) (hi : n + -q + 1 = i₁),
              (K.d (n + -q) (n + -q + 1) ▷ N) ≫ eqToHom (congrArg (fun i => K.X i ⊗ N) hi) =
              K.d (n + -q) i₁ ▷ N := by
            rintro _ rfl; exact Category.comp_id _
          have hL1 : ((K.X (n + -q) ◁ (eqToHom (rfl : S.X q = S.X q) ≫ hsHom)) ≫
              eqToHom (rfl : K.X (n + -q) ⊗ N = K.X (n + -q) ⊗ N)) ≫
              (K.d (n + -q) (n + 1 + -q) ▷ N) =
              (K.X (n + -q) ◁ hsHom) ≫ (K.d (n + -q) (n + 1 + -q) ▷ N) :=
            congrArg (· ≫ (K.d (n + -q) (n + 1 + -q) ▷ N))
              ((Category.comp_id _).trans (congrArg (K.X (n + -q) ◁ ·) h1))
          have hR1 : (K.d (n + -q) (n + -q + 1) ▷ S.X q) ≫
              ((K.X (n + -q + 1) ◁ (eqToHom (rfl : S.X q = S.X q) ≫ hsHom)) ≫
                eqToHom (congrArg (fun i => K.X i ⊗ N) (show n + -q + 1 = n + 1 + -q by omega))) =
              ((K.d (n + -q) (n + -q + 1) ▷ S.X q) ≫ (K.X (n + -q + 1) ◁ hsHom)) ≫
                eqToHom (congrArg (fun i => K.X i ⊗ N) (show n + -q + 1 = n + 1 + -q by omega)) :=
            (congrArg ((K.d (n + -q) (n + -q + 1) ▷ S.X q) ≫ ·)
              (congrArg (· ≫ _) (congrArg (K.X (n + -q + 1) ◁ ·) h1))).trans
              (Category.assoc _ _ _).symm
          have hM : (K.X (n + -q) ◁ hsHom) ≫ (K.d (n + -q) (n + 1 + -q) ▷ N) =
              ((K.d (n + -q) (n + -q + 1) ▷ S.X q) ≫ (K.X (n + -q + 1) ◁ hsHom)) ≫
                eqToHom (congrArg (fun i => K.X i ⊗ N) (show n + -q + 1 = n + 1 + -q by omega)) := by
            rw [← heq (n + 1 + -q) (by omega), ← assoc,
              (MonoidalCategory.whisker_exchange (K.d (n + -q) (n + -q + 1)) hsHom).symm]
          exact hL1.trans (hM.trans hR1.symm)
        · rw [dif_neg hq, dif_neg hq, zero_comp, comp_zero]))
    (fun {K L} f => by
      refine HomologicalComplex.Hom.ext (funext fun n => ?_)
      apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
      have hm : ιMapBifunctor K S F c p q n hpq ≫ ((tensorRightCochain S).map f).f n =
          (f.f p ▷ S.X q) ≫ ιMapBifunctor L S F c p q n hpq :=
        (ι_mapBifunctorMap f (𝟙 S) F c p q n hpq).trans
          (congrArg (· ≫ _) ((congrArg ((f.f p ▷ S.X q) ≫ ·)
            ((tensorLeft (L.X p)).map_id (S.X q))).trans (Category.comp_id _)))
      change ιMapBifunctor K S F c p q n hpq ≫ ((tensorRightCochain S).map f).f n ≫ homF L n =
        ιMapBifunctor K S F c p q n hpq ≫ homF K n ≫ (f.f (n + -a) ▷ N)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ homF L n) hm)).trans ?_
      rw [assoc, HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.ι_mapBifunctorDesc_assoc]
      by_cases hq : q = a
      · subst hq
        have hp : p = n + -q := by have h' : p + q = n := hpq; omega
        subst hp
        rw [dif_pos rfl, dif_pos rfl]
        refine (comp_units_smul _ _ _).trans (Eq.trans ?_ (units_smul_comp _ _ _).symm)
        let hs : S.X q ⟶ N := (singleObjXSelf c q N).hom
        have h1 : eqToHom (rfl : S.X q = S.X q) ≫ hs = hs := Category.id_comp hs
        apply congrArg ((q * n).negOnePow • ·)
        exact ((congrArg ((f.f (n + -q) ▷ S.X q) ≫ ·)
            ((Category.comp_id _).trans (congrArg (L.X (n + -q) ◁ ·) h1))).trans
          (MonoidalCategory.whisker_exchange (f.f (n + -q)) hs).symm).trans
          (congrArg (· ≫ (f.f (n + -q) ▷ N))
            ((Category.comp_id _).trans (congrArg (K.X (n + -q) ◁ ·) h1)).symm)
      · rw [dif_neg hq, dif_neg hq, comp_zero, zero_comp])

/-- Canonical isomorphism `(single k M) ⊗ P ≅ ((tensorLeft M).map P)⟦-k⟧`. -/
private lemma isIso_Q_map_tensorRight_single
    [HasDerivedCategory.{w₂} (ModuleCat.{u} R)]
    (N : ModuleCat.{u} R) [Projective N] (a : ℤ)
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) [QuasiIso f] :
    IsIso ((tensorRightCochain ((CochainComplex.singleFunctor (ModuleCat.{u} R) a).obj N) ⋙
      DerivedCategory.Q).map f) := by
  have : (tensorRight N).PreservesHomology := preservesHomology_tensorRight_of_projective N
  have hq : QuasiIso (((tensorRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-a)).map f) := by
    dsimp only [Functor.comp_map]; infer_instance
  exact (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (tensorRightSingleNatIso N a) DerivedCategory.Q) f).mpr
    (by dsimp only [Functor.comp_map]; infer_instance)

private noncomputable def tensorLeftSingleIso
    (M : ModuleCat.{u} R) (k : ℤ) (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    (tensorRightCochain P).obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) k).obj M) ≅
      ((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-k)).obj P :=
  let S := (CochainComplex.singleFunctor (ModuleCat.{u} R) k).obj M
  let F := curriedTensor (ModuleCat.{u} R)
  let c := ComplexShape.up ℤ
  let sHom : S.X k ⟶ M := (singleObjXSelf c k M).hom
  let sInv : M ⟶ S.X k := (singleObjXSelf c k M).inv
  let homF : ∀ m : ℤ, (mapBifunctor S P F c).X m ⟶ M ⊗ P.X (m + -k) := fun m =>
    HomologicalComplex.mapBifunctorDesc fun p q hpq =>
      if hp : p = k then
        k.negOnePow •
          ((((eqToHom (congrArg S.X hp) ≫ sHom) ▷ P.X q) : S.X p ⊗ P.X q ⟶ M ⊗ P.X q) ≫
            eqToHom (congrArg (fun i => M ⊗ P.X i)
              (by have h' : p + q = m := hpq; change q = m + -k; omega)))
      else 0
  let invF : ∀ m : ℤ, M ⊗ P.X (m + -k) ⟶ (mapBifunctor S P F c).X m := fun m =>
    k.negOnePow •
      ((sInv ▷ P.X (m + -k)) ≫
        ιMapBifunctor S P F c k (m + -k) m (by change k + (m + -k) = m; omega))
  HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      { hom := homF n
        inv := invF n
        hom_inv_id := by
          apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
          refine Eq.trans ?_ (Category.comp_id _).symm
          refine (HomologicalComplex.ι_mapBifunctorDesc_assoc _ p q hpq _).trans ?_
          by_cases hp : p = k
          · subst hp
            have hq : q = n + -p := by have h' : p + q = n := hpq; omega
            subst hq
            rw [dif_pos rfl, eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
            show (p.negOnePow • (sHom ▷ P.X (n + -p))) ≫
              (p.negOnePow • ((sInv ▷ P.X (n + -p)) ≫
                ιMapBifunctor S P F c p (n + -p) n _)) =
              ιMapBifunctor S P F c p (n + -p) n hpq
            rw [units_smul_comp, comp_units_smul, units_self_smul, ← comp_whiskerRight_assoc,
              show sHom ≫ sInv = 𝟙 (S.X p) from (singleObjXSelf c p M).hom_inv_id,
              id_whiskerRight, id_comp]
          · rw [dif_neg hp]
            refine (Limits.zero_comp : (0 : S.X p ⊗ P.X q ⟶ M ⊗ P.X (n + -k)) ≫
              invF n = 0).trans ?_
            exact ((tensorRight (P.X q)).map_isZero
              (HomologicalComplex.isZero_single_obj_X c k M p hp)).eq_of_src _ _
        inv_hom_id := by
          show invF n ≫ homF n = 𝟙 (M ⊗ P.X (n + -k))
          dsimp only [invF, homF]
          rw [units_smul_comp, assoc,
            HomologicalComplex.ι_mapBifunctorDesc (K₁ := S) (K₂ := P) (F := F) (c := c) (j := n),
            dif_pos rfl, eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id,
            comp_units_smul, units_self_smul, ← comp_whiskerRight,
            show sInv ≫ sHom = 𝟙 M from (singleObjXSelf c k M).inv_hom_id, id_whiskerRight] })
    (fun n n' hnn' => by
      have rfl' : n + 1 = n' := by simpa using hnn'
      subst rfl'
      apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
      have hpq' : p + q = n := hpq
      have hsd : ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-k)).obj
          (((tensorLeft M).mapHomologicalComplex c).obj P)).d
          n (n + 1) = k.negOnePow • (M ◁ P.d (n + -k) (n + 1 + -k)) :=
        (CochainComplex.shiftFunctor_obj_d' (((tensorLeft M).mapHomologicalComplex c).obj P)
          (-k) n (n + 1)).trans (by rw [Int.negOnePow_neg]; rfl)
      refine (congrArg (ιMapBifunctor S P F c p q n hpq ≫ ·)
        (congrArg (homF n ≫ ·) hsd)).trans ?_
      show ιMapBifunctor S P F c p q n hpq ≫
          homF n ≫ (k.negOnePow • (M ◁ P.d (n + -k) (n + 1 + -k))) =
        ιMapBifunctor S P F c p q n hpq ≫ (mapBifunctor S P F c).d n (n + 1) ≫ homF (n + 1)
      have hd : ιMapBifunctor S P F c p q n hpq ≫ (mapBifunctor S P F c).d n (n + 1) =
          p.negOnePow • ((S.X p ◁ P.d q (q + 1)) ≫
            ιMapBifunctor S P F c p (q + 1) (n + 1) (by change _ + _ = _; omega)) := by
        have hd1 : S.d p (p + 1) = 0 := by
          by_cases hp : p = k
          · exact (HomologicalComplex.isZero_single_obj_X c k M (p + 1) (by omega)).eq_of_tgt _ _
          · exact (HomologicalComplex.isZero_single_obj_X c k M p hp).eq_of_src _ _
        rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
          mapBifunctor.d₁_eq _ _ F c (show c.Rel p (p + 1) from rfl) q (n + 1)
            (by change _ + _ = _; omega),
          mapBifunctor.d₂_eq _ _ F c p (show c.Rel q (q + 1) from rfl) (n + 1)
            (by change _ + _ = _; omega)]
        have hε2 : ComplexShape.ε₂ c c c (p, q) = p.negOnePow := rfl
        rw [hd1, hε2]
        simp only [F, curriedTensor_map_app, curriedTensor_obj_map,
          MonoidalPreadditive.zero_whiskerRight, zero_comp, smul_zero, zero_add]; rfl
      rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, ← assoc, hd, units_smul_comp, assoc,
        HomologicalComplex.ι_mapBifunctorDesc]
      by_cases hp : p = k
      · subst hp
        have hq0 : q = n + -p := by omega
        subst hq0
        rw [dif_pos rfl, dif_pos rfl, eqToHom_refl, Category.id_comp, eqToHom_refl,
          Category.comp_id, units_smul_comp, comp_units_smul, comp_units_smul,
          MonoidalCategory.whisker_exchange_assoc]
        congr 3
        have heq : ∀ (i₁ : ℤ) (hi : n + -p + 1 = i₁),
            (M ◁ P.d (n + -p) (n + -p + 1)) ≫ eqToHom (congrArg (fun i => M ⊗ P.X i) hi) =
            M ◁ P.d (n + -p) i₁ := by
          rintro _ rfl; exact Category.comp_id _
        exact (heq (n + 1 + -p) (by omega)).symm
      · rw [dif_neg hp, dif_neg hp, zero_comp, comp_zero, smul_zero])

/-- Brutal truncation `σ_{≥ c} P` of a cochain complex `P`. -/
private noncomputable def brutalGE {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (c : ℤ) : CochainComplex C ℤ where
  X n := if c ≤ n then P.X n else 0
  d i j :=
    if hi : c ≤ i then
      if hj : c ≤ j then eqToHom (if_pos hi) ≫ P.d i j ≫ eqToHom (if_pos hj).symm
      else 0
    else 0
  shape i j hij := by
    by_cases hi : c ≤ i
    · by_cases hj : c ≤ j
      · simp [dif_pos hi, dif_pos hj, P.shape i j hij]
      · simp [dif_pos hi, dif_neg hj]
    · simp [dif_neg hi]
  d_comp_d' i j k hij hjk := by
    by_cases hi : c ≤ i
    · by_cases hj : c ≤ j
      · by_cases hk : c ≤ k
        · simp [dif_pos hi, dif_pos hj, dif_pos hk]
        · simp [dif_pos hi, dif_pos hj, dif_neg hk]
      · simp [dif_pos hi, dif_neg hj]
    · simp [dif_neg hi]

private noncomputable def brutalGEι {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (c : ℤ) : brutalGE P c ⟶ P where
  f n := if hn : c ≤ n then eqToHom (show (if c ≤ n then P.X n else 0) = P.X n from if_pos hn) else 0
  comm' i j hij := by
    have rfl' : i + 1 = j := by simpa using hij
    subst rfl'
    by_cases hi : c ≤ i
    · have hj : c ≤ i + 1 := by omega
      have h1 : eqToHom (show (brutalGE P c).X i = P.X i from if_pos hi) ≫ P.d i (i + 1) =
          (brutalGE P c).d i (i + 1) ≫
            eqToHom (show (brutalGE P c).X (i + 1) = P.X (i + 1) from if_pos hj) := by
        have hd : (brutalGE P c).d i (i + 1) =
            eqToHom (show (brutalGE P c).X i = P.X i from if_pos hi) ≫ P.d i (i + 1) ≫
              eqToHom (show P.X (i + 1) = (brutalGE P c).X (i + 1) from (if_pos hj).symm) := by
          dsimp only [brutalGE]; rw [dif_pos hi, dif_pos hj]
        rw [hd, assoc, assoc, eqToHom_trans, eqToHom_refl, comp_id]
      rw [dif_pos hi, dif_pos hj]; exact h1
    · have hd : (brutalGE P c).d i (i + 1) = 0 := dif_neg hi
      have hl : (if hn : c ≤ i then eqToHom (show (brutalGE P c).X i = P.X i from if_pos hn) else 0) ≫
          P.d i (i + 1) = 0 := (congrArg (· ≫ P.d i (i + 1)) (dif_neg hi)).trans Limits.zero_comp
      have hr : (brutalGE P c).d i (i + 1) ≫
          (if hn : c ≤ i + 1 then eqToHom (show (brutalGE P c).X (i + 1) = P.X (i + 1) from if_pos hn) else 0) = 0 :=
        (congrArg (· ≫ _) hd).trans Limits.zero_comp
      exact hl.trans hr.symm

private noncomputable def brutalGEπ {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (a : ℤ) [P.IsStrictlyGE a] :
    P ⟶ (CochainComplex.singleFunctor C a).obj (P.X a) where
  f n := if hn : n = a then eqToHom (congrArg P.X hn) ≫ (singleObjXSelf (ComplexShape.up ℤ) a (P.X a)).inv ≫ eqToHom (by subst hn; rfl) else 0
  comm' i j hij := by
    have rfl' : i + 1 = j := by simpa using hij
    subst rfl'
    by_cases hj : i + 1 = a
    · have hi : i < a := by omega
      have hna : i ≠ a := by omega
      simp only [dif_pos hj, dif_neg hna, zero_comp]
      exact (P.isZero_of_isStrictlyGE a i hi).eq_of_src _ _
    · simp only [dif_neg hj, comp_zero]
      by_cases hi : i = a
      · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a (P.X a) (i + 1) hj).eq_of_tgt _ _
      · simp only [dif_neg hi, zero_comp]

private noncomputable def brutalGESplitting {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (a : ℤ) [P.IsStrictlyGE a] (n : ℤ) :
    (ShortComplex.mk ((brutalGEι P (a + 1)).f n) ((brutalGEπ P a).f n) (by
      dsimp [brutalGEι, brutalGEπ]
      by_cases h1 : a + 1 ≤ n
      · have h2 : n ≠ a := by omega
        simp [dif_pos h1, dif_neg h2]
      · simp [dif_neg h1])).Splitting where
  r := if hn : a + 1 ≤ n then eqToHom (show P.X n = (brutalGE P (a + 1)).X n from (if_pos hn).symm) else 0
  s := if hn : n = a then eqToHom (by subst hn; rfl) ≫ (singleObjXSelf (ComplexShape.up ℤ) a (P.X a)).hom ≫ eqToHom (congrArg P.X hn.symm) else 0
  f_r := by
    let r' : P.X n ⟶ (brutalGE P (a + 1)).X n :=
      if hn : a + 1 ≤ n then eqToHom (show P.X n = (brutalGE P (a + 1)).X n from (if_pos hn).symm) else 0
    show (brutalGEι P (a + 1)).f n ≫ r' = 𝟙 ((brutalGE P (a + 1)).X n)
    by_cases h1 : a + 1 ≤ n
    · have hf : (brutalGEι P (a + 1)).f n =
          eqToHom (show (brutalGE P (a + 1)).X n = P.X n from if_pos h1) := dif_pos h1
      have hr : r' = eqToHom (show P.X n = (brutalGE P (a + 1)).X n from (if_pos h1).symm) := dif_pos h1
      rw [hf, hr, eqToHom_trans, eqToHom_refl]
    · have hz : IsZero ((brutalGE P (a + 1)).X n) := by
        change IsZero (if a + 1 ≤ n then P.X n else 0); rw [if_neg h1]; exact isZero_zero C
      exact hz.eq_of_src _ _
  s_g := by
    by_cases h2 : n = a
    · subst h2; dsimp [brutalGEπ]; simp
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a (P.X a) n h2).eq_of_src _ _
  id := by
    let r' : P.X n ⟶ (brutalGE P (a + 1)).X n :=
      if hn : a + 1 ≤ n then eqToHom (show P.X n = (brutalGE P (a + 1)).X n from (if_pos hn).symm) else 0
    let s' : ((CochainComplex.singleFunctor C a).obj (P.X a)).X n ⟶ P.X n :=
      if hn : n = a then eqToHom (by subst hn; rfl) ≫
        (singleObjXSelf (ComplexShape.up ℤ) a (P.X a)).hom ≫ eqToHom (congrArg P.X hn.symm) else 0
    show r' ≫ (brutalGEι P (a + 1)).f n + (brutalGEπ P a).f n ≫ s' = 𝟙 (P.X n)
    by_cases h1 : a + 1 ≤ n
    · have h2 : n ≠ a := by omega
      have hf : (brutalGEι P (a + 1)).f n =
          eqToHom (show (brutalGE P (a + 1)).X n = P.X n from if_pos h1) := dif_pos h1
      have hr : r' = eqToHom (show P.X n = (brutalGE P (a + 1)).X n from (if_pos h1).symm) := dif_pos h1
      have hg : (brutalGEπ P a).f n = 0 := dif_neg h2
      rw [hr, hf, eqToHom_trans, eqToHom_refl, hg, zero_comp, add_zero]
    · by_cases h2 : n = a
      · subst h2
        have hr : r' = 0 := dif_neg h1
        have hg : (brutalGEπ P n).f n = (singleObjXSelf (ComplexShape.up ℤ) n (P.X n)).inv :=
          (dif_pos rfl).trans ((Category.id_comp _).trans (Category.comp_id _))
        have hs : s' = (singleObjXSelf (ComplexShape.up ℤ) n (P.X n)).hom :=
          (dif_pos rfl).trans ((Category.id_comp _).trans (Category.comp_id _))
        rw [hr, zero_comp, zero_add, hg, hs]
        exact (singleObjXSelf (ComplexShape.up ℤ) n (P.X n)).inv_hom_id
      · exact (P.isZero_of_isStrictlyGE a n (by omega)).eq_of_src _ _

private lemma brutalGE_isStrictlyGE {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (c : ℤ) : (brutalGE P c).IsStrictlyGE c :=
  (CochainComplex.isStrictlyGE_iff _ c).mpr fun i hi => by
    change IsZero (if c ≤ i then P.X i else 0); rw [if_neg (by omega)]; exact isZero_zero C

private lemma brutalGE_isStrictlyLE {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (c b : ℤ) [P.IsStrictlyLE b] : (brutalGE P c).IsStrictlyLE b :=
  (CochainComplex.isStrictlyLE_iff _ b).mpr fun i hi => by
    change IsZero (if c ≤ i then P.X i else 0)
    split_ifs
    · exact P.isZero_of_isStrictlyLE b i hi
    · exact isZero_zero C

private lemma brutalGE_projective {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (c : ℤ) [∀ n, Projective (P.X n)] (n : ℤ) :
    Projective ((brutalGE P c).X n) := by
  change Projective (if c ≤ n then P.X n else 0)
  split_ifs
  · infer_instance
  · infer_instance

private lemma tensorLeftCochain_map_zero
    (K P₁ P₂ : CochainComplex (ModuleCat.{u} R) ℤ) :
    (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).map (0 : P₁ ⟶ P₂)) = 0 := by
  refine HomologicalComplex.Hom.ext (funext fun n => ?_)
  apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
  have h1 := ι_mapBifunctorMap (𝟙 K) (0 : P₁ ⟶ P₂) (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq
  simp only [id_f, zero_f, curriedTensor_obj_map, CategoryTheory.Functor.map_id,
    NatTrans.id_app, id_comp, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at h1
  exact h1.trans (Limits.comp_zero (f := ιMapBifunctor K P₁ (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq)).symm

private lemma shortExact_tensorLeft_brutalGE
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) [P.IsStrictlyGE a]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (ShortComplex.mk
      (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).map (brutalGEι P (a + 1)))
      (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).map (brutalGEπ P a))
      (by
        rw [← Functor.map_comp, (show brutalGEι P (a + 1) ≫ brutalGEπ P a = 0 by
          refine HomologicalComplex.Hom.ext (funext fun n => ?_); dsimp [brutalGEι, brutalGEπ]; by_cases h1 : a + 1 ≤ n <;> [simp [dif_pos h1, dif_neg (show n ≠ a by omega)]; simp [dif_neg h1]])]
        exact tensorLeftCochain_map_zero K _ _)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  let rMap :
      (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).obj P).X n ⟶
        (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).obj (brutalGE P (a + 1))).X n :=
    HomologicalComplex.mapBifunctorDesc fun p q hpq =>
      (K.X p ◁ (brutalGESplitting P a q).r) ≫
        ιMapBifunctor K (brutalGE P (a + 1)) (curriedTensor (ModuleCat.{u} R))
          (ComplexShape.up ℤ) p q n hpq
  let sMap :
      (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).obj
        ((CochainComplex.singleFunctor (ModuleCat.{u} R) a).obj (P.X a))).X n ⟶
        (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).obj P).X n :=
    HomologicalComplex.mapBifunctorDesc fun p q hpq =>
      (K.X p ◁ (brutalGESplitting P a q).s) ≫
        ιMapBifunctor K P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq
  refine ShortComplex.Splitting.shortExact
    { r := rMap
      s := sMap
      f_r := by
        apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
        have h1 := ι_mapBifunctorMap (𝟙 K) (brutalGEι P (a + 1))
          (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq
        simp only [id_f, curriedTensor_obj_map, CategoryTheory.Functor.map_id,
          NatTrans.id_app, id_comp] at h1
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ rMap) h1)).trans
          (Eq.trans ?_ (Category.comp_id _).symm)
        refine ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (HomologicalComplex.ι_mapBifunctorDesc _ p q hpq))).trans ?_
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (MonoidalCategory.whiskerLeft_comp (K.X p) _ _).symm)).trans ?_
        exact (congrArg (· ≫ _) ((congrArg (K.X p ◁ ·) (brutalGESplitting P a q).f_r).trans (MonoidalCategory.whiskerLeft_id _ _))).trans (Category.id_comp _)
      s_g := by
        apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
        have h1 := ι_mapBifunctorMap (𝟙 K) (brutalGEπ P a)
          (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq
        simp only [id_f, curriedTensor_obj_map, CategoryTheory.Functor.map_id,
          NatTrans.id_app, id_comp] at h1
        refine ((HomologicalComplex.ι_mapBifunctorDesc_assoc _ _ _ _ _).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h1))).trans
          (Eq.trans ?_ (Category.comp_id _).symm)
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, (brutalGESplitting P a q).s_g,
          MonoidalCategory.whiskerLeft_id, id_comp]
      id := by
        apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
        have h1 := ι_mapBifunctorMap (𝟙 K) (brutalGEι P (a + 1))
          (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq
        have h2 := ι_mapBifunctorMap (𝟙 K) (brutalGEπ P a)
          (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq
        simp only [id_f, curriedTensor_obj_map, CategoryTheory.Functor.map_id,
          NatTrans.id_app, id_comp] at h1 h2
        have ha : ιMapBifunctor K P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq ≫
            rMap ≫ (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).map
              (brutalGEι P (a + 1))).f n =
            (K.X p ◁ ((brutalGESplitting P a q).r ≫ (brutalGEι P (a + 1)).f q)) ≫
              ιMapBifunctor K P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq := by
          refine ((HomologicalComplex.ι_mapBifunctorDesc_assoc _ _ _ _ _).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h1))).trans ?_
          rw [← MonoidalCategory.whiskerLeft_comp_assoc]
        have hb : ιMapBifunctor K P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq ≫
            (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).map
              (brutalGEπ P a)).f n ≫ sMap =
            (K.X p ◁ ((brutalGEπ P a).f q ≫ (brutalGESplitting P a q).s)) ≫
              ιMapBifunctor K P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q n hpq := by
          refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ sMap) h2)).trans ?_
          refine ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (HomologicalComplex.ι_mapBifunctorDesc _ p q hpq))).trans ?_
          exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            (MonoidalCategory.whiskerLeft_comp (K.X p) _ _).symm))
        refine ((Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·) ha hb)).trans
          (Eq.trans ?_ (Category.comp_id _).symm)
        refine (Preadditive.add_comp _ _ _ _ _ _).symm.trans ?_
        rw [← MonoidalPreadditive.whiskerLeft_add, (brutalGESplitting P a q).id,
          MonoidalCategory.whiskerLeft_id, id_comp] }

private lemma tensorRight_inverts_quasiIso
    [HasDerivedCategory.{w₂} (ModuleCat.{u} R)] :
    ∀ (k : ℕ) (P : CochainComplex (ModuleCat.{u} R) ℤ) [∀ n, Projective (P.X n)]
      (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b],
      b + 1 - a ≤ (k : ℤ) →
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).IsInvertedBy
        (tensorRightCochain P ⋙ DerivedCategory.Q)
  | 0, P, _, a, b, _, _, hlen, K, L, f, _ => by
      have hP0 : IsZero P := by
        apply cochain_isZero_of_forall
        intro n
        by_cases hn : n < a
        · exact P.isZero_of_isStrictlyGE a n hn
        · exact P.isZero_of_isStrictlyLE b n (by omega)
      have hZero : ∀ M : CochainComplex (ModuleCat.{u} R) ℤ,
          IsZero ((tensorRightCochain P).obj M) := fun M =>
        cochain_isZero_of_forall _ fun n =>
          isZero_of_id_zero _ (by
            apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
            exact ((tensorLeft (M.X p)).map_isZero
              ((HomologicalComplex.eval _ _ q).map_isZero hP0)).eq_of_src _ _)
      exact (DerivedCategory.Q.map_isZero (hZero K)).isIso
        (DerivedCategory.Q.map_isZero (hZero L)) _
  | k + 1, P, hProj, a, b, hGE, hLE, hlen, K, L, f, hf => by
      have : QuasiIso f := hf
      have : (brutalGE P (a + 1)).IsStrictlyGE (a + 1) := brutalGE_isStrictlyGE P (a + 1)
      have : (brutalGE P (a + 1)).IsStrictlyLE b := brutalGE_isStrictlyLE P (a + 1) b
      have : ∀ n, Projective ((brutalGE P (a + 1)).X n) := brutalGE_projective P (a + 1)
      have hK := shortExact_tensorLeft_brutalGE P a K
      have hL := shortExact_tensorLeft_brutalGE P a L
      let φSES :
          ShortComplex.mk
            (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).map (brutalGEι P (a + 1)))
            (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).map (brutalGEπ P a))
            (by
        rw [← Functor.map_comp, (show brutalGEι P (a + 1) ≫ brutalGEπ P a = 0 by
          refine HomologicalComplex.Hom.ext (funext fun n => ?_); dsimp [brutalGEι, brutalGEπ]; by_cases h1 : a + 1 ≤ n <;> [simp [dif_pos h1, dif_neg (show n ≠ a by omega)]; simp [dif_neg h1]])]
        exact tensorLeftCochain_map_zero _ _ _) ⟶
          ShortComplex.mk
            (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj L).map (brutalGEι P (a + 1)))
            (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj L).map (brutalGEπ P a))
            (by
        rw [← Functor.map_comp, (show brutalGEι P (a + 1) ≫ brutalGEπ P a = 0 by
          refine HomologicalComplex.Hom.ext (funext fun n => ?_); dsimp [brutalGEι, brutalGEπ]; by_cases h1 : a + 1 ≤ n <;> [simp [dif_pos h1, dif_neg (show n ≠ a by omega)]; simp [dif_neg h1]])]
        exact tensorLeftCochain_map_zero _ _ _) :=
        { τ₁ := (tensorRightCochain (brutalGE P (a + 1))).map f
          τ₂ := (tensorRightCochain P).map f
          τ₃ := (tensorRightCochain
            ((CochainComplex.singleFunctor (ModuleCat.{u} R) a).obj (P.X a))).map f
          comm₁₂ := (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.map f).naturality
            (brutalGEι P (a + 1))).symm
          comm₂₃ := (((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.map f).naturality
            (brutalGEπ P a)).symm }
      let ψ := DerivedCategory.triangleOfSES.map hK hL φSES
      have : IsIso ψ.hom₁ :=
        tensorRight_inverts_quasiIso k (brutalGE P (a + 1)) (a + 1) b (by push_cast at hlen; omega)
          f hf
      have : IsIso ψ.hom₃ := isIso_Q_map_tensorRight_single (P.X a) a f
      exact isIso₂_of_isIso₁₃ ψ (DerivedCategory.triangleOfSES_distinguished hK)
        (DerivedCategory.triangleOfSES_distinguished hL) inferInstance inferInstance

end TensorTriangulated

/-! ### Section 3: Bounded-above projective resolutions in `mod R` & full faithfulness -/

section BoundedProjectiveResolutions

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- A single module `M ∈ mod R` placed in degree `b` admits a projective resolution supported in
`(-∞, b]`. -/
private lemma exists_projRes_single
    [HasDerivedCategory.{w₁} (FGModuleCat.{u} R)]
    (M : FGModuleCat.{u} R) (b : ℤ) :
    ∃ (F : CochainComplex (FGModuleCat.{u} R) ℤ),
      (∀ n : ℤ, Projective (F.X n)) ∧ F.IsStrictlyLE b ∧
      Nonempty (DerivedCategory.Q.obj F ≅
        (DerivedCategory.singleFunctor (FGModuleCat.{u} R) b).obj M) := by
  have : EnoughProjectives (FGModuleCat.{u} R) := enoughProjectives_fg R
  let PR : ProjectiveResolution M := projectiveResolution M
  -- Convert `PR.complex : ChainComplex (FGModuleCat R) ℕ` to a `CochainComplex _ ℤ` in `≤ 0`,
  -- then shift by `-b` (so it lives in `≤ b` and resolves `M[-b]`).
  let F₀ : CochainComplex (FGModuleCat.{u} R) ℤ :=
    PR.complex.extend ComplexShape.embeddingDownNat
  have : F₀.IsStrictlyLE 0 := by
    refine (CochainComplex.isStrictlyLE_iff F₀ 0).mpr fun i hi => ?_
    exact HomologicalComplex.isZero_extend_X _ _ i (fun k hk => by
      change -(k : ℤ) = i at hk; omega)
  have hProj₀ : ∀ n : ℤ, Projective (F₀.X n) := fun n => by
    by_cases hn : n ≤ 0
    · let k : ℕ := (-n).toNat
      have hk : ComplexShape.embeddingDownNat.f k = n := by
        change -(k : ℤ) = n; omega
      have : Projective (PR.complex.X k) := PR.projective k
      exact Projective.of_iso (PR.complex.extendXIso _ hk).symm inferInstance
    · have hz : IsZero (F₀.X n) := F₀.isZero_of_isStrictlyLE 0 n (by omega)
      exact Projective.of_iso hz.isoZero.symm inferInstance
  let S₀ := ((ChainComplex.single₀ (FGModuleCat.{u} R)).obj M).extend ComplexShape.embeddingDownNat
  let eSing : S₀ ≅ (CochainComplex.singleFunctor (FGModuleCat.{u} R) 0).obj M :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n =>
        if hn : n = 0 then
          (((ChainComplex.single₀ (FGModuleCat.{u} R)).obj M).extendXIso
            ComplexShape.embeddingDownNat (show -((0 : ℕ) : ℤ) = n by omega)) ≪≫
            singleObjXSelf (ComplexShape.down ℕ) 0 M ≪≫
            (singleObjXSelf (ComplexShape.up ℤ) 0 M).symm ≪≫
            eqToIso (by subst hn; rfl)
        else
          ((show IsZero (S₀.X n) by
              by_cases hnpos : 0 < n
              · exact HomologicalComplex.isZero_extend_X _ _ n (fun k hk => by
                  change -(k : ℤ) = n at hk; omega)
              · let k : ℕ := (-n).toNat
                have hk : ComplexShape.embeddingDownNat.f k = n := by
                  change -(k : ℤ) = n; omega
                have hk0 : k ≠ 0 := by omega
                exact IsZero.of_iso
                  (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 M k hk0)
                  (((ChainComplex.single₀ (FGModuleCat.{u} R)).obj M).extendXIso
                    ComplexShape.embeddingDownNat hk))).iso
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M n hn))
      (fun i j hij => by
        by_cases hj : j = 0
        · have hi : i ≠ 0 := by change i + 1 = j at hij; omega
          have hiz : IsZero (S₀.X i) := by
            let k : ℕ := (-i).toNat
            have hk : ComplexShape.embeddingDownNat.f k = i := by
              change -(k : ℤ) = i; change i + 1 = j at hij; omega
            exact IsZero.of_iso
              (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 M k
                (by change i + 1 = j at hij; omega))
              (((ChainComplex.single₀ (FGModuleCat.{u} R)).obj M).extendXIso
                ComplexShape.embeddingDownNat hk)
          exact hiz.eq_of_src _ _
        · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M j hj).eq_of_tgt _ _)
  let π₀ : F₀ ⟶ (CochainComplex.singleFunctor (FGModuleCat.{u} R) 0).obj M :=
    (HomologicalComplex.extendMap PR.π ComplexShape.embeddingDownNat) ≫ eSing.hom
  have : QuasiIso PR.π := PR.quasiIso
  have : QuasiIso (HomologicalComplex.extendMap PR.π ComplexShape.embeddingDownNat) := by
    rw [HomologicalComplex.quasiIso_extendMap_iff]; infer_instance
  have : QuasiIso π₀ := inferInstance
  let F : CochainComplex (FGModuleCat.{u} R) ℤ := F₀⟦-b⟧
  have hProj : ∀ n : ℤ, Projective (F.X n) := fun n => hProj₀ (n + -b)
  have : F.IsStrictlyLE b := F₀.isStrictlyLE_shift 0 (-b) b (by omega)
  let e : DerivedCategory.Q.obj F ≅
      (DerivedCategory.singleFunctor (FGModuleCat.{u} R) b).obj M :=
    (DerivedCategory.Q.commShiftIso (-b)).app F₀ ≪≫
      (CategoryTheory.shiftFunctor _ (-b)).mapIso (asIso (DerivedCategory.Q.map π₀)) ≪≫
      (CategoryTheory.shiftFunctor _ (-b)).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ (FGModuleCat.{u} R) 0).symm.app M) ≪≫
      ((DerivedCategory.singleFunctors (FGModuleCat.{u} R)).shiftIso (-b) b 0 (by omega)).app M
  exact ⟨F, hProj, inferInstance, ⟨e⟩⟩

/-- Every object `X ∈ D(mod R)` with cohomology bounded in `[a, b]` admits a bounded-above
termwise projective resolution supported in `(-∞, b]`. -/
private lemma exists_iso_single_of_isGE_isLE
    [HasDerivedCategory.{w₁} (FGModuleCat.{u} R)]
    (Z : DerivedCategory (FGModuleCat.{u} R)) (d : ℤ) [Z.IsGE d] [Z.IsLE d] :
    ∃ A : FGModuleCat.{u} R,
      Nonempty (Z ≅ (DerivedCategory.singleFunctor (FGModuleCat.{u} R) d).obj A) := by
  let K : CochainComplex (FGModuleCat.{u} R) ℤ := DerivedCategory.Q.objPreimage Z
  let eK : DerivedCategory.Q.obj K ≅ Z := DerivedCategory.Q.objObjPreimageIso Z
  have hKGE : K.IsGE d := (CochainComplex.isGE_iff K d).mpr fun i hi =>
    (K.exactAt_iff_isZero_homology i).mpr <| IsZero.of_iso (Z.isZero_of_isGE d i hi)
      (((DerivedCategory.homologyFunctorFactors (FGModuleCat.{u} R) i).app K).symm ≪≫
        (DerivedCategory.homologyFunctor _ i).mapIso eK)
  have hKLE : K.IsLE d := (CochainComplex.isLE_iff K d).mpr fun i hi =>
    (K.exactAt_iff_isZero_homology i).mpr <| IsZero.of_iso (Z.isZero_of_isLE d i hi)
      (((DerivedCategory.homologyFunctorFactors (FGModuleCat.{u} R) i).app K).symm ≪≫
        (DerivedCategory.homologyFunctor _ i).mapIso eK)
  have : QuasiIso (K.ιTruncLE d) := (K.quasiIso_ιTruncLE_iff d).mpr hKLE
  let K₁ := K.truncLE d
  have hK₁GE : K₁.IsGE d := (CochainComplex.isGE_iff K₁ d).mpr fun i hi =>
    (K₁.exactAt_iff_isZero_homology i).mpr <|
      IsZero.of_iso (K.isZero_of_isGE d i hi) (asIso (homologyMap (K.ιTruncLE d) i))
  have : QuasiIso (K₁.πTruncGE d) := (K₁.quasiIso_πTruncGE_iff d).mpr hK₁GE
  let K₂ := K₁.truncGE d
  have : K₂.IsStrictlyLE d := (CochainComplex.isStrictlyLE_iff K₂ d).mpr fun i hi =>
    IsZero.of_iso (K₁.isZero_of_isStrictlyLE d i hi) (K₁.truncGEXIso d i (by omega))
  obtain ⟨A, ⟨eS⟩⟩ := K₂.exists_iso_single d
  refine ⟨A, ⟨eK.symm ≪≫ (asIso (DerivedCategory.Q.map (K.ιTruncLE d))).symm ≪≫
    asIso (DerivedCategory.Q.map (K₁.πTruncGE d)) ≪≫ DerivedCategory.Q.mapIso eS ≪≫
    (DerivedCategory.singleFunctorIsoCompQ (FGModuleCat.{u} R) d).app A⟩⟩

private lemma exists_boundedAbove_projective_aux
    [HasDerivedCategory.{w₁} (FGModuleCat.{u} R)] :
    ∀ (k : ℕ) (X : DerivedCategory (FGModuleCat.{u} R)) (a b : ℤ),
      X.IsGE a → X.IsLE b → b + 1 - a ≤ (k : ℤ) →
      ∃ (F : CochainComplex (FGModuleCat.{u} R) ℤ),
        (∀ n : ℤ, Projective (F.X n)) ∧ F.IsStrictlyLE b ∧
        Nonempty (DerivedCategory.Q.obj F ≅ X)
  | 0, X, a, b, hGE, hLE, hlen => by
      have := hGE; have := hLE
      have hX : IsZero X := by
        apply derived_isZero_of_forall
        intro n
        by_cases hn : n < a
        · exact X.isZero_of_isGE a n hn
        · exact X.isZero_of_isLE b n (by omega)
      refine ⟨0, fun n => ?_, ?_,
        ⟨(DerivedCategory.Q.map_isZero (Limits.isZero_zero _)).iso hX⟩⟩
      · exact Projective.of_iso (HomologicalComplex.eval _ _ n |>.map_isZero
          (Limits.isZero_zero _)).isoZero.symm inferInstance
      · exact (CochainComplex.isStrictlyLE_iff _ b).mpr fun i _ =>
          (HomologicalComplex.eval _ _ i).map_isZero (Limits.isZero_zero _)
  | k + 1, X, a, b, hGE, hLE, hlen => by
      have := hGE; have := hLE
      let t := DerivedCategory.TStructure.t (C := FGModuleCat.{u} R)
      have htri := t.triangleLEGT_distinguished (b - 1) X
      let X₁ : DerivedCategory (FGModuleCat.{u} R) := (t.truncLE (b - 1)).obj X
      let X₂ : DerivedCategory (FGModuleCat.{u} R) := (t.truncGT (b - 1)).obj X
      have hX₁_LE : X₁.IsLE (b - 1) := inferInstance
      have hX₁_GE : X₁.IsGE a := inferInstance
      obtain ⟨F₁, hP₁, hLE₁, ⟨e₁⟩⟩ :=
        exists_boundedAbove_projective_aux k X₁ a (b - 1) hX₁_GE hX₁_LE
          (by push_cast at hlen; omega)
      have := hP₁; have := hLE₁
      have hX₂_GE : X₂.IsGE b := by have : t.IsGE X₂ (b - 1 + 1) := inferInstance; exact t.isGE_of_ge X₂ b (b - 1 + 1) (by omega)
      have hX₂_LE : X₂.IsLE b := inferInstance
      obtain ⟨M₂, ⟨eX₂⟩⟩ := exists_iso_single_of_isGE_isLE X₂ b
      obtain ⟨F₂, hP₂, hLE₂, ⟨e₂⟩⟩ := exists_projRes_single M₂ b
      have := hP₂; have := hLE₂
      have hrot : ((t.triangleLEGT (b - 1)).obj X).invRotate ∈
          distTriang (DerivedCategory (FGModuleCat.{u} R)) :=
        inv_rot_of_distTriang _ htri
      let F₂s : CochainComplex (FGModuleCat.{u} R) ℤ := F₂⟦(-1 : ℤ)⟧
      have hPF₂s : ∀ n, Projective (F₂s.X n) := fun n => hP₂ (n + -1)
      have : F₂s.IsStrictlyLE (b + 1) := F₂.isStrictlyLE_shift b (-1) (b + 1) (by omega)
      have : F₂s.IsKProjective :=
        CochainComplex.isKProjective_of_projective F₂s (b + 1)
      let e₂s : DerivedCategory.Q.obj F₂s ≅ X₂⟦(-1 : ℤ)⟧ :=
        (DerivedCategory.Q.commShiftIso (-1)).app F₂ ≪≫
          (CategoryTheory.shiftFunctor _ (-1)).mapIso (e₂ ≪≫ eX₂.symm)
      let gD : DerivedCategory.Q.obj F₂s ⟶ DerivedCategory.Q.obj F₁ :=
        e₂s.hom ≫ ((t.triangleLEGT (b - 1)).obj X).invRotate.mor₁ ≫ e₁.inv
      let eQh := DerivedCategory.quotientCompQhIso (FGModuleCat.{u} R)
      obtain ⟨gh, hgh⟩ :=
        (CochainComplex.IsKProjective.Qh_map_bijective F₂s
          ((HomotopyCategory.quotient _ _).obj F₁)).2
          (eQh.hom.app F₂s ≫ gD ≫ eQh.inv.app F₁)
      obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective gh
      have hφ : DerivedCategory.Q.map φ = gD := by
        have h1 := eQh.inv.app F₂s ≫= hgh =≫ eQh.hom.app F₁
        simp only [assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, comp_id] at h1
        have h2 := eQh.hom.naturality φ
        dsimp at h2
        rw [← h1, h2, ← assoc, Iso.inv_hom_id_app, id_comp]
      let F : CochainComplex (FGModuleCat.{u} R) ℤ := CochainComplex.mappingCone φ
      have hPF : ∀ n : ℤ, Projective (F.X n) := fun n => by
        let bpIso : F.X n ≅ F₂s.X (n + 1) ⊞ F₁.X n :=
          { hom := biprod.lift (coneFstV φ n (n + 1) rfl)
              ((CochainComplex.mappingCone.snd φ).v n n (add_zero n))
            inv := biprod.desc ((CochainComplex.mappingCone.inl φ).v (n + 1) n (by omega))
              ((CochainComplex.mappingCone.inr φ).f n)
            hom_inv_id := by
              rw [biprod.lift_desc]; exact CochainComplex.mappingCone.id_X φ n (n + 1) rfl
            inv_hom_id := by
              apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
                simp [inl_v_coneFstV,
                  inr_f_coneFstV] }
        exact @Projective.of_iso _ _ _ _ bpIso.symm (@projective_biprod _ _ _ _ _ (hP₂ (n + 1 + -1)) (hP₁ n))
      have hLEF : F.IsStrictlyLE b := by
        refine (CochainComplex.isStrictlyLE_iff F b).mpr fun n hn => ?_
        rw [CochainComplex.mappingCone.isZero_X_iff]
        refine ⟨?_, F₁.isZero_of_isStrictlyLE (b - 1) n (by omega)⟩
        change IsZero (F₂.X (n + 1 + -1))
        exact F₂.isZero_of_isStrictlyLE b (n + 1 + -1) (by omega)
      have hFtri : DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ) ∈
          distTriang (DerivedCategory (FGModuleCat.{u} R)) :=
        DerivedCategory.mappingCone_triangle_distinguished φ
      have harrow : Arrow.mk (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ)).mor₁ ≅
          Arrow.mk ((t.triangleLEGT (b - 1)).obj X).invRotate.mor₁ :=
        Arrow.isoMk e₂s e₁ (by
          have hq : DerivedCategory.Q.map φ ≫ e₁.hom =
              e₂s.hom ≫ ((t.triangleLEGT (b - 1)).obj X).invRotate.mor₁ := by
            exact (congrArg (· ≫ e₁.hom) hφ).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁.inv_hom_id).trans (Category.comp_id _)))))
          exact hq.symm)
      obtain ⟨eTri, _⟩ := exists_iso_of_arrow_iso _ _ hFtri hrot harrow
      exact ⟨F, hPF, hLEF, ⟨Triangle.π₃.mapIso eTri⟩⟩

private lemma exists_boundedAbove_projective
    [HasDerivedCategory.{w₁} (FGModuleCat.{u} R)]
    (X : BoundedDerivedFG R) :
    ∃ (F : CochainComplex (FGModuleCat.{u} R) ℤ) (b : ℤ),
      (∀ n : ℤ, Projective (F.X n)) ∧ F.IsStrictlyLE b ∧
      Nonempty (DerivedCategory.Q.obj F ≅ X.obj) := by
  obtain ⟨⟨a, hGE⟩, ⟨b, hLE⟩⟩ := X.2
  obtain ⟨F, hP, hLEF, he⟩ := exists_boundedAbove_projective_aux (b + 1 - a).toNat X.obj a b
    hGE hLE (by omega)
  exact ⟨F, b, hP, hLEF, he⟩

omit [IsNoetherianRing R] in
/-- For a fully faithful additive functor `U`, `U.mapHomotopyCategory` is fully faithful. -/
private lemma mapHomotopyCategory_map_bijective
    (K L : CochainComplex (FGModuleCat.{u} R) ℤ) :
    Function.Bijective (((fgForget R).mapHomotopyCategory (ComplexShape.up ℤ)).map :
      ((HomotopyCategory.quotient _ _).obj K ⟶ (HomotopyCategory.quotient _ _).obj L) → _) := by
  let ff := (ModuleCat.isFG R).fullyFaithfulι
  constructor
  · intro f₁ f₂ heq
    obtain ⟨φ₁, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f₁
    obtain ⟨φ₂, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f₂
    have heq' : (HomotopyCategory.quotient _ _).map
        (((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).map φ₁) =
        (HomotopyCategory.quotient _ _).map
        (((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).map φ₂) := by
      have h1 : ((fgForget R).mapHomotopyCategory (ComplexShape.up ℤ)).map
          ((HomotopyCategory.quotient _ _).map φ₁) =
          (HomotopyCategory.quotient _ _).map
            (((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).map φ₁) := rfl
      have h2 : ((fgForget R).mapHomotopyCategory (ComplexShape.up ℤ)).map
          ((HomotopyCategory.quotient _ _).map φ₂) =
          (HomotopyCategory.quotient _ _).map
            (((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).map φ₂) := rfl
      exact h1.symm.trans (heq.trans h2)
    let H := HomotopyCategory.homotopyOfEq _ _ heq'
    refine HomotopyCategory.eq_of_homotopy φ₁ φ₂
      { hom := fun i j => ff.preimage (H.hom i j)
        zero := fun i j hij => ff.map_injective (by
          rw [ff.map_preimage (H.hom i j), (ModuleCat.isFG R).ι.map_zero]; exact H.zero i j hij)
        comm := fun i => ff.map_injective (by
          have hi := H.comm i
          simp only [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
            prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp),
            Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_obj_d] at hi ⊢
          rw [(ModuleCat.isFG R).ι.map_add, (ModuleCat.isFG R).ι.map_add,
            (ModuleCat.isFG R).ι.map_comp, (ModuleCat.isFG R).ι.map_comp,
            ff.map_preimage (H.hom (i + 1) i), ff.map_preimage (H.hom i (i - 1))]
          exact hi) }
  · intro g
    obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
    let φ : K ⟶ L :=
      { f := fun n => ff.preimage (ψ.f n)
        comm' := fun i j _ => ff.map_injective (by
          have hci : (ModuleCat.isFG R).ι.map (ff.preimage (ψ.f i) ≫ L.d i j) =
              ψ.f i ≫ (ModuleCat.isFG R).ι.map (L.d i j) :=
            ((ModuleCat.isFG R).ι.map_comp _ _).trans (congrArg (· ≫ _) (ff.map_preimage (ψ.f i)))
          have hcj : (ModuleCat.isFG R).ι.map (K.d i j ≫ ff.preimage (ψ.f j)) =
              (ModuleCat.isFG R).ι.map (K.d i j) ≫ ψ.f j :=
            ((ModuleCat.isFG R).ι.map_comp _ _).trans (congrArg (_ ≫ ·) (ff.map_preimage (ψ.f j)))
          exact hci.trans ((ψ.comm i j).trans hcj.symm)) }
    refine ⟨(HomotopyCategory.quotient _ _).map φ, ?_⟩
    have hφ : ((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).map φ = ψ :=
      HomologicalComplex.Hom.ext (funext fun n => ff.map_preimage (ψ.f n))
    exact congrArg (HomotopyCategory.quotient _ _).map hφ

/-- `toDerivedMod R : D^b(mod R) ⥤ D(Mod R)` is fully faithful for Noetherian `R`. -/
private noncomputable def fullyFaithfulToDerivedMod
    [HasDerivedCategory.{w₁} (FGModuleCat.{u} R)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} R)] :
    (toDerivedMod R).FullyFaithful := by
  suffices hbij : ∀ {X Y : BoundedDerivedFG R},
      Function.Bijective ((toDerivedMod R).map : (X ⟶ Y) → _) from
    { preimage := fun {X Y} f => (hbij.2 f).choose
      map_preimage := fun {X Y} f => (hbij.2 f).choose_spec
      preimage_map := fun {X Y} f => hbij.1 (hbij.2 ((toDerivedMod R).map f)).choose_spec }
  intro X Y
  obtain ⟨F, b, hPF, hLEF, ⟨eX⟩⟩ := exists_boundedAbove_projective X
  have := hPF; have := hLEF
  obtain ⟨L, ⟨eY⟩⟩ : ∃ L : CochainComplex (FGModuleCat.{u} R) ℤ,
      Nonempty (DerivedCategory.Q.obj L ≅ Y.obj) :=
    ⟨DerivedCategory.Q.objPreimage Y.obj, ⟨DerivedCategory.Q.objObjPreimageIso Y.obj⟩⟩
  have : F.IsKProjective :=
    CochainComplex.isKProjective_of_projective F (b)
  let UF : CochainComplex (ModuleCat.{u} R) ℤ := ((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).obj F
  let UL : CochainComplex (ModuleCat.{u} R) ℤ := ((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).obj L
  have : ∀ n, Projective (UF.X n) := fun n => projective_mod_of_fg (F.X n)
  have : UF.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff UF b).mpr fun n hn =>
    (fgForget R).map_isZero (F.isZero_of_isStrictlyLE b n hn)
  have : UF.IsKProjective :=
    CochainComplex.isKProjective_of_projective UF (b)
  let MD := (fgForget R).mapDerivedCategory
  have hMD_bij : Function.Bijective
      (MD.map : (DerivedCategory.Q.obj F ⟶ DerivedCategory.Q.obj L) → _) := by
    let fac := (fgForget R).mapDerivedCategoryFactorsh
    let eQ₁ := DerivedCategory.quotientCompQhIso (FGModuleCat.{u} R)
    let eQ₂ := DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)
    let qF := (HomotopyCategory.quotient _ _).obj F
    let qL := (HomotopyCategory.quotient _ _).obj L
    have h1 : Function.Bijective (DerivedCategory.Qh.map : (qF ⟶ qL) → _) :=
      CochainComplex.IsKProjective.Qh_map_bijective F qL
    have h2 : Function.Bijective (((fgForget R).mapHomotopyCategory (ComplexShape.up ℤ)).map :
        (qF ⟶ qL) → _) := mapHomotopyCategory_map_bijective F L
    have h3 : Function.Bijective (DerivedCategory.Qh.map :
        ((HomotopyCategory.quotient _ _).obj UF ⟶ (HomotopyCategory.quotient _ _).obj UL) → _) :=
      CochainComplex.IsKProjective.Qh_map_bijective UF ((HomotopyCategory.quotient _ _).obj UL)
    have hcomp : Function.Bijective
        (fun α : qF ⟶ qL => MD.map (DerivedCategory.Qh.map α)) := by
      have h32 : Function.Bijective (fun α : qF ⟶ qL =>
          DerivedCategory.Qh.map (((fgForget R).mapHomotopyCategory (ComplexShape.up ℤ)).map α)) :=
        h3.comp h2
      have hconj : Function.Bijective
          (fun β : DerivedCategory.Qh.obj (((fgForget R).mapHomotopyCategory (ComplexShape.up ℤ)).obj qF) ⟶
              DerivedCategory.Qh.obj (((fgForget R).mapHomotopyCategory (ComplexShape.up ℤ)).obj qL) =>
            fac.hom.app qF ≫ β ≫ fac.inv.app qL) :=
        ⟨fun β₁ β₂ h => by
          have := fac.inv.app qF ≫= h =≫ fac.hom.app qL
          simpa using this,
         fun γ => ⟨fac.inv.app qF ≫ γ ≫ fac.hom.app qL, by simp⟩⟩
      have heq_fn : (fun α : qF ⟶ qL => MD.map (DerivedCategory.Qh.map α)) =
          (fun β => fac.hom.app qF ≫ β ≫ fac.inv.app qL) ∘
          (fun α : qF ⟶ qL => DerivedCategory.Qh.map (((fgForget R).mapHomotopyCategory (ComplexShape.up ℤ)).map α)) := by
        funext α
        exact (cancel_mono (fac.hom.app qL)).mp (by simpa [assoc] using fac.hom.naturality α)
      rw [heq_fn]; exact hconj.comp h32
    have hMD_Qh : Function.Bijective (MD.map :
        (DerivedCategory.Qh.obj qF ⟶ DerivedCategory.Qh.obj qL) → _) := by
      exact (Function.Bijective.of_comp_iff MD.map h1).mp hcomp
    let preIso : (DerivedCategory.Qh.obj qF ⟶ DerivedCategory.Qh.obj qL) ≃
        (DerivedCategory.Q.obj F ⟶ DerivedCategory.Q.obj L) :=
      { toFun := fun u => eQ₁.inv.app F ≫ u ≫ eQ₁.hom.app L
        invFun := fun v => eQ₁.hom.app F ≫ v ≫ eQ₁.inv.app L
        left_inv := fun u => by simp [qF, qL]
        right_inv := fun v => by simp [qF, qL] }
    let postIso : (MD.obj (DerivedCategory.Qh.obj qF) ⟶ MD.obj (DerivedCategory.Qh.obj qL)) ≃
        (MD.obj (DerivedCategory.Q.obj F) ⟶ MD.obj (DerivedCategory.Q.obj L)) :=
      { toFun := fun u => MD.map (eQ₁.inv.app F) ≫ u ≫ MD.map (eQ₁.hom.app L)
        invFun := fun v => MD.map (eQ₁.hom.app F) ≫ v ≫ MD.map (eQ₁.inv.app L)
        left_inv := fun u => by simp [qF, qL, ← Functor.map_comp]
        right_inv := fun v => by simp [qF, qL, ← Functor.map_comp] }
    have : (MD.map : (DerivedCategory.Q.obj F ⟶ DerivedCategory.Q.obj L) → _) =
        postIso ∘ MD.map ∘ preIso.symm := by
      ext v; simp [preIso, postIso]
    rw [this]
    exact postIso.bijective.comp (hMD_Qh.comp preIso.symm.bijective)
  have hMD_XY : Function.Bijective (MD.map : (X.obj ⟶ Y.obj) → _) := by
    let e1 : (DerivedCategory.Q.obj F ⟶ DerivedCategory.Q.obj L) ≃ (X.obj ⟶ Y.obj) :=
      { toFun := fun u => eX.inv ≫ u ≫ eY.hom
        invFun := fun v => eX.hom ≫ v ≫ eY.inv
        left_inv := fun u => by simp
        right_inv := fun v => by simp }
    let e2 : (MD.obj (DerivedCategory.Q.obj F) ⟶ MD.obj (DerivedCategory.Q.obj L)) ≃
        (MD.obj X.obj ⟶ MD.obj Y.obj) :=
      { toFun := fun u => MD.map eX.inv ≫ u ≫ MD.map eY.hom
        invFun := fun v => MD.map eX.hom ≫ v ≫ MD.map eY.inv
        left_inv := fun u => by simp [← Functor.map_comp]
        right_inv := fun v => by simp [← Functor.map_comp] }
    have hMDeq : (MD.map : (X.obj ⟶ Y.obj) → _) = e2 ∘ (MD.map : (DerivedCategory.Q.obj F ⟶ DerivedCategory.Q.obj L) → _) ∘ e1.symm := by
      funext v; dsimp only [Function.comp_apply, e1, e2, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; rw [MD.map_comp, MD.map_comp, assoc, assoc, ← MD.map_comp, Iso.inv_hom_id, MD.map_id, comp_id, ← assoc, ← MD.map_comp, Iso.inv_hom_id, MD.map_id, id_comp]
    rw [hMDeq]
    exact e2.bijective.comp (hMD_bij.comp e1.symm.bijective)
  exact hMD_XY.comp ((ObjectProperty.fullyFaithfulι _).map_bijective (X := X) (Y := Y))

/-- A fully faithful triangulated functor reflects distinguished triangles. -/
private lemma reflects_distTriang_toDerivedMod
    [HasDerivedCategory.{w₁} (FGModuleCat.{u} R)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} R)]
    (T : Triangle (BoundedDerivedFG R))
    (hT : (toDerivedMod R).mapTriangle.obj T ∈
      distTriang (DerivedCategory (ModuleCat.{u} R))) :
    T ∈ distTriang (BoundedDerivedFG R) := by
  let ff := fullyFaithfulToDerivedMod.{u, w₁, w₂} (R := R)
  obtain ⟨Z', g', h', hT'⟩ := distinguished_cocone_triangle T.mor₁
  have hFT' : (toDerivedMod R).mapTriangle.obj (Triangle.mk T.mor₁ g' h') ∈
      distTriang (DerivedCategory (ModuleCat.{u} R)) :=
    (toDerivedMod R).map_distinguished _ hT'
  obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism _ _ hT hFT'
    (𝟙 ((toDerivedMod R).obj T.obj₁)) (𝟙 ((toDerivedMod R).obj T.obj₂))
    (by change (toDerivedMod R).map T.mor₁ ≫ 𝟙 _ = 𝟙 _ ≫ (toDerivedMod R).map T.mor₁; rw [comp_id, id_comp])
  have hcIso : IsIso c := by
    let φ : (toDerivedMod R).mapTriangle.obj T ⟶
        (toDerivedMod R).mapTriangle.obj (Triangle.mk T.mor₁ g' h') :=
      Triangle.homMk _ _ (𝟙 ((toDerivedMod R).obj T.obj₁)) (𝟙 ((toDerivedMod R).obj T.obj₂)) c
        (by change (toDerivedMod R).map T.mor₁ ≫ 𝟙 _ = 𝟙 _ ≫ (toDerivedMod R).map T.mor₁; rw [comp_id, id_comp]) hc₁ hc₂
    have h1 : IsIso φ.hom₁ := inferInstanceAs (IsIso (𝟙 ((toDerivedMod R).obj T.obj₁)))
    have h2 : IsIso φ.hom₂ := inferInstanceAs (IsIso (𝟙 ((toDerivedMod R).obj T.obj₂)))
    exact isIso₃_of_isIso₁₂ φ hT hFT' h1 h2
  let c₀ : T.obj₃ ≅ Z' := ff.preimageIso (@asIso _ _ _ _ c hcIso)
  refine isomorphic_distinguished _ hT' _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) c₀
      (by change T.mor₁ ≫ 𝟙 T.obj₂ = 𝟙 T.obj₁ ≫ T.mor₁; rw [comp_id, id_comp]) ?_ ?_)
  · apply ff.map_injective
    change (toDerivedMod R).map (T.mor₂ ≫ ff.preimage c) = (toDerivedMod R).map (𝟙 T.obj₂ ≫ g')
    rw [(toDerivedMod R).map_comp, ff.map_preimage c, id_comp]
    exact hc₁.trans (id_comp _)
  · apply ff.map_injective
    have hlhs : (toDerivedMod R).map
        (T.mor₃ ≫ (CategoryTheory.shiftFunctor (BoundedDerivedFG R) (1 : ℤ)).map (Iso.refl T.obj₁).hom) =
        (toDerivedMod R).map T.mor₃ := by
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, comp_id]
    have hrhs : (toDerivedMod R).map (ff.preimage c ≫ h') = c ≫ (toDerivedMod R).map h' :=
      ((toDerivedMod R).map_comp _ _).trans (congrArg (· ≫ _) (ff.map_preimage c))
    exact hlhs.trans (Eq.trans (by
      have h'2 : ((toDerivedMod R).map T.mor₃ ≫
            ((toDerivedMod R).commShiftIso 1).hom.app T.obj₁) ≫
            (CategoryTheory.shiftFunctor _ (1 : ℤ)).map (𝟙 ((toDerivedMod R).obj T.obj₁)) =
          c ≫ (toDerivedMod R).map h' ≫ ((toDerivedMod R).commShiftIso 1).hom.app T.obj₁ := hc₂
      have h'3 : (toDerivedMod R).map T.mor₃ ≫
            ((toDerivedMod R).commShiftIso 1).hom.app T.obj₁ =
          c ≫ (toDerivedMod R).map h' ≫ ((toDerivedMod R).commShiftIso 1).hom.app T.obj₁ :=
        (((Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map_id _).symm)).trans h'2)
      have h'4 := h'3 =≫ ((toDerivedMod R).commShiftIso 1).inv.app T.obj₁
      have hL' : ((toDerivedMod R).map T.mor₃ ≫ ((toDerivedMod R).commShiftIso 1).hom.app T.obj₁) ≫
          ((toDerivedMod R).commShiftIso 1).inv.app T.obj₁ = (toDerivedMod R).map T.mor₃ :=
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (((toDerivedMod R).commShiftIso 1).hom_inv_id_app T.obj₁))).trans (Category.comp_id _)
      have hR' : (c ≫ (toDerivedMod R).map h' ≫ ((toDerivedMod R).commShiftIso 1).hom.app T.obj₁) ≫
          ((toDerivedMod R).commShiftIso 1).inv.app T.obj₁ = c ≫ (toDerivedMod R).map h' :=
        (Category.assoc _ _ _).trans (congrArg (c ≫ ·) (((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (((toDerivedMod R).commShiftIso 1).hom_inv_id_app T.obj₁))).trans
            (Category.comp_id _)))
      exact hL'.symm.trans (h'4.trans hR')) hrhs.symm)

end BoundedProjectiveResolutions

/-! ### Section 4: Every object in `perfectComplexes R` has a strictly perfect resolution -/

section StrictlyPerfect

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  [HasDerivedCategory.{w₁} (FGModuleCat.{u} R)]

private def IsStrictlyPerfect (P : CochainComplex (FGModuleCat.{u} R) ℤ) : Prop :=
  (∀ n : ℤ, Projective (P.X n)) ∧ ∃ a b : ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE b

private def hasStrictlyPerfect (R : Type u) [CommRing R] [IsNoetherianRing R]
    [HasDerivedCategory.{w₁} (FGModuleCat.{u} R)] :
    ObjectProperty (BoundedDerivedFG R) :=
  fun G => ∃ P : CochainComplex (FGModuleCat.{u} R) ℤ,
    IsStrictlyPerfect P ∧ Nonempty (DerivedCategory.Q.obj P ≅ G.obj)

private instance : (hasStrictlyPerfect.{u, w₁} R).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨P, hP, ⟨eP⟩⟩
    exact ⟨P, hP, ⟨eP ≪≫ DerivedCategory.Bounded.ι.mapIso e⟩⟩

private instance : (hasStrictlyPerfect.{u, w₁} R).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _, 0,
    ⟨fun n => Projective.of_iso
        ((HomologicalComplex.eval _ _ n).map_isZero (Limits.isZero_zero _)).isoZero.symm
        inferInstance,
      0, 0,
      (CochainComplex.isStrictlyGE_iff _ 0).mpr fun i _ =>
        (HomologicalComplex.eval _ _ i).map_isZero (Limits.isZero_zero _),
      (CochainComplex.isStrictlyLE_iff _ 0).mpr fun i _ =>
        (HomologicalComplex.eval _ _ i).map_isZero (Limits.isZero_zero _)⟩,
    ⟨(DerivedCategory.Q.map_isZero (Limits.isZero_zero _)).iso
      (DerivedCategory.Bounded.ι.map_isZero (Limits.isZero_zero _))⟩⟩

private instance : (hasStrictlyPerfect.{u, w₁} R).IsStableUnderShift ℤ where
  isStableUnderShiftBy s := ⟨fun X ⟨P, ⟨hProj, a, b, hGE, hLE⟩, ⟨eP⟩⟩ => by
    have := hGE; have := hLE
    refine ⟨P⟦s⟧, ⟨fun n => hProj (n + s), a - s, b - s,
      P.isStrictlyGE_shift a s (a - s) (by omega),
      P.isStrictlyLE_shift b s (b - s) (by omega)⟩,
      ⟨(DerivedCategory.Q.commShiftIso s).app P ≪≫
        (CategoryTheory.shiftFunctor _ s).mapIso eP ≪≫
        (DerivedCategory.Bounded.ι.commShiftIso s).symm.app X⟩⟩⟩

private instance : (hasStrictlyPerfect.{u, w₁} R).IsTriangulated where
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ => by
    obtain ⟨P₁, ⟨hProj₁, a₁, b₁, hGE₁, hLE₁⟩, ⟨e₁⟩⟩ := h₁
    obtain ⟨P₃, ⟨hProj₃, a₃, b₃, hGE₃, hLE₃⟩, ⟨e₃⟩⟩ := h₃
    have := hProj₁; have := hGE₁; have := hLE₁
    have := hProj₃; have := hGE₃; have := hLE₃
    have hTD : (DerivedCategory.Bounded.ι.mapTriangle.obj T).invRotate ∈
        distTriang (DerivedCategory (FGModuleCat.{u} R)) :=
      inv_rot_of_distTriang _ (DerivedCategory.Bounded.ι.map_distinguished T hT)
    let P₃s : CochainComplex (FGModuleCat.{u} R) ℤ := P₃⟦(-1 : ℤ)⟧
    have hPP₃s : ∀ n, Projective (P₃s.X n) := fun n => hProj₃ (n + -1)
    have : P₃s.IsStrictlyGE (a₃ + 1) := P₃.isStrictlyGE_shift a₃ (-1) (a₃ + 1) (by omega)
    have : P₃s.IsStrictlyLE (b₃ + 1) := P₃.isStrictlyLE_shift b₃ (-1) (b₃ + 1) (by omega)
    have : P₃s.IsKProjective :=
      CochainComplex.isKProjective_of_projective P₃s (b₃ + 1)
    let e₃s : DerivedCategory.Q.obj P₃s ≅ T.obj₃.obj⟦(-1 : ℤ)⟧ :=
      (DerivedCategory.Q.commShiftIso (-1)).app P₃ ≪≫
        (CategoryTheory.shiftFunctor _ (-1)).mapIso e₃
    let gD : DerivedCategory.Q.obj P₃s ⟶ DerivedCategory.Q.obj P₁ :=
      e₃s.hom ≫ (DerivedCategory.Bounded.ι.mapTriangle.obj T).invRotate.mor₁ ≫ e₁.inv
    let eQh := DerivedCategory.quotientCompQhIso (FGModuleCat.{u} R)
    obtain ⟨gh, hgh⟩ :=
      (CochainComplex.IsKProjective.Qh_map_bijective P₃s
        ((HomotopyCategory.quotient _ _).obj P₁)).2
        (eQh.hom.app P₃s ≫ gD ≫ eQh.inv.app P₁)
    obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective gh
    have hφ : DerivedCategory.Q.map φ = gD := by
      have h1 := eQh.inv.app P₃s ≫= hgh =≫ eQh.hom.app P₁
      simp only [assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, comp_id] at h1
      have h2 := eQh.hom.naturality φ
      dsimp at h2
      rw [← h1, h2, ← assoc, Iso.inv_hom_id_app, id_comp]
    let P₂ : CochainComplex (FGModuleCat.{u} R) ℤ := CochainComplex.mappingCone φ
    have hProj₂ : ∀ n : ℤ, Projective (P₂.X n) := fun n => by
      let bpIso : P₂.X n ≅ P₃s.X (n + 1) ⊞ P₁.X n :=
        { hom := biprod.lift (coneFstV φ n (n + 1) rfl)
            ((CochainComplex.mappingCone.snd φ).v n n (add_zero n))
          inv := biprod.desc ((CochainComplex.mappingCone.inl φ).v (n + 1) n (by omega))
            ((CochainComplex.mappingCone.inr φ).f n)
          hom_inv_id := by
            rw [biprod.lift_desc]; exact CochainComplex.mappingCone.id_X φ n (n + 1) rfl
          inv_hom_id := by
            apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
              simp [inl_v_coneFstV,
                inr_f_coneFstV] }
      exact @Projective.of_iso _ _ _ _ bpIso.symm (@projective_biprod _ _ _ _ _ (hProj₃ (n + 1 + -1)) (hProj₁ n))
    have hGE₂ : P₂.IsStrictlyGE (min a₃ a₁) :=
      (CochainComplex.isStrictlyGE_iff P₂ (min a₃ a₁)).mpr fun n hn =>
        (CochainComplex.mappingCone.isZero_X_iff φ n).mpr
          ⟨P₃.isZero_of_isStrictlyGE a₃ (n + 1 + -1) (by omega),
           P₁.isZero_of_isStrictlyGE a₁ n (by omega)⟩
    have hLE₂ : P₂.IsStrictlyLE (max b₃ b₁) :=
      (CochainComplex.isStrictlyLE_iff P₂ (max b₃ b₁)).mpr fun n hn =>
        (CochainComplex.mappingCone.isZero_X_iff φ n).mpr
          ⟨P₃.isZero_of_isStrictlyLE b₃ (n + 1 + -1) (by omega),
           P₁.isZero_of_isStrictlyLE b₁ n (by omega)⟩
    obtain ⟨eTri, _⟩ := exists_iso_of_arrow_iso _ _
      (DerivedCategory.mappingCone_triangle_distinguished φ) hTD
      (Arrow.isoMk e₃s e₁ (by
          have hq : DerivedCategory.Q.map φ ≫ e₁.hom =
              e₃s.hom ≫ (DerivedCategory.Bounded.ι.mapTriangle.obj T).invRotate.mor₁ := by
            exact (congrArg (· ≫ e₁.hom) hφ).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁.inv_hom_id).trans (Category.comp_id _)))))
          exact hq.symm))
    exact ⟨P₂, ⟨hProj₂, min a₃ a₁, max b₃ b₁, hGE₂, hLE₂⟩, ⟨Triangle.π₃.mapIso eTri⟩⟩

private instance : (hasStrictlyPerfect.{u, w₁} R).IsStableUnderRetracts where
  of_retract {X Y} hret := by
    rintro ⟨P, ⟨hProjP, a, b, hGEP, hLEP⟩, ⟨eP⟩⟩
    have := hProjP; have := hGEP; have := hLEP
    exact (by
      let Hfn := fun n => DerivedCategory.Bounded.ι ⋙ DerivedCategory.homologyFunctor (FGModuleCat.{u} R) n
      have hX_GE : X.obj.IsGE a := by
        have hY_GE : Y.obj.IsGE a := DerivedCategory.TStructure.t.isGE_of_iso eP a
        refine derived_isGE_of_forall X.obj a fun n hn => isZero_of_id_zero _ ?_
        have h0 : (Hfn n).map hret.i ≫ (Hfn n).map hret.r = 𝟙 ((Hfn n).obj X) := by
          rw [← (Hfn n).map_comp, hret.retract, (Hfn n).map_id]
        exact h0.symm.trans (by rw [(Y.obj.isZero_of_isGE a n hn).eq_of_src ((Hfn n).map hret.r) 0, comp_zero])
      have hX_LE : X.obj.IsLE b := by
        have hY_LE : Y.obj.IsLE b := DerivedCategory.TStructure.t.isLE_of_iso eP b
        refine derived_isLE_of_forall X.obj b fun n hn => isZero_of_id_zero _ ?_
        have h0 : (Hfn n).map hret.i ≫ (Hfn n).map hret.r = 𝟙 ((Hfn n).obj X) := by
          rw [← (Hfn n).map_comp, hret.retract, (Hfn n).map_id]
        exact h0.symm.trans (by rw [(Y.obj.isZero_of_isLE b n hn).eq_of_src ((Hfn n).map hret.r) 0, comp_zero])
      obtain ⟨F, hProjF, hLEF, ⟨eF⟩⟩ :=
        exists_boundedAbove_projective_aux (b + 1 - a).toNat X.obj a b hX_GE hX_LE (by omega)
      have := hProjF; have := hLEF
      have : F.IsKProjective :=
        CochainComplex.isKProjective_of_projective F (b)
      have : P.IsKProjective :=
        CochainComplex.isKProjective_of_projective P (b)
      have hF_GE : F.IsGE a := (CochainComplex.isGE_iff F a).mpr fun n hn =>
        (F.exactAt_iff_isZero_homology n).mpr <|
          IsZero.of_iso (X.obj.isZero_of_isGE a n hn)
            (((DerivedCategory.homologyFunctorFactors (FGModuleCat.{u} R) n).app F).symm ≪≫
              (DerivedCategory.homologyFunctor _ n).mapIso eF)
      have := hF_GE
      have : QuasiIso (F.πTruncGE a) := (F.quasiIso_πTruncGE_iff a).mpr hF_GE
      let F' := F.truncGE a
      have hGE' : F'.IsStrictlyGE a := inferInstance
      have hLE' : F'.IsStrictlyLE b := by
        refine (CochainComplex.isStrictlyLE_iff F' b).mpr fun n hn => ?_
        by_cases hna : a < n
        · exact IsZero.of_iso (F.isZero_of_isStrictlyLE b n hn) (F.truncGEXIso a n hna)
        · by_cases heq : n = a
          · subst heq
            exact IsZero.of_iso
              (isZero_of_id_zero _ (by rw [← cancel_epi (F.pOpcycles n), comp_id, comp_zero]; exact (F.isZero_of_isStrictlyLE b n hn).eq_of_src _ 0))
              (F.truncGEXIsoOpcycles n)
          · exact F'.isZero_of_isStrictlyGE a n (by omega)
      -- Show `F.opcycles a` is projective via null-homotopy of `F ⟶ single (a - 1) (image d)`.
      have hProjOp : Projective (F.opcycles a) := by
        let d := F.d (a - 1) a
        let I := Limits.image d
        let α : F ⟶ (CochainComplex.singleFunctor (FGModuleCat.{u} R) (a - 1)).obj I :=
          { f := fun n =>
              if hn : n = a - 1 then
                eqToHom (congrArg F.X hn) ≫ Limits.factorThruImage d ≫
                  (singleObjXSelf (ComplexShape.up ℤ) (a - 1) I).inv ≫
                  eqToHom (by subst hn; rfl)
              else 0
            comm' := fun i j hij => by
              have rfl' : i + 1 = j := by simpa using hij
              subst rfl'
              by_cases hj : i + 1 = a - 1
              · have hne : i ≠ a - 1 := by omega
                simp only [dif_pos hj, dif_neg hne, zero_comp]
                have hi : i = a - 2 := by omega
                subst hi
                have hcomp : ∀ (m : ℤ) (hm : m = a - 1),
                    F.d (a - 2) m ≫ eqToHom (congrArg F.X hm) ≫ Limits.factorThruImage d = 0 := by
                  rintro m rfl
                  rw [eqToHom_refl, id_comp, ← cancel_mono (Limits.image.ι d), assoc,
                    Limits.image.fac, zero_comp]
                  exact F.d_comp_d (a - 2) (a - 1) a
                symm; simpa only [assoc, zero_comp] using hcomp (a - 2 + 1) hj =≫ ((singleObjXSelf (ComplexShape.up ℤ) (a - 1) I).inv ≫ eqToHom _)
              · simp only [dif_neg hj, comp_zero]
                by_cases hi : i = a - 1
                · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (a - 1) I (i + 1)
                    hj).eq_of_tgt _ _
                · simp only [dif_neg hi, zero_comp] }
        -- `Q.map α` factors through `Q.obj P`, hence is `0` because `P.X (a - 1) = 0`.
        let u : DerivedCategory.Q.obj F ⟶ DerivedCategory.Q.obj P :=
          eF.hom ≫ DerivedCategory.Bounded.ι.map hret.i ≫ eP.inv
        let v : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj
            ((CochainComplex.singleFunctor (FGModuleCat.{u} R) (a - 1)).obj I) :=
          eP.hom ≫ DerivedCategory.Bounded.ι.map hret.r ≫ eF.inv ≫ DerivedCategory.Q.map α
        have huv : u ≫ v = DerivedCategory.Q.map α := by
          simp only [u, v, assoc, Iso.inv_hom_id_assoc]
          rw [← DerivedCategory.Bounded.ι.map_comp_assoc, hret.retract, DerivedCategory.Bounded.ι.map_id, id_comp, Iso.hom_inv_id_assoc]
        have hv0 : v = 0 := by
          let eQh := DerivedCategory.quotientCompQhIso (FGModuleCat.{u} R)
          let S := (CochainComplex.singleFunctor (FGModuleCat.{u} R) (a - 1)).obj I
          obtain ⟨vh, hvh⟩ :=
            (CochainComplex.IsKProjective.Qh_map_bijective P
              ((HomotopyCategory.quotient _ _).obj S)).2
              (eQh.hom.app P ≫ v ≫ eQh.inv.app S)
          obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective vh
          have hψ0 : ψ = 0 := HomologicalComplex.Hom.ext <| funext fun n => by
            by_cases hn : n = a - 1
            · subst hn
              exact (P.isZero_of_isStrictlyGE a (a - 1) (by omega)).eq_of_src _ _
            · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (a - 1) I n hn).eq_of_tgt _ _
          have h0 := eQh.inv.app P ≫= hvh =≫ eQh.hom.app S
          simp only [hψ0, Functor.map_zero, zero_comp, comp_zero, assoc,
            Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app] at h0
          simpa using h0.symm
        have hQα : DerivedCategory.Q.map α = 0 := by rw [← huv, hv0, comp_zero]
        have hqα : (HomotopyCategory.quotient _ _).map α = 0 := by
          apply (CochainComplex.IsKProjective.Qh_map_bijective F _).1
          let eQh := DerivedCategory.quotientCompQhIso (FGModuleCat.{u} R)
          have h0 := eQh.hom.naturality α
          dsimp at h0
          rw [hQα, comp_zero] at h0
          rw [← cancel_mono (eQh.hom.app _), DerivedCategory.Qh.map_zero, zero_comp]
          exact h0
        let H : Homotopy α 0 :=
          HomotopyCategory.homotopyOfEq _ _ (hqα.trans (Functor.map_zero _ _ _).symm)
        have hcomm := H.comm (a - 1)
        rw [zero_f, add_zero,
          dNext_eq _ (show (ComplexShape.up ℤ).Rel (a - 1) a by simp),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (a - 2) (a - 1) by
            change a - 2 + 1 = a - 1; omega)] at hcomm
        have hprev : H.hom (a - 1) (a - 2) ≫
            ((CochainComplex.singleFunctor (FGModuleCat.{u} R) (a - 1)).obj I).d (a - 2) (a - 1) =
            0 := by
          have hz : IsZero
              (((CochainComplex.singleFunctor (FGModuleCat.{u} R) (a - 1)).obj I).X (a - 2)) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (a - 1) I (a - 2) (by omega)
          rw [hz.eq_of_tgt (H.hom (a - 1) (a - 2)) 0, zero_comp]
        rw [hprev, add_zero] at hcomm
        change (if hn : a - 1 = a - 1 then _ else 0) = _ at hcomm
        simp only [dif_pos rfl, eqToHom_refl, id_comp] at hcomm
        let retI : F.X a ⟶ I :=
          H.hom a (a - 1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (a - 1) I).hom
        have hretI : Limits.image.ι d ≫ retI = 𝟙 I := by
          rw [← cancel_epi (Limits.factorThruImage d), Limits.image.fac_assoc, comp_id]
          have h2 := hcomm =≫ (singleObjXSelf (ComplexShape.up ℤ) (a - 1) I).hom
          have hl : (Limits.factorThruImage d ≫
              (singleObjXSelf (ComplexShape.up ℤ) (a - 1) I).inv ≫ eqToHom (rfl : _ = _)) ≫
              (singleObjXSelf (ComplexShape.up ℤ) (a - 1) I).hom = Limits.factorThruImage d := by
            rw [eqToHom_refl, Category.comp_id, Category.assoc,
              (singleObjXSelf (ComplexShape.up ℤ) (a - 1) I).inv_hom_id, Category.comp_id]
          exact ((Category.assoc _ _ _).symm.trans h2.symm).trans hl
        have hd_kill : d ≫ (𝟙 (F.X a) - retI ≫ Limits.image.ι d) = 0 := by
          have hfac : d ≫ retI ≫ Limits.image.ι d = d := by
            calc d ≫ retI ≫ Limits.image.ι d
                = (Limits.factorThruImage d ≫ Limits.image.ι d) ≫ retI ≫ Limits.image.ι d := by
                    rw [Limits.image.fac d]
              _ = Limits.factorThruImage d ≫ (Limits.image.ι d ≫ retI) ≫ Limits.image.ι d := by
                    simp only [assoc]
              _ = d := by rw [hretI, id_comp, Limits.image.fac d]
          rw [Preadditive.comp_sub, comp_id, hfac, sub_self]
        let secOp : F.opcycles a ⟶ F.X a :=
          F.descOpcycles (𝟙 (F.X a) - retI ≫ Limits.image.ι d) (a - 1) (by simp) hd_kill
        have hsec : secOp ≫ F.pOpcycles a = 𝟙 (F.opcycles a) := by
          rw [← cancel_epi (F.pOpcycles a), comp_id,
            F.p_descOpcycles_assoc, Preadditive.sub_comp, id_comp, assoc]
          have hιp : Limits.image.ι d ≫ F.pOpcycles a = 0 := by
            rw [← cancel_epi (Limits.factorThruImage d), Limits.image.fac_assoc, comp_zero]
            exact F.d_pOpcycles (a - 1) a
          rw [hιp, comp_zero, sub_zero]
        exact projective_of_retract { i := secOp, r := F.pOpcycles a, retract := hsec }
      have hProj' : ∀ n : ℤ, Projective (F'.X n) := fun n => by
        by_cases hgt : a < n
        · exact Projective.of_iso (F.truncGEXIso a n hgt).symm inferInstance
        · by_cases heq : n = a
          · subst heq
            exact Projective.of_iso (F.truncGEXIsoOpcycles n).symm hProjOp
          · exact Projective.of_iso (F'.isZero_of_isStrictlyGE a n (by omega)).isoZero.symm
              inferInstance
      exact ⟨F', ⟨hProj', a, b, hGE', hLE'⟩,
        ⟨(asIso (DerivedCategory.Q.map (F.πTruncGE a))).symm ≪≫ eF⟩⟩)

private lemma exists_strictlyPerfect_of_perfect (G : BoundedDerivedFG R)
    (hG : perfectComplexes R G) :
    ∃ P : CochainComplex (FGModuleCat.{u} R) ℤ,
      IsStrictlyPerfect P ∧ Nonempty (DerivedCategory.Q.obj P ≅ G.obj) := by
  have hle : perfectComplexes.{u, w₁} R ≤ hasStrictlyPerfect.{u, w₁} R := by
    rw [ObjectProperty.triangEnvelope_le_iff]
    rintro X hX
    obtain ⟨rfl⟩ : Nonempty (X = freeUnit R) := ⟨by cases hX; rfl⟩
    have : Projective (FGModuleCat.of R R) :=
      projective_fg_of_mod (FGModuleCat.of R R)
        (ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R R))
    refine ⟨(CochainComplex.singleFunctor (FGModuleCat.{u} R) 0).obj (FGModuleCat.of R R),
      ⟨fun n => ?_, 0, 0, inferInstance, inferInstance⟩,
      ⟨(DerivedCategory.singleFunctorIsoCompQ (FGModuleCat.{u} R) 0).symm.app
        (FGModuleCat.of R R)⟩⟩
    by_cases hn : n = 0
    · subst hn
      exact Projective.of_iso (singleObjXSelf (ComplexShape.up ℤ) 0 (FGModuleCat.of R R)).symm inferInstance
    · exact Projective.of_iso
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (FGModuleCat.of R R) n hn).isoZero.symm
        inferInstance
  exact hle G hG

end StrictlyPerfect

/-! ### Section 5: Existence of the derived tensor functor `TG : D^b(mod R) ⥤ D^b(mod R)` -/

section ExistenceDerivedTensor

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  [HasDerivedCategory.{w₁} (FGModuleCat.{u} R)]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} R)]

omit [HasDerivedCategory.{w₂} (ModuleCat.{u} R)] in
private lemma bounded_of_strictlyBounded (K : CochainComplex (FGModuleCat.{u} R) ℤ)
    (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b] :
    DerivedCategory.TStructure.t.bounded (DerivedCategory.Q.obj K) :=
  ⟨⟨a, inferInstance⟩, ⟨b, inferInstance⟩⟩

/-- `forget₂ (FGModuleCat R) (ModuleCat R)` commutes with `tensorLeft M`. -/
private noncomputable def forgetTensorLeftIso (M : FGModuleCat.{u} R) :
    tensorLeft M ⋙ fgForget R ≅ fgForget R ⋙ tensorLeft M.obj :=
  Iso.refl _

private lemma essImage_toDerivedMod_single
    (Pfg : CochainComplex (FGModuleCat.{u} R) ℤ) (a b : ℤ)
    [Pfg.IsStrictlyGE a] [Pfg.IsStrictlyLE b]
    (TM : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R))
    (lift : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
      (tensorRightCochain (((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).obj Pfg) ⋙
        DerivedCategory.Q) TM)
    (M : FGModuleCat.{u} R) (k : ℤ) :
    ∃ Y : BoundedDerivedFG R,
      Nonempty ((toDerivedMod R).obj Y ≅
        TM.obj ((toDerivedMod R).obj
          ⟨(DerivedCategory.singleFunctor (FGModuleCat.{u} R) k).obj M,
            ⟨⟨k, inferInstance⟩, ⟨k, inferInstance⟩⟩⟩)) := by
  let P := ((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).obj Pfg
  let Kfg : CochainComplex (FGModuleCat.{u} R) ℤ :=
    (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).obj Pfg)⟦-k⟧
  have : CochainComplex.IsStrictlyGE (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).obj Pfg) a :=
    (CochainComplex.isStrictlyGE_iff _ a).mpr fun i hi =>
      (tensorLeft M).map_isZero (Pfg.isZero_of_isStrictlyGE a i hi)
  have : CochainComplex.IsStrictlyLE (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).obj Pfg) b :=
    (CochainComplex.isStrictlyLE_iff _ b).mpr fun i hi =>
      (tensorLeft M).map_isZero (Pfg.isZero_of_isStrictlyLE b i hi)
  have : Kfg.IsStrictlyGE (a + k) :=
    CochainComplex.isStrictlyGE_shift (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).obj Pfg) a (-k) (a + k)
      (by omega)
  have : Kfg.IsStrictlyLE (b + k) :=
    CochainComplex.isStrictlyLE_shift (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).obj Pfg) b (-k) (b + k)
      (by omega)
  let Y : BoundedDerivedFG R := ⟨DerivedCategory.Q.obj Kfg,
    bounded_of_strictlyBounded Kfg (a + k) (b + k)⟩
  let MD := (fgForget R).mapDerivedCategory
  have eUK : ((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).obj Kfg ≅
      (((tensorLeft M.obj).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)⟦-k⟧ :=
    (((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (-k)).app _
  have eSingle : (toDerivedMod R).obj
      ⟨(DerivedCategory.singleFunctor (FGModuleCat.{u} R) k).obj M,
        ⟨⟨k, inferInstance⟩, ⟨k, inferInstance⟩⟩⟩ ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) k).obj M.obj) :=
    ((fgForget R).mapDerivedCategorySingleFunctor k).app M ≪≫
      (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) k).app M.obj
  have eY : (toDerivedMod R).obj Y ≅
      TM.obj ((toDerivedMod R).obj
        ⟨(DerivedCategory.singleFunctor (FGModuleCat.{u} R) k).obj M,
          ⟨⟨k, inferInstance⟩, ⟨k, inferInstance⟩⟩⟩) :=
    ((fgForget R).mapDerivedCategoryFactors).app Kfg ≪≫
      DerivedCategory.Q.mapIso eUK ≪≫
      DerivedCategory.Q.mapIso (tensorLeftSingleIso M.obj k P).symm ≪≫
      (lift.iso.app ((CochainComplex.singleFunctor (ModuleCat.{u} R) k).obj M.obj)).symm ≪≫
      TM.mapIso eSingle.symm
  exact ⟨Y, ⟨eY⟩⟩

private lemma essImage_toDerivedMod_all
    (Pfg : CochainComplex (FGModuleCat.{u} R) ℤ) (a b : ℤ)
    [Pfg.IsStrictlyGE a] [Pfg.IsStrictlyLE b]
    (TM : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R))
    [TM.CommShift ℤ] [TM.IsTriangulated]
    (lift : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
      (tensorRightCochain (((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).obj Pfg) ⋙
        DerivedCategory.Q) TM)
    (X : BoundedDerivedFG R) :
    ∃ Y : BoundedDerivedFG R,
      Nonempty ((toDerivedMod R).obj Y ≅ TM.obj ((toDerivedMod R).obj X)) := by
  let ff := fullyFaithfulToDerivedMod.{u, w₁, w₂} (R := R)
  suffices haux : ∀ (m : ℕ) (X : BoundedDerivedFG R) (c d : ℤ),
      X.obj.IsGE c → X.obj.IsLE d → d + 1 - c ≤ (m : ℤ) →
      ∃ Y : BoundedDerivedFG R,
        Nonempty ((toDerivedMod R).obj Y ≅ TM.obj ((toDerivedMod R).obj X)) by
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := X.2
    exact haux (d + 1 - c).toNat X c d hc hd (by omega)
  intro m
  induction m with
  | zero =>
      intro X c d hc hd hlen
      have := hc; have := hd
      have hX0 : IsZero X.obj := by
        apply derived_isZero_of_forall
        intro n
        by_cases hn : n < c
        · exact X.obj.isZero_of_isGE c n hn
        · exact X.obj.isZero_of_isLE d n (by omega)
      have hX : IsZero X := by
        refine isZero_of_id_zero X ?_
        apply DerivedCategory.TStructure.t.bounded.fullyFaithfulι.map_injective
        exact hX0.eq_of_src _ _
      have hTM0 : IsZero (TM.obj ((toDerivedMod R).obj X)) := by
        have hFX0 : IsZero ((toDerivedMod R).obj X) := (toDerivedMod R).map_isZero hX
        have h0t : IsZero (DerivedCategory.Q.obj ((tensorRightCochain
            (((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).obj Pfg)).obj 0)) :=
          DerivedCategory.Q.map_isZero (cochain_isZero_of_forall _ fun n =>
            isZero_of_id_zero _ (by
              apply HomologicalComplex.mapBifunctor.hom_ext; intro p q hpq
              exact ((tensorRight _).map_isZero
                ((HomologicalComplex.eval _ _ p).map_isZero (Limits.isZero_zero _))).eq_of_src _ _))
        exact IsZero.of_iso h0t
          (TM.mapIso (hFX0.iso (DerivedCategory.Q.map_isZero (Limits.isZero_zero _))) ≪≫
            lift.iso.app 0)
      exact ⟨0, ⟨((toDerivedMod R).map_isZero (Limits.isZero_zero _)).iso hTM0⟩⟩
  | succ m ih =>
      intro X c d hc hd hlen
      have := hc; have := hd
      let t := DerivedCategory.TStructure.t (C := FGModuleCat.{u} R)
      have htri := t.triangleLEGT_distinguished (d - 1) X.obj
      have hX₁_LE : ((t.truncLE (d - 1)).obj X.obj).IsLE (d - 1) := inferInstance
      have hX₁_GE : ((t.truncLE (d - 1)).obj X.obj).IsGE c := inferInstance
      let X₁ : BoundedDerivedFG R := ⟨(t.truncLE (d - 1)).obj X.obj, ⟨⟨c, hX₁_GE⟩, ⟨d - 1, hX₁_LE⟩⟩⟩
      have hX₂_GE : ((t.truncGT (d - 1)).obj X.obj).IsGE d := by
        have : t.IsGE ((t.truncGT (d - 1)).obj X.obj) (d - 1 + 1) := inferInstance
        exact t.isGE_of_ge _ d (d - 1 + 1) (by omega)
      have hX₂_LE : ((t.truncGT (d - 1)).obj X.obj).IsLE d := inferInstance
      let X₂ : BoundedDerivedFG R := ⟨(t.truncGT (d - 1)).obj X.obj, ⟨⟨d, hX₂_GE⟩, ⟨d, hX₂_LE⟩⟩⟩
      obtain ⟨M, ⟨eX₂₀⟩⟩ := exists_iso_single_of_isGE_isLE X₂.obj d
      let X₂s : BoundedDerivedFG R :=
        ⟨(DerivedCategory.singleFunctor (FGModuleCat.{u} R) d).obj M,
          ⟨⟨d, inferInstance⟩, ⟨d, inferInstance⟩⟩⟩
      let eX₂ : X₂ ≅ X₂s := t.bounded.fullyFaithfulι.preimageIso eX₂₀
      obtain ⟨Y₁, ⟨eY₁⟩⟩ := ih X₁ c (d - 1) hX₁_GE hX₁_LE (by push_cast at hlen; omega)
      obtain ⟨Y₂, ⟨eY₂s⟩⟩ := essImage_toDerivedMod_single Pfg a b TM lift M d
      let eY₂ : (toDerivedMod R).obj Y₂ ≅ TM.obj ((toDerivedMod R).obj X₂) :=
        eY₂s ≪≫ TM.mapIso ((toDerivedMod R).mapIso eX₂.symm)
      -- Lift the rotated triangle `X₂⟦-1⟧ ⟶ X₁ ⟶ X ⟶ X₂` to `BoundedDerivedFG R`.
      let Tdb : Triangle (BoundedDerivedFG R) :=
        Triangle.mk
          (ObjectProperty.homMk (P := t.bounded) (X := X₁) (Y := X) ((t.truncLEι (d - 1)).app X.obj))
          (ObjectProperty.homMk (P := t.bounded) (X := X) (Y := X₂) ((t.truncGTπ (d - 1)).app X.obj))
          (ObjectProperty.homMk (P := t.bounded) (X := X₂) (Y := X₁⟦(1 : ℤ)⟧)
            (((t.truncGTδLE (d - 1)).app X.obj : X₂.obj ⟶ (X₁.obj)⟦(1 : ℤ)⟧) ≫
              (t.bounded.ι.commShiftIso (1 : ℤ)).inv.app X₁))
      have hTdb0 : Tdb ∈ distTriang (BoundedDerivedFG R) :=
        isomorphic_distinguished _ htri _
          (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
            (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
            (by
              have h3 : ((t.truncGTδLE (d - 1)).app X.obj ≫
                  (t.bounded.ι.commShiftIso (1 : ℤ)).inv.app X₁) ≫
                  (t.bounded.ι.commShiftIso (1 : ℤ)).hom.app X₁ =
                  (t.truncGTδLE (d - 1)).app X.obj := by
                exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((t.bounded.ι.commShiftIso (1 : ℤ)).inv_hom_id_app X₁))).trans (Category.comp_id _)
              refine ((congrArg (_ ≫ ·) ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map_id _)).trans
                ((Category.comp_id _).trans h3)).trans (Category.id_comp _).symm))
      have hTdb : Tdb.invRotate ∈ distTriang (BoundedDerivedFG R) :=
        inv_rot_of_distTriang Tdb hTdb0
      have hTMtri : TM.mapTriangle.obj ((toDerivedMod R).mapTriangle.obj Tdb.invRotate) ∈
          distTriang (DerivedCategory (ModuleCat.{u} R)) :=
        TM.map_distinguished _ ((toDerivedMod R).map_distinguished _ hTdb)
      let eY₂shift : (toDerivedMod R).obj (Y₂⟦(-1 : ℤ)⟧) ≅
          TM.obj ((toDerivedMod R).obj (X₂⟦(-1 : ℤ)⟧)) :=
        ((toDerivedMod R).commShiftIso (-1)).app Y₂ ≪≫
          (CategoryTheory.shiftFunctor _ (-1)).mapIso eY₂ ≪≫
          (TM.commShiftIso (-1)).symm.app ((toDerivedMod R).obj X₂) ≪≫
          TM.mapIso (((toDerivedMod R).commShiftIso (-1)).symm.app X₂)
      let u : Y₂⟦(-1 : ℤ)⟧ ⟶ Y₁ :=
        ff.preimage (eY₂shift.hom ≫ TM.map ((toDerivedMod R).map Tdb.invRotate.mor₁) ≫ eY₁.inv)
      obtain ⟨Y, gY, hY, hYtri⟩ := distinguished_cocone_triangle u
      have hFYtri : (toDerivedMod R).mapTriangle.obj (Triangle.mk u gY hY) ∈
          distTriang (DerivedCategory (ModuleCat.{u} R)) :=
        (toDerivedMod R).map_distinguished _ hYtri
      obtain ⟨eTri, _⟩ := exists_iso_of_arrow_iso _ _ hFYtri hTMtri
        (Arrow.isoMk eY₂shift eY₁ (by
          have hu : (toDerivedMod R).map u ≫ eY₁.hom =
              eY₂shift.hom ≫ TM.map ((toDerivedMod R).map Tdb.invRotate.mor₁) := by
            exact (congrArg (· ≫ eY₁.hom) (ff.map_preimage _)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) eY₁.inv_hom_id).trans (Category.comp_id _)))))
          exact hu.symm))
      exact ⟨Y, ⟨Triangle.π₃.mapIso eTri⟩⟩

private noncomputable def shiftAppOfRes
    (TM : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R)) [TM.CommShift ℤ]
    (TG : BoundedDerivedFG R ⥤ BoundedDerivedFG R)
    (res : TG ⋙ toDerivedMod R ≅ toDerivedMod R ⋙ TM)
    (s : ℤ) (X : BoundedDerivedFG R) :
    (toDerivedMod R).obj (TG.obj (X⟦s⟧)) ≅ (toDerivedMod R).obj ((TG.obj X)⟦s⟧) :=
  res.app (X⟦s⟧) ≪≫
    TM.mapIso (((toDerivedMod R).commShiftIso s).app X) ≪≫
    (TM.commShiftIso s).app ((toDerivedMod R).obj X) ≪≫
    (CategoryTheory.shiftFunctor _ s).mapIso (res.app X).symm ≪≫
    ((toDerivedMod R).commShiftIso s).symm.app (TG.obj X)

private noncomputable def shiftIsoOfRes
    (TM : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R)) [TM.CommShift ℤ]
    (TG : BoundedDerivedFG R ⥤ BoundedDerivedFG R)
    (res : TG ⋙ toDerivedMod R ≅ toDerivedMod R ⋙ TM) (s : ℤ) :
    CategoryTheory.shiftFunctor (BoundedDerivedFG R) s ⋙ TG ≅
      TG ⋙ CategoryTheory.shiftFunctor (BoundedDerivedFG R) s :=
  let ff : (toDerivedMod R).FullyFaithful := fullyFaithfulToDerivedMod
  let shiftApp := shiftAppOfRes TM TG res
  NatIso.ofComponents (fun X => ff.preimageIso (shiftApp s X))
    (fun {X₁ X₂} f => ff.map_injective (by
      change (toDerivedMod R).map (TG.map (f⟦s⟧') ≫ ff.preimage (shiftApp s X₂).hom) =
        (toDerivedMod R).map (ff.preimage (shiftApp s X₁).hom ≫ (TG.map f)⟦s⟧')
      rw [(toDerivedMod R).map_comp, (toDerivedMod R).map_comp,
        ff.map_preimage (shiftApp s X₁).hom, ff.map_preimage (shiftApp s X₂).hom]
      have h1 : (toDerivedMod R).map (TG.map (f⟦s⟧')) ≫ (shiftApp s X₂).hom =
          res.hom.app (X₁⟦s⟧) ≫ TM.map ((toDerivedMod R).map (f⟦s⟧')) ≫
            TM.map (((toDerivedMod R).commShiftIso s).hom.app X₂) ≫
            (TM.commShiftIso s).hom.app ((toDerivedMod R).obj X₂) ≫
            (CategoryTheory.shiftFunctor _ s).map (res.inv.app X₂) ≫
            ((toDerivedMod R).commShiftIso s).inv.app (TG.obj X₂) := by
        have hn : (toDerivedMod R).map (TG.map (f⟦s⟧')) ≫ res.hom.app (X₂⟦s⟧) =
            res.hom.app (X₁⟦s⟧) ≫ TM.map ((toDerivedMod R).map (f⟦s⟧')) :=
          res.hom.naturality (f⟦s⟧')
        dsimp only [shiftApp, shiftAppOfRes, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
          Iso.app_inv, Iso.symm_hom]
        rw [← assoc, hn, assoc]
      rw [h1]
      have hn1 : (toDerivedMod R).map (f⟦s⟧') ≫
          ((toDerivedMod R).commShiftIso s).hom.app X₂ =
          ((toDerivedMod R).commShiftIso s).hom.app X₁ ≫
          (CategoryTheory.shiftFunctor _ s).map ((toDerivedMod R).map f) :=
        ((toDerivedMod R).commShiftIso s).hom.naturality f
      rw [← TM.map_comp_assoc, hn1, TM.map_comp_assoc]
      have hn2 : TM.map ((CategoryTheory.shiftFunctor _ s).map ((toDerivedMod R).map f)) ≫
          (TM.commShiftIso s).hom.app ((toDerivedMod R).obj X₂) =
          (TM.commShiftIso s).hom.app ((toDerivedMod R).obj X₁) ≫
          (CategoryTheory.shiftFunctor _ s).map (TM.map ((toDerivedMod R).map f)) :=
        (TM.commShiftIso s).hom.naturality ((toDerivedMod R).map f)
      rw [← assoc (TM.map ((CategoryTheory.shiftFunctor _ s).map _)), hn2, assoc]
      have hn3' : (CategoryTheory.shiftFunctor _ s).map (TM.map ((toDerivedMod R).map f)) ≫
          (CategoryTheory.shiftFunctor _ s).map (res.inv.app X₂) =
          (CategoryTheory.shiftFunctor _ s).map (res.inv.app X₁) ≫
          (CategoryTheory.shiftFunctor _ s).map ((toDerivedMod R).map (TG.map f)) := by
        simpa only [Functor.comp_map, Functor.map_comp] using
          congrArg (CategoryTheory.shiftFunctor _ s).map (res.inv.naturality f)
      rw [← assoc ((CategoryTheory.shiftFunctor _ s).map _), hn3', assoc]
      have hn4 : (CategoryTheory.shiftFunctor _ s).map ((toDerivedMod R).map (TG.map f)) ≫
          ((toDerivedMod R).commShiftIso s).inv.app (TG.obj X₂) =
          ((toDerivedMod R).commShiftIso s).inv.app (TG.obj X₁) ≫
          (toDerivedMod R).map ((TG.map f)⟦s⟧') :=
        ((toDerivedMod R).commShiftIso s).inv.naturality (TG.map f)
      rw [hn4]
      dsimp only [shiftApp, shiftAppOfRes, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
        Iso.app_inv, Iso.symm_hom]
      simp only [assoc]))

private lemma shiftIsoOfRes_add
    (TM : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R)) [TM.CommShift ℤ]
    (TG : BoundedDerivedFG R ⥤ BoundedDerivedFG R)
    (res : TG ⋙ toDerivedMod R ≅ toDerivedMod R ⋙ TM) (p q : ℤ) :
    shiftIsoOfRes TM TG res (p + q) =
      Functor.CommShift.isoAdd (shiftIsoOfRes TM TG res p) (shiftIsoOfRes TM TG res q) := by
  let ff : (toDerivedMod R).FullyFaithful := fullyFaithfulToDerivedMod
  let shiftApp := shiftAppOfRes TM TG res
  apply Iso.ext; apply NatTrans.ext; funext X; apply ff.map_injective
  rw [Functor.CommShift.isoAdd_hom_app, (toDerivedMod R).map_comp, (toDerivedMod R).map_comp,
    show (toDerivedMod R).map ((shiftIsoOfRes TM TG res (p + q)).hom.app X) =
      (shiftApp (p + q) X).hom from ff.map_preimage _,
    show (toDerivedMod R).map ((shiftIsoOfRes TM TG res q).hom.app (X⟦p⟧)) =
      (shiftApp q (X⟦p⟧)).hom from ff.map_preimage _]
  have hsp : (toDerivedMod R).map ((CategoryTheory.shiftFunctor _ q).map
      ((shiftIsoOfRes TM TG res p).hom.app X)) =
      ((toDerivedMod R).commShiftIso q).hom.app _ ≫
        (CategoryTheory.shiftFunctor _ q).map (shiftApp p X).hom ≫
        ((toDerivedMod R).commShiftIso q).inv.app _ := by
    have hn : (toDerivedMod R).map ((CategoryTheory.shiftFunctor _ q).map
          ((shiftIsoOfRes TM TG res p).hom.app X)) ≫
        ((toDerivedMod R).commShiftIso q).hom.app _ =
        ((toDerivedMod R).commShiftIso q).hom.app _ ≫
        (CategoryTheory.shiftFunctor _ q).map
          ((toDerivedMod R).map ((shiftIsoOfRes TM TG res p).hom.app X)) :=
      ((toDerivedMod R).commShiftIso q).hom.naturality ((shiftIsoOfRes TM TG res p).hom.app X)
    rw [show (toDerivedMod R).map ((shiftIsoOfRes TM TG res p).hom.app X) = (shiftApp p X).hom from
      ff.map_preimage _] at hn
    have hn' := hn =≫ ((toDerivedMod R).commShiftIso q).inv.app _
    rw [assoc, Iso.hom_inv_id_app, assoc] at hn'
    exact (Category.comp_id _).symm.trans hn'
  rw [(toDerivedMod R).map_comp, hsp]
  have h1 : res.hom.app (X⟦p + q⟧) ≫
      TM.map ((toDerivedMod R).map ((shiftFunctorAdd (BoundedDerivedFG R) p q).hom.app X)) =
      (toDerivedMod R).map (TG.map ((shiftFunctorAdd (BoundedDerivedFG R) p q).hom.app X)) ≫
      res.hom.app ((X⟦p⟧)⟦q⟧) :=
    (res.hom.naturality ((shiftFunctorAdd (BoundedDerivedFG R) p q).hom.app X)).symm
  have h2 : (CategoryTheory.shiftFunctor _ (p + q)).map (res.inv.app X) ≫
      (shiftFunctorAdd (DerivedCategory (ModuleCat.{u} R)) p q).hom.app
        ((toDerivedMod R).obj (TG.obj X)) =
      (shiftFunctorAdd (DerivedCategory (ModuleCat.{u} R)) p q).hom.app
        (TM.obj ((toDerivedMod R).obj X)) ≫
      (CategoryTheory.shiftFunctor _ q).map ((CategoryTheory.shiftFunctor _ p).map (res.inv.app X)) :=
    (shiftFunctorAdd (DerivedCategory (ModuleCat.{u} R)) p q).hom.naturality (res.inv.app X)
  dsimp only [shiftApp, shiftAppOfRes, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.app_inv, Iso.symm_hom]
  simp only [Functor.CommShift.commShiftIso_add, Functor.CommShift.isoAdd_hom_app,
    Functor.CommShift.isoAdd_inv_app, Functor.map_comp, assoc]
  rw [← assoc ((CategoryTheory.shiftFunctor _ (p + q)).map (res.inv.app X)), h2, assoc,
    Iso.inv_hom_id_app_assoc,
    ← assoc (TM.map ((shiftFunctorAdd (DerivedCategory (ModuleCat.{u} R)) p q).inv.app _)),
    ← TM.map_comp, Iso.inv_hom_id_app, TM.map_id, id_comp,
    ← assoc (res.hom.app (X⟦p + q⟧)), h1, assoc,
    Iso.inv_hom_id_app_assoc ((toDerivedMod R).commShiftIso q) (TG.obj (X⟦p⟧)),
    ← assoc ((CategoryTheory.shiftFunctor _ q).map (res.inv.app (X⟦p⟧))),
    ← (CategoryTheory.shiftFunctor _ q).map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, id_comp]
  have h3 : TM.map (((toDerivedMod R).commShiftIso p).hom.app X⟦q⟧') ≫
      (TM.commShiftIso q).hom.app (((toDerivedMod R).obj X)⟦p⟧) =
      (TM.commShiftIso q).hom.app ((toDerivedMod R).obj (X⟦p⟧)) ≫
      (CategoryTheory.shiftFunctor _ q).map (TM.map (((toDerivedMod R).commShiftIso p).hom.app X)) :=
    (TM.commShiftIso q).hom.naturality (((toDerivedMod R).commShiftIso p).hom.app X)
  rw [← assoc (TM.map (((toDerivedMod R).commShiftIso p).hom.app X⟦q⟧')), h3, assoc]

private lemma shiftIsoOfRes_zero
    (TM : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R)) [TM.CommShift ℤ]
    (TG : BoundedDerivedFG R ⥤ BoundedDerivedFG R)
    (res : TG ⋙ toDerivedMod R ≅ toDerivedMod R ⋙ TM) :
    shiftIsoOfRes TM TG res 0 = Functor.CommShift.isoZero TG ℤ := by
  let ff : (toDerivedMod R).FullyFaithful := fullyFaithfulToDerivedMod
  let shiftApp := shiftAppOfRes TM TG res
  apply Iso.ext; apply NatTrans.ext; funext X; apply ff.map_injective
  rw [show (toDerivedMod R).map ((shiftIsoOfRes TM TG res 0).hom.app X) =
      (shiftApp 0 X).hom from ff.map_preimage _,
    Functor.CommShift.isoZero_hom_app, (toDerivedMod R).map_comp]
  dsimp only [shiftApp, shiftAppOfRes, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.app_inv, Iso.symm_hom]
  simp only [Functor.CommShift.commShiftIso_zero, Functor.CommShift.isoZero_hom_app,
    Functor.CommShift.isoZero_inv_app, Functor.map_comp, assoc]
  have h1 : res.hom.app (X⟦(0 : ℤ)⟧) ≫
      TM.map ((toDerivedMod R).map ((shiftFunctorZero (BoundedDerivedFG R) ℤ).hom.app X)) =
      (toDerivedMod R).map (TG.map ((shiftFunctorZero (BoundedDerivedFG R) ℤ).hom.app X)) ≫
      res.hom.app X :=
    (res.hom.naturality ((shiftFunctorZero (BoundedDerivedFG R) ℤ).hom.app X)).symm
  have h2 : (CategoryTheory.shiftFunctor _ (0 : ℤ)).map (res.inv.app X) ≫
      (shiftFunctorZero (DerivedCategory (ModuleCat.{u} R)) ℤ).hom.app
        ((toDerivedMod R).obj (TG.obj X)) =
      (shiftFunctorZero (DerivedCategory (ModuleCat.{u} R)) ℤ).hom.app
        (TM.obj ((toDerivedMod R).obj X)) ≫ res.inv.app X :=
    (shiftFunctorZero (DerivedCategory (ModuleCat.{u} R)) ℤ).hom.naturality (res.inv.app X)
  rw [← assoc ((CategoryTheory.shiftFunctor _ (0 : ℤ)).map _), h2, assoc,
    Iso.inv_hom_id_app_assoc,
    ← assoc (TM.map ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} R)) ℤ).inv.app _)),
    ← TM.map_comp, Iso.inv_hom_id_app, TM.map_id, id_comp,
    ← assoc (res.hom.app _), h1, assoc, Iso.hom_inv_id_app_assoc]

private noncomputable def commShiftOfRes
    (TM : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R)) [TM.CommShift ℤ]
    (TG : BoundedDerivedFG R ⥤ BoundedDerivedFG R)
    (res : TG ⋙ toDerivedMod R ≅ toDerivedMod R ⋙ TM) :
    Σ' (_ : TG.CommShift ℤ), NatTrans.CommShift res.hom ℤ := by
  let ff : (toDerivedMod R).FullyFaithful := fullyFaithfulToDerivedMod
  let shiftApp := shiftAppOfRes TM TG res
  let hTGs : TG.CommShift ℤ :=
    { commShiftIso := shiftIsoOfRes TM TG res
      commShiftIso_zero := shiftIsoOfRes_zero TM TG res
      commShiftIso_add := shiftIsoOfRes_add TM TG res }
  let _ : TG.CommShift ℤ := hTGs
  have hresShift : NatTrans.CommShift res.hom ℤ :=
    ⟨fun s => by
      apply NatTrans.ext; funext X
      dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_hom_app, Functor.associator_inv_app, id_comp, comp_id]
      have hmap : (toDerivedMod R).map ((TG.commShiftIso s).hom.app X) = (shiftApp s X).hom :=
        ff.map_preimage _
      have hkey : (shiftApp s X).hom ≫
          ((toDerivedMod R).commShiftIso s).hom.app (TG.obj X) ≫
          (CategoryTheory.shiftFunctor _ s).map (res.hom.app X) =
          res.hom.app (X⟦s⟧) ≫ TM.map (((toDerivedMod R).commShiftIso s).hom.app X) ≫
          (TM.commShiftIso s).hom.app ((toDerivedMod R).obj X) := by
        dsimp only [shiftApp, shiftAppOfRes, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
          Iso.app_inv, Iso.symm_hom]
        have hrr : ((toDerivedMod R).commShiftIso s).inv.app (TG.obj X) ≫
            ((toDerivedMod R).commShiftIso s).hom.app (TG.obj X) ≫
            (CategoryTheory.shiftFunctor _ s).map (res.hom.app X) =
            (CategoryTheory.shiftFunctor _ s).map (res.hom.app X) :=
          Iso.inv_hom_id_app_assoc ((toDerivedMod R).commShiftIso s) (TG.obj X) _
        have hrr2 : (CategoryTheory.shiftFunctor _ s).map (res.inv.app X) ≫
            (CategoryTheory.shiftFunctor _ s).map (res.hom.app X) = 𝟙 _ := by
          rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
        simp only [assoc, hrr]
        rw [hrr2]
        exact congrArg _ (congrArg _ (Category.comp_id _))
      show ((TG ⋙ toDerivedMod R).commShiftIso s).hom.app X ≫
          (CategoryTheory.shiftFunctor _ s).map (res.hom.app X) =
        res.hom.app (X⟦s⟧) ≫ ((toDerivedMod R ⋙ TM).commShiftIso s).hom.app X
      rw [Functor.commShiftIso_comp_hom_app TG (toDerivedMod R) s X,
        Functor.commShiftIso_comp_hom_app (toDerivedMod R) TM s X, assoc, hmap]
      exact hkey⟩
  exact ⟨hTGs, hresShift⟩

private noncomputable def transportEndofunctor
    (TM : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R))
    [TM.CommShift ℤ]
    (hess : ∀ X : BoundedDerivedFG R,
      ∃ Y : BoundedDerivedFG R, Nonempty ((toDerivedMod R).obj Y ≅ TM.obj ((toDerivedMod R).obj X))) :
    Σ' (TG : BoundedDerivedFG R ⥤ BoundedDerivedFG R) (_ : TG.CommShift ℤ)
      (res : TG ⋙ toDerivedMod R ≅ toDerivedMod R ⋙ TM),
      NatTrans.CommShift res.hom ℤ := by
  let yObj : BoundedDerivedFG R → BoundedDerivedFG R := fun X => (hess X).choose
  let yIso : ∀ X : BoundedDerivedFG R,
      (toDerivedMod R).obj (yObj X) ≅ TM.obj ((toDerivedMod R).obj X) :=
    fun X => (hess X).choose_spec.some
  let ff : (toDerivedMod R).FullyFaithful := fullyFaithfulToDerivedMod
  let TG : BoundedDerivedFG R ⥤ BoundedDerivedFG R :=
    { obj := yObj
      map := fun {X₁ X₂} f =>
        ff.preimage ((yIso X₁).hom ≫ TM.map ((toDerivedMod R).map f) ≫ (yIso X₂).inv)
      map_id := fun X => ff.map_injective (by
        rw [ff.map_preimage, (toDerivedMod R).map_id, TM.map_id, id_comp, Iso.hom_inv_id,
          (toDerivedMod R).map_id])
      map_comp := fun {X₁ X₂ X₃} f g => ff.map_injective (by
        rw [ff.map_preimage, (toDerivedMod R).map_comp, (toDerivedMod R).map_comp,
          ff.map_preimage, ff.map_preimage, TM.map_comp]
        simp only [assoc, Iso.inv_hom_id_assoc]) }
  let res : TG ⋙ toDerivedMod R ≅ toDerivedMod R ⋙ TM :=
    NatIso.ofComponents yIso fun {X₁ X₂} f => by
      change (toDerivedMod R).map (ff.preimage _) ≫ (yIso X₂).hom =
        (yIso X₁).hom ≫ TM.map ((toDerivedMod R).map f)
      rw [ff.map_preimage]; simp only [assoc, Iso.inv_hom_id, comp_id]
  let cs := commShiftOfRes TM TG res
  let _ : TG.CommShift ℤ := cs.1
  exact ⟨TG, cs.1, res, cs.2⟩

private lemma exists_derivedTensorRight (G : BoundedDerivedFG R)
    (hG : perfectComplexes R G) :
    ∃ (TG : BoundedDerivedFG R ⥤ BoundedDerivedFG R) (_ : TG.CommShift ℤ),
      IsDerivedTensorRight.{u, w₁, w₂} G TG := by
  obtain ⟨Pfg, ⟨hProj, a, b, hGE, hLE⟩, ⟨ePfg⟩⟩ := exists_strictlyPerfect_of_perfect G hG
  have := hProj; have := hGE; have := hLE
  let P : CochainComplex (ModuleCat.{u} R) ℤ :=
    ((fgForget R).mapHomologicalComplex (ComplexShape.up ℤ)).obj Pfg
  have : ∀ n, Projective (P.X n) := fun n => projective_mod_of_fg (Pfg.X n)
  have : P.IsStrictlyGE a :=
    (CochainComplex.isStrictlyGE_iff P a).mpr fun i hi =>
      (fgForget R).map_isZero (Pfg.isZero_of_isStrictlyGE a i hi)
  have : P.IsStrictlyLE b :=
    (CochainComplex.isStrictlyLE_iff P b).mpr fun i hi =>
      (fgForget R).map_isZero (Pfg.isZero_of_isStrictlyLE b i hi)
  have : P.IsKProjective :=
    CochainComplex.isKProjective_of_projective P (b)
  have hInv : (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).IsInvertedBy
      (tensorRightCochain P ⋙ DerivedCategory.Q) :=
    tensorRight_inverts_quasiIso (b + 1 - a).toNat P a b (by omega)
  let TM : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
    Localization.lift (tensorRightCochain P ⋙ DerivedCategory.Q) hInv DerivedCategory.Q
  let lift : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
      (tensorRightCochain P ⋙ DerivedCategory.Q) TM := inferInstance
  let hTMs : TM.CommShift ℤ :=
    Functor.commShiftOfLocalization DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) ℤ
      (tensorRightCochain P ⋙ DerivedCategory.Q) TM
  have : NatTrans.CommShift lift.iso.hom ℤ :=
    NatTrans.commShift_iso_hom_of_localization DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) ℤ
      (tensorRightCochain P ⋙ DerivedCategory.Q) TM
  have : TM.IsTriangulated := isTriangulated_of_lifting_tensorRight P TM lift
  have ePG : DerivedCategory.Q.obj P ≅ (toDerivedMod R).obj G :=
    ((fgForget R).mapDerivedCategoryFactors.app Pfg).symm ≪≫
      (fgForget R).mapDerivedCategory.mapIso ePfg
  have hess := fun X : BoundedDerivedFG R => essImage_toDerivedMod_all Pfg a b TM lift X
  obtain ⟨TG, hTGs, res, hresShift⟩ := transportEndofunctor TM hess
  exact ⟨TG, hTGs, P, inferInstance, ⟨ePG⟩, TM, inferInstance, lift, inferInstance, res, hresShift⟩

end ExistenceDerivedTensor

/-! ### Section 6: Descent of `(-) ⊗ᴸ_R G` to `D_sg(R)` and preservation of exact triangles -/

section SingularityDescent

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  [HasDerivedCategory.{w₁} (FGModuleCat.{u} R)]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} R)]

private lemma isTriangulated_derivedTensor
    (G : BoundedDerivedFG R)
    (TG : BoundedDerivedFG R ⥤ BoundedDerivedFG R) [TG.CommShift ℤ]
    (hTG : IsDerivedTensorRight.{u, w₁, w₂} G TG) :
    TG.IsTriangulated ∧ Nonempty (TG.obj (freeUnit R) ≅ G) := by
  obtain ⟨P, hPK, ⟨ePG⟩, TM, hTMS, lift, hliftS, res, hresS⟩ := hTG
  have : TM.IsTriangulated := isTriangulated_of_lifting_tensorRight P TM lift
  have hTri : TG.IsTriangulated :=
    ⟨fun T hT => by
      apply reflects_distTriang_toDerivedMod.{u, w₁, w₂}
      let eMap : (toDerivedMod R).mapTriangle.obj (TG.mapTriangle.obj T) ≅
          TM.mapTriangle.obj ((toDerivedMod R).mapTriangle.obj T) :=
        (TG.mapTriangleCompIso (toDerivedMod R)).symm.app T ≪≫
          (Functor.mapTriangleIso res).app T ≪≫
          ((toDerivedMod R).mapTriangleCompIso TM).app T
      exact isomorphic_distinguished _
        (TM.map_distinguished _ ((toDerivedMod R).map_distinguished T hT)) _ eMap⟩
  have hUnit : Nonempty (TG.obj (freeUnit R) ≅ G) := by
    let ff := fullyFaithfulToDerivedMod.{u, w₁, w₂} (R := R)
    let unitC : CochainComplex (ModuleCat.{u} R) ℤ :=
      (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (𝟙_ (ModuleCat.{u} R))
    have eR : ModuleCat.of R R ≅ 𝟙_ (ModuleCat.{u} R) := Iso.refl _
    have eFU : (toDerivedMod R).obj (freeUnit R) ≅ DerivedCategory.Q.obj unitC :=
      ((fgForget R).mapDerivedCategorySingleFunctor 0).app (FGModuleCat.of R R) ≪≫
        (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app (ModuleCat.of R R) ≪≫
        DerivedCategory.Q.mapIso ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).mapIso eR)
    have eLeft : (tensorRightCochain P).obj unitC ≅ P :=
      HomologicalComplex.leftUnitor P
    have eTot : (toDerivedMod R).obj (TG.obj (freeUnit R)) ≅ (toDerivedMod R).obj G :=
      res.app (freeUnit R) ≪≫
        TM.mapIso eFU ≪≫
        lift.iso.app unitC ≪≫
        DerivedCategory.Q.mapIso eLeft ≪≫
        ePG
    exact ⟨ff.preimageIso eTot⟩
  exact ⟨hTri, hUnit⟩

private lemma descends_and_preserves
    (G : BoundedDerivedFG R) (hG : perfectComplexes R G)
    (TG : BoundedDerivedFG R ⥤ BoundedDerivedFG R) [TG.CommShift ℤ]
    (hTG : IsDerivedTensorRight.{u, w₁, w₂} G TG) :
    (∃ (F : SingularityCategory R ⥤ SingularityCategory R) (_ : F.CommShift ℤ),
      DescendsToSingularity TG F) ∧
    (∀ (F : SingularityCategory R ⥤ SingularityCategory R) [F.CommShift ℤ],
      DescendsToSingularity TG F →
      ∀ T : Triangle (SingularityCategory R),
        T ∈ distTriang (SingularityCategory R) →
        F.mapTriangle.obj T ∈ distTriang (SingularityCategory R)) := by
  obtain ⟨hTri, ⟨eUnit⟩⟩ := isTriangulated_derivedTensor G TG hTG
  have := hTri
  -- `TG` preserves the thick subcategory `perfectComplexes R`.
  have : ((perfectComplexes.{u, w₁} R).inverseImage TG).IsStableUnderRetracts :=
    ⟨fun hret hY => (perfectComplexes.{u, w₁} R).prop_of_retract
      { i := TG.map hret.i
        r := TG.map hret.r
        retract := by rw [← TG.map_comp, hret.retract, TG.map_id] } hY⟩
  have hPres : perfectComplexes.{u, w₁} R ≤
      (perfectComplexes.{u, w₁} R).inverseImage TG := by
    rw [ObjectProperty.triangEnvelope_le_iff]
    rintro X hX
    obtain ⟨rfl⟩ : Nonempty (X = freeUnit R) := ⟨by cases hX; rfl⟩
    exact (perfectComplexes.{u, w₁} R).prop_of_iso eUnit.symm hG
  have hInvW : (perfectComplexes.{u, w₁} R).trW.IsInvertedBy
      (TG ⋙ singularityQuotient R) := fun X Y s hs =>
    (perfectComplexes.{u, w₁} R).inverseImage_trW_isInverted TG (singularityQuotient R) s
      (ObjectProperty.trW_monotone hPres _ hs)
  refine ⟨?_, ?_⟩
  · let F : SingularityCategory R ⥤ SingularityCategory R :=
      Localization.lift (TG ⋙ singularityQuotient R) hInvW (singularityQuotient R)
    let hF : Localization.Lifting (singularityQuotient R) (perfectComplexes R).trW
        (TG ⋙ singularityQuotient R) F := inferInstance
    let hFs : F.CommShift ℤ :=
      Functor.commShiftOfLocalization (singularityQuotient R) (perfectComplexes R).trW ℤ
        (TG ⋙ singularityQuotient R) F
    have hShift : NatTrans.CommShift hF.iso.hom ℤ :=
      NatTrans.commShift_iso_hom_of_localization (singularityQuotient R) (perfectComplexes R).trW ℤ
        (TG ⋙ singularityQuotient R) F
    exact ⟨F, inferInstance, hF, hShift⟩
  · intro F _ ⟨hF, hFShift⟩ T hT
    have : (singularityQuotient R).mapArrow.EssSurj :=
      Localization.essSurj_mapArrow (singularityQuotient R) (perfectComplexes R).trW
    rw [(singularityQuotient R).distTriang_iff] at hT
    obtain ⟨T₀, e₀, hT₀⟩ := hT
    let eMap : F.mapTriangle.obj T ≅
        (singularityQuotient R).mapTriangle.obj (TG.mapTriangle.obj T₀) :=
      F.mapTriangle.mapIso e₀ ≪≫
        ((singularityQuotient R).mapTriangleCompIso F).symm.app T₀ ≪≫
        (Functor.mapTriangleIso hF.iso).app T₀ ≪≫
        (TG.mapTriangleCompIso (singularityQuotient R)).app T₀
    exact isomorphic_distinguished _
      ((singularityQuotient R).map_distinguished _ (TG.map_distinguished T₀ hT₀)) _ eMap

end SingularityDescent

end Mo479363

theorem OMA.solution : type_of% @OMA.S_mo_479363.main := by
  intro R _ _ _ _ G hG
  exact ⟨Mo479363.exists_derivedTensorRight G hG,
    fun TG _ hTG => Mo479363.descends_and_preserves G hG TG hTG⟩
