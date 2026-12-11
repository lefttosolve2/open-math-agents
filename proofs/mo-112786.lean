import OMAStatements.S_mo_112786
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalProperties.InjectiveDimension
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.Regular.ProjectiveDimension
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Flasque

namespace Mathoverflow112786

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open IsLocalRing Opposite TopologicalSpace Topology
open scoped Pointwise

universe u

noncomputable section

open TopCat.Presheaf Category ShortComplex Opens OpenNhds
open PrimeSpectrum Scheme.Modules Function

/-- A scheme is regular when every stalk is a regular local ring. -/
def IsRegularScheme (X : Scheme) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

/-- A scheme has finite Krull dimension when its topological Krull dimension is not top. -/
def HasFiniteKrullDim (X : Scheme) : Prop :=
  topologicalKrullDim X ≠ ⊤

/-! ## Section 1: Auslander-Buchsbaum-Serre Global Dimension Theorem -/

private abbrev sF {X : TopCat.{u}} (x : X) := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
private abbrev cO (R : Type*) [CommRing R] := CommRingCat.of R
private abbrev mO (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M] :=
  ModuleCat.of R M
private abbrev aO (G : Type*) [AddCommGroup G] := AddCommGrpCat.of G
private abbrev tO (X : Type*) [TopologicalSpace X] := TopCat.of X
private abbrev sMk {C : Type*} [Category* C] [HasZeroMorphisms C] {X₁ X₂ X₃ : C}
    (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (zero : f ≫ g = 0) := ShortComplex.mk f g zero
private abbrev oIn {X : TopCat} (x : X) := OpenNhds.inclusion x
private abbrev sFg (X : TopCat.{u}) := TopCat.Sheaf.forget AddCommGrpCat.{u} X
private abbrev mH {R : Type*} [Ring R] {X Y : Type _} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) := ModuleCat.ofHom f
private abbrev aH {X Y : Type _} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :=
  AddCommGrpCat.ofHom f
private abbrev oJ {X : TopCat} (U : Opens X) := U.isOpenEmbedding.functor.obj
private abbrev iK {R : Type*} [CommRing R] (I : Ideal R) := Ideal.Quotient.mk I
private abbrev oL {α : Type*} [Preorder α] {x y : α} := @homOfLE α _ x y
private abbrev eH {C : Type*} [Category* C] {X Y : C} := @eqToHom C _ X Y
private abbrev rN {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f] := restrictFunctor f
private abbrev tS {C : Type*} [Category* C] (J : GrothendieckTopology C) {A : Type*}
    [Category* A] [HasWeakSheafify J A] (P : Cᵒᵖ ⥤ A) := toSheafify J P
private abbrev sA {C : Type*} [Category* C] (J : GrothendieckTopology C) (A : Type*)
    [Category* A] [HasWeakSheafify J A] := sheafificationAdjunction J A
private abbrev pH {C : Type*} [Category* C] (J : GrothendieckTopology C) (A : Type*)
    [Category* A] [HasWeakSheafify J A] := presheafToSheaf J A
private abbrev tP {C : Type*} [Category* C] (J : GrothendieckTopology C) (A : Type*)
    [Category* A] := sheafToPresheaf J A
private abbrev cP {C : Type*} [Category* C] [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y)
    [HasCokernel f] := cokernel.π f
private abbrev cD {C : Type*} [Category* C] [HasZeroMorphisms C] {X Y W : C} (f : X ⟶ Y)
    (g : Y ⟶ W) (w : f ≫ g = 0) [HasCokernel f] := cokernel.desc f g w
private abbrev kI {C : Type*} [Category* C] [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y)
    [HasKernel f] := kernel.ι f
private abbrev rO (X : Scheme) := X.ringCatSheaf.obj
private abbrev pSt (X : Scheme) := X.presheaf.stalk
private abbrev rSc {C : Type*} [Category* C] {R S : Cᵒᵖ ⥤ RingCat} (α : R ⟶ S) :=
  PresheafOfModules.restrictScalars α
private abbrev rPr {C : Type*} [Category* C] (R : Cᵒᵖ ⥤ RingCat) :=
  PresheafOfModules.toPresheaf R
private abbrev bB {R : Type*} [CommRing R] {x : PrimeSpectrum R} {u : Set (PrimeSpectrum R)}
    (hx : x ∈ u) (hu : IsOpen u) := (isBasis_basic_opens (R := R)).exists_subset_of_mem_open hx hu
private abbrev pTh {C : Type*} [Category* C] {P X E : C} [Projective P]
    (g : P ⟶ E) (f : X ⟶ E) [Epi f] := Projective.factorThru g f
private alias iS := Ideal.Quotient.mk_surjective
private alias iQ := Ideal.Quotient.eq_zero_iff_mem
private alias qS := Submodule.Quotient.mk_surjective
private alias qZ := Submodule.Quotient.mk_eq_zero
private alias sR := IsRegularLocalRing.spanFinrank_maximalIdeal
private alias cH := ConcreteCategory.congr_hom
private alias cA := congrArg
private alias cF := congrFun
private alias sM := TopCat.Presheaf.stalkFunctor_map_germ_apply
private alias gR := TopCat.Presheaf.germ_res_apply
private alias xG := TopCat.Presheaf.exists_germ_eq
private alias xS := TopCat.Presheaf.stalk_hom_ext
private alias uG := TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
private alias sXt := TopCat.Presheaf.section_ext
private alias gEq := TopCat.Presheaf.germ_eq
private alias aE := AddCommGrpCat.epi_iff_surjective
private alias aM := AddCommGrpCat.mono_iff_injective
private alias aZ := AddCommGrpCat.isZero_iff_subsingleton
private alias aX := AddCommGrpCat.ext
private alias mE := ModuleCat.epi_iff_surjective
private alias mM := ModuleCat.mono_iff_injective
private alias mX := ModuleCat.hom_ext
private alias iB := ConcreteCategory.isIso_iff_bijective
private alias bI := ConcreteCategory.bijective_of_isIso
private alias cN := Classical.not_not
private alias xC := Classical.byContradiction
private alias iL := _root_.inf_le_left
private alias iR := _root_.inf_le_right
private alias cS1 := Ext.contravariant_sequence_exact₁
private alias cS2 := Ext.contravariant_sequence_exact₂
private alias cS3 := Ext.contravariant_sequence_exact₃
private alias vS1 := Ext.covariant_sequence_exact₁
private alias vS2 := Ext.covariant_sequence_exact₂
private alias vS3 := Ext.covariant_sequence_exact₃
private alias cA2 := Ext.comp_assoc_of_second_deg_zero
private alias cA3 := Ext.comp_assoc_of_third_deg_zero
private alias mBj := Ext.mk₀_bijective
private alias mKM := Ext.mk₀_comp_mk₀
private alias eZr := Ext.zero_comp
private alias eCz := Ext.comp_zero
private alias eMi := Ext.mk₀_id_comp
private alias eCm := Ext.comp_mk₀_id
private alias eMz := Ext.mk₀_zero
private alias eSp := Ext.subsingleton_of_projective
private alias eSi := Ext.subsingleton_of_injective
private alias eZi := Ext.eq_zero_of_injective
private alias sI := Subsingleton.intro
private alias sEl := Subsingleton.elim
private alias sE := Subtype.ext
private alias cC := cokernel.condition
private alias kC := kernel.condition
private alias pDs := cokernel.π_desc
private alias sH := Sheaf.hom_ext
private alias nX := NatTrans.ext
private alias sOE := SheafOfModules.hom_ext
private alias pOE := PresheafOfModules.hom_ext
private alias nAp := PresheafOfModules.naturality_apply
private alias tSM := PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm
private alias lEx := LinearMap.ext
private alias mKr := LinearMap.mem_ker
private alias sCK := LinearMap.shortExact_shortComplexKer
private alias mZ := map_zero
private alias mA := map_add
private alias sMS := _root_.map_smul
private alias sSB := map_sub
private alias sML := map_mul
private alias sSM := map_sum
private alias sZM := map_zsmul
private alias zCp := Limits.zero_comp
private alias cZr := Limits.comp_zero
private alias zAd := zero_add
private alias aZr := add_zero
private alias aCm := add_comm
private alias mOn := mul_one
private alias oSm := one_smul
private alias mSm := mul_smul
private alias sZ := sub_eq_zero
private alias lAs := le_antisymm
private alias lTr := le_trans
private alias lRf := le_rfl
private alias lTp := le_top
private alias lNe := lt_of_le_of_ne
private alias tUq := top_unique
private alias cMn := cancel_mono
private alias cEp := cancel_epi
private alias sId := Sigma.ι_desc
private alias sHe := Sigma.hom_ext
private alias mEx := CategoryTheory.ShortComplex.moduleCat_exact_iff
private alias aEx := CategoryTheory.ShortComplex.ab_exact_iff
private alias xCk := CategoryTheory.ShortComplex.exact_cokernel
private alias iMe := isIso_of_mono_of_epi
private alias pTc := Projective.factorThru_comp
private alias cId := Category.comp_id
private alias iCp := Category.id_comp
private alias cAs := Category.assoc
private alias uC := Subobject.underlyingIso_hom_comp_eq_mk
private alias oCC := Subobject.ofLE_comp_ofLE
private alias lMC := Subobject.le_mk_of_comm
private alias oA := Subobject.ofLE_arrow
private alias iDL := CategoryTheory.injectiveDimension_le_iff
private alias pDL := CategoryTheory.projectiveDimension_le_iff
private alias fCg := Finset.sum_congr
private alias fIn := Finset.sum_insert
private alias fEs := Finset.sum_eq_single
private alias fEz := Finset.sum_eq_zero
private alias fAt := Finset.mem_attach
private alias fEr := Finset.mem_erase
private alias sSI := Set.singleton_subset_iff
private alias mSI := Set.mem_singleton_iff
private alias fSg := Set.finite_singleton
private alias fEm := Set.finite_empty
private alias iSh := Iso.symm_hom
private alias iIh := Iso.inv_hom_id
private alias iHi := Iso.hom_inv_id
private alias pId := pushout.inl_desc
private alias pRd := pushout.inr_desc
private alias pBc := pullback.condition
private alias tIm := DirectSum.toModule_lof
private alias tAm := DirectSum.toAddMonoid_of
private alias iMp := Ideal.mem_span_singleton'
private alias iMs := Ideal.mem_span_singleton
private alias iSp := Ideal.subset_span
private alias iMl := Ideal.mem_sup_left
private alias iMr := Ideal.mem_sup_right
private alias sMs := Submodule.mem_sup
private alias sSp := Submodule.subset_span
private alias tKD := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim
private alias rKH := IsLocalization.AtPrime.ringKrullDim_eq_height
private alias rKE := ringKrullDim_eq_of_ringEquiv
private alias iZo := isIso_of_source_target_iso_zero
private alias iCl := IsIso.of_isIso_comp_left
private alias iCr := IsIso.of_isIso_comp_right
private alias lSu := IsLocalizedModule.surj
private alias lEz := IsLocalizedModule.eq_zero_iff
private alias lMu := IsLocalizedModule.map_units
private alias hLg := hasInjectiveDimensionLT_of_ge
private alias hLi := hasInjectiveDimensionLT_of_iso
private alias iLh := injective_iff_hasInjectiveDimensionLT_one
private alias pLh := projective_iff_hasProjectiveDimensionLT_one
private alias mIs := Opens.mem_iSup
private alias sCl := subset_closure
private alias nMp := NoetherianSpace.isCompact
private alias iPm := Ideal.IsPrime.isMaximal
private alias iNt := Ideal.Quotient.nontrivial_iff
private alias sLf := sub_self
private alias sZr := sub_zero
private alias zMl := zero_mul
private alias sMz := smul_zero
private alias sEm := smul_eq_mul
private alias mSl := Module.Finite.of_surjective
private alias pPr := IsProjective.iff_projective
private alias iIj := Module.injective_iff_injective_object
private alias pIv := PreservesCoproduct.inv_hom
private alias iSc := Limits.ι_comp_sigmaComparison_assoc
private alias hEq := Ideal.height_le_ringKrullDim_of_isPrime
private alias cSl := Finsupp.linearCombination_single
private alias sSn := Finsupp.sum_single
private alias iPb := Ideal.isPrime_bot
private alias sMb := Submodule.mem_bot
private alias cZd := colimit.ι_desc
private alias eAs := Equiv.apply_symm_apply
private alias aAs := AddEquiv.apply_symm_apply
private alias fX := funext
private lemma yF {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
 (hm : maximalIdeal R ≠ ⊥) : maximalIdeal R ≠ maximalIdeal R ^ 2 := by
 intro heq; apply hm
 apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
 · exact IsNoetherian.noetherian (maximalIdeal R)
 · rw [sEm, ← pow_two]; exact heq.le
 · exact maximalIdeal_le_jacobson ⊥
private lemma yx {R : Type u} [CommRing R] [IsLocalRing R]
 [IsNoetherianRing R] (b : (maximalIdeal R).spanFinrank = 0) :
 maximalIdeal R = ⊥ := by
 by_contra c
 apply yF c
 have a : Module.finrank (ResidueField R) (CotangentSpace R) = 0 := by
  have h1 : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ((0 : ℕ) : WithBot ℕ∞) := by
   exact_mod_cast b
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h1; exact_mod_cast h1
 have _ : Module.Finite R (CotangentSpace R) := mSl (Ideal.toCotangent (maximalIdeal R))
  (Ideal.toCotangent_surjective (maximalIdeal R))
 have _ : Module.Finite (ResidueField R) (CotangentSpace R) :=
  Module.Finite.of_restrictScalars_finite R (ResidueField R) (CotangentSpace R)
 exact lAs (fun x hx ↦ (Ideal.toCotangent_eq_zero _ _).mp
  ((Module.finrank_zero_iff.mp a).elim (Ideal.toCotangent _ ⟨x, hx⟩) 0))
  (Ideal.pow_le_self (by lia))
private lemma qp {R : Type u} [CommRing R] [IsLocalRing R] {x : R} (hx : x ∈ maximalIdeal R) :
 IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) := by
 have a : Ideal.span ({x} : Set R) ≠ ⊤ := by
  intro htop; apply (maximalIdeal.isMaximal R).ne_top
  exact tUq (htop ▸ Ideal.span_le.mpr (sSI.mpr hx))
 let _ : Nontrivial (R ⧸ Ideal.span ({x} : Set R)) := iNt.mpr a; exact of_surjective' (iK _) iS
private abbrev y4 {R : Type u} [CommRing R] (I : Ideal R) (M : Type u)
 [AddCommGroup M] [Module R M] (hkill : ∀ r ∈ I, ∀ m : M, r • m = 0) :
 Module (R ⧸ I) M :=
 let sm : R ⧸ I → M →+ M := fun q ↦
  Quotient.liftOn' q (fun r ↦ DistribSMul.toAddMonoidHom M r) (by
   intro a b hab; ext m
   change a • m = b • m; rw [← sZ, ← sub_smul]
   exact hkill (a - b) ((Submodule.quotientRel_def I).mp hab) m)
 { smul := fun q m ↦ sm q m
   one_smul := fun m ↦ one_smul R m
   mul_smul := fun q₁ q₂ m ↦ by
    obtain ⟨r1, rfl⟩ := iS q₁; obtain ⟨r2, rfl⟩ := iS q₂; exact mSm r1 r2 m
   smul_zero := fun q ↦ (sm q).map_zero
   smul_add := fun q m1 m2 ↦ (sm q).map_add m1 m2
   add_smul := fun q₁ q₂ m ↦ by
    obtain ⟨r1, rfl⟩ := iS q₁; obtain ⟨r2, rfl⟩ := iS q₂; exact add_smul r1 r2 m
   zero_smul := fun m ↦ zero_smul R m }
private lemma vk {R : Type u} [CommRing R] [IsLocalRing R]
 [IsNoetherianRing R] {x : R} (hx : x ∈ maximalIdeal R) (D : x ∉ maximalIdeal R ^ 2)
 {d : ℕ} (A : (maximalIdeal R).spanFinrank = d + 1) :
 letI : IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) := qp hx
 (maximalIdeal (R ⧸ Ideal.span ({x} : Set R))).spanFinrank ≤ d := by
 let _ : IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) := qp hx
 set I : Ideal R := Ideal.span ({x} : Set R); set m : Ideal R := maximalIdeal R
 set k := ResidueField R; have E : I ≤ m := Ideal.span_le.mpr (sSI.mpr hx)
 have L : Module.finrank k (CotangentSpace R) = d + 1 := by
  have h1 : (m.spanFinrank : WithBot ℕ∞) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
   exact_mod_cast A
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h1; exact_mod_cast h1
 let v : CotangentSpace R := Ideal.toCotangent m ⟨x, hx⟩; have hv : v ≠ 0 := by
  intro hv0; apply D
  rwa [Ideal.toCotangent_eq_zero] at hv0
 have t : Module.Finite k (CotangentSpace R) := Module.finite_of_finrank_pos (by lia)
 let S : Submodule k (CotangentSpace R) := Submodule.span k ({v} : Set (CotangentSpace R))
 have B : Module.finrank k S = 1 := finrank_span_singleton hv
 have j : Module.finrank k (CotangentSpace R ⧸ S) = d := by
  have M := Submodule.finrank_quotient_add_finrank S; lia
 let bQ := Module.finBasis k (CotangentSpace R ⧸ S)
 have f : Surjective (Submodule.mkQ S) := Submodule.mkQ_surjective S
 have g : Surjective (Ideal.toCotangent m) := Ideal.toCotangent_surjective m
 let b : Fin (Module.finrank k (CotangentSpace R ⧸ S)) → m :=
  fun i ↦ (g (f (bQ i)).choose).choose
 have n : ∀ i, Submodule.mkQ S (Ideal.toCotangent m (b i)) = bQ i := by
  intro i; rw [(g (f (bQ i)).choose).choose_spec, (f (bQ i)).choose_spec]
 let T : Set R := Set.insert x (Set.range (fun i ↦ (b i : R))); have F : Ideal.span T ≤ m := by
  rw [Ideal.span_le]; rintro y (rfl | ⟨i, rfl⟩)
  · exact hx
  · exact (b i).2
 have h : Submodule.map (Ideal.toCotangent m)
  (Submodule.comap m.subtype (Ideal.span T)) = ⊤ := by
  rw [eq_top_iff]; intro w _; obtain ⟨c, hc⟩ := bQ.repr.symm.surjective (Submodule.mkQ S w)
  let w₀ : CotangentSpace R := ∑ i, bQ.repr (Submodule.mkQ S w) i • Ideal.toCotangent m (b i)
  have l : w - w₀ ∈ S := by
   rw [← qZ]; change Submodule.mkQ S (w - w₀) = 0
   rw [sSB, sSM]; simp_rw [_root_.map_smul, n, Module.Basis.sum_repr, sub_self]
  rw [Submodule.mem_span_singleton] at l; obtain ⟨a, ha⟩ := l
  have hw : w = a • v + w₀ := by rw [ha, sub_add_cancel]
  rw [hw]; refine Submodule.add_mem _ ?_ ?_
  · obtain ⟨ra, rfl⟩ := iS a; refine ⟨ra • ⟨x, hx⟩, ?_, ?_⟩
    · change ra * x ∈ Ideal.span T; exact Ideal.mul_mem_left _ ra (iSp (Set.mem_insert x _))
    · exact sMS (Ideal.toCotangent m) ra ⟨x, hx⟩
  · refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨ri, K⟩ := iS (bQ.repr (Submodule.mkQ S w) i); rw [← K]; refine ⟨ri • b i, ?_, ?_⟩
    · change ri * (b i : R) ∈ Ideal.span T
      exact Ideal.mul_mem_left _ ri (iSp (Set.mem_insert_of_mem x ⟨i, rfl⟩))
    · exact sMS (Ideal.toCotangent m) ri (b i)
 have q : Ideal.span T = m := by
  refine lAs F ?_
  have G : m ≤ Ideal.span T ⊔ m • m := by
   intro y hy
   have : Ideal.toCotangent m ⟨y, hy⟩ ∈
    Submodule.map (Ideal.toCotangent m) (Submodule.comap m.subtype (Ideal.span T)) := by
    rw [h]; trivial
   obtain ⟨⟨z, hz⟩, hzT, hzy⟩ := this; have C : Ideal.toCotangent m (⟨y, hy⟩ - ⟨z, hz⟩) = 0 := by
    rw [sSB, hzy, sLf]
   rw [Ideal.toCotangent_eq_zero] at C; have H : y = z + (y - z) := (add_sub_cancel z y).symm
   rw [H]; refine Submodule.add_mem_sup hzT ?_
   rwa [sEm, ← pow_two]
  exact Submodule.le_of_le_smul_of_le_jacobson_bot
   (IsNoetherian.noetherian m) (maximalIdeal_le_jacobson ⊥) G
 let π : R →+* R ⧸ I := iK I; have r : maximalIdeal (R ⧸ I) = Ideal.map π m := by
  symm
  refine eq_maximalIdeal (Ideal.Quotient.maximal_of_isField _ ?_)
  let e : (R ⧸ m) ≃+* ((R ⧸ I) ⧸ Ideal.map π m) :=
   (Ideal.quotEquivOfEq (sup_eq_right.mpr E).symm).trans (DoubleQuot.quotQuotEquivQuotSup I m).symm
  exact e.symm.toMulEquiv.isField (Field.toIsField (ResidueField R))
 let U : Set (R ⧸ I) := Set.range (fun i ↦ π (b i : R))
 have o : Ideal.span U = maximalIdeal (R ⧸ I) := by
  rw [r, ← q, Ideal.map_span]; apply lAs
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    exact iSp ⟨(b i : R), Set.mem_insert_of_mem x ⟨i, rfl⟩, rfl⟩
  · rw [Ideal.span_le]; rintro _ ⟨y, hy, rfl⟩; rcases hy with rfl | ⟨i, rfl⟩
    · have J : π y = 0 := iQ.mpr (iSp rfl); rw [J]; exact Submodule.zero_mem _
    · exact iSp ⟨i, rfl⟩
 rw [← o]; have s : U.Finite := Set.finite_range _; have p : U.ncard ≤ d := by
  have h1 : U = (fun i ↦ π (b i : R)) '' Set.univ := Set.image_univ.symm; rw [h1]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_fin, j]
 exact (Submodule.spanFinrank_span_le_ncard_of_finite s).trans p
private lemma vG : ∀ (d : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
 ringKrullDim R = (d : ℕ) → IsDomain R
 | 0, R, _, _, hdim => by
  have hsf : (maximalIdeal R).spanFinrank = 0 := by
   have h := sR (R := R); rw [hdim] at h; exact_mod_cast h
  have hm : maximalIdeal R = ⊥ := yx hsf
  let _ : Field R := (isField_iff_maximalIdeal_eq.mpr hm).toField; infer_instance
 | d + 1, R, _, _, hdim => by
  set m : Ideal R := maximalIdeal R; have hsf : m.spanFinrank = d + 1 := by
   have h := sR (R := R); rw [hdim] at h; exact_mod_cast h
  have v : m ≠ ⊥ := by
   intro hbot; rw [hbot, Submodule.spanFinrank_bot] at hsf; exact Nat.succ_ne_zero d hsf.symm
  have w : m ≠ m ^ 2 := yF v
  have j : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  have c : ∀ p ∈ minimalPrimes R, p ≠ m := by
   intro p hp hpm; subst hpm; have h0 : ringKrullDim R ≤ 0 := by
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun s ↦ ?_)
    have z : s.head.asIdeal ≤ s.last.asIdeal := s.monotone (Fin.zero_le _)
    have g : s.last.asIdeal ≤ maximalIdeal R := le_maximalIdeal s.last.2.ne_top
    have T : s.head.asIdeal = maximalIdeal R :=
     lAs (z.trans g) (hp.2 ⟨s.head.2, bot_le⟩ (z.trans g))
    have F : s.length = 0 := by
     by_contra A
     have U : s.head < s.last := s.strictMono (Fin.pos_iff_ne_zero.mpr (by
      intro h0'; apply A; exact Fin.last_eq_zero_iff.mp h0'))
     exact U.ne (PrimeSpectrum.ext (lAs z (T ▸ g)))
    simp [F]
   rw [hdim] at h0; exact absurd (show d + 1 ≤ 0 by exact_mod_cast h0) (by lia)
  let S : Set (Ideal R) := Set.insert (m ^ 2) (minimalPrimes R)
  have B : S.Finite := j.insert (m ^ 2); have k : ¬ (m : Set R) ⊆ ⋃ J ∈ S, (J : Set R) := by
   intro hsub; have q : ∀ J ∈ S, J ≠ m ^ 2 → J ≠ m ^ 2 → J.IsPrime := by
    intro J hJ A _; rcases hJ with rfl | hJ
    · exact absurd rfl A
    · exact hJ.1.1
   obtain ⟨J, Y, Q⟩ := (Ideal.subset_union_prime_finite B (m ^ 2) (m ^ 2) (f := id) q).mp hsub
   rcases Y with rfl | hJmin
   · exact w (lAs Q (Ideal.pow_le_self (by lia)))
   · exact c J hJmin (lAs (le_maximalIdeal hJmin.1.1.ne_top) Q)
  obtain ⟨x, hxm, t⟩ : ∃ x ∈ m, x ∉ ⋃ J ∈ S, (J : Set R) := by
   by_contra G
   apply k
   intro x hxm; by_contra t
   exact G ⟨x, hxm, t⟩
  have V : x ∉ m ^ 2 := fun h ↦ t (Set.mem_biUnion (Set.mem_insert _ _) h)
  have l : ∀ p ∈ minimalPrimes R, x ∉ p :=
   fun p hp h ↦ t (Set.mem_biUnion (Set.mem_insert_of_mem _ hp) h)
  set I : Ideal R := Ideal.span ({x} : Set R); let _ : IsLocalRing (R ⧸ I) := qp hxm
  have o : ringKrullDim (R ⧸ I) = (d : ℕ) := by
   have H : Module.annihilator R R = ⊥ := by
    ext r
    rw [Module.mem_annihilator, sMb]; exact ⟨fun h ↦ by simpa using h 1, fun h y ↦ by simp [h]⟩
   have C : ∀ p ∈ (Module.annihilator R R).minimalPrimes, x ∉ p := by
    rw [H]; exact l
   have a := Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
    (M := R) C hxm
   rw [Module.supportDim_self_eq_ringKrullDim, Module.supportDim_quotient_eq_ringKrullDim] at a
   have K : I = x • (⊤ : Ideal R) := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
   rw [← rKE (Ideal.quotientEquivAlgOfEq R K).toRingEquiv, hdim] at a
   cases hdQ : ringKrullDim (R ⧸ I) with
   | bot =>
    rw [hdQ] at a; exact absurd a WithBot.bot_ne_coe
   | coe e =>
    cases e with
    | top =>
     rw [hdQ] at a; have L : (⊤ : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := WithBot.coe_inj.mp a
     exact absurd L (ENat.top_ne_natCast (d + 1))
    | coe n =>
     rw [hdQ] at a; have hn : n + 1 = d + 1 := by exact_mod_cast a
     exact_mod_cast Nat.succ.inj hn
  have N : (maximalIdeal (R ⧸ I)).spanFinrank ≤ ringKrullDim (R ⧸ I) := by
   rw [o]; exact_mod_cast vk hxm V hsf
  have _ : IsRegularLocalRing (R ⧸ I) := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ N
  have _ : IsDomain (R ⧸ I) := vG d (R ⧸ I) o
  have O : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  obtain ⟨p, i, Z⟩ := Ideal.exists_minimalPrimes_le (J := I) bot_le
  have W : x ∉ p := l p i; have P : p ≤ I • p := by
   intro y hyp; obtain ⟨r, rfl⟩ := iMp.mp (Z hyp)
   have X : r ∈ p := (i.1.1.mem_or_mem hyp).resolve_right W
   rw [mul_comm, Ideal.smul_eq_mul]; exact Ideal.mul_mem_mul (iSp rfl) X
  have D : I ≤ Ideal.jacobson ⊥ :=
   (Ideal.span_le.mpr (sSI.mpr hxm)).trans (maximalIdeal_le_jacobson ⊥)
  have E : p = ⊥ :=
   Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I p (IsNoetherian.noetherian p) P D
  have b : (⊥ : Ideal R).IsPrime := E ▸ i.1.1
  have _ : IsDomain (R ⧸ (⊥ : Ideal R)) := (Ideal.Quotient.isDomain_iff_prime (⊥ : Ideal R)).mpr b
  exact (RingEquiv.quotientBot R).symm.toMulEquiv.isDomain (R ⧸ (⊥ : Ideal R))

/-- Every regular local ring is an integral domain (Auslander-Buchsbaum). -/
theorem regularLocal_isDomain (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R := by
 have hsf := (sR (R := R)).symm; exact vG (maximalIdeal R).spanFinrank R hsf

private lemma vl {R : Type u} [CommRing R]
 [IsRegularLocalRing R] {d : ℕ} (c : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞))
 {x : R} (g : x ∈ maximalIdeal R) (i : x ∉ maximalIdeal R ^ 2) :
 IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R)) ∧
  ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) = (d : ℕ) ∧
  IsSMulRegular R x := by
 have _ : IsDomain R := regularLocal_isDomain R; have l : x ≠ 0 := by
  intro h0; subst h0; exact i (Submodule.zero_mem _)
 have f : IsSMulRegular R x := smul_right_injective R l
 have a := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim f g; rw [c] at a
 let _ : IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) := qp g
 have b : ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) = (d : ℕ) := by
  cases hdQ : ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) with
  | bot => rw [hdQ] at a; exact absurd a WithBot.bot_ne_coe
  | coe e =>
   cases e with
   | top =>
    rw [hdQ] at a; have j : (⊤ : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := WithBot.coe_inj.mp a
    exact absurd j (ENat.top_ne_natCast (d + 1))
   | coe n =>
    rw [hdQ] at a; have hn : n + 1 = d + 1 := by exact_mod_cast a
    exact_mod_cast Nat.succ.inj hn
 have m : (maximalIdeal R).spanFinrank = d + 1 := by
  have h := sR (R := R); rw [c] at h; exact_mod_cast h
 have k : (maximalIdeal (R ⧸ Ideal.span ({x} : Set R))).spanFinrank ≤
  ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) := by
  rw [b]; exact_mod_cast vk g i m
 exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ k, b, f⟩
private lemma vn {R : Type u} [CommRing R] [IsLocalRing R]
 [IsNoetherianRing R] (hm : maximalIdeal R ≠ ⊥) :
 ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 := by
 have b := yF hm; by_contra a
 apply b
 refine lAs ?_ (Ideal.pow_le_self (by lia))
 intro x hx; by_contra c
 exact a ⟨x, hx, c⟩
private def zA (R : Type u) [CommRing R] (x : R) (M : Type u) [AddCommGroup M]
 [Module R M] : Type u :=
 M ⧸ (x • (⊤ : Submodule R M))
private instance jB (R : Type u) [CommRing R] (x : R) (M : Type u)
 [AddCommGroup M] [Module R M] : AddCommGroup (zA R x M) :=
 inferInstanceAs (AddCommGroup (M ⧸ (x • (⊤ : Submodule R M))))
private instance jH (R : Type u) [CommRing R] (x : R) (M : Type u)
 [AddCommGroup M] [Module R M] : Module R (zA R x M) :=
 inferInstanceAs (Module R (M ⧸ (x • (⊤ : Submodule R M))))
private instance jI (R : Type u) [CommRing R] (x : R) (M : Type u)
 [AddCommGroup M] [Module R M] : Module (R ⧸ Ideal.span ({x} : Set R)) (zA R x M) :=
 y4 (Ideal.span ({x} : Set R)) (zA R x M) (by
  intro r hr q; obtain ⟨c, rfl⟩ := iMp.mp hr
  obtain ⟨m, rfl⟩ := qS _ q; change Submodule.Quotient.mk ((c * x) • m) = 0; rw [mSm, (qZ _)]
  exact Submodule.smul_mem (x • ⊤) c (Submodule.smul_mem_pointwise_smul m x ⊤ trivial))
private instance jD (R : Type u) [CommRing R] (x : R) (M : Type u) [AddCommGroup M] [Module R M] :
 IsScalarTower R (R ⧸ Ideal.span ({x} : Set R)) (zA R x M) :=
 IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
private instance jJ (R : Type u) [CommRing R] (x : R) (M : Type u)
 [AddCommGroup M] [Module R M] [Module.Finite R M] :
 Module.Finite (R ⧸ Ideal.span ({x} : Set R)) (zA R x M) :=
 let _ : Module.Finite R (zA R x M) :=
  mSl (Submodule.mkQ (x • (⊤ : Submodule R M))) (Submodule.mkQ_surjective _)
 Module.Finite.of_restrictScalars_finite R _ _
private def qc {R : Type u} [CommRing R] (x : R) {M N : Type u}
 [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
 zA R x M →ₗ[R ⧸ Ideal.span ({x} : Set R)] zA R x N where
 toFun := Submodule.mapQ (x • ⊤) (x • ⊤) f (by
  rintro _ ⟨m0, _, rfl⟩; refine Submodule.mem_comap.mpr ?_
  change f (x • m0) ∈ x • ⊤; rw [f.map_smul]
  exact Submodule.smul_mem_pointwise_smul (f m0) x ⊤ trivial)
 map_add' := mA _
 map_smul' r q := by
  obtain ⟨r₀, rfl⟩ := iS r; exact sMS (Submodule.mapQ (x • ⊤) (x • ⊤) f _) r₀ q
private def yf (R : Type u) [CommRing R] (x : R) (n : ℕ) :
 zA R x (Fin n → R) ≃ₗ[R ⧸ Ideal.span ({x} : Set R)] (Fin n → (R ⧸ Ideal.span ({x} : Set R))) where
 toFun := Submodule.liftQ (x • (⊤ : Submodule R (Fin n → R)))
  ({ toFun := fun f i ↦ iK (Ideal.span ({x} : Set R)) (f i)
     map_add' := fun f g ↦ fX fun i ↦ mA _ (f i) (g i)
     map_smul' := fun r f ↦ fX fun i ↦ sML (iK (Ideal.span ({x} : Set R))) r (f i) } :
   (Fin n → R) →ₗ[R] (Fin n → (R ⧸ Ideal.span ({x} : Set R))))
  (by
   rintro _ ⟨f, _, rfl⟩; ext i
   change Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (x * f i) = 0; rw [iQ]
   exact Ideal.mul_mem_right (f i) _ (iSp rfl))
 map_add' := mA _
 map_smul' r q := by
  obtain ⟨r₀, rfl⟩ := iS r; obtain ⟨f, rfl⟩ := qS _ q; ext i
  exact sML (iK (Ideal.span ({x} : Set R))) r₀ (f i)
 invFun g := Submodule.Quotient.mk (fun i ↦ (iS (g i)).choose)
 left_inv q := by
  obtain ⟨f, rfl⟩ := qS _ q; apply (Submodule.Quotient.eq _).mpr
  have a : ∀ i, (iS (iK (Ideal.span ({x} : Set R)) (f i))).choose - f i ∈
   Ideal.span ({x} : Set R) := by
   intro i; rw [← iQ, sSB, (iS _).choose_spec, sLf]
  refine ⟨fun i ↦ (iMp.mp (a i)).choose, trivial, ?_⟩
  ext i
  have hi := (iMp.mp (a i)).choose_spec; exact (mul_comm x _).trans hi
 right_inv g := by
  ext i
  exact (iS (g i)).choose_spec
private lemma vT {R : Type u} [CommRing R] {x : R}
 {P M : Type u} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
 (f : P →ₗ[R] M) (hf : Surjective f) (a : IsSMulRegular M x) :
 (sMk (mH (qc x (LinearMap.ker f).subtype)) (mH (qc x f)) (by
  ext q
  obtain ⟨k, rfl⟩ := qS _ q; change Submodule.Quotient.mk (f k.1) = 0
  rw [k.2, Submodule.Quotient.mk_zero])).ShortExact where
 exact := by
  rw [mEx]; intro q hq; obtain ⟨p, rfl⟩ := qS _ q; change Submodule.Quotient.mk (f p) = 0 at hq
  rw [qZ] at hq; obtain ⟨m, _, h⟩ := hq; obtain ⟨p', rfl⟩ := hf m; have b : x • f p' = f p := h
  have hk : p - x • p' ∈ LinearMap.ker f := by
   rw [mKr, sSB, f.map_smul, b, sLf]
  refine ⟨Submodule.Quotient.mk ⟨p - x • p', hk⟩, ?_⟩
  change Submodule.Quotient.mk (p - x • p') = Submodule.Quotient.mk p
  apply (Submodule.Quotient.eq _).mpr
  rw [sub_sub_cancel_left, ← smul_neg]; exact Submodule.smul_mem_pointwise_smul (-p') x ⊤ trivial
 mono_f := by
  rw [mM]; intro q₁ q₂ hq; obtain ⟨k1, rfl⟩ := qS _ q₁; obtain ⟨k2, rfl⟩ := qS _ q₂
  have c : (Submodule.Quotient.mk (k1.1 - k2.1) : zA R x P) = 0 := sZ.mpr hq; rw [qZ] at c
  obtain ⟨p, _, e⟩ := c; have d : x • p = k1.1 - k2.1 := e; have g : f p = 0 := by
   apply a
   change x • f p = x • (0 : M); rw [sMz, ← f.map_smul, d, sSB, k1.2, k2.2, sLf]
  apply (Submodule.Quotient.eq _).mpr
  exact ⟨⟨p, g⟩, trivial, sE e⟩
 epi_g := by
  rw [mE]; intro q; obtain ⟨m, rfl⟩ := qS _ q; obtain ⟨p, rfl⟩ := hf m
  exact ⟨Submodule.Quotient.mk p, rfl⟩
private lemma vB {R : Type u} [CommRing R] (M : Type u)
 [AddCommGroup M] [Module R M] [Module.Finite R M] :
 ∃ (r : ℕ) (f : (Fin r → R) →ₗ[R] M), Surjective f := by
 obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
 refine ⟨r, Fintype.linearCombination R s, ?_⟩
 rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]
private lemma yP {R : Type u} [CommRing R] [IsLocalRing R]
 [IsNoetherianRing R] {x : R} (B : x ∈ maximalIdeal R) (l : IsSMulRegular R x) :
 ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M], IsSMulRegular M x →
  (HasProjectiveDimensionLE (mO R M) n ↔ HasProjectiveDimensionLE
   (mO (R ⧸ Ideal.span ({x} : Set R)) (zA R x M)) n)
 | 0, M, _, _, _, hregM => by
  set R' := R ⧸ Ideal.span ({x} : Set R); let _ : IsLocalRing R' := qp B
  simp only [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one,
   ← IsProjective.iff_projective]
  refine ⟨fun hproj ↦ ?_, fun hprojQ ↦ ?_⟩
  · have _ : Module.Projective R M := hproj
    have _ : Module.Free R M := Module.free_of_flat_of_isLocalRing
    obtain ⟨r, b⟩ : ∃ (r : ℕ), Nonempty (Module.Basis (Fin r) R M) := by
     let s := Module.Free.ChooseBasisIndex R M; let bs := Module.Free.chooseBasis R M
     have _ : Finite s := Module.Finite.finite_basis bs; let _ : Fintype s := Fintype.ofFinite s
     exact ⟨Fintype.card s, ⟨bs.reindex (Fintype.equivFin s)⟩⟩
    obtain ⟨b⟩ := b; let e : M ≃ₗ[R] (Fin r → R) := b.equivFun
    let eQ : zA R x M ≃ₗ[R'] (Fin r → R') :=
     (LinearEquiv.ofBijective (qc x e.toLinearMap) ⟨fun q₁ q₂ h ↦ by
      have o : qc x e.symm.toLinearMap (qc x e.toLinearMap q₁) =
       qc x e.symm.toLinearMap (qc x e.toLinearMap q₂) :=
       cA _ h
      obtain ⟨m1, rfl⟩ := qS _ q₁; obtain ⟨m2, rfl⟩ := qS _ q₂
      change (Submodule.Quotient.mk (e.symm (e m1)) : zA R x M) =
       Submodule.Quotient.mk (e.symm (e m2)) at o
      rw [e.symm_apply_apply, e.symm_apply_apply] at o; exact o, fun q ↦ by
       obtain ⟨v, rfl⟩ := qS _ q; exact ⟨Submodule.Quotient.mk (e.symm v), by
        change Submodule.Quotient.mk (e (e.symm v)) = Submodule.Quotient.mk v
        rw [e.apply_symm_apply]⟩⟩).trans (yf R x r)
    exact Module.Projective.of_equiv eQ.symm
  · have _ : Module.Projective R' (zA R x M) := hprojQ
    have _ : Module.Free R' (zA R x M) := Module.free_of_flat_of_isLocalRing
    let s := Module.Free.ChooseBasisIndex R' (zA R x M)
    let bs := Module.Free.chooseBasis R' (zA R x M)
    have _ : Finite s := Module.Finite.finite_basis bs; let _ : Fintype s := Fintype.ofFinite s
    let r := Fintype.card s
    let b : Module.Basis (Fin r) R' (zA R x M) := bs.reindex (Fintype.equivFin s)
    let g : Fin r → M := fun i ↦ (qS _ (b i)).choose
    have hg : ∀ i, (Submodule.Quotient.mk (g i) : zA R x M) = b i :=
     fun i ↦ (qS _ (b i)).choose_spec
    let f : (Fin r → R) →ₗ[R] M := Fintype.linearCombination R g; have d : Surjective f := by
     rw [← LinearMap.range_eq_top]; refine tUq ?_
     have O : (⊤ : Submodule R M) ≤
      LinearMap.range f ⊔ Ideal.span ({x} : Set R) • (⊤ : Submodule R M) := by
      intro m _; let q : zA R x M := Submodule.Quotient.mk m
      let c : Fin r → R := fun i ↦ (iS (b.repr q i)).choose
      have hc : ∀ i, iK (Ideal.span ({x} : Set R)) (c i) = b.repr q i :=
       fun i ↦ (iS (b.repr q i)).choose_spec
      have J : (Submodule.Quotient.mk (f c) : zA R x M) = q := by
       change Submodule.mkQ (x • (⊤ : Submodule R M)) (∑ i, c i • g i) = q; rw [sSM]
       have K : (∑ i : Fin r, (Submodule.mkQ (x • (⊤ : Submodule R M)) (c i • g i) :
        zA R x M)) = ∑ i : Fin r, b.repr q i • b i := by
        refine fCg rfl fun i _ ↦ ?_
        rw [sMS, ← hc i]; exact cA (c i • ·) (hg i)
       rw [K, b.sum_repr]
      have D : m - f c ∈ x • (⊤ : Submodule R M) := (Submodule.Quotient.eq _).mp J.symm
      obtain ⟨m', _, U⟩ := D; rw [show m = f c + (m - f c) from (add_sub_cancel (f c) m).symm]
      refine Submodule.add_mem_sup ⟨c, rfl⟩ ?_
      rw [← U]; exact Submodule.smul_mem_smul (iSp rfl) trivial
     have hjac : Ideal.span ({x} : Set R) ≤ Ideal.jacobson ⊥ :=
      (Ideal.span_le.mpr (sSI.mpr B)).trans (maximalIdeal_le_jacobson ⊥)
     exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) hjac O
    have hS := vT f d hregM; have E : Function.Injective (qc x f) := by
     intro q₁ q₂ hfq; obtain ⟨u1, rfl⟩ := (yf R x r).symm.surjective q₁
     obtain ⟨u2, rfl⟩ := (yf R x r).symm.surjective q₂
     congr 1
     have t : ∀ u : Fin r → R',
      qc x f ((yf R x r).symm u) = ∑ i, u i • b i := by
      intro u; let cu : Fin r → R := fun i ↦ (iS (u i)).choose
      have Q : ∀ i, iK (Ideal.span ({x} : Set R)) (cu i) = u i := fun i ↦ (iS (u i)).choose_spec
      have S : qc x f ((yf R x r).symm u) =
       Submodule.mkQ (x • (⊤ : Submodule R M)) (∑ i, cu i • g i) := by
       change Submodule.mkQ (x • (⊤ : Submodule R M)) (f cu) = _
       rw [Fintype.linearCombination_apply]
      rw [S, sSM]; refine fCg rfl fun i _ ↦ ?_
      rw [sMS, ← Q i]; exact cA (cu i • ·) (hg i)
     rw [t u1, t u2] at hfq; funext i
     have F := cA (fun z ↦ b.repr z i) hfq
     simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using F
    have G : Subsingleton (zA R x (LinearMap.ker f)) := by
     refine sI fun a₁ a₂ ↦ ?_
     have H : Function.Injective (qc x (LinearMap.ker f).subtype) := (mM _).mp hS.mono_f; apply H
     apply E
     have w : ∀ a, qc x f (qc x (LinearMap.ker f).subtype a) = 0 := by
      intro a; obtain ⟨k, rfl⟩ := qS _ a
      change Submodule.Quotient.mk (f k.1) = 0; rw [k.2, Submodule.Quotient.mk_zero]
     rw [w, w]
    have y : (⊤ : Submodule R (LinearMap.ker f)) =
     Ideal.span ({x} : Set R) • (⊤ : Submodule R (LinearMap.ker f)) := by
     refine lAs ?_ lTp
     intro k _; have L : (Submodule.Quotient.mk k : zA R x (LinearMap.ker f)) = 0 := G.elim _ _
     rw [qZ] at L; obtain ⟨k', _, N⟩ := L; rw [← N]; exact Submodule.smul_mem_smul (iSp rfl) trivial
    have hjac : Ideal.span ({x} : Set R) ≤ Ideal.jacobson ⊥ :=
     (Ideal.span_le.mpr (sSI.mpr B)).trans (maximalIdeal_le_jacobson ⊥)
    have j : (⊤ : Submodule R (LinearMap.ker f)) = ⊥ :=
     Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _) y.le hjac
    have C : Function.Injective f := by
     rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro p hp
     have : (⟨p, hp⟩ : LinearMap.ker f) ∈ (⊥ : Submodule R (LinearMap.ker f)) := by
      rw [← j]; trivial
     rw [sMb] at this; exact cA Subtype.val this
    exact Module.Projective.of_equiv (LinearEquiv.ofBijective f ⟨C, d⟩)
 | n + 1, M, _, _, _, hregM => by
  set R' := R ⧸ Ideal.span ({x} : Set R); obtain ⟨r, f, hf⟩ := vB (R := R) M
  have hS : f.shortComplexKer.ShortExact := sCK hf
  have hprojP : Projective (mO R (Fin r → R)) := (pPr (P := mO R (Fin r → R))).mp inferInstance
  have T := vT f hf hregM
  have A : Projective (mO R' (zA R x (Fin r → R))) :=
   (pPr (P := mO R' (zA R x (Fin r → R)))).mp (Module.Projective.of_equiv (yf R x r).symm)
  have I : IsSMulRegular (LinearMap.ker f) x := by
   intro k1 k2 hk; ext i
   exact l (cF (cA Subtype.val hk) i)
  have ih := yP B l n (LinearMap.ker f) I; simp only [HasProjectiveDimensionLE] at ih ⊢
  rw [hS.hasProjectiveDimensionLT_X₃_iff n hprojP, T.hasProjectiveDimensionLT_X₃_iff n A]; exact ih
private lemma vr : ∀ (d : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
 ringKrullDim R = (d : ℕ) →
 ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
  HasProjectiveDimensionLE (mO R M) d
 | 0, R, _, _, hdim, M, _, _, _ => by
  have hsf : (maximalIdeal R).spanFinrank = 0 := by
   have h := sR (R := R); rw [hdim] at h; exact_mod_cast h
  have hm : maximalIdeal R = ⊥ := yx hsf
  let _ : Field R := (isField_iff_maximalIdeal_eq.mpr hm).toField
  simp only [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one,
   ← IsProjective.iff_projective]
  infer_instance
 | d + 1, R, _, _, hdim, M, _, _, _ => by
  have c : maximalIdeal R ≠ ⊥ := by
   intro hbot; have h := sR (R := R); rw [hdim, hbot, Submodule.spanFinrank_bot] at h
   exact Nat.succ_ne_zero d (by exact_mod_cast h.symm)
  obtain ⟨x, g, l⟩ := vn c; let _ : IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) := qp g
  obtain ⟨m, j, a⟩ := vl hdim g l; obtain ⟨r, f, hf⟩ := vB (R := R) M
  have hS : f.shortComplexKer.ShortExact := sCK hf
  have b : Projective (mO R (Fin r → R)) := (pPr (P := mO R (Fin r → R))).mp inferInstance
  have e : IsSMulRegular (LinearMap.ker f) x := by
   intro k1 k2 hk; ext i
   exact a (cF (cA Subtype.val hk) i)
  have k : HasProjectiveDimensionLE
   (mO (R ⧸ Ideal.span ({x} : Set R)) (zA R x (LinearMap.ker f))) d :=
   vr d (R ⧸ Ideal.span ({x} : Set R)) j (zA R x (LinearMap.ker f))
  have hK : HasProjectiveDimensionLE (mO R (LinearMap.ker f)) d :=
   (yP g a d (LinearMap.ker f) e).mpr k
  simp only [HasProjectiveDimensionLE] at hK ⊢
  exact (hS.hasProjectiveDimensionLT_X₃_iff d b).mpr hK
private lemma wr {R : Type u} [CommRing R] (E : ModuleCat.{u} R)
 (h : ∀ I : Ideal R, Subsingleton (Ext (mO R (R ⧸ I)) E 1)) :
 Injective E := by
 rw [← iIj, ← Module.Baer.iff_injective]; intro I g
 let S : ShortComplex (ModuleCat.{u} R) :=
  sMk (mH I.subtype) (mH (Submodule.mkQ I)) (by ext x; exact (qZ I).mpr x.2)
 have hS : S.ShortExact :=
  { exact := by
     rw [mEx]; intro r hr; exact ⟨⟨r, (qZ I).mp hr⟩, rfl⟩
    mono_f := (mM _).mpr Subtype.val_injective
    epi_g := (mE _).mpr (Submodule.mkQ_surjective I) }
 let gm : S.X₁ ⟶ E := mH g
 have h0 : (hS.extClass.precomp E (aZr 1)) (Ext.mk₀ gm) = 0 := (h I).elim _ _
 have c := (aEx _).mp (Ext.contravariant_sequence_exact₁' hS E 0 1 (aZr 1)) (Ext.mk₀ gm) h0
 obtain ⟨f₀, a⟩ := c; obtain ⟨f, rfl⟩ := (mBj (mO R R) E).surjective f₀
 have b : Ext.mk₀ (S.f ≫ f) = Ext.mk₀ gm := by
  rw [← mKM]; exact a
 have d : S.f ≫ f = gm := (mBj _ _).injective b; refine ⟨f.hom, fun r hr ↦ ?_⟩
 exact congr($(d).hom ⟨r, hr⟩)
private lemma vp {R : Type u} [CommRing R] : ∀ (d : ℕ) (N : ModuleCat.{u} R),
 (∀ I : Ideal R, Subsingleton (Ext (mO R (R ⧸ I)) N (d + 1))) →
 HasInjectiveDimensionLE N d
 | 0, N, h => by
  simp only [HasInjectiveDimensionLE, zero_add, ← injective_iff_hasInjectiveDimensionLT_one]
  exact wr N h
 | d + 1, N, h => by
  obtain ⟨J, hJ, ι, _⟩ := (inferInstance : EnoughInjectives (ModuleCat.{u} R)).presentation N
  let S := sMk ι (cP ι) (cC ι); have hS : S.ShortExact := { exact := xCk ι }
  have hQ : ∀ I : Ideal R, Subsingleton (Ext (mO R (R ⧸ I)) S.X₃ (d + 1)) := by
   intro I; refine sI fun a b ↦ ?_
   rw [← sZ]; have e : (a - b).comp hS.extClass rfl = 0 := (h I).elim _ _
   obtain ⟨c, hc⟩ := vS3 (mO R (R ⧸ I)) hS (a - b) rfl e; have f : c = 0 := eZi c; rw [← hc, f, eZr]
  have ih : HasInjectiveDimensionLT S.X₃ (d + 1) := vp d S.X₃ hQ
  exact (hS.hasInjectiveDimensionLT_X₃_iff d hJ).mp ih
private lemma q1 {R : Type u} [CommRing R]
 [IsRegularLocalRing R] {d : ℕ} (c : ringKrullDim R ≤ (d : ℕ)) (N : ModuleCat.{u} R) :
 HasInjectiveDimensionLE N d := by
 set d0 : ℕ := (maximalIdeal R).spanFinrank
 have a : ringKrullDim R = (d0 : ℕ) := (sR (R := R)).symm; have b : d0 ≤ d := by
  rw [a] at c; exact_mod_cast c
 have e : HasInjectiveDimensionLE N d0 := by
  refine vp d0 N fun I ↦ ?_
  have _ : HasProjectiveDimensionLE (mO R (R ⧸ I)) d0 := vr d0 R a (R ⧸ I)
  exact HasProjectiveDimensionLT.subsingleton (mO R (R ⧸ I)) (d0 + 1) (d0 + 1) lRf N
 exact hLg N (d0 + 1) (d + 1) (Nat.succ_le_succ b)
/-- Global Auslander-Buchsbaum-Serre injective dimension bound: over any regular Noetherian ring
`A` of Krull dimension at most `d`, every (not necessarily finitely generated) `A`-module has
injective dimension at most `d`. -/
theorem regularRing_injectiveDimension_le (A : Type u) [CommRing A] [IsRegularRing A]
    {d : ℕ} (hdim : ringKrullDim A ≤ (d : ℕ)) (N : ModuleCat.{u} A) :
    injectiveDimension N ≤ (d : ℕ) := by
 rw [iDL, ModuleCat.hasInjectiveDimensionLE_iff_forall_primeSpectrum]; intro p
 have hdimp : ringKrullDim (Localization.AtPrime p.asIdeal) ≤ (d : ℕ) := by
  refine (Order.krullDim_le_of_strictMono (fun q : PrimeSpectrum (Localization.AtPrime p.asIdeal) ↦
   PrimeSpectrum.comap (algebraMap A (Localization.AtPrime p.asIdeal)) q) ?_).trans hdim
  intro q₁ q₂ hlt
  have hle : PrimeSpectrum.comap (algebraMap A (Localization.AtPrime p.asIdeal)) q₁ ≤
   PrimeSpectrum.comap (algebraMap A (Localization.AtPrime p.asIdeal)) q₂ :=
   Ideal.comap_mono hlt.le
  refine lNe hle fun heq ↦ hlt.ne ?_
  exact PrimeSpectrum.ext ((IsLocalization.orderEmbedding p.asIdeal.primeCompl
   (Localization.AtPrime p.asIdeal)).injective (cA asIdeal heq))
 exact q1 hdimp (N.localizedModule p.asIdeal.primeCompl)

/-- Global Auslander-Buchsbaum-Serre projective dimension bound: over any regular Noetherian ring
`A` of Krull dimension at most `d`, every (not necessarily finitely generated) `A`-module has
projective dimension at most `d`. -/
theorem regularRing_projectiveDimension_le (A : Type u) [CommRing A] [IsRegularRing A]
    {d : ℕ} (hdim : ringKrullDim A ≤ (d : ℕ)) (M : ModuleCat.{u} A) :
    projectiveDimension M ≤ (d : ℕ) := by
 rw [pDL]; refine HasProjectiveDimensionLT.mk fun i hi N e ↦ ?_
 have _ : HasInjectiveDimensionLE N d := (iDL N d).mp (regularRing_injectiveDimension_le A hdim N)
 exact e.eq_zero_of_hasInjectiveDimensionLT (d + 1) hi

/-! ## Section 2: Open Extension by Zero and Grothendieck Tohoku Vanishing -/

private abbrev zc (X : TopCat.{u}) := TopCat.Sheaf AddCommGrpCat.{u} X
private instance jK (X : TopCat.{u}) : HasExt.{u} (zc X) :=
 inferInstanceAs (HasExt.{u} (Sheaf (grothendieckTopology X) AddCommGrpCat.{u}))
private instance yn (X : TopCat.{u}) : EnoughInjectives (zc X) :=
 inferInstanceAs (EnoughInjectives (Sheaf (grothendieckTopology X) AddCommGrpCat.{u}))
private def zr {X : TopCat.{u}}
 (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X) :
 P.stalk x ≅ TopCat.Presheaf.stalk ((pH (grothendieckTopology X) AddCommGrpCat.{u}).obj P).obj x :=
 by
  classical
  have h : IsIso ((sF x).map (tS (grothendieckTopology X) P)) :=
   Adjunction.isIso_map_unit_of_isLeftAdjoint_comp (sA (grothendieckTopology X) AddCommGrpCat.{u})
    (skyscraperSheafForgetAdjunction x)
  exact @asIso _ _ _ _ ((sF x).map (tS (grothendieckTopology X) P)) h
private lemma yb {X : TopCat.{u}}
 (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X) :
 (zr P x).hom = (sF x).map (tS (grothendieckTopology X) P) := rfl
private lemma y0 {X : TopCat.{u}}
 (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X) (V : Opens X) (hxV : x ∈ V)
 (s : P.obj (op V)) :
 (zr P x).hom (P.germ V x hxV s) = TopCat.Presheaf.germ
  ((pH (grothendieckTopology X) AddCommGrpCat.{u}).obj P).obj
  V x hxV ((tS (grothendieckTopology X) P).app (op V) s) :=
 sM V x hxV (tS (grothendieckTopology X) P) s
private def w7 {X : TopCat.{u}} : IsTerminal (⊤ : Opens X) :=
 IsTerminal.ofUniqueHom (fun _ ↦ oL lTp) (fun _ _ ↦ sEl _ _)
private lemma qd {X : TopCat.{u}} {F G : zc X} (f : F ⟶ G) :
 Mono f ↔ ∀ x : X, Mono ((sF x).map f.hom) := by
 constructor
 · intro _ x; exact Functor.map_mono (sFg X ⋙ sF x) f
 · intro h; have b : IsZero (kernel f) := by
    rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]; intro x
    let a := sFg X ⋙
     sF x
    have _ : Mono (a.map f) := h x
    have c : IsZero (kernel (a.map f)) := (IsZero.iff_id_eq_zero _).mpr ((cMn (kI (a.map f))).mp (by
     rw [iCp, zCp]; exact (cMn (a.map f)).mp (by rw [kC, zCp])))
    exact c.of_iso (asIso (kernelComparison f a))
   exact Abelian.mono_of_kernel_ι_eq_zero f (b.eq_of_src _ _)
private lemma yj {X : TopCat.{u}} {F G : zc X} (f : F ⟶ G) (h : IsZero (cokernel f)) : Epi f :=
 Abelian.epi_of_cokernel_π_eq_zero f (h.eq_of_tgt _ _)
private lemma ww {X : TopCat.{u}} (G : zc X) {W : Opens X}
 (hW : W = ⊥) : IsZero (G.obj.obj (op W)) := by
 subst hW; exact IsTerminal.isZero G.isTerminalOfEmpty
private def zh {X : TopCat.{u}} (U V : Opens X) (_ : V ≤ U) : Opens (tO U) :=
 (Opens.map U.inclusion').obj V
private lemma zE {X : TopCat.{u}} {U V W : Opens X} (hV : V ≤ U) (hW : W ≤ U)
 (hWV : W ≤ V) : zh U W hW ≤ zh U V hV :=
 fun _ hy ↦ hWV hy
private lemma zD {X : TopCat.{u}} {U : Opens X} (W : Opens (tO U)) :
 zh U ((oJ U) W) (by rintro _ ⟨y, _, rfl⟩; exact y.2) = W := by
 ext ⟨y, hy⟩
 change (∃ z : U, z ∈ W ∧ (z : X) = y) ↔ ⟨y, hy⟩ ∈ W
 exact ⟨fun ⟨z, hz, heq⟩ ↦ (sE heq : z = ⟨y, hy⟩) ▸ hz, fun h ↦ ⟨⟨y, hy⟩, h, rfl⟩⟩
private def zj {X : TopCat.{u}} (U : Opens X) :
 zc (tO U) ⥤ TopCat.Presheaf AddCommGrpCat.{u} X where
 obj F :=
  { obj := fun V ↦ aO (∀ h : PLift (V.unop ≤ U), F.obj.obj (op (zh U V.unop h.down)))
    map := fun {V W} i ↦ aH
     { toFun := fun s hW ↦
        open scoped Classical in
        if hV : V.unop ≤ U then F.obj.map (oL (zE hV hW.down i.unop.le)).op (s ⟨hV⟩)
        else 0
       map_zero' := by
        classical
        funext hW; split_ifs with hV
        · exact mZ _
        · rfl
       map_add' := fun s1 s2 ↦ by
        classical
        funext hW; split_ifs with hV
        · exact mA _ (s1 ⟨hV⟩) (s2 ⟨hV⟩)
        · exact (aZr 0).symm }
    map_id := fun V ↦ by
     classical
     apply aX; intro s; funext ⟨hV⟩
     change (if h : V.unop ≤ U then F.obj.map (homOfLE (zE h hV lRf)).op (s ⟨h⟩)
      else 0) = s ⟨hV⟩
     rw [dif_pos hV]; exact congr(($(F.obj.map_id (op (zh U V.unop hV)))).hom (s ⟨hV⟩))
    map_comp := fun {V1 V2 V3} i j ↦ by
     classical
     apply aX; intro s; funext ⟨h3⟩
     dsimp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp,
      Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
     by_cases h1 : V1.unop ≤ U
     · have h2 : V2.unop ≤ U := i.unop.le.trans h1; rw [dif_pos h1, dif_pos h2, dif_pos h1]
       exact congr(($(F.obj.map_comp (oL (zE h1 h2 i.unop.le)).op
        (oL (zE h2 h3 j.unop.le)).op)).hom (s ⟨h1⟩))
     · rw [dif_neg h1]; split_ifs with h2
       · exact (mZ _).symm
       · rfl }
 map {F1 F2} φ :=
  { app := fun V ↦ aH
     { toFun := fun s hV ↦ φ.hom.app (op (zh U V.unop hV.down)) (s hV)
       map_zero' := fX fun _ ↦ mZ _
       map_add' := fun s1 s2 ↦ fX fun hV ↦ mA _ (s1 hV) (s2 hV) }
    naturality := fun {V W} i ↦ by
     classical
     apply aX; intro s; funext ⟨hW⟩
     dsimp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp,
      Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
     split_ifs with hV
     · exact congr(($(φ.hom.naturality (oL (zE hV hW i.unop.le)).op)).hom (s ⟨hV⟩))
     · exact mZ _ }
 map_id _ := rfl
 map_comp _ _ := rfl
private def zg {X : TopCat.{u}} (U : Opens X) : zc (tO U) ⥤ zc X :=
 zj U ⋙ pH (grothendieckTopology X) AddCommGrpCat.{u}
private def zp {X : TopCat.{u}} {U V : Opens X}
 (F : zc (tO U)) (hV : V ≤ U) :
 ((zj U).obj F).obj (op V) ≅ F.obj.obj (op (zh U V hV)) where
 hom := aH
  { toFun := fun s ↦ s ⟨hV⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
 inv := aH
  { toFun := fun a _ ↦ a, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
 hom_inv_id := rfl
 inv_hom_id := rfl
private lemma zw {X : TopCat.{u}} {U V : Opens X} (hV : V ≤ U) : (oJ U) (zh U V hV) = V :=
 lAs (by rintro _ ⟨y, hy, rfl⟩; exact hy) (fun z hz ↦ ⟨⟨z, hV hz⟩, hz, rfl⟩)
private def zQ {X : TopCat.{u}} (U : Opens X) (F : zc (tO U)) (G : zc X) :
 ((zj U).obj F ⟶ G.obj) ≃ (F ⟶ U.sheafRestrict.obj G) where
 toFun α :=
  { hom :=
     { app := fun W ↦ let V : Opens X := (oJ U) W.unop
        have hV : V ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
        F.obj.map (eH (zD W.unop)).op ≫ (zp F hV).inv ≫ α.app (op V)
       naturality := fun {W1 W2} i ↦ by
        let V1 : Opens X := (oJ U) W1.unop; let V2 : Opens X := (oJ U) W2.unop
        have hV1 : V1 ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
        have hV2 : V2 ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
        have h21 : V2 ≤ V1 := U.isOpenEmbedding.functor.monotone i.unop.le
        have hnat := α.naturality (oL h21).op
        have hF : F.obj.map i ≫ F.obj.map (eH (zD W2.unop)).op = F.obj.map (eH (zD W1.unop)).op ≫
         F.obj.map (oL (zE hV1 hV2 h21)).op := by
         rw [← F.obj.map_comp, ← F.obj.map_comp]; rfl
        apply aX; intro a
        have h1 : F.obj.map (eH (zD W2.unop)).op (F.obj.map i a) =
         F.obj.map (oL (zE hV1 hV2 h21)).op (F.obj.map (eH (zD W1.unop)).op a) :=
         congr(($hF).hom a)
        have h2 := congr(($hnat).hom ((zp F hV1).inv (F.obj.map (eH (zD W1.unop)).op a)))
        have h3 : ((zj U).obj F).map (oL h21).op ((zp F hV1).inv
         (F.obj.map (eH (zD W1.unop)).op a)) =
         (zp F hV2).inv (F.obj.map (oL (zE hV1 hV2 h21)).op
          (F.obj.map (eH (zD W1.unop)).op a)) := by
         classical
         funext ⟨h⟩
         change (if h1 : V1 ≤ U then F.obj.map _ _ else 0) = _; rw [dif_pos hV1]; rfl
        exact (cA (fun z ↦ α.app (op V2) ((zp F hV2).inv z)) h1).trans
         ((cA (α.app (op V2)) h3.symm).trans h2) } }
 invFun β :=
  { app := fun V ↦
     open scoped Classical in
     if hV : V.unop ≤ U then (zp F hV).hom ≫ β.hom.app (op (zh U V.unop hV)) ≫
      G.obj.map (eH (zw hV).symm).op
     else 0
    naturality := fun {V W} i ↦ by
     classical
     by_cases hV : V.unop ≤ U
     · have hW : W.unop ≤ U := i.unop.le.trans hV; rw [dif_pos hW, dif_pos hV]; apply aX; intro s
       have d : (zp F hW).hom (((zj U).obj F).map i s) =
        F.obj.map (oL (zE hV hW i.unop.le)).op (s ⟨hV⟩) := by
        change (if h1 : V.unop ≤ U then F.obj.map _ (s ⟨h1⟩) else 0) = _; rw [dif_pos hV]
       have hβ := congr(($(β.hom.naturality (oL (zE hV hW i.unop.le)).op)).hom (s ⟨hV⟩))
       have hG : ∀ y, G.obj.map (eH (zw hW).symm).op
        (G.obj.map (oL (U.isOpenEmbedding.functor.monotone (zE hV hW i.unop.le))).op y) =
        G.obj.map i (G.obj.map (eH (zw hV).symm).op y) := fun y ↦ by
        have hc : G.obj.map (oL (U.isOpenEmbedding.functor.monotone (zE hV hW i.unop.le))).op ≫
         G.obj.map (eH (zw hW).symm).op =
         G.obj.map (eH (zw hV).symm).op ≫ G.obj.map i := by
         rw [← Functor.map_comp, ← Functor.map_comp]; rfl
        exact congr(($hc).hom y)
       change G.obj.map (eqToHom (zw hW).symm).op (β.hom.app (op (zh U W.unop hW))
        ((zp F hW).hom (((zj U).obj F).map i s))) =
        G.obj.map i (G.obj.map (eqToHom (zw hV).symm).op (β.hom.app (op (zh U V.unop hV)) (s ⟨hV⟩)))
       rw [d]; exact (cA (G.obj.map (eH (zw hW).symm).op) hβ).trans (hG _)
     · rw [dif_neg hV, zCp]; split_ifs with hW
       · apply aX; intro s; have hs : s = 0 := fX fun ⟨h⟩ ↦ absurd h hV; rw [hs, mZ, mZ]
       · rw [cZr] }
 left_inv α := by
  classical
  refine nX (fX fun V ↦ ?_)
  dsimp only; split_ifs with hV
  · have b : (oJ U) (zh U V.unop hV) = V.unop := zw hV
    have c : (oJ U) (zh U V.unop hV) ≤ U := b.symm ▸ hV; apply aX; intro s
    have hnat := congr(($(α.naturality (eH b.symm).op)).hom ((zp F c).inv
     (F.obj.map (eH (zD (zh U V.unop hV))).op (s ⟨hV⟩))))
    have e : ((zj U).obj F).map (eH b.symm).op ((zp F c).inv
     (F.obj.map (eH (zD (zh U V.unop hV))).op (s ⟨hV⟩))) = s := by
     funext ⟨h⟩
     change (if h1 : _ ≤ U then F.obj.map _ (F.obj.map _ (s ⟨hV⟩)) else 0) = s ⟨h⟩; rw [dif_pos c]
     have hc : F.obj.map (eH (zD (zh U V.unop hV))).op ≫
      F.obj.map (oL (zE c h (leOfHom (eH b.symm)))).op = 𝟙 _ := by
      rw [← F.obj.map_comp]; exact F.obj.map_id _
     exact congr(($hc).hom (s ⟨hV⟩))
    exact hnat.symm.trans (cA (α.app V) e)
  · apply aX; intro s; have hs : s = 0 := fX fun ⟨h⟩ ↦ absurd h hV; rw [hs, mZ, mZ]
 right_inv β := by
  classical
  refine InducedCategory.hom_ext (nX (fX fun W ↦ ?_))
  let V : Opens X := (oJ U) W.unop; have hV : V ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
  apply aX; intro a; dsimp only [NatTrans.comp_app, AddCommGrpCat.hom_comp, Function.comp_apply]
  rw [dif_pos hV]; have hβ := congr(($(β.hom.naturality (eH (zD W.unop)).op)).hom a)
  have hG : ∀ y, G.obj.map (eH (zw hV).symm).op
   ((U.sheafRestrict.obj G).obj.map (eH (zD W.unop)).op y) = y := fun y ↦ by
   have hc : G.obj.map (oL (U.isOpenEmbedding.functor.monotone (leOfHom (eH (zD W.unop))))).op ≫
    G.obj.map (eH (zw hV).symm).op = 𝟙 _ := by
    rw [← Functor.map_comp]; exact G.obj.map_id _
   exact congr(($hc).hom y)
  exact (cA (G.obj.map (eH (zw hV).symm).op) hβ).trans (hG _)
private def zT {X : TopCat.{u}} (U : Opens X) : zg U ⊣ U.sheafRestrict (C := AddCommGrpCat.{u}) :=
 Adjunction.mkOfHomEquiv
  { homEquiv := fun F G ↦ ((sA (grothendieckTopology X) AddCommGrpCat.{u}).homEquiv
     ((zj U).obj F) G).trans (zQ U F G)
    homEquiv_naturality_left_symm := fun {F1 F2 G} f g ↦ by
     classical
     let sh := sA (grothendieckTopology X) AddCommGrpCat.{u}
     have harg : (zQ U F1 G).symm (f ≫ g) =
      (zj U).map f ≫ (zQ U F2 G).symm g := by
      refine nX (fX fun V ↦ ?_)
      change (if hV : V.unop ≤ U then _ else 0) =
       ((zj U).map f).app V ≫ (if hV : V.unop ≤ U then _ else 0)
      split_ifs with hV
      · rfl
      · rw [cZr]
     exact (cA (sh.homEquiv ((zj U).obj F1) G).symm harg).trans
      (sh.homEquiv_naturality_left_symm ((zj U).map f) ((zQ U F2 G).symm g))
    homEquiv_naturality_right := fun {F G1 G2} f g ↦ by
     let sh := sA (grothendieckTopology X) AddCommGrpCat.{u}
     have hr : sh.homEquiv ((zj U).obj F) G2 (f ≫ g) =
      sh.homEquiv ((zj U).obj F) G1 f ≫ (tP _ _).map g :=
      sh.homEquiv_naturality_right f g
     change zQ U F G2 (sh.homEquiv _ G2 (f ≫ g)) = _; rw [hr]; rfl }
private def zx {X : TopCat.{u}} (U : Opens X) (F : zc (tO U)) {x : X} (hx : x ∈ U) :
 ((zg U).obj F).presheaf.stalk x ≅ F.presheaf.stalk ⟨x, hx⟩ := by
 classical
 let P := (zj U).obj F
 let e1 : P.stalk x ≅ ((zg U).obj F).presheaf.stalk x :=
  zr P x
 let l : P.stalk x ⟶ F.presheaf.stalk ⟨x, hx⟩ :=
  colimit.desc ((oIn x).op ⋙ P)
   { pt := F.presheaf.stalk ⟨x, hx⟩
     ι :=
      { app := fun V ↦ P.map (oL (iL : V.unop.1 ⊓ U ≤ V.unop.1)).op ≫
         (zp F (iR : V.unop.1 ⊓ U ≤ U)).hom ≫
         F.presheaf.germ (zh U (V.unop.1 ⊓ U) iR) ⟨x, hx⟩ ⟨V.unop.2, hx⟩
        naturality := fun {V1 V2} i ↦ by
         dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
          Functor.const_obj_map, Category.comp_id]
         have c : V2.unop.1 ⊓ U ≤ V1.unop.1 ⊓ U := inf_le_inf_right U i.unop.le
         have m : P.map ((oIn x).op.map i) ≫ P.map (oL (iL : V2.unop.1 ⊓ U ≤ V2.unop.1)).op =
          P.map (oL (iL : V1.unop.1 ⊓ U ≤ V1.unop.1)).op ≫ P.map (oL c).op :=
          (P.map_comp _ _).symm.trans (P.map_comp
           (oL (iL : V1.unop.1 ⊓ U ≤ V1.unop.1)).op (oL c).op)
         have hmid : P.map (oL c).op ≫ (zp F (iR : V2.unop.1 ⊓ U ≤ U)).hom =
          (zp F (iR : V1.unop.1 ⊓ U ≤ U)).hom ≫ F.obj.map (oL (zE iR iR c)).op := by
          apply aX; intro s; exact dif_pos (iR : V1.unop.1 ⊓ U ≤ U)
         have n : P.map (oL c).op ≫ ((zp F (iR : V2.unop.1 ⊓ U ≤ U)).hom ≫
          F.presheaf.germ (zh U (V2.unop.1 ⊓ U) iR) ⟨x, hx⟩ ⟨V2.unop.2, hx⟩) =
          (zp F (iR : V1.unop.1 ⊓ U ≤ U)).hom ≫ F.presheaf.germ (zh U (V1.unop.1 ⊓ U) iR)
           ⟨x, hx⟩ ⟨V1.unop.2, hx⟩ :=
          (cAs _ _ _).symm.trans ((cA (· ≫ _) hmid).trans
           ((cAs _ _ _).trans (cA (_ ≫ ·) (TopCat.Presheaf.germ_res' F.presheaf (oL (zE iR iR c)).op
            ⟨x, hx⟩ ⟨V2.unop.2, hx⟩))))
         exact (cAs _ _ _).symm.trans ((cA (· ≫ _) m).trans ((cAs _ _ _).trans (cA (_ ≫ ·) n))) } }
 let xU : tO U := ⟨x, hx⟩
 let b : F.presheaf.stalk xU ⟶ P.stalk x :=
  colimit.desc ((inclusion (X := tO U) xU).op ⋙ F.presheaf)
   { pt := P.stalk x
     ι :=
      { app := fun W ↦ let V : Opens X := (oJ U) W.unop.1
         have hV : V ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
         F.obj.map (eH (zD W.unop.1)).op ≫ (zp F hV).inv ≫ P.germ V x ⟨⟨x, hx⟩, W.unop.2, rfl⟩
        naturality := fun {W1 W2} i ↦ by
         dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
          Functor.const_obj_map, Category.comp_id]
         let V1 : Opens X := (oJ U) W1.unop.1; let V2 : Opens X := (oJ U) W2.unop.1
         have e : V1 ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
         have j : V2 ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
         have d : V2 ≤ V1 := U.isOpenEmbedding.functor.monotone i.unop.le
         have hF : F.presheaf.map ((inclusion (X := tO U) xU).op.map i) ≫
          F.obj.map (eH (zD W2.unop.1)).op =
          F.obj.map (eH (zD W1.unop.1)).op ≫ F.obj.map (oL (zE e j d)).op :=
          (F.obj.map_comp _ _).symm.trans (F.obj.map_comp (eH (zD W1.unop.1)).op (oL (zE e j d)).op)
         have hmid : (zp F e).inv ≫ P.map (oL d).op = F.obj.map (oL (zE e j d)).op ≫
          (zp F j).inv := by
          apply aX; intro a; funext ⟨_⟩
          exact dif_pos e
         have q : P.map (oL d).op ≫ P.germ V2 x ⟨⟨x, hx⟩, W2.unop.2, rfl⟩ =
          P.germ V1 x ⟨⟨x, hx⟩, W1.unop.2, rfl⟩ :=
          TopCat.Presheaf.germ_res' P (oL d).op x ⟨⟨x, hx⟩, W2.unop.2, rfl⟩
         exact (cAs _ _ _).symm.trans ((cA (· ≫ _) hF).trans ((cAs _ _ _).trans (cA (_ ≫ ·)
          ((cAs _ _ _).symm.trans ((cA (· ≫ _) hmid.symm).trans
           ((cAs _ _ _).trans (cA (_ ≫ ·) q))))))) } }
 refine e1.symm.trans { hom := l, inv := b, hom_inv_id := ?_, inv_hom_id := ?_ }
 · apply xS
   intro V hxV; simp only [Category.comp_id]
   have h1 : P.germ V x hxV ≫ l = P.map (oL (iL : V ⊓ U ≤ V)).op ≫ (zp F (iR : V ⊓ U ≤ U)).hom ≫
    F.presheaf.germ (zh U (V ⊓ U) iR) xU ⟨hxV, hx⟩ :=
    colimit.ι_desc (F := (oIn x).op ⋙ (zj U).obj F) _ (op (⟨V, hxV⟩ : OpenNhds x))
   let W0 : Opens (tO U) := zh U (V ⊓ U) iR; have f : (oJ U) W0 = V ⊓ U := zw iR
   have k : (oJ U) W0 ≤ U := f.symm ▸ (iR : V ⊓ U ≤ U)
   have h2 : F.presheaf.germ W0 xU ⟨hxV, hx⟩ ≫ b = F.obj.map (eH (zD W0)).op ≫ (zp F k).inv ≫
    P.germ ((oJ U) W0) x ⟨xU, ⟨hxV, hx⟩, rfl⟩ :=
    colimit.ι_desc (F := (inclusion (X := tO U) xU).op ⋙ F.obj) _
     (op (⟨W0, ⟨hxV, hx⟩⟩ : OpenNhds (X := tO U) xU))
   have p : (zp F (iR : V ⊓ U ≤ U)).hom ≫ F.obj.map (eH (zD W0)).op ≫
    (zp F k).inv ≫ P.map (eH f.symm).op = 𝟙 _ := by
    apply aX; intro s; funext ⟨h⟩
    have hc : F.obj.map (eH (zD W0)).op ≫ F.obj.map (oL (zE k h (leOfHom (eH f.symm)))).op = 𝟙 _ :=
     (F.obj.map_comp _ _).symm.trans (F.obj.map_id _)
    exact (dif_pos k).trans (congr(($hc).hom (s ⟨iR⟩)))
   have hg : P.germ ((oJ U) W0) x ⟨xU, ⟨hxV, hx⟩, rfl⟩ =
    P.map (eH f.symm).op ≫ P.germ (V ⊓ U) x ⟨hxV, hx⟩ :=
    (TopCat.Presheaf.germ_res' P (eH f.symm).op x ⟨hxV, hx⟩).symm
   rw [← cAs, h1, cAs, cAs, h2, hg, reassoc_of% p]
   exact TopCat.Presheaf.germ_res' P (oL (iL : V ⊓ U ≤ V)).op x (show x ∈ V ⊓ U from ⟨hxV, hx⟩)
 · apply xS
   intro W hxW; simp only [Category.comp_id]
   let V : Opens X := (oJ U) W; have hV : V ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
   have h1 : F.presheaf.germ W xU hxW ≫ b = F.obj.map (eH (zD W)).op ≫ (zp F hV).inv ≫
    P.germ V x ⟨xU, hxW, rfl⟩ :=
    colimit.ι_desc (F := (inclusion (X := tO U) xU).op ⋙ F.obj) _
     (op (⟨W, hxW⟩ : OpenNhds (X := tO U) xU))
   have h2 : P.germ V x ⟨xU, hxW, rfl⟩ ≫ l = P.map (oL (iL : V ⊓ U ≤ V)).op ≫
    (zp F (iR : V ⊓ U ≤ U)).hom ≫
    F.presheaf.germ (zh U (V ⊓ U) iR) xU ⟨⟨xU, hxW, rfl⟩, hx⟩ :=
    colimit.ι_desc (F := (oIn x).op ⋙ (zj U).obj F) _ (op (⟨V, ⟨xU, hxW, rfl⟩⟩ : OpenNhds x))
   rw [← cAs, h1, cAs, cAs, h2]
   have hmid : (zp F hV).inv ≫ P.map (oL (iL : V ⊓ U ≤ V)).op ≫ (zp F (iR : V ⊓ U ≤ U)).hom =
    F.obj.map (oL (zE hV iR iL)).op := by
    apply aX; intro a; exact dif_pos hV
   have o : (zp F hV).inv ≫ (P.map (oL (iL : V ⊓ U ≤ V)).op ≫
    ((zp F (iR : V ⊓ U ≤ U)).hom ≫ F.presheaf.germ (zh U (V ⊓ U) iR) xU ⟨⟨xU, hxW, rfl⟩, hx⟩)) =
    F.obj.map (oL (zE hV iR iL)).op ≫ F.presheaf.germ (zh U (V ⊓ U) iR) xU ⟨⟨xU, hxW, rfl⟩, hx⟩ :=
    (cA (_ ≫ ·) (cAs _ _ _).symm).trans ((cAs _ _ _).symm.trans (cA (· ≫ _) hmid))
   have g : zh U (V ⊓ U) iR ≤ W := fun y hy ↦ by
    obtain ⟨z, hz, t⟩ := hy.1; exact (sE t : z = y) ▸ hz
   have r : F.obj.map (eH (zD W)).op ≫ F.obj.map (oL (zE hV iR iL)).op = F.obj.map (oL g).op :=
    (F.obj.map_comp _ _).symm
   rw [o, reassoc_of% r]
   exact TopCat.Presheaf.germ_res' F.presheaf (oL g).op xU ⟨⟨xU, hxW, rfl⟩, hx⟩
private lemma vx {X : TopCat.{u}} (U : Opens X)
 (F : zc (tO U)) {x : X} (hx : x ∈ U) (V : Opens X) (a : x ∈ V) :
 ((zj U).obj F).germ V x a ≫ ((zr ((zj U).obj F) x).hom ≫ (zx U F hx).hom) =
  ((zj U).obj F).map (oL (iL : V ⊓ U ≤ V)).op ≫ (zp F (iR : V ⊓ U ≤ U)).hom ≫
   F.presheaf.germ (zh U (V ⊓ U) iR) ⟨x, hx⟩ ⟨a, hx⟩ := by
 let P := (zj U).obj F
 have b : (zr P x).hom ≫ (zx U F hx).hom = (zr P x).hom ≫ (zr P x).inv ≫ _ := rfl
 exact (cA (P.germ V x a ≫ ·) (b.trans ((zr P x).hom_inv_id_assoc _))).trans
  (cZd (F := (oIn x).op ⋙ P) _ (op (⟨V, a⟩ : OpenNhds x)))
private lemma vy {X : TopCat.{u}} (U : Opens X)
 (F : zc (tO U)) {x : X} (hx : x ∈ U) (W : Opens (tO U))
 (a : (⟨x, hx⟩ : tO U) ∈ W) :
 F.presheaf.germ W ⟨x, hx⟩ a ≫ (zx U F hx).inv = F.obj.map (eH (zD W)).op ≫
  (zp F (by rintro _ ⟨y, _, rfl⟩; exact y.2 : (oJ U) W ≤ U)).inv ≫
  ((zj U).obj F).germ ((oJ U) W) x ⟨⟨x, hx⟩, a, rfl⟩ ≫
  (zr ((zj U).obj F) x).hom := by
 let xU : tO U := ⟨x, hx⟩; let V : Opens X := (oJ U) W
 have hV : V ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
 dsimp only [zx, Iso.trans_inv, Iso.symm_inv]
 refine (cAs _ _ _).symm.trans ((cA (· ≫ _) (cZd (F := (inclusion (X := tO U) xU).op ⋙ F.obj) _
  (op (⟨W, a⟩ : OpenNhds (X := tO U) xU)))).trans ?_)
 exact (cAs _ _ _).trans (cA (_ ≫ ·) (cAs _ _ _))
private lemma z5 {X : TopCat.{u}} (U : Opens X) (F : zc (tO U)) {x : X} (hx : x ∉ U) :
 IsZero (((zg U).obj F).presheaf.stalk x) := by
 let P := (zj U).obj F; have hP : IsZero (P.stalk x) := by
  rw [aZ]; refine sI fun a b ↦ ?_
  obtain ⟨V1, f, s1, rfl⟩ := xG P a; obtain ⟨V2, c, s2, rfl⟩ := xG P b
  have d : s1 = 0 := fX fun ⟨h⟩ ↦ absurd (h f) hx
  have e : s2 = 0 := fX fun ⟨h⟩ ↦ absurd (h c) hx; rw [d, e, mZ, mZ]
 exact hP.of_iso (zr P x).symm
private lemma yB {X : TopCat.{u}} (U : Opens X) {A B : zc (tO U)} (φ : A ⟶ B) {x : X} (hx : x ∈ U) :
 (sF x).map ((zg U).map φ).hom ≫ (zx U B hx).hom =
 (zx U A hx).hom ≫ (sF (⟨x, hx⟩ : tO U)).map φ.hom := by
 let PA := (zj U).obj A; let PB := (zj U).obj B; apply (cEp (zr PA x).hom).mp
 apply xS; intro V hxV
 have c : PA.germ V x hxV ≫ (zr PA x).hom ≫ (sF x).map ((zg U).map φ).hom =
  ((zj U).map φ).app (op V) ≫ PB.germ V x hxV ≫ (zr PB x).hom := by
  have h1 : PA.germ V x hxV ≫ (zr PA x).hom = (tS (grothendieckTopology X) PA).app (op V) ≫
   (((zg U).obj A).presheaf.germ V x hxV) :=
   (cA (PA.germ V x hxV ≫ ·) (yb PA x)).trans (TopCat.Presheaf.stalkFunctor_map_germ V x hxV
    (tS (grothendieckTopology X) PA))
  have h2 : PB.germ V x hxV ≫ (zr PB x).hom = (tS (grothendieckTopology X) PB).app (op V) ≫
   (((zg U).obj B).presheaf.germ V x hxV) :=
   (cA (PB.germ V x hxV ≫ ·) (yb PB x)).trans (TopCat.Presheaf.stalkFunctor_map_germ V x hxV
    (tS (grothendieckTopology X) PB))
  have h3 : ((zg U).obj A).presheaf.germ V x hxV ≫ (sF x).map ((zg U).map φ).hom =
   ((zg U).map φ).hom.app (op V) ≫ ((zg U).obj B).presheaf.germ V x hxV :=
   TopCat.Presheaf.stalkFunctor_map_germ V x hxV ((zg U).map φ).hom
  have hnat : (tS (grothendieckTopology X) PA).app (op V) ≫ ((zg U).map φ).hom.app (op V) =
   ((zj U).map φ).app (op V) ≫ (tS (grothendieckTopology X) PB).app (op V) :=
   cA (fun η ↦ η.app (op V)) (toSheafify_naturality (grothendieckTopology X) ((zj U).map φ)).symm
  exact (cAs _ _ _).symm.trans ((cA (· ≫ _) h1).trans ((cAs _ _ _).trans ((cA (_ ≫ ·) h3).trans
   ((cAs _ _ _).symm.trans ((cA (· ≫ _) hnat).trans ((cAs _ _ _).trans (cA (_ ≫ ·) h2.symm)))))))
 have a : PA.germ V x hxV ≫ ((zr PA x).hom ≫ ((sF x).map ((zg U).map φ).hom ≫ (zx U B hx).hom)) =
  ((zj U).map φ).app (op V) ≫ (PB.germ V x hxV ≫ ((zr PB x).hom ≫ (zx U B hx).hom)) :=
  (cA (PA.germ V x hxV ≫ ·) (cAs _ _ _).symm).trans ((cAs _ _ _).symm.trans ((cA (· ≫ _) c).trans
   ((cAs _ _ _).trans (cA (_ ≫ ·) (cAs _ _ _)))))
 refine (cAs _ _ _).trans (a.trans ?_)
 have d := cA (((zj U).map φ).app (op V) ≫ ·) (vx U B hx V hxV)
 let sφ := (sF (⟨x, hx⟩ : tO U)).map φ.hom
 have e : PA.germ V x hxV ≫ ((zr PA x).hom ≫ ((zx U A hx).hom ≫ sφ)) =
  (PA.map (oL (iL : V ⊓ U ≤ V)).op ≫ (zp A (iR : V ⊓ U ≤ U)).hom ≫
   A.presheaf.germ (zh U (V ⊓ U) iR) ⟨x, hx⟩ ⟨hxV, hx⟩) ≫ sφ :=
  (cA (PA.germ V x hxV ≫ ·) (cAs _ _ _).symm).trans ((cAs _ _ _).symm.trans
   (cA (· ≫ sφ) (vx U A hx V hxV)))
 have f : A.presheaf.germ (zh U (V ⊓ U) iR) ⟨x, hx⟩ ⟨hxV, hx⟩ ≫ sφ =
  φ.hom.app (op (zh U (V ⊓ U) iR)) ≫ B.presheaf.germ (zh U (V ⊓ U) iR) ⟨x, hx⟩ ⟨hxV, hx⟩ :=
  TopCat.Presheaf.stalkFunctor_map_germ (zh U (V ⊓ U) iR) (⟨x, hx⟩ : tO U) ⟨hxV, hx⟩ φ.hom
 have hnat := ((zj U).map φ).naturality (oL (iL : V ⊓ U ≤ V)).op
 have g : ((zj U).map φ).app (op (V ⊓ U)) ≫ (zp B (iR : V ⊓ U ≤ U)).hom =
  (zp A (iR : V ⊓ U ≤ U)).hom ≫ φ.hom.app (op (zh U (V ⊓ U) iR)) := rfl
 have b : ((zj U).map φ).app (op V) ≫ (PB.map (oL (iL : V ⊓ U ≤ V)).op ≫
  ((zp B (iR : V ⊓ U ≤ U)).hom ≫ B.presheaf.germ (zh U (V ⊓ U) iR) ⟨x, hx⟩ ⟨hxV, hx⟩)) =
  (PA.map (oL (iL : V ⊓ U ≤ V)).op ≫ ((zp A (iR : V ⊓ U ≤ U)).hom ≫
   A.presheaf.germ (zh U (V ⊓ U) iR) ⟨x, hx⟩ ⟨hxV, hx⟩)) ≫ sφ :=
  (cAs _ _ _).symm.trans ((cA (· ≫ _) hnat.symm).trans ((cAs _ _ _).trans ((cA (_ ≫ ·)
   ((cAs _ _ _).symm.trans ((cA (· ≫ _) g).trans ((cAs _ _ _).trans ((cA (_ ≫ ·) f.symm).trans
    (cAs _ _ _).symm))))).trans (cAs _ _ _).symm)))
 exact d.trans (b.trans e.symm)
private instance wJ {X : TopCat.{u}} (U : Opens X) : (zg U).IsLeftAdjoint := (zT U).isLeftAdjoint
private instance vS {X : TopCat.{u}} (U : Opens X) : (zg U).Additive :=
 have _ := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts (zg U)
 Functor.additive_of_preservesBinaryBiproducts (zg U)
private def zl {X : TopCat.{u}} (U : Opens X) : zc X ⥤ zc (tO U) := U.sheafRestrict
private lemma yz {X : TopCat.{u}} (U : Opens X) :
 PreservesFiniteLimits (zg U) := by
 have d : ∀ S : ShortComplex (zc (tO U)),
  S.ShortExact → (S.map (zg U)).ShortExact := by
  intro S hS; have e : (S.map (zg U)).Exact := by
   rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]; intro x; by_cases hx : x ∈ U
   · let xU : tO U := ⟨x, hx⟩
     let b : S.map (zg U ⋙ TopCat.Sheaf.forget _ _ ⋙
      sF x) ≅
      S.map (TopCat.Sheaf.forget _ _ ⋙ sF xU) :=
      ShortComplex.isoMk (zx U S.X₁ hx) (zx U S.X₂ hx) (zx U S.X₃ hx)
       (by dsimp; exact (yB U S.f hx).symm)
       (by dsimp; exact (yB U S.g hx).symm)
     exact ShortComplex.exact_of_iso b.symm
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS.exact xU)
   · exact ShortComplex.exact_of_isZero_X₂ _ (z5 U S.X₂ hx)
  have a : Mono ((zg U).map S.f) := by
   rw [qd]; intro x; by_cases hx : x ∈ U
   · have _ : Mono S.f := hS.mono_f; let xU : tO U := ⟨x, hx⟩
     have _ : Mono ((sF xU).map S.f.hom) := Functor.map_mono (sFg (tO U) ⋙ sF xU) S.f
     have i : Mono (zx U S.X₁ hx).hom := IsIso.mono_of_iso (zx U S.X₁ hx).hom
     have c : Mono ((sF xU).map S.f.hom) := inferInstance
     have j : Mono ((sF x).map
      ((zg U).map S.f).hom ≫ (zx U S.X₂ hx).hom) := by
      rw [yB U S.f hx]
      exact ⟨fun u v h ↦ i.right_cancellation u v (c.right_cancellation _ _
       ((cAs _ _ _).trans (h.trans (cAs _ _ _).symm)))⟩
     exact ⟨fun g1 g2 hg ↦ j.right_cancellation g1 g2 ((cAs _ _ _).symm.trans
      ((cA (· ≫ _) hg).trans (cAs _ _ _)))⟩
   · have hz := z5 U S.X₁ hx; exact ⟨fun g1 g2 _ ↦ hz.eq_of_tgt g1 g2⟩
  have _ : Epi S.g := hS.epi_g
  exact { exact := e, mono_f := a, epi_g := Functor.map_epi (zg U) S.g }
 have k : (zg U).PreservesHomology := ((zg U).exact_tfae.out 0 2).mp d
 exact (zg U).preservesFiniteLimits_of_preservesHomology
private def zd {X : TopCat.{u}} (U : Opens X) (F : zc X) : (zg U).obj (U.sheafRestrict.obj F) ⟶ F :=
 (zT U).counit.app F
private lemma y2 {X : TopCat.{u}} (U : Opens X) (F : zc X)
 {V : Opens X} (hV : V ≤ U) {x : X} (hxV : x ∈ V) :
 ((zj U).obj (U.sheafRestrict.obj F)).germ V x hxV ≫ (zr _ x).hom ≫ (sF x).map (zd U F).hom =
 (zp (U.sheafRestrict.obj F) hV).hom ≫
  F.obj.map (eH (zw hV).symm).op ≫ F.presheaf.germ V x hxV := by
 classical
 let P := (zj U).obj (U.sheafRestrict.obj F)
 have h1 : P.germ V x hxV ≫ (zr P x).hom = (tS (grothendieckTopology X) P).app (op V) ≫
  ((zg U).obj (U.sheafRestrict.obj F)).presheaf.germ V x hxV :=
  (cA (P.germ V x hxV ≫ ·) (yb P x)).trans (TopCat.Presheaf.stalkFunctor_map_germ V x hxV
   (tS (grothendieckTopology X) P))
 have h2 : ((zg U).obj (U.sheafRestrict.obj F)).presheaf.germ V x hxV ≫ (sF x).map (zd U F).hom =
  (zd U F).hom.app (op V) ≫ F.presheaf.germ V x hxV :=
  TopCat.Presheaf.stalkFunctor_map_germ V x hxV (zd U F).hom
 refine (cAs _ _ _).symm.trans ((cA (· ≫ _) h1).trans ((cAs _ _ _).trans ((cA (_ ≫ ·) h2).trans
  ((cAs _ _ _).symm.trans ?_))))
 let FU : zc (tO U) := (zl U).obj F
 have a : (tS _ P).app (op V) ≫ (zd U F).hom.app (op V) =
  ((zQ U FU F).symm (𝟙 FU)).app (op V) := by
  have hc : (zT U).homEquiv FU F (zd U F) = 𝟙 FU := (zT U).right_triangle_components F
  have b : (sA (grothendieckTopology X) AddCommGrpCat.{u}).homEquiv P F (zd U F) =
   (zQ U FU F).symm (𝟙 FU) :=
   ((Equiv.eq_symm_apply (zQ U FU F)).mpr hc)
  exact cA (fun η ↦ η.app (op V)) b
 have c : ((zQ U FU F).symm (𝟙 FU)).app (op V) =
  (zp FU hV).hom ≫ F.obj.map (eH (zw hV).symm).op := by
  dsimp only [zQ, Equiv.coe_fn_symm_mk]; exact (dif_pos hV).trans (cA (_ ≫ ·) (iCp _))
 exact (cA (· ≫ F.presheaf.germ V x hxV) (a.trans c)).trans (cAs _ _ _)
private lemma yp {X : TopCat.{u}} (U : Opens X) (F : zc X) :
 Mono (zd U F) := by
 rw [qd]; intro x; by_cases hx : x ∈ U
 · rw [aM]; intro a b hab; have m : (sF x).map (zd U F).hom (a - b) = 0 := by rw [sSB, hab, sLf]
   let FU : zc (tO U) := (zl U).obj F
   let eR : FU.presheaf.stalk ⟨x, hx⟩ ⟶ F.presheaf.stalk x :=
    (zx U FU hx).inv ≫ (sF x).map (zd U F).hom
   have i : ∀ (W' : Opens (tO U)) (c : ⟨x, hx⟩ ∈ W'), FU.presheaf.germ W' ⟨x, hx⟩ c ≫ eR =
    F.presheaf.germ ((oJ U) W') x ⟨⟨x, hx⟩, c, rfl⟩ := by
    intro W' c; let V : Opens X := (oJ U) W'; have hV : V ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
    let xU : tO U := ⟨x, hx⟩; have hxV : x ∈ V := ⟨⟨x, hx⟩, c, rfl⟩; have r := y2 U F hV hxV
    have j : (zp FU hV).inv ≫ (((zj U).obj FU).germ V x hxV ≫
     ((zr ((zj U).obj FU) x).hom ≫ (sF x).map (zd U F).hom)) =
     F.obj.map (eH (zw hV).symm).op ≫ F.presheaf.germ V x hxV :=
     (cA ((zp FU hV).inv ≫ ·) r).trans ((zp FU hV).inv_hom_id_assoc _)
    refine (cAs _ _ _).symm.trans ((cA (· ≫ _) (vy U FU hx W' c)).trans ?_)
    refine (cAs _ _ _).trans ((cA (_ ≫ ·) ((cAs _ _ _).trans (cA (_ ≫ ·) (cAs _ _ _)))).trans ?_)
    have s : F.obj.map (eH (zw hV).symm).op ≫ F.presheaf.germ V x hxV =
     F.presheaf.germ ((oJ U) (zh U V hV)) x ⟨xU, hxV, rfl⟩ :=
     TopCat.Presheaf.germ_res' F.presheaf (eH (zw hV).symm).op x hxV
    have v : FU.obj.map (eH (zD W')).op ≫ F.presheaf.germ ((oJ U) (zh U V hV)) x ⟨xU, hxV, rfl⟩ =
     F.presheaf.germ V x hxV :=
     TopCat.Presheaf.germ_res' F.presheaf (oL (U.isOpenEmbedding.functor.monotone
      (leOfHom (eH (zD W'))))).op x ⟨xU, hxV, rfl⟩
    exact (cA (_ ≫ ·) (j.trans s)).trans v
   have e : Function.Injective eR := by
    intro u1 u2 hu; have n : eR (u1 - u2) = 0 := by rw [sSB, hu, sLf]
    rw [← sZ]; obtain ⟨W', c, t, ht⟩ := xG FU.obj (u1 - u2); rw [← ht] at n ⊢
    rw [show eR (FU.presheaf.germ W' ⟨x, hx⟩ c t) =
     F.presheaf.germ ((oJ U) W') x ⟨⟨x, hx⟩, c, rfl⟩ t from
     congr(($(i W' c)).hom t)] at n
    have f : x ∈ (oJ U) W' := ⟨⟨x, hx⟩, c, rfl⟩
    obtain ⟨V0, o, i1, _, p⟩ := gEq F.obj x f f t 0 (by rwa [mZ])
    rw [mZ] at p; have h : V0 ≤ U := i1.le.trans (by rintro _ ⟨y, _, rfl⟩; exact y.2)
    have d : zh U V0 h ≤ W' := fun y hy ↦ by
     obtain ⟨z, hz, q⟩ := i1.le hy; exact (sE q : z = y) ▸ hz
    have k : FU.obj.map (oL d).op t = 0 := by
     have l : FU.obj.map (oL d).op = F.obj.map i1.op ≫ F.obj.map (eH (zw h)).op :=
      F.obj.map_comp i1.op (eH (zw h)).op
     exact (cA (fun g ↦ g.hom t) l).trans ((cA (F.obj.map (eH (zw h)).op).hom p).trans (mZ _))
    rw [← gR FU.obj (homOfLE d) ⟨x, hx⟩ o t, k, mZ]
   rw [← sZ]; apply (aM (zx U FU hx).hom).mp (IsIso.mono_of_iso _)
   refine e ?_
   change eR ((zx U FU hx).hom (a - b)) = eR ((zx U FU hx).hom 0)
   rw [mZ (zx U FU hx).hom.hom, mZ eR.hom]
   change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (zd U F).hom
    (((zx U (U.sheafRestrict.obj F) hx).hom ≫ (zx U (U.sheafRestrict.obj F) hx).inv) (a - b)) = 0
   rw [iHi]; exact m
 · have hz := z5 U (U.sheafRestrict.obj F) hx; exact ⟨fun g1 g2 _ ↦ hz.eq_of_tgt g1 g2⟩
private lemma vw {X : TopCat.{u}} (U : Opens X) (F : zc X) {x : X} (hx : x ∈ U) :
 IsIso ((sF x).map (zd U F).hom) := by
 have _ := yp U F; have _ : Mono ((sF x).map (zd U F).hom) := (qd (zd U F)).mp inferInstance x
 have _ : Epi ((sF x).map
  (zd U F).hom) := by
  rw [aE]; intro a; obtain ⟨V, b, s, rfl⟩ := xG F.obj a; let W := zh U (V ⊓ U) iR
  have hW : (oJ U) W = V ⊓ U := zw iR
  let s' : (U.sheafRestrict.obj F).obj.obj (op W) :=
   F.obj.map (oL (hW.le.trans iL)).op s
  let P := (zj U).obj (U.sheafRestrict.obj F)
  let sP : P.obj (op (V ⊓ U)) :=
   (zp (U.sheafRestrict.obj F) (iR : V ⊓ U ≤ U)).inv s'
  refine ⟨(zr P x).hom (P.germ (V ⊓ U) x ⟨b, hx⟩ sP), ?_⟩
  have c := congr(($(y2 U F (iR : V ⊓ U ≤ U) ⟨b, hx⟩)).hom sP)
  change _ = F.presheaf.germ (V ⊓ U) x ⟨b, hx⟩ (F.obj.map (eqToHom hW.symm).op s') at c
  have d : F.obj.map (eH hW.symm).op s' =
   F.obj.map (oL (iL : V ⊓ U ≤ V)).op s := by
   change (F.obj.map (homOfLE (hW.le.trans iL)).op ≫ F.obj.map (eqToHom hW.symm).op) s = _
   rw [← Functor.map_comp]; rfl
  exact c.trans ((cA (F.presheaf.germ (V ⊓ U) x ⟨b, hx⟩) d).trans
   (gR F.presheaf (oL (iL : V ⊓ U ≤ V)) x ⟨b, hx⟩ s))
 exact iMe _
private lemma wh {X : TopCat.{u}} (U : Opens X) (F : zc X)
 (a : ∀ x : X, x ∉ U → IsZero (F.presheaf.stalk x)) :
 IsIso (zd U F) := by
 refine (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (zd U F)).mpr fun x ↦ ?_
 by_cases hx : x ∈ U
 · exact vw U F hx
 · exact iZo _ (z5 U _ hx).isoZero (a x hx).isoZero
private def zq {X : TopCat.{u}} (U : Opens X) (F : zc X) : zc X := cokernel (zd U F)
private def zN {X : TopCat.{u}} (U : Opens X) (F : zc X) : ShortComplex (zc X) :=
 sMk (zd U F) (cP (zd U F)) (cC _)
private lemma qq {X : TopCat.{u}} (U : Opens X) (F : zc X) : (zN U F).ShortExact :=
 { exact := xCk (zd U F)
   mono_f := yp U F
   epi_g := inferInstanceAs (Epi (cokernel.π (zd U F))) }
private lemma qP {X : TopCat.{u}} (U : Opens X) (F : zc X)
 {x : X} (hx : x ∈ U) : IsZero ((zq U F).presheaf.stalk x) := by
 have hS := (qq U F).map_of_exact (sFg X ⋙ sF x)
 have _ : IsIso ((sF x).map (zd U F).hom) := vw U F hx; rw [aZ]; refine sI fun a b ↦ ?_
 obtain ⟨u, rfl⟩ := (aE _).mp hS.epi_g a; obtain ⟨v, rfl⟩ := (aE _).mp hS.epi_g b
 obtain ⟨u0, rfl⟩ := (aE _).mp (inferInstance : Epi ((sF x).map (zd U F).hom)) u
 obtain ⟨v₀, rfl⟩ := (aE _).mp (inferInstance : Epi ((sF x).map (zd U F).hom)) v
 have d : ((sF x).map (zd U F).hom ≫ (sF x).map
  (cP (zd U F)).hom) = 0 := by
  let c := sFg X ⋙
   sF x
  change c.map (zd U F) ≫ c.map (cokernel.π (zd U F)) = 0; rw [← c.map_comp, cC, c.map_zero]
 exact (congr(($d).hom u0)).trans (congr(($d).hom v₀)).symm
private def za (X : TopCat.{u}) : zc X :=
 (constantSheaf (grothendieckTopology X) AddCommGrpCat.{u}).obj (aO (ULift.{u} ℤ))
private def zm {X : TopCat.{u}} (U : Opens X) : zc X := (zg U).obj (za (tO U))
private def zP (X : TopCat.{u}) : (za X).obj.obj (op ⊤) := (tS (grothendieckTopology X)
 ((Functor.const (Opens X)ᵒᵖ).obj (aO (ULift.{u} ℤ)))).app (op ⊤) ⟨1⟩
private def qa {X : TopCat.{u}} (F : zc X) : (za X ⟶ F) ≃+ F.obj.obj (op ⊤) :=
 let e : (za X ⟶ F) ≃ F.obj.obj (op ⊤) :=
  ((constantSheafAdj (grothendieckTopology X) AddCommGrpCat.{u}
   w7).homEquiv (aO (ULift.{u} ℤ)) F).trans
   (AddCommGrpCat.uliftZMultiplesAddEquiv (F.obj.obj (op ⊤))).toEquiv
 { toFun := e.toFun
   invFun := e.invFun
   left_inv := e.left_inv
   right_inv := e.right_inv
   map_add' := fun _ _ ↦ rfl }
private lemma qw {X : TopCat.{u}} (U : Opens X) : (oJ U) ⊤ = U :=
 Opens.ext (Set.ext fun z ↦ ⟨fun ⟨y, _, h⟩ ↦ h ▸ y.2, fun hz ↦ ⟨⟨z, hz⟩, trivial, rfl⟩⟩)
private def qV {X : TopCat.{u}} (U : Opens X) (G : zc (tO U)) (F : zc X) :
 ((zg U).obj G ⟶ F) ≃+ (G ⟶ (zl U).obj F) :=
 let e : ((zg U).obj G ⟶ F) ≃ (G ⟶ (zl U).obj F) :=
  (zT U).homEquiv G F
 { toFun := e.toFun
   invFun := e.invFun
   left_inv := e.left_inv
   right_inv := e.right_inv
   map_add' := fun f1 f2 ↦ by
    change (zQ U G F) (CategoryTheory.toSheafify _ _ ≫ (f1 + f2).hom) = _
    have hadd : tS (grothendieckTopology X) ((zj U).obj G) ≫ (f1 + f2).hom =
     (tS _ _ ≫ f1.hom) + (tS _ _ ≫ f2.hom) := Preadditive.comp_add _ _ _ _ _ _
    rw [hadd]; rfl }
private def zC {X : TopCat.{u}} (U : Opens X) (F : zc X) : (zm U ⟶ F) ≃+ F.obj.obj (op U) :=
 (qV U (za (tO U)) F).trans ((qa (X := tO U) ((zl U).obj F)).trans
  (F.obj.mapIso (eqToIso (qw U).symm).op).addCommGroupIsoToAddEquiv)
private lemma qG {X : TopCat.{u}} (U : Opens X) {F G : zc X}
 (α : zm U ⟶ F) (f : F ⟶ G) :
 zC U G (α ≫ f) = f.hom.app (op U) (zC U F α) := by
 have a : qV U (za (tO U)) G (α ≫ f) = qV U (za (tO U)) F α ≫ (zl U).map f :=
  (zT U).homEquiv_naturality_right α f
 change G.obj.map (eqToHom (qw U).symm).op ((qV U (za (TopCat.of U)) G (α ≫ f)).hom.app (op ⊤)
  (zP (TopCat.of U))) =
  f.hom.app (op U) (F.obj.map (eqToHom (qw U).symm).op ((qV U (za (TopCat.of U)) F α).hom.app (op ⊤)
   (zP (TopCat.of U))))
 rw [a]; have b := (f.hom.naturality (eH (qw U).symm).op).symm; exact congr(($b).hom _)
private def qL {X : TopCat.{u}} {W V : Opens X} (h : W ≤ V) : zm W ⟶ zm V :=
 (zC W (zm V)).symm ((zm V).obj.map (oL h).op (zC V (zm V) (𝟙 _)))
private lemma vH {X : TopCat.{u}} {W V : Opens X} (h : W ≤ V) (F : zc X) (α : zm V ⟶ F) :
 zC W F (qL h ≫ α) = F.obj.map (oL h).op (zC V F α) := by
 rw [qG, qL, aAs]; have a := congr(($(α.hom.naturality (oL h).op)).hom (zC V (zm V) (𝟙 _)))
 dsimp at a; rw [a, ← qG, iCp]
private def z8 {X : TopCat.{u}} (U : Opens X) : U.sheafRestrict.obj (za X) ≅ za (tO U) :=
 let toC : (Functor.const (Opens (tO U))ᵒᵖ).obj (aO (ULift.{u} ℤ)) ⟶
  (U.sheafRestrict.obj (za X)).obj :=
  { app := fun W ↦ (tS (grothendieckTopology X)
     ((Functor.const (Opens X)ᵒᵖ).obj (aO (ULift.{u} ℤ)))).app
     (op ((oJ U) W.unop))
    naturality := fun {W1 W2} i ↦ (tS (grothendieckTopology X)
     ((Functor.const (Opens X)ᵒᵖ).obj (aO (ULift.{u} ℤ)))).naturality
     (oL (U.isOpenEmbedding.functor.monotone i.unop.le)).op }
 let f : za (tO U) ⟶ U.sheafRestrict.obj (za X) :=
  ((sA (grothendieckTopology (tO U)) AddCommGrpCat.{u}).homEquiv _ _).symm toC
 have hf : IsIso f := by
  refine (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso f).mpr fun y ↦ ?_
  let P0 : TopCat.Presheaf AddCommGrpCat.{u} (tO U) :=
   (Functor.const _).obj (aO (ULift.{u} ℤ))
  let PX : TopCat.Presheaf AddCommGrpCat.{u} X :=
   (Functor.const _).obj (aO (ULift.{u} ℤ))
  have v : Bijective ((sF y).map
   f.hom) := by
   constructor
   · intro a b hab; rw [← sZ] at hab ⊢
     let m := zr P0 y; obtain ⟨W', c, n, hn⟩ := P0.exists_germ_eq (m.inv (a - b))
     let CU : zc (tO U) := (zl U).obj (za X)
     have w : m.hom (P0.germ W' y c n) = (za (tO U)).presheaf.germ W' y c
      ((tS (grothendieckTopology (tO U)) P0).app (op W') n) :=
      y0 P0 y W' c n
     have h1 : a - b = (za (tO U)).presheaf.germ W' y c
      ((tS (grothendieckTopology (tO U)) P0).app (op W') n) :=
      (congr(($(m.inv_hom_id)).hom (a - b))).symm.trans ((cA m.hom hn.symm).trans w)
     have p : (sF y).map f.hom (a - b) = 0 := by
      rw [sSB, hab]
     rw [h1] at p ⊢
     have hftoC : (tS (grothendieckTopology (tO U)) P0).app
      (op W') ≫ f.hom.app (op W') = toC.app (op W') :=
      cA (fun η ↦ η.app (op W')) (((sA (grothendieckTopology (tO U))
       AddCommGrpCat.{u}).homEquiv P0 CU).apply_symm_apply toC)
     have h2 : (sF y).map f.hom ((za (tO U)).presheaf.germ W' y c ((tS _ P0).app (op W') n)) =
      CU.presheaf.germ W' y c (toC.app (op W') n) :=
      (sM W' y c f.hom _).trans (cA (CU.presheaf.germ W' y c) (congr(($hftoC).hom n)))
     rw [h2] at p; have E : n = 0 := by
      obtain ⟨h, d, i1, _, o⟩ := gEq CU.obj y c c (toC.app (op W') n) 0 (by rwa [mZ])
      rw [mZ] at o
      have hgX : (za X).presheaf.germ ((oJ U) h) y.1
       ⟨y, d, rfl⟩ ((tS _ PX).app _ n) = 0 := by
       have x : toC.app (op h) n = CU.obj.map i1.op (toC.app (op W') n) :=
        congr(($(toC.naturality i1.op)).hom n)
       exact (cA ((za X).presheaf.germ _ y.1 _) (x.trans o)).trans (mZ _)
      let hshX := zr PX y.1; have G : PX.germ ((oJ U) h) y.1 ⟨y, d, rfl⟩ n = 0 := by
       have hh : hshX.hom (PX.germ ((oJ U) h) y.1 ⟨y, d, rfl⟩ n) = 0 :=
        (y0 PX y.1 ((oJ U) h) ⟨y, d, rfl⟩ n).trans hgX
       exact (congr(($(hshX.hom_inv_id)).hom _)).symm.trans
        ((cA hshX.inv hh).trans (mZ hshX.inv.hom))
      let g : PX.stalk y.1 ⟶ aO (ULift.{u} ℤ) :=
       colimit.desc ((oIn y.1).op ⋙ PX)
        { pt := aO (ULift.{u} ℤ)
          ι := { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ by simp [PX] } }
      have H : PX.germ ((oJ U) h) y.1 ⟨y, d, rfl⟩ ≫ g = 𝟙 _ :=
       colimit.ι_desc (F := (oIn y.1).op ⋙ PX) _ (op (⟨(oJ U) h, ⟨y, d, rfl⟩⟩ : OpenNhds y.1))
      exact (congr(($H).hom n)).symm.trans ((cA g.hom G).trans (mZ g.hom))
     have I : (tS (grothendieckTopology (tO U)) P0).app (op W') n = 0 := (cA _ E).trans (mZ _)
     exact (cA ((za (tO U)).presheaf.germ W' y c) I).trans (mZ _)
   · intro b; let CU : zc (tO U) := (zl U).obj (za X)
     obtain ⟨W, L, s, rfl⟩ := xG CU.obj b; let hshX := zr PX y.1
     have j : y.1 ∈ (oJ U) W := ⟨y, L, rfl⟩
     obtain ⟨V, l, n, hn⟩ := PX.exists_germ_eq (hshX.inv ((za X).presheaf.germ ((oJ U) W) y.1 j s))
     have A : hshX.hom (PX.germ V y.1 l n) = (za X).presheaf.germ V y.1 l
      ((tS (grothendieckTopology X) PX).app (op V) n) :=
      y0 PX y.1 V l n
     have hgX : (za X).presheaf.germ V y.1 l ((tS (grothendieckTopology X) PX).app (op V) n) =
      (za X).presheaf.germ ((oJ U) W) y.1 j s :=
      A.symm.trans ((cA hshX.hom hn).trans (congr(($(hshX.inv_hom_id)).hom _)))
     obtain ⟨V0, e, i1, i2, o⟩ := gEq (za X).presheaf y.1 l j _ s hgX
     have B : V0 ≤ U := i2.le.trans (by rintro _ ⟨z, _, rfl⟩; exact z.2)
     let W0 := zh U V0 B; have q : W0 ≤ W := fun z hz ↦ by
      obtain ⟨z', r, t⟩ := i2.le hz; exact (sE t : z' = z) ▸ r
     refine ⟨(za (tO U)).presheaf.germ W0 y e ((tS _ P0).app (op W0) n), ?_⟩
     have hftoC : (tS _ P0).app (op W0) ≫ f.hom.app (op W0) = toC.app (op W0) :=
      cA (fun η ↦ η.app (op W0)) (((sA (grothendieckTopology (tO U))
       AddCommGrpCat.{u}).homEquiv P0 (U.sheafRestrict.obj (za X))).apply_symm_apply toC)
     have C : (sF y).map f.hom ((za (tO U)).presheaf.germ W0 y e ((tS _ P0).app (op W0) n)) =
      CU.presheaf.germ W0 y e (toC.app (op W0) n) :=
      (sM W0 y e f.hom _).trans (cA (CU.presheaf.germ W0 y e) (congr(($hftoC).hom n)))
     rw [C, ← gR CU.presheaf (homOfLE q) y e s]
     congr 1
     have k : (oJ U) W0 = V0 := by
      ext z; exact ⟨fun ⟨z', r, t⟩ ↦ t ▸ r, fun hz ↦ ⟨⟨z, B hz⟩, hz, rfl⟩⟩
     have D : toC.app (op W0) n = (za X).obj.map (eH k).op
      ((za X).obj.map i1.op ((tS (grothendieckTopology X) PX).app (op V) n)) := by
      have J := congr(($((tS (grothendieckTopology X) PX).naturality (i1.op ≫ (eH k).op))).hom n)
      exact J.trans (by simp; rfl)
     rw [D, o]
     have K : (za X).obj.map i2.op ≫ (za X).obj.map (eH k).op =
      (za X).obj.map (oL (U.isOpenEmbedding.functor.monotone q)).op :=
      ((za X).obj.map_comp _ _).symm
     exact cH K s
  exact (iB _).mpr v
 (asIso f).symm
private def zM {X : TopCat.{u}} (U : Opens X) : zm U ⟶ za X := (zg U).map (z8 U).inv ≫ zd U (za X)
private lemma vM {X : TopCat.{u}} (U : Opens X) :
 Mono (zM U) := by
 have b := yp U (za X)
 have a : Mono ((zg U).map (z8 U).inv) := @IsIso.mono_of_iso _ _ _ _ _
  ((zg U).mapIso (z8 U).symm).isIso_hom
 exact ⟨fun u v h ↦ a.right_cancellation u v (b.right_cancellation _ _
  ((cAs _ _ _).trans (h.trans (cAs _ _ _).symm)))⟩
private lemma q8 {X : TopCat.{u}} (U : Opens X) : zC U (za X) (zM U) =
 (za X).obj.map (oL (lTp : U ≤ ⊤)).op (zP X) := by
 have a : (zT U).homEquiv ((zl U).obj (za X)) (za X) (zd U (za X)) = 𝟙 _ :=
  (zT U).right_triangle_components (za X)
 have hc : qV U (za (tO U)) (za X) (zM U) =
  (z8 U).inv := by
  let rI : za (tO U) ⟶ (zl U).obj (za X) :=
   (z8 U).inv
  exact ((zT U).homEquiv_naturality_left rI (zd U (za X))).trans ((cA (rI ≫ ·) a).trans (cId rI))
 change (za X).obj.map (eqToHom (qw U).symm).op ((qV U (za (TopCat.of U)) (za X)
  (zM U)).hom.app (op ⊤) (zP (TopCat.of U))) = _
 rw [hc]
 let P0 : TopCat.Presheaf AddCommGrpCat.{u} (tO U) :=
  (Functor.const _).obj (aO (ULift.{u} ℤ))
 let PX : TopCat.Presheaf AddCommGrpCat.{u} X :=
  (Functor.const _).obj (aO (ULift.{u} ℤ))
 let CU : zc (tO U) := (zl U).obj (za X)
 let b : P0 ⟶ CU.obj :=
  { app := fun W' ↦ (tS (grothendieckTopology X) PX).app (op ((oJ U) W'.unop))
    naturality := fun {_ _} i ↦ (tS (grothendieckTopology X) PX).naturality
     (oL (U.isOpenEmbedding.functor.monotone i.unop.le)).op }
 have c : (tS (grothendieckTopology (tO U)) P0).app (op ⊤) ≫ (z8 U).inv.hom.app (op ⊤) =
  (tS (grothendieckTopology X) PX).app (op ((oJ U) ⊤)) := by
  have ha := ((sA (grothendieckTopology (tO U))
   AddCommGrpCat.{u}).homEquiv P0 CU).apply_symm_apply b
  exact cA (fun η ↦ η.app (op ⊤)) ha
 have h1 := congr(($c).hom ⟨1⟩); refine (cA ((za X).obj.map (eH (qw U).symm).op) h1).trans ?_
 have d := congr(($((tS (grothendieckTopology X) PX).naturality (eH (qw U).symm).op)).hom ⟨1⟩)
 have e := congr(($((tS (grothendieckTopology X) PX).naturality (oL (lTp : U ≤ ⊤)).op)).hom ⟨1⟩)
 exact d.symm.trans e
private lemma ja {X : TopCat.{u}} {W V : Opens X} (h : W ≤ V) :
 Mono (qL h) := by
 have a : qL h ≫ zM V = zM W := by
  apply (zC W (za X)).injective
  rw [vH, q8, q8, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
 have _ : Mono (qL h ≫ zM V) := by
  rw [a]; exact vM W
 exact mono_of_mono (qL h) (zM V)
private lemma q7 {X : TopCat.{u}} (J : zc X) [Injective J] :
 J.IsFlasque where
 epi {V W} i := by
  rw [aE]; intro s
  have _ : Mono (qL i.unop.le) := ja i.unop.le; let g : zm W.unop ⟶ J := (zC W.unop J).symm s
  let f : zm V.unop ⟶ J := Injective.factorThru g (qL i.unop.le); refine ⟨zC V.unop J f, ?_⟩
  change J.obj.map (homOfLE i.unop.le).op (zC V.unop J f) = s; rw [← vH, Injective.comp_factorThru]
  exact (zC W.unop J).apply_symm_apply s
private lemma yT {X : TopCat.{u}} : ∀ (n : ℕ) (F : zc X) [F.IsFlasque] (U : Opens X),
 Subsingleton (Ext (zm U) F (n + 1))
 | 0, F, _, U => by
  obtain ⟨J, hJ, ι, _⟩ := (yn X).presentation F; have _ : J.IsFlasque := q7 J
  let S := sMk ι (cP ι) (cC ι); have hS : S.ShortExact := { exact := xCk ι }
  have hepi : Epi (S.g.hom.app (op U)) := TopCat.Sheaf.IsFlasque.epi_of_shortExact hS
  refine sI fun a b ↦ ?_
  rw [← sZ]; have h0 : (a - b).comp (Ext.mk₀ S.f) (aZr 1) = 0 := eZi _
  obtain ⟨c₀, hc₀⟩ := vS1 (zm U) hS (a - b) h0 rfl
  obtain ⟨c, rfl⟩ := (mBj (zm U) S.X₃).surjective c₀; obtain ⟨t, ht⟩ := (aE _).mp hepi (zC U S.X₃ c)
  let d : zm U ⟶ S.X₂ := (zC U S.X₂).symm t; have hdc : d ≫ S.g = c := by
   apply (zC U S.X₃).injective
   rw [qG, aAs, ht]
  rw [← hc₀, ← hdc, ← mKM, cA2, hS.comp_extClass, eCz]
 | n + 1, F, _, U => by
  obtain ⟨J, hJ, ι, _⟩ := (yn X).presentation F; have _ : J.IsFlasque := q7 J
  let S := sMk ι (cP ι) (cC ι); have hS : S.ShortExact := { exact := xCk ι }
  have _ : S.X₃.IsFlasque := TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS
  have ih := yT n S.X₃ U; refine sI fun a b ↦ ?_
  rw [← sZ]; have h0 : (a - b).comp (Ext.mk₀ S.f) (aZr (n + 2)) = 0 := eZi _
  obtain ⟨c, hc⟩ := vS1 (zm U) hS (a - b) h0 rfl; rw [← hc, ih.elim c 0, eZr]
private lemma zY {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
 {A B Y : C} (e : A ≅ B) (q : ℕ) (h : Subsingleton (Ext A Y q)) :
 Subsingleton (Ext B Y q) :=
 sI fun a b ↦ by
  have heq : (Ext.mk₀ e.hom).comp a (zAd q) = (Ext.mk₀ e.hom).comp b (zAd q) := h.elim _ _
  have hL : ∀ x : Ext B Y q,
   (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zAd q)) (zAd q) = x := fun x ↦ by
   rw [← cA2 (Ext.mk₀ e.inv) (Ext.mk₀ e.hom) x, mKM, e.inv_hom_id, eMi]
  rw [← hL a, ← hL b, heq]
private lemma vt {X : TopCat.{u}} (F : zc X) [F.IsFlasque]
 (n : ℕ) : Subsingleton (Ext (za X) F (n + 1)) := by
 have _ : IsIso (zd (⊤ : Opens X) (za X)) := wh ⊤ (za X) (fun _ hx ↦ absurd trivial hx)
 exact zY ((zg ⊤).mapIso (z8 ⊤).symm ≪≫ asIso (zd ⊤ (za X))) (n + 1) (yT n F ⊤)
private lemma qO {X : TopCat.{u}} (F : zc X) [hF : F.IsFlasque] (U : Opens X) (n : ℕ) :
 Subsingleton (Ext (zq U (za X)) F (n + 1)) := by
 have hS := qq U (za X)
 let h : zm U ≅ (zN U (za X)).X₁ :=
  (zg U).mapIso (z8 U).symm
 refine sI fun a b ↦ ?_
 rw [← sZ]; have k : (Ext.mk₀ (zN U (za X)).g).comp (a - b) (zAd (n + 1)) = 0 := (vt F n).elim _ _
 obtain ⟨c, hc⟩ := cS3 hS F (a - b) k (Nat.add_comm 1 n); cases n with
 | zero =>
  obtain ⟨c_hom, rfl⟩ := (mBj _ F).surjective c; let sU : F.obj.obj (op U) := zC U F (h.hom ≫ c_hom)
  obtain ⟨sT, p⟩ := (aE (F.obj.map (oL (lTp : U ≤ ⊤)).op)).mp (hF.epi _) sU
  let d : za X ⟶ F := (qa F).symm sT; have l : (zN U (za X)).f ≫ d = c_hom := by
   rw [← cEp h.hom]; apply (zC U F).injective
   change zC U F (zM U ≫ d) = sU; rw [qG, q8, ← p]
   have j := congr(($(d.hom.naturality (oL (lTp : U ≤ ⊤)).op)).hom (zP X))
   exact j.trans (cA (F.obj.map (oL (lTp : U ≤ ⊤)).op) ((qa F).apply_symm_apply sT))
  have e : Ext.mk₀ c_hom = (Ext.mk₀ (zN U (za X)).f).comp (Ext.mk₀ d) (aZr 0) :=
   (cA Ext.mk₀ l.symm).trans (mKM _ _).symm
  have i : hS.extClass.comp (Ext.mk₀ c_hom) (aZr 1) = 0 := by
   rw [e, ← cA2, hS.extClass_comp, eZr]
  exact hc.symm.trans i
 | succ m =>
  have o : c = 0 := (zY h (m + 1) (yT m F U)).elim c 0; rw [o, eCz] at hc; exact hc.symm
private lemma yQ {C : Type*} [Category* C] [Abelian C]
 [HasExt.{u} C] {X : C} {S : ShortComplex C} (hS : S.ShortExact) {q : ℕ}
 (h1 : Subsingleton (Ext X S.X₁ q)) (h3 : Subsingleton (Ext X S.X₃ q)) :
 Subsingleton (Ext X S.X₂ q) := by
 refine sI fun a b ↦ ?_
 rw [← sZ]; obtain ⟨c, hc⟩ := vS2 X hS (a - b) (h3.elim _ _); rw [← hc, h1.elim c 0, eZr]
private lemma q2 {C : Type*} [Category* C] [Abelian C]
 [HasExt.{u} C] {X : C} {S : ShortComplex C} (hS : S.ShortExact) {q : ℕ}
 (h2 : Subsingleton (Ext X S.X₂ q)) (h1 : Subsingleton (Ext X S.X₁ (q + 1))) :
 Subsingleton (Ext X S.X₃ q) := by
 refine sI fun a b ↦ ?_
 rw [← sZ]; obtain ⟨c, hc⟩ := vS3 X hS (a - b) rfl (h1.elim _ _); rw [← hc, h2.elim c 0, eZr]
private lemma yh {C : Type*} [Category* C] [Abelian C]
 [HasExt.{u} C] {X : C} {S : ShortComplex C} (hS : S.ShortExact) {q : ℕ}
 (h3 : Subsingleton (Ext X S.X₃ q)) (h2 : Subsingleton (Ext X S.X₂ (q + 1))) :
 Subsingleton (Ext X S.X₁ (q + 1)) := by
 refine sI fun a b ↦ ?_
 rw [← sZ]; obtain ⟨c, hc⟩ := vS1 X hS (a - b) (h2.elim _ _) rfl; rw [← hc, h3.elim c 0, eZr]
private def qb {X : TopCat.{u}} (U : Opens X) (F : zc X) : Type u :=
 (AddMonoidHom.ker (F.obj.map (oL (lTp : U ≤ ⊤)).op).hom : AddSubgroup (F.obj.obj (op ⊤)))
private instance js {X : TopCat.{u}} (U : Opens X) (F : zc X) : AddCommGroup (qb U F) :=
 inferInstanceAs (AddCommGroup (AddMonoidHom.ker (F.obj.map (homOfLE (lTp : U ≤ ⊤)).op).hom))
private def jb {X : TopCat.{u}} (U : Opens X) {F G : zc X}
 (f : F ⟶ G) : qb U F →+ qb U G where
 toFun s := ⟨f.hom.app (op ⊤) s.1, by
  change G.obj.map (homOfLE (lTp : U ≤ ⊤)).op (f.hom.app (op ⊤) s.1) = 0
  have hn := congr(($(f.hom.naturality (oL (lTp : U ≤ ⊤)).op)).hom s.1); dsimp at hn
  rw [← hn, s.2, mZ]⟩
 map_zero' := sE (mZ _)
 map_add' a b := sE (mA _ a.1 b.1)
private def zR {X : TopCat.{u}} (U : Opens X)
 (F : zc X) : (zq U (za X) ⟶ F) ≃+ qb U F := by
 let a : (za X ⟶ F) ≃+ F.obj.obj (op ⊤) := qa F
 have b : ∀ g : za X ⟶ F, zd U (za X) ≫ g = 0 ↔
  F.obj.map (oL (lTp : U ≤ ⊤)).op (a g) = 0 := by
  intro g
  let c : zm U ≅ (zg U).obj (U.sheafRestrict.obj (za X)) :=
   (zg U).mapIso (z8 U).symm
  have h1 : zd U (za X) ≫ g = 0 ↔ zM U ≫ g = 0 :=
   ⟨fun h ↦ by change c.hom ≫ (zd U (za X) ≫ g) = 0; rw [h, cZr],
    fun h ↦ (cEp c.hom).mp (by rw [cZr]; exact h)⟩
  rw [h1, ← (zC U F).map_eq_zero_iff, qG]
  have h2 : g.hom.app (op U) (zC U (za X) (zM U)) =
   F.obj.map (oL (lTp : U ≤ ⊤)).op (a g) := by
   rw [q8]; exact congr(($(g.hom.naturality (oL (lTp : U ≤ ⊤)).op)).hom (zP X))
  rw [h2]
 exact
  { toFun := fun φ ↦ ⟨a (cP (zd U (za X)) ≫ φ),
     (b _).mp ((cokernel.condition_assoc _ φ).trans (zCp))⟩
    invFun := fun s ↦ cD (zd U (za X)) (a.symm s.1) ((b _).mpr (by rw [aAs]; exact s.2))
    left_inv := fun φ ↦ by
     apply coequalizer.hom_ext
     simp only [cokernel.π_desc, AddEquiv.symm_apply_apply]
    right_inv := fun s ↦ Subtype.ext (by simp only [cokernel.π_desc, AddEquiv.apply_symm_apply])
    map_add' := fun φ₁ φ₂ ↦ sE (by
     have d : cP (zd U (za X)) ≫ (φ₁ + φ₂) = cP (zd U (za X)) ≫ φ₁ + cP (zd U (za X)) ≫ φ₂ :=
      Preadditive.comp_add _ _ _ _ _ _
     change a (cokernel.π _ ≫ (φ₁ + φ₂)) = a (cokernel.π _ ≫ φ₁) + a (cokernel.π _ ≫ φ₂)
     rw [d, mA]) }
private lemma yC {X : TopCat.{u}} (U : Opens X) {F G : zc X}
 (φ : zq U (za X) ⟶ F) (f : F ⟶ G) :
 zR U G (φ ≫ f) = jb U f (zR U F φ) := by
 exact sE rfl
private lemma wd {X : TopCat.{u}} [NoetherianSpace X]
 {I : Type u} [SmallCategory I] [IsFiltered I] (D : I ⥤ zc X) :
 TopCat.Presheaf.IsSheaf (colimit (D ⋙ sFg X)) := by
 let P : TopCat.Presheaf AddCommGrpCat.{u} X :=
  colimit (D ⋙ sFg X)
 let ev (V : Opens X) : I ⥤ AddCommGrpCat.{u} :=
  D ⋙ sFg X ⋙ (evaluation _ _).obj (op V)
 let e (V : Opens X) : P.obj (op V) ≅ colimit (ev V) :=
  colimitObjIsoColimitCompEvaluation (D ⋙ sFg X) (op V)
 let ιApp (i : I) (V : Opens X) : (D.obj i).obj.obj (op V) ⟶ P.obj (op V) :=
  (colimit.ι (D ⋙ sFg X) i).app (op V)
 have l : ∀ (V : Opens X) (s : P.obj (op V)),
  ∃ (i : I) (x : (D.obj i).obj.obj (op V)), ιApp i V x = s := by
  intro V s
  obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit
   (isColimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{u}) (colimit.isColimit (ev V)))
   ((e V).hom s)
  refine ⟨i, x, (bI (e V).hom).1 ?_⟩
  have hcomp : ιApp i V ≫ (e V).hom = colimit.ι (ev V) i :=
   colimitObjIsoColimitCompEvaluation_ι_app_hom (D ⋙ sFg X) i (op V)
  exact (congr(($hcomp).hom x)).trans hx
 have v : ∀ (V : Opens X) (i : I) (x y : (D.obj i).obj.obj (op V)), ιApp i V x = ιApp i V y →
  ∃ (k : I) (u : i ⟶ k), (D.map u).hom.app (op V) x = (D.map u).hom.app (op V) y := by
  intro V i x y hxy
  have hcomp : ιApp i V ≫ (e V).hom = colimit.ι (ev V) i :=
   colimitObjIsoColimitCompEvaluation_ι_app_hom (D ⋙ sFg X) i (op V)
  have M : colimit.ι (ev V) i x = colimit.ι (ev V) i y := (congr(($hcomp).hom x)).symm.trans
   ((cA (e V).hom hxy).trans (congr(($hcomp).hom y)))
  exact (Types.FilteredColimit.isColimit_eq_iff'
   (isColimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{u})
    (colimit.isColimit (ev V))) x y).mp M
 have n : ∀ {α : Type u} (t : Finset α) (W : α → Opens X) (sf : ∀ a ∈ t, P.obj (op (W a))),
  ∃ (i : I) (tf : ∀ a ∈ t, (D.obj i).obj.obj (op (W a))),
   ∀ (a : α) (ha : a ∈ t), ιApp i (W a) (tf a ha) = sf a ha := by
  classical
  intro α t; refine Finset.induction_on t ?_ ?_
  · intro W sf
    exact ⟨IsFiltered.nonempty.some, fun _ h ↦ absurd h (Finset.notMem_empty _),
     fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  · intro a0 t0 hnot ih W sf
    obtain ⟨i1, tf1, Q⟩ := ih W (fun a ha ↦ sf a (Finset.mem_insert_of_mem ha))
    obtain ⟨i2, x2, G⟩ := l (W a0) (sf a0 (Finset.mem_insert_self a0 t0))
    let k := IsFiltered.max i1 i2; let u1 : i1 ⟶ k := IsFiltered.leftToMax i1 i2
    let u2 : i2 ⟶ k := IsFiltered.rightToMax i1 i2
    refine ⟨k, fun a ha ↦
     if h : a = a0 then h ▸ (D.map u2).hom.app (op (W a0)) x2
     else (D.map u1).hom.app (op (W a)) (tf1 a ((Finset.mem_insert.mp ha).resolve_left h)), ?_⟩
    intro a ha; by_cases h : a = a0
    · subst h; dsimp only; rw [dif_pos rfl]
      have hw : (D.map u2).hom.app (op (W a)) ≫ ιApp k (W a) = ιApp i2 (W a) :=
       cA (fun η ↦ η.app (op (W a))) (colimit.w (D ⋙ sFg X) u2)
      exact (congr(($hw).hom x2)).trans G
    · dsimp only; rw [dif_neg h]
      have hw : (D.map u1).hom.app (op (W a)) ≫ ιApp k (W a) = ιApp i1 (W a) :=
       cA (fun η ↦ η.app (op (W a))) (colimit.w (D ⋙ sFg X) u1)
      exact (congr(($hw).hom _)).trans (Q a _)
 have g : ∀ {α : Type u} (t : Finset α) (W : α → Opens X) (i : I)
  (x y : ∀ a ∈ t, (D.obj i).obj.obj (op (W a))),
  (∀ (a : α) (ha : a ∈ t), ιApp i (W a) (x a ha) = ιApp i (W a) (y a ha)) →
  ∃ (k : I) (u : i ⟶ k), ∀ (a : α) (ha : a ∈ t),
   (D.map u).hom.app (op (W a)) (x a ha) = (D.map u).hom.app (op (W a)) (y a ha) := by
  classical
  intro α t; refine Finset.induction_on t ?_ ?_
  · intro _ i _ _ _; exact ⟨i, 𝟙 i, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  · intro a0 t0 _ ih W i x y hxy
    obtain ⟨k1, u1, Y⟩ := ih W i (fun a ha ↦ x a (Finset.mem_insert_of_mem ha))
     (fun a ha ↦ y a (Finset.mem_insert_of_mem ha))
     (fun a ha ↦ hxy a (Finset.mem_insert_of_mem ha))
    have ha₀ := hxy a0 (Finset.mem_insert_self a0 t0)
    have N : ιApp k1 (W a0) ((D.map u1).hom.app (op (W a0)) (x a0 (Finset.mem_insert_self a0 t0))) =
     ιApp k1 (W a0) ((D.map u1).hom.app (op (W a0)) (y a0 (Finset.mem_insert_self a0 t0))) := by
     have hw : (D.map u1).hom.app (op (W a0)) ≫ ιApp k1 (W a0) = ιApp i (W a0) :=
      cA (fun η ↦ η.app (op (W a0))) (colimit.w (D ⋙ sFg X) u1)
     exact (congr(($hw).hom _)).trans (ha₀.trans (congr(($hw).hom _)).symm)
    obtain ⟨k2, u2, Z⟩ := v (W a0) k1 _ _ N; refine ⟨k2, u1 ≫ u2, fun a ha ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | H
    · rw [D.map_comp]; exact Z
    · rw [D.map_comp]; exact cA ((D.map u2).hom.app (op (W a))) (Y a H)
 rw [uG]; intro ι W sf hsf; have hcomp : IsCompact ((iSup W : Opens X) : Set X) := nMp _
 have O : ((iSup W : Opens X) : Set X) ⊆ ⋃ a : ι, (W a : Set X) := by
  rw [Opens.coe_iSup]
 obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun a ↦ (W a : Set X)) (fun a ↦ (W a).2) O
 have f : (⨆ a : ↥t, W a.1) = iSup W := by
  refine lAs (iSup_le fun a ↦ le_iSup W a.1) fun x hx ↦ ?_
  obtain ⟨a, H, J⟩ := Set.mem_iUnion₂.mp (ht hx); exact mIs.mpr ⟨⟨a, H⟩, J⟩
 let o : ∀ a : ι, P.obj (op (W a)) := sf; obtain ⟨i0, A, r⟩ := n t W (fun a _ ↦ o a)
 have hιw : ∀ {i j : I} (u : i ⟶ j) (V : Opens X) (x : (D.obj i).obj.obj (op V)),
  ιApp j V ((D.map u).hom.app (op V) x) = ιApp i V x := fun u V x ↦ by
  have hw := cA (fun η ↦ η.app (op V)) (colimit.w (D ⋙ sFg X) u); exact congr(($hw).hom x)
 have hιres : ∀ (i : I) {V1 V2 : Opens X} (h : V1 ≤ V2) (x : (D.obj i).obj.obj (op V2)),
  ιApp i V1 ((D.obj i).obj.map (oL h).op x) =
   P.map (oL h).op (ιApp i V2 x) := fun i {V1 V2} h x ↦ by
  have hn : (D.obj i).obj.map (oL h).op ≫ ιApp i V1 = ιApp i V2 ≫ P.map (oL h).op :=
   (colimit.ι (D ⋙ sFg X) i).naturality (oL h).op
  exact congr(($hn).hom x)
 have d : ∀ {i j : I} (u : i ⟶ j) {V1 V2 : Opens X} (h : V1 ≤ V2)
  (x : (D.obj i).obj.obj (op V2)), (D.map u).hom.app (op V1) ((D.obj i).obj.map (oL h).op x) =
   (D.obj j).obj.map (oL h).op ((D.map u).hom.app (op V2) x) :=
  fun {i j} u {V1 V2} h x ↦ by
   have hn : (D.obj i).obj.map (oL h).op ≫ (D.map u).hom.app (op V1) =
    (D.map u).hom.app (op V2) ≫ (D.obj j).obj.map (oL h).op :=
    (D.map u).hom.naturality (oL h).op
   exact congr(($hn).hom x)
 let z : Finset (ι × ι) := t ×ˢ t
 have B : ∀ (p : ι × ι) (hp : p ∈ z), ιApp i0 (W p.1 ⊓ W p.2)
  ((D.obj i0).obj.map (oL iL).op (A p.1 (Finset.mem_product.mp hp).1)) =
  ιApp i0 (W p.1 ⊓ W p.2) ((D.obj i0).obj.map (oL iR).op
   (A p.2 (Finset.mem_product.mp hp).2)) := fun p hp ↦ by
  rw [hιres, hιres, r p.1 (Finset.mem_product.mp hp).1, r p.2 (Finset.mem_product.mp hp).2]
  exact hsf p.1 p.2
 obtain ⟨i1, h0, R⟩ := g z (fun p ↦ W p.1 ⊓ W p.2) i0
  (fun p hp ↦ (D.obj i0).obj.map (oL iL).op (A p.1 (Finset.mem_product.mp hp).1))
  (fun p hp ↦ (D.obj i0).obj.map (oL iR).op (A p.2 (Finset.mem_product.mp hp).2)) B
 let tf1 : ∀ a : ↥t, (D.obj i1).obj.obj (op (W a.1)) :=
  fun a ↦ (D.map h0).hom.app (op (W a.1)) (A a.1 a.2)
 have C : TopCat.Presheaf.IsCompatible (D.obj i1).obj (fun a : ↥t ↦ W a.1) tf1 := fun a b ↦ by
  dsimp only [tf1]
  change (D.obj i1).obj.map (homOfLE iL).op _ = (D.obj i1).obj.map (homOfLE iR).op _
  rw [← d, ← d]; exact R (a.1, b.1) (Finset.mem_product.mpr ⟨a.2, b.2⟩)
 obtain ⟨g1, K, _⟩ := (D.obj i1).existsUnique_gluing (fun a : ↥t ↦ W a.1) tf1 C
 let m : (D.obj i1).obj.obj (op (iSup W)) :=
  (D.obj i1).obj.map (eH f.symm).op g1
 have F : ∀ (a : ι) (ha : a ∈ t),
  (D.obj i1).obj.map (oL (le_iSup W a)).op m = tf1 ⟨a, ha⟩ := fun a ha ↦ by
  have hc : (D.obj i1).obj.map (eH f.symm).op ≫ (D.obj i1).obj.map (oL (le_iSup W a)).op =
   (D.obj i1).obj.map (oL (le_iSup (fun b : ↥t ↦ W b.1) ⟨a, ha⟩)).op := by
   rw [← Functor.map_comp]; rfl
  exact (congr(($hc).hom g1)).trans (K ⟨a, ha⟩)
 refine ⟨ιApp i1 (iSup W) m, ?_, ?_⟩
 · intro c; obtain ⟨i2, sc, S⟩ := l (W c) (o c)
   let k := IsFiltered.max i1 i2; let v₁ : i1 ⟶ k := IsFiltered.leftToMax i1 i2
   let v₂ : i2 ⟶ k := IsFiltered.rightToMax i1 i2
   let lhs : (D.obj k).obj.obj (op (W c)) :=
    (D.map v₁).hom.app (op (W c)) ((D.obj i1).obj.map (oL (le_iSup W c)).op m)
   let rhs : (D.obj k).obj.obj (op (W c)) := (D.map v₂).hom.app (op (W c)) sc
   have hloc : ∀ (a : ι) (ha : a ∈ t), ιApp k (W c ⊓ W a) ((D.obj k).obj.map (oL iL).op lhs) =
    ιApp k (W c ⊓ W a) ((D.obj k).obj.map (oL iL).op rhs) := fun a ha ↦ by
    have U : (D.obj i1).obj.map (oL (iL : W c ⊓ W a ≤ W c)).op
     ((D.obj i1).obj.map (oL (le_iSup W c)).op m) =
     (D.obj i1).obj.map (oL (iR : W c ⊓ W a ≤ W a)).op (tf1 ⟨a, ha⟩) := by
     rw [← F a ha]
     have hc : (D.obj i1).obj.map (oL (le_iSup W c)).op ≫
      (D.obj i1).obj.map (oL (iL : W c ⊓ W a ≤ W c)).op =
      (D.obj i1).obj.map (oL (le_iSup W a)).op ≫
       (D.obj i1).obj.map (oL (iR : W c ⊓ W a ≤ W a)).op := by
      rw [← Functor.map_comp, ← Functor.map_comp]; rfl
     exact congr(($hc).hom m)
    have hL : ιApp k (W c ⊓ W a) ((D.obj k).obj.map (oL iL).op lhs) =
     P.map (oL iR).op (o a) := by
     dsimp only [lhs]; rw [← d, hιw, U, hιres]; dsimp only [tf1]; rw [hιw, r a ha]
    have hR : ιApp k (W c ⊓ W a) ((D.obj k).obj.map (oL iL).op rhs) =
     P.map (oL iL).op (o c) := by
     dsimp only [rhs]; rw [← d, hιw, hιres, S]
    rw [hL, hR]; exact (hsf c a).symm
   obtain ⟨k', wk, L⟩ := g t (fun a ↦ W c ⊓ W a) k (fun a _ ↦ (D.obj k).obj.map (oL iL).op lhs)
    (fun a _ ↦ (D.obj k).obj.map (oL iL).op rhs) hloc
   have E : W c ≤ ⨆ a : ↥t, (W c ⊓ W a.1) := fun x hxc ↦ by
    obtain ⟨a, J⟩ := mIs.mp (f.symm ▸ mIs.mpr ⟨c, hxc⟩); exact mIs.mpr ⟨a, ⟨hxc, J⟩⟩
   have q : (D.map wk).hom.app (op (W c)) lhs = (D.map wk).hom.app (op (W c)) rhs :=
    (D.obj k').eq_of_locally_eq' (fun a : ↥t ↦ W c ⊓ W a.1) (W c) (fun _ ↦ oL iL) E _ _ fun a ↦ by
     change (D.obj k').obj.map (homOfLE iL).op _ = (D.obj k').obj.map (homOfLE iL).op _
     rw [← d wk iL, ← d wk iL]; exact L a.1 a.2
   change P.map (homOfLE (le_iSup W c)).op (ιApp i1 (iSup W) m) = o c
   rw [← hιres, ← hιw v₁, ← hιw wk, q, hιw wk, hιw v₂, S]
 · intro g' hg'; obtain ⟨i2, y₂, T⟩ := l (iSup W) g'
   let k := IsFiltered.max i1 i2; let v₁ : i1 ⟶ k := IsFiltered.leftToMax i1 i2
   let v₂ : i2 ⟶ k := IsFiltered.rightToMax i1 i2; let lhs := (D.map v₂).hom.app (op (iSup W)) y₂
   let rhs := (D.map v₁).hom.app (op (iSup W)) m
   have hloc : ∀ (a : ι) (ha : a ∈ t), ιApp k (W a) ((D.obj k).obj.map (oL (le_iSup W a)).op lhs) =
    ιApp k (W a) ((D.obj k).obj.map (oL (le_iSup W a)).op rhs) := fun a ha ↦ by
    have h1 : ιApp k (W a) ((D.obj k).obj.map (oL (le_iSup W a)).op lhs) = o a := by
     dsimp only [lhs]; rw [← d, hιw, hιres, T]; exact hg' a
    have h2 : ιApp k (W a) ((D.obj k).obj.map (oL (le_iSup W a)).op rhs) = o a := by
     dsimp only [rhs]; rw [← d, hιw, F a ha]; dsimp only [tf1]; rw [hιw, r a ha]
    rw [h1, h2]
   obtain ⟨k', wk, L⟩ := g t W k (fun a _ ↦ (D.obj k).obj.map (oL (le_iSup W a)).op lhs)
    (fun a _ ↦ (D.obj k).obj.map (oL (le_iSup W a)).op rhs) hloc
   have q : (D.map wk).hom.app (op (iSup W)) lhs = (D.map wk).hom.app (op (iSup W)) rhs :=
    (D.obj k').eq_of_locally_eq' (fun a : ↥t ↦ W a.1) (iSup W)
     (fun a ↦ oL (le_iSup W a.1)) f.ge _ _ fun a ↦ by
      change (D.obj k').obj.map (homOfLE (le_iSup W a.1)).op _ =
       (D.obj k').obj.map (homOfLE (le_iSup W a.1)).op _
      rw [← d wk (le_iSup W a.1), ← d wk (le_iSup W a.1)]; exact L a.1 a.2
   change g' = ιApp i1 (iSup W) m; rw [← T, ← hιw v₂, ← hιw wk, q, hιw wk, hιw v₁]
private def yU {X : TopCat.{u}} [NoetherianSpace X]
 {I : Type u} [SmallCategory I] [IsFiltered I] (D : I ⥤ zc X) : ColimitCocone D where
 cocone :=
  { pt := ⟨colimit (D ⋙ sFg X), wd D⟩
    ι :=
     { app := fun i ↦ ⟨colimit.ι (D ⋙ sFg X) i⟩
       naturality := fun _ _ f ↦ InducedCategory.hom_ext (colimit.w (D ⋙ sFg X) f) } }
 isColimit :=
  { desc := fun s ↦ ⟨colimit.desc (D ⋙ sFg X) ((sFg X).mapCocone s)⟩
    fac := fun _ i ↦ InducedCategory.hom_ext (cZd _ i)
    uniq := fun s _ hm ↦ InducedCategory.hom_ext (colimit.hom_ext fun i ↦
     (cA (fun η ↦ η.hom) (hm i)).trans (cZd ((sFg X).mapCocone s) i).symm) }
private def q5 {X : TopCat.{u}} [NoetherianSpace X]
 {I : Type u} [SmallCategory I] [IsFiltered I] (D : I ⥤ zc X) (V : Opens X) :
 (colimit D).obj.obj (op V) ≅ colimit ((D ⋙ sFg X) ⋙ (evaluation _ _).obj (op V)) :=
 let e1 := colimit.isoColimitCocone (yU D)
 let e1V : (colimit D).obj.obj (op V) ≅
  ((yU D).cocone.pt).obj.obj (op V) :=
  { hom := e1.hom.hom.app (op V)
    inv := e1.inv.hom.app (op V)
    hom_inv_id := cA (fun η ↦ η.hom.app (op V)) e1.hom_inv_id
    inv_hom_id := cA (fun η ↦ η.hom.app (op V)) e1.inv_hom_id }
 e1V.trans (colimitObjIsoColimitCompEvaluation (D ⋙ sFg X) (op V))
private lemma ι_noetherianFilteredColimitIso_apply {X : TopCat.{u}} [NoetherianSpace X]
 {I : Type u} [SmallCategory I] [IsFiltered I] (D : I ⥤ zc X) (V : Opens X) (i : I)
 (x : (D.obj i).obj.obj (op V)) :
 (q5 D V).hom ((colimit.ι D i).hom.app (op V) x) = colimit.ι ((D ⋙ sFg X) ⋙
  (evaluation _ _).obj (op V)) i x := by
 have h1 := cA (fun η ↦ η.hom.app (op V)) (colimit.isoColimitCocone_ι_hom (yU D) i)
 have h2 := colimitObjIsoColimitCompEvaluation_ι_app_hom (D ⋙ sFg X) i (op V)
 exact (cA (colimitObjIsoColimitCompEvaluation (D ⋙ sFg X) (op V)).hom (congr(($h1).hom x))).trans
  (congr(($h2).hom x))
private lemma vm {X : TopCat.{u}} [NoetherianSpace X]
 {I : Type u} [SmallCategory I] [IsFiltered I] (D : I ⥤ zc X)
 (b : ∀ i : I, (D.obj i).IsFlasque) : (colimit D).IsFlasque where
 epi {V W} r := by
  rw [aE]; intro s; let eW := q5 D W.unop
  obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit
   (isColimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{u}) (colimit.isColimit _))
   (eW.hom s)
  obtain ⟨y, rfl⟩ := (aE ((D.obj i).obj.map r)).mp ((b i).epi r) x
  refine ⟨(colimit.ι D i).hom.app V y, ?_⟩
  apply (bI eW.hom).1
  have a : (colimit.ι D i).hom.app W ((D.obj i).obj.map r y) =
   (colimit D).obj.map r ((colimit.ι D i).hom.app V y) :=
   congr(($((colimit.ι D i).hom.naturality r)).hom y)
  rw [← a, ι_noetherianFilteredColimitIso_apply]; exact hx
private lemma vq {I : Type u} [SmallCategory I]
 {C : Type*} [Category.{u} C] [Abelian C] [EnoughInjectives C] [HasProducts.{u} C]
 (D : I ⥤ C) :
 ∃ (R : I ⥤ C) (ι : D ⟶ R), Injective R ∧ (∀ i : I, Injective (R.obj i)) ∧ Mono ι := by
 let J : I → C := fun k ↦ Injective.under (D.obj k)
 have hJ : ∀ k : I, Injective (J k) := fun k ↦ inferInstance
 let j : ∀ k : I, D.obj k ⟶ J k := fun k ↦ Injective.ι (D.obj k)
 let Rk (k : I) : I ⥤ C :=
  { obj := fun i ↦ ∏ᶜ (fun _ : (i ⟶ k) ↦ J k)
    map := fun {i1 i2} u ↦ Pi.lift (fun f ↦ Pi.π (fun _ : (i1 ⟶ k) ↦ J k) (u ≫ f))
    map_id := fun _ ↦ Pi.hom_ext _ _ (fun f ↦ by simp)
    map_comp := fun _ _ ↦ Pi.hom_ext _ _ (fun f ↦ by simp) }
 have c : ∀ k : I, Injective (Rk k) := fun k ↦
  { factors := fun {F G} g f hf ↦ by
     have _ : Injective (J k) := hJ k
     have _ : Mono (f.app k) := (NatTrans.mono_iff_mono_app f).mp hf k
     let h₀ : G.obj k ⟶ J k :=
      Injective.factorThru (g.app k ≫ Pi.π (fun _ : (k ⟶ k) ↦ J k) (𝟙 k)) (f.app k)
     have l : f.app k ≫ h₀ = g.app k ≫ Pi.π (fun _ : (k ⟶ k) ↦ J k) (𝟙 k) :=
      Injective.comp_factorThru _ _
     refine ⟨{ app := fun i ↦ Pi.lift (fun u ↦ G.map u ≫ h₀)
               naturality := fun _ _ v ↦ Pi.hom_ext _ _ (fun u ↦ by
                simp only [Rk, Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app,
                 Functor.map_comp]) }, ?_⟩
     ext i : 2
     refine Pi.hom_ext _ _ fun u ↦ ?_
     simp only [NatTrans.comp_app, Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
     rw [← NatTrans.naturality_assoc, l]
     have hn := g.naturality u =≫ Pi.π (fun _ : (k ⟶ k) ↦ J k) (𝟙 k)
     simp only [Rk, Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app, Category.comp_id] at hn
     exact hn
  }
 let R : I ⥤ C :=
  { obj := fun i ↦ ∏ᶜ (fun k : I ↦ (Rk k).obj i)
    map := fun u ↦ Pi.lift (fun k ↦ Pi.π _ k ≫ (Rk k).map u)
    map_id := fun _ ↦ Pi.hom_ext _ _ (fun k ↦ by simp)
    map_comp := fun _ _ ↦ Pi.hom_ext _ _ (fun k ↦ by simp) }
 have d : Injective R :=
  { factors := fun {F G} g f hf ↦ by
     let gk : ∀ k : I, F ⟶ Rk k := fun k ↦
      { app := fun i ↦ g.app i ≫ Pi.π (fun k' ↦ (Rk k').obj i) k
        naturality := fun _ _ u ↦ by
         simp only [R, Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app, g.naturality_assoc] }
     let hk : ∀ k : I, G ⟶ Rk k := fun k ↦
      let _ := c k
      Injective.factorThru (gk k) f
     have n : ∀ k : I, f ≫ hk k = gk k := fun k ↦ let _ := c k
      Injective.comp_factorThru (gk k) f
     refine ⟨{ app := fun i ↦ Pi.lift (fun k ↦ (hk k).app i)
               naturality := fun _ _ u ↦ Pi.hom_ext _ _ (fun k ↦ by
                simp [R, (hk k).naturality u]) }, ?_⟩
     ext i : 2
     refine Pi.hom_ext _ _ fun k ↦ ?_
     simpa [gk] using congrArg (fun η ↦ η.app i) (n k) }
 have b : ∀ {α : Type u} (F : α → C), (∀ a, Injective (F a)) → Injective (∏ᶜ F) := fun F hF ↦
  { factors := fun g m hm ↦ ⟨Pi.lift fun a ↦ let _ := hF a; Injective.factorThru (g ≫ Pi.π F a) m,
     Pi.hom_ext _ _ fun a ↦ by
      let _ := hF a
      simp only [Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app,
       Injective.comp_factorThru]⟩ }
 have o : ∀ i : I, Injective (R.obj i) := fun i ↦ b _ fun k ↦ b _ fun _ ↦ hJ k
 let ι : D ⟶ R :=
  { app := fun i ↦ Pi.lift (fun k ↦ Pi.lift (fun u ↦ D.map u ≫ j k))
    naturality := fun _ _ u ↦ Pi.hom_ext _ _ (fun k ↦ Pi.hom_ext _ _ (fun v ↦ by simp [R, Rk])) }
 have hι : Mono ι := by
  rw [NatTrans.mono_iff_mono_app]; intro i
  have e : ι.app i ≫ Pi.π _ i ≫ Pi.π (fun _ : (i ⟶ i) ↦ J i) (𝟙 i) = j i := by
   simp [ι]
  have _ : Mono (ι.app i ≫ Pi.π _ i ≫ Pi.π (fun _ : (i ⟶ i) ↦ J i) (𝟙 i)) := by
   rw [e]; exact inferInstanceAs (Mono (Injective.ι (D.obj i)))
  exact mono_of_mono (ι.app i) (Pi.π _ i ≫ Pi.π (fun _ : (i ⟶ i) ↦ J i) (𝟙 i))
 exact ⟨R, ι, d, o, hι⟩
private lemma va {X : TopCat.{u}}
 [NoetherianSpace X] (U : Opens X) {I : Type u} [SmallCategory I] [IsFiltered I] :
 ∀ (q : ℕ) (D : I ⥤ zc X), (∀ i : I, Subsingleton (Ext (zq U (za X)) (D.obj i) q)) →
  Subsingleton (Ext (zq U (za X)) (colimit D) q)
 | 0, D, h => by
  refine sI fun a b ↦ ?_
  rw [← sZ]; apply Ext.addEquiv₀.injective
  rw [mZ]; apply (zR U (colimit D)).injective
  rw [mZ]; apply sE
  set s := zR U (colimit D) (Ext.addEquiv₀ (a - b)); let eT := q5 D ⊤; let eU := q5 D U
  obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit
   (isColimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{u}) (colimit.isColimit _))
   (eT.hom s.1)
  have hxs : (colimit.ι D i).hom.app (op ⊤) x = s.1 := (bI eT.hom).1
   ((ι_noetherianFilteredColimitIso_apply D ⊤ i x).trans hx)
  have hcol0 : colimit.ι ((D ⋙ TopCat.Sheaf.forget _ _) ⋙ (evaluation _ _).obj (op U)) i
   ((D.obj i).obj.map (oL (lTp : U ≤ ⊤)).op x) =
   colimit.ι ((D ⋙ TopCat.Sheaf.forget _ _) ⋙ (evaluation _ _).obj (op U)) i 0 := by
   rw [mZ, ← ι_noetherianFilteredColimitIso_apply D U i]
   have hn : (colimit.ι D i).hom.app (op U) ((D.obj i).obj.map (oL (lTp : U ≤ ⊤)).op x) =
    (colimit D).obj.map (oL (lTp : U ≤ ⊤)).op ((colimit.ι D i).hom.app (op ⊤) x) :=
    congr(($((colimit.ι D i).hom.naturality (oL (lTp : U ≤ ⊤)).op)).hom x)
   change eU.hom ((colimit.ι D i).hom.app (op U) _) = 0; rw [hn, hxs, s.2, mZ]
  obtain ⟨k, u, n⟩ := (Types.FilteredColimit.isColimit_eq_iff'
   (isColimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{u})
    (colimit.isColimit _)) _ _).mp hcol0
  let xk : qb U (D.obj k) := ⟨(D.map u).hom.app (op ⊤) x, by
   have hn : (D.map u).hom.app (op U) ((D.obj i).obj.map (oL (lTp : U ≤ ⊤)).op x) =
    (D.obj k).obj.map (oL (lTp : U ≤ ⊤)).op ((D.map u).hom.app (op ⊤) x) :=
    congr(($((D.map u).hom.naturality (oL (lTp : U ≤ ⊤)).op)).hom x)
   exact hn.symm.trans (n.trans (mZ ((D.map u).hom.app (op U)).hom))⟩
  have _ : Subsingleton (Ext (zq U (za X)) (D.obj k) 0) := h k
  have m : Subsingleton (qb U (D.obj k)) := (Ext.addEquiv₀.trans (zR U (D.obj k))).symm.subsingleton
  have p : xk.1 = 0 := cA Subtype.val (m.elim xk 0); change s.1 = 0
  have hw : (D.map u).hom.app (op ⊤) ≫ (colimit.ι D k).hom.app (op ⊤) =
   (colimit.ι D i).hom.app (op ⊤) :=
   cA (fun η ↦ η.hom.app (op ⊤)) (colimit.w D u)
  rw [← hxs, ← congr(($hw).hom x)]; change (colimit.ι D k).hom.app (op ⊤) xk.1 = 0; rw [p, mZ]
 | 1, D, h => by
  obtain ⟨J, ι, _, l, _⟩ := vq D; let S := sMk ι (cP ι) (cC ι)
  have hS : S.ShortExact := { exact := xCk ι }
  have hJfl : ∀ i : I, (J.obj i).IsFlasque := fun i ↦ let _ := l i; q7 (J.obj i)
  have _ : (colimit J).IsFlasque := vm J hJfl
  have hScol : (S.map (colim (J := I) (C := zc X))).ShortExact := hS.map_of_exact colim
  set CZ := zq U (za X); refine sI fun a b ↦ ?_
  rw [← sZ]
  have v : (a - b).comp (Ext.mk₀ (colim.map S.f)) (aZr 1) = 0 := (qO (colimit J) U 0).elim _ _
  obtain ⟨c₀, o⟩ := vS1 CZ hScol (a - b) v rfl
  obtain ⟨c, rfl⟩ := (mBj CZ (colimit S.X₃)).surjective c₀; let sc := zR U (colimit S.X₃) c
  let eT := q5 S.X₃ ⊤; let eU := q5 S.X₃ U
  obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit
   (isColimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{u}) (colimit.isColimit _))
   (eT.hom sc.1)
  have hxs : (colimit.ι S.X₃ i).hom.app (op ⊤) x = sc.1 := (bI eT.hom).1
   ((ι_noetherianFilteredColimitIso_apply S.X₃ ⊤ i x).trans hx)
  have hcol0 : colimit.ι ((S.X₃ ⋙ TopCat.Sheaf.forget _ _) ⋙ (evaluation _ _).obj (op U)) i
   ((S.X₃.obj i).obj.map (oL (lTp : U ≤ ⊤)).op x) =
   colimit.ι ((S.X₃ ⋙ TopCat.Sheaf.forget _ _) ⋙ (evaluation _ _).obj (op U)) i 0 := by
   rw [mZ, ← ι_noetherianFilteredColimitIso_apply S.X₃ U i]
   have hn : (colimit.ι S.X₃ i).hom.app (op U) ((S.X₃.obj i).obj.map (oL (lTp : U ≤ ⊤)).op x) =
    (colimit S.X₃).obj.map (oL (lTp : U ≤ ⊤)).op ((colimit.ι S.X₃ i).hom.app (op ⊤) x) :=
    congr(($((colimit.ι S.X₃ i).hom.naturality (oL (lTp : U ≤ ⊤)).op)).hom x)
   change eU.hom ((colimit.ι S.X₃ i).hom.app (op U) _) = 0; rw [hn, hxs, sc.2, mZ]
  obtain ⟨k, u, n⟩ := (Types.FilteredColimit.isColimit_eq_iff'
   (isColimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{u})
    (colimit.isColimit _)) _ _).mp hcol0
  let xk : qb U (S.X₃.obj k) := ⟨(S.X₃.map u).hom.app (op ⊤) x, by
   have hn : (S.X₃.map u).hom.app (op U) ((S.X₃.obj i).obj.map (oL (lTp : U ≤ ⊤)).op x) =
    (S.X₃.obj k).obj.map (oL (lTp : U ≤ ⊤)).op ((S.X₃.map u).hom.app (op ⊤) x) :=
    congr(($((S.X₃.map u).hom.naturality (oL (lTp : U ≤ ⊤)).op)).hom x)
   exact hn.symm.trans (n.trans (mZ ((S.X₃.map u).hom.app (op U)).hom))⟩
  let ck : CZ ⟶ S.X₃.obj k := (zR U (S.X₃.obj k)).symm xk
  have z : (S.map ((evaluation I (zc X)).obj k)).ShortExact :=
   hS.map_of_exact ((evaluation I (zc X)).obj k)
  obtain ⟨F, t⟩ := vS3 CZ z (Ext.mk₀ ck) rfl ((h k).elim _ _)
  obtain ⟨dk, rfl⟩ := (mBj CZ (J.obj k)).surjective F
  have A : dk ≫ S.g.app k = ck := (mBj _ _).injective ((mKM dk (S.g.app k)).symm.trans t)
  let d : CZ ⟶ colimit J := dk ≫ colimit.ι J k; have B : d ≫ colim.map S.g = c := by
   have h1 : d ≫ colim.map S.g = ck ≫ colimit.ι S.X₃ k := by
    have hι : colimit.ι J k ≫ colim.map S.g = S.g.app k ≫ colimit.ι S.X₃ k := ι_colimMap S.g k
    change (dk ≫ colimit.ι J k) ≫ colim.map S.g = ck ≫ colimit.ι S.X₃ k; rw [cAs, hι, ← cAs, A]
   rw [h1]; apply (zR U (colimit S.X₃)).injective
   rw [yC, aAs]; apply sE
   have hw : (S.X₃.map u).hom.app (op ⊤) ≫ (colimit.ι S.X₃ k).hom.app (op ⊤) =
    (colimit.ι S.X₃ i).hom.app (op ⊤) :=
    cA (fun η ↦ η.hom.app (op ⊤)) (colimit.w S.X₃ u)
   exact (congr(($hw).hom x)).trans hxs
  have h1 : Ext.mk₀ c = (Ext.mk₀ d).comp (Ext.mk₀ (S.map colim).g) (aZr 0) :=
   (cA Ext.mk₀ B.symm).trans (mKM d (S.map colim).g).symm
  have h2 : ((Ext.mk₀ d).comp (Ext.mk₀ (S.map colim).g) (aZr 0)).comp hScol.extClass (zAd 1) =
   (Ext.mk₀ d).comp ((Ext.mk₀ (S.map colim).g).comp hScol.extClass (zAd 1)) (zAd 1) :=
   cA2 (Ext.mk₀ d) (Ext.mk₀ (S.map colim).g) hScol.extClass (zAd 1)
  exact o.symm.trans ((cA (fun e ↦ e.comp hScol.extClass (zAd 1)) h1).trans
   (h2.trans ((cA (fun e ↦ (Ext.mk₀ d).comp e (zAd 1))
    hScol.comp_extClass).trans (mZ ((Ext.mk₀ d).precomp (colimit S.X₁) (zAd 1))))))
 | r + 2, D, h => by
  obtain ⟨J, ι, _, l, _⟩ := vq D; let S := sMk ι (cP ι) (cC ι)
  have hS : S.ShortExact := { exact := xCk ι }
  have hJfl : ∀ i : I, (J.obj i).IsFlasque := fun i ↦ let _ := l i; q7 (J.obj i)
  have _ : (colimit J).IsFlasque := vm J hJfl
  have hScol : (S.map (colim (J := I) (C := zc X))).ShortExact := hS.map_of_exact colim
  have hQ : ∀ i : I, Subsingleton (Ext (zq U (za X)) (S.X₃.obj i) (r + 1)) := by
   intro i; have _ := l i
   have E : (S.map ((evaluation I (zc X)).obj i)).ShortExact :=
    hS.map_of_exact ((evaluation I (zc X)).obj i)
   have j : Subsingleton (Ext (zq U (za X)) (J.obj i) (r + 1)) := sI fun x y ↦
    (eZi x).trans (eZi y).symm
   exact q2 E j (h i)
  have ih := va U (r + 1) S.X₃ hQ; exact yh hScol ih (qO (colimit J) U (r + 1))
private def zy {X : TopCat.{u}} (Y : Set X) : tO Y ⟶ X :=
 TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
private def qJ {X : TopCat.{u}} {Y : Set X} (hY : IsClosed Y) (W : Opens (tO Y)) : Opens X :=
 ⟨(Subtype.val '' ((W : Set Y)ᶜ))ᶜ,
  (hY.isClosedEmbedding_subtypeVal.isClosedMap _ W.2.isClosed_compl).isOpen_compl⟩
private lemma ys {X : TopCat.{u}} {Y : Set X} (hY : IsClosed Y)
 {W : Opens (tO Y)} {y : Y} (hy : y ∈ W) : (y : X) ∈ qJ hY W :=
 fun ⟨_, hz, hzy⟩ ↦ hz (sE hzy ▸ hy)
private lemma qT {X : TopCat.{u}} {Y : Set X} (hY : IsClosed Y)
 (W : Opens (tO Y)) : (Opens.map (zy Y)).obj (qJ hY W) = W :=
 Opens.ext (Set.ext fun z ↦ ⟨fun h ↦ xC fun hz ↦ h ⟨z, hz, rfl⟩,
  fun hz ⟨_, hz', heq⟩ ↦ hz' (sE heq ▸ hz)⟩)
private def yY {X : TopCat.{u}} {Y : Set X} (hY : IsClosed Y) (G : zc (tO Y)) (y : tO Y) :
 G.presheaf.stalk y ⟶ ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)).obj G).presheaf.stalk
  (y : X) :=
 colimit.desc ((inclusion (X := tO Y) y).op ⋙ G.presheaf)
  { pt := ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)).obj G).presheaf.stalk (y : X)
    ι :=
     { app := fun W ↦ G.obj.map (eH (qT hY W.unop.1)).op ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u}
         (zy Y)).obj G).presheaf.germ
         (qJ hY W.unop.1) (y : X) (ys hY W.unop.2)
       naturality := fun {W1 W2} i ↦ by
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
         Functor.const_obj_map, Category.comp_id]
        have h21 : qJ hY W2.unop.1 ≤ qJ hY W1.unop.1 :=
         fun _ hx ⟨z, hz, hzx⟩ ↦ hx ⟨z, fun hz2 ↦ hz (i.unop.le hz2), hzx⟩
        have hgr := TopCat.Presheaf.germ_res'
         ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)).obj G).presheaf
         (oL h21).op (y : X) (ys hY W2.unop.2)
        have hm : G.presheaf.map ((inclusion (X := tO Y) y).op.map i) ≫
         G.obj.map (eH (qT hY W2.unop.1)).op =
         G.obj.map (eH (qT hY W1.unop.1)).op ≫ G.obj.map ((Opens.map (zy Y)).map (oL h21)).op :=
         (G.obj.map_comp _ _).symm.trans (G.obj.map_comp (eH (qT hY W1.unop.1)).op
          ((Opens.map (zy Y)).map (oL h21)).op)
        exact (cAs _ _ _).symm.trans ((cA (· ≫ _) hm).trans
         ((cAs _ _ _).trans (cA (_ ≫ ·) hgr))) } }
private def zU {X : TopCat.{u}} {Y : Set X} (hY : IsClosed Y) (G : zc (tO Y)) (y : tO Y) :
 ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)).obj G).presheaf.stalk (y : X) ≅
  G.presheaf.stalk y where
 hom := TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} (zy Y) G.presheaf y
 inv := yY hY G y
 hom_inv_id := xS _ fun V hyV ↦ by
  have hsp := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u}
   (zy Y) G.obj V y hyV
  refine (cAs _ _ _).symm.trans ((cA (· ≫ _) hsp).trans ?_)
  rw [cId]; let WY : Opens (tO Y) := (Opens.map (zy Y)).obj V
  have hd : G.presheaf.germ WY y hyV ≫ yY hY G y = G.obj.map (eH (qT hY WY)).op ≫
   ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)).obj G).presheaf.germ
    (qJ hY WY) (y : X) (ys hY hyV) :=
   colimit.ι_desc (F := (inclusion (X := tO Y) y).op ⋙ G.obj) _
    (op (⟨WY, hyV⟩ : OpenNhds (X := tO Y) y))
  have hVV' : V ≤ qJ hY ((Opens.map (zy Y)).obj V) :=
   fun _ hx ⟨z, hz, hzx⟩ ↦ hz (show (z : X) ∈ V from hzx.symm ▸ hx)
  have hgrV := TopCat.Presheaf.germ_res'
   ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)).obj G).presheaf
   (oL hVV').op (y : X) hyV
  refine hd.trans ((cA (_ ≫ ·) hgrV.symm).trans ((cAs _ _ _).symm.trans ?_))
  have hmap : G.obj.map (eH (qT hY ((Opens.map (zy Y)).obj V))).op ≫
   G.obj.map ((Opens.map (zy Y)).map (oL hVV')).op = 𝟙 _ :=
   (G.obj.map_comp _ _).symm.trans (G.obj.map_id _)
  exact (cA (· ≫ _) hmap).trans (iCp _)
 inv_hom_id := xS _ fun W hyW ↦ by
  have hd : G.presheaf.germ W y hyW ≫ yY hY G y = _ :=
   colimit.ι_desc (F := (inclusion (X := tO Y) y).op ⋙ G.obj) _
    (op (⟨W, hyW⟩ : OpenNhds (X := tO Y) y))
  have hsp := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u}
   (zy Y) G.obj (qJ hY W) y (ys hY hyW)
  refine (cAs _ _ _).symm.trans ((cA (· ≫ _) hd).trans
   ((cAs _ _ _).trans ((cA (_ ≫ ·) hsp).trans ?_)))
  rw [cId]; exact TopCat.Presheaf.germ_res' G.presheaf (eH (qT hY W)).op y (ys hY hyW)
private lemma yR {X : TopCat.{u}} {Y : Set X} (hY : IsClosed Y)
 {G1 G2 : zc (tO Y)} (φ : G1 ⟶ G2) (y : tO Y) :
 (sF (y : X)).map ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)).map φ).hom ≫
  (zU hY G2 y).hom =
 (zU hY G1 y).hom ≫ (sF y).map φ.hom :=
 xS _ fun V hyV ↦ by
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ V (y : X) hyV
   ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)).map φ).hom
  have h2 := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u}
   (zy Y) G2.obj V y hyV
  have h3 := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u}
   (zy Y) G1.obj V y hyV
  have h4 := TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map (zy Y)).obj V) y hyV φ.hom
  dsimp only [zU]
  exact (cAs _ _ _).symm.trans ((cA (· ≫ _) h1).trans ((cAs _ _ _).trans ((cA (_ ≫ ·) h2).trans
   (h4.symm.trans ((cA (· ≫ _) h3.symm).trans (cAs _ _ _))))))
private lemma yW {X : TopCat.{u}} {Y : Set X} (hY : IsClosed Y)
 (G : zc (tO Y)) {x : X} (hx : x ∉ Y) :
 IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat.{u}
  (zy Y)).obj G).presheaf.stalk x) := by
 let V : Opens X := ⟨Yᶜ, hY.isOpen_compl⟩; rw [aZ]; refine sI fun a b ↦ ?_
 rw [← sZ]
 obtain ⟨W, e, s, hs⟩ := xG
  ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)).obj G).presheaf (a - b)
 rw [← hs, ← gR ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)).obj G).presheaf
  (oL (iL : W ⊓ V ≤ W)) x ⟨e, hx⟩ s]
 have c : (Opens.map (zy Y)).obj (W ⊓ V) = ⊥ :=
  Opens.ext (Set.ext fun z ↦ ⟨fun hz ↦ absurd z.2 hz.2, False.elim⟩)
 have d := aZ.mp (ww G c); exact (cA _ (d.elim _ 0)).trans (mZ _)
private lemma wN {X : TopCat.{u}} {Y : Set X} (hY : IsClosed Y) : PreservesFiniteColimits
 (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)) := by
 let pf := TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)
 have _ : pf.Additive := { map_add := rfl }; have o : pf.PreservesHomology := by
  refine (pf.exact_tfae.out 0 2).mp fun S hS ↦ ?_
  have k : (S.map pf).Exact := by
   rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]; intro x; by_cases hx : x ∈ Y
   · let y : tO Y := ⟨x, hx⟩
     let e : S.map (pf ⋙ TopCat.Sheaf.forget _ _ ⋙
      sF x) ≅
      S.map (TopCat.Sheaf.forget _ _ ⋙ sF y) :=
      ShortComplex.isoMk (zU hY S.X₁ y) (zU hY S.X₂ y) (zU hY S.X₃ y)
       (by dsimp; exact (yR hY S.f y).symm)
       (by dsimp; exact (yR hY S.g y).symm)
     exact ShortComplex.exact_of_iso e.symm
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS.exact y)
   · exact ShortComplex.exact_of_isZero_X₂ _ (yW hY S.X₂ hx)
  have _ : Mono S.f := hS.mono_f; have d : Mono (pf.map S.f) := Functor.map_mono pf S.f
  have i : Epi (pf.map S.g) := by
   have _ : Epi S.g := hS.epi_g; refine yj (pf.map S.g) ?_
   rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]; intro x
   let a := sFg X ⋙
    sF x
   let c : a.obj (cokernel (pf.map S.g)) ≅ cokernel (a.map (pf.map S.g)) :=
    (asIso (cokernelComparison (pf.map S.g) a)).symm
   by_cases hx : x ∈ Y
   · let y : tO Y := ⟨x, hx⟩
     have _ : Epi ((sF y).map S.g.hom) := Functor.map_epi (sFg (tO Y) ⋙ sF y) S.g
     have l : a.map (pf.map S.g) ≫ (zU hY S.X₃ y).hom = (zU hY S.X₂ y).hom ≫ (sF y).map S.g.hom :=
      yR hY S.g y
     have m : Epi (zU hY S.X₂ y).hom := IsIso.epi_of_iso (zU hY S.X₂ y).hom
     have n : Epi (zU hY S.X₃ y).inv := IsIso.epi_of_iso (zU hY S.X₃ y).inv
     have j : Epi ((sF y).map S.g.hom) := inferInstance
     have b :
      Epi (a.map (pf.map S.g) ≫ (zU hY S.X₃ y).hom) := by
      rw [l]
      exact ⟨fun u v h ↦ j.left_cancellation u v (m.left_cancellation _ _
       ((cAs _ _ _).symm.trans (h.trans (cAs _ _ _))))⟩
     let e3 := zU hY S.X₃ y
     have _ : Epi (a.map (pf.map S.g)) := ⟨fun u v huv ↦ n.left_cancellation u v
      (b.left_cancellation (e3.inv ≫ u) (e3.inv ≫ v) ((cAs _ _ _).trans
       ((cA (_ ≫ ·) (e3.hom_inv_id_assoc u)).trans
        (huv.trans ((cA (_ ≫ ·) (e3.hom_inv_id_assoc v)).symm.trans (cAs _ _ _).symm)))))⟩
     have hz : IsZero (cokernel (a.map (pf.map S.g))) :=
      (IsZero.iff_id_eq_zero _).mpr ((cEp (cP _)).mp (by
       rw [cId, cZr]; exact (cEp (a.map (pf.map S.g))).mp (by rw [cC, cZr])))
     exact hz.of_iso c
   · have hz := yW hY S.X₃ hx
     have h0 : IsZero (cokernel (a.map (pf.map S.g))) :=
      (IsZero.iff_id_eq_zero _).mpr ((cEp (cP _)).mp (hz.eq_of_src _ _))
     exact h0.of_iso c
  exact { exact := k, mono_f := d, epi_g := i }
 exact pf.preservesFiniteColimits_of_preservesHomology
private lemma yJ {X : TopCat.{u}} {Y : Set X}
 (hY : IsClosed Y) (U : Opens X) :
 ∀ (q : ℕ) (G : zc (tO Y)), Subsingleton (Ext (zq ((Opens.map (zy Y)).obj U) (za (tO Y))) G q) →
  Subsingleton (Ext (zq U (za X))
   ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)).obj G) q) := by
 let pf := TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)
 let UY : Opens (tO Y) := (Opens.map (zy Y)).obj U; have _ : pf.Additive := { map_add := rfl }
 have _ : PreservesFiniteColimits pf := wN hY
 let h (G : zc (tO Y)) :
  qb U (pf.obj G) ≃+ qb UY G :=
  { toFun := fun s ↦ ⟨s.1, s.2⟩
    invFun := fun s ↦ ⟨s.1, s.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }
 intro q; induction q with
 | zero =>
  intro G h0
  have _ : Subsingleton (qb UY G) := let _ := h0
   (Ext.addEquiv₀.trans (zR UY G)).symm.subsingleton
  exact (Ext.addEquiv₀.trans ((zR U (pf.obj G)).trans (h G))).subsingleton
 | succ q ih =>
  intro G hq; obtain ⟨J, _, ι, _⟩ := (yn (tO Y)).presentation G
  have _ : J.IsFlasque := q7 J; have _ : TopCat.Sheaf.IsFlasque (pf.obj J) := inferInstance
  let S := sMk ι (cP ι) (cC ι); have hS : S.ShortExact := { exact := xCk ι }
  have i : (S.map pf).ShortExact := hS.map_of_exact pf; cases q with
  | zero =>
   refine sI fun a b ↦ ?_
   rw [← sZ]
   have h0 : (a - b).comp (Ext.mk₀ (S.map pf).f) (aZr 1) = 0 := (qO (pf.obj J) U 0).elim _ _
   obtain ⟨c₀, k⟩ := vS1 _ i (a - b) h0 rfl; obtain ⟨c, rfl⟩ := (mBj _ _).surjective c₀
   let sc : qb UY S.X₃ := h S.X₃ (zR U _ c); let cY := (zR UY S.X₃).symm sc
   obtain ⟨o, l⟩ := vS3 _ hS (Ext.mk₀ cY) rfl (hq.elim _ _)
   obtain ⟨dY, rfl⟩ := (mBj _ J).surjective o
   have m : dY ≫ S.g = cY := (mBj _ _).injective ((mKM dY S.g).symm.trans l)
   let d := (zR U (pf.obj J)).symm
    ((h J).symm (zR UY J dY))
   have n : d ≫ pf.map S.g = c := by
    apply (zR U (pf.obj S.X₃)).injective
    rw [yC U d (pf.map S.g), aAs]; apply sE
    have j := cA Subtype.val (yC UY dY S.g); rw [m, aAs] at j; exact j.symm
   have h1 : Ext.mk₀ c = (Ext.mk₀ d).comp (Ext.mk₀ (S.map pf).g) (aZr 0) :=
    (cA Ext.mk₀ n.symm).trans (mKM d (S.map pf).g).symm
   have h2 : ((Ext.mk₀ d).comp (Ext.mk₀ (S.map pf).g) (aZr 0)).comp i.extClass (zAd 1) =
    (Ext.mk₀ d).comp ((Ext.mk₀ (S.map pf).g).comp i.extClass (zAd 1)) (zAd 1) :=
    cA2 (Ext.mk₀ d) (Ext.mk₀ (S.map pf).g) i.extClass (zAd 1)
   exact k.symm.trans ((cA (fun e ↦ e.comp i.extClass (zAd 1)) h1).trans
    (h2.trans ((cA (fun e ↦ (Ext.mk₀ d).comp e (zAd 1))
     i.comp_extClass).trans (mZ ((Ext.mk₀ d).precomp (pf.obj G) (zAd 1))))))
  | succ r =>
   have hQ : Subsingleton (Ext (zq UY (za (tO Y))) S.X₃ (r + 1)) := q2 hS
    (sI fun x y ↦ (eZi x).trans (eZi y).symm) hq
   exact yh i (ih S.X₃ hQ) (qO (pf.obj J) U (r + 1))
private lemma yM {X : TopCat.{u}} {Y : Set X}
 (hY : IsClosed Y) (F : zc X) (d : ∀ x : X, x ∉ Y → IsZero (F.presheaf.stalk x)) :
 ∃ G : zc (tO Y), Nonempty (F ≅ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (zy Y)).obj G) := by
 let f := zy Y
 let b : TopCat.Presheaf AddCommGrpCat.{u} (tO Y) :=
  (TopCat.Presheaf.pullback AddCommGrpCat.{u} f).obj F.obj
 let G : zc (tO Y) :=
  (pH (grothendieckTopology (tO Y)) AddCommGrpCat.{u}).obj b
 let iPre : b ⟶ G.obj :=
  tS (grothendieckTopology (tO Y)) b
 let η : F ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj G :=
  { hom := (TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F.obj ≫
     (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map iPre }
 have _ : IsIso η := by
  refine (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso η).mpr fun x ↦ ?_
  by_cases hx : x ∈ Y
  · let y : tO Y := ⟨x, hx⟩; have g : IsIso ((sF y).map iPre) := (zr b y).isIso_hom
    let pHom : F.presheaf.stalk x ⟶ b.stalk y :=
     TopCat.Presheaf.stalkPullbackHom AddCommGrpCat.{u} f F.obj y
    have e : IsIso pHom := (TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} f F.obj y).isIso_hom
    let pfHom := (zU hY G y).hom; have c : IsIso pfHom := (zU hY G y).isIso_hom
    have i : (sF x).map η.hom ≫ pfHom = pHom ≫ (sF y).map iPre := xS _ fun V hxV ↦ by
     have h1 := TopCat.Presheaf.stalkFunctor_map_germ V x hxV η.hom
     have h2 := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u} f G.obj V y hxV
     have h3 := TopCat.Presheaf.germ_stalkPullbackHom AddCommGrpCat.{u} f F.obj y V hxV
     have h4 : b.germ ((Opens.map f).obj V) y hxV ≫ (sF y).map iPre =
      iPre.app (op ((Opens.map f).obj V)) ≫ G.presheaf.germ ((Opens.map f).obj V) y hxV :=
      TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map f).obj V) y hxV iPre
     have hη : η.hom.app (op V) =
      ((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app
       F.obj).app (op V) ≫ iPre.app (op ((Opens.map f).obj V)) := rfl
     exact (cAs _ _ _).symm.trans ((cA (· ≫ _) h1).trans ((cAs _ _ _).trans ((cA (_ ≫ ·) h2).trans
      ((cA (· ≫ _) hη).trans ((cAs _ _ _).trans ((cA (_ ≫ ·) h4.symm).trans ((cAs _ _ _).symm.trans
       ((cA (· ≫ _) h3.symm).trans (cAs _ _ _)))))))))
    have a : IsIso
     ((sF x).map η.hom ≫ pfHom) := by
     rw [i]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ e g
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ ((sF x).map η.hom) pfHom c a
  · exact iZo _ (d x hx).isoZero (yW hY G hx).isoZero
 exact ⟨G, ⟨asIso η⟩⟩
private lemma vu (X : TopCat.{u}) [IrreducibleSpace X] :
 (za X).IsFlasque := by
 let A := aO (ULift.{u} ℤ)
 let F : zc X :=
  { obj :=
     { obj := fun V ↦ aO (PLift (V.unop ≠ ⊥) → ULift.{u} ℤ)
       map := fun {V W} i ↦ aH
        { toFun := fun s hW ↦ s ⟨fun hV ↦ hW.down (le_bot_iff.mp (hV ▸ i.unop.le))⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
       map_id := fun _ ↦ rfl
       map_comp := fun _ _ ↦ rfl }
    property := show TopCat.Presheaf.IsSheaf _ by
     rw [uG]; intro ι W sf hsf; by_cases d : iSup W = ⊥
     · refine ⟨0, fun a ↦ fX fun ⟨ha⟩ ↦ absurd (le_bot_iff.mp (d ▸ le_iSup W a)) ha,
        fun g _ ↦ fX fun ⟨h⟩ ↦ absurd d h⟩
     · have C : ∃ a : ι, W a ≠ ⊥ := by
        by_contra m
        exact d (le_bot_iff.mp (iSup_le fun a ↦ le_bot_iff.mpr (xC fun hne ↦ m ⟨a, hne⟩)))
       obtain ⟨a0, c⟩ := C
       have o : ∀ (b : ι) (hb : W b ≠ ⊥), sf b ⟨hb⟩ = sf a0 ⟨c⟩ := fun b hb ↦ by
        have f : (W a0 : Set X).Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ c (Opens.ext he)
        have j : (W b : Set X).Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ hb (Opens.ext he)
        obtain ⟨z, _, K, L⟩ :=
         (PreirreducibleSpace.isPreirreducible_univ (X := X)) (W b) (W a0) (W b).2 (W a0).2
          ⟨j.choose, trivial, j.choose_spec⟩ ⟨f.choose, trivial, f.choose_spec⟩
        have D : W b ⊓ W a0 ≠ ⊥ := fun h ↦
         False.elim (by have h' : z ∈ (⊥ : Opens X) := h ▸ ⟨K, L⟩; exact h')
        exact cF (hsf b a0) ⟨D⟩
       exact ⟨fun _ ↦ sf a0 ⟨c⟩, fun b ↦ fX fun ⟨hb⟩ ↦ (o b hb).symm,
        fun g hg ↦ fX fun _ ↦ cF (hg a0) ⟨c⟩⟩ }
 have p : F.IsFlasque :=
  { epi := fun {V W} i ↦ by
     rw [aE]; intro s; by_cases hW : W.unop = ⊥
     · exact ⟨(0 : PLift (V.unop ≠ ⊥) → ULift.{u} ℤ), fX fun ⟨h⟩ ↦ absurd hW h⟩
     · exact ⟨fun _ ↦ s ⟨hW⟩, fX fun _ ↦ rfl⟩ }
 let P : TopCat.Presheaf AddCommGrpCat.{u} X := (Functor.const _).obj A
 let α : P ⟶ F.obj :=
  { app := fun _ ↦ aH
     { toFun := fun a _ ↦ a, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    naturality := fun _ _ _ ↦ rfl }
 let φ : za X ⟶ F :=
  ((sA (grothendieckTopology X) AddCommGrpCat.{u}).homEquiv P F).symm α
 have _ : IsIso φ := by
  refine (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso φ).mpr fun x ↦ ?_
  have q : ∀ {V : Opens X}, x ∈ V → V ≠ ⊥ :=
   fun hxV h ↦ by have h' : x ∈ (⊥ : Opens X) := h ▸ hxV; exact h'
  let fF : F.presheaf.stalk x ⟶ A :=
   colimit.desc ((oIn x).op ⋙ F.presheaf)
    { pt := A
      ι :=
       { app := fun V ↦ aH
          { toFun := fun s ↦ s ⟨q V.unop.2⟩
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
         naturality := fun _ _ _ ↦ rfl } }
  have E : IsIso fF := ⟨α.app (op ⊤) ≫ F.presheaf.germ ⊤ x trivial,
   xS _ fun V hxV ↦ by
    simp only [Category.comp_id, ← Category.assoc]
    have hd : F.presheaf.germ V x hxV ≫ fF = _ :=
     colimit.ι_desc (F := (oIn x).op ⋙ F.obj) _ (op (⟨V, hxV⟩ : OpenNhds x))
    rw [hd, ← TopCat.Presheaf.germ_res' F.presheaf (homOfLE (lTp : V ≤ ⊤)).op x hxV, ← cAs]; rfl,
   by
    have hd : F.presheaf.germ ⊤ x trivial ≫ fF = _ := colimit.ι_desc (F := (oIn x).op ⋙ F.obj) _
     (op (⟨⊤, trivial⟩ : OpenNhds x))
    rw [cAs, hd]; rfl⟩
  let gZ : A ⟶ (za X).presheaf.stalk x :=
   (tS _ P).app (op ⊤) ≫ (za X).presheaf.germ ⊤ x trivial
  have hα : (tS _ P).app (op ⊤) ≫ φ.hom.app (op ⊤) = α.app (op ⊤) := cA (fun η ↦ η.app (op ⊤))
   (((sA _ AddCommGrpCat.{u}).homEquiv P F).apply_symm_apply α)
  have k : gZ ≫ (sF x).map φ.hom ≫ fF = 𝟙 A := by
   have hd : F.presheaf.germ ⊤ x trivial ≫ fF = _ := colimit.ι_desc (F := (oIn x).op ⋙ F.obj) _
    (op (⟨⊤, trivial⟩ : OpenNhds x))
   have G : (za X).presheaf.germ ⊤ x trivial ≫ (sF x).map φ.hom =
    φ.hom.app (op ⊤) ≫ F.presheaf.germ ⊤ x trivial :=
    TopCat.Presheaf.stalkFunctor_map_germ ⊤ x trivial φ.hom
   have r : (za X).presheaf.germ ⊤ x trivial ≫ ((sF x).map φ.hom ≫ fF) =
    φ.hom.app (op ⊤) ≫ (F.presheaf.germ ⊤ x trivial ≫ fF) :=
    (cAs _ _ _).symm.trans ((cA (· ≫ fF) G).trans (cAs _ _ _))
   exact (cAs _ _ _).trans ((cA (_ ≫ ·) r).trans ((cAs _ _ _).symm.trans
    ((congrArg₂ (· ≫ ·) hα hd).trans (by rfl))))
  have _ : Epi gZ := by
   rw [aE]; intro a; obtain ⟨V, hxV, n, hn⟩ := P.exists_germ_eq ((zr P x).inv a); refine ⟨n, ?_⟩
   have t : (zr P x).hom (P.germ V x hxV n) = (za X).presheaf.germ V x hxV
    ((tS (grothendieckTopology X) P).app (op V) n) :=
    (congr(($(yb P x)).hom (P.germ V x hxV n))).trans (sM V x hxV (tS (grothendieckTopology X) P) n)
   have ha : a = (za X).presheaf.germ V x hxV ((tS (grothendieckTopology X) P).app (op V) n) :=
    (congr(($((zr P x).inv_hom_id)).hom a)).symm.trans ((cA (zr P x).hom hn.symm).trans t)
   have H := TopCat.Presheaf.germ_res' (za X).presheaf (oL (lTp : V ≤ ⊤)).op x hxV
   have hnat := ((tS (grothendieckTopology X) P).naturality (oL (lTp : V ≤ ⊤)).op).symm
   have l : (tS _ P).app (op ⊤) ≫ (za X).obj.map (oL (lTp : V ≤ ⊤)).op = (tS _ P).app (op V) :=
    hnat.trans (iCp _)
   have w : gZ = (tS _ P).app (op V) ≫ (za X).presheaf.germ V x hxV :=
    (cA (_ ≫ ·) H.symm).trans ((cAs _ _ _).symm.trans (cA (· ≫ _) l))
   exact (congr(($w).hom n)).trans ha.symm
  have _ : IsIso gZ := ⟨(sF x).map φ.hom ≫ fF, k, (cEp gZ).mp (by
   rw [cId]; exact (cAs gZ _ _).symm.trans ((cA (· ≫ gZ) k).trans (iCp gZ)))⟩
  have _ : IsIso (gZ ≫ (sF x).map φ.hom ≫ fF) := by
   rw [k]; infer_instance
  have h2 : IsIso ((sF x).map φ.hom ≫ fF) := iCl gZ _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ ((sF x).map φ.hom) fF E h2
 let e : za X ≅ F := asIso φ
 exact
  { epi := fun {V W} i ↦ by
     have hnat : (za X).obj.map i ≫ e.hom.hom.app W = e.hom.hom.app V ≫ F.obj.map i :=
      e.hom.hom.naturality i
     have I : IsIso (e.hom.hom.app V) := ((sFg X ⋙ (evaluation _ _).obj V).mapIso e).isIso_hom
     have _ : Epi (e.hom.hom.app V) := @IsIso.epi_of_iso _ _ _ _ _ I
     have _ : Epi (F.obj.map i) := p.epi i; have J : Epi ((za X).obj.map i ≫ e.hom.hom.app W) := by
      rw [hnat]; exact epi_comp _ _
     have y : e.hom.hom.app W ≫ e.inv.hom.app W = 𝟙 _ := cA (fun η ↦ η.hom.app W) e.hom_inv_id
     have B : e.inv.hom.app W ≫ e.hom.hom.app W = 𝟙 _ := cA (fun η ↦ η.hom.app W) e.inv_hom_id
     have _ : Epi (e.inv.hom.app W) := @IsIso.epi_of_iso _ _ _ _ _ ⟨e.hom.hom.app W, B, y⟩
     exact ⟨fun u v huv ↦ (cEp (e.inv.hom.app W)).mp
      (J.left_cancellation (e.inv.hom.app W ≫ u) (e.inv.hom.app W ≫ v)
       (by simpa only [Category.assoc, reassoc_of% y] using huv))⟩ }
private lemma vI {X : TopCat.{u}} [IrreducibleSpace X]
 {Y : Set X} (hY : IsClosed Y) (a : Y ≠ Set.univ) :
 topologicalKrullDim Y + 1 ≤ topologicalKrullDim X := by
 by_cases e : Y.Nonempty
 · have _ : Nonempty (IrreducibleCloseds Y) := let y₀ : Y := ⟨e.choose, e.choose_spec⟩
    ⟨⟨closure {y₀}, (isIrreducible_singleton (x := y₀)).closure, isClosed_closure⟩⟩
   have _ : Nonempty (IrreducibleCloseds X) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ (X := X), isClosed_univ⟩⟩
   rw [topologicalKrullDim, topologicalKrullDim, Order.krullDim_eq_iSup_length,
    Order.krullDim_eq_iSup_length]
   rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe, ENat.iSup_add, iSup_le_iff]
   intro s
   let mapIC : IrreducibleCloseds Y → IrreducibleCloseds X := fun Z ↦
    ⟨Subtype.val '' Z.carrier, Z.isIrreducible'.image Subtype.val
     continuous_subtype_val.continuousOn, hY.isClosedEmbedding_subtypeVal.isClosedMap _ Z.isClosed'⟩
   have b : StrictMono mapIC := by
    intro Z1 Z2 hlt; refine lNe (Set.image_mono hlt.le) fun heq ↦ hlt.ne ?_
    apply SetLike.ext
    intro y; have d : Subtype.val '' Z1.carrier = Subtype.val '' Z2.carrier := cA SetLike.coe heq
    exact ⟨fun hy ↦ by
     have hm : (y : X) ∈ Subtype.val '' Z2.carrier := d ▸ Set.mem_image_of_mem Subtype.val hy
     obtain ⟨z, hz, f⟩ := hm; exact sE f ▸ hz, fun hy ↦ by
      have hm : (y : X) ∈ Subtype.val '' Z1.carrier := d.symm ▸ Set.mem_image_of_mem Subtype.val hy
      obtain ⟨z, hz, f⟩ := hm; exact sE f ▸ hz⟩
   let sX := s.map mapIC b
   let topIC : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ (X := X),
    isClosed_univ⟩
   have c : sX.last < topIC := by
    refine lNe (Set.subset_univ _) fun heq ↦ a ?_
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : x ∈ (sX.last : Set X) := heq.symm ▸ Set.mem_univ x; obtain ⟨y, _, rfl⟩ := hx
    exact y.2
   exact le_iSup (fun t : LTSeries (IrreducibleCloseds X) ↦ (t.length : ℕ∞)) (sX.snoc topIC c)
 · have _ : IsEmpty (IrreducibleCloseds Y) :=
    ⟨fun Z ↦ e ⟨Z.2.nonempty.choose.1, Z.2.nonempty.choose.2⟩⟩
   have g : topologicalKrullDim Y = ⊥ := Order.krullDim_eq_bot; rw [g]; exact bot_le
private lemma q4 {C : Type*} [Category* C] [Abelian C]
 [HasExt.{u} C] (A B : C) (hB : IsZero B) (q : ℕ) : Subsingleton (Ext A B q) :=
 sI fun a b ↦ by
  have h0 : ∀ e : Ext A B q, e = 0 := fun e ↦ by
   have hid := e.comp_mk₀_id; rw [hB.eq_of_src (𝟙 B) 0, eMz, eCz] at hid; exact hid.symm
  exact (h0 a).trans (h0 b).symm
private def zo (Z : TopCat.{u}) (z : Z) : (za Z).presheaf.stalk z →+ ℤ :=
 let P0 : TopCat.Presheaf AddCommGrpCat.{u} Z :=
  (Functor.const _).obj (aO (ULift.{u} ℤ))
 let pDesc : P0.stalk z ⟶ aO (ULift.{u} ℤ) :=
  colimit.desc ((oIn z).op ⋙ P0)
   { pt := aO (ULift.{u} ℤ)
     ι := { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ by simp [P0] } }
 let zHom : (za Z).presheaf.stalk z ⟶ aO (ULift.{u} ℤ) :=
  (zr P0 z).inv ≫ pDesc
 { toFun := fun a ↦ (zHom a).down
   map_zero' := cA ULift.down (mZ zHom.hom)
   map_add' := fun a b ↦ cA ULift.down (mA zHom.hom a b) }
private lemma qE (Z : TopCat.{u}) (z : Z) :
 Function.Injective (zo Z z) := by
 let P0 : TopCat.Presheaf AddCommGrpCat.{u} Z :=
  (Functor.const _).obj (aO (ULift.{u} ℤ))
 let c : P0.stalk z ⟶ aO (ULift.{u} ℤ) :=
  colimit.desc ((oIn z).op ⋙ P0)
   { pt := aO (ULift.{u} ℤ)
     ι := { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ by simp [P0] } }
 intro a b hab; have d : zo Z z (a - b) = 0 := by rw [sSB, hab, sLf]
 have h1 : c ((zr P0 z).inv (a - b)) = 0 := ULift.ext _ _ d
 obtain ⟨W, e, n, hn⟩ := P0.exists_germ_eq ((zr P0 z).inv (a - b))
 have f : P0.germ W z e ≫ c = 𝟙 _ :=
  colimit.ι_desc (F := (oIn z).op ⋙ P0) _ (op (⟨W, e⟩ : OpenNhds z))
 have g : n = 0 := (congr(($f).hom n)).symm.trans ((cA c hn).trans h1); rw [g, mZ] at hn
 exact sZ.mp ((bI (zr P0 z).inv).1 (hn.symm.trans (mZ _).symm))
private lemma qD (Z : TopCat.{u}) (z : Z) (W : Opens Z) (a : z ∈ W) (k : ℤ) :
 zo Z z ((za Z).presheaf.germ W z a ((tS (grothendieckTopology Z)
  ((Functor.const (Opens Z)ᵒᵖ).obj (aO (ULift.{u} ℤ)))).app (op W) ⟨k⟩)) =
  k := by
 let P0 : TopCat.Presheaf AddCommGrpCat.{u} Z :=
  (Functor.const _).obj (aO (ULift.{u} ℤ))
 let pDesc : P0.stalk z ⟶ aO (ULift.{u} ℤ) :=
  colimit.desc ((oIn z).op ⋙ P0)
   { pt := aO (ULift.{u} ℤ)
     ι := { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ by simp [P0] } }
 have c : (zr P0 z).hom (P0.germ W z a ⟨k⟩) = (za Z).presheaf.germ W z a
  ((tS (grothendieckTopology Z) P0).app (op W) ⟨k⟩) :=
  (congr(($(yb P0 z)).hom (P0.germ W z a ⟨k⟩))).trans (sM W z a
   (tS (grothendieckTopology Z) P0) ⟨k⟩)
 have d : P0.germ W z a ≫ pDesc = 𝟙 _ :=
  colimit.ι_desc (F := (oIn z).op ⋙ P0) _ (op (⟨W, a⟩ : OpenNhds z))
 have hc : (zr P0 z).hom ≫ (zr P0 z).inv ≫ pDesc = pDesc := Iso.hom_inv_id_assoc (zr P0 z) pDesc
 have b : ((zr P0 z).inv ≫ pDesc) ((za Z).presheaf.germ W z a
  ((tS (grothendieckTopology Z) P0).app (op W) ⟨k⟩)) = ⟨k⟩ :=
  (cA ((zr P0 z).inv ≫ pDesc) c.symm).trans
   ((congr(($hc).hom (P0.germ W z a ⟨k⟩))).trans (congr(($d).hom ⟨k⟩)))
 exact cA ULift.down b
private lemma wC {Z : TopCat.{u}} (W : Opens Z) {z : Z} (hz : z ∈ W)
 (U0 : Opens (tO W)) (hzU0 : (⟨z, hz⟩ : tO W) ∈ U0) (k : ℤ) :
 zo Z z ((sF z).map (zM W).hom ((zx W (za (tO W)) hz).inv ((za (tO W)).presheaf.germ U0 ⟨z, hz⟩ hzU0
  ((tS (grothendieckTopology (tO W))
   ((Functor.const _).obj (aO (ULift.{u} ℤ)))).app (op U0) ⟨k⟩)))) =
  k := by
 let zW : tO W := ⟨z, hz⟩
 let PW : TopCat.Presheaf AddCommGrpCat.{u} (tO W) :=
  (Functor.const _).obj (aO (ULift.{u} ℤ))
 let P0 : TopCat.Presheaf AddCommGrpCat.{u} Z :=
  (Functor.const _).obj (aO (ULift.{u} ℤ))
 let VW : Opens Z := W.isOpenEmbedding.functor.obj U0
 have b : VW ≤ W := by rintro _ ⟨y, _, rfl⟩; exact y.2
 have hzVW : z ∈ VW := ⟨zW, hzU0, rfl⟩; let CW : zc (tO W) := (zl W).obj (za Z)
 let a : za (tO W) ⟶ CW := (z8 W).inv; have j := yB W a hz
 have l : Mono (zx W CW hz).hom := IsIso.mono_of_iso (zx W CW hz).hom
 have c : (zx W (za (tO W)) hz).inv ≫ (sF z).map ((zg W).map a).hom =
  (sF zW).map a.hom ≫ (zx W CW hz).inv :=
  l.right_cancellation _ _ ((cAs _ _ _).trans ((cA (_ ≫ ·) j).trans
   (((zx W (za (tO W)) hz).inv_hom_id_assoc _).trans ((cId _).symm.trans
    ((cA (_ ≫ ·) (zx W CW hz).inv_hom_id.symm).trans (cAs _ _ _).symm)))))
 have p : (sF z).map (zM W).hom = (sF z).map ((zg W).map a).hom ≫ (sF z).map (zd W (za Z)).hom :=
  (sFg Z ⋙ sF z).map_comp ((zg W).map a) (zd W (za Z))
 have d : CW.presheaf.germ U0 zW hzU0 ≫ ((zx W CW hz).inv ≫ (sF z).map (zd W (za Z)).hom) =
  (za Z).presheaf.germ VW z hzVW := by
  have q := y2 W (za Z) b hzVW
  have f : (zp CW b).inv ≫ (((zj W).obj CW).germ VW z hzVW ≫
   ((zr ((zj W).obj CW) z).hom ≫ (sF z).map (zd W (za Z)).hom)) =
   (za Z).obj.map (eH (zw b).symm).op ≫ (za Z).presheaf.germ VW z hzVW :=
   (cA ((zp CW b).inv ≫ ·) q).trans ((zp CW b).inv_hom_id_assoc _)
  refine (cAs _ _ _).symm.trans ((cA (· ≫ _) (vy W CW hz U0 hzU0)).trans ?_)
  refine (cAs _ _ _).trans ((cA (_ ≫ ·) ((cAs _ _ _).trans (cA (_ ≫ ·) (cAs _ _ _)))).trans ?_)
  have r : (za Z).obj.map (eH (zw b).symm).op ≫ (za Z).presheaf.germ VW z hzVW =
   (za Z).presheaf.germ (W.isOpenEmbedding.functor.obj (zh W VW b)) z ⟨zW, hzVW, rfl⟩ :=
   TopCat.Presheaf.germ_res' (za Z).presheaf (eH (zw b).symm).op z hzVW
  have s : CW.obj.map (eH (zD U0)).op ≫
   (za Z).presheaf.germ (W.isOpenEmbedding.functor.obj (zh W VW b)) z ⟨zW, hzVW, rfl⟩ =
   (za Z).presheaf.germ VW z hzVW :=
   TopCat.Presheaf.germ_res' (za Z).presheaf (oL (W.isOpenEmbedding.functor.monotone
    (leOfHom (eH (zD U0))))).op z ⟨zW, hzVW, rfl⟩
  exact (cA (_ ≫ ·) (f.trans r)).trans s
 have m : (za (tO W)).presheaf.germ U0 zW hzU0 ≫ (sF zW).map a.hom =
  a.hom.app (op U0) ≫ CW.presheaf.germ U0 zW hzU0 :=
  TopCat.Presheaf.stalkFunctor_map_germ U0 zW hzU0 a.hom
 have g : (zx W (za (tO W)) hz).inv ≫ (sF z).map (zM W).hom =
  (sF zW).map a.hom ≫ ((zx W CW hz).inv ≫ (sF z).map (zd W (za Z)).hom) :=
  (cA (_ ≫ ·) p).trans ((cAs _ _ _).symm.trans ((cA (· ≫ _) c).trans (cAs _ _ _)))
 have e : (za (tO W)).presheaf.germ U0 zW hzU0 ≫ ((zx W (za (tO W)) hz).inv ≫
  (sF z).map (zM W).hom) =
  a.hom.app (op U0) ≫ (za Z).presheaf.germ VW z hzVW :=
  (cA (_ ≫ ·) g).trans ((cAs _ _ _).symm.trans
   ((cA (· ≫ _) m).trans ((cAs _ _ _).trans (cA (_ ≫ ·) d))))
 let n : PW ⟶ CW.obj :=
  { app := fun V' ↦ (tS (grothendieckTopology Z) P0).app
     (op (W.isOpenEmbedding.functor.obj V'.unop))
    naturality := fun {_ _} i ↦ (tS (grothendieckTopology Z) P0).naturality
     (oL (W.isOpenEmbedding.functor.monotone i.unop.le)).op }
 have o : (tS (grothendieckTopology (tO W)) PW).app (op U0) ≫ a.hom.app (op U0) =
  (tS (grothendieckTopology Z) P0).app (op VW) := by
  have ha := ((sA (grothendieckTopology (tO W))
   AddCommGrpCat.{u}).homEquiv PW CW).apply_symm_apply n
  exact cA (fun η ↦ η.app (op U0)) ha
 have h : (tS (grothendieckTopology (tO W)) PW).app
  (op U0) ≫ ((za (tO W)).presheaf.germ U0 zW hzU0 ≫ ((zx W (za (tO W)) hz).inv ≫
   (sF z).map (zM W).hom)) =
  (tS (grothendieckTopology Z) P0).app (op VW) ≫ (za Z).presheaf.germ VW z hzVW :=
  (cA (_ ≫ ·) e).trans ((cAs _ _ _).symm.trans (cA (· ≫ _) o))
 exact (cA (zo Z z) (congr(($h).hom ⟨k⟩))).trans (qD Z z VW hzVW k)
private lemma wo {Z : TopCat.{u}} (U V : Opens Z) (R : zc Z) (ι : R ⟶ zm V) [Mono ι] {q : ℕ}
 (F : ∀ W : Opens Z, Subsingleton (Ext (zq U (za Z)) (zm W) q))
 (H : ∀ {W : Opens Z}, (W : Set Z).Nonempty → ∀ G : zc Z,
  (∀ z : Z, z ∈ W → IsZero (G.presheaf.stalk z)) →
  Subsingleton (Ext (zq U (za Z)) G q)) :
 Subsingleton (Ext (zq U (za Z)) R q) := by
 let ιC : R ⟶ za Z := ι ≫ zM V; have _ : Mono (zM V) := vM V; have _ : Mono ιC := mono_comp ι (zM V)
 let P0 : TopCat.Presheaf AddCommGrpCat.{u} Z :=
  (Functor.const _).obj (aO (ULift.{u} ℤ))
 let o : ℕ → Prop := fun k ↦
  0 < k ∧ ∃ (z : Z) (r : R.presheaf.stalk z), zo Z z ((sF z).map ιC.hom r) = (k : ℤ)
 by_cases p : ∃ k : ℕ, o k
 · classical
   let k0 : ℕ := Nat.find p; have hk₀ : o k0 := Nat.find_spec p
   have s : ∀ k : ℕ, k < k0 → ¬ o k := fun k hk ↦ Nat.find_min p hk
   have E : (k0 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk₀.1.ne'; obtain ⟨z₀, r₀, K⟩ := hk₀.2
   obtain ⟨W1, e, s1, rfl⟩ := xG R.presheaf r₀
   have I : (za Z).presheaf.germ W1 z₀ e (ιC.hom.app (op W1) s1) =
    (za Z).presheaf.germ W1 z₀ e ((tS (grothendieckTopology Z) P0).app (op W1) ⟨(k0 : ℤ)⟩) :=
    qE Z z₀ ((cA (zo Z z₀) (sM W1 z₀ e ιC.hom s1).symm).trans
     (K.trans (qD Z z₀ W1 e (k0 : ℤ)).symm))
   obtain ⟨W, h9, i1, i2, ha⟩ := gEq (za Z).presheaf z₀ e e _ _ I
   let sW : R.obj.obj (op W) := R.obj.map i1.op s1
   have hιCsW : ιC.hom.app (op W) sW =
    (tS (grothendieckTopology Z) P0).app (op W) ⟨(k0 : ℤ)⟩ := by
    have T := congr(($(ιC.hom.naturality i1.op)).hom s1)
    have X := congr(($((tS (grothendieckTopology Z) P0).naturality i2.op)).hom ⟨(k0 : ℤ)⟩)
    exact T.trans (ha.trans X.symm)
   let α : zm W ⟶ R := (zC W R).symm sW; have J : α ≫ ιC = (k0 : ℤ) • zM W := by
    apply (zC W (za Z)).injective
    rw [qG, aAs, hιCsW, sZM, q8]
    have hn : (za Z).obj.map (oL (lTp : W ≤ ⊤)).op (zP Z) =
     (tS (grothendieckTopology Z) P0).app (op W) ⟨1⟩ :=
     congr(($((tS (grothendieckTopology Z) P0).naturality (oL (lTp : W ≤ ⊤)).op)).hom ⟨1⟩).symm
    rw [hn]
    have Y : (⟨(k0 : ℤ)⟩ : ULift.{u} ℤ) = (k0 : ℤ) • (⟨1⟩ : ULift.{u} ℤ) :=
     ULift.ext _ _ (mOn (k0 : ℤ)).symm
    rw [Y]; exact sZM ((tS (grothendieckTopology Z) P0).app (op W)).hom (k0 : ℤ) ⟨1⟩
   have hα_val : ∀ (z : Z) (hz : z ∈ W) (U0 : Opens (tO W)) (c : (⟨z, hz⟩ : tO W) ∈ U0) (m : ℤ),
    zo Z z ((sF z).map (α ≫ ιC).hom ((zx W (za (tO W)) hz).inv
     ((za (tO W)).presheaf.germ U0 ⟨z, hz⟩ c ((tS (grothendieckTopology (tO W))
      ((Functor.const _).obj (aO (ULift.{u} ℤ)))).app (op U0) ⟨m⟩)))) =
     m * (k0 : ℤ) := fun z hz U0 c m ↦ by
    let Fst := sFg Z ⋙
     sF z
    have h3 : (sF z).map (α ≫ ιC).hom = (k0 : ℤ) • (sF z).map (zM W).hom :=
     (cA (fun g ↦ Fst.map g) J).trans Fst.map_zsmul
    rw [h3]
    exact ((zo Z z).map_zsmul _ _).trans ((cA ((k0 : ℤ) • ·) (wC W hz U0 c m)).trans
     (mul_comm (k0 : ℤ) m))
   have _ : Mono α := by
    have _ : Mono (α ≫ ιC) := by
     rw [qd]; intro z; by_cases hz : z ∈ W
     · rw [aM]; intro x1 x2 hx; rw [← sZ]; let eS := zx W (za (tO W)) hz
       let PW : TopCat.Presheaf AddCommGrpCat.{u} (tO W) :=
        (Functor.const _).obj (aO (ULift.{u} ℤ))
       let l := zr PW ⟨z, hz⟩
       obtain ⟨U0, c, mU, hb⟩ := PW.exists_germ_eq (l.inv (eS.hom (x1 - x2)))
       have v : x1 - x2 = eS.inv ((za (tO W)).presheaf.germ U0 ⟨z, hz⟩ c
        ((tS (grothendieckTopology (tO W)) PW).app (op U0) mU)) := by
        have h1 : eS.hom (x1 - x2) = l.hom (PW.germ U0 ⟨z, hz⟩ c mU) :=
         (congr(($(l.inv_hom_id)).hom _)).symm.trans (cA l.hom hb.symm)
        have h2 : l.hom (PW.germ U0 ⟨z, hz⟩ c mU) = (za (tO W)).presheaf.germ U0 ⟨z, hz⟩ c
         ((tS _ PW).app (op U0) mU) := by
         rw [show l.hom = _ from yb PW ⟨z, hz⟩]
         exact sM U0 (⟨z, hz⟩ : tO W) c (tS (grothendieckTopology (tO W)) PW) mU
        exact (congr(($(eS.hom_inv_id)).hom (x1 - x2))).symm.trans (cA eS.inv (h1.trans h2))
       have hm0 : mU.down = 0 := by
        have hv := hα_val z hz U0 c mU.down
        have h0 : (sF z).map (α ≫ ιC).hom (x1 - x2) = 0 := by rw [sSB, hx, sLf]
        have h4 : mU.down * (k0 : ℤ) = 0 := hv.symm.trans ((cA (fun t ↦ zo Z z
         ((sF z).map (α ≫ ιC).hom t))
         v.symm).trans ((cA (zo Z z) h0).trans (mZ _)))
        exact (mul_eq_zero.mp h4).resolve_right E
       have h5 : (tS (grothendieckTopology (tO W)) PW).app (op U0) mU = 0 :=
        (cA _ (show mU = 0 from ULift.ext _ _ hm0)).trans (mZ _)
       exact v.trans ((cA eS.inv ((cA _ h5).trans (mZ _))).trans (mZ eS.inv.hom))
     · exact ⟨fun g1 g2 _ ↦ (z5 W (za (tO W)) hz).eq_of_tgt g1 g2⟩
    exact mono_of_mono α ιC
   let Sα := sMk α (cP α) (cC α); have hSα : Sα.ShortExact := { exact := xCk α }
   have i : ∀ z : Z, z ∈ W → IsZero ((cokernel α).presheaf.stalk z) := fun z hz ↦ by
    have L := hSα.map_of_exact (sFg Z ⋙ sF z)
    have w : Surjective
     ((sF z).map α.hom) := fun r ↦ by
     let n : ℤ := zo Z z
      ((sF z).map ιC.hom r)
     let qn : ℤ := n / (k0 : ℤ); let rn : ℤ := n % (k0 : ℤ); have j : 0 ≤ rn := Int.emod_nonneg n E
     have Q : rn < (k0 : ℤ) := Int.emod_lt_of_pos n (Int.natCast_pos.mpr hk₀.1)
     let xq : (zm W).presheaf.stalk z :=
      (zx W (za (tO W)) hz).inv ((za (tO W)).presheaf.germ ⊤ ⟨z, hz⟩ trivial
       ((tS (grothendieckTopology (tO W))
        ((Functor.const _).obj (aO (ULift.{u} ℤ)))).app (op ⊤) ⟨qn⟩))
     let f : R.presheaf.stalk z :=
      r - (sF z).map α.hom xq
     have d : zo Z z
      ((sF z).map ιC.hom f) = rn := by
      have h6 : (sF z).map ιC.hom ((sF z).map α.hom xq) =
       (sF z).map (α ≫ ιC).hom xq := by
       let Fst := sFg Z ⋙
        sF z
       exact congr(($(Fst.map_comp α ιC)).hom xq).symm
      have M : (sF z).map ιC.hom f = (sF z).map ιC.hom r -
       (sF z).map (α ≫ ιC).hom xq := by
       dsimp only [f]; rw [map_sub, h6]
      have hd : (k0 : ℤ) * qn + rn = n := Int.mul_ediv_add_emod n (k0 : ℤ)
      refine (cA (zo Z z) M).trans (((zo Z z).map_sub _ _).trans ?_)
      rw [hα_val z hz ⊤ trivial qn]; change n - qn * (k0 : ℤ) = rn; lia
     have N : rn = 0 := by
      by_contra A
      exact s rn.natAbs (by have := Int.natAbs_of_nonneg j; lia)
       ⟨Int.natAbs_pos.mpr A, z, f, d.trans (Int.natAbs_of_nonneg j).symm⟩
     have B : f = 0 := (aM ((sF z).map ιC.hom)).mp ((qd ιC).mp inferInstance z)
      ((qE Z z ((d.trans N).trans (mZ (zo Z z)).symm)).trans (mZ ((sF z).map ιC.hom).hom).symm)
     exact ⟨xq, (sZ.mp B).symm⟩
    rw [aZ]; refine sI fun a b ↦ ?_
    obtain ⟨ra, rfl⟩ := (aE _).mp L.epi_g a; obtain ⟨rb, rfl⟩ := (aE _).mp L.epi_g b
    obtain ⟨xa, rfl⟩ := w ra; obtain ⟨xb, rfl⟩ := w rb
    have h0 : ∀ x, ((sF z).map (cP α).hom)
     (((sF z).map α.hom) x) = 0 := fun x ↦ by
     let Fst := sFg Z ⋙
      sF z
     have hc : Fst.map α ≫ Fst.map (cP α) = 0 := by
      rw [← Fst.map_comp, cC, Fst.map_zero]
     exact congr(($hc).hom x)
    exact (h0 xa).trans (h0 xb).symm
   exact yQ hSα (F W) (H ⟨z₀, h9⟩ (cokernel α) i)
 · refine q4 _ R ?_ q
   rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]; intro z; rw [aZ]; refine sI fun a b ↦ ?_
   rw [← sZ]; by_contra h7
   have O := (aM ((sF z).map ιC.hom)).mp ((qd ιC).mp inferInstance z)
   set m := zo Z z ((sF z).map ιC.hom (a - b))
   have y : m ≠ 0 := fun hm0 ↦ h7 (O ((qE Z z (hm0.trans (mZ _).symm)).trans
    (mZ ((sF z).map ιC.hom).hom).symm))
   by_cases D : 0 < m
   · exact p ⟨m.natAbs, Int.natAbs_pos.mpr y, z, a - b, (Int.natAbs_of_nonneg D.le).symm⟩
   · have P : zo Z z ((sF z).map ιC.hom (b - a)) = -m :=
      (cA (zo Z z) ((cA _ (neg_sub a b).symm).trans
       (map_neg ((sF z).map ιC.hom).hom (a - b)))).trans ((zo Z z).map_neg _)
     have h8 : -m = (m.natAbs : ℤ) := by lia
     exact p ⟨m.natAbs, Int.natAbs_pos.mpr y, z, b - a, P.trans h8⟩
private lemma ws {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
 {A B1 B2 : C} (e : B1 ≅ B2) {q : ℕ} (h : Subsingleton (Ext A B2 q)) :
 Subsingleton (Ext A B1 q) :=
 sI fun a b ↦ by
  have heq : a.comp (Ext.mk₀ e.hom) (aZr q) = b.comp (Ext.mk₀ e.hom) (aZr q) := h.elim _ _
  have h1 : ∀ x : Ext A B1 q,
   (x.comp (Ext.mk₀ e.hom) (aZr q)).comp (Ext.mk₀ e.inv) (aZr q) = x := fun x ↦ by
   rw [cA3, mKM, e.hom_inv_id, eCm]
  exact (h1 a).symm.trans ((cA (fun t ↦ t.comp (Ext.mk₀ e.inv) (aZr q)) heq).trans (h1 b))
private def zz {Z : TopCat.{u}} (F : zc Z) (A : Finset (Σ V : Opens Z, F.obj.obj (op V))) :
 (∐ fun a : {x : Σ V : Opens Z, F.obj.obj (op V) // x ∈ A} ↦ zm a.1.1) ⟶ F :=
 Sigma.desc fun a ↦ (zC a.1.1 F).symm a.1.2
private def yI {Z : TopCat.{u}} (F : zc Z)
 {A B : Finset (Σ V : Opens Z, F.obj.obj (op V))} (h : A ⊆ B) :
 (∐ fun a : {x : Σ V : Opens Z, F.obj.obj (op V) // x ∈ A} ↦ zm a.1.1) ⟶
  (∐ fun b : {x : Σ V : Opens Z, F.obj.obj (op V) // x ∈ B} ↦ zm b.1.1) :=
 Sigma.desc fun a ↦ Sigma.ι
  (fun b : {x : Σ V : Opens Z, F.obj.obj (op V) // x ∈ B} ↦ zm b.1.1) ⟨a.1, h a.2⟩
private lemma vZ {Z : TopCat.{u}} (F : zc Z)
 {A B : Finset (Σ V : Opens Z, F.obj.obj (op V))} (h : A ⊆ B) :
 yI F h ≫ zz F B = zz F A :=
 sHe _ _ fun a ↦ by
  dsimp only [yI, zz]; rw [Sigma.ι_desc_assoc, sId, sId]
private def y9 {Z : TopCat.{u}} (F : zc Z)
 {A B : Finset (Σ V : Opens Z, F.obj.obj (op V))} (h : A ⊆ B) :
 Limits.image (zz F A) ⟶ Limits.image (zz F B) :=
 Limits.image.map (@Arrow.homMk _ _ (Arrow.mk (zz F A)) (Arrow.mk (zz F B))
  (yI F h) (𝟙 F) ((vZ F h).trans (cId _).symm))
private lemma qXι {Z : TopCat.{u}} (F : zc Z)
 {A B : Finset (Σ V : Opens Z, F.obj.obj (op V))} (h : A ⊆ B) :
 y9 F h ≫ Limits.image.ι (zz F B) = Limits.image.ι (zz F A) :=
 (Limits.image.map_ι (@Arrow.homMk _ _ (Arrow.mk (zz F A)) (Arrow.mk (zz F B))
  (yI F h) (𝟙 F) ((vZ F h).trans (cId _).symm))).trans
  (cId _)
private lemma wp {Z : TopCat.{u}} (U : Opens Z) (F : zc Z) {q : ℕ}
 (d : ∀ (V : Opens Z) (Q : zc Z) (π : zm V ⟶ Q) [Epi π], Subsingleton (Ext (zq U (za Z)) Q q))
 (A : Finset (Σ V : Opens Z, F.obj.obj (op V))) :
 Subsingleton (Ext (zq U (za Z)) (Limits.image (zz F A)) q) := by
 classical
 refine Finset.induction_on A ?_ ?_
 · have f : IsZero (∐ fun a :
    {x : Σ V : Opens Z, F.obj.obj (op V) // x ∈ (∅ : Finset _)} ↦ zm a.1.1) :=
    (IsZero.iff_id_eq_zero _).mpr (sHe _ _ fun a ↦ False.elim (Finset.notMem_empty _ a.2))
   have h : IsZero (Limits.image (zz F ∅)) :=
    (IsZero.iff_id_eq_zero _).mpr ((cEp (factorThruImage (zz F ∅))).mp (f.eq_of_src _ _))
   exact q4 _ _ h q
 · intro g A0 _ ih; let inc := y9 F (Finset.subset_insert g A0)
   have _ : Mono inc := ⟨fun u v huv ↦ (cMn (Limits.image.ι (zz F A0))).mp
    (by rw [← qXι F _, ← cAs, huv, cAs])⟩
   let Sc := sMk inc (cP inc) (cC inc); have i : Sc.ShortExact := { exact := xCk inc }
   let pMap : zm g.1 ⟶ cokernel inc :=
    Sigma.ι (fun b : {x : Σ V : Opens Z, F.obj.obj (op V) // x ∈ insert g A0} ↦
     zm b.1.1) ⟨g, Finset.mem_insert_self g A0⟩ ≫
     factorThruImage (zz F (insert g A0)) ≫ cP inc
   have _ : Epi pMap := ⟨fun u1 u2 hu ↦ coequalizer.hom_ext
    ((cEp (factorThruImage (zz F (insert g A0)))).mp (sHe _ _ fun ⟨x, hx⟩ ↦ by
     rcases Finset.mem_insert.mp hx with rfl | hbA
     · simpa only [pMap, Category.assoc] using hu
     · have e : Sigma.ι (fun c : {y : _ // y ∈ insert g A0} ↦ zm c.1.1)
        ⟨x, hx⟩ ≫ factorThruImage (zz F (insert g A0)) =
        Sigma.ι (fun a : {y : _ // y ∈ A0} ↦ zm a.1.1) ⟨x, hbA⟩ ≫ factorThruImage (zz F A0) ≫ inc :=
        (cMn (Limits.image.ι (zz F (insert g A0)))).mp (by
         have hL : (Sigma.ι (fun c : {y : _ // y ∈ insert g A0} ↦ zm c.1.1)
          ⟨x, hx⟩ ≫ factorThruImage (zz F (insert g A0))) ≫
          Limits.image.ι (zz F (insert g A0)) =
          (zC x.1 F).symm x.2 :=
          (cAs _ _ _).trans ((cA (_ ≫ ·) (Limits.image.fac (zz F (insert g A0)))).trans (by
           dsimp only [zz]
           exact sId (fun c : {y : _ // y ∈ insert g A0} ↦ (zC c.1.1 F).symm c.1.2) ⟨x, hx⟩))
         have hR : (Sigma.ι (fun a : {y : _ // y ∈ A0} ↦ zm a.1.1) ⟨x, hbA⟩ ≫
          factorThruImage (zz F A0) ≫ inc) ≫
          Limits.image.ι (zz F (insert g A0)) =
          (zC x.1 F).symm x.2 :=
          (cAs _ _ _).trans ((cA (_ ≫ ·) ((cAs _ _ _).trans ((cA (_ ≫ ·)
           (qXι F (Finset.subset_insert g A0))).trans
           (Limits.image.fac (zz F A0))))).trans
           (by
            dsimp only [zz]
            exact sId (fun a : {y : _ // y ∈ A0} ↦ (zC a.1.1 F).symm a.1.2) ⟨x, hbA⟩))
         exact hL.trans hR.symm)
       have h0 : Sigma.ι (fun c : {y : _ // y ∈ insert g A0} ↦ zm c.1.1) ⟨x, hx⟩ ≫
        factorThruImage (zz F (insert g A0)) ≫ cP inc = 0 := by
        rw [← cAs, e, cAs, cAs, cC, cZr, cZr]
       have h1 : (Sigma.ι _ ⟨x, hx⟩ ≫ factorThruImage _ ≫ cP inc) ≫ u1 = 0 :=
        (cA (· ≫ u1) h0).trans (zCp)
       have h2 : (Sigma.ι _ ⟨x, hx⟩ ≫ factorThruImage _ ≫ cP inc) ≫ u2 = 0 :=
        (cA (· ≫ u2) h0).trans (zCp)
       simpa only [Category.assoc] using h1.trans h2.symm))⟩
   exact yQ i ih (d g.1 (cokernel inc) pMap)
private lemma wg {Z : TopCat.{u}} [NoetherianSpace Z] (U : Opens Z) (F : zc Z) {q : ℕ}
 (e : ∀ (V : Opens Z) (Q : zc Z) (π : zm V ⟶ Q) [Epi π], Subsingleton (Ext (zq U (za Z)) Q q)) :
 Subsingleton (Ext (zq U (za Z)) F q) := by
 classical
 let Gen : Type u := Σ V : Opens Z, F.obj.obj (op V)
 let D : Finset Gen ⥤ zc Z :=
  { obj := fun A ↦ Limits.image (zz F A)
    map := fun h ↦ y9 F (leOfHom h)
    map_id := fun A ↦ (cMn (Limits.image.ι (zz F A))).mp ((qXι F _).trans (iCp _).symm)
    map_comp := fun {_ _ C} _ _ ↦ (cMn (Limits.image.ι (zz F C))).mp
     ((qXι F _).trans ((qXι F _).symm.trans ((cA (_ ≫ ·) (qXι F _).symm).trans (cAs _ _ _).symm))) }
 let constF : Finset Gen ⥤ zc Z := (Functor.const _).obj F
 let τ : D ⟶ constF :=
  { app := fun A ↦ Limits.image.ι (zz F A)
    naturality := fun _ _ _ ↦ (qXι F _).trans (cId _).symm }
 let cConst : Cocone constF :=
  { pt := F
    ι := { app := fun _ ↦ 𝟙 F
           naturality := fun _ _ _ ↦ (iCp _).trans (cId _).symm } }
 let c : IsColimit cConst :=
  { desc := fun s ↦ s.ι.app ∅
    fac := fun s A ↦ (iCp _).trans ((s.w (oL (Finset.empty_subset A))).symm.trans (iCp _))
    uniq := fun _ _ hm ↦ (iCp _).symm.trans (hm ∅) }
 let φF : colimit D ⟶ F := colim.map τ ≫ (colimit.isoColimitCocone ⟨cConst, c⟩).hom
 have _ : Mono τ := (NatTrans.mono_iff_mono_app τ).mpr fun _ ↦ inferInstance
 have _ : Mono (colim.map τ) := Functor.map_mono (colim (J := Finset Gen) (C := zc Z)) τ
 have _ : Mono φF := mono_comp _ _; have _ : Epi φF := by
  refine yj φF ?_
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]; intro z; rw [aZ]; refine sI fun a b ↦ ?_
  rw [← sZ]
  obtain ⟨fz, k⟩ := (aE _).mp (Functor.map_epi (TopCat.Sheaf.forget _ _ ⋙ sF z) (cP φF)) (a - b)
  rw [← k]; obtain ⟨V, i, s, rfl⟩ := xG F.obj fz
  let g : Gen := ⟨V, s⟩; let fg : zm V ⟶ F := (zC V F).symm s
  have hιφ : colimit.ι D {g} ≫ φF = Limits.image.ι (zz F {g}) :=
   (cAs _ _ _).symm.trans ((cA (· ≫ _) (ι_colimMap τ {g})).trans ((cAs _ _ _).trans ((cA (_ ≫ ·)
    (colimit.isoColimitCocone_ι_hom ⟨cConst, c⟩ {g})).trans (cId _))))
  have d : fg = (Sigma.ι (fun a : {x : Gen // x ∈ ({g} : Finset Gen)} ↦ zm a.1.1)
   ⟨g, Finset.mem_singleton_self g⟩ ≫ factorThruImage (zz F {g}) ≫
   colimit.ι D {g}) ≫ φF := by
   rw [cAs, cAs, hιφ, Limits.image.fac, zz, sId]
  have j : fg.hom.app (op V) ≫ (cP φF).hom.app (op V) = 0 := cA (fun η ↦ η.hom.app (op V))
   (by rw [d, cAs, cC, cZr] : fg ≫ cokernel.π φF = 0)
  have f : fg.hom.app (op V) (zC V (zm V) (𝟙 _)) = s := by
   rw [← qG, iCp, aAs]
  refine (sM V z i (cP φF).hom s).trans ?_
  rw [← f]
  exact (cA ((cokernel φF).presheaf.germ V z i) (congr(($j).hom (zC V (zm V) (𝟙 _))))).trans (mZ _)
 have _ : IsIso φF := iMe φF; exact ws (asIso φF).symm (va U q D (wp U F e))
private lemma qQ : ∀ (d : ℕ) (X : TopCat.{u}) [NoetherianSpace X], topologicalKrullDim X ≤ (d : ℕ) →
 ∀ (U : Opens X) (F : zc X) (q : ℕ), d + 1 ≤ q → Subsingleton (Ext (zq U (za X)) F q)
 | d, X, _, hdim => by
  have hirred : ∀ (Z : TopCat.{u}) [NoetherianSpace Z] [IrreducibleSpace Z],
   topologicalKrullDim Z ≤ (d : ℕ) →
   ∀ (U : Opens Z) (F : zc Z) (q : ℕ), d + 1 ≤ q → Subsingleton (Ext (zq U (za Z)) F q) := by
   intro Z _ _ hZdim U
   have n : ∀ {V : Opens Z}, (V : Set Z).Nonempty →
    ∀ (G : zc Z), (∀ z : Z, z ∈ V → IsZero (G.presheaf.stalk z)) →
    ∀ (q : ℕ), d ≤ q → q ≠ 0 → Subsingleton (Ext (zq U (za Z)) G q) := by
    intro V c G hGs q hqd hq0; let Y : Set Z := (V : Set Z)ᶜ
    have o : IsClosed Y := V.2.isClosed_compl
    have hYprop : Y ≠ Set.univ := fun heq ↦
     (show c.choose ∉ Y from fun h ↦ h c.choose_spec) (heq ▸ Set.mem_univ _)
    have hYdim1 : topologicalKrullDim Y + 1 ≤ (d : ℕ) := (vI o hYprop).trans hZdim
    obtain ⟨GY, ⟨eG⟩⟩ := yM o G (fun z hz ↦ hGs z (cN.mp hz))
    have _ : NoetherianSpace (TopCat.of Y) := inferInstanceAs (NoetherianSpace Y)
    have H : Subsingleton (Ext (zq ((Opens.map (zy Y)).obj U)
     (za (tO Y))) GY q) := by
     by_cases p : IsEmpty Y
     · have P : IsZero GY :=
        (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero GY).mpr fun y ↦ p.elim y
       exact q4 _ GY P q
     · cases d with
       | zero =>
        have _ : Nonempty Y := not_isEmpty_iff.mp p; let y₀ : Y := Classical.arbitrary Y
        have _ : Nonempty (IrreducibleCloseds Y) :=
         ⟨⟨closure {y₀}, (isIrreducible_singleton (x := y₀)).closure, isClosed_closure⟩⟩
        have h1 : (1 : WithBot ℕ∞) ≤ (0 : ℕ) :=
         (add_le_add_left (Order.krullDim_nonneg (α := IrreducibleCloseds Y)) 1).trans hYdim1
        exact absurd (show (1 : ℕ) ≤ 0 by exact_mod_cast h1) (by lia)
       | succ d' =>
        have T : topologicalKrullDim (tO Y) ≤ (d' : ℕ) := by
         change topologicalKrullDim Y ≤ (d' : ℕ); cases hdY : topologicalKrullDim Y with
         | bot => exact bot_le
         | coe e =>
          rw [hdY] at hYdim1; cases e with
          | top =>
           exact absurd (WithBot.coe_le_coe.mp hYdim1) (not_le_of_gt (ENat.natCast_lt_top _))
          | coe k =>
           exact_mod_cast Nat.le_of_succ_le_succ (show k + 1 ≤ d' + 1 by
            exact_mod_cast hYdim1)
        exact qQ d' (tO Y) T _ GY q hqd
    have I := yJ o U q GY H; refine sI fun a b ↦ ?_
    have heq : a.comp (Ext.mk₀ eG.hom) (aZr q) = b.comp (Ext.mk₀ eG.hom) (aZr q) := I.elim _ _
    calc a = (a.comp (Ext.mk₀ eG.hom) (aZr q)).comp (Ext.mk₀ eG.inv) (aZr q) := by
          rw [cA3, mKM, eG.hom_inv_id, eCm]
     _ = (b.comp (Ext.mk₀ eG.hom) (aZr q)).comp (Ext.mk₀ eG.inv) (aZr q) := by
      rw [heq]
     _ = b := by
      rw [cA3, mKM, eG.hom_inv_id, eCm]
   have _ : (za Z).IsFlasque := vu Z
   have s : ∀ (V : Opens Z) (q : ℕ), d + 1 ≤ q →
    Subsingleton (Ext (zq U (za Z)) (zm V) q) := by
    intro V q hq; by_cases c : (V : Set Z).Nonempty
    · cases q with
      | zero => lia
      | succ r =>
       have hS := qq V (za Z); have h2 := qO (za Z) U r
       have h3 : Subsingleton
        (Ext (zq U (za Z)) (zq V (za Z)) r) := by
        cases r with
        | zero =>
         have ha : d = 0 := by lia
         let Y : Set Z := (V : Set Z)ᶜ
         have hYprop : Y ≠ Set.univ := fun heq ↦
          (show c.choose ∉ Y from fun h ↦ h c.choose_spec) (heq ▸ Set.mem_univ _)
         have hYdim1 : topologicalKrullDim Y + 1 ≤ (0 : ℕ) :=
          ha ▸ (vI V.2.isClosed_compl hYprop).trans hZdim
         have J : V = ⊤ := by
          ext z
          refine ⟨fun _ ↦ trivial, fun _ ↦ xC fun hz ↦ ?_⟩
          let y₀ : Y := ⟨z, hz⟩
          have _ : Nonempty (IrreducibleCloseds Y) :=
           ⟨⟨closure {y₀}, (isIrreducible_singleton (x := y₀)).closure, isClosed_closure⟩⟩
          have h1 : (1 : WithBot ℕ∞) ≤ (0 : ℕ) :=
           (add_le_add_left (Order.krullDim_nonneg (α := IrreducibleCloseds Y)) 1).trans hYdim1
          exact absurd (show (1 : ℕ) ≤ 0 by exact_mod_cast h1) (by lia)
         have hb : IsZero (zq V (za Z)) :=
          (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr fun z ↦ qP V (za Z) (J ▸ trivial)
         exact q4 _ _ hb 0
        | succ r' =>
         exact n c (zq V (za Z)) (fun _ hz ↦ qP V (za Z) hz) (r' + 1) (by lia) (Nat.succ_ne_zero r')
       have h1 := yh hS h3 h2
       let e1 : zm V ≅ (zN V (za Z)).X₁ :=
        (zg V).mapIso (z8 V).symm
       refine sI fun a b ↦ ?_
       have heq : a.comp (Ext.mk₀ e1.hom) (aZr (r + 1)) =
        b.comp (Ext.mk₀ e1.hom) (aZr (r + 1)) := h1.elim _ _
       calc a = (a.comp (Ext.mk₀ e1.hom) (aZr _)).comp
             (Ext.mk₀ e1.inv) (aZr _) := by
             rw [cA3, mKM, e1.hom_inv_id, eCm]
        _ = b := by
         rw [heq, cA3, mKM, e1.hom_inv_id, eCm]
    · have K : V = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.mp c)
      have hzF : IsZero (zm V) := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr fun z ↦
       z5 V _ (fun hz ↦ by
        have h' : z ∈ (⊥ : Opens Z) := K ▸ hz; exact h')
      exact q4 _ _ hzF q
   have l : ∀ (V : Opens Z) (R : zc Z) (ι : R ⟶ zm V) [Mono ι]
    (q : ℕ), d + 1 ≤ q → Subsingleton (Ext (zq U (za Z)) R q) :=
    fun V R ι _ q hq ↦ wo U V R ι (fun W ↦ s W q hq) (fun hW G hG ↦ n hW G hG q (by lia) (by lia))
   have g : ∀ (V : Opens Z) (Q : zc Z) (π : zm V ⟶ Q) [Epi π]
    (q : ℕ), d + 1 ≤ q → Subsingleton (Ext (zq U (za Z)) Q q) := by
    intro V Q π _ q hq; let Sπ := sMk (kI π) π (kC π)
    have hSπ : Sπ.ShortExact := { exact := ShortComplex.exact_kernel π }
    exact q2 hSπ (s V q hq) (l V (kernel π) (kI π) (q + 1) (by lia))
   intro F q hq; exact wg U F fun V Q π _ ↦ g V Q π q hq
  have w : ∀ (m : ℕ) (Z : TopCat.{u}) [NoetherianSpace Z], topologicalKrullDim Z ≤ (d : ℕ) →
   ∀ (Y : Fin m → Set Z), (∀ k, IsClosed (Y k)) → (∀ k, IsIrreducible (Y k)) →
    (⋃ k : Fin m, Y k) = Set.univ →
    ∀ (U : Opens Z) (F : zc Z) (q : ℕ), d + 1 ≤ q → Subsingleton (Ext (zq U (za Z)) F q) := by
   intro m; induction m with
   | zero =>
    intro Z _ _ Y _ _ huniv U F q _; have h4 : IsEmpty Z := ⟨fun z ↦ by
     have : z ∈ ⋃ k : Fin 0, Y k := huniv.symm ▸ Set.mem_univ z; obtain ⟨_, ⟨k, rfl⟩, _⟩ := this
     exact k.elim0⟩
    have hzF : IsZero F := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero F).mpr fun z ↦ h4.elim z
    exact q4 _ _ hzF q
   | succ m ihm =>
    intro Z _ hZdim Y hcl hirr huniv U F q hq; let W : Opens Z := ⟨(Y 0)ᶜ, (hcl 0).isOpen_compl⟩
    have hS := qq W F; have h3 : Subsingleton (Ext (zq U (za Z)) (zq W F) q) := by
     obtain ⟨G0, ⟨e₀⟩⟩ := yM (hcl 0) (zq W F) (fun _ hz ↦ qP W F hz)
     have _ : NoetherianSpace (TopCat.of (Y 0)) := inferInstanceAs (NoetherianSpace (Y 0))
     have _ : IrreducibleSpace (tO (Y 0)) := (isIrreducible_iff_irreducibleSpace.mp (hirr 0))
     have L : topologicalKrullDim (tO (Y 0)) ≤ (d : ℕ) :=
      (topologicalKrullDim_subspace_le Z (Y 0)).trans hZdim
     have hc := hirred (tO (Y 0)) L ((Opens.map (zy (Y 0))).obj U) G0 q hq
     have hp := yJ (hcl 0) U q G0 hc; refine sI fun a b ↦ ?_
     have heq : a.comp (Ext.mk₀ e₀.hom) (aZr q) = b.comp (Ext.mk₀ e₀.hom) (aZr q) := hp.elim _ _
     calc a = (a.comp (Ext.mk₀ e₀.hom) (aZr q)).comp
           (Ext.mk₀ e₀.inv) (aZr q) := by
           rw [cA3, mKM, e₀.hom_inv_id, eCm]
      _ = b := by
       rw [heq, cA3, mKM, e₀.hom_inv_id, eCm]
    let Yrest : Set Z := ⋃ j : Fin m, Y j.succ
    have f : IsClosed Yrest := isClosed_iUnion_of_finite fun j ↦ hcl j.succ
    have h1 : Subsingleton (Ext (zq U (za Z))
     ((zg W).obj (W.sheafRestrict.obj F)) q) := by
     have A : ∀ z : Z, z ∉ Yrest →
      IsZero (((zg W).obj (W.sheafRestrict.obj F)).presheaf.stalk z) := by
      intro z hz; apply z5 W
      intro hzW; have M : z ∈ ⋃ k : Fin (m + 1), Y k := huniv.symm ▸ Set.mem_univ z
      obtain ⟨k, he⟩ := Set.mem_iUnion.mp M
      refine Fin.cases (fun h0 ↦ hzW h0) (fun j hj ↦ hz (Set.mem_iUnion.mpr ⟨j, hj⟩)) k he
     obtain ⟨G1, ⟨e₁⟩⟩ := yM f _ A
     have _ : NoetherianSpace (TopCat.of Yrest) := inferInstanceAs (NoetherianSpace Yrest)
     have N : topologicalKrullDim (tO Yrest) ≤ (d : ℕ) :=
      (topologicalKrullDim_subspace_le Z Yrest).trans hZdim
     let Y' : Fin m → Set (tO Yrest) := fun j ↦ Subtype.val ⁻¹' Y j.succ
     have h5 : ∀ j, IsClosed (Y' j) := fun j ↦ (hcl j.succ).preimage continuous_subtype_val
     have O : ∀ j, IsIrreducible (Y' j) := fun j ↦ by
      have E : Y j.succ ⊆ Yrest := Set.subset_iUnion (fun i : Fin m ↦ Y i.succ) j
      obtain ⟨z₀, t⟩ := (hirr j.succ).nonempty; refine ⟨⟨⟨z₀, E t⟩, t⟩, fun u v hu hv hnu hnv ↦ ?_⟩
      obtain ⟨u', hf, rfl⟩ := isOpen_induced_iff.mp hu
      obtain ⟨v', hg, rfl⟩ := isOpen_induced_iff.mp hv; obtain ⟨yu, h8, hh⟩ := hnu
      obtain ⟨yv, h9, hi⟩ := hnv
      obtain ⟨z, D, M, hk⟩ := (hirr j.succ).isPreirreducible u' v' hf hg
       ⟨yu.1, h8, hh⟩ ⟨yv.1, h9, hi⟩
      exact ⟨⟨z, E D⟩, D, M, hk⟩
     have B : (⋃ j : Fin m, Y' j) = Set.univ := by
      ext ⟨z, hz⟩
      obtain ⟨j, D⟩ := Set.mem_iUnion.mp hz
      exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨j, D⟩⟩
     have hd := ihm (tO Yrest) N Y' h5 O B ((Opens.map (zy Yrest)).obj U) G1 q hq
     have hp := yJ f U q G1 hd; refine sI fun a b ↦ ?_
     have heq : a.comp (Ext.mk₀ e₁.hom) (aZr q) = b.comp (Ext.mk₀ e₁.hom) (aZr q) := hp.elim _ _
     calc a = (a.comp (Ext.mk₀ e₁.hom) (aZr q)).comp
           (Ext.mk₀ e₁.inv) (aZr q) := by
           rw [cA3, mKM, e₁.hom_inv_id, eCm]
      _ = b := by
       rw [heq, cA3, mKM, e₁.hom_inv_id, eCm]
    exact yQ hS h1 h3
  have h6 : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  let _ : Fintype (irreducibleComponents X) := h6.fintype
  let C := Fintype.equivFin (irreducibleComponents X)
  let Y : Fin (Fintype.card (irreducibleComponents X)) → Set X := fun k ↦ (C.symm k).1
  have hcl : ∀ k, IsClosed (Y k) := fun k ↦ isClosed_of_mem_irreducibleComponents _ (C.symm k).2
  have hirr : ∀ k, IsIrreducible (Y k) := fun k ↦ (C.symm k).2.1
  have huniv : (⋃ k, Y k) = Set.univ := by
   refine Set.eq_univ_of_forall fun x ↦ ?_
   have hx : x ∈ irreducibleComponent x := mem_irreducibleComponent
   have h7 : irreducibleComponent x ∈ irreducibleComponents X :=
    irreducibleComponent_mem_irreducibleComponents x
   exact Set.mem_iUnion.mpr ⟨C ⟨irreducibleComponent x, h7⟩, by
    simp only [Y, Equiv.symm_apply_apply]; exact hx⟩
  exact w _ X hdim Y hcl hirr huniv
private lemma yq {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
 (X : C) (T : ShortComplex C) (hT : T.ShortExact) (f : X ⟶ T.X₃) :
 (Ext.addEquiv₀.symm f).comp hT.extClass (zAd 1) = 0 ↔ ∃ g : X ⟶ T.X₂, g ≫ T.g = f :=
 ⟨fun hf ↦ by
  obtain ⟨g, hg⟩ := vS3 X hT (Ext.addEquiv₀.symm f) (zAd 1) hf
  refine ⟨Ext.addEquiv₀ g, Ext.addEquiv₀.symm.injective ?_⟩
  change Ext.mk₀ (Ext.addEquiv₀ g ≫ T.g) = Ext.addEquiv₀.symm f; rw [← mKM]
  exact (cA (fun t ↦ t.comp (Ext.mk₀ T.g) (aZr 0)) (Ext.addEquiv₀.symm_apply_apply g)).trans hg,
  fun ⟨g, hg⟩ ↦ by
   rw [← hg]; change (Ext.mk₀ (g ≫ T.g)).comp hT.extClass (zAd 1) = 0
   rw [← mKM, cA2 _ _ _ (zAd 1), hT.comp_extClass, eCz]⟩
private def ya {C1 C2 : Type*} [Category* C1] [Category* C2] [Abelian C1] [Abelian C2]
 [HasExt.{u} C1] [HasExt.{u} C2] [EnoughInjectives C2]
 {L : C1 ⥤ C2} {R : C2 ⥤ C1} (adj : L ⊣ R) [L.Additive] [R.Additive]
 [L.PreservesMonomorphisms] (hR : ∀ S : ShortComplex C2, S.ShortExact → (S.map R).ShortExact)
 (A : C1) : ∀ (k : ℕ) (B : C2), Ext (L.obj A) B k ≃+ Ext A (R.obj B) k
 | 0, B =>
  let e0 : (L.obj A ⟶ B) ≃+ (A ⟶ R.obj B) :=
   { toFun := (adj.homEquiv A B).toFun
     invFun := (adj.homEquiv A B).invFun
     left_inv := (adj.homEquiv A B).left_inv
     right_inv := (adj.homEquiv A B).right_inv
     map_add' := fun _ _ ↦ by dsimp [Adjunction.homEquiv]; rw [R.map_add, Preadditive.comp_add] }
  Ext.addEquiv₀.trans (e0.trans Ext.addEquiv₀.symm)
 | 1, B => by
  let J : C2 := Injective.under B; let ι : B ⟶ J := Injective.ι B
  have hRJ : Injective (R.obj J) :=
   { factors := fun g f _ ↦
      ⟨adj.homEquiv _ J (Injective.factorThru ((adj.homEquiv _ J).symm g) (L.map f)),
       by rw [← adj.homEquiv_naturality_left, Injective.comp_factorThru, eAs]⟩ }
  let S := sMk ι (cP ι) (cC ι); have hS : S.ShortExact := { exact := xCk ι }
  have hSR : (S.map R).ShortExact := hR S hS
  have _ : Injective S.X₂ := inferInstanceAs (Injective J); have _ : Injective (S.map R).X₂ := hRJ
  let δL : (L.obj A ⟶ S.X₃) →+ Ext (L.obj A) B 1 :=
   (hS.extClass.postcomp (L.obj A) (zAd 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  let δR : (A ⟶ R.obj S.X₃) →+ Ext A (R.obj B) 1 :=
   (hSR.extClass.postcomp A (zAd 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  have hδL : Surjective δL := fun y ↦ by
   obtain ⟨x, rfl⟩ := vS1 _ hS y (eZi (y.comp (Ext.mk₀ S.f) (aZr 1))) (zAd 1)
   exact ⟨Ext.addEquiv₀ x, cA (fun t ↦ t.comp hS.extClass (zAd 1))
    (Ext.addEquiv₀.symm_apply_apply x)⟩
  have hδR : Surjective δR := fun y ↦ by
   obtain ⟨x, rfl⟩ := vS1 _ hSR y (eZi (y.comp (Ext.mk₀ (S.map R).f) (aZr 1))) (zAd 1)
   exact ⟨Ext.addEquiv₀ x, cA (fun t ↦ t.comp hSR.extClass (zAd 1))
    (Ext.addEquiv₀.symm_apply_apply x)⟩
  let e3 : (L.obj A ⟶ S.X₃) ≃+ (A ⟶ R.obj S.X₃) :=
   { toFun := (adj.homEquiv A S.X₃).toFun
     invFun := (adj.homEquiv A S.X₃).invFun
     left_inv := (adj.homEquiv A S.X₃).left_inv
     right_inv := (adj.homEquiv A S.X₃).right_inv
     map_add' := fun _ _ ↦ by dsimp [Adjunction.homEquiv]; rw [R.map_add, Preadditive.comp_add] }
  have hmem : ∀ f : L.obj A ⟶ S.X₃, f ∈ δL.ker ↔ e3 f ∈ δR.ker := fun f ↦ ⟨fun hf ↦ by
   obtain ⟨g, rfl⟩ := (yq (L.obj A) S hS f).mp hf
   refine (yq A (S.map R) hSR (e3 (g ≫ S.g))).mpr
    ⟨adj.homEquiv A J g, (adj.homEquiv_naturality_right g S.g).symm⟩,
   fun hf ↦ by
    obtain ⟨g, hg⟩ := (yq A (S.map R) hSR (e3 f)).mp hf
    refine (yq (L.obj A) S hS f).mpr ⟨(adj.homEquiv A J).symm g, ?_⟩
    apply (adj.homEquiv A S.X₃).injective
    exact (adj.homEquiv_naturality_right _ S.g).trans
     ((cA (· ≫ R.map S.g) ((adj.homEquiv A J).apply_symm_apply g)).trans hg)⟩
  let qHom : ((L.obj A ⟶ S.X₃) ⧸ δL.ker) →+ ((A ⟶ R.obj S.X₃) ⧸ δR.ker) :=
   QuotientAddGroup.lift δL.ker ((QuotientAddGroup.mk' δR.ker).comp e3.toAddMonoidHom)
    fun f hf ↦ (QuotientAddGroup.eq_zero_iff _).mpr ((hmem f).mp hf)
  have hqBij : Bijective qHom := ⟨fun x1 x2 hx ↦ by
   obtain ⟨f1, rfl⟩ := QuotientAddGroup.mk_surjective x1
   obtain ⟨f2, rfl⟩ := QuotientAddGroup.mk_surjective x2
   have hx' : QuotientAddGroup.mk (s := δR.ker) (e3 (f1 - f2)) = 0 := by
    rw [sSB]; exact sZ.mpr hx
   exact sZ.mp ((QuotientAddGroup.eq_zero_iff _).mpr
    ((hmem (f1 - f2)).mpr ((QuotientAddGroup.eq_zero_iff _).mp hx'))),
   fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective y; exact ⟨QuotientAddGroup.mk (e3.symm g), by
     change QuotientAddGroup.mk (e3 (e3.symm g)) = QuotientAddGroup.mk g; rw [e3.apply_symm_apply]⟩⟩
  exact (QuotientAddGroup.quotientKerEquivOfSurjective δL hδL).symm.trans
   ((AddEquiv.ofBijective qHom hqBij).trans (QuotientAddGroup.quotientKerEquivOfSurjective δR hδR))
 | m + 2, B => by
  let J : C2 := Injective.under B; let ι : B ⟶ J := Injective.ι B
  have hRJ : Injective (R.obj J) :=
   { factors := fun g f _ ↦
      ⟨adj.homEquiv _ J (Injective.factorThru ((adj.homEquiv _ J).symm g) (L.map f)),
       by rw [← adj.homEquiv_naturality_left, Injective.comp_factorThru, eAs]⟩ }
  let S := sMk ι (cP ι) (cC ι); have hS : S.ShortExact := { exact := xCk ι }
  have hSR : (S.map R).ShortExact := hR S hS
  have _ : Injective S.X₂ := inferInstanceAs (Injective J); have _ : Injective (S.map R).X₂ := hRJ
  have d : Bijective (hS.extClass.postcomp (L.obj A) (rfl : (m + 1) + 1 = m + 2)) :=
   ⟨fun a b hab ↦ sZ.mp (by
    have hsub : (a - b).comp hS.extClass (rfl : (m + 1) + 1 = m + 2) = 0 :=
     ((hS.extClass.postcomp (L.obj A) rfl).map_sub a b).trans (sZ.mpr hab)
    obtain ⟨c, hc⟩ := vS3 _ hS (a - b) rfl hsub
    rw [← hc, eZi c, eZr]), fun y ↦ vS1 _ hS y (eZi (y.comp (Ext.mk₀ S.f) (aZr _))) rfl⟩
  have e : Bijective (hSR.extClass.postcomp A (rfl : (m + 1) + 1 = m + 2)) :=
   ⟨fun a b hab ↦ sZ.mp (by
    have hsub : (a - b).comp hSR.extClass (rfl : (m + 1) + 1 = m + 2) = 0 :=
     ((hSR.extClass.postcomp A rfl).map_sub a b).trans (sZ.mpr hab)
    obtain ⟨c, hc⟩ := vS3 _ hSR (a - b) rfl hsub
    rw [← hc, eZi c, eZr]), fun y ↦ vS1 _ hSR y (eZi (y.comp (Ext.mk₀ (S.map R).f) (aZr _))) rfl⟩
  exact (AddEquiv.ofBijective _ d).symm.trans
   ((ya adj hR A (m + 1) S.X₃).trans (AddEquiv.ofBijective _ e))
private instance ju {X : TopCat.{u}} (U : Opens X) : (zl U).Additive := { map_add := rfl }
/-!
## Section 3. Homological Infrastructure on `X.Modules` and Skyscraper Injective Dimension

We establish the unconditional `O_X`-module machinery valid on arbitrary schemes `X : Scheme.{u}`:
exact zero-`by` skyscraper `O_X`-modules `skyscraperModule X x N` adjoint to the exact stalk
functor `M |-> M_x`, Godement injective embeddings (`EnoughInjectives X.Modules`), the unconditional
exact equality `injectiveDimension (skyscraperModule X x N) = injectiveDimension N`, exact open
extension by zero `j_!` and closed truncation `M |-> M_{X \ U}` on `X.Modules`, the local-cohomology
comparison identifying `Ext^q_{O_X}((O_X)_{X \ U}, M)` with `Ext^q_{Ab}(Z_{X \ U}, M_ab)` (yielding
Grothendieck local vanishing on `X.Modules`), and finite-open-cover gluing of injective dimension.
-/

/-- The skyscraper `O_X`-module `i_{x, *}(N)` attached to a point `x : X` and a module `N` over the
stalk `O_{X, x}`: its sections over an open `V subseteq X` are `PLift (x in V) -> N` with scalar
action
through the germ homomorphism `Gamma(X, V) -> O_{X, x}`, and its restriction maps are canonical
reindexing. -/
noncomputable def skyscraperModule (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) : X.Modules where
  val :=
    { obj := fun V ↦
        letI : ∀ _ : PLift (x ∈ V.unop), Module (X.ringCatSheaf.obj.obj V) N :=
          fun h ↦ Module.compHom N (X.presheaf.germ V.unop x h.down).hom
        ModuleCat.of (X.ringCatSheaf.obj.obj V) (PLift (x ∈ V.unop) → N)
      map := fun {V W} i ↦
        letI : ∀ _ : PLift (x ∈ V.unop), Module (X.ringCatSheaf.obj.obj V) N :=
          fun h ↦ Module.compHom N (X.presheaf.germ V.unop x h.down).hom
        letI : ∀ _ : PLift (x ∈ W.unop), Module (X.ringCatSheaf.obj.obj W) N :=
          fun h ↦ Module.compHom N (X.presheaf.germ W.unop x h.down).hom
        letI : Module (X.ringCatSheaf.obj.obj V) (PLift (x ∈ W.unop) → N) :=
          Module.compHom (PLift (x ∈ W.unop) → N) (X.ringCatSheaf.obj.map i).hom
        ModuleCat.ofHom
          { toFun := fun (s : PLift (x ∈ V.unop) → N) (hW : PLift (x ∈ W.unop)) ↦
              s ⟨i.unop.le hW.down⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun r s ↦ funext fun hW ↦
              congrArg (fun t : X.presheaf.stalk x ↦ t • s ⟨i.unop.le hW.down⟩)
                (TopCat.Presheaf.germ_res_apply X.presheaf i.unop x hW.down r).symm }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  isSheaf :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun _ W sf hsf ↦
      Classical.byCases
        (fun h : ∃ a, x ∈ W a ↦
          ⟨fun _ ↦ sf h.choose ⟨h.choose_spec⟩,
           fun a ↦ funext fun ha ↦
             (congrFun (hsf a h.choose)
               ⟨show x ∈ W a ⊓ W h.choose from ⟨ha.down, h.choose_spec⟩⟩).symm,
           fun _ hg ↦ funext fun _ ↦ congrFun (hg h.choose) ⟨h.choose_spec⟩⟩)
        (fun h ↦
          ⟨0,
           fun a ↦ funext fun ha ↦ False.elim (h ⟨a, ha.down⟩),
           fun _ _ ↦ funext fun hx ↦
             False.elim (h (TopologicalSpace.Opens.mem_iSup.mp hx.down))⟩)

private abbrev sK (X : Scheme) := skyscraperModule X
private def zb (X : Scheme.{u}) : X.Modules ⥤ zc X.toTopCat :=
 SheafOfModules.toSheaf.{u} X.ringCatSheaf
private instance jF (X : Scheme.{u}) : (zb X).Additive :=
 inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Additive
private instance jG (X : Scheme.{u}) : (zb X).Faithful :=
 inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Faithful
private instance jC (X : Scheme.{u}) : (zb X).ReflectsIsomorphisms :=
 inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).ReflectsIsomorphisms
private instance jl (X : Scheme.{u}) : PreservesFiniteLimits (zb X) :=
 inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf))
private instance jh (X : Scheme.{u})
 (J : Type u) [SmallCategory J] : PreservesColimitsOfShape J (zb X) := by
 let a := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 (rO X))
 let sh := PresheafOfModules.sheafification.{u} (𝟙 (rO X))
 have : PreservesColimitsOfShape J (sh ⋙ SheafOfModules.toSheaf.{u} X.ringCatSheaf) :=
  inferInstanceAs (PreservesColimitsOfShape J (rPr.{u} (rO X) ⋙
   pH (grothendieckTopology X) AddCommGrpCat.{u}))
 refine ⟨fun {K} ↦ ?_⟩
 let eK : K ≅ (K ⋙ SheafOfModules.forget X.ringCatSheaf) ⋙ sh :=
  Functor.isoWhiskerLeft K (asIso a.counit).symm
 let c := colimit.isColimit (K ⋙ SheafOfModules.forget X.ringCatSheaf)
 have b : PreservesColimit ((K ⋙ SheafOfModules.forget X.ringCatSheaf) ⋙ sh) (zb X) :=
  preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves sh c)
   (isColimitOfPreserves (sh ⋙ SheafOfModules.toSheaf.{u} X.ringCatSheaf) c)
 exact @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ (zb X) eK.symm b
private instance ji (X : Scheme.{u}) :
 PreservesFiniteColimits (zb X) := by
 refine ⟨fun J _ _ ↦ ?_⟩
 have : PreservesColimitsOfShape (AsSmall.{u} J) (zb X) := inferInstance
 exact preservesColimitsOfShape_of_equiv (AsSmall.equiv (C := J)).symm (zb X)
private lemma qW {X : Scheme.{u}} (M : X.Modules) :
 IsZero M ↔ ∀ x : X, IsZero (M.presheaf.stalk x) :=
 ⟨fun h x ↦ ((zb X ⋙ TopCat.Sheaf.forget _ _ ⋙ sF x).map_isZero h), fun h ↦ by
  have hz : IsZero ((zb X).obj M) := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr h
  exact (IsZero.iff_id_eq_zero M).mpr ((zb X).map_injective
   (((zb X).map_id M).trans ((hz.eq_of_src _ _).trans ((zb X).map_zero M M).symm)))⟩
private lemma yr {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) : IsIso φ ↔ ∀ x : X,
 IsIso ((sF x).map φ.mapPresheaf) :=
 ⟨fun _ x ↦ ((zb X ⋙ TopCat.Sheaf.forget _ _ ⋙ sF x).mapIso (asIso φ)).isIso_hom, fun h ↦ by
  have : IsIso ((zb X).map φ) :=
   (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso ((zb X).map φ)).mpr h
  exact isIso_of_reflects_iso φ (zb X)⟩
private lemma z2 {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) : Mono φ ↔ ∀ x : X,
 Mono ((sF x).map φ.mapPresheaf) :=
 ⟨fun _ x ↦ Functor.map_mono (zb X ⋙ TopCat.Sheaf.forget _ _ ⋙ sF x) φ, fun h ↦ by
  have : Mono ((zb X).map φ) := (qd ((zb X).map φ)).mpr h
  exact Functor.mono_of_mono_map (zb X) ‹_›⟩
private lemma ye {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) : Epi φ ↔ ∀ x : X,
 Epi ((sF x).map φ.mapPresheaf) :=
 ⟨fun _ x ↦ Functor.map_epi (zb X ⋙ TopCat.Sheaf.forget _ _ ⋙ sF x) φ,
  fun h ↦ Abelian.epi_of_cokernel_π_eq_zero φ (((qW (cokernel φ)).mpr fun x ↦ by
   let Fst := zb X ⋙ sFg X.toTopCat ⋙
    sF x
   have : Epi (Fst.map φ) := h x
   have hz : IsZero (cokernel (Fst.map φ)) := (IsZero.iff_id_eq_zero _).mpr ((cEp (cP _)).mp
    ((cEp (Fst.map φ)).mp (by rw [cId, cC, cZr, cZr])))
   exact hz.of_iso (asIso (cokernelComparison φ Fst)).symm).eq_of_tgt _ _)⟩
private lemma vO {X : Scheme.{u}} (S : ShortComplex X.Modules) :
 S.ShortExact ↔ (S.map (zb X)).ShortExact :=
 ⟨fun h ↦ h.map_of_exact (zb X), fun h ↦
  { mono_f := by have := h.mono_f; exact Functor.mono_of_mono_map (zb X) ‹_›
    epi_g := (ye S.g).mpr fun x ↦ by
     have : Epi ((zb X).map S.g) := h.epi_g
     exact Functor.map_epi (sFg X.toTopCat ⋙ sF x) ((zb X).map S.g)
    exact := by
     rw [ShortComplex.exact_iff_isZero_homology]
     have hz : IsZero ((zb X).obj S.homology) :=
      ((ShortComplex.exact_iff_isZero_homology _).mp h.exact).of_iso (S.mapHomologyIso (zb X)).symm
     exact (qW S.homology).mpr fun x ↦ (TopCat.Sheaf.forget _ _ ⋙ sF x).map_isZero hz }⟩
private lemma qk {X : Scheme.{u}} (S : ShortComplex X.Modules) : S.ShortExact ↔ ∀ x : X,
 (S.map (zb X ⋙ sFg X.toTopCat ⋙ sF x)).ShortExact :=
 ⟨fun h x ↦ h.map_of_exact _, fun h ↦
  { mono_f := (z2 S.f).mpr fun x ↦ (h x).mono_f
    epi_g := (ye S.g).mpr fun x ↦ (h x).epi_g
    exact := ((vO S).mpr
     { mono_f := (qd _).mpr fun x ↦ (h x).mono_f
       epi_g := by
        have : Epi S.g := (ye S.g).mpr fun x ↦ (h x).epi_g; exact Functor.map_epi (zb X) S.g
       exact := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
        fun x ↦ (h x).exact }).exact }⟩

/-- Canonical `O_{X, x}`-module structure on the stalk `M.presheaf.stalk x` of `M : X.Modules`. -/
noncomputable instance schemeModuleStalkModule (X : Scheme.{u}) (M : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  letI (i : (OpenNhds x)ᵒᵖ) :
      Module (((OpenNhds.inclusion x).op ⋙ X.ringCatSheaf.obj).obj i)
        (((OpenNhds.inclusion x).op ⋙ M.presheaf).obj i) :=
    inferInstanceAs (Module (X.ringCatSheaf.obj.obj (op i.unop.1)) (M.val.obj (op i.unop.1)))
  Limits.IsColimit.module ((OpenNhds.inclusion x).op ⋙ X.ringCatSheaf.obj)
    ((OpenNhds.inclusion x).op ⋙ M.presheaf)
    (fun _ _ _ ↦ M.val.map_smul _ _ _)
    (Limits.isColimitOfPreserves (forget₂ CommRingCat.{u} RingCat.{u})
      (Limits.colimit.isColimit ((OpenNhds.inclusion x).op ⋙ X.presheaf)))
    (Limits.colimit.isColimit ((OpenNhds.inclusion x).op ⋙ M.presheaf))

private lemma qz {X : Scheme.{u}} (M : X.Modules) (x : X) (U : X.Opens)
 (hx : x ∈ U) (r : (rO X).obj (op U)) (m : M.val.obj (op U)) :
 M.presheaf.germ U x hx (r • m) = X.presheaf.germ U x hx r • M.presheaf.germ U x hx m :=
 letI (i : (OpenNhds x)ᵒᵖ) :
  Module (((oIn x).op ⋙ (rO X)).obj i) (((oIn x).op ⋙ M.presheaf).obj i) :=
  inferInstanceAs (Module (X.ringCatSheaf.obj.obj (op i.unop.1)) (M.val.obj (op i.unop.1)))
 Limits.IsColimit.ι_smul ((oIn x).op ⋙ (rO X)) ((oIn x).op ⋙ M.presheaf)
  (fun _ _ _ ↦ M.val.map_smul _ _ _)
  (Limits.isColimitOfPreserves (forget₂ CommRingCat.{u} RingCat.{u})
   (Limits.colimit.isColimit ((oIn x).op ⋙ X.presheaf)))
  (Limits.colimit.isColimit ((oIn x).op ⋙ M.presheaf))
  (op (⟨U, hx⟩ : OpenNhds x)) r m
private def ze (X : Scheme.{u}) (x : X) :
 X.Modules ⥤ ModuleCat.{u} ((pSt X) x) where
 obj M := mO ((pSt X) x) (M.presheaf.stalk x)
 map {M N} φ := mH
  { toFun := (sF x).map φ.mapPresheaf
    map_add' := mA _
    map_smul' := fun r m ↦ by
     obtain ⟨U, hxU, r₀, rfl⟩ := xG X.presheaf r; obtain ⟨V, hxV, m0, rfl⟩ := xG M.presheaf m
     have hxUV : x ∈ U ⊓ V := ⟨hxU, hxV⟩; let r' := X.presheaf.map (oL (iL : U ⊓ V ≤ U)).op r₀
     let m' := M.presheaf.map (oL (iR : U ⊓ V ≤ V)).op m0
     have hr0 := gR X.presheaf (oL (iL : U ⊓ V ≤ U)) x hxUV r₀
     have hm0 := gR M.presheaf (oL (iR : U ⊓ V ≤ V)) x hxUV m0
     have hg1 := sM (U ⊓ V) x hxUV φ.mapPresheaf (r' • m')
     have hg2 := sM (U ⊓ V) x hxUV φ.mapPresheaf m'; have hs1 := qz M x (U ⊓ V) hxUV r' m'
     have hs2 := qz N x (U ⊓ V) hxUV r' (φ.app (U ⊓ V) m')
     change (show N.presheaf.stalk x from
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.mapPresheaf)
       (X.presheaf.germ U x hxU r₀ • M.presheaf.germ V x hxV m0)) =
      X.presheaf.germ U x hxU r₀ • (show N.presheaf.stalk x from
       ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.mapPresheaf)
        (M.presheaf.germ V x hxV m0))
     rw [← hr0, ← hm0, ← hs1]
     exact hg1.trans ((cA (N.presheaf.germ (U ⊓ V) x hxUV)
      (φ.app_smul r' m')).trans (hs2.trans (cA _ hg2.symm))) }
 map_id M := mX (lEx fun m ↦ by
  change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (𝟙 M.presheaf)) m = m
  rw [CategoryTheory.Functor.map_id]; rfl)
 map_comp f g := mX (lEx fun m ↦ by
  change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
   (f.mapPresheaf ≫ g.mapPresheaf)) m = _
  rw [CategoryTheory.Functor.map_comp]; rfl)
private instance jv (X : Scheme.{u}) (x : X) :
 (ze X x).Additive where
 map_add {M N} f g := mX (lEx fun m ↦ by
  change ((TopCat.Sheaf.forget _ _ ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
   ((zb X).map (f + g))) m = _
  rw [Functor.map_add, Functor.map_add]; rfl)
private def qs (X : Scheme.{u}) (x : X) :
 ModuleCat.{u} ((pSt X) x) ⥤ X.Modules where
 obj N := sK X x N
 map {N1 N2} f :=
  { val :=
     { app := fun V ↦
        letI : ∀ _ : PLift (x ∈ V.unop), Module ((rO X).obj V) N1 :=
         fun h ↦ Module.compHom N1 (X.presheaf.germ V.unop x h.down).hom
        letI : ∀ _ : PLift (x ∈ V.unop), Module ((rO X).obj V) N2 :=
         fun h ↦ Module.compHom N2 (X.presheaf.germ V.unop x h.down).hom
        mH
        { toFun := fun (s : PLift (x ∈ V.unop) → N1) (h : PLift (x ∈ V.unop)) ↦ f (s h)
          map_add' := fun s1 s2 ↦ fX fun h ↦ mA f.hom (s1 h) (s2 h)
          map_smul' := fun r s ↦ fX fun h ↦
           f.hom.map_smul (X.presheaf.germ V.unop x h.down r) (s h) }
       naturality := fun _ ↦ mX (lEx fun _ ↦ rfl) } }
 map_id _ := sOE (pOE fun _ ↦ mX (lEx fun _ ↦ rfl))
 map_comp _ _ := sOE (pOE fun _ ↦ mX (lEx fun _ ↦ rfl))
private instance jm (X : Scheme.{u}) (x : X) :
 (qs X x).Additive where
 map_add := rfl
private def y7 {X : Scheme.{u}} {x : X} (M : X.Modules)
 {N : ModuleCat.{u} ((pSt X) x)} (φ : M ⟶ sK X x N) :
 Cocone ((oIn x).op ⋙ M.presheaf) where
 pt := aO N
 ι :=
  { app := fun V ↦ aH
     { toFun := fun m ↦ φ.val.app (op V.unop.1) m ⟨V.unop.2⟩
       map_zero' := cF (mZ (φ.val.app (op V.unop.1)).hom) ⟨V.unop.2⟩
       map_add' := fun a b ↦ cF (mA (φ.val.app (op V.unop.1)).hom a b) ⟨V.unop.2⟩ }
    naturality := fun {_ V2} i ↦ aX fun m ↦ cF (nAp φ.val ((oIn x).op.map i) m) ⟨V2.unop.2⟩ }
private lemma y3 {X : Scheme.{u}} {x : X} (M : X.Modules)
 {N : ModuleCat.{u} ((pSt X) x)} (φ : M ⟶ sK X x N)
 (V : X.Opens) (hxV : x ∈ V) (m : M.val.obj (op V)) :
 (colimit.desc ((oIn x).op ⋙ M.presheaf) (y7 M φ))
  (M.presheaf.germ V x hxV m) = φ.val.app (op V) m ⟨hxV⟩ :=
 cH (cZd (y7 M φ) (op (⟨V, hxV⟩ : OpenNhds x))) m
private def v1 {X : Scheme.{u}} {x : X} {M : X.Modules}
 {N : ModuleCat.{u} ((pSt X) x)} (f : (ze X x).obj M ⟶ N) :
 M ⟶ sK X x N where
 val :=
  { app := fun V ↦
     letI : ∀ _ : PLift (x ∈ V.unop), Module ((rO X).obj V) N :=
      fun h ↦ Module.compHom N (X.presheaf.germ V.unop x h.down).hom
     mH
      { toFun := fun (m : M.val.obj V) (h : PLift (x ∈ V.unop)) ↦
         f (M.presheaf.germ V.unop x h.down m)
        map_add' := fun m1 m2 ↦ fX fun h ↦
         (cA f (mA (M.presheaf.germ V.unop x h.down).hom m1 m2)).trans (mA f.hom _ _)
        map_smul' := fun r m ↦ fX fun h ↦ (cA f (qz M x V.unop h.down r m)).trans
         (f.hom.map_smul _ _) }
    naturality := fun {_ _} i ↦ mX (lEx fun m ↦ fX fun hW ↦
     cA f (gR M.presheaf i.unop x hW.down m)) }
private def qA {X : Scheme.{u}} {x : X} {M : X.Modules}
 {N : ModuleCat.{u} ((pSt X) x)} (φ : M ⟶ sK X x N) :
 (ze X x).obj M ⟶ N :=
 let descAb := colimit.desc ((oIn x).op ⋙ M.presheaf) (y7 M φ)
 mH
  { toFun := descAb
    map_add' := mA descAb.hom
    map_smul' := fun r m ↦ by
     obtain ⟨U, hxU, r₀, rfl⟩ := xG X.presheaf r; obtain ⟨V, hxV, m0, rfl⟩ := xG M.presheaf m
     have hxUV : x ∈ U ⊓ V := ⟨hxU, hxV⟩; let r' := X.presheaf.map (oL (iL : U ⊓ V ≤ U)).op r₀
     let m' := M.presheaf.map (oL (iR : U ⊓ V ≤ V)).op m0
     rw [← gR X.presheaf (oL (iL : U ⊓ V ≤ U)) x hxUV r₀,
      ← gR M.presheaf (oL (iR : U ⊓ V ≤ V)) x hxUV m0, ← qz M x (U ⊓ V) hxUV r' m']
     exact (y3 M φ (U ⊓ V) hxUV (r' • m')).trans
      ((cF ((φ.val.app (op (U ⊓ V))).hom.map_smul r' m') ⟨hxUV⟩).trans
       (cA _ (y3 M φ (U ⊓ V) hxUV m').symm)) }
private lemma qx {X : Scheme.{u}} {x : X} {M : X.Modules}
 {N : ModuleCat.{u} ((pSt X) x)} (φ : M ⟶ sK X x N)
 (V : X.Opens) (hxV : x ∈ V) (m : M.val.obj (op V)) :
 qA φ (M.presheaf.germ V x hxV m) = φ.val.app (op V) m ⟨hxV⟩ :=
 y3 M φ V hxV m
private lemma wE {X : Scheme.{u}} {x : X} {M1 M2 : X.Modules}
 {N : ModuleCat.{u} ((pSt X) x)} (ψ : M1 ⟶ M2) (φ : M2 ⟶ sK X x N) :
 qA (ψ ≫ φ) = (ze X x).map ψ ≫ qA φ :=
 mX (lEx fun m ↦ by
  obtain ⟨V, hxV, m0, rfl⟩ := xG M1.presheaf m
  change qA (ψ ≫ φ) (M1.presheaf.germ V x hxV m0) =
   qA φ (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ψ.mapPresheaf)
    (M1.presheaf.germ V x hxV m0))
  refine (qx (ψ ≫ φ) V hxV m0).trans ?_
  refine (qx φ V hxV (ψ.val.app (op V) m0)).symm.trans ?_
  exact cA (qA φ) (sM V x hxV ψ.mapPresheaf m0).symm)
private def qg (X : Scheme.{u}) (x : X) : ze X x ⊣ qs X x := Adjunction.mkOfHomEquiv
 { homEquiv := fun M N ↦
    { toFun := v1
      invFun := qA
      left_inv := fun f ↦ mX (lEx fun m ↦ by
       obtain ⟨V, hxV, m0, rfl⟩ := xG M.presheaf m; exact qx (v1 f) V hxV m0)
      right_inv := fun φ ↦ sOE (pOE fun V ↦ mX (lEx fun m ↦ fX fun h ↦ qx φ V.unop h.down m)) }
   homEquiv_naturality_left_symm := fun ψ φ ↦ wE ψ φ
   homEquiv_naturality_right := fun _ _ ↦ sOE (pOE fun _ ↦ mX (lEx fun _ ↦ fX fun _ ↦ rfl)) }
private def qK (X : Scheme.{u}) {x y : X}
 (hxy : ∀ V : X.Opens, y ∈ V → x ∈ V) (N : ModuleCat.{u} ((pSt X) x)) :
 Cocone ((oIn y).op ⋙ (sK X x N).presheaf) where
 pt := aO N
 ι :=
  { app := fun V ↦ aH
     { toFun := fun s ↦ s ⟨hxy V.unop.1 V.unop.2⟩
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl }
    naturality := fun _ _ _ ↦ rfl }
private def qo (X : Scheme.{u}) {x y : X}
 (hxy : ∀ V : X.Opens, y ∈ V → x ∈ V) (N : ModuleCat.{u} ((pSt X) x)) :
 (sK X x N).presheaf.stalk y ≅ aO N where
 hom := colimit.desc _ (qK X hxy N)
 inv := aH
  { toFun := fun n _ ↦ n, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } ≫
  (sK X x N).presheaf.germ ⊤ y trivial
 hom_inv_id := xS _ fun V hyV ↦ aX fun s ↦ by
  have h1 : (colimit.desc _ (qK X hxy N)) ((sK X x N).presheaf.germ V y hyV s) = s ⟨hxy V hyV⟩ :=
   cH (cZd (qK X hxy N) (op (⟨V, hyV⟩ : OpenNhds y))) s
  change (skyscraperModule X x N).presheaf.germ ⊤ y trivial (fun _ ↦ (colimit.desc _ (qK X hxy N))
   ((skyscraperModule X x N).presheaf.germ V y hyV s)) =
   (skyscraperModule X x N).presheaf.germ V y hyV s
  rw [h1, ← gR (skyscraperModule X x N).presheaf
   (oL (lTp : V ≤ ⊤)) y hyV (fun _ : PLift (x ∈ (⊤ : X.Opens)) ↦ s ⟨hxy V hyV⟩)]
  exact cA ((sK X x N).presheaf.germ V y hyV) (fX fun _ ↦ rfl)
 inv_hom_id := aX fun n ↦ cH (cZd (qK X hxy N) (op (⟨⊤, trivial⟩ : OpenNhds y))) (fun _ ↦ n)
private def z6 (X : Scheme.{u}) (x : X) (N : ModuleCat.{u} ((pSt X) x)) :
 (ze X x).obj (sK X x N) ≅ N :=
 let e := qo X (fun _ h ↦ h) N
 { hom := qA (𝟙 (sK X x N))
   inv := mH
    { toFun := e.inv
      map_add' := mA e.inv.hom
      map_smul' := fun r n ↦ by
       obtain ⟨V, hxV, r₀, rfl⟩ := xG X.presheaf r
       have hc : ∀ m : N, e.inv m = (sK X x N).presheaf.germ V x hxV (fun _ ↦ m) := fun m ↦
        (gR (sK X x N).presheaf (oL (lTp : V ≤ ⊤)) x hxV
         (fun _ : PLift (x ∈ (⊤ : X.Opens)) ↦ m)).symm
       exact (hc (X.presheaf.germ V x hxV r₀ • n)).trans
        ((qz (sK X x N) x V hxV r₀ (fun _ ↦ n)).trans (cA _ (hc n).symm)) }
   hom_inv_id := mX (lEx fun m ↦ by
    obtain ⟨V, hxV, s, rfl⟩ := xG (sK X x N).presheaf m
    exact (cA (fun z ↦ e.inv z) (qx (𝟙 (sK X x N)) V hxV s)).trans
     (gR (sK X x N).presheaf (oL (lTp : V ≤ ⊤)) x hxV
      (fun _ : PLift (x ∈ (⊤ : X.Opens)) ↦ s ⟨hxV⟩)).symm)
   inv_hom_id := mX (lEx fun n ↦ qx (𝟙 (sK X x N)) ⊤ trivial (fun _ ↦ n)) }
private lemma yk (X : Scheme.{u}) {x y : X}
 (e : ∃ V : X.Opens, y ∈ V ∧ x ∉ V) (N : ModuleCat.{u} ((pSt X) x)) :
 IsZero ((sK X x N).presheaf.stalk y) := by
 obtain ⟨V0, c, d⟩ := e; rw [aZ]; refine sI fun a b ↦ sZ.mp ?_
 obtain ⟨V, g, s, hs⟩ := xG (sK X x N).presheaf (a - b)
 rw [← hs, ← gR (skyscraperModule X x N).presheaf
  (oL (iL : V ⊓ V0 ≤ V)) y (show y ∈ V ⊓ V0 from ⟨g, c⟩) s]
 have f : (sK X x N).presheaf.map (oL (iL : V ⊓ V0 ≤ V)).op s = 0 := fX fun h ↦ absurd h.down.2 d
 rw [f, mZ]
private lemma wF (X : Scheme.{u}) (x : X) (J : ModuleCat.{u} ((pSt X) x)) [Injective J] :
 Injective (sK X x J) where
 factors g f _ := by
  have : Mono ((ze X x).map f) := (mM _).mpr ((aM _).mp ((z2 f).mp inferInstance x))
  let a := qg X x; let g' : _ ⟶ (qs X x).obj J := g
  let k := Injective.factorThru ((a.homEquiv _ J).symm g') ((ze X x).map f)
  refine ⟨a.homEquiv _ J k, ?_⟩
  exact (a.homEquiv_naturality_left f k).symm.trans
   ((cA (a.homEquiv _ J) (Injective.comp_factorThru _ _)).trans
    ((a.homEquiv _ J).apply_symm_apply g'))
private instance jj (X : Scheme.{u}) : EnoughInjectives X.Modules where
 presentation M := by
  let F : X → X.Modules := fun x ↦
   sK X x (Injective.under ((ze X x).obj M))
  let ιx : ∀ x : X, M ⟶ F x := fun x ↦
   (qg X x).homEquiv M _ (Injective.ι ((ze X x).obj M))
  let P : X.Modules := ∏ᶜ F; let ι : M ⟶ P := Pi.lift ιx
  have hP : Injective P :=
   { factors := fun g f _ ↦ by
      have : ∀ x : X, Injective (F x) := fun x ↦ wF X x _
      refine ⟨Pi.lift fun x ↦ Injective.factorThru (g ≫ Pi.π F x) f,
       Limits.Pi.hom_ext _ _ fun x ↦ by
        rw [cAs, Pi.lift_π, Injective.comp_factorThru]⟩ }
  have hι : Mono ι := (z2 ι).mpr fun x ↦ by
   rw [aM]; intro a b hab; have e : ι ≫ Pi.π F x = ιx x := Pi.lift_π _ x
   have c : ∀ m : M.presheaf.stalk x, (z6 X x _).hom (((ze X x).map (ιx x)) m) =
    (Injective.ι ((ze X x).obj M)) m := fun m ↦ by
    obtain ⟨V, i, m0, rfl⟩ := xG M.presheaf m; have h1 := sM V x i (ιx x).mapPresheaf m0
    refine (cA (z6 X x _).hom h1).trans ?_
    exact (qx (𝟙 (F x)) V i ((ιx x).val.app (op V) m0)).trans rfl
   have d : ∀ m : M.presheaf.stalk x, ((ze X x).map (ιx x)) m =
    ((ze X x).map (Pi.π F x)) (((ze X x).map ι) m) := fun m ↦
    cH ((cA (ze X x).map e.symm).trans ((ze X x).map_comp ι (Pi.π F x))) m
   have j : (Injective.ι ((ze X x).obj M)) a =
    (Injective.ι ((ze X x).obj M)) b := by
    rw [← c a, ← c b, d a, d b]; exact cA _ (cA _ hab)
   exact (mM (Injective.ι ((ze X x).obj M))).mp inferInstance j
  exact Nonempty.intro { J := P, injective := hP, f := ι, mono := hι }
private instance w3 (X : Scheme.{u}) : HasExt.{u} X.Modules :=
 hasExt_of_enoughInjectives.{u} X.Modules
private lemma qm {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C] (M : C) (n : ℕ) :
 HasInjectiveDimensionLE M n ↔ ∀ (H : C) (q : ℕ), n + 1 ≤ q → Subsingleton (Ext H M q) :=
 ⟨fun h H q hq ↦ sI fun a b ↦ by
  have h0 : ∀ (r : ℕ), n + 1 ≤ r → ∀ ⦃Y : C⦄ (e : Ext Y M r), e = 0 :=
   (hasInjectiveDimensionLT_iff (X := M) (n := n + 1)).mp h
  exact (h0 q hq a).trans (h0 q hq b).symm, fun h ↦ by
   change HasInjectiveDimensionLT M (n + 1); rw [hasInjectiveDimensionLT_iff]
   exact fun q hq H x ↦ (h H q hq).elim x 0⟩
private lemma yc {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C] [HasExt.{u} C]
 [HasCoproducts.{u} C] {ι : Type u} (f : ι → C) :
 ∀ (q : ℕ) (Y : C), (∀ i : ι, Subsingleton (Ext (f i) Y q)) → Subsingleton (Ext (∐ f) Y q)
 | 0, Y, h => sI fun a b ↦ Ext.addEquiv₀.injective (sHe _ _ fun i ↦
  (mBj (f i) Y).injective ((h i).elim _ _))
 | 1, Y, h => by
  let J : C := Injective.under Y; let ιY : Y ⟶ J := Injective.ι Y
  let S := sMk ιY (cP ιY) (cC ιY); have hS : S.ShortExact := { exact := xCk ιY }
  have : Injective S.X₂ := inferInstanceAs (Injective J); refine sI fun a b ↦ sZ.mp ?_
  obtain ⟨c₀, hc₀⟩ := vS1 _ hS (a - b) (eZi ((a - b).comp (Ext.mk₀ S.f) (aZr 1))) (zAd 1)
  obtain ⟨c, rfl⟩ := (mBj (∐ f) S.X₃).surjective c₀
  have hlift : ∀ i : ι, ∃ gi : f i ⟶ S.X₂, gi ≫ S.g = Sigma.ι f i ≫ c := fun i ↦
   (yq (f i) S hS (Sigma.ι f i ≫ c)).mp ((h i).elim _ _)
  let g : ∐ f ⟶ S.X₂ := Sigma.desc fun i ↦ (hlift i).choose
  have hgc : g ≫ S.g = c := sHe _ _ fun i ↦ by
   rw [Sigma.ι_desc_assoc, (hlift i).choose_spec]
  have h0 : (Ext.mk₀ c).comp hS.extClass (zAd 1) = 0 := by
   rw [← hgc, ← mKM, cA2 _ _ _ (zAd 1), hS.comp_extClass]; exact mZ ((Ext.mk₀ g).precomp Y (zAd 1))
  exact hc₀.symm.trans h0
 | r + 2, Y, h => by
  let J : C := Injective.under Y; let ιY : Y ⟶ J := Injective.ι Y
  let S := sMk ιY (cP ιY) (cC ιY); have hS : S.ShortExact := { exact := xCk ιY }
  have : Injective S.X₂ := inferInstanceAs (Injective J)
  have hQ : ∀ i : ι, Subsingleton (Ext (f i) S.X₃ (r + 1)) := fun i ↦ q2 hS
   (sI fun x y ↦ (eZi x).trans (eZi y).symm) (h i)
  exact yh hS (yc f (r + 1) S.X₃ hQ) (sI fun x y ↦ (eZi x).trans (eZi y).symm)
private lemma wO {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
 {A B : C} (hr : Retract A B) {Y : C} {q : ℕ} (h : Subsingleton (Ext B Y q)) :
 Subsingleton (Ext A Y q) :=
 sI fun a b ↦ by
  have heq : (Ext.mk₀ hr.r).comp a (zAd q) = (Ext.mk₀ hr.r).comp b (zAd q) := h.elim _ _
  have hid : ∀ x : Ext A Y q,
   (Ext.mk₀ hr.i).comp ((Ext.mk₀ hr.r).comp x (zAd q)) (zAd q) = x := fun x ↦
   (cA2 (Ext.mk₀ hr.i) (Ext.mk₀ hr.r) x (zAd q)).symm.trans ((cA (fun t ↦ t.comp x (zAd q))
    ((mKM hr.i hr.r).trans (cA Ext.mk₀ hr.retract))).trans
    (eMi x))
  exact (hid a).symm.trans ((cA (fun t ↦ (Ext.mk₀ hr.i).comp t (zAd q)) heq).trans (hid b))
private lemma zKι_image_opensSub {X : Scheme.{u}} (U V : X.Opens) (hV : V ≤ U) :
 U.ι ''ᵁ (zh (X := X.toTopCat) U V hV) = V :=
 zw (X := X.toTopCat) hV
private def qH {X : Scheme.{u}} (U V : X.Opens) (hV : V ≤ U) : (rO X).obj (op V) ⟶
 U.toScheme.ringCatSheaf.obj.obj (op (zh (X := X.toTopCat) U V hV)) :=
 (rO X).map (eH (zKι_image_opensSub U V hV)).op
private abbrev qe {X : Scheme.{u}} (U : X.Opens)
 (M : U.toScheme.Modules) (V : X.Opensᵒᵖ) : Type u :=
 ∀ h : PLift (V.unop ≤ U), M.val.obj (op (zh (X := X.toTopCat) U V.unop h.down))
private abbrev zZ {X : Scheme.{u}} (U : X.Opens) (M : U.toScheme.Modules) (V : X.Opensᵒᵖ) :
 Module ((rO X).obj V) (qe U M V) :=
 @Pi.module (PLift (V.unop ≤ U)) (fun h ↦ M.val.obj (op (zh (X := X.toTopCat) U V.unop h.down)))
  ((rO X).obj V) _ _ fun h ↦ Module.compHom (M.val.obj (op (zh (X := X.toTopCat) U V.unop h.down)))
   (qH U V.unop h.down).hom
private def qt {X : Scheme.{u}} (U : X.Opens)
 (M : U.toScheme.Modules) (V : X.Opensᵒᵖ) : ModuleCat.{u} ((rO X).obj V) :=
 letI := zZ U M V
 mO ((rO X).obj V) (qe U M V)
private def zV {X : Scheme.{u}} (U : X.Opens) (M : U.toScheme.Modules) {V W : X.Opensᵒᵖ} (i : V ⟶ W)
 (s : qe U M V) (hW : PLift (W.unop ≤ U)) :
 M.val.obj (op (zh (X := X.toTopCat) U W.unop hW.down)) :=
 @dite _ (V.unop ≤ U) (Classical.propDecidable _)
  (fun hV ↦ M.val.map (oL (zE (X := X.toTopCat) hV hW.down i.unop.le)).op (s ⟨hV⟩))
  (fun _ ↦ 0)
private lemma z1 {X : Scheme.{u}} (U : X.Opens)
 (M : U.toScheme.Modules) {V W : X.Opensᵒᵖ} (i : V ⟶ W)
 (s : qe U M V) (hW : PLift (W.unop ≤ U)) (hV : V.unop ≤ U) :
 zV U M i s hW = M.val.map (oL (zE (X := X.toTopCat) hV hW.down i.unop.le)).op (s ⟨hV⟩) :=
 @dif_pos (V.unop ≤ U) (Classical.propDecidable _) hV _ _ (fun _ ↦ 0)
private lemma qf {X : Scheme.{u}} (U : X.Opens)
 (M : U.toScheme.Modules) {V W : X.Opensᵒᵖ} (i : V ⟶ W)
 (s : qe U M V) (hW : PLift (W.unop ≤ U)) (hV : ¬ V.unop ≤ U) :
 zV U M i s hW = 0 :=
 @dif_neg (V.unop ≤ U) (Classical.propDecidable _) hV _ _ (fun _ ↦ 0)
private lemma wP {X : Scheme.{u}} (U : X.Opens) {V W : X.Opensᵒᵖ}
 (i : V ⟶ W) (hV : V.unop ≤ U) (hW : W.unop ≤ U) (r : (rO X).obj V) :
 U.toScheme.ringCatSheaf.obj.map (oL (zE (X := X.toTopCat) hV hW i.unop.le)).op (qH U V.unop hV r) =
  qH U W.unop hW ((rO X).map i r) := by
 have hc : (rO X).map (eH (zKι_image_opensSub U V.unop hV)).op ≫ (rO X).map
  (oL (U.ι.opensFunctor.map (oL (zE (X := X.toTopCat) hV hW i.unop.le))).le).op =
  (rO X).map i ≫ (rO X).map (eH (zKι_image_opensSub U W.unop hW)).op := by
  rw [← X.ringCatSheaf.obj.map_comp, ← X.ringCatSheaf.obj.map_comp]; exact cA (rO X).map (sEl _ _)
 exact cH hc r
private def yd {X : Scheme.{u}} (U : X.Opens)
 (M : U.toScheme.Modules) {V W : X.Opensᵒᵖ} (i : V ⟶ W) :
 qt U M V ⟶ (ModuleCat.restrictScalars ((rO X).map i).hom).obj (qt U M W) :=
 letI := zZ U M V
 letI : Module ((rO X).obj V) (qt U M W) :=
  Module.compHom (qt U M W) ((rO X).map i).hom
 ModuleCat.ofHom (X := qe U M V) (Y := qt U M W)
  { toFun := zV U M i
    map_add' := fun s1 s2 ↦ fX fun hW ↦ by
     change zV U M i (s1 + s2) hW = zV U M i s1 hW + zV U M i s2 hW; by_cases hV : V.unop ≤ U
     · rw [z1 _ _ _ _ _ hV, z1 _ _ _ _ _ hV, z1 _ _ _ _ _ hV]
       exact mA (M.val.map _).hom (s1 ⟨hV⟩) (s2 ⟨hV⟩)
     · rw [qf _ _ _ _ _ hV, qf _ _ _ _ _ hV, qf _ _ _ _ _ hV, aZr]
    map_smul' := fun r s ↦ fX fun hW ↦ by
     change zV U M i (r • s) hW = qH U W.unop hW.down (X.ringCatSheaf.obj.map i r) • zV U M i s hW
     by_cases hV : V.unop ≤ U
     · rw [z1 _ _ _ _ _ hV, z1 _ _ _ _ _ hV]
       exact (M.val.map_smul _ (qH U V.unop hV r) (s ⟨hV⟩)).trans (cA (· • M.val.map _ (s ⟨hV⟩))
        (wP U i hV hW.down r))
     · rw [qf _ _ _ _ _ hV, qf _ _ _ _ _ hV, sMz] }
private def z4 {X : Scheme.{u}} (U : X.Opens) :
 U.toScheme.Modules ⥤ PresheafOfModules.{u} (rO X) where
 obj M :=
  { obj := fun V ↦ qt U M V
    map := fun i ↦ yd U M i
    map_id := fun V ↦
     letI := zZ U M V
     mX (lEx fun s ↦ fX fun ⟨hV⟩ ↦ (z1 U M (𝟙 V) s ⟨hV⟩ hV).trans
      (cH (M.val.map_id (op (zh U V.unop hV))) (s ⟨hV⟩)))
    map_comp := fun {V1 V2 V3} i j ↦
     letI := zZ U M V1
     letI : Module ((rO X).obj V1) (qt U M V3) :=
      Module.compHom (qt U M V3) ((rO X).map (i ≫ j)).hom
     mX (lEx fun s ↦ fX fun ⟨h₃⟩ ↦ by
      have hl : (yd U M (i ≫ j)) s ⟨h₃⟩ = zV U M (i ≫ j) s ⟨h₃⟩ := rfl
      have hr : zV U M j (zV U M i s) ⟨h₃⟩ = (yd U M j) ((yd U M i) s) ⟨h₃⟩ := rfl
      refine hl.trans (Eq.trans ?_ hr)
      by_cases h1 : V1.unop ≤ U
      · have h2 : V2.unop ≤ U := i.unop.le.trans h1
        refine (z1 U M (i ≫ j) s ⟨h₃⟩ h1).trans (Eq.trans ?_
         ((cA (M.val.map (oL (zE h2 h₃ j.unop.le)).op) (z1 U M i s ⟨h2⟩ h1).symm).trans
          (z1 U M j (zV U M i s) ⟨h₃⟩ h2).symm))
        exact PresheafOfModules.map_comp_apply M.val (oL (zE h1 h2 i.unop.le)).op
         (oL (zE h2 h₃ j.unop.le)).op (s ⟨h1⟩)
      · refine (qf U M (i ≫ j) s ⟨h₃⟩ h1).trans ?_
        by_cases h2 : V2.unop ≤ U
        · refine Eq.trans ?_ (z1 U M j (zV U M i s) ⟨h₃⟩ h2).symm
          exact (mZ _).symm.trans (cA (M.val.map (oL (zE h2 h₃ j.unop.le)).op)
           (qf U M i s ⟨h2⟩ h1).symm)
        · exact (qf U M j (zV U M i s) ⟨h₃⟩ h2).symm) }
 map {M N} φ :=
  { app := fun V ↦
     letI := zZ U M V
     letI := zZ U N V
     mH
     { toFun := fun (s : qe U M V) (h : PLift (V.unop ≤ U)) ↦
        φ.val.app (op (zh (X := X.toTopCat) U V.unop h.down)) (s h)
       map_add' := fun s1 s2 ↦ fX fun h ↦ mA _ (s1 h) (s2 h)
       map_smul' := fun r s ↦ fX fun h ↦ (φ.val.app _).hom.map_smul (qH U V.unop h.down r) (s h) }
    naturality := fun {V W} i ↦
     letI := zZ U M V
     letI : Module ((rO X).obj V) (qt U N W) :=
      Module.compHom (qt U N W) ((rO X).map i).hom
     mX (lEx fun s ↦ fX fun ⟨hW⟩ ↦ by
      let s' : qe U N V :=
       fun h ↦ φ.val.app (op (zh U V.unop h.down)) (s h)
      have hl : ((yd U M i) s) ⟨hW⟩ = zV U M i s ⟨hW⟩ := rfl
      have hr : zV U N i s' ⟨hW⟩ = (yd U N i) s' ⟨hW⟩ := rfl
      refine (cA (φ.val.app (op (zh U W.unop hW))) hl).trans (Eq.trans ?_ hr)
      by_cases hV : V.unop ≤ U
      · refine (cA (φ.val.app (op (zh U W.unop hW))) (z1 U M i s ⟨hW⟩ hV)).trans
         ((nAp φ.val (oL (zE hV hW i.unop.le)).op (s ⟨hV⟩)).trans (z1 U N i s' ⟨hW⟩ hV).symm)
      · refine ((cA (φ.val.app (op (zh U W.unop hW))) (qf U M i s ⟨hW⟩ hV)).trans (mZ _)).trans
         (qf U N i s' ⟨hW⟩ hV).symm) }
 map_id M := pOE fun V ↦
  letI := zZ U M V
  mX (lEx fun _ ↦ rfl)
 map_comp {M _ P} _ _ := pOE fun V ↦
  letI := zZ U M V
  letI := zZ U P V
  mX (lEx fun _ ↦ rfl)
private def zF {X : Scheme.{u}} (U : X.Opens) : U.toScheme.Modules ⥤ X.Modules :=
 z4 U ⋙ PresheafOfModules.sheafification.{u} (𝟙 (rO X))
private def wT {X : Scheme.{u}} (U : X.Opens) (M : U.toScheme.Modules) :
 ((z4 U).obj M).presheaf ≅ (zj (X := X.toTopCat) U).obj ((zb U.toScheme).obj M) where
 hom :=
  { app := fun _ ↦ aH
     { toFun := fun s h ↦ s h, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    naturality := fun {V W} i ↦ aX fun s ↦ fX fun hW : PLift (W.unop ≤ U) ↦ by
     by_cases hV : V.unop ≤ U
     · refine (z1 U M i s hW hV).trans (Eq.symm ?_)
       change ((zj U).obj ((zb U.toScheme).obj M)).map i s hW = _; dsimp only [zj]; exact dif_pos hV
     · refine (qf U M i s hW hV).trans (Eq.symm ?_)
       change ((zj U).obj ((zb U.toScheme).obj M)).map i s hW = _
       dsimp only [zj]; exact dif_neg hV }
 inv :=
  { app := fun _ ↦ aH
     { toFun := fun s h ↦ s h, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    naturality := fun {V W} i ↦ aX fun s ↦ fX fun hW : PLift (W.unop ≤ U) ↦ by
     by_cases hV : V.unop ≤ U
     · refine Eq.trans ?_ (z1 U M i s hW hV).symm
       change ((zj U).obj ((zb U.toScheme).obj M)).map i s hW = _; dsimp only [zj]; exact dif_pos hV
     · refine Eq.trans ?_ (qf U M i s hW hV).symm
       change ((zj U).obj ((zb U.toScheme).obj M)).map i s hW = _
       dsimp only [zj]; exact dif_neg hV }
 hom_inv_id := nX (fX fun _ ↦ aX fun _ ↦ rfl)
 inv_hom_id := nX (fX fun _ ↦ aX fun _ ↦ rfl)
private def ql {X : Scheme.{u}} (U : X.Opens) : z4 U ⋙ rPr (rO X) ≅
 zb U.toScheme ⋙ zj (X := X.toTopCat) U :=
 NatIso.ofComponents (wT U) (fun _ ↦ nX (fX fun _ ↦ aX fun _ ↦ rfl))
private def zL {X : Scheme.{u}} (U : X.Opens) :
 zF U ⋙ zb X ≅ zb U.toScheme ⋙ zg (X := X.toTopCat) U :=
 Functor.isoWhiskerLeft (z4 U) (PresheafOfModules.sheafificationCompToSheaf (𝟙 (rO X))) ≪≫
  Functor.isoWhiskerRight (ql U) (pH (grothendieckTopology X) AddCommGrpCat.{u})
private lemma zKι_functor_eq {X : Scheme.{u}} (U : X.Opens) (W : U.toScheme.Opens) :
 U.ι ''ᵁ W = (oJ U) W := rfl
private def zB {X : Scheme.{u}} (U : X.Opens) (N : X.Modules) :
 (zb U.toScheme).obj ((rN U.ι).obj N) ≅ (zl (X := X.toTopCat) U).obj ((zb X).obj N) :=
 (fullyFaithfulSheafToPresheaf (grothendieckTopology (tO U)) AddCommGrpCat.{u}).preimageIso
  (NatIso.ofComponents (fun W ↦ N.presheaf.mapIso (eqToIso (zKι_functor_eq U W.unop).symm).op)
   (fun {W1 W2} i ↦ by
    have h1 := (N.presheaf.map_comp (oL (U.ι.opensFunctor.map i.unop).le).op
     (eH (zKι_functor_eq U W2.unop).symm).op).symm
    have h2 := N.presheaf.map_comp (eH (zKι_functor_eq U W1.unop).symm).op
     (U.isOpenEmbedding.functor.map i.unop).op
    exact h1.trans ((cA N.presheaf.map (sEl _ _)).trans h2)))
private lemma wu {X : Scheme.{u}} (U : X.Opens) {N1 N2 : X.Modules}
 (g : N1 ⟶ N2) :
 (zb U.toScheme).map ((rN U.ι).map g) ≫ (zB U N2).hom =
  (zB U N1).hom ≫ (zl (X := X.toTopCat) U).map ((zb X).map g) :=
 sH (nX (fX fun W ↦ aX fun x ↦ (nAp g.val (eH (zKι_functor_eq U W.unop).symm).op x).symm))
private lemma vU {X : Scheme.{u}} (U : X.Opens) (N : X.Modules)
 (W : U.toScheme.Opensᵒᵖ) (r : U.toScheme.ringCatSheaf.obj.obj W)
 (x : N.val.obj (op (U.ι ''ᵁ W.unop))) :
 (let XW := ((rN U.ι).obj N).val.obj W
  (@HSMul.hSMul _ XW XW (@instHSMul _ XW XW.isModule.toSMul) r (show XW from x) :
   N.val.obj (op (U.ι ''ᵁ W.unop)))) =
   ((rO X).map (eH (zKι_functor_eq U W.unop)).op
    (show (rO X).obj (op ((oJ U) W.unop)) from r)) • x :=
 by
  refine cA (fun t : (rO X).obj (op (U.ι ''ᵁ W.unop)) ↦ t • x) ?_
  have hm : (rO X).map (𝟙 (op (U.ι ''ᵁ W.unop))) = (rO X).map (eH (zKι_functor_eq U W.unop)).op :=
   cA (rO X).map (sEl _ _)
  have hr : (U.ι.appIso W.unop).inv r = r := by rw [Scheme.Opens.ι_appIso]; rfl
  exact hr.trans (cH (((rO X).map_id _).symm.trans hm) r)
private lemma wG {X : Scheme.{u}} (U : X.Opens) (M : U.toScheme.Modules) (N : X.Modules)
 (α : (z4 U).obj M ⟶ (rSc (𝟙 (rO X))).obj N.val)
 (W : U.toScheme.Opensᵒᵖ) (r : U.toScheme.ringCatSheaf.obj.obj W) (m : M.val.obj W) :
 let XW := ((rN U.ι).obj N).val.obj W
 (show XW from N.val.map (eH (zKι_functor_eq U W.unop)).op (α.app (op ((oJ U) W.unop))
  (fun _ ↦ M.val.map (eH (zD (X := X.toTopCat) W.unop)).op (r • m)))) =
  @HSMul.hSMul _ XW XW (@instHSMul _ XW XW.isModule.toSMul) r
   (show XW from N.val.map (eH (zKι_functor_eq U W.unop)).op (α.app (op ((oJ U) W.unop))
    (fun _ ↦ M.val.map (eH (zD (X := X.toTopCat) W.unop)).op m))) := by
 let V : X.Opens := (oJ U) W.unop; let r' : (rO X).obj (op V) := r; let _ := zZ U M (op V)
 let m0 : qe U M (op V) :=
  fun _ ↦ M.val.map (eH (zD (X := X.toTopCat) W.unop)).op m
 have h1 : (fun _ : PLift (V ≤ U) ↦ M.val.map (eH (zD W.unop)).op (r • m)) = r' • m0 :=
  fX fun ⟨h⟩ ↦ (M.val.map_smul (eH (zD W.unop)).op r m).trans
   (cA (· • M.val.map (eH (zD W.unop)).op m) (cH (cA (rO X).map (sEl _ _)) r'))
 have hm : α.app (op V) (r' • m0) = r' • (α.app (op V) m0 : N.val.obj (op V)) :=
  (α.app (op V)).hom.map_smul r' m0
 exact (cA (N.val.map (eH (zKι_functor_eq U W.unop)).op) ((cA (α.app (op V)) h1).trans hm)).trans
  ((N.val.map_smul (eH (zKι_functor_eq U W.unop)).op r' (α.app (op V) m0)).trans
   (vU U N W r _).symm)
private lemma wz {X : Scheme.{u}} (U : X.Opens) (M : U.toScheme.Modules) (N : X.Modules)
 (β : M ⟶ (rN U.ι).obj N)
 (V : X.Opensᵒᵖ) (hV : V.unop ≤ U) (r : (rO X).obj V)
 (s : qe U M V) :
 letI := zZ U M V
 let W0 := zh (X := X.toTopCat) U V.unop hV
 N.val.map (eH (zw hV).symm).op (N.val.map (eH (zKι_functor_eq U W0).symm).op
  (β.val.app (op W0) ((r • s) ⟨hV⟩))) =
  r • N.val.map (eH (zw hV).symm).op (N.val.map (eH (zKι_functor_eq U W0).symm).op
   (β.val.app (op W0) (s ⟨hV⟩))) := by
 let _ := zZ U M V; let W0 := zh (X := X.toTopCat) U V.unop hV
 let r₀ : (rO X).obj (op (U.ι ''ᵁ W0)) := qH U V.unop hV r
 let x0 : N.val.obj (op (U.ι ''ᵁ W0)) := β.val.app (op W0) (s ⟨hV⟩)
 have hb : (β.val.app (op W0) ((r • s) ⟨hV⟩) : N.val.obj (op (U.ι ''ᵁ W0))) = r₀ • x0 := by
  let rU : U.toScheme.ringCatSheaf.obj.obj (op W0) := qH U V.unop hV r
  refine ((β.val.app (op W0)).hom.map_smul rU (s ⟨hV⟩)).trans
   ((vU U N (op W0) rU x0).trans (cA (· • x0) ?_))
  have hc : (rO X).map (eH (zKι_image_opensSub U V.unop hV)).op ≫
   (rO X).map (eH (zKι_functor_eq U W0)).op =
   (rO X).map (eH (zKι_image_opensSub U V.unop hV)).op :=
   ((rO X).map_comp _ _).symm.trans (cA (rO X).map (sEl _ _))
  exact cH hc r
 have a := N.val.map_smul (eH (zKι_functor_eq U W0).symm).op r₀ x0
 have b := N.val.map_smul (eH (zw hV).symm).op ((rO X).map (eH (zKι_functor_eq U W0).symm).op r₀)
  (N.val.map (eH (zKι_functor_eq U W0).symm).op x0)
 have c : (rO X).map (eH (zw hV).symm).op
  ((rO X).map (eH (zKι_functor_eq U W0).symm).op r₀) = r := by
  have hc : (rO X).map (eH (zKι_image_opensSub U V.unop hV)).op ≫
   (rO X).map (eH (zKι_functor_eq U W0).symm).op ≫
   (rO X).map (eH (zw hV).symm).op = 𝟙 _ := by
   rw [← X.ringCatSheaf.obj.map_comp, ← X.ringCatSheaf.obj.map_comp, ← (rO X).map_id V]
   exact cA (rO X).map (sEl _ _)
  exact cH hc r
 exact (cA _ (cA _ hb)).trans ((cA _ a).trans (b.trans (cA (· • _) c)))
private def yG {X : Scheme.{u}} (U : X.Opens) (M : U.toScheme.Modules) (N : X.Modules)
 (β : M ⟶ (rN U.ι).obj N) :
 (z4 U).obj M ⟶ (rSc (𝟙 (rO X))).obj N.val :=
 let αAb : ((z4 U).obj M).presheaf ⟶ N.presheaf :=
  ((ql U).hom.app M) ≫ (zQ (X := X.toTopCat) U ((zb U.toScheme).obj M) ((zb X).obj N)).symm
   ((zb U.toScheme).map β ≫ (zB U N).hom)
 { app := fun V ↦
    letI := zZ U M V
    mH
    { toFun := (αAb.app V).hom
      map_add' := mA (αAb.app V).hom
      map_smul' := fun r s ↦ by
       by_cases hV : V.unop ≤ U
       · have heq : ∀ t : qe U M V, (αAb.app V).hom t = N.val.map (eH (zw hV).symm).op
          (N.val.map (eH (zKι_functor_eq U (zh U V.unop hV)).symm).op
           (β.val.app (op (zh U V.unop hV)) (t ⟨hV⟩))) := fun t ↦ by
          have hg : αAb.app V = ((ql U).hom.app M).app V ≫
           ((zp ((zb U.toScheme).obj M) hV).hom ≫ (((zb U.toScheme).map β ≫ (zB U N).hom).hom.app
            (op (zh U V.unop hV))) ≫
            ((zb X).obj N).obj.map (eH (zw hV).symm).op) := by
           refine cA (((ql U).hom.app M).app V ≫ ·) ?_
           classical exact dif_pos hV
          exact cH hg t
         exact (heq (r • s)).trans ((wz U M N β V hV r s).trans (cA (r • ·) (heq s).symm))
       · have heq : ∀ t : qe U M V, (αAb.app V).hom t = 0 := fun t ↦ by
          have hg : αAb.app V = 0 := by
           refine (cA (((ql U).hom.app M).app V ≫ ·) ?_).trans Limits.comp_zero
           classical exact dif_neg hV
          exact cH hg t
         rw [heq (r • s), heq s]; exact (sMz (A := N.val.obj V) r).symm }
   naturality := fun {V1 V2} i ↦
    letI := zZ U M V1
    letI : Module ((rO X).obj V1) (N.val.obj V2) :=
     Module.compHom (N.val.obj V2) ((rO X).map i).hom
    mX (lEx fun s ↦ cH (αAb.naturality i) s) }
private def vV {X : Scheme.{u}} (U : X.Opens) (M : U.toScheme.Modules) (N : X.Modules)
 (α : (z4 U).obj M ⟶ (rSc (𝟙 (rO X))).obj N.val) :
 M ⟶ (rN U.ι).obj N :=
 let βAb : (zb U.toScheme).obj M ⟶
  (zb U.toScheme).obj ((rN U.ι).obj N) :=
  zQ (X := X.toTopCat) U ((zb U.toScheme).obj M) ((zb X).obj N) ((ql U).inv.app M ≫
   (rPr (rO X)).map α) ≫
   (zB U N).inv
 { val :=
    { app := fun W ↦ ModuleCat.ofHom (Y := ((rN U.ι).obj N).val.obj W)
       { toFun := (βAb.hom.app W).hom
         map_add' := mA (βAb.hom.app W).hom
         map_smul' := fun r m ↦ wG U M N α W r m }
      naturality := fun i ↦ mX (lEx fun m ↦ cH (βAb.hom.naturality i) m) } }
private lemma vK {X : Scheme.{u}} (U : X.Opens) (M : U.toScheme.Modules) (N : X.Modules)
 (α : (z4 U).obj M ⟶ (rSc (𝟙 (rO X))).obj N.val) :
 (zb U.toScheme).map (vV U M N α) = zQ (X := X.toTopCat) U ((zb U.toScheme).obj M) ((zb X).obj N)
  ((ql U).inv.app M ≫ (rPr (rO X)).map α) ≫
  (zB U N).inv := rfl
private lemma y1 {X : Scheme.{u}} (U : X.Opens) (M : U.toScheme.Modules) (N : X.Modules)
 (β : M ⟶ (rN U.ι).obj N) :
 (rPr (rO X)).map (yG U M N β) = (ql U).hom.app M ≫
  (zQ (X := X.toTopCat) U ((zb U.toScheme).obj M) ((zb X).obj N)).symm
   ((zb U.toScheme).map β ≫ (zB U N).hom) := rfl
private def qF {X : Scheme.{u}} (U : X.Opens) (M : U.toScheme.Modules) (N : X.Modules) :
 ((z4 U).obj M ⟶ (rSc (𝟙 (rO X))).obj N.val) ≃ (M ⟶ (rN U.ι).obj N) where
 toFun := vV U M N
 invFun := yG U M N
 left_inv α := (rPr (rO X)).map_injective (by
  rw [y1, vK]; let eI := (ql U).app M; let rI := zB U N
  let e := zQ (X := X.toTopCat) U
   ((zb U.toScheme).obj M) ((zb X).obj N)
  let α₀ := (rPr (rO X)).map α
  have h1 : (e (eI.inv ≫ α₀) ≫ rI.inv) ≫ rI.hom = e (eI.inv ≫ α₀) := (cAs _ rI.inv rI.hom).trans
   ((cA _ rI.inv_hom_id).trans (cId _))
  exact (cA (fun k ↦ eI.hom ≫ e.symm k) h1).trans ((cA (eI.hom ≫ ·) (e.left_inv _)).trans
   ((cAs eI.hom eI.inv α₀).symm.trans ((cA (· ≫ α₀) eI.hom_inv_id).trans (iCp α₀)))))
 right_inv β := (zb U.toScheme).map_injective (by
  let eI := (ql U).app M; let rI := zB U N
  let e := zQ (X := X.toTopCat) U
   ((zb U.toScheme).obj M) ((zb X).obj N)
  let β₀ := (zb U.toScheme).map β
  refine (vK U M N (yG U M N β)).trans ((cA (fun k ↦ e (eI.inv ≫ k) ≫ rI.inv)
   (y1 U M N β)).trans ?_)
  have h1 : eI.inv ≫ (eI.hom ≫ e.symm (β₀ ≫ rI.hom)) = e.symm (β₀ ≫ rI.hom) :=
   (cAs eI.inv eI.hom _).symm.trans ((cA (· ≫ _) eI.inv_hom_id).trans (iCp _))
  exact (cA (fun k ↦ e k ≫ rI.inv) h1).trans ((cA (· ≫ rI.inv) (e.right_inv _)).trans
   ((cAs β₀ rI.hom rI.inv).trans ((cA (β₀ ≫ ·) rI.hom_inv_id).trans (cId β₀)))))
private lemma yA {X : Scheme.{u}} (U : X.Opens) {M : U.toScheme.Modules} {N : X.Modules}
 (g : M ⟶ (rN U.ι).obj N) :
 (zb X).map ((PresheafOfModules.sheafificationHomEquiv (𝟙 (rO X))).symm ((qF U M N).symm g)) =
  (zL U).hom.app M ≫ ((zT (X := X.toTopCat) U).homEquiv ((zb U.toScheme).obj M) ((zb X).obj N)).symm
   ((zb U.toScheme).map g ≫ (zB U N).hom) := by
 let α := yG U M N g; let sh := sA (grothendieckTopology X) AddCommGrpCat.{u}
 let b := pH (grothendieckTopology X) AddCommGrpCat.{u}
 let f₀ : ((z4 U).obj M).presheaf ⟶
  (zj (X := X.toTopCat) U).obj ((zb U.toScheme).obj M) :=
  (ql U).hom.app M
 let g₀ : (zj (X := X.toTopCat) U).obj ((zb U.toScheme).obj M) ⟶
  (tP (grothendieckTopology X) AddCommGrpCat.{u}).obj ((zb X).obj N) :=
  (zQ (X := X.toTopCat) U ((zb U.toScheme).obj M) ((zb X).obj N)).symm
   ((zb U.toScheme).map g ≫ (zB U N).hom)
 have h0 : (zb X).map ((PresheafOfModules.sheafificationHomEquiv (𝟙 (rO X))).symm α) =
  (sh.homEquiv ((z4 U).obj M).presheaf ((zb X).obj N)).symm ((rPr (rO X)).map α) :=
  tSM (𝟙 (rO X)) α
 have h1 : (rPr (rO X)).map α = f₀ ≫ g₀ := y1 U M N g
 have h2 : (sh.homEquiv ((z4 U).obj M).presheaf ((zb X).obj N)).symm (f₀ ≫ g₀) = b.map f₀ ≫
  (sh.homEquiv ((zj (X := X.toTopCat) U).obj ((zb U.toScheme).obj M)) ((zb X).obj N)).symm g₀ :=
  sh.homEquiv_naturality_left_symm f₀ g₀
 have h3 : b.map f₀ = (zL U).hom.app M := (iCp (b.map f₀)).symm
 let r₀ := (sh.homEquiv ((zj (X := X.toTopCat) U).obj ((zb U.toScheme).obj M))
  ((zb X).obj N)).symm g₀
 let r1 := ((zT (X := X.toTopCat) U).homEquiv
  ((zb U.toScheme).obj M) ((zb X).obj N)).symm
  ((zb U.toScheme).map g ≫ (zB U N).hom)
 let c := (zT (X := X.toTopCat) U).homEquiv
  ((zb U.toScheme).obj M) ((zb X).obj N)
 let a := (zb U.toScheme).map g ≫ (zB U N).hom
 have d : c = ((sh.homEquiv ((zj (X := X.toTopCat) U).obj ((zb U.toScheme).obj M))
  ((zb X).obj N)).trans
  (zQ (X := X.toTopCat) U ((zb U.toScheme).obj M) ((zb X).obj N))) :=
  cF (cF (Adjunction.mkOfHomEquiv_homEquiv _) _) _
 have h4 : r₀ = r1 := c.injective (((cA (fun (e : _ ≃ _) ↦ e r₀) d).trans
  (((sh.homEquiv _ _).trans (zQ _ _ _)).apply_symm_apply a)).trans
  (c.apply_symm_apply a).symm)
 exact h0.trans ((cA _ h1).trans (h2.trans ((cA (· ≫ r₀) h3).trans (cA ((zL U).hom.app M ≫ ·) h4))))
private lemma vC {X : Scheme.{u}} (U : X.Opens)
 {M : U.toScheme.Modules} {K : X.Modules} (h : (zF U).obj M ⟶ K) :
 (zb U.toScheme).map (qF U M K (PresheafOfModules.sheafificationHomEquiv (𝟙 (rO X)) h)) =
  ((zT (X := X.toTopCat) U).homEquiv ((zb U.toScheme).obj M) ((zb X).obj K))
   ((zL U).inv.app M ≫ (zb X).map h) ≫
   (zB U K).inv := by
 let b := zT (X := X.toTopCat) U
 let a : ((zF U).obj M ⟶ K) ≃
  ((z4 U).obj M ⟶ (rSc (𝟙 (rO X))).obj K.val) :=
  PresheafOfModules.sheafificationHomEquiv (𝟙 (rO X))
 let pE := qF U M K; refine (Iso.eq_comp_inv (zB U K)).mpr ?_
 apply (b.homEquiv _ _).symm.injective
 apply (cEp ((zL U).hom.app M)).mp
 refine (yA U (pE (a h))).symm.trans ?_
 have hl : a.symm (pE.symm (pE (a h))) = h := (cA a.symm (pE.left_inv (a h))).trans (a.left_inv h)
 change (zb X).map (a.symm (pE.symm (pE (a h)))) = _
 rw [hl, Equiv.symm_apply_apply, ← cAs, Iso.hom_inv_id_app, iCp]
private lemma wQ {X : Scheme.{u}} (U : X.Opens) {M1 M2 : U.toScheme.Modules} {N : X.Modules}
 (f : M1 ⟶ M2) (g : M2 ⟶ (rN U.ι).obj N) :
 (PresheafOfModules.sheafificationHomEquiv (𝟙 (rO X))).symm ((qF U M1 N).symm (f ≫ g)) =
  (zF U).map f ≫ (PresheafOfModules.sheafificationHomEquiv (𝟙 (rO X))).symm ((qF U M2 N).symm g) :=
 (zb X).map_injective (by
  let adjAb := zT (X := X.toTopCat) U; let eI := zL U
  let gAb := (zb U.toScheme).map g ≫ (zB U N).hom
  refine (yA U (f ≫ g)).trans (Eq.trans ?_ (((zb X).map_comp ((zF U).map f) _).trans
   (cA ((zb X).map ((zF U).map f) ≫ ·) (yA U g))).symm)
  have hfg : (zb U.toScheme).map (f ≫ g) ≫ (zB U N).hom = (zb U.toScheme).map f ≫ gAb :=
   (cA (· ≫ _) ((zb U.toScheme).map_comp f g)).trans (cAs _ _ _)
  refine (cA (fun k ↦ eI.hom.app M1 ≫ (adjAb.homEquiv _ _).symm k) hfg).trans ?_
  refine (cA (eI.hom.app M1 ≫ ·)
   (adjAb.homEquiv_naturality_left_symm ((zb U.toScheme).map f) gAb)).trans ?_
  exact (cAs (eI.hom.app M1) _ _).symm.trans
   ((cA (· ≫ (adjAb.homEquiv _ _).symm gAb) (eI.hom.naturality f).symm).trans (cAs _ _ _)))
private lemma wK {X : Scheme.{u}} (U : X.Opens) {M : U.toScheme.Modules} {N1 N2 : X.Modules}
 (f : (zF U).obj M ⟶ N1) (g : N1 ⟶ N2) :
 qF U M N2 (PresheafOfModules.sheafificationHomEquiv (𝟙 (rO X)) (f ≫ g)) =
  qF U M N1 (PresheafOfModules.sheafificationHomEquiv (𝟙 (rO X)) f) ≫ (rN U.ι).map g :=
 (zb U.toScheme).map_injective (by
  let adjAb := zT (X := X.toTopCat) U
  refine (vC U (f ≫ g)).trans (Eq.trans ?_ (((zb U.toScheme).map_comp _ ((rN U.ι).map g)).trans
   (cA (· ≫ (zb U.toScheme).map ((rN U.ι).map g)) (vC U f))).symm)
  have h1 : (zL U).inv.app M ≫ (zb X).map (f ≫ g) =
   ((zL U).inv.app M ≫ (zb X).map f) ≫ (zb X).map g :=
   (cA _ ((zb X).map_comp f g)).trans (cAs _ _ _).symm
  have h2 := adjAb.homEquiv_naturality_right ((zL U).inv.app M ≫ (zb X).map f) ((zb X).map g)
  have hr : (zl (X := X.toTopCat) U).map ((zb X).map g) ≫ (zB U N2).inv =
   (zB U N1).inv ≫ (zb U.toScheme).map ((rN U.ι).map g) :=
   ((Iso.inv_comp_eq (zB U N1)).mpr ((cId _).symm.trans
    ((cA (_ ≫ ·) (zB U N2).hom_inv_id.symm).trans ((cAs _ _ (zB U N2).inv).symm.trans
     ((cA (· ≫ (zB U N2).inv) (wu U g)).trans (cAs _ _ (zB U N2).inv)))))).symm
  exact (cA (fun k ↦ (adjAb.homEquiv _ _) k ≫ (zB U N2).inv) h1).trans
   ((cA (· ≫ (zB U N2).inv) h2).trans ((cAs _ _ _).trans ((cA (_ ≫ ·) hr).trans (cAs _ _ _).symm))))
private def zS {X : Scheme.{u}} (U : X.Opens) : zF U ⊣ rN U.ι := Adjunction.mkOfHomEquiv
 { homEquiv := fun M N ↦ (PresheafOfModules.sheafificationHomEquiv (𝟙 (rO X))).trans (qF U M N)
   homEquiv_naturality_left_symm := fun f g ↦ wQ U f g
   homEquiv_naturality_right := fun f g ↦ wK U f g }
private instance jq {X : Scheme.{u}} (U : X.Opens) : (zF U).IsLeftAdjoint := (zS U).isLeftAdjoint
private instance jz {X : Scheme.{u}} (U : X.Opens) : (zF U).Additive :=
 letI := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts (zF U)
 Functor.additive_of_preservesBinaryBiproducts (zF U)
private instance jt {X : TopCat.{u}} (U : Opens X) : (zg U).Additive := vS U
private instance jo {X : TopCat.{u}} (U : Opens X) (F : zc X) : Mono (zd U F) := yp U F
private instance jf {X : TopCat.{u}}
 (U : Opens X) : PreservesFiniteLimits (zg U) :=
 yz U
private instance jr {X : Scheme.{u}} (U : X.Opens) :
 (zF U).PreservesMonomorphisms where
 preserves {A B} f _ := by
  let G : zc (tO U) ⥤ zc X.toTopCat := zg (X := X.toTopCat) U
  have : PreservesFiniteLimits G := yz (X := X.toTopCat) U
  have : Mono ((zb U.toScheme).map f) := Functor.map_mono (zb U.toScheme) f
  have : Mono (G.map ((zb U.toScheme).map f)) := Functor.map_mono G ((zb U.toScheme).map f)
  have h2 : Mono ((zb X).map ((zF U).map f)) := by
   have a := (zL U).hom.naturality f
   have b : (zb X).map ((zF U).map f) = (zL U).hom.app A ≫ G.map ((zb U.toScheme).map f) ≫
    (zL U).inv.app B := by
    apply (cMn ((zL U).hom.app B)).mp
    refine a.trans ?_
    rw [cAs, cAs, (zL U).inv_hom_id_app B]; exact (cA _ (cId _)).symm
   rw [b]; exact mono_comp _ _
  exact Functor.mono_of_mono_map (zb X) h2
private def y6 {X : TopCat.{u}} {F G : zc X} (e : F ≅ G) (x : X) :
 F.presheaf.stalk x ≅ G.presheaf.stalk x :=
 (sF x).mapIso ((sFg X).mapIso e)
private def w1 {X : Scheme.{u}} (U : X.Opens) (M : U.toScheme.Modules) {x : X} (hx : x ∈ U) :
 ((zF U).obj M).presheaf.stalk x ≅ M.presheaf.stalk ⟨x, hx⟩ :=
 (y6 (X := X.toTopCat) ((zL U).app M) x).trans (zx (X := X.toTopCat) U ((zb U.toScheme).obj M) hx)
private lemma yi {X : Scheme.{u}} (U : X.Opens) (M : U.toScheme.Modules) {x : X} (hx : x ∉ U) :
 IsZero (((zF U).obj M).presheaf.stalk x) :=
 (z5 (X := X.toTopCat) U ((zb U.toScheme).obj M) hx).of_iso (y6 (X := X.toTopCat) ((zL U).app M) x)
private lemma vD {X : Scheme.{u}} (U : X.Opens) (S : ShortComplex X.Modules) (hS : S.ShortExact) :
 (S.map (rN U.ι)).ShortExact :=
 (qk _).mpr fun y ↦ ShortComplex.shortExact_of_iso
  (S.mapNatIso (Scheme.Modules.restrictStalkNatIso U.ι y).symm)
  ((qk S).mp hS y.1)
private instance jw {X : Scheme.{u}} (U : X.Opens) :
 (rN U.ι).Additive where
 map_add := by intros; apply Scheme.Modules.hom_ext; intro _; rfl
private def zk {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) : (zF U).obj ((rN U.ι).obj M) ⟶ M :=
 (zS U).counit.app M
private def ym {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) :
 (zb X).obj ((zF U).obj ((rN U.ι).obj M)) ≅ (zg (X := X.toTopCat) U).obj
  ((zl (X := X.toTopCat) U).obj ((zb X).obj M)) :=
 ((zL U).app ((rN U.ι).obj M)).trans ((zg (X := X.toTopCat) U).mapIso (zB U M))
private lemma vE {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) : (zb X).map (zk U M) =
 (ym U M).hom ≫ zd (X := X.toTopCat) U ((zb X).obj M) := by
 let a := zT (X := X.toTopCat) U; have h1 := yA U (𝟙 ((rN U.ι).obj M))
 have h2 : (zb U.toScheme).map (𝟙 ((rN U.ι).obj M)) ≫ (zB U M).hom =
  (zB U M).hom ≫ 𝟙 ((zl (X := X.toTopCat) U).obj ((zb X).obj M)) :=
  ((cA (· ≫ _) ((zb U.toScheme).map_id _)).trans (iCp _)).trans (cId _).symm
 have h3 := a.homEquiv_naturality_left_symm (zB U M).hom
  (𝟙 ((zl (X := X.toTopCat) U).obj ((zb X).obj M)))
 have b : (a.homEquiv _ _).symm (𝟙 ((zl (X := X.toTopCat) U).obj ((zb X).obj M))) =
  zd (X := X.toTopCat) U ((zb X).obj M) :=
  (a.homEquiv_counit _ _ (𝟙 ((zl (X := X.toTopCat) U).obj ((zb X).obj M)))).trans
   ((cA (· ≫ _) ((zg (X := X.toTopCat) U).map_id _)).trans (iCp _))
 have c : (a.homEquiv _ _).symm ((zB U M).hom ≫ 𝟙 ((zl (X := X.toTopCat) U).obj ((zb X).obj M))) =
  (zg (X := X.toTopCat) U).map (zB U M).hom ≫ zd (X := X.toTopCat) U ((zb X).obj M) :=
  h3.trans (cA ((zg (X := X.toTopCat) U).map (zB U M).hom ≫ ·) b)
 exact h1.trans ((cA ((zL U).hom.app _ ≫ (a.homEquiv _ _).symm ·)
  h2).trans ((cA ((zL U).hom.app _ ≫ ·) c).trans (cAs ((zL U).hom.app _)
   ((zg (X := X.toTopCat) U).map (zB U M).hom)
   (zd (X := X.toTopCat) U ((zb X).obj M))).symm))
private instance vL {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) :
 Mono (zk U M) := by
 have hm : Mono ((zb X).map (zk U M)) := ⟨fun {Z} g1 g2 hg ↦ by
  have he := vE U M
  have h' : (g1 ≫ (ym U M).hom) ≫ zd (X := X.toTopCat) U ((zb X).obj M) = (g2 ≫ (ym U M).hom) ≫
   zd (X := X.toTopCat) U ((zb X).obj M) :=
   (cAs _ _ _).trans ((cA (g1 ≫ ·) he.symm).trans
    (hg.trans ((cA (g2 ≫ ·) he).trans (cAs _ _ _).symm)))
  exact (cMn (ym U M).hom).mp ((yp (X := X.toTopCat) U ((zb X).obj M)).right_cancellation _ _ h')⟩
 exact Functor.mono_of_mono_map (zb X) hm
private abbrev zI {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) :
 X.Modules :=
 cokernel (zk U M)
private def qB {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) : ShortComplex X.Modules :=
 sMk (zk U M) (cP (zk U M)) (cC _)
private lemma yl {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) : (qB U M).ShortExact :=
 { mono_f := vL U M
   epi_g := coequalizer.π_epi
   exact := xCk (zk U M) }
private lemma q3 {X : Scheme.{u}} (U : X.Opens) (M : X.Modules)
 {x : X} (hx : x ∈ U) : IsZero ((zI U M).presheaf.stalk x) := by
 let F := zb X
 let eC : F.obj (zI U M) ≅
  zq (X := X.toTopCat) U (F.obj M) :=
  (asIso (cokernelComparison (zk U M) F)).symm.trans (cokernel.mapIso _ _ (ym U M) (Iso.refl _)
   ((cId _).trans (vE U M)))
 exact (qP (X := X.toTopCat) U (F.obj M) hx).of_iso (y6 (X := X.toTopCat) eC x)
private lemma qIπ_stalk_isIso_of_notMem {X : Scheme.{u}} (U : X.Opens)
 (M : X.Modules) {x : X} (hx : x ∉ U) :
 IsIso ((sF x).map (cP (zk U M)).mapPresheaf) := by
 have a := (qk (qB U M)).mp (yl U M) x
 have b : IsZero ((qB U M).X₁.presheaf.stalk x) := yi U ((rN U.ι).obj M) hx
 have hm : Mono ((sF x).map (cP (zk U M)).mapPresheaf) := a.exact.mono_g (b.eq_of_src _ _)
 have he : Epi ((sF x).map (cP (zk U M)).mapPresheaf) := a.epi_g; exact iMe _
private def z7 {X : Scheme.{u}} (U : X.Opens) :
 X.Modules ⥤ X.Modules where
 obj M := zI U M
 map {M N} φ := cD (zk U M) (φ ≫ cP (zk U N)) (by
  have hn : zk U M ≫ φ = (zF U).map ((rN U.ι).map φ) ≫ zk U N := ((zS U).counit.naturality φ).symm
  rw [← cAs, hn, cAs, cC, cZr])
 map_id M := coequalizer.hom_ext
  (by simp only [cokernel.π_desc, Category.id_comp, Category.comp_id])
 map_comp f g := coequalizer.hom_ext
  (by simp only [cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc])
private instance jk {X : Scheme.{u}} (U : X.Opens) :
 (z7 U).Additive where
 map_add {M N} f g := coequalizer.hom_ext (by
  change cokernel.π (zk U M) ≫ cokernel.desc (zk U M) ((f + g) ≫ cokernel.π (zk U N)) _ =
   cokernel.π (zk U M) ≫ (cokernel.desc (zk U M) (f ≫ cokernel.π (zk U N)) _ +
    cokernel.desc (zk U M) (g ≫ cokernel.π (zk U N)) _)
  rw [pDs, Preadditive.add_comp, Preadditive.comp_add, pDs, pDs])
private lemma wj {X : Scheme.{u}} (U : X.Opens) (S : ShortComplex X.Modules) (hS : S.ShortExact) :
 (S.map (z7 U)).ShortExact :=
 (qk _).mpr fun x ↦ by
  let Fst := zb X ⋙ sFg X.toTopCat ⋙
   sF x
  by_cases hx : x ∈ U
  · exact
     { exact := ShortComplex.exact_of_isZero_X₂ _ (q3 U S.X₂ hx)
       mono_f := ⟨fun _ _ _ ↦ (q3 U S.X₁ hx).eq_of_tgt _ _⟩
       epi_g := ⟨fun _ _ _ ↦ (q3 U S.X₃ hx).eq_of_src _ _⟩ }
  · have := qIπ_stalk_isIso_of_notMem U S.X₁ hx; have := qIπ_stalk_isIso_of_notMem U S.X₂ hx
    have := qIπ_stalk_isIso_of_notMem U S.X₃ hx
    let eS : S.map Fst ≅ S.map (z7 U ⋙ Fst) :=
     ShortComplex.isoMk (@asIso _ _ _ _ _ (qIπ_stalk_isIso_of_notMem U S.X₁ hx))
      (@asIso _ _ _ _ _ (qIπ_stalk_isIso_of_notMem U S.X₂ hx))
      (@asIso _ _ _ _ _ (qIπ_stalk_isIso_of_notMem U S.X₃ hx))
      (by
       exact (Fst.map_comp (cP _) ((z7 U).map S.f)).symm.trans
        ((cA (fun k ↦ Fst.map k) (pDs _ _ _)).trans (Fst.map_comp S.f (cP _))))
      (by
       exact (Fst.map_comp (cP _) ((z7 U).map S.g)).symm.trans
        ((cA (fun k ↦ Fst.map k) (pDs _ _ _)).trans (Fst.map_comp S.g (cP _))))
    exact ShortComplex.shortExact_of_iso eS (hS.map_of_exact Fst)
private def wX {X : Scheme.{u}} (U : X.Opens) {ι : Type u} (f : ι → X.Modules) :
 (∐ fun i ↦ zI U (f i)) ≅ zI U (∐ f) := by
 let φ : (∐ fun i ↦ zI U (f i)) ⟶ zI U (∐ f) :=
  Sigma.desc fun i ↦ (z7 U).map (Sigma.ι f i)
 have hπ : ∀ i : ι, Sigma.ι f i ≫ cP (zk U (∐ f)) = cP (zk U (f i)) ≫
  Sigma.ι (fun j ↦ zI U (f j)) i ≫ φ := fun i ↦ by
  dsimp only [φ, z7]; rw [sId, pDs]
 let G := rN U.ι ⋙ zF U
 have a : zk U (∐ f) ≫ Sigma.desc (fun i ↦ cP (zk U (f i)) ≫
  Sigma.ι (fun j ↦ zI U (f j)) i) = 0 := by
  let σG : (∐ fun i ↦ G.obj (f i)) ⟶ G.obj (∐ f) := Sigma.desc fun i ↦ G.map (Sigma.ι f i)
  have : IsIso σG := (yr σG).mpr fun x ↦ by
   have : PreservesColimitsOfShape (Discrete ι) G := comp_preservesColimitsOfShape (rN U.ι) (zF U)
   exact ((zb X ⋙ TopCat.Sheaf.forget _ _ ⋙ sF x).mapIso
    (PreservesCoproduct.iso G f).symm).isIso_hom
  apply (cEp σG).mp
  refine sHe _ _ fun i ↦ ?_
  simp only [σG, G, Functor.comp_map, comp_zero, Sigma.ι_desc_assoc]
  have b : (zF U).map ((rN U.ι).map (Sigma.ι f i)) ≫ zk U (∐ f) = zk U (f i) ≫ Sigma.ι f i :=
   (zS U).counit.naturality (Sigma.ι f i)
  change ((zF U).map ((Scheme.Modules.restrictFunctor U.ι).map (Sigma.ι f i)) ≫ zk U (∐ f)) ≫ _ = 0
  rw [b, cAs, sId, ← cAs, cC, zCp]
 let ψ : zI U (∐ f) ⟶ (∐ fun i ↦ zI U (f i)) :=
  cD (zk U (∐ f)) (Sigma.desc fun i ↦ cP (zk U (f i)) ≫ Sigma.ι (fun j ↦ zI U (f j)) i) a
 exact
  { hom := φ
    inv := ψ
    hom_inv_id := sHe _ _ fun i ↦ coequalizer.hom_ext (by
     let πi := cP (zk U (f i)); let πS := cP (zk U (∐ f))
     have h0 : Sigma.ι (fun j ↦ zI U (f j)) i ≫ φ ≫ ψ = (z7 U).map (Sigma.ι f i) ≫ ψ :=
      (cAs _ φ ψ).symm.trans (cA (· ≫ ψ) (sId _ i))
     have h1 : πi ≫ (z7 U).map (Sigma.ι f i) = Sigma.ι f i ≫ πS := pDs _ _ _
     have h2 : πS ≫ ψ = Sigma.desc fun j ↦ cP (zk U (f j)) ≫
      Sigma.ι (fun k ↦ zI U (f k)) j := pDs _ _ _
     exact (cA (πi ≫ ·) h0).trans ((cAs πi _ ψ).symm.trans
      ((cA (· ≫ ψ) h1).trans ((cAs (Sigma.ι f i) πS ψ).trans ((cA (Sigma.ι f i ≫ ·) h2).trans
       ((sId _ i).trans (cId _).symm))))))
    inv_hom_id := coequalizer.hom_ext (by
     rw [cId, ← cAs, pDs]; refine sHe _ _ fun i ↦ ?_
     have hφi : Sigma.ι (fun j ↦ zI U (f j)) i ≫ φ = (z7 U).map (Sigma.ι f i) := sId _ i
     rw [← cAs, sId, cAs, hφi]; exact pDs _ _ _) }
private def zi (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private def z9 {X : Scheme.{u}} (M : X.Modules) :
 (zi X ⟶ M) ≃+ Γ(M, ⊤) where
 toFun f := f.val.app (op ⊤) (1 : (rO X).obj (op ⊤))
 invFun s :=
  { val :=
     { app := fun V ↦ mH
        { toFun := fun r : (rO X).obj V ↦ r • (M.val.map (oL (lTp : V.unop ≤ ⊤)).op s : M.val.obj V)
          map_add' := fun r1 r2 ↦ add_smul r1 r2 _
          map_smul' := fun r1 r2 ↦ mSm r1 r2 _ }
       naturality := fun {V W} i ↦ mX (lEx fun r ↦ by
        exact (cA (((rO X).map i r) • ·)
         (PresheafOfModules.map_comp_apply M.val (oL (lTp : V.unop ≤ ⊤)).op i
          s)).trans (M.val.map_smul i r _).symm) } }
 left_inv f := sOE (pOE fun V ↦ mX (lEx fun r : (rO X).obj V ↦ by
  have hn := nAp f.val (oL (lTp : V.unop ≤ ⊤)).op (1 : (rO X).obj (op ⊤))
  change r • M.val.map (homOfLE (lTp : V.unop ≤ ⊤)).op
   (f.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤))) = f.val.app V r
  rw [← hn, show (zi X).val.map (homOfLE (lTp : V.unop ≤ ⊤)).op
   (1 : (rO X).obj (op ⊤)) = (1 : (rO X).obj V) from
   map_one ((rO X).map _).hom]
  refine ((f.val.app V).hom.map_smul r (1 : (rO X).obj V)).symm.trans ?_
  exact cA (f.val.app V) (mOn r)))
 right_inv s := by
  let s₀ : M.val.obj (op ⊤) := s
  have h1 : M.val.map (oL (lTp : (⊤ : X.Opens) ≤ ⊤)).op s₀ = s₀ := cH (M.val.map_id (op ⊤)) s₀
  exact (cA (fun t : M.val.obj (op ⊤) ↦ (1 : (rO X).obj (op ⊤)) • t) h1).trans
   (oSm ((rO X).obj (op ⊤)) s₀)
 map_add' _ _ := rfl
private def zG {X : Scheme.{u}} (U : X.Opens) : X.Modules := (zF U).obj (zi U.toScheme)
private def zH {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) : (zG U ⟶ M) ≃+ Γ(M, U) :=
 let adj := zS U
 let e1 : (zG U ⟶ M) ≃+
  (zi U.toScheme ⟶ (rN U.ι).obj M) :=
  { toFun := (adj.homEquiv _ M).toFun
    invFun := (adj.homEquiv _ M).invFun
    left_inv := (adj.homEquiv _ M).left_inv
    right_inv := (adj.homEquiv _ M).right_inv
    map_add' := fun a b ↦ (cA (adj.unit.app _ ≫ ·)
     (Functor.map_add (F := rN U.ι) (f := a) (g := b))).trans
     (Preadditive.comp_add _ _ _ _ _ _) }
 let htop : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := qw (X := X.toTopCat) U
 e1.trans ((z9 ((rN U.ι).obj M)).trans
  (M.presheaf.mapIso (eqToIso htop.symm).op).addCommGroupIsoToAddEquiv)
private lemma qR {X : Scheme.{u}} (U : X.Opens) {M N : X.Modules}
 (α : zG U ⟶ M) (φ : M ⟶ N) :
 zH U N (α ≫ φ) = φ.app U (zH U M α) := by
 have a : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := qw (X := X.toTopCat) U
 have b := (zS U).homEquiv_naturality_right α φ
 change N.presheaf.map (eqToHom a.symm).op (((zS U).homEquiv _ N (α ≫ φ)).val.app (op ⊤)
  (1 : U.toScheme.ringCatSheaf.obj.obj (op ⊤))) =
  φ.app U (M.presheaf.map (eqToHom a.symm).op (((zS U).homEquiv _ M α).val.app (op ⊤)
   (1 : U.toScheme.ringCatSheaf.obj.obj (op ⊤))))
 rw [b]; exact (nAp φ.val (eH a.symm).op _).symm
private def z3 {X : Scheme.{u}} (U : X.Opens) : zG U ⟶ zi X :=
 (zF U).map (restrictUnitIso U.ι).inv ≫ zk U (zi X)
private lemma vN {X : Scheme.{u}} (U : X.Opens) : Mono (z3 U) :=
 @mono_comp _ _ _ _ _ ((zF U).map (restrictUnitIso U.ι).inv)
  (IsIso.mono_of_iso ((zF U).mapIso (restrictUnitIso U.ι)).inv)
  (zk U (zi X)) (vL U (zi X))
private lemma vv {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) :
 ((zS U).homEquiv ((rN U.ι).obj M) M) (zk U M) = 𝟙 ((rN U.ι).obj M) :=
 ((zS U).homEquiv_unit _ _ _).trans ((zS U).right_triangle_components M)
private lemma yX {X : Scheme.{u}} (U : X.Opens) :
 zH U (zi X) (z3 U) = (1 : Γ(X, U)) := by
 have a : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := qw (X := X.toTopCat) U
 have hc : (zS U).homEquiv (zi U.toScheme) (zi X) (z3 U) = (restrictUnitIso U.ι).inv :=
  ((zS U).homEquiv_naturality_left (restrictUnitIso U.ι).inv (zk U (zi X))).trans
   ((cA _ (vv U (zi X))).trans (cId _))
 change (zi X).presheaf.map (eqToHom a.symm).op (((zS U).homEquiv _ _ (z3 U)).val.app (op ⊤)
  (1 : U.toScheme.ringCatSheaf.obj.obj (op ⊤))) = (1 : Γ(X, U))
 rw [hc]
 exact (cA ((zi X).presheaf.map (eH a.symm).op)
  (map_one (U.ι.appIso ⊤).inv.hom)).trans (map_one (X.presheaf.map (eH a.symm).op).hom)
private lemma wU {X : Scheme.{u}} (J : X.Modules) [Injective J] :
 ((zb X).obj J).IsFlasque where
 epi {V W} i := by
  rw [aE]; intro s
  let ιWV : zG W.unop ⟶ zG V.unop :=
   (zH W.unop (zG V.unop)).symm ((zG V.unop).presheaf.map i (zH V.unop (zG V.unop) (𝟙 _)))
  have a : ιWV ≫ z3 V.unop = z3 W.unop := (zH W.unop (zi X)).injective (by
   rw [qR, aAs]; have hn := nAp (z3 V.unop).val i (zH V.unop (zG V.unop) (𝟙 _)); refine hn.trans ?_
   have b : ((z3 V.unop).val.app V)
    (zH V.unop (zG V.unop) (𝟙 _)) = (1 : Γ(X, V.unop)) := by
    have := qR V.unop (𝟙 _) (z3 V.unop); rw [iCp, yX] at this; exact this.symm
   rw [b, yX]; exact map_one ((rO X).map i).hom)
  have : Mono (ιWV ≫ z3 V.unop) := a.symm ▸ vN W.unop
  have : Mono ιWV := mono_of_mono ιWV (z3 V.unop); let g : zG W.unop ⟶ J := (zH W.unop J).symm s
  let f : zG V.unop ⟶ J := Injective.factorThru g ιWV; refine ⟨zH V.unop J f, ?_⟩
  have hn := (nAp f.val i (zH V.unop (zG V.unop) (𝟙 _))).symm
  have c : f.app V.unop (zH V.unop (zG V.unop) (𝟙 _)) =
   zH V.unop J f := by
   rw [← qR V.unop (𝟙 _) f, iCp]
  rw [← c]; refine hn.trans ?_
  have h2 : f.app W.unop ((zG V.unop).val.map i (zH V.unop (zG V.unop) (𝟙 _))) =
   zH W.unop J (ιWV ≫ f) := by
   rw [qR, aAs]; rfl
  exact h2.trans ((cA (zH W.unop J) (Injective.comp_factorThru g ιWV)).trans
   ((zH W.unop J).apply_symm_apply s))
private def q9 {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) :
 (zI U (zi X) ⟶ M) ≃+ qb (X := X.toTopCat) U ((zb X).obj M) where
 toFun f := ⟨z9 M (cP (zk U (zi X)) ≫ f), by
  have h0 : z3 U ≫
   (cP (zk U (zi X)) ≫ f) = 0 := by
   exact (cAs _ _ _).trans ((cA (_ ≫ ·) ((cAs _ _ _).symm.trans ((cA (· ≫ f)
    (cC _)).trans zCp))).trans cZr)
  have ha := cA (zH U M) h0; rw [mZ, qR, yX] at ha
  have hn := nAp (cP (zk U (zi X)) ≫ f).val (oL (lTp : U ≤ ⊤)).op (1 : (rO X).obj (op ⊤))
  refine hn.symm.trans ?_
  rw [show (zi X).val.map (homOfLE (lTp : U ≤ ⊤)).op
   (1 : (rO X).obj (op ⊤)) = (1 : (rO X).obj (op U)) from
   map_one ((rO X).map _).hom]
  exact ha⟩
 invFun s := cD (zk U (zi X)) ((z9 M).symm s.1) (by
  let a := zS U; let b := (rN U.ι).obj (zi X); apply (a.homEquiv b M).injective
  have h0 : (a.homEquiv b M) 0 = 0 := by
   change a.unit.app b ≫ (Scheme.Modules.restrictFunctor U.ι).map (0 : _ ⟶ M) = 0
   rw [Functor.map_zero, cZr]
  rw [h0, a.homEquiv_naturality_right, vv U (zi X), iCp]
  refine sOE (pOE fun W ↦ mX (lEx fun r ↦ ?_))
  have c : U.ι ''ᵁ W.unop ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have e : M.val.map (oL (lTp : U.ι ''ᵁ W.unop ≤ ⊤)).op s.1 =
   M.val.map (oL c).op (M.val.map (oL (lTp : U ≤ ⊤)).op s.1) :=
   PresheafOfModules.map_comp_apply M.val (oL (lTp : U ≤ ⊤)).op (oL c).op s.1
  have d : (M.val.map (oL (lTp : U.ι ''ᵁ W.unop ≤ ⊤)).op s.1 :
   M.val.obj (op (U.ι ''ᵁ W.unop))) = 0 :=
   e.trans ((cA (M.val.map (oL c).op) s.2).trans (mZ _))
  change ((z9 M).symm s.1).val.app (op (U.ι ''ᵁ W.unop)) r = 0
  let r' : (rO X).obj (op (U.ι ''ᵁ W.unop)) := r
  change r' • (M.val.map (homOfLE (lTp : U.ι ''ᵁ W.unop ≤ ⊤)).op s.1 :
   M.val.obj (op (U.ι ''ᵁ W.unop))) = 0
  rw [d]; exact sMz r')
 left_inv f := coequalizer.hom_ext (by
  rw [pDs, (z9 M).symm_apply_apply])
 right_inv s := sE (by
  exact (cA (z9 M) (pDs (zk U (zi X)) ((z9 M).symm s.1) _)).trans ((z9 M).apply_symm_apply s.1))
 map_add' _ _ := sE rfl
private lemma ve (X : Scheme.{u})
 [NoetherianSpace X] {d : ℕ} (m : topologicalKrullDim X ≤ (d : ℕ)) (U : X.Opens) :
 ∀ (q : ℕ), d + 1 ≤ q → ∀ (M : X.Modules), Subsingleton (Ext (zI U (zi X)) M q) := by
 have i : ∀ (k : ℕ) (M : X.Modules), Subsingleton (Ext (zq (X := X.toTopCat) U (za X.toTopCat))
  ((zb X).obj M) k) →
  Subsingleton (Ext (zI U (zi X)) M k) := by
  intro k; induction k with
  | zero =>
   intro M h0
   have : Subsingleton (qb (X := X.toTopCat) U ((zb X).obj M)) :=
    have := h0
    (Ext.addEquiv₀.trans (zR (X := X.toTopCat) U ((zb X).obj M))).symm.subsingleton
   exact (Ext.addEquiv₀.trans (q9 U M)).subsingleton
  | succ k ihk =>
   intro M hk; let J : X.Modules := Injective.under M
   let ι : M ⟶ J := Injective.ι M; have : ((zb X).obj J).IsFlasque := wU J
   let S := sMk ι (cP ι) (cC ι); have hS : S.ShortExact := { exact := xCk ι }
   have h : (S.map (zb X)).ShortExact := hS.map_of_exact (zb X)
   have : Injective S.X₂ := inferInstanceAs (Injective J); cases k with
   | zero =>
    refine sI fun a b ↦ sZ.mp ?_
    obtain ⟨c₀, j⟩ := vS1 _ hS (a - b) (eZi ((a - b).comp (Ext.mk₀ S.f) (aZr 1))) (zAd 1)
    obtain ⟨c, rfl⟩ := (mBj _ S.X₃).surjective c₀
    let cAb := (zR (X := X.toTopCat) U ((zb X).obj S.X₃)).symm
     (q9 U S.X₃ c)
    obtain ⟨o, l⟩ := vS3 _ h (Ext.mk₀ cAb) (zAd 1) (hk.elim _ _)
    obtain ⟨e, rfl⟩ := (mBj _ ((zb X).obj J)).surjective o
    have n : e ≫ (zb X).map S.g = cAb := (mBj _ _).injective ((mKM e ((zb X).map S.g)).symm.trans l)
    let dJ := (q9 U J).symm
     (zR (X := X.toTopCat) U ((zb X).obj J) e)
    have p : dJ ≫ S.g = c := by
     apply (q9 U S.X₃).injective
     apply sE
     have h1 := cA Subtype.val (yC (X := X.toTopCat) U e ((zb X).map S.g)); rw [n, aAs] at h1
     change (cokernel.π (zk U (zi X)) ≫ dJ ≫ S.g).val.app (op ⊤)
      (1 : X.ringCatSheaf.obj.obj (op ⊤)) =
      (q9 U S.X₃ c).1
     refine Eq.trans ?_ h1.symm
     change S.g.app ⊤ ((q9 U J dJ).1) = _; rw [aAs]; rfl
    have h0 : (Ext.mk₀ c).comp hS.extClass (zAd 1) = 0 := by
     rw [← p, ← mKM, cA2 _ _ _ (zAd 1), hS.comp_extClass]; exact mZ ((Ext.mk₀ dJ).precomp M (zAd 1))
    exact j.symm.trans h0
   | succ r =>
    have hQ : Subsingleton (Ext (zq (X := X.toTopCat) U (za X.toTopCat))
     ((zb X).obj S.X₃) (r + 1)) :=
     q2 h (qO ((zb X).obj J) U r) hk
    exact yh hS (ihk S.X₃ hQ) (sI fun x y ↦ (eZi x).trans (eZi y).symm)
 have : NoetherianSpace X.toTopCat := ‹NoetherianSpace X›
 exact fun q hq M ↦ i q M (qQ d X.toTopCat m U ((zb X).obj M) q hq)
private lemma yS {X : Scheme.{u}} (M : X.Modules) (n : ℕ)
 {m : ℕ} (U : Fin m → X.Opens) (e : (⨆ k : Fin m, U k) = ⊤)
 (f : ∀ k : Fin m, HasInjectiveDimensionLE ((rN (U k).ι).obj M) n) :
 HasInjectiveDimensionLE M n := by
 have g : ∀ (r : ℕ) (V : Fin r → X.Opens),
  (∀ k : Fin r, HasInjectiveDimensionLE ((rN (V k).ι).obj M) n) →
  ∀ (H : X.Modules), (∀ x : X, (∀ k : Fin r, x ∉ V k) → IsZero (H.presheaf.stalk x)) →
  ∀ (q : ℕ), n + 1 ≤ q → Subsingleton (Ext H M q) := by
  intro r; induction r with
  | zero =>
   intro _ _ H hsupp q _; have i : IsZero H := (qW H).mpr fun x ↦ hsupp x fun k ↦ k.elim0
   exact sI fun a b ↦ by
    have l : 𝟙 H = 0 := i.eq_of_src _ _; have h0 : ∀ t : Ext H M q, t = 0 := fun t ↦ by
     rw [← eMi t, l, eMz, eZr]
    exact (h0 a).trans (h0 b).symm
  | succ r ihr =>
   intro V hV H hsupp q hq; have hS := yl (V 0) H
   have h1 : Subsingleton (Ext (qB (V 0) H).X₁ M q) := by
    have := hV 0
    have p : Subsingleton (Ext ((rN (V 0).ι).obj H) ((rN (V 0).ι).obj M) q) :=
     (qm _ n).mp (hV 0) _ q hq
    exact (ya (zS (V 0)) (vD (V 0)) ((rN (V 0).ι).obj H) q M).subsingleton
   have h3 : Subsingleton (Ext (zI (V 0) H) M q) :=
    ihr (fun j ↦ V j.succ) (fun j ↦ hV j.succ) (zI (V 0) H) (fun x hx ↦ by
     by_cases d : x ∈ V 0
     · exact q3 (V 0) H d
     · have := qIπ_stalk_isIso_of_notMem (V 0) H d
       exact (hsupp x (Fin.cases d hx)).of_iso (asIso ((sF x).map
        (cP (zk (V 0) H)).mapPresheaf)).symm) q hq
   refine sI fun a b ↦ sZ.mp ?_
   obtain ⟨c, hc⟩ := cS2 hS M (a - b) (h1.elim _ _)
   rw [← hc, h3.elim c 0]; exact (Ext.mk₀ _).comp_zero M q q (zAd q)
 refine (qm M n).mpr fun H q hq ↦ g m U f H (fun x hx ↦ False.elim ?_) q hq
 have h : x ∈ ⨆ k : Fin m, U k := e.symm ▸ trivial; obtain ⟨k, o⟩ := mIs.mp h; exact hx k o
private lemma yK {X Y : Scheme.{u}} (e : Y ≅ X) (M : X.Modules) (n : ℕ)
 (h : HasInjectiveDimensionLE ((Scheme.Modules.pushforward e.inv).obj M) n) :
 HasInjectiveDimensionLE M n := by
 let a : X.Modules ≌ Y.Modules := CategoryTheory.Equivalence.mk
  (Scheme.Modules.pushforward e.inv)
  (Scheme.Modules.pushforward e.hom)
  ((Scheme.Modules.pushforwardId X).symm.trans
   ((Scheme.Modules.pushforwardCongr e.inv_hom_id.symm).trans
    (Scheme.Modules.pushforwardComp e.inv e.hom).symm))
  ((Scheme.Modules.pushforwardComp e.hom e.inv).trans
   ((Scheme.Modules.pushforwardCongr e.hom_inv_id).trans (Scheme.Modules.pushforwardId Y)))
 have : a.symm.functor.Additive :=
  { map_add := by intros; apply Scheme.Modules.hom_ext; intro _; rfl }
 have : a.symm.functor.IsRightAdjoint := a.toAdjunction.isRightAdjoint
 have : a.symm.functor.PreservesMonomorphisms := inferInstance
 have hR : ∀ S : ShortComplex X.Modules,
  S.ShortExact → (S.map a.symm.inverse).ShortExact := fun S hS ↦ by
  have : a.symm.inverse.IsLeftAdjoint := a.toAdjunction.isLeftAdjoint
  have : a.symm.inverse.IsRightAdjoint := a.symm.toAdjunction.isRightAdjoint
  have : a.symm.inverse.Additive :=
   { map_add := by intros; apply Scheme.Modules.hom_ext; intro _; rfl }
  exact hS.map_of_exact a.symm.inverse
 refine (qm M n).mpr fun H q hq ↦ ?_
 have : Subsingleton (Ext (a.functor.obj H) (a.symm.inverse.obj M) q) :=
  (qm _ n).mp h (a.functor.obj H) q hq
 have h1 : Subsingleton (Ext (a.symm.functor.obj (a.functor.obj H)) M q) :=
  (ya a.symm.toAdjunction hR (a.functor.obj H) q M).subsingleton
 exact zY (a.unitIso.app H).symm q h1

/-!
## Section 4. Affine Codimension Devissage, the `2d` Bound, and Main Theorem

On any Noetherian affine scheme `X = Spec A` of Krull dimension at most `d`, we prove a reusable
codimension devissage theorem (for arbitrary target bound `n`) reducing `inj.dim_{O_X}(M) <= n` to
the vanishing of `Ext^q_{O_X}(i_{P, *}(N), M)` (`q > n`) for skyscraper `O_X`-modules at prime
ideals `P in Spec A`. Identifying each skyscraper sheaf `i_{P, *}(N)` with the closed truncation
`(N_A^~)_{V(P)}`, resolving `N_A` over a regular ring `A` in length `<= d` via Section 1, applying
Grothendieck local vanishing for `(O_X)_{V(P)}`, and gluing across a finite affine open cover of
any regular Noetherian scheme `X` of Krull dimension `d < infty` proves `inj.dim_{O_X}(M) <= 2d` and
settles Olaf Schnuerer's primary question (MathOverflow 112786).
-/

private instance jp (A : Type u) [CommRing A] : (tilde.functor (cO A)).IsLeftAdjoint :=
 (tilde.adjunction (R := cO A)).isLeftAdjoint
private instance jy (A : Type u) [CommRing A] : (tilde.functor (cO A)).Additive :=
 let _ := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
  (tilde.functor (cO A))
 Functor.additive_of_preservesBinaryBiproducts _
private lemma wV {A : Type u} [CommRing A] (T : Submonoid A)
 {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
 {Y1 Y2 Y3 : Type u} [AddCommGroup Y1] [AddCommGroup Y2] [AddCommGroup Y3]
 [Module A Y1] [Module A Y2] [Module A Y3]
 (l1 : S.X₁ →ₗ[A] Y1) (l2 : S.X₂ →ₗ[A] Y2) (l3 : S.X₃ →ₗ[A] Y3)
 [IsLocalizedModule T l1] [IsLocalizedModule T l2] [IsLocalizedModule T l3]
 (φ : Y1 →ₗ[A] Y2) (ψ : Y2 →ₗ[A] Y3)
 (hφ : ∀ m, φ (l1 m) = l2 (S.f m)) (hψ : ∀ m, ψ (l2 m) = l3 (S.g m)) :
 Function.Injective φ ∧ Surjective ψ ∧ ∀ z, ψ z = 0 → ∃ w, φ w = z :=
 ⟨fun z₁ z₂ hz ↦ sZ.mp (by
  obtain ⟨⟨m, s⟩, hms⟩ := lSu T l1 (z₁ - z₂)
  have h0 : l2 (S.f m) = 0 := (hφ m).symm.trans ((cA φ hms.symm).trans
   ((φ.map_smul s.1 _).trans ((cA (s.1 • ·) ((sSB φ z₁ z₂).trans (sZ.mpr hz))).trans (sMz s.1))))
  obtain ⟨t, ht⟩ := (lEz T l2).mp h0
  have htm : t.1 • m = 0 := (mM S.f).mp hS.mono_f
   ((S.f.hom.map_smul t.1 m).trans (ht.trans (mZ S.f.hom).symm))
  exact ((Module.End.isUnit_iff _).mp (lMu l1 (t * s))).injective
   ((mSm t.1 s.1 (z₁ - z₂)).trans ((cA (t.1 • ·) hms).trans
    ((l1.map_smul t.1 m).symm.trans ((cA l1 htm).trans ((mZ l1).trans (sMz (t * s).1).symm)))))),
  fun z ↦ by
   obtain ⟨⟨m3, s⟩, hms⟩ := lSu T l3 z; obtain ⟨m2, rfl⟩ := (mE S.g).mp hS.epi_g m3
   obtain ⟨w, hw⟩ := ((Module.End.isUnit_iff _).mp (lMu l2 s)).surjective (l2 m2)
   exact ⟨w, ((Module.End.isUnit_iff _).mp (lMu l3 s)).injective
    ((ψ.map_smul s.1 w).symm.trans ((cA ψ hw).trans ((hψ m2).trans hms.symm)))⟩,
  fun z hz ↦ by
   obtain ⟨⟨m2, s⟩, hms⟩ := lSu T l2 z
   have h0 : l3 (S.g m2) = 0 := (hψ m2).symm.trans ((cA ψ hms.symm).trans
    ((ψ.map_smul s.1 z).trans ((cA (s.1 • ·) hz).trans (sMz s.1))))
   obtain ⟨t, ht⟩ := (lEz T l3).mp h0
   obtain ⟨m1, hm₁⟩ := (mEx S).mp hS.exact (t.1 • m2) ((S.g.hom.map_smul t.1 m2).trans ht)
   obtain ⟨w, hw⟩ := ((Module.End.isUnit_iff _).mp (lMu l1 (t * s))).surjective (l1 m1)
   exact ⟨w, ((Module.End.isUnit_iff _).mp (lMu l2 (t * s))).injective
    ((φ.map_smul (t * s).1 w).symm.trans ((cA φ hw).trans ((hφ m1).trans
     ((cA l2 hm₁).trans ((l2.map_smul t.1 m2).trans
      ((cA (t.1 • ·) hms.symm).trans (mSm t.1 s.1 z).symm))))))⟩⟩
private lemma wL (A : Type u) [CommRing A] (S : ShortComplex (ModuleCat.{u} A)) (hS : S.ShortExact)
 (Q : Spec (cO A)) :
 ((S.map (tilde.functor (cO A))).map (zb (Spec (cO A)) ⋙ TopCat.Sheaf.forget _ _ ⋙
  sF Q)).ShortExact := by
 let R : CommRingCat.{u} := cO A; let Qp : PrimeSpectrum.Top A := Q
 have : Qp.asIdeal.IsPrime := Qp.2; let T := Qp.asIdeal.primeCompl
 let c := zb (Spec R) ⋙ TopCat.Sheaf.forget _ _ ⋙
  sF Q
 let d (K : ModuleCat.{u} R) :
  TopCat.Presheaf AddCommGrpCat.{u} (PrimeSpectrum.Top A) :=
  (moduleStructurePresheaf A (K : Type u)).presheaf
 let toSt (K : ModuleCat.{u} R) := StructureSheaf.toStalkₗ A (K : Type u) Qp
 have j (K : ModuleCat.{u} R) : IsLocalizedModule T (toSt K) := inferInstance
 let e (K : ModuleCat.{u} R) (r : A) (w : (tilde K).presheaf.stalk Q) :
  (tilde K).presheaf.stalk Q :=
  r • (show (d K).stalk Qp from w)
 have a : ∀ (K : ModuleCat.{u} R) (r : A) (w : (tilde K).presheaf.stalk Q),
  e K r w = ((Spec R).presheaf.germ ⊤ Q trivial ((Scheme.ΓSpecIso R).inv r)) • w :=
  fun _ _ _ ↦ rfl
 have h : ∀ {M N : ModuleCat.{u} R} (f : M ⟶ N) (m : M),
  c.map (tilde.map f) (toSt M m) = toSt N (f m) := fun {M N} f m ↦
  (sM ⊤ Q trivial (tilde.map f).mapPresheaf (tilde.toOpen M ⊤ m)).trans
   (cA ((tilde N).presheaf.germ ⊤ Q trivial) (cH (tilde.toOpen_map_app f ⊤) m))
 have b : ∀ {M N : ModuleCat.{u} R} (f : M ⟶ N) (r : R) (w : (tilde M).presheaf.stalk Q),
  c.map (tilde.map f) (e M r w) = e N r (c.map (tilde.map f) w) :=
  fun {M N} f r w ↦ by
   rw [a M r w, a N r (c.map (tilde.map f) w)]
   exact ((ze (Spec R) Q).map (tilde.map f)).hom.map_smul
    ((Spec R).presheaf.germ ⊤ Q trivial ((Scheme.ΓSpecIso R).inv r)) w
 let i {M N : ModuleCat.{u} R} (f : M ⟶ N) : (d M).stalk Qp →ₗ[A] (d N).stalk Qp :=
  { toFun := c.map (tilde.map f)
    map_add' := mA (c.map (tilde.map f)).hom
    map_smul' := fun r w ↦ b f r w }
 obtain ⟨h1, h2, h3⟩ := wV T hS (toSt S.X₁) (toSt S.X₂) (toSt S.X₃) (i S.f) (i S.g) (h S.f) (h S.g)
 exact { mono_f := (aM _).mpr h1
         epi_g := (aE _).mpr h2
         exact := (aEx _).mpr h3 }
private lemma yZ (A : Type u) [CommRing A]
 (S : ShortComplex (ModuleCat.{u} A)) (hS : S.ShortExact) :
 (S.map (tilde.functor (cO A))).ShortExact :=
 (qk _).mpr (wL A S hS)
private def qu {A : Type u} [CommRing A] (P : Spec (cO A)) : (Spec (cO A)).Opens :=
 ⟨(zeroLocus (P.asIdeal : Set A))ᶜ, (isClosed_zeroLocus (P.asIdeal : Set A)).isOpen_compl⟩
private lemma qC {A : Type u} [CommRing A] (P Q : Spec (cO A)) :
 Q ∈ qu P ↔ ¬ P.asIdeal ≤ Q.asIdeal := by
 exact not_congr (PrimeSpectrum.mem_zeroLocus Q (P.asIdeal : Set A))
private def vz {A : Type u} [CommRing A] (P : Spec (cO A))
 (N : ModuleCat.{u} ((Spec (cO A)).presheaf.stalk P)) :
 let sk := sK (Spec (cO A)) P N
 zI (qu P) (tilde (R := cO A) ((moduleSpecΓFunctor (R := cO A)).obj sk)) ≅ sk := by
 let X := Spec (cO A); let sk : X.Modules := sK X P N
 let U : X.Opens := qu P; let NA : ModuleCat.{u} A := (moduleSpecΓFunctor (R := cO A)).obj sk
 let cMap : tilde (R := cO A) NA ⟶ sk :=
  Scheme.Modules.fromTildeΓ (R := cO A) sk
 have j : P ∉ U := fun h ↦ ((qC P P).mp h) lRf
 have v : IsZero ((zF U).obj ((rN U.ι).obj sk)) := (qW _).mpr fun Q ↦ by
  by_cases hQ : Q ∈ U
  · have h1 := yk X ⟨U, hQ, j⟩ N
    have h2 : IsZero (((rN U.ι).obj sk).presheaf.stalk
     ⟨Q, hQ⟩) := h1.of_iso ((Scheme.Modules.restrictStalkNatIso U.ι ⟨Q, hQ⟩).app sk)
    exact h2.of_iso (w1 U _ hQ)
  · exact yi U _ hQ
 have w : zk U (tilde (R := cO A) NA) ≫ cMap = 0 := by
  have B : (zF U).map ((rN U.ι).map cMap) ≫ zk U sk = zk U (tilde (R := cO A) NA) ≫ cMap :=
   (zS U).counit.naturality cMap
  rw [← B]; exact (cA (_ ≫ ·) (v.eq_of_src _ _)).trans cZr
 let ω : zI U (tilde (R := cO A) NA) ⟶ sk :=
  cD (zk U (tilde (R := cO A) NA)) cMap w
 have : IsIso ω := (yr ω).mpr fun Q ↦ by
  by_cases hQ : Q ∈ U
  · exact iZo _ (q3 U _ hQ).isoZero (yk X ⟨U, hQ, j⟩ N).isoZero
  · have C : P.asIdeal ≤ Q.asIdeal := cN.mp (mt (qC P Q).mpr hQ)
    have m : ∀ V : X.Opens, Q ∈ V → P ∈ V := fun V hQV ↦ by
     obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hQf, hfV⟩ := bB hQV V.2
     exact hfV fun hfP ↦ (show f ∉ Q.asIdeal from hQf) (C hfP)
    have hπIso := qIπ_stalk_isIso_of_notMem U (tilde (R := cO A) NA) hQ
    let R : CommRingCat.{u} := cO A; let d := sF Q
    let Qp : PrimeSpectrum A := Q; let Pp : PrimeSpectrum A := P
    have : Qp.asIdeal.IsPrime := Qp.2; have : Pp.asIdeal.IsPrime := Pp.2
    have k : ∀ s : Qp.asIdeal.primeCompl, Bijective (fun f : NA ↦ s.1 • f) := fun s ↦ by
     have hsP : s.1 ∈ Pp.asIdeal.primeCompl := fun hsP ↦ s.2 (C hsP)
     have E : IsUnit (X.presheaf.germ ⊤ P trivial ((Scheme.ΓSpecIso R).inv s.1)) :=
      IsLocalization.map_units (R := A) ((Spec.structureSheaf A).presheaf.stalk Pp) ⟨s.1, hsP⟩
     obtain ⟨u, hu⟩ := E
     have x : ∀ (a : A) (f : NA), (a • f) ⟨trivial⟩ =
      X.presheaf.germ ⊤ P trivial ((Scheme.ΓSpecIso R).inv a) • f ⟨trivial⟩ :=
      fun _ _ ↦ rfl
     refine ⟨fun f1 f2 hf ↦ fX fun _ ↦ ?_, fun f ↦
      let g : NA := fun _ ↦ (↑u⁻¹ : (pSt X) P) • f ⟨trivial⟩
      ⟨g, fX fun _ ↦ by
       change (s.1 • g) ⟨trivial⟩ = f ⟨trivial⟩; rw [x, ← hu, ← mSm, Units.mul_inv, oSm]⟩⟩
     have h1 : (u : (pSt X) P) • f1 ⟨trivial⟩ =
      (u : (pSt X) P) • f2 ⟨trivial⟩ := by
      rw [hu, ← x, ← x]; exact cF hf ⟨trivial⟩
     have h2 := cA ((↑u⁻¹ : (pSt X) P) • ·) h1; rwa [← mSm, ← mSm, Units.inv_mul, oSm, oSm] at h2
    let NR : ModuleCat.{u} R := (moduleSpecΓFunctor (R := R)).obj sk
    let QR : PrimeSpectrum.Top A := Q; have : QR.asIdeal.IsPrime := QR.2
    let toSt := StructureSheaf.toStalkₗ A (NR : Type u) QR
    have : IsLocalizedModule QR.asIdeal.primeCompl toSt := inferInstance
    have e : Bijective toSt := ⟨fun a b hab ↦ sZ.mp (by
     obtain ⟨t, ht⟩ := (lEz QR.asIdeal.primeCompl toSt).mp
      (show toSt (a - b) = 0 by rw [sSB, hab, sLf])
     have F : t.1 • (a - b) = 0 := ht; exact (k t).1 (F.trans (sMz t.1).symm)), fun z ↦ by
      obtain ⟨⟨a, t⟩, hat⟩ := lSu QR.asIdeal.primeCompl toSt z; obtain ⟨b, hb⟩ := (k t).2 a
      refine ⟨b, ((Module.End.isUnit_iff _).mp (lMu toSt t)).injective ?_⟩
      exact (toSt.map_smul t.1 b).symm.trans ((cA toSt hb).trans hat.symm)⟩
    let p := qo X m N; have i : Bijective (d.map cMap.mapPresheaf) := by
     have G : ∀ a : NA, p.hom (d.map cMap.mapPresheaf (toSt a)) = a ⟨trivial⟩ := fun a ↦
      (cA p.hom (sM ⊤ Q trivial cMap.mapPresheaf (tilde.toOpen (R := R) NA ⊤ a))).trans
       ((cH (cZd (qK X m N) (op (⟨⊤, trivial⟩ : OpenNhds Q)))
        (cMap.app ⊤ (tilde.toOpen (R := R) NA ⊤ a))).trans
        (cF (cH (Scheme.Modules.toOpen_fromTildeΓ_app (R := R) sk ⊤) a) ⟨trivial⟩))
     have o : Bijective (fun a : NA ↦ a ⟨trivial⟩) :=
      ⟨fun a₁ a₂ h ↦ fX fun _ ↦ h, fun n ↦ ⟨fun _ ↦ n, rfl⟩⟩
     have l : Bijective p.hom := bI p.hom
     have q : Bijective (d.map cMap.mapPresheaf ∘ toSt) :=
      (Bijective.of_comp_iff' l _).mp (by convert o using 1; ext a; exact G a)
     exact (Bijective.of_comp_iff _ e).mp q
    have y : IsIso (d.map cMap.mapPresheaf) := (iB _).mpr i
    let πc := cP (zk U (tilde (R := cO A) NA))
    have D : d.map πc.mapPresheaf ≫ d.map ω.mapPresheaf = d.map cMap.mapPresheaf := by
     let r := zb X ⋙ TopCat.Sheaf.forget _ _ ⋙ d; change r.map πc ≫ r.map ω = r.map cMap
     rw [← r.map_comp, pDs]
    have : IsIso (d.map πc.mapPresheaf) := hπIso
    have : IsIso (d.map πc.mapPresheaf ≫ d.map ω.mapPresheaf) := D.symm ▸ y
    exact iCl (d.map πc.mapPresheaf) (d.map ω.mapPresheaf)
 exact asIso ω
private lemma wW {A α : Type u} [CommRing A] [TopologicalSpace α]
 (g : α → PrimeSpectrum A) (hg : Continuous g) {C : Set α} (hC : IsIrreducible C) :
 (⨅ w ∈ C, (g w).asIdeal).IsPrime := by
 refine Ideal.isPrime_iff.mpr ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
 · obtain ⟨z, hz⟩ := hC.1
   exact (g z).2.ne_top (eq_top_iff.mpr fun r _ ↦
    (Ideal.mem_iInf.mp ((Ideal.mem_iInf.mp (htop.symm ▸ Submodule.mem_top)) z)) hz)
 · by_contra hn; push Not at hn
   have c : ∀ r : A, r ∉ ⨅ w ∈ C, (g w).asIdeal → ∃ w ∈ C, r ∉ (g w).asIdeal := fun r hr ↦ by
    by_contra h; push Not at h
    exact hr (Ideal.mem_iInf.mpr fun w ↦ Ideal.mem_iInf.mpr fun hw ↦ h w hw)
   obtain ⟨wa, d, j⟩ := c a hn.1; obtain ⟨wb, e, k⟩ := c b hn.2
   obtain ⟨w, l, f, i⟩ := hC.2 _ _ ((basicOpen a).2.preimage hg) ((basicOpen b).2.preimage hg)
    ⟨wa, d, j⟩ ⟨wb, e, k⟩
   exact ((g w).2.mem_or_mem ((Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hab w)) l)).elim f i
private lemma vQ {A : Type u} [CommRing A] [IsNoetherianRing A]
 {c : ℕ} {U S : Set (PrimeSpectrum A)} (g : IsOpen U) (i : S ⊆ U)
 (j : ∀ q ∈ U, q ∉ S → ∃ f : A, q ∈ basicOpen f ∧ (basicOpen f : Set (PrimeSpectrum A)) ⊆ Sᶜ)
 (e : ∀ q : PrimeSpectrum A, q.asIdeal.height < (c : ℕ∞) → q ∉ S)
 (P : PrimeSpectrum A) (b : P.asIdeal.height = (c : ℕ∞)) (hP : P ∈ S)
 (C : Set S) (d : IsIrreducible C) (k : (⟨P, hP⟩ : S) ∈ C) :
 P.asIdeal = ⨅ w ∈ C, w.1.asIdeal := by
 have hηp : (⨅ w ∈ C, w.1.asIdeal).IsPrime := wW Subtype.val continuous_subtype_val d
 let η : PrimeSpectrum A := ⟨⨅ w ∈ C, w.1.asIdeal, hηp⟩
 have hηle : η.asIdeal ≤ P.asIdeal := fun a ha ↦
  (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp ha ⟨P, hP⟩)) k
 have hηU : η ∈ U := by
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hpf, hfU⟩ := bB (i hP) g
  exact hfU fun hfη ↦ (show f ∉ P.asIdeal from hpf) (hηle hfη)
 have hηS : η ∈ S := xC fun hnotS ↦ by
  obtain ⟨f, hηf, l⟩ := j η hηU hnotS
  obtain ⟨w, hwC, hwf⟩ : ∃ w ∈ C, f ∉ w.1.asIdeal := xC fun hall ↦
   hηf (Ideal.mem_iInf.mpr fun w ↦ Ideal.mem_iInf.mpr fun hw ↦ cN.mp fun hwf ↦ hall ⟨w, hw, hwf⟩)
  exact l hwf w.2
 refine (eq_of_le_of_not_lt hηle fun hlt ↦ ?_).symm
 have : P.asIdeal.IsPrime := P.2
 have : P.asIdeal.FiniteHeight := ⟨Or.inr (b.trans_ne (ENat.natCast_ne_top c))⟩
 exact False.elim (e η (b ▸ Ideal.height_strict_mono_of_isPrime hlt) hηS)
private lemma wY {A : Type u} [CommRing A] [IsNoetherianRing A]
 (c : ℕ) (U : Set (PrimeSpectrum A)) (d : IsOpen U) (S : Set (PrimeSpectrum A))
 (e : S ⊆ U)
 (g : ∀ q ∈ U, q ∉ S → ∃ f : A, q ∈ basicOpen f ∧ (basicOpen f : Set (PrimeSpectrum A)) ⊆ Sᶜ)
 (b : ∀ q : PrimeSpectrum A, q.asIdeal.height < (c : ℕ∞) → q ∉ S) :
 {p : {P : PrimeSpectrum A // P.asIdeal.height = (c : ℕ∞)} | p.1 ∈ S}.Finite := by
 have : NoetherianSpace S := TopologicalSpace.NoetherianSpace.set S
 have : Finite (irreducibleComponents S) :=
  Set.Finite.to_subtype NoetherianSpace.finite_irreducibleComponents
 let a : {p : {P : PrimeSpectrum A // P.asIdeal.height = (c : ℕ∞)} | p.1 ∈ S} →
  irreducibleComponents S := fun p ↦
  ⟨irreducibleComponent ⟨p.1.1, p.2⟩, irreducibleComponent_mem_irreducibleComponents _⟩
 refine Set.finite_coe_iff.mp (Finite.of_injective a fun p1 p2 heq ↦ sE (sE ?_))
 have h1 := vQ d e g b p1.1.1 p1.1.2 p1.2 (a p1).1 (a p1).2.1 mem_irreducibleComponent
 have h2 := vQ d e g b p2.1.1 p2.1.2 p2.2 (a p2).1 (a p2).2.1 mem_irreducibleComponent
 have hc : (⨅ w ∈ (a p1).1, w.1.asIdeal) = ⨅ w ∈ (a p2).1, w.1.asIdeal := by rw [heq]
 exact PrimeSpectrum.ext (h1.trans (hc.trans h2.symm))
private lemma wH {A : Type u} [CommRing A] [IsNoetherianRing A] (c : ℕ) (H : (Spec (cO A)).Modules)
 (hlow : ∀ Q : Spec (cO A), Q.asIdeal.height < (c : ℕ∞) → IsZero (H.presheaf.stalk Q))
 (V : (Spec (cO A)).Opens) (s : Γ(H, V)) :
 {p : {P : Spec (cO A) // P.asIdeal.height = (c : ℕ∞)} |
  ∃ h : p.1 ∈ V, H.presheaf.germ V p.1 h s ≠ 0}.Finite :=
 wY c V.1 V.2 {q | ∃ hq : (q : Spec (cO A)) ∈ V, H.presheaf.germ V q hq s ≠ 0}
  (fun _ h ↦ h.1)
  (fun q hqV hqS ↦ by
   have hq0 : H.presheaf.germ V q hqV s = 0 := cN.mp fun h ↦ hqS ⟨hqV, h⟩
   obtain ⟨W, hqW, i1, _, hw0⟩ := gEq H.presheaf q hqV hqV s 0 (hq0.trans (mZ _).symm)
   rw [mZ] at hw0; obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hqf, hfW⟩ := bB hqW W.2
   refine ⟨f, hqf, fun q' hq'f ⟨_, hne⟩ ↦ hne ?_⟩
   rw [← gR H.presheaf i1 q' (hfW hq'f) s, hw0, mZ])
  (fun q hlt ⟨_, hne⟩ ↦ hne ((aZ.mp (hlow q hlt)).elim _ 0))
private def zX {X : Scheme.{u}} {ι : Type u} (pt : ι → X)
 (N : ∀ i : ι, ModuleCat.{u} ((pSt X) (pt i))) (V : X.Opensᵒᵖ) :
 Submodule ((rO X).obj V) (∀ i : ι, (sK X (pt i) (N i)).val.obj V) where
 carrier := {f | {i : ι | f i ≠ 0}.Finite}
 zero_mem' := by simp
 add_mem' {f g} hf hg := (hf.union hg).subset fun i hi ↦ by
  by_cases hfi : f i = 0
  · exact Or.inr fun hgi ↦ hi (by change f i + g i = 0; rw [hfi, hgi, aZr])
  · exact Or.inl hfi
 smul_mem' r {f} hf := hf.subset fun i hi hfi ↦ hi (by change r • f i = 0; rw [hfi, sMz])
private def jd {X : Scheme.{u}} {ι : Type u} (pt : ι → X)
 (N : ∀ i : ι, ModuleCat.{u} ((pSt X) (pt i))) {V W : X.Opensᵒᵖ} (k : V ⟶ W) :
 mO ((rO X).obj V) (zX pt N V) ⟶ (ModuleCat.restrictScalars ((rO X).map k).hom).obj
  (mO ((rO X).obj W) (zX pt N W)) :=
 letI : Module ((rO X).obj V) (zX pt N W) :=
  Module.compHom (zX pt N W) ((rO X).map k).hom
 ModuleCat.ofHom (X := zX pt N V) (Y := zX pt N W)
  { toFun := fun f ↦ ⟨fun i ↦ (sK X (pt i) (N i)).val.map k (f.1 i),
     f.2.subset fun i hi hfi ↦ hi (by
      change (skyscraperModule X (pt i) (N i)).val.map k (f.1 i) = 0; rw [hfi, mZ])⟩
    map_add' := fun _ _ ↦ sE (fX fun _ ↦ rfl)
    map_smul' := fun r f ↦ sE (fX fun i ↦ (sK X (pt i) (N i)).val.map_smul k r (f.1 i)) }
private def v0 {X : Scheme.{u}} {ι : Type u} (pt : ι → X)
 (N : ∀ i : ι, ModuleCat.{u} ((pSt X) (pt i))) :
 PresheafOfModules.{u} (rO X) where
 obj V := mO ((rO X).obj V) (zX pt N V)
 map k := jd pt N k
 map_id _ := mX (lEx fun _ ↦ sE rfl)
 map_comp {V1 _ V3} i j :=
  letI : Module ((rO X).obj V1) (zX pt N V3) :=
   Module.compHom (zX pt N V3) ((rO X).map (i ≫ j)).hom
  mX (lEx fun _ ↦ sE rfl)
private lemma w4 {X : Scheme.{u}} [NoetherianSpace X]
 {ι : Type u} (pt : ι → X) (N : ∀ i : ι, ModuleCat.{u} ((pSt X) (pt i))) :
 TopCat.Presheaf.IsSheaf (v0 pt N).presheaf := by
 refine (uG (C := AddCommGrpCat.{u}) (X := X.toTopCat) _).mpr fun κ (W : κ → X.Opens) sf hsf ↦ ?_
 let c : ∀ i : ι, (sK X (pt i) (N i)).val.obj (op (iSup W)) :=
  fun i h ↦ let a := (mIs.mp h.down).choose
   (sf a).1 i ⟨(mIs.mp h.down).choose_spec⟩
 have d : ∀ (a : κ) (i : ι), (sK X (pt i) (N i)).val.map (oL (le_iSup W a)).op (c i) =
  (sf a).1 i := fun a i ↦ fX fun ha ↦ by
  have g : pt i ∈ iSup W := mIs.mpr ⟨a, ha.down⟩; let b := (mIs.mp g).choose
  have hb : pt i ∈ W b := (mIs.mp g).choose_spec; have f := cA (fun t ↦ t.1 i) (hsf b a)
  exact cF f ⟨show pt i ∈ W b ⊓ W a from ⟨hb, ha.down⟩⟩
 have j : IsCompact ((iSup W : X.Opens) : Set X) := nMp _
 obtain ⟨t, ht⟩ := j.elim_finite_subcover (fun a ↦ (W a : Set X)) (fun a ↦ (W a).2) (fun x hx ↦ by
  obtain ⟨a, ha⟩ := mIs.mp hx; exact Set.mem_iUnion.mpr ⟨a, ha⟩)
 have e : {i : ι | c i ≠ 0}.Finite :=
  (t.finite_toSet.biUnion fun a _ ↦ (sf a).2).subset fun i hi ↦ by
   have k : ∃ h : pt i ∈ iSup W, c i ⟨h⟩ ≠ 0 := by
    by_contra hall; push Not at hall; exact hi (fX fun h ↦ hall h.down)
   obtain ⟨hW, m⟩ := k; obtain ⟨a, n, l⟩ := Set.mem_iUnion₂.mp (ht hW)
   refine Set.mem_biUnion n fun h0 ↦ m ?_
   have := cF (d a i) ⟨l⟩; exact this.trans (cF h0 ⟨l⟩)
 exact ⟨⟨c, e⟩, fun a ↦ sE (fX fun i ↦ d a i), fun u hu ↦ sE (fX fun i ↦ fX fun h ↦ by
  let a := (mIs.mp h.down).choose; have ha := (mIs.mp h.down).choose_spec
  exact cF (cA (fun r ↦ r.1 i) (hu a)) ⟨ha⟩)⟩
private def z0 {X : Scheme.{u}} [NoetherianSpace X]
 {ι : Type u} (pt : ι → X) (N : ∀ i : ι, ModuleCat.{u} ((pSt X) (pt i))) :
 X.Modules where
 val := v0 pt N
 isSheaf := w4 pt N
private def y8.{w} {ι : Type w} [DecidableEq ι] (G : ι → AddCommGrpCat.{w}) :
 (∐ G) ≅ aO (DirectSum ι fun i ↦ G i) where
 hom := Sigma.desc fun i ↦ aH (DirectSum.of (fun j ↦ G j) i)
 inv := aH (DirectSum.toAddMonoid fun i ↦ (Sigma.ι G i).hom)
 hom_inv_id := sHe _ _ fun i ↦ by
  rw [Sigma.ι_desc_assoc, cId]; exact aX fun x ↦ tAm (fun j ↦ (Sigma.ι G j).hom) i x
 inv_hom_id := aX fun u ↦ DirectSum.induction_on u (mZ _)
  (fun i x ↦ by
   let h0 := Sigma.desc fun j ↦ aH (DirectSum.of (fun k ↦ G k) j)
   change h0.hom (DirectSum.toAddMonoid (fun j ↦ (Sigma.ι G j).hom)
    (DirectSum.of (fun j ↦ G j) i x)) = _
   rw [tAm]; exact cH (sId _ i) x)
  (fun a b ha hb ↦ by rw [mA, ha, hb]; rfl)
private lemma qh.{w} {Y : Type w} [TopologicalSpace Y] {α : Type*}
 (s : Finset α) (f : α → Opens Y) (y : Y) :
 y ∈ s.inf f ↔ ∀ a ∈ s, y ∈ f a := by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert a t ha ih => simp [Finset.inf_insert, ih]
private instance jn (X : Scheme.{u}) (x : X) :
 (ze X x).PreservesMonomorphisms where
 preserves f _ := (mM _).mpr ((aM _).mp ((z2 f).mp inferInstance x))
private def vX {X : Scheme.{u}} [NoetherianSpace X] {ι : Type u}
 (pt : ι → X) (N : ∀ i : ι, ModuleCat.{u} ((pSt X) (pt i))) (i : ι) :
 sK X (pt i) (N i) ⟶ z0 pt N where
 val :=
  { app := fun V ↦ let hval : ∀ (j : ι) (s : (sK X (pt i) (N i)).val.obj V),
     (sK X (pt j) (N j)).val.obj V :=
     fun j s ↦ @dite _ (j = i) (Classical.propDecidable _) (fun h ↦ h ▸ s) (fun _ ↦ 0)
     ModuleCat.ofHom (X := (sK X (pt i) (N i)).val.obj V) (Y := (z0 pt N).val.obj V)
      { toFun := fun s ↦ ⟨fun j ↦ hval j s, (fSg i).subset fun j hj ↦ xC fun h ↦
         hj (@dif_neg (j = i) (Classical.propDecidable _) h _ _ fun _ ↦ 0)⟩
        map_add' := fun a b ↦ sE (fX fun j ↦ by
         change hval j (a + b) = hval j a + hval j b; dsimp only [hval]; by_cases h : j = i
         · subst h; rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
         · rw [dif_neg h, dif_neg h, dif_neg h, aZr])
        map_smul' := fun r a ↦ sE (fX fun j ↦ by
         change hval j (r • a) = r • hval j a; dsimp only [hval]; by_cases h : j = i
         · subst h; rw [dif_pos rfl, dif_pos rfl]
         · rw [dif_neg h, dif_neg h, sMz]) }
    naturality := fun {V W} k ↦
     letI : Module ((rO X).obj V) (zX pt N W) :=
      Module.compHom (zX pt N W) ((rO X).map k).hom
     mX (lEx fun s ↦ sE (fX fun j ↦ by
      change (@dite _ (j = i) (Classical.propDecidable _)
       (fun h ↦ h ▸ (skyscraperModule X (pt i) (N i)).val.map k s) (fun _ ↦ 0)) =
       (skyscraperModule X (pt j) (N j)).val.map k
        (@dite _ (j = i) (Classical.propDecidable _) (fun h ↦ h ▸ s) (fun _ ↦ 0))
      by_cases h : j = i
      · subst h; rw [dif_pos rfl, dif_pos rfl]
      · rw [dif_neg h, dif_neg h, mZ])) }
private def wl {X : Scheme.{u}} [NoetherianSpace X]
 {ι : Type u} (pt : ι → X) (N : ∀ i : ι, ModuleCat.{u} ((pSt X) (pt i))) :
 (∐ fun i : ι ↦ sK X (pt i) (N i)) ≅ z0 pt N := by
 classical
 let F : ι → X.Modules := fun i ↦ sK X (pt i) (N i); let D : X.Modules := z0 pt N
 let d (i : ι) : F i ⟶ D := vX pt N i; let φ : ∐ F ⟶ D := Sigma.desc d
 have : IsIso φ := (yr φ).mpr fun x ↦ by
  let c := zb X ⋙ sFg X.toTopCat ⋙
   sF x
  let e : (∐ fun i : ι ↦ c.obj (F i)) ≅ c.obj (∐ F) :=
   (PreservesCoproduct.iso c F).symm
  let q := y8 (fun i : ι ↦ c.obj (F i))
  let m (i : ι) : D ⟶ F i :=
   { val :=
      { app := fun V ↦ ModuleCat.ofHom (X := D.val.obj V) (Y := (F i).val.obj V)
         { toFun := fun f ↦ f.1 i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        naturality := fun _ ↦ mX (lEx fun _ ↦ rfl) } }
  have H : ∀ i j : ι, d i ≫ m j = if h : j = i then eH (h ▸ rfl) else 0 :=
   fun i j ↦ Scheme.Modules.hom_ext _ _ fun V ↦ aX fun s ↦ by
    by_cases h : j = i
    · subst h; rw [dif_pos rfl]
      exact @dif_pos (j = j) (Classical.propDecidable _) rfl _ (fun h ↦ h ▸ s) (fun _ ↦ 0)
    · rw [dif_neg h]
      exact @dif_neg (j = i) (Classical.propDecidable _) h _ (fun h ↦ h ▸ s) (fun _ ↦ 0)
  have p : Function.Injective (q.inv ≫ e.hom ≫ c.map φ) := by
   intro u1 u2 hu; rw [← sZ]; have h0 : (q.inv ≫ e.hom ≫ c.map φ) (u1 - u2) = 0 := by
    rw [sSB, hu, sLf]
   ext j
   have C := cA (c.map (m j)) h0; rw [mZ] at C
   have t : ∀ v : DirectSum ι (fun i ↦ c.obj (F i)),
    c.map (m j) ((q.inv ≫ e.hom ≫ c.map φ) v) = v j := fun v ↦ by
    refine DirectSum.induction_on v (by rw [mZ, mZ]; rfl) (fun i a ↦ ?_) (fun a b ha hb ↦ by
     rw [mA, mA, ha, hb, DirectSum.add_apply])
    have h1 : (q.inv ≫ e.hom ≫ c.map φ ≫ c.map (m j)) (DirectSum.of (fun k ↦ c.obj (F k)) i a) =
     c.map (d i ≫ m j) a := by
     have hc : Sigma.ι (fun k ↦ c.obj (F k)) i ≫ e.hom ≫ c.map φ ≫ c.map (m j) =
      c.map (d i ≫ m j) := by
      dsimp only [e, φ]; rw [iSh, pIv, iSc, ← c.map_comp, ← c.map_comp, Sigma.ι_desc_assoc]
     exact (cA (e.hom ≫ c.map φ ≫ c.map (m j))
      (tAm (fun k ↦ (Sigma.ι (fun l ↦ c.obj (F l)) k).hom) i a)).trans
      (cH hc a)
    change (q.inv ≫ e.hom ≫ c.map φ ≫ c.map (m j)) _ = _; rw [h1, H i j]; by_cases w : j = i
    · subst w; simp [DirectSum.of_eq_same]
    · rw [dif_neg w, c.map_zero]
      exact (DirectSum.of_eq_of_ne (β := fun k ↦ c.obj (F k)) i j a w).symm
   exact (t (u1 - u2)).symm.trans C
  have n : Surjective (c.map φ) := fun z ↦ by
   obtain ⟨V, o, f, rfl⟩ := xG D.presheaf z; let A : Finset ι := f.2.toFinset
   have y : f = ∑ i ∈ A, (d i).app V (f.1 i) := sE (fX fun j ↦ by
    have E : (∑ i ∈ A, (d i).app V (f.1 i)).1 j =
     ∑ i ∈ A, ((d i).app V (f.1 i)).1 j := by
     induction A using Finset.induction_on with
     | empty => rfl
     | insert a B ha ih =>
      rw [fIn ha, fIn ha]; exact cA (((d a).app V (f.1 a)).1 j + ·) ih
    rw [E]; by_cases hj : j ∈ A
    · rw [fEs j (fun i _ hij ↦ show ((d i).app V (f.1 i)).1 j = 0 from
       @dif_neg (j = i) (Classical.propDecidable _) hij.symm _ _ (fun _ ↦ 0))
       (fun h ↦ absurd hj h)]
      exact (@dif_pos (j = j) (Classical.propDecidable _) rfl _
       (fun h ↦ h ▸ f.1 j) (fun _ ↦ 0)).symm
    · rw [fEz fun i hi ↦ show ((d i).app V (f.1 i)).1 j = 0 from
       @dif_neg (j = i) (Classical.propDecidable _) (fun h : j = i ↦ hj (h ▸ hi)) _ _ (fun _ ↦ 0)]
      exact cN.mp (mt f.2.mem_toFinset.mpr hj))
   refine ⟨∑ i ∈ A, c.map (Sigma.ι F i) ((F i).presheaf.germ V x o (f.1 i)), ?_⟩
   have hL : c.map φ (∑ i ∈ A, c.map (Sigma.ι F i) ((F i).presheaf.germ V x o (f.1 i))) =
    ∑ i ∈ A, c.map φ (c.map (Sigma.ι F i) ((F i).presheaf.germ V x o (f.1 i))) :=
    sSM (c.map φ).hom _ A
   have hR : ∑ i ∈ A, D.presheaf.germ V x o ((d i).app V (f.1 i)) =
    D.presheaf.germ V x o f := by
    rw [← sSM (D.presheaf.germ V x o).hom, ← y]
   refine hL.trans ((fCg rfl fun i _ ↦ ?_).trans hR)
   have hc : c.map (Sigma.ι F i) ≫ c.map φ = c.map (d i) := by
    rw [← c.map_comp]; exact cA (fun g ↦ c.map g) (sId d i)
   let s0 : c.obj (F i) := (F i).presheaf.germ V x o (f.1 i)
   exact (cH hc s0).trans (sM V x o (d i).mapPresheaf (f.1 i))
  have G : Function.Injective (c.map φ) := fun a b h ↦ by
   have r := (bI e.hom).comp (bI q.inv); obtain ⟨u, rfl⟩ := r.2 a
   obtain ⟨v, rfl⟩ := r.2 b; exact cA _ (p h)
  exact (iB _).mpr ⟨G, n⟩
 exact asIso φ
private lemma wA {X : Scheme.{u}} {A B M : X.Modules} (ψ : A ⟶ B)
 (q : ℕ) (hK : Subsingleton (Ext (kernel ψ) M q)) (hB : Subsingleton (Ext B M q))
 (hC : Subsingleton (Ext (cokernel ψ) M (q + 1))) :
 Subsingleton (Ext A M q) := by
 let S1 := sMk (kI ψ) (cP (kI ψ)) (cC _); have hS₁ : S1.ShortExact := { exact := xCk _ }
 let v : S1.X₃ ⟶ B := cD (kI ψ) ψ (kC ψ); have hv : Mono v := (z2 v).mpr fun x ↦ by
  let Fx := zb X ⋙ TopCat.Sheaf.forget _ _ ⋙
   sF x
  have h1 := hS₁.map_of_exact Fx; have d := (ShortComplex.exact_kernel ψ).map Fx
  have c : Fx.map S1.g ≫ Fx.map v = Fx.map ψ := by rw [← Fx.map_comp, pDs]
  refine (aM _).mpr fun a b h ↦ sZ.mp ?_
  obtain ⟨m, hm⟩ := (aE _).mp h1.epi_g (a - b)
  have e : Fx.map ψ m = 0 := (cH c m).symm.trans ((cA (Fx.map v) hm).trans
   ((sSB (Fx.map v).hom a b).trans (sZ.mpr h)))
  obtain ⟨k, hk⟩ := (aEx _).mp d m e
  exact hm.symm.trans ((cA (Fx.map S1.g) hk.symm).trans (cH (S1.map Fx).zero k))
 let S2 := sMk v (cP ψ)
  (coequalizer.hom_ext (by rw [cokernel.π_desc_assoc, cC, cZr]))
 have hS₂ : S2.ShortExact := (qk S2).mpr fun x ↦ by
  let Fx := zb X ⋙ TopCat.Sheaf.forget _ _ ⋙
   sF x
  have i := (xCk ψ).map Fx
  exact
   { mono_f := Fx.map_mono v
     epi_g := Fx.map_epi (cP ψ)
     exact := (aEx _).mpr fun z hz ↦ by
      obtain ⟨m, hm⟩ := (aEx _).mp i z hz; refine ⟨Fx.map S1.g m, Eq.trans ?_ hm⟩
      change (Fx.map S1.g ≫ Fx.map v) m = Fx.map ψ m; rw [← Fx.map_comp, pDs] }
 have hI : Subsingleton (Ext S1.X₃ M q) := ⟨fun a b ↦ sZ.mp (by
  obtain ⟨u, hu⟩ := cS1 hS₂ M (a - b) (Nat.add_comm 1 q) (hC.elim _ 0)
  rw [← hu, hB.elim u 0]; exact (Ext.mk₀ S2.f).comp_zero M q q (zAd q))⟩
 exact ⟨fun a b ↦ sZ.mp (by
  obtain ⟨u, hu⟩ := cS2 hS₁ M (a - b) (hK.elim _ 0)
  rw [← hu, hI.elim u 0]; exact (Ext.mk₀ S1.g).comp_zero M q q (zAd q))⟩
private lemma vJ {X : Scheme.{u}} {A B : X.Modules} (ψ : A ⟶ B) (Q : X)
 (h : IsIso ((sF Q).map ψ.mapPresheaf)) :
 IsZero ((kernel ψ).presheaf.stalk Q) ∧ IsZero ((cokernel ψ).presheaf.stalk Q) := by
 let a := zb X ⋙ sFg X.toTopCat ⋙
  sF Q
 have : IsIso (a.map ψ) := h
 exact ⟨(IsZero.iff_id_eq_zero (a.obj (kernel ψ))).mpr ((cMn (a.map (kI ψ))).mp
  ((cMn (a.map ψ)).mp (by
   rw [iCp, zCp, zCp, ← a.map_comp, kC, a.map_zero]))),
  (IsZero.iff_id_eq_zero (a.obj (cokernel ψ))).mpr ((cEp (a.map (cP ψ))).mp ((cEp (a.map ψ)).mp (by
   rw [cId, cZr, cZr, ← a.map_comp, cC, a.map_zero])))⟩
private lemma vF {A : Type u} [CommRing A] [IsNoetherianRing A]
 {d : ℕ} (G : ringKrullDim A ≤ (d : ℕ))
 (M : (Spec (cO A)).Modules) (n : ℕ)
 (I : letI := w3 (Spec (cO A))
  ∀ (P : Spec (cO A)) (N : ModuleCat.{u} ((Spec (cO A)).presheaf.stalk P)) (q : ℕ), n + 1 ≤ q →
   Subsingleton (Ext (sK (Spec (cO A)) P N) M q)) :
 HasInjectiveDimensionLE M n := by
 classical
 let X := Spec (cO A); have : NoetherianSpace X := inferInstance
 have w : ∀ (k : ℕ) (H : X.Modules),
  (∀ Q : X, Q.asIdeal.height < ((d + 1 - k : ℕ) : ℕ∞) → IsZero (H.presheaf.stalk Q)) →
  ∀ (q : ℕ), n + 1 ≤ q → Subsingleton (Ext H M q) := by
  intro k; induction k with
  | zero =>
   intro H hlow q _
   have T : IsZero H := (qW H).mpr fun Q ↦ hlow Q (by
    have : Q.asIdeal.IsPrime := Q.2
    have hle : (Q.asIdeal.height : WithBot ℕ∞) ≤ (d : ℕ) := hEq.trans G
    have J : Q.asIdeal.height ≤ (d : ℕ) := WithBot.coe_le_coe.mp hle
    exact lt_of_le_of_lt J (by norm_cast; lia))
   exact sI fun a b ↦ by
    have h0 : ∀ t : Ext H M q, t = 0 := fun t ↦ by
     rw [← eMi t, T.eq_of_src (𝟙 H) 0, eMz, eZr]
    exact (h0 a).trans (h0 b).symm
  | succ k ihk =>
   by_cases hk : d + 1 ≤ k
   · intro H hlow q hq
     exact ihk H (fun Q hQ ↦ hlow Q (by rwa [show d + 1 - (k + 1) = d + 1 - k by lia])) q hq
   · set c : ℕ := d + 1 - (k + 1); have K : d + 1 - k = c + 1 := by lia
     intro H hlow q hq; let Idx := {P : X // P.asIdeal.height = (c : ℕ∞)}
     let pt : Idx → X := Subtype.val
     let N : ∀ p : Idx, ModuleCat.{u} ((pSt X) (pt p)) :=
      fun p ↦ (ze X p.1).obj H
     let D : X.Modules := z0 pt N
     let ψ : H ⟶ D :=
      { val :=
         { app := fun V ↦ ModuleCat.ofHom (Y := D.val.obj V)
            { toFun := fun s ↦ ⟨fun (p : Idx) (h : PLift (p.1 ∈ V.unop)) ↦
               H.presheaf.germ V.unop p.1 h.down s, (wH c H
                (fun Q hQ ↦ hlow Q (lt_of_lt_of_le hQ (by norm_cast)))
                V.unop s).subset fun p hp ↦
                xC fun h ↦ hp (fX fun hV ↦ cN.mp fun hn ↦ h ⟨hV.down, hn⟩)⟩
              map_add' := fun s1 s2 ↦ sE (fX fun (p : Idx) ↦ fX fun h ↦
               mA (H.presheaf.germ V.unop p.1 h.down).hom s1 s2)
              map_smul' := fun r s ↦ sE (fX fun (p : Idx) ↦ fX fun h ↦ qz H p.1 V.unop h.down r s) }
           naturality := fun {V W} i ↦ mX (lEx fun s ↦ sE (fX fun (p : Idx) ↦ fX fun hW ↦
            gR H.presheaf i.unop p.1 hW.down s)) } }
     have hψ_iso : ∀ Q : X, Q.asIdeal.height < ((c + 1 : ℕ) : ℕ∞) →
      IsIso ((sF Q).map ψ.mapPresheaf) := by
      intro Q hQlt; have L : Q.asIdeal.height ≤ (c : ℕ∞) := by
       cases hQh : Q.asIdeal.height with
       | top => rw [hQh] at hQlt; exact absurd hQlt (not_lt_of_ge lTp)
       | coe m =>
        rw [hQh] at hQlt; exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast hQlt)
      rcases lt_or_eq_of_le L with hlt | heq
      · have U : IsZero (D.presheaf.stalk Q) := by
         rw [aZ]; refine sI fun a b ↦ sZ.mp ?_
         obtain ⟨V, g, f, hf⟩ := xG D.presheaf (a - b)
         let W : X.Opens := V ⊓ ⟨(⋃ p ∈ f.2.toFinset,
          zeroLocus (p.1.asIdeal : Set A))ᶜ, (f.2.toFinset.finite_toSet.isClosed_biUnion fun p _ ↦
           isClosed_zeroLocus _).isOpen_compl⟩
         have hQW : Q ∈ W := ⟨g, fun hmem ↦ by
          obtain ⟨p, _, E⟩ := Set.mem_iUnion₂.mp hmem
          have x : (c : ℕ∞) ≤ Q.asIdeal.height :=
           p.2 ▸ Ideal.height_mono ((PrimeSpectrum.mem_zeroLocus Q _).mp E)
          exact not_lt_of_ge x hlt⟩
         rw [← hf, ← gR D.presheaf (oL (iL : W ≤ V)) Q hQW f]
         have Z : D.presheaf.map (oL (iL : W ≤ V)).op f = 0 := sE (fX fun p ↦ fX fun hpW ↦ by
          by_cases hp : p ∈ f.2.toFinset
          · exact False.elim (hpW.down.2 (Set.mem_iUnion₂.mpr
             ⟨p, hp, (PrimeSpectrum.mem_zeroLocus p.1 _).mpr Set.Subset.rfl⟩))
          · have h0 : f.1 p = 0 := cN.mp (mt f.2.mem_toFinset.mpr hp); exact cF h0 ⟨hpW.down.1⟩)
         rw [Z, mZ]
        exact iZo _ (hlow Q (lt_of_lt_of_le hlt (by norm_cast))).isoZero U.isoZero
      · let e : Idx := ⟨Q, heq⟩
        have o : ∀ p : Idx, p ≠ e → ¬ p.1.asIdeal ≤ Q.asIdeal := fun p hp hle ↦ by
         have y : p.1.asIdeal < Q.asIdeal := lNe hle fun he ↦ hp (sE (PrimeSpectrum.ext he))
         have : p.1.asIdeal.IsPrime := p.1.2; have : Q.asIdeal.IsPrime := Q.2
         have : Q.asIdeal.FiniteHeight := ⟨Or.inr (by rw [heq]; exact ENat.natCast_ne_top c)⟩
         have := Ideal.height_strict_mono_of_isPrime y; rw [p.2, heq] at this
         exact lt_irrefl _ this
        have O : Function.Injective
         ((sF Q).map ψ.mapPresheaf) := by
         let j : D.presheaf.stalk Q ⟶ H.presheaf.stalk Q :=
          colimit.desc ((oIn Q).op ⋙ D.presheaf)
           { pt := H.presheaf.stalk Q
             ι :=
              { app := fun V ↦ aH
                 { toFun := fun f ↦ f.1 e ⟨V.unop.2⟩
                   map_zero' := rfl
                   map_add' := fun _ _ ↦ rfl }
                naturality := fun _ _ _ ↦ rfl } }
         intro a b hab
         have v : ∀ z : H.presheaf.stalk Q, j ((sF Q).map
          ψ.mapPresheaf z) = z := fun z ↦ by
          obtain ⟨V, g, s, rfl⟩ := xG H.presheaf z; rw [sM V Q g ψ.mapPresheaf s]
          exact cH (cZd (F := (oIn Q).op ⋙ D.presheaf) _ (op (⟨V, g⟩ : OpenNhds Q))) (ψ.app V s)
         exact (v a).symm.trans ((cA j hab).trans (v b))
        have B : Surjective
         ((sF Q).map ψ.mapPresheaf) := by
         intro z; obtain ⟨V, g, f, rfl⟩ := xG D.presheaf z
         obtain ⟨V1, l, s, hs⟩ := xG H.presheaf (f.1 e ⟨g⟩); refine ⟨H.presheaf.germ V1 Q l s, ?_⟩
         rw [sM V1 Q l ψ.mapPresheaf s]
         let bad : Finset Idx :=
          (f.2.toFinset ∪ (ψ.app V1 s).2.toFinset).erase e
         let W : X.Opens := (V ⊓ V1) ⊓ ⟨(⋃ p ∈ bad,
          zeroLocus (p.1.asIdeal : Set A))ᶜ, (bad.finite_toSet.isClosed_biUnion fun p _ ↦
           isClosed_zeroLocus _).isOpen_compl⟩
         have hQW : Q ∈ W := ⟨⟨g, l⟩, fun hmem ↦ by
          obtain ⟨p, hp, E⟩ := Set.mem_iUnion₂.mp hmem
          exact o p (Finset.ne_of_mem_erase hp) ((PrimeSpectrum.mem_zeroLocus Q _).mp E)⟩
         have R : D.presheaf.map (oL (iL.trans iR : W ≤ V1)).op (ψ.app V1 s) =
          D.presheaf.map (oL (iL.trans iL : W ≤ V)).op f :=
          sE (fX fun p ↦ fX fun hpW ↦ by
           by_cases C : p = e
           · subst C; exact hs
           · have S : p ∉ bad := fun hb ↦ hpW.down.2 (Set.mem_iUnion₂.mpr
              ⟨p, hb, (PrimeSpectrum.mem_zeroLocus p.1 _).mpr Set.Subset.rfl⟩)
             have h3 : p ∉ f.2.toFinset := fun hf ↦ S (fEr.mpr ⟨C, Finset.mem_union_left _ hf⟩)
             have hnψ : p ∉ (ψ.app V1 s).2.toFinset := fun hψ ↦
              S (fEr.mpr ⟨C, Finset.mem_union_right _ hψ⟩)
             have h1 : (ψ.app V1 s).1 p = 0 := cN.mp (mt (ψ.app V1 s).2.mem_toFinset.mpr hnψ)
             have h2 : f.1 p = 0 := cN.mp (mt f.2.mem_toFinset.mpr h3)
             exact (cF h1 ⟨hpW.down.1.2⟩).trans (cF h2 ⟨hpW.down.1.1⟩).symm)
         exact (gR D.presheaf (oL (iL.trans iR : W ≤ V1)) Q hQW (ψ.app V1 s)).symm.trans
          ((cA (D.presheaf.germ W Q hQW) R).trans (gR D.presheaf
           (oL (iL.trans iL : W ≤ V)) Q hQW f))
        exact (iB _).mpr ⟨O, B⟩
     exact wA ψ q (ihk (kernel ψ) (fun Q hQ ↦ (vJ ψ Q (hψ_iso Q (K ▸ hQ))).1) q hq)
      (zY (wl pt N) q (yc (fun p : Idx ↦ sK X p.1 (N p)) q M fun p ↦ I p.1 (N p) q hq))
      (ihk (cokernel ψ) (fun Q hQ ↦ (vJ ψ Q (hψ_iso Q (K ▸ hQ))).2) (q + 1) (by lia))
 refine (qm M n).mpr fun H q hq ↦ w (d + 1) H (fun Q hQ ↦ by simp at hQ) q hq
private lemma wq {A : Type u} [CommRing A] (P : ModuleCat.{u} A) [Projective P] :
 ∃ ι : Type u, Nonempty (Retract P (∐ fun _ : ι ↦ mO A A)) := by
 let π : (∐ fun _ : P ↦ mO A A) ⟶ P :=
  Sigma.desc fun p ↦ mH (LinearMap.toSpanSingleton A P p)
 have : Epi π := (mE π).mpr fun p ↦ ⟨Sigma.ι (fun _ : P ↦ mO A A) p (1 : A), by
  have h := cA (fun g ↦ g.hom (1 : A)) (sId (fun q : P ↦ mH (LinearMap.toSpanSingleton A P q)) p)
  exact h.trans (oSm A p)⟩
 exact ⟨P, ⟨{ i := pTh (𝟙 P) π
              r := π
              retract := pTc (𝟙 P) π }⟩⟩
private lemma v6 {A : Type u} [CommRing A]
 [IsNoetherianRing A] {d : ℕ} (p : ringKrullDim A ≤ (d : ℕ))
 (U : (Spec (cO A)).Opens) (M : (Spec (cO A)).Modules) :
 ∀ (k : ℕ) (K : ModuleCat.{u} A), HasProjectiveDimensionLE K k → ∀ (q : ℕ), d + k + 1 ≤ q →
  Subsingleton (Ext (zI U (tilde (R := cO A) K)) M q) := by
 let X := Spec (cO A); have : NoetherianSpace X := inferInstance
 have h : topologicalKrullDim X ≤ (d : ℕ) := by
  change topologicalKrullDim (PrimeSpectrum A) ≤ (d : ℕ); rwa [tKD]
 let TF : ModuleCat.{u} A ⥤ X.Modules :=
  tilde.functor (cO A) ⋙ z7 U
 have e : ∀ (P : ModuleCat.{u} A) [Projective P] (q : ℕ), d + 1 ≤ q →
  Subsingleton (Ext (TF.obj P) M q) := fun P _ q hq ↦ by
  obtain ⟨ι, ⟨hr⟩⟩ := wq P; let j : Retract (TF.obj P) (TF.obj (∐ fun _ : ι ↦ mO A A)) := hr.map TF
  let l : (∐ fun _ : ι ↦ tilde (R := cO A) (mO A A)) ≅
   tilde (R := cO A) (∐ fun _ : ι ↦ mO A A) :=
   (PreservesCoproduct.iso (tilde.functor (cO A)) (fun _ : ι ↦ mO A A)).symm
  let m : (∐ fun _ : ι ↦ zI U (zi X)) ≅
   TF.obj (∐ fun _ : ι ↦ mO A A) :=
   (Sigma.mapIso fun _ ↦ (z7 U).mapIso (tildeSelf (R := cO A)).symm).trans
    ((wX U _).trans ((z7 U).mapIso l))
  have n : Subsingleton (Ext (∐ fun _ : ι ↦ zI U (zi X)) M q) := yc _ q M fun _ ↦ ve X h U q hq M
  exact wO j (zY m q n)
 intro k; induction k with
 | zero =>
  intro K hK q hq; have : Projective K := pLh.mpr hK; exact e K q (by lia)
 | succ k ihk =>
  intro K hK q hq; let F0 : ModuleCat.{u} A := ∐ fun _ : K ↦ mO A A
  let gF : ∀ _ : K, mO A A ⟶ K :=
   fun x ↦ mH (LinearMap.toSpanSingleton A K x)
  let π : F0 ⟶ K := Sigma.desc gF
  have : Epi π := (mE π).mpr fun x ↦ ⟨Sigma.ι (fun _ : K ↦ mO A A) x (1 : A),
   (cH (sId gF x) (1 : A)).trans (oSm A x)⟩
  have : Projective F0 := inferInstance; let S := sMk (kI π) π (kC π)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel π }
  have o : HasProjectiveDimensionLE S.X₁ k :=
   (hS.hasProjectiveDimensionLT_X₃_iff k inferInstance).mp hK
  have i : (S.map (tilde.functor (cO A))).ShortExact := yZ A S hS
  have f : (S.map TF).ShortExact := wj U (S.map (tilde.functor (cO A))) i
  have h2 : Subsingleton (Ext (TF.obj F0) M q) := e F0 q (by lia)
  have h1 : Subsingleton (Ext (TF.obj S.X₁) M (q - 1)) := ihk S.X₁ o (q - 1) (by lia)
  cases q with
  | zero => lia
  | succ q₀ =>
   refine sI fun a b ↦ sZ.mp ?_
   have h0 : (Ext.mk₀ (S.map TF).g).comp (a - b) (zAd (q₀ + 1)) = 0 := h2.elim _ _
   obtain ⟨c, hc⟩ := cS3 f M (a - b) h0 (Nat.add_comm 1 q₀)
   rw [← hc, (h1 : Subsingleton (Ext (TF.obj S.X₁) M q₀)).elim c 0]
   exact f.extClass.comp_zero M q₀ (q₀ + 1) (Nat.add_comm 1 q₀)
private lemma v7 {A : Type u} [CommRing A] [IsRegularRing A] {d : ℕ} (a : ringKrullDim A ≤ (d : ℕ))
 (M : (Spec (cO A)).Modules) :
 HasInjectiveDimensionLE M (2 * d) := by
 let X := Spec (cO A); refine vF a M (2 * d) fun P N q hq ↦ ?_
 let sk := sK X P N; let NA : ModuleCat.{u} A := (moduleSpecΓFunctor (R := cO A)).obj sk
 have b : HasProjectiveDimensionLE NA d := (pDL NA d).mp (regularRing_projectiveDimension_le A a NA)
 have c := v6 a (qu P) M d NA b q (by lia)
 exact zY (vz P N) q c
private lemma yV {X : Scheme.{u}} (a : IsRegularScheme X)
 (U : X.Opens) (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)] :
 IsRegularRing Γ(X, U) := by
 refine isRegularRing_iff.mpr fun P _ ↦ ?_
 let pS : Spec Γ(X, U) := ⟨P, inferInstance⟩; let x : X := hU.fromSpec pS
 have : IsRegularLocalRing ((pSt X) x) := a x
 let e1 : (Spec Γ(X, U)).presheaf.stalk pS ≅ (pSt X) x :=
  (asIso (hU.fromSpec.stalkMap pS)).symm
 let e2 : Localization.AtPrime P ≃+* (pSt X) x :=
  ((Spec.stalkIso Γ(X, U) pS).symm.trans e1).commRingCatIsoToRingEquiv
 exact IsRegularLocalRing.of_ringEquiv e2.symm

/-- Explicit global injective dimension upper bound `2d` on regular Noetherian schemes: for every
regular Noetherian scheme `X` with `topologicalKrullDim X <= d`, every (not necessarily
quasi-coherent) `O_X`-module `M : X.Modules` has `injectiveDimension M <= 2 * d`. -/
theorem injectiveDimension_le_two_mul_krullDim (X : Scheme.{u}) [IsNoetherian X]
    (hreg : IsRegularScheme X) {d : ℕ} (hdim : topologicalKrullDim X ≤ (d : ℕ))
    (M : X.Modules) :
    injectiveDimension M ≤ ((2 * d : ℕ) : WithBot ℕ∞) := by
 classical
 rw [iDL]; let 𝒰 := X.affineCover.finiteSubcover
 have : Fintype 𝒰.I₀ := Fintype.ofFinite 𝒰.I₀; let eqv := Fintype.equivFin 𝒰.I₀
 let U : Fin (Fintype.card 𝒰.I₀) → X.Opens := fun k ↦ (𝒰.f (eqv.symm k)).opensRange
 have hcov : (⨆ k, U k) = ⊤ := by
  ext x
  refine ⟨fun _ ↦ trivial, fun _ ↦ mIs.mpr ?_⟩
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  exact ⟨eqv i, show 𝒰.f i y ∈ (𝒰.f (eqv.symm (eqv i))).opensRange from
   (eqv.symm_apply_apply i).symm ▸ ⟨y, rfl⟩⟩
 refine yS M (2 * d) U hcov fun k ↦ ?_
 have hUaff : IsAffineOpen (U k) := isAffineOpen_opensRange (𝒰.f (eqv.symm k))
 let A : CommRingCat.{u} := Γ(X, U k)
 have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U k, hUaff⟩
 have : IsRegularRing A := yV hreg (U k) hUaff; let eSpec : (U k).toScheme ≅ Spec A := hUaff.isoSpec
 have hAdim : ringKrullDim A ≤ (d : ℕ) := by
  rw [← tKD A]; change topologicalKrullDim (Spec A) ≤ (d : ℕ)
  rw [← IsHomeomorph.topologicalKrullDim_eq _ eSpec.hom.homeomorph.isHomeomorph]
  exact (topologicalKrullDim_subspace_le X (U k)).trans hdim
 exact yK eSpec.symm ((rN (U k).ι).obj M) (2 * d) (v7 hAdim _)

/-- **Solution to MathOverflow 112786** (asked by Olaf Schnuerer, following Hartshorne,
*Residues and Duality*, p. 136): on every regular Noetherian scheme `X` of finite Krull dimension,
every (not necessarily quasi-coherent) sheaf of `O_X`-modules `M : X.Modules` has finite injective
dimension in the abelian category `X.Modules` of all `O_X`-modules. -/
theorem mathoverflow_112786 :
    ∀ (X : Scheme.{u}) [IsNoetherian X],
      IsRegularScheme X → HasFiniteKrullDim X →
        ∀ (M : X.Modules), injectiveDimension M ≠ ⊤ := by
 intro X _ hreg hfin M; have hex : ∃ d : ℕ, topologicalKrullDim X ≤ (d : ℕ) := by
  cases hd : topologicalKrullDim X with
  | bot => exact ⟨0, bot_le⟩
  | coe e =>
   cases e with
   | top => exact absurd hd hfin
   | coe d => exact ⟨d, lRf⟩
 obtain ⟨d, hd⟩ := hex; have hle := injectiveDimension_le_two_mul_krullDim X hreg hd M
 intro htop; rw [htop] at hle
 exact absurd (WithBot.coe_le_coe.mp hle) (not_le_of_gt (ENat.natCast_lt_top (2 * d)))

/-! ## Section 5: Sharp Low-Dimensional Global Dimensions, Local `2d - 1` Bound, and `Spec Z` -/

private def zn {X : TopCat.{0}} (x : X) : AddCommGrpCat.{0} ⥤ zc X where
 obj B :=
  { obj :=
     { obj := fun V ↦ aO (PLift (x ∈ V.unop) → B)
       map := fun i ↦ aH
        { toFun := fun f h ↦ f ⟨i.unop.le h.down⟩
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl } }
    property := (uG _).mpr fun _ W sf hsf ↦ ⟨fun h ↦ let a := (mIs.mp h.down).choose
     sf a ⟨(mIs.mp h.down).choose_spec⟩, fun a ↦ fX fun ⟨ha⟩ ↦ by
      have hex := mIs.mp (show x ∈ iSup W from mIs.mpr ⟨a, ha⟩)
      exact cF (hsf hex.choose a) ⟨hex.choose_spec, ha⟩,
     fun u hu ↦ fX fun h ↦ cF (hu (mIs.mp h.down).choose) ⟨(mIs.mp h.down).choose_spec⟩⟩ }
 map φ :=
  { hom :=
     { app := fun _ ↦ aH
        { toFun := fun f h ↦ φ (f h), map_zero' := fX fun _ ↦ mZ φ.hom,
          map_add' := fun a b ↦ fX fun h ↦ mA φ.hom (a h) (b h) } } }
private instance jL {X : TopCat.{0}} (x : X) : (zn x).Additive where
 map_add := rfl
/-! ## Section 6: Finite Flat Resolutions of Arbitrary `O_X`-Modules -/

/-! ## Section 7: Homological Characterization of Regularity on Noetherian Schemes -/

end

end Mathoverflow112786

theorem OMA.solution : type_of% @OMA.S_mo_112786.main :=
  Mathoverflow112786.mathoverflow_112786
