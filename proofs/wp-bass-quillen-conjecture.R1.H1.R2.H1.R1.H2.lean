import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R2_H1_R1
import Mathlib

/-!
# Principality of height-one primes in a regular local domain

We use the localization argument of the Stacks Project, Tag 0AG0.
The first section reuses the accepted MathOverflow 112786 proof of the
Auslander–Buchsbaum–Serre theorem and Serre's localization theorem.
The parameter lemmas vl and vn are made visible for use below.

The new argument in BassLocal splits a finite free resolution after
localization using dimension shifting. Cancellation for a stably free
ideal follows from an ideal-valued alternating expansion. Descent only
needs divisibility by a prime element and termination of strict division.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86e060396365d0369f2846e55148dd8261e2030/proofs/mo-112786.lean (via LTS Wiki)
-- The section on the Auslander-Buchsbaum-Serre theorem and localization is reused below.
namespace Mathoverflow112786

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open IsLocalRing Opposite TopologicalSpace Topology
open scoped Pointwise

universe u

noncomputable section

open TopCat.Presheaf Category ShortComplex Opens OpenNhds
open PrimeSpectrum Scheme.Modules Function
/-! ## Section 1: Auslander-Buchsbaum-Serre Global Dimension Theorem -/

private abbrev sF {X : TopCat.{u}} (x : X) := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
private abbrev sF0 {X : TopCat.{0}} (x : X) := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x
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
private abbrev uI {C : Type*} [Category* C] {X Y : C} (f : X ⟶ Y) [Mono f] :=
  Subobject.underlyingIso f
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

lemma vl {R : Type u} [CommRing R]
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
lemma vn {R : Type u} [CommRing R] [IsLocalRing R]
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
private lemma vj {R : Type u} [CommRing R]
 [IsRegularLocalRing R] {d : ℕ} (a : ringKrullDim R ≤ (d : ℕ)) (M : ModuleCat.{u} R) :
 HasProjectiveDimensionLE M d := by
 refine HasProjectiveDimensionLT.mk fun i hi N e ↦ ?_
 have _ : HasInjectiveDimensionLE N d := q1 a N
 exact e.eq_zero_of_hasInjectiveDimensionLT (d + 1) hi

/-- Auslander-Buchsbaum-Serre injective dimension bound: over a regular local ring `R` of Krull
dimension at most `d`, every (not necessarily finitely generated) `R`-module has injective
dimension at most `d`. -/
theorem regularLocal_injectiveDimension_le (R : Type u) [CommRing R] [IsRegularLocalRing R]
    {d : ℕ} (hdim : ringKrullDim R ≤ (d : ℕ)) (N : ModuleCat.{u} R) :
    injectiveDimension N ≤ (d : ℕ) :=
  (injectiveDimension_le_iff N d).mpr (q1 hdim N)

/-- Auslander-Buchsbaum-Serre projective dimension bound: over a regular local ring `R` of Krull
dimension at most `d`, every (not necessarily finitely generated) `R`-module has projective
dimension at most `d`. -/
theorem regularLocal_projectiveDimension_le (R : Type u) [CommRing R] [IsRegularLocalRing R]
    {d : ℕ} (hdim : ringKrullDim R ≤ (d : ℕ)) (M : ModuleCat.{u} R) :
    projectiveDimension M ≤ (d : ℕ) :=
  (projectiveDimension_le_iff M d).mpr (vj hdim M)

private lemma vo : ∀ (d : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
 ringKrullDim R = (d : ℕ) →
 ∃ rs : List R, rs.length = d ∧ RingTheory.Sequence.IsRegular R rs ∧
  Ideal.ofList rs = maximalIdeal R
 | 0, R, _, _, hdim => by
  have hsf : (maximalIdeal R).spanFinrank = 0 := by
   have h := sR (R := R); rw [hdim] at h; exact_mod_cast h
  have hm : maximalIdeal R = ⊥ := yx hsf; refine ⟨[], rfl, ?_, ?_⟩
  · refine ⟨RingTheory.Sequence.IsWeaklyRegular.nil R R, ?_⟩
    rw [Ideal.ofList_nil, Submodule.bot_smul]; exact top_ne_bot
  · rw [Ideal.ofList_nil, hm]
 | d + 1, R, _, _, hdim => by
  have j : maximalIdeal R ≠ ⊥ := by
   intro hbot; have h := sR (R := R); rw [hdim, hbot, Submodule.spanFinrank_bot] at h
   exact Nat.succ_ne_zero d (by exact_mod_cast h.symm)
  obtain ⟨x, m, B⟩ := vn j; let _ : IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) := qp m
  obtain ⟨C, n, o⟩ := vl hdim m B; set I : Ideal R := Ideal.span ({x} : Set R)
  set R' := R ⧸ I; obtain ⟨rs', p, s, i⟩ := vo d R' n
  let rs : List R := rs'.map (fun q ↦ (iS q).choose); have b : rs.map (iK I) = rs' := by
   simp only [rs, List.map_map]; conv_rhs => rw [← List.map_id rs']
   refine List.map_congr_left fun q _ ↦ (iS q).choose_spec
  have c : Ideal.ofList (x :: rs) = maximalIdeal R := by
   let π : R →+* R' := iK I; have k : I ≤ maximalIdeal R := Ideal.span_le.mpr (sSI.mpr m)
   have g : maximalIdeal R' = Ideal.map π (maximalIdeal R) := by
    symm
    refine eq_maximalIdeal (Ideal.Quotient.maximal_of_isField _ ?_)
    let e : (R ⧸ maximalIdeal R) ≃+* (R' ⧸ Ideal.map π (maximalIdeal R)) :=
     (Ideal.quotEquivOfEq (sup_eq_right.mpr k).symm).trans
      (DoubleQuot.quotQuotEquivQuotSup I (maximalIdeal R)).symm
    exact e.symm.toMulEquiv.isField (Field.toIsField (ResidueField R))
   have f : Ideal.map π (Ideal.ofList rs) = maximalIdeal R' := by
    rw [← i]; change Ideal.map π (Ideal.span {r | r ∈ rs}) = Ideal.span {q | q ∈ rs'}
    rw [Ideal.map_span, ← b]
    congr 1
    ext q
    exact ⟨fun ⟨r, hr, hq⟩ ↦ hq ▸ List.mem_map_of_mem hr, fun hq ↦ List.mem_map.mp hq⟩
   apply lAs
   · rw [Ideal.ofList_cons, sup_le_iff]; refine ⟨k, ?_⟩
     intro r hr; have hπr : π r ∈ Ideal.map π (maximalIdeal R) := by
      rw [← g, ← f]; exact Ideal.mem_map_of_mem π hr
     rw [Ideal.mem_map_iff_of_surjective π iS] at hπr; obtain ⟨y, D, t⟩ := hπr
     have hdiff : r - y ∈ I := iQ.mp (by rw [sSB, t, sLf])
     rw [show r = y + (r - y) from (add_sub_cancel y r).symm]
     exact (maximalIdeal R).add_mem D (k hdiff)
   · intro r hr; have hπr : π r ∈ Ideal.map π (Ideal.ofList rs) := by
      rw [f, g]; exact Ideal.mem_map_of_mem π hr
     rw [Ideal.mem_map_iff_of_surjective π iS] at hπr; obtain ⟨y, z, t⟩ := hπr
     have hdiff : r - y ∈ I := iQ.mp (by rw [sSB, t, sLf])
     rw [Ideal.ofList_cons, show r = (r - y) + y from (sub_add_cancel r y).symm]
     exact Submodule.add_mem_sup hdiff z
  have l : RingTheory.Sequence.IsWeaklyRegular R (x :: rs) := by
   rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]; refine ⟨o, ?_⟩
   have v : I = x • (⊤ : Ideal R) := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
   let e : R' ≃ₗ[R] QuotSMulTop x R :=
    (Ideal.quotientEquivAlgOfEq R v).toLinearEquiv
   have E : RingTheory.Sequence.IsWeaklyRegular R' rs' := s.1
   have A : RingTheory.Sequence.IsWeaklyRegular R' (rs.map (algebraMap R R')) := by
    rwa [show (algebraMap R R' : R →+* R') = Ideal.Quotient.mk I from rfl, b]
   exact (e.isWeaklyRegular_congr rs).mp ((RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff
    (S := R') (R := R) (M := R') rs).mp A)
  refine ⟨x :: rs, by simp [rs, p], ⟨l, ?_⟩, c⟩
  intro htop; rw [c] at htop; apply (maximalIdeal.isMaximal R).ne_top
  rw [eq_top_iff]; intro r _
  have w : r ∈ maximalIdeal R • (⊤ : Submodule R R) := htop ▸ Submodule.mem_top
  exact Submodule.smul_le.mpr (fun a ha _ _ ↦ Ideal.mul_mem_right _ _ ha) w

/-- Over a regular local ring `R` of Krull dimension `d`, the projective dimension of the residue
field `ResidueField R` is equal to `d`. -/
theorem regularLocal_residueField_projectiveDimension_eq (R : Type u) [CommRing R]
    [IsRegularLocalRing R] {d : ℕ} (hdim : ringKrullDim R = (d : ℕ)) :
    projectiveDimension (ModuleCat.of R (ResidueField R)) = (d : ℕ) := by
 obtain ⟨rs, hlen, hreg, hspan⟩ := vo d R hdim
 have h1 := ModuleCat.projectiveDimension_quotient_eq_length.{u, u} rs hreg
 let e : Shrink.{u} (R ⧸ Ideal.ofList rs) ≃ₗ[R] ResidueField R :=
  (Shrink.linearEquiv R (R ⧸ Ideal.ofList rs)).trans
   (Ideal.quotientEquivAlgOfEq R hspan).toLinearEquiv
 rw [← projectiveDimension_eq_of_iso e.toModuleIso, h1, hlen]

private lemma vf {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (n : ℕ)
 (O : ∀ i : ℕ, n ≤ i → Subsingleton (Ext (mO R (ResidueField R)) (mO R (ResidueField R)) i)) :
 ∀ (L : Type u) [AddCommGroup L] [Module R L] [Module.Finite R L] (i : ℕ), n ≤ i →
  Subsingleton (Ext (mO R (ResidueField R)) (mO R L) i) := by
 set k := mO R (ResidueField R)
 have T : ∀ (I : Ideal R),
  ∀ i : ℕ, n ≤ i → Subsingleton (Ext k (mO R (R ⧸ I)) i) := by
  intro I
  refine WellFounded.induction
   (C := fun J : Ideal R ↦ ∀ i : ℕ, n ≤ i → Subsingleton (Ext k (mO R (R ⧸ J)) i))
   (inferInstance : WellFoundedGT (Ideal R)).wf I fun J ih ↦ ?_
  by_cases t : J = ⊤
  · intro i _; subst t
    have hz : IsZero (mO R (R ⧸ (⊤ : Ideal R))) :=
     (ModuleCat.isZero_iff_subsingleton (M := mO R (R ⧸ (⊤ : Ideal R)))).mpr inferInstance
    refine sI fun a b ↦ ?_
    have h0 : ∀ e : Ext k (mO R (R ⧸ (⊤ : Ideal R))) i, e = 0 := by
     intro e; rw [← e.comp_mk₀_id, hz.eq_of_src (𝟙 _) 0, eMz, eCz]
    rw [h0 a, h0 b]
  · by_cases hP : J.IsPrime
    · by_cases X : J = maximalIdeal R
      · intro i hi; subst X; exact O i hi
      · have Y : J < maximalIdeal R := lNe (le_maximalIdeal t) X
        obtain ⟨y, hA, hd⟩ := SetLike.exists_of_lt Y; have U : IsSMulRegular (R ⧸ J) y := by
         intro a b hab; obtain ⟨ra, rfl⟩ := iS a
         obtain ⟨rb, rfl⟩ := iS b; have F : iK J (y * (ra - rb)) = 0 := by
          rw [mul_sub, sSB]; exact sZ.mpr hab
         rw [iQ] at F; exact sZ.mp (iQ.mpr ((hP.mem_or_mem F).resolve_left hd))
        let Q := mO R (R ⧸ J); let S := Q.smulShortComplex y
        have hS : S.ShortExact := U.smulShortComplex_shortExact
        let J' : Ideal R := J ⊔ Ideal.span ({y} : Set R)
        have Z : J < J' := lNe le_sup_left (fun heq ↦ hd (heq.symm ▸ iMr (iSp rfl)))
        let eQ : QuotSMulTop y (R ⧸ J) ≃ₗ[R] (R ⧸ J') :=
         { toFun := Submodule.liftQ (y • (⊤ : Submodule R (R ⧸ J)))
            (Submodule.mapQ J J' LinearMap.id le_sup_left)
            (by
             rintro _ ⟨q, _, rfl⟩; obtain ⟨r, rfl⟩ := iS q
             change Ideal.Quotient.mk J' (y * r) = 0; rw [iQ]
             exact Ideal.mul_mem_right r J' (iMr (iSp rfl)))
           map_add' := mA _
           map_smul' := sMS _
           invFun := Submodule.liftQ J'
            ((Submodule.mkQ (y • (⊤ : Submodule R (R ⧸ J)))).comp (Submodule.mkQ J))
            (by
             intro r hr
             rw [mKr, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, qZ]
             rcases sMs.mp hr with ⟨a, ha, b, hb, rfl⟩; obtain ⟨c, rfl⟩ := iMp.mp hb
             refine ⟨Submodule.mkQ J c, trivial, ?_⟩
             have he : Submodule.mkQ J a = 0 := (qZ J).mpr ha
             change Submodule.mkQ J (y * c) = Submodule.mkQ J (a + c * y)
             rw [mA, he, zAd, mul_comm])
           left_inv := fun q ↦ by
            obtain ⟨q₀, rfl⟩ := qS _ q; obtain ⟨r, rfl⟩ := iS q₀; rfl
           right_inv := fun q ↦ by
            obtain ⟨r, rfl⟩ := iS q; rfl }
        have h4 : ∀ i : ℕ, n ≤ i → Subsingleton (Ext k S.X₃ i) := by
         intro i hi; have _ : Subsingleton (Ext k (mO R (R ⧸ J')) i) := ih J' Z i hi
         let l : S.X₃ ⟶ mO R (R ⧸ J') := eQ.toModuleIso.hom
         let A : mO R (R ⧸ J') ⟶ S.X₃ := eQ.toModuleIso.inv
         have G : l ≫ A = 𝟙 S.X₃ := eQ.toModuleIso.hom_inv_id; refine sI fun a b ↦ ?_
         have heq : a.comp (Ext.mk₀ l) (aZr i) = b.comp (Ext.mk₀ l) (aZr i) := sEl _ _
         have ha : a = (a.comp (Ext.mk₀ l) (aZr i)).comp
          (Ext.mk₀ A) (aZr i) := by
          rw [cA3, mKM, G, eCm]
         have hb : b = (b.comp (Ext.mk₀ l) (aZr i)).comp
          (Ext.mk₀ A) (aZr i) := by
          rw [cA3, mKM, G, eCm]
         rw [ha, hb, heq]
        have w : y • (𝟙 k) = 0 := by
         ext q
         obtain ⟨r, rfl⟩ := iS q; change Ideal.Quotient.mk (maximalIdeal R) (y * r) = 0
         rw [iQ]; exact Ideal.mul_mem_right r _ hA
        have o : ∀ {m : ℕ} (e : Ext k Q m), e.comp (Ext.mk₀ S.f) (aZr m) = 0 := by
         intro m e; change e.comp (Ext.mk₀ (y • 𝟙 Q)) (aZr m) = 0
         rw [Ext.mk₀_smul, Ext.comp_smul, eCm, ← e.mk₀_id_comp,
          ← Ext.smul_comp, ← Ext.mk₀_smul, w, eMz, eZr]
        intro i hi; refine sI fun a b ↦ ?_
        rw [← sZ]; have v : (a - b).comp (Ext.mk₀ S.f) (aZr i) = 0 := o (a - b); cases i with
        | zero =>
         have _ : Mono S.f := hS.mono_f; apply Ext.postcomp_mk₀_injective_of_mono k S.f
         change (a - b).comp (Ext.mk₀ S.f) (aZr 0) = (0 : Ext k Q 0).comp (Ext.mk₀ S.f) (aZr 0)
         rw [v, eZr]
        | succ j =>
         by_cases hh : n ≤ j
         · obtain ⟨c, hc⟩ := vS1 k hS (a - b) v rfl; have hj : c = 0 := (h4 j hh).elim _ _
           have hk : c.comp hS.extClass rfl = 0 := by rw [hj, eZr]
           exact hc.symm.trans hk
         · have B : (a - b).comp (Ext.mk₀ S.g) (aZr (j + 1)) = 0 := (h4 (j + 1) hi).elim _ _
           obtain ⟨c, hc⟩ := vS2 k hS (a - b) B; rw [← hc]; exact o c
    · have hne : Nontrivial (R ⧸ J) := iNt.mpr t
      obtain ⟨P, D⟩ := associatedPrimes.nonempty R (R ⧸ J); have p : P.IsPrime := D.isPrime
      obtain ⟨q, d⟩ := (isAssociatedPrime_iff.mp D).2; have hl : J ≤ P := by
       intro r hr; rw [d, Submodule.mem_colon_singleton, sMb]
       obtain ⟨s, rfl⟩ := iS q; exact iQ.mpr (Ideal.mul_mem_right s J hr)
      have V : J < P := lNe hl (fun heq ↦ hP (heq ▸ p)); obtain ⟨s, rfl⟩ := iS q
      have hm : s ∉ J := by
       intro hs; have hn : (iK J s : R ⧸ J) = 0 := iQ.mpr hs; have h5 : P = ⊤ := by
        rw [d, hn, eq_top_iff]; intro r _
        rw [Submodule.mem_colon_singleton, sMz]; exact Submodule.zero_mem _
       exact p.ne_top h5
      let J' : Ideal R := J ⊔ Ideal.span ({s} : Set R)
      have E : J < J' := lNe le_sup_left (fun heq ↦ hm (heq.symm ▸ iMr (iSp rfl)))
      let ι : (R ⧸ P) →ₗ[R] (R ⧸ J) := Submodule.liftQ P
       (LinearMap.toSpanSingleton R (R ⧸ J) (iK J s))
       (fun r hr ↦ by
        rw [d, Submodule.mem_colon_singleton, sMb] at hr; exact hr)
      let π : (R ⧸ J) →ₗ[R] (R ⧸ J') := Submodule.mapQ J J' LinearMap.id le_sup_left
      let S : ShortComplex (ModuleCat.{u} R) :=
       sMk (mH ι) (mH π) (by
        apply mX
        refine lEx fun u ↦ ?_
        obtain ⟨r, rfl⟩ := iS u; change Ideal.Quotient.mk J' (r * s) = 0
        rw [iQ]; exact Ideal.mul_mem_left J' r (iMr (iSp rfl)))
      have hS : S.ShortExact :=
       { exact := by
          rw [mEx]; intro u hu; obtain ⟨r, rfl⟩ := iS u; change Ideal.Quotient.mk J' r = 0 at hu
          rw [iQ] at hu; rcases sMs.mp hu with ⟨a, ha, b, hb, rfl⟩
          obtain ⟨c, rfl⟩ := iMp.mp hb; refine ⟨iK P c, ?_⟩
          change Ideal.Quotient.mk J (c * s) = Ideal.Quotient.mk J (a + c * s)
          rw [mA, iQ.mpr ha, zAd]
         mono_f := by
          rw [mM]; intro u1 u2 hu; obtain ⟨r1, rfl⟩ := iS u1; obtain ⟨r2, rfl⟩ := iS u2
          have ho : (r1 - r2) • (iK J s : R ⧸ J) = 0 := by
           rw [sub_smul]; exact sZ.mpr hu
          refine sZ.mp (iQ.mpr ?_)
          rw [d, Submodule.mem_colon_singleton, sMb]; exact ho
         epi_g := by
          rw [mE]; intro u; obtain ⟨r, rfl⟩ := iS u; exact ⟨iK J r, rfl⟩ }
      intro i hi; have h1 : Subsingleton (Ext k S.X₁ i) := ih P V i hi
      have h3 : Subsingleton (Ext k S.X₃ i) := ih J' E i hi; refine sI fun a b ↦ ?_
      rw [← sZ]; have hp : (a - b).comp (Ext.mk₀ S.g) (aZr i) = 0 := h3.elim _ _
      obtain ⟨c, hc⟩ := vS2 k hS (a - b) hp; rw [← hc, h1.elim c 0, eZr]
 intro L _ _ hfin
 have h6 : ∀ (N : Submodule R L) (i : ℕ), n ≤ i →
  Subsingleton (Ext k (mO R N) i) := by
  intro N; obtain ⟨m, f, hf⟩ : ∃ (m : ℕ) (f : Fin m → L), Submodule.span R (Set.range f) = N := by
   have _ : Module.Finite R N := Module.IsNoetherian.finite R N
   obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := N)
   refine ⟨m, fun j ↦ (g j : L), ?_⟩
   apply lAs
   · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (g j).2
   · intro x hx; have hq : (⟨x, hx⟩ : N) ∈ Submodule.span R (Set.range g) := by rw [hg]; trivial
     have H := Submodule.mem_map_of_mem (f := N.subtype) hq; rw [Submodule.map_span] at H
     have h7 : N.subtype '' Set.range g = Set.range (fun j ↦ (g j : L)) := by
      ext y
      exact ⟨fun ⟨_, ⟨j, rfl⟩, hy⟩ ↦ ⟨j, hy⟩, fun ⟨j, hy⟩ ↦ ⟨g j, ⟨j, rfl⟩, hy⟩⟩
     rwa [h7] at H
  induction m generalizing N with
  | zero =>
   intro i _; let W : N = ⊥ := by rw [← hf, Matrix.range_empty, Submodule.span_empty]
   have hz : IsZero (mO R N) := by
    rw [ModuleCat.isZero_iff_subsingleton]; rw [W]; infer_instance
   refine sI fun a b ↦ ?_
   have h0 : ∀ e : Ext k (mO R N) i, e = 0 := by
    intro e; rw [← e.comp_mk₀_id, hz.eq_of_src (𝟙 _) 0, eMz, eCz]
   rw [h0 a, h0 b]
  | succ m ihm =>
   let N0 : Submodule R L := Submodule.span R (Set.range (fun j : Fin m ↦ f j.castSucc))
   have h8 : N0 ≤ N := by
    rw [← hf]; exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩)
   let x : L := f (Fin.last m); have h9 : x ∈ N := by rw [← hf]; exact sSp ⟨Fin.last m, rfl⟩
   let I : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R L x) N0
   let ι : N0 →ₗ[R] N := Submodule.inclusion h8
   let π₀ : N →ₗ[R] (L ⧸ N0) := (Submodule.mkQ N0).comp N.subtype
   have hπ_surj : ∀ y ∈ N, ∃ r : R, Submodule.mkQ N0 y = r • Submodule.mkQ N0 x := by
    intro y hy; rw [← hf] at hy
    refine Submodule.span_induction ?_ ⟨0, by simp⟩
     (fun a b _ _ ⟨ra, hra⟩ ⟨rb, hrb⟩ ↦ ⟨ra + rb, by rw [mA, hra, hrb, add_smul]⟩)
     (fun r a _ ⟨ra, hra⟩ ↦ ⟨r * ra, by rw [sMS, hra, mSm]⟩) hy
    rintro _ ⟨j, rfl⟩; refine Fin.lastCases ⟨1, by simp [x]⟩ (fun j0 ↦ ⟨0, ?_⟩) j
    rw [zero_smul, Submodule.mkQ_apply, qZ]; exact sSp ⟨j0, rfl⟩
   let ψ : (R ⧸ I) →ₗ[R] (L ⧸ N0) := Submodule.liftQ I
    (LinearMap.toSpanSingleton R (L ⧸ N0) (Submodule.mkQ N0 x))
    (by
     intro r hr; rw [mKr, LinearMap.toSpanSingleton_apply, ← sMS, Submodule.mkQ_apply, qZ]
     exact hr)
   have hψ_inj : Function.Injective ψ := by
    intro u1 u2 hu; obtain ⟨r1, rfl⟩ := iS u1
    obtain ⟨r2, rfl⟩ := iS u2; have ht : ψ (iK I (r1 - r2)) = 0 := by
     rw [sSB, sSB, hu, sLf]
    have K : Submodule.mkQ N0 ((r1 - r2) • x) = 0 := by
     rw [sMS]; exact ht
    rw [Submodule.mkQ_apply, (qZ N0)] at K; exact sZ.mp (iQ.mpr K)
   let π : N →ₗ[R] (R ⧸ I) :=
    { toFun := fun z ↦ iK I (hπ_surj z.1 z.2).choose
      map_add' := fun z₁ z₂ ↦ hψ_inj (by
       have h1 : Submodule.mkQ N0 z₁.1 = ψ (iK I (hπ_surj z₁.1 z₁.2).choose) :=
        (hπ_surj z₁.1 z₁.2).choose_spec
       have h2 : Submodule.mkQ N0 z₂.1 = ψ (iK I (hπ_surj z₂.1 z₂.2).choose) :=
        (hπ_surj z₂.1 z₂.2).choose_spec
       have hv : Submodule.mkQ N0 (z₁ + z₂).1 = ψ (iK I (hπ_surj (z₁ + z₂).1 (z₁ + z₂).2).choose) :=
        (hπ_surj (z₁ + z₂).1 (z₁ + z₂).2).choose_spec
       rw [mA]
       exact hv.symm.trans ((mA (Submodule.mkQ N0) z₁.1 z₂.1).trans (congrArg₂ (· + ·) h1 h2)))
      map_smul' := fun r z ↦ hψ_inj (by
       have h1 : Submodule.mkQ N0 z.1 = ψ (iK I (hπ_surj z.1 z.2).choose) :=
        (hπ_surj z.1 z.2).choose_spec
       have hw : Submodule.mkQ N0 (r • z).1 = ψ (iK I (hπ_surj (r • z).1 (r • z).2).choose) :=
        (hπ_surj (r • z).1 (r • z).2).choose_spec
       change ψ (Ideal.Quotient.mk I (hπ_surj (r • z).1 (r • z).2).choose) =
        ψ (r • Ideal.Quotient.mk I (hπ_surj z.1 z.2).choose)
       rw [sMS]; exact hw.symm.trans ((sMS (Submodule.mkQ N0) r z.1).trans (cA (r • ·) h1))) }
   have hψπ : ∀ z : N, ψ (π z) = Submodule.mkQ N0 z.1 :=
    fun z ↦ ((hπ_surj z.1 z.2).choose_spec).symm
   let S : ShortComplex (ModuleCat.{u} R) :=
    sMk (mH ι) (mH π) (by
     ext z
     apply hψ_inj
     change ψ (π (ι z)) = ψ 0; rw [mZ, hψπ, Submodule.mkQ_apply, (qZ N0)]; exact z.2)
   have hS : S.ShortExact :=
    { exact := by
       rw [mEx]; intro z hz
       have hπz : π z = 0 := hz; have h0 : Submodule.mkQ N0 z.1 = 0 := by rw [← hψπ z, hπz, mZ]
       exact ⟨⟨z.1, (qZ N0).mp h0⟩, rfl⟩
      mono_f := (mM _).mpr (Submodule.inclusion_injective h8)
      epi_g := by
       rw [mE]; intro u; obtain ⟨r, rfl⟩ := iS u; refine ⟨⟨r • x, N.smul_mem r h9⟩, hψ_inj ?_⟩
       change ψ (π ⟨r • x, N.smul_mem r h9⟩) = r • Submodule.mkQ N0 x; rw [hψπ]
       exact sMS (Submodule.mkQ N0) r x }
   intro i hi; have h1 : Subsingleton (Ext k S.X₁ i) := ihm N0 _ rfl i hi
   have h3 : Subsingleton (Ext k S.X₃ i) := T I i hi; refine sI fun a b ↦ ?_
   rw [← sZ]; obtain ⟨c, hc⟩ := vS2 k hS (a - b) (h3.elim _ _); rw [← hc, h1.elim c 0, eZr]
 intro i hi; have _ : Subsingleton (Ext k (mO R (⊤ : Submodule R L)) i) := h6 ⊤ i hi
 let e : (⊤ : Submodule R L) ≃ₗ[R] L := Submodule.topEquiv; refine sI fun a b ↦ ?_
 have heq : a.comp (Ext.mk₀ e.symm.toModuleIso.hom) (aZr i) =
  b.comp (Ext.mk₀ e.symm.toModuleIso.hom) (aZr i) := sEl _ _
 have ha : a = (a.comp (Ext.mk₀ e.symm.toModuleIso.hom) (aZr i)).comp
  (Ext.mk₀ e.symm.toModuleIso.inv) (aZr i) := by
  rw [cA3, mKM, iHi, eCm]
 have hb : b = (b.comp (Ext.mk₀ e.symm.toModuleIso.hom) (aZr i)).comp
  (Ext.mk₀ e.symm.toModuleIso.inv) (aZr i) := by
  rw [cA3, mKM, iHi, eCm]
 rw [ha, hb, heq]

/-- Over a regular local ring `R` of Krull dimension `d`, the injective dimension of the residue
field `ResidueField R` is equal to `d`. -/
theorem regularLocal_residueField_injectiveDimension_eq (R : Type u) [CommRing R]
    [IsRegularLocalRing R] {d : ℕ} (hdim : ringKrullDim R = (d : ℕ)) :
    injectiveDimension (ModuleCat.of R (ResidueField R)) = (d : ℕ) := by
 apply lAs
 · exact regularLocal_injectiveDimension_le R hdim.le _
 · rw [injectiveDimension_ge_iff]; intro hlt
   have hproj_lt : HasProjectiveDimensionLT (mO R (ResidueField R)) d := by
    refine ModuleCat.hasProjectiveDimensionLT_of_forall_finite _ d fun L _ ↦ ?_
    exact vf d (fun i hi ↦ HasInjectiveDimensionLT.subsingleton
     (mO R (ResidueField R)) d i hi _) L d lRf
   have hlt' : projectiveDimension (mO R (ResidueField R)) < (d : ℕ) :=
    projectiveDimension_lt_iff.mpr hproj_lt
   rw [regularLocal_residueField_projectiveDimension_eq R hdim] at hlt'; exact lt_irrefl _ hlt'

private lemma vd {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {a : R} (ha : a ≠ 0)
 (A : ∀ r ∈ maximalIdeal R, r * a = 0) :
 ∀ (q : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
  projectiveDimension (mO R M) ≠ ((q + 1 : ℕ) : WithBot ℕ∞)
 | q, M, _, _, _ => by
  intro hpd; set m := maximalIdeal R
  set k := ResidueField R; let Q := M ⧸ (m • (⊤ : Submodule R M))
  let _ : Module k Q := y4 m Q (by
   intro r hr z; obtain ⟨y, rfl⟩ := qS _ z; exact (qZ _).mpr (Submodule.smul_mem_smul hr trivial))
  have _ : IsScalarTower R k Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : Module.Finite R Q := mSl (Submodule.mkQ (m • (⊤ : Submodule R M)))
   (Submodule.mkQ_surjective _)
  have _ : Module.Finite k Q := Module.Finite.of_restrictScalars_finite R k Q
  let s := Module.Free.ChooseBasisIndex k Q; let bs := Module.Free.chooseBasis k Q
  have _ : Finite s := Module.Finite.finite_basis bs; let _ : Fintype s := Fintype.ofFinite s
  let r := Fintype.card s; let b : Module.Basis (Fin r) k Q := bs.reindex (Fintype.equivFin s)
  let g : Fin r → M := fun i ↦ (qS _ (b i)).choose
  have hg : ∀ i, (Submodule.Quotient.mk (g i) : Q) = b i := fun i ↦ (qS _ (b i)).choose_spec
  let f : (Fin r → R) →ₗ[R] M := Fintype.linearCombination R g; have hf_surj : Surjective f := by
   rw [← LinearMap.range_eq_top]; refine tUq ?_
   have J : (⊤ : Submodule R M) ≤ LinearMap.range f ⊔ m • (⊤ : Submodule R M) := by
    intro y _; let qy : Q := Submodule.Quotient.mk y
    let c : Fin r → R := fun i ↦ (iS (b.repr qy i)).choose
    have hc : ∀ i, iK m (c i) = b.repr qy i := fun i ↦ (iS (b.repr qy i)).choose_spec
    have B : (Submodule.Quotient.mk (f c) : Q) = qy := by
     change Submodule.mkQ (m • (⊤ : Submodule R M)) (∑ i, c i • g i) = qy; rw [sSM]
     have hsum : (∑ i : Fin r, (Submodule.mkQ (m • (⊤ : Submodule R M)) (c i • g i) : Q)) =
      ∑ i : Fin r, b.repr qy i • b i := by
      refine fCg rfl fun i _ ↦ ?_
      rw [sMS, ← hc i]; exact cA (c i • ·) (hg i)
     rw [hsum, b.sum_repr]
    rw [show y = f c + (y - f c) from (add_sub_cancel (f c) y).symm]
    exact Submodule.add_mem_sup ⟨c, rfl⟩ ((Submodule.Quotient.eq _).mp B.symm)
   exact Submodule.le_of_le_smul_of_le_jacobson_bot
    (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson ⊥) J
  have h : ∀ u : LinearMap.ker f, ∀ i : Fin r, u.1 i ∈ m := by
   intro u i; have h0 : (Submodule.mkQ (m • (⊤ : Submodule R M)) (f u.1) : Q) = 0 := by
    rw [u.2, mZ]
   change Submodule.mkQ (m • (⊤ : Submodule R M)) (∑ j, u.1 j • g j) = 0 at h0; rw [sSM] at h0
   have hsum : (∑ j : Fin r, (iK m (u.1 j) : k) • b j) = 0 := by
    rw [← h0]; refine fCg rfl fun j _ ↦ ?_
    rw [sMS]; exact (cA (u.1 j • ·) (hg j)).symm
   have hrepr : (b.repr (∑ j : Fin r, (iK m (u.1 j) : k) • b j)) i = 0 := by
    rw [hsum, mZ, Finsupp.coe_zero, Pi.zero_apply]
   rw [sSM, Finsupp.finsetSum_apply] at hrepr
   have x : ∀ j : Fin r, (b.repr ((iK m (u.1 j) : k) • b j)) i =
    if j = i then (iK m (u.1 j) : k) else 0 := by
    intro j; let qj : k := iK m (u.1 j); change (b.repr (qj • b j)) i = if j = i then qj else 0
    rw [b.repr.map_smul, b.repr_self, Finsupp.smul_single, sEm, mOn, Finsupp.single_apply]
   have l : (∑ j : Fin r,
    if j = i then (iK m (u.1 j) : k) else 0) = 0 :=
    (fCg rfl fun j _ ↦ (x j).symm).trans hrepr
   rw [Finset.sum_ite_eq' Finset.univ i (fun j ↦ (Ideal.Quotient.mk m (u.1 j) : k)),
    if_pos (Finset.mem_univ i)] at l
   exact iQ.mp l
  have hS : f.shortComplexKer.ShortExact := sCK hf_surj
  have d : Projective (mO R (Fin r → R)) := (pPr (P := mO R (Fin r → R))).mp inferInstance
  cases q with
  | zero =>
   have C : HasProjectiveDimensionLE (mO R M) 1 := (pDL _ 1).mp hpd.le
   have K : HasProjectiveDimensionLE (mO R (LinearMap.ker f)) 0 := by
    simp only [HasProjectiveDimensionLE] at C ⊢; exact (hS.hasProjectiveDimensionLT_X₃_iff 0 d).mp C
   have I : Module.Projective R (LinearMap.ker f) := by
    rw [pPr, pLh]; exact K
   have _ : Module.Free R (LinearMap.ker f) := Module.free_of_flat_of_isLocalRing
   have o : Nontrivial (LinearMap.ker f) := by
    by_contra D
    rw [not_nontrivial_iff_subsingleton] at D; have n : Function.Injective f := by
     rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro p hp
     have L : (⟨p, hp⟩ : LinearMap.ker f) = 0 := sEl _ _; exact cA Subtype.val L
    let e : (Fin r → R) ≃ₗ[R] M := LinearEquiv.ofBijective f ⟨n, hf_surj⟩
    have t : projectiveDimension (mO R M) ≤ (0 : ℕ) := by
     rw [pDL, HasProjectiveDimensionLE, zAd, ← pLh, ← pPr]; exact Module.Projective.of_equiv e
    rw [hpd] at t; exact absurd (show (1 : ℕ) ≤ 0 by exact_mod_cast t) (by lia)
   let bK := Module.Free.chooseBasis R (LinearMap.ker f)
   have _ : Nonempty (Module.Free.ChooseBasisIndex R (LinearMap.ker f)) := bK.index_nonempty
   let i0 : Module.Free.ChooseBasisIndex R (LinearMap.ker f) := Classical.arbitrary _
   have E : a • bK i0 ≠ 0 := by
    intro h0; have hrepr := cA (fun v ↦ bK.repr v i0) h0
    simp only [_root_.map_smul, map_zero, Module.Basis.repr_self, Finsupp.smul_single,
     smul_eq_mul, mul_one, Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at hrepr
    exact ha hrepr
   apply E
   ext j
   change a * (bK i0).1 j = 0; rw [mul_comm]; exact A _ (h (bK i0) j)
  | succ q' =>
   have F : projectiveDimension (mO R (LinearMap.ker f)) =
    ((q' + 1 : ℕ) : WithBot ℕ∞) := by
    apply lAs
    · rw [pDL]; have G : HasProjectiveDimensionLE (mO R M) (q' + 2) := (pDL _ (q' + 2)).mp hpd.le
      exact (hS.hasProjectiveDimensionLT_X₃_iff (q' + 1) d).mp G
    · rw [projectiveDimension_ge_iff]; intro hKlt
      have H : HasProjectiveDimensionLT (mO R M) (q' + 2) :=
       (hS.hasProjectiveDimensionLT_X₃_iff q' d).mpr hKlt
      have w : projectiveDimension (mO R M) < ((q' + 2 : ℕ) : WithBot ℕ∞) :=
       projectiveDimension_lt_iff.mpr H
      rw [hpd] at w; exact lt_irrefl _ w
   exact vd ha A q' (LinearMap.ker f) F
private lemma wB {R : Type u} [CommRing R] [IsLocalRing R]
 {x : R} (d : x ∈ maximalIdeal R) (t : x ∉ maximalIdeal R ^ 2)
 (o : IsSMulRegular R x) :
 letI : IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) := qp d
 Nonempty (Retract (mO (R ⧸ Ideal.span ({x} : Set R)) (ResidueField (R ⧸ Ideal.span ({x} : Set R))))
  (mO (R ⧸ Ideal.span ({x} : Set R)) (zA R x (maximalIdeal R)))) := by
 let _ : IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) := qp d; set m := maximalIdeal R
 set I := Ideal.span ({x} : Set R); set R' := R ⧸ I
 set k := ResidueField R; have p : I ≤ m := Ideal.span_le.mpr (sSI.mpr d)
 let πR : R →+* R' := iK I; have f : maximalIdeal R' = Ideal.map πR m := by
  symm
  refine eq_maximalIdeal (Ideal.Quotient.maximal_of_isField _ ?_)
  let e : (R ⧸ m) ≃+* (R' ⧸ Ideal.map πR m) :=
   (Ideal.quotEquivOfEq (sup_eq_right.mpr p).symm).trans (DoubleQuot.quotQuotEquivQuotSup I m).symm
  exact e.symm.toMulEquiv.isField (Field.toIsField k)
 let _ : Module R' k := y4 I k (by
  intro r hr q; obtain ⟨c, rfl⟩ := iMp.mp hr
  obtain ⟨s, rfl⟩ := iS q; exact iQ.mpr (Ideal.mul_mem_right s m (Ideal.mul_mem_left m c d)))
 have _ : IsScalarTower R R' k := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
 let l : R' →ₗ[R'] k :=
  { toFun := Submodule.liftQ I (Submodule.mkQ m) (by
     intro r hr; exact (qZ m).mpr (p hr))
    map_add' := mA _
    map_smul' := fun r' s' ↦ by
     obtain ⟨r, rfl⟩ := iS r'; obtain ⟨s, rfl⟩ := iS s'; rfl }
 let ek : ResidueField R' ≃ₗ[R'] k :=
  { toFun := Submodule.liftQ (maximalIdeal R') l (by
     intro r' hr'; rw [f] at hr'
     obtain ⟨r, n, rfl⟩ := (Ideal.mem_map_iff_of_surjective πR iS).mp hr'; exact (qZ m).mpr n)
    map_add' := mA _
    map_smul' := sMS _
    invFun := fun q ↦ iK (maximalIdeal R') (πR (iS q).choose)
    left_inv := fun q' ↦ by
     obtain ⟨r', rfl⟩ := iS q'; obtain ⟨r, rfl⟩ := iS r'
     refine (Submodule.Quotient.eq (maximalIdeal R')).mpr (f.ge ?_)
     refine Ideal.mem_map_of_mem πR ?_
     have w : iK m (iS (iK m r)).choose = iK m r := (iS (iK m r)).choose_spec; rw [← iQ, sSB]
     exact sZ.mpr w
    right_inv := fun q ↦ (iS q).choose_spec }
 let z : m →ₗ[R] zA R x m := Submodule.mkQ (x • (⊤ : Submodule R m))
 let ι₀ : R →ₗ[R] zA R x m :=
  { toFun := fun r ↦ z ⟨r * x, Ideal.mul_mem_left m r d⟩
    map_add' := fun r1 r2 ↦ by
     rw [← mA]
     congr 1; ext; exact add_mul r1 r2 x
    map_smul' := fun r s ↦ by
     rw [← sMS]
     congr 1; ext; exact mul_assoc r s x }
 let ιk : k →ₗ[R'] zA R x m :=
  { toFun := Submodule.liftQ m ι₀ (by
     intro r n; exact (qZ (x • (⊤ : Submodule R m))).mpr ⟨⟨r, n⟩, trivial, sE (mul_comm x r)⟩)
    map_add' := mA _
    map_smul' := fun r' q ↦ by
     obtain ⟨r, rfl⟩ := iS r'; obtain ⟨s, rfl⟩ := iS q; exact ι₀.map_smul r s }
 let v : CotangentSpace R := Ideal.toCotangent m ⟨x, d⟩
 have hv : v ≠ 0 := fun hv0 ↦ t ((Ideal.toCotangent_eq_zero m ⟨x, d⟩).mp hv0)
 have _ : IsSMulRegular m x := fun a b hab ↦ sE (o (cA Subtype.val hab))
 obtain ⟨φ, hφv⟩ : ∃ φ : CotangentSpace R →ₗ[k] k, φ v = 1 := by
  let Sv : Submodule k (CotangentSpace R) := Submodule.span k ({v} : Set (CotangentSpace R))
  obtain ⟨W, hW⟩ := Sv.exists_isCompl; let pr : CotangentSpace R →ₗ[k] Sv := Sv.projectionOnto W hW
  let g : Sv →ₗ[k] k :=
   { toFun := fun u ↦ (Submodule.mem_span_singleton.mp u.2).choose
     map_add' := fun u1 u2 ↦ by
      have h1 := (Submodule.mem_span_singleton.mp u1.2).choose_spec
      have h2 := (Submodule.mem_span_singleton.mp u2.2).choose_spec
      have A := (Submodule.mem_span_singleton.mp (u1 + u2).2).choose_spec
      have heq : (Submodule.mem_span_singleton.mp (u1 + u2).2).choose • v =
       ((Submodule.mem_span_singleton.mp u1.2).choose +
        (Submodule.mem_span_singleton.mp u2.2).choose) • v := by
       rw [add_smul, h1, h2, A]; rfl
      exact smul_left_injective k hv heq
     map_smul' := fun c u ↦ by
      have h1 := (Submodule.mem_span_singleton.mp u.2).choose_spec
      have hc := (Submodule.mem_span_singleton.mp (c • u).2).choose_spec
      have heq : (Submodule.mem_span_singleton.mp (c • u).2).choose • v =
       (c * (Submodule.mem_span_singleton.mp u.2).choose) • v := by
       rw [mSm, h1, hc]; rfl
      exact smul_left_injective k hv heq }
  refine ⟨g.comp pr, ?_⟩
  have j : v ∈ Sv := sSp rfl; change g (pr v) = 1
  rw [Submodule.projectionOnto_apply_of_mem_left hW j]
  exact smul_left_injective k hv
   ((Submodule.mem_span_singleton.mp j).choose_spec.trans (oSm k v).symm)
 let ρ₀ : m →ₗ[R] k :=
  { toFun := fun y ↦ φ (Ideal.toCotangent m y)
    map_add' := fun y₁ y₂ ↦ by rw [mA, mA]
    map_smul' := fun r y ↦ by
     let qr : k := iK m r; have h1 : Ideal.toCotangent m (r • y) = qr • Ideal.toCotangent m y := rfl
     rw [h1, φ.map_smul]; rfl }
 let ρk : zA R x m →ₗ[R'] k :=
  { toFun := Submodule.liftQ (x • (⊤ : Submodule R m)) ρ₀ (by
     rintro _ ⟨y, _, rfl⟩; change φ (Ideal.toCotangent m (x • y)) = 0
     have h0 : Ideal.toCotangent m (x • y) = 0 := by
      rw [Ideal.toCotangent_eq_zero, pow_two]; exact Ideal.mul_mem_mul d y.2
     rw [h0, mZ])
    map_add' := mA _
    map_smul' := fun r' q ↦ by
     obtain ⟨r, rfl⟩ := iS r'; obtain ⟨y, rfl⟩ := qS _ q; exact ρ₀.map_smul r y }
 refine ⟨{
  i := mH (ιk.comp ek.toLinearMap)
  r := mH (ek.symm.toLinearMap.comp ρk)
  retract := by
   ext q'
   change ek.symm (ρk (ιk (ek q'))) = q'
   suffices h : ∀ q : k, ρk (ιk q) = q by rw [h (ek q'), ek.symm_apply_apply]
   intro q; obtain ⟨r, rfl⟩ := iS q
   let qr : k := iK m r; have B : Ideal.toCotangent m (r • ⟨x, d⟩) = qr • v := rfl
   change φ (Ideal.toCotangent m (r • ⟨x, d⟩)) = qr; rw [B, φ.map_smul, hφv, sEm, mOn] }⟩
private lemma yg : ∀ (n : ℕ) (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
 HasProjectiveDimensionLE (mO R (ResidueField R)) n →
 IsRegularLocalRing R
 | 0, R, _, _, _, h0 => by
  have hproj : Module.Projective R (ResidueField R) := by
   rw [pPr, pLh]; exact h0
  have _ : Module.Free R (ResidueField R) := Module.free_of_flat_of_isLocalRing
  have h3 : Module.annihilator R (ResidueField R) = ⊥ := Module.annihilator_eq_bot.mpr inferInstance
  have hm : maximalIdeal R = ⊥ := by
   rw [eq_bot_iff, ← h3]; intro r hr; refine Module.mem_annihilator.mpr fun q ↦ ?_
   obtain ⟨s, rfl⟩ := iS q; exact iQ.mpr (Ideal.mul_mem_right s _ hr)
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R ?_
  rw [hm, Submodule.spanFinrank_bot, Nat.cast_zero]
  have Q : ringKrullDim R ≠ ⊥ := ringKrullDim_ne_bot; cases hd : ringKrullDim R with
  | bot => exact absurd hd Q
  | coe e => exact WithBot.coe_le_coe.mpr zero_le
 | n + 1, R, _, _, _, hn => by
  set m := maximalIdeal R; set k := mO R (ResidueField R); by_cases hm : m = ⊥
  · refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R ?_
    change ((m.spanFinrank : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R
    rw [hm, Submodule.spanFinrank_bot, Nat.cast_zero]; cases hd : ringKrullDim R with
    | bot => exact absurd hd ringKrullDim_ne_bot
    | coe e => exact WithBot.coe_le_coe.mpr zero_le
  · by_cases j : ∃ x ∈ m, x ∉ m ^ 2 ∧ IsSMulRegular R x
    · obtain ⟨x, l, K, g⟩ := j
      let S : ShortComplex (ModuleCat.{u} R) :=
       sMk (mH m.subtype) (mH (Submodule.mkQ m)) (by ext y; exact (qZ m).mpr y.2)
      have hS : S.ShortExact :=
       { exact := by
          rw [mEx]; intro r hr; exact ⟨⟨r, (qZ m).mp hr⟩, rfl⟩
         mono_f := (mM _).mpr Subtype.val_injective
         epi_g := (mE _).mpr (Submodule.mkQ_surjective m) }
      have B : Projective (mO R R) := (pPr (P := mO R R)).mp inferInstance
      have U : HasProjectiveDimensionLE (mO R m) n := (hS.hasProjectiveDimensionLT_X₃_iff n B).mp hn
      have V : IsSMulRegular m x := fun a b hab ↦ sE (g (cA Subtype.val hab))
      set I := Ideal.span ({x} : Set R); set R' := R ⧸ I; let _ : IsLocalRing R' := qp l
      have h9 : HasProjectiveDimensionLE (mO R' (zA R x m)) n := (yP l g n m V).mp U
      obtain ⟨hp⟩ := wB l K g
      have C : HasProjectiveDimensionLE (mO R' (ResidueField R')) n :=
       hp.hasProjectiveDimensionLT (n + 1)
      have hb : IsRegularLocalRing R' := yg n R' C
      refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R ?_
      have o := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim g l
      rw [← o, ← sR (R := R')]; set d' := (maximalIdeal R').spanFinrank
      obtain ⟨T', hT'fin, hT'card, hT'span⟩ :
       ∃ T' : Set R', T'.Finite ∧ T'.ncard ≤ d' ∧ Ideal.span T' = maximalIdeal R' := by
       let m' := maximalIdeal R'
       have _ : Module.Finite R' (CotangentSpace R') :=
        mSl (Ideal.toCotangent m') (Ideal.toCotangent_surjective m')
       have _ : Module.Finite (ResidueField R') (CotangentSpace R') :=
        Module.Finite.of_restrictScalars_finite R' _ _
       let bC := Module.finBasis (ResidueField R') (CotangentSpace R')
       let f' : Fin (Module.finrank (ResidueField R') (CotangentSpace R')) → m' :=
        fun i ↦ (Ideal.toCotangent_surjective m' (bC i)).choose
       have he : ∀ i, Ideal.toCotangent m' (f' i) = bC i :=
        fun i ↦ (Ideal.toCotangent_surjective m' (bC i)).choose_spec
       have hf : Module.finrank (ResidueField R') (CotangentSpace R') = d' := by
        have h1 : (m'.spanFinrank : WithBot ℕ∞) = (d' : WithBot ℕ∞) := rfl
        rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h1; exact_mod_cast h1
       let U' : Set R' := Set.range (fun i ↦ (f' i : R')); have h4 : Ideal.span U' = m' := by
        refine lAs (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (f' i).2)) ?_
        have hg : m' ≤ Ideal.span U' ⊔ m' • m' := by
         intro y hy; let w := Ideal.toCotangent m' ⟨y, hy⟩
         let d : Fin (Module.finrank (ResidueField R') (CotangentSpace R')) → R' :=
          fun i ↦ (iS (bC.repr w i)).choose
         have D : ∀ i, iK m' (d i) = bC.repr w i := fun i ↦ (iS (bC.repr w i)).choose_spec
         let z : R' := ∑ i, d i * (f' i : R')
         have hh : z ∈ Ideal.span U' :=
          Submodule.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (iSp ⟨i, rfl⟩)
         have W : z ∈ m' := Submodule.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (f' i).2
         have h5 : Ideal.toCotangent m' (⟨y, hy⟩ - ⟨z, W⟩) = 0 := by
          rw [sSB]; have hi : Ideal.toCotangent m' ⟨z, W⟩ = w := by
           have h6 : (⟨z, W⟩ : m') = ∑ i, d i • f' i := by
            ext; simp [z]
           rw [h6, sSM]
           have hs : (∑ i, Ideal.toCotangent m' (d i • f' i)) =
            ∑ i, bC.repr w i • bC i := by
            refine fCg rfl fun i _ ↦ ?_
            rw [sMS, he i, ← D i]; rfl
           rw [hs, bC.sum_repr]
          rw [hi, sLf]
         rw [Ideal.toCotangent_eq_zero] at h5
         rw [show y = z + (y - z) from (add_sub_cancel z y).symm]
         refine Submodule.add_mem_sup hh ?_
         rwa [sEm, ← pow_two]
        exact Submodule.le_of_le_smul_of_le_jacobson_bot
         (IsNoetherian.noetherian m') (maximalIdeal_le_jacobson ⊥) hg
       have t : U'.ncard ≤ d' := by
        have h1 : U' = (fun i ↦ (f' i : R')) '' Set.univ := Set.image_univ.symm; rw [h1]
        refine (Set.ncard_image_le Set.finite_univ).trans ?_
        rw [Set.ncard_univ, Nat.card_fin, hf]
       exact ⟨U', Set.finite_range _, t, h4⟩
      let T0 : Set R := (fun q ↦ (iS q).choose) '' T'; let T : Set R := Set.insert x T0
      have X : T.Finite := (hT'fin.image _).insert x; have E : T.ncard ≤ d' + 1 := by
       calc T.ncard ≤ T0.ncard + 1 := Set.ncard_insert_le x T0
        _ ≤ T'.ncard + 1 := Nat.add_le_add_right (Set.ncard_image_le hT'fin) 1
        _ ≤ d' + 1 := Nat.add_le_add_right hT'card 1
      have F : Ideal.span T = m := by
       let πR : R →+* R' := iK I; have h7 : I ≤ m := Ideal.span_le.mpr (sSI.mpr l)
       have v : maximalIdeal R' = Ideal.map πR m := by
        symm
        refine eq_maximalIdeal (Ideal.Quotient.maximal_of_isField _ ?_)
        let e : (R ⧸ m) ≃+* (R' ⧸ Ideal.map πR m) :=
         (Ideal.quotEquivOfEq (sup_eq_right.mpr h7).symm).trans
          (DoubleQuot.quotQuotEquivQuotSup I m).symm
        exact e.symm.toMulEquiv.isField (Field.toIsField (ResidueField R))
       have G : Ideal.map πR (Ideal.span T0) = maximalIdeal R' := by
        rw [← hT'span, Ideal.map_span]
        congr 1
        ext q
        simp only [T0, Set.mem_image]; constructor
        · rintro ⟨_, ⟨q', hq', rfl⟩, rfl⟩; rwa [(iS q').choose_spec]
        · intro hq; exact ⟨_, ⟨q, hq, rfl⟩, (iS q).choose_spec⟩
       apply lAs
       · rw [Ideal.span_le]; rintro r (rfl | ⟨q, hq, rfl⟩)
         · exact l
         · set rq : R := (iS q).choose; have hπ : πR rq ∈ Ideal.map πR m := by
            rw [← v, ← hT'span]; change Ideal.Quotient.mk I rq ∈ Ideal.span T'
            rw [(iS q).choose_spec]; exact iSp hq
           obtain ⟨y, ht, hy⟩ := (Ideal.mem_map_iff_of_surjective πR iS).mp hπ
           have hdiff : rq - y ∈ I := iQ.mp (by rw [sSB, hy, sLf])
           have hj : rq = y + (rq - y) := (add_sub_cancel y rq).symm; change rq ∈ m
           rw [hj]; exact m.add_mem ht (h7 hdiff)
       · intro r hr; have hπ : πR r ∈ Ideal.map πR (Ideal.span T0) := by
          rw [G, v]; exact Ideal.mem_map_of_mem πR hr
         obtain ⟨y, hu, hy⟩ := (Ideal.mem_map_iff_of_surjective πR iS).mp hπ
         have hdiff : r - y ∈ I := iQ.mp (by rw [sSB, hy, sLf])
         obtain ⟨c, hc⟩ := iMp.mp hdiff
         rw [show r = (r - y) + y from (sub_add_cancel r y).symm, ← hc]
         exact (Ideal.span T).add_mem (Ideal.mul_mem_left _ c (iSp (Set.mem_insert x T0)))
          (Ideal.span_mono (Set.subset_insert x T0) hu)
      have H : m.spanFinrank ≤ d' + 1 := by
       rw [← F]; exact (Submodule.spanFinrank_span_le_ncard_of_finite X).trans E
      exact_mod_cast H
    · have p : (associatedPrimes R R).Finite := associatedPrimes.finite R R
      let S : Set (Ideal R) := Set.insert (m ^ 2) (associatedPrimes R R)
      have Y : S.Finite := p.insert (m ^ 2); have hsub : (m : Set R) ⊆ ⋃ J ∈ S, (J : Set R) := by
       intro x l; by_cases K : x ∈ m ^ 2
       · exact Set.mem_biUnion (Set.mem_insert _ _) K
       · have A : ¬ IsSMulRegular R x := fun hr ↦ j ⟨x, l, K, hr⟩
         have Z : x ∈ ⋃ P ∈ associatedPrimes R R, (P : Set R) := by
          rw [biUnion_associatedPrimes_eq_compl_regular R R]; exact A
         obtain ⟨P, hP, hv⟩ := Set.mem_iUnion₂.mp Z
         exact Set.mem_biUnion (Set.mem_insert_of_mem _ hP) hv
      have L : ∀ J ∈ S, J ≠ m ^ 2 → J ≠ m ^ 2 → J.IsPrime := by
       intro J hJ Q _; rcases hJ with rfl | hJ
       · exact absurd rfl Q
       · exact hJ.isPrime
      obtain ⟨J, hw, h8⟩ := (Ideal.subset_union_prime_finite Y (m ^ 2) (m ^ 2) (f := id) L).mp hsub
      rcases hw with rfl | hJass
      · exact absurd (lAs h8 (Ideal.pow_le_self (by lia))) (yF hm)
      · have hk : J = m := lAs (le_maximalIdeal hJass.isPrime.ne_top) h8
        have h2 : IsAssociatedPrime m R := hk ▸ hJass
        obtain ⟨a, O⟩ := (isAssociatedPrime_iff.mp h2).2; have ha : a ≠ 0 := by
         intro ha0; subst ha0; apply (maximalIdeal.isMaximal R).ne_top
         change m = ⊤; rw [O, eq_top_iff]; intro r _; rw [Submodule.mem_colon_singleton, sMz]
         exact Submodule.zero_mem _
        have hl : ∀ r ∈ m, r * a = 0 := by
         intro r hr; rw [O, Submodule.mem_colon_singleton, sMb] at hr; exact hr
        have N : projectiveDimension k ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := (pDL k (n + 1)).mpr hn
        cases hpd : projectiveDimension k with
        | bot =>
         have hz : IsZero k := (projectiveDimension_eq_bot_iff k).mp hpd
         have hsub : Subsingleton (ResidueField R) :=
          (ModuleCat.isZero_iff_subsingleton (M := k)).mp hz
         exact False.elim (one_ne_zero (hsub.elim (1 : ResidueField R) 0))
        | coe e =>
         cases e with
         | top =>
          rw [hpd] at N; exact absurd (tUq (WithBot.coe_le_coe.mp N)) (ENat.natCast_ne_top (n + 1))
         | coe d0 =>
          cases d0 with
          | zero =>
           have ho : HasProjectiveDimensionLE k 0 := (pDL k 0).mp hpd.le; exact yg 0 R ho
          | succ q =>
           exact absurd hpd (vd ha hl q (ResidueField R))

/-- Serre's homological characterization of regular local rings: for a Noetherian local ring `R`,
regularity is equivalent to finite projective dimension of the residue field and also equivalent
to finite injective dimension of the residue field. -/
theorem isRegularLocalRing_iff_residueField_homological (R : Type u) [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] :
    (IsRegularLocalRing R ↔
      projectiveDimension (ModuleCat.of R (ResidueField R)) ≠ ⊤) ∧
    (IsRegularLocalRing R ↔
      injectiveDimension (ModuleCat.of R (ResidueField R)) ≠ ⊤) := by
 have hp : IsRegularLocalRing R ↔
  projectiveDimension (mO R (ResidueField R)) ≠ ⊤ := by
  refine ⟨fun hreg ↦ ?_, fun hne ↦ ?_⟩
  · set d := (maximalIdeal R).spanFinrank
    have hle := regularLocal_projectiveDimension_le R (sR (R := R)).symm.le (mO R (ResidueField R))
    intro htop; rw [htop] at hle
    exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))) hle
  · obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff _).mp hne; exact yg n R hn
 refine ⟨hp, ⟨fun hreg ↦ ?_, fun hne ↦ ?_⟩⟩
 · have hle := regularLocal_injectiveDimension_le R (sR (R := R)).symm.le (mO R (ResidueField R))
   intro htop; rw [htop] at hle
   exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))) hle
 · obtain ⟨n, hn⟩ := (injectiveDimension_ne_top_iff _).mp hne
   have hproj : HasProjectiveDimensionLE (mO R (ResidueField R)) n := by
    refine ModuleCat.hasProjectiveDimensionLT_of_forall_finite _ (n + 1) fun L _ ↦ ?_
    exact vf (n + 1) (fun i hi ↦ HasInjectiveDimensionLT.subsingleton
     (mO R (ResidueField R)) (n + 1) i hi _) L (n + 1) lRf
   exact yg n R hproj

/-- Serre's localization theorem: every regular local ring is a regular ring (its localization at
every prime ideal is again a regular local ring). -/
theorem regularLocal_isRegularRing (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsRegularRing R := by
 rw [isRegularRing_iff]; intro P hP
 set d := (maximalIdeal R).spanFinrank; have hd : ringKrullDim R = (d : ℕ) := (sR (R := R)).symm
 have _ : HasProjectiveDimensionLE (mO R (R ⧸ P)) d := vj hd.le (mO R (R ⧸ P))
 set RP := Localization.AtPrime P
 have _ : HasProjectiveDimensionLE ((mO R (R ⧸ P)).localizedModule P.primeCompl) d :=
  ModuleCat.localizedModule_hasProjectiveDimensionLE.{u, u} d P.primeCompl (mO R (R ⧸ P))
 let mkRes : RP →+* ResidueField RP := iK (maximalIdeal RP)
 let toRes0 : R →ₗ[R] ResidueField RP :=
  { toFun := fun r ↦ mkRes (algebraMap R RP r)
    map_add' := fun a b ↦ (mkRes.comp (algebraMap R RP)).map_add a b
    map_smul' := fun a b ↦ by
     dsimp
     rw [sML, sML, ← IsScalarTower.algebraMap_smul RP a]; rfl }
 let toRes : R ⧸ P →ₗ[R] ResidueField RP := Submodule.liftQ P toRes0 (by
  intro r hr; exact iQ.mpr ((IsLocalization.AtPrime.to_map_mem_maximal_iff RP P r).mpr hr))
 have hlocRes : IsLocalizedModule P.primeCompl toRes := by
  refine ⟨fun s ↦ ?_, fun y ↦ ?_, fun {q₁ q₂} hq ↦ ?_⟩
  · rw [Module.End.isUnit_iff]; obtain ⟨u, hu⟩ := IsLocalization.map_units RP s
    have hinj : Function.Injective (fun z : ResidueField RP ↦ s.1 • z) := by
     intro z₁ z₂ hz; have hs1 : s.1 • z₁ = s.1 • z₂ := hz
     rw [← IsScalarTower.algebraMap_smul RP s.1 z₁,
      ← IsScalarTower.algebraMap_smul RP s.1 z₂, ← hu] at hs1
     have h1 : (↑u⁻¹ : RP) • ((u : RP) • z₁) = (↑u⁻¹ : RP) • ((u : RP) • z₂) := cA _ hs1
     simpa [← mul_smul] using h1
    have hsurj : Surjective (fun z : ResidueField RP ↦ s.1 • z) := by
     intro z; refine ⟨(↑u⁻¹ : RP) • z, ?_⟩
     dsimp
     rw [← IsScalarTower.algebraMap_smul RP s.1, ← hu, ← mSm, Units.mul_inv, oSm]
    exact ⟨hinj, hsurj⟩
  · obtain ⟨w, rfl⟩ := iS y; obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj P.primeCompl w
    refine ⟨(iK P r, s), ?_⟩
    change s.1 • mkRes w = mkRes (algebraMap R RP r); rw [← IsScalarTower.algebraMap_smul RP s.1]
    have hsw : algebraMap R RP s.1 • mkRes w = mkRes (w * algebraMap R RP s.1) := by
     rw [mul_comm]; rfl
    rw [hsw, hrs]
  · obtain ⟨r1, rfl⟩ := iS q₁; obtain ⟨r2, rfl⟩ := iS q₂
    have hmem : algebraMap R RP (r1 - r2) ∈ maximalIdeal RP := by
     rw [← iQ, sSB]; exact sZ.mpr hq
    have hPmem : r1 - r2 ∈ P :=
     (IsLocalization.AtPrime.to_map_mem_maximal_iff RP P (r1 - r2)).mp hmem
    refine ⟨1, ?_⟩
    rw [oSm, oSm]; exact (Submodule.Quotient.eq P).mpr hPmem
 let eR : (mO R (R ⧸ P)).localizedModule P.primeCompl ≃ₗ[R] ResidueField RP :=
  ((equivShrink (LocalizedModule P.primeCompl (mO R (R ⧸ P)))).symm.linearEquiv R).trans
   (IsLocalizedModule.linearEquiv P.primeCompl
    (LocalizedModule.mkLinearMap P.primeCompl (R ⧸ P)) toRes)
 let eRP : (mO R (R ⧸ P)).localizedModule P.primeCompl ≃ₗ[RP] ResidueField RP :=
  LinearEquiv.extendScalarsOfIsLocalization P.primeCompl RP eR
 have hres : HasProjectiveDimensionLE (mO RP (ResidueField RP)) d :=
  ModuleCat.hasProjectiveDimensionLE_of_linearEquiv eRP d
 exact yg d RP hres

end
end Mathoverflow112786

namespace BassLocal

open Module

/-- Expansion along the ideal coordinate, with a basis determinant on the free summand. -/
private noncomputable def expansion {S N : Type} [CommRing S] [AddCommGroup N] [Module S N]
    (I : Ideal S) {n : ℕ} (b : Basis (Fin n) S N) :
    ↥I × N →ₗ[S] (↥I × N) [⋀^Fin n]→ₗ[S] ↥I where
  toFun z := (b.det.compLinearMap (LinearMap.snd S I N)).smulRight z.1
  map_add' x y := AlternatingMap.ext fun _ => by simp
  map_smul' c x := AlternatingMap.ext fun _ => by simp [smul_smul, mul_comm]

/-- A nonzero stably free ideal is generated by the alternating expansion
evaluated at a basis of its stabilization. -/
theorem stable_ideal {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    (I : Ideal S) (hne : I ≠ ⊥) [Module.IsStablyFree S I] : I.IsPrincipal := by
  obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod S I
  obtain ⟨a, ha⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hne)
  let g := LinearMap.toSpanSingleton S I a
  have hg : Function.Injective g := by
    intro r s hrs
    have ha' : (a : S) ≠ 0 := fun h => ha (Subtype.ext h)
    exact mul_right_cancel₀ ha' (congrArg (fun x : I => (x : S)) hrs)
  let idN : N →ₗ[S] N := LinearMap.id
  have hid : Function.Injective idN := fun _ _ h => h
  have hdim : finrank S (↥I × N) = finrank S N + 1 := by
    have le := LinearMap.finrank_le_finrank_of_injective (f := I.subtype.prodMap idN)
      (Prod.map_injective.mpr ⟨I.subtype_injective,hid⟩)
    have ge := LinearMap.finrank_le_finrank_of_injective (f := g.prodMap idN)
      (Prod.map_injective.mpr ⟨hg,hid⟩)
    simpa [finrank_prod, add_comm] using le_antisymm le ge
  let n := finrank S N
  let b : Basis (Fin n) S N := finBasis S N
  let e : Basis (Fin (n+1)) S (↥I × N) := finBasisOfFinrankEq S _ hdim
  let f := AlternatingMap.alternatizeUncurryFin (expansion I b)
  let F := I.subtype.compAlternatingMap f
  refine ⟨F e, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr (f e).property)⟩
  intro x hx
  let v : Fin (n+1) → ↥I × N := Fin.cons (⟨x,hx⟩,0) (fun i => (0,b i))
  have hv : f v = ⟨x,hx⟩ := by
    simp [f, v, expansion, AlternatingMap.alternatizeUncurryFin_apply,
      Fin.sum_univ_succ, Basis.det_self]
  have hxv : F v = x := by simp [F, hv]
  apply Ideal.mem_span_singleton.mpr
  refine ⟨e.det v, hxv.symm.trans ?_⟩
  exact congrArg (fun k => k v) (AlternatingMap.eq_smul_basis_det e F)

/-- Principality of a prime ideal avoiding x descends from localization at a prime x. -/
theorem descend {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (x : R) (hx : Prime x) (p : Ideal R) [hp : p.IsPrime] (hxp : x ∉ p)
    (h : (p.map (algebraMap R (Localization.Away x))).IsPrincipal) : p.IsPrincipal := by
  let A := Localization.Away x
  obtain ⟨z, hz⟩ := h.principal
  have hgen : p.map (algebraMap R A) = Ideal.span {z} := hz
  have hzm : z ∈ p.map (algebraMap R A) := hgen.symm ▸ Ideal.mem_span_singleton_self z
  obtain ⟨⟨⟨y,hy⟩,s⟩, hys⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers x) A).mp hzm
  change z * algebraMap R A s = algebraMap R A y at hys
  have heq : p.map (algebraMap R A) = (Ideal.span {y}).map (algebraMap R A) := by
    rw [hgen, Ideal.map_span, Set.image_singleton, ← hys,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units A s)]
  have hdiv (b : R) (hb : b ∈ p) : ∃ k : ℕ, y ∣ x^k * b := by
    have hm := Ideal.mem_map_of_mem (algebraMap R A) hb
    rw [heq, IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers x)] at hm
    obtain ⟨m,hs,hm⟩ := hm
    obtain ⟨k,rfl⟩ := (Submonoid.mem_powers_iff m x).mp hs
    exact ⟨k, Ideal.mem_span_singleton.mp hm⟩
  by_cases hy0 : y = 0
  · refine ⟨y,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem p).mpr hy)⟩
    intro b hb
    obtain ⟨k,hk⟩ := hdiv b hb
    rw [hy0, zero_dvd_iff] at hk
    rw [(mul_eq_zero.mp hk).resolve_left (pow_ne_zero _ hx.ne_zero)]
    exact Submodule.zero_mem _
  obtain ⟨n,a,hnd,ha⟩ := WfDvdMonoid.max_power_factor hy0 hx.irreducible
  have hap : a ∈ p := by
    rw [ha] at hy
    exact (hp.mem_or_mem hy).resolve_left (fun hpow => hxp (hp.mem_of_pow_mem n hpow))
  refine ⟨a,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem p).mpr hap)⟩
  intro b hb
  obtain ⟨k,hk⟩ := hdiv b hb
  have had : a ∣ y := ha.symm ▸ dvd_mul_left _ _
  obtain ⟨c,hc⟩ := had.trans hk
  obtain ⟨d,hd⟩ := hx.pow_dvd_of_dvd_mul_left k hnd (show x^k ∣ a*c from ⟨b,hc.symm⟩)
  rw [hd, mul_left_comm] at hc
  exact Ideal.mem_span_singleton.mpr ⟨d,mul_left_cancel₀ (pow_ne_zero _ hx.ne_zero) hc⟩

end BassLocal

namespace BassLocal

private theorem projective_of_principal {S : Type} [CommRing S] [IsDomain S]
    (I : Ideal S) [I.IsPrincipal] : Module.Projective S I := by
  by_cases hI : I = ⊥
  · subst I
    infer_instance
  · exact Module.Projective.of_equiv (Ideal.isoBaseOfIsPrincipal hI)

/-- A locally principal ideal in a Noetherian domain is projective, including the zero ideal. -/
theorem projective_of_principal_at_max {S : Type} [CommRing S] [IsDomain S]
    [IsNoetherianRing S] (I : Ideal S)
    (h : ∀ (q : Ideal S) [q.IsMaximal], (I.map (algebraMap S (Localization.AtPrime q))).IsPrincipal) :
    Module.Projective S I := by
  have := Module.finitePresentation_of_finite S I
  refine Module.projective_of_localization_maximal'
    (fun q [q.IsMaximal] => Localization.AtPrime q)
    (fun q [q.IsMaximal] => ↥(I.map (algebraMap S (Localization.AtPrime q))))
    (fun q [q.IsMaximal] => Algebra.idealMap (Localization.AtPrime q) I) ?_
  intro q hq
  have := h q
  exact projective_of_principal _

end BassLocal

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function
open Mathoverflow112786 IsLocalRing

namespace BassLocal
noncomputable section

theorem stable_step {S : Type} [CommRing S] (K M : Type)
    [AddCommGroup K] [Module S K] [AddCommGroup M] [Module S M]
    [Module.Finite S K] [Module.Free S (K × M)] [Module.IsStablyFree S K] :
    Module.IsStablyFree S M := by
  obtain ⟨U,_,_,_,_,_⟩ := Module.IsStablyFree.exist_free_prod S K
  let e : ((K × M) × U) ≃ₗ[S] ((K × U) × M) :=
    (LinearEquiv.prodAssoc S K M U).trans
      (((LinearEquiv.refl S K).prodCongr (LinearEquiv.prodComm S M U)).trans
        (LinearEquiv.prodAssoc S K U M).symm)
  have _ : Module.Free S ((K × U) × M) := Module.Free.of_equiv e
  exact Module.IsStablyFree.of_free_prod' S M (K × U)

theorem local_stable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (T : Submonoid R) (n : ℕ) (M : ModuleCat.{0} R) [Module.Finite R M]
    (pd : HasProjectiveDimensionLE M n)
    (proj : Module.Projective (Localization T) (M.localizedModule T)) :
    Module.IsStablyFree (Localization T) (M.localizedModule T) := by
  induction n generalizing M with
  | zero =>
    have _ : Module.Projective R M := by
      apply (IsProjective.iff_projective (P := M)).mpr
      simpa only [HasProjectiveDimensionLE,zero_add,← projective_iff_hasProjectiveDimensionLT_one] using pd
    have _ : Module.Free R M := Module.free_of_flat_of_isLocalRing
    have _ : Module.Free (Localization T) (M.localizedModule T) :=
      Module.free_of_isLocalizedModule T (M.localizedModuleMkLinearMap T)
    infer_instance
  | succ n ih =>
    obtain ⟨P,_,_,_,_,f,hf⟩ := Module.exists_finite_presentation R M
    let A := f.shortComplexKer
    have hA := LinearMap.shortExact_shortComplexKer hf
    have pA : Projective A.X₂ := ModuleCat.projective_of_categoryTheory_projective A.X₂
    have pdK : HasProjectiveDimensionLE A.X₁ n :=
      (hA.hasProjectiveDimensionLT_X₃_iff n pA).mp pd
    let B := A.map (ModuleCat.localizedModuleFunctor T)
    have hB : B.ShortExact := hA.map_of_exact (ModuleCat.localizedModuleFunctor T)
    have _ : Projective B.X₃ := ModuleCat.projective_of_categoryTheory_projective
      (M.localizedModule T)
    let e : B.X₂ ≃ₗ[Localization T] (B.X₁ × B.X₃) :=
      (hB.splittingOfProjective.isoBinaryBiproduct ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv
    have _ := ModuleCat.localizedModule_isLocalizedModule A.X₂ T
    have _ := ModuleCat.localizedModule_isLocalizedModule A.X₁ T
    have _ : Module.Free (Localization T) (A.X₂.localizedModule T) :=
      Module.free_of_isLocalizedModule T (A.X₂.localizedModuleMkLinearMap T)
    have _ : Module.Free (Localization T) B.X₂ := ‹Module.Free (Localization T) (A.X₂.localizedModule T)›
    have _ : Module.Free (Localization T) (B.X₁ × B.X₃) := Module.Free.of_equiv e
    have _ : Module.Projective (Localization T) B.X₁ :=
      Module.Projective.of_split (LinearMap.inl _ _ B.X₃) (LinearMap.fst _ _ _)
        (LinearMap.ext fun _ => rfl)
    have _ : Module.Finite (Localization T) (A.X₁.localizedModule T) :=
      Module.Finite.of_isLocalizedModule T (A.X₁.localizedModuleMkLinearMap T)
    have _ : Module.IsStablyFree (Localization T) B.X₁ := ih A.X₁ pdK ‹_›
    have _ : Module.Finite (Localization T) B.X₁ := ‹Module.Finite (Localization T) (A.X₁.localizedModule T)›
    exact stable_step (S := Localization T) B.X₁ B.X₃

theorem stable_map {R : Type} [CommRing R] [IsRegularLocalRing R] (T : Submonoid R)
    (p : Ideal R) [Module.Projective (Localization T) (p.map (algebraMap R (Localization T)))] :
    Module.IsStablyFree (Localization T) (p.map (algebraMap R (Localization T))) := by
  let M := ModuleCat.of R ↥p
  have _ := ModuleCat.localizedModule_isLocalizedModule M T
  let e := LinearEquiv.extendScalarsOfIsLocalization T (Localization T)
    (IsLocalizedModule.linearEquiv T (M.localizedModuleMkLinearMap T)
      (Algebra.idealMap p (S := Localization T)))
  have pd := regularLocal_projectiveDimension_le R
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm.le M
  have _ := local_stable T _ M ((projectiveDimension_le_iff M _).mp pd)
    (Module.Projective.of_equiv e.symm)
  exact Module.IsStablyFree.equiv e

/-- Localizing away from x removes the closed point. Each further localization
at a prime is regular local and has strictly smaller dimension. -/
theorem principal_away_at {R : Type} [CommRing R] [IsRegularLocalRing R]
    (x : R) (hm : x ∈ maximalIdeal R) (p : Ideal R) [p.IsPrime] (hp : p.height = 1)
    (ih : ∀ (A : Type) [CommRing A] [IsRegularLocalRing A] [IsDomain A],
      ringKrullDim A < ringKrullDim R → ∀ (J : Ideal A) [J.IsPrime], J.height = 1 → J.IsPrincipal)
    (q : Ideal (Localization.Away x)) [q.IsPrime] :
    ((p.map (algebraMap R (Localization.Away x))).map
      (algebraMap (Localization.Away x) (Localization.AtPrime q))).IsPrincipal := by
  let S := Localization.Away x
  let U := Localization.AtPrime q
  let r := q.under R
  have hr : r.IsPrime := Ideal.comap_isPrime _ _
  have miss : x ∉ r := by
    exact Set.disjoint_left.mp
      ((IsLocalization.disjoint_under_iff (Submonoid.powers x) S q).mpr
        (Ideal.IsPrime.ne_top ‹q.IsPrime›)) (Submonoid.mem_powers x)
  have lt : r < maximalIdeal R :=
    lt_of_le_of_ne (le_maximalIdeal hr.ne_top) (fun e => miss (e.symm ▸ hm))
  have loc : IsLocalization.AtPrime U r :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers x) U q
  have reg : IsRegularLocalRing (Localization.AtPrime r) :=
    (isRegularRing_iff.mp (regularLocal_isRegularRing R)) r
  have _ : IsRegularLocalRing U := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv r.primeCompl (Localization.AtPrime r) U).toRingEquiv
  have _ : IsDomain U := regularLocal_isDomain U
  have dim : ringKrullDim U < ringKrullDim R := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height r U,
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_lt_coe.mpr (Ideal.height_strict_mono_of_isPrime_of_isPrime lt)
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S U]
  by_cases ht : p.map (algebraMap R U) = ⊤
  · rw [ht]; infer_instance
  have dis : Disjoint (r.primeCompl : Set R) (p : Set R) := by
    apply Disjoint.mono_right (show (p : Set R) ⊆ (p.map (algebraMap R U)).under R from Ideal.le_comap_map)
    exact (IsLocalization.disjoint_under_iff r.primeCompl U _).mpr ht
  have _ := IsLocalization.isPrime_of_isPrime_disjoint r.primeCompl U p ‹_› dis
  exact ih U dim _ ((IsLocalization.height_map_of_disjoint r.primeCompl p dis).trans hp)

theorem regular_parameter {R : Type} [CommRing R] [IsRegularLocalRing R] [IsDomain R]
    (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :
    ∃ x ∈ maximalIdeal R, Prime x := by
  have hm : maximalIdeal R ≠ ⊥ := by
    intro h
    exact Ideal.ne_bot_of_height_eq_one hp
      (le_bot_iff.mp ((le_maximalIdeal (Ideal.IsPrime.ne_top ‹p.IsPrime›)).trans_eq h))
  obtain ⟨x,hx,hx'⟩ := Mathoverflow112786.vn hm
  have hx0 : x ≠ 0 := by
    intro h; exact hx' (by rw [h]; exact Submodule.zero_mem _)
  have d := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  cases he : (maximalIdeal R).spanFinrank with
  | zero => exact (hm ((Submodule.spanFinrank_eq_zero_iff_eq_bot
      (IsNoetherian.noetherian _)).mp he)).elim
  | succ n =>
    rw [he] at d
    have reg := (Mathoverflow112786.vl d hx hx').1
    exact ⟨x,hx,(Ideal.span_singleton_prime hx0).mp
      ((Ideal.Quotient.isDomain_iff_prime _).mp (regularLocal_isDomain _))⟩

/-- Induct on embedding dimension, equal to Krull dimension by regularity.
The smaller rings are the localizations away from a prime parameter. -/
theorem height_one (R : Type) [CommRing R] [IsRegularLocalRing R] [IsDomain R] :
    ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → p.IsPrincipal := by
  generalize hd : (maximalIdeal R).spanFinrank = d
  induction d using Nat.strong_induction_on generalizing R with
  | h d ih =>
    intro p hp ht
    obtain ⟨x,hx,prime⟩ := regular_parameter p ht
    by_cases hxp : x ∈ p
    · rw [Ideal.eq_span_singleton_of_height_eq_one ht hxp prime]
      infer_instance
    let S := Localization.Away x
    let I := p.map (algebraMap R S)
    have _ : IsDomain S := IsLocalization.Away.isDomain S prime.ne_zero
    have proj : Module.Projective S I := by
      apply projective_of_principal_at_max
      intro q hq
      apply principal_away_at x hx p ht _ q
      intro A _ _ _ hdim
      have lt : (maximalIdeal A).spanFinrank < d := by
        rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R),
          ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A), hd] at hdim
        exact_mod_cast hdim
      exact ih _ lt A rfl
    have _ : Module.IsStablyFree S I := stable_map (Submonoid.powers x) p
    apply descend x prime p hxp
    by_cases hi : I = ⊥
    · change I.IsPrincipal
      rw [hi]; infer_instance
    exact stable_ideal I hi

end
end BassLocal

/-- Auslander–Buchsbaum factoriality, with the domain conclusion explicit. -/
theorem BassLocal.factorial (R : Type) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R ∧ UniqueFactorizationMonoid R := by
  have _ := Mathoverflow112786.regularLocal_isDomain R
  exact ⟨inferInstance, UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
    (BassLocal.height_one R)⟩

-- Credit: @connoranderson
theorem OMA.solution : OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H1_R1.H2 := by
  exact fun R _ _ _ => BassLocal.height_one R
