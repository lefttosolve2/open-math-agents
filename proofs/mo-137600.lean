import OMAStatements.S_mo_137600

namespace OMA_mo_137600_Proof

open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
open scoped Polynomial

noncomputable section

abbrev D : Type := DualNumber ℂ
abbrev A : Type := MvPolynomial (Fin 2) D
abbrev 𝒜 : ℕ → Submodule D A := MvPolynomial.homogeneousSubmodule (Fin 2) D

local instance instGraded𝒜 : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra

lemma mem_degZero_C (c : D) : MvPolynomial.C c ∈ 𝒜 0 :=
  (MvPolynomial.mem_homogeneousSubmodule 0 (MvPolynomial.C c)).mpr
    (MvPolynomial.isHomogeneous_C (Fin 2) c)

lemma finType_A : Algebra.FiniteType (𝒜 0) A := by
  classical
  let S : Set A := ({MvPolynomial.X 0, MvPolynomial.X 1} : Finset A)
  have hall : ∀ p : A, p ∈ Algebra.adjoin (𝒜 0) S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      exact (Algebra.adjoin (𝒜 0) S).algebraMap_mem ⟨MvPolynomial.C c, mem_degZero_C c⟩
    | add p q hp hq =>
      exact (Algebra.adjoin (𝒜 0) S).add_mem hp hq
    | mul_X p i hp =>
      refine (Algebra.adjoin (𝒜 0) S).mul_mem hp (Algebra.subset_adjoin ?_)
      fin_cases i <;> simp [S]
  exact ⟨⟨{MvPolynomial.X 0, MvPolynomial.X 1}, eq_top_iff.mpr fun p _ => hall p⟩⟩

def cToDegZeroHom : CommRingCat.of ℂ ⟶ CommRingCat.of (𝒜 0) :=
  CommRingCat.ofHom
    { toFun := fun c => ⟨MvPolynomial.C (TrivSqZeroExt.inl c), mem_degZero_C _⟩
      map_one' := by
        apply Subtype.ext
        change MvPolynomial.C (TrivSqZeroExt.inl (1 : ℂ)) = 1
        rw [TrivSqZeroExt.inl_one, map_one]
      map_zero' := by
        apply Subtype.ext
        change MvPolynomial.C (TrivSqZeroExt.inl (0 : ℂ)) = 0
        rw [TrivSqZeroExt.inl_zero, map_zero]
      map_add' := fun x y => by
        apply Subtype.ext
        change MvPolynomial.C (TrivSqZeroExt.inl (x + y)) =
          MvPolynomial.C (TrivSqZeroExt.inl x) + MvPolynomial.C (TrivSqZeroExt.inl y)
        rw [TrivSqZeroExt.inl_add, map_add]
      map_mul' := fun x y => by
        apply Subtype.ext
        change MvPolynomial.C (TrivSqZeroExt.inl (x * y)) =
          MvPolynomial.C (TrivSqZeroExt.inl x) * MvPolynomial.C (TrivSqZeroExt.inl y)
        rw [← TrivSqZeroExt.inl_mul_inl, map_mul] }

lemma finite_cToDegZero : cToDegZeroHom.hom.Finite := by
  classical
  let p1 : 𝒜 0 := 1
  let pe : 𝒜 0 := ⟨MvPolynomial.C DualNumber.eps, mem_degZero_C _⟩
  let m : Module ℂ (𝒜 0) := cToDegZeroHom.hom.toAlgebra.toModule
  have hcz : ∀ z : 𝒜 0,
      z = @HSMul.hSMul ℂ (𝒜 0) (𝒜 0) (@instHSMul _ _ m.toSMul) (z.1.coeff 0).fst p1 +
          @HSMul.hSMul ℂ (𝒜 0) (𝒜 0) (@instHSMul _ _ m.toSMul) (z.1.coeff 0).snd pe := by
    intro z
    have hz : z.1 ∈ MvPolynomial.homogeneousSubmodule (Fin 2) D 0 := z.2
    rw [MvPolynomial.homogeneousSubmodule_zero] at hz
    obtain ⟨d, hd⟩ := hz
    have hdc : (LinearMap.toSpanSingleton D A 1) d = MvPolynomial.C d := by
      rw [LinearMap.toSpanSingleton_apply, MvPolynomial.smul_eq_C_mul, mul_one]
    rw [hdc] at hd
    have hd_c : z.1.coeff 0 = d := by rw [← hd, MvPolynomial.coeff_C]; simp
    rw [hd_c]
    have hd_eq : d = TrivSqZeroExt.inl d.fst + TrivSqZeroExt.inl d.snd * DualNumber.eps := by
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_mul,
          DualNumber.fst_eps, mul_zero, add_zero]
      · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add,
          DualNumber.snd_mul, TrivSqZeroExt.fst_inl, DualNumber.snd_eps,
          TrivSqZeroExt.snd_inl, mul_one, DualNumber.fst_eps, mul_zero, add_zero]
    apply Subtype.ext
    have hsm : ∀ (c : ℂ) (x : 𝒜 0),
        (@HSMul.hSMul ℂ (𝒜 0) (𝒜 0) (@instHSMul _ _ m.toSMul) c x).1 =
          MvPolynomial.C (TrivSqZeroExt.inl c) * x.1 := fun _ _ => rfl
    change z.1 =
      (@HSMul.hSMul ℂ (𝒜 0) (𝒜 0) (@instHSMul _ _ m.toSMul) d.fst p1).1 +
      (@HSMul.hSMul ℂ (𝒜 0) (𝒜 0) (@instHSMul _ _ m.toSMul) d.snd pe).1
    rw [hsm, hsm]
    have hp1 : (p1 : A) = 1 := rfl
    have hpe : (pe : A) = MvPolynomial.C DualNumber.eps := rfl
    rw [hp1, hpe, mul_one]
    conv_lhs => rw [← hd, hd_eq, MvPolynomial.C.map_add, MvPolynomial.C.map_mul]
  let S : @Submodule ℂ (𝒜 0) _ _ m := @Submodule.span ℂ (𝒜 0) _ _ m ({p1, pe} : Finset (𝒜 0))
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [hcz z]
    refine S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ ?_)
    · exact @Submodule.subset_span ℂ (𝒜 0) _ _ m ({p1, pe} : Finset (𝒜 0)) p1 (by simp)
    · exact @Submodule.subset_span ℂ (𝒜 0) _ _ m ({p1, pe} : Finset (𝒜 0)) pe (by simp)
  exact @Module.Finite.of_fg_top ℂ (𝒜 0) _ _ m ⟨{p1, pe}, htop⟩

abbrev Sℂ : Scheme.{0} := Scheme.Spec.obj (op (CommRingCat.of ℂ))
abbrev Y : Scheme.{0} := AlgebraicGeometry.Proj 𝒜

def baseMorph : Scheme.Spec.obj (op (CommRingCat.of (𝒜 0))) ⟶ Sℂ :=
  Scheme.Spec.map cToDegZeroHom.op

lemma baseMorph_isFinite : IsFinite baseMorph := by
  dsimp [baseMorph, Sℂ]
  rw [IsFinite.SpecMap_iff]
  exact finite_cToDegZero

def yMorph : Y ⟶ Sℂ := Proj.toSpecZero 𝒜 ≫ baseMorph

lemma yMorph_isProper : IsProper yMorph := by
  have : Algebra.FiniteType (𝒜 0) A := finType_A
  have : IsProper (Proj.toSpecZero 𝒜) := inferInstance
  have : IsFinite baseMorph := baseMorph_isFinite
  have : IsProper baseMorph := inferInstance
  change IsProper (Proj.toSpecZero 𝒜 ≫ baseMorph)
  infer_instance

abbrev V_open : Y.Opens := Proj.basicOpen 𝒜 (MvPolynomial.X 0)
abbrev U_open : Y.Opens := Proj.basicOpen 𝒜 (MvPolynomial.X 1)

lemma hX0_deg : (MvPolynomial.X (0 : Fin 2) : A) ∈ 𝒜 1 :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X D 0)

lemma hX1_deg : (MvPolynomial.X (1 : Fin 2) : A) ∈ 𝒜 1 :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X D 1)

lemma hX01_deg : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : A) ∈ 𝒜 2 :=
  SetLike.GradedMul.mul_mem hX0_deg hX1_deg

abbrev U : Scheme.{0} := U_open
abbrev X : Scheme.{0} := Y ⨿ U
def fMorph : X ⟶ Y := Limits.coprod.desc (𝟙 Y) U_open.ι
def xMorph : X ⟶ Sℂ := fMorph ≫ yMorph

lemma fMorph_surj : Function.Surjective fMorph.base := by
  intro p
  refine ⟨(Limits.coprod.inl : Y ⟶ X).base p, ?_⟩
  rw [← Scheme.Hom.comp_apply (Limits.coprod.inl : Y ⟶ X) fMorph p,
    fMorph, Limits.coprod.inl_desc]
  rfl

lemma fMorph_etale : Etale fMorph := by
  have : IsZariskiLocalAtSource (@Etale.{0}) := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover (coprodOpenCover.{0, 0} Y U) fun i => ?_
  rcases i with ⟨_ | _⟩
  · change Etale (Limits.coprod.inl ≫ fMorph)
    rw [fMorph, Limits.coprod.inl_desc]; infer_instance
  · change Etale (Limits.coprod.inr ≫ fMorph)
    rw [fMorph, Limits.coprod.inr_desc]; infer_instance

lemma fMorph_locallyQuasiFinite : LocallyQuasiFinite fMorph := by
  have : IsZariskiLocalAtSource (@LocallyQuasiFinite.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover (coprodOpenCover.{0, 0} Y U) fun i => ?_
  rcases i with ⟨_ | _⟩
  · change LocallyQuasiFinite (Limits.coprod.inl ≫ fMorph)
    rw [fMorph, Limits.coprod.inl_desc]; infer_instance
  · change LocallyQuasiFinite (Limits.coprod.inr ≫ fMorph)
    rw [fMorph, Limits.coprod.inr_desc]; infer_instance

lemma fMorph_locallyOfFiniteType : LocallyOfFiniteType fMorph := by
  have : IsZariskiLocalAtSource (@LocallyOfFiniteType.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover (coprodOpenCover.{0, 0} Y U) fun i => ?_
  rcases i with ⟨_ | _⟩
  · change LocallyOfFiniteType (Limits.coprod.inl ≫ fMorph)
    rw [fMorph, Limits.coprod.inl_desc]; infer_instance
  · change LocallyOfFiniteType (Limits.coprod.inr ≫ fMorph)
    rw [fMorph, Limits.coprod.inr_desc]; infer_instance

lemma fMorph_isAffineHom : IsAffineHom fMorph := by
  have : IsProper yMorph := yMorph_isProper
  have : IsSeparated yMorph := inferInstance
  have : IsClosedImmersion (pullback.diagonal yMorph) := inferInstance
  have : IsAffineHom (pullback.diagonal yMorph) := inferInstance
  have hU_aff : IsAffineOpen U_open :=
    Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X 1) hX1_deg Nat.zero_lt_one
  refine ⟨fun W hW => ?_⟩
  change IsAffine (fMorph ⁻¹ᵁ W : Scheme.{0})
  have hWU : IsAffineOpen (U_open ⊓ W) :=
    (isAffineHom_diagonal_iff (f := yMorph)).mp inferInstance ⊤ (isAffineOpen_top Sℂ)
      U_open (by simp) W (by simp) hU_aff hW
  have hUinv_aff : IsAffineOpen (U_open.ι ⁻¹ᵁ W) := by
    have himg : U_open.ι ''ᵁ (U_open.ι ⁻¹ᵁ W) = U_open ⊓ W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion U_open.ι, himg]
    exact hWU
  let Z₀ : X.Opens := fMorph ⁻¹ᵁ W
  let Z : Scheme.{0} := Z₀
  let i₁ : (W : Scheme.{0}) ⟶ Z :=
    IsOpenImmersion.lift Z₀.ι (W.ι ≫ Limits.coprod.inl) (by
      rintro _ ⟨p, rfl⟩
      refine ⟨⟨_, ?_⟩, rfl⟩
      change (Limits.coprod.inl ≫ fMorph).base (W.ι.base p) ∈ W
      rw [fMorph, Limits.coprod.inl_desc]
      exact p.2)
  let i₂ : (U_open.ι ⁻¹ᵁ W : Scheme.{0}) ⟶ Z :=
    IsOpenImmersion.lift Z₀.ι ((U_open.ι ⁻¹ᵁ W).ι ≫ Limits.coprod.inr) (by
      rintro _ ⟨p, rfl⟩
      refine ⟨⟨_, ?_⟩, rfl⟩
      change (Limits.coprod.inr ≫ fMorph).base ((U_open.ι ⁻¹ᵁ W).ι.base p) ∈ W
      rw [fMorph, Limits.coprod.inr_desc, ← Scheme.Hom.comp_apply]
      exact p.2)
  have hfac₁ : i₁ ≫ Z₀.ι = W.ι ≫ Limits.coprod.inl := IsOpenImmersion.lift_fac _ _ _
  have hfac₂ : i₂ ≫ Z₀.ι = (U_open.ι ⁻¹ᵁ W).ι ≫ Limits.coprod.inr :=
    IsOpenImmersion.lift_fac _ _ _
  have hi₁ : IsOpenImmersion i₁ := by
    have : IsOpenImmersion (i₁ ≫ Z₀.ι) := hfac₁ ▸ inferInstance
    exact IsOpenImmersion.of_comp i₁ Z₀.ι
  have hi₂ : IsOpenImmersion i₂ := by
    have : IsOpenImmersion (i₂ ≫ Z₀.ι) := hfac₂ ▸ inferInstance
    exact IsOpenImmersion.of_comp i₂ Z₀.ι
  have hc : IsColimit (BinaryCofan.mk i₁ i₂) := by
    refine (nonempty_isColimit_binaryCofanMk_of_isCompl i₁ i₂ ?_).some
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · ext p
      change (∃ a : (W : Scheme.{0}), i₁.base a = p) ∧
        (∃ b : (U_open.ι ⁻¹ᵁ W : Scheme.{0}), i₂.base b = p) ↔ False
      refine ⟨?_, False.elim⟩
      rintro ⟨⟨a, rfl⟩, ⟨b, hab⟩⟩
      have h1 := congr_arg Z₀.ι.base hab
      change (i₂ ≫ Z₀.ι).base b = (i₁ ≫ Z₀.ι).base a at h1
      rw [hfac₁, hfac₂] at h1
      exact @inl_ne_inr Y U (W.ι.base a) ((U_open.ι ⁻¹ᵁ W).ι.base b) h1.symm
    · ext ⟨p, hp⟩
      change (∃ a : (W : Scheme.{0}), i₁.base a = ⟨p, hp⟩) ∨
        (∃ b : (U_open.ι ⁻¹ᵁ W : Scheme.{0}), i₂.base b = ⟨p, hp⟩) ↔ True
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      obtain ⟨q | q, rfl⟩ := (coprodMk Y U).surjective p
      · left
        have hq : q ∈ W := by
          change (coprodMk Y U) (Sum.inl q) ∈ Z₀ at hp
          rw [coprodMk_inl] at hp
          change (Limits.coprod.inl ≫ fMorph).base q ∈ W at hp
          rw [fMorph, Limits.coprod.inl_desc] at hp
          exact hp
        let x : (W : Scheme.{0}) := ⟨q, hq⟩
        refine ⟨x, Z₀.ι.isOpenEmbedding.injective ?_⟩
        rw [← Scheme.Hom.comp_apply i₁ Z₀.ι x, hfac₁, Scheme.Hom.comp_apply]
        change (Limits.coprod.inl : Y ⟶ X).base q = (coprodMk Y U) (Sum.inl q)
        exact (@coprodMk_inl Y U q).symm
      · right
        have hq : q ∈ U_open.ι ⁻¹ᵁ W := by
          change (coprodMk Y U) (Sum.inr q) ∈ Z₀ at hp
          rw [coprodMk_inr] at hp
          change (Limits.coprod.inr ≫ fMorph).base q ∈ W at hp
          rw [fMorph, Limits.coprod.inr_desc] at hp
          exact hp
        let x : (U_open.ι ⁻¹ᵁ W : Scheme.{0}) := ⟨q, hq⟩
        refine ⟨x, Z₀.ι.isOpenEmbedding.injective ?_⟩
        rw [← Scheme.Hom.comp_apply i₂ Z₀.ι x, hfac₂, Scheme.Hom.comp_apply]
        change (Limits.coprod.inr : U ⟶ X).base q = (coprodMk Y U) (Sum.inr q)
        exact (@coprodMk_inr Y U q).symm
  have eZ : (W : Scheme.{0}) ⨿ (U_open.ι ⁻¹ᵁ W : Scheme.{0}) ≅ Z :=
    (coprodIsCoprod _ _).coconePointUniqueUpToIso hc
  let R₁ : Type 0 := Γ(Y, W)
  let R₂ : Type 0 := Γ(U, U_open.ι ⁻¹ᵁ W)
  have eSpec : (W : Scheme.{0}) ⨿ (U_open.ι ⁻¹ᵁ W : Scheme.{0}) ≅
      Scheme.Spec.obj (op (CommRingCat.of (R₁ × R₂))) :=
    Limits.coprod.mapIso hW.isoSpec hUinv_aff.isoSpec ≪≫
      asIso (coprodSpec R₁ R₂)
  exact IsAffine.of_isIso (eZ.symm ≪≫ eSpec).hom

lemma xMorph_isSeparated : IsSeparated xMorph := by
  have : IsProper yMorph := yMorph_isProper
  have : IsAffineHom fMorph := fMorph_isAffineHom
  change IsSeparated (fMorph ≫ yMorph)
  infer_instance

lemma xMorph_quasiCompact : QuasiCompact xMorph := by
  have : IsProper yMorph := yMorph_isProper
  have : IsAffineHom fMorph := fMorph_isAffineHom
  change QuasiCompact (fMorph ≫ yMorph)
  infer_instance

lemma xMorph_locallyOfFiniteType : LocallyOfFiniteType xMorph := by
  have : IsProper yMorph := yMorph_isProper
  have : LocallyOfFiniteType fMorph := fMorph_locallyOfFiniteType
  change LocallyOfFiniteType (fMorph ≫ yMorph)
  infer_instance

abbrev LR : Type := LaurentPolynomial ℂ
abbrev DLR : Type := DualNumber LR

lemma laurent_mul_coeff_zero (p q : LR) (N : ℕ)
    (hp : ∀ i : ℤ, i < 0 → p.coeff i = 0)
    (hq : ∀ j : ℤ, j < -(N : ℤ) → q.coeff j = 0) :
    ∀ k : ℤ, k < -(N : ℤ) → (p * q).coeff k = 0 := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  dsimp only
  split_ifs with hxy
  · by_cases hx0 : x < 0
    · rw [hp x hx0, zero_mul]
    · by_cases hy0 : y < -(N : ℤ)
      · rw [hq y hy0, mul_zero]
      · omega
  · rfl

def dToDlr : D →+* DLR where
  toFun x := TrivSqZeroExt.inl (LaurentPolynomial.C x.fst) +
    TrivSqZeroExt.inr (LaurentPolynomial.C x.snd)
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · simp [TrivSqZeroExt.fst_mul]
    · simp [add_comm]

def evalA : A →+* DLR :=
  MvPolynomial.eval₂Hom dToDlr
    (Fin.cases (1 : DLR) (fun _ => TrivSqZeroExt.inl (LaurentPolynomial.T 1)))

lemma evalA_X0 : evalA (MvPolynomial.X (0 : Fin 2)) = (1 : DLR) := by
  simp [evalA]

lemma evalA_X1 : evalA (MvPolynomial.X (1 : Fin 2)) =
    (TrivSqZeroExt.inl (LaurentPolynomial.T 1) : DLR) := by
  simp [evalA]
  rfl

lemma evalA_X01 : evalA (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) =
    (TrivSqZeroExt.inl (LaurentPolynomial.T 1) : DLR) := by
  rw [map_mul, evalA_X0, evalA_X1, one_mul]

lemma isUnit_evalA_X01 : IsUnit (evalA (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)) := by
  rw [evalA_X01]
  refine ⟨⟨TrivSqZeroExt.inl (LaurentPolynomial.T 1),
    TrivSqZeroExt.inl (LaurentPolynomial.T (-1)), ?_, ?_⟩, rfl⟩
  · rw [TrivSqZeroExt.inl_mul_inl, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, TrivSqZeroExt.inl_one]
  · rw [TrivSqZeroExt.inl_mul_inl, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, TrivSqZeroExt.inl_one]

def evalLoc : Localization (Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : A)) →+* DLR :=
  IsLocalization.lift (M := Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : A))
    (g := evalA) (fun ⟨z, hz⟩ => by
      obtain ⟨n, rfl⟩ := hz
      rw [map_pow]
      exact isUnit_evalA_X01.pow n)

def psi : Away 𝒜 (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) →+* DLR where
  toFun z := evalLoc z.val
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by rw [HomogeneousLocalization.val_add, map_add]
  map_mul' x y := by rw [HomogeneousLocalization.val_mul, map_mul]

lemma evalA_nonneg (p : A) :
    ∀ k : ℤ, k < 0 → (evalA p).fst.coeff k = 0 ∧ (evalA p).snd.coeff k = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro k hk
    have hC : evalA (MvPolynomial.C c) = dToDlr c := MvPolynomial.eval₂Hom_C _ _ _
    rw [hC]
    simp only [dToDlr, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      LaurentPolynomial.C_apply]
    have hne : k ≠ 0 := ne_of_lt hk
    simp [hne]
  | add p q hp hq =>
    intro k hk
    rw [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
    exact ⟨by change (evalA p).fst.coeff k + (evalA q).fst.coeff k = 0
              rw [(hp k hk).1, (hq k hk).1, add_zero],
           by change (evalA p).snd.coeff k + (evalA q).snd.coeff k = 0
              rw [(hp k hk).2, (hq k hk).2, add_zero]⟩
  | mul_X p i hp =>
    intro k hk
    fin_cases i
    · change (evalA (p * MvPolynomial.X 0)).fst.coeff k = 0 ∧
        (evalA (p * MvPolynomial.X 0)).snd.coeff k = 0
      rw [map_mul, evalA_X0, mul_one]
      exact hp k hk
    · change (evalA (p * MvPolynomial.X 1)).fst.coeff k = 0 ∧
        (evalA (p * MvPolynomial.X 1)).snd.coeff k = 0
      rw [map_mul, evalA_X1]
      have hmul1 : (evalA p * (TrivSqZeroExt.inl (LaurentPolynomial.T 1) : DLR)).fst =
          (evalA p).fst * LaurentPolynomial.T 1 := by
        rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]
      have hmul2 : (evalA p * (TrivSqZeroExt.inl (LaurentPolynomial.T 1) : DLR)).snd =
          (evalA p).snd * LaurentPolynomial.T 1 := by
        rw [DualNumber.snd_mul, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, mul_zero, zero_add]
      rw [hmul1, hmul2]
      have hT : ∀ j : ℤ, j < 0 → (LaurentPolynomial.T (1 : ℤ) : LR).coeff j = 0 := by
        intro j hj
        rw [LaurentPolynomial.T_apply]
        simp [show (1 : ℤ) ≠ j by omega]
      exact ⟨laurent_mul_coeff_zero _ _ 0 (fun i hi => (hp i hi).1) hT k (by simpa using hk),
        laurent_mul_coeff_zero _ _ 0 (fun i hi => (hp i hi).2) hT k (by simpa using hk)⟩

lemma psi_awayMap_eq (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • 1)) :
    psi (awayMap 𝒜 hX1_deg rfl (Away.mk 𝒜 hX0_deg n a ha)) = evalA a := by
  rw [awayMap_mk]
  change evalLoc (Away.mk 𝒜 hX01_deg n (a * MvPolynomial.X 1 ^ n) _).val = evalA a
  rw [Away.val_mk, Localization.mk_eq_mk']
  refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
  change evalA (a * MvPolynomial.X 1 ^ n) =
    evalA ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ n) * evalA a
  rw [map_mul, map_pow, map_pow, evalA_X01, evalA_X1, mul_comm]

lemma psi_awayMap_nonneg (r : Away 𝒜 (MvPolynomial.X 0)) :
    ∀ k : ℤ, k < 0 →
      (psi (awayMap 𝒜 hX1_deg rfl r)).fst.coeff k = 0 ∧
      (psi (awayMap 𝒜 hX1_deg rfl r)).snd.coeff k = 0 := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hX0_deg r
  rw [psi_awayMap_eq n a ha]
  exact evalA_nonneg a

def commRingProdFan (R S : CommRingCat.{0}) : BinaryFan R S :=
  BinaryFan.mk (P := CommRingCat.of (R × S))
    (CommRingCat.ofHom (RingHom.fst R S))
    (CommRingCat.ofHom (RingHom.snd R S))

def commRingProdIsLimit (R S : CommRingCat.{0}) : IsLimit (commRingProdFan R S) :=
  BinaryFan.isLimitMk
    (fun s => CommRingCat.ofHom ((s.π.app ⟨WalkingPair.left⟩).hom.prod
      (s.π.app ⟨WalkingPair.right⟩).hom))
    (fun _ => rfl)
    (fun _ => rfl)
    (fun s m h₁ h₂ => by
      ext x
      · exact congr_arg (fun φ : s.pt ⟶ R => φ.hom x) h₁
      · exact congr_arg (fun φ : s.pt ⟶ S => φ.hom x) h₂)

def commRingProdIso (R S : CommRingCat.{0}) : R ⨯ S ≅ CommRingCat.of (R × S) :=
  (limit.isLimit _).conePointUniqueUpToIso (commRingProdIsLimit R S)

@[simp]
lemma commRingProdIso_hom_snd (R S : CommRingCat.{0}) :
    (commRingProdIso R S).hom ≫ CommRingCat.ofHom (RingHom.snd R S) = Limits.prod.snd :=
  (limit.isLimit _).conePointUniqueUpToIso_hom_comp (commRingProdIsLimit R S) ⟨WalkingPair.right⟩

abbrev UV_open : Y.Opens := Proj.basicOpen 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1)

lemma opensRange_inf_eq : U_open.ι.opensRange ⊓ V_open = UV_open := by
  rw [Scheme.Opens.opensRange_ι, inf_comm, ← Proj.basicOpen_mul]

lemma preimage_inr_fMorph_eq :
    (Limits.coprod.inr : U ⟶ X) ⁻¹ᵁ (fMorph ⁻¹ᵁ V_open) = U_open.ι ⁻¹ᵁ V_open := by
  have hcomp : (Limits.coprod.inr : U ⟶ X) ≫ fMorph = U_open.ι := Limits.coprod.inr_desc _ _
  ext p
  change (Limits.coprod.inr : U ⟶ X).base p ∈ fMorph ⁻¹ᵁ V_open ↔ p ∈ U_open.ι ⁻¹ᵁ V_open
  rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hcomp]

def gammaUtoAwayIso :
    Γ(U, (Limits.coprod.inr : U ⟶ X) ⁻¹ᵁ (fMorph ⁻¹ᵁ V_open)) ≅
      CommRingCat.of (Away 𝒜 (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)) :=
  U.presheaf.mapIso (eqToIso preimage_inr_fMorph_eq.symm).op ≪≫
    IsOpenImmersion.ΓIso U_open.ι V_open ≪≫
    Y.presheaf.mapIso (eqToIso opensRange_inf_eq.symm).op ≪≫
    (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1) hX01_deg (by norm_num)).symm

def eRing :
    Γ(X, fMorph ⁻¹ᵁ V_open) ≅
      CommRingCat.of (Γ(Y, (Limits.coprod.inl : Y ⟶ X) ⁻¹ᵁ (fMorph ⁻¹ᵁ V_open)) ×
        Away 𝒜 (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)) :=
  Scheme.coprodPresheafObjIso (fMorph ⁻¹ᵁ V_open) ≪≫
    Limits.prod.mapIso (Iso.refl _) gammaUtoAwayIso ≪≫
    commRingProdIso _ _

def pi2 : Γ(X, fMorph ⁻¹ᵁ V_open) →+* Away 𝒜 (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) :=
  (RingHom.snd _ _).comp eRing.hom.hom

def rho : Γ(X, fMorph ⁻¹ᵁ V_open) →+* DLR := psi.comp pi2

lemma pi2_fApp (r : Γ(Y, V_open)) :
    pi2 (fMorph.app V_open r) =
      awayMap 𝒜 hX1_deg rfl ((Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X 0) hX0_deg (by norm_num)).inv r) := by
  have hpi2 : CommRingCat.ofHom pi2 =
      eRing.hom ≫ CommRingCat.ofHom (RingHom.snd _ _) := rfl
  have hf : fMorph.app V_open ≫ CommRingCat.ofHom pi2 =
      (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X 0) hX0_deg (by norm_num)).inv ≫
        CommRingCat.ofHom (awayMap 𝒜 hX1_deg rfl) := by
    rw [hpi2, eRing, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
      commRingProdIso_hom_snd, Limits.prod.mapIso_hom, Limits.prod.map_snd,
      ← Category.assoc _ Limits.prod.snd gammaUtoAwayIso.hom,
      Scheme.coprodPresheafObjIso_hom_snd]
    have hcomp : (Limits.coprod.inr : U ⟶ X) ≫ fMorph = U_open.ι := Limits.coprod.inr_desc _ _
    have happ : (fMorph.app V_open ≫ (Limits.coprod.inr : U ⟶ X).app (fMorph ⁻¹ᵁ V_open)) ≫
        U.presheaf.map (eqToHom preimage_inr_fMorph_eq.symm).op = U_open.ι.app V_open := by
      rw [← Scheme.Hom.comp_app, Scheme.Hom.congr_app hcomp V_open]
      erw [Category.assoc, ← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
        op_id, U.presheaf.map_id, Category.comp_id]
    simp only [gammaUtoAwayIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom,
      Iso.symm_hom, eqToIso.hom]
    rw [← Category.assoc, ← Category.assoc]
    erw [happ]
    rw [IsOpenImmersion.app_ΓIso_hom_assoc]
    have hnat : Y.presheaf.map (homOfLE inf_le_right).op ≫
        Y.presheaf.map (eqToHom opensRange_inf_eq.symm).op =
        Y.presheaf.map (homOfLE (Proj.basicOpen_mono _ _ _ ⟨_, rfl⟩)).op := by
      rw [← Functor.map_comp, ← op_comp]
      rfl
    rw [← Category.assoc, hnat, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (Proj.awayMap_awayToSection 𝒜 hX1_deg rfl).symm
  exact ConcreteCategory.congr_hom hf r

lemma rho_fApp_nonneg (r : Γ(Y, V_open)) :
    ∀ k : ℤ, k < 0 →
      (rho (fMorph.app V_open r)).fst.coeff k = 0 ∧
      (rho (fMorph.app V_open r)).snd.coeff k = 0 := by
  intro k hk
  rw [rho, RingHom.comp_apply, pi2_fApp]
  exact psi_awayMap_nonneg _ k hk

lemma deg_u_num (n : ℕ) :
    (MvPolynomial.C DualNumber.eps * MvPolynomial.X (0 : Fin 2) ^ (2 * n) : A) ∈
      𝒜 (n • 2) := by
  have h0 : MvPolynomial.C (DualNumber.eps : D) ∈ 𝒜 0 := mem_degZero_C _
  have h1 : (MvPolynomial.X (0 : Fin 2) ^ (2 * n) : A) ∈ 𝒜 ((2 * n) • 1) :=
    SetLike.pow_mem_graded (2 * n) hX0_deg
  have hdeg : 0 + (2 * n) • (1 : ℕ) = n • 2 := by simp [mul_comm]
  rw [← hdeg]
  exact SetLike.GradedMul.mul_mem h0 h1

def uElt (n : ℕ) : Away 𝒜 (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) :=
  Away.mk 𝒜 hX01_deg n (MvPolynomial.C DualNumber.eps * MvPolynomial.X 0 ^ (2 * n)) (deg_u_num n)

lemma uElt_sq (n : ℕ) : uElt n ^ 2 = 0 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_pow, HomogeneousLocalization.val_zero]
  have heps : (DualNumber.eps : D) ^ 2 = 0 := DualNumber.eps_pow_two
  have hnum : (MvPolynomial.C (DualNumber.eps : D) * MvPolynomial.X (0 : Fin 2) ^ (2 * n)) ^ 2 = 0 := by
    rw [mul_pow, ← map_pow, heps, map_zero, zero_mul]
  simp only [uElt, Away.val_mk, Localization.mk_pow, SubmonoidClass.mk_pow, hnum]
  have hm : ((MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : A) ^ n) ^ 2 ∈
      Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : A) :=
    ⟨n * 2, pow_mul _ n 2⟩
  exact Localization.mk_zero ⟨_, hm⟩

lemma psi_uElt (n : ℕ) : psi (uElt n) = TrivSqZeroExt.inr (LaurentPolynomial.T (-(n : ℤ))) := by
  change evalLoc (uElt n).val = _
  rw [uElt, Away.val_mk, Localization.mk_eq_mk']
  refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
  have hC : evalA (MvPolynomial.C DualNumber.eps) = dToDlr DualNumber.eps :=
    MvPolynomial.eval₂Hom_C _ _ _
  rw [map_mul, map_pow, hC, evalA_X0, one_pow, mul_one, map_pow, evalA_X01]
  have hpow : (TrivSqZeroExt.inl (LaurentPolynomial.T (1 : ℤ)) : DLR) ^ n =
      TrivSqZeroExt.inl (LaurentPolynomial.T (n : ℤ)) := by
    induction n with
    | zero => simp [TrivSqZeroExt.inl_one, LaurentPolynomial.T_zero]
    | succ m ih =>
      rw [pow_succ, ih, TrivSqZeroExt.inl_mul_inl, ← LaurentPolynomial.T_add]
      simp [Nat.cast_succ]
  rw [hpow]
  apply TrivSqZeroExt.ext
  · simp [dToDlr, DualNumber.fst_eps, TrivSqZeroExt.fst_mul]
  · rw [DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, mul_zero, add_zero,
      ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    simp [dToDlr, DualNumber.fst_eps, DualNumber.snd_eps]

def wElt (n : ℕ) : Γ(X, fMorph ⁻¹ᵁ V_open) :=
  eRing.inv (0, uElt n)

lemma wElt_sq (n : ℕ) : wElt n ^ 2 = 0 := by
  rw [wElt, ← map_pow]
  have hsq : ((0, uElt n) : Γ(Y, (Limits.coprod.inl : Y ⟶ X) ⁻¹ᵁ (fMorph ⁻¹ᵁ V_open)) ×
      Away 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1)) ^ 2 = 0 := by
    ext <;> simp [uElt_sq n]
  rw [hsq, map_zero]

lemma wElt_integral (n : ℕ) :
    letI : Algebra Γ(Y, V_open) Γ(X, fMorph ⁻¹ᵁ V_open) := (fMorph.app V_open).hom.toAlgebra
    IsIntegral Γ(Y, V_open) (wElt n) := by
  letI : Algebra Γ(Y, V_open) Γ(X, fMorph ⁻¹ᵁ V_open) := (fMorph.app V_open).hom.toAlgebra
  refine ⟨Polynomial.X ^ 2, Polynomial.monic_X_pow 2, ?_⟩
  simp [wElt_sq n]

lemma rho_wElt_snd_coeff (n : ℕ) :
    (rho (wElt n)).snd.coeff (-(n : ℤ)) = 1 := by
  have hpi2 : pi2 (wElt n) = uElt n := by
    change (RingHom.snd _ _) ((eRing.inv ≫ eRing.hom) (0, uElt n)) = uElt n
    rw [eRing.inv_hom_id]
    rfl
  rw [rho, RingHom.comp_apply, hpi2, psi_uElt, TrivSqZeroExt.snd_inr, LaurentPolynomial.T_apply]
  simp

lemma not_finite_integralClosure :
    letI : Algebra Γ(Y, V_open) Γ(X, fMorph ⁻¹ᵁ V_open) := (fMorph.app V_open).hom.toAlgebra
    ¬ Module.Finite Γ(Y, V_open) (integralClosure Γ(Y, V_open) Γ(X, fMorph ⁻¹ᵁ V_open)) := by
  letI : Algebra Γ(Y, V_open) Γ(X, fMorph ⁻¹ᵁ V_open) := (fMorph.app V_open).hom.toAlgebra
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  classical
  let exps : Finset ℤ :=
    s.biUnion fun g => (rho g.1).fst.coeff.support ∪ (rho g.1).snd.coeff.support
  let N : ℕ := exps.sup Int.natAbs
  let M : Submodule Γ(Y, V_open) (integralClosure Γ(Y, V_open) Γ(X, fMorph ⁻¹ᵁ V_open)) :=
    { carrier := {x | ∀ k : ℤ, k < -(N : ℤ) →
        (rho x.1).fst.coeff k = 0 ∧ (rho x.1).snd.coeff k = 0}
      zero_mem' := by intro k _; simp
      add_mem' := by
        intro a b ha hb k hk
        change (rho (a.1 + b.1)).fst.coeff k = 0 ∧ (rho (a.1 + b.1)).snd.coeff k = 0
        rw [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
        exact ⟨by change (rho a.1).fst.coeff k + (rho b.1).fst.coeff k = 0
                  rw [(ha k hk).1, (hb k hk).1, add_zero],
               by change (rho a.1).snd.coeff k + (rho b.1).snd.coeff k = 0
                  rw [(ha k hk).2, (hb k hk).2, add_zero]⟩
      smul_mem' := by
        intro r x hx k hk
        change (rho (fMorph.app V_open r * x.1)).fst.coeff k = 0 ∧
          (rho (fMorph.app V_open r * x.1)).snd.coeff k = 0
        rw [map_mul, TrivSqZeroExt.fst_mul, DualNumber.snd_mul]
        constructor
        · exact laurent_mul_coeff_zero _ _ N (fun i hi => (rho_fApp_nonneg r i hi).1)
            (fun j hj => (hx j hj).1) k hk
        · change ((rho (fMorph.app V_open r)).fst * (rho x.1).snd +
            (rho (fMorph.app V_open r)).snd * (rho x.1).fst).coeff k = 0
          change ((rho (fMorph.app V_open r)).fst * (rho x.1).snd).coeff k +
            ((rho (fMorph.app V_open r)).snd * (rho x.1).fst).coeff k = 0
          rw [laurent_mul_coeff_zero _ _ N (fun i hi => (rho_fApp_nonneg r i hi).1)
              (fun j hj => (hx j hj).2) k hk,
            laurent_mul_coeff_zero _ _ N (fun i hi => (rho_fApp_nonneg r i hi).2)
              (fun j hj => (hx j hj).1) k hk, add_zero] }
  have hsM : ∀ g ∈ s, g ∈ M := by
    intro g hg k hk
    constructor
    · by_contra hne
      have hmem : k ∈ (rho g.1).fst.coeff.support := Finsupp.mem_support_iff.mpr hne
      have hle1 : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs)
        (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_union_left _ hmem⟩)
      omega
    · by_contra hne
      have hmem : k ∈ (rho g.1).snd.coeff.support := Finsupp.mem_support_iff.mpr hne
      have hle2 : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs)
        (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_union_right _ hmem⟩)
      omega
  have htopM : (⊤ : Submodule Γ(Y, V_open)
      (integralClosure Γ(Y, V_open) Γ(X, fMorph ⁻¹ᵁ V_open))) ≤ M := by
    rw [← hs, Submodule.span_le]
    intro g hg
    exact hsM g hg
  let wObj : integralClosure Γ(Y, V_open) Γ(X, fMorph ⁻¹ᵁ V_open) :=
    ⟨wElt (N + 1), wElt_integral (N + 1)⟩
  have hwM : wObj ∈ M := htopM trivial
  have h0 := (hwM (-((N + 1 : ℕ) : ℤ)) (by omega)).2
  have h1 := rho_wElt_snd_coeff (N + 1)
  change (rho (wElt (N + 1))).snd.coeff (-((N + 1 : ℕ) : ℤ)) = 0 at h0
  rw [h1] at h0
  exact one_ne_zero h0

theorem main : ¬ (type_of% @OMA.S_mo_137600.main) := by
  intro h
  have : IsSeparated xMorph := xMorph_isSeparated
  have : QuasiCompact xMorph := xMorph_quasiCompact
  have : LocallyOfFiniteType xMorph := xMorph_locallyOfFiniteType
  have : IsProper yMorph := yMorph_isProper
  have : IsAffineHom fMorph := fMorph_isAffineHom
  have : QuasiCompact fMorph := inferInstance
  have : LocallyQuasiFinite fMorph := fMorph_locallyQuasiFinite
  have : Etale fMorph := fMorph_etale
  have : Smooth fMorph := inferInstance
  have hV_aff : IsAffineOpen V_open :=
    Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X 0) hX0_deg Nat.zero_lt_one
  exact not_finite_integralClosure (h ℂ X Y xMorph yMorph fMorph rfl
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance fMorph_surj inferInstance V_open hV_aff)

end
end OMA_mo_137600_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137600.main) :=
  OMA_mo_137600_Proof.main
