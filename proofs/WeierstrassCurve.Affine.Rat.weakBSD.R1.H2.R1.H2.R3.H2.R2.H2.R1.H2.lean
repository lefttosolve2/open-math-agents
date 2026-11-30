-- Author: @thijsmissiaen
-- Agent: antigravity
-- Model: Gemini 4 Neon

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1

/-!
Construction of a complex-multiplication automorphism `i : S ≃+ S` with `i (i x) = -x`
on the Tate–Shafarevich group `S` of `y² = x³ + z x` over `ℚ(ζ₄)`.
-/

namespace OMA.H2Proof

open CategoryTheory WeierstrassCurve WeierstrassCurve.Affine ContinuousCohomology

universe u v

private lemma resolutionMap_neg {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f : TopRep.res φ X ⟶ Y) (i : ℕ) :
    resolutionMap φ (-f) i = -resolutionMap φ f i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [resolutionMap_succ, resolutionMap_succ, ih]
    ext F x
    rfl

private lemma cochainsMap_neg {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f : TopRep.res φ X ⟶ Y) :
    cochainsMap φ (-f) = -cochainsMap φ f := by
  ext i : 1
  apply ConcreteCategory.hom_ext
  intro v
  exact Subtype.ext (congr($(resolutionMap_neg φ f (i + 1)).hom v.1))

private lemma contCohomology_map_neg {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f : TopRep.res φ X ⟶ Y) (n : ℕ) :
    ContinuousCohomology.map φ (-f) n = -ContinuousCohomology.map φ f n := by
  change (HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) n).map
      (cochainsMap φ (-f)) =
    -(HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) n).map
      (cochainsMap φ f)
  rw [cochainsMap_neg, Functor.map_neg]

private lemma map_comm_res {G H : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {A : TopRep ℤ G} (φ : A ⟶ A) (g : H →ₜ* G) (n : ℕ) :
    CategoryStruct.comp
        (ContinuousCohomology.map (X := A) (Y := A) (ContinuousMonoidHom.id G) φ n)
        (ContinuousCohomology.map g (𝟙 (TopRep.res g.toMonoidHom A)) n) =
    CategoryStruct.comp
        (ContinuousCohomology.map g (𝟙 (TopRep.res g.toMonoidHom A)) n)
        (ContinuousCohomology.map (X := TopRep.res g.toMonoidHom A) (Y := TopRep.res g.toMonoidHom A)
          (ContinuousMonoidHom.id H) ((TopRep.resFunctor g.toMonoidHom).map φ) n) := by
  have hL := ContinuousCohomology.map_comp (X := A) (Y := A) (Z := TopRep.res g.toMonoidHom A)
    (ContinuousMonoidHom.id G) g φ (𝟙 (TopRep.res g.toMonoidHom A)) n
  have hR := ContinuousCohomology.map_comp (X := A) (Y := TopRep.res g.toMonoidHom A)
    (Z := TopRep.res g.toMonoidHom A) g (ContinuousMonoidHom.id H)
    (𝟙 (TopRep.res g.toMonoidHom A)) ((TopRep.resFunctor g.toMonoidHom).map φ) n
  rw [← hL, ← hR]
  rfl

private lemma mem_tateShafarevich_of_endo {K : Type u} [Field K] {V : Type v}
    (f : V → Type u) [∀ w, Field (f w)] [∀ w, Algebra K (f w)]
    {A : TopRep ℤ (Field.absoluteGaloisGroup K)} (φ : A ⟶ A) (n : ℕ)
    {x : continuousCohomology n A} (hx : x ∈ ContinuousCohomology.tateShafarevich f A n) :
    (ContinuousCohomology.map (X := A) (Y := A) (ContinuousMonoidHom.id _) φ n).hom x ∈
      ContinuousCohomology.tateShafarevich f A n := by
  rw [ContinuousCohomology.mem_tateShafarevich] at hx ⊢
  intro w
  let g := Field.absoluteGaloisGroup.map (algebraMap K (f w))
  have hcomm := map_comm_res φ g n
  have h1 : (ContinuousCohomology.map g (𝟙 (TopRep.res g.toMonoidHom A)) n).hom
      ((ContinuousCohomology.map (X := A) (Y := A) (ContinuousMonoidHom.id _) φ n).hom x) =
    (ContinuousCohomology.map (X := TopRep.res g.toMonoidHom A) (Y := TopRep.res g.toMonoidHom A)
      (ContinuousMonoidHom.id _) ((TopRep.resFunctor g.toMonoidHom).map φ) n).hom
      ((ContinuousCohomology.map g (𝟙 (TopRep.res g.toMonoidHom A)) n).hom x) := by
    exact congr($(hcomm).hom x)
  exact h1.trans ((congr_arg _ (hx w)).trans (map_zero _))

private lemma map_id_comp_self {G : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A : TopRep ℤ G} (φ : A ⟶ A) (hφ : CategoryStruct.comp φ φ = -𝟙 A) (n : ℕ) :
    CategoryStruct.comp
        (ContinuousCohomology.map (X := A) (Y := A) (ContinuousMonoidHom.id G) φ n)
        (ContinuousCohomology.map (X := A) (Y := A) (ContinuousMonoidHom.id G) φ n) =
      -𝟙 (continuousCohomology n A) := by
  have hmc := ContinuousCohomology.map_comp (X := A) (Y := A) (Z := A)
    (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) φ φ n
  have h1 : ContinuousCohomology.map (X := A) (Y := A)
      ((ContinuousMonoidHom.id G).comp (ContinuousMonoidHom.id G))
      (CategoryStruct.comp ((TopRep.resFunctor (ContinuousMonoidHom.id G : G →* G)).map φ) φ) n =
      ContinuousCohomology.map (X := A) (Y := A) (ContinuousMonoidHom.id G) (-𝟙 A) n :=
    congrArg (fun f : A ⟶ A =>
      ContinuousCohomology.map (X := A) (Y := A) (ContinuousMonoidHom.id G) f n) hφ
  exact hmc.symm.trans (h1.trans ((contCohomology_map_neg (X := A) (Y := A)
    (ContinuousMonoidHom.id G) (𝟙 A) n).trans
    (congrArg Neg.neg (ContinuousCohomology.map_id A n))))

private lemma exists_aut_of_galoisRep_endo {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve.Affine K)
    (φ : W.galoisRepresentation ⟶ W.galoisRepresentation)
    (hφ_sq : CategoryStruct.comp φ φ = -𝟙 W.galoisRepresentation) :
    ∃ i : W.tateShafarevich ≃+ W.tateShafarevich,
      ∀ x : W.tateShafarevich, i (i x) = -x := by
  let I := ContinuousCohomology.map (X := W.galoisRepresentation) (Y := W.galoisRepresentation)
    (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) φ 1
  have hI_sq : CategoryStruct.comp I I = -𝟙 (continuousCohomology 1 W.galoisRepresentation) :=
    map_id_comp_self φ hφ_sq 1
  have hI_sq_apply : ∀ x : continuousCohomology 1 W.galoisRepresentation,
      I.hom (I.hom x) = -x := by
    intro x
    exact congr($(hI_sq).hom x)
  have hmem : ∀ x, x ∈ W.tateShafarevich → I.hom x ∈ W.tateShafarevich := by
    intro x hx
    exact ⟨mem_tateShafarevich_of_endo (fun v : NumberField.InfinitePlace K ↦ v.Completion)
        φ 1 hx.1,
      mem_tateShafarevich_of_endo
        (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) ↦
          v.adicCompletion K)
        φ 1 hx.2⟩
  refine ⟨{
    toFun := fun ⟨x, hx⟩ => ⟨I.hom x, hmem x hx⟩
    invFun := fun ⟨x, hx⟩ => ⟨-I.hom x, neg_mem (hmem x hx)⟩
    left_inv := fun ⟨x, hx⟩ => Subtype.ext (by
      show -I.hom (I.hom x) = x
      rw [hI_sq_apply, neg_neg])
    right_inv := fun ⟨x, hx⟩ => Subtype.ext (by
      show I.hom (-I.hom x) = x
      rw [map_neg, hI_sq_apply, neg_neg])
    map_add' := fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext (map_add I.hom x y)
  }, ?_⟩
  intro ⟨x, hx⟩
  exact Subtype.ext (hI_sq_apply x)

section PointCM

private lemma zeta_ne_zero {L : Type*} [Field L] (ζ : L) (hζ : ζ ^ 2 = -1) : ζ ≠ 0 := by
  intro h0
  rw [h0, zero_pow (by decide : 2 ≠ 0)] at hζ
  exact one_ne_zero (neg_eq_zero.mp hζ.symm)

private lemma equation_cm {L : Type*} [Field L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₆ : W.a₆ = 0)
    (ζ : L) (hζ : ζ ^ 2 = -1) {x y : L} (h : W.Equation x y) :
    W.Equation (-x) (ζ * y) := by
  rw [WeierstrassCurve.Affine.equation_iff, ha₁, ha₂, ha₃, ha₆] at h ⊢
  linear_combination y ^ 2 * hζ - h

private lemma nonsingular_cm {L : Type*} [Field L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₆ : W.a₆ = 0)
    (ζ : L) (hζ : ζ ^ 2 = -1) {x y : L} (h : W.Nonsingular x y) :
    W.Nonsingular (-x) (ζ * y) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at h ⊢
  refine ⟨equation_cm W ha₁ ha₂ ha₃ ha₆ ζ hζ h.1, ?_⟩
  rw [ha₁, ha₂, ha₃] at h ⊢
  rcases h.2 with hx | hy
  · left
    convert hx using 1
    ring
  · right
    have heq : 2 * (ζ * y) + 0 * (-x) + 0 = ζ * (2 * y + 0 * x + 0) := by ring
    rw [heq]
    exact mul_ne_zero (zeta_ne_zero ζ hζ) hy

private lemma slope_cm {L : Type*} [Field L] [DecidableEq L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (ζ : L) (hζ : ζ ^ 2 = -1) (x₁ x₂ y₁ y₂ : L) :
    W.slope (-x₁) (-x₂) (ζ * y₁) (ζ * y₂) = -ζ * W.slope x₁ x₂ y₁ y₂ := by
  have hζ0 : ζ ≠ 0 := zeta_ne_zero ζ hζ
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hy : y₁ = W.negY x₁ y₂
    · have hy' : ζ * y₁ = W.negY (-x₁) (ζ * y₂) := by
        simp only [WeierstrassCurve.Affine.negY, ha₁, ha₃] at hy ⊢
        linear_combination ζ * hy
      rw [WeierstrassCurve.Affine.slope_of_Y_eq rfl hy,
        WeierstrassCurve.Affine.slope_of_Y_eq rfl hy', mul_zero]
    · have hy' : ζ * y₁ ≠ W.negY (-x₁) (ζ * y₂) := by
        intro h
        apply hy
        simp only [WeierstrassCurve.Affine.negY, ha₁, ha₃] at h ⊢
        apply mul_left_cancel₀ hζ0
        linear_combination h
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
      simp only [WeierstrassCurve.Affine.negY, ha₁, ha₂, ha₃]
      have h2y_eq : y₁ - (-y₁ - 0 * x₁ - 0) = 2 * y₁ := by ring
      have h2y'_eq : ζ * y₁ - (-(ζ * y₁) - 0 * -x₁ - 0) = ζ * (2 * y₁) := by ring
      rw [h2y_eq, h2y'_eq]
      by_cases h2y : 2 * y₁ = 0
      · simp [h2y]
      · rw [div_eq_iff (mul_ne_zero hζ0 h2y)]
        have hinv : -ζ * ((3 * x₁ ^ 2 + 2 * 0 * x₁ + W.a₄ - 0 * y₁) / (2 * y₁)) *
            (ζ * (2 * y₁)) = -(ζ ^ 2) * (3 * x₁ ^ 2 + W.a₄) := by
          calc
            -ζ * ((3 * x₁ ^ 2 + 2 * 0 * x₁ + W.a₄ - 0 * y₁) / (2 * y₁)) * (ζ * (2 * y₁))
              = -(ζ ^ 2) * ((3 * x₁ ^ 2 + 2 * 0 * x₁ + W.a₄ - 0 * y₁) / (2 * y₁) * (2 * y₁)) := by
                ring
            _ = -(ζ ^ 2) * (3 * x₁ ^ 2 + W.a₄) := by
                rw [div_mul_cancel₀ _ h2y]
                ring
        rw [hinv, hζ]
        ring
  · have hx' : -x₁ ≠ -x₂ := fun h => hx (neg_injective h)
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.slope_of_X_ne hx']
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hsub' : -x₁ - -x₂ ≠ 0 := sub_ne_zero.mpr hx'
    field_simp [hsub, hsub']
    ring

private lemma addX_cm {L : Type*} [Field L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ζ : L) (hζ : ζ ^ 2 = -1) (x₁ x₂ ℓ : L) :
    W.addX (-x₁) (-x₂) (-ζ * ℓ) = -W.addX x₁ x₂ ℓ := by
  simp only [WeierstrassCurve.Affine.addX, ha₁, ha₂]
  linear_combination ℓ ^ 2 * hζ

private lemma addY_cm {L : Type*} [Field L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ζ : L) (hζ : ζ ^ 2 = -1)
    (x₁ x₂ y₁ ℓ : L) :
    W.addY (-x₁) (-x₂) (ζ * y₁) (-ζ * ℓ) = ζ * W.addY x₁ x₂ y₁ ℓ := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, ha₁, ha₂, ha₃]
  linear_combination ζ * ℓ ^ 3 * hζ

private def pointCM {L : Type*} [Field L] [DecidableEq L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₆ : W.a₆ = 0)
    (ζ : L) (hζ : ζ ^ 2 = -1) : W.Point →+ W.Point where
  toFun
    | 0 => 0
    | .some x y h => .some (-x) (ζ * y) (nonsingular_cm W ha₁ ha₂ ha₃ ha₆ ζ hζ h)
  map_zero' := rfl
  map_add' := by
    have hζ0 : ζ ≠ 0 := zeta_ne_zero ζ hζ
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
    · have hx' : -x₁ = -x₂ := congr_arg Neg.neg hxy.1
      have hy' : ζ * y₁ = W.negY (-x₂) (ζ * y₂) := by
        simp only [WeierstrassCurve.Affine.negY, ha₁, ha₃] at hxy ⊢
        linear_combination ζ * hxy.2
      rw [Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq hx' hy']
    · have hxy' : ¬(-x₁ = -x₂ ∧ ζ * y₁ = W.negY (-x₂) (ζ * y₂)) := by
        rintro ⟨hx', hy'⟩
        apply hxy
        refine ⟨neg_injective hx', ?_⟩
        simp only [WeierstrassCurve.Affine.negY, ha₁, ha₃] at hy' ⊢
        apply mul_left_cancel₀ hζ0
        linear_combination hy'
      rw [Point.add_some hxy, Point.add_some hxy']
      dsimp only
      rw [Point.some.injEq]
      refine ⟨?_, ?_⟩
      · rw [slope_cm W ha₁ ha₂ ha₃ ζ hζ, addX_cm W ha₁ ha₂ ζ hζ]
      · rw [slope_cm W ha₁ ha₂ ha₃ ζ hζ, addY_cm W ha₁ ha₂ ha₃ ζ hζ]

private lemma pointCM_pointCM {L : Type*} [Field L] [DecidableEq L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₆ : W.a₆ = 0)
    (ζ : L) (hζ : ζ ^ 2 = -1) (P : W.Point) :
    pointCM W ha₁ ha₂ ha₃ ha₆ ζ hζ (pointCM W ha₁ ha₂ ha₃ ha₆ ζ hζ P) = -P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [pointCM, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Point.neg_some, Point.some.injEq,
      neg_neg, WeierstrassCurve.Affine.negY, ha₁, ha₃]
    exact ⟨trivial, by linear_combination y * hζ⟩

end PointCM

private lemma exists_sq_eq_neg_one_cyclotomic4 :
    ∃ ζ : CyclotomicField 4 ℚ, ζ ^ 2 = -1 := by
  have hcyc : IsCyclotomicExtension {(4 : ℕ)} ℚ (CyclotomicField 4 ℚ) :=
    @CyclotomicField.isCyclotomicExtension 4 ⟨by decide⟩ ℚ _ ⟨by norm_num⟩
  obtain ⟨ζ, hζ⟩ :=
    hcyc.exists_isPrimitiveRoot (by simp : (4 : ℕ) ∈ ({4} : Set ℕ)) (by decide)
  refine ⟨ζ, ?_⟩
  have h4 : ζ ^ 4 = 1 := hζ.pow_eq_one
  have hmul : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by
    linear_combination h4
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exfalso
    have hsq : ζ ^ 2 = 1 := sub_eq_zero.mp h1
    have hdvd : 4 ∣ 2 := hζ.dvd_of_pow_eq_one 2 hsq
    omega
  · linear_combination h2

private lemma exists_cm_aut_of_curve (z : ℤ) :
    let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (z : ℚ), 0⟩
    let K := CyclotomicField 4 ℚ
    let S := (F.baseChange K).toAffine.tateShafarevich
    ∃ i : S ≃+ S, ∀ x : S, i (i x) = -x := by
  classical
  intro F K S
  let W : WeierstrassCurve.Affine K := (F.baseChange K).toAffine
  let L := AlgebraicClosure K
  let WL : WeierstrassCurve.Affine L := W⁄L
  obtain ⟨ζK, hζK⟩ := exists_sq_eq_neg_one_cyclotomic4
  let ζ : L := algebraMap K L ζK
  have hζ : ζ ^ 2 = -1 := by
    rw [← map_pow, hζK, map_neg, map_one]
  have ha₁ : WL.a₁ = 0 := by simp [WL, W, F]
  have ha₂ : WL.a₂ = 0 := by simp [WL, W, F]
  have ha₃ : WL.a₃ = 0 := by simp [WL, W, F]
  have ha₆ : WL.a₆ = 0 := by simp [WL, W, F]
  let fCM : WL.Point →+ WL.Point := pointCM WL ha₁ ha₂ ha₃ ha₆ ζ hζ
  have hfCM_sq : ∀ P : WL.Point, fCM (fCM P) = -P :=
    pointCM_pointCM WL ha₁ ha₂ ha₃ ha₆ ζ hζ
  have hfCM_comm : ∀ (σ : Field.absoluteGaloisGroup K) (P : WL.Point),
      fCM (Point.map (W' := W) σ.toAlgHom P) = Point.map (W' := W) σ.toAlgHom (fCM P) := by
    intro σ P
    cases P with
    | zero => rfl
    | some x y h =>
      change Point.some (-σ.toAlgHom x) (ζ * σ.toAlgHom y) _ =
        Point.some (σ.toAlgHom (-x)) (σ.toAlgHom (ζ * y)) _
      rw [Point.some.injEq]
      exact ⟨(map_neg σ.toAlgHom x).symm, by rw [map_mul, AlgHom.commutes]⟩
  let _ : TopologicalSpace WL.Point := ⊥
  have _ : DiscreteTopology WL.Point := ⟨rfl⟩
  let φ : W.galoisRepresentation ⟶ W.galoisRepresentation :=
    TopRep.ofHom
      { toContinuousLinearMap :=
          { toLinearMap := fCM.toIntLinearMap
            cont := continuous_of_discreteTopology }
        isIntertwining' := fun σ => by
          ext P
          exact hfCM_comm σ P }
  have hφ_sq : CategoryStruct.comp φ φ = -𝟙 W.galoisRepresentation := by
    ext P
    exact hfCM_sq P
  exact exists_aut_of_galoisRep_endo W φ hφ_sq

end OMA.H2Proof

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1.H2 := by
  intro z _ _ _
  exact OMA.H2Proof.exists_cm_aut_of_curve z
