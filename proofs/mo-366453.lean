import OMAStatements.S_mo_366453
import Mathlib

/-
Disproof.  Take `R = ULift ℤ`, `M = ULift ℤ` as an `R`-module, and the short exact sequence
`0 → M → M → M / 2M → 0` (first map `x ↦ x + x`).  Put `A = B = C = A' = 0`,
`B' = (M / 2M)[0]`, `C' = cone (M[0] → M[0])`, and let `b'` be the inverse in the derived category
of the quasi-isomorphism `C' → B'`.  All hypotheses hold, but a quasi-isomorphism
`cone (0 → B') → cone (0 → C')` would give a quasi-isomorphism `B' → cone (0 → C')`, and every
cochain map of that shape vanishes because `Hom (M / 2M, M) = 0`; so `H⁰ (B') = M / 2M` would be
zero.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

universe w u v

namespace OMA.H366453

section tri

variable {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A triangle whose first object is zero and whose second morphism is invertible is
distinguished. -/
lemma dist_of_zero_iso (T : Triangle D) (h1 : IsZero T.obj₁) (h2 : IsIso T.mor₂) :
    T ∈ distTriang D := by
  refine isomorphic_distinguished _ (contractible_distinguished₁ T.obj₂) _ ?_
  refine Triangle.isoMk _ _ h1.isoZero (Iso.refl _) (asIso T.mor₂).symm ?_ ?_ ?_
  · exact h1.eq_of_src _ _
  · exact (IsIso.hom_inv_id T.mor₂).trans (Category.id_comp (𝟙 T.obj₂)).symm
  · apply IsZero.eq_of_tgt
    exact (shiftFunctor D (1 : ℤ)).map_isZero (isZero_zero D)

end tri

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The inclusion of the target into the mapping cone of a map from a zero complex is a
quasi-isomorphism. -/
lemma quasiIso_inr [HasDerivedCategory.{w} C] {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (hK : IsZero K) : QuasiIso (CochainComplex.mappingCone.inr φ) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  have hT := DerivedCategory.mappingCone_triangle_distinguished φ
  exact (Triangle.isZero₁_iff_isIso₂ _ hT).1 (DerivedCategory.Q.map_isZero hK)

/-- If all degreewise maps `B' ⟶ C'` vanish, every cochain map from `B'` to the mapping cone of
a map from a zero complex to `C'` vanishes. -/
lemma key {Z₂ B' C' : CochainComplex C ℤ} (hZ₂ : IsZero Z₂) (h : Z₂ ⟶ C')
    (hom0 : ∀ n (φ : B'.X n ⟶ C'.X n), φ = 0)
    (k' : B' ⟶ CochainComplex.mappingCone h) : k' = 0 := by
  ext n
  apply CochainComplex.mappingCone.ext_to h n (n + 1) rfl
  · apply IsZero.eq_of_tgt
    exact (HomologicalComplex.eval _ _ _).map_isZero hZ₂
  · rw [hom0 n (k'.f n ≫ _)]
    simp

/-- If the zero map out of a complex concentrated in degree zero is a quasi-isomorphism, the
object is zero. -/
lemma isZero_of_quasiIso_zero (X : C) (L : CochainComplex C ℤ)
    (h : QuasiIso (0 : (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj X ⟶ L)) :
    IsZero X := by
  have h0 : IsIso (HomologicalComplex.homologyMap
      (0 : (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj X ⟶ L) 0) := inferInstance
  rw [HomologicalComplex.homologyMap_zero] at h0
  have h1 : IsZero (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj X).homology 0) := by
    rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : _ ⟶ L.homology 0), zero_comp]
  exact h1.of_iso (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 X).symm

/-- Degreewise vanishing of maps from `X₃[0]` to the cone of `X₁[0] ⟶ X₂[0]`. -/
lemma hom0 (S : ShortComplex C) (h32 : ∀ φ : S.X₃ ⟶ S.X₂, φ = 0) (n : ℤ)
    (φ : ((S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).X₃).X n ⟶
      (CochainComplex.mappingCone
        (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).f).X n) :
    φ = 0 := by
  by_cases hn : n = 0
  · subst hn
    apply CochainComplex.mappingCone.ext_to _ 0 1 rfl
    · apply IsZero.eq_of_tgt
      exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 S.X₁ 1 (by decide)
    · have e₃ : ((S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).X₃).X 0 ≅ S.X₃ :=
        HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₃
      have e₂ : ((S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).X₂).X 0 ≅ S.X₂ :=
        HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₂
      rw [← cancel_epi e₃.inv, ← cancel_mono e₂.hom]
      exact (h32 _).trans (h32 _).symm
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 S.X₃ n hn).eq_of_src _ _

lemma no_quasiIso [HasDerivedCategory.{w} C] (S : ShortComplex C)
    (h32 : ∀ φ : S.X₃ ⟶ S.X₂, φ = 0) (hX₃ : ¬ IsZero S.X₃)
    {Z₁ Z₂ : CochainComplex C ℤ} (hZ₁ : IsZero Z₁) (hZ₂ : IsZero Z₂)
    (g : Z₁ ⟶ (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).X₃)
    (h : Z₂ ⟶ CochainComplex.mappingCone
      (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).f)
    (k : CochainComplex.mappingCone g ⟶ CochainComplex.mappingCone h) (hk : QuasiIso k) :
    False := by
  have hi := quasiIso_inr g hZ₁
  have hc : QuasiIso (CochainComplex.mappingCone.inr g ≫ k) := inferInstance
  rw [key hZ₂ h (hom0 S h32) (CochainComplex.mappingCone.inr g ≫ k)] at hc
  exact hX₃ (isZero_of_quasiIso_zero _ _ hc)

/-- The claim fails in the derived category of any abelian category having a short exact
sequence with `X₃ ≠ 0` and no nonzero map `X₃ ⟶ X₂`. -/
theorem core' [HasDerivedCategory.{w} C] (S : ShortComplex C) (hS : S.ShortExact)
    (h32 : ∀ φ : S.X₃ ⟶ S.X₂, φ = 0) (hX₃ : ¬ IsZero S.X₃)
    (H : ∀ (A B C₁ A' B' C' : CochainComplex C ℤ)
      (a : (DerivedCategory.Q).obj A ⟶ (DerivedCategory.Q).obj B)
      (b : (DerivedCategory.Q).obj B ⟶ (DerivedCategory.Q).obj C₁)
      (c : (DerivedCategory.Q).obj C₁ ⟶ ((DerivedCategory.Q).obj A)⟦(1 : ℤ)⟧)
      (a' : (DerivedCategory.Q).obj A' ⟶ (DerivedCategory.Q).obj B')
      (b' : (DerivedCategory.Q).obj B' ⟶ (DerivedCategory.Q).obj C')
      (c' : (DerivedCategory.Q).obj C' ⟶ ((DerivedCategory.Q).obj A')⟦(1 : ℤ)⟧)
      (f : A ⟶ A') (g : B ⟶ B') (h : C₁ ⟶ C'),
      Triangle.mk a b c ∈ distTriang (DerivedCategory C) →
      Triangle.mk a' b' c' ∈ distTriang (DerivedCategory C) →
      (DerivedCategory.Q).map f ≫ a' = a ≫ (DerivedCategory.Q).map g →
      (DerivedCategory.Q).map g ≫ b' = b ≫ (DerivedCategory.Q).map h →
      (DerivedCategory.Q).map h ≫ c' = c ≫ ((DerivedCategory.Q).map f)⟦(1 : ℤ)⟧' →
      QuasiIso f →
      ∃ k : CochainComplex.mappingCone g ⟶ CochainComplex.mappingCone h, QuasiIso k) :
    False := by
  have hZ : IsZero (0 : CochainComplex C ℤ) := isZero_zero _
  have hQZ : IsZero (DerivedCategory.Q.obj (0 : CochainComplex C ℤ)) :=
    DerivedCategory.Q.map_isZero hZ
  have hS' := hS.map_of_exact (HomologicalComplex.single C (ComplexShape.up ℤ) 0)
  have hπ := CochainComplex.mappingCone.quasiIso_descShortComplex hS'
  have hiso : IsIso (DerivedCategory.Q.map (CochainComplex.mappingCone.descShortComplex
      (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)))) := inferInstance
  obtain ⟨k, hk⟩ := H 0 0 0 0
    (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).X₃
    (CochainComplex.mappingCone (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).f)
    0 (𝟙 _) 0 0
    (@inv _ _ _ _ (DerivedCategory.Q.map (CochainComplex.mappingCone.descShortComplex
      (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)))) hiso) 0
    (𝟙 0) 0 0
    (dist_of_zero_iso _ hQZ (IsIso.id _))
    (dist_of_zero_iso _ hQZ (@IsIso.inv_isIso _ _ _ _ _ hiso))
    (hQZ.eq_of_src _ _) (hQZ.eq_of_src _ _) (hQZ.eq_of_src _ _) inferInstance
  exact no_quasiIso S h32 hX₃ hZ hZ _ _ k hk

/-- The ring: the integers, lifted to an arbitrary universe. -/
abbrev RR : Type u := ULift.{u} ℤ

/-- The module: the integers, lifted to an arbitrary universe. -/
abbrev MM : Type v := ULift.{v} ℤ

/-- Doubling, as a linear map. -/
noncomputable def dbl : MM.{v} →ₗ[RR.{u}] MM.{v} := LinearMap.id + LinearMap.id

lemma dbl_apply (x : MM.{v}) : dbl.{u, v} x = x + x := rfl

lemma MM_tf (y : MM.{v}) (h : y + y = 0) : y = 0 := by
  have h1 := congrArg ULift.down h
  simp only [ULift.add_down, ULift.zero_down] at h1
  apply ULift.ext
  simp only [ULift.zero_down]
  omega

lemma dbl_inj : Function.Injective dbl.{u, v} := by
  intro x y h
  rw [dbl_apply, dbl_apply] at h
  have h1 := congrArg ULift.down h
  simp only [ULift.add_down] at h1
  apply ULift.ext
  omega

lemma one_not_mem : (ULift.up 1 : MM.{v}) ∉ LinearMap.range dbl.{u, v} := by
  rintro ⟨y, hy⟩
  rw [dbl_apply] at hy
  have h1 := congrArg ULift.down hy
  simp only [ULift.add_down] at h1
  omega

/-- The short exact sequence `0 → M → M → M / 2M → 0`. -/
noncomputable def SS : ShortComplex (ModuleCat.{v} RR.{u}) :=
  ShortComplex.moduleCatMk dbl.{u, v} (LinearMap.range dbl.{u, v}).mkQ (LinearMap.range_mkQ_comp _)

lemma SS_shortExact : SS.{u, v}.ShortExact :=
  ModuleCat.shortComplex_shortExact _ (LinearMap.exact_map_mkQ_range dbl.{u, v}) dbl_inj.{u, v}
    (Submodule.mkQ_surjective _)

lemma SS_hom (φ : ModuleCat.of RR.{u} (MM.{v} ⧸ LinearMap.range dbl.{u, v}) ⟶
    ModuleCat.of RR.{u} MM.{v}) : φ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range dbl.{u, v}) x
  have h0 : (LinearMap.range dbl.{u, v}).mkQ (m + m) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨m, rfl⟩
  have h1 := congrArg φ.hom h0
  rw [map_add, map_add, map_zero] at h1
  exact MM_tf _ h1

lemma SS_ne : ¬ IsZero (ModuleCat.of RR.{u} (MM.{v} ⧸ LinearMap.range dbl.{u, v})) := by
  intro h
  have hs : Subsingleton (MM.{v} ⧸ LinearMap.range dbl.{u, v}) :=
    ModuleCat.subsingleton_of_isZero h
  have h0 : (LinearMap.range dbl.{u, v}).mkQ (ULift.up 1) = 0 := Subsingleton.elim _ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  exact one_not_mem.{u, v} h0

lemma SS_hom' (φ : SS.{u, v}.X₃ ⟶ SS.{u, v}.X₂) : φ = 0 := SS_hom.{u, v} φ

lemma SS_ne' : ¬ IsZero SS.{u, v}.X₃ := SS_ne.{u, v}

/-- The formal claim, at fixed universes, is contradictory. -/
theorem final (H : ∀ (R : Type u) [Ring R],
    letI := HasDerivedCategory.standard (ModuleCat.{v} R)
    let Q := OMA.S_mo_366453.localize.{u, v} R
    ∀ (A B C A' B' C' : CochainComplex (ModuleCat.{v} R) ℤ)
      (a : Q.obj A ⟶ Q.obj B) (b : Q.obj B ⟶ Q.obj C)
      (c : Q.obj C ⟶ (Q.obj A)⟦(1 : ℤ)⟧)
      (a' : Q.obj A' ⟶ Q.obj B') (b' : Q.obj B' ⟶ Q.obj C')
      (c' : Q.obj C' ⟶ (Q.obj A')⟦(1 : ℤ)⟧)
      (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
      Triangle.mk a b c ∈ distTriang (DerivedCategory (ModuleCat.{v} R)) →
      Triangle.mk a' b' c' ∈ distTriang (DerivedCategory (ModuleCat.{v} R)) →
      Q.map f ≫ a' = a ≫ Q.map g →
      Q.map g ≫ b' = b ≫ Q.map h →
      Q.map h ≫ c' = c ≫ (Q.map f)⟦(1 : ℤ)⟧' →
      QuasiIso f →
      ∃ k : CochainComplex.mappingCone g ⟶ CochainComplex.mappingCone h, QuasiIso k) :
    False :=
  @core' (ModuleCat.{v} RR.{u}) _ _ (HasDerivedCategory.standard (ModuleCat.{v} RR.{u}))
    SS.{u, v} SS_shortExact.{u, v} SS_hom'.{u, v} SS_ne'.{u, v} (H RR.{u})

end OMA.H366453

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366453.main) := by
  intro H
  exact OMA.H366453.final H
