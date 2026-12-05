import OMAStatements.S_mo_366453
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

namespace G4aux366453

universe w v u

section general

lemma isZero_tgt_of_isIso_zero {D : Type*} [Category D] [HasZeroMorphisms D] {X Y : D}
    (h : IsIso (0 : X ⟶ Y)) : IsZero Y := by
  haveI := h
  rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : X ⟶ Y), comp_zero]

variable {C : Type u} [Category.{v} C] [Abelian C]

lemma isZero_X {K : CochainComplex C ℤ} (hK : IsZero K) (i : ℤ) : IsZero (K.X i) := by
  rw [IsZero.iff_id_eq_zero]
  have h : (𝟙 K : K ⟶ K) = 0 := hK.eq_of_src _ _
  have := congrArg (fun φ : K ⟶ K => φ.f i) h
  simpa using this

lemma cone_hom_zero {Z Z' S K L : CochainComplex C ℤ} (hZ : IsZero Z) (hZ' : IsZero Z')
    (g : Z ⟶ S) (φ : K ⟶ L) (h : Z' ⟶ CochainComplex.mappingCone φ)
    (hK : ∀ (n : ℤ) (α : S.X n ⟶ K.X (n + 1)), α = 0)
    (hL : ∀ (n : ℤ) (α : S.X n ⟶ L.X n), α = 0)
    (k : CochainComplex.mappingCone g ⟶ CochainComplex.mappingCone h) : k = 0 := by
  ext n
  apply CochainComplex.mappingCone.ext_from g (n + 1) n rfl
  · exact (isZero_X hZ _).eq_of_src _ _
  · apply CochainComplex.mappingCone.ext_to h n (n + 1) rfl
    · exact (isZero_X hZ' _).eq_of_tgt _ _
    · apply CochainComplex.mappingCone.ext_to φ n (n + 1) rfl
      · exact (hK n _).trans (hK n _).symm
      · exact (hL n _).trans (hL n _).symm

variable [HasDerivedCategory.{w} C]

theorem key2 {Sx K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (p : CochainComplex.mappingCone φ ⟶ Sx) (hp : QuasiIso p)
    (hK : ∀ (n : ℤ) (α : Sx.X n ⟶ K.X (n + 1)), α = 0)
    (hL : ∀ (n : ℤ) (α : Sx.X n ⟶ L.X n), α = 0)
    (hne : ¬ QuasiIso (0 : Sx ⟶ Sx))
    (H : ∀ (A B C₁ A' B' C' : CochainComplex C ℤ)
      (a : DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj B)
      (b : DerivedCategory.Q.obj B ⟶ DerivedCategory.Q.obj C₁)
      (c : DerivedCategory.Q.obj C₁ ⟶ (DerivedCategory.Q.obj A)⟦(1 : ℤ)⟧)
      (a' : DerivedCategory.Q.obj A' ⟶ DerivedCategory.Q.obj B')
      (b' : DerivedCategory.Q.obj B' ⟶ DerivedCategory.Q.obj C')
      (c' : DerivedCategory.Q.obj C' ⟶ (DerivedCategory.Q.obj A')⟦(1 : ℤ)⟧)
      (f : A ⟶ A') (g : B ⟶ B') (h : C₁ ⟶ C'),
      Triangle.mk a b c ∈ distTriang (DerivedCategory C) →
      Triangle.mk a' b' c' ∈ distTriang (DerivedCategory C) →
      DerivedCategory.Q.map f ≫ a' = a ≫ DerivedCategory.Q.map g →
      DerivedCategory.Q.map g ≫ b' = b ≫ DerivedCategory.Q.map h →
      DerivedCategory.Q.map h ≫ c' = c ≫ (DerivedCategory.Q.map f)⟦(1 : ℤ)⟧' →
      QuasiIso f →
      ∃ k : CochainComplex.mappingCone g ⟶ CochainComplex.mappingCone h, QuasiIso k) :
    False := by
  obtain ⟨Z, hZ⟩ : ∃ Z : CochainComplex C ℤ, IsZero Z := ⟨0, isZero_zero _⟩
  have hQZ : IsZero ((DerivedCategory.Q (C := C)).obj Z) := Functor.map_isZero _ hZ
  haveI hip : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
  obtain ⟨e3, he3⟩ : ∃ e : DerivedCategory.Q.obj (CochainComplex.mappingCone φ) ≅
      DerivedCategory.Q.obj Sx, e.hom = DerivedCategory.Q.map p := ⟨asIso _, rfl⟩
  have d1 : Triangle.mk (0 : DerivedCategory.Q.obj Z ⟶ DerivedCategory.Q.obj Z)
      (0 : DerivedCategory.Q.obj Z ⟶ DerivedCategory.Q.obj Z)
      (0 : DerivedCategory.Q.obj Z ⟶ (DerivedCategory.Q.obj Z)⟦(1 : ℤ)⟧) ∈
      distTriang (DerivedCategory C) :=
    isomorphic_distinguished _ (contractible_distinguished₁ (DerivedCategory.Q.obj Z)) _
      (Triangle.isoMk _ _ (hQZ.iso (isZero_zero _)) (Iso.refl _) (Iso.refl _)
        (hQZ.eq_of_src _ _) (hQZ.eq_of_src _ _) (hQZ.eq_of_src _ _))
  have d2 : Triangle.mk (0 : DerivedCategory.Q.obj Z ⟶ DerivedCategory.Q.obj Sx)
      (inv (DerivedCategory.Q.map p))
      (0 : DerivedCategory.Q.obj (CochainComplex.mappingCone φ) ⟶
        (DerivedCategory.Q.obj Z)⟦(1 : ℤ)⟧) ∈ distTriang (DerivedCategory C) :=
    isomorphic_distinguished _ (contractible_distinguished₁ (DerivedCategory.Q.obj Sx)) _
      (Triangle.isoMk _ _ (hQZ.iso (isZero_zero _)) (Iso.refl _)
        e3
        (hQZ.eq_of_src _ _) (by rw [he3]; exact (@IsIso.inv_hom_id _ _ _ _ _ hip).trans (Category.comp_id _).symm)
        (zero_comp.trans comp_zero.symm))
  obtain ⟨k, hk⟩ := H Z Z Z Z Sx (CochainComplex.mappingCone φ) 0 0 0 0
    (inv (DerivedCategory.Q.map p)) 0 (𝟙 Z) 0 0 d1 d2
    (hQZ.eq_of_src _ _) (hQZ.eq_of_src _ _) (hQZ.eq_of_src _ _) inferInstance
  have hk0 : k = 0 := cone_hom_zero hZ hZ _ φ _ hK hL k
  subst hk0
  have i1 : IsIso (DerivedCategory.Q.map
      (0 : CochainComplex.mappingCone (0 : Z ⟶ Sx) ⟶
        CochainComplex.mappingCone (0 : Z ⟶ CochainComplex.mappingCone φ))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hk
  rw [Functor.map_zero] at i1
  have z3 := isZero_tgt_of_isIso_zero i1
  have hT := DerivedCategory.mappingCone_triangle_distinguished
    (0 : Z ⟶ CochainComplex.mappingCone φ)
  have zP : IsZero (DerivedCategory.Q.obj (CochainComplex.mappingCone φ)) :=
    (Triangle.isZero₂_iff _ hT).2 ⟨hQZ.eq_of_src _ _, z3.eq_of_tgt _ _⟩
  have zS : IsZero (DerivedCategory.Q.obj Sx) :=
    zP.of_iso e3.symm
  have i2 : IsIso (DerivedCategory.Q.map (0 : Sx ⟶ Sx)) :=
    ⟨⟨0, zS.eq_of_src _ _, zS.eq_of_src _ _⟩⟩
  exact hne ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 i2)

theorem key (S0 : ShortComplex C) (hS0 : S0.ShortExact)
    (h1 : ∀ φ : S0.X₃ ⟶ S0.X₁, φ = 0) (h2 : ∀ φ : S0.X₃ ⟶ S0.X₂, φ = 0)
    (hX : ¬ IsZero S0.X₃)
    (H : ∀ (A B C₁ A' B' C' : CochainComplex C ℤ)
      (a : DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj B)
      (b : DerivedCategory.Q.obj B ⟶ DerivedCategory.Q.obj C₁)
      (c : DerivedCategory.Q.obj C₁ ⟶ (DerivedCategory.Q.obj A)⟦(1 : ℤ)⟧)
      (a' : DerivedCategory.Q.obj A' ⟶ DerivedCategory.Q.obj B')
      (b' : DerivedCategory.Q.obj B' ⟶ DerivedCategory.Q.obj C')
      (c' : DerivedCategory.Q.obj C' ⟶ (DerivedCategory.Q.obj A')⟦(1 : ℤ)⟧)
      (f : A ⟶ A') (g : B ⟶ B') (h : C₁ ⟶ C'),
      Triangle.mk a b c ∈ distTriang (DerivedCategory C) →
      Triangle.mk a' b' c' ∈ distTriang (DerivedCategory C) →
      DerivedCategory.Q.map f ≫ a' = a ≫ DerivedCategory.Q.map g →
      DerivedCategory.Q.map g ≫ b' = b ≫ DerivedCategory.Q.map h →
      DerivedCategory.Q.map h ≫ c' = c ≫ (DerivedCategory.Q.map f)⟦(1 : ℤ)⟧' →
      QuasiIso f →
      ∃ k : CochainComplex.mappingCone g ⟶ CochainComplex.mappingCone h, QuasiIso k) :
    False := by
  have hS' : (S0.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).ShortExact :=
    hS0.map_of_exact _
  have hsrc : ∀ (n : ℤ), n ≠ 0 →
      IsZero (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj S0.X₃).X n) :=
    fun n hn => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 S0.X₃ n hn
  have hK : ∀ (n : ℤ) (α : ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj S0.X₃).X n ⟶
      ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj S0.X₁).X (n + 1)), α = 0 := by
    intro n α
    by_cases hn : n = 0
    · subst hn
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 S0.X₁ (0 + 1)
        (by decide)).eq_of_tgt _ _
    · exact (hsrc n hn).eq_of_src _ _
  have hL : ∀ (n : ℤ) (α : ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj S0.X₃).X n ⟶
      ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj S0.X₂).X n), α = 0 := by
    intro n α
    by_cases hn : n = 0
    · subst hn
      have := h2 ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S0.X₃).inv ≫ α ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S0.X₂).hom)
      apply (cancel_epi (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S0.X₃).inv).1
      apply (cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S0.X₂).hom).1
      rw [Category.assoc, this]
      simp
    · exact (hsrc n hn).eq_of_src _ _
  refine key2 (S0.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).f
    (CochainComplex.mappingCone.descShortComplex
      (S0.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)))
    (CochainComplex.mappingCone.quasiIso_descShortComplex hS') hK hL ?_ H
  · intro hq
    have hq0 : QuasiIsoAt (0 : (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj S0.X₃ ⟶
        (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj S0.X₃) 0 := hq.quasiIsoAt 0
    rw [quasiIsoAt_iff_isIso_homologyMap, HomologicalComplex.homologyMap_zero] at hq0
    exact hX ((isZero_tgt_of_isIso_zero hq0).of_iso
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 S0.X₃).symm)

end general

section modules

def dbl (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] : M →ₗ[R] M where
  toFun x := x + x
  map_add' x y := by abel
  map_smul' r x := by simp [smul_add]

lemma modkey (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]
    (hinj : ∀ x : M, x + x = 0 → x = 0) (x0 : M) (hx0 : ∀ y : M, y + y ≠ x0) :
    ∃ S0 : ShortComplex (ModuleCat.{v} R), S0.ShortExact ∧
      (∀ φ : S0.X₃ ⟶ S0.X₁, φ = 0) ∧ (∀ φ : S0.X₃ ⟶ S0.X₂, φ = 0) ∧ ¬ IsZero S0.X₃ := by
  have hmk : ∀ x : M, (LinearMap.range (dbl R M)).mkQ (x + x) = 0 := fun x =>
    (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  have hz : ∀ φ : ModuleCat.of R (M ⧸ LinearMap.range (dbl R M)) ⟶ ModuleCat.of R M,
      φ = 0 := by
    intro φ
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (dbl R M)) y
    change φ.hom ((LinearMap.range (dbl R M)).mkQ x) = 0
    apply hinj
    rw [← map_add, ← map_add, hmk, map_zero]
  refine ⟨ShortComplex.mk (ModuleCat.ofHom (dbl R M))
    (ModuleCat.ofHom (LinearMap.range (dbl R M)).mkQ)
    (ModuleCat.hom_ext (LinearMap.ext fun x => hmk x)), ?_, hz, hz, ?_⟩
  · refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
    · intro y
      exact Submodule.Quotient.mk_eq_zero (LinearMap.range (dbl R M)) (x := y)
    · intro a b hab
      have h : a + a = b + b := hab
      have := hinj (a - b) (by
        rw [show a - b + (a - b) = (a + a) - (b + b) by abel, h, sub_self])
      exact sub_eq_zero.1 this
    · intro y
      exact Submodule.mkQ_surjective (LinearMap.range (dbl R M)) y
  · intro hzero
    have hsub : Subsingleton (M ⧸ LinearMap.range (dbl R M)) :=
      ModuleCat.isZero_iff_subsingleton.1 hzero
    have e : (LinearMap.range (dbl R M)).mkQ x0 = 0 := Subsingleton.elim _ _
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
    exact hx0 y hy

lemma modkey' : ∃ S0 : ShortComplex (ModuleCat.{v} (ULift.{u} ℤ)), S0.ShortExact ∧
    (∀ φ : S0.X₃ ⟶ S0.X₁, φ = 0) ∧ (∀ φ : S0.X₃ ⟶ S0.X₂, φ = 0) ∧ ¬ IsZero S0.X₃ :=
  modkey (ULift.{u} ℤ) (ULift.{v} ℤ)
    (by
      rintro ⟨n⟩ h
      have h' : n + n = 0 := congrArg ULift.down h
      have : n = 0 := by omega
      rw [this]; rfl)
    ⟨1⟩
    (by
      rintro ⟨n⟩ h
      have h' : n + n = 1 := congrArg ULift.down h
      omega)

end modules

end G4aux366453

open G4aux366453 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366453.main) := by
  intro H
  obtain ⟨S0, e1, e2, e3, e4⟩ := G4aux366453.modkey'
  exact @key _ _ _ (HasDerivedCategory.standard _) S0 e1 e2 e3 e4 (H (ULift ℤ))
