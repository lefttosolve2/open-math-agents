import OMAStatements.S_mo_398023
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas

namespace Mo398023

open CategoryTheory Category Limits Preadditive OMA.S_mo_398023

universe v u

/-! ## Section 1: Basic properties of `canHomology`, `totAug`, `totProjZero`, and `eR` -/

section CanHomology

variable {B C : Type u} [Category.{v} B] [Category.{v} C] [Abelian B] [Abelian C]
  (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]

@[simp]
lemma cyclesComp_comp_iCycles (S : ShortComplex B) :
    cyclesComp F S ≫ F.map S.iCycles = (S.map F).iCycles := by
  dsimp [cyclesComp]
  exact Fork.IsLimit.lift_ι (KernelFork.mapIsLimit _ S.cyclesIsKernel F)

lemma cyclesComp_naturality {S₁ S₂ : ShortComplex B} (φ : S₁ ⟶ S₂) :
    ShortComplex.cyclesMap (F.mapShortComplex.map φ : S₁.map F ⟶ S₂.map F) ≫ cyclesComp F S₂ =
      cyclesComp F S₁ ≫ F.map (ShortComplex.cyclesMap φ) := by
  let φF : S₁.map F ⟶ S₂.map F := F.mapShortComplex.map φ
  apply Fork.IsLimit.hom_ext (KernelFork.mapIsLimit _ S₂.cyclesIsKernel F)
  change (ShortComplex.cyclesMap φF ≫ cyclesComp F S₂) ≫ F.map S₂.iCycles =
    (cyclesComp F S₁ ≫ F.map (ShortComplex.cyclesMap φ)) ≫ F.map S₂.iCycles
  have hL : (ShortComplex.cyclesMap φF ≫ cyclesComp F S₂) ≫ F.map S₂.iCycles =
      (S₁.map F).iCycles ≫ F.map φ.τ₂ := by
    rw [Category.assoc, cyclesComp_comp_iCycles]
    exact ShortComplex.cyclesMap_i φF
  have hR : (cyclesComp F S₁ ≫ F.map (ShortComplex.cyclesMap φ)) ≫ F.map S₂.iCycles =
      (S₁.map F).iCycles ≫ F.map φ.τ₂ := by
    rw [Category.assoc, ← F.map_comp, ShortComplex.cyclesMap_i, F.map_comp, ← Category.assoc,
      cyclesComp_comp_iCycles]
    rfl
  exact hL.trans hR.symm

lemma canHomology_naturality {S₁ S₂ : ShortComplex B} (φ : S₁ ⟶ S₂) :
    ShortComplex.homologyMap (F.mapShortComplex.map φ : S₁.map F ⟶ S₂.map F) ≫ canHomology F S₂ =
      canHomology F S₁ ≫ F.map (ShortComplex.homologyMap φ) := by
  let φF : S₁.map F ⟶ S₂.map F := F.mapShortComplex.map φ
  apply (cancel_epi (S₁.map F).homologyπ).1
  have h1 : (S₁.map F).homologyπ ≫ canHomology F S₁ = cyclesComp F S₁ ≫ F.map S₁.homologyπ :=
    ShortComplex.π_descHomology _ _ _
  have h2 : (S₂.map F).homologyπ ≫ canHomology F S₂ = cyclesComp F S₂ ≫ F.map S₂.homologyπ :=
    ShortComplex.π_descHomology _ _ _
  have hcyc : ShortComplex.cyclesMap φF ≫ cyclesComp F S₂ =
      cyclesComp F S₁ ≫ F.map (ShortComplex.cyclesMap φ) :=
    cyclesComp_naturality F φ
  calc (S₁.map F).homologyπ ≫ ShortComplex.homologyMap φF ≫ canHomology F S₂
      = ((S₁.map F).homologyπ ≫ ShortComplex.homologyMap φF) ≫ canHomology F S₂ :=
        (Category.assoc _ _ _).symm
    _ = ShortComplex.cyclesMap φF ≫ ((S₂.map F).homologyπ ≫ canHomology F S₂) := by
        rw [ShortComplex.homologyπ_naturality, Category.assoc]
    _ = (ShortComplex.cyclesMap φF ≫ cyclesComp F S₂) ≫ F.map S₂.homologyπ := by
        rw [h2, Category.assoc]
    _ = cyclesComp F S₁ ≫ F.map (ShortComplex.cyclesMap φ ≫ S₂.homologyπ) := by
        rw [hcyc, Category.assoc, F.map_comp]
    _ = cyclesComp F S₁ ≫ F.map (S₁.homologyπ ≫ ShortComplex.homologyMap φ) := by
        rw [ShortComplex.homologyπ_naturality]
    _ = ((S₁.map F).homologyπ ≫ canHomology F S₁) ≫ F.map (ShortComplex.homologyMap φ) := by
        rw [F.map_comp, ← Category.assoc, h1]
    _ = (S₁.map F).homologyπ ≫ canHomology F S₁ ≫ F.map (ShortComplex.homologyMap φ) :=
        Category.assoc _ _ _

lemma canHomology_eq_mapHomologyIso [PreservesFiniteColimits F] (S : ShortComplex B) :
    canHomology F S = (S.mapHomologyIso F).hom := by
  apply (cancel_epi (S.map F).homologyπ).1
  dsimp only [canHomology]
  rw [ShortComplex.π_descHomology]
  have hcyc : cyclesComp F S = (S.mapCyclesIso F).hom := by
    apply Fork.IsLimit.hom_ext (KernelFork.mapIsLimit _ S.cyclesIsKernel F)
    change cyclesComp F S ≫ F.map S.iCycles = (S.mapCyclesIso F).hom ≫ F.map S.iCycles
    rw [cyclesComp_comp_iCycles, ShortComplex.mapCyclesIso_hom_iCycles]
  rw [hcyc]
  have hπ : (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
    let hl := S.homologyData.left
    have h₁ : (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
        (S.map F).leftHomologyπ ≫ (hl.map F).leftHomologyIso.hom := by
      change ((S.map F).leftHomologyπ ≫ (S.map F).leftHomologyIso.hom) ≫
          ((S.map F).leftHomologyIso.inv ≫ (hl.map F).leftHomologyIso.hom) =
        (S.map F).leftHomologyπ ≫ (hl.map F).leftHomologyIso.hom
      rw [Category.assoc, Iso.hom_inv_id_assoc]
    have h₃ : (S.map F).leftHomologyπ ≫ (hl.map F).leftHomologyIso.hom =
        (hl.map F).cyclesIso.hom ≫ (hl.map F).π := by
      dsimp [ShortComplex.LeftHomologyData.cyclesIso, ShortComplex.LeftHomologyData.leftHomologyIso,
        ShortComplex.leftHomologyπ]
      exact ShortComplex.leftHomologyπ_naturality' (𝟙 (S.map F)) (S.map F).leftHomologyData
        (hl.map F)
    have h₄ : (hl.map F).cyclesIso.hom = (S.mapCyclesIso F).hom ≫ F.map hl.cyclesIso.hom := by
      apply (cancel_mono (F.map hl.i)).1
      have ha : (hl.map F).cyclesIso.hom ≫ F.map hl.i = (S.map F).iCycles :=
        ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i _
      have hb : hl.cyclesIso.hom ≫ hl.i = S.iCycles :=
        ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i _
      have hc : ((S.mapCyclesIso F).hom ≫ F.map hl.cyclesIso.hom) ≫ F.map hl.i =
          (S.map F).iCycles := by
        rw [Category.assoc, ← F.map_comp, hb, ShortComplex.mapCyclesIso_hom_iCycles]
      exact ha.trans hc.symm
    have h₅ : hl.cyclesIso.hom ≫ hl.π = S.homologyπ := by
      dsimp [ShortComplex.homologyπ, ShortComplex.leftHomologyπ,
        ShortComplex.LeftHomologyData.cyclesIso, ShortComplex.leftHomologyIso, hl]
      exact (ShortComplex.leftHomologyπ_naturality' (𝟙 S) S.leftHomologyData hl).symm
    have h₆ : (hl.map F).cyclesIso.hom ≫ (hl.map F).π =
        (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
      change (hl.map F).cyclesIso.hom ≫ F.map hl.π = (S.mapCyclesIso F).hom ≫ F.map S.homologyπ
      rw [h₄]
      change ((S.mapCyclesIso F).hom ≫ F.map hl.cyclesIso.hom) ≫ F.map hl.π =
        (S.mapCyclesIso F).hom ≫ F.map S.homologyπ
      rw [Category.assoc, ← F.map_comp, h₅]
      rfl
    exact (h₁.trans h₃).trans h₆
  exact hπ.symm

end CanHomology

lemma totAug_comp_totProjZero {D : Type u} [Category.{v} D] [Abelian D]
    {M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    {L : CochainComplex D ℕ} (α : L ⟶ M.X 0) (hα : α ≫ M.d 0 1 = 0) :
    totAug α hα ≫ totProjZero M = α := by
  ext n
  dsimp [totAug, totProjZero]
  rw [Category.assoc, M.ι_totalDesc]
  simp

/-! ## Section 2: Horseshoe Lemma for Injective Resolutions -/

section Horseshoe

variable {B : Type u} [Category.{v} B] [Abelian B]

/-- The degree-0 augmentation morphism `X ⟶ I.cocomplex.X 0` with explicit domain `X`. -/
noncomputable def resIota {X : B} (I : InjectiveResolution X) : X ⟶ I.cocomplex.X 0 :=
  I.ι.f 0

instance {X : B} (I : InjectiveResolution X) : Mono (resIota I) :=
  inferInstanceAs (Mono (I.ι.f 0))

@[simp]
lemma resIota_comp_d {X : B} (I : InjectiveResolution X) :
    resIota I ≫ I.cocomplex.d 0 1 = 0 :=
  I.ι_f_zero_comp_complex_d

/-- Degree-0 extension morphism for the Horseshoe Lemma. -/
noncomputable def horseshoeAlpha {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) : S.X₂ ⟶ IA.cocomplex.X 0 :=
  @Injective.factorThru _ _ _ _ _ _ (resIota IA) S.f hS.mono_f

@[simp]
lemma horseshoeAlpha_comm {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) :
    S.f ≫ horseshoeAlpha hS IA = resIota IA :=
  @Injective.comp_factorThru _ _ _ _ _ _ (resIota IA) S.f hS.mono_f

/-- The augmentation `S.X₂ ⟶ IA^0 ⊞ IC^0` in the Horseshoe Lemma. -/
noncomputable def horseshoeIota0 {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    S.X₂ ⟶ IA.cocomplex.X 0 ⊞ IC.cocomplex.X 0 :=
  biprod.lift (horseshoeAlpha hS IA) (S.g ≫ resIota IC)

/-- The off-diagonal morphism `h 0 : IC^0 ⟶ IA^1` in the Horseshoe Lemma. -/
noncomputable def horseshoeH0 {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    IC.cocomplex.X 0 ⟶ IA.cocomplex.X 1 :=
  let u0 : S.X₃ ⟶ IA.cocomplex.X 1 :=
    hS.gIsCokernel.desc (CokernelCofork.ofπ (-(horseshoeAlpha hS IA ≫ IA.cocomplex.d 0 1)) (by
      rw [comp_neg, ← Category.assoc, horseshoeAlpha_comm, resIota_comp_d, neg_zero]))
  Injective.factorThru u0 (resIota IC)

lemma horseshoeH0_comm {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    S.g ≫ resIota IC ≫ horseshoeH0 hS IA IC = -(horseshoeAlpha hS IA ≫ IA.cocomplex.d 0 1) := by
  dsimp [horseshoeH0]
  rw [Injective.comp_factorThru]
  exact Cofork.IsColimit.π_desc hS.gIsCokernel

/-- The off-diagonal morphism `h 1 : IC^1 ⟶ IA^2` in the Horseshoe Lemma. -/
noncomputable def horseshoeH1 {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    IC.cocomplex.X 1 ⟶ IA.cocomplex.X 2 :=
  IC.exact₀.descToInjective (-(horseshoeH0 hS IA IC ≫ IA.cocomplex.d 1 2)) (by
    have : Epi S.g := hS.epi_g
    apply (cancel_epi S.g).1
    change S.g ≫ resIota IC ≫ (-(horseshoeH0 hS IA IC ≫ IA.cocomplex.d 1 2)) = S.g ≫ 0
    rw [comp_zero, comp_neg, comp_neg, ← Category.assoc, ← Category.assoc,
      Category.assoc S.g (resIota IC) (horseshoeH0 hS IA IC), horseshoeH0_comm hS IA IC,
      neg_comp, Category.assoc, HomologicalComplex.d_comp_d, comp_zero, neg_zero, neg_zero])

lemma horseshoeH1_comm {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    IC.cocomplex.d 0 1 ≫ horseshoeH1 hS IA IC = -(horseshoeH0 hS IA IC ≫ IA.cocomplex.d 1 2) :=
  IC.exact₀.comp_descToInjective _ _

/-- Inductive construction of the off-diagonal morphisms `h n : IC^n ⟶ IA^(n+1)`. -/
noncomputable def horseshoeHPair {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    (n : ℕ) → Σ' (h : IC.cocomplex.X n ⟶ IA.cocomplex.X (n + 1))
      (h' : IC.cocomplex.X (n + 1) ⟶ IA.cocomplex.X (n + 2)),
      IC.cocomplex.d n (n + 1) ≫ h' = -(h ≫ IA.cocomplex.d (n + 1) (n + 2))
  | 0 => ⟨horseshoeH0 hS IA IC, horseshoeH1 hS IA IC, horseshoeH1_comm hS IA IC⟩
  | n + 1 =>
    let prev := horseshoeHPair hS IA IC n
    let h'' : IC.cocomplex.X (n + 2) ⟶ IA.cocomplex.X (n + 3) :=
      (IC.exact_succ n).descToInjective (-(prev.2.1 ≫ IA.cocomplex.d (n + 2) (n + 3))) (by
        rw [comp_neg, ← Category.assoc, prev.2.2, neg_comp, Category.assoc,
          HomologicalComplex.d_comp_d, comp_zero, neg_zero, neg_zero])
    ⟨prev.2.1, h'', (IC.exact_succ n).comp_descToInjective _ _⟩

/-- The off-diagonal morphism `h n : IC^n ⟶ IA^(n+1)` in the Horseshoe Lemma. -/
noncomputable def horseshoeH {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) (n : ℕ) :
    IC.cocomplex.X n ⟶ IA.cocomplex.X (n + 1) :=
  (horseshoeHPair hS IA IC n).1

lemma horseshoeH_zero {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    horseshoeH hS IA IC 0 = horseshoeH0 hS IA IC := rfl

lemma horseshoeH_comm {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) (n : ℕ) :
    IC.cocomplex.d n (n + 1) ≫ horseshoeH hS IA IC (n + 1) =
      -(horseshoeH hS IA IC n ≫ IA.cocomplex.d (n + 1) (n + 2)) :=
  (horseshoeHPair hS IA IC n).2.2

/-- The differential on `IA^n ⊞ IC^n` in the Horseshoe Lemma. -/
noncomputable def horseshoeD {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) (n : ℕ) :
    IA.cocomplex.X n ⊞ IC.cocomplex.X n ⟶
      IA.cocomplex.X (n + 1) ⊞ IC.cocomplex.X (n + 1) :=
  biprod.desc (IA.cocomplex.d n (n + 1) ≫ biprod.inl)
    (horseshoeH hS IA IC n ≫ biprod.inl + IC.cocomplex.d n (n + 1) ≫ biprod.inr)

/-- The cochain complex `n ↦ IA^n ⊞ IC^n` of the Horseshoe Lemma. -/
noncomputable def horseshoeCocomplex {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    CochainComplex B ℕ :=
  CochainComplex.of (fun n => IA.cocomplex.X n ⊞ IC.cocomplex.X n) (horseshoeD hS IA IC) fun n => by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp [horseshoeD, Category.assoc]
      · simp [horseshoeD, Category.assoc]
    · apply biprod.hom_ext
      · simp [horseshoeD, Category.assoc, horseshoeH_comm]
      · simp [horseshoeD, Category.assoc]

lemma horseshoeCocomplex_d {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) (n : ℕ) :
    (horseshoeCocomplex hS IA IC).d n (n + 1) = horseshoeD hS IA IC n := by
  dsimp [horseshoeCocomplex]
  exact CochainComplex.of_d _ _ n

/-- Inclusion `IA.cocomplex ⟶ horseshoeCocomplex` given degreewise by `biprod.inl`. -/
noncomputable def horseshoeInl {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    IA.cocomplex ⟶ horseshoeCocomplex hS IA IC where
  f _ := biprod.inl
  comm' i j hij := by
    subst hij
    rw [horseshoeCocomplex_d]
    change biprod.inl ≫ horseshoeD hS IA IC i = IA.cocomplex.d i (i + 1) ≫ biprod.inl
    simp [horseshoeD]

/-- Projection `horseshoeCocomplex ⟶ IC.cocomplex` given degreewise by `biprod.snd`. -/
noncomputable def horseshoeSnd {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    horseshoeCocomplex hS IA IC ⟶ IC.cocomplex where
  f _ := biprod.snd
  comm' i j hij := by
    subst hij
    rw [horseshoeCocomplex_d]
    change biprod.snd ≫ IC.cocomplex.d i (i + 1) = horseshoeD hS IA IC i ≫ biprod.snd
    apply biprod.hom_ext' <;> simp [horseshoeD]

lemma horseshoe_inl_comp_snd {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    horseshoeInl hS IA IC ≫ horseshoeSnd hS IA IC = 0 := by
  ext n
  dsimp [horseshoeInl, horseshoeSnd]
  exact biprod.inl_snd

lemma horseshoe_shortExact {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    (ShortComplex.mk (horseshoeInl hS IA IC) (horseshoeSnd hS IA IC)
      (horseshoe_inl_comp_snd hS IA IC)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  exact (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact

lemma horseshoeIota0_comp_d {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    horseshoeIota0 hS IA IC ≫ (horseshoeCocomplex hS IA IC).d 0 1 = 0 := by
  rw [horseshoeCocomplex_d]
  change horseshoeIota0 hS IA IC ≫ horseshoeD hS IA IC 0 = 0
  apply biprod.hom_ext
  · simp [horseshoeIota0, horseshoeD, horseshoeH_zero, horseshoeH0_comm]
  · simp [horseshoeIota0, horseshoeD]

/-- The Horseshoe Lemma: an injective resolution `IB` of `S.X₂` with `IB.X n = IA.X n ⊞ IC.X n`. -/
noncomputable def horseshoeRes {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    InjectiveResolution S.X₂ where
  cocomplex := horseshoeCocomplex hS IA IC
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨horseshoeIota0 hS IA IC, horseshoeIota0_comp_d hS IA IC⟩
  injective n := by dsimp [horseshoeCocomplex]; infer_instance
  quasiIso := by
    rw [quasiIso_iff]
    intro n
    let S₁ : ShortComplex (CochainComplex B ℕ) :=
      ShortComplex.mk ((CochainComplex.single₀ B).map S.f)
        ((CochainComplex.single₀ B).map S.g) (by rw [← Functor.map_comp, S.zero, Functor.map_zero])
    let S₂ : ShortComplex (CochainComplex B ℕ) :=
      ShortComplex.mk (horseshoeInl hS IA IC) (horseshoeSnd hS IA IC)
        (horseshoe_inl_comp_snd hS IA IC)
    have hS₁ : S₁.ShortExact := by
      rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
      intro k
      cases k with
      | zero =>
        refine (ShortComplex.shortExact_iff_of_iso ?_).2 hS
        exact ShortComplex.isoMk
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 S.X₁)
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 S.X₂)
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 S.X₃)
          (by
            change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 S.X₁).hom ≫ S.f =
              ((CochainComplex.single₀ B).map S.f).f 0 ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 S.X₂).hom
            rw [HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc,
              Iso.inv_hom_id, Category.comp_id])
          (by
            change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 S.X₂).hom ≫ S.g =
              ((CochainComplex.single₀ B).map S.g).f 0 ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 S.X₃).hom
            rw [HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc,
              Iso.inv_hom_id, Category.comp_id])
      | succ k =>
        exact
          { exact := ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)
            mono_f := ⟨fun _ _ _ => (isZero_zero B).eq_of_tgt _ _⟩
            epi_g := ⟨fun _ _ _ => (isZero_zero B).eq_of_src _ _⟩ }
    have hS₂ : S₂.ShortExact := horseshoe_shortExact hS IA IC
    cases n with
    | zero =>
      rw [quasiIsoAt_iff_isIso_homologyMap]
      let ιB : (CochainComplex.single₀ B).obj S.X₂ ⟶ horseshoeCocomplex hS IA IC :=
        (CochainComplex.fromSingle₀Equiv _ _).symm
          ⟨horseshoeIota0 hS IA IC, horseshoeIota0_comp_d hS IA IC⟩
      have hιB : ιB.f 0 = horseshoeIota0 hS IA IC :=
        CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
      let φ : S₁ ⟶ S₂ :=
        { τ₁ := IA.ι
          τ₂ := ιB
          τ₃ := IC.ι
          comm₁₂ := by
            ext
            dsimp [S₁, S₂, horseshoeInl]
            rw [hιB, CochainComplex.single₀_map_f_zero]
            change resIota IA ≫ biprod.inl = S.f ≫ horseshoeIota0 hS IA IC
            apply biprod.hom_ext
            · rw [Category.assoc, biprod.inl_fst, Category.comp_id, Category.assoc,
                horseshoeIota0, biprod.lift_fst, horseshoeAlpha_comm]
            · rw [Category.assoc, biprod.inl_snd, comp_zero, Category.assoc,
                horseshoeIota0, biprod.lift_snd, ← Category.assoc, S.zero, zero_comp]
          comm₂₃ := by
            ext
            dsimp [S₁, S₂, horseshoeSnd]
            rw [hιB, CochainComplex.single₀_map_f_zero]
            change horseshoeIota0 hS IA IC ≫ biprod.snd = S.g ≫ resIota IC
            simp [horseshoeIota0] }
      have h1_1 : IsZero (S₂.X₁.homology 1) := by
        rw [← HomologicalComplex.exactAt_iff_isZero_homology]
        exact IA.cocomplex_exactAt_succ 0
      have h0_ex₁ : (ShortComplex.mk (HomologicalComplex.homologyMap S₁.f 0)
          (HomologicalComplex.homologyMap S₁.g 0)
          (by rw [← HomologicalComplex.homologyMap_comp, S₁.zero,
            HomologicalComplex.homologyMap_zero])).ShortExact :=
        { exact := hS₁.homology_exact₂ 0
          mono_f := by
            have := hS₁.mono_f
            exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel S₁.f 0 (by simp)
          epi_g := by
            have h1z : IsZero (S₁.X₁.homology 1) := by
              rw [← HomologicalComplex.exactAt_iff_isZero_homology]
              exact CochainComplex.exactAt_succ_single_obj _ _
            exact (hS₁.homology_exact₃ 0 1 (by simp)).epi_f (h1z.eq_of_tgt _ _) }
      have h0_ex₂ : (ShortComplex.mk (HomologicalComplex.homologyMap S₂.f 0)
          (HomologicalComplex.homologyMap S₂.g 0)
          (by rw [← HomologicalComplex.homologyMap_comp, S₂.zero,
            HomologicalComplex.homologyMap_zero])).ShortExact :=
        { exact := hS₂.homology_exact₂ 0
          mono_f := by
            have := hS₂.mono_f
            exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel S₂.f 0 (by simp)
          epi_g := (hS₂.homology_exact₃ 0 1 (by simp)).epi_f (h1_1.eq_of_tgt _ _) }
      let ψ : ShortComplex.mk (HomologicalComplex.homologyMap S₁.f 0)
            (HomologicalComplex.homologyMap S₁.g 0)
            (by rw [← HomologicalComplex.homologyMap_comp, S₁.zero,
              HomologicalComplex.homologyMap_zero]) ⟶
          ShortComplex.mk (HomologicalComplex.homologyMap S₂.f 0)
            (HomologicalComplex.homologyMap S₂.g 0)
            (by rw [← HomologicalComplex.homologyMap_comp, S₂.zero,
              HomologicalComplex.homologyMap_zero]) :=
        { τ₁ := HomologicalComplex.homologyMap φ.τ₁ 0
          τ₂ := HomologicalComplex.homologyMap φ.τ₂ 0
          τ₃ := HomologicalComplex.homologyMap φ.τ₃ 0
          comm₁₂ := by simp [← HomologicalComplex.homologyMap_comp, φ.comm₁₂]
          comm₂₃ := by simp [← HomologicalComplex.homologyMap_comp, φ.comm₂₃] }
      exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' ψ h0_ex₁ h0_ex₂
        (inferInstanceAs (IsIso (HomologicalComplex.homologyMap IA.ι 0)))
        (inferInstanceAs (IsIso (HomologicalComplex.homologyMap IC.ι 0)))
    | succ k =>
      rw [quasiIsoAt_iff_exactAt]
      · exact hS₂.exactAt_X₂ (k + 1) (IA.cocomplex_exactAt_succ k) (IC.cocomplex_exactAt_succ k)
      · exact CochainComplex.exactAt_succ_single_obj _ _

lemma resIota_horseshoeRes {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    resIota (horseshoeRes hS IA IC) = horseshoeIota0 hS IA IC :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

lemma resIota_horseshoeRes_inl {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    resIota IA ≫ (horseshoeInl hS IA IC).f 0 = S.f ≫ resIota (horseshoeRes hS IA IC) := by
  rw [resIota_horseshoeRes]
  change resIota IA ≫ biprod.inl = S.f ≫ horseshoeIota0 hS IA IC
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.inl_fst, Category.comp_id, Category.assoc,
      horseshoeIota0, biprod.lift_fst, horseshoeAlpha_comm]
  · rw [Category.assoc, biprod.inl_snd, comp_zero, Category.assoc,
      horseshoeIota0, biprod.lift_snd, ← Category.assoc, S.zero, zero_comp]

lemma resIota_horseshoeRes_snd {S : ShortComplex B} (hS : S.ShortExact)
    (IA : InjectiveResolution S.X₁) (IC : InjectiveResolution S.X₃) :
    resIota (horseshoeRes hS IA IC) ≫ (horseshoeSnd hS IA IC).f 0 = S.g ≫ resIota IC := by
  rw [resIota_horseshoeRes]
  change horseshoeIota0 hS IA IC ≫ biprod.snd = S.g ≫ resIota IC
  exact biprod.lift_snd _ _

end Horseshoe

/-! ## Section 3: Construction of Cartan-Eilenberg Injective Resolutions (Conjunct 1) -/

section CartanEilenberg

variable {B : Type u} [Category.{v} B] [Abelian B]

/-- Transport an `InjectiveResolution` along an isomorphism of cochain complexes. -/
noncomputable abbrev resOfIso {X : B} (I : InjectiveResolution X) {L : CochainComplex B ℕ}
    (e : I.cocomplex ≅ L) : InjectiveResolution X where
  cocomplex := L
  ι := I.ι ≫ e.hom
  injective n := Injective.of_iso ((HomologicalComplex.eval B (ComplexShape.up ℕ) n).mapIso e)
    (I.injective n)
  quasiIso := quasiIso_comp I.ι e.hom

/-- The `q`-th horizontal boundary object `B^q(K) = ker (K.homologyπ q)`. -/
noncomputable abbrev bdry (K : CochainComplex B ℕ) (q : ℕ) : B :=
  kernel (K.homologyπ q)

lemma sesBZH_shortExact (K : CochainComplex B ℕ) (q : ℕ) :
    (ShortComplex.mk (kernel.ι (K.homologyπ q)) (K.homologyπ q)
      (kernel.condition (K.homologyπ q))).ShortExact where
  exact := ShortComplex.exact_kernel (K.homologyπ q)
  mono_f := inferInstance
  epi_g := inferInstance

/-- The canonical epimorphism `K.X q ⟶ bdry K (q + 1)` induced by `K.d q (q + 1)`. -/
noncomputable def toBdry (K : CochainComplex B ℕ) (q : ℕ) : K.X q ⟶ bdry K (q + 1) :=
  kernel.lift (K.homologyπ (q + 1)) (K.toCycles q (q + 1)) (K.toCycles_comp_homologyπ q (q + 1))

@[simp]
lemma toBdry_comp_ι (K : CochainComplex B ℕ) (q : ℕ) :
    toBdry K q ≫ kernel.ι (K.homologyπ (q + 1)) = K.toCycles q (q + 1) :=
  kernel.lift_ι _ _ _

lemma toBdry_comp_ι_iCycles (K : CochainComplex B ℕ) (q : ℕ) :
    toBdry K q ≫ kernel.ι (K.homologyπ (q + 1)) ≫ K.iCycles (q + 1) = K.d q (q + 1) := by
  rw [← Category.assoc, toBdry_comp_ι, HomologicalComplex.toCycles_i]

lemma iCycles_comp_toBdry (K : CochainComplex B ℕ) (q : ℕ) :
    K.iCycles q ≫ toBdry K q = 0 := by
  apply (cancel_mono (kernel.ι (K.homologyπ (q + 1)))).1
  apply (cancel_mono (K.iCycles (q + 1))).1
  rw [Category.assoc, Category.assoc, toBdry_comp_ι_iCycles, zero_comp, zero_comp]
  exact K.iCycles_d q (q + 1)

instance epi_toBdry (K : CochainComplex B ℕ) (q : ℕ) : Epi (toBdry K q) := by
  let S : ShortComplex B := ShortComplex.mk (K.toCycles q (q + 1)) (K.homologyπ (q + 1))
    (K.toCycles_comp_homologyπ q (q + 1))
  have hS : S.Exact :=
    ShortComplex.exact_of_g_is_cokernel S (K.homologyIsCokernel (i := q) (j := q + 1) (by simp))
  have : Epi S.toCycles := hS.epi_toCycles
  let e : bdry K (q + 1) ≅ S.cycles :=
    IsLimit.conePointUniqueUpToIso (limit.isLimit _) S.cyclesIsKernel
  have hfac : toBdry K q ≫ e.hom = S.toCycles := by
    apply (cancel_mono S.iCycles).1
    rw [Category.assoc]
    have he : e.hom ≫ S.iCycles = kernel.ι (K.homologyπ (q + 1)) :=
      IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) S.cyclesIsKernel
        WalkingParallelPair.zero
    rw [he, toBdry_comp_ι, S.toCycles_i]
  have hepi : Epi ((toBdry K q ≫ e.hom) ≫ e.inv) := by
    rw [hfac]; exact epi_comp _ _
  have hcancel : (toBdry K q ≫ e.hom) ≫ e.inv = toBdry K q := by simp
  rwa [hcancel] at hepi

lemma sesZKB_shortExact (K : CochainComplex B ℕ) (q : ℕ) :
    (ShortComplex.mk (K.iCycles q) (toBdry K q) (iCycles_comp_toBdry K q)).ShortExact where
  exact := by
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
      (fun k hk => K.liftCycles k (q + 1) (by simp) (by
        rw [← toBdry_comp_ι_iCycles, ← Category.assoc, hk, zero_comp]))
      (fun k hk => HomologicalComplex.liftCycles_i _ _ _ _ _)
      (fun k hk m hm => (cancel_mono (K.iCycles q)).1 (by
        rw [hm, HomologicalComplex.liftCycles_i])))
  mono_f := inferInstance
  epi_g := inferInstance

lemma isZero_bdry_zero (K : CochainComplex B ℕ) : IsZero (bdry K 0) := by
  have : IsIso (K.homologyπ 0) :=
    inferInstanceAs (IsIso (CochainComplex.isoHomologyπ₀ K).hom)
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono (kernel.ι (K.homologyπ 0))).1
  apply (cancel_mono (K.homologyπ 0)).1
  rw [Category.id_comp, kernel.condition, zero_comp, zero_comp]

section BuildCE

variable [EnoughInjectives B] (K : CochainComplex B ℕ)

/-- Chosen injective resolution of `B^q(K)`, with `ceIB K 0` strictly zero in every degree. -/
noncomputable def ceIB : (q : ℕ) → InjectiveResolution (bdry K q)
  | 0 =>
    letI : Injective (bdry K 0) :=
      Injective.of_iso (isZero_bdry_zero K).isoZero.symm inferInstance
    InjectiveResolution.self (bdry K 0)
  | q + 1 => injectiveResolution (bdry K (q + 1))

lemma isZero_ceIB_zero_X (p : ℕ) : IsZero ((ceIB K 0).cocomplex.X p) := by
  cases p with
  | zero =>
    dsimp [ceIB, InjectiveResolution.self]
    exact IsZero.of_iso (isZero_bdry_zero K)
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (bdry K 0))
  | succ p =>
    dsimp [ceIB, InjectiveResolution.self]
    exact isZero_zero B

/-- Chosen injective resolution of `H^q(K)`. -/
noncomputable def ceIH (q : ℕ) : InjectiveResolution (K.homology q) :=
  injectiveResolution (K.homology q)

/-- Horseshoe injective resolution of `Z^q(K)` from `0 → B^q(K) → Z^q(K) → H^q(K) → 0`. -/
noncomputable abbrev ceIZ (q : ℕ) : InjectiveResolution (K.cycles q) :=
  horseshoeRes (sesBZH_shortExact K q) (ceIB K q) (ceIH K q)

/-- Horseshoe injective resolution of `K.X q` from `0 → Z^q(K) → K.X q → B^{q+1}(K) → 0`. -/
noncomputable abbrev ceIJ (q : ℕ) : InjectiveResolution (K.X q) :=
  horseshoeRes (sesZKB_shortExact K q) (ceIZ K q) (ceIB K (q + 1))

/-- Inclusion `ceIB K q ⟶ ceIZ K q`. -/
noncomputable abbrev ceIBtoIZ (q : ℕ) : (ceIB K q).cocomplex ⟶ (ceIZ K q).cocomplex :=
  horseshoeInl (sesBZH_shortExact K q) (ceIB K q) (ceIH K q)

/-- Projection `ceIZ K q ⟶ ceIH K q`. -/
noncomputable abbrev ceIZtoIH (q : ℕ) : (ceIZ K q).cocomplex ⟶ (ceIH K q).cocomplex :=
  horseshoeSnd (sesBZH_shortExact K q) (ceIB K q) (ceIH K q)

/-- Inclusion `ceIZ K q ⟶ ceIJ K q`. -/
noncomputable abbrev ceIZtoIJ (q : ℕ) : (ceIZ K q).cocomplex ⟶ (ceIJ K q).cocomplex :=
  horseshoeInl (sesZKB_shortExact K q) (ceIZ K q) (ceIB K (q + 1))

/-- Projection `ceIJ K q ⟶ ceIB K (q + 1)`. -/
noncomputable abbrev ceIJtoIB (q : ℕ) : (ceIJ K q).cocomplex ⟶ (ceIB K (q + 1)).cocomplex :=
  horseshoeSnd (sesZKB_shortExact K q) (ceIZ K q) (ceIB K (q + 1))

lemma ceIBtoIZ_f (p q : ℕ) :
    ((ceIBtoIZ K q).f p : (ceIB K q).cocomplex.X p ⟶
        (ceIB K q).cocomplex.X p ⊞ (ceIH K q).cocomplex.X p) = biprod.inl := rfl

lemma ceIZtoIH_f (p q : ℕ) :
    ((ceIZtoIH K q).f p : (ceIB K q).cocomplex.X p ⊞ (ceIH K q).cocomplex.X p ⟶
        (ceIH K q).cocomplex.X p) = biprod.snd := rfl

lemma ceIZtoIJ_f (p q : ℕ) :
    ((ceIZtoIJ K q).f p : (ceIZ K q).cocomplex.X p ⟶
        (ceIZ K q).cocomplex.X p ⊞ (ceIB K (q + 1)).cocomplex.X p) = biprod.inl := rfl

lemma ceIJtoIB_f (p q : ℕ) :
    ((ceIJtoIB K q).f p : (ceIZ K q).cocomplex.X p ⊞ (ceIB K (q + 1)).cocomplex.X p ⟶
        (ceIB K (q + 1)).cocomplex.X p) = biprod.snd := rfl

/-- The horizontal differential `(ceIJ K q).X p ⟶ (ceIJ K (q + 1)).X p`. -/
noncomputable def ceDh (p q : ℕ) : (ceIJ K q).cocomplex.X p ⟶ (ceIJ K (q + 1)).cocomplex.X p :=
  (ceIJtoIB K q).f p ≫ (ceIBtoIZ K (q + 1)).f p ≫ (ceIZtoIJ K (q + 1)).f p

/-- The `p`-th row of the Cartan-Eilenberg bicomplex `J` of `K`. -/
noncomputable abbrev ceRow (p : ℕ) : CochainComplex B ℕ where
  X q := (ceIJ K q).cocomplex.X p
  d q q' := if h : q + 1 = q' then ceDh K p q ≫ eqToHom (by subst h; rfl) else 0
  shape q q' h := dif_neg h
  d_comp_d' q q' q'' h1 h2 := by
    change q + 1 = q' at h1
    change q' + 1 = q'' at h2
    subst h1 h2
    simp only [dif_pos rfl, eqToHom_refl, Category.comp_id, ceDh]
    have h0 : (ceIZtoIJ K (q + 1)).f p ≫ (ceIJtoIB K (q + 1)).f p = 0 := by
      change biprod.inl ≫ biprod.snd = 0
      exact biprod.inl_snd
    rw [Category.assoc, Category.assoc, ← Category.assoc ((ceIZtoIJ K (q + 1)).f p), h0,
      zero_comp, comp_zero, comp_zero]

/-- The Cartan-Eilenberg bicomplex `J` of `K`. -/
noncomputable abbrev ceJ : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ) where
  X p := ceRow K p
  d p p' :=
    { f := fun q => (ceIJ K q).cocomplex.d p p'
      comm' := fun q q' h => by
        change q + 1 = q' at h
        subst h
        dsimp only [ceRow]
        simp only [dif_pos rfl, eqToHom_refl, Category.comp_id, ceDh]
        have hc1 := (ceIJtoIB K q).comm p p'
        have hc2 := (ceIBtoIZ K (q + 1)).comm p p'
        have hc3 := (ceIZtoIJ K (q + 1)).comm p p'
        calc (ceIJ K q).cocomplex.d p p' ≫ (ceIJtoIB K q).f p' ≫
              (ceIBtoIZ K (q + 1)).f p' ≫ (ceIZtoIJ K (q + 1)).f p'
            = ((ceIJ K q).cocomplex.d p p' ≫ (ceIJtoIB K q).f p') ≫
              (ceIBtoIZ K (q + 1)).f p' ≫ (ceIZtoIJ K (q + 1)).f p' := (Category.assoc _ _ _).symm
          _ = ((ceIJtoIB K q).f p ≫ (ceIB K (q + 1)).cocomplex.d p p') ≫
              (ceIBtoIZ K (q + 1)).f p' ≫ (ceIZtoIJ K (q + 1)).f p' := by rw [← hc1]
          _ = (ceIJtoIB K q).f p ≫ ((ceIB K (q + 1)).cocomplex.d p p' ≫
              (ceIBtoIZ K (q + 1)).f p') ≫ (ceIZtoIJ K (q + 1)).f p' := by
              rw [Category.assoc, Category.assoc]
          _ = (ceIJtoIB K q).f p ≫ ((ceIBtoIZ K (q + 1)).f p ≫
              (ceIZ K (q + 1)).cocomplex.d p p') ≫ (ceIZtoIJ K (q + 1)).f p' := by rw [← hc2]
          _ = (ceIJtoIB K q).f p ≫ (ceIBtoIZ K (q + 1)).f p ≫
              ((ceIZ K (q + 1)).cocomplex.d p p' ≫ (ceIZtoIJ K (q + 1)).f p') := by
              rw [Category.assoc]
          _ = (ceIJtoIB K q).f p ≫ (ceIBtoIZ K (q + 1)).f p ≫
              ((ceIZtoIJ K (q + 1)).f p ≫ (ceIJ K (q + 1)).cocomplex.d p p') := by rw [← hc3]
          _ = ((ceIJtoIB K q).f p ≫ (ceIBtoIZ K (q + 1)).f p ≫
              (ceIZtoIJ K (q + 1)).f p) ≫ (ceIJ K (q + 1)).cocomplex.d p p' := by
              rw [Category.assoc, Category.assoc] }
  shape p p' h := by
    ext q
    exact (ceIJ K q).cocomplex.shape p p' h
  d_comp_d' p p' p'' _ _ := by
    ext q
    exact (ceIJ K q).cocomplex.d_comp_d p p' p''

lemma ceJ_d_h (p q : ℕ) : ((ceJ K).X p).d q (q + 1) = ceDh K p q := by
  dsimp only [ceJ, ceRow]
  rw [dif_pos rfl, eqToHom_refl, Category.comp_id]

lemma ceJ_d_v (p p' q : ℕ) : ((ceJ K).d p p').f q = (ceIJ K q).cocomplex.d p p' := rfl

/-- The augmentation `ε : K ⟶ (ceJ K).X 0`. -/
noncomputable def ceEps : K ⟶ (ceJ K).X 0 where
  f q := resIota (ceIJ K q)
  comm' q q' h := by
    subst h
    rw [ceJ_d_h, ceDh]
    have h1 : resIota (ceIJ K q) ≫ (ceIJtoIB K q).f 0 = toBdry K q ≫ resIota (ceIB K (q + 1)) :=
      resIota_horseshoeRes_snd (sesZKB_shortExact K q) (ceIZ K q) (ceIB K (q + 1))
    have h2 : resIota (ceIB K (q + 1)) ≫ (ceIBtoIZ K (q + 1)).f 0 =
        kernel.ι (K.homologyπ (q + 1)) ≫ resIota (ceIZ K (q + 1)) :=
      resIota_horseshoeRes_inl (sesBZH_shortExact K (q + 1)) (ceIB K (q + 1)) (ceIH K (q + 1))
    have h3 : resIota (ceIZ K (q + 1)) ≫ (ceIZtoIJ K (q + 1)).f 0 =
        K.iCycles (q + 1) ≫ resIota (ceIJ K (q + 1)) :=
      resIota_horseshoeRes_inl (sesZKB_shortExact K (q + 1)) (ceIZ K (q + 1)) (ceIB K (q + 2))
    calc resIota (ceIJ K q) ≫ (ceIJtoIB K q).f 0 ≫
          (ceIBtoIZ K (q + 1)).f 0 ≫ (ceIZtoIJ K (q + 1)).f 0
        = (resIota (ceIJ K q) ≫ (ceIJtoIB K q).f 0) ≫
          (ceIBtoIZ K (q + 1)).f 0 ≫ (ceIZtoIJ K (q + 1)).f 0 := (Category.assoc _ _ _).symm
      _ = (toBdry K q ≫ resIota (ceIB K (q + 1))) ≫
          (ceIBtoIZ K (q + 1)).f 0 ≫ (ceIZtoIJ K (q + 1)).f 0 := by rw [h1]
      _ = toBdry K q ≫ (resIota (ceIB K (q + 1)) ≫ (ceIBtoIZ K (q + 1)).f 0) ≫
          (ceIZtoIJ K (q + 1)).f 0 := by rw [Category.assoc, Category.assoc]
      _ = toBdry K q ≫ (kernel.ι (K.homologyπ (q + 1)) ≫ resIota (ceIZ K (q + 1))) ≫
          (ceIZtoIJ K (q + 1)).f 0 := by rw [h2]
      _ = toBdry K q ≫ kernel.ι (K.homologyπ (q + 1)) ≫
          (resIota (ceIZ K (q + 1)) ≫ (ceIZtoIJ K (q + 1)).f 0) := by rw [Category.assoc]
      _ = toBdry K q ≫ kernel.ι (K.homologyπ (q + 1)) ≫
          (K.iCycles (q + 1) ≫ resIota (ceIJ K (q + 1))) := by rw [h3]
      _ = (toBdry K q ≫ kernel.ι (K.homologyπ (q + 1)) ≫ K.iCycles (q + 1)) ≫
          resIota (ceIJ K (q + 1)) := by rw [Category.assoc, Category.assoc]
      _ = K.d q (q + 1) ≫ resIota (ceIJ K (q + 1)) := by rw [toBdry_comp_ι_iCycles]

lemma ceEps_comp_d : ceEps K ≫ (ceJ K).d 0 1 = 0 := by
  ext q
  exact resIota_comp_d (ceIJ K q)

/-- Degreewise isomorphism `(ceIZ K q).cocomplex.X p ≅ ((ceJ K).X p).cycles q`. -/
noncomputable def ceCyclesXIso (p q : ℕ) :
    (ceIZ K q).cocomplex.X p ≅ ((ceJ K).X p).cycles q := by
  have h0 : (ceIZtoIJ K q).f p ≫ ((ceJ K).X p).d q (q + 1) = 0 := by
    rw [ceJ_d_h, ceDh]
    have h0' : (ceIZtoIJ K q).f p ≫ (ceIJtoIB K q).f p = 0 := by
      change biprod.inl ≫ biprod.snd = 0; exact biprod.inl_snd
    rw [← Category.assoc, h0', zero_comp]
  let fst_pq : (ceIJ K q).cocomplex.X p ⟶ (ceIZ K q).cocomplex.X p :=
    (biprod.fst : (ceIZ K q).cocomplex.X p ⊞ (ceIB K (q + 1)).cocomplex.X p ⟶ _)
  let snd_pq : (ceIJ K q).cocomplex.X p ⟶ (ceIB K (q + 1)).cocomplex.X p :=
    (biprod.snd : (ceIZ K q).cocomplex.X p ⊞ (ceIB K (q + 1)).cocomplex.X p ⟶ _)
  have hker : IsLimit (KernelFork.ofι ((ceIZtoIJ K q).f p) h0) := by
    refine KernelFork.IsLimit.ofι _ _
      (fun k _ => k ≫ fst_pq)
      (fun k hk => ?_)
      (fun k _ m hm => by
        rw [← hm, Category.assoc]
        have h1 : (ceIZtoIJ K q).f p ≫ fst_pq = 𝟙 _ := biprod.inl_fst
        rw [h1, Category.comp_id])
    have hk' : k ≫ snd_pq ≫ (ceIBtoIZ K (q + 1)).f p ≫ (ceIZtoIJ K (q + 1)).f p = 0 := by
      change k ≫ ceDh K p q = 0
      rw [← ceJ_d_h]; exact hk
    have hmono1 : Mono ((ceIBtoIZ K (q + 1)).f p) := inferInstanceAs (Mono biprod.inl)
    have hmono2 : Mono ((ceIZtoIJ K (q + 1)).f p) := inferInstanceAs (Mono biprod.inl)
    have hsnd : k ≫ snd_pq = 0 := by
      apply (cancel_mono ((ceIBtoIZ K (q + 1)).f p)).1
      apply (cancel_mono ((ceIZtoIJ K (q + 1)).f p)).1
      rw [zero_comp, zero_comp, Category.assoc, Category.assoc]
      exact hk'
    change (k ≫ (biprod.fst : (ceIZ K q).cocomplex.X p ⊞ _ ⟶ _)) ≫ biprod.inl = k
    apply biprod.hom_ext
    · change ((k ≫ biprod.fst) ≫ biprod.inl) ≫ biprod.fst = k ≫ biprod.fst
      rw [Category.assoc, biprod.inl_fst, Category.comp_id]
    · change ((k ≫ biprod.fst) ≫ biprod.inl) ≫ biprod.snd = k ≫ snd_pq
      rw [Category.assoc, biprod.inl_snd, comp_zero]
      exact hsnd.symm
  exact IsLimit.conePointUniqueUpToIso hker (((ceJ K).X p).cyclesIsKernel q (q + 1) (by simp))

lemma ceCyclesXIso_hom_iCycles (p q : ℕ) :
    (ceCyclesXIso K p q).hom ≫ ((ceJ K).X p).iCycles q = (ceIZtoIJ K q).f p := by
  dsimp only [ceCyclesXIso]
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- Isomorphism of cochain complexes `(ceIZ K q).cocomplex ≅ bicomplexColCycles (ceJ K) q`. -/
noncomputable def ceCyclesIso (q : ℕ) :
    (ceIZ K q).cocomplex ≅ bicomplexColCycles (ceJ K) q :=
  HomologicalComplex.Hom.isoOfComponents (fun p => ceCyclesXIso K p q) fun p p' _ => by
    apply (cancel_mono (((ceJ K).X p').iCycles q)).1
    have hL : ((ceCyclesXIso K p q).hom ≫ HomologicalComplex.cyclesMap ((ceJ K).d p p') q) ≫
        ((ceJ K).X p').iCycles q = (ceIZtoIJ K q).f p ≫ (ceIJ K q).cocomplex.d p p' := by
      rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
        ceCyclesXIso_hom_iCycles, ceJ_d_v]
    have hR : ((ceIZ K q).cocomplex.d p p' ≫ (ceCyclesXIso K p' q).hom) ≫
        ((ceJ K).X p').iCycles q = (ceIZ K q).cocomplex.d p p' ≫ (ceIZtoIJ K q).f p' := by
      rw [Category.assoc, ceCyclesXIso_hom_iCycles]
    change ((ceCyclesXIso K p q).hom ≫ HomologicalComplex.cyclesMap ((ceJ K).d p p') q) ≫
        ((ceJ K).X p').iCycles q =
      ((ceIZ K q).cocomplex.d p p' ≫ (ceCyclesXIso K p' q).hom) ≫ ((ceJ K).X p').iCycles q
    rw [hL, hR]
    exact (ceIZtoIJ K q).comm p p'

lemma ceToCycles_zero_comp (p q : ℕ) :
    ((ceJ K).X p).toCycles q (q + 1) ≫ (ceCyclesXIso K p (q + 1)).inv ≫
      (ceIZtoIH K (q + 1)).f p = 0 := by
  have htc : ((ceJ K).X p).toCycles q (q + 1) ≫ (ceCyclesXIso K p (q + 1)).inv =
      (ceIJtoIB K q).f p ≫ (ceIBtoIZ K (q + 1)).f p := by
    apply (cancel_mono (ceCyclesXIso K p (q + 1)).hom).1
    apply (cancel_mono (((ceJ K).X p).iCycles (q + 1))).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.toCycles_i,
      Category.assoc, ceCyclesXIso_hom_iCycles, ceJ_d_h, ceDh, Category.assoc]
  rw [← Category.assoc, htc, Category.assoc]
  have h0 : (ceIBtoIZ K (q + 1)).f p ≫ (ceIZtoIH K (q + 1)).f p = 0 := biprod.inl_snd
  rw [h0, comp_zero]

noncomputable def ceHomologySuccIsColimit (p q : ℕ) :
    IsColimit (CokernelCofork.ofπ
      ((ceCyclesXIso K p (q + 1)).inv ≫ (ceIZtoIH K (q + 1)).f p)
      (ceToCycles_zero_comp K p q)) := by
  let inr_pq : (ceIH K (q + 1)).cocomplex.X p ⟶ (ceIZ K (q + 1)).cocomplex.X p :=
    (biprod.inr : (ceIH K (q + 1)).cocomplex.X p ⟶
      (ceIB K (q + 1)).cocomplex.X p ⊞ (ceIH K (q + 1)).cocomplex.X p)
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun k _ => inr_pq ≫ (ceCyclesXIso K p (q + 1)).hom ≫ k)
    (fun k hk => ?_)
    (fun k _ m hm => by
      have hm' := congrArg (inr_pq ≫ (ceCyclesXIso K p (q + 1)).hom ≫ ·) hm
      rw [← Category.assoc, ← Category.assoc, Category.assoc inr_pq, Iso.hom_inv_id_assoc] at hm'
      have h1 : inr_pq ≫ (ceIZtoIH K (q + 1)).f p = 𝟙 _ := biprod.inr_snd
      rw [h1, Category.id_comp] at hm'
      exact hm')
  have htc : ((ceJ K).X p).toCycles q (q + 1) =
      (ceIJtoIB K q).f p ≫ (ceIBtoIZ K (q + 1)).f p ≫ (ceCyclesXIso K p (q + 1)).hom := by
    apply (cancel_mono (((ceJ K).X p).iCycles (q + 1))).1
    rw [HomologicalComplex.toCycles_i, Category.assoc, Category.assoc,
      ceCyclesXIso_hom_iCycles, ceJ_d_h, ceDh]
  have hcomp : (ceIBtoIZ K (q + 1)).f p ≫ (ceCyclesXIso K p (q + 1)).hom ≫ k = 0 := by
    have hepi : Epi ((ceIJtoIB K q).f p) :=
      inferInstanceAs (Epi (biprod.snd :
        (ceIZ K q).cocomplex.X p ⊞ (ceIB K (q + 1)).cocomplex.X p ⟶ _))
    apply (cancel_epi ((ceIJtoIB K q).f p)).1
    rw [comp_zero, ← Category.assoc, ← Category.assoc, Category.assoc ((ceIJtoIB K q).f p),
      ← htc, hk]
  have hinv : (ceCyclesXIso K p (q + 1)).inv ≫ (ceIZtoIH K (q + 1)).f p ≫
      inr_pq ≫ (ceCyclesXIso K p (q + 1)).hom ≫ k = k := by
    rw [Iso.inv_comp_eq]
    apply biprod.hom_ext'
    · change biprod.inl ≫ biprod.snd ≫ _ =
        (ceIBtoIZ K (q + 1)).f p ≫ (ceCyclesXIso K p (q + 1)).hom ≫ k
      rw [← Category.assoc, biprod.inl_snd, zero_comp, hcomp]
    · change biprod.inr ≫ biprod.snd ≫ _ = inr_pq ≫ (ceCyclesXIso K p (q + 1)).hom ≫ k
      rw [← Category.assoc, biprod.inr_snd, Category.id_comp]
  rw [Category.assoc]
  exact hinv

/-- Degreewise isomorphism `(ceIH K q).cocomplex.X p ≅ ((ceJ K).X p).homology q`. -/
noncomputable def ceHomologyXIso (p : ℕ) :
    (q : ℕ) → (ceIH K q).cocomplex.X p ≅ ((ceJ K).X p).homology q
  | 0 =>
    let e0 : (ceIH K 0).cocomplex.X p ≅ (ceIZ K 0).cocomplex.X p :=
      { hom := (biprod.inr : (ceIH K 0).cocomplex.X p ⟶
          (ceIB K 0).cocomplex.X p ⊞ (ceIH K 0).cocomplex.X p)
        inv := (ceIZtoIH K 0).f p
        hom_inv_id := biprod.inr_snd
        inv_hom_id := by
          apply biprod.hom_ext'
          · exact (isZero_ceIB_zero_X K p).eq_of_src _ _
          · change biprod.inr ≫ biprod.snd ≫ biprod.inr = biprod.inr ≫ 𝟙 _
            rw [← Category.assoc, biprod.inr_snd, Category.id_comp, Category.comp_id] }
    e0 ≪≫ ceCyclesXIso K p 0 ≪≫ CochainComplex.isoHomologyπ₀ ((ceJ K).X p)
  | q + 1 =>
    (IsColimit.coconePointUniqueUpToIso
      (((ceJ K).X p).homologyIsCokernel (i := q) (j := q + 1) (by simp))
      (ceHomologySuccIsColimit K p q)).symm

lemma ceHomologyXIso_inv (p q : ℕ) :
    ((ceJ K).X p).homologyπ q ≫ (ceHomologyXIso K p q).inv =
      (ceCyclesXIso K p q).inv ≫ (ceIZtoIH K q).f p := by
  cases q with
  | zero =>
    dsimp only [ceHomologyXIso, Iso.trans_inv]
    rw [← Category.assoc, ← Category.assoc]
    have h0 : ((ceJ K).X p).homologyπ 0 ≫ (CochainComplex.isoHomologyπ₀ ((ceJ K).X p)).inv =
        𝟙 _ :=
      (CochainComplex.isoHomologyπ₀ ((ceJ K).X p)).hom_inv_id
    rw [h0, Category.id_comp]
  | succ q =>
    dsimp only [ceHomologyXIso]
    exact IsColimit.comp_coconePointUniqueUpToIso_hom
      (((ceJ K).X p).homologyIsCokernel (i := q) (j := q + 1) (by simp))
      (ceHomologySuccIsColimit K p q) WalkingParallelPair.one

/-- Isomorphism of cochain complexes `(ceIH K q).cocomplex ≅ bicomplexColHomology (ceJ K) q`. -/
noncomputable def ceHomologyIso (q : ℕ) :
    (ceIH K q).cocomplex ≅ bicomplexColHomology (ceJ K) q :=
  HomologicalComplex.Hom.isoOfComponents (fun p => ceHomologyXIso K p q) fun p p' _ => by
    change (ceHomologyXIso K p q).hom ≫ HomologicalComplex.homologyMap ((ceJ K).d p p') q =
      (ceIH K q).cocomplex.d p p' ≫ (ceHomologyXIso K p' q).hom
    have hinv : HomologicalComplex.homologyMap ((ceJ K).d p p') q ≫ (ceHomologyXIso K p' q).inv =
        (ceHomologyXIso K p q).inv ≫ (ceIH K q).cocomplex.d p p' := by
      apply (cancel_epi (((ceJ K).X p).homologyπ q)).1
      rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc,
        ceHomologyXIso_inv, ← Category.assoc (((ceJ K).X p).homologyπ q), ceHomologyXIso_inv]
      have hcyc : HomologicalComplex.cyclesMap ((ceJ K).d p p') q ≫ (ceCyclesXIso K p' q).inv =
          (ceCyclesXIso K p q).inv ≫ (ceIZ K q).cocomplex.d p p' := by
        have hc : (ceCyclesXIso K p q).hom ≫ HomologicalComplex.cyclesMap ((ceJ K).d p p') q =
            (ceIZ K q).cocomplex.d p p' ≫ (ceCyclesXIso K p' q).hom :=
          (ceCyclesIso K q).hom.comm p p'
        apply (cancel_epi (ceCyclesXIso K p q).hom).1
        rw [← Category.assoc, hc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          Iso.hom_inv_id_assoc]
      rw [← Category.assoc, hcyc, Category.assoc, Category.assoc, (ceIZtoIH K q).comm p p']
    apply (cancel_mono (ceHomologyXIso K p' q).inv).1
    rw [Category.assoc, hinv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]

lemma injective_ceJ_boundaries (p q : ℕ) : Injective (kernel (((ceJ K).X p).homologyπ q)) := by
  let fst_pq : (ceIZ K q).cocomplex.X p ⟶ (ceIB K q).cocomplex.X p :=
    (biprod.fst : (ceIB K q).cocomplex.X p ⊞ (ceIH K q).cocomplex.X p ⟶ _)
  have hker : IsLimit (KernelFork.ofι ((ceIBtoIZ K q).f p ≫ (ceCyclesXIso K p q).hom) (by
      apply (cancel_mono (ceHomologyXIso K p q).inv).1
      rw [zero_comp, Category.assoc, Category.assoc, ceHomologyXIso_inv, Iso.hom_inv_id_assoc]
      exact biprod.inl_snd)) := by
    refine KernelFork.IsLimit.ofι _ _
      (fun k _ => k ≫ (ceCyclesXIso K p q).inv ≫ fst_pq)
      (fun k hk => ?_)
      (fun k _ m hm => by
        rw [← hm, Category.assoc, Category.assoc, ← Category.assoc ((ceCyclesXIso K p q).hom),
          Iso.hom_inv_id, Category.id_comp]
        have h1 : (ceIBtoIZ K q).f p ≫ fst_pq = 𝟙 _ := biprod.inl_fst
        rw [h1, Category.comp_id])
    have hsnd : k ≫ (ceCyclesXIso K p q).inv ≫ (ceIZtoIH K q).f p = 0 := by
      rw [← ceHomologyXIso_inv, ← Category.assoc, hk, zero_comp]
    apply (cancel_mono (ceCyclesXIso K p q).inv).1
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc ((ceCyclesXIso K p q).inv), ← Category.assoc k]
    let u : _ ⟶ (ceIB K q).cocomplex.X p ⊞ (ceIH K q).cocomplex.X p :=
      k ≫ (ceCyclesXIso K p q).inv
    rw [← Category.assoc k]
    change (u ≫ biprod.fst) ≫ biprod.inl = u
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.inl_fst, Category.comp_id]
    · rw [Category.assoc, biprod.inl_snd, comp_zero]
      have hsnd' : u ≫ biprod.snd = 0 := by
        calc u ≫ biprod.snd
            = k ≫ (ceCyclesXIso K p q).inv ≫ (ceIZtoIH K q).f p := Category.assoc _ _ _
          _ = 0 := hsnd
      exact hsnd'.symm
  let e : (ceIB K q).cocomplex.X p ≅ kernel (((ceJ K).X p).homologyπ q) :=
    IsLimit.conePointUniqueUpToIso hker (limit.isLimit _)
  exact Injective.of_iso e ((ceIB K q).injective p)

/-- Every cochain complex `K : CochainComplex B ℕ` in an abelian category with enough injectives
admits a Cartan-Eilenberg injective resolution. -/
noncomputable def buildCartanEilenberg : CartanEilenbergResolution K where
  J := ceJ K
  ε := ceEps K
  ε_comp_d := ceEps_comp_d K
  colRes q := resOfIso (ceIJ K q)
    (HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun _ _ _ => by
      change 𝟙 _ ≫ (ceIJ K q).cocomplex.d _ _ = (ceIJ K q).cocomplex.d _ _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])
  colRes_cocomplex _ := rfl
  colRes_ι q := by
    change (resIota (ceIJ K q) ≫ 𝟙 _) ≫ 𝟙 _ = resIota (ceIJ K q)
    rw [Category.comp_id, Category.comp_id]
  cyclesRes q := resOfIso (ceIZ K q) (ceCyclesIso K q)
  cyclesRes_cocomplex _ := rfl
  cyclesRes_ι q := by
    change (resIota (ceIZ K q) ≫ (ceCyclesXIso K 0 q).hom) ≫ 𝟙 _ =
      HomologicalComplex.cyclesMap (ceEps K) q
    rw [Category.comp_id]
    apply (cancel_mono (((ceJ K).X 0).iCycles q)).1
    rw [Category.assoc, ceCyclesXIso_hom_iCycles, HomologicalComplex.cyclesMap_i]
    exact resIota_horseshoeRes_inl (sesZKB_shortExact K q) (ceIZ K q) (ceIB K (q + 1))
  homologyRes q := resOfIso (ceIH K q) (ceHomologyIso K q)
  homologyRes_cocomplex _ := rfl
  homologyRes_ι q := by
    change (resIota (ceIH K q) ≫ (ceHomologyXIso K 0 q).hom) ≫ 𝟙 _ =
      HomologicalComplex.homologyMap (ceEps K) q
    rw [Category.comp_id]
    apply (cancel_mono (ceHomologyXIso K 0 q).inv).1
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply (cancel_epi (K.homologyπ q)).1
    rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc,
      ceHomologyXIso_inv]
    have hcyc : resIota (ceIZ K q) ≫ (ceCyclesXIso K 0 q).hom =
        HomologicalComplex.cyclesMap (ceEps K) q := by
      apply (cancel_mono (((ceJ K).X 0).iCycles q)).1
      rw [Category.assoc, ceCyclesXIso_hom_iCycles, HomologicalComplex.cyclesMap_i]
      exact resIota_horseshoeRes_inl (sesZKB_shortExact K q) (ceIZ K q) (ceIB K (q + 1))
    rw [← hcyc, Category.assoc, Iso.hom_inv_id_assoc]
    exact (resIota_horseshoeRes_snd (sesBZH_shortExact K q) (ceIB K q) (ceIH K q)).symm
  injective_boundaries p q := injective_ceJ_boundaries K p q

end BuildCE

end CartanEilenberg

/-! ## Section 4: Right Edge Morphism `eR` and Question 1 (Exact `F`) -/

section RightEdge

variable {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A]
  (G : A ⥤ B) (F : B ⥤ C) [G.Additive] [F.Additive] [PreservesFiniteLimits F]

/-- Candidate right edge morphism computed from any injective resolution `I` of `X`. -/
noncomputable def rightEdgeAt (q : ℕ) {X : A} (I : InjectiveResolution X) :
    ((G ⋙ F).rightDerived q).obj X ⟶ F.obj ((G.rightDerived q).obj X) :=
  (I.isoRightDerivedObj (G ⋙ F) q).hom ≫
    canHomology F (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).sc q) ≫
    F.map (I.isoRightDerivedObj G q).inv

lemma rightEdgeAt_naturality (q : ℕ) {X Y : A} (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) :
    ((G ⋙ F).rightDerived q).map f ≫ rightEdgeAt G F q J =
      rightEdgeAt G F q I ≫ F.map ((G.rightDerived q).map f) := by
  let φ : I.cocomplex ⟶ J.cocomplex := InjectiveResolution.desc f J I
  have hcomm : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 := InjectiveResolution.desc_commutes_zero f J I
  let Gφ := (G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  let S₁ := ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).sc q
  let S₂ := ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).sc q
  let φsc : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) q).map Gφ
  let e₁ : ((G ⋙ F).rightDerived q).obj X ⟶ (S₁.map F).homology :=
    (I.isoRightDerivedObj (G ⋙ F) q).hom
  let e₂ : ((G ⋙ F).rightDerived q).obj Y ⟶ (S₂.map F).homology :=
    (J.isoRightDerivedObj (G ⋙ F) q).hom
  let g₁ : S₁.homology ⟶ (G.rightDerived q).obj X := (I.isoRightDerivedObj G q).inv
  let g₂ : S₂.homology ⟶ (G.rightDerived q).obj Y := (J.isoRightDerivedObj G q).inv
  let m : (S₁.map F).homology ⟶ (S₂.map F).homology :=
    ShortComplex.homologyMap (F.mapShortComplex.map φsc : S₁.map F ⟶ S₂.map F)
  have hGF : ((G ⋙ F).rightDerived q).map f ≫ e₂ = e₁ ≫ m :=
    I.isoRightDerivedObj_hom_naturality f J φ hcomm (G ⋙ F) q
  have hG : g₁ ≫ (G.rightDerived q).map f = ShortComplex.homologyMap φsc ≫ g₂ :=
    I.isoRightDerivedObj_inv_naturality f J φ hcomm G q
  have hnat : m ≫ canHomology F S₂ =
      canHomology F S₁ ≫ F.map (ShortComplex.homologyMap φsc) :=
    canHomology_naturality F φsc
  change ((G ⋙ F).rightDerived q).map f ≫ e₂ ≫ canHomology F S₂ ≫ F.map g₂ =
    (e₁ ≫ canHomology F S₁ ≫ F.map g₁) ≫ F.map ((G.rightDerived q).map f)
  calc ((G ⋙ F).rightDerived q).map f ≫ e₂ ≫ canHomology F S₂ ≫ F.map g₂
      = (((G ⋙ F).rightDerived q).map f ≫ e₂) ≫ canHomology F S₂ ≫ F.map g₂ :=
        (Category.assoc _ _ _).symm
    _ = (e₁ ≫ m) ≫ canHomology F S₂ ≫ F.map g₂ := by rw [hGF]
    _ = e₁ ≫ (m ≫ canHomology F S₂) ≫ F.map g₂ := by rw [Category.assoc, Category.assoc]
    _ = e₁ ≫ (canHomology F S₁ ≫ F.map (ShortComplex.homologyMap φsc)) ≫ F.map g₂ := by rw [hnat]
    _ = e₁ ≫ canHomology F S₁ ≫ F.map (ShortComplex.homologyMap φsc ≫ g₂) := by
        rw [Category.assoc, F.map_comp]
    _ = e₁ ≫ canHomology F S₁ ≫ F.map (g₁ ≫ (G.rightDerived q).map f) := by rw [← hG]
    _ = (e₁ ≫ canHomology F S₁ ≫ F.map g₁) ≫ F.map ((G.rightDerived q).map f) := by
        rw [F.map_comp, Category.assoc, Category.assoc]

lemma rightEdgeAt_eq (q : ℕ) {X : A} (I J : InjectiveResolution X) :
    rightEdgeAt G F q I = rightEdgeAt G F q J := by
  have h := rightEdgeAt_naturality G F q (𝟙 X) I J
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- The canonical right edge natural transformation `eR : R^q(F ∘ G) ⟶ F ∘ R^q G`. -/
noncomputable def rightEdgeNatTrans (q : ℕ) :
    (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F where
  app X := rightEdgeAt G F q (injectiveResolution X)
  naturality _ _ f := rightEdgeAt_naturality G F q f _ _

lemma rightEdgeNatTrans_isRightEdge [EnoughInjectives B] (q : ℕ) :
    IsRightEdge G F q (rightEdgeNatTrans G F q) := by
  intro X I CE
  dsimp only [rightEdgeNatTrans]
  rw [rightEdgeAt_eq G F q (injectiveResolution X) I]
  dsimp only [rightEdgeAt]
  let S₁ := ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).sc q
  let S₂ := (CE.J.X 0).sc q
  let εsc : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) q).map CE.ε
  let Fε : ((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶
      (mapBicomplex F CE.J).X 0 :=
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE.ε
  have hFε : Fε ≫ (mapBicomplex F CE.J).d 0 1 = 0 := by
    change (F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE.ε ≫
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (CE.J.d 0 1) = 0
    rw [← Functor.map_comp, CE.ε_comp_d, Functor.map_zero]
  have hcomp : totAug Fε hFε ≫ totProjZero (mapBicomplex F CE.J) = Fε :=
    totAug_comp_totProjZero Fε hFε
  have hnat : canHomology F S₁ ≫ F.map (HomologicalComplex.homologyMap CE.ε q) =
      HomologicalComplex.homologyMap Fε q ≫ canHomology F S₂ :=
    (canHomology_naturality F εsc).symm
  let g₁ : S₁.homology ⟶ (G.rightDerived q).obj X := (I.isoRightDerivedObj G q).inv
  let g₁' : (G.rightDerived q).obj X ⟶ S₁.homology := (I.isoRightDerivedObj G q).hom
  let hε : S₁.homology ⟶ S₂.homology := HomologicalComplex.homologyMap CE.ε q
  have hLtail : (canHomology F S₁ ≫ F.map g₁) ≫ F.map g₁' ≫ F.map hε =
      canHomology F S₁ ≫ F.map hε := by
    rw [Category.assoc, ← Category.assoc (F.map g₁), ← F.map_comp]
    have hinv : g₁ ≫ g₁' = 𝟙 _ := (I.isoRightDerivedObj G q).inv_hom_id
    rw [hinv, F.map_id, Category.id_comp]
  let canS₂ : ((mapBicomplex F CE.J).X 0).homology q ⟶ F.obj S₂.homology := canHomology F S₂
  have hRtail : HomologicalComplex.homologyMap (totAug Fε hFε) q ≫
        HomologicalComplex.homologyMap (totProjZero (mapBicomplex F CE.J)) q ≫ canS₂ =
      HomologicalComplex.homologyMap Fε q ≫ canS₂ := by
    rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, hcomp]
  have htail : (canHomology F S₁ ≫ F.map g₁) ≫ F.map g₁' ≫ F.map hε =
      HomologicalComplex.homologyMap (totAug Fε hFε) q ≫
        HomologicalComplex.homologyMap (totProjZero (mapBicomplex F CE.J)) q ≫ canHomology F S₂ :=
    hLtail.trans (hnat.trans hRtail.symm)
  rw [Category.assoc]
  exact congrArg ((I.isoRightDerivedObj (G ⋙ F) q).hom ≫ ·) htail

lemma existsUnique_rightEdge [EnoughInjectives B] (q : ℕ) :
    ∃! (eR : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F), IsRightEdge G F q eR := by
  refine ⟨rightEdgeNatTrans G F q, rightEdgeNatTrans_isRightEdge G F q, ?_⟩
  intro eR heR
  ext X
  let I := injectiveResolution X
  let CE := buildCartanEilenberg ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
  have h1 := heR X I CE
  have h2 := rightEdgeNatTrans_isRightEdge G F q X I CE
  have heq : (eR.app X ≫ F.map (I.isoRightDerivedObj G q).hom) ≫
        F.map (HomologicalComplex.homologyMap CE.ε q) =
      ((rightEdgeNatTrans G F q).app X ≫ F.map (I.isoRightDerivedObj G q).hom) ≫
        F.map (HomologicalComplex.homologyMap CE.ε q) := by
    rw [Category.assoc, Category.assoc]
    exact h1.trans h2.symm
  have hmono_eps : Mono (HomologicalComplex.homologyMap CE.ε q) := by
    rw [← CE.homologyRes_ι q]
    change Mono (resIota (CE.homologyRes q) ≫ 𝟙 _)
    rw [Category.comp_id]
    exact inferInstance
  have : Mono (F.map (HomologicalComplex.homologyMap CE.ε q)) := Functor.map_mono F _
  have : Mono (F.map (I.isoRightDerivedObj G q).hom) := inferInstance
  exact (cancel_mono (F.map (I.isoRightDerivedObj G q).hom)).1
    ((cancel_mono (F.map (HomologicalComplex.homologyMap CE.ε q))).1 heq)

lemma rightEdge_eq_exactRightIsoAt [EnoughInjectives B] [PreservesFiniteColimits F] (q : ℕ)
    (eR : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F) (heR : IsRightEdge G F q eR)
    (X : A) (I : InjectiveResolution X) :
    eR.app X = (exactRightIsoAt G F q I).hom := by
  have heq : eR = rightEdgeNatTrans G F q :=
    (existsUnique_rightEdge G F q).unique heR (rightEdgeNatTrans_isRightEdge G F q)
  rw [heq]
  dsimp only [rightEdgeNatTrans]
  rw [rightEdgeAt_eq G F q (injectiveResolution X) I]
  dsimp only [rightEdgeAt, exactRightIsoAt]
  rw [canHomology_eq_mapHomologyIso]
  rfl

end RightEdge

/-! ## Section 5: Long Exact Sequence Quasi-Iso Lemmas and Cartan-Eilenberg Comparison -/

section QuasiIsoLES

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- If `τ₁` and `τ₃` in a morphism of short exact sequences of `ℕ`-indexed cochain complexes
are quasi-isomorphisms, then `τ₂` is also a quasi-isomorphism. -/
lemma quasiIso_τ₂ {S₁ S₂ : ShortComplex (CochainComplex D ℕ)} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hEpi : Epi (HomologicalComplex.homologyMap φ.τ₂ n) := by
    apply Abelian.epi_of_epi_of_epi_of_mono
      ((ComposableArrows.δlastFunctor ⋙ ComposableArrows.δlastFunctor).map
        (HomologicalComplex.HomologySequence.mapComposableArrows₅ φ hS₁ hS₂ n (n + 1) (by simp)))
    · exact (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₁ n (n + 1)
        (by simp)).δlast.δlast
    · exact (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₂ n (n + 1)
        (by simp)).δlast.δlast
    · change Epi (HomologicalComplex.homologyMap φ.τ₁ n); infer_instance
    · change Epi (HomologicalComplex.homologyMap φ.τ₃ n); infer_instance
    · change Mono (HomologicalComplex.homologyMap φ.τ₁ (n + 1)); infer_instance
  have hMono : Mono (HomologicalComplex.homologyMap φ.τ₂ n) := by
    cases n with
    | zero =>
      apply Abelian.mono_of_mono_of_mono_of_mono
        (HomologicalComplex.HomologySequence.mapComposableArrows₂ φ 0)
      · exact HomologicalComplex.HomologySequence.composableArrows₂_exact hS₁ 0
      · change Mono (HomologicalComplex.homologyMap S₂.f 0)
        have := hS₂.mono_f
        exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel S₂.f 0 (by simp)
      · change Mono (HomologicalComplex.homologyMap φ.τ₁ 0); infer_instance
      · change Mono (HomologicalComplex.homologyMap φ.τ₃ 0); infer_instance
    | succ k =>
      apply Abelian.mono_of_epi_of_mono_of_mono
        ((ComposableArrows.δ₀Functor ⋙ ComposableArrows.δ₀Functor).map
          (HomologicalComplex.HomologySequence.mapComposableArrows₅ φ hS₁ hS₂ k (k + 1) (by simp)))
      · exact (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₁ k (k + 1)
          (by simp)).δ₀.δ₀
      · exact (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₂ k (k + 1)
          (by simp)).δ₀.δ₀
      · change Epi (HomologicalComplex.homologyMap φ.τ₃ k); infer_instance
      · change Mono (HomologicalComplex.homologyMap φ.τ₁ (k + 1)); infer_instance
      · change Mono (HomologicalComplex.homologyMap φ.τ₃ (k + 1)); infer_instance
  exact isIso_of_mono_of_epi _

/-- If `τ₂` and `τ₃` in a morphism of short exact sequences of `ℕ`-indexed cochain complexes
are quasi-isomorphisms, then `τ₁` is also a quasi-isomorphism. -/
lemma quasiIso_τ₁ {S₁ S₂ : ShortComplex (CochainComplex D ℕ)} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₁ := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  cases n with
  | zero =>
    apply Abelian.isIso_of_isIso_of_mono
      (HomologicalComplex.HomologySequence.mapComposableArrows₂ φ 0)
      (HomologicalComplex.HomologySequence.composableArrows₂_exact hS₁ 0)
      (HomologicalComplex.HomologySequence.composableArrows₂_exact hS₂ 0)
    · change Mono (HomologicalComplex.homologyMap S₁.f 0)
      have := hS₁.mono_f
      exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel S₁.f 0 (by simp)
    · change Mono (HomologicalComplex.homologyMap S₂.f 0)
      have := hS₂.mono_f
      exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel S₂.f 0 (by simp)
    · change IsIso (HomologicalComplex.homologyMap φ.τ₂ 0); infer_instance
    · change Mono (HomologicalComplex.homologyMap φ.τ₃ 0); infer_instance
  | succ k =>
    have hMono : Mono (HomologicalComplex.homologyMap φ.τ₁ (k + 1)) := by
      apply Abelian.mono_of_epi_of_mono_of_mono
        ((ComposableArrows.δ₀Functor ⋙ ComposableArrows.δlastFunctor).map
          (HomologicalComplex.HomologySequence.mapComposableArrows₅ φ hS₁ hS₂ k (k + 1) (by simp)))
      · exact (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₁ k (k + 1)
          (by simp)).δ₀.δlast
      · exact (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₂ k (k + 1)
          (by simp)).δ₀.δlast
      · change Epi (HomologicalComplex.homologyMap φ.τ₂ k); infer_instance
      · change Mono (HomologicalComplex.homologyMap φ.τ₃ k); infer_instance
      · change Mono (HomologicalComplex.homologyMap φ.τ₂ (k + 1)); infer_instance
    have hEpi : Epi (HomologicalComplex.homologyMap φ.τ₁ (k + 1)) := by
      apply Abelian.epi_of_epi_of_epi_of_mono
        ((ComposableArrows.δ₀Functor ⋙ ComposableArrows.δ₀Functor).map
          (HomologicalComplex.HomologySequence.mapComposableArrows₅ φ hS₁ hS₂ k (k + 1) (by simp)))
      · exact (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₁ k (k + 1)
          (by simp)).δ₀.δ₀
      · exact (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₂ k (k + 1)
          (by simp)).δ₀.δ₀
      · change Epi (HomologicalComplex.homologyMap φ.τ₃ k); infer_instance
      · change Epi (HomologicalComplex.homologyMap φ.τ₂ (k + 1)); infer_instance
      · change Mono (HomologicalComplex.homologyMap φ.τ₃ (k + 1)); infer_instance
    exact isIso_of_mono_of_epi _

end QuasiIsoLES

section HorseshoeLift

variable {B : Type u} [Category.{v} B] [Abelian B]

lemma hom_comp_f_zero {K L M : CochainComplex B ℕ} {f : K ⟶ L} {g : L ⟶ M}
    (h : f ≫ g = 0) (p : ℕ) : f.f p ≫ g.f p = 0 := by
  simpa using HomologicalComplex.congr_hom h p

/-- Bundled input data for lifting a morphism of short exact sequences from a horseshoe
injective resolution to an arbitrary short exact sequence of injective resolutions. -/
structure HorseshoeLiftData (B : Type u) [Category.{v} B] [Abelian B] where
  S : ShortComplex B
  S' : ShortComplex B
  hS : S.ShortExact
  m : S ⟶ S'
  IA : InjectiveResolution S.X₁
  IC : InjectiveResolution S.X₃
  IA' : InjectiveResolution S'.X₁
  IB' : InjectiveResolution S'.X₂
  IC' : InjectiveResolution S'.X₃
  i' : IA'.cocomplex ⟶ IB'.cocomplex
  π' : IB'.cocomplex ⟶ IC'.cocomplex
  hiπ' : i' ≫ π' = 0
  hSES' : (ShortComplex.mk i' π' hiπ').ShortExact
  hι₁' : resIota IA' ≫ i'.f 0 = S'.f ≫ resIota IB'
  hι₂' : resIota IB' ≫ π'.f 0 = S'.g ≫ resIota IC'
  φA : IA.cocomplex ⟶ IA'.cocomplex
  hφA : resIota IA ≫ φA.f 0 = m.τ₁ ≫ resIota IA'
  φC : IC.cocomplex ⟶ IC'.cocomplex
  hφC : resIota IC ≫ φC.f 0 = m.τ₃ ≫ resIota IC'

/-- Degreewise splitting of the target short exact sequence of injective resolutions. -/
noncomputable def HorseshoeLiftData.split (d : HorseshoeLiftData B) (p : ℕ) :
    (ShortComplex.mk (d.i'.f p) (d.π'.f p) (hom_comp_f_zero d.hiπ' p)).Splitting :=
  have hp : (ShortComplex.mk (d.i'.f p) (d.π'.f p) (hom_comp_f_zero d.hiπ' p)).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 d.hSES' p
  haveI : Injective (d.IA'.cocomplex.X p) := d.IA'.injective p
  hp.splittingOfInjective

lemma HorseshoeLiftData.split_r_i (d : HorseshoeLiftData B) (p : ℕ)
    {W : B} (f : W ⟶ d.IB'.cocomplex.X p) (hf : f ≫ d.π'.f p = 0) :
    (f ≫ (d.split p).r) ≫ d.i'.f p = f := by
  have hid : (d.split p).r ≫ d.i'.f p + d.π'.f p ≫ (d.split p).s = 𝟙 _ := (d.split p).id
  calc (f ≫ (d.split p).r) ≫ d.i'.f p
      = f ≫ ((d.split p).r ≫ d.i'.f p) + (f ≫ d.π'.f p) ≫ (d.split p).s := by
        rw [Category.assoc, hf, zero_comp, add_zero]
    _ = f ≫ ((d.split p).r ≫ d.i'.f p + d.π'.f p ≫ (d.split p).s) := by
        rw [Preadditive.comp_add, Category.assoc]
    _ = f := by rw [hid, Category.comp_id]

/-- Degree-0 defect morphism `D₀ : S.X₂ ⟶ IB'.X 0` for the Horseshoe morphism lift. -/
noncomputable def hlD0 (d : HorseshoeLiftData B) : d.S.X₂ ⟶ d.IB'.cocomplex.X 0 :=
  d.m.τ₂ ≫ resIota d.IB' - horseshoeAlpha d.hS d.IA ≫ d.φA.f 0 ≫ d.i'.f 0 -
    d.S.g ≫ resIota d.IC ≫ d.φC.f 0 ≫ (d.split 0).s

lemma hlD0_comp_π (d : HorseshoeLiftData B) : hlD0 d ≫ d.π'.f 0 = 0 := by
  have h0 : d.i'.f 0 ≫ d.π'.f 0 = 0 := hom_comp_f_zero d.hiπ' 0
  have hsg : (d.split 0).s ≫ d.π'.f 0 = 𝟙 _ := (d.split 0).s_g
  dsimp only [hlD0]
  rw [sub_comp, sub_comp, Category.assoc, d.hι₂', Category.assoc, Category.assoc, h0, comp_zero,
    comp_zero, sub_zero, Category.assoc, Category.assoc, Category.assoc, hsg, Category.comp_id,
    d.hφC, ← Category.assoc d.S.g, ← d.m.comm₂₃, Category.assoc, sub_self]

lemma hlD0_r_i (d : HorseshoeLiftData B) : (hlD0 d ≫ (d.split 0).r) ≫ d.i'.f 0 = hlD0 d :=
  d.split_r_i 0 (hlD0 d) (hlD0_comp_π d)

lemma hlSf_D0_r (d : HorseshoeLiftData B) : d.S.f ≫ (hlD0 d ≫ (d.split 0).r) = 0 := by
  have hmono : Mono (d.i'.f 0) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 d.hSES' 0).mono_f
  apply (cancel_mono (d.i'.f 0)).1
  rw [zero_comp, Category.assoc, hlD0_r_i]
  dsimp only [hlD0]
  rw [comp_sub, comp_sub, ← Category.assoc d.S.f d.m.τ₂, ← d.m.comm₁₂, Category.assoc, ← d.hι₁',
    ← Category.assoc d.S.f (horseshoeAlpha d.hS d.IA), horseshoeAlpha_comm,
    ← Category.assoc (resIota d.IA), d.hφA, Category.assoc, sub_self, zero_sub,
    ← Category.assoc d.S.f d.S.g, d.S.zero, zero_comp, neg_zero]

/-- Degree-0 second component `ψ₀ : IC.X 0 ⟶ IB'.X 0` for the Horseshoe morphism lift. -/
noncomputable def hlPsi0 (d : HorseshoeLiftData B) : d.IC.cocomplex.X 0 ⟶ d.IB'.cocomplex.X 0 :=
  let u0 : d.S.X₃ ⟶ d.IA'.cocomplex.X 0 :=
    d.hS.gIsCokernel.desc (CokernelCofork.ofπ (hlD0 d ≫ (d.split 0).r) (hlSf_D0_r d))
  let θ0 : d.IC.cocomplex.X 0 ⟶ d.IA'.cocomplex.X 0 := Injective.factorThru u0 (resIota d.IC)
  d.φC.f 0 ≫ (d.split 0).s + θ0 ≫ d.i'.f 0

lemma hlPsi0_comp_π (d : HorseshoeLiftData B) : hlPsi0 d ≫ d.π'.f 0 = d.φC.f 0 := by
  dsimp only [hlPsi0]
  have h0 : d.i'.f 0 ≫ d.π'.f 0 = 0 := hom_comp_f_zero d.hiπ' 0
  have hsg : (d.split 0).s ≫ d.π'.f 0 = 𝟙 _ := (d.split 0).s_g
  rw [add_comp, Category.assoc, hsg, Category.comp_id, Category.assoc, h0, comp_zero, add_zero]

lemma hlPsi0_comm_zero (d : HorseshoeLiftData B) :
    d.S.g ≫ resIota d.IC ≫ hlPsi0 d =
      d.m.τ₂ ≫ resIota d.IB' - horseshoeAlpha d.hS d.IA ≫ d.φA.f 0 ≫ d.i'.f 0 := by
  dsimp only [hlPsi0]
  have hdesc : d.S.g ≫
      d.hS.gIsCokernel.desc (CokernelCofork.ofπ (hlD0 d ≫ (d.split 0).r) (hlSf_D0_r d)) =
      hlD0 d ≫ (d.split 0).r :=
    Cofork.IsColimit.π_desc d.hS.gIsCokernel
  rw [comp_add, comp_add, ← Category.assoc (resIota d.IC) (Injective.factorThru _ _),
    Injective.comp_factorThru, ← Category.assoc d.S.g _ (d.i'.f 0), hdesc, hlD0_r_i]
  dsimp only [hlD0]
  abel

/-- Degree-0 remainder `R₀ : IC.X 0 ⟶ IB'.X 1` for the Horseshoe morphism lift. -/
noncomputable def hlR0 (d : HorseshoeLiftData B) : d.IC.cocomplex.X 0 ⟶ d.IB'.cocomplex.X 1 :=
  hlPsi0 d ≫ d.IB'.cocomplex.d 0 1 - horseshoeH d.hS d.IA d.IC 0 ≫ d.φA.f 1 ≫ d.i'.f 1 -
    d.IC.cocomplex.d 0 1 ≫ d.φC.f 1 ≫ (d.split 1).s

lemma hlR0_comp_π (d : HorseshoeLiftData B) : hlR0 d ≫ d.π'.f 1 = 0 := by
  have h0 : d.i'.f 1 ≫ d.π'.f 1 = 0 := hom_comp_f_zero d.hiπ' 1
  have hsg : (d.split 1).s ≫ d.π'.f 1 = 𝟙 _ := (d.split 1).s_g
  dsimp only [hlR0]
  rw [sub_comp, sub_comp, Category.assoc, ← d.π'.comm 0 1, ← Category.assoc (hlPsi0 d),
    hlPsi0_comp_π, Category.assoc, Category.assoc, h0, comp_zero, comp_zero, sub_zero,
    Category.assoc, Category.assoc, hsg, Category.comp_id, ← d.φC.comm 0 1, sub_self]

lemma hlR0_r_i (d : HorseshoeLiftData B) : (hlR0 d ≫ (d.split 1).r) ≫ d.i'.f 1 = hlR0 d :=
  d.split_r_i 1 (hlR0 d) (hlR0_comp_π d)

lemma hlIota_R0_r (d : HorseshoeLiftData B) : resIota d.IC ≫ (hlR0 d ≫ (d.split 1).r) = 0 := by
  have hmono : Mono (d.i'.f 1) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 d.hSES' 1).mono_f
  have hepi : Epi d.S.g := d.hS.epi_g
  apply (cancel_epi d.S.g).1
  apply (cancel_mono (d.i'.f 1)).1
  rw [comp_zero, zero_comp, Category.assoc, Category.assoc, hlR0_r_i]
  dsimp only [hlR0]
  rw [comp_sub, comp_sub, comp_sub, comp_sub,
    ← Category.assoc (resIota d.IC) (d.IC.cocomplex.d 0 1), resIota_comp_d, zero_comp, comp_zero,
    sub_zero]
  have hL : d.S.g ≫ resIota d.IC ≫ hlPsi0 d ≫ d.IB'.cocomplex.d 0 1 =
      -(horseshoeAlpha d.hS d.IA ≫ d.φA.f 0 ≫ d.i'.f 0 ≫ d.IB'.cocomplex.d 0 1) := by
    rw [← Category.assoc (resIota d.IC) (hlPsi0 d), ← Category.assoc d.S.g,
      hlPsi0_comm_zero, sub_comp, Category.assoc d.m.τ₂, resIota_comp_d, comp_zero, zero_sub,
      Category.assoc, Category.assoc]
  have hR : d.S.g ≫ resIota d.IC ≫ horseshoeH d.hS d.IA d.IC 0 ≫ d.φA.f 1 ≫ d.i'.f 1 =
      -(horseshoeAlpha d.hS d.IA ≫ d.IA.cocomplex.d 0 1 ≫ d.φA.f 1 ≫ d.i'.f 1) := by
    rw [← Category.assoc (resIota d.IC) (horseshoeH d.hS d.IA d.IC 0), ← Category.assoc d.S.g,
      horseshoeH_zero, horseshoeH0_comm, neg_comp, Category.assoc]
  rw [hL, hR, d.i'.comm 0 1, ← Category.assoc (d.φA.f 0), d.φA.comm 0 1, Category.assoc, sub_self]

/-- Degree-1 second component `ψ₁ : IC.X 1 ⟶ IB'.X 1` for the Horseshoe morphism lift. -/
noncomputable def hlPsi1 (d : HorseshoeLiftData B) : d.IC.cocomplex.X 1 ⟶ d.IB'.cocomplex.X 1 :=
  let θ1 : d.IC.cocomplex.X 1 ⟶ d.IA'.cocomplex.X 1 :=
    d.IC.exact₀.descToInjective (hlR0 d ≫ (d.split 1).r) (hlIota_R0_r d)
  d.φC.f 1 ≫ (d.split 1).s + θ1 ≫ d.i'.f 1

lemma hlPsi1_comp_π (d : HorseshoeLiftData B) : hlPsi1 d ≫ d.π'.f 1 = d.φC.f 1 := by
  dsimp only [hlPsi1]
  have h0 : d.i'.f 1 ≫ d.π'.f 1 = 0 := hom_comp_f_zero d.hiπ' 1
  have hsg : (d.split 1).s ≫ d.π'.f 1 = 𝟙 _ := (d.split 1).s_g
  rw [add_comp, Category.assoc, hsg, Category.comp_id, Category.assoc, h0, comp_zero, add_zero]

lemma hlPsi1_comm (d : HorseshoeLiftData B) :
    d.IC.cocomplex.d 0 1 ≫ hlPsi1 d =
      hlPsi0 d ≫ d.IB'.cocomplex.d 0 1 - horseshoeH d.hS d.IA d.IC 0 ≫ d.φA.f 1 ≫ d.i'.f 1 := by
  dsimp only [hlPsi1]
  rw [comp_add]
  let θ1 : d.IC.cocomplex.X 1 ⟶ d.IA'.cocomplex.X 1 :=
    d.IC.exact₀.descToInjective (hlR0 d ≫ (d.split 1).r) (hlIota_R0_r d)
  have hθ1 : d.IC.cocomplex.d 0 1 ≫ θ1 = hlR0 d ≫ (d.split 1).r :=
    d.IC.exact₀.comp_descToInjective (hlR0 d ≫ (d.split 1).r) (hlIota_R0_r d)
  have h2 : d.IC.cocomplex.d 0 1 ≫ θ1 ≫ d.i'.f 1 = hlR0 d := by
    calc d.IC.cocomplex.d 0 1 ≫ θ1 ≫ d.i'.f 1
        = (d.IC.cocomplex.d 0 1 ≫ θ1) ≫ d.i'.f 1 := (Category.assoc _ _ _).symm
      _ = (hlR0 d ≫ (d.split 1).r) ≫ d.i'.f 1 := congrArg (· ≫ d.i'.f 1) hθ1
      _ = hlR0 d := hlR0_r_i d
  change d.IC.cocomplex.d 0 1 ≫ d.φC.f 1 ≫ (d.split 1).s +
      d.IC.cocomplex.d 0 1 ≫ θ1 ≫ d.i'.f 1 = _
  rw [h2]
  dsimp only [hlR0]
  abel

/-- Inductive construction of `(ψ_n, ψ_{n+1})` for the Horseshoe morphism lift. -/
noncomputable def hlPsiPair (d : HorseshoeLiftData B) :
    (n : ℕ) → Σ' (ψ : d.IC.cocomplex.X n ⟶ d.IB'.cocomplex.X n)
      (ψ' : d.IC.cocomplex.X (n + 1) ⟶ d.IB'.cocomplex.X (n + 1)),
      (ψ ≫ d.π'.f n = d.φC.f n) ∧
      (ψ' ≫ d.π'.f (n + 1) = d.φC.f (n + 1)) ∧
      (d.IC.cocomplex.d n (n + 1) ≫ ψ' =
        ψ ≫ d.IB'.cocomplex.d n (n + 1) -
          horseshoeH d.hS d.IA d.IC n ≫ d.φA.f (n + 1) ≫ d.i'.f (n + 1))
  | 0 => ⟨hlPsi0 d, hlPsi1 d, hlPsi0_comp_π d, hlPsi1_comp_π d, hlPsi1_comm d⟩
  | n + 1 =>
    let prev := hlPsiPair d n
    let sp := d.split (n + 2)
    let R : d.IC.cocomplex.X (n + 1) ⟶ d.IB'.cocomplex.X (n + 2) :=
      prev.2.1 ≫ d.IB'.cocomplex.d (n + 1) (n + 2) -
        horseshoeH d.hS d.IA d.IC (n + 1) ≫ d.φA.f (n + 2) ≫ d.i'.f (n + 2) -
        d.IC.cocomplex.d (n + 1) (n + 2) ≫ d.φC.f (n + 2) ≫ sp.s
    have hRπ : R ≫ d.π'.f (n + 2) = 0 := by
      have h0 : d.i'.f (n + 2) ≫ d.π'.f (n + 2) = 0 := hom_comp_f_zero d.hiπ' (n + 2)
      have hsg : sp.s ≫ d.π'.f (n + 2) = 𝟙 _ := sp.s_g
      dsimp only [R]
      rw [sub_comp, sub_comp, Category.assoc, ← d.π'.comm (n + 1) (n + 2),
        ← Category.assoc prev.2.1, prev.2.2.2.1, Category.assoc, Category.assoc, h0, comp_zero,
        comp_zero, sub_zero, Category.assoc, Category.assoc, hsg, Category.comp_id,
        ← d.φC.comm (n + 1) (n + 2), sub_self]
    have hRr : (R ≫ sp.r) ≫ d.i'.f (n + 2) = R := d.split_r_i (n + 2) R hRπ
    have hdR : d.IC.cocomplex.d n (n + 1) ≫ (R ≫ sp.r) = 0 := by
      have hmono : Mono (d.i'.f (n + 2)) :=
        ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 d.hSES' (n + 2)).mono_f
      apply (cancel_mono (d.i'.f (n + 2))).1
      rw [zero_comp, Category.assoc, hRr]
      dsimp only [R]
      rw [comp_sub, comp_sub, ← Category.assoc (d.IC.cocomplex.d n (n + 1)) (d.IC.cocomplex.d _ _),
        HomologicalComplex.d_comp_d, zero_comp, sub_zero, ← Category.assoc _ prev.2.1,
        prev.2.2.2.2, sub_comp, Category.assoc prev.1, HomologicalComplex.d_comp_d, comp_zero,
        zero_sub, ← Category.assoc (d.IC.cocomplex.d n (n + 1)) (horseshoeH d.hS d.IA d.IC (n + 1)),
        horseshoeH_comm, neg_comp, Category.assoc, Category.assoc,
        Category.assoc (horseshoeH d.hS d.IA d.IC n), d.i'.comm (n + 1) (n + 2),
        ← Category.assoc (d.φA.f (n + 1)), d.φA.comm (n + 1) (n + 2),
        Category.assoc, sub_self]
    let θ : d.IC.cocomplex.X (n + 2) ⟶ d.IA'.cocomplex.X (n + 2) :=
      (d.IC.exact_succ n).descToInjective (R ≫ sp.r) hdR
    let ψ'' : d.IC.cocomplex.X (n + 2) ⟶ d.IB'.cocomplex.X (n + 2) :=
      d.φC.f (n + 2) ≫ sp.s + θ ≫ d.i'.f (n + 2)
    have hψ''π : ψ'' ≫ d.π'.f (n + 2) = d.φC.f (n + 2) := by
      have h0 : d.i'.f (n + 2) ≫ d.π'.f (n + 2) = 0 := hom_comp_f_zero d.hiπ' (n + 2)
      have hsg : sp.s ≫ d.π'.f (n + 2) = 𝟙 _ := sp.s_g
      dsimp only [ψ'']
      rw [add_comp, Category.assoc, hsg, Category.comp_id, Category.assoc, h0, comp_zero, add_zero]
    have hψ''comm : d.IC.cocomplex.d (n + 1) (n + 2) ≫ ψ'' =
        prev.2.1 ≫ d.IB'.cocomplex.d (n + 1) (n + 2) -
          horseshoeH d.hS d.IA d.IC (n + 1) ≫ d.φA.f (n + 2) ≫ d.i'.f (n + 2) := by
      dsimp only [ψ'']
      have hθ : d.IC.cocomplex.d (n + 1) (n + 2) ≫ θ = R ≫ sp.r :=
        (d.IC.exact_succ n).comp_descToInjective (R ≫ sp.r) hdR
      rw [comp_add, ← Category.assoc (d.IC.cocomplex.d (n + 1) (n + 2)) θ, hθ, hRr]
      dsimp only [R]
      abel
    ⟨prev.2.1, ψ'', prev.2.2.2.1, hψ''π, hψ''comm⟩

/-- Cochain map `(horseshoeRes d.hS d.IA d.IC).cocomplex ⟶ d.IB'.cocomplex` extending `d.m.τ₂`
and compatible with `d.φA` and `d.φC`. -/
noncomputable def horseshoeLift (d : HorseshoeLiftData B) :
    (horseshoeRes d.hS d.IA d.IC).cocomplex ⟶ d.IB'.cocomplex where
  f p := biprod.desc (d.φA.f p ≫ d.i'.f p) (hlPsiPair d p).1
  comm' p q hpq := by
    subst hpq
    change _ ≫ d.IB'.cocomplex.d p (p + 1) = (horseshoeCocomplex d.hS d.IA d.IC).d p (p + 1) ≫ _
    rw [horseshoeCocomplex_d]
    change biprod.desc (d.φA.f p ≫ d.i'.f p) (hlPsiPair d p).1 ≫ d.IB'.cocomplex.d p (p + 1) =
      horseshoeD d.hS d.IA d.IC p ≫
        biprod.desc (d.φA.f (p + 1) ≫ d.i'.f (p + 1)) (hlPsiPair d (p + 1)).1
    apply biprod.hom_ext'
    · simp only [horseshoeD, biprod.inl_desc_assoc, biprod.inl_desc, Category.assoc,
        d.i'.comm p (p + 1), ← Category.assoc (d.φA.f p), d.φA.comm p (p + 1)]
    · have hpair := (hlPsiPair d p).2.2.2.2
      simp only [horseshoeD, biprod.inr_desc_assoc, add_comp, Category.assoc, biprod.inl_desc,
        biprod.inr_desc]
      change (hlPsiPair d p).1 ≫ d.IB'.cocomplex.d p (p + 1) =
        horseshoeH d.hS d.IA d.IC p ≫ d.φA.f (p + 1) ≫ d.i'.f (p + 1) +
          d.IC.cocomplex.d p (p + 1) ≫ (hlPsiPair d p).2.1
      rw [hpair]
      abel

lemma horseshoeInl_comp_horseshoeLift (d : HorseshoeLiftData B) :
    horseshoeInl d.hS d.IA d.IC ≫ horseshoeLift d = d.φA ≫ d.i' := by
  ext p
  change biprod.inl ≫ biprod.desc (d.φA.f p ≫ d.i'.f p) _ = d.φA.f p ≫ d.i'.f p
  exact biprod.inl_desc _ _

lemma horseshoeLift_comp_π (d : HorseshoeLiftData B) :
    horseshoeLift d ≫ d.π' = horseshoeSnd d.hS d.IA d.IC ≫ d.φC := by
  ext p
  have h0 : d.i'.f p ≫ d.π'.f p = 0 := hom_comp_f_zero d.hiπ' p
  have hπ := (hlPsiPair d p).2.2.1
  change biprod.desc (d.φA.f p ≫ d.i'.f p) _ ≫ d.π'.f p = biprod.snd ≫ d.φC.f p
  apply biprod.hom_ext'
  · rw [← Category.assoc, biprod.inl_desc, Category.assoc, h0, comp_zero,
      ← Category.assoc, biprod.inl_snd, zero_comp]
  · rw [← Category.assoc, biprod.inr_desc, hπ, ← Category.assoc, biprod.inr_snd, Category.id_comp]

lemma resIota_comp_horseshoeLift (d : HorseshoeLiftData B) :
    resIota (horseshoeRes d.hS d.IA d.IC) ≫ (horseshoeLift d).f 0 =
      d.m.τ₂ ≫ resIota d.IB' := by
  rw [resIota_horseshoeRes]
  change biprod.lift (horseshoeAlpha d.hS d.IA) (d.S.g ≫ resIota d.IC) ≫
      biprod.desc (d.φA.f 0 ≫ d.i'.f 0) (hlPsi0 d) = d.m.τ₂ ≫ resIota d.IB'
  rw [biprod.lift_desc, Category.assoc, hlPsi0_comm_zero]
  abel

end HorseshoeLift

section CELift

variable {B : Type u} [Category.{v} B] [Abelian B]

lemma eqToIso_hom_f {K L : CochainComplex B ℕ} (h : K = L) (n : ℕ) :
    (eqToIso h).hom.f n = (eqToIso (congrArg (·.X n) h)).hom := by
  cases h; rfl

/-- Induced morphism on horizontal boundary objects `B^q(K) ⟶ B^q(K')` from a cochain map
`u : K ⟶ K'`. -/
noncomputable def bdryMap {K K' : CochainComplex B ℕ} (u : K ⟶ K') (q : ℕ) :
    bdry K q ⟶ bdry K' q :=
  kernel.lift (K'.homologyπ q) (kernel.ι (K.homologyπ q) ≫ HomologicalComplex.cyclesMap u q) (by
    rw [Category.assoc, ← HomologicalComplex.homologyπ_naturality, ← Category.assoc,
      kernel.condition, zero_comp])

@[simp]
lemma bdryMap_comp_ι {K K' : CochainComplex B ℕ} (u : K ⟶ K') (q : ℕ) :
    bdryMap u q ≫ kernel.ι (K'.homologyπ q) =
      kernel.ι (K.homologyπ q) ≫ HomologicalComplex.cyclesMap u q :=
  kernel.lift_ι _ _ _

lemma toBdry_naturality {K K' : CochainComplex B ℕ} (u : K ⟶ K') (q : ℕ) :
    toBdry K q ≫ bdryMap u (q + 1) = u.f q ≫ toBdry K' q := by
  apply (cancel_mono (kernel.ι (K'.homologyπ (q + 1)))).1
  apply (cancel_mono (K'.iCycles (q + 1))).1
  calc ((toBdry K q ≫ bdryMap u (q + 1)) ≫ kernel.ι (K'.homologyπ (q + 1))) ≫ K'.iCycles (q + 1)
      = toBdry K q ≫ (bdryMap u (q + 1) ≫ kernel.ι (K'.homologyπ (q + 1))) ≫
          K'.iCycles (q + 1) := by
          rw [Category.assoc, Category.assoc, ← Category.assoc (bdryMap u (q + 1))]
    _ = toBdry K q ≫ kernel.ι (K.homologyπ (q + 1)) ≫
          (HomologicalComplex.cyclesMap u (q + 1) ≫ K'.iCycles (q + 1)) := by
          rw [bdryMap_comp_ι, Category.assoc]
    _ = (toBdry K q ≫ kernel.ι (K.homologyπ (q + 1)) ≫ K.iCycles (q + 1)) ≫ u.f (q + 1) := by
          rw [HomologicalComplex.cyclesMap_i, Category.assoc, Category.assoc]
    _ = K.d q (q + 1) ≫ u.f (q + 1) := by rw [toBdry_comp_ι_iCycles]
    _ = u.f q ≫ K'.d q (q + 1) := (u.comm q (q + 1)).symm
    _ = ((u.f q ≫ toBdry K' q) ≫ kernel.ι (K'.homologyπ (q + 1))) ≫ K'.iCycles (q + 1) := by
          rw [Category.assoc, Category.assoc, toBdry_comp_ι_iCycles]

/-- Vertical cochain complex of horizontal boundaries `p ↦ B^q(J.X p)` of a bicomplex `J`. -/
noncomputable abbrev bicomplexColBdry
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q : ℕ) :
    CochainComplex B ℕ where
  X p := bdry (J.X p) q
  d p p' := bdryMap (J.d p p') q
  shape p p' h := by
    apply (cancel_mono (kernel.ι ((J.X p').homologyπ q))).1
    rw [bdryMap_comp_ι, zero_comp, J.shape p p' h, HomologicalComplex.cyclesMap_zero, comp_zero]
  d_comp_d' p p' p'' _ _ := by
    apply (cancel_mono (kernel.ι ((J.X p'').homologyπ q))).1
    rw [Category.assoc, bdryMap_comp_ι, ← Category.assoc, bdryMap_comp_ι, Category.assoc,
      ← HomologicalComplex.cyclesMap_comp, J.d_comp_d p p' p'', HomologicalComplex.cyclesMap_zero,
      comp_zero, zero_comp]

/-- Inclusion `bicomplexColBdry J q ⟶ bicomplexColCycles J q`. -/
noncomputable def colBdryToCycles
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q : ℕ) :
    bicomplexColBdry J q ⟶ bicomplexColCycles J q where
  f p := kernel.ι ((J.X p).homologyπ q)
  comm' p p' _ := (bdryMap_comp_ι (J.d p p') q).symm

/-- Projection `bicomplexColCycles J q ⟶ bicomplexColHomology J q`. -/
noncomputable def colCyclesToHomology
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q : ℕ) :
    bicomplexColCycles J q ⟶ bicomplexColHomology J q where
  f p := (J.X p).homologyπ q
  comm' p p' _ := HomologicalComplex.homologyπ_naturality (J.d p p') q

lemma colBdry_comp_homologyπ
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q : ℕ) :
    colBdryToCycles J q ≫ colCyclesToHomology J q = 0 := by
  ext p
  exact kernel.condition ((J.X p).homologyπ q)

lemma colBZH_shortExact
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q : ℕ) :
    (ShortComplex.mk (colBdryToCycles J q) (colCyclesToHomology J q)
      (colBdry_comp_homologyπ J q)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro p
  exact sesBZH_shortExact (J.X p) q

/-- Inclusion `bicomplexColCycles J q ⟶ bicomplexCol J q`. -/
noncomputable def colCyclesToCol
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q : ℕ) :
    bicomplexColCycles J q ⟶ bicomplexCol J q where
  f p := (J.X p).iCycles q
  comm' p p' _ := (HomologicalComplex.cyclesMap_i (J.d p p') q).symm

/-- Projection `bicomplexCol J q ⟶ bicomplexColBdry J (q + 1)`. -/
noncomputable def colToBdry
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q : ℕ) :
    bicomplexCol J q ⟶ bicomplexColBdry J (q + 1) where
  f p := toBdry (J.X p) q
  comm' p p' _ := toBdry_naturality (J.d p p') q

lemma colCycles_comp_toBdry
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q : ℕ) :
    colCyclesToCol J q ≫ colToBdry J q = 0 := by
  apply HomologicalComplex.hom_ext
  intro p
  exact iCycles_comp_toBdry (J.X p) q

lemma colZKB_shortExact
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q : ℕ) :
    (ShortComplex.mk (colCyclesToCol J q) (colToBdry J q)
      (colCycles_comp_toBdry J q)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro p
  exact sesZKB_shortExact (J.X p) q

/-- Transported column injective resolution with cocomplex definitionally `bicomplexCol CE.J q`. -/
noncomputable abbrev ceColResDef {K : CochainComplex B ℕ} (CE : CartanEilenbergResolution K)
    (q : ℕ) : InjectiveResolution (K.X q) :=
  resOfIso (CE.colRes q) (eqToIso (CE.colRes_cocomplex q))

/-- Transported cycles injective resolution with cocomplex definitionally
`bicomplexColCycles CE.J q`. -/
noncomputable abbrev ceCyclesResDef {K : CochainComplex B ℕ} (CE : CartanEilenbergResolution K)
    (q : ℕ) : InjectiveResolution (K.cycles q) :=
  resOfIso (CE.cyclesRes q) (eqToIso (CE.cyclesRes_cocomplex q))

/-- Transported homology injective resolution with cocomplex definitionally
`bicomplexColHomology CE.J q`. -/
noncomputable abbrev ceHomologyResDef {K : CochainComplex B ℕ} (CE : CartanEilenbergResolution K)
    (q : ℕ) : InjectiveResolution (K.homology q) :=
  resOfIso (CE.homologyRes q) (eqToIso (CE.homologyRes_cocomplex q))

lemma resIota_ceColResDef {K : CochainComplex B ℕ} (CE : CartanEilenbergResolution K) (q : ℕ) :
    resIota (ceColResDef CE q) = CE.ε.f q := by
  dsimp only [resIota, ceColResDef, resOfIso]
  change (CE.colRes q).ι.f 0 ≫ (eqToIso (CE.colRes_cocomplex q)).hom.f 0 = CE.ε.f q
  rw [eqToIso_hom_f]
  exact CE.colRes_ι q

lemma resIota_ceCyclesResDef {K : CochainComplex B ℕ} (CE : CartanEilenbergResolution K) (q : ℕ) :
    resIota (ceCyclesResDef CE q) = HomologicalComplex.cyclesMap CE.ε q := by
  dsimp only [resIota, ceCyclesResDef, resOfIso]
  change (CE.cyclesRes q).ι.f 0 ≫ (eqToIso (CE.cyclesRes_cocomplex q)).hom.f 0 =
    HomologicalComplex.cyclesMap CE.ε q
  rw [eqToIso_hom_f]
  exact CE.cyclesRes_ι q

lemma resIota_ceHomologyResDef {K : CochainComplex B ℕ} (CE : CartanEilenbergResolution K)
    (q : ℕ) : resIota (ceHomologyResDef CE q) = HomologicalComplex.homologyMap CE.ε q := by
  dsimp only [resIota, ceHomologyResDef, resOfIso]
  change (CE.homologyRes q).ι.f 0 ≫ (eqToIso (CE.homologyRes_cocomplex q)).hom.f 0 =
    HomologicalComplex.homologyMap CE.ε q
  rw [eqToIso_hom_f]
  exact CE.homologyRes_ι q

/-- For any Cartan-Eilenberg resolution `CE` of `K`, the vertical boundary complex
`bicomplexColBdry CE.J q` is an injective resolution of `bdry K q`. -/
noncomputable abbrev ceBoundaryRes {K : CochainComplex B ℕ} (CE : CartanEilenbergResolution K)
    (q : ℕ) : InjectiveResolution (bdry K q) where
  cocomplex := bicomplexColBdry CE.J q
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨bdryMap CE.ε q, by
      apply (cancel_mono (kernel.ι ((CE.J.X 1).homologyπ q))).1
      dsimp only [bicomplexColBdry]
      rw [Category.assoc, bdryMap_comp_ι, ← Category.assoc, bdryMap_comp_ι, Category.assoc,
        ← HomologicalComplex.cyclesMap_comp, CE.ε_comp_d, HomologicalComplex.cyclesMap_zero,
        comp_zero, zero_comp]⟩
  injective p := CE.injective_boundaries p q
  quasiIso := by
    let S₁ : ShortComplex (CochainComplex B ℕ) :=
      ShortComplex.mk
        ((CochainComplex.single₀ B).map (kernel.ι (K.homologyπ q)))
        ((CochainComplex.single₀ B).map (K.homologyπ q))
        (by rw [← Functor.map_comp, kernel.condition, Functor.map_zero])
    let S₂ : ShortComplex (CochainComplex B ℕ) :=
      ShortComplex.mk (colBdryToCycles CE.J q) (colCyclesToHomology CE.J q)
        (colBdry_comp_homologyπ CE.J q)
    have hS₁ : S₁.ShortExact := by
      rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
      intro k
      cases k with
      | zero =>
        refine (ShortComplex.shortExact_iff_of_iso ?_).2 (sesBZH_shortExact K q)
        exact ShortComplex.isoMk
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (bdry K q))
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.cycles q))
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.homology q))
          (by
            change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (bdry K q)).hom ≫ _ =
              ((CochainComplex.single₀ B).map _).f 0 ≫ _
            rw [HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc,
              Iso.inv_hom_id, Category.comp_id])
          (by
            change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.cycles q)).hom ≫ _ =
              ((CochainComplex.single₀ B).map _).f 0 ≫ _
            rw [HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc,
              Iso.inv_hom_id, Category.comp_id])
      | succ k =>
        exact
          { exact := ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)
            mono_f := ⟨fun _ _ _ => (isZero_zero B).eq_of_tgt _ _⟩
            epi_g := ⟨fun _ _ _ => (isZero_zero B).eq_of_src _ _⟩ }
    have hS₂ : S₂.ShortExact := colBZH_shortExact CE.J q
    let ιB : (CochainComplex.single₀ B).obj (bdry K q) ⟶ bicomplexColBdry CE.J q :=
      (CochainComplex.fromSingle₀Equiv _ _).symm
        ⟨bdryMap CE.ε q, by
          apply (cancel_mono (kernel.ι ((CE.J.X 1).homologyπ q))).1
          dsimp only [bicomplexColBdry]
          rw [Category.assoc, bdryMap_comp_ι, ← Category.assoc, bdryMap_comp_ι, Category.assoc,
            ← HomologicalComplex.cyclesMap_comp, CE.ε_comp_d, HomologicalComplex.cyclesMap_zero,
            comp_zero, zero_comp]⟩
    have hιB : ιB.f 0 = bdryMap CE.ε q := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
    let φ : S₁ ⟶ S₂ :=
      { τ₁ := ιB
        τ₂ := (ceCyclesResDef CE q).ι
        τ₃ := (ceHomologyResDef CE q).ι
        comm₁₂ := by
          apply HomologicalComplex.hom_ext
          intro n
          cases n with
          | zero =>
            change ιB.f 0 ≫ kernel.ι ((CE.J.X 0).homologyπ q) =
              ((CochainComplex.single₀ B).map (kernel.ι (K.homologyπ q))).f 0 ≫
                (ceCyclesResDef CE q).ι.f 0
            rw [hιB, CochainComplex.single₀_map_f_zero]
            change bdryMap CE.ε q ≫ kernel.ι ((CE.J.X 0).homologyπ q) =
              kernel.ι (K.homologyπ q) ≫ resIota (ceCyclesResDef CE q)
            rw [resIota_ceCyclesResDef, bdryMap_comp_ι]
            rfl
          | succ n => exact (isZero_zero B).eq_of_src _ _
        comm₂₃ := by
          apply HomologicalComplex.hom_ext
          intro n
          cases n with
          | zero =>
            change (ceCyclesResDef CE q).ι.f 0 ≫ (CE.J.X 0).homologyπ q =
              ((CochainComplex.single₀ B).map (K.homologyπ q)).f 0 ≫ (ceHomologyResDef CE q).ι.f 0
            rw [CochainComplex.single₀_map_f_zero]
            change resIota (ceCyclesResDef CE q) ≫ (CE.J.X 0).homologyπ q =
              K.homologyπ q ≫ resIota (ceHomologyResDef CE q)
            rw [resIota_ceCyclesResDef, resIota_ceHomologyResDef]
            exact (HomologicalComplex.homologyπ_naturality CE.ε q).symm
          | succ n => exact (isZero_zero B).eq_of_src _ _ }
    exact quasiIso_τ₁ φ hS₁ hS₂ (ceCyclesResDef CE q).quasiIso (ceHomologyResDef CE q).quasiIso

lemma resIota_ceBoundaryRes {K : CochainComplex B ℕ} (CE : CartanEilenbergResolution K) (q : ℕ) :
    resIota (ceBoundaryRes CE q) = bdryMap CE.ε q := by
  dsimp only [resIota, ceBoundaryRes]
  exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- Cartan-Eilenberg comparison lift: any cochain map `u : K ⟶ K'` lifts to a morphism of
bicomplexes `U : ceJ K ⟶ CE'.J` from the canonical Cartan-Eilenberg resolution of `K` to any
Cartan-Eilenberg resolution `CE'` of `K'`, compatible with the augmentations. -/
noncomputable def ceLift [EnoughInjectives B] {K K' : CochainComplex B ℕ} (u : K ⟶ K')
    (CE' : CartanEilenbergResolution K') :
    Σ' U : ceJ K ⟶ CE'.J, ceEps K ≫ U.f 0 = u ≫ CE'.ε := by
  let φB : ∀ q : ℕ, (ceIB K q).cocomplex ⟶ (ceBoundaryRes CE' q).cocomplex := fun q =>
    InjectiveResolution.desc (bdryMap u q) (ceBoundaryRes CE' q) (ceIB K q)
  have hφB : ∀ q : ℕ, resIota (ceIB K q) ≫ (φB q).f 0 =
      bdryMap u q ≫ resIota (ceBoundaryRes CE' q) := fun q =>
    InjectiveResolution.desc_commutes_zero (bdryMap u q) (ceBoundaryRes CE' q) (ceIB K q)
  let φH : ∀ q : ℕ, (ceIH K q).cocomplex ⟶ (ceHomologyResDef CE' q).cocomplex := fun q =>
    InjectiveResolution.desc (HomologicalComplex.homologyMap u q)
      (ceHomologyResDef CE' q) (ceIH K q)
  have hφH : ∀ q : ℕ, resIota (ceIH K q) ≫ (φH q).f 0 =
      HomologicalComplex.homologyMap u q ≫ resIota (ceHomologyResDef CE' q) := fun q =>
    InjectiveResolution.desc_commutes_zero (HomologicalComplex.homologyMap u q)
      (ceHomologyResDef CE' q) (ceIH K q)
  let dBZH : ∀ q : ℕ, HorseshoeLiftData B := fun q =>
    { S := ShortComplex.mk (kernel.ι (K.homologyπ q)) (K.homologyπ q) (kernel.condition _)
      S' := ShortComplex.mk (kernel.ι (K'.homologyπ q)) (K'.homologyπ q) (kernel.condition _)
      hS := sesBZH_shortExact K q
      m :=
        { τ₁ := bdryMap u q
          τ₂ := HomologicalComplex.cyclesMap u q
          τ₃ := HomologicalComplex.homologyMap u q
          comm₁₂ := bdryMap_comp_ι u q
          comm₂₃ := (HomologicalComplex.homologyπ_naturality u q).symm }
      IA := ceIB K q
      IC := ceIH K q
      IA' := ceBoundaryRes CE' q
      IB' := ceCyclesResDef CE' q
      IC' := ceHomologyResDef CE' q
      i' := colBdryToCycles CE'.J q
      π' := colCyclesToHomology CE'.J q
      hiπ' := colBdry_comp_homologyπ CE'.J q
      hSES' := colBZH_shortExact CE'.J q
      hι₁' := by
        change resIota (ceBoundaryRes CE' q) ≫ kernel.ι ((CE'.J.X 0).homologyπ q) =
          kernel.ι (K'.homologyπ q) ≫ resIota (ceCyclesResDef CE' q)
        rw [resIota_ceBoundaryRes, resIota_ceCyclesResDef]
        exact bdryMap_comp_ι CE'.ε q
      hι₂' := by
        change resIota (ceCyclesResDef CE' q) ≫ (CE'.J.X 0).homologyπ q =
          K'.homologyπ q ≫ resIota (ceHomologyResDef CE' q)
        rw [resIota_ceCyclesResDef, resIota_ceHomologyResDef]
        exact (HomologicalComplex.homologyπ_naturality CE'.ε q).symm
      φA := φB q
      hφA := hφB q
      φC := φH q
      hφC := hφH q }
  let φZ : ∀ q : ℕ, (ceIZ K q).cocomplex ⟶ (ceCyclesResDef CE' q).cocomplex := fun q =>
    horseshoeLift (dBZH q)
  have hφZ_inl : ∀ q : ℕ, ceIBtoIZ K q ≫ φZ q = φB q ≫ colBdryToCycles CE'.J q := fun q =>
    horseshoeInl_comp_horseshoeLift (dBZH q)
  have hφZ_zero : ∀ q : ℕ, resIota (ceIZ K q) ≫ (φZ q).f 0 =
      HomologicalComplex.cyclesMap u q ≫ resIota (ceCyclesResDef CE' q) := fun q =>
    resIota_comp_horseshoeLift (dBZH q)
  let dZKB : ∀ q : ℕ, HorseshoeLiftData B := fun q =>
    { S := ShortComplex.mk (K.iCycles q) (toBdry K q) (iCycles_comp_toBdry K q)
      S' := ShortComplex.mk (K'.iCycles q) (toBdry K' q) (iCycles_comp_toBdry K' q)
      hS := sesZKB_shortExact K q
      m :=
        { τ₁ := HomologicalComplex.cyclesMap u q
          τ₂ := u.f q
          τ₃ := bdryMap u (q + 1)
          comm₁₂ := HomologicalComplex.cyclesMap_i u q
          comm₂₃ := (toBdry_naturality u q).symm }
      IA := ceIZ K q
      IC := ceIB K (q + 1)
      IA' := ceCyclesResDef CE' q
      IB' := ceColResDef CE' q
      IC' := ceBoundaryRes CE' (q + 1)
      i' := colCyclesToCol CE'.J q
      π' := colToBdry CE'.J q
      hiπ' := colCycles_comp_toBdry CE'.J q
      hSES' := colZKB_shortExact CE'.J q
      hι₁' := by
        change resIota (ceCyclesResDef CE' q) ≫ (CE'.J.X 0).iCycles q =
          K'.iCycles q ≫ resIota (ceColResDef CE' q)
        rw [resIota_ceCyclesResDef, resIota_ceColResDef]
        exact HomologicalComplex.cyclesMap_i CE'.ε q
      hι₂' := by
        change resIota (ceColResDef CE' q) ≫ toBdry (CE'.J.X 0) q =
          toBdry K' q ≫ resIota (ceBoundaryRes CE' (q + 1))
        rw [resIota_ceColResDef, resIota_ceBoundaryRes]
        exact (toBdry_naturality CE'.ε q).symm
      φA := φZ q
      hφA := hφZ_zero q
      φC := φB (q + 1)
      hφC := hφB (q + 1) }
  let φJ : ∀ q : ℕ, (ceIJ K q).cocomplex ⟶ (ceColResDef CE' q).cocomplex := fun q =>
    horseshoeLift (dZKB q)
  have hφJ_inl : ∀ q : ℕ, ceIZtoIJ K q ≫ φJ q = φZ q ≫ colCyclesToCol CE'.J q := fun q =>
    horseshoeInl_comp_horseshoeLift (dZKB q)
  have hφJ_snd : ∀ q : ℕ, φJ q ≫ colToBdry CE'.J q = ceIJtoIB K q ≫ φB (q + 1) := fun q =>
    horseshoeLift_comp_π (dZKB q)
  have hφJ_zero : ∀ q : ℕ, resIota (ceIJ K q) ≫ (φJ q).f 0 =
      u.f q ≫ resIota (ceColResDef CE' q) := fun q =>
    resIota_comp_horseshoeLift (dZKB q)
  let U : ceJ K ⟶ CE'.J :=
    { f := fun p =>
        { f := fun q => (φJ q).f p
          comm' := fun q q' hqq' => by
            subst hqq'
            rw [ceJ_d_h, ceDh]
            let uJ : ∀ r, (ceIJ K r).cocomplex.X p ⟶ (CE'.J.X p).X r := fun r => (φJ r).f p
            let uZ : ∀ r, (ceIZ K r).cocomplex.X p ⟶ (CE'.J.X p).cycles r := fun r => (φZ r).f p
            let uB : ∀ r, (ceIB K r).cocomplex.X p ⟶ bdry (CE'.J.X p) r := fun r => (φB r).f p
            have h1 : (ceIZtoIJ K (q + 1)).f p ≫ uJ (q + 1) =
                uZ (q + 1) ≫ (CE'.J.X p).iCycles (q + 1) :=
              HomologicalComplex.congr_hom (hφJ_inl (q + 1)) p
            have h2 : (ceIBtoIZ K (q + 1)).f p ≫ uZ (q + 1) =
                uB (q + 1) ≫ kernel.ι ((CE'.J.X p).homologyπ (q + 1)) :=
              HomologicalComplex.congr_hom (hφZ_inl (q + 1)) p
            have h3 : uJ q ≫ toBdry (CE'.J.X p) q = (ceIJtoIB K q).f p ≫ uB (q + 1) :=
              HomologicalComplex.congr_hom (hφJ_snd q) p
            change uJ q ≫ (CE'.J.X p).d q (q + 1) =
              ((ceIJtoIB K q).f p ≫ (ceIBtoIZ K (q + 1)).f p ≫ (ceIZtoIJ K (q + 1)).f p) ≫
                uJ (q + 1)
            have hsymm : ((ceIJtoIB K q).f p ≫ (ceIBtoIZ K (q + 1)).f p ≫
                  (ceIZtoIJ K (q + 1)).f p) ≫ uJ (q + 1) = uJ q ≫ (CE'.J.X p).d q (q + 1) := by
              calc ((ceIJtoIB K q).f p ≫ (ceIBtoIZ K (q + 1)).f p ≫
                    (ceIZtoIJ K (q + 1)).f p) ≫ uJ (q + 1)
                  = (ceIJtoIB K q).f p ≫ (ceIBtoIZ K (q + 1)).f p ≫
                    ((ceIZtoIJ K (q + 1)).f p ≫ uJ (q + 1)) := by
                    rw [Category.assoc, Category.assoc]
                _ = (ceIJtoIB K q).f p ≫ ((ceIBtoIZ K (q + 1)).f p ≫ uZ (q + 1)) ≫
                    (CE'.J.X p).iCycles (q + 1) := by rw [h1, Category.assoc]
                _ = ((ceIJtoIB K q).f p ≫ uB (q + 1)) ≫
                    kernel.ι ((CE'.J.X p).homologyπ (q + 1)) ≫ (CE'.J.X p).iCycles (q + 1) := by
                    rw [h2, Category.assoc, Category.assoc]
                _ = uJ q ≫ (toBdry (CE'.J.X p) q ≫
                    kernel.ι ((CE'.J.X p).homologyπ (q + 1)) ≫ (CE'.J.X p).iCycles (q + 1)) := by
                    rw [← h3, Category.assoc]
                _ = uJ q ≫ (CE'.J.X p).d q (q + 1) := by rw [toBdry_comp_ι_iCycles]
            exact hsymm.symm }
      comm' := fun p p' _ => by
        ext q
        exact (φJ q).comm p p' }
  refine ⟨U, ?_⟩
  ext q
  change resIota (ceIJ K q) ≫ (φJ q).f 0 = u.f q ≫ CE'.ε.f q
  rw [hφJ_zero q, resIota_ceColResDef]
  rfl

end CELift

/-! ## Section 6: Acyclic-Columns Lemma and Left Edge Morphism `eL` (Conjunct 2) -/

section AcyclicColumns

open ZeroObject

variable {D : Type u} [Category.{v} D] [Abelian D]

lemma up_nat_prev_zero : (ComplexShape.up ℕ).prev 0 = 0 :=
  ComplexShape.prev_eq_self' (ComplexShape.up ℕ) 0 (by intro k; change ¬(k + 1 = 0); omega)

lemma up_nat_prev_succ (m : ℕ) : (ComplexShape.up ℕ).prev (m + 1) = m :=
  ComplexShape.prev_eq' (ComplexShape.up ℕ) (rfl : m + 1 = m + 1)

lemma up_nat_prev_le (n : ℕ) : (ComplexShape.up ℕ).prev n ≤ n := by
  cases n with
  | zero => rw [up_nat_prev_zero]
  | succ m => rw [up_nat_prev_succ]; exact Nat.le_succ m

lemma up_nat_next_eq (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 :=
  ComplexShape.next_eq' (ComplexShape.up ℕ) (rfl : n + 1 = n + 1)

lemma d_eq_of_eq {P : CochainComplex D ℕ} {a a' b b' : ℕ} (ha : a = a') (hb : b = b') :
    eqToHom (congrArg P.X ha.symm) ≫ P.d a b ≫ eqToHom (congrArg P.X hb) = P.d a' b' := by
  subst ha; subst hb; simp

lemma hom_f_eq_of_eq {P Q : CochainComplex D ℕ} (f : P ⟶ Q) {a a' : ℕ} (ha : a = a') :
    eqToHom (congrArg P.X ha.symm) ≫ f.f a ≫ eqToHom (congrArg Q.X ha) = f.f a' := by
  subst ha; simp

lemma total_map_zero
    {M N : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)} :
    HomologicalComplex₂.total.map (0 : M ⟶ N) (ComplexShape.up ℕ) = 0 := by
  ext n p q hpq
  rw [HomologicalComplex₂.ιTotal_map]
  simp

lemma isZero_homology_of_isZero_X {P : CochainComplex D ℕ} {n : ℕ} (h : IsZero (P.X n)) :
    IsZero (P.homology n) := by
  have hcyc : IsZero (P.cycles n) := by
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (P.iCycles n)).1
    exact h.eq_of_tgt _ _
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (P.homologyπ n)).1
  exact hcyc.eq_of_src _ _

lemma isIso_of_isZero_src_tgt {X Y : D} (f : X ⟶ Y) (hX : IsZero X) (hY : IsZero Y) :
    IsIso f :=
  ⟨⟨0, hX.eq_of_src _ _, hY.eq_of_tgt _ _⟩⟩

lemma isIso_homologyπ_of_toCycles_eq_zero (S : ShortComplex D) (h : S.toCycles = 0) :
    IsIso S.homologyπ := by
  let inv : S.homology ⟶ S.cycles :=
    S.homologyIsCokernel.desc (CokernelCofork.ofπ (𝟙 S.cycles) (by rw [h, zero_comp]))
  have hπ : S.homologyπ ≫ inv = 𝟙 S.cycles := Cofork.IsColimit.π_desc S.homologyIsCokernel
  refine ⟨⟨inv, hπ, ?_⟩⟩
  apply (cancel_epi S.homologyπ).1
  rw [← Category.assoc, hπ, Category.id_comp, Category.comp_id]

lemma isIso_homologyMap_of_iso_le {P Q : CochainComplex D ℕ} (f : P ⟶ Q) (n : ℕ)
    (hf : ∀ m ≤ n + 1, IsIso (f.f m)) :
    IsIso (HomologicalComplex.homologyMap f n) := by
  have h1 : IsIso (f.f ((ComplexShape.up ℕ).prev n)) :=
    hf _ (Nat.le_trans (up_nat_prev_le n) (Nat.le_succ n))
  have h2 : IsIso (f.f n) := hf n (Nat.le_succ n)
  have h3 : IsIso (f.f ((ComplexShape.up ℕ).next n)) := hf _ (by rw [up_nat_next_eq])
  let e : P.sc n ≅ Q.sc n :=
    ShortComplex.isoMk (@asIso _ _ _ _ (f.f ((ComplexShape.up ℕ).prev n)) h1)
      (@asIso _ _ _ _ (f.f n) h2) (@asIso _ _ _ _ (f.f ((ComplexShape.up ℕ).next n)) h3)
      (f.comm _ _) (f.comm _ _)
  have heq : (HomologicalComplex.shortComplexFunctor D (ComplexShape.up ℕ) n).map f = e.hom := by
    ext
    · change f.f ((ComplexShape.up ℕ).prev n) = f.f ((ComplexShape.up ℕ).prev n); rfl
    · change f.f n = f.f n; rfl
    · change f.f ((ComplexShape.up ℕ).next n) = f.f ((ComplexShape.up ℕ).next n); rfl
  change IsIso (ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor D (ComplexShape.up ℕ) n).map f))
  rw [heq]
  exact inferInstanceAs (IsIso (ShortComplex.homologyMapIso e).hom)

/-- Pad a cochain complex `P` by zeros in degrees `< j`, shifting `P.X p` to degree `p + j`. -/
noncomputable abbrev padZero (P : CochainComplex D ℕ) (j : ℕ) : CochainComplex D ℕ where
  X n := if j ≤ n then P.X (n - j) else 0
  d n m := if h : j ≤ n ∧ j ≤ m then
      eqToHom (if_pos h.1) ≫ P.d (n - j) (m - j) ≫ eqToHom (if_pos h.2).symm
    else 0
  shape n m hnm := by
    by_cases h : j ≤ n ∧ j ≤ m
    · rw [dif_pos h]
      have h' : ¬(ComplexShape.up ℕ).Rel (n - j) (m - j) := by
        change ¬(n + 1 = m) at hnm
        change ¬(n - j + 1 = m - j)
        omega
      rw [P.shape (n - j) (m - j) h', zero_comp, comp_zero]
    · exact dif_neg h
  d_comp_d' n m r hnm hmr := by
    change n + 1 = m at hnm
    change m + 1 = r at hmr
    by_cases h1 : j ≤ n
    · have h2 : j ≤ m := by omega
      have h3 : j ≤ r := by omega
      rw [dif_pos ⟨h1, h2⟩, dif_pos ⟨h2, h3⟩]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (P.d _ _), P.d_comp_d, zero_comp, comp_zero]
    · rw [dif_neg (by omega), zero_comp]

/-- Functoriality of `padZero` on cochain maps. -/
noncomputable def padZeroMap {P Q : CochainComplex D ℕ} (f : P ⟶ Q) (j : ℕ) :
    padZero P j ⟶ padZero Q j where
  f n := if h : j ≤ n then
      eqToHom (if_pos h) ≫ f.f (n - j) ≫ eqToHom (if_pos h).symm
    else 0
  comm' n m hnm := by
    change n + 1 = m at hnm
    dsimp only [padZero]
    by_cases hn : j ≤ n
    · have hm : j ≤ m := by omega
      simp only [dif_pos hn, dif_pos hm, dif_pos (And.intro hn hm), Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (f.f (n - j)), f.comm (n - j) (m - j), Category.assoc]
    · simp only [dif_neg hn, dif_neg (show ¬(j ≤ n ∧ j ≤ m) by omega), zero_comp, comp_zero]

lemma quasiIso_padZeroMap {P Q : CochainComplex D ℕ} (f : P ⟶ Q) (hf : QuasiIso f) (j : ℕ) :
    QuasiIso (padZeroMap f j) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hjn : j ≤ n
  · by_cases heq : n = j
    · subst heq
      have htcP : ((padZero P n).sc n).toCycles = 0 := by
        apply (cancel_mono (((padZero P n).sc n).iCycles)).1
        rw [zero_comp, ShortComplex.toCycles_i]
        cases n with
        | zero =>
          exact (padZero P 0).shape _ 0 (by simp)
        | succ k =>
          have hp : (ComplexShape.up ℕ).prev (k + 1) = k := up_nat_prev_succ k
          have hZ : IsZero ((padZero P (k + 1)).X ((ComplexShape.up ℕ).prev (k + 1))) := by
            rw [hp]
            dsimp only [padZero]
            rw [if_neg (Nat.not_succ_le_self k)]
            exact isZero_zero D
          exact hZ.eq_of_src _ _
      have htcQ : ((padZero Q n).sc n).toCycles = 0 := by
        apply (cancel_mono (((padZero Q n).sc n).iCycles)).1
        rw [zero_comp, ShortComplex.toCycles_i]
        cases n with
        | zero =>
          exact (padZero Q 0).shape _ 0 (by simp)
        | succ k =>
          have hp : (ComplexShape.up ℕ).prev (k + 1) = k := up_nat_prev_succ k
          have hZ : IsZero ((padZero Q (k + 1)).X ((ComplexShape.up ℕ).prev (k + 1))) := by
            rw [hp]
            dsimp only [padZero]
            rw [if_neg (Nat.not_succ_le_self k)]
            exact isZero_zero D
          exact hZ.eq_of_src _ _
      have hπP : IsIso ((padZero P n).homologyπ n) :=
        isIso_homologyπ_of_toCycles_eq_zero ((padZero P n).sc n) htcP
      have hπQ : IsIso ((padZero Q n).homologyπ n) :=
        isIso_homologyπ_of_toCycles_eq_zero ((padZero Q n).sc n) htcQ
      have hπP0 : IsIso (P.homologyπ 0) :=
        inferInstanceAs (IsIso (CochainComplex.isoHomologyπ₀ P).hom)
      have hπQ0 : IsIso (Q.homologyπ 0) :=
        inferInstanceAs (IsIso (CochainComplex.isoHomologyπ₀ Q).hom)
      have hHf0 : IsIso (HomologicalComplex.homologyMap f 0) :=
        (quasiIsoAt_iff_isIso_homologyMap f 0).1 ((quasiIso_iff f).1 hf 0)
      have hCf0 : IsIso (HomologicalComplex.cyclesMap f 0) := by
        have hnat : HomologicalComplex.cyclesMap f 0 ≫ Q.homologyπ 0 =
            P.homologyπ 0 ≫ HomologicalComplex.homologyMap f 0 :=
          (HomologicalComplex.homologyπ_naturality f 0).symm
        have hcomp : IsIso (HomologicalComplex.cyclesMap f 0 ≫ Q.homologyπ 0) := by
          rw [hnat]; exact IsIso.comp_isIso
        exact IsIso.of_isIso_comp_right (HomologicalComplex.cyclesMap f 0) (Q.homologyπ 0)
      have h0 : n - n = 0 := Nat.sub_self n
      have hn1 : n + 1 - n = 1 := Nat.add_sub_cancel_left n 1
      let ePX0 : (padZero P n).X n ≅ P.X 0 :=
        eqToIso (by dsimp only [padZero]; rw [if_pos (le_refl n), h0])
      let ePX1 : (padZero P n).X (n + 1) ≅ P.X 1 :=
        eqToIso (by dsimp only [padZero]; rw [if_pos (Nat.le_succ n), hn1])
      let eQX0 : (padZero Q n).X n ≅ Q.X 0 :=
        eqToIso (by dsimp only [padZero]; rw [if_pos (le_refl n), h0])
      let eQX1 : (padZero Q n).X (n + 1) ≅ Q.X 1 :=
        eqToIso (by dsimp only [padZero]; rw [if_pos (Nat.le_succ n), hn1])
      have hdP : (padZero P n).d n (n + 1) ≫ ePX1.hom = ePX0.hom ≫ P.d 0 1 := by
        dsimp only [padZero, ePX0, ePX1]
        rw [dif_pos ⟨le_refl n, Nat.le_succ n⟩, ← d_eq_of_eq (P := P) h0 hn1]
        simp only [eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      have hdQ : (padZero Q n).d n (n + 1) ≫ eQX1.hom = eQX0.hom ≫ Q.d 0 1 := by
        dsimp only [padZero, eQX0, eQX1]
        rw [dif_pos ⟨le_refl n, Nat.le_succ n⟩, ← d_eq_of_eq (P := Q) h0 hn1]
        simp only [eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      let cpHom : (padZero P n).cycles n ⟶ P.cycles 0 :=
        P.liftCycles ((padZero P n).iCycles n ≫ ePX0.hom) 1 (by simp) (by
          rw [Category.assoc, ← hdP, ← Category.assoc, (padZero P n).iCycles_d n (n + 1),
            zero_comp])
      let cpInv : P.cycles 0 ⟶ (padZero P n).cycles n :=
        (padZero P n).liftCycles (P.iCycles 0 ≫ ePX0.inv) (n + 1) (by simp) (by
          apply (cancel_mono ePX1.hom).1
          rw [zero_comp, Category.assoc, Category.assoc, hdP, ← Category.assoc ePX0.inv,
            Iso.inv_hom_id, Category.id_comp, P.iCycles_d 0 1])
      let eCP : (padZero P n).cycles n ≅ P.cycles 0 :=
        { hom := cpHom
          inv := cpInv
          hom_inv_id := by
            apply (cancel_mono ((padZero P n).iCycles n)).1
            have h1 : cpInv ≫ (padZero P n).iCycles n = P.iCycles 0 ≫ ePX0.inv :=
              HomologicalComplex.liftCycles_i _ _ _ _ _
            have h2 : cpHom ≫ P.iCycles 0 = (padZero P n).iCycles n ≫ ePX0.hom :=
              HomologicalComplex.liftCycles_i _ _ _ _ _
            rw [Category.id_comp, Category.assoc, h1, ← Category.assoc, h2, Category.assoc,
              Iso.hom_inv_id, Category.comp_id]
          inv_hom_id := by
            apply (cancel_mono (P.iCycles 0)).1
            have h1 : cpInv ≫ (padZero P n).iCycles n = P.iCycles 0 ≫ ePX0.inv :=
              HomologicalComplex.liftCycles_i _ _ _ _ _
            have h2 : cpHom ≫ P.iCycles 0 = (padZero P n).iCycles n ≫ ePX0.hom :=
              HomologicalComplex.liftCycles_i _ _ _ _ _
            rw [Category.id_comp, Category.assoc, h2, ← Category.assoc, h1, Category.assoc,
              Iso.inv_hom_id, Category.comp_id] }
      let cqHom : (padZero Q n).cycles n ⟶ Q.cycles 0 :=
        Q.liftCycles ((padZero Q n).iCycles n ≫ eQX0.hom) 1 (by simp) (by
          rw [Category.assoc, ← hdQ, ← Category.assoc, (padZero Q n).iCycles_d n (n + 1),
            zero_comp])
      let cqInv : Q.cycles 0 ⟶ (padZero Q n).cycles n :=
        (padZero Q n).liftCycles (Q.iCycles 0 ≫ eQX0.inv) (n + 1) (by simp) (by
          apply (cancel_mono eQX1.hom).1
          rw [zero_comp, Category.assoc, Category.assoc, hdQ, ← Category.assoc eQX0.inv,
            Iso.inv_hom_id, Category.id_comp, Q.iCycles_d 0 1])
      let eCQ : (padZero Q n).cycles n ≅ Q.cycles 0 :=
        { hom := cqHom
          inv := cqInv
          hom_inv_id := by
            apply (cancel_mono ((padZero Q n).iCycles n)).1
            have h1 : cqInv ≫ (padZero Q n).iCycles n = Q.iCycles 0 ≫ eQX0.inv :=
              HomologicalComplex.liftCycles_i _ _ _ _ _
            have h2 : cqHom ≫ Q.iCycles 0 = (padZero Q n).iCycles n ≫ eQX0.hom :=
              HomologicalComplex.liftCycles_i _ _ _ _ _
            rw [Category.id_comp, Category.assoc, h1, ← Category.assoc, h2, Category.assoc,
              Iso.hom_inv_id, Category.comp_id]
          inv_hom_id := by
            apply (cancel_mono (Q.iCycles 0)).1
            have h1 : cqInv ≫ (padZero Q n).iCycles n = Q.iCycles 0 ≫ eQX0.inv :=
              HomologicalComplex.liftCycles_i _ _ _ _ _
            have h2 : cqHom ≫ Q.iCycles 0 = (padZero Q n).iCycles n ≫ eQX0.hom :=
              HomologicalComplex.liftCycles_i _ _ _ _ _
            rw [Category.id_comp, Category.assoc, h2, ← Category.assoc, h1, Category.assoc,
              Iso.inv_hom_id, Category.comp_id] }
      have hf0 : (padZeroMap f n).f n ≫ eQX0.hom = ePX0.hom ≫ f.f 0 := by
        dsimp only [padZeroMap, ePX0, eQX0]
        rw [dif_pos (le_refl n), ← hom_f_eq_of_eq f h0]
        simp only [eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      have hCnat : HomologicalComplex.cyclesMap (padZeroMap f n) n ≫ eCQ.hom =
          eCP.hom ≫ HomologicalComplex.cyclesMap f 0 := by
        apply (cancel_mono (Q.iCycles 0)).1
        have hq : cqHom ≫ Q.iCycles 0 = (padZero Q n).iCycles n ≫ eQX0.hom :=
          HomologicalComplex.liftCycles_i _ _ _ _ _
        have hp : cpHom ≫ P.iCycles 0 = (padZero P n).iCycles n ≫ ePX0.hom :=
          HomologicalComplex.liftCycles_i _ _ _ _ _
        change (HomologicalComplex.cyclesMap (padZeroMap f n) n ≫ cqHom) ≫ Q.iCycles 0 =
          (cpHom ≫ HomologicalComplex.cyclesMap f 0) ≫ Q.iCycles 0
        rw [Category.assoc, hq, ← Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc,
          hf0, Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc cpHom, hp,
          Category.assoc]
      have hCiso : IsIso (HomologicalComplex.cyclesMap (padZeroMap f n) n) := by
        have hcomp : IsIso (HomologicalComplex.cyclesMap (padZeroMap f n) n ≫ eCQ.hom) := by
          rw [hCnat]
          exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom eCP) hCf0
        exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Iso.isIso_hom eCQ) hcomp
      have hHnat : (padZero P n).homologyπ n ≫ HomologicalComplex.homologyMap (padZeroMap f n) n =
          HomologicalComplex.cyclesMap (padZeroMap f n) n ≫ (padZero Q n).homologyπ n :=
        HomologicalComplex.homologyπ_naturality (padZeroMap f n) n
      have hHcomp : IsIso ((padZero P n).homologyπ n ≫
          HomologicalComplex.homologyMap (padZeroMap f n) n) := by
        rw [hHnat]; exact IsIso.comp_isIso
      exact IsIso.of_isIso_comp_left ((padZero P n).homologyπ n) _
    · have hjlt : j < n := lt_of_le_of_ne hjn (Ne.symm heq)
      have hp_eq : (ComplexShape.up ℕ).prev n = n - 1 := by
        cases n with
        | zero => omega
        | succ m => exact up_nat_prev_succ m
      have hn_eq : (ComplexShape.up ℕ).next n = n + 1 := up_nat_next_eq n
      have hp_sub : (ComplexShape.up ℕ).prev (n - j) = n - 1 - j := by
        have hpos : (n - 1 - j) + 1 = n - j := by omega
        exact ComplexShape.prev_eq' (ComplexShape.up ℕ) hpos
      have hn_sub : (ComplexShape.up ℕ).next (n - j) = n + 1 - j := by
        have hnext : n - j + 1 = n + 1 - j := by omega
        exact ComplexShape.next_eq' (ComplexShape.up ℕ) hnext
      have hj1 : j ≤ (ComplexShape.up ℕ).prev n := by rw [hp_eq]; omega
      have hj2 : j ≤ n := hjn
      have hj3 : j ≤ (ComplexShape.up ℕ).next n := by rw [hn_eq]; omega
      have hsub1 : (ComplexShape.up ℕ).prev n - j = (ComplexShape.up ℕ).prev (n - j) := by
        rw [hp_eq, hp_sub]
      have hsub3 : (ComplexShape.up ℕ).next n - j = (ComplexShape.up ℕ).next (n - j) := by
        rw [hn_eq, hn_sub]
      let eP : (padZero P j).sc n ≅ P.sc (n - j) :=
        ShortComplex.isoMk
          (eqToIso (show (if j ≤ (ComplexShape.up ℕ).prev n then
              P.X ((ComplexShape.up ℕ).prev n - j) else 0) =
              P.X ((ComplexShape.up ℕ).prev (n - j)) by rw [if_pos hj1, hsub1]))
          (eqToIso (show (if j ≤ n then P.X (n - j) else 0) = P.X (n - j) by rw [if_pos hj2]))
          (eqToIso (show (if j ≤ (ComplexShape.up ℕ).next n then
              P.X ((ComplexShape.up ℕ).next n - j) else 0) =
              P.X ((ComplexShape.up ℕ).next (n - j)) by rw [if_pos hj3, hsub3]))
          (by
            dsimp only [eqToIso, padZero, HomologicalComplex.sc, HomologicalComplex.sc',
              HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
            rw [dif_pos ⟨hj1, hj2⟩, ← d_eq_of_eq (P := P) hsub1 rfl]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans])
          (by
            dsimp only [eqToIso, padZero, HomologicalComplex.sc, HomologicalComplex.sc',
              HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
            rw [dif_pos ⟨hj2, hj3⟩, ← d_eq_of_eq (P := P) rfl hsub3]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans])
      let eQ : (padZero Q j).sc n ≅ Q.sc (n - j) :=
        ShortComplex.isoMk
          (eqToIso (show (if j ≤ (ComplexShape.up ℕ).prev n then
              Q.X ((ComplexShape.up ℕ).prev n - j) else 0) =
              Q.X ((ComplexShape.up ℕ).prev (n - j)) by rw [if_pos hj1, hsub1]))
          (eqToIso (show (if j ≤ n then Q.X (n - j) else 0) = Q.X (n - j) by rw [if_pos hj2]))
          (eqToIso (show (if j ≤ (ComplexShape.up ℕ).next n then
              Q.X ((ComplexShape.up ℕ).next n - j) else 0) =
              Q.X ((ComplexShape.up ℕ).next (n - j)) by rw [if_pos hj3, hsub3]))
          (by
            dsimp only [eqToIso, padZero, HomologicalComplex.sc, HomologicalComplex.sc',
              HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
            rw [dif_pos ⟨hj1, hj2⟩, ← d_eq_of_eq (P := Q) hsub1 rfl]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans])
          (by
            dsimp only [eqToIso, padZero, HomologicalComplex.sc, HomologicalComplex.sc',
              HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
            rw [dif_pos ⟨hj2, hj3⟩, ← d_eq_of_eq (P := Q) rfl hsub3]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans])
      have hcomm : (HomologicalComplex.shortComplexFunctor D (ComplexShape.up ℕ) n).map
            (padZeroMap f j) ≫ eQ.hom =
          eP.hom ≫
            (HomologicalComplex.shortComplexFunctor D (ComplexShape.up ℕ) (n - j)).map f := by
        ext
        · change (padZeroMap f j).f ((ComplexShape.up ℕ).prev n) ≫ eQ.hom.τ₁ =
            eP.hom.τ₁ ≫ f.f ((ComplexShape.up ℕ).prev (n - j))
          dsimp only [padZero, padZeroMap, eP, eQ, ShortComplex.isoMk, eqToIso,
            HomologicalComplex.sc, HomologicalComplex.sc',
            HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
          rw [dif_pos hj1, ← hom_f_eq_of_eq f hsub1]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        · change (padZeroMap f j).f n ≫ eQ.hom.τ₂ = eP.hom.τ₂ ≫ f.f (n - j)
          dsimp only [padZero, padZeroMap, eP, eQ, ShortComplex.isoMk, eqToIso,
            HomologicalComplex.sc, HomologicalComplex.sc',
            HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
          rw [dif_pos hj2]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        · change (padZeroMap f j).f ((ComplexShape.up ℕ).next n) ≫ eQ.hom.τ₃ =
            eP.hom.τ₃ ≫ f.f ((ComplexShape.up ℕ).next (n - j))
          dsimp only [padZero, padZeroMap, eP, eQ, ShortComplex.isoMk, eqToIso,
            HomologicalComplex.sc, HomologicalComplex.sc',
            HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
          rw [dif_pos hj3, ← hom_f_eq_of_eq f hsub3]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      have hHcomm : HomologicalComplex.homologyMap (padZeroMap f j) n ≫
            ShortComplex.homologyMap eQ.hom =
          ShortComplex.homologyMap eP.hom ≫ HomologicalComplex.homologyMap f (n - j) := by
        change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap eQ.hom =
          ShortComplex.homologyMap eP.hom ≫ ShortComplex.homologyMap _
        rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hcomm]
      have h1 : IsIso (ShortComplex.homologyMap eP.hom) :=
        inferInstanceAs (IsIso (ShortComplex.homologyMapIso eP).hom)
      have h2 : IsIso (ShortComplex.homologyMap eQ.hom) :=
        inferInstanceAs (IsIso (ShortComplex.homologyMapIso eQ).hom)
      have h3 : IsIso (HomologicalComplex.homologyMap f (n - j)) :=
        (quasiIsoAt_iff_isIso_homologyMap f (n - j)).1 ((quasiIso_iff f).1 hf (n - j))
      have hcomp : IsIso (HomologicalComplex.homologyMap (padZeroMap f j) n ≫
          ShortComplex.homologyMap eQ.hom) := by
        rw [hHcomm]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h3
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h2 hcomp
  · have hZP : IsZero ((padZero P j).X n) := by
      dsimp only [padZero]; rw [if_neg hjn]; exact isZero_zero D
    have hZQ : IsZero ((padZero Q j).X n) := by
      dsimp only [padZero]; rw [if_neg hjn]; exact isZero_zero D
    exact isIso_of_isZero_src_tgt _ (isZero_homology_of_isZero_X hZP)
      (isZero_homology_of_isZero_X hZQ)

/-- Horizontal truncation of a cochain complex `R` keeping degrees `q ≤ k` and zeroing `q > k`. -/
noncomputable abbrev truncRow (R : CochainComplex D ℕ) (k : ℕ) : CochainComplex D ℕ where
  X q := if q ≤ k then R.X q else 0
  d q q' := if h : q ≤ k ∧ q' ≤ k then
      eqToHom (if_pos h.1) ≫ R.d q q' ≫ eqToHom (if_pos h.2).symm
    else 0
  shape q q' hqq' := by
    by_cases h : q ≤ k ∧ q' ≤ k
    · rw [dif_pos h, R.shape q q' hqq', zero_comp, comp_zero]
    · exact dif_neg h
  d_comp_d' q q' q'' h1 h2 := by
    change q + 1 = q' at h1
    change q' + 1 = q'' at h2
    by_cases hq'' : q'' ≤ k
    · have hq : q ≤ k := by omega
      have hq' : q' ≤ k := by omega
      rw [dif_pos ⟨hq, hq'⟩, dif_pos ⟨hq', hq''⟩]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (R.d _ _), R.d_comp_d, zero_comp, comp_zero]
    · rw [dif_neg (show ¬(q' ≤ k ∧ q'' ≤ k) by omega), comp_zero]

/-- Functoriality of `truncRow` on cochain maps. -/
noncomputable def truncRowMap {R R' : CochainComplex D ℕ} (u : R ⟶ R') (k : ℕ) :
    truncRow R k ⟶ truncRow R' k where
  f q := if h : q ≤ k then eqToHom (if_pos h) ≫ u.f q ≫ eqToHom (if_pos h).symm else 0
  comm' q q' hqq' := by
    change q + 1 = q' at hqq'
    dsimp only [truncRow]
    by_cases hq' : q' ≤ k
    · have hq : q ≤ k := by omega
      simp only [dif_pos hq, dif_pos hq', dif_pos (And.intro hq hq'), Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (u.f q), u.comm q q', Category.assoc]
    · simp only [dif_neg hq', dif_neg (show ¬(q ≤ k ∧ q' ≤ k) by omega), comp_zero]

/-- Quotient cochain map `R ⟶ truncRow R k`. -/
noncomputable def truncProj (R : CochainComplex D ℕ) (k : ℕ) : R ⟶ truncRow R k where
  f q := if h : q ≤ k then eqToHom (if_pos h).symm else 0
  comm' q q' hqq' := by
    change q + 1 = q' at hqq'
    dsimp only [truncRow]
    by_cases hq' : q' ≤ k
    · have hq : q ≤ k := by omega
      simp only [dif_pos hq, dif_pos hq', dif_pos (And.intro hq hq'),
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · simp only [dif_neg hq', dif_neg (show ¬(q ≤ k ∧ q' ≤ k) by omega), comp_zero]

/-- Step quotient cochain map `truncRow R (k + 1) ⟶ truncRow R k`. -/
noncomputable def truncStepProj (R : CochainComplex D ℕ) (k : ℕ) :
    truncRow R (k + 1) ⟶ truncRow R k where
  f q := if h : q ≤ k then
      eqToHom (if_pos (Nat.le_succ_of_le h)) ≫ eqToHom (if_pos h).symm
    else 0
  comm' q q' hqq' := by
    change q + 1 = q' at hqq'
    dsimp only [truncRow]
    by_cases hq' : q' ≤ k
    · have hq : q ≤ k := by omega
      have hq1 : q ≤ k + 1 := Nat.le_succ_of_le hq
      have hq'1 : q' ≤ k + 1 := Nat.le_succ_of_le hq'
      simp only [dif_pos hq, dif_pos hq', dif_pos (And.intro hq hq'),
        dif_pos (And.intro hq1 hq'1), Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    · simp only [dif_neg hq', dif_neg (show ¬(q ≤ k ∧ q' ≤ k) by omega), comp_zero]

/-- Cochain complex concentrated in a single degree `j` with `R.X j` and zero differential. -/
noncomputable abbrev singleAt (R : CochainComplex D ℕ) (j : ℕ) : CochainComplex D ℕ where
  X q := if q = j then R.X q else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

/-- Functoriality of `singleAt` on cochain maps. -/
noncomputable def singleAtMap {R R' : CochainComplex D ℕ} (u : R ⟶ R') (j : ℕ) :
    singleAt R j ⟶ singleAt R' j where
  f q := if h : q = j then eqToHom (if_pos h) ≫ u.f q ≫ eqToHom (if_pos h).symm else 0
  comm' _ _ _ := by simp [singleAt]

/-- Inclusion `singleAt R (k + 1) ⟶ truncRow R (k + 1)`. -/
noncomputable def singleAtInl (R : CochainComplex D ℕ) (k : ℕ) :
    singleAt R (k + 1) ⟶ truncRow R (k + 1) where
  f q := if h : q = k + 1 then
      eqToHom (if_pos h) ≫ eqToHom (if_pos (le_of_eq h)).symm
    else 0
  comm' q q' hqq' := by
    change q + 1 = q' at hqq'
    dsimp only [singleAt, truncRow]
    by_cases hq : q = k + 1
    · rw [dif_pos hq, dif_neg (by omega), comp_zero, zero_comp]
    · rw [dif_neg hq, zero_comp, zero_comp]

lemma singleAtInl_comp_truncStepProj (R : CochainComplex D ℕ) (k : ℕ) :
    singleAtInl R k ≫ truncStepProj R k = 0 := by
  ext q
  dsimp only [singleAtInl, truncStepProj, HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  by_cases hq : q = k + 1
  · rw [dif_pos hq, dif_neg (by omega), comp_zero]
  · rw [dif_neg hq, zero_comp]

lemma truncRow_shortExact (R : CochainComplex D ℕ) (k : ℕ) :
    (ShortComplex.mk (singleAtInl R k) (truncStepProj R k)
      (singleAtInl_comp_truncStepProj R k)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro q
  let r_q : (truncRow R (k + 1)).X q ⟶ (singleAt R (k + 1)).X q :=
    if h : q = k + 1 then eqToHom (if_pos (le_of_eq h)) ≫ eqToHom (if_pos h).symm else 0
  let s_q : (truncRow R k).X q ⟶ (truncRow R (k + 1)).X q :=
    if h : q ≤ k then eqToHom (if_pos h) ≫ eqToHom (if_pos (Nat.le_succ_of_le h)).symm else 0
  have hr : (singleAtInl R k).f q ≫ r_q = 𝟙 ((singleAt R (k + 1)).X q) := by
    dsimp only [r_q, singleAtInl, singleAt]
    by_cases h : q = k + 1
    · rw [dif_pos h, dif_pos h]; simp
    · rw [dif_neg h, zero_comp]
      have hZ : IsZero (if q = k + 1 then R.X q else 0) := by
        rw [if_neg h]; exact isZero_zero D
      exact hZ.eq_of_src _ _
  have hs : s_q ≫ (truncStepProj R k).f q = 𝟙 ((truncRow R k).X q) := by
    dsimp only [s_q, truncStepProj, truncRow]
    by_cases h : q ≤ k
    · rw [dif_pos h, dif_pos h]; simp
    · rw [dif_neg h, zero_comp]
      have hZ : IsZero (if q ≤ k then R.X q else 0) := by
        rw [if_neg h]; exact isZero_zero D
      exact hZ.eq_of_src _ _
  have hid : r_q ≫ (singleAtInl R k).f q + (truncStepProj R k).f q ≫ s_q =
      𝟙 ((truncRow R (k + 1)).X q) := by
    dsimp only [r_q, s_q, singleAtInl, truncStepProj, truncRow]
    by_cases h1 : q = k + 1
    · rw [dif_pos h1, dif_pos h1, dif_neg (show ¬(q ≤ k) by omega), zero_comp, add_zero]
      simp
    · by_cases h2 : q ≤ k
      · rw [dif_neg h1, zero_comp, zero_add, dif_pos h2, dif_pos h2]
        simp
      · have hgt : ¬(q ≤ k + 1) := by omega
        have hZ : IsZero (if q ≤ k + 1 then R.X q else 0) := by
          rw [if_neg hgt]; exact isZero_zero D
        exact hZ.eq_of_src _ _
  exact ShortComplex.Splitting.shortExact { r := r_q, s := s_q, f_r := hr, s_g := hs, id := hid }

/-- Column-truncation of a bicomplex `M` keeping columns `q ≤ k`. -/
noncomputable abbrev truncBicomplex
    (M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (k : ℕ) :
    HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ) where
  X p := truncRow (M.X p) k
  d p p' := truncRowMap (M.d p p') k
  shape p p' h := by
    ext q
    dsimp only [truncRowMap, HomologicalComplex.zero_f]
    by_cases hq : q ≤ k
    · rw [dif_pos hq, M.shape p p' h]; simp
    · exact dif_neg hq
  d_comp_d' p p' p'' _ _ := by
    ext q
    dsimp only [truncRowMap, HomologicalComplex.comp_f, HomologicalComplex.zero_f]
    by_cases hq : q ≤ k
    · rw [dif_pos hq, dif_pos hq]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have h0 : (M.d p p').f q ≫ (M.d p' p'').f q = 0 := by
        simp [← HomologicalComplex.comp_f, M.d_comp_d p p' p'']
      rw [← Category.assoc ((M.d p p').f q), h0, zero_comp, comp_zero]
    · rw [dif_neg hq, zero_comp]

/-- Quotient bicomplex map `M ⟶ truncBicomplex M k`. -/
noncomputable def truncBicomplexProj
    (M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (k : ℕ) :
    M ⟶ truncBicomplex M k where
  f p := truncProj (M.X p) k
  comm' p p' _ := by
    ext q
    dsimp only [truncProj, truncRowMap, HomologicalComplex.comp_f]
    by_cases hq : q ≤ k
    · simp only [dif_pos hq, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · simp only [dif_neg hq, comp_zero]

/-- Step quotient bicomplex map `truncBicomplex M (k + 1) ⟶ truncBicomplex M k`. -/
noncomputable def truncBicomplexStepProj
    (M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (k : ℕ) :
    truncBicomplex M (k + 1) ⟶ truncBicomplex M k where
  f p := truncStepProj (M.X p) k
  comm' p p' _ := by
    ext q
    dsimp only [truncStepProj, truncRowMap, HomologicalComplex.comp_f]
    by_cases hq : q ≤ k
    · have hq1 : q ≤ k + 1 := Nat.le_succ_of_le hq
      simp only [dif_pos hq, dif_pos hq1, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    · simp only [dif_neg hq, comp_zero]

/-- Bicomplex concentrated in a single column `j`. -/
noncomputable abbrev colAt
    (M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (j : ℕ) :
    HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ) where
  X p := singleAt (M.X p) j
  d p p' := singleAtMap (M.d p p') j
  shape p p' h := by
    ext q
    dsimp only [singleAtMap, HomologicalComplex.zero_f]
    by_cases hq : q = j
    · rw [dif_pos hq, M.shape p p' h]; simp
    · exact dif_neg hq
  d_comp_d' p p' p'' _ _ := by
    ext q
    dsimp only [singleAtMap, HomologicalComplex.comp_f, HomologicalComplex.zero_f]
    by_cases hq : q = j
    · rw [dif_pos hq, dif_pos hq]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have h0 : (M.d p p').f q ≫ (M.d p' p'').f q = 0 := by
        simp [← HomologicalComplex.comp_f, M.d_comp_d p p' p'']
      rw [← Category.assoc ((M.d p p').f q), h0, zero_comp, comp_zero]
    · rw [dif_neg hq, zero_comp]

/-- Inclusion `colAt M (k + 1) ⟶ truncBicomplex M (k + 1)`. -/
noncomputable def colAtInl
    (M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (k : ℕ) :
    colAt M (k + 1) ⟶ truncBicomplex M (k + 1) where
  f p := singleAtInl (M.X p) k
  comm' p p' _ := by
    ext q
    dsimp only [singleAtInl, singleAtMap, truncRowMap, HomologicalComplex.comp_f]
    by_cases hq : q = k + 1
    · simp only [dif_pos hq, dif_pos (le_of_eq hq), Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
    · simp only [dif_neg hq, zero_comp, comp_zero]

lemma colAtInl_comp_stepProj
    (M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (k : ℕ) :
    colAtInl M k ≫ truncBicomplexStepProj M k = 0 := by
  ext p q
  exact HomologicalComplex.congr_hom (singleAtInl_comp_truncStepProj (M.X p) k) q

lemma truncTotal_shortExact
    (M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (k : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex₂.total.map (colAtInl M k) (ComplexShape.up ℕ))
      (HomologicalComplex₂.total.map (truncBicomplexStepProj M k) (ComplexShape.up ℕ))
      (by
        rw [← HomologicalComplex₂.total.map_comp, colAtInl_comp_stepProj,
          total_map_zero])).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  let r_n : ((truncBicomplex M (k + 1)).total (ComplexShape.up ℕ)).X n ⟶
      ((colAt M (k + 1)).total (ComplexShape.up ℕ)).X n :=
    (truncBicomplex M (k + 1)).totalDesc fun p q hpq =>
      if h : q = k + 1 then
        eqToHom (if_pos (le_of_eq h)) ≫ eqToHom (if_pos h).symm ≫
          (colAt M (k + 1)).ιTotal (ComplexShape.up ℕ) p q n hpq
      else 0
  let s_n : ((truncBicomplex M k).total (ComplexShape.up ℕ)).X n ⟶
      ((truncBicomplex M (k + 1)).total (ComplexShape.up ℕ)).X n :=
    (truncBicomplex M k).totalDesc fun p q hpq =>
      if h : q ≤ k then
        eqToHom (if_pos h) ≫ eqToHom (if_pos (Nat.le_succ_of_le h)).symm ≫
          (truncBicomplex M (k + 1)).ιTotal (ComplexShape.up ℕ) p q n hpq
      else 0
  have hr : (HomologicalComplex₂.total.map (colAtInl M k) (ComplexShape.up ℕ)).f n ≫ r_n =
      𝟙 (((colAt M (k + 1)).total (ComplexShape.up ℕ)).X n) := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    rw [Category.comp_id, ← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc]
    dsimp only [r_n]
    rw [HomologicalComplex₂.ι_totalDesc]
    dsimp only [colAtInl, singleAtInl, colAt, singleAt]
    by_cases h : q = k + 1
    · simp only [dif_pos h, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [dif_neg h, zero_comp]
      have hZ : IsZero (if q = k + 1 then (M.X p).X q else 0) := by
        rw [if_neg h]; exact isZero_zero D
      exact hZ.eq_of_src _ _
  have hs : s_n ≫ (HomologicalComplex₂.total.map (truncBicomplexStepProj M k)
        (ComplexShape.up ℕ)).f n =
      𝟙 (((truncBicomplex M k).total (ComplexShape.up ℕ)).X n) := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    rw [Category.comp_id, ← Category.assoc]
    dsimp only [s_n]
    rw [HomologicalComplex₂.ι_totalDesc]
    by_cases h : q ≤ k
    · rw [dif_pos h, Category.assoc, Category.assoc, HomologicalComplex₂.ιTotal_map]
      dsimp only [truncBicomplexStepProj, truncStepProj]
      simp only [dif_pos h, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [dif_neg h, zero_comp]
      have hZ : IsZero (((truncBicomplex M k).X p).X q) := by
        dsimp only [truncBicomplex, truncRow]; rw [if_neg h]; exact isZero_zero D
      exact hZ.eq_of_src _ _
  have hid : r_n ≫ (HomologicalComplex₂.total.map (colAtInl M k) (ComplexShape.up ℕ)).f n +
        (HomologicalComplex₂.total.map (truncBicomplexStepProj M k) (ComplexShape.up ℕ)).f n ≫
          s_n =
      𝟙 (((truncBicomplex M (k + 1)).total (ComplexShape.up ℕ)).X n) := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    rw [Category.comp_id, Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
    dsimp only [r_n]
    rw [HomologicalComplex₂.ι_totalDesc, HomologicalComplex₂.ιTotal_map]
    by_cases h1 : q = k + 1
    · rw [dif_pos h1]
      dsimp only [truncBicomplexStepProj, truncStepProj]
      rw [dif_neg (show ¬(q ≤ k) by omega), zero_comp, zero_comp, add_zero, Category.assoc,
        Category.assoc, HomologicalComplex₂.ιTotal_map]
      dsimp only [colAtInl, singleAtInl]
      simp only [dif_pos h1, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · by_cases h2 : q ≤ k
      · rw [dif_neg h1, zero_comp, zero_add]
        dsimp only [truncBicomplexStepProj, truncStepProj]
        rw [dif_pos h2, Category.assoc, Category.assoc]
        dsimp only [s_n]
        rw [HomologicalComplex₂.ι_totalDesc]
        simp only [dif_pos h2, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      · have hgt : ¬(q ≤ k + 1) := by omega
        have hZ : IsZero (((truncBicomplex M (k + 1)).X p).X q) := by
          dsimp only [truncBicomplex, truncRow]; rw [if_neg hgt]; exact isZero_zero D
        exact hZ.eq_of_src _ _
  exact ShortComplex.Splitting.shortExact { r := r_n, s := s_n, f_r := hr, s_g := hs, id := hid }

/-- Isomorphism `singleAt L j ≅ padZero ((single₀ D).obj (L.X j)) j`. -/
noncomputable def singleAtIsoPadZero (L : CochainComplex D ℕ) (j : ℕ) :
    singleAt L j ≅ padZero ((CochainComplex.single₀ D).obj (L.X j)) j :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      if h : n = j then
        eqToIso (show (singleAt L j).X n = L.X j by dsimp only [singleAt]; rw [if_pos h, h]) ≪≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (L.X j)).symm ≪≫
          eqToIso (show ((CochainComplex.single₀ D).obj (L.X j)).X 0 =
              (padZero ((CochainComplex.single₀ D).obj (L.X j)) j).X n by
            dsimp only [padZero]; rw [if_pos (le_of_eq h.symm), h, Nat.sub_self])
      else
        (show IsZero ((singleAt L j).X n) by
          dsimp only [singleAt]; rw [if_neg h]; exact isZero_zero D).iso
        (show IsZero ((padZero ((CochainComplex.single₀ D).obj (L.X j)) j).X n) by
          dsimp only [padZero]
          by_cases hjn : j ≤ n
          · rw [if_pos hjn]
            have hne : n - j ≠ 0 := by omega
            exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 (L.X j) (n - j) hne
          · rw [if_neg hjn]; exact isZero_zero D))
    (fun n m hnm => by
      change n + 1 = m at hnm
      subst hnm
      dsimp only [singleAt, padZero]
      rw [zero_comp]
      by_cases h : n = j
      · subst h
        have hne : n + 1 - n ≠ 0 := by omega
        have hZ : IsZero (((CochainComplex.single₀ D).obj (L.X n)).X (n + 1 - n)) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 (L.X n) (n + 1 - n) hne
        have hZ' : IsZero (if n ≤ n + 1 then
            ((CochainComplex.single₀ D).obj (L.X n)).X (n + 1 - n) else 0) := by
          rw [if_pos (Nat.le_succ n)]; exact hZ
        exact (hZ'.eq_of_tgt _ _).symm
      · have hZ : IsZero (if n = j then L.X n else 0) := by
          rw [if_neg h]; exact isZero_zero D
        exact hZ.eq_of_src _ _)

/-- Isomorphism `(colAt M j).total (up ℕ) ≅ padZero (bicomplexCol M j) j`. -/
noncomputable def colAtTotalIsoPadZero
    (M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (j : ℕ) :
    (colAt M j).total (ComplexShape.up ℕ) ≅ padZero (bicomplexCol M j) j where
  hom :=
    { f := fun n => (colAt M j).totalDesc fun p q hpq =>
        if h : q = j then
          have hpq' : p + q = n := hpq
          have hjn : j ≤ n := by omega
          have hp : p = n - j := by omega
          eqToHom (show ((colAt M j).X p).X q = (padZero (bicomplexCol M j) j).X n by
            dsimp only [colAt, singleAt, padZero]
            rw [if_pos h, if_pos hjn, h, hp]; rfl)
        else 0
      comm' := fun n m hnm => by
        change n + 1 = m at hnm
        apply HomologicalComplex₂.total.hom_ext
        intro p q hpq
        have hpq' : p + q = n := hpq
        rw [← Category.assoc, ← Category.assoc, HomologicalComplex₂.ι_totalDesc]
        dsimp only [padZero]
        by_cases hq : q = j
        · have hjn : j ≤ n := by omega
          have hjm : j ≤ m := by omega
          have hp : p = n - j := by omega
          have hpm : p + 1 = m - j := by omega
          rw [dif_pos hq, dif_pos ⟨hjn, hjm⟩]
          have hD : (colAt M j).ιTotal (ComplexShape.up ℕ) p q n hpq ≫
              ((colAt M j).total (ComplexShape.up ℕ)).d n m =
              (colAt M j).d₁ (ComplexShape.up ℕ) p q m +
                (colAt M j).d₂ (ComplexShape.up ℕ) p q m := by
            rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
              HomologicalComplex₂.ι_D₂]
          rw [hD, Preadditive.add_comp]
          have hD2 : (colAt M j).d₂ (ComplexShape.up ℕ) p q m = 0 := by
            rw [(colAt M j).d₂_eq (ComplexShape.up ℕ) p (rfl : q + 1 = q + 1) m (by
              change p + (q + 1) = m; omega)]
            have h0 : ((colAt M j).X p).d q (q + 1) = 0 := rfl
            rw [h0, zero_comp, smul_zero]
          rw [hD2, zero_comp, add_zero,
            (colAt M j).d₁_eq (ComplexShape.up ℕ) (rfl : p + 1 = p + 1) q m (by
              change (p + 1) + q = m; omega),
            Linear.units_smul_comp, Category.assoc, HomologicalComplex₂.ι_totalDesc, dif_pos hq]
          rw [show ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                ⟨p, q⟩ = 1 from rfl, one_smul]
          have hcol : ((colAt M j).d p (p + 1)).f q =
              eqToHom (show ((colAt M j).X p).X q = (bicomplexCol M j).X p by
                dsimp only [colAt, singleAt]; rw [if_pos hq, hq]; rfl) ≫
              (bicomplexCol M j).d p (p + 1) ≫
              eqToHom (show (bicomplexCol M j).X (p + 1) = ((colAt M j).X (p + 1)).X q by
                dsimp only [colAt, singleAt]; rw [if_pos hq, hq]; rfl) := by
            subst hq; dsimp only [colAt, singleAtMap]; rw [dif_pos rfl]; rfl
          have hd_eq : eqToHom (congrArg (bicomplexCol M j).X hp.symm) ≫
              (bicomplexCol M j).d p (p + 1) ≫
              eqToHom (congrArg (bicomplexCol M j).X hpm) =
              (bicomplexCol M j).d (n - j) (m - j) :=
            d_eq_of_eq hp hpm
          rw [hcol, ← hd_eq]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        · rw [dif_neg hq, zero_comp]
          have hZ : IsZero (((colAt M j).X p).X q) := by
            dsimp only [colAt, singleAt]; rw [if_neg hq]; exact isZero_zero D
          exact (hZ.eq_of_src _ _).symm }
  inv :=
    { f := fun n =>
        if h : j ≤ n then
          eqToHom (show (padZero (bicomplexCol M j) j).X n = ((colAt M j).X (n - j)).X j by
            dsimp only [colAt, singleAt, padZero]
            rw [if_pos h, if_pos rfl]; rfl) ≫
          (colAt M j).ιTotal (ComplexShape.up ℕ) (n - j) j n (Nat.sub_add_cancel h)
        else 0
      comm' := fun n m hnm => by
        change n + 1 = m at hnm
        dsimp only [padZero]
        by_cases h1 : j ≤ n
        · have h2 : j ≤ m := by omega
          have hsub : n - j + 1 = m - j := by omega
          rw [dif_pos h1, dif_pos h2, dif_pos ⟨h1, h2⟩]
          have hD : (colAt M j).ιTotal (ComplexShape.up ℕ) (n - j) j n (Nat.sub_add_cancel h1) ≫
              ((colAt M j).total (ComplexShape.up ℕ)).d n m =
              (colAt M j).d₁ (ComplexShape.up ℕ) (n - j) j m +
                (colAt M j).d₂ (ComplexShape.up ℕ) (n - j) j m := by
            rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
              HomologicalComplex₂.ι_D₂]
          have hD2 : (colAt M j).d₂ (ComplexShape.up ℕ) (n - j) j m = 0 := by
            rw [(colAt M j).d₂_eq (ComplexShape.up ℕ) (n - j) (rfl : j + 1 = j + 1) m (by
              change (n - j) + (j + 1) = m; omega)]
            have h0 : ((colAt M j).X (n - j)).d j (j + 1) = 0 := rfl
            rw [h0, zero_comp, smul_zero]
          rw [Category.assoc, hD, hD2, add_zero,
            (colAt M j).d₁_eq (ComplexShape.up ℕ) (rfl : n - j + 1 = n - j + 1) j m (by
              change (n - j + 1) + j = m; omega)]
          rw [show ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                ⟨n - j, j⟩ = 1 from rfl, one_smul]
          have hcol : ((colAt M j).d (n - j) (n - j + 1)).f j =
              eqToHom (show ((colAt M j).X (n - j)).X j = (bicomplexCol M j).X (n - j) by
                dsimp only [colAt, singleAt]; rw [if_pos rfl]; rfl) ≫
              (bicomplexCol M j).d (n - j) (n - j + 1) ≫
              eqToHom (show (bicomplexCol M j).X (n - j + 1) = ((colAt M j).X (n - j + 1)).X j by
                dsimp only [colAt, singleAt]; rw [if_pos rfl]; rfl) := by
            dsimp only [colAt, singleAtMap]; rw [dif_pos rfl]; rfl
          have hd_eq : eqToHom (congrArg (bicomplexCol M j).X (rfl : n - j = n - j)) ≫
              (bicomplexCol M j).d (n - j) (n - j + 1) ≫
              eqToHom (congrArg (bicomplexCol M j).X hsub) =
              (bicomplexCol M j).d (n - j) (m - j) :=
            d_eq_of_eq rfl hsub
          have hι_gen : ∀ (r : ℕ) (hr : n - j + 1 = r) (hrm : r + j = m),
              eqToHom (congrArg (fun p => ((colAt M j).X p).X j) hr.symm) ≫
                (colAt M j).ιTotal (ComplexShape.up ℕ) (n - j + 1) j m (by
                  change (n - j + 1) + j = m; omega) =
              (colAt M j).ιTotal (ComplexShape.up ℕ) r j m hrm := by
            intro r hr hrm; subst hr; simp
          have hι := hι_gen (m - j) hsub (Nat.sub_add_cancel h2)
          rw [hcol, ← hd_eq, ← hι]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp]
        · rw [dif_neg h1, dif_neg (show ¬(j ≤ n ∧ j ≤ m) by omega), zero_comp, zero_comp] }
  hom_inv_id := by
    ext n p q hpq
    have hpq' : p + q = n := hpq
    dsimp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    rw [Category.comp_id, ← Category.assoc, HomologicalComplex₂.ι_totalDesc]
    by_cases hq : q = j
    · have hjn : j ≤ n := by omega
      have hp : p = n - j := by omega
      rw [dif_pos hq, dif_pos hjn]
      subst hq; subst hp
      simp
    · have hZ : IsZero (((colAt M j).X p).X q) := by
        dsimp only [colAt, singleAt]; rw [if_neg hq]; exact isZero_zero D
      exact hZ.eq_of_src _ _
  inv_hom_id := by
    ext n
    dsimp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    by_cases hjn : j ≤ n
    · rw [dif_pos hjn, Category.assoc, HomologicalComplex₂.ι_totalDesc, dif_pos rfl]
      simp
    · rw [dif_neg hjn, zero_comp]
      have hZ : IsZero ((padZero (bicomplexCol M j) j).X n) := by
        dsimp only [padZero]; rw [if_neg hjn]; exact isZero_zero D
      exact hZ.eq_of_src _ _

lemma colAug_comp_d_zero
    {M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    {L : CochainComplex D ℕ} (α : L ⟶ M.X 0) (hα : α ≫ M.d 0 1 = 0) (j : ℕ) :
    (α.f j : L.X j ⟶ (bicomplexCol M j).X 0) ≫ (bicomplexCol M j).d 0 1 = 0 := by
  change α.f j ≫ (M.d 0 1).f j = 0
  simp [← HomologicalComplex.comp_f, hα]

lemma singleAtMap_comp_d_zero
    {M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    {L : CochainComplex D ℕ} (α : L ⟶ M.X 0) (hα : α ≫ M.d 0 1 = 0) (j : ℕ) :
    (singleAtMap α j : singleAt L j ⟶ (colAt M j).X 0) ≫ (colAt M j).d 0 1 = 0 := by
  ext q
  dsimp only [singleAtMap, colAt, HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  by_cases hq : q = j
  · rw [dif_pos hq, dif_pos hq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h0 : α.f q ≫ (M.d 0 1).f q = 0 := by simp [← HomologicalComplex.comp_f, hα]
    rw [← Category.assoc (α.f q), h0, zero_comp, comp_zero]
  · rw [dif_neg hq, zero_comp]

lemma truncRowMap_comp_d_zero
    {M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    {L : CochainComplex D ℕ} (α : L ⟶ M.X 0) (hα : α ≫ M.d 0 1 = 0) (k : ℕ) :
    (truncRowMap α k : truncRow L k ⟶ (truncBicomplex M k).X 0) ≫ (truncBicomplex M k).d 0 1 =
      0 := by
  ext q
  dsimp only [truncRowMap, truncBicomplex, HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  by_cases hq : q ≤ k
  · rw [dif_pos hq, dif_pos hq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h0 : α.f q ≫ (M.d 0 1).f q = 0 := by simp [← HomologicalComplex.comp_f, hα]
    rw [← Category.assoc (α.f q), h0, zero_comp, comp_zero]
  · rw [dif_neg hq, zero_comp]

lemma quasiIso_colAt_totAug
    {M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    {L : CochainComplex D ℕ} (α : L ⟶ M.X 0) (hα : α ≫ M.d 0 1 = 0) (j : ℕ)
    (hcol : QuasiIso ((CochainComplex.fromSingle₀Equiv (bicomplexCol M j) (L.X j)).symm
      ⟨α.f j, colAug_comp_d_zero α hα j⟩)) :
    QuasiIso (totAug (M := colAt M j) (singleAtMap α j)
      (singleAtMap_comp_d_zero α hα j)) := by
  let colAug : (CochainComplex.single₀ D).obj (L.X j) ⟶ bicomplexCol M j :=
    (CochainComplex.fromSingle₀Equiv (bicomplexCol M j) (L.X j)).symm
      ⟨α.f j, colAug_comp_d_zero α hα j⟩
  have hsq : totAug (M := colAt M j) (singleAtMap α j)
        (singleAtMap_comp_d_zero α hα j) ≫ (colAtTotalIsoPadZero M j).hom =
      (singleAtIsoPadZero L j).hom ≫ padZeroMap colAug j := by
    ext n
    by_cases h : n = j
    · subst h
      dsimp only [totAug, singleAtMap, colAtTotalIsoPadZero, singleAtIsoPadZero, padZeroMap,
        HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents]
      rw [dif_pos rfl, dif_pos rfl, dif_pos (le_refl n), Category.assoc, Category.assoc,
        HomologicalComplex₂.ι_totalDesc, dif_pos rfl]
      have h0 : n - n = 0 := Nat.sub_self n
      let αn : L.X n ⟶ (bicomplexCol M n).X 0 := α.f n
      have hcol0 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (L.X n)).inv ≫
          colAug.f 0 = αn :=
        (Category.id_comp _).trans (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _)
      have hf_eq : eqToHom (congrArg ((CochainComplex.single₀ D).obj (L.X n)).X h0.symm) ≫
          colAug.f (n - n) ≫ eqToHom (congrArg (bicomplexCol M n).X h0) = colAug.f 0 :=
        hom_f_eq_of_eq colAug h0
      have hLHS : eqToHom (show (if n = n then L.X n else 0) = L.X n from if_pos rfl) ≫
            (αn ≫ eqToHom (show (bicomplexCol M n).X 0 = (if n = n then (M.X 0).X n else 0) by
              rw [if_pos rfl]; rfl)) ≫
            eqToHom (show ((colAt M n).X 0).X n = (padZero (bicomplexCol M n) n).X n by
              dsimp only [colAt, singleAt, padZero]; rw [if_pos rfl, if_pos (le_refl n), h0]; rfl) =
          (eqToHom (show (if n = n then L.X n else 0) = L.X n from if_pos rfl) ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (L.X n)).inv ≫
              eqToHom (show ((CochainComplex.single₀ D).obj (L.X n)).X 0 =
                (padZero ((CochainComplex.single₀ D).obj (L.X n)) n).X n by
                dsimp only [padZero]; rw [if_pos (le_refl n), h0])) ≫
            eqToHom (show (padZero ((CochainComplex.single₀ D).obj (L.X n)) n).X n =
                ((CochainComplex.single₀ D).obj (L.X n)).X (n - n) from if_pos (le_refl n)) ≫
              colAug.f (n - n) ≫
              eqToHom (show (bicomplexCol M n).X (n - n) =
                (padZero (bicomplexCol M n) n).X n from (if_pos (le_refl n)).symm) := by
        rw [← hcol0, ← hf_eq]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      exact hLHS
    · have hZ : IsZero ((singleAt L j).X n) := by
        dsimp only [singleAt]; rw [if_neg h]; exact isZero_zero D
      exact hZ.eq_of_src _ _
  have hQ : QuasiIso ((singleAtIsoPadZero L j).hom ≫ padZeroMap colAug j) :=
    quasiIso_comp _ _ (hφ' := quasiIso_padZeroMap colAug hcol j)
  rw [← hsq] at hQ
  exact quasiIso_of_comp_right _ (colAtTotalIsoPadZero M j).hom

lemma quasiIso_trunc_totAug
    {M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    {L : CochainComplex D ℕ} (α : L ⟶ M.X 0) (hα : α ≫ M.d 0 1 = 0)
    (hcol : ∀ q : ℕ, QuasiIso ((CochainComplex.fromSingle₀Equiv (bicomplexCol M q) (L.X q)).symm
      ⟨α.f q, colAug_comp_d_zero α hα q⟩)) :
    ∀ k : ℕ, QuasiIso (totAug (M := truncBicomplex M k) (truncRowMap α k)
      (truncRowMap_comp_d_zero α hα k))
  | 0 => by
    let eL : singleAt L 0 ≅ truncRow L 0 :=
      HomologicalComplex.Hom.isoOfComponents
        (fun q => eqToIso (by dsimp only [singleAt, truncRow]; simp))
        (fun q q' h => by
          change q + 1 = q' at h
          dsimp only [singleAt, truncRow]
          rw [zero_comp, dif_neg (show ¬(q ≤ 0 ∧ q' ≤ 0) by omega), comp_zero])
    let eM : colAt M 0 ≅ truncBicomplex M 0 :=
      HomologicalComplex.Hom.isoOfComponents
        (fun p => HomologicalComplex.Hom.isoOfComponents
          (fun q => eqToIso (by dsimp only [colAt, singleAt, truncBicomplex, truncRow]; simp))
          (fun q q' h => by
            change q + 1 = q' at h
            dsimp only [colAt, singleAt, truncBicomplex, truncRow]
            rw [zero_comp, dif_neg (show ¬(q ≤ 0 ∧ q' ≤ 0) by omega), comp_zero]))
        (fun p p' _ => by
          ext q
          dsimp only [colAt, singleAtMap, truncBicomplex, truncRowMap, HomologicalComplex.comp_f,
            HomologicalComplex.Hom.isoOfComponents]
          by_cases hq : q = 0
          · subst hq
            simp only [eqToIso.hom, dif_pos rfl, dif_pos (le_refl 0),
              eqToHom_refl, Category.id_comp, Category.comp_id]
          · simp only [dif_neg hq, dif_neg (show ¬(q ≤ 0) by omega), zero_comp, comp_zero])
    have hsq : eL.hom ≫ totAug (M := truncBicomplex M 0) (truncRowMap α 0)
          (truncRowMap_comp_d_zero α hα 0) =
        totAug (M := colAt M 0) (singleAtMap α 0)
          (singleAtMap_comp_d_zero α hα 0) ≫
          HomologicalComplex₂.total.map eM.hom (ComplexShape.up ℕ) := by
      ext n
      dsimp only [totAug, singleAtMap, truncRowMap, eL, eM, HomologicalComplex.comp_f,
        HomologicalComplex.Hom.isoOfComponents]
      rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
      dsimp only [HomologicalComplex.Hom.isoOfComponents]
      by_cases hn : n = 0
      · subst hn
        simp only [eqToIso.hom, dif_pos rfl, dif_pos (le_refl 0), Category.assoc,
          eqToHom_refl, Category.id_comp]
      · simp only [dif_neg hn, dif_neg (show ¬(n ≤ 0) by omega), zero_comp, comp_zero]
    have hQ : QuasiIso (totAug (M := colAt M 0) (singleAtMap α 0)
        (singleAtMap_comp_d_zero α hα 0) ≫
        HomologicalComplex₂.total.map eM.hom (ComplexShape.up ℕ)) :=
      quasiIso_comp _ _ (hφ := quasiIso_colAt_totAug α hα 0 (hcol 0))
        (hφ' := inferInstanceAs
          (QuasiIso (HomologicalComplex₂.total.mapIso eM (ComplexShape.up ℕ)).hom))
    rw [← hsq] at hQ
    exact quasiIso_of_comp_left eL.hom _
  | k + 1 => by
    have ih := quasiIso_trunc_totAug α hα hcol k
    have hcolk := quasiIso_colAt_totAug α hα (k + 1) (hcol (k + 1))
    let S₁ : ShortComplex (CochainComplex D ℕ) :=
      ShortComplex.mk (singleAtInl L k) (truncStepProj L k) (singleAtInl_comp_truncStepProj L k)
    let S₂ : ShortComplex (CochainComplex D ℕ) :=
      ShortComplex.mk
        (HomologicalComplex₂.total.map (colAtInl M k) (ComplexShape.up ℕ))
        (HomologicalComplex₂.total.map (truncBicomplexStepProj M k) (ComplexShape.up ℕ))
        (by rw [← HomologicalComplex₂.total.map_comp, colAtInl_comp_stepProj, total_map_zero])
    let φ : S₁ ⟶ S₂ :=
      { τ₁ := totAug (M := colAt M (k + 1)) (singleAtMap α (k + 1))
          (singleAtMap_comp_d_zero α hα (k + 1))
        τ₂ := totAug (M := truncBicomplex M (k + 1)) (truncRowMap α (k + 1))
          (truncRowMap_comp_d_zero α hα (k + 1))
        τ₃ := totAug (M := truncBicomplex M k) (truncRowMap α k)
          (truncRowMap_comp_d_zero α hα k)
        comm₁₂ := by
          ext n
          dsimp only [S₁, S₂, totAug, singleAtInl, singleAtMap, truncRowMap,
            HomologicalComplex.comp_f]
          rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
          dsimp only [colAtInl, singleAtInl]
          by_cases hn : n = k + 1
          · simp only [dif_pos hn, dif_pos (le_of_eq hn), Category.assoc, eqToHom_trans_assoc,
              eqToHom_refl, Category.id_comp]
          · simp only [dif_neg hn, zero_comp, comp_zero]
        comm₂₃ := by
          ext n
          dsimp only [S₁, S₂, totAug, truncStepProj, truncRowMap, HomologicalComplex.comp_f]
          rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
          dsimp only [truncBicomplexStepProj, truncStepProj]
          by_cases hn : n ≤ k
          · simp only [dif_pos hn, dif_pos (Nat.le_succ_of_le hn), Category.assoc,
              eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          · simp only [dif_neg hn, zero_comp, comp_zero] }
    exact quasiIso_τ₂ φ (truncRow_shortExact L k) (truncTotal_shortExact M k) hcolk ih

/-- Acyclic-Columns Lemma: if every augmented column `0 → L.X q → (M.X 0).X q → (M.X 1).X q → ...`
is exact, then `totAug α hα : L ⟶ M.total (up ℕ)` induces an isomorphism on homology in every
degree `n`. -/
lemma isIso_homologyMap_totAug
    {M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    {L : CochainComplex D ℕ} (α : L ⟶ M.X 0) (hα : α ≫ M.d 0 1 = 0)
    (hcol : ∀ q : ℕ, QuasiIso ((CochainComplex.fromSingle₀Equiv (bicomplexCol M q) (L.X q)).symm
      ⟨α.f q, colAug_comp_d_zero α hα q⟩))
    (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (totAug α hα) n) := by
  let k := n + 1
  have hsq : totAug α hα ≫
        HomologicalComplex₂.total.map (truncBicomplexProj M k) (ComplexShape.up ℕ) =
      truncProj L k ≫ totAug (M := truncBicomplex M k) (truncRowMap α k)
        (truncRowMap_comp_d_zero α hα k) := by
    ext m
    dsimp only [totAug, truncProj, truncRowMap, HomologicalComplex.comp_f]
    rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
    dsimp only [truncBicomplexProj, truncProj]
    by_cases hm : m ≤ k
    · simp only [dif_pos hm, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · simp only [dif_neg hm, comp_zero, zero_comp]
  have hLiso : IsIso (HomologicalComplex.homologyMap (truncProj L k) n) := by
    apply isIso_homologyMap_of_iso_le
    intro m hm
    dsimp only [truncProj]
    rw [dif_pos hm]
    infer_instance
  have hMiso : IsIso (HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map (truncBicomplexProj M k) (ComplexShape.up ℕ)) n) := by
    apply isIso_homologyMap_of_iso_le
    intro m hm
    let inv_m : ((truncBicomplex M k).total (ComplexShape.up ℕ)).X m ⟶
        (M.total (ComplexShape.up ℕ)).X m :=
      (truncBicomplex M k).totalDesc fun p q hpq =>
        have hpq' : p + q = m := hpq
        have hqk : q ≤ k := by omega
        eqToHom (by dsimp only [truncBicomplex, truncRow]; rw [if_pos hqk]) ≫
          M.ιTotal (ComplexShape.up ℕ) p q m hpq
    refine ⟨⟨inv_m, ?_, ?_⟩⟩
    · apply HomologicalComplex₂.total.hom_ext
      intro p q hpq
      have hpq' : p + q = m := hpq
      have hqk : q ≤ k := by omega
      rw [Category.comp_id, ← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
        HomologicalComplex₂.ι_totalDesc]
      dsimp only [truncBicomplexProj, truncProj]
      rw [dif_pos hqk]
      simp
    · apply HomologicalComplex₂.total.hom_ext
      intro p q hpq
      have hpq' : p + q = m := hpq
      have hqk : q ≤ k := by omega
      rw [Category.comp_id, ← Category.assoc, HomologicalComplex₂.ι_totalDesc, Category.assoc,
        HomologicalComplex₂.ιTotal_map]
      dsimp only [truncBicomplexProj, truncProj]
      rw [dif_pos hqk]
      simp
  have hTiso : IsIso (HomologicalComplex.homologyMap
      (totAug (M := truncBicomplex M k) (truncRowMap α k)
        (truncRowMap_comp_d_zero α hα k)) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1
      ((quasiIso_iff _).1 (quasiIso_trunc_totAug α hα hcol k) n)
  have hHsq : HomologicalComplex.homologyMap (totAug α hα) n ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map (truncBicomplexProj M k) (ComplexShape.up ℕ)) n =
      HomologicalComplex.homologyMap (truncProj L k) n ≫
        HomologicalComplex.homologyMap
          (totAug (M := truncBicomplex M k) (truncRowMap α k)
            (truncRowMap_comp_d_zero α hα k)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hsq]
  have hcomp : IsIso (HomologicalComplex.homologyMap (totAug α hα) n ≫
      HomologicalComplex.homologyMap
        (HomologicalComplex₂.total.map (truncBicomplexProj M k) (ComplexShape.up ℕ)) n) := by
    rw [hHsq]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hLiso hTiso
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hMiso hcomp

end AcyclicColumns

section LeftEdge

variable {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A] [EnoughInjectives B]
  (G : A ⥤ B) (F : B ⥤ C) [G.Additive] [F.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteLimits F]

/-- Functoriality of `mapBicomplex` on morphisms of bicomplexes. -/
noncomputable def mapBicomplexMap
    {M N : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    (U : M ⟶ N) : mapBicomplex F M ⟶ mapBicomplex F N :=
  ((F.mapHomologicalComplex (ComplexShape.up ℕ)).mapHomologicalComplex (ComplexShape.up ℕ)).map U

omit [PreservesFiniteLimits F] in
lemma isoRightDerivedObj_resOfIso {X : B} (I : InjectiveResolution X) {L : CochainComplex B ℕ}
    (e : I.cocomplex ≅ L) (p : ℕ) :
    ((resOfIso I e).isoRightDerivedObj F p).hom =
      (I.isoRightDerivedObj F p).hom ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map e.hom) p := by
  have h := I.isoRightDerivedObj_hom_naturality (𝟙 X) (resOfIso I e) e.hom (by simp [resOfIso]) F p
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

omit [EnoughInjectives B] [PreservesFiniteLimits F] in
lemma mapBicomplex_ε_comp_d {K : CochainComplex B ℕ} (CE : CartanEilenbergResolution K) :
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE.ε :
        (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶ (mapBicomplex F CE.J).X 0) ≫
      (mapBicomplex F CE.J).d 0 1 = 0 := by
  change (F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE.ε ≫
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (CE.J.d 0 1) = 0
  rw [← Functor.map_comp, CE.ε_comp_d, Functor.map_zero]

/-- The total augmentation morphism `Φ_p` for `(I, CE)`. -/
noncomputable def leftEdgePhi (p : ℕ) {X : A} (I : InjectiveResolution X)
    (CE : CartanEilenbergResolution
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) :
    ((G ⋙ F).rightDerived p).obj X ⟶
      ((mapBicomplex F CE.J).total (ComplexShape.up ℕ)).homology p :=
  (I.isoRightDerivedObj (G ⋙ F) p).hom ≫
    HomologicalComplex.homologyMap
      (totAug (M := mapBicomplex F CE.J)
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE.ε)
        (mapBicomplex_ε_comp_d F CE)) p

/-- The horizontal-cycles inclusion morphism `κ_p` for `(I, CE)`. -/
noncomputable def leftEdgeKappa (p : ℕ) {X : A} (I : InjectiveResolution X)
    (CE : CartanEilenbergResolution
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) :
    (F.rightDerived p).obj (G.obj X) ⟶
      ((mapBicomplex F CE.J).total (ComplexShape.up ℕ)).homology p :=
  (F.rightDerived p).map (I.toRightDerivedZero' G) ≫
    ((CE.cyclesRes 0).isoRightDerivedObj F p).hom ≫
    HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (eqToIso (CE.cyclesRes_cocomplex 0)).hom) p ≫
    HomologicalComplex.homologyMap (totInclCyclesZero F CE.J) p

omit [EnoughInjectives A] [PreservesFiniteLimits G] in
lemma isIso_totAug_of_acyclic (hAcyc : SendsInjectivesToAcyclics G F) {X : A}
    (I : InjectiveResolution X)
    (CE : CartanEilenbergResolution ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex))
    (p : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (totAug (M := mapBicomplex F CE.J)
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE.ε)
        (mapBicomplex_ε_comp_d F CE)) p) := by
  let Fε : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ⟶
      (mapBicomplex F CE.J).X 0 :=
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE.ε
  have hFε : Fε ≫ (mapBicomplex F CE.J).d 0 1 = 0 := mapBicomplex_ε_comp_d F CE
  refine isIso_homologyMap_totAug (M := mapBicomplex F CE.J) Fε hFε ?_ p
  intro q
  let R := ceColResDef CE q
  let colAug : (CochainComplex.single₀ C).obj (F.obj (G.obj (I.cocomplex.X q))) ⟶
      bicomplexCol (mapBicomplex F CE.J) q :=
    (CochainComplex.fromSingle₀Equiv (bicomplexCol (mapBicomplex F CE.J) q)
      (F.obj (G.obj (I.cocomplex.X q)))).symm
      ⟨Fε.f q, colAug_comp_d_zero Fε hFε q⟩
  rw [quasiIso_iff]
  intro m
  cases m with
  | zero =>
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have hπ0 : IsIso
        (((CochainComplex.single₀ C).obj (F.obj (G.obj (I.cocomplex.X q)))).homologyπ 0) :=
      inferInstanceAs (IsIso (CochainComplex.isoHomologyπ₀ _).hom)
    have hπ1 : IsIso ((bicomplexCol (mapBicomplex F CE.J) q).homologyπ 0) :=
      inferInstanceAs (IsIso (CochainComplex.isoHomologyπ₀ _).hom)
    have hZ0 : IsIso (R.toRightDerivedZero' F) := inferInstance
    let S0 := (CochainComplex.single₀ C).obj (F.obj (G.obj (I.cocomplex.X q)))
    have hS0d : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
          (F.obj (G.obj (I.cocomplex.X q)))).inv ≫ S0.d 0 1 = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 _ 1 (by decide)).eq_of_tgt _ _
    let eS0 : F.obj (G.obj (I.cocomplex.X q)) ≅ S0.cycles 0 :=
      { hom := S0.liftCycles
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 _).inv 1 (by simp) hS0d
        inv := S0.iCycles 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 _).hom
        hom_inv_id := by
          rw [← Category.assoc, HomologicalComplex.liftCycles_i, Iso.inv_hom_id]
        inv_hom_id := by
          apply (cancel_mono (S0.iCycles 0)).1
          rw [Category.id_comp, Category.assoc, HomologicalComplex.liftCycles_i, Category.assoc,
            Iso.hom_inv_id, Category.comp_id] }
    let R0 : F.obj (G.obj (I.cocomplex.X q)) ⟶
        (bicomplexCol (mapBicomplex F CE.J) q).cycles 0 :=
      R.toRightDerivedZero' F
    have hR0 : R0 ≫ (bicomplexCol (mapBicomplex F CE.J) q).iCycles 0 = F.map (CE.ε.f q) := by
      have h : R0 ≫ (bicomplexCol (mapBicomplex F CE.J) q).iCycles 0 =
          F.map (resIota (ceColResDef CE q)) :=
        R.toRightDerivedZero'_comp_iCycles F
      rw [resIota_ceColResDef] at h
      exact h
    have hCeq : eS0.hom ≫ HomologicalComplex.cyclesMap colAug 0 = R0 := by
      apply (cancel_mono ((bicomplexCol (mapBicomplex F CE.J) q).iCycles 0)).1
      rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc]
      have hli : eS0.hom ≫ S0.iCycles 0 =
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 _).inv :=
        HomologicalComplex.liftCycles_i S0 _ 1 (by simp) hS0d
      rw [hli, hR0]
      have hcol0 : colAug.f 0 = Fε.f q := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
      change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 _).inv ≫ colAug.f 0 =
        F.map (CE.ε.f q)
      rw [hcol0]
      change 𝟙 _ ≫ F.map (CE.ε.f q) = F.map (CE.ε.f q)
      rw [Category.id_comp]
    have hCiso : IsIso (HomologicalComplex.cyclesMap colAug 0) := by
      have hcomp : IsIso (eS0.hom ≫ HomologicalComplex.cyclesMap colAug 0) := by
        rw [hCeq]; exact hZ0
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (Iso.isIso_hom eS0) hcomp
    have hHnat : ((CochainComplex.single₀ C).obj _).homologyπ 0 ≫
          HomologicalComplex.homologyMap colAug 0 =
        HomologicalComplex.cyclesMap colAug 0 ≫
          (bicomplexCol (mapBicomplex F CE.J) q).homologyπ 0 :=
      HomologicalComplex.homologyπ_naturality colAug 0
    have hcomp : IsIso (((CochainComplex.single₀ C).obj _).homologyπ 0 ≫
        HomologicalComplex.homologyMap colAug 0) := by
      rw [hHnat]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hCiso hπ1
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hπ0 hcomp
  | succ m =>
    rw [quasiIsoAt_iff_exactAt]
    · rw [HomologicalComplex.exactAt_iff_isZero_homology]
      have : Injective (I.cocomplex.X q) := I.injective q
      have hZ : IsZero ((F.rightDerived (m + 1)).obj (G.obj (I.cocomplex.X q))) :=
        hAcyc (I.cocomplex.X q) m
      exact IsZero.of_iso hZ (R.isoRightDerivedObj F (m + 1)).symm
    · exact CochainComplex.exactAt_succ_single_obj _ _

omit [PreservesFiniteLimits G] in
lemma isIso_leftEdgePhi (hAcyc : SendsInjectivesToAcyclics G F) (p : ℕ) {X : A}
    (I : InjectiveResolution X)
    (CE : CartanEilenbergResolution
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) :
    IsIso (leftEdgePhi G F p I CE) := by
  dsimp only [leftEdgePhi]
  have hT := isIso_totAug_of_acyclic G F hAcyc I CE p
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hT

/-- Candidate left edge morphism `κ_p ≫ Φ_p⁻¹` computed from `(I, CE)`. -/
noncomputable def leftEdgeAt (hAcyc : SendsInjectivesToAcyclics G F) (p : ℕ) {X : A}
    (I : InjectiveResolution X)
    (CE : CartanEilenbergResolution
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) :
    (F.rightDerived p).obj (G.obj X) ⟶ ((G ⋙ F).rightDerived p).obj X :=
  have := isIso_leftEdgePhi G F hAcyc p I CE
  leftEdgeKappa G F p I CE ≫ inv (leftEdgePhi G F p I CE)

omit [PreservesFiniteLimits G] in
lemma leftEdgeAt_comm_of_lift (hAcyc : SendsInjectivesToAcyclics G F) (p : ℕ)
    {X Y : A} (f : X ⟶ Y) (I : InjectiveResolution X) (I' : InjectiveResolution Y)
    (CE : CartanEilenbergResolution
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex))
    (CE' : CartanEilenbergResolution
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex))
    (φ : I.cocomplex ⟶ I'.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ I'.ι.f 0)
    (U : CE.J ⟶ CE'.J)
    (hU : CE.ε ≫ U.f 0 = (G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ ≫ CE'.ε) :
    (F.rightDerived p).map (G.map f) ≫ leftEdgeAt G F hAcyc p I' CE' =
      leftEdgeAt G F hAcyc p I CE ≫ ((G ⋙ F).rightDerived p).map f := by
  have hP1 := isIso_leftEdgePhi G F hAcyc p I CE
  have hP2 := isIso_leftEdgePhi G F hAcyc p I' CE'
  let FU := mapBicomplexMap F U
  let totFU := HomologicalComplex₂.total.map FU (ComplexShape.up ℕ)
  have hPhi : leftEdgePhi G F p I CE ≫ HomologicalComplex.homologyMap totFU p =
      ((G ⋙ F).rightDerived p).map f ≫ leftEdgePhi G F p I' CE' := by
    let isoI : ((G ⋙ F).rightDerived p).obj X ⟶
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).homology p :=
      (I.isoRightDerivedObj (G ⋙ F) p).hom
    let isoI' : ((G ⋙ F).rightDerived p).obj Y ⟶
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).homology p :=
      (I'.isoRightDerivedObj (G ⋙ F) p).hom
    let FGφ : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ⟶
        (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex) :=
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)
    have hGF : ((G ⋙ F).rightDerived p).map f ≫ isoI' =
        isoI ≫ HomologicalComplex.homologyMap FGφ p :=
      I.isoRightDerivedObj_hom_naturality f I' φ hφ (G ⋙ F) p
    let Fε : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ⟶
        (mapBicomplex F CE.J).X 0 := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE.ε
    let Fε' : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex) ⟶
        (mapBicomplex F CE'.J).X 0 := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE'.ε
    have htot : totAug (M := mapBicomplex F CE.J) Fε (mapBicomplex_ε_comp_d F CE) ≫ totFU =
        FGφ ≫ totAug (M := mapBicomplex F CE'.J) Fε' (mapBicomplex_ε_comp_d F CE') := by
      ext n
      dsimp only [totAug, totFU, HomologicalComplex.comp_f]
      rw [Category.assoc, HomologicalComplex₂.ιTotal_map, ← Category.assoc]
      have hU_n : Fε.f n ≫ (FU.f 0).f n = FGφ.f n ≫ Fε'.f n := by
        have hU' := HomologicalComplex.congr_hom
          (congrArg ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map) hU) n
        simp only [Functor.map_comp, HomologicalComplex.comp_f] at hU'
        exact hU'
      rw [hU_n, Category.assoc]
    change (isoI ≫ HomologicalComplex.homologyMap
        (totAug (M := mapBicomplex F CE.J) Fε (mapBicomplex_ε_comp_d F CE)) p) ≫
        HomologicalComplex.homologyMap totFU p =
      ((G ⋙ F).rightDerived p).map f ≫
        isoI' ≫ HomologicalComplex.homologyMap
          (totAug (M := mapBicomplex F CE'.J) Fε' (mapBicomplex_ε_comp_d F CE')) p
    calc (isoI ≫ HomologicalComplex.homologyMap
            (totAug (M := mapBicomplex F CE.J) Fε (mapBicomplex_ε_comp_d F CE)) p) ≫
          HomologicalComplex.homologyMap totFU p
        = isoI ≫ HomologicalComplex.homologyMap
            (totAug (M := mapBicomplex F CE.J) Fε (mapBicomplex_ε_comp_d F CE) ≫ totFU) p := by
            rw [Category.assoc, HomologicalComplex.homologyMap_comp]
      _ = isoI ≫ HomologicalComplex.homologyMap
            (FGφ ≫ totAug (M := mapBicomplex F CE'.J) Fε' (mapBicomplex_ε_comp_d F CE')) p := by
            rw [htot]
      _ = (isoI ≫ HomologicalComplex.homologyMap FGφ p) ≫
            HomologicalComplex.homologyMap
              (totAug (M := mapBicomplex F CE'.J) Fε' (mapBicomplex_ε_comp_d F CE')) p := by
            rw [HomologicalComplex.homologyMap_comp, Category.assoc]
      _ = ((G ⋙ F).rightDerived p).map f ≫ isoI' ≫
            HomologicalComplex.homologyMap
              (totAug (M := mapBicomplex F CE'.J) Fε' (mapBicomplex_ε_comp_d F CE')) p := by
            rw [← hGF, Category.assoc]
  let UZ0 : bicomplexColCycles CE.J 0 ⟶ bicomplexColCycles CE'.J 0 :=
    { f := fun m => HomologicalComplex.cyclesMap (U.f m) 0
      comm' := fun m m' _ => by
        change HomologicalComplex.cyclesMap (U.f m) 0 ≫
            HomologicalComplex.cyclesMap (CE'.J.d m m') 0 =
          HomologicalComplex.cyclesMap (CE.J.d m m') 0 ≫ HomologicalComplex.cyclesMap (U.f m') 0
        rw [← HomologicalComplex.cyclesMap_comp, ← HomologicalComplex.cyclesMap_comp, U.comm m m'] }
  have hUZ0_comm : (ceCyclesResDef CE 0).ι.f 0 ≫ UZ0.f 0 =
      HomologicalComplex.cyclesMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) 0 ≫
        (ceCyclesResDef CE' 0).ι.f 0 := by
    change resIota (ceCyclesResDef CE 0) ≫ HomologicalComplex.cyclesMap (U.f 0) 0 =
      HomologicalComplex.cyclesMap _ 0 ≫ resIota (ceCyclesResDef CE' 0)
    rw [resIota_ceCyclesResDef, resIota_ceCyclesResDef]
    exact (HomologicalComplex.cyclesMap_comp CE.ε (U.f 0) 0).symm.trans
      ((congrArg (fun g => HomologicalComplex.cyclesMap g 0) hU).trans
        (HomologicalComplex.cyclesMap_comp _ CE'.ε 0))
  have hIncl : totInclCyclesZero F CE.J ≫ totFU =
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map UZ0 ≫ totInclCyclesZero F CE'.J := by
    ext m
    let ιm : F.obj ((CE.J.X m).X 0) ⟶ ((mapBicomplex F CE.J).total (ComplexShape.up ℕ)).X m :=
      (mapBicomplex F CE.J).ιTotal (ComplexShape.up ℕ) m 0 m (Nat.add_zero m)
    let ιm' : F.obj ((CE'.J.X m).X 0) ⟶ ((mapBicomplex F CE'.J).total (ComplexShape.up ℕ)).X m :=
      (mapBicomplex F CE'.J).ιTotal (ComplexShape.up ℕ) m 0 m (Nat.add_zero m)
    have hι_nat : ιm ≫ totFU.f m = F.map ((U.f m).f 0) ≫ ιm' :=
      HomologicalComplex₂.ιTotal_map (K := mapBicomplex F CE.J) (L := mapBicomplex F CE'.J)
        FU (ComplexShape.up ℕ) m 0 m (Nat.add_zero m)
    change (F.map ((CE.J.X m).iCycles 0) ≫ ιm) ≫ totFU.f m =
      F.map (HomologicalComplex.cyclesMap (U.f m) 0) ≫ F.map ((CE'.J.X m).iCycles 0) ≫ ιm'
    rw [Category.assoc, hι_nat, ← Category.assoc, ← F.map_comp, ← Category.assoc, ← F.map_comp,
      HomologicalComplex.cyclesMap_i]
  have hKappa : leftEdgeKappa G F p I CE ≫ HomologicalComplex.homologyMap totFU p =
      (F.rightDerived p).map (G.map f) ≫ leftEdgeKappa G F p I' CE' := by
    let isoZ : (F.rightDerived p).obj _ ⟶
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (CE.cyclesRes 0).cocomplex).homology p :=
      ((CE.cyclesRes 0).isoRightDerivedObj F p).hom
    let isoZ' : (F.rightDerived p).obj _ ⟶
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (CE'.cyclesRes 0).cocomplex).homology p :=
      ((CE'.cyclesRes 0).isoRightDerivedObj F p).hom
    let isoDef : (F.rightDerived p).obj _ ⟶
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (bicomplexColCycles CE.J 0)).homology p :=
      ((ceCyclesResDef CE 0).isoRightDerivedObj F p).hom
    let isoDef' : (F.rightDerived p).obj _ ⟶
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (bicomplexColCycles CE'.J 0)).homology p :=
      ((ceCyclesResDef CE' 0).isoRightDerivedObj F p).hom
    have hK1 : isoZ ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (eqToIso (CE.cyclesRes_cocomplex 0)).hom) p = isoDef :=
      (isoRightDerivedObj_resOfIso F (CE.cyclesRes 0) (eqToIso (CE.cyclesRes_cocomplex 0)) p).symm
    have hK2 : isoZ' ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (eqToIso (CE'.cyclesRes_cocomplex 0)).hom) p = isoDef' :=
      (isoRightDerivedObj_resOfIso F (CE'.cyclesRes 0) (eqToIso (CE'.cyclesRes_cocomplex 0)) p).symm
    have hZ0nat : G.map f ≫ I'.toRightDerivedZero' G =
        I.toRightDerivedZero' G ≫
          HomologicalComplex.cyclesMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) 0 :=
      InjectiveResolution.toRightDerivedZero'_naturality f I I' φ hφ G
    have hRnat : (F.rightDerived p).map
          (HomologicalComplex.cyclesMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) 0) ≫
          isoDef' =
        isoDef ≫ HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map UZ0) p :=
      (ceCyclesResDef CE 0).isoRightDerivedObj_hom_naturality _ (ceCyclesResDef CE' 0)
        UZ0 hUZ0_comm F p
    change ((F.rightDerived p).map (I.toRightDerivedZero' G) ≫
        isoZ ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (eqToIso (CE.cyclesRes_cocomplex 0)).hom) p ≫
        HomologicalComplex.homologyMap (totInclCyclesZero F CE.J) p) ≫
        HomologicalComplex.homologyMap totFU p =
      (F.rightDerived p).map (G.map f) ≫
        (F.rightDerived p).map (I'.toRightDerivedZero' G) ≫
        isoZ' ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (eqToIso (CE'.cyclesRes_cocomplex 0)).hom) p ≫
        HomologicalComplex.homologyMap (totInclCyclesZero F CE'.J) p
    rw [← Category.assoc isoZ, hK1, ← Category.assoc isoZ', hK2]
    calc ((F.rightDerived p).map (I.toRightDerivedZero' G) ≫
            isoDef ≫ HomologicalComplex.homologyMap (totInclCyclesZero F CE.J) p) ≫
          HomologicalComplex.homologyMap totFU p
        = (F.rightDerived p).map (I.toRightDerivedZero' G) ≫
            isoDef ≫ HomologicalComplex.homologyMap (totInclCyclesZero F CE.J ≫ totFU) p := by
            rw [Category.assoc, Category.assoc, HomologicalComplex.homologyMap_comp]
      _ = (F.rightDerived p).map (I.toRightDerivedZero' G) ≫
            (isoDef ≫ HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map UZ0) p) ≫
            HomologicalComplex.homologyMap (totInclCyclesZero F CE'.J) p := by
            rw [hIncl, HomologicalComplex.homologyMap_comp, Category.assoc]
      _ = ((F.rightDerived p).map (I.toRightDerivedZero' G) ≫
            (F.rightDerived p).map (HomologicalComplex.cyclesMap
              ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) 0)) ≫
            isoDef' ≫ HomologicalComplex.homologyMap (totInclCyclesZero F CE'.J) p := by
            rw [← hRnat, Category.assoc, Category.assoc]
      _ = (F.rightDerived p).map (G.map f ≫ I'.toRightDerivedZero' G) ≫
            isoDef' ≫ HomologicalComplex.homologyMap (totInclCyclesZero F CE'.J) p := by
            rw [← Functor.map_comp, ← hZ0nat]
      _ = (F.rightDerived p).map (G.map f) ≫
            (F.rightDerived p).map (I'.toRightDerivedZero' G) ≫
            isoDef' ≫ HomologicalComplex.homologyMap (totInclCyclesZero F CE'.J) p := by
            rw [Functor.map_comp, Category.assoc]
  apply (cancel_mono (leftEdgePhi G F p I' CE')).1
  dsimp only [leftEdgeAt]
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, ← hPhi,
    Category.assoc (leftEdgeKappa _ _ _ _ _), ← Category.assoc (inv _), IsIso.inv_hom_id,
    Category.id_comp, hKappa]

omit [PreservesFiniteLimits G] in
lemma leftEdgeAt_eq_build (hAcyc : SendsInjectivesToAcyclics G F) (p : ℕ) {X : A}
    (I : InjectiveResolution X)
    (CE : CartanEilenbergResolution
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) :
    leftEdgeAt G F hAcyc p I (buildCartanEilenberg _) = leftEdgeAt G F hAcyc p I CE := by
  let lift := ceLift (𝟙 ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) CE
  have h := leftEdgeAt_comm_of_lift G F hAcyc p (𝟙 X) I I (buildCartanEilenberg _) CE
    (𝟙 I.cocomplex)
    (by change resIota I ≫ 𝟙 _ = 𝟙 X ≫ resIota I; rw [Category.comp_id, Category.id_comp])
    lift.1
    (by
      change ceEps _ ≫ lift.1.f 0 =
        (G.mapHomologicalComplex (ComplexShape.up ℕ)).map (𝟙 I.cocomplex) ≫ CE.ε
      rw [CategoryTheory.Functor.map_id]
      exact lift.2)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h.symm

omit [PreservesFiniteLimits G] in
lemma leftEdgeAt_naturality (hAcyc : SendsInjectivesToAcyclics G F) (p : ℕ)
    {X Y : A} (f : X ⟶ Y) (I : InjectiveResolution X) (I' : InjectiveResolution Y)
    (CE : CartanEilenbergResolution
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex))
    (CE' : CartanEilenbergResolution
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)) :
    (F.rightDerived p).map (G.map f) ≫ leftEdgeAt G F hAcyc p I' CE' =
      leftEdgeAt G F hAcyc p I CE ≫ ((G ⋙ F).rightDerived p).map f := by
  rw [← leftEdgeAt_eq_build G F hAcyc p I CE, ← leftEdgeAt_eq_build G F hAcyc p I' CE']
  let φ := InjectiveResolution.desc f I' I
  have hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ I'.ι.f 0 := InjectiveResolution.desc_commutes_zero f I' I
  let lift := ceLift ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)
    (buildCartanEilenberg ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex))
  exact leftEdgeAt_comm_of_lift G F hAcyc p f I I' _ _ φ hφ lift.1 lift.2

/-- The canonical left edge natural transformation `eL : R^p F ∘ G ⟶ R^p(F ∘ G)`. -/
noncomputable def leftEdgeNatTrans (hAcyc : SendsInjectivesToAcyclics G F) (p : ℕ) :
    G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p where
  app X := leftEdgeAt G F hAcyc p (injectiveResolution X) (buildCartanEilenberg _)
  naturality _ _ f := leftEdgeAt_naturality G F hAcyc p f _ _ _ _

lemma leftEdgeNatTrans_isLeftEdge (hAcyc : SendsInjectivesToAcyclics G F) (p : ℕ) :
    IsLeftEdge G F p (leftEdgeNatTrans G F hAcyc p) := by
  intro X I CE
  have h := leftEdgeAt_naturality G F hAcyc p (𝟙 X) (injectiveResolution X) I
    (buildCartanEilenberg _) CE
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  change leftEdgeAt G F hAcyc p (injectiveResolution X) (buildCartanEilenberg _) ≫
      leftEdgePhi G F p I CE = leftEdgeKappa G F p I CE
  rw [← h]
  have := isIso_leftEdgePhi G F hAcyc p I CE
  dsimp only [leftEdgeAt]
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

lemma existsUnique_leftEdge (hAcyc : SendsInjectivesToAcyclics G F) (p : ℕ) :
    ∃! (eL : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p), IsLeftEdge G F p eL := by
  refine ⟨leftEdgeNatTrans G F hAcyc p, leftEdgeNatTrans_isLeftEdge G F hAcyc p, ?_⟩
  intro eL heL
  ext X
  let I := injectiveResolution X
  let CE := buildCartanEilenberg ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
  have := isIso_leftEdgePhi G F hAcyc p I CE
  apply (cancel_mono (leftEdgePhi G F p I CE)).1
  exact (heL X I CE).trans (leftEdgeNatTrans_isLeftEdge G F hAcyc p X I CE).symm

end LeftEdge

/-! ## Section 7: Exact `G` Comparison, Dimension Shifting, and Two-Sided Inverse -/

section DescFromExact

variable {B : Type u} [Category.{v} B] [Abelian B]

/-- An exact augmented cochain complex `0 → M → K^0 → K^1 → K^2 → ...` in `B`. -/
structure ExactAug (M : B) where
  K : CochainComplex B ℕ
  η : M ⟶ K.X 0
  mono_η : Mono η
  η_comp_d : η ≫ K.d 0 1 = 0
  exact₀ : (ShortComplex.mk η (K.d 0 1) η_comp_d).Exact
  exact_succ : ∀ n : ℕ, (ShortComplex.mk (K.d n (n + 1)) (K.d (n + 1) (n + 2))
    (K.d_comp_d n (n + 1) (n + 2))).Exact

instance {M : B} (E : ExactAug M) : Mono E.η := E.mono_η

/-- Extend `f : M ⟶ N` from an exact augmented complex `E` to a degreewise-injective complex `T`. -/
noncomputable def descFromExact {M N : B} (E : ExactAug M) (T : CochainComplex B ℕ)
    (hT : ∀ n, Injective (T.X n)) (ηT : N ⟶ T.X 0) (hT0 : ηT ≫ T.d 0 1 = 0) (f : M ⟶ N) :
    E.K ⟶ T :=
  let f0 : E.K.X 0 ⟶ T.X 0 :=
    @Injective.factorThru _ _ _ _ _ (hT 0) (f ≫ ηT) E.η E.mono_η
  have hf0 : E.η ≫ f0 = f ≫ ηT :=
    @Injective.comp_factorThru _ _ _ _ _ (hT 0) (f ≫ ηT) E.η E.mono_η
  let f1 : E.K.X 1 ⟶ T.X 1 :=
    have : Injective (T.X 1) := hT 1
    E.exact₀.descToInjective (f0 ≫ T.d 0 1)
      (by rw [← Category.assoc, hf0, Category.assoc, hT0, comp_zero])
  have hf1 : E.K.d 0 1 ≫ f1 = f0 ≫ T.d 0 1 := by
    have : Injective (T.X 1) := hT 1
    exact E.exact₀.comp_descToInjective _ _
  CochainComplex.mkHom E.K T f0 f1 hf1.symm fun n ⟨g, g', w⟩ =>
    have : Injective (T.X (n + 2)) := hT (n + 2)
    let g'' : E.K.X (n + 2) ⟶ T.X (n + 2) :=
      (E.exact_succ n).descToInjective (g' ≫ T.d (n + 1) (n + 2))
        (by
          change E.K.d n (n + 1) ≫ g' ≫ T.d (n + 1) (n + 2) = 0
          rw [← Category.assoc, ← w, Category.assoc, T.d_comp_d, comp_zero])
    ⟨g'', ((E.exact_succ n).comp_descToInjective _ _).symm⟩

lemma descFromExact_f_zero {M N : B} (E : ExactAug M) (T : CochainComplex B ℕ)
    (hT : ∀ n, Injective (T.X n)) (ηT : N ⟶ T.X 0) (hT0 : ηT ≫ T.d 0 1 = 0) (f : M ⟶ N) :
    E.η ≫ (descFromExact E T hT ηT hT0 f).f 0 = f ≫ ηT := by
  dsimp only [descFromExact]
  rw [CochainComplex.mkHom_f_0]
  exact @Injective.comp_factorThru _ _ _ _ _ (hT 0) (f ≫ ηT) E.η E.mono_η

/-- Any cochain map from an exact augmented complex `E` to a degreewise-injective complex `T`
that vanishes after precomposing with `E.η` is null-homotopic. -/
noncomputable def descHomotopyZeroFromExact {M : B} (E : ExactAug M) (T : CochainComplex B ℕ)
    (hT : ∀ n, Injective (T.X n)) (u : E.K ⟶ T) (hu : E.η ≫ u.f 0 = 0) :
    Homotopy u 0 :=
  let h0 : E.K.X 1 ⟶ T.X 0 :=
    have : Injective (T.X 0) := hT 0
    E.exact₀.descToInjective (u.f 0) hu
  have hh0 : E.K.d 0 1 ≫ h0 = u.f 0 := by
    have : Injective (T.X 0) := hT 0
    exact E.exact₀.comp_descToInjective _ _
  let h1 : E.K.X 2 ⟶ T.X 1 :=
    have : Injective (T.X 1) := hT 1
    (E.exact_succ 0).descToInjective (u.f 1 - h0 ≫ T.d 0 1)
      (by
        change E.K.d 0 1 ≫ (u.f 1 - h0 ≫ T.d 0 1) = 0
        rw [Preadditive.comp_sub, ← Category.assoc, hh0, u.comm 0 1, sub_self])
  have hh1 : E.K.d 1 2 ≫ h1 = u.f 1 - h0 ≫ T.d 0 1 := by
    have : Injective (T.X 1) := hT 1
    exact (E.exact_succ 0).comp_descToInjective _ _
  Homotopy.mkCoinductive u h0 hh0.symm h1 (by rw [hh1]; abel) fun n ⟨g, g', w⟩ =>
    have : Injective (T.X (n + 2)) := hT (n + 2)
    let g'' : E.K.X (n + 3) ⟶ T.X (n + 2) :=
      (E.exact_succ (n + 1)).descToInjective (u.f (n + 2) - g' ≫ T.d (n + 1) (n + 2))
        (by
          change E.K.d (n + 1) (n + 2) ≫ (u.f (n + 2) - g' ≫ T.d (n + 1) (n + 2)) = 0
          rw [Preadditive.comp_sub, ← u.comm (n + 1) (n + 2), w, Preadditive.add_comp,
            Category.assoc, Category.assoc, T.d_comp_d, comp_zero, zero_add, sub_self])
    ⟨g'', by
      have hg'' : E.K.d (n + 2) (n + 3) ≫ g'' = u.f (n + 2) - g' ≫ T.d (n + 1) (n + 2) :=
        (E.exact_succ (n + 1)).comp_descToInjective _ _
      rw [hg'']
      abel⟩

/-- Two cochain maps from an exact augmented complex `E` to a degreewise-injective complex `T`
that agree on `E.η` are homotopic. -/
noncomputable def descHomotopyFromExact {M : B} (E : ExactAug M) (T : CochainComplex B ℕ)
    (hT : ∀ n, Injective (T.X n)) (u v : E.K ⟶ T) (huv : E.η ≫ u.f 0 = E.η ≫ v.f 0) :
    Homotopy u v :=
  Homotopy.equivSubZero.invFun
    (descHomotopyZeroFromExact E T hT (u - v)
      (by rw [HomologicalComplex.sub_f_apply, Preadditive.comp_sub, huv, sub_self]))

/-- Applying an exact functor `G` to an injective resolution `I` yields an exact augmented
complex of `G.obj X`. -/
noncomputable abbrev exactAugOfMapExact {A : Type u} [Category.{v} A] [Abelian A]
    (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {X : A} (I : InjectiveResolution X) : ExactAug (G.obj X) where
  K := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  η := G.map (resIota I)
  mono_η :=
    have hK : IsLimit (KernelFork.ofι (G.map (resIota I))
        (by rw [← G.map_comp, resIota_comp_d, G.map_zero])) :=
      KernelFork.mapIsLimit _ I.exact₀.fIsKernel G
    mono_of_isLimit_fork hK
  η_comp_d := by
    change G.map (resIota I) ≫ G.map (I.cocomplex.d 0 1) = 0
    rw [← G.map_comp, resIota_comp_d, G.map_zero]
  exact₀ := I.exact₀.map G
  exact_succ n := (I.exact_succ n).map G

end DescFromExact

section TotalPreservation

variable {B C : Type u} [Category.{v} B] [Category.{v} C] [Abelian B] [Abelian C]

/-- Projection from `(J.total (up ℕ)).X n` onto the `(k, n - k)`-summand. -/
noncomputable def πTotal (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    (n : ℕ) (k : Fin (n + 1)) : (J.total (ComplexShape.up ℕ)).X n ⟶ (J.X k.1).X (n - k.1) :=
  J.totalDesc fun p q hpq =>
    if h : p = k.1 then
      eqToHom (show (J.X p).X q = (J.X k.1).X (n - k.1) by
        have hpq' : p + q = n := hpq
        have hq : q = n - k.1 := by omega
        rw [h, hq])
    else 0

lemma ιTotal_comp_πTotal_same
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    (n : ℕ) (k : Fin (n + 1)) (h : (ComplexShape.up ℕ).π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (k.1, n - k.1) = n) :
    J.ιTotal (ComplexShape.up ℕ) k.1 (n - k.1) n h ≫ πTotal J n k = 𝟙 ((J.X k.1).X (n - k.1)) := by
  dsimp only [πTotal]
  rw [HomologicalComplex₂.ι_totalDesc, dif_pos rfl, eqToHom_refl]

lemma ιTotal_comp_πTotal_ne
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    (n p q : ℕ) (hpq : (ComplexShape.up ℕ).π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p, q) = n)
    (k : Fin (n + 1)) (hne : p ≠ k.1) :
    J.ιTotal (ComplexShape.up ℕ) p q n hpq ≫ πTotal J n k = 0 := by
  dsimp only [πTotal]
  rw [HomologicalComplex₂.ι_totalDesc, dif_neg hne]

lemma sum_πTotal_comp_ιTotal
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (n : ℕ) :
    ∑ k : Fin (n + 1), πTotal J n k ≫
      J.ιTotal (ComplexShape.up ℕ) k.1 (n - k.1) n (by change k.1 + (n - k.1) = n; omega) =
      𝟙 ((J.total (ComplexShape.up ℕ)).X n) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  have hpq' : p + q = n := hpq
  rw [Category.comp_id, Preadditive.comp_sum]
  let kp : Fin (n + 1) := ⟨p, by omega⟩
  rw [Finset.sum_eq_single kp]
  · rw [← Category.assoc]
    have hq : n - p = q := by omega
    have h1 : J.ιTotal (ComplexShape.up ℕ) p q n hpq ≫ πTotal J n kp =
        eqToHom (show (J.X p).X q = (J.X p).X (n - p) by rw [hq]) := by
      dsimp only [πTotal, kp]
      rw [HomologicalComplex₂.ι_totalDesc, dif_pos rfl]
    rw [h1]
    have hι : ∀ (r : ℕ) (hr : q = r) (hrn : p + r = n),
        eqToHom (show (J.X p).X q = (J.X p).X r by rw [hr]) ≫
          J.ιTotal (ComplexShape.up ℕ) p r n hrn =
          J.ιTotal (ComplexShape.up ℕ) p q n hpq := by
      intro r hr hrn; subst hr; simp
    exact hι (n - p) hq.symm (by omega)
  · intro k _ hkne
    rw [← Category.assoc, ιTotal_comp_πTotal_ne J n p q hpq k (fun h => hkne (Fin.ext h.symm)),
      zero_comp]
  · intro h; exact absurd (Finset.mem_univ kp) h

/-- Every degree of the total complex of a first-quadrant bicomplex of injectives is injective. -/
lemma injective_total_X
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    (hJ : ∀ p q, Injective ((J.X p).X q)) (n : ℕ) :
    Injective ((J.total (ComplexShape.up ℕ)).X n) where
  factors {U V} g f hf := by
    let lift : V ⟶ (J.total (ComplexShape.up ℕ)).X n :=
      ∑ k : Fin (n + 1),
        @Injective.factorThru _ _ _ _ _ (hJ k.1 (n - k.1)) (g ≫ πTotal J n k) f hf ≫
        J.ιTotal (ComplexShape.up ℕ) k.1 (n - k.1) n (by change k.1 + (n - k.1) = n; omega)
    refine ⟨lift, ?_⟩
    dsimp only [lift]
    rw [Preadditive.comp_sum]
    have hterm : ∀ k : Fin (n + 1),
        f ≫ (@Injective.factorThru _ _ _ _ _ (hJ k.1 (n - k.1)) (g ≫ πTotal J n k) f hf ≫
          J.ιTotal (ComplexShape.up ℕ) k.1 (n - k.1) n (by change k.1 + (n - k.1) = n; omega)) =
        g ≫ (πTotal J n k ≫
          J.ιTotal (ComplexShape.up ℕ) k.1 (n - k.1) n (by change k.1 + (n - k.1) = n; omega)) := by
      intro k
      rw [← Category.assoc, @Injective.comp_factorThru _ _ _ _ _ (hJ k.1 (n - k.1)), Category.assoc]
    simp_rw [hterm]
    rw [← Preadditive.comp_sum, sum_πTotal_comp_ιTotal, Category.comp_id]

/-- Helper typing `F.map (J.ιTotal ...)` explicitly as a morphism out of
`((mapBicomplex F J).X p).X q` into
`((F.mapHomologicalComplex (up ℕ)).obj (J.total (up ℕ))).X n`. -/
noncomputable def mapιTotal (F : B ⥤ C) [F.Additive]
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    (p q n : ℕ) (hpq : (ComplexShape.up ℕ).π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p, q) = n) :
    ((mapBicomplex F J).X p).X q ⟶
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (J.total (ComplexShape.up ℕ))).X n :=
  F.map (J.ιTotal (ComplexShape.up ℕ) p q n hpq)

/-- Helper typing `totInclCyclesZero (𝟭 B) J` cleanly as
`bicomplexColCycles J 0 ⟶ J.total (up ℕ)`. -/
noncomputable def totInclCyclesZeroId
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    bicomplexColCycles J 0 ⟶ J.total (ComplexShape.up ℕ) :=
  totInclCyclesZero (𝟭 B) J

/-- The canonical comparison cochain map `Tot(F(J)) ⟶ F(Tot(J))` for an additive functor `F`. -/
noncomputable def mapTotalInv (F : B ⥤ C) [F.Additive]
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    (mapBicomplex F J).total (ComplexShape.up ℕ) ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (J.total (ComplexShape.up ℕ)) where
  f n := (mapBicomplex F J).totalDesc fun p q hpq => mapιTotal F J p q n hpq
  comm' n m hnm := by
    change n + 1 = m at hnm
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    have hpq' : p + q = n := hpq
    rw [← Category.assoc, ← Category.assoc, HomologicalComplex₂.ι_totalDesc]
    have hD_FJ : (mapBicomplex F J).ιTotal (ComplexShape.up ℕ) p q n hpq ≫
        ((mapBicomplex F J).total (ComplexShape.up ℕ)).d n m =
        (mapBicomplex F J).d₁ (ComplexShape.up ℕ) p q m +
          (mapBicomplex F J).d₂ (ComplexShape.up ℕ) p q m := by
      rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
        HomologicalComplex₂.ι_D₂]
    have hD_J : J.ιTotal (ComplexShape.up ℕ) p q n hpq ≫ (J.total (ComplexShape.up ℕ)).d n m =
        J.d₁ (ComplexShape.up ℕ) p q m + J.d₂ (ComplexShape.up ℕ) p q m := by
      rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
        HomologicalComplex₂.ι_D₂]
    rw [hD_FJ, Preadditive.add_comp]
    let md1 : ((mapBicomplex F J).X p).X q ⟶
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (J.total (ComplexShape.up ℕ))).X m :=
      F.map (J.d₁ (ComplexShape.up ℕ) p q m)
    let md2 : ((mapBicomplex F J).X p).X q ⟶
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (J.total (ComplexShape.up ℕ))).X m :=
      F.map (J.d₂ (ComplexShape.up ℕ) p q m)
    have hLHS : mapιTotal F J p q n hpq ≫
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (J.total (ComplexShape.up ℕ))).d n m =
        md1 + md2 := by
      change F.map (J.ιTotal (ComplexShape.up ℕ) p q n hpq) ≫
          F.map ((J.total (ComplexShape.up ℕ)).d n m) =
        F.map (J.d₁ (ComplexShape.up ℕ) p q m) + F.map (J.d₂ (ComplexShape.up ℕ) p q m)
      rw [← F.map_comp, hD_J, F.map_add]
    rw [hLHS]
    have h1 : md1 = (mapBicomplex F J).d₁ (ComplexShape.up ℕ) p q m ≫
          (mapBicomplex F J).totalDesc fun p' q' hpq' => mapιTotal F J p' q' m hpq' := by
      have hm1 : (ComplexShape.up ℕ).π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p + 1, q) = m := by
        change (p + 1) + q = m; omega
      rw [(mapBicomplex F J).d₁_eq (ComplexShape.up ℕ) (rfl : p + 1 = p + 1) q m hm1,
        Linear.units_smul_comp, Category.assoc, HomologicalComplex₂.ι_totalDesc]
      change F.map (J.d₁ (ComplexShape.up ℕ) p q m) = _
      rw [J.d₁_eq (ComplexShape.up ℕ) (rfl : p + 1 = p + 1) q m hm1,
        Units.smul_def, Units.smul_def, Functor.map_zsmul, F.map_comp]
      rfl
    have h2 : md2 = (mapBicomplex F J).d₂ (ComplexShape.up ℕ) p q m ≫
          (mapBicomplex F J).totalDesc fun p' q' hpq' => mapιTotal F J p' q' m hpq' := by
      have hm2 : (ComplexShape.up ℕ).π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p, q + 1) = m := by
        change p + (q + 1) = m; omega
      rw [(mapBicomplex F J).d₂_eq (ComplexShape.up ℕ) p (rfl : q + 1 = q + 1) m hm2,
        Linear.units_smul_comp, Category.assoc, HomologicalComplex₂.ι_totalDesc]
      change F.map (J.d₂ (ComplexShape.up ℕ) p q m) = _
      rw [J.d₂_eq (ComplexShape.up ℕ) p (rfl : q + 1 = q + 1) m hm2,
        Units.smul_def, Units.smul_def, Functor.map_zsmul, F.map_comp]
      rfl
    rw [h1, h2]

/-- Any additive functor `F : B ⥤ C` commutes with taking the total complex of a first-quadrant
bicomplex: `F(Tot(J)) ≅ Tot(F(J))`. -/
noncomputable def mapTotalIso (F : B ⥤ C) [F.Additive]
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (J.total (ComplexShape.up ℕ)) ≅
      (mapBicomplex F J).total (ComplexShape.up ℕ) :=
  (HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      let fπ : ∀ k : Fin (n + 1),
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (J.total (ComplexShape.up ℕ))).X n ⟶
            ((mapBicomplex F J).X k.1).X (n - k.1) :=
        fun k => F.map (πTotal J n k)
      let inv_n :
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (J.total (ComplexShape.up ℕ))).X n ⟶
            ((mapBicomplex F J).total (ComplexShape.up ℕ)).X n :=
        ∑ k : Fin (n + 1), fπ k ≫
          (mapBicomplex F J).ιTotal (ComplexShape.up ℕ) k.1 (n - k.1) n
            (by change k.1 + (n - k.1) = n; omega)
      { hom := (mapTotalInv F J).f n
        inv := inv_n
        hom_inv_id := by
          apply HomologicalComplex₂.total.hom_ext
          intro p q hpq
          have hpq' : p + q = n := hpq
          rw [Category.comp_id, ← Category.assoc]
          dsimp only [mapTotalInv, inv_n]
          rw [HomologicalComplex₂.ι_totalDesc, Preadditive.comp_sum]
          let kp : Fin (n + 1) := ⟨p, by omega⟩
          rw [Finset.sum_eq_single kp]
          · rw [← Category.assoc]
            have hq : n - p = q := by omega
            let eqm : ∀ (r : ℕ), q = r →
                (((mapBicomplex F J).X p).X q ⟶ ((mapBicomplex F J).X p).X r) :=
              fun r hr => F.map (eqToHom (show (J.X p).X q = (J.X p).X r by rw [hr]))
            have h1 : mapιTotal F J p q n hpq ≫ fπ kp = eqm (n - p) hq.symm := by
              change F.map (J.ιTotal (ComplexShape.up ℕ) p q n hpq) ≫ F.map (πTotal J n kp) = _
              rw [← F.map_comp]
              dsimp only [πTotal, kp, eqm]
              rw [HomologicalComplex₂.ι_totalDesc, dif_pos rfl]
            rw [h1]
            have hι : ∀ (r : ℕ) (hr : q = r) (hrn : p + r = n),
                eqm r hr ≫ (mapBicomplex F J).ιTotal (ComplexShape.up ℕ) p r n hrn =
                  (mapBicomplex F J).ιTotal (ComplexShape.up ℕ) p q n hpq := by
              intro r hr hrn
              subst hr
              have heq : eqm q rfl = 𝟙 (((mapBicomplex F J).X p).X q) := by
                change F.map (eqToHom rfl) = 𝟙 _
                rw [eqToHom_refl, F.map_id]
              rw [heq, Category.id_comp]
            exact hι (n - p) hq.symm (by omega)
          · intro k _ hkne
            have h0 : mapιTotal F J p q n hpq ≫ fπ k = 0 := by
              change F.map (J.ιTotal (ComplexShape.up ℕ) p q n hpq) ≫ F.map (πTotal J n k) = 0
              rw [← F.map_comp,
                ιTotal_comp_πTotal_ne J n p q hpq k (fun h => hkne (Fin.ext h.symm)),
                F.map_zero]
            rw [← Category.assoc, h0, zero_comp]
          · intro h; exact absurd (Finset.mem_univ kp) h
        inv_hom_id := by
          dsimp only [inv_n, mapTotalInv]
          rw [Preadditive.sum_comp]
          let t : Fin (n + 1) →
              (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
                (J.total (ComplexShape.up ℕ))).X n ⟶
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
                (J.total (ComplexShape.up ℕ))).X n) :=
            fun k => F.map (πTotal J n k ≫
              J.ιTotal (ComplexShape.up ℕ) k.1 (n - k.1) n (by change k.1 + (n - k.1) = n; omega))
          have hterm : ∀ k : Fin (n + 1),
              (fπ k ≫ (mapBicomplex F J).ιTotal (ComplexShape.up ℕ) k.1 (n - k.1) n
                  (by change k.1 + (n - k.1) = n; omega)) ≫
                ((mapBicomplex F J).totalDesc fun p q hpq => mapιTotal F J p q n hpq) = t k := by
            intro k
            rw [Category.assoc, HomologicalComplex₂.ι_totalDesc]
            exact (F.map_comp _ _).symm
          simp_rw [hterm]
          change ∑ k : Fin (n + 1), F.map (πTotal J n k ≫
              J.ιTotal (ComplexShape.up ℕ) k.1 (n - k.1) n
                (by change k.1 + (n - k.1) = n; omega)) =
            𝟙 (F.obj ((J.total (ComplexShape.up ℕ)).X n))
          rw [← Functor.map_sum, sum_πTotal_comp_ιTotal, F.map_id] })
    (fun n m _ => (mapTotalInv F J).comm n m)).symm

lemma mapTotalIso_inv_eq (F : B ⥤ C) [F.Additive]
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    (mapTotalIso F J).inv = mapTotalInv F J := by
  ext n; rfl

lemma map_totAug_comp_mapTotalIso (F : B ⥤ C) [F.Additive]
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    {L : CochainComplex B ℕ} (α : L ⟶ J.X 0) (hα : α ≫ J.d 0 1 = 0)
    (hFα : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map α :
        (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L ⟶ (mapBicomplex F J).X 0) ≫
        (mapBicomplex F J).d 0 1 = 0) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (totAug α hα) ≫ (mapTotalIso F J).hom =
      totAug (M := mapBicomplex F J) ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map α) hFα := by
  apply (cancel_mono (mapTotalIso F J).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, mapTotalIso_inv_eq]
  ext n
  let Fα : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L ⟶ (mapBicomplex F J).X 0 :=
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).map α
  change ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (totAug α hα)).f n =
    (Fα.f n ≫ (mapBicomplex F J).ιTotal (ComplexShape.up ℕ) 0 n n (Nat.zero_add n)) ≫
      (mapTotalInv F J).f n
  dsimp only [mapTotalInv]
  rw [Category.assoc, HomologicalComplex₂.ι_totalDesc]
  change F.map (α.f n ≫ J.ιTotal (ComplexShape.up ℕ) 0 n n (Nat.zero_add n)) =
    F.map (α.f n) ≫ F.map (J.ιTotal (ComplexShape.up ℕ) 0 n n (Nat.zero_add n))
  exact F.map_comp _ _

lemma map_totInclCyclesZero_comp_mapTotalIso (F : B ⥤ C) [F.Additive]
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (totInclCyclesZeroId J) ≫
      (mapTotalIso F J).hom = totInclCyclesZero F J := by
  apply (cancel_mono (mapTotalIso F J).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, mapTotalIso_inv_eq]
  ext m
  let fi : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (bicomplexColCycles J 0)).X m ⟶
      ((mapBicomplex F J).X m).X 0 := F.map ((J.X m).iCycles 0)
  change ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (totInclCyclesZeroId J)).f m =
    (fi ≫ (mapBicomplex F J).ιTotal (ComplexShape.up ℕ) m 0 m (Nat.add_zero m)) ≫
      (mapTotalInv F J).f m
  dsimp only [mapTotalInv]
  rw [Category.assoc, HomologicalComplex₂.ι_totalDesc]
  change F.map ((J.X m).iCycles 0 ≫ J.ιTotal (ComplexShape.up ℕ) m 0 m (Nat.add_zero m)) =
    F.map ((J.X m).iCycles 0) ≫ F.map (J.ιTotal (ComplexShape.up ℕ) m 0 m (Nat.add_zero m))
  exact F.map_comp _ _

end TotalPreservation

section ConeConstruction

variable {B : Type u} [Category.{v} B] [Abelian B]

/-- Sign-negated degree-1 shift of a cochain complex `K`: `(shiftNeg K)^n = K^(n+1)` with
`d = -K.d (n+1) (m+1)`. -/
noncomputable abbrev shiftNeg (K : CochainComplex B ℕ) : CochainComplex B ℕ where
  X n := K.X (n + 1)
  d n m := -K.d (n + 1) (m + 1)
  shape n m h := by
    have h' : ¬((ComplexShape.up ℕ).Rel (n + 1) (m + 1)) := by
      change ¬(n + 1 = m) at h
      change ¬(n + 1 + 1 = m + 1)
      omega
    rw [K.shape (n + 1) (m + 1) h', neg_zero]
  d_comp_d' n m r _ _ := by rw [neg_comp, comp_neg, neg_neg, K.d_comp_d]

/-- The exact augmented complex of `cokernel E.η` formed by `shiftNeg E.K` and
`-cokernel.desc E.η (E.K.d 0 1) E.η_comp_d`. -/
noncomputable abbrev shiftExactAug {M : B} (E : ExactAug M) : ExactAug (cokernel E.η) :=
  let η' : cokernel E.η ⟶ E.K.X 1 := cokernel.desc E.η (E.K.d 0 1) E.η_comp_d
  have hπη' : cokernel.π E.η ≫ η' = E.K.d 0 1 := cokernel.π_desc _ _ _
  have hmono' : Mono η' := by
    let S := ShortComplex.mk E.η (E.K.d 0 1) E.η_comp_d
    have hM : Mono S.fromOpcycles := E.exact₀.mono_fromOpcycles
    let e : cokernel E.η ≅ S.opcycles :=
      IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel E.η) S.opcyclesIsCokernel
    have he : cokernel.π E.η ≫ e.hom = S.pOpcycles :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel E.η) S.opcyclesIsCokernel
        WalkingParallelPair.one
    have hfac : e.hom ≫ S.fromOpcycles = η' := by
      apply (cancel_epi (cokernel.π E.η)).1
      rw [← Category.assoc, he, S.p_fromOpcycles, hπη']
    rw [← hfac]
    have : Mono e.hom := IsIso.mono_of_iso e.hom
    exact mono_comp e.hom S.fromOpcycles
  have hmono_neg : Mono (-η') :=
    ⟨fun {Z} f g h => (cancel_mono η').1 (by simpa only [comp_neg, neg_inj] using h)⟩
  have h0 : (-η') ≫ (shiftNeg E.K).d 0 1 = 0 := by
    change (-η') ≫ (-E.K.d 1 2) = 0
    rw [neg_comp, comp_neg, neg_neg]
    apply (cancel_epi (cokernel.π E.η)).1
    rw [comp_zero, ← Category.assoc, hπη', E.K.d_comp_d]
  have hex0 : (ShortComplex.mk (-η') ((shiftNeg E.K).d 0 1) h0).Exact := by
    let φ : ShortComplex.mk (E.K.d 0 1) (E.K.d 1 2) (E.K.d_comp_d 0 1 2) ⟶
        ShortComplex.mk (-η') ((shiftNeg E.K).d 0 1) h0 :=
      { τ₁ := -cokernel.π E.η
        τ₂ := 𝟙 (E.K.X 1)
        τ₃ := -𝟙 (E.K.X 2)
        comm₁₂ := by
          change (-cokernel.π E.η) ≫ (-η') = E.K.d 0 1 ≫ 𝟙 _
          rw [neg_comp, comp_neg, neg_neg, hπη', Category.comp_id]
        comm₂₃ := by
          change 𝟙 _ ≫ (-E.K.d 1 2) = E.K.d 1 2 ≫ (-𝟙 _)
          rw [Category.id_comp, comp_neg, Category.comp_id] }
    have hEpi1 : Epi φ.τ₁ :=
      ⟨fun {Z} f g h => (cancel_epi (cokernel.π E.η)).1
        (by simpa only [φ, neg_comp, neg_inj] using h)⟩
    have hIso2 : IsIso φ.τ₂ := inferInstance
    have hMono3 : Mono φ.τ₃ :=
      ⟨fun {Z} f g h => by simpa only [φ, comp_neg, Category.comp_id, neg_inj] using h⟩
    exact (@ShortComplex.exact_iff_of_epi_of_isIso_of_mono _ _ _ _ _ φ hEpi1 hIso2 hMono3).1
      (E.exact_succ 0)
  have hex_succ : ∀ n : ℕ, (ShortComplex.mk ((shiftNeg E.K).d n (n + 1))
      ((shiftNeg E.K).d (n + 1) (n + 2)) ((shiftNeg E.K).d_comp_d n (n + 1) (n + 2))).Exact := by
    intro n
    let φ : ShortComplex.mk (E.K.d (n + 1) (n + 2)) (E.K.d (n + 2) (n + 3))
          (E.K.d_comp_d (n + 1) (n + 2) (n + 3)) ⟶
        ShortComplex.mk ((shiftNeg E.K).d n (n + 1)) ((shiftNeg E.K).d (n + 1) (n + 2))
          ((shiftNeg E.K).d_comp_d n (n + 1) (n + 2)) :=
      { τ₁ := 𝟙 (E.K.X (n + 1))
        τ₂ := -𝟙 (E.K.X (n + 2))
        τ₃ := 𝟙 (E.K.X (n + 3))
        comm₁₂ := by
          change 𝟙 _ ≫ (-E.K.d (n + 1) (n + 2)) = E.K.d (n + 1) (n + 2) ≫ (-𝟙 _)
          rw [Category.id_comp, comp_neg, Category.comp_id]
        comm₂₃ := by
          change (-𝟙 _) ≫ (-E.K.d (n + 2) (n + 3)) = E.K.d (n + 2) (n + 3) ≫ 𝟙 _
          rw [neg_comp, comp_neg, neg_neg, Category.id_comp, Category.comp_id] }
    have hEpi1 : Epi φ.τ₁ := inferInstance
    have hIso2 : IsIso φ.τ₂ :=
      ⟨⟨-𝟙 (E.K.X (n + 2)), by simp [φ], by simp [φ]⟩⟩
    have hMono3 : Mono φ.τ₃ := inferInstance
    exact (@ShortComplex.exact_iff_of_epi_of_isIso_of_mono _ _ _ _ _ φ hEpi1 hIso2 hMono3).1
      (E.exact_succ (n + 1))
  { K := shiftNeg E.K
    η := -η'
    mono_η := hmono_neg
    η_comp_d := h0
    exact₀ := hex0
    exact_succ := hex_succ }

/-- Differential on the mapping cone complex `coneComplex K` with degree `n` object
`K.X n ⊞ K.X (n + 1)`. -/
noncomputable def coneD (K : CochainComplex B ℕ) (n : ℕ) :
    K.X n ⊞ K.X (n + 1) ⟶ K.X (n + 1) ⊞ K.X (n + 2) :=
  biprod.desc (K.d n (n + 1) ≫ biprod.inl) (biprod.inl - K.d (n + 1) (n + 2) ≫ biprod.inr)

lemma coneD_comp_coneD (K : CochainComplex B ℕ) (n : ℕ) :
    coneD K n ≫ coneD K (n + 1) = 0 := by
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp [coneD, Category.assoc]
    · simp [coneD, Category.assoc]
  · apply biprod.hom_ext
    · simp [coneD, Category.assoc]
    · simp [coneD, Category.assoc]

/-- The contractible mapping-cone cochain complex sitting in
`0 → K → coneComplex K → shiftNeg K → 0`, homotopy equivalent to `single₀ (K.X 0)`. -/
noncomputable abbrev coneComplex (K : CochainComplex B ℕ) : CochainComplex B ℕ where
  X n := K.X n ⊞ K.X (n + 1)
  d n m := if h : n + 1 = m then coneD K n ≫ eqToHom (by subst h; rfl) else 0
  shape n m h := dif_neg h
  d_comp_d' n m r h1 h2 := by
    change n + 1 = m at h1
    change m + 1 = r at h2
    subst h1; subst h2
    rw [dif_pos rfl, dif_pos rfl, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id,
      coneD_comp_coneD]

lemma coneComplex_d (K : CochainComplex B ℕ) (n : ℕ) :
    (coneComplex K).d n (n + 1) = coneD K n := by
  dsimp only [coneComplex]
  rw [dif_pos rfl, eqToHom_refl, Category.comp_id]

/-- Inclusion `K ⟶ coneComplex K`. -/
noncomputable def coneInl (K : CochainComplex B ℕ) : K ⟶ coneComplex K where
  f _ := biprod.inl
  comm' i j hij := by
    subst hij
    rw [coneComplex_d]
    simp [coneD]

/-- Projection `coneComplex K ⟶ shiftNeg K`. -/
noncomputable def coneSnd (K : CochainComplex B ℕ) : coneComplex K ⟶ shiftNeg K where
  f _ := biprod.snd
  comm' i j hij := by
    subst hij
    rw [coneComplex_d]
    change biprod.snd ≫ (-K.d (i + 1) (i + 2)) = coneD K i ≫ biprod.snd
    apply biprod.hom_ext' <;> simp [coneD]

lemma coneInl_comp_coneSnd (K : CochainComplex B ℕ) : coneInl K ≫ coneSnd K = 0 := by
  ext n; exact biprod.inl_snd

/-- Homotopy equivalence `(single₀ B).obj (K.X 0) ≃ coneComplex K`. -/
noncomputable def coneHomotopyEquiv (K : CochainComplex B ℕ) :
    HomotopyEquiv ((CochainComplex.single₀ B).obj (K.X 0)) (coneComplex K) :=
  let ι0 : K.X 0 ⟶ (coneComplex K).X 0 := biprod.lift (𝟙 (K.X 0)) (-K.d 0 1)
  have hι0 : ι0 ≫ (coneComplex K).d 0 1 = 0 := by
    rw [coneComplex_d]
    apply biprod.hom_ext
    · simp [ι0, coneD]
    · simp [ι0, coneD]
  let hom_map : (CochainComplex.single₀ B).obj (K.X 0) ⟶ coneComplex K :=
    (CochainComplex.fromSingle₀Equiv (coneComplex K) (K.X 0)).symm ⟨ι0, hι0⟩
  let inv_map : coneComplex K ⟶ (CochainComplex.single₀ B).obj (K.X 0) :=
    { f := fun n =>
        if h : n = 0 then
          eqToHom (by rw [h]) ≫ (biprod.fst : K.X 0 ⊞ K.X 1 ⟶ K.X 0) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X 0)).inv ≫
            eqToHom (by rw [h])
        else 0
      comm' := fun n m hnm => by
        change n + 1 = m at hnm
        have hm : m ≠ 0 := by omega
        rw [dif_neg hm, comp_zero]
        exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 (K.X 0) m hm).eq_of_tgt
          _ _ }
  have hhi : hom_map ≫ inv_map = 𝟙 ((CochainComplex.single₀ B).obj (K.X 0)) := by
    ext
    dsimp only [inv_map, HomologicalComplex.comp_f, HomologicalComplex.id_f]
    rw [dif_pos rfl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    have h0 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X 0)).inv ≫
        hom_map.f 0 = ι0 :=
      (Category.id_comp _).trans (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _)
    apply (cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X 0)).hom).1
    rw [Category.id_comp, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_epi (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X 0)).inv).1
    rw [← Category.assoc, h0, Iso.inv_hom_id]
    exact biprod.lift_fst _ _
  let s_hom : ∀ i j : ℕ, (coneComplex K).X i ⟶ (coneComplex K).X j := fun i j =>
    if h : j + 1 = i then
      eqToHom (congrArg (coneComplex K).X h.symm) ≫
        (biprod.fst ≫ biprod.inr : (coneComplex K).X (j + 1) ⟶ (coneComplex K).X j)
    else 0
  have hih : Homotopy (𝟙 (coneComplex K)) (inv_map ≫ hom_map) :=
    { hom := s_hom
      zero := fun i j h => dif_neg (by
        intro hj; exact h (by change j + 1 = i; exact hj))
      comm := fun i => by
        rw [Homotopy.dNext_cochainComplex, HomologicalComplex.id_f, HomologicalComplex.comp_f]
        have hdN : (coneComplex K).d i (i + 1) ≫ s_hom (i + 1) i =
            coneD K i ≫ (biprod.fst ≫ biprod.inr :
              (coneComplex K).X (i + 1) ⟶ (coneComplex K).X i) := by
          rw [coneComplex_d]
          dsimp only [s_hom]
          rw [dif_pos rfl, eqToHom_refl, Category.id_comp]
        rw [hdN]
        cases i with
        | zero =>
          rw [Homotopy.prevD_zero_cochainComplex, add_zero]
          dsimp only [inv_map]
          rw [dif_pos rfl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
          have h0 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (K.X 0)).inv ≫
              hom_map.f 0 = ι0 :=
            (Category.id_comp _).trans (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _)
          rw [Category.assoc, h0]
          apply biprod.hom_ext'
          · apply biprod.hom_ext <;> simp [coneD, ι0]
          · apply biprod.hom_ext <;> simp [coneD, ι0]
        | succ m =>
          rw [Homotopy.prevD_succ_cochainComplex]
          have hinv : inv_map.f (m + 1) = 0 := by
            dsimp only [inv_map]; exact dif_neg (Nat.succ_ne_zero m)
          rw [hinv, zero_comp, add_zero, coneComplex_d]
          dsimp only [s_hom]
          rw [dif_pos rfl, eqToHom_refl, Category.id_comp]
          apply biprod.hom_ext'
          · apply biprod.hom_ext <;> simp [coneD]
          · apply biprod.hom_ext <;> simp [coneD] }
  { hom := hom_map
    inv := inv_map
    homotopyHomInvId := Homotopy.ofEq hhi
    homotopyInvHomId := hih.symm }

/-- Degree-0 off-diagonal morphism `θ 0 : E.K.X 1 ⟶ L.cocomplex.X 0` for the cone lift. -/
noncomputable def coneLiftTheta0 {M : B} (E : ExactAug M)
    (hS : (ShortComplex.mk E.η (cokernel.π E.η) (cokernel.condition E.η)).ShortExact)
    (L : InjectiveResolution M)
    (ψ : E.K ⟶ L.cocomplex) (hψ : E.η ≫ ψ.f 0 = resIota L) :
    E.K.X 1 ⟶ L.cocomplex.X 0 :=
  E.exact₀.descToInjective (ψ.f 0 - horseshoeAlpha hS L)
    (by
      change E.η ≫ (ψ.f 0 - horseshoeAlpha hS L) = 0
      rw [Preadditive.comp_sub, hψ]
      have hα : E.η ≫ horseshoeAlpha hS L = resIota L := horseshoeAlpha_comm hS L
      rw [hα, sub_self])

lemma coneLiftTheta0_comm {M : B} (E : ExactAug M)
    (hS : (ShortComplex.mk E.η (cokernel.π E.η) (cokernel.condition E.η)).ShortExact)
    (L : InjectiveResolution M)
    (ψ : E.K ⟶ L.cocomplex) (hψ : E.η ≫ ψ.f 0 = resIota L) :
    E.K.d 0 1 ≫ coneLiftTheta0 E hS L ψ hψ = ψ.f 0 - horseshoeAlpha hS L :=
  E.exact₀.comp_descToInjective _ _

/-- Degree-1 off-diagonal morphism `θ 1 : E.K.X 2 ⟶ L.cocomplex.X 1` for the cone lift. -/
noncomputable def coneLiftTheta1 {M : B} (E : ExactAug M)
    (hS : (ShortComplex.mk E.η (cokernel.π E.η) (cokernel.condition E.η)).ShortExact)
    (L : InjectiveResolution M) (IQ : InjectiveResolution (cokernel E.η))
    (ψ : E.K ⟶ L.cocomplex) (hψ : E.η ≫ ψ.f 0 = resIota L)
    (ψQ : shiftNeg E.K ⟶ IQ.cocomplex)
    (hψQ : (shiftExactAug E).η ≫ ψQ.f 0 = resIota IQ) :
    E.K.X 2 ⟶ L.cocomplex.X 1 :=
  (E.exact_succ 0).descToInjective
    (ψ.f 1 - coneLiftTheta0 E hS L ψ hψ ≫ L.cocomplex.d 0 1 -
      ψQ.f 0 ≫ horseshoeH hS L IQ 0)
    (by
      change E.K.d 0 1 ≫ (ψ.f 1 - coneLiftTheta0 E hS L ψ hψ ≫ L.cocomplex.d 0 1 -
        ψQ.f 0 ≫ horseshoeH hS L IQ 0) = 0
      rw [Preadditive.comp_sub, Preadditive.comp_sub, ← Category.assoc,
        coneLiftTheta0_comm E hS L ψ hψ, Preadditive.sub_comp, ψ.comm 0 1]
      have hd01 : E.K.d 0 1 = -(cokernel.π E.η ≫ (shiftExactAug E).η) := by
        change E.K.d 0 1 = -(cokernel.π E.η ≫ (-cokernel.desc E.η (E.K.d 0 1) E.η_comp_d))
        rw [comp_neg, neg_neg, cokernel.π_desc]
      have h3 : E.K.d 0 1 ≫ ψQ.f 0 ≫ horseshoeH hS L IQ 0 =
          horseshoeAlpha hS L ≫ L.cocomplex.d 0 1 := by
        rw [hd01, neg_comp, Category.assoc, ← Category.assoc (shiftExactAug E).η, hψQ,
          horseshoeH_zero, horseshoeH0_comm hS L IQ, neg_neg]
      rw [h3]
      abel)

lemma coneLiftTheta1_comm {M : B} (E : ExactAug M)
    (hS : (ShortComplex.mk E.η (cokernel.π E.η) (cokernel.condition E.η)).ShortExact)
    (L : InjectiveResolution M) (IQ : InjectiveResolution (cokernel E.η))
    (ψ : E.K ⟶ L.cocomplex) (hψ : E.η ≫ ψ.f 0 = resIota L)
    (ψQ : shiftNeg E.K ⟶ IQ.cocomplex)
    (hψQ : (shiftExactAug E).η ≫ ψQ.f 0 = resIota IQ) :
    E.K.d 1 2 ≫ coneLiftTheta1 E hS L IQ ψ hψ ψQ hψQ =
      ψ.f 1 - coneLiftTheta0 E hS L ψ hψ ≫ L.cocomplex.d 0 1 -
        ψQ.f 0 ≫ horseshoeH hS L IQ 0 :=
  (E.exact_succ 0).comp_descToInjective _ _

/-- Inductive pair construction of the off-diagonal morphisms `θ n : E.K.X (n + 1) ⟶ L.X n`. -/
noncomputable def coneLiftThetaPair {M : B} (E : ExactAug M)
    (hS : (ShortComplex.mk E.η (cokernel.π E.η) (cokernel.condition E.η)).ShortExact)
    (L : InjectiveResolution M) (IQ : InjectiveResolution (cokernel E.η))
    (ψ : E.K ⟶ L.cocomplex) (hψ : E.η ≫ ψ.f 0 = resIota L)
    (ψQ : shiftNeg E.K ⟶ IQ.cocomplex)
    (hψQ : (shiftExactAug E).η ≫ ψQ.f 0 = resIota IQ) :
    (n : ℕ) → Σ' (θ : E.K.X (n + 1) ⟶ L.cocomplex.X n)
      (θ' : E.K.X (n + 2) ⟶ L.cocomplex.X (n + 1)),
      E.K.d (n + 1) (n + 2) ≫ θ' =
        ψ.f (n + 1) - θ ≫ L.cocomplex.d n (n + 1) - ψQ.f n ≫ horseshoeH hS L IQ n
  | 0 => ⟨coneLiftTheta0 E hS L ψ hψ, coneLiftTheta1 E hS L IQ ψ hψ ψQ hψQ,
      coneLiftTheta1_comm E hS L IQ ψ hψ ψQ hψQ⟩
  | n + 1 =>
    let prev := coneLiftThetaPair E hS L IQ ψ hψ ψQ hψQ n
    let θ'' : E.K.X (n + 3) ⟶ L.cocomplex.X (n + 2) :=
      (E.exact_succ (n + 1)).descToInjective
        (ψ.f (n + 2) - prev.2.1 ≫ L.cocomplex.d (n + 1) (n + 2) -
          ψQ.f (n + 1) ≫ horseshoeH hS L IQ (n + 1))
        (by
          change E.K.d (n + 1) (n + 2) ≫ (ψ.f (n + 2) - prev.2.1 ≫ L.cocomplex.d (n + 1) (n + 2) -
            ψQ.f (n + 1) ≫ horseshoeH hS L IQ (n + 1)) = 0
          rw [Preadditive.comp_sub, Preadditive.comp_sub, ← Category.assoc, prev.2.2,
            Preadditive.sub_comp, Preadditive.sub_comp, Category.assoc, L.cocomplex.d_comp_d,
            comp_zero, sub_zero, ψ.comm (n + 1) (n + 2)]
          have hQcomm : E.K.d (n + 1) (n + 2) ≫ ψQ.f (n + 1) =
              -(ψQ.f n ≫ IQ.cocomplex.d n (n + 1)) := by
            have h := (ψQ.comm n (n + 1)).symm
            change (-E.K.d (n + 1) (n + 2)) ≫ ψQ.f (n + 1) = ψQ.f n ≫ IQ.cocomplex.d n (n + 1) at h
            rw [neg_comp] at h
            rw [← h, neg_neg]
          have hterm3 : E.K.d (n + 1) (n + 2) ≫ ψQ.f (n + 1) ≫ horseshoeH hS L IQ (n + 1) =
              (ψQ.f n ≫ horseshoeH hS L IQ n) ≫ L.cocomplex.d (n + 1) (n + 2) := by
            rw [← Category.assoc, hQcomm, neg_comp, Category.assoc, horseshoeH_comm hS L IQ n,
              comp_neg, neg_neg, ← Category.assoc]
          rw [hterm3]
          abel)
    ⟨prev.2.1, θ'', (E.exact_succ (n + 1)).comp_descToInjective _ _⟩

/-- The off-diagonal morphism `θ n : E.K.X (n + 1) ⟶ L.cocomplex.X n`. -/
noncomputable def coneLiftTheta {M : B} (E : ExactAug M)
    (hS : (ShortComplex.mk E.η (cokernel.π E.η) (cokernel.condition E.η)).ShortExact)
    (L : InjectiveResolution M) (IQ : InjectiveResolution (cokernel E.η))
    (ψ : E.K ⟶ L.cocomplex) (hψ : E.η ≫ ψ.f 0 = resIota L)
    (ψQ : shiftNeg E.K ⟶ IQ.cocomplex)
    (hψQ : (shiftExactAug E).η ≫ ψQ.f 0 = resIota IQ) (n : ℕ) :
    E.K.X (n + 1) ⟶ L.cocomplex.X n :=
  (coneLiftThetaPair E hS L IQ ψ hψ ψQ hψQ n).1

lemma coneLiftTheta_zero {M : B} (E : ExactAug M)
    (hS : (ShortComplex.mk E.η (cokernel.π E.η) (cokernel.condition E.η)).ShortExact)
    (L : InjectiveResolution M) (IQ : InjectiveResolution (cokernel E.η))
    (ψ : E.K ⟶ L.cocomplex) (hψ : E.η ≫ ψ.f 0 = resIota L)
    (ψQ : shiftNeg E.K ⟶ IQ.cocomplex)
    (hψQ : (shiftExactAug E).η ≫ ψQ.f 0 = resIota IQ) :
    coneLiftTheta E hS L IQ ψ hψ ψQ hψQ 0 = coneLiftTheta0 E hS L ψ hψ := rfl

lemma coneLiftTheta_succ {M : B} (E : ExactAug M)
    (hS : (ShortComplex.mk E.η (cokernel.π E.η) (cokernel.condition E.η)).ShortExact)
    (L : InjectiveResolution M) (IQ : InjectiveResolution (cokernel E.η))
    (ψ : E.K ⟶ L.cocomplex) (hψ : E.η ≫ ψ.f 0 = resIota L)
    (ψQ : shiftNeg E.K ⟶ IQ.cocomplex)
    (hψQ : (shiftExactAug E).η ≫ ψQ.f 0 = resIota IQ) (n : ℕ) :
    E.K.d (n + 1) (n + 2) ≫ coneLiftTheta E hS L IQ ψ hψ ψQ hψQ (n + 1) =
      ψ.f (n + 1) - coneLiftTheta E hS L IQ ψ hψ ψQ hψQ n ≫ L.cocomplex.d n (n + 1) -
        ψQ.f n ≫ horseshoeH hS L IQ n :=
  (coneLiftThetaPair E hS L IQ ψ hψ ψQ hψQ n).2.2

/-- Cochain map `coneComplex E.K ⟶ horseshoeCocomplex hS L IQ` fitting into a morphism of
short exact sequences with `ψ` and `ψQ`. -/
noncomputable def coneLift {M : B} (E : ExactAug M)
    (hS : (ShortComplex.mk E.η (cokernel.π E.η) (cokernel.condition E.η)).ShortExact)
    (L : InjectiveResolution M) (IQ : InjectiveResolution (cokernel E.η))
    (ψ : E.K ⟶ L.cocomplex) (hψ : E.η ≫ ψ.f 0 = resIota L)
    (ψQ : shiftNeg E.K ⟶ IQ.cocomplex)
    (hψQ : (shiftExactAug E).η ≫ ψQ.f 0 = resIota IQ) :
    coneComplex E.K ⟶ horseshoeCocomplex hS L IQ where
  f n := biprod.desc (ψ.f n ≫ biprod.inl)
    (coneLiftTheta E hS L IQ ψ hψ ψQ hψQ n ≫ biprod.inl + ψQ.f n ≫ biprod.inr)
  comm' n m hnm := by
    change n + 1 = m at hnm
    subst hnm
    rw [coneComplex_d, horseshoeCocomplex_d]
    change biprod.desc (ψ.f n ≫ biprod.inl)
        (coneLiftTheta E hS L IQ ψ hψ ψQ hψQ n ≫ biprod.inl + ψQ.f n ≫ biprod.inr) ≫
        horseshoeD hS L IQ n =
      coneD E.K n ≫ biprod.desc (ψ.f (n + 1) ≫ biprod.inl)
        (coneLiftTheta E hS L IQ ψ hψ ψQ hψQ (n + 1) ≫ biprod.inl + ψQ.f (n + 1) ≫ biprod.inr)
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp [coneD, horseshoeD, Category.assoc]
      · simp [coneD, horseshoeD]
    · apply biprod.hom_ext
      · simp only [biprod.inr_desc_assoc, coneD, horseshoeD, Preadditive.add_comp,
          Preadditive.sub_comp, Category.assoc, biprod.inl_desc, biprod.inr_desc,
          biprod.inl_fst, biprod.inr_fst, Category.comp_id, comp_zero, add_zero]
        rw [coneLiftTheta_succ E hS L IQ ψ hψ ψQ hψQ n]
        abel
      · simp only [biprod.inr_desc_assoc, coneD, horseshoeD, Preadditive.add_comp,
          Preadditive.sub_comp, Category.assoc, biprod.inl_desc, biprod.inr_desc,
          biprod.inl_snd, biprod.inr_snd, Category.comp_id, comp_zero, zero_add, zero_sub]
        have h := (ψQ.comm n (n + 1)).symm
        change (-E.K.d (n + 1) (n + 2)) ≫ ψQ.f (n + 1) = ψQ.f n ≫ IQ.cocomplex.d n (n + 1) at h
        rw [neg_comp] at h
        exact h.symm

lemma coneInl_comp_coneLift {M : B} (E : ExactAug M)
    (hS : (ShortComplex.mk E.η (cokernel.π E.η) (cokernel.condition E.η)).ShortExact)
    (L : InjectiveResolution M) (IQ : InjectiveResolution (cokernel E.η))
    (ψ : E.K ⟶ L.cocomplex) (hψ : E.η ≫ ψ.f 0 = resIota L)
    (ψQ : shiftNeg E.K ⟶ IQ.cocomplex)
    (hψQ : (shiftExactAug E).η ≫ ψQ.f 0 = resIota IQ) :
    coneInl E.K ≫ coneLift E hS L IQ ψ hψ ψQ hψQ = ψ ≫ horseshoeInl hS L IQ := by
  ext n
  exact biprod.inl_desc _ _

lemma coneLift_comp_horseshoeSnd {M : B} (E : ExactAug M)
    (hS : (ShortComplex.mk E.η (cokernel.π E.η) (cokernel.condition E.η)).ShortExact)
    (L : InjectiveResolution M) (IQ : InjectiveResolution (cokernel E.η))
    (ψ : E.K ⟶ L.cocomplex) (hψ : E.η ≫ ψ.f 0 = resIota L)
    (ψQ : shiftNeg E.K ⟶ IQ.cocomplex)
    (hψQ : (shiftExactAug E).η ≫ ψQ.f 0 = resIota IQ) :
    coneLift E hS L IQ ψ hψ ψQ hψQ ≫ horseshoeSnd hS L IQ = coneSnd E.K ≫ ψQ := by
  ext n
  · change biprod.inl ≫ biprod.desc (ψ.f n ≫ biprod.inl)
        (coneLiftTheta E hS L IQ ψ hψ ψQ hψQ n ≫ biprod.inl + ψQ.f n ≫ biprod.inr) ≫
        (biprod.snd : L.cocomplex.X n ⊞ IQ.cocomplex.X n ⟶ IQ.cocomplex.X n) =
      biprod.inl ≫ biprod.snd ≫ ψQ.f n
    simp only [biprod.inl_desc_assoc, Category.assoc, biprod.inl_snd, comp_zero,
      biprod.inl_snd_assoc, zero_comp]
  · change biprod.inr ≫ biprod.desc (ψ.f n ≫ biprod.inl)
        (coneLiftTheta E hS L IQ ψ hψ ψQ hψQ n ≫ biprod.inl + ψQ.f n ≫ biprod.inr) ≫
        (biprod.snd : L.cocomplex.X n ⊞ IQ.cocomplex.X n ⟶ IQ.cocomplex.X n) =
      biprod.inr ≫ biprod.snd ≫ ψQ.f n
    simp only [biprod.inr_desc_assoc, Preadditive.add_comp, Category.assoc, biprod.inl_snd,
      comp_zero, zero_add, biprod.inr_snd, Category.comp_id, biprod.inr_snd_assoc]

lemma coneHomotopyEquiv_hom_comp_coneLift {M : B} (E : ExactAug M)
    (hS : (ShortComplex.mk E.η (cokernel.π E.η) (cokernel.condition E.η)).ShortExact)
    (L : InjectiveResolution M) (IQ : InjectiveResolution (cokernel E.η))
    (ψ : E.K ⟶ L.cocomplex) (hψ : E.η ≫ ψ.f 0 = resIota L)
    (ψQ : shiftNeg E.K ⟶ IQ.cocomplex)
    (hψQ : (shiftExactAug E).η ≫ ψQ.f 0 = resIota IQ) :
    (coneHomotopyEquiv E.K).hom ≫ coneLift E hS L IQ ψ hψ ψQ hψQ =
      (horseshoeRes hS L IQ).ι := by
  apply (CochainComplex.fromSingle₀Equiv (horseshoeRes hS L IQ).cocomplex (E.K.X 0)).injective
  apply Subtype.ext
  change ((coneHomotopyEquiv E.K).hom ≫ coneLift E hS L IQ ψ hψ ψQ hψQ).f 0 =
    (horseshoeRes hS L IQ).ι.f 0
  rw [HomologicalComplex.comp_f]
  have h1 : (coneHomotopyEquiv E.K).hom.f 0 = biprod.lift (𝟙 (E.K.X 0)) (-E.K.d 0 1) :=
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have h2 : (horseshoeRes hS L IQ).ι.f 0 = horseshoeIota0 hS L IQ :=
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  rw [h1, h2]
  change biprod.lift (𝟙 (E.K.X 0)) (-E.K.d 0 1) ≫
      biprod.desc (ψ.f 0 ≫ biprod.inl)
        (coneLiftTheta E hS L IQ ψ hψ ψQ hψQ 0 ≫ biprod.inl + ψQ.f 0 ≫ biprod.inr) =
    biprod.lift (horseshoeAlpha hS L) (cokernel.π E.η ≫ resIota IQ)
  apply biprod.hom_ext
  · simp [coneLiftTheta_zero, coneLiftTheta0_comm E hS L ψ hψ]
  · simp only [Category.assoc, biprod.lift_desc, Category.id_comp, neg_comp,
      Preadditive.add_comp, biprod.inl_snd, biprod.inr_snd, comp_zero, zero_add, Category.comp_id,
      biprod.lift_snd]
    have hd01 : -E.K.d 0 1 = cokernel.π E.η ≫ (shiftExactAug E).η := by
      change -E.K.d 0 1 = cokernel.π E.η ≫ (-cokernel.desc E.η (E.K.d 0 1) E.η_comp_d)
      rw [comp_neg, cokernel.π_desc]
    rw [← neg_comp, hd01, Category.assoc, hψQ]

end ConeConstruction

section DimensionShifting

variable {B C : Type u} [Category.{v} B] [Category.{v} C] [Abelian B] [Abelian C]
  [EnoughInjectives B] (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]

omit [EnoughInjectives B] in
/-- Base case `p = 0` of dimension shifting: for any left exact `F`, any cochain map
`ψ : E.K ⟶ L.cocomplex` from an exact augmented complex `E` of `M` to an injective resolution `L`
of `M` extending `𝟙 M` induces an isomorphism on `H^0(F(-))`. -/
lemma isIso_homologyMap_zero_of_exactAug {M : B} (E : ExactAug M) (L : InjectiveResolution M)
    (ψ : E.K ⟶ L.cocomplex) (hψ : E.η ≫ ψ.f 0 = resIota L) :
    IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) 0) := by
  have hFE_ker : IsLimit (KernelFork.ofι (F.map E.η)
      (by rw [← F.map_comp, E.η_comp_d, F.map_zero])) :=
    KernelFork.mapIsLimit _ E.exact₀.fIsKernel F
  let FK := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj E.K
  let FL := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L.cocomplex
  have hFK_ker : IsLimit (KernelFork.ofι (FK.iCycles 0) (FK.iCycles_d 0 1)) :=
    FK.cyclesIsKernel 0 1 (by simp)
  let eE : F.obj M ≅ FK.cycles 0 :=
    IsLimit.conePointUniqueUpToIso hFE_ker hFK_ker
  have heE : eE.hom ≫ FK.iCycles 0 = F.map E.η :=
    IsLimit.conePointUniqueUpToIso_hom_comp hFE_ker hFK_ker WalkingParallelPair.zero
  have hZ0 : IsIso (L.toRightDerivedZero' F) := inferInstance
  have hCeq : eE.hom ≫ HomologicalComplex.cyclesMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) 0 =
      L.toRightDerivedZero' F := by
    apply (cancel_mono (FL.iCycles 0)).1
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc, heE,
      L.toRightDerivedZero'_comp_iCycles F]
    change F.map E.η ≫ F.map (ψ.f 0) = F.map (resIota L)
    rw [← F.map_comp, hψ]
  have hCiso : IsIso (HomologicalComplex.cyclesMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) 0) := by
    have hcomp : IsIso (eE.hom ≫ HomologicalComplex.cyclesMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) 0) := by
      rw [hCeq]; exact hZ0
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (Iso.isIso_hom eE) hcomp
  have hπ0 : IsIso (FK.homologyπ 0) :=
    inferInstanceAs (IsIso (CochainComplex.isoHomologyπ₀ FK).hom)
  have hπ1 : IsIso (FL.homologyπ 0) :=
    inferInstanceAs (IsIso (CochainComplex.isoHomologyπ₀ FL).hom)
  have hHnat : FK.homologyπ 0 ≫ HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) 0 =
      HomologicalComplex.cyclesMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) 0 ≫
        FL.homologyπ 0 :=
    HomologicalComplex.homologyπ_naturality ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) 0
  have hcomp : IsIso (FK.homologyπ 0 ≫ HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) 0) := by
    rw [hHnat]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hCiso hπ1
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hπ0 hcomp

omit [EnoughInjectives B] [PreservesFiniteLimits F] in
lemma cone_map_shortExact (K : CochainComplex B ℕ) :
    (ShortComplex.mk
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (coneInl K))
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (coneSnd K))
      (by rw [← Functor.map_comp, coneInl_comp_coneSnd, Functor.map_zero])).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  exact ((ShortComplex.Splitting.ofHasBinaryBiproduct (K.X n) (K.X (n + 1))).map F).shortExact

/-- Dimension shifting: for any left exact additive functor `F`, any exact `F`-acyclic resolution
`E` of `M`, any injective resolution `L` of `M`, and any cochain map `ψ : E.K ⟶ L.cocomplex`
extending `𝟙 M`, `H^p(F(ψ))` is an isomorphism for every `p : ℕ`. -/
lemma isIso_homologyMap_of_exactAug_acyclic :
    ∀ (p : ℕ) {M : B} (E : ExactAug M)
      (_ : ∀ (k m : ℕ), IsZero ((F.rightDerived (m + 1)).obj (E.K.X k)))
      (L : InjectiveResolution M) (ψ : E.K ⟶ L.cocomplex)
      (_ : E.η ≫ ψ.f 0 = resIota L),
      IsIso (HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p)
  | 0, _, E, _, L, ψ, hψ => isIso_homologyMap_zero_of_exactAug F E L ψ hψ
  | k + 1, _, E, hAcyc, L, ψ, hψ => by
    let S_E := ShortComplex.mk E.η (cokernel.π E.η) (cokernel.condition E.η)
    have hS_E : S_E.ShortExact :=
      { exact := ShortComplex.exact_cokernel E.η
        mono_f := E.mono_η
        epi_g := inferInstance }
    let EQ := shiftExactAug E
    let IQ := injectiveResolution (cokernel E.η)
    let IA0 := horseshoeRes hS_E L IQ
    let ψQ : shiftNeg E.K ⟶ IQ.cocomplex :=
      descFromExact EQ IQ.cocomplex IQ.injective (resIota IQ) (resIota_comp_d IQ) (𝟙 _)
    have hψQ : EQ.η ≫ ψQ.f 0 = resIota IQ :=
      (descFromExact_f_zero EQ IQ.cocomplex IQ.injective (resIota IQ)
        (resIota_comp_d IQ) (𝟙 _)).trans (Category.id_comp _)
    let ψS2 : coneComplex E.K ⟶ horseshoeCocomplex hS_E L IQ :=
      coneLift E hS_E L IQ ψ hψ ψQ hψQ
    let S₁ : ShortComplex (CochainComplex C ℕ) :=
      ShortComplex.mk
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (coneInl E.K))
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (coneSnd E.K))
        (by rw [← Functor.map_comp, coneInl_comp_coneSnd, Functor.map_zero])
    let S₂ : ShortComplex (CochainComplex C ℕ) :=
      ShortComplex.mk
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (horseshoeInl hS_E L IQ))
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (horseshoeSnd hS_E L IQ))
        (by rw [← Functor.map_comp, horseshoe_inl_comp_snd, Functor.map_zero])
    have hS₁ : S₁.ShortExact := cone_map_shortExact F E.K
    have hS₂ : S₂.ShortExact := by
      rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
      intro n
      exact ((ShortComplex.Splitting.ofHasBinaryBiproduct (L.cocomplex.X n) (IQ.cocomplex.X n)).map
        F).shortExact
    let φ : S₁ ⟶ S₂ :=
      { τ₁ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ
        τ₂ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψS2
        τ₃ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψQ
        comm₁₂ := by
          dsimp only [S₁, S₂, ψS2]
          rw [← Functor.map_comp, ← Functor.map_comp, coneInl_comp_coneLift]
        comm₂₃ := by
          dsimp only [S₁, S₂, ψS2]
          rw [← Functor.map_comp, ← Functor.map_comp, coneLift_comp_horseshoeSnd] }
    have hZ1 : ∀ m : ℕ, IsZero (S₁.X₂.homology (m + 1)) := fun m => by
      let heq := F.mapHomotopyEquiv (coneHomotopyEquiv E.K)
      have hZ0 : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((CochainComplex.single₀ B).obj (E.K.X 0))).homology (m + 1)) := by
        apply isZero_homology_of_isZero_X
        change IsZero (F.obj (((CochainComplex.single₀ B).obj (E.K.X 0)).X (m + 1)))
        exact F.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0
          (E.K.X 0) (m + 1) (by omega))
      exact IsZero.of_iso hZ0 (heq.toHomologyIso (m + 1)).symm
    have hZ2 : ∀ m : ℕ, IsZero (S₂.X₂.homology (m + 1)) := fun m =>
      IsZero.of_iso (hAcyc 0 m) (IA0.isoRightDerivedObj F (m + 1)).symm
    have hIH : IsIso (HomologicalComplex.homologyMap φ.τ₃ k) :=
      isIso_homologyMap_of_exactAug_acyclic k EQ (fun r m => hAcyc (r + 1) m) IQ ψQ hψQ
    cases k with
    | zero =>
      have hIso2_0 : IsIso (HomologicalComplex.homologyMap φ.τ₂ 0) := by
        let heq := F.mapHomotopyEquiv (coneHomotopyEquiv E.K)
        let IA0ι : (CochainComplex.single₀ B).obj (E.K.X 0) ⟶ horseshoeCocomplex hS_E L IQ :=
          IA0.ι
        have hcomp_map : heq.hom ≫ φ.τ₂ =
            (F.mapHomologicalComplex (ComplexShape.up ℕ)).map IA0ι := by
          change (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (coneHomotopyEquiv E.K).hom ≫
            (F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψS2 = _
          rw [← Functor.map_comp]
          exact congrArg ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map)
            (coneHomotopyEquiv_hom_comp_coneLift E hS_E L IQ ψ hψ ψQ hψQ)
        have hHhom : IsIso (HomologicalComplex.homologyMap heq.hom 0) :=
          inferInstanceAs (IsIso (heq.toHomologyIso 0).hom)
        have hHIA0 : IsIso (HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map IA0.ι) 0) := by
          let S0 := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
            ((CochainComplex.single₀ B).obj (E.K.X 0))
          have hπ0 : IsIso (S0.homologyπ 0) :=
            inferInstanceAs (IsIso (CochainComplex.isoHomologyπ₀ S0).hom)
          have hπ1 : IsIso (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
              IA0.cocomplex).homologyπ 0) :=
            inferInstanceAs (IsIso (CochainComplex.isoHomologyπ₀ _).hom)
          have hZ0 : IsIso (IA0.toRightDerivedZero' F) := inferInstance
          let e0_inv : F.obj (E.K.X 0) ⟶ S0.X 0 :=
            F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.K.X 0)).inv
          let e0_hom : S0.X 0 ⟶ F.obj (E.K.X 0) :=
            F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.K.X 0)).hom
          have he0_ih : e0_inv ≫ e0_hom = 𝟙 (F.obj (E.K.X 0)) := by
            change F.map _ ≫ F.map _ = _
            rw [← F.map_comp, Iso.inv_hom_id, F.map_id]
          have he0_hi : e0_hom ≫ e0_inv = 𝟙 (S0.X 0) := by
            change F.map _ ≫ F.map _ = 𝟙 (F.obj _)
            rw [← F.map_comp, Iso.hom_inv_id, F.map_id]
          have hS0d : e0_inv ≫ S0.d 0 1 = 0 := by
            have hZ : IsZero (S0.X 1) :=
              F.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0
                (E.K.X 0) 1 (by decide))
            exact hZ.eq_of_tgt _ _
          let eS0 : F.obj (E.K.X 0) ≅ S0.cycles 0 :=
            { hom := S0.liftCycles e0_inv 1 (by simp) hS0d
              inv := S0.iCycles 0 ≫ e0_hom
              hom_inv_id := by
                rw [← Category.assoc, HomologicalComplex.liftCycles_i S0 e0_inv 1 (by simp) hS0d,
                  he0_ih]
              inv_hom_id := by
                apply (cancel_mono (S0.iCycles 0)).1
                rw [Category.id_comp, Category.assoc,
                  HomologicalComplex.liftCycles_i S0 e0_inv 1 (by simp) hS0d, Category.assoc,
                  he0_hi, Category.comp_id] }
          have hCeq : eS0.hom ≫ HomologicalComplex.cyclesMap
                ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map IA0.ι) 0 =
              IA0.toRightDerivedZero' F := by
            apply (cancel_mono (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
              IA0.cocomplex).iCycles 0)).1
            rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
              HomologicalComplex.liftCycles_i S0 e0_inv 1 (by simp) hS0d,
              IA0.toRightDerivedZero'_comp_iCycles F]
            change F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (E.K.X 0)).inv ≫
              F.map (IA0.ι.f 0) = F.map (IA0.ι.f 0)
            rw [← F.map_comp]
            exact congrArg F.map (Category.id_comp _)
          have hCiso : IsIso (HomologicalComplex.cyclesMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map IA0.ι) 0) := by
            have hcomp : IsIso (eS0.hom ≫ HomologicalComplex.cyclesMap
                ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map IA0.ι) 0) := by
              rw [hCeq]; exact hZ0
            exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (Iso.isIso_hom eS0) hcomp
          have hHnat : S0.homologyπ 0 ≫ HomologicalComplex.homologyMap
                ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map IA0.ι) 0 =
              HomologicalComplex.cyclesMap
                ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map IA0.ι) 0 ≫
                ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj IA0.cocomplex).homologyπ 0 :=
            HomologicalComplex.homologyπ_naturality _ 0
          have hcomp : IsIso (S0.homologyπ 0 ≫ HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map IA0.ι) 0) := by
            rw [hHnat]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hCiso hπ1
          exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hπ0 hcomp
        have hcomp : IsIso (HomologicalComplex.homologyMap heq.hom 0 ≫
            HomologicalComplex.homologyMap φ.τ₂ 0) := by
          rw [← HomologicalComplex.homologyMap_comp, hcomp_map]; exact hHIA0
        exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hHhom hcomp
      have hIso2_1 : IsIso (HomologicalComplex.homologyMap φ.τ₂ 1) :=
        isIso_of_isZero_src_tgt _ (hZ1 0) (hZ2 0)
      have h01 : (ComplexShape.up ℕ).Rel 0 1 := rfl
      have hEpiδ2 : Epi (hS₂.δ 0 1 h01) :=
        (hS₂.homology_exact₁ 0 1 h01).epi_f ((hZ2 0).eq_of_tgt _ _)
      have hEpi1 : Epi (HomologicalComplex.homologyMap φ.τ₁ 1) := by
        have hnat := HomologicalComplex.HomologySequence.δ_naturality φ hS₁ hS₂ 0 1 h01
        have : Epi (HomologicalComplex.homologyMap φ.τ₃ 0) := IsIso.epi_of_iso _
        have : Epi (hS₂.δ 0 1 h01) := hEpiδ2
        have : Epi (hS₁.δ 0 1 h01 ≫ HomologicalComplex.homologyMap φ.τ₁ 1) := by
          rw [hnat]; exact epi_comp _ _
        exact epi_of_epi (hS₁.δ 0 1 h01) (HomologicalComplex.homologyMap φ.τ₁ 1)
      have hMono1 : Mono (HomologicalComplex.homologyMap φ.τ₁ 1) :=
        Abelian.mono_of_epi_of_mono_of_mono
          ((ComposableArrows.δ₀Functor ⋙ ComposableArrows.δlastFunctor).map
            (HomologicalComplex.HomologySequence.mapComposableArrows₅ φ hS₁ hS₂ 0 1 (by simp)))
          (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₁ 0 1 (by simp)).δ₀.δlast
          (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₂ 0 1 (by simp)).δ₀.δlast
          (@IsIso.epi_of_iso _ _ _ _ _ hIso2_0)
          (@IsIso.mono_of_iso _ _ _ _ _ hIH)
          (@IsIso.mono_of_iso _ _ _ _ _ hIso2_1)
      exact @isIso_of_mono_of_epi _ _ _ _ _ _ hMono1 hEpi1
    | succ k' =>
      have hMonoδ1 : Mono (hS₁.δ (k' + 1) (k' + 2) (by simp)) :=
        (hS₁.homology_exact₃ (k' + 1) (k' + 2) (by simp)).mono_g ((hZ1 k').eq_of_src _ _)
      have hEpiδ1 : Epi (hS₁.δ (k' + 1) (k' + 2) (by simp)) :=
        (hS₁.homology_exact₁ (k' + 1) (k' + 2) (by simp)).epi_f ((hZ1 (k' + 1)).eq_of_tgt _ _)
      have hIsoδ1 : IsIso (hS₁.δ (k' + 1) (k' + 2) (by simp)) :=
        @isIso_of_mono_of_epi _ _ _ _ _ _ hMonoδ1 hEpiδ1
      have hMonoδ2 : Mono (hS₂.δ (k' + 1) (k' + 2) (by simp)) :=
        (hS₂.homology_exact₃ (k' + 1) (k' + 2) (by simp)).mono_g ((hZ2 k').eq_of_src _ _)
      have hEpiδ2 : Epi (hS₂.δ (k' + 1) (k' + 2) (by simp)) :=
        (hS₂.homology_exact₁ (k' + 1) (k' + 2) (by simp)).epi_f ((hZ2 (k' + 1)).eq_of_tgt _ _)
      have hIsoδ2 : IsIso (hS₂.δ (k' + 1) (k' + 2) (by simp)) :=
        @isIso_of_mono_of_epi _ _ _ _ _ _ hMonoδ2 hEpiδ2
      have hnat := HomologicalComplex.HomologySequence.δ_naturality φ hS₁ hS₂
        (k' + 1) (k' + 2) (by simp)
      have hcomp : IsIso (hS₁.δ (k' + 1) (k' + 2) (by simp) ≫
          HomologicalComplex.homologyMap φ.τ₁ (k' + 2)) := by
        rw [hnat]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIH hIsoδ2
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hIsoδ1 hcomp

end DimensionShifting

section ExactGComparison

variable {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A] [EnoughInjectives B]
  (G : A ⥤ B) (F : B ⥤ C) [G.Additive] [F.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteLimits F] [PreservesFiniteColimits G]

omit [EnoughInjectives A] [EnoughInjectives B] [F.Additive] [PreservesFiniteLimits F] in
lemma exists_injResComparison_map {X : A} (I : InjectiveResolution X)
    (L : InjectiveResolution (G.obj X)) :
    ∃ ψ : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ L.cocomplex,
      G.map (I.ι.f 0) ≫ ψ.f 0 = L.ι.f 0 :=
  ⟨descFromExact (exactAugOfMapExact G I) L.cocomplex L.injective (resIota L)
      (resIota_comp_d L) (𝟙 (G.obj X)),
    (descFromExact_f_zero (exactAugOfMapExact G I) L.cocomplex L.injective (resIota L)
      (resIota_comp_d L) (𝟙 (G.obj X))).trans (Category.id_comp _)⟩

/-- The comparison morphism `R^p(F ∘ G)(X) ⟶ R^p F(G(X))` computed from chosen `I` and `L`. -/
noncomputable def injCompAt (p : ℕ) {X : A} (I : InjectiveResolution X)
    (L : InjectiveResolution (G.obj X)) :
    ((G ⋙ F).rightDerived p).obj X ⟶ (F.rightDerived p).obj (G.obj X) :=
  (I.isoRightDerivedObj (G ⋙ F) p).hom ≫
    HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (descFromExact (exactAugOfMapExact G I) L.cocomplex L.injective (resIota L)
          (resIota_comp_d L) (𝟙 (G.obj X)))) p ≫
    (L.isoRightDerivedObj F p).inv

omit [PreservesFiniteLimits F] in
lemma injCompAt_eq_of_hom (p : ℕ) {X : A} (I : InjectiveResolution X)
    (L : InjectiveResolution (G.obj X))
    (ψ : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ L.cocomplex)
    (hψ : G.map (I.ι.f 0) ≫ ψ.f 0 = L.ι.f 0) :
    injCompAt G F p I L =
      (I.isoRightDerivedObj (G ⋙ F) p).hom ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p ≫
      (L.isoRightDerivedObj F p).inv := by
  dsimp only [injCompAt]
  let ψ0 := descFromExact (exactAugOfMapExact G I) L.cocomplex L.injective (resIota L)
    (resIota_comp_d L) (𝟙 (G.obj X))
  have hψ0 : (exactAugOfMapExact G I).η ≫ ψ0.f 0 = (exactAugOfMapExact G I).η ≫ ψ.f 0 := by
    have h0 : (exactAugOfMapExact G I).η ≫ ψ0.f 0 = resIota L :=
      (descFromExact_f_zero (exactAugOfMapExact G I) L.cocomplex L.injective (resIota L)
        (resIota_comp_d L) (𝟙 (G.obj X))).trans (Category.id_comp _)
    exact h0.trans hψ.symm
  have hH : HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ0) p =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p :=
    (F.mapHomotopy (descHomotopyFromExact (exactAugOfMapExact G I) L.cocomplex L.injective
      ψ0 ψ hψ0)).homologyMap_eq p
  rw [hH]

omit [PreservesFiniteLimits F] in
lemma injCompAt_naturality (p : ℕ) {X Y : A} (f : X ⟶ Y)
    (I : InjectiveResolution X) (I' : InjectiveResolution Y)
    (L : InjectiveResolution (G.obj X)) (L' : InjectiveResolution (G.obj Y)) :
    ((G ⋙ F).rightDerived p).map f ≫ injCompAt G F p I' L' =
      injCompAt G F p I L ≫ (F.rightDerived p).map (G.map f) := by
  let φI := InjectiveResolution.desc f I' I
  have hφI : I.ι.f 0 ≫ φI.f 0 = f ≫ I'.ι.f 0 := InjectiveResolution.desc_commutes_zero f I' I
  let φL := InjectiveResolution.desc (G.map f) L' L
  have hφL : L.ι.f 0 ≫ φL.f 0 = G.map f ≫ L'.ι.f 0 :=
    InjectiveResolution.desc_commutes_zero (G.map f) L' L
  let ψ : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ L.cocomplex :=
    descFromExact (exactAugOfMapExact G I) L.cocomplex L.injective (resIota L)
      (resIota_comp_d L) (𝟙 (G.obj X))
  have hψ : G.map (I.ι.f 0) ≫ ψ.f 0 = L.ι.f 0 :=
    (descFromExact_f_zero (exactAugOfMapExact G I) L.cocomplex L.injective (resIota L)
      (resIota_comp_d L) (𝟙 (G.obj X))).trans (Category.id_comp _)
  let ψ' : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex ⟶ L'.cocomplex :=
    descFromExact (exactAugOfMapExact G I') L'.cocomplex L'.injective (resIota L')
      (resIota_comp_d L') (𝟙 (G.obj Y))
  have hψ' : G.map (I'.ι.f 0) ≫ ψ'.f 0 = L'.ι.f 0 :=
    (descFromExact_f_zero (exactAugOfMapExact G I') L'.cocomplex L'.injective (resIota L')
      (resIota_comp_d L') (𝟙 (G.obj Y))).trans (Category.id_comp _)
  let u₁ : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ L'.cocomplex :=
    (G.mapHomologicalComplex (ComplexShape.up ℕ)).map φI ≫ ψ'
  let u₂ : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ L'.cocomplex :=
    ψ ≫ φL
  have hu : (exactAugOfMapExact G I).η ≫ u₁.f 0 = (exactAugOfMapExact G I).η ≫ u₂.f 0 := by
    let gI0 : G.obj X ⟶ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).X 0 :=
      G.map (resIota I)
    let gI'0 : G.obj Y ⟶ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex).X 0 :=
      G.map (resIota I')
    let gφI0 : ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).X 0 ⟶
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex).X 0 :=
      G.map (φI.f 0)
    have hφI' : resIota I ≫ φI.f 0 = f ≫ resIota I' := hφI
    have hφL' : resIota L ≫ φL.f 0 = G.map f ≫ resIota L' := hφL
    have h1 : gI0 ≫ gφI0 = G.map f ≫ gI'0 := by
      change G.map (resIota I) ≫ G.map (φI.f 0) = G.map f ≫ G.map (resIota I')
      rw [← G.map_comp, hφI', G.map_comp]
    have h2 : gI'0 ≫ ψ'.f 0 = resIota L' := hψ'
    have h3 : gI0 ≫ ψ.f 0 = resIota L := hψ
    change gI0 ≫ gφI0 ≫ ψ'.f 0 = gI0 ≫ ψ.f 0 ≫ φL.f 0
    rw [← Category.assoc gI0 gφI0, h1, Category.assoc, h2, ← Category.assoc gI0 (ψ.f 0), h3, hφL']
  have hHu : HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map u₁) p =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map u₂) p :=
    (F.mapHomotopy (descHomotopyFromExact (exactAugOfMapExact G I) L'.cocomplex L'.injective
      u₁ u₂ hu)).homologyMap_eq p
  let isoI : ((G ⋙ F).rightDerived p).obj X ⟶
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).homology p :=
    (I.isoRightDerivedObj (G ⋙ F) p).hom
  let isoI' : ((G ⋙ F).rightDerived p).obj Y ⟶
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)).homology p :=
    (I'.isoRightDerivedObj (G ⋙ F) p).hom
  let isoL : (F.rightDerived p).obj (G.obj X) ⟶
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L.cocomplex).homology p :=
    (L.isoRightDerivedObj F p).hom
  let isoL_inv : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L.cocomplex).homology p ⟶
      (F.rightDerived p).obj (G.obj X) :=
    (L.isoRightDerivedObj F p).inv
  let isoL' : (F.rightDerived p).obj (G.obj Y) ⟶
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L'.cocomplex).homology p :=
    (L'.isoRightDerivedObj F p).hom
  let isoL'_inv : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L'.cocomplex).homology p ⟶
      (F.rightDerived p).obj (G.obj Y) :=
    (L'.isoRightDerivedObj F p).inv
  have hGF : ((G ⋙ F).rightDerived p).map f ≫ isoI' =
      isoI ≫ HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φI)) p :=
    I.isoRightDerivedObj_hom_naturality f I' φI hφI (G ⋙ F) p
  have hF : (F.rightDerived p).map (G.map f) ≫ isoL' =
      isoL ≫ HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φL) p :=
    L.isoRightDerivedObj_hom_naturality (G.map f) L' φL hφL F p
  have hIsoL' : IsIso isoL' := inferInstanceAs (IsIso (L'.isoRightDerivedObj F p).hom)
  apply (@cancel_mono _ _ _ _ _ isoL' (@IsIso.mono_of_iso _ _ _ _ _ hIsoL')).1
  change (((G ⋙ F).rightDerived p).map f ≫
      (isoI' ≫ HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ') p ≫ isoL'_inv)) ≫ isoL' =
    ((isoI ≫ HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p ≫ isoL_inv) ≫
      (F.rightDerived p).map (G.map f)) ≫ isoL'
  have hinvL' : isoL'_inv ≫ isoL' = 𝟙 _ := (L'.isoRightDerivedObj F p).inv_hom_id
  have hinvL : isoL_inv ≫ isoL = 𝟙 _ := (L.isoRightDerivedObj F p).inv_hom_id
  calc (((G ⋙ F).rightDerived p).map f ≫
          (isoI' ≫ HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ') p ≫ isoL'_inv)) ≫ isoL'
      = (((G ⋙ F).rightDerived p).map f ≫ isoI') ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ') p := by
        rw [Category.assoc, Category.assoc, Category.assoc, hinvL', Category.comp_id,
          ← Category.assoc]
    _ = isoI ≫ HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map u₁) p := by
        rw [hGF, Category.assoc, ← HomologicalComplex.homologyMap_comp, ← Functor.map_comp]
    _ = isoI ≫ HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map u₂) p := by
        rw [hHu]
    _ = isoI ≫ HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p ≫
          (isoL_inv ≫ isoL) ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φL) p := by
        rw [hinvL, Category.id_comp, ← HomologicalComplex.homologyMap_comp, ← Functor.map_comp]
    _ = ((isoI ≫ HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p ≫ isoL_inv) ≫
          (F.rightDerived p).map (G.map f)) ≫ isoL' := by
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hF]

/-- The canonical injective-resolution comparison natural transformation
`c : R^p(F ∘ G) ⟶ R^p F ∘ G` when `G` is exact. -/
noncomputable def injCompNatTrans (p : ℕ) :
    (G ⋙ F).rightDerived p ⟶ G ⋙ F.rightDerived p where
  app X := injCompAt G F p (injectiveResolution X) (injectiveResolution (G.obj X))
  naturality _ _ f := injCompAt_naturality G F p f _ _ _ _

omit [PreservesFiniteLimits F] in
lemma injCompNatTrans_isInjResComparison (p : ℕ) :
    IsInjResComparison G F p (injCompNatTrans G F p) := by
  intro X I L ψ hψ
  have h := injCompAt_naturality G F p (𝟙 X) (injectiveResolution X) I
    (injectiveResolution (G.obj X)) L
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  change injCompAt G F p (injectiveResolution X) (injectiveResolution (G.obj X)) = _
  rw [← h]
  exact injCompAt_eq_of_hom G F p I L ψ hψ

lemma injComp_comp_leftEdge (hAcyc : SendsInjectivesToAcyclics G F) (p : ℕ)
    (eL : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p) (heL : IsLeftEdge G F p eL) :
    injCompNatTrans G F p ≫ eL = 𝟙 ((G ⋙ F).rightDerived p) := by
  ext X
  dsimp only [NatTrans.comp_app, NatTrans.id_app]
  let I := injectiveResolution X
  let CE := buildCartanEilenberg ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
  let Z0 := ceCyclesResDef CE 0
  have hIsoZ0 : IsIso (I.toRightDerivedZero' G) := inferInstance
  let L₀ : InjectiveResolution (G.obj X) :=
    { cocomplex := bicomplexColCycles CE.J 0
      ι := (CochainComplex.single₀ B).map (I.toRightDerivedZero' G) ≫ Z0.ι
      injective := Z0.injective
      quasiIso := by
        have h1 : QuasiIso ((CochainComplex.single₀ B).map (I.toRightDerivedZero' G)) :=
          inferInstanceAs (QuasiIso
            ((CochainComplex.single₀ B).mapIso (asIso (I.toRightDerivedZero' G))).hom)
        exact quasiIso_comp _ _ (hφ := h1) (hφ' := Z0.quasiIso) }
  let ψ : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶
      bicomplexColCycles CE.J 0 :=
    descFromExact (exactAugOfMapExact G I) L₀.cocomplex L₀.injective (resIota L₀)
      (resIota_comp_d L₀) (𝟙 (G.obj X))
  have hψ : G.map (I.ι.f 0) ≫ ψ.f 0 = L₀.ι.f 0 :=
    (descFromExact_f_zero (exactAugOfMapExact G I) L₀.cocomplex L₀.injective (resIota L₀)
      (resIota_comp_d L₀) (𝟙 (G.obj X))).trans (Category.id_comp _)
  have hcX : (injCompNatTrans G F p).app X =
      (I.isoRightDerivedObj (G ⋙ F) p).hom ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p ≫
      (L₀.isoRightDerivedObj F p).inv :=
    injCompNatTrans_isInjResComparison G F p X I L₀ ψ hψ
  let u₁ : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶
      CE.J.total (ComplexShape.up ℕ) :=
    totAug CE.ε CE.ε_comp_d
  let u₂ : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶
      CE.J.total (ComplexShape.up ℕ) :=
    ψ ≫ totInclCyclesZeroId CE.J
  have hu : (exactAugOfMapExact G I).η ≫ u₁.f 0 = (exactAugOfMapExact G I).η ≫ u₂.f 0 := by
    let gI0 : G.obj X ⟶ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).X 0 :=
      G.map (resIota I)
    let ψ0 : ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).X 0 ⟶
        (CE.J.X 0).cycles 0 := ψ.f 0
    let l0ι : G.obj X ⟶ (CE.J.X 0).cycles 0 := resIota L₀
    have hψ' : gI0 ≫ ψ0 = l0ι := hψ
    have hZ0i : I.toRightDerivedZero' G ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).iCycles 0 = gI0 :=
      I.toRightDerivedZero'_comp_iCycles G
    have hL0ι : l0ι = I.toRightDerivedZero' G ≫ HomologicalComplex.cyclesMap CE.ε 0 := by
      change ((CochainComplex.single₀ B).map (I.toRightDerivedZero' G)).f 0 ≫ Z0.ι.f 0 = _
      rw [CochainComplex.single₀_map_f_zero]
      exact congrArg (I.toRightDerivedZero' G ≫ ·) (resIota_ceCyclesResDef CE 0)
    change gI0 ≫ (CE.ε.f 0 ≫ CE.J.ιTotal (ComplexShape.up ℕ) 0 0 0 rfl) =
      gI0 ≫ (ψ0 ≫ ((CE.J.X 0).iCycles 0 ≫ CE.J.ιTotal (ComplexShape.up ℕ) 0 0 0 rfl))
    rw [← Category.assoc gI0 ψ0, hψ', hL0ι, Category.assoc,
      ← Category.assoc (HomologicalComplex.cyclesMap CE.ε 0),
      HomologicalComplex.cyclesMap_i,
      Category.assoc (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).iCycles 0),
      ← Category.assoc (I.toRightDerivedZero' G), hZ0i]
  have hHu : HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map u₁) p =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map u₂) p :=
    (F.mapHomotopy (descHomotopyFromExact (exactAugOfMapExact G I)
      (CE.J.total (ComplexShape.up ℕ))
      (injective_total_X CE.J (fun p' q' => (ceColResDef CE q').injective p'))
      u₁ u₂ hu)).homologyMap_eq p
  have hTotEq : HomologicalComplex.homologyMap
        (totAug (M := mapBicomplex F CE.J)
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE.ε)
          (mapBicomplex_ε_comp_d F CE)) p =
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p ≫
      HomologicalComplex.homologyMap (totInclCyclesZero F CE.J) p := by
    calc HomologicalComplex.homologyMap
          (totAug (M := mapBicomplex F CE.J)
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE.ε)
            (mapBicomplex_ε_comp_d F CE)) p
        = HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map u₁ ≫
              (mapTotalIso F CE.J).hom) p := by
          rw [map_totAug_comp_mapTotalIso F CE.J CE.ε CE.ε_comp_d (mapBicomplex_ε_comp_d F CE)]
      _ = HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map u₁) p ≫
            HomologicalComplex.homologyMap (mapTotalIso F CE.J).hom p :=
          HomologicalComplex.homologyMap_comp _ _ p
      _ = HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map u₂) p ≫
            HomologicalComplex.homologyMap (mapTotalIso F CE.J).hom p := by
          rw [hHu]
      _ = HomologicalComplex.homologyMap
            (((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ ≫
              (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (totInclCyclesZeroId CE.J)) ≫
              (mapTotalIso F CE.J).hom) p := by
          rw [← HomologicalComplex.homologyMap_comp, Functor.map_comp]
      _ = HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p ≫
            HomologicalComplex.homologyMap (totInclCyclesZero F CE.J) p := by
          rw [Category.assoc, map_totInclCyclesZero_comp_mapTotalIso F CE.J,
            HomologicalComplex.homologyMap_comp]
  have hKappaL0 : leftEdgeKappa G F p I CE =
      (L₀.isoRightDerivedObj F p).hom ≫
        HomologicalComplex.homologyMap (totInclCyclesZero F CE.J) p := by
    let isoZ : (F.rightDerived p).obj _ ⟶
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (CE.cyclesRes 0).cocomplex).homology p :=
      ((CE.cyclesRes 0).isoRightDerivedObj F p).hom
    let isoDef : (F.rightDerived p).obj _ ⟶
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (bicomplexColCycles CE.J 0)).homology p :=
      (Z0.isoRightDerivedObj F p).hom
    let isoL0 : (F.rightDerived p).obj (G.obj X) ⟶
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (bicomplexColCycles CE.J 0)).homology p :=
      (L₀.isoRightDerivedObj F p).hom
    have hK1 : isoZ ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (eqToIso (CE.cyclesRes_cocomplex 0)).hom) p = isoDef :=
      (isoRightDerivedObj_resOfIso F (CE.cyclesRes 0) (eqToIso (CE.cyclesRes_cocomplex 0)) p).symm
    have hL0_nat : (F.rightDerived p).map (I.toRightDerivedZero' G) ≫ isoDef = isoL0 := by
      have h := L₀.isoRightDerivedObj_hom_naturality (I.toRightDerivedZero' G) Z0
        (𝟙 (bicomplexColCycles CE.J 0))
        (by
          dsimp only [L₀, HomologicalComplex.comp_f, HomologicalComplex.id_f]
          rw [Category.comp_id, CochainComplex.single₀_map_f_zero]; rfl)
        F p
      rw [CategoryTheory.Functor.map_id] at h
      exact h.trans (Category.comp_id _)
    change (F.rightDerived p).map (I.toRightDerivedZero' G) ≫
        isoZ ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (eqToIso (CE.cyclesRes_cocomplex 0)).hom) p ≫
        HomologicalComplex.homologyMap (totInclCyclesZero F CE.J) p =
      isoL0 ≫ HomologicalComplex.homologyMap (totInclCyclesZero F CE.J) p
    rw [← Category.assoc isoZ, hK1, ← Category.assoc, hL0_nat]
  have hPhiIso : IsIso (leftEdgePhi G F p I CE) := isIso_leftEdgePhi G F hAcyc p I CE
  apply (@cancel_mono _ _ _ _ _ (leftEdgePhi G F p I CE) (@IsIso.mono_of_iso _ _ _ _ _ hPhiIso)).1
  rw [Category.id_comp, Category.assoc]
  have heL_eq : eL.app X ≫ leftEdgePhi G F p I CE = leftEdgeKappa G F p I CE := heL X I CE
  rw [heL_eq, hKappaL0, hcX]
  let isoI : ((G ⋙ F).rightDerived p).obj X ⟶
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).homology p :=
    (I.isoRightDerivedObj (G ⋙ F) p).hom
  let isoL0_hom : (F.rightDerived p).obj (G.obj X) ⟶
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (bicomplexColCycles CE.J 0)).homology p :=
    (L₀.isoRightDerivedObj F p).hom
  let isoL0_inv :
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (bicomplexColCycles CE.J 0)).homology p ⟶
      (F.rightDerived p).obj (G.obj X) :=
    (L₀.isoRightDerivedObj F p).inv
  have hinv : isoL0_inv ≫ isoL0_hom = 𝟙 _ := (L₀.isoRightDerivedObj F p).inv_hom_id
  change (isoI ≫ HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p ≫ isoL0_inv) ≫
      isoL0_hom ≫ HomologicalComplex.homologyMap (totInclCyclesZero F CE.J) p =
    isoI ≫ HomologicalComplex.homologyMap
      (totAug (M := mapBicomplex F CE.J)
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE.ε)
        (mapBicomplex_ε_comp_d F CE)) p
  rw [Category.assoc, Category.assoc, ← Category.assoc isoL0_inv, hinv, Category.id_comp, ← hTotEq]

lemma isIso_injCompNatTrans_app (hAcyc : SendsInjectivesToAcyclics G F) (p : ℕ) (X : A) :
    IsIso ((injCompNatTrans G F p).app X) := by
  let I := injectiveResolution X
  let L := injectiveResolution (G.obj X)
  let E := exactAugOfMapExact G I
  let ψ := descFromExact E L.cocomplex L.injective (resIota L) (resIota_comp_d L) (𝟙 (G.obj X))
  have hψ : E.η ≫ ψ.f 0 = resIota L :=
    (descFromExact_f_zero E L.cocomplex L.injective (resIota L)
      (resIota_comp_d L) (𝟙 (G.obj X))).trans (Category.id_comp _)
  have hH : IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p) :=
    isIso_homologyMap_of_exactAug_acyclic F p E
      (fun k m => by
        have : Injective (I.cocomplex.X k) := I.injective k
        exact hAcyc (I.cocomplex.X k) m)
      L ψ hψ
  dsimp only [injCompNatTrans, injCompAt]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom (I.isoRightDerivedObj (G ⋙ F) p))
    (@IsIso.comp_isIso _ _ _ _ _ _ _ hH (Iso.isIso_inv (L.isoRightDerivedObj F p)))

lemma leftEdge_comp_injComp (hAcyc : SendsInjectivesToAcyclics G F) (p : ℕ)
    (eL : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p) (heL : IsLeftEdge G F p eL) :
    eL ≫ injCompNatTrans G F p = 𝟙 (G ⋙ F.rightDerived p) := by
  have hce := injComp_comp_leftEdge G F hAcyc p eL heL
  ext X
  dsimp only [NatTrans.comp_app, NatTrans.id_app]
  have hcIso : IsIso ((injCompNatTrans G F p).app X) := isIso_injCompNatTrans_app G F hAcyc p X
  have hceX : (injCompNatTrans G F p).app X ≫ eL.app X = 𝟙 _ := congrArg (fun η => η.app X) hce
  have heq : eL.app X = @inv _ _ _ _ ((injCompNatTrans G F p).app X) hcIso :=
    @IsIso.eq_inv_of_hom_inv_id _ _ _ _ ((injCompNatTrans G F p).app X) hcIso (eL.app X) hceX
  rw [heq]
  exact @IsIso.inv_hom_id _ _ _ _ ((injCompNatTrans G F p).app X) hcIso

lemma existsUnique_injComp (hAcyc : SendsInjectivesToAcyclics G F) (p : ℕ)
    (eL : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p) (heL : IsLeftEdge G F p eL) :
    ∃! (c : (G ⋙ F).rightDerived p ⟶ G ⋙ F.rightDerived p),
      IsInjResComparison G F p c ∧
      eL ≫ c = 𝟙 (G ⋙ F.rightDerived p) ∧
      c ≫ eL = 𝟙 ((G ⋙ F).rightDerived p) := by
  refine ⟨injCompNatTrans G F p,
    ⟨injCompNatTrans_isInjResComparison G F p,
      leftEdge_comp_injComp G F hAcyc p eL heL,
      injComp_comp_leftEdge G F hAcyc p eL heL⟩, ?_⟩
  intro c ⟨hc, _, _⟩
  ext X
  let I := injectiveResolution X
  let L := injectiveResolution (G.obj X)
  let ψ := descFromExact (exactAugOfMapExact G I) L.cocomplex L.injective (resIota L)
    (resIota_comp_d L) (𝟙 (G.obj X))
  have hψ : G.map (I.ι.f 0) ≫ ψ.f 0 = L.ι.f 0 :=
    (descFromExact_f_zero (exactAugOfMapExact G I) L.cocomplex L.injective (resIota L)
      (resIota_comp_d L) (𝟙 (G.obj X))).trans (Category.id_comp _)
  exact (hc X I L ψ hψ).trans (injCompNatTrans_isInjResComparison G F p X I L ψ hψ).symm

end ExactGComparison

end Mo398023

/-- Resolution of both questions of MathOverflow 398023. -/
theorem OMA.solution : type_of% @OMA.S_mo_398023.main := by
  intro A B C _ _ _ _ _ _ _ _ G F _ _ _ _ hAcyc
  refine ⟨fun K => ⟨Mo398023.buildCartanEilenberg K⟩,
    fun p => Mo398023.existsUnique_leftEdge G F hAcyc p,
    fun q => Mo398023.existsUnique_rightEdge G F q,
    fun q eR heR X I => Mo398023.rightEdge_eq_exactRightIsoAt G F q eR heR X I,
    fun p eL heL => ⟨fun X I L => Mo398023.exists_injResComparison_map G I L,
      Mo398023.existsUnique_injComp G F hAcyc p eL heL⟩⟩
