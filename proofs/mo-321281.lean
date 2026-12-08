import OMAStatements.S_mo_321281
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.TotalComplexShift
import Mathlib.Algebra.Homology.TotalComplexSymmetry
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Preadditive CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  Opposite TopologicalSpace ZeroObject

namespace OMA.P_mo_321281

universe u

open OMA.S_mo_321281

abbrev Idx (p m : ℕ) : Type :=
  SimplexCategory.mk p ⟶ SimplexCategory.mk m

private instance instFiniteIdx (p m : ℕ) : Finite (Idx p m) :=
  Finite.of_injective (fun α : Idx p m => (α.toOrderHom : Fin (p + 1) → Fin (m + 1)))
    (fun _ _ h => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h))

private noncomputable instance instFintypeIdx (p m : ℕ) : Fintype (Idx p m) :=
  Fintype.ofFinite (Idx p m)

lemma pi_lift_π {C : Type*} [Category* C] {I : Type} {A : C} {F : I → C}
    [HasProduct F] (g : ∀ i, A ⟶ F i) (i : I) :
    Pi.lift g ≫ Pi.π F i = g i := limit.lift_π _ _

lemma pi_lift_π_assoc {C : Type*} [Category* C] {I : Type} {A B : C} {F : I → C}
    [HasProduct F] (g : ∀ i, A ⟶ F i) (i : I) (h : F i ⟶ B) :
    Pi.lift g ≫ Pi.π F i ≫ h = g i ≫ h := by rw [← assoc, pi_lift_π]

lemma sigma_ι_desc {C : Type*} [Category* C] {I : Type} {B : C} {F : I → C}
    [HasCoproduct F] (g : ∀ i, F i ⟶ B) (i : I) :
    Sigma.ι F i ≫ Sigma.desc g = g i := colimit.ι_desc _ _

lemma sigma_ι_desc_assoc {C : Type*} [Category* C] {I : Type} {B D : C} {F : I → C}
    [HasCoproduct F] (g : ∀ i, F i ⟶ B) (i : I) (h : B ⟶ D) :
    Sigma.ι F i ≫ Sigma.desc g ≫ h = g i ≫ h := by rw [← assoc, sigma_ι_desc]

lemma pi_π_eqToHom {C : Type*} [Category* C] {I : Type} (F : I → C) [HasProduct F]
    {i j : I} (h : i = j) :
    Pi.π F i ≫ (eqToHom (by rw [h]) : F i ⟶ F j) = Pi.π F j := by
  subst h; simp

lemma eqToHom_sigma_ι {C : Type*} [Category* C] {I : Type} (F : I → C) [HasCoproduct F]
    {i j : I} (h : i = j) :
    (eqToHom (by rw [h]) : F i ⟶ F j) ≫ Sigma.ι F j = Sigma.ι F i := by
  subst h; simp

lemma sc_exact_of_homotopy {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    (S : ShortComplex 𝒜) (r : S.X₂ ⟶ S.X₁) (s : S.X₃ ⟶ S.X₂)
    (h : r ≫ S.f + S.g ≫ s = 𝟙 S.X₂) : S.Exact := by
  rw [S.exact_iff_exact_up_to_refinements]
  intro A x hx
  refine ⟨A, 𝟙 A, inferInstance, x ≫ r, ?_⟩
  have heq := congrArg (x ≫ ·) h
  simpa only [id_comp, comp_id, comp_add, ← assoc, hx, zero_comp, add_zero] using heq.symm

lemma assoc5 {C : Type*} [Category* C] {X₁ X₂ X₃ X₄ X₅ X₆ : C}
    (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₄) (d : X₄ ⟶ X₅) (e : X₅ ⟶ X₆) :
    (a ≫ b ≫ c) ≫ d ≫ e = a ≫ (b ≫ c ≫ d) ≫ e := by
  simp only [assoc]

lemma injective_of_equiv {C D : Type*} [Category* C] [Category* D]
    (e : C ≌ D) (I : C) [Injective I] : Injective (e.functor.obj I) where
  factors g f _ :=
    ⟨e.counitIso.inv.app _ ≫
        e.functor.map (Injective.factorThru (e.inverse.map g ≫ e.unitIso.inv.app I)
          (e.inverse.map f)),
      by
        have hNf := e.counitIso.inv.naturality f
        have hNg := (e.counitIso.inv.naturality g).symm
        dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hNf hNg
        rw [← assoc, hNf, assoc, ← CategoryTheory.Functor.map_comp,
          Injective.comp_factorThru, CategoryTheory.Functor.map_comp, ← assoc, hNg, assoc,
          e.counitInv_app_functor, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
          CategoryTheory.Functor.map_id]; exact comp_id g⟩

/-! ### Abstract fibered simplicial bar and cobar constructions -/

structure FibData : Type (u + 2) where
  L : ℕ → Type (u + 1)
  cat : ∀ n, Category.{u} (L n)
  ab : ∀ n, Abelian (L n)
  hasProd : ∀ n, HasProducts.{0} (L n)
  hasCoprod : ∀ n, HasCoproducts.{0} (L n)
  enoughInj : ∀ n, EnoughInjectives (L n)
  pb : ∀ {n m : ℕ}, Idx n m → (L n ⥤ L m)
  pf : ∀ {n m : ℕ}, Idx n m → (L m ⥤ L n)
  adj : ∀ {n m : ℕ} (α : Idx n m), pb α ⊣ pf α
  pbAdd : ∀ {n m : ℕ} (α : Idx n m), (pb α).Additive
  pbLim : ∀ {n m : ℕ} (α : Idx n m), PreservesFiniteLimits (pb α)
  pbColim : ∀ {n m : ℕ} (α : Idx n m), PreservesColimitsOfSize.{0, 0} (pb α)
  pfId : ∀ n, pf (𝟙 (SimplexCategory.mk n)) ≅ 𝟭 (L n)
  pfComp : ∀ {n m k : ℕ} (α : Idx n m) (β : Idx m k), pf (α ≫ β) ≅ pf β ⋙ pf α
  pbId : ∀ n, pb (𝟙 (SimplexCategory.mk n)) ≅ 𝟭 (L n)
  pbComp : ∀ {n m k : ℕ} (α : Idx n m) (β : Idx m k), pb (α ≫ β) ≅ pb α ⋙ pb β
  pfComp_id_left : ∀ {n m : ℕ} (α : Idx n m) (F : L m),
    (pfComp (𝟙 (SimplexCategory.mk n)) α).hom.app F ≫ (pfId n).hom.app ((pf α).obj F) =
      eqToHom (congrArg (fun γ => (pf γ).obj F) (id_comp α))
  pfComp_id_right : ∀ {n m : ℕ} (α : Idx n m) (F : L m),
    (pfComp α (𝟙 (SimplexCategory.mk m))).hom.app F ≫ (pf α).map ((pfId m).hom.app F) =
      eqToHom (congrArg (fun γ => (pf γ).obj F) (comp_id α))
  pfComp_assoc : ∀ {n m k l : ℕ} (α : Idx n m) (β : Idx m k) (γ : Idx k l) (F : L l),
    (pfComp (α ≫ β) γ).hom.app F ≫ (pfComp α β).hom.app ((pf γ).obj F) =
      eqToHom (congrArg (fun δ => (pf δ).obj F) (assoc α β γ)) ≫
        (pfComp α (β ≫ γ)).hom.app F ≫ (pf α).map ((pfComp β γ).hom.app F)
  pbId_homEquiv : ∀ (n : ℕ) (E M : L n) (w : E ⟶ M),
    (adj (𝟙 (SimplexCategory.mk n))).homEquiv E M ((pbId n).hom.app E ≫ w) =
      w ≫ (pfId n).inv.app M
  pbComp_homEquiv : ∀ {n m k : ℕ} (α : Idx n m) (β : Idx m k) (E : L n) (M : L k)
    (w : (pb β).obj ((pb α).obj E) ⟶ M),
    (adj (α ≫ β)).homEquiv E M ((pbComp α β).hom.app E ≫ w) =
      ((adj α).comp (adj β)).homEquiv E M w ≫ (pfComp α β).inv.app M

namespace FibData

section

variable {D : FibData.{u}}

instance instCatL (n : ℕ) : Category.{u} (D.L n) := D.cat n
instance instAbL (n : ℕ) : Abelian (D.L n) := D.ab n
instance instHasProdL (n : ℕ) : HasProducts.{0} (D.L n) := D.hasProd n
instance instHasCoprodL (n : ℕ) : HasCoproducts.{0} (D.L n) := D.hasCoprod n
instance instEnoughInjL (n : ℕ) : EnoughInjectives (D.L n) := D.enoughInj n
instance instPbAdd {n m : ℕ} (α : Idx n m) : (D.pb α).Additive := D.pbAdd α
instance instPbLim {n m : ℕ} (α : Idx n m) : PreservesFiniteLimits (D.pb α) := D.pbLim α
instance instPbColim {n m : ℕ} (α : Idx n m) :
    PreservesColimitsOfSize.{0, 0} (D.pb α) := D.pbColim α

structure Plus (D : FibData.{u}) : Type (u + 1) where
  obj : (n : ℕ) → D.L n
  map : {n m : ℕ} → (α : Idx n m) → (D.pb α).obj (obj n) ⟶ obj m
  map_id : ∀ n : ℕ, map (𝟙 (SimplexCategory.mk n)) = (D.pbId n).hom.app (obj n)
  map_comp : ∀ {n m k : ℕ} (α : Idx n m) (β : Idx m k),
    map (α ≫ β) = (D.pbComp α β).hom.app (obj n) ≫ (D.pb β).map (map α) ≫ map β

def Plus.IsCartesian (F : D.Plus) : Prop :=
  ∀ {n m : ℕ} (α : Idx n m), IsIso (F.map α)

structure PlusHom (F₁ F₂ : D.Plus) : Type u where
  app : (n : ℕ) → F₁.obj n ⟶ F₂.obj n
  naturality : ∀ {n m : ℕ} (α : Idx n m),
    (D.pb α).map (app n) ≫ F₂.map α = F₁.map α ≫ app m

structure Rev (D : FibData.{u}) : Type (u + 1) where
  obj : (n : ℕ) → D.L n
  map : {n m : ℕ} → (α : Idx n m) → obj m ⟶ (D.pb α).obj (obj n)
  map_id : ∀ n : ℕ, map (𝟙 (SimplexCategory.mk n)) = (D.pbId n).inv.app (obj n)
  map_comp : ∀ {n m k : ℕ} (α : Idx n m) (β : Idx m k),
    map (α ≫ β) = map β ≫ (D.pb β).map (map α) ≫ (D.pbComp α β).inv.app (obj n)

def Rev.IsCartesian (F : D.Rev) : Prop :=
  ∀ {n m : ℕ} (α : Idx n m), IsIso (F.map α)

structure RevHom (F₁ F₂ : D.Rev) : Type u where
  app : (n : ℕ) → F₁.obj n ⟶ F₂.obj n
  naturality : ∀ {n m : ℕ} (α : Idx n m),
    app m ≫ F₂.map α = F₁.map α ≫ (D.pb α).map (app n)

lemma plusHom_ext' {F₁ F₂ : D.Plus} {f g : PlusHom F₁ F₂} (h : ∀ n, f.app n = g.app n) :
    f = g := by
  cases f; cases g; simp only [PlusHom.mk.injEq]; exact funext h

lemma revHom_ext' {F₁ F₂ : D.Rev} {f g : RevHom F₁ F₂} (h : ∀ n, f.app n = g.app n) :
    f = g := by
  cases f; cases g; simp only [RevHom.mk.injEq]; exact funext h

instance instCategoryPlus : Category.{u} D.Plus where
  Hom := PlusHom
  id F := { app := fun n => 𝟙 (F.obj n), naturality := fun _ => by simp }
  comp f g :=
    { app := fun n => f.app n ≫ g.app n
      naturality := fun α => by
        rw [CategoryTheory.Functor.map_comp, assoc, g.naturality, ← assoc, f.naturality, assoc] }
  id_comp _ := plusHom_ext' fun _ => id_comp _
  comp_id _ := plusHom_ext' fun _ => comp_id _
  assoc _ _ _ := plusHom_ext' fun _ => assoc _ _ _

instance instCategoryRev : Category.{u} D.Rev where
  Hom := RevHom
  id F := { app := fun n => 𝟙 (F.obj n), naturality := fun _ => by simp }
  comp f g :=
    { app := fun n => f.app n ≫ g.app n
      naturality := fun α => by
        rw [assoc, g.naturality, ← assoc, f.naturality, assoc, CategoryTheory.Functor.map_comp] }
  id_comp _ := revHom_ext' fun _ => id_comp _
  comp_id _ := revHom_ext' fun _ => comp_id _
  assoc _ _ _ := revHom_ext' fun _ => assoc _ _ _

lemma simHom_ext {F₁ F₂ : D.Plus} {f g : F₁ ⟶ F₂} (h : ∀ n, f.app n = g.app n) : f = g :=
  plusHom_ext' h

lemma revHom_ext {F₁ F₂ : D.Rev} {f g : F₁ ⟶ F₂} (h : ∀ n, f.app n = g.app n) : f = g :=
  revHom_ext' h

instance instPreadditivePlus : Preadditive D.Plus where
  homGroup F₁ F₂ :=
    { zero := { app := fun _ => 0, naturality := fun _ => by simp }
      add := fun f g =>
        { app := fun n => f.app n + g.app n
          naturality := fun α => by simp [f.naturality α, g.naturality α] }
      neg := fun f =>
        { app := fun n => -f.app n, naturality := fun α => by simp [f.naturality α] }
      sub := fun f g =>
        { app := fun n => f.app n - g.app n
          naturality := fun α => by simp [f.naturality α, g.naturality α] }
      nsmul := fun k f =>
        { app := fun n => k • f.app n, naturality := fun α => by simp [f.naturality α] }
      zsmul := fun k f =>
        { app := fun n => k • f.app n, naturality := fun α => by simp [f.naturality α] }
      add_assoc := fun _ _ _ => simHom_ext fun _ => add_assoc _ _ _
      zero_add := fun _ => simHom_ext fun _ => zero_add _
      add_zero := fun _ => simHom_ext fun _ => add_zero _
      neg_add_cancel := fun _ => simHom_ext fun _ => neg_add_cancel _
      add_comm := fun _ _ => simHom_ext fun _ => add_comm _ _
      sub_eq_add_neg := fun _ _ => simHom_ext fun _ => sub_eq_add_neg _ _
      nsmul_zero := fun _ => simHom_ext fun _ => zero_nsmul _
      nsmul_succ := fun _ _ => simHom_ext fun _ => succ_nsmul _ _
      zsmul_zero' := fun _ => simHom_ext fun _ => zero_zsmul _
      zsmul_succ' := fun k f => simHom_ext fun n => SubNegMonoid.zsmul_succ' k (f.app n)
      zsmul_neg' := fun k f => simHom_ext fun n => SubNegMonoid.zsmul_neg' k (f.app n) }
  add_comp _ _ _ _ _ _ := simHom_ext fun _ => add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := simHom_ext fun _ => comp_add _ _ _ _ _ _

instance instPreadditiveRev : Preadditive D.Rev where
  homGroup F₁ F₂ :=
    { zero := { app := fun _ => 0, naturality := fun _ => by simp }
      add := fun f g =>
        { app := fun n => f.app n + g.app n
          naturality := fun α => by simp [f.naturality α, g.naturality α] }
      neg := fun f =>
        { app := fun n => -f.app n, naturality := fun α => by simp [f.naturality α] }
      sub := fun f g =>
        { app := fun n => f.app n - g.app n
          naturality := fun α => by simp [f.naturality α, g.naturality α] }
      nsmul := fun k f =>
        { app := fun n => k • f.app n, naturality := fun α => by simp [f.naturality α] }
      zsmul := fun k f =>
        { app := fun n => k • f.app n, naturality := fun α => by simp [f.naturality α] }
      add_assoc := fun _ _ _ => revHom_ext fun _ => add_assoc _ _ _
      zero_add := fun _ => revHom_ext fun _ => zero_add _
      add_zero := fun _ => revHom_ext fun _ => add_zero _
      neg_add_cancel := fun _ => revHom_ext fun _ => neg_add_cancel _
      add_comm := fun _ _ => revHom_ext fun _ => add_comm _ _
      sub_eq_add_neg := fun _ _ => revHom_ext fun _ => sub_eq_add_neg _ _
      nsmul_zero := fun _ => revHom_ext fun _ => zero_nsmul _
      nsmul_succ := fun _ _ => revHom_ext fun _ => succ_nsmul _ _
      zsmul_zero' := fun _ => revHom_ext fun _ => zero_zsmul _
      zsmul_succ' := fun k f => revHom_ext fun n => SubNegMonoid.zsmul_succ' k (f.app n)
      zsmul_neg' := fun k f => revHom_ext fun n => SubNegMonoid.zsmul_neg' k (f.app n) }
  add_comp _ _ _ _ _ _ := revHom_ext fun _ => add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := revHom_ext fun _ => comp_add _ _ _ _ _ _

lemma sim_id_app (F : D.Plus) (n : ℕ) : (𝟙 F : F ⟶ F).app n = 𝟙 (F.obj n) := rfl
lemma sim_comp_app {F₁ F₂ F₃ : D.Plus} (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃) (n : ℕ) :
    (f ≫ g).app n = f.app n ≫ g.app n := rfl
lemma sim_zero_app (F₁ F₂ : D.Plus) (n : ℕ) : (0 : F₁ ⟶ F₂).app n = 0 := rfl
lemma sim_add_app {F₁ F₂ : D.Plus} (f g : F₁ ⟶ F₂) (n : ℕ) :
    (f + g).app n = f.app n + g.app n := rfl
lemma sim_zsmul_app {F₁ F₂ : D.Plus} (k : ℤ) (f : F₁ ⟶ F₂) (n : ℕ) :
    (k • f).app n = k • f.app n := rfl
lemma rev_id_app (F : D.Rev) (n : ℕ) : (𝟙 F : F ⟶ F).app n = 𝟙 (F.obj n) := rfl
lemma rev_comp_app {F₁ F₂ F₃ : D.Rev} (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃) (n : ℕ) :
    (f ≫ g).app n = f.app n ≫ g.app n := rfl
lemma rev_zero_app (F₁ F₂ : D.Rev) (n : ℕ) : (0 : F₁ ⟶ F₂).app n = 0 := rfl
lemma rev_add_app {F₁ F₂ : D.Rev} (f g : F₁ ⟶ F₂) (n : ℕ) :
    (f + g).app n = f.app n + g.app n := rfl
lemma rev_zsmul_app {F₁ F₂ : D.Rev} (k : ℤ) (f : F₁ ⟶ F₂) (n : ℕ) :
    (k • f).app n = k • f.app n := rfl

def evalPlus (D : FibData.{u}) (n : ℕ) : D.Plus ⥤ D.L n where
  obj F := F.obj n
  map f := f.app n

def evalRev (D : FibData.{u}) (n : ℕ) : D.Rev ⥤ D.L n where
  obj F := F.obj n
  map f := f.app n

instance instAdditiveEvalPlus (n : ℕ) : (D.evalPlus n).Additive where
instance instAdditiveEvalRev (n : ℕ) : (D.evalRev n).Additive where

lemma mono_sim_of_app {F₁ F₂ : D.Plus} (f : F₁ ⟶ F₂) (h : ∀ n, Mono (f.app n)) : Mono f :=
  ⟨fun _ _ hgh => simHom_ext fun n => (cancel_mono (f.app n)).mp (congrArg (·.app n) hgh)⟩

lemma mono_plus_app {F₁ F₂ : D.Plus} (f : F₁ ⟶ F₂) [Mono f] (p : ℕ) :
    Mono (f.app p) := by
  let K : D.Plus :=
    { obj := fun n => kernel (f.app n)
      map := fun {n m} α => kernel.lift (f.app m)
        ((D.pb α).map (kernel.ι (f.app n)) ≫ F₁.map α)
        (by rw [assoc, ← f.naturality, ← CategoryTheory.Functor.map_comp_assoc,
              kernel.condition, CategoryTheory.Functor.map_zero, zero_comp])
      map_id := fun n => equalizer.hom_ext (by
        rw [kernel.lift_ι, F₁.map_id]; exact (D.pbId n).hom.naturality (kernel.ι (f.app n)))
      map_comp := fun {n m k} α β => equalizer.hom_ext (by
        simp only [assoc, kernel.lift_ι, F₁.map_comp,
          ← CategoryTheory.Functor.map_comp_assoc]
        have hN := ((D.pbComp α β).hom.naturality (kernel.ι (f.app n))).symm
        dsimp only [Functor.comp_obj, Functor.comp_map] at hN
        rw [CategoryTheory.Functor.map_comp, assoc, reassoc_of% hN]) }
  let ιK : K ⟶ F₁ :=
    { app := fun n => kernel.ι (f.app n), naturality := fun _ => (kernel.lift_ι _ _ _).symm }
  have h0 : ιK = 0 := (cancel_mono f).mp
    (simHom_ext fun n => (kernel.condition (f.app n)).trans zero_comp.symm)
  refine ⟨fun g₁ g₂ hgh => sub_eq_zero.mp ?_⟩
  rw [← kernel.lift_ι (f.app p) (g₁ - g₂) (by rw [sub_comp, hgh, sub_self]),
    show kernel.ι (f.app p) = 0 from congrArg (·.app p) h0, comp_zero]

lemma mono_rev_app {F₁ F₂ : D.Rev} (f : F₁ ⟶ F₂) [Mono f] (p : ℕ) : Mono (f.app p) := by
  have hι : ∀ {n m : ℕ} (α : Idx n m), Mono ((D.pb α).map (kernel.ι (f.app n))) :=
    fun {n _} α => (D.pb α).map_mono (kernel.ι (f.app n))
  let kMap : ∀ {n m : ℕ} (α : Idx n m),
      kernel (f.app m) ⟶ (D.pb α).obj (kernel (f.app n)) := fun {n m} α =>
    kernel.lift ((D.pb α).map (f.app n)) (kernel.ι (f.app m) ≫ F₁.map α)
      (by rw [assoc, ← f.naturality, ← assoc, kernel.condition, zero_comp]) ≫
      (PreservesKernel.iso (D.pb α) (f.app n)).inv
  have hkMap : ∀ {n m : ℕ} (α : Idx n m),
      kMap α ≫ (D.pb α).map (kernel.ι (f.app n)) = kernel.ι (f.app m) ≫ F₁.map α :=
    fun α => by simp [kMap]
  let K : D.Rev :=
    { obj := fun n => kernel (f.app n)
      map := fun α => kMap α
      map_id := fun n => by
        have := hι (𝟙 (SimplexCategory.mk n))
        rw [← cancel_mono ((D.pb (𝟙 (SimplexCategory.mk n))).map (kernel.ι (f.app n))),
          hkMap, F₁.map_id]
        exact (D.pbId n).inv.naturality (kernel.ι (f.app n))
      map_comp := fun {n m k} α β => by
        have := hι (α ≫ β)
        rw [← cancel_mono ((D.pb (α ≫ β)).map (kernel.ι (f.app n))), hkMap, F₁.map_comp]
        have hN := (D.pbComp α β).inv.naturality (kernel.ι (f.app n))
        dsimp only [Functor.comp_obj, Functor.comp_map] at hN
        symm
        calc (kMap β ≫ (D.pb β).map (kMap α) ≫ (D.pbComp α β).inv.app _) ≫
              (D.pb (α ≫ β)).map (kernel.ι (f.app n))
            = kMap β ≫ (D.pb β).map (kMap α) ≫ (D.pbComp α β).inv.app _ ≫
                (D.pb (α ≫ β)).map (kernel.ι (f.app n)) := by simp only [assoc]
          _ = kMap β ≫ ((D.pb β).map (kMap α) ≫
                (D.pb β).map ((D.pb α).map (kernel.ι (f.app n)))) ≫
                (D.pbComp α β).inv.app (F₁.obj n) := by rw [← hN]; simp only [kMap, assoc]
          _ = (kMap β ≫ (D.pb β).map (kernel.ι (f.app m))) ≫ (D.pb β).map (F₁.map α) ≫
                (D.pbComp α β).inv.app (F₁.obj n) := by
              rw [← CategoryTheory.Functor.map_comp, hkMap, CategoryTheory.Functor.map_comp]
              simp only [assoc]
          _ = kernel.ι (f.app k) ≫ F₁.map β ≫ (D.pb β).map (F₁.map α) ≫
                (D.pbComp α β).inv.app (F₁.obj n) := by rw [hkMap, assoc] }
  let ιK : K ⟶ F₁ :=
    { app := fun n => kernel.ι (f.app n), naturality := fun α => (hkMap α).symm }
  have h0 : ιK = 0 := (cancel_mono f).mp
    (revHom_ext fun n => (kernel.condition (f.app n)).trans zero_comp.symm)
  refine ⟨fun g₁ g₂ hgh => sub_eq_zero.mp ?_⟩
  rw [← kernel.lift_ι (f.app p) (g₁ - g₂) (by rw [sub_comp, hgh, sub_self]),
    show kernel.ι (f.app p) = 0 from congrArg (·.app p) h0, comp_zero]

lemma adj_eqToHom_homEquiv {n m : ℕ} {α β : Idx n m} (h : α = β)
    (E : D.L n) (M : D.L m) (w : (D.pb β).obj E ⟶ M) :
    (D.adj α).homEquiv E M
      ((eqToHom (by rw [h]) : (D.pb α).obj E ⟶ (D.pb β).obj E) ≫ w) =
      (D.adj β).homEquiv E M w ≫
        (eqToHom (by rw [h]) : (D.pf β).obj M ⟶
          (D.pf α).obj M) := by
  subst h; simp

lemma adj_homEquiv_map {n m : ℕ} (α : Idx n m) {E₁ E₂ : D.L n}
    (u : E₁ ⟶ E₂) :
    (D.adj α).homEquiv E₁ ((D.pb α).obj E₂)
      ((D.pb α).map u) =
      u ≫ (D.adj α).unit.app E₂ := by
  rw [Adjunction.homEquiv_unit]
  exact ((D.adj α).unit.naturality u).symm

lemma pbComp_id_left {n m : ℕ} (α : Idx n m) (E : D.L n) :
    (D.pbComp (𝟙 (SimplexCategory.mk n)) α).hom.app E ≫
      (D.pb α).map ((D.pbId n).hom.app E) =
      eqToHom (congrArg (fun γ => (D.pb γ).obj E) (id_comp α)) := by
  set M := (D.pb α).obj E
  apply ((D.adj (𝟙 _ ≫ α)).homEquiv E M).injective
  have hA : (D.adj α).homEquiv _ M
      ((D.pb α).map ((D.pbId n).hom.app E)) =
      (D.pbId n).hom.app E ≫ (D.adj α).unit.app E :=
    adj_homEquiv_map α ((D.pbId n).hom.app E)
  rw [D.pbComp_homEquiv, Adjunction.comp_homEquiv, Equiv.coe_trans, Function.comp_apply,
    hA, D.pbId_homEquiv,
    ← comp_id (eqToHom _), adj_eqToHom_homEquiv (id_comp α) E M (𝟙 M),
    Adjunction.homEquiv_id,
    ← cancel_mono ((D.pfComp (𝟙 _) α).hom.app M),
    ← cancel_mono ((D.pfId n).hom.app ((D.pf α).obj M))]
  simp only [assoc, Iso.inv_hom_id_app, comp_id]
  congr 1
  rw [D.pfComp_id_left, eqToHom_trans, eqToHom_refl]; rfl

lemma pbComp_id_right {n m : ℕ} (α : Idx n m) (E : D.L n) :
    (D.pbComp α (𝟙 (SimplexCategory.mk m))).hom.app E ≫
      (D.pbId m).hom.app ((D.pb α).obj E) =
      eqToHom (congrArg (fun γ => (D.pb γ).obj E) (comp_id α)) := by
  set M := (D.pb α).obj E
  apply ((D.adj (α ≫ 𝟙 _)).homEquiv E M).injective
  have hId : (D.adj (𝟙 _)).homEquiv M M ((D.pbId m).hom.app M) =
      (D.pfId m).inv.app M :=
    (congrArg _ (comp_id _).symm).trans
      ((D.pbId_homEquiv m M M (𝟙 M)).trans (id_comp _))
  have hR : (D.adj (α ≫ 𝟙 _)).homEquiv E M
      (eqToHom (congrArg (fun γ => (D.pb γ).obj E) (comp_id α))) =
      (D.adj α).unit.app E ≫
        (eqToHom (by rw [comp_id]) : (D.pf α).obj M ⟶
          (D.pf (α ≫ 𝟙 _)).obj M) := by
    have := adj_eqToHom_homEquiv (comp_id α) E M (𝟙 M)
    rw [Adjunction.homEquiv_id] at this
    exact (congrArg _ (comp_id _).symm).trans this
  rw [hR, D.pbComp_homEquiv, Adjunction.comp_homEquiv, Equiv.coe_trans, Function.comp_apply, hId,
    Adjunction.homEquiv_unit,
    ← cancel_mono ((D.pfComp α (𝟙 _)).hom.app M),
    ← cancel_mono ((D.pf α).map ((D.pfId m).hom.app M))]
  simp only [assoc, Iso.inv_hom_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app]
  dsimp only [Functor.id_obj]
  rw [CategoryTheory.Functor.map_id]
  congr 1; symm
  refine (congrArg (_ ≫ ·) (D.pfComp_id_right α M)).trans ?_
  simp

lemma pbComp_assoc {n m k l : ℕ} (α : Idx n m) (β : Idx m k) (γ : Idx k l)
    (E : D.L n) :
    (D.pbComp (α ≫ β) γ).hom.app E ≫
      (D.pb γ).map ((D.pbComp α β).hom.app E) =
      (eqToHom (by rw [assoc]) : (D.pb ((α ≫ β) ≫ γ)).obj E ⟶
        (D.pb (α ≫ β ≫ γ)).obj E) ≫
        (D.pbComp α (β ≫ γ)).hom.app E ≫
        (D.pbComp β γ).hom.app ((D.pb α).obj E) := by
  set M := (D.pb γ).obj ((D.pb β).obj ((D.pb α).obj E))
  apply ((D.adj ((α ≫ β) ≫ γ)).homEquiv E M).injective
  have hBC : (D.adj (β ≫ γ)).homEquiv ((D.pb α).obj E) M
      ((D.pbComp β γ).hom.app ((D.pb α).obj E)) =
      ((D.adj β).comp (D.adj γ)).homEquiv _ M (𝟙 M) ≫
        (D.pfComp β γ).inv.app M := by
    exact (congrArg _ (comp_id _).symm).trans
      (D.pbComp_homEquiv β γ ((D.pb α).obj E) M (𝟙 M))
  have hG : (D.adj γ).homEquiv ((D.pb (α ≫ β)).obj E) M
      ((D.pb γ).map ((D.pbComp α β).hom.app E)) =
      (D.pbComp α β).hom.app E ≫ (D.adj γ).unit.app _ :=
    adj_homEquiv_map γ ((D.pbComp α β).hom.app E)
  rw [D.pbComp_homEquiv, Adjunction.comp_homEquiv, Equiv.coe_trans, Function.comp_apply, hG,
    D.pbComp_homEquiv, Adjunction.comp_homEquiv, Equiv.coe_trans, Function.comp_apply,
    adj_eqToHom_homEquiv (assoc α β γ),
    D.pbComp_homEquiv, Adjunction.comp_homEquiv, Equiv.coe_trans, Function.comp_apply, hBC,
    Adjunction.comp_homEquiv, Equiv.coe_trans, Function.comp_apply]
  simp only [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, assoc]
  rw [← cancel_mono ((D.pfComp (α ≫ β) γ).hom.app M),
    ← cancel_mono ((D.pfComp α β).hom.app ((D.pf γ).obj M))]
  simp only [assoc,  Iso.inv_hom_id_app, comp_id]
  have hTail : (D.pf α).map
        ((D.pfComp β γ).inv.app M) ≫
      (D.pfComp α (β ≫ γ)).inv.app M ≫
      (eqToHom (by rw [assoc]) : (D.pf (α ≫ β ≫ γ)).obj M ⟶
        (D.pf ((α ≫ β) ≫ γ)).obj M) ≫
      (D.pfComp (α ≫ β) γ).hom.app M ≫
      (D.pfComp α β).hom.app ((D.pf γ).obj M) = 𝟙 _ := by
    rw [D.pfComp_assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp,
      Iso.inv_hom_id_app_assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
  rw [hTail, comp_id]
  have hId : (D.pf α).map ((D.pf β).map
      ((D.pf γ).map (𝟙 M))) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  rw [hId]; congr 2; exact (comp_id _).symm

lemma adj_unit_map_counit {n m : ℕ} (α : Idx n m)
    {A : D.L n} {B : D.L m}
    (w : A ⟶ (D.pf α).obj B) :
    (D.adj α).unit.app A ≫
      (D.pf α).map
        ((D.pb α).map w ≫ (D.adj α).counit.app B) = w := by
  have hN := (D.adj α).unit.naturality w
  dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hN
  rw [CategoryTheory.Functor.map_comp, ← assoc, ← hN, assoc,
    (D.adj α).right_triangle_components, comp_id]

lemma adj_unit_map_counit_assoc {n m : ℕ} (α : Idx n m)
    {A : D.L n} {B B' : D.L m}
    (w : A ⟶ (D.pf α).obj B) (v : B ⟶ B') :
    (D.adj α).unit.app A ≫
      (D.pf α).map
        ((D.pb α).map w ≫ (D.adj α).counit.app B ≫ v) =
      w ≫ (D.pf α).map v := by
  rw [← assoc ((D.pb α).map w), CategoryTheory.Functor.map_comp, ← assoc,
    adj_unit_map_counit]

noncomputable def coindPlus (p : ℕ) (J : D.L p) : D.Plus where
  obj m := ∏ᶜ (fun γ : Idx m p => (D.pf γ).obj J)
  map {m m'} β := Pi.lift fun γ' : Idx m' p =>
    (D.pb β).map
      (Pi.π (fun γ : Idx m p => (D.pf γ).obj J) (β ≫ γ') ≫
        (D.pfComp β γ').hom.app J) ≫
      (D.adj β).counit.app ((D.pf γ').obj J)
  map_id m := by
    ext γ
    rw [pi_lift_π]
    apply ((D.adj (𝟙 (SimplexCategory.mk m))).homEquiv _ _).injective
    rw [D.pbId_homEquiv, Adjunction.homEquiv_unit, adj_unit_map_counit,
      ← cancel_mono ((D.pfId m).hom.app ((D.pf γ).obj J)),
      assoc, assoc, Iso.inv_hom_id_app]
    simp only [Functor.id_obj, comp_id, D.pfComp_id_left,
      pi_π_eqToHom (fun δ : Idx m p => (D.pf δ).obj J) (id_comp γ)]
  map_comp {m m' k} β₁ β₂ := by
    ext γ
    rw [assoc, assoc, pi_lift_π]
    apply ((D.adj (β₁ ≫ β₂)).homEquiv _ _).injective
    rw [D.pbComp_homEquiv, Adjunction.comp_homEquiv, Equiv.coe_trans, Function.comp_apply,
      Adjunction.homEquiv_unit, adj_unit_map_counit]
    apply (cancel_mono ((D.pfComp β₁ β₂).hom.app
      ((D.pf γ).obj J))).mp
    simp only [assoc, Iso.inv_hom_id_app, comp_id]
    rw [D.pfComp_assoc, ← assoc, pi_π_eqToHom
      (fun δ : Idx m p => (D.pf δ).obj J) (assoc β₁ β₂ γ)]
    symm
    let u₁ : (D.pb β₁).obj
          (∏ᶜ fun δ : Idx m p => (D.pf δ).obj J) ⟶
        ∏ᶜ fun γ' : Idx m' p => (D.pf γ').obj J :=
      Pi.lift fun γ' : Idx m' p =>
        (D.pb β₁).map
          (Pi.π (fun δ : Idx m p => (D.pf δ).obj J) (β₁ ≫ γ') ≫
            (D.pfComp β₁ γ').hom.app J) ≫
          (D.adj β₁).counit.app ((D.pf γ').obj J)
    have hInner : (D.adj β₂).homEquiv _
        ((D.pf γ).obj J)
        ((D.pb β₂).map u₁ ≫
          (D.pb β₂).map
            (Pi.π (fun δ : Idx m' p => (D.pf δ).obj J) (β₂ ≫ γ) ≫
              (D.pfComp β₂ γ).hom.app J) ≫
          (D.adj β₂).counit.app ((D.pf γ).obj J)) =
        u₁ ≫ Pi.π (fun δ : Idx m' p => (D.pf δ).obj J) (β₂ ≫ γ) ≫
          (D.pfComp β₂ γ).hom.app J := by
      rw [← CategoryTheory.Functor.map_comp_assoc, Adjunction.homEquiv_unit,
        adj_unit_map_counit]
    have hOuter : (D.adj β₁).homEquiv _ _
        (u₁ ≫ Pi.π (fun δ : Idx m' p => (D.pf δ).obj J) (β₂ ≫ γ) ≫
          (D.pfComp β₂ γ).hom.app J) =
        Pi.π (fun δ : Idx m p => (D.pf δ).obj J) (β₁ ≫ β₂ ≫ γ) ≫
          (D.pfComp β₁ (β₂ ≫ γ)).hom.app J ≫
          (D.pf β₁).map ((D.pfComp β₂ γ).hom.app J) := by
      dsimp only [u₁]
      rw [pi_lift_π_assoc, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
        ← assoc, adj_unit_map_counit, assoc]
    have hStep : (D.pb β₂).map u₁ ≫
        (Pi.lift fun γ' : Idx k p =>
          (D.pb β₂).map
            (Pi.π (fun δ : Idx m' p => (D.pf δ).obj J) (β₂ ≫ γ') ≫
              (D.pfComp β₂ γ').hom.app J) ≫
            (D.adj β₂).counit.app ((D.pf γ').obj J)) ≫
        Pi.π (fun δ : Idx k p => (D.pf δ).obj J) γ =
        (D.pb β₂).map u₁ ≫
          (D.pb β₂).map
            (Pi.π (fun δ : Idx m' p => (D.pf δ).obj J) (β₂ ≫ γ) ≫
              (D.pfComp β₂ γ).hom.app J) ≫
          (D.adj β₂).counit.app ((D.pf γ).obj J) := by
      congr 1; exact pi_lift_π _ γ
    exact (congrArg _ (congrArg _ hStep)).trans ((congrArg _ hInner).trans hOuter)

noncomputable def coindPlusEquiv (p : ℕ) (A : D.Plus)
    (J : D.L p) : (A ⟶ coindPlus p J) ≃ (A.obj p ⟶ J) where
  toFun φ := φ.app p ≫
    Pi.π (fun γ : Idx p p => (D.pf γ).obj J) (𝟙 _) ≫
    (D.pfId p).hom.app J
  invFun f :=
    { app := fun m => Pi.lift fun γ : Idx m p =>
        (D.adj γ).homEquiv (A.obj m) J (A.map γ ≫ f)
      naturality := fun {m m'} β => by
        dsimp only [coindPlus]; ext γ'
        rw [assoc, pi_lift_π, ← CategoryTheory.Functor.map_comp_assoc, pi_lift_π_assoc,
          assoc, pi_lift_π]
        apply ((D.adj β).homEquiv _ _).injective
        rw [Adjunction.homEquiv_unit, adj_unit_map_counit, A.map_comp β γ',
          assoc, D.pbComp_homEquiv, Adjunction.comp_homEquiv, Equiv.coe_trans,
          Function.comp_apply, assoc, Iso.inv_hom_id_app, comp_id]
        congr 1
        simp only [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, assoc]
        exact ((D.adj γ').unit.naturality_assoc (A.map β) _).symm }
  left_inv φ := by
    apply simHom_ext; intro m; dsimp only [coindPlus]; ext γ
    rw [pi_lift_π]
    have hNat := congrArg (· ≫ Pi.π (fun δ : Idx p p => (D.pf δ).obj J) (𝟙 _))
      (φ.naturality γ)
    dsimp only [coindPlus] at hNat
    rw [assoc, pi_lift_π] at hNat
    let w : A.obj m ⟶
        (D.pf γ).obj
          ((D.pf (𝟙 (SimplexCategory.mk p))).obj J) :=
      φ.app m ≫ Pi.π (fun δ : Idx m p => (D.pf δ).obj J) (γ ≫ 𝟙 _) ≫
        (D.pfComp γ (𝟙 _)).hom.app J
    have hArg : A.map γ ≫ φ.app p ≫
          Pi.π (fun δ : Idx p p => (D.pf δ).obj J) (𝟙 _) ≫
          (D.pfId p).hom.app J =
        ((D.pb γ).map w ≫
          (D.adj γ).counit.app ((D.pf (𝟙 _)).obj J)) ≫
          (D.pfId p).hom.app J := by
      have h0 := congrArg (· ≫ (D.pfId p).hom.app J) hNat.symm
      refine Eq.trans ?_ (h0.trans (congrArg (· ≫ (D.pfId p).hom.app J) ?_))
      · simp only [assoc]; rfl
      · dsimp only [w]
        exact (assoc _ _ _).symm.trans
          (congrArg (· ≫ _) ((D.pb γ).map_comp _ _).symm)
    refine (congrArg ((D.adj γ).homEquiv (A.obj m) J) hArg).trans ?_
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, ← assoc,
      adj_unit_map_counit γ w]
    refine (assoc (φ.app m) _ _).trans (congrArg (φ.app m ≫ ·) ((assoc _ _ _).trans ?_))
    change Pi.π (fun δ : Idx m p => (D.pf δ).obj J) (γ ≫ 𝟙 _) ≫
        (D.pfComp γ (𝟙 _)).hom.app J ≫
        (D.pf γ).map ((D.pfId p).hom.app J) =
      Pi.π (fun δ : Idx m p => (D.pf δ).obj J) γ
    rw [D.pfComp_id_right,
      pi_π_eqToHom (fun δ : Idx m p => (D.pf δ).obj J) (comp_id γ)]
  right_inv f := by
    change (Pi.lift fun γ : Idx p p =>
      (D.adj γ).homEquiv (A.obj p) J (A.map γ ≫ f)) ≫
      Pi.π (fun γ : Idx p p => (D.pf γ).obj J) (𝟙 _) ≫
      (D.pfId p).hom.app J = f
    rw [pi_lift_π_assoc, A.map_id, D.pbId_homEquiv, assoc, Iso.inv_hom_id_app]
    exact comp_id f

lemma injective_coindPlus (p : ℕ) (J : D.L p) [Injective J] :
    Injective (coindPlus p J) where
  factors {A B} g f hf := by
    have : Mono (f.app p) := mono_plus_app f p
    refine ⟨(coindPlusEquiv p B J).symm (Injective.factorThru (coindPlusEquiv p A J g) (f.app p)),
      (coindPlusEquiv p A J).injective ?_⟩
    have hN : ∀ (u : B ⟶ coindPlus p J),
        coindPlusEquiv p A J (f ≫ u) = f.app p ≫ coindPlusEquiv p B J u := fun _ => by
      simp only [coindPlusEquiv, Equiv.coe_fn_mk, sim_comp_app, assoc]
    rw [hN, Equiv.apply_symm_apply, Injective.comp_factorThru]

noncomputable def prodPlus (B : ℕ → D.Plus) : D.Plus where
  obj m := ∏ᶜ (fun p : ℕ => (B p).obj m)
  map {m m'} β := Pi.lift fun p : ℕ =>
    (D.pb β).map (Pi.π (fun q : ℕ => (B q).obj m) p) ≫ (B p).map β
  map_id m := by
    ext p; rw [pi_lift_π, (B p).map_id]; exact (D.pbId m).hom.naturality _
  map_comp {m m' k} β₁ β₂ := by
    ext p
    simp only [assoc, pi_lift_π, (B p).map_comp,
      ← CategoryTheory.Functor.map_comp_assoc]
    have hN := (D.pbComp β₁ β₂).hom.naturality
      (Pi.π (fun q : ℕ => (B q).obj m) p)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hN
    rw [reassoc_of% hN, CategoryTheory.Functor.map_comp, assoc]

lemma injective_prodPlus (B : ℕ → D.Plus) [∀ p, Injective (B p)] :
    Injective (prodPlus B) where
  factors {X₁ X₂} g f _ := by
    let gp : ∀ p, X₁ ⟶ B p := fun p =>
      { app := fun m => g.app m ≫ Pi.π (fun q : ℕ => (B q).obj m) p
        naturality := fun {m m'} α => by
          have hgn := congrArg (· ≫ Pi.π (fun q : ℕ => (B q).obj m') p) (g.naturality α)
          dsimp only [prodPlus] at hgn
          rw [assoc, pi_lift_π] at hgn
          exact (CategoryTheory.Functor.map_comp_assoc _ _ _ _).trans (hgn.trans (assoc _ _ _)) }
    let hp : ∀ p, X₂ ⟶ B p := fun p => Injective.factorThru (gp p) f
    refine ⟨{ app := fun m => Pi.lift fun p => (hp p).app m
              naturality := fun α => by
                dsimp [prodPlus]; ext p
                simp only [assoc, pi_lift_π,
                  ← CategoryTheory.Functor.map_comp_assoc, (hp p).naturality] }, ?_⟩
    apply simHom_ext; intro m; dsimp [prodPlus]; ext p
    simp only [sim_comp_app, assoc, pi_lift_π]
    exact congrArg (·.app m) (Injective.comp_factorThru (gp p) f)

noncomputable instance instEnoughInjectivesSimplicialSheaf :
    EnoughInjectives (D.Plus) where
  presentation A := by
    let J : ∀ p, D.L p := fun p => Injective.under (A.obj p)
    let ι : ∀ p, A.obj p ⟶ J p := fun p => Injective.ι (A.obj p)
    let B : ℕ → D.Plus := fun p => coindPlus p (J p)
    have : ∀ p, Injective (B p) := fun p => injective_coindPlus p (J p)
    let gp : ∀ p, A ⟶ B p := fun p => (coindPlusEquiv p A (J p)).symm (ι p)
    let u : A ⟶ prodPlus B :=
      { app := fun m => Pi.lift fun p => (gp p).app m
        naturality := fun α => by
          dsimp [prodPlus]; ext p
          simp only [assoc, pi_lift_π,
            ← CategoryTheory.Functor.map_comp_assoc, (gp p).naturality] }
    have hu : Mono u := mono_sim_of_app u fun m => by
      have hComp : u.app m ≫
          (Pi.π (fun p : ℕ => (B p).obj m) m ≫
            Pi.π (fun γ : Idx m m => (D.pf γ).obj (J m)) (𝟙 _) ≫
            (D.pfId m).hom.app (J m)) = ι m := by
        dsimp only [u, gp, prodPlus]; rw [pi_lift_π_assoc]
        exact (coindPlusEquiv m A (J m)).right_inv (ι m)
      exact @mono_of_mono _ _ _ _ _ (u.app m) _ (hComp.symm ▸ (inferInstance : Mono (ι m)))
    exact ⟨{ J := prodPlus B, injective := injective_prodPlus B, f := u, mono := hu }⟩

/-- Small coproducts (indexed by `Type`) in `D.Rev`. -/
noncomputable instance instHasColimitsOfShapeDiscreteRev (ι : Type) :
    HasColimitsOfShape (Discrete ι) (D.Rev) := by
  refine ⟨fun K => ⟨⟨?_⟩⟩⟩
  let B : ι → D.Rev := fun i => K.obj ⟨i⟩
  let S : D.Rev :=
    { obj := fun m => ∐ (fun i : ι => (B i).obj m)
      map := fun {n m} α => Sigma.desc fun i : ι =>
        (B i).map α ≫ (D.pb α).map (Sigma.ι (fun j : ι => (B j).obj n) i)
      map_id := fun m => by
        ext i; rw [sigma_ι_desc, (B i).map_id]
        exact ((D.pbId m).inv.naturality _).symm
      map_comp := fun {n m k} α β => by
        ext i
        rw [sigma_ι_desc, sigma_ι_desc_assoc, assoc, ← CategoryTheory.Functor.map_comp_assoc,
          sigma_ι_desc, (B i).map_comp]
        have hN := ((D.pbComp α β).inv.naturality
          (Sigma.ι (fun j : ι => (B j).obj n) i)).symm
        dsimp only [Functor.comp_obj, Functor.comp_map] at hN
        simp only [CategoryTheory.Functor.map_comp, assoc, hN] }
  let cc : Cocone K :=
    { pt := S
      ι := Discrete.natTrans fun ⟨i⟩ =>
        { app := fun m => Sigma.ι (fun j : ι => (B j).obj m) i
          naturality := fun α => by simp [S, B] } }
  exact
    { cocone := cc
      isColimit :=
        { desc := fun s =>
            { app := fun m => Sigma.desc fun i : ι => (s.ι.app ⟨i⟩).app m
              naturality := fun α => by
                dsimp [cc, S, B]; ext i
                rw [sigma_ι_desc_assoc, sigma_ι_desc_assoc, assoc ((K.obj ⟨i⟩).map α),
                  ← CategoryTheory.Functor.map_comp, sigma_ι_desc]
                exact (s.ι.app ⟨i⟩).naturality α }
          fac := fun s ⟨i⟩ => revHom_ext fun m => sigma_ι_desc _ i
          uniq := fun s g hg => revHom_ext fun m => by
            dsimp [S]; ext i
            rw [sigma_ι_desc]
            exact congrArg (fun u => u.app m) (hg ⟨i⟩) } }

noncomputable instance instHasCoproductsZeroRev :
    HasCoproducts.{0} (D.Rev) :=
  fun ι => instHasColimitsOfShapeDiscreteRev ι

/-! ### Exact functors `C^p` and `S_p`, adjunction, differentials, and Cartesian acyclicity -/

/-- Exact right adjoint `rFunc p : D.L p ⥤ D.Rev` to `D.evalRev p`. -/
lemma preservesProd_hom_π {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {J : Type} (f : J → C) [HasProduct f] [HasProduct (fun j => G.obj (f j))]
    [PreservesLimit (Discrete.functor f) G] (j : J) :
    (PreservesProduct.iso G f).hom ≫ Pi.π (fun j => G.obj (f j)) j = G.map (Pi.π f j) := by
  simp [PreservesProduct.iso_hom]

lemma preservesProd_inv_map_π {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {J : Type} (f : J → C) [HasProduct f] [HasProduct (fun j => G.obj (f j))]
    [PreservesLimit (Discrete.functor f) G] (j : J) :
    (PreservesProduct.iso G f).inv ≫ G.map (Pi.π f j) = Pi.π (fun j => G.obj (f j)) j := by
  rw [← preservesProd_hom_π, Iso.inv_hom_id_assoc]

lemma ι_preservesCoprod_inv {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {J : Type} (f : J → C) [HasCoproduct f] [HasCoproduct (fun j => G.obj (f j))]
    [PreservesColimit (Discrete.functor f) G] (j : J) :
    Sigma.ι (fun j => G.obj (f j)) j ≫ (PreservesCoproduct.iso G f).inv = G.map (Sigma.ι f j) := by
  simp [PreservesCoproduct.inv_hom]

lemma map_ι_preservesCoprod_hom {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {J : Type} (f : J → C) [HasCoproduct f] [HasCoproduct (fun j => G.obj (f j))]
    [PreservesColimit (Discrete.functor f) G] (j : J) :
    G.map (Sigma.ι f j) ≫ (PreservesCoproduct.iso G f).hom = Sigma.ι (fun j => G.obj (f j)) j := by
  rw [← ι_preservesCoprod_inv, assoc, Iso.inv_hom_id, comp_id]

lemma preservesProd_inv_map_π_assoc {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {J : Type} (f : J → C) [HasProduct f] [HasProduct (fun j => G.obj (f j))]
    [PreservesLimit (Discrete.functor f) G] (j : J) {Z : D} (h : G.obj (f j) ⟶ Z) :
    (PreservesProduct.iso G f).inv ≫ G.map (Pi.π f j) ≫ h =
      Pi.π (fun j => G.obj (f j)) j ≫ h := by
  rw [← assoc, preservesProd_inv_map_π]

lemma ι_preservesCoprod_inv_assoc {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {J : Type} (f : J → C) [HasCoproduct f] [HasCoproduct (fun j => G.obj (f j))]
    [PreservesColimit (Discrete.functor f) G] (j : J) {Z : D} (h : G.obj (∐ f) ⟶ Z) :
    Sigma.ι (fun j => G.obj (f j)) j ≫ (PreservesCoproduct.iso G f).inv ≫ h =
      G.map (Sigma.ι f j) ≫ h := by
  rw [← assoc, ι_preservesCoprod_inv]

lemma map_ι_preservesCoprod_hom_assoc {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {J : Type} (f : J → C) [HasCoproduct f] [HasCoproduct (fun j => G.obj (f j))]
    [PreservesColimit (Discrete.functor f) G] (j : J) {Z : D} (h : (∐ fun j => G.obj (f j)) ⟶ Z) :
    G.map (Sigma.ι f j) ≫ (PreservesCoproduct.iso G f).hom ≫ h =
      Sigma.ι (fun j => G.obj (f j)) j ≫ h := by
  rw [← assoc, map_ι_preservesCoprod_hom]

lemma lift_preservesProd_π {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {J : Type} (f : J → C) [HasProduct f] [HasProduct (fun j => G.obj (f j))]
    [PreservesLimit (Discrete.functor f) G] {A : D} (g : ∀ j, A ⟶ G.obj (f j)) (j : J) :
    Pi.lift g ≫ (PreservesProduct.iso G f).inv ≫ G.map (Pi.π f j) = g j := by
  rw [preservesProd_inv_map_π]; exact limit.lift_π (Fan.mk A g) ⟨j⟩

lemma sigma_ι_map_eq {C : Type*} [Category* C] {J : Type} {f g : J → C}
    [HasCoproduct f] [HasCoproduct g] (u : ∀ j, f j ⟶ g j) (j : J) :
    Sigma.ι f j ≫ Limits.Sigma.map u = u j ≫ Sigma.ι g j := by
  simp

noncomputable def rFunc (p : ℕ) : D.L p ⥤ D.Rev where
  obj E :=
    { obj := fun m => ∏ᶜ (fun α : Idx p m => (D.pb α).obj E)
      map := fun {m m'} β =>
        Pi.lift (fun α : Idx p m =>
          Pi.π (fun γ : Idx p m' => (D.pb γ).obj E) (α ≫ β) ≫
            (D.pbComp α β).hom.app E) ≫
          (PreservesProduct.iso (D.pb β) _).inv
      map_id := fun m => by
        apply (Iso.cancel_iso_hom_right _ _ (PreservesProduct.iso
          (D.pb (𝟙 (SimplexCategory.mk m)))
          (fun α : Idx p m => (D.pb α).obj E))).mp
        ext α
        simp only [assoc, preservesProd_hom_π]
        rw [lift_preservesProd_π,
          ← cancel_mono ((D.pbId m).hom.app _), assoc, assoc,
          (D.pbId m).hom.naturality, Iso.inv_hom_id_app_assoc, Functor.id_map,
          pbComp_id_right, pi_π_eqToHom (fun γ : Idx p m => (D.pb γ).obj E)
            (comp_id α)]
      map_comp := fun {m m' k} β₁ β₂ => by
        apply (Iso.cancel_iso_hom_right _ _ (PreservesProduct.iso
          (D.pb (β₁ ≫ β₂))
          (fun α : Idx p m => (D.pb α).obj E))).mp
        ext α
        simp only [assoc,
          preservesProd_hom_π]
        have hN := ((D.pbComp β₁ β₂).inv.naturality
          (Pi.π (fun γ : Idx p m => (D.pb γ).obj E) α))
        dsimp only [Functor.comp_obj, Functor.comp_map] at hN
        simp only [assoc, ← hN, ← CategoryTheory.Functor.map_comp_assoc]
        rw [lift_preservesProd_π]
        have hIn : (Pi.lift fun α' : Idx p m =>
              Pi.π (fun γ : Idx p m' => (D.pb γ).obj E) (α' ≫ β₁) ≫
                (D.pbComp α' β₁).hom.app E) ≫
              (PreservesProduct.iso (D.pb β₁)
                (fun γ : Idx p m => (D.pb γ).obj E)).inv ≫
              (D.pb β₁).map (Pi.π _ α) =
            Pi.π _ (α ≫ β₁) ≫ (D.pbComp α β₁).hom.app E :=
          lift_preservesProd_π _ _ _ _
        have hOut : (Pi.lift fun α' : Idx p m' =>
              Pi.π (fun γ : Idx p k => (D.pb γ).obj E) (α' ≫ β₂) ≫
                (D.pbComp α' β₂).hom.app E) ≫
              (PreservesProduct.iso (D.pb β₂)
                (fun γ : Idx p m' => (D.pb γ).obj E)).inv ≫
              (D.pb β₂).map (Pi.π _ (α ≫ β₁)) =
            Pi.π _ ((α ≫ β₁) ≫ β₂) ≫ (D.pbComp (α ≫ β₁) β₂).hom.app E :=
          lift_preservesProd_π _ _ _ _
        rw [hIn, CategoryTheory.Functor.map_comp_assoc]
        have hOut' : (Pi.lift fun α' : Idx p m' =>
              Pi.π (fun γ : Idx p k => (D.pb γ).obj E) (α' ≫ β₂) ≫
                (D.pbComp α' β₂).hom.app E) ≫
              (PreservesProduct.iso (D.pb β₂)
                (fun γ : Idx p m' => (D.pb γ).obj E)).inv ≫
              (D.pb β₂).map (Pi.π _ (α ≫ β₁)) ≫
              (D.pb β₂).map ((D.pbComp α β₁).hom.app E) ≫
              (D.pbComp β₁ β₂).inv.app ((D.pb α).obj E) =
            (Pi.π _ ((α ≫ β₁) ≫ β₂) ≫ (D.pbComp (α ≫ β₁) β₂).hom.app E) ≫
              (D.pb β₂).map ((D.pbComp α β₁).hom.app E) ≫
              (D.pbComp β₁ β₂).inv.app ((D.pb α).obj E) := by
          simpa only [assoc] using congrArg (· ≫
            (D.pb β₂).map ((D.pbComp α β₁).hom.app E) ≫
            (D.pbComp β₁ β₂).inv.app ((D.pb α).obj E)) hOut
        rw [hOut', ← cancel_mono ((D.pbComp β₁ β₂).hom.app _)]
        simp only [assoc, Iso.inv_hom_id_app]
        dsimp only [Functor.comp_obj]
        rw [comp_id]
        symm
        rw [pbComp_assoc α β₁ β₂ E, ← assoc,
          pi_π_eqToHom (fun γ : Idx p k => (D.pb γ).obj E) (assoc α β₁ β₂)] }
  map {E₁ E₂} f :=
    { app := fun m => Limits.Pi.map fun α : Idx p m => (D.pb α).map f
      naturality := fun {m m'} β => by
        let eIso := PreservesProduct.iso (D.pb β)
          (fun α : Idx p m => (D.pb α).obj E₂)
        have hHom : ((Limits.Pi.map fun α : Idx p m' => (D.pb α).map f) ≫
            (Pi.lift fun α : Idx p m =>
              Pi.π (fun γ : Idx p m' => (D.pb γ).obj E₂) (α ≫ β) ≫
                (D.pbComp α β).hom.app E₂) ≫ eIso.inv) ≫ eIso.hom =
            (((Pi.lift fun α : Idx p m =>
              Pi.π (fun γ : Idx p m' => (D.pb γ).obj E₁) (α ≫ β) ≫
                (D.pbComp α β).hom.app E₁) ≫
              (PreservesProduct.iso (D.pb β)
                (fun α : Idx p m => (D.pb α).obj E₁)).inv) ≫
              (D.pb β).map
                (Limits.Pi.map fun α : Idx p m => (D.pb α).map f)) ≫ eIso.hom := by
          ext α
          have hLHS : (((Limits.Pi.map fun γ : Idx p m' => (D.pb γ).map f) ≫
              (Pi.lift fun γ : Idx p m =>
                Pi.π (fun δ : Idx p m' => (D.pb δ).obj E₂) (γ ≫ β) ≫
                  (D.pbComp γ β).hom.app E₂) ≫ eIso.inv) ≫ eIso.hom) ≫
              Pi.π (fun γ : Idx p m =>
                (D.pb β).obj ((D.pb γ).obj E₂)) α =
              Pi.π (fun δ : Idx p m' => (D.pb δ).obj E₁) (α ≫ β) ≫
                (D.pb (α ≫ β)).map f ≫
                (D.pbComp α β).hom.app E₂ := by
            have hLp := lift_preservesProd_π (D.pb β)
              (fun γ : Idx p m => (D.pb γ).obj E₂)
              (fun γ : Idx p m => Pi.π (fun δ : Idx p m' => (D.pb δ).obj E₂)
                (γ ≫ β) ≫ (D.pbComp γ β).hom.app E₂) α
            dsimp only [eIso]
            simp only [assoc, preservesProd_hom_π]
            refine (congrArg ((Limits.Pi.map fun γ : Idx p m' =>
              (D.pb γ).map f) ≫ ·) hLp).trans ?_
            rw [Limits.Pi.map_π_assoc]
          have hRHS : ((((Pi.lift fun γ : Idx p m =>
                Pi.π (fun δ : Idx p m' => (D.pb δ).obj E₁) (γ ≫ β) ≫
                  (D.pbComp γ β).hom.app E₁) ≫
                (PreservesProduct.iso (D.pb β)
                  (fun γ : Idx p m => (D.pb γ).obj E₁)).inv) ≫
                (D.pb β).map
                  (Limits.Pi.map fun γ : Idx p m => (D.pb γ).map f)) ≫ eIso.hom) ≫
              Pi.π (fun γ : Idx p m =>
                (D.pb β).obj ((D.pb γ).obj E₂)) α =
              Pi.π (fun δ : Idx p m' => (D.pb δ).obj E₁) (α ≫ β) ≫
                (D.pbComp α β).hom.app E₁ ≫
                (D.pb β).map ((D.pb α).map f) := by
            have hLp := lift_preservesProd_π (D.pb β)
              (fun γ : Idx p m => (D.pb γ).obj E₁)
              (fun γ : Idx p m => Pi.π (fun δ : Idx p m' => (D.pb δ).obj E₁)
                (γ ≫ β) ≫ (D.pbComp γ β).hom.app E₁) α
            dsimp only [eIso]
            simp only [assoc, preservesProd_hom_π]
            have hMp : (D.pb β).map
                (Limits.Pi.map fun γ : Idx p m => (D.pb γ).map f) ≫
                (D.pb β).map
                  (Pi.π (fun γ : Idx p m => (D.pb γ).obj E₂) α) =
                (D.pb β).map
                  (Pi.π (fun γ : Idx p m => (D.pb γ).obj E₁) α) ≫
                  (D.pb β).map ((D.pb α).map f) := by
              rw [← CategoryTheory.Functor.map_comp, Limits.Pi.map_π,
                CategoryTheory.Functor.map_comp]
            rw [hMp]
            have hEnd := congrArg
              (· ≫ (D.pb β).map ((D.pb α).map f)) hLp
            exact (congrArg (_ ≫ ·) (assoc _ _ _).symm).trans
              ((assoc _ _ _).symm.trans (hEnd.trans (assoc _ _ _)))
          rw [hLHS, hRHS]
          exact congrArg (Pi.π _ (α ≫ β) ≫ ·) ((D.pbComp α β).hom.naturality f)
        simpa only [assoc, eIso.hom_inv_id, comp_id] using congrArg (· ≫ eIso.inv) hHom }
  map_id _ := revHom_ext fun _ => by ext; simp [rev_id_app]
  map_comp _ _ := revHom_ext fun _ => by ext; simp [rev_comp_app]

noncomputable def rAdjEquiv (p : ℕ) (B : D.Rev)
    (E : D.L p) : (B.obj p ⟶ E) ≃ (B ⟶ (rFunc p).obj E) where
  toFun f :=
    { app := fun m => Pi.lift fun α : Idx p m => B.map α ≫ (D.pb α).map f
      naturality := fun {m m'} β => by
        dsimp only [rFunc]
        apply (Iso.cancel_iso_hom_right _ _ (PreservesProduct.iso
          (D.pb β) (fun α : Idx p m => (D.pb α).obj E))).mp
        ext α
        simp only [assoc, preservesProd_hom_π]
        rw [lift_preservesProd_π, pi_lift_π_assoc,
          ← CategoryTheory.Functor.map_comp, pi_lift_π,
          CategoryTheory.Functor.map_comp, B.map_comp]
        have hN := (D.pbComp α β).hom.naturality f
        dsimp only [Functor.comp_obj, Functor.comp_map] at hN
        simp only [assoc, Iso.inv_hom_id_app_assoc, hN] }
  invFun φ := φ.app p ≫
    Pi.π (fun α : Idx p p => (D.pb α).obj E) (𝟙 _) ≫
    (D.pbId p).hom.app E
  left_inv f := by
    change (Pi.lift fun α : Idx p p => B.map α ≫ (D.pb α).map f) ≫
      Pi.π (fun α : Idx p p => (D.pb α).obj E) (𝟙 _) ≫
      (D.pbId p).hom.app E = f
    rw [pi_lift_π_assoc, B.map_id, assoc, (D.pbId p).hom.naturality,
      Iso.inv_hom_id_app_assoc, Functor.id_map]
  right_inv φ := by
    apply revHom_ext; intro m
    apply Limits.limit.hom_ext; rintro ⟨α⟩
    let πp : ((rFunc p).obj E).obj p ⟶ (D.pb (𝟙 _)).obj E :=
      Pi.π (fun δ : Idx p p => (D.pb δ).obj E) (𝟙 _)
    refine (pi_lift_π (fun γ : Idx p m => B.map γ ≫
      (D.pb γ).map (φ.app p ≫ πp ≫ (D.pbId p).hom.app E)) α).trans ?_
    rw [← assoc (φ.app p), CategoryTheory.Functor.map_comp, ← assoc]
    have hNat : B.map α ≫ (D.pb α).map (φ.app p ≫ πp) =
        φ.app m ≫ (Pi.π (fun γ : Idx p m => (D.pb γ).obj E) (𝟙 _ ≫ α) :
          ((rFunc p).obj E).obj m ⟶ _) ≫ (D.pbComp (𝟙 _) α).hom.app E := by
      have h1 := congrArg (· ≫ (D.pb α).map πp) (φ.naturality α).symm
      have hL := lift_preservesProd_π (D.pb α)
        (fun δ : Idx p p => (D.pb δ).obj E)
        (fun δ : Idx p p => Pi.π (fun γ : Idx p m => (D.pb γ).obj E) (δ ≫ α) ≫
          (D.pbComp δ α).hom.app E) (𝟙 _)
      rw [CategoryTheory.Functor.map_comp, ← assoc, h1]
      dsimp only [rFunc, πp]
      exact (assoc _ _ _).trans (congrArg (φ.app m ≫ ·) ((assoc _ _ _).trans hL))
    rw [hNat, assoc]
    refine congrArg (φ.app m ≫ ·) ?_
    refine (assoc _ _ _).trans
      ((congrArg (Pi.π (fun γ : Idx p m => (D.pb γ).obj E) (𝟙 _ ≫ α) ≫ ·)
        (pbComp_id_left α E)).trans
        (pi_π_eqToHom (fun γ : Idx p m => (D.pb γ).obj E) (id_comp α)))

lemma rAdjEquiv_add (p : ℕ) (B : D.Rev) (E : D.L p)
    (f g : B.obj p ⟶ E) : rAdjEquiv p B E (f + g) = rAdjEquiv p B E f + rAdjEquiv p B E g := by
  apply revHom_ext; intro m
  change (Pi.lift fun α : Idx p m => B.map α ≫ (D.pb α).map (f + g)) =
    (Pi.lift fun α : Idx p m => B.map α ≫ (D.pb α).map f) +
    (Pi.lift fun α : Idx p m => B.map α ≫ (D.pb α).map g)
  ext α; simp

lemma rAdjEquiv_naturality (p : ℕ) {B₁ B₂ : D.Rev}
    {E₁ E₂ : D.L p} (u : B₁ ⟶ B₂) (f : B₂.obj p ⟶ E₁) (v : E₁ ⟶ E₂) :
    rAdjEquiv p B₁ E₂ (u.app p ≫ f ≫ v) = u ≫ rAdjEquiv p B₂ E₁ f ≫ (rFunc p).map v := by
  apply revHom_ext; intro m
  apply Limits.limit.hom_ext; rintro ⟨α⟩
  change (Pi.lift fun β : Idx p m => B₁.map β ≫ (D.pb β).map (u.app p ≫ f ≫ v)) ≫
      Pi.π (fun β : Idx p m => (D.pb β).obj E₂) α =
    (u.app m ≫ (Pi.lift fun β : Idx p m => B₂.map β ≫ (D.pb β).map f) ≫
      Limits.Pi.map fun β : Idx p m => (D.pb β).map v) ≫
      Pi.π (fun β : Idx p m => (D.pb β).obj E₂) α
  rw [pi_lift_π, assoc, assoc, Limits.Pi.map_π, pi_lift_π_assoc]
  simp only [CategoryTheory.Functor.map_comp, assoc, reassoc_of% (u.naturality α)]

instance instAdditiveRFunc (p : ℕ) : (rFunc (D := D) p).Additive where
  map_add := fun {_ _ f g} => revHom_ext fun m => by
    change (Limits.Pi.map fun α : Idx p m => (D.pb α).map (f + g)) =
      (Limits.Pi.map fun α : Idx p m => (D.pb α).map f) +
      (Limits.Pi.map fun α : Idx p m => (D.pb α).map g)
    ext; simp

lemma sc_exact_biprod {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    {S₁ S₂ : ShortComplex 𝒜} (h₁ : S₁.Exact) (h₂ : S₂.Exact) :
    (ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g)
      (by ext <;> simp)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A x hx
  have hx₁ : (x ≫ biprod.fst) ≫ S₁.g = 0 := by
    simpa using congrArg (· ≫ biprod.fst) hx
  obtain ⟨A₁, π₁, _, y₁, hy₁⟩ :=
    (S₁.exact_iff_exact_up_to_refinements.mp h₁) (x ≫ biprod.fst) hx₁
  have hx₂ : (π₁ ≫ x ≫ biprod.snd) ≫ S₂.g = 0 := by
    simpa using congrArg (fun u => π₁ ≫ u ≫ biprod.snd) hx
  obtain ⟨A₂, π₂, _, y₂, hy₂⟩ :=
    (S₂.exact_iff_exact_up_to_refinements.mp h₂) (π₁ ≫ x ≫ biprod.snd) hx₂
  refine ⟨A₂, π₂ ≫ π₁, epi_comp _ _, biprod.lift (π₂ ≫ y₁) y₂, ?_⟩
  ext
  · simp only [assoc, biprod.lift_fst_assoc, biprod.map_fst]; rw [← hy₁]
  · simp only [assoc, biprod.lift_snd_assoc, biprod.map_snd]; rw [← hy₂]

lemma biproduct_ι_π_comm {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    [HasFiniteBiproducts 𝒜] {I : Type} [Finite I] {A B : I → 𝒜} (f : ∀ i, A i ⟶ B i)
    (i j : I) :
    biproduct.ι A i ≫ biproduct.π A j ≫ f j = f i ≫ biproduct.ι B i ≫ biproduct.π B j := by
  classical
  by_cases h : i = j
  · cases h; simp
  · rw [← assoc, biproduct.ι_π_ne _ h, biproduct.ι_π_ne _ h, zero_comp, comp_zero]

lemma exact_biproduct_fin_sc {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    [HasFiniteBiproducts 𝒜] : ∀ (n : ℕ) (U : Fin n → ShortComplex 𝒜),
      (∀ k, (U k).Exact) →
      (ShortComplex.mk (biproduct.map fun k => (U k).f)
        (biproduct.map fun k => (U k).g) (by ext k; simp [(U k).zero])).Exact
  | 0, _, _ => by
      apply ShortComplex.exact_of_isZero_X₂
      rw [IsZero.iff_id_eq_zero]; ext ⟨j, hj⟩; exact absurd hj (Nat.not_lt_zero j)
  | n + 1, U, hU => by
      let bFin : ∀ (W : Fin (n + 1) → 𝒜), (W 0 ⊞ ⨁ fun a : Fin n => W a.succ) ≅ ⨁ W :=
        fun W =>
          { hom := biprod.desc (biproduct.ι W 0) (biproduct.desc fun a => biproduct.ι W a.succ)
            inv := biproduct.desc (Fin.cases biprod.inl
              (fun a => biproduct.ι (fun b : Fin n => W b.succ) a ≫ biprod.inr))
            hom_inv_id := by
              ext
              · simp
              · simp
              · simp
              · simp [biproduct.ι_π]
            inv_hom_id := by
              ext j i
              rw [assoc, biproduct.ι_desc_assoc, id_comp]
              refine Fin.cases ?_ (fun a => ?_) i <;> simp }
      refine ShortComplex.exact_of_iso (ShortComplex.isoMk
        (bFin fun k => (U k).X₁) (bFin fun k => (U k).X₂) (bFin fun k => (U k).X₃)
        (by ext j
            · dsimp [bFin]; simp [biproduct_ι_π_comm (fun k => (U k).f)]
            · dsimp [bFin]; simp [biproduct_ι_π_comm (fun k => (U k).f)])
        (by ext j
            · dsimp [bFin]; simp [biproduct_ι_π_comm (fun k => (U k).g)]
            · dsimp [bFin]; simp [biproduct_ι_π_comm (fun k => (U k).g)]))
        (sc_exact_biprod (hU 0) (exact_biproduct_fin_sc n (fun a => U a.succ) fun a => hU a.succ))

lemma exact_biproduct_sc {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    [HasFiniteBiproducts 𝒜] {I : Type} [Finite I]
    (T : I → ShortComplex 𝒜) (hT : ∀ i, (T i).Exact) :
    (ShortComplex.mk (biproduct.map fun i => (T i).f) (biproduct.map fun i => (T i).g)
      (by ext i; simp [(T i).zero])).Exact := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let bIso : ∀ (W : I → 𝒜), (⨁ fun a : Fin n => W (e.symm a)) ≅ ⨁ W := fun W =>
    { hom := biproduct.desc fun a => biproduct.ι W (e.symm a)
      inv := biproduct.lift fun a => biproduct.π W (e.symm a)
      hom_inv_id := by ext a₁ a₂; simp [biproduct.ι_π]
      inv_hom_id := by
        ext i₁ i₂
        obtain ⟨a₂, rfl⟩ := e.symm.surjective i₂
        have hL : biproduct.ι W (e.symm a₂) ≫ biproduct.lift (fun a => biproduct.π W (e.symm a)) =
            biproduct.ι (fun a : Fin n => W (e.symm a)) a₂ := by
          ext a; simp [biproduct.ι_π]
        simp only [assoc, id_comp]
        rw [reassoc_of% hL, biproduct.ι_desc_assoc] }
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk
    (bIso fun i => (T i).X₁) (bIso fun i => (T i).X₂) (bIso fun i => (T i).X₃)
    (by ext i a; dsimp [bIso]; simp [biproduct_ι_π_comm (fun k => (T k).f)])
    (by ext i a; dsimp [bIso]; simp [biproduct_ι_π_comm (fun k => (T k).g)]))
    (exact_biproduct_fin_sc n (fun a => T (e.symm a)) fun a => hT _)

lemma rFunc_map_exact (p : ℕ) (S : ShortComplex (D.L p)) (hS : S.Exact) (m : ℕ) :
    (S.map (rFunc p ⋙ D.evalRev m)).Exact := by
  classical
  have : HasFiniteBiproducts (D.L m) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  let F : Idx p m → D.L p ⥤ D.L m := fun α => D.pb α
  let G' : D.L p ⥤ D.L m :=
    { obj := fun E => ⨁ (fun α : Idx p m => (F α).obj E)
      map := fun f => biproduct.map fun α => (F α).map f }
  let e : rFunc p ⋙ D.evalRev m ≅ G' :=
    NatIso.ofComponents
      (fun E =>
        { hom := biproduct.lift fun α => Pi.π (fun β => (F β).obj E) α
          inv := Pi.lift fun α => biproduct.π (fun β => (F β).obj E) α
          hom_inv_id := by dsimp [rFunc, evalRev, F]; ext; simp
          inv_hom_id := by
            ext a b
            change biproduct.ι (fun γ : Idx p m => (F γ).obj E) b ≫
              ((Pi.lift fun γ => biproduct.π (fun δ : Idx p m => (F δ).obj E) γ) ≫
                biproduct.lift fun γ => Pi.π (fun δ : Idx p m => (F δ).obj E) γ) ≫
              biproduct.π (fun γ : Idx p m => (F γ).obj E) a = _
            simp only [assoc, biproduct.lift_π, pi_lift_π, id_comp] })
      (fun _ => by dsimp [rFunc, evalRev, G', F]; ext; simp)
  have : G'.Additive := ⟨by intro _ _ _ _; dsimp [G']; ext; simp⟩
  exact ShortComplex.exact_of_iso (S.mapNatIso e.symm)
    (exact_biproduct_sc (fun α => S.map (F α)) fun α => hS.map (F α))

lemma injective_rFunc (p : ℕ) (J : D.L p) [Injective J] :
    Injective ((rFunc p).obj J) where
  factors {B₁ B₂} g f _ := by
    have : Mono (f.app p) := mono_rev_app f p
    refine ⟨rAdjEquiv p B₂ J (Injective.factorThru ((rAdjEquiv p B₁ J).symm g) (f.app p)), ?_⟩
    have := rAdjEquiv_naturality p f
      (Injective.factorThru ((rAdjEquiv p B₁ J).symm g) (f.app p)) (𝟙 J)
    simp only [comp_id, CategoryTheory.Functor.map_id, Injective.comp_factorThru,
      Equiv.apply_symm_apply] at this
    exact this.symm

/-- Exact left adjoint `lFunc p : D.L p ⥤ D.Plus` to `D.evalPlus p`. -/
noncomputable def lFunc (p : ℕ) : D.L p ⥤ D.Plus where
  obj E :=
    { obj := fun m => ∐ (fun α : Idx p m => (D.pb α).obj E)
      map := fun {m m'} β =>
        (PreservesCoproduct.iso (D.pb β) _).hom ≫
          Sigma.desc fun α : Idx p m =>
            (D.pbComp α β).inv.app E ≫
              Sigma.ι (fun γ : Idx p m' => (D.pb γ).obj E) (α ≫ β)
      map_id := fun m => by
        apply (Iso.cancel_iso_inv_left (PreservesCoproduct.iso
          (D.pb (𝟙 (SimplexCategory.mk m)))
          (fun α : Idx p m => (D.pb α).obj E)) _ _).mp
        ext α
        simp only [Iso.inv_hom_id_assoc, sigma_ι_desc,
          ι_preservesCoprod_inv_assoc, (D.pbId m).hom.naturality,
          ← cancel_epi ((D.pbComp α (𝟙 _)).hom.app E), Iso.hom_inv_id_app_assoc]
        rw [Functor.id_map, ← assoc, pbComp_id_right,
          eqToHom_sigma_ι (fun γ : Idx p m => (D.pb γ).obj E) (comp_id α)]
      map_comp := fun {m m' k} β₁ β₂ => by
        apply (Iso.cancel_iso_inv_left (PreservesCoproduct.iso
          (D.pb (β₁ ≫ β₂))
          (fun α : Idx p m => (D.pb α).obj E)) _ _).mp
        ext α
        simp only [Iso.inv_hom_id_assoc, sigma_ι_desc,
          ι_preservesCoprod_inv_assoc]
        have hN := (D.pbComp β₁ β₂).hom.naturality
          (Sigma.ι (fun γ : Idx p m => (D.pb γ).obj E) α)
        dsimp only [Functor.comp_obj, Functor.comp_map] at hN
        rw [reassoc_of% hN, ← CategoryTheory.Functor.map_comp_assoc]
        simp only [map_ι_preservesCoprod_hom_assoc, sigma_ι_desc,
          CategoryTheory.Functor.map_comp, assoc, map_ι_preservesCoprod_hom_assoc]
        rw [← cancel_epi ((D.pbComp α (β₁ ≫ β₂)).hom.app E),
          Iso.hom_inv_id_app_assoc]
        have hA := pbComp_assoc α β₁ β₂ E
        rw [← cancel_epi (eqToHom (by rw [← assoc]) :
          (D.pb (α ≫ β₁ ≫ β₂)).obj E ⟶ (D.pb ((α ≫ β₁) ≫ β₂)).obj E),
          eqToHom_trans_assoc, eqToHom_refl, id_comp] at hA
        rw [← reassoc_of% hA, ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id_app,
          CategoryTheory.Functor.map_id, id_comp, Iso.hom_inv_id_app_assoc,
          eqToHom_sigma_ι (fun γ : Idx p k => (D.pb γ).obj E) (assoc α β₁ β₂).symm] }
  map {E₁ E₂} f :=
    { app := fun m => Limits.Sigma.map fun α : Idx p m => (D.pb α).map f
      naturality := fun {m m'} β => by
        have hE : ∀ α : Idx p m,
            (D.pb β).map
              (Sigma.ι (fun γ : Idx p m => (D.pb γ).obj E₁) α) ≫
              ((D.pb β).map
                (Limits.Sigma.map fun γ : Idx p m => (D.pb γ).map f) ≫
                (PreservesCoproduct.iso (D.pb β)
                  (fun γ : Idx p m => (D.pb γ).obj E₂)).hom ≫
                Sigma.desc fun γ : Idx p m => (D.pbComp γ β).inv.app E₂ ≫
                  Sigma.ι (fun δ : Idx p m' => (D.pb δ).obj E₂) (γ ≫ β)) =
            (D.pb β).map
              (Sigma.ι (fun γ : Idx p m => (D.pb γ).obj E₁) α) ≫
              ((PreservesCoproduct.iso (D.pb β)
                  (fun γ : Idx p m => (D.pb γ).obj E₁)).hom ≫
                (Sigma.desc fun γ : Idx p m => (D.pbComp γ β).inv.app E₁ ≫
                  Sigma.ι (fun δ : Idx p m' => (D.pb δ).obj E₁) (γ ≫ β)) ≫
                Limits.Sigma.map fun δ : Idx p m' => (D.pb δ).map f) := fun α => by
          rw [← CategoryTheory.Functor.map_comp_assoc, sigma_ι_map_eq,
            CategoryTheory.Functor.map_comp_assoc, map_ι_preservesCoprod_hom_assoc,
            sigma_ι_desc, map_ι_preservesCoprod_hom_assoc, sigma_ι_desc_assoc, assoc,
            sigma_ι_map_eq]
          have hN := (D.pbComp α β).inv.naturality f
          dsimp only [Functor.comp_obj, Functor.comp_map] at hN
          rw [← reassoc_of% hN]
        let eIso := PreservesCoproduct.iso (D.pb β)
          (fun γ : Idx p m => (D.pb γ).obj E₁)
        have hInv : eIso.inv ≫
            ((D.pb β).map
              (Limits.Sigma.map fun γ : Idx p m => (D.pb γ).map f) ≫
              (PreservesCoproduct.iso (D.pb β)
                (fun γ : Idx p m => (D.pb γ).obj E₂)).hom ≫
              Sigma.desc fun γ : Idx p m => (D.pbComp γ β).inv.app E₂ ≫
                Sigma.ι (fun δ : Idx p m' => (D.pb δ).obj E₂) (γ ≫ β)) =
          eIso.inv ≫
            (eIso.hom ≫
              (Sigma.desc fun γ : Idx p m => (D.pbComp γ β).inv.app E₁ ≫
                Sigma.ι (fun δ : Idx p m' => (D.pb δ).obj E₁) (γ ≫ β)) ≫
              Limits.Sigma.map fun δ : Idx p m' => (D.pb δ).map f) := by
          ext α; rw [ι_preservesCoprod_inv_assoc, ι_preservesCoprod_inv_assoc]; exact hE α
        simpa only [eIso.hom_inv_id_assoc, assoc] using congrArg (eIso.hom ≫ ·) hInv }
  map_id _ := simHom_ext fun _ => by ext; simp [sim_id_app]
  map_comp _ _ := simHom_ext fun _ => by ext; simp [sim_comp_app]

noncomputable def lAdjEquiv (p : ℕ) (E : D.L p)
    (A : D.Plus) : ((lFunc p).obj E ⟶ A) ≃ (E ⟶ A.obj p) where
  toFun ψ := (D.pbId p).inv.app E ≫
    Sigma.ι (fun α : Idx p p => (D.pb α).obj E) (𝟙 _) ≫ ψ.app p
  invFun f :=
    { app := fun m => Sigma.desc fun α : Idx p m => (D.pb α).map f ≫ A.map α
      naturality := fun {m m'} β => by
        dsimp only [lFunc]
        apply (Iso.cancel_iso_inv_left (PreservesCoproduct.iso
          (D.pb β) (fun α : Idx p m => (D.pb α).obj E)) _ _).mp
        ext α
        simp only [assoc, Iso.inv_hom_id_assoc, sigma_ι_desc, sigma_ι_desc_assoc, A.map_comp,
          ι_preservesCoprod_inv_assoc, ← CategoryTheory.Functor.map_comp_assoc]
        have hN := (D.pbComp α β).inv.naturality f
        dsimp only [Functor.comp_obj, Functor.comp_map] at hN
        simp only [CategoryTheory.Functor.map_comp, assoc, ← reassoc_of% hN,
          Iso.inv_hom_id_app_assoc] }
  left_inv ψ := by
    apply simHom_ext; intro m; dsimp [lFunc]; ext α
    simp only [sigma_ι_desc, CategoryTheory.Functor.map_comp, assoc]
    have hNat := congrArg
      ((D.pb α).map
        (Sigma.ι (fun γ : Idx p p => (D.pb γ).obj E) (𝟙 _)) ≫ ·)
      (ψ.naturality α)
    have hNat' : (D.pb α).map
          (Sigma.ι (fun γ : Idx p p => (D.pb γ).obj E) (𝟙 _)) ≫
          (D.pb α).map (ψ.app p) ≫ A.map α =
        (D.pbComp (𝟙 _) α).inv.app E ≫
          Sigma.ι (fun γ : Idx p m => (D.pb γ).obj E) (𝟙 _ ≫ α) ≫ ψ.app m := by
      dsimp only [lFunc] at hNat
      simpa only [assoc, map_ι_preservesCoprod_hom_assoc, Limits.Sigma.ι_desc_assoc] using hNat
    refine (congrArg ((D.pb α).map ((D.pbId p).inv.app E) ≫ ·)
      hNat').trans ?_
    have hPre : (D.pb α).map ((D.pbId p).inv.app E) ≫
          (D.pbComp (𝟙 _) α).inv.app E ≫
          Sigma.ι (fun γ : Idx p m => (D.pb γ).obj E) (𝟙 _ ≫ α) =
        Sigma.ι (fun γ : Idx p m => (D.pb γ).obj E) α := by
      have hPb := pbComp_id_left α E
      rw [← cancel_epi ((D.pb α).map ((D.pbId p).hom.app E)),
        ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id_app,
        CategoryTheory.Functor.map_id, id_comp,
        ← cancel_epi ((D.pbComp (𝟙 _) α).hom.app E),
        Iso.hom_inv_id_app_assoc, ← assoc, hPb,
        eqToHom_sigma_ι (fun γ : Idx p m => (D.pb γ).obj E) (id_comp α)]
    exact (congrArg (_ ≫ ·) (assoc _ _ _).symm).trans
      ((assoc _ _ _).symm.trans (congrArg (· ≫ ψ.app m) hPre))
  right_inv f := by
    simp [A.map_id, (D.pbId p).hom.naturality]

lemma lAdjEquiv_naturality (p : ℕ) {E₁ E₂ : D.L p}
    {A₁ A₂ : D.Plus} (u : E₁ ⟶ E₂) (f : E₂ ⟶ A₁.obj p) (v : A₁ ⟶ A₂) :
    (lAdjEquiv p E₁ A₂).symm (u ≫ f ≫ v.app p) =
      (lFunc p).map u ≫ (lAdjEquiv p E₂ A₁).symm f ≫ v := by
  apply simHom_ext; intro m
  apply Limits.colimit.hom_ext; rintro ⟨α⟩
  change Sigma.ι (fun β : Idx p m => (D.pb β).obj E₁) α ≫
      Sigma.desc (fun β : Idx p m => (D.pb β).map (u ≫ f ≫ v.app p) ≫ A₂.map β) =
    Sigma.ι (fun β : Idx p m => (D.pb β).obj E₁) α ≫
      (Limits.Sigma.map fun β : Idx p m => (D.pb β).map u) ≫
      Sigma.desc (fun β : Idx p m => (D.pb β).map f ≫ A₁.map β) ≫ v.app m
  rw [sigma_ι_desc, Limits.Sigma.ι_map_assoc, sigma_ι_desc_assoc]
  simp only [CategoryTheory.Functor.map_comp, assoc, v.naturality α]

instance instAdditiveLFunc (p : ℕ) : (lFunc (D := D) p).Additive where
  map_add := fun {_ _ f g} => simHom_ext fun m => by
    change (Limits.Sigma.map fun α : Idx p m => (D.pb α).map (f + g)) =
      (Limits.Sigma.map fun α : Idx p m => (D.pb α).map f) +
      (Limits.Sigma.map fun α : Idx p m => (D.pb α).map g)
    ext; simp

lemma lFunc_map_exact (p : ℕ) (S : ShortComplex (D.L p)) (hS : S.Exact) (m : ℕ) :
    (S.map (lFunc p ⋙ D.evalPlus m)).Exact := by
  classical
  have : HasFiniteBiproducts (D.L m) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  let F : Idx p m → D.L p ⥤ D.L m := fun α => D.pb α
  let G' : D.L p ⥤ D.L m :=
    { obj := fun E => ⨁ (fun α : Idx p m => (F α).obj E)
      map := fun f => biproduct.map fun α => (F α).map f }
  let e : lFunc p ⋙ D.evalPlus m ≅ G' :=
    NatIso.ofComponents
      (fun E =>
        { hom := Sigma.desc fun α => biproduct.ι (fun β => (F β).obj E) α
          inv := biproduct.desc fun α => Sigma.ι (fun β => (F β).obj E) α
          hom_inv_id := by dsimp [lFunc, evalPlus, F]; ext; simp
          inv_hom_id := by
            ext a b
            change biproduct.ι (fun γ : Idx p m => (F γ).obj E) b ≫
              ((biproduct.desc fun γ => Sigma.ι (fun δ : Idx p m => (F δ).obj E) γ) ≫
                Sigma.desc fun γ => biproduct.ι (fun δ : Idx p m => (F δ).obj E) γ) ≫
              biproduct.π (fun γ : Idx p m => (F γ).obj E) a = _
            simp only [assoc, biproduct.ι_desc_assoc, sigma_ι_desc_assoc, id_comp] })
      (fun _ => by dsimp [lFunc, evalPlus, G', F]; ext; simp)
  have : G'.Additive := ⟨by intro _ _ _ _; dsimp [G']; ext; simp⟩
  exact ShortComplex.exact_of_iso (S.mapNatIso e.symm)
    (exact_biproduct_sc (fun α => S.map (F α)) fun α => hS.map (F α))

lemma injective_evalPlus (p : ℕ) (I : D.Plus) [Injective I] :
    Injective (I.obj p) where
  factors {E₁ E₂} g f _ := by
    have : Mono ((lFunc p).map f) := mono_sim_of_app _ fun m => by
      have hEx := lFunc_map_exact p (ShortComplex.mk (0 : E₁ ⟶ E₁) f zero_comp)
        ((ShortComplex.exact_iff_mono _ rfl).mpr inferInstance) m
      exact (ShortComplex.exact_iff_mono _ (by
        change (lFunc p ⋙ D.evalPlus m).map (0 : E₁ ⟶ E₁) = 0
        exact CategoryTheory.Functor.map_zero _ _ _)).mp hEx
    refine ⟨lAdjEquiv p E₂ I (Injective.factorThru ((lAdjEquiv p E₁ I).symm g) ((lFunc p).map f)),
      ?_⟩
    apply (lAdjEquiv p E₁ I).symm.injective
    have h := lAdjEquiv_naturality p f
      (lAdjEquiv p E₂ I (Injective.factorThru ((lAdjEquiv p E₁ I).symm g) ((lFunc p).map f)))
      (𝟙 I)
    simp only [sim_id_app, comp_id, Equiv.symm_apply_apply, Injective.comp_factorThru] at h
    exact h

/-- Degree-`p` exact functor `C^p : D.Plus ⥤ D.Rev`. -/
noncomputable def cFunc (p : ℕ) : D.Plus ⥤ D.Rev :=
  D.evalPlus p ⋙ rFunc p

/-- Degree-`p` exact functor `S_p : D.Rev ⥤ D.Plus`. -/
noncomputable def sFunc (p : ℕ) : D.Rev ⥤ D.Plus :=
  D.evalRev p ⋙ lFunc p

instance instAdditiveCFunc (p : ℕ) : (cFunc (D := D) p).Additive :=
  inferInstanceAs (D.evalPlus p ⋙ rFunc (D := D) p).Additive

instance instAdditiveSFunc (p : ℕ) : (sFunc (D := D) p).Additive :=
  inferInstanceAs (D.evalRev p ⋙ lFunc (D := D) p).Additive

lemma injective_cFunc (p : ℕ) (I : D.Plus) [Injective I] :
    Injective ((cFunc p).obj I) :=
  have : Injective (I.obj p) := injective_evalPlus p I
  injective_rFunc p (I.obj p)

/-- Fundamental adjunction isomorphism `Hom(B, C^p A) ≃+ Hom(S_p B, A)`. -/
noncomputable def csEquiv (p : ℕ) (B : D.Rev)
    (A : D.Plus) : (B ⟶ (cFunc p).obj A) ≃+ ((sFunc p).obj B ⟶ A) where
  toEquiv := (rAdjEquiv p B (A.obj p)).symm.trans (lAdjEquiv p (B.obj p) A).symm
  map_add' φ₁ φ₂ := by
    apply simHom_ext; intro m
    let ev : (B ⟶ (cFunc p).obj A) → (B.obj p ⟶ A.obj p) := fun φ =>
      φ.app p ≫ Pi.π (fun α : Idx p p => (D.pb α).obj (A.obj p)) (𝟙 _) ≫
        (D.pbId p).hom.app (A.obj p)
    change (Sigma.desc fun α : Idx p m => (D.pb α).map (ev (φ₁ + φ₂)) ≫ A.map α) =
      (Sigma.desc fun α : Idx p m => (D.pb α).map (ev φ₁) ≫ A.map α) +
      (Sigma.desc fun α : Idx p m => (D.pb α).map (ev φ₂) ≫ A.map α)
    ext α; simp [ev, rev_add_app,  add_comp, comp_add]

lemma csEquiv_comp_right (p : ℕ) (B : D.Rev)
    {A₁ A₂ : D.Plus} (φ : B ⟶ (cFunc p).obj A₁) (g : A₁ ⟶ A₂) :
    csEquiv p B A₂ (φ ≫ (cFunc p).map g) = csEquiv p B A₁ φ ≫ g := by
  set f := (rAdjEquiv p B (A₁.obj p)).symm φ
  have hφ : φ = rAdjEquiv p B (A₁.obj p) f := (Equiv.apply_symm_apply _ _).symm
  have h1 : φ ≫ (cFunc p).map g = rAdjEquiv p B (A₂.obj p) (f ≫ g.app p) := by
    rw [hφ]; simpa [cFunc, evalPlus, rev_id_app] using
      (rAdjEquiv_naturality p (𝟙 B) f (g.app p)).symm
  rw [h1]
  change (lAdjEquiv p (B.obj p) A₂).symm ((rAdjEquiv p B (A₂.obj p)).symm _) =
    (lAdjEquiv p (B.obj p) A₁).symm f ≫ g
  rw [Equiv.symm_apply_apply]
  have hL := lAdjEquiv_naturality p (𝟙 (B.obj p)) f g
  simp only [id_comp, CategoryTheory.Functor.map_id] at hL
  exact hL

/-- Cosimplicial transition `cMap δ : C^p ⟶ C^{p'}` for `δ : [p] ⟶ [p']`. -/
noncomputable def cMap {p p' : ℕ} (δ : Idx p p') :
    cFunc (D := D) p ⟶ cFunc (D := D) p' where
  app A := rAdjEquiv p' ((cFunc p).obj A) (A.obj p')
    (Pi.π (fun α : Idx p p' => (D.pb α).obj (A.obj p)) δ ≫ A.map δ)
  naturality {A₁ A₂} g := by
    have h1 := (rAdjEquiv_naturality p' ((cFunc p).map g)
      (Pi.π (fun α : Idx p p' => (D.pb α).obj (A₂.obj p)) δ ≫ A₂.map δ)
      (𝟙 (A₂.obj p'))).symm
    have h2 := (rAdjEquiv_naturality p' (𝟙 ((cFunc p).obj A₁))
      (Pi.π (fun α : Idx p p' => (D.pb α).obj (A₁.obj p)) δ ≫ A₁.map δ)
      (g.app p')).symm
    simp only [comp_id, CategoryTheory.Functor.map_id, id_comp, rev_id_app] at h1 h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    congr 1
    dsimp only [cFunc, rFunc, evalPlus, Functor.comp_obj, Functor.comp_map]
    rw [← assoc, Limits.Pi.map_π, assoc, g.naturality δ, assoc]

/-- Simplicial transition `sMap δ : S_{p'} ⟶ S_p` for `δ : [p] ⟶ [p']`. -/
noncomputable def sMap {p p' : ℕ} (δ : Idx p p') :
    sFunc (D := D) p' ⟶ sFunc (D := D) p where
  app B := (lAdjEquiv p' (B.obj p') ((sFunc p).obj B)).symm
    (B.map δ ≫ Sigma.ι (fun α : Idx p p' => (D.pb α).obj (B.obj p)) δ)
  naturality {B₁ B₂} u := by
    have h1 := (lAdjEquiv_naturality p' (u.app p')
      (B₂.map δ ≫ Sigma.ι (fun α : Idx p p' => (D.pb α).obj (B₂.obj p)) δ)
      (𝟙 ((sFunc p).obj B₂))).symm
    have h2 := (lAdjEquiv_naturality p' (𝟙 (B₁.obj p'))
      (B₁.map δ ≫ Sigma.ι (fun α : Idx p p' => (D.pb α).obj (B₁.obj p)) δ)
      ((sFunc p).map u)).symm
    simp only [sim_id_app, comp_id, id_comp, CategoryTheory.Functor.map_id] at h1 h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    congr 1
    simp [sFunc, lFunc, evalRev,  reassoc_of% (u.naturality δ)]

lemma rAdjEquiv_comp_cMap {p p' : ℕ} (δ : Idx p p') (B : D.Rev)
    (A : D.Plus) (f : B.obj p ⟶ A.obj p) :
    rAdjEquiv p B (A.obj p) f ≫ (cMap δ).app A =
      rAdjEquiv p' B (A.obj p') (B.map δ ≫ (D.pb δ).map f ≫ A.map δ) := by
  have h := (rAdjEquiv_naturality p' (rAdjEquiv p B (A.obj p) f)
    (Pi.π (fun α : Idx p p' => (D.pb α).obj (A.obj p)) δ ≫ A.map δ)
    (𝟙 (A.obj p'))).symm
  simp only [comp_id, CategoryTheory.Functor.map_id] at h
  refine h.trans ?_; congr 1
  exact (pi_lift_π_assoc (fun α : Idx p p' => B.map α ≫ (D.pb α).map f) δ (A.map δ)).trans
    (assoc _ _ _)

lemma sMap_comp_lAdjEquiv {p p' : ℕ} (δ : Idx p p') (B : D.Rev)
    (A : D.Plus) (f : B.obj p ⟶ A.obj p) :
    (sMap δ).app B ≫ (lAdjEquiv p (B.obj p) A).symm f =
      (lAdjEquiv p' (B.obj p') A).symm (B.map δ ≫ (D.pb δ).map f ≫ A.map δ) := by
  have h := (lAdjEquiv_naturality p' (𝟙 (B.obj p'))
    (B.map δ ≫ Sigma.ι (fun α : Idx p p' => (D.pb α).obj (B.obj p)) δ)
    ((lAdjEquiv p (B.obj p) A).symm f)).symm
  simp only [id_comp, CategoryTheory.Functor.map_id] at h
  refine h.trans ?_; congr 1
  change (B.map δ ≫ Sigma.ι (fun α : Idx p p' => (D.pb α).obj (B.obj p)) δ) ≫
    (Sigma.desc fun α : Idx p p' => (D.pb α).map f ≫ A.map α) = _
  rw [assoc, sigma_ι_desc]

lemma cMap_comp {p p' p'' : ℕ} (δ₁ : Idx p p') (δ₂ : Idx p' p'') :
    cMap (D := D) (δ₁ ≫ δ₂) = cMap δ₁ ≫ cMap δ₂ := by
  ext A : 2
  have h1 : (cMap δ₁).app A ≫ (cMap δ₂).app A =
      rAdjEquiv p'' ((cFunc p).obj A) (A.obj p'')
        (((cFunc p).obj A).map δ₂ ≫
          (D.pb δ₂).map
            (Pi.π (fun α : Idx p p' => (D.pb α).obj (A.obj p)) δ₁ ≫ A.map δ₁) ≫
          A.map δ₂) :=
    rAdjEquiv_comp_cMap δ₂ ((cFunc p).obj A) A _
  rw [NatTrans.comp_app, h1]; dsimp only [cMap]; congr 1
  dsimp only [cFunc, rFunc, evalPlus, Functor.comp_obj]
  rw [assoc, CategoryTheory.Functor.map_comp_assoc, preservesProd_inv_map_π_assoc,
    pi_lift_π_assoc, A.map_comp, assoc]

lemma sMap_comp {p p' p'' : ℕ} (δ₁ : Idx p p') (δ₂ : Idx p' p'') :
    sMap (D := D) (δ₁ ≫ δ₂) = sMap δ₂ ≫ sMap δ₁ := by
  ext B : 2
  have h1 : (sMap δ₂).app B ≫ (sMap δ₁).app B =
      (lAdjEquiv p'' (B.obj p'') ((sFunc p).obj B)).symm
        (B.map δ₂ ≫
          (D.pb δ₂).map
            (B.map δ₁ ≫ Sigma.ι (fun α : Idx p p' => (D.pb α).obj (B.obj p)) δ₁) ≫
          ((sFunc p).obj B).map δ₂) :=
    sMap_comp_lAdjEquiv δ₂ B ((sFunc p).obj B) _
  rw [NatTrans.comp_app, h1]; dsimp only [sMap]; congr 1
  dsimp only [sFunc, lFunc, evalRev, Functor.comp_obj]
  simp only [CategoryTheory.Functor.map_comp, assoc, map_ι_preservesCoprod_hom_assoc,
    sigma_ι_desc, B.map_comp]

lemma csEquiv_cMap {p p' : ℕ} (δ : Idx p p') (B : D.Rev)
    (A : D.Plus) (φ : B ⟶ (cFunc p).obj A) :
    csEquiv p' B A (φ ≫ (cMap δ).app A) = (sMap δ).app B ≫ csEquiv p B A φ := by
  set f := (rAdjEquiv p B (A.obj p)).symm φ
  have hφ : φ = rAdjEquiv p B (A.obj p) f := (Equiv.apply_symm_apply _ _).symm
  have hStep : φ ≫ (cMap δ).app A = rAdjEquiv p' B (A.obj p')
      (B.map δ ≫ (D.pb δ).map f ≫ A.map δ) := by
    rw [hφ]; exact rAdjEquiv_comp_cMap δ B A f
  rw [hStep]
  change (lAdjEquiv p' (B.obj p') A).symm ((rAdjEquiv p' B (A.obj p')).symm _) =
    (sMap δ).app B ≫ (lAdjEquiv p (B.obj p) A).symm f
  rw [Equiv.symm_apply_apply, sMap_comp_lAdjEquiv]

/-- Cosimplicial alternating-sum differential `C^p ⟶ C^{p+1}`. -/
noncomputable def cDiff (p : ℕ) :
    cFunc (D := D) p ⟶ cFunc (D := D) (p + 1) :=
  ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • cMap (SimplexCategory.δ i)

/-- Simplicial alternating-sum differential `S_{p+1} ⟶ S_p`. -/
noncomputable def sDiff (p : ℕ) :
    sFunc (D := D) (p + 1) ⟶ sFunc (D := D) p :=
  ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • sMap (SimplexCategory.δ i)

lemma alternating_δ_sum {𝒜 : Type*} [AddCommGroup 𝒜] (p : ℕ)
    (F : Idx p (p + 2) → 𝒜) :
    (∑ i : Fin (p + 2), ∑ j : Fin (p + 3),
      ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
        F (SimplexCategory.δ i ≫ SimplexCategory.δ j)) = 0 := by
  rw [← Fintype.sum_prod_type
    (fun x : Fin (p + 2) × Fin (p + 3) =>
      ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) •
        F (SimplexCategory.δ x.1 ≫ SimplexCategory.δ x.2))]
  let inv' : Fin (p + 2) × Fin (p + 3) → Fin (p + 2) × Fin (p + 3) := fun ⟨i, j⟩ =>
    if h : (j : ℕ) ≤ (i : ℕ) then
      (⟨(j : ℕ), Nat.lt_of_le_of_lt h i.isLt⟩, i.succ)
    else
      (⟨(j : ℕ) - 1, by omega⟩, i.castSucc)
  refine Finset.sum_involution (fun x _ => inv' x) (fun ⟨i, j⟩ _ => ?_)
    (fun ⟨i, j⟩ _ _ => ?_) (fun _ _ => Finset.mem_univ _) (fun ⟨i, j⟩ _ => ?_)
  · dsimp only [inv']
    split_ifs with h
    · set j' : Fin (p + 2) := ⟨(j : ℕ), Nat.lt_of_le_of_lt h i.isLt⟩
      have hj : j = j'.castSucc := Fin.ext rfl
      have hle : j' ≤ i := Fin.le_def.mpr h
      have hδ : SimplexCategory.δ (n := p) j' ≫ SimplexCategory.δ i.succ =
          SimplexCategory.δ i ≫ SimplexCategory.δ j'.castSucc :=
        SimplexCategory.δ_comp_δ hle
      rw [hj, hδ]
      have hSign : (-1 : ℤ) ^ ((j' : ℕ) + (i.succ : ℕ)) =
          -((-1 : ℤ) ^ ((i : ℕ) + (j'.castSucc : ℕ))) := by
        have : (j' : ℕ) + (i.succ : ℕ) = ((i : ℕ) + (j'.castSucc : ℕ)) + 1 := by
          simp [Fin.val_succ]; omega
        rw [this, pow_succ, mul_neg_one]
      rw [hSign, neg_smul, add_neg_cancel]
    · set j' : Fin (p + 2) := ⟨(j : ℕ) - 1, by omega⟩
      have hj : j = j'.succ := Fin.ext (by simp [j']; omega)
      have hle : i ≤ j' := Fin.le_def.mpr (by simp [j']; omega)
      have hδ : SimplexCategory.δ (n := p) i ≫ SimplexCategory.δ j'.succ =
          SimplexCategory.δ j' ≫ SimplexCategory.δ i.castSucc :=
        SimplexCategory.δ_comp_δ hle
      rw [hj, hδ]
      have hSign : (-1 : ℤ) ^ ((i : ℕ) + (j'.succ : ℕ)) =
          -((-1 : ℤ) ^ ((j' : ℕ) + (i.castSucc : ℕ))) := by
        have : (i : ℕ) + (j'.succ : ℕ) = ((j' : ℕ) + (i.castSucc : ℕ)) + 1 := by
          simp [Fin.val_succ]; omega
        rw [this, pow_succ, mul_neg_one]
      rw [hSign, neg_smul, neg_add_cancel]
  · dsimp only [inv']
    split_ifs with h <;> intro heq
    · have := congrArg (fun x : Fin (p + 2) × Fin (p + 3) => (x.2 : ℕ)) heq
      dsimp at this; omega
    · have := congrArg (fun x : Fin (p + 2) × Fin (p + 3) => (x.2 : ℕ)) heq
      dsimp at this; omega
  · by_cases h : (j : ℕ) ≤ (i : ℕ)
    · have h1 : inv' (i, j) = (⟨(j : ℕ), Nat.lt_of_le_of_lt h i.isLt⟩, i.succ) := dif_pos h
      rw [h1]
      have h2 : ¬ ((i.succ : ℕ) ≤ (j : ℕ)) := by rw [Fin.val_succ]; omega
      exact (dif_neg h2).trans (Prod.ext (Fin.ext (by dsimp)) (Fin.ext rfl))
    · have h1 : inv' (i, j) = (⟨(j : ℕ) - 1, by omega⟩, i.castSucc) := dif_neg h
      rw [h1]
      have h2 : (i.castSucc : ℕ) ≤ (j : ℕ) - 1 := by rw [Fin.val_castSucc]; omega
      exact (dif_pos h2).trans (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))

lemma cDiff_comp (p : ℕ) :
    cDiff (D := D) p ≫ cDiff (D := D) (p + 1) = 0 := by
  simp only [cDiff, sum_comp, comp_sum, Finset.smul_sum, zsmul_comp, comp_zsmul, smul_smul,
    ← pow_add, ← cMap_comp]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    (alternating_δ_sum p (fun γ => cMap γ))
  rw [show (j : ℕ) + (i : ℕ) = (i : ℕ) + (j : ℕ) from add_comm _ _]

lemma sDiff_comp (p : ℕ) :
    sDiff (D := D) (p + 1) ≫ sDiff (D := D) p = 0 := by
  simp only [sDiff, sum_comp, comp_sum, Finset.smul_sum, zsmul_comp, comp_zsmul, smul_smul,
    ← pow_add, ← sMap_comp]
  exact alternating_δ_sum p (fun γ => sMap γ)

lemma csEquiv_cDiff (p : ℕ) (B : D.Rev) (A : D.Plus)
    (φ : B ⟶ (cFunc p).obj A) :
    csEquiv (p + 1) B A (φ ≫ (cDiff p).app A) = (sDiff p).app B ≫ csEquiv p B A φ := by
  simp only [cDiff, sDiff, NatTrans.app_sum, NatTrans.app_zsmul, comp_sum, sum_comp,
    comp_zsmul, zsmul_comp, map_sum, map_zsmul, csEquiv_cMap]

/-! ### Cartesian objects and contracting homotopies -/

noncomputable def cartToRev (A : D.Plus) (hA : A.IsCartesian) :
    D.Rev where
  obj := A.obj
  map α := @inv _ _ _ _ (A.map α) (hA α)
  map_id n := by
    have := hA (𝟙 (SimplexCategory.mk n))
    rw [IsIso.inv_eq_of_hom_inv_id]; simp [A.map_id]
  map_comp {n m k} α β := by
    have := hA α; have := hA β; have := hA (α ≫ β)
    apply (cancel_epi (A.map (α ≫ β))).mp
    simp [A.map_comp]

lemma isCartesian_cartToRev (A : D.Plus) (hA : A.IsCartesian) :
    (cartToRev A hA).IsCartesian := fun α => by
  have := hA α; dsimp [cartToRev]; infer_instance

noncomputable def revToCart (B : D.Rev) (hB : B.IsCartesian) :
    D.Plus where
  obj := B.obj
  map α := @inv _ _ _ _ (B.map α) (hB α)
  map_id n := by
    have := hB (𝟙 (SimplexCategory.mk n))
    rw [IsIso.inv_eq_of_hom_inv_id]; simp [B.map_id]
  map_comp {n m k} α β := by
    have := hB α; have := hB β; have := hB (α ≫ β)
    apply (cancel_mono (B.map (α ≫ β))).mp
    simp [B.map_comp]

lemma isCartesian_revToCart (B : D.Rev) (hB : B.IsCartesian) :
    (revToCart B hB).IsCartesian := fun α => by
  have := hB α; dsimp [revToCart]; infer_instance

noncomputable def cartToRevRevToCartIso (B : D.Rev)
    (hB : B.IsCartesian) : cartToRev (revToCart B hB) (isCartesian_revToCart B hB) ≅ B where
  hom := { app := fun n => 𝟙 (B.obj n), naturality := fun α => by have := hB α; simp [cartToRev,
    revToCart] }
  inv := { app := fun n => 𝟙 (B.obj n), naturality := fun α => by have := hB α; simp [cartToRev,
    revToCart] }
  hom_inv_id := revHom_ext fun _ => id_comp _
  inv_hom_id := revHom_ext fun _ => id_comp _

noncomputable def revToCartCartToRevIso (A : D.Plus)
    (hA : A.IsCartesian) : revToCart (cartToRev A hA) (isCartesian_cartToRev A hA) ≅ A where
  hom := { app := fun n => 𝟙 (A.obj n), naturality := fun α => by have := hA α; simp [cartToRev,
    revToCart] }
  inv := { app := fun n => 𝟙 (A.obj n), naturality := fun α => by have := hA α; simp [cartToRev,
    revToCart] }
  hom_inv_id := simHom_ext fun _ => id_comp _
  inv_hom_id := simHom_ext fun _ => id_comp _

noncomputable def cAug (A : D.Plus) (hA : A.IsCartesian) :
    cartToRev A hA ⟶ (cFunc 0).obj A :=
  rAdjEquiv 0 (cartToRev A hA) (A.obj 0) (𝟙 (A.obj 0))

noncomputable def sAug (B : D.Rev) (hB : B.IsCartesian) :
    (sFunc 0).obj B ⟶ revToCart B hB :=
  (lAdjEquiv 0 (B.obj 0) (revToCart B hB)).symm (𝟙 (B.obj 0))

lemma cAug_cDiff (A : D.Plus) (hA : A.IsCartesian) :
    cAug A hA ≫ (cDiff 0).app A = 0 := by
  have hStep : ∀ i : Fin 2, cAug A hA ≫ (cMap (SimplexCategory.δ i)).app A =
      rAdjEquiv 1 (cartToRev A hA) (A.obj 1) (𝟙 (A.obj 1)) := fun i => by
    have := hA (SimplexCategory.δ i)
    refine (rAdjEquiv_comp_cMap (SimplexCategory.δ i) (cartToRev A hA) A (𝟙 (A.obj 0))).trans ?_
    congr 1; simp [cartToRev]
  rw [cDiff, NatTrans.app_sum, comp_sum, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_smul, neg_one_smul, NatTrans.app_neg, comp_neg, hStep]
  exact add_neg_cancel _

lemma sDiff_sAug (B : D.Rev) (hB : B.IsCartesian) :
    (sDiff 0).app B ≫ sAug B hB = 0 := by
  have hStep : ∀ i : Fin 2, (sMap (SimplexCategory.δ i)).app B ≫ sAug B hB =
      (lAdjEquiv 1 (B.obj 1) (revToCart B hB)).symm (𝟙 (B.obj 1)) := fun i => by
    have := hB (SimplexCategory.δ i)
    refine (sMap_comp_lAdjEquiv (SimplexCategory.δ i) B (revToCart B hB) (𝟙 (B.obj 0))).trans ?_
    congr 1; simp [revToCart]
  rw [sDiff, NatTrans.app_sum, sum_comp, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_smul, neg_one_smul, NatTrans.app_neg, neg_comp, hStep]
  exact add_neg_cancel _

lemma csEquiv_cAug (A : D.Plus) (hA : A.IsCartesian)
    {I : D.Plus} (g : A ⟶ I) :
    csEquiv 0 (cartToRev A hA) I (cAug A hA ≫ (cFunc 0).map g) =
      sAug (cartToRev A hA) (isCartesian_cartToRev A hA) ≫
        (revToCartCartToRevIso A hA).hom ≫ g := by
  rw [csEquiv_comp_right]
  have hL : csEquiv 0 (cartToRev A hA) A (cAug A hA) =
      (lAdjEquiv 0 (A.obj 0) A).symm (𝟙 (A.obj 0)) :=
    congrArg (lAdjEquiv 0 (A.obj 0) A).symm
      ((rAdjEquiv 0 (cartToRev A hA) (A.obj 0)).symm_apply_apply (𝟙 (A.obj 0)))
  rw [hL]
  apply simHom_ext; intro m
  change (Sigma.desc fun α : Idx 0 m => (D.pb α).map (𝟙 (A.obj 0)) ≫ A.map α) ≫
      g.app m =
    (Sigma.desc fun α : Idx 0 m => (D.pb α).map (𝟙 (A.obj 0)) ≫
      (revToCart (cartToRev A hA) (isCartesian_cartToRev A hA)).map α) ≫
      𝟙 (A.obj m) ≫ g.app m
  ext α; have := hA α
  simp [revToCart, cartToRev]

/-- Simplicial contracting operator prepending `0 : Fin (m + 1)` to `α : [p] ⟶ [m]`. -/
def constZeroIdx (m : ℕ) : Idx 0 m :=
  SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

def prependZero {p m : ℕ} (α : Idx p m) : Idx (p + 1) m :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases 0 (fun j => α.toOrderHom j), fun a b hab => by
      revert hab; refine Fin.cases ?_ (fun a' => Fin.cases ?_ (fun b' => ?_) b) a
      · intro _; exact Fin.zero_le _
      · intro hab; exact absurd (Fin.le_iff_val_le_val.mp hab) (Nat.not_succ_le_zero _)
      · intro hab; exact α.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab)⟩

lemma δ_zero_prependZero {p m : ℕ} (α : Idx p m) :
    SimplexCategory.δ 0 ≫ prependZero α = α := by
  ext j; rfl

lemma δ_one_prependZero_zero {m : ℕ} (α : Idx 0 m) :
    SimplexCategory.δ (1 : Fin 2) ≫ prependZero α = constZeroIdx m := by
  ext j; fin_cases j; rfl

lemma δ_succ_prependZero {p m : ℕ} (i : Fin (p + 2)) (α : Idx (p + 1) m) :
    SimplexCategory.δ i.succ ≫ prependZero α = prependZero (SimplexCategory.δ i ≫ α) := by
  ext j
  refine Fin.cases rfl (fun j' => ?_) j
  have hF : (Fin.cases 0 (fun k : Fin (p + 2) => α.toOrderHom k) : Fin (p + 3) → Fin (m + 1))
      (i.succ.succAbove j'.succ) = α.toOrderHom (i.succAbove j') := by
    rw [Fin.succ_succAbove_succ]; rfl
  exact congrArg (fun x : Fin (m + 1) => (x : ℕ)) hF

lemma cMap_app_pi {p p' : ℕ} (δ : Idx p p') (A : D.Plus) (m : ℕ)
    (β : Idx p' m) :
    ((cMap δ).app A).app m ≫ Pi.π (fun γ : Idx p' m => (D.pb γ).obj (A.obj p')) β =
      Pi.π (fun α : Idx p m => (D.pb α).obj (A.obj p)) (δ ≫ β) ≫
        (D.pbComp δ β).hom.app (A.obj p) ≫
        (D.pb β).map (A.map δ) := by
  change Pi.lift _ ≫ _ = _
  rw [pi_lift_π]
  dsimp only [cFunc, rFunc, evalPlus, Functor.comp_obj]
  rw [assoc, CategoryTheory.Functor.map_comp, preservesProd_inv_map_π_assoc, pi_lift_π_assoc, assoc]

lemma sMap_app_ι {p p' : ℕ} (δ : Idx p p') (B : D.Rev) (m : ℕ)
    (β : Idx p' m) :
    Sigma.ι (fun γ : Idx p' m => (D.pb γ).obj (B.obj p')) β ≫
      ((sMap δ).app B).app m =
      (D.pb β).map (B.map δ) ≫
        (D.pbComp δ β).inv.app (B.obj p) ≫
        Sigma.ι (fun α : Idx p m => (D.pb α).obj (B.obj p)) (δ ≫ β) := by
  change _ ≫ Sigma.desc _ = _
  rw [sigma_ι_desc]
  dsimp only [sFunc, lFunc, evalRev, Functor.comp_obj]
  rw [CategoryTheory.Functor.map_comp_assoc, map_ι_preservesCoprod_hom_assoc, sigma_ι_desc]

lemma exact_cAug_zero (A : D.Plus) (hA : A.IsCartesian) :
    Mono (cAug A hA) ∧ ∀ m,
      (ShortComplex.mk ((cAug A hA).app m) (((cDiff 0).app A).app m)
        (congrArg (·.app m) (cAug_cDiff A hA))).Exact := by
  have hRetr : ∀ m, ∃ r : ((cFunc 0).obj A).obj m ⟶ (cartToRev A hA).obj m,
      (cAug A hA).app m ≫ r = 𝟙 _ ∧
      ∃ s : ((cFunc 1).obj A).obj m ⟶ ((cFunc 0).obj A).obj m,
        r ≫ (cAug A hA).app m + ((cDiff 0).app A).app m ≫ s = 𝟙 _ := fun m => by
    have : ∀ {a b : ℕ} (γ : Idx a b), IsIso (A.map γ) := fun γ => hA γ
    refine ⟨Pi.π (fun α : Idx 0 m => (D.pb α).obj (A.obj 0)) (constZeroIdx m) ≫
      A.map (constZeroIdx m),
      by have := hA (constZeroIdx m)
         change (Pi.lift fun α : Idx 0 m => @inv _ _ _ _ (A.map α) (hA α) ≫
           (D.pb α).map (𝟙 (A.obj 0))) ≫
           Pi.π (fun α : Idx 0 m => (D.pb α).obj (A.obj 0)) (constZeroIdx m) ≫
           A.map (constZeroIdx m) = 𝟙 (A.obj m)
         rw [pi_lift_π_assoc, CategoryTheory.Functor.map_id, comp_id, IsIso.inv_hom_id],
      Pi.lift fun α : Idx 0 m =>
        Pi.π (fun β : Idx 1 m => (D.pb β).obj (A.obj 1)) (prependZero α) ≫
          A.map (prependZero α) ≫ @inv _ _ _ _ (A.map α) (hA α), ?_⟩
    have hcAug : ∀ α : Idx 0 m, (cAug A hA).app m ≫
        Pi.π (fun γ : Idx 0 m => (D.pb γ).obj (A.obj 0)) α =
        @inv _ _ _ _ (A.map α) (hA α) := fun α => by
      change Pi.lift _ ≫ _ = _; rw [pi_lift_π]; dsimp [cartToRev]; simp
    apply Limits.limit.hom_ext; rintro ⟨α⟩
    let π0 (γ : Idx 0 m) : ((cFunc 0).obj A).obj m ⟶ (D.pb γ).obj (A.obj 0) :=
      Pi.π (fun δ : Idx 0 m => (D.pb δ).obj (A.obj 0)) γ
    refine (Preadditive.add_comp _ _ _ _ _ _).trans (Eq.trans ?_ (id_comp _).symm)
    have hR1' : ((π0 (constZeroIdx m) ≫ A.map (constZeroIdx m)) ≫ (cAug A hA).app m) ≫ π0 α =
        (π0 (constZeroIdx m) ≫ A.map (constZeroIdx m) ≫ (cAug A hA).app m) ≫ π0 α :=
      congrArg (· ≫ π0 α) (assoc _ _ _)
    have hR1 : (π0 (constZeroIdx m) ≫ A.map (constZeroIdx m) ≫ (cAug A hA).app m) ≫ π0 α =
        π0 (constZeroIdx m) ≫ A.map (constZeroIdx m) ≫ @inv _ _ _ _ (A.map α) (hA α) := by
      exact (assoc _ _ _).trans ((congrArg (_ ≫ ·) (assoc _ _ _)).trans
        (congrArg (π0 (constZeroIdx m) ≫ A.map (constZeroIdx m) ≫ ·) (hcAug α)))
    have hR2 : (((cDiff 0).app A).app m ≫ Pi.lift fun γ : Idx 0 m =>
          Pi.π (fun β : Idx 1 m => (D.pb β).obj (A.obj 1)) (prependZero γ) ≫
            A.map (prependZero γ) ≫ @inv _ _ _ _ (A.map γ) (hA γ)) ≫ π0 α =
        ((cDiff 0).app A).app m ≫
          Pi.π (fun β : Idx 1 m => (D.pb β).obj (A.obj 1)) (prependZero α) ≫
            A.map (prependZero α) ≫ @inv _ _ _ _ (A.map α) (hA α) := by
      rw [assoc]; exact congrArg (((cDiff 0).app A).app m ≫ ·) (pi_lift_π _ α)
    have hcD0 : ((cDiff 0).app A).app m =
        ((cMap (SimplexCategory.δ (0 : Fin 2))).app A).app m -
        ((cMap (SimplexCategory.δ (1 : Fin 2))).app A).app m := by
      dsimp only [cDiff]
      rw [NatTrans.app_sum, Fin.sum_univ_two, rev_add_app]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        one_smul, neg_one_smul, NatTrans.app_neg,  sub_eq_add_neg]; rfl
    have hEq : ∀ i : Fin 2,
        ((cMap (SimplexCategory.δ i)).app A).app m ≫
          (Pi.π (fun β : Idx 1 m => (D.pb β).obj (A.obj 1)) (prependZero α) ≫
            A.map (prependZero α) ≫ @inv _ _ _ _ (A.map α) (hA α)) =
        π0 (SimplexCategory.δ i ≫ prependZero α) ≫
          A.map (SimplexCategory.δ i ≫ prependZero α) ≫ @inv _ _ _ _ (A.map α) (hA α) := fun i => by
      refine (assoc _ _ _).symm.trans
        ((congrArg (· ≫ A.map (prependZero α) ≫ @inv _ _ _ _ (A.map α) (hA α))
          (cMap_app_pi (SimplexCategory.δ i) A m (prependZero α))).trans ?_)
      dsimp only [π0]; rw [A.map_comp]
      exact assoc5 _ _ _ _ _
    have hSub : ((cDiff 0).app A).app m ≫
          (Pi.π (fun β : Idx 1 m => (D.pb β).obj (A.obj 1)) (prependZero α) ≫
            A.map (prependZero α) ≫ @inv _ _ _ _ (A.map α) (hA α)) =
        π0 (SimplexCategory.δ (0 : Fin 2) ≫ prependZero α) ≫
          A.map (SimplexCategory.δ (0 : Fin 2) ≫ prependZero α) ≫ @inv _ _ _ _ (A.map α) (hA α) -
        π0 (SimplexCategory.δ (1 : Fin 2) ≫ prependZero α) ≫
          A.map (SimplexCategory.δ (1 : Fin 2) ≫ prependZero α) ≫ @inv _ _ _ _ (A.map α) (hA α) :=
            by
      refine (congrArg (· ≫ _) hcD0).trans ((Preadditive.sub_comp _ _ _).trans ?_)
      exact congrArg₂ (· - ·) (hEq 0) (hEq 1)
    exact (congrArg₂ (· + ·) (hR1'.trans hR1) (hR2.trans hSub)).trans (by
      have h0 : π0 (SimplexCategory.δ (0 : Fin 2) ≫ prependZero α) ≫
          A.map (SimplexCategory.δ (0 : Fin 2) ≫ prependZero α) ≫ @inv _ _ _ _ (A.map α) (hA α) =
          π0 α := by rw [δ_zero_prependZero α, IsIso.hom_inv_id, comp_id]
      have h1 : π0 (SimplexCategory.δ (1 : Fin 2) ≫ prependZero α) ≫
          A.map (SimplexCategory.δ (1 : Fin 2) ≫ prependZero α) ≫ @inv _ _ _ _ (A.map α) (hA α) =
          π0 (constZeroIdx m) ≫ A.map (constZeroIdx m) ≫ @inv _ _ _ _ (A.map α) (hA α) := by
        rw [δ_one_prependZero_zero α]
      rw [h0, h1]; exact add_sub_cancel _ _)
  refine ⟨⟨fun _ _ hgh => revHom_ext fun m => by
      obtain ⟨r, hr, _⟩ := hRetr m
      simpa [rev_comp_app, assoc, hr] using congrArg (· ≫ r) (congrArg (·.app m) hgh)⟩, ?_⟩
  intro m
  obtain ⟨r, _, s, hs⟩ := hRetr m
  exact sc_exact_of_homotopy _ r s hs

lemma exact_cDiff (A : D.Plus) (hA : A.IsCartesian) (p : ℕ) (m : ℕ) :
    (ShortComplex.mk (((cDiff p).app A).app m) (((cDiff (p + 1)).app A).app m)
      (congrArg (fun η => (η.app A).app m) (cDiff_comp p))).Exact := by
  have : ∀ {a b : ℕ} (γ : Idx a b), IsIso (A.map γ) := fun γ => hA γ
  let hMap : ∀ q : ℕ, ((cFunc (q + 1)).obj A).obj m ⟶ ((cFunc q).obj A).obj m := fun q =>
    Pi.lift fun α : Idx q m =>
      Pi.π (fun β : Idx (q + 1) m => (D.pb β).obj (A.obj (q + 1)))
          (prependZero α) ≫
        A.map (prependZero α) ≫ @inv _ _ _ _ (A.map α) (hA α)
  refine sc_exact_of_homotopy _ (hMap p) (hMap (p + 1)) ?_
  apply Limits.limit.hom_ext; rintro ⟨α⟩
  let πq (q : ℕ) (γ : Idx q m) : ((cFunc q).obj A).obj m ⟶ (D.pb γ).obj (A.obj q) :=
    Pi.π (fun β : Idx q m => (D.pb β).obj (A.obj q)) γ
  have hMap_π : ∀ (q : ℕ) (γ : Idx q m), hMap q ≫ πq q γ =
      πq (q + 1) (prependZero γ) ≫ A.map (prependZero γ) ≫ @inv _ _ _ _ (A.map γ) (hA γ) :=
    fun q γ => pi_lift_π _ γ
  have hStep : ∀ (q : ℕ) (i : Fin (q + 2)) (γ : Idx q m),
      ((cMap (SimplexCategory.δ i)).app A).app m ≫
        (πq (q + 1) (prependZero γ) ≫
          A.map (prependZero γ) ≫ @inv _ _ _ _ (A.map γ) (hA γ)) =
      πq q (SimplexCategory.δ i ≫ prependZero γ) ≫
        A.map (SimplexCategory.δ i ≫ prependZero γ) ≫ @inv _ _ _ _ (A.map γ) (hA γ) :=
    fun q i γ => by
      refine (assoc _ _ _).symm.trans
        ((congrArg (· ≫ A.map (prependZero γ) ≫ @inv _ _ _ _ (A.map γ) (hA γ))
          (cMap_app_pi (SimplexCategory.δ i) A m (prependZero γ))).trans ?_)
      dsimp only [πq]; rw [A.map_comp]
      exact assoc5 _ _ _ _ _
  have hR : (((cDiff (p + 1)).app A).app m ≫ hMap (p + 1)) ≫ πq (p + 1) α =
      πq (p + 1) α - (hMap p ≫ ((cDiff p).app A).app m) ≫ πq (p + 1) α := by
    have hSumApp : ∀ {q r s : ℕ} (F : Fin q → ((cFunc r).obj A ⟶ (cFunc s).obj A)),
        (∑ i, F i).app m = ∑ i, (F i).app m := fun {q r s} F => by
      induction q with
      | zero => simp [rev_zero_app]
      | succ q ih => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, rev_add_app, ih]
    dsimp only [cDiff]
    rw [NatTrans.app_sum, NatTrans.app_sum, hSumApp, hSumApp]
    simp only [NatTrans.app_zsmul, rev_zsmul_app, Preadditive.sum_comp,
      Preadditive.comp_sum, Preadditive.zsmul_comp, Preadditive.comp_zsmul, assoc, hMap_π, hStep]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul]
    have h0 : πq (p + 1) (SimplexCategory.δ 0 ≫ prependZero α) ≫
        A.map (SimplexCategory.δ 0 ≫ prependZero α) ≫ @inv _ _ _ _ (A.map α) (hA α) =
        πq (p + 1) α := by
      rw [δ_zero_prependZero α, IsIso.hom_inv_id, comp_id]
    rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_inj]
    congr 1
    have hInv : @inv _ _ _ _ (A.map (SimplexCategory.δ i ≫ α)) (hA _) ≫
          ((D.pbComp (SimplexCategory.δ i) α).hom.app (A.obj p) ≫
            (D.pb α).map (A.map (SimplexCategory.δ i))) =
        @inv _ _ _ _ (A.map α) (hA α) := by
      have := hA α; have := hA (SimplexCategory.δ i ≫ α)
      rw [← cancel_mono (A.map α), IsIso.inv_hom_id, assoc, assoc,
        ← A.map_comp (SimplexCategory.δ i) α, IsIso.inv_hom_id]
    symm
    refine (congrArg (hMap p ≫ ·) (cMap_app_pi (SimplexCategory.δ i) A m α)).trans ?_
    refine ((assoc _ _ _).symm.trans (congrArg (· ≫ _) (hMap_π p (SimplexCategory.δ i ≫
      α)))).trans ?_
    rw [assoc, assoc, hInv, δ_succ_prependZero]
  let πp1 : ((cFunc (p + 1)).obj A).obj m ⟶ (D.pb α).obj (A.obj (p + 1)) :=
    Pi.π (fun β : Idx (p + 1) m => (D.pb β).obj (A.obj (p + 1))) α
  refine (Preadditive.add_comp _ _ _ _ _ _).trans (Eq.trans ?_ (id_comp _).symm)
  change (hMap p ≫ ((cDiff p).app A).app m) ≫ πp1 +
    (((cDiff (p + 1)).app A).app m ≫ hMap (p + 1)) ≫ πp1 = πp1
  exact (congrArg ((hMap p ≫ ((cDiff p).app A).app m) ≫ πp1 + ·) hR).trans (add_sub_cancel _ _)

lemma exact_sAug_zero (B : D.Rev) (hB : B.IsCartesian) :
    Epi (sAug B hB) ∧ ∀ m,
      (ShortComplex.mk (((sDiff 0).app B).app m) ((sAug B hB).app m)
        (congrArg (·.app m) (sDiff_sAug B hB))).Exact := by
  have : ∀ {a b : ℕ} (γ : Idx a b), IsIso (B.map γ) := fun γ => hB γ
  have hSec : ∀ m, ∃ r : (revToCart B hB).obj m ⟶ ((sFunc 0).obj B).obj m,
      r ≫ (sAug B hB).app m = 𝟙 _ ∧
      ∃ s : ((sFunc 0).obj B).obj m ⟶ ((sFunc 1).obj B).obj m,
        (sAug B hB).app m ≫ r + s ≫ ((sDiff 0).app B).app m = 𝟙 _ := fun m => by
    refine ⟨B.map (constZeroIdx m) ≫
      Sigma.ι (fun α : Idx 0 m => (D.pb α).obj (B.obj 0)) (constZeroIdx m),
      by have := hB (constZeroIdx m)
         change (B.map (constZeroIdx m) ≫
           Sigma.ι (fun α : Idx 0 m => (D.pb α).obj (B.obj 0)) (constZeroIdx m)) ≫
           (Sigma.desc fun α : Idx 0 m => (D.pb α).map (𝟙 (B.obj 0)) ≫
             @inv _ _ _ _ (B.map α) (hB α)) = 𝟙 (B.obj m)
         rw [assoc, sigma_ι_desc, CategoryTheory.Functor.map_id, id_comp, IsIso.hom_inv_id],
      Sigma.desc fun α : Idx 0 m =>
        @inv _ _ _ _ (B.map α) (hB α) ≫ B.map (prependZero α) ≫
          Sigma.ι (fun β : Idx 1 m => (D.pb β).obj (B.obj 1)) (prependZero α), ?_⟩
    have hsAug : ∀ α : Idx 0 m,
        Sigma.ι (fun γ : Idx 0 m => (D.pb γ).obj (B.obj 0)) α ≫
          (sAug B hB).app m = @inv _ _ _ _ (B.map α) (hB α) := fun α => by
      change _ ≫ Sigma.desc _ = _; rw [sigma_ι_desc]; dsimp [revToCart]; simp
    apply Limits.colimit.hom_ext; rintro ⟨α⟩
    refine (Preadditive.comp_add _ _ _ _ _ _).trans (Eq.trans ?_ (comp_id _).symm)
    let ι0 (γ : Idx 0 m) : (D.pb γ).obj (B.obj 0) ⟶ ((sFunc 0).obj B).obj m :=
      Sigma.ι (fun δ : Idx 0 m => (D.pb δ).obj (B.obj 0)) γ
    change ι0 α ≫ ((sAug B hB).app m ≫ B.map (constZeroIdx m) ≫ ι0 (constZeroIdx m)) +
      ι0 α ≫ ((Sigma.desc fun γ : Idx 0 m => @inv _ _ _ _ (B.map γ) (hB γ) ≫
          B.map (prependZero γ) ≫
          Sigma.ι (fun β : Idx 1 m => (D.pb β).obj (B.obj 1)) (prependZero γ)) ≫
          ((sDiff 0).app B).app m) = ι0 α
    have hL1 : ι0 α ≫ ((sAug B hB).app m ≫ B.map (constZeroIdx m) ≫ ι0 (constZeroIdx m)) =
        @inv _ _ _ _ (B.map α) (hB α) ≫ B.map (constZeroIdx m) ≫ ι0 (constZeroIdx m) :=
      (assoc _ _ _).symm.trans (congrArg (· ≫ _) (hsAug α))
    have hL2 : ι0 α ≫ ((Sigma.desc fun γ : Idx 0 m => @inv _ _ _ _ (B.map γ) (hB γ) ≫
          B.map (prependZero γ) ≫
          Sigma.ι (fun β : Idx 1 m => (D.pb β).obj (B.obj 1)) (prependZero γ)) ≫
          ((sDiff 0).app B).app m) =
        @inv _ _ _ _ (B.map α) (hB α) ≫ B.map (prependZero α) ≫
          Sigma.ι (fun β : Idx 1 m => (D.pb β).obj (B.obj 1)) (prependZero α) ≫
          ((sDiff 0).app B).app m := by
      exact (sigma_ι_desc_assoc (fun γ : Idx 0 m => @inv _ _ _ _ (B.map γ) (hB γ) ≫
        B.map (prependZero γ) ≫
        Sigma.ι (fun β : Idx 1 m => (D.pb β).obj (B.obj 1)) (prependZero γ))
        α (((sDiff 0).app B).app m)).trans
        ((assoc _ _ _).trans (congrArg (_ ≫ ·) (assoc _ _ _)))
    have hsD0 : ((sDiff 0).app B).app m =
        ((sMap (SimplexCategory.δ (0 : Fin 2))).app B).app m -
        ((sMap (SimplexCategory.δ (1 : Fin 2))).app B).app m := by
      dsimp only [sDiff]
      rw [NatTrans.app_sum, Fin.sum_univ_two, sim_add_app]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        one_smul, neg_one_smul, NatTrans.app_neg,  sub_eq_add_neg]; rfl
    have hEq : ∀ i : Fin 2,
        B.map (prependZero α) ≫
          (Sigma.ι (fun β : Idx 1 m => (D.pb β).obj (B.obj 1)) (prependZero α) ≫
            ((sMap (SimplexCategory.δ i)).app B).app m) =
        B.map (SimplexCategory.δ i ≫ prependZero α) ≫
          ι0 (SimplexCategory.δ i ≫ prependZero α) := fun i => by
      refine (congrArg (B.map (prependZero α) ≫ ·)
        (sMap_app_ι (SimplexCategory.δ i) B m (prependZero α))).trans ?_
      dsimp only [ι0]; rw [B.map_comp]
      exact (congrArg (B.map (prependZero α) ≫ ·) (assoc _ _ _).symm).trans (assoc _ _ _).symm
    have hSub : @inv _ _ _ _ (B.map α) (hB α) ≫ B.map (prependZero α) ≫
          (Sigma.ι (fun β : Idx 1 m => (D.pb β).obj (B.obj 1)) (prependZero α) ≫
            ((sDiff 0).app B).app m) =
        @inv _ _ _ _ (B.map α) (hB α) ≫
          (B.map (SimplexCategory.δ (0 : Fin 2) ≫ prependZero α) ≫
            ι0 (SimplexCategory.δ (0 : Fin 2) ≫ prependZero α)) -
        @inv _ _ _ _ (B.map α) (hB α) ≫
          (B.map (SimplexCategory.δ (1 : Fin 2) ≫ prependZero α) ≫
            ι0 (SimplexCategory.δ (1 : Fin 2) ≫ prependZero α)) := by
      refine (congrArg (@inv _ _ _ _ (B.map α) (hB α) ≫ ·)
          ((congrArg (B.map (prependZero α) ≫ ·)
            ((congrArg (_ ≫ ·) hsD0).trans (Preadditive.comp_sub _ _ _))).trans
            ((Preadditive.comp_sub _ _ _).trans ?_))).trans
        (Preadditive.comp_sub _ _ _)
      exact congrArg₂ (· - ·) (hEq 0) (hEq 1)
    rw [hL1, hL2, hSub]
    have h0 : @inv _ _ _ _ (B.map α) (hB α) ≫
        (B.map (SimplexCategory.δ (0 : Fin 2) ≫ prependZero α) ≫
          ι0 (SimplexCategory.δ (0 : Fin 2) ≫ prependZero α)) = ι0 α := by
      rw [δ_zero_prependZero α, IsIso.inv_hom_id_assoc]
    have h1 : @inv _ _ _ _ (B.map α) (hB α) ≫
        (B.map (SimplexCategory.δ (1 : Fin 2) ≫ prependZero α) ≫
          ι0 (SimplexCategory.δ (1 : Fin 2) ≫ prependZero α)) =
        @inv _ _ _ _ (B.map α) (hB α) ≫ B.map (constZeroIdx m) ≫ ι0 (constZeroIdx m) := by
      rw [δ_one_prependZero_zero α]
    rw [h0, h1, add_sub_cancel]
  refine ⟨⟨fun _ _ hgh => simHom_ext fun m => by
    obtain ⟨r, hr, _⟩ := hSec m
    simpa [sim_comp_app, ← assoc, hr] using congrArg (r ≫ ·) (congrArg (·.app m) hgh)⟩, ?_⟩
  intro m
  obtain ⟨r, _, s, hs⟩ := hSec m
  refine sc_exact_of_homotopy _ s r ?_
  change s ≫ ((sDiff 0).app B).app m + (sAug B hB).app m ≫ r = 𝟙 _
  rw [add_comm]; exact hs

lemma exact_sDiff (B : D.Rev) (hB : B.IsCartesian) (p : ℕ) (m : ℕ) :
    (ShortComplex.mk (((sDiff (p + 1)).app B).app m) (((sDiff p).app B).app m)
      (congrArg (fun η => (η.app B).app m) (sDiff_comp p))).Exact := by
  have : ∀ {a b : ℕ} (γ : Idx a b), IsIso (B.map γ) := fun γ => hB γ
  let kMap : ∀ q : ℕ, ((sFunc q).obj B).obj m ⟶ ((sFunc (q + 1)).obj B).obj m := fun q =>
    Sigma.desc fun α : Idx q m =>
      @inv _ _ _ _ (B.map α) (hB α) ≫ B.map (prependZero α) ≫
        Sigma.ι (fun β : Idx (q + 1) m => (D.pb β).obj (B.obj (q + 1)))
          (prependZero α)
  refine sc_exact_of_homotopy _ (kMap (p + 1)) (kMap p) ?_
  apply Limits.colimit.hom_ext; rintro ⟨α⟩
  dsimp only [Discrete.functor_obj_eq_as]
  have hSumApp : ∀ {q r s : ℕ} (F : Fin q → ((sFunc r).obj B ⟶ (sFunc s).obj B)),
      (∑ i, F i).app m = ∑ i, (F i).app m := fun {q r s} F => by
    induction q with
    | zero => simp [sim_zero_app]
    | succ q ih => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, sim_add_app, ih]
  let ιq (q : ℕ) (γ : Idx q m) : (D.pb γ).obj (B.obj q) ⟶ ((sFunc q).obj B).obj m :=
    Sigma.ι (fun δ : Idx q m => (D.pb δ).obj (B.obj q)) γ
  have hStep : ∀ (q : ℕ) (i : Fin (q + 2)) (γ : Idx q m),
      @inv _ _ _ _ (B.map γ) (hB γ) ≫ B.map (prependZero γ) ≫
        ιq (q + 1) (prependZero γ) ≫ ((sMap (SimplexCategory.δ i)).app B).app m =
      @inv _ _ _ _ (B.map γ) (hB γ) ≫ B.map (SimplexCategory.δ i ≫ prependZero γ) ≫
        ιq q (SimplexCategory.δ i ≫ prependZero γ) := fun q i γ => by
    refine congrArg (@inv _ _ _ _ (B.map γ) (hB γ) ≫ ·)
      ((congrArg (B.map (prependZero γ) ≫ ·)
        (sMap_app_ι (SimplexCategory.δ i) B m (prependZero γ))).trans ?_)
    let u1 := B.map (prependZero γ)
    let u2 := (D.pb (prependZero γ)).map (B.map (SimplexCategory.δ i))
    let u3 := (D.pbComp (SimplexCategory.δ i) (prependZero γ)).inv.app (B.obj q)
    let u4 := ιq q (SimplexCategory.δ i ≫ prependZero γ)
    have hbm : B.map (SimplexCategory.δ i ≫ prependZero γ) = u1 ≫ u2 ≫ u3 := B.map_comp _ _
    exact (congrArg (u1 ≫ ·) (assoc u2 u3 u4).symm).trans
      ((assoc u1 (u2 ≫ u3) u4).symm.trans (congrArg (· ≫ u4) hbm.symm))
  have hL : ιq (p + 1) α ≫ (kMap (p + 1) ≫ ((sDiff (p + 1)).app B).app m) =
      ιq (p + 1) α - ιq (p + 1) α ≫ (((sDiff p).app B).app m ≫ kMap p) := by
    dsimp only [sDiff]
    rw [NatTrans.app_sum, NatTrans.app_sum, hSumApp, hSumApp]
    have hk_ι : ∀ (q : ℕ) (γ : Idx q m), ιq q γ ≫ kMap q =
        @inv _ _ _ _ (B.map γ) (hB γ) ≫ B.map (prependZero γ) ≫ ιq (q + 1) (prependZero γ) :=
      fun q γ => sigma_ι_desc _ γ
    simp only [NatTrans.app_zsmul, sim_zsmul_app, Preadditive.comp_sum, Preadditive.sum_comp,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← assoc (ιq (p + 1) α) (kMap (p + 1)),
      hk_ι, assoc, hStep (p + 1)]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul]
    have h0 : @inv _ _ _ _ (B.map α) (hB α) ≫ B.map (SimplexCategory.δ 0 ≫ prependZero α) ≫
        ιq (p + 1) (SimplexCategory.δ 0 ≫ prependZero α) = ιq (p + 1) α := by
      rw [δ_zero_prependZero α, IsIso.inv_hom_id_assoc]
    rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_inj]
    congr 1
    have hInv : ((D.pb α).map (B.map (SimplexCategory.δ i)) ≫
          (D.pbComp (SimplexCategory.δ i) α).inv.app (B.obj p)) ≫
        @inv _ _ _ _ (B.map (SimplexCategory.δ i ≫ α)) (hB _) =
        @inv _ _ _ _ (B.map α) (hB α) := by
      have := hB α; have := hB (SimplexCategory.δ i ≫ α)
      rw [← cancel_epi (B.map α), IsIso.hom_inv_id, ← assoc,
        ← B.map_comp (SimplexCategory.δ i) α, IsIso.hom_inv_id]
    symm
    refine ((assoc _ _ _).symm.trans
      (congrArg (· ≫ kMap p) (sMap_app_ι (SimplexCategory.δ i) B m α))).trans ?_
    refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) ((assoc _ _ _).trans
      (congrArg (_ ≫ ·) (hk_ι p (SimplexCategory.δ i ≫ α))))).trans ?_)
    rw [← assoc, ← assoc, hInv, δ_succ_prependZero]
  refine (Preadditive.comp_add _ _ _ _ _ _).trans (Eq.trans ?_ (comp_id _).symm)
  change ιq (p + 1) α ≫ (kMap (p + 1) ≫ ((sDiff (p + 1)).app B).app m) +
    ιq (p + 1) α ≫ (((sDiff p).app B).app m ≫ kMap p) = ιq (p + 1) α
  exact (congrArg (· + ιq (p + 1) α ≫ (((sDiff p).app B).app m ≫ kMap p)) hL).trans
    (sub_add_cancel _ _)

end

end FibData

section Setup

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Shorthand for simplicial arrows `[p] ⟶ [m]`. -/

lemma simHom_ext {F₁ F₂ : SimplicialSheaf G X} {f g : F₁ ⟶ F₂}
    (h : ∀ n, f.app n = g.app n) : f = g := by
  cases f; cases g; cases funext h; rfl

lemma revHom_ext {F₁ F₂ : RevSimplicialSheaf G X} {f g : F₁ ⟶ F₂}
    (h : ∀ n, f.app n = g.app n) : f = g := by
  cases f; cases g; cases funext h; rfl

lemma sim_id_app (F : SimplicialSheaf G X) (n : ℕ) :
    (𝟙 F : F ⟶ F).app n = 𝟙 (F.obj n) := rfl

lemma sim_comp_app {F₁ F₂ F₃ : SimplicialSheaf G X}
    (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃) (n : ℕ) : (f ≫ g).app n = f.app n ≫ g.app n := rfl

lemma sim_zero_app (F₁ F₂ : SimplicialSheaf G X) (n : ℕ) :
    (0 : F₁ ⟶ F₂).app n = 0 := rfl

lemma sim_add_app {F₁ F₂ : SimplicialSheaf G X} (f g : F₁ ⟶ F₂) (n : ℕ) :
    (f + g).app n = f.app n + g.app n := rfl

lemma sim_neg_app {F₁ F₂ : SimplicialSheaf G X} (f : F₁ ⟶ F₂) (n : ℕ) :
    (-f).app n = -f.app n := rfl

lemma sim_sub_app {F₁ F₂ : SimplicialSheaf G X} (f g : F₁ ⟶ F₂) (n : ℕ) :
    (f - g).app n = f.app n - g.app n := rfl

lemma sim_zsmul_app {F₁ F₂ : SimplicialSheaf G X} (k : ℤ) (f : F₁ ⟶ F₂) (n : ℕ) :
    (k • f).app n = k • f.app n := rfl

lemma rev_id_app (F : RevSimplicialSheaf G X) (n : ℕ) :
    (𝟙 F : F ⟶ F).app n = 𝟙 (F.obj n) := rfl

lemma rev_comp_app {F₁ F₂ F₃ : RevSimplicialSheaf G X}
    (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃) (n : ℕ) : (f ≫ g).app n = f.app n ≫ g.app n := rfl

lemma rev_zero_app (F₁ F₂ : RevSimplicialSheaf G X) (n : ℕ) :
    (0 : F₁ ⟶ F₂).app n = 0 := rfl

lemma rev_add_app {F₁ F₂ : RevSimplicialSheaf G X} (f g : F₁ ⟶ F₂) (n : ℕ) :
    (f + g).app n = f.app n + g.app n := rfl

lemma rev_neg_app {F₁ F₂ : RevSimplicialSheaf G X} (f : F₁ ⟶ F₂) (n : ℕ) :
    (-f).app n = -f.app n := rfl

lemma rev_sub_app {F₁ F₂ : RevSimplicialSheaf G X} (f g : F₁ ⟶ F₂) (n : ℕ) :
    (f - g).app n = f.app n - g.app n := rfl

lemma rev_zsmul_app {F₁ F₂ : RevSimplicialSheaf G X} (k : ℤ) (f : F₁ ⟶ F₂) (n : ℕ) :
    (k • f).app n = k • f.app n := rfl

/-! ### Pullback and pushforward coherence lemmas -/

lemma pf_eqToHom_app {n m : ℕ} {α β : Idx n m} (h : α = β)
    (F : LevelSheaf G X m) (U : (Opens (actionObj G X n))ᵒᵖ) :
    (eqToHom (by rw [h]) :
      (actionPushforward G X α).obj F ⟶ (actionPushforward G X β).obj F).hom.app U =
      F.obj.map (eqToHom (by rw [h])) := by
  subst h; simp only [eqToHom_refl]; exact (F.obj.map_id _).symm

lemma actionMap_id_pt (n : ℕ) (p : actionObj G X n) :
    actionMap G X (𝟙 (SimplexCategory.mk n)) p = p := by
  refine Prod.ext (funext fun j => ?_) ?_
  · change (prefixProd G p.1 j.castSucc)⁻¹ * (prefixProd G p.1 j.castSucc * p.1 j) = p.1 j
    exact inv_mul_cancel_left _ _
  · change (1 : G)⁻¹ • p.2 = p.2
    simp

lemma actionMap_comp_pt {n m k : ℕ} (α : Idx n m) (β : Idx m k) (p : actionObj G X k) :
    actionMap G X (α ≫ β) p = actionMap G X α (actionMap G X β p) := by
  have hPref : ∀ r : Fin (m + 1),
      prefixProd G (actionMap G X β p).1 r =
        (prefixProd G p.1 (β.toOrderHom 0))⁻¹ * prefixProd G p.1 (β.toOrderHom r) := by
    refine Fin.induction ?_ (fun j ih => ?_)
    · change (1 : G) = _; simp
    · change prefixProd G (actionMap G X β p).1 j.castSucc *
        ((prefixProd G p.1 (β.toOrderHom j.castSucc))⁻¹ *
          prefixProd G p.1 (β.toOrderHom j.succ)) = _
      rw [ih, mul_assoc, mul_inv_cancel_left]
  refine Prod.ext (funext fun j => ?_) ?_
  · change (prefixProd G p.1 (β.toOrderHom (α.toOrderHom j.castSucc)))⁻¹ *
        prefixProd G p.1 (β.toOrderHom (α.toOrderHom j.succ)) =
      (prefixProd G (actionMap G X β p).1 (α.toOrderHom j.castSucc))⁻¹ *
        prefixProd G (actionMap G X β p).1 (α.toOrderHom j.succ)
    rw [hPref, hPref, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  · change (prefixProd G p.1 (β.toOrderHom (α.toOrderHom 0)))⁻¹ • p.2 =
      (prefixProd G (actionMap G X β p).1 (α.toOrderHom 0))⁻¹ •
        ((prefixProd G p.1 (β.toOrderHom 0))⁻¹ • p.2)
    rw [hPref, mul_inv_rev, inv_inv]
    exact (congrArg (· • p.2) (mul_inv_cancel_right _ _)).symm.trans (mul_smul _ _ p.2)

lemma pfId_hom_app_val (n : ℕ) (F : LevelSheaf G X n) (U : (Opens (actionObj G X n))ᵒᵖ) :
    ∃ h : ((Opens.map (actionMap G X (𝟙 (SimplexCategory.mk n)))).op.obj U) = U,
      ((actionPushforwardId G X n).hom.app F).hom.app U = F.obj.map (eqToHom h) :=
  ⟨congrArg op (Opens.ext (Set.ext fun p =>
    iff_of_eq (congrArg (· ∈ (U.unop : Set (actionObj G X n))) (actionMap_id_pt n p)))), rfl⟩

lemma pfComp_hom_app_val {n m k : ℕ} (α : Idx n m) (β : Idx m k)
    (F : LevelSheaf G X k) (U : (Opens (actionObj G X n))ᵒᵖ) :
    ∃ h : ((Opens.map (actionMap G X (α ≫ β))).op.obj U) =
        ((Opens.map (actionMap G X β)).op.obj ((Opens.map (actionMap G X α)).op.obj U)),
      ((actionPushforwardComp G X α β).hom.app F).hom.app U = F.obj.map (eqToHom h) :=
  ⟨congrArg op (Opens.ext (Set.ext fun p =>
    iff_of_eq (congrArg (· ∈ (U.unop : Set (actionObj G X n))) (actionMap_comp_pt α β p)))), rfl⟩

lemma pf_map_app {n m : ℕ} (α : Idx n m) {F₁ F₂ : LevelSheaf G X m} (g : F₁ ⟶ F₂)
    (U : (Opens (actionObj G X n))ᵒᵖ) :
    ((actionPushforward G X α).map g).hom.app U =
      g.hom.app ((Opens.map (actionMap G X α)).op.obj U) := rfl

lemma pf_obj_map {n m : ℕ} (α : Idx n m) (F : LevelSheaf G X m)
    {U V : (Opens (actionObj G X n))ᵒᵖ} (h : U = V) :
    ((actionPushforward G X α).obj F).obj.map (eqToHom h) =
      F.obj.map (eqToHom (congrArg ((Opens.map (actionMap G X α)).op.obj) h)) := by
  subst h; rfl

lemma pfComp_id_left {n m : ℕ} (α : Idx n m) (F : LevelSheaf G X m) :
    (actionPushforwardComp G X (𝟙 (SimplexCategory.mk n)) α).hom.app F ≫
      (actionPushforwardId G X n).hom.app ((actionPushforward G X α).obj F) =
      (eqToHom (by rw [id_comp]) :
        (actionPushforward G X (𝟙 _ ≫ α)).obj F ⟶ (actionPushforward G X α).obj F) := by
  apply ObjectProperty.hom_ext; apply NatTrans.ext; funext U
  obtain ⟨h₁, e₁⟩ := pfComp_hom_app_val (G := G) (X := X) (𝟙 _) α F U
  obtain ⟨h₂, e₂⟩ := pfId_hom_app_val (G := G) (X := X) n ((actionPushforward G X α).obj F) U
  change ((actionPushforwardComp G X (𝟙 _) α).hom.app F).hom.app U ≫
    ((actionPushforwardId G X n).hom.app ((actionPushforward G X α).obj F)).hom.app U = _
  rw [e₁, e₂, pf_obj_map α F h₂, pf_eqToHom_app (id_comp α) F U]
  exact (F.obj.map_comp _ _).symm.trans (by rw [eqToHom_trans])

lemma pfComp_id_right {n m : ℕ} (α : Idx n m) (F : LevelSheaf G X m) :
    (actionPushforwardComp G X α (𝟙 (SimplexCategory.mk m))).hom.app F ≫
      (actionPushforward G X α).map ((actionPushforwardId G X m).hom.app F) =
      (eqToHom (by rw [comp_id]) :
        (actionPushforward G X (α ≫ 𝟙 _)).obj F ⟶ (actionPushforward G X α).obj F) := by
  apply ObjectProperty.hom_ext; apply NatTrans.ext; funext U
  obtain ⟨h₁, e₁⟩ := pfComp_hom_app_val (G := G) (X := X) α (𝟙 _) F U
  obtain ⟨h₂, e₂⟩ := pfId_hom_app_val (G := G) (X := X) m F
    ((Opens.map (actionMap G X α)).op.obj U)
  change ((actionPushforwardComp G X α (𝟙 _)).hom.app F).hom.app U ≫
    ((actionPushforward G X α).map ((actionPushforwardId G X m).hom.app F)).hom.app U = _
  rw [e₁, pf_map_app, e₂, pf_eqToHom_app (comp_id α) F U]
  exact (F.obj.map_comp _ _).symm.trans (by rw [eqToHom_trans])

lemma pfComp_assoc {n m k l : ℕ} (α : Idx n m) (β : Idx m k) (γ : Idx k l)
    (F : LevelSheaf G X l) :
    (actionPushforwardComp G X (α ≫ β) γ).hom.app F ≫
      (actionPushforwardComp G X α β).hom.app ((actionPushforward G X γ).obj F) =
      (eqToHom (by rw [assoc]) : (actionPushforward G X ((α ≫ β) ≫ γ)).obj F ⟶
        (actionPushforward G X (α ≫ β ≫ γ)).obj F) ≫
        (actionPushforwardComp G X α (β ≫ γ)).hom.app F ≫
        (actionPushforward G X α).map ((actionPushforwardComp G X β γ).hom.app F) := by
  apply ObjectProperty.hom_ext; apply NatTrans.ext; funext U
  obtain ⟨h₁, e₁⟩ := pfComp_hom_app_val (G := G) (X := X) (α ≫ β) γ F U
  obtain ⟨h₂, e₂⟩ := pfComp_hom_app_val (G := G) (X := X) α β
    ((actionPushforward G X γ).obj F) U
  obtain ⟨h₃, e₃⟩ := pfComp_hom_app_val (G := G) (X := X) α (β ≫ γ) F U
  obtain ⟨h₄, e₄⟩ := pfComp_hom_app_val (G := G) (X := X) β γ F
    ((Opens.map (actionMap G X α)).op.obj U)
  change ((actionPushforwardComp G X (α ≫ β) γ).hom.app F).hom.app U ≫
    ((actionPushforwardComp G X α β).hom.app ((actionPushforward G X γ).obj F)).hom.app U =
    (eqToHom _ : (actionPushforward G X ((α ≫ β) ≫ γ)).obj F ⟶
      (actionPushforward G X (α ≫ β ≫ γ)).obj F).hom.app U ≫
      ((actionPushforwardComp G X α (β ≫ γ)).hom.app F).hom.app U ≫
      ((actionPushforward G X α).map ((actionPushforwardComp G X β γ).hom.app F)).hom.app U
  rw [e₁, e₂, pf_obj_map γ F h₂, pf_eqToHom_app (assoc α β γ) F U, e₃, pf_map_app, e₄]
  refine (F.obj.map_comp _ _).symm.trans (Eq.symm ?_)
  refine ((congrArg (_ ≫ ·) (F.obj.map_comp _ _).symm).trans (F.obj.map_comp _ _).symm).trans ?_
  simp only [eqToHom_trans]

lemma leftAdjointUniq_homEquiv {C D : Type*} [Category* C] [Category* D]
    {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ C} (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (e : G₁ ≅ G₂)
    (E : C) (M : D) (w : F₂.obj E ⟶ M) :
    adj₁.homEquiv E M
      ((Adjunction.leftAdjointUniq adj₁ (adj₂.ofNatIsoRight e.symm)).hom.app E ≫ w) =
      adj₂.homEquiv E M w ≫ e.inv.app M := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app adj₁ (adj₂.ofNatIsoRight e.symm) E
  rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, ← assoc, h]
  dsimp [Adjunction.ofNatIsoRight]
  rw [assoc, ← e.inv.naturality, ← assoc, ← Adjunction.homEquiv_unit]

lemma pbId_homEquiv (n : ℕ) (E M : LevelSheaf G X n) (w : E ⟶ M) :
    (actionAdjunction G X (𝟙 (SimplexCategory.mk n))).homEquiv E M
      ((actionPullbackId G X n).hom.app E ≫ w) =
      w ≫ (actionPushforwardId G X n).inv.app M :=
  leftAdjointUniq_homEquiv _ Adjunction.id (actionPushforwardId G X n) E M w

lemma pbComp_homEquiv {n m k : ℕ} (α : Idx n m) (β : Idx m k)
    (E : LevelSheaf G X n) (M : LevelSheaf G X k)
    (w : (actionPullback G X β).obj ((actionPullback G X α).obj E) ⟶ M) :
    (actionAdjunction G X (α ≫ β)).homEquiv E M
      ((actionPullbackComp G X α β).hom.app E ≫ w) =
      ((actionAdjunction G X α).comp (actionAdjunction G X β)).homEquiv E M w ≫
        (actionPushforwardComp G X α β).inv.app M :=
  leftAdjointUniq_homEquiv _ ((actionAdjunction G X α).comp (actionAdjunction G X β))
    (actionPushforwardComp G X α β) E M w

noncomputable def evalPlus (n : ℕ) : SimplicialSheaf G X ⥤ LevelSheaf G X n where
  obj F := F.obj n
  map f := f.app n

noncomputable def evalRev (n : ℕ) : RevSimplicialSheaf G X ⥤ LevelSheaf G X n where
  obj F := F.obj n
  map f := f.app n

instance instAdditiveEvalPlus (n : ℕ) : (evalPlus (G := G) (X := X) n).Additive where
instance instAdditiveEvalRev (n : ℕ) : (evalRev (G := G) (X := X) n).Additive where

noncomputable instance instPreservesHomologyEvalPlus (n : ℕ) :
    (evalPlus (G := G) (X := X) n).PreservesHomology where
  preservesKernels {F₁ F₂} f :=
    preservesLimit_of_preserves_limit_cone (SimplicialSheaf.kernelLimitCone f).isLimit
      { lift := fun s => kernel.lift (f.app n) (s.π.app WalkingParallelPair.zero) (by
          have h1 := s.π.naturality WalkingParallelPairHom.left
          have h2 := s.π.naturality WalkingParallelPairHom.right
          simpa [evalPlus, sim_zero_app] using h1.symm.trans h2)
        fac := fun s j => by
          cases j
          · exact kernel.lift_ι _ _ _
          · have h2 := s.π.naturality WalkingParallelPairHom.right
            have h1 := s.π.naturality WalkingParallelPairHom.left
            have h1' : s.π.app WalkingParallelPair.zero ≫ f.app n =
                s.π.app WalkingParallelPair.one := by simpa [evalPlus] using h1.symm
            exact (kernel.lift_ι_assoc _ _ _ (f.app n)).trans h1'
        uniq := fun s m hm => equalizer.hom_ext
          ((hm WalkingParallelPair.zero).trans (kernel.lift_ι _ _ _).symm) }
  preservesCokernels {F₁ F₂} f :=
    preservesColimit_of_preserves_colimit_cocone (SimplicialSheaf.cokernelColimitCocone f).isColimit
      { desc := fun s => cokernel.desc (f.app n) (s.ι.app WalkingParallelPair.one) (by
          have h1 := s.ι.naturality WalkingParallelPairHom.left
          have h2 := s.ι.naturality WalkingParallelPairHom.right
          simpa [evalPlus, sim_zero_app] using h1.trans h2.symm)
        fac := fun s j => by
          cases j
          · have h2 := s.ι.naturality WalkingParallelPairHom.right
            have h1 := s.ι.naturality WalkingParallelPairHom.left
            have h1' : f.app n ≫ s.ι.app WalkingParallelPair.one =
                s.ι.app WalkingParallelPair.zero := by simpa [evalPlus] using h1
            exact (assoc (f.app n) _ _).trans ((congrArg _ (cokernel.π_desc _ _ _)).trans h1')
          · exact cokernel.π_desc _ _ _
        uniq := fun s m hm => coequalizer.hom_ext
          ((hm WalkingParallelPair.one).trans (cokernel.π_desc _ _ _).symm) }

noncomputable instance instPreservesFiniteLimitsEvalPlus (n : ℕ) :
    PreservesFiniteLimits (evalPlus (G := G) (X := X) n) :=
  (evalPlus (G := G) (X := X) n).preservesFiniteLimits_of_preservesHomology

noncomputable instance instPreservesFiniteColimitsEvalPlus (n : ℕ) :
    PreservesFiniteColimits (evalPlus (G := G) (X := X) n) :=
  (evalPlus (G := G) (X := X) n).preservesFiniteColimits_of_preservesHomology

noncomputable instance instPreservesHomologyEvalRev (n : ℕ) :
    (evalRev (G := G) (X := X) n).PreservesHomology where
  preservesKernels {F₁ F₂} f :=
    preservesLimit_of_preserves_limit_cone (RevSimplicialSheaf.kernelLimitCone f).isLimit
      { lift := fun s => kernel.lift (f.app n) (s.π.app WalkingParallelPair.zero) (by
          have h1 := s.π.naturality WalkingParallelPairHom.left
          have h2 := s.π.naturality WalkingParallelPairHom.right
          simpa [evalRev, rev_zero_app] using h1.symm.trans h2)
        fac := fun s j => by
          cases j
          · exact kernel.lift_ι _ _ _
          · have h2 := s.π.naturality WalkingParallelPairHom.right
            have h1 := s.π.naturality WalkingParallelPairHom.left
            have h1' : s.π.app WalkingParallelPair.zero ≫ f.app n =
                s.π.app WalkingParallelPair.one := by simpa [evalRev] using h1.symm
            exact (kernel.lift_ι_assoc _ _ _ (f.app n)).trans h1'
        uniq := fun s m hm => equalizer.hom_ext
          ((hm WalkingParallelPair.zero).trans (kernel.lift_ι _ _ _).symm) }
  preservesCokernels {F₁ F₂} f :=
    preservesColimit_of_preserves_colimit_cocone
      (RevSimplicialSheaf.cokernelColimitCocone f).isColimit
      { desc := fun s => cokernel.desc (f.app n) (s.ι.app WalkingParallelPair.one) (by
          have h1 := s.ι.naturality WalkingParallelPairHom.left
          have h2 := s.ι.naturality WalkingParallelPairHom.right
          simpa [evalRev, rev_zero_app] using h1.trans h2.symm)
        fac := fun s j => by
          cases j
          · have h2 := s.ι.naturality WalkingParallelPairHom.right
            have h1 := s.ι.naturality WalkingParallelPairHom.left
            have h1' : f.app n ≫ s.ι.app WalkingParallelPair.one =
                s.ι.app WalkingParallelPair.zero := by simpa [evalRev] using h1
            exact (assoc (f.app n) _ _).trans ((congrArg _ (cokernel.π_desc _ _ _)).trans h1')
          · exact cokernel.π_desc _ _ _
        uniq := fun s m hm => coequalizer.hom_ext
          ((hm WalkingParallelPair.one).trans (cokernel.π_desc _ _ _).symm) }

noncomputable instance instPreservesFiniteLimitsEvalRev (n : ℕ) :
    PreservesFiniteLimits (evalRev (G := G) (X := X) n) :=
  (evalRev (G := G) (X := X) n).preservesFiniteLimits_of_preservesHomology

noncomputable instance instPreservesFiniteColimitsEvalRev (n : ℕ) :
    PreservesFiniteColimits (evalRev (G := G) (X := X) n) :=
  (evalRev (G := G) (X := X) n).preservesFiniteColimits_of_preservesHomology

lemma isZero_sim_iff (F : SimplicialSheaf G X) :
    IsZero F ↔ ∀ n, IsZero (F.obj n) := by
  refine ⟨fun h n => (evalPlus (G := G) (X := X) n).map_isZero h, fun h => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact simHom_ext fun n => (h n).eq_of_src _ _

lemma isZero_rev_iff (F : RevSimplicialSheaf G X) :
    IsZero F ↔ ∀ n, IsZero (F.obj n) := by
  refine ⟨fun h n => (evalRev (G := G) (X := X) n).map_isZero h, fun h => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact revHom_ext fun n => (h n).eq_of_src _ _

lemma exact_sim_iff (S : ShortComplex (SimplicialSheaf G X)) :
    S.Exact ↔ ∀ n, (S.map (evalPlus n)).Exact := by
  simp_rw [ShortComplex.exact_iff_isZero_homology]
  rw [isZero_sim_iff]
  exact forall_congr' fun n => (S.mapHomologyIso (evalPlus n)).isZero_iff.symm

lemma exact_rev_iff (S : ShortComplex (RevSimplicialSheaf G X)) :
    S.Exact ↔ ∀ n, (S.map (evalRev n)).Exact := by
  simp_rw [ShortComplex.exact_iff_isZero_homology]
  rw [isZero_rev_iff]
  exact forall_congr' fun n => (S.mapHomologyIso (evalRev n)).isZero_iff.symm

/-! ### Instantiation of `FibData` on equivariant simplicial sheaves -/

noncomputable def sheafFibData (G X : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] : FibData.{u} where
  L n := LevelSheaf G X n
  cat _ := inferInstance
  ab _ := inferInstance
  hasProd _ := inferInstance
  hasCoprod _ := inferInstance
  enoughInj _ := inferInstance
  pb α := actionPullback G X α
  pf α := actionPushforward G X α
  adj α := actionAdjunction G X α
  pbAdd _ := inferInstance
  pbLim _ := inferInstance
  pbColim α := (actionAdjunction G X α).leftAdjoint_preservesColimits
  pfId n := actionPushforwardId G X n
  pfComp α β := actionPushforwardComp G X α β
  pbId n := actionPullbackId G X n
  pbComp α β := actionPullbackComp G X α β
  pfComp_id_left α F := pfComp_id_left α F
  pfComp_id_right α F := pfComp_id_right α F
  pfComp_assoc α β γ F := pfComp_assoc α β γ F
  pbId_homEquiv n E M w := pbId_homEquiv n E M w
  pbComp_homEquiv α β E M w := pbComp_homEquiv α β E M w

def plusToFib : SimplicialSheaf G X ⥤ (sheafFibData G X).Plus where
  obj F := ⟨F.obj, F.map, F.map_id, F.map_comp⟩
  map f := ⟨f.app, f.naturality⟩

def fibToPlus : (sheafFibData G X).Plus ⥤ SimplicialSheaf G X where
  obj F := ⟨F.obj, F.map, F.map_id, F.map_comp⟩
  map f := ⟨f.app, f.naturality⟩

def revToFib : RevSimplicialSheaf G X ⥤ (sheafFibData G X).Rev where
  obj F := ⟨F.obj, F.map, F.map_id, F.map_comp⟩
  map f := ⟨f.app, f.naturality⟩

def fibToRev : (sheafFibData G X).Rev ⥤ RevSimplicialSheaf G X where
  obj F := ⟨F.obj, F.map, F.map_id, F.map_comp⟩
  map f := ⟨f.app, f.naturality⟩

instance instAdditivePlusToFib : (plusToFib (G := G) (X := X)).Additive where
instance instAdditiveFibToPlus : (fibToPlus (G := G) (X := X)).Additive where
instance instAdditiveRevToFib : (revToFib (G := G) (X := X)).Additive where
instance instAdditiveFibToRev : (fibToRev (G := G) (X := X)).Additive where

noncomputable def plusFibEquiv : SimplicialSheaf G X ≌ (sheafFibData G X).Plus where
  functor := plusToFib
  inverse := fibToPlus
  unitIso := Iso.refl _
  counitIso := Iso.refl _

noncomputable def revFibEquiv : RevSimplicialSheaf G X ≌ (sheafFibData G X).Rev where
  functor := revToFib
  inverse := fibToRev
  unitIso := Iso.refl _
  counitIso := Iso.refl _

lemma injective_plusToFib (I : SimplicialSheaf G X) [Injective I] :
    Injective ((plusToFib (G := G) (X := X)).obj I) :=
  injective_of_equiv (plusFibEquiv (G := G) (X := X)) I

lemma injective_fibToPlus (I : (sheafFibData G X).Plus) [Injective I] :
    Injective ((fibToPlus (G := G) (X := X)).obj I) :=
  injective_of_equiv (plusFibEquiv (G := G) (X := X)).symm I

lemma injective_fibToRev (I : (sheafFibData G X).Rev) [Injective I] :
    Injective ((fibToRev (G := G) (X := X)).obj I) :=
  injective_of_equiv (revFibEquiv (G := G) (X := X)).symm I

noncomputable instance instEnoughInjectivesSimplicialSheaf :
    EnoughInjectives (SimplicialSheaf G X) where
  presentation A :=
    let p := (EnoughInjectives.presentation ((plusToFib (G := G) (X := X)).obj A)).some
    have : Injective p.J := p.injective
    have : Mono p.f := p.mono
    have hM : Mono (fibToPlus.map p.f) :=
      ⟨fun u v h => simHom_ext fun n =>
        have h' : plusToFib.map u = plusToFib.map v := (cancel_mono p.f).mp
          (FibData.simHom_ext fun k => congrArg (fun w => w.app k) h)
        congrArg (fun w => w.app n) h'⟩
    ⟨{ J := fibToPlus.obj p.J, injective := injective_fibToPlus p.J,
       f := fibToPlus.map p.f, mono := hM }⟩

noncomputable instance instHasCoproductsZeroRev :
    HasCoproducts.{0} (RevSimplicialSheaf G X) :=
  fun _ =>
    have : (revToFib (G := G) (X := X)).IsEquivalence :=
      (revFibEquiv (G := G) (X := X)).isEquivalence_functor
    Adjunction.hasColimitsOfShape_of_equivalence (revToFib (G := G) (X := X))

noncomputable def cFunc (p : ℕ) : SimplicialSheaf G X ⥤ RevSimplicialSheaf G X :=
  plusToFib ⋙ FibData.cFunc (D := sheafFibData G X) p ⋙ fibToRev

noncomputable def sFunc (p : ℕ) : RevSimplicialSheaf G X ⥤ SimplicialSheaf G X :=
  revToFib ⋙ FibData.sFunc (D := sheafFibData G X) p ⋙ fibToPlus

instance instAdditiveCFunc (p : ℕ) : (cFunc (G := G) (X := X) p).Additive where
  map_add {_ _ f g} := revHom_ext fun n => congrArg (fun w => w.app n)
    ((FibData.cFunc (D := sheafFibData G X) p).map_add
      (f := plusToFib.map f) (g := plusToFib.map g))

instance instAdditiveSFunc (p : ℕ) : (sFunc (G := G) (X := X) p).Additive where
  map_add {_ _ f g} := simHom_ext fun n => congrArg (fun w => w.app n)
    ((FibData.sFunc (D := sheafFibData G X) p).map_add
      (f := revToFib.map f) (g := revToFib.map g))

lemma cFunc_map_exact (p : ℕ) (S : ShortComplex (SimplicialSheaf G X)) (hS : S.Exact) :
    (S.map (cFunc (G := G) (X := X) p)).Exact :=
  (exact_rev_iff _).mpr fun m =>
    FibData.rFunc_map_exact (D := sheafFibData G X) p
      (ShortComplex.mk (S.f.app p) (S.g.app p) (congrArg (fun w => w.app p) S.zero))
      ((exact_sim_iff S).mp hS p) m

noncomputable instance instPreservesFiniteLimitsCFunc (p : ℕ) :
    PreservesFiniteLimits (cFunc (G := G) (X := X) p) :=
  (((cFunc (G := G) (X := X) p).exact_tfae.out 1 3 rfl rfl).mp (cFunc_map_exact p)).1

noncomputable instance instPreservesFiniteColimitsCFunc (p : ℕ) :
    PreservesFiniteColimits (cFunc (G := G) (X := X) p) :=
  (((cFunc (G := G) (X := X) p).exact_tfae.out 1 3 rfl rfl).mp (cFunc_map_exact p)).2

lemma injective_cFunc (p : ℕ) (I : SimplicialSheaf G X) [Injective I] :
    Injective ((cFunc (G := G) (X := X) p).obj I) :=
  have : Injective (plusToFib.obj I) := injective_plusToFib I
  have : Injective ((FibData.cFunc (D := sheafFibData G X) p).obj (plusToFib.obj I)) :=
    FibData.injective_cFunc p (plusToFib.obj I)
  injective_fibToRev _

noncomputable def csEquiv (p : ℕ) (B : RevSimplicialSheaf G X)
    (A : SimplicialSheaf G X) : (B ⟶ (cFunc p).obj A) ≃+ ((sFunc p).obj B ⟶ A) where
  toFun φ := fibToPlus.map
    (FibData.csEquiv p (revToFib.obj B) (plusToFib.obj A) (revToFib.map φ))
  invFun ψ := fibToRev.map
    ((FibData.csEquiv p (revToFib.obj B) (plusToFib.obj A)).symm (plusToFib.map ψ))
  left_inv φ := revHom_ext fun n => congrArg (·.app n)
    ((FibData.csEquiv p (revToFib.obj B) (plusToFib.obj A)).left_inv (revToFib.map φ))
  right_inv ψ := simHom_ext fun n => congrArg (·.app n)
    ((FibData.csEquiv p (revToFib.obj B) (plusToFib.obj A)).right_inv (plusToFib.map ψ))
  map_add' φ₁ φ₂ := simHom_ext fun n => congrArg (·.app n)
    ((FibData.csEquiv p (revToFib.obj B) (plusToFib.obj A)).map_add
      (revToFib.map φ₁) (revToFib.map φ₂))

lemma csEquiv_comp_right (p : ℕ) (B : RevSimplicialSheaf G X)
    {A₁ A₂ : SimplicialSheaf G X} (φ : B ⟶ (cFunc p).obj A₁) (g : A₁ ⟶ A₂) :
    csEquiv p B A₂ (φ ≫ (cFunc p).map g) = csEquiv p B A₁ φ ≫ g :=
  congrArg fibToPlus.map
    (FibData.csEquiv_comp_right p (revToFib.obj B) (revToFib.map φ) (plusToFib.map g))

noncomputable def cDiff (p : ℕ) : cFunc (G := G) (X := X) p ⟶ cFunc (p + 1) :=
  Functor.whiskerLeft plusToFib
    (Functor.whiskerRight (FibData.cDiff (D := sheafFibData G X) p) fibToRev)

noncomputable def sDiff (p : ℕ) : sFunc (G := G) (X := X) (p + 1) ⟶ sFunc p :=
  Functor.whiskerLeft revToFib
    (Functor.whiskerRight (FibData.sDiff (D := sheafFibData G X) p) fibToPlus)

lemma cDiff_comp (p : ℕ) : cDiff (G := G) (X := X) p ≫ cDiff (p + 1) = 0 :=
  NatTrans.ext (funext fun A => congrArg fibToRev.map
    (NatTrans.congr_app (FibData.cDiff_comp (D := sheafFibData G X) p) (plusToFib.obj A)))

lemma sDiff_comp (p : ℕ) : sDiff (G := G) (X := X) (p + 1) ≫ sDiff p = 0 :=
  NatTrans.ext (funext fun B => congrArg fibToPlus.map
    (NatTrans.congr_app (FibData.sDiff_comp (D := sheafFibData G X) p) (revToFib.obj B)))

lemma csEquiv_cDiff (p : ℕ) (B : RevSimplicialSheaf G X) (A : SimplicialSheaf G X)
    (φ : B ⟶ (cFunc p).obj A) :
    csEquiv (p + 1) B A (φ ≫ (cDiff p).app A) = (sDiff p).app B ≫ csEquiv p B A φ :=
  congrArg fibToPlus.map
    (FibData.csEquiv_cDiff p (revToFib.obj B) (plusToFib.obj A) (revToFib.map φ))

noncomputable def cartToRev (A : SimplicialSheaf G X) (hA : A.IsCartesian) :
    RevSimplicialSheaf G X :=
  fibToRev.obj (FibData.cartToRev (plusToFib.obj A) (fun α => hA α))

lemma isCartesian_cartToRev (A : SimplicialSheaf G X) (hA : A.IsCartesian) :
    (cartToRev A hA).IsCartesian :=
  fun _ _ α => FibData.isCartesian_cartToRev (plusToFib.obj A) (fun β => hA β) α

noncomputable def revToCart (B : RevSimplicialSheaf G X) (hB : B.IsCartesian) :
    SimplicialSheaf G X :=
  fibToPlus.obj (FibData.revToCart (revToFib.obj B) (fun α => hB α))

lemma isCartesian_revToCart (B : RevSimplicialSheaf G X) (hB : B.IsCartesian) :
    (revToCart B hB).IsCartesian :=
  fun _ _ α => FibData.isCartesian_revToCart (revToFib.obj B) (fun β => hB β) α

noncomputable def cartToRevRevToCartIso (B : RevSimplicialSheaf G X)
    (hB : B.IsCartesian) : cartToRev (revToCart B hB) (isCartesian_revToCart B hB) ≅ B :=
  fibToRev.mapIso (FibData.cartToRevRevToCartIso (revToFib.obj B) (fun α => hB α))

noncomputable def revToCartCartToRevIso (A : SimplicialSheaf G X)
    (hA : A.IsCartesian) : revToCart (cartToRev A hA) (isCartesian_cartToRev A hA) ≅ A :=
  fibToPlus.mapIso (FibData.revToCartCartToRevIso (plusToFib.obj A) (fun α => hA α))

noncomputable def cAug (A : SimplicialSheaf G X) (hA : A.IsCartesian) :
    cartToRev A hA ⟶ (cFunc 0).obj A :=
  fibToRev.map (FibData.cAug (plusToFib.obj A) (fun α => hA α))

noncomputable def sAug (B : RevSimplicialSheaf G X) (hB : B.IsCartesian) :
    (sFunc 0).obj B ⟶ revToCart B hB :=
  fibToPlus.map (FibData.sAug (revToFib.obj B) (fun α => hB α))

lemma cAug_cDiff (A : SimplicialSheaf G X) (hA : A.IsCartesian) :
    cAug A hA ≫ (cDiff 0).app A = 0 :=
  congrArg fibToRev.map (FibData.cAug_cDiff (plusToFib.obj A) (fun α => hA α))

lemma sDiff_sAug (B : RevSimplicialSheaf G X) (hB : B.IsCartesian) :
    (sDiff 0).app B ≫ sAug B hB = 0 :=
  congrArg fibToPlus.map (FibData.sDiff_sAug (revToFib.obj B) (fun α => hB α))

lemma csEquiv_cAug (A : SimplicialSheaf G X) (hA : A.IsCartesian)
    {I : SimplicialSheaf G X} (g : A ⟶ I) :
    csEquiv 0 (cartToRev A hA) I (cAug A hA ≫ (cFunc 0).map g) =
      sAug (cartToRev A hA) (isCartesian_cartToRev A hA) ≫
        (revToCartCartToRevIso A hA).hom ≫ g :=
  congrArg fibToPlus.map (FibData.csEquiv_cAug (plusToFib.obj A) (fun α => hA α) (plusToFib.map g))

lemma exact_cAug_zero (A : SimplicialSheaf G X) (hA : A.IsCartesian) :
    Mono (cAug A hA) ∧
      (ShortComplex.mk (cAug A hA) ((cDiff 0).app A) (cAug_cDiff A hA)).Exact := by
  obtain ⟨_, hEx⟩ := FibData.exact_cAug_zero (plusToFib.obj A) (fun α => hA α)
  exact ⟨⟨fun u v h => revHom_ext fun n =>
    have h' : revToFib.map u = revToFib.map v :=
      (cancel_mono (FibData.cAug (plusToFib.obj A) (fun α => hA α))).mp
        (FibData.revHom_ext fun k => congrArg (fun w => w.app k) h)
    congrArg (fun w => w.app n) h'⟩,
    (exact_rev_iff _).mpr hEx⟩

lemma exact_cDiff (A : SimplicialSheaf G X) (hA : A.IsCartesian) (p : ℕ) :
    (ShortComplex.mk ((cDiff p).app A) ((cDiff (p + 1)).app A)
      (congrArg (fun η => η.app A) (cDiff_comp p))).Exact :=
  (exact_rev_iff _).mpr (FibData.exact_cDiff (plusToFib.obj A) (fun α => hA α) p)

lemma exact_sAug_zero (B : RevSimplicialSheaf G X) (hB : B.IsCartesian) :
    Epi (sAug B hB) ∧
      (ShortComplex.mk ((sDiff 0).app B) (sAug B hB) (sDiff_sAug B hB)).Exact := by
  obtain ⟨_, hEx⟩ := FibData.exact_sAug_zero (revToFib.obj B) (fun α => hB α)
  exact ⟨⟨fun u v h => simHom_ext fun n =>
    have h' : plusToFib.map u = plusToFib.map v :=
      (cancel_epi (FibData.sAug (revToFib.obj B) (fun α => hB α))).mp
        (FibData.simHom_ext fun k => congrArg (fun w => w.app k) h)
    congrArg (fun w => w.app n) h'⟩,
    (exact_sim_iff _).mpr hEx⟩

lemma exact_sDiff (B : RevSimplicialSheaf G X) (hB : B.IsCartesian) (p : ℕ) :
    (ShortComplex.mk ((sDiff (p + 1)).app B) ((sDiff p).app B)
      (congrArg (fun η => η.app B) (sDiff_comp p))).Exact :=
  (exact_sim_iff _).mpr (FibData.exact_sDiff (revToFib.obj B) (fun α => hB α) p)

end Setup

/-! ### Bounded-below bicomplexes: finite degreewise biproducts, acyclicity, and exactness -/

section Bicomplex

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]

lemma injective_biproduct_fin [HasFiniteBiproducts 𝒜] :
    ∀ (n : ℕ) (F : Fin n → 𝒜), (∀ r, Injective (F r)) → Injective (⨁ F)
  | 0, F, _ =>
      { factors := fun g _ _ =>
          ⟨0, by rw [comp_zero]; ext ⟨r, hr⟩; exact absurd hr (Nat.not_lt_zero r)⟩ }
  | n + 1, F, hF =>
      { factors := fun g f _ =>
          ⟨biproduct.lift fun r =>
              have := hF r
              Injective.factorThru (g ≫ biproduct.π F r) f,
            by ext r; have := hF r; simp⟩ }

lemma eqToHom_XX_eq (D : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ)) {q₁ q₂ p₁ p₂ : ℤ}
    (hq : q₁ = q₂) (hp : p₁ = p₂) : (D.X q₁).X p₁ = (D.X q₂).X p₂ := by
  subst hq; subst hp; rfl

lemma eqToHom_XX_ιTotal [HasCoproducts.{0} 𝒜] (D : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ)) {q₁ q₂ p₁
  p₂ : ℤ}
    (hq : q₁ = q₂) (hp : p₁ = p₂) (s : ℤ) (h₂ : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (q₂, p₂) =
      s) :
    eqToHom (eqToHom_XX_eq D hq hp) ≫ D.ιTotal (.up ℤ) q₂ p₂ s h₂ =
      D.ιTotal (.up ℤ) q₁ p₁ s (by subst hq; subst hp; exact h₂) := by
  subst hq; subst hp; simp

noncomputable def totalBiprodIso [HasCoproducts.{0} 𝒜] [HasFiniteBiproducts 𝒜] (D :
  HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ))
    (a b : ℤ) (hZero : ∀ q p, (q < a ∨ p < b) → IsZero ((D.X q).X p)) (s : ℤ) :
    (D.total (.up ℤ)).X s ≅
      ⨁ (fun r : Fin (s + 1 - a - b).toNat => (D.X (a + r)).X (s - (a + r))) where
  hom := D.totalDesc fun q p h =>
    if hqb : a ≤ q ∧ b ≤ p then
      eqToHom (eqToHom_XX_eq D
        (show q = a + ((q - a).toNat : ℤ) by omega)
        (show p = s - (a + ((q - a).toNat : ℤ)) by change q + p = s at h; omega)) ≫
        biproduct.ι
          (fun r : Fin (s + 1 - a - b).toNat => (D.X (a + r)).X (s - (a + r)))
          ⟨(q - a).toNat, by change q + p = s at h; omega⟩
    else 0
  inv := biproduct.desc fun r : Fin (s + 1 - a - b).toNat =>
    D.ιTotal (.up ℤ) (a + r) (s - (a + r)) s (by change (a + ↑r) + (s - (a + ↑r)) = s; omega)
  hom_inv_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro q p h
    rw [HomologicalComplex₂.ι_totalDesc_assoc, comp_id]
    split_ifs with hqb
    · rw [assoc, biproduct.ι_desc, eqToHom_XX_ιTotal]
      · omega
      · change q + p = s at h; omega
    · rw [zero_comp]
      exact (hZero q p (by omega)).eq_of_src _ _
  inv_hom_id := by
    apply biproduct.hom_ext'; intro r₁
    rw [biproduct.ι_desc_assoc, HomologicalComplex₂.ι_totalDesc, comp_id]
    have hqb : a ≤ a + (r₁ : ℤ) ∧ b ≤ s - (a + (r₁ : ℤ)) := ⟨by omega, by omega⟩
    rw [dif_pos hqb]
    have hr : (⟨(a + (r₁ : ℤ) - a).toNat, (by omega)⟩ : Fin (s + 1 - a - b).toNat) = r₁ := by
      ext; dsimp; omega
    have hEq : ∀ (r' : Fin (s + 1 - a - b).toNat) (hr' : r' = r₁),
        eqToHom (eqToHom_XX_eq D
          (show a + (r₁ : ℤ) = a + (r' : ℤ) by rw [hr'])
          (show s - (a + (r₁ : ℤ)) = s - (a + (r' : ℤ)) by rw [hr'])) ≫
          biproduct.ι (fun r : Fin (s + 1 - a - b).toNat => (D.X (a + r)).X (s - (a + r))) r' =
        biproduct.ι (fun r : Fin (s + 1 - a - b).toNat => (D.X (a + r)).X (s - (a + r))) r₁ := by
      rintro _ rfl; simp
    have hEq' := hEq ⟨(a + (r₁ : ℤ) - a).toNat, by omega⟩ hr
    exact hEq'

lemma total_isStrictlyGE_of_zero [HasCoproducts.{0} 𝒜] (D : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ))
    (a b : ℤ) (hZero : ∀ q p, (q < a ∨ p < b) → IsZero ((D.X q).X p)) :
    CochainComplex.IsStrictlyGE (D.total (.up ℤ)) (a + b) := by
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := 𝒜)
  rw [CochainComplex.isStrictlyGE_iff]
  intro s hs
  refine IsZero.of_iso ?_ (totalBiprodIso D a b hZero s)
  rw [IsZero.iff_id_eq_zero]
  ext ⟨r, hr⟩
  omega

lemma total_X_injective_of_zero [HasCoproducts.{0} 𝒜] (D : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ))
    (a b : ℤ) (hZero : ∀ q p, (q < a ∨ p < b) → IsZero ((D.X q).X p))
    (hInj : ∀ q p, Injective ((D.X q).X p)) (s : ℤ) :
    Injective ((D.total (.up ℤ)).X s) := by
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := 𝒜)
  have := injective_biproduct_fin (s + 1 - a - b).toNat
    (fun r => (D.X (a + r)).X (s - (a + r))) (fun r => hInj _ _)
  exact @Injective.of_iso _ _ _ _ (totalBiprodIso D a b hZero s).symm this

/-- Brutal horizontal sub-bicomplex keeping rows `q ≥ m`. -/
noncomputable def cutGE (D : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ)) (m : ℤ) :
    HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ) where
  X q := if m ≤ q then D.X q else 0
  d q q' :=
    if hq : m ≤ q then
      if hq' : m ≤ q' then
        eqToHom (if_pos hq) ≫ D.d q q' ≫ eqToHom (if_pos hq').symm
      else 0
    else 0
  shape q q' h := by
    by_cases hq : m ≤ q
    · by_cases hq' : m ≤ q'
      · rw [dif_pos hq, dif_pos hq', D.shape q q' h, zero_comp, comp_zero]
      · rw [dif_pos hq, dif_neg hq']
    · rw [dif_neg hq]
  d_comp_d' q₁ q₂ q₃ h₁₂ h₂₃ := by
    change q₁ + 1 = q₂ at h₁₂
    change q₂ + 1 = q₃ at h₂₃
    by_cases h₁ : m ≤ q₁
    · have h₂ : m ≤ q₂ := by omega
      have h₃ : m ≤ q₃ := by omega
      rw [dif_pos h₁, dif_pos h₂, dif_pos h₂, dif_pos h₃]
      simp
    · rw [dif_neg h₁, zero_comp]

noncomputable def cutIncl [HasCoproducts.{0} 𝒜] (D : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ)) (m : ℤ)
  :
    cutGE D (m + 1) ⟶ cutGE D m where
  f q :=
    if h : m + 1 ≤ q then
      eqToHom (show (cutGE D (m + 1)).X q = D.X q from if_pos h) ≫
        eqToHom (show D.X q = (cutGE D m).X q from (if_pos (by omega)).symm)
    else 0
  comm' q q' hqq' := by
    change q + 1 = q' at hqq'
    by_cases h : m + 1 ≤ q
    · have h' : m + 1 ≤ q' := by omega
      have hm : m ≤ q := by omega
      have hm' : m ≤ q' := by omega
      have hd1 : (cutGE D (m + 1)).d q q' =
          eqToHom (show (cutGE D (m + 1)).X q = D.X q from if_pos h) ≫ D.d q q' ≫
            eqToHom (show D.X q' = (cutGE D (m + 1)).X q' from (if_pos h').symm) := by
        dsimp only [cutGE]; rw [dif_pos h, dif_pos h']
      have hd0 : (cutGE D m).d q q' =
          eqToHom (show (cutGE D m).X q = D.X q from if_pos hm) ≫ D.d q q' ≫
            eqToHom (show D.X q' = (cutGE D m).X q' from (if_pos hm').symm) := by
        dsimp only [cutGE]; rw [dif_pos hm, dif_pos hm']
      rw [dif_pos h, dif_pos h', hd1, hd0]
      simp
    · have hd1 : (cutGE D (m + 1)).d q q' = 0 := dif_neg h
      rw [dif_neg h, hd1, zero_comp, zero_comp]

/-- Row complex shifted to total degree `s ↦ s - m` with vertical sign `m.negOnePow`. -/
noncomputable def rowShift (K : CochainComplex 𝒜 ℤ) (m : ℤ) : CochainComplex 𝒜 ℤ where
  X s := K.X (s - m)
  d s s' := m.negOnePow • K.d (s - m) (s' - m)
  shape s s' h := by
    rw [K.shape _ _ (by change ¬ (s - m) + 1 = s' - m; change ¬ s + 1 = s' at h; omega),
      smul_zero]
  d_comp_d' _ _ _ _ _ := by
    simp [Linear.units_smul_comp, Linear.comp_units_smul]

lemma rowShift_exactAt (K : CochainComplex 𝒜 ℤ) (m s : ℤ) (hK : K.ExactAt (s - m)) :
    (rowShift K m).ExactAt s := by
  have hPrev : ∀ t : ℤ, (ComplexShape.up ℤ).prev t = t - 1 := fun t =>
    (ComplexShape.up ℤ).prev_eq' (show t - 1 + 1 = t by omega)
  have hNext : ∀ t : ℤ, (ComplexShape.up ℤ).next t = t + 1 := fun t =>
    (ComplexShape.up ℤ).next_eq' (show t + 1 = t + 1 from rfl)
  rw [HomologicalComplex.exactAt_iff' _ (s - 1) s (s + 1) (hPrev s) (hNext s)]
  have hK' := (HomologicalComplex.exactAt_iff' K (s - 1 - m) (s - m) (s + 1 - m)
    (by rw [hPrev]; ring) (by rw [hNext]; ring)).mp hK
  let signIso (Y : 𝒜) : Y ≅ Y :=
    { hom := m.negOnePow • 𝟙 Y
      inv := m.negOnePow • 𝟙 Y
      hom_inv_id := by simp [smul_smul]
      inv_hom_id := by simp [smul_smul] }
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk
    (signIso (K.X (s - 1 - m))) (Iso.refl (K.X (s - m)))
    (signIso (K.X (s + 1 - m))) ?_ ?_) hK'
  · change (m.negOnePow • 𝟙 _) ≫ (m.negOnePow • K.d _ _) = K.d _ _ ≫ 𝟙 _
    rw [Linear.units_smul_comp, Linear.comp_units_smul, id_comp, comp_id, smul_smul,
      Int.units_mul_self, one_smul]
  · change 𝟙 _ ≫ (m.negOnePow • K.d _ _) = K.d _ _ ≫ (m.negOnePow • 𝟙 _)
    rw [id_comp, Linear.comp_units_smul, comp_id]

lemma cutGE_isZero_of_lt (D : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ)) (m q p : ℤ)
    (hq : ¬ m ≤ q) : IsZero (((cutGE D m).X q).X p) := by
  have heq : (cutGE D m).X q = 0 := if_neg hq
  exact IsZero.of_iso ((HomologicalComplex.eval 𝒜 (.up ℤ) p).map_isZero (isZero_zero _))
    ((HomologicalComplex.eval 𝒜 (.up ℤ) p).mapIso (eqToIso heq))

lemma eqToHom_f_d {K L : CochainComplex 𝒜 ℤ} (h : K = L) (p p' : ℤ) :
    (eqToHom h).f p ≫ L.d p p' = K.d p p' ≫ (eqToHom h).f p' := by
  cases h; simp

noncomputable def cutProj [HasCoproducts.{0} 𝒜] (D : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ)) (m : ℤ)
  :
    (cutGE D m).total (.up ℤ) ⟶ rowShift (D.X m) m where
  f s := (cutGE D m).totalDesc fun q p h =>
    if hqm : q = m then
      eqToHom (eqToHom_XX_eq (cutGE D m) hqm
        (show p = s - m by change q + p = s at h; omega)) ≫
        (eqToHom (show (cutGE D m).X m = D.X m from if_pos (le_refl m))).f (s - m)
    else 0
  comm' s s' hs' := by
    change s + 1 = s' at hs'
    subst hs'
    apply HomologicalComplex₂.total.hom_ext
    intro q p h
    change q + p = s at h
    rw [HomologicalComplex₂.ι_totalDesc_assoc, HomologicalComplex₂.total_d, add_comp, comp_add,
      HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
      HomologicalComplex₂.d₁_eq _ (.up ℤ) (show q + 1 = q + 1 from rfl) p (s + 1)
        (by change q + 1 + p = s + 1; omega),
      HomologicalComplex₂.d₂_eq _ (.up ℤ) q (show p + 1 = p + 1 from rfl) (s + 1)
        (by change q + (p + 1) = s + 1; omega)]
    have hD1 : (ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (q, p) •
        (((cutGE D m).d q (q + 1)).f p ≫
          (cutGE D m).ιTotal (.up ℤ) (q + 1) p (s + 1)
            (by change q + 1 + p = s + 1; omega))) ≫
        (cutGE D m).totalDesc (fun q' p' h' =>
          if hqm : q' = m then
            eqToHom (eqToHom_XX_eq (cutGE D m) hqm
              (show p' = s + 1 - m by change q' + p' = s + 1 at h'; omega)) ≫
              (eqToHom (show (cutGE D m).X m = D.X m from if_pos (le_refl m))).f (s + 1 - m)
          else 0) = 0 := by
      rw [Linear.units_smul_comp, assoc, HomologicalComplex₂.ι_totalDesc]
      by_cases hqm : m ≤ q
      · rw [dif_neg (show q + 1 ≠ m by omega), comp_zero, smul_zero]
      · exact (cutGE_isZero_of_lt D m q p hqm).eq_of_src _ _
    refine (Eq.trans ?_ (zero_add _).symm).trans (congrArg (· + _) hD1.symm)
    rw [Linear.units_smul_comp, assoc, HomologicalComplex₂.ι_totalDesc]
    by_cases hqm : q = m
    · subst hqm
      have hp : p = s - q := by omega
      subst hp
      rw [dif_pos rfl, dif_pos rfl]
      have hε : ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (q, s - q) = q.negOnePow := rfl
      rw [hε]
      dsimp only [rowShift]
      rw [Linear.comp_units_smul]
      congr 1
      rw [eqToHom_refl, id_comp]
      have hEqd : ∀ (t₁ t₂ : ℤ) (ht : t₁ = t₂),
          (eqToHom (show (cutGE D q).X q = D.X q from if_pos (le_refl q))).f (s - q) ≫
            (D.X q).d (s - q) t₂ =
          ((cutGE D q).X q).d (s - q) t₁ ≫ eqToHom (eqToHom_XX_eq (cutGE D q) rfl ht) ≫
            (eqToHom (show (cutGE D q).X q = D.X q from if_pos (le_refl q))).f t₂ := by
        rintro _ _ rfl; rw [eqToHom_refl, id_comp, eqToHom_f_d]
      exact hEqd (s - q + 1) (s + 1 - q) (by omega)
    · rw [dif_neg hqm, dif_neg hqm, comp_zero, smul_zero, zero_comp]

lemma cut_shortExact [HasCoproducts.{0} 𝒜] (D : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ)) (m : ℤ) :
    (ShortComplex.mk
      (HomologicalComplex₂.total.map (cutIncl D m) (.up ℤ))
      (cutProj D m)
      (by
        apply HomologicalComplex.hom_ext; intro s
        apply HomologicalComplex₂.total.hom_ext
        intro q p h
        rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply, comp_zero]
        dsimp only [cutProj]
        rw [HomologicalComplex₂.ιTotal_map_assoc, HomologicalComplex₂.ι_totalDesc]
        by_cases hq : m + 1 ≤ q
        · rw [dif_neg (show q ≠ m by omega), comp_zero]
        · dsimp [cutIncl]; rw [dif_neg hq, HomologicalComplex.zero_f_apply,
          zero_comp])).ShortExact := by
  let S := ShortComplex.mk
    (HomologicalComplex₂.total.map (cutIncl D m) (.up ℤ)) (cutProj D m)
    (by
      apply HomologicalComplex.hom_ext; intro s; apply HomologicalComplex₂.total.hom_ext;
        intro q p h
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply, comp_zero]
      dsimp only [cutProj]
      rw [HomologicalComplex₂.ιTotal_map_assoc, HomologicalComplex₂.ι_totalDesc]
      by_cases hq : m + 1 ≤ q
      · rw [dif_neg (show q ≠ m by omega), comp_zero]
      · dsimp [cutIncl]; rw [dif_neg hq, HomologicalComplex.zero_f_apply, zero_comp])
  have hDeg : ∀ s : ℤ, (S.map (HomologicalComplex.eval 𝒜 (.up ℤ) s)).ShortExact := fun s => by
    let ret : S.X₂.X s ⟶ S.X₁.X s :=
      (cutGE D m).totalDesc fun q p h =>
        if hq : m + 1 ≤ q then
          (eqToHom (show (cutGE D m).X q = D.X q from if_pos (by omega)) ≫
            eqToHom (show D.X q = (cutGE D (m + 1)).X q from (if_pos hq).symm)).f p ≫
            (cutGE D (m + 1)).ιTotal (.up ℤ) q p s h
        else 0
    let sec : S.X₃.X s ⟶ S.X₂.X s :=
      (eqToHom (show D.X m = (cutGE D m).X m from (if_pos (le_refl m)).symm)).f (s - m) ≫
        (cutGE D m).ιTotal (.up ℤ) m (s - m) s (by change m + (s - m) = s; omega)
    have hInclPos : ∀ {q : ℤ} (hq : m + 1 ≤ q), (cutIncl D m).f q =
        eqToHom (show (cutGE D (m + 1)).X q = D.X q from if_pos hq) ≫
          eqToHom (show D.X q = (cutGE D m).X q from (if_pos (by omega)).symm) :=
      fun hq => dif_pos hq
    have hfr : S.f.f s ≫ ret = 𝟙 _ := by
      apply HomologicalComplex₂.total.hom_ext; intro q p h
      change _ ≫ (HomologicalComplex₂.total.map (cutIncl D m) (.up ℤ)).f s ≫ ret = _
      rw [HomologicalComplex₂.ιTotal_map_assoc, comp_id]
      dsimp only [ret]; rw [HomologicalComplex₂.ι_totalDesc]
      by_cases hq : m + 1 ≤ q
      · rw [dif_pos hq, hInclPos hq, ← assoc, ← HomologicalComplex.comp_f]
        simp only [eqToHom_trans, eqToHom_refl,
          HomologicalComplex.id_f, id_comp]
      · exact (cutGE_isZero_of_lt D (m + 1) q p hq).eq_of_src _ _
    have hsg : sec ≫ S.g.f s = 𝟙 _ := by
      have h1 : (cutGE D m).ιTotal (.up ℤ) m (s - m) s (by change m + (s - m) = s; omega) ≫
          (cutProj D m).f s =
          (eqToHom (show (cutGE D m).X m = D.X m from if_pos (le_refl m))).f (s - m) := by
        dsimp only [cutProj]; rw [HomologicalComplex₂.ι_totalDesc, dif_pos rfl, eqToHom_refl]
        exact id_comp _
      refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans ?_)
      change (eqToHom (show D.X m = (cutGE D m).X m from (if_pos (le_refl m)).symm)).f (s - m) ≫
        (eqToHom (show (cutGE D m).X m = D.X m from if_pos (le_refl m))).f (s - m) =
          𝟙 ((D.X m).X (s - m))
      rw [← HomologicalComplex.comp_f, eqToHom_trans, eqToHom_refl, HomologicalComplex.id_f]
    have hsum : ret ≫ S.f.f s + S.g.f s ≫ sec = 𝟙 _ := by
      apply HomologicalComplex₂.total.hom_ext; intro q p h
      change q + p = s at h
      rw [comp_add, comp_id]
      have hA : (cutGE D m).ιTotal (.up ℤ) q p s h ≫ ret ≫ S.f.f s =
          if hq1 : m + 1 ≤ q then (cutGE D m).ιTotal (.up ℤ) q p s h else 0 := by
        change _ ≫ ret ≫ (HomologicalComplex₂.total.map (cutIncl D m) (.up ℤ)).f s = _
        dsimp only [ret]; rw [HomologicalComplex₂.ι_totalDesc_assoc]
        split_ifs with hq1
        · rw [assoc, HomologicalComplex₂.ιTotal_map, hInclPos hq1, ← assoc,
            ← HomologicalComplex.comp_f]
          simp only [eqToHom_trans, eqToHom_refl,
            HomologicalComplex.id_f, id_comp]
        · rw [zero_comp]
      have hB : (cutGE D m).ιTotal (.up ℤ) q p s h ≫ S.g.f s ≫ sec =
          if q = m then (cutGE D m).ιTotal (.up ℤ) q p s h else 0 := by
        have hP : (cutGE D m).ιTotal (.up ℤ) q p s h ≫ (cutProj D m).f s =
            if hqm : q = m then
              eqToHom (eqToHom_XX_eq (cutGE D m) hqm (by omega)) ≫
                (eqToHom (show (cutGE D m).X m = D.X m from if_pos (le_refl m))).f (s - m)
            else 0 := by
          dsimp only [cutProj]
          exact HomologicalComplex₂.ι_totalDesc (cutGE D m) _ q p (show (ComplexShape.up ℤ).π (.up
            ℤ) (.up ℤ) (q, p) = s from h)
        refine ((assoc _ _ _).symm.trans (congrArg (· ≫ sec) hP)).trans ?_
        by_cases hqm : q = m
        · subst hqm
          have hp : p = s - q := by omega
          subst hp
          rw [dif_pos rfl, if_pos rfl, eqToHom_refl, id_comp]
          refine (HomologicalComplex.comp_f_assoc
            (eqToHom (show (cutGE D q).X q = D.X q from if_pos (le_refl q)))
            (eqToHom (show D.X q = (cutGE D q).X q from (if_pos (le_refl q)).symm))
            (s - q) _).symm.trans ?_
          rw [eqToHom_trans, eqToHom_refl, HomologicalComplex.id_f, id_comp]
        · rw [dif_neg hqm, if_neg hqm]; exact zero_comp
      rw [hA, hB]
      by_cases hq1 : m + 1 ≤ q
      · rw [dif_pos hq1, if_neg (by omega), add_zero]
      · rw [dif_neg hq1, zero_add]
        by_cases hqm : q = m
        · rw [if_pos hqm]
        · rw [if_neg hqm]; exact (cutGE_isZero_of_lt D m q p (by omega)).eq_of_src _ _
    exact
      { exact := sc_exact_of_homotopy _ ret sec hsum
        mono_f := ⟨fun u v h =>
          (comp_id u).symm.trans ((congrArg (u ≫ ·) hfr.symm).trans
            ((assoc u (S.f.f s) ret).symm.trans ((congrArg (· ≫ ret) h).trans
              ((assoc v (S.f.f s) ret).trans ((congrArg (v ≫ ·) hfr).trans (comp_id v))))))⟩
        epi_g := ⟨fun u v h =>
          (id_comp u).symm.trans ((congrArg (· ≫ u) hsg.symm).trans
            ((assoc sec (S.g.f s) u).trans ((congrArg (sec ≫ ·) h).trans
              ((assoc sec (S.g.f s) v).symm.trans ((congrArg (· ≫ v) hsg).trans (id_comp v))))))⟩ }
  exact HomologicalComplex.shortExact_of_degreewise_shortExact S hDeg

lemma hc_exactAt_of_iso {K L : CochainComplex 𝒜 ℤ} (e : K ≅ L) {s : ℤ} (hK : K.ExactAt s) :
    L.ExactAt s := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at hK ⊢
  exact IsZero.of_iso hK ((HomologicalComplex.homologyFunctor 𝒜 (.up ℤ) s).mapIso e.symm)

lemma total_exactAt_of_row_exact [HasCoproducts.{0} 𝒜] (D : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ))
    (a b : ℤ) (hZero : ∀ q p, (q < a ∨ p < b) → IsZero ((D.X q).X p))
    (hRow : ∀ q p, (D.X q).ExactAt p) (s : ℤ) :
    (D.total (.up ℤ)).ExactAt s := by
  have hStep : ∀ k : ℕ, ((cutGE D (s + 2 - b - ↑k)).total (.up ℤ)).ExactAt s := by
    intro k
    induction k with
    | zero =>
        rw [HomologicalComplex.exactAt_iff]
        apply ShortComplex.exact_of_isZero_X₂
        change IsZero (((cutGE D (s + 2 - b - (0 : ℕ))).total (.up ℤ)).X s)
        rw [IsZero.iff_id_eq_zero]
        apply HomologicalComplex₂.total.hom_ext; intro q p h
        change q + p = s at h
        by_cases hq : s + 2 - b - (0 : ℕ) ≤ q
        · have heq : (cutGE D (s + 2 - b - (0 : ℕ))).X q = D.X q := if_pos hq
          have hz : IsZero (((cutGE D (s + 2 - b - (0 : ℕ))).X q).X p) :=
            IsZero.of_iso (hZero q p (Or.inr (by omega)))
              ((HomologicalComplex.eval 𝒜 (.up ℤ) p).mapIso (eqToIso heq))
          exact hz.eq_of_src _ _
        · exact (cutGE_isZero_of_lt D _ q p hq).eq_of_src _ _
    | succ k ih =>
        set m : ℤ := s + 2 - b - ↑(k + 1)
        have hm1 : m + 1 = s + 2 - b - ↑k := by omega
        have ih' : ((cutGE D (m + 1)).total (.up ℤ)).ExactAt s := hm1 ▸ ih
        have hSE := cut_shortExact D m
        have hEx := hSE.homology_exact₂ s
        have h1 : IsZero (((cutGE D (m + 1)).total (.up ℤ)).homology s) :=
          (HomologicalComplex.exactAt_iff_isZero_homology _ s).mp ih'
        have h3 : IsZero ((rowShift (D.X m) m).homology s) :=
          (HomologicalComplex.exactAt_iff_isZero_homology _ s).mp
            (rowShift_exactAt (D.X m) m s (hRow m (s - m)))
        rw [HomologicalComplex.exactAt_iff_isZero_homology]
        exact hEx.isZero_of_both_zeros (h1.eq_of_src _ _) (h3.eq_of_tgt _ _)
  set m : ℤ := s + 2 - b - ↑(s + 2 - b - a).toNat
  have hma : m ≤ a := by omega
  have eBic : cutGE D m ≅ D :=
    HomologicalComplex.Hom.isoOfComponents
      (fun q =>
        if hq : m ≤ q then eqToIso (show (cutGE D m).X q = D.X q from if_pos hq)
        else
          { hom := 0
            inv := 0
            hom_inv_id := by
              ext p; exact (cutGE_isZero_of_lt D m q p hq).eq_of_src _ _
            inv_hom_id := by
              ext p; exact (hZero q p (Or.inl (by omega))).eq_of_src _ _ })
      (fun q q' hqq' => by
        change q + 1 = q' at hqq'
        by_cases hq : m ≤ q
        · have hq' : m ≤ q' := by omega
          have hd : (cutGE D m).d q q' =
              eqToHom (show (cutGE D m).X q = D.X q from if_pos hq) ≫ D.d q q' ≫
                eqToHom (show D.X q' = (cutGE D m).X q' from (if_pos hq').symm) := by
            dsimp only [cutGE]; rw [dif_pos hq, dif_pos hq']
          rw [dif_pos hq, dif_pos hq', hd]; simp
        · have hd : (cutGE D m).d q q' = 0 := dif_neg hq
          rw [dif_neg hq, hd, zero_comp, zero_comp])
  exact hc_exactAt_of_iso
    (HomologicalComplex₂.total.mapIso eBic (.up ℤ)) (hStep (s + 2 - b - a).toNat)

lemma total_exactAt_of_col_exact [HasCoproducts.{0} 𝒜] (D : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ))
    (a b : ℤ) (hZero : ∀ q p, (q < a ∨ p < b) → IsZero ((D.X q).X p))
    (hCol : ∀ p q, (D.flip.X p).ExactAt q) (s : ℤ) :
    (D.total (.up ℤ)).ExactAt s :=
  hc_exactAt_of_iso (D.totalFlipIso (.up ℤ))
    (total_exactAt_of_row_exact D.flip b a
      (fun p q hpq => hZero q p hpq.symm) hCol s)

/-! ### Total complex functor: shift compatibility, homotopy, and mapping cones -/

private noncomputable instance instCommShiftTotalFunctor [HasCoproducts.{0} 𝒜] :
    (HomologicalComplex₂.totalFunctor 𝒜 (.up ℤ) (.up ℤ) (.up ℤ)).CommShift ℤ where
  commShiftIso x :=
    NatIso.ofComponents (fun K => K.totalShift₁Iso x)
      (fun f => HomologicalComplex₂.totalShift₁Iso_hom_naturality f x)
  commShiftIso_zero := by
    ext1; apply NatTrans.ext; funext K; apply HomologicalComplex.hom_ext; intro s
    apply HomologicalComplex₂.total.hom_ext; intro q p h
    change q + p = s at h
    have hL := K.ι_totalShift₁Iso_hom_f 0 q p s h q (by omega) s (by omega)
    have hR : ((HomologicalComplex₂.shiftFunctor₁ 𝒜 0).obj K).ιTotal (.up ℤ) q p s h ≫
        ((Functor.CommShift.isoZero (HomologicalComplex₂.totalFunctor 𝒜 (.up ℤ) (.up ℤ) (.up ℤ))
          ℤ).hom.app K).f s =
        (((shiftFunctorZero _ ℤ).hom.app K).f q).f p ≫
          K.ιTotal (.up ℤ) q p s h ≫
          ((shiftFunctorZero (CochainComplex 𝒜 ℤ) ℤ).inv.app (K.total (.up ℤ))).f s := by
      have happ : ((Functor.CommShift.isoZero
          (HomologicalComplex₂.totalFunctor 𝒜 (.up ℤ) (.up ℤ) (.up ℤ)) ℤ).hom.app K).f s =
          (HomologicalComplex₂.total.map ((shiftFunctorZero _ ℤ).hom.app K) (.up ℤ)).f s ≫
            ((shiftFunctorZero (CochainComplex 𝒜 ℤ) ℤ).inv.app (K.total (.up ℤ))).f s := by
        rw [Functor.CommShift.isoZero_hom_app, HomologicalComplex.comp_f]; rfl
      exact (congrArg (_ ≫ ·) happ).trans (HomologicalComplex₂.ιTotal_map_assoc _ _ _ _ _ _ _ _ _)
    refine hL.trans (Eq.trans ?_ hR.symm)
    have hZ1 : (((shiftFunctorZero (HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ)) ℤ).hom.app K).f q).f p =
        (K.shiftFunctor₁XXIso q 0 q (add_zero q).symm p).hom := by
      change (((CochainComplex.shiftFunctorZero' _ 0 rfl).hom.app K).f q).f p = _
      rw [CochainComplex.shiftFunctorZero'_hom_app_f _ 0 rfl K q]
      simp [HomologicalComplex₂.shiftFunctor₁XXIso, HomologicalComplex.XIsoOfEq]; rfl
    have hZ2 : ((shiftFunctorZero (CochainComplex 𝒜 ℤ) ℤ).inv.app (K.total (.up ℤ))).f s =
        (CochainComplex.shiftFunctorObjXIso (K.total (.up ℤ)) 0 s s (add_zero s).symm).inv := by
      change ((CochainComplex.shiftFunctorZero' _ 0 rfl).inv.app (K.total (.up ℤ))).f s = _
      rw [CochainComplex.shiftFunctorZero'_inv_app_f _ 0 rfl (K.total (.up ℤ)) s]; rfl
    rw [hZ1, hZ2]
  commShiftIso_add x y := by
    ext1; apply NatTrans.ext; funext K; apply HomologicalComplex.hom_ext; intro s
    apply HomologicalComplex₂.total.hom_ext; intro q p h
    change q + p = s at h
    have hL := K.ι_totalShift₁Iso_hom_f (x + y) q p s h (q + (x + y)) rfl (s + (x + y)) rfl
    let ex : shiftFunctor _ x ⋙ HomologicalComplex₂.totalFunctor 𝒜 (.up ℤ) (.up ℤ) (.up ℤ) ≅
        HomologicalComplex₂.totalFunctor 𝒜 (.up ℤ) (.up ℤ) (.up ℤ) ⋙ shiftFunctor _ x :=
      NatIso.ofComponents (fun K => K.totalShift₁Iso x)
        (fun f => HomologicalComplex₂.totalShift₁Iso_hom_naturality f x)
    let ey : shiftFunctor _ y ⋙ HomologicalComplex₂.totalFunctor 𝒜 (.up ℤ) (.up ℤ) (.up ℤ) ≅
        HomologicalComplex₂.totalFunctor 𝒜 (.up ℤ) (.up ℤ) (.up ℤ) ⋙ shiftFunctor _ y :=
      NatIso.ofComponents (fun K => K.totalShift₁Iso y)
        (fun f => HomologicalComplex₂.totalShift₁Iso_hom_naturality f y)
    have hR : ((HomologicalComplex₂.shiftFunctor₁ 𝒜 (x + y)).obj K).ιTotal (.up ℤ) q p s h ≫
        ((Functor.CommShift.isoAdd ex ey).hom.app K).f s =
        (((shiftFunctorAdd _ x y).hom.app K).f q).f p ≫
          (((HomologicalComplex₂.shiftFunctor₁ 𝒜 x).obj K).shiftFunctor₁XXIso q y (q +
            y) rfl p).hom ≫
          ((HomologicalComplex₂.shiftFunctor₁ 𝒜 x).obj K).ιTotal (.up ℤ) (q + y) p (s + y)
            (by change q + y + p = s + y; omega) ≫
          (CochainComplex.shiftFunctorObjXIso _ y s (s + y) rfl).inv ≫
          (((shiftFunctor (CochainComplex 𝒜 ℤ) y).map (K.totalShift₁Iso x).hom).f s ≫
            ((shiftFunctorAdd (CochainComplex 𝒜 ℤ) x y).inv.app (K.total (.up ℤ))).f s) := by
      let m1 := HomologicalComplex₂.total.map ((shiftFunctorAdd _ x y).hom.app K) (.up ℤ)
      let m2 := (((HomologicalComplex₂.shiftFunctor₁ 𝒜 x).obj K).totalShift₁Iso y).hom
      let m3 := (shiftFunctor (CochainComplex 𝒜 ℤ) y).map (K.totalShift₁Iso x).hom
      let m4 := (shiftFunctorAdd (CochainComplex 𝒜 ℤ) x y).inv.app (K.total (.up ℤ))
      have happ : ((Functor.CommShift.isoAdd ex ey).hom.app K).f s =
          m1.f s ≫ m2.f s ≫ m3.f s ≫ m4.f s := by
        rw [Functor.CommShift.isoAdd_hom_app]
        simp only [ex, ey, m1, m2, m3, m4,
          HomologicalComplex.comp_f]; rfl
      refine (congrArg (_ ≫ ·) happ).trans ?_
      refine (HomologicalComplex₂.ιTotal_map_assoc _ _ _ _ _ _ _ _ _).trans ?_
      exact congrArg (_ ≫ ·) (HomologicalComplex₂.ι_totalShift₁Iso_hom_f_assoc
        ((HomologicalComplex₂.shiftFunctor₁ 𝒜 x).obj K) y q p s h (q + y) rfl (s + y) rfl _)
    refine hL.trans (Eq.trans ?_ hR.symm)
    symm
    simp only [HomologicalComplex₂.shiftFunctor₁XXIso_refl, Iso.refl_hom,
      CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv]
    refine (congrArg (_ ≫ ·) ((id_comp _).trans (congrArg (_ ≫ ·) (id_comp _)))).trans
      (Eq.trans ?_ ((id_comp _).symm.trans (congrArg (_ ≫ ·) (comp_id _).symm)))
    have hMid : (((HomologicalComplex₂.shiftFunctor₁ 𝒜 x).obj K).ιTotal (.up ℤ) (q + y) p (s + y)
        (by change q + y + p = s + y; omega)) ≫
        (K.totalShift₁Iso x).hom.f (s + y) ≫
        ((shiftFunctorAdd (CochainComplex 𝒜 ℤ) x y).inv.app (K.total (.up ℤ))).f s =
        (K.shiftFunctor₁XXIso (q + y) x (q + (x + y)) (by omega) p).hom ≫
          K.ιTotal (.up ℤ) (q + (x + y)) p (s + (x + y))
            (by change q + (x + y) + p = s + (x + y); omega) := by
      refine (HomologicalComplex₂.ι_totalShift₁Iso_hom_f_assoc K x (q + y) p (s + y)
        (by omega) (q + (x + y)) (by omega) (s + (x + y)) (by omega)
        (((shiftFunctorAdd (CochainComplex 𝒜 ℤ) x y).inv.app (K.total (.up ℤ))).f s)).trans ?_
      have hInv : ((shiftFunctorAdd (CochainComplex 𝒜 ℤ) x y).inv.app (K.total (.up ℤ))).f s =
          ((K.total (.up ℤ)).XIsoOfEq (show s + y + x = s + (x + y) by omega)).hom :=
        CochainComplex.shiftFunctorAdd_inv_app_f (K.total (.up ℤ)) x y s
      rw [hInv]
      simp [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq]
    have hA1 : (((shiftFunctorAdd (HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ)) x y).hom.app K).f q).f p =
        (HomologicalComplex.XIsoOfEq K (show q + (x + y) = q + y + x by omega)).hom.f p :=
      congrArg (fun g => g.f p) (CochainComplex.shiftFunctorAdd_hom_app_f K x y q)
    have hMid2 : (((shiftFunctorAdd _ x y).hom.app K).f q).f p ≫
        (((HomologicalComplex₂.shiftFunctor₁ 𝒜 x).obj K).ιTotal (.up ℤ) (q + y) p (s + y)
          (by change q + y + p = s + y; omega) ≫
        (((shiftFunctor (CochainComplex 𝒜 ℤ) y).map (K.totalShift₁Iso x).hom).f s ≫
          ((shiftFunctorAdd (CochainComplex 𝒜 ℤ) x y).inv.app (K.total (.up ℤ))).f s)) =
        K.ιTotal (.up ℤ) (q + (x + y)) p (s + (x + y))
          (by change q + (x + y) + p = s + (x + y); omega) := by
      refine (congrArg (_ ≫ ·) hMid).trans ?_
      rw [hA1]
      have hS : ∀ (t₁ t₂ : ℤ) (ht : t₁ = t₂) (ht1 : t₁ + p = s + (x + y)),
          (HomologicalComplex.XIsoOfEq K ht).hom.f p ≫
            (HomologicalComplex.XIsoOfEq K ht.symm).hom.f p ≫
            K.ιTotal (.up ℤ) t₁ p (s + (x + y)) ht1 =
          K.ιTotal (.up ℤ) t₁ p (s + (x + y)) ht1 := by
        rintro _ _ rfl ht1; simp
      have hShEq : (K.shiftFunctor₁XXIso (q + y) x (q + (x + y)) (by omega) p).hom =
          (HomologicalComplex.XIsoOfEq K (show q + y + x = q + (x + y) by omega)).hom.f p := by
        dsimp [HomologicalComplex₂.shiftFunctor₁XXIso, HomologicalComplex.XIsoOfEq]
        exact (HomologicalComplex.eqToHom_f _ p).symm
      exact (congrArg (_ ≫ ·) (congrArg (fun x => x ≫ _) hShEq)).trans
        (hS (q + (x + y)) (q + y + x) (by omega) (by omega))
    exact hMid2

private instance instAdditiveTotalFunctor [HasCoproducts.{0} 𝒜] :
    (HomologicalComplex₂.totalFunctor 𝒜 (.up ℤ) (.up ℤ) (.up ℤ)).Additive where
  map_add {K L} f g := by
    apply HomologicalComplex.hom_ext; intro s; apply HomologicalComplex₂.total.hom_ext; intro q p h
    dsimp [HomologicalComplex₂.totalFunctor]
    change K.ιTotal (.up ℤ) q p s h ≫ (HomologicalComplex₂.total.map (f + g) (.up ℤ)).f s =
      K.ιTotal (.up ℤ) q p s h ≫
        ((HomologicalComplex₂.total.map f (.up ℤ)).f s +
          (HomologicalComplex₂.total.map g (.up ℤ)).f s)
    simp [HomologicalComplex₂.ιTotal_map, HomologicalComplex.add_f_apply, add_comp]

noncomputable def totalHomotopy [HasCoproducts.{0} 𝒜] {K L : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ)}
    {f g : K ⟶ L} (H : Homotopy f g) :
    Homotopy (HomologicalComplex₂.total.map f (.up ℤ))
      (HomologicalComplex₂.total.map g (.up ℤ)) where
  hom s s' :=
    if hs : s' + 1 = s then
      K.totalDesc fun q p h =>
        (H.hom q (q - 1)).f p ≫
          L.ιTotal (.up ℤ) (q - 1) p s' (by change q + p = s at h; change q - 1 + p = s'; omega)
    else 0
  zero _ _ hs := dif_neg hs
  comm s := by
    apply HomologicalComplex₂.total.hom_ext; intro q p h
    change q + p = s at h
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel s (s + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (s - 1) s by change s - 1 + 1 = s; omega)]
    rw [dif_pos (show s + 1 = s + 1 from rfl), dif_pos (show s - 1 + 1 = s by omega)]
    simp only [comp_add, add_comp, assoc, HomologicalComplex₂.ιTotal_map,
       HomologicalComplex₂.ι_totalDesc_assoc,
      HomologicalComplex₂.total_d,
      HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
      HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
    rw [L.d₁_eq (.up ℤ) (show q - 1 + 1 = q by omega) p s h,
      L.d₂_eq (.up ℤ) (q - 1) (show p + 1 = p + 1 from rfl) s
        (by change q - 1 + (p + 1) = s; omega),
      K.d₁_eq (.up ℤ) (show q + 1 = q + 1 from rfl) p (s + 1)
        (by change q + 1 + p = s + 1; omega),
      K.d₂_eq (.up ℤ) q (show p + 1 = p + 1 from rfl) (s + 1)
        (by change q + (p + 1) = s + 1; omega)]
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, assoc,
      HomologicalComplex₂.ι_totalDesc]
    have hε1a : ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (q - 1, p) = 1 := rfl
    have hε1b : ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (q, p) = 1 := rfl
    have hε2a : ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (q - 1, p) = (q - 1).negOnePow := rfl
    have hε2b : ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (q, p) = q.negOnePow := rfl
    rw [hε1a, hε1b, hε2a, hε2b, one_smul, one_smul]
    have hSign : (q - 1).negOnePow = -q.negOnePow := by
      have : q = (q - 1) + 1 := by omega
      conv_rhs => rw [this, Int.negOnePow_succ, neg_neg]
    have hCancel : (q - 1).negOnePow • ((H.hom q (q - 1)).f p ≫
          (L.X (q - 1)).d p (p + 1) ≫
          L.ιTotal (.up ℤ) (q - 1) (p + 1) s (by change q - 1 + (p + 1) = s; omega)) +
        q.negOnePow • ((K.X q).d p (p + 1) ≫ (H.hom q (q - 1)).f (p + 1) ≫
          L.ιTotal (.up ℤ) (q - 1) (p + 1) s (by change q - 1 + (p + 1) = s; omega)) = 0 := by
      rw [hSign, Units.neg_smul, (H.hom q (q - 1)).comm_assoc p (p + 1), neg_add_cancel]
    have hq1 : q + 1 - 1 = q := by omega
    have hD1 : ∀ (q₁ : ℤ) (hq₁ : q₁ = q),
        (K.d q (q + 1)).f p ≫ (H.hom (q + 1) q₁).f p ≫
          L.ιTotal (.up ℤ) q₁ p s (by change q₁ + p = s; omega) =
        (K.d q (q + 1)).f p ≫ (H.hom (q + 1) q).f p ≫ L.ιTotal (.up ℤ) q p s h := by
      rintro _ rfl; rfl
    have hHc := congrArg (fun u => u.f p) (H.comm q)
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (q - 1) q by change q - 1 + 1 = q; omega)] at hHc
    simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f] at hHc
    rw [hD1 (q + 1 - 1) hq1, hHc, add_comp, add_comp, assoc, assoc]
    calc (((K.d q (q + 1)).f p ≫ (H.hom (q + 1) q).f p ≫ L.ιTotal (.up ℤ) q p s h) +
          ((H.hom q (q - 1)).f p ≫ (L.d (q - 1) q).f p ≫ L.ιTotal (.up ℤ) q p s h)) +
          (g.f q).f p ≫ L.ιTotal (.up ℤ) q p s h
      _ = (((K.d q (q + 1)).f p ≫ (H.hom (q + 1) q).f p ≫ L.ιTotal (.up ℤ) q p s h) +
          ((H.hom q (q - 1)).f p ≫ (L.d (q - 1) q).f p ≫ L.ιTotal (.up ℤ) q p s h) +
          ((q - 1).negOnePow • ((H.hom q (q - 1)).f p ≫ (L.X (q - 1)).d p (p + 1) ≫
            L.ιTotal (.up ℤ) (q - 1) (p + 1) s _) +
          q.negOnePow • ((K.X q).d p (p + 1) ≫ (H.hom q (q - 1)).f (p + 1) ≫
            L.ιTotal (.up ℤ) (q - 1) (p + 1) s _))) +
          (g.f q).f p ≫ L.ιTotal (.up ℤ) q p s h := by rw [hCancel, add_zero]
      _ = _ := by abel

noncomputable def totalMappingConeXIso [HasCoproducts.{0} 𝒜] {K L : HomologicalComplex₂ 𝒜 (.up ℤ)
  (.up ℤ)}
    (ψ : K ⟶ L) (s : ℤ) :
    (HomologicalComplex₂.total (CochainComplex.mappingCone ψ) (.up ℤ)).X s ≅
      (CochainComplex.mappingCone (HomologicalComplex₂.total.map ψ (.up ℤ))).X s := by
  let ψT := HomologicalComplex₂.total.map ψ (.up ℤ)
  exact
    { hom := HomologicalComplex₂.totalDesc (CochainComplex.mappingCone ψ) fun q p h =>
        ((CochainComplex.mappingCone.fst ψ).1.v q (q + 1) rfl).f p ≫
          K.ιTotal (.up ℤ) (q + 1) p (s + 1)
            (by change q + p = s at h; change q + 1 + p = s + 1; omega) ≫
          (CochainComplex.mappingCone.inl ψT).v (s + 1) s (by omega) +
        ((CochainComplex.mappingCone.snd ψ).v q q (add_zero q)).f p ≫
          L.ιTotal (.up ℤ) q p s h ≫
          (CochainComplex.mappingCone.inr ψT).f s
      inv :=
        (CochainComplex.mappingCone.fst ψT).1.v s (s + 1) rfl ≫
          K.totalDesc (fun q' p h' =>
            ((CochainComplex.mappingCone.inl ψ).v q' (q' - 1) (by omega)).f p ≫
              HomologicalComplex₂.ιTotal (CochainComplex.mappingCone ψ) (.up ℤ) (q' - 1) p s
                (by change q' + p = s + 1 at h'; change q' - 1 + p = s; omega)) +
        (CochainComplex.mappingCone.snd ψT).v s s (add_zero s) ≫
          L.totalDesc (fun q p h =>
            ((CochainComplex.mappingCone.inr ψ).f q).f p ≫
              HomologicalComplex₂.ιTotal (CochainComplex.mappingCone ψ) (.up ℤ) q p s h)
      hom_inv_id := by
        apply HomologicalComplex₂.total.hom_ext; intro q p h
        change q + p = s at h
        simp only [HomologicalComplex₂.ι_totalDesc_assoc, add_comp, comp_add, assoc,
          CochainComplex.mappingCone.inl_v_fst_v_assoc,
          CochainComplex.mappingCone.inl_v_snd_v_assoc,
          CochainComplex.mappingCone.inr_f_fst_v_assoc,
          CochainComplex.mappingCone.inr_f_snd_v_assoc,
          HomologicalComplex₂.ι_totalDesc, zero_comp, comp_zero, add_zero, zero_add,  comp_id]
        have hq : q + 1 - 1 = q := by omega
        have hL : ∀ (q₁ : ℤ) (hq₁ : q₁ = q),
            ((CochainComplex.mappingCone.inl ψ).v (q + 1) q₁ (by omega)).f p ≫
              HomologicalComplex₂.ιTotal (CochainComplex.mappingCone ψ) (.up ℤ) q₁ p s
                (by change q₁ + p = s; omega) =
            ((CochainComplex.mappingCone.inl ψ).v (q + 1) q (by omega)).f p ≫
              HomologicalComplex₂.ιTotal (CochainComplex.mappingCone ψ) (.up ℤ) q p s h := by
          rintro _ rfl; rfl
        rw [hL (q + 1 - 1) hq]
        rw [← assoc, ← assoc, ← add_comp, ← HomologicalComplex.comp_f,
          ← HomologicalComplex.comp_f, ← HomologicalComplex.add_f_apply,
          CochainComplex.mappingCone.id_X ψ q (q + 1) rfl, HomologicalComplex.id_f, id_comp]
      inv_hom_id := by
        rw [CochainComplex.mappingCone.ext_from_iff ψT (s + 1) s rfl]
        constructor
        · rw [← assoc, comp_add,
            CochainComplex.mappingCone.inl_v_fst_v_assoc ψT (s + 1) s (by omega),
            CochainComplex.mappingCone.inl_v_snd_v_assoc ψT (s + 1) s (by omega),
            zero_comp, add_zero, comp_id]
          apply HomologicalComplex₂.total.hom_ext; intro q' p h'
          change q' + p = s + 1 at h'
          rw [HomologicalComplex₂.ι_totalDesc_assoc, assoc, HomologicalComplex₂.ι_totalDesc,
            comp_add,
            ← HomologicalComplex.comp_f_assoc
              ((CochainComplex.mappingCone.inl ψ).v q' (q' - 1) (by omega))
              ((CochainComplex.mappingCone.snd ψ).v (q' - 1) (q' - 1) (add_zero _)),
            CochainComplex.mappingCone.inl_v_snd_v ψ q' (q' - 1) (by omega),
            HomologicalComplex.zero_f_apply, zero_comp, add_zero]
          have hI : ∀ (q₁ : ℤ) (hq₁ : q₁ = q'),
              ((CochainComplex.mappingCone.inl ψ).v q' (q' - 1) (by omega)).f p ≫
                ((CochainComplex.mappingCone.fst ψ).1.v (q' - 1) q₁ (by omega)).f p ≫
                K.ιTotal (.up ℤ) q₁ p (s + 1) (by change q₁ + p = s + 1; omega) =
              K.ιTotal (.up ℤ) q' p (s + 1) h' := by
            rintro _ rfl
            rw [← HomologicalComplex.comp_f_assoc, CochainComplex.mappingCone.inl_v_fst_v,
              HomologicalComplex.id_f, id_comp]
          simpa only [assoc] using congrArg
            (· ≫ (CochainComplex.mappingCone.inl ψT).v (s + 1) s (by omega))
            (hI (q' - 1 + 1) (by omega))
        · apply HomologicalComplex₂.total.hom_ext; intro q p h
          dsimp only [ψT]
          simp only [comp_add, add_comp, assoc,
            CochainComplex.mappingCone.inr_f_fst_v_assoc,
            CochainComplex.mappingCone.inr_f_snd_v_assoc,
            HomologicalComplex₂.ι_totalDesc_assoc, HomologicalComplex₂.ι_totalDesc,
            zero_comp, zero_add,  comp_id]
          simp only [← HomologicalComplex.comp_f_assoc,
            CochainComplex.mappingCone.inr_f_fst_v, CochainComplex.mappingCone.inr_f_snd_v,
            HomologicalComplex.zero_f_apply, HomologicalComplex.id_f,
            zero_comp, id_comp, zero_add] }

noncomputable def totalMappingConeIso [HasCoproducts.{0} 𝒜] {K L : HomologicalComplex₂ 𝒜 (.up ℤ)
  (.up ℤ)}
    (ψ : K ⟶ L) :
    HomologicalComplex₂.total (CochainComplex.mappingCone ψ) (.up ℤ) ≅
      CochainComplex.mappingCone (HomologicalComplex₂.total.map ψ (.up ℤ)) :=
  HomologicalComplex.Hom.isoOfComponents (totalMappingConeXIso ψ) (by
    rintro s _ rfl
    let ψT := HomologicalComplex₂.total.map ψ (.up ℤ)
    rw [CochainComplex.mappingCone.ext_to_iff ψT (s + 1) (s + 1 + 1) (by omega)]
    constructor
    · apply HomologicalComplex₂.total.hom_ext; intro q p h
      change q + p = s at h
      rw [assoc, CochainComplex.mappingCone.d_fst_v ψT s (s + 1) (s + 1 + 1) rfl (by omega)]
      dsimp only [totalMappingConeXIso, ψT]
      simp only [HomologicalComplex₂.total_d, add_comp, comp_add, comp_neg,  assoc,
        HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
        HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
        HomologicalComplex₂.ι_totalDesc_assoc,
        CochainComplex.mappingCone.inl_v_fst_v_assoc,
        CochainComplex.mappingCone.inr_f_fst_v_assoc,
         comp_zero, zero_comp, add_zero]
      rw [HomologicalComplex₂.d₁_eq (CochainComplex.mappingCone ψ) (.up ℤ) (show q + 1 = q +
        1 from rfl) p (s + 1)
          (by change q + 1 + p = s + 1; omega),
        HomologicalComplex₂.d₂_eq (CochainComplex.mappingCone ψ) (.up ℤ) q (show p + 1 = p +
          1 from rfl) (s + 1)
          (by change q + (p + 1) = s + 1; omega),
        K.d₁_eq (.up ℤ) (show q + 1 + 1 = q + 1 + 1 from rfl) p (s + 1 + 1)
          (by change q + 1 + 1 + p = s + 1 + 1; omega),
        K.d₂_eq (.up ℤ) (q + 1) (show p + 1 = p + 1 from rfl) (s + 1 + 1)
          (by change q + 1 + (p + 1) = s + 1 + 1; omega)]
      have hε1 : ∀ a b : ℤ, ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (a, b) = 1 := fun _ _ => rfl
      have hε2 : ∀ a b : ℤ, ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (a, b) = a.negOnePow :=
        fun _ _ => rfl
      simp only [hε1, hε2, one_smul, Linear.units_smul_comp, Linear.comp_units_smul, assoc,
           comp_neg, Int.negOnePow_succ, Units.neg_smul]
      rw [neg_add]
      congr 1
      · have hdf := congrArg (fun u => u.f p)
          (CochainComplex.mappingCone.d_fst_v ψ q (q + 1) (q + 1 + 1) rfl (by omega))
        simp only [HomologicalComplex.comp_f, HomologicalComplex.neg_f_apply] at hdf
        symm
        simp only [HomologicalComplex₂.ι_totalDesc_assoc, add_comp, assoc,
          CochainComplex.mappingCone.inl_v_fst_v, CochainComplex.mappingCone.inr_f_fst_v,
          comp_id, comp_zero, add_zero]
        rw [reassoc_of% hdf]; simp only [neg_comp, assoc]
      · rw [neg_neg]
        congr 1
        simp only [HomologicalComplex₂.ι_totalDesc_assoc, add_comp, assoc,
          CochainComplex.mappingCone.inl_v_fst_v, CochainComplex.mappingCone.inr_f_fst_v,
          comp_id, comp_zero, add_zero]
        rw [← ((CochainComplex.mappingCone.fst ψ).1.v q (q + 1) rfl).comm_assoc p (p + 1)]
    · apply HomologicalComplex₂.total.hom_ext; intro q p h
      change q + p = s at h
      rw [assoc, CochainComplex.mappingCone.d_snd_v ψT s (s + 1) rfl]
      dsimp only [totalMappingConeXIso, ψT]
      simp only [HomologicalComplex₂.total_d, add_comp, comp_add, assoc,
        HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
        HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
        HomologicalComplex₂.ι_totalDesc_assoc,
        CochainComplex.mappingCone.inl_v_fst_v_assoc,
        CochainComplex.mappingCone.inr_f_fst_v_assoc,
        CochainComplex.mappingCone.inl_v_snd_v_assoc,
        CochainComplex.mappingCone.inr_f_snd_v_assoc,
          comp_zero, zero_comp, add_zero, zero_add,
        HomologicalComplex₂.ιTotal_map]
      rw [HomologicalComplex₂.d₁_eq (CochainComplex.mappingCone ψ) (.up ℤ) (show q + 1 = q +
        1 from rfl) p (s + 1)
          (by change q + 1 + p = s + 1; omega),
        HomologicalComplex₂.d₂_eq (CochainComplex.mappingCone ψ) (.up ℤ) q (show p + 1 = p +
          1 from rfl) (s + 1)
          (by change q + (p + 1) = s + 1; omega),
        L.d₁_eq (.up ℤ) (show q + 1 = q + 1 from rfl) p (s + 1)
          (by change q + 1 + p = s + 1; omega),
        L.d₂_eq (.up ℤ) q (show p + 1 = p + 1 from rfl) (s + 1)
          (by change q + (p + 1) = s + 1; omega)]
      have hε1 : ∀ a b : ℤ, ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (a, b) = 1 := fun _ _ => rfl
      have hε2 : ∀ a b : ℤ, ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (a, b) = a.negOnePow :=
        fun _ _ => rfl
      simp only [hε1, hε2, one_smul, Linear.units_smul_comp, Linear.comp_units_smul, assoc]
      have hds := congrArg (fun u => u.f p)
        (CochainComplex.mappingCone.d_snd_v ψ q (q + 1) rfl)
      simp only [HomologicalComplex.comp_f, HomologicalComplex.add_f_apply] at hds
      have hds' : ((CochainComplex.mappingCone ψ).d q (q + 1)).f p ≫
            ((CochainComplex.mappingCone.snd ψ).v (q + 1) (q + 1) (add_zero (q + 1))).f p =
          ((CochainComplex.mappingCone.fst ψ).1.v q (q + 1) rfl).f p ≫ (ψ.f (q + 1)).f p +
            ((CochainComplex.mappingCone.snd ψ).v q q (add_zero q)).f p ≫ (L.d q (q + 1)).f p := hds
      symm
      simp only [HomologicalComplex₂.ι_totalDesc_assoc, add_comp, assoc,
        CochainComplex.mappingCone.inl_v_snd_v, CochainComplex.mappingCone.inr_f_snd_v,
        comp_zero, comp_id, zero_add]
      rw [reassoc_of% hds', add_comp, assoc,
        ← ((CochainComplex.mappingCone.snd ψ).v q q (add_zero q)).comm_assoc p (p + 1)]
      simp only [assoc, add_assoc])

lemma totalMappingConeIso_inr [HasCoproducts.{0} 𝒜] {K L : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ)} (ψ
  : K ⟶ L) :
    HomologicalComplex₂.total.map (CochainComplex.mappingCone.inr ψ) (.up ℤ) ≫
      (totalMappingConeIso ψ).hom =
      CochainComplex.mappingCone.inr (HomologicalComplex₂.total.map ψ (.up ℤ)) := by
  apply HomologicalComplex.hom_ext; intro s; apply HomologicalComplex₂.total.hom_ext; intro q p h
  have hIso : (totalMappingConeIso ψ).hom.f s = (totalMappingConeXIso ψ s).hom := rfl
  rw [HomologicalComplex.comp_f, HomologicalComplex₂.ιTotal_map_assoc, hIso]
  dsimp only [totalMappingConeXIso]
  rw [HomologicalComplex₂.ι_totalDesc, comp_add, ← assoc, ← assoc,
    ← HomologicalComplex.comp_f, CochainComplex.mappingCone.inr_f_fst_v,
    HomologicalComplex.zero_f_apply, zero_comp, zero_comp, zero_add,
    ← HomologicalComplex.comp_f_assoc, CochainComplex.mappingCone.inr_f_snd_v,
    HomologicalComplex.id_f, id_comp]

lemma totalMappingConeIso_mor₃ [HasCoproducts.{0} 𝒜] {K L : HomologicalComplex₂ 𝒜 (.up ℤ) (.up ℤ)}
  (ψ : K ⟶ L) :
    (totalMappingConeIso ψ).hom ≫
      (CochainComplex.mappingCone.triangle (HomologicalComplex₂.total.map ψ (.up ℤ))).mor₃ =
      HomologicalComplex₂.total.map (CochainComplex.mappingCone.triangle ψ).mor₃ (.up ℤ) ≫
        (K.totalShift₁Iso (1 : ℤ)).hom := by
  apply HomologicalComplex.hom_ext; intro s; apply HomologicalComplex₂.total.hom_ext; intro q p h
  change q + p = s at h
  have hIso : (totalMappingConeIso ψ).hom.f s = (totalMappingConeXIso ψ s).hom := rfl
  let m₃ := (CochainComplex.mappingCone.triangle (HomologicalComplex₂.total.map ψ (.up ℤ))).mor₃
  let m₃' := (CochainComplex.mappingCone.triangle ψ).mor₃
  refine (congrArg (_ ≫ ·) (HomologicalComplex.comp_f (totalMappingConeIso ψ).hom m₃ s)).trans ?_
  refine (Eq.trans ?_ (congrArg (_ ≫ ·)
    (HomologicalComplex.comp_f (HomologicalComplex₂.total.map m₃' (.up ℤ))
      (K.totalShift₁Iso (1 : ℤ)).hom s)).symm)
  have hL2 : HomologicalComplex₂.ιTotal (CochainComplex.mappingCone ψ) (.up ℤ) q p s h ≫
      ((totalMappingConeIso ψ).hom.f s ≫ m₃.f s) =
      (HomologicalComplex₂.ιTotal (CochainComplex.mappingCone ψ) (.up ℤ) q p s h ≫
        (totalMappingConeXIso ψ s).hom) ≫ m₃.f s :=
    (congrArg (_ ≫ ·) (congrArg (· ≫ m₃.f s) hIso)).trans (assoc _ _ _).symm
  have hR2 : HomologicalComplex₂.ιTotal (CochainComplex.mappingCone ψ) (.up ℤ) q p s h ≫
      ((HomologicalComplex₂.total.map m₃' (.up ℤ)).f s ≫ (K.totalShift₁Iso (1 : ℤ)).hom.f s) =
      ((m₃'.f q).f p ≫ (K.shiftFunctor₁XXIso q 1 (q + 1) rfl p).hom) ≫
        K.ιTotal (.up ℤ) (q + 1) p (s + 1) (by change q + 1 + p = s + 1; omega) ≫
        (CochainComplex.shiftFunctorObjXIso (K.total (.up ℤ)) 1 s (s + 1) rfl).inv := by
    exact ((HomologicalComplex₂.ιTotal_map_assoc _ _ m₃' (.up ℤ) q p s h _).trans
      (congrArg (_ ≫ ·) (K.ι_totalShift₁Iso_hom_f 1 q p s h (q + 1) rfl (s + 1) rfl))).trans
      (assoc _ _ _).symm
  refine hL2.trans (Eq.trans ?_ hR2.symm)
  have hMor : (m₃'.f q).f p ≫ (K.shiftFunctor₁XXIso q 1 (q + 1) rfl p).hom =
      -((CochainComplex.mappingCone.fst ψ).1.v q (q + 1) rfl).f p := by
    have h1 : (K.shiftFunctor₁XXIso q 1 (q + 1) rfl p).hom = 𝟙 ((K.X (q + 1)).X p) :=
      congrArg Iso.hom (K.shiftFunctor₁XXIso_refl q p 1)
    refine ((congrArg (_ ≫ ·) h1).trans (comp_id _)).trans ?_
    have h2 : m₃'.f q = -(CochainComplex.mappingCone.fst ψ).1.v q (q + 1) rfl :=
      (CochainComplex.mappingCone.ext_from_iff ψ (q + 1) q rfl _ _).mpr
        ⟨by
          refine (CochainComplex.mappingCone.inl_v_triangle_mor₃_f ψ (q + 1) q (by omega)).trans ?_
          symm
          refine (Preadditive.comp_neg _ _).trans (congrArg Neg.neg ?_)
          exact (CochainComplex.mappingCone.inl_v_fst_v ψ (q + 1) q rfl).trans
            (by simp [CochainComplex.shiftFunctorObjXIso]),
         by
          refine (CochainComplex.mappingCone.inr_f_triangle_mor₃_f ψ q).trans ?_
          symm
          refine (Preadditive.comp_neg _ _).trans ?_
          exact (congrArg Neg.neg
            (CochainComplex.mappingCone.inr_f_fst_v ψ q (q + 1) rfl)).trans neg_zero⟩
    rw [h2, HomologicalComplex.neg_f_apply]
  refine Eq.trans ?_ ((neg_comp _ _).symm.trans (congrArg (· ≫ _) hMor.symm))
  have hTD : HomologicalComplex₂.ιTotal (CochainComplex.mappingCone ψ) (.up ℤ) q p s h ≫
      (totalMappingConeXIso ψ s).hom =
      ((CochainComplex.mappingCone.fst ψ).1.v q (q + 1) rfl).f p ≫
        K.ιTotal (.up ℤ) (q + 1) p (s + 1) (by change q + 1 + p = s + 1; omega) ≫
        (CochainComplex.mappingCone.inl (HomologicalComplex₂.total.map ψ (.up ℤ))).v (s + 1) s
          (by omega) +
      ((CochainComplex.mappingCone.snd ψ).v q q (add_zero q)).f p ≫
        L.ιTotal (.up ℤ) q p s h ≫
        (CochainComplex.mappingCone.inr (HomologicalComplex₂.total.map ψ (.up ℤ))).f s := by
    dsimp only [totalMappingConeXIso]
    exact HomologicalComplex₂.ι_totalDesc (CochainComplex.mappingCone ψ) _ q p
      (show (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (q, p) = s from h)
  refine (congrArg (· ≫ m₃.f s) hTD).trans ?_
  have hT1 : (((CochainComplex.mappingCone.fst ψ).1.v q (q + 1) rfl).f p ≫
      K.ιTotal (.up ℤ) (q + 1) p (s + 1) (by change q + 1 + p = s + 1; omega) ≫
      (CochainComplex.mappingCone.inl (HomologicalComplex₂.total.map ψ (.up ℤ))).v (s + 1) s
        (by omega)) ≫ m₃.f s =
      -(((CochainComplex.mappingCone.fst ψ).1.v q (q + 1) rfl).f p ≫
        K.ιTotal (.up ℤ) (q + 1) p (s + 1) (by change q + 1 + p = s + 1; omega) ≫
        (CochainComplex.shiftFunctorObjXIso (K.total (.up ℤ)) 1 s (s + 1) rfl).inv) := by
    have hM3a : (CochainComplex.mappingCone.inl (HomologicalComplex₂.total.map ψ (.up ℤ))).v
        (s + 1) s (by omega) ≫ m₃.f s =
        -(CochainComplex.shiftFunctorObjXIso (K.total (.up ℤ)) 1 s (s + 1) rfl).inv :=
      CochainComplex.mappingCone.inl_v_triangle_mor₃_f
        (HomologicalComplex₂.total.map ψ (.up ℤ)) (s + 1) s (by omega)
    refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) ((assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hM3a).trans (Preadditive.comp_neg _ _)))).trans
      (Preadditive.comp_neg _ _))
  have hT2 : (((CochainComplex.mappingCone.snd ψ).v q q (add_zero q)).f p ≫
      L.ιTotal (.up ℤ) q p s h ≫
      (CochainComplex.mappingCone.inr (HomologicalComplex₂.total.map ψ (.up ℤ))).f s) ≫
      m₃.f s = 0 := by
    have hM3b : (CochainComplex.mappingCone.inr (HomologicalComplex₂.total.map ψ (.up ℤ))).f s ≫
        m₃.f s = 0 :=
      CochainComplex.mappingCone.inr_f_triangle_mor₃_f
        (HomologicalComplex₂.total.map ψ (.up ℤ)) s
    exact (assoc _ _ _).trans ((congrArg (_ ≫ ·) ((assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hM3b).trans comp_zero))).trans comp_zero)
  exact (Preadditive.add_comp _ _ _ _ _ _).trans
    ((congrArg₂ (· + ·) hT1 hT2).trans (add_zero _))

end Bicomplex

/-! ### Totalization functor `phiPlus : DerivedCategory.Plus C⁺ ⥤ DerivedCategory.Plus C⁻` -/

section GenDerivedTot

variable {𝒞 𝒟 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
  [Category.{u} 𝒟] [Abelian 𝒟] [HasCoproducts.{0} 𝒟]
  (F : 𝒞 ⥤ CochainComplex 𝒟 ℤ) [F.Additive]

noncomputable def genBic : CochainComplex 𝒞 ℤ ⥤ HomologicalComplex₂ 𝒟 (.up ℤ) (.up ℤ) :=
  F.mapHomologicalComplex (.up ℤ)

instance instAdditiveGenBic : (genBic F).Additive :=
  inferInstanceAs ((F.mapHomologicalComplex (.up ℤ)).Additive)

noncomputable instance instCommShiftGenBic : (genBic F).CommShift ℤ :=
  inferInstanceAs ((F.mapHomologicalComplex (.up ℤ)).CommShift ℤ)

noncomputable def genTotFunc : CochainComplex 𝒞 ℤ ⥤ CochainComplex 𝒟 ℤ :=
  genBic F ⋙ HomologicalComplex₂.totalFunctor 𝒟 (.up ℤ) (.up ℤ) (.up ℤ)

instance instAdditiveGenTotFunc : (genTotFunc F).Additive :=
  inferInstanceAs ((genBic F ⋙ _).Additive)

noncomputable instance instCommShiftGenTotFunc : (genTotFunc F).CommShift ℤ :=
  inferInstanceAs ((genBic F ⋙ _).CommShift ℤ)

noncomputable def genTotHo : HomotopyCategory 𝒞 (.up ℤ) ⥤ HomotopyCategory 𝒟 (.up ℤ) :=
  CategoryTheory.Quotient.lift _
    (genTotFunc F ⋙ HomotopyCategory.quotient 𝒟 (.up ℤ))
    (fun _ _ _ _ ⟨H⟩ =>
      HomotopyCategory.eq_of_homotopy _ _ (totalHomotopy (F.mapHomotopy H)))

noncomputable def genTotHoFactors :
    HomotopyCategory.quotient 𝒞 (.up ℤ) ⋙ genTotHo F ≅
      genTotFunc F ⋙ HomotopyCategory.quotient 𝒟 (.up ℤ) :=
  CategoryTheory.Quotient.lift.isLift _ _ _

instance instAdditiveGenTotHo : (genTotHo F).Additive where
  map_add {K L} f g := by
    obtain ⟨K, rfl⟩ := K.quotient_obj_surjective
    obtain ⟨L, rfl⟩ := L.quotient_obj_surjective
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
    rw [← Functor.map_add]
    change (HomotopyCategory.quotient _ _).map ((genTotFunc F).map (f + g)) =
      (HomotopyCategory.quotient _ _).map ((genTotFunc F).map f) +
        (HomotopyCategory.quotient _ _).map ((genTotFunc F).map g)
    rw [Functor.map_add, Functor.map_add]

noncomputable instance instCommShiftGenTotHo : (genTotHo F).CommShift ℤ :=
  CategoryTheory.Quotient.liftCommShift _ _ _ _

instance instCommShiftGenTotHoFactors : NatTrans.CommShift (genTotHoFactors F).hom ℤ :=
  CategoryTheory.Quotient.liftCommShift_compatibility _ _ _ _

instance instIsTriangulatedGenTotHo : (genTotHo F).IsTriangulated where
  map_distinguished := by
    rintro T ⟨K, L, φ, ⟨e⟩⟩
    let eCone : (genTotFunc F).obj (CochainComplex.mappingCone φ) ≅
        CochainComplex.mappingCone ((genTotFunc F).map φ) :=
      HomologicalComplex₂.total.mapIso
        (CochainComplex.mappingCone.mapHomologicalComplexIso φ F) (.up ℤ) ≪≫
        totalMappingConeIso ((genBic F).map φ)
    refine ⟨_, _, (genTotFunc F).map φ,
      ⟨(genTotHo F).mapTriangle.mapIso e ≪≫
        (Functor.mapTriangleCompIso (HomotopyCategory.quotient _ _) (genTotHo F)).symm.app
          (CochainComplex.mappingCone.triangle φ) ≪≫
        (Functor.mapTriangleIso (genTotHoFactors F)).app
          (CochainComplex.mappingCone.triangle φ) ≪≫
        (Functor.mapTriangleCompIso (genTotFunc F) (HomotopyCategory.quotient _ _)).app
          (CochainComplex.mappingCone.triangle φ) ≪≫
        (HomotopyCategory.quotient _ _).mapTriangle.mapIso
          (Triangle.isoMk _ _ (Iso.refl ((genTotFunc F).obj K)) (Iso.refl ((genTotFunc F).obj L))
            eCone (by exact (comp_id _).trans (id_comp _).symm) ?_ ?_)⟩⟩
    · refine Eq.trans ?_ (id_comp (CochainComplex.mappingCone.inr ((genTotFunc F).map φ))).symm
      have hInr : (genBic F).map (CochainComplex.mappingCone.inr φ) ≫
          (CochainComplex.mappingCone.mapHomologicalComplexIso φ F).hom =
          CochainComplex.mappingCone.inr ((genBic F).map φ) :=
        CochainComplex.mappingCone.map_inr φ F
      exact (assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) ((HomologicalComplex₂.total.map_comp _ _ (.up ℤ)).symm.trans
          (congrArg (HomologicalComplex₂.total.map · (.up ℤ)) hInr))).trans
          (totalMappingConeIso_inr ((genBic F).map φ)))
    · have hId : (shiftFunctor (CochainComplex 𝒟 ℤ) (1 : ℤ)).map
          (𝟙 ((genTotFunc F).obj K)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
      refine ((congrArg (_ ≫ ·) hId).trans (comp_id _)).trans ?_
      symm
      have hM3 : (CochainComplex.mappingCone.mapHomologicalComplexIso φ F).hom ≫
          (CochainComplex.mappingCone.triangle ((genBic F).map φ)).mor₃ =
          (genBic F).map (CochainComplex.mappingCone.triangle φ).mor₃ ≫
          ((genBic F).commShiftIso (1 : ℤ)).hom.app K := by
        refine (cancel_epi (CochainComplex.mappingCone.mapHomologicalComplexIso φ F).inv).mp ?_
        refine (Iso.inv_hom_id_assoc (CochainComplex.mappingCone.mapHomologicalComplexIso φ F)
          _).trans ?_
        apply HomologicalComplex.hom_ext; intro q
        have h1 := CochainComplex.mappingCone.inl_v_triangle_mor₃_f ((genBic F).map φ) (q + 1) q
          (by omega)
        have h1' := CochainComplex.mappingCone.inl_v_triangle_mor₃_f φ (q + 1) q (by omega)
        have h2 := CochainComplex.mappingCone.inr_f_triangle_mor₃_f ((genBic F).map φ) q
        have h2' := CochainComplex.mappingCone.inr_f_triangle_mor₃_f φ q
        refine (CochainComplex.mappingCone.ext_from_iff ((genBic F).map φ) (q +
          1) q (by omega) _ _).mpr
          ⟨?_, ?_⟩
        · refine h1.trans ?_
          have hR1 : (CochainComplex.mappingCone.inl
                ((F.mapHomologicalComplex (.up ℤ)).map φ)).v (q + 1) q (by omega) ≫
              (CochainComplex.mappingCone.mapHomologicalComplexXIso' φ F q (q + 1) rfl).inv =
              F.map ((CochainComplex.mappingCone.inl φ).v (q + 1) q (by omega)) := by
            let ψF := (F.mapHomologicalComplex (.up ℤ)).map φ
            let u₁ := F.map ((CochainComplex.mappingCone.inl φ).v (q + 1) q (by omega))
            let u₂ := F.map ((CochainComplex.mappingCone.inr φ).f q)
            have ht1 : (CochainComplex.mappingCone.inl ψF).v (q + 1) q (by omega) ≫
                (CochainComplex.mappingCone.fst ψF).1.v q (q + 1) (by omega) ≫ u₁ = u₁ :=
              ((assoc _ _ _).symm.trans (congrArg (· ≫ u₁)
                (CochainComplex.mappingCone.inl_v_fst_v ψF (q + 1) q (by omega)))).trans
                (id_comp u₁)
            have ht2 : (CochainComplex.mappingCone.inl ψF).v (q + 1) q (by omega) ≫
                (CochainComplex.mappingCone.snd ψF).v q q (add_zero q) ≫ u₂ = 0 :=
              ((assoc _ _ _).symm.trans (congrArg (· ≫ u₂)
                (CochainComplex.mappingCone.inl_v_snd_v ψF (q + 1) q (by omega)))).trans
                zero_comp
            exact (Preadditive.comp_add _ _ _ _ _ _).trans
              ((congrArg₂ (· + ·) ht1 ht2).trans (add_zero u₁))
          symm
          let v₂ := F.map ((CochainComplex.mappingCone.triangle φ).mor₃.f q)
          let v₃ := (((genBic F).commShiftIso (1 : ℤ)).hom.app K).f q
          refine ((assoc _ _ (v₂ ≫ v₃)).symm.trans ((assoc _ v₂ v₃).symm.trans
            (congrArg (· ≫ v₃) (congrArg (· ≫ v₂) hR1)))).trans ?_
          refine ((congrArg (· ≫ v₃) (F.map_comp _ _).symm).trans
            (congrArg (fun x => F.map x ≫ v₃) h1')).trans ?_
          refine ((congrArg (· ≫ v₃) F.map_neg).trans (Preadditive.neg_comp _ v₃)).trans ?_
          refine congrArg Neg.neg ((comp_id _).trans ?_)
          simp [genBic, CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq]; rfl
        · refine h2.trans ?_
          have hR2 : (CochainComplex.mappingCone.inr
                ((F.mapHomologicalComplex (.up ℤ)).map φ)).f q ≫
              (CochainComplex.mappingCone.mapHomologicalComplexXIso' φ F q (q + 1) rfl).inv =
              F.map ((CochainComplex.mappingCone.inr φ).f q) := by
            let ψF := (F.mapHomologicalComplex (.up ℤ)).map φ
            let u₁ := F.map ((CochainComplex.mappingCone.inl φ).v (q + 1) q (by omega))
            let u₂ := F.map ((CochainComplex.mappingCone.inr φ).f q)
            have ht1 : (CochainComplex.mappingCone.inr ψF).f q ≫
                (CochainComplex.mappingCone.fst ψF).1.v q (q + 1) (by omega) ≫ u₁ = 0 :=
              ((assoc _ _ _).symm.trans (congrArg (· ≫ u₁)
                (CochainComplex.mappingCone.inr_f_fst_v ψF q (q + 1) (by omega)))).trans
                zero_comp
            have ht2 : (CochainComplex.mappingCone.inr ψF).f q ≫
                (CochainComplex.mappingCone.snd ψF).v q q (add_zero q) ≫ u₂ = u₂ :=
              ((assoc _ _ _).symm.trans (congrArg (· ≫ u₂)
                (CochainComplex.mappingCone.inr_f_snd_v ψF q))).trans
                (id_comp u₂)
            exact (Preadditive.comp_add _ _ _ _ _ _).trans
              ((congrArg₂ (· + ·) ht1 ht2).trans (zero_add u₂))
          symm
          let v₂ := F.map ((CochainComplex.mappingCone.triangle φ).mor₃.f q)
          let v₃ := (((genBic F).commShiftIso (1 : ℤ)).hom.app K).f q
          refine ((assoc _ _ (v₂ ≫ v₃)).symm.trans ((assoc _ v₂ v₃).symm.trans
            (congrArg (· ≫ v₃) (congrArg (· ≫ v₂) hR2)))).trans ?_
          refine ((congrArg (· ≫ v₃) (F.map_comp _ _).symm).trans
            (congrArg (fun x => F.map x ≫ v₃) h2')).trans ?_
          exact (congrArg (· ≫ v₃) (F.map_zero _ _)).trans zero_comp
      have hCS : ((genTotFunc F).commShiftIso (1 : ℤ)).hom.app K =
          HomologicalComplex₂.total.map (((genBic F).commShiftIso (1 : ℤ)).hom.app K) (.up ℤ) ≫
            (((genBic F).obj K).totalShift₁Iso (1 : ℤ)).hom :=
        Functor.commShiftIso_comp_hom_app (genBic F)
          (HomologicalComplex₂.totalFunctor 𝒟 (.up ℤ) (.up ℤ) (.up ℤ)) (1 : ℤ) K
      refine (assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (totalMappingConeIso_mor₃ ((genBic F).map φ))).trans ?_)
      refine ((assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((HomologicalComplex₂.total.map_comp _ _ (.up ℤ)).symm.trans
          ((congrArg (HomologicalComplex₂.total.map · (.up ℤ)) hM3).trans
            (HomologicalComplex₂.total.map_comp _ _ (.up ℤ)))))).trans ?_
      exact (assoc _ _ _).trans (congrArg (_ ≫ ·) hCS.symm)

noncomputable def genTotPlus
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a) :
    HomotopyCategory.Plus 𝒞 ⥤ HomotopyCategory.Plus 𝒟 :=
  (HomotopyCategory.plus 𝒟).lift
    (HomotopyCategory.Plus.ι 𝒞 ⋙ genTotHo F)
    (by
      rintro ⟨K, hK⟩
      obtain ⟨K, rfl⟩ := K.quotient_obj_surjective
      obtain ⟨a, _⟩ := (HomotopyCategory.plus_quotient_obj_iff K).mp hK
      exact (HomotopyCategory.plus_quotient_obj_iff ((genTotFunc F).obj K)).mpr ⟨a, hGE K a⟩)

noncomputable instance instCommShiftGenTotPlus
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a) :
    (genTotPlus F hGE).CommShift ℤ :=
  inferInstanceAs (((HomotopyCategory.plus 𝒟).lift _ _).CommShift ℤ)

instance instIsTriangulatedGenTotPlus
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a) :
    (genTotPlus F hGE).IsTriangulated :=
  inferInstanceAs (((HomotopyCategory.plus 𝒟).lift _ _).IsTriangulated)

instance instAdditiveGenTotPlus
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a) :
    (genTotPlus F hGE).Additive := inferInstance

lemma genTotPlus_inverts_quasiIso [HasDerivedCategory 𝒟]
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a)
    (hAc : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      (∀ q, K.ExactAt q) → ∀ s, ((genTotFunc F).obj K).ExactAt s) :
    (HomotopyCategory.Plus.quasiIso 𝒞).IsInvertedBy
      (genTotPlus F hGE ⋙ DerivedCategory.Plus.Qh) := by
  intro K L f hf
  rw [HomotopyCategory.Plus.quasiIso_eq_subcategoryAcyclic_trW] at hf
  obtain ⟨M, g, h, hT, hM⟩ := hf
  have hT' := (genTotPlus F hGE).map_distinguished _ hT
  have hM' : HomotopyCategory.Plus.subcategoryAcyclic 𝒟 ((genTotPlus F hGE).obj M) := by
    obtain ⟨M₀, hM₀⟩ := M
    obtain ⟨M₀, rfl⟩ := M₀.quotient_obj_surjective
    obtain ⟨a, _⟩ := (HomotopyCategory.plus_quotient_obj_iff M₀).mp hM₀
    change HomotopyCategory.subcategoryAcyclic 𝒞 ((HomotopyCategory.quotient _ _).obj M₀) at hM
    rw [HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hM
    change HomotopyCategory.subcategoryAcyclic 𝒟
      ((genTotHo F).obj ((HomotopyCategory.quotient _ _).obj M₀))
    refine (HomotopyCategory.subcategoryAcyclic 𝒟).prop_of_iso ((genTotHoFactors F).symm.app M₀) ?_
    exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).mpr (hAc M₀ a hM)
  exact Localization.inverts DerivedCategory.Plus.Qh
    (HomotopyCategory.Plus.subcategoryAcyclic 𝒟).trW _ (ObjectProperty.trW.mk _ hT' hM')

noncomputable def genPhiPlus [HasDerivedCategory 𝒞] [HasDerivedCategory 𝒟]
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a)
    (hAc : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      (∀ q, K.ExactAt q) → ∀ s, ((genTotFunc F).obj K).ExactAt s) :
    DerivedCategory.Plus 𝒞 ⥤ DerivedCategory.Plus 𝒟 :=
  Localization.lift (genTotPlus F hGE ⋙ DerivedCategory.Plus.Qh)
    (genTotPlus_inverts_quasiIso F hGE hAc) DerivedCategory.Plus.Qh

noncomputable def genPhiPlusFactors [HasDerivedCategory 𝒞] [HasDerivedCategory 𝒟]
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a)
    (hAc : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      (∀ q, K.ExactAt q) → ∀ s, ((genTotFunc F).obj K).ExactAt s) :
    DerivedCategory.Plus.Qh ⋙ genPhiPlus F hGE hAc ≅
      genTotPlus F hGE ⋙ DerivedCategory.Plus.Qh :=
  Localization.fac (genTotPlus F hGE ⋙ DerivedCategory.Plus.Qh)
    (genTotPlus_inverts_quasiIso F hGE hAc) DerivedCategory.Plus.Qh

noncomputable instance instLiftingGenPhiPlus [HasDerivedCategory 𝒞] [HasDerivedCategory 𝒟]
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a)
    (hAc : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      (∀ q, K.ExactAt q) → ∀ s, ((genTotFunc F).obj K).ExactAt s) :
    Localization.Lifting DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso 𝒞)
      (genTotPlus F hGE ⋙ DerivedCategory.Plus.Qh) (genPhiPlus F hGE hAc) :=
  ⟨genPhiPlusFactors F hGE hAc⟩

noncomputable instance instCommShiftGenPhiPlus [HasDerivedCategory 𝒞] [HasDerivedCategory 𝒟]
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a)
    (hAc : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      (∀ q, K.ExactAt q) → ∀ s, ((genTotFunc F).obj K).ExactAt s) :
    (genPhiPlus F hGE hAc).CommShift ℤ :=
  Functor.commShiftOfLocalization DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso 𝒞) ℤ
    (genTotPlus F hGE ⋙ DerivedCategory.Plus.Qh) (genPhiPlus F hGE hAc)

instance instCommShiftGenPhiPlusFactors [HasDerivedCategory 𝒞] [HasDerivedCategory 𝒟]
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a)
    (hAc : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      (∀ q, K.ExactAt q) → ∀ s, ((genTotFunc F).obj K).ExactAt s) :
    NatTrans.CommShift (genPhiPlusFactors F hGE hAc).hom ℤ :=
  NatTrans.commShift_iso_hom_of_localization DerivedCategory.Plus.Qh
    (HomotopyCategory.Plus.quasiIso 𝒞) ℤ
    (genTotPlus F hGE ⋙ DerivedCategory.Plus.Qh) (genPhiPlus F hGE hAc)

instance instIsTriangulatedGenPhiPlus [HasDerivedCategory 𝒞] [HasDerivedCategory 𝒟]
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a)
    (hAc : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      (∀ q, K.ExactAt q) → ∀ s, ((genTotFunc F).obj K).ExactAt s) :
    (genPhiPlus F hGE hAc).IsTriangulated :=
  Functor.isTriangulated_of_precomp_iso (genPhiPlusFactors F hGE hAc)

instance instAdditiveGenPhiPlus [HasDerivedCategory 𝒞] [HasDerivedCategory 𝒟]
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a)
    (hAc : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      (∀ q, K.ExactAt q) → ∀ s, ((genTotFunc F).obj K).ExactAt s) :
    (genPhiPlus F hGE hAc).Additive := inferInstance

noncomputable def genTotSingleZeroIso (A : 𝒞) :
    F.obj A ≅ (genTotFunc F).obj ((CochainComplex.singleFunctor 𝒞 0).obj A) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun s =>
      { hom := (F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).inv).f s ≫
          ((genBic F).obj ((CochainComplex.singleFunctor 𝒞 0).obj A)).ιTotal (.up ℤ) 0 s s
            (zero_add s)
        inv := ((genBic F).obj ((CochainComplex.singleFunctor 𝒞 0).obj A)).totalDesc fun q p h =>
          if hq : q = 0 then
            eqToHom (eqToHom_XX_eq ((genBic F).obj ((CochainComplex.singleFunctor 𝒞 0).obj A))
              hq (by change q + p = s at h; omega)) ≫
              (F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom).f s
          else 0
        hom_inv_id := by
          refine (assoc _ _ _).trans ?_
          refine (congrArg (_ ≫ ·)
            (HomologicalComplex₂.ι_totalDesc ((genBic F).obj _) _ 0 s (zero_add s))).trans ?_
          rw [dif_pos rfl, eqToHom_refl]
          refine (congrArg (_ ≫ ·) (id_comp _)).trans ?_
          refine (HomologicalComplex.comp_f _ _ s).symm.trans ?_
          rw [← Functor.map_comp, Iso.inv_hom_id,
            CategoryTheory.Functor.map_id, HomologicalComplex.id_f]
        inv_hom_id := by
          apply HomologicalComplex₂.total.hom_ext; intro q p h
          change q + p = s at h
          refine ((assoc _ _ _).symm.trans (congrArg (· ≫ _)
            (HomologicalComplex₂.ι_totalDesc ((genBic F).obj _) _ q p h))).trans ?_
          refine Eq.trans ?_ (comp_id _).symm
          by_cases hq : q = 0
          · subst hq; obtain rfl : p = s := zero_add p ▸ h
            rw [dif_pos rfl]
            have hId : eqToHom (eqToHom_XX_eq
                ((genBic F).obj ((CochainComplex.singleFunctor 𝒞 0).obj A))
                (rfl : (0 : ℤ) = 0) (rfl : p = p)) ≫
                (F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom).f p =
                (F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom).f p :=
              id_comp _
            refine (congrArg (fun x => x ≫ _) hId).trans ((assoc _ _ _).symm.trans ?_)
            refine (congrArg (· ≫ _) (HomologicalComplex.comp_f _ _ p).symm).trans ?_
            rw [← Functor.map_comp, Iso.hom_inv_id,
              CategoryTheory.Functor.map_id, HomologicalComplex.id_f]
            exact id_comp _
          · rw [dif_neg hq, zero_comp]
            exact ((HomologicalComplex.eval 𝒟 (.up ℤ) p).map_isZero
              (F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 A q hq))).eq_of_src _
                _ })
    (by
      rintro s _ rfl
      let K₀ := (genBic F).obj ((CochainComplex.singleFunctor 𝒞 0).obj A)
      have hD1 : (K₀.d 0 1).f s = 0 := by
        have hd01 : ((CochainComplex.singleFunctor 𝒞 0).obj A).d 0 1 = 0 :=
          HomologicalComplex.single_obj_d (.up ℤ) 0 A 0 1
        change (F.map (((CochainComplex.singleFunctor 𝒞 0).obj A).d 0 1)).f s = 0
        rw [hd01, Functor.map_zero, HomologicalComplex.zero_f_apply]
      have hMid : K₀.ιTotal (.up ℤ) 0 s s (zero_add s) ≫ (K₀.total (.up ℤ)).d s (s + 1) =
          (K₀.X 0).d s (s + 1) ≫ K₀.ιTotal (.up ℤ) 0 (s + 1) (s + 1) (zero_add (s + 1)) := by
        rw [HomologicalComplex₂.total_d, comp_add, HomologicalComplex₂.ι_D₁,
          HomologicalComplex₂.ι_D₂,
          HomologicalComplex₂.d₁_eq K₀ (.up ℤ) (show (0 : ℤ) + 1 = 1 by omega) s (s + 1)
            (by change 1 + s = s + 1; omega),
          HomologicalComplex₂.d₂_eq K₀ (.up ℤ) 0 (show s + 1 = s + 1 from rfl) (s + 1)
            (zero_add _),
          hD1, zero_comp, smul_zero, zero_add]
        exact one_smul _ _
      let ι₁ := K₀.ιTotal (.up ℤ) 0 (s + 1) (s + 1) (zero_add (s + 1))
      exact (assoc _ _ _).trans ((congrArg (_ ≫ ·) hMid).trans
        (HomologicalComplex.Hom.comm_assoc
          (F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).inv) s (s + 1) ι₁)))

noncomputable def genAugTotChain (A : 𝒞) (B : 𝒟)
    (α₀ : (CochainComplex.singleFunctor 𝒟 0).obj B ⟶ F.obj A) :
    (CochainComplex.singleFunctor 𝒟 0).obj B ⟶
      (genTotFunc F).obj ((CochainComplex.singleFunctor 𝒞 0).obj A) :=
  α₀ ≫ (genTotSingleZeroIso F A).hom

lemma quasiIso_genAugTotChain (A : 𝒞) (B : 𝒟)
    (α₀ : (CochainComplex.singleFunctor 𝒟 0).obj B ⟶ F.obj A) [QuasiIso α₀] :
    QuasiIso (genAugTotChain F A B α₀) := by
  dsimp only [genAugTotChain]; infer_instance

noncomputable def mkPlusHo (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a] :
    HomotopyCategory.Plus 𝒞 :=
  ⟨(HomotopyCategory.quotient 𝒞 (.up ℤ)).obj K,
    (HomotopyCategory.plus_quotient_obj_iff K).mpr ⟨a, inferInstance⟩⟩

noncomputable def mkPlusHoMap {K L : CochainComplex 𝒞 ℤ} (a b : ℤ)
    [K.IsStrictlyGE a] [L.IsStrictlyGE b] (f : K ⟶ L) : mkPlusHo K a ⟶ mkPlusHo L b :=
  ObjectProperty.homMk ((HomotopyCategory.quotient 𝒞 (.up ℤ)).map f)

lemma isIso_Qh_mkPlusHoMap [HasDerivedCategory 𝒞] {K L : CochainComplex 𝒞 ℤ} (a b : ℤ)
    [K.IsStrictlyGE a] [L.IsStrictlyGE b] (f : K ⟶ L) [QuasiIso f] :
    IsIso (DerivedCategory.Plus.Qh.map (mkPlusHoMap a b f)) := by
  apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso 𝒞)
  rw [HomotopyCategory.Plus.quasiIso_iff]
  change HomotopyCategory.quasiIso 𝒞 (.up ℤ) ((HomotopyCategory.quotient 𝒞 (.up ℤ)).map f)
  rw [HomotopyCategory.quotient_map_mem_quasiIso_iff, HomologicalComplex.mem_quasiIso_iff]
  infer_instance

noncomputable def plusSingleIsoQh [HasDerivedCategory 𝒞] (A : 𝒞) :
    (DerivedCategory.Plus.singleFunctor 𝒞 0).obj A ≅
      DerivedCategory.Plus.Qh.obj (mkPlusHo ((CochainComplex.singleFunctor 𝒞 0).obj A) 0) :=
  DerivedCategory.Plus.ι.preimageIso
    (((DerivedCategory.singleFunctorIsoCompQ 𝒞 0).app A) ≪≫
      (DerivedCategory.quotientCompQhIso 𝒞).app ((CochainComplex.singleFunctor 𝒞 0).obj A))

noncomputable def genPhiPlusSingleZeroIso [HasDerivedCategory 𝒞] [HasDerivedCategory 𝒟]
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a)
    (hAc : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      (∀ n : ℤ, K.ExactAt n) → ∀ n : ℤ, ((genTotFunc F).obj K).ExactAt n)
    (A : 𝒞) (B : 𝒟)
    (α₀ : (CochainComplex.singleFunctor 𝒟 0).obj B ⟶ F.obj A)
    [QuasiIso α₀] :
    (DerivedCategory.Plus.singleFunctor 𝒟 0).obj B ≅
      (genPhiPlus F hGE hAc).obj ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj A) := by
  let α : (CochainComplex.singleFunctor 𝒟 0).obj B ⟶
      (genTotFunc F).obj ((CochainComplex.singleFunctor 𝒞 0).obj A) :=
    α₀ ≫ (genTotSingleZeroIso F A).hom
  have : QuasiIso α := by dsimp only [α]; infer_instance
  have := hGE ((CochainComplex.singleFunctor 𝒞 0).obj A) 0
  have := isIso_Qh_mkPlusHoMap 0 0 α
  exact plusSingleIsoQh B ≪≫
    asIso (DerivedCategory.Plus.Qh.map (mkPlusHoMap 0 0 α)) ≪≫
    DerivedCategory.Plus.Qh.mapIso
      ((HomotopyCategory.plus 𝒟).isoMk
        (X := mkPlusHo ((genTotFunc F).obj ((CochainComplex.singleFunctor 𝒞 0).obj A)) 0)
        (Y := (genTotPlus F hGE).obj (mkPlusHo ((CochainComplex.singleFunctor 𝒞 0).obj A) 0))
        ((genTotHoFactors F).symm.app ((CochainComplex.singleFunctor 𝒞 0).obj A))) ≪≫
    (genPhiPlusFactors F hGE hAc).symm.app
      (mkPlusHo ((CochainComplex.singleFunctor 𝒞 0).obj A) 0) ≪≫
    (genPhiPlus F hGE hAc).mapIso (plusSingleIsoQh A).symm

end GenDerivedTot

section DerivedEquiv

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

lemma eqToHom_cDiff_app {a b : ℕ} (h : a = b) (A : SimplicialSheaf G X) :
    eqToHom (congrArg (fun k => (cFunc k).obj A) h) ≫ (cDiff b).app A =
      (cDiff a).app A ≫ eqToHom (congrArg (fun k => (cFunc (k + 1)).obj A) h) := by
  subst h; simp

lemma eqToHom_cFunc_map {a b : ℕ} (h : a = b) {A A' : SimplicialSheaf G X} (f : A ⟶ A') :
    eqToHom (congrArg (fun k => (cFunc k).obj A) h) ≫ (cFunc b).map f =
      (cFunc a).map f ≫ eqToHom (congrArg (fun k => (cFunc k).obj A') h) := by
  subst h; simp

noncomputable def cComplexX (A : SimplicialSheaf G X) (p : ℤ) : RevSimplicialSheaf G X :=
  if 0 ≤ p then (cFunc p.toNat).obj A else 0

lemma cComplexX_pos (A : SimplicialSheaf G X) {p : ℤ} (hp : 0 ≤ p) :
    cComplexX A p = (cFunc p.toNat).obj A := if_pos hp

lemma cComplexX_neg (A : SimplicialSheaf G X) {p : ℤ} (hp : ¬ 0 ≤ p) :
    cComplexX A p = 0 := if_neg hp

noncomputable def cComplexMapF {A A' : SimplicialSheaf G X} (f : A ⟶ A') (p : ℤ) :
    cComplexX A p ⟶ cComplexX A' p :=
  if hp : 0 ≤ p then
    eqToHom (cComplexX_pos A hp) ≫ (cFunc p.toNat).map f ≫ eqToHom (cComplexX_pos A' hp).symm
  else 0

noncomputable def cComplexD (A : SimplicialSheaf G X) (p p' : ℤ) :
    cComplexX A p ⟶ cComplexX A p' :=
  if hp : 0 ≤ p ∧ p + 1 = p' then
    eqToHom (cComplexX_pos A hp.1) ≫ (cDiff p.toNat).app A ≫
      eqToHom (congrArg (fun k => (cFunc k).obj A) (show p.toNat + 1 = p'.toNat by omega)) ≫
      eqToHom (cComplexX_pos A (by omega)).symm
  else 0

noncomputable def cComplexFunctor :
    SimplicialSheaf G X ⥤ CochainComplex (RevSimplicialSheaf G X) ℤ where
  obj A :=
    { X := cComplexX A
      d := cComplexD A
      shape := fun p p' h => dif_neg fun hp => h hp.2
      d_comp_d' := fun p₁ p₂ p₃ h₁₂ h₂₃ => by
        change p₁ + 1 = p₂ at h₁₂; change p₂ + 1 = p₃ at h₂₃
        dsimp only [cComplexD]
        by_cases hp : 0 ≤ p₁
        · rw [dif_pos ⟨hp, h₁₂⟩, dif_pos ⟨by omega, h₂₃⟩]
          simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]
          rw [reassoc_of% (eqToHom_cDiff_app (show p₁.toNat + 1 = p₂.toNat by omega) A),
            ← assoc ((cDiff p₁.toNat).app A), ← NatTrans.comp_app, cDiff_comp,
            NatTrans.app_zero, zero_comp, comp_zero]
        · rw [dif_neg fun h => hp h.1, zero_comp] }
  map {A A'} f :=
    { f := cComplexMapF f
      comm' := fun p p' hpp' => by
        change p + 1 = p' at hpp'
        dsimp only [cComplexMapF, cComplexD]
        by_cases hp : 0 ≤ p
        · have hp' : 0 ≤ p' := by omega
          have h1 : 0 ≤ p ∧ p + 1 = p' := ⟨hp, hpp'⟩
          rw [dif_pos hp, dif_pos hp', dif_pos h1, dif_pos h1]
          simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]
          congr 1
          rw [reassoc_of% (eqToHom_cFunc_map (show p.toNat + 1 = p'.toNat by omega) f),
            eqToHom_trans, ← (cDiff p.toNat).naturality_assoc]
        · rw [dif_neg hp, zero_comp, dif_neg fun h => hp h.1, zero_comp] }
  map_id A := by
    apply HomologicalComplex.hom_ext; intro p
    rw [HomologicalComplex.id_f]; dsimp only [cComplexMapF]
    by_cases hp : 0 ≤ p
    · rw [dif_pos hp, CategoryTheory.Functor.map_id, id_comp, eqToHom_trans, eqToHom_refl]
    · rw [dif_neg hp]
      exact (IsZero.of_iso (isZero_zero _) (eqToIso (cComplexX_neg A hp))).eq_of_src _ _
  map_comp f g := by
    apply HomologicalComplex.hom_ext; intro p
    rw [HomologicalComplex.comp_f]; dsimp only [cComplexMapF]
    by_cases hp : 0 ≤ p
    · rw [dif_pos hp, dif_pos hp, dif_pos hp, Functor.map_comp]; simp
    · rw [dif_neg hp, dif_neg hp, zero_comp]

lemma cComplex_X_pos (A : SimplicialSheaf G X) {p : ℤ} (hp : 0 ≤ p) :
    ((cComplexFunctor (G := G) (X := X)).obj A).X p = (cFunc p.toNat).obj A :=
  cComplexX_pos A hp

lemma cComplex_X_neg (A : SimplicialSheaf G X) {p : ℤ} (hp : ¬ 0 ≤ p) :
    ((cComplexFunctor (G := G) (X := X)).obj A).X p = 0 :=
  cComplexX_neg A hp

lemma cComplex_d_pos (A : SimplicialSheaf G X) {p p' : ℤ} (hp : 0 ≤ p) (hpp' : p + 1 = p') :
    ((cComplexFunctor (G := G) (X := X)).obj A).d p p' =
      eqToHom (cComplex_X_pos A hp) ≫ (cDiff p.toNat).app A ≫
        eqToHom (congrArg (fun k => (cFunc k).obj A) (show p.toNat + 1 = p'.toNat by omega)) ≫
        eqToHom (cComplex_X_pos A (by omega)).symm :=
  by dsimp only [cComplexFunctor, cComplexD]; exact dif_pos ⟨hp, hpp'⟩

instance instAdditiveCComplexFunctor : (cComplexFunctor (G := G) (X := X)).Additive where
  map_add {_ _ f g} := by
    apply HomologicalComplex.hom_ext; intro p
    change cComplexMapF (f + g) p = cComplexMapF f p + cComplexMapF g p
    dsimp only [cComplexMapF]
    by_cases hp : 0 ≤ p
    · rw [dif_pos hp, dif_pos hp, dif_pos hp, Functor.map_add, add_comp, comp_add]
    · rw [dif_neg hp, dif_neg hp, dif_neg hp, zero_add]

noncomputable abbrev cBic :
    CochainComplex (SimplicialSheaf G X) ℤ ⥤
      HomologicalComplex₂ (RevSimplicialSheaf G X) (.up ℤ) (.up ℤ) :=
  genBic (cComplexFunctor (G := G) (X := X))

noncomputable abbrev totFunc :
    CochainComplex (SimplicialSheaf G X) ℤ ⥤ CochainComplex (RevSimplicialSheaf G X) ℤ :=
  genTotFunc (cComplexFunctor (G := G) (X := X))

lemma cBic_isZero_of_ge (K : CochainComplex (SimplicialSheaf G X) ℤ) (a : ℤ)
    [K.IsStrictlyGE a] (q p : ℤ) (h : q < a ∨ p < 0) :
    IsZero ((((cBic (G := G) (X := X)).obj K).X q).X p) := by
  change IsZero ((cComplexFunctor.obj (K.X q)).X p)
  by_cases hp0 : 0 ≤ p
  · rcases h with hq | hp
    · exact IsZero.of_iso ((cFunc p.toNat).map_isZero (K.isZero_of_isStrictlyGE a q hq))
        (eqToIso (cComplex_X_pos (K.X q) hp0))
    · omega
  · exact IsZero.of_iso (isZero_zero _) (eqToIso (cComplex_X_neg (K.X q) hp0))

lemma totFunc_isStrictlyGE (K : CochainComplex (SimplicialSheaf G X) ℤ) (a : ℤ)
    [K.IsStrictlyGE a] : ((totFunc (G := G) (X := X)).obj K).IsStrictlyGE a := by
  have h := total_isStrictlyGE_of_zero ((cBic (G := G) (X := X)).obj K) a 0 (cBic_isZero_of_ge K a)
  rw [add_zero] at h
  exact h

lemma totFunc_X_injective (I : CochainComplex (SimplicialSheaf G X) ℤ) (a : ℤ)
    [I.IsStrictlyGE a] (hInj : ∀ q, Injective (I.X q)) (s : ℤ) :
    Injective (((totFunc (G := G) (X := X)).obj I).X s) := by
  refine total_X_injective_of_zero ((cBic (G := G) (X := X)).obj I) a 0
    (cBic_isZero_of_ge I a) (fun q p => ?_) s
  change Injective ((cComplexFunctor.obj (I.X q)).X p)
  by_cases hp : 0 ≤ p
  · have := hInj q
    exact @Injective.of_iso _ _ _ _ (eqToIso (cComplex_X_pos (I.X q) hp)).symm
      (injective_cFunc p.toNat (I.X q))
  · exact @Injective.of_iso _ _ _ _ (eqToIso (cComplex_X_neg (I.X q) hp)).symm
      { factors := fun g _ _ => ⟨0, (isZero_zero _).eq_of_tgt _ _⟩ }

lemma totFunc_exactAt_of_acyclic (K : CochainComplex (SimplicialSheaf G X) ℤ) (a : ℤ)
    [K.IsStrictlyGE a] (hAc : ∀ q, K.ExactAt q) (s : ℤ) :
    ((totFunc (G := G) (X := X)).obj K).ExactAt s := by
  refine total_exactAt_of_col_exact ((cBic (G := G) (X := X)).obj K) a 0
    (cBic_isZero_of_ge K a) (fun p q => ?_) s
  by_cases hp : 0 ≤ p
  · let eCol : ((cBic (G := G) (X := X)).obj K).flip.X p ≅
        ((cFunc p.toNat).mapHomologicalComplex (.up ℤ)).obj K :=
      HomologicalComplex.Hom.isoOfComponents
        (fun q' => eqToIso (cComplex_X_pos (K.X q') hp))
        (fun q₁ q₂ _ => by
          symm
          change (cComplexFunctor.map (K.d q₁ q₂)).f p ≫ eqToHom (cComplex_X_pos (K.X q₂) hp) =
            eqToHom (cComplex_X_pos (K.X q₁) hp) ≫ (cFunc p.toNat).map (K.d q₁ q₂)
          dsimp only [cComplexFunctor, cComplexMapF]
          rw [dif_pos hp, assoc, assoc]
          exact (congrArg (eqToHom _ ≫ (cFunc p.toNat).map (K.d q₁ q₂) ≫ ·)
            ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
            (congrArg (eqToHom _ ≫ ·) (comp_id _)))
    refine hc_exactAt_of_iso eCol.symm ?_
    rw [HomologicalComplex.exactAt_iff]
    exact ShortComplex.exact_of_iso ((K.sc q).mapNatIso (Iso.refl _))
      ((hAc q).map (cFunc p.toNat))
  · rw [HomologicalComplex.exactAt_iff]
    apply ShortComplex.exact_of_isZero_X₂
    exact IsZero.of_iso (isZero_zero _) (eqToIso (cComplex_X_neg (K.X q) hp))

noncomputable def totHo :
    HomotopyCategory (SimplicialSheaf G X) (.up ℤ) ⥤
      HomotopyCategory (RevSimplicialSheaf G X) (.up ℤ) :=
  genTotHo (cComplexFunctor (G := G) (X := X))

noncomputable def totHoFactors :
    HomotopyCategory.quotient (SimplicialSheaf G X) (.up ℤ) ⋙ totHo (G := G) (X := X) ≅
      totFunc (G := G) (X := X) ⋙ HomotopyCategory.quotient (RevSimplicialSheaf G X) (.up ℤ) :=
  genTotHoFactors (cComplexFunctor (G := G) (X := X))

noncomputable def totPlus :
    HomotopyCategory.Plus (SimplicialSheaf G X) ⥤
      HomotopyCategory.Plus (RevSimplicialSheaf G X) :=
  genTotPlus (cComplexFunctor (G := G) (X := X)) (totFunc_isStrictlyGE (G := G) (X := X))

noncomputable def phiPlus :
    DerivedCategory.Plus (SimplicialSheaf G X) ⥤
      DerivedCategory.Plus (RevSimplicialSheaf G X) :=
  genPhiPlus (cComplexFunctor (G := G) (X := X))
    (totFunc_isStrictlyGE (G := G) (X := X)) (totFunc_exactAt_of_acyclic (G := G) (X := X))

noncomputable def phiPlusFactors :
    DerivedCategory.Plus.Qh ⋙ phiPlus (G := G) (X := X) ≅
      totPlus (G := G) (X := X) ⋙ DerivedCategory.Plus.Qh :=
  genPhiPlusFactors (cComplexFunctor (G := G) (X := X))
    (totFunc_isStrictlyGE (G := G) (X := X)) (totFunc_exactAt_of_acyclic (G := G) (X := X))

noncomputable instance instCommShiftPhiPlus : (phiPlus (G := G) (X := X)).CommShift ℤ :=
  instCommShiftGenPhiPlus _ _ _

instance instIsTriangulatedPhiPlus : (phiPlus (G := G) (X := X)).IsTriangulated :=
  instIsTriangulatedGenPhiPlus _ _ _

instance instAdditivePhiPlus : (phiPlus (G := G) (X := X)).Additive :=
  instAdditiveGenPhiPlus _ _ _

/-! ### Value of `phiPlus` on single Cartesian sheaves and Ext bijection -/

noncomputable def cAugChain (A : SimplicialSheaf G X) (hA : A.IsCartesian) :
    (CochainComplex.singleFunctor (RevSimplicialSheaf G X) 0).obj (cartToRev A hA) ⟶
      (cComplexFunctor (G := G) (X := X)).obj A where
  f p :=
    if hp : p = 0 then
      eqToHom (by subst hp; rfl) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (cartToRev A hA)).hom ≫
        cAug A hA ≫
        eqToHom ((congrArg (fun k => (cFunc k).obj A) (show (0 : ℕ) = p.toNat by omega)).trans
          (cComplex_X_pos A (show 0 ≤ p by omega)).symm)
    else 0
  comm' p p' hpp' := by
    change p + 1 = p' at hpp'; subst hpp'
    by_cases hp : p = 0
    · subst hp
      rw [dif_pos rfl, dif_neg (by omega), comp_zero]
      rw [cComplex_d_pos A (le_refl 0) rfl]
      simp [reassoc_of% (cAug_cDiff A hA)]
    · rw [dif_neg hp, zero_comp]
      by_cases hp' : p + 1 = 0
      · have hd : ((CochainComplex.singleFunctor (RevSimplicialSheaf G X) 0).obj
            (cartToRev A hA)).d p (p + 1) = 0 :=
          HomologicalComplex.single_obj_d (.up ℤ) 0 (cartToRev A hA) p (p + 1)
        exact zero_comp.symm.trans (congrArg (· ≫ _) hd.symm)
      · rw [dif_neg hp', comp_zero]

lemma quasiIso_cAugChain (A : SimplicialSheaf G X) (hA : A.IsCartesian) :
    QuasiIso (cAugChain A hA) := by
  rw [quasiIso_iff]
  intro p
  by_cases hp0 : p = 0
  · subst hp0
    rw [quasiIsoAt_iff' (cAugChain A hA) (-1) 0 1
      ((ComplexShape.up ℤ).prev_eq' (show (-1 : ℤ) + 1 = 0 by omega))
      ((ComplexShape.up ℤ).next_eq' (show (0 : ℤ) + 1 = 1 by omega))]
    have hf₁ : (((CochainComplex.singleFunctor (RevSimplicialSheaf G X) 0).obj
        (cartToRev A hA)).sc' (-1) 0 1).f = 0 :=
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (cartToRev A hA) (-1)
        (by omega)).eq_of_src _ _
    have hg₁ : (((CochainComplex.singleFunctor (RevSimplicialSheaf G X) 0).obj
        (cartToRev A hA)).sc' (-1) 0 1).g = 0 :=
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (cartToRev A hA) 1
        (by omega)).eq_of_tgt _ _
    have hf₂ : (((cComplexFunctor (G := G) (X := X)).obj A).sc' (-1) 0 1).f = 0 :=
      (IsZero.of_iso (isZero_zero _)
        (eqToIso (cComplex_X_neg A (show ¬ (0 : ℤ) ≤ -1 by omega)))).eq_of_src _ _
    rw [ShortComplex.quasiIso_iff_of_zeros _ hf₁ hg₁ hf₂]
    obtain ⟨hMono, hEx⟩ := exact_cAug_zero A hA
    have hf0 : (cAugChain A hA).f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (cartToRev A hA)).hom ≫
          cAug A hA ≫ eqToHom (cComplex_X_pos A (le_refl 0)).symm := by
      dsimp only [cAugChain]; rw [dif_pos rfl]; exact id_comp _
    have hMono' : Mono ((cAugChain A hA).f 0) := ⟨fun {Z} g₁ g₂ hg => by
      let e0 := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (cartToRev A hA)
      let ec := eqToHom (cComplex_X_pos A (le_refl 0)).symm
      have hg' : g₁ ≫ e0.hom ≫ cAug A hA ≫ ec = g₂ ≫ e0.hom ≫ cAug A hA ≫ ec :=
        (congrArg (g₁ ≫ ·) hf0).symm.trans (hg.trans (congrArg (g₂ ≫ ·) hf0))
      have hAssoc : ∀ g : Z ⟶ ((CochainComplex.singleFunctor (RevSimplicialSheaf G X) 0).obj
          (cartToRev A hA)).X 0,
          ((g ≫ e0.hom) ≫ cAug A hA) ≫ ec = g ≫ e0.hom ≫ cAug A hA ≫ ec := fun g =>
        (assoc (g ≫ e0.hom) (cAug A hA) ec).trans (assoc g e0.hom (cAug A hA ≫ ec))
      have h1 := (cancel_mono ec).mp ((hAssoc g₁).trans (hg'.trans (hAssoc g₂).symm))
      have h2 := (cancel_mono (cAug A hA)).mp h1
      have hInv : ∀ g : Z ⟶ ((CochainComplex.singleFunctor (RevSimplicialSheaf G X) 0).obj
          (cartToRev A hA)).X 0, (g ≫ e0.hom) ≫ e0.inv = g := fun g =>
        (assoc g e0.hom e0.inv).trans ((congrArg (g ≫ ·) e0.hom_inv_id).trans (comp_id g))
      exact (hInv g₁).symm.trans ((congrArg (· ≫ e0.inv) h2).trans (hInv g₂))⟩
    refine ⟨?_, hMono'⟩
    refine ShortComplex.exact_of_iso (ShortComplex.isoMk
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (cartToRev A hA)).symm
      (eqToIso (cComplex_X_pos A (le_refl 0))).symm
      (eqToIso (cComplex_X_pos A (show (0 : ℤ) ≤ 1 by omega))).symm
      (by
        refine (congrArg (_ ≫ ·) hf0).trans ?_
        exact Iso.inv_hom_id_assoc
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (cartToRev A hA)) _)
      (by
        refine (congrArg (_ ≫ ·) (cComplex_d_pos A (le_refl 0) rfl)).trans ?_
        dsimp only [Iso.symm, eqToIso]; simp; rfl)) hEx
  · have hK : ((CochainComplex.singleFunctor (RevSimplicialSheaf G X) 0).obj
        (cartToRev A hA)).ExactAt p := by
      rw [HomologicalComplex.exactAt_iff]
      exact ShortComplex.exact_of_isZero_X₂ _
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (cartToRev A hA) p hp0)
    rw [quasiIsoAt_iff_exactAt (cAugChain A hA) p hK,
      HomologicalComplex.exactAt_iff' _ (p - 1) p (p + 1)
        ((ComplexShape.up ℤ).prev_eq' (show p - 1 + 1 = p by omega))
        ((ComplexShape.up ℤ).next_eq' (show p + 1 = p + 1 from rfl))]
    by_cases hpos : 0 < p
    · refine ShortComplex.exact_of_iso (ShortComplex.isoMk
        (eqToIso (cComplex_X_pos A (show 0 ≤ p - 1 by omega))).symm
        (eqToIso ((cComplex_X_pos A (show 0 ≤ p by omega)).trans
          (congrArg (fun k => (cFunc k).obj A) (show p.toNat = (p - 1).toNat + 1 by omega)))).symm
        (eqToIso ((cComplex_X_pos A (show 0 ≤ p + 1 by omega)).trans
          (congrArg (fun k => (cFunc k).obj A)
            (show (p + 1).toNat = (p - 1).toNat + 2 by omega)))).symm
        (by
          change _ ≫ ((cComplexFunctor (G := G) (X := X)).obj A).d (p - 1) p = _
          rw [cComplex_d_pos A (by omega) (by omega)]; simp; rfl)
        (by
          change _ ≫ ((cComplexFunctor (G := G) (X := X)).obj A).d p (p + 1) = _
          rw [cComplex_d_pos A (by omega) (by omega)]
          have hE : eqToHom (congrArg (fun k => (cFunc k).obj A)
              (show (p - 1).toNat + 1 = p.toNat by omega)) ≫
              (cDiff p.toNat).app A =
              (cDiff ((p - 1).toNat + 1)).app A ≫
                eqToHom (congrArg (fun k => (cFunc k).obj A)
                  (show (p - 1).toNat + 2 = p.toNat + 1 by omega)) :=
            eqToHom_cDiff_app (G := G) (X := X) (show (p - 1).toNat + 1 = p.toNat by omega) A
          dsimp only [Iso.symm, eqToIso]
          simp only [eqToHom_trans_assoc]
          exact ((reassoc_of% hE) _).trans (by simp; rfl)))
        (exact_cDiff A hA (p - 1).toNat)
    · exact ShortComplex.exact_of_isZero_X₂ _
        (IsZero.of_iso (isZero_zero _)
          (eqToIso (cComplex_X_neg A (show ¬ (0 : ℤ) ≤ p by omega))))

noncomputable def phiPlusSingleZeroIso (A : SimplicialSheaf G X) (hA : A.IsCartesian) :
    (DerivedCategory.Plus.singleFunctor (RevSimplicialSheaf G X) 0).obj (cartToRev A hA) ≅
      (phiPlus (G := G) (X := X)).obj
        ((DerivedCategory.Plus.singleFunctor (SimplicialSheaf G X) 0).obj A) := by
  have := quasiIso_cAugChain A hA
  exact genPhiPlusSingleZeroIso (cComplexFunctor (G := G) (X := X))
    totFunc_isStrictlyGE totFunc_exactAt_of_acyclic A (cartToRev A hA) (cAugChain A hA)

end DerivedEquiv

section DerivedEquiv

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Exactness of `Hom(-, Q)` on an exact short complex when `Q` is injective. -/
lemma hom_injective_exact {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
    (S : ShortComplex 𝒞) (hS : S.Exact) (Q : 𝒞) [Injective Q]
    (u : S.X₂ ⟶ Q) (hu : S.f ≫ u = 0) :
    ∃ g : S.X₃ ⟶ Q, S.g ≫ g = u := by
  have : Mono (S.fromOpcycles) := hS.mono_fromOpcycles
  let bar : S.opcycles ⟶ Q := S.descOpcycles u hu
  refine ⟨Injective.factorThru bar S.fromOpcycles, ?_⟩
  rw [← S.p_fromOpcycles, assoc, Injective.comp_factorThru, S.p_descOpcycles]

/-- Chain map `(single 0).obj U ⟶ M⟦k⟧` determined by a `k`-cocycle `g : U ⟶ M.X k`. -/
lemma shift_obj_d_eq {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
    (M : CochainComplex 𝒞 ℤ) (k i i' : ℤ) (hi : i' = i + k) (j j' : ℤ) (hj : j' = j + k) :
    (M⟦k⟧).d i j =
      k.negOnePow • ((M.shiftFunctorObjXIso k i i' hi).hom ≫ M.d i' j' ≫
        (M.shiftFunctorObjXIso k j j' hj).inv) := by
  subst hi; subst hj
  rw [CochainComplex.shiftFunctor_obj_d']
  dsimp only [CochainComplex.shiftFunctorObjXIso]
  rw [HomologicalComplex.XIsoOfEq_rfl, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, Iso.refl_inv]
  exact congrArg (k.negOnePow • ·) ((id_comp _).trans (comp_id _)).symm

noncomputable def singleToShift {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
    {U : 𝒞} {M : CochainComplex 𝒞 ℤ} (k : ℤ) (g : U ⟶ M.X k)
    (hg : g ≫ M.d k (k + 1) = 0) :
    (CochainComplex.singleFunctor 𝒞 0).obj U ⟶ M⟦k⟧ where
  f n :=
    if hn : n = 0 then
      eqToHom (by subst hn; rfl) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).hom ≫
        g ≫
        (M.shiftFunctorObjXIso k n k (by omega)).inv
    else 0
  comm' n n' hnn' := by
    change n + 1 = n' at hnn'; subst hnn'
    by_cases hn : n = 0
    · subst hn
      rw [dif_pos rfl, dif_neg (by omega), comp_zero]
      have hSh : (M.shiftFunctorObjXIso k 0 k (by omega)).inv ≫ (M⟦k⟧).d 0 1 =
          k.negOnePow • (M.d k (k + 1) ≫
            (M.shiftFunctorObjXIso k 1 (k + 1) (by omega)).inv) := by
        rw [shift_obj_d_eq M k 0 k (by omega) 1 (k + 1) (by omega),
          Linear.comp_units_smul, Iso.inv_hom_id_assoc]
      have h : g ≫ (M.shiftFunctorObjXIso k 0 k (by omega)).inv ≫ (M⟦k⟧).d 0 1 = 0 := by
        rw [hSh, Linear.comp_units_smul, ← assoc, hg, zero_comp, smul_zero]
      simp only [assoc]
      exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h)).trans (by rw [comp_zero, comp_zero])
    · rw [dif_neg hn, zero_comp]
      by_cases hn' : n + 1 = 0
      · have hd : ((CochainComplex.singleFunctor 𝒞 0).obj U).d n (n + 1) = 0 :=
          HomologicalComplex.single_obj_d (.up ℤ) 0 U n (n + 1)
        exact zero_comp.symm.trans (congrArg (· ≫ _) hd.symm)
      · rw [dif_neg hn', comp_zero]

lemma singleToShift_surj {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
    {U : 𝒞} {M : CochainComplex 𝒞 ℤ} (k : ℤ)
    (f : (CochainComplex.singleFunctor 𝒞 0).obj U ⟶ M⟦k⟧) :
    ∃ (g : U ⟶ M.X k) (hg : g ≫ M.d k (k + 1) = 0), f = singleToShift k g hg := by
  let g : U ⟶ M.X k :=
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).inv ≫ f.f 0 ≫
      (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).hom
  have hg : g ≫ M.d k (k + 1) = 0 := by
    have hc := f.comm 0 1
    have hz : f.f 1 = 0 :=
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 U 1 (by omega)).eq_of_src _ _
    rw [hz, comp_zero, shift_obj_d_eq M k 0 k (zero_add k).symm 1 (k + 1) (by omega),
      Linear.comp_units_smul] at hc
    replace hc : f.f 0 ≫ (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).hom ≫
        M.d k (k + 1) ≫ (M.shiftFunctorObjXIso k 1 (k + 1) (by omega)).inv = 0 := by
      have := congrArg (k.negOnePow⁻¹ • ·) hc
      simpa only [inv_smul_smul, smul_zero] using this
    have hc' : f.f 0 ≫ (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).hom ≫ M.d k (k + 1) = 0 := by
      have := congrArg (· ≫ (M.shiftFunctorObjXIso k 1 (k + 1) (by omega)).hom) hc
      simpa only [assoc, Iso.inv_hom_id, comp_id, zero_comp] using this
    let s0 := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).inv
    exact (assoc s0 _ _).trans ((congrArg (s0 ≫ ·) ((assoc _ _ _).trans hc')).trans comp_zero)
  refine ⟨g, hg, ?_⟩
  apply HomologicalComplex.hom_ext; intro n
  by_cases hn : n = 0
  · subst hn
    have h0 : (singleToShift k g hg).f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).hom ≫ g ≫
          (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv := by
      dsimp only [singleToShift]; rw [dif_pos rfl]; exact id_comp _
    refine (h0.trans ?_).symm
    let s0 := HomologicalComplex.singleObjXSelf (.up ℤ) 0 U
    let sh0 := M.shiftFunctorObjXIso k 0 k (zero_add k).symm
    exact (congrArg (s0.hom ≫ ·) (assoc s0.inv (f.f 0 ≫ sh0.hom) sh0.inv)).trans
      ((Iso.hom_inv_id_assoc s0 _).trans
        ((assoc (f.f 0) sh0.hom sh0.inv).trans
          ((congrArg (f.f 0 ≫ ·) sh0.hom_inv_id).trans (comp_id (f.f 0)))))
  · have hn0 : (singleToShift k g hg).f n = 0 := dif_neg hn
    rw [hn0]
    exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 U n hn).eq_of_src _ _

lemma singleToShift_zero_iff {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
    {U : 𝒞} {M : CochainComplex 𝒞 ℤ} (k : ℤ) (g : U ⟶ M.X k)
    (hg : g ≫ M.d k (k + 1) = 0) :
    (HomotopyCategory.quotient 𝒞 (.up ℤ)).map (singleToShift k g hg) = 0 ↔
      ∃ u : U ⟶ M.X (k - 1), u ≫ M.d (k - 1) k = g := by
  rw [← (HomotopyCategory.quotient 𝒞 (.up ℤ)).map_zero]
  constructor
  · intro hEq
    have H : Homotopy (singleToShift k g hg) 0 := HomotopyCategory.homotopyOfEq _ _ hEq
    have hc := H.comm 0
    rw [dNext_eq _ (show (0 : ℤ) + 1 = 1 by omega),
      prevD_eq _ (show (-1 : ℤ) + 1 = 0 by omega), HomologicalComplex.zero_f_apply, add_zero] at hc
    have hdN : ((CochainComplex.singleFunctor 𝒞 0).obj U).d 0 1 ≫ H.hom 1 0 = 0 := by
      have hd01 : ((CochainComplex.singleFunctor 𝒞 0).obj U).d 0 1 = 0 :=
        HomologicalComplex.single_obj_d (.up ℤ) 0 U 0 1
      exact (congrArg (· ≫ H.hom 1 0) hd01).trans zero_comp
    rw [hdN, zero_add] at hc
    have hs0 : (singleToShift k g hg).f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).hom ≫ g ≫
          (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv := by
      dsimp only [singleToShift]; rw [dif_pos rfl]; exact id_comp _
    rw [hs0, shift_obj_d_eq M k (-1) (k - 1) (by omega) 0 k (zero_add k).symm,
      Linear.comp_units_smul] at hc
    let u₀ : U ⟶ M.X (k - 1) :=
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).inv ≫ H.hom 0 (-1) ≫
        (M.shiftFunctorObjXIso k (-1) (k - 1) (by omega)).hom
    refine ⟨k.negOnePow • u₀, ?_⟩
    have hc' := congrArg
      (fun w => (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).inv ≫ w ≫
        (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).hom) hc
    have hL : (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).inv ≫
        ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).hom ≫ g ≫
          (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv) ≫
        (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).hom = g := by
      have h1 : (g ≫ (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv) ≫
          (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).hom = g :=
        (assoc g _ _).trans ((congrArg (g ≫ ·) (Iso.inv_hom_id _)).trans (comp_id g))
      exact (congrArg (_ ≫ ·) ((assoc _ _ _).trans (congrArg (_ ≫ ·) h1))).trans
        (Iso.inv_hom_id_assoc _ g)
    have hR : (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).inv ≫
        (k.negOnePow • (H.hom 0 (-1) ≫ (M.shiftFunctorObjXIso k (-1) (k - 1) (by omega)).hom ≫
          M.d (k - 1) k ≫ (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv)) ≫
        (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).hom =
        (k.negOnePow • u₀) ≫ M.d (k - 1) k := by
      refine (congrArg (_ ≫ ·) (Linear.units_smul_comp _ _ _)).trans
        ((Linear.comp_units_smul _ _ _).trans ?_)
      rw [Linear.units_smul_comp]
      congr 1
      have hRearr : ∀ {𝒞₀ : Type (u + 1)} [Category.{u} 𝒞₀] {X₁ X₂ X₃ X₄ X₅ X₆ : 𝒞₀}
          (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₄) (d : X₄ ⟶ X₅) (e : X₆ ≅ X₅),
          a ≫ (b ≫ c ≫ d ≫ e.inv) ≫ e.hom = (a ≫ b ≫ c) ≫ d := by
        intro 𝒞₀ _ _ _ _ _ _ _ a b c d e; simp
      exact hRearr (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).inv (H.hom 0 (-1))
        (M.shiftFunctorObjXIso k (-1) (k - 1) (by omega)).hom (M.d (k - 1) k)
        (M.shiftFunctorObjXIso k 0 k (zero_add k).symm)
    exact hR.symm.trans (hc'.symm.trans hL)
  · rintro ⟨u, rfl⟩
    apply HomotopyCategory.eq_of_homotopy
    let fH : ∀ n n' : ℤ, ((CochainComplex.singleFunctor 𝒞 0).obj U).X n ⟶ (M⟦k⟧).X n' :=
      fun n n' =>
        if hn : n = 0 ∧ n' = -1 then
          k.negOnePow • (eqToHom (by rw [hn.1]; rfl) ≫
            (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).hom ≫ u ≫
            (M.shiftFunctorObjXIso k n' (k - 1) (by omega)).inv)
        else 0
    refine
      { hom := fH
        zero := fun n n' h => dif_neg fun hn => h (show n' + 1 = n by omega)
        comm := fun n => by
          rw [dNext_eq _ (show n + 1 = n + 1 from rfl),
            prevD_eq _ (show n - 1 + 1 = n by omega), HomologicalComplex.zero_f_apply, add_zero]
          by_cases hn : n = 0
          · subst hn
            have hs0 : (singleToShift k (u ≫ M.d (k - 1) k) hg).f 0 =
                (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).hom ≫
                  (u ≫ M.d (k - 1) k) ≫
                  (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv := by
              dsimp only [singleToShift]; rw [dif_pos rfl]; exact id_comp _
            have hf1 : fH (0 + 1) 0 = 0 := dif_neg (by omega)
            have hf2 : fH 0 (0 - 1) =
                k.negOnePow • ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).hom ≫ u ≫
                  (M.shiftFunctorObjXIso k (0 - 1) (k - 1) (by omega)).inv) :=
              (dif_pos ⟨rfl, by omega⟩).trans (congrArg (k.negOnePow • ·) (id_comp _))
            rw [hs0, hf1, comp_zero]
            refine Eq.trans ?_ (zero_add _).symm
            refine Eq.trans ?_ (congrArg (· ≫ (M⟦k⟧).d (0 - 1) 0) hf2.symm)
            have hSh : (M.shiftFunctorObjXIso k (0 - 1) (k - 1) (by omega)).inv ≫
                (M⟦k⟧).d (0 - 1) 0 =
                k.negOnePow • (M.d (k - 1) k ≫
                  (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv) := by
              rw [shift_obj_d_eq M k (0 - 1) (k - 1) (by omega) 0 k (zero_add k).symm,
                Linear.comp_units_smul, Iso.inv_hom_id_assoc]
            refine Eq.trans ?_ (Linear.units_smul_comp _ _ _).symm
            have h1 : ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).hom ≫ u ≫
                (M.shiftFunctorObjXIso k (0 - 1) (k - 1) (by omega)).inv) ≫
                (M⟦k⟧).d (0 - 1) 0 =
                k.negOnePow • ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).hom ≫
                  (u ≫ M.d (k - 1) k) ≫
                  (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv) := by
              simp only [assoc, hSh, Linear.comp_units_smul]
            let t := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).hom ≫
              (u ≫ M.d (k - 1) k) ≫ (M.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv
            have hUnit : ∀ (ε : ℤˣ), t = ε • (ε • t) := fun ε => by
              rcases Int.units_eq_one_or ε with rfl | rfl
              · exact ((one_smul _ (1 • t)).trans (one_smul _ t)).symm
              · rw [smul_smul]; exact (one_smul _ t).symm
            exact (hUnit k.negOnePow).trans (congrArg (k.negOnePow • ·) h1.symm)
          · have hsn : (singleToShift k (u ≫ M.d (k - 1) k) hg).f n = 0 := dif_neg hn
            have hfn : fH n (n - 1) = 0 := dif_neg fun h => hn h.1
            rw [hsn, hfn, zero_comp, add_zero]
            by_cases hn1 : n + 1 = 0
            · have hd : ((CochainComplex.singleFunctor 𝒞 0).obj U).d n (n + 1) = 0 :=
                HomologicalComplex.single_obj_d (.up ℤ) 0 U n (n + 1)
              exact zero_comp.symm.trans (congrArg (· ≫ _) hd.symm)
            · have hfn1 : fH (n + 1) n = 0 := dif_neg fun h => hn1 h.1
              rw [hfn1, comp_zero] }

lemma singleToShift_add {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
    {U : 𝒞} {M : CochainComplex 𝒞 ℤ} (k : ℤ) (g₁ g₂ : U ⟶ M.X k)
    (h₁ : g₁ ≫ M.d k (k + 1) = 0) (h₂ : g₂ ≫ M.d k (k + 1) = 0) :
    singleToShift k (g₁ + g₂) (by rw [add_comp, h₁, h₂, add_zero]) =
      singleToShift k g₁ h₁ + singleToShift k g₂ h₂ := by
  apply HomologicalComplex.hom_ext; intro n
  rw [HomologicalComplex.add_f_apply]
  by_cases hn : n = 0
  · subst hn; dsimp only [singleToShift]; rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
    simp only [add_comp, comp_add]
  · dsimp only [singleToShift]; rw [dif_neg hn, dif_neg hn, dif_neg hn, add_zero]

lemma singleToShift_sub {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
    {U : 𝒞} {M : CochainComplex 𝒞 ℤ} (k : ℤ) (g₁ g₂ : U ⟶ M.X k)
    (h₁ : g₁ ≫ M.d k (k + 1) = 0) (h₂ : g₂ ≫ M.d k (k + 1) = 0) :
    singleToShift k (g₁ - g₂) (by rw [Preadditive.sub_comp, h₁, h₂, sub_zero]) =
      singleToShift k g₁ h₁ - singleToShift k g₂ h₂ := by
  apply HomologicalComplex.hom_ext; intro n
  rw [HomologicalComplex.sub_f_apply]
  by_cases hn : n = 0
  · subst hn; dsimp only [singleToShift]; rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub]
  · dsimp only [singleToShift]; rw [dif_neg hn, dif_neg hn, dif_neg hn, sub_zero]

/-- Precomposition as a morphism in `AddCommGrpCat.{u}` (polymorphic over `𝒞`). -/
def homPre {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Preadditive 𝒞]
    {U V : 𝒞} (α : U ⟶ V) (Q : 𝒞) :
    AddCommGrpCat.of (V ⟶ Q) ⟶ AddCommGrpCat.of (U ⟶ Q) :=
  AddCommGrpCat.ofHom
    { toFun := fun g => α ≫ g
      map_zero' := comp_zero
      map_add' := fun x y => Preadditive.comp_add U V Q α x y }

/-- Postcomposition as a morphism in `AddCommGrpCat.{u}` (polymorphic over `𝒞`). -/
def homPost {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Preadditive 𝒞]
    (U : 𝒞) {Q₁ Q₂ : 𝒞} (φ : Q₁ ⟶ Q₂) :
    AddCommGrpCat.of (U ⟶ Q₁) ⟶ AddCommGrpCat.of (U ⟶ Q₂) :=
  AddCommGrpCat.ofHom
    { toFun := fun g => g ≫ φ
      map_zero' := zero_comp
      map_add' := fun x y => Preadditive.add_comp U Q₁ Q₂ x y φ }

section GenAugTot

variable {𝒞 𝒟 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
  [Category.{u} 𝒟]

noncomputable def genAugRowX (S : ℕ → 𝒟 ⥤ 𝒞) (A : 𝒞) (A' : 𝒟) (Q : 𝒞) (p : ℤ) :
    AddCommGrpCat.{u} :=
  if 0 ≤ p then AddCommGrpCat.of ((S p.toNat).obj A' ⟶ Q)
  else if p = -1 then AddCommGrpCat.of (A ⟶ Q)
  else 0

lemma genAugRowX_pos (S : ℕ → 𝒟 ⥤ 𝒞) (A : 𝒞) (A' : 𝒟) (Q : 𝒞)
    {p : ℤ} (hp : 0 ≤ p) :
    genAugRowX S A A' Q p = AddCommGrpCat.of ((S p.toNat).obj A' ⟶ Q) :=
  if_pos hp

lemma genAugRowX_negOne (S : ℕ → 𝒟 ⥤ 𝒞) (A : 𝒞) (A' : 𝒟) (Q : 𝒞)
    {p : ℤ} (hp : p = -1) :
    genAugRowX S A A' Q p = AddCommGrpCat.of (A ⟶ Q) := by
  subst hp; dsimp only [genAugRowX]; rw [if_neg (by omega), if_pos rfl]

lemma genAugRowX_lt (S : ℕ → 𝒟 ⥤ 𝒞) (A : 𝒞) (A' : 𝒟) (Q : 𝒞)
    {p : ℤ} (hp : ¬ 0 ≤ p) (hm : p ≠ -1) :
    genAugRowX S A A' Q p = 0 := by
  dsimp only [genAugRowX]; rw [if_neg hp, if_neg hm]

lemma eqToHom_homPre_gen (S : ℕ → 𝒟 ⥤ 𝒞) (sD : ∀ p, S (p + 1) ⟶ S p) (A' : 𝒟) (Q : 𝒞)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) :
    eqToHom (congrArg (fun k => AddCommGrpCat.of ((S k).obj A' ⟶ Q)) hk) ≫
      homPre ((sD k₂).app A') Q =
    homPre ((sD k₁).app A') Q ≫
      eqToHom (congrArg (fun k => AddCommGrpCat.of ((S (k + 1)).obj A' ⟶ Q)) hk) := by
  subst hk; simp

noncomputable def genAugRow (S : ℕ → 𝒟 ⥤ 𝒞) (sD : ∀ p, S (p + 1) ⟶ S p)
    (hSD : ∀ p, sD (p + 1) ≫ sD p = 0) (A : 𝒞) (A' : 𝒟)
    (aug : (S 0).obj A' ⟶ A) (hSA : (sD 0).app A' ≫ aug = 0) (Q : 𝒞) :
    CochainComplex AddCommGrpCat.{u} ℤ where
  X := genAugRowX S A A' Q
  d p p' :=
    if hp : 0 ≤ p ∧ p + 1 = p' then
      eqToHom (genAugRowX_pos S A A' Q hp.1) ≫
        homPre ((sD p.toNat).app A') Q ≫
        eqToHom (congrArg (fun k => AddCommGrpCat.of ((S k).obj A' ⟶ Q))
          (show p.toNat + 1 = p'.toNat by omega)) ≫
        eqToHom (genAugRowX_pos S A A' Q (show 0 ≤ p' by omega)).symm
    else if hp' : p = -1 ∧ p' = 0 then
      eqToHom (genAugRowX_negOne S A A' Q hp'.1) ≫
        homPre aug Q ≫
        eqToHom (by rw [hp'.2]; exact (genAugRowX_pos S A A' Q (le_refl 0)).symm)
    else 0
  shape p p' h := by
    change ¬ p + 1 = p' at h
    rw [dif_neg (by omega), dif_neg (by omega)]
  d_comp_d' p₁ p₂ p₃ h₁₂ h₂₃ := by
    change p₁ + 1 = p₂ at h₁₂; change p₂ + 1 = p₃ at h₂₃
    subst h₁₂; subst h₂₃
    by_cases h0 : 0 ≤ p₁
    · rw [dif_pos ⟨h0, rfl⟩, dif_pos ⟨by omega, rfl⟩]
      have hZ : homPre ((sD p₁.toNat).app A') Q ≫ homPre ((sD (p₁.toNat + 1)).app A') Q = 0 := by
        ext w
        change (sD (p₁.toNat + 1)).app A' ≫ (sD p₁.toNat).app A' ≫ w = 0
        rw [← assoc, ← NatTrans.comp_app, hSD, NatTrans.app_zero, zero_comp]
      simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]
      rw [((reassoc_of% (eqToHom_homPre_gen S sD A' Q
          (show p₁.toNat + 1 = (p₁ + 1).toNat by omega))) _),
        reassoc_of% hZ, zero_comp, comp_zero]
    · by_cases hm1 : p₁ = -1
      · subst hm1
        have h0' : (-1 + 1 : ℤ) = 0 := by omega
        rw [dif_neg (by omega), dif_pos ⟨rfl, h0'⟩, dif_pos ⟨by omega, rfl⟩]
        have hZ : homPre aug Q ≫ homPre ((sD 0).app A') Q = 0 := by
          ext g; change (sD 0).app A' ≫ aug ≫ g = 0; rw [← assoc, hSA, zero_comp]
        simp only [assoc, eqToHom_trans_assoc]
        rw [((reassoc_of% (eqToHom_homPre_gen S sD A' Q
            (show 0 = (-1 + 1 : ℤ).toNat by omega))) _),
          reassoc_of% hZ, zero_comp, comp_zero]
      · rw [dif_neg (by omega), dif_neg (by omega), zero_comp]

noncomputable def genAugRowMapF (S : ℕ → 𝒟 ⥤ 𝒞) (A : 𝒞) (A' : 𝒟)
    {Q₁ Q₂ : 𝒞} (φ : Q₁ ⟶ Q₂) (p : ℤ) :
    genAugRowX S A A' Q₁ p ⟶ genAugRowX S A A' Q₂ p :=
  if hp : 0 ≤ p then
    eqToHom (genAugRowX_pos S A A' Q₁ hp) ≫
      homPost ((S p.toNat).obj A') φ ≫
      eqToHom (genAugRowX_pos S A A' Q₂ hp).symm
  else if hm : p = -1 then
    eqToHom (genAugRowX_negOne S A A' Q₁ hm) ≫
      homPost A φ ≫
      eqToHom (genAugRowX_negOne S A A' Q₂ hm).symm
  else 0

noncomputable def genAugRowFunctor (S : ℕ → 𝒟 ⥤ 𝒞) (sD : ∀ p, S (p + 1) ⟶ S p)
    (hSD : ∀ p, sD (p + 1) ≫ sD p = 0) (A : 𝒞) (A' : 𝒟)
    (aug : (S 0).obj A' ⟶ A) (hSA : (sD 0).app A' ≫ aug = 0) :
    𝒞 ⥤ CochainComplex AddCommGrpCat.{u} ℤ where
  obj Q := genAugRow S sD hSD A A' aug hSA Q
  map {Q₁ Q₂} φ :=
    { f := genAugRowMapF S A A' φ
      comm' := fun p p' hpp' => by
        change p + 1 = p' at hpp'; subst hpp'
        by_cases hp : 0 ≤ p
        · have hp' : 0 ≤ p + 1 := by omega
          dsimp only [genAugRowMapF, genAugRow]
          rw [dif_pos hp, dif_pos hp', dif_pos ⟨hp, rfl⟩, dif_pos ⟨hp, rfl⟩]
          have hStep : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
              (α : (S k₁).obj A' ⟶ (S p.toNat).obj A')
              (e₂ : AddCommGrpCat.of ((S k₂).obj A' ⟶ Q₂) ⟶ genAugRowX S A A' Q₂ (p + 1)),
              homPost ((S p.toNat).obj A') φ ≫ homPre α Q₂ ≫
                eqToHom (congrArg (fun k => AddCommGrpCat.of ((S k).obj A' ⟶ Q₂)) hk) ≫ e₂ =
              homPre α Q₁ ≫
                eqToHom (congrArg (fun k => AddCommGrpCat.of ((S k).obj A' ⟶ Q₁)) hk) ≫
                homPost ((S k₂).obj A') φ ≫ e₂ := by
            rintro k _ rfl α e₂
            simp only [eqToHom_refl, id_comp, ← assoc]
            refine congrArg (· ≫ e₂) ?_; ext u; exact (assoc α u φ).symm
          simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]
          exact congrArg (eqToHom (genAugRowX_pos S A A' Q₁ hp) ≫ ·)
            (hStep (p.toNat + 1) (p + 1).toNat (by omega) ((sD p.toNat).app A')
              (eqToHom (genAugRowX_pos S A A' Q₂ hp').symm))
        · by_cases hm : p = -1
          · subst hm
            have h0' : (-1 + 1 : ℤ) = 0 := by omega
            dsimp only [genAugRowMapF, genAugRow]
            rw [dif_neg hp, dif_pos rfl, dif_pos (show (0 : ℤ) ≤ -1 + 1 by omega),
              dif_neg (show ¬ ((0 : ℤ) ≤ -1 ∧ (-1 : ℤ) + 1 = -1 + 1) by omega),
              dif_pos (⟨rfl, h0'⟩ : (-1 : ℤ) = -1 ∧ (-1 : ℤ) + 1 = 0)]
            have hStep : ∀ (e₂ : AddCommGrpCat.of ((S 0).obj A' ⟶ Q₂) ⟶
                genAugRowX S A A' Q₂ (-1 + 1)),
                homPost A φ ≫ homPre aug Q₂ ≫ e₂ =
                  homPre aug Q₁ ≫ homPost ((S 0).obj A') φ ≫ e₂ := fun e₂ => by
              rw [← assoc, ← assoc]; refine congrArg (· ≫ e₂) ?_
              ext g; exact (assoc aug g φ).symm
            simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]
            exact congrArg (eqToHom (genAugRowX_negOne S A A' Q₁ rfl) ≫ ·)
              (hStep (eqToHom (genAugRowX_pos S A A' Q₂ (show (0 : ℤ) ≤ -1 + 1 by omega)).symm))
          · dsimp only [genAugRowMapF]; rw [dif_neg hp, dif_neg hm]
            refine zero_comp.trans ?_
            dsimp only [genAugRow]
            rw [dif_neg (by omega), dif_neg (by omega)]; exact zero_comp.symm }
  map_id Q := by
    apply HomologicalComplex.hom_ext; intro p
    change genAugRowMapF S A A' (𝟙 Q) p = 𝟙 (genAugRowX S A A' Q p)
    dsimp only [genAugRowMapF]
    by_cases hp : 0 ≤ p
    · rw [dif_pos hp]
      have hId : homPost ((S p.toNat).obj A') (𝟙 Q) = 𝟙 _ := by ext u; exact comp_id u
      rw [hId, id_comp, eqToHom_trans, eqToHom_refl]
    · by_cases hm : p = -1
      · rw [dif_neg hp, dif_pos hm]
        have hId : homPost A (𝟙 Q) = 𝟙 _ := by ext g; exact comp_id g
        rw [hId, id_comp, eqToHom_trans, eqToHom_refl]
      · rw [dif_neg hp, dif_neg hm]
        exact (IsZero.of_iso (isZero_zero _)
          (eqToIso (genAugRowX_lt S A A' Q hp hm))).eq_of_src _ _
  map_comp {Q₁ Q₂ Q₃} φ₁ φ₂ := by
    apply HomologicalComplex.hom_ext; intro p
    change genAugRowMapF S A A' (φ₁ ≫ φ₂) p =
      genAugRowMapF S A A' φ₁ p ≫ genAugRowMapF S A A' φ₂ p
    dsimp only [genAugRowMapF]
    by_cases hp : 0 ≤ p
    · rw [dif_pos hp, dif_pos hp, dif_pos hp]
      have hC : homPost ((S p.toNat).obj A') (φ₁ ≫ φ₂) =
          homPost ((S p.toNat).obj A') φ₁ ≫ homPost ((S p.toNat).obj A') φ₂ := by
        ext u; exact (assoc u φ₁ φ₂).symm
      simp [hC]
    · by_cases hm : p = -1
      · rw [dif_neg hp, dif_pos hm, dif_neg hp, dif_pos hm, dif_neg hp, dif_pos hm]
        have hC : homPost A (φ₁ ≫ φ₂) = homPost A φ₁ ≫ homPost A φ₂ := by
          ext g; exact (assoc g φ₁ φ₂).symm
        simp [hC]
      · rw [dif_neg hp, dif_neg hm, dif_neg hp, dif_neg hm, zero_comp]

instance instPreservesZeroGenAugRowFunctor (S : ℕ → 𝒟 ⥤ 𝒞) (sD : ∀ p, S (p + 1) ⟶ S p)
    (hSD : ∀ p, sD (p + 1) ≫ sD p = 0) (A : 𝒞) (A' : 𝒟)
    (aug : (S 0).obj A' ⟶ A) (hSA : (sD 0).app A' ≫ aug = 0) :
    (genAugRowFunctor S sD hSD A A' aug hSA).PreservesZeroMorphisms where
  map_zero Q₁ Q₂ := by
    apply HomologicalComplex.hom_ext; intro p
    change genAugRowMapF S A A' (0 : Q₁ ⟶ Q₂) p =
      (0 : genAugRowX S A A' Q₁ p ⟶ genAugRowX S A A' Q₂ p)
    dsimp only [genAugRowMapF]
    by_cases hp : 0 ≤ p
    · rw [dif_pos hp]
      have hZ : homPost ((S p.toNat).obj A') (0 : Q₁ ⟶ Q₂) = 0 := by
        ext u; exact (comp_zero : u ≫ (0 : Q₁ ⟶ Q₂) = 0)
      exact (congrArg (_ ≫ ·) ((congrArg (· ≫ _) hZ).trans zero_comp)).trans comp_zero
    · by_cases hm : p = -1
      · rw [dif_neg hp, dif_pos hm]
        have hZ : homPost A (0 : Q₁ ⟶ Q₂) = 0 := by
          ext g; exact (comp_zero : g ≫ (0 : Q₁ ⟶ Q₂) = 0)
        exact (congrArg (_ ≫ ·) ((congrArg (· ≫ _) hZ).trans zero_comp)).trans comp_zero
      · rw [dif_neg hp, dif_neg hm]

lemma genAugRow_exactAt (S : ℕ → 𝒟 ⥤ 𝒞) (sD : ∀ p, S (p + 1) ⟶ S p)
    (hSD : ∀ p, sD (p + 1) ≫ sD p = 0) (A : 𝒞) (A' : 𝒟)
    (aug : (S 0).obj A' ⟶ A) (hSA : (sD 0).app A' ≫ aug = 0)
    (hEpi : Epi aug) (hEx0 : (ShortComplex.mk ((sD 0).app A') aug hSA).Exact)
    (hExS : ∀ r : ℕ, (ShortComplex.mk ((sD (r + 1)).app A') ((sD r).app A')
      (by rw [← NatTrans.comp_app, hSD, NatTrans.app_zero])).Exact)
    (Q : 𝒞) [Injective Q] (p : ℤ) :
    (genAugRow S sD hSD A A' aug hSA Q).ExactAt p := by
  rw [HomologicalComplex.exactAt_iff' _ (p - 1) p (p + 1)
    ((ComplexShape.up ℤ).prev_eq' (show p - 1 + 1 = p by omega))
    ((ComplexShape.up ℤ).next_eq' (show p + 1 = p + 1 from rfl))]
  by_cases hlt : p < -1
  · exact ShortComplex.exact_of_isZero_X₂ _
      (IsZero.of_iso (isZero_zero _)
        (eqToIso (genAugRowX_lt S A A' Q (by omega) (by omega))))
  · by_cases hm1 : p = -1
    · subst hm1
      let S' : ShortComplex AddCommGrpCat.{u} :=
        ShortComplex.mk (0 : (0 : AddCommGrpCat.{u}) ⟶ AddCommGrpCat.of (A ⟶ Q))
          (homPre aug Q) (by rw [zero_comp])
      have hS' : S'.Exact := by
        rw [ShortComplex.ab_exact_iff]; intro g hg
        have hg' : aug ≫ g = aug ≫ 0 := by rw [comp_zero]; exact hg
        exact ⟨0, ((cancel_epi aug).mp hg').symm⟩
      refine ShortComplex.exact_of_iso (ShortComplex.isoMk
        (eqToIso (genAugRowX_lt S A A' Q (show ¬ (0 : ℤ) ≤ -1 - 1 by omega) (by omega))).symm
        (eqToIso (genAugRowX_negOne S A A' Q rfl)).symm
        (eqToIso (show genAugRowX S A A' Q (-1 + 1) = AddCommGrpCat.of ((S 0).obj A' ⟶ Q) from
          genAugRowX_pos S A A' Q (by omega))).symm
        ((isZero_zero _).eq_of_src _ _) ?_) hS'
      change _ ≫ (genAugRow S sD hSD A A' aug hSA Q).d (-1) (-1 + 1) = homPre aug Q ≫ _
      dsimp only [genAugRow]; rw [dif_neg (by omega), dif_pos ⟨rfl, by omega⟩]
      dsimp only [Iso.symm, eqToIso]; simp
    · by_cases hp0 : p = 0
      · subst hp0
        let S' : ShortComplex AddCommGrpCat.{u} :=
          ShortComplex.mk (homPre aug Q) (homPre ((sD 0).app A') Q)
            (by ext g; change (sD 0).app A' ≫ aug ≫ g = 0; rw [← assoc, hSA, zero_comp])
        have hS' : S'.Exact := by
          rw [ShortComplex.ab_exact_iff]; intro u hu
          exact hom_injective_exact _ hEx0 Q u hu
        refine ShortComplex.exact_of_iso (ShortComplex.isoMk
          (eqToIso (genAugRowX_negOne S A A' Q (show (0 : ℤ) - 1 = -1 by omega))).symm
          (eqToIso (genAugRowX_pos S A A' Q (le_refl 0))).symm
          (eqToIso (genAugRowX_pos S A A' Q (show (0 : ℤ) ≤ 0 + 1 by omega))).symm ?_ ?_) hS'
        · change _ ≫ (genAugRow S sD hSD A A' aug hSA Q).d (0 - 1) 0 = homPre aug Q ≫ _
          dsimp only [genAugRow]; rw [dif_neg (by omega), dif_pos ⟨by omega, rfl⟩]
          dsimp only [Iso.symm, eqToIso]; simp
        · change _ ≫ (genAugRow S sD hSD A A' aug hSA Q).d 0 (0 + 1) =
            homPre ((sD 0).app A') Q ≫ _
          dsimp only [genAugRow]; rw [dif_pos ⟨le_refl (0 : ℤ), rfl⟩]
          dsimp only [Iso.symm, eqToIso]; simp
      · set r : ℕ := (p - 1).toNat
        have hr1 : p.toNat = r + 1 := by omega
        have hr2 : (p + 1).toNat = r + 2 := by omega
        let S' : ShortComplex AddCommGrpCat.{u} :=
          ShortComplex.mk (homPre ((sD r).app A') Q) (homPre ((sD (r + 1)).app A') Q)
            (by
              ext u; change (sD (r + 1)).app A' ≫ (sD r).app A' ≫ u = 0
              rw [← assoc, ← NatTrans.comp_app, hSD, NatTrans.app_zero, zero_comp])
        have hS' : S'.Exact := by
          rw [ShortComplex.ab_exact_iff]; intro u hu
          exact hom_injective_exact _ (hExS r) Q u hu
        refine ShortComplex.exact_of_iso (ShortComplex.isoMk
          (eqToIso (genAugRowX_pos S A A' Q (show 0 ≤ p - 1 by omega))).symm
          (eqToIso ((genAugRowX_pos S A A' Q (show 0 ≤ p by omega)).trans (by rw [hr1]))).symm
          (eqToIso ((genAugRowX_pos S A A' Q (show 0 ≤ p + 1 by omega)).trans (by rw [hr2]))).symm
          ?_ ?_) hS'
        · change _ ≫ (genAugRow S sD hSD A A' aug hSA Q).d (p - 1) p =
            homPre ((sD r).app A') Q ≫ _
          dsimp only [genAugRow]; rw [dif_pos ⟨by omega, by omega⟩]
          dsimp only [Iso.symm, eqToIso]; simp; rfl
        · change _ ≫ (genAugRow S sD hSD A A' aug hSA Q).d p (p + 1) =
            homPre ((sD (r + 1)).app A') Q ≫ _
          dsimp only [genAugRow]; rw [dif_pos ⟨by omega, rfl⟩]
          dsimp only [Iso.symm, eqToIso]
          simp only [eqToHom_trans_assoc]
          exact ((reassoc_of% (eqToHom_homPre_gen S sD A' Q hr1.symm)) _).trans (by simp)

variable [Abelian 𝒟] [HasCoproducts.{0} 𝒟]

/-- Polymorphic double-complex cocycle/coboundary bijection for an adjoint pair of resolutions
`(S_•, C^•)` with `cs p : Hom_𝒟(A', C^p V) ≃+ Hom_𝒞(S_p A', V)`. -/

lemma genAug_tot_bridge0
    (S : ℕ → 𝒟 ⥤ 𝒞) (sD : ∀ p, S (p + 1) ⟶ S p) (hSD : ∀ p, sD (p + 1) ≫ sD p = 0)
    (C : ℕ → 𝒞 ⥤ 𝒟) (cD : ∀ p, C p ⟶ C (p + 1))
    (F : 𝒞 ⥤ CochainComplex 𝒟 ℤ) [F.Additive]
    (hFX : ∀ (V : 𝒞) (p : ℤ), 0 ≤ p → (F.obj V).X p = (C p.toNat).obj V)
    (hFXneg : ∀ (V : 𝒞) (p : ℤ), p < 0 → IsZero ((F.obj V).X p))
    (hFMap : ∀ {V₁ V₂ : 𝒞} (φ : V₁ ⟶ V₂) (p : ℤ) (hp : 0 ≤ p),
      eqToHom (hFX V₁ p hp).symm ≫ (F.map φ).f p =
        (C p.toNat).map φ ≫ eqToHom (hFX V₂ p hp).symm)
    (hFD : ∀ (V : 𝒞) (p : ℤ) (hp : 0 ≤ p),
      eqToHom (hFX V p hp).symm ≫ (F.obj V).d p (p + 1) =
        (cD p.toNat).app V ≫
          eqToHom ((congrArg (fun k => (C k).obj V)
            (show p.toNat + 1 = (p + 1).toNat by omega)).trans
            (hFX V (p + 1) (by omega)).symm))
    (A : 𝒞) (A' : 𝒟)
    (aug : (S 0).obj A' ⟶ A) (hSA : (sD 0).app A' ≫ aug = 0)
    (hEpi : Epi aug) (hEx0 : (ShortComplex.mk ((sD 0).app A') aug hSA).Exact)
    (hExS : ∀ r : ℕ, (ShortComplex.mk ((sD (r + 1)).app A') ((sD r).app A')
      (by rw [← NatTrans.comp_app, hSD, NatTrans.app_zero])).Exact)
    (cs : ∀ (p : ℕ) (V : 𝒞), (A' ⟶ (C p).obj V) ≃+ ((S p).obj A' ⟶ V))
    (hCS_right : ∀ (p : ℕ) {V₁ V₂ : 𝒞} (φ : A' ⟶ (C p).obj V₁) (ψ : V₁ ⟶ V₂),
      cs p V₂ (φ ≫ (C p).map ψ) = cs p V₁ φ ≫ ψ)
    (hCS_diff : ∀ (p : ℕ) (V : 𝒞) (φ : A' ⟶ (C p).obj V),
      cs (p + 1) V (φ ≫ (cD p).app V) = (sD p).app A' ≫ cs p V φ)
    (I : CochainComplex 𝒞 ℤ) [I.IsStrictlyGE 0] (hInj : ∀ q, Injective (I.X q))
    :
    let J : CochainComplex 𝒟 ℤ := (genTotFunc F).obj I
    let K : HomologicalComplex₂ 𝒟 (.up ℤ) (.up ℤ) := (genBic F).obj I
    let E : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℤ) (.up ℤ) :=
      ((genAugRowFunctor S sD hSD A A' aug hSA).mapHomologicalComplex (.up ℤ)).obj I
    ∃ (jProj : ∀ (s q p : ℤ), 0 ≤ p → q + p = s →
        (A' ⟶ J.X s) → (A' ⟶ (C p.toNat).obj (I.X q))),
      (∀ (q p : ℤ), 0 ≤ p → (E.X q).X p = AddCommGrpCat.of ((S p.toNat).obj A' ⟶ I.X q)) ∧
      (∀ (q : ℤ), (E.X q).X (-1) = AddCommGrpCat.of (A ⟶ I.X q)) ∧
      (∀ s : ℤ, (E.total (.up ℤ)).ExactAt s) ∧
      (∀ (s q p q' p' : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (hp' : 0 ≤ p') (hqp' : q' + p' = s)
        (w : A' ⟶ (C p'.toNat).obj (I.X q')),
        jProj s q p hp hqp (w ≫ eqToHom (hFX (I.X q') p' hp').symm ≫
          K.ιTotal (.up ℤ) q' p' s hqp') =
        if h : q' = q ∧ p' = p then w ≫ eqToHom (by rw [h.1, h.2]) else 0) ∧
      (∀ (s : ℤ) (v₁ v₂ : A' ⟶ J.X s),
        (∀ (q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s),
          jProj s q p hp hqp v₁ = jProj s q p hp hqp v₂) → v₁ = v₂) ∧
      (∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (v₁ v₂ : A' ⟶ J.X s),
        jProj s q p hp hqp (v₁ + v₂) = jProj s q p hp hqp v₁ + jProj s q p hp hqp v₂) ∧
      (∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s), jProj s q p hp hqp 0 = 0) ∧
      (∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (ε : ℤˣ) (u : A' ⟶ J.X s),
        jProj s q p hp hqp (ε • u) = ε • jProj s q p hp hqp u) ∧
      (∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (v : A' ⟶ J.X s),
        jProj s q p hp hqp (-v) = -jProj s q p hp hqp v) ∧
      (∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (v : A' ⟶ J.X s),
        ¬ 0 ≤ q → jProj s q p hp hqp v = 0) ∧
      (∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s + 1), 0 ≤ q →
        ∀ (v : A' ⟶ J.X s),
          cs p.toNat (I.X q) (jProj (s + 1) q p hp hqp (v ≫ J.d s (s + 1))) =
            cs p.toNat (I.X (q - 1)) (jProj s (q - 1) p hp (by omega) v) ≫ I.d (q - 1) q +
              if hp1 : 0 ≤ p - 1 then
                q.negOnePow • (eqToHom (congrArg (fun k => (S k).obj A')
                    (show p.toNat = (p - 1).toNat + 1 by omega)) ≫
                  (sD (p - 1).toNat).app A' ≫
                  cs (p - 1).toNat (I.X q) (jProj s q (p - 1) hp1 (by omega) v))
              else 0) := by
  intro J K E
  have : HasFiniteBiproducts 𝒟 := HasFiniteBiproducts.of_hasFiniteProducts
  have hKZero : ∀ q p : ℤ, (q < 0 ∨ p < 0) → IsZero ((K.X q).X p) := fun q p h => by
    rcases h with hq | hp
    · exact ((HomologicalComplex.eval 𝒟 (.up ℤ) p).map_isZero
        (F.map_isZero (I.isZero_of_isStrictlyGE 0 q hq)))
    · exact hFXneg (I.X q) p hp
  have hEZero : ∀ q p : ℤ, (q < 0 ∨ p < -1) → IsZero ((E.X q).X p) := fun q p h => by
    rcases h with hq | hp
    · have hIq : IsZero (I.X q) := I.isZero_of_isStrictlyGE 0 q hq
      change IsZero (genAugRowX S A A' (I.X q) p)
      dsimp only [genAugRowX]; split_ifs
      · rw [IsZero.iff_id_eq_zero]; ext u; exact hIq.eq_of_tgt _ _
      · rw [IsZero.iff_id_eq_zero]; ext g; exact hIq.eq_of_tgt _ _
      · exact isZero_zero _
    · exact IsZero.of_iso (isZero_zero _)
        (eqToIso (genAugRowX_lt S A A' (I.X q) (by omega) (by omega)))
  have hEEx : ∀ s : ℤ, (E.total (.up ℤ)).ExactAt s := fun s =>
    total_exactAt_of_row_exact E 0 (-1) hEZero
      (fun q p => by
        have := hInj q
        exact genAugRow_exactAt S sD hSD A A' aug hSA hEpi hEx0 hExS (I.X q) p) s
  have hEX_pos : ∀ (q p : ℤ), 0 ≤ p →
      (E.X q).X p = AddCommGrpCat.of ((S p.toNat).obj A' ⟶ I.X q) :=
    fun q _ hp => genAugRowX_pos S A A' (I.X q) hp
  have hEX_neg : ∀ q : ℤ, (E.X q).X (-1) = AddCommGrpCat.of (A ⟶ I.X q) :=
    fun q => genAugRowX_negOne S A A' (I.X q) rfl
  let jBip (s : ℤ) := totalBiprodIso K 0 0 hKZero s
  let jProj (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (v : A' ⟶ J.X s) :
      A' ⟶ (C p.toNat).obj (I.X q) :=
    if hq : 0 ≤ q then
      v ≫ (jBip s).hom ≫
        biproduct.π
          (fun r : Fin (s + 1 - 0 - 0).toNat => (K.X (0 + r)).X (s - (0 + r)))
          ⟨q.toNat, by omega⟩ ≫
        eqToHom ((show (K.X (0 + ↑q.toNat)).X (s - (0 + ↑q.toNat)) = (K.X q).X p by
            rw [show (0 : ℤ) + ↑q.toNat = q by omega, show s - q = p by omega]).trans
          (hFX (I.X q) p hp))
    else 0
  have jProj_ι : ∀ (s q p q' p' : ℤ) (hp : 0 ≤ p) (hqp : q + p = s)
      (hp' : 0 ≤ p') (hqp' : q' + p' = s) (w : A' ⟶ (C p'.toNat).obj (I.X q')),
      jProj s q p hp hqp
        (w ≫ eqToHom (hFX (I.X q') p' hp').symm ≫ K.ιTotal (.up ℤ) q' p' s hqp') =
        if h : q' = q ∧ p' = p then
          w ≫ eqToHom (by rw [h.1, h.2])
        else 0 := by
    intro s q p q' p' hp hqp hp' hqp' w
    dsimp only [jProj]
    by_cases hq : 0 ≤ q
    · rw [dif_pos hq]
      have hTD : K.ιTotal (.up ℤ) q' p' s hqp' ≫ (jBip s).hom =
          if hq₁ : (0 : ℤ) ≤ q' ∧ (0 : ℤ) ≤ p' then
            eqToHom (eqToHom_XX_eq K (show q' = (0 : ℤ) + ((q' - 0).toNat : ℤ) by omega)
              (show p' = s - ((0 : ℤ) + ((q' - 0).toNat : ℤ)) by omega)) ≫
            biproduct.ι
              (fun r : Fin (s + 1 - 0 - 0).toNat => (K.X (0 + r)).X (s - (0 + r)))
              ⟨(q' - 0).toNat, by omega⟩
          else 0 := by
        dsimp only [jBip, totalBiprodIso]; exact HomologicalComplex₂.ι_totalDesc K _ q' p' hqp'
      have hStep : (w ≫ eqToHom (hFX (I.X q') p' hp').symm ≫
            K.ιTotal (.up ℤ) q' p' s hqp') ≫ (jBip s).hom ≫
            biproduct.π (fun r : Fin (s + 1 - 0 - 0).toNat => (K.X (0 + r)).X (s - (0 + r)))
              ⟨q.toNat, by omega⟩ ≫
            eqToHom ((eqToHom_XX_eq K (by dsimp; omega) (by dsimp; omega)).trans
              (hFX (I.X q) p hp)) =
          w ≫ eqToHom (hFX (I.X q') p' hp').symm ≫
            (K.ιTotal (.up ℤ) q' p' s hqp' ≫ (jBip s).hom) ≫
            biproduct.π (fun r : Fin (s + 1 - 0 - 0).toNat => (K.X (0 + r)).X (s - (0 + r)))
              ⟨q.toNat, by omega⟩ ≫
            eqToHom ((eqToHom_XX_eq K (by dsimp; omega) (by dsimp; omega)).trans
              (hFX (I.X q) p hp)) := by
        exact (assoc w _ _).trans (congrArg (w ≫ ·)
          ((assoc _ _ _).trans (congrArg (_ ≫ ·) (assoc _ _ _).symm)))
      refine (hStep.trans (congrArg (fun z =>
        w ≫ eqToHom (hFX (I.X q') p' hp').symm ≫ z ≫
          biproduct.π (fun r : Fin (s + 1 - 0 - 0).toNat => (K.X (0 + r)).X (s - (0 + r)))
            ⟨q.toNat, by omega⟩ ≫
          eqToHom ((eqToHom_XX_eq K (by dsimp; omega) (by dsimp; omega)).trans
            (hFX (I.X q) p hp))) hTD)).trans ?_
      clear hStep hTD
      by_cases hq' : 0 ≤ q'
      · rw [dif_pos ⟨hq', hp'⟩]
        by_cases heq : q' = q
        · subst heq
          have hpeq : p' = p := by omega
          subst hpeq
          rw [dif_pos ⟨rfl, rfl⟩, eqToHom_refl, comp_id]
          have hr : (⟨(q' - 0).toNat, (by omega)⟩ : Fin (s + 1 - 0 - 0).toNat) =
              ⟨q'.toNat, by omega⟩ := Fin.ext (by dsimp; omega)
          let fK : Fin (s + 1 - 0 - 0).toNat → 𝒟 :=
            fun r => (K.X (0 + r)).X (s - (0 + r))
          have hBipSelf : ∀ (r₁ r₂ : Fin (s + 1 - 0 - 0).toNat) (hr' : r₁ = r₂)
              (e₂ : (K.X q').X p' = fK r₁) (e₃ : fK r₂ = (C p'.toNat).obj (I.X q')),
              w ≫ eqToHom (hFX (I.X q') p' hp').symm ≫
                (eqToHom e₂ ≫ biproduct.ι fK r₁) ≫ biproduct.π fK r₂ ≫ eqToHom e₃ = w := by
            rintro r₁ _ rfl e₂ e₃
            have h1 : (eqToHom e₂ ≫ biproduct.ι fK r₁) ≫ biproduct.π fK r₁ ≫ eqToHom e₃ =
                eqToHom e₂ ≫ eqToHom e₃ := by
              rw [assoc, ← assoc (biproduct.ι fK r₁), biproduct.ι_π_self, id_comp]
            exact (congrArg (w ≫ ·) ((congrArg (_ ≫ ·) h1).trans
              ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) (eqToHom_trans _ _)).trans
                ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))))).trans (comp_id w)
          exact hBipSelf ⟨(q' - 0).toNat, by omega⟩ ⟨q'.toNat, by omega⟩ hr _ _
        · rw [dif_neg fun h => heq h.1]
          have hr : (⟨(q' - 0).toNat, (by omega)⟩ : Fin (s + 1 - 0 - 0).toNat) ≠
              ⟨q.toNat, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          let fK : Fin (s + 1 - 0 - 0).toNat → 𝒟 :=
            fun r => (K.X (0 + r)).X (s - (0 + r))
          let r₁ : Fin (s + 1 - 0 - 0).toNat := ⟨(q' - 0).toNat, by omega⟩
          let r₂ : Fin (s + 1 - 0 - 0).toNat := ⟨q.toNat, by omega⟩
          have h1 : ∀ (e₂ : (K.X q').X p' = fK r₁) (e₃ : fK r₂ = (C p.toNat).obj (I.X q)),
              (eqToHom e₂ ≫ biproduct.ι fK r₁) ≫ biproduct.π fK r₂ ≫ eqToHom e₃ = 0 := by
            intro e₂ e₃
            rw [assoc, ← assoc (biproduct.ι fK r₁), biproduct.ι_π_ne fK hr, zero_comp, comp_zero]
          exact (congrArg (w ≫ ·) ((congrArg (_ ≫ ·) (h1 _ _)).trans comp_zero)).trans comp_zero
      · rw [dif_neg fun h => hq' h.1, dif_neg (by omega)]
        exact (congrArg (w ≫ ·) (congrArg (_ ≫ ·) zero_comp)).trans
          ((congrArg (w ≫ ·) comp_zero).trans comp_zero)
    · rw [dif_neg hq]
      by_cases h' : q' = q ∧ p' = p
      · rw [dif_pos h']
        have hZ : IsZero ((C p'.toNat).obj (I.X q')) := by
          rw [← hFX (I.X q') p' hp']; exact hKZero q' p' (Or.inl (by omega))
        exact ((congrArg (· ≫ _) (hZ.eq_of_tgt w 0)).trans zero_comp).symm
      · rw [dif_neg h']
  have j_ext : ∀ (s : ℤ) (v₁ v₂ : A' ⟶ J.X s),
      (∀ (q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s),
        jProj s q p hp hqp v₁ = jProj s q p hp hqp v₂) → v₁ = v₂ := by
    intro s v₁ v₂ h
    refine (cancel_mono (jBip s).hom).mp (biproduct.hom_ext _ _ fun r => ?_)
    have hq : 0 ≤ (r : ℤ) := by omega
    have hp : 0 ≤ s - (r : ℤ) := by omega
    have hr := h (r : ℤ) (s - (r : ℤ)) hp (by omega)
    dsimp only [jProj] at hr
    rw [dif_pos hq] at hr
    have hfin : (⟨(r : ℤ).toNat, (by omega)⟩ : Fin (s + 1 - 0 - 0).toNat) = r :=
      Fin.ext (by dsimp)
    have hCancel : ∀ (r₁ : Fin (s + 1 - 0 - 0).toNat) (hr₁ : r₁ = r)
        (e : (K.X (0 + ↑r₁)).X (s - (0 + ↑r₁)) = (C (s - (r : ℤ)).toNat).obj (I.X (r : ℤ))),
        v₁ ≫ (jBip s).hom ≫ biproduct.π _ r₁ ≫ eqToHom e =
          v₂ ≫ (jBip s).hom ≫ biproduct.π _ r₁ ≫ eqToHom e →
        (v₁ ≫ (jBip s).hom) ≫ biproduct.π _ r = (v₂ ≫ (jBip s).hom) ≫ biproduct.π _ r := by
      rintro _ rfl e hEq
      refine (cancel_mono (eqToHom e)).mp ?_
      exact ((assoc _ _ _).trans (assoc v₁ _ _)).trans
        (hEq.trans ((assoc _ _ _).trans (assoc v₂ _ _)).symm)
    exact hCancel _ hfin _ hr
  have jProj_add : ∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (v₁ v₂ : A' ⟶ J.X s),
      jProj s q p hp hqp (v₁ + v₂) = jProj s q p hp hqp v₁ + jProj s q p hp hqp v₂ := by
    intro s q p hp hqp v₁ v₂; dsimp only [jProj]; split_ifs <;> simp [add_comp]
  have jProj_zero : ∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s),
      jProj s q p hp hqp 0 = 0 := by
    intro s q p hp hqp; dsimp only [jProj]; split_ifs <;> simp
  have jProj_sum : ∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) {n : ℕ}
      (G : Fin n → (A' ⟶ J.X s)),
      jProj s q p hp hqp (∑ i, G i) = ∑ i, jProj s q p hp hqp (G i) := by
    intro s q p hp hqp n G; induction n with
    | zero => exact jProj_zero s q p hp hqp
    | succ n ih => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, jProj_add s q p hp hqp, ih]
  have jProj_smul : ∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (ε : ℤˣ) (u : A' ⟶ J.X s),
      jProj s q p hp hqp (ε • u) = ε • jProj s q p hp hqp u := by
    intro s q p hp hqp ε u; dsimp only [jProj]; split_ifs <;> simp [Linear.units_smul_comp]
  have v_decomp : ∀ (s : ℤ) (v : A' ⟶ J.X s),
      v = ∑ r : Fin (s + 1 - 0 - 0).toNat,
        jProj s (r : ℤ) (s - (r : ℤ)) (by omega) (by omega) v ≫
          eqToHom (hFX (I.X (r : ℤ)) (s - (r : ℤ)) (by omega)).symm ≫
          K.ιTotal (.up ℤ) (r : ℤ) (s - (r : ℤ)) s (by change (r : ℤ) + (s - ↑r) = s; omega) := by
    intro s v; apply j_ext; intro q p hp hqp
    symm; refine (jProj_sum s q p hp hqp _).trans ?_
    by_cases hq : 0 ≤ q
    · let r₀ : Fin (s + 1 - 0 - 0).toNat := ⟨q.toNat, by omega⟩
      rw [Finset.sum_eq_single r₀]
      · refine (jProj_ι s q p (r₀ : ℤ) (s - (r₀ : ℤ)) hp hqp (by omega) (by omega) _).trans ?_
        rw [dif_pos ⟨by dsimp [r₀]; omega, by dsimp [r₀]; omega⟩]
        have hEq : ∀ (q₁ p₁ : ℤ) (hq₁ : q₁ = q) (hp₁ : p₁ = p) (hp₁' : 0 ≤ p₁) (h₁ : q₁ + p₁ = s),
            jProj s q₁ p₁ hp₁' h₁ v ≫ eqToHom (by rw [hq₁, hp₁]) = jProj s q p hp hqp v := by
          rintro _ _ rfl rfl _ _; simp
        exact hEq (r₀ : ℤ) (s - (r₀ : ℤ)) (by dsimp [r₀]; omega) (by dsimp [r₀]; omega)
          (by omega) (by omega)
      · intro r _ hr
        refine (jProj_ι s q p (r : ℤ) (s - (r : ℤ)) hp hqp (by omega) (by omega) _).trans ?_
        rw [dif_neg]; rintro ⟨h1, _⟩; exact hr (Fin.ext (by dsimp [r₀]; omega))
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · refine (Finset.sum_eq_zero fun r _ => dif_neg hq).trans ?_
      dsimp only [jProj]; rw [dif_neg hq]
  have jProj_d_gen : ∀ (jP : ∀ (s q p : ℤ), 0 ≤ p → q + p = s →
        (A' ⟶ J.X s) → (A' ⟶ (C p.toNat).obj (I.X q)))
      (jP_ι : ∀ (s q p q' p' : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (hp' : 0 ≤ p')
        (hqp' : q' + p' = s) (w : A' ⟶ (C p'.toNat).obj (I.X q')),
        jP s q p hp hqp (w ≫ eqToHom (hFX (I.X q') p' hp').symm ≫
          K.ιTotal (.up ℤ) q' p' s hqp') =
        if h : q' = q ∧ p' = p then w ≫ eqToHom (by rw [h.1, h.2]) else 0)
      (jP_add : ∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (v₁ v₂ : A' ⟶ J.X s),
        jP s q p hp hqp (v₁ + v₂) = jP s q p hp hqp v₁ + jP s q p hp hqp v₂)
      (jP_zero : ∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s), jP s q p hp hqp 0 = 0)
      (jP_smul : ∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (ε : ℤˣ) (u : A' ⟶ J.X s),
        jP s q p hp hqp (ε • u) = ε • jP s q p hp hqp u)
      (jP_neg0 : ∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (u : A' ⟶ J.X s),
        ¬ 0 ≤ q → jP s q p hp hqp u = 0)
      (v_dec : ∀ (s : ℤ) (v : A' ⟶ J.X s),
        v = ∑ r : Fin (s + 1 - 0 - 0).toNat,
          jP s (r : ℤ) (s - (r : ℤ)) (by omega) (by omega) v ≫
            eqToHom (hFX (I.X (r : ℤ)) (s - (r : ℤ)) (by omega)).symm ≫
            K.ιTotal (.up ℤ) (r : ℤ) (s - (r : ℤ)) s
              (by change (r : ℤ) + (s - ↑r) = s; omega))
      (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s + 1), 0 ≤ q →
      ∀ (v : A' ⟶ J.X s),
        cs p.toNat (I.X q) (jP (s + 1) q p hp hqp (v ≫ J.d s (s + 1))) =
          cs p.toNat (I.X (q - 1)) (jP s (q - 1) p hp (by omega) v) ≫ I.d (q - 1) q +
            if hp1 : 0 ≤ p - 1 then
              q.negOnePow • (eqToHom (congrArg (fun k => (S k).obj A')
                  (show p.toNat = (p - 1).toNat + 1 by omega)) ≫
                (sD (p - 1).toNat).app A' ≫
                cs (p - 1).toNat (I.X q) (jP s q (p - 1) hp1 (by omega) v))
            else 0 := by
    intro jP jP_ι jP_add jP_zero jP_smul jP_neg0 v_dec s q p hp hqp hq v
    have hvd := v_dec s v
    rw [show v ≫ J.d s (s + 1) = _ ≫ J.d s (s + 1) from congrArg (· ≫ J.d s (s + 1)) hvd]
    have hSum : ∀ {n : ℕ} (G : Fin n → (A' ⟶ J.X s)),
        cs p.toNat (I.X q) (jP (s + 1) q p hp hqp ((∑ i, G i) ≫ J.d s (s + 1))) =
        ∑ i, cs p.toNat (I.X q) (jP (s + 1) q p hp hqp (G i ≫ J.d s (s + 1))) := by
      intro n G; induction n with
      | zero =>
          rw [Fin.sum_univ_zero, Fin.sum_univ_zero, zero_comp,
            jP_zero (s + 1) q p hp hqp, map_zero]
      | succ n ih =>
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_comp,
            jP_add (s + 1) q p hp hqp, map_add, ih]
    refine (hSum _).trans ?_
    have hTerm : ∀ r : Fin (s + 1 - 0 - 0).toNat,
        cs p.toNat (I.X q) (jP (s + 1) q p hp hqp
          ((jP s (r : ℤ) (s - (r : ℤ)) (by omega) (by omega) v ≫
            eqToHom (hFX (I.X (r : ℤ)) (s - (r : ℤ)) (by omega)).symm ≫
            K.ιTotal (.up ℤ) (r : ℤ) (s - (r : ℤ)) s (by change (r : ℤ) + (s - ↑r) = s; omega)) ≫
            J.d s (s + 1))) =
        (if (r : ℤ) = q - 1 then
          cs p.toNat (I.X (q - 1)) (jP s (q - 1) p hp (by omega) v) ≫ I.d (q - 1) q
         else 0) +
        (if (r : ℤ) = q then
          if hp1 : 0 ≤ p - 1 then
            q.negOnePow • (eqToHom (congrArg (fun k => (S k).obj A')
                (show p.toNat = (p - 1).toNat + 1 by omega)) ≫
              (sD (p - 1).toNat).app A' ≫
              cs (p - 1).toNat (I.X q) (jP s q (p - 1) hp1 (by omega) v))
          else 0
         else 0) := fun r => by
      set w := jP s (r : ℤ) (s - (r : ℤ)) (by omega) (by omega) v
      have hJD : K.ιTotal (.up ℤ) (r : ℤ) (s - ↑r) s (by change (r : ℤ) + (s - ↑r) = s; omega) ≫
          (K.total (.up ℤ)).d s (s + 1) =
          (K.d (r : ℤ) (↑r + 1)).f (s - ↑r) ≫
            K.ιTotal (.up ℤ) (↑r + 1) (s - ↑r) (s + 1)
              (by change (r : ℤ) + 1 + (s - ↑r) = s + 1; omega) +
          (r : ℤ).negOnePow • ((K.X (r : ℤ)).d (s - ↑r) (s - ↑r + 1) ≫
            K.ιTotal (.up ℤ) (r : ℤ) (s - ↑r + 1) (s + 1)
              (by change (r : ℤ) + (s - ↑r + 1) = s + 1; omega)) := by
        rw [HomologicalComplex₂.total_d, comp_add, HomologicalComplex₂.ι_D₁,
          HomologicalComplex₂.ι_D₂,
          K.d₁_eq (.up ℤ) (show (r : ℤ) + 1 = ↑r + 1 from rfl) (s - ↑r) (s + 1)
            (by change (r : ℤ) + 1 + (s - ↑r) = s + 1; omega),
          K.d₂_eq (.up ℤ) (r : ℤ) (show s - (r : ℤ) + 1 = s - ↑r + 1 from rfl) (s + 1)
            (by change (r : ℤ) + (s - ↑r + 1) = s + 1; omega)]
        exact congrArg₂ (· + ·) (one_smul _ _) rfl
      have hWAss : (w ≫ eqToHom (hFX (I.X (r : ℤ)) (s - ↑r) (by omega)).symm ≫
            K.ιTotal (.up ℤ) (r : ℤ) (s - ↑r) s (by change (r : ℤ) + (s - ↑r) = s; omega)) ≫
            J.d s (s + 1) =
          w ≫ eqToHom (hFX (I.X (r : ℤ)) (s - ↑r) (by omega)).symm ≫
            (K.ιTotal (.up ℤ) (r : ℤ) (s - ↑r) s (by change (r : ℤ) + (s - ↑r) = s; omega) ≫
              J.d s (s + 1)) := by
        exact (assoc w _ _).trans (congrArg (w ≫ ·) (assoc _ _ _))
      let eFX := eqToHom (hFX (I.X (r : ℤ)) (s - ↑r) (by omega)).symm
      let d₁t : (K.X (r : ℤ)).X (s - ↑r) ⟶ J.X (s + 1) :=
        (K.d (r : ℤ) (↑r + 1)).f (s - ↑r) ≫
          K.ιTotal (.up ℤ) (↑r + 1) (s - ↑r) (s + 1)
            (by change (r : ℤ) + 1 + (s - ↑r) = s + 1; omega)
      let d₂t : (K.X (r : ℤ)).X (s - ↑r) ⟶ J.X (s + 1) :=
        (r : ℤ).negOnePow • ((K.X (r : ℤ)).d (s - ↑r) (s - ↑r + 1) ≫
          K.ιTotal (.up ℤ) (r : ℤ) (s - ↑r + 1) (s + 1)
            (by change (r : ℤ) + (s - ↑r + 1) = s + 1; omega))
      have hExpand : (w ≫ eFX ≫
            K.ιTotal (.up ℤ) (r : ℤ) (s - ↑r) s (by change (r : ℤ) + (s - ↑r) = s; omega)) ≫
            J.d s (s + 1) = w ≫ eFX ≫ d₁t + w ≫ eFX ≫ d₂t :=
        (hWAss.trans (congrArg (fun z => w ≫ eFX ≫ z) hJD)).trans
          ((congrArg (w ≫ ·) (Preadditive.comp_add _ _ _ eFX d₁t d₂t)).trans
            (Preadditive.comp_add _ _ _ w (eFX ≫ d₁t) (eFX ≫ d₂t)))
      refine (congrArg (fun u => cs p.toNat (I.X q) (jP (s + 1) q p hp hqp u)) hExpand).trans ?_
      rw [jP_add (s + 1) q p hp hqp, map_add]
      congr 1
      · have hEq1 : w ≫ eFX ≫ d₁t =
            (w ≫ (C (s - ↑r).toNat).map (I.d (r : ℤ) (↑r + 1))) ≫
              eqToHom (hFX (I.X (↑r + 1)) (s - ↑r) (by omega)).symm ≫
              K.ιTotal (.up ℤ) (↑r + 1) (s - ↑r) (s + 1)
                (by change (r : ℤ) + 1 + (s - ↑r) = s + 1; omega) :=
          (congrArg (w ≫ ·) ((assoc eFX _ _).symm.trans
            ((congrArg (· ≫ _) (hFMap (I.d (r : ℤ) (↑r + 1)) (s - ↑r) (by omega))).trans
              (assoc _ _ _)))).trans (assoc w _ _).symm
        refine (congrArg (cs p.toNat (I.X q)) ((congrArg (jP (s + 1) q p hp hqp) hEq1).trans
          (jP_ι (s + 1) q p ((r : ℤ) + 1) (s - (r : ℤ)) hp hqp (by omega) (by omega) _))).trans
          ?_
        by_cases hrq : (r : ℤ) = q - 1
        · rw [if_pos hrq, dif_pos ⟨by omega, by omega⟩]
          have hC : ∀ (qr q₁ p₁ : ℤ) (hq₁ : q₁ = q) (hp₁ : p₁ = p) (hqm : qr = q - 1)
              (hp' : 0 ≤ p₁) (h₁ : qr + p₁ = s)
              (e₀ : (C p₁.toNat).obj (I.X q₁) = (C p.toNat).obj (I.X q)),
              cs p.toNat (I.X q)
                ((jP s qr p₁ hp' h₁ v ≫ (C p₁.toNat).map (I.d qr q₁)) ≫ eqToHom e₀) =
              cs p.toNat (I.X (q - 1)) (jP s (q - 1) p hp (by omega) v) ≫ I.d (q - 1) q := by
            intro qr q₁ p₁ hq₁ hp₁ hqm hp' h₁ e₀; cases hq₁; cases hp₁; subst hqm
            exact (congrArg (cs p.toNat (I.X q))
              ((congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans (comp_id _))).trans (hCS_right _ _ _)
          dsimp only [w]
          exact hC (r : ℤ) (↑r + 1) (s - ↑r) (by omega) (by omega) hrq (by omega) (by omega) _
        · rw [if_neg hrq, dif_neg (by omega), map_zero]
      · have hEq2 : w ≫ eFX ≫ d₂t = (r : ℤ).negOnePow •
            ((w ≫ (cD (s - ↑r).toNat).app (I.X (r : ℤ)) ≫
                eqToHom (congrArg (fun k => (C k).obj (I.X (r : ℤ)))
                  (show (s - (r : ℤ)).toNat + 1 = (s - (r : ℤ) + 1).toNat by omega))) ≫
              eqToHom (hFX (I.X (r : ℤ)) (s - ↑r + 1) (by omega)).symm ≫
              K.ιTotal (.up ℤ) (r : ℤ) (s - ↑r + 1) (s + 1)
                (by change (r : ℤ) + (s - ↑r + 1) = s + 1; omega)) := by
          have hStep1 : eFX ≫ (F.obj (I.X (r : ℤ))).d (s - ↑r) (s - ↑r + 1) =
              ((cD (s - ↑r).toNat).app (I.X (r : ℤ)) ≫
                eqToHom (congrArg (fun k => (C k).obj (I.X (r : ℤ)))
                  (show (s - (r : ℤ)).toNat + 1 = (s - (r : ℤ) + 1).toNat by omega))) ≫
              eqToHom (hFX (I.X (r : ℤ)) (s - ↑r + 1) (by omega)).symm := by
            refine (hFD (I.X (r : ℤ)) (s - ↑r) (by omega)).trans ?_
            simp only [assoc, eqToHom_trans]
          refine ((congrArg (w ≫ ·) (Linear.comp_units_smul _ _ _)).trans
            (Linear.comp_units_smul _ _ _)).trans (congrArg ((r : ℤ).negOnePow • ·) ?_)
          exact (congrArg (w ≫ ·) ((assoc eFX _ _).symm.trans
            ((congrArg (· ≫ _) hStep1).trans (assoc _ _ _)))).trans (assoc w _ _).symm
        refine (congrArg (cs p.toNat (I.X q)) ((congrArg (jP (s + 1) q p hp hqp) hEq2).trans
          ((jP_smul (s + 1) q p hp hqp _ _).trans (congrArg ((r : ℤ).negOnePow • ·)
            (jP_ι (s + 1) q p (r : ℤ) (s - (r : ℤ) + 1) hp hqp
              (by omega) (by omega) _))))).trans ?_
        rw [Units.smul_def, map_zsmul]
        by_cases hrq : (r : ℤ) = q
        · have hp1 : 0 ≤ p - 1 := by omega
          rw [if_pos hrq, dif_pos hp1, dif_pos ⟨hrq, by omega⟩, ← Units.smul_def]
          subst hrq; congr 1
          have hCS : ∀ (p₂ : ℕ) (hp₂ : (s - (r : ℤ)).toNat + 1 = p₂)
              (φ : A' ⟶ (C (s - (r : ℤ)).toNat).obj (I.X (r : ℤ))),
              cs p₂ (I.X (r : ℤ))
                ((φ ≫ (cD (s - (r : ℤ)).toNat).app (I.X (r : ℤ))) ≫
                  eqToHom (congrArg (fun k => (C k).obj (I.X (r : ℤ))) hp₂)) =
              eqToHom (congrArg (fun k => (S k).obj A') hp₂.symm) ≫
                (sD (s - (r : ℤ)).toNat).app A' ≫ cs (s - (r : ℤ)).toNat (I.X (r : ℤ)) φ := by
            rintro _ rfl φ; rw [eqToHom_refl, comp_id, eqToHom_refl, id_comp, hCS_diff]
          have hEqW := hCS p.toNat (by omega) w
          have hFin : eqToHom (congrArg (fun k => (S k).obj A')
                (show p.toNat = (s - (r : ℤ)).toNat + 1 by omega)) ≫
              (sD (s - (r : ℤ)).toNat).app A' ≫
              cs (s - (r : ℤ)).toNat (I.X (r : ℤ)) w =
              eqToHom (congrArg (fun k => (S k).obj A')
                (show p.toNat = (p - 1).toNat + 1 by omega)) ≫
              (sD (p - 1).toNat).app A' ≫
                cs (p - 1).toNat (I.X (r : ℤ)) (jP s (r : ℤ) (p - 1) hp1 (by omega) v) := by
            dsimp only [w]
            have hGen : ∀ (p₁ p₂ : ℤ) (hp₁₂ : p₁ = p₂) (h₁ : 0 ≤ p₁) (h₂ : 0 ≤ p₂)
                (hq₁ : (r : ℤ) + p₁ = s) (hq₂ : (r : ℤ) + p₂ = s)
                (e₁ : p.toNat = p₁.toNat + 1) (e₂ : p.toNat = p₂.toNat + 1),
                eqToHom (congrArg (fun k => (S k).obj A') e₁) ≫
                  (sD p₁.toNat).app A' ≫ cs p₁.toNat (I.X (r : ℤ)) (jP s (r : ℤ) p₁ h₁ hq₁ v) =
                eqToHom (congrArg (fun k => (S k).obj A') e₂) ≫
                  (sD p₂.toNat).app A' ≫ cs p₂.toNat (I.X (r : ℤ)) (jP s (r : ℤ) p₂ h₂ hq₂ v) := by
              rintro p₁ _ rfl _ _ _ _ _ _; rfl
            exact hGen (s - (r : ℤ)) (p - 1) (by omega) (by omega) hp1 (by omega) (by omega) (by
              omega) (by omega)
          refine Eq.trans ?_ (hEqW.trans hFin)
          simp only [assoc, eqToHom_trans]
        · rw [if_neg hrq, dif_neg fun h => hrq h.1, map_zero, smul_zero]
    refine ((Finset.sum_congr rfl fun r _ => hTerm r).trans Finset.sum_add_distrib).trans ?_
    congr 1
    · by_cases hq1 : 0 ≤ q - 1
      · rw [Finset.sum_eq_single ⟨(q - 1).toNat, by omega⟩]
        · rw [if_pos (by dsimp; omega)]
        · intro r _ hr; rw [if_neg]; intro h; exact hr (Fin.ext (by dsimp; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero fun r _ => if_neg (by omega)]
        rw [jP_neg0 s (q - 1) p hp (by omega) v hq1, map_zero, zero_comp]
    · by_cases hp1 : 0 ≤ p - 1
      · rw [Finset.sum_eq_single ⟨q.toNat, by omega⟩]
        · rw [if_pos (by dsimp; omega)]
        · intro r _ hr; rw [if_neg]; intro h; exact hr (Fin.ext (by dsimp; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hp1]; exact Finset.sum_eq_zero fun r _ => by split_ifs <;> rfl
  have jProj_d := jProj_d_gen jProj jProj_ι jProj_add jProj_zero jProj_smul (fun _ _ _ _ _ _ h =>
    dif_neg h) v_decomp
  have jProj_neg : ∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (v : A' ⟶ J.X s),
      jProj s q p hp hqp (-v) = -jProj s q p hp hqp v := by
    intro s q p hp hqp v; dsimp only [jProj]; split_ifs <;> simp
  have jProj_of_neg : ∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (v : A' ⟶ J.X s),
      ¬ 0 ≤ q → jProj s q p hp hqp v = 0 := fun s q p hp hqp v hq => dif_neg hq
  exact ⟨jProj, hEX_pos, hEX_neg, hEEx, jProj_ι, j_ext, jProj_add, jProj_zero, jProj_smul,
    jProj_neg, jProj_of_neg, jProj_d⟩

lemma genAug_tot_bridge
    (S : ℕ → 𝒟 ⥤ 𝒞) (sD : ∀ p, S (p + 1) ⟶ S p) (hSD : ∀ p, sD (p + 1) ≫ sD p = 0)
    (C : ℕ → 𝒞 ⥤ 𝒟) (cD : ∀ p, C p ⟶ C (p + 1))
    (F : 𝒞 ⥤ CochainComplex 𝒟 ℤ) [F.Additive]
    (hFX : ∀ (V : 𝒞) (p : ℤ), 0 ≤ p → (F.obj V).X p = (C p.toNat).obj V)
    (hFXneg : ∀ (V : 𝒞) (p : ℤ), p < 0 → IsZero ((F.obj V).X p))
    (hFMap : ∀ {V₁ V₂ : 𝒞} (φ : V₁ ⟶ V₂) (p : ℤ) (hp : 0 ≤ p),
      eqToHom (hFX V₁ p hp).symm ≫ (F.map φ).f p =
        (C p.toNat).map φ ≫ eqToHom (hFX V₂ p hp).symm)
    (hFD : ∀ (V : 𝒞) (p : ℤ) (hp : 0 ≤ p),
      eqToHom (hFX V p hp).symm ≫ (F.obj V).d p (p + 1) =
        (cD p.toNat).app V ≫
          eqToHom ((congrArg (fun k => (C k).obj V)
            (show p.toNat + 1 = (p + 1).toNat by omega)).trans
            (hFX V (p + 1) (by omega)).symm))
    (A : 𝒞) (A' : 𝒟)
    (aug : (S 0).obj A' ⟶ A) (hSA : (sD 0).app A' ≫ aug = 0)
    (hEpi : Epi aug) (hEx0 : (ShortComplex.mk ((sD 0).app A') aug hSA).Exact)
    (hExS : ∀ r : ℕ, (ShortComplex.mk ((sD (r + 1)).app A') ((sD r).app A')
      (by rw [← NatTrans.comp_app, hSD, NatTrans.app_zero])).Exact)
    (cA : A' ⟶ (C 0).obj A)
    (cs : ∀ (p : ℕ) (V : 𝒞), (A' ⟶ (C p).obj V) ≃+ ((S p).obj A' ⟶ V))
    (hCS_right : ∀ (p : ℕ) {V₁ V₂ : 𝒞} (φ : A' ⟶ (C p).obj V₁) (ψ : V₁ ⟶ V₂),
      cs p V₂ (φ ≫ (C p).map ψ) = cs p V₁ φ ≫ ψ)
    (hCS_diff : ∀ (p : ℕ) (V : 𝒞) (φ : A' ⟶ (C p).obj V),
      cs (p + 1) V (φ ≫ (cD p).app V) = (sD p).app A' ≫ cs p V φ)
    (hCS_aug : ∀ (V : 𝒞) (g : A ⟶ V), cs 0 V (cA ≫ (C 0).map g) = aug ≫ g)
    (I : CochainComplex 𝒞 ℤ) [I.IsStrictlyGE 0] (hInj : ∀ q, Injective (I.X q))
    :
    let J : CochainComplex 𝒟 ℤ := (genTotFunc F).obj I
    let emb : ∀ s : ℤ, (A ⟶ I.X s) → (A' ⟶ J.X s) := fun s g =>
      cA ≫ (C 0).map g ≫ eqToHom (hFX (I.X s) 0 (le_refl 0)).symm ≫
        ((genBic F).obj I).ιTotal (.up ℤ) s 0 s (add_zero s)
    let E : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℤ) (.up ℤ) :=
      ((genAugRowFunctor S sD hSD A A' aug hSA).mapHomologicalComplex (.up ℤ)).obj I
    ∃ (jProj : ∀ (s q p : ℤ), 0 ≤ p → q + p = s →
        (A' ⟶ J.X s) → (A' ⟶ (C p.toNat).obj (I.X q)))
      (eNegProj : ∀ s : ℤ, (E.total (.up ℤ)).X s ⟶ AddCommGrpCat.of (A ⟶ I.X (s + 1)))
      (eNegIncl : ∀ s : ℤ, AddCommGrpCat.of (A ⟶ I.X (s + 1)) ⟶ (E.total (.up ℤ)).X s)
      (ePosProj : ∀ (s q p : ℤ), 0 ≤ p → q + p = s →
        ((E.total (.up ℤ)).X s ⟶ AddCommGrpCat.of ((S p.toNat).obj A' ⟶ I.X q)))
      (toEPos : ∀ s : ℤ, (A' ⟶ J.X s) → (E.total (.up ℤ)).X s)
      (fromEPos : ∀ s : ℤ, (E.total (.up ℤ)).X s → (A' ⟶ J.X s)),
      (∀ s : ℤ, (E.total (.up ℤ)).ExactAt s) ∧
      (∀ (s : ℤ) (v₁ v₂ : A' ⟶ J.X s),
        (∀ (q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s),
          jProj s q p hp hqp v₁ = jProj s q p hp hqp v₂) → v₁ = v₂) ∧
      (∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (v₁ v₂ : A' ⟶ J.X s),
        jProj s q p hp hqp (v₁ + v₂) = jProj s q p hp hqp v₁ + jProj s q p hp hqp v₂) ∧
      (∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s), jProj s q p hp hqp 0 = 0) ∧
      (∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (v : A' ⟶ J.X s),
        jProj s q p hp hqp (-v) = -jProj s q p hp hqp v) ∧
      (∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (v : A' ⟶ J.X s),
        ¬ 0 ≤ q → jProj s q p hp hqp v = 0) ∧
      (∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) (y : (E.total (.up ℤ)).X s), 0 ≤ q →
        cs p.toNat (I.X q) (jProj s q p hp hqp (fromEPos s y)) =
          (ePosProj s q p hp hqp).hom y) ∧
      (∀ (s : ℤ) (x₁ x₂ : (E.total (.up ℤ)).X s),
        (eNegProj s).hom x₁ = (eNegProj s).hom x₂ →
        (∀ (q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s),
          (ePosProj s q p hp hqp).hom x₁ = (ePosProj s q p hp hqp).hom x₂) → x₁ = x₂) ∧
      (∀ (s : ℤ) (y : (E.total (.up ℤ)).X s),
        (eNegProj (s + 1)).hom (((E.total (.up ℤ)).d s (s + 1)).hom y) =
          (eNegProj s).hom y ≫ I.d (s + 1) (s + 1 + 1)) ∧
      (∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s + 1), 0 ≤ q →
        ∀ (y : (E.total (.up ℤ)).X s),
          (ePosProj (s + 1) q p hp hqp).hom (((E.total (.up ℤ)).d s (s + 1)).hom y) =
            cs p.toNat (I.X q) (jProj (s + 1) q p hp hqp
              (fromEPos s y ≫ J.d s (s + 1) +
                (s + 1).negOnePow • emb (s + 1) ((eNegProj s).hom y)))) ∧
      (∀ (s : ℤ) (g : A ⟶ I.X (s + 1)) (v : A' ⟶ J.X s),
        (eNegProj s).hom ((eNegIncl s).hom g + toEPos s v) = g) ∧
      (∀ (s : ℤ) (g : A ⟶ I.X (s + 1)) (v : A' ⟶ J.X s),
        fromEPos s ((eNegIncl s).hom g + toEPos s v) = v) := by
  intro J emb E
  let K := (genBic F).obj I
  have hEZero : ∀ q p : ℤ, (q < 0 ∨ p < -1) → IsZero ((E.X q).X p) := by
    intro q p h; rcases h with hq | hp
    · exact (HomologicalComplex.eval _ _ p).map_isZero
        ((genAugRowFunctor S sD hSD A A' aug hSA).map_isZero
          (I.isZero_of_isStrictlyGE 0 q hq))
    · change IsZero (genAugRowX S A A' (I.X q) p)
      rw [genAugRowX_lt S A A' (I.X q) (by omega) (by omega)]; exact isZero_zero _
  obtain ⟨jProj, hEX_pos, hEX_neg, hEEx, jProj_ι, j_ext, jProj_add, jProj_zero, jProj_smul,
    jProj_neg, jProj_of_neg, jProj_d⟩ :=
    genAug_tot_bridge0 S sD hSD C cD F hFX hFXneg hFMap hFD A A' aug hSA hEpi hEx0 hExS cs
      hCS_right hCS_diff I hInj
  have jProj_sum : ∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) {n : ℕ}
      (G : Fin n → (A' ⟶ J.X s)),
      jProj s q p hp hqp (∑ i, G i) = ∑ i, jProj s q p hp hqp (G i) := by
    intro s q p hp hqp n G; induction n with
    | zero => exact jProj_zero s q p hp hqp
    | succ n ih => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, jProj_add s q p hp hqp, ih]
  let eNegProj (s : ℤ) : (E.total (.up ℤ)).X s ⟶ AddCommGrpCat.of (A ⟶ I.X (s + 1)) :=
    E.totalDesc fun q p (_ : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (q, p) = s) =>
      if hqp : q = s + 1 ∧ p = -1 then
        eqToHom ((show (E.X q).X p = (E.X (s + 1)).X (-1) by rw [hqp.1, hqp.2]).trans
          (hEX_neg (s + 1)))
      else 0
  let eNegIncl (s : ℤ) : AddCommGrpCat.of (A ⟶ I.X (s + 1)) ⟶ (E.total (.up ℤ)).X s :=
    eqToHom (hEX_neg (s + 1)).symm ≫
      E.ιTotal (.up ℤ) (s + 1) (-1) s (by change s + 1 + -1 = s; omega)
  let ePosProj (s q p : ℤ) (hp : 0 ≤ p) (_ : q + p = s) :
      (E.total (.up ℤ)).X s ⟶ AddCommGrpCat.of ((S p.toNat).obj A' ⟶ I.X q) :=
    E.totalDesc fun q' p' (_ : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (q', p') = s) =>
      if h' : q' = q ∧ p' = p then
        eqToHom ((show (E.X q').X p' = (E.X q).X p by rw [h'.1, h'.2]).trans (hEX_pos q p hp))
      else 0
  let ePosIncl (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s) :
      AddCommGrpCat.of ((S p.toNat).obj A' ⟶ I.X q) ⟶ (E.total (.up ℤ)).X s :=
    eqToHom (hEX_pos q p hp).symm ≫ E.ιTotal (.up ℤ) q p s hqp
  let toEPos (s : ℤ) (v : A' ⟶ J.X s) : (E.total (.up ℤ)).X s :=
    ∑ r : Fin (s + 1 - 0 - 0).toNat,
      (ePosIncl s (r : ℤ) (s - (r : ℤ)) (by omega) (by omega)).hom
        (cs (s - (r : ℤ)).toNat (I.X (r : ℤ))
          (jProj s (r : ℤ) (s - (r : ℤ)) (by omega) (by omega) v))
  let fromEPos (s : ℤ) (y : (E.total (.up ℤ)).X s) : A' ⟶ J.X s :=
    ∑ r : Fin (s + 1 - 0 - 0).toNat,
      (cs (s - (r : ℤ)).toNat (I.X (r : ℤ))).symm
        ((ePosProj s (r : ℤ) (s - (r : ℤ)) (by omega) (by omega)).hom y) ≫
        eqToHom (hFX (I.X (r : ℤ)) (s - (r : ℤ)) (by omega)).symm ≫
        K.ιTotal (.up ℤ) (r : ℤ) (s - (r : ℤ)) s (by change (r : ℤ) + (s - ↑r) = s; omega)
  have jProj_fromEPos : ∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s)
      (y : (E.total (.up ℤ)).X s), 0 ≤ q →
      cs p.toNat (I.X q) (jProj s q p hp hqp (fromEPos s y)) =
        (ePosProj s q p hp hqp).hom y := by
    intro s q p hp hqp y hq
    let r₀ : Fin (s + 1 - 0 - 0).toNat := ⟨q.toNat, by omega⟩
    dsimp only [fromEPos]; rw [jProj_sum s q p hp hqp, Finset.sum_eq_single r₀]
    · have hqr : (r₀ : ℤ) = q := by dsimp [r₀]; omega
      have hpr : s - (r₀ : ℤ) = p := by omega
      rw [jProj_ι s q p (r₀ : ℤ) (s - (r₀ : ℤ)) hp hqp (by omega) (by omega), dif_pos ⟨hqr, hpr⟩]
      have hEq : ∀ (q₁ p₁ : ℤ) (hq₁ : q₁ = q) (hp₁ : p₁ = p) (hp₁' : 0 ≤ p₁) (h₁ : q₁ + p₁ = s),
          cs p.toNat (I.X q)
            ((cs p₁.toNat (I.X q₁)).symm ((ePosProj s q₁ p₁ hp₁' h₁).hom y) ≫
              eqToHom (by rw [hq₁, hp₁])) =
          (ePosProj s q p hp hqp).hom y := by
        rintro _ _ rfl rfl _ _; rw [eqToHom_refl, comp_id, AddEquiv.apply_symm_apply]
      exact hEq (r₀ : ℤ) (s - (r₀ : ℤ)) hqr hpr (by omega) (by omega)
    · intro r _ hr
      rw [jProj_ι s q p (r : ℤ) (s - (r : ℤ)) hp hqp (by omega) (by omega), dif_neg]
      rintro ⟨h1, _⟩; exact hr (Fin.ext (by dsimp [r₀]; omega))
    · intro h; exact absurd (Finset.mem_univ r₀) h
  have e_ext : ∀ (s : ℤ) (x₁ x₂ : (E.total (.up ℤ)).X s),
      (eNegProj s).hom x₁ = (eNegProj s).hom x₂ →
      (∀ (q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s),
        (ePosProj s q p hp hqp).hom x₁ = (ePosProj s q p hp hqp).hom x₂) →
      x₁ = x₂ := by
    intro s x₁ x₂ hN hP
    let eBip := totalBiprodIso E 0 (-1) hEZero s
    apply (ConcreteCategory.bijective_of_isIso eBip.hom).1
    have hProj : ∀ r : Fin (s + 1 - 0 - -1).toNat,
        (eBip.hom ≫ biproduct.π _ r).hom x₁ = (eBip.hom ≫ biproduct.π _ r).hom x₂ := fun r => by
      by_cases hp : 0 ≤ s - (0 + (r : ℤ))
      · have hEq : eBip.hom ≫ biproduct.π _ r =
            ePosProj s (0 + r) (s - (0 + r)) hp (by omega) ≫
              eqToHom (hEX_pos (0 + r) (s - (0 + r)) hp).symm := by
          apply HomologicalComplex₂.total.hom_ext; intro q' p' h'
          change q' + p' = s at h'
          dsimp only [eBip, totalBiprodIso, ePosProj]
          rw [HomologicalComplex₂.ι_totalDesc_assoc, HomologicalComplex₂.ι_totalDesc_assoc]
          by_cases hqb : 0 ≤ q' ∧ -1 ≤ p'
          · rw [dif_pos hqb, assoc]
            by_cases hqr : q' = 0 + (r : ℤ)
            · have hpr : p' = s - (0 + (r : ℤ)) := by omega
              subst hqr; subst hpr
              rw [dif_pos ⟨rfl, rfl⟩]
              have hC : ∀ (r₁ : Fin (s + 1 - 0 - -1).toNat) (hr₁ : r₁ = r),
                  biproduct.ι (fun i : Fin (s + 1 - 0 - -1).toNat =>
                    (E.X (0 + i)).X (s - (0 + i))) r₁ ≫ biproduct.π _ r =
                  eqToHom (by rw [hr₁]) := by rintro _ rfl; simp
              rw [hC _ (Fin.ext (by dsimp; omega))]; simp
            · rw [dif_neg fun h => hqr h.1, zero_comp]
              have hfin : (⟨(q' - 0).toNat, (by omega)⟩ : Fin (s + 1 - 0 - -1).toNat) ≠ r :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              rw [biproduct.ι_π_ne _ hfin, comp_zero]
          · rw [dif_neg hqb, dif_neg (by omega), zero_comp, zero_comp]
        rw [hEq, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
          Function.comp_apply, hP _ _ hp (by omega)]
      · have hqr : (0 : ℤ) + r = s + 1 := by omega
        have hpr : s - ((0 : ℤ) + r) = -1 := by omega
        have hEq : eBip.hom ≫ biproduct.π _ r =
            eNegProj s ≫ eqToHom ((hEX_neg (s + 1)).symm.trans
              (show (E.X (s + 1)).X (-1) = (E.X (0 + r)).X (s - (0 + r)) by
                rw [hqr, show s - (s + 1) = -1 by omega])) := by
          apply HomologicalComplex₂.total.hom_ext; intro q' p' h'
          change q' + p' = s at h'
          dsimp only [eBip, totalBiprodIso, eNegProj]
          rw [HomologicalComplex₂.ι_totalDesc_assoc, HomologicalComplex₂.ι_totalDesc_assoc]
          by_cases hqb : 0 ≤ q' ∧ -1 ≤ p'
          · rw [dif_pos hqb, assoc]
            by_cases hq' : q' = s + 1
            · have hp' : p' = -1 := by omega
              rw [dif_pos ⟨hq', hp'⟩]
              have hB : ∀ (r₁ : Fin (s + 1 - 0 - -1).toNat) (hr₁ : r₁ = r),
                  biproduct.ι (fun i : Fin (s + 1 - 0 - -1).toNat =>
                    (E.X (0 + i)).X (s - (0 + i))) r₁ ≫ biproduct.π _ r =
                  eqToHom (by rw [hr₁]) := by rintro _ rfl; simp
              rw [hB _ (Fin.ext (by dsimp; omega))]
              simp only [eqToHom_trans]
            · rw [dif_neg fun h => hq' h.1, zero_comp]
              have hfin : (⟨(q' - 0).toNat, (by omega)⟩ : Fin (s + 1 - 0 - -1).toNat) ≠ r :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              rw [biproduct.ι_π_ne _ hfin, comp_zero]
          · rw [dif_neg hqb, dif_neg (by omega), zero_comp, zero_comp]
        rw [hEq]
        simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply, hN]
    let fE : Fin (s + 1 - 0 - -1).toNat → AddCommGrpCat.{u} :=
      fun r => (E.X (0 + r)).X (s - (0 + r))
    have hTot : eBip.hom = ∑ r : Fin (s + 1 - 0 - -1).toNat,
        (eBip.hom ≫ biproduct.π fE r) ≫ biproduct.ι fE r := by
      simp only [assoc, ← comp_sum, biproduct.total]
      exact (comp_id eBip.hom).symm
    have hSumApp : ∀ {M N : AddCommGrpCat.{u}} {n : ℕ} (G : Fin n → (M ⟶ N)) (x : M),
        (∑ i, G i).hom x = ∑ i, (G i).hom x := by
      intro M N n; induction n with
      | zero => intro G x; simp
      | succ n ih => intro G x; simp [Fin.sum_univ_castSucc, ih]
    have h1 := congrArg (fun f : (E.total (.up ℤ)).X s ⟶ _ => f.hom x₁) hTot
    have h2 := congrArg (fun f : (E.total (.up ℤ)).X s ⟶ _ => f.hom x₂) hTot
    change eBip.hom.hom x₁ = eBip.hom.hom x₂
    rw [h1, h2, hSumApp, hSumApp]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact congrArg (biproduct.ι fE r).hom (hProj r)
  have d_eNegProj : ∀ (s : ℤ) (y : (E.total (.up ℤ)).X s),
      (eNegProj (s + 1)).hom (((E.total (.up ℤ)).d s (s + 1)).hom y) =
        (eNegProj s).hom y ≫ I.d (s + 1) (s + 1 + 1) := by
    intro s y
    have hMor : (E.total (.up ℤ)).d s (s + 1) ≫ eNegProj (s + 1) =
        eNegProj s ≫ homPost A (I.d (s + 1) (s + 1 + 1)) := by
      apply HomologicalComplex₂.total.hom_ext; intro q p h
      change q + p = s at h
      dsimp only [eNegProj]
      rw [HomologicalComplex₂.total_d, add_comp, Preadditive.comp_add,
        HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
        HomologicalComplex₂.ι_totalDesc_assoc,
        E.d₁_eq (.up ℤ) (show q + 1 = q + 1 from rfl) p (s + 1)
          (by change q + 1 + p = s + 1; omega),
        E.d₂_eq (.up ℤ) q (show p + 1 = p + 1 from rfl) (s + 1)
          (by change q + (p + 1) = s + 1; omega)]
      simp only [Linear.units_smul_comp, assoc, HomologicalComplex₂.ι_totalDesc]
      have hD2 : ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (q, p) •
          ((E.X q).d p (p + 1) ≫
            if hqp : q = s + 1 + 1 ∧ p + 1 = -1 then
              eqToHom ((show (E.X q).X (p + 1) = (E.X (s + 1 + 1)).X (-1) by
                rw [hqp.1, hqp.2]).trans (hEX_neg (s + 1 + 1)))
            else 0) = 0 := by
        split_ifs with hqp
        · exact (hEZero q p (Or.inr (by omega))).eq_of_src _ _
        · rw [comp_zero, smul_zero]
      rw [hD2, add_zero]
      by_cases hqp : q = s + 1 ∧ p = -1
      · rcases hqp with ⟨rfl, rfl⟩
        have hε1 : ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (s + 1, -1) = 1 := rfl
        rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩, hε1, one_smul]
        change genAugRowMapF S A A' (I.d (s + 1) (s + 1 + 1)) (-1) ≫ _ = _
        dsimp only [genAugRowMapF]
        rw [dif_neg (by omega), dif_pos rfl]
        exact (assoc _ _ _).trans (congrArg (_ ≫ ·) ((assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (comp_id _))))
      · rw [dif_neg (by omega), dif_neg hqp, comp_zero, smul_zero, zero_comp]
    exact congrArg
      (fun f : (E.total (.up ℤ)).X s ⟶ AddCommGrpCat.of (A ⟶ I.X (s + 1 + 1)) => f.hom y) hMor
  have d_ePosProj : ∀ (s q p : ℤ) (hp : 0 ≤ p) (hqp : q + p = s + 1) (hq : 0 ≤ q)
      (y : (E.total (.up ℤ)).X s),
      (ePosProj (s + 1) q p hp hqp).hom (((E.total (.up ℤ)).d s (s + 1)).hom y) =
        cs p.toNat (I.X q)
          (jProj (s + 1) q p hp hqp
            (fromEPos s y ≫ J.d s (s + 1) +
              (s + 1).negOnePow • emb (s + 1) ((eNegProj s).hom y))) := by
    intro s q p hp hqp hq y
    have hMor : (E.total (.up ℤ)).d s (s + 1) ≫ ePosProj (s + 1) q p hp hqp =
        (ePosProj s (q - 1) p hp (by omega) ≫ homPost ((S p.toNat).obj A') (I.d (q - 1) q)) +
        (if hp1 : 0 ≤ p - 1 then
          q.negOnePow • (ePosProj s q (p - 1) hp1 (by omega) ≫
            homPre ((sD (p - 1).toNat).app A') (I.X q) ≫
            eqToHom (congrArg (fun k => AddCommGrpCat.of ((S k).obj A' ⟶ I.X q))
              (show (p - 1).toNat + 1 = p.toNat by omega)))
         else
          (s + 1).negOnePow • (eNegProj s ≫ homPre aug (I.X (s + 1)) ≫
            eqToHom (by rw [show q = s + 1 by omega, show p.toNat = 0 by omega]))) := by
      apply HomologicalComplex₂.total.hom_ext; intro q' p' h'
      change q' + p' = s at h'
      dsimp only [ePosProj, eNegProj]
      simp only [HomologicalComplex₂.total_d, add_comp, comp_add,
        HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
        HomologicalComplex₂.ι_totalDesc_assoc]
      congr 1
      · rw [E.d₁_eq (.up ℤ) (show q' + 1 = q' + 1 from rfl) p' (s + 1)
          (by change q' + 1 + p' = s + 1; omega)]
        have hε1 : ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (q', p') = 1 := rfl
        rw [hε1, Linear.units_smul_comp, one_smul, assoc, HomologicalComplex₂.ι_totalDesc]
        by_cases h1 : q' = q - 1 ∧ p' = p
        · obtain ⟨hq', hp'⟩ := h1; subst hq'; subst hp'
          rw [dif_pos ⟨by omega, rfl⟩, dif_pos ⟨rfl, rfl⟩]
          change genAugRowMapF S A A' (I.d (q - 1) (q - 1 + 1)) p' ≫ _ = _
          dsimp only [genAugRowMapF]; rw [dif_pos hp]
          have hC : ∀ (q₂ : ℤ) (hq₂ : q - 1 + 1 = q₂),
              homPost ((S p'.toNat).obj A') (I.d (q - 1) (q - 1 + 1)) ≫
                eqToHom (genAugRowX_pos S A A' (I.X (q - 1 + 1)) hp).symm ≫
                eqToHom ((show (E.X (q - 1 + 1)).X p' = (E.X q₂).X p' by rw [hq₂]).trans
                  (hEX_pos q₂ p' hp)) =
              homPost ((S p'.toNat).obj A') (I.d (q - 1) q₂) := by
            rintro _ rfl
            exact (congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
              (comp_id _)
          exact (assoc _ _ _).trans (congrArg (_ ≫ ·) ((assoc _ _ _).trans (hC q (by omega))))
        · rw [dif_neg (by omega), dif_neg h1, comp_zero, zero_comp]
      · rw [E.d₂_eq (.up ℤ) q' (show p' + 1 = p' + 1 from rfl) (s + 1)
          (by change q' + (p' + 1) = s + 1; omega)]
        have hε : ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (q', p') = q'.negOnePow := rfl
        rw [hε, Linear.units_smul_comp, assoc, HomologicalComplex₂.ι_totalDesc]
        by_cases hp1 : 0 ≤ p - 1
        · rw [dif_pos hp1, Linear.comp_units_smul, HomologicalComplex₂.ι_totalDesc_assoc]
          by_cases h2 : q' = q ∧ p' = p - 1
          · obtain ⟨hq', hp'⟩ := h2; subst hq'; subst hp'
            rw [dif_pos ⟨rfl, by omega⟩, dif_pos ⟨rfl, rfl⟩]
            congr 1
            change (genAugRow S sD hSD A A' aug hSA (I.X q')).d (p - 1) (p - 1 + 1) ≫ _ = _
            dsimp only [genAugRow]; rw [dif_pos ⟨hp1, rfl⟩]
            have hTail : eqToHom (genAugRowX_pos S A A' (I.X q') (show 0 ≤ p - 1 +
              1 by omega)).symm ≫
                eqToHom ((show (E.X q').X (p - 1 + 1) = (E.X q').X p by rw [show p - 1 + 1 =
                  p by omega]).trans
                  (hEX_pos q' p hp)) =
                eqToHom (congrArg (fun k => AddCommGrpCat.of ((S k).obj A' ⟶ I.X q'))
                  (show (p - 1 + 1).toNat = p.toNat by omega)) := eqToHom_trans _ _
            exact (assoc _ _ _).trans (congrArg (_ ≫ ·) ((assoc _ _ _).trans
              (congrArg (_ ≫ ·) ((assoc _ _ _).trans
                ((congrArg (_ ≫ ·) hTail).trans (eqToHom_trans _ _))))))
          · rw [dif_neg (by omega), dif_neg h2, comp_zero, zero_comp, smul_zero, smul_zero]
        · rw [dif_neg hp1, Linear.comp_units_smul, HomologicalComplex₂.ι_totalDesc_assoc]
          by_cases h2 : q' = s + 1 ∧ p' = -1
          · rcases h2 with ⟨rfl, rfl⟩
            have hp0 : p = 0 := by omega
            have hqs : q = s + 1 := by omega
            subst hp0; subst hqs
            rw [dif_pos ⟨rfl, by omega⟩, dif_pos ⟨rfl, rfl⟩]
            refine congrArg ((s + 1).negOnePow • ·) ?_
            change (genAugRow S sD hSD A A' aug hSA (I.X (s + 1))).d (-1) (-1 + 1) ≫ _ = _
            dsimp only [genAugRow]; rw [dif_neg (by omega), dif_pos ⟨rfl, by omega⟩]
            exact (assoc _ _ _).trans (congrArg (_ ≫ ·) ((assoc _ _ _).trans
              (congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))))
          · rw [dif_neg (by omega), dif_neg h2, comp_zero, zero_comp, smul_zero, smul_zero]
    have hApp : (ePosProj (s + 1) q p hp hqp).hom (((E.total (.up ℤ)).d s (s + 1)).hom y) =
        ((E.total (.up ℤ)).d s (s + 1) ≫ ePosProj (s + 1) q p hp hqp).hom y := rfl
    rw [hApp, hMor]; clear hApp hMor
    rw [jProj_add (s + 1) q p hp hqp, map_add, jProj_d s q p hp hqp hq (fromEPos s y),
      jProj_smul (s + 1) q p hp hqp, Units.smul_def, map_zsmul, ← Units.smul_def]
    have hEmb : cs p.toNat (I.X q) (jProj (s + 1) q p hp hqp (emb (s + 1) ((eNegProj s).hom y))) =
        if hp1 : 0 ≤ p - 1 then 0
        else (eqToHom (by rw [show q = s + 1 by omega, show p.toNat = 0 by omega]) :
          AddCommGrpCat.of ((S 0).obj A' ⟶ I.X (s + 1)) ⟶
            AddCommGrpCat.of ((S p.toNat).obj A' ⟶ I.X q)).hom
          (aug ≫ (eNegProj s).hom y) := by
      dsimp only [emb]
      rw [← assoc cA, jProj_ι (s + 1) q p (s + 1) 0 hp hqp (le_refl 0) (add_zero _)]
      by_cases hp1 : 0 ≤ p - 1
      · rw [dif_pos hp1, dif_neg (by omega), map_zero]
      · have hp0 : p = 0 := by omega
        have hqs : q = s + 1 := by omega
        subst hp0; subst hqs
        rw [dif_neg hp1, dif_pos ⟨rfl, rfl⟩, eqToHom_refl, comp_id]
        exact hCS_aug _ _
    rw [hEmb, add_assoc]
    have hFirst : (ePosProj s (q - 1) p hp (by omega)).hom y ≫ I.d (q - 1) q =
        cs p.toNat (I.X (q - 1))
          (jProj s (q - 1) p hp (by omega) (fromEPos s y)) ≫ I.d (q - 1) q := by
      by_cases hq1 : 0 ≤ q - 1
      · rw [jProj_fromEPos s (q - 1) p hp (by omega) y hq1]
      · have hz : IsZero (I.X (q - 1)) := I.isZero_of_isStrictlyGE 0 (q - 1) (by omega)
        rw [hz.eq_of_src (I.d (q - 1) q) 0, comp_zero, comp_zero]
    rw [AddCommGrpCat.hom_add, AddMonoidHom.add_apply]
    change (ePosProj s (q - 1) p hp (by omega)).hom y ≫ I.d (q - 1) q + _ = _
    rw [hFirst]; congr 1
    have hUnitApp : ∀ {M N : AddCommGrpCat.{u}} (ε : ℤˣ) (f : M ⟶ N) (x : M),
        (ε • f).hom x = ε • f.hom x := fun ε f x => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [one_smul, one_smul]
      · change ((-1 : ℤ) • f).hom x = (-1 : ℤ) • f.hom x
        rw [neg_one_zsmul, neg_one_zsmul]; rfl
    by_cases hp1 : 0 ≤ p - 1
    · rw [dif_pos hp1, dif_pos hp1, dif_pos hp1, smul_zero, add_zero,
        jProj_fromEPos s q (p - 1) hp1 (by omega) y hq, hUnitApp]
      have hIdEq : ∀ (u : (S (p - 1).toNat).obj A' ⟶ I.X q),
          (eqToHom (congrArg (fun k => AddCommGrpCat.of ((S k).obj A' ⟶ I.X q))
            (show (p - 1).toNat + 1 = p.toNat by omega))).hom
            ((sD (p - 1).toNat).app A' ≫ u) =
          eqToHom (congrArg (fun k => (S k).obj A')
            (show p.toNat = (p - 1).toNat + 1 by omega)) ≫
            (sD (p - 1).toNat).app A' ≫ u := by
        have hk : (p - 1).toNat + 1 = p.toNat := by omega
        intro u
        have hGen : ∀ (k₂ : ℕ) (hk₂ : (p - 1).toNat + 1 = k₂),
            (eqToHom (congrArg (fun k => AddCommGrpCat.of ((S k).obj A' ⟶ I.X q)) hk₂)).hom
              ((sD (p - 1).toNat).app A' ≫ u) =
            eqToHom (congrArg (fun k => (S k).obj A') hk₂.symm) ≫
              (sD (p - 1).toNat).app A' ≫ u := by rintro _ rfl; simp
        exact hGen p.toNat hk
      exact congrArg (q.negOnePow • ·)
        (hIdEq ((ePosProj s q (p - 1) hp1 (by omega)).hom y))
    · rw [dif_neg hp1, dif_neg hp1, dif_neg hp1, zero_add, hUnitApp]; rfl
  have eNegProj_mk : ∀ (s : ℤ) (g : A ⟶ I.X (s + 1)) (v : A' ⟶ J.X s),
      (eNegProj s).hom ((eNegIncl s).hom g + toEPos s v) = g := by
    intro s g v
    rw [map_add]
    have h1 : eNegIncl s ≫ eNegProj s = 𝟙 _ := by
      dsimp only [eNegIncl, eNegProj]
      rw [assoc, HomologicalComplex₂.ι_totalDesc, dif_pos ⟨rfl, rfl⟩, eqToHom_trans, eqToHom_refl]
    have h2 : (eNegProj s).hom (toEPos s v) = 0 := by
      dsimp only [toEPos]; rw [map_sum]; refine Finset.sum_eq_zero fun r _ => ?_
      have hZ : ePosIncl s (r : ℤ) (s - ↑r) (by omega) (by omega) ≫ eNegProj s = 0 := by
        dsimp only [ePosIncl, eNegProj]
        rw [assoc, HomologicalComplex₂.ι_totalDesc, dif_neg (by omega), comp_zero]
      exact congrArg (fun f : AddCommGrpCat.of _ ⟶ AddCommGrpCat.of _ => f.hom _) hZ
    have h1' : (eNegProj s).hom ((eNegIncl s).hom g) = g :=
      congrArg (fun f : AddCommGrpCat.of _ ⟶ AddCommGrpCat.of _ => f.hom g) h1
    rw [h1', h2, add_zero]
  have fromEPos_mk : ∀ (s : ℤ) (g : A ⟶ I.X (s + 1)) (v : A' ⟶ J.X s),
      fromEPos s ((eNegIncl s).hom g + toEPos s v) = v := by
    intro s g v; apply j_ext; intro q p hp hqp
    by_cases hq : 0 ≤ q
    · apply (cs p.toNat (I.X q)).injective
      rw [jProj_fromEPos s q p hp hqp _ hq, map_add]
      have h1 : eNegIncl s ≫ ePosProj s q p hp hqp = 0 := by
        dsimp only [eNegIncl, ePosProj]
        rw [assoc, HomologicalComplex₂.ι_totalDesc, dif_neg (by omega), comp_zero]
      rw [show (ePosProj s q p hp hqp).hom ((eNegIncl s).hom g) = 0 from
        congrArg (fun f : AddCommGrpCat.of _ ⟶ AddCommGrpCat.of _ => f.hom g) h1, zero_add]
      dsimp only [toEPos]; rw [map_sum]
      let r₀ : Fin (s + 1 - 0 - 0).toNat := ⟨q.toNat, by omega⟩
      rw [Finset.sum_eq_single r₀]
      · have hqr : (r₀ : ℤ) = q := by dsimp [r₀]; omega
        have hpr : s - (r₀ : ℤ) = p := by omega
        have hId : ePosIncl s (r₀ : ℤ) (s - ↑r₀) (by omega) (by omega) ≫
            ePosProj s q p hp hqp =
            eqToHom (by rw [hqr, show s - q = p by omega]) := by
          dsimp only [ePosIncl, ePosProj]
          rw [assoc, HomologicalComplex₂.ι_totalDesc, dif_pos ⟨hqr, hpr⟩, eqToHom_trans]
        have hApp := congrArg (fun f : AddCommGrpCat.of _ ⟶ AddCommGrpCat.of _ => f.hom
          (cs (s - (r₀ : ℤ)).toNat (I.X (r₀ : ℤ))
            (jProj s (r₀ : ℤ) (s - (r₀ : ℤ)) (by omega) (by omega) v))) hId
        refine hApp.trans ?_
        have hEq : ∀ (q₁ p₁ : ℤ) (hq₁ : q₁ = q) (hp₁ : p₁ = p) (hp₁' : 0 ≤ p₁) (h₁ : q₁ + p₁ = s),
            (eqToHom (by rw [hq₁, hp₁]) :
              AddCommGrpCat.of ((S p₁.toNat).obj A' ⟶ I.X q₁) ⟶
                AddCommGrpCat.of ((S p.toNat).obj A' ⟶ I.X q)).hom
              (cs p₁.toNat (I.X q₁) (jProj s q₁ p₁ hp₁' h₁ v)) =
            cs p.toNat (I.X q) (jProj s q p hp hqp v) := by
          rintro _ _ rfl rfl _ _; rfl
        exact hEq (r₀ : ℤ) (s - (r₀ : ℤ)) hqr hpr (by omega) (by omega)
      · intro r _ hr
        have hZ : ePosIncl s (r : ℤ) (s - ↑r) (by omega) (by omega) ≫
            ePosProj s q p hp hqp = 0 := by
          dsimp only [ePosIncl, ePosProj]
          rw [assoc, HomologicalComplex₂.ι_totalDesc, dif_neg, comp_zero]
          rintro ⟨h1, _⟩; exact hr (Fin.ext (by dsimp [r₀]; omega))
        exact congrArg (fun f : AddCommGrpCat.of _ ⟶ AddCommGrpCat.of _ => f.hom _) hZ
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · rw [jProj_of_neg s q p hp hqp _ hq, jProj_of_neg s q p hp hqp _ hq]
  exact ⟨jProj, eNegProj, eNegIncl, ePosProj, toEPos, fromEPos, hEEx, j_ext, jProj_add,
    jProj_zero, jProj_neg, jProj_of_neg, jProj_fromEPos, e_ext, d_eNegProj, d_ePosProj,
    eNegProj_mk, fromEPos_mk⟩

lemma genAug_tot_cocycle_bijective
    (S : ℕ → 𝒟 ⥤ 𝒞) (sD : ∀ p, S (p + 1) ⟶ S p) (hSD : ∀ p, sD (p + 1) ≫ sD p = 0)
    (C : ℕ → 𝒞 ⥤ 𝒟) (cD : ∀ p, C p ⟶ C (p + 1))
    (F : 𝒞 ⥤ CochainComplex 𝒟 ℤ) [F.Additive]
    (hFX : ∀ (V : 𝒞) (p : ℤ), 0 ≤ p → (F.obj V).X p = (C p.toNat).obj V)
    (hFXneg : ∀ (V : 𝒞) (p : ℤ), p < 0 → IsZero ((F.obj V).X p))
    (hFMap : ∀ {V₁ V₂ : 𝒞} (φ : V₁ ⟶ V₂) (p : ℤ) (hp : 0 ≤ p),
      eqToHom (hFX V₁ p hp).symm ≫ (F.map φ).f p =
        (C p.toNat).map φ ≫ eqToHom (hFX V₂ p hp).symm)
    (hFD : ∀ (V : 𝒞) (p : ℤ) (hp : 0 ≤ p),
      eqToHom (hFX V p hp).symm ≫ (F.obj V).d p (p + 1) =
        (cD p.toNat).app V ≫
          eqToHom ((congrArg (fun k => (C k).obj V)
            (show p.toNat + 1 = (p + 1).toNat by omega)).trans
            (hFX V (p + 1) (by omega)).symm))
    (A : 𝒞) (A' : 𝒟)
    (aug : (S 0).obj A' ⟶ A) (hSA : (sD 0).app A' ≫ aug = 0)
    (hEpi : Epi aug) (hEx0 : (ShortComplex.mk ((sD 0).app A') aug hSA).Exact)
    (hExS : ∀ r : ℕ, (ShortComplex.mk ((sD (r + 1)).app A') ((sD r).app A')
      (by rw [← NatTrans.comp_app, hSD, NatTrans.app_zero])).Exact)
    (cA : A' ⟶ (C 0).obj A)
    (cs : ∀ (p : ℕ) (V : 𝒞), (A' ⟶ (C p).obj V) ≃+ ((S p).obj A' ⟶ V))
    (hCS_right : ∀ (p : ℕ) {V₁ V₂ : 𝒞} (φ : A' ⟶ (C p).obj V₁) (ψ : V₁ ⟶ V₂),
      cs p V₂ (φ ≫ (C p).map ψ) = cs p V₁ φ ≫ ψ)
    (hCS_diff : ∀ (p : ℕ) (V : 𝒞) (φ : A' ⟶ (C p).obj V),
      cs (p + 1) V (φ ≫ (cD p).app V) = (sD p).app A' ≫ cs p V φ)
    (hCS_aug : ∀ (V : 𝒞) (g : A ⟶ V), cs 0 V (cA ≫ (C 0).map g) = aug ≫ g)
    (I : CochainComplex 𝒞 ℤ) [I.IsStrictlyGE 0] (hInj : ∀ q, Injective (I.X q)) (k : ℤ) :
    let J := (genTotFunc F).obj I
    let emb : ∀ s : ℤ, (A ⟶ I.X s) → (A' ⟶ J.X s) := fun s g =>
      cA ≫ (C 0).map g ≫ eqToHom (hFX (I.X s) 0 (le_refl 0)).symm ≫
        ((genBic F).obj I).ιTotal (.up ℤ) s 0 s (add_zero s)
    (∀ g : A ⟶ I.X k, g ≫ I.d k (k + 1) = 0 →
      (∃ v : A' ⟶ J.X (k - 1), v ≫ J.d (k - 1) k = emb k g) →
      ∃ u : A ⟶ I.X (k - 1), u ≫ I.d (k - 1) k = g) ∧
    (∀ z : A' ⟶ J.X k, z ≫ J.d k (k + 1) = 0 →
      ∃ g : A ⟶ I.X k, g ≫ I.d k (k + 1) = 0 ∧
        ∃ v : A' ⟶ J.X (k - 1), v ≫ J.d (k - 1) k = z - emb k g) := by
  intro J emb
  let E : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℤ) (.up ℤ) :=
    ((genAugRowFunctor S sD hSD A A' aug hSA).mapHomologicalComplex (.up ℤ)).obj I
  obtain ⟨jProj, eNegProj, eNegIncl, ePosProj, toEPos, fromEPos, hEEx, j_ext, jProj_add,
    jProj_zero, jProj_neg, jProj_of_neg, jProj_fromEPos, e_ext, d_eNegProj, d_ePosProj,
    eNegProj_mk, fromEPos_mk⟩ :=
    genAug_tot_bridge S sD hSD C cD F hFX hFXneg hFMap hFD A A' aug hSA hEpi hEx0 hExS cA cs
      hCS_right hCS_diff hCS_aug I hInj
  have eExact : ∀ (s : ℤ) (x : (E.total (.up ℤ)).X s),
      ((E.total (.up ℤ)).d s (s + 1)).hom x = 0 →
      ∃ y : (E.total (.up ℤ)).X (s - 1), ((E.total (.up ℤ)).d (s - 1) s).hom y = x := by
    intro s x hx
    have hEx := (HomologicalComplex.exactAt_iff' (E.total (.up ℤ)) (s - 1) s (s + 1)
      ((ComplexShape.up ℤ).prev_eq' (show s - 1 + 1 = s by omega))
      ((ComplexShape.up ℤ).next_eq' rfl)).mp (hEEx s)
    exact (ShortComplex.ab_exact_iff _).mp hEx x hx
  constructor
  · intro g hg ⟨v, hv⟩
    let s₀ : ℤ := k - 1
    have hs₀ : s₀ + 1 = k := by omega
    let x : (E.total (.up ℤ)).X s₀ :=
      (eNegIncl s₀).hom (g ≫ eqToHom (by rw [hs₀])) + toEPos s₀ (-(k.negOnePow • v))
    have hNegX : (eNegProj s₀).hom x = g ≫ eqToHom (by rw [hs₀]) := eNegProj_mk s₀ _ _
    have hPosX : fromEPos s₀ x = -(k.negOnePow • v) := fromEPos_mk s₀ _ _
    have hdx : ((E.total (.up ℤ)).d s₀ (s₀ + 1)).hom x = 0 := by
      apply e_ext (s₀ + 1)
      · rw [map_zero, d_eNegProj, hNegX]
        have hC : ∀ (k₁ : ℤ) (hk₁ : k₁ = k),
            (g ≫ eqToHom (by rw [hk₁])) ≫ I.d k₁ (k₁ + 1) = 0 := by
          rintro _ rfl; simpa using hg
        exact hC (s₀ + 1) hs₀
      · intro q p hp hqp
        rw [map_zero]
        by_cases hq : 0 ≤ q
        · rw [d_ePosProj s₀ q p hp hqp hq x, hPosX, hNegX]
          change cs p.toNat (I.X q) (jProj (s₀ + 1) q p hp hqp
            ((-(k.negOnePow • v)) ≫ J.d s₀ (s₀ + 1) +
              (s₀ + 1).negOnePow • emb (s₀ + 1) (g ≫ eqToHom (by rw [hs₀])))) = 0
          have hZ : ∀ (k₁ : ℤ) (hk₁ : s₀ + 1 = k₁) (g₁ : A ⟶ I.X k₁)
              (hv' : v ≫ J.d s₀ k₁ = emb k₁ g₁),
              (-(k₁.negOnePow • v)) ≫ J.d s₀ (s₀ + 1) +
                (s₀ + 1).negOnePow • emb (s₀ + 1)
                  (g₁ ≫ eqToHom (show I.X k₁ = I.X (s₀ + 1) by rw [hk₁])) = 0 := by
            rintro _ rfl g₁ hv'
            simp only [eqToHom_refl, comp_id, Preadditive.neg_comp,
              Linear.units_smul_comp, hv', neg_add_cancel]
          rw [hZ k hs₀ g hv, jProj_zero (s₀ + 1) q p hp hqp, map_zero]
        · exact (I.isZero_of_isStrictlyGE 0 q (by omega)).eq_of_tgt _ _
    have hdx' : ((E.total (.up ℤ)).d s₀ (s₀ + 1)).hom x = 0 := hdx
    obtain ⟨y, hy⟩ := eExact s₀ x hdx'
    have h2 : s₀ - 1 + 1 = s₀ := by omega
    refine ⟨(eNegProj (s₀ - 1)).hom y ≫ eqToHom (by rw [h2]), ?_⟩
    have hd := d_eNegProj (s₀ - 1) y
    have hC : ∀ (t₁ t₂ : ℤ) (ht₁ : t₁ = s₀) (ht₂ : s₀ + 1 = t₂) (g₁ : A ⟶ I.X t₂)
        (w : A ⟶ I.X t₁) (y' : (E.total (.up ℤ)).X t₁)
        (h1 : (eNegProj t₁).hom y' = w ≫ I.d t₁ (t₁ + 1))
        (h2' : (eNegProj s₀).hom x = g₁ ≫ eqToHom (show I.X t₂ = I.X (s₀ + 1) by rw [ht₂]))
        (hEq : HEq y' x),
        (w ≫ eqToHom (show I.X t₁ = I.X s₀ by rw [ht₁])) ≫ I.d s₀ t₂ = g₁ := by
      intro t₁ t₂ ht₁ ht₂ g₁ w y' h1 h2' hEq; subst ht₁; subst ht₂; cases eq_of_heq hEq
      simpa using h1.symm.trans h2'
    have hH : ∀ (t : ℤ) (ht : t = s₀),
        HEq (((E.total (.up ℤ)).d (s₀ - 1) t).hom y)
          (((E.total (.up ℤ)).d (s₀ - 1) s₀).hom y) := fun t ht => by subst ht; rfl
    exact hC (s₀ - 1 + 1) k h2 hs₀ g ((eNegProj (s₀ - 1)).hom y)
      (((E.total (.up ℤ)).d (s₀ - 1) (s₀ - 1 + 1)).hom y) hd hNegX
      ((hH (s₀ - 1 + 1) h2).trans (heq_of_eq hy))
  · intro z hz
    have hNegZ : (eNegProj k).hom (toEPos k z) = 0 := by
      simpa only [map_zero, zero_add] using eNegProj_mk k (0 : A ⟶ I.X (k + 1)) z
    have hPosZ : fromEPos k (toEPos k z) = z := by
      simpa only [map_zero, zero_add] using fromEPos_mk k (0 : A ⟶ I.X (k + 1)) z
    have hdz : ((E.total (.up ℤ)).d k (k + 1)).hom (toEPos k z) = 0 := by
      apply e_ext (k + 1)
      · rw [map_zero, d_eNegProj, hNegZ, zero_comp]
      · intro q p hp hqp
        rw [map_zero]
        by_cases hq : 0 ≤ q
        · have hEmb0 : emb (k + 1) 0 = 0 := by
            have hc0 : cA ≫ (C 0).map (0 : A ⟶ I.X (k + 1)) = 0 :=
              (cs 0 _).injective (by rw [hCS_aug, comp_zero, map_zero])
            dsimp only [emb]; rw [← assoc cA, hc0, zero_comp]
          rw [d_ePosProj k q p hp hqp hq (toEPos k z), hPosZ, hNegZ, hz]
          change cs p.toNat (I.X q)
            (jProj (k + 1) q p hp hqp (0 + (k + 1).negOnePow • emb (k + 1) 0)) = 0
          rw [hEmb0, smul_zero, add_zero, jProj_zero (k + 1) q p hp hqp, map_zero]
        · exact (I.isZero_of_isStrictlyGE 0 q (by omega)).eq_of_tgt _ _
    obtain ⟨y, hy⟩ := eExact k (toEPos k z) hdz
    have hs : k - 1 + 1 = k := by omega
    let g₀ : A ⟶ I.X k := (eNegProj (k - 1)).hom y ≫ eqToHom (by rw [hs])
    let g : A ⟶ I.X k := k.negOnePow • g₀
    have hg : g ≫ I.d k (k + 1) = 0 := by
      have hd := d_eNegProj (k - 1) y
      have hg0 : g₀ ≫ I.d k (k + 1) = 0 := by
        have hC : ∀ (t₁ : ℤ) (ht₁ : t₁ = k)
            (w : A ⟶ I.X t₁) (y' : (E.total (.up ℤ)).X t₁)
            (h1 : (eNegProj t₁).hom y' = w ≫ I.d t₁ (t₁ + 1))
            (h2 : (eNegProj k).hom (toEPos k z) = 0)
            (hEq : HEq y' (toEPos k z)),
            (w ≫ eqToHom (show I.X t₁ = I.X k by rw [ht₁])) ≫ I.d k (k + 1) = 0 := by
          intro t₁ ht₁ w y' h1 h2 hEq; subst ht₁; cases eq_of_heq hEq
          rw [eqToHom_refl, comp_id, ← h1, h2]
        have hH : ∀ (t : ℤ) (ht : t = k),
            HEq (((E.total (.up ℤ)).d (k - 1) t).hom y)
              (((E.total (.up ℤ)).d (k - 1) k).hom y) := fun t ht => by subst ht; rfl
        exact hC (k - 1 + 1) hs ((eNegProj (k - 1)).hom y)
          (((E.total (.up ℤ)).d (k - 1) (k - 1 + 1)).hom y) hd hNegZ
          ((hH (k - 1 + 1) hs).trans (heq_of_eq hy))
      dsimp only [g]; rw [Linear.units_smul_comp, hg0, smul_zero]
    refine ⟨g, hg, fromEPos (k - 1) y, ?_⟩
    apply j_ext; intro q p hp hqp
    by_cases hq : 0 ≤ q
    · apply (cs p.toNat (I.X q)).injective
      have hdp := d_ePosProj (k - 1) q p hp (by omega) hq y
      have hLHS : (ePosProj (k - 1 + 1) q p hp (by omega)).hom
          (((E.total (.up ℤ)).d (k - 1) (k - 1 + 1)).hom y) =
          cs p.toNat (I.X q) (jProj k q p hp hqp z) := by
        have hC : ∀ (t : ℤ) (ht : t = k) (ht' : q + p = t)
            (y' : (E.total (.up ℤ)).X t) (hEq : HEq y' (toEPos k z)),
            (ePosProj t q p hp ht').hom y' =
              (ePosProj k q p hp hqp).hom (toEPos k z) := by
          rintro _ rfl _ _ hEq; cases eq_of_heq hEq; rfl
        have hH : ∀ (t : ℤ) (ht : t = k),
            HEq (((E.total (.up ℤ)).d (k - 1) t).hom y)
              (((E.total (.up ℤ)).d (k - 1) k).hom y) := fun t ht => by subst ht; rfl
        refine (hC (k - 1 + 1) hs (by omega) _
          ((hH (k - 1 + 1) hs).trans (heq_of_eq hy))).trans ?_
        rw [← jProj_fromEPos k q p hp hqp (toEPos k z) hq, hPosZ]
      rw [hLHS] at hdp
      have hC0Unit : ∀ (ε : ℤˣ) (f : A ⟶ I.X k),
          cA ≫ (C 0).map (ε • f) = ε • (cA ≫ (C 0).map f) := fun ε f => by
        rcases Int.units_eq_one_or ε with rfl | rfl
        · exact (congrArg (fun x => cA ≫ (C 0).map x) (one_smul ℤˣ f)).trans
            (one_smul ℤˣ (cA ≫ (C 0).map f)).symm
        · have hN : cA ≫ (C 0).map (-f) = -(cA ≫ (C 0).map f) :=
            (cs 0 (I.X k)).injective ((hCS_aug (I.X k) (-f)).trans
              ((Preadditive.comp_neg aug f).trans
                ((congrArg Neg.neg (hCS_aug (I.X k) f).symm).trans
                  (map_neg (cs 0 (I.X k)) _).symm)))
          have hu1 : (-1 : ℤˣ) • f = -f :=
            (Units.neg_smul 1 f).trans (congrArg Neg.neg (one_smul _ f))
          have hu2 : (-1 : ℤˣ) • (cA ≫ (C 0).map f) = -(cA ≫ (C 0).map f) :=
            (Units.neg_smul 1 _).trans (congrArg Neg.neg (one_smul _ _))
          exact (congrArg (fun x => cA ≫ (C 0).map x) hu1).trans (hN.trans hu2.symm)
      have hEmbG : emb k g = (k - 1 + 1).negOnePow • emb k g₀ := by
        dsimp only [g, emb]
        rw [hs, ← assoc cA, hC0Unit, Linear.units_smul_comp, assoc]
      have hC : ∀ (t : ℤ) (ht : t = k) (ht' : q + p = t) (w : A ⟶ I.X t),
          cs p.toNat (I.X q) (jProj k q p hp hqp z) =
            cs p.toNat (I.X q) (jProj t q p hp ht'
              (fromEPos (k - 1) y ≫ J.d (k - 1) t + t.negOnePow • emb t w)) →
          cs p.toNat (I.X q) (jProj k q p hp hqp (fromEPos (k - 1) y ≫ J.d (k - 1) k)) =
            cs p.toNat (I.X q) (jProj k q p hp hqp
              (z - (t.negOnePow • emb k (w ≫ eqToHom (by rw [ht]))))) := by
        intro t ht ht' w h1; subst ht
        simp only [eqToHom_refl, comp_id, sub_eq_add_neg] at h1 ⊢
        have h1' : cs p.toNat (I.X q) (jProj t q p hp hqp z) =
            cs p.toNat (I.X q) (jProj t q p hp hqp (fromEPos (t - 1) y ≫ J.d (t - 1) t)) +
            cs p.toNat (I.X q) (jProj t q p hp hqp (t.negOnePow • emb t w)) := by
          rw [← map_add, ← jProj_add t q p hp hqp]; exact h1
        rw [jProj_add t q p hp hqp, map_add, h1']
        have hJNeg : jProj t q p hp hqp (-(t.negOnePow • emb t w)) =
            -jProj t q p hp hqp (t.negOnePow • emb t w) := jProj_neg t q p hp hqp _
        rw [hJNeg, map_neg]; abel
      have hRes := hC (k - 1 + 1) hs (by omega) ((eNegProj (k - 1)).hom y) hdp
      have hSub : z - emb k g = z - ((k - 1 + 1).negOnePow • emb k g₀) := by rw [hEmbG]
      rw [hSub]; exact hRes
    · rw [jProj_of_neg k q p hp hqp _ hq, jProj_of_neg k q p hp hqp _ hq]

end GenAugTot

/-- Core algebraic cohomology bijection between `A ⟶ I.X k` and `cartToRev A ⟶ (totFunc I).X k`. -/
lemma aug_tot_cocycle_bijective (A : SimplicialSheaf G X) (hA : A.IsCartesian)
    (I : CochainComplex (SimplicialSheaf G X) ℤ) [I.IsStrictlyGE 0]
    (hInj : ∀ q, Injective (I.X q)) (k : ℤ) :
    let A' := cartToRev A hA
    let J := (totFunc (G := G) (X := X)).obj I
    let emb : ∀ s : ℤ, (A ⟶ I.X s) → (A' ⟶ J.X s) := fun s g =>
      cAug A hA ≫ (cFunc 0).map g ≫ eqToHom (cComplex_X_pos (I.X s) (le_refl 0)).symm ≫
        ((cBic (G := G) (X := X)).obj I).ιTotal (.up ℤ) s 0 s (add_zero s)
    (∀ g : A ⟶ I.X k, g ≫ I.d k (k + 1) = 0 →
      (∃ v : A' ⟶ J.X (k - 1), v ≫ J.d (k - 1) k = emb k g) →
      ∃ u : A ⟶ I.X (k - 1), u ≫ I.d (k - 1) k = g) ∧
    (∀ z : A' ⟶ J.X k, z ≫ J.d k (k + 1) = 0 →
      ∃ g : A ⟶ I.X k, g ≫ I.d k (k + 1) = 0 ∧
        ∃ v : A' ⟶ J.X (k - 1), v ≫ J.d (k - 1) k = z - emb k g) := by
  let A' := cartToRev A hA
  let hA' := isCartesian_cartToRev A hA
  obtain ⟨hEpi0, hEx0'⟩ := exact_sAug_zero A' hA'
  let aug : (sFunc 0).obj A' ⟶ A := sAug A' hA' ≫ (revToCartCartToRevIso A hA).hom
  have hSA : (sDiff 0).app A' ≫ aug = 0 := by
    dsimp only [aug]; rw [← assoc, sDiff_sAug, zero_comp]
  have hEpi : Epi aug := epi_comp _ _
  have hEx0 : (ShortComplex.mk ((sDiff 0).app A') aug hSA).Exact :=
    ShortComplex.exact_of_iso
      (ShortComplex.isoMk (Iso.refl ((sFunc 1).obj A')) (Iso.refl ((sFunc 0).obj A'))
        (revToCartCartToRevIso A hA)
        (by change 𝟙 _ ≫ (sDiff 0).app A' = (sDiff 0).app A' ≫ 𝟙 _; simp)
        (by change 𝟙 _ ≫ aug = sAug A' hA' ≫ (revToCartCartToRevIso A hA).hom; exact id_comp _))
      hEx0'
  exact genAug_tot_cocycle_bijective
    (fun p => sFunc (G := G) (X := X) p) (fun p => sDiff p) (fun p => sDiff_comp p)
    (fun p => cFunc (G := G) (X := X) p) (fun p => cDiff p)
    (cComplexFunctor (G := G) (X := X))
    (fun V p hp => cComplex_X_pos V hp)
    (fun V p hp => IsZero.of_iso (isZero_zero _)
      (eqToIso (cComplex_X_neg V (show ¬ 0 ≤ p by omega))))
    (fun {V₁ V₂} φ p hp => by
      have hm : cComplexMapF φ p = eqToHom (cComplex_X_pos V₁ hp) ≫ (cFunc p.toNat).map φ ≫
          eqToHom (cComplex_X_pos V₂ hp).symm := dif_pos hp
      exact (congrArg (eqToHom (cComplex_X_pos V₁ hp).symm ≫ ·) hm).trans
        ((eqToHom_trans_assoc _ _ _).trans (id_comp _)))
    (fun V p hp => by
      refine (congrArg (eqToHom (cComplex_X_pos V hp).symm ≫ ·)
        (cComplex_d_pos V hp rfl)).trans ?_
      exact (eqToHom_trans_assoc _ _ _).trans ((id_comp _).trans (by rw [eqToHom_trans])))
    A A' aug hSA hEpi hEx0 (fun r => exact_sDiff A' hA' r) (cAug A hA)
    (fun p V => csEquiv p A' V)
    (fun p {V₁ V₂} φ ψ => csEquiv_comp_right p A' φ ψ)
    (fun p V φ => csEquiv_cDiff p A' V φ)
    (fun V g => csEquiv_cAug A hA g)
    I hInj k

/-- Abstract Ext bijection for `genPhiPlus` from an algebraic cocycle/coboundary bijection
on an injective resolution. -/
lemma genPhiPlus_map_single_bijective
    {𝒞 𝒟 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞] [HasDerivedCategory 𝒞]
    [Category.{u} 𝒟] [Abelian 𝒟] [HasDerivedCategory 𝒟] [HasCoproducts.{0} 𝒟]
    (F : 𝒞 ⥤ CochainComplex 𝒟 ℤ) [F.Additive]
    (hGE : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      ((genTotFunc F).obj K).IsStrictlyGE a)
    (hAc : ∀ (K : CochainComplex 𝒞 ℤ) (a : ℤ) [K.IsStrictlyGE a],
      (∀ n : ℤ, K.ExactAt n) → ∀ n : ℤ, ((genTotFunc F).obj K).ExactAt n)
    (A B : 𝒞) (A' : 𝒟)
    (α₀ : (CochainComplex.singleFunctor 𝒟 0).obj A' ⟶ F.obj A) [QuasiIso α₀]
    (I : CochainComplex 𝒞 ℤ) [I.IsStrictlyGE 0]
    (ι : (CochainComplex.singleFunctor 𝒞 0).obj B ⟶ I) [QuasiIso ι]
    (hInjI : ∀ q, Injective (I.X q))
    (hInjJ : ∀ s, Injective (((genTotFunc F).obj I).X s))
    (k : ℤ)
    (emb : (A ⟶ I.X k) → (A' ⟶ ((genTotFunc F).obj I).X k))
    (hEmb : ∀ g : A ⟶ I.X k, emb g =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A').inv ≫ α₀.f 0 ≫ (F.map g).f 0 ≫
        (((genBic F).obj I).ιTotal (.up ℤ) k 0 k (add_zero k)))
    (hEmbD : ∀ g : A ⟶ I.X k, g ≫ I.d k (k + 1) = 0 →
      emb g ≫ ((genTotFunc F).obj I).d k (k + 1) = 0)
    (hAlgInj : ∀ g : A ⟶ I.X k, g ≫ I.d k (k + 1) = 0 →
      (∃ v : A' ⟶ ((genTotFunc F).obj I).X (k - 1),
        v ≫ ((genTotFunc F).obj I).d (k - 1) k = emb g) →
      ∃ u : A ⟶ I.X (k - 1), u ≫ I.d (k - 1) k = g)
    (hAlgSurj : ∀ z : A' ⟶ ((genTotFunc F).obj I).X k,
      z ≫ ((genTotFunc F).obj I).d k (k + 1) = 0 →
      ∃ g : A ⟶ I.X k, g ≫ I.d k (k + 1) = 0 ∧
        ∃ v : A' ⟶ ((genTotFunc F).obj I).X (k - 1),
          v ≫ ((genTotFunc F).obj I).d (k - 1) k = z - emb g) :
    Function.Bijective
      ((genPhiPlus F hGE hAc).map :
        ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj A ⟶
          ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj B)⟦k⟧) → _) := by
  let A₀ := (CochainComplex.singleFunctor 𝒞 0).obj A
  let B₀ := (CochainComplex.singleFunctor 𝒞 0).obj B
  let A'₀ := (CochainComplex.singleFunctor 𝒟 0).obj A'
  let J := (genTotFunc F).obj I
  have hIkGE : (I⟦k⟧).IsStrictlyGE (-k) := I.isStrictlyGE_shift 0 k (-k) (by omega)
  have : ∀ q, Injective ((I⟦k⟧).X q) := fun q => hInjI (q + k)
  have hKInjIk : (I⟦k⟧).IsKInjective := CochainComplex.isKInjective_of_injective (I⟦k⟧) (-k)
  have hJGE : J.IsStrictlyGE 0 := hGE I 0
  have hJkGE : (J⟦k⟧).IsStrictlyGE (-k) := J.isStrictlyGE_shift 0 k (-k) (by omega)
  have : ∀ s, Injective ((J⟦k⟧).X s) := fun s => hInjJ (s + k)
  have hKInjJk : (J⟦k⟧).IsKInjective := CochainComplex.isKInjective_of_injective (J⟦k⟧) (-k)
  have hTotA₀GE : ((genTotFunc F).obj A₀).IsStrictlyGE 0 := hGE A₀ 0
  have hTotIkGE : ((genTotFunc F).obj (I⟦k⟧)).IsStrictlyGE (-k) := hGE (I⟦k⟧) (-k)
  let eDom : (DerivedCategory.Plus.singleFunctor 𝒞 0).obj A ≅
      DerivedCategory.Plus.Qh.obj (mkPlusHo A₀ 0) := plusSingleIsoQh A
  have := isIso_Qh_mkPlusHoMap 0 0 ι
  let eQSh : (mkPlusHo I 0)⟦k⟧ ≅ mkPlusHo (I⟦k⟧) (-k) :=
    (HomotopyCategory.plus 𝒞).isoMk (X := (mkPlusHo I 0)⟦k⟧) (Y := mkPlusHo (I⟦k⟧) (-k))
      ((((HomotopyCategory.plus 𝒞).ι.commShiftIso k).app (mkPlusHo I 0)) ≪≫
        (((HomotopyCategory.quotient 𝒞 (.up ℤ)).commShiftIso k).symm.app I))
  let eCod : ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj B)⟦k⟧ ≅
      DerivedCategory.Plus.Qh.obj (mkPlusHo (I⟦k⟧) (-k)) :=
    (shiftFunctor _ k).mapIso (plusSingleIsoQh B ≪≫
      asIso (DerivedCategory.Plus.Qh.map (mkPlusHoMap 0 0 ι))) ≪≫
    (DerivedCategory.Plus.Qh.commShiftIso k).symm.app (mkPlusHo I 0) ≪≫
    DerivedCategory.Plus.Qh.mapIso eQSh
  let Φ := genPhiPlus F hGE hAc
  suffices hRed : Function.Bijective
      (Φ.map : (DerivedCategory.Plus.Qh.obj (mkPlusHo A₀ 0) ⟶
        DerivedCategory.Plus.Qh.obj (mkPlusHo (I⟦k⟧) (-k))) → _) by
    constructor
    · intro f₁ f₂ hf
      have h1 : eDom.inv ≫ f₁ ≫ eCod.hom = eDom.inv ≫ f₂ ≫ eCod.hom :=
        hRed.1 (by dsimp only [Φ]; simp only [Functor.map_comp, hf])
      simpa only [assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, comp_id] using
        congrArg (fun w => eDom.hom ≫ w ≫ eCod.inv) h1
    · intro g
      obtain ⟨f', hf'⟩ := hRed.2 (Φ.map eDom.inv ≫ g ≫ Φ.map eCod.hom)
      refine ⟨eDom.hom ≫ f' ≫ eCod.inv, ?_⟩
      have h1 : Φ.map eDom.hom ≫ Φ.map eDom.inv = 𝟙 _ := by
        rw [← Φ.map_comp, eDom.hom_inv_id, Φ.map_id]
      have h2 : Φ.map eCod.hom ≫ Φ.map eCod.inv = 𝟙 _ := by
        rw [← Φ.map_comp, eCod.hom_inv_id, Φ.map_id]
      change Φ.map (eDom.hom ≫ f' ≫ eCod.inv) = g
      rw [Φ.map_comp, Φ.map_comp, hf']
      exact (assoc (Φ.map eDom.hom) _ _).symm.trans
        ((congrArg (· ≫ Φ.map eCod.inv)
          ((assoc (Φ.map eDom.hom) (Φ.map eDom.inv) _).symm.trans
            ((congrArg (· ≫ _) h1).trans (id_comp _)))).trans
          ((assoc g _ _).trans ((congrArg (g ≫ ·) h2).trans (comp_id g))))
  have hBijDom : Function.Bijective
      (DerivedCategory.Plus.Qh.map : (mkPlusHo A₀ 0 ⟶ mkPlusHo (I⟦k⟧) (-k)) → _) :=
    DerivedCategory.Plus.Qh_map_bijective_of_isKInjective _ _ hKInjIk
  have hBijCod : Function.Bijective
      (DerivedCategory.Plus.Qh.map : (mkPlusHo A'₀ 0 ⟶ mkPlusHo (J⟦k⟧) (-k)) → _) :=
    DerivedCategory.Plus.Qh_map_bijective_of_isKInjective _ _ hKInjJk
  let augTC := genAugTotChain F A A' α₀
  have : QuasiIso augTC := quasiIso_genAugTotChain F A A' α₀
  have hIsoAug := isIso_Qh_mkPlusHoMap 0 0 augTC
  let shIso : mkPlusHo ((genTotFunc F).obj (I⟦k⟧)) (-k) ≅ mkPlusHo (J⟦k⟧) (-k) :=
    (HomotopyCategory.plus 𝒟).isoMk
      ((HomotopyCategory.quotient 𝒟 (.up ℤ)).mapIso
        (((genTotFunc F).commShiftIso k).app I))
  let hoMap : (mkPlusHo A₀ 0 ⟶ mkPlusHo (I⟦k⟧) (-k)) →
      (mkPlusHo A'₀ 0 ⟶ mkPlusHo (J⟦k⟧) (-k)) := fun α =>
    mkPlusHoMap 0 0 augTC ≫ (genTotPlus F hGE).map α ≫ shIso.hom
  have hCompat : ∀ α : mkPlusHo A₀ 0 ⟶ mkPlusHo (I⟦k⟧) (-k),
      DerivedCategory.Plus.Qh.map (hoMap α) =
        (DerivedCategory.Plus.Qh.map (mkPlusHoMap 0 0 augTC) ≫
          (genPhiPlusFactors F hGE hAc).inv.app (mkPlusHo A₀ 0)) ≫
          Φ.map (DerivedCategory.Plus.Qh.map α) ≫
          ((genPhiPlusFactors F hGE hAc).hom.app (mkPlusHo (I⟦k⟧) (-k)) ≫
            DerivedCategory.Plus.Qh.map shIso.hom) := fun α => by
    dsimp only [hoMap, Φ]
    have hNat := (genPhiPlusFactors F hGE hAc).hom.naturality α
    dsimp only [Functor.comp_map] at hNat
    refine ((DerivedCategory.Plus.Qh.map_comp _ _).trans
      (congrArg (_ ≫ ·) (DerivedCategory.Plus.Qh.map_comp _ _))).trans ?_
    let qAug := DerivedCategory.Plus.Qh.map (mkPlusHoMap 0 0 augTC)
    let eI := (genPhiPlusFactors F hGE hAc).inv.app (mkPlusHo A₀ 0)
    let fα := Φ.map (DerivedCategory.Plus.Qh.map α)
    let eH := (genPhiPlusFactors F hGE hAc).hom.app (mkPlusHo (I⟦k⟧) (-k))
    let qSh := DerivedCategory.Plus.Qh.map shIso.hom
    have hMid : DerivedCategory.Plus.Qh.map ((genTotPlus F hGE).map α) = eI ≫ fα ≫ eH :=
      ((congrArg (eI ≫ ·) hNat).trans
        (Iso.inv_hom_id_app_assoc (genPhiPlusFactors F hGE hAc) _ _)).symm
    refine (congrArg (qAug ≫ ·) (congrArg (· ≫ qSh) hMid)).trans ?_
    exact ((congrArg (qAug ≫ ·) ((assoc eI (fα ≫ eH) qSh).trans
      (congrArg (eI ≫ ·) (assoc fα eH qSh)))).trans (assoc qAug eI _).symm)
  suffices hHoBij : Function.Bijective hoMap by
    rw [← Function.Bijective.of_comp_iff _ hBijDom]
    have hComp : Function.Bijective (DerivedCategory.Plus.Qh.map ∘ hoMap) :=
      hBijCod.comp hHoBij
    let lIso : DerivedCategory.Plus.Qh.obj (mkPlusHo A'₀ 0) ≅
        Φ.obj (DerivedCategory.Plus.Qh.obj (mkPlusHo A₀ 0)) :=
      asIso (DerivedCategory.Plus.Qh.map (mkPlusHoMap 0 0 augTC)) ≪≫
        (genPhiPlusFactors F hGE hAc).symm.app (mkPlusHo A₀ 0)
    let rIso : Φ.obj (DerivedCategory.Plus.Qh.obj (mkPlusHo (I⟦k⟧) (-k))) ≅
        DerivedCategory.Plus.Qh.obj (mkPlusHo (J⟦k⟧) (-k)) :=
      (genPhiPlusFactors F hGE hAc).app (mkPlusHo (I⟦k⟧) (-k)) ≪≫
        DerivedCategory.Plus.Qh.mapIso shIso
    constructor
    · intro α₁ α₂ hEq
      apply hComp.1
      change DerivedCategory.Plus.Qh.map (hoMap α₁) = DerivedCategory.Plus.Qh.map (hoMap α₂)
      rw [hCompat α₁, hCompat α₂]; dsimp only [Function.comp_apply] at hEq; rw [hEq]
    · intro β
      obtain ⟨α, hα⟩ := hComp.2 (lIso.hom ≫ β ≫ rIso.hom)
      refine ⟨α, ?_⟩
      have hα' : lIso.hom ≫ Φ.map (DerivedCategory.Plus.Qh.map α) ≫ rIso.hom =
          lIso.hom ≫ β ≫ rIso.hom := (hCompat α).symm.trans hα
      have h1 := (cancel_epi lIso.hom).mp hα'
      exact (cancel_mono rIso.hom).mp h1
  have hChain : ∀ (g : A ⟶ I.X k) (hg : g ≫ I.d k (k + 1) = 0),
      augTC ≫ (genTotFunc F).map (singleToShift k g hg) ≫
        (((genTotFunc F).commShiftIso k).hom.app I) =
      singleToShift k (emb g) (hEmbD g hg) := by
    intro g hg
    apply HomologicalComplex.hom_ext; intro n
    by_cases hn : n = 0
    · subst hn
      have hs1 : (singleToShift k g hg).f 0 =
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom ≫ g ≫
            (I.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv := by
        dsimp only [singleToShift]; rw [dif_pos rfl]; exact id_comp _
      have hs2 : (singleToShift k (emb g) (hEmbD g hg)).f 0 =
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A').hom ≫ emb g ≫
            (J.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv := by
        dsimp only [singleToShift]; rw [dif_pos rfl]; exact id_comp _
      have hCS : (((genTotFunc F).commShiftIso k).hom.app I).f 0 =
          (HomologicalComplex₂.total.map (((genBic F).commShiftIso k).hom.app I) (.up ℤ)).f 0 ≫
            (((genBic F).obj I).totalShift₁Iso k).hom.f 0 :=
        congrArg (fun f => f.f 0) (Functor.commShiftIso_comp_hom_app (genBic F)
          (HomologicalComplex₂.totalFunctor 𝒟 (.up ℤ) (.up ℤ) (.up ℤ)) k I)
      have hCSh : (((genBic F).commShiftIso k).hom.app I).f 0 = 𝟙 (F.obj (I.X (0 + k))) :=
        Iso.refl_hom _
      have hTS0 : (genTotSingleZeroIso F A).hom.f 0 =
          (F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).inv).f 0 ≫
            ((genBic F).obj A₀).ιTotal (.up ℤ) 0 0 0 (zero_add 0) := rfl
      have hRHS : (singleToShift k (emb g) (hEmbD g hg)).f 0 =
          α₀.f 0 ≫ (F.map g).f 0 ≫
            (((genBic F).obj I).ιTotal (.up ℤ) k 0 k (add_zero k)) ≫
            (J.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv := by
        rw [hs2, hEmb g]
        have hRearr : ∀ {𝒟₀ : Type (u + 1)} [Category.{u} 𝒟₀] {Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : 𝒟₀}
            (e : Y₁ ≅ Y₂) (a : Y₁ ⟶ Y₃) (b : Y₃ ⟶ Y₄) (c : Y₄ ⟶ Y₅) (d : Y₅ ⟶ Y₆),
            e.hom ≫ (e.inv ≫ a ≫ b ≫ c) ≫ d = a ≫ b ≫ c ≫ d := by
          intro 𝒟₀ _ _ _ _ _ _ _ e a b c d; simp
        exact hRearr (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A') (α₀.f 0) ((F.map g).f 0)
          (((genBic F).obj I).ιTotal (.up ℤ) k 0 k (add_zero k))
          (J.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv
      have hLHS : (augTC ≫ (genTotFunc F).map (singleToShift k g hg) ≫
            ((genTotFunc F).commShiftIso k).hom.app I).f 0 =
          α₀.f 0 ≫ (F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).inv).f 0 ≫
            ((genBic F).obj A₀).ιTotal (.up ℤ) 0 0 0 (zero_add 0) ≫
            (HomologicalComplex₂.total.map ((genBic F).map (singleToShift k g hg)) (.up ℤ)).f 0 ≫
            (HomologicalComplex₂.total.map (((genBic F).commShiftIso k).hom.app I) (.up ℤ)).f 0 ≫
            (((genBic F).obj I).totalShift₁Iso k).hom.f 0 := by
        change (α₀.f 0 ≫ (genTotSingleZeroIso F A).hom.f 0) ≫
          ((genTotFunc F).map (singleToShift k g hg)).f 0 ≫
          (((genTotFunc F).commShiftIso k).hom.app I).f 0 = _
        rw [hTS0, hCS]; exact (assoc (α₀.f 0) _ _).trans (congrArg (α₀.f 0 ≫ ·) (assoc _ _ _))
      refine hLHS.trans (Eq.trans ?_ hRHS.symm)
      refine congrArg (α₀.f 0 ≫ ·) ?_
      have hTot : ((genBic F).obj A₀).ιTotal (.up ℤ) 0 0 0 (zero_add 0) ≫
          (HomologicalComplex₂.total.map ((genBic F).map (singleToShift k g hg)) (.up ℤ)).f 0 ≫
          (HomologicalComplex₂.total.map (((genBic F).commShiftIso k).hom.app I) (.up ℤ)).f 0 ≫
          (((genBic F).obj I).totalShift₁Iso k).hom.f 0 =
          (F.map ((singleToShift k g hg).f 0)).f 0 ≫
            (((genBic F).obj I).shiftFunctor₁XXIso 0 k k (zero_add k).symm 0).hom ≫
            (((genBic F).obj I).ιTotal (.up ℤ) k 0 k (add_zero k)) ≫
            (J.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv := by
        rw [HomologicalComplex₂.ιTotal_map_assoc, HomologicalComplex₂.ιTotal_map_assoc,
          hCSh, HomologicalComplex.id_f]
        refine congrArg (_ ≫ ·) ((id_comp _).trans ?_)
        exact HomologicalComplex₂.ι_totalShift₁Iso_hom_f ((genBic F).obj I) k 0 0 0
          (zero_add 0) k (zero_add k).symm k (zero_add k).symm
      refine (congrArg (_ ≫ ·) hTot).trans ?_
      have hFcomp : (F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).inv).f 0 ≫
          (F.map ((singleToShift k g hg).f 0)).f 0 =
          (F.map g).f 0 ≫
            (F.map (I.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv).f 0 := by
        refine (HomologicalComplex.comp_f _ _ 0).symm.trans ?_
        have hIn : (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).inv ≫
            (singleToShift k g hg).f 0 =
            g ≫ (I.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv :=
          (congrArg (_ ≫ ·) hs1).trans
            (Iso.inv_hom_id_assoc (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A) _)
        exact (congrArg (fun m => m.f 0)
          ((F.map_comp _ _).symm.trans ((congrArg F.map hIn).trans (F.map_comp _ _)))).trans
          (HomologicalComplex.comp_f _ _ 0)
      refine ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) hFcomp).trans (assoc _ _ _))).trans ?_
      refine congrArg ((F.map g).f 0 ≫ ·) ?_
      let tail := ((genBic F).obj I).ιTotal (.up ℤ) k 0 k (add_zero k) ≫
        (J.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv
      have hShGen : ∀ (k' : ℤ) (hk' : k' = 0 + k),
          (F.map (I.shiftFunctorObjXIso k 0 k' hk').inv).f 0 ≫
            (((genBic F).obj I).shiftFunctor₁XXIso 0 k k' hk' 0).hom =
          𝟙 ((F.obj (I.X k')).X 0) := by
        rintro _ rfl
        change (F.map (I.XIsoOfEq rfl).inv).f 0 ≫
          (((genBic F).obj I).shiftFunctor₁XXIso 0 k (0 + k) rfl 0).hom = _
        rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv, F.map_id, HomologicalComplex.id_f,
          HomologicalComplex₂.shiftFunctor₁XXIso_refl, Iso.refl_hom]
        exact id_comp _
      have hSh0 : (F.map (I.shiftFunctorObjXIso k 0 k (zero_add k).symm).inv).f 0 ≫
          (((genBic F).obj I).shiftFunctor₁XXIso 0 k k (zero_add k).symm 0).hom =
          𝟙 ((F.obj (I.X k)).X 0) := hShGen k (zero_add k).symm
      exact (assoc _ _ tail).symm.trans ((congrArg (· ≫ tail) hSh0).trans (id_comp tail))
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 A' n hn).eq_of_src _ _
  have hHoEq : ∀ (g : A ⟶ I.X k) (hg : g ≫ I.d k (k + 1) = 0),
      (hoMap (mkPlusHoMap 0 (-k) (singleToShift k g hg))).hom =
        (HomotopyCategory.quotient 𝒟 (.up ℤ)).map (singleToShift k (emb g) (hEmbD g hg)) := by
    intro g hg
    rw [← hChain g hg, Functor.map_comp, Functor.map_comp]
    rfl
  constructor
  · intro α₁ α₂ hEq
    obtain ⟨f₁, hf₁⟩ := (HomotopyCategory.quotient 𝒞 (.up ℤ)).map_surjective α₁.hom
    obtain ⟨f₂, hf₂⟩ := (HomotopyCategory.quotient 𝒞 (.up ℤ)).map_surjective α₂.hom
    obtain ⟨g₁, hg₁, rfl⟩ := singleToShift_surj k f₁
    obtain ⟨g₂, hg₂, rfl⟩ := singleToShift_surj k f₂
    have hgd : (g₁ - g₂) ≫ I.d k (k + 1) = 0 := by
      rw [Preadditive.sub_comp, hg₁, hg₂, sub_zero]
    let Q𝒞 := HomotopyCategory.quotient 𝒞 (.up ℤ)
    let Q𝒟 := HomotopyCategory.quotient 𝒟 (.up ℤ)
    have hQsub : Q𝒞.map (singleToShift k (g₁ - g₂) hgd) = α₁.hom - α₂.hom := by
      exact (congrArg Q𝒞.map (singleToShift_sub k g₁ g₂ hg₁ hg₂)).trans
        ((Functor.map_sub Q𝒞).trans (congrArg₂ (· - ·) hf₁ hf₂))
    have hα : α₁ - α₂ = mkPlusHoMap 0 (-k) (singleToShift k (g₁ - g₂) hgd) :=
      (HomotopyCategory.plus _).hom_ext hQsub.symm
    let _ := hα
    have hMap0 : (hoMap (mkPlusHoMap 0 (-k) (singleToShift k (g₁ - g₂) hgd))).hom = 0 := by
      have hEqH : (hoMap α₁).hom = (hoMap α₂).hom := congrArg InducedCategory.Hom.hom hEq
      change Q𝒟.map augTC ≫
        (genTotHo F).map (Q𝒞.map (singleToShift k (g₁ - g₂) hgd)) ≫ shIso.hom.hom = 0
      exact (congrArg (fun u => Q𝒟.map augTC ≫ u ≫ shIso.hom.hom)
          ((congrArg (genTotHo F).map hQsub).trans (Functor.map_sub (genTotHo F)))).trans
        ((congrArg (Q𝒟.map augTC ≫ ·) (Preadditive.sub_comp _ _ _)).trans
          ((Preadditive.comp_sub _ _ _).trans (sub_eq_zero.mpr hEqH)))
    rw [hHoEq] at hMap0
    obtain ⟨v, hv⟩ := (singleToShift_zero_iff k _ _).mp hMap0
    obtain ⟨u, hu⟩ := hAlgInj (g₁ - g₂) hgd ⟨v, hv⟩
    have h0 : Q𝒞.map (singleToShift k (g₁ - g₂) hgd) = 0 :=
      (singleToShift_zero_iff k _ _).mpr ⟨u, hu⟩
    exact (HomotopyCategory.plus _).hom_ext (sub_eq_zero.mp (hQsub.symm.trans h0))
  · intro β
    let Q𝒟 := HomotopyCategory.quotient 𝒟 (.up ℤ)
    obtain ⟨f', hf'⟩ := Q𝒟.map_surjective β.hom
    obtain ⟨z, hz, rfl⟩ := singleToShift_surj k f'
    obtain ⟨g, hg, v, hv⟩ := hAlgSurj z hz
    have hgz : (emb g - z) ≫ J.d k (k + 1) = 0 := by
      rw [Preadditive.sub_comp, hEmbD g hg, hz, sub_zero]
    have h0 : Q𝒟.map (singleToShift k (emb g - z) hgz) = 0 :=
      (singleToShift_zero_iff k (emb g - z) hgz).mpr
        ⟨-v, by rw [Preadditive.neg_comp, hv, neg_sub]⟩
    have h0' : Q𝒟.map (singleToShift k (emb g) (hEmbD g hg)) - Q𝒟.map (singleToShift k z hz) = 0 :=
      ((congrArg Q𝒟.map (singleToShift_sub k (emb g) z (hEmbD g hg) hz)).trans
        (Functor.map_sub Q𝒟)).symm.trans h0
    replace h0 := sub_eq_zero.mp h0'
    have hHomEq : (hoMap (mkPlusHoMap 0 (-k) (singleToShift k g hg))).hom = β.hom :=
      (hHoEq g hg).trans (h0.trans hf')
    exact ⟨mkPlusHoMap 0 (-k) (singleToShift k g hg),
      (HomotopyCategory.plus 𝒟).hom_ext hHomEq⟩

lemma phiPlus_map_single_bijective (A B : SimplicialSheaf G X)
    (hA : A.IsCartesian) (hB : B.IsCartesian) (k : ℤ) :
    Function.Bijective
      ((phiPlus (G := G) (X := X)).map :
        ((DerivedCategory.Plus.singleFunctor (SimplicialSheaf G X) 0).obj A ⟶
          ((DerivedCategory.Plus.singleFunctor (SimplicialSheaf G X) 0).obj B)⟦k⟧) → _) := by
  let _ := hB
  let B₀ := (CochainComplex.singleFunctor (SimplicialSheaf G X) 0).obj B
  obtain ⟨L, _, ιP, hιP⟩ :=
    CochainComplex.Plus.exists_quasiIso_injective ⟨B₀, ⟨0, inferInstance⟩⟩ 0
  let I : CochainComplex (SimplicialSheaf G X) ℤ :=
    ((InjectiveObject.ι (SimplicialSheaf G X)).mapCochainComplexPlus.obj L).obj
  have hIGE : I.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]; intro q hq
    exact (InjectiveObject.ι (SimplicialSheaf G X)).map_isZero
      (L.obj.isZero_of_isStrictlyGE 0 q hq)
  have hInjI : ∀ q, Injective (I.X q) := fun q => (L.obj.X q).property
  have hQι : QuasiIso (ιP.hom : B₀ ⟶ I) := hιP
  have hQα : QuasiIso (cAugChain A hA) := quasiIso_cAugChain A hA
  let emb : (A ⟶ I.X k) → (cartToRev A hA ⟶ ((totFunc (G := G) (X := X)).obj I).X k) := fun g =>
    cAug A hA ≫ (cFunc 0).map g ≫
      eqToHom (cComplex_X_pos (I.X k) (le_refl 0)).symm ≫
      ((cBic (G := G) (X := X)).obj I).ιTotal (.up ℤ) k 0 k (add_zero k)
  have hEmb : ∀ g : A ⟶ I.X k, emb g =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (cartToRev A hA)).inv ≫
        (cAugChain A hA).f 0 ≫ ((cComplexFunctor (G := G) (X := X)).map g).f 0 ≫
        ((cBic (G := G) (X := X)).obj I).ιTotal (.up ℤ) k 0 k (add_zero k) := fun g => by
    have hf0 : (cAugChain A hA).f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (cartToRev A hA)).hom ≫
          cAug A hA ≫ eqToHom (cComplex_X_pos A (le_refl 0)).symm := by
      dsimp only [cAugChain]; rw [dif_pos rfl]; exact id_comp _
    have hm0 : ((cComplexFunctor (G := G) (X := X)).map g).f 0 =
        eqToHom (cComplex_X_pos A (le_refl 0)) ≫ (cFunc 0).map g ≫
          eqToHom (cComplex_X_pos (I.X k) (le_refl 0)).symm := by
      change cComplexMapF g 0 = _; dsimp only [cComplexMapF]; exact dif_pos (le_refl 0)
    have hCancel : ∀ {𝒞₀ : Type (u + 1)} [Category.{u} 𝒞₀] {X₁ X₂ X₃ X₄ X₅ X₆ : 𝒞₀}
        (e : X₂ ≅ X₁) (a : X₁ ⟶ X₃) (h₃₄ : X₄ = X₃) (b : X₃ ⟶ X₅) (c : X₅ ⟶ X₆)
        (u : X₂ ⟶ X₄) (hu : u = e.hom ≫ a ≫ eqToHom h₃₄.symm)
        (v : X₄ ⟶ X₅) (hv : v = eqToHom h₃₄ ≫ b),
        a ≫ b ≫ c = e.inv ≫ u ≫ v ≫ c := by
      rintro 𝒞₀ _ X₁ X₂ X₃ _ X₅ X₆ e a rfl b c _ rfl _ rfl; simp
    have hRes := hCancel (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (cartToRev A hA))
      (cAug A hA) (cComplex_X_pos A (le_refl 0))
      ((cFunc 0).map g ≫ eqToHom (cComplex_X_pos (I.X k) (le_refl 0)).symm)
      (((cBic (G := G) (X := X)).obj I).ιTotal (.up ℤ) k 0 k (add_zero k))
      ((cAugChain A hA).f 0) hf0 (((cComplexFunctor (G := G) (X := X)).map g).f 0) hm0
    exact (congrArg (cAug A hA ≫ ·) (assoc _ _ _).symm).trans hRes
  have hEmbD : ∀ g : A ⟶ I.X k, g ≫ I.d k (k + 1) = 0 →
      emb g ≫ ((totFunc (G := G) (X := X)).obj I).d k (k + 1) = 0 := fun g hg => by
    let K := (cBic (G := G) (X := X)).obj I
    have hD : K.ιTotal (.up ℤ) k 0 k (add_zero k) ≫ (K.total (.up ℤ)).d k (k + 1) =
        ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (k, 0) •
          ((K.d k (k + 1)).f 0 ≫ K.ιTotal (.up ℤ) (k + 1) 0 (k + 1) (add_zero _)) +
        ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (k, 0) •
          ((K.X k).d 0 1 ≫ K.ιTotal (.up ℤ) k 1 (k + 1) (rfl)) := by
      rw [HomologicalComplex₂.total_d, comp_add, HomologicalComplex₂.ι_D₁,
        HomologicalComplex₂.ι_D₂,
        K.d₁_eq (.up ℤ) (show k + 1 = k + 1 from rfl) 0 (k + 1) (add_zero _),
        K.d₂_eq (.up ℤ) k (show (0 : ℤ) + 1 = 1 by omega) (k + 1) rfl]
    let ec := eqToHom (cComplex_X_pos (I.X k) (le_refl 0)).symm
    have h1 : ((cFunc 0).map g ≫ ec) ≫ (K.d k (k + 1)).f 0 = 0 := by
      have hd1 : ec ≫ (K.d k (k + 1)).f 0 = (cFunc 0).map (I.d k (k + 1)) ≫
          eqToHom (cComplex_X_pos (I.X (k + 1)) (le_refl 0)).symm := by
        have h' : cComplexMapF (I.d k (k + 1)) 0 =
            eqToHom (cComplex_X_pos (I.X k) (le_refl 0)) ≫ (cFunc 0).map (I.d k (k + 1)) ≫
              eqToHom (cComplex_X_pos (I.X (k + 1)) (le_refl 0)).symm := by
          dsimp only [cComplexMapF]; exact dif_pos (le_refl 0)
        exact (congrArg (ec ≫ ·) h').trans ((eqToHom_trans_assoc _ _ _).trans (id_comp _))
      refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) hd1).trans ?_)
      refine (assoc _ _ _).symm.trans ?_
      have hgm : (cFunc 0).map g ≫ (cFunc 0).map (I.d k (k + 1)) = 0 :=
        ((cFunc 0).map_comp _ _).symm.trans ((congrArg (cFunc 0).map hg).trans
          ((cFunc 0).map_zero _ _))
      exact (congrArg (· ≫ _) hgm).trans zero_comp
    have h2 : (cAug A hA ≫ (cFunc 0).map g ≫ ec) ≫ (K.X k).d 0 1 = 0 := by
      have hd2 : ec ≫ ((cComplexFunctor (G := G) (X := X)).obj (I.X k)).d 0 1 =
          (cDiff 0).app (I.X k) ≫
            eqToHom (cComplex_X_pos (I.X k) (show (0 : ℤ) ≤ 1 by omega)).symm :=
        (congrArg (ec ≫ ·) (cComplex_d_pos (I.X k) (le_refl 0) rfl)).trans
          ((eqToHom_trans_assoc _ _ _).trans (id_comp _))
      refine ((assoc _ _ _).trans (congrArg (_ ≫ ·) ((assoc _ _ _).trans
        (congrArg (_ ≫ ·) hd2)))).trans ?_
      rw [← assoc ((cFunc 0).map g), (cDiff 0).naturality,
        ← assoc (cAug A hA), ← assoc (cAug A hA), cAug_cDiff, zero_comp, zero_comp]; rfl
    let pfx : cartToRev A hA ⟶ (K.X k).X 0 := cAug A hA ≫ (cFunc 0).map g ≫ ec
    have hEmb' : emb g = pfx ≫ K.ιTotal (.up ℤ) k 0 k (add_zero k) :=
      ((assoc (cAug A hA) _ _).trans
        (congrArg (cAug A hA ≫ ·) (assoc ((cFunc 0).map g) ec _))).symm
    have ht1 : pfx ≫ (K.d k (k + 1)).f 0 ≫ K.ιTotal (.up ℤ) (k + 1) 0 (k + 1) (add_zero _) = 0 := by
      have hp1 : pfx ≫ (K.d k (k + 1)).f 0 = 0 :=
        (assoc (cAug A hA) ((cFunc 0).map g ≫ ec) _).trans
          ((congrArg (cAug A hA ≫ ·) h1).trans comp_zero)
      exact (assoc pfx _ _).symm.trans ((congrArg (· ≫ _) hp1).trans zero_comp)
    have ht2 : pfx ≫ (K.X k).d 0 1 ≫ K.ιTotal (.up ℤ) k 1 (k + 1) rfl = 0 :=
      (assoc pfx _ _).symm.trans ((congrArg (· ≫ _) h2).trans zero_comp)
    refine (congrArg (· ≫ (K.total (.up ℤ)).d k (k + 1)) hEmb').trans ?_
    refine ((assoc pfx _ _).trans (congrArg (pfx ≫ ·) hD)).trans ?_
    rw [Preadditive.comp_add, Linear.comp_units_smul, Linear.comp_units_smul,
      ht1, ht2, smul_zero, smul_zero, add_zero]; rfl
  obtain ⟨hAlgInj, hAlgSurj⟩ := aug_tot_cocycle_bijective A hA I hInjI k
  exact genPhiPlus_map_single_bijective (cComplexFunctor (G := G) (X := X))
    totFunc_isStrictlyGE totFunc_exactAt_of_acyclic A B (cartToRev A hA) (cAugChain A hA)
    I ιP.hom hInjI (totFunc_X_injective I 0 hInjI) k emb hEmb hEmbD hAlgInj hAlgSurj

end DerivedEquiv

section DerivedEquiv

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-! ### Weak Serre 5-lemma, triangulated restriction `phi`, devissage, and `OMA.solution` -/

lemma isCartesian_sim_of_iso {A₁ A₂ : SimplicialSheaf G X} (e : A₁ ≅ A₂)
    (h₁ : A₁.IsCartesian) : A₂.IsCartesian := fun n m α => by
  let en := (evalPlus (G := G) (X := X) n).mapIso e
  let em := (evalPlus (G := G) (X := X) m).mapIso e
  have hInv : e.inv.app n ≫ e.hom.app n = 𝟙 _ := en.inv_hom_id
  have hNat : A₂.map α = (actionPullback G X α).map (e.inv.app n) ≫ A₁.map α ≫ e.hom.app m := by
    rw [← e.hom.naturality α, ← assoc, ← CategoryTheory.Functor.map_comp, hInv,
      CategoryTheory.Functor.map_id, id_comp]
  have := h₁ α
  have : IsIso (e.inv.app n) := inferInstanceAs (IsIso en.inv)
  rw [hNat]
  exact IsIso.comp_isIso' ((actionPullback G X α).map_isIso (e.inv.app n))
    (IsIso.comp_isIso' inferInstance (inferInstanceAs (IsIso em.hom)))

lemma isCartesian_rev_of_iso {B₁ B₂ : RevSimplicialSheaf G X} (e : B₁ ≅ B₂)
    (h₁ : B₁.IsCartesian) : B₂.IsCartesian := fun n m α => by
  let en := (evalRev (G := G) (X := X) n).mapIso e
  let em := (evalRev (G := G) (X := X) m).mapIso e
  have hInv : e.inv.app m ≫ e.hom.app m = 𝟙 _ := em.inv_hom_id
  have hNat : B₂.map α = e.inv.app m ≫ B₁.map α ≫ (actionPullback G X α).map (e.hom.app n) := by
    rw [← e.hom.naturality α, ← assoc, hInv, id_comp]
  have := h₁ α
  have : IsIso (e.hom.app n) := inferInstanceAs (IsIso en.hom)
  rw [hNat]
  exact IsIso.comp_isIso' (inferInstanceAs (IsIso em.inv))
    (IsIso.comp_isIso' inferInstance ((actionPullback G X α).map_isIso (e.hom.app n)))

lemma isCartesian_sim_of_isZero {A : SimplicialSheaf G X} (hA : IsZero A) :
    A.IsCartesian := fun n m α => by
  have hn : IsZero ((actionPullback G X α).obj (A.obj n)) :=
    (actionPullback G X α).map_isZero ((evalPlus (G := G) (X := X) n).map_isZero hA)
  have hm : IsZero (A.obj m) := (evalPlus (G := G) (X := X) m).map_isZero hA
  exact ⟨⟨0, hn.eq_of_src _ _, hm.eq_of_src _ _⟩⟩

lemma isCartesian_rev_of_isZero {B : RevSimplicialSheaf G X} (hB : IsZero B) :
    B.IsCartesian := fun n m α => by
  have hn : IsZero ((actionPullback G X α).obj (B.obj n)) :=
    (actionPullback G X α).map_isZero ((evalRev (G := G) (X := X) n).map_isZero hB)
  have hm : IsZero (B.obj m) := (evalRev (G := G) (X := X) m).map_isZero hB
  exact ⟨⟨0, hm.eq_of_src _ _, hn.eq_of_src _ _⟩⟩

lemma isCartesian_sim_five {A₀ A₁ A₂ A₃ A₄ : SimplicialSheaf G X}
    (f₀ : A₀ ⟶ A₁) (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃) (f₃ : A₃ ⟶ A₄)
    (h01 : f₀ ≫ f₁ = 0) (h12 : f₁ ≫ f₂ = 0) (h23 : f₂ ≫ f₃ = 0)
    (e₁ : (ShortComplex.mk f₀ f₁ h01).Exact)
    (e₂ : (ShortComplex.mk f₁ f₂ h12).Exact)
    (e₃ : (ShortComplex.mk f₂ f₃ h23).Exact)
    (c₀ : A₀.IsCartesian) (c₁ : A₁.IsCartesian) (c₃ : A₃.IsCartesian) (c₄ : A₄.IsCartesian) :
    A₂.IsCartesian := fun n m α => by
  let F₁ : SimplicialSheaf G X ⥤ LevelSheaf G X m := evalPlus n ⋙ actionPullback G X α
  let F₂ : SimplicialSheaf G X ⥤ LevelSheaf G X m := evalPlus m
  let R₁ : ComposableArrows (LevelSheaf G X m) 4 :=
    ComposableArrows.mk₄ (F₁.map f₀) (F₁.map f₁) (F₁.map f₂) (F₁.map f₃)
  let R₂ : ComposableArrows (LevelSheaf G X m) 4 :=
    ComposableArrows.mk₄ (F₂.map f₀) (F₂.map f₁) (F₂.map f₂) (F₂.map f₃)
  have hR₁ : R₁.Exact := ComposableArrows.exact_of_δ₀ (e₁.map F₁).exact_toComposableArrows
    (ComposableArrows.exact_of_δ₀ (e₂.map F₁).exact_toComposableArrows
      (e₃.map F₁).exact_toComposableArrows)
  have hR₂ : R₂.Exact := ComposableArrows.exact_of_δ₀ (e₁.map F₂).exact_toComposableArrows
    (ComposableArrows.exact_of_δ₀ (e₂.map F₂).exact_toComposableArrows
      (e₃.map F₂).exact_toComposableArrows)
  let φ : R₁ ⟶ R₂ := ComposableArrows.homMk₄ (A₀.map α) (A₁.map α) (A₂.map α) (A₃.map α)
    (A₄.map α) (f₀.naturality α) (f₁.naturality α) (f₂.naturality α) (f₃.naturality α)
  have h0 : Epi (A₀.map α) := by have := c₀ α; infer_instance
  have h4 : Mono (A₄.map α) := by have := c₄ α; infer_instance
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono hR₁ hR₂ φ h0 (c₁ α) (c₃ α) h4

lemma isCartesian_rev_five {B₀ B₁ B₂ B₃ B₄ : RevSimplicialSheaf G X}
    (f₀ : B₀ ⟶ B₁) (f₁ : B₁ ⟶ B₂) (f₂ : B₂ ⟶ B₃) (f₃ : B₃ ⟶ B₄)
    (h01 : f₀ ≫ f₁ = 0) (h12 : f₁ ≫ f₂ = 0) (h23 : f₂ ≫ f₃ = 0)
    (e₁ : (ShortComplex.mk f₀ f₁ h01).Exact)
    (e₂ : (ShortComplex.mk f₁ f₂ h12).Exact)
    (e₃ : (ShortComplex.mk f₂ f₃ h23).Exact)
    (c₀ : B₀.IsCartesian) (c₁ : B₁.IsCartesian) (c₃ : B₃.IsCartesian) (c₄ : B₄.IsCartesian) :
    B₂.IsCartesian := fun n m α => by
  let F₁ : RevSimplicialSheaf G X ⥤ LevelSheaf G X m := evalRev m
  let F₂ : RevSimplicialSheaf G X ⥤ LevelSheaf G X m := evalRev n ⋙ actionPullback G X α
  let R₁ : ComposableArrows (LevelSheaf G X m) 4 :=
    ComposableArrows.mk₄ (F₁.map f₀) (F₁.map f₁) (F₁.map f₂) (F₁.map f₃)
  let R₂ : ComposableArrows (LevelSheaf G X m) 4 :=
    ComposableArrows.mk₄ (F₂.map f₀) (F₂.map f₁) (F₂.map f₂) (F₂.map f₃)
  have hR₁ : R₁.Exact := ComposableArrows.exact_of_δ₀ (e₁.map F₁).exact_toComposableArrows
    (ComposableArrows.exact_of_δ₀ (e₂.map F₁).exact_toComposableArrows
      (e₃.map F₁).exact_toComposableArrows)
  have hR₂ : R₂.Exact := ComposableArrows.exact_of_δ₀ (e₁.map F₂).exact_toComposableArrows
    (ComposableArrows.exact_of_δ₀ (e₂.map F₂).exact_toComposableArrows
      (e₃.map F₂).exact_toComposableArrows)
  let φ : R₁ ⟶ R₂ := ComposableArrows.homMk₄ (B₀.map α) (B₁.map α) (B₂.map α) (B₃.map α)
    (B₄.map α) (f₀.naturality α) (f₁.naturality α) (f₂.naturality α)
    (f₃.naturality α)
  have h0 : Epi (B₀.map α) := by have := c₀ α; infer_instance
  have h4 : Mono (B₄.map α) := by have := c₄ α; infer_instance
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono hR₁ hR₂ φ h0 (c₁ α) (c₃ α) h4

lemma isCartesian_sim_of_distTriang
    (T : Triangle (DerivedCategory (SimplicialSheaf G X)))
    (hT : T ∈ distTriang (DerivedCategory (SimplicialSheaf G X)))
    (h₁ : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj T.obj₁).IsCartesian)
    (h₃ : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj T.obj₃).IsCartesian)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor _ i).obj T.obj₂).IsCartesian := by
  let H := DerivedCategory.homologyFunctor (SimplicialSheaf G X) 0
  exact isCartesian_sim_five
    (H.homologySequenceδ T (i - 1) i (by omega))
    ((H.shift i).map T.mor₁)
    ((H.shift i).map T.mor₂)
    (H.homologySequenceδ T i (i + 1) rfl)
    (H.homologySequenceδ_comp T hT (i - 1) i (by omega))
    (H.homologySequence_comp T hT i)
    (H.comp_homologySequenceδ T hT i (i + 1) rfl)
    (H.homologySequence_exact₁ T hT (i - 1) i (by omega))
    (H.homologySequence_exact₂ T hT i)
    (H.homologySequence_exact₃ T hT i (i + 1) rfl)
    (h₃ (i - 1)) (h₁ i) (h₃ i) (h₁ (i + 1))

lemma isCartesian_rev_of_distTriang
    (T : Triangle (DerivedCategory (RevSimplicialSheaf G X)))
    (hT : T ∈ distTriang (DerivedCategory (RevSimplicialSheaf G X)))
    (h₁ : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj T.obj₁).IsCartesian)
    (h₃ : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj T.obj₃).IsCartesian)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor _ i).obj T.obj₂).IsCartesian := by
  let H := DerivedCategory.homologyFunctor (RevSimplicialSheaf G X) 0
  exact isCartesian_rev_five
    (H.homologySequenceδ T (i - 1) i (by omega))
    ((H.shift i).map T.mor₁)
    ((H.shift i).map T.mor₂)
    (H.homologySequenceδ T i (i + 1) rfl)
    (H.homologySequenceδ_comp T hT (i - 1) i (by omega))
    (H.homologySequence_comp T hT i)
    (H.comp_homologySequenceδ T hT i (i + 1) rfl)
    (H.homologySequence_exact₁ T hT (i - 1) i (by omega))
    (H.homologySequence_exact₂ T hT i)
    (H.homologySequence_exact₃ T hT i (i + 1) rfl)
    (h₃ (i - 1)) (h₁ i) (h₃ i) (h₁ (i + 1))

instance instIsClosedUnderIsoIsEquivariant : (isEquivariant G X).IsClosedUnderIsomorphisms where
  of_iso e h₁ i := isCartesian_sim_of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso (DerivedCategory.Bounded.ι.mapIso e)) (h₁ i)

instance instIsClosedUnderIsoIsRevEquivariant :
    (isRevEquivariant G X).IsClosedUnderIsomorphisms where
  of_iso e h₁ i := isCartesian_rev_of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso (DerivedCategory.Bounded.ι.mapIso e)) (h₁ i)

instance instIsTriangulatedIsEquivariant : (isEquivariant G X).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun i =>
    isCartesian_sim_of_isZero
      ((DerivedCategory.homologyFunctor _ i).map_isZero
        (DerivedCategory.Bounded.ι.map_isZero (isZero_zero _)))⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ i =>
    isCartesian_sim_of_distTriang (DerivedCategory.Bounded.ι.mapTriangle.obj T) hT h₁ h₃ i

instance instIsTriangulatedIsRevEquivariant : (isRevEquivariant G X).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun i =>
    isCartesian_rev_of_isZero
      ((DerivedCategory.homologyFunctor _ i).map_isZero
        (DerivedCategory.Bounded.ι.map_isZero (isZero_zero _)))⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ i =>
    isCartesian_rev_of_distTriang (DerivedCategory.Bounded.ι.mapTriangle.obj T) hT h₁ h₃ i

lemma homology_single_isCartesian_sim (A : SimplicialSheaf G X) (hA : A.IsCartesian)
    (n i : ℤ) :
    ((DerivedCategory.homologyFunctor _ i).obj
      ((DerivedCategory.singleFunctor (SimplicialSheaf G X) n).obj A)).IsCartesian := by
  by_cases h : i = n
  · subst h
    exact isCartesian_sim_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (SimplicialSheaf G X) i).app A).symm hA
  · by_cases hlt : i < n
    · exact isCartesian_sim_of_isZero
        (((DerivedCategory.singleFunctor _ n).obj A).isZero_of_isGE n i hlt)
    · exact isCartesian_sim_of_isZero
        (((DerivedCategory.singleFunctor _ n).obj A).isZero_of_isLE n i (by omega))

lemma homology_single_isCartesian_rev (B : RevSimplicialSheaf G X) (hB : B.IsCartesian)
    (n i : ℤ) :
    ((DerivedCategory.homologyFunctor _ i).obj
      ((DerivedCategory.singleFunctor (RevSimplicialSheaf G X) n).obj B)).IsCartesian := by
  by_cases h : i = n
  · subst h
    exact isCartesian_rev_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (RevSimplicialSheaf G X) i).app B).symm
        hB
  · by_cases hlt : i < n
    · exact isCartesian_rev_of_isZero
        (((DerivedCategory.singleFunctor _ n).obj B).isZero_of_isGE n i hlt)
    · exact isCartesian_rev_of_isZero
        (((DerivedCategory.singleFunctor _ n).obj B).isZero_of_isLE n i (by omega))

noncomputable def eqSingle (n : ℤ) (A : SimplicialSheaf G X) (hA : A.IsCartesian) :
    EquivDerivedCategory G X :=
  ⟨⟨(DerivedCategory.singleFunctor (SimplicialSheaf G X) n).obj A,
      ⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩⟩,
    homology_single_isCartesian_sim A hA n⟩

noncomputable def revSingle (n : ℤ) (B : RevSimplicialSheaf G X) (hB : B.IsCartesian) :
    RevEquivDerivedCategory G X :=
  ⟨⟨(DerivedCategory.singleFunctor (RevSimplicialSheaf G X) n).obj B,
      ⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩⟩,
    homology_single_isCartesian_rev B hB n⟩

lemma derived_isZero_of_homology {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
    [HasDerivedCategory 𝒞] (K : DerivedCategory 𝒞)
    (h : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor 𝒞 i).obj K)) : IsZero K := by
  have hIso : IsIso (0 : (0 : DerivedCategory 𝒞) ⟶ K) := by
    rw [DerivedCategory.isIso_iff]; intro i
    exact ⟨⟨0, ((DerivedCategory.homologyFunctor 𝒞 i).map_isZero (isZero_zero _)).eq_of_src _ _,
      (h i).eq_of_src _ _⟩⟩
  exact IsZero.of_iso (isZero_zero _) (asIso (0 : (0 : DerivedCategory 𝒞) ⟶ K)).symm

/-- Amplitude induction on `EquivDerivedCategory G X`. -/
lemma equiv_induction (P : EquivDerivedCategory G X → Prop)
    (hZero : ∀ K, IsZero K → P K)
    (hIso : ∀ {K₁ K₂}, (K₁ ≅ K₂) → P K₁ → P K₂)
    (hSingle : ∀ (n : ℤ) (A : SimplicialSheaf G X) (hA : A.IsCartesian), P (eqSingle n A hA))
    (hExt : ∀ (T : Triangle (EquivDerivedCategory G X)),
      T ∈ distTriang (EquivDerivedCategory G X) → P T.obj₁ → P T.obj₃ → P T.obj₂)
    (K : EquivDerivedCategory G X) : P K := by
  have hMain : ∀ (d : ℕ) (K : EquivDerivedCategory G X) (a b : ℤ),
      b - a < d → K.obj.obj.IsGE a → K.obj.obj.IsLE b → P K := by
    intro d
    induction d with
    | zero =>
        intro K a b hba hGE hLE
        refine hZero K ?_
        have hZK : IsZero K.obj.obj := derived_isZero_of_homology K.obj.obj fun i => by
          by_cases hi : i < a
          · exact K.obj.obj.isZero_of_isGE a i hi
          · exact K.obj.obj.isZero_of_isLE b i (by omega)
        rw [IsZero.iff_id_eq_zero]; ext; exact hZK.eq_of_src _ _
    | succ d ih =>
        intro K a b hba hGE hLE
        by_cases hlt : b < a
        · refine hZero K ?_
          have hZK : IsZero K.obj.obj := derived_isZero_of_homology K.obj.obj fun i => by
            by_cases hi : i < a
            · exact K.obj.obj.isZero_of_isGE a i hi
            · exact K.obj.obj.isZero_of_isLE b i (by omega)
          rw [IsZero.iff_id_eq_zero]; ext; exact hZK.eq_of_src _ _
        · by_cases heq : a = b
          · subst heq
            obtain ⟨A, ⟨e⟩⟩ :=
              DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K.obj.obj a
            have hA : A.IsCartesian := isCartesian_sim_of_iso
              (((DerivedCategory.homologyFunctor _ a).mapIso e) ≪≫
                (DerivedCategory.singleFunctorCompHomologyFunctorIso _ a).app A) (K.property a)
            exact hIso ((isEquivariant G X).isoMk (DerivedCategory.TStructure.t.bounded.isoMk
              e.symm)) (hSingle a A hA)
          · obtain ⟨U, V, hU_le', hV_ge', f, g, w, hT⟩ :=
              DerivedCategory.TStructure.t.exists_triangle K.obj.obj (b - 1) b (by omega)
            have hU_le : U.IsLE (b - 1) := ⟨hU_le'⟩
            have hV_ge : V.IsGE b := ⟨hV_ge'⟩
            let H := DerivedCategory.homologyFunctor (SimplicialSheaf G X) 0
            let T₀ := Triangle.mk f g w
            have hU_ge : U.IsGE a := by
              rw [DerivedCategory.isGE_iff]; intro i hi
              exact (H.homologySequence_exact₁ T₀ hT (i - 1) i (by omega)).isZero_of_both_zeros
                ((V.isZero_of_isGE b (i - 1) (by omega)).eq_of_src _ _)
                ((K.obj.obj.isZero_of_isGE a i hi).eq_of_tgt _ _)
            have hV_le : V.IsLE b := by
              rw [DerivedCategory.isLE_iff]; intro i hi
              exact (H.homologySequence_exact₃ T₀ hT i (i + 1) rfl).isZero_of_both_zeros
                ((K.obj.obj.isZero_of_isLE b i hi).eq_of_src _ _)
                ((U.isZero_of_isLE (b - 1) (i + 1) (by omega)).eq_of_tgt _ _)
            have hUCart : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj U).IsCartesian :=
              fun i => by
                by_cases hib : i < b
                · have hE1 := H.homologySequence_exact₁ T₀ hT (i - 1) i (by omega)
                  have hE2 := H.homologySequence_exact₂ T₀ hT i
                  have : Mono ((H.shift i).map f) :=
                    (ShortComplex.exact_iff_mono _
                      ((V.isZero_of_isGE b (i - 1) (by omega)).eq_of_src _ _)).mp hE1
                  have : Epi ((H.shift i).map f) :=
                    (ShortComplex.exact_iff_epi _
                      ((V.isZero_of_isGE b i hib).eq_of_tgt _ _)).mp hE2
                  have hIf : IsIso ((H.shift i).map f) := isIso_of_mono_of_epi _
                  exact isCartesian_sim_of_iso (@asIso _ _ _ _ _ hIf).symm (K.property i)
                · exact isCartesian_sim_of_isZero (U.isZero_of_isLE (b - 1) i (by omega))
            have hVCart : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj V).IsCartesian :=
              fun i => by
                by_cases hib : b ≤ i
                · have hE2 := H.homologySequence_exact₂ T₀ hT i
                  have hE3 := H.homologySequence_exact₃ T₀ hT i (i + 1) rfl
                  have : Mono ((H.shift i).map g) :=
                    (ShortComplex.exact_iff_mono _
                      ((U.isZero_of_isLE (b - 1) i (by omega)).eq_of_src _ _)).mp hE2
                  have : Epi ((H.shift i).map g) :=
                    (ShortComplex.exact_iff_epi _
                      ((U.isZero_of_isLE (b - 1) (i + 1) (by omega)).eq_of_tgt _ _)).mp hE3
                  have hIg : IsIso ((H.shift i).map g) := isIso_of_mono_of_epi _
                  exact isCartesian_sim_of_iso (@asIso _ _ _ _ _ hIg) (K.property i)
                · exact isCartesian_sim_of_isZero (V.isZero_of_isGE b i (by omega))
            let Ueq : EquivDerivedCategory G X :=
              ⟨⟨U, ⟨⟨a, hU_ge⟩, ⟨b - 1, hU_le⟩⟩⟩, hUCart⟩
            let Veq : EquivDerivedCategory G X :=
              ⟨⟨V, ⟨⟨b, hV_ge⟩, ⟨b, hV_le⟩⟩⟩, hVCart⟩
            let ι₁ := (isEquivariant G X).ι
            let ι₂ := (DerivedCategory.TStructure.t.bounded : ObjectProperty (DerivedCategory
              (SimplicialSheaf G X))).ι
            let wB : Veq.obj ⟶ (Ueq.obj)⟦(1 : ℤ)⟧ :=
              ObjectProperty.homMk (w ≫ (ι₂.commShiftIso (1 : ℤ)).inv.app Ueq.obj)
            let Teq : Triangle (EquivDerivedCategory G X) :=
              Triangle.mk (ObjectProperty.homMk (ObjectProperty.homMk f))
                (ObjectProperty.homMk (ObjectProperty.homMk g))
                (ObjectProperty.homMk (wB ≫ (ι₁.commShiftIso (1 : ℤ)).inv.app Ueq))
            have hTeq : Teq ∈ distTriang (EquivDerivedCategory G X) := by
              change ι₂.mapTriangle.obj (ι₁.mapTriangle.obj Teq) ∈ distTriang _
              refine isomorphic_distinguished _ hT _
                (Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
                  (by exact (comp_id f).trans (id_comp f).symm)
                  (by exact (comp_id g).trans (id_comp g).symm) ?_)
              have h1 : ι₁.map Teq.mor₃ ≫ (ι₁.commShiftIso (1 : ℤ)).hom.app Ueq = wB :=
                (assoc wB _ _).trans ((congrArg (wB ≫ ·)
                  (Iso.inv_hom_id_app (ι₁.commShiftIso (1 : ℤ)) Ueq)).trans (comp_id wB))
              have h2 : ι₂.map wB ≫ (ι₂.commShiftIso (1 : ℤ)).hom.app Ueq.obj = w :=
                (assoc w _ _).trans ((congrArg (w ≫ ·)
                  (Iso.inv_hom_id_app (ι₂.commShiftIso (1 : ℤ)) Ueq.obj)).trans (comp_id w))
              have h3 : (ι₂.mapTriangle.obj (ι₁.mapTriangle.obj Teq)).mor₃ = w :=
                (congrArg (fun u => ι₂.map u ≫ (ι₂.commShiftIso (1 : ℤ)).hom.app Ueq.obj)
                  h1).trans h2
              exact ((congrArg (_ ≫ ·) ((shiftFunctor _ (1 : ℤ)).map_id U)).trans
                (comp_id _)).trans (h3.trans (id_comp w).symm)
            have hPV : P Veq := by
              obtain ⟨A, ⟨e⟩⟩ :=
                DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE V b
              have hA : A.IsCartesian := isCartesian_sim_of_iso
                (((DerivedCategory.homologyFunctor _ b).mapIso e) ≪≫
                  (DerivedCategory.singleFunctorCompHomologyFunctorIso _ b).app A) (hVCart b)
              exact hIso ((isEquivariant G X).isoMk (DerivedCategory.TStructure.t.bounded.isoMk
                e.symm)) (hSingle b A hA)
            exact hExt Teq hTeq (ih Ueq a (b - 1) (by omega) hU_ge hU_le) hPV
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := K.obj.property
  exact hMain (b - a + 1).toNat K a b (by omega) ha hb

/-- Amplitude induction on `RevEquivDerivedCategory G X`. -/
lemma revEquiv_induction (P : RevEquivDerivedCategory G X → Prop)
    (hZero : ∀ K, IsZero K → P K)
    (hIso : ∀ {K₁ K₂}, (K₁ ≅ K₂) → P K₁ → P K₂)
    (hSingle : ∀ (n : ℤ) (B : RevSimplicialSheaf G X) (hB : B.IsCartesian), P (revSingle n B hB))
    (hExt : ∀ (T : Triangle (RevEquivDerivedCategory G X)),
      T ∈ distTriang (RevEquivDerivedCategory G X) → P T.obj₁ → P T.obj₃ → P T.obj₂)
    (K : RevEquivDerivedCategory G X) : P K := by
  have hMain : ∀ (d : ℕ) (K : RevEquivDerivedCategory G X) (a b : ℤ),
      b - a < d → K.obj.obj.IsGE a → K.obj.obj.IsLE b → P K := by
    intro d
    induction d with
    | zero =>
        intro K a b _ hGE hLE
        refine hZero K ?_
        have hZK : IsZero K.obj.obj := derived_isZero_of_homology K.obj.obj fun i => by
          by_cases hi : i < a
          · exact K.obj.obj.isZero_of_isGE a i hi
          · exact K.obj.obj.isZero_of_isLE b i (by omega)
        rw [IsZero.iff_id_eq_zero]; ext; exact hZK.eq_of_src _ _
    | succ d ih =>
        intro K a b hba hGE hLE
        by_cases hlt : b < a
        · refine hZero K ?_
          have hZK : IsZero K.obj.obj := derived_isZero_of_homology K.obj.obj fun i => by
            by_cases hi : i < a
            · exact K.obj.obj.isZero_of_isGE a i hi
            · exact K.obj.obj.isZero_of_isLE b i (by omega)
          rw [IsZero.iff_id_eq_zero]; ext; exact hZK.eq_of_src _ _
        · by_cases heq : a = b
          · subst heq
            obtain ⟨B, ⟨e⟩⟩ :=
              DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K.obj.obj a
            have hB : B.IsCartesian := isCartesian_rev_of_iso
              (((DerivedCategory.homologyFunctor _ a).mapIso e) ≪≫
                (DerivedCategory.singleFunctorCompHomologyFunctorIso _ a).app B) (K.property a)
            exact hIso ((isRevEquivariant G X).isoMk (DerivedCategory.TStructure.t.bounded.isoMk
              e.symm)) (hSingle a B hB)
          · obtain ⟨U, V, hU_le', hV_ge', f, g, w, hT⟩ :=
              DerivedCategory.TStructure.t.exists_triangle K.obj.obj (b - 1) b (by omega)
            have hU_le : U.IsLE (b - 1) := ⟨hU_le'⟩
            have hV_ge : V.IsGE b := ⟨hV_ge'⟩
            let H := DerivedCategory.homologyFunctor (RevSimplicialSheaf G X) 0
            let T₀ := Triangle.mk f g w
            have hU_ge : U.IsGE a := by
              rw [DerivedCategory.isGE_iff]; intro i hi
              exact (H.homologySequence_exact₁ T₀ hT (i - 1) i (by omega)).isZero_of_both_zeros
                ((V.isZero_of_isGE b (i - 1) (by omega)).eq_of_src _ _)
                ((K.obj.obj.isZero_of_isGE a i hi).eq_of_tgt _ _)
            have hV_le : V.IsLE b := by
              rw [DerivedCategory.isLE_iff]; intro i hi
              exact (H.homologySequence_exact₃ T₀ hT i (i + 1) rfl).isZero_of_both_zeros
                ((K.obj.obj.isZero_of_isLE b i hi).eq_of_src _ _)
                ((U.isZero_of_isLE (b - 1) (i + 1) (by omega)).eq_of_tgt _ _)
            have hUCart : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj U).IsCartesian :=
              fun i => by
                by_cases hib : i < b
                · have hE1 := H.homologySequence_exact₁ T₀ hT (i - 1) i (by omega)
                  have hE2 := H.homologySequence_exact₂ T₀ hT i
                  have : Mono ((H.shift i).map f) :=
                    (ShortComplex.exact_iff_mono _
                      ((V.isZero_of_isGE b (i - 1) (by omega)).eq_of_src _ _)).mp hE1
                  have : Epi ((H.shift i).map f) :=
                    (ShortComplex.exact_iff_epi _
                      ((V.isZero_of_isGE b i hib).eq_of_tgt _ _)).mp hE2
                  have hIf : IsIso ((H.shift i).map f) := isIso_of_mono_of_epi _
                  exact isCartesian_rev_of_iso (@asIso _ _ _ _ _ hIf).symm (K.property i)
                · exact isCartesian_rev_of_isZero (U.isZero_of_isLE (b - 1) i (by omega))
            have hVCart : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj V).IsCartesian :=
              fun i => by
                by_cases hib : b ≤ i
                · have hE2 := H.homologySequence_exact₂ T₀ hT i
                  have hE3 := H.homologySequence_exact₃ T₀ hT i (i + 1) rfl
                  have : Mono ((H.shift i).map g) :=
                    (ShortComplex.exact_iff_mono _
                      ((U.isZero_of_isLE (b - 1) i (by omega)).eq_of_src _ _)).mp hE2
                  have : Epi ((H.shift i).map g) :=
                    (ShortComplex.exact_iff_epi _
                      ((U.isZero_of_isLE (b - 1) (i + 1) (by omega)).eq_of_tgt _ _)).mp hE3
                  have hIg : IsIso ((H.shift i).map g) := isIso_of_mono_of_epi _
                  exact isCartesian_rev_of_iso (@asIso _ _ _ _ _ hIg) (K.property i)
                · exact isCartesian_rev_of_isZero (V.isZero_of_isGE b i (by omega))
            let Ueq : RevEquivDerivedCategory G X :=
              ⟨⟨U, ⟨⟨a, hU_ge⟩, ⟨b - 1, hU_le⟩⟩⟩, hUCart⟩
            let Veq : RevEquivDerivedCategory G X :=
              ⟨⟨V, ⟨⟨b, hV_ge⟩, ⟨b, hV_le⟩⟩⟩, hVCart⟩
            let ι₁ := (isRevEquivariant G X).ι
            let ι₂ := (DerivedCategory.TStructure.t.bounded : ObjectProperty (DerivedCategory
              (RevSimplicialSheaf G X))).ι
            let wB : Veq.obj ⟶ (Ueq.obj)⟦(1 : ℤ)⟧ :=
              ObjectProperty.homMk (w ≫ (ι₂.commShiftIso (1 : ℤ)).inv.app Ueq.obj)
            let Teq : Triangle (RevEquivDerivedCategory G X) :=
              Triangle.mk (ObjectProperty.homMk (ObjectProperty.homMk f))
                (ObjectProperty.homMk (ObjectProperty.homMk g))
                (ObjectProperty.homMk (wB ≫ (ι₁.commShiftIso (1 : ℤ)).inv.app Ueq))
            have hTeq : Teq ∈ distTriang (RevEquivDerivedCategory G X) := by
              change ι₂.mapTriangle.obj (ι₁.mapTriangle.obj Teq) ∈ distTriang _
              refine isomorphic_distinguished _ hT _
                (Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
                  (by exact (comp_id f).trans (id_comp f).symm)
                  (by exact (comp_id g).trans (id_comp g).symm) ?_)
              have h1 : ι₁.map Teq.mor₃ ≫ (ι₁.commShiftIso (1 : ℤ)).hom.app Ueq = wB :=
                (assoc wB _ _).trans ((congrArg (wB ≫ ·)
                  (Iso.inv_hom_id_app (ι₁.commShiftIso (1 : ℤ)) Ueq)).trans (comp_id wB))
              have h2 : ι₂.map wB ≫ (ι₂.commShiftIso (1 : ℤ)).hom.app Ueq.obj = w :=
                (assoc w _ _).trans ((congrArg (w ≫ ·)
                  (Iso.inv_hom_id_app (ι₂.commShiftIso (1 : ℤ)) Ueq.obj)).trans (comp_id w))
              have h3 : (ι₂.mapTriangle.obj (ι₁.mapTriangle.obj Teq)).mor₃ = w :=
                (congrArg (fun u => ι₂.map u ≫ (ι₂.commShiftIso (1 : ℤ)).hom.app Ueq.obj)
                  h1).trans h2
              exact ((congrArg (_ ≫ ·) ((shiftFunctor _ (1 : ℤ)).map_id U)).trans
                (comp_id _)).trans (h3.trans (id_comp w).symm)
            have hPV : P Veq := by
              obtain ⟨B, ⟨e⟩⟩ :=
                DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE V b
              have hB : B.IsCartesian := isCartesian_rev_of_iso
                (((DerivedCategory.homologyFunctor _ b).mapIso e) ≪≫
                  (DerivedCategory.singleFunctorCompHomologyFunctorIso _ b).app B) (hVCart b)
              exact hIso ((isRevEquivariant G X).isoMk (DerivedCategory.TStructure.t.bounded.isoMk
                e.symm)) (hSingle b B hB)
            exact hExt Teq hTeq (ih Ueq a (b - 1) (by omega) hU_ge hU_le) hPV
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := K.obj.property
  exact hMain (b - a + 1).toNat K a b (by omega) ha hb

/-- Inclusion `D^b(C⁺) ⥤ D⁺(C⁺)` composed with `phiPlus` and `D⁺(C⁻) ⥤ D(C⁻)`. -/
noncomputable def bToPlus {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
    [HasDerivedCategory 𝒞] :
    DerivedCategory.Bounded 𝒞 ⥤ DerivedCategory.Plus 𝒞 :=
  DerivedCategory.TStructure.t.plus.lift DerivedCategory.Bounded.ι (fun K => K.property.1)

noncomputable instance instCommShiftBToPlus {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
    [HasDerivedCategory 𝒞] : (bToPlus (𝒞 := 𝒞)).CommShift ℤ :=
  inferInstanceAs ((DerivedCategory.TStructure.t.plus.lift _ _).CommShift ℤ)

instance instIsTriangulatedBToPlus {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
    [HasDerivedCategory 𝒞] : (bToPlus (𝒞 := 𝒞)).IsTriangulated :=
  inferInstanceAs ((DerivedCategory.TStructure.t.plus.lift _ _).IsTriangulated)

instance instAdditiveBToPlus {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
    [HasDerivedCategory 𝒞] : (bToPlus (𝒞 := 𝒞)).Additive := inferInstance

noncomputable def equivToRevD :
    EquivDerivedCategory G X ⥤ DerivedCategory (RevSimplicialSheaf G X) :=
  (isEquivariant G X).ι ⋙ bToPlus ⋙ phiPlus (G := G) (X := X) ⋙ DerivedCategory.Plus.ι

noncomputable instance instCommShiftEquivToRevD :
    (equivToRevD (G := G) (X := X)).CommShift ℤ :=
  inferInstanceAs (((isEquivariant G X).ι ⋙ bToPlus ⋙
    phiPlus (G := G) (X := X) ⋙ DerivedCategory.Plus.ι).CommShift ℤ)

instance instIsTriangulatedEquivToRevD : (equivToRevD (G := G) (X := X)).IsTriangulated :=
  inferInstanceAs (((isEquivariant G X).ι ⋙ bToPlus ⋙
    phiPlus (G := G) (X := X) ⋙ DerivedCategory.Plus.ι).IsTriangulated)

instance instAdditiveEquivToRevD : (equivToRevD (G := G) (X := X)).Additive := inferInstance

noncomputable def singleShiftIso {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [Abelian 𝒞]
    [HasDerivedCategory 𝒞] (n : ℤ) (A : 𝒞) :
    (DerivedCategory.singleFunctor 𝒞 n).obj A ≅
      ((DerivedCategory.singleFunctor 𝒞 0).obj A)⟦-n⟧ :=
  ((DerivedCategory.singleFunctors 𝒞).shiftIso (-n) n 0 (by omega)).symm.app A

noncomputable def equivToRevDSingleIso (n : ℤ) (A : SimplicialSheaf G X) (hA : A.IsCartesian) :
    (DerivedCategory.singleFunctor (RevSimplicialSheaf G X) n).obj (cartToRev A hA) ≅
      (equivToRevD (G := G) (X := X)).obj (eqSingle n A hA) :=
  singleShiftIso n (cartToRev A hA) ≪≫
    (shiftFunctor _ (-n)).mapIso
      (DerivedCategory.Plus.ι.mapIso (phiPlusSingleZeroIso A hA)) ≪≫
    (DerivedCategory.Plus.ι.commShiftIso (-n)).symm.app _ ≪≫
    DerivedCategory.Plus.ι.mapIso
      (((phiPlus (G := G) (X := X)).commShiftIso (-n)).symm.app
        ((DerivedCategory.Plus.singleFunctor _ 0).obj A) ≪≫
        (phiPlus (G := G) (X := X)).mapIso
          (DerivedCategory.Plus.ι.preimageIso
            (((DerivedCategory.Plus.ι.commShiftIso (-n)).app
              ((DerivedCategory.Plus.singleFunctor _ 0).obj A)) ≪≫
              (singleShiftIso n A).symm)))

lemma equivToRevD_bounded_and_cart (K : EquivDerivedCategory G X) :
    DerivedCategory.TStructure.t.bounded ((equivToRevD (G := G) (X := X)).obj K) ∧
      ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj
        ((equivToRevD (G := G) (X := X)).obj K)).IsCartesian := by
  have hPlus : ∀ L : EquivDerivedCategory G X,
      DerivedCategory.TStructure.t.plus ((equivToRevD (G := G) (X := X)).obj L) :=
    fun L => ((phiPlus (G := G) (X := X)).obj ((bToPlus).obj L.obj)).property
  suffices hMC : DerivedCategory.TStructure.t.minus ((equivToRevD (G := G) (X := X)).obj K) ∧
      ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj
        ((equivToRevD (G := G) (X := X)).obj K)).IsCartesian from
    ⟨⟨hPlus K, hMC.1⟩, hMC.2⟩
  refine equiv_induction
    (fun L => DerivedCategory.TStructure.t.minus ((equivToRevD (G := G) (X := X)).obj L) ∧
      ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj
        ((equivToRevD (G := G) (X := X)).obj L)).IsCartesian)
    (fun L hZL => by
      have hZ : IsZero ((equivToRevD (G := G) (X := X)).obj L) :=
        (equivToRevD (G := G) (X := X)).map_isZero hZL
      exact ⟨⟨0, (DerivedCategory.isLE_iff _ 0).mpr fun i _ =>
        (DerivedCategory.homologyFunctor _ i).map_isZero hZ⟩,
        fun i => isCartesian_rev_of_isZero ((DerivedCategory.homologyFunctor _ i).map_isZero hZ)⟩)
    (fun {L₁ L₂} e ⟨⟨b, hb⟩, hC⟩ => by
      let eD := (equivToRevD (G := G) (X := X)).mapIso e
      exact ⟨⟨b, DerivedCategory.TStructure.t.isLE_of_iso eD b⟩,
        fun i => isCartesian_rev_of_iso ((DerivedCategory.homologyFunctor _ i).mapIso eD) (hC i)⟩)
    (fun n A hA => by
      let e := equivToRevDSingleIso n A hA
      exact ⟨⟨n, DerivedCategory.TStructure.t.isLE_of_iso e n⟩,
        fun i => isCartesian_rev_of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e)
          (homology_single_isCartesian_rev (cartToRev A hA) (isCartesian_cartToRev A hA) n i)⟩)
    (fun T hT ⟨⟨b₁, hb₁⟩, hC₁⟩ ⟨⟨b₃, hb₃⟩, hC₃⟩ => by
      have hTD := (equivToRevD (G := G) (X := X)).map_distinguished T hT
      let H := DerivedCategory.homologyFunctor (RevSimplicialSheaf G X) 0
      refine ⟨⟨max b₁ b₃, (DerivedCategory.isLE_iff _ _).mpr fun i hi =>
        (H.homologySequence_exact₂ _ hTD i).isZero_of_both_zeros
          ((((equivToRevD.obj T.obj₁)).isZero_of_isLE b₁ i (by omega)).eq_of_src _ _)
          ((((equivToRevD.obj T.obj₃)).isZero_of_isLE b₃ i (by omega)).eq_of_tgt _ _)⟩,
        isCartesian_rev_of_distTriang _ hTD hC₁ hC₃⟩)
    K

/-- Lift of `equivToRevD` to `D^b(𝒞^-)`. -/
noncomputable def equivToRevDB :
    EquivDerivedCategory G X ⥤ DerivedCategory.Bounded (RevSimplicialSheaf G X) :=
  DerivedCategory.TStructure.t.bounded.lift
    (equivToRevD (G := G) (X := X))
    (fun K => (equivToRevD_bounded_and_cart K).1)

noncomputable instance instCommShiftEquivToRevDB :
    (equivToRevDB (G := G) (X := X)).CommShift ℤ :=
  Functor.CommShift.ofComp (DerivedCategory.TStructure.t.bounded.liftCompιIso _ _) ℤ

instance instIsTriangulatedEquivToRevDB :
    (equivToRevDB (G := G) (X := X)).IsTriangulated :=
  (Functor.isTriangulated_iff_comp_right
    (DerivedCategory.TStructure.t.bounded.liftCompιIso
      (equivToRevD (G := G) (X := X))
      (fun K => (equivToRevD_bounded_and_cart K).1))).mpr inferInstance

/-- The triangulated functor `Φ : D^b_G(X) ⥤ D^b_{G,rev}(X)`. -/
noncomputable def phi :
    EquivDerivedCategory G X ⥤ RevEquivDerivedCategory G X :=
  (isRevEquivariant G X).lift
    (equivToRevDB (G := G) (X := X))
    (fun K => (equivToRevD_bounded_and_cart K).2)

noncomputable instance instCommShiftPhi : (phi (G := G) (X := X)).CommShift ℤ :=
  Functor.CommShift.ofComp ((isRevEquivariant G X).liftCompιIso _ _) ℤ

instance instIsTriangulatedPhi : (phi (G := G) (X := X)).IsTriangulated :=
  (isRevEquivariant G X).isTriangulated_lift (equivToRevDB (G := G) (X := X))
    (fun K => (equivToRevD_bounded_and_cart K).2)

instance instAdditivePhi : (phi (G := G) (X := X)).Additive := inferInstance

/-- Elementary abelian-group five-lemma for additive maps. -/
lemma five_lemma_bijective {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
    (a₁ : A₁ →+ A₂) (a₂ : A₂ →+ A₃) (a₃ : A₃ →+ A₄) (a₄ : A₄ →+ A₅)
    (b₁ : B₁ →+ B₂) (b₂ : B₂ →+ B₃) (b₃ : B₃ →+ B₄) (b₄ : B₄ →+ B₅)
    (φ₁ : A₁ →+ B₁) (φ₂ : A₂ →+ B₂) (φ₃ : A₃ →+ B₃) (φ₄ : A₄ →+ B₄) (φ₅ : A₅ →+ B₅)
    (c₁ : ∀ x, φ₂ (a₁ x) = b₁ (φ₁ x)) (c₂ : ∀ x, φ₃ (a₂ x) = b₂ (φ₂ x))
    (c₃ : ∀ x, φ₄ (a₃ x) = b₃ (φ₃ x)) (c₄ : ∀ x, φ₅ (a₄ x) = b₄ (φ₄ x))
    (ha₁₂ : ∀ x, a₂ (a₁ x) = 0) (_hb₂₃ : ∀ x, b₃ (b₂ x) = 0) (hb₃₄ : ∀ x, b₄ (b₃ x) = 0)
    (ea₂ : ∀ x, a₃ x = 0 → ∃ y, a₂ y = x) (ea₃ : ∀ x, a₄ x = 0 → ∃ y, a₃ y = x)
    (eb₁ : ∀ x, b₂ x = 0 → ∃ y, b₁ y = x) (eb₂ : ∀ x, b₃ x = 0 → ∃ y, b₂ y = x)
    (h₁ : Function.Bijective φ₁) (h₂ : Function.Bijective φ₂)
    (h₄ : Function.Bijective φ₄) (h₅ : Function.Bijective φ₅) :
    Function.Bijective φ₃ := by
  constructor
  · intro x₁ x₂ hx
    suffices h0 : ∀ x, φ₃ x = 0 → x = 0 by
      exact sub_eq_zero.mp (h0 (x₁ - x₂) (by rw [map_sub, hx, sub_self]))
    intro x hx0
    have ha3 : a₃ x = 0 := h₄.1 (by rw [c₃, hx0, map_zero, map_zero])
    obtain ⟨y, rfl⟩ := ea₂ x ha3
    obtain ⟨w, hw⟩ := eb₁ (φ₂ y) (by rw [← c₂, hx0])
    obtain ⟨z, rfl⟩ := h₁.2 w
    have hy : y = a₁ z := sub_eq_zero.mp
      (h₂.1 (by rw [map_sub, c₁, hw, sub_self, map_zero]))
    rw [hy, ha₁₂]
  · intro u
    obtain ⟨v, hv⟩ := h₄.2 (b₃ u)
    have ha4 : a₄ v = 0 := h₅.1 (by rw [c₄, hv, hb₃₄, map_zero])
    obtain ⟨x, rfl⟩ := ea₃ v ha4
    obtain ⟨w, hw⟩ := eb₂ (u - φ₃ x) (by rw [map_sub, ← c₃, hv, sub_self])
    obtain ⟨y, rfl⟩ := h₂.2 w
    refine ⟨x + a₂ y, ?_⟩
    rw [map_add, c₂, hw, add_sub_cancel]

lemma triang_coyoneda_bijective
    {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
    [Preadditive 𝒞] [Preadditive 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
    [Pretriangulated 𝒞] [Pretriangulated 𝒟]
    (F : 𝒞 ⥤ 𝒟) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    (U : 𝒞) (T : Triangle 𝒞) (hT : T ∈ distTriang 𝒞)
    (h₁ : ∀ m : ℤ, Function.Bijective (F.map : (U ⟶ T.obj₁⟦m⟧) → _))
    (h₃ : ∀ m : ℤ, Function.Bijective (F.map : (U ⟶ T.obj₃⟦m⟧) → _)) :
    Function.Bijective (F.map : (U ⟶ T.obj₂) → _) := by
  have hFT : F.mapTriangle.obj T ∈ distTriang 𝒟 := F.map_distinguished T hT
  have hSh : ∀ {V : 𝒞} (m : ℤ),
      Function.Bijective (F.map : (U ⟶ V⟦m⟧) → _) →
      Function.Bijective
        (fun f : U ⟶ V⟦m⟧ => F.map f ≫ (F.commShiftIso m).hom.app V) := fun m h =>
    ⟨fun a b hab => h.1 ((cancel_mono _).mp hab),
     fun y => let ⟨a, ha⟩ := h.2 (y ≫ (F.commShiftIso m).inv.app _); ⟨a, by simp [ha]⟩⟩
  let hT' := inv_rot_of_distTriang T hT
  let hFT' := inv_rot_of_distTriang (F.mapTriangle.obj T) hFT
  let mkHom : ∀ {P Q : 𝒞}, (P ⟶ Q) → AddMonoidHom (U ⟶ P) (U ⟶ Q) := fun f =>
    { toFun := fun g => g ≫ f, map_zero' := zero_comp, map_add' := fun _ _ =>
      Preadditive.add_comp _ _ _ _ _ _ }
  let mkHomD : ∀ {P Q : 𝒟}, (P ⟶ Q) → AddMonoidHom (F.obj U ⟶ P) (F.obj U ⟶ Q) := fun f =>
    { toFun := fun g => g ≫ f, map_zero' := zero_comp, map_add' := fun _ _ =>
      Preadditive.add_comp _ _ _ _ _ _ }
  let FT := F.mapTriangle.obj T
  let fMap : ∀ (V : 𝒞), AddMonoidHom (U ⟶ V) (F.obj U ⟶ F.obj V) := fun V =>
    { toFun := F.map, map_zero' := F.map_zero U V, map_add' := fun _ _ => F.map_add }
  let fMapSh : ∀ (V : 𝒞) (m : ℤ), AddMonoidHom (U ⟶ V⟦m⟧) (F.obj U ⟶ (F.obj V)⟦m⟧) :=
    fun V m =>
      { toFun := fun g => F.map g ≫ (F.commShiftIso m).hom.app V
        map_zero' := by simp
        map_add' := fun _ _ => by simp }
  have hInvComm : (F.commShiftIso (-1 : ℤ)).hom.app T.obj₃ ≫ FT.invRotate.mor₁ =
      F.map T.invRotate.mor₁ := by
    have h1 := (F.mapTriangleInvRotateIso.app T).inv.comm₁
    dsimp [Functor.mapTriangleInvRotateIso] at h1
    exact (h1.symm.trans (comp_id _))
  have hBi0 : ∀ {W : 𝒞}, Function.Bijective (fun f : U ⟶ W⟦(0 : ℤ)⟧ => F.map f) →
      Function.Bijective (fMap W) := fun {W} h0 => by
    let e0 := (shiftFunctorZero 𝒞 ℤ).app W
    exact
      ⟨fun a b hab => by
        have hEq : F.map (a ≫ e0.inv) = F.map (b ≫ e0.inv) := by
          rw [F.map_comp, F.map_comp]; exact congrArg (· ≫ F.map e0.inv) hab
        have := congrArg (· ≫ e0.hom) (h0.1 hEq)
        simpa only [assoc, Iso.inv_hom_id, comp_id] using this,
       fun y => by
        obtain ⟨a, ha⟩ := h0.2 (y ≫ F.map e0.inv)
        dsimp only at ha
        refine ⟨a ≫ e0.hom, ?_⟩
        change F.map (a ≫ e0.hom) = y
        rw [F.map_comp, ha, assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, comp_id]⟩
  exact five_lemma_bijective
    (mkHom T.invRotate.mor₁) (mkHom T.mor₁) (mkHom T.mor₂) (mkHom T.mor₃)
    (mkHomD FT.invRotate.mor₁) (mkHomD FT.mor₁) (mkHomD FT.mor₂) (mkHomD FT.mor₃)
    (fMapSh T.obj₃ (-1)) (fMap T.obj₁) (fMap T.obj₂) (fMap T.obj₃) (fMapSh T.obj₁ 1)
    (fun x => (F.map_comp x T.invRotate.mor₁).trans
      ((congrArg (F.map x ≫ ·) hInvComm.symm).trans (assoc _ _ _).symm))
    (fun x => F.map_comp x T.mor₁)
    (fun x => F.map_comp x T.mor₂)
    (fun x => (congrArg (· ≫ (F.commShiftIso 1).hom.app T.obj₁) (F.map_comp x T.mor₃)).trans
      (assoc _ _ _))
    (fun x => (assoc x _ _).trans
      ((congrArg (x ≫ ·) (comp_distTriang_mor_zero₁₂ T.invRotate hT')).trans comp_zero))
    (fun x => (assoc x _ _).trans
      ((congrArg (x ≫ ·) (comp_distTriang_mor_zero₁₂ FT hFT)).trans comp_zero))
    (fun x => (assoc x _ _).trans
      ((congrArg (x ≫ ·) (comp_distTriang_mor_zero₂₃ FT hFT)).trans comp_zero))
    (fun x hx => let ⟨y, hy⟩ := Pretriangulated.Triangle.coyoneda_exact₂ T hT x hx; ⟨y, hy.symm⟩)
    (fun x hx => let ⟨y, hy⟩ := Pretriangulated.Triangle.coyoneda_exact₃ T hT x hx; ⟨y, hy.symm⟩)
    (fun x hx => let ⟨y, hy⟩ := Pretriangulated.Triangle.coyoneda_exact₂ FT.invRotate hFT' x hx;
      ⟨y, hy.symm⟩)
    (fun x hx => let ⟨y, hy⟩ := Pretriangulated.Triangle.coyoneda_exact₂ FT hFT x hx; ⟨y, hy.symm⟩)
    (hSh (-1) (h₃ (-1)))
    (hBi0 (h₁ 0))
    (hBi0 (h₃ 0))
    (hSh 1 (h₁ 1))

lemma triang_yoneda_bijective
    {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
    [Preadditive 𝒞] [Preadditive 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
    [Pretriangulated 𝒞] [Pretriangulated 𝒟]
    (F : 𝒞 ⥤ 𝒟) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    (T : Triangle 𝒞) (hT : T ∈ distTriang 𝒞) (V : 𝒞)
    (h₁ : ∀ m : ℤ, Function.Bijective (F.map : (T.obj₁⟦m⟧ ⟶ V) → _))
    (h₃ : ∀ m : ℤ, Function.Bijective (F.map : (T.obj₃⟦m⟧ ⟶ V) → _)) :
    Function.Bijective (F.map : (T.obj₂ ⟶ V) → _) := by
  have hFT : F.mapTriangle.obj T ∈ distTriang 𝒟 := F.map_distinguished T hT
  have hSh : ∀ {U : 𝒞} (m : ℤ),
      Function.Bijective (F.map : (U⟦m⟧ ⟶ V) → _) →
      Function.Bijective
        (fun f : U⟦m⟧ ⟶ V => (F.commShiftIso m).inv.app U ≫ F.map f) := fun m h =>
    ⟨fun a b hab => h.1 ((cancel_epi _).mp hab),
     fun y => let ⟨a, ha⟩ := h.2 ((F.commShiftIso m).hom.app _ ≫ y); ⟨a, by simp [ha]⟩⟩
  let hT' := inv_rot_of_distTriang T hT
  let hFT' := inv_rot_of_distTriang (F.mapTriangle.obj T) hFT
  let mkHom : ∀ {P Q : 𝒞}, (Q ⟶ P) → AddMonoidHom (P ⟶ V) (Q ⟶ V) := fun f =>
    { toFun := fun g => f ≫ g, map_zero' := comp_zero, map_add' := fun _ _ =>
      Preadditive.comp_add _ _ _ _ _ _ }
  let mkHomD : ∀ {P Q : 𝒟}, (Q ⟶ P) → AddMonoidHom (P ⟶ F.obj V) (Q ⟶ F.obj V) := fun f =>
    { toFun := fun g => f ≫ g, map_zero' := comp_zero, map_add' := fun _ _ =>
      Preadditive.comp_add _ _ _ _ _ _ }
  let FT := F.mapTriangle.obj T
  let fMap : ∀ (U : 𝒞), AddMonoidHom (U ⟶ V) (F.obj U ⟶ F.obj V) := fun U =>
    { toFun := F.map, map_zero' := F.map_zero U V, map_add' := fun _ _ => F.map_add }
  let fMapSh : ∀ (U : 𝒞) (m : ℤ), AddMonoidHom (U⟦m⟧ ⟶ V) ((F.obj U)⟦m⟧ ⟶ F.obj V) :=
    fun U m =>
      { toFun := fun g => (F.commShiftIso m).inv.app U ≫ F.map g
        map_zero' := by simp
        map_add' := fun _ _ => by simp }
  have hInvComm : FT.invRotate.mor₁ =
      (F.commShiftIso (-1 : ℤ)).inv.app T.obj₃ ≫ F.map T.invRotate.mor₁ := by
    have h1 := (F.mapTriangleInvRotateIso.app T).hom.comm₁
    dsimp [Functor.mapTriangleInvRotateIso] at h1
    exact (comp_id _).symm.trans h1
  have hBi0 : ∀ {W : 𝒞}, Function.Bijective (fun f : W⟦(0 : ℤ)⟧ ⟶ V => F.map f) →
      Function.Bijective (fMap W) := fun {W} h0 => by
    let e0 := (shiftFunctorZero 𝒞 ℤ).app W
    exact
      ⟨fun a b hab => by
        have hEq : F.map (e0.hom ≫ a) = F.map (e0.hom ≫ b) := by
          rw [F.map_comp, F.map_comp]; exact congrArg (F.map e0.hom ≫ ·) hab
        have := congrArg (e0.inv ≫ ·) (h0.1 hEq)
        simpa only [← assoc, Iso.inv_hom_id, id_comp] using this,
       fun y => by
        obtain ⟨a, ha⟩ := h0.2 (F.map e0.hom ≫ y)
        dsimp only at ha
        refine ⟨e0.inv ≫ a, ?_⟩
        change F.map (e0.inv ≫ a) = y
        rw [F.map_comp, ha, ← assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, id_comp]⟩
  exact five_lemma_bijective
    (mkHom T.mor₃) (mkHom T.mor₂) (mkHom T.mor₁) (mkHom T.invRotate.mor₁)
    (mkHomD FT.mor₃) (mkHomD FT.mor₂) (mkHomD FT.mor₁) (mkHomD FT.invRotate.mor₁)
    (fMapSh T.obj₁ 1) (fMap T.obj₃) (fMap T.obj₂) (fMap T.obj₁) (fMapSh T.obj₃ (-1))
    (fun x => by
      change F.map (T.mor₃ ≫ x) =
        (F.map T.mor₃ ≫ (F.commShiftIso 1).hom.app T.obj₁) ≫
          (F.commShiftIso 1).inv.app T.obj₁ ≫ F.map x
      simp)
    (fun x => F.map_comp T.mor₂ x)
    (fun x => F.map_comp T.mor₁ x)
    (fun x =>
      (congrArg (_ ≫ ·) (F.map_comp T.invRotate.mor₁ x)).trans
        ((assoc _ _ _).symm.trans (congrArg (· ≫ F.map x) hInvComm.symm)))
    (fun x => by
      change T.mor₂ ≫ T.mor₃ ≫ x = 0
      rw [← assoc, comp_distTriang_mor_zero₂₃ _ hT, zero_comp])
    (fun x => by
      change FT.mor₁ ≫ FT.mor₂ ≫ x = 0
      rw [← assoc, comp_distTriang_mor_zero₁₂ _ hFT, zero_comp])
    (fun x =>
      (assoc _ _ _).symm.trans
        ((congrArg (· ≫ x) (comp_distTriang_mor_zero₁₂ FT.invRotate hFT')).trans zero_comp))
    (fun x hx => let ⟨y, hy⟩ := Pretriangulated.Triangle.yoneda_exact₂ T hT x hx; ⟨y, hy.symm⟩)
    (fun x hx => let ⟨y, hy⟩ := Pretriangulated.Triangle.yoneda_exact₂ T.invRotate hT' x hx;
      ⟨y, hy.symm⟩)
    (fun x hx => let ⟨y, hy⟩ := Pretriangulated.Triangle.yoneda_exact₃ FT hFT x hx; ⟨y, hy.symm⟩)
    (fun x hx => let ⟨y, hy⟩ := Pretriangulated.Triangle.yoneda_exact₂ FT hFT x hx; ⟨y, hy.symm⟩)
    (hSh 1 (h₁ 1))
    (hBi0 (h₃ 0))
    (hBi0 (h₁ 0))
    (hSh (-1) (h₃ (-1)))

lemma map_bijective_of_iso {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (F : 𝒞 ⥤ 𝒟)
    {X₁ X₂ Y₁ Y₂ : 𝒞} (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂)
    (h : Function.Bijective (F.map : (X₁ ⟶ Y₁) → _)) :
    Function.Bijective (F.map : (X₂ ⟶ Y₂) → _) :=
  ⟨fun f g hfg => by
    have := h.1 (show F.map (eX.hom ≫ f ≫ eY.inv) = F.map (eX.hom ≫ g ≫ eY.inv) by
      simp [F.map_comp, hfg])
    simpa using congrArg (fun w => eX.inv ≫ w ≫ eY.hom) this,
   fun y => by
    obtain ⟨f, hf⟩ := h.2 (F.map eX.hom ≫ y ≫ F.map eY.inv)
    exact ⟨eX.inv ≫ f ≫ eY.hom, by simp [F.map_comp, hf, ← F.map_comp_assoc, ← F.map_comp]⟩⟩

lemma map_bijective_shift {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
    [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] (F : 𝒞 ⥤ 𝒟) [F.CommShift ℤ]
    {X Y : 𝒞} (k : ℤ) (h : Function.Bijective (F.map : (X ⟶ Y) → _)) :
    Function.Bijective (F.map : (X⟦k⟧ ⟶ Y⟦k⟧) → _) := by
  have hShC : Function.Bijective ((shiftFunctor 𝒞 k).map : (X ⟶ Y) → _) :=
    (shiftEquiv 𝒞 k).fullyFaithfulFunctor.map_bijective X Y
  have hShD : Function.Bijective ((shiftFunctor 𝒟 k).map : (F.obj X ⟶ F.obj Y) → _) :=
    (shiftEquiv 𝒟 k).fullyFaithfulFunctor.map_bijective (F.obj X) (F.obj Y)
  rw [← Function.Bijective.of_comp_iff _ hShC]
  constructor
  · intro f g hfg
    apply h.1; apply hShD.1
    have h1 := F.commShiftIso_hom_naturality f k
    have h2 := F.commShiftIso_hom_naturality g k
    dsimp at hfg
    exact (cancel_epi ((F.commShiftIso k).hom.app X)).mp (by rw [← h1, ← h2, hfg])
  · intro y
    obtain ⟨z, hz⟩ := hShD.2
      ((F.commShiftIso k).inv.app X ≫ y ≫ (F.commShiftIso k).hom.app Y)
    obtain ⟨f, rfl⟩ := h.2 z
    refine ⟨f, ?_⟩
    dsimp
    have h1 := F.commShiftIso_hom_naturality f k
    rw [hz] at h1
    simpa using congrArg (· ≫ (F.commShiftIso k).inv.app Y) h1

lemma phi_map_bijective (K₁ K₂ : EquivDerivedCategory G X) :
    Function.Bijective ((phi (G := G) (X := X)).map : (K₁ ⟶ K₂) → _) := by
  let F := phi (G := G) (X := X)
  have hBase : ∀ (n₁ n₂ m : ℤ) (A B : SimplicialSheaf G X)
      (hA : A.IsCartesian) (hB : B.IsCartesian),
      Function.Bijective (F.map : (eqSingle n₁ A hA ⟶ (eqSingle n₂ B hB)⟦m⟧) → _) := by
    intro n₁ n₂ m A B hA hB
    have h0 : Function.Bijective (F.map :
        (eqSingle 0 A hA ⟶ (eqSingle 0 B hB)⟦m - n₂ + n₁⟧) → _) := by
      have hP := phiPlus_map_single_bijective A B hA hB (m - n₂ + n₁)
      -- Full faithfulness of inclusions between `EquivDerivedCategory` and `DerivedCategory.Plus`
      let k := m - n₂ + n₁
      let ιE := (isEquivariant G X).ι
      let ιRE := (isRevEquivariant G X).ι
      let ιRB := (DerivedCategory.TStructure.t.bounded : ObjectProperty (DerivedCategory
        (RevSimplicialSheaf G X))).ι
      let ιRP := (DerivedCategory.TStructure.t.plus : ObjectProperty (DerivedCategory
        (RevSimplicialSheaf G X))).ι
      let Φp := phiPlus (G := G) (X := X)
      let sPA := (DerivedCategory.Plus.singleFunctor (SimplicialSheaf G X) 0).obj A
      let sPB := (DerivedCategory.Plus.singleFunctor (SimplicialSheaf G X) 0).obj B
      let btp := bToPlus (𝒞 := SimplicialSheaf G X)
      let eDom : btp.obj (ιE.obj (eqSingle 0 A hA)) ≅ sPA := Iso.refl _
      let eCod : btp.obj (ιE.obj ((eqSingle 0 B hB)⟦k⟧)) ≅ sPB⟦k⟧ :=
        btp.mapIso ((ιE.commShiftIso k).app (eqSingle 0 B hB)) ≪≫
          (btp.commShiftIso k).app (ιE.obj (eqSingle 0 B hB))
      have hff1 : Function.Bijective
          (fun f : eqSingle 0 A hA ⟶ (eqSingle 0 B hB)⟦k⟧ => btp.map (ιE.map f)) := by
        have h1 : Function.Bijective
            (fun f : eqSingle 0 A hA ⟶ (eqSingle 0 B hB)⟦k⟧ => ιE.map f) :=
          (isEquivariant G X).fullyFaithfulι.map_bijective _ _
        have h2 : Function.Bijective
            (fun g : ιE.obj (eqSingle 0 A hA) ⟶ ιE.obj ((eqSingle 0 B hB)⟦k⟧) => btp.map g) :=
          ⟨fun g₁ g₂ h => DerivedCategory.TStructure.t.bounded.hom_ext
            (congrArg (fun u : btp.obj _ ⟶ btp.obj _ => u.hom) h),
           fun h => ⟨ObjectProperty.homMk h.hom, rfl⟩⟩
        exact h2.comp h1
      have hff2 : Function.Bijective
          (fun f : F.obj (eqSingle 0 A hA) ⟶ F.obj ((eqSingle 0 B hB)⟦k⟧) =>
            ιRP.map (Φp.map eDom.inv) ≫ ιRB.map (ιRE.map f) ≫ ιRP.map (Φp.map eCod.hom)) := by
        have h1 : Function.Bijective
            (fun f : F.obj (eqSingle 0 A hA) ⟶ F.obj ((eqSingle 0 B hB)⟦k⟧) =>
              ιRB.map (ιRE.map f)) :=
          (DerivedCategory.TStructure.t.bounded.fullyFaithfulι.map_bijective _ _).comp
            ((isRevEquivariant G X).fullyFaithfulι.map_bijective _ _)
        have h2 : Function.Bijective
            (fun u : ιRB.obj (ιRE.obj (F.obj (eqSingle 0 A hA))) ⟶
                ιRB.obj (ιRE.obj (F.obj ((eqSingle 0 B hB)⟦k⟧))) =>
              ιRP.map (Φp.map eDom.inv) ≫ u ≫ ιRP.map (Φp.map eCod.hom)) :=
          (Iso.homCongr (ιRP.mapIso (Φp.mapIso eDom)) (ιRP.mapIso (Φp.mapIso eCod))).bijective
        exact h2.comp h1
      have hP' : Function.Bijective
          (fun g : sPA ⟶ sPB⟦k⟧ => ιRP.map (Φp.map g)) :=
        (DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_bijective _ _).comp hP
      have hPre : Function.Bijective
          (fun f : eqSingle 0 A hA ⟶ (eqSingle 0 B hB)⟦k⟧ =>
            eDom.inv ≫ btp.map (ιE.map f) ≫ eCod.hom) :=
        ((Iso.homCongr eDom eCod).bijective).comp hff1
      have hTot := hP'.comp hPre
      have hSame : (fun f : eqSingle 0 A hA ⟶ (eqSingle 0 B hB)⟦k⟧ =>
            ιRP.map (Φp.map eDom.inv) ≫ ιRB.map (ιRE.map (F.map f)) ≫
              ιRP.map (Φp.map eCod.hom)) =
          ((fun g : sPA ⟶ sPB⟦k⟧ => ιRP.map (Φp.map g)) ∘
            (fun f => eDom.inv ≫ btp.map (ιE.map f) ≫ eCod.hom)) := by
        funext f
        simp only [Function.comp_apply, Φp.map_comp, ιRP.map_comp]
        rfl
      have hComp : ((fun f : F.obj (eqSingle 0 A hA) ⟶ F.obj ((eqSingle 0 B hB)⟦k⟧) =>
              ιRP.map (Φp.map eDom.inv) ≫ ιRB.map (ιRE.map f) ≫
                ιRP.map (Φp.map eCod.hom)) ∘ F.map) =
            ((fun g : sPA ⟶ sPB⟦k⟧ => ιRP.map (Φp.map g)) ∘
              (fun f => eDom.inv ≫ btp.map (ιE.map f) ≫ eCod.hom)) := hSame
      exact (Function.Bijective.of_comp_iff' hff2 F.map).mp (hComp.symm ▸ hTot)
    have hSh := map_bijective_shift F (-n₁) h0
    let ιE := (isEquivariant G X).ι
    let ιB := (DerivedCategory.TStructure.t.bounded : ObjectProperty (DerivedCategory
      (SimplicialSheaf G X))).ι
    let shD : ∀ (K : EquivDerivedCategory G X) (r : ℤ),
        (K⟦r⟧).obj.obj ≅ (K.obj.obj)⟦r⟧ := fun K r =>
      ιB.mapIso ((ιE.commShiftIso r).app K) ≪≫ (ιB.commShiftIso r).app K.obj
    let eX : (eqSingle 0 A hA)⟦-n₁⟧ ≅ eqSingle n₁ A hA :=
      (isEquivariant G X).isoMk (DerivedCategory.TStructure.t.bounded.isoMk
        (shD (eqSingle 0 A hA) (-n₁) ≪≫ (singleShiftIso n₁ A).symm))
    let eY : ((eqSingle 0 B hB)⟦m - n₂ + n₁⟧)⟦-n₁⟧ ≅ (eqSingle n₂ B hB)⟦m⟧ :=
      (isEquivariant G X).isoMk (DerivedCategory.TStructure.t.bounded.isoMk
        (shD ((eqSingle 0 B hB)⟦m - n₂ + n₁⟧) (-n₁) ≪≫
          (shiftFunctor _ (-n₁)).mapIso (shD (eqSingle 0 B hB) (m - n₂ + n₁)) ≪≫
          ((shiftFunctorAdd _ (m - n₂ + n₁) (-n₁)).symm.app _) ≪≫
          (shiftFunctorAdd' _ (-n₂) m (m - n₂ + n₁ + -n₁) (by omega)).app _ ≪≫
          (shiftFunctor _ m).mapIso (singleShiftIso n₂ B).symm ≪≫
          (shD (eqSingle n₂ B hB) m).symm))
    exact map_bijective_of_iso F eX eY hSh
  have hStep1 : ∀ (n₁ : ℤ) (A : SimplicialSheaf G X) (hA : A.IsCartesian)
      (L : EquivDerivedCategory G X) (m : ℤ),
      Function.Bijective (F.map : (eqSingle n₁ A hA ⟶ L⟦m⟧) → _) := by
    intro n₁ A hA L
    refine equiv_induction
      (fun L => ∀ m : ℤ, Function.Bijective (F.map : (eqSingle n₁ A hA ⟶ L⟦m⟧) → _))
      (fun L hZL m => by
        have h1 : IsZero (L⟦m⟧) := (shiftFunctor _ m).map_isZero hZL
        have h2 : IsZero (F.obj (L⟦m⟧)) := F.map_isZero h1
        exact ⟨fun _ _ _ => h1.eq_of_tgt _ _, fun _ => ⟨0, h2.eq_of_tgt _ _⟩⟩)
      (fun e h m => map_bijective_of_iso F (Iso.refl _) ((shiftFunctor _ m).mapIso e) (h m))
      (fun n₂ B hB m => hBase n₁ n₂ m A B hA hB)
      (fun T hT h₁ h₃ m => by
        have hTm := Triangle.shift_distinguished T hT m
        refine triang_coyoneda_bijective F (eqSingle n₁ A hA) _ hTm (fun r => ?_) (fun r => ?_)
        · exact map_bijective_of_iso F (Iso.refl _)
            ((shiftFunctorAdd _ m r).app T.obj₁) (h₁ (m + r))
        · exact map_bijective_of_iso F (Iso.refl _)
            ((shiftFunctorAdd _ m r).app T.obj₃) (h₃ (m + r)))
      L
  have hStep2 : ∀ (L₁ L₂ : EquivDerivedCategory G X) (m : ℤ),
      Function.Bijective (F.map : (L₁⟦m⟧ ⟶ L₂) → _) := by
    intro L₁ L₂
    refine equiv_induction
      (fun L₁ => ∀ m : ℤ, Function.Bijective (F.map : (L₁⟦m⟧ ⟶ L₂) → _))
      (fun L₁ hZL m => by
        have h1 : IsZero (L₁⟦m⟧) := (shiftFunctor _ m).map_isZero hZL
        have h2 : IsZero (F.obj (L₁⟦m⟧)) := F.map_isZero h1
        exact ⟨fun _ _ _ => h1.eq_of_src _ _, fun _ => ⟨0, h2.eq_of_src _ _⟩⟩)
      (fun e h m => map_bijective_of_iso F ((shiftFunctor _ m).mapIso e) (Iso.refl _) (h m))
      (fun n₁ A hA m => by
        have hSh := map_bijective_shift F m (hStep1 n₁ A hA L₂ (-m))
        let eY : (L₂⟦-m⟧)⟦m⟧ ≅ L₂ :=
          (shiftFunctorAdd' _ (-m) m 0 (by omega)).symm.app L₂ ≪≫
            (shiftFunctorZero _ ℤ).app L₂
        exact map_bijective_of_iso F (Iso.refl _) eY hSh)
      (fun T hT h₁ h₃ m => by
        have hTm := Triangle.shift_distinguished T hT m
        refine triang_yoneda_bijective F _ hTm L₂ (fun r => ?_) (fun r => ?_)
        · exact map_bijective_of_iso F
            ((shiftFunctorAdd _ m r).app T.obj₁) (Iso.refl _) (h₁ (m + r))
        · exact map_bijective_of_iso F
            ((shiftFunctorAdd _ m r).app T.obj₃) (Iso.refl _) (h₃ (m + r)))
      L₁
  exact map_bijective_of_iso F ((shiftFunctorZero _ ℤ).app K₁) (Iso.refl _) (hStep2 K₁ K₂ 0)

noncomputable instance instFullPhi : (phi (G := G) (X := X)).Full :=
  (Classical.choice
    ((Functor.FullyFaithful.nonempty_iff_map_bijective (phi (G := G) (X := X))).mpr
      (fun K₁ K₂ => phi_map_bijective K₁ K₂))).full

instance instFaithfulPhi : (phi (G := G) (X := X)).Faithful :=
  ⟨fun {K₁ K₂} => (phi_map_bijective K₁ K₂).1⟩

instance instEssSurjPhi : (phi (G := G) (X := X)).EssSurj where
  mem_essImage K := by
    let F := phi (G := G) (X := X)
    refine revEquiv_induction (fun L => F.essImage L)
      (fun L hZL => ⟨0, ⟨
        { hom := 0
          inv := 0
          hom_inv_id := (F.map_isZero (isZero_zero _)).eq_of_src _ _
          inv_hom_id := hZL.eq_of_src _ _ }⟩⟩)
      (fun e ⟨M, ⟨eM⟩⟩ => ⟨M, ⟨eM ≪≫ e⟩⟩)
      (fun n B hB => by
        let A := revToCart B hB
        have hA : A.IsCartesian := isCartesian_revToCart B hB
        let eD : (equivToRevD (G := G) (X := X)).obj (eqSingle n A hA) ≅
            (DerivedCategory.singleFunctor (RevSimplicialSheaf G X) n).obj B :=
          (equivToRevDSingleIso n A hA).symm ≪≫
            (DerivedCategory.singleFunctor _ n).mapIso (cartToRevRevToCartIso B hB)
        exact ⟨eqSingle n A hA,
          ⟨(isRevEquivariant G X).isoMk (DerivedCategory.TStructure.t.bounded.isoMk eD)⟩⟩)
      (fun T hT h₁ h₃ => F.essImage.ext_of_isTriangulatedClosed₂ T hT h₁ h₃)
      K

noncomputable instance instIsEquivalencePhi : (phi (G := G) (X := X)).IsEquivalence where

noncomputable instance instCommShiftPhiEquiv :
    (phi (G := G) (X := X)).asEquivalence.functor.CommShift ℤ :=
  instCommShiftPhi (G := G) (X := X)

end DerivedEquiv

end OMA.P_mo_321281

/-- Affirmative solution to MathOverflow 321281: the standard and arrow-reversed simplicial
equivariant derived categories of sheaves of abelian groups are triangulated-equivalent. -/
theorem OMA.solution : type_of% @OMA.S_mo_321281.main := by
  intro G X _ _ _ _ _ _
  exact ⟨(OMA.P_mo_321281.phi (G := G) (X := X)).asEquivalence,
    OMA.P_mo_321281.instCommShiftPhiEquiv (G := G) (X := X),
    fun T => ((OMA.P_mo_321281.phi (G := G) (X := X)).map_distinguished_iff T).symm⟩
