import OMAStatements.S_mo_402815
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Infinite

namespace Mo402815Proof

open OMA.S_mo_402815 CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

/-! ### Section 0: Quadratic monoids `ℤ[t]/(t² - c₁ t - c₀)` in any additive monoidal category -/

private local instance instHasBinaryBiproductsOfFinite (C : Type u) [Category.{v} C]
    [HasZeroMorphisms C] [HasFiniteBiproducts C] : HasBinaryBiproducts C :=
  hasBinaryBiproducts_of_finite_biproducts C

private lemma whiskerLeft_zsmul {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] {X Y Z : C} (n : ℤ) (f : Y ⟶ Z) :
    X ◁ (n • f) = n • (X ◁ f) :=
  AddMonoidHom.map_zsmul (tensorLeft X).mapAddHom n f

private lemma zsmul_whiskerRight {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] {X Y Z : C} (n : ℤ) (f : X ⟶ Y) :
    (n • f) ▷ Z = n • (f ▷ Z) :=
  AddMonoidHom.map_zsmul (tensorRight Z).mapAddHom n f

private lemma zero_tensorHom' {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] {X Y Z W : C} (f : Z ⟶ W) :
    (0 : X ⟶ Y) ⊗ₘ f = 0 := by
  rw [tensorHom_def, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]

private lemma tensorHom_zero' {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] {X Y Z W : C} (f : X ⟶ Y) :
    f ⊗ₘ (0 : Z ⟶ W) = 0 := by
  rw [tensorHom_def, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]

/-- Multiplication morphism on `𝟙_ C ⊞ 𝟙_ C` corresponding to `ℤ[t]/(t² - c₁ t - c₀)`. -/
private noncomputable def quadMul {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] (c0 c1 : ℤ) :
    (𝟙_ C ⊞ 𝟙_ C) ⊗ (𝟙_ C ⊞ 𝟙_ C) ⟶ 𝟙_ C ⊞ 𝟙_ C :=
  (biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ C)).hom ≫ biprod.inl +
  (biprod.fst ⊗ₘ biprod.snd) ≫ (λ_ (𝟙_ C)).hom ≫ biprod.inr +
  (biprod.snd ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ C)).hom ≫ biprod.inr +
  c0 • ((biprod.snd ⊗ₘ biprod.snd) ≫ (λ_ (𝟙_ C)).hom ≫ biprod.inl) +
  c1 • ((biprod.snd ⊗ₘ biprod.snd) ≫ (λ_ (𝟙_ C)).hom ≫ biprod.inr)

private lemma quadMul_one_mul {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] (c0 c1 : ℤ) :
    (biprod.inl ▷ (𝟙_ C ⊞ 𝟙_ C)) ≫ quadMul c0 c1 = (λ_ (𝟙_ C ⊞ 𝟙_ C)).hom := by
  unfold quadMul
  simp only [Preadditive.comp_add, Preadditive.comp_zsmul, ← Category.assoc,
    whiskerRight_comp_tensorHom, biprod.inl_fst, biprod.inl_snd, zero_tensorHom',
    Limits.zero_comp, smul_zero, add_zero, id_tensorHom]
  have h1 : (𝟙_ C ◁ biprod.fst) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C ⊞ 𝟙_ C)).hom ≫ biprod.fst :=
    leftUnitor_naturality biprod.fst
  have h2 : (𝟙_ C ◁ biprod.snd) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C ⊞ 𝟙_ C)).hom ≫ biprod.snd :=
    leftUnitor_naturality biprod.snd
  rw [h1, h2, Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total,
    Category.comp_id]

private lemma quadMul_mul_one {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] (c0 c1 : ℤ) :
    ((𝟙_ C ⊞ 𝟙_ C) ◁ biprod.inl) ≫ quadMul c0 c1 = (ρ_ (𝟙_ C ⊞ 𝟙_ C)).hom := by
  unfold quadMul
  simp only [Preadditive.comp_add, Preadditive.comp_zsmul, ← Category.assoc,
    whiskerLeft_comp_tensorHom, biprod.inl_fst, biprod.inl_snd, tensorHom_zero',
    Limits.zero_comp, smul_zero, add_zero, tensorHom_id, unitors_equal]
  have h1 : (biprod.fst ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C ⊞ 𝟙_ C)).hom ≫ biprod.fst :=
    rightUnitor_naturality biprod.fst
  have h2 : (biprod.snd ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C ⊞ 𝟙_ C)).hom ≫ biprod.snd :=
    rightUnitor_naturality biprod.snd
  rw [h1, h2, Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total,
    Category.comp_id]

private lemma quad_basis_assoc {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X : C} (p q r : X ⟶ 𝟙_ C) :
    (((p ⊗ₘ q) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ r) ≫ (λ_ (𝟙_ C)).hom =
      (α_ X X X).hom ≫ (p ⊗ₘ ((q ⊗ₘ r) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom := by
  have hL : (((p ⊗ₘ q) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ r) ≫ (λ_ (𝟙_ C)).hom =
      ((p ⊗ₘ q) ⊗ₘ r) ≫ ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
    rw [← tensorHom_comp_whiskerRight, Category.assoc]
  have hR : (α_ X X X).hom ≫ (p ⊗ₘ ((q ⊗ₘ r) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom =
      ((p ⊗ₘ q) ⊗ₘ r) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
        (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) ≫ (λ_ (𝟙_ C)).hom := by
    rw [← tensorHom_comp_whiskerLeft, ← Category.assoc, ← Category.assoc,
      ← associator_naturality, Category.assoc, Category.assoc]
  rw [hL, hR]
  congr 1
  rw [← Category.assoc, triangle, ← unitors_equal]

private lemma quadMul_assoc {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] (c0 c1 : ℤ) :
    (quadMul c0 c1 ▷ (𝟙_ C ⊞ 𝟙_ C)) ≫ quadMul c0 c1 =
      (α_ (𝟙_ C ⊞ 𝟙_ C) (𝟙_ C ⊞ 𝟙_ C) (𝟙_ C ⊞ 𝟙_ C)).hom ≫
        ((𝟙_ C ⊞ 𝟙_ C) ◁ quadMul c0 c1) ≫ quadMul c0 c1 := by
  let B := 𝟙_ C ⊞ 𝟙_ C
  let p : B ⟶ 𝟙_ C := biprod.fst
  let q : B ⟶ 𝟙_ C := biprod.snd
  let i : 𝟙_ C ⟶ B := biprod.inl
  let j : 𝟙_ C ⟶ B := biprod.inr
  let E : (B ⟶ 𝟙_ C) → (B ⟶ 𝟙_ C) → (B ⟶ 𝟙_ C) → (𝟙_ C ⟶ B) → ((B ⊗ B) ⊗ B ⟶ B) :=
    fun a b c k => (((a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ c) ≫ (λ_ (𝟙_ C)).hom ≫ k
  have hstepL : ∀ (a b c d : B ⟶ 𝟙_ C) (k1 k2 : 𝟙_ C ⟶ B),
      (((a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom ≫ k1) ▷ B) ≫ ((c ⊗ₘ d) ≫ (λ_ (𝟙_ C)).hom ≫ k2) =
        ((((a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom) ≫ (k1 ≫ c)) ⊗ₘ d) ≫ (λ_ (𝟙_ C)).hom ≫ k2 := by
    intro a b c d k1 k2
    rw [← Category.assoc, whiskerRight_comp_tensorHom, Category.assoc, Category.assoc,
      ← Category.assoc (a ⊗ₘ b)]
  have hstepR : ∀ (a b c d : B ⟶ 𝟙_ C) (k1 k2 : 𝟙_ C ⟶ B),
      (α_ B B B).hom ≫ (B ◁ ((a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom ≫ k1)) ≫
        ((c ⊗ₘ d) ≫ (λ_ (𝟙_ C)).hom ≫ k2) =
        (α_ B B B).hom ≫
          (c ⊗ₘ (((a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom) ≫ (k1 ≫ d))) ≫ (λ_ (𝟙_ C)).hom ≫ k2 := by
    intro a b c d k1 k2
    rw [← Category.assoc (B ◁ _), whiskerLeft_comp_tensorHom, Category.assoc, Category.assoc,
      ← Category.assoc (a ⊗ₘ b)]
  have hE : ∀ (a b c : B ⟶ 𝟙_ C) (k : 𝟙_ C ⟶ B),
      (((a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ c) ≫ (λ_ (𝟙_ C)).hom ≫ k = E a b c k :=
    fun _ _ _ _ => rfl
  have hLHS : (quadMul c0 c1 ▷ B) ≫ quadMul c0 c1 =
      E p p p i + E p p q j + E p q p j + c0 • E p q q i + c1 • E p q q j +
      E q p p j + c0 • E q p q i + c1 • E q p q j +
      c0 • E q q p i + c1 • E q q p j +
      (c0 * c1) • E q q q i + (c0 + c1 * c1) • E q q q j := by
    unfold quadMul
    simp only [MonoidalPreadditive.add_whiskerRight, zsmul_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      hstepL, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
      Category.comp_id, Limits.comp_zero, zero_tensorHom', Limits.zero_comp, smul_zero,
      add_zero, zero_add, smul_add, smul_smul, add_smul, hE]
    abel
  have hRHS : (α_ B B B).hom ≫ (B ◁ quadMul c0 c1) ≫ quadMul c0 c1 =
      E p p p i + E p p q j + E p q p j + c0 • E p q q i + c1 • E p q q j +
      E q p p j + c0 • E q p q i + c1 • E q p q j +
      c0 • E q q p i + c1 • E q q p j +
      (c0 * c1) • E q q q i + (c0 + c1 * c1) • E q q q j := by
    have hR : ∀ (a b c : B ⟶ 𝟙_ C) (k : 𝟙_ C ⟶ B),
        (α_ B B B).hom ≫ (a ⊗ₘ ((b ⊗ₘ c) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom ≫ k =
          E a b c k := by
      intro a b c k
      dsimp only [E]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, quad_basis_assoc a b c]
      simp only [Category.assoc]
    unfold quadMul
    simp only [MonoidalPreadditive.whiskerLeft_add, whiskerLeft_zsmul,
      Preadditive.add_comp, Preadditive.comp_add, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      hstepR, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
      Category.comp_id, Limits.comp_zero, tensorHom_zero', Limits.zero_comp, smul_zero,
      add_zero, zero_add, smul_add, smul_smul, add_smul, hR]
    abel
  exact hLHS.trans hRHS.symm

private lemma quadMul_comm {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
    (c0 c1 : ℤ) :
    (β_ (𝟙_ C ⊞ 𝟙_ C) (𝟙_ C ⊞ 𝟙_ C)).hom ≫ quadMul c0 c1 = quadMul c0 c1 := by
  have hβ1 : (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom := by
    rw [braiding_leftUnitor, ← unitors_equal]
  have hswap : ∀ (a b : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C) (k : 𝟙_ C ⟶ 𝟙_ C ⊞ 𝟙_ C),
      (β_ (𝟙_ C ⊞ 𝟙_ C) (𝟙_ C ⊞ 𝟙_ C)).hom ≫ (a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom ≫ k =
        (b ⊗ₘ a) ≫ (λ_ (𝟙_ C)).hom ≫ k := by
    intro a b k
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality, Category.assoc,
      ← Category.assoc (β_ _ _).hom, hβ1]
  unfold quadMul
  simp only [Preadditive.comp_add, Preadditive.comp_zsmul, hswap]
  abel

private noncomputable abbrev quadMon (C : Type u) [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] (c0 c1 : ℤ) : Mon C :=
  @Mon.mk C _ _ (𝟙_ C ⊞ 𝟙_ C)
    { one := biprod.inl
      mul := quadMul c0 c1
      one_mul := quadMul_one_mul c0 c1
      mul_one := quadMul_mul_one c0 c1
      mul_assoc := quadMul_assoc c0 c1 }

private noncomputable abbrev quadCommMon (C : Type u) [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
    (c0 c1 : ℤ) : CommMon C :=
  letI : MonObj (𝟙_ C ⊞ 𝟙_ C) := (quadMon C c0 c1).mon
  letI : IsCommMonObj (𝟙_ C ⊞ 𝟙_ C) := ⟨quadMul_comm c0 c1⟩
  CommMon.mk (𝟙_ C ⊞ 𝟙_ C)

/-- Extracts the explicit `ℤ`-basis `{1, t}` with `t * t = c₀ + c₁ * t` of the underlying ring
of `quadMon C c0 c1` under any additive strong monoidal functor `U : C ⥤ ModuleCat ℤ`. -/
private lemma quadMon_ring_basis {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C]
    (U : C ⥤ ModuleCat.{0} ℤ) [U.Additive] [U.Monoidal]
    (c0 c1 : ℤ) {R : Type 0} [Ring R]
    (iso : MonIntRingIso (U.mapMon.obj (quadMon C c0 c1)) R) :
    ∃ t : R,
      t * t = (c0 : R) + (c1 : R) * t ∧
      (∀ a b : ℤ, (a : R) + (b : R) * t = 0 → a = 0 ∧ b = 0) ∧
      (∀ r : R, ∃ a b : ℤ, r = (a : R) + (b : R) * t) := by
  let B : C := 𝟙_ C ⊞ 𝟙_ C
  let e : U.obj B ≃+ R := iso.toAddEquiv
  let ε : 𝟙_ (ModuleCat.{0} ℤ) ⟶ U.obj (𝟙_ C) := Functor.LaxMonoidal.ε U
  let η : U.obj (𝟙_ C) ⟶ 𝟙_ (ModuleCat.{0} ℤ) := Functor.OplaxMonoidal.η U
  let u1 : U.obj B := ConcreteCategory.hom (ε ≫ U.map biprod.inl) (1 : ℤ)
  let ut : U.obj B := ConcreteCategory.hom (ε ≫ U.map biprod.inr) (1 : ℤ)
  let t : R := e ut
  have hεη : ε ≫ η = 𝟙 (𝟙_ (ModuleCat.{0} ℤ)) := Functor.Monoidal.ε_η U
  have hηε : η ≫ ε = 𝟙 (U.obj (𝟙_ C)) := Functor.Monoidal.η_ε U
  have h_one : e u1 = (1 : R) := iso.map_one
  let toInt : (B ⟶ 𝟙_ C) → (U.obj B →+ ℤ) := fun f => (U.map f ≫ η).hom.toAddMonoidHom
  let f1 : U.obj B →+ ℤ := toInt biprod.fst
  let f2 : U.obj B →+ ℤ := toInt biprod.snd
  -- Helper: action of `f1` and `f2` on `u1` and `ut`
  have hfst_u1 : f1 u1 = (1 : ℤ) := by
    change ConcreteCategory.hom ((ε ≫ U.map biprod.inl) ≫ (U.map biprod.fst ≫ η)) (1 : ℤ) = 1
    rw [Category.assoc, ← Category.assoc (U.map biprod.inl), ← U.map_comp, biprod.inl_fst,
      U.map_id, Category.id_comp, hεη]
    rfl
  have hfst_ut : f1 ut = (0 : ℤ) := by
    change ConcreteCategory.hom ((ε ≫ U.map biprod.inr) ≫ (U.map biprod.fst ≫ η)) (1 : ℤ) = 0
    rw [Category.assoc, ← Category.assoc (U.map biprod.inr), ← U.map_comp, biprod.inr_fst,
      U.map_zero, Limits.zero_comp, Limits.comp_zero]
    rfl
  have hsnd_u1 : f2 u1 = (0 : ℤ) := by
    change ConcreteCategory.hom ((ε ≫ U.map biprod.inl) ≫ (U.map biprod.snd ≫ η)) (1 : ℤ) = 0
    rw [Category.assoc, ← Category.assoc (U.map biprod.inl), ← U.map_comp, biprod.inl_snd,
      U.map_zero, Limits.zero_comp, Limits.comp_zero]
    rfl
  have hsnd_ut : f2 ut = (1 : ℤ) := by
    change ConcreteCategory.hom ((ε ≫ U.map biprod.inr) ≫ (U.map biprod.snd ≫ η)) (1 : ℤ) = 1
    rw [Category.assoc, ← Category.assoc (U.map biprod.inr), ← U.map_comp, biprod.inr_snd,
      U.map_id, Category.id_comp, hεη]
    rfl
  -- Spanning in `U.obj B`
  have hdecomp : ∀ x : U.obj B, x = (f1 x) • u1 + (f2 x) • ut := by
    intro x
    have hηε' : ∀ (f : B ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ B),
        U.map f ≫ η ≫ ε ≫ U.map g = U.map f ≫ U.map g := by
      intro f g
      rw [← Category.assoc η ε, hηε, Category.id_comp]
    have htot : U.map biprod.fst ≫ η ≫ ε ≫ U.map biprod.inl +
        U.map biprod.snd ≫ η ≫ ε ≫ U.map biprod.inr = 𝟙 (U.obj B) := by
      rw [hηε', hηε', ← U.map_comp, ← U.map_comp, ← U.map_add, biprod.total, U.map_id]
    have hx := congrArg (fun m : U.obj B ⟶ U.obj B => ConcreteCategory.hom m x) htot
    have hterm : ∀ (f : B ⟶ 𝟙_ C) (i : 𝟙_ C ⟶ B),
        ConcreteCategory.hom (U.map f ≫ η ≫ ε ≫ U.map i) x =
          (toInt f x) • ConcreteCategory.hom (ε ≫ U.map i) (1 : ℤ) := by
      intro f i
      have h1 : U.map f ≫ η ≫ ε ≫ U.map i = (U.map f ≫ η) ≫ (ε ≫ U.map i) := by
        simp only [Category.assoc]
      rw [h1, ConcreteCategory.comp_apply]
      let g : ℤ →+ U.obj B := (ε ≫ U.map i).hom.toAddMonoidHom
      let n : ℤ := toInt f x
      change g n = n • g (1 : ℤ)
      have hn : n = n • (1 : ℤ) := by simp
      conv_lhs => rw [hn, map_zsmul]
    have hx' : ConcreteCategory.hom (U.map biprod.fst ≫ η ≫ ε ≫ U.map biprod.inl) x +
        ConcreteCategory.hom (U.map biprod.snd ≫ η ≫ ε ≫ U.map biprod.inr) x = x := by
      simpa using hx
    rw [hterm biprod.fst biprod.inl, hterm biprod.snd biprod.inr] at hx'
    exact hx'.symm
  -- Compute `t * t` using `iso.map_mul ut ut`
  have ht2 : t * t = (c0 : R) + (c1 : R) * t := by
    have hmul : e (ConcreteCategory.hom
        (MonObj.mul (X := (U.mapMon.obj (quadMon C c0 c1)).X)) (ut ⊗ₜ[ℤ] ut)) = t * t :=
      iso.map_mul ut ut
    -- Compute `MonObj.mul (ut ⊗ₜ ut)` in `U.mapMon.obj (quadMon C c0 c1)`
    have hmu : ConcreteCategory.hom (MonObj.mul (X := (U.mapMon.obj (quadMon C c0 c1)).X))
        (ut ⊗ₜ[ℤ] ut) = c0 • u1 + c1 • ut := by
      change ConcreteCategory.hom (Functor.LaxMonoidal.μ U B B ≫ U.map (quadMul c0 c1))
        (ut ⊗ₜ[ℤ] ut) = c0 • u1 + c1 • ut
      have hterm : ∀ (p q : B ⟶ 𝟙_ C) (k : 𝟙_ C ⟶ B),
          ConcreteCategory.hom
            (Functor.LaxMonoidal.μ U B B ≫ U.map ((p ⊗ₘ q) ≫ (λ_ (𝟙_ C)).hom ≫ k))
            (ut ⊗ₜ[ℤ] ut) =
            (toInt p ut * toInt q ut) • ConcreteCategory.hom (ε ≫ U.map k) (1 : ℤ) := by
        intro p q k
        have hnat : Functor.LaxMonoidal.μ U B B ≫ U.map ((p ⊗ₘ q) ≫ (λ_ (𝟙_ C)).hom ≫ k) =
            ((U.map p ≫ η) ⊗ₘ (U.map q ≫ η)) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫
              ε ≫ U.map k := by
          have h1 := Functor.LaxMonoidal.μ_natural U p q
          have h3 : (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ ε =
              (ε ⊗ₘ ε) ≫ Functor.LaxMonoidal.μ U (𝟙_ C) (𝟙_ C) ≫ U.map (λ_ (𝟙_ C)).hom := by
            have h4 := Functor.LaxMonoidal.left_unitality U (𝟙_ C)
            calc (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ ε
                = (𝟙_ (ModuleCat.{0} ℤ) ◁ ε) ≫ (λ_ (U.obj (𝟙_ C))).hom :=
                    (leftUnitor_naturality ε).symm
              _ = (𝟙_ (ModuleCat.{0} ℤ) ◁ ε) ≫ (ε ▷ U.obj (𝟙_ C)) ≫
                    Functor.LaxMonoidal.μ U (𝟙_ C) (𝟙_ C) ≫ U.map (λ_ (𝟙_ C)).hom := by rw [h4]
              _ = (ε ⊗ₘ ε) ≫ Functor.LaxMonoidal.μ U (𝟙_ C) (𝟙_ C) ≫ U.map (λ_ (𝟙_ C)).hom := by
                    rw [tensorHom_def', Category.assoc]
          have h5 : Functor.LaxMonoidal.μ U (𝟙_ C) (𝟙_ C) ≫ U.map (λ_ (𝟙_ C)).hom =
              (η ⊗ₘ η) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ ε := by
            calc Functor.LaxMonoidal.μ U (𝟙_ C) (𝟙_ C) ≫ U.map (λ_ (𝟙_ C)).hom
                = ((η ⊗ₘ η) ≫ (ε ⊗ₘ ε)) ≫ Functor.LaxMonoidal.μ U (𝟙_ C) (𝟙_ C) ≫
                    U.map (λ_ (𝟙_ C)).hom := by
                    rw [tensorHom_comp_tensorHom, hηε, tensorHom_id, id_whiskerRight,
                      Category.id_comp]
              _ = (η ⊗ₘ η) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ ε := by
                    rw [Category.assoc, ← h3]
          calc Functor.LaxMonoidal.μ U B B ≫ U.map ((p ⊗ₘ q) ≫ (λ_ (𝟙_ C)).hom ≫ k)
              = (Functor.LaxMonoidal.μ U B B ≫ U.map (p ⊗ₘ q)) ≫
                  (U.map (λ_ (𝟙_ C)).hom ≫ U.map k) := by
                  simp only [U.map_comp, Category.assoc]
            _ = ((U.map p ⊗ₘ U.map q) ≫ Functor.LaxMonoidal.μ U (𝟙_ C) (𝟙_ C)) ≫
                  (U.map (λ_ (𝟙_ C)).hom ≫ U.map k) := by rw [← h1]
            _ = (U.map p ⊗ₘ U.map q) ≫
                  (Functor.LaxMonoidal.μ U (𝟙_ C) (𝟙_ C) ≫ U.map (λ_ (𝟙_ C)).hom) ≫ U.map k := by
                  simp only [Category.assoc]
            _ = (U.map p ⊗ₘ U.map q) ≫ ((η ⊗ₘ η) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ ε) ≫
                  U.map k := by rw [h5]
            _ = ((U.map p ≫ η) ⊗ₘ (U.map q ≫ η)) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫
                  ε ≫ U.map k := by
                  rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom,
                    Category.assoc, Category.assoc]
        rw [hnat, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        let a : ℤ := toInt p ut
        let b : ℤ := toInt q ut
        let g : ℤ →+ U.obj B := (ε ≫ U.map k).hom.toAddMonoidHom
        have hab : ConcreteCategory.hom (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom
            (ConcreteCategory.hom ((U.map p ≫ η) ⊗ₘ (U.map q ≫ η)) (ut ⊗ₜ[ℤ] ut)) =
            (a * b : ℤ) := rfl
        rw [hab]
        change g (a * b) = (a * b) • g (1 : ℤ)
        have h1 : a * b = (a * b) • (1 : ℤ) := by simp
        conv_lhs => rw [h1, map_zsmul]
      unfold quadMul
      simp only [U.map_add, U.map_zsmul, Preadditive.comp_add, Preadditive.comp_zsmul]
      change ConcreteCategory.hom
            (Functor.LaxMonoidal.μ U B B ≫ U.map ((biprod.fst ⊗ₘ biprod.fst) ≫
              (λ_ (𝟙_ C)).hom ≫ biprod.inl)) (ut ⊗ₜ[ℤ] ut) +
          ConcreteCategory.hom
            (Functor.LaxMonoidal.μ U B B ≫ U.map ((biprod.fst ⊗ₘ biprod.snd) ≫
              (λ_ (𝟙_ C)).hom ≫ biprod.inr)) (ut ⊗ₜ[ℤ] ut) +
          ConcreteCategory.hom
            (Functor.LaxMonoidal.μ U B B ≫ U.map ((biprod.snd ⊗ₘ biprod.fst) ≫
              (λ_ (𝟙_ C)).hom ≫ biprod.inr)) (ut ⊗ₜ[ℤ] ut) +
          c0 • ConcreteCategory.hom
            (Functor.LaxMonoidal.μ U B B ≫ U.map ((biprod.snd ⊗ₘ biprod.snd) ≫
              (λ_ (𝟙_ C)).hom ≫ biprod.inl)) (ut ⊗ₜ[ℤ] ut) +
          c1 • ConcreteCategory.hom
            (Functor.LaxMonoidal.μ U B B ≫ U.map ((biprod.snd ⊗ₘ biprod.snd) ≫
              (λ_ (𝟙_ C)).hom ≫ biprod.inr)) (ut ⊗ₜ[ℤ] ut) = c0 • u1 + c1 • ut
      rw [hterm, hterm, hterm, hterm, hterm]
      change (f1 ut * f1 ut) • u1 + (f1 ut * f2 ut) • ut + (f2 ut * f1 ut) • ut +
        c0 • ((f2 ut * f2 ut) • u1) + c1 • ((f2 ut * f2 ut) • ut) = c0 • u1 + c1 • ut
      rw [hfst_ut, hsnd_ut]
      simp
    rw [hmu, map_add, map_zsmul, map_zsmul, h_one, zsmul_eq_mul, mul_one, zsmul_eq_mul] at hmul
    exact hmul.symm
  refine ⟨t, ht2, ?_, ?_⟩
  · intro a b hab
    have hpre : e (a • u1 + b • ut) = 0 := by
      rw [map_add, map_zsmul, map_zsmul, h_one, zsmul_eq_mul, mul_one, zsmul_eq_mul]
      exact hab
    have h0 : a • u1 + b • ut = 0 := e.injective (hpre.trans (map_zero e).symm)
    have ha := congrArg f1 h0
    have hb := congrArg f2 h0
    simp only [map_add, map_zsmul, map_zero, hfst_u1, hfst_ut, hsnd_u1, hsnd_ut,
      smul_zero, add_zero, zero_add, zsmul_eq_mul, mul_one] at ha hb
    exact ⟨ha, hb⟩
  · intro r
    let x : U.obj B := e.symm r
    refine ⟨f1 x, f2 x, ?_⟩
    have hx := congrArg e (hdecomp x)
    rw [e.apply_symm_apply, map_add, map_zsmul, map_zsmul, h_one,
      zsmul_eq_mul, mul_one, zsmul_eq_mul] at hx
    exact hx

/-! ### Section 1: Part 1 — `ψ`-rings ARE (commutative) monoids in `PsiMod` over `Ab` -/

/-- An abelian group with an action of the multiplicative monoid `(ℕ⁺, ·, 1)`. -/
private structure PsiMod where
  carrier : Type 0
  addCommGroup : AddCommGroup carrier
  psi : ℕ+ → (carrier →+ carrier)
  psi_one : psi 1 = AddMonoidHom.id carrier
  psi_mul : ∀ m n : ℕ+, psi (m * n) = (psi m).comp (psi n)

private instance psiModACG (M : PsiMod) : AddCommGroup M.carrier := M.addCommGroup

private structure PsiModHom (M N : PsiMod) where
  toAddMonoidHom : M.carrier →+ N.carrier
  map_psi : ∀ (n : ℕ+) (x : M.carrier), toAddMonoidHom (M.psi n x) = N.psi n (toAddMonoidHom x)

private lemma psiModHom_ext {M N : PsiMod} {f g : PsiModHom M N}
    (h : f.toAddMonoidHom = g.toAddMonoidHom) : f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

private instance psiModCategory : Category.{0} PsiMod where
  Hom := PsiModHom
  id M := { toAddMonoidHom := AddMonoidHom.id M.carrier, map_psi := fun _ _ => rfl }
  comp {M _ _} f g :=
    { toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
      map_psi := fun n x => by
        change g.toAddMonoidHom (f.toAddMonoidHom (M.psi n x)) = _
        rw [f.map_psi, g.map_psi]; rfl }
  id_comp _ := psiModHom_ext (AddMonoidHom.comp_id _)
  comp_id _ := psiModHom_ext (AddMonoidHom.id_comp _)
  assoc _ _ _ := rfl

private instance psiModHomACG (M N : PsiMod) : AddCommGroup (M ⟶ N) :=
  letI : Zero (M ⟶ N) :=
    ⟨{ toAddMonoidHom := 0
       map_psi := fun n _ => by change (0 : N.carrier) = N.psi n 0; rw [map_zero] }⟩
  letI : Add (M ⟶ N) :=
    ⟨fun f g =>
      { toAddMonoidHom := f.toAddMonoidHom + g.toAddMonoidHom
        map_psi := fun n x => by
          change f.toAddMonoidHom (M.psi n x) + g.toAddMonoidHom (M.psi n x) =
            N.psi n (f.toAddMonoidHom x + g.toAddMonoidHom x)
          rw [f.map_psi, g.map_psi, map_add] }⟩
  letI : Neg (M ⟶ N) :=
    ⟨fun f =>
      { toAddMonoidHom := -f.toAddMonoidHom
        map_psi := fun n x => by
          change -(f.toAddMonoidHom (M.psi n x)) = N.psi n (-f.toAddMonoidHom x)
          rw [f.map_psi, map_neg] }⟩
  letI : Sub (M ⟶ N) := ⟨fun f g => f + -g⟩
  letI : SMul ℕ (M ⟶ N) :=
    ⟨fun k f =>
      { toAddMonoidHom := k • f.toAddMonoidHom
        map_psi := fun n x => by
          change k • f.toAddMonoidHom (M.psi n x) = N.psi n (k • f.toAddMonoidHom x)
          rw [f.map_psi, map_nsmul] }⟩
  letI : SMul ℤ (M ⟶ N) :=
    ⟨fun k f =>
      { toAddMonoidHom := k • f.toAddMonoidHom
        map_psi := fun n x => by
          change k • f.toAddMonoidHom (M.psi n x) = N.psi n (k • f.toAddMonoidHom x)
          rw [f.map_psi, map_zsmul] }⟩
  Function.Injective.addCommGroup PsiModHom.toAddMonoidHom (fun _ _ h => psiModHom_ext h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => (sub_eq_add_neg _ _).symm)
    (fun _ _ => rfl) (fun _ _ => rfl)

private instance psiModPreadditive : Preadditive PsiMod where
  add_comp _ _ _ f g h := psiModHom_ext (by
    ext x
    change h.toAddMonoidHom (f.toAddMonoidHom x + g.toAddMonoidHom x) =
      h.toAddMonoidHom (f.toAddMonoidHom x) + h.toAddMonoidHom (g.toAddMonoidHom x)
    exact map_add h.toAddMonoidHom _ _)
  comp_add _ _ _ f g h := psiModHom_ext (by ext x; rfl)

private abbrev psiModPi {n : ℕ} (f : Fin n → PsiMod) : PsiMod where
  carrier := ∀ i : Fin n, (f i).carrier
  addCommGroup := inferInstance
  psi k :=
    { toFun := fun v i => (f i).psi k (v i)
      map_zero' := by funext i; exact map_zero ((f i).psi k)
      map_add' := fun u v => by funext i; exact map_add ((f i).psi k) (u i) (v i) }
  psi_one := by
    apply AddMonoidHom.ext; intro v; funext i
    exact congrArg (fun h : (f i).carrier →+ (f i).carrier => h (v i)) (f i).psi_one
  psi_mul m k := by
    apply AddMonoidHom.ext; intro v; funext i
    exact congrArg (fun h : (f i).carrier →+ (f i).carrier => h (v i)) ((f i).psi_mul m k)

private instance psiModHasFiniteBiproducts : HasFiniteBiproducts PsiMod where
  out n :=
    { has_biproduct := fun f =>
        HasBiproduct.mk
          { bicone :=
              { pt := psiModPi f
                π := fun i =>
                  { toAddMonoidHom := Pi.evalAddMonoidHom (fun j => (f j).carrier) i
                    map_psi := fun _ _ => rfl }
                ι := fun i =>
                  { toAddMonoidHom := AddMonoidHom.single (fun j => (f j).carrier) i
                    map_psi := fun k x => by
                      funext j
                      change Pi.single (M := fun r => (f r).carrier) i ((f i).psi k x) j =
                        (f j).psi k (Pi.single (M := fun r => (f r).carrier) i x j)
                      by_cases h : j = i
                      · subst h; simp only [Pi.single_eq_same]
                      · simp only [Pi.single_eq_of_ne h, map_zero] }
                ι_π := fun i j => by
                  by_cases h : i = j
                  · subst h
                    simp only [dite_true, eqToHom_refl]
                    exact psiModHom_ext (by
                      ext x
                      change Pi.single (M := fun r => (f r).carrier) i x i = x
                      exact Pi.single_eq_same (M := fun r => (f r).carrier) i x)
                  · simp only [dif_neg h]
                    exact psiModHom_ext (by
                      ext x
                      change Pi.single (M := fun r => (f r).carrier) i x j = 0
                      exact Pi.single_eq_of_ne (M := fun r => (f r).carrier) (Ne.symm h) x) }
            isBilimit :=
              { isLimit :=
                  { lift := fun s =>
                      { toAddMonoidHom :=
                          { toFun := fun x i => (s.π.app ⟨i⟩).toAddMonoidHom x
                            map_zero' := by funext i; exact map_zero (s.π.app ⟨i⟩).toAddMonoidHom
                            map_add' := fun x y => by
                              funext i; exact map_add (s.π.app ⟨i⟩).toAddMonoidHom x y }
                        map_psi := fun k x => by funext i; exact (s.π.app ⟨i⟩).map_psi k x }
                    fac := fun s ⟨i⟩ => psiModHom_ext (by ext x; rfl)
                    uniq := fun s m hm => psiModHom_ext (by
                      apply AddMonoidHom.ext; intro x; funext i
                      exact congrArg (fun h : s.pt ⟶ f i => h.toAddMonoidHom x) (hm ⟨i⟩)) }
                isColimit :=
                  { desc := fun s =>
                      let g : ∀ i : Fin n, (f i).carrier →+ s.pt.carrier :=
                        fun i => (s.ι.app ⟨i⟩).toAddMonoidHom
                      { toAddMonoidHom :=
                          { toFun := fun v => ∑ i : Fin n, g i (v i)
                            map_zero' := by
                              refine Finset.sum_eq_zero (fun i _ => ?_)
                              exact map_zero (g i)
                            map_add' := fun u v => by
                              change ∑ i : Fin n, g i (u i + v i) =
                                (∑ i : Fin n, g i (u i)) + (∑ i : Fin n, g i (v i))
                              simp only [map_add, Finset.sum_add_distrib] }
                        map_psi := fun k v => by
                          change ∑ i : Fin n, (s.ι.app ⟨i⟩).toAddMonoidHom ((f i).psi k (v i)) =
                            (s.pt : PsiMod).psi k (∑ i : Fin n, g i (v i))
                          rw [map_sum]
                          exact Finset.sum_congr rfl (fun i _ => (s.ι.app ⟨i⟩).map_psi k (v i)) }
                    fac := fun s ⟨i⟩ => psiModHom_ext (by
                      ext x
                      change ∑ j : Fin n,
                          (s.ι.app ⟨j⟩).toAddMonoidHom
                            (Pi.single (M := fun r => (f r).carrier) i x j) =
                        (s.ι.app ⟨i⟩).toAddMonoidHom x
                      rw [Finset.sum_eq_single i]
                      · simp only [Pi.single_eq_same]
                      · intro j _ hji
                        simp only [Pi.single_eq_of_ne hji, map_zero]
                      · intro hi; exact absurd (Finset.mem_univ i) hi)
                    uniq := fun s m hm => psiModHom_ext (by
                      ext v
                      have hv : v =
                          ∑ i : Fin n, Pi.single (M := fun r => (f r).carrier) i (v i) := by
                        funext j
                        rw [Finset.sum_apply, Finset.sum_eq_single j]
                        · exact (Pi.single_eq_same (M := fun r => (f r).carrier) j (v j)).symm
                        · intro i _ hij
                          exact Pi.single_eq_of_ne (M := fun r => (f r).carrier) (Ne.symm hij) (v i)
                        · intro hj; exact absurd (Finset.mem_univ j) hj
                      let m' : (∀ i : Fin n, (f i).carrier) →+ s.pt.carrier := m.toAddMonoidHom
                      change m' v = ∑ i : Fin n, (s.ι.app ⟨i⟩).toAddMonoidHom (v i)
                      conv_lhs => rw [hv]
                      rw [map_sum]
                      refine Finset.sum_congr rfl (fun i _ => ?_)
                      exact congrArg (fun h : f i ⟶ s.pt => h.toAddMonoidHom (v i))
                        (hm ⟨i⟩)) } } } }

private noncomputable abbrev psiModTensorObj (M N : PsiMod) : PsiMod where
  carrier := TensorProduct ℤ M.carrier N.carrier
  addCommGroup := inferInstance
  psi n :=
    (TensorProduct.map (M.psi n).toIntLinearMap (N.psi n).toIntLinearMap).toAddMonoidHom
  psi_one := by
    ext t
    refine TensorProduct.induction_on t (by simp) (fun x y => ?_)
      (fun t1 t2 ht1 ht2 => by simp [map_add, ht1, ht2])
    change (M.psi 1 x) ⊗ₜ[ℤ] (N.psi 1 y) = x ⊗ₜ[ℤ] y
    rw [M.psi_one, N.psi_one]; rfl
  psi_mul m n := by
    ext t
    refine TensorProduct.induction_on t (by simp) (fun x y => ?_)
      (fun t1 t2 ht1 ht2 => by simp [map_add, ht1, ht2])
    change (M.psi (m * n) x) ⊗ₜ[ℤ] (N.psi (m * n) y) =
      (M.psi m (M.psi n x)) ⊗ₜ[ℤ] (N.psi m (N.psi n y))
    rw [M.psi_mul, N.psi_mul]; rfl

private abbrev psiModUnit : PsiMod where
  carrier := ℤ
  addCommGroup := inferInstance
  psi _ := AddMonoidHom.id ℤ
  psi_one := rfl
  psi_mul _ _ := rfl

private noncomputable def psiModWhiskerLeft (M : PsiMod) {N1 N2 : PsiMod} (f : N1 ⟶ N2) :
    psiModTensorObj M N1 ⟶ psiModTensorObj M N2 where
  toAddMonoidHom :=
    (TensorProduct.map LinearMap.id f.toAddMonoidHom.toIntLinearMap).toAddMonoidHom
  map_psi n t := by
    refine TensorProduct.induction_on t (by simp only [map_zero]) (fun x y => ?_)
      (fun t1 t2 ht1 ht2 => by simp only [map_add, ht1, ht2])
    change (M.psi n x) ⊗ₜ[ℤ] (f.toAddMonoidHom (N1.psi n y)) =
      (M.psi n x) ⊗ₜ[ℤ] (N2.psi n (f.toAddMonoidHom y))
    rw [f.map_psi]

private noncomputable def psiModWhiskerRight {M1 M2 : PsiMod} (f : M1 ⟶ M2) (N : PsiMod) :
    psiModTensorObj M1 N ⟶ psiModTensorObj M2 N where
  toAddMonoidHom :=
    (TensorProduct.map f.toAddMonoidHom.toIntLinearMap LinearMap.id).toAddMonoidHom
  map_psi n t := by
    refine TensorProduct.induction_on t (by simp only [map_zero]) (fun x y => ?_)
      (fun t1 t2 ht1 ht2 => by simp only [map_add, ht1, ht2])
    change (f.toAddMonoidHom (M1.psi n x)) ⊗ₜ[ℤ] (N.psi n y) =
      (M2.psi n (f.toAddMonoidHom x)) ⊗ₜ[ℤ] (N.psi n y)
    rw [f.map_psi]

private lemma tprod_addHom_ext {A B C : Type 0} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f g : TensorProduct ℤ A B →+ C}
    (h : ∀ (a : A) (b : B), f (a ⊗ₜ[ℤ] b) = g (a ⊗ₜ[ℤ] b)) : f = g := by
  ext t
  refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) h
    (fun x y hx hy => by rw [map_add, map_add, hx, hy])

private lemma tprod_addHom_ext3L {A B C D : Type 0} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]
    {f g : TensorProduct ℤ (TensorProduct ℤ A B) C →+ D}
    (h : ∀ (a : A) (b : B) (c : C), f ((a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c) = g ((a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c)) :
    f = g := by
  refine tprod_addHom_ext (fun ab c => ?_)
  refine TensorProduct.induction_on ab (by rw [TensorProduct.zero_tmul, map_zero, map_zero])
    (fun a b => h a b c)
    (fun x y hx hy => by rw [TensorProduct.add_tmul, map_add, map_add, hx, hy])

private lemma tprod_addHom_ext3R {A B C D : Type 0} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]
    {f g : TensorProduct ℤ A (TensorProduct ℤ B C) →+ D}
    (h : ∀ (a : A) (b : B) (c : C), f (a ⊗ₜ[ℤ] (b ⊗ₜ[ℤ] c)) = g (a ⊗ₜ[ℤ] (b ⊗ₜ[ℤ] c))) :
    f = g := by
  refine tprod_addHom_ext (fun a bc => ?_)
  refine TensorProduct.induction_on bc (by rw [TensorProduct.tmul_zero, map_zero, map_zero])
    (fun b c => h a b c)
    (fun x y hx hy => by rw [TensorProduct.tmul_add, map_add, map_add, hx, hy])

private noncomputable def psiModAssociator (M N K : PsiMod) :
    psiModTensorObj (psiModTensorObj M N) K ≅ psiModTensorObj M (psiModTensorObj N K) where
  hom :=
    { toAddMonoidHom := (TensorProduct.assoc ℤ M.carrier N.carrier K.carrier).toAddMonoidHom
      map_psi := fun n t => by
        let f : TensorProduct ℤ (TensorProduct ℤ M.carrier N.carrier) K.carrier →+
            TensorProduct ℤ M.carrier (TensorProduct ℤ N.carrier K.carrier) :=
          (TensorProduct.assoc ℤ M.carrier N.carrier K.carrier).toAddMonoidHom
        let pL : TensorProduct ℤ (TensorProduct ℤ M.carrier N.carrier) K.carrier →+
            TensorProduct ℤ (TensorProduct ℤ M.carrier N.carrier) K.carrier :=
          (psiModTensorObj (psiModTensorObj M N) K).psi n
        let pR : TensorProduct ℤ M.carrier (TensorProduct ℤ N.carrier K.carrier) →+
            TensorProduct ℤ M.carrier (TensorProduct ℤ N.carrier K.carrier) :=
          (psiModTensorObj M (psiModTensorObj N K)).psi n
        exact congrArg (fun h => h t) (tprod_addHom_ext3L (f := f.comp pL) (g := pR.comp f)
          (fun _ _ _ => rfl)) }
  inv :=
    { toAddMonoidHom := (TensorProduct.assoc ℤ M.carrier N.carrier K.carrier).symm.toAddMonoidHom
      map_psi := fun n t => by
        let f : TensorProduct ℤ M.carrier (TensorProduct ℤ N.carrier K.carrier) →+
            TensorProduct ℤ (TensorProduct ℤ M.carrier N.carrier) K.carrier :=
          (TensorProduct.assoc ℤ M.carrier N.carrier K.carrier).symm.toAddMonoidHom
        let pL : TensorProduct ℤ M.carrier (TensorProduct ℤ N.carrier K.carrier) →+
            TensorProduct ℤ M.carrier (TensorProduct ℤ N.carrier K.carrier) :=
          (psiModTensorObj M (psiModTensorObj N K)).psi n
        let pR : TensorProduct ℤ (TensorProduct ℤ M.carrier N.carrier) K.carrier →+
            TensorProduct ℤ (TensorProduct ℤ M.carrier N.carrier) K.carrier :=
          (psiModTensorObj (psiModTensorObj M N) K).psi n
        exact congrArg (fun h => h t) (tprod_addHom_ext3R (f := f.comp pL) (g := pR.comp f)
          (fun _ _ _ => rfl)) }
  hom_inv_id := psiModHom_ext (by
    ext t
    exact (TensorProduct.assoc ℤ M.carrier N.carrier K.carrier).symm_apply_apply t)
  inv_hom_id := psiModHom_ext (by
    ext t
    exact (TensorProduct.assoc ℤ M.carrier N.carrier K.carrier).apply_symm_apply t)

private noncomputable def psiModLeftUnitor (M : PsiMod) :
    psiModTensorObj psiModUnit M ≅ M where
  hom :=
    { toAddMonoidHom := (TensorProduct.lid ℤ M.carrier).toAddMonoidHom
      map_psi := fun n t => by
        refine TensorProduct.induction_on t (by simp only [map_zero]) (fun k x => ?_)
          (fun t1 t2 ht1 ht2 => by simp only [map_add, ht1, ht2])
        change k • M.psi n x = M.psi n (k • x)
        exact (map_zsmul (M.psi n) k x).symm }
  inv :=
    { toAddMonoidHom := (TensorProduct.lid ℤ M.carrier).symm.toAddMonoidHom
      map_psi := fun _ _ => rfl }
  hom_inv_id := psiModHom_ext (by ext t; exact (TensorProduct.lid ℤ M.carrier).symm_apply_apply t)
  inv_hom_id := psiModHom_ext (by ext x; exact (TensorProduct.lid ℤ M.carrier).apply_symm_apply x)

private noncomputable def psiModRightUnitor (M : PsiMod) :
    psiModTensorObj M psiModUnit ≅ M where
  hom :=
    { toAddMonoidHom := (TensorProduct.rid ℤ M.carrier).toAddMonoidHom
      map_psi := fun n t => by
        refine TensorProduct.induction_on t (by simp only [map_zero]) (fun x k => ?_)
          (fun t1 t2 ht1 ht2 => by simp only [map_add, ht1, ht2])
        change k • M.psi n x = M.psi n (k • x)
        exact (map_zsmul (M.psi n) k x).symm }
  inv :=
    { toAddMonoidHom := (TensorProduct.rid ℤ M.carrier).symm.toAddMonoidHom
      map_psi := fun _ _ => rfl }
  hom_inv_id := psiModHom_ext (by ext t; exact (TensorProduct.rid ℤ M.carrier).symm_apply_apply t)
  inv_hom_id := psiModHom_ext (by ext x; exact (TensorProduct.rid ℤ M.carrier).apply_symm_apply x)

private noncomputable instance psiModMonoidal : MonoidalCategory PsiMod where
  tensorObj := psiModTensorObj
  whiskerLeft := psiModWhiskerLeft
  whiskerRight := psiModWhiskerRight
  tensorUnit := psiModUnit
  associator := psiModAssociator
  leftUnitor := psiModLeftUnitor
  rightUnitor := psiModRightUnitor
  id_tensorHom_id M N := psiModHom_ext (by
    ext t
    refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun _ _ => rfl)
      (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2]))
  tensorHom_comp_tensorHom f1 f2 g1 g2 := psiModHom_ext (by
    ext t
    refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun _ _ => rfl)
      (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2]))
  whiskerLeft_id M N := psiModHom_ext (by
    ext t
    refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun _ _ => rfl)
      (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2]))
  id_whiskerRight M N := psiModHom_ext (by
    ext t
    refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun _ _ => rfl)
      (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2]))
  associator_naturality f g h := psiModHom_ext (by
    ext t
    refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun ab c => ?_)
      (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2])
    refine TensorProduct.induction_on ab
      (by rw [TensorProduct.zero_tmul, map_zero, map_zero]) (fun _ _ => rfl)
      (fun x y hx hy => by rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]))
  leftUnitor_naturality f := psiModHom_ext (by
    ext t
    refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun k x => ?_)
      (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2])
    change k • f.toAddMonoidHom x = f.toAddMonoidHom (k • x)
    exact (map_zsmul f.toAddMonoidHom k x).symm)
  rightUnitor_naturality f := psiModHom_ext (by
    ext t
    refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun x k => ?_)
      (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2])
    change k • f.toAddMonoidHom x = f.toAddMonoidHom (k • x)
    exact (map_zsmul f.toAddMonoidHom k x).symm)
  pentagon W X Y Z := psiModHom_ext (by
    ext t
    refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun wxy z => ?_)
      (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2])
    refine TensorProduct.induction_on wxy
      (by rw [TensorProduct.zero_tmul, map_zero, map_zero]) (fun wx y => ?_)
      (fun u v hu hv => by rw [TensorProduct.add_tmul, map_add, map_add, hu, hv])
    refine TensorProduct.induction_on wx
      (by rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero, map_zero])
      (fun _ _ => rfl)
      (fun u v hu hv => by
        rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, hu, hv]))
  triangle X Y := psiModHom_ext (by
    ext t
    refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun x1 y => ?_)
      (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2])
    refine TensorProduct.induction_on x1
      (by rw [TensorProduct.zero_tmul, map_zero, map_zero]) (fun x k => ?_)
      (fun u v hu hv => by rw [TensorProduct.add_tmul, map_add, map_add, hu, hv])
    change x ⊗ₜ[ℤ] (k • y) = (k • x) ⊗ₜ[ℤ] y
    exact (TensorProduct.smul_tmul k x y).symm)

private noncomputable instance psiModSymmetric : SymmetricCategory PsiMod where
  braiding M N :=
    { hom :=
        { toAddMonoidHom := (TensorProduct.comm ℤ M.carrier N.carrier).toAddMonoidHom
          map_psi := fun n t =>
            congrArg (fun h => h t)
              (tprod_addHom_ext
                (f := (TensorProduct.comm ℤ M.carrier N.carrier).toAddMonoidHom.comp
                  ((psiModTensorObj M N).psi n))
                (g := ((psiModTensorObj N M).psi n).comp
                  (TensorProduct.comm ℤ M.carrier N.carrier).toAddMonoidHom)
                (fun _ _ => rfl)) }
      inv :=
        { toAddMonoidHom := (TensorProduct.comm ℤ N.carrier M.carrier).toAddMonoidHom
          map_psi := fun n t =>
            congrArg (fun h => h t)
              (tprod_addHom_ext
                (f := (TensorProduct.comm ℤ N.carrier M.carrier).toAddMonoidHom.comp
                  ((psiModTensorObj N M).psi n))
                (g := ((psiModTensorObj M N).psi n).comp
                  (TensorProduct.comm ℤ N.carrier M.carrier).toAddMonoidHom)
                (fun _ _ => rfl)) }
      hom_inv_id := psiModHom_ext (tprod_addHom_ext (fun _ _ => rfl))
      inv_hom_id := psiModHom_ext (tprod_addHom_ext (fun _ _ => rfl)) }
  braiding_naturality_left f Z := psiModHom_ext (tprod_addHom_ext (fun _ _ => rfl))
  braiding_naturality_right X {_ _} f := psiModHom_ext (tprod_addHom_ext (fun _ _ => rfl))
  hexagon_forward X Y Z := psiModHom_ext (tprod_addHom_ext3L (fun _ _ _ => rfl))
  hexagon_reverse X Y Z := psiModHom_ext (tprod_addHom_ext3R (fun _ _ _ => rfl))
  symmetry X Y := psiModHom_ext (tprod_addHom_ext (fun _ _ => rfl))

private instance psiModMonoidalPreadditive : MonoidalPreadditive PsiMod where
  whiskerLeft_zero := psiModHom_ext (tprod_addHom_ext (fun x _ => TensorProduct.tmul_zero _ x))
  zero_whiskerRight := psiModHom_ext (tprod_addHom_ext (fun _ y => TensorProduct.zero_tmul _ y))
  whiskerLeft_add f g := psiModHom_ext (tprod_addHom_ext (fun x _ => TensorProduct.tmul_add x _ _))
  add_whiskerRight f g := psiModHom_ext (tprod_addHom_ext (fun _ y => TensorProduct.add_tmul _ _ y))

private def psiModForget : PsiMod ⥤ ModuleCat.{0} ℤ where
  obj M := ModuleCat.of ℤ M.carrier
  map f := ModuleCat.ofHom f.toAddMonoidHom.toIntLinearMap
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private instance psiModForgetAdditive : psiModForget.Additive where
  map_add := by intros; ext x; rfl

private noncomputable def psiModForgetMu (X Y : PsiMod) :
    psiModForget.obj X ⊗ psiModForget.obj Y ⟶ psiModForget.obj (X ⊗ Y) :=
  ModuleCat.ofHom
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun r t => by
        change r • t = (r : ℤ) • t
        induction r using Int.induction_on with
        | zero => simp only [zero_smul]
        | succ n _ => rw [add_smul, one_smul]
        | pred n _ => rw [sub_smul, one_smul] }

private noncomputable def psiModForgetDelta (X Y : PsiMod) :
    psiModForget.obj (X ⊗ Y) ⟶ psiModForget.obj X ⊗ psiModForget.obj Y :=
  ModuleCat.ofHom
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun r t => by
        change (r : ℤ) • t = r • t
        induction r using Int.induction_on with
        | zero => simp only [zero_smul]
        | succ n _ => rw [add_smul, one_smul]
        | pred n _ => rw [sub_smul, one_smul] }

private lemma modCat_tprod_ext {A B C : ModuleCat.{0} ℤ} {f g : A ⊗ B ⟶ C}
    (h : ∀ (a : A) (b : B), f.hom (a ⊗ₜ[ℤ] b) = g.hom (a ⊗ₜ[ℤ] b)) : f = g := by
  ext t
  refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) h
    (fun x y hx hy => by rw [map_add, map_add, hx, hy])

private lemma modCat_psiMod_tprod_ext {X Y : PsiMod} {C : ModuleCat.{0} ℤ}
    {f g : psiModForget.obj (X ⊗ Y) ⟶ C}
    (h : ∀ (a : X.carrier) (b : Y.carrier), f.hom (a ⊗ₜ[ℤ] b) = g.hom (a ⊗ₜ[ℤ] b)) : f = g := by
  ext t
  exact congrArg (fun m : TensorProduct ℤ X.carrier Y.carrier →+ C => m t)
    (tprod_addHom_ext (f := f.hom.toAddMonoidHom) (g := g.hom.toAddMonoidHom) h)

private noncomputable instance psiModForgetLaxMonoidal : psiModForget.LaxMonoidal where
  ε := ModuleCat.ofHom LinearMap.id
  μ := psiModForgetMu
  μ_natural_left _ _ := modCat_tprod_ext (fun _ _ => rfl)
  μ_natural_right _ _ := modCat_tprod_ext (fun _ _ => rfl)
  associativity _ _ _ := by
    refine modCat_tprod_ext (fun ab c => ?_)
    refine TensorProduct.induction_on ab
      (by rw [TensorProduct.zero_tmul, map_zero, map_zero]) (fun _ _ => rfl)
      (fun x y hx hy => by rw [TensorProduct.add_tmul, map_add, map_add, hx, hy])
  left_unitality _ := modCat_tprod_ext (fun _ _ => rfl)
  right_unitality _ := modCat_tprod_ext (fun _ _ => rfl)

private noncomputable instance psiModForgetOplaxMonoidal : psiModForget.OplaxMonoidal where
  η := ModuleCat.ofHom LinearMap.id
  δ := psiModForgetDelta
  δ_natural_left _ _ := modCat_psiMod_tprod_ext (fun _ _ => rfl)
  δ_natural_right _ _ := modCat_psiMod_tprod_ext (fun _ _ => rfl)
  oplax_associativity X Y Z := by
    ext t
    let C : ModuleCat.{0} ℤ := psiModForget.obj X ⊗ (psiModForget.obj Y ⊗ psiModForget.obj Z)
    let f : TensorProduct ℤ (TensorProduct ℤ X.carrier Y.carrier) Z.carrier →+ C :=
      (psiModForgetDelta (X ⊗ Y) Z ≫ (psiModForgetDelta X Y ▷ psiModForget.obj Z) ≫
        (α_ (psiModForget.obj X) (psiModForget.obj Y) (psiModForget.obj Z)).hom).hom.toAddMonoidHom
    let g : TensorProduct ℤ (TensorProduct ℤ X.carrier Y.carrier) Z.carrier →+ C :=
      (psiModForget.map (α_ X Y Z).hom ≫ psiModForgetDelta X (Y ⊗ Z) ≫
        (psiModForget.obj X ◁ psiModForgetDelta Y Z)).hom.toAddMonoidHom
    exact congrArg (fun h => h t) (tprod_addHom_ext3L (f := f) (g := g) (fun _ _ _ => rfl))
  oplax_left_unitality _ := by ext x; rfl
  oplax_right_unitality _ := by ext x; rfl

private noncomputable instance psiModForgetMonoidal : psiModForget.Monoidal where
  ε_η := by ext x; rfl
  η_ε := by ext x; rfl
  μ_δ _ _ := modCat_tprod_ext (fun _ _ => rfl)
  δ_μ _ _ := modCat_psiMod_tprod_ext (fun _ _ => rfl)

private noncomputable instance psiModForgetBraided : psiModForget.Braided where
  braided _ _ := modCat_tprod_ext (fun _ _ => rfl)

/-- Builds an associative `ψ`-ring from a monoid in `PsiMod`. -/
private noncomputable def monPsiModToAssocPsiRingObj (M : Mon PsiMod) : AssocPsiRing :=
  letI : MonObj M.X := M.mon
  let r : Ring M.X.carrier :=
    { toAddCommGroup := M.X.addCommGroup
      one := (MonObj.one (X := M.X)).toAddMonoidHom (1 : ℤ)
      mul := fun x y => (MonObj.mul (X := M.X)).toAddMonoidHom (x ⊗ₜ[ℤ] y)
      mul_assoc := fun a b c =>
        congrArg (fun m : (M.X ⊗ M.X) ⊗ M.X ⟶ M.X => m.toAddMonoidHom ((a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c))
          (MonObj.mul_assoc (X := M.X))
      one_mul := fun a => by
        have h := congrArg (fun m : 𝟙_ PsiMod ⊗ M.X ⟶ M.X => m.toAddMonoidHom ((1 : ℤ) ⊗ₜ[ℤ] a))
          (MonObj.one_mul (X := M.X))
        change (MonObj.mul (X := M.X)).toAddMonoidHom
            ((MonObj.one (X := M.X)).toAddMonoidHom (1 : ℤ) ⊗ₜ[ℤ] a) = (1 : ℤ) • a at h
        rw [one_zsmul] at h
        exact h
      mul_one := fun a => by
        have h := congrArg (fun m : M.X ⊗ 𝟙_ PsiMod ⟶ M.X => m.toAddMonoidHom (a ⊗ₜ[ℤ] (1 : ℤ)))
          (MonObj.mul_one (X := M.X))
        change (MonObj.mul (X := M.X)).toAddMonoidHom
            (a ⊗ₜ[ℤ] (MonObj.one (X := M.X)).toAddMonoidHom (1 : ℤ)) = (1 : ℤ) • a at h
        rw [one_zsmul] at h
        exact h
      left_distrib := fun a b c => by
        change (MonObj.mul (X := M.X)).toAddMonoidHom (a ⊗ₜ[ℤ] (b + c)) =
          (MonObj.mul (X := M.X)).toAddMonoidHom (a ⊗ₜ[ℤ] b) +
            (MonObj.mul (X := M.X)).toAddMonoidHom (a ⊗ₜ[ℤ] c)
        rw [TensorProduct.tmul_add, map_add]
      right_distrib := fun a b c => by
        change (MonObj.mul (X := M.X)).toAddMonoidHom ((a + b) ⊗ₜ[ℤ] c) =
          (MonObj.mul (X := M.X)).toAddMonoidHom (a ⊗ₜ[ℤ] c) +
            (MonObj.mul (X := M.X)).toAddMonoidHom (b ⊗ₜ[ℤ] c)
        rw [TensorProduct.add_tmul, map_add]
      zero_mul := fun a => by
        change (MonObj.mul (X := M.X)).toAddMonoidHom ((0 : M.X.carrier) ⊗ₜ[ℤ] a) = 0
        rw [TensorProduct.zero_tmul, map_zero]
      mul_zero := fun a => by
        change (MonObj.mul (X := M.X)).toAddMonoidHom (a ⊗ₜ[ℤ] (0 : M.X.carrier)) = 0
        rw [TensorProduct.tmul_zero, map_zero] }
  letI : Ring M.X.carrier := r
  { carrier := M.X.carrier
    ring := r
    psi := fun n =>
      { toFun := M.X.psi n
        map_one' := ((MonObj.one (X := M.X)).map_psi n (1 : ℤ)).symm
        map_mul' := fun x y => ((MonObj.mul (X := M.X)).map_psi n (x ⊗ₜ[ℤ] y)).symm
        map_zero' := map_zero (M.X.psi n)
        map_add' := map_add (M.X.psi n) }
    psi_one := by
      ext x
      exact congrArg (fun h : M.X.carrier →+ M.X.carrier => h x) M.X.psi_one
    psi_mul := fun m n => by
      ext x
      exact congrArg (fun h : M.X.carrier →+ M.X.carrier => h x) (M.X.psi_mul m n) }

private noncomputable def assocPsiRingToMonPsiModObj (R : AssocPsiRing) : Mon PsiMod :=
  let M : PsiMod :=
    { carrier := R.carrier
      addCommGroup := R.ring.toAddCommGroup
      psi := fun n => (R.psi n).toAddMonoidHom
      psi_one := by ext x; exact congrArg (fun h : R.carrier →+* R.carrier => h x) R.psi_one
      psi_mul := fun m n => by
        ext x; exact congrArg (fun h : R.carrier →+* R.carrier => h x) (R.psi_mul m n) }
  letI : MonObj M :=
    { one :=
        { toAddMonoidHom := (Int.castRingHom R.carrier).toAddMonoidHom
          map_psi := fun n k => by
            change (k : R.carrier) = R.psi n (k : R.carrier)
            exact (map_intCast (R.psi n) k).symm }
      mul :=
        { toAddMonoidHom :=
            (TensorProduct.lift (LinearMap.mul ℤ R.carrier)).toAddMonoidHom
          map_psi := fun n t => by
            refine TensorProduct.induction_on t (by rw [map_zero, map_zero, map_zero])
              (fun x y => ?_)
              (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, map_add, map_add, ht1, ht2])
            change R.psi n x * R.psi n y = R.psi n (x * y)
            exact (map_mul (R.psi n) x y).symm }
      one_mul := psiModHom_ext (tprod_addHom_ext (fun k x => by
        let k' : ℤ := k
        let x' : R.carrier := x
        change (k' : R.carrier) * x' = k' • x'
        exact (zsmul_eq_mul x' k').symm))
      mul_one := psiModHom_ext (tprod_addHom_ext (fun x k => by
        let k' : ℤ := k
        let x' : R.carrier := x
        change x' * (k' : R.carrier) = k' • x'
        exact (zsmul_eq_mul' x' k').symm))
      mul_assoc := psiModHom_ext (tprod_addHom_ext3L (fun a b c => by
        let a' : R.carrier := a
        let b' : R.carrier := b
        let c' : R.carrier := c
        change (a' * b') * c' = a' * (b' * c')
        exact mul_assoc a' b' c')) }
  Mon.mk M

private lemma assocPsiRing_realizable :
    RealizableAsMonOverAb.{1, 0} AssocPsiRing assocPsiRingForget := by
  let F1 : Mon PsiMod ⥤ AssocPsiRing :=
    { obj := monPsiModToAssocPsiRingObj
      map := fun {M N} f =>
        { toRingHom :=
            { toFun := f.hom.toAddMonoidHom
              map_one' := congrArg (fun h : 𝟙_ PsiMod ⟶ N.X => h.toAddMonoidHom (1 : ℤ))
                f.isMonHom_hom.one_hom
              map_mul' := fun x y =>
                congrArg (fun h : M.X ⊗ M.X ⟶ N.X => h.toAddMonoidHom (x ⊗ₜ[ℤ] y))
                  f.isMonHom_hom.mul_hom
              map_zero' := map_zero f.hom.toAddMonoidHom
              map_add' := map_add f.hom.toAddMonoidHom }
          map_psi := f.hom.map_psi }
      map_id := fun _ => by rfl
      map_comp := fun _ _ => by rfl }
  let F2 : AssocPsiRing ⥤ Mon PsiMod :=
    { obj := assocPsiRingToMonPsiModObj
      map := fun {R S} f =>
        Mon.Hom.mk'
          { toAddMonoidHom := f.toRingHom.toAddMonoidHom
            map_psi := f.map_psi }
          (psiModHom_ext (by ext k; exact map_intCast f.toRingHom k))
          (psiModHom_ext (by
            ext t
            refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun x y => ?_)
              (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2])
            let x' : R.carrier := x
            let y' : R.carrier := y
            exact map_mul f.toRingHom x' y'))
      map_id := fun _ => Mon.Hom.ext (psiModHom_ext rfl)
      map_comp := fun _ _ => Mon.Hom.ext (psiModHom_ext rfl) }
  let E : Mon PsiMod ≌ AssocPsiRing :=
    { functor := F1
      inverse := F2
      unitIso := NatIso.ofComponents (fun M =>
        { hom := Mon.Hom.mk'
            { toAddMonoidHom := AddMonoidHom.id M.X.carrier, map_psi := fun _ _ => rfl }
            (psiModHom_ext (by
              ext k
              let k' : ℤ := k
              letI : Ring M.X.carrier := (monPsiModToAssocPsiRingObj M).ring
              change (MonObj.one (X := M.X)).toAddMonoidHom k' = (k' : M.X.carrier)
              have h1 : k' = k' • (1 : ℤ) := by simp
              conv_lhs => rw [h1, map_zsmul]
              change k' • (1 : M.X.carrier) = (k' : M.X.carrier)
              exact zsmul_one k'))
            (psiModHom_ext (by
              ext t
              refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun _ _ => rfl)
                (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2])))
          inv := Mon.Hom.mk'
            { toAddMonoidHom := AddMonoidHom.id M.X.carrier, map_psi := fun _ _ => rfl }
            (psiModHom_ext (by
              ext k
              let k' : ℤ := k
              letI : Ring M.X.carrier := (monPsiModToAssocPsiRingObj M).ring
              change (k' : M.X.carrier) = (MonObj.one (X := M.X)).toAddMonoidHom k'
              have h1 : k' = k' • (1 : ℤ) := by simp
              conv_rhs => rw [h1, map_zsmul]
              change (k' : M.X.carrier) = k' • (1 : M.X.carrier)
              exact (zsmul_one k').symm))
            (psiModHom_ext (by
              ext t
              refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun _ _ => rfl)
                (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2])))
          hom_inv_id := Mon.Hom.ext (psiModHom_ext rfl)
          inv_hom_id := Mon.Hom.ext (psiModHom_ext rfl) })
        (fun _ => Mon.Hom.ext (psiModHom_ext rfl))
      counitIso := NatIso.ofComponents (fun R =>
        { hom :=
            { toRingHom :=
                { toFun := id
                  map_one' := map_one (Int.castRingHom R.carrier)
                  map_mul' := fun _ _ => rfl
                  map_zero' := rfl
                  map_add' := fun _ _ => rfl }
              map_psi := fun _ _ => rfl }
          inv :=
            { toRingHom :=
                { toFun := id
                  map_one' := (map_one (Int.castRingHom R.carrier)).symm
                  map_mul' := fun _ _ => rfl
                  map_zero' := rfl
                  map_add' := fun _ _ => rfl }
              map_psi := fun _ _ => rfl }
          hom_inv_id := rfl
          inv_hom_id := rfl })
        (fun _ => rfl)
      functor_unitIso_comp := fun _ => rfl }
  refine ⟨PsiMod, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    psiModForget, inferInstance, inferInstance, E, ⟨{
      iso := fun M =>
        { toAddEquiv := AddEquiv.refl M.X.carrier
          map_one := rfl
          map_mul := fun _ _ => rfl }
      naturality := fun _ _ => rfl }⟩⟩

private lemma psiRing_realizable :
    RealizableAsCommMonOverAb.{1, 0} PsiRing psiRingForget := by
  let F1 : CommMon PsiMod ⥤ PsiRing :=
    { obj := fun M =>
        let A := monPsiModToAssocPsiRingObj M.toMon
        letI : MonObj M.X := M.mon
        letI : IsCommMonObj M.X := M.comm
        let cr : CommRing M.X.carrier :=
          { toRing := A.ring
            mul_comm := fun a b =>
              (congrArg (fun m : M.X ⊗ M.X ⟶ M.X => m.toAddMonoidHom (a ⊗ₜ[ℤ] b))
                (IsCommMonObj.mul_comm (X := M.X))).symm }
        { carrier := A.carrier
          commRing := cr
          psi := A.psi
          psi_one := A.psi_one
          psi_mul := A.psi_mul }
      map := fun {M N} f =>
        { toRingHom :=
            { toFun := f.hom.hom.toAddMonoidHom
              map_one' := congrArg (fun h : 𝟙_ PsiMod ⟶ N.X => h.toAddMonoidHom (1 : ℤ))
                f.hom.isMonHom_hom.one_hom
              map_mul' := fun x y =>
                congrArg (fun h : M.X ⊗ M.X ⟶ N.X => h.toAddMonoidHom (x ⊗ₜ[ℤ] y))
                  f.hom.isMonHom_hom.mul_hom
              map_zero' := map_zero f.hom.hom.toAddMonoidHom
              map_add' := map_add f.hom.hom.toAddMonoidHom }
          map_psi := f.hom.hom.map_psi }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let F2 : PsiRing ⥤ CommMon PsiMod :=
    { obj := fun R =>
        let A : AssocPsiRing :=
          { carrier := R.carrier, ring := R.commRing.toRing,
            psi := R.psi, psi_one := R.psi_one, psi_mul := R.psi_mul }
        let M := assocPsiRingToMonPsiModObj A
        letI : MonObj M.X := M.mon
        letI : IsCommMonObj M.X :=
          ⟨psiModHom_ext (tprod_addHom_ext (fun a b => by
            let a' : R.carrier := a
            let b' : R.carrier := b
            change b' * a' = a' * b'
            exact mul_comm b' a'))⟩
        CommMon.mk M.X
      map := fun {R S} f =>
        CommMon.homMk <| Mon.Hom.mk'
          { toAddMonoidHom := f.toRingHom.toAddMonoidHom, map_psi := f.map_psi }
          (psiModHom_ext (by ext k; exact map_intCast f.toRingHom k))
          (psiModHom_ext (tprod_addHom_ext (fun x y => by
            let x' : R.carrier := x
            let y' : R.carrier := y
            exact map_mul f.toRingHom x' y')))
      map_id := fun _ => CommMon.hom_ext _ _ (psiModHom_ext rfl)
      map_comp := fun _ _ => CommMon.hom_ext _ _ (psiModHom_ext rfl) }
  let E : CommMon PsiMod ≌ PsiRing :=
    { functor := F1
      inverse := F2
      unitIso := NatIso.ofComponents (fun M =>
        { hom := CommMon.homMk <| Mon.Hom.mk'
            { toAddMonoidHom := AddMonoidHom.id M.X.carrier, map_psi := fun _ _ => rfl }
            (psiModHom_ext (by
              ext k
              let k' : ℤ := k
              letI : Ring M.X.carrier := (monPsiModToAssocPsiRingObj M.toMon).ring
              change (MonObj.one (X := M.X)).toAddMonoidHom k' = (k' : M.X.carrier)
              have h1 : k' = k' • (1 : ℤ) := by simp
              conv_lhs => rw [h1, map_zsmul]
              change k' • (1 : M.X.carrier) = (k' : M.X.carrier)
              exact zsmul_one k'))
            (psiModHom_ext (by
              ext t
              refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun _ _ => rfl)
                (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2])))
          inv := CommMon.homMk <| Mon.Hom.mk'
            { toAddMonoidHom := AddMonoidHom.id M.X.carrier, map_psi := fun _ _ => rfl }
            (psiModHom_ext (by
              ext k
              let k' : ℤ := k
              letI : Ring M.X.carrier := (monPsiModToAssocPsiRingObj M.toMon).ring
              change (k' : M.X.carrier) = (MonObj.one (X := M.X)).toAddMonoidHom k'
              have h1 : k' = k' • (1 : ℤ) := by simp
              conv_rhs => rw [h1, map_zsmul]
              change (k' : M.X.carrier) = k' • (1 : M.X.carrier)
              exact (zsmul_one k').symm))
            (psiModHom_ext (by
              ext t
              refine TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun _ _ => rfl)
                (fun t1 t2 ht1 ht2 => by rw [map_add, map_add, ht1, ht2])))
          hom_inv_id := CommMon.hom_ext _ _ (psiModHom_ext rfl)
          inv_hom_id := CommMon.hom_ext _ _ (psiModHom_ext rfl) })
        (fun _ => CommMon.hom_ext _ _ (psiModHom_ext rfl))
      counitIso := NatIso.ofComponents (fun R =>
        { hom :=
            { toRingHom :=
                { toFun := id
                  map_one' := map_one (Int.castRingHom R.carrier)
                  map_mul' := fun _ _ => rfl
                  map_zero' := rfl
                  map_add' := fun _ _ => rfl }
              map_psi := fun _ _ => rfl }
          inv :=
            { toRingHom :=
                { toFun := id
                  map_one' := (map_one (Int.castRingHom R.carrier)).symm
                  map_mul' := fun _ _ => rfl
                  map_zero' := rfl
                  map_add' := fun _ _ => rfl }
              map_psi := fun _ _ => rfl }
          hom_inv_id := rfl
          inv_hom_id := rfl })
        (fun _ => rfl)
      functor_unitIso_comp := fun _ => rfl }
  refine ⟨PsiMod, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, psiModForget, inferInstance, inferInstance, E, ⟨{
      iso := fun M =>
        { toAddEquiv := AddEquiv.refl M.X.carrier
          map_one := rfl
          map_mul := fun _ _ => rfl }
      naturality := fun _ _ => rfl }⟩⟩

/-! ### Section 2: Part 2 — `δ`-rings are NOT (commutative) monoids over `Ab` -/

private lemma int_sq_ne_prime {p : ℕ} (hp : p.Prime) (u : ℤ) : u * u ≠ (p : ℤ) := by
  intro h
  have hnat : u.natAbs * u.natAbs = p := by
    have h1 := congrArg Int.natAbs h
    simpa [Int.natAbs_mul] using h1
  have h1 : u.natAbs ∣ p := ⟨u.natAbs, hnat.symm⟩
  rcases hp.eq_one_or_self_of_dvd u.natAbs h1 with h0 | h0
  · rw [h0] at hnat; exact hp.ne_one hnat.symm
  · rw [h0] at hnat
    have : p * p = p * 1 := by simpa using hnat
    exact hp.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos this)

private lemma no_delta_on_sqrt_prime {p : ℕ} (hp : p.Prime) (R : DeltaRing p) (t : R.carrier)
    (ht2 : t * t = (p : R.carrier))
    (hlin : ∀ a b : ℤ, (a : R.carrier) + (b : R.carrier) * t = 0 → a = 0 ∧ b = 0)
    (hspan : ∀ r : R.carrier, ∃ a b : ℤ, r = (a : R.carrier) + (b : R.carrier) * t) : False := by
  let phi : R.carrier → R.carrier := fun x => x ^ p + (p : R.carrier) * R.delta x
  have hphi_zero : phi 0 = 0 := by
    simp [phi, zero_pow hp.ne_zero, R.delta_zero]
  have hphi_one : phi 1 = 1 := by
    simp [phi, R.delta_one]
  have hphi_add : ∀ x y : R.carrier, phi (x + y) = phi x + phi y := by
    intro x y
    dsimp only [phi]
    rw [R.delta_add, mul_sub, mul_add, Finset.mul_sum]
    have hsum : (x + y) ^ p = x ^ p + y ^ p +
        ∑ i ∈ Finset.Ioo 0 p, ((p.choose i : ℕ) : R.carrier) * x ^ i * y ^ (p - i) := by
      rw [add_pow]
      have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.succ_pos p)
      have hp_mem : p ∈ (Finset.range (p + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨hp.ne_zero, Finset.mem_range.mpr (Nat.lt_succ_self p)⟩
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hp_mem]
      have hrest : ((Finset.range (p + 1)).erase 0).erase p = Finset.Ioo 0 p := by
        ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]; omega
      rw [hrest]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
        pow_zero, mul_one, one_mul, Nat.cast_one]
      have hcongr : ∑ i ∈ Finset.Ioo 0 p, x ^ i * y ^ (p - i) * (p.choose i : R.carrier) =
          ∑ i ∈ Finset.Ioo 0 p, (p.choose i : R.carrier) * x ^ i * y ^ (p - i) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hcongr]; ring
    have hdiv : ∑ i ∈ Finset.Ioo 0 p,
          (p : R.carrier) * (((p.choose i / p : ℕ) : R.carrier) * x ^ i * y ^ (p - i)) =
        ∑ i ∈ Finset.Ioo 0 p, ((p.choose i : ℕ) : R.carrier) * x ^ i * y ^ (p - i) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_Ioo] at hi
      have hdvd : p ∣ p.choose i := hp.dvd_choose_self hi.1.ne' hi.2
      have hmul : (p : R.carrier) * ((p.choose i / p : ℕ) : R.carrier) =
          ((p.choose i : ℕ) : R.carrier) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
      calc (p : R.carrier) * (((p.choose i / p : ℕ) : R.carrier) * x ^ i * y ^ (p - i))
          = ((p : R.carrier) * ((p.choose i / p : ℕ) : R.carrier)) * x ^ i * y ^ (p - i) := by
              ring
        _ = ((p.choose i : ℕ) : R.carrier) * x ^ i * y ^ (p - i) := by rw [hmul]
    rw [hsum, hdiv]; ring
  have hphi_mul : ∀ x y : R.carrier, phi (x * y) = phi x * phi y := by
    intro x y
    dsimp only [phi]
    rw [mul_pow, R.delta_mul]; ring
  let phiHom : R.carrier →+* R.carrier :=
    { toFun := phi, map_one' := hphi_one, map_mul' := hphi_mul,
      map_zero' := hphi_zero, map_add' := hphi_add }
  obtain ⟨u, v, huv⟩ := hspan (phi t)
  have hphip : phi (p : R.carrier) = (p : R.carrier) := map_natCast phiHom p
  have hsq : ((u * u + (p : ℤ) * (v * v) - (p : ℤ) : ℤ) : R.carrier) +
      ((2 * u * v : ℤ) : R.carrier) * t = 0 := by
    have h1 : (p : R.carrier) = phi t * phi t := by
      rw [← hphip, ← ht2, hphi_mul]
    rw [huv] at h1
    have h2 : ((u : R.carrier) + (v : R.carrier) * t) * ((u : R.carrier) + (v : R.carrier) * t) =
        ((u : R.carrier) * (u : R.carrier) +
          (p : R.carrier) * ((v : R.carrier) * (v : R.carrier))) +
          (2 * (u : R.carrier) * (v : R.carrier)) * t := by
      calc ((u : R.carrier) + (v : R.carrier) * t) * ((u : R.carrier) + (v : R.carrier) * t)
          = (u : R.carrier) * (u : R.carrier) + (v : R.carrier) * (v : R.carrier) * (t * t) +
              (2 * (u : R.carrier) * (v : R.carrier)) * t := by ring
        _ = _ := by rw [ht2]; ring
    rw [h2] at h1
    push_cast
    have h3 : (u : R.carrier) * (u : R.carrier) +
        (p : R.carrier) * ((v : R.carrier) * (v : R.carrier)) -
        (p : R.carrier) + 2 * (u : R.carrier) * (v : R.carrier) * t =
        ((u : R.carrier) * (u : R.carrier) + (p : R.carrier) * ((v : R.carrier) * (v : R.carrier)) +
          2 * (u : R.carrier) * (v : R.carrier) * t) - (p : R.carrier) := by ring
    rw [h3, ← h1, sub_self]
  obtain ⟨hreal, himag⟩ := hlin _ _ hsq
  have hu0 : u = 0 := by
    rcases mul_eq_zero.mp himag with h2u | hv0
    · omega
    · rw [hv0] at hreal
      have : u * u = (p : ℤ) := by linarith
      exact False.elim (int_sq_ne_prime hp u this)
  rw [hu0] at hreal
  have hv2 : v * v = 1 := by
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hfac : (p : ℤ) * (v * v - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hpz | hv1
    · exact absurd hpz hp0
    · linarith
  obtain ⟨d0, d1, hd⟩ := hspan (R.delta t)
  -- Express `t ^ p` as `c0 + c1 * t` with `p ∣ c1`
  have htp : ∃ a0 a1 : ℤ, t ^ p = (a0 : R.carrier) + (a1 : R.carrier) * t ∧ (p : ℤ) ∣ a1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · refine ⟨2, 0, ?_, dvd_zero _⟩
      simp [sq, ht2]
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 2 * k + 1 := ⟨p / 2, by omega⟩
      have hk_pos : 1 ≤ k := by have := hp.two_le; omega
      refine ⟨0, (p : ℤ) ^ k, ?_, dvd_pow_self _ (by omega)⟩
      calc t ^ p = t ^ (2 * k + 1) := congrArg (t ^ ·) hk
        _ = (t * t) ^ k * t := by rw [pow_succ, pow_mul, sq]
        _ = (p : R.carrier) ^ k * t := by rw [ht2]
        _ = ((0 : ℤ) : R.carrier) + (((p : ℤ) ^ k : ℤ) : R.carrier) * t := by push_cast; ring
  obtain ⟨a0, a1, htp_eq, hp_dvd_a1⟩ := htp
  have hcomp : ((a0 + (p : ℤ) * d0 - u : ℤ) : R.carrier) +
      ((a1 + (p : ℤ) * d1 - v : ℤ) : R.carrier) * t = 0 := by
    have h1 : (u : R.carrier) + (v : R.carrier) * t = t ^ p + (p : R.carrier) * R.delta t :=
      huv.symm
    rw [htp_eq, hd] at h1
    push_cast
    have h2 : (a0 : R.carrier) + (p : R.carrier) * (d0 : R.carrier) - (u : R.carrier) +
        ((a1 : R.carrier) + (p : R.carrier) * (d1 : R.carrier) - (v : R.carrier)) * t =
        ((a0 : R.carrier) + (a1 : R.carrier) * t +
          (p : R.carrier) * ((d0 : R.carrier) + (d1 : R.carrier) * t)) -
        ((u : R.carrier) + (v : R.carrier) * t) := by ring
    rw [h2, h1, sub_self]
  have hv_eq : v = a1 + (p : ℤ) * d1 := by
    have := (hlin _ _ hcomp).2
    linarith
  have hp_dvd_v : (p : ℤ) ∣ v := by
    rw [hv_eq]
    exact dvd_add hp_dvd_a1 (dvd_mul_right _ _)
  have hp_dvd_one : (p : ℤ) ∣ 1 := by
    rw [← hv2]
    exact dvd_mul_of_dvd_left hp_dvd_v v
  have hp_le : p ≤ 1 := by
    have := Int.natAbs_dvd_natAbs.mpr hp_dvd_one
    exact Nat.le_of_dvd (by decide) (by simpa using this)
  exact absurd hp_le (by have := hp.two_le; omega)

private lemma deltaRing_not_realizable_mon {p : ℕ} (hp : p.Prime) :
    ¬ RealizableAsMonOverAb.{u, v} (DeltaRing p)
        (deltaRingForget p ⋙ forget₂ CommRingCat.{0} RingCat.{0}) := by
  rintro ⟨C, _, _, _, _, _, U, _, _, E, ⟨hiso⟩⟩
  let M := quadMon C (p : ℤ) 0
  let R : DeltaRing p := E.functor.obj M
  obtain ⟨t, ht2, hlin, hspan⟩ :=
    @quadMon_ring_basis C _ _ _ _ _ U _ _ (p : ℤ) 0 R.carrier R.commRing.toRing (hiso.iso M)
  have ht2' : t * t = (p : R.carrier) := by
    rw [ht2, Int.cast_zero, zero_mul, add_zero, Int.cast_natCast]
  exact no_delta_on_sqrt_prime hp R t ht2' hlin hspan

private lemma deltaRing_not_realizable_commMon {p : ℕ} (hp : p.Prime) :
    ¬ RealizableAsCommMonOverAb.{u, v} (DeltaRing p) (deltaRingForget p) := by
  rintro ⟨C, _, _, _, _, _, _, U, _, _, E, ⟨hiso⟩⟩
  let M := quadCommMon C (p : ℤ) 0
  let R : DeltaRing p := E.functor.obj M
  obtain ⟨t, ht2, hlin, hspan⟩ :=
    @quadMon_ring_basis C _ _ _ _ _ U _ _ (p : ℤ) 0 R.carrier R.commRing.toRing (hiso.iso M)
  have ht2' : t * t = (p : R.carrier) := by
    rw [ht2, Int.cast_zero, zero_mul, add_zero, Int.cast_natCast]
  exact no_delta_on_sqrt_prime hp R t ht2' hlin hspan

/-! ### Section 3: Part 3 — `λ`-rings are NOT (commutative) monoids over `Ab` -/

private noncomputable def mulPoly2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℤ :=
  MvPolynomial.X (Sum.inl 0) ^ 2 * MvPolynomial.X (Sum.inr 1) +
  MvPolynomial.X (Sum.inr 0) ^ 2 * MvPolynomial.X (Sum.inl 1) -
  2 * MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 1)

private lemma isUniversalMulPoly_two : IsUniversalMulPoly 2 mulPoly2 := by
  unfold IsUniversalMulPoly mulPoly2 esymmPoly
  have hL :
      MvPolynomial.aeval
        (Sum.elim
          (fun k : Fin 2 => MvPolynomial.rename Sum.inl
            (∑ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard (k.1 + 1),
              ∏ i ∈ S, MvPolynomial.X i))
          (fun k : Fin 2 => MvPolynomial.rename Sum.inr
            (∑ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard (k.1 + 1),
              ∏ i ∈ S, MvPolynomial.X i)))
        (MvPolynomial.X (Sum.inl (0 : Fin 2)) ^ 2 * MvPolynomial.X (Sum.inr (1 : Fin 2)) +
         MvPolynomial.X (Sum.inr (0 : Fin 2)) ^ 2 * MvPolynomial.X (Sum.inl (1 : Fin 2)) -
         (2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℤ) * MvPolynomial.X (Sum.inl (1 : Fin 2)) *
           MvPolynomial.X (Sum.inr (1 : Fin 2))) =
      (MvPolynomial.X (Sum.inl (0 : Fin 2)) + MvPolynomial.X (Sum.inl (1 : Fin 2))) ^ 2 *
        (MvPolynomial.X (Sum.inr (0 : Fin 2)) * MvPolynomial.X (Sum.inr (1 : Fin 2))) +
      (MvPolynomial.X (Sum.inr (0 : Fin 2)) + MvPolynomial.X (Sum.inr (1 : Fin 2))) ^ 2 *
        (MvPolynomial.X (Sum.inl (0 : Fin 2)) * MvPolynomial.X (Sum.inl (1 : Fin 2))) -
      (2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℤ) *
        (MvPolynomial.X (Sum.inl (0 : Fin 2)) * MvPolynomial.X (Sum.inl (1 : Fin 2))) *
        (MvPolynomial.X (Sum.inr (0 : Fin 2)) * MvPolynomial.X (Sum.inr (1 : Fin 2))) := by
    have he1 : (Finset.univ : Finset (Fin 2)).powersetCard 1 =
        {{(0 : Fin 2)}, {(1 : Fin 2)}} := by decide
    have he2 : (Finset.univ : Finset (Fin 2)).powersetCard 2 =
        {{(0 : Fin 2), (1 : Fin 2)}} := by decide
    have hne_pair : ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {(1 : Fin 2)} := by decide
    have hne01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
      Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, he1, he2,
      Finset.sum_pair hne_pair, Finset.sum_singleton, Finset.prod_singleton,
      Finset.prod_pair hne01, MvPolynomial.rename_X, map_add, map_mul]
  have hR_set : (Finset.univ : Finset (Fin 2 × Fin 2)).powersetCard 2 =
      {{(0, 0), (0, 1)}, {(0, 0), (1, 0)}, {(0, 0), (1, 1)},
       {(0, 1), (1, 0)}, {(0, 1), (1, 1)}, {(1, 0), (1, 1)}} := by decide
  rw [hL, hR_set]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  repeat rw [Finset.prod_pair (by decide)]
  ring

private lemma no_lambda_on_sqrt2 (R : LambdaRing) (t : R.carrier)
    (ht2 : t * t = (2 : R.carrier))
    (hlin : ∀ a b : ℤ, (a : R.carrier) + (b : R.carrier) * t = 0 → a = 0 ∧ b = 0)
    (hspan : ∀ r : R.carrier, ∃ a b : ℤ, r = (a : R.carrier) + (b : R.carrier) * t) : False := by
  have hadd2 : ∀ x y : R.carrier, R.lam 2 (x + y) = R.lam 2 x + x * y + R.lam 2 y := by
    intro x y
    have h := R.lam_add 2 x y
    have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [hanti] at h
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, not_false_eq_true, R.lam_zero, R.lam_one, one_mul, mul_one,
      Nat.reduceEqDiff, and_false, false_and, or_self] at h
    rw [h]; ring
  have hmul2 : ∀ x y : R.carrier,
      R.lam 2 (x * y) = x ^ 2 * R.lam 2 y + y ^ 2 * R.lam 2 x - 2 * R.lam 2 x * R.lam 2 y := by
    intro x y
    have h := R.lam_mul 2 mulPoly2 isUniversalMulPoly_two x y
    simp only [mulPoly2, map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
      Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, R.lam_one] at h
    exact h
  let psi2 : R.carrier → R.carrier := fun x => x ^ 2 - 2 * R.lam 2 x
  have hpsi_one : psi2 1 = 1 := by
    simp [psi2, R.lam_one_ring 2 le_rfl]
  have hpsi_add : ∀ x y : R.carrier, psi2 (x + y) = psi2 x + psi2 y := by
    intro x y; dsimp only [psi2]; rw [hadd2]; ring
  have hpsi_mul : ∀ x y : R.carrier, psi2 (x * y) = psi2 x * psi2 y := by
    intro x y; dsimp only [psi2]; rw [hmul2]; ring
  have hpsi_two : psi2 2 = 2 := by
    calc psi2 2 = psi2 (1 + 1) := by norm_num
      _ = psi2 1 + psi2 1 := hpsi_add 1 1
      _ = 1 + 1 := by rw [hpsi_one]
      _ = 2 := by norm_num
  obtain ⟨u, v, huv⟩ := hspan (psi2 t)
  have hsq : ((u * u + 2 * (v * v) - 2 : ℤ) : R.carrier) +
      ((2 * u * v : ℤ) : R.carrier) * t = 0 := by
    have h1 : (2 : R.carrier) = psi2 t * psi2 t := by
      rw [← hpsi_two, ← ht2, hpsi_mul]
    rw [huv] at h1
    have h2 : ((u : R.carrier) + (v : R.carrier) * t) * ((u : R.carrier) + (v : R.carrier) * t) =
        ((u : R.carrier) * (u : R.carrier) + 2 * ((v : R.carrier) * (v : R.carrier))) +
          (2 * (u : R.carrier) * (v : R.carrier)) * t := by
      calc ((u : R.carrier) + (v : R.carrier) * t) * ((u : R.carrier) + (v : R.carrier) * t)
          = (u : R.carrier) * (u : R.carrier) + (v : R.carrier) * (v : R.carrier) * (t * t) +
              (2 * (u : R.carrier) * (v : R.carrier)) * t := by ring
        _ = _ := by rw [ht2]; ring
    rw [h2] at h1
    push_cast
    have h3 : (u : R.carrier) * (u : R.carrier) + 2 * ((v : R.carrier) * (v : R.carrier)) - 2 +
        2 * (u : R.carrier) * (v : R.carrier) * t =
        ((u : R.carrier) * (u : R.carrier) + 2 * ((v : R.carrier) * (v : R.carrier)) +
          2 * (u : R.carrier) * (v : R.carrier) * t) - 2 := by ring
    rw [h3, ← h1, sub_self]
  obtain ⟨hreal, himag⟩ := hlin _ _ hsq
  have hu0 : u = 0 := by
    rcases mul_eq_zero.mp himag with h2u | hv0
    · omega
    · rw [hv0] at hreal
      have : u * u = (2 : ℤ) := by linarith
      exact False.elim (int_sq_ne_prime Nat.prime_two u this)
  rw [hu0] at hreal
  have hv2 : v * v = 1 := by nlinarith
  obtain ⟨d0, d1, hd⟩ := hspan (R.lam 2 t)
  have hcomp : ((2 - 2 * d0 - u : ℤ) : R.carrier) + ((-2 * d1 - v : ℤ) : R.carrier) * t = 0 := by
    have h1 : (u : R.carrier) + (v : R.carrier) * t = t ^ 2 - 2 * R.lam 2 t := huv.symm
    rw [sq, ht2, hd] at h1
    push_cast
    have h2 : (2 : R.carrier) - 2 * (d0 : R.carrier) - (u : R.carrier) +
        (-2 * (d1 : R.carrier) - (v : R.carrier)) * t =
        ((2 : R.carrier) - 2 * ((d0 : R.carrier) + (d1 : R.carrier) * t)) -
        ((u : R.carrier) + (v : R.carrier) * t) := by ring
    rw [h2, h1, sub_self]
  have hv_eq : v = -2 * d1 := by
    have := (hlin _ _ hcomp).2
    linarith
  have hdvd : (2 : ℤ) ∣ 1 := ⟨2 * d1 * d1, by rw [hv_eq] at hv2; linarith⟩
  omega

private lemma lambdaRing_not_realizable_mon :
    ¬ RealizableAsMonOverAb.{u, v} LambdaRing
        (lambdaRingForget ⋙ forget₂ CommRingCat.{0} RingCat.{0}) := by
  rintro ⟨C, _, _, _, _, _, U, _, _, E, ⟨hiso⟩⟩
  let M := quadMon C 2 0
  let R : LambdaRing := E.functor.obj M
  obtain ⟨t, ht2, hlin, hspan⟩ :=
    @quadMon_ring_basis C _ _ _ _ _ U _ _ 2 0 R.carrier R.commRing.toRing (hiso.iso M)
  have ht2' : t * t = (2 : R.carrier) := by
    rw [ht2, Int.cast_zero, zero_mul, add_zero, Int.cast_ofNat]
  exact no_lambda_on_sqrt2 R t ht2' hlin hspan

private lemma lambdaRing_not_realizable_commMon :
    ¬ RealizableAsCommMonOverAb.{u, v} LambdaRing lambdaRingForget := by
  rintro ⟨C, _, _, _, _, _, _, U, _, _, E, ⟨hiso⟩⟩
  let M := quadCommMon C 2 0
  let R : LambdaRing := E.functor.obj M
  obtain ⟨t, ht2, hlin, hspan⟩ :=
    @quadMon_ring_basis C _ _ _ _ _ U _ _ 2 0 R.carrier R.commRing.toRing (hiso.iso M)
  have ht2' : t * t = (2 : R.carrier) := by
    rw [ht2, Int.cast_zero, zero_mul, add_zero, Int.cast_ofNat]
  exact no_lambda_on_sqrt2 R t ht2' hlin hspan

/-! ### Section 5: Part 5 — Cocartesian collapse (essentiality of additivity) -/

private noncomputable abbrev cocartMonoidal (D : Type u) [Category.{v} D]
    [HasInitial D] [HasBinaryCoproducts D] : MonoidalCategory D where
  tensorObj X Y := X ⨿ Y
  whiskerLeft X _ _ f := coprod.map (𝟙 X) f
  whiskerRight f Y := coprod.map f (𝟙 Y)
  tensorUnit := ⊥_ D
  associator X Y Z :=
    { hom := coprod.desc (coprod.desc coprod.inl (coprod.inl ≫ coprod.inr))
               (coprod.inr ≫ coprod.inr)
      inv := coprod.desc (coprod.inl ≫ coprod.inl)
               (coprod.desc (coprod.inr ≫ coprod.inl) coprod.inr)
      hom_inv_id := by
        apply coprod.hom_ext
        · apply coprod.hom_ext <;>
            simp only [Category.assoc, coprod.inl_desc, coprod.inr_desc,
              coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]
        · simp only [Category.assoc, coprod.inl_desc, coprod.inr_desc,
            coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]
      inv_hom_id := by
        apply coprod.hom_ext
        · simp only [Category.assoc, coprod.inl_desc, coprod.inr_desc,
            coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]
        · apply coprod.hom_ext <;>
            simp only [Category.assoc, coprod.inl_desc, coprod.inr_desc,
              coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id] }
  leftUnitor X :=
    { hom := coprod.desc (initial.to X) (𝟙 X)
      inv := coprod.inr
      hom_inv_id := by
        apply coprod.hom_ext
        · exact initial.hom_ext _ _
        · simp only [Category.assoc, coprod.inr_desc, coprod.inr_desc_assoc,
            Category.id_comp, Category.comp_id]
      inv_hom_id := by simp only [coprod.inr_desc] }
  rightUnitor X :=
    { hom := coprod.desc (𝟙 X) (initial.to X)
      inv := coprod.inl
      hom_inv_id := by
        apply coprod.hom_ext
        · simp only [Category.assoc, coprod.inl_desc, coprod.inl_desc_assoc,
            Category.id_comp, Category.comp_id]
        · exact initial.hom_ext _ _
      inv_hom_id := by simp only [coprod.inl_desc] }
  id_tensorHom_id X Y := by
    apply coprod.hom_ext <;>
      simp only [Category.assoc, coprod.inl_map, coprod.inr_map,
        coprod.inl_map_assoc, coprod.inr_map_assoc, Category.id_comp, Category.comp_id]
  tensorHom_comp_tensorHom f1 f2 g1 g2 := by
    apply coprod.hom_ext <;>
      simp only [Category.assoc, coprod.inl_map, coprod.inr_map,
        coprod.inl_map_assoc, coprod.inr_map_assoc, Category.id_comp, Category.comp_id]
  whiskerLeft_id X Y := by apply coprod.hom_ext <;> simp
  id_whiskerRight X Y := by apply coprod.hom_ext <;> simp
  associator_naturality f g h := by
    apply coprod.hom_ext
    · apply coprod.hom_ext <;>
        simp only [Category.assoc, coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc,
          coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map, coprod.inl_map_assoc,
          coprod.inr_map_assoc, Category.id_comp, Category.comp_id]
    · simp only [Category.assoc, coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc,
        coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map, coprod.inl_map_assoc,
        coprod.inr_map_assoc, Category.id_comp, Category.comp_id]
  leftUnitor_naturality f := by
    apply coprod.hom_ext
    · exact initial.hom_ext _ _
    · simp only [Category.assoc, coprod.inr_map, coprod.inr_map_assoc, coprod.inr_desc,
        coprod.inr_desc_assoc, Category.id_comp, Category.comp_id]
  rightUnitor_naturality f := by
    apply coprod.hom_ext
    · simp only [Category.assoc, coprod.inl_map, coprod.inl_map_assoc, coprod.inl_desc,
        coprod.inl_desc_assoc, Category.id_comp, Category.comp_id]
    · exact initial.hom_ext _ _
  pentagon W X Y Z := by
    apply coprod.hom_ext
    · apply coprod.hom_ext
      · apply coprod.hom_ext <;>
          simp only [Category.assoc, coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc,
            coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map, coprod.inl_map_assoc,
            coprod.inr_map_assoc, Category.id_comp, Category.comp_id]
      · simp only [Category.assoc, coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc,
          coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map, coprod.inl_map_assoc,
          coprod.inr_map_assoc, Category.id_comp, Category.comp_id]
    · simp only [Category.assoc, coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc,
        coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map, coprod.inl_map_assoc,
        coprod.inr_map_assoc, Category.id_comp, Category.comp_id]
  triangle X Y := by
    apply coprod.hom_ext
    · apply coprod.hom_ext
      · simp only [Category.assoc, coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc,
          coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map, coprod.inl_map_assoc,
          coprod.inr_map_assoc, Category.id_comp, Category.comp_id]
      · exact initial.hom_ext _ _
    · simp only [Category.assoc, coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc,
        coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map, coprod.inl_map_assoc,
        coprod.inr_map_assoc, Category.id_comp, Category.comp_id]

private noncomputable abbrev cocartSymmetric (D : Type u) [Category.{v} D]
    [HasInitial D] [HasBinaryCoproducts D] :
    @SymmetricCategory D _ (cocartMonoidal D) := by
  letI m : MonoidalCategory D := cocartMonoidal D
  have hwl : ∀ {A B C : D} (f : B ⟶ C), A ◁ f = coprod.map (𝟙 A) f := fun _ => rfl
  have hwr : ∀ {A B C : D} (f : A ⟶ B), f ▷ C = coprod.map f (𝟙 C) := fun _ => rfl
  have hα : ∀ A B C : D, (α_ A B C).hom =
      coprod.desc (coprod.desc coprod.inl (coprod.inl ≫ coprod.inr)) (coprod.inr ≫ coprod.inr) :=
    fun _ _ _ => rfl
  have hαi : ∀ A B C : D, (α_ A B C).inv =
      coprod.desc (coprod.inl ≫ coprod.inl) (coprod.desc (coprod.inr ≫ coprod.inl) coprod.inr) :=
    fun _ _ _ => rfl
  have hid : ∀ A B : D, 𝟙 (A ⊗ B) = 𝟙 (A ⨿ B) := fun _ _ => rfl
  exact
    { braiding := fun X Y =>
        { hom := coprod.desc coprod.inr coprod.inl
          inv := coprod.desc coprod.inr coprod.inl
          hom_inv_id := by
            apply coprod.hom_ext <;>
              simp only [hid, Category.assoc, coprod.inl_desc, coprod.inr_desc,
                coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]
          inv_hom_id := by
            apply coprod.hom_ext <;>
              simp only [hid, Category.assoc, coprod.inl_desc, coprod.inr_desc,
                coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id] }
      braiding_naturality_left := fun f Z => by
        apply coprod.hom_ext <;>
          simp only [hwl, hwr, Category.assoc, coprod.inl_desc, coprod.inr_desc,
            coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
            coprod.inl_map_assoc, coprod.inr_map_assoc, Category.id_comp, Category.comp_id]
      braiding_naturality_right := fun X {_ _} f => by
        apply coprod.hom_ext <;>
          simp only [hwl, hwr, Category.assoc, coprod.inl_desc, coprod.inr_desc,
            coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
            coprod.inl_map_assoc, coprod.inr_map_assoc, Category.id_comp, Category.comp_id]
      hexagon_forward := fun X Y Z => by
        apply coprod.hom_ext
        · apply coprod.hom_ext <;>
            (simp only [hwl, hwr, hα, Category.assoc, coprod.inl_desc, coprod.inr_desc,
              coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
              coprod.inl_map_assoc, coprod.inr_map_assoc, Category.id_comp, Category.comp_id]; rfl)
        · simp only [hwl, hwr, hα, Category.assoc, coprod.inl_desc, coprod.inr_desc,
            coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
            coprod.inl_map_assoc, coprod.inr_map_assoc, Category.id_comp, Category.comp_id]; rfl
      hexagon_reverse := fun X Y Z => by
        apply coprod.hom_ext
        · simp only [hwl, hwr, hαi, Category.assoc, coprod.inl_desc, coprod.inr_desc,
            coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
            coprod.inl_map_assoc, coprod.inr_map_assoc, Category.id_comp, Category.comp_id]; rfl
        · apply coprod.hom_ext <;>
            (simp only [hwl, hwr, hαi, Category.assoc, coprod.inl_desc, coprod.inr_desc,
              coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
              coprod.inl_map_assoc, coprod.inr_map_assoc, Category.id_comp, Category.comp_id]; rfl)
      symmetry := fun X Y => by
        apply coprod.hom_ext <;>
          simp only [hid, Category.assoc, coprod.inl_desc, coprod.inr_desc,
            coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id] }

private lemma cocartesian_collapse (D : Type u) [Category.{v} D]
    [HasInitial D] [HasBinaryCoproducts D] :
    ∃ (m : MonoidalCategory D) (_ : @SymmetricCategory D _ m),
      (@MonoidalCategoryStruct.tensorUnit D _ m.toMonoidalCategoryStruct = ⊥_ D) ∧
      (∀ X Y : D,
        @MonoidalCategoryStruct.tensorObj D _ m.toMonoidalCategoryStruct X Y = (X ⨿ Y)) ∧
      (@Mon.forget D _ m).IsEquivalence ∧
      (@CommMon.forget₂Mon D _ m _ ⋙ @Mon.forget D _ m).IsEquivalence := by
  letI m : MonoidalCategory D := cocartMonoidal D
  letI sym : SymmetricCategory D := cocartSymmetric D
  have hwl : ∀ {A B C : D} (f : B ⟶ C), A ◁ f = coprod.map (𝟙 A) f := fun _ => rfl
  have hwr : ∀ {A B C : D} (f : A ⟶ B), f ▷ C = coprod.map f (𝟙 C) := fun _ => rfl
  have hass : ∀ A B C : D, (α_ A B C).hom =
      coprod.desc (coprod.desc coprod.inl (coprod.inl ≫ coprod.inr)) (coprod.inr ≫ coprod.inr) :=
    fun _ _ _ => rfl
  have hlun : ∀ A : D, (λ_ A).hom = coprod.desc (initial.to A) (𝟙 A) := fun _ => rfl
  have hrun : ∀ A : D, (ρ_ A).hom = coprod.desc (𝟙 A) (initial.to A) := fun _ => rfl
  have hbra : ∀ A B : D, (β_ A B).hom = coprod.desc coprod.inr coprod.inl := fun _ _ => rfl
  refine ⟨m, sym, rfl, fun _ _ => rfl, ?_, ?_⟩
  · -- `Mon.forget D` is an equivalence
    let invF : D ⥤ Mon D :=
      { obj := fun X =>
          letI : MonObj X :=
            { one := initial.to X
              mul := coprod.desc (𝟙 X) (𝟙 X)
              one_mul := by
                apply coprod.hom_ext
                · exact initial.hom_ext _ _
                · simp only [hwr, hlun, Category.assoc, coprod.inr_map_assoc, coprod.inr_desc,
                    Category.id_comp, Category.comp_id]
              mul_one := by
                apply coprod.hom_ext
                · simp only [hwl, hrun, Category.assoc, coprod.inl_map_assoc, coprod.inl_desc,
                    Category.id_comp, Category.comp_id]
                · exact initial.hom_ext _ _
              mul_assoc := by
                apply coprod.hom_ext
                · apply coprod.hom_ext <;>
                    simp only [hwl, hwr, hass, Category.assoc, coprod.inl_map_assoc,
                      coprod.inr_map_assoc, coprod.inl_desc, coprod.inr_desc,
                      coprod.inl_desc_assoc, coprod.inr_desc_assoc,
                      Category.id_comp, Category.comp_id]
                · simp only [hwl, hwr, hass, Category.assoc, coprod.inl_map_assoc,
                    coprod.inr_map_assoc, coprod.inl_desc, coprod.inr_desc,
                    coprod.inl_desc_assoc, coprod.inr_desc_assoc,
                    Category.id_comp, Category.comp_id] }
          Mon.mk X
        map := fun f =>
          Mon.Hom.mk' f (initial.hom_ext _ _) (by
            change coprod.desc (𝟙 _) (𝟙 _) ≫ f = (f ⊗ₘ f) ≫ coprod.desc (𝟙 _) (𝟙 _)
            apply coprod.hom_ext <;>
              simp only [MonoidalCategory.tensorHom_def, hwl, hwr, Category.assoc,
                coprod.inl_map_assoc, coprod.inr_map_assoc, coprod.inl_desc, coprod.inr_desc,
                coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp, Category.comp_id])
        map_id := fun _ => Mon.Hom.ext rfl
        map_comp := fun _ _ => Mon.Hom.ext rfl }
    have huniq_mul : ∀ (M : Mon D),
        @MonObj.mul D _ m M.X M.mon = coprod.desc (𝟙 M.X) (𝟙 M.X) := fun M => by
      letI : MonObj M.X := M.mon
      apply coprod.hom_ext
      · have h1 := congrArg (coprod.inl ≫ ·) (MonObj.mul_one (X := M.X))
        change coprod.inl ≫ coprod.map (𝟙 M.X) (MonObj.one (X := M.X)) ≫ MonObj.mul (X := M.X) =
          coprod.inl ≫ coprod.desc (𝟙 M.X) (initial.to M.X) at h1
        simp only [coprod.inl_map_assoc, coprod.inl_desc, Category.id_comp] at h1
        rw [h1, coprod.inl_desc]
      · have h2 := congrArg (coprod.inr ≫ ·) (MonObj.one_mul (X := M.X))
        change coprod.inr ≫ coprod.map (MonObj.one (X := M.X)) (𝟙 M.X) ≫ MonObj.mul (X := M.X) =
          coprod.inr ≫ coprod.desc (initial.to M.X) (𝟙 M.X) at h2
        simp only [coprod.inr_map_assoc, coprod.inr_desc, Category.id_comp] at h2
        rw [h2, coprod.inr_desc]
    let eqv : Mon D ≌ D :=
      { functor := Mon.forget D
        inverse := invF
        unitIso := NatIso.ofComponents (fun M =>
          { hom := Mon.Hom.mk' (𝟙 M.X) (initial.hom_ext _ _) (by
              have hM := huniq_mul M
              change @MonObj.mul D _ m M.X M.mon ≫ 𝟙 M.X =
                (𝟙 M.X ⊗ₘ 𝟙 M.X) ≫ coprod.desc (𝟙 M.X) (𝟙 M.X)
              rw [hM, id_tensorHom_id, Category.id_comp, Category.comp_id])
            inv := Mon.Hom.mk' (𝟙 M.X) (initial.hom_ext _ _) (by
              have hM := huniq_mul M
              change coprod.desc (𝟙 M.X) (𝟙 M.X) ≫ 𝟙 M.X =
                (𝟙 M.X ⊗ₘ 𝟙 M.X) ≫ @MonObj.mul D _ m M.X M.mon
              rw [hM, id_tensorHom_id, Category.id_comp, Category.comp_id])
            hom_inv_id := Mon.Hom.ext (Category.id_comp _)
            inv_hom_id := Mon.Hom.ext (Category.id_comp _) })
          (fun _ => Mon.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm))
        counitIso := Iso.refl _
        functor_unitIso_comp := fun _ => Category.id_comp _ }
    exact eqv.isEquivalence_functor
  · -- `CommMon.forget₂Mon D ⋙ Mon.forget D` is an equivalence
    let invF : D ⥤ CommMon D :=
      { obj := fun X =>
          letI : MonObj X :=
            { one := initial.to X
              mul := coprod.desc (𝟙 X) (𝟙 X)
              one_mul := by
                apply coprod.hom_ext
                · exact initial.hom_ext _ _
                · simp only [hwr, hlun, Category.assoc, coprod.inr_map_assoc, coprod.inr_desc,
                    Category.id_comp, Category.comp_id]
              mul_one := by
                apply coprod.hom_ext
                · simp only [hwl, hrun, Category.assoc, coprod.inl_map_assoc, coprod.inl_desc,
                    Category.id_comp, Category.comp_id]
                · exact initial.hom_ext _ _
              mul_assoc := by
                apply coprod.hom_ext
                · apply coprod.hom_ext <;>
                    simp only [hwl, hwr, hass, Category.assoc, coprod.inl_map_assoc,
                      coprod.inr_map_assoc, coprod.inl_desc, coprod.inr_desc,
                      coprod.inl_desc_assoc, coprod.inr_desc_assoc,
                      Category.id_comp, Category.comp_id]
                · simp only [hwl, hwr, hass, Category.assoc, coprod.inl_map_assoc,
                    coprod.inr_map_assoc, coprod.inl_desc, coprod.inr_desc,
                    coprod.inl_desc_assoc, coprod.inr_desc_assoc,
                    Category.id_comp, Category.comp_id] }
          letI : IsCommMonObj X :=
            ⟨by
              change (β_ X X).hom ≫ coprod.desc (𝟙 X) (𝟙 X) = coprod.desc (𝟙 X) (𝟙 X)
              apply coprod.hom_ext <;>
                simp only [hbra, Category.assoc, coprod.inl_desc, coprod.inr_desc,
                  coprod.inl_desc_assoc, coprod.inr_desc_assoc]⟩
          CommMon.mk X
        map := fun f =>
          CommMon.homMk <| Mon.Hom.mk' f (initial.hom_ext _ _) (by
            change coprod.desc (𝟙 _) (𝟙 _) ≫ f = (f ⊗ₘ f) ≫ coprod.desc (𝟙 _) (𝟙 _)
            apply coprod.hom_ext <;>
              simp only [MonoidalCategory.tensorHom_def, hwl, hwr, Category.assoc,
                coprod.inl_map_assoc, coprod.inr_map_assoc, coprod.inl_desc, coprod.inr_desc,
                coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp, Category.comp_id])
        map_id := fun _ => CommMon.hom_ext _ _ rfl
        map_comp := fun _ _ => CommMon.hom_ext _ _ rfl }
    have huniq_mul : ∀ (M : CommMon D),
        @MonObj.mul D _ m M.X M.mon = coprod.desc (𝟙 M.X) (𝟙 M.X) := fun M => by
      letI : MonObj M.X := M.mon
      apply coprod.hom_ext
      · have h1 := congrArg (coprod.inl ≫ ·) (MonObj.mul_one (X := M.X))
        change coprod.inl ≫ coprod.map (𝟙 M.X) (MonObj.one (X := M.X)) ≫ MonObj.mul (X := M.X) =
          coprod.inl ≫ coprod.desc (𝟙 M.X) (initial.to M.X) at h1
        simp only [coprod.inl_map_assoc, coprod.inl_desc, Category.id_comp] at h1
        rw [h1, coprod.inl_desc]
      · have h2 := congrArg (coprod.inr ≫ ·) (MonObj.one_mul (X := M.X))
        change coprod.inr ≫ coprod.map (MonObj.one (X := M.X)) (𝟙 M.X) ≫ MonObj.mul (X := M.X) =
          coprod.inr ≫ coprod.desc (initial.to M.X) (𝟙 M.X) at h2
        simp only [coprod.inr_map_assoc, coprod.inr_desc, Category.id_comp] at h2
        rw [h2, coprod.inr_desc]
    let eqv : CommMon D ≌ D :=
      { functor := CommMon.forget₂Mon D ⋙ Mon.forget D
        inverse := invF
        unitIso := NatIso.ofComponents (fun M =>
          { hom := CommMon.homMk <| Mon.Hom.mk' (𝟙 M.X) (initial.hom_ext _ _) (by
              have hM := huniq_mul M
              change @MonObj.mul D _ m M.X M.mon ≫ 𝟙 M.X =
                (𝟙 M.X ⊗ₘ 𝟙 M.X) ≫ coprod.desc (𝟙 M.X) (𝟙 M.X)
              rw [hM, id_tensorHom_id, Category.id_comp, Category.comp_id])
            inv := CommMon.homMk <| Mon.Hom.mk' (𝟙 M.X) (initial.hom_ext _ _) (by
              have hM := huniq_mul M
              change coprod.desc (𝟙 M.X) (𝟙 M.X) ≫ 𝟙 M.X =
                (𝟙 M.X ⊗ₘ 𝟙 M.X) ≫ @MonObj.mul D _ m M.X M.mon
              rw [hM, id_tensorHom_id, Category.id_comp, Category.comp_id])
            hom_inv_id := CommMon.hom_ext _ _ (Category.id_comp _)
            inv_hom_id := CommMon.hom_ext _ _ (Category.id_comp _) })
          (fun _ => CommMon.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
        counitIso := Iso.refl _
        functor_unitIso_comp := fun _ => Category.id_comp _ }
    exact eqv.isEquivalence_functor

/-! ### Section 4: Part 4 — PD-rings are NOT (commutative) monoids over `Ab` -/

private lemma pdRingHom_ext {R S : PDRing} {f g : R ⟶ S} (h : f.toRingHom = g.toRingHom) :
    f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

private lemma int_factorial_dvd_pow_zero (c : ℤ)
    (h : ∀ n : ℕ, 1 ≤ n → ((n.factorial : ℕ) : ℤ) ∣ c ^ n) : c = 0 := by
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (c.natAbs + 1)
  have hdvd_z : ((p.factorial : ℕ) : ℤ) ∣ c ^ p := h p hp.one_le
  have hdvd_n : p.factorial ∣ c.natAbs ^ p := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_z
    simpa [Int.natAbs_pow] using h1
  have hp_dvd_pow : p ∣ c.natAbs ^ p := dvd_trans (Nat.dvd_factorial hp.pos le_rfl) hdvd_n
  have hp_dvd : p ∣ c.natAbs := hp.dvd_of_dvd_pow hp_dvd_pow
  have hlt : c.natAbs < p := by omega
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hp_dvd hlt)

private lemma pdRing_ideal_bot_of_ring_int (R : PDRing) (e : R.carrier ≃+* ℤ) : R.ideal = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h0 : e x = 0 := by
    apply int_factorial_dvd_pow_zero
    intro n _
    have hfac := R.dp.factorial_mul_dpow_eq_pow (n := n) hx
    have he := congrArg e hfac
    rw [map_mul, map_natCast, map_pow] at he
    exact ⟨e (R.dp.dpow n x), he.symm⟩
  exact Ideal.mem_bot.mpr (e.injective (h0.trans (map_zero e).symm))

private lemma pdRing_ideal_bot_of_Rd (R : PDRing) (d : ℤ) (hd : d ≠ 0) (t : R.carrier)
    (ht2 : t * t = (d : R.carrier) * t)
    (hlin : ∀ a b : ℤ, (a : R.carrier) + (b : R.carrier) * t = 0 → a = 0 ∧ b = 0)
    (hspan : ∀ r : R.carrier, ∃ a b : ℤ, r = (a : R.carrier) + (b : R.carrier) * t) :
    R.ideal = ⊥ := by
  let coeffA : R.carrier → ℤ := fun r => Classical.choose (hspan r)
  let coeffB : R.carrier → ℤ := fun r => Classical.choose (Classical.choose_spec (hspan r))
  have hcoeff : ∀ r : R.carrier, r = (coeffA r : R.carrier) + (coeffB r : R.carrier) * t :=
    fun r => Classical.choose_spec (Classical.choose_spec (hspan r))
  have huniq : ∀ (r : R.carrier) (a b : ℤ),
      r = (a : R.carrier) + (b : R.carrier) * t → coeffA r = a ∧ coeffB r = b := by
    intro r a b hr
    have hsub : ((coeffA r - a : ℤ) : R.carrier) + ((coeffB r - b : ℤ) : R.carrier) * t = 0 := by
      push_cast
      have h1 := (hcoeff r).symm.trans hr
      have h2 : (coeffA r : R.carrier) - a + ((coeffB r : R.carrier) - b) * t =
          ((coeffA r : R.carrier) + (coeffB r : R.carrier) * t) - (a + b * t) := by ring
      rw [h2, h1, sub_self]
    obtain ⟨h1, h2⟩ := hlin _ _ hsub
    exact ⟨by omega, by omega⟩
  have h1_coeff : coeffA 1 = 1 ∧ coeffB 1 = 0 := huniq 1 1 0 (by simp)
  have h0_coeff : coeffA 0 = 0 ∧ coeffB 0 = 0 := huniq 0 0 0 (by simp)
  have hadd_coeff : ∀ x y : R.carrier,
      coeffA (x + y) = coeffA x + coeffA y ∧ coeffB (x + y) = coeffB x + coeffB y := by
    intro x y
    refine huniq (x + y) (coeffA x + coeffA y) (coeffB x + coeffB y) ?_
    conv_lhs => rw [hcoeff x, hcoeff y]
    push_cast; ring
  have hmul_coeff : ∀ x y : R.carrier,
      coeffA (x * y) = coeffA x * coeffA y ∧
      coeffB (x * y) = coeffA x * coeffB y + coeffB x * coeffA y + d * coeffB x * coeffB y := by
    intro x y
    refine huniq (x * y) (coeffA x * coeffA y)
      (coeffA x * coeffB y + coeffB x * coeffA y + d * coeffB x * coeffB y) ?_
    conv_lhs => rw [hcoeff x, hcoeff y]
    calc ((coeffA x : R.carrier) + (coeffB x : R.carrier) * t) *
            ((coeffA y : R.carrier) + (coeffB y : R.carrier) * t)
        = (coeffA x : R.carrier) * coeffA y +
          ((coeffA x : R.carrier) * coeffB y + (coeffB x : R.carrier) * coeffA y) * t +
          (coeffB x : R.carrier) * coeffB y * (t * t) := by ring
      _ = _ := by rw [ht2]; push_cast; ring
  let phi1 : R.carrier →+* ℤ :=
    { toFun := coeffA
      map_one' := h1_coeff.1
      map_mul' := fun x y => (hmul_coeff x y).1
      map_zero' := h0_coeff.1
      map_add' := fun x y => (hadd_coeff x y).1 }
  let phi2 : R.carrier →+* ℤ :=
    { toFun := fun r => coeffA r + d * coeffB r
      map_one' := by rw [h1_coeff.1, h1_coeff.2]; ring
      map_mul' := fun x y => by rw [(hmul_coeff x y).1, (hmul_coeff x y).2]; ring
      map_zero' := by rw [h0_coeff.1, h0_coeff.2]; ring
      map_add' := fun x y => by rw [(hadd_coeff x y).1, (hadd_coeff x y).2]; ring }
  rw [eq_bot_iff]
  intro x hx
  have hphi1 : phi1 x = 0 := by
    apply int_factorial_dvd_pow_zero
    intro n _
    have hfac := R.dp.factorial_mul_dpow_eq_pow (n := n) hx
    have h1 := congrArg phi1 hfac
    rw [map_mul, map_natCast, map_pow] at h1
    exact ⟨phi1 (R.dp.dpow n x), h1.symm⟩
  have hphi2 : phi2 x = 0 := by
    apply int_factorial_dvd_pow_zero
    intro n _
    have hfac := R.dp.factorial_mul_dpow_eq_pow (n := n) hx
    have h2 := congrArg phi2 hfac
    rw [map_mul, map_natCast, map_pow] at h2
    exact ⟨phi2 (R.dp.dpow n x), h2.symm⟩
  have ha : coeffA x = 0 := hphi1
  have hb : coeffB x = 0 := by
    have h2 : coeffA x + d * coeffB x = 0 := hphi2
    rw [ha, zero_add] at h2
    rcases mul_eq_zero.mp h2 with hdz | hbz
    · exact absurd hdz hd
    · exact hbz
  rw [Ideal.mem_bot, hcoeff x, ha, hb]
  simp

private def pdRingHomOfBot {A B : PDRing} (hA : A.ideal = ⊥) (f : A.carrier →+* B.carrier) :
    A ⟶ B where
  toRingHom := f
  isDPMorphism :=
    { ideal_comp := by rw [hA, Ideal.map_bot]; exact bot_le
      dpow_comp := fun {n} x hx => by
        rw [hA] at hx
        rw [Ideal.mem_bot.mp hx, map_zero]
        cases n with
        | zero =>
          rw [A.dp.dpow_zero A.ideal.zero_mem, B.dp.dpow_zero B.ideal.zero_mem, map_one]
        | succ k =>
          rw [A.dp.dpow_eval_zero (Nat.succ_ne_zero k),
            B.dp.dpow_eval_zero (Nat.succ_ne_zero k), map_zero] }

private def pdRingIsoOfBot {A B : PDRing} (hA : A.ideal = ⊥) (hB : B.ideal = ⊥)
    (e : A.carrier ≃+* B.carrier) : A ≅ B where
  hom := pdRingHomOfBot hA e.toRingHom
  inv := pdRingHomOfBot hB e.symm.toRingHom
  hom_inv_id := pdRingHom_ext (by ext x; exact e.symm_apply_apply x)
  inv_hom_id := pdRingHom_ext (by ext x; exact e.apply_symm_apply x)

/-- Ring of dual integers `ℤ[ε]/(ε²)` with dedicated carrier to avoid `Prod` instance clashes. -/
private structure DualInt where
  fst : ℤ
  snd : ℤ

private lemma dualInt_ext {x y : DualInt} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; dsimp only at h1 h2; subst h1; subst h2; rfl

private def dualIntPow : ℕ → DualInt → DualInt
  | 0, _ => ⟨1, 0⟩
  | n + 1, x =>
    let p := dualIntPow n x
    ⟨p.fst * x.fst, p.fst * x.snd + p.snd * x.fst⟩

private instance dualIntCommRing : CommRing DualInt where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩
  nsmul n x := ⟨(n : ℤ) * x.fst, (n : ℤ) * x.snd⟩
  nsmul_zero x := dualInt_ext (by change ((0 : ℕ) : ℤ) * x.fst = 0; simp)
    (by change ((0 : ℕ) : ℤ) * x.snd = 0; simp)
  nsmul_succ n x := dualInt_ext
    (by change ((n + 1 : ℕ) : ℤ) * x.fst = (n : ℤ) * x.fst + x.fst; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) * x.snd = (n : ℤ) * x.snd + x.snd; push_cast; ring)
  zsmul z x := ⟨z * x.fst, z * x.snd⟩
  zsmul_zero' x := dualInt_ext (by change (0 : ℤ) * x.fst = 0; simp)
    (by change (0 : ℤ) * x.snd = 0; simp)
  zsmul_succ' n x := dualInt_ext
    (by change ((n + 1 : ℕ) : ℤ) * x.fst = (n : ℤ) * x.fst + x.fst; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) * x.snd = (n : ℤ) * x.snd + x.snd; push_cast; ring)
  zsmul_neg' n x := dualInt_ext
    (by
      change (Int.negSucc n : ℤ) * x.fst = -(((n + 1 : ℕ) : ℤ) * x.fst)
      rw [Int.negSucc_eq]; push_cast; ring)
    (by
      change (Int.negSucc n : ℤ) * x.snd = -(((n + 1 : ℕ) : ℤ) * x.snd)
      rw [Int.negSucc_eq]; push_cast; ring)
  npow := dualIntPow
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc a b c := dualInt_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := dualInt_ext (zero_add _) (zero_add _)
  add_zero a := dualInt_ext (add_zero _) (add_zero _)
  neg_add_cancel a := dualInt_ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := dualInt_ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := dualInt_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := dualInt_ext (mul_assoc _ _ _)
    (by change (a.fst * b.fst) * c.snd + (a.fst * b.snd + a.snd * b.fst) * c.fst =
          a.fst * (b.fst * c.snd + b.snd * c.fst) + a.snd * (b.fst * c.fst); ring)
  one_mul a := dualInt_ext (one_mul _) (by change 1 * a.snd + 0 * a.fst = a.snd; ring)
  mul_one a := dualInt_ext (mul_one _) (by change a.fst * 0 + a.snd * 1 = a.snd; ring)
  left_distrib a b c := dualInt_ext (left_distrib _ _ _)
    (by change a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) =
          (a.fst * b.snd + a.snd * b.fst) + (a.fst * c.snd + a.snd * c.fst); ring)
  right_distrib a b c := dualInt_ext (right_distrib _ _ _)
    (by change (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst =
          (a.fst * c.snd + a.snd * c.fst) + (b.fst * c.snd + b.snd * c.fst); ring)
  zero_mul a := dualInt_ext (zero_mul _) (by change 0 * a.snd + 0 * a.fst = 0; ring)
  mul_zero a := dualInt_ext (mul_zero _) (by change a.fst * 0 + a.snd * 0 = 0; ring)
  mul_comm a b := dualInt_ext (mul_comm _ _)
    (by change a.fst * b.snd + a.snd * b.fst = b.fst * a.snd + b.snd * a.fst; ring)

private lemma dualInt_zero_fst : (0 : DualInt).fst = 0 := rfl
private lemma dualInt_zero_snd : (0 : DualInt).snd = 0 := rfl
private lemma dualInt_one_fst : (1 : DualInt).fst = 1 := rfl
private lemma dualInt_one_snd : (1 : DualInt).snd = 0 := rfl
private lemma dualInt_add_fst (x y : DualInt) : (x + y).fst = x.fst + y.fst := rfl
private lemma dualInt_add_snd (x y : DualInt) : (x + y).snd = x.snd + y.snd := rfl
private lemma dualInt_sub_fst (x y : DualInt) : (x - y).fst = x.fst - y.fst := rfl
private lemma dualInt_sub_snd (x y : DualInt) : (x - y).snd = x.snd - y.snd := rfl
private lemma dualInt_mul_fst (x y : DualInt) : (x * y).fst = x.fst * y.fst := rfl
private lemma dualInt_mul_snd (x y : DualInt) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

private lemma dualInt_intCast (n : ℤ) : (n : DualInt) = ⟨n, 0⟩ := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ih]
    exact dualInt_ext rfl (by rw [dualInt_add_snd, dualInt_one_snd, add_zero])
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, ih]
    exact dualInt_ext rfl (by rw [dualInt_sub_snd, dualInt_one_snd, sub_zero])

private lemma dualInt_zsmul_fst (n : ℤ) (x : DualInt) : (n • x).fst = n * x.fst := by
  rw [zsmul_eq_mul, dualInt_intCast, dualInt_mul_fst]

private lemma dualInt_zsmul_snd (n : ℤ) (x : DualInt) : (n • x).snd = n * x.snd := by
  rw [zsmul_eq_mul, dualInt_intCast, dualInt_mul_snd]; ring

private def dualIdeal (k : ℕ) : Ideal DualInt where
  carrier := { x : DualInt | x.fst = 0 ∧ (k : ℤ) ∣ x.snd }
  add_mem' := fun {a b} ha hb =>
    ⟨by rw [dualInt_add_fst, ha.1, hb.1, add_zero],
      by rw [dualInt_add_snd]; exact dvd_add ha.2 hb.2⟩
  zero_mem' := ⟨rfl, dvd_zero _⟩
  smul_mem' := fun r {x} hx =>
    ⟨by change (r * x).fst = 0; rw [dualInt_mul_fst, hx.1, mul_zero],
      by change (k : ℤ) ∣ (r * x).snd; rw [dualInt_mul_snd, hx.1, mul_zero, add_zero]
         exact dvd_mul_of_dvd_right hx.2 r.fst⟩

private noncomputable def dualDP (k : ℕ) : DividedPowers (dualIdeal k) := by
  classical
  let f : ℕ → DualInt → DualInt :=
    fun n x => if x ∈ dualIdeal k then (if n = 0 then 1 else if n = 1 then x else 0) else 0
  have hsq : ∀ {x y : DualInt}, x ∈ dualIdeal k → y ∈ dualIdeal k → x * y = 0 := by
    intro x y hx hy
    exact dualInt_ext (by rw [dualInt_mul_fst, hx.1, zero_mul]; rfl)
      (by rw [dualInt_mul_snd, hx.1, hy.1, zero_mul, mul_zero, add_zero]; rfl)
  have hf_zero : ∀ {x : DualInt}, x ∈ dualIdeal k → f 0 x = 1 := fun hx => by simp [f, hx]
  have hf_one : ∀ {x : DualInt}, x ∈ dualIdeal k → f 1 x = x := fun hx => by simp [f, hx]
  have hf_ge2 : ∀ {n : ℕ} {x : DualInt}, 2 ≤ n → f n x = 0 := fun {n x} hn => by
    dsimp only [f]
    split_ifs <;> first | rfl | omega
  exact
    { dpow := f
      dpow_null := fun {n x} hx => if_neg hx
      dpow_zero := fun {x} hx => hf_zero hx
      dpow_one := fun {x} hx => hf_one hx
      dpow_mem := fun {n x} hn hx => by
        dsimp only [f]
        rw [if_pos hx, if_neg hn]
        split_ifs
        · exact hx
        · exact (dualIdeal k).zero_mem
      dpow_add := fun {n x y} hx hy => by
        have hxy : x + y ∈ dualIdeal k := (dualIdeal k).add_mem hx hy
        match n with
        | 0 => simp [hf_zero hx, hf_zero hy, hf_zero hxy]
        | 1 =>
          have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
          rw [hanti, Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))]
          rw [hf_one hxy, hf_zero hx, hf_one hy, hf_one hx, hf_zero hy]; ring
        | 2 =>
          have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
          rw [hanti]
          repeat rw [Finset.sum_insert (by decide)]
          rw [Finset.sum_singleton, hf_ge2 (le_refl 2), hf_ge2 (le_refl 2), hf_ge2 (le_refl 2),
            hf_one hx, hf_one hy, hsq hx hy]; ring
        | m + 3 =>
          rw [hf_ge2 (by omega)]
          symm
          refine Finset.sum_eq_zero (fun p hp => ?_)
          rw [Finset.mem_antidiagonal] at hp
          by_cases h1 : 2 ≤ p.1
          · rw [hf_ge2 h1, zero_mul]
          · rw [hf_ge2 (by omega : 2 ≤ p.2), mul_zero]
      dpow_mul := fun {n a x} hx => by
        have hax : a * x ∈ dualIdeal k := (dualIdeal k).mul_mem_left a hx
        match n with
        | 0 => rw [hf_zero hax, hf_zero hx, pow_zero, mul_one]
        | 1 => rw [hf_one hax, hf_one hx, pow_one]
        | m + 2 => rw [hf_ge2 (by omega), hf_ge2 (by omega), mul_zero]
      mul_dpow := fun {m n x} hx => by
        match m, n with
        | 0, n => rw [hf_zero hx, one_mul, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul]
        | m + 1, 0 => rw [hf_zero hx, mul_one, add_zero, Nat.choose_self, Nat.cast_one, one_mul]
        | 1, 1 => rw [hf_one hx, hsq hx hx, hf_ge2 (le_refl 2), mul_zero]
        | 1, k' + 2 => rw [hf_ge2 (by omega : 2 ≤ k' + 2), mul_zero, hf_ge2 (by omega), mul_zero]
        | k' + 2, n' + 1 =>
          rw [hf_ge2 (by omega : 2 ≤ k' + 2), zero_mul, hf_ge2 (by omega), mul_zero]
      dpow_comp := fun {m n x} hn hx => by
        have hmem : f n x ∈ dualIdeal k := by
          dsimp only [f]; rw [if_pos hx, if_neg hn]
          split_ifs
          · exact hx
          · exact (dualIdeal k).zero_mem
        match m with
        | 0 =>
          rw [hf_zero hmem, Nat.uniformBell_zero_left, zero_mul, hf_zero hx, Nat.cast_one, one_mul]
        | 1 =>
          rw [hf_one hmem, Nat.uniformBell_one_left, one_mul, Nat.cast_one, one_mul]
        | m' + 2 =>
          have hmn : 2 ≤ (m' + 2) * n := by
            have : 1 ≤ n := Nat.pos_of_ne_zero hn
            nlinarith
          rw [hf_ge2 (by omega), hf_ge2 hmn, mul_zero] }

private noncomputable def pdDual (k : ℕ) : PDRing where
  carrier := DualInt
  commRing := inferInstance
  ideal := dualIdeal k
  dp := dualDP k

private lemma intSubgroup_of_ne_bot (S : AddSubgroup ℤ) (hS : S ≠ ⊥) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : ℤ, x ∈ S ↔ (d : ℤ) ∣ x := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ S := by
    by_contra h
    push Not at h
    apply hS
    rw [eq_bot_iff]
    intro z hz
    rw [AddSubgroup.mem_bot]
    by_contra hz0
    have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
    have hmem : (z.natAbs : ℤ) ∈ S := by
      rcases Int.natAbs_eq z with heq | heq
      · rw [← heq]; exact hz
      · have : (z.natAbs : ℤ) = -z := by omega
        rw [this]; exact S.neg_mem hz
    exact h z.natAbs hpos hmem
  let d : ℕ := Nat.find hex
  have hd_spec : 0 < d ∧ (d : ℤ) ∈ S := Nat.find_spec hex
  refine ⟨d, hd_spec.1, fun x => ⟨fun hx => ?_, fun hdx => ?_⟩⟩
  · have hmod_mem : x % (d : ℤ) ∈ S := by
      have hdiv_mem : (d : ℤ) * (x / (d : ℤ)) ∈ S := by
        have := S.zsmul_mem hd_spec.2 (x / (d : ℤ))
        simpa [zsmul_eq_mul, mul_comm] using this
      have heq : x % (d : ℤ) = x - (d : ℤ) * (x / (d : ℤ)) := by
        have := Int.mul_ediv_add_emod x (d : ℤ)
        linarith
      rw [heq]
      exact S.sub_mem hx hdiv_mem
    have hd_pos_z : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_spec.1
    have hmod_nn : 0 ≤ x % (d : ℤ) := Int.emod_nonneg x hd_pos_z.ne'
    have hmod_lt : x % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos x hd_pos_z
    have hmod_zero : x % (d : ℤ) = 0 := by
      by_contra hne
      let r : ℕ := (x % (d : ℤ)).toNat
      have hr_eq : (r : ℤ) = x % (d : ℤ) := Int.toNat_of_nonneg hmod_nn
      have hr_lt : r < d := by omega
      have hr_pos : 0 < r := by omega
      exact Nat.find_min hex hr_lt ⟨hr_pos, hr_eq ▸ hmod_mem⟩
    exact Int.dvd_of_emod_eq_zero hmod_zero
  · rcases hdx with ⟨q, rfl⟩
    have := S.zsmul_mem hd_spec.2 q
    simpa [zsmul_eq_mul, mul_comm] using this

private lemma int_subgroup_chain_bot (B : ℕ → AddSubgroup ℤ)
    (hdiv : ∀ a b : ℕ, B a ≤ B b ↔ b ∣ a) : B 0 = ⊥ := by
  by_contra h0
  obtain ⟨m, hm_pos, hm_iff⟩ := intSubgroup_of_ne_bot (B 0) h0
  have hgen : ∀ k : Fin (m + 1), ∃ d : ℕ, 0 < d ∧ ∀ x : ℤ, x ∈ B (k.1 + 1) ↔ (d : ℤ) ∣ x := by
    intro k
    have hle : B 0 ≤ B (k.1 + 1) := (hdiv 0 (k.1 + 1)).mpr (dvd_zero _)
    have hne : B (k.1 + 1) ≠ ⊥ := by
      intro hbot
      have hm_mem : (m : ℤ) ∈ B (k.1 + 1) := hle ((hm_iff m).mpr dvd_rfl)
      rw [hbot, AddSubgroup.mem_bot] at hm_mem
      omega
    exact intSubgroup_of_ne_bot (B (k.1 + 1)) hne
  let dFun : Fin (m + 1) → ℕ := fun k => Classical.choose (hgen k)
  have hd_spec : ∀ k : Fin (m + 1),
      0 < dFun k ∧ ∀ x : ℤ, x ∈ B (k.1 + 1) ↔ (dFun k : ℤ) ∣ x :=
    fun k => Classical.choose_spec (hgen k)
  have hd_le : ∀ k : Fin (m + 1), dFun k ≤ m := by
    intro k
    have hle : B 0 ≤ B (k.1 + 1) := (hdiv 0 (k.1 + 1)).mpr (dvd_zero _)
    have hmem : (m : ℤ) ∈ B (k.1 + 1) := hle ((hm_iff m).mpr dvd_rfl)
    have hdvd_z : (dFun k : ℤ) ∣ (m : ℤ) := ((hd_spec k).2 m).mp hmem
    have hdvd_n : dFun k ∣ m := Int.ofNat_dvd.mp hdvd_z
    exact Nat.le_of_dvd hm_pos hdvd_n
  let g : Fin (m + 1) → Fin m :=
    fun k => ⟨dFun k - 1, by have := (hd_spec k).1; have := hd_le k; omega⟩
  have hnot_inj : ¬ Function.Injective g := by
    intro hinj
    have hcard1 : (Finset.univ.image g).card = m + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hcard2 : (Finset.univ.image g).card ≤ m := by
      simpa using Finset.card_le_univ (Finset.univ.image g)
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
  have hd_eq : dFun i = dFun j := by
    have hval := congrArg Fin.val hij_eq
    dsimp only [g] at hval
    have hi := (hd_spec i).1
    have hj := (hd_spec j).1
    omega
  have hB_eq : B (i.1 + 1) = B (j.1 + 1) := by
    ext x
    rw [(hd_spec i).2, (hd_spec j).2, hd_eq]
  have hdvd1 : j.1 + 1 ∣ i.1 + 1 := (hdiv (i.1 + 1) (j.1 + 1)).mp hB_eq.le
  have hdvd2 : i.1 + 1 ∣ j.1 + 1 := (hdiv (j.1 + 1) (i.1 + 1)).mp hB_eq.symm.le
  have heq : i.1 + 1 = j.1 + 1 := Nat.dvd_antisymm hdvd2 hdvd1
  exact hij_ne (Fin.ext (by omega))

private lemma no_addEquiv_int_prod_int (e : ℤ × ℤ ≃+ ℤ) : False := by
  let u : ℤ := e (1, 0)
  let v : ℤ := e (0, 1)
  have hdecomp : ∀ a b : ℤ, e (a, b) = a * u + b * v := by
    intro a b
    have h1 : (a, b) = a • ((1 : ℤ), (0 : ℤ)) + b • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp
    rw [h1, map_add, map_zsmul, map_zsmul]
    simp [u, v]
  have he0 : e (0, 0) = 0 := map_zero e
  have h0 : e (v, -u) = e (0, 0) := by rw [hdecomp, he0]; ring
  have hvu := e.injective h0
  have hv0 : v = 0 := congrArg Prod.fst hvu
  have hu0 : u = 0 := by have := congrArg Prod.snd hvu; omega
  have h10 : e (1, 0) = e (0, 0) := by rw [he0]; exact hu0
  have hcontra := congrArg Prod.fst (e.injective h10)
  norm_num at hcontra

/-! #### Square-zero monoids `𝟙_ C ⊞ X` and unit monoid `𝟙_ C` -/

private noncomputable abbrev unitMon (C : Type u) [Category.{v} C] [MonoidalCategory C] : Mon C :=
  @Mon.mk C _ _ (𝟙_ C)
    { one := 𝟙 (𝟙_ C)
      mul := (λ_ (𝟙_ C)).hom
      one_mul := by rw [id_whiskerRight, Category.id_comp]
      mul_one := by rw [whiskerLeft_id, Category.id_comp, unitors_equal]
      mul_assoc := by
        rw [unitors_equal, ← triangle, ← unitors_equal, Category.assoc] }

private noncomputable abbrev unitCommMon (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : CommMon C :=
  letI : MonObj (𝟙_ C) := (unitMon C).mon
  letI : IsCommMonObj (𝟙_ C) := ⟨by
    change (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom
    rw [braiding_leftUnitor, ← unitors_equal]⟩
  CommMon.mk (𝟙_ C)

private noncomputable def sqZeroMul {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] (X : C) :
    (𝟙_ C ⊞ X) ⊗ (𝟙_ C ⊞ X) ⟶ 𝟙_ C ⊞ X :=
  (biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ C)).hom ≫ biprod.inl +
  (biprod.fst ⊗ₘ biprod.snd) ≫ (λ_ X).hom ≫ biprod.inr +
  (biprod.snd ⊗ₘ biprod.fst) ≫ (ρ_ X).hom ≫ biprod.inr

private lemma sqZeroMul_one_mul {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] (X : C) :
    (biprod.inl ▷ (𝟙_ C ⊞ X)) ≫ sqZeroMul X = (λ_ (𝟙_ C ⊞ X)).hom := by
  unfold sqZeroMul
  simp only [Preadditive.comp_add, ← Category.assoc, whiskerRight_comp_tensorHom,
    biprod.inl_fst, biprod.inl_snd, zero_tensorHom', Limits.zero_comp, add_zero, id_tensorHom]
  have h1 : (𝟙_ C ◁ biprod.fst) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C ⊞ X)).hom ≫ biprod.fst :=
    leftUnitor_naturality biprod.fst
  have h2 : (𝟙_ C ◁ biprod.snd) ≫ (λ_ X).hom = (λ_ (𝟙_ C ⊞ X)).hom ≫ biprod.snd :=
    leftUnitor_naturality biprod.snd
  rw [h1, h2, Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total,
    Category.comp_id]

private lemma sqZeroMul_mul_one {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] (X : C) :
    ((𝟙_ C ⊞ X) ◁ biprod.inl) ≫ sqZeroMul X = (ρ_ (𝟙_ C ⊞ X)).hom := by
  unfold sqZeroMul
  simp only [Preadditive.comp_add, ← Category.assoc, whiskerLeft_comp_tensorHom,
    biprod.inl_fst, biprod.inl_snd, tensorHom_zero', Limits.zero_comp, add_zero, tensorHom_id,
    unitors_equal]
  have h1 : (biprod.fst ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C ⊞ X)).hom ≫ biprod.fst :=
    rightUnitor_naturality biprod.fst
  have h2 : (biprod.snd ▷ 𝟙_ C) ≫ (ρ_ X).hom = (ρ_ (𝟙_ C ⊞ X)).hom ≫ biprod.snd :=
    rightUnitor_naturality biprod.snd
  rw [h1, h2, Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total,
    Category.comp_id]

private lemma sqZeroMul_assoc {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] (X : C) :
    (sqZeroMul X ▷ (𝟙_ C ⊞ X)) ≫ sqZeroMul X =
      (α_ (𝟙_ C ⊞ X) (𝟙_ C ⊞ X) (𝟙_ C ⊞ X)).hom ≫
        ((𝟙_ C ⊞ X) ◁ sqZeroMul X) ≫ sqZeroMul X := by
  let B : C := 𝟙_ C ⊞ X
  let p : B ⟶ 𝟙_ C := biprod.fst
  let q : B ⟶ X := biprod.snd
  have hstepL : ∀ {B' A1 A2 A3 A4 : C} (a : B' ⟶ A1) (b : B' ⟶ A2) (u : A1 ⊗ A2 ⟶ A3)
      (k1 : A3 ⟶ B') (c : B' ⟶ A4) {A5 : C} (d : B' ⟶ A5) {A6 : C} (v : A4 ⊗ A5 ⟶ A6)
      (k2 : A6 ⟶ B'),
      (((a ⊗ₘ b) ≫ u ≫ k1) ▷ B') ≫ ((c ⊗ₘ d) ≫ v ≫ k2) =
        ((((a ⊗ₘ b) ≫ u) ≫ (k1 ≫ c)) ⊗ₘ d) ≫ v ≫ k2 := by
    intro _ _ _ _ _ a b u k1 c _ d _ v k2
    rw [← Category.assoc, whiskerRight_comp_tensorHom, Category.assoc, Category.assoc,
      ← Category.assoc (a ⊗ₘ b)]
  have hstepR : ∀ {B' A1 A2 A3 A4 : C} (a : B' ⟶ A1) (b : B' ⟶ A2) (u : A1 ⊗ A2 ⟶ A3)
      (k1 : A3 ⟶ B') {A5 : C} (c : B' ⟶ A5) (d : B' ⟶ A4) {A6 : C} (v : A5 ⊗ A4 ⟶ A6)
      (k2 : A6 ⟶ B'),
      (α_ B' B' B').hom ≫ (B' ◁ ((a ⊗ₘ b) ≫ u ≫ k1)) ≫ ((c ⊗ₘ d) ≫ v ≫ k2) =
        (α_ B' B' B').hom ≫ (c ⊗ₘ (((a ⊗ₘ b) ≫ u) ≫ (k1 ≫ d))) ≫ v ≫ k2 := by
    intro _ _ _ _ _ a b u k1 _ c d _ v k2
    rw [← Category.assoc (_ ◁ _), whiskerLeft_comp_tensorHom, Category.assoc, Category.assoc,
      ← Category.assoc (a ⊗ₘ b)]
  have hT1 : (((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom =
      (α_ B B B).hom ≫ (p ⊗ₘ ((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom :=
    quad_basis_assoc p p p
  have hT2 : (((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ q) ≫ (λ_ X).hom =
      (α_ B B B).hom ≫ (p ⊗ₘ ((p ⊗ₘ q) ≫ (λ_ X).hom)) ≫ (λ_ X).hom := by
    have hL : (((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ q) ≫ (λ_ X).hom =
        ((p ⊗ₘ p) ⊗ₘ q) ≫ ((λ_ (𝟙_ C)).hom ▷ X) ≫ (λ_ X).hom := by
      rw [← tensorHom_comp_whiskerRight, Category.assoc]
    have hR : (α_ B B B).hom ≫ (p ⊗ₘ ((p ⊗ₘ q) ≫ (λ_ X).hom)) ≫ (λ_ X).hom =
        ((p ⊗ₘ p) ⊗ₘ q) ≫ (α_ (𝟙_ C) (𝟙_ C) X).hom ≫ (𝟙_ C ◁ (λ_ X).hom) ≫ (λ_ X).hom := by
      rw [← tensorHom_comp_whiskerLeft, ← Category.assoc, ← Category.assoc,
        ← associator_naturality, Category.assoc, Category.assoc]
    rw [hL, hR]; congr 1
    rw [← Category.assoc, triangle, ← unitors_equal]
  have hT3 : (((p ⊗ₘ q) ≫ (λ_ X).hom) ⊗ₘ p) ≫ (ρ_ X).hom =
      (α_ B B B).hom ≫ (p ⊗ₘ ((q ⊗ₘ p) ≫ (ρ_ X).hom)) ≫ (λ_ X).hom := by
    have hL : (((p ⊗ₘ q) ≫ (λ_ X).hom) ⊗ₘ p) ≫ (ρ_ X).hom =
        ((p ⊗ₘ q) ⊗ₘ p) ≫ ((λ_ X).hom ▷ 𝟙_ C) ≫ (ρ_ X).hom := by
      rw [← tensorHom_comp_whiskerRight, Category.assoc]
    have hR : (α_ B B B).hom ≫ (p ⊗ₘ ((q ⊗ₘ p) ≫ (ρ_ X).hom)) ≫ (λ_ X).hom =
        ((p ⊗ₘ q) ⊗ₘ p) ≫ (α_ (𝟙_ C) X (𝟙_ C)).hom ≫ (𝟙_ C ◁ (ρ_ X).hom) ≫ (λ_ X).hom := by
      rw [← tensorHom_comp_whiskerLeft, ← Category.assoc, ← Category.assoc,
        ← associator_naturality, Category.assoc, Category.assoc]
    rw [hL, hR]; congr 1
    rw [leftUnitor_naturality, ← Category.assoc, leftUnitor_tensor_hom, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  have hT4 : (((q ⊗ₘ p) ≫ (ρ_ X).hom) ⊗ₘ p) ≫ (ρ_ X).hom =
      (α_ B B B).hom ≫ (q ⊗ₘ ((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom)) ≫ (ρ_ X).hom := by
    have hL : (((q ⊗ₘ p) ≫ (ρ_ X).hom) ⊗ₘ p) ≫ (ρ_ X).hom =
        ((q ⊗ₘ p) ⊗ₘ p) ≫ ((ρ_ X).hom ▷ 𝟙_ C) ≫ (ρ_ X).hom := by
      rw [← tensorHom_comp_whiskerRight, Category.assoc]
    have hR : (α_ B B B).hom ≫ (q ⊗ₘ ((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom)) ≫ (ρ_ X).hom =
        ((q ⊗ₘ p) ⊗ₘ p) ≫ (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ (X ◁ (λ_ (𝟙_ C)).hom) ≫ (ρ_ X).hom := by
      rw [← tensorHom_comp_whiskerLeft, ← Category.assoc, ← Category.assoc,
        ← associator_naturality, Category.assoc, Category.assoc]
    rw [hL, hR]; congr 1
    rw [← Category.assoc, triangle]
  unfold sqZeroMul
  simp only [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp, Preadditive.comp_add, hstepL, hstepR,
    biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
    Category.comp_id, Limits.comp_zero, zero_tensorHom', tensorHom_zero', Limits.zero_comp,
    add_zero, zero_add]
  have h1 : (((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom ≫ (biprod.inl : 𝟙_ C ⟶ B) =
      (α_ B B B).hom ≫ (p ⊗ₘ ((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom ≫
        (biprod.inl : 𝟙_ C ⟶ B) := by
    rw [← Category.assoc, hT1]; simp only [Category.assoc]
  have h2 : (((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ q) ≫ (λ_ X).hom ≫ (biprod.inr : X ⟶ B) =
      (α_ B B B).hom ≫ (p ⊗ₘ ((p ⊗ₘ q) ≫ (λ_ X).hom)) ≫ (λ_ X).hom ≫ (biprod.inr : X ⟶ B) := by
    rw [← Category.assoc, hT2]; simp only [Category.assoc]
  have h3 : (((p ⊗ₘ q) ≫ (λ_ X).hom) ⊗ₘ p) ≫ (ρ_ X).hom ≫ (biprod.inr : X ⟶ B) =
      (α_ B B B).hom ≫ (p ⊗ₘ ((q ⊗ₘ p) ≫ (ρ_ X).hom)) ≫ (λ_ X).hom ≫ (biprod.inr : X ⟶ B) := by
    rw [← Category.assoc, hT3]; simp only [Category.assoc]
  have h4 : (((q ⊗ₘ p) ≫ (ρ_ X).hom) ⊗ₘ p) ≫ (ρ_ X).hom ≫ (biprod.inr : X ⟶ B) =
      (α_ B B B).hom ≫ (q ⊗ₘ ((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom)) ≫ (ρ_ X).hom ≫
        (biprod.inr : X ⟶ B) := by
    rw [← Category.assoc, hT4]; simp only [Category.assoc]
  change ((((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom ≫ (biprod.inl : 𝟙_ C ⟶ B)) +
      ((((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ q) ≫ (λ_ X).hom ≫ (biprod.inr : X ⟶ B)) +
      (((((p ⊗ₘ q) ≫ (λ_ X).hom) ⊗ₘ p) ≫ (ρ_ X).hom ≫ (biprod.inr : X ⟶ B)) +
        ((((q ⊗ₘ p) ≫ (ρ_ X).hom) ⊗ₘ p) ≫ (ρ_ X).hom ≫ (biprod.inr : X ⟶ B))) =
    ((α_ B B B).hom ≫ (p ⊗ₘ ((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom ≫
      (biprod.inl : 𝟙_ C ⟶ B)) +
      (((α_ B B B).hom ≫ (p ⊗ₘ ((p ⊗ₘ q) ≫ (λ_ X).hom)) ≫ (λ_ X).hom ≫ (biprod.inr : X ⟶ B)) +
        ((α_ B B B).hom ≫ (p ⊗ₘ ((q ⊗ₘ p) ≫ (ρ_ X).hom)) ≫ (λ_ X).hom ≫ (biprod.inr : X ⟶ B))) +
      ((α_ B B B).hom ≫ (q ⊗ₘ ((p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom)) ≫ (ρ_ X).hom ≫ (biprod.inr : X ⟶ B))
  rw [h1, h2, h3, h4]
  abel

private lemma sqZeroMul_comm {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
    (X : C) :
    (β_ (𝟙_ C ⊞ X) (𝟙_ C ⊞ X)).hom ≫ sqZeroMul X = sqZeroMul X := by
  let B : C := 𝟙_ C ⊞ X
  let p : B ⟶ 𝟙_ C := biprod.fst
  let q : B ⟶ X := biprod.snd
  have h1 : (β_ B B).hom ≫ (p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom ≫ (biprod.inl : 𝟙_ C ⟶ B) =
      (p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom ≫ (biprod.inl : 𝟙_ C ⟶ B) := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality p p, Category.assoc,
      ← Category.assoc (β_ (𝟙_ C) (𝟙_ C)).hom, braiding_leftUnitor, ← unitors_equal]
  have h2 : (β_ B B).hom ≫ (p ⊗ₘ q) ≫ (λ_ X).hom ≫ (biprod.inr : X ⟶ B) =
      (q ⊗ₘ p) ≫ (ρ_ X).hom ≫ (biprod.inr : X ⟶ B) := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality q p, Category.assoc,
      ← Category.assoc (β_ X (𝟙_ C)).hom, braiding_leftUnitor]
  have h3 : (β_ B B).hom ≫ (q ⊗ₘ p) ≫ (ρ_ X).hom ≫ (biprod.inr : X ⟶ B) =
      (p ⊗ₘ q) ≫ (λ_ X).hom ≫ (biprod.inr : X ⟶ B) := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality p q, Category.assoc,
      ← Category.assoc (β_ (𝟙_ C) X).hom, braiding_rightUnitor]
  unfold sqZeroMul
  rw [Preadditive.comp_add, Preadditive.comp_add, h1, h2, h3]
  abel

private noncomputable abbrev sqZeroMon {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] (X : C) : Mon C :=
  @Mon.mk C _ _ (𝟙_ C ⊞ X)
    { one := biprod.inl
      mul := sqZeroMul X
      one_mul := sqZeroMul_one_mul X
      mul_one := sqZeroMul_mul_one X
      mul_assoc := sqZeroMul_assoc X }

private noncomputable abbrev sqZeroCommMon {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
    (X : C) : CommMon C :=
  letI : MonObj (𝟙_ C ⊞ X) := (sqZeroMon X).mon
  letI : IsCommMonObj (𝟙_ C ⊞ X) := ⟨sqZeroMul_comm X⟩
  CommMon.mk (𝟙_ C ⊞ X)

private noncomputable def sqZeroAug {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] (X : C) :
    sqZeroMon X ⟶ unitMon C :=
  Mon.Hom.mk' biprod.fst biprod.inl_fst (by
    change sqZeroMul X ≫ biprod.fst = (biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ C)).hom
    unfold sqZeroMul
    simp only [Preadditive.add_comp, Category.assoc, biprod.inl_fst, biprod.inr_fst,
      Category.comp_id, Limits.comp_zero, add_zero])

private noncomputable def sqZeroMap {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] {X Y : C} (f : X ⟶ Y) :
    sqZeroMon X ⟶ sqZeroMon Y :=
  Mon.Hom.mk' (biprod.map (𝟙 (𝟙_ C)) f)
    (by change biprod.inl ≫ biprod.map (𝟙 (𝟙_ C)) f = biprod.inl; simp)
    (by
      change sqZeroMul X ≫ biprod.map (𝟙 (𝟙_ C)) f =
        (biprod.map (𝟙 (𝟙_ C)) f ⊗ₘ biprod.map (𝟙 (𝟙_ C)) f) ≫ sqZeroMul Y
      unfold sqZeroMul
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        biprod.inl_map, biprod.inr_map, Category.id_comp]
      have h1 : (biprod.map (𝟙 (𝟙_ C)) f ⊗ₘ biprod.map (𝟙 (𝟙_ C)) f) ≫
          (biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ C)).hom ≫ (biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ Y) =
          (biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ C)).hom ≫ (biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ Y) := by
        rw [← Category.assoc, tensorHom_comp_tensorHom, biprod.map_fst, Category.comp_id]
      have h2 : (biprod.map (𝟙 (𝟙_ C)) f ⊗ₘ biprod.map (𝟙 (𝟙_ C)) f) ≫
          (biprod.fst ⊗ₘ biprod.snd) ≫ (λ_ Y).hom ≫ (biprod.inr : Y ⟶ 𝟙_ C ⊞ Y) =
          (biprod.fst ⊗ₘ biprod.snd) ≫ (λ_ X).hom ≫ f ≫ (biprod.inr : Y ⟶ 𝟙_ C ⊞ Y) := by
        rw [← Category.assoc, tensorHom_comp_tensorHom, biprod.map_fst, biprod.map_snd,
          Category.comp_id,
          show biprod.fst ⊗ₘ (biprod.snd ≫ f) = (biprod.fst ⊗ₘ biprod.snd) ≫ (𝟙_ C ◁ f) from by
            rw [tensorHom_comp_whiskerLeft],
          Category.assoc, ← Category.assoc (𝟙_ C ◁ f), leftUnitor_naturality, Category.assoc]
      have h3 : (biprod.map (𝟙 (𝟙_ C)) f ⊗ₘ biprod.map (𝟙 (𝟙_ C)) f) ≫
          (biprod.snd ⊗ₘ biprod.fst) ≫ (ρ_ Y).hom ≫ (biprod.inr : Y ⟶ 𝟙_ C ⊞ Y) =
          (biprod.snd ⊗ₘ biprod.fst) ≫ (ρ_ X).hom ≫ f ≫ (biprod.inr : Y ⟶ 𝟙_ C ⊞ Y) := by
        rw [← Category.assoc, tensorHom_comp_tensorHom, biprod.map_fst, biprod.map_snd,
          Category.comp_id,
          show (biprod.snd ≫ f) ⊗ₘ biprod.fst = (biprod.snd ⊗ₘ biprod.fst) ≫ (f ▷ 𝟙_ C) from by
            rw [tensorHom_comp_whiskerRight],
          Category.assoc, ← Category.assoc (f ▷ 𝟙_ C), rightUnitor_naturality, Category.assoc]
      rw [h1, h2, h3])

private lemma sqZero_aug_hom_eq {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C]
    {X Y : C} (g : sqZeroMon X ⟶ sqZeroMon Y) (hg : g ≫ sqZeroAug Y = sqZeroAug X) :
    g.hom = biprod.map (𝟙 (𝟙_ C)) (biprod.inr ≫ g.hom ≫ biprod.snd) := by
  have hone : biprod.inl ≫ g.hom = biprod.inl := g.isMonHom_hom.one_hom
  have hfst : g.hom ≫ biprod.fst = biprod.fst := congrArg Mon.Hom.hom hg
  apply biprod.hom_ext'
  · rw [hone, biprod.inl_map, Category.id_comp]
  · apply biprod.hom_ext
    · rw [Category.assoc, Category.assoc, hfst, biprod.inr_fst, biprod.inr_map_assoc,
        biprod.inr_fst, Limits.comp_zero]
    · rw [Category.assoc, Category.assoc, biprod.inr_map_assoc, biprod.inr_snd, Category.comp_id]

/-! #### Unified PD-ring realization context (predicate-based: zero `eqToHom` / `AddEquiv.cast`) -/

private lemma modCat_tprod_ext3L {A B C D : ModuleCat.{0} ℤ} {f g : (A ⊗ B) ⊗ C ⟶ D}
    (h : ∀ (a : A) (b : B) (c : C), f.hom ((a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c) = g.hom ((a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c)) :
    f = g := by
  refine modCat_tprod_ext (fun ab c => ?_)
  refine TensorProduct.induction_on ab
    (by rw [TensorProduct.zero_tmul, map_zero, map_zero])
    (fun a b => h a b c)
    (fun x y hx hy => by rw [TensorProduct.add_tmul, map_add, map_add, hx, hy])

private lemma modCat_int_smul_eq_zsmul {M : ModuleCat.{0} ℤ} (a : ℤ) (x : M) :
    @HSMul.hSMul ℤ M M (@instHSMul ℤ M M.isModule.toSMul) a x = a • x := by
  induction a using Int.induction_on with
  | zero => rw [@zero_smul ℤ M _ _ M.isModule.toMulActionWithZero.toSMulWithZero, zero_zsmul]
  | succ n ih =>
    rw [@add_smul ℤ M _ _ M.isModule, @one_smul ℤ M _ M.isModule.toMulAction,
      add_zsmul, one_zsmul, ih]
  | pred n ih =>
    rw [@sub_smul ℤ M _ _ M.isModule, @one_smul ℤ M _ M.isModule.toMulAction,
      sub_zsmul, one_zsmul, ih, sub_eq_add_neg]

private lemma mu_leftUnitor_apply {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (U : C ⥤ ModuleCat.{0} ℤ) [U.Monoidal] (X : C) (a : ℤ) (x : U.obj X) :
    ConcreteCategory.hom
      (Functor.LaxMonoidal.μ U (𝟙_ C) X ≫ U.map (λ_ X).hom)
      (ConcreteCategory.hom (Functor.LaxMonoidal.ε U) a ⊗ₜ[ℤ] x) = a • x := by
  have hlu := Functor.LaxMonoidal.left_unitality U X
  have h1 := congrArg (fun m : 𝟙_ (ModuleCat.{0} ℤ) ⊗ U.obj X ⟶ U.obj X =>
    ConcreteCategory.hom m (a ⊗ₜ[ℤ] x)) hlu
  rw [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    modCat_int_smul_eq_zsmul] at h1
  exact h1.symm

private lemma mu_rightUnitor_apply {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (U : C ⥤ ModuleCat.{0} ℤ) [U.Monoidal] (X : C) (x : U.obj X) (a : ℤ) :
    ConcreteCategory.hom
      (Functor.LaxMonoidal.μ U X (𝟙_ C) ≫ U.map (ρ_ X).hom)
      (x ⊗ₜ[ℤ] ConcreteCategory.hom (Functor.LaxMonoidal.ε U) a) = a • x := by
  have hru := Functor.LaxMonoidal.right_unitality U X
  have h1 := congrArg (fun m : U.obj X ⊗ 𝟙_ (ModuleCat.{0} ℤ) ⟶ U.obj X =>
    ConcreteCategory.hom m (x ⊗ₜ[ℤ] a)) hru
  rw [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
    modCat_int_smul_eq_zsmul] at h1
  exact h1.symm

private structure PDMonCtx (C : Type u) [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C]
    (U : C ⥤ ModuleCat.{0} ℤ) [U.Additive] [U.Monoidal] where
  IsValid : Mon C → Prop
  valid_sqZero : ∀ X : C, IsValid (sqZeroMon X)
  valid_unit : IsValid (unitMon C)
  valid_quad : ∀ c0 c1 : ℤ, IsValid (quadMon C c0 c1)
  valid_of_comm : ∀ (X : C) (m : MonObj X),
    (∀ x y : U.obj X,
      ConcreteCategory.hom (Functor.LaxMonoidal.μ U X X ≫ U.map m.mul) (x ⊗ₜ[ℤ] y) =
      ConcreteCategory.hom (Functor.LaxMonoidal.μ U X X ≫ U.map m.mul) (y ⊗ₜ[ℤ] x)) →
    (∀ {A B : C} {f g : A ⟶ B}, U.map f = U.map g → f = g) →
    IsValid (@Mon.mk C _ _ X m)
  F : ∀ M : Mon C, IsValid M → PDRing
  F_iso : ∀ (M : Mon C) (hM : IsValid M), MonIntRingIso (U.mapMon.obj M) (F M hM).carrier
  liftHom : ∀ {M N : Mon C} (hM : IsValid M) (hN : IsValid N) (φ : F M hM ⟶ F N hN),
    ∃ f : M ⟶ N, ∀ x : U.obj M.X,
      (F_iso N hN).toAddEquiv (ConcreteCategory.hom (U.map f.hom) x) =
        φ.toRingHom ((F_iso M hM).toAddEquiv x)
  mapHom : ∀ {M N : Mon C} (hM : IsValid M) (hN : IsValid N) (f : M ⟶ N),
    ∃ φ : F M hM ⟶ F N hN, ∀ x : U.obj M.X,
      (F_iso N hN).toAddEquiv (ConcreteCategory.hom (U.map f.hom) x) =
        φ.toRingHom ((F_iso M hM).toAddEquiv x)
  liftObj : ∀ Q : PDRing, ∃ (M : Mon C) (hM : IsValid M), Nonempty (F M hM ≅ Q)
  faithful_F : ∀ {M N : Mon C} (_ : IsValid M) (_ : IsValid N) {f g : M ⟶ N},
    (∀ x : U.obj M.X,
      ConcreteCategory.hom (U.map f.hom) x = ConcreteCategory.hom (U.map g.hom) x) → f = g
  iso_reflect : ∀ {M N : Mon C} (hM : IsValid M) (hN : IsValid N),
    Nonempty (F M hM ≅ F N hN) → Nonempty (M.X ≅ N.X)

/-- Builds a `MonObj` on `M.X` from a `DualInt`-valued `AddEquiv` and a deformation `Δ`
lifting `(a, b) ⊗ (a', b') ↦ (0, c * b * b')`. -/
private noncomputable def deformedMonObj {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C]
    (U : C ⥤ ModuleCat.{0} ℤ) [U.Additive] [U.Monoidal]
    (hfaith : ∀ {A B : C} {f g : A ⟶ B}, U.map f = U.map g → f = g)
    (M : Mon C) (e : U.obj M.X ≃+ DualInt)
    (he_one : ∀ a : ℤ,
      e (ConcreteCategory.hom (Functor.LaxMonoidal.ε U ≫ U.map M.mon.one) a) = ⟨a, 0⟩)
    (he_mul : ∀ x y : U.obj M.X,
      e (ConcreteCategory.hom (Functor.LaxMonoidal.μ U M.X M.X ≫ U.map M.mon.mul) (x ⊗ₜ[ℤ] y)) =
        e x * e y)
    (c : ℤ) (Δ : M.X ⊗ M.X ⟶ M.X)
    (hΔ : ∀ x y : U.obj M.X,
      e (ConcreteCategory.hom (Functor.LaxMonoidal.μ U M.X M.X ≫ U.map Δ) (x ⊗ₜ[ℤ] y)) =
        ⟨0, c * (e x).snd * (e y).snd⟩) : MonObj M.X := by
  letI : MonObj M.X := M.mon
  let mul' : M.X ⊗ M.X ⟶ M.X := M.mon.mul + Δ
  have hmul' : ∀ x y : U.obj M.X,
      e (ConcreteCategory.hom (Functor.LaxMonoidal.μ U M.X M.X ≫ U.map mul') (x ⊗ₜ[ℤ] y)) =
        ⟨(e x).fst * (e y).fst,
          (e x).fst * (e y).snd + (e x).snd * (e y).fst + c * (e x).snd * (e y).snd⟩ := by
    intro x y
    dsimp only [mul']
    rw [U.map_add, Preadditive.comp_add]
    change e (ConcreteCategory.hom (Functor.LaxMonoidal.μ U M.X M.X ≫ U.map M.mon.mul) (x ⊗ₜ[ℤ] y) +
      ConcreteCategory.hom (Functor.LaxMonoidal.μ U M.X M.X ≫ U.map Δ) (x ⊗ₜ[ℤ] y)) = _
    rw [map_add, he_mul, hΔ]
    exact dualInt_ext (by rw [dualInt_add_fst, dualInt_mul_fst, add_zero])
      (by rw [dualInt_add_snd, dualInt_mul_snd])
  have h_mu_epi : ∀ {A B Z : C} {f g : A ⊗ B ⟶ Z},
      Functor.LaxMonoidal.μ U A B ≫ U.map f = Functor.LaxMonoidal.μ U A B ≫ U.map g →
      f = g := by
    intro A B Z f g h
    apply hfaith
    have := congrArg (Functor.OplaxMonoidal.δ U A B ≫ ·) h
    simpa [← Category.assoc, Functor.Monoidal.δ_μ] using this
  have hεη : ∀ u : U.obj (𝟙_ C),
      u = ConcreteCategory.hom (Functor.LaxMonoidal.ε U)
        ((Functor.OplaxMonoidal.η U).hom.toAddMonoidHom u) := by
    intro u
    have := congrArg (fun m : U.obj (𝟙_ C) ⟶ U.obj (𝟙_ C) => ConcreteCategory.hom m u)
      (Functor.Monoidal.η_ε U)
    rw [ConcreteCategory.comp_apply] at this
    exact this.symm
  exact
    { one := M.mon.one
      mul := mul'
      one_mul := by
        apply h_mu_epi
        refine modCat_tprod_ext (fun u x => ?_)
        rw [hεη u]
        let a : ℤ := (Functor.OplaxMonoidal.η U).hom.toAddMonoidHom u
        rw [U.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural_left, Category.assoc]
        apply e.injective
        change e (ConcreteCategory.hom (Functor.LaxMonoidal.μ U M.X M.X ≫ U.map mul')
            (ConcreteCategory.hom (Functor.LaxMonoidal.ε U ≫ U.map M.mon.one) a ⊗ₜ[ℤ] x)) =
          e (ConcreteCategory.hom (Functor.LaxMonoidal.μ U (𝟙_ C) M.X ≫ U.map (λ_ M.X).hom)
            (ConcreteCategory.hom (Functor.LaxMonoidal.ε U) a ⊗ₜ[ℤ] x))
        rw [hmul', he_one, mu_leftUnitor_apply, map_zsmul]
        exact dualInt_ext (by rw [dualInt_zsmul_fst]) (by rw [dualInt_zsmul_snd]; ring)
      mul_one := by
        apply h_mu_epi
        refine modCat_tprod_ext (fun x u => ?_)
        rw [hεη u]
        let a : ℤ := (Functor.OplaxMonoidal.η U).hom.toAddMonoidHom u
        rw [U.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural_right, Category.assoc]
        apply e.injective
        change e (ConcreteCategory.hom (Functor.LaxMonoidal.μ U M.X M.X ≫ U.map mul')
            (x ⊗ₜ[ℤ] ConcreteCategory.hom (Functor.LaxMonoidal.ε U ≫ U.map M.mon.one) a)) =
          e (ConcreteCategory.hom (Functor.LaxMonoidal.μ U M.X (𝟙_ C) ≫ U.map (ρ_ M.X).hom)
            (x ⊗ₜ[ℤ] ConcreteCategory.hom (Functor.LaxMonoidal.ε U) a))
        rw [hmul', he_one, mu_rightUnitor_apply, map_zsmul]
        exact dualInt_ext (by rw [dualInt_zsmul_fst]; ring) (by rw [dualInt_zsmul_snd]; ring)
      mul_assoc := by
        apply h_mu_epi
        have h_iso3 : ∀ {f g : U.obj (M.X ⊗ M.X) ⊗ U.obj M.X ⟶ U.obj M.X},
            (Functor.LaxMonoidal.μ U M.X M.X ▷ U.obj M.X) ≫ f =
            (Functor.LaxMonoidal.μ U M.X M.X ▷ U.obj M.X) ≫ g → f = g := by
          intro f g h
          have h1 := congrArg ((Functor.OplaxMonoidal.δ U M.X M.X ▷ U.obj M.X) ≫ ·) h
          rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight, Functor.Monoidal.δ_μ,
            id_whiskerRight, Category.id_comp, Category.id_comp] at h1
          exact h1
        apply h_iso3
        refine modCat_tprod_ext3L (fun x y z => ?_)
        apply e.injective
        have hL_eq : ConcreteCategory.hom
            ((Functor.LaxMonoidal.μ U M.X M.X ▷ U.obj M.X) ≫
              Functor.LaxMonoidal.μ U (M.X ⊗ M.X) M.X ≫
              U.map ((mul' ▷ M.X) ≫ mul')) ((x ⊗ₜ[ℤ] y) ⊗ₜ[ℤ] z) =
            ConcreteCategory.hom (Functor.LaxMonoidal.μ U M.X M.X ≫ U.map mul')
              (ConcreteCategory.hom (Functor.LaxMonoidal.μ U M.X M.X ≫ U.map mul') (x ⊗ₜ[ℤ] y)
                ⊗ₜ[ℤ] z) := by
          have h1 : (Functor.LaxMonoidal.μ U M.X M.X ▷ U.obj M.X) ≫
              Functor.LaxMonoidal.μ U (M.X ⊗ M.X) M.X ≫ U.map ((mul' ▷ M.X) ≫ mul') =
              ((Functor.LaxMonoidal.μ U M.X M.X ≫ U.map mul') ▷ U.obj M.X) ≫
                Functor.LaxMonoidal.μ U M.X M.X ≫ U.map mul' := by
            calc (Functor.LaxMonoidal.μ U M.X M.X ▷ U.obj M.X) ≫
                  Functor.LaxMonoidal.μ U (M.X ⊗ M.X) M.X ≫ U.map ((mul' ▷ M.X) ≫ mul')
                = (Functor.LaxMonoidal.μ U M.X M.X ▷ U.obj M.X) ≫
                    (Functor.LaxMonoidal.μ U (M.X ⊗ M.X) M.X ≫ U.map (mul' ▷ M.X)) ≫
                    U.map mul' := by simp only [U.map_comp, Category.assoc]
              _ = ((Functor.LaxMonoidal.μ U M.X M.X ▷ U.obj M.X) ≫
                    (U.map mul' ▷ U.obj M.X)) ≫
                    Functor.LaxMonoidal.μ U M.X M.X ≫ U.map mul' := by
                    rw [← Functor.LaxMonoidal.μ_natural_left]; simp only [Category.assoc]
              _ = _ := by rw [← comp_whiskerRight]
          rw [h1, ConcreteCategory.comp_apply]
          rfl
        have hR_eq : ConcreteCategory.hom
            ((Functor.LaxMonoidal.μ U M.X M.X ▷ U.obj M.X) ≫
              Functor.LaxMonoidal.μ U (M.X ⊗ M.X) M.X ≫
              U.map ((α_ M.X M.X M.X).hom ≫ (M.X ◁ mul') ≫ mul')) ((x ⊗ₜ[ℤ] y) ⊗ₜ[ℤ] z) =
            ConcreteCategory.hom (Functor.LaxMonoidal.μ U M.X M.X ≫ U.map mul')
              (x ⊗ₜ[ℤ] ConcreteCategory.hom
                (Functor.LaxMonoidal.μ U M.X M.X ≫ U.map mul') (y ⊗ₜ[ℤ] z)) := by
          have hassoc := Functor.LaxMonoidal.associativity U M.X M.X M.X
          have h1 : (Functor.LaxMonoidal.μ U M.X M.X ▷ U.obj M.X) ≫
              Functor.LaxMonoidal.μ U (M.X ⊗ M.X) M.X ≫
              U.map ((α_ M.X M.X M.X).hom ≫ (M.X ◁ mul') ≫ mul') =
              (α_ (U.obj M.X) (U.obj M.X) (U.obj M.X)).hom ≫
                (U.obj M.X ◁ (Functor.LaxMonoidal.μ U M.X M.X ≫ U.map mul')) ≫
                Functor.LaxMonoidal.μ U M.X M.X ≫ U.map mul' := by
            calc (Functor.LaxMonoidal.μ U M.X M.X ▷ U.obj M.X) ≫
                  Functor.LaxMonoidal.μ U (M.X ⊗ M.X) M.X ≫
                  U.map ((α_ M.X M.X M.X).hom ≫ (M.X ◁ mul') ≫ mul')
                = ((Functor.LaxMonoidal.μ U M.X M.X ▷ U.obj M.X) ≫
                    Functor.LaxMonoidal.μ U (M.X ⊗ M.X) M.X ≫ U.map (α_ M.X M.X M.X).hom) ≫
                    U.map (M.X ◁ mul') ≫ U.map mul' := by
                    simp only [U.map_comp, Category.assoc]
              _ = ((α_ (U.obj M.X) (U.obj M.X) (U.obj M.X)).hom ≫
                    (U.obj M.X ◁ Functor.LaxMonoidal.μ U M.X M.X) ≫
                    Functor.LaxMonoidal.μ U M.X (M.X ⊗ M.X)) ≫
                    U.map (M.X ◁ mul') ≫ U.map mul' := by rw [hassoc]
              _ = (α_ (U.obj M.X) (U.obj M.X) (U.obj M.X)).hom ≫
                    (U.obj M.X ◁ Functor.LaxMonoidal.μ U M.X M.X) ≫
                    (Functor.LaxMonoidal.μ U M.X (M.X ⊗ M.X) ≫ U.map (M.X ◁ mul')) ≫
                    U.map mul' := by simp only [Category.assoc]
              _ = (α_ (U.obj M.X) (U.obj M.X) (U.obj M.X)).hom ≫
                    ((U.obj M.X ◁ Functor.LaxMonoidal.μ U M.X M.X) ≫
                      (U.obj M.X ◁ U.map mul')) ≫
                    Functor.LaxMonoidal.μ U M.X M.X ≫ U.map mul' := by
                    rw [← Functor.LaxMonoidal.μ_natural_right]; simp only [Category.assoc]
              _ = _ := by rw [← whiskerLeft_comp]
          rw [h1, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
          rfl
        change e (ConcreteCategory.hom
            ((Functor.LaxMonoidal.μ U M.X M.X ▷ U.obj M.X) ≫
              Functor.LaxMonoidal.μ U (M.X ⊗ M.X) M.X ≫
              U.map ((mul' ▷ M.X) ≫ mul')) ((x ⊗ₜ[ℤ] y) ⊗ₜ[ℤ] z)) =
          e (ConcreteCategory.hom
            ((Functor.LaxMonoidal.μ U M.X M.X ▷ U.obj M.X) ≫
              Functor.LaxMonoidal.μ U (M.X ⊗ M.X) M.X ≫
              U.map ((α_ M.X M.X M.X).hom ≫ (M.X ◁ mul') ≫ mul')) ((x ⊗ₜ[ℤ] y) ⊗ₜ[ℤ] z))
        rw [hL_eq, hR_eq, hmul', hmul', hmul', hmul']
        exact dualInt_ext (by dsimp only; ring) (by dsimp only; ring) }

/-- Master PD-ring no-go theorem (covers BOTH `Mon C` and `CommMon C` with zero idempotent
splitting or faithfulness assumptions). -/
private lemma pdRing_no_go {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C]
    (U : C ⥤ ModuleCat.{0} ℤ) [U.Additive] [U.Monoidal] (ctx : PDMonCtx C U) : False := by
  let ε : 𝟙_ (ModuleCat.{0} ℤ) ⟶ U.obj (𝟙_ C) := Functor.LaxMonoidal.ε U
  let η : U.obj (𝟙_ C) ⟶ 𝟙_ (ModuleCat.{0} ℤ) := Functor.OplaxMonoidal.η U
  have hεη : ε ≫ η = 𝟙 (𝟙_ (ModuleCat.{0} ℤ)) := Functor.Monoidal.ε_η U
  have hηε : η ≫ ε = 𝟙 (U.obj (𝟙_ C)) := Functor.Monoidal.η_ε U
  have hηε_app : ∀ u : U.obj (𝟙_ C), ε.hom.toAddMonoidHom (η.hom.toAddMonoidHom u) = u := by
    intro u
    have := congrArg (fun m : U.obj (𝟙_ C) ⟶ U.obj (𝟙_ C) => ConcreteCategory.hom m u) hηε
    rw [ConcreteCategory.comp_apply] at this; exact this
  have hεη_app : ∀ k : ℤ, η.hom.toAddMonoidHom (ε.hom.toAddMonoidHom k) = k := by
    intro k
    have := congrArg (fun m : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ (ModuleCat.{0} ℤ) =>
      ConcreteCategory.hom m k) hεη
    rw [ConcreteCategory.comp_apply] at this; exact this
  -- Step 1: Global faithfulness of `U` on ALL of `C`
  have hfaith : ∀ {A B : C} {f g : A ⟶ B}, U.map f = U.map g → f = g := by
    intro A B f g hfg
    have hmap_eq : U.map (biprod.map (𝟙 (𝟙_ C)) f) = U.map (biprod.map (𝟙 (𝟙_ C)) g) := by
      have hdecomp_map : ∀ h : A ⟶ B,
          biprod.map (𝟙 (𝟙_ C)) h = biprod.fst ≫ biprod.inl + biprod.snd ≫ h ≫ biprod.inr := by
        intro h
        apply biprod.hom_ext'
        · simp [Preadditive.comp_add]
        · simp [Preadditive.comp_add]
      rw [hdecomp_map f, hdecomp_map g]
      simp only [U.map_add, U.map_comp, hfg]
    have hsq : sqZeroMap f = sqZeroMap g :=
      ctx.faithful_F (ctx.valid_sqZero A) (ctx.valid_sqZero B) (fun x => by
        change ConcreteCategory.hom (U.map (biprod.map (𝟙 (𝟙_ C)) f)) x =
          ConcreteCategory.hom (U.map (biprod.map (𝟙 (𝟙_ C)) g)) x
        rw [hmap_eq])
    have hbm : biprod.map (𝟙 (𝟙_ C)) f = biprod.map (𝟙 (𝟙_ C)) g := congrArg Mon.Hom.hom hsq
    have h2 := congrArg (fun m => biprod.inr ≫ m ≫ biprod.snd) hbm
    simpa [Category.assoc] using h2
  -- Step 2: `(ctx.F (unitMon C) ctx.valid_unit).ideal = ⊥`
  have hunit_bot : (ctx.F (unitMon C) ctx.valid_unit).ideal = ⊥ := by
    let eU : U.obj (𝟙_ C) ≃+ (ctx.F (unitMon C) ctx.valid_unit).carrier :=
      (ctx.F_iso (unitMon C) ctx.valid_unit).toAddEquiv
    let rInt : (ctx.F (unitMon C) ctx.valid_unit).carrier ≃+* ℤ :=
      { toFun := fun r => η.hom.toAddMonoidHom (eU.symm r)
        invFun := fun k => eU (ε.hom.toAddMonoidHom k)
        left_inv := fun r => by dsimp only; rw [hηε_app, eU.apply_symm_apply]
        right_inv := fun k => by dsimp only; rw [eU.symm_apply_apply, hεη_app]
        map_add' := fun x y => by rw [map_add, map_add]
        map_mul' := fun x y => by
          let a : ℤ := η.hom.toAddMonoidHom (eU.symm x)
          let b : ℤ := η.hom.toAddMonoidHom (eU.symm y)
          have hx : x = eU (ε.hom.toAddMonoidHom a) := by rw [hηε_app, eU.apply_symm_apply]
          have hy : y = eU (ε.hom.toAddMonoidHom b) := by rw [hηε_app, eU.apply_symm_apply]
          have hmul_ab : eU (ε.hom.toAddMonoidHom a) * eU (ε.hom.toAddMonoidHom b) =
              eU (ε.hom.toAddMonoidHom (a * b)) := by
            have hm := (ctx.F_iso (unitMon C) ctx.valid_unit).map_mul
              (ε.hom.toAddMonoidHom a) (ε.hom.toAddMonoidHom b)
            have hmu : ConcreteCategory.hom
                (Functor.LaxMonoidal.μ U (𝟙_ C) (𝟙_ C) ≫ U.map (λ_ (𝟙_ C)).hom)
                (ε.hom.toAddMonoidHom a ⊗ₜ[ℤ] ε.hom.toAddMonoidHom b) =
                ε.hom.toAddMonoidHom (a * b) := by
              change ConcreteCategory.hom
                (Functor.LaxMonoidal.μ U (𝟙_ C) (𝟙_ C) ≫ U.map (λ_ (𝟙_ C)).hom)
                (ConcreteCategory.hom (Functor.LaxMonoidal.ε U) a ⊗ₜ[ℤ] ε.hom.toAddMonoidHom b) = _
              rw [mu_leftUnitor_apply U (𝟙_ C) a (ε.hom.toAddMonoidHom b)]
              rw [← map_zsmul ε.hom.toAddMonoidHom]; rfl
            change eU (ConcreteCategory.hom
              (Functor.LaxMonoidal.μ U (𝟙_ C) (𝟙_ C) ≫ U.map (λ_ (𝟙_ C)).hom)
              (ε.hom.toAddMonoidHom a ⊗ₜ[ℤ] ε.hom.toAddMonoidHom b)) = _ at hm
            rw [hmu] at hm; exact hm.symm
          conv_lhs => rw [hx, hy, hmul_ab]
          rw [eU.symm_apply_apply, hεη_app] }
    exact pdRing_ideal_bot_of_ring_int (ctx.F (unitMon C) ctx.valid_unit) rInt
  -- Step 3: Square-zero decomposition `U.obj (𝟙_ C ⊞ X) ≃+ ℤ × U.obj X` and `J_sub X`
  let sqEquiv (X : C) : U.obj (𝟙_ C ⊞ X) ≃+ (ctx.F (sqZeroMon X) (ctx.valid_sqZero X)).carrier :=
    (ctx.F_iso (sqZeroMon X) (ctx.valid_sqZero X)).toAddEquiv
  let sqP1 (X : C) : U.obj (𝟙_ C ⊞ X) →+ ℤ := (U.map biprod.fst ≫ η).hom.toAddMonoidHom
  let sqP2 (X : C) : U.obj (𝟙_ C ⊞ X) →+ U.obj X := (U.map biprod.snd).hom.toAddMonoidHom
  let sqI1 (X : C) : ℤ →+ U.obj (𝟙_ C ⊞ X) := (ε ≫ U.map biprod.inl).hom.toAddMonoidHom
  let sqI2 (X : C) : U.obj X →+ U.obj (𝟙_ C ⊞ X) := (U.map biprod.inr).hom.toAddMonoidHom
  have hsq_p1_i1 : ∀ (X : C) (a : ℤ), sqP1 X (sqI1 X a) = a := by
    intro X a
    change ConcreteCategory.hom ((ε ≫ U.map biprod.inl) ≫ (U.map biprod.fst ≫ η)) a = a
    rw [Category.assoc, ← Category.assoc (U.map biprod.inl), ← U.map_comp, biprod.inl_fst,
      U.map_id, Category.id_comp, hεη]; rfl
  have hsq_p1_i2 : ∀ (X : C) (x : U.obj X), sqP1 X (sqI2 X x) = 0 := by
    intro X x
    change ConcreteCategory.hom (U.map biprod.inr ≫ (U.map biprod.fst ≫ η)) x = 0
    rw [← Category.assoc, ← U.map_comp, biprod.inr_fst, U.map_zero, Limits.zero_comp]; rfl
  have hsq_p2_i1 : ∀ (X : C) (a : ℤ), sqP2 X (sqI1 X a) = 0 := by
    intro X a
    change ConcreteCategory.hom ((ε ≫ U.map biprod.inl) ≫ U.map biprod.snd) a = 0
    rw [Category.assoc, ← U.map_comp, biprod.inl_snd, U.map_zero, Limits.comp_zero]; rfl
  have hsq_p2_i2 : ∀ (X : C) (x : U.obj X), sqP2 X (sqI2 X x) = x := by
    intro X x
    change ConcreteCategory.hom (U.map biprod.inr ≫ U.map biprod.snd) x = x
    rw [← U.map_comp, biprod.inr_snd, U.map_id]; rfl
  have hsq_decomp : ∀ (X : C) (z : U.obj (𝟙_ C ⊞ X)),
      z = sqI1 X (sqP1 X z) + sqI2 X (sqP2 X z) := by
    intro X z
    have htot : U.map biprod.fst ≫ η ≫ ε ≫ U.map biprod.inl +
        U.map biprod.snd ≫ U.map biprod.inr = 𝟙 (U.obj (𝟙_ C ⊞ X)) := by
      rw [← Category.assoc η ε, hηε, Category.id_comp, ← U.map_comp, ← U.map_comp, ← U.map_add,
        biprod.total, U.map_id]
    have hz := congrArg (fun m : U.obj (𝟙_ C ⊞ X) ⟶ U.obj (𝟙_ C ⊞ X) =>
      ConcreteCategory.hom m z) htot
    have h1 : ConcreteCategory.hom (U.map biprod.fst ≫ η ≫ ε ≫ U.map biprod.inl) z =
        sqI1 X (sqP1 X z) := by
      have : U.map (biprod.fst : 𝟙_ C ⊞ X ⟶ 𝟙_ C) ≫ η ≫ ε ≫ U.map (biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ X) =
          (U.map (biprod.fst : 𝟙_ C ⊞ X ⟶ 𝟙_ C) ≫ η) ≫
            (ε ≫ U.map (biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ X)) := by simp only [Category.assoc]
      rw [this, ConcreteCategory.comp_apply]; rfl
    have h2 : ConcreteCategory.hom (U.map biprod.snd ≫ U.map biprod.inr) z =
        sqI2 X (sqP2 X z) := by
      rw [ConcreteCategory.comp_apply]; rfl
    have hz' : ConcreteCategory.hom (U.map biprod.fst ≫ η ≫ ε ≫ U.map biprod.inl) z +
        ConcreteCategory.hom (U.map biprod.snd ≫ U.map biprod.inr) z = z := by
      simpa using hz
    rw [h1, h2] at hz'
    exact hz'.symm
  have hsq_one : ∀ (X : C) (a : ℤ),
      sqEquiv X (sqI1 X a) = (a : (ctx.F (sqZeroMon X) (ctx.valid_sqZero X)).carrier) := by
    intro X a
    have h1 : sqEquiv X (sqI1 X 1) = (1 : (ctx.F (sqZeroMon X) (ctx.valid_sqZero X)).carrier) :=
      (ctx.F_iso (sqZeroMon X) (ctx.valid_sqZero X)).map_one
    have ha : a = a • (1 : ℤ) := by simp
    conv_lhs => rw [ha, map_zsmul, map_zsmul, h1]
    exact zsmul_one a
  have hsq_mul : ∀ (X : C) (z w : U.obj (𝟙_ C ⊞ X)),
      sqEquiv X z * sqEquiv X w =
        sqEquiv X (sqI1 X (sqP1 X z * sqP1 X w) +
          sqI2 X (sqP1 X z • sqP2 X w + sqP1 X w • sqP2 X z)) := by
    intro X z w
    have hm : sqEquiv X (ConcreteCategory.hom
        (Functor.LaxMonoidal.μ U (𝟙_ C ⊞ X) (𝟙_ C ⊞ X) ≫ U.map (sqZeroMul X)) (z ⊗ₜ[ℤ] w)) =
        sqEquiv X z * sqEquiv X w :=
      (ctx.F_iso (sqZeroMon X) (ctx.valid_sqZero X)).map_mul z w
    rw [← hm]
    apply congrArg (sqEquiv X)
    have hT1 : ConcreteCategory.hom
        (Functor.LaxMonoidal.μ U (𝟙_ C ⊞ X) (𝟙_ C ⊞ X) ≫
          U.map ((biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ C)).hom ≫ biprod.inl)) (z ⊗ₜ[ℤ] w) =
        sqI1 X (sqP1 X z * sqP1 X w) := by
      rw [U.map_comp, U.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural,
        Category.assoc, ConcreteCategory.comp_apply,
        ← Category.assoc (Functor.LaxMonoidal.μ U _ _), ConcreteCategory.comp_apply]
      change ConcreteCategory.hom (U.map biprod.inl)
        (ConcreteCategory.hom (Functor.LaxMonoidal.μ U (𝟙_ C) (𝟙_ C) ≫ U.map (λ_ (𝟙_ C)).hom)
          (ConcreteCategory.hom (U.map biprod.fst) z ⊗ₜ[ℤ]
            ConcreteCategory.hom (U.map biprod.fst) w)) = _
      rw [← hηε_app (ConcreteCategory.hom (U.map biprod.fst) z),
        ← hηε_app (ConcreteCategory.hom (U.map biprod.fst) w)]
      change ConcreteCategory.hom (U.map biprod.inl)
        (ConcreteCategory.hom (Functor.LaxMonoidal.μ U (𝟙_ C) (𝟙_ C) ≫ U.map (λ_ (𝟙_ C)).hom)
          (ConcreteCategory.hom (Functor.LaxMonoidal.ε U) (sqP1 X z) ⊗ₜ[ℤ]
            ε.hom.toAddMonoidHom (sqP1 X w))) = _
      rw [mu_leftUnitor_apply U (𝟙_ C)]
      change (U.map biprod.inl).hom.toAddMonoidHom (sqP1 X z • ε.hom.toAddMonoidHom (sqP1 X w)) =
        (ε ≫ U.map biprod.inl).hom.toAddMonoidHom (sqP1 X z * sqP1 X w)
      rw [← map_zsmul ε.hom.toAddMonoidHom]; rfl
    have hT2 : ConcreteCategory.hom
        (Functor.LaxMonoidal.μ U (𝟙_ C ⊞ X) (𝟙_ C ⊞ X) ≫
          U.map ((biprod.fst ⊗ₘ biprod.snd) ≫ (λ_ X).hom ≫ biprod.inr)) (z ⊗ₜ[ℤ] w) =
        sqI2 X (sqP1 X z • sqP2 X w) := by
      rw [U.map_comp, U.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural,
        Category.assoc, ConcreteCategory.comp_apply,
        ← Category.assoc (Functor.LaxMonoidal.μ U _ _), ConcreteCategory.comp_apply]
      change ConcreteCategory.hom (U.map biprod.inr)
        (ConcreteCategory.hom (Functor.LaxMonoidal.μ U (𝟙_ C) X ≫ U.map (λ_ X).hom)
          (ConcreteCategory.hom (U.map biprod.fst) z ⊗ₜ[ℤ]
            ConcreteCategory.hom (U.map biprod.snd) w)) = _
      rw [← hηε_app (ConcreteCategory.hom (U.map biprod.fst) z)]
      change ConcreteCategory.hom (U.map biprod.inr)
        (ConcreteCategory.hom (Functor.LaxMonoidal.μ U (𝟙_ C) X ≫ U.map (λ_ X).hom)
          (ConcreteCategory.hom (Functor.LaxMonoidal.ε U) (sqP1 X z) ⊗ₜ[ℤ] sqP2 X w)) = _
      rw [mu_leftUnitor_apply U X]
      rfl
    have hT3 : ConcreteCategory.hom
        (Functor.LaxMonoidal.μ U (𝟙_ C ⊞ X) (𝟙_ C ⊞ X) ≫
          U.map ((biprod.snd ⊗ₘ biprod.fst) ≫ (ρ_ X).hom ≫ biprod.inr)) (z ⊗ₜ[ℤ] w) =
        sqI2 X (sqP1 X w • sqP2 X z) := by
      rw [U.map_comp, U.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural,
        Category.assoc, ConcreteCategory.comp_apply,
        ← Category.assoc (Functor.LaxMonoidal.μ U _ _), ConcreteCategory.comp_apply]
      change ConcreteCategory.hom (U.map biprod.inr)
        (ConcreteCategory.hom (Functor.LaxMonoidal.μ U X (𝟙_ C) ≫ U.map (ρ_ X).hom)
          (ConcreteCategory.hom (U.map biprod.snd) z ⊗ₜ[ℤ]
            ConcreteCategory.hom (U.map biprod.fst) w)) = _
      rw [← hηε_app (ConcreteCategory.hom (U.map biprod.fst) w)]
      change ConcreteCategory.hom (U.map biprod.inr)
        (ConcreteCategory.hom (Functor.LaxMonoidal.μ U X (𝟙_ C) ≫ U.map (ρ_ X).hom)
          (sqP2 X z ⊗ₜ[ℤ] ConcreteCategory.hom (Functor.LaxMonoidal.ε U) (sqP1 X w))) = _
      rw [mu_rightUnitor_apply U X]
      rfl
    unfold sqZeroMul
    simp only [U.map_add, Preadditive.comp_add]
    change ConcreteCategory.hom
          (Functor.LaxMonoidal.μ U (𝟙_ C ⊞ X) (𝟙_ C ⊞ X) ≫
            U.map ((biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ C)).hom ≫ biprod.inl)) (z ⊗ₜ[ℤ] w) +
        ConcreteCategory.hom
          (Functor.LaxMonoidal.μ U (𝟙_ C ⊞ X) (𝟙_ C ⊞ X) ≫
            U.map ((biprod.fst ⊗ₘ biprod.snd) ≫ (λ_ X).hom ≫ biprod.inr)) (z ⊗ₜ[ℤ] w) +
        ConcreteCategory.hom
          (Functor.LaxMonoidal.μ U (𝟙_ C ⊞ X) (𝟙_ C ⊞ X) ≫
            U.map ((biprod.snd ⊗ₘ biprod.fst) ≫ (ρ_ X).hom ≫ biprod.inr)) (z ⊗ₜ[ℤ] w) = _
    rw [hT1, hT2, hT3, map_add, add_assoc]
  -- Define `J_sub X : AddSubgroup (U.obj X)`
  let J_sub (X : C) : AddSubgroup (U.obj X) :=
    ((ctx.F (sqZeroMon X) (ctx.valid_sqZero X)).ideal.toAddSubgroup).comap
      ((sqEquiv X).toAddMonoidHom.comp (sqI2 X))
  have hideal_iff : ∀ (X : C) (r : (ctx.F (sqZeroMon X) (ctx.valid_sqZero X)).carrier),
      r ∈ (ctx.F (sqZeroMon X) (ctx.valid_sqZero X)).ideal ↔
        sqP1 X ((sqEquiv X).symm r) = 0 ∧ sqP2 X ((sqEquiv X).symm r) ∈ J_sub X := by
    intro X r
    have haug_p1 : ∀ z : U.obj (𝟙_ C ⊞ X),
        sqEquiv X z ∈ (ctx.F (sqZeroMon X) (ctx.valid_sqZero X)).ideal → sqP1 X z = 0 := by
      intro z hz
      obtain ⟨φ, hφ⟩ := ctx.mapHom (ctx.valid_sqZero X) ctx.valid_unit (sqZeroAug X)
      have hmem : φ.toRingHom (sqEquiv X z) ∈ (ctx.F (unitMon C) ctx.valid_unit).ideal :=
        φ.isDPMorphism.ideal_comp (Ideal.mem_map_of_mem φ.toRingHom hz)
      rw [hunit_bot, Ideal.mem_bot] at hmem
      have hmem' : (ctx.F_iso (unitMon C) ctx.valid_unit).toAddEquiv
          (ConcreteCategory.hom (U.map (sqZeroAug X).hom) z) = 0 := (hφ z).trans hmem
      have hfst0 : ConcreteCategory.hom (U.map biprod.fst) z = 0 :=
        (ctx.F_iso (unitMon C) ctx.valid_unit).toAddEquiv.injective
          (hmem'.trans (map_zero _).symm)
      change ConcreteCategory.hom (U.map biprod.fst ≫ η) z = 0
      rw [ConcreteCategory.comp_apply, hfst0, map_zero]
    constructor
    · intro hr
      have hp1 : sqP1 X ((sqEquiv X).symm r) = 0 := by
        apply haug_p1 ((sqEquiv X).symm r)
        simpa using hr
      refine ⟨hp1, ?_⟩
      change sqEquiv X (sqI2 X (sqP2 X ((sqEquiv X).symm r))) ∈
        (ctx.F (sqZeroMon X) (ctx.valid_sqZero X)).ideal
      have hdec := hsq_decomp X ((sqEquiv X).symm r)
      rw [hp1, map_zero, zero_add] at hdec
      rw [← hdec, (sqEquiv X).apply_symm_apply]
      exact hr
    · rintro ⟨hp1, hp2⟩
      have hdec := hsq_decomp X ((sqEquiv X).symm r)
      rw [hp1, map_zero, zero_add] at hdec
      have : r = sqEquiv X (sqI2 X (sqP2 X ((sqEquiv X).symm r))) := by
        rw [← hdec, (sqEquiv X).apply_symm_apply]
      rw [this]; exact hp2
  have hJ_map : ∀ {X Y : C} (f : X ⟶ Y) (x : U.obj X),
      x ∈ J_sub X → ConcreteCategory.hom (U.map f) x ∈ J_sub Y := by
    intro X Y f x hx
    obtain ⟨φ, hφ⟩ := ctx.mapHom (ctx.valid_sqZero X) (ctx.valid_sqZero Y) (sqZeroMap f)
    have hmem : φ.toRingHom (sqEquiv X (sqI2 X x)) ∈
        (ctx.F (sqZeroMon Y) (ctx.valid_sqZero Y)).ideal :=
      φ.isDPMorphism.ideal_comp (Ideal.mem_map_of_mem φ.toRingHom hx)
    have hmem' : sqEquiv Y (ConcreteCategory.hom (U.map (sqZeroMap f).hom) (sqI2 X x)) ∈
        (ctx.F (sqZeroMon Y) (ctx.valid_sqZero Y)).ideal := (hφ (sqI2 X x)).symm ▸ hmem
    have hcomm_inr : ConcreteCategory.hom (U.map (sqZeroMap f).hom) (sqI2 X x) =
        sqI2 Y (ConcreteCategory.hom (U.map f) x) := by
      change ConcreteCategory.hom (U.map biprod.inr ≫ U.map (biprod.map (𝟙 (𝟙_ C)) f)) x =
        ConcreteCategory.hom (U.map f ≫ U.map biprod.inr) x
      rw [← U.map_comp, ← U.map_comp, biprod.inr_map]
    rw [hcomm_inr] at hmem'
    exact hmem'
  -- Step 4: Lifting `ModuleCat ℤ` morphisms preserving `J_sub` between torsion-free objects
  have hlift_tf : ∀ {X Y : C},
      (∀ (n : ℕ) (x : U.obj X), n ≠ 0 → n • x = 0 → x = 0) →
      (∀ (n : ℕ) (y : U.obj Y), n ≠ 0 → n • y = 0 → y = 0) →
      ∀ (ψ : U.obj X ⟶ U.obj Y),
      (∀ x : U.obj X, x ∈ J_sub X → ConcreteCategory.hom ψ x ∈ J_sub Y) →
      ∃ f : X ⟶ Y, U.map f = ψ := by
    intro X Y htfX htfY ψ hψ
    have hdp_zero : ∀ {Z : C},
        (∀ (n : ℕ) (z : U.obj Z), n ≠ 0 → n • z = 0 → z = 0) →
        ∀ (n : ℕ) (r : (ctx.F (sqZeroMon Z) (ctx.valid_sqZero Z)).carrier),
        2 ≤ n → r ∈ (ctx.F (sqZeroMon Z) (ctx.valid_sqZero Z)).ideal →
        (ctx.F (sqZeroMon Z) (ctx.valid_sqZero Z)).dp.dpow n r = 0 := by
      intro Z htfZ n r hn hr
      have hr_p1 : sqP1 Z ((sqEquiv Z).symm r) = 0 := ((hideal_iff Z r).mp hr).1
      have hr2 : r * r = 0 := by
        have h1 := hsq_mul Z ((sqEquiv Z).symm r) ((sqEquiv Z).symm r)
        rw [(sqEquiv Z).apply_symm_apply, hr_p1] at h1
        simpa using h1
      have hrn : r ^ n = 0 := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        rw [pow_add, sq, hr2, mul_zero]
      have hfac :=
        (ctx.F (sqZeroMon Z) (ctx.valid_sqZero Z)).dp.factorial_mul_dpow_eq_pow (n := n) hr
      rw [hrn] at hfac
      have hd_mem : (ctx.F (sqZeroMon Z) (ctx.valid_sqZero Z)).dp.dpow n r ∈
          (ctx.F (sqZeroMon Z) (ctx.valid_sqZero Z)).ideal :=
        (ctx.F (sqZeroMon Z) (ctx.valid_sqZero Z)).dp.dpow_mem (by omega) hr
      have hd_p1 : sqP1 Z ((sqEquiv Z).symm
          ((ctx.F (sqZeroMon Z) (ctx.valid_sqZero Z)).dp.dpow n r)) = 0 :=
        ((hideal_iff Z _).mp hd_mem).1
      let y : U.obj Z := sqP2 Z ((sqEquiv Z).symm
        ((ctx.F (sqZeroMon Z) (ctx.valid_sqZero Z)).dp.dpow n r))
      have hd_eq : (ctx.F (sqZeroMon Z) (ctx.valid_sqZero Z)).dp.dpow n r =
          sqEquiv Z (sqI2 Z y) := by
        have hdec := hsq_decomp Z ((sqEquiv Z).symm
          ((ctx.F (sqZeroMon Z) (ctx.valid_sqZero Z)).dp.dpow n r))
        rw [hd_p1, map_zero, zero_add] at hdec
        rw [← hdec, (sqEquiv Z).apply_symm_apply]
      have hsmul0 : n.factorial • y = 0 := by
        have h1 : ((n.factorial : ℕ) : (ctx.F (sqZeroMon Z) (ctx.valid_sqZero Z)).carrier) *
            sqEquiv Z (sqI2 Z y) = sqEquiv Z (sqI2 Z (n.factorial • y)) := by
          rw [← Int.cast_natCast, ← hsq_one Z (n.factorial : ℤ), hsq_mul Z]
          rw [hsq_p1_i1, hsq_p1_i2, hsq_p2_i1, hsq_p2_i2]
          simp [natCast_zsmul]
        rw [hd_eq, h1] at hfac
        have h2 : sqI2 Z (n.factorial • y) = 0 :=
          (sqEquiv Z).injective (hfac.trans (map_zero _).symm)
        have h3 := congrArg (sqP2 Z) h2
        rw [hsq_p2_i2, map_zero] at h3
        exact h3
      have hy0 : y = 0 := htfZ n.factorial y (Nat.factorial_ne_zero n) hsmul0
      rw [hd_eq, hy0, map_zero, map_zero]
    let Φ_hom : (ctx.F (sqZeroMon X) (ctx.valid_sqZero X)).carrier →+*
        (ctx.F (sqZeroMon Y) (ctx.valid_sqZero Y)).carrier :=
      { toFun := fun r =>
          sqEquiv Y (sqI1 Y (sqP1 X ((sqEquiv X).symm r)) +
            sqI2 Y (ConcreteCategory.hom ψ (sqP2 X ((sqEquiv X).symm r))))
        map_one' := by
          have h1 : (sqEquiv X).symm 1 = sqI1 X 1 :=
            (sqEquiv X).injective (by rw [(sqEquiv X).apply_symm_apply, hsq_one]; simp)
          rw [h1, hsq_p1_i1, hsq_p2_i1, map_zero, map_zero, add_zero, hsq_one]; simp
        map_zero' := by simp
        map_add' := fun r s => by
          simp only [map_add]
          abel
        map_mul' := fun r s => by
          let z := (sqEquiv X).symm r
          let w := (sqEquiv X).symm s
          have hzw : (sqEquiv X).symm (r * s) =
              sqI1 X (sqP1 X z * sqP1 X w) +
                sqI2 X (sqP1 X z • sqP2 X w + sqP1 X w • sqP2 X z) := by
            apply (sqEquiv X).injective
            rw [(sqEquiv X).apply_symm_apply]
            have h1 := hsq_mul X z w
            rw [(sqEquiv X).apply_symm_apply, (sqEquiv X).apply_symm_apply] at h1
            exact h1
          change sqEquiv Y (sqI1 Y (sqP1 X ((sqEquiv X).symm (r * s))) +
              sqI2 Y (ConcreteCategory.hom ψ (sqP2 X ((sqEquiv X).symm (r * s))))) =
            sqEquiv Y (sqI1 Y (sqP1 X z) + sqI2 Y (ConcreteCategory.hom ψ (sqP2 X z))) *
            sqEquiv Y (sqI1 Y (sqP1 X w) + sqI2 Y (ConcreteCategory.hom ψ (sqP2 X w)))
          rw [hzw, hsq_mul Y]
          simp only [map_add, hsq_p1_i1, hsq_p1_i2, hsq_p2_i1, hsq_p2_i2, add_zero, zero_add,
            map_zsmul, smul_zero] }
    let Φ : ctx.F (sqZeroMon X) (ctx.valid_sqZero X) ⟶ ctx.F (sqZeroMon Y) (ctx.valid_sqZero Y) :=
      { toRingHom := Φ_hom
        isDPMorphism :=
          { ideal_comp := by
              rw [Ideal.map_le_iff_le_comap]
              intro r hr
              obtain ⟨hp1, hp2⟩ := (hideal_iff X r).mp hr
              rw [Ideal.mem_comap, hideal_iff Y]
              dsimp only [Φ_hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
              rw [(sqEquiv Y).symm_apply_apply, map_add, map_add, hsq_p1_i1, hsq_p1_i2,
                hsq_p2_i1, hsq_p2_i2, add_zero, zero_add]
              exact ⟨hp1, hψ _ hp2⟩
            dpow_comp := fun {n} r hr => by
              have hΦr : Φ_hom r ∈ (ctx.F (sqZeroMon Y) (ctx.valid_sqZero Y)).ideal := by
                obtain ⟨hp1, hp2⟩ := (hideal_iff X r).mp hr
                rw [hideal_iff Y]
                dsimp only [Φ_hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
                rw [(sqEquiv Y).symm_apply_apply, map_add, map_add, hsq_p1_i1, hsq_p1_i2,
                  hsq_p2_i1, hsq_p2_i2, add_zero, zero_add]
                exact ⟨hp1, hψ _ hp2⟩
              match n with
              | 0 =>
                rw [(ctx.F (sqZeroMon X) (ctx.valid_sqZero X)).dp.dpow_zero hr,
                  (ctx.F (sqZeroMon Y) (ctx.valid_sqZero Y)).dp.dpow_zero hΦr, map_one]
              | 1 =>
                rw [(ctx.F (sqZeroMon X) (ctx.valid_sqZero X)).dp.dpow_one hr,
                  (ctx.F (sqZeroMon Y) (ctx.valid_sqZero Y)).dp.dpow_one hΦr]
              | k + 2 =>
                rw [hdp_zero htfX (k + 2) r (by omega) hr,
                  hdp_zero htfY (k + 2) (Φ_hom r) (by omega) hΦr, map_zero] } }
    obtain ⟨g, hg⟩ := ctx.liftHom (ctx.valid_sqZero X) (ctx.valid_sqZero Y) Φ
    have hg_apply : ∀ z : U.obj (𝟙_ C ⊞ X),
        ConcreteCategory.hom (U.map g.hom) z =
          sqI1 Y (sqP1 X z) + sqI2 Y (ConcreteCategory.hom ψ (sqP2 X z)) := by
      intro z
      apply (sqEquiv Y).injective
      change (ctx.F_iso (sqZeroMon Y) (ctx.valid_sqZero Y)).toAddEquiv
        (ConcreteCategory.hom (U.map g.hom) z) = _
      rw [hg z]
      dsimp only [Φ, Φ_hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      change sqEquiv Y (sqI1 Y (sqP1 X ((sqEquiv X).symm (sqEquiv X z))) +
        sqI2 Y (ConcreteCategory.hom ψ (sqP2 X ((sqEquiv X).symm (sqEquiv X z))))) = _
      rw [(sqEquiv X).symm_apply_apply]
    have hg_aug : g ≫ sqZeroAug Y = sqZeroAug X := by
      apply Mon.Hom.ext
      apply hfaith
      ext z
      change ConcreteCategory.hom (U.map (g.hom ≫ biprod.fst)) z =
        ConcreteCategory.hom (U.map biprod.fst) z
      rw [U.map_comp, ConcreteCategory.comp_apply, hg_apply]
      have hη_inj : Function.Injective η.hom.toAddMonoidHom := by
        intro u v huv
        rw [← hηε_app u, ← hηε_app v, huv]
      apply hη_inj
      change sqP1 Y (sqI1 Y (sqP1 X z) + sqI2 Y (ConcreteCategory.hom ψ (sqP2 X z))) = sqP1 X z
      rw [map_add, hsq_p1_i1, hsq_p1_i2, add_zero]
    have hg_eq := sqZero_aug_hom_eq g hg_aug
    refine ⟨biprod.inr ≫ g.hom ≫ biprod.snd, ?_⟩
    ext x
    change ConcreteCategory.hom (U.map (biprod.inr ≫ g.hom ≫ biprod.snd)) x =
      ConcreteCategory.hom ψ x
    rw [U.map_comp, U.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    change sqP2 Y (ConcreteCategory.hom (U.map g.hom) (sqI2 X x)) = ConcreteCategory.hom ψ x
    rw [hg_apply, map_add, hsq_p2_i1, hsq_p2_i2, zero_add, hsq_p2_i2]
  -- Step 5: Lift `pdDual k` to `M_of k : Mon C`, extract `e_of k : U.obj X_k ≃+ DualInt` and `B_k`
  let M_of (k : ℕ) : Mon C := Classical.choose (ctx.liftObj (pdDual k))
  let hM_of (k : ℕ) : ctx.IsValid (M_of k) :=
    Classical.choose (Classical.choose_spec (ctx.liftObj (pdDual k)))
  let c_of (k : ℕ) : ctx.F (M_of k) (hM_of k) ≅ pdDual k :=
    Classical.choice (Classical.choose_spec (Classical.choose_spec (ctx.liftObj (pdDual k))))
  let X_of (k : ℕ) : C := (M_of k).X
  let e_of (k : ℕ) : U.obj (X_of k) ≃+ DualInt :=
    (ctx.F_iso (M_of k) (hM_of k)).toAddEquiv.trans
      { toFun := (c_of k).hom.toRingHom
        invFun := (c_of k).inv.toRingHom
        left_inv := fun r =>
          congrArg (fun m : ctx.F (M_of k) (hM_of k) ⟶ ctx.F (M_of k) (hM_of k) => m.toRingHom r)
            (c_of k).hom_inv_id
        right_inv := fun r =>
          congrArg (fun m : pdDual k ⟶ pdDual k => m.toRingHom r) (c_of k).inv_hom_id
        map_add' := map_add (c_of k).hom.toRingHom }
  have he_one : ∀ (k : ℕ) (a : ℤ),
      e_of k (ConcreteCategory.hom (ε ≫ U.map (M_of k).mon.one) a) = ⟨a, 0⟩ := by
    intro k a
    have h1 : e_of k (ConcreteCategory.hom (ε ≫ U.map (M_of k).mon.one) 1) = (1 : DualInt) := by
      change (c_of k).hom.toRingHom
        ((ctx.F_iso (M_of k) (hM_of k)).toAddEquiv
          (ConcreteCategory.hom (ε ≫ U.map (M_of k).mon.one) 1)) = 1
      have h1' : (ctx.F_iso (M_of k) (hM_of k)).toAddEquiv
          (ConcreteCategory.hom (ε ≫ U.map (M_of k).mon.one) 1) = 1 :=
        (ctx.F_iso (M_of k) (hM_of k)).map_one
      rw [h1']
      exact map_one (c_of k).hom.toRingHom
    have ha : a = a • (1 : ℤ) := by simp
    have h2 : ConcreteCategory.hom (ε ≫ U.map (M_of k).mon.one) a =
        a • ConcreteCategory.hom (ε ≫ U.map (M_of k).mon.one) 1 := by
      let g : ℤ →+ U.obj (X_of k) := (ε ≫ U.map (M_of k).mon.one).hom.toAddMonoidHom
      change g a = a • g 1
      conv_lhs => rw [ha, map_zsmul]
    rw [h2, map_zsmul, h1]
    exact dualInt_ext (by rw [dualInt_zsmul_fst, dualInt_one_fst, mul_one])
      (by rw [dualInt_zsmul_snd, dualInt_one_snd, mul_zero])
  have he_mul : ∀ (k : ℕ) (x y : U.obj (X_of k)),
      e_of k (ConcreteCategory.hom
        (Functor.LaxMonoidal.μ U (X_of k) (X_of k) ≫ U.map (M_of k).mon.mul)
        (x ⊗ₜ[ℤ] y)) = e_of k x * e_of k y := by
    intro k x y
    change (c_of k).hom.toRingHom
      ((ctx.F_iso (M_of k) (hM_of k)).toAddEquiv
        (ConcreteCategory.hom (Functor.LaxMonoidal.μ U (X_of k) (X_of k) ≫ U.map (M_of k).mon.mul)
          (x ⊗ₜ[ℤ] y))) = _
    have hm' : (ctx.F_iso (M_of k) (hM_of k)).toAddEquiv
        (ConcreteCategory.hom (Functor.LaxMonoidal.μ U (X_of k) (X_of k) ≫ U.map (M_of k).mon.mul)
          (x ⊗ₜ[ℤ] y)) =
        (ctx.F_iso (M_of k) (hM_of k)).toAddEquiv x * (ctx.F_iso (M_of k) (hM_of k)).toAddEquiv y :=
      (ctx.F_iso (M_of k) (hM_of k)).map_mul x y
    rw [hm']
    exact map_mul (c_of k).hom.toRingHom _ _
  have htf_X : ∀ (k : ℕ) (n : ℕ) (x : U.obj (X_of k)), n ≠ 0 → n • x = 0 → x = 0 := by
    intro k n x hn hx
    apply (e_of k).injective
    rw [map_zero]
    have h1 := congrArg (e_of k) hx
    rw [map_nsmul, map_zero, ← natCast_zsmul] at h1
    have hf := congrArg DualInt.fst h1
    have hs := congrArg DualInt.snd h1
    rw [dualInt_zsmul_fst, dualInt_zero_fst] at hf
    rw [dualInt_zsmul_snd, dualInt_zero_snd] at hs
    have hn_z : (n : ℤ) ≠ 0 := by exact_mod_cast hn
    exact dualInt_ext ((mul_eq_zero.mp hf).resolve_left hn_z)
      ((mul_eq_zero.mp hs).resolve_left hn_z)
  have htf_unit : ∀ (n : ℕ) (u : U.obj (𝟙_ C)), n ≠ 0 → n • u = 0 → u = 0 := by
    intro n u hn hu
    let a : ℤ := η.hom.toAddMonoidHom u
    have h1 : n • a = 0 := by
      change n • η.hom.toAddMonoidHom u = 0
      rw [← map_nsmul, hu, map_zero]
    rw [nsmul_eq_mul] at h1
    have h2 : a = 0 := (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hn)
    rw [← hηε_app u, show η.hom.toAddMonoidHom u = a from rfl, h2, map_zero]
  -- Define `A : AddSubgroup ℤ` and `B_of k : AddSubgroup ℤ`
  let A : AddSubgroup ℤ := (J_sub (𝟙_ C)).comap ε.hom.toAddMonoidHom
  let B_of (k : ℕ) : AddSubgroup ℤ :=
    { carrier := { b : ℤ | (e_of k).symm ⟨0, b⟩ ∈ J_sub (X_of k) }
      add_mem' := fun {b1 b2} h1 h2 => by
        change (e_of k).symm ⟨0, b1 + b2⟩ ∈ J_sub (X_of k)
        have : (⟨0, b1 + b2⟩ : DualInt) = ⟨0, b1⟩ + ⟨0, b2⟩ :=
          dualInt_ext (by rw [dualInt_add_fst, add_zero]) rfl
        rw [this, map_add]; exact (J_sub (X_of k)).add_mem h1 h2
      zero_mem' := by
        change (e_of k).symm 0 ∈ J_sub (X_of k); rw [map_zero]; exact (J_sub (X_of k)).zero_mem
      neg_mem' := fun {b} hb => by
        change (e_of k).symm ⟨0, -b⟩ ∈ J_sub (X_of k)
        have : (⟨0, -b⟩ : DualInt) = -⟨0, b⟩ := dualInt_ext (by change (0 : ℤ) = -0; simp) rfl
        rw [this, map_neg]; exact (J_sub (X_of k)).neg_mem hb }
  -- Augmentation `π_k : X_k ⟶ 𝟙_ C` lifting `(a, b) ↦ a`
  have hpi_ex : ∀ k : ℕ, ∃ π : X_of k ⟶ 𝟙_ C,
      ∀ x : U.obj (X_of k), ConcreteCategory.hom (U.map π) x =
        ε.hom.toAddMonoidHom (e_of k x).fst := by
    intro k
    let augF : pdDual k ⟶ ctx.F (unitMon C) ctx.valid_unit :=
      { toRingHom :=
          { toFun := fun d => (d.fst : (ctx.F (unitMon C) ctx.valid_unit).carrier)
            map_one' := by
              change ((1 : DualInt).fst : (ctx.F (unitMon C) ctx.valid_unit).carrier) = 1
              rw [dualInt_one_fst, Int.cast_one]
            map_mul' := fun (x y : DualInt) => by
              change ((x * y).fst : (ctx.F (unitMon C) ctx.valid_unit).carrier) = _
              rw [dualInt_mul_fst, Int.cast_mul]
            map_zero' := by
              change ((0 : DualInt).fst : (ctx.F (unitMon C) ctx.valid_unit).carrier) = 0
              rw [dualInt_zero_fst, Int.cast_zero]
            map_add' := fun (x y : DualInt) => by
              change ((x + y).fst : (ctx.F (unitMon C) ctx.valid_unit).carrier) = _
              rw [dualInt_add_fst, Int.cast_add] }
        isDPMorphism :=
          { ideal_comp := by
              rw [Ideal.map_le_iff_le_comap]
              intro d hd
              rw [Ideal.mem_comap, hunit_bot, Ideal.mem_bot]
              change (d.fst : (ctx.F (unitMon C) ctx.valid_unit).carrier) = 0
              rw [hd.1, Int.cast_zero]
            dpow_comp := fun {n} d hd => by
              change (ctx.F (unitMon C) ctx.valid_unit).dp.dpow n (d.fst : _) =
                (((pdDual k).dp.dpow n d).fst : _)
              rw [hd.1, Int.cast_zero]
              cases n with
              | zero =>
                rw [(ctx.F (unitMon C) ctx.valid_unit).dp.dpow_zero
                      (ctx.F (unitMon C) ctx.valid_unit).ideal.zero_mem,
                  (pdDual k).dp.dpow_zero hd]
                change (1 : (ctx.F (unitMon C) ctx.valid_unit).carrier) = ((1 : DualInt).fst : _)
                rw [dualInt_one_fst, Int.cast_one]
              | succ m =>
                rw [(ctx.F (unitMon C) ctx.valid_unit).dp.dpow_eval_zero (Nat.succ_ne_zero m)]
                have hmem := (pdDual k).dp.dpow_mem (Nat.succ_ne_zero m) hd
                rw [hmem.1, Int.cast_zero] } }
    obtain ⟨fM, hfM⟩ := ctx.liftHom (hM_of k) ctx.valid_unit ((c_of k).hom ≫ augF)
    refine ⟨fM.hom, fun x => ?_⟩
    let eU0 : U.obj (𝟙_ C) ≃+ (ctx.F (unitMon C) ctx.valid_unit).carrier :=
      (ctx.F_iso (unitMon C) ctx.valid_unit).toAddEquiv
    apply eU0.injective
    rw [show eU0 (ConcreteCategory.hom (U.map fM.hom) x) = _ from hfM x]
    change ((e_of k x).fst : (ctx.F (unitMon C) ctx.valid_unit).carrier) =
      eU0 (ε.hom.toAddMonoidHom (e_of k x).fst)
    have hone : eU0 (ε.hom.toAddMonoidHom 1) = 1 := by
      have h := (ctx.F_iso (unitMon C) ctx.valid_unit).map_one
      change eU0 (ConcreteCategory.hom (ε ≫ U.map (𝟙 (𝟙_ C))) 1) = 1 at h
      rw [U.map_id, Category.comp_id] at h
      exact h
    have ha : (e_of k x).fst = (e_of k x).fst • (1 : ℤ) := by simp
    conv_rhs =>
      rw [ha, map_zsmul ε.hom.toAddMonoidHom, map_zsmul eU0, hone, zsmul_one]
  -- Exact characterization of `J_sub (X_of k)` as `A × B_of k`
  have hJ_X : ∀ (k : ℕ) (x : U.obj (X_of k)),
      x ∈ J_sub (X_of k) ↔ (e_of k x).fst ∈ A ∧ (e_of k x).snd ∈ B_of k := by
    intro k x
    obtain ⟨π, hπ⟩ := hpi_ex k
    let q : X_of k ⟶ X_of k := 𝟙 (X_of k) - π ≫ (M_of k).mon.one
    have hq_apply : ∀ y : U.obj (X_of k), e_of k (ConcreteCategory.hom (U.map q) y) =
        ⟨0, (e_of k y).snd⟩ := by
      intro y
      dsimp only [q]
      rw [U.map_sub, U.map_id, U.map_comp]
      change e_of k (y - ConcreteCategory.hom (U.map (M_of k).mon.one)
          (ConcreteCategory.hom (U.map π) y)) = _
      rw [hπ y, map_sub]
      have h2 := he_one k (e_of k y).fst
      change e_of k (ConcreteCategory.hom (U.map (M_of k).mon.one)
        (ε.hom.toAddMonoidHom (e_of k y).fst)) = ⟨(e_of k y).fst, 0⟩ at h2
      rw [h2]
      exact dualInt_ext (by rw [dualInt_sub_fst]; ring) (by rw [dualInt_sub_snd]; ring)
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · have hmem := hJ_map π x hx
        rw [hπ x] at hmem; exact hmem
      · have hmem := hJ_map q x hx
        have hqx : ConcreteCategory.hom (U.map q) x = (e_of k).symm ⟨0, (e_of k x).snd⟩ :=
          (e_of k).injective (by rw [hq_apply, (e_of k).apply_symm_apply])
        rw [hqx] at hmem; exact hmem
    · rintro ⟨ha, hb⟩
      have h1 : (e_of k).symm ⟨(e_of k x).fst, 0⟩ ∈ J_sub (X_of k) := by
        have hm := hJ_map (M_of k).mon.one (ε.hom.toAddMonoidHom (e_of k x).fst) ha
        have h2 : ConcreteCategory.hom (U.map (M_of k).mon.one)
            (ε.hom.toAddMonoidHom (e_of k x).fst) = (e_of k).symm ⟨(e_of k x).fst, 0⟩ :=
          (e_of k).injective (by rw [(e_of k).apply_symm_apply]; exact he_one k (e_of k x).fst)
        rw [h2] at hm; exact hm
      have hdec : x = (e_of k).symm ⟨(e_of k x).fst, 0⟩ + (e_of k).symm ⟨0, (e_of k x).snd⟩ := by
        apply (e_of k).injective
        rw [map_add, (e_of k).apply_symm_apply, (e_of k).apply_symm_apply]
        exact dualInt_ext (by rw [dualInt_add_fst, add_zero]) (by rw [dualInt_add_snd, zero_add])
      rw [hdec]
      exact (J_sub (X_of k)).add_mem h1 hb
  -- Step 6: Prove `B_of a ≤ B_of b ↔ b ∣ a`
  have hB_div : ∀ a b : ℕ, B_of a ≤ B_of b ↔ b ∣ a := by
    intro a b
    constructor
    · intro hle
      let ψ : U.obj (X_of a) ⟶ U.obj (X_of b) :=
        ModuleCat.ofHom
          { toFun := fun x => (e_of b).symm (e_of a x)
            map_add' := fun x y => by rw [map_add, map_add]
            map_smul' := fun r x => by
              rw [modCat_int_smul_eq_zsmul, modCat_int_smul_eq_zsmul, map_zsmul, map_zsmul]; rfl }
      have hψ_J : ∀ x : U.obj (X_of a),
          x ∈ J_sub (X_of a) → ConcreteCategory.hom ψ x ∈ J_sub (X_of b) := by
        intro x hx
        change (e_of b).symm (e_of a x) ∈ J_sub (X_of b)
        rw [hJ_X b, (e_of b).apply_symm_apply]
        obtain ⟨ha, hb⟩ := (hJ_X a x).mp hx
        exact ⟨ha, hle hb⟩
      obtain ⟨h, hh⟩ := hlift_tf (htf_X a) (htf_X b) ψ hψ_J
      have hh_apply : ∀ x : U.obj (X_of a),
          ConcreteCategory.hom (U.map h) x = (e_of b).symm (e_of a x) := fun x => by rw [hh]; rfl
      have h_one : (M_of a).mon.one ≫ h = (M_of b).mon.one := by
        apply hfaith
        ext u
        rw [← hηε_app u]
        apply (e_of b).injective
        rw [U.map_comp, ConcreteCategory.comp_apply, hh_apply, (e_of b).apply_symm_apply]
        change e_of a (ConcreteCategory.hom (ε ≫ U.map (M_of a).mon.one) _) =
          e_of b (ConcreteCategory.hom (ε ≫ U.map (M_of b).mon.one) _)
        rw [he_one a, he_one b]
      have h_mul : (M_of a).mon.mul ≫ h = (h ⊗ₘ h) ≫ (M_of b).mon.mul := by
        apply hfaith
        have hmu_eq : Functor.LaxMonoidal.μ U (X_of a) (X_of a) ≫
            U.map ((M_of a).mon.mul ≫ h) =
            Functor.LaxMonoidal.μ U (X_of a) (X_of a) ≫
            U.map ((h ⊗ₘ h) ≫ (M_of b).mon.mul) := by
          refine modCat_tprod_ext (fun x y => ?_)
          apply (e_of b).injective
          rw [U.map_comp, ← Category.assoc, ConcreteCategory.comp_apply, hh_apply,
            (e_of b).apply_symm_apply, he_mul a]
          rw [U.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural, Category.assoc,
            ConcreteCategory.comp_apply]
          change _ = e_of b (ConcreteCategory.hom
            (Functor.LaxMonoidal.μ U (X_of b) (X_of b) ≫ U.map (M_of b).mon.mul)
            (ConcreteCategory.hom (U.map h) x ⊗ₜ[ℤ] ConcreteCategory.hom (U.map h) y))
          rw [he_mul b, hh_apply, hh_apply, (e_of b).apply_symm_apply, (e_of b).apply_symm_apply]
        have := congrArg (Functor.OplaxMonoidal.δ U (X_of a) (X_of a) ≫ ·) hmu_eq
        simpa [← Category.assoc, Functor.Monoidal.δ_μ] using this
      let hMon : M_of a ⟶ M_of b := Mon.Hom.mk' h h_one h_mul
      obtain ⟨φ, hφ⟩ := ctx.mapHom (hM_of a) (hM_of b) hMon
      let φDual : pdDual a ⟶ pdDual b := (c_of a).inv ≫ φ ≫ (c_of b).hom
      have hφ_id : ∀ d : DualInt, φDual.toRingHom d = d := by
        intro d
        let x : U.obj (X_of a) := (e_of a).symm d
        have hx : (ctx.F_iso (M_of a) (hM_of a)).toAddEquiv x = (c_of a).inv.toRingHom d := by
          have h1 : (c_of a).hom.toRingHom ((ctx.F_iso (M_of a) (hM_of a)).toAddEquiv x) = d :=
            (e_of a).apply_symm_apply d
          have h2 := congrArg (c_of a).inv.toRingHom h1
          have h3 : (c_of a).inv.toRingHom ((c_of a).hom.toRingHom
              ((ctx.F_iso (M_of a) (hM_of a)).toAddEquiv x)) =
              (ctx.F_iso (M_of a) (hM_of a)).toAddEquiv x :=
            congrArg (fun m : ctx.F (M_of a) (hM_of a) ⟶ ctx.F (M_of a) (hM_of a) => m.toRingHom _)
              (c_of a).hom_inv_id
          rw [h3] at h2; exact h2
        change (c_of b).hom.toRingHom (φ.toRingHom ((c_of a).inv.toRingHom d)) = d
        rw [← hx, ← hφ x, hh_apply]
        change e_of b ((e_of b).symm (e_of a ((e_of a).symm d))) = d
        rw [(e_of a).apply_symm_apply, (e_of b).apply_symm_apply]
      have ha_mem : (⟨0, (a : ℤ)⟩ : DualInt) ∈ (pdDual a).ideal := ⟨rfl, dvd_rfl⟩
      have hb_mem : (⟨0, (a : ℤ)⟩ : DualInt) ∈ (pdDual b).ideal := by
        rw [← hφ_id ⟨0, (a : ℤ)⟩]
        exact φDual.isDPMorphism.ideal_comp (Ideal.mem_map_of_mem φDual.toRingHom ha_mem)
      exact Int.ofNat_dvd.mp hb_mem.2
    · intro hdvd
      have hdvd_z : (b : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr hdvd
      let idPD : pdDual a ⟶ pdDual b :=
        { toRingHom := RingHom.id DualInt
          isDPMorphism :=
            { ideal_comp := by
                change Ideal.map (RingHom.id DualInt) (dualIdeal a) ≤ dualIdeal b
                rw [Ideal.map_id]
                intro d hd
                exact ⟨hd.1, dvd_trans hdvd_z hd.2⟩
              dpow_comp := fun {n} (d : DualInt) hd => by
                have hda : d ∈ dualIdeal a := hd
                have hd' : d ∈ dualIdeal b := ⟨hd.1, dvd_trans hdvd_z hd.2⟩
                change (dualDP b).dpow n d = (dualDP a).dpow n d
                dsimp only [dualDP]
                simp only [hd', hda, ↓reduceIte] } }
      obtain ⟨fM, hfM⟩ := ctx.liftHom (hM_of a) (hM_of b) ((c_of a).hom ≫ idPD ≫ (c_of b).inv)
      intro y hy
      have hmem := hJ_map fM.hom ((e_of a).symm ⟨0, y⟩) hy
      have hfeq : ConcreteCategory.hom (U.map fM.hom) ((e_of a).symm ⟨0, y⟩) =
          (e_of b).symm ⟨0, y⟩ := by
        apply (e_of b).injective
        rw [(e_of b).apply_symm_apply]
        change (c_of b).hom.toRingHom ((ctx.F_iso (M_of b) (hM_of b)).toAddEquiv
          (ConcreteCategory.hom (U.map fM.hom) ((e_of a).symm ⟨0, y⟩))) = ⟨0, y⟩
        rw [hfM]
        change (c_of b).hom.toRingHom ((c_of b).inv.toRingHom
          (e_of a ((e_of a).symm ⟨0, y⟩))) = ⟨0, y⟩
        rw [(e_of a).apply_symm_apply]
        exact congrArg (fun m : pdDual b ⟶ pdDual b => m.toRingHom ⟨0, y⟩) (c_of b).inv_hom_id
      rw [hfeq] at hmem
      exact hmem
  -- Step 7: `B_of 0 = ⊥` and `B_of 1 = dℤ` for some `d > 0`
  have hB0 : B_of 0 = ⊥ := int_subgroup_chain_bot B_of hB_div
  have hB1_ne : B_of 1 ≠ ⊥ := by
    intro hbot
    have hle : B_of 1 ≤ B_of 0 := by rw [hbot]; exact bot_le
    have h01 : 0 ∣ 1 := (hB_div 1 0).mp hle
    exact absurd (zero_dvd_iff.mp h01) (by decide)
  obtain ⟨d, hd_pos, hd_iff⟩ := intSubgroup_of_ne_bot (B_of 1) hB1_ne
  -- Helper: comparing `(X_k, m_c)` (`c ≠ 0`) with `quadMon C 0 c` gives `X_k ≅ 𝟙 ⊞ 𝟙`
  have hcompare : ∀ (k : ℕ) (c : ℤ) (hc : c ≠ 0) (Δ : X_of k ⊗ X_of k ⟶ X_of k),
      (∀ x y : U.obj (X_of k),
        e_of k (ConcreteCategory.hom
          (Functor.LaxMonoidal.μ U (X_of k) (X_of k) ≫ U.map Δ) (x ⊗ₜ[ℤ] y)) =
          ⟨0, c * (e_of k x).snd * (e_of k y).snd⟩) →
      Nonempty (X_of k ≅ 𝟙_ C ⊞ 𝟙_ C) := by
    intro k c hc Δ hΔ
    let mDef : MonObj (X_of k) :=
      deformedMonObj U hfaith (M_of k) (e_of k) (he_one k) (he_mul k) c Δ hΔ
    have hcomm_def : ∀ x y : U.obj (X_of k),
        ConcreteCategory.hom
          (Functor.LaxMonoidal.μ U (X_of k) (X_of k) ≫ U.map mDef.mul) (x ⊗ₜ[ℤ] y) =
        ConcreteCategory.hom
          (Functor.LaxMonoidal.μ U (X_of k) (X_of k) ≫ U.map mDef.mul) (y ⊗ₜ[ℤ] x) := by
      intro x y
      apply (e_of k).injective
      change e_of k (ConcreteCategory.hom
          (Functor.LaxMonoidal.μ U (X_of k) (X_of k) ≫ U.map ((M_of k).mon.mul + Δ)) (x ⊗ₜ[ℤ] y)) =
        e_of k (ConcreteCategory.hom
          (Functor.LaxMonoidal.μ U (X_of k) (X_of k) ≫ U.map ((M_of k).mon.mul + Δ)) (y ⊗ₜ[ℤ] x))
      simp only [U.map_add, Preadditive.comp_add]
      change e_of k (ConcreteCategory.hom (Functor.LaxMonoidal.μ U _ _ ≫
          U.map (M_of k).mon.mul) (x ⊗ₜ[ℤ] y) +
        ConcreteCategory.hom (Functor.LaxMonoidal.μ U _ _ ≫ U.map Δ) (x ⊗ₜ[ℤ] y)) =
        e_of k (ConcreteCategory.hom (Functor.LaxMonoidal.μ U _ _ ≫
          U.map (M_of k).mon.mul) (y ⊗ₜ[ℤ] x) +
        ConcreteCategory.hom (Functor.LaxMonoidal.μ U _ _ ≫ U.map Δ) (y ⊗ₜ[ℤ] x))
      rw [map_add, map_add, he_mul k, he_mul k, hΔ, hΔ]
      exact dualInt_ext
        (by rw [dualInt_add_fst, dualInt_add_fst, dualInt_mul_fst, dualInt_mul_fst]; ring)
        (by rw [dualInt_add_snd, dualInt_add_snd, dualInt_mul_snd, dualInt_mul_snd]; ring)
    let NDef : Mon C := @Mon.mk C _ _ (X_of k) mDef
    have hNDef : ctx.IsValid NDef := ctx.valid_of_comm (X_of k) mDef hcomm_def hfaith
    let NQuad : Mon C := quadMon C 0 c
    have hNQuad : ctx.IsValid NQuad := ctx.valid_quad 0 c
    let eDef : U.obj (X_of k) ≃+ (ctx.F NDef hNDef).carrier := (ctx.F_iso NDef hNDef).toAddEquiv
    let t1 : (ctx.F NDef hNDef).carrier := eDef ((e_of k).symm ⟨0, 1⟩)
    have hdef_one : ∀ a : ℤ, eDef ((e_of k).symm ⟨a, 0⟩) = (a : (ctx.F NDef hNDef).carrier) := by
      intro a
      have h1 : eDef ((e_of k).symm ⟨1, 0⟩) = 1 := by
        have hε1 : (e_of k).symm ⟨1, 0⟩ =
            ConcreteCategory.hom (ε ≫ U.map (M_of k).mon.one) 1 :=
          (e_of k).injective (by rw [(e_of k).apply_symm_apply, he_one k 1])
        rw [hε1]
        exact (ctx.F_iso NDef hNDef).map_one
      have ha : (⟨a, 0⟩ : DualInt) = a • ⟨1, 0⟩ :=
        dualInt_ext (by rw [dualInt_zsmul_fst, mul_one]) (by rw [dualInt_zsmul_snd, mul_zero])
      rw [ha, map_zsmul, map_zsmul, h1, zsmul_one]
    have hdef_t : ∀ b : ℤ,
        eDef ((e_of k).symm ⟨0, b⟩) = (b : (ctx.F NDef hNDef).carrier) * t1 := by
      intro b
      have hb : (⟨0, b⟩ : DualInt) = b • ⟨0, 1⟩ :=
        dualInt_ext (by rw [dualInt_zsmul_fst, mul_zero]) (by rw [dualInt_zsmul_snd, mul_one])
      rw [hb, map_zsmul, map_zsmul, zsmul_eq_mul]
    have ht1_sq : t1 * t1 = (c : (ctx.F NDef hNDef).carrier) * t1 := by
      have hm := (ctx.F_iso NDef hNDef).map_mul ((e_of k).symm ⟨0, 1⟩) ((e_of k).symm ⟨0, 1⟩)
      have hmul_val : ConcreteCategory.hom
          (Functor.LaxMonoidal.μ U (X_of k) (X_of k) ≫ U.map mDef.mul)
          ((e_of k).symm ⟨0, 1⟩ ⊗ₜ[ℤ] (e_of k).symm ⟨0, 1⟩) = (e_of k).symm ⟨0, c⟩ := by
        apply (e_of k).injective
        rw [(e_of k).apply_symm_apply]
        change e_of k (ConcreteCategory.hom
            (Functor.LaxMonoidal.μ U _ _ ≫ U.map ((M_of k).mon.mul + Δ))
            ((e_of k).symm ⟨0, 1⟩ ⊗ₜ[ℤ] (e_of k).symm ⟨0, 1⟩)) = ⟨0, c⟩
        simp only [U.map_add, Preadditive.comp_add]
        change e_of k (ConcreteCategory.hom (Functor.LaxMonoidal.μ U _ _ ≫
            U.map (M_of k).mon.mul) _ +
          ConcreteCategory.hom (Functor.LaxMonoidal.μ U _ _ ≫ U.map Δ) _) = ⟨0, c⟩
        rw [map_add, he_mul k, hΔ, (e_of k).apply_symm_apply]
        exact dualInt_ext (by rw [dualInt_add_fst, dualInt_mul_fst]; ring)
          (by rw [dualInt_add_snd, dualInt_mul_snd]; ring)
      change eDef (ConcreteCategory.hom
          (Functor.LaxMonoidal.μ U (X_of k) (X_of k) ≫ U.map mDef.mul)
          ((e_of k).symm ⟨0, 1⟩ ⊗ₜ[ℤ] (e_of k).symm ⟨0, 1⟩)) = t1 * t1 at hm
      rw [hmul_val, hdef_t c] at hm
      exact hm.symm
    have ht1_lin : ∀ a b : ℤ,
        (a : (ctx.F NDef hNDef).carrier) + (b : (ctx.F NDef hNDef).carrier) * t1 = 0 →
        a = 0 ∧ b = 0 := by
      intro a b hab
      rw [← hdef_one a, ← hdef_t b, ← map_add, ← map_add] at hab
      have h0 : (⟨a, 0⟩ : DualInt) + ⟨0, b⟩ = 0 :=
        (e_of k).symm.injective
          (by rw [map_zero]; exact eDef.injective (hab.trans (map_zero eDef).symm))
      exact ⟨by simpa [dualInt_add_fst, dualInt_zero_fst] using congrArg DualInt.fst h0,
        by simpa [dualInt_add_snd, dualInt_zero_snd] using congrArg DualInt.snd h0⟩
    have ht1_span : ∀ r : (ctx.F NDef hNDef).carrier,
        ∃ a b : ℤ,
          r = (a : (ctx.F NDef hNDef).carrier) + (b : (ctx.F NDef hNDef).carrier) * t1 := by
      intro r
      let d0 : DualInt := e_of k (eDef.symm r)
      refine ⟨d0.fst, d0.snd, ?_⟩
      rw [← hdef_one, ← hdef_t, ← map_add, ← map_add]
      have hd0 : (⟨d0.fst, 0⟩ : DualInt) + ⟨0, d0.snd⟩ = d0 :=
        dualInt_ext (by rw [dualInt_add_fst, add_zero]) (by rw [dualInt_add_snd, zero_add])
      rw [hd0, (e_of k).symm_apply_apply, eDef.apply_symm_apply]
    obtain ⟨t2, ht2_raw, ht2_lin, ht2_span⟩ :=
      @quadMon_ring_basis C _ _ _ _ _ U _ _ 0 c (ctx.F NQuad hNQuad).carrier
        (ctx.F NQuad hNQuad).commRing.toRing (ctx.F_iso NQuad hNQuad)
    have ht2_sq : t2 * t2 = (c : (ctx.F NQuad hNQuad).carrier) * t2 := by
      rw [ht2_raw, Int.cast_zero, zero_add]
    have hbot1 : (ctx.F NDef hNDef).ideal = ⊥ :=
      pdRing_ideal_bot_of_Rd (ctx.F NDef hNDef) c hc t1 ht1_sq ht1_lin ht1_span
    have hbot2 : (ctx.F NQuad hNQuad).ideal = ⊥ :=
      pdRing_ideal_bot_of_Rd (ctx.F NQuad hNQuad) c hc t2 ht2_sq ht2_lin ht2_span
    let cA2 : (ctx.F NQuad hNQuad).carrier → ℤ := fun r => Classical.choose (ht2_span r)
    let cB2 : (ctx.F NQuad hNQuad).carrier → ℤ :=
      fun r => Classical.choose (Classical.choose_spec (ht2_span r))
    have hc2 : ∀ r, r = (cA2 r : (ctx.F NQuad hNQuad).carrier) +
        (cB2 r : (ctx.F NQuad hNQuad).carrier) * t2 :=
      fun r => Classical.choose_spec (Classical.choose_spec (ht2_span r))
    have hc2_uniq : ∀ (r : (ctx.F NQuad hNQuad).carrier) (a b : ℤ),
        r = (a : (ctx.F NQuad hNQuad).carrier) + (b : (ctx.F NQuad hNQuad).carrier) * t2 →
        cA2 r = a ∧ cB2 r = b := by
      intro r a b hr
      have hsub : ((cA2 r - a : ℤ) : (ctx.F NQuad hNQuad).carrier) +
          ((cB2 r - b : ℤ) : (ctx.F NQuad hNQuad).carrier) * t2 = 0 := by
        push_cast
        have h1 := (hc2 r).symm.trans hr
        have h2 : (cA2 r : (ctx.F NQuad hNQuad).carrier) - a +
            ((cB2 r : (ctx.F NQuad hNQuad).carrier) - b) * t2 =
            ((cA2 r : (ctx.F NQuad hNQuad).carrier) +
              (cB2 r : (ctx.F NQuad hNQuad).carrier) * t2) - (a + b * t2) := by ring
        rw [h2, h1, sub_self]
      obtain ⟨h1, h2⟩ := ht2_lin _ _ hsub
      exact ⟨by omega, by omega⟩
    let ringEquiv : (ctx.F NDef hNDef).carrier ≃+* (ctx.F NQuad hNQuad).carrier :=
      { toFun := fun r =>
          ((e_of k (eDef.symm r)).fst : (ctx.F NQuad hNQuad).carrier) +
            ((e_of k (eDef.symm r)).snd : (ctx.F NQuad hNQuad).carrier) * t2
        invFun := fun s =>
          (cA2 s : (ctx.F NDef hNDef).carrier) + (cB2 s : (ctx.F NDef hNDef).carrier) * t1
        left_inv := fun r => by
          dsimp only
          obtain ⟨ha, hb⟩ := hc2_uniq _ (e_of k (eDef.symm r)).fst (e_of k (eDef.symm r)).snd rfl
          rw [ha, hb, ← hdef_one, ← hdef_t, ← map_add, ← map_add]
          have hd0 : (⟨(e_of k (eDef.symm r)).fst, 0⟩ : DualInt) +
              ⟨0, (e_of k (eDef.symm r)).snd⟩ = e_of k (eDef.symm r) :=
            dualInt_ext (by rw [dualInt_add_fst, add_zero]) (by rw [dualInt_add_snd, zero_add])
          rw [hd0, (e_of k).symm_apply_apply, eDef.apply_symm_apply]
        right_inv := fun s => by
          dsimp only
          have h1 : (cA2 s : (ctx.F NDef hNDef).carrier) +
              (cB2 s : (ctx.F NDef hNDef).carrier) * t1 =
              eDef ((e_of k).symm ⟨cA2 s, cB2 s⟩) := by
            rw [← hdef_one, ← hdef_t, ← map_add, ← map_add]
            congr 2
            exact dualInt_ext (by rw [dualInt_add_fst, add_zero])
              (by rw [dualInt_add_snd, zero_add])
          rw [h1, eDef.symm_apply_apply, (e_of k).apply_symm_apply]
          exact (hc2 s).symm
        map_add' := fun r1 r2 => by
          simp only [map_add, dualInt_add_fst, dualInt_add_snd]
          push_cast; ring
        map_mul' := fun r1 r2 => by
          let a1 := (e_of k (eDef.symm r1)).fst
          let b1 := (e_of k (eDef.symm r1)).snd
          let a2 := (e_of k (eDef.symm r2)).fst
          let b2 := (e_of k (eDef.symm r2)).snd
          have hr1 : r1 = (a1 : (ctx.F NDef hNDef).carrier) +
              (b1 : (ctx.F NDef hNDef).carrier) * t1 := by
            rw [← hdef_one, ← hdef_t, ← map_add, ← map_add]
            have : (⟨a1, 0⟩ : DualInt) + ⟨0, b1⟩ = e_of k (eDef.symm r1) :=
              dualInt_ext (by rw [dualInt_add_fst, add_zero]) (by rw [dualInt_add_snd, zero_add])
            rw [this, (e_of k).symm_apply_apply, eDef.apply_symm_apply]
          have hr2 : r2 = (a2 : (ctx.F NDef hNDef).carrier) +
              (b2 : (ctx.F NDef hNDef).carrier) * t1 := by
            rw [← hdef_one, ← hdef_t, ← map_add, ← map_add]
            have : (⟨a2, 0⟩ : DualInt) + ⟨0, b2⟩ = e_of k (eDef.symm r2) :=
              dualInt_ext (by rw [dualInt_add_fst, add_zero]) (by rw [dualInt_add_snd, zero_add])
            rw [this, (e_of k).symm_apply_apply, eDef.apply_symm_apply]
          have hprod : r1 * r2 =
              eDef ((e_of k).symm ⟨a1 * a2, a1 * b2 + b1 * a2 + c * b1 * b2⟩) := by
            rw [hr1, hr2]
            have h3 : ((a1 : (ctx.F NDef hNDef).carrier) + (b1 : (ctx.F NDef hNDef).carrier) * t1) *
                ((a2 : (ctx.F NDef hNDef).carrier) + (b2 : (ctx.F NDef hNDef).carrier) * t1) =
                ((a1 * a2 : ℤ) : (ctx.F NDef hNDef).carrier) +
                  ((a1 * b2 + b1 * a2 + c * b1 * b2 : ℤ) : (ctx.F NDef hNDef).carrier) * t1 := by
              calc ((a1 : (ctx.F NDef hNDef).carrier) + (b1 : (ctx.F NDef hNDef).carrier) * t1) *
                      ((a2 : (ctx.F NDef hNDef).carrier) + (b2 : (ctx.F NDef hNDef).carrier) * t1)
                  = (a1 : (ctx.F NDef hNDef).carrier) * a2 +
                    ((a1 : (ctx.F NDef hNDef).carrier) * b2 +
                      (b1 : (ctx.F NDef hNDef).carrier) * a2) * t1 +
                    (b1 : (ctx.F NDef hNDef).carrier) * b2 * (t1 * t1) := by ring
                _ = _ := by rw [ht1_sq]; push_cast; ring
            rw [h3, ← hdef_one, ← hdef_t, ← map_add, ← map_add]
            congr 2
            exact dualInt_ext (by rw [dualInt_add_fst, add_zero])
              (by rw [dualInt_add_snd, zero_add])
          rw [hprod, eDef.symm_apply_apply, (e_of k).apply_symm_apply]
          calc ((a1 * a2 : ℤ) : (ctx.F NQuad hNQuad).carrier) +
                  ((a1 * b2 + b1 * a2 + c * b1 * b2 : ℤ) : (ctx.F NQuad hNQuad).carrier) * t2
              = (a1 : (ctx.F NQuad hNQuad).carrier) * a2 +
                ((a1 : (ctx.F NQuad hNQuad).carrier) * b2 +
                  (b1 : (ctx.F NQuad hNQuad).carrier) * a2) * t2 +
                (b1 : (ctx.F NQuad hNQuad).carrier) * b2 *
                  ((c : (ctx.F NQuad hNQuad).carrier) * t2) := by
                push_cast; ring
            _ = ((a1 : (ctx.F NQuad hNQuad).carrier) + (b1 : (ctx.F NQuad hNQuad).carrier) * t2) *
                ((a2 : (ctx.F NQuad hNQuad).carrier) +
                  (b2 : (ctx.F NQuad hNQuad).carrier) * t2) := by
                rw [← ht2_sq]; ring }
    exact ctx.iso_reflect hNDef hNQuad ⟨pdRingIsoOfBot hbot1 hbot2 ringEquiv⟩
  -- Characterize `J_sub (𝟙_ C ⊞ 𝟙_ C)` as `A × A`
  let bipF1 : U.obj (𝟙_ C ⊞ 𝟙_ C) →+ ℤ := (U.map biprod.fst ≫ η).hom.toAddMonoidHom
  let bipF2 : U.obj (𝟙_ C ⊞ 𝟙_ C) →+ ℤ := (U.map biprod.snd ≫ η).hom.toAddMonoidHom
  let bipI1 : ℤ →+ U.obj (𝟙_ C ⊞ 𝟙_ C) := (ε ≫ U.map biprod.inl).hom.toAddMonoidHom
  let bipI2 : ℤ →+ U.obj (𝟙_ C ⊞ 𝟙_ C) := (ε ≫ U.map biprod.inr).hom.toAddMonoidHom
  have hbip_decomp : ∀ z : U.obj (𝟙_ C ⊞ 𝟙_ C), z = bipI1 (bipF1 z) + bipI2 (bipF2 z) := by
    intro z
    have h1 := hsq_decomp (𝟙_ C) z
    have h2 : sqI2 (𝟙_ C) (sqP2 (𝟙_ C) z) = bipI2 (bipF2 z) := by
      change ConcreteCategory.hom (U.map biprod.inr) (ConcreteCategory.hom (U.map biprod.snd) z) =
        ConcreteCategory.hom (U.map biprod.inr)
          (ε.hom.toAddMonoidHom (η.hom.toAddMonoidHom (ConcreteCategory.hom (U.map biprod.snd) z)))
      rw [hηε_app]
    rw [← h2]; exact h1
  have hbip_J : ∀ z : U.obj (𝟙_ C ⊞ 𝟙_ C),
      z ∈ J_sub (𝟙_ C ⊞ 𝟙_ C) ↔ bipF1 z ∈ A ∧ bipF2 z ∈ A := by
    intro z
    constructor
    · intro hz
      refine ⟨?_, ?_⟩
      · have hm := hJ_map biprod.fst z hz
        rw [← hηε_app (ConcreteCategory.hom (U.map biprod.fst) z)] at hm; exact hm
      · have hm := hJ_map biprod.snd z hz
        rw [← hηε_app (ConcreteCategory.hom (U.map biprod.snd) z)] at hm; exact hm
    · rintro ⟨h1, h2⟩
      rw [hbip_decomp z]
      exact (J_sub (𝟙_ C ⊞ 𝟙_ C)).add_mem
        (hJ_map biprod.inl (ε.hom.toAddMonoidHom (bipF1 z)) h1)
        (hJ_map biprod.inr (ε.hom.toAddMonoidHom (bipF2 z)) h2)
  -- Step 8: Case split on `A = ⊥` vs `A ≠ ⊥`
  by_cases hA : A = ⊥
  · -- Case 2 (`A = ⊥`): lift `ψ_d : U.obj (X_1 ⊗ X_1) ⟶ U.obj X_1` with image inside `J_sub X_1`
    have htf_X1X1 : ∀ (n : ℕ) (t : U.obj (X_of 1 ⊗ X_of 1)), n ≠ 0 → n • t = 0 → t = 0 := by
      intro n t hn ht
      let δ1 : U.obj (X_of 1 ⊗ X_of 1) ⟶ U.obj (X_of 1) ⊗ U.obj (X_of 1) :=
        Functor.OplaxMonoidal.δ U (X_of 1) (X_of 1)
      let s : TensorProduct ℤ (U.obj (X_of 1)) (U.obj (X_of 1)) := δ1.hom.toAddMonoidHom t
      have hs0 : n • s = 0 := by
        change n • δ1.hom.toAddMonoidHom t = 0
        rw [← map_nsmul, ht, map_zero]
      let pr1 : U.obj (X_of 1) →ₗ[ℤ] ℤ :=
        { toFun := fun x => (e_of 1 x).fst
          map_add' := fun x y => by rw [map_add, dualInt_add_fst]
          map_smul' := fun r x => by
            rw [modCat_int_smul_eq_zsmul, map_zsmul, dualInt_zsmul_fst, smul_eq_mul]; rfl }
      let pr2 : U.obj (X_of 1) →ₗ[ℤ] ℤ :=
        { toFun := fun x => (e_of 1 x).snd
          map_add' := fun x y => by rw [map_add, dualInt_add_snd]
          map_smul' := fun r x => by
            rw [modCat_int_smul_eq_zsmul, map_zsmul, dualInt_zsmul_snd, smul_eq_mul]; rfl }
      let b1 : U.obj (X_of 1) := (e_of 1).symm ⟨1, 0⟩
      let b2 : U.obj (X_of 1) := (e_of 1).symm ⟨0, 1⟩
      let bil (p q : U.obj (X_of 1) →ₗ[ℤ] ℤ) :
          TensorProduct ℤ (U.obj (X_of 1)) (U.obj (X_of 1)) →+ ℤ :=
        (TensorProduct.lift (LinearMap.mk₂ ℤ (fun x y => p x * q y)
          (fun _ _ _ => by rw [map_add, add_mul])
          (fun _ _ _ => by rw [LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring)
          (fun _ _ _ => by rw [map_add, mul_add])
          (fun _ _ _ => by rw [LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring))).toAddMonoidHom
      have hs_recon : ∀ u : TensorProduct ℤ (U.obj (X_of 1)) (U.obj (X_of 1)),
          u = bil pr1 pr1 u • (b1 ⊗ₜ[ℤ] b1) + bil pr1 pr2 u • (b1 ⊗ₜ[ℤ] b2) +
              bil pr2 pr1 u • (b2 ⊗ₜ[ℤ] b1) + bil pr2 pr2 u • (b2 ⊗ₜ[ℤ] b2) := by
        intro u
        refine TensorProduct.induction_on u (by simp) (fun x y => ?_)
          (fun u1 u2 h1 h2 => by
            simp only [map_add, add_zsmul]
            conv_lhs => rw [h1, h2]
            abel)
        have hx : x = (e_of 1 x).fst • b1 + (e_of 1 x).snd • b2 := by
          apply (e_of 1).injective
          rw [map_add, map_zsmul, map_zsmul, (e_of 1).apply_symm_apply, (e_of 1).apply_symm_apply]
          exact dualInt_ext (by rw [dualInt_add_fst, dualInt_zsmul_fst, dualInt_zsmul_fst]; ring)
            (by rw [dualInt_add_snd, dualInt_zsmul_snd, dualInt_zsmul_snd]; ring)
        have hy : y = (e_of 1 y).fst • b1 + (e_of 1 y).snd • b2 := by
          apply (e_of 1).injective
          rw [map_add, map_zsmul, map_zsmul, (e_of 1).apply_symm_apply, (e_of 1).apply_symm_apply]
          exact dualInt_ext (by rw [dualInt_add_fst, dualInt_zsmul_fst, dualInt_zsmul_fst]; ring)
            (by rw [dualInt_add_snd, dualInt_zsmul_snd, dualInt_zsmul_snd]; ring)
        have hsmul_t : ∀ (r : ℤ) (v w : U.obj (X_of 1)),
            r • (v ⊗ₜ[ℤ] w) = (r • v) ⊗ₜ[ℤ] w := by
          intro r v w
          induction r using Int.induction_on with
          | zero => simp [TensorProduct.zero_tmul]
          | succ m ih =>
            rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, TensorProduct.add_tmul, ih]
          | pred m ih =>
            rw [sub_zsmul, one_zsmul, sub_zsmul, one_zsmul,
              TensorProduct.add_tmul, TensorProduct.neg_tmul, ih]
        have hsmul_t2 : ∀ (r : ℤ) (v w : U.obj (X_of 1)),
            r • (v ⊗ₜ[ℤ] w) = v ⊗ₜ[ℤ] (r • w) := by
          intro r v w
          induction r using Int.induction_on with
          | zero => simp [TensorProduct.tmul_zero]
          | succ m ih =>
            rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, TensorProduct.tmul_add, ih]
          | pred m ih =>
            rw [sub_zsmul, one_zsmul, sub_zsmul, one_zsmul,
              TensorProduct.tmul_add, TensorProduct.tmul_neg, ih]
        have hsmul_bb : ∀ (r1 r2 : ℤ) (v w : U.obj (X_of 1)),
            (r1 • v) ⊗ₜ[ℤ] (r2 • w) = (r1 * r2) • (v ⊗ₜ[ℤ] w) := by
          intro r1 r2 v w
          rw [← hsmul_t, ← hsmul_t2, smul_smul]
        conv_lhs => rw [hx, hy]
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add,
          hsmul_bb, hsmul_bb, hsmul_bb, hsmul_bb]
        change ((e_of 1 x).fst * (e_of 1 y).fst) • (b1 ⊗ₜ[ℤ] b1) +
            ((e_of 1 x).fst * (e_of 1 y).snd) • (b1 ⊗ₜ[ℤ] b2) +
            (((e_of 1 x).snd * (e_of 1 y).fst) • (b2 ⊗ₜ[ℤ] b1) +
              ((e_of 1 x).snd * (e_of 1 y).snd) • (b2 ⊗ₜ[ℤ] b2)) =
          ((e_of 1 x).fst * (e_of 1 y).fst) • (b1 ⊗ₜ[ℤ] b1) +
            ((e_of 1 x).fst * (e_of 1 y).snd) • (b1 ⊗ₜ[ℤ] b2) +
            ((e_of 1 x).snd * (e_of 1 y).fst) • (b2 ⊗ₜ[ℤ] b1) +
            ((e_of 1 x).snd * (e_of 1 y).snd) • (b2 ⊗ₜ[ℤ] b2)
        abel
      have hbil0 : ∀ p q, bil p q s = 0 := by
        intro p q
        have h1 := congrArg (bil p q) hs0
        rw [map_nsmul, map_zero, nsmul_eq_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hn)
      have hs_eq0 : s = 0 := by
        rw [hs_recon s, hbil0, hbil0, hbil0, hbil0]; simp
      have hμδ := congrArg (fun m : U.obj (X_of 1 ⊗ X_of 1) ⟶ U.obj (X_of 1 ⊗ X_of 1) =>
        ConcreteCategory.hom m t) (Functor.Monoidal.δ_μ U (X_of 1) (X_of 1))
      rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hμδ
      rw [← hμδ, show ConcreteCategory.hom δ1 t = s from rfl, hs_eq0, map_zero]
    let B_d :=
      LinearMap.mk₂ ℤ (fun x y : U.obj (X_of 1) =>
          (e_of 1).symm ⟨0, (d : ℤ) * (e_of 1 x).snd * (e_of 1 y).snd⟩)
        (fun x1 x2 y => by
          apply (e_of 1).injective
          rw [map_add (e_of 1), map_add (e_of 1), (e_of 1).apply_symm_apply,
            (e_of 1).apply_symm_apply, (e_of 1).apply_symm_apply, dualInt_add_snd]
          exact dualInt_ext (by rw [dualInt_add_fst, add_zero])
            (by rw [dualInt_add_snd]; ring))
        (fun r x y => by
          apply (e_of 1).injective
          rw [modCat_int_smul_eq_zsmul, modCat_int_smul_eq_zsmul, map_zsmul, map_zsmul,
            (e_of 1).apply_symm_apply, (e_of 1).apply_symm_apply, dualInt_zsmul_snd]
          exact dualInt_ext (by rw [dualInt_zsmul_fst, mul_zero])
            (by rw [dualInt_zsmul_snd]; ring))
        (fun x y1 y2 => by
          apply (e_of 1).injective
          rw [map_add (e_of 1), map_add (e_of 1), (e_of 1).apply_symm_apply,
            (e_of 1).apply_symm_apply, (e_of 1).apply_symm_apply, dualInt_add_snd]
          exact dualInt_ext (by rw [dualInt_add_fst, add_zero])
            (by rw [dualInt_add_snd]; ring))
        (fun r x y => by
          apply (e_of 1).injective
          rw [modCat_int_smul_eq_zsmul, modCat_int_smul_eq_zsmul, map_zsmul, map_zsmul,
            (e_of 1).apply_symm_apply, (e_of 1).apply_symm_apply, dualInt_zsmul_snd]
          exact dualInt_ext (by rw [dualInt_zsmul_fst, mul_zero])
            (by rw [dualInt_zsmul_snd]; ring))
    let M11 : ModuleCat.{0} ℤ := U.obj (X_of 1) ⊗ U.obj (X_of 1)
    let ψ_d : U.obj (X_of 1 ⊗ X_of 1) ⟶ U.obj (X_of 1) :=
      Functor.OplaxMonoidal.δ U (X_of 1) (X_of 1) ≫
        @ModuleCat.ofHom ℤ _ M11 (U.obj (X_of 1)) M11.isAddCommGroup M11.isModule
          (U.obj (X_of 1)).isAddCommGroup (U.obj (X_of 1)).isModule (TensorProduct.lift B_d)
    have hψ_d_J : ∀ t : U.obj (X_of 1 ⊗ X_of 1),
        t ∈ J_sub (X_of 1 ⊗ X_of 1) → ConcreteCategory.hom ψ_d t ∈ J_sub (X_of 1) := by
      intro t _
      dsimp only [ψ_d]
      rw [ConcreteCategory.comp_apply]
      change (TensorProduct.lift B_d)
        (ConcreteCategory.hom (Functor.OplaxMonoidal.δ U (X_of 1) (X_of 1)) t) ∈ J_sub (X_of 1)
      refine TensorProduct.induction_on
        (ConcreteCategory.hom (Functor.OplaxMonoidal.δ U (X_of 1) (X_of 1)) t)
        (by rw [map_zero]; exact (J_sub (X_of 1)).zero_mem)
        (fun x y => ?_)
        (fun u v hu hv => by rw [map_add]; exact (J_sub (X_of 1)).add_mem hu hv)
      rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, hJ_X 1, (e_of 1).apply_symm_apply]
      refine ⟨A.zero_mem, (hd_iff _).mpr ⟨(e_of 1 x).snd * (e_of 1 y).snd, by ring⟩⟩
    obtain ⟨Δ1, hΔ1_map⟩ := hlift_tf htf_X1X1 (htf_X 1) ψ_d hψ_d_J
    have hΔ1 : ∀ x y : U.obj (X_of 1),
        e_of 1 (ConcreteCategory.hom
          (Functor.LaxMonoidal.μ U (X_of 1) (X_of 1) ≫ U.map Δ1) (x ⊗ₜ[ℤ] y)) =
          ⟨0, (d : ℤ) * (e_of 1 x).snd * (e_of 1 y).snd⟩ := by
      intro x y
      rw [hΔ1_map]
      dsimp only [ψ_d]
      rw [← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]
      change e_of 1 ((TensorProduct.lift B_d) (x ⊗ₜ[ℤ] y)) = _
      rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, (e_of 1).apply_symm_apply]
    obtain ⟨α⟩ := hcompare 1 (d : ℤ) (by exact_mod_cast hd_pos.ne') Δ1 hΔ1
    have hmem : (e_of 1).symm ⟨0, (d : ℤ)⟩ ∈ J_sub (X_of 1) := by
      rw [hJ_X 1, (e_of 1).apply_symm_apply]
      exact ⟨A.zero_mem, (hd_iff d).mpr dvd_rfl⟩
    have himg : ConcreteCategory.hom (U.map α.hom) ((e_of 1).symm ⟨0, (d : ℤ)⟩) ∈
        J_sub (𝟙_ C ⊞ 𝟙_ C) := hJ_map α.hom _ hmem
    obtain ⟨hf1, hf2⟩ := (hbip_J _).mp himg
    rw [hA, AddSubgroup.mem_bot] at hf1 hf2
    have hzero_img : ConcreteCategory.hom (U.map α.hom) ((e_of 1).symm ⟨0, (d : ℤ)⟩) = 0 := by
      rw [hbip_decomp (ConcreteCategory.hom (U.map α.hom) ((e_of 1).symm ⟨0, (d : ℤ)⟩)),
        hf1, hf2, map_zero, map_zero, add_zero]
    have hzero_pre : (e_of 1).symm ⟨0, (d : ℤ)⟩ = 0 := by
      have hinv := congrArg (fun m : U.obj (X_of 1) ⟶ U.obj (X_of 1) =>
        ConcreteCategory.hom m ((e_of 1).symm ⟨0, (d : ℤ)⟩))
        (by rw [← U.map_comp, α.hom_inv_id, U.map_id] :
          U.map α.hom ≫ U.map α.inv = 𝟙 (U.obj (X_of 1)))
      rw [ConcreteCategory.comp_apply, hzero_img, map_zero] at hinv
      exact hinv.symm
    have hd0 : (d : ℤ) = 0 := by
      have := congrArg (fun x => (e_of 1 x).snd) hzero_pre
      rw [(e_of 1).apply_symm_apply, map_zero, dualInt_zero_snd] at this
      exact this
    omega
  · -- Case 1 (`A ≠ ⊥`): lift `v : X_0 ⟶ 𝟙_ C` (`(a, b) ↦ b`), set `Δ_0 = (v ⊗ₘ q_0) ≫ λ_{X_0}`
    obtain ⟨mA, hmA_pos, hmA_iff⟩ := intSubgroup_of_ne_bot A hA
    obtain ⟨π0, hπ0⟩ := hpi_ex 0
    let q0 : X_of 0 ⟶ X_of 0 := 𝟙 (X_of 0) - π0 ≫ (M_of 0).mon.one
    have hq0_apply : ∀ y : U.obj (X_of 0), e_of 0 (ConcreteCategory.hom (U.map q0) y) =
        ⟨0, (e_of 0 y).snd⟩ := by
      intro y
      dsimp only [q0]
      rw [U.map_sub, U.map_id, U.map_comp]
      change e_of 0 (y - ConcreteCategory.hom (U.map (M_of 0).mon.one)
          (ConcreteCategory.hom (U.map π0) y)) = _
      rw [hπ0 y, map_sub]
      have h2 := he_one 0 (e_of 0 y).fst
      change e_of 0 (ConcreteCategory.hom (U.map (M_of 0).mon.one)
        (ε.hom.toAddMonoidHom (e_of 0 y).fst)) = ⟨(e_of 0 y).fst, 0⟩ at h2
      rw [h2]
      exact dualInt_ext (by rw [dualInt_sub_fst]; ring) (by rw [dualInt_sub_snd]; ring)
    let v_mod : U.obj (X_of 0) ⟶ U.obj (𝟙_ C) :=
      ModuleCat.ofHom
        { toFun := fun x => ε.hom.toAddMonoidHom (e_of 0 x).snd
          map_add' := fun x y => by rw [map_add, dualInt_add_snd, map_add]
          map_smul' := fun r x => by
            rw [modCat_int_smul_eq_zsmul, modCat_int_smul_eq_zsmul, map_zsmul,
              dualInt_zsmul_snd, ← map_zsmul ε.hom.toAddMonoidHom]
            congr 1 }
    have hv_J : ∀ x : U.obj (X_of 0), x ∈ J_sub (X_of 0) →
        ConcreteCategory.hom v_mod x ∈ J_sub (𝟙_ C) := by
      intro x hx
      obtain ⟨_, hb⟩ := (hJ_X 0 x).mp hx
      rw [hB0, AddSubgroup.mem_bot] at hb
      change ε.hom.toAddMonoidHom (e_of 0 x).snd ∈ J_sub (𝟙_ C)
      rw [hb, map_zero]; exact (J_sub (𝟙_ C)).zero_mem
    obtain ⟨v, hv⟩ := hlift_tf (htf_X 0) htf_unit v_mod hv_J
    let Δ0 : X_of 0 ⊗ X_of 0 ⟶ X_of 0 := (v ⊗ₘ q0) ≫ (λ_ (X_of 0)).hom
    have hΔ0 : ∀ x y : U.obj (X_of 0),
        e_of 0 (ConcreteCategory.hom
          (Functor.LaxMonoidal.μ U (X_of 0) (X_of 0) ≫ U.map Δ0) (x ⊗ₜ[ℤ] y)) =
          ⟨0, 1 * (e_of 0 x).snd * (e_of 0 y).snd⟩ := by
      intro x y
      dsimp only [Δ0]
      rw [U.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural, Category.assoc,
        ConcreteCategory.comp_apply]
      change e_of 0 (ConcreteCategory.hom
        (Functor.LaxMonoidal.μ U (𝟙_ C) (X_of 0) ≫ U.map (λ_ (X_of 0)).hom)
        (ConcreteCategory.hom (U.map v) x ⊗ₜ[ℤ] ConcreteCategory.hom (U.map q0) y)) = _
      rw [hv]
      change e_of 0 (ConcreteCategory.hom
        (Functor.LaxMonoidal.μ U (𝟙_ C) (X_of 0) ≫ U.map (λ_ (X_of 0)).hom)
        (ConcreteCategory.hom ε (e_of 0 x).snd ⊗ₜ[ℤ] ConcreteCategory.hom (U.map q0) y)) = _
      rw [mu_leftUnitor_apply U (X_of 0), map_zsmul, hq0_apply]
      exact dualInt_ext (by rw [dualInt_zsmul_fst, mul_zero])
        (by rw [dualInt_zsmul_snd]; ring)
    obtain ⟨α⟩ := hcompare 0 1 one_ne_zero Δ0 hΔ0
    have hJ0_iff : ∀ x : U.obj (X_of 0),
        x ∈ J_sub (X_of 0) ↔ ((mA : ℤ) ∣ (e_of 0 x).fst ∧ (e_of 0 x).snd = 0) := by
      intro x
      rw [hJ_X 0, hmA_iff, hB0, AddSubgroup.mem_bot]
    have hJb_iff : ∀ z : U.obj (𝟙_ C ⊞ 𝟙_ C),
        z ∈ J_sub (𝟙_ C ⊞ 𝟙_ C) ↔ ((mA : ℤ) ∣ bipF1 z ∧ (mA : ℤ) ∣ bipF2 z) := by
      intro z
      rw [hbip_J, hmA_iff, hmA_iff]
    have hbip_11 : ∀ a : ℤ, bipF1 (bipI1 a) = a := fun a => hsq_p1_i1 (𝟙_ C) a
    have hbip_12 : ∀ a : ℤ, bipF1 (bipI2 a) = 0 := by
      intro a
      change ConcreteCategory.hom ((ε ≫ U.map biprod.inr) ≫ (U.map biprod.fst ≫ η)) a = 0
      rw [Category.assoc, ← Category.assoc (U.map biprod.inr), ← U.map_comp,
        biprod.inr_fst, U.map_zero, Limits.zero_comp, Limits.comp_zero]; rfl
    have hbip_21 : ∀ a : ℤ, bipF2 (bipI1 a) = 0 := by
      intro a
      change ConcreteCategory.hom ((ε ≫ U.map biprod.inl) ≫ (U.map biprod.snd ≫ η)) a = 0
      rw [Category.assoc, ← Category.assoc (U.map biprod.inl), ← U.map_comp,
        biprod.inl_snd, U.map_zero, Limits.zero_comp, Limits.comp_zero]; rfl
    have hbip_22 : ∀ a : ℤ, bipF2 (bipI2 a) = a := by
      intro a
      change ConcreteCategory.hom ((ε ≫ U.map biprod.inr) ≫ (U.map biprod.snd ≫ η)) a = a
      rw [Category.assoc, ← Category.assoc (U.map biprod.inr), ← U.map_comp,
        biprod.inr_snd, U.map_id, Category.id_comp, hεη]; rfl
    have hz_mem : ∀ r : ℤ × ℤ,
        bipI1 ((mA : ℤ) * r.1) + bipI2 ((mA : ℤ) * r.2) ∈ J_sub (𝟙_ C ⊞ 𝟙_ C) := by
      intro r
      rw [hJb_iff, map_add, map_add, hbip_11, hbip_12, hbip_21, hbip_22, add_zero, zero_add]
      exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
    have hmA_ne : (mA : ℤ) ≠ 0 := by exact_mod_cast hmA_pos.ne'
    let e_α : ℤ × ℤ ≃+ ℤ :=
      { toFun := fun p =>
          (e_of 0 (ConcreteCategory.hom (U.map α.inv)
            (bipI1 ((mA : ℤ) * p.1) + bipI2 ((mA : ℤ) * p.2)))).fst / (mA : ℤ)
        invFun := fun k =>
          (bipF1 (ConcreteCategory.hom (U.map α.hom) ((e_of 0).symm ⟨(mA : ℤ) * k, 0⟩)) / (mA : ℤ),
           bipF2 (ConcreteCategory.hom (U.map α.hom) ((e_of 0).symm ⟨(mA : ℤ) * k, 0⟩)) / (mA : ℤ))
        left_inv := fun p => by
          let x0 := ConcreteCategory.hom (U.map α.inv)
            (bipI1 ((mA : ℤ) * p.1) + bipI2 ((mA : ℤ) * p.2))
          obtain ⟨hdvd0, hsnd0⟩ := (hJ0_iff x0).mp (hJ_map α.inv _ (hz_mem p))
          have hx0_eq : (e_of 0).symm ⟨(mA : ℤ) * ((e_of 0 x0).fst / (mA : ℤ)), 0⟩ = x0 := by
            apply (e_of 0).injective
            rw [(e_of 0).apply_symm_apply]
            exact dualInt_ext (Int.mul_ediv_cancel' hdvd0) hsnd0.symm
          have hround : ConcreteCategory.hom (U.map α.hom) x0 =
              bipI1 ((mA : ℤ) * p.1) + bipI2 ((mA : ℤ) * p.2) := by
            change ConcreteCategory.hom (U.map α.inv ≫ U.map α.hom) _ = _
            rw [← U.map_comp, α.inv_hom_id, U.map_id]; rfl
          dsimp only
          rw [hx0_eq, hround, map_add, map_add, hbip_11, hbip_12, hbip_21, hbip_22,
            add_zero, zero_add, Int.mul_ediv_cancel_left _ hmA_ne,
            Int.mul_ediv_cancel_left _ hmA_ne]
        right_inv := fun k => by
          have hx_mem : (e_of 0).symm ⟨(mA : ℤ) * k, 0⟩ ∈ J_sub (X_of 0) := by
            rw [hJ0_iff, (e_of 0).apply_symm_apply]
            exact ⟨dvd_mul_right _ _, rfl⟩
          let z0 := ConcreteCategory.hom (U.map α.hom) ((e_of 0).symm ⟨(mA : ℤ) * k, 0⟩)
          obtain ⟨hd1, hd2⟩ := (hJb_iff z0).mp (hJ_map α.hom _ hx_mem)
          have hz0_eq : bipI1 ((mA : ℤ) * (bipF1 z0 / (mA : ℤ))) +
              bipI2 ((mA : ℤ) * (bipF2 z0 / (mA : ℤ))) = z0 := by
            rw [Int.mul_ediv_cancel' hd1, Int.mul_ediv_cancel' hd2, ← hbip_decomp z0]
          have hround : ConcreteCategory.hom (U.map α.inv) z0 =
              (e_of 0).symm ⟨(mA : ℤ) * k, 0⟩ := by
            change ConcreteCategory.hom (U.map α.hom ≫ U.map α.inv) _ = _
            rw [← U.map_comp, α.hom_inv_id, U.map_id]; rfl
          dsimp only
          rw [hz0_eq, hround, (e_of 0).apply_symm_apply, Int.mul_ediv_cancel_left _ hmA_ne]
        map_add' := fun p q => by
          have hp_dvd : (mA : ℤ) ∣
              (e_of 0 (ConcreteCategory.hom (U.map α.inv)
                (bipI1 ((mA : ℤ) * p.1) + bipI2 ((mA : ℤ) * p.2)))).fst :=
            ((hJ0_iff _).mp (hJ_map α.inv _ (hz_mem p))).1
          have hsum : bipI1 ((mA : ℤ) * (p + q).1) + bipI2 ((mA : ℤ) * (p + q).2) =
              (bipI1 ((mA : ℤ) * p.1) + bipI2 ((mA : ℤ) * p.2)) +
              (bipI1 ((mA : ℤ) * q.1) + bipI2 ((mA : ℤ) * q.2)) := by
            simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]; abel
          rw [hsum, map_add, map_add, dualInt_add_fst, Int.add_ediv_of_dvd_left hp_dvd] }
    exact no_addEquiv_int_prod_int e_α

private lemma pdRing_not_realizable_mon :
    ¬ RealizableAsMonOverAb.{u, v} PDRing
        (pdRingForget ⋙ forget₂ CommRingCat.{0} RingCat.{0}) := by
  rintro ⟨C, _, _, _, _, _, U, _, _, E, ⟨hiso⟩⟩
  let ctx : PDMonCtx C U :=
    { IsValid := fun _ => True
      valid_sqZero := fun _ => trivial
      valid_unit := trivial
      valid_quad := fun _ _ => trivial
      valid_of_comm := fun _ _ _ _ => trivial
      F := fun M _ => E.functor.obj M
      F_iso := fun M _ => hiso.iso M
      liftHom := fun {M N} _ _ φ =>
        ⟨E.functor.preimage φ, fun x => by
          have h1 := hiso.naturality (E.functor.preimage φ) x
          rw [E.functor.map_preimage] at h1
          exact h1⟩
      mapHom := fun {M N} _ _ f => ⟨E.functor.map f, fun x => hiso.naturality f x⟩
      liftObj := fun Q => ⟨E.inverse.obj Q, trivial, ⟨E.counitIso.app Q⟩⟩
      faithful_F := fun {M N} _ _ {f g} hfg => by
        apply E.functor.map_injective
        apply pdRingHom_ext
        ext r
        have h1 := hiso.naturality f ((hiso.iso M).toAddEquiv.symm r)
        have h2 := hiso.naturality g ((hiso.iso M).toAddEquiv.symm r)
        have hsymm : (hiso.iso M).toAddEquiv ((hiso.iso M).toAddEquiv.symm r) = r :=
          (hiso.iso M).toAddEquiv.apply_symm_apply r
        rw [hsymm] at h1 h2
        exact (h1.symm.trans (congrArg (hiso.iso N).toAddEquiv (hfg _))).trans h2
      iso_reflect := fun {M N} _ _ ⟨α⟩ =>
        let β : M ≅ N := E.functor.preimageIso α
        ⟨{ hom := β.hom.hom
           inv := β.inv.hom
           hom_inv_id := congrArg Mon.Hom.hom β.hom_inv_id
           inv_hom_id := congrArg Mon.Hom.hom β.inv_hom_id }⟩ }
  exact pdRing_no_go U ctx

private lemma pdRing_not_realizable_commMon :
    ¬ RealizableAsCommMonOverAb.{u, v} PDRing pdRingForget := by
  rintro ⟨C, _, _, _, _, _, _, U, _, _, E, ⟨hiso⟩⟩
  let toCM (M : Mon C) (hM : @IsCommMonObj C _ _ _ M.X M.mon) : CommMon C :=
    letI : MonObj M.X := M.mon
    letI : IsCommMonObj M.X := hM
    CommMon.mk M.X
  let ctx : PDMonCtx C U :=
    { IsValid := fun M => @IsCommMonObj C _ _ _ M.X M.mon
      valid_sqZero := fun X => (sqZeroCommMon X).comm
      valid_unit := (unitCommMon C).comm
      valid_quad := fun c0 c1 => (quadCommMon C c0 c1).comm
      valid_of_comm := fun X m hcomm hfaith =>
        ⟨by
          apply hfaith
          have hmu_eq : Functor.LaxMonoidal.μ U X X ≫ U.map ((β_ X X).hom ≫ m.mul) =
              Functor.LaxMonoidal.μ U X X ≫ U.map m.mul := by
            rw [U.map_comp, ← Category.assoc, Functor.Braided.braided (F := U) X X, Category.assoc]
            refine modCat_tprod_ext (fun x y => ?_)
            rw [ConcreteCategory.comp_apply]
            change ConcreteCategory.hom
              (Functor.LaxMonoidal.μ U X X ≫ U.map m.mul) (y ⊗ₜ[ℤ] x) =
              ConcreteCategory.hom
              (Functor.LaxMonoidal.μ U X X ≫ U.map m.mul) (x ⊗ₜ[ℤ] y)
            exact (hcomm x y).symm
          have := congrArg (Functor.OplaxMonoidal.δ U X X ≫ ·) hmu_eq
          simpa [← Category.assoc, Functor.Monoidal.δ_μ] using this⟩
      F := fun M hM => E.functor.obj (toCM M hM)
      F_iso := fun M hM => hiso.iso (toCM M hM)
      liftHom := fun {M N} hM hN φ =>
        ⟨(E.functor.preimage φ).hom, fun x => by
          have h1 := hiso.naturality (E.functor.preimage φ) x
          rw [E.functor.map_preimage] at h1
          exact h1⟩
      mapHom := fun {M N} hM hN f =>
        let fC : toCM M hM ⟶ toCM N hN := CommMon.homMk f
        ⟨E.functor.map fC, fun x => hiso.naturality fC x⟩
      liftObj := fun Q =>
        ⟨(E.inverse.obj Q).toMon, (E.inverse.obj Q).comm, ⟨E.counitIso.app Q⟩⟩
      faithful_F := fun {M N} hM hN {f g} hfg => by
        let fC : toCM M hM ⟶ toCM N hN := CommMon.homMk f
        let gC : toCM M hM ⟶ toCM N hN := CommMon.homMk g
        have hEq : fC = gC := by
          apply E.functor.map_injective
          apply pdRingHom_ext
          ext r
          have h1 := hiso.naturality fC ((hiso.iso (toCM M hM)).toAddEquiv.symm r)
          have h2 := hiso.naturality gC ((hiso.iso (toCM M hM)).toAddEquiv.symm r)
          have hsymm : (hiso.iso (toCM M hM)).toAddEquiv
              ((hiso.iso (toCM M hM)).toAddEquiv.symm r) = r :=
            (hiso.iso (toCM M hM)).toAddEquiv.apply_symm_apply r
          rw [hsymm] at h1 h2
          exact (h1.symm.trans (congrArg (hiso.iso (toCM N hN)).toAddEquiv (hfg _))).trans h2
        exact congrArg (fun k : toCM M hM ⟶ toCM N hN => k.hom) hEq
      iso_reflect := fun {M N} hM hN ⟨α⟩ =>
        let β : toCM M hM ≅ toCM N hN := E.functor.preimageIso α
        ⟨{ hom := β.hom.hom.hom
           inv := β.inv.hom.hom
           hom_inv_id := congrArg (fun k : toCM M hM ⟶ toCM M hM => k.hom.hom) β.hom_inv_id
           inv_hom_id := congrArg (fun k : toCM N hN ⟶ toCM N hN => k.hom.hom) β.inv_hom_id }⟩ }
  exact pdRing_no_go U ctx

/-! ### Main Theorem -/

theorem main_proof :
    (RealizableAsCommMonOverAb.{1, 0} PsiRing psiRingForget ∧
      RealizableAsMonOverAb.{1, 0} AssocPsiRing assocPsiRingForget) ∧
    (∀ (p : ℕ), p.Prime →
      ¬ RealizableAsCommMonOverAb.{u, v} (DeltaRing p) (deltaRingForget p) ∧
      ¬ RealizableAsMonOverAb.{u, v} (DeltaRing p)
          (deltaRingForget p ⋙ forget₂ CommRingCat.{0} RingCat.{0})) ∧
    (¬ RealizableAsCommMonOverAb.{u, v} LambdaRing lambdaRingForget ∧
      ¬ RealizableAsMonOverAb.{u, v} LambdaRing
          (lambdaRingForget ⋙ forget₂ CommRingCat.{0} RingCat.{0})) ∧
    (¬ RealizableAsCommMonOverAb.{u, v} PDRing pdRingForget ∧
      ¬ RealizableAsMonOverAb.{u, v} PDRing
          (pdRingForget ⋙ forget₂ CommRingCat.{0} RingCat.{0})) ∧
    (∀ (D : Type u) [Category.{v} D] [HasInitial D] [HasBinaryCoproducts D],
      ∃ (m : MonoidalCategory D) (_ : @SymmetricCategory D _ m),
        (@MonoidalCategoryStruct.tensorUnit D _ m.toMonoidalCategoryStruct = ⊥_ D) ∧
        (∀ X Y : D,
          @MonoidalCategoryStruct.tensorObj D _ m.toMonoidalCategoryStruct X Y = (X ⨿ Y)) ∧
        (@Mon.forget D _ m).IsEquivalence ∧
        (@CommMon.forget₂Mon D _ m _ ⋙ @Mon.forget D _ m).IsEquivalence) :=
  ⟨⟨psiRing_realizable, assocPsiRing_realizable⟩,
   fun _ hp => ⟨deltaRing_not_realizable_commMon hp, deltaRing_not_realizable_mon hp⟩,
   ⟨lambdaRing_not_realizable_commMon, lambdaRing_not_realizable_mon⟩,
   ⟨pdRing_not_realizable_commMon, pdRing_not_realizable_mon⟩,
   fun D _ _ _ => cocartesian_collapse D⟩

end Mo402815Proof

theorem OMA.solution : type_of% @OMA.S_mo_402815.main :=
  Mo402815Proof.main_proof
