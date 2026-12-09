import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.RingQuot
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Perfect modules for the Beilinson algebra

Source: https://mathoverflow.net/questions/373814

For `n ≥ 2` and a field `k`, let `A = A_n` be the Beilinson algebra over `k`: the bound-quiver
`k`-algebra on `n` vertices with `n` parallel arrows `x_a^{(i)} : i → i + 1` between consecutive
vertices modulo the commutativity relations `x_a^{(i+1)} x_b^{(i)} = x_b^{(i+1)} x_a^{(i)}` (for
`n = 2`, the Kronecker quiver algebra). All simple `A`-modules `S_1, …, S_n` are perfect, i.e.
`grade(S_i) = pdim(S_i)`. Setting `U_M := Ext_A^g(M, A)` for a perfect module `M` of grade `g`,
and `W_A := ⨁_{i=1}^n U_{S_i}`, is `W_A` a tilting module for all `n ≥ 2`, and is the tilted
algebra `B := End_A(W_A)` isomorphic as a `k`-algebra to the Koszul dual of `A`?
-/

namespace OMA.S_mo_373814

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped DirectSum

universe u

/-- Generators of the Beilinson bound quiver: `n` vertex idempotents `e_i` (`Sum.inl i`) and, for
each `i` with `i + 1 < n`, `n` parallel arrows `x_a^{(i)} : i → i + 1` (`Sum.inr (⟨i, hi⟩, a)`). -/
abbrev BeilinsonGen (n : ℕ) : Type :=
  Fin n ⊕ ({ i : Fin n // i.1 + 1 < n } × Fin n)

/-- Vertex idempotent generator `e_i` in the free `k`-algebra on `BeilinsonGen n`. -/
noncomputable def freeIdem (k : Type u) [Field k] {n : ℕ} (i : Fin n) :
    FreeAlgebra k (BeilinsonGen n) :=
  FreeAlgebra.ι k (Sum.inl i)

/-- Arrow generator `x_a^{(i)} : i → i + 1` in the free `k`-algebra on `BeilinsonGen n`. -/
noncomputable def freeArrow (k : Type u) [Field k] {n : ℕ}
    (i : { i : Fin n // i.1 + 1 < n }) (a : Fin n) :
    FreeAlgebra k (BeilinsonGen n) :=
  FreeAlgebra.ι k (Sum.inr (i, a))

/-- Bound-quiver defining relations of the Beilinson algebra `A_n`: a complete family of pairwise
orthogonal vertex idempotents `e_0, …, e_{n-1}`, source/target incidence for the arrows
`x_a^{(i)} : i → i + 1`, and the commutativity relations
`x_a^{(i+1)} x_b^{(i)} = x_b^{(i+1)} x_a^{(i)}`. -/
inductive BeilinsonRel (k : Type u) [Field k] (n : ℕ) :
    FreeAlgebra k (BeilinsonGen n) → FreeAlgebra k (BeilinsonGen n) → Prop
  | idem (i : Fin n) :
      BeilinsonRel k n (freeIdem k i * freeIdem k i) (freeIdem k i)
  | orth (i j : Fin n) (h : i ≠ j) :
      BeilinsonRel k n (freeIdem k i * freeIdem k j) 0
  | complete :
      BeilinsonRel k n (∑ i : Fin n, freeIdem k i) 1
  | arrow_src (i : { i : Fin n // i.1 + 1 < n }) (a : Fin n) :
      BeilinsonRel k n (freeArrow k i a * freeIdem k i.1) (freeArrow k i a)
  | arrow_tgt (i : { i : Fin n // i.1 + 1 < n }) (a : Fin n) :
      BeilinsonRel k n (freeIdem k ⟨i.1.1 + 1, i.2⟩ * freeArrow k i a) (freeArrow k i a)
  | comm (i : Fin n) (hi : i.1 + 2 < n) (a b : Fin n) :
      BeilinsonRel k n
        (freeArrow k ⟨⟨i.1 + 1, Nat.lt_of_succ_lt hi⟩, hi⟩ a *
          freeArrow k ⟨i, Nat.lt_of_succ_lt hi⟩ b)
        (freeArrow k ⟨⟨i.1 + 1, Nat.lt_of_succ_lt hi⟩, hi⟩ b *
          freeArrow k ⟨i, Nat.lt_of_succ_lt hi⟩ a)

/-- The Beilinson algebra `A_n` over a field `k`. -/
abbrev BeilinsonAlgebra (k : Type u) [Field k] (n : ℕ) : Type u :=
  RingQuot (BeilinsonRel k n)

/-- Augmentation `A_n →ₐ[k] k` at vertex `i`, sending `e_i ↦ 1`, `e_j ↦ 0` (`j ≠ i`), and all
arrows to `0`. -/
noncomputable def vertexAug (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    BeilinsonAlgebra k n →ₐ[k] k :=
  let φ : FreeAlgebra k (BeilinsonGen n) →ₐ[k] k :=
    FreeAlgebra.lift k fun g =>
      match g with
      | Sum.inl j => if j = i then (1 : k) else 0
      | Sum.inr _ => 0
  RingQuot.liftAlgHom k
    ⟨φ, fun {_ _} h =>
      match h with
      | .idem j =>
          have hj : φ (freeIdem k j) = if j = i then (1 : k) else 0 :=
            FreeAlgebra.lift_ι_apply _ (Sum.inl j)
          (map_mul φ (freeIdem k j) (freeIdem k j)).trans
            ((congrArg₂ (· * ·) hj hj).trans
              ((if hji : j = i then
                  (congrArg₂ (· * ·) (if_pos hji) (if_pos hji)).trans
                    ((one_mul (1 : k)).trans (if_pos hji).symm)
                else
                  (congrArg₂ (· * ·) (if_neg hji) (if_neg hji)).trans
                    ((zero_mul (0 : k)).trans (if_neg hji).symm)).trans hj.symm))
      | .orth j₁ j₂ hne =>
          have h1 : φ (freeIdem k j₁) = if j₁ = i then (1 : k) else 0 :=
            FreeAlgebra.lift_ι_apply _ (Sum.inl j₁)
          have h2 : φ (freeIdem k j₂) = if j₂ = i then (1 : k) else 0 :=
            FreeAlgebra.lift_ι_apply _ (Sum.inl j₂)
          (map_mul φ (freeIdem k j₁) (freeIdem k j₂)).trans
            ((congrArg₂ (· * ·) h1 h2).trans
              ((if hj₁ : j₁ = i then
                  have hj₂ : j₂ ≠ i := fun hc => hne (hj₁.trans hc.symm)
                  (congrArg ((if j₁ = i then (1 : k) else 0) * ·) (if_neg hj₂)).trans
                    (mul_zero _)
                else
                  (congrArg (· * (if j₂ = i then (1 : k) else 0)) (if_neg hj₁)).trans
                    (zero_mul _)).trans (map_zero φ).symm))
      | .complete =>
          (map_sum φ (fun j : Fin n => freeIdem k j) Finset.univ).trans
            ((Finset.sum_congr rfl fun _ _ => FreeAlgebra.lift_ι_apply _ _).trans
              ((Fintype.sum_ite_eq' i fun _ : Fin n => (1 : k)).trans (map_one φ).symm))
      | .arrow_src idx a =>
          have h0 : φ (freeArrow k idx a) = 0 := FreeAlgebra.lift_ι_apply _ (Sum.inr (idx, a))
          (map_mul φ (freeArrow k idx a) (freeIdem k idx.1)).trans
            ((congrArg (· * φ (freeIdem k idx.1)) h0).trans ((zero_mul _).trans h0.symm))
      | .arrow_tgt idx a =>
          have h0 : φ (freeArrow k idx a) = 0 := FreeAlgebra.lift_ι_apply _ (Sum.inr (idx, a))
          (map_mul φ (freeIdem k ⟨idx.1.1 + 1, idx.2⟩) (freeArrow k idx a)).trans
            ((congrArg (φ (freeIdem k ⟨idx.1.1 + 1, idx.2⟩) * ·) h0).trans
              ((mul_zero _).trans h0.symm))
      | .comm idx hi a b =>
          let i₁ : { j : Fin n // j.1 + 1 < n } := ⟨⟨idx.1 + 1, Nat.lt_of_succ_lt hi⟩, hi⟩
          let i₀ : { j : Fin n // j.1 + 1 < n } := ⟨idx, Nat.lt_of_succ_lt hi⟩
          have hL : φ (freeArrow k i₁ a * freeArrow k i₀ b) = 0 :=
            (map_mul φ _ _).trans
              ((congrArg (· * φ (freeArrow k i₀ b)) (FreeAlgebra.lift_ι_apply _ _)).trans
                (zero_mul _))
          have hR : φ (freeArrow k i₁ b * freeArrow k i₀ a) = 0 :=
            (map_mul φ _ _).trans
              ((congrArg (· * φ (freeArrow k i₀ a)) (FreeAlgebra.lift_ι_apply _ _)).trans
                (zero_mul _))
          hL.trans hR.symm⟩

/-- Carrier of the simple left `A_n`-module `S_i` concentrated at vertex `i`. -/
structure SimpleCarrier (k : Type u) [Field k] (n : ℕ) (i : Fin n) : Type u where
  val : k

instance (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    AddCommGroup (SimpleCarrier k n i) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul m x := ⟨m • x.val⟩
  zsmul m x := ⟨m • x.val⟩
  add_assoc x y z := congrArg SimpleCarrier.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg SimpleCarrier.mk (zero_add x.val)
  add_zero x := congrArg SimpleCarrier.mk (add_zero x.val)
  neg_add_cancel x := congrArg SimpleCarrier.mk (neg_add_cancel x.val)
  add_comm x y := congrArg SimpleCarrier.mk (add_comm x.val y.val)
  sub_eq_add_neg x y := congrArg SimpleCarrier.mk (sub_eq_add_neg x.val y.val)
  nsmul_zero x := congrArg SimpleCarrier.mk (zero_nsmul x.val)
  nsmul_succ m x := congrArg SimpleCarrier.mk (succ_nsmul x.val m)
  zsmul_zero' x := congrArg SimpleCarrier.mk (zero_zsmul x.val)
  zsmul_succ' m x := congrArg SimpleCarrier.mk (SubNegMonoid.zsmul_succ' m x.val)
  zsmul_neg' m x := congrArg SimpleCarrier.mk (SubNegMonoid.zsmul_neg' m x.val)

noncomputable instance (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    Module (BeilinsonAlgebra k n) (SimpleCarrier k n i) where
  smul a x := ⟨vertexAug k n i a * x.val⟩
  one_smul x := congrArg SimpleCarrier.mk
    ((congrArg (· * x.val) (map_one (vertexAug k n i))).trans (one_mul x.val))
  mul_smul a b x := congrArg SimpleCarrier.mk
    ((congrArg (· * x.val) (map_mul (vertexAug k n i) a b)).trans
      (mul_assoc (vertexAug k n i a) (vertexAug k n i b) x.val))
  smul_zero a := congrArg SimpleCarrier.mk (mul_zero (vertexAug k n i a))
  smul_add a x y := congrArg SimpleCarrier.mk (mul_add (vertexAug k n i a) x.val y.val)
  add_smul a b x := congrArg SimpleCarrier.mk
    ((congrArg (· * x.val) (map_add (vertexAug k n i) a b)).trans
      (add_mul (vertexAug k n i a) (vertexAug k n i b) x.val))
  zero_smul x := congrArg SimpleCarrier.mk
    ((congrArg (· * x.val) (map_zero (vertexAug k n i))).trans (zero_mul x.val))

/-- The simple left `A_n`-module `S_i` at vertex `i : Fin n`. -/
noncomputable def simpleMod (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    ModuleCat.{u} (BeilinsonAlgebra k n) :=
  ModuleCat.of (BeilinsonAlgebra k n) (SimpleCarrier k n i)

/-- The direct sum `⨁_{i=1}^n S_i ≅ A_n / rad(A_n)` of all simple left `A_n`-modules. -/
noncomputable def semisimpleMod (k : Type u) [Field k] (n : ℕ) :
    ModuleCat.{u} (BeilinsonAlgebra k n) :=
  ModuleCat.of (BeilinsonAlgebra k n) (∀ i : Fin n, SimpleCarrier k n i)

/-- A module `M` over `R` has homological grade `g` if `Ext_R^q(M, R) = 0` for all `q < g` and
`Ext_R^g(M, R) ≠ 0`. -/
def HasGrade (R : Type u) [Ring R] (M : ModuleCat.{u} R) (g : ℕ) : Prop :=
  (∀ q : ℕ, q < g → Subsingleton (Ext.{u} M (ModuleCat.of R R) q)) ∧
    Nontrivial (Ext.{u} M (ModuleCat.of R R) g)

/-- A module `M` over `R` is perfect of grade `g` if `grade_R(M) = g = pdim_R(M)`. -/
def IsPerfectModule (R : Type u) [Ring R] (M : ModuleCat.{u} R) (g : ℕ) : Prop :=
  HasGrade R M g ∧ projectiveDimension M = ((g : ℕ∞) : WithBot ℕ∞)

/-- Right multiplication by `r : R` as a left `R`-module endomorphism of `R`. -/
def rightMulHom (R : Type u) [Ring R] (r : R) :
    ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom
    { toFun := fun x => x * r
      map_add' := fun x y => add_mul x y r
      map_smul' := fun s x => mul_assoc s x r }

/-- Carrier of the dual right `R`-module (left `Rᵐᵒᵖ`-module) `U_M := Ext_R^g(M, R)`. -/
structure ExtDualCarrier (R : Type u) [Ring R] (M : ModuleCat.{u} R) (g : ℕ) : Type u where
  val : Ext.{u} M (ModuleCat.of R R) g

noncomputable instance (R : Type u) [Ring R] (M : ModuleCat.{u} R) (g : ℕ) :
    AddCommGroup (ExtDualCarrier R M g) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul m x := ⟨m • x.val⟩
  zsmul m x := ⟨m • x.val⟩
  add_assoc x y z := congrArg ExtDualCarrier.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg ExtDualCarrier.mk (zero_add x.val)
  add_zero x := congrArg ExtDualCarrier.mk (add_zero x.val)
  neg_add_cancel x := congrArg ExtDualCarrier.mk (neg_add_cancel x.val)
  add_comm x y := congrArg ExtDualCarrier.mk (add_comm x.val y.val)
  sub_eq_add_neg x y := congrArg ExtDualCarrier.mk (sub_eq_add_neg x.val y.val)
  nsmul_zero x := congrArg ExtDualCarrier.mk (zero_nsmul x.val)
  nsmul_succ m x := congrArg ExtDualCarrier.mk (succ_nsmul x.val m)
  zsmul_zero' x := congrArg ExtDualCarrier.mk (zero_zsmul x.val)
  zsmul_succ' m x := congrArg ExtDualCarrier.mk (SubNegMonoid.zsmul_succ' m x.val)
  zsmul_neg' m x := congrArg ExtDualCarrier.mk (SubNegMonoid.zsmul_neg' m x.val)

noncomputable instance (R : Type u) [Ring R] (M : ModuleCat.{u} R) (g : ℕ) :
    Module Rᵐᵒᵖ (ExtDualCarrier R M g) where
  smul r x := ⟨x.val.comp (Ext.mk₀ (rightMulHom R r.unop)) (Nat.add_zero g)⟩
  one_smul x := congrArg ExtDualCarrier.mk
    ((congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R =>
        x.val.comp (Ext.mk₀ f) (Nat.add_zero g))
      (ModuleCat.hom_ext (LinearMap.ext fun y => mul_one y))).trans
      (Ext.comp_mk₀_id x.val))
  mul_smul r s x := congrArg ExtDualCarrier.mk
    ((congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R =>
        x.val.comp (Ext.mk₀ f) (Nat.add_zero g))
      (ModuleCat.hom_ext (LinearMap.ext fun y => (mul_assoc y s.unop r.unop).symm))).trans
      ((congrArg (fun β => x.val.comp β (Nat.add_zero g))
        (Ext.mk₀_comp_mk₀ (rightMulHom R s.unop) (rightMulHom R r.unop)).symm).trans
        (Ext.comp_assoc x.val (Ext.mk₀ (rightMulHom R s.unop))
          (Ext.mk₀ (rightMulHom R r.unop))
          (Nat.add_zero g) (Nat.zero_add 0) (Nat.add_zero g)).symm))
  smul_zero r := congrArg ExtDualCarrier.mk
    (Ext.zero_comp M g (Ext.mk₀ (rightMulHom R r.unop)) g (Nat.add_zero g))
  smul_add r x y := congrArg ExtDualCarrier.mk
    (Ext.add_comp x.val y.val (Ext.mk₀ (rightMulHom R r.unop)) (Nat.add_zero g))
  add_smul r s x := congrArg ExtDualCarrier.mk
    ((congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R =>
        x.val.comp (Ext.mk₀ f) (Nat.add_zero g))
      (ModuleCat.hom_ext (LinearMap.ext fun y => mul_add y r.unop s.unop))).trans
      ((congrArg (fun β => x.val.comp β (Nat.add_zero g))
        (Ext.mk₀_add (rightMulHom R r.unop) (rightMulHom R s.unop))).trans
        (Ext.comp_add x.val (Ext.mk₀ (rightMulHom R r.unop))
          (Ext.mk₀ (rightMulHom R s.unop)) (Nat.add_zero g))))
  zero_smul x := congrArg ExtDualCarrier.mk
    ((congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R =>
        x.val.comp (Ext.mk₀ f) (Nat.add_zero g))
      (show rightMulHom R (0 : Rᵐᵒᵖ).unop = 0 from
        ModuleCat.hom_ext (LinearMap.ext fun y => mul_zero y))).trans
      ((congrArg (fun β => x.val.comp β (Nat.add_zero g))
        (Ext.mk₀_zero (ModuleCat.of R R) (ModuleCat.of R R))).trans
        (Ext.comp_zero x.val (ModuleCat.of R R) 0 g (Nat.add_zero g))))

noncomputable instance (k : Type u) [CommRing k] (R : Type u) [Ring R] [Algebra k R]
    (M : ModuleCat.{u} R) (g : ℕ) : Module k (ExtDualCarrier R M g) where
  smul c x := (algebraMap k Rᵐᵒᵖ c) • x
  one_smul x :=
    (congrArg (fun r : Rᵐᵒᵖ => r • x) (map_one (algebraMap k Rᵐᵒᵖ))).trans (one_smul Rᵐᵒᵖ x)
  mul_smul c₁ c₂ x :=
    (congrArg (fun r : Rᵐᵒᵖ => r • x) (map_mul (algebraMap k Rᵐᵒᵖ) c₁ c₂)).trans
      (mul_smul (algebraMap k Rᵐᵒᵖ c₁) (algebraMap k Rᵐᵒᵖ c₂) x)
  smul_zero c := smul_zero (algebraMap k Rᵐᵒᵖ c)
  smul_add c x y := smul_add (algebraMap k Rᵐᵒᵖ c) x y
  add_smul c₁ c₂ x :=
    (congrArg (fun r : Rᵐᵒᵖ => r • x) (map_add (algebraMap k Rᵐᵒᵖ) c₁ c₂)).trans
      (add_smul (algebraMap k Rᵐᵒᵖ c₁) (algebraMap k Rᵐᵒᵖ c₂) x)
  zero_smul x :=
    (congrArg (fun r : Rᵐᵒᵖ => r • x) (map_zero (algebraMap k Rᵐᵒᵖ))).trans (zero_smul Rᵐᵒᵖ x)

instance (k : Type u) [CommRing k] (R : Type u) [Ring R] [Algebra k R]
    (M : ModuleCat.{u} R) (g : ℕ) : IsScalarTower k Rᵐᵒᵖ (ExtDualCarrier R M g) where
  smul_assoc c r x :=
    (congrArg (· • x) (Algebra.smul_def c r)).trans
      (mul_smul (algebraMap k Rᵐᵒᵖ c) r x)

instance (k : Type u) [CommRing k] (R : Type u) [Ring R] [Algebra k R]
    (M : ModuleCat.{u} R) (g : ℕ) : SMulCommClass Rᵐᵒᵖ k (ExtDualCarrier R M g) where
  smul_comm r c x :=
    (smul_smul r (algebraMap k Rᵐᵒᵖ c) x).trans
      ((congrArg (· • x) (Algebra.commutes c r).symm).trans
        (smul_smul (algebraMap k Rᵐᵒᵖ c) r x).symm)

/-- The right `R`-module (left `Rᵐᵒᵖ`-module) `U_M := Ext_R^g(M, R)`. -/
noncomputable def dualMod (R : Type u) [Ring R] (M : ModuleCat.{u} R) (g : ℕ) :
    ModuleCat.{u} Rᵐᵒᵖ :=
  ModuleCat.of Rᵐᵒᵖ (ExtDualCarrier R M g)

/-- Viewing a left `Rᵐᵒᵖᵐᵒᵖ`-module canonically as a left `R`-module via `r ↦ op (op r)`. -/
def doubleOpMod {R : Type u} [Ring R] (N : ModuleCat.{u} Rᵐᵒᵖᵐᵒᵖ) : ModuleCat.{u} R :=
  letI : Module R N := Module.compHom N
    { toFun := fun r => MulOpposite.op (MulOpposite.op r)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  ModuleCat.of R N

/-- The module `W_A := ⨁_{i=1}^n U_{S_i}` over `A_nᵐᵒᵖ` (equivalently, as a right `A_n`-module),
given the grades `g i` of the simple `A_n`-modules `S_i`. -/
abbrev TiltingCarrier (k : Type u) [Field k] (n : ℕ) (g : Fin n → ℕ) : Type u :=
  ∀ i : Fin n, ExtDualCarrier (BeilinsonAlgebra k n) (simpleMod k n i) (g i)

/-- `W_A := ⨁_{i=1}^n U_{S_i}` as an object of `ModuleCat (A_nᵐᵒᵖ)`. -/
noncomputable def tiltingMod (k : Type u) [Field k] (n : ℕ) (g : Fin n → ℕ) :
    ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ :=
  ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ (TiltingCarrier k n g)

/-- Membership in `add(T)`: `X` is a direct summand of a finite direct sum `T^m`. -/
def InAddClosure {R : Type u} [Ring R] (T X : ModuleCat.{u} R) : Prop :=
  ∃ (m : ℕ) (ι : X ⟶ ModuleCat.of R (Fin m → T))
    (π : ModuleCat.of R (Fin m → T) ⟶ X), ι ≫ π = 𝟙 X

/-- Existence of a finite exact `add(T)`-coresolution `0 → R → C^0 → C^1 → ⋯ → C^m → 0`. -/
def HasFiniteAddCoresolution (R : Type u) [Ring R] (T : ModuleCat.{u} R) : Prop :=
  ∃ (C : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℕ),
    (∀ j : ℤ, C.ExactAt j) ∧
    Nonempty (C.X (-1) ≅ ModuleCat.of R R) ∧
    (∀ j : ℤ, j < -1 ∨ (m : ℤ) < j → IsZero (C.X j)) ∧
    (∀ j : ℤ, 0 ≤ j → j ≤ (m : ℤ) → InAddClosure T (C.X j))

/-- A finitely generated module `T` over `R` is a (generalized / Miyashita) tilting module if
(1) `pdim_R(T) < ∞`, (2) `Ext_R^q(T, T) = 0` for all `q > 0`, and (3) `R` has a finite exact
coresolution `0 → R → C^0 → ⋯ → C^m → 0` with each `C^j ∈ add(T)`. -/
def IsTiltingModule (R : Type u) [Ring R] (T : ModuleCat.{u} R) : Prop :=
  Module.Finite R T ∧
  (∃ d : ℕ, HasProjectiveDimensionLE T d) ∧
  (∀ q : ℕ, 0 < q → Subsingleton (Ext.{u} T T q)) ∧
  HasFiniteAddCoresolution R T

/-- A `k`-algebra `B` is isomorphic as a `k`-algebra to the Koszul dual (Yoneda extension algebra)
`E(A_n) = ⨁_{d ≥ 0} Ext_{A_n}^d(S, S)` of `A_n`, where `S = ⨁_{i=1}^n S_i ≅ A_n / rad(A_n)` is
the direct sum of all simple `A_n`-modules, equipped with Yoneda composition `Ext.comp` and
`k`-linear structure `c • α = Ext.mk₀ (c • 𝟙 S) ∘ α`. -/
def IsIsoToKoszulDual (k : Type u) [Field k] (n : ℕ)
    (B : Type u) [Ring B] [Algebra k B] : Prop :=
  let S := semisimpleMod k n
  ∃ e : (⨁ d : ℕ, Ext.{u} S S d) ≃+ B,
    e (DirectSum.of (fun d => Ext.{u} S S d) 0 (Ext.mk₀ (𝟙 S))) = 1 ∧
    (∀ (c : k) (d : ℕ) (α : Ext.{u} S S d),
      e (DirectSum.of (fun d => Ext.{u} S S d) d
        ((Ext.mk₀ (c • 𝟙 S)).comp α (Nat.zero_add d))) =
      c • e (DirectSum.of (fun d => Ext.{u} S S d) d α)) ∧
    (∀ (a b : ℕ) (α : Ext.{u} S S a) (β : Ext.{u} S S b),
      e (DirectSum.of (fun d => Ext.{u} S S d) (a + b) (α.comp β rfl)) =
      e (DirectSum.of (fun d => Ext.{u} S S d) a α) *
        e (DirectSum.of (fun d => Ext.{u} S S d) b β))

/-- For every field `k` and every `n ≥ 2`, all simple modules `S_1, …, S_n` of the Beilinson
algebra `A = A_n` are perfect (`grade(S_i) = pdim(S_i)`), their duals
`U_{S_i} = Ext_A^{g_i}(S_i, A)` are again perfect of the same grade with `U_{U_{S_i}} ≅ S_i`, the
module `W_A = ⨁_{i=1}^n U_{S_i}` is a tilting module, and the tilted algebra `B = End(W_A)` is
isomorphic as a `k`-algebra to the Koszul dual of `A_n`. -/
theorem main :
    ∀ (k : Type u) [Field k] (n : ℕ), 2 ≤ n →
      (∃ g : Fin n → ℕ,
        ∀ i : Fin n, IsPerfectModule (BeilinsonAlgebra k n) (simpleMod k n i) (g i)) ∧
      ∀ g : Fin n → ℕ,
        (∀ i : Fin n, IsPerfectModule (BeilinsonAlgebra k n) (simpleMod k n i) (g i)) →
        (∀ i : Fin n,
          IsPerfectModule (BeilinsonAlgebra k n)ᵐᵒᵖ
            (dualMod (BeilinsonAlgebra k n) (simpleMod k n i) (g i)) (g i) ∧
          Nonempty (doubleOpMod (dualMod (BeilinsonAlgebra k n)ᵐᵒᵖ
            (dualMod (BeilinsonAlgebra k n) (simpleMod k n i) (g i)) (g i)) ≅
              simpleMod k n i)) ∧
        IsTiltingModule (BeilinsonAlgebra k n)ᵐᵒᵖ (tiltingMod k n g) ∧
        IsIsoToKoszulDual k n
          (Module.End (BeilinsonAlgebra k n)ᵐᵒᵖ (TiltingCarrier k n g)) := by
  sorry

end OMA.S_mo_373814
