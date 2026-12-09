import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.RingQuot
import Mathlib.Combinatorics.Quiver.ConnectedComponent
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# MathOverflow 364303: When is `τ_{A^e}(A) ≅ A` as a left and right `A`-module for `A = kQ`?

Source: https://mathoverflow.net/questions/364303 (posed by Mare)

Let `A = kQ` be the path algebra of a finite acyclic quiver `Q` over a field `k`, with enveloping
algebra `A^e = A ⊗_k Aᵐᵒᵖ`, and let `τ_{A^e}(A) = D(Tr_{A^e}(A))` be the Auslander–Reiten
translate of `A` as a left `A^e`-module. The question asks when `τ_{A^e}(A) ≅ A` both as a left
`A`-module and as a right `A`-module, noting the example `1 → 2 ← 3` (`A3Sink`).

`main` gives the exact characterization for every field `k` and every finite acyclic quiver `Q`
(allowing multiple arrows and multiple connected components): `τ_{A^e}(A) ≅ A` as a left and as
a right `A`-module if and only if every weakly connected component of `Q` is isomorphic as a
quiver to either `1 → 2 ← 3` (`A3Sink`) or its opposite `1 ← 2 → 3` (`A3Source`).
-/

namespace OMA.S_mo_364303

open scoped TensorProduct

/-- A quiver on `V` is acyclic if every closed directed path has length `0`. -/
def IsAcyclic (V : Type) [Quiver.{0, 0} V] : Prop :=
  ∀ (v : V) (p : Quiver.Path v v), p.length = 0

/-- Generators of the path algebra `kQ`: vertex idempotents `v : V` and arrows `u ⟶ v`. -/
abbrev PathGen (V : Type) [Quiver.{0, 0} V] : Type :=
  V ⊕ (Σ u : V, Σ v : V, (u ⟶ v))

/-- Defining relations of the path algebra `kQ` of a quiver with finite vertex set `V`:
complete orthogonal vertex idempotents summing to `1`, and `e_v * α = α = α * e_u` for each
arrow `α : u ⟶ v`. -/
inductive PathRel (k : Type) [Field k] (V : Type) [Fintype V] [Quiver.{0, 0} V] :
    FreeAlgebra k (PathGen V) → FreeAlgebra k (PathGen V) → Prop
  | sum_one : PathRel k V (∑ v : V, FreeAlgebra.ι k (Sum.inl v)) 1
  | idem (v : V) :
      PathRel k V (FreeAlgebra.ι k (Sum.inl v) * FreeAlgebra.ι k (Sum.inl v))
        (FreeAlgebra.ι k (Sum.inl v))
  | orth {u v : V} (h : u ≠ v) :
      PathRel k V (FreeAlgebra.ι k (Sum.inl u) * FreeAlgebra.ι k (Sum.inl v)) 0
  | arrow_left {u v : V} (a : u ⟶ v) :
      PathRel k V (FreeAlgebra.ι k (Sum.inl v) * FreeAlgebra.ι k (Sum.inr ⟨u, v, a⟩))
        (FreeAlgebra.ι k (Sum.inr ⟨u, v, a⟩))
  | arrow_right {u v : V} (a : u ⟶ v) :
      PathRel k V (FreeAlgebra.ι k (Sum.inr ⟨u, v, a⟩) * FreeAlgebra.ι k (Sum.inl u))
        (FreeAlgebra.ι k (Sum.inr ⟨u, v, a⟩))

/-- The path algebra `A = kQ` of a quiver on a finite vertex set `V` over a field `k`. -/
abbrev PathAlg (k : Type) [Field k] (V : Type) [Fintype V] [Quiver.{0, 0} V] : Type :=
  RingQuot (PathRel k V)

/-- The enveloping algebra `A^e = A ⊗_k Aᵐᵒᵖ` of a `k`-algebra `A`. -/
abbrev EnvAlg (k A : Type) [Field k] [Ring A] [Algebra k A] : Type :=
  A ⊗[k] Aᵐᵒᵖ

/-- The canonical bilinear action of `A` and `Aᵐᵒᵖ` on `A` inducing `A^e →ₗ[k] End_k(A)`
via `(a ⊗ bᵐᵒᵖ)(x) = a * x * b`. -/
noncomputable def envActionLinear (k A : Type) [Field k] [Ring A] [Algebra k A] :
    EnvAlg k A →ₗ[k] Module.End k A :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b =>
            { toFun := fun x => a * x * MulOpposite.unop b
              map_add' := fun x y =>
                (congrArg (· * MulOpposite.unop b) (mul_add a x y)).trans
                  (add_mul (a * x) (a * y) (MulOpposite.unop b))
              map_smul' := fun c x =>
                (congrArg (· * MulOpposite.unop b) (mul_smul_comm c a x)).trans
                  (smul_mul_assoc c (a * x) (MulOpposite.unop b)) }
          map_add' := fun b₁ b₂ => LinearMap.ext fun x =>
            mul_add (a * x) (MulOpposite.unop b₁) (MulOpposite.unop b₂)
          map_smul' := fun c b => LinearMap.ext fun x =>
            mul_smul_comm c (a * x) (MulOpposite.unop b) }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => LinearMap.ext fun x =>
        (congrArg (· * MulOpposite.unop b) (add_mul a₁ a₂ x)).trans
          (add_mul (a₁ * x) (a₂ * x) (MulOpposite.unop b))
      map_smul' := fun c a => LinearMap.ext fun b => LinearMap.ext fun x =>
        (congrArg (· * MulOpposite.unop b) (smul_mul_assoc c a x)).trans
          (smul_mul_assoc c (a * x) (MulOpposite.unop b)) }

/-- A `k`-algebra `A` viewed as a left module over its enveloping algebra `A^e`. -/
structure EnvRegular (k A : Type) [Field k] [Ring A] [Algebra k A] where
  val : A

instance instAddCommGroupEnvRegular (k A : Type) [Field k] [Ring A] [Algebra k A] :
    AddCommGroup (EnvRegular k A) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg EnvRegular.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg EnvRegular.mk (zero_add x.val)
  add_zero x := congrArg EnvRegular.mk (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg EnvRegular.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg EnvRegular.mk (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := congrArg EnvRegular.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg EnvRegular.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg EnvRegular.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg EnvRegular.mk (neg_add_cancel x.val)
  add_comm x y := congrArg EnvRegular.mk (add_comm x.val y.val)

noncomputable instance instModuleEnvRegular (k A : Type) [Field k] [Ring A] [Algebra k A] :
    Module (EnvAlg k A) (EnvRegular k A) where
  smul r x := ⟨envActionLinear k A r x.val⟩
  one_smul x := congrArg EnvRegular.mk
    ((congrArg (· * (1 : A)) (one_mul x.val)).trans (mul_one x.val))
  mul_smul r s x := congrArg EnvRegular.mk <|
    have hmul : ∀ u v : EnvAlg k A,
        envActionLinear k A (u * v) = envActionLinear k A u * envActionLinear k A v := fun u =>
      TensorProduct.induction_on u
        (fun v => (congrArg (envActionLinear k A) (zero_mul v)).trans
          ((map_zero (envActionLinear k A)).trans
            ((congrArg (· * envActionLinear k A v) (map_zero (envActionLinear k A))).trans
              (zero_mul _)).symm))
        (fun a₁ b₁ v => TensorProduct.induction_on v
          ((congrArg (envActionLinear k A) (mul_zero _)).trans
            ((map_zero (envActionLinear k A)).trans
              ((congrArg (_ * ·) (map_zero (envActionLinear k A))).trans (mul_zero _)).symm))
          (fun a₂ b₂ =>
            (congrArg (envActionLinear k A)
              (Algebra.TensorProduct.tmul_mul_tmul a₁ a₂ b₁ b₂)).trans
              (LinearMap.ext fun y =>
                calc (a₁ * a₂) * y * (MulOpposite.unop b₂ * MulOpposite.unop b₁)
                    = a₁ * (a₂ * y) * (MulOpposite.unop b₂ * MulOpposite.unop b₁) :=
                        congrArg (· * _) (mul_assoc a₁ a₂ y)
                  _ = a₁ * (a₂ * y) * MulOpposite.unop b₂ * MulOpposite.unop b₁ :=
                        (mul_assoc _ _ _).symm
                  _ = a₁ * (a₂ * y * MulOpposite.unop b₂) * MulOpposite.unop b₁ :=
                        congrArg (· * _) (mul_assoc a₁ (a₂ * y) (MulOpposite.unop b₂))))
          (fun v₁ v₂ hv₁ hv₂ =>
            (congrArg (envActionLinear k A) (mul_add (a₁ ⊗ₜ[k] b₁) v₁ v₂)).trans
              ((map_add (envActionLinear k A) _ _).trans
                ((congrArg₂ (· + ·) hv₁ hv₂).trans
                  ((mul_add (envActionLinear k A (a₁ ⊗ₜ[k] b₁))
                    (envActionLinear k A v₁) (envActionLinear k A v₂)).symm.trans
                    (congrArg (envActionLinear k A (a₁ ⊗ₜ[k] b₁) * ·)
                      (map_add (envActionLinear k A) v₁ v₂).symm))))))
        (fun u₁ u₂ hu₁ hu₂ v =>
          (congrArg (envActionLinear k A) (add_mul u₁ u₂ v)).trans
            ((map_add (envActionLinear k A) _ _).trans
              ((congrArg₂ (· + ·) (hu₁ v) (hu₂ v)).trans
                ((add_mul (envActionLinear k A u₁) (envActionLinear k A u₂)
                  (envActionLinear k A v)).symm.trans
                  (congrArg (· * envActionLinear k A v)
                    (map_add (envActionLinear k A) u₁ u₂).symm)))))
    congrArg (fun f : Module.End k A => f x.val) (hmul r s)
  smul_zero r := congrArg EnvRegular.mk (map_zero (envActionLinear k A r))
  smul_add r x y := congrArg EnvRegular.mk (map_add (envActionLinear k A r) x.val y.val)
  add_smul r s x := congrArg EnvRegular.mk
    (congrArg (fun f : Module.End k A => f x.val) (map_add (envActionLinear k A) r s))
  zero_smul x := congrArg EnvRegular.mk
    (congrArg (fun f : Module.End k A => f x.val) (map_zero (envActionLinear k A)))

/-- Two left `A^e`-modules are isomorphic as left `A`-modules (via `a • m = (a ⊗ 1) • m`). -/
def IsoAsLeftMod (k A M N : Type) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module (EnvAlg k A) M] [AddCommGroup N] [Module (EnvAlg k A) N] : Prop :=
  ∃ e : M ≃+ N, ∀ (a : A) (m : M), e ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • m) = (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • e m

/-- Two left `A^e`-modules are isomorphic as right `A`-modules (via `m · b = (1 ⊗ bᵐᵒᵖ) • m`). -/
def IsoAsRightMod (k A M N : Type) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module (EnvAlg k A) M] [AddCommGroup N] [Module (EnvAlg k A) N] : Prop :=
  ∃ e : M ≃+ N, ∀ (b : A) (m : M),
    e (((1 : A) ⊗ₜ[k] MulOpposite.op b) • m) = ((1 : A) ⊗ₜ[k] MulOpposite.op b) • e m

/-- A submodule `K ≤ P` is superfluous (small) if `K ⊔ N = ⊤` implies `N = ⊤` for all `N ≤ P`. -/
def IsSuperfluous {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    (K : Submodule R P) : Prop :=
  ∀ N : Submodule R P, K ⊔ N = ⊤ → N = ⊤

/-- `P₁ →[f] P₀ →[g] M → 0` is a minimal projective presentation of a left `R`-module `M`. -/
def IsMinProjPresentation (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    {P₁ P₀ : Type} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
    (f : P₁ →ₗ[R] P₀) (g : P₀ →ₗ[R] M) : Prop :=
  Module.Finite R P₀ ∧ Module.Projective R P₀ ∧
  Module.Finite R P₁ ∧ Module.Projective R P₁ ∧
  Function.Surjective g ∧
  LinearMap.range f = LinearMap.ker g ∧
  IsSuperfluous (LinearMap.ker g) ∧
  IsSuperfluous (LinearMap.ker f)

/-- Right `R`-module wrapper on `Hom_R(P, R)` with `(rᵐᵒᵖ • φ)(x) = φ(x) * r`. -/
structure HomToRing (R P : Type) [Ring R] [AddCommGroup P] [Module R P] where
  hom : P →ₗ[R] R

instance instAddCommGroupHomToRing (R P : Type) [Ring R] [AddCommGroup P] [Module R P] :
    AddCommGroup (HomToRing R P) where
  add φ ψ := ⟨φ.hom + ψ.hom⟩
  add_assoc a b c := congrArg HomToRing.mk (add_assoc a.hom b.hom c.hom)
  zero := ⟨0⟩
  zero_add a := congrArg HomToRing.mk (zero_add a.hom)
  add_zero a := congrArg HomToRing.mk (add_zero a.hom)
  nsmul n a := ⟨n • a.hom⟩
  nsmul_zero a := congrArg HomToRing.mk (zero_nsmul a.hom)
  nsmul_succ n a := congrArg HomToRing.mk (succ_nsmul a.hom n)
  neg a := ⟨-a.hom⟩
  zsmul z a := ⟨z • a.hom⟩
  zsmul_zero' a := congrArg HomToRing.mk (zero_zsmul a.hom)
  zsmul_succ' n a := congrArg HomToRing.mk (SubNegMonoid.zsmul_succ' n a.hom)
  zsmul_neg' n a := congrArg HomToRing.mk (SubNegMonoid.zsmul_neg' n a.hom)
  neg_add_cancel a := congrArg HomToRing.mk (neg_add_cancel a.hom)
  add_comm a b := congrArg HomToRing.mk (add_comm a.hom b.hom)

instance instModuleOpHomToRing (R P : Type) [Ring R] [AddCommGroup P] [Module R P] :
    Module Rᵐᵒᵖ (HomToRing R P) where
  smul r φ := ⟨
    { toFun := fun x => φ.hom x * MulOpposite.unop r
      map_add' := fun x y =>
        (congrArg (· * MulOpposite.unop r) (map_add φ.hom x y)).trans
          (add_mul (φ.hom x) (φ.hom y) (MulOpposite.unop r))
      map_smul' := fun s x =>
        (congrArg (· * MulOpposite.unop r) (map_smul φ.hom s x)).trans
          (mul_assoc s (φ.hom x) (MulOpposite.unop r)) }⟩
  one_smul φ := congrArg HomToRing.mk (LinearMap.ext fun x => mul_one (φ.hom x))
  mul_smul r₁ r₂ φ := congrArg HomToRing.mk (LinearMap.ext fun x =>
    (mul_assoc (φ.hom x) (MulOpposite.unop r₂) (MulOpposite.unop r₁)).symm)
  smul_zero _ := congrArg HomToRing.mk (LinearMap.ext fun _ => zero_mul _)
  smul_add r φ ψ := congrArg HomToRing.mk
    (LinearMap.ext fun x => add_mul (φ.hom x) (ψ.hom x) (MulOpposite.unop r))
  add_smul r₁ r₂ φ := congrArg HomToRing.mk
    (LinearMap.ext fun x => mul_add (φ.hom x) (MulOpposite.unop r₁) (MulOpposite.unop r₂))
  zero_smul _ := congrArg HomToRing.mk (LinearMap.ext fun _ => mul_zero _)

/-- The `R`-dual map `Hom_R(P₀, R) → Hom_R(P₁, R)` as a morphism of right `R`-modules. -/
def ringDualMap (R : Type) [Ring R] {P₁ P₀ : Type}
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
    (f : P₁ →ₗ[R] P₀) : HomToRing R P₀ →ₗ[Rᵐᵒᵖ] HomToRing R P₁ where
  toFun φ := ⟨φ.hom.comp f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Auslander–Bridger transpose `Tr_R(M) = coker(Hom_R(f, R))` of a presentation map `f`. -/
abbrev TransposeOfMap (R : Type) [Ring R] {P₁ P₀ : Type}
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀] [Module R P₀]
    (f : P₁ →ₗ[R] P₀) : Type :=
  HomToRing R P₁ ⧸ LinearMap.range (ringDualMap R f)

/-- The standard `k`-dual `D(X) = Hom_k(X, k)` of a right `R`-module `X`, carrying the left
`R`-module structure `(r • ψ)(x) = ψ(x · r)`. -/
structure KDual (k R X : Type) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup X] [Module Rᵐᵒᵖ X] where
  toFun : X → k
  map_add' : ∀ x y : X, toFun (x + y) = toFun x + toFun y
  map_ksmul' : ∀ (c : k) (x : X), toFun (algebraMap k Rᵐᵒᵖ c • x) = c * toFun x

instance instAddCommGroupKDual (k R X : Type) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup X] [Module Rᵐᵒᵖ X] : AddCommGroup (KDual k R X) where
  add φ ψ :=
    { toFun := fun x => φ.toFun x + ψ.toFun x
      map_add' := fun x y =>
        (congrArg₂ (· + ·) (φ.map_add' x y) (ψ.map_add' x y)).trans
          (add_add_add_comm (φ.toFun x) (φ.toFun y) (ψ.toFun x) (ψ.toFun y))
      map_ksmul' := fun c x =>
        (congrArg₂ (· + ·) (φ.map_ksmul' c x) (ψ.map_ksmul' c x)).trans
          (mul_add c (φ.toFun x) (ψ.toFun x)).symm }
  add_assoc a b c := (KDual.mk.injEq _ _ _ _ _ _).mpr
    (funext fun x => add_assoc (a.toFun x) (b.toFun x) (c.toFun x))
  zero :=
    { toFun := fun _ => 0
      map_add' := fun _ _ => (add_zero 0).symm
      map_ksmul' := fun c _ => (mul_zero c).symm }
  zero_add := fun ⟨f, _, _⟩ => (KDual.mk.injEq _ _ _ _ _ _).mpr (funext fun x => zero_add (f x))
  add_zero := fun ⟨f, _, _⟩ => (KDual.mk.injEq _ _ _ _ _ _).mpr (funext fun x => add_zero (f x))
  nsmul n a :=
    { toFun := fun x => n • a.toFun x
      map_add' := fun x y =>
        (congrArg (n • ·) (a.map_add' x y)).trans (nsmul_add (a.toFun x) (a.toFun y) n)
      map_ksmul' := fun c x =>
        (congrArg (n • ·) (a.map_ksmul' c x)).trans (mul_smul_comm n c (a.toFun x)).symm }
  nsmul_zero a := (KDual.mk.injEq _ _ _ _ _ _).mpr (funext fun x => zero_nsmul (a.toFun x))
  nsmul_succ n a := (KDual.mk.injEq _ _ _ _ _ _).mpr (funext fun x => succ_nsmul (a.toFun x) n)
  neg a :=
    { toFun := fun x => -a.toFun x
      map_add' := fun x y =>
        (congrArg Neg.neg (a.map_add' x y)).trans (neg_add (a.toFun x) (a.toFun y))
      map_ksmul' := fun c x =>
        (congrArg Neg.neg (a.map_ksmul' c x)).trans (mul_neg c (a.toFun x)).symm }
  zsmul z a :=
    { toFun := fun x => z • a.toFun x
      map_add' := fun x y =>
        (congrArg (z • ·) (a.map_add' x y)).trans (smul_add z (a.toFun x) (a.toFun y))
      map_ksmul' := fun c x =>
        (congrArg (z • ·) (a.map_ksmul' c x)).trans (mul_smul_comm z c (a.toFun x)).symm }
  zsmul_zero' a := (KDual.mk.injEq _ _ _ _ _ _).mpr (funext fun x => zero_zsmul (a.toFun x))
  zsmul_succ' n a :=
    (KDual.mk.injEq _ _ _ _ _ _).mpr (funext fun x => SubNegMonoid.zsmul_succ' n (a.toFun x))
  zsmul_neg' n a :=
    (KDual.mk.injEq _ _ _ _ _ _).mpr (funext fun x => SubNegMonoid.zsmul_neg' n (a.toFun x))
  neg_add_cancel a :=
    (KDual.mk.injEq _ _ _ _ _ _).mpr (funext fun x => neg_add_cancel (a.toFun x))
  add_comm a b :=
    (KDual.mk.injEq _ _ _ _ _ _).mpr (funext fun x => add_comm (a.toFun x) (b.toFun x))

instance instModuleKDual (k R X : Type) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup X] [Module Rᵐᵒᵖ X] : Module R (KDual k R X) where
  smul r ψ :=
    { toFun := fun x => ψ.toFun (MulOpposite.op r • x)
      map_add' := fun x y =>
        (congrArg ψ.toFun (smul_add (MulOpposite.op r) x y)).trans (ψ.map_add' _ _)
      map_ksmul' := fun c x =>
        have hcomm : MulOpposite.op r • (algebraMap k Rᵐᵒᵖ c • x) =
            algebraMap k Rᵐᵒᵖ c • (MulOpposite.op r • x) :=
          (mul_smul (MulOpposite.op r) (algebraMap k Rᵐᵒᵖ c) x).symm.trans
            ((congrArg (· • x) (Algebra.commutes c (MulOpposite.op r)).symm).trans
              (mul_smul (algebraMap k Rᵐᵒᵖ c) (MulOpposite.op r) x))
        (congrArg ψ.toFun hcomm).trans (ψ.map_ksmul' c (MulOpposite.op r • x)) }
  one_smul := fun ⟨f, _, _⟩ =>
    (KDual.mk.injEq _ _ _ _ _ _).mpr (funext fun x => congrArg f (one_smul Rᵐᵒᵖ x))
  mul_smul r₁ r₂ ψ := (KDual.mk.injEq _ _ _ _ _ _).mpr
    (funext fun x => congrArg ψ.toFun (mul_smul (MulOpposite.op r₂) (MulOpposite.op r₁) x))
  smul_zero _ := (KDual.mk.injEq _ _ _ _ _ _).mpr rfl
  smul_add _ _ _ := (KDual.mk.injEq _ _ _ _ _ _).mpr rfl
  add_smul r₁ r₂ ψ := (KDual.mk.injEq _ _ _ _ _ _).mpr (funext fun x =>
    (congrArg ψ.toFun (add_smul (MulOpposite.op r₁) (MulOpposite.op r₂) x)).trans (ψ.map_add' _ _))
  zero_smul ψ := (KDual.mk.injEq _ _ _ _ _ _).mpr (funext fun x =>
    have h0 : ψ.toFun 0 = 0 :=
      (congrArg ψ.toFun (smul_zero (algebraMap k Rᵐᵒᵖ 0))).symm.trans
        ((ψ.map_ksmul' 0 0).trans (zero_mul (ψ.toFun 0)))
    (congrArg ψ.toFun (zero_smul Rᵐᵒᵖ x)).trans h0)

/-- `T` is an Auslander–Reiten translate `τ_R(M) = D(Tr_R(M))` of `M` over a `k`-algebra `R`. -/
def IsAuslanderReitenTranslate (k R M T : Type) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T] : Prop :=
  ∃ (P₁ P₀ : Type) (_ : AddCommGroup P₁) (_ : Module R P₁)
    (_ : AddCommGroup P₀) (_ : Module R P₀)
    (f : P₁ →ₗ[R] P₀) (g : P₀ →ₗ[R] M),
    IsMinProjPresentation R M f g ∧
    Nonempty (T ≃ₗ[R] KDual k R (TransposeOfMap R f))

/-- Two quivers `(V, Q₁)` and `(W, Q₂)` are isomorphic if there is a bijection on vertices and
bijections on all arrow types between corresponding vertices. -/
def IsQuiverIso (V W : Type) [Quiver.{0, 0} V] [Quiver.{0, 0} W] : Prop :=
  ∃ e : V ≃ W, ∀ u v : V, Nonempty ((u ⟶ v) ≃ (e u ⟶ e v))

/-- The induced subquiver on a weakly connected component `c` of `V`. -/
abbrev ComponentVertex (V : Type) [Quiver.{0, 0} V]
    (c : Quiver.WeaklyConnectedComponent V) : Type :=
  {v : V // Quiver.WeaklyConnectedComponent.mk v = c}

instance instQuiverComponent (V : Type) [Quiver.{0, 0} V]
    (c : Quiver.WeaklyConnectedComponent V) : Quiver.{0, 0} (ComponentVertex V c) where
  Hom x y := x.1 ⟶ y.1

/-- The `A₃` quiver with three vertices `0, 1, 2` and two arrows `0 → 1` and `2 → 1`
(i.e. `1 → 2 ← 3` in `1`-based indexing). -/
def A3Sink : Type := Fin 3

instance instQuiverA3Sink : Quiver.{0, 0} A3Sink where
  Hom i j :=
    if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 2 ∧ j.1 = 1) then Unit else Empty

/-- The opposite `A₃` quiver with three vertices `0, 1, 2` and two arrows `1 → 0` and `1 → 2`
(i.e. `1 ← 2 → 3` in `1`-based indexing). -/
def A3Source : Type := Fin 3

instance instQuiverA3Source : Quiver.{0, 0} A3Source where
  Hom i j :=
    if (i.1 = 1 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 2) then Unit else Empty

/-- For any field `k` and any finite acyclic quiver `Q` with path algebra `A = kQ` and enveloping
algebra `A^e = A ⊗_k Aᵐᵒᵖ`, we have `τ_{A^e}(A) ≅ A` both as a left `A`-module and as a right
`A`-module if and only if every weakly connected component of `Q` is isomorphic as a quiver to
`1 → 2 ← 3` (`A3Sink`) or `1 ← 2 → 3` (`A3Source`). -/
theorem main :
    ∀ (k : Type) [Field k] (V : Type) [Fintype V] [Quiver.{0, 0} V]
      [∀ u v : V, Fintype (u ⟶ v)],
      IsAcyclic V →
      ((∃ (T : Type) (_ : AddCommGroup T) (_ : Module (EnvAlg k (PathAlg k V)) T),
          IsAuslanderReitenTranslate k (EnvAlg k (PathAlg k V))
            (EnvRegular k (PathAlg k V)) T ∧
          IsoAsLeftMod k (PathAlg k V) T (EnvRegular k (PathAlg k V)) ∧
          IsoAsRightMod k (PathAlg k V) T (EnvRegular k (PathAlg k V))) ↔
       ∀ c : Quiver.WeaklyConnectedComponent V,
         IsQuiverIso (ComponentVertex V c) A3Sink ∨
         IsQuiverIso (ComponentVertex V c) A3Source) := by
  sorry

end OMA.S_mo_364303
