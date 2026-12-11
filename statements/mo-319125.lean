import Mathlib

/-!
# Formality of fixed points in the equivariant localisation

Source: https://mathoverflow.net/questions/319125

Let `X` be a smooth irreducible affine complex algebraic variety equipped with an algebraic
`ℂˣ`-action. The Borel construction gives a map `f : Eℂˣ ×^{ℂˣ} X → Bℂˣ`, where `Eℂˣ` is the
contractible space `ℓ²(ℕ, ℂ) \ {0}` with the free scalar `ℂˣ`-action (`Bℂˣ = ℂP^∞`).

Since `Bℂˣ` is simply connected, the Leray spectral sequence of `f` has
`E₂^{p,q} = H^p(Bℂˣ; ℂ) ⊗ H^q(X; ℂ) ⟹ H^{p+q}_{ℂˣ}(X; ℂ)`. By Goresky--Kottwitz--MacPherson
(Theorem 1.2.2), it degenerates at `E₂` (i.e. `X` is equivariantly formal) if and only if the
fiber restriction map `i* : H^k_{ℂˣ}(X; ℂ) → H^k(X; ℂ)` is surjective for every `k : ℕ`.

Question: If `X` is equivariantly formal and `m > 0`, is the subvariety of `μ_m`-fixed points
`X^{μ_m}` necessarily equivariantly formal with the restricted `ℂˣ`-action?
-/

namespace OMA.S_mo_319125

open CategoryTheory

/-- The universal principal `ℂˣ`-bundle total space `Eℂˣ = ℓ²(ℕ, ℂ) \ {0}`. -/
def ECStar : Type :=
  { z : lp (fun _ : ℕ => ℂ) 2 // z ≠ 0 }

/-- The subspace topology on `ECStar`. -/
instance : TopologicalSpace ECStar :=
  inferInstanceAs (TopologicalSpace { z : lp (fun _ : ℕ => ℂ) 2 // z ≠ 0 })

/-- The standard basepoint `e₀ ∈ Eℂˣ`. -/
noncomputable def e0ECStar : ECStar :=
  ⟨lp.single 2 (0 : ℕ) (1 : ℂ),
    fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
      ((lp.single_apply_self (E := fun _ : ℕ => ℂ) 2 (0 : ℕ) (1 : ℂ)).symm.trans
        ((congrArg (fun f : lp (fun _ : ℕ => ℂ) 2 => f 0) h).trans
          (congrFun (lp.coeFn_zero (fun _ : ℕ => ℂ) 2) 0)))⟩

/-- Scalar multiplication by `ℂˣ` on `Eℂˣ`. -/
noncomputable def smulECStar (t : ℂˣ) (z : ECStar) : ECStar :=
  ⟨(t : ℂ) • z.1,
    fun h => z.2
      ((smul_eq_zero.mp h).resolve_left t.ne_zero)⟩

/-- Evaluate a tuple of Laurent-in-`t`, polynomial-in-`x` coordinate maps. -/
noncomputable def evalAct {n : ℕ} (P : Fin n → MvPolynomial (Bool ⊕ Fin n) ℂ)
    (t : ℂˣ) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i => MvPolynomial.eval
    (Sum.elim (fun b : Bool => if b then (t : ℂ) else ((t⁻¹ : ℂˣ) : ℂ)) x) (P i)

/-- A complex affine algebraic variety in `ℂ^n` equipped with an algebraic `ℂˣ`-action. -/
structure AffineCStarVariety where
  n : ℕ
  I : Ideal (MvPolynomial (Fin n) ℂ)
  actPoly : Fin n → MvPolynomial (Bool ⊕ Fin n) ℂ
  act_mem : ∀ (t : ℂˣ) (x : Fin n → ℂ),
    (∀ f ∈ I, MvPolynomial.eval x f = 0) →
    ∀ f ∈ I, MvPolynomial.eval (evalAct actPoly t x) f = 0
  act_one : ∀ (x : Fin n → ℂ),
    (∀ f ∈ I, MvPolynomial.eval x f = 0) →
    evalAct actPoly 1 x = x
  act_mul : ∀ (s t : ℂˣ) (x : Fin n → ℂ),
    (∀ f ∈ I, MvPolynomial.eval x f = 0) →
    evalAct actPoly (s * t) x = evalAct actPoly s (evalAct actPoly t x)

/-- The complex zero locus `V(I) ⊆ ℂ^n` of an affine variety. -/
def AffineCStarVariety.locus (X : AffineCStarVariety) : Set (Fin X.n → ℂ) :=
  { x | ∀ f ∈ X.I, MvPolynomial.eval x f = 0 }

/-- The `ℂˣ`-action on `X.locus`. -/
noncomputable def AffineCStarVariety.act (X : AffineCStarVariety) (t : ℂˣ)
    (x : X.locus) : X.locus :=
  ⟨evalAct X.actPoly t x.1, X.act_mem t x.1 x.2⟩

/-- The gradient vector `(∂f/∂x₀(x), ..., ∂f/∂x_{n-1}(x)) ∈ ℂ^n` of a polynomial `f` at `x`. -/
noncomputable def gradAt {n : ℕ} (x : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) : Fin n → ℂ :=
  fun i => MvPolynomial.eval x (MvPolynomial.pderiv i f)

/-- Smoothness (Jacobian criterion): the Jacobian span of `I` has constant rank `n - d`
at every point of `V(I)` (for a prime ideal over `ℂ`, this holds iff `V(I)` is smooth of
dimension `d`). -/
def AffineCStarVariety.IsSmooth (X : AffineCStarVariety) : Prop :=
  ∃ d : ℕ, d ≤ X.n ∧ ∀ x : Fin X.n → ℂ, x ∈ X.locus →
    Module.finrank ℂ
      (Submodule.span ℂ (gradAt x '' (X.I : Set (MvPolynomial (Fin X.n) ℂ)))) = X.n - d

/-- The `μ_m`-fixed-point locus `X^{μ_m} ⊆ X` with its subspace topology. -/
def fixedLocus (X : AffineCStarVariety) (m : ℕ) : Type :=
  { x : X.locus // ∀ t : ℂˣ, t ^ m = 1 → X.act t x = x }

/-- The subspace topology on `fixedLocus X m`. -/
instance (X : AffineCStarVariety) (m : ℕ) : TopologicalSpace (fixedLocus X m) :=
  inferInstanceAs
    (TopologicalSpace { x : X.locus // ∀ t : ℂˣ, t ^ m = 1 → X.act t x = x })

/-- The restricted `ℂˣ`-action on `X^{μ_m}` (well-defined since `ℂˣ` is abelian). -/
noncomputable def fixedAct (X : AffineCStarVariety) (m : ℕ) (s : ℂˣ)
    (x : fixedLocus X m) : fixedLocus X m :=
  ⟨X.act s x.1,
    fun t ht =>
      Subtype.ext
        ((X.act_mul t s x.1.1 x.1.2).symm.trans
          ((congrArg (fun u => evalAct X.actPoly u x.1.1) (mul_comm t s)).trans
            ((X.act_mul s t x.1.1 x.1.2).trans
              (congrArg (evalAct X.actPoly s) (congrArg Subtype.val (x.2 t ht))))))⟩

/-- The Borel construction `Eℂˣ ×^{ℂˣ} Y = (Eℂˣ × Y) / (z, y) ~ (t • z, α t y)`. -/
def BorelSpace (Y : Type) [TopologicalSpace Y] (α : ℂˣ → Y → Y) : Type :=
  Quot (fun p q : ECStar × Y => ∃ t : ℂˣ, q = (smulECStar t p.1, α t p.2))

/-- The quotient topology on `BorelSpace Y α`. -/
instance (Y : Type) [TopologicalSpace Y] (α : ℂˣ → Y → Y) :
    TopologicalSpace (BorelSpace Y α) :=
  inferInstanceAs
    (TopologicalSpace
      (Quot (fun p q : ECStar × Y => ∃ t : ℂˣ, q = (smulECStar t p.1, α t p.2))))

/-- The fiber inclusion `i : Y → Eℂˣ ×^{ℂˣ} Y`, `y ↦ ⟦(e₀, y)⟧`. -/
noncomputable def fiberIncl (Y : Type) [TopologicalSpace Y] (α : ℂˣ → Y → Y) :
    C(Y, BorelSpace Y α) :=
  ⟨fun y => Quot.mk _ (e0ECStar, y),
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩

/-- The contravariant `ℂ`-linear dual functor on `ModuleCat ℂ`. -/
noncomputable def dualFunctor : (ModuleCat.{0} ℂ)ᵒᵖ ⥤ ModuleCat.{0} ℂ where
  obj M := ModuleCat.of ℂ (Module.Dual ℂ M.unop)
  map f := ModuleCat.ofHom f.unop.hom.dualMap
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)

/-- `dualFunctor` preserves zero morphisms. -/
instance : dualFunctor.PreservesZeroMorphisms where
  map_zero X Y :=
    ModuleCat.hom_ext
      (LinearMap.ext fun (φ : Module.Dual ℂ X.unop) =>
        LinearMap.ext fun (_ : Y.unop) => map_zero φ)

/-- The singular chain complex of a topological space with `ℂ` coefficients. -/
noncomputable def singularChainComplex (Y : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℂ) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj
    (ModuleCat.of ℂ ℂ)).obj Y

/-- The singular cochain complex `Hom_ℂ(C_•(Y; ℂ), ℂ)` of a topological space. -/
noncomputable def singularCochainComplex (Y : TopCat.{0}) :
    HomologicalComplex (ModuleCat.{0} ℂ) (ComplexShape.down ℕ).symm :=
  (dualFunctor.mapHomologicalComplex (ComplexShape.down ℕ).symm).obj
    (singularChainComplex Y).op

/-- The `k`-th singular cohomology `H^k(Y; ℂ)`. -/
noncomputable def singularCohomology (Y : Type) [TopologicalSpace Y] (k : ℕ) :
    ModuleCat.{0} ℂ :=
  (singularCochainComplex (TopCat.of Y)).homology k

/-- The induced map `f* : H^k(Z; ℂ) → H^k(Y; ℂ)` on singular cohomology. -/
noncomputable def singularCohomologyMap {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (k : ℕ) : singularCohomology Z k ⟶ singularCohomology Y k :=
  HomologicalComplex.homologyMap
    ((dualFunctor.mapHomologicalComplex (ComplexShape.down ℕ).symm).map
      ((HomologicalComplex.opFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ)).map
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj
          (ModuleCat.of ℂ ℂ)).map (TopCat.ofHom f)).op))) k

/-- Equivariant formality (Goresky--Kottwitz--MacPherson): the fiber restriction
`i* : H^k_{ℂˣ}(Y; ℂ) → H^k(Y; ℂ)` is surjective for every `k : ℕ`. -/
def IsEquivariantlyFormal (Y : Type) [TopologicalSpace Y] (α : ℂˣ → Y → Y) : Prop :=
  ∀ k : ℕ, Function.Surjective (singularCohomologyMap (fiberIncl Y α) k)

theorem main :
    ∀ (X : AffineCStarVariety) (m : ℕ),
      X.I.IsPrime →
      X.IsSmooth →
      0 < m →
      IsEquivariantlyFormal X.locus X.act →
      IsEquivariantlyFormal (fixedLocus X m) (fixedAct X m) := by
  sorry

end OMA.S_mo_319125
