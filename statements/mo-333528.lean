import Mathlib

/-!
# A cohomology associated to a vector field on a Riemannian manifold

Source: https://mathoverflow.net/questions/333528

Let `X` be a smooth vector field on a Riemannian manifold `(M, g)`, with metric-dual 1-form
`β(Y) = ⟨Y, X⟩_g`. We consider the subcomplex `{α ∈ Ω*(M) | dα = α ∧ β}` of the de Rham complex
`(Ω*(M), d)` (as well as the twisted differential `d_β α = dα - α ∧ β` when `dβ = 0`), and
resolve all four questions posed in MO 333528:

1. Well-definedness: `{α | dα = α ∧ β}` is always a subcomplex of `(Ω*(M), d)` even when `dβ ≠ 0`.
2. Finite-dimensionality: No — even on the compact torus `𝕋²` with a nowhere-vanishing vector
   field `X` and the flat metric, `H¹` of the subcomplex is infinite-dimensional.
3. Dependence on the Riemannian metric: Yes — on `𝕋²` with the same nowhere-vanishing vector field
   `X`, changing the metric changes `H¹` of the subcomplex from infinite-dimensional (with nonzero
   image in `H¹_dR(𝕋²)`) to `{0}` (zero image in `H¹_dR(𝕋²)`); and on `𝕋¹ = S¹` with the same
   vector field `X`, changing the metric (with `dβ = 0` in both cases) changes the twisted
   cohomology `H⁰_{d_β}` and `H¹_{d_β}` from nonzero to `{0}`.
4. Dynamical information: On any `(𝕋ⁿ, g)`, `H⁰` of the subcomplex is nonzero iff `X = 0`, and
   `C⁰ = {f | df = f β}` is nonzero only if `X` is a global `g`-gradient field (yielding a strict
   periodic Lyapunov potential `u = log |f|` and forbidding every non-constant periodic orbit of
   `X` independently of `g`).
5. Algebraic topology analogue: On simplicial cochains of the 2-simplex `Δ²` with the
   Alexander-Whitney cup product, `{α | δα = α ⌣ β}` fails to be a subcomplex because `β ⌣ β ≠ 0`;
   in any graded-commutative CDGA over `ℝ` (such as `Ω*(M)` or Sullivan's `A_PL`), it is always a
   subcomplex for every 1-cochain `β`.
-/

open scoped ContDiff BigOperators

namespace OMA.S_mo_333528

/-- Coordinate tangent space `ℝⁿ` of the smooth `n`-torus `𝕋ⁿ = ℝⁿ / (2πℤ)ⁿ`. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- `2πℤⁿ`-periodicity on `ℝⁿ`, identifying functions and forms on `𝕋ⁿ = ℝⁿ / (2πℤ)ⁿ`. -/
def IsPeriodic {n : ℕ} {α : Type*} (f : Vec n → α) : Prop :=
  ∀ (x : Vec n) (j : Fin n), f (x + Pi.single j (2 * Real.pi)) = f x

/-- Smooth vector fields on the compact `n`-torus `𝕋ⁿ`. -/
def TorusVectorField (n : ℕ) : Type :=
  { X : Vec n → Vec n // ContDiff ℝ ∞ X ∧ IsPeriodic X }

/-- Smooth Riemannian metrics on the compact `n`-torus `𝕋ⁿ`. -/
structure TorusMetric (n : ℕ) where
  g : Vec n → Vec n →L[ℝ] Vec n →L[ℝ] ℝ
  smooth : ContDiff ℝ ∞ g
  periodic : IsPeriodic g
  symm : ∀ x u v, g x u v = g x v u
  pos : ∀ x v, v ≠ 0 → 0 < g x v v

/-- The metric-dual 1-form `β(Y) = ⟨Y, X⟩_g` associated to a vector field `X` on `(𝕋ⁿ, g)`. -/
noncomputable def metricOneForm {n : ℕ} (M : TorusMetric n) (X : TorusVectorField n) (x : Vec n) :
    Vec n →L[ℝ] ℝ :=
  M.g x (X.1 x)

/-- Continuous alternating `k`-forms on `ℝⁿ`. -/
abbrev AltForm (n k : ℕ) : Type :=
  ContinuousAlternatingMap ℝ (Vec n) ℝ (Fin k)

/-- Smooth differential `k`-forms on the compact `n`-torus `𝕋ⁿ`. -/
def TorusForm (n k : ℕ) : Type :=
  { φ : Vec n → AltForm n k // ContDiff ℝ ∞ φ ∧ IsPeriodic φ }

/-- Exterior product `α ∧ β` of a `k`-form `α` with a 1-form `β`, matching Mathlib's `extDeriv`
normalization: `(α ∧ β)(v₀, ..., v_k) = ∑ i, (-1)^(k - i) α(removeNth i v) β(v_i)`. -/
noncomputable def wedgeOne {n k : ℕ} (α : AltForm n k) (β : Vec n →L[ℝ] ℝ) :
    AltForm n (k + 1) :=
  ((-1 : ℝ) ^ k) •
    ContinuousAlternatingMap.alternatizeUncurryFin (ContinuousLinearMap.smulRight β α)

/-- Membership in the subcomplex `C^k(𝕋ⁿ, g, X) = {φ ∈ Ω^k(𝕋ⁿ) | dφ = φ ∧ β}`. -/
def IsSubcomplexForm {n k : ℕ} (M : TorusMetric n) (X : TorusVectorField n)
    (φ : TorusForm n k) : Prop :=
  ∀ x, extDeriv φ.1 x = wedgeOne (φ.1 x) (metricOneForm M X x)

/-- Cocycles of the subcomplex `(C*(𝕋ⁿ, g, X), d)`: forms in `C^k` with `dφ = 0`. -/
def IsSubcomplexCocycle {n k : ℕ} (M : TorusMetric n) (X : TorusVectorField n)
    (φ : TorusForm n k) : Prop :=
  IsSubcomplexForm M X φ ∧ extDeriv φ.1 = 0

/-- Coboundaries of the subcomplex `(C*(𝕋ⁿ, g, X), d)` in degree `k + 1`. -/
def IsSubcomplexCoboundary {n k : ℕ} (M : TorusMetric n) (X : TorusVectorField n)
    (η : Vec n → AltForm n (k + 1)) : Prop :=
  ∃ α : TorusForm n k, IsSubcomplexForm M X α ∧ extDeriv α.1 = η

/-- Exactness in the ambient de Rham complex `(Ω*(𝕋ⁿ), d)` in degree `k + 1`. -/
def IsExactTorusForm {n k : ℕ} (η : Vec n → AltForm n (k + 1)) : Prop :=
  ∃ α : TorusForm n k, extDeriv α.1 = η

/-- Infinite-dimensionality of `H^{k+1}(C*(𝕋ⁿ, g, X), d)`: arbitrarily large finite families of
cocycles in `C^{k+1}` whose classes modulo `d(C^k)` are `ℝ`-linearly independent. -/
def HasInfiniteDimSubcomplexCohomology {n k : ℕ} (M : TorusMetric n) (X : TorusVectorField n) :
    Prop :=
  ∀ m : ℕ, ∃ φ : Fin m → TorusForm n (k + 1),
    (∀ i, IsSubcomplexCocycle M X (φ i)) ∧
    (∀ c : Fin m → ℝ,
      IsSubcomplexCoboundary M X (fun x => ∑ i, c i • (φ i).1 x) → ∀ i, c i = 0)

/-- Twisted differential `d_β α = dα - α ∧ β` on `Ω^k(𝕋ⁿ)`. -/
noncomputable def twistedDeriv {n k : ℕ} (M : TorusMetric n) (X : TorusVectorField n)
    (φ : TorusForm n k) (x : Vec n) : AltForm n (k + 1) :=
  extDeriv φ.1 x - wedgeOne (φ.1 x) (metricOneForm M X x)

/-- A smooth non-constant periodic integral curve of `X` on `𝕋ⁿ = ℝⁿ / (2πℤ)ⁿ`. -/
def HasNonconstantPeriodicOrbit {n : ℕ} (X : TorusVectorField n) : Prop :=
  ∃ (γ : ℝ → Vec n) (T : ℝ) (m : Fin n → ℤ),
    0 < T ∧ ContDiff ℝ ∞ γ ∧
    (∀ t, deriv γ t = X.1 (γ t)) ∧
    (∀ t, γ (t + T) = γ t + fun j => (m j : ℝ) * (2 * Real.pi)) ∧
    (∃ t₀, X.1 (γ t₀) ≠ 0)

/-- Scalar value of a smooth 0-form on `𝕋ⁿ`. -/
noncomputable def zeroFormVal {n : ℕ} (φ : TorusForm n 0) (x : Vec n) : ℝ :=
  φ.1 x Fin.elim0

/-- Order-preserving `k`-simplices in the standard 2-simplex `Δ²`. -/
def Simplex2 (k : ℕ) : Type :=
  { σ : Fin (k + 1) → Fin 3 // Monotone σ }

/-- Simplicial `k`-cochains on `Δ²` with real coefficients. -/
abbrev Cochain2 (k : ℕ) : Type := Simplex2 k → ℝ

/-- Face map `d_i` omitting vertex `i` from a `(k + 1)`-simplex in `Δ²`. -/
def face2 {k : ℕ} (i : Fin (k + 2)) (σ : Simplex2 (k + 1)) : Simplex2 k :=
  ⟨fun j => σ.1 (i.succAbove j), fun _ _ hab => σ.2 (i.succAbove_le_succAbove_iff.mpr hab)⟩

/-- Standard simplicial coboundary `δ : C^k(Δ²; ℝ) → C^{k+1}(Δ²; ℝ)`. -/
def simplicialCoboundary {k : ℕ} (α : Cochain2 k) (σ : Simplex2 (k + 1)) : ℝ :=
  ∑ i : Fin (k + 2), ((-1 : ℝ) ^ (i : ℕ)) * α (face2 i σ)

/-- Front `p`-face of a `(p + q)`-simplex in `Δ²`. -/
def frontFace2 {p q : ℕ} (σ : Simplex2 (p + q)) : Simplex2 p :=
  ⟨fun j => σ.1 (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right p q)) j),
    fun _ _ hab => σ.2 hab⟩

/-- Back `q`-face of a `(p + q)`-simplex in `Δ²`. -/
def backFace2 {p q : ℕ} (σ : Simplex2 (p + q)) : Simplex2 q :=
  ⟨fun j => σ.1 (Fin.natAdd p j),
    fun _ _ hab => σ.2 (Nat.add_le_add_left hab p)⟩

/-- Standard Alexander-Whitney cup product `⌣ : C^p(Δ²; ℝ) × C^q(Δ²; ℝ) → C^{p+q}(Δ²; ℝ)`. -/
def simplicialCup {p q : ℕ} (α : Cochain2 p) (β : Cochain2 q) (σ : Simplex2 (p + q)) : ℝ :=
  α (frontFace2 σ) * β (backFace2 σ)

/-- A graded-commutative differential graded `ℝ`-algebra (e.g. `Ω*(M)` or Sullivan's `A_PL`). -/
structure GradedCommDGA where
  A : ℕ → Type
  instAddCommGroup : ∀ k, AddCommGroup (A k)
  instModule : ∀ k, Module ℝ (A k)
  d : ∀ {k}, A k → A (k + 1)
  d_d : ∀ {k} (x : A k),
    letI := instAddCommGroup (k + 2)
    d (d x) = 0
  mul : ∀ {p q}, A p → A q → A (p + q)
  mul_assoc : ∀ {p q r} (x : A p) (y : A q) (z : A r),
    mul (mul x y) z = (Nat.add_assoc p q r).symm ▸ mul x (mul y z)
  mul_zero : ∀ {p q} (x : A p),
    letI := instAddCommGroup q
    letI := instAddCommGroup (p + q)
    @mul p q x 0 = 0
  mul_comm_graded : ∀ {p q} (x : A p) (y : A q),
    letI := instAddCommGroup (q + p)
    letI := instModule (q + p)
    mul x y = (Nat.add_comm q p) ▸ (((-1 : ℝ) ^ (p * q)) • mul y x)

/-- Complete resolution of MathOverflow 333528:
(1) `{α | dα = α ∧ β}` is unconditionally a subcomplex of `(Ω*(𝕋ⁿ), d)` for every `n, g, X`.
(2) Its cohomology need not be finite-dimensional, even on compact `𝕋²` with nowhere-vanishing `X`.
(3) Both the subcomplex cohomology `H¹(C*, d)` (together with its image in `H¹_dR(𝕋²)`) and the
    closed-`β` twisted cohomology `H*_{d_β}(𝕋¹)` depend nontrivially on the Riemannian metric `g`.
(4) `H⁰(C*, d) ≠ 0 ↔ X = 0`; and `C⁰(𝕋ⁿ, g, X) ≠ 0` forbids all non-constant periodic orbits of
    `X` (for every metric `g`) and forces `X` to be a global `g`-gradient field with smooth
    periodic Lyapunov potential `u = log |f|`.
(5) On simplicial cochains `C*(Δ²; ℝ)`, `{α | δα = α ⌣ β}` is not a subcomplex in general,
    whereas in every graded-commutative CDGA over `ℝ` it is always a subcomplex. -/
theorem main :
    (∀ (n k : ℕ) (M : TorusMetric n) (X : TorusVectorField n) (φ : TorusForm n k),
      IsSubcomplexForm M X φ →
      ∃ dφ : TorusForm n (k + 1), dφ.1 = extDeriv φ.1 ∧ IsSubcomplexForm M X dφ) ∧
    (∃ (X : TorusVectorField 2) (M₁ M₂ : TorusMetric 2),
      (∀ x, X.1 x ≠ 0) ∧
      HasInfiniteDimSubcomplexCohomology (k := 0) M₁ X ∧
      (∃ φ : TorusForm 2 1, IsSubcomplexCocycle M₁ X φ ∧ ¬ IsExactTorusForm φ.1) ∧
      (∀ φ : TorusForm 2 1, IsSubcomplexCocycle M₂ X φ → φ.1 = 0)) ∧
    (∃ (X : TorusVectorField 1) (M₁ M₂ : TorusMetric 1),
      (∃ f : TorusForm 1 0, f.1 ≠ 0 ∧ twistedDeriv M₁ X f = 0) ∧
      (∃ φ : TorusForm 1 1, ∀ h : TorusForm 1 0, twistedDeriv M₁ X h ≠ φ.1) ∧
      (∀ f : TorusForm 1 0, twistedDeriv M₂ X f = 0 → f.1 = 0) ∧
      (∀ φ : TorusForm 1 1, ∃ h : TorusForm 1 0, twistedDeriv M₂ X h = φ.1)) ∧
    (∀ (n : ℕ) (M : TorusMetric n) (X : TorusVectorField n),
      ((∃ φ : TorusForm n 0, IsSubcomplexCocycle M X φ ∧ φ.1 ≠ 0) ↔ X.1 = 0) ∧
      (HasNonconstantPeriodicOrbit X → ∀ f : TorusForm n 0, IsSubcomplexForm M X f → f.1 = 0) ∧
      (∀ f : TorusForm n 0, IsSubcomplexForm M X f → f.1 ≠ 0 →
        (∀ x, zeroFormVal f x ≠ 0) ∧
        let u : Vec n → ℝ := fun x => Real.log |zeroFormVal f x|
        ContDiff ℝ ∞ u ∧ IsPeriodic u ∧
        (∀ x v, fderiv ℝ u x v = M.g x (X.1 x) v) ∧
        (∀ (γ : ℝ → Vec n), (∀ t, HasDerivAt γ (X.1 (γ t)) t) →
          ∀ t, HasDerivAt (fun s => u (γ s)) (M.g (γ t) (X.1 (γ t)) (X.1 (γ t))) t))) ∧
    (∃ (β : Cochain2 1) (α : Cochain2 0),
      simplicialCoboundary α = simplicialCup α β ∧
      simplicialCoboundary (simplicialCoboundary α) ≠
        simplicialCup (simplicialCoboundary α) β) ∧
    (∀ (C : GradedCommDGA) (β : C.A 1) (k : ℕ) (α : C.A k),
      C.d α = C.mul α β → C.d (C.d α) = C.mul (C.d α) β) := by
  sorry

end OMA.S_mo_333528
