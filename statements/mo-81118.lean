import Mathlib

/-!
# A trilinear forms question about representations of real linear group

Let `n ≥ 2` and `m ≥ 0`, let `π₁` and `π₂` be irreducible generic unitary representations of
`GL_n(ℝ)` with smooth Whittaker models `V₁ = W(π₁, ψ)` and `V₂ = W(π₂, ψ̄)` (for a nondegenerate
unitary character `ψ` of the standard upper-triangular unipotent subgroup `N`), and let `E_m` be
the space of complex homogeneous polynomials of degree `m` on `ℝ^n` with `(g · P)(x) = P(x g)`
and `e = (0, ..., 0, 1) ∈ ℝ^n`. Let `Z` be the center of `GL_n(ℝ)` and `dg` a nonzero right
`GL_n(ℝ)`-invariant Radon measure on `Z N \ GL_n(ℝ)`.

Suppose there exists a nontrivial continuous complex trilinear form `L : V₁ × V₂ × E_m → ℂ`
such that `L(g · W₁, g · W₂, g · P) = |det g|^{-s₀} L(W₁, W₂, P)` for some `s₀ ∈ ℂ` and all
`g ∈ GL_n(ℝ)`, `W₁ ∈ V₁`, `W₂ ∈ V₂`, `P ∈ E_m`. This file asks whether the integral

`∫_{Z N \ GL_n(ℝ)} W₁(g) W₂(g) P(e g) |det g|^{s₀} dg`

is necessarily absolutely convergent for all `W₁ ∈ V₁`, `W₂ ∈ V₂`, and `P ∈ E_m`.

*Reference:* <https://mathoverflow.net/questions/81118>
-/

namespace OMA.S_mo_81118

open scoped Matrix Matrix.Norms.Frobenius
open MeasureTheory Matrix

/-- The real general linear group `GL_n(ℝ)`. -/
abbrev GLR (n : ℕ) : Type := Matrix.GeneralLinearGroup (Fin n) ℝ

/-- The center `Z` of `GL_n(ℝ)`. -/
def centerSubgroup (n : ℕ) : Subgroup (GLR n) :=
  Subgroup.center (GLR n)

/-- Membership in the standard maximal unipotent subgroup `N ⊆ GL_n(ℝ)` of upper-triangular
matrices with `1`s on the diagonal. -/
def IsUpperUnipotent {n : ℕ} (g : GLR n) : Prop :=
  (∀ i : Fin n, g.1 i i = 1) ∧ ∀ i j : Fin n, j < i → g.1 i j = 0

/-- The subset `Z N ⊆ GL_n(ℝ)` of products `z u` with `z ∈ Z` and `u ∈ N`. -/
def znSet (n : ℕ) : Set (GLR n) :=
  {g | ∃ z u : GLR n, z ∈ centerSubgroup n ∧ IsUpperUnipotent u ∧ g = z * u}

/-- The left-coset relation `g₁ ~ g₂ ↔ ∃ h ∈ Z N, g₁ = h g₂` defining `Z N \ GL_n(ℝ)`. -/
def znRel (n : ℕ) : GLR n → GLR n → Prop :=
  fun g₁ g₂ => ∃ h ∈ znSet n, g₁ = h * g₂

/-- The homogeneous quotient space `Z N \ GL_n(ℝ)` with its quotient topology. -/
abbrev ZNQuot (n : ℕ) : Type := Quot (znRel n)

/-- Canonical projection `GL_n(ℝ) → Z N \ GL_n(ℝ)`. -/
def mkZN {n : ℕ} (g : GLR n) : ZNQuot n :=
  Quot.mk (znRel n) g

/-- A nonzero locally finite right-`GL_n(ℝ)`-invariant Borel measure `dg` on `Z N \ GL_n(ℝ)`. -/
def IsRightInvariantQuotMeasure {n : ℕ} (μ : @Measure (ZNQuot n) (borel (ZNQuot n))) : Prop :=
  let _ : MeasurableSpace (ZNQuot n) := borel (ZNQuot n)
  μ ≠ 0 ∧
  IsFiniteMeasureOnCompacts μ ∧
  ∀ h : GLR n, ∀ r : ZNQuot n → ZNQuot n,
    (∀ g : GLR n, r (mkZN g) = mkZN (g * h)) → Measure.map r μ = μ

/-- A nondegenerate unitary character `ψ` of the standard maximal unipotent subgroup `N`,
`ψ(u) = exp(2π i ∑_{k+1 < n} c_k u_{k, k+1})` with `c_k ∈ ℝ \ {0}`. -/
def IsGenericUnipotentChar {n : ℕ} (ψ : GLR n → ℂ) : Prop :=
  ∃ c : {k : Fin n // k.1 + 1 < n} → ℝ,
    (∀ k, c k ≠ 0) ∧
    ∀ u : GLR n, IsUpperUnipotent u →
      ψ u = Complex.exp (2 * Real.pi * Complex.I *
        ∑ k : {k : Fin n // k.1 + 1 < n}, ((c k * u.1 k.1 ⟨k.1 + 1, k.2⟩ : ℝ) : ℂ))

/-- A strongly continuous topologically irreducible unitary representation of `GL_n(ℝ)` on a
complex Hilbert space `H`. -/
structure IrredUnitaryRep (n : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- Unitary action of `GL_n(ℝ)` on `H`. -/
  act : GLR n → H →ₗᵢ[ℂ] H
  /-- Identity acts trivially. -/
  act_one : act 1 = LinearIsometry.id
  /-- Multiplicativity `π(g₁ g₂) = π(g₁) ∘ π(g₂)`. -/
  act_mul : ∀ g₁ g₂ : GLR n, act (g₁ * g₂) = (act g₁).comp (act g₂)
  /-- Strong continuity of all orbit maps `g ↦ π(g) v`. -/
  continuous_orbit : ∀ v : H, Continuous (fun g : GLR n => act g v)
  /-- Nonzero representation space. -/
  nontrivial : Nontrivial H
  /-- Topological irreducibility: no proper nonzero closed invariant subspace exists. -/
  irreducible : ∀ S : Submodule ℂ H, IsClosed (S : Set H) →
    (∀ g : GLR n, ∀ v ∈ S, act g v ∈ S) → S = ⊥ ∨ S = ⊤

/-- A vector `v ∈ H` is smooth (`v ∈ H^∞`) if its orbit map `g ↦ π(g) v` extends to a `C^∞` map
on the open set `{M ∈ Mat_n(ℝ) | IsUnit M.det}`. -/
def IsSmoothVector {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : IrredUnitaryRep n H) (v : H) : Prop :=
  ∃ Φ : Matrix (Fin n) (Fin n) ℝ → H,
    ContDiffOn ℝ (⊤ : ℕ∞) Φ {M | IsUnit M.det} ∧ ∀ g : GLR n, Φ g.1 = π.act g v

/-- Infinitesimal Lie-algebra action `dπ(X) v = (d/dt)|_{t=0} π(exp(t X)) v` for `X ∈ 𝔤𝔩_n(ℝ)`. -/
noncomputable def lieAct {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : IrredUnitaryRep n H) (X : Matrix (Fin n) (Fin n) ℝ) (v : H) : H :=
  open Classical in
  deriv (fun t : ℝ =>
    if h : IsUnit (NormedSpace.exp (t • X)).det then
      π.act (Matrix.GeneralLinearGroup.mk'' (NormedSpace.exp (t • X)) h) v
    else 0) 0

/-- Iterated Lie-algebra action `dπ(X₁) ⋯ dπ(X_r) v` for a finite list of elements of `𝔤𝔩_n(ℝ)`. -/
noncomputable def iterLieAct {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : IrredUnitaryRep n H) :
    List (Matrix (Fin n) (Fin n) ℝ) → H → H
  | [], v => v
  | X :: L, v => lieAct π X (iterLieAct π L v)

/-- The canonical smooth Fréchet topology on `H^∞`, generated by the seminorms
`v ↦ ‖dπ(X₁) ⋯ dπ(X_r) v‖_H` over all finite lists in `𝔤𝔩_n(ℝ)`. -/
noncomputable abbrev smoothTopology {n : ℕ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : IrredUnitaryRep n H) (V : Submodule ℂ H) :
    TopologicalSpace V :=
  ⨅ L : List (Matrix (Fin n) (Fin n) ℝ),
    TopologicalSpace.induced (fun v : V => iterLieAct π L v.1) inferInstance

/-- Data realizing the smooth Whittaker model `W(π, ψ)` of an irreducible generic unitary
representation `π` of `GL_n(ℝ)` via a nonzero continuous Whittaker functional `Λ : H^∞ → ℂ`. -/
structure SmoothWhittakerModel {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : IrredUnitaryRep n H) (ψ : GLR n → ℂ) where
  /-- The subspace `H^∞` of all smooth vectors of `π`. -/
  smoothSub : Submodule ℂ H
  /-- Exact characterization `v ∈ smoothSub ↔ IsSmoothVector π v`. -/
  mem_smoothSub : ∀ v : H, v ∈ smoothSub ↔ IsSmoothVector π v
  /-- The Whittaker functional `Λ : H^∞ →ₗ[ℂ] ℂ`. -/
  whittakerFunc : smoothSub →ₗ[ℂ] ℂ
  /-- Nontriviality of `Λ` (witnessing genericity of `π`). -/
  whittakerFunc_ne_zero : whittakerFunc ≠ 0
  /-- Continuity of `Λ` with respect to the smooth Fréchet topology on `H^∞`. -/
  continuous_whittakerFunc : @Continuous smoothSub ℂ (smoothTopology π smoothSub) _ whittakerFunc
  /-- `N`-equivariance `Λ(π(u) v) = ψ(u) Λ(v)` for all `u ∈ N` and `v ∈ H^∞`. -/
  whittakerFunc_unipotent : ∀ (u : GLR n), IsUpperUnipotent u →
    ∀ (v w : smoothSub), w.1 = π.act u v.1 → whittakerFunc w = ψ u * whittakerFunc v

/-- The Whittaker function `W_v : GL_n(ℝ) → ℂ` attached to `v ∈ H^∞`, `W_v(g) = Λ(π(g) v)`. -/
noncomputable def whittakerFn {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : IrredUnitaryRep n H} {ψ : GLR n → ℂ}
    (M : SmoothWhittakerModel π ψ) (v : M.smoothSub) (g : GLR n) : ℂ :=
  open Classical in
  if h : π.act g v.1 ∈ M.smoothSub then M.whittakerFunc ⟨π.act g v.1, h⟩ else 0

/-- Right-translation action `(g · W)(h) = W(h g)` of `GL_n(ℝ)` on functions `GL_n(ℝ) → ℂ`. -/
def rightTransGL {n : ℕ} (g : GLR n) (W : GLR n → ℂ) : GLR n → ℂ :=
  fun h => W (h * g)

/-- The Whittaker model subspace `V = W(π, ψ) ⊆ (GL_n(ℝ) → ℂ)` equipped with the smooth Fréchet
topology transported from `H^∞` via `v ↦ W_v`. -/
structure WhittakerSpace {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : IrredUnitaryRep n H} {ψ : GLR n → ℂ}
    (M : SmoothWhittakerModel π ψ) where
  /-- The underlying complex vector space of Whittaker functions `{W_v | v ∈ H^∞}`. -/
  space : Submodule ℂ (GLR n → ℂ)
  /-- Exact membership `W ∈ space ↔ ∃ v ∈ H^∞, W = W_v`. -/
  mem_space : ∀ W : GLR n → ℂ, W ∈ space ↔ ∃ v : M.smoothSub, whittakerFn M v = W

/-- Smooth Fréchet topology on `V = W(π, ψ)` coinduced by the Whittaker realization `v ↦ W_v`. -/
noncomputable abbrev whittakerTopology {n : ℕ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : IrredUnitaryRep n H} {ψ : GLR n → ℂ}
    {M : SmoothWhittakerModel π ψ} (V : WhittakerSpace M) : TopologicalSpace V.space :=
  TopologicalSpace.coinduced
    (fun v : M.smoothSub => (⟨whittakerFn M v, (V.mem_space _).mpr ⟨v, rfl⟩⟩ : V.space))
    (smoothTopology π M.smoothSub)

/-- The space `E_m` of complex homogeneous polynomials of degree `m` on `ℝ^n`. -/
def homogPolySub (n m : ℕ) : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin n) ℂ m

/-- Evaluation of a polynomial `P ∈ ℂ[x_1, ..., x_n]` on a real row vector `x ∈ ℝ^n`. -/
noncomputable def evalRealVec {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : Fin n → ℝ) : ℂ :=
  MvPolynomial.eval (fun i => (x i : ℂ)) P

/-- Left `GL_n(ℝ)`-action `(g · P)(x) = P(x g)` on polynomials via right row-vector multiplication
`x ↦ x g`. -/
noncomputable def actPoly {n : ℕ} (g : GLR n) (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j : Fin n => ∑ i : Fin n, MvPolynomial.C (g.1 i j : ℂ) * MvPolynomial.X i) P

/-- The standard basis row vector `e = (0, ..., 0, 1) ∈ ℝ^n`. -/
def lastBasisVec (n : ℕ) : Fin n → ℝ :=
  fun i => if i.1 + 1 = n then 1 else 0

/-- Standard Hausdorff vector-space topology on the finite-dimensional space `E_m`, induced by
polynomial evaluation on `ℝ^n`. -/
noncomputable abbrev homogPolyTopology (n m : ℕ) : TopologicalSpace (homogPolySub n m) :=
  TopologicalSpace.induced
    (fun P : homogPolySub n m => fun x : Fin n → ℝ => evalRealVec P.1 x) inferInstance

/-- A nontrivial continuous complex trilinear form `L : V₁ × V₂ × E_m → ℂ` satisfying
`L(g · W₁, g · W₂, g · P) = |det g|^{-s₀} L(W₁, W₂, P)` for all `g ∈ GL_n(ℝ)`, `W₁ ∈ V₁`,
`W₂ ∈ V₂`, and `P ∈ E_m`. -/
def IsEquivariantTrilinear {n m : ℕ}
    {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : IrredUnitaryRep n H₁} {π₂ : IrredUnitaryRep n H₂} {ψ₁ ψ₂ : GLR n → ℂ}
    {M₁ : SmoothWhittakerModel π₁ ψ₁} {M₂ : SmoothWhittakerModel π₂ ψ₂}
    (V₁ : WhittakerSpace M₁) (V₂ : WhittakerSpace M₂) (s₀ : ℂ)
    (L : V₁.space →ₗ[ℂ] V₂.space →ₗ[ℂ] homogPolySub n m →ₗ[ℂ] ℂ) : Prop :=
  (∃ W₁ W₂ P, L W₁ W₂ P ≠ 0) ∧
  (let _ : TopologicalSpace V₁.space := whittakerTopology V₁
   let _ : TopologicalSpace V₂.space := whittakerTopology V₂
   let _ : TopologicalSpace (homogPolySub n m) := homogPolyTopology n m
   Continuous (fun p : V₁.space × V₂.space × homogPolySub n m => L p.1 p.2.1 p.2.2)) ∧
  (∀ (g : GLR n) (W₁ W₁' : V₁.space) (W₂ W₂' : V₂.space) (P P' : homogPolySub n m),
    W₁'.1 = rightTransGL g W₁.1 → W₂'.1 = rightTransGL g W₂.1 → P'.1 = actPoly g P.1 →
    L W₁' W₂' P' = ((|g.1.det| : ℝ) : ℂ) ^ (-s₀) * L W₁ W₂ P)


/-- Does the existence of a nontrivial continuous `GL_n(ℝ)`-equivariant trilinear form on
`V₁ × V₂ × E_m` of degree `-s₀` imply absolute convergence of the Rankin–Selberg integral
`∫_{Z N \ GL_n(ℝ)} W₁(g) W₂(g) P(e g) |det g|^{s₀} dg` for all `W₁ ∈ V₁`, `W₂ ∈ V₂`, and
`P ∈ E_m`? -/
theorem main :
    ∀ (n m : ℕ), 2 ≤ n →
    ∀ (H₁ H₂ : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
      [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
      (π₁ : IrredUnitaryRep n H₁) (π₂ : IrredUnitaryRep n H₂)
      (ψ : GLR n → ℂ), IsGenericUnipotentChar ψ →
    ∀ (M₁ : SmoothWhittakerModel π₁ ψ) (M₂ : SmoothWhittakerModel π₂ (fun u => star (ψ u)))
      (V₁ : WhittakerSpace M₁) (V₂ : WhittakerSpace M₂)
      (s₀ : ℂ) (L : V₁.space →ₗ[ℂ] V₂.space →ₗ[ℂ] homogPolySub n m →ₗ[ℂ] ℂ),
      IsEquivariantTrilinear V₁ V₂ s₀ L →
    ∀ (μ : @Measure (ZNQuot n) (borel (ZNQuot n))), IsRightInvariantQuotMeasure μ →
    ∀ (W₁ : V₁.space) (W₂ : V₂.space) (P : homogPolySub n m),
      let _ : MeasurableSpace (ZNQuot n) := borel (ZNQuot n)
      ∃ F : ZNQuot n → ℂ,
        (∀ g : GLR n, F (mkZN g) =
          W₁.1 g * W₂.1 g *
            evalRealVec P.1 (lastBasisVec n ᵥ* g.1) * ((|g.1.det| : ℝ) : ℂ) ^ s₀) ∧
        Integrable F μ := by
  sorry

end OMA.S_mo_81118
