import Mathlib

/-!
# Suppose that two cohomologous forms agree on every restriction. Do they agree?

Source: https://mathoverflow.net/questions/334732

Let `η` and `ω` be two closed real `(1, 1)`-forms on `ℂ^m × Y`, where `Y` is a compact
Kähler manifold with vanishing first Chern class (a Calabi-Yau manifold). Suppose that for
every `z ∈ ℂ^m`, the restrictions `η|_{ {z} × Y }` and `ω|_{ {z} × Y }` agree, and that
`[ω] = [η]` in `H²(ℂ^m × Y)`. Does it follow that there exists a holomorphic automorphism
`T ∈ Aut(ℂ^m × Y)` such that `T^* ω = η`, or `T^* ω` and `η` are `√(-1) ∂∂̄`-cohomologous?
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_334732

/-- Local-chart representation of a real differential `1`-form on a manifold `M` modeled on
a normed space `E`. -/
abbrev ChartOneForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] : Type _ :=
  OpenPartialHomeomorph M E → E → E →L[ℝ] ℝ

/-- Local-chart representation of a real differential `2`-form on a manifold `M` modeled on
a normed space `E`. -/
abbrev ChartTwoForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] : Type _ :=
  OpenPartialHomeomorph M E → E → E →L[ℝ] E →L[ℝ] ℝ

/-- A smooth real `1`-form on `(M, A)`: smooth on each chart target and transforming by the
transition Jacobian on chart overlaps. -/
def IsSmoothOneForm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] (A : Set (OpenPartialHomeomorph M E))
    (β : ChartOneForm E M) : Prop :=
  (∀ e ∈ A, ContDiffOn ℝ ∞ (β e) e.target) ∧
    ∀ e₁ ∈ A, ∀ e₂ ∈ A, ∀ x ∈ e₁.source ∩ e₂.source, ∀ v : E,
      β e₁ (e₁ x) v = β e₂ (e₂ x) (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x) v)

/-- A smooth real `2`-form on `(M, A)`: smooth and alternating on each chart target, and
transforming by the transition Jacobian on chart overlaps. -/
def IsSmoothTwoForm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] (A : Set (OpenPartialHomeomorph M E))
    (α : ChartTwoForm E M) : Prop :=
  (∀ e ∈ A, ContDiffOn ℝ ∞ (α e) e.target) ∧
    (∀ e ∈ A, ∀ u ∈ e.target, ∀ v : E, α e u v v = 0) ∧
    ∀ e₁ ∈ A, ∀ e₂ ∈ A, ∀ x ∈ e₁.source ∩ e₂.source, ∀ v w : E,
      α e₁ (e₁ x) v w =
        α e₂ (e₂ x) (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x) v) (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x) w)

/-- Equality of differential `2`-forms on all charts of `A`. -/
def TwoFormEq {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] (A : Set (OpenPartialHomeomorph M E))
    (α₁ α₂ : ChartTwoForm E M) : Prop :=
  ∀ e ∈ A, ∀ u ∈ e.target, α₁ e u = α₂ e u

/-- Exterior derivative relation `α = dβ` from smooth `1`-forms to smooth `2`-forms. -/
def IsExtDeriv1 {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] (A : Set (OpenPartialHomeomorph M E))
    (β : ChartOneForm E M) (α : ChartTwoForm E M) : Prop :=
  IsSmoothOneForm A β ∧ IsSmoothTwoForm A α ∧
    ∀ e ∈ A, ∀ u ∈ e.target, ∀ v w : E,
      α e u v w = fderiv ℝ (β e) u v w - fderiv ℝ (β e) u w v

/-- A smooth real `2`-form `α` is closed (`dα = 0`). -/
def IsClosedTwoForm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] (A : Set (OpenPartialHomeomorph M E))
    (α : ChartTwoForm E M) : Prop :=
  IsSmoothTwoForm A α ∧
    ∀ e ∈ A, ∀ u ∈ e.target, ∀ v₁ v₂ v₃ : E,
      fderiv ℝ (α e) u v₁ v₂ v₃ + fderiv ℝ (α e) u v₂ v₃ v₁ +
        fderiv ℝ (α e) u v₃ v₁ v₂ = 0

/-- A smooth closed real `(1, 1)`-form on a complex manifold: closed and `J`-invariant. -/
def IsClosedReal11Form {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] (A : Set (OpenPartialHomeomorph M E))
    (α : ChartTwoForm E M) : Prop :=
  IsClosedTwoForm A α ∧
    ∀ e ∈ A, ∀ u ∈ e.target, ∀ v w : E,
      α e u (Complex.I • v) (Complex.I • w) = α e u v w

/-- Two closed `2`-forms represent the same de Rham cohomology class in `H²(M; ℝ)`. -/
def AreDeRhamCohomologous {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] (A : Set (OpenPartialHomeomorph M E))
    (ω₀ η₀ : ChartTwoForm E M) : Prop :=
  ∃ β : ChartOneForm E M, IsExtDeriv1 A β (fun e u => ω₀ e u - η₀ e u)

/-- The `1`-form `d^c φ = i (∂̄ - ∂) φ` of a real-valued function `φ`, satisfying
`(d^c φ)(v) = -dφ(J v)` and `d(d^c φ) = 2 √(-1) ∂∂̄ φ`. -/
noncomputable def dcForm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] (φ : M → ℝ) : ChartOneForm E M :=
  fun e u =>
    -(fderiv ℝ (φ ∘ e.symm) u).comp
      ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ)

/-- A real `2`-form `γ` equals `√(-1) ∂∂̄ φ = (1 / 2) d(d^c φ)` for a smooth real-valued
potential `φ` (equivalently, since `γ` is real, for a smooth complex-valued potential). -/
def IsIDdbarExact {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] (A : Set (OpenPartialHomeomorph M E))
    (γ : ChartTwoForm E M) : Prop :=
  ∃ φ : M → ℝ, (∀ e ∈ A, ContDiffOn ℝ ∞ (φ ∘ e.symm) e.target) ∧
    IsExtDeriv1 A (dcForm φ) (fun e u => (2 : ℝ) • γ e u)

/-- `fα` is the pullback `f^* α` of a `2`-form `α` along a map `f : M₁ → M₂`. -/
def IsPullbackTwoForm {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace M₁] [TopologicalSpace M₂]
    (A₁ : Set (OpenPartialHomeomorph M₁ E₁))
    (A₂ : Set (OpenPartialHomeomorph M₂ E₂))
    (f : M₁ → M₂) (α : ChartTwoForm E₂ M₂) (fα : ChartTwoForm E₁ M₁) : Prop :=
  IsSmoothTwoForm A₁ fα ∧
    ∀ e₁ ∈ A₁, ∀ e₂ ∈ A₂, ∀ x ∈ e₁.source, f x ∈ e₂.source → ∀ v w : E₁,
      fα e₁ (e₁ x) v w =
        α e₂ (e₂ (f x)) (fderiv ℝ (e₂ ∘ f ∘ e₁.symm) (e₁ x) v)
          (fderiv ℝ (e₂ ∘ f ∘ e₁.symm) (e₁ x) w)

/-- A Kähler form on a complex `n`-manifold `(Y, A)`: a closed real `(1, 1)`-form with
strictly positive associated Hermitian metric `g(v, v) = ω_Y(v, J v) > 0` for `v ≠ 0`. -/
def IsKahlerForm {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (A : Set (OpenPartialHomeomorph Y (Fin n → ℂ)))
    (ωY : ChartTwoForm (Fin n → ℂ) Y) : Prop :=
  IsClosedReal11Form A ωY ∧
    ∀ e ∈ A, ∀ u ∈ e.target, ∀ v : Fin n → ℂ, v ≠ 0 → 0 < ωY e u v (Complex.I • v)

/-- Local Hermitian metric matrix `h_{j k̄}` of a Kähler form `ω_Y = i ∑ h_{j k̄} dz_j ∧ dz̄_k`. -/
noncomputable def kahlerHermMatrix {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (ωY : ChartTwoForm (Fin n → ℂ) Y) (e : OpenPartialHomeomorph Y (Fin n → ℂ))
    (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k =>
    (2⁻¹ : ℂ) * ((ωY e u (Pi.single j 1) (Pi.single k Complex.I) : ℂ) -
      Complex.I * (ωY e u (Pi.single j 1) (Pi.single k 1) : ℂ))

/-- Local `1`-form `d^c log det(h_{j k̄})` in chart `e`. -/
noncomputable def localDcLogDet {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (ωY : ChartTwoForm (Fin n → ℂ) Y) (e : OpenPartialHomeomorph Y (Fin n → ℂ))
    (u : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] ℝ :=
  -(fderiv ℝ (fun u' => Real.log ((kahlerHermMatrix ωY e u').det.re)) u).comp
    ((Complex.I • ContinuousLinearMap.id ℂ (Fin n → ℂ)).restrictScalars ℝ)

/-- The Ricci form `ρ = -√(-1) ∂∂̄ log det(h_{j k̄})` of a Kähler form `ω_Y`, representing
`2π c₁(Y)` in `H²(Y; ℝ)`. -/
def IsRicciForm {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (A : Set (OpenPartialHomeomorph Y (Fin n → ℂ)))
    (ωY ρ : ChartTwoForm (Fin n → ℂ) Y) : Prop :=
  IsClosedReal11Form A ρ ∧
    ∀ e ∈ A, ∀ u ∈ e.target, ∀ v w : Fin n → ℂ,
      (2 : ℝ) * ρ e u v w =
        -(fderiv ℝ (localDcLogDet ωY e) u v w - fderiv ℝ (localDcLogDet ωY e) u w v)

/-- A compact connected `n`-dimensional Kähler manifold `Y` with vanishing first Chern class
(`c₁(Y) = 0` in `H²(Y; ℝ)`, i.e. a compact Calabi-Yau manifold). -/
def IsCompactCalabiYau (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] : Prop :=
  T2Space Y ∧ SecondCountableTopology Y ∧ CompactSpace Y ∧ ConnectedSpace Y ∧
    IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ∞ Y ∧
    ∃ ωY ρ : ChartTwoForm (Fin n → ℂ) Y,
      IsKahlerForm (atlas (Fin n → ℂ) Y) ωY ∧
      IsRicciForm (atlas (Fin n → ℂ) Y) ωY ρ ∧
      ∃ β : ChartOneForm (Fin n → ℂ) Y, IsExtDeriv1 (atlas (Fin n → ℂ) Y) β ρ

/-- Product holomorphic atlas on `ℂ^m × Y` induced by the holomorphic atlas on `Y`. -/
def prodAtlas (m n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] :
    Set (OpenPartialHomeomorph ((Fin m → ℂ) × Y) ((Fin m → ℂ) × (Fin n → ℂ))) :=
  {pe | ∃ e ∈ atlas (Fin n → ℂ) Y, pe = (OpenPartialHomeomorph.refl (Fin m → ℂ)).prod e}

/-- A holomorphic map between complex manifolds given by holomorphic atlases. -/
def IsHolomorphicMap {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [TopologicalSpace M₁] [TopologicalSpace M₂]
    (A₁ : Set (OpenPartialHomeomorph M₁ E₁))
    (A₂ : Set (OpenPartialHomeomorph M₂ E₂)) (f : M₁ → M₂) : Prop :=
  Continuous f ∧ ∀ e₁ ∈ A₁, ∀ e₂ ∈ A₂,
    ContDiffOn ℂ ∞ (e₂ ∘ f ∘ e₁.symm)
      (e₁.target ∩ e₁.symm ⁻¹' (e₁.source ∩ f ⁻¹' e₂.source))

/-- A holomorphic automorphism `T ∈ Aut(M)` (a biholomorphic self-equivalence). -/
def IsHolomorphicAut {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] (A : Set (OpenPartialHomeomorph M E)) (T : M ≃ M) : Prop :=
  IsHolomorphicMap A A T ∧ IsHolomorphicMap A A T.symm

theorem main :
    ∀ (m n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y],
      IsCompactCalabiYau n Y →
      ∀ ω₀ η₀ : ChartTwoForm ((Fin m → ℂ) × (Fin n → ℂ)) ((Fin m → ℂ) × Y),
        IsClosedReal11Form (prodAtlas m n Y) ω₀ →
        IsClosedReal11Form (prodAtlas m n Y) η₀ →
        (∀ z : Fin m → ℂ, ∀ ηz ωz : ChartTwoForm (Fin n → ℂ) Y,
          IsPullbackTwoForm (atlas (Fin n → ℂ) Y) (prodAtlas m n Y)
            (fun y => (z, y)) η₀ ηz →
          IsPullbackTwoForm (atlas (Fin n → ℂ) Y) (prodAtlas m n Y)
            (fun y => (z, y)) ω₀ ωz →
          TwoFormEq (atlas (Fin n → ℂ) Y) ηz ωz) →
        AreDeRhamCohomologous (prodAtlas m n Y) ω₀ η₀ →
        ∃ (T : ((Fin m → ℂ) × Y) ≃ ((Fin m → ℂ) × Y))
          (Tω : ChartTwoForm ((Fin m → ℂ) × (Fin n → ℂ)) ((Fin m → ℂ) × Y)),
          IsHolomorphicAut (prodAtlas m n Y) T ∧
          IsPullbackTwoForm (prodAtlas m n Y) (prodAtlas m n Y) T ω₀ Tω ∧
          (TwoFormEq (prodAtlas m n Y) Tω η₀ ∨
            IsIDdbarExact (prodAtlas m n Y) (fun e u => Tω e u - η₀ e u)) := by
  sorry

end OMA.S_mo_334732
