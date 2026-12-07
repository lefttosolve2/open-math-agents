import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace OMA.S_mo_386527

/-- The real Hilbert space `L²([a, b])` with respect to restricted Lebesgue measure on a
compact interval `I = [a, b] ⊆ ℝ`. -/
abbrev IntervalL2 (a b : ℝ) : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc a b))

/-- The `k`-th Dirichlet eigenvalue `λ_k = ((k + 1) π / (b - a))²` (`k ≥ 0`) of `-Δ` on `[a, b]`. -/
noncomputable def dirichletEigenvalue (a b : ℝ) (k : ℕ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) * Real.pi / (b - a)) ^ 2

/-- The `k`-th `L²`-normalized Dirichlet eigenfunction
`x ↦ √(2 / (b - a)) sin((k + 1) π (x - a) / (b - a))` of `-Δ` on `[a, b]`. -/
noncomputable def dirichletEigenfun (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / (b - a)) *
    Real.sin ((((k + 1 : ℕ) : ℝ) * Real.pi * (x - a)) / (b - a))

/-- `e : ℕ → L²([a, b])` represents the orthonormal Dirichlet eigenbasis of `Δ` on `[a, b]`. -/
def IsDirichletEigenbasis (a b : ℝ) (e : ℕ → IntervalL2 a b) : Prop :=
  ∀ k : ℕ, ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Icc a b),
    e k x = dirichletEigenfun a b k x

/-- `V` is the bounded multiplication operator `(V u)(x) = α cos(x) u(x)` on `L²([a, b])`
for the potential `f_α(x) = α cos(x)`. -/
def IsCosineMultiplier (a b α : ℝ) (V : IntervalL2 a b →L[ℝ] IntervalL2 a b) : Prop :=
  ∀ u : IntervalL2 a b, ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Icc a b),
    V u x = α * Real.cos x * u x

/-- `T : ℝ → (L²([a, b]) →L[ℝ] L²([a, b]))` is the strongly continuous self-adjoint perturbed
Dirichlet heat semigroup `T_t(α) = e^{t (Δ + f_α)}` on `[0, ∞)`, satisfying `T_0 = 1`, the
semigroup law, symmetry, and the generator equation `d/dt ⟨e_k, T_t u⟩ = ⟨(Δ + f_α) e_k, T_t u⟩`
along every Dirichlet eigenmode. -/
def IsPerturbedHeatSemigroup (a b α : ℝ)
    (T : ℝ → IntervalL2 a b →L[ℝ] IntervalL2 a b) : Prop :=
  (∀ u : IntervalL2 a b, ContinuousOn (fun t : ℝ => T t u) (Set.Ici 0)) ∧
  T 0 = ContinuousLinearMap.id ℝ (IntervalL2 a b) ∧
  (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t)) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ u v : IntervalL2 a b,
    inner ℝ (T t u) v = inner ℝ u (T t v)) ∧
  ∀ (e : ℕ → IntervalL2 a b) (V : IntervalL2 a b →L[ℝ] IntervalL2 a b),
    IsDirichletEigenbasis a b e →
    IsCosineMultiplier a b α V →
    ∀ (t : ℝ), 0 ≤ t → ∀ (u : IntervalL2 a b) (k : ℕ),
      HasDerivWithinAt (fun s : ℝ => inner ℝ (e k) (T s u))
        (-dirichletEigenvalue a b k * inner ℝ (e k) (T t u) +
          inner ℝ (V (e k)) (T t u))
        (Set.Ici 0) t

/-- Membership `v ∈ Dom(S₁)` for the backward Dirichlet heat operator `S₁ = e^{-Δ}`,
characterized spectrally by `∑_k e^{2 λ_k} ⟨e_k, v⟩² < ∞`. -/
def InBackwardHeatDomain (a b : ℝ) (e : ℕ → IntervalL2 a b) (v : IntervalL2 a b) : Prop :=
  Summable (fun k : ℕ =>
    Real.exp (2 * dirichletEigenvalue a b k) * (inner ℝ (e k) v) ^ 2)

/-- The nonnegative bilinear form `⟨S₁ v, S₁ w⟩ = ∑_k e^{2 λ_k} ⟨e_k, v⟩ ⟨e_k, w⟩`
associated with `S₂ = e^{-2 Δ}`. -/
noncomputable def backwardHeatForm (a b : ℝ) (e : ℕ → IntervalL2 a b)
    (v w : IntervalL2 a b) : ℝ :=
  ∑' k : ℕ, Real.exp (2 * dirichletEigenvalue a b k) *
    inner ℝ (e k) v * inner ℝ (e k) w

/-- `R = (Z(α) + 1)⁻¹` is the bounded self-adjoint resolvent associated with the closed
nonnegative quadratic form `u ↦ ‖S₁ T₁(α) u‖²` of `Z(α) = T₁(α) S₂ T₁(α)` on `L²([a, b])`. -/
def IsRegularizedResolvent (a b : ℝ) (e : ℕ → IntervalL2 a b)
    (T₁ R : IntervalL2 a b →L[ℝ] IntervalL2 a b) : Prop :=
  (∀ f : IntervalL2 a b, InBackwardHeatDomain a b e (T₁ (R f))) ∧
  ∀ f v : IntervalL2 a b, InBackwardHeatDomain a b e (T₁ v) →
    inner ℝ (R f) v + backwardHeatForm a b e (T₁ (R f)) (T₁ v) = inner ℝ f v

/-- `Q(α) = (Z(α) - 1) / (Z(α) + 1) = 1 - 2 (Z(α) + 1)⁻¹` as a bounded operator on
`L²([a, b])`. -/
def IsRegularizedOperator (a b : ℝ)
    (T₁ Q : IntervalL2 a b →L[ℝ] IntervalL2 a b) : Prop :=
  ∀ e : ℕ → IntervalL2 a b, IsDirichletEigenbasis a b e →
    ∃ R : IntervalL2 a b →L[ℝ] IntervalL2 a b,
      IsRegularizedResolvent a b e T₁ R ∧
      Q = ContinuousLinearMap.id ℝ (IntervalL2 a b) - (2 : ℝ) • R

/-- For the Dirichlet Laplacian `Δ` on a compact interval `I = [a, b]` (`a < b`), backward heat
semigroup `S_t = e^{-t Δ}`, perturbed heat semigroup `T_t(α) = e^{t (Δ + f_α)}` with
`f_α(x) = α cos(x)`, and bounded operator `Q(α) = (Z(α) - 1) / (Z(α) + 1)` with
`Z(α) = T₁(α) S₂ T₁(α)`, does `lim_{α ↓ 0} Q(α) = 0` hold in the bounded-operator norm? -/
theorem main :
    ∀ a b : ℝ, a < b →
      ∀ (T : ℝ → ℝ → IntervalL2 a b →L[ℝ] IntervalL2 a b)
        (Q : ℝ → IntervalL2 a b →L[ℝ] IntervalL2 a b),
        (∀ α : ℝ, 0 < α → IsPerturbedHeatSemigroup a b α (T α)) →
        (∀ α : ℝ, 0 < α → IsRegularizedOperator a b (T α 1) (Q α)) →
        Filter.Tendsto Q (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

end OMA.S_mo_386527
