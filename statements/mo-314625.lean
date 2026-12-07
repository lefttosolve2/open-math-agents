import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.ContinuousMap.Basic

/-!
# MathOverflow 314625: Gelfand spectrum as a measure space

Source: https://mathoverflow.net/questions/314625
Author: R W (2018-11-06)

Given the unit interval `X = [0, 1]` equipped with Lebesgue probability measure `m`, let `A` be a
norm-closed (unital) subalgebra of the real Banach algebra `L^∞(X, m)`. Realizing the
complexification `A_ℂ` of `A` as the algebra `C(S, ℂ)` of continuous complex-valued functions on
its Gelfand spectrum `S`, integration against `m` induces a unique regular Borel probability
measure `μ` on `S`.

The question asks:
1. Under what condition on `A` are the completed probability measure spaces `(X, m)` and `(S, μ)`
   naturally isomorphic (preserving the integrals of functions from `A`) — and, in the author's
   comment clarification, under what condition are the Banach algebras `L^∞(X, m)` and `L^∞(S, μ)`
   isomorphic as Banach algebras sharing the common subalgebra `A`?
2. Is it enough to require that `A` separate points in `X`?

We formalize the complete answer on `X = [0, 1]`:
* Integration against `m` induces a unique regular Borel probability measure `μ` on the Gelfand
  spectrum `S` of `A_ℂ`.
* The Banach algebras `L^∞(X, m)` and `L^∞(S, μ)` are naturally isomorphic (sharing `A`) if and
  only if `A` is weak-* dense in `L^∞(X, m)`.
* The completed probability measure spaces `(X, m.completion)` and `(S, μ.completion)` are
  naturally isomorphic (modulo null sets, preserving the integrals of functions from `A`) if and
  only if `A` is both weak-* dense in `L^∞(X, m)` and locally norm-separable (for every `ε > 0`,
  there exists a measurable set `E ⊆ X` with `m Eᶜ ≤ ε` such that the restriction of `A` to `E`
  is norm-separable in `L^∞(X, m)`).
* Requiring `A` to separate points of `X` (even by continuous functions whose classes lie in `A`)
  is NOT sufficient for the completed measure spaces `(X, m.completion)` and `(S, μ.completion)`
  to be naturally isomorphic, whereas it IS sufficient for the Banach algebras `L^∞(X, m)` and
  `L^∞(S, μ)` to be naturally isomorphic.
-/

namespace OMA.S_mo_314625

open MeasureTheory

/-- The unit interval `X = [0, 1] ⊂ ℝ`. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- The Lebesgue probability measure `m` on `X = [0, 1]`. -/
noncomputable def unitMeasure : Measure UnitInterval :=
  Measure.comap Subtype.val volume

/-- A norm-closed unital real subalgebra `A` of `L^∞(X, m) = Lp ℝ ⊤ m` under pointwise a.e.
operations. -/
def IsClosedRealSubalgebra {X : Type*} [MeasurableSpace X] (m : Measure X)
    (A : Set (Lp ℝ ⊤ m)) : Prop :=
  IsClosed A ∧
  (∃ u ∈ A, ∀ᵐ x ∂m, u x = 1) ∧
  (∀ f ∈ A, ∀ g ∈ A, f + g ∈ A) ∧
  (∀ (c : ℝ), ∀ f ∈ A, c • f ∈ A) ∧
  (∀ f ∈ A, ∀ g ∈ A, ∃ h ∈ A, ∀ᵐ x ∂m, h x = f x * g x)

/-- The complexification `A_ℂ ⊆ L^∞(X, m; ℂ)` of `A`, consisting of classes `a + i b` with
`a, b ∈ A`. -/
def complexify {X : Type*} [MeasurableSpace X] (m : Measure X)
    (A : Set (Lp ℝ ⊤ m)) : Set (Lp ℂ ⊤ m) :=
  {h : Lp ℂ ⊤ m | ∃ a ∈ A, ∃ b ∈ A,
    ∀ᵐ x ∂m, h x = ((a x : ℝ) : ℂ) + Complex.I * ((b x : ℝ) : ℂ)}

/-- A Gelfand character on `complexify m A`: a continuous nonzero multiplicative `ℂ`-linear
functional `φ : complexify m A → ℂ`. -/
def IsGelfandCharacter {X : Type*} [MeasurableSpace X] (m : Measure X)
    (A : Set (Lp ℝ ⊤ m)) (φ : complexify m A → ℂ) : Prop :=
  Continuous φ ∧
  (∃ f : complexify m A, φ f ≠ 0) ∧
  (∀ f g s : complexify m A, s.1 = f.1 + g.1 → φ s = φ f + φ g) ∧
  (∀ (c : ℂ) (f s : complexify m A), s.1 = c • f.1 → φ s = c * φ f) ∧
  (∀ f g p : complexify m A, (∀ᵐ x ∂m, p.1 x = f.1 x * g.1 x) → φ p = φ f * φ g)

/-- The Gelfand spectrum `S` of `complexify m A`, carrying the weak-* (pointwise convergence)
topology inherited from `complexify m A → ℂ`. -/
abbrev GelfandSpectrum {X : Type*} [MeasurableSpace X] (m : Measure X)
    (A : Set (Lp ℝ ⊤ m)) : Type _ :=
  {φ : complexify m A → ℂ // IsGelfandCharacter m A φ}

/-- Canonical Borel `σ`-algebra on the Gelfand spectrum `S`. -/
noncomputable instance instMeasurableSpaceGelfandSpectrum {X : Type*} [MeasurableSpace X]
    (m : Measure X) (A : Set (Lp ℝ ⊤ m)) : MeasurableSpace (GelfandSpectrum m A) :=
  borel (GelfandSpectrum m A)

/-- A Borel measure `μ` on `S = GelfandSpectrum m A` is the measure induced by `m` if `μ` is a
regular Borel probability measure whose integral on every Gelfand transform `φ ↦ φ f` equals the
`m`-integral of `f`. -/
def IsInducedGelfandMeasure {X : Type*} [MeasurableSpace X] (m : Measure X)
    (A : Set (Lp ℝ ⊤ m)) (μ : Measure (GelfandSpectrum m A)) : Prop :=
  IsProbabilityMeasure μ ∧
  μ.Regular ∧
  ∀ f : complexify m A,
    ∫ φ : GelfandSpectrum m A, φ.1 f ∂μ = ∫ x : X, f.1 x ∂m

/-- The completed measure spaces `(X, m.completion)` and `(S, μ.completion)` are naturally
isomorphic (modulo null sets): there exist conull subsets `X₀ ⊆ X` and `S₀ ⊆ S` and a bijection
`e : X₀ ≃ S₀` identifying completion-measurable subsets, preserving the completed measures, and
preserving the set-integrals of all functions from `A`. -/
def AreNaturallyIsomorphicCompleted {X : Type*} [MeasurableSpace X] (m : Measure X)
    (A : Set (Lp ℝ ⊤ m)) (μ : Measure (GelfandSpectrum m A)) : Prop :=
  ∃ (X₀ : Set X) (S₀ : Set (GelfandSpectrum m A)) (e : X₀ ≃ S₀),
    m.completion X₀ᶜ = 0 ∧
    μ.completion S₀ᶜ = 0 ∧
    (∀ E : Set X₀,
      NullMeasurableSet (Subtype.val '' E) m ↔
        NullMeasurableSet (Subtype.val '' (e '' E)) μ) ∧
    (∀ E : Set X₀, NullMeasurableSet (Subtype.val '' E) m →
      m.completion (Subtype.val '' E) = μ.completion (Subtype.val '' (e '' E))) ∧
    (∀ (f : complexify m A) (E : Set X₀), NullMeasurableSet (Subtype.val '' E) m →
      ∫ x in Subtype.val '' E, f.1 x ∂m.completion =
        ∫ φ in Subtype.val '' (e '' E), φ.1 f ∂μ.completion)

/-- The real Banach algebras `L^∞(X, m)` and `L^∞(S, μ)` are naturally isomorphic with common
subalgebra `A`: there exists a surjective `ℝ`-linear isometry `Φ : Lp ℝ ⊤ m ≃ₗᵢ[ℝ] Lp ℝ ⊤ μ`
preserving unit and pointwise a.e. multiplication and mapping each `a ∈ A` to its Gelfand
transform in `L^∞(S, μ)`. -/
def AreNaturallyIsomorphicLinfty {X : Type*} [MeasurableSpace X] (m : Measure X)
    (A : Set (Lp ℝ ⊤ m)) (μ : Measure (GelfandSpectrum m A)) : Prop :=
  ∃ Φ : Lp ℝ ⊤ m ≃ₗᵢ[ℝ] Lp ℝ ⊤ μ,
    (∀ u : Lp ℝ ⊤ m, (∀ᵐ x ∂m, u x = 1) → ∀ᵐ φ ∂μ, Φ u φ = 1) ∧
    (∀ f g h : Lp ℝ ⊤ m, (∀ᵐ x ∂m, h x = f x * g x) →
      ∀ᵐ φ ∂μ, Φ h φ = Φ f φ * Φ g φ) ∧
    (∀ a ∈ A, ∀ f : complexify m A, (∀ᵐ x ∂m, f.1 x = ((a x : ℝ) : ℂ)) →
      ∀ᵐ φ ∂μ, ((Φ a φ : ℝ) : ℂ) = φ.1 f)

/-- `A` is weak-* dense in `L^∞(X, m)` with respect to the predual `L^1(X, m)`. -/
def IsWeakStarDense {X : Type*} [MeasurableSpace X] (m : Measure X)
    (A : Set (Lp ℝ ⊤ m)) : Prop :=
  ∀ g : Lp ℝ 1 m, (∀ a ∈ A, ∫ x : X, a x * g x ∂m = 0) → g = 0

/-- `A` is locally norm-separable in `L^∞(X, m)`: for every `ε > 0`, there is a measurable set
`E ⊆ X` with `m Eᶜ ≤ ε` on which the restricted family `{1_E · a | a ∈ A}` is norm-separable. -/
def IsLocallyNormSeparable {X : Type*} [MeasurableSpace X] (m : Measure X)
    (A : Set (Lp ℝ ⊤ m)) : Prop :=
  ∀ ε : ENNReal, 0 < ε →
    ∃ E : Set X, MeasurableSet E ∧ m Eᶜ ≤ ε ∧
      TopologicalSpace.IsSeparable
        {h : Lp ℝ ⊤ m | ∃ a ∈ A, ∀ᵐ x ∂m, h x = E.indicator a x}

/-- `A` separates points of `X` via continuous functions whose `L^∞(X, m)` classes lie in `A`. -/
def SeparatesPointsContinuously {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (m : Measure X) (A : Set (Lp ℝ ⊤ m)) : Prop :=
  ∀ x y : X, x ≠ y →
    ∃ f : C(X, ℝ), (∃ a ∈ A, ∀ᵐ z ∂m, a z = f z) ∧ f x ≠ f y

/-- Complete resolution of MathOverflow 314625 on `(X, m) = ([0, 1], unitMeasure)`: existence and
uniqueness of the induced Gelfand measure `μ`, exact characterizations of natural isomorphism for
both `L^∞` Banach algebras and completed measure spaces, and the contrast for point-separating
subalgebras (insufficient for completed measure-space isomorphism, sufficient for `L^∞`
Banach-algebra isomorphism). -/
theorem main :
    (∀ A : Set (Lp ℝ ⊤ unitMeasure), IsClosedRealSubalgebra unitMeasure A →
      ∃! μ, IsInducedGelfandMeasure unitMeasure A μ) ∧
    (∀ A : Set (Lp ℝ ⊤ unitMeasure), IsClosedRealSubalgebra unitMeasure A →
      ∀ μ, IsInducedGelfandMeasure unitMeasure A μ →
        (AreNaturallyIsomorphicLinfty unitMeasure A μ ↔ IsWeakStarDense unitMeasure A)) ∧
    (∀ A : Set (Lp ℝ ⊤ unitMeasure), IsClosedRealSubalgebra unitMeasure A →
      ∀ μ, IsInducedGelfandMeasure unitMeasure A μ →
        (AreNaturallyIsomorphicCompleted unitMeasure A μ ↔
          IsWeakStarDense unitMeasure A ∧ IsLocallyNormSeparable unitMeasure A)) ∧
    (¬ ∀ A : Set (Lp ℝ ⊤ unitMeasure),
        IsClosedRealSubalgebra unitMeasure A →
        SeparatesPointsContinuously unitMeasure A →
        ∀ μ, IsInducedGelfandMeasure unitMeasure A μ →
          AreNaturallyIsomorphicCompleted unitMeasure A μ) ∧
    (∀ A : Set (Lp ℝ ⊤ unitMeasure),
      IsClosedRealSubalgebra unitMeasure A →
      SeparatesPointsContinuously unitMeasure A →
      ∀ μ, IsInducedGelfandMeasure unitMeasure A μ →
        AreNaturallyIsomorphicLinfty unitMeasure A μ) := by
  sorry

end OMA.S_mo_314625
