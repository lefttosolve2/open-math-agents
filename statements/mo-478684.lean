import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Small deviation asymptotics for sub-Gaussian diffusions in Dirichlet spaces

Source: https://mathoverflow.net/questions/478684

The reference measure, strongly local regular Dirichlet form, its $L^2$ semigroup and
heat kernel, and an associated Hunt family are all quantified. Time tends to zero
from above, and the open bounded set $U$ is fixed. The exit time is the infimum of
the times spent outside $U$, with the cemetery state outside $U$. The theorem
gives exactly the admissible constants in the displayed limit at each $x \in U$.
Consequently a nonempty $U$ admits no positive constant common to all its points.
-/

namespace OMA.S_mo_478684

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-- The real Hilbert space of square-integrable functions. -/
abbrev L2 {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ

/-- The form norm of a symmetric nonnegative form. -/
noncomputable def formNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : Submodule ℝ (L2 μ)} (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) (f : D) : ℝ :=
  Real.sqrt (‖(f : L2 μ)‖ ^ 2 + E f f)

/-- The support of an $L^2$ function, defined using almost-everywhere equality. -/
def essentialSupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (f : L2 μ) : Set X :=
  {x | ¬ ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ᵐ y ∂μ.restrict V, f y = 0}

/-- The axioms for a strongly local regular symmetric Dirichlet form. -/
structure IsStronglyLocalRegularDirichletForm {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (D : Submodule ℝ (L2 μ))
    (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) : Prop where
  denseDomain : Dense (D : Set (L2 μ))
  symmetric : ∀ f g, E f g = E g f
  nonnegative : ∀ f, 0 ≤ E f f
  closedForm : ∀ f : ℕ → D,
    (∀ δ > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → formNorm E (f m - f n) < δ) →
      ∃ g : D, Tendsto (fun n => formNorm E (f n - g)) atTop (𝓝 0)
  markovian : ∀ f : D, ∃ g : D,
    (∀ᵐ x ∂μ, (g : L2 μ) x = min (max ((f : L2 μ) x) 0) 1) ∧ E g g ≤ E f f
  formCore : ∀ (f : D) (δ : ℝ), 0 < δ → ∃ (g : D) (h : X → ℝ),
    Continuous h ∧ HasCompactSupport h ∧ (∀ᵐ x ∂μ, (g : L2 μ) x = h x) ∧
      formNorm E (g - f) < δ
  uniformCore : ∀ (h : X → ℝ), Continuous h → HasCompactSupport h →
    ∀ δ > 0, ∃ (g : D) (k : X → ℝ),
      Continuous k ∧ HasCompactSupport k ∧ (∀ᵐ x ∂μ, (g : L2 μ) x = k x) ∧
        ∀ x, |k x - h x| < δ
  stronglyLocal : ∀ f g : D, IsCompact (essentialSupport (f : L2 μ)) →
    IsCompact (essentialSupport (g : L2 μ)) →
    (∃ (V : Set X) (c : ℝ), IsOpen V ∧ essentialSupport (f : L2 μ) ⊆ V ∧
      ∀ᵐ x ∂μ.restrict V, (g : L2 μ) x = c) → E f g = 0

/-- The real $L^2$ pairing. -/
noncomputable def l2Pairing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : L2 μ) : ℝ :=
  ∫ x, f x * g x ∂μ

/-- The form is recovered from its symmetric contraction semigroup by the difference
quotients of the quadratic form. -/
structure IsFormSemigroup {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (D : Submodule ℝ (L2 μ)) (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ)
    (S : ℝ≥0 → L2 μ →L[ℝ] L2 μ) : Prop where
  identity : ∀ f, S 0 f = f
  addition : ∀ s t f, S (s + t) f = S s (S t f)
  contractive : ∀ t f, ‖S t f‖ ≤ ‖f‖
  symmetric : ∀ t f g, l2Pairing (S t f) g = l2Pairing f (S t g)
  stronglyContinuous : ∀ f, Continuous (fun t => S t f)
  domain : ∀ f : L2 μ, f ∈ D ↔ ∃ q : ℝ,
    Tendsto (fun t : ℝ≥0 => l2Pairing (f - S t f) f / (t : ℝ)) (𝓝[>] 0) (𝓝 q)
  energy : ∀ f : D,
    Tendsto (fun t : ℝ≥0 => l2Pairing ((f : L2 μ) - S t f) f / (t : ℝ))
      (𝓝[>] 0) (𝓝 (E f f))

/-- An extended nonnegative stopping time for a filtration indexed by finite times. -/
def IsPathStoppingTime {Ω : Type*} (F : ℝ≥0 → MeasurableSpace Ω)
    (T : Ω → ℝ≥0∞) : Prop :=
  ∀ t : ℝ≥0, MeasurableSet[F t] {ω | T ω ≤ (t : ℝ≥0∞)}

/-- The events measurable at a stopping time. -/
def IsStoppingEvent {Ω : Type*} [MeasurableSpace Ω] (F : ℝ≥0 → MeasurableSpace Ω)
    (T : Ω → ℝ≥0∞) (B : Set Ω) : Prop :=
  MeasurableSet B ∧ ∀ t : ℝ≥0, MeasurableSet[F t] (B ∩ {ω | T ω ≤ (t : ℝ≥0∞)})

/-- The path laws and the finite-time filtration of a Hunt process. The time
$\infty$ is sent to the cemetery point, and the laws include the absorbing law
started at the cemetery point. -/
structure HuntFamily {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace Ω]
    [MeasurableSpace (OnePoint X)] (P : OnePoint X → Measure Ω)
    (Z : ℝ≥0∞ → Ω → OnePoint X) (F : OnePoint X → ℝ≥0 → MeasurableSpace Ω) :
    Prop where
  probability : ∀ x, IsProbabilityMeasure (P x)
  measurableTransitions : ∀ (t : ℝ≥0) (A : Set (OnePoint X)), MeasurableSet A →
    Measurable (fun x => P x {ω | Z t ω ∈ A})
  filtrationMonotone : ∀ x, Monotone (F x)
  filtrationLe : ∀ x t, F x t ≤ ‹MeasurableSpace Ω›
  rightContinuousFiltration : ∀ x (t : ℝ≥0), (⨅ s : Ioi t, F x s.1) ≤ F x t
  adapted : ∀ (x : OnePoint X) (t : ℝ≥0), Measurable[(F x) t] (Z t)
  startsAt : ∀ x, ∀ᵐ ω ∂P x, Z 0 ω = x
  absorbed : ∀ x, ∀ᵐ ω ∂P x,
    Z ⊤ ω = OnePoint.infty ∧
      ∀ s t, s ≤ t → Z s ω = OnePoint.infty → Z t ω = OnePoint.infty
  rightContinuous : ∀ x, ∀ᵐ ω ∂P x, ∀ t : ℝ≥0,
    ContinuousWithinAt (fun s : ℝ≥0 => Z s ω) (Ici t) t
  stoppedAdapted : ∀ (x : OnePoint X) (T : Ω → ℝ≥0∞), IsPathStoppingTime (F x) T →
    ∀ A : Set (OnePoint X), MeasurableSet A → IsStoppingEvent (F x) T {ω | Z (T ω) ω ∈ A}
  strongMarkov : ∀ (x : OnePoint X) (T : Ω → ℝ≥0∞), IsPathStoppingTime (F x) T →
    ∀ (s : ℝ≥0) (A : Set (OnePoint X)), MeasurableSet A →
    ∀ B : Set Ω, IsStoppingEvent (F x) T B →
      P x (B ∩ {ω | T ω < ⊤ ∧ Z (T ω + (s : ℝ≥0∞)) ω ∈ A}) =
        ∫⁻ ω in B ∩ {ω | T ω < ⊤}, P (Z (T ω) ω) {ω' | Z s ω' ∈ A} ∂P x
  quasiLeftContinuous : ∀ (x : OnePoint X) (T : ℕ → Ω → ℝ≥0∞) (L : Ω → ℝ≥0∞),
    (∀ n, IsPathStoppingTime (F x) (T n)) → IsPathStoppingTime (F x) L →
    (∀ᵐ ω ∂P x, Monotone (fun n => T n ω) ∧ (⨆ n, T n ω) = L ω) →
    ∀ᵐ ω ∂P x, L ω < ⊤ → Tendsto (fun n => Z (T n ω) ω) atTop (𝓝 (Z (L ω) ω))

/-- The heat kernel represents both the form semigroup and the transition law of
an associated process, up to reference-measure null sets. -/
structure IsAssociatedHeatKernel {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Ω] (μ : Measure X) (S : ℝ≥0 → L2 μ →L[ℝ] L2 μ)
    (P : OnePoint X → Measure Ω) (Z : ℝ≥0∞ → Ω → OnePoint X)
    (p : ℝ≥0 → X → X → ℝ) : Prop where
  measurableKernel : ∀ t > 0, Measurable (fun z : X × X => p t z.1 z.2)
  representsSemigroup : ∀ (t : ℝ≥0), 0 < t → ∀ f : L2 μ, ∀ᵐ x ∂μ,
    Integrable (fun y => p t x y * f y) μ ∧
      (S t f) x = ∫ y, p t x y * f y ∂μ
  representsTransitions : ∀ (t : ℝ≥0), 0 < t → ∀ A : Set X, MeasurableSet A →
    ∀ᵐ (x : X) ∂μ, P (x : OnePoint X) {ω | Z t ω ∈ (fun y : X => (y : OnePoint X)) '' A} =
      ∫⁻ y in A, ENNReal.ofReal (p t x y) ∂μ

/-- The two-sided sub-Gaussian bounds with a positive nonincreasing profile.
The inputs to the profile are nonnegative by positivity of the constants and time. -/
def SubGaussianBounds {X : Type*} [MetricSpace X] (p : ℝ≥0 → X → X → ℝ)
    (α β : ℝ) (Φ : ℝ≥0 → ℝ) : Prop :=
  0 < α ∧ 1 < β ∧ Continuous Φ ∧ Antitone Φ ∧ (∀ r, 0 < Φ r) ∧
  ∃ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
    ∀ (t : ℝ≥0), 0 < t → ∀ x y : X,
      c₁ * (t : ℝ) ^ (-α / β) *
          Φ (Real.toNNReal (c₂ * dist x y / (t : ℝ) ^ (1 / β))) ≤ p t x y ∧
      p t x y ≤ c₃ * (t : ℝ) ^ (-α / β) *
          Φ (Real.toNNReal (c₄ * dist x y / (t : ℝ) ^ (1 / β)))

/-- The first exit time, allowing the value $\infty$. -/
noncomputable def exitTime {X Ω : Type*} (Z : ℝ≥0∞ → Ω → OnePoint X) (U : Set X)
    (ω : Ω) : ℝ≥0∞ :=
  sInf {t | Z t ω ∉ (fun y : X => (y : OnePoint X)) '' U}

theorem main :
    ∀ {X Ω : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
      [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
      (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
      (D : Submodule ℝ (L2 μ)) (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ)
      (S : ℝ≥0 → L2 μ →L[ℝ] L2 μ)
      (P : OnePoint X → Measure Ω) (Z : ℝ≥0∞ → Ω → OnePoint X)
      (F : OnePoint X → ℝ≥0 → MeasurableSpace Ω)
      (p : ℝ≥0 → X → X → ℝ) (α β : ℝ) (Φ : ℝ≥0 → ℝ) (U : Set X),
    IsStronglyLocalRegularDirichletForm D E →
    IsFormSemigroup D E S →
    HuntFamily P Z F →
    IsAssociatedHeatKernel μ S P Z p →
    SubGaussianBounds p α β Φ →
    IsOpen U → Bornology.IsBounded U →
    ∀ x ∈ U, ∀ C : ℝ,
      Tendsto (fun ε : ℝ => ε ^ β *
        Real.log ((P (x : OnePoint X)) {ω | ENNReal.ofReal (ε ^ β) < exitTime Z U ω}).toReal)
        (𝓝[>] 0) (𝓝 (-C)) ↔ C = 0 := by sorry

end OMA.S_mo_478684
