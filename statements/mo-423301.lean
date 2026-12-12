import Mathlib

/-!
# Very weak Fokker–Planck solutions on the absorbing half-line

Source: https://mathoverflow.net/questions/423301
Credit: @treybeathard-jpg

The diffusion coefficient `a` is σ²/2. The source's bounded C² tests vanish
at the absorbing boundary and need not be compactly supported. The two
integrals in the iterated weak identity are finite Lebesgue integrals.
The identity is required for every fixed nonnegative time, and uniqueness
is equality almost everywhere in space at every such time.

Under the source's bounded Lipschitz and uniform ellipticity assumptions
there is no additional mass hypothesis. For the adjoint argument we state
the classical backward Dirichlet theorem and the extension to moving
tests explicitly. A classical solution that also satisfies the integrated
identity represents the unique density. The counterexample uses a
normalized killed heat profile and compact bumps, with their input
properties explicit in `PerturbationData`. This answers the regularity
question by distinguishing the Lipschitz baseline from stronger spatial
coefficient regularity, since the question gives no ordered class in
which to seek a weakest regularity assumption.
-/

namespace OMA.S_mo_423301
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ContDiff

noncomputable def spatial : Measure ℝ := volume.restrict (Ioi 0)

def Test (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Ici 0) ∧ f 0 = 0 ∧
    ∃ C : ℝ, ∀ x > 0, |f x| ≤ C ∧ |deriv f x| ≤ C ∧ |deriv (deriv f) x| ≤ C

noncomputable def act (a b : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (s x : ℝ) : ℝ :=
  b s x * deriv f x + a s x * deriv (deriv f) x

def Weak (a b : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ) (p : ℝ → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry p) ∧ (∀ t ≥ 0, ∀ x > 0, 0 ≤ p t x) ∧
    ∀ t ≥ 0, ∀ f, Test f →
      Integrable (fun x => f x * p t x) spatial ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 t), Integrable (fun x => act a b f s x * p s x) spatial) ∧
      IntegrableOn (fun s => ∫ x, act a b f s x * p s x ∂spatial) (Ioc 0 t) ∧
      (∫ x, f x * p t x ∂spatial) - (∫ x, f x * ρ x ∂spatial) =
        ∫ s in Ioc 0 t, ∫ x, act a b f s x * p s x ∂spatial

/-- A space-compact, time-dependent test, with the regularity used in time partitioning. -/
structure MovingTest (T : ℝ) (v w : ℝ → ℝ → ℝ) : Prop where
  test : ∀ s ∈ Icc 0 T, Test (v s)
  timeDerivative : ∀ s ∈ Icc 0 T, ∀ x ≥ 0,
    HasDerivWithinAt (fun r => v r x) (w s x) (Icc 0 T) s
  contTime : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Ici 0)
  contSpace : ContinuousOn (fun z : ℝ × ℝ => deriv (v z.1) z.2) (Icc 0 T ×ˢ Ici 0)
  contSpace2 : ContinuousOn (fun z : ℝ × ℝ => deriv (deriv (v z.1)) z.2) (Icc 0 T ×ˢ Ici 0)
  vanishTime : ∀ s ∈ Icc 0 T, w s 0 = 0
  support : ∃ R : ℝ, ∀ s ∈ Icc 0 T, ∀ x > R, v s x = 0 ∧ w s x = 0

/-- The classical backward Dirichlet theorem, used with compact spatial cutoffs. -/
def BackwardTests (a b : ℝ → ℝ → ℝ) : Prop :=
  ∀ T > 0, ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 0 →
    ∀ ε > 0, ∃ v w : ℝ → ℝ → ℝ, MovingTest T v w ∧ v T = g ∧
      ∀ s ∈ Ioc 0 T, ∀ x > 0, |w s x + act a b (v s) s x| ≤ ε

/-- Extension of fixed tests to moving tests by a time partition. -/
def MovingFormula (a b : ℝ → ℝ → ℝ) : Prop :=
  ∀ (ρ : ℝ → ℝ) (p : ℝ → ℝ → ℝ), Integrable ρ spatial → Weak a b ρ p →
    (∀ s ≥ 0, Integrable (p s) spatial ∧ (∫ x, p s x ∂spatial) ≤ 1) →
    ∀ T > 0, ∀ v w : ℝ → ℝ → ℝ, MovingTest T v w →
      (∫ x, v T x * p T x ∂spatial) - (∫ x, v 0 x * ρ x ∂spatial) =
        ∫ s in Ioc 0 T, ∫ x, (w s x + act a b (v s) s x) * p s x ∂spatial

/-- Data for a killed heat profile and two bumps. All the conditions below are
satisfied by the Gaussian heat profile and compact bumps described in the proof. -/
structure PerturbationData where
  q : ℝ → ℝ → ℝ
  k : ℝ → ℝ
  φ : ℝ → ℝ
  ψ : ℝ → ℝ
  weak : Weak (fun _ _ => 1 / 2) (fun _ _ => 0) (q 0) q
  normalized : Integrable (q 0) spatial ∧ (∫ x, q 0 x ∂spatial) = 1
  positive : ∀ t ≥ 0, ∀ x > 0, 0 < q t x
  boundary : ∀ t ≥ 0, q t 0 = 0
  qCont : ∀ t ≥ 0, ContinuousOn (q t) (Ici 0)
  qDiff : DifferentiableAt ℝ (q 1) 1
  kSmooth : ContDiff ℝ 1 k
  kZero : k 0 = 0
  kPos : 0 < k 1
  kSupp : ∀ t ∉ Ioo 0 2, k t = 0 ∧ deriv k t = 0
  phiCont : Continuous φ
  psiCont : Continuous ψ
  phiSupp : ∀ x ∉ Ioo (1 / 2) (3 / 2), φ x = 0 ∧ ψ x = 0
  phiInt : Integrable φ spatial
  psiInt : Integrable ψ spatial
  phiSmooth : ContDiff ℝ 2 φ
  phiTSupp : tsupport φ ⊆ Ioo (1 / 2) (3 / 2)
  psiFormula : ψ = deriv (deriv φ)
  cusp : ψ =ᶠ[𝓝 1] fun x => 6 * |x - 1|
  fluxLip : ∀ δ : ℝ, ∃ KP KQ : ℝ≥0,
    LipschitzOnWith KP (fun z : ℝ × ℝ => q z.1 z.2 + δ * k z.1 * ψ z.2)
      (Icc 0 2 ×ˢ Icc (1 / 2) (3 / 2)) ∧
    LipschitzOnWith KQ (fun z : ℝ × ℝ => q z.1 z.2 / 2 + δ * deriv k z.1 * φ z.2)
      (Icc 0 2 ×ˢ Icc (1 / 2) (3 / 2))
  smallScale : ∃ δ m M : ℝ, 0 < δ ∧ 0 < m ∧ 0 ≤ M ∧
    ∀ t ∈ Icc 0 2, ∀ x ∈ Icc (1 / 2) (3 / 2),
      m ≤ q t x ∧ |δ * k t * ψ x| ≤ m / 4 ∧
      |2 * δ * deriv k t * φ x| ≤ m / 4 ∧ q t x ≤ M

/-- The regularity a classical solution would imply on every positive-time slice. -/
def HasClassicalDensity (p : ℝ → ℝ → ℝ) : Prop :=
  ∃ u : ℝ → ℝ → ℝ, (∀ t > 0, p t =ᵐ[spatial] u t) ∧
    ∀ t > 0, ∀ x > 0, DifferentiableAt ℝ (u t) x

/-- These are the bounded, Lipschitz and uniformly elliptic coefficients in
the question. Here `a = σ² / 2`. Lipschitz bounds may depend on the time strip. -/
structure Coefficients (a b : ℝ → ℝ → ℝ) : Prop where
  bounds : ∃ α A B : ℝ, 0 < α ∧ 0 ≤ B ∧
    ∀ t ≥ 0, ∀ x ≥ 0, α ≤ a t x ∧ a t x ≤ A ∧ 0 ≤ b t x ∧ b t x ≤ B
  lip : ∀ T ≥ 0, ∃ KA KB : ℝ≥0,
    LipschitzOnWith KA (Function.uncurry a) (Icc 0 T ×ˢ Ici 0) ∧
    LipschitzOnWith KB (Function.uncurry b) (Icc 0 T ×ˢ Ici 0)

/-- A classical solution with continuous initial and lateral traces. The displayed
equation uses the derivatives of the diffusion flux and the drift flux. -/
def ClassicalSolution (a b : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ) (p : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry p) (Ici 0 ×ˢ Ici 0) ∧
  (∀ x ≥ 0, p 0 x = ρ x) ∧ (∀ t ≥ 0, p t 0 = 0) ∧
  ∀ t > 0, ∀ x > 0,
    DifferentiableAt ℝ (fun s => p s x) t ∧ ContDiffAt ℝ 2 (p t) x ∧
    ContDiffAt ℝ 2 (fun y => a t y * p t y) x ∧
    DifferentiableAt ℝ (fun y => b t y * p t y) x ∧
    deriv (fun s => p s x) t =
      deriv (deriv (fun y => a t y * p t y)) x - deriv (fun y => b t y * p t y) x

/-- No additional mass restriction is needed for uniqueness for the stated test
class. The backward solvability and moving-test facts are stated separately.
Whenever a classical solution is admissible for the very weak formulation, it
represents the unique weak density. Bounded Lipschitz coefficients by
themselves do not give a classical representative. -/
def Answer : Prop :=
  (∀ (a b : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ),
    Coefficients a b → Integrable ρ spatial → (∀ x > 0, 0 ≤ ρ x) →
    (∫ x, ρ x ∂spatial) = 1 →
    (∀ p, Weak a b ρ p → ∀ t ≥ 0, (∫⁻ x, ENNReal.ofReal (p t x) ∂spatial) ≤ 1) ∧
    (BackwardTests a b → MovingFormula a b →
      ∀ p q, Weak a b ρ p → Weak a b ρ q → ∀ t ≥ 0, p t =ᵐ[spatial] q t)) ∧
  (PerturbationData →
    ∃ (a b : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ) (p : ℝ → ℝ → ℝ),
      Coefficients a b ∧ Integrable ρ spatial ∧ (∀ x > 0, 0 ≤ ρ x) ∧
      (∫ x, ρ x ∂spatial) = 1 ∧ Weak a b ρ p ∧ p 0 = ρ ∧
      (∀ t ≥ 0, p t 0 = 0) ∧ ¬ HasClassicalDensity p ∧
      ¬ ∃ u, ClassicalSolution a b ρ u ∧ ∀ t > 0, p t =ᵐ[spatial] u t)

theorem main : Answer := by
  sorry

end OMA.S_mo_423301
