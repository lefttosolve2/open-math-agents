import Mathlib

/-!
# Lyapunov function: Lyapunov's second method for stability

Source: https://en.wikipedia.org/wiki/Lyapunov_function
Credit: @theopavlove

The source asks, in the article on Lyapunov functions: for what classes of ODEs describing
dynamical systems does Lyapunov's second method, in its classical and canonically generalized
forms, give necessary and sufficient conditions for the (asymptotic) stability of motion?

The article answers that "for certain classes of ODEs, the existence of Lyapunov functions is
a necessary and sufficient condition for stability", gives Lyapunov's sufficient conditions for
a stable, a locally asymptotically stable and a globally asymptotically stable equilibrium of
an autonomous system `ẋ = f x` with `f 0 = 0`, and records the converse, proved by Massera
(1949) for asymptotically stable equilibria. The class of systems for which both directions
hold is the class of autonomous systems with a continuous, locally Lipschitz right-hand side -
solutions are then unique, and Lyapunov's method is exactly necessary and sufficient. That is
the statement below.

Faithfulness notes. The source states everything on `ℝⁿ` with a neighbourhood of the origin and
characterizes a Lyapunov function infinitesimally, by `∇V · f ≤ 0` (strictly negative for the
asymptotic statements) together with `V 0 = 0`, `V > 0` off the origin and `V` of class `C¹` on
a neighbourhood of the origin; `IsLyapunovFunction` and `IsStrictLyapunovFunction` keep exactly
those conditions, `LyapunovStable` and `AsymptoticallyStable` are the usual `ε`-`δ` and
attraction definitions quantified over all solutions. Systems without uniqueness are excluded
on purpose: for those the converse fails in general (the source restricts to certain classes of
ODEs, and a merely continuous right-hand side does not define one).
-/

open Filter
open scoped Topology

namespace OMA.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability

/-- An autonomous ODE `ẋ = f x` on `ℝⁿ` with a continuous and locally Lipschitz right-hand
side (so solutions are unique) and an equilibrium at the origin. -/
structure AutonomousODE (n : ℕ) where
  /-- The right-hand side of the ODE. -/
  f : (Fin n → ℝ) → (Fin n → ℝ)
  continuous_f : Continuous f
  locallyLipschitz_f : ∀ x, ∃ K : NNReal, ∃ U : Set (Fin n → ℝ), U ∈ 𝓝 x ∧ LipschitzOnWith K f U
  /-- The origin is an equilibrium. -/
  equilibrium : f 0 = 0

/-- A solution curve of the ODE: a globally defined curve whose derivative at every time is the
vector field at the value of the curve. -/
def IsSolution {n : ℕ} (S : AutonomousODE n) (γ : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ t : ℝ, HasDerivAt γ (S.f (γ t)) t

/-- The equilibrium at the origin is Lyapunov stable: every solution that starts close enough
stays close to the origin for all later times. -/
def LyapunovStable {n : ℕ} (S : AutonomousODE n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ γ : ℝ → (Fin n → ℝ), IsSolution S γ → ‖γ 0‖ < δ →
      ∀ t : ℝ, 0 ≤ t → ‖γ t‖ < ε

/-- The origin attracts the solutions that start close enough to it. -/
def Attracting {n : ℕ} (S : AutonomousODE n) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ γ : ℝ → (Fin n → ℝ), IsSolution S γ → ‖γ 0‖ < δ → Tendsto γ Filter.atTop (𝓝 0)

/-- The equilibrium at the origin is asymptotically stable: Lyapunov stable and attracting. -/
def AsymptoticallyStable {n : ℕ} (S : AutonomousODE n) : Prop :=
  LyapunovStable S ∧ Attracting S

/-- A Lyapunov function for the equilibrium at the origin, with the conditions of the source: of
class `C¹`, zero at the origin, strictly positive on a punctured neighbourhood of the origin,
and `∇V · f ≤ 0` on a neighbourhood of the origin. -/
def IsLyapunovFunction {n : ℕ} (S : AutonomousODE n) (V : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 V ∧ V 0 = 0 ∧
    (∃ U : Set (Fin n → ℝ), U ∈ 𝓝 0 ∧ ∀ x ∈ U, x ≠ 0 → 0 < V x) ∧
    ∃ U : Set (Fin n → ℝ), U ∈ 𝓝 0 ∧ ∀ x ∈ U, (fderiv ℝ V x) (S.f x) ≤ 0

/-- A strict Lyapunov function: `∇V · f < 0` at every point of a punctured neighbourhood of the
origin, the condition the source attaches to the asymptotic statements. -/
def IsStrictLyapunovFunction {n : ℕ} (S : AutonomousODE n) (V : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 V ∧ V 0 = 0 ∧
    (∃ U : Set (Fin n → ℝ), U ∈ 𝓝 0 ∧ ∀ x ∈ U, x ≠ 0 → 0 < V x) ∧
    ∃ U : Set (Fin n → ℝ), U ∈ 𝓝 0 ∧ ∀ x ∈ U, x ≠ 0 → (fderiv ℝ V x) (S.f x) < 0

/-- Lyapunov's second method for a continuous, locally Lipschitz autonomous ODE on `ℝⁿ` with an
equilibrium at the origin is a necessary and sufficient condition: the origin is Lyapunov
stable if and only if a Lyapunov function exists, and asymptotically stable if and only if a
strict Lyapunov function exists. The sufficiency direction is Lyapunov's direct method, the
necessity direction is the converse of Massera for asymptotically stable equilibria. -/
theorem main :
    ∀ (n : ℕ) (S : AutonomousODE n),
      (LyapunovStable S ↔ ∃ V : (Fin n → ℝ) → ℝ, IsLyapunovFunction S V) ∧
        (AsymptoticallyStable S ↔ ∃ V : (Fin n → ℝ) → ℝ, IsStrictLyapunovFunction S V) := by
  sorry

end OMA.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability
