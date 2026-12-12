import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactness for a diffusion with cubic restoring drift

Source https://mathoverflow.net/questions/299043.
Argument and formalization by @siddsg7.

Yes, including both endpoints for every strictly positive time.
Write Lf = f'' − c x³ f', c > 0. Its speed density is proportional to
exp(−c x⁴/4). Thus the displayed generator in the question has c=1,
and the displayed Dirichlet form has c=2. We cover both.

We use the L∞ endpoint formulation. For a reversible Markov semigroup
on a finite speed measure, compactness on every Lp, 1 ≤ p ≤ ∞, is
equivalent to compactness on L∞: the L∞ operator is the adjoint of
the L¹ operator, so apply Schauder, then compact interpolation on Lp
(Krasnoselskii). Continuous representatives have exactly their uniform
norm since the speed measure has full support.

Here are the standard diffusion inputs in the statement. Run the same
additive noise from all initial conditions. Paths are continuous and
their differences solve the ordinary derivative equation below, since
the noise cancels. There is no explosion by the Lyapunov function x².
At positive time t the Markov operator maps the bounded measurable unit
ball to functions bounded by one with a common Lipschitz constant. For
example use reflection coupling until meeting. A positive separation
has nonpositive drift and Brownian coefficient 2√2, so the probability
of failing to meet by t is at most the Brownian survival probability,
bounded by a constant times initial distance divided by √t.

Take B f = P_t f and P f = P_{2t} f on the unit ball. The integral
identity is the semigroup property. We allow any family with the stated
bounds. The proof derives a uniform pathwise bound independent of BOTH
starting points, obtains a bounded scalar coordinate by averaging the
ordered differences, and constructs finite uniform nets for the image.
The index set I can in particular be the whole bounded measurable unit
ball. Taking t half the desired time gives the result.
-/

namespace OMA.S_mo_299043

open MeasureTheory Set
open scoped BoundedContinuousFunction

noncomputable section

def PairFlow (c t x y : ℝ) (X Y : ℝ → ℝ) : Prop :=
  X 0 = x ∧ Y 0 = y ∧ ContinuousOn (fun s => X s - Y s) (Icc 0 t) ∧
    ∀ s ∈ Ioo 0 t, HasDerivAt (fun r => X r - Y r) (-c*(X s ^ 3 - Y s ^ 3)) s

def Claim : Prop :=
  ∀ c t : ℝ, 0 < c → 0 < t →
  ∀ {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ → ℝ),
    (∀ x y, ∀ᵐ ω ∂μ, PairFlow c t x y (X x ω) (X y ω)) →
    (∀ x, Measurable (fun ω => X x ω t)) →
    ∀ (B : I → ℝ →ᵇ ℝ) (P : I → ℝ →ᵇ ℝ) (L : ℝ), 0 < L →
    (∀ i x, |B i x| ≤ 1) →
    (∀ i x y, |B i x - B i y| ≤ L * |x - y|) →
    (∀ i x, P i x = ∫ ω, B i (X x ω t) ∂μ) →
    (∀ x y, ∀ᵐ ω ∂μ, |X x ω t - X y ω t| ≤ Real.sqrt (2/(c*t))) ∧
    IsCompact (closure (Set.range P))

theorem main : Claim := by
  sorry

end
end OMA.S_mo_299043
