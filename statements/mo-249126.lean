import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A weighted Lipschitz criterion for multiplicative SDEs
Source: https://mathoverflow.net/questions/249126

Apply the criterion separately to the factors μ and σ. For a Brownian
driver, the usual global Lipschitz existence and uniqueness theorem
recalled in the question then applies to the actual drift and volatility.
Their linear growth follows from vanishing at zero. No continuity of
the factors at zero is needed. The last assertion exhibits a jump.
The bound at the single irrelevant point zero is omitted.

Related proposal https://github.com/lefttosolve2/open-math-agents/pull/257776
addresses failure of ordinary Lipschitz assumptions on the factors.
Here the condition is necessary and sufficient for the product test.
-/

open scoped NNReal

namespace OMA.S_mo_249126

def Weighted (f : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ (∀ x, x ≠ 0 → |f x| ≤ K) ∧
    ∀ x y, x ≠ 0 → y ≠ 0 → |x| * |f x - f y| ≤ K * |x-y|

theorem main : (∀ f : ℝ → ℝ, Weighted f ↔
    ∃ L : ℝ≥0, LipschitzWith L (fun x => x * f x)) ∧
    (∃ f : ℝ → ℝ, Weighted f ∧ ¬ ContinuousAt f 0) := by
  sorry

end OMA.S_mo_249126
