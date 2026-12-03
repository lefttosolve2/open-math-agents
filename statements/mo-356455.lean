import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.Integral
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Markov semigroups and resolvents, difference of continuity

Source: https://mathoverflow.net/questions/356455

The Markov process is specified by its probability transition kernels and the
Chapman–Kolmogorov identity. Symmetry means reversibility of each kernel with
respect to the same sigma-finite measure. The resolvent integrates the transition
expectation over positive real times against the given exponential weight.
The resolvent bound uses the same positive exponent for all resolvents and is
uniform over bounded Borel test functions and all pairs of states. Its constant
can depend on the resolvent parameter, as the question lists independence of the
states and the test function. The conclusion asks for global Hölder continuity
of each positive-time transition expectation.
-/

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace OMA.S_mo_356455

/-- The pointwise supremum norm, for use on bounded real test functions. -/
noncomputable def supNorm {E : Type*} (f : E → ℝ) : ℝ :=
  ⨆ x, |f x|

/-- The Markov transition expectation of a test function. -/
noncomputable def transition {E : Type*} [MeasurableSpace E]
    (K : ℝ≥0 → Kernel E E) (t : ℝ≥0) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f y ∂(K t x)

/-- The Laplace resolvent of the pointwise transition expectations. -/
noncomputable def resolvent {E : Type*} [MeasurableSpace E]
    (K : ℝ≥0 → Kernel E E) (α : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * transition K t.toNNReal f x

/-- Transition kernels of a time-homogeneous Markov process. -/
structure MarkovSemigroup {E : Type*} [MeasurableSpace E] (K : ℝ≥0 → Kernel E E) : Prop where
  probability : ∀ t, IsMarkovKernel (K t)
  zero : K 0 = Kernel.id
  add : ∀ s t, K (s + t) = (K t) ∘ₖ (K s)
  measurable_time : ∀ (f : E → ℝ), Measurable f → BddAbove (Set.range fun x => |f x|) →
    ∀ x, Measurable fun t : ℝ≥0 => transition K t f x

/-- Does resolvent Hölder regularity imply semigroup Hölder regularity under symmetry? -/
theorem main :
    ∀ (E : Type) [MetricSpace E] [LocallyCompactSpace E] [SeparableSpace E]
      [MeasurableSpace E] [BorelSpace E] (m : Measure E) [SigmaFinite m]
      (K : ℝ≥0 → Kernel E E), MarkovSemigroup K →
      (∀ t, (K t).IsReversible m) →
      ∀ exponent : ℝ, 0 < exponent →
      (∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧
        ∀ (f : E → ℝ), Measurable f → BddAbove (Set.range fun x => |f x|) →
          ∀ x y, |resolvent K α f x - resolvent K α f y| ≤
            C * supNorm f * dist x y ^ exponent) →
      ∀ (t : ℝ≥0), 0 < t →
        ∀ (f : E → ℝ), Measurable f → BddAbove (Set.range fun x => |f x|) →
          ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧
            ∀ x y, |transition K t f x - transition K t f y| ≤ C * dist x y ^ β := by sorry

end OMA.S_mo_356455
