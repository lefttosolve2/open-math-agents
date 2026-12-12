import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A finite Gaussian orthant formula for strict survival
Source: https://mathoverflow.net/questions/409414
See also https://mathoverflow.net/a/409429 for the deterministic clock.

Take G to be the continuous centered Gaussian integral in the question.
Its grid law is multivariate normal with covariance at i,j equal to the
integral of (σ/(1+m(u)))² from 0 to min(dᵢ,dⱼ), so every term below is a
finite Gaussian orthant probability with specified parameters. The formula
uses only those laws and continuity and thus holds for arbitrary continuous
noise, including singular grid laws, repeated points and T = 0.

First refine the grid for a fixed positive clearance, then let the clearance
decrease to zero. This order also works if touching without crossing has
positive probability. On the compact interval pointwise strict positivity
of a continuous path means precisely that its minimum is positive.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_409414

noncomputable def grid {Ω : Type} (T : ℝ) (d : ℕ → Icc (0 : ℝ) T)
    (G : ℝ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin n → ℝ := fun i => G (d i) ω

def orthant (T b : ℝ) (d : ℕ → Icc (0 : ℝ) T) (k n : ℕ) : Set (Fin n → ℝ) :=
  {z | ∀ i : Fin n, 1 / ((k : ℝ) + 1) ≤ 1 + b * (d i : ℝ) + z i}

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G : ℝ → Ω → ℝ) (T b : ℝ)
    (d : ℕ → Icc (0 : ℝ) T), DenseRange d → (∀ t, Measurable (G t)) →
    (∀ᵐ ω ∂P, ContinuousOn (fun t => G t ω) (Icc 0 T)) →
    P {ω | ∀ t ∈ Icc 0 T, 0 < 1 + b*t + G t ω} =
      ⨆ k : ℕ, ⨅ n : ℕ, P.map (grid T d G n) (orthant T b d k n) := by
  sorry

end OMA.S_mo_409414
