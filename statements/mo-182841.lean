import Mathlib

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace OMA.S_mo_182841

/-- Positive part of the logarithmic energy kernel, with infinite diagonal value. -/
noncomputable def positiveKernel (d : ℝ) : ℝ≥0∞ :=
  if d = 0 then ∞ else ENNReal.ofReal (-Real.log d)

/-- Logarithmic energy is the integral of minus the logarithm of distance. -/
noncomputable def energy (μ : Measure ℂ) : EReal :=
  ((∫⁻ z : ℂ × ℂ, positiveKernel (dist z.1 z.2) ∂μ.prod μ : ℝ≥0∞) : EReal) -
    ((∫⁻ z : ℂ × ℂ, ENNReal.ofReal (Real.log (dist z.1 z.2)) ∂μ.prod μ : ℝ≥0∞) : EReal)

/-- Inner logarithmic capacity, by compact subsets and probability measures on them. -/
noncomputable def capacity (E : Set ℂ) : ℝ≥0∞ :=
  ⨆ K : {K : Set ℂ // IsCompact K ∧ K ⊆ E},
    ⨆ μ : {μ : Measure ℂ // IsProbabilityMeasure μ ∧ μ (K.val)ᶜ = 0},
      EReal.exp (-energy μ.val)

/-- At each boundary point the set locally lies above a Lipschitz graph in rigid coordinates. -/
def lipschitzBoundary (E : Set ℂ) : Prop :=
  ∀ x ∈ frontier E, ∃ (r : ℝ) (u : ℂ ≃ₗᵢ[ℝ] ℂ) (g : ℝ → ℝ) (L : ℝ≥0),
    0 < r ∧ LipschitzWith L g ∧ g 0 = 0 ∧
    (∀ y ∈ Metric.ball x r, g (u (y - x)).re < (u (y - x)).im → y ∈ E) ∧
    (∀ y ∈ Metric.ball x r, y ∈ E → g (u (y - x)).re ≤ (u (y - x)).im)

/--
https://mathoverflow.net/questions/182841

The question asks what conditions on a nonnegative, compactly supported
planar function f ensure that the superlevel set of f at a positive level a
can be approximated from inside, in logarithmic capacity, by sets with
Lipschitz boundary; in particular, whether continuity is sufficient, and
whether more regularity helps. This statement formalizes only the precise
sub-question whether continuity is sufficient. The general request for
sufficient conditions and the question about extra regularity are not
addressed here. The plane is the
complex plane with its Euclidean metric. Capacity is the supremum over
compact subsets of the exponential of minus the least logarithmic energy
of a probability measure supported there. A local boundary chart includes
the strict epigraph, and may include its boundary points.

The statement is false, so continuity is not sufficient. The counterexample is
elementary: a continuous bump whose superlevel set is a line segment. The segment
has positive capacity but empty interior, and a set with Lipschitz boundary in the
above sense that lies inside it must be empty. The question of what happens when
the superlevel set is the closure of its interior is not addressed.

This question had no answer on MathOverflow when formalized.
Credit: @mjkang-estrella
-/
theorem main :
    ∀ (f : ℂ → ℝ), Continuous f → HasCompactSupport f → (∀ z, 0 ≤ f z) →
      ∀ a : ℝ, 0 < a →
        ∃ S : ℕ → Set ℂ,
          (∀ n, S n ⊆ {z | a ≤ f z} ∧ lipschitzBoundary (S n)) ∧
          Tendsto (fun n => capacity (S n)) atTop (𝓝 (capacity {z | a ≤ f z})) := by
  sorry

end OMA.S_mo_182841
