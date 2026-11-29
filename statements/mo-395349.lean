import Mathlib

/-!
# Does there exist a fat Thomae function?

Source: https://mathoverflow.net/questions/395349
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- f is a function on the reals; only its values on [0, 1] matter, continuity is taken within [0, 1].
- Measurable for f and g is read as almost-everywhere measurable for volume restricted to [0, 1].
- g agrees with f off a null set is written g =ae f for volume restricted to [0, 1]; N and g may depend on x.
- Essentially removable discontinuity: f is not continuous at x and some such g is continuous at x.
- Nonzero measure in any open interval: every (a, b) with 0 <= a < b <= 1 meets both sets in positive measure.
- The question asks whether such f exists; the statement is the existence claim.
-/

open MeasureTheory

namespace OMA.S_mo_395349

private def unitInterval : Set ℝ := Set.Icc 0 1

private noncomputable def intervalVolume : Measure ℝ :=
  volume.restrict unitInterval

private def continuityPoints (f : ℝ → ℝ) : Set ℝ :=
  {x ∈ unitInterval | ContinuousWithinAt f unitInterval x}

/-- A discontinuous point where a measurable modification on a null set
can be continuous. The modification may depend on the point. -/
private def removablePoints (f : ℝ → ℝ) : Set ℝ :=
  {x ∈ unitInterval | ¬ ContinuousWithinAt f unitInterval x ∧
    ∃ g : ℝ → ℝ, AEMeasurable g intervalVolume ∧
      g =ᵐ[intervalVolume] f ∧ ContinuousWithinAt g unitInterval x}

/-- MathOverflow 395349. Can the unit interval be partitioned into the
continuity points and essentially removable discontinuities of a measurable
function, with both sets of positive measure in every open subinterval? -/
theorem main :
    ∃ f : ℝ → ℝ, AEMeasurable f intervalVolume ∧
      unitInterval = removablePoints f ∪ continuityPoints f ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        0 < volume (Set.Ioo a b ∩ removablePoints f) ∧
          0 < volume (Set.Ioo a b ∩ continuityPoints f) := by
  sorry

end OMA.S_mo_395349
