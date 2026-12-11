import Mathlib

/-!
# Hausdorff measure of the snowflaked unit interval

MathOverflow question 344508 and answer 454833.
https://mathoverflow.net/questions/344508

For every real dimension s greater than one, give the unit interval the metric
whose distance is its ordinary distance raised to the power 1/s. With the
diameter normalization, the Hausdorff measure in dimension s is exactly one.
This is the abstract metric space used in the answer before Euclidean embedding.
-/

open scoped MeasureTheory

namespace OMA.S_mo_344508

noncomputable abbrev SnowflakedReal (s : ℝ) (hs : 1 < s) :=
  Metric.Snowflaking ℝ s⁻¹ (inv_pos.mpr (by linarith)) (inv_le_one_of_one_le₀ hs.le)

theorem main : ∀ (s : ℝ) (hs : 1 < s),
    letI : MeasurableSpace (SnowflakedReal s hs) := borel _
    letI : BorelSpace (SnowflakedReal s hs) := ⟨rfl⟩
    (μH[s] : MeasureTheory.Measure (SnowflakedReal s hs)) (Metric.Snowflaking.toSnowflaking '' Set.Icc (0 : ℝ) 1 :
      Set (SnowflakedReal s hs)) = 1 := by
  sorry

end OMA.S_mo_344508
