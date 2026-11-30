import Mathlib

/-!
# The smallest Skewes number

Source: https://en.wikipedia.org/wiki/Skewes's_number
Credit: @phpoh

Skewes's number is the smallest natural number x for which the prime-counting
function π(x) exceeds the logarithmic integral li(x). Its exact value is unknown.
The source records, unconditionally: no crossover below 10^19 (Buethe 2015), and
a crossing below exp 727.9513468, about 1.397182 * 10^316 (Saouter-Demichel
2010); whether that region holds the smallest crossing is unknown.

Here li is the Cauchy principal value at t = 1,
li x = lim_{ε → 0+} (∫₀^{1-ε} dt / log t + ∫_{1+ε}^x dt / log t),
and π is Nat.primeCounting. main states that a smallest crossing exists and
lies within the published bounds.
-/

namespace OMA.S_wp_what_is_the_smallest_skewes_s_number

open Filter MeasureTheory

/-- The logarithmic integral, as the Cauchy principal value at t = 1. -/
noncomputable def li (x : ℝ) : ℝ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε =>
    ∫ t in (0 : ℝ)..(1 - ε), (Real.log t)⁻¹ +
    ∫ t in (1 + ε)..x, (Real.log t)⁻¹

/-- A smallest crossing of π over li exists and lies within the published
unconditional bounds: at or above 10^19, and below exp 727.9513468. -/
theorem main : ∃ s : ℕ,
    IsLeast {x : ℕ | (Nat.primeCounting x : ℝ) > li (x : ℝ)} s ∧
      10 ^ 19 ≤ s ∧ (s : ℝ) < Real.exp 727.9513468 := by
  sorry

end OMA.S_wp_what_is_the_smallest_skewes_s_number
