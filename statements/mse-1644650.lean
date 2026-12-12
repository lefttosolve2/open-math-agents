import Mathlib

/-!
# If aₙ/√(aₙ² + 1) → 1/2, then aₙ converges

The question: given `lim a_n/√(a_n² + 1) = 1/2`, show that `a_n` is a convergent sequence. Stated for a real sequence. With `s = t/√(t² + 1)`, `1 − s² = 1/(t² + 1)`, so `t = s/√(1 − s²)`; this map is continuous at `s = 1/2`, so `a_n → (1/2)/√(3/4)`.

Source: https://math.stackexchange.com/questions/1644650
-/

namespace OMA.S_mse_1644650

theorem main : ∀ a : ℕ → ℝ, Filter.Tendsto (fun n => a n / Real.sqrt (a n ^ 2 + 1)) Filter.atTop (nhds (1 / 2)) → ∃ L : ℝ, Filter.Tendsto a Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1644650
