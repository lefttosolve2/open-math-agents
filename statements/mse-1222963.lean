import Mathlib

/-!
# If a_n → L and f is continuous at L then f(a_n) → f(L)

The question asks whether `lim a_n = L` and `f` continuous at `L` imply `lim f(a_n) = f(L)`.
Formalized here for real sequences.

Source: https://math.stackexchange.com/questions/1222963
-/

namespace OMA.S_mse_1222963

theorem main : ∀ (a : ℕ → ℝ) (f : ℝ → ℝ) (L : ℝ), Filter.Tendsto a Filter.atTop (nhds L) → ContinuousAt f L → Filter.Tendsto (fun n => f (a n)) Filter.atTop (nhds (f L)) := by
  sorry

end OMA.S_mse_1222963
