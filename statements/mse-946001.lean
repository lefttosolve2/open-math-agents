import Mathlib

/-!
# The limit of √f(x) is √L

The question asks for a proof that if `f(x) ≥ 0` and `lim f(x) = L` as `x → c`, then `lim √f(x) = √L`.
Formalized here: for `f : ℝ → ℝ` tending to `L` as `x → c` (punctured neighbourhood), `√(f x)` tends to `√L`.

Source: https://math.stackexchange.com/questions/946001
-/

namespace OMA.S_mse_946001

theorem main : ∀ (f : ℝ → ℝ) (c L : ℝ), Filter.Tendsto f (nhdsWithin c {c}ᶜ) (nhds L) →
    Filter.Tendsto (fun x => Real.sqrt (f x)) (nhdsWithin c {c}ᶜ) (nhds (Real.sqrt L)) := by
  sorry

end OMA.S_mse_946001
