import Mathlib

/-!
# (ln(1 + eˣ) − ln 2)/x → 1/2 as x → 0

The question: find `lim_{x→0} (ln(1 + eˣ) − ln 2)/x` without L'Hospital (the asker reports `1/2`). The limit is `1/2`, taken over `x ≠ 0` (the punctured neighbourhood of `0`). It is the derivative of `x ↦ ln(1 + eˣ)` at `0`, namely `e⁰/(1 + e⁰) = 1/2`.

Source: https://math.stackexchange.com/questions/2575852
-/

namespace OMA.S_mse_2575852

theorem main : Filter.Tendsto (fun x : ℝ => (Real.log (1 + Real.exp x) - Real.log 2) / x) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
  sorry

end OMA.S_mse_2575852
