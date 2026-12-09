import Mathlib

/-!
# The limit of (x - 1)/log x as x tends to 1 is 1

The question asks for `lim_{x → 1} (x - 1) / ln x`.
Formalized here as the value `1`, with the limit taken over `x → 1`, `x ≠ 1`, in `ℝ`.

Source: https://math.stackexchange.com/questions/1623562
-/

namespace OMA.S_mse_1623562

theorem main : Filter.Tendsto (fun x : ℝ => (x - 1) / Real.log x) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
  sorry

end OMA.S_mse_1623562
