import Mathlib

/-!
# lim_{h → 0} (e^h - 1)/h = 1

The question asks for a proof that `lim_{h → 0} (e^h - 1)/h = 1`.
Formalized here: the quotient tends to `1` as `h → 0` with `h ≠ 0`.

Source: https://math.stackexchange.com/questions/1085679
-/

namespace OMA.S_mse_1085679

theorem main : Filter.Tendsto (fun h : ℝ => (Real.exp h - 1) / h) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  sorry

end OMA.S_mse_1085679
