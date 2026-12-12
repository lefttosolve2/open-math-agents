import Mathlib

/-!
# (3ʰ − 1)/h → ln 3 as h → 0

The question: how is `lim_{h→0} (3ʰ − 1)/h = ln 3` evaluated? The limit is taken over `h ≠ 0` (the punctured neighbourhood of `0`), where the quotient is defined. It is the derivative of `x ↦ 3ˣ` at `0`, which is `3⁰ · ln 3 = ln 3`.

Source: https://math.stackexchange.com/questions/37796
-/

namespace OMA.S_mse_37796

theorem main : Filter.Tendsto (fun h : ℝ => ((3 : ℝ) ^ h - 1) / h) (nhdsWithin 0 {0}ᶜ) (nhds (Real.log 3)) := by
  sorry

end OMA.S_mse_37796
