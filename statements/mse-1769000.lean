import Mathlib

/-!
# lim_{x→0⁺} e^{−1/x}/x = 0

The question: prove `lim_{x→0⁺} e^{−1/x}/x = 0`. With `t = 1/x → ∞`, `e^{−1/x}/x = t·e^{−t} → 0`.

Source: https://math.stackexchange.com/questions/1769000
-/

namespace OMA.S_mse_1769000

theorem main : Filter.Tendsto (fun x : ℝ => Real.exp (-1 / x) / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

end OMA.S_mse_1769000
