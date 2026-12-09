import Mathlib

/-!
# sin(1/x)^x → 0 as x → ∞

The question: evaluate `lim_{x→∞} (sin(1/x))^x`. The limit is `0`: for `x ≥ 2`, `0 ≤ sin(1/x) ≤ 1/x ≤ 1/2`, so `0 ≤ sin(1/x)^x ≤ (1/2)^x → 0`. The power is the real power `rpow`.

Source: https://math.stackexchange.com/questions/2062904
-/

namespace OMA.S_mse_2062904

theorem main : Filter.Tendsto (fun x : ℝ => Real.sin (1 / x) ^ x) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2062904
