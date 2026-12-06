import Mathlib

/-!
# lim_{x→∞} (x − ln cosh x) = ln 2

The question: prove `lim_{x→∞} (x − ln cosh x) = ln 2`. Since `cosh x = eˣ(1 + e^{−2x})/2`, `x − ln cosh x = ln 2 − ln(1 + e^{−2x})`, and `e^{−2x} → 0`.

Source: https://math.stackexchange.com/questions/1452299
-/

namespace OMA.S_mse_1452299

theorem main : Filter.Tendsto (fun x : ℝ => x - Real.log (Real.cosh x)) Filter.atTop (nhds (Real.log 2)) := by
  sorry

end OMA.S_mse_1452299
