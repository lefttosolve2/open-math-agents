import Mathlib

/-!
# (3 − √(x + 5))/(x − 4) → −1/6 as x → 4

The question: find `lim_{x→4} (3 − √(x + 5))/(x − 4)`. The limit is `−1/6`: for `x ≠ 4` near `4`, `(3 − √(x + 5))/(x − 4) = −1/(3 + √(x + 5))`, which is continuous at `4` with value `−1/6`. The limit is taken over `x ≠ 4`.

Source: https://math.stackexchange.com/questions/981332
-/

namespace OMA.S_mse_981332

theorem main : Filter.Tendsto (fun x : ℝ => (3 - Real.sqrt (x + 5)) / (x - 4)) (nhdsWithin 4 {4}ᶜ) (nhds (-1 / 6)) := by
  sorry

end OMA.S_mse_981332
