import Mathlib

/-!
# s(x) = eˣ − e⁻ˣ is one-to-one

The question: show that the function `s(x) = eˣ − e^{−x}` is one-to-one on `ℝ`. It is strictly increasing.

Source: https://math.stackexchange.com/questions/330661
-/

namespace OMA.S_mse_330661

theorem main : Function.Injective (fun x : ℝ => Real.exp x - Real.exp (-x)) := by
  sorry

end OMA.S_mse_330661
