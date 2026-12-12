import Mathlib

/-!
# x P y iff y = x + n*pi is an equivalence relation on the reals

The question asks whether the relation `x P y ⇔ ∃ n ∈ ℤ, y = x + nπ` on `ℝ` is an equivalence relation.
Formalized here: `fun x y : ℝ => ∃ n : ℤ, y = x + n * π` is an `Equivalence`.

Source: https://math.stackexchange.com/questions/1302441
-/

namespace OMA.S_mse_1302441

theorem main : Equivalence (fun x y : ℝ => ∃ n : ℤ, y = x + n * Real.pi) := by
  sorry

end OMA.S_mse_1302441
