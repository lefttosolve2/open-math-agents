import Mathlib

/-!
# f(n) = (n+1)! - 1 is injective

The question asks how to prove that `f(n) = (n+1)! - 1` is an injective function on `ℕ`.
Formalized here: `fun n : ℕ => (n + 1)! - 1` is injective.

Source: https://math.stackexchange.com/questions/1248714
-/

namespace OMA.S_mse_1248714

theorem main : Function.Injective (fun n : ℕ => Nat.factorial (n + 1) - 1) := by
  sorry

end OMA.S_mse_1248714
