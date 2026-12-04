import Mathlib

/-!
# n! = O(n^n)

The question asks to prove `n! = O(n^n)`.
Formalized here as big-O along `atTop` for real-valued functions of a natural number `n`.

Source: https://math.stackexchange.com/questions/2131124
-/

namespace OMA.S_mse_2131124

theorem main : Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (n.factorial : ℝ)) (fun n : ℕ => (n : ℝ) ^ n) := by
  sorry

end OMA.S_mse_2131124
