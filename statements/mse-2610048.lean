import Mathlib

/-!
# Sum of k * k! equals (n+1)! - 1

The question asks for a proof that `∑_{k=1}^n k·k! = (n+1)! − 1`.
Formalized here: for every `n`, `∑_{k=1}^n k·k! = (n+1)! − 1` in `ℤ`.

Source: https://math.stackexchange.com/questions/2610048
-/

namespace OMA.S_mse_2610048

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℤ) * (k.factorial : ℤ) = ((n + 1).factorial : ℤ) - 1 := by
  sorry

end OMA.S_mse_2610048
