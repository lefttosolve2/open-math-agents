import Mathlib

/-!
# The sum of k * k! is (m+1)! - 1

The question asks for a proof of `∑_{k=1}^m k·k! = (m+1)! - 1` without induction.
Formalized here: `∑_{k=0}^{m-1} (k+1)·(k+1)! + 1 = (m+1)!`.

Source: https://math.stackexchange.com/questions/710110
-/

namespace OMA.S_mse_710110

theorem main : ∀ m : ℕ, ∑ k ∈ Finset.range m, (k + 1) * (k + 1).factorial + 1 = (m + 1).factorial := by
  sorry

end OMA.S_mse_710110
