import Mathlib

/-!
# ∑_{i=1}^{n} i · i! = (n + 1)! − 1

The question: prove `∑_{i=1}^{n} i(i!) = (n + 1)! − 1` for `n ≥ 1` by induction, and finish the inductive step. Going from `n` to `n + 1` adds `(n + 1)(n + 1)!`, and `(n + 1)! + (n + 1)(n + 1)! = (n + 2)!`.

Source: https://math.stackexchange.com/questions/1698097
-/

namespace OMA.S_mse_1698097

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, i * Nat.factorial i = Nat.factorial (n + 1) - 1 := by
  sorry

end OMA.S_mse_1698097
