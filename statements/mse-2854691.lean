import Mathlib

/-!
# ∑_{n ≥ 0} 1/(n!(n + 2)) = 1

The question: show that `∑_{n=0}^∞ 1/(n!(n + 2)) = 1`. Each term is `(n + 1)/(n + 2)! = 1/(n + 1)! − 1/(n + 2)!`, so the partial sum of the first `N` terms is `1 − 1/(N + 1)!`, which tends to `1`.

Source: https://math.stackexchange.com/questions/2854691
-/

namespace OMA.S_mse_2854691

theorem main : HasSum (fun n : ℕ => 1 / ((Nat.factorial n : ℝ) * ((n : ℝ) + 2))) 1 := by
  sorry

end OMA.S_mse_2854691
