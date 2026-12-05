import Mathlib

/-!
# n + 1, n + 5, n + 7, n + 11, n + 13, n + 17, n + 23 all prime only for n = 6

The question asks for all natural numbers `n` such that `n+1, n+5, n+7, n+11, n+13, n+17, n+23` are all prime. The answer is `n = 6`: the offsets cover every residue mod `7`, so one of the numbers is `7`.

Source: https://math.stackexchange.com/questions/4570419
-/

namespace OMA.S_mse_4570419

theorem main : ∀ n : ℕ, ((n + 1).Prime ∧ (n + 5).Prime ∧ (n + 7).Prime ∧ (n + 11).Prime ∧ (n + 13).Prime ∧ (n + 17).Prime ∧ (n + 23).Prime) ↔ n = 6 := by
  sorry

end OMA.S_mse_4570419
