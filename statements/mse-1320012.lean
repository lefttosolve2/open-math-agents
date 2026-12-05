import Mathlib

/-!
# 5777 is not of the form p + 2a² with p = 1 or prime

The question asks for a proof that `5777` cannot be written as `p + 2a^2` where `p` is `1` or a prime and `a ≥ 0`.
Formalized here: there are no natural numbers `p, a` with `p = 1` or `p` prime and `5777 = p + 2 * a ^ 2`.

Source: https://math.stackexchange.com/questions/1320012
-/

namespace OMA.S_mse_1320012

theorem main : ¬ ∃ p a : ℕ, (p = 1 ∨ p.Prime) ∧ 5777 = p + 2 * a ^ 2 := by
  sorry

end OMA.S_mse_1320012
