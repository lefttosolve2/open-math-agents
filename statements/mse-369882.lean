import Mathlib

/-!
# (n!)^4 <= 2^(n(n+1))

The question asks to prove `(n!)^4 ≤ 2^{n(n+1)}` for `n = 0, 1, 2, 3, ...`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/369882
-/

namespace OMA.S_mse_369882

theorem main : ∀ n : ℕ, n.factorial ^ 4 ≤ 2 ^ (n * (n + 1)) := by
  sorry

end OMA.S_mse_369882
