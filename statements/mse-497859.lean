import Mathlib

/-!
# 3 divides n(n+1)(n+2)

The question asks to prove `3 ∣ n(n+1)(n+2)` (by induction; the statement is the same).
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/497859
-/

namespace OMA.S_mse_497859

theorem main : ∀ n : ℕ, 3 ∣ n * (n + 1) * (n + 2) := by
  sorry

end OMA.S_mse_497859
