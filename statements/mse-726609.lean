import Mathlib

/-!
# n^3 < 3^n exactly when n ≠ 3 (so the induction starts at k = 4)

The question asks to prove by induction on `n ≥ k` that `n^3 < 3^n`, and for the right value of `k`.
Formalized as: `n^3 < 3^n` holds for every natural `n` except `n = 3` (where `27 = 27`), so the induction runs from `k = 4`.

Source: https://math.stackexchange.com/questions/726609
-/

namespace OMA.S_mse_726609

theorem main : ∀ n : ℕ, n ^ 3 < 3 ^ n ↔ n ≠ 3 := by
  sorry

end OMA.S_mse_726609
