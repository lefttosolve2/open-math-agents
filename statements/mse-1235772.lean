import Mathlib

/-!
# C(2n, n) ≥ C(n, ⌊n/2⌋)

The question asks to prove `C(2n, n) ≥ C(n, ⌊n/2⌋)`.
Formalized here for every natural `n`, with `⌊n/2⌋` as natural-number division `n / 2`.

Source: https://math.stackexchange.com/questions/1235772
-/

namespace OMA.S_mse_1235772

theorem main : ∀ n : ℕ, n.choose (n / 2) ≤ (2 * n).choose n := by
  sorry

end OMA.S_mse_1235772
