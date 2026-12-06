import Mathlib

/-!
# ∑_{k=0}^{n} k·C(m+k, m) = n·C(m+n+1, m+1) − C(m+n+1, m+2)

The question: for `m, n ∈ ℕ`, prove `∑_{k=0}^{n} k·C(m+k, m) = n·C(m+n+1, m+1) − C(m+n+1, m+2)`. Stated over `ℤ` (the right side is a difference). Induction on `n`: two uses of Pascal's rule on `C(m+n+2, m+1)` and `C(m+n+2, m+2)` show the right side grows by `(n+1)·C(m+n+1, m)`.

Source: https://math.stackexchange.com/questions/1939505
-/

namespace OMA.S_mse_1939505

theorem main : ∀ m n : ℕ, ∑ k ∈ Finset.range (n + 1), (k : ℤ) * ((m + k).choose m : ℤ) = (n : ℤ) * ((m + n + 1).choose (m + 1) : ℤ) - ((m + n + 1).choose (m + 2) : ℤ) := by
  sorry

end OMA.S_mse_1939505
