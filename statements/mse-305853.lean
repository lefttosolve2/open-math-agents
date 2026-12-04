import Mathlib

/-!
# m!/(k!(m-k)!) = (m/k)((m-1)/(k-1))...((m-k+1)/1)

The question asks to prove `m!/(k!(m-k)!) = (m/k)·((m-1)/(k-1))···((m-k+1)/1)`.
Formalized here over `ℚ` for natural `k ≤ m`, writing the right side as `∏_{i<k} (m-i)/(k-i)`.

Source: https://math.stackexchange.com/questions/305853
-/

namespace OMA.S_mse_305853

theorem main : ∀ m k : ℕ, k ≤ m → (m.factorial : ℚ) / (k.factorial * (m - k).factorial) = ∏ i ∈ Finset.range k, (((m : ℚ) - i) / ((k : ℚ) - i)) := by
  sorry

end OMA.S_mse_305853
