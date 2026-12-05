import Mathlib

/-!
# If x + y + z = 2 and xy + yz + zx = 1, then x, y, z ∈ [0, 4/3]

The question: for real `x, y, z` with `x + y + z = 2` and `xy + yz + zx = 1`, prove that each of `x, y, z` lies in `[0, 4/3]`. With `c = 2 − a − b`, the identity `a(4 − 3a) = (2b + a − 2)² − 4(ab + bc + ca − 1)` gives `a(3a − 4) ≤ 0`, so `0 ≤ a ≤ 4/3`; the conditions are symmetric, so the same holds for each variable.

Source: https://math.stackexchange.com/questions/923451
-/

namespace OMA.S_mse_923451

theorem main : ∀ x y z : ℝ, x + y + z = 2 → x * y + y * z + z * x = 1 → (0 ≤ x ∧ x ≤ 4 / 3) ∧ (0 ≤ y ∧ y ≤ 4 / 3) ∧ (0 ≤ z ∧ z ≤ 4 / 3) := by
  sorry

end OMA.S_mse_923451
