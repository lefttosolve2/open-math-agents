import Mathlib

/-!
# The operation |m - n| on ℕ has exactly one identity element

The question defines `m ⊗ n = |m − n|` on `ℕ = {0, 1, 2, ...}` and asks whether it has an identity element.
Formalized here: there is exactly one `e : ℕ` with `e ⊗ n = n` for all `n`, namely `0`, where `|m − n|`
is written `(m - n) + (n - m)` with truncated subtraction.

Source: https://math.stackexchange.com/questions/3968256
-/

namespace OMA.S_mse_3968256

theorem main : ∃! e : ℕ, ∀ n : ℕ, (e - n) + (n - e) = n := by
  sorry

end OMA.S_mse_3968256
