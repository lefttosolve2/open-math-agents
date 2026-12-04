import Mathlib

/-!
# (c^2 - 1)/4 ± 1 is divisible by none of 2, 3, 5 for a prime c > 5

The question asks to prove that `(c^2-1)/4 ± 1` is not divisible by `2`, `3` or `5` when `c > 3` is an odd prime.
As asked this fails at `c = 5`: `(25-1)/4 - 1 = 5`. Formalized here with the added hypothesis `c > 5` (every prime `c > 5`), with `/` and `-` in `ℕ` (here `(c^2-1)/4 ≥ 12`, so nothing truncates).

Source: https://math.stackexchange.com/questions/3214548
-/

namespace OMA.S_mse_3214548

theorem main : ∀ c : ℕ, c.Prime → 5 < c → ¬ 2 ∣ (c ^ 2 - 1) / 4 + 1 ∧ ¬ 3 ∣ (c ^ 2 - 1) / 4 + 1 ∧ ¬ 5 ∣ (c ^ 2 - 1) / 4 + 1 ∧ ¬ 2 ∣ (c ^ 2 - 1) / 4 - 1 ∧ ¬ 3 ∣ (c ^ 2 - 1) / 4 - 1 ∧ ¬ 5 ∣ (c ^ 2 - 1) / 4 - 1 := by
  sorry

end OMA.S_mse_3214548
