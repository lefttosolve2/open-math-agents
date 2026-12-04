import Mathlib

/-!
# Among m consecutive integers exactly one is divisible by m

The question asks to show that of any `m` consecutive integers, exactly one is divisible by `m`.
Formalized here as: for `m > 0` and any integer `a`, there is exactly one `i < m` with `m ∣ a + i`.

Source: https://math.stackexchange.com/questions/1040788
-/

namespace OMA.S_mse_1040788

theorem main : ∀ (m : ℕ) (a : ℤ), 0 < m → ∃! i : ℕ, i < m ∧ (m : ℤ) ∣ a + i := by
  sorry

end OMA.S_mse_1040788
