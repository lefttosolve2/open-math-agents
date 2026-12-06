import Mathlib

/-!
# Every power (3 + 2√2)ⁿ is a unit in ℤ[√2]

The question: in `ℤ[√2] = {a + b√2 : a, b ∈ ℤ}`, show that every element `(3 + 2√2)ⁿ` with `n` a positive integer is a unit. Stated for every `n ≥ 0`, in Mathlib's `ℤ√2`. `(3 + 2√2)(3 − 2√2) = 9 − 8 = 1`, so `3 + 2√2` is a unit, and powers of units are units.

Source: https://math.stackexchange.com/questions/1242699
-/

namespace OMA.S_mse_1242699

theorem main : ∀ n : ℕ, IsUnit ((⟨3, 2⟩ : Zsqrtd 2) ^ n) := by
  sorry

end OMA.S_mse_1242699
