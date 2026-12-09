import Mathlib

/-!
# Among any 52 integers, two have a sum or a difference divisible by 100

The question: show that among any `52` integers there are two whose sum or difference is divisible by `100`. The integers are taken distinct (a finite set of `52` integers). Send `x` to `min(x mod 100, 100 − x mod 100) ∈ {0, …, 50}`; two of the `52` share a value, and then their residues are equal or add up to `100`.

Source: https://math.stackexchange.com/questions/22465
-/

namespace OMA.S_mse_22465

theorem main : ∀ s : Finset ℤ, s.card = 52 → ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ (100 ∣ a + b ∨ 100 ∣ a - b) := by
  sorry

end OMA.S_mse_22465
