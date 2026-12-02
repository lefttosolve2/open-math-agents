import Mathlib

/-!
# Products of integers of the form 4k+1 are of the same form

The question asks for a proof that any product of integers of the form `4k + 1` is again of the form `4k + 1`.
Formalized here: for a finite set `s` of indices and integers `f i` with `f i % 4 = 1` for all `i ∈ s`, `(∏ i ∈ s, f i) % 4 = 1`.

Source: https://math.stackexchange.com/questions/1937763
-/

namespace OMA.S_mse_1937763

theorem main : ∀ (s : Finset ℕ) (f : ℕ → ℤ), (∀ i ∈ s, f i % 4 = 1) → (∏ i ∈ s, f i) % 4 = 1 := by
  sorry

end OMA.S_mse_1937763
