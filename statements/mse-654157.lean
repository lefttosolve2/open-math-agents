import Mathlib

/-!
# Pigeonhole: n + 1 numbers from {1, ..., 2n} include two consecutive integers

The question asks for a pigeonhole proof that any set of `n + 1` integers from `{1, 2, ..., 2n}` contains two consecutive integers.
Formalized here: for `S ⊆ {1, ..., 2n}` with `n + 1` elements, there is `a ∈ S` with `a + 1 ∈ S`.

Source: https://math.stackexchange.com/questions/654157
-/

namespace OMA.S_mse_654157

theorem main : ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) → S.card = n + 1 → ∃ a ∈ S, a + 1 ∈ S := by
  sorry

end OMA.S_mse_654157
