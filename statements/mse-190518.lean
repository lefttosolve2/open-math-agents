import Mathlib

/-!
# A set of naturals with all powers of 2 and closed under predecessors is N

The question asks for a proof that a set `S ⊆ ℕ` containing every power of `2` and with `n + 1 ∈ S` implying
`n ∈ S` is all of `ℕ`.
Formalized here: that statement.

Source: https://math.stackexchange.com/questions/190518
-/

namespace OMA.S_mse_190518

theorem main : ∀ S : Set ℕ, (∀ k : ℕ, 2 ^ k ∈ S) → (∀ n : ℕ, n + 1 ∈ S → n ∈ S) → S = Set.univ := by
  sorry

end OMA.S_mse_190518
