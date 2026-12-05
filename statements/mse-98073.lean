import Mathlib

/-!
# T ⊆ ω closed under "n ⊆ T implies n ∈ T" is ω

The question asks to prove: if `T ⊆ ω` and `n ⊆ T` implies `n ∈ T`, then `T = ω`.
Formalized here with ω the natural numbers and each `n` the set of its predecessors, so `n ⊆ T` reads `∀ m < n, m ∈ T`.

Source: https://math.stackexchange.com/questions/98073
-/

namespace OMA.S_mse_98073

theorem main : ∀ T : Set ℕ, (∀ n, (∀ m < n, m ∈ T) → n ∈ T) → T = Set.univ := by
  sorry

end OMA.S_mse_98073
