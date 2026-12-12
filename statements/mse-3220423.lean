import Mathlib

/-!
# A set of naturals is finite iff it is bounded

The question asks for a proof that a subset of `ℕ` is finite iff it has a maximum element.
Formalized here: a set `S ⊆ ℕ` is finite iff some `m` bounds every element of `S`.

Source: https://math.stackexchange.com/questions/3220423
-/

namespace OMA.S_mse_3220423

theorem main : ∀ S : Set ℕ, S.Finite ↔ ∃ m : ℕ, ∀ x ∈ S, x ≤ m := by
  sorry

end OMA.S_mse_3220423
