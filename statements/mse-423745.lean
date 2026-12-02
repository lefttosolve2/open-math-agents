import Mathlib

/-!
# A group is abelian iff (ab)^n = a^n b^n for all integers n

The question asks for a proof that `G` is abelian iff `(ab)^n = a^n b^n` for all `a, b ∈ G` and `n ∈ ℤ`.
Formalized here: that equivalence.

Source: https://math.stackexchange.com/questions/423745
-/

namespace OMA.S_mse_423745

theorem main : ∀ (G : Type) [Group G], (∀ a b : G, a * b = b * a) ↔ ∀ (a b : G) (n : ℤ), (a * b) ^ n = a ^ n * b ^ n := by
  sorry

end OMA.S_mse_423745
