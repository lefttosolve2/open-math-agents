import Mathlib

/-!
# If (ab)^i = a^i b^i for three consecutive i, then G is abelian

The question (Herstein, Topics in Algebra, 2.3 problem 4): if `G` is a group such that `(ab)^i = a^i b^i` for three consecutive integers `i` and all `a, b ∈ G`, show that `G` is abelian. Formalized with the three consecutive exponents `i, i + 1, i + 2` natural numbers.

Source: https://math.stackexchange.com/questions/40996
-/

namespace OMA.S_mse_40996

theorem main : ∀ (G : Type*) [Group G], (∃ i : ℕ, ∀ a b : G, (a * b) ^ i = a ^ i * b ^ i ∧ (a * b) ^ (i + 1) = a ^ (i + 1) * b ^ (i + 1) ∧ (a * b) ^ (i + 2) = a ^ (i + 2) * b ^ (i + 2)) → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_40996
