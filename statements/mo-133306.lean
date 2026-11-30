import Mathlib

/-!
# Counting large divisors by complementary divisors

For n > 0 and N > 0, the number of divisors d of n with d ≥ N is at most
⌊n/N⌋. The map d ↦ n/d injects this set into {1,...,⌊n/N⌋}. This provides
an elementary bound for the divisor-counting problem in the question.

Source: https://mathoverflow.net/questions/133306
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_133306

theorem main : ∀ n N : ℕ, 0 < n → 0 < N →
    ((Nat.divisors n).filter (fun d => N ≤ d)).card ≤ n / N := by sorry

end OMA.S_mo_133306