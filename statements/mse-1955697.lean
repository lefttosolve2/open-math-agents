import Mathlib

/-!
# Infinitely many primes p with p - 2 and p + 2 composite

The question asks whether there are infinitely many primes `p` such that `p - 2` and `p + 2` are both composite. The answer is yes: by Dirichlet's theorem there are infinitely many primes `p ≡ 7 (mod 15)`, and for these `5 ∣ p - 2` and `3 ∣ p + 2`. Composite is formalized as greater than `1` and not prime.

Source: https://math.stackexchange.com/questions/1955697
-/

namespace OMA.S_mse_1955697

theorem main : ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ 1 < p - 2 ∧ ¬ (p - 2).Prime ∧ ¬ (p + 2).Prime := by
  sorry

end OMA.S_mse_1955697
