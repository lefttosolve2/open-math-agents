import Mathlib

/-!
# Density of ratios of an arbitrary increasing sequence of prime numbers
Source: https://mathoverflow.net/questions/229705
Credit: @jaredwilder

READING CHOICES:
- The source asks for a sensible sufficient condition on a strictly increasing prime subsequence; we provide the concrete condition that consecutive prime ratios converge to one.
- The source indexes its sequence by positive integers; we use a zero-based natural index, which merely relabels the same infinite sequence.
- Dense in the strictly positive reals is expressed through arbitrary positive target x and error epsilon, with a ratio inside that error.
- The two primes in the target ratio may be equal, just as the source allows m = n.
-/

open Filter

namespace OMA.S_mo_229705

theorem main :
    ∀ p : ℕ → ℕ,
      (∀ n, (p n).Prime) → StrictMono p →
      Tendsto (fun n : ℕ => (p (n + 1) : ℝ) / (p n : ℝ)) atTop (nhds 1) →
      ∀ x : ℝ, 0 < x → ∀ eps : ℝ, 0 < eps →
        ∃ m n : ℕ, |(p n : ℝ) / (p m : ℝ) - x| < eps := by
  sorry

end OMA.S_mo_229705
