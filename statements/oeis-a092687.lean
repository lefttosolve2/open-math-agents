import Mathlib

/-!
# OEIS A092687: limit of a(n)^(1/n) is 3

Source: https://oeis.org/A092687

Credit: @max-otc

Claim: for the sequence a (offset 0) with a(0) = 1 and, for n ≥ 1,
a(n) = Sum_{k=0..floor(n/2)} C(n-k,k) * 2^(n-2k) * a(k) (Paul D. Hanna's recurrence),
the limit of a(n)^(1/n) as n tends to infinity equals 3 (Kotesovec's conjecture).
Conventions: a is any function ℕ → ℕ satisfying a 0 = 1 and the recurrence for n ≥ 1, which determines it uniquely.
The n-th root is taken in ℝ as (a n : ℝ)^(1/(n:ℝ)).
-/

namespace OMA.S_oeis_a092687

theorem main : ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n : ℕ, 1 ≤ n → a n = ∑ k ∈ Finset.range (n / 2 + 1), Nat.choose (n - k) k * 2 ^ (n - 2 * k) * a k) →
    Filter.Tendsto (fun n : ℕ => ((a n : ℝ)) ^ (1 / (n : ℝ))) Filter.atTop (nhds 3) := by
  sorry

end OMA.S_oeis_a092687
