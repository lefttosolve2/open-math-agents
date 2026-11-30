import Mathlib

/-!
# A077800: List of twin primes {p, p+2}.

Source: https://oeis.org/A077800
Credit: @haibaoseal

The entry is the union (with repetition) of the lesser twin primes (A001359) and the greater
twin primes (A006512), flattened pair by pair: for the `k`-th prime `p` with `p + 2` prime
the data read `p, p + 2` (offset 1; data begin `3, 5, 5, 7, 11, 13, 17, 19, 29, 31, ...`).

`main` states two things:
1. the interleaving formula: even positions carry `lesser k + 2`, odd positions carry
   `lesser k`, where `lesser k` is the `k`-th prime `p` such that `p + 2` is prime;
2. the FORMULA note by Amiram Eldar (Oct 15 2020), from Platt and Trudgian (2020): the sum
   `Sum_{n >= 1} 1 / a(n)` converges into the interval `(1.840503, 2.288490)` (a proved bound;
   the conjectured exact value is Brun's constant A065421, not asserted here).
-/

namespace OMA.S_oeis_a077800

/-- The `k`-th prime `p` such that `p + 2` is also prime (the lesser twin, 1-indexed). -/
noncomputable def lesser (k : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ Nat.Prime (p + 2)) (k - 1)

/-- OEIS A077800: the twin-prime pairs flattened as `p, p + 2` (1-indexed). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n % 2 = 1 then lesser ((n + 1) / 2) else lesser (n / 2) + 2

/-- The interleaving formula and the recorded reciprocal-sum bound. -/
theorem main :
    (∀ k : ℕ, 0 < k →
        a (2 * k - 1) = lesser k ∧ a (2 * k) = lesser k + 2) ∧
    (∃ S : ℝ, HasSum (fun n : ℕ => (1 : ℝ) / a (n + 1)) S ∧
        1.840503 < S ∧ S < 2.288490) := by
  sorry

end OMA.S_oeis_a077800
