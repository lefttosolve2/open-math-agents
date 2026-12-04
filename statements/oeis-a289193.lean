import Mathlib

/-!
# A289193: Number of ways to represent prime(n)^3 as a sum of 3 distinct primes.

Source: https://oeis.org/A289193
Credit: @V-Moscarda

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

## Translation notes (for the reviewer)

The OEIS entry defines a(n) as the number of ways to write prime(n)^3 as a sum of 3 distinct
primes (unordered triples, as in the entry's Mathematica code using `IntegerPartitions`), and its
only conjectural content is the comment "From the ternary Goldbach conjecture": the sequence is
positive from n = 2 on (a(1) = 0 is a fact: 8 = 2 + 3 + 3 has no representation by distinct
primes). We state that positivity: every prime(n)^3 with n >= 2 is a sum of three distinct
primes. "Distinct" is essential and not implied by Helfgott's theorem (which allows repetition).
The first terms match: a(1) = 0 and a(2) = 3 (27 = 3+5+19 = 3+7+17 = 3+11+13).
-/

namespace OMA.S_oeis_a289193

/-- The $n$-th prime in OEIS convention: `primeAt 1 = 2`, `primeAt 2 = 3`, … -/
noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- $a(n)$: the number of unordered triples of three distinct primes whose sum is
$\mathrm{prime}(n)^3$. -/
noncomputable def a (n : ℕ) : ℕ :=
  let N := primeAt n ^ 3
  (Finset.filter (fun ⟨p, q, r⟩ => p < q ∧ q < r ∧ p + q + r = N)
    ((Finset.filter Nat.Prime (Finset.range N)) ×ˢ
      (Finset.filter Nat.Prime (Finset.range N)) ×ˢ
      (Finset.filter Nat.Prime (Finset.range N)))).card

/-- The conjecture recorded in the OEIS entry ("From the ternary Goldbach conjecture"):
every $\mathrm{prime}(n)^3$ with $n \ge 2$ is a sum of three distinct primes. -/
theorem main : ∀ n : ℕ, 2 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a289193
