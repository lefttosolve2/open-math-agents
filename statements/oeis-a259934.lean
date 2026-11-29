import Mathlib

/-!
# A259934: uniqueness of the infinite A049820-chain starting at 0

Source: https://oeis.org/A259934

`A049820(n) = n - d(n)`, where `d(n) = A000005(n)` is the number of divisors of `n` (offset 1, so
defined for `n ≥ 1`). A259934 is an infinite sequence with `a(0) = 0` and `A049820(a(k)) = a(k-1)`
for all `k ≥ 1`. V. S. Guba (2015) proved that such a sequence exists. The entry asks whether it is
unique: "Numerical evidence suggests that it may also be unique -- is it? All terms below 10^10 are
defined uniquely."

`main` states uniqueness: any two such sequences coincide.
- The terms `a(k)` with `k ≥ 1` are required to be positive, the domain of A049820. Without this,
  the constant sequence `0` would satisfy the recursion in Lean, because
  `0 - (Nat.divisors 0).card = 0`.
- `n - d(n)` never truncates for `n ≥ 1`, because `d(n) ≤ n`.
-/

namespace OMA.S_oeis_a259934

/-- `a` is an infinite sequence with `a 0 = 0` and `A049820 (a (k + 1)) = a k` for every `k`,
all terms after the first being positive. -/
def IsChain (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ ∀ k : ℕ, 0 < a (k + 1) ∧ a (k + 1) - (a (k + 1)).divisors.card = a k

theorem main : ∀ a b : ℕ → ℕ, IsChain a → IsChain b → a = b := by
  sorry

end OMA.S_oeis_a259934
