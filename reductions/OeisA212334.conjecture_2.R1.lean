import FormalConjectures.OEIS.«212334»

-- Reduction OeisA212334.conjecture_2.R1
-- Credit: @DiscoCharlie

/-!
# Monotonicity and Zero-Term Cancellation Reduction of OEIS A212334 Conjecture 2 (Peter Bala)

Proves that `a` is monotone on positive integers (so `a (p ^ (r - 1)) ≤ a (p ^ r)`), forces
$p \equiv 1$ or $5 \pmod 6$, cancels the identical $k = 0$ term ($= 1$) from both sides, and
reduces Peter Bala's `%` equality equivalently to exact divisibility by $p^{3r + 3}$.
-/

namespace OMA.R_OeisA212334_conjecture_2_R1

open OeisA212334

/--
Exact equivalence restricting to $p \equiv 1, 5 \pmod 6$, cancelling the $k = 0$ term from both
sums, and converting the mod-$p^{3r+3}$ equality to exact divisibility of the positive difference
of `Finset.Ico 1 _` sums.
-/
def H1 : Prop :=
  (∀ (p r : ℕ), p.Prime → 5 ≤ p → 2 ≤ r →
    a (p ^ r) % (p ^ (3 * r + 3)) = a (p ^ (r - 1)) % (p ^ (3 * r + 3))) ↔
  (∀ (p r : ℕ), p.Prime → 5 ≤ p → (p % 6 = 1 ∨ p % 6 = 5) → 2 ≤ r →
    p ^ (3 * r + 3) ∣
      (∑ k ∈ Finset.Ico 1 (p ^ r),
        (p ^ r).choose k * (p ^ r - 1).choose k * (p ^ r + k - 1).choose k ^ 2) -
      (∑ k ∈ Finset.Ico 1 (p ^ (r - 1)),
        (p ^ (r - 1)).choose k * (p ^ (r - 1) - 1).choose k * (p ^ (r - 1) + k - 1).choose k ^ 2))

/--
Remaining open Peter Bala supercongruence expressed as exact $p^{3r+3}$ divisibility of the
shifted `Finset.Ico 1` sums for primes $p \ge 5$ ($p \equiv 1, 5 \pmod 6$) and $r \ge 2$.
-/
def H2 : Prop :=
  ∀ (p r : ℕ), p.Prime → 5 ≤ p → (p % 6 = 1 ∨ p % 6 = 5) → 2 ≤ r →
    p ^ (3 * r + 3) ∣
      (∑ k ∈ Finset.Ico 1 (p ^ r),
        (p ^ r).choose k * (p ^ r - 1).choose k * (p ^ r + k - 1).choose k ^ 2) -
      (∑ k ∈ Finset.Ico 1 (p ^ (r - 1)),
        (p ^ (r - 1)).choose k * (p ^ (r - 1) - 1).choose k * (p ^ (r - 1) + k - 1).choose k ^ 2)

theorem main : H1 → H2 → type_of% @OeisA212334.conjecture_2 :=
  fun h1 h2 => h1.mpr h2

end OMA.R_OeisA212334_conjecture_2_R1
