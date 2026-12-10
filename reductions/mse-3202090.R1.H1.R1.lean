import OMAReductions.R_mse_3202090_R1
import Mathlib

/-!
# Step `mse-3202090.R1.H1.R1`: split off the first conjunct of a four-way conclusion

`H1` of that reduction has a **four-fold conjunction at depth 0** of its conclusion:

    ∀ p q n m : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p → 1 < n → 1 < m →
      p ^ n - p = q ^ m - q →
      (¬ p ^ 2 ∣ q ^ (p - 1) - 1) ∧ (¬ q ^ 2 ∣ p ^ (q - 1) - 1) ∧
      (¬ p ∣ m - 1) ∧ (¬ q ∣ n - 1)

`∧` is right-associative, so the conclusion is `A ∧ (B ∧ (C ∧ D))` with

| | statement | meaning |
|---|---|---|
| `A` | `¬ p ^ 2 ∣ q ^ (p - 1) - 1` | `q^(p-1) ≢ 1 (mod p²)` |
| `B` | `¬ q ^ 2 ∣ p ^ (q - 1) - 1` | `p^(q-1) ≢ 1 (mod q²)` |
| `C` | `¬ p ∣ m - 1` | `m ≢ 1 (mod p)` |
| `D` | `¬ q ∣ n - 1` | `n ≢ 1 (mod q)` |

The split isolates **`A`** from the three-fold remainder `B ∧ (C ∧ D)`. That is the asymmetric rung of the quality ladder (round 816's form): a single atomic claim against a
conjunction.

**Splitting off the first conjunct is the only clean option for a right-associated chain.** `A ∧ (B ∧ (C ∧ D))` has `A` as a syntactic unit and `B ∧ (C ∧ D)` as another;
splitting "in the middle" would require reassociating, which changes the term.

**Five truncated subtractions, all reproduced exactly:**

| term | form |
|---|---|
| `p ^ n - p` | `(p ^ n) - p` |
| `q ^ m - q` | `(q ^ m) - q` |
| `q ^ (p - 1) - 1` | `(q ^ (p - 1)) - 1` |
| `p ^ (q - 1) - 1` | `(p ^ (q - 1)) - 1` |
| `m - 1`, `n - 1` | truncated |

So the statement carries **six** truncated subtractions, the most in any target copied. Every one is `ℕ`-truncated, and the hypotheses `1 < n`, `1 < m`, `p.Prime`, `q.Prime`
together ensure `n ≥ 2`, `m ≥ 2`, `p ≥ 2`, `q ≥ 2` — so none reaches its floor. That is the round-878/913 check, completed: the truncations are **unreachable** given the
filters.

**Note `q < p` among the hypotheses** — a relative bound, which per round 917 supplies no admissible-set axis. And indeed this split is structural (a conjunction), not a
parameter peel, so no axis is needed.

**The numeral `2` in `p ^ 2` and `q ^ 2`** is the square in the mod-square conditions; it must not be confused with the `2` in `p ^ (p - 1)`-style exponents (there is none
here) or with the `1` in `- 1`.

**Occupancy verified per path**; absent.

Both branches substantive: `A` is a specific congruence statement, and `B ∧ (C ∧ D)` is a genuine three-part obligation.

**Rules checked before writing:** parent declares `namespace OMA.R_mse_3202090_R1` and an `open`; repeated below (round 621). Namespace convention verified by the check
(round 856). No `let`, no `∀ᶠ`, no `∃` in the conclusion; verbatim copy with full lines read.
-/

-- Reduction mse-3202090.R1.H1.R1 of step mse-3202090.R1.H1
-- Credit: @thread3d

namespace OMA.R_mse_3202090_R1_H1_R1

open OMA.S_mse_3202090

/-- The first conjunct: `q ^ (p - 1) ≢ 1 (mod p ^ 2)`. -/
def H1 : Prop :=
  ∀ p q n m : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p → 1 < n → 1 < m →
    p ^ n - p = q ^ m - q →
    ¬ p ^ 2 ∣ q ^ (p - 1) - 1

/-- The remaining three conjuncts. -/
def H2 : Prop :=
  ∀ p q n m : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p → 1 < n → 1 < m →
    p ^ n - p = q ^ m - q →
    (¬ q ^ 2 ∣ p ^ (q - 1) - 1) ∧ (¬ p ∣ m - 1) ∧ (¬ q ∣ n - 1)

theorem main : H1 → H2 → OMA.R_mse_3202090_R1.H1 := by
  intro h1 h2 p q n m hp hq hop hoq hqp hn hm heq
  exact ⟨h1 p q n m hp hq hop hoq hqp hn hm heq,
         (h2 p q n m hp hq hop hoq hqp hn hm heq).1,
         (h2 p q n m hp hq hop hoq hqp hn hm heq).2.1,
         (h2 p q n m hp hq hop hoq hqp hn hm heq).2.2⟩

end OMA.R_mse_3202090_R1_H1_R1
