import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R2_H2_R1
import Mathlib

/-!
# Step `Erdos1052…R9.H2.R2.H2.R1.H2.R1`: split off the first conjunct of a three-way conclusion

`H2` of that reduction has a **three-fold conjunction at depth 0** of its conclusion:

    ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
      5 ≤ padicValNat 2 n → ¬ 3 ∣ n →
      12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 10 ≤ (n.primeFactors.erase 2).card

Right-associated, the conclusion is `A ∧ (B ∧ C)` with

| | statement | kind |
|---|---|---|
| `A` | `12 ≤ padicValNat 2 n` | lower bound on a derived quantity |
| `B` | `Even (padicValNat 2 n)` | parity of the same quantity |
| `C` | `10 ≤ (n.primeFactors.erase 2).card` | cardinality bound on a filtered set |

The split isolates **`A`** from `B ∧ C`.

**The three conjuncts are different kinds of claim about the same `n`** — a bound, a parity, and a cardinality — so this is the round-929/930 rung: asymmetric on kind
rather than on value. And they are all about `padicValNat 2 n` or a set derived from `n`, so the split separates "how big is the 2-adic valuation" from "is it even" and
"how many odd prime factors".

**A `∧` inside a hypothesis is not the conclusion's conjunction.** The first hypothesis is `(0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)` — a
conjunction in *premise* position. It is not splittable (a premise conjunction would have to be *used*, not *proved*), and it is not what this reduction splits.

> That is the round-927 lesson in the opposite direction: there the `∧` was in a set-builder; here it is in a hypothesis. Both are non-conclusion positions, and my
> scans kept flagging them.

**Notation reproduced exactly:**
* `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)` — a big-operator with a `∈` binder and a parenthesised body.
* `n.primeFactors.erase 2` — `erase`, not `filter (· ≠ 2)`.
* `padicValNat 2 n` — the 2-adic valuation, applied as a function.

**No truncated subtraction, no casts, no `∃`** in the conclusion — a clean target after several dense ones.

**Occupancy verified per path**; absent.

Both branches substantive: `A` is a numeric bound, `B ∧ C` a parity-plus-cardinality obligation.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H2_R1`; the `open` set was verified by grep and repeated (round 621).
Namespace convention verified by the check (round 856). No `let`, no `∀ᶠ`; verbatim copy with full lines read.
-/

-- Reduction Erdos1052.erdos_1052.R9.H2.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R9.H2.R2.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H2_R1_H2_R1

/-- The first conjunct: the 2-adic valuation is at least `12`. -/
def H1 : Prop :=
  ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    5 ≤ padicValNat 2 n → ¬ 3 ∣ n → 12 ≤ padicValNat 2 n

/-- The remaining two conjuncts: parity and odd-prime-factor count. -/
def H2 : Prop :=
  ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    5 ≤ padicValNat 2 n → ¬ 3 ∣ n →
    Even (padicValNat 2 n) ∧ 10 ≤ (n.primeFactors.erase 2).card

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hperf h5 h3
  exact ⟨h1 n hperf h5 h3, (h2 n hperf h5 h3).1, (h2 n hperf h5 h3).2⟩

end OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H2_R1_H2_R1
