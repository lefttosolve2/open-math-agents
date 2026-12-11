import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Step `Erdos396…H2.R3.H2.R1`: split off the least admissible exponent

`H2` of that reduction says the quotient vanishes once the exponent passes the base-`p` logarithm:

    ∀ n p : ℕ, p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j → (2 * n) / p ^ j = 0

The hypotheses `p.Prime`, `0 < n` and `Nat.log p (2 * n) < j` together admit the exponents strictly above `log_p (2n)`, whose
least element is `Nat.log p (2 * n) + 1`. The split is at that value:

* `H1` — `j = Nat.log p (2 * n) + 1`: the **first** exponent at which the quotient can vanish. Here `p ^ j > 2 * n` holds
  "just barely" — by one power — so the vanishing is the tight instance of the claim.
* `H2` — `j ≠ Nat.log p (2 * n) + 1`, so `j ≥ log_p (2n) + 2`: larger exponents, where `p ^ j` exceeds `2n` by at least a
  full additional factor of `p` and the vanishing is easier.

**The boundary is read off the hypothesis, not chosen.** `Nat.log p (2 * n) < j` is an inequality, so unlike the parity or
squarefreeness cases the admissible set is `{j | j > log_p (2n)}` — an upward ray whose least element is `log_p (2n) + 1`. That
is the round-684 admissible-set rule applied to an *inequality* hypothesis rather than a class-membership one; the resulting
boundary is a term involving `n` and `p` rather than a numeral, which is why it is worth stating separately in the two branches
rather than as `n = k` for fixed `k`.

**Round 696's check:** the conclusion predicate is `(2 * n) / p ^ j = 0`. Neither branch has it among the hypotheses (`p.Prime`,
`0 < n`, the log inequality, and the split condition). No `P → P`.

Both branches are nonempty (`j = log_p(2n) + 1` and `j = log_p(2n) + 2` both satisfy the hypothesis), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos396_…_H2_R3`; its `open Finset` is repeated below
(round 621); both branches nonempty (round 506/620); decidable axis, no witness (round 509); no existential constant
(round 582/594); no `let` (round 486).

**Verbatim copy** of `p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j → (2 * n) / p ^ j = 0` (rounds 668–669), preserving the
argument order of `Nat.log p (2 * n)`.

This is the sibling of round 708's `H1` in the same parent — the warm-sibling pattern of rounds 692–695, which gives a ~19 s
build rather than the 59 s of a cold opening.
-/

-- Reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R3.H2.R1 of step
-- Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R3.H2
-- Credit: @thread3d

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3_H2_R1

open Finset

/-- The least admissible exponent `log_p (2n) + 1`. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j →
    j = Nat.log p (2 * n) + 1 → (2 * n) / p ^ j = 0

/-- The larger exponents. -/
def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j →
    j ≠ Nat.log p (2 * n) + 1 → (2 * n) / p ^ j = 0

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3.H2 := by
  intro h1 h2 n p hp hn j hj
  by_cases h : j = Nat.log p (2 * n) + 1
  · exact h1 n p hp hn j hj h
  · exact h2 n p hp hn j hj h

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3_H2_R1
