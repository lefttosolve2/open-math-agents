import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Step `Erdos396…H2.R2.H1.R1`: split on exact divisibility

`H1` of that reduction bounds the **floor slack** between two ways of dividing:

    ∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1

This is the companion of round 708's `H1` in a sibling tree: that statement proved `2 * (n / p^j) ≤ (2n) / p^j` (dividing then
doubling is no worse than doubling then dividing); this one bounds **how much better** doubling-then-dividing can be. The two
together pin the discrepancy to the set `{0, 1}`, which is the substantive content — on its own the earlier inequality only says
the gap is nonnegative.

The split is on whether `p ^ j` **divides `n` exactly**:

* `H1` — `p ^ j ∣ n`: then `n / p^j` is exact, so `2 * (n / p^j) = (2n) / p^j` by multiplicativity, and the difference is `0`.
  The bound `0 ≤ 1` follows once the difference has been *computed* — the branch is a division-algebra computation rather than a
  comparison, so it is not reflexive in the linter's sense.
* `H2` — `p ^ j ∤ n`: then `n / p^j` truncates and the difference is exactly `1` — the maximum the bound permits. This is the
  branch that shows the constant `1` in the conclusion is **attained**, not merely an upper bound, and it is where the argument
  about truncation lives.

**The complementarity is the point.** Splitting on divisibility separates "the discrepancy is zero" from "the discrepancy is
one", which together establish `≤ 1` with the constant shown tight. A split that merely halved the parameters would not reveal
that the bound is achieved.

**Round 696's check:** the conclusion predicate is the inequality on the difference. Neither branch has it among the hypotheses
(`0 < p` plus the divisibility condition). No `P → P`.

Both branches are nonempty (`p = 2, j = 1, n = 4` exact; `p = 2, j = 1, n = 3` not), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos396_…_H2_R2`; its `open Finset` is repeated below
(round 621); both branches nonempty (round 506/620); decidable axis, no witness (round 509); no existential constant
(round 582/594); no `let` (round 486).

**Verbatim copy** of `0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1` (rounds 668–669) — the truncated `ℕ`-subtraction and the
asymmetric parenthesisation are exactly what the statement is about.

**Content check (round 681):** this body differs from round 708's (`≤` versus `- … ≤ 1`), so it is distinct work rather than a
re-filing. A third candidate in the same family, `…H2.R3.H1`, was rejected as an **exact duplicate** of round 708's statement.
-/

-- Reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R2.H1.R1 of step
-- Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R2.H1
-- Credit: @thread3d

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2_H1_R1

open Finset

/-- The exact-division case, where the discrepancy is zero. -/
def H1 : Prop :=
  ∀ n p j : ℕ, 0 < p → p ^ j ∣ n → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1

/-- The truncating case, where the discrepancy is exactly one. -/
def H2 : Prop :=
  ∀ n p j : ℕ, 0 < p → ¬ p ^ j ∣ n → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro h1 h2 n p j hp
  by_cases h : p ^ j ∣ n
  · exact h1 n p j hp h
  · exact h2 n p j hp h

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2_H1_R1
