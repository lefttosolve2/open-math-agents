import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Step `Erdos396…H2.R3.H1.R1`: split on exact divisibility

`H1` of that reduction is a floor-division inequality:

    ∀ n p j : ℕ, 0 < p → 2 * (n / p ^ j) ≤ (2 * n) / p ^ j

The split is on whether `p ^ j` **divides `n` exactly**:

* `H1` — `p ^ j ∣ n`: then `n / p ^ j` is exact, so `2 * (n / p ^ j) = 2 * n / p ^ j` by multiplicativity of division on
  exact quotients. The inequality becomes an **equality**, and the branch is a computation about division distributing over
  multiplication.
* `H2` — `p ^ j ∤ n`: then `n / p ^ j` truncates, and the two sides differ by the floor slack. The claim becomes a genuine
  inequality: doubling before dividing gives at least as much as dividing then doubling, because the truncation loses at most
  one unit before doubling but up to a full unit per copy after. This is where the content lies.

**Why not the obvious boundary splits.** Splitting at `p = 1`, `j = 0`, or `n = 0` would each make one branch read
`2 * n ≤ 2 * n` — **reflexive**, hence exactly the trivial branch the linter rejected at round 696. Likewise a split at the
point where the inequality is tight. The divisibility dichotomy avoids all of these: in neither branch is the inequality true by
reflexivity, and the branches differ in whether it is an equality or a strict comparison with computable slack.

**Round 696's check:** the conclusion predicate is `2 * (n / p ^ j) ≤ (2 * n) / p ^ j`. Neither branch's hypotheses contain it
(the hypotheses are `0 < p` plus the divisibility condition). No `P → P`.

Both branches are nonempty (`p = 2, j = 1, n = 4` gives exact division; `p = 2, j = 1, n = 3` does not), so no empty branch.

**Rules checked before writing:** parent declares
`namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3`; its `open Finset` is repeated below (round 621); both
branches nonempty (round 506/620); decidable axis (`Nat.dvd` is decidable), no witness (round 509); no existential constant
(round 582/594); no `let` (round 486).

**Verbatim copy** of `0 < p → 2 * (n / p ^ j) ≤ (2 * n) / p ^ j` (rounds 668–669) — note the parenthesisation differs on the
two sides (`2 * (n / p^j)` versus `(2 * n) / p^j`), which is precisely what the inequality is about.
-/

-- Reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R3.H1.R1 of step
-- Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R3.H1
-- Credit: @thread3d

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3_H1_R1

open Finset

/-- The exact-division case, where the inequality is an equality. -/
def H1 : Prop :=
  ∀ n p j : ℕ, 0 < p → p ^ j ∣ n → 2 * (n / p ^ j) ≤ (2 * n) / p ^ j

/-- The non-exact case, where the floor slack is the content. -/
def H2 : Prop :=
  ∀ n p j : ℕ, 0 < p → ¬ p ^ j ∣ n → 2 * (n / p ^ j) ≤ (2 * n) / p ^ j

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro h1 h2 n p j hp
  by_cases h : p ^ j ∣ n
  · exact h1 n p j hp h
  · exact h2 n p j hp h

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3_H1_R1
