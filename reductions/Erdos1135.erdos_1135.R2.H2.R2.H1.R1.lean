import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R2
import Mathlib

/-!
# Step `Erdos1135…R2.H2.R2.H1.R1`: split off the least admissible cardinality `S.card = 95`

`H1` of that reduction excludes one specific exponential identity:

    ∀ (k n : ℕ) (S : Finset ℕ), 2048 < n → S ⊆ range k → 95 ≤ S.card → S.card ≤ 134 →
      3 ^ S.card < 2 ^ k → 2 ^ k * 2048 ^ S.card ≤ 6145 ^ S.card →
      2 ^ k * n ≠ 3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card

The hypotheses `95 ≤ S.card` and `S.card ≤ 134` bound the **cardinality** two-sidedly, so the least admissible value of `S.card` is **`95`**. The split
is by `S.card = 95` versus `S.card ≠ 95`.

* `H1` — `S.card = 95`: the claim is the disequality at the smallest admissible cardinality.
* `H2` — `S.card ≠ 95`: the remaining forty cardinalities `96 … 134`.

**The split is on a derived quantity, not on a parameter.** Every recent round split on a bound variable (`n`, `k`, `d`, `c`); here the cut is on
`S.card`, a **function of the hypothesis's own variable `S`**. That is legitimate because `S.card` is decidable and the hypotheses bound it
two-sidedly — so the same admissible-set rule applies, with `S.card` playing the role the variable usually plays.

This is the second value-level cut in the lane (round 770 cut on `a n`), and it is a stronger case than that one: there the value was constrained by
`Odd (a n)`, a parity predicate; here it is constrained by **two explicit inequalities**, which give a two-sided range and hence a genuine least
element rather than a mere parity split.

**The bound order is ascending this time** — `95 ≤ S.card` before `S.card ≤ 134` — the round-753/758/828 order trap in its benign orientation.
Checked rather than assumed, since two of the last four targets had the upper bound written first.

**Neither bound is redundant.** `95 ≤ S.card` alone would leave the set unbounded above, making a finite cardinality split impossible; `S.card ≤ 134`
alone would put the minimum at `0`. Together they give the interval `[95, 134]`, and both are repeated in both branches.

**The conclusion is a long disequality with a `Finset.sum` on the right.** It mentions no parity, no primality, and no bound usable as a split
condition (rounds 825–827's test), so no axis is blocked and none is suggested — the cardinality split is the only available one.

**The `Finset.filter` subterm must be reproduced.** The summand is `2 ^ i * 3 ^ (S.filter fun j => i < j).card`: the exponent is the *cardinality*
of `S` filtered by `i < j`, i.e. `3` raised to the number of elements above `i`. Writing `3 ^ (S.filter …)` without `.card` would be ill-typed, and
reversing the comparison to `j < i` would count the elements *below* `i` — a different and still-compiling statement.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, and the split does not settle the disequality (it fixes the
cardinality, not the identity).

Both branches are nonempty as cardinality ranges (`95` and `96`), so the split is sound.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R2` with **`open Finset`**, repeated below
(round 621 — `range`, `filter`, `∑` over a `Finset` all need it). **Addressability tested, not inferred**: a new parent (round 748's per-parent
rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the six-hypothesis chain and the conclusion with full lines
read (round 731) — the numeral `6145` and the filter comparison `i < j` were each checked individually.
-/

-- Reduction Erdos1135.erdos_1135.R2.H2.R2.H1.R1 of step Erdos1135.erdos_1135.R2.H2.R2.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H1_R1

open Finset

/-- The least admissible cardinality `S.card = 95`. -/
def H1 : Prop :=
  ∀ (k n : ℕ) (S : Finset ℕ), 2048 < n → S ⊆ range k → 95 ≤ S.card → S.card ≤ 134 →
    3 ^ S.card < 2 ^ k → 2 ^ k * 2048 ^ S.card ≤ 6145 ^ S.card → S.card = 95 →
    2 ^ k * n ≠ 3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card

/-- The remaining cardinalities `96 … 134`. -/
def H2 : Prop :=
  ∀ (k n : ℕ) (S : Finset ℕ), 2048 < n → S ⊆ range k → 95 ≤ S.card → S.card ≤ 134 →
    3 ^ S.card < 2 ^ k → 2 ^ k * 2048 ^ S.card ≤ 6145 ^ S.card → S.card ≠ 95 →
    2 ^ k * n ≠ 3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R2.H1 := by
  intro h1 h2 k n S hn hsub h95 h134 hlt hle
  by_cases h : S.card = 95
  · exact h1 k n S hn hsub h95 h134 hlt hle h
  · exact h2 k n S hn hsub h95 h134 hlt hle h

end OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H1_R1
