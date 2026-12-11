import OMAReductions.R_oeis_a394431_R1
import Mathlib

/-!
# Step `oeis-a394431.R1.H2.R1`: split off the least admissible `n = 9`

`H2` of that reduction bounds every maximiser from below:

    ∀ n : ℕ, 8 < n → ∀ m ∈ {b | maximizer n b}, (n/2+1) ≤ m

The hypothesis `8 < n` is a legible lower bound with no upper bound, so its least element is `9`. The split is by `n = 9` versus `n ≠ 9`.

**Round 830's legibility rule**: legible lower bound → cut at the bound. Strictness gives `9` rather than `8` (sixth instance of the strictness rule).

**The opaque predicate blocks only the variables that remain free** (round 839's refinement). Here `m` is *bound* by the `∀ m ∈ …` — it is not a free
parameter, so the membership hypothesis constrains nothing that could serve as an axis. The only free variable is `n`, and its constraint `8 < n` is
fully legible. So the split proceeds on `n`.

That is the sibling of round 839's case, and the pair makes the distinction clean:

| round | free variables | bound variable inside opaque predicate | axis |
|---|---|---|---|
| 839 | `n` only (`b` supplied as `(n/2+1)`) | `b` | `n` |
| **840** | `n` only (`m` universally bound) | `m` | `n` |

In both, the opaque `maximizer n _` constrains a variable that is not available to split — once because the statement supplies it, once because a
quantifier binds it. Same conclusion, different mechanism.

**The term `(n/2+1)` reproduced exactly** — natural division by `2` then `+ 1`, no spaces, on both the hypothesis side of the bound and the comparison
`(n/2+1) ≤ m`. The composition hazard of round 839 applies identically.

**Round 825/833's conclusion test:** the conclusion `(n/2+1) ≤ m` mentions no parity and no bound usable as an axis; the axis `n` is a hypothesis
variable and splitting does not settle the inequality.

Both branches are nonempty (`n = 9` and `n = 10`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a394431_R1` with `open OMA.S_oeis_a394431`, repeated below (round 621 —
`maximizer` unqualified). **Addressability needed no test**: round 839 established this parent is addressable via its `H1`, and round 748's per-parent
rule classifies `H2` as well. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731).
-/

-- Reduction oeis-a394431.R1.H2.R1 of step oeis-a394431.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a394431_R1_H2_R1

open OMA.S_oeis_a394431

/-- The least admissible `n = 9`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → n = 9 → ∀ m ∈ {b | maximizer n b}, (n/2+1) ≤ m

/-- The remaining range `n ≠ 9`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → n ≠ 9 → ∀ m ∈ {b | maximizer n b}, (n/2+1) ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a394431_R1.H2 := by
  intro h1 h2 n h8
  by_cases h : n = 9
  · exact h1 n h8 h
  · exact h2 n h8 h

end OMA.R_oeis_a394431_R1_H2_R1
