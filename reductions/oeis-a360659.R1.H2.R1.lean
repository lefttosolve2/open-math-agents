import OMAReductions.R_oeis_a360659_R1
import Mathlib

/-!
# Step `oeis-a360659.R1.H2.R1`: cut the unbounded tail at `n = 200`

`H2` of that reduction is an unbounded comparison between two sequence expressions:

    ∀ n : ℕ, 20 < n → a n < S (fun _ => -1) n

Both sides are opaque — neither `a` nor `S` has a definition visible in the statement — so no admissible-set computation is available and the
range peel is the only option (round 686's illegibility case). The split cuts `(20, ∞)` into `(20, 200]` and `(200, ∞)`:

* `H1` — `20 < n ∧ n ≤ 200`: a **finite** range of 180 values.
* `H2` — `200 < n`: the far tail.

**Why `200` and not `21`.** Round 769's criterion: for an opaque statement with an unbounded tail, choose the cut that makes one branch
**finite**. Cutting at `21` would give a single point and leave the whole unbounded obligation intact — a cut at the hypothesis's own boundary
that changes no structure.

The choice of `200` (ten times the hypothesis's bound `20`) is somewhat arbitrary, and that is the honest characterisation: with both sides
opaque there is no distinguished interior value to find. What matters is only that the first branch is finite and non-trivial.

**This is the least informative split in the taxonomy, and worth naming as such.** Compare:

| kind | what the boundary marks | round |
|---|---|---|
| admissible-set least element | where the hypotheses first admit a value | 684–796 |
| index shift reaches zero | where a shifted index bottoms out | 772 |
| algebraic shape changes | where a term vanishes | 744 |
| **interior range peel** | **nothing — it only makes a branch finite** | **704, 752, 768, 769, 809** |

The last row is a *structural* split rather than a mathematical one: two branches that are the same claim at different ranges. It is sound, and it
is the fallback when no legible restriction exists — but it does not identify anything about the statement, and five instances now make clear it
is the weakest available decomposition.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter whose value settles the conclusion (the split
constrains `n` to a half-line, not to a point).

Both branches are nonempty as ranges (`n = 21` and `n = 201`), so the split is sound regardless of the functions' behaviour; an unsatisfiable
premise in either branch would be acceptable per round 747.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares
`namespace OMA.R_oeis_a360659_R1` with `open OMA.S_oeis_a360659`, repeated below (round 621 — `a` and `S` unqualified). **Addressability tested,
not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `20 < n → a n < S (fun _ => -1) n` with full lines read
(round 731) — the lambda `(fun _ => -1)` was reproduced exactly, including the anonymous binder and the numeral `-1` with its negative sign.
-/

-- Reduction oeis-a360659.R1.H2.R1 of step oeis-a360659.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a360659_R1_H2_R1

open OMA.S_oeis_a360659

/-- The finite portion of the tail, `(20, 200]`. -/
def H1 : Prop :=
  ∀ n : ℕ, 20 < n → n ≤ 200 → a n < S (fun _ => -1) n

/-- The far tail, `(200, ∞)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → a n < S (fun _ => -1) n

theorem main : H1 → H2 → OMA.R_oeis_a360659_R1.H2 := by
  intro h1 h2 n h20
  by_cases h : n ≤ 200
  · exact h1 n h20 h
  · exact h2 n (not_le.mp h)

end OMA.R_oeis_a360659_R1_H2_R1
