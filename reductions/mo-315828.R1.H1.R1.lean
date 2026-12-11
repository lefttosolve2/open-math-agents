import OMAReductions.R_mo_315828_R1
import Mathlib

/-!
# Step `mo-315828.R1.H1.R1`: split off the left endpoint `n = 0`

`H1` of that reduction asserts that no partition number up to `30` is a perfect power with exponent at least `2`:

    ∀ n b e : ℕ, n ≤ 30 → 2 ≤ b → 2 ≤ e → Fintype.card (Nat.Partition n) ≠ b ^ e

The hypothesis `n ≤ 30` is a **single upper bound** with no lower bound, so the admissible set of `n` is `[0, 30]` and its least element is `0`
(round 812's minimal case). The split is by `n = 0` versus `n ≠ 0`:

* `H1` — `n = 0`: the claim is `card(Partition 0) ≠ b ^ e`.
* `H2` — `n ≠ 0`, so `1 ≤ n ≤ 30`: the remaining thirty indices.

**The `n = 0` branch is not merely the boundary — it is the branch that is easy to prove, for a structural reason.**
`card(Partition 0) = 1` (the empty partition), while `2 ≤ b` and `2 ≤ e` force `b ^ e ≥ 4`. So `1 ≠ b ^ e` holds for *every* admissible `b, e` without
knowing anything about partition numbers. The branch is discharged by a bound on `b ^ e` rather than by a computation about partitions.

That is a different and better reason to split at the endpoint than the recent rounds have had:

| round | why the endpoint | is the branch easy? |
|---|---|---|
| 730, 755, 757, 762, 765 | hand-checkable instance | yes, by computation |
| 812 | least admissible value | no special ease |
| **826** | **least admissible, and the branch follows from the `b, e` bounds alone** | **yes, structurally** |

So the endpoint here is distinguished by the *interaction* of the hypotheses, not by being first.

**Three bounds repeated in both branches** — `n ≤ 30`, `2 ≤ b`, `2 ≤ e`. The `b` and `e` bounds are what make the `n = 0` branch provable, and dropping
either would break it: with `b = 1` we would have `b ^ e = 1 = card(Partition 0)`, making the branch false.

**The disequality conclusion blocks several axes.** `Fintype.card (Nat.Partition n) ≠ b ^ e` mentions no parity, no primality, and no bound that could
serve as a split condition — so round 825's "conclusion-predicate blocks the axis" check passes trivially (no axis is blocked) but also gives no
alternative. The parameter split on `n` is the only one available.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction; and the split does not settle the disequality.

Both branches are nonempty (`n = 0` and `n = 1`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_mo_315828_R1` with **no `open` line** (verified by grep, round 621), and the
statement uses `Fintype.card` and `Nat.Partition` fully qualified — reproduced as written. **Addressability tested, not inferred**: a new parent
(round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the three-hypothesis chain with full lines read
(round 731) — `Nat.Partition n` takes the index `n`, `Fintype.card` wraps the whole type, and `b ^ e` is the exponent; all three arities reproduced.
-/

-- Reduction mo-315828.R1.H1.R1 of step mo-315828.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_315828_R1_H1_R1

/-- The left endpoint `n = 0`. -/
def H1 : Prop :=
  ∀ n b e : ℕ, n ≤ 30 → 2 ≤ b → 2 ≤ e → n = 0 → Fintype.card (Nat.Partition n) ≠ b ^ e

/-- The remaining range `n ≠ 0`. -/
def H2 : Prop :=
  ∀ n b e : ℕ, n ≤ 30 → 2 ≤ b → 2 ≤ e → n ≠ 0 → Fintype.card (Nat.Partition n) ≠ b ^ e

theorem main : H1 → H2 → OMA.R_mo_315828_R1.H1 := by
  intro h1 h2 n b e h30 hb he
  by_cases h : n = 0
  · exact h1 n b e h30 hb he h
  · exact h2 n b e h30 hb he h

end OMA.R_mo_315828_R1_H1_R1
