import OMAReductions.R_oeis_a354575_R1
import Mathlib

/-!
# Step `oeis-a354575.R1.H1.R1`: split the set equality into its two inclusions

`H1` of that reduction identifies the fixed points of the sequence:

    {n : ℕ | 1 ≤ n ∧ a n = n} = {1, 2, 8, 35}

A set **equality** decomposes into its two inclusions:

* `H1` — `{n | 1 ≤ n ∧ a n = n} ⊆ {1, 2, 8, 35}`: every fixed point is one of the four listed values. This is the **restrictive**
  direction — it bounds the fixed-point set.
* `H2` — `{1, 2, 8, 35} ⊆ {n | 1 ≤ n ∧ a n = n}`: each of the four values is a fixed point. These are four concrete verifications.

Neither implies the other, and `main` is `Set.Subset.antisymm h1 h2` — antisymmetry of the subset relation, which is trivial glue.

**A eleventh split kind: set equality via antisymmetry.** This is the same *structural* class as `↔` and `∃!` — a defined connective or
relation whose two components are both required, with no choice and no shared witness:

| form | decomposes into | glue |
|---|---|---|
| `P ↔ Q` | `P → Q`, `Q → P` | `⟨·,·⟩` |
| `∃! n, P n` | `∃ n, P n`, `∀ n n', …` | witness extraction |
| **`S = T`** | **`S ⊆ T`, `T ⊆ S`** | **`antisymm`** |

The asymmetry between the two halves is characteristic: `H1` here is a bound on a set, `H2` is four evaluations. So the split separates
"nothing else is a fixed point" from "these four are", which is exactly how such a claim would be proved.

**The literal set `{1, 2, 8, 35}` must be reproduced exactly.** Four specific numerals, and the set is a `Set ℕ` by the notation's expected
type. A transposed digit would compile and assert a different theorem — the same invisible-error class as rounds 760/763/770, but with four
values rather than one.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no parameter split, no disjunction. The decomposition is on the relation
`=` applied to sets.

Both directions are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a354575_R1` with `open OMA.S_oeis_a354575`, repeated below
(round 621 — `a` is used unqualified). The set-builder `{n : ℕ | 1 ≤ n ∧ a n = n}` and the literal `{1, 2, 8, 35}` are both written in the
parent's notation, so the `=` is a `Set` equality (`Set.Subset.antisymm` applies) rather than a `Finset` equality.

**Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `{n : ℕ | 1 ≤ n ∧ a n = n} = {1, 2, 8, 35}` with
full lines read (round 731).
-/

-- Reduction oeis-a354575.R1.H1.R1 of step oeis-a354575.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a354575_R1_H1_R1

open OMA.S_oeis_a354575

/-- Every fixed point is one of the four listed values. -/
def H1 : Prop :=
  {n : ℕ | 1 ≤ n ∧ a n = n} ⊆ {1, 2, 8, 35}

/-- Each of the four listed values is a fixed point. -/
def H2 : Prop :=
  ({1, 2, 8, 35} : Set ℕ) ⊆ {n : ℕ | 1 ≤ n ∧ a n = n}

theorem main : H1 → H2 → OMA.R_oeis_a354575_R1.H1 := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a354575_R1_H1_R1
