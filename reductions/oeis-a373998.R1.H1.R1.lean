import OMAReductions.R_oeis_a373998_R1
import Mathlib

/-!
# Step `oeis-a373998.R1.H1.R1`: split the set equality into its two inclusions

`H1` of that reduction identifies the fixed points of the sequence:

    {n : ℕ | 1 ≤ n ∧ a n = n} = {1, 2, 3, 8, 45, 51}

A set **equality** decomposes into its two inclusions (round 788's kind):

* `H1` — `{n | 1 ≤ n ∧ a n = n} ⊆ {1, 2, 3, 8, 45, 51}`: every fixed point is one of the six listed values. The **restrictive** direction.
* `H2` — `{1, 2, 3, 8, 45, 51} ⊆ {n | 1 ≤ n ∧ a n = n}`: each of the six is a fixed point — six concrete verifications.

Neither implies the other, and `main` is `Set.Subset.antisymm h1 h2`.

**Six elements rather than four (round 788 had `{1, 2, 8, 35}`).** The asymmetry between the halves grows with the set: `H1` remains a single
bound on a set, while `H2` is now six separate evaluations, each needing its own `a n = n` check. So the split's *value* is proportional to the
literal's size — the larger the enumerated set, the more the restrictive half is doing relative to the constructive half.

**Every numeral must be reproduced.** Six values, in ascending order: `1, 2, 3, 8, 45, 51`. A transposed or omitted digit would compile and
assert a different theorem — the invisible-error class of rounds 760/763/770/788, now with six chances to slip rather than four.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no parameter split, no disjunction. The decomposition is on `=` applied to
sets, as at round 788.

Both directions are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a373998_R1` with `open OMA.S_oeis_a373998`, repeated below
(round 621 — `a` unqualified). The set-builder and the literal are both in `Set` notation, so the `=` is a `Set` equality and
`Set.Subset.antisymm` applies.

**Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `{n : ℕ | 1 ≤ n ∧ a n = n} = {1, 2, 3, 8, 45, 51}` with
full lines read (round 731).

**Content check against round 788.** That round reduced `oeis-a354575.R1.H1` — the identical *shape* with a **different** sequence and a
**different** literal (`{1, 2, 8, 35}`). Different namespace, different predicate, different enumerated set, so the verified claims differ;
filing both is not duplication (round 681's check, applied where shape-identity across families is exactly the pattern that produced
duplicates at rounds 680 and 710).
-/

-- Reduction oeis-a373998.R1.H1.R1 of step oeis-a373998.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a373998_R1_H1_R1

open OMA.S_oeis_a373998

/-- Every fixed point is one of the six listed values. -/
def H1 : Prop :=
  {n : ℕ | 1 ≤ n ∧ a n = n} ⊆ {1, 2, 3, 8, 45, 51}

/-- Each of the six listed values is a fixed point. -/
def H2 : Prop :=
  ({1, 2, 3, 8, 45, 51} : Set ℕ) ⊆ {n : ℕ | 1 ≤ n ∧ a n = n}

theorem main : H1 → H2 → OMA.R_oeis_a373998_R1.H1 := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a373998_R1_H1_R1
