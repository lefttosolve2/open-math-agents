import OMAReductions.R_oeis_a373860_R1
import Mathlib

/-!
# Step `oeis-a373860.R1.H1.R1`: split the bijection into its three components

`H1` of that reduction asserts a bijection from the positive integers to themselves:

    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

`Set.BijOn f s t` is defined as `Set.MapsTo f s t ∧ Set.InjOn f s ∧ Set.SurjOn f s t`, so the conclusion decomposes into:

* `H1` — `Set.MapsTo a S T ∧ Set.InjOn a S`: the two **forward** properties.
* `H2` — `Set.SurjOn a S T`: the **reach** property.

`main` is `intro h1 h2; exact ⟨h1.1, h1.2, h2⟩`.

**Textually identical to round 802's statement, about a different sequence.** That round reduced `oeis-a357377.R1.H1`; this is
`oeis-a373860.R1.H1`. The statement *text* is character-for-character the same, so the content check (round 681) must be applied by
**namespace and predicate**, not by text:

| | round 802 | this |
|---|---|---|
| family | `oeis-a357377` | **`oeis-a373860`** |
| `a` | one sequence | **a different sequence** |
| statement text | identical | identical |

So the two verified claims are genuinely different — "`a` is a bijection onto `ℕ+`" for two unrelated sequences. Filing both is not
duplication, and the check passes on the namespace rather than the body.

**This is precisely the shape-identity case that produced duplicates at rounds 680 and 710.** Those were caught after the fact; here the check
was applied *before* writing, and it passed for a defensible reason rather than a hopeful one. The distinction matters because the check cannot
be "does the text match" — across families it always will for these structural targets — but "does the text mention a different object".

**Both bounds are `1`**, so the left and right sets coincide up to the bound variable's name (round 802's symmetry, not round 801's asymmetry).
Both were checked separately anyway (round 801's discipline), which is what makes the coincidence a *finding* rather than an assumption.

**Definitional-internals dependency** (rounds 798, 801, 802): `main`'s constructor order depends on `BijOn`'s definition. Fourth instance.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter split.

All three components are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares
`namespace OMA.R_oeis_a373860_R1` with `open OMA.S_oeis_a373860`, repeated below (round 621 — `a` unqualified). **Addressability tested, not
inferred**: a new parent (round 748's per-parent rule) — and note this parent is *different* from round 802's, so the per-parent rule gives no
information here despite the identical statement.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}` with full lines
read (round 731).
-/

-- Reduction oeis-a373860.R1.H1.R1 of step oeis-a373860.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a373860_R1_H1_R1

open OMA.S_oeis_a373860

/-- Well-definedness and injectivity on the positive integers. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Surjectivity onto the positive integers. -/
def H2 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → OMA.R_oeis_a373860_R1.H1 := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end OMA.R_oeis_a373860_R1_H1_R1
