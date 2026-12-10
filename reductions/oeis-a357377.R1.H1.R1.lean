import OMAReductions.R_oeis_a357377_R1
import Mathlib

/-!
# Step `oeis-a357377.R1.H1.R1`: split the bijection into its three components

`H1` of that reduction asserts a bijection from the positive integers to themselves:

    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

`Set.BijOn f s t` is defined as `Set.MapsTo f s t ∧ Set.InjOn f s ∧ Set.SurjOn f s t`, so the conclusion decomposes into:

* `H1` — `Set.MapsTo a S T ∧ Set.InjOn a S`: the two **forward** properties.
* `H2` — `Set.SurjOn a S T`: the **reach** property.

`main` is `intro h1 h2; exact ⟨h1.1, h1.2, h2⟩`.

**Both set-builders have the same bound, `1` — the mirror of round 801.** That round's hazard was that the two bounds *differed* (`1` and `2`),
making them easy to transpose. Here both are `1`, so the left and right sets are literally identical (`{n | 1 ≤ n} = {m | 1 ≤ m}` up to the bound
variable's name).

That symmetry has a consequence for the split: `H1`'s `MapsTo` component now says the sequence maps positives into positives, and its `InjOn`
says positives give distinct values — both on the *same* set, whereas in round 801 they were on sets with different lower bounds. So the two
files are not transcriptions of one another despite the near-identical surface.

**A cosmetic detail preserved:** the two set-builders use different bound variable names (`n` on the left, `m` on the right) even though the
sets are equal. Semantically irrelevant, reproduced from the parent (round 798's note).

**Round 798's grouping applies unchanged.** Three components, two hypotheses, so the two forward properties pair and the reach property stands
alone — matching how such a claim is proved.

**Definitional-internals dependency** (rounds 798, 801): `main`'s constructor order depends on `BijOn`'s definition. Third instance of this
fragility class.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter split.

All three components are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares
`namespace OMA.R_oeis_a357377_R1` with `open OMA.S_oeis_a357377`, repeated below (round 621 — `a` unqualified). **Addressability tested, not
inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}` with full lines
read (round 731) — **both bounds checked separately** (round 801's discipline), and both written as `1` in the parent, which is why the two sets
coincide here.

**Content check against rounds 798 and 801.** Round 798 reduced `oeis-a370500.R1.H1`; round 801 reduced `oeis-a360931.R1.H1` (bounds `1` and
`2`). This is `oeis-a357377.R1.H1` — a **different family**, so `a` is a different sequence and the bijection is a different claim. Same shape,
three different theorems (round 681's check).
-/

-- Reduction oeis-a357377.R1.H1.R1 of step oeis-a357377.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a357377_R1_H1_R1

open OMA.S_oeis_a357377

/-- Well-definedness and injectivity on the positive integers. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Surjectivity onto the positive integers. -/
def H2 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → OMA.R_oeis_a357377_R1.H1 := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end OMA.R_oeis_a357377_R1_H1_R1
