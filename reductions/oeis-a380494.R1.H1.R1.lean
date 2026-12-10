import OMAReductions.R_oeis_a380494_R1
import Mathlib

/-!
# Step `oeis-a380494.R1.H1.R1`: split the bijection into its three components

`H1` of that reduction asserts a bijection from the positive integers to themselves:

    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

`Set.BijOn f s t` is defined as `Set.MapsTo f s t ∧ Set.InjOn f s ∧ Set.SurjOn f s t`, so the conclusion decomposes into:

* `H1` — `Set.MapsTo a S T ∧ Set.InjOn a S`: the two **forward** properties.
* `H2` — `Set.SurjOn a S T`: the **reach** property.

`main` is `intro h1 h2; exact ⟨h1.1, h1.2, h2⟩`.

**The fourth family with this exact statement text** (`a357377` at 802, `a373860` at 803, `a370740` at 805 — withdrawn on collision — and now
`a380494`). Each is a different sequence, so each is a distinct theorem; the content check keys on the namespace, not the text (round 803).

That four-fold repetition confirms the observation from round 805: **bijectivity of a sequence onto `ℕ+` is a recurring hypothesis in the OEIS
corpus**, because each family defines its sequence as an enumeration and must assert the enumeration is complete. So this shape will keep
appearing, and each occurrence is a legitimate target.

**The round-805 criterion, applied before writing.** The predicate is `Set.BijOn`, which unfolds to a top-level `∧` — not to a `∀` — so it passes
the corrected filter. The scan that produced this candidate had been narrowed to exactly the conjunctive predicates (`BijOn`, `Bijective`,
`Pairwise`, `InvOn`, …), which reduced the pool from 37 to **19**; that reduction is the correction's measurable effect.

**The three textual variants, tracked explicitly** (rounds 801, 804, 805 established them):

| variant | this file |
|---|---|
| left `{n | 1 ≤ n}`, right `{m | 1 ≤ m}` | **✓ (this one)** |
| left `{n | 1 ≤ n}`, right `{m | 2 ≤ m}` | — |
| left `{n | 1 ≤ n}`, right `{n | 1 ≤ n}` | — |

Both bounds and both variable names checked separately (round 801's discipline), since the three variants differ only in those details.

**Seventh instance of definitional-internals dependency** (rounds 798–806).

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter split.

All three components are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares
`namespace OMA.R_oeis_a380494_R1` with `open OMA.S_oeis_a380494`, repeated below (round 621 — `a` unqualified). **Addressability tested, not
inferred**: a new parent (round 748's per-parent rule) — the statement text matches three earlier files, but those are different parents and a
different `a`, so identity of text licenses nothing (round 803's finding).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}` with full
lines read (round 731).
-/

-- Reduction oeis-a380494.R1.H1.R1 of step oeis-a380494.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a380494_R1_H1_R1

open OMA.S_oeis_a380494

/-- Well-definedness and injectivity on the positive integers. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Surjectivity onto the positive integers. -/
def H2 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → OMA.R_oeis_a380494_R1.H1 := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end OMA.R_oeis_a380494_R1_H1_R1
