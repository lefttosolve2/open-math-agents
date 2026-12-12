import OMAReductions.R_oeis_a370500_R1
import Mathlib

/-!
# Step `oeis-a370500.R1.H1.R1`: split the bijection into its three components

`H1` of that reduction asserts that the sequence maps the positive integers bijectively onto themselves:

    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

`Set.BijOn f s t` is *defined* as the conjunction

    Set.MapsTo f s t ∧ Set.InjOn f s ∧ Set.SurjOn f s t

so the conclusion decomposes into three independent claims:

* `H1` — `Set.MapsTo a S T ∧ Set.InjOn a S`: the **well-definedness and injectivity** pair. `MapsTo` says every positive `n` maps to a positive
  value; `InjOn` says distinct positive indices give distinct values.
* `H2` — `Set.SurjOn a S T`: **surjectivity** — every positive `m` is attained.

Neither implies the other, and `main` is `intro h1 h2; exact ⟨h1.1, h1.2, h2⟩` — projection and constructor, trivial glue.

**A thirteenth split kind: unfolding a definition that is itself a conjunction.** This is distinct from splitting a `∧` given explicitly in the
statement (round 789): here the conjunction is *hidden* inside `Set.BijOn`. The consequence is that the decomposition must know the definition's
exact component order — `MapsTo`, then `InjOn`, then `SurjOn` — because `main`'s constructor `⟨·, ·, ·⟩` must match it.

That makes this the first split kind where the **glue depends on a definition's internals** rather than only on the statement's surface. If
Mathlib's `BijOn` were reordered, this file would break while its `H1`/`H2` statements remained individually true — a fragility the other
twelve kinds do not have.

**Why the grouping `MapsTo ∧ InjOn` versus `SurjOn`.** `BijOn` has three components and the file provides two hypotheses, so one pair must be
grouped. The natural grouping puts the two `MapsTo`/`InjOn` claims together because both are *forward* properties of `a` on its domain, while
`SurjOn` is the *backward* reach property — the same forward/backward division that the `↔` split uses (rounds 775–784).

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter split. The decomposition is on a definitional
conjunction.

All three components are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares
`namespace OMA.R_oeis_a370500_R1` with `open OMA.S_oeis_a370500`, repeated below (round 621 — `a` unqualified). **Addressability needed no
test**: round 794 established this parent is addressable via its `H2`, and round 748's per-parent rule classifies `H1` as well.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}` with full
lines read (round 731) — note the two set-builders use **different** bound variable names (`n` and `m`), which is cosmetic but was preserved.
-/

-- Reduction oeis-a370500.R1.H1.R1 of step oeis-a370500.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a370500_R1_H1_R1

open OMA.S_oeis_a370500

/-- Well-definedness and injectivity on the positive integers. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Surjectivity onto the positive integers. -/
def H2 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → OMA.R_oeis_a370500_R1.H1 := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end OMA.R_oeis_a370500_R1_H1_R1
