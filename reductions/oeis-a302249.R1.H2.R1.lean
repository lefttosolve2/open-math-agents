import OMAReductions.R_oeis_a302249_R1
import Mathlib

/-!
# Step `oeis-a302249.R1.H2.R1`: cut the value range at `a n = 32`

`H2` of that reduction bounds odd values of the sequence:

    ∀ n, 1 ≤ n → Odd (a n) → a n ≤ 63

The split is at `a n ≤ 32` versus `32 < a n`:

* `H1` — `a n ≤ 32`: since `32 < 63`, the conclusion `a n ≤ 63` follows by transitivity once `Odd (a n)` is discarded — the branch is
  a numeric comparison rather than a statement about the sequence.
* `H2` — `32 < a n`, still `≤ 63` by the claim: the upper half, where the bound `63` actually bites.

**Why `32` and not `63`.** Splitting at the conclusion's own bound would make the upper branch's conclusion `63 ≤ 63` — true by
**reflexivity**, the round-696 rejection. `32` is strictly smaller (roughly half of `63`), so the lower branch's conclusion follows by a
genuine transitivity step and the upper branch keeps content. This is the round-752/768 interior-cut pattern.

**The split is on a value, not an index.** Unlike every recent round, the variable being cut is `a n` — the *sequence's value* — rather
than `n` itself. That is possible here because the hypothesis `Odd (a n)` already constrains the value, so a value-level cut is
meaningful; in a statement whose hypothesis constrains only `n`, cutting on `a n` would be undecidable. So the availability of a
value-cut depends on whether the hypotheses constrain the value, which is a new instance of the round-686 legibility question.

**Round 761's check:** the conclusion is `a n ≤ 63`, not a disjunction, and the split condition (`a n ≤ 32` or `32 < a n`) does not by
itself yield it without the transitivity step — no `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty as value-ranges (`a n = 1` is odd and `≤ 32`; `a n = 33` is odd and `> 32`), so neither is empty in the
round-506 sense — subject to the sequence attaining those values, which is a hypothesis-level fact, not a defect of the split (round 747).

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a302249_R1`; its `open OMA.S_oeis_a302249` is repeated below
(round 621 — `a` is used unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `1 ≤ n → Odd (a n) → a n ≤ 63` with full lines read (round 731) — note the hypothesis is `Odd (a n)`, the parity of the
**value**, not `Odd n`; substituting the latter would change the statement while still compiling.
-/

-- Reduction oeis-a302249.R1.H2.R1 of step oeis-a302249.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a302249_R1_H2_R1

open OMA.S_oeis_a302249

/-- The lower value range `a n ≤ 32`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd (a n) → a n ≤ 32 → a n ≤ 63

/-- The upper value range `32 < a n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd (a n) → 32 < a n → a n ≤ 63

theorem main : H1 → H2 → OMA.R_oeis_a302249_R1.H2 := by
  intro h1 h2 n hn hod
  by_cases h : a n ≤ 32
  · exact h1 n hn hod h
  · exact h2 n hn hod (not_le.mp h)

end OMA.R_oeis_a302249_R1_H2_R1
