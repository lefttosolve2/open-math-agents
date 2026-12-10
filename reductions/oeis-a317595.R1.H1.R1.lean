import OMAReductions.R_oeis_a317595_R1
import Mathlib

/-!
# Step `oeis-a317595.R1.H1.R1`: split off the left endpoint `n = 2`

`H1` of that reduction asserts definedness across a finite range:

    ∀ n : ℕ, n ≤ 300 → 2 ≤ n → DefinedAt n

The hypotheses `2 ≤ n` and `n ≤ 300` admit the interval `[2, 300]`, whose least element is `2`. The split is by `n = 2` versus
`n ≠ 2`:

* `H1` — `n = 2`: the claim is the single assertion `DefinedAt 2` — one concrete case at the left endpoint.
* `H2` — `n ≠ 2`, so `3 ≤ n ≤ 300`: the remaining range — the substantive claim.

**Which bound supplies the minimum.** The two hypotheses are written in the order `n ≤ 300` then `2 ≤ n`, so the *second* written bound
is the binding lower one. Reading the interval requires noting that the hypothesis mentioning the larger numeral is the upper bound,
not the lower — the reverse of the natural reading order. This is the same order-vs-meaning trap as round 753's parent, where the two
bounds also appeared with the upper first.

**Definedness as an opaque predicate.** `DefinedAt` is a predicate whose extension is not given by the statement, so the admissible set
cannot be refined by intersecting with it — there is nothing legible to read off. The range bounds are therefore the only available
source of a split point, and `2` is their least element. This is the round-686 distinction: an opaque predicate contributes no axis,
but the numeric bounds still do.

**Round 696/721 check:** the conclusion predicate is `DefinedAt n`. Neither branch's hypotheses mention `DefinedAt` (they are the two
range bounds and `n = 2`). The split condition fixes the argument but does not establish definedness. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 2` and `n = 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a317595_R1`; its `open OMA.S_oeis_a317595` is repeated below
(round 621 — `DefinedAt` is used unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule), and
the previous candidate this round (`oeis-a128508.R1.H2`) was rejected as unaddressable in 0.46 s, which per that rule says nothing
about this one.

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `n ≤ 300 → 2 ≤ n → DefinedAt n` with full lines read (round 731) — the bound order was preserved exactly as the parent
writes it, which matters here because reordering would obscure that `2 ≤ n` is the lower bound.
-/

-- Reduction oeis-a317595.R1.H1.R1 of step oeis-a317595.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a317595_R1_H1_R1

open OMA.S_oeis_a317595

/-- The left endpoint `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 2 ≤ n → n = 2 → DefinedAt n

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 2 ≤ n → n ≠ 2 → DefinedAt n

theorem main : H1 → H2 → OMA.R_oeis_a317595_R1.H1 := by
  intro h1 h2 n h300 h2n
  by_cases h : n = 2
  · exact h1 n h300 h2n h
  · exact h2 n h300 h2n h

end OMA.R_oeis_a317595_R1_H1_R1
