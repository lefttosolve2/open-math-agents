import OMAReductions.R_oeis_a248186_R1
import Mathlib

/-!
# Step `oeis-a248186.R1.H1.R1`: cut the tail at `n = 100`

`H1` of that reduction asserts a membership for every `n > 2`:

    ∀ n : ℕ, 2 < n → (⌊threshold n - 1⌋₊) ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℝ)^3}

The statement is **unbounded** in `n` with only a lower bound, and the conclusion is an opaque membership — so no admissible-set least element is
available and the range peel is the only option (round 686's illegibility case). The split cuts `(2, ∞)` into `(2, 100]` and `(100, ∞)`:

* `H1` — `2 < n ∧ n ≤ 100`: a **finite** range of 98 values.
* `H2` — `100 < n`: the far tail.

**Why `100` and not `3`.** Round 769's criterion: for an opaque statement with an unbounded tail, choose the cut that makes one branch **finite**.
Cutting at `3` would give a single point and leave the whole unbounded obligation intact. The value `100` is a convention rather than a
derivation — with an opaque membership there is no distinguished interior value — and that arbitrariness is honest (rounds 809, 813).

**The membership's own conjunction is *not* split.** The set-builder is `{k : ℕ | 0 < k ∧ tail k < 1/(n : ℝ)^3}`, whose `∧` sits at depth 2 (inside
braces and the set-builder separator). Round 814's position rule excludes it, and round 823's conjunct-hypothesis check does not apply either —
there are no hypotheses to overlap. So this is a **range peel**, not a conjunction split, and the membership is left intact in both branches.

**The floor and the subtraction must both survive.** The term is `⌊threshold n - 1⌋₊` — the `ℕ`-floor of `threshold n - 1`, where the subtraction
happens **before** the floor and `threshold n` is subtracted from by `1` rather than the reverse. Writing `⌊threshold n⌋₊ - 1` would be a different
expression, and the `₊` subscript is part of the notation. Reproduced from the parent's full line.

**The real exponent `^3` and the `ℝ` cast.** The comparison is `tail k < 1/(n : ℝ)^3` — `n` cast to `ℝ`, reciprocal, cubed. All three components
are load-bearing: `1/(n : ℝ)^3` is not `(1/n : ℝ)^3` up to elaboration, and dropping the cast would not typecheck.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter whose value settles the conclusion.

Both branches are nonempty as ranges (`n = 3` and `n = 101`), so the split is sound; an unsatisfiable premise in either branch would be acceptable
per round 747.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a248186_R1` with `open OMA.S_oeis_a248186`, repeated below (round 621).
**Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731).
-/

-- Reduction oeis-a248186.R1.H1.R1 of step oeis-a248186.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a248186_R1_H1_R1

open OMA.S_oeis_a248186

/-- The finite portion of the tail, `(2, 100]`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 100 →
    (⌊threshold n - 1⌋₊) ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℝ)^3}

/-- The far tail, `(100, ∞)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    (⌊threshold n - 1⌋₊) ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℝ)^3}

theorem main : H1 → H2 → OMA.R_oeis_a248186_R1.H1 := by
  intro h1 h2 n h2n
  by_cases h : n ≤ 100
  · exact h1 n h2n h
  · exact h2 n (not_le.mp h)

end OMA.R_oeis_a248186_R1_H1_R1
