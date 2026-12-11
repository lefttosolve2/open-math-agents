import OMAReductions.R_oeis_a306224_R1
import Mathlib

/-!
# Step `oeis-a306224.R1.H2.R1`: split off the exponent `k = 1`

`H2` of that reduction is an eventually-polynomial bound on the sequence `a`:

    ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in Filter.atTop, a n ^ k ≤ n

The hypothesis `0 < k` makes `k = 1` the smallest admissible exponent, so the split is by `k = 1` versus `1 < k`:

* `H1` — `k = 1`: the bound reads `a n ≤ n`, i.e. `a` is eventually dominated by the identity. This is the **weakest**
  constraint the family imposes on `a`, and it is not implied by the cases `k ≥ 2`: those say `a n ≤ n^(1/k)`, which is
  strictly stronger for `a n > 1`, but the eventual thresholds differ and the `k = 1` statement is what gives linear
  domination on the nose.
* `H2` — `k ≥ 2`: the bounds `a n^k ≤ n`, i.e. `a n ≤ n^(1/k)`. As `k` grows these force `a` to be eventually smaller than
  any fixed root of `n` — the content that makes the logarithmic ratio `log (a n) / log n` tend to `0` in the parent's
  sibling statement.

The split separates the *linear* domination case from the family of *sublinear* ones. The quantifier order `∀ k, ∀ᶠ n` means
each `k` gets its own eventual threshold, so the branches are genuinely separate obligations rather than instances of one
another.

Both branches are nonempty (`k = 1` and `k = 2`), so no empty branch; the axis is decidable and involves no witness.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a306224_R1`; its `open OMA.S_oeis_a306224` is
repeated below (round 621 — `a` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

The parent's **sibling `H1` was rejected as a bridge** (`(∀ k > 0, …) → Tendsto (log a n / log n) 0`), per round 596 — so
`H2` is the parent's only decomposable hypothesis, checked before writing.

**Free-target check (round 671's method):** absent from `upstream/main` and from the file list of all open PRs.
-/

-- Reduction oeis-a306224.R1.H2.R1 of step oeis-a306224.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a306224_R1_H2_R1

open OMA.S_oeis_a306224

/-- The linear-domination case `k = 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k = 1 → ∀ᶠ n : ℕ in Filter.atTop, a n ^ k ≤ n

/-- The sublinear cases `1 < k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → k ≠ 1 → ∀ᶠ n : ℕ in Filter.atTop, a n ^ k ≤ n

theorem main : H1 → H2 → OMA.R_oeis_a306224_R1.H2 := by
  intro h1 h2 k hk
  by_cases h : k = 1
  · exact h1 k hk h
  · exact h2 k hk h

end OMA.R_oeis_a306224_R1_H2_R1
