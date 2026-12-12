import OMAReductions.R_oeis_a337015_R1
import Mathlib

/-!
# Step `oeis-a337015.R1.H2.R1`: split off the smallest composite `n = 4`

`H2` of that reduction is the **composite** half of the logarithmic comparison (its sibling `H1`, reduced at round 675, is the
prime half):

    ∀ n : ℕ, 1 < n → ¬ n.Prime → Real.log ((A005432 n : ℝ) / (a n : ℝ)) < ((n : ℝ) - 1) / 2

The hypotheses `1 < n` and `¬ n.Prime` together admit exactly the composites greater than 1. The smallest is `4` (since `2`
and `3` are prime, and `1` is excluded), so the split is by `n = 4` versus `n ≠ 4`:

* `H1` — `n = 4`: the **first composite**. The claim is a single numerical inequality,
  `log (A005432 4 / a 4) < 3/2`, with both sequence values concrete. It is also the base from which any induction over
  composites begins, and the only composite for which `(n - 1) / 2 = 3/2` is the tightest small bound.
* `H2` — `n ≠ 4`, so `n ≥ 6` is composite: the general range, where `(n - 1)/2` grows and the logarithmic ratio must stay
  below it. This is the substantive branch and the one in which the growth of `A005432 n / a n` matters.

Note the boundary is `4` rather than `2`: the admissible set is `{n : 1 < n ∧ ¬ Prime n}`, whose least element is the first
composite, not the first integer above 1. Choosing `n = 2` would have produced an **empty branch**, since `2` is prime and so
fails the hypothesis — the round-506 trap, avoided by reading off the admissible set rather than the range bound.

Both branches are nonempty (`n = 4` and `n = 6`), so no empty branch; neither is an identity (round 638).

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a337015_R1`; its `open OMA.S_oeis_a337015` is
repeated below (round 621 — `a` and `A005432` are used unqualified); both branches nonempty (round 506/620); decidable axis,
no witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** (rounds 668–669); free-target check with content deduplication (round 681).
-/

-- Reduction oeis-a337015.R1.H2.R1 of step oeis-a337015.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a337015_R1_H2_R1

open OMA.S_oeis_a337015

/-- The smallest composite `n = 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → n = 4 →
    Real.log ((A005432 n : ℝ) / (a n : ℝ)) < ((n : ℝ) - 1) / 2

/-- The remaining composites `n ≠ 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → n ≠ 4 →
    Real.log ((A005432 n : ℝ) / (a n : ℝ)) < ((n : ℝ) - 1) / 2

theorem main : H1 → H2 → OMA.R_oeis_a337015_R1.H2 := by
  intro h1 h2 n hn hnp
  by_cases h : n = 4
  · exact h1 n hn hnp h
  · exact h2 n hn hnp h

end OMA.R_oeis_a337015_R1_H2_R1
