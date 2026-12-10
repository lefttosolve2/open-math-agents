import OMAReductions.R_oeis_a306431_R1
import Mathlib

/-!
# Step `oeis-a306431.R1.H1.R1`: split off the smallest non-squarefree `x = 4`

`H1` of that reduction excludes divisibility for non-squarefree arguments:

    ∀ x : ℕ, 1 < x → ¬ Squarefree x → ¬ x ∣ G x

The hypotheses `1 < x` and `¬ Squarefree x` admit exactly the non-squarefree integers above 1, whose least element is `4`
(`2` and `3` are squarefree, and `1` is excluded). The split is by `x = 4` versus `x ≠ 4`:

* `H1` — `x = 4`: the **first non-squarefree** integer. It is the smallest case where a repeated prime factor appears
  (`4 = 2²`), and the claim becomes the single non-divisibility `¬ 4 ∣ G 4` — one concrete arithmetic fact about a specific
  value.
* `H2` — `x ≠ 4`, so `x` is one of `8, 9, 12, 16, …`: the general range, where the repeated prime factor may be any `p²`
  (not just `2²`) and the non-divisibility must be argued for arbitrary non-squarefree `x`.

The boundary is `4` rather than the range bound `2` because the admissible set is the intersection of `1 < x` with
`¬ Squarefree x`, and squarefreeness rules out `2` and `3`. Splitting at `x = 2` would have produced an **empty branch** —
the round-506 trap, avoided by reading off the admissible set (rounds 684, 685).

Both branches are nonempty (`x = 4` and `x = 8`), so no empty branch; neither is an identity (round 638).

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a306431_R1`; its `open OMA.S_oeis_a306431` is
repeated below (round 621 — `G` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `1 < x → ¬ Squarefree x → ¬ x ∣ G x` (rounds 668–669); free-target check with content deduplication
(round 681).

Selected with round 685–686's refined filter: a restrictive hypothesis that is also **legible** — `¬ Squarefree x` has a
syntactically evident extension (multiples of some `p²`), unlike an opaque imported predicate.
-/

-- Reduction oeis-a306431.R1.H1.R1 of step oeis-a306431.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a306431_R1_H1_R1

open OMA.S_oeis_a306431

/-- The smallest non-squarefree case `x = 4`. -/
def H1 : Prop :=
  ∀ x : ℕ, 1 < x → ¬ Squarefree x → x = 4 → ¬ x ∣ G x

/-- The remaining non-squarefree `x ≠ 4`. -/
def H2 : Prop :=
  ∀ x : ℕ, 1 < x → ¬ Squarefree x → x ≠ 4 → ¬ x ∣ G x

theorem main : H1 → H2 → OMA.R_oeis_a306431_R1.H1 := by
  intro h1 h2 x hx hnsq
  by_cases h : x = 4
  · exact h1 x hx hnsq h
  · exact h2 x hx hnsq h

end OMA.R_oeis_a306431_R1_H1_R1
