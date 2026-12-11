import OMAReductions.R_oeis_a306431_R1
import Mathlib

/-!
# Step `oeis-a306431.R1.H2.R1`: split off the least squarefree `x = 2`

`H2` of that reduction is the **squarefree** complement of round 687's non-squarefree case:

    ∀ x : ℕ, 1 < x → Squarefree x → x ∣ G x → x.Prime

The hypotheses `1 < x` and `Squarefree x` admit the squarefree integers above 1, whose least element is `2` (`2` is
squarefree and `1 < 2`). The split is by `x = 2` versus `x ≠ 2`:

* `H1` — `x = 2`: the smallest squarefree integer above 1. The claim becomes the single implication
  `2 ∣ G 2 → 2.Prime` — and since `2.Prime` holds unconditionally, the branch is discharged by the conclusion alone, with the
  divisibility hypothesis irrelevant. That is worth isolating: at `x = 2` the statement is true for a reason unrelated to
  squarefreeness or divisibility.
* `H2` — `x ≠ 2`, so `x` is squarefree and at least `3`: the general range, where the implication has real content — a
  squarefree `x` dividing `G x` must be prime, which is the substantive claim.

**On the pair structure.** Round 687 reduced the `¬ Squarefree x` branch with boundary `4`; this reduces the `Squarefree x`
branch with boundary `2`. The two admissible sets partition the integers above 1 exactly, but their least elements `2` and
`4` are **not** consecutive — unlike rounds 689/692 and 690/693 — because `3` also lies in the squarefree class. So the
companion-pair property holds (exact partition) while the adjacency property does not; the adjacency in the earlier pairs came
from the branches being parity classes, which alternate.

Both branches are nonempty (`x = 2` and `x = 3`), so no empty branch; the `x = 2` branch is not an identity (round 638) — it
is a genuine implication whose consequent is provable outright.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a306431_R1`; its `open OMA.S_oeis_a306431` is
repeated below (round 621 — `G` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `1 < x → Squarefree x → x ∣ G x → x.Prime` (rounds 668–669), including the order of the two
hypotheses and the conclusion.

**`ℕ∞`/`omega` caveat (rounds 664–667) not applicable:** the only comparisons are `1 < x` and `x = 2` on `ℕ`.
-/

-- Reduction oeis-a306431.R1.H2.R1 of step oeis-a306431.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a306431_R1_H2_R1

open OMA.S_oeis_a306431

/-- The least squarefree case `x = 2`. -/
def H1 : Prop :=
  ∀ x : ℕ, 1 < x → Squarefree x → x ∣ G x → x = 2 → x.Prime

/-- The remaining squarefree `x ≠ 2`. -/
def H2 : Prop :=
  ∀ x : ℕ, 1 < x → Squarefree x → x ∣ G x → x ≠ 2 → x.Prime

theorem main : H1 → H2 → OMA.R_oeis_a306431_R1.H2 := by
  intro h1 h2 x hx hsq hdvd
  by_cases h : x = 2
  · exact h1 x hx hsq hdvd h
  · exact h2 x hx hsq hdvd h

end OMA.R_oeis_a306431_R1_H2_R1
