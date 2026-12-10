import OMAReductions.R_oeis_a319012_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a319012…H2.R1.H2.R1`: split off the least admissible index `n = 17`

`H2` of that reduction is the **odd** complement of round 689's even case:

    ∀ n : ℕ, Odd n → 16 < n → ¬ IsSquare (a n)

The hypotheses `Odd n` and `16 < n` together admit the odd integers above 16, whose least element is `17` (`17` is odd and
`16 < 17`; the neighbouring candidates `16` — even and excluded by the strict bound — and `15` — too small — are both out).
The split is by `n = 17` versus `n ≠ 17`:

* `H1` — `n = 17`: the smallest admissible index, where the claim is the single non-squareness assertion `¬ IsSquare (a 17)`.
* `H2` — `n ≠ 17`, so `n` is an odd index at least `19`: the general range, where non-squareness must be argued for all
  admissible `n`.

**The companion-pair structure is exact.** Round 689 reduced the even case with boundary `18`; this reduces the odd case with
boundary `17`. The two admissible sets — `Even n ∧ 16 < n` and `Odd n ∧ 16 < n` — partition the integers above 16, and their
least elements are the **two consecutive integers 17 and 18**. So the pair of reductions decomposes the whole statement at
exactly the point where the two parity classes begin, with no gap and no overlap.

Both branches are nonempty (`n = 17` and `n = 19`), so no empty branch; neither is an identity (round 638).

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a319012_R1_H2_R1`; its `open OMA.S_oeis_a319012` is
repeated below (round 621 — `a` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `Odd n → 16 < n → ¬ IsSquare (a n)` (rounds 668–669); free-target check with content deduplication
(round 681). Note the sibling `H1` was reduced at round 689, so this is the second half of a warm family pair — expected
build cost near 18 s rather than the 21–35 s of a cold opening.
-/

-- Reduction oeis-a319012.R1.H2.R1.H2.R1 of step oeis-a319012.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a319012_R1_H2_R1_H2_R1

open OMA.S_oeis_a319012

/-- The least admissible index `n = 17`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 16 < n → n = 17 → ¬ IsSquare (a n)

/-- The remaining admissible indices `n ≠ 17`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 16 < n → n ≠ 17 → ¬ IsSquare (a n)

theorem main : H1 → H2 → OMA.R_oeis_a319012_R1_H2_R1.H2 := by
  intro h1 h2 n hod hgt
  by_cases h : n = 17
  · exact h1 n hod hgt h
  · exact h2 n hod hgt h

end OMA.R_oeis_a319012_R1_H2_R1_H2_R1
