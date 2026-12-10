import OMAReductions.R_oeis_a320574_R1_H1_R1
import Mathlib

/-!
# Step `oeis-a320574…R1.H1.R1.H2.R1`: split off the least admissible index `n = 5`

`H2` of that reduction is the **odd** complement of round 690's even case:

    ∀ n : ℕ, Odd n → 3 < n → ∀ σ ∈ opt n, σ⁻¹ ≠ σ

The hypotheses `Odd n` and `3 < n` together admit the odd integers above 3, whose least element is `5` (`5` is odd and
`3 < 5`; `3` itself is odd but excluded by the strict bound, and `4` is even). The split is by `n = 5` versus `n ≠ 5`:

* `H1` — `n = 5`: the smallest admissible index, where `opt 5` is a concrete finite set of permutations and the claim is that
  none of them is an involution — close to enumerable.
* `H2` — `n ≠ 5`, so `n` is odd and at least `7`: the general range, where `opt n` grows and non-involution must be argued
  structurally.

**The companion pair is again exact.** Round 690 reduced the even case with boundary `4`; this reduces the odd case with
boundary `5`. The admissible sets `{Even n ∧ 3 < n}` and `{Odd n ∧ 3 < n}` partition the integers above 3, and their least
elements are the two **consecutive** integers 4 and 5 — so the pair decomposes the statement at precisely where the parity
classes begin, each boundary forced rather than chosen.

Both branches are nonempty (`n = 5` and `n = 7`), so no empty branch; the conclusion `∀ σ ∈ opt n, σ⁻¹ ≠ σ` is carried
unchanged into both branches, with no witness for `main` to choose.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a320574_R1_H1_R1`; its `open OMA.S_oeis_a320574` is
repeated below (round 621 — `opt` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `Odd n → 3 < n → ∀ σ ∈ opt n, σ⁻¹ ≠ σ` (rounds 668–669), including the `σ⁻¹` notation.

Selected as a **sibling complement** per round 692's insight: the parent was already compiled by round 690, the sibling's
hypotheses are legible, and the pair structure is guaranteed — the strongest combination this lane offers.
-/

-- Reduction oeis-a320574.R1.H1.R1.H2.R1 of step oeis-a320574.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a320574_R1_H1_R1_H2_R1

open OMA.S_oeis_a320574

/-- The least admissible index `n = 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 < n → n = 5 → ∀ σ ∈ opt n, σ⁻¹ ≠ σ

/-- The remaining admissible indices `n ≠ 5`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 3 < n → n ≠ 5 → ∀ σ ∈ opt n, σ⁻¹ ≠ σ

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1_H1_R1.H2 := by
  intro h1 h2 n hod hgt
  by_cases h : n = 5
  · exact h1 n hod hgt h
  · exact h2 n hod hgt h

end OMA.R_oeis_a320574_R1_H1_R1_H2_R1
