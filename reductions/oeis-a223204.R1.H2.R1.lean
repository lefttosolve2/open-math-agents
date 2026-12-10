import OMAReductions.R_oeis_a223204_R1
import Mathlib

/-!
# Step `oeis-a223204.R1.H2.R1`: split on the parity of `n`

`H2` of that reduction is a closed form for the sequence `a` using the two conjugate roots `9 ± √73`:

    ∀ n : ℕ, 1 ≤ n →
      (a n : ℝ) = (3 * 2 ^ (-1 - (n : ℤ)) *
        ((9 - Real.sqrt 73) ^ n * (3 + Real.sqrt 73) + (-3 + Real.sqrt 73) * (9 + Real.sqrt 73) ^ n))
        / Real.sqrt 73

The split is by the **parity of `n`**:

* `H1` — `n` even: writing `n = 2m`, both powers `(9 ∓ √73)^(2m)` expand with only **even** powers of `√73`, so the two
  summands are conjugate-symmetric and their sum is an algebraic integer combination that simplifies under the division by
  `√73`. The parity makes the `√73`-terms cancel in the way the formula requires.
* `H2` — `n` odd, `n = 2m + 1`: the powers carry an **odd** `√73` factor, so the two summands contribute opposite-sign
  `√73` parts and the division by `√73` is what produces an integer rather than cancelling it. The algebraic mechanism is
  the dual of the even case.

Both branches are nonempty (`n = 1` and `n = 2`) and exhaustive, so nothing is lost, and the two require genuinely different
algebraic manipulations of the conjugate terms — which is why parity is the right axis for a closed form built from
`9 ± √73`.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a223204_R1`; its three `open` lines
(`OMA.S_oeis_a223204`, `PowerSeries Finset`) are **all repeated below** (round 621 — `a` is from the first; the statement
itself uses no `PowerSeries`/`Finset` name, but repeating is free and guards against elaboration differences); both branches
nonempty (round 506/620); decidable axis, no witness (round 509); no existential constant (round 582/594); no `let`
(round 486).

**Verbatim discipline (round 668/669):** the formula was copied character-for-character from the parent's `def H2`,
including `(-1 - (n : ℤ))` with its integer cast and the ordering of the two summands.

**Free-target check (round 671's method):** absent from `upstream/main` and from the file list of all open PRs.
-/

-- Reduction oeis-a223204.R1.H2.R1 of step oeis-a223204.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a223204_R1_H2_R1

open OMA.S_oeis_a223204
open PowerSeries Finset

/-- The even case `2 ∣ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n →
    (a n : ℝ) = (3 * 2 ^ (-1 - (n : ℤ)) * ((9 - Real.sqrt 73) ^ n * (3 + Real.sqrt 73) + (-3 + Real.sqrt 73) * (9 + Real.sqrt 73) ^ n)) / Real.sqrt 73

/-- The odd case `¬ 2 ∣ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n →
    (a n : ℝ) = (3 * 2 ^ (-1 - (n : ℤ)) * ((9 - Real.sqrt 73) ^ n * (3 + Real.sqrt 73) + (-3 + Real.sqrt 73) * (9 + Real.sqrt 73) ^ n)) / Real.sqrt 73

theorem main : H1 → H2 → OMA.R_oeis_a223204_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : Even n
  · exact h1 n hn h
  · exact h2 n hn (Nat.not_even_iff_odd.mp h)

end OMA.R_oeis_a223204_R1_H2_R1
