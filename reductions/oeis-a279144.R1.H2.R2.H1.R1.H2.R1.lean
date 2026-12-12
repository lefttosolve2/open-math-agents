import OMAReductions.R_oeis_a279144_R1_H2_R2_H1_R1
import Mathlib

/-!
# Step `oeis-a279144…H2.R2.H1.R1.H2.R1`: split off the boundary value `t = 13`

`H2` of that reduction is a three-way conclusion-conjunction quantified over `t ≥ 13`:

    ∀ t, 13 ≤ t → cell 137 t 3 0 = false ∧ cell 137 t 5 0 = false ∧ cell 137 t 9 0 = false

The split is by `t = 13` versus `13 < t`, which leaves the three-way conjunction intact on each side rather than
breaking it up:

* `H1` — `t = 13`: three concrete evaluations of `cell 137 13 · 0`, each a single computation. No uniformity in `t`
  is needed.
* `H2` — `13 < t`: the general case, where the three claims must hold for arbitrary `t`, and where whatever structure
  of `cell` in its second argument is used.

The branches are exhaustive and decidable, and `t = 13` is genuinely the boundary of the admissible range — the case
a uniform-in-`t` argument does not have to cover.

This round deliberately picks a **different family** from the seven consecutive Erdős 1052 rounds before it: the
marginal cost of a cold parent build is worth paying occasionally to keep the contributions spread across problems
rather than concentrated in one proof tree.
-/

-- Reduction oeis-a279144.R1.H2.R2.H1.R1.H2.R1 of step oeis-a279144.R1.H2.R2.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a279144_R1_H2_R2_H1_R1_H2_R1

open OMA.S_oeis_a279144

/-- The boundary value `t = 13`. -/
def H1 : Prop :=
  ∀ t : ℕ, 13 ≤ t → t = 13 →
    cell 137 t 3 0 = false ∧ cell 137 t 5 0 = false ∧ cell 137 t 9 0 = false

/-- The general case `13 < t`. -/
def H2 : Prop :=
  ∀ t : ℕ, 13 ≤ t → t ≠ 13 →
    cell 137 t 3 0 = false ∧ cell 137 t 5 0 = false ∧ cell 137 t 9 0 = false

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 t ht
  by_cases h : t = 13
  · exact h1 t ht h
  · exact h2 t ht h

end OMA.R_oeis_a279144_R1_H2_R2_H1_R1_H2_R1
