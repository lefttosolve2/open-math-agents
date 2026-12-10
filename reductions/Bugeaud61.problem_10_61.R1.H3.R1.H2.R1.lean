import OMAReductions.R_Bugeaud61_problem_10_61_R1_H3_R1
import Mathlib

/-!
# Step `Bugeaud61…R1.H3.R1.H2.R1`: split off the degree `5`

`H2` of that reduction asserts that for a Pisot number `α > 2` of degree at least `5`, the sequence
`n ↦ ξ · α^(n+1)` is never equidistributed modulo one, for any `ξ` in the associated Pisot–Cantor set:

    ∀ α : ℝ, IsPisot α → 2 < α → 5 ≤ (minpoly ℚ α).natDegree →
      ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n => ξ * α ^ (n + 1))

The hypothesis `5 ≤ natDegree` makes `5` the smallest admissible degree, so the split is by `natDegree = 5` versus
`5 < natDegree`:

* `H1` — degree exactly `5`: the **lowest** degree in the claimed range. Here `α` has four conjugates besides itself, and
  the non-equidistribution is a statement about the distribution of `ξ α^n` in the specific five-dimensional algebraic
  setting.
* `H2` — degree at least `6`: the higher-degree range, where `α` has more conjugates and the argument must work
  uniformly in the degree rather than for a fixed one.

`5` is the boundary of the admissible set and the point where the family's other hypothesis (`H1`, degree exactly `4`)
hands over: rounds' companions split the degree axis at `4` and here at `5`, so the two together decompose the
non-equidistribution claim across the low-degree cases.

Both branches are nonempty (`natDegree = 5` and `= 6` are both realised by Pisot numbers, e.g. roots of `x^5 - x - 1`
type equations), so there is no empty branch; the axis is decidable and involves no witness.

**Rules checked before writing:** parent declares `namespace OMA.R_Bugeaud61_problem_10_61_R1_H3_R1` and its `main`
concludes `OMA.R_Bugeaud61_problem_10_61_R1.H3`; its `open Bugeaud61` is repeated below (round 621 — the statement uses
`IsPisot`, `pisotCantorSet` and `IsEquidistributedModuloOne` unqualified); both branches nonempty (round 506/620); the
axis is decidable, no witness (round 509); no existential constant (round 582/594); no `let` (round 486).
-/

-- Reduction Bugeaud61.problem_10_61.R1.H3.R1.H2.R1 of step Bugeaud61.problem_10_61.R1.H3.R1.H2
-- Credit: @thread3d

namespace OMA.R_Bugeaud61_problem_10_61_R1_H3_R1_H2_R1

open Bugeaud61

/-- The lowest admissible degree, `natDegree = 5`. -/
def H1 : Prop :=
  ∀ α : ℝ, IsPisot α → 2 < α → (minpoly ℚ α).natDegree = 5 →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1))

/-- The higher-degree range `5 < natDegree`. -/
def H2 : Prop :=
  ∀ α : ℝ, IsPisot α → 2 < α → 5 ≤ (minpoly ℚ α).natDegree → (minpoly ℚ α).natDegree ≠ 5 →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1))

theorem main : H1 → H2 → OMA.R_Bugeaud61_problem_10_61_R1_H3_R1.H2 := by
  intro h1 h2 α hpisot hgt hdeg
  by_cases h : (minpoly ℚ α).natDegree = 5
  · exact h1 α hpisot hgt h
  · exact h2 α hpisot hgt hdeg h

end OMA.R_Bugeaud61_problem_10_61_R1_H3_R1_H2_R1
