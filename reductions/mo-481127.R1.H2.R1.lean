import OMAReductions.R_mo_481127_R1
import Mathlib

/-!
# Step `mo-481127.R1.H2`: split the finite verification by the sign of `x`

`H2` of that reduction is the finite verification for the quintic Fermat-type equation
`2x⁵ + 3y⁵ = 5z⁵`: among integer triples with `|x|,|y|,|z| ≤ 1` and `x y z ≠ 0`, the only solutions are
`(1,1,1)` and `(-1,-1,-1)`.

The split is by `x = 1` versus `x = -1`, and the hypotheses **force** it to be exhaustive: `|x| ≤ 1` with
`x ≠ 0` leaves exactly those two values, so there is no third case. Each branch is then a genuine
computation — substituting the value of `x` reduces the equation to a constraint on `y`, `z` in the same
two-element range:

* `H1` — `x = 1`: the equation is solved only by the all-`+1` triple;
* `H2` — `x = -1`: only by the all-`-1` triple.

Neither branch covers the other (they are different values of `x`), and together they exhaust the triples the
hypothesis allows. `main` is `by_cases` on `x = 1`, using `|x| ≤ 1` and `x ≠ 0` to close the second case.
-/

-- Reduction mo-481127.R1.H2.R1 of step mo-481127.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_481127_R1_H2_R1

/-- The `x = 1` branch. -/
def H1 : Prop :=
  ∀ x y z : ℤ,
    |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 →
    x * y * z ≠ 0 →
    2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5 →
    x = 1 →
    (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = -1 ∧ y = -1 ∧ z = -1)

/-- The `x = -1` branch. -/
def H2 : Prop :=
  ∀ x y z : ℤ,
    |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 →
    x * y * z ≠ 0 →
    2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5 →
    x = -1 →
    (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = -1 ∧ y = -1 ∧ z = -1)

theorem main : H1 → H2 → OMA.R_mo_481127_R1.H2 := by
  intro h1 h2 x y z hx hy hz hne heq
  by_cases hpos : x = 1
  · exact h1 x y z hx hy hz hne heq hpos
  · have hx0 : x ≠ 0 := by
      intro h0
      exact hne (by simp [h0])
    have hrange := abs_le.mp hx
    have hneg : x = -1 := by omega
    exact h2 x y z hx hy hz hne heq hneg

end OMA.R_mo_481127_R1_H2_R1
