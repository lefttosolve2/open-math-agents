import Mathlib

/-!
# The original Erdős–Volkmann subring problem

This is the subring question in [MathOverflow 397303](https://mathoverflow.net/questions/397303),
stated directly in classical Lean. The quantified subring is an additive
subgroup of the reals closed under multiplication, allowing either convention
on containing the real unit. The Hausdorff dimension is that of its carrier
with the usual real metric. Arbitrary carriers are allowed, including
non-Borel sets.
-/

namespace OMA.S_mo_397303

open MeasureTheory

theorem main :
    ∃ R : NonUnitalSubring ℝ, 0 < dimH (R : Set ℝ) ∧ dimH (R : Set ℝ) < 1 := by
  sorry

end OMA.S_mo_397303
