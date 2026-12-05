import OMAStatements.S_mo_432995
import Mathlib

/-!
If |x| + |y| ≤ 1 and (x, y) ≠ 0 then one coordinate is 0 and the other is ±1, so
x + y is odd. A case split on the signs of x and y reduces this to linear integer
arithmetic. The numerical identities are direct computations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by
  refine ⟨?_, by norm_num⟩
  rintro x y ⟨k, hk⟩ h
  rcases abs_cases x with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
    rcases abs_cases y with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;> omega
