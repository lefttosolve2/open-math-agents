import OMAStatements.S_mo_457329
import Mathlib

open OMA.S_mo_457329

/-!
Both sides of the associativity law expand to x + y + z + t (xy + xz + yz) + t^2 xyz.
The difference op t x y - op u x y is (t - u) x y, whose absolute value is at most |t - u|
when |x| and |y| are at most 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457329.main := by
  intro t u x y z
  refine ⟨by unfold op; ring, fun hx hy => ?_⟩
  have e : op t x y - op u x y = (t - u) * x * y := by
    unfold op
    ring
  rw [e, abs_mul, abs_mul]
  calc |t - u| * |x| * |y| ≤ |t - u| * 1 * 1 := by gcongr
    _ = |t - u| := by ring
