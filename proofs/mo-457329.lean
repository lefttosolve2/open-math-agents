import OMAStatements.S_mo_457329
import Mathlib

open OMA.S_mo_457329

theorem OMA.solution : type_of% @OMA.S_mo_457329.main := by
  intro t u x y z
  refine ⟨by unfold op; ring, ?_⟩
  intro hx hy
  have e : op t x y - op u x y = (t - u) * (x * y) := by unfold op; ring
  rw [e, abs_mul, abs_mul]
  have hxy : |x| * |y| ≤ 1 := by
    have := mul_le_mul hx hy (abs_nonneg y) zero_le_one
    linarith
  have := abs_nonneg (t - u)
  nlinarith
