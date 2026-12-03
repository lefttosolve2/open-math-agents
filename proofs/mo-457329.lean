import OMAStatements.S_mo_457329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_457329.main := by
  intro t u x y z
  refine ⟨by unfold OMA.S_mo_457329.op; ring, fun hx hy => ?_⟩
  have h : OMA.S_mo_457329.op t x y - OMA.S_mo_457329.op u x y = (t - u) * (x * y) := by
    unfold OMA.S_mo_457329.op; ring
  rw [h, abs_mul]
  have : |x * y| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  nlinarith [abs_nonneg (t - u)]
