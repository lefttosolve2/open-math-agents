import OMAStatements.S_mo_457329
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_457329.main := by
  intro t u x y z
  constructor
  · unfold OMA.S_mo_457329.op
    ring
  · intro hx hy
    rw [show OMA.S_mo_457329.op t x y - OMA.S_mo_457329.op u x y = (t - u) * x * y by
      unfold OMA.S_mo_457329.op
      ring]
    rw [abs_mul, abs_mul]
    calc
      |t - u| * |x| * |y| ≤ |t - u| * 1 * |y| := by
        gcongr
      _ ≤ |t - u| * 1 * 1 := by
        gcongr
      _ = |t - u| := by ring
