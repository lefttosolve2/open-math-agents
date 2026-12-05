import OMAStatements.S_mo_457329
import Mathlib

open OMA.S_mo_457329

theorem OMA.solution : type_of% @OMA.S_mo_457329.main := by
  intro t u x y z
  constructor
  · unfold op
    ring
  · intro hx hy
    rw [show op t x y - op u x y = (t-u) * x * y by unfold op; ring, abs_mul, abs_mul]
    calc
      _ ≤ (|t-u| * 1) * 1 := by gcongr
      _ = _ := by simp
