import OMAStatements.S_mo_298209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab
  dsimp only
  constructor
  · ring
  · calc
      0 < w * (1 - w) * (a - b)^2 / 2 :=
        div_pos (mul_pos (mul_pos hw (sub_pos.mpr hw')) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))) (by norm_num)
      _ = _ := by ring
