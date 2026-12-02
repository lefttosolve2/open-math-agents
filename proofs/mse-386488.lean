import OMAStatements.S_mse_386488
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_386488.main := by
  intro a b ha hb
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have inj : ∀ x y : ℝ, x ^ 3 = y ^ 3 → x = y := by
    intro x y h
    first
      | exact (Odd.strictMono_pow (by decide : Odd 3)).injective h
      | exact Odd.pow_left_injective (by decide : Odd 3) h
  have e1 : a = 1 + Real.sqrt 3 / 3 := by
    apply inj
    rw [ha]
    linear_combination (-(1 / 3 + Real.sqrt 3 / 27)) * hs
  have e2 : b = 1 - Real.sqrt 3 / 3 := by
    apply inj
    rw [hb]
    linear_combination (-(1 / 3 - Real.sqrt 3 / 27)) * hs
  rw [e1, e2]
  ring
