import OMAStatements.S_mse_1298334
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1298334.main := by
  intro h
  have hg := (h (fun n => 2 * n) (fun n => n / 2) (fun a b hab => by
    have h' : 2 * a / 2 = 2 * b / 2 := hab
    omega)).2
  have h01 : (0 : ℕ) = 1 := hg (by norm_num)
  omega
