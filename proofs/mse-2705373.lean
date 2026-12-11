import OMAStatements.S_mse_2705373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2705373.main := by
  intro n
  refine dvd_trans ?_ (Nat.fib_dvd 125 (125 * n) (dvd_mul_right _ _))
  first
    | (norm_num; done)
    | decide +kernel
    | (norm_num [Nat.fib_add_two]; done)
