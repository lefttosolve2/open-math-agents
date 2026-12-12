import OMAStatements.S_mse_2472536
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2472536.main := by
  intro a h0 h1 h2 hrec n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [h0]; norm_num
    | 1 => rw [h1]; norm_num
    | 2 => rw [h2]; norm_num
    | k + 3 =>
      rw [hrec (k + 3) (by omega), show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
        show k + 3 - 3 = k by omega, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      ring
