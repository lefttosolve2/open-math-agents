import OMAStatements.S_mse_329950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_329950.main := by
  intro T h0 hs n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h0]
    · rw [hs n hn]
      have a := ih (n / 2) (by omega)
      have b := ih (n / 3) (by omega)
      omega
