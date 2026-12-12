import OMAStatements.S_mse_3300548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3300548.main := by
  intro n h
  have e : ∀ j : ℕ, 8 ^ j % 5 = 3 ^ j % 5 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ, pow_succ]
      omega
  have h3 : ¬ 5 ∣ 3 ^ n := fun hd => by
    have := Nat.prime_five.dvd_of_dvd_pow hd
    omega
  have := e n
  omega
