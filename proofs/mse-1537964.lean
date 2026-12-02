import OMAStatements.S_mse_1537964
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1537964.main := by
  intro p hp h3 h1 x y h
  have h0 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h2 : p % 3 = 2 := by omega
  have key : ∀ a b : ZMod 3, a ^ 2 + a * b + b ^ 2 ≠ 2 := by decide
  have hc := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at hc
  apply key (x : ZMod 3) (y : ZMod 3)
  rw [hc, ← ZMod.natCast_mod, h2]
  all_goals norm_num
