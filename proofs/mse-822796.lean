import OMAStatements.S_mse_822796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_822796.main := by
  intro n hn h2 h3 a
  have d2 : n ∣ 2 ^ 7 - 2 := (Nat.modEq_iff_dvd' (by norm_num)).1 h2.symm
  have d3 : n ∣ 3 ^ 7 - 3 := (Nat.modEq_iff_dvd' (by norm_num)).1 h3.symm
  have d : n ∣ 42 := by
    have := Nat.dvd_gcd d2 d3
    norm_num at this
    exact this
  have key : (((a ^ 7 - a : ℤ)) : ZMod 42) = 0 := by
    push_cast
    generalize (a : ZMod 42) = b
    revert b
    decide +kernel
  have h42 : ((42 : ℕ) : ℤ) ∣ a ^ 7 - a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 42).1 key
  have hn' : (n : ℤ) ∣ a ^ 7 - a := (Int.natCast_dvd_natCast.2 d).trans h42
  exact (Int.modEq_iff_dvd.2 hn').symm
