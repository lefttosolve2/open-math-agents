import OMAStatements.S_mse_2391039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2391039.main := by
  rintro n ⟨r, hr⟩
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at hr <;>
      (have hr3 : r < 3 := by nlinarith) <;> interval_cases r <;> omega
  · have h3 : 3 ∣ Nat.factorial n := Nat.dvd_factorial (by norm_num) h
    have hs : (r * r) % 3 = ((r % 3) * (r % 3)) % 3 := Nat.mul_mod _ _ _
    have hl := Nat.mod_lt r (show 3 > 0 by norm_num)
    generalize r % 3 = t at hs hl
    interval_cases t <;> omega
