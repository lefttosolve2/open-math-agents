import OMAStatements.S_mse_2867140
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2867140.main := by
  rintro ⟨n, b, h⟩
  rw [div_eq_div_iff (by positivity) (by norm_num), one_mul] at h
  have h2 : b * 3 = 10 ^ n := by exact_mod_cast h
  have h3 : 3 ∣ 10 ^ n := ⟨b, by rw [← h2]; ring⟩
  have h4 : 3 ∣ 10 := (Nat.prime_iff.mp Nat.prime_three).dvd_of_dvd_pow h3
  omega
