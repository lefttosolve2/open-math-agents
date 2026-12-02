import OMAStatements.S_mse_1480688
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1480688.main := by
  intro n h
  have h2 : 2 ∣ n := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by norm_num : 2 ∣ 18) h)
  have h3 : 3 ∣ n := Nat.prime_three.dvd_of_dvd_pow (dvd_trans (by norm_num : 3 ∣ 18) h)
  have h6 : 6 ∣ n := by omega
  rcases h6 with ⟨b, rfl⟩
  exact ⟨2 * b ^ 2, by ring⟩
