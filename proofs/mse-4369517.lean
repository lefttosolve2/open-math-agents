import OMAStatements.S_mse_4369517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4369517.main := by
  intro a b ha hb h
  have h65 : 65 ∣ a := Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 65 56) ⟨b, h⟩
  obtain ⟨k, rfl⟩ := h65
  have hb' : b = 56 * k := by omega
  subst hb'
  refine ⟨by omega, ?_⟩
  rw [show 65 * k + 56 * k = 11 * (11 * k) by ring]
  exact Nat.not_prime_mul (by norm_num) (by omega)
