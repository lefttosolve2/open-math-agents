import OMAStatements.S_mse_1854418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1854418.main := by
  intro n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Nat.totient_mul (Nat.coprime_two_left.mpr h), Nat.totient_two, one_mul]
  · exact Nat.totient_mul_of_prime_of_dvd Nat.prime_two (even_iff_two_dvd.mp h)
