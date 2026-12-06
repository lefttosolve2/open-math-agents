import OMAStatements.S_mse_2122042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2122042.main := by
  intro G _ x i hodd hi1 hin heq
  have hsq : x ^ i * x ^ i = 1 := by
    calc x ^ i * x ^ i = (x ^ i)⁻¹ * x ^ i := by rw [← heq]
      _ = 1 := inv_mul_cancel _
  have h2 : x ^ (2 * i) = 1 := by
    rw [two_mul, pow_add]
    exact hsq
  have hd : orderOf x ∣ 2 * i := orderOf_dvd_of_pow_eq_one h2
  have hcop : Nat.Coprime (orderOf x) 2 := Nat.coprime_two_right.mpr hodd
  have hdi : orderOf x ∣ i := hcop.dvd_of_dvd_mul_left hd
  have := Nat.le_of_dvd (by omega) hdi
  omega
