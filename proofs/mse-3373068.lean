import OMAStatements.S_mse_3373068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3373068.main := by
  intro m n
  have h3 : (Nat.factorial m) ^ 3 ∣ Nat.factorial (3 * m) := by
    have a := Nat.factorial_mul_factorial_dvd_factorial_add m m
    have b := Nat.factorial_mul_factorial_dvd_factorial_add (m + m) m
    rw [show m + m + m = 3 * m by ring] at b
    calc (Nat.factorial m) ^ 3 = Nat.factorial m * Nat.factorial m * Nat.factorial m := by ring
      _ ∣ Nat.factorial (m + m) * Nat.factorial m := mul_dvd_mul_right a _
      _ ∣ Nat.factorial (3 * m) := b
  have h4 : (Nat.factorial n) ^ 4 ∣ Nat.factorial (4 * n) := by
    have a := Nat.factorial_mul_factorial_dvd_factorial_add n n
    have b := Nat.factorial_mul_factorial_dvd_factorial_add (n + n) n
    have c := Nat.factorial_mul_factorial_dvd_factorial_add (n + n + n) n
    rw [show n + n + n + n = 4 * n by ring] at c
    calc (Nat.factorial n) ^ 4 = Nat.factorial n * Nat.factorial n * Nat.factorial n * Nat.factorial n := by ring
      _ ∣ Nat.factorial (n + n) * Nat.factorial n * Nat.factorial n := mul_dvd_mul_right (mul_dvd_mul_right a _) _
      _ ∣ Nat.factorial (n + n + n) * Nat.factorial n := mul_dvd_mul_right b _
      _ ∣ Nat.factorial (4 * n) := c
  exact mul_dvd_mul h3 h4
