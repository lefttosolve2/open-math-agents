import OMAStatements.S_mse_3016898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3016898.main := by
  intro n
  have hd1 := @Int.gcd_dvd_left (3 * n - 4) (n ^ 2 + 1)
  have hd2 := @Int.gcd_dvd_right (3 * n - 4) (n ^ 2 + 1)
  constructor
  · intro h h3
    have h5a : (5 : ℤ) ∣ 3 * n - 4 := by omega
    have h5b : (5 : ℤ) ∣ n ^ 2 + 1 := by
      have e : n = 5 * (n / 5) + 3 := by omega
      rw [e]
      exact ⟨5 * (n / 5) ^ 2 + 6 * (n / 5) + 2, by ring⟩
    have h5 := Int.dvd_gcd h5a h5b
    rw [h] at h5
    norm_num at h5
  · intro h
    have h25 : ((Int.gcd (3 * n - 4) (n ^ 2 + 1) : ℕ) : ℤ) ∣ 25 := by
      have e : (25 : ℤ) = 9 * (n ^ 2 + 1) - (3 * n + 4) * (3 * n - 4) := by ring
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _)
    have h25' : Int.gcd (3 * n - 4) (n ^ 2 + 1) ∣ 25 := by exact_mod_cast h25
    have hd : Int.gcd (3 * n - 4) (n ^ 2 + 1) ∈ Nat.divisors 25 := Nat.mem_divisors.mpr ⟨h25', by norm_num⟩
    rw [show Nat.divisors 25 = {1, 5, 25} by decide] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd | hd | hd
    · exact hd
    · exfalso
      rw [hd] at hd1
      push_cast at hd1
      omega
    · exfalso
      rw [hd] at hd1
      push_cast at hd1
      omega
