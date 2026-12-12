import OMAStatements.S_mse_1019141
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1019141.main := by
  intro n hn he
  have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := he; omega
  have hodd1 : Odd (n + 1) := he.add_one
  have hodd2 : Odd (n - 1) := by obtain ⟨k, rfl⟩ := he; exact ⟨k - 1, by omega⟩
  have key : ∀ m : ℕ, Odd m → 0 < m → Nat.totient m ≤ n → m ∣ 2 ^ (Nat.factorial n) - 1 := by
    intro m hm hm0 hle
    have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
    have h1 := Nat.ModEq.pow_totient hcop
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.totient_pos.mpr hm0) hle
    have h3 : 2 ^ (Nat.factorial n) ≡ 1 [MOD m] := by
      rw [hk, pow_mul]
      simpa using h1.pow k
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp h3.symm
  have hA := key (n + 1) hodd1 (by omega) (by have := Nat.totient_lt (n + 1) (by omega); omega)
  have hB := key (n - 1) hodd2 (by omega) (by have := Nat.totient_le (n - 1); omega)
  have hcop : Nat.Coprime (n - 1) (n + 1) := by
    have g4 : Nat.gcd (n - 1) (n + 1) ∣ 2 := by
      have := Nat.dvd_sub (Nat.gcd_dvd_right (n - 1) (n + 1)) (Nat.gcd_dvd_left (n - 1) (n + 1))
      rwa [show n + 1 - (n - 1) = 2 by omega] at this
    have g5 : Nat.Coprime (Nat.gcd (n - 1) (n + 1)) 2 :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) (Nat.coprime_two_right.mpr hodd2)
    have g6 := Nat.dvd_gcd (dvd_refl _) g4
    rw [g5.gcd_eq_one] at g6
    exact Nat.dvd_one.mp g6
  have e : n ^ 2 - 1 = (n - 1) * (n + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, show (k + 1) ^ 2 = k * (k + 1 + 1) + 1 by ring, Nat.add_sub_cancel]
  rw [e]
  exact hcop.mul_dvd_of_dvd_of_dvd hB hA
