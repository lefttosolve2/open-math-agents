import OMAStatements.S_mse_480793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_480793.main := by
  intro n hc
  have h2 : Nat.Coprime n 2 := Nat.Coprime.coprime_dvd_right (by norm_num) hc
  have h5 : Nat.Coprime n 5 := Nat.Coprime.coprime_dvd_right (by norm_num) hc
  have h125 : Nat.Coprime n 125 := by
    rw [show (125 : ℕ) = 5 ^ 3 by norm_num]
    exact Nat.Coprime.pow_right 3 h5
  have ht : Nat.totient 125 = 100 := by
    rw [show (125 : ℕ) = 5 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]
    norm_num
  have hA : n ^ 101 ≡ n [MOD 125] := by
    have := Nat.ModEq.pow_totient h125
    rw [ht] at this
    calc n ^ 101 = n ^ 100 * n := by ring
      _ ≡ 1 * n [MOD 125] := this.mul_right n
      _ = n := one_mul n
  have hodd : n % 2 = 1 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two] at h2
    omega
  have hsq : n ^ 2 ≡ 1 [MOD 8] := by
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    have : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have hB : n ^ 101 ≡ n [MOD 8] := by
    calc n ^ 101 = (n ^ 2) ^ 50 * n := by ring
      _ ≡ 1 ^ 50 * n [MOD 8] := (hsq.pow 50).mul_right n
      _ = n := by ring
  have := (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 8 125 by norm_num)).mp ⟨hB, hA⟩
  exact this
