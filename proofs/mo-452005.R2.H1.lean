import OMAReductions.R_mo_452005_R2
import Mathlib.Data.Nat.ModEq

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_452005_R2.H1 := by
  intro n hn hprime
  have hn' : n = 6 * (n / 6) + 5 := by omega
  have hmod : (2 ^ n + 1) % 9 = 6 := by
    change 2 ^ n + 1 ≡ 6 [MOD 9]
    have h64 : (2 : ℕ) ^ 6 ≡ 1 [MOD 9] := by decide
    have h := ((h64.pow (n / 6)).mul_right ((2 : ℕ) ^ 5)).add_right 1
    rw [hn', pow_add, pow_mul]
    apply h.trans
    simpa only [one_pow, one_mul] using (by decide : 2 ^ 5 + 1 ≡ 6 [MOD 9])
  let q : ℕ := (2 ^ n + 1) / 3
  have hfac : 2 ^ n + 1 = 3 * q := by dsimp [q]; omega
  have hqmod : q % 3 = 2 := by dsimp [q]; omega
  have hlarge : (2 : ℕ) ^ 5 ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by omega : 5 ≤ n)
  have hqgt : 2 < q := by omega
  have hq : q.Prime := hprime
  have h3q : ¬ 3 ∣ q := by omega
  rw [hfac, Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three h3q,
    Nat.totient_prime hq]
  change (3 * q).Coprime (2 * (q - 1))
  apply Nat.Coprime.mul_left
  · apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h <;> omega
  · apply hq.coprime_iff_not_dvd.mpr
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := Nat.le_of_dvd (by omega : 0 < q - 1) h
      omega
