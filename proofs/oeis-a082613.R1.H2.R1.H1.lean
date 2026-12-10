import OMAReductions.R_oeis_a082613_R1_H2_R1

open OMA.S_oeis_a082613

namespace OMA

private theorem palindrome_interval {n a b y : ℕ} (ha : a ≤ n) (hb : n ≤ b)
    (cert : 0 < y ∧ (Nat.digits 10 y).reverse = Nat.digits 10 y ∧
      y % (2 ^ b) = 0 ∧ y ≤ 5 ^ a) :
    ∃ w : ℕ, 0 < w ∧ IsDecimalPalindrome w ∧ 2 ^ n ∣ w ∧ w ≤ 5 ^ n := by
  exact ⟨y, cert.1, cert.2.1, (pow_dvd_pow 2 hb).trans (Nat.dvd_of_mod_eq_zero cert.2.2.1),
    cert.2.2.2.trans (Nat.pow_le_pow_right (by decide) ha)⟩

end OMA

theorem OMA.solution : OMA.R_oeis_a082613_R1_H2_R1.H1 := by
  intro n p P hn hmax hp hP _ _ hdvd
  have witnesses : ∃ w : ℕ, 0 < w ∧ IsDecimalPalindrome w ∧ 2 ^ n ∣ w ∧ w ≤ 5 ^ n := by
    by_cases h58 : n ≤ 58
    · exact OMA.palindrome_interval (a := 51) (b := 58)
        (y := 428734556671704306603407176655437824) (by omega) h58 (by decide)
    by_cases h66 : n ≤ 66
    · exact OMA.palindrome_interval (a := 59) (b := 66)
        (y := 61632473431895548395459384559813437423616) (by omega) h66 (by decide)
    by_cases h74 : n ≤ 74
    · exact OMA.palindrome_interval (a := 67) (b := 74)
        (y := 27228163936160487732223532223778406163936182272) (by omega) h74 (by decide)
    exact OMA.palindrome_interval (a := 75) (b := 80)
      (y := 25342745146704596326504236663240562369540764154724352) (by omega) hmax (by decide)
  obtain ⟨w, hw, hpal, hdiv, hle⟩ := witnesses
  have hp5 : 5 ≤ p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  exact ⟨w, hw, hpal, hdiv, hle.trans ((Nat.pow_le_pow_left hp5 n).trans (Nat.le_of_dvd hP hdvd))⟩
