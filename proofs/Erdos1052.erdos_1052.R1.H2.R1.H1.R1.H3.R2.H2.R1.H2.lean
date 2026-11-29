import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1
-- Credit: @C3lly91

namespace OMA.GrokModTwelveSucc

theorem mod_twelve_succ_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) ∧
      ((p % 12 = 7 ∨ p % 12 = 11) → 4 ∣ 1 + p) ∧
      ((p % 12 = 5 ∨ p % 12 = 11) → 6 ∣ 1 + p) := by
  have hlt : p % 12 < 12 := Nat.mod_lt p (by decide)
  have hres : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
    interval_cases h : p % 12
    · -- 0
      have : 2 ∣ p := by omega
      have : p = 2 := (hp.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp this
      omega
    · -- 1
      simp
    · -- 2
      have : 2 ∣ p := by omega
      have : p = 2 := (hp.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp this
      omega
    · -- 3
      have : 3 ∣ p := by omega
      have : p = 3 := (hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp this
      omega
    · -- 4
      have : 2 ∣ p := by omega
      have : p = 2 := (hp.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp this
      omega
    · -- 5
      simp
    · -- 6
      have : 2 ∣ p := by omega
      have : p = 2 := (hp.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp this
      omega
    · -- 7
      simp
    · -- 8
      have : 2 ∣ p := by omega
      have : p = 2 := (hp.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp this
      omega
    · -- 9
      have : 3 ∣ p := by omega
      have : p = 3 := (hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp this
      omega
    · -- 10
      have : 2 ∣ p := by omega
      have : p = 2 := (hp.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp this
      omega
    · -- 11
      simp
  refine ⟨hres, ?_, ?_⟩
  · intro h; omega
  · intro h; omega

theorem solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H2 :=
  fun p hp h5 => mod_twelve_succ_prime hp h5

end OMA.GrokModTwelveSucc

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H2 :=
  OMA.GrokModTwelveSucc.solution
