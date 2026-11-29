import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H2
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3.H2 := by
  intro m p hm hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdvd
  have hfactor : ∀ k, p ∣ m.descFactorial k → ∃ i, i < k ∧ p ∣ m - i := by
    intro k
    induction k with
    | zero =>
      intro h
      rw [Nat.descFactorial_zero] at h
      have : p = 1 := Nat.eq_one_of_dvd_one h
      have : 2 ≤ p := Nat.Prime.two_le hp
      omega
    | succ k ih =>
      intro h
      rw [Nat.descFactorial_succ] at h
      rcases Nat.Prime.dvd_mul hp h with h1 | h2
      · exact ⟨k, Nat.lt_succ_self k, h1⟩
      · obtain ⟨i, hi, hiv⟩ := ih h2
        exact ⟨i, Nat.lt_succ_of_lt hi, hiv⟩
  obtain ⟨i, hi, hiv⟩ := hfactor 9 hdvd
  have hpos : 0 < m - i := by omega
  have : p ≤ m - i := Nat.le_of_dvd hpos hiv
  have : m - i < p := lt_of_le_of_lt (Nat.sub_le m i) hmp
  omega
