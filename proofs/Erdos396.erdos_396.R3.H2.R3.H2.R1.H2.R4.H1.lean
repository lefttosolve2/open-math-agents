import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R4.H1

Among `k + 1` consecutive integers `n - k, ..., n` with `k + 1 < p`, at most one is divisible by `p`,
so all other terms have `padicValNat p (n - j) = 0`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 := by
  intro n k p _hp hkn hkp
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i, hi, hpi⟩ := hex
    refine ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), ?_⟩
    apply Finset.sum_eq_single i
    · intro j hj hji
      apply padicValNat.eq_zero_of_not_dvd
      intro hpj
      obtain ⟨a, ha⟩ := hpi
      obtain ⟨b, hb⟩ := hpj
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have hab : a + 1 ≤ b := by
          by_contra h
          have : b ≤ a := by omega
          have : p * b ≤ p * a := Nat.mul_le_mul_left p this
          omega
        have hmul : p * a + p ≤ p * b := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left p hab
        omega
      · have hba : b + 1 ≤ a := by
          by_contra h
          have : a ≤ b := by omega
          have : p * a ≤ p * b := Nat.mul_le_mul_left p this
          omega
        have hmul : p * b + p ≤ p * a := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left p hba
        omega
    · intro hi_not
      exact absurd hi hi_not
  · refine ⟨0, Nat.zero_le k, ?_⟩
    have hzero : ∀ j ∈ Finset.range (k + 1), padicValNat p (n - j) = 0 := by
      intro j hj
      exact padicValNat.eq_zero_of_not_dvd (fun h => hex ⟨j, hj, h⟩)
    rw [Finset.sum_eq_zero hzero, hzero 0 (Finset.mem_range.mpr (Nat.succ_pos k))]
