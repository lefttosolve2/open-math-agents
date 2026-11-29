import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4
import Mathlib

/-!
# Proof of Erdos396.R3.H2.R3.H2.R1.H2.R4.H1

Among `k + 1` consecutive positive integers `n, n - 1, ..., n - k` with `k + 1 < p` and `p` prime,
at most one integer is divisible by `p`, so at most one summand in
`∑ j ∈ Finset.range (k + 1), padicValNat p (n - j)` is nonzero.
-/

namespace OMA.Proof_Erdos396_large_prime

open Finset

private lemma main_proof : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 := by
  intro n k p hp hkn hkp
  by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
  · obtain ⟨i, hi_mem, hi_dvd⟩ := hex
    have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
    refine ⟨i, hi, ?_⟩
    rw [Finset.sum_eq_single i]
    · intro j hj_mem hji
      have hj : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      apply padicValNat.eq_zero_of_not_dvd
      intro hj_dvd
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have hsub : (n - j) - (n - i) = i - j := by omega
        have hdvd_diff : p ∣ i - j := by
          rw [← hsub]
          exact Nat.dvd_sub hj_dvd hi_dvd
        have hpos : 0 < i - j := by omega
        have hle : p ≤ i - j := Nat.le_of_dvd hpos hdvd_diff
        omega
      · have hsub : (n - i) - (n - j) = j - i := by omega
        have hdvd_diff : p ∣ j - i := by
          rw [← hsub]
          exact Nat.dvd_sub hi_dvd hj_dvd
        have hpos : 0 < j - i := by omega
        have hle : p ≤ j - i := Nat.le_of_dvd hpos hdvd_diff
        omega
    · intro hnot
      exact absurd hi_mem hnot
  · push_neg at hex
    refine ⟨0, Nat.zero_le k, ?_⟩
    have h0 : padicValNat p (n - 0) = 0 :=
      padicValNat.eq_zero_of_not_dvd (hex 0 (Finset.mem_range.mpr (Nat.succ_pos k)))
    rw [h0]
    apply Finset.sum_eq_zero
    intro j hj
    exact padicValNat.eq_zero_of_not_dvd (hex j hj)

end OMA.Proof_Erdos396_large_prime

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 :=
  OMA.Proof_Erdos396_large_prime.main_proof
