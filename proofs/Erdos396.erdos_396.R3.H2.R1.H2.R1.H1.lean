import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R1.H2.R1.H1`

For `p > k + 1`, at most one `i ∈ range (k + 1)` has `p ∣ n - i`, so at most one summand
`padicValNat p (n - i)` is nonzero.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1.H1 := by
  intro k n p m hp hkn hkp hpt
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
  · obtain ⟨i₀, hi₀, hd₀⟩ := hex
    have hzero : ∀ i ∈ range (k + 1), i ≠ i₀ → padicValNat p (n - i) = 0 := by
      intro i hi hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hdi
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi₀)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub := Nat.dvd_sub hdi hd₀
        have hpos : 0 < (n - i) - (n - i₀) := by omega
        have hle := Nat.le_of_dvd hpos hsub
        omega
      · have hsub := Nat.dvd_sub hd₀ hdi
        have hpos : 0 < (n - i₀) - (n - i) := by omega
        have hle := Nat.le_of_dvd hpos hsub
        omega
    rw [Finset.sum_eq_single i₀ hzero (fun h => absurd hi₀ h)]
    exact hpt i₀ (Nat.lt_succ_iff.mp (mem_range.mp hi₀))
  · have hzero : ∀ i ∈ range (k + 1), padicValNat p (n - i) = 0 := fun i hi =>
      padicValNat.eq_zero_of_not_dvd (fun hd => hex ⟨i, hi, hd⟩)
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le m
