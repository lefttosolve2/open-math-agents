import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4

open Finset

/-- Two of the numbers `n - k, …, n` cannot both be multiples of a prime `p > k + 1`:
their difference is positive and at most `k`. -/
lemma OMA.not_dvd_of_dvd_window (n k p i b : ℕ) (hkn : k < n) (hkp : k + 1 < p)
    (hi : i ≤ k) (hb : b ≤ k) (hbi : b ≠ i) (hpi : p ∣ n - i) : ¬ p ∣ n - b := by
  intro hpb
  rcases Nat.lt_or_gt_of_ne hbi with h | h
  · -- b < i, so (n - b) - (n - i) = i - b
    have hd : p ∣ (n - b) - (n - i) := Nat.dvd_sub hpb hpi
    have he : (n - b) - (n - i) = i - b := by omega
    rw [he] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : p ∣ (n - i) - (n - b) := Nat.dvd_sub hpi hpb
    have he : (n - i) - (n - b) = b - i := by omega
    rw [he] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 := by
  intro n k p hp hkn hkp
  haveI := Fact.mk hp
  by_cases h : ∃ i ≤ k, p ∣ n - i
  · obtain ⟨i, hi, hpi⟩ := h
    refine ⟨i, hi, ?_⟩
    apply Finset.sum_eq_single i
    · intro b hb hbi
      have hb' : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      exact padicValNat.eq_zero_of_not_dvd (OMA.not_dvd_of_dvd_window n k p i b hkn hkp hi hb' hbi hpi)
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
  · push_neg at h
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [padicValNat.eq_zero_of_not_dvd (h 0 (Nat.zero_le _))]
    apply Finset.sum_eq_zero
    intro j hj
    exact padicValNat.eq_zero_of_not_dvd (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
