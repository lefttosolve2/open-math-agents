import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3

/- Among `k + 1 < p` consecutive integers at most one is divisible by `p`,
so the window sum collapses to a single term, which is `≤ m`. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3.H1 := by
  intro k n p m hp hkn hkp hle
  by_cases h : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i0, hi0, hd0⟩ := h
    rw [Finset.sum_eq_single i0]
    · exact hle i0 (by simp only [Finset.mem_range] at hi0; omega)
    · intro i hi hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      simp only [Finset.mem_range] at hi hi0
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have e : n - i = (n - i0) + (i0 - i) := by omega
        rw [e] at hd
        have h2 := (Nat.dvd_add_right hd0).mp hd
        have := Nat.le_of_dvd (by omega) h2
        omega
      · have e : n - i0 = (n - i) + (i - i0) := by omega
        rw [e] at hd0
        have h2 := (Nat.dvd_add_right hd).mp hd0
        have := Nat.le_of_dvd (by omega) h2
        omega
    · intro h; exact absurd hi0 h
  · push_neg at h
    rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro i hi
      exact padicValNat.eq_zero_of_not_dvd (h i hi)
