import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1.H1 := by
  intro a L p e hp hL
  by_cases hex : ∃ i0 ∈ Finset.range L, p ∣ a + i0 + 1
  · obtain ⟨i0, hi0, hdiv⟩ := hex
    rw [Finset.mem_range] at hi0
    have hother : ∀ t < L, t ≠ i0 → ¬ p ∣ a + t + 1 := by
      intro t ht hne hd
      rcases lt_or_gt_of_ne hne with h | h
      · have e1 : a + i0 + 1 = (a + t + 1) + (i0 - t) := by omega
        rw [e1] at hdiv
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hd).mp hdiv)
        omega
      · have e1 : a + t + 1 = (a + i0 + 1) + (t - i0) := by omega
        rw [e1] at hd
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hdiv).mp hd)
        omega
    have hodd : ∀ t < L, ¬ p ∣ 2 * (a + t) + 1 := by
      intro t ht hd
      have h2 : p ∣ 2 * (a + i0 + 1) := dvd_mul_of_dvd_right hdiv 2
      rcases le_or_gt t i0 with h | h
      · have e1 : 2 * (a + i0 + 1) = (2 * (a + t) + 1) + (2 * (i0 - t) + 1) := by omega
        rw [e1] at h2
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hd).mp h2)
        omega
      · have e1 : 2 * (a + t) + 1 = 2 * (a + i0 + 1) + (2 * (t - i0) - 1) := by omega
        rw [e1] at hd
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right h2).mp hd)
        omega
    have htwo : ¬ p ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) h
      omega
    have hstep : ∀ j < L, (Nat.centralBinom (a + j + 1)).factorization p + (a + j + 1).factorization p
        = (Nat.centralBinom (a + j)).factorization p := by
      intro j hj
      have h : ((a + j + 1) * Nat.centralBinom (a + j + 1)).factorization p =
          (2 * (2 * (a + j) + 1) * Nat.centralBinom (a + j)).factorization p := by
        rw [Nat.succ_mul_centralBinom_succ]
      rw [Nat.factorization_mul (by omega) (Nat.centralBinom_ne_zero _),
        Nat.factorization_mul (by positivity) (Nat.centralBinom_ne_zero _),
        Nat.factorization_mul (by norm_num) (by omega)] at h
      simp only [Finsupp.add_apply] at h
      rw [Nat.factorization_eq_zero_of_not_dvd htwo,
        Nat.factorization_eq_zero_of_not_dvd (hodd j hj)] at h
      omega
    have hK : ∀ j ≤ L, (Nat.centralBinom (a + j)).factorization p +
        ∑ t ∈ Finset.range j, (a + t + 1).factorization p = (Nat.centralBinom a).factorization p := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ← ih (by omega), ← hstep j (by omega),
          show a + (j + 1) = a + j + 1 by omega]
        ring
    have hv : ∑ t ∈ Finset.range (i0 + 1), (a + t + 1).factorization p = (a + i0 + 1).factorization p := by
      rw [Finset.sum_eq_single i0]
      · intro t ht hne
        rw [Finset.mem_range] at ht
        exact Nat.factorization_eq_zero_of_not_dvd (hother t (by omega) hne)
      · intro h
        simp at h
    have hKi := hK (i0 + 1) (by omega)
    rw [hv, show a + (i0 + 1) = a + i0 + 1 by omega] at hKi
    have hsum : ∑ i ∈ Finset.range L, (e i + 1) * (a + i + 1).factorization p =
        (e i0 + 1) * (a + i0 + 1).factorization p := by
      rw [Finset.sum_eq_single i0]
      · intro t ht hne
        rw [Finset.mem_range] at ht
        rw [Nat.factorization_eq_zero_of_not_dvd (hother t ht hne), mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr hi0) h
    rw [hsum, add_one_mul]
    constructor
    · intro h
      have h0 := h i0 (Finset.mem_range.mpr hi0)
      generalize e i0 * (a + i0 + 1).factorization p = w at *
      omega
    · intro h i hi
      by_cases hii : i = i0
      · subst hii
        generalize e i * (a + i + 1).factorization p = w at *
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd (hother i (Finset.mem_range.mp hi) hii), mul_zero]
        exact Nat.zero_le _
  · have hz : ∀ i ∈ Finset.range L, (a + i + 1).factorization p = 0 := fun i hi =>
      Nat.factorization_eq_zero_of_not_dvd (fun h => hex ⟨i, hi, h⟩)
    rw [Finset.sum_eq_zero (fun i hi => by rw [hz i hi, mul_zero])]
    exact ⟨fun _ => Nat.zero_le _, fun _ i hi => by rw [hz i hi, mul_zero]; exact Nat.zero_le _⟩
