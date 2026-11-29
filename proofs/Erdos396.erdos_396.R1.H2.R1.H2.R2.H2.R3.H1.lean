import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R3.H1
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro k n p m hp hkn hkp hi
  have huniq : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1),
      p ∣ (n - i) → p ∣ (n - j) → i = j := by
    intro i hi j hj hpi hpj
    rw [Finset.mem_range] at hi hj
    by_cases h : i ≤ j
    · rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · rfl
      · have hd : p ∣ (n - i) - (n - j) := Nat.dvd_sub hpi hpj
        have heq : (n - i) - (n - j) = j - i := by omega
        rw [heq] at hd
        have h1 : 0 < j - i := by omega
        have := Nat.le_of_dvd h1 hd
        omega
    · have h' : j ≤ i := by omega
      rcases Nat.eq_or_lt_of_le h' with rfl | hlt
      · rfl
      · have hd : p ∣ (n - j) - (n - i) := Nat.dvd_sub hpj hpi
        have heq : (n - j) - (n - i) = i - j := by omega
        rw [heq] at hd
        have h1 : 0 < i - j := by omega
        have := Nat.le_of_dvd h1 hd
        omega
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ (n - i)
  · obtain ⟨i0, hi0, hpi0⟩ := hex
    have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) =
        padicValNat p (n - i0) :=
      Finset.sum_eq_single_of_mem i0 hi0 (fun j hj hji =>
        padicValNat.eq_zero_of_not_dvd (fun h => hji (huniq j hj i0 hi0 h hpi0)))
    rw [hsum]
    rw [Finset.mem_range] at hi0
    exact hi i0 (by omega)
  · rw [Finset.sum_eq_zero (fun i hi =>
        padicValNat.eq_zero_of_not_dvd (fun h => hex ⟨i, hi, h⟩))]
    omega
