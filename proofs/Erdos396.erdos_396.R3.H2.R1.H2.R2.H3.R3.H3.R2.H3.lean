import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2.H3 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2.H3
  intro k n p m hp hkn hkp hbound
  have hdvdiff : ∀ {i j : ℕ}, i ≤ j → j ≤ n → p ∣ n - i → p ∣ n - j → p ∣ j - i := by
    intro i j hij hjn hdi hdj
    obtain ⟨a, ha⟩ := hdi
    obtain ⟨b, hb⟩ := hdj
    have hle_i : i ≤ n := le_trans hij hjn
    have h1 : n - i = p * a := by omega
    have h2 : n - j = p * b := by omega
    have hsum1 : n = i + p * a := by omega
    have hsum2 : n = j + p * b := by omega
    have hab : b ≤ a := by
      by_contra hba
      have hba' : a < b := by omega
      have hlt : a * p < b * p := Nat.mul_lt_mul_of_pos_right hba' hp.pos
      rw [Nat.mul_comm a p, Nat.mul_comm b p] at hlt
      omega
    refine ⟨a - b, ?_⟩
    have hsub : p * (a - b) = p * a - p * b := Nat.mul_sub_left_distrib p a b
    rw [hsub]
    omega
  have huniq : ∀ {i j : ℕ}, i < j → j < k + 1 → ¬ (p ∣ n - i ∧ p ∣ n - j) := by
    intro i j hij hj h
    have hdiff : p ∣ j - i := hdvdiff (by omega) (by omega) h.1 h.2
    have hple : p ≤ j - i := Nat.le_of_dvd (by omega) hdiff
    omega
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i0, hi0, hdi0⟩ := hex
    rw [Finset.mem_range] at hi0
    rw [Finset.sum_eq_single i0]
    · exact hbound i0 (by omega) hdi0
    · intro j hj hji
      rw [Finset.mem_range] at hj
      have hnot : ¬ p ∣ n - j := by
        intro hdj
        by_cases hlt : j < i0
        · exact (huniq hlt (by omega)) ⟨hdj, hdi0⟩
        · have hlt' : i0 < j := by omega
          exact (huniq hlt' (by omega)) ⟨hdi0, hdj⟩
      exact padicValNat.eq_zero_of_not_dvd hnot
    · simp [hi0]
  · rw [Finset.sum_eq_zero]
    · omega
    · intro i hi
      have hni : ¬ p ∣ n - i := by
        intro hdi
        exact hex ⟨i, hi, hdi⟩
      exact padicValNat.eq_zero_of_not_dvd hni
