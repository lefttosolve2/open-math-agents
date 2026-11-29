import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 := by
  intro n k p hp hkn hkp
  let s := Finset.range (k + 1)
  have hmem : ∀ j ∈ s, j ≤ k := by
    intro j hj
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hleN : ∀ j ∈ s, j ≤ n := by
    intro j hj
    exact le_trans (hmem j hj) (Nat.le_of_lt hkn)
  have hunq : ∀ a ∈ s, ∀ b ∈ s, p ∣ n - a → p ∣ n - b → a = b := by
    intro a ha b hb hda hdb
    rcases le_total a b with hab | hba
    · obtain ⟨x, hx⟩ := hda
      obtain ⟨y, hy⟩ := hdb
      have hyx : n - b ≤ n - a := by
        have := hleN a ha
        have := hleN b hb
        omega
      have hmul : p * y ≤ p * x := by
        rw [← hx, ← hy]
        exact hyx
      have hyle : y ≤ x := Nat.le_of_mul_le_mul_left hmul hp.pos
      have hdvd : p ∣ b - a := by
        refine ⟨x - y, ?_⟩
        have hdiff : (n - a) - (n - b) = b - a := by
          have := hleN a ha
          have := hleN b hb
          omega
        rw [← hdiff, hx, hy]
        exact (Nat.mul_sub_left_distrib p x y).symm
      have hlt : b - a < p := by
        have hk : k < p := Nat.lt_of_succ_lt hkp
        exact lt_of_le_of_lt (le_trans (Nat.sub_le b a) (hmem b hb)) hk
      have hsub : b - a = 0 := by
        by_contra hne
        have hpos : 0 < b - a := Nat.pos_of_ne_zero hne
        have hple : p ≤ b - a := Nat.le_of_dvd hpos hdvd
        omega
      exact le_antisymm hab (Nat.sub_eq_zero_iff_le.mp hsub)
    · obtain ⟨x, hx⟩ := hdb
      obtain ⟨y, hy⟩ := hda
      have hyx : n - a ≤ n - b := by
        have := hleN a ha
        have := hleN b hb
        omega
      have hmul : p * y ≤ p * x := by
        rw [← hx, ← hy]
        exact hyx
      have hyle : y ≤ x := Nat.le_of_mul_le_mul_left hmul hp.pos
      have hdvd : p ∣ a - b := by
        refine ⟨x - y, ?_⟩
        have hdiff : (n - b) - (n - a) = a - b := by
          have := hleN a ha
          have := hleN b hb
          omega
        rw [← hdiff, hx, hy]
        exact (Nat.mul_sub_left_distrib p x y).symm
      have hlt : a - b < p := by
        have hk : k < p := Nat.lt_of_succ_lt hkp
        exact lt_of_le_of_lt (le_trans (Nat.sub_le a b) (hmem a ha)) hk
      have hsub : a - b = 0 := by
        by_contra hne
        have hpos : 0 < a - b := Nat.pos_of_ne_zero hne
        have hple : p ≤ a - b := Nat.le_of_dvd hpos hdvd
        omega
      exact le_antisymm (Nat.sub_eq_zero_iff_le.mp hsub) hba
  by_cases hex : ∃ i ∈ s, p ∣ n - i
  · rcases hex with ⟨i, hi, hdiv⟩
    refine ⟨i, hmem i hi, ?_⟩
    exact Finset.sum_eq_single_of_mem i hi (by
      intro j hj hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      exact hne (hunq j hj i hi hd hdiv))
  · push Not at hex
    refine ⟨0, Nat.zero_le k, ?_⟩
    have h0 : 0 ∈ s := Finset.mem_range.mpr (Nat.succ_pos k)
    have hzero : padicValNat p (n - 0) = 0 := padicValNat.eq_zero_of_not_dvd (hex 0 h0)
    rw [Finset.sum_eq_zero (fun j hj => padicValNat.eq_zero_of_not_dvd (hex j hj))]
    rw [Nat.sub_zero] at hzero ⊢
    exact hzero.symm

