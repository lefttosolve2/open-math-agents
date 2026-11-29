import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 := by
  intro n k p hp hkn hkp
  classical
  by_cases h : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i, hi, hdiv⟩ := h
    have hi_lt : i < k + 1 := Finset.mem_range.mp hi
    have hi_le : i ≤ n := by omega
    have hi_p : i < p := by omega
    have hunique : ∀ j ∈ Finset.range (k + 1), p ∣ n - j → j = i := by
      intro j hj hdj
      have hj_lt : j < k + 1 := Finset.mem_range.mp hj
      have hj_le : j ≤ n := by omega
      have hj_p : j < p := by omega
      have hmi : n ≡ i [MOD p] := by
        have h0 : (n - i) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdiv
        simpa [Nat.sub_add_cancel hi_le] using h0.add_right i
      have hmj : n ≡ j [MOD p] := by
        have h0 : (n - j) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdj
        simpa [Nat.sub_add_cancel hj_le] using h0.add_right j
      exact (hmj.symm.trans hmi).eq_of_lt_of_lt hj_p hi_p
    have hsum :
        ∑ j ∈ Finset.range (k + 1), padicValNat p (n - j) = padicValNat p (n - i) := by
      refine Finset.sum_eq_single_of_mem i hi ?_
      intro j hj hji
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      exact hji (hunique j hj hd)
    exact ⟨i, Nat.le_of_lt_succ hi_lt, hsum⟩
  · push Not at h
    have hmem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hzero :
        ∑ j ∈ Finset.range (k + 1), padicValNat p (n - j) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      exact padicValNat.eq_zero_of_not_dvd (h j hj)
    have hz : padicValNat p (n - 0) = 0 := padicValNat.eq_zero_of_not_dvd (h 0 hmem)
    refine ⟨0, Nat.zero_le k, ?_⟩
    rw [hzero]
    simpa [Nat.sub_zero] using hz.symm
