import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2
import Mathlib

private lemma not_dvd_other_shift {n k p i j : ℕ} (hnk : k < n) (hpk : k + 1 < p)
    (hi : i < k + 1) (hj : j < k + 1) (hne : i ≠ j) (hdiv : p ∣ n - i) :
    ¬ p ∣ n - j := by
  rintro ⟨b, hb⟩
  obtain ⟨a, ha⟩ := hdiv
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hd : p ∣ j - i := ⟨a - b, by rw [Nat.mul_sub]; omega⟩
    have hle : p ≤ j - i := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : p ∣ i - j := ⟨b - a, by rw [Nat.mul_sub]; omega⟩
    have hle : p ≤ i - j := Nat.le_of_dvd (by omega) hd
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2.H1 := by
  classical
  intro k n p m _hp hkn hkp hbd
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i₀, hi₀, hdiv₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · exact hbd i₀ (by have := Finset.mem_range.mp hi₀; omega)
    · intro j hj hne
      exact padicValNat.eq_zero_of_not_dvd
        (not_dvd_other_shift hkn hkp (Finset.mem_range.mp hi₀) (Finset.mem_range.mp hj) hne.symm hdiv₀)
    · intro hnot
      exact absurd hi₀ hnot
  · have hzero : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
      Finset.sum_eq_zero fun i hi =>
        padicValNat.eq_zero_of_not_dvd fun hd => hex ⟨i, hi, hd⟩
    rw [hzero]
    exact Nat.zero_le m
