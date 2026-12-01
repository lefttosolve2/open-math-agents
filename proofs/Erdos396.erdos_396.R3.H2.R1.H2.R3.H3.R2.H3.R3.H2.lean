import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3

-- Credit: @flash631

open scoped BigOperators

lemma sum_padicValNat_eq_factorial (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp [padicValNat_one_right]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), add_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3.H2 := by
  intro k n p hp hkn _ hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hcongr : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) =
      ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    have hadd : (n - i) + (i + 1) = n + 1 := by omega
    have hni0 : n - i ≠ 0 := by omega
    have hi10 : i + 1 ≠ 0 := by omega
    have hilt : padicValNat p (i + 1) < k + 1 := by
      set e := padicValNat p (i + 1)
      have he_dvd : p ^ e ∣ i + 1 := (padicValNat_dvd_iff_le hi10).mpr le_rfl
      have he_le : p ^ e ≤ i + 1 := Nat.le_of_dvd (by omega) he_dvd
      have h2e : e < 2 ^ e := e.lt_two_pow_self
      have h2p : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      omega
    apply le_antisymm
    · set m := min (padicValNat p (n - i)) (k + 1)
      have hm_ni : p ^ m ∣ n - i := (padicValNat_dvd_iff_le hni0).mpr (min_le_left _ _)
      have hm_n1 : p ^ m ∣ n + 1 := (Nat.pow_dvd_pow p (min_le_right _ _)).trans hdvd
      rw [← hadd] at hm_n1
      have hm_i1 : p ^ m ∣ i + 1 := (Nat.dvd_add_right hm_ni).mp hm_n1
      have hm_le : m ≤ padicValNat p (i + 1) := (padicValNat_dvd_iff_le hi10).mp hm_i1
      rcases le_total (padicValNat p (n - i)) (k + 1) with hle | hle
      · simpa [m, min_eq_left hle] using hm_le
      · have hge : k + 1 ≤ padicValNat p (i + 1) := by simpa [m, min_eq_right hle] using hm_le
        omega
    · set e := padicValNat p (i + 1)
      have he_i1 : p ^ e ∣ i + 1 := (padicValNat_dvd_iff_le hi10).mpr le_rfl
      have he_n1 : p ^ e ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans hdvd
      rw [← hadd] at he_n1
      have he_ni : p ^ e ∣ n - i := (Nat.dvd_add_left he_i1).mp he_n1
      exact (padicValNat_dvd_iff_le hni0).mp he_ni
  rw [hcongr, sum_padicValNat_eq_factorial p (k + 1)]
  exact padicValNat_factorial_le p (k + 1)
