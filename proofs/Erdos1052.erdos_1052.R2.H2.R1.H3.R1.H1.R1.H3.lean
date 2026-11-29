import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1

open Finset
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1.H3 := by
  rintro d k a T ⟨_, primes, bal⟩ p hp
  have h := Nat.ordCompl_dvd (p+1) 2
  have div := (h.trans (show p+1 ∣ ∏ q ∈ T, (1+q) by
    rw [Nat.add_comm p 1]; exact dvd_prod_of_mem (fun q => 1+q) hp)).mul_left (2^a+1)
  rw [bal, mul_assoc] at div
  have odd := (Nat.coprime_ordCompl Nat.prime_two (by omega : p+1 ≠ 0)).symm
  have hd := (odd.pow_right _).dvd_of_dvd_mul_left div
  rw [← prod_filter_mul_prod_filter_not T (fun q => q ∣ p+1), ← mul_assoc] at hd
  apply Nat.Coprime.dvd_of_dvd_mul_right _ hd
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨ht,hn⟩ := mem_filter.mp hq
  exact ((primes q ht).1.coprime_iff_not_dvd.mpr (fun H => hn (H.trans h))).symm
