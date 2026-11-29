import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3.H2 := by
  intro q e a S hq _hq2 _ha hS hbal p hp r hr hr3 hrdvd
  have hr_lhs : r ∣ (1 + 2 ^ a) * (1 + q ^ e) * (∏ x ∈ S, (1 + x)) :=
    dvd_mul_of_dvd_right (hrdvd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) _
  rw [hbal] at hr_lhs
  have hnot2 : ¬ r ∣ 2 ^ (a + 1) := fun hd => by
    have hr2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd)
    omega
  rcases hr.dvd_mul.mp hr_lhs with hr1 | hrS
  · have hrqe : r ∣ q ^ e := (hr.dvd_mul.mp hr1).resolve_left hnot2
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrqe))
  · obtain ⟨y, hy, hry⟩ := hr.prime.exists_mem_finset_dvd hrS
    have heq : r = y := (Nat.prime_dvd_prime_iff_eq hr (hS y hy).1).mp hry
    exact Or.inr (heq ▸ hy)
