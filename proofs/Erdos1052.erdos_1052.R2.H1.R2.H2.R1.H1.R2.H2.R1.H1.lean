import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R1.H1 := by
  intro p q r hp hne hdiv
  have hr : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have h2 : p ∣ 2 := by simpa [hr0, pow_zero] using hdiv
    exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have hnot : ¬ p ∣ q := by
    intro hdvd
    have hqr : p ∣ q ^ r := dvd_pow hdvd (Nat.ne_of_gt hr)
    have h1 : p ∣ 1 := (Nat.dvd_add_left hqr).mp hdiv
    exact hp.not_dvd_one h1
  exact ⟨hr, (hp.coprime_iff_not_dvd.mpr hnot).symm⟩
