import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R3.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1.H1
  intro p q r hp hp2 hd
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, pow_zero] at hd
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
      exact absurd this hp2
    · exact h
  refine ⟨hr, ?_⟩
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hq
  have h1 : p ∣ q ^ r := dvd_pow hq hr.ne'
  have : p ∣ 1 := (Nat.dvd_add_right h1).mp (by rwa [add_comm] at hd)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

end ODStep_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1.H1 := ODStep_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1_H1.leaf
