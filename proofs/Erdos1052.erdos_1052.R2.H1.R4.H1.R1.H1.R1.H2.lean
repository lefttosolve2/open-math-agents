import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R4.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R4.H1.R1.H1.R1
-- Credit: @gbkr

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1.H2 := by
  intro M E e hp hle
  apply Finset.prod_dvd_of_isRelPrime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp
      (Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp a ha) (hp b hb)).mpr hab))
  · intro q hq
    exact Nat.dvd_factorial (pow_pos (hp q hq).pos _) (hle q hq)
