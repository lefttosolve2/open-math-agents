import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H2.R1.H1: if r has order 2d modulo a prime P then P divides r^d + 1 (r^d squares to 1 and is not 1, so it is -1)
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1.H1 := by
  intro P r d hP hd ho
  haveI := Fact.mk hP
  have h1 : ((r : ZMod P) ^ d) * ((r : ZMod P) ^ d) = 1 := by
    rw [← pow_add, ← two_mul, ← ho]
    exact pow_orderOf_eq_one _
  have hne : (r : ZMod P) ^ d ≠ 1 := by
    intro h
    have hdvd := orderOf_dvd_of_pow_eq_one h
    rw [ho] at hdvd
    have := Nat.le_of_dvd hd hdvd
    omega
  rcases mul_self_eq_one_iff.mp h1 with h | h
  · exact absurd h hne
  · apply (CharP.cast_eq_zero_iff (ZMod P) P (r ^ d + 1)).mp
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, h, neg_add_cancel]
