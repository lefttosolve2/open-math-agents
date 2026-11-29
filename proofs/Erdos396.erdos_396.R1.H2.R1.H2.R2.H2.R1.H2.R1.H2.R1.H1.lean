import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro x p hp hdiv
  have hmul : p * (x / p) = x := Nat.mul_div_cancel' hdiv
  have hprod : p * (2 * (x / p)) = 2 * x := by
    calc
      p * (2 * (x / p)) = 2 * (p * (x / p)) := by ring
      _ = 2 * x := by rw [hmul]
  constructor
  · intro h
    have := Nat.mul_le_mul_left p h
    rw [hprod, ← pow_two] at this
    exact this
  · intro h
    rw [pow_two] at h
    have : p * p ≤ p * (2 * (x / p)) := by
      rw [hprod]
      exact h
    exact Nat.le_of_mul_le_mul_left this hp
