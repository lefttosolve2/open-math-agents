import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R2.H1 := by
  intro f d k₀ hmono hd hf X hX
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  set k := Nat.log 3 X with hk
  have h1 : 3 ^ k ≤ X := Nat.pow_log_le_self 3 hX0.ne'
  have h2 : X < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hk0 : k₀ ≤ k := by
    by_contra h
    push_neg at h
    have : 3 ^ (k + 1) ≤ 3 ^ k₀ := Nat.pow_le_pow_right (by norm_num) h
    omega
  have h3 := hf k hk0
  have h4 : f (3 ^ k) ≤ f X := hmono h1
  have h5 : d * f (3 ^ k) ≤ d * f X := Nat.mul_le_mul_left d h4
  have : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  nlinarith
