import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R2

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R2.H1 := by
  intro f d k₀ hf _ h X hX
  have hpos : 0 < X := lt_of_lt_of_le (pow_pos (by decide : 0 < (3 : ℕ)) k₀) hX
  have hp := Nat.pow_log_le_self 3 hpos.ne'
  have hk := Nat.le_log_of_pow_le (by decide : 1 < (3 : ℕ)) hX
  calc
    X ≤ 3 ^ (Nat.log 3 X + 1) := (Nat.lt_pow_succ_log_self (by decide) X).le
    _ = 3 * 3 ^ Nat.log 3 X := by rw [pow_succ, Nat.mul_comm]
    _ ≤ 3 * (d * f (3 ^ Nat.log 3 X)) := Nat.mul_le_mul_left 3 (h _ hk)
    _ ≤ 3 * (d * f X) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left d (hf hp))
    _ = 3 * d * f X := (Nat.mul_assoc _ _ _).symm
