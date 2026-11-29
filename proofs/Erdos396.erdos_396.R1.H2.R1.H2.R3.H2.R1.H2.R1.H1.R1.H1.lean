import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H1.R1
-- Credit: @weed1231
-- m % p ^ 2 = m % p + p * (m / p % p) = p * (m / p % p) for p dividing m; then cancel p.
-- The remainder step follows the single_digit_iff proof in the parent reduction file.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro p m hp hd hc
  have hrem : m % p ^ 2 = p * (m / p % p) := by
    simpa [Nat.mod_eq_zero_of_dvd hd] using (Nat.mod_pow_succ (x := m) (b := p) (k := 1))
  rw [hrem, pow_two, Nat.mul_left_comm 2 p] at hc
  exact Nat.le_of_mul_le_mul_left hc hp
