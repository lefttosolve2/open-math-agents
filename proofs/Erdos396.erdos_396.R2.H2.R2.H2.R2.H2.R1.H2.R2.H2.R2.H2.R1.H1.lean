import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
# Step `H1` of the reduction `Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R2.H2.R2.H2.R1`

An upper-half base-`p` digit at place `r` (`p <= 2 * (m / p ^ r % p)`) gives a carry at
place `r + 1`: by `Nat.mod_pow_succ`, `m % p ^ (r + 1) = m % p ^ r + p ^ r * digit`,
so `p ^ (r + 1) = p ^ r * p <= p ^ r * (2 * digit) <= 2 * (m % p ^ (r + 1))`.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro p m r h
  rw [Nat.mod_pow_succ, pow_succ]
  have h1 : p ^ r * p ≤ p ^ r * (2 * (m / p ^ r % p)) := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le (m % p ^ r)]
