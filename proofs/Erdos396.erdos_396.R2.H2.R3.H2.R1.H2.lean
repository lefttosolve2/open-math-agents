import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1

/-! Write n = p^j q + r with r = n mod p^j. A carry p^j ≤ 2 r gives 2 n = 2 p^j q + 2 r ≥ (2 q + 1) p^j,
so floor(2n / p^j) ≥ 2 q + 1. Also p^2 ≤ p^j ≤ 2 r ≤ 2 n since 2 ≤ j. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H2 := by
  intro n p j hp hj h
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hdm := Nat.div_add_mod n (p ^ j)
  have hml := Nat.mod_le n (p ^ j)
  have hpow := Nat.pow_le_pow_right hp.pos hj
  refine ⟨by omega, ?_⟩
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq]
  nlinarith
