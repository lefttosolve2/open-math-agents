import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R2.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2.H1 := by
  intro n p j hp
  have hq : 0 < p ^ j := Nat.pow_pos hp
  have hdiv : (2 * n) / p ^ j = 2 * (n / p ^ j) + (2 * (n % p ^ j)) / p ^ j := by
    have hsum : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
      calc
        2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [Nat.div_add_mod n (p ^ j)]
        _ = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by ring
    rw [hsum]
    exact Nat.mul_add_div hq (2 * (n / p ^ j)) (2 * (n % p ^ j))
  have hdiff : (2 * n) / p ^ j - 2 * (n / p ^ j) = (2 * (n % p ^ j)) / p ^ j := by
    rw [hdiv]
    exact Nat.add_sub_cancel_left _ _
  rw [hdiff]
  have hr : n % p ^ j < p ^ j := Nat.mod_lt _ hq
  have hlt : (2 * (n % p ^ j)) / p ^ j < 2 :=
    (Nat.div_lt_iff_lt_mul hq).mpr (Nat.mul_lt_mul_of_pos_left hr (by decide : 0 < 2))
  omega

