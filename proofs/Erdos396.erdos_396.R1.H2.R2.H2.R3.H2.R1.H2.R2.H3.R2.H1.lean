import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R2
import Mathlib

/-! Each Legendre term `⌊2n / p^j⌋ - 2⌊n / p^j⌋` is the carry bit at position `j`. -/

open Nat

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R2.H1 := by
  intro p n j hp
  have hpow : 0 < p ^ j := pow_pos hp j
  set q : ℕ := n / p ^ j
  set r : ℕ := n % p ^ j
  have hr : r < p ^ j := mod_lt n hpow
  have hn : p ^ j * q + r = n := div_add_mod n (p ^ j)
  have h2n : 2 * n = 2 * r + p ^ j * (2 * q) := by
    calc
      2 * n = 2 * (p ^ j * q + r) := by rw [hn]
      _ = 2 * (p ^ j * q) + 2 * r := by rw [mul_add]
      _ = p ^ j * (2 * q) + 2 * r := by rw [mul_left_comm]
      _ = 2 * r + p ^ j * (2 * q) := by rw [add_comm]
  have hdiv : (2 * n) / p ^ j = (2 * r) / p ^ j + 2 * q := by
    rw [h2n]
    exact add_mul_div_left (2 * r) (2 * q) hpow
  have hdiff : (2 * n) / p ^ j - 2 * (n / p ^ j) = (2 * r) / p ^ j := by
    rw [hdiv]
    simp [q]
  have hlt : 2 * r < 2 * p ^ j := mul_lt_mul_of_pos_left hr (by decide : 0 < 2)
  rw [hdiff]
  split_ifs with hcarry
  · have hge : 1 ≤ (2 * r) / p ^ j :=
      (le_div_iff_mul_le hpow).2 (by simpa [one_mul] using hcarry)
    have hltDiv : (2 * r) / p ^ j < 2 :=
      (div_lt_iff_lt_mul hpow).2 (by simpa [mul_comm] using hlt)
    omega
  · exact div_eq_of_lt (by omega)
