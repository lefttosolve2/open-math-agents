import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3.H1 := by
  intro n p j hp hcarry
  have hpj : 0 < p ^ j := pow_pos hp j
  have hsplit : n % p ^ (j + 1) = p * ((n / p) % p ^ j) + n % p := by
    set q := n / p
    set rem := n % p
    have h1 : n = p * q + rem := (Nat.div_add_mod n p).symm
    have h2 : q = p ^ j * (q / p ^ j) + q % p ^ j := (Nat.div_add_mod q (p ^ j)).symm
    have h3 : n = p ^ (j + 1) * (q / p ^ j) + (p * (q % p ^ j) + rem) := by
      calc n = p * q + rem := h1
        _ = p * (p ^ j * (q / p ^ j) + q % p ^ j) + rem := congrArg (fun x => p * x + rem) h2
        _ = p * p ^ j * (q / p ^ j) + (p * (q % p ^ j) + rem) := by ring
        _ = p ^ (j + 1) * (q / p ^ j) + (p * (q % p ^ j) + rem) := by rw [← pow_succ']
    have hrem_lt : rem < p := Nat.mod_lt n hp
    have hq_lt : q % p ^ j < p ^ j := Nat.mod_lt q hpj
    have hlt : p * (q % p ^ j) + rem < p ^ (j + 1) := by
      rw [pow_succ']
      have : q % p ^ j + 1 ≤ p ^ j := hq_lt
      nlinarith
    rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hsplit, pow_succ']
  calc p * p ^ j ≤ p * (2 * ((n / p) % p ^ j)) := Nat.mul_le_mul_left p hcarry
    _ = 2 * (p * ((n / p) % p ^ j)) := by ring
    _ ≤ 2 * (p * ((n / p) % p ^ j) + n % p) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
