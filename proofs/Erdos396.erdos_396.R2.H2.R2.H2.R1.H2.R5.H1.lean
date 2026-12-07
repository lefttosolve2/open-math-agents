import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R5
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R5.H1 := by
  intro p n i j hp hip hin hdvd hj h
  obtain ⟨b, hb⟩ := hdvd
  have hpos : 0 < p := hp.pos
  have hbdiv : (n - i) / p = b := by rw [hb, Nat.mul_div_cancel_left _ hpos]
  rw [hbdiv] at h
  have hn : n = p * b + i := by omega
  have hmj : 0 < p ^ j := pow_pos hpos j
  set c := b % p ^ j with hc
  have hclt : c < p ^ j := Nat.mod_lt _ hmj
  have hbd : b = p ^ j * (b / p ^ j) + c := (Nat.div_add_mod b (p ^ j)).symm
  have hsplit : n = p ^ (j + 1) * (b / p ^ j) + (p * c + i) := by
    rw [hn, pow_succ]
    conv_lhs => rw [hbd]
    ring
  have hlt : p * c + i < p ^ (j + 1) := by
    rw [pow_succ]
    have : p * c + p ≤ p * p ^ j := by nlinarith
    nlinarith
  have hmod : n % p ^ (j + 1) = p * c + i := by
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod, pow_succ]
  nlinarith
