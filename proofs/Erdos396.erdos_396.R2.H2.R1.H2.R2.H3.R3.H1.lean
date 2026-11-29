import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3.H1 := by
  intro n p j hp hj1 hlt
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  have hdm := Nat.div_add_mod n (p ^ j)
  have hdm2 := Nat.div_add_mod (2 * n) (p ^ j)
  have hmul : p ^ j * (2 * (n / p ^ j) + 1) ≤ p ^ j * ((2 * n) / p ^ j) := Nat.mul_le_mul_left _ (by omega)
  have hdist : p ^ j * (2 * (n / p ^ j) + 1) = 2 * (p ^ j * (n / p ^ j)) + p ^ j := by ring
  have hle1 : 2 * (p ^ j * (n / p ^ j)) + p ^ j ≤ 2 * n := by
    calc 2 * (p ^ j * (n / p ^ j)) + p ^ j = p ^ j * (2 * (n / p ^ j) + 1) := hdist.symm
      _ ≤ p ^ j * ((2 * n) / p ^ j) := hmul
      _ ≤ p ^ j * ((2 * n) / p ^ j) + (2 * n) % p ^ j := Nat.le_add_right _ _
      _ = 2 * n := hdm2
  have h2 : 2 * (p ^ j * (n / p ^ j)) + 2 * (n % p ^ j) = 2 * n := by linarith [hdm]
  have hjle : p ^ j ≤ 2 * (n % p ^ j) := by linarith
  have h2n : p ^ j ≤ 2 * n := hjle.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
  have hjlog : j ≤ Nat.log p (n + n) := by
    rw [← two_mul]; exact Nat.le_log_of_pow_le hp.one_lt h2n
  have hch := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  have hjmem : j ∈ (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hj1, Nat.lt_succ_of_le hjlog⟩, by rw [← two_mul]; exact hjle⟩
  have hcb_pos : 1 ≤ n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hch]
    exact Finset.card_pos.mpr ⟨j, hjmem⟩
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mpr hcb_pos
