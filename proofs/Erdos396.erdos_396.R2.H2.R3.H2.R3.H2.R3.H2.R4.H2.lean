import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H2 := by
  intro p q i hp hi hdvd
  have hpos : 1 ≤ q.centralBinom.factorization p :=
    (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero q)).mp hdvd
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  obtain ⟨hjI, hjc⟩ := Finset.mem_filter.mp hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjI).1
  have hcarry_q : p ^ j ≤ 2 * (q % p ^ j) := by omega
  have hr := Nat.mod_lt q (pow_pos hp.pos j)
  have hlt_pow : p * (q % p ^ j) + i < p ^ (j + 1) := by
    rw [pow_succ']
    have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hr)
    nlinarith
  have hsplit : p * q + i = (p * (q % p ^ j) + i) + p ^ (j + 1) * (q / p ^ j) := by
    have he := congrArg (fun x : ℕ => p * x + i) (Nat.mod_add_div q (p ^ j))
    rw [pow_succ']
    nlinarith
  have hcarry_n : p ^ (j + 1) ≤ 2 * ((p * q + i) % p ^ (j + 1)) := by
    conv_rhs => rw [hsplit]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_pow, pow_succ']
    have := Nat.mul_le_mul_left p hcarry_q
    nlinarith
  have hle_2n : p ^ (j + 1) ≤ (p * q + i) + (p * q + i) := by
    have := Nat.mod_le (p * q + i) (p ^ (j + 1))
    omega
  have hlog : j + 1 ≤ Nat.log p ((p * q + i) + (p * q + i)) :=
    Nat.le_log_of_pow_le hp.one_lt hle_2n
  have hfac_pos : 1 ≤ (p * q + i).centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p ((p * q + i) + (p * q + i))))]
    exact Finset.card_pos.mpr ⟨j + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.succ_pos _, Nat.lt_succ_of_le hlog⟩, by omega⟩⟩
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mpr hfac_pos
