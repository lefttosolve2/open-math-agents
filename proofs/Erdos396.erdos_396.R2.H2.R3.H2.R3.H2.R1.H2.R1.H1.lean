import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1
import Mathlib
-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R1
-- Credit: @weed1231
-- Kummer's theorem (Mathlib: Nat.factorization_choose') counts the carry positions; one carry
-- makes the valuation positive.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1.H1 := by
  intro n p j hp hj hc
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hmodle : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have hjp : j < p ^ j := Nat.lt_pow_self hp.one_lt
  have hjn : j < 2 * n + 1 := by omega
  have hlog : Nat.log p (n + n) < n + n + 1 := by
    have := Nat.log_le_self p (n + n)
    omega
  have hfac : (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 (2 * n + 1)).filter fun i => p ^ i ≤ n % p ^ i + n % p ^ i).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp hlog
  have hpos : 0 < ((Finset.Ico 1 (2 * n + 1)).filter fun i => p ^ i ≤ n % p ^ i + n % p ^ i).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, hjn⟩, by omega⟩⟩
  rw [← hfac] at hpos
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mpr hpos
