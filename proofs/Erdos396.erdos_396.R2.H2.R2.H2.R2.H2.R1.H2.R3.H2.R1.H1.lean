import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R1
import Mathlib

open Finset

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R1.H1 := by
  intro p v j hp hj hcarry
  have hv : 0 < v := by
    by_contra h0
    have hv0 : v = 0 := by omega
    have hpow : 0 < p ^ j := Nat.pow_pos hp.pos
    rw [hv0, Nat.zero_mod, mul_zero] at hcarry
    omega
  have hjle : j ≤ Nat.log p (2 * v) :=
    (Nat.le_log_iff_pow_le hp.one_lt (by omega : 2 * v ≠ 0)).2
      (le_trans hcarry (Nat.mul_le_mul_left 2 (Nat.mod_le v (p ^ j))))
  have hX : v ≤ 2 * v := by omega
  have hlog : Nat.log p (2 * v) < Nat.log p (2 * v) + 1 := Nat.lt_succ_self _
  have hfac := Nat.factorization_choose hp hX hlog
  have hsub : 2 * v - v = v := by omega
  have hI : Ico 1 (Nat.log p (2 * v) + 1) = Icc 1 (Nat.log p (2 * v)) := by
    simpa using (Ico_succ_right_eq_Icc (1 : ℕ) (Nat.log p (2 * v)))
  have hcard : 1 ≤ ((Icc 1 (Nat.log p (2 * v))).filter fun i => p ^ i ≤ 2 * (v % p ^ i)).card := by
    have : ((Icc 1 (Nat.log p (2 * v))).filter fun i => p ^ i ≤ 2 * (v % p ^ i)).Nonempty :=
      ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj, hjle⟩, hcarry⟩⟩
    have hlt := this.card_pos
    omega
  have heq : (Nat.centralBinom v).factorization p =
      ((Icc 1 (Nat.log p (2 * v))).filter fun i => p ^ i ≤ 2 * (v % p ^ i)).card := by
    rw [Nat.centralBinom, hfac, hsub, hI]
    congr 1
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨hi, hc⟩
      exact ⟨hi, by simpa [two_mul] using hc⟩
    · rintro ⟨hi, hc⟩
      exact ⟨hi, by simpa [two_mul] using hc⟩
  have hone : 1 ≤ (Nat.centralBinom v).factorization p := by
    rw [heq]
    exact hcard
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos v).ne').2 hone
