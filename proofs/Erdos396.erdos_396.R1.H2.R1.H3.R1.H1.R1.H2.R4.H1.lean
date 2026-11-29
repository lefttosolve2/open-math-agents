import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R4.H1`

1. For `M = (k + 2)! ^ 2 * ∏_{q ≤ B, prime} q`, every prime `k + 2 < p ≤ B` divides `M` and
   hence `M * (t + 1)`. Since `(M * (t + 1) - (k + 3) + j) + (k + 3 - j) = M * (t + 1)` with
   `0 < k + 3 - j ≤ k + 2 < p`, `p` cannot divide `M * (t + 1) - (k + 3) + j`.
2. Any upper-half base-`p` digit `r` of `m` (`p ≤ 2 * ((m / p ^ r) % p)`) yields a carry at
   `j = r + 1 ∈ Ico 1 (Nat.log p (2 * m) + 1)`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4.H1 := by
  constructor
  · intro k B hk hkB
    let P := (range (B + 1)).filter Nat.Prime
    let M := (k + 2).factorial ^ 2 * ∏ q ∈ P, q
    have hP_pos : 0 < ∏ q ∈ P, q := Finset.prod_pos fun q hq => (mem_filter.mp hq).2.pos
    have hfac_ge : k + 2 ≤ (k + 2).factorial := Nat.self_le_factorial (k + 2)
    have hM_gt : k + 3 < M := by
      have hsq : k + 3 < (k + 2).factorial ^ 2 := by nlinarith
      have hmul : (k + 2).factorial ^ 2 ≤ M := Nat.le_mul_of_pos_right _ hP_pos
      omega
    refine ⟨hM_gt, dvd_mul_right _ _, ?_, ?_⟩
    · intro p hp hpdvd
      rcases hp.dvd_mul.mp hpdvd with hfac_sq | hprim
      · have hle := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hfac_sq)
        omega
      · obtain ⟨q, hqP, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprim
        have hq := mem_filter.mp hqP
        have hpeq := (Nat.prime_dvd_prime_iff_eq hp hq.2).mp hpq
        subst hpeq
        exact Nat.lt_succ_iff.mp (mem_range.mp hq.1)
    · intro t j hj hjL p hp hkp hpB hpdvd
      have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      have hp_mem : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
      have hp_dvd_Mt : p ∣ M * (t + 1) :=
        ((Finset.dvd_prod_of_mem _ hp_mem).trans (dvd_mul_left _ _)).trans (dvd_mul_right M (t + 1))
      have hsplit : (M * (t + 1) - (k + 3) + j) + (k + 3 - j) = M * (t + 1) := by omega
      have hp_dvd_rem : p ∣ k + 3 - j := (Nat.dvd_add_right hpdvd).mp (hsplit.symm ▸ hp_dvd_Mt)
      have hle := Nat.le_of_dvd (by omega : 0 < k + 3 - j) hp_dvd_rem
      omega
  · intro m p r hp hdig
    have hquot := Nat.div_mul_le_self (m % p ^ (r + 1)) (p ^ r)
    rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
    have hcarry : p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1)) := by
      calc p ^ (r + 1) = p ^ r * p := by rw [pow_succ]
        _ ≤ p ^ r * (2 * ((m / p ^ r) % p)) := Nat.mul_le_mul_left _ hdig
        _ = 2 * (((m / p ^ r) % p) * p ^ r) := by ring
        _ ≤ 2 * (m % (p ^ r * p)) := Nat.mul_le_mul_left 2 hquot
        _ = 2 * (m % p ^ (r + 1)) := by rw [pow_succ]
    have hle : p ^ (r + 1) ≤ 2 * m := hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le m _))
    have hlog : r + 1 ≤ Nat.log p (2 * m) := Nat.le_log_of_pow_le hp.one_lt hle
    exact Finset.card_pos.mpr ⟨r + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le hlog⟩, hcarry⟩⟩

