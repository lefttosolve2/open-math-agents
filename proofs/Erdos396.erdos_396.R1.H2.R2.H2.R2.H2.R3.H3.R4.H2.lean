import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3.R4.H2`

When `p ∣ n - i`, `i < p`, and `i ≤ n`, writing `q = (n - i) / p` gives `n = p * q + i`.
For every `j ≥ 1`, Euclidean division yields `n % p ^ (j + 1) = p * (q % p ^ j) + i`, so
`p ^ j ≤ 2 * (q % p ^ j)` implies `p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1))` and
`j + 1 ≤ Nat.log p (2 * n)`. Thus `j ↦ j + 1` injects carries of `q` into carries of `n`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4.H2 := by
  intro p n i hp hip hin hpdvd
  set q := (n - i) / p
  have hmul : p * q = n - i := Nat.mul_div_cancel' hpdvd
  have hn_eq : n = p * q + i := by omega
  apply Finset.card_le_card_of_injOn (fun j => j + 1)
  · intro j hj
    obtain ⟨hj_range, hcarry_q⟩ := mem_filter.mp hj
    have hmod_n : n % p ^ (j + 1) = p * (q % p ^ j) + i := by
      have hdiv_q : q = p ^ j * (q / p ^ j) + q % p ^ j := (Nat.div_add_mod q (p ^ j)).symm
      have hn_split : n = p ^ (j + 1) * (q / p ^ j) + (p * (q % p ^ j) + i) := by
        calc n = p * q + i := hn_eq
          _ = p * (p ^ j * (q / p ^ j) + q % p ^ j) + i := by rw [← hdiv_q]
          _ = p ^ (j + 1) * (q / p ^ j) + (p * (q % p ^ j) + i) := by rw [pow_succ']; ring
      have hlt : p * (q % p ^ j) + i < p ^ (j + 1) := by
        have hqlt : q % p ^ j < p ^ j := Nat.mod_lt q (pow_pos hp.pos j)
        have h1 : p * (q % p ^ j) + p ≤ p * p ^ j := by
          calc p * (q % p ^ j) + p = p * (q % p ^ j + 1) := by ring
            _ ≤ p * p ^ j := Nat.mul_le_mul_left p hqlt
        rw [pow_succ']
        omega
      rw [hn_split, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hcarry_n : p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
      rw [hmod_n]
      calc p ^ (j + 1) = p * p ^ j := by rw [pow_succ']
        _ ≤ p * (2 * (q % p ^ j)) := Nat.mul_le_mul_left p hcarry_q
        _ = 2 * (p * (q % p ^ j)) := by ring
        _ ≤ 2 * (p * (q % p ^ j) + i) := by omega
    have hle : p ^ (j + 1) ≤ 2 * n := hcarry_n.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
    have hlog : j + 1 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos j, hlog⟩, hcarry_n⟩
  · intro a _ b _ hab
    exact Nat.succ.inj hab

