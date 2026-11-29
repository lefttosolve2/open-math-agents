import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41.H3.R4.H1`

By Kummer's theorem (`Nat.factorization_choose'`), `p ∣ n.centralBinom` implies the existence
of a carry scale `j ≥ 1` with `p ^ j ≤ 2 * (n % p ^ j)`. Since `p ∣ n - i` and `2 * i < p`,
we have `n % p = i < p / 2`, ruling out `j = 1`, so `2 ≤ j`; and the carry at `p ^ j` gives
the Legendre quotient jump `2 * (n / p ^ j) < (2 * n) / p ^ j`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R4.H1 := by
  intro p n i hp h2i hin hpdvd hcb
  have hpos : 0 < n.centralBinom.factorization p :=
    hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) hcb
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  rw [mem_filter, mem_Ico] at hj
  have hj1 : 1 ≤ j := hj.1.1
  have hcarry : p ^ j ≤ 2 * (n % p ^ j) := by omega
  have hmod : n % p = i := by
    have h : i % p = n % p := (Nat.modEq_iff_dvd' hin).mpr hpdvd
    rw [← h]
    exact Nat.mod_eq_of_lt (by omega)
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have heq : j = 1 := by omega
    subst heq
    rw [pow_one, hmod] at hcarry
    omega
  refine ⟨j, hj2, ?_⟩
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hdm := Nat.div_add_mod n (p ^ j)
  have h1 : (2 * (n / p ^ j) + 1) * p ^ j ≤ 2 * n := by
    have e : (2 * (n / p ^ j) + 1) * p ^ j = 2 * (p ^ j * (n / p ^ j)) + p ^ j := by ring
    rw [e]
    omega
  exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hq).mpr h1)

