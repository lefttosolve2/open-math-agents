import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2
import Mathlib

open ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Omega

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2
-- Credit: @BeardMatt
-- Mersenne shifts at most the threshold are at most A.card of them.
-- A larger Mersenne shift 2^k - 1 has k at least 13.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2.H1 := by
  intro c _hc _hcore A _hAsub _hAcard a S _b _u _ha hfilt _hsub _hS
  constructor
  · apply Finset.card_le_card
    intro t ht
    rw [← hfilt]
    have htS : t ∈ S := (Finset.mem_filter.mp ht).1
    have hle : t ≤ 4096 * (Ω c + 1) := (Finset.mem_filter.mp ht).2.2
    exact Finset.mem_filter.mpr ⟨htS, hle⟩
  · intro t _ht hord hbig
    have hpow : 1 + t = 2 ^ (1 + t).factorization 2 := by
      have hproj := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
      rw [hord, mul_one] at hproj
      exact hproj.symm
    have hk : 13 ≤ (1 + t).factorization 2 := by
      by_contra hklt
      have hk12 : (1 + t).factorization 2 ≤ 12 := by omega
      have hle2 : 2 ^ (1 + t).factorization 2 ≤ 2 ^ 12 :=
        Nat.pow_le_pow_right (by decide : 2 > 0) hk12
      have hpow12 : 2 ^ 12 = 4096 := by decide
      have hsum : 1 + t ≤ 4096 := by
        calc
          1 + t = 2 ^ (1 + t).factorization 2 := hpow
          _ ≤ 2 ^ 12 := hle2
          _ = 4096 := hpow12
      have ht_le : t ≤ 4095 := by omega
      have hB : 4096 ≤ 4096 * (Ω c + 1) :=
        Nat.mul_le_mul_left 4096 (Nat.le_add_left 1 (Ω c))
      omega
    exact ⟨hk, hpow⟩
