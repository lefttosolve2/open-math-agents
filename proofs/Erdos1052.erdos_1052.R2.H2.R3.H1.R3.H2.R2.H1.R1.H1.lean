import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H1.R1.H1`

If `ordCompl[2] (1 + q) = 1` then `1 + q = 2 ^ v` with `v = (1 + q).factorization 2`
(`Nat.ordProj_mul_ordCompl_eq_self`). Since `q > 3`, `2 ^ v ≥ 5`, so `v ≥ 3`. And `q = 2 ^ v - 1`
is prime, so `v` is prime by Mathlib's `Nat.prime_of_pow_sub_one_prime`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1.H1 := by
  intro q hq hq3 hc
  set v := (1 + q).factorization 2 with hv
  have hpow : 2 ^ v = 1 + q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hc, mul_one] at h
    exact h
  have hv3 : 3 ≤ v := by
    by_contra hlt
    have hlt' : v < 3 := by omega
    interval_cases v <;> omega
  refine ⟨hv3, ?_⟩
  have hq' : (2 ^ v - 1).Prime := by
    have h : 2 ^ v - 1 = q := by omega
    rw [h]
    exact hq
  exact (Nat.prime_of_pow_sub_one_prime (by omega) hq').2
