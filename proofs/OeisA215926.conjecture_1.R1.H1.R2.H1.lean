import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R2
import Mathlib

open OeisA215926 ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! `σ` is multiplicative and `σ(p^e) = 1 + p (1 + ⋯ + p^(e-1)) ≡ 1 (mod p)`. -/

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R2.H1 := by
  intro k p hk he hp hpk hnd
  exfalso
  apply hnd
  have hN0 : 0 < k := hk.pos
  set M := k / p ^ (k).factorization p with hM
  have hcop : Nat.Coprime (p ^ (k).factorization p) M :=
    (Nat.coprime_ordCompl hp hN0.ne').pow_left _
  have hsplit : p ^ (k).factorization p * M = k := Nat.ordProj_mul_ordCompl_eq_self _ p
  obtain ⟨X, hX⟩ : ∃ X, sigma 1 (p ^ (k).factorization p) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range ((k).factorization p), p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hG : sigma 1 (k) = sigma 1 M + p * (X * sigma 1 M) := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop, hX]
    ring
  have h2 : p ∣ 1 + sigma 1 k := by rw [he]; exact Dvd.dvd.mul_left hpk 2
  have e : 1 + sigma 1 k = (1 + sigma 1 M) + p * (X * sigma 1 M) := by rw [hG]; ring
  rw [e] at h2
  exact (Nat.dvd_add_left (dvd_mul_right p _)).mp h2
