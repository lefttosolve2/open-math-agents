import OMAStatements.S_mo_191601
import Mathlib

/-!
# Proof of MO 191601: Evaluating products of cyclotomic polynomials at roots of unity

1. Cancels `X - 1` in `ℤ[X]` between `(X - 1) * ∑_{i=0}^{kn} X^i = X^(kn+1) - 1` and
   `Polynomial.prod_cyclotomic_eq_X_pow_sub_one`.
2. Each coefficient of `∑ X^i` is nonnegative by `Finset.sum_nonneg` and `Polynomial.coeff_X_pow`.
3. Evaluates at `z` with `z^n = 1`: `kn + 1` when `z = 1`, and `1` when `z ≠ 1` by canceling `z - 1`.
-/

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_191601.main := by
  intro n k hn
  set m := k * n + 1
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨?_, ?_, ?_⟩
  · have hX1 : (X - 1 : ℤ[X]) ≠ 0 := by
      intro h
      have hc := congrArg (fun p : ℤ[X] => p.coeff 1) h
      simp [coeff_one] at hc
    have hgeom : (X - 1 : ℤ[X]) * (∑ i ∈ Finset.range m, (X : ℤ[X]) ^ i) = (X : ℤ[X]) ^ m - 1 := by
      rw [mul_comm]
      exact geom_sum_mul (X : ℤ[X]) m
    have hcyc : ∏ d ∈ m.divisors, cyclotomic d ℤ = (X : ℤ[X]) ^ m - 1 :=
      Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm ℤ
    have h1mem : (1 : ℕ) ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩
    have hsplit : (X - 1 : ℤ[X]) * ∏ d ∈ m.divisors.erase 1, cyclotomic d ℤ =
        (X : ℤ[X]) ^ m - 1 := by
      rw [← hcyc, ← Polynomial.cyclotomic_one ℤ]
      exact Finset.mul_prod_erase m.divisors (fun d => cyclotomic d ℤ) h1mem
    exact mul_left_cancel₀ hX1 (hgeom.trans hsplit.symm)
  · intro m'
    rw [finsetSum_coeff]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [coeff_X_pow]
    split_ifs <;> norm_num
  · intro z hz
    simp only [map_sum, map_pow, aeval_X]
    split_ifs with hz1
    · simp [hz1]
    · have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      refine mul_left_cancel₀ hzsub ?_
      rw [mul_comm (z - 1), geom_sum_mul, mul_one]
      have hzpow : z ^ (k * n + 1) = z := by
        rw [pow_succ, mul_comm k n, pow_mul, hz, one_pow, one_mul]
      exact congrArg (· - 1) hzpow
