import OMAStatements.S_mo_273733
import Mathlib

/-!
# Disproof of mo-273733

We disprove the claim that for all natural numbers `0 < a < N`,
`|S N a| ≤ (N.primeFactors.card : ℝ) - 1`, by taking the counterexample `N = 2` and `a = 1`.
For `N = 2`, the set of prime factors is `{2}`, which has cardinality `1`, so the right-hand side
is `0`. Meanwhile, the unique nonempty subset of `{2}` is `{2}`, giving
`S 2 1 = (-1)^2 * Int.fract (1 / 2) = 1 / 2`, contradicting `|S 2 1| ≤ 0`.
-/

open OMA.S_mo_273733

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273733.main) := by
  intro h
  have h21 := h 2 1 (by norm_num) (by norm_num)
  have hpf : (2 : ℕ).primeFactors = {2} := by
    exact Nat.Prime.primeFactors Nat.prime_two
  have hfilter :
      (({2} : Finset ℕ).powerset.filter (fun T => T.Nonempty)) = {{2}} := by
    decide
  have hS : S 2 1 = 1 / 2 := by
    unfold S
    rw [hpf, hfilter]
    simp only [Finset.sum_singleton, Finset.card_singleton, Finset.prod_singleton]
    have hfract : Int.fract ((1 : ℝ) / (2 : ℝ)) = 1 / 2 := by
      rw [Int.fract_eq_self]
      constructor <;> norm_num
    norm_num [hfract]
  rw [hS, hpf] at h21
  simp only [Finset.card_singleton, Nat.cast_one] at h21
  norm_num at h21
