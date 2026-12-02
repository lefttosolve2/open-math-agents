import OMAStatements.S_mo_297397
import Mathlib

open OMA.S_mo_297397

theorem OMA.one297397 (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioc 0 N, (1 : ArithmeticFunction ℤ) n = 1 := by
  simp only [ArithmeticFunction.one_apply]
  rw [Finset.sum_ite_eq']
  simp [hN]

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)
    ArithmeticFunction.moebius N
  rw [ArithmeticFunction.coe_zeta_mul_moebius, OMA.one297397 N hN] at h
  rw [h]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by
    have := (Finset.mem_Ioc.1 hn).1
    omega
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hn0]
  simp [M]
