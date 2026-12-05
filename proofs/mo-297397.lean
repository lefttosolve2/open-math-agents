import OMAStatements.S_mo_297397
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Problem: Computing Mertens' function in time O(sqrt(x)) - in practice
-- Upstream: formal-conjectures statements/mo-297397.lean:0 (declaration OMA.S_mo_297397.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  have h := sum_Ioc_mul_eq_sum_sum (R := ℤ) (ArithmeticFunction.zeta : ArithmeticFunction ℤ) ArithmeticFunction.moebius N
  rw [coe_zeta_mul_moebius] at h
  have h1 : ∑ n ∈ Finset.Ioc 0 N, (1 : ArithmeticFunction ℤ) n = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb
      simp [ArithmeticFunction.one_apply, hb]
    · intro h1
      exact absurd (Finset.mem_Ioc.mpr ⟨Nat.one_pos, hN⟩) h1
  rw [h1] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by
    have := (Finset.mem_Ioc.mp hn).1
    omega
  simp [OMA.S_mo_297397.M, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hn0]
