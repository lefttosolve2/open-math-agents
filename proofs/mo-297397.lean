import OMAStatements.S_mo_297397
import Mathlib

-- `∑_{n ≤ N} (ζ * μ)(n) = ∑_{n ≤ N} ζ(n) M(⌊N/n⌋)` and `ζ * μ = 1`.

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

open ArithmeticFunction OMA.S_mo_297397 in
theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  have h := sum_Ioc_mul_eq_sum_sum (R := ℤ) (ζ : ArithmeticFunction ℤ) μ N
  rw [coe_zeta_mul_moebius] at h
  have h1 : ∑ n ∈ Finset.Ioc 0 N, (1 : ArithmeticFunction ℤ) n = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b hb hb1
      simp [hb1]
    · intro h; exact absurd (Finset.mem_Ioc.2 ⟨Nat.one_pos, hN⟩) h
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := (Finset.mem_Ioc.1 hn).1.ne'
  simp [natCoe_apply, zeta_apply, hn0, M]
