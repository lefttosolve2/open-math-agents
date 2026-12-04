import OMAStatements.S_mo_297397
open OMA.S_mo_297397
namespace OMAAux_S_mo_297397

theorem main_aux : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Ioc 0 N, M (N / n) = 1  := by
  intro N hN
  have h1 := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum
    (ArithmeticFunction.zeta : ArithmeticFunction ℤ) ArithmeticFunction.moebius N
  rw [ArithmeticFunction.coe_zeta_mul_moebius] at h1
  have h2 : ∑ n ∈ Finset.Ioc 0 N, M (N / n)
      = ∑ n ∈ Finset.Ioc 0 N, (ArithmeticFunction.zeta : ArithmeticFunction ℤ) n
          * ∑ m ∈ Finset.Ioc 0 (N / n), ArithmeticFunction.moebius m := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have n0 : n ≠ 0 := (Finset.mem_Ioc.mp hn).1.ne'
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne n0, Nat.cast_one, one_mul]
    rfl
  rw [h2, ← h1]
  simp only [ArithmeticFunction.one_apply]
  rw [Finset.sum_ite_eq']
  exact if_pos (Finset.mem_Ioc.mpr ⟨Nat.one_pos, hN⟩)
end OMAAux_S_mo_297397

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by exact @OMAAux_S_mo_297397.main_aux
