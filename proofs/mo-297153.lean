import OMAStatements.S_mo_297153

namespace OMA.P_mo_297153

open OMA.S_mo_297153

theorem solution : ∀ (β : ℂ) (n : ℕ),
    (∑ i ∈ Finset.range (n+1), β^(2^i)) =
      β + ∑ i ∈ Finset.range n, (β^2)^(2^i) := by
  intro β n
  rw [Finset.sum_range_succ']
  simp only [pow_zero, pow_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, pow_succ']

end OMA.P_mo_297153

theorem OMA.solution : type_of% @OMA.S_mo_297153.main := OMA.P_mo_297153.solution
