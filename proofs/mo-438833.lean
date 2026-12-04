import OMAStatements.S_mo_438833

namespace OMA.P_mo_438833
open OMA.S_mo_438833

theorem solution : ∀ (N k : ℕ),
  (∑ i ∈ Finset.range k, ((N:ℤ)^2 + 2*N*i)) =
    (k:ℤ)*N^2 + N*k*(k-1) := by
  intro N k
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

end OMA.P_mo_438833

theorem OMA.solution : type_of% @OMA.S_mo_438833.main := OMA.P_mo_438833.solution
