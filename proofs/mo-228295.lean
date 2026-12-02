import OMAStatements.S_mo_228295
import Mathlib

-- The sum of the first m+1 odd numbers is (m+1)^2.

namespace OMA.P_mo_228295

theorem main : ∀ m : ℕ, (∑ k ∈ Finset.range (m+1), (2*k+1)) = (m+1)^2 := by
  intro m
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end OMA.P_mo_228295

theorem OMA.solution : type_of% @OMA.S_mo_228295.main := OMA.P_mo_228295.main
