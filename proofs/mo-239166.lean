import OMAStatements.S_mo_239166

namespace OMA.P_mo_239166
open OMA.S_mo_239166

theorem solution : ∀ a : ℕ → ℤ,
    (∑ d ∈ Finset.range 7, ∑ k ∈ Finset.range 7,
      if d*k=6 then a d else 0) = ∑ d ∈ Nat.divisors 6, a d := by
  intro a
  have hdiv : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [hdiv]
  simp [Finset.sum_range_succ]
  ring

end OMA.P_mo_239166

theorem OMA.solution : type_of% @OMA.S_mo_239166.main := OMA.P_mo_239166.solution
