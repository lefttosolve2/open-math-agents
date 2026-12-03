import OMAStatements.S_mo_265780

namespace OMA.P_mo_265780
open OMA.S_mo_265780

theorem solution : ∀ n : ℕ, 0 < n →
    n.divisorsAntidiagonal.card = n.divisors.card := by
  intro n _
  rw [← Nat.map_div_right_divisors, Finset.card_map]

end OMA.P_mo_265780

theorem OMA.solution : type_of% @OMA.S_mo_265780.main := OMA.P_mo_265780.solution
