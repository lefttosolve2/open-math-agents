import FifteenThroughRankFive
import CheckedThroughFive
import FigureEightConstruction
import LowRankMinimum
namespace TriLower
theorem least_perfect_dissection :
    IsLeast {n : ℕ | 2≤n ∧ OMA.S_oeis_a290653.HasPerfectDissection n} 15 := by
  refine ⟨⟨by decide,Fig8.fifteen⟩,?_⟩
  intro n hn
  exact fifteen_le_of_checked_five checked_row_certificate_five hn.1 hn.2

theorem least_perfect_dissection_by_edge_matching :
    IsLeast {n : ℕ | 2≤n ∧ OMA.S_oeis_a290653.HasPerfectDissection n} 15 := by
  refine ⟨⟨by decide, Fig8.fifteen⟩, ?_⟩
  intro n hn
  exact fifteen_le_physical hn.1 hn.2
end TriLower
#print axioms TriLower.least_perfect_dissection
#print axioms TriLower.least_perfect_dissection_by_edge_matching
