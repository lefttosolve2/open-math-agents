import DoubleSixfoldNesting
import TwoSixfoldSpectrum

namespace TriLower

/-- Starting with one or two marks, each 44-tile enlargement supplies two more.
For positive even k the sufficient order is 22k+1, and for odd k it is 22k+8. -/
theorem double_sixfold_by_parity {n k : ℕ} (hn : 15≤n) (room : 22*k+1+7*(k%2)≤n) :
    HasManySixfoldVertices n k := by
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · obtain ⟨B⟩ := empty_marked_table hn
    exact B.geometric
  by_cases odd : k%2=1
  · let j := k/2
    have large : 30≤n-44*j := by dsimp [j]; omega
    obtain ⟨B⟩ := iterate_two_marks (TwoTile.sixfold_board_of_ge_thirty large).one_marked j
    have en : n-44*j+44*j=n := by omega
    have ek : 1+2*j=k := by dsimp [j]; omega
    exact en ▸ ek ▸ B.geometric
  · let j := k/2-1
    have large : 45≤n-44*j := by dsimp [j]; omega
    obtain ⟨B⟩ := iterate_two_marks (TwoTile.marked_board_two_of_ge_45 large).toMarkedTable j
    have en : n-44*j+44*j=n := by omega
    have ek : 2+2*j=k := by dsimp [j]; omega
    exact en ▸ ek ▸ B.geometric

theorem double_sixfold_density {n : ℕ} (hn : 15≤n) :
    HasManySixfoldVertices n ((n-8)/22) := double_sixfold_by_parity hn (by omega)

end TriLower
#print axioms TriLower.double_sixfold_by_parity
#print axioms TriLower.double_sixfold_density
