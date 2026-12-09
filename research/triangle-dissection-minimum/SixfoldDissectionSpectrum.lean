import SixfoldParityBases

/-! Every order from thirty-three onward admits a perfect dissection with a sixfold vertex. -/

namespace TriLower.TwoTile

/-- The even and odd seeds reach every order from thirty-three by successive two-tile enlargements. -/
theorem sixfold_board_of_ge_thirty_three {n : ℕ} (hn : 33 ≤ n) : SixBoard n := by
  by_cases odd : n % 2 = 1
  · have eq : 33+2*((n-33)/2) = n := by omega
    exact eq ▸ sixfold_board_33.add_even ((n-33)/2)
  · have eq : 34+2*((n-34)/2) = n := by omega
    exact eq ▸ sixfold_board_34.add_even ((n-34)/2)

/-- Six distinct Euclidean tiles share a vertex in a perfect equilateral dissection
of each order n ≥ 33. The construction gives integral outer and tile lengths. -/
theorem perfect_sixfold_dissection_of_ge_thirty_three {n : ℕ} (hn : 33 ≤ n) :
    HasPerfectSixfoldDissection n :=
  (sixfold_board_of_ge_thirty_three hn).geometric

end TriLower.TwoTile
