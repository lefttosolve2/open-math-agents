import PairedShellPadding
import PrimedParitySeeds
import TwoSixfoldSpectrum

namespace TriLower

/-- Odd k marks are possible at all orders from 16k+14 onward.
Even positive k marks are possible from 16k+15 onward. -/
theorem paired_sixfold_by_parity {n k : ℕ} (hn : 15 ≤ n) (room : 16*k+15 ≤ n+k%2) :
    HasManySixfoldVertices n k := by
  by_cases zero : k=0
  · subst k
    obtain ⟨B⟩ := empty_marked_table hn
    exact B.geometric
  by_cases one : k=1
  · subst k
    obtain ⟨B⟩ := (TwoTile.sixfold_board_of_ge_thirty (show 30 ≤ n by omega)).one_marked
    exact B.geometric
  by_cases two : k=2
  · subst k
    exact TwoTile.two_sixfold_vertices_of_ge_45 (by omega)
  by_cases odd : k%2=1
  · let j := (k-3)/2
    have size : 30+32*(j+1) ≤ n := by dsimp [j]; omega
    have count : 1+2*(j+1)=k := by dsimp [j]; omega
    exact count ▸ paired_shell_all_orders Shell17.seed30 Shell17.primed_one_31 j size
  · let j := (k-4)/2
    have size : 47+32*(j+1) ≤ n := by dsimp [j]; omega
    have count : 2+2*(j+1)=k := by dsimp [j]; omega
    exact count ▸ paired_shell_all_orders (Shell17.step Shell17.seed30)
      (Shell17.step Shell17.primed_one_31) j size

/-- Every order n≥15 supports at least floor((n−15)/16) different sixfold points. -/
theorem padded_sixfold_density {n : ℕ} (hn : 15 ≤ n) :
    HasManySixfoldVertices n ((n-15)/16) := paired_sixfold_by_parity hn (by omega)

end TriLower
#print axioms TriLower.paired_sixfold_by_parity
#print axioms TriLower.padded_sixfold_density
