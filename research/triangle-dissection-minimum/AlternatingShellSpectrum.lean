import AlternatingShellSeed
import AsymptoticSixfoldDensity

namespace TriLower

/-- Matching the parity of the target with a one- or two-mark inner
dissection fills every order above the stated affine bound. -/
theorem alternating_shell_all_orders {n k : ℕ} (hn : 15 ≤ n) (room : 31*k+70 ≤ 2*n) :
    HasManySixfoldVertices n k := by
  by_cases zero : k=0
  · subst k
    obtain ⟨B⟩ := empty_marked_table hn
    exact B.geometric
  by_cases odd : k%2=1
  · let j := k/2
    let m := 21+31*j
    have base : 30 ≤ n-m := by dsimp [m,j]; omega
    obtain ⟨I⟩ := (TwoTile.sixfold_board_of_ge_thirty base).one_marked
    have O := Shell31.alternating_shell_from_22 j
    have count : 22+31*j=m+1 := by dsimp [m]; omega
    rw [count] at O
    obtain ⟨A⟩ := O.table (by dsimp [m]; omega)
    obtain ⟨G⟩ := marked_table_glue (by omega : 2 ≤ n-m) A I
    have tiles : m+(n-m)=n := by omega
    have marks : 2*j+1=k := by dsimp [j]; omega
    exact tiles ▸ marks ▸ G.geometric
  · let j := (k-2)/2
    let m := 21+31*j
    have base : 45 ≤ n-m := by dsimp [m,j]; omega
    obtain ⟨I⟩ := (TwoTile.marked_board_two_of_ge_45 base).toMarkedTable
    have O := Shell31.alternating_shell_from_22 j
    have count : 22+31*j=m+1 := by dsimp [m]; omega
    rw [count] at O
    obtain ⟨A⟩ := O.table (by dsimp [m]; omega)
    obtain ⟨G⟩ := marked_table_glue (by omega : 2 ≤ n-m) A I
    have tiles : m+(n-m)=n := by omega
    have marks : 2*j+2=k := by dsimp [j]; omega
    exact tiles ▸ marks ▸ G.geometric

theorem alternating_shell_floor {n : ℕ} (hn : 15 ≤ n) :
    (2*n-70)/31 ≤ maxSixfold n := by
  by_cases sufficiently : 70 ≤ 2*n
  · exact le_maxSixfold (by omega) (alternating_shell_all_orders hn (by omega))
  · have zero : (2*n-70)/31=0 := by omega
    simp [zero]

end TriLower
#print axioms TriLower.alternating_shell_all_orders
#print axioms TriLower.alternating_shell_floor
