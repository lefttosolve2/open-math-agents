import PairedSixfoldDensity
import SeamShellCorners
import MarkedCornerEnlargement

namespace TriLower

/-- The last paired shell supplies the corner tiles required for every
subsequent enlargement by two, while keeping the marked interior vertices. -/
theorem paired_shell_padding {m s : ℕ} (B : Shell17.Primed m s) (j h : ℕ) :
    HasManySixfoldVertices (m+32*(j+1)+2*h) (s+2*(j+1)) := by
  let P := B.iteratePairs j
  let Q := Shell32.step32 P
  obtain ⟨i,l,t,u,rt,ap,tp,up,third⟩ := Shell32.step32_corners P
  have gap (a) : (Q.tiles a).d.natAbs+t < Q.scale := by
    have small := Q.narrow a
    change 3*t=Q.scale at third
    omega
  have board := Q.toMarkedTable.corner_board rt ap tp up gap
  obtain ⟨T⟩ := (board.add_even h).toMarkedTable
  have size : (32+(m+32*j))+2*h = m+32*(j+1)+2*h := by omega
  have marks : (s+2*j)+2=s+2*(j+1) := by omega
  exact size ▸ marks ▸ T.geometric

/-- Two consecutive primed orders let the same number of points be retained
at every larger order, for every positive number of paired shells. -/
theorem paired_shell_all_orders {m s n : ℕ} (A : Shell17.Primed m s)
    (B : Shell17.Primed (m+1) s) (j : ℕ) (large : m+32*(j+1) ≤ n) :
    HasManySixfoldVertices n (s+2*(j+1)) := by
  let h := (n-(m+32*(j+1)))/2
  by_cases even : (n-(m+32*(j+1)))%2=0
  · have eq : m+32*(j+1)+2*h=n := by dsimp [h]; omega
    exact eq ▸ paired_shell_padding A j h
  · have eq : (m+1)+32*(j+1)+2*h=n := by dsimp [h]; omega
    exact eq ▸ paired_shell_padding B j h

end TriLower
#print axioms TriLower.paired_shell_padding
#print axioms TriLower.paired_shell_all_orders
