import MarkedTableNesting
import DoubleSixfoldSeed
import ShortSixfoldBoards

namespace TriLower

/-- Refine the side-two slot between the two marked vertices in the 45-tile board. -/
theorem MarkedTable.add_two_marks {n k : ℕ} (B : MarkedTable n k) :
    Nonempty (MarkedTable (44+n) (2+k)) := by
  obtain ⟨p,w,small,outside⟩ := DoubleSeed.slot45
  exact DoubleSeed.marked45.nest B p (by decide : 0<2) w small outside

theorem iterate_two_marks {n k : ℕ} (base : Nonempty (MarkedTable n k)) (j : ℕ) :
    Nonempty (MarkedTable (n+44*j) (k+2*j)) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    obtain ⟨prev⟩ := ih
    have step := prev.add_two_marks
    have en : 44+(n+44*j) = n+44*(j+1) := by omega
    have ek : 2+(k+2*j) = k+2*(j+1) := by omega
    exact en ▸ ek ▸ step

/-- A uniform linear lower bound, obtained by nesting a two-mark board at
each step. The odd case starts from the one-mark family at thirty tiles. -/
theorem double_sixfold_lower {n k : ℕ} (room : 22*k+15≤n) :
    HasManySixfoldVertices n k := by
  let j := k/2
  by_cases odd : k%2=1
  · have large : 30 ≤ n-44*j := by dsimp [j]; omega
    obtain ⟨B⟩ := iterate_two_marks (TwoTile.sixfold_board_of_ge_thirty large).one_marked j
    have en : n-44*j+44*j=n := by omega
    have ek : 1+2*j=k := by dsimp [j]; omega
    exact en ▸ ek ▸ B.geometric
  · have large : 15 ≤ n-44*j := by dsimp [j]; omega
    obtain ⟨B⟩ := iterate_two_marks (empty_marked_table large) j
    have en : n-44*j+44*j=n := by omega
    have ek : 0+2*j=k := by dsimp [j]; omega
    exact en ▸ ek ▸ B.geometric

theorem double_sixfold_at_every_order {n : ℕ} (hn : 15≤n) :
    HasManySixfoldVertices n ((n-15)/22) := double_sixfold_lower (by omega)

end TriLower
#print axioms TriLower.double_sixfold_at_every_order
