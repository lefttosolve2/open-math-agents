import SixfoldExtension
import ShortSixfoldTables
import OneMarkedDissection

/-! Even and odd base boards with six distinct tiles meeting at a common vertex.
The two designated corner tiles are outside each six-tile family. -/

open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.TwoTile

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def tail30 : List Tile :=
  ([1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] : List (Fin 30)).map ShortCross.table30

private def incident30 (i : Fin 6) : Tile :=
  ShortCross.table30 ((![5,6,10,14,24,25] : Fin 6 → Fin 30) i)

theorem sixfold_board_30 : SixBoard 30 := by
  refine ⟨432,96,204,tail30,by decide,?_,?_⟩
  · refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,?_⟩
    intro x y hx hy hs
    obtain ⟨i,hi⟩ := ShortCross.certificate30.cover x y hx hy hs
    have members : ∀ i, ShortCross.table30 i ∈ rows 432 96 204 tail30 := by decide +kernel
    exact ⟨_,members i,hi⟩
  · refine ⟨84,108,incident30,by decide +kernel,?_,by decide +kernel⟩
    change ∀ i j : Fin 6, (incident30 i).d = (incident30 j).d → i = j
    decide +kernel

private def tail31 : List Tile :=
  ([1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List (Fin 31)).map ShortCross.table31

private def incident31 (i : Fin 6) : Tile :=
  ShortCross.table31 ((![4,9,10,15,16,21] : Fin 6 → Fin 31) i)

theorem sixfold_board_31 : SixBoard 31 := by
  refine ⟨288,84,144,tail31,by decide,?_,?_⟩
  · refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,?_⟩
    intro x y hx hy hs
    obtain ⟨i,hi⟩ := ShortCross.certificate31.cover x y hx hy hs
    have members : ∀ i, ShortCross.table31 i ∈ rows 288 84 144 tail31 := by decide +kernel
    exact ⟨_,members i,hi⟩
  · refine ⟨96,108,incident31,by decide +kernel,?_,by decide +kernel⟩
    change ∀ i j : Fin 6, (incident31 i).d = (incident31 j).d → i = j
    decide +kernel

/-- The two base cases reach every order from thirty by two-tile enlargement. -/
theorem sixfold_board_of_ge_thirty {n : ℕ} (hn : 30 ≤ n) : SixBoard n := by
  by_cases even : n % 2 = 0
  · exact (show 30+2*((n-30)/2)=n by omega) ▸ sixfold_board_30.add_even ((n-30)/2)
  · exact (show 31+2*((n-31)/2)=n by omega) ▸ sixfold_board_31.add_even ((n-31)/2)

/-- At every order from thirty, exactly six tiles can meet at a single vertex. -/
theorem sixfold_vertex_of_ge_thirty {n : ℕ} (hn : 30 ≤ n) : HasManySixfoldVertices n 1 := by
  obtain ⟨B⟩ := (sixfold_board_of_ge_thirty hn).one_marked
  exact B.geometric

end TriLower.TwoTile
#print axioms TriLower.TwoTile.sixfold_board_30
#print axioms TriLower.TwoTile.sixfold_board_31
#print axioms TriLower.TwoTile.sixfold_vertex_of_ge_thirty
