import SixfoldExtension
import SixfoldParityTables

/-! Even and odd base boards with six distinct tiles meeting at a common vertex.
The two designated corner tiles are outside each six-tile family. -/

open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.TwoTile

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def tail33 : List Tile :=
  ([0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] : List (Fin 33)).map NS.table33

private def incident33 (i : Fin 6) : Tile :=
  NS.table33 ((![2,4,5,16,22,24] : Fin 6 → Fin 33) i)

theorem sixfold_board_33 : SixBoard 33 := by
  refine ⟨195,60,95,tail33,by decide,?_,?_⟩
  · refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,?_⟩
    intro x y hx hy hs
    obtain ⟨i,hi⟩ := NS.certificate33.cover x y hx hy hs
    have members : ∀ i, NS.table33 i ∈ rows 195 60 95 tail33 := by decide +kernel
    exact ⟨_,members i,hi⟩
  · refine ⟨40,60,incident33,by decide +kernel,?_,by decide +kernel⟩
    change ∀ i j : Fin 6, (incident33 i).d = (incident33 j).d → i = j
    decide +kernel

private def tail34 : List Tile :=
  ([0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] : List (Fin 34)).map NS.table34

private def incident34 (i : Fin 6) : Tile :=
  NS.table34 ((![4,7,8,15,19,20] : Fin 6 → Fin 34) i)

theorem sixfold_board_34 : SixBoard 34 := by
  refine ⟨624,192,304,tail34,by decide,?_,?_⟩
  · refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,?_⟩
    intro x y hx hy hs
    obtain ⟨i,hi⟩ := NS.certificate34.cover x y hx hy hs
    have members : ∀ i, NS.table34 i ∈ rows 624 192 304 tail34 := by decide +kernel
    exact ⟨_,members i,hi⟩
  · refine ⟨128,144,incident34,by decide +kernel,?_,by decide +kernel⟩
    change ∀ i j : Fin 6, (incident34 i).d = (incident34 j).d → i = j
    decide +kernel

end TriLower.TwoTile
#print axioms TriLower.TwoTile.sixfold_board_33
#print axioms TriLower.TwoTile.sixfold_board_34
