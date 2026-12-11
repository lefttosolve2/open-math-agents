import MarkedBoardEnlargement
import DoubleSixfoldSeed
import EvenDoubleSixfoldSeed

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.TwoTile

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

private def rest45 : List Tile :=
  ([1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] : List (Fin 45)).map DoubleSeed.table45

theorem marked_board_45 : MarkedBoard 45 2 := by
  let L := rows 6768 1872 3888 rest45
  have mem : ∀ i : Fin 45, DoubleSeed.table45 i ∈ L := by decide +kernel
  refine ⟨6768,1872,3888,rest45,rfl,?_,?_⟩
  · refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
    intro x y hx hy hs
    obtain ⟨i,pt⟩ := DoubleSeed.certificate45.cover x y hx hy hs
    exact ⟨_,mem i,pt⟩
  · refine ⟨DoubleSeed.sites,by decide +kernel,?_⟩
    intro j
    refine ⟨fun i => DoubleSeed.table45 (DoubleSeed.witnesses j i),?_,?_,?_⟩
    · revert j; decide +kernel
    · revert j; decide +kernel
    · revert j; decide +kernel

private def rest46 : List Tile :=
  ([1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] : List (Fin 46)).map EvenDoubleSeed.table46

theorem marked_board_46 : MarkedBoard 46 2 := by
  let L := rows 4512 1248 2592 rest46
  have mem : ∀ i : Fin 46, EvenDoubleSeed.table46 i ∈ L := by decide +kernel
  refine ⟨4512,1248,2592,rest46,rfl,?_,?_⟩
  · refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
    intro x y hx hy hs
    obtain ⟨i,pt⟩ := EvenDoubleSeed.certificate46.cover x y hx hy hs
    exact ⟨_,mem i,pt⟩
  · refine ⟨EvenDoubleSeed.sites,by decide +kernel,?_⟩
    intro j
    refine ⟨fun i => EvenDoubleSeed.table46 (EvenDoubleSeed.witnesses j i),?_,?_,?_⟩
    · revert j; decide +kernel
    · revert j; decide +kernel
    · revert j; decide +kernel

theorem marked_board_two_of_ge_45 {n : ℕ} (hn : 45≤n) : MarkedBoard n 2 := by
  by_cases odd : n%2=1
  · exact (show 45+2*((n-45)/2)=n by omega) ▸ marked_board_45.add_even ((n-45)/2)
  · exact (show 46+2*((n-46)/2)=n by omega) ▸ marked_board_46.add_even ((n-46)/2)

/-- Every order from 45 onward supports one perfect dissection with two distinct sixfold vertices. -/
theorem two_sixfold_vertices_of_ge_45 {n : ℕ} (hn : 45≤n) : HasManySixfoldVertices n 2 := by
  obtain ⟨B⟩ := (marked_board_two_of_ge_45 hn).toMarkedTable
  exact B.geometric

end TriLower.TwoTile
