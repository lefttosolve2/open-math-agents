import Mathlib

namespace OMA.S_oeis_a013640

/-- The published face vector of the specific 20-dimensional simplicial
polytope in A013640. List index i represents face dimension i - 1. -/
def faceVector : List ℕ :=
  [1, 4203045807626, 84060916163336, 798578704207074, 4791472253296106, 20363758019368323, 65164051780016980, 162910744316489788, 325834059588060117, 529707205213463823, 709935971390166248, 805494832051588614, 821976324224631043, 821976324224611712, 822000129478641948, 747383755288236256, 546761228419958342, 293715859557026466, 106920718330384544, 23458617733909980, 2345861773390998]

/-- The unimodality claim for this face vector. -/
theorem main :
    ∃ peak : Fin 21,
      (∀ i j : Fin 21, i ≤ j → j ≤ peak → faceVector[i.val]! ≤ faceVector[j.val]!) ∧
      (∀ i j : Fin 21, peak ≤ i → i ≤ j → faceVector[j.val]! ≤ faceVector[i.val]!) := by
  sorry

end OMA.S_oeis_a013640
