import OMAStatements.S_oeis_a216196

open OMA.S_oeis_a216196

namespace OMA

def counterRows : Fin 9 → Fin 9 := ![0, 6, 3, 4, 7, 1, 2, 5, 8]

def counterCols : Fin 9 → Fin 9 := ![0, 1, 2, 5, 4, 3, 6, 7, 8]

def counterGrid : Grid := fun r c => counterRows r + counterCols c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem counterSudoku : IsSudoku counterGrid := by
  unfold IsSudoku Function.Injective
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem counterFree : XooxFree counterGrid := by
  unfold XooxFree
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem counterCount : diagonalCount counterGrid = 33 := by
  decide

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a216196.main) := by
  intro h
  have hm : 33 ∈ {n : ℕ | ∃ g : Grid, IsSudoku g ∧ XooxFree g ∧ diagonalCount g = n} :=
    ⟨OMA.counterGrid, OMA.counterSudoku, OMA.counterFree, OMA.counterCount⟩
  have hb : (33 : ℕ) ≤ 27 := h.2 hm
  omega
