import OMAStatements.S_oeis_a216196

open OMA.S_oeis_a216196

private def witness : Grid :=
  fun r c => (![6, 0, 3, 4, 7, 1, 5, 8, 2] : Fin 9 → Fin 9) r +
    (![6, 2, 1, 4, 0, 5, 8, 7, 3] : Fin 9 → Fin 9) c


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sudokuWitness : IsSudoku witness := by
  unfold IsSudoku
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem xooxWitness : XooxFree witness := by
  unfold XooxFree
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem countWitness : diagonalCount witness = 28 := by
  unfold diagonalCount
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a216196.main) := by
  intro h
  have hm : 28 ∈ {k : ℕ | ∃ g : Grid, IsSudoku g ∧ XooxFree g ∧ diagonalCount g = k} :=
    ⟨witness, sudokuWitness, xooxWitness, countWitness⟩
  have hh : 28 ≤ 27 := h.2 hm
  omega
