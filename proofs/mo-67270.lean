import OMAStatements.S_mo_67270

namespace OMA.P_mo_67270

open Matrix

private abbrev Index := Fin 4 × Fin 2

/-- Shift the first coordinate by one or two according to the second coordinate.
The shifts give a permutation and land in different blocks of each block row. -/
private def A : Matrix Index Index ℚ :=
  fun i j => if j.1 = i.1 + (if i.2 = 0 then 1 else 2) ∧ j.2 = i.2 then 1 else 0

private theorem diagonal_zero :
    ∀ (i : Fin 4) (r s : Fin 2), A (i, r) (i, s) = 0 := by
  decide +kernel

private theorem block_entries_zero : ∀ (i j : Fin 4),
    A (i, 0) (j, 0) * A (i, 1) (j, 1) -
      A (i, 0) (j, 1) * A (i, 1) (j, 0) = 0 := by
  decide +kernel

private theorem block_det_zero (i j : Fin 4) :
    Matrix.det (fun r s : Fin 2 => A (i, r) (j, s)) = 0 :=
  (Matrix.det_fin_two (fun r s : Fin 2 => A (i, r) (j, s))).trans (block_entries_zero i j)

private theorem inverse_entry :
    ∀ (i j : Fin 4) (r s : Fin 2),
      (A * A.transpose) (i, r) (j, s) = (1 : Matrix Index Index ℚ) (i, r) (j, s) := by
  decide +kernel

end OMA.P_mo_67270

open OMA.P_mo_67270 in
theorem OMA.solution : type_of% @OMA.S_mo_67270.main := by
  refine ⟨A, A.transpose, diagonal_zero, block_det_zero, ?_⟩
  funext i j
  exact inverse_entry i.1 j.1 i.2 j.2
