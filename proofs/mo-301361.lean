import OMAStatements.S_mo_301361
open OMA.S_mo_301361
namespace OMAAux_S_mo_301361

theorem main_aux : Matrix.det (boundary.transpose * boundary) = 3 ∧
    ((Finset.univ : Finset (Fin 3)).powerset.filter (fun s => s.card = 2)).card = 3  := by
  refine ⟨?_, by decide⟩
  rw [Matrix.det_fin_one]
  simp [Matrix.mul_apply, Fin.sum_univ_three, OMA.S_mo_301361.boundary]
end OMAAux_S_mo_301361

theorem OMA.solution : type_of% @OMA.S_mo_301361.main := by exact @OMAAux_S_mo_301361.main_aux
