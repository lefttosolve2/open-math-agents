import OMAStatements.S_mo_237401
open OMA.S_mo_237401
namespace OMAAux_S_mo_237401

theorem main_aux :
    (Finset.univ.powerset.filter (fun E => valid E ∧ E.Nonempty)).card = 6 ∧
    ∀ E : Finset (Fin 2 × Fin 2), valid E → E ≠ Finset.univ  := by
  refine ⟨by decide, fun E hE h => ?_⟩
  subst h
  revert hE
  decide
end OMAAux_S_mo_237401

theorem OMA.solution : type_of% @OMA.S_mo_237401.main := by exact @OMAAux_S_mo_237401.main_aux
