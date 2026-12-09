import OMAStatements.S_mo_486335
import Mathlib

-- Problem: mo-486335
-- Upstream: https://mathoverflow.net/questions/486335
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux486335
open OMA.S_mo_486335

def M : IntensionalPropModel where
  Prp := Fin 3
  Holds x := x ≠ 0
  top := 1
  bot := 0
  or p q := if p ≠ 0 ∨ q ≠ 0 then 1 else 0
  not p := if p ≠ 0 then 0 else 1
  holds_top := by decide
  not_holds_bot := by decide
  holds_or p q := by split_ifs with h <;> simp_all
  holds_not p := by split_ifs with h <;> simp_all

end OMA.Aux486335

theorem OMA.solution : type_of% @OMA.S_mo_486335.main := by
  refine ⟨fun _ _ P => Classical.em P, fun _ _ P => Classical.em P,
    fun n X h => ⟨fun i => Classical.choice (h i)⟩, ?_⟩
  refine ⟨OMA.Aux486335.M, (2 : Fin 3), (show (2 : Fin 3) ≠ 0 by decide), ?_, ?_⟩
  · show ((1 : Fin 3), (2 : Fin 3)) ≠ ((2 : Fin 3), (1 : Fin 3))
    decide
  refine ⟨fun p => @dite _ (p.1 = ((1 : Fin 3), (2 : Fin 3))) (Classical.dec _)
    (fun hp => ⟨false, ?_⟩) (fun hp => ⟨true, ?_⟩), ?_, ?_⟩
  · show OMA.Aux486335.M.Holds p.1.1
    rw [hp]; exact (show (1 : Fin 3) ≠ 0 by decide)
  · have h2 : p.1 = ((2 : Fin 3), (1 : Fin 3)) := p.2.resolve_left hp
    show OMA.Aux486335.M.Holds p.1.2
    rw [h2]; exact (show (1 : Fin 3) ≠ 0 by decide)
  · exact congrArg Subtype.val (dif_pos rfl)
  · exact congrArg Subtype.val
      (dif_neg (show ((2 : Fin 3), (1 : Fin 3)) ≠ ((1 : Fin 3), (2 : Fin 3)) by decide))
