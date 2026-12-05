import OMAStatements.S_mo_97949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := by
  intro A u v
  let w : Fin 2 → A := fun i => if i = 0 then u 1 else v 0
  have hw : OMA.S_mo_97949.adj u w ∧ OMA.S_mo_97949.adj w v := by
    constructor
    · refine ⟨(fun i => if i = 0 then u 0 else if i = 1 then u 1 else v 0), ?_⟩
      norm_num [OMA.S_mo_97949.adj, w]
      grind
    · refine ⟨(fun i => if i = 0 then u 1 else if i = 1 then v 0 else v 1), ?_⟩
      norm_num [OMA.S_mo_97949.adj, w]
      grind
  refine ⟨w, hw, ?_⟩
  intro z hz
  funext i
  fin_cases i
  · rcases hz.1 with ⟨t, ht0, ht1, ht1', ht2⟩
    grind
  · rcases hz.2 with ⟨t, ht0, ht1, ht1', ht2⟩
    grind
