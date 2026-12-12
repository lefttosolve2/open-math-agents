import OMAStatements.S_mo_295285
import Mathlib

namespace OMA.P295285

open OMA.S_mo_295285

lemma row0 : ∀ k : Fin 5, factCount (rep 0) (k.val + 1) = table 0 k := by
  decide +kernel

lemma row1 : ∀ k : Fin 5, factCount (rep 1) (k.val + 1) = table 1 k := by
  decide +kernel

lemma row2 : ∀ k : Fin 5, factCount (rep 2) (k.val + 1) = table 2 k := by
  decide +kernel

lemma row3 : ∀ k : Fin 5, factCount (rep 3) (k.val + 1) = table 3 k := by
  decide +kernel

lemma row4 : ∀ k : Fin 5, factCount (rep 4) (k.val + 1) = table 4 k := by
  decide +kernel

lemma row5 : ∀ k : Fin 5, factCount (rep 5) (k.val + 1) = table 5 k := by
  decide +kernel

lemma row6 : ∀ k : Fin 5, factCount (rep 6) (k.val + 1) = table 6 k := by
  decide +kernel

end OMA.P295285

theorem OMA.solution : type_of% @OMA.S_mo_295285.main := by
  intro r k
  fin_cases r
  · exact OMA.P295285.row0 k
  · exact OMA.P295285.row1 k
  · exact OMA.P295285.row2 k
  · exact OMA.P295285.row3 k
  · exact OMA.P295285.row4 k
  · exact OMA.P295285.row5 k
  · exact OMA.P295285.row6 k
