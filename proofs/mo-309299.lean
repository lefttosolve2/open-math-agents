import OMAStatements.S_mo_309299
import Mathlib

/-!
Walk costs add under concatenation, which gives the triangle inequality for `shortest`.
The empty terminal walk has cost `shortest w x y`, and by the triangle inequality every terminal
walk costs at least `shortest w x y` (induction on the walk). Finiteness comes from the given walk.
-/

open OMA.S_mo_309299 in
theorem OMA.solution : type_of% @OMA.S_mo_309299.main := by
  intro V _ w S _ _ hconn x y
  have hcat : ∀ (z c : V) (q p : List V) (a : V),
      walkCost w a c (p ++ z :: q) = walkCost w a z p + walkCost w z c q := by
    intro z c q p
    induction p with
    | nil => intro a; rfl
    | cons d rest ih =>
      intro a
      simp only [List.cons_append, walkCost, ih, add_assoc]
  have htri : ∀ a b c : V, shortest w a c ≤ shortest w a b + shortest w b c := by
    intro a b c
    unfold shortest
    rw [ENNReal.iInf_add]
    refine le_iInf fun p => ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun q => ?_
    rw [← hcat b c q p a]
    exact iInf_le _ _
  have hfin : ∀ a b : V, shortest w a b < ⊤ := by
    intro a b
    obtain ⟨p, hp⟩ := hconn a b
    exact lt_of_le_of_lt (iInf_le (fun q => walkCost w a b q) p) hp
  have hge : ∀ (p : List S) (a : S),
      shortest w (a : V) (y : V) ≤ walkCost (terminalWeights w S) a y p := by
    intro p
    induction p with
    | nil => intro a; exact le_rfl
    | cons z rest ih =>
      intro a
      exact (htri a z y).trans (add_le_add le_rfl (ih z))
  refine ⟨hfin x y, le_antisymm ?_ ?_⟩
  · exact iInf_le (fun p => walkCost (terminalWeights w S) x y p) []
  · exact le_iInf fun p => hge p x
