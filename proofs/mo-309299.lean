import OMAStatements.S_mo_309299
import Mathlib

open scoped ENNReal

theorem OMA.walkCost_append {V : Type*} (w : V → V → ℝ≥0∞) (z y : V) (q : List V) :
    ∀ (x : V) (p : List V), OMA.S_mo_309299.walkCost w x y (p ++ z :: q) =
      OMA.S_mo_309299.walkCost w x z p + OMA.S_mo_309299.walkCost w z y q := by
  intro x p
  induction p generalizing x with
  | nil => simp [OMA.S_mo_309299.walkCost]
  | cons a p ih =>
    simp only [List.cons_append, OMA.S_mo_309299.walkCost, ih, add_assoc]

theorem OMA.shortest_triangle {V : Type*} (w : V → V → ℝ≥0∞) (x z y : V) :
    OMA.S_mo_309299.shortest w x y ≤
      OMA.S_mo_309299.shortest w x z + OMA.S_mo_309299.shortest w z y := by
  unfold OMA.S_mo_309299.shortest
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => ?_
  rw [← OMA.walkCost_append]
  exact iInf_le _ _

theorem OMA.solution : type_of% @OMA.S_mo_309299.main := by
  intro V _ w S _ _ hconn x y
  constructor
  · obtain ⟨p, hp⟩ := hconn x y
    exact lt_of_le_of_lt (iInf_le _ p) hp
  · apply le_antisymm
    · exact iInf_le (fun p => OMA.S_mo_309299.walkCost (OMA.S_mo_309299.terminalWeights w S) x y p) []
    · refine le_iInf fun p => ?_
      induction p generalizing x with
      | nil => exact le_refl _
      | cons z rest ih =>
        show OMA.S_mo_309299.shortest w x y ≤
          OMA.S_mo_309299.shortest w x z +
            OMA.S_mo_309299.walkCost (OMA.S_mo_309299.terminalWeights w S) z y rest
        exact le_trans (OMA.shortest_triangle w x z y) (add_le_add (le_refl _) (ih z))
