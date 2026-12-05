import OMAStatements.S_mo_199861
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199861.main := by
  intro q states
  by_contra h
  push Not at h
  have hinj : Function.Injective states := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij' | hji'
    · exact h i j hij' hij
    · exact h j i hji' hij.symm
  have hc : Fintype.card (Fin (q + 1)) ≤ Fintype.card (Fin q) :=
    Fintype.card_le_of_injective states hinj
  simp at hc