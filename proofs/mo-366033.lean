import OMAStatements.S_mo_366033
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366033.main := by
  intro n k K _ candidates
  have h := Finset.card_filter_add_card_filter_not (s := candidates) (fun s => s ∈ K.faces)
  have hc : candidates.card = n.choose (k + 1) := by
    simp [candidates, Finset.card_powersetCard]
  omega
