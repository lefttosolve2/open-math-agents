import OMAStatements.S_mo_235103
import Mathlib

open OMA.S_mo_235103 in
theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b hab hc ha
  constructor
  · intro h t ht
    by_contra hneg
    push_neg at hneg
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
    have := intermediate_value_Icc' ht.1 (hc.mono hsub) ⟨hneg, ha.le⟩
    obtain ⟨s, hs, hs0⟩ := this
    exact h s (hsub hs) hs0
  · intro h t ht
    exact (h t ht).ne'
