import OMAStatements.S_mo_235103
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b hab hf hfa
  constructor
  · intro h t ht
    by_contra hneg
    have hle : f t ≤ 0 := not_lt.mp hneg
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
    have hmem : (0 : ℝ) ∈ Set.Icc (f t) (f a) := ⟨hle, hfa.le⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1 (hf.mono hsub) hmem
    exact h c (hsub hc) hc0
  · intro h t ht
    exact (h t ht).ne'
