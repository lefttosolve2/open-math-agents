import OMAStatements.S_mse_4543799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4543799.main := by
  intro α M A X B hA hX hB
  constructor
  · intro h
    ext x
    have h1 := Set.ext_iff.1 h x
    have h2 := @hX x
    have h3 := @hB x
    simp only [Set.mem_inter_iff, Set.mem_diff] at h1 ⊢
    tauto
  · intro h
    ext x
    have h1 := Set.ext_iff.1 h x
    have h2 := @hX x
    have h3 := @hB x
    simp only [Set.mem_inter_iff, Set.mem_diff] at h1 ⊢
    tauto
