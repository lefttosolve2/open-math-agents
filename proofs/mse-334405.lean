import OMAStatements.S_mse_334405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_334405.main := by
  intro G _ H K h
  by_contra hne
  push_neg at hne
  obtain ⟨x, -, hxH⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hne.1)
  obtain ⟨y, -, hyK⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hne.2)
  have hx : x ∈ (H : Set G) ∪ (K : Set G) := by
    rw [h]
    trivial
  have hy : y ∈ (H : Set G) ∪ (K : Set G) := by
    rw [h]
    trivial
  have hxK : x ∈ K := by
    rcases hx with h1 | h1
    · exact absurd h1 hxH
    · exact h1
  have hyH : y ∈ H := by
    rcases hy with h1 | h1
    · exact h1
    · exact absurd h1 hyK
  have hxy : x * y ∈ (H : Set G) ∪ (K : Set G) := by
    rw [h]
    trivial
  rcases hxy with h1 | h1
  · exact hxH (by simpa using H.mul_mem h1 (H.inv_mem hyH))
  · exact hyK (by simpa using K.mul_mem (K.inv_mem hxK) h1)
