import OMAStatements.S_mse_3050908
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3050908.main := by
  intro R _ I J
  constructor
  · rintro ⟨K, hK⟩
    by_contra h
    push_neg at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨a, haI, haJ⟩ := SetLike.not_le_iff_exists.mp h1
    obtain ⟨b, hbJ, hbI⟩ := SetLike.not_le_iff_exists.mp h2
    have ha : a ∈ K := by
      have : a ∈ (K : Set R) := by
        rw [hK]
        exact Or.inl haI
      exact this
    have hb : b ∈ K := by
      have : b ∈ (K : Set R) := by
        rw [hK]
        exact Or.inr hbJ
      exact this
    have hab : a + b ∈ (K : Set R) := K.add_mem ha hb
    rw [hK] at hab
    rcases hab with h | h
    · exact hbI (by simpa using I.sub_mem h haI)
    · exact haJ (by simpa using J.sub_mem h hbJ)
  · rintro (h | h)
    · exact ⟨J, by rw [Set.union_eq_right.mpr (SetLike.coe_subset_coe.mpr h)]⟩
    · exact ⟨I, by rw [Set.union_eq_left.mpr (SetLike.coe_subset_coe.mpr h)]⟩
