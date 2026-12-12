import OMAStatements.S_mse_71872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_71872.main := by
  intro K V _ _ _ U W
  constructor
  · rintro ⟨S, hS⟩
    by_contra h
    push_neg at h
    obtain ⟨u, huU, huW⟩ := SetLike.not_le_iff_exists.mp h.1
    obtain ⟨w, hwW, hwU⟩ := SetLike.not_le_iff_exists.mp h.2
    have hu : u ∈ S := by
      rw [← SetLike.mem_coe, hS]
      exact Or.inl huU
    have hw : w ∈ S := by
      rw [← SetLike.mem_coe, hS]
      exact Or.inr hwW
    have huw : u + w ∈ (S : Set V) := S.add_mem hu hw
    rw [hS] at huw
    rcases huw with h1 | h1
    · exact hwU (by simpa using U.sub_mem h1 huU)
    · exact huW (by simpa using W.sub_mem h1 hwW)
  · rintro (h | h)
    · exact ⟨W, (Set.union_eq_self_of_subset_left (SetLike.coe_subset_coe.mpr h)).symm⟩
    · exact ⟨U, (Set.union_eq_self_of_subset_right (SetLike.coe_subset_coe.mpr h)).symm⟩
