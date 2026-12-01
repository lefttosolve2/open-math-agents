import OMAStatements.S_arxiv_2112_14803
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_14803.main := by
  intro F _ _ _ k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x ⟨a, b, rfl⟩
    simp
  · intro t
    constructor
    · rintro ⟨a, b, h⟩
      have h0 := congrFun h 0
      simpa using h0
    · rintro rfl
      refine ⟨1, 0, ?_⟩
      simp
  · rintro ⟨a, b, h⟩
    have h0 := congrFun h 0
    simp at h0
  · intro h
    have hmem : (![0, 1, k * 1, 0] : Fin 4 → F) ∈ OMA.S_arxiv_2112_14803.line k :=
      ⟨0, 1, rfl⟩
    rw [h] at hmem
    obtain ⟨_, h1⟩ := hmem
    simp at h1
