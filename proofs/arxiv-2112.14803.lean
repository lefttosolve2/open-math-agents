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
      simp at h0
      exact h0
    · rintro rfl
      refine ⟨1, 0, ?_⟩
      funext i
      fin_cases i <;> simp
  · rintro ⟨a, b, h⟩
    have h0 := congrFun h 0
    simp at h0
  · intro h
    have hm : (![0, 0, 1, 0] : Fin 4 → F) ∈ OMA.S_arxiv_2112_14803.tangentAtZero F := by
      simp [OMA.S_arxiv_2112_14803.tangentAtZero]
    rw [← h] at hm
    obtain ⟨a, b, hab⟩ := hm
    have h1 := congrFun hab 1
    have h2 := congrFun hab 2
    simp at h1 h2
    subst h1
    simp at h2
