import OMAStatements.S_arxiv_1807_05741
import Mathlib

open OMA.S_arxiv_1807_05741 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05741.main := by
  refine ⟨fun n β => ?_, fun n k3 k4 => ?_⟩
  · simp only [expect₁, mass₁, vals₁, Fin.sum_univ_four]
    simp
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  · simp only [expect₂, mass₂, vals₂, Fin.sum_univ_five, cumulant₃, cumulant₄]
    simp
    refine ⟨by ring, by ring, by ring, by ring, by ring, ?_⟩
    intro h
    have h1 := h 1
    have h3 := h 3
    simp at h1 h3
    norm_num
    nlinarith
