import OMAStatements.S_arxiv_1802_08329
import Mathlib

/-!
Both sides take the same branch of the definition. In the degenerate branch both are the unit
ideal; otherwise the image of a span is the span of the image, and the minors of the reduced
matrix are the reductions of the minors since the determinant commutes with ring maps.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08329.main := by
  intro R _ I m n i A
  unfold OMA.S_arxiv_1802_08329.fitting
  by_cases h : m ≤ i ∨ n < m
  · rw [if_pos h, if_pos h, Ideal.map_top]
  · rw [if_neg h, if_neg h, Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨rows, cols, rfl⟩
      exact ⟨_, ⟨rows, cols, rfl⟩, RingHom.map_det _ _⟩
    · rintro ⟨y, ⟨rows, cols, rfl⟩, rfl⟩
      exact ⟨rows, cols, (RingHom.map_det (Ideal.Quotient.mk I) (A.submatrix rows cols)).symm⟩
