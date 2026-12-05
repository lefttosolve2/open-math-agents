import OMAStatements.S_mo_472989
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB
  intro A
  refine ⟨hB.eigenvalues, fun i => Sum.elim 0 (⇑(hB.eigenvectorBasis i)), ?_, ?_⟩
  · intro i
    have h := hB.mulVec_eigenvectorBasis i
    show Matrix.fromBlocks a 0 c B *ᵥ _ = _
    rw [Matrix.fromBlocks_mulVec]
    ext x
    rcases x with x | x
    · simp
    · simp [h]
  · intro i j
    rw [sumElim_dotProduct_sumElim]
    have h := hB.eigenvectorBasis.inner_eq_ite i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    simpa using h
