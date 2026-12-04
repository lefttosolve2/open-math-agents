import OMAStatements.S_mo_513908
import Mathlib

-- Spectral theorem: LinearMap.IsSymmetric.eigenvectorBasis is an orthonormal basis of
-- eigenvectors with eigenvalues hT.eigenvalues.

theorem OMA.solution : type_of% @OMA.S_mo_513908.main := by
  intro E _ _ _ n T hT hn
  refine ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, fun i => ?_⟩
  have := hT.apply_eigenvectorBasis hn i
  simpa using this
