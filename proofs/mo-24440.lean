import OMAStatements.S_mo_24440

/-!
Finite-dimensional spectral theorem over ℂ: the orthonormal eigenbasis of a symmetric operator
and its real eigenvalues are Mathlib's `LinearMap.IsSymmetric.eigenvectorBasis` and
`LinearMap.IsSymmetric.eigenvalues`. Joint work of MELBKIMT and Claude.
-/

theorem OMA.solution : type_of% @OMA.S_mo_24440.main := by
  intro E _ _ _ n T hT hn
  exact ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, hT.apply_eigenvectorBasis hn⟩
