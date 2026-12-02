import OMAStatements.S_mo_513908
import Mathlib

-- Credit: @Oceanswave

/-!
Finite-dimensional real spectral theorem: a symmetric linear operator
`T : E →ₗ[ℝ] E` on an `n`-dimensional real inner product space `E` admits an
orthonormal basis of eigenvectors `hT.eigenvectorBasis hn : OrthonormalBasis (Fin n) ℝ E`
with real eigenvalues `hT.eigenvalues hn : Fin n → ℝ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_513908.main := by
  intro _ _ _ _ _ _ hT hn
  exact ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, hT.apply_eigenvectorBasis hn⟩
