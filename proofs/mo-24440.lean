import OMAStatements.S_mo_24440

/-!
# Proof of OMA.S_mo_24440.main

We invoke Mathlib's finite-dimensional spectral theorem for symmetric (self-adjoint) linear maps
(`LinearMap.IsSymmetric.eigenvectorBasis` and `eigenvalues`), converting the real scalar action to
complex scalar multiplication via `Complex.real_smul`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_24440.main := by
  intro E _ _ _ n T hT hn
  refine ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, fun i => ?_⟩
  simp [Complex.real_smul, hT.apply_eigenvectorBasis hn i]
