import OMAStatements.S_mo_412327
import Mathlib

/-!
The orthogonal projections onto the eigenspaces of a symmetric operator on a finite-dimensional
inner product space sum to the identity (the eigenspaces are orthogonal and span the space).
Applying this to `S v` gives the first identity; the second follows by linearity of the trace.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412327.main := by
  intro n X S hX _ htr
  have htop : (⨆ μ : Module.End.Eigenvalues X, Module.End.eigenspace X (μ : ℂ)) = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp hX.orthogonalComplement_iSup_eigenspaces_eq_bot'
  have h1 : (∑ μ : Module.End.Eigenvalues X,
      (Module.End.eigenspace X (μ : ℂ)).starProjection.toLinearMap ∘ₗ S) = S := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    exact hX.orthogonalFamily_eigenspaces'.sum_projection_of_mem_iSup (S v)
      (by rw [htop]; exact Submodule.mem_top)
  refine ⟨h1, ?_⟩
  rw [← map_sum, h1, htr]
