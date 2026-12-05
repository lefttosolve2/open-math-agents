import OMAStatements.S_mo_412327

theorem OMA.solution : type_of% @OMA.S_mo_412327.main := by
  intro n X S hX hS htr
  have hsum : ∀ x : EuclideanSpace ℂ (Fin n),
      (∑ μ : Module.End.Eigenvalues X,
        (Module.End.eigenspace X (μ : ℂ)).starProjection x) = x := by
    intro x
    have htop : (⨆ μ : Module.End.Eigenvalues X, Module.End.eigenspace X (μ : ℂ)) = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp hX.orthogonalComplement_iSup_eigenspaces_eq_bot'
    exact hX.orthogonalFamily_eigenspaces'.sum_projection_of_mem_iSup x
      (by rw [htop]; exact Submodule.mem_top)
  have h1 : (∑ μ : Module.End.Eigenvalues X,
      (Module.End.eigenspace X (μ : ℂ)).starProjection.toLinearMap ∘ₗ S) = S := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact hsum (S x)
  refine ⟨h1, ?_⟩
  rw [← map_sum, h1, htr]
