import OMAStatements.S_arxiv_2209_06757

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06757.main := by
  intro n A₀ Aτ τ _ root ⟨v, hv0, hv⟩
  have hw0 : WithLp.toLp 2 v ≠ 0 := by
    intro h
    apply hv0
    exact congrArg WithLp.ofLp h
  have hw_pos : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr hw0
  have h_le := Matrix.l2_opNorm_mulVec (OMA.S_arxiv_2209_06757.characteristicMatrix A₀ Aτ τ root)
    (WithLp.toLp 2 v)
  change ‖(EuclideanSpace.equiv (Fin n) ℂ).symm
      ((OMA.S_arxiv_2209_06757.characteristicMatrix A₀ Aτ τ root).mulVec v)‖ ≤ _ at h_le
  rw [hv] at h_le
  have h_eq : (EuclideanSpace.equiv (Fin n) ℂ).symm (root • v) = root • WithLp.toLp 2 v := rfl
  rw [h_eq, norm_smul] at h_le
  exact le_of_mul_le_mul_right h_le hw_pos
