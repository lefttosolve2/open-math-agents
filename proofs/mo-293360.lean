import OMAStatements.S_mo_293360

theorem OMA.solution : type_of% @OMA.S_mo_293360.main := by
  intro E F _ _ _ _ _ _ f h x _ _ B K
  obtain ⟨μ, hμ⟩ := K.starProjection_apply_mem (-gradient f x)
  refine ⟨μ, hμ, fun ν => ?_⟩
  have h2 : (⨅ w : K, ‖-gradient f x - w‖) ≤ ‖-gradient f x - ((⟨B ν, ν, rfl⟩ : K) : E)‖ :=
    ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ _
  rw [← K.starProjection_minimal, ← hμ, ← norm_neg, ← norm_neg (_ - _)] at h2
  gcongr
  simpa [add_comm] using h2
