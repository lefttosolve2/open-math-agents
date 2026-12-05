import OMAStatements.S_mo_88475

theorem OMA.solution : type_of% @OMA.S_mo_88475.main := by
  intro x hx h0 T hT
  have hf : Continuous fun t => ‖x t‖ := continuous_norm.comp hx
  obtain ⟨t0, ht0, hmax⟩ := (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) T)).exists_isMaxOn
    (Set.nonempty_Icc.2 hT) hf.continuousOn
  refine ⟨‖x t0‖, ⟨t0, ht0, rfl⟩, fun r => ⟨fun h => h t0 ht0, fun h t ht => le_trans (hmax ht) h⟩,
    fun R hR => ⟨fun hRM => ?_, ?_⟩⟩
  · have hS : IsCompact {t ∈ Set.Icc (0:ℝ) T | R ≤ ‖x t‖} :=
      isCompact_Icc.inter_right (isClosed_le continuous_const hf)
    obtain ⟨τ, ⟨hτI, hτR⟩, hmin⟩ := hS.exists_isMinOn ⟨t0, ht0, hRM⟩ continuous_id.continuousOn
    have hτ0 : 0 ≤ τ := hτI.1
    have hmem : R ∈ Set.Icc ‖x 0‖ ‖x τ‖ := ⟨by rw [h0, norm_zero]; exact hR.le, hτR⟩
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc hτ0 hf.continuousOn hmem
    have hτt : τ ≤ t := hmin ⟨⟨ht.1, le_trans ht.2 hτI.2⟩, hteq.ge⟩
    have : t = τ := le_antisymm ht.2 hτt
    subst this
    refine ⟨t, hτI, hteq, fun s hs hst => ?_⟩
    by_contra hc
    push_neg at hc
    have := hmin ⟨⟨hs, le_trans hst.le hτI.2⟩, hc⟩
    simp at this
    linarith
  · rintro ⟨τ, hτ, hτR, -⟩
    rw [← hτR]; exact hmax hτ
