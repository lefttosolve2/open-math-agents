import OMAStatements.S_mo_212540

-- Problem: mo-212540
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hz hp
  have hbdd : BddBelow {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} :=
    ⟨0, fun t ht => ht.1.le⟩
  have hsmall : ∀ ε > 0, ∃ t ∈ {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)},
      t < ε := by
    intro ε hε
    obtain ⟨t, ht0, htε, hwt⟩ := hz ε hε
    obtain ⟨s, hs, hws⟩ := hp t ht0
    refine ⟨t, ⟨ht0, ?_⟩, htε⟩
    rw [hwt, abs_zero, mul_zero]
    have hb : BddAbove (w '' Set.Icc (0 : ℝ) t) := (isCompact_Icc.image hw).bddAbove
    exact lt_of_lt_of_le hws (le_csSup hb ⟨s, hs, rfl⟩)
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨t, ht, htε⟩ := hsmall ε hε
    have := csInf_le hbdd ht
    linarith
  · obtain ⟨t, ht, -⟩ := hsmall 1 one_pos
    exact le_csInf ⟨t, ht⟩ (fun t ht => ht.1.le)
