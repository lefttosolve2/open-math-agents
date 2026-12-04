import OMAStatements.S_mo_235103

-- Problem: Question on Wiener processes not hitting 0
-- Upstream: formal-conjectures statements/mo-235103.lean:0 (declaration OMA.S_mo_235103.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b _ hf ha
  constructor
  · intro hzero t ht
    by_contra h
    have hsub : Set.Icc a t ⊆ Set.Icc a b :=
      fun x hx => ⟨hx.1, hx.2.trans ht.2⟩
    have hbetween : (0 : ℝ) ∈ Set.Icc (f t) (f a) := ⟨le_of_not_gt h, ha.le⟩
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' ht.1 (hf.mono hsub) hbetween
    exact hzero x (hsub hx) hfx
  · intro hpos t ht
    exact (hpos t ht).ne'
