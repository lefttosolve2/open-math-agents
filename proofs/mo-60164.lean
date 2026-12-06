import OMAStatements.S_mo_60164

theorem OMA.solution : type_of% @OMA.S_mo_60164.main := by
  intro f hf hmap
  let g : ℝ → ℝ := fun x => x - f x
  have hg : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    dsimp [g]
    exact continuous_id.continuousOn.sub hf
  have h0 : g 0 ≤ 0 := by
    have hf0 : 0 ≤ f 0 := by
      have := hmap (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      exact (Set.mem_Icc.mp this).1
    dsimp [g]
    linarith
  have h1 : 0 ≤ g 1 := by
    have hf1 : f 1 ≤ 1 := by
      have := hmap (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      exact (Set.mem_Icc.mp this).2
    dsimp [g]
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := Set.mem_Icc.mpr ⟨h0, h1⟩
  obtain ⟨x, hx, hx0⟩ :=
    intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hg hmem
  refine ⟨x, hx, ?_⟩
  dsimp [g] at hx0
  linarith
