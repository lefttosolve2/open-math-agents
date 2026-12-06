import OMAStatements.S_mo_60164

theorem OMA.solution : type_of% @OMA.S_mo_60164.main := by
  intro f hf hmaps
  let g : ℝ → ℝ := fun x => f x - x
  have hg : ContinuousOn g (Set.Icc 0 1) := hf.sub continuousOn_id
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hg0 : 0 ≤ g 0 := by
    have := (hmaps h0_mem).1
    dsimp [g]
    linarith
  have hg1 : g 1 ≤ 0 := by
    have := (hmaps h1_mem).2
    dsimp [g]
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨hg1, hg0⟩
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hg hmem
  exact ⟨x, hx, sub_eq_zero.mp hgx⟩
