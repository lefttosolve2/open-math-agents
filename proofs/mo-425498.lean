import OMAStatements.S_mo_425498

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  refine ⟨?_, ?_⟩
  · intro a b x y hx0 hx1 hy0 hy1
    let φ : ℝ → ℝ := fun t => a * t + b * t
    let ψ : ℝ → ℝ := fun t => a * t + b * (1 - t)
    have hcont1 : ContinuousOn φ (Set.Icc 0 1) := by fun_prop
    have hcont2 : ContinuousOn ψ (Set.Icc 0 1) := by fun_prop
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · have hmem : a * x + b * y ∈ Set.Icc (φ 0) (φ 1) := ⟨by dsimp [φ]; nlinarith, by dsimp [φ]; nlinarith⟩
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hcont1 hmem
      exact ⟨t, t, ht.1, ht.2, ht.1, ht.2, Or.inl rfl, hft⟩
    · have hmem : a * x + b * y ∈ Set.Icc (ψ 0) (ψ 1) := ⟨by dsimp [ψ]; nlinarith, by dsimp [ψ]; nlinarith⟩
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hcont2 hmem
      exact ⟨t, 1 - t, ht.1, ht.2, by linarith [ht.2], by linarith [ht.1], Or.inr (by ring), hft⟩
    · have hmem : a * x + b * y ∈ Set.Icc (ψ 1) (ψ 0) := ⟨by dsimp [ψ]; nlinarith, by dsimp [ψ]; nlinarith⟩
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hcont2 hmem
      exact ⟨t, 1 - t, ht.1, ht.2, by linarith [ht.2], by linarith [ht.1], Or.inr (by ring), hft⟩
    · have hmem : a * x + b * y ∈ Set.Icc (φ 1) (φ 0) := ⟨by dsimp [φ]; nlinarith, by dsimp [φ]; nlinarith⟩
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hcont1 hmem
      exact ⟨t, t, ht.1, ht.2, ht.1, ht.2, Or.inl rfl, hft⟩
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
