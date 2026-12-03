import OMAStatements.S_mo_304145

open OMA.S_mo_304145 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_304145.main := by
  intro s hs0 hs1
  have hfrac : ∀ c x : ℝ, fracConst c s x = 0 := by
    intro c x
    unfold fracConst
    have h0 : ∀ y : ℝ, (2 * c - c - c) / |y| ^ (1 + 2 * s) = 0 := fun y => by
      rw [show 2 * c - c - c = 0 by ring, zero_div]
    simp only [h0, integral_zero]
  have hnot : ∀ c : ℝ, c ≠ 0 → ¬ MemLp (fun _ : ℝ => c) 2 volume := by
    intro c hc h
    have hfin := h.eLpNorm_lt_top
    have hne : (volume : Measure ℝ) ≠ 0 := by intro hv; have := congrArg (fun m : Measure ℝ => m (Set.Ioo (0:ℝ) 1)) hv; simp at this
    rw [eLpNorm_const c (by norm_num) hne] at hfin
    have hpos : (0 : ENNReal) < ‖c‖ₑ := by simpa using hc
    simp [Real.volume_univ, hpos.ne'] at hfin
  refine ⟨hnot 1 one_ne_zero, hnot 2 two_ne_zero, ?_, ?_, ?_⟩
  · simp only [hfrac, zero_mul]
    exact integrable_zero _ _ _
  · simp only [hfrac, zero_mul]
    exact integrable_zero _ _ _
  · simp only [hfrac, zero_mul]
