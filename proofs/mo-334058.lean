import OMAStatements.S_mo_334058

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_334058.main := by
  refine ⟨?_, MemLp.zero, ?_⟩
  · intro x
    have h0 : (fun y : ℝ => deriv (fun _ : ℝ => (1 : ℝ)) y) = fun _ => (0 : ℝ) := by
      funext y; exact deriv_const y (1 : ℝ)
    rw [h0, deriv_const]
  · intro h
    have hfin := h.eLpNorm_lt_top
    have hne : (volume : Measure ℝ) ≠ 0 := by
      intro hv
      have := congrArg (fun m : Measure ℝ => m (Set.Ioo (0 : ℝ) 1)) hv
      simp at this
    rw [eLpNorm_const (1 : ℝ) (by norm_num) hne] at hfin
    simp [Real.volume_univ] at hfin
