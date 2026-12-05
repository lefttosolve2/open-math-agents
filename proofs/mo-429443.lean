import OMAStatements.S_mo_429443

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  dsimp only
  refine ⟨Real.isOpenEmbedding_exp.isEmbedding.eq_induced.symm, ?_⟩
  intro h
  have hu : UniformContinuous Real.exp := uniformContinuous_iff_le_comap.mpr h.ge
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuous_iff.mp hu 1 one_pos
  let x := Real.log (2/δ)
  let y := x+δ/2
  have hxy : dist y x < δ := by
    rw [Real.dist_eq]
    have hh : y-x=δ/2 := by unfold y; ring
    rw [hh,abs_of_pos (half_pos hδ)]
    linarith
  have he := hU hxy
  have hx : Real.exp x = 2/δ := Real.exp_log (by positivity)
  have hz : Real.exp y-Real.exp x = (2/δ)*(Real.exp (δ/2)-1) := by
    rw [show y=x+δ/2 from rfl,Real.exp_add,hx]
    ring
  have hlow : 1 ≤ Real.exp y-Real.exp x := by
    rw [hz]
    have h2 : (2:ℝ)/δ*(δ/2)=1 := by field_simp
    rw [← h2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Real.add_one_le_exp (δ/2)]
  rw [Real.dist_eq] at he
  exact (not_lt_of_ge (hlow.trans (le_abs_self _))) he
