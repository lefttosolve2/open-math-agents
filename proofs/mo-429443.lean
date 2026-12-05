import OMAStatements.S_mo_429443

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  dsimp only
  refine ⟨?_, fun h => ?_⟩
  · rw [UniformSpace.toTopologicalSpace_comap]
    exact Real.isOpenEmbedding_exp.isEmbedding.eq_induced.symm
  · have hu : @UniformContinuous ℝ ℝ (UniformSpace.comap Real.exp inferInstance) _ Real.exp :=
      uniformContinuous_comap
    rw [h] at hu
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp hu 1 one_pos
    set x := Real.log (2 / δ) with hx
    have hex : Real.exp x = 2 / δ := Real.exp_log (by positivity)
    have hd := hδ' (a := x + δ / 2) (b := x) (by
      rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq, Real.exp_add, hex] at hd
    have h1 : 1 + δ / 2 ≤ Real.exp (δ / 2) := by linarith [Real.add_one_le_exp (δ / 2)]
    have h2 : 0 ≤ 2 / δ * Real.exp (δ / 2) - 2 / δ := by
      have : 0 < 2 / δ := by positivity
      nlinarith
    rw [abs_of_nonneg h2] at hd
    have h3 : 2 / δ * (δ / 2) = 1 := by field_simp
    have : 0 < 2 / δ := by positivity
    nlinarith
