import OMAStatements.S_mo_429443

namespace OMA.P_mo_429443

open OMA.S_mo_429443

theorem solution :
    let ordinary : UniformSpace ℝ := inferInstance
    let exponential := UniformSpace.comap Real.exp ordinary
    exponential.toTopologicalSpace = ordinary.toTopologicalSpace ∧
      exponential ≠ ordinary := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [UniformSpace.toTopologicalSpace_comap]
    ext s
    rw [isOpen_induced_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht.preimage Real.continuous_exp
    · intro hs
      have hcont : ContinuousOn Real.log (Set.Ioi 0) := Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)
      refine ⟨Set.Ioi 0 ∩ Real.log ⁻¹' s, hcont.isOpen_inter_preimage isOpen_Ioi hs, ?_⟩
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi, Real.log_exp, Real.exp_pos, true_and]
  · intro heq
    have huc : UniformContinuous Real.exp := by
      have : @UniformContinuous ℝ ℝ (UniformSpace.comap Real.exp inferInstance) inferInstance Real.exp :=
        uniformContinuous_comap
      rwa [heq] at this
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨δ, hδ, hδb⟩ := huc 1 zero_lt_one
    set x : ℝ := max 0 (Real.log (2 / (δ / 2)))
    have hdist : dist (x + δ / 2) x < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith
    have hlt := hδb hdist
    rw [Real.dist_eq] at hlt
    have hexp_ge : 2 / (δ / 2) ≤ Real.exp x := by
      calc 2 / (δ / 2) = Real.exp (Real.log (2 / (δ / 2))) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp x := Real.exp_le_exp.mpr (le_max_right _ _)
    have hexp_step : 1 + δ / 2 ≤ Real.exp (δ / 2) := by
      linarith [Real.add_one_le_exp (δ / 2)]
    have hdiff : Real.exp (x + δ / 2) - Real.exp x ≥ 2 := by
      rw [Real.exp_add]
      have h1 : Real.exp x * (Real.exp (δ / 2) - 1) ≥ Real.exp x * (δ / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos x))
      have h2 : Real.exp x * (δ / 2) ≥ 2 / (δ / 2) * (δ / 2) :=
        mul_le_mul_of_nonneg_right hexp_ge (le_of_lt (half_pos hδ))
      have h3 : 2 / (δ / 2) * (δ / 2) = 2 := div_mul_cancel₀ 2 (ne_of_gt (half_pos hδ))
      linarith
    rw [abs_of_nonneg (by linarith)] at hlt
    linarith

end OMA.P_mo_429443

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := OMA.P_mo_429443.solution
