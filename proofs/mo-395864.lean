import OMAStatements.S_mo_395864
open OMA.S_mo_395864

theorem OMA.solution : type_of% @OMA.S_mo_395864.main := by
  constructor
  · obtain ⟨x, hx⟩ := exists_ne (0 : Plane)
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine ⟨⟨‖x‖⁻¹ • x, ?_⟩⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
  · intro v hv
    have hvnorm : ‖v‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hv
    rintro ⟨b, hb⟩
    let s : ℝ := max b 0 + 1
    have hs : 0 < s := by
      dsimp [s]
      linarith [le_max_right b (0 : ℝ)]
    have hbs : b < s := by
      dsimp [s]
      linarith [le_max_left b (0 : ℝ)]
    have hmem : s ∈ {r : ℝ | 0 < r ∧ dist (r • v) (0 : Plane) = r} := by
      refine ⟨hs, ?_⟩
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hvnorm, mul_one]
    exact (not_lt_of_ge (hb hmem)) hbs
