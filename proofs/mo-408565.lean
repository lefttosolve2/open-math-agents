import OMAStatements.S_mo_408565

namespace OMA.X_mo_408565

theorem V_eq (r : ℝ) : OMA.S_mo_408565.V r = max (min r 1) 0 := by
  unfold OMA.S_mo_408565.V
  have hs : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r} = Set.Ioo 0 (min r 1) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, lt_min_iff]
    tauto
  rw [hs, Real.volume_Ioo, ENNReal.toReal_ofReal']
  simp [max_comm]

end OMA.X_mo_408565

theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  refine ⟨OMA.X_mo_408565.V_eq, fun hd => ?_⟩
  have hV : ∀ r, OMA.S_mo_408565.V r = max (min r 1) 0 := OMA.X_mo_408565.V_eq
  -- near 0, V agrees with max r 0, whose one-sided slopes are 0 and 1
  obtain ⟨d, hd'⟩ : ∃ d, HasDerivAt OMA.S_mo_408565.V d 0 := ⟨_, hd.hasDerivAt⟩
  have hl := hd'.tendsto_slope_zero_left
  have hr := hd'.tendsto_slope_zero_right
  have el : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
      t⁻¹ • (OMA.S_mo_408565.V (0 + t) - OMA.S_mo_408565.V 0) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t < 0 := ht
    rw [hV, hV]
    have : max (min (0 + t) 1) 0 = 0 := by
      rw [zero_add, min_eq_left (by linarith), max_eq_right ht'.le]
    rw [this]; simp
  have er : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t⁻¹ • (OMA.S_mo_408565.V (0 + t) - OMA.S_mo_408565.V 0) = 1 := by
    have : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [this] with t ht
    rw [hV, hV]
    have h1 : max (min (0 + t) 1) 0 = t := by
      rw [zero_add, min_eq_left ht.2.le, max_eq_left ht.1.le]
    rw [h1]
    simp [ht.1.ne']
  have d0 : d = 0 := tendsto_nhds_unique (hl.congr' el) tendsto_const_nhds
  have d1 : d = 1 := tendsto_nhds_unique (hr.congr' er) tendsto_const_nhds
  rw [d0] at d1; norm_num at d1
