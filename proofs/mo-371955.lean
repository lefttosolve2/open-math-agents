import OMAStatements.S_mo_371955

theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  intro f
  have key : ∀ t : ℝ, 1 ≤ t → ∫ s in (0:ℝ)..t, f s = 1 := by
    intro t ht
    show ∫ s in (0:ℝ)..t, (Set.Iic (1:ℝ)).indicator (fun _ => (1:ℝ)) s = 1
    rw [intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.integral_indicator measurableSet_Iic,
      MeasureTheory.Measure.restrict_restrict measurableSet_Iic]
    have hs : Set.Iic (1:ℝ) ∩ Set.Ioc 0 t = Set.Ioc 0 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1, by linarith⟩
    rw [hs]
    simp
  refine ⟨key, ?_, ?_⟩
  · have : ∫ t in (0:ℝ)..1, t * (f t)^2 = ∫ t in (0:ℝ)..1, t := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      show x * ((Set.Iic (1:ℝ)).indicator (fun _ => (1:ℝ)) x)^2 = x
      rw [Set.indicator_of_mem (show x ∈ Set.Iic (1:ℝ) from hx.2)]
      ring
    rw [this, integral_id]
    norm_num
  · have heq : Set.EqOn (fun t : ℝ => t * ((∫ s in (0:ℝ)..t, f s) / t)^2) (fun t => t⁻¹) (Set.Ioi 1) := by
      intro t ht
      have ht' : (1:ℝ) < t := ht
      have h0 : t ≠ 0 := (by linarith : (0:ℝ) < t).ne'
      simp only [key t ht'.le]
      field_simp
    rw [MeasureTheory.integrableOn_congr_fun heq measurableSet_Ioi]
    exact not_integrableOn_Ioi_inv
