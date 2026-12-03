import OMAStatements.S_mo_371955

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  let f : ℝ → ℝ := indicator (Iic 1) (fun _ => 1)
  have hf (t : ℝ) (ht : 1 ≤ t) : (∫ s in (0 : ℝ)..t, f s) = 1 := by
    rw [intervalIntegral.integral_of_le (by linarith : 0 ≤ t)]
    unfold f
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hset : Iic (1 : ℝ) ∩ Ioc 0 t = Ioc 0 1 := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h₁, h₂, _⟩
        exact ⟨h₂, h₁⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₂, h₁, h₂.trans ht⟩
    simp [hset]
  refine ⟨hf, ?_, ?_⟩
  · calc
      (∫ t in (0 : ℝ)..1, t * (f t)^2) = ∫ t in (0 : ℝ)..1, t := by
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        have hft : f t = 1 := by
          simp [f, indicator_of_mem (show t ∈ Iic (1 : ℝ) from ht.2)]
        simp [hft]
      _ = 1/2 := by norm_num [integral_id]
  · intro hi
    apply not_integrableOn_Ioi_inv (a := 1)
    refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have hne : t ≠ 0 := by linarith [mem_Ioi.mp ht]
    change t * ((∫ s in (0 : ℝ)..t, f s) / t)^2 = t⁻¹
    rw [hf t (mem_Ioi.mp ht).le]
    field_simp
