import OMAStatements.S_mo_441351

open OMA.S_mo_441351 MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_441351.main := by
  refine ⟨fun x => -x, 0, measurable_id.neg, ?_⟩
  rintro ⟨K, hK⟩
  have hObs : observation (fun x => -x) 0 = fun _ => 0 := by
    funext x
    simp [observation]
  obtain ⟨hm, h⟩ := hK (Icc (0 : ℝ) 1) measurableSet_Icc
  rw [hObs, lintegral_map hm measurable_const, lintegral_const, Real.volume_univ,
    Real.volume_Icc] at h
  norm_num at h
  by_cases hz : K 0 (Icc (0 : ℝ) 1) = 0
  · simp [hz] at h
  · simp [ENNReal.mul_top, hz] at h
