import OMAStatements.S_mo_382398

theorem OMA.solution : type_of% @OMA.S_mo_382398.main := by
  intro K F x x₀ t ht hK hF hx
  have h := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ht
    (fun s hs => mul_nonneg (hK s hs) (hF s hs))
  linarith only [hx, h]
