import OMAStatements.S_mo_467391

open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  let f := fun x : ℝ => if x = 0 then (1:ℝ) else 0
  have ha : f =ᵐ[volume] fun _ => 0 := by
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    simp [f,hx]
  constructor
  · intro ξ
    calc
      _ = ∫ _ : ℝ, (0:ℂ) := by
        apply integral_congr_ae
        filter_upwards [ha] with x hx
        change (f x : ℂ) * _ = 0
        simp [hx]
      _ = 0 := by simp
  · intro hc
    have hfun := Measure.eq_of_ae_eq ha hc continuous_const
    have := congrFun hfun 0
    simpa [f] using this
