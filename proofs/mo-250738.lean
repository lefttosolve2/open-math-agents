import OMAStatements.S_mo_250738

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_250738.main := by
  refine ⟨?_,?_,?_⟩
  · intro u
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    simp
    ring
  · intro u
    linarith [min_le_left 1 (u^2)]
  · intro Ω _ μ f hf
    let s := {x | |f x| ≤ 1}
    have hs : MeasurableSet s := measurableSet_le hf.abs measurable_const
    rw [← lintegral_add_compl (A := s) _ hs]
    congr 1
    · apply setLIntegral_congr_fun hs
      intro x hx
      change |f x| ≤ 1 at hx
      dsimp only
      rw [min_eq_right (by nlinarith [sq_abs (f x), abs_nonneg (f x)] : f x ^ 2 ≤ 1)]
    · have he : sᶜ = {x | 1 < |f x|} := by ext x; simp [s]
      rw [he]
      calc
        _ = ∫⁻ _ in {x | 1 < |f x|}, (1 : ENNReal) ∂μ := by
          apply setLIntegral_congr_fun (measurableSet_lt measurable_const hf.abs)
          intro x hx
          change 1 < |f x| at hx
          dsimp only
          rw [min_eq_left (by nlinarith [sq_abs (f x)] : 1 ≤ f x ^ 2)]
          simp
        _ = _ := by simp
