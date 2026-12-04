import OMAStatements.S_mo_319399

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_319399.main := by
  constructor
  · intro K f lam h
    have hadd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
        (∫ s in (0 : ℝ)..1, K s x * f s) + (∫ s in (1 : ℝ)..4, K s x * f s) =
          ∫ s in (0 : ℝ)..4, K s x * f s := by
      apply intervalIntegral.integral_add_adjacent_intervals
      · exact (h x hx).mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right (by norm_num))
      · exact (h x hx).mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left (by norm_num))
    constructor <;> intro he x hx
    · have he' := he x hx
      rw [← hadd x hx, mul_add] at he'
      linarith
    · rw [← hadd x hx, mul_add]
      linarith [he x hx]
  · let f (x : ℝ) := (max 0 (x - 1) * max 0 (4 - x)) * (x - 5 / 2)
    have hf : Continuous f := by
      dsimp [f]
      fun_prop
    have h1 : (∫ s in (0 : ℝ)..1, f s) = 0 := by
      have he : EqOn f (fun _ => (0 : ℝ)) (uIcc (0 : ℝ) 1) := by
        intro x hx
        rw [uIcc_of_le (by norm_num)] at hx
        simp [f, max_eq_left (sub_nonpos.mpr hx.2)]
      simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_congr (μ := volume) he
    have hreflect (x : ℝ) : f (5 - x) = -f x := by
      dsimp [f]
      rw [show 5 - x - 1 = 4 - x by ring, show 4 - (5 - x) = x - 1 by ring]
      ring
    have h2 : (∫ s in (1 : ℝ)..4, f s) = 0 := by
      have he := intervalIntegral.integral_comp_sub_left (a := (1 : ℝ)) (b := (4 : ℝ)) f 5
      simp only [hreflect, intervalIntegral.integral_neg] at he
      norm_num at he
      linarith
    have htotal : (∫ s in (0 : ℝ)..4, f s) = 0 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 4), h1, h2, add_zero]
    refine ⟨f, hf, by norm_num [f], ?_⟩
    intro lam x hx
    have hzero : f x = 0 := by simp [f, max_eq_left (sub_nonpos.mpr hx.2.le)]
    simp [htotal, hzero]
