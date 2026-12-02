import OMAStatements.S_mo_243233
import Mathlib

namespace OMA.S_mo_243233

private lemma F_eq (r p : ℝ) : F r p = |p| + r - 1 := by
  unfold F
  have hleast : IsLeast ((fun b : ℝ => b * p) '' Set.Icc (-1) 1) (-|p|) := by
    constructor
    · rcases le_or_gt 0 p with hp | hp
      · refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
        rw [abs_of_nonneg hp]; ring
      · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
        rw [abs_of_neg hp]; ring
    · rintro _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
      rcases le_or_gt 0 p with hp | hp
      · rw [abs_of_nonneg hp]; nlinarith
      · rw [abs_of_neg hp]; nlinarith
  rw [hleast.csInf_eq]
  ring

private lemma hasDerivAt_u_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt u (-Real.exp (-1 + x)) x := by
  have hev : u =ᶠ[nhds x] fun y => 1 - Real.exp (-1 + y) := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    simp [u, abs_of_pos hy]
  have hd : HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 + y)) (-Real.exp (-1 + x)) x := by
    have h1 : HasDerivAt (fun y : ℝ => -1 + y) 1 x := by
      simpa using (hasDerivAt_const x (-1 : ℝ)).add (hasDerivAt_id x)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-1 + y)) (Real.exp (-1 + x) * 1) x :=
      h1.exp
    simpa using (hasDerivAt_const x (1 : ℝ)).sub h2
  exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_u_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt u (Real.exp (-1 - x)) x := by
  have hev : u =ᶠ[nhds x] fun y => 1 - Real.exp (-1 - y) := by
    filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0)
    simp [u, abs_of_neg hy, sub_eq_add_neg]
  have hd : HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 - y)) (Real.exp (-1 - x)) x := by
    have h1 : HasDerivAt (fun y : ℝ => -1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (-1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-1 - y)) (Real.exp (-1 - x) * (-1)) x :=
      h1.exp
    have h3 := (hasDerivAt_const x (1 : ℝ)).sub h2
    refine h3.congr_deriv ?_
    ring
  exact hd.congr_of_eventuallyEq hev

private lemma slope_u_zero_right :
    Filter.Tendsto (slope u 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.exp (-1))) := by
  have hd : HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 + y)) (-Real.exp (-1)) 0 := by
    have h1 : HasDerivAt (fun y : ℝ => -1 + y) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
    have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp
    simpa using h2
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono 0 fun y (hy : 0 < y) => hy.ne')
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp [slope_def_field, u, abs_of_pos hy]

private lemma slope_u_zero_left :
    Filter.Tendsto (slope u 0) (nhdsWithin 0 (Set.Iio 0)) (nhds (Real.exp (-1))) := by
  have hd : HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 - y)) (Real.exp (-1)) 0 := by
    have h1 : HasDerivAt (fun y : ℝ => -1 - y) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp
    refine h2.congr_deriv ?_
    simp
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono 0 fun y (hy : y < 0) => hy.ne)
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
  simp [slope_def_field, u, abs_of_neg hy, sub_eq_add_neg]

private theorem main_proof :
    ContinuousOn u (Set.Icc (-1) 1) ∧ u 1 = 0 ∧ u (-1) = 0 ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsLocalMax (fun y => u y - φ y) x → F (u x) (deriv φ x) ≤ 0) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsLocalMin (fun y => u y - φ y) x → 0 ≤ F (u x) (deriv φ x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.sub
      (Real.continuous_exp.comp (continuous_const.add continuous_abs))).continuousOn
  · simp [u]
  · simp [u]
  · intro x _ φ hφ hmax
    rw [F_eq]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hdu := hasDerivAt_u_neg hx
      have h0 : deriv (fun y => u y - φ y) x = 0 := hmax.deriv_eq_zero
      have hsub : HasDerivAt (fun y => u y - φ y) (Real.exp (-1 - x) - deriv φ x) x :=
        hdu.sub hφ.hasDerivAt
      have hφ' : deriv φ x = Real.exp (-1 - x) := by
        have := hsub.deriv
        linarith
      rw [hφ', abs_of_pos (Real.exp_pos _), u, abs_of_neg hx]
      have : -1 + -x = -1 - x := by ring
      rw [this]; linarith
    · have hφ_r : Filter.Tendsto (slope φ 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv φ 0)) :=
        (hasDerivAt_iff_tendsto_slope.1 hφ.hasDerivAt).mono_left
          (nhdsWithin_mono 0 fun y (hy : 0 < y) => hy.ne')
      have hφ_l : Filter.Tendsto (slope φ 0) (nhdsWithin 0 (Set.Iio 0)) (nhds (deriv φ 0)) :=
        (hasDerivAt_iff_tendsto_slope.1 hφ.hasDerivAt).mono_left
          (nhdsWithin_mono 0 fun y (hy : y < 0) => hy.ne)
      have hle_r : ∀ᶠ y in nhdsWithin 0 (Set.Ioi 0), slope u 0 y ≤ slope φ 0 y := by
        have h1 : ∀ᶠ y in nhds (0 : ℝ), u y - φ y ≤ u 0 - φ 0 := hmax
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy (hy0 : 0 < y)
        simp only [slope_def_field, sub_zero]
        exact div_le_div_of_nonneg_right (by linarith) hy0.le
      have hge_l : ∀ᶠ y in nhdsWithin 0 (Set.Iio 0), slope φ 0 y ≤ slope u 0 y := by
        have h1 : ∀ᶠ y in nhds (0 : ℝ), u y - φ y ≤ u 0 - φ 0 := hmax
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy (hy0 : y < 0)
        simp only [slope_def_field, sub_zero]
        exact div_le_div_of_nonpos_right (by linarith) hy0.le
      have hbound1 : -Real.exp (-1) ≤ deriv φ 0 := le_of_tendsto_of_tendsto slope_u_zero_right hφ_r hle_r
      have hbound2 : deriv φ 0 ≤ Real.exp (-1) := le_of_tendsto_of_tendsto hφ_l slope_u_zero_left hge_l
      have habs : |deriv φ 0| ≤ Real.exp (-1) := abs_le.2 ⟨hbound1, hbound2⟩
      simp only [u, abs_zero, add_zero]
      linarith
    · have hdu := hasDerivAt_u_pos hx
      have h0 : deriv (fun y => u y - φ y) x = 0 := hmax.deriv_eq_zero
      have hsub : HasDerivAt (fun y => u y - φ y) (-Real.exp (-1 + x) - deriv φ x) x :=
        hdu.sub hφ.hasDerivAt
      have hφ' : deriv φ x = -Real.exp (-1 + x) := by
        have := hsub.deriv
        linarith
      rw [hφ', abs_neg, abs_of_pos (Real.exp_pos _), u, abs_of_pos hx]
      linarith
  · intro x _ φ hφ hmin
    rw [F_eq]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hdu := hasDerivAt_u_neg hx
      have h0 : deriv (fun y => u y - φ y) x = 0 := hmin.deriv_eq_zero
      have hsub : HasDerivAt (fun y => u y - φ y) (Real.exp (-1 - x) - deriv φ x) x :=
        hdu.sub hφ.hasDerivAt
      have hφ' : deriv φ x = Real.exp (-1 - x) := by
        have := hsub.deriv
        linarith
      rw [hφ', abs_of_pos (Real.exp_pos _), u, abs_of_neg hx]
      have : -1 + -x = -1 - x := by ring
      rw [this]; linarith
    · exfalso
      have hφ_r : Filter.Tendsto (slope φ 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv φ 0)) :=
        (hasDerivAt_iff_tendsto_slope.1 hφ.hasDerivAt).mono_left
          (nhdsWithin_mono 0 fun y (hy : 0 < y) => hy.ne')
      have hφ_l : Filter.Tendsto (slope φ 0) (nhdsWithin 0 (Set.Iio 0)) (nhds (deriv φ 0)) :=
        (hasDerivAt_iff_tendsto_slope.1 hφ.hasDerivAt).mono_left
          (nhdsWithin_mono 0 fun y (hy : y < 0) => hy.ne)
      have hge_r : ∀ᶠ y in nhdsWithin 0 (Set.Ioi 0), slope φ 0 y ≤ slope u 0 y := by
        have h1 : ∀ᶠ y in nhds (0 : ℝ), u 0 - φ 0 ≤ u y - φ y := hmin
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy (hy0 : 0 < y)
        simp only [slope_def_field, sub_zero]
        exact div_le_div_of_nonneg_right (by linarith) hy0.le
      have hle_l : ∀ᶠ y in nhdsWithin 0 (Set.Iio 0), slope u 0 y ≤ slope φ 0 y := by
        have h1 : ∀ᶠ y in nhds (0 : ℝ), u 0 - φ 0 ≤ u y - φ y := hmin
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy (hy0 : y < 0)
        simp only [slope_def_field, sub_zero]
        exact div_le_div_of_nonpos_right (by linarith) hy0.le
      have h1 : deriv φ 0 ≤ -Real.exp (-1) := le_of_tendsto_of_tendsto hφ_r slope_u_zero_right hge_r
      have h2 : Real.exp (-1) ≤ deriv φ 0 := le_of_tendsto_of_tendsto slope_u_zero_left hφ_l hle_l
      have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
      linarith
    · have hdu := hasDerivAt_u_pos hx
      have h0 : deriv (fun y => u y - φ y) x = 0 := hmin.deriv_eq_zero
      have hsub : HasDerivAt (fun y => u y - φ y) (-Real.exp (-1 + x) - deriv φ x) x :=
        hdu.sub hφ.hasDerivAt
      have hφ' : deriv φ x = -Real.exp (-1 + x) := by
        have := hsub.deriv
        linarith
      rw [hφ', abs_neg, abs_of_pos (Real.exp_pos _), u, abs_of_pos hx]
      linarith

end OMA.S_mo_243233

theorem OMA.solution : type_of% @OMA.S_mo_243233.main := OMA.S_mo_243233.main_proof
