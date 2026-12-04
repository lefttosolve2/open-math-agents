import OMAStatements.S_mo_317021

open MeasureTheory Set Filter
open scoped Topology Interval

theorem OMA.solution : type_of% @OMA.S_mo_317021.main := by
  intro c b f hc hfm hfi h
  let e (t : ℝ) := Real.exp (b * t)
  let g (t : ℝ) := Real.exp (-(b * t)) * f t
  let A (t : ℝ) := ∫ s in (0 : ℝ)..t, e s
  let F (t : ℝ) := ∫ s in (0 : ℝ)..t, g s
  have he : Continuous e := by unfold e; fun_prop
  have hgc : Continuous (fun t : ℝ => Real.exp (-(b * t))) := by fun_prop
  have hgm : Measurable g := hgc.measurable.mul hfm
  have hgi : IntervalIntegrable g volume 0 1 := hfi.continuousOn_mul hgc.continuousOn
  have hF : ContinuousOn F (Icc 0 1) := by
    simpa [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' hgi left_mem_uIcc
  have hA : ContinuousOn A (Icc 0 1) := by
    simpa [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' (he.intervalIntegrable 0 1) left_mem_uIcc
  have hpos (t : ℝ) (ht : 0 < t) : 0 < A t :=
    intervalIntegral.integral_pos ht he.continuousOn (fun s _ => (Real.exp_pos _).le)
      ⟨0, ⟨le_rfl, ht.le⟩, Real.exp_pos _⟩
  have hrel (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : g t = -F t / A t := by
    have hf := h t ht
    have hi : (∫ s in (0 : ℝ)..t, c * Real.exp (b * (t - s)) * f s) =
        (c * e t) * F t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp [e, g]
      rw [mul_sub, Real.exp_sub, Real.exp_neg]
      ring
    rw [hi, intervalIntegral.integral_const_mul] at hf
    change f t * (c * A t) + c * e t * F t = 0 at hf
    have hzero : f t * A t + e t * F t = 0 := by
      apply (mul_eq_zero.mp (show c * (f t * A t + e t * F t) = 0 by linear_combination hf)).resolve_left hc
    dsimp [g]
    rw [Real.exp_neg, eq_div_iff (hpos t ht.1).ne']
    have he0 : Real.exp (b * t) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    change f t * A t = -(e t * F t)
    linarith
  have hgcOn : ContinuousOn g (Ioo 0 1) := by
    apply ((hF.mono Ioo_subset_Icc_self).neg.div (hA.mono Ioo_subset_Icc_self)
      (fun t ht => (hpos t ht.1).ne')).congr
    intro t ht
    exact hrel t ⟨ht.1, ht.2.le⟩
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (g t) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · apply hgi.mono_set
      rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right ht.2.le
    · exact hgm.aestronglyMeasurable.stronglyMeasurableAtFilter
    · exact (hgcOn t ht).continuousAt (Ioo_mem_nhds ht.1 ht.2)
  have hp (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun s => F s ^ 2) (2 * F t * g t) t := by
    convert (hd t ht).pow 2 using 1 <;> first | rfl | (norm_num <;> ring)
  have hAnti : AntitoneOn (fun s => F s ^ 2) (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hF.pow 2)
    · rw [interior_Icc]
      exact fun t ht => (hp t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      change deriv (fun s => F s ^ 2) t ≤ 0
      rw [(hp t ht).deriv, hrel t ⟨ht.1, ht.2.le⟩]
      rw [show 2 * F t * (-F t / A t) = -(2 * F t ^ 2 / A t) by ring]
      exact neg_nonpos.mpr (by have := hpos t ht.1; positivity)
  intro t ht
  have hle := hAnti (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    ⟨ht.1.le, ht.2⟩ ht.1.le
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hFt : F t = 0 := by
    change F t ^ 2 ≤ F 0 ^ 2 at hle
    rw [hF0] at hle
    nlinarith
  have hg0 := hrel t ht
  rw [hFt] at hg0
  exact (mul_eq_zero.mp (show Real.exp (-(b * t)) * f t = 0 by simpa [g] using hg0)).resolve_left
    (Real.exp_pos _).ne'
