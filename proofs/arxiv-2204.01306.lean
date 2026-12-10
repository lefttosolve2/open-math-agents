import OMAStatements.S_arxiv_2204_01306

open Set Filter
open OMA.S_arxiv_2204_01306

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_01306.main := by
  constructor
  · intro m hm hm1
    let f : ℝ → ℝ := fun r => (r ^ m - 1 - m * (r - 1)) / (m * (m - 1))
    have hc : StrictConvexOn ℝ (Ici 0) f := by
      refine ⟨convex_Ici _, ?_⟩
      intro x hx y hy hxy a b ha hb hab
      dsimp only [f]
      simp only [smul_eq_mul]
      have he : a * (x ^ m - 1 - m * (x - 1)) + b * (y ^ m - 1 - m * (y - 1)) =
          a * x ^ m + b * y ^ m - 1 - m * (a * x + b * y - 1) := by
        linear_combination (m - 1) * hab
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, he]
      rcases lt_or_gt_of_ne hm1 with h | h
      · have hd : m * (m - 1) < 0 := mul_neg_of_pos_of_neg hm (sub_neg.mpr h)
        apply (div_lt_div_right_of_neg hd).2
        have hh := (Real.strictConcaveOn_rpow hm h).2 hx hy hxy ha hb hab
        simp only [smul_eq_mul] at hh
        linarith
      · have hd : 0 < m * (m - 1) := mul_pos hm (sub_pos.mpr h)
        apply (div_lt_div_iff_of_pos_right hd).2
        have hh := (strictConvexOn_rpow h).2 hx hy hxy ha hb hab
        simp only [smul_eq_mul] at hh
        linarith
    have hzero : f 1 = 0 := by simp [f]
    refine ⟨hc, hzero, ?_⟩
    intro r hr hr1
    change 0 < f r
    have hp : HasDerivAt (fun x : ℝ => x ^ m) m 1 := by
      simpa using (Real.hasDerivAt_rpow_const (x := 1) (p := m) (Or.inl one_ne_zero))
    have hl : HasDerivAt (fun x : ℝ => m * (x - 1)) m 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul m
    have hf : HasDerivAt f 0 1 := by
      simpa [f] using ((hp.sub_const 1).sub hl).div_const (m * (m - 1))
    have hmem : (1 : ℝ) ∈ Ici 0 := by exact (zero_le_one : (0 : ℝ) ≤ 1)
    rcases lt_or_gt_of_ne hr1 with h | h
    · have hh := hc.slope_lt_of_hasDerivAt hr hmem h hf
      rw [slope_def_field, hzero, zero_sub] at hh
      have hpos : 0 < 1 - r := sub_pos.mpr h
      have hn := (div_lt_iff₀ hpos).mp hh
      linarith
    · have hh := hc.lt_slope_of_hasDerivAt hmem hr h hf
      rw [slope_def_field, hzero, sub_zero] at hh
      exact (div_pos_iff_of_pos_right (sub_pos.mpr h)).mp hh
  · intro r hr
    let g : ℝ → ℝ := fun m => r ^ m - 1 - m * (r - 1)
    have hd : HasDerivAt (fun m : ℝ => r ^ m) (Real.log r * r) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_rpow hr
    have hl : HasDerivAt (fun m : ℝ => m * (r - 1)) (r - 1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (r - 1)
    have hg : HasDerivAt g (r * Real.log r - (r - 1)) 1 := by
      simpa [g, mul_comm, Pi.sub_def] using (hd.sub_const 1).sub hl
    have hz : g 1 = 0 := by simp [g]
    have hs := hg.tendsto_slope
    have hi : Tendsto (fun m : ℝ => m) (nhdsWithin 1 {1}ᶜ) (nhds 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ht := hs.div hi one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    filter_upwards [eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := {1}ᶜ)] with m hm
    have hm1 : m ≠ 1 := by simpa using hm
    change slope g 1 m / m = _
    rw [slope_def_field, hz, sub_zero]
    dsimp [g]
    rw [div_div, mul_comm (m - 1) m]
