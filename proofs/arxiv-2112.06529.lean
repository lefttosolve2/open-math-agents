import OMAStatements.S_arxiv_2112_06529

namespace OMA.Sol2112

open Set Filter Topology

noncomputable def g (r t : ℝ) : ℝ := (1 - t ^ r) / (1 - t)

theorem g_eq (r t : ℝ) : g r t = (t ^ r - 1) / (t - 1) := by
  unfold g; rw [← neg_sub (t ^ r) 1, ← neg_sub t 1, neg_div_neg_eq]

theorem g_mono {r : ℝ} (hr : 1 < r) : StrictMonoOn (g r) (Ioo 0 1) := by
  intro x hx y hy hxy
  have := (strictConvexOn_rpow hr).secant_strict_mono (a := 1) (x := x) (y := y)
    (by simp) (mem_Ici.mpr hx.1.le) (mem_Ici.mpr hy.1.le) hx.2.ne hy.2.ne hxy
  simp only [Real.one_rpow] at this
  rw [g_eq, g_eq]; exact this

theorem g_gt {r t : ℝ} (hr : 1 < r) (ht : t ∈ Ioo (0 : ℝ) 1) : 1 < g r t := by
  unfold g
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : t ^ r < t := by
    have := Real.rpow_lt_rpow_of_exponent_gt ht.1 ht.2 hr
    rwa [Real.rpow_one] at this
  rw [one_lt_div h1]; linarith

theorem g_lt {r t : ℝ} (hr : 1 < r) (ht : t ∈ Ioo (0 : ℝ) 1) : g r t < r := by
  unfold g
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have hb := one_add_mul_self_lt_rpow_one_add (s := t - 1) (by linarith [ht.1])
    (by linarith [ht.2]) hr
  rw [show 1 + (t - 1) = t by ring] at hb
  rw [div_lt_iff₀ h1]; linarith

theorem g_cont {r : ℝ} (_hr : 1 < r) {t1 : ℝ} (ht1 : t1 < 1) : ContinuousOn (g r) (Icc 0 t1) := by
  unfold g
  apply ContinuousOn.div
  · exact continuousOn_const.sub (continuousOn_id.rpow_const fun x _ => Or.inr (by linarith))
  · exact continuousOn_const.sub continuousOn_id
  · intro x hx; have := hx.2; linarith

theorem g_zero {r : ℝ} (hr : 1 < r) : g r 0 = 1 := by
  unfold g; rw [Real.zero_rpow (by linarith)]; norm_num

theorem g_near_one {r : ℝ} (hr : 1 < r) {y : ℝ} (hy : y < r) : ∃ t ∈ Ioo (0 : ℝ) 1, y < g r t := by
  have hd := Real.hasDerivAt_rpow_const (x := 1) (p := r) (Or.inl one_ne_zero)
  rw [Real.one_rpow, mul_one, hasDerivAt_iff_tendsto_slope] at hd
  have hd' : Tendsto (slope (fun x : ℝ => x ^ r) 1) (𝓝[<] 1) (𝓝 r) :=
    hd.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))
  have ev1 := (tendsto_order.1 hd').1 y hy
  have ev2 : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t, ht1, ht2⟩ := (ev1.and ev2).exists
  refine ⟨t, ht2, ?_⟩
  rw [g_eq]
  rw [slope_def_field, Real.one_rpow] at ht1
  exact ht1

theorem g_surj {r : ℝ} (hr : 1 < r) {y : ℝ} (hy : y ∈ Ioo 1 r) : ∃ t ∈ Ioo (0 : ℝ) 1, g r t = y := by
  obtain ⟨t1, ht1, hyt⟩ := g_near_one hr hy.2
  obtain ⟨t, htI, hgt⟩ := intermediate_value_Icc ht1.1.le (g_cont hr ht1.2)
    (show y ∈ Icc (g r 0) (g r t1) by rw [g_zero hr]; exact ⟨hy.1.le, hyt.le⟩)
  have ht0 : t ≠ 0 := by
    rintro rfl; rw [g_zero hr] at hgt; linarith [hy.1]
  exact ⟨t, ⟨lt_of_le_of_ne htI.1 (Ne.symm ht0), lt_of_le_of_lt htI.2 ht1.2⟩, hgt⟩

end OMA.Sol2112

open Set OMA.Sol2112 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_06529.main := by
  intro p q hp hpq
  set a := p - 1 with ha
  have ha0 : 0 < a := by linarith
  set r := (q - 1) / (p - 1) with hrdef
  have hr : 1 < r := by rw [hrdef, one_lt_div (by linarith)]; linarith
  have hh : ∀ s ∈ Ioo (0 : ℝ) 1, OMA.S_arxiv_2112_06529.h p q s = g r (s ^ a) := by
    intro s hs
    unfold OMA.S_arxiv_2112_06529.h g
    rw [← Real.rpow_mul hs.1.le, hrdef, ← ha, mul_div_cancel₀ _ ha0.ne']
  have ht : ∀ s ∈ Ioo (0 : ℝ) 1, s ^ a ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨Real.rpow_pos_of_pos hs.1 _, Real.rpow_lt_one hs.1.le hs.2 ha0⟩
  have hmono : StrictMonoOn (OMA.S_arxiv_2112_06529.h p q) (Ioo 0 1) := by
    intro x hx y hy hxy
    rw [hh x hx, hh y hy]
    exact g_mono hr (ht x hx) (ht y hy) (Real.rpow_lt_rpow hx.1.le hxy ha0)
  refine ⟨hmono, ?_, hmono.injOn, ?_⟩
  · intro s hs
    rw [hh s hs]
    exact ⟨g_gt hr (ht s hs), g_lt hr (ht s hs)⟩
  · intro y hy
    obtain ⟨t, htI, hgt⟩ := g_surj hr hy
    refine ⟨t ^ (1 / a), ⟨Real.rpow_pos_of_pos htI.1 _,
      Real.rpow_lt_one htI.1.le htI.2 (by positivity)⟩, ?_⟩
    rw [hh _ ⟨Real.rpow_pos_of_pos htI.1 _, Real.rpow_lt_one htI.1.le htI.2 (by positivity)⟩,
      ← Real.rpow_mul htI.1.le, one_div_mul_cancel ha0.ne', Real.rpow_one, hgt]
