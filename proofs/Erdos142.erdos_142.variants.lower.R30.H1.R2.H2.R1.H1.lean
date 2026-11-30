import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R30.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R30.H1.R2.H2.R1
-- Credit: @lnv-louis

/-! Pigeonhole on at most `4 (log N)^3` colors gives a fiber of density at least `1/(4 (log N)^3)`. -/

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1.H1 := by
  intro C
  have hT := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max (4 * C) 1)
  filter_upwards [hT, eventually_ge_atTop 1] with N hL hN c hc
  simp only [Function.comp] at hL
  set L := log (N : ℝ) with hLdef
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hLC : 4 * C ≤ L := le_trans (le_max_left _ _) hL
  set s := Finset.Icc 1 N with hs
  set t := s.image c with ht
  have htne : t.Nonempty := (Finset.nonempty_Icc.2 hN).image c
  have htpos : (0 : ℝ) < t.card := by exact_mod_cast htne.card_pos
  have hscard : (s.card : ℝ) = N := by simp [hs]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨z, -, hz⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := s) (t := t) (f := c) (fun a ha => Finset.mem_image_of_mem c ha) htne
    (b := (N : ℝ) / t.card) (by rw [nsmul_eq_mul, hscard]; field_simp; rfl)
  refine ⟨z, s.filter (fun x => c x = z), Finset.filter_subset _ _,
    fun x hx => (Finset.mem_filter.1 hx).2, ?_⟩
  have hL0 : 0 < L := by linarith
  calc C ≤ L / 4 := by linarith
    _ = ((N : ℝ) / (4 * L ^ 3)) / N * L ^ 4 := by field_simp
    _ ≤ ((N : ℝ) / t.card) / N * L ^ 4 := by gcongr
    _ ≤ _ := by gcongr
