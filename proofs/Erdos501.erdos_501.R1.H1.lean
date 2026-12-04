import OMAReductions.R_Erdos501_erdos_501_R1

theorem OMA.solution : OMA.R_Erdos501_erdos_501_R1.H1 := by
  intro h A hB hM
  have h_open : ∀ x : ℝ, ∃ V : Set ℝ, A x ⊆ V ∧ IsOpen V ∧ MeasureTheory.volume V < 1 := by
    intro x
    have hx : MeasureTheory.volume (A x) < 1 := by
      simpa [MeasureTheory.Measure.toOuterMeasure_apply] using hM x
    exact Set.exists_isOpen_lt_of_lt (A x) 1 hx
  have h_rad : ∀ x : ℝ, ∃ r : ℝ, A x ⊆ Set.Ioo (-r) r := by
    intro x
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp (hB x)
    refine ⟨r, ?_⟩
    simpa [Real.ball_eq_Ioo] using hr
  choose V hAV hVopen hVvol using h_open
  choose R hAR using h_rad
  let U : ℝ → Set ℝ := fun x => V x ∩ Set.Ioo (-R x) (R x)
  have hU_open : ∀ x, IsOpen (U x) := fun x => (hVopen x).inter isOpen_Ioo
  have hU_sub : ∀ x, U x ⊆ Set.Ioo (-R x) (R x) := fun x => Set.inter_subset_right
  have hU_vol : ∀ x, MeasureTheory.volume (U x) < 1 := fun x =>
    lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left) (hVvol x)
  obtain ⟨f, hf_inj, hf_indep⟩ := h U R hU_open hU_sub hU_vol
  refine ⟨Set.range f, Set.infinite_range_of_injective hf_inj, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hmem
  have hij : i ≠ j := fun hij => hne (congrArg f hij)
  exact hf_indep i j hij ⟨hAV (f j) hmem, hAR (f j) hmem⟩
