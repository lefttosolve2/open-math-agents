import OMAStatements.S_mo_219810

open OMA.S_mo_219810

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219810.main) := by
  intro h
  obtain ⟨s, φ, -, hmp, -, -⟩ := h Unit (Measure.dirac ()) ℝ (Set.Ioo 0 1) isOpen_Ioo
    (isConnected_Ioo (by norm_num)) (Metric.isBounded_Ioo 0 1) (convex_Ioo 0 1)
    (by simp [Real.volume_Ioo]) (fun _ => 0) (integrable_zero _ _ _)
  have h1 := hmp.measure_preimage (measurableSet_singleton (s ())).nullMeasurableSet
  have hpre : s ⁻¹' {s ()} = Set.univ := by
    ext x
    simp
  rw [hpre, measure_univ] at h1
  have h3 : (volume.restrict (Set.Ioo (0:ℝ) 1)) {s ()} = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans (by simp)) zero_le
  rw [h3] at h1
  exact one_ne_zero h1
