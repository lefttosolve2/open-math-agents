import OMAStatements.S_mo_297917

open Filter MeasureTheory Metric Set
open scoped Topology

private theorem ballLimit (μ : Measure ℚ) [IsLocallyFiniteMeasure μ] (x : ℚ) :
    Tendsto (fun r : ℝ => μ (closedBall x r)) (𝓝[>] 0) (𝓝 (μ {x})) := by
  obtain ⟨r, hr, hfin⟩ := (μ.finiteAt_nhds x).exists_mem_basis (nhds_basis_closedBall (x := x))
  simpa only [Function.comp_def, biInter_gt_closedBall, closedBall_zero] using
    (tendsto_measure_biInter_gt (μ := μ) (a := (0 : ℝ)) (s := closedBall x)
      (fun _ _ => isClosed_closedBall.measurableSet.nullMeasurableSet)
      (fun _ _ _ hij => closedBall_subset_closedBall hij) ⟨r, hr, hfin.ne⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297917.main) := by
  intro h
  have hn : ¬ LocallyCompactSpace ℚ := by
    intro hc
    have := hc
    obtain ⟨K, hK, hmem⟩ := exists_compact_mem_nhds (0 : ℚ)
    have hm : (0 : ℚ) ∈ interior K := mem_interior_iff_mem_nhds.mpr hmem
    simp [Rat.interior_compact_eq_empty hK] at hm
  obtain ⟨μ, hμ, S, hS, hbad⟩ := h ℚ hn
  have := hμ
  apply hbad
  rw [ae_iff_of_countable]
  intro x hx hxs
  have hfin : μ {x} ≠ ⊤ := by
    obtain ⟨r, hr, hμr⟩ := (μ.finiteAt_nhds x).exists_mem_basis (nhds_basis_closedBall (x := x))
    exact ne_top_of_le_ne_top hμr.ne (measure_mono (singleton_subset_iff.mpr (mem_closedBall_self hr.le)))
  have hi : ({x} : Set ℚ) ∩ S = {x} := inter_eq_left.mpr (singleton_subset_iff.mpr hxs)
  have hnum := ballLimit (μ.restrict S) x
  simp only [Measure.restrict_apply' hS, hi] at hnum
  simpa only [ENNReal.div_self hx hfin] using
    ENNReal.Tendsto.div hnum (Or.inl hx) (ballLimit μ x) (Or.inl hfin)
