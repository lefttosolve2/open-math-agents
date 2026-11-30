import OMAStatements.S_mo_322192

namespace BlowupCounterexample

open MeasureTheory Set Filter Topology OMA.S_mo_322192

noncomputable def twoAtoms : Measure ℝ :=
  (2 : ENNReal)⁻¹ • Measure.dirac 0 + (2 : ENNReal)⁻¹ • Measure.dirac 1

instance : IsProbabilityMeasure twoAtoms where
  measure_univ := by
    simp [twoAtoms]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]

lemma realMeasureZero : twoAtoms.real {0} = 1 / 2 := by
  norm_num [twoAtoms, measureReal_def, Measure.smul_apply, Measure.dirac_apply_of_mem,
    Measure.dirac_apply', measurableSet_singleton, ENNReal.toReal_inv]

lemma blowupMeasure (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    twoAtoms.real (blowup {0} ε) = 1 / 2 := by
  have hm : MeasurableSet (blowup ({0} : Set ℝ) ε) := by
    change MeasurableSet {x : ℝ | Metric.infDist x {0} ≤ ε}
    simp only [Metric.infDist_singleton]
    exact measurableSet_le (continuous_id.dist continuous_const).measurable measurable_const
  have h0 : (0 : ℝ) ∈ blowup {0} ε := by
    simpa [blowup, Metric.infDist_singleton] using hε.le
  have h1 : (1 : ℝ) ∉ blowup {0} ε := by
    simpa [blowup, Metric.infDist_singleton, Real.dist_eq] using hε'.not_ge
  simp only [measureReal_def, twoAtoms, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hm, indicator_of_mem h0, indicator_of_notMem h1, smul_eq_mul,
    mul_zero, add_zero]
  norm_num

end BlowupCounterexample

open MeasureTheory Set Filter Topology OMA.S_mo_322192 BlowupCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322192.main) := by
  intro h
  obtain ⟨δ, hδ, _, p, hp⟩ := h ℝ twoAtoms {0} (measurableSet_singleton 0)
    (by rw [realMeasureZero]; norm_num) (by rw [realMeasureZero]; norm_num)
  have hc : Continuous (fun ε : ℝ ↦ ε * p.eval ε) := continuous_id.mul p.continuous
  have hsmall : ∀ᶠ ε : ℝ in 𝓝 0, ε * p.eval ε < 1 / 2 := by
    apply hc.continuousAt.eventually_lt continuousAt_const
    norm_num
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  let ε := min r (min δ 1) / 2
  have hm : 0 < min r (min δ 1) := lt_min hr (lt_min hδ one_pos)
  have hε : 0 < ε := half_pos hm
  have hεm : ε < min r (min δ 1) := half_lt_self hm
  have hεr := hεm.trans_le (min_le_left _ _)
  have hεδ := hεm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε₁ := hεm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs : ε * p.eval ε < 1 / 2 :=
    hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using hεr)
  have hb := hp ε hε hεδ.le
  rw [blowupMeasure ε hε hε₁] at hb
  linarith
