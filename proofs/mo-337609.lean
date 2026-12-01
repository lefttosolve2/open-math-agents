import OMAStatements.S_mo_337609

open MeasureTheory Set TopologicalSpace

private abbrev X := Σ _ : ℝ, ℝ
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

private theorem counterexample : ∃ (μ : Measure X),
    IsLocallyFiniteMeasure μ ∧ ¬ μ.OuterRegular := by
  let e : ℝ → ℝ → X := Sigma.mk
  have he (i : ℝ) : Continuous (e i) := continuous_sigmaMk
  let μ : Measure X := Measure.sum fun i : ℝ => Measure.map (e i) volume
  have hμ (A : Set X) (hA : MeasurableSet A) :
      μ A = ∑' i : ℝ, (volume : Measure ℝ) (e i ⁻¹' A) := by
    change (Measure.sum _) A = _
    rw [Measure.sum_apply _ hA]
    congr 1
    funext i
    exact Measure.map_apply (he i).measurable hA
  refine ⟨μ, ⟨?_⟩, ?_⟩
  · rintro ⟨i, x⟩
    let I := Ioo (x - 1) (x + 1)
    let U := e i '' I
    have hU : IsOpen U := isOpenMap_sigmaMk _ isOpen_Ioo
    have hx : x ∈ I := ⟨by linarith, by linarith⟩
    refine ⟨U, hU.mem_nhds ⟨x, hx, rfl⟩, ?_⟩
    rw [hμ _ hU.measurableSet, tsum_eq_single i]
    · have hpre : e i ⁻¹' U = I := by
        ext y
        simp [U, e]
      rw [hpre, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    · intro j hj
      have hpre : e j ⁻¹' U = ∅ := by
        ext y
        simp [U, e, Ne.symm hj]
      rw [hpre, measure_empty]
  · intro h
    let A : Set X := {p | p.2 = 0}
    have hpre (i : ℝ) : e i ⁻¹' A = {0} := by ext y; rfl
    have hA : IsClosed A := isClosed_sigma_iff.mpr fun i => by
      rw [show Sigma.mk i ⁻¹' A = e i ⁻¹' A from rfl, hpre]
      exact isClosed_singleton
    have hz : μ A = 0 := by
      rw [hμ _ hA.measurableSet]
      simp [hpre]
    have hinf : μ A < ⊤ := by simp [hz]
    have hex := @Measure.OuterRegular.outerRegular _ _ _ μ h A hA.measurableSet ⊤ hinf
    obtain ⟨U, hAU, hU, hlt⟩ := hex
    rw [hμ _ hU.measurableSet] at hlt
    have hc := Summable.countable_support_ennreal hlt.ne
    apply Set.not_countable_univ (α := ℝ)
    refine hc.mono ?_
    intro i _
    exact ((hU.preimage (he i)).measure_pos volume ⟨0, hAU (show e i 0 ∈ A from rfl)⟩).ne'

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337609.main) := by
  intro h
  obtain ⟨μ, hfin, hn⟩ := counterexample
  letI : MetricSpace X := metrizableSpaceMetric X
  letI : IsLocallyFiniteMeasure μ := hfin
  exact hn (h X μ).1
