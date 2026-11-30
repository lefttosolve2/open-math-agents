import OMAStatements.S_mo_386737
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

-- Problem: the Laplace integrand with v^α, α ≤ -1, is not integrable at 0 (MathOverflow 386737)
-- Credit: @yhay81
-- g(v) = (v+1)^ν (2v+1)^k exp(-pv) is continuous with g(0) = 1, so g > 1/2 on (0, δ]; there
-- v^α ≥ v⁻¹, so the integrand dominates v⁻¹/2, which is not integrable on (0, δ].

open MeasureTheory Real in
theorem OMA.solution : type_of% @OMA.S_mo_386737.main := by
  intro ν k α p hα hint
  set g : ℝ → ℝ := fun v => (v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v) with hg
  have hgc : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun v : ℝ => (v + 1) ^ ν) 0 :=
      (continuousAt_id.add continuousAt_const).zpow₀ ν (Or.inl (by norm_num))
    have h2 : ContinuousAt (fun v : ℝ => (2 * v + 1) ^ k) 0 :=
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const).zpow₀ k
        (Or.inl (by norm_num))
    have h3 : ContinuousAt (fun v : ℝ => Real.exp (-p * v)) 0 := by fun_prop
    exact (h1.mul h2).mul h3
  have hg0 : g 0 = 1 := by simp [hg]
  have hev : ∀ᶠ v in nhds (0 : ℝ), 1 / 2 < g v :=
    hgc.eventually (lt_mem_nhds (by rw [hg0]; norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ : ℝ := min (ε / 2) 1 with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hint' : IntegrableOn (fun v : ℝ => (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α *
      Real.exp (-p * v)) (Set.Ioc 0 δ) := hint.mono_set Set.Ioc_subset_Ioi_self
  have hbound : ∀ v ∈ Set.Ioc (0 : ℝ) δ, ‖v⁻¹‖ ≤ 2 * ‖(v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α *
      Real.exp (-p * v)‖ := by
    rintro v ⟨hv0, hvδ⟩
    have hgv : 1 / 2 < g v := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hv0]; linarith)
    have hpow : v⁻¹ ≤ v ^ α := by
      have := zpow_le_zpow_right_of_le_one₀ hv0 (hvδ.trans hδ1) hα
      rwa [zpow_neg_one] at this
    have hvinv : 0 < v⁻¹ := inv_pos.2 hv0
    have e : (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v) = g v * v ^ α := by
      rw [hg]; ring
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hvinv,
      abs_of_pos (mul_pos (by linarith) (lt_of_lt_of_le hvinv hpow))]
    nlinarith
  have hinv : IntegrableOn (fun v : ℝ => v⁻¹) (Set.Ioc 0 δ) := by
    refine Integrable.mono' (hint'.norm.const_mul 2) measurable_inv.aestronglyMeasurable ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc hbound
  have hII : IntervalIntegrable (fun v : ℝ => v⁻¹) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδpos.le).2 hinv
  rw [intervalIntegrable_inv_iff] at hII
  rcases hII with h | h
  · linarith
  · exact h (Set.left_mem_uIcc)
