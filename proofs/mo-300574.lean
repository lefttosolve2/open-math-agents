import OMAStatements.S_mo_300574
import Mathlib

/- Counterexample: A = B = a conull set of points whose Cesaro averages converge (strong law). -/

open MeasureTheory ProbabilityTheory Filter Topology Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300574.main) := by
  intro hmain
  set μ := OMA.S_mo_300574.cubeMeasure with hμ
  have : IsProbabilityMeasure μ := by
    rw [hμ, OMA.S_mo_300574.cubeMeasure]; infer_instance
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i x => x i
  have hmp : ∀ i, MeasurePreserving (X i) μ OMA.S_mo_300574.unif := fun i =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => OMA.S_mo_300574.unif) i
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => OMA.S_mo_300574.unif) (X := fun _ => id)
      (fun _ => measurable_id)
  have hint : Integrable (X 0) μ := by
    have h1 : Integrable (fun y : ℝ => y) OMA.S_mo_300574.unif := by
      rw [OMA.S_mo_300574.unif]
      exact continuous_id.integrableOn_Icc (μ := (volume : Measure ℝ))
    exact (hmp 0).integrable_comp_of_integrable h1
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
    ⟨(hmp i).measurable.aemeasurable, (hmp 0).measurable.aemeasurable,
      by rw [(hmp i).map_eq, (hmp 0).map_eq]⟩
  have hslln := strong_law_ae_real X hint
    (fun i j hij => hind.indepFun hij) hident
  set L := μ[X 0]
  have hbd : ∀ᵐ x ∂μ, ∀ n, |x n| ≤ 1/2 := by
    rw [ae_all_iff]
    intro n
    have h2 : ∀ᵐ y ∂OMA.S_mo_300574.unif, |y| ≤ 1/2 := by
      rw [OMA.S_mo_300574.unif]
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [abs_le]; exact ⟨by linarith [hy.1], hy.2⟩
    exact (hmp n).quasiMeasurePreserving.ae h2
  let G : Set (ℕ → ℝ) := {x | (∀ n, |x n| ≤ 1/2) ∧
    Tendsto (fun n : ℕ => (∑ i ∈ range n, x i) / n) atTop (𝓝 L)}
  have hG : μ Gᶜ = 0 := by
    have : ∀ᵐ x ∂μ, x ∈ G := by
      filter_upwards [hbd, hslln] with x h1 h2
      exact ⟨h1, h2⟩
    exact ae_iff.mp this
  let M := toMeasurable μ Gᶜ
  have hM : μ M = 0 := by rw [measure_toMeasurable]; exact hG
  have hAG : Mᶜ ⊆ G := by
    intro x hx
    by_contra h
    exact hx (subset_toMeasurable μ Gᶜ h)
  have hApos : 0 < μ Mᶜ := by
    have h1 : μ Set.univ ≤ μ M + μ Mᶜ := by
      rw [← Set.union_compl_self M]; exact measure_union_le _ _
    rw [measure_univ, hM, zero_add] at h1
    exact lt_of_lt_of_le one_pos h1
  have hAmeas : MeasurableSet Mᶜ := (measurableSet_toMeasurable μ _).compl
  have hAc : Mᶜ ⊆ OMA.S_mo_300574.cube (1/2) := fun x hx => (hAG hx).1
  obtain ⟨s, -, ε, hε, h⟩ := hmain Mᶜ Mᶜ hAmeas hAmeas hAc hAc hApos hApos
  have hu1 : (fun _ : ℕ => (1:ℝ)) ∈ OMA.S_mo_300574.cube 1 := fun n => by simp
  have hu2 : (fun _ : ℕ => (-1:ℝ)) ∈ OMA.S_mo_300574.cube 1 := fun n => by simp
  obtain ⟨a1, ha1, b1, hb1, e1⟩ := h _ hu1
  obtain ⟨a2, ha2, b2, hb2, e2⟩ := h _ hu2
  have t := (((hAG ha1).2.add (hAG hb1).2).sub ((hAG ha2).2.add (hAG hb2).2))
  simp only [sub_self] at t
  have key : ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ range n, a1 i) / n + (∑ i ∈ range n, b1 i) / n -
        ((∑ i ∈ range n, a2 i) / n + (∑ i ∈ range n, b2 i) / n) = 2 * ε := by
    intro n hn
    have hn' : (n:ℝ) ≠ 0 := by positivity
    have hc : ∀ i, a1 i + b1 i - (a2 i + b2 i) = 2 * ε := by
      intro i
      have q1 := congrFun e1 i
      have q2 := congrFun e2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at q1 q2
      linarith
    rw [← add_div, ← add_div, ← sub_div, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_sub_distrib]
    simp only [hc, sum_const, card_range, nsmul_eq_mul]
    field_simp
  have t2 : Tendsto (fun n : ℕ =>
      (∑ i ∈ range n, a1 i) / n + (∑ i ∈ range n, b1 i) / n -
        ((∑ i ∈ range n, a2 i) / n + (∑ i ∈ range n, b2 i) / n)) atTop (𝓝 (2 * ε)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (key n hn).symm
  have := tendsto_nhds_unique t2 t
  linarith
