import OMAStatements.S_mo_378234

open MeasureTheory Filter Topology Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378234.main) := by
  intro H
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℝ
  set U : Set ℝ := ⋃ n : ℕ, Metric.ball (d n) ((1/8) * (1/2)^n) with hU
  set K : Set ℝ := Icc (0:ℝ) 1 \ U with hK
  have hUo : IsOpen U := isOpen_iUnion (fun n => Metric.isOpen_ball)
  have hKc : IsClosed K := isClosed_Icc.sdiff hUo
  have hKm : MeasurableSet K := hKc.measurableSet
  have hsum : Summable (fun n : ℕ => (1/4 : ℝ) * (1/2)^n) :=
    (summable_geometric_two).mul_left _
  have hUm : volume U ≤ ENNReal.ofReal (1/2) := by
    calc volume U ≤ ∑' n : ℕ, volume (Metric.ball (d n) ((1/8) * (1/2)^n)) := measure_iUnion_le _
      _ = ∑' n : ℕ, ENNReal.ofReal ((1/4 : ℝ) * (1/2)^n) := by
          congr 1; ext n; rw [Real.volume_ball]; congr 1; ring
      _ = ENNReal.ofReal (∑' n : ℕ, (1/4 : ℝ) * (1/2)^n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum).symm
      _ = ENNReal.ofReal (1/2) := by
          congr 1
          rw [tsum_mul_left, tsum_geometric_two]; norm_num
  have hKpos : volume K ≠ 0 := by
    intro h0
    have h1 : volume (Icc (0:ℝ) 1) ≤ volume K + volume U := by
      calc volume (Icc (0:ℝ) 1) ≤ volume (K ∪ U) := by
            apply measure_mono
            intro x hx
            by_cases hxU : x ∈ U
            · exact Or.inr hxU
            · exact Or.inl ⟨hx, hxU⟩
        _ ≤ volume K + volume U := measure_union_le _ _
    rw [h0, zero_add, Real.volume_Icc] at h1
    have := h1.trans hUm
    simp at this
  have hint : interior K = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨n, hn⟩ := hd.exists_mem_open Metric.isOpen_ball (Metric.nonempty_ball.mpr hε)
    have hnK : d n ∈ K := interior_subset (hball hn)
    exact hnK.2 (mem_iUnion.mpr ⟨n, Metric.mem_ball_self (by positivity)⟩)
  have hdense : Dense Kᶜ := interior_eq_empty_iff_dense_compl.mp hint
  set f : ℝ → ℝ := K.indicator (fun _ => 1) with hf
  have hKfin : volume K < ⊤ := by
    calc volume K ≤ volume (Icc (0:ℝ) 1) := measure_mono Set.sdiff_subset
      _ < ⊤ := by simp
  have hfL : MemLp f 2 volume := memLp_indicator_const 2 hKm (1:ℝ) (Or.inr hKfin.ne)
  have hfc : ∃ R : ℝ, ∀ᵐ x ∂volume, R ≤ |x| → f x = 0 := by
    refine ⟨2, Filter.Eventually.of_forall fun x hx => ?_⟩
    apply Set.indicator_of_notMem
    intro hxK
    have := hxK.1
    rw [mem_Icc] at this
    rw [le_abs'] at hx
    rcases hx with h | h <;> linarith [this.1, this.2]
  obtain ⟨g, hg, hlim⟩ := H f hfL hfc
  have hg0 : ∀ k x, g k x = 0 := by
    intro k
    have hz : ∀ x ∈ Kᶜ, g k x = 0 := by
      apply hg k Kᶜ hKc.isOpen_compl
      exact Filter.Eventually.of_forall fun x hx => by
        simp [hf, Set.indicator_of_notMem hx]
    have hcont : Continuous (g k) := (g k).continuous
    have : (g k : ℝ → ℝ) = fun _ => 0 := by
      apply hcont.ext_on hdense continuous_const
      intro x hx; exact hz x hx
    intro x; simp [this]
  have hconst : (fun k => eLpNorm (fun x => f x - g k x) 2 volume) =
      fun _ => eLpNorm f 2 volume := by
    ext k; simp [hg0]
  rw [hconst] at hlim
  have h0 : eLpNorm f 2 volume = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [eLpNorm_eq_zero_iff hfL.1 (by norm_num)] at h0
  apply hKpos
  have h3 : ∀ᵐ x ∂volume, x ∉ K := by
    filter_upwards [h0] with x hx
    intro hxK
    simp [hf, hxK] at hx
  rw [ae_iff] at h3
  simpa using h3
