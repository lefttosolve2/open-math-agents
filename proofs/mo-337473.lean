import OMAStatements.S_mo_337473

open OMA.S_mo_337473

open MeasureTheory Set Filter Topology TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_337473.main := by
  intro Ω _ μ _ X hmeas _ hpath
  let T := Set.Icc (0 : ℝ) 1
  let S (n : ℕ) : Set Ω := ⋂ i : ℕ, {ω | ‖X (denseSeq T i) ω‖ ≤ n}
  have measS (n : ℕ) : MeasurableSet (S n) :=
    MeasurableSet.iInter fun i => measurableSet_le (hmeas _).norm measurable_const
  have full : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, S n := by
    filter_upwards [hpath] with ω hω
    obtain ⟨C, hC⟩ := (isCompact_range hω).isBounded.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_ge C
    exact mem_iUnion.mpr ⟨n, mem_iInter.mpr fun i => (hC _ ⟨_, rfl⟩).trans hn⟩
  obtain ⟨n, hn⟩ : ∃ n, μ (S n) ≠ 0 := by
    by_contra! hn
    have zero := measure_iUnion_null hn
    have one : μ (⋃ n, S n) = 1 := by
      exact (measure_congr (ae_eq_univ.mpr full)).trans measure_univ
    exact zero_ne_one (zero.symm.trans one)
  refine ⟨S n, measS n, hn, Continuous.div_const ?_ _⟩
  have paths := ae_restrict_of_ae (s := S n) hpath
  apply continuous_of_dominated (bound := fun _ => (n : ℝ))
  · intro t
    exact (hmeas t).aestronglyMeasurable
  · intro t
    filter_upwards [paths, ae_restrict_mem (μ := μ) (measS n)] with ω hω hm
    have hb : ∀ i : ℕ, ‖X (denseSeq T i) ω‖ ≤ n :=
      (Set.mem_iInter (s := fun i : ℕ => {w : Ω | ‖X (denseSeq T i) w‖ ≤ n})).mp hm
    exact (denseRange_denseSeq T).induction_on t
      (isClosed_le hω.norm continuous_const) hb
  · exact integrable_const _
  · exact paths
