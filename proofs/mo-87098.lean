import OMAStatements.S_mo_87098

open MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_87098.main := by
  intro Ω _ μ _ X hMeas hLaw hPaths
  let A : ℕ → Set Ω := fun n => (fun ω => X ω ((n : ℝ) + 1)) ⁻¹' {0}
  have hA (n : ℕ) : μ (A n) = 0 := by
    have ht : 0 < (n : ℝ) + 1 := by positivity
    change μ ((fun ω => X ω ((n : ℝ) + 1)) ⁻¹' {0}) = 0
    rw [← Measure.map_apply (hMeas _ ht) (measurableSet_singleton (0 : ℝ)), hLaw _ ht]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton (0 : ℝ))
  have hNull : μ (⋃ n, A n) = 0 := measure_iUnion_null hA
  have hOutside : ∀ᵐ ω ∂μ, ω ∉ ⋃ n, A n := by
    apply ae_iff.mpr
    simpa only [not_not, setOf_mem_eq] using hNull
  have hInside : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, A n := hPaths.mono fun ω hω => by
    have hc : IsCompact (closure (Function.support (X ω))) := hω.2
    obtain ⟨r, hr⟩ := hc.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt r
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    change X ω ((n : ℝ) + 1) = 0
    by_contra h
    have hmem : (n : ℝ) + 1 ∈ Function.support (X ω) := h
    have hle := hr (subset_closure hmem)
    linarith
  have hFalse : ∀ᵐ ω ∂μ, False := (hInside.and hOutside).mono fun ω h => h.2 h.1
  exact hFalse.exists.elim fun _ h => h
