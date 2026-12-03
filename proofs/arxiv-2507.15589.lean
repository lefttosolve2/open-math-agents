import OMAStatements.S_arxiv_2507_15589

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15589.main := by
  intro Ω _ μ _ N X p r hN hr hmeas h01 hp
  set A := {w | r * N ≤ ∑ i, X i w} with hA
  have hSmeas : Measurable (fun w => ∑ i, X i w) := Finset.measurable_sum _ (fun i _ => hmeas i)
  have hAm : MeasurableSet A := measurableSet_le measurable_const hSmeas
  have hXind : ∀ i, X i = Set.indicator {w | X i w = 1} 1 := by
    intro i; funext w
    rcases h01 i w with h | h
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  have hXm : ∀ i, MeasurableSet {w | X i w = 1} := fun i =>
    (hmeas i) (measurableSet_singleton 1)
  have hXint : ∀ i, Integrable (X i) μ := by
    intro i
    refine Integrable.of_bound (hmeas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro w; rcases h01 i w with h | h <;> simp [h]
  have hEX : ∀ i, ∫ w, X i w ∂μ = μ.real {w | X i w = 1} := by
    intro i
    have := integral_indicator_one (μ := μ) (hXm i)
    rw [← hXind i] at this
    exact this
  have hSint : Integrable (fun w => ∑ i, X i w) μ := integrable_finset_sum _ (fun i _ => hXint i)
  have hES : ∫ w, ∑ i, X i w ∂μ = ∑ i, μ.real {w | X i w = 1} := by
    rw [integral_finset_sum _ (fun i _ => hXint i)]
    exact Finset.sum_congr rfl (fun i _ => hEX i)
  have hlow : (N : ℝ) * p ≤ ∫ w, ∑ i, X i w ∂μ := by
    rw [hES]
    calc (N : ℝ) * p = ∑ _i : Fin N, p := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hp i)
  have hSle : ∀ w, ∑ i, X i w ≤ N := by
    intro w
    calc ∑ i, X i w ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => by rcases h01 i w with h | h <;> simp [h])
      _ = N := by simp
  have hpt : ∀ w, ∑ i, X i w ≤ (N : ℝ) * A.indicator 1 w + r * N := by
    intro w
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw]
      have := hSle w
      have : 0 ≤ r * N := by positivity
      simp; linarith
    · rw [Set.indicator_of_notMem hw]
      simp only [hA, Set.mem_ofPred_eq, not_le] at hw
      simp; linarith
  have hup : ∫ w, ∑ i, X i w ∂μ ≤ (N : ℝ) * μ.real A + r * N := by
    have hint2 : Integrable (fun w => (N : ℝ) * A.indicator 1 w + r * N) μ :=
      ((integrable_indicator_iff hAm).2 (integrable_const 1).integrableOn |>.const_mul _).add
        (integrable_const _)
    calc ∫ w, ∑ i, X i w ∂μ ≤ ∫ w, ((N : ℝ) * A.indicator 1 w + r * N) ∂μ :=
          integral_mono hSint hint2 hpt
      _ = (N : ℝ) * μ.real A + r * N := by
          rw [integral_add ((integrable_indicator_iff hAm).2 (integrable_const 1).integrableOn
            |>.const_mul _) (integrable_const _), integral_const_mul, integral_indicator_one hAm,
            integral_const]
          simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have : (N : ℝ) * p ≤ (N : ℝ) * (μ.real A + r) := by nlinarith
  have := le_of_mul_le_mul_left this hNpos
  linarith
