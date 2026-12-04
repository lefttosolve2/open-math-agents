import OMAStatements.S_arxiv_2507_15589

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15589.main := by
  intro Ω _ μ _ N X p r hN hr hm h01 hp
  have hXind : ∀ i, X i = {w | X i w = 1}.indicator (fun _ => (1 : ℝ)) := by
    intro i
    funext w
    rcases h01 i w with h | h <;> simp [Set.indicator, h]
  have hms : ∀ i, MeasurableSet {w | X i w = 1} := fun i => hm i (measurableSet_singleton 1)
  have hint : ∀ i, Integrable (X i) μ := by
    intro i
    rw [hXind i]
    exact (integrable_const (1 : ℝ)).indicator (hms i)
  have hE : ∀ i, ∫ w, X i w ∂μ = μ.real {w | X i w = 1} := by
    intro i
    conv_lhs => rw [hXind i]
    rw [integral_indicator (hms i)]
    simp
  set A := {w | r * N ≤ ∑ i, X i w} with hAdef
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _ => hm i))
  have hS : ∫ w, ∑ i, X i w ∂μ = ∑ i, μ.real {w | X i w = 1} := by
    rw [integral_finset_sum _ (fun i _ => hint i)]
    simp only [hE]
  have hlow : (N : ℝ) * p ≤ ∑ i, μ.real {w | X i w = 1} := by
    calc (N : ℝ) * p = ∑ _i : Fin N, p := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hp i)
  have hX1 : ∀ i w, X i w ≤ 1 := by
    intro i w
    rcases h01 i w with h | h <;> simp [h]
  have hpt : ∀ w, ∑ i, X i w ≤ r * N + N * A.indicator (fun _ => (1 : ℝ)) w := by
    intro w
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw]
      have : ∑ i, X i w ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hX1 i w)
      simp at this
      have : 0 ≤ r * N := by positivity
      linarith
    · rw [Set.indicator_of_notMem hw]
      have : ¬ (r * N ≤ ∑ i, X i w) := hw
      push_neg at this
      linarith
  have hrhs : Integrable (fun w => r * N + N * A.indicator (fun _ => (1 : ℝ)) w) μ :=
    (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hA).const_mul _)
  have hup := integral_mono (integrable_finset_sum _ (fun i _ => hint i)) hrhs hpt
  rw [hS, integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hA).const_mul _),
    integral_const, integral_const_mul, integral_indicator hA] at hup
  simp at hup
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have key : (N : ℝ) * p ≤ (N : ℝ) * (r + μ.real A) := by nlinarith
  have := le_of_mul_le_mul_left key hNpos
  linarith
