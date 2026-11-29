import OMAStatements.S_mo_373723

-- Credit: @Oceanswave
/-! Direct refutation of `mo-373723`: on `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, the normalized Lebesgue
measures on the open balls `B(0, 1)` and `B(0, 2)` are distinct absolutely continuous probability
measures, yet both assign expectation `0` to `x ↦ tanh ⟪x, z⟫` by oddness of `tanh` and symmetry. -/

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373723.main) := by
  intro h
  let E := EuclideanSpace ℝ (Fin 1)
  let μ (r : ℝ) : Measure E :=
    (volume (Metric.ball (0 : E) r))⁻¹ • volume.restrict (Metric.ball (0 : E) r)
  have hprob : ∀ r > 0, IsProbabilityMeasure (μ r) := fun r hr => by
    refine ⟨?_⟩
    have hpos : volume (Metric.ball (0 : E) r) ≠ 0 :=
      (Metric.measure_ball_pos (volume : Measure E) 0 hr).ne'
    have hlt : volume (Metric.ball (0 : E) r) ≠ ⊤ := measure_ball_lt_top.ne
    dsimp only [μ]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hpos hlt]
  have hac : ∀ r : ℝ, μ r ≪ volume := fun _ =>
    Measure.smul_absolutelyContinuous.trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hint : ∀ (r : ℝ) (z : E), ∫ x, Real.tanh (inner ℝ x z) ∂(μ r) = 0 := fun r z => by
    dsimp only [μ]
    rw [integral_smul_measure, ← integral_indicator measurableSet_ball]
    let g : E → ℝ := (Metric.ball (0 : E) r).indicator fun x => Real.tanh (inner ℝ x z)
    have hodd : ∀ x : E, g (-x) = -g x := fun x => by
      have hmem : -x ∈ Metric.ball (0 : E) r ↔ x ∈ Metric.ball (0 : E) r := by
        simp only [Metric.mem_ball, dist_zero_right, norm_neg]
      by_cases hx : x ∈ Metric.ball (0 : E) r
      · dsimp only [g]
        rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx, inner_neg_left,
          Real.tanh_neg]
      · dsimp only [g]
        rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx, neg_zero]
    have hsym : ∫ x, g x ∂volume = 0 := by
      have h1 : ∫ x, g (-x) ∂volume = ∫ x, g x ∂volume := integral_neg_eq_self g volume
      have h2 : ∫ x, g (-x) ∂volume = - ∫ x, g x ∂volume := by
        simp_rw [hodd]
        exact integral_neg g
      linarith
    change _ • (∫ x, g x ∂volume) = 0
    rw [hsym, smul_zero]
  have heq : μ 1 = μ 2 :=
    h 1 (μ 1) (μ 2) (hprob 1 zero_lt_one) (hprob 2 (by norm_num)) (hac 1) (hac 2) fun z => by
      rw [hint 1 z, hint 2 z]
  let S : Set E := (Metric.ball (0 : E) 1)ᶜ
  have hS : MeasurableSet S := measurableSet_ball.compl
  have h1 : μ 1 S = 0 := by
    dsimp only [μ]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS]
    dsimp only [S]
    rw [Set.compl_inter_self, measure_empty, mul_zero]
  have h2 : 0 < μ 2 S := by
    let a : E := WithLp.toLp 2 (fun _ : Fin 1 => (3 / 2 : ℝ))
    have ha_norm : ‖a‖ = 3 / 2 := by
      have hsq : ‖a‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [a]
        rw [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_one]
        simp only [Pi.star_apply, star_trivial]
        norm_num
      have hnn : 0 ≤ ‖a‖ := norm_nonneg a
      nlinarith
    have hsub : Metric.ball a (1 / 4) ⊆ S ∩ Metric.ball (0 : E) 2 := by
      intro x hx
      rw [Metric.mem_ball] at hx
      have htri1 : dist (0 : E) a ≤ dist (0 : E) x + dist x a := dist_triangle 0 x a
      have htri2 : dist (0 : E) x ≤ dist (0 : E) a + dist a x := dist_triangle 0 a x
      simp only [dist_zero_left, ha_norm] at htri1 htri2
      rw [dist_comm a x] at htri2
      refine ⟨?_, ?_⟩
      · simp only [S, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
        linarith
      · rw [Metric.mem_ball, dist_zero_right]
        linarith
    have hpos_ball : 0 < volume (Metric.ball a (1 / 4)) :=
      Metric.measure_ball_pos (volume : Measure E) a (by norm_num)
    have hpos_inter : 0 < volume (S ∩ Metric.ball (0 : E) 2) :=
      hpos_ball.trans_le (measure_mono hsub)
    have hinv_pos : 0 < (volume (Metric.ball (0 : E) 2))⁻¹ :=
      ENNReal.inv_pos.mpr measure_ball_lt_top.ne
    dsimp only [μ]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS]
    exact ENNReal.mul_pos hinv_pos.ne' hpos_inter.ne'
  rw [heq] at h1
  exact h2.ne' h1
