import OMAReductions.R_Kakeya_kakeya_3d_R1

-- Step Kakeya.kakeya_3d.R1.H1: hypothesis H1 of reduction Kakeya.kakeya_3d.R1
-- Credit: @xor2k

open MeasureTheory Metric
open scoped ENNReal

theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1.H1 := by
  intro S hS
  let E : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun R =>
    {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1 ∧
      ∃ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
        affineSegment ℝ a (a + v) ⊆ S}
  have hcover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ ⋃ R : ℕ, E R := by
    intro v hv
    rw [Metric.mem_sphere, dist_zero_right] at hv
    obtain ⟨a, ha⟩ := hS v hv
    refine Set.mem_iUnion.mpr ⟨⌈‖a‖⌉₊, hv, a, ?_, ha⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Nat.le_ceil ‖a‖
  let π : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun v => (v 0, v 1)
  have hlip : LipschitzWith 1 π := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    simp only [NNReal.coe_one, one_mul, Prod.dist_eq, π]
    refine max_le ?_ ?_
    · calc dist (v 0) (w 0) = ‖(v - w) 0‖ := by rw [Real.dist_eq, PiLp.sub_apply, Real.norm_eq_abs]
        _ ≤ ‖v - w‖ := PiLp.norm_apply_le (v - w) (0 : Fin 3)
        _ = dist v w := (dist_eq_norm v w).symm
    · calc dist (v 1) (w 1) = ‖(v - w) 1‖ := by rw [Real.dist_eq, PiLp.sub_apply, Real.norm_eq_abs]
        _ ≤ ‖v - w‖ := PiLp.norm_apply_le (v - w) (1 : Fin 3)
        _ = dist v w := (dist_eq_norm v w).symm
  let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)
  have hQ_sub : Q ⊆ π '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have hrem : 0 ≤ 1 - x ^ 2 - y ^ 2 := by nlinarith
    let v : EuclideanSpace ℝ (Fin 3) :=
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, Real.sqrt (1 - x ^ 2 - y ^ 2)]
    refine ⟨v, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, v, WithLp.equiv_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
        rw [Real.sq_sqrt hrem]
        ring
      have hnn : 0 ≤ ‖v‖ := norm_nonneg v
      nlinarith
    · simp [π, v]
  have hQ_pos : 0 < MeasureTheory.Measure.hausdorffMeasure (2 : ℝ) Q := by
    rw [MeasureTheory.hausdorffMeasure_prod_real]
    simp only [Q, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
    positivity
  have hsphere_pos : 0 < MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have h1 : MeasureTheory.Measure.hausdorffMeasure (2 : ℝ) Q ≤
        MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
          (π '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      measure_mono hQ_sub
    have h2 : MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
        (π '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≤
        MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      simpa using hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    exact lt_of_lt_of_le hQ_pos (h1.trans h2)
  by_contra hall
  push Not at hall
  have hnull : ∀ R : ℕ, MeasureTheory.Measure.hausdorffMeasure (2 : ℝ) (E R) = 0 :=
    fun R => le_antisymm (hall R) zero_le'
  have hunion : MeasureTheory.Measure.hausdorffMeasure (2 : ℝ) (⋃ R : ℕ, E R) = 0 :=
    measure_iUnion_null hnull
  have hzero : MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 :=
    measure_mono_null hcover hunion
  exact hsphere_pos.ne' hzero
