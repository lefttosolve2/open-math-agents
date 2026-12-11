import OMAStatements.S_mo_201004

open OMA.S_mo_201004 in
theorem OMA.solution : type_of% @OMA.S_mo_201004.main := by
  intro n hn X _ _ φ ⟨t1, ht1⟩
  have hcont : Continuous fun t : Fin n → X => |(coll φ t).det| := by
    apply Continuous.abs
    apply Continuous.matrix_det
    exact continuous_pi fun j => continuous_pi fun i => (φ j).continuous.comp (continuous_apply i)
  obtain ⟨t0, -, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨t1, Set.mem_univ _⟩ hcont.continuousOn
  have hle : ∀ t, |(coll φ t).det| ≤ |(coll φ t0).det| := fun t => hmax (Set.mem_univ t)
  have hpos : 0 < |(coll φ t0).det| := lt_of_lt_of_le (abs_pos.mpr ht1) (hle t1)
  refine ⟨t0, abs_pos.mp hpos, ?_⟩
  intro c x
  set M := coll φ t0 with hM
  set v : Fin n → ℝ := fun j => φ j x with hv
  set s : Fin n → ℝ := fun i => spline φ c (t0 i) with hs
  have hcr : ∀ i, |Matrix.cramer M v i| ≤ |M.det| := by
    intro i
    rw [Matrix.cramer_apply]
    have : M.updateCol i v = coll φ (Function.update t0 i x) := by
      ext j k
      simp only [Matrix.updateCol_apply, hM, coll, Matrix.of_apply, Function.update_apply, hv]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [this]; exact hle _
  have hmv := Matrix.mulVec_cramer M v
  have hid : M.det * spline φ c x = ∑ i, Matrix.cramer M v i * s i := by
    have hj : ∀ j, ∑ i, M j i * Matrix.cramer M v i = M.det * φ j x := by
      intro j
      have := congrFun hmv j
      simpa [Matrix.mulVec, dotProduct, hv] using this
    simp only [spline, hs, Finset.mul_sum]
    calc ∑ j, M.det * (c j * φ j x) = ∑ j, c j * ∑ i, M j i * Matrix.cramer M v i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hj]; ring
      _ = _ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [hM, coll, Matrix.of_apply]; ring
  have hb : |M.det| * |spline φ c x| ≤ |M.det| * ((n : ℝ) * ‖s‖) := by
    rw [← abs_mul, hid]
    calc |∑ i, Matrix.cramer M v i * s i| ≤ ∑ i, |Matrix.cramer M v i * s i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, |M.det| * ‖s‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          apply mul_le_mul (hcr i) _ (abs_nonneg _) (abs_nonneg _)
          have := norm_le_pi_norm s i
          simpa [Real.norm_eq_abs] using this
      _ = |M.det| * ((n : ℝ) * ‖s‖) := by
          simp; ring
  exact le_of_mul_le_mul_left hb hpos
