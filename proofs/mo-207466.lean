import OMAStatements.S_mo_207466

theorem OMA.solution : type_of% @OMA.S_mo_207466.main := by
  refine ⟨Set.Ioi (0 : ℝ), id, contDiff_id, rfl, fun x _ => by simp, ?_, ?_⟩
  · -- Homeomorphism (0, ∞) ≃ₜ ball 0 1 = (-1, 1) via x ↦ (x - 1) / (x + 1)
    let toFun : Set.Ioi (0 : ℝ) → Metric.ball (0 : ℝ) 1 := fun x =>
      ⟨(x.val - 1) / (x.val + 1), by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        have hx : 0 < x.val := x.property
        have hpos : 0 < x.val + 1 := by linarith
        constructor
        · rw [lt_div_iff₀ hpos]; linarith
        · rw [div_lt_iff₀ hpos]; linarith⟩
    let invFun : Metric.ball (0 : ℝ) 1 → Set.Ioi (0 : ℝ) := fun y =>
      ⟨(1 + y.val) / (1 - y.val), by
        have hy : |y.val| < 1 := by
          have h := y.property
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h
          exact h
        have hy1 : -1 < y.val := (abs_lt.mp hy).1
        have hy2 : y.val < 1 := (abs_lt.mp hy).2
        change 0 < (1 + y.val) / (1 - y.val)
        exact div_pos (by linarith) (by linarith)⟩
    refine ⟨{
      toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        apply Subtype.ext
        have hx : 0 < x.val := x.property
        dsimp [toFun, invFun]
        field_simp [show x.val + 1 ≠ 0 by linarith]
        ring
      right_inv := fun y => by
        apply Subtype.ext
        have hy : |y.val| < 1 := by
          have := y.property
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at this
          exact this
        have hy2 : y.val < 1 := (abs_lt.mp hy).2
        dsimp [toFun, invFun]
        field_simp [show 1 - y.val ≠ 0 by linarith]
        ring
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine (continuous_subtype_val.sub continuous_const).div
          (continuous_subtype_val.add continuous_const) fun x => by
            have hx : 0 < x.val := x.property
            linarith
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine (continuous_const.add continuous_subtype_val).div
          (continuous_const.sub continuous_subtype_val) fun y => by
            have hy : |y.val| < 1 := by
              have h := y.property
              rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h
              exact h
            have hy2 : y.val < 1 := (abs_lt.mp hy).2
            linarith
    }⟩
  · rintro ⟨f, K, hK, -, hlip⟩
    let x : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
    let y : Set.Ioi (0 : ℝ) := ⟨2 * K + 2, by change 0 < 2 * K + 2; linarith⟩
    have h1 := (hlip x y).1
    have hdist_xy : dist x y = 2 * K + 1 := by
      change dist (1 : ℝ) (2 * K + 2) = 2 * K + 1
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      ring
    have hdist_f : dist (f x) (f y) < 2 := by
      have hx : dist (f x).val (0 : ℝ) < 1 := (f x).property
      have hy : dist (f y).val (0 : ℝ) < 1 := (f y).property
      calc dist (f x) (f y) = dist (f x).val (f y).val := rfl
        _ ≤ dist (f x).val 0 + dist 0 (f y).val := dist_triangle _ _ _
        _ = dist (f x).val 0 + dist (f y).val 0 := by rw [dist_comm 0 _]
        _ < 1 + 1 := add_lt_add hx hy
        _ = 2 := by norm_num
    nlinarith
