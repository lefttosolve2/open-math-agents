import OMAStatements.S_mo_359177

open OMA.S_mo_359177 NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_359177.main := by
  have sd {A : Type} [MetricSpace A] (x y : WithLp 1 (ℝ × A)) :
      dist x y = |x.fst - y.fst| + dist x.snd y.snd := by
    rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]; simp [Real.dist_eq]
  refine ⟨⟨WithLp 1 (ℝ × ℤ), inferInstance, inferInstance, ?_, ?_⟩,
    ⟨ℝ≥0, inferInstance, inferInstance, ?_, ?_⟩⟩
  · intro x y r _ h
    let t := r - dist x y
    refine ⟨WithLp.toLp 1 (y.fst + if x.fst ≤ y.fst then t else -t, y.snd), ?_⟩
    have he := sd x y; simp [sd]
    split_ifs with hxy
    · rw [abs_of_nonneg (show 0 ≤ t by linarith), abs_of_nonpos (sub_nonpos.2 hxy),
        abs_of_nonpos (show x.fst - (y.fst + t) ≤ 0 by linarith)]
      rw [abs_of_nonpos (sub_nonpos.2 hxy)] at he; exact ⟨by linarith, by linarith⟩
    · rw [abs_neg, abs_of_nonneg (show 0 ≤ t by linarith),
        abs_of_nonneg (show 0 ≤ x.fst - y.fst by linarith),
        abs_of_nonneg (show 0 ≤ x.fst - (y.fst + -t) by linarith)]
      rw [abs_of_nonneg (by linarith)] at he; exact ⟨by linarith, by linarith⟩
  · intro h
    obtain ⟨z, hzx, hzy, hz⟩ := h (WithLp.toLp 1 (0, 0)) (WithLp.toLp 1 (0, 1)) (by simp)
    simp [sd, Int.dist_eq] at hz
    rcases le_or_gt z.snd 0 with hs | hs
    · have : (z.snd : ℝ) ≤ 0 := by exact_mod_cast hs
      rw [abs_of_nonpos this, abs_of_nonpos (show (z.snd : ℝ) - 1 ≤ 0 by linarith)] at hz
      exact hzx (WithLp.ofLp_injective 1 (Prod.ext (abs_eq_zero.1 (show |z.fst| = 0 by linarith [abs_nonneg z.fst]))
        (by exact_mod_cast (by linarith [abs_nonneg z.fst] : (z.snd : ℝ) = 0))))
    · have : (1 : ℝ) ≤ z.snd := by exact_mod_cast (by omega : 1 ≤ z.snd)
      rw [abs_of_nonneg (show 0 ≤ (z.snd : ℝ) by linarith),
        abs_of_nonneg (show 0 ≤ (z.snd : ℝ) - 1 by linarith)] at hz
      exact hzy (WithLp.ofLp_injective 1 (Prod.ext (abs_eq_zero.1 (show |z.fst| = 0 by linarith [abs_nonneg z.fst]))
        (by exact_mod_cast (by linarith [abs_nonneg z.fst] : (z.snd : ℝ) = 1))))
  · intro x y hxy
    refine ⟨(x + y) / 2, fun h => hxy ?_, fun h => hxy ?_, ?_⟩
    · ext; have := congrArg NNReal.toReal h; simp at this; linarith
    · ext; have := congrArg NNReal.toReal h; simp at this; linarith
    · simp only [NNReal.dist_eq, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
      rcases le_total (x : ℝ) y with h | h
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · intro h
    obtain ⟨z, hz1, hz2⟩ := h 1 0 2 (by norm_num) (by simp [NNReal.dist_eq])
    simp only [NNReal.dist_eq, NNReal.coe_one, NNReal.coe_zero, sub_zero, zero_sub,
      abs_one, abs_neg, abs_of_nonneg (NNReal.coe_nonneg z)] at hz1 hz2
    rw [show (z : ℝ) = 1 by linarith] at hz2; norm_num at hz2
