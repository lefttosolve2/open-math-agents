import OMAStatements.S_mo_357487

-- Credit: @Oceanswave
/-! Direct refutation of `mo-357487`: minimizing `f(p, x) = p * x 0` under the convex constraint
`g(p, x) = |x 0| - 1 ≤ 0` (`x 0 ∈ [-1, 1]`) has unique minimizer `x 0 = -1` for `p > 0` and
`x 0 = 1` for `p < 0`, so no continuous selection of minimizers exists. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357487.main) := by
  intro h
  let f : ℝ → (Fin 1 → ℝ) → ℝ := fun p x => p * x 0
  let g : ℝ → (Fin 1 → ℝ) → ℝ := fun _ x => |x 0| - 1
  have hf_cont : Continuous (fun q : ℝ × (Fin 1 → ℝ) => f q.1 q.2) :=
    continuous_fst.mul ((continuous_apply 0).comp continuous_snd)
  have hg_cont : Continuous (fun q : ℝ × (Fin 1 → ℝ) => g q.1 q.2) :=
    ((continuous_apply 0).comp continuous_snd).abs.sub continuous_const
  have hf_conv : ∀ p, ConvexOn ℝ Set.univ (f p) := fun p =>
    ⟨convex_univ, fun x _ y _ a b _ _ _ => by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_of_eq (by ring)⟩
  have hg_conv : ∀ p, ConvexOn ℝ Set.univ (g p) := fun _ =>
    ⟨convex_univ, fun x _ y _ a b ha hb hab => by
      simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      calc |a * x 0 + b * y 0| - 1
          ≤ a * |x 0| + b * |y 0| - 1 := sub_le_sub_right h1 1
        _ = a * |x 0| + b * |y 0| - (a + b) := by rw [hab]
        _ = a * (|x 0| - 1) + b * (|y 0| - 1) := by ring⟩
  have hex : ∀ p, ∃ x, g p x ≤ 0 ∧ ∀ y, g p y ≤ 0 → f p x ≤ f p y := fun p => by
    by_cases hp : 0 ≤ p
    · refine ⟨fun _ => -1, by dsimp only [g]; norm_num, fun y hy => ?_⟩
      have hy' : -1 ≤ y 0 := (abs_le.mp (by dsimp only [g] at hy; linarith)).1
      dsimp only [f]
      nlinarith
    · refine ⟨fun _ => 1, by dsimp only [g]; norm_num, fun y hy => ?_⟩
      have hy' : y 0 ≤ 1 := (abs_le.mp (by dsimp only [g] at hy; linarith)).2
      dsimp only [f]
      nlinarith
  obtain ⟨xs, hxs_cont, hxs_opt⟩ := h 1 f g hf_cont hg_cont hf_conv hg_conv hex
  let φ : ℝ → ℝ := fun p => xs p 0
  have hφ_cont : Continuous φ := (continuous_apply 0).comp hxs_cont
  have hpos : ∀ p > 0, φ p = -1 := fun p hp => by
    have hfeas : -1 ≤ φ p := by
      have h0 : |φ p| - 1 ≤ 0 := (hxs_opt p).1
      exact (abs_le.mp (by linarith)).1
    have hle : p * φ p ≤ p * (-1) := (hxs_opt p).2 (fun _ => -1) (by dsimp only [g]; norm_num)
    have hle' : φ p ≤ -1 := le_of_mul_le_mul_left hle hp
    linarith
  have hneg : ∀ p < 0, φ p = 1 := fun p hp => by
    have hfeas : φ p ≤ 1 := by
      have h0 : |φ p| - 1 ≤ 0 := (hxs_opt p).1
      exact (abs_le.mp (by linarith)).2
    have hle : p * φ p ≤ p * 1 := (hxs_opt p).2 (fun _ => 1) (by dsimp only [g]; norm_num)
    have hle' : 1 ≤ φ p := le_of_mul_le_mul_left (by linarith : (-p) * 1 ≤ (-p) * φ p) (by linarith)
    linarith
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt 1 zero_lt_one
  have h1 : dist (φ (δ / 2)) (φ 0) < 1 :=
    hclose (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have h2 : dist (φ (-(δ / 2))) (φ 0) < 1 :=
    hclose (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  rw [hpos (δ / 2) (by linarith), Real.dist_eq] at h1
  rw [hneg (-(δ / 2)) (by linarith), Real.dist_eq] at h2
  have h1' := abs_lt.mp h1
  have h2' := abs_lt.mp h2
  linarith
