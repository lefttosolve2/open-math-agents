import OMAStatements.S_mo_357487

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357487.main) := by
  intro h
  let f (p : ℝ) (x : Fin 1 → ℝ) := p * x 0
  let g (_ : ℝ) (x : Fin 1 → ℝ) := |x 0| - 1
  have hf : Continuous (fun q : ℝ × (Fin 1 → ℝ) => f q.1 q.2) := by
    unfold f
    fun_prop
  have hg : Continuous (fun q : ℝ × (Fin 1 → ℝ) => g q.1 q.2) := by
    unfold g
    fun_prop
  have hcf (p : ℝ) : ConvexOn ℝ Set.univ (f p) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    change p * (a * x 0 + b * y 0) ≤ a * (p * x 0) + b * (p * y 0)
    ring_nf
    rfl
  have hcg (p : ℝ) : ConvexOn ℝ Set.univ (g p) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    change |a * x 0 + b * y 0| - 1 ≤ a * (|x 0| - 1) + b * (|y 0| - 1)
    have htri := abs_add_le (a * x 0) (b * y 0)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    linarith
  have hmin (p : ℝ) : ∃ x, g p x ≤ 0 ∧ ∀ y, g p y ≤ 0 → f p x ≤ f p y := by
    by_cases hp : 0 ≤ p
    · refine ⟨fun _ => -1, by norm_num [g], ?_⟩
      intro y hy
      have hy' : |y 0| ≤ 1 := by dsimp [g] at hy; linarith
      exact mul_le_mul_of_nonneg_left (abs_le.mp hy').1 hp
    · refine ⟨fun _ => 1, by norm_num [g], ?_⟩
      intro y hy
      have hy' : |y 0| ≤ 1 := by dsimp [g] at hy; linarith
      exact mul_le_mul_of_nonpos_left (abs_le.mp hy').2 (le_of_not_ge hp)
  obtain ⟨xs, hxs, hopt⟩ := h 1 f g hf hg hcf hcg hmin
  have hpos (p : ℝ) (hp : 0 < p) : xs p 0 = -1 := by
    obtain ⟨hfeas, hbest⟩ := hopt p
    have hb := hbest (fun _ => -1) (by norm_num [g])
    change p * xs p 0 ≤ p * (-1) at hb
    have ha : |xs p 0| ≤ 1 := by dsimp [g] at hfeas; linarith
    exact le_antisymm (le_of_mul_le_mul_left hb hp) (abs_le.mp ha).1
  have hneg (p : ℝ) (hp : p < 0) : xs p 0 = 1 := by
    obtain ⟨hfeas, hbest⟩ := hopt p
    have hb := hbest (fun _ => 1) (by norm_num [g])
    change p * xs p 0 ≤ p * 1 at hb
    have ha : |xs p 0| ≤ 1 := by dsimp [g] at hfeas; linarith
    exact le_antisymm (abs_le.mp ha).2 ((mul_le_mul_left_of_neg hp).mp hb)
  have hc : Continuous fun p => xs p 0 := (continuous_apply 0).comp hxs
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hc.continuousAt 1 zero_lt_one
  have hplus : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < δ / 2)]
    linarith
  have hminus : dist (-(δ / 2)) 0 < δ := by simpa [Real.dist_eq] using hplus
  have h₁ := hnear hplus
  have h₂ := hnear hminus
  simp only [hpos (δ / 2) (by linarith), Real.dist_eq] at h₁
  simp only [hneg (-(δ / 2)) (by linarith), Real.dist_eq] at h₂
  linarith [(abs_lt.mp h₁).1, (abs_lt.mp h₂).2]
