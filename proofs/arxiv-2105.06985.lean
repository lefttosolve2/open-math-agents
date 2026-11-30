import OMAStatements.S_arxiv_2105_06985

open Set
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06985.main := by
  intro r L δ T x y _ hLip hδ hT hx0 hy0 hx' hy'
  let v : ℝ → ℝ → ℝ := fun t z => Real.sqrt (2 * r t z)
  have hv : ∀ t ∈ Ico (0 : ℝ) T, LipschitzOnWith L (v t) univ := by
    intro t ht
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z _ w _
    simpa [Real.dist_eq, v] using hLip t ht.1 t ht.1 z w
  have hx_cont : ContinuousOn x (Icc 0 T) := fun t ht =>
    (hx' t ht.1).continuousWithinAt.mono (fun s hs => hs.1)
  have hy_cont : ContinuousOn y (Icc 0 T) := fun t ht =>
    (hy' t ht.1).continuousWithinAt.mono (fun s hs => hs.1)
  have hx_deriv : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt x (v t (x t)) (Ici t) t := fun t ht =>
    (hx' t ht.1).mono (Ici_subset_Ici.mpr ht.1)
  have hy_deriv : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt y (v t (y t) + δ) (Ici t) t := fun t ht =>
    (hy' t ht.1).mono (Ici_subset_Ici.mpr ht.1)
  have hdist := dist_le_of_approx_trajectories_ODE_of_mem (a := 0) (b := T) (K := L)
    (v := v) (s := fun _ => univ) (f := x) (f' := fun t => v t (x t)) (εf := 0)
    (g := y) (g' := fun t => v t (y t) + δ) (εg := δ) (δ := 0)
    hv hx_cont hx_deriv (fun t _ => by simp) (fun _ _ => trivial)
    hy_cont hy_deriv (fun t _ => by simp [Real.dist_eq, abs_of_pos hδ]) (fun _ _ => trivial)
    (by simp [hx0, hy0])
  refine csSup_le ⟨|x 0 - y 0|, 0, ⟨le_rfl, hT.le⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have hdt := hdist t ht
  rw [Real.dist_eq, zero_add, sub_zero] at hdt
  refine le_trans hdt ?_
  unfold gronwallBound
  by_cases hL : (L : ℝ) = 0
  · simp only [hL, ↓reduceIte, zero_add, zero_mul, Real.exp_zero, mul_one]
    have := ht.2
    nlinarith
  · simp only [hL, ↓reduceIte, zero_mul, zero_add]
    have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_le_of_ne L.2 (Ne.symm hL)
    have hLt_nn : 0 ≤ (L : ℝ) * t := mul_nonneg hLpos.le ht.1
    have hexp_bound : Real.exp ((L : ℝ) * t) - 1 ≤ (L : ℝ) * t * Real.exp ((L : ℝ) * t) := by
      have h1 := Real.add_one_le_exp (-((L : ℝ) * t))
      have h2 : (1 - (L : ℝ) * t) * Real.exp ((L : ℝ) * t) ≤
          Real.exp (-((L : ℝ) * t)) * Real.exp ((L : ℝ) * t) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    have hstep1 : δ / (L : ℝ) * (Real.exp ((L : ℝ) * t) - 1) ≤ δ * t * Real.exp ((L : ℝ) * t) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_bound (div_nonneg hδ.le hLpos.le)
      have h2 : δ / (L : ℝ) * ((L : ℝ) * t * Real.exp ((L : ℝ) * t)) =
          δ * t * Real.exp ((L : ℝ) * t) := by field_simp [hL]
      linarith
    have hstep2 : δ * t * Real.exp ((L : ℝ) * t) ≤ δ * (T + 1) * Real.exp ((L : ℝ) * T) := by
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hLpos.le))
        (Real.exp_pos _).le (by positivity)
      have := ht.2; nlinarith
    exact le_trans hstep1 hstep2
