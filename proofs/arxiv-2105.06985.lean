import OMAStatements.S_arxiv_2105_06985

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06985.main := by
  intro r L δ T x y _ hLip hδ hT hx0 hy0 hxd hyd
  let f : ℝ → ℝ := fun t => x t - y t
  let f' : ℝ → ℝ := fun t => Real.sqrt (2 * r t (x t)) - (Real.sqrt (2 * r t (y t)) + δ)
  have hf_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Ici 0) t := fun t ht =>
    (hxd t ht).sub (hyd t ht)
  have hf_cont : ContinuousOn f (Icc 0 T) := fun t ht =>
    (hf_deriv t ht.1).continuousWithinAt.mono (fun _ hs => hs.1)
  have hf_right : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt f (f' t) (Ici t) t := fun t ht =>
    (hf_deriv t ht.1).mono (fun _ hs => le_trans ht.1 hs)
  have hf0 : ‖f 0‖ ≤ 0 := by simp [f, hx0, hy0]
  have hbound : ∀ t ∈ Ico (0 : ℝ) T, ‖f' t‖ ≤ (L : ℝ) * ‖f t‖ + δ := by
    intro t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : f' t = (Real.sqrt (2 * r t (x t)) - Real.sqrt (2 * r t (y t))) - δ := by
      dsimp only [f']; ring
    rw [h1]
    have htri : |(Real.sqrt (2 * r t (x t)) - Real.sqrt (2 * r t (y t))) - δ| ≤
        |Real.sqrt (2 * r t (x t)) - Real.sqrt (2 * r t (y t))| + |δ| := abs_sub _ _
    have hl := hLip t ht.1 t ht.1 (x t) (y t)
    simp only [sub_self, abs_zero, zero_add] at hl
    rw [abs_of_pos hδ] at htri
    dsimp only [f]; linarith
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hf_cont hf_right hf0 hbound
  have hne : ((fun t => |x t - y t|) '' Icc 0 T).Nonempty := ⟨|x 0 - y 0|, ⟨0, left_mem_Icc.mpr hT.le, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨t, ht, rfl⟩
  have hgt : |x t - y t| ≤ gronwallBound 0 (L : ℝ) δ t := by
    simpa only [f, Real.norm_eq_abs, sub_zero] using hgron t ht
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hexp_mono : Real.exp ((L : ℝ) * t) ≤ Real.exp ((L : ℝ) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hL0)
  have hgb_le : gronwallBound 0 (L : ℝ) δ t ≤ δ * (T + 1) * Real.exp ((L : ℝ) * T) := by
    by_cases hL : (L : ℝ) = 0
    · rw [hL, gronwallBound_K0]
      simp only [zero_add, zero_mul, Real.exp_zero, mul_one]
      nlinarith
    · have hLpos : 0 < (L : ℝ) := lt_of_le_of_ne hL0 (Ne.symm hL)
      rw [gronwallBound_of_K_ne_0 hL]
      simp only [zero_mul, zero_add]
      have hexp_sub : Real.exp ((L : ℝ) * t) - 1 ≤ (L : ℝ) * t * Real.exp ((L : ℝ) * t) := by
        have h1 : 1 - (L : ℝ) * t ≤ Real.exp (-((L : ℝ) * t)) := by
          linarith [Real.add_one_le_exp (-((L : ℝ) * t))]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((L : ℝ) * t)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
        linarith
      have hdiv : δ / (L : ℝ) * (Real.exp ((L : ℝ) * t) - 1) ≤ δ * t * Real.exp ((L : ℝ) * t) := by
        have hmul := mul_le_mul_of_nonneg_left hexp_sub (div_nonneg hδ.le hLpos.le)
        calc
          δ / (L : ℝ) * (Real.exp ((L : ℝ) * t) - 1)
              ≤ δ / (L : ℝ) * ((L : ℝ) * t * Real.exp ((L : ℝ) * t)) := hmul
          _ = δ * t * Real.exp ((L : ℝ) * t) := by field_simp [hLpos.ne']
      calc
        δ / (L : ℝ) * (Real.exp ((L : ℝ) * t) - 1)
            ≤ δ * t * Real.exp ((L : ℝ) * t) := hdiv
        _ ≤ δ * (T + 1) * Real.exp ((L : ℝ) * T) := by
          have h1 : δ * t ≤ δ * (T + 1) := by nlinarith
          exact mul_le_mul h1 hexp_mono (Real.exp_pos _).le (by nlinarith)
  exact hgt.trans hgb_le
