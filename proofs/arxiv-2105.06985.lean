import OMAStatements.S_arxiv_2105_06985

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06985.main := by
  intro r L δ T x y _ hLip hδ hT hx0 hy0 hdx hdy
  have hne : ((fun t => |x t - y t|) '' Icc 0 T).Nonempty :=
    ⟨|x 0 - y 0|, 0, ⟨le_rfl, hT.le⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨t, ht, rfl⟩
  have hsub : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun u => x u - y u)
      (Real.sqrt (2 * r s (x s)) - (Real.sqrt (2 * r s (y s)) + δ)) (Ici 0) s :=
    fun s hs => (hdx s hs.1).sub (hdy s hs.1)
  have hcont : ContinuousOn (fun u => x u - y u) (Icc 0 T) :=
    fun s hs => (hsub s hs).continuousWithinAt.mono (fun u hu => hu.1)
  have hderiv : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun u => x u - y u)
      (Real.sqrt (2 * r s (x s)) - (Real.sqrt (2 * r s (y s)) + δ)) (Ici s) s :=
    fun s hs => (hsub s ⟨hs.1, hs.2.le⟩).mono (Ici_subset_Ici.mpr hs.1)
  have hbound : ∀ s ∈ Ico 0 T,
      ‖Real.sqrt (2 * r s (x s)) - (Real.sqrt (2 * r s (y s)) + δ)‖ ≤
        (L : ℝ) * ‖x s - y s‖ + δ := by
    intro s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := hLip s hs.1 s hs.1 (x s) (y s)
    simp only [sub_self, abs_zero, zero_add] at h1
    have h2 : |Real.sqrt (2 * r s (x s)) - (Real.sqrt (2 * r s (y s)) + δ)| ≤
        |Real.sqrt (2 * r s (x s)) - Real.sqrt (2 * r s (y s))| + |δ| := by
      rw [← sub_sub]
      exact abs_sub _ _
    rw [abs_of_pos hδ] at h2
    linarith
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv
    (by simp [hx0, hy0] : ‖x 0 - y 0‖ ≤ 0) hbound t ht
  rw [Real.norm_eq_abs, sub_zero] at hgron
  refine hgron.trans ?_
  have hexp : gronwallBound 0 (L : ℝ) δ t ≤ δ * t * Real.exp ((L : ℝ) * t) := by
    unfold gronwallBound
    split_ifs with hL
    · simp [hL]
    · have hLpos : 0 < (L : ℝ) := lt_of_le_of_ne L.coe_nonneg (Ne.symm hL)
      have h1 : Real.exp ((L : ℝ) * t) - 1 ≤ (L : ℝ) * t * Real.exp ((L : ℝ) * t) := by
        have := Real.add_one_le_exp (-((L : ℝ) * t))
        have hmul := mul_le_mul_of_nonneg_right this (Real.exp_pos ((L : ℝ) * t)).le
        rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        linarith
      rw [zero_mul, zero_add, div_mul_eq_mul_div, div_le_iff₀ hLpos]
      nlinarith
  have h1 : δ * t * Real.exp ((L : ℝ) * t) ≤ δ * (T + 1) * Real.exp ((L : ℝ) * T) := by
    have hle1 : δ * t ≤ δ * (T + 1) := by nlinarith [ht.2]
    have hle2 : Real.exp ((L : ℝ) * t) ≤ Real.exp ((L : ℝ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg)
    exact mul_le_mul hle1 hle2 (Real.exp_pos _).le (by nlinarith [ht.1])
  exact hexp.trans h1
