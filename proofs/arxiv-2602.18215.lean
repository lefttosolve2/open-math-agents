import OMAStatements.S_arxiv_2602_18215

open Filter Topology

private lemma bound_of_deriv_bound {g : ℝ → ℝ} {r C : ℝ} {k : ℕ}
    (hr : 0 < r) (hC : 0 ≤ C) (hg0 : g 0 = 0)
    (hdiff : Differentiable ℝ g)
    (hbound : ∀ t : ℝ, |t| < r → |deriv g t| ≤ C * |t| ^ k) :
    ∀ t : ℝ, |t| < r → |g t| ≤ C * |t| ^ (k + 1) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    simp [hg0]
  · rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · have hcont : ContinuousOn g (Set.Icc t 0) := hdiff.continuous.continuousOn
      have hdif : DifferentiableOn ℝ g (Set.Ioo t 0) := hdiff.differentiableOn
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hneg hcont hdif
      have hc_lt : |c| < r := by
        rw [abs_lt] at ht ⊢
        constructor <;> linarith [hc.1, hc.2]
      have hc_le : |c| ≤ |t| := by
        rw [abs_of_neg hneg, abs_of_neg hc.2]
        linarith [hc.1]
      have hgt : g t = t * deriv g c := by
        rw [hg0, zero_sub] at hmv
        have : -g t / (0 - t) = deriv g c := hmv.symm
        field_simp [ht0] at this
        linarith
      calc
        |g t| = |t * deriv g c| := by rw [hgt]
        _ = |t| * |deriv g c| := abs_mul _ _
        _ ≤ |t| * (C * |c| ^ k) := mul_le_mul_of_nonneg_left (hbound c hc_lt) (abs_nonneg t)
        _ ≤ |t| * (C * |t| ^ k) := by gcongr
        _ = C * |t| ^ (k + 1) := by rw [pow_succ]; ring
    · have hcont : ContinuousOn g (Set.Icc 0 t) := hdiff.continuous.continuousOn
      have hdif : DifferentiableOn ℝ g (Set.Ioo 0 t) := hdiff.differentiableOn
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hpos hcont hdif
      have hc_lt : |c| < r := by
        rw [abs_lt] at ht ⊢
        constructor <;> linarith [hc.1, hc.2]
      have hc_le : |c| ≤ |t| := by
        rw [abs_of_pos hpos, abs_of_pos hc.1]
        linarith [hc.2]
      have hgt : g t = t * deriv g c := by
        rw [hg0, sub_zero, sub_zero] at hmv
        have : g t / t = deriv g c := hmv.symm
        field_simp [ht0] at this
        linarith
      calc
        |g t| = |t * deriv g c| := by rw [hgt]
        _ = |t| * |deriv g c| := abs_mul _ _
        _ ≤ |t| * (C * |c| ^ k) := mul_le_mul_of_nonneg_left (hbound c hc_lt) (abs_nonneg t)
        _ ≤ |t| * (C * |t| ^ k) := by gcongr
        _ = C * |t| ^ (k + 1) := by rw [pow_succ]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_18215.main := by
  intro f hf hf1 hf2
  set c0 : ℝ := f 0
  set c1 : ℝ := deriv f 0
  set c2 : ℝ := deriv (deriv f) 0
  set c3 : ℝ := deriv (deriv (deriv f)) 0
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hd2 : HasDerivAt (deriv (deriv f)) c3 0 := (hf2 0).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hd2
  rw [Metric.tendsto_nhdsWithin_nhds] at hd2
  obtain ⟨r, hr_pos, hr⟩ := hd2 (ε / 6) (by positivity)
  refine ⟨r, hr_pos, fun δ hδ_ne hδ_lt => ?_⟩
  have hδ_abs : |δ| < r := by simpa [Real.dist_eq] using hδ_lt
  have h2_bound : ∀ t : ℝ, |t| < r → |deriv (deriv f) t - c2 - c3 * t| ≤ (ε / 6) * |t| := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp [c2]
    · have hslope := hr ht0 (by simpa [Real.dist_eq] using ht)
      rw [slope_def_field, Real.dist_eq, sub_zero] at hslope
      have heq : deriv (deriv f) t - c2 - c3 * t =
          t * ((deriv (deriv f) t - c2) / t - c3) := by
        field_simp [ht0]
      rw [heq, abs_mul]
      calc
        |t| * |(deriv (deriv f) t - c2) / t - c3| ≤ |t| * (ε / 6) :=
          mul_le_mul_of_nonneg_left hslope.le (abs_nonneg t)
        _ = (ε / 6) * |t| := mul_comm _ _
  let g1 : ℝ → ℝ := fun t => deriv f t - c1 - c2 * t - (c3 / 2) * t ^ 2
  have hg1_hasDeriv : ∀ t : ℝ, HasDerivAt g1 (deriv (deriv f) t - c2 - c3 * t) t := by
    intro t
    have h1 : HasDerivAt (fun x => deriv f x) (deriv (deriv f) t) t := (hf1 t).hasDerivAt
    have h2 : HasDerivAt (fun x => c1) 0 t := hasDerivAt_const t c1
    have h3 : HasDerivAt (fun x => c2 * x) c2 t := by
      simpa using (hasDerivAt_id t).const_mul c2
    have h4 : HasDerivAt (fun x => (c3 / 2) * x ^ 2) (c3 * t) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hm := hp.const_mul (c3 / 2)
      rwa [show (c3 / 2) * (2 * t) = c3 * t by ring] at hm
    have hall : HasDerivAt g1 (deriv (deriv f) t - 0 - c2 - c3 * t) t :=
      ((h1.sub h2).sub h3).sub h4
    rwa [show deriv (deriv f) t - 0 - c2 - c3 * t = deriv (deriv f) t - c2 - c3 * t by ring] at hall
  have hg1_deriv : ∀ t : ℝ, deriv g1 t = deriv (deriv f) t - c2 - c3 * t := fun t =>
    (hg1_hasDeriv t).deriv
  have hg1_diff : Differentiable ℝ g1 := fun t => (hg1_hasDeriv t).differentiableAt
  have h1_bound : ∀ t : ℝ, |t| < r → |g1 t| ≤ (ε / 6) * |t| ^ 2 := by
    have h := bound_of_deriv_bound (g := g1) (C := ε / 6) (k := 1) hr_pos (by positivity)
      (by simp [g1, c1]) hg1_diff (fun t ht => by rw [hg1_deriv t, pow_one]; exact h2_bound t ht)
    exact h
  let g0 : ℝ → ℝ := fun t => f t - c0 - c1 * t - (c2 / 2) * t ^ 2 - (c3 / 6) * t ^ 3
  have hg0_hasDeriv : ∀ t : ℝ, HasDerivAt g0 (g1 t) t := by
    intro t
    have h1 : HasDerivAt f (deriv f t) t := (hf t).hasDerivAt
    have h2 : HasDerivAt (fun x => c0) 0 t := hasDerivAt_const t c0
    have h3 : HasDerivAt (fun x => c1 * x) c1 t := by simpa using (hasDerivAt_id t).const_mul c1
    have h4 : HasDerivAt (fun x => (c2 / 2) * x ^ 2) (c2 * t) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hm := hp.const_mul (c2 / 2)
      rwa [show (c2 / 2) * (2 * t) = c2 * t by ring] at hm
    have h5 : HasDerivAt (fun x => (c3 / 6) * x ^ 3) ((c3 / 2) * t ^ 2) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have hm := hp.const_mul (c3 / 6)
      rwa [show (c3 / 6) * (3 * t ^ 2) = (c3 / 2) * t ^ 2 by ring] at hm
    have hall : HasDerivAt g0 (deriv f t - 0 - c1 - c2 * t - (c3 / 2) * t ^ 2) t :=
      (((h1.sub h2).sub h3).sub h4).sub h5
    rwa [show deriv f t - 0 - c1 - c2 * t - (c3 / 2) * t ^ 2 = g1 t by dsimp only [g1]; ring] at hall
  have hg0_deriv : ∀ t : ℝ, deriv g0 t = g1 t := fun t => (hg0_hasDeriv t).deriv
  have hg0_diff : Differentiable ℝ g0 := fun t => (hg0_hasDeriv t).differentiableAt
  have h0_bound : ∀ t : ℝ, |t| < r → |g0 t| ≤ (ε / 6) * |t| ^ 3 := by
    have h := bound_of_deriv_bound (g := g0) (C := ε / 6) (k := 2) hr_pos (by positivity)
      (by simp [g0, c0]) hg0_diff (fun t ht => by rw [hg0_deriv t]; exact h1_bound t ht)
    exact h
  have hδ_ne0 : δ ≠ 0 := hδ_ne
  have hδ_abs_pos : 0 < |δ| := abs_pos.mpr hδ_ne0
  have halg :
      (deriv (deriv f) δ - 2 * ((deriv f δ - (f δ - f 0) / δ) / δ)) / δ - c3 / 3 =
      (deriv (deriv f) δ - c2 - c3 * δ) / δ - 2 * (g1 δ / δ ^ 2) + 2 * (g0 δ / δ ^ 3) := by
    dsimp only [g1, g0, c0]
    field_simp [hδ_ne0]
    ring
  rw [Real.dist_eq, halg]
  have hb2 : |(deriv (deriv f) δ - c2 - c3 * δ) / δ| ≤ ε / 6 := by
    rw [abs_div, div_le_iff₀ hδ_abs_pos]
    linarith [h2_bound δ hδ_abs]
  have hb1 : |g1 δ / δ ^ 2| ≤ ε / 6 := by
    rw [abs_div, abs_pow, div_le_iff₀ (pow_pos hδ_abs_pos 2)]
    linarith [h1_bound δ hδ_abs]
  have hb0 : |g0 δ / δ ^ 3| ≤ ε / 6 := by
    rw [abs_div, abs_pow, div_le_iff₀ (pow_pos hδ_abs_pos 3)]
    linarith [h0_bound δ hδ_abs]
  have htri :
      |(deriv (deriv f) δ - c2 - c3 * δ) / δ - 2 * (g1 δ / δ ^ 2) + 2 * (g0 δ / δ ^ 3)| ≤
      |(deriv (deriv f) δ - c2 - c3 * δ) / δ| + 2 * |g1 δ / δ ^ 2| + 2 * |g0 δ / δ ^ 3| := by
    calc
      |(deriv (deriv f) δ - c2 - c3 * δ) / δ - 2 * (g1 δ / δ ^ 2) + 2 * (g0 δ / δ ^ 3)|
          ≤ |(deriv (deriv f) δ - c2 - c3 * δ) / δ - 2 * (g1 δ / δ ^ 2)| + |2 * (g0 δ / δ ^ 3)| :=
        abs_add_le _ _
      _ ≤ (|(deriv (deriv f) δ - c2 - c3 * δ) / δ| + |2 * (g1 δ / δ ^ 2)|) + |2 * (g0 δ / δ ^ 3)| := by
        gcongr; exact abs_sub _ _
      _ = |(deriv (deriv f) δ - c2 - c3 * δ) / δ| + 2 * |g1 δ / δ ^ 2| + 2 * |g0 δ / δ ^ 3| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith
