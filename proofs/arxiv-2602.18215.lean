import OMAStatements.S_arxiv_2602_18215

namespace OMA.P_arxiv_2602_18215

open OMA.S_arxiv_2602_18215
open Filter Topology

theorem solution : ∀ f : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ (deriv f) →
    Differentiable ℝ (deriv (deriv f)) →
    Tendsto (fun δ : ℝ => (deriv (deriv f) δ - 2 * ((deriv f δ - (f δ - f 0) / δ) / δ)) / δ)
      (𝓝[≠] 0) (𝓝 (deriv (deriv (deriv f)) 0 / 3)) := by
  intro f hf hf' hf''
  set a : ℝ := f 0
  set b : ℝ := deriv f 0
  set c : ℝ := deriv (deriv f) 0
  set d : ℝ := deriv (deriv (deriv f)) 0
  let p : ℝ → ℝ := fun x => a + b * x + c / 2 * x ^ 2 + d / 6 * x ^ 3
  let p' : ℝ → ℝ := fun x => b + c * x + d / 2 * x ^ 2
  let p'' : ℝ → ℝ := fun x => c + d * x
  let g : ℝ → ℝ := fun x => f x - p x
  have hp_deriv : ∀ x, HasDerivAt p (p' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => a + b * t) b x := by
      simpa using ((hasDerivAt_id x).const_mul b).const_add a
    have h2 : HasDerivAt (fun t : ℝ => c / 2 * t ^ 2) (c * x) x := by
      have h := (hasDerivAt_const x (c / 2)).mul (hasDerivAt_pow 2 x)
      have heq : (0 : ℝ) * x ^ 2 + c / 2 * (↑(2 : ℕ) * x ^ (2 - 1)) = c * x := by
        norm_num; ring
      rwa [heq] at h
    have h3 : HasDerivAt (fun t : ℝ => d / 6 * t ^ 3) (d / 2 * x ^ 2) x := by
      have h := (hasDerivAt_const x (d / 6)).mul (hasDerivAt_pow 3 x)
      have heq : (0 : ℝ) * x ^ 3 + d / 6 * (↑(3 : ℕ) * x ^ (3 - 1)) = d / 2 * x ^ 2 := by
        norm_num; ring
      rwa [heq] at h
    exact (h1.add h2).add h3
  have hp'_deriv : ∀ x, HasDerivAt p' (p'' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => b + c * t) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).const_add b
    have h2 : HasDerivAt (fun t : ℝ => d / 2 * t ^ 2) (d * x) x := by
      have h := (hasDerivAt_const x (d / 2)).mul (hasDerivAt_pow 2 x)
      have heq : (0 : ℝ) * x ^ 2 + d / 2 * (↑(2 : ℕ) * x ^ (2 - 1)) = d * x := by
        norm_num; ring
      rwa [heq] at h
    exact h1.add h2
  have hp''_deriv : ∀ x, HasDerivAt p'' d x := by
    intro x
    simpa [p''] using ((hasDerivAt_id x).const_mul d).const_add c
  have hg_hasDeriv : ∀ x, HasDerivAt g (deriv f x - p' x) x :=
    fun x => (hf x).hasDerivAt.sub (hp_deriv x)
  have hg_deriv : deriv g = fun x => deriv f x - p' x := by
    funext x
    exact (hg_hasDeriv x).deriv
  have hg'_hasDeriv : ∀ x, HasDerivAt (deriv g) (deriv (deriv f) x - p'' x) x := by
    intro x
    rw [hg_deriv]
    exact (hf' x).hasDerivAt.sub (hp'_deriv x)
  have hg''_eq : deriv (deriv g) = fun x => deriv (deriv f) x - p'' x := by
    funext x
    exact (hg'_hasDeriv x).deriv
  have hg''_hasDeriv0 : HasDerivAt (deriv (deriv g)) 0 0 := by
    rw [hg''_eq]
    have h := (hf'' 0).hasDerivAt.sub (hp''_deriv 0)
    rwa [sub_self] at h
  have hg0 : g 0 = 0 := by simp [g, p, a]
  have hg'0 : deriv g 0 = 0 := by simp [hg_deriv, p', b]
  have hg''0 : deriv (deriv g) 0 = 0 := by simp [hg''_eq, p'', c]
  have hslope : Tendsto (fun t : ℝ => deriv (deriv g) t / t) (𝓝[≠] 0) (𝓝 0) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hg''_hasDeriv0
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [hg''0, smul_eq_mul, div_eq_inv_mul]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / 6 := by linarith
  have hev := (Metric.tendsto_nhds.mp hslope) (ε / 6) hη
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev ⊢
  rcases hev with ⟨r, hr, hball⟩
  refine ⟨r, hr, ?_⟩
  intro δ ⟨hδ, hδne⟩
  have hδne0 : δ ≠ 0 := hδne
  have hδ_abs : |δ| < r := by simpa [Real.dist_eq] using hδ
  have hbound2 : ∀ t : ℝ, |t| < r → ‖deriv (deriv g) t‖ ≤ (ε / 6) * |t| := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp [hg''0]
    · have hlt : dist (deriv (deriv g) t / t) 0 < ε / 6 :=
        hball ⟨by simpa [Real.dist_eq] using ht, ht0⟩
      rw [Real.dist_eq, sub_zero, abs_div] at hlt
      have ht_pos : 0 < |t| := abs_pos.mpr ht0
      rw [div_lt_iff₀ ht_pos] at hlt
      exact hlt.le
  have hbound1 : ∀ t : ℝ, |t| < r → ‖deriv g t‖ ≤ (ε / 6) * |t| ^ 2 := by
    intro t ht
    have hsub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv g) (f' := deriv (deriv g)) (s := Metric.closedBall 0 |t|)
      (x := 0) (y := t) (C := (ε / 6) * |t|)
      (fun u _ => by rw [hg''_eq]; exact (hg'_hasDeriv u).hasDerivWithinAt)
      (fun u hu => by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
        exact (hbound2 u (lt_of_le_of_lt hu ht)).trans
          (mul_le_mul_of_nonneg_left hu hη.le))
      (convex_closedBall 0 |t|)
      (Metric.mem_closedBall_self (abs_nonneg t))
      (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
    simpa [hg'0, Real.norm_eq_abs, sq, mul_assoc] using hsub
  have hbound0 : ‖g δ‖ ≤ (ε / 6) * |δ| ^ 3 := by
    have hsub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := deriv g) (s := Metric.closedBall 0 |δ|)
      (x := 0) (y := δ) (C := (ε / 6) * |δ| ^ 2)
      (fun u _ => by
        rw [hg_deriv]
        exact (hg_hasDeriv u).hasDerivWithinAt)
      (fun u hu => by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
        have hsq : |u| ^ 2 ≤ |δ| ^ 2 := sq_le_sq.mpr (by simpa [abs_abs] using hu)
        exact (hbound1 u (lt_of_le_of_lt hu hδ_abs)).trans
          (mul_le_mul_of_nonneg_left hsq hη.le))
      (convex_closedBall 0 |δ|)
      (Metric.mem_closedBall_self (abs_nonneg δ))
      (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
    have hpow : δ ^ 2 * |δ| = |δ| ^ 3 := by rw [← sq_abs δ]; ring
    simpa [hg0, Real.norm_eq_abs, mul_assoc, hpow] using hsub
  have halg : (deriv (deriv f) δ - 2 * ((deriv f δ - (f δ - f 0) / δ) / δ)) / δ - d / 3 =
      deriv (deriv g) δ / δ - 2 * (deriv g δ / δ ^ 2) + 2 * (g δ / δ ^ 3) := by
    have h0 : f δ - f 0 = g δ + b * δ + c / 2 * δ ^ 2 + d / 6 * δ ^ 3 := by
      simp [g, p, a]; ring
    have h1 : deriv f δ = deriv g δ + b + c * δ + d / 2 * δ ^ 2 := by
      rw [hg_deriv]; simp [p']; ring
    have h2 : deriv (deriv f) δ = deriv (deriv g) δ + c + d * δ := by
      rw [hg''_eq]; simp [p'']; ring
    rw [h0, h1, h2]
    field_simp [hδne0]
    ring
  rw [Set.mem_ofPred_eq, Real.dist_eq, halg]
  have hδpos : 0 < |δ| := abs_pos.mpr hδne0
  have ht2 : |deriv (deriv g) δ / δ| ≤ ε / 6 := by
    rw [abs_div, div_le_iff₀ hδpos]
    exact hbound2 δ hδ_abs
  have ht1 : |deriv g δ / δ ^ 2| ≤ ε / 6 := by
    rw [abs_div, abs_pow, div_le_iff₀ (pow_pos hδpos 2)]
    exact hbound1 δ hδ_abs
  have ht0 : |g δ / δ ^ 3| ≤ ε / 6 := by
    rw [abs_div, abs_pow, div_le_iff₀ (pow_pos hδpos 3)]
    exact hbound0
  have htri : |deriv (deriv g) δ / δ - 2 * (deriv g δ / δ ^ 2) + 2 * (g δ / δ ^ 3)| ≤
      |deriv (deriv g) δ / δ| + 2 * |deriv g δ / δ ^ 2| + 2 * |g δ / δ ^ 3| := by
    calc |deriv (deriv g) δ / δ - 2 * (deriv g δ / δ ^ 2) + 2 * (g δ / δ ^ 3)|
        ≤ |deriv (deriv g) δ / δ - 2 * (deriv g δ / δ ^ 2)| + |2 * (g δ / δ ^ 3)| :=
          abs_add_le _ _
      _ ≤ (|deriv (deriv g) δ / δ| + |2 * (deriv g δ / δ ^ 2)|) + |2 * (g δ / δ ^ 3)| := by
          gcongr
          exact abs_sub _ _
      _ = |deriv (deriv g) δ / δ| + 2 * |deriv g δ / δ ^ 2| + 2 * |g δ / δ ^ 3| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end OMA.P_arxiv_2602_18215

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_18215.main := OMA.P_arxiv_2602_18215.solution
