import OMAStatements.S_mo_76563

/-!
A nonconstant real-analytic curve `γ : [0, 1] → ℂ` has image homeomorphic to `[0, 1]` or
containing a topological circle.

Proof outline:
1. Analytic local normal form and half-branch overlap lemma via real-analytic inverse functions.
2. One-sided local injectivity and a finite injective partition of `[0, 1]`.
3. Finiteness of overlap frontiers and extraction of a finite embedded topological multigraph `(V, e)`.
4. Gluing lemmas producing `[0, 1]` or `Circle` homeomorphisms.
5. Multigraph dichotomy: a parallel edge or cycle yields a circle; otherwise tree degree is at most 2.
6. An acyclic connected finite graph of maximum degree at most 2 is a path, giving `[0, 1]`.
-/

namespace OMA.Mo76563

open Filter Topology
open Classical

/-! ### Section 1: Analytic Local Normal Form & Analytic Half-Branch Lemma -/

lemma analyticAt_localInverse_of_deriv_pos {h : ℝ → ℝ}
    (hf : AnalyticAt ℝ h 0) (h0 : h 0 = 0) (hd : 0 < deriv h 0) :
    ∃ (g : ℝ → ℝ) (η : ℝ), 0 < η ∧ AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ContinuousOn g (Set.Icc (-η) η) ∧
      StrictMonoOn g (Set.Icc (-η) η) ∧
      (∀ y ∈ Set.Icc (-η) η, h (g y) = y) ∧
      (∀ᶠ x in 𝓝 0, g (h x) = x) := by
  have hsd_d : HasStrictDerivAt h (deriv h 0) 0 := AnalyticAt.hasStrictDerivAt hf
  obtain ⟨p, hp⟩ := hf
  have hsd_f : HasStrictFDerivAt h ((continuousMultilinearCurryFin1 ℝ ℝ ℝ) (p 1)) 0 :=
    hp.hasStrictFDerivAt
  have hsd_df : HasStrictFDerivAt h (ContinuousLinearMap.toSpanSingleton ℝ (deriv h 0)) 0 :=
    hsd_d.hasStrictFDerivAt
  have hp1_eq : (continuousMultilinearCurryFin1 ℝ ℝ ℝ) (p 1) =
      ContinuousLinearMap.toSpanSingleton ℝ (deriv h 0) :=
    hsd_f.hasFDerivAt.unique hsd_df.hasFDerivAt
  let u : ℝˣ := Units.mk0 (deriv h 0) hd.ne'
  let i : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ u
  have hi_eq : (i : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (deriv h 0) := by
    ext
    simp [i, u, ContinuousLinearEquiv.unitsEquivAut, mul_comm]
  have hp1 : p 1 = (continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm i := by
    apply (continuousMultilinearCurryFin1 ℝ ℝ ℝ).injective
    simp [hp1_eq, hi_eq]
  have hsd : HasStrictFDerivAt h (i : ℝ →L[ℝ] ℝ) 0 := by
    rw [hi_eq]; exact hsd_df
  let φ := hsd.toOpenPartialHomeomorph h
  have h0_src : (0 : ℝ) ∈ φ.source := hsd.mem_toOpenPartialHomeomorph_source
  have hφ_symm_series := φ.hasFPowerSeriesAt_symm h0_src hp hp1
  have hφ0 : φ 0 = 0 := h0
  have h_an : AnalyticAt ℝ φ.symm 0 := by
    rw [← hφ0]
    exact hφ_symm_series.analyticAt
  have h0_tgt : (0 : ℝ) ∈ φ.target := by
    rw [← hφ0]
    exact φ.map_source h0_src
  have h_symm0 : φ.symm 0 = 0 := by
    have := φ.left_inv h0_src
    simpa [φ, h0] using this
  have h_deriv_symm : HasDerivAt φ.symm (deriv h 0)⁻¹ 0 := by
    have h_diff_h : HasDerivAt h (deriv h 0) (φ.symm (h 0)) := by
      rw [h0, h_symm0]
      exact hsd_d.hasDerivAt
    have h_cont_at : ContinuousAt φ.symm (h 0) := by
      rw [h0]
      exact φ.continuousAt_symm h0_tgt
    have h_eq : ∀ᶠ y in 𝓝 (h 0), h (φ.symm y) = y := by
      rw [h0]
      filter_upwards [φ.open_target.mem_nhds h0_tgt] with y hy
      exact φ.right_inv hy
    simpa [h0] using h_diff_h.of_local_left_inverse h_cont_at hd.ne' h_eq
  have h_near : ∀ᶠ y in 𝓝 (0 : ℝ),
      y ∈ φ.target ∧ AnalyticAt ℝ φ.symm y ∧ 0 < deriv φ.symm y := by
    have h_cont_d : ContinuousAt (deriv φ.symm) 0 := h_an.deriv.continuousAt
    have hd0 : 0 < deriv φ.symm 0 := by
      rw [h_deriv_symm.deriv]
      exact inv_pos.mpr hd
    exact eventually_and.mpr ⟨φ.open_target.mem_nhds h0_tgt,
      eventually_and.mpr ⟨h_an.eventually_analyticAt, h_cont_d.eventually (lt_mem_nhds hd0)⟩⟩
  obtain ⟨η₀, hη₀_pos, hη₀_ball⟩ := Metric.mem_nhds_iff.mp h_near
  let η := η₀ / 2
  have hη_pos : 0 < η := half_pos hη₀_pos
  have h_sub_ball : Set.Icc (-η) η ⊆ Metric.ball (0 : ℝ) η₀ := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    rcases hy with ⟨hy1, hy2⟩
    dsimp [η] at hy1 hy2
    constructor <;> linarith
  have h_cont_on : ContinuousOn φ.symm (Set.Icc (-η) η) :=
    fun y hy => (hη₀_ball (h_sub_ball hy)).2.1.continuousAt.continuousWithinAt
  refine ⟨φ.symm, η, hη_pos, h_an, h_symm0, h_cont_on, ?_, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc (-η) η) h_cont_on ?_
    intro y hy
    have hy_icc : y ∈ Set.Icc (-η) η := interior_subset hy
    exact (hη₀_ball (h_sub_ball hy_icc)).2.2
  · intro y hy
    exact φ.right_inv (hη₀_ball (h_sub_ball hy)).1
  · filter_upwards [φ.open_source.mem_nhds h0_src] with x hx
    exact φ.left_inv hx

lemma analyticAt_pow_smul_factor {α : ℝ → ℂ} (hα : AnalyticAt ℝ α 0)
    (hnc : ¬ ∀ᶠ u in 𝓝 (0 : ℝ), α u = α 0) :
    ∃ (m : ℕ) (g : ℝ → ℂ), 1 ≤ m ∧ AnalyticAt ℝ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 (0 : ℝ), α u - α 0 = u ^ m • g u := by
  have hsub : AnalyticAt ℝ (fun u => α u - α 0) 0 := hα.sub analyticAt_const
  have hne : ¬ ∀ᶠ u in 𝓝 (0 : ℝ), α u - α 0 = 0 := by
    intro h
    apply hnc
    filter_upwards [h] with u hu
    exact sub_eq_zero.mp hu
  obtain ⟨m, g, hg_an, hg0, h_eq⟩ :=
    (hsub.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hne
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos (by omega)
    subst hm_zero
    have h0_eq : α 0 - α 0 = (0 : ℝ) ^ 0 • g 0 := h_eq.self_of_nhds
    simp at h0_eq
    exact hg0 h0_eq.symm
  refine ⟨m, g, hm, hg_an, hg0, ?_⟩
  filter_upwards [h_eq] with u hu
  simpa using hu

lemma analytic_half_branch_lemma {α β : ℝ → ℂ}
    (hα : AnalyticAt ℝ α 0) (hβ : AnalyticAt ℝ β 0)
    (hα_nc : ¬ ∀ᶠ u in 𝓝 (0 : ℝ), α u = α 0)
    (hβ_nc : ¬ ∀ᶠ v in 𝓝 (0 : ℝ), β v = β 0)
    (h0 : α 0 = β 0)
    {u v : ℕ → ℝ} (hu_pos : ∀ k, 0 < u k) (hv_pos : ∀ k, 0 < v k)
    (hu_lim : Tendsto u atTop (𝓝 0)) (hv_lim : Tendsto v atTop (𝓝 0))
    (h_eq : ∀ k, α (u k) = β (v k)) :
    (∀ B₁ > 0, ∀ B₂ > 0, ∃ ε₁ ∈ Set.Ioo 0 B₁, ∃ ε₂ ∈ Set.Ioo 0 B₂,
      α '' Set.Ioc 0 ε₁ = β '' Set.Ioc 0 ε₂) ∧
    (∀ ρ > 0,
      (∃ u' ∈ Set.Ioo (-ρ) 0, ∃ v' ∈ Set.Ioo (-ρ) 0, α u' = β v') ∨
      (∃ u₁ ∈ Set.Ioo (-ρ) 0, ∃ u₂ ∈ Set.Ioo 0 ρ, α u₁ = α u₂) ∨
      (∃ v₁ ∈ Set.Ioo (-ρ) 0, ∃ v₂ ∈ Set.Ioo 0 ρ, β v₁ = β v₂)) := by
  obtain ⟨m, g₁, hm, hg₁_an, hg₁0, hα_fac⟩ := analyticAt_pow_smul_factor hα hα_nc
  obtain ⟨n, g₂, hn, hg₂_an, hg₂0, hβ_fac⟩ := analyticAt_pow_smul_factor hβ hβ_nc
  let a : ℂ := g₁ 0
  let b : ℂ := g₂ 0
  have ha0 : a ≠ 0 := hg₁0
  have hb0 : b ≠ 0 := hg₂0
  have h_dir : (‖a‖⁻¹ : ℝ) • a = (‖b‖⁻¹ : ℝ) • b := by
    have h_u_ev : ∀ᶠ k in atTop, α (u k) - α 0 = (u k) ^ m • g₁ (u k) :=
      hu_lim.eventually hα_fac
    have h_v_ev : ∀ᶠ k in atTop, β (v k) - β 0 = (v k) ^ n • g₂ (v k) :=
      hv_lim.eventually hβ_fac
    have h_g1_ne : ∀ᶠ k in atTop, g₁ (u k) ≠ 0 :=
      (hg₁_an.continuousAt.tendsto.comp hu_lim).eventually_ne ha0
    have h_g2_ne : ∀ᶠ k in atTop, g₂ (v k) ≠ 0 :=
      (hg₂_an.continuousAt.tendsto.comp hv_lim).eventually_ne hb0
    have h_unit_eq : ∀ᶠ k in atTop,
        (‖g₁ (u k)‖⁻¹ : ℝ) • g₁ (u k) = (‖g₂ (v k)‖⁻¹ : ℝ) • g₂ (v k) := by
      filter_upwards [h_u_ev, h_v_ev, h_g1_ne, h_g2_ne] with k hku hkv hg1k hg2k
      have h_eq_k : (u k) ^ m • g₁ (u k) = (v k) ^ n • g₂ (v k) := by
        rw [← hku, ← hkv, h_eq k, h0]
      have h_norm_k : ‖(u k) ^ m • g₁ (u k)‖ = ‖(v k) ^ n • g₂ (v k)‖ :=
        congrArg norm h_eq_k
      have hu_pow_pos : 0 < (u k) ^ m := pow_pos (hu_pos k) m
      have hv_pow_pos : 0 < (v k) ^ n := pow_pos (hv_pos k) n
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hu_pow_pos.le,
        Real.norm_of_nonneg hv_pow_pos.le] at h_norm_k
      have h1 : (‖g₁ (u k)‖⁻¹ : ℝ) • g₁ (u k) =
          (‖(u k) ^ m • g₁ (u k)‖⁻¹ : ℝ) • ((u k) ^ m • g₁ (u k)) := by
        rw [norm_smul, Real.norm_of_nonneg hu_pow_pos.le, mul_inv, smul_smul]
        congr 1
        field_simp [hu_pow_pos.ne', (norm_pos_iff.mpr hg1k).ne']
      have h2 : (‖g₂ (v k)‖⁻¹ : ℝ) • g₂ (v k) =
          (‖(v k) ^ n • g₂ (v k)‖⁻¹ : ℝ) • ((v k) ^ n • g₂ (v k)) := by
        rw [norm_smul, Real.norm_of_nonneg hv_pow_pos.le, mul_inv, smul_smul]
        congr 1
        field_simp [hv_pow_pos.ne', (norm_pos_iff.mpr hg2k).ne']
      rw [h1, h2, h_eq_k]
    have h_lim1 : Tendsto (fun k => (‖g₁ (u k)‖⁻¹ : ℝ) • g₁ (u k)) atTop
        (𝓝 ((‖a‖⁻¹ : ℝ) • a)) := by
      have hg1_t := hg₁_an.continuousAt.tendsto.comp hu_lim
      exact (hg1_t.norm.inv₀ (norm_ne_zero_iff.mpr ha0)).smul hg1_t
    have h_lim2 : Tendsto (fun k => (‖g₂ (v k)‖⁻¹ : ℝ) • g₂ (v k)) atTop
        (𝓝 ((‖b‖⁻¹ : ℝ) • b)) := by
      have hg2_t := hg₂_an.continuousAt.tendsto.comp hv_lim
      exact (hg2_t.norm.inv₀ (norm_ne_zero_iff.mpr hb0)).smul hg2_t
    exact tendsto_nhds_unique (h_lim1.congr' h_unit_eq) h_lim2
  let c : ℂ := star a
  let r₁ : ℝ → ℝ := fun t => Complex.re (c * g₁ t)
  let r₂ : ℝ → ℝ := fun t => Complex.re (c * g₂ t)
  have hr₁0 : 0 < r₁ 0 := by
    change 0 < Complex.re (star a * a)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  have hr₂0 : 0 < r₂ 0 := by
    have hb_eq : b = (‖b‖ * ‖a‖⁻¹ : ℝ) • a := by
      have h_mul := congrArg (fun z : ℂ => (‖b‖ : ℝ) • z) h_dir
      rw [smul_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb0), one_smul] at h_mul
      exact h_mul.symm
    change 0 < Complex.re (star a * b)
    rw [hb_eq, Complex.real_smul, ← mul_assoc, mul_comm (star a) ((‖b‖ * ‖a‖⁻¹ : ℝ) : ℂ),
      mul_assoc, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
    exact mul_pos (mul_pos (norm_pos_iff.mpr hb0) (inv_pos.mpr (norm_pos_iff.mpr ha0)))
      (sq_pos_of_pos (norm_pos_iff.mpr ha0))
  have hr₁_an : AnalyticAt ℝ r₁ 0 :=
    (Complex.reCLM.analyticAt _).comp ((analyticAt_const (v := c)).mul hg₁_an)
  have hr₂_an : AnalyticAt ℝ r₂ 0 :=
    (Complex.reCLM.analyticAt _).comp ((analyticAt_const (v := c)).mul hg₂_an)
  let s₁ : ℝ → ℝ := fun t => Real.exp (Real.log (r₁ t) / (m : ℝ))
  let s₂ : ℝ → ℝ := fun t => Real.exp (Real.log (r₂ t) / (n : ℝ))
  have hs₁_an : AnalyticAt ℝ s₁ 0 :=
    ((hr₁_an.log hr₁0).div analyticAt_const (Nat.cast_ne_zero.mpr (by omega))).rexp
  have hs₂_an : AnalyticAt ℝ s₂ 0 :=
    ((hr₂_an.log hr₂0).div analyticAt_const (Nat.cast_ne_zero.mpr (by omega))).rexp
  have hs₁_pos : ∀ t, 0 < s₁ t := fun t => Real.exp_pos _
  have hs₂_pos : ∀ t, 0 < s₂ t := fun t => Real.exp_pos _
  let h₁ : ℝ → ℝ := fun t => t * s₁ t
  let h₂ : ℝ → ℝ := fun t => t * s₂ t
  have hh₁_an : AnalyticAt ℝ h₁ 0 := analyticAt_id.mul hs₁_an
  have hh₂_an : AnalyticAt ℝ h₂ 0 := analyticAt_id.mul hs₂_an
  have hh₁0 : h₁ 0 = 0 := by simp [h₁]
  have hh₂0 : h₂ 0 = 0 := by simp [h₂]
  have hh₁_deriv : 0 < deriv h₁ 0 := by
    have hd : HasDerivAt h₁ (1 * s₁ 0 + 0 * deriv s₁ 0) 0 := by
      have hd_id : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
      have hd_s := (AnalyticAt.hasStrictDerivAt hs₁_an).hasDerivAt
      exact hd_id.mul hd_s
    rw [hd.deriv]
    simpa using hs₁_pos 0
  have hh₂_deriv : 0 < deriv h₂ 0 := by
    have hd : HasDerivAt h₂ (1 * s₂ 0 + 0 * deriv s₂ 0) 0 := by
      have hd_id : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
      have hd_s := (AnalyticAt.hasStrictDerivAt hs₂_an).hasDerivAt
      exact hd_id.mul hd_s
    rw [hd.deriv]
    simpa using hs₂_pos 0
  obtain ⟨φ₁, η₁, hη₁_pos, hφ₁_an, hφ₁0, hφ₁_cont, hφ₁_mono, hφ₁_right, hφ₁_left⟩ :=
    analyticAt_localInverse_of_deriv_pos hh₁_an hh₁0 hh₁_deriv
  obtain ⟨φ₂, η₂, hη₂_pos, hφ₂_an, hφ₂0, hφ₂_cont, hφ₂_mono, hφ₂_right, hφ₂_left⟩ :=
    analyticAt_localInverse_of_deriv_pos hh₂_an hh₂0 hh₂_deriv
  let d := Nat.gcd m n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n (by omega)
  let m' := m / d
  let n' := n / d
  have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m n)) hd_pos
  have hn'_pos : 1 ≤ n' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right m n)) hd_pos
  have hm_eq : m = m' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left m n)).symm
  have hn_eq : n = n' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right m n)).symm
  have h_cop : Nat.Coprime m' n' := Nat.coprime_div_gcd_div_gcd hd_pos
  let F : ℝ → ℂ := fun w => α (φ₁ (w ^ n')) - β (φ₂ (w ^ m'))
  have hF_an : AnalyticAt ℝ F 0 := by
    have hp1 : AnalyticAt ℝ (fun w : ℝ => w ^ n') 0 := analyticAt_id.pow n'
    have hp2 : AnalyticAt ℝ (fun w : ℝ => w ^ m') 0 := analyticAt_id.pow m'
    have hcomp1 : AnalyticAt ℝ (fun w : ℝ => φ₁ (w ^ n')) 0 := by
      refine hφ₁_an.comp_of_eq hp1 ?_
      simp [zero_pow (by omega : n' ≠ 0)]
    have hcomp2 : AnalyticAt ℝ (fun w : ℝ => φ₂ (w ^ m')) 0 := by
      refine hφ₂_an.comp_of_eq hp2 ?_
      simp [zero_pow (by omega : m' ≠ 0)]
    exact (hα.comp_of_eq hcomp1 (by simp [hφ₁0, zero_pow (by omega : n' ≠ 0)])).sub
      (hβ.comp_of_eq hcomp2 (by simp [hφ₂0, zero_pow (by omega : m' ≠ 0)]))
  have hh₁_pow : ∀ᶠ t in 𝓝 (0 : ℝ), (h₁ t) ^ m = Complex.re (c * (α t - α 0)) := by
    have hr1_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < r₁ t := hr₁_an.continuousAt.eventually (lt_mem_nhds hr₁0)
    filter_upwards [hα_fac, hr1_ev] with t ht hrt
    rw [ht, Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul]
    dsimp [h₁, s₁]
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      Real.exp_log hrt]
  have hh₂_pow : ∀ᶠ t in 𝓝 (0 : ℝ), (h₂ t) ^ n = Complex.re (c * (β t - β 0)) := by
    have hr2_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < r₂ t := hr₂_an.continuousAt.eventually (lt_mem_nhds hr₂0)
    filter_upwards [hβ_fac, hr2_ev] with t ht hrt
    rw [ht, Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul]
    dsimp [h₂, s₂]
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      Real.exp_log hrt]
  have hF_zero_nhds : ∀ᶠ w in 𝓝 (0 : ℝ), F w = 0 := by
    rcases hF_an.eventually_eq_zero_or_eventually_ne_zero with h_zero | h_ne
    · exact h_zero
    · exfalso
      let w : ℕ → ℝ := fun k => (h₁ (u k)) ^ ((n' : ℝ)⁻¹)
      have hw_pos : ∀ k, 0 < w k := fun k =>
        Real.rpow_pos_of_pos (mul_pos (hu_pos k) (hs₁_pos (u k))) _
      have hw_lim : Tendsto w atTop (𝓝 0) := by
        have h1 : Tendsto (fun k => h₁ (u k)) atTop (𝓝 0) := by
          change Tendsto (h₁ ∘ u) atTop (𝓝 0)
          simpa [hh₁0] using hh₁_an.continuousAt.tendsto.comp hu_lim
        have h2 : ContinuousAt (fun x : ℝ => x ^ ((n' : ℝ)⁻¹)) 0 :=
          Real.continuousAt_rpow_const 0 _ (Or.inr (inv_nonneg.mpr (Nat.cast_nonneg _)))
        have h3 : (fun k => h₁ (u k)) ^ ((n' : ℝ)⁻¹) = w := rfl
        have h4 := h2.tendsto.comp h1
        rw [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn'_pos)))] at h4
        exact h4
      have h_ev_pow1 := hu_lim.eventually hh₁_pow
      have h_ev_pow2 := hv_lim.eventually hh₂_pow
      have h_ev_left1 := hu_lim.eventually hφ₁_left
      have h_ev_left2 := hv_lim.eventually hφ₂_left
      have h_ev_F_ne : ∀ᶠ k in atTop, F (w k) ≠ 0 := by
        filter_upwards [hw_lim.eventually (eventually_nhdsWithin_iff.mp h_ne)] with k hk
        exact hk (hw_pos k).ne'
      obtain ⟨k, hkw1, hkw2, hkl1, hkl2, hkFne⟩ :=
        (h_ev_pow1.and (h_ev_pow2.and (h_ev_left1.and (h_ev_left2.and h_ev_F_ne)))).exists
      have hu_h1_pos : 0 < h₁ (u k) := mul_pos (hu_pos k) (hs₁_pos (u k))
      have hv_h2_pos : 0 < h₂ (v k) := mul_pos (hv_pos k) (hs₂_pos (v k))
      have hw_n' : (w k) ^ n' = h₁ (u k) := by
        dsimp [w]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_h1_pos.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      have h_pow_eq : (h₁ (u k)) ^ m = (h₂ (v k)) ^ n := by
        rw [hkw1, hkw2, h_eq k, h0]
      have h_pow_eq_d : ((h₁ (u k)) ^ m') ^ d = ((h₂ (v k)) ^ n') ^ d := by
        rw [← pow_mul, ← pow_mul, ← hm_eq, ← hn_eq, h_pow_eq]
      have h_pow_cop : (h₁ (u k)) ^ m' = (h₂ (v k)) ^ n' :=
        (pow_left_inj₀ (pow_nonneg hu_h1_pos.le _) (pow_nonneg hv_h2_pos.le _)
          hd_pos.ne').mp h_pow_eq_d
      have hw_m' : (w k) ^ m' = h₂ (v k) := by
        have h1 : ((w k) ^ m') ^ n' = (h₂ (v k)) ^ n' := by
          rw [← pow_mul, mul_comm m' n', pow_mul, hw_n', h_pow_cop]
        exact (pow_left_inj₀ (pow_nonneg (hw_pos k).le _) hv_h2_pos.le
          (Nat.ne_of_gt hn'_pos)).mp h1
      have hF_zero : F (w k) = 0 := by
        dsimp [F]
        rw [hw_n', hw_m', hkl1, hkl2, h_eq k, sub_self]
      exact hkFne hF_zero
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.mem_nhds_iff.mp hF_zero_nhds
  let δ := min 1 (min (min η₁ η₂ / 2) (δ₀ / 2))
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (lt_min (half_pos (lt_min hη₁_pos hη₂_pos)) (half_pos hδ₀_pos))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hF_eq : ∀ w ∈ Set.Icc (-δ) δ, α (φ₁ (w ^ n')) = β (φ₂ (w ^ m')) := by
    intro w hw
    have hw_ball : w ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      rcases hw with ⟨hw1, hw2⟩
      have h_le : δ ≤ δ₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      constructor <;> linarith
    exact sub_eq_zero.mp (hδ₀_ball hw_ball)
  have hw_pow_in1 : ∀ w ∈ Set.Icc (-δ) δ, w ^ n' ∈ Set.Icc (-η₁) η₁ := by
    intro w hw
    have hw_abs : |w| ≤ δ := abs_le.mpr hw
    have h_abs_pow : |w ^ n'| ≤ η₁ := by
      rw [abs_pow]
      calc |w| ^ n' ≤ δ ^ n' := pow_le_pow_left₀ (abs_nonneg w) hw_abs n'
        _ ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hδ_le_one hn'_pos
        _ = δ := pow_one δ
        _ ≤ min η₁ η₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        _ ≤ min η₁ η₂ := half_le_self (lt_min hη₁_pos hη₂_pos).le
        _ ≤ η₁ := min_le_left _ _
    exact abs_le.mp h_abs_pow
  have hw_pow_in2 : ∀ w ∈ Set.Icc (-δ) δ, w ^ m' ∈ Set.Icc (-η₂) η₂ := by
    intro w hw
    have hw_abs : |w| ≤ δ := abs_le.mpr hw
    have h_abs_pow : |w ^ m'| ≤ η₂ := by
      rw [abs_pow]
      calc |w| ^ m' ≤ δ ^ m' := pow_le_pow_left₀ (abs_nonneg w) hw_abs m'
        _ ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hδ_le_one hm'_pos
        _ = δ := pow_one δ
        _ ≤ min η₁ η₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        _ ≤ min η₁ η₂ := half_le_self (lt_min hη₁_pos hη₂_pos).le
        _ ≤ η₂ := min_le_right _ _
    exact abs_le.mp h_abs_pow
  have hδ_pow1_in : δ ^ n' ∈ Set.Icc (-η₁) η₁ := hw_pow_in1 δ ⟨by linarith, le_rfl⟩
  have hδ_pow2_in : δ ^ m' ∈ Set.Icc (-η₂) η₂ := hw_pow_in2 δ ⟨by linarith, le_rfl⟩
  have h0_in1 : (0 : ℝ) ∈ Set.Icc (-η₁) η₁ := ⟨by linarith, hη₁_pos.le⟩
  have h0_in2 : (0 : ℝ) ∈ Set.Icc (-η₂) η₂ := ⟨by linarith, hη₂_pos.le⟩
  constructor
  · -- Part (a): α '' Set.Ioc 0 ε₁ = β '' Set.Ioc 0 ε₂ with bounded ε₁ < B₁, ε₂ < B₂
    intro B₁ hB₁ B₂ hB₂
    have h_small_a : ∀ᶠ w in 𝓝 (0 : ℝ), φ₁ (w ^ n') < B₁ ∧ φ₂ (w ^ m') < B₂ := by
      have hc1 : ContinuousAt (fun w : ℝ => φ₁ (w ^ n')) 0 :=
        hφ₁_an.continuousAt.comp_of_eq (continuousAt_id.pow n')
          (by simp [zero_pow (Nat.ne_of_gt hn'_pos)])
      have hc2 : ContinuousAt (fun w : ℝ => φ₂ (w ^ m')) 0 :=
        hφ₂_an.continuousAt.comp_of_eq (continuousAt_id.pow m')
          (by simp [zero_pow (Nat.ne_of_gt hm'_pos)])
      exact (hc1.eventually (gt_mem_nhds (by simpa [hφ₁0, zero_pow (Nat.ne_of_gt hn'_pos)] using hB₁))).and
        (hc2.eventually (gt_mem_nhds (by simpa [hφ₂0, zero_pow (Nat.ne_of_gt hm'_pos)] using hB₂)))
    obtain ⟨δₐ, hδₐ_pos, hδₐ_ball⟩ := Metric.mem_nhds_iff.mp h_small_a
    let δ' := min δ (δₐ / 2)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (half_pos hδₐ_pos)
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    have hδ'_ball : δ' ∈ Metric.ball (0 : ℝ) δₐ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ'_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδₐ_pos)
    obtain ⟨hε₁_lt, hε₂_lt⟩ := hδₐ_ball hδ'_ball
    let ε₁ := φ₁ (δ' ^ n')
    let ε₂ := φ₂ (δ' ^ m')
    have hδ'_pow1_in : δ' ^ n' ∈ Set.Icc (-η₁) η₁ := hw_pow_in1 δ' ⟨by linarith, hδ'_le⟩
    have hδ'_pow2_in : δ' ^ m' ∈ Set.Icc (-η₂) η₂ := hw_pow_in2 δ' ⟨by linarith, hδ'_le⟩
    have hε₁_pos : 0 < ε₁ := by
      rw [← hφ₁0]
      exact hφ₁_mono h0_in1 hδ'_pow1_in (pow_pos hδ'_pos n')
    have hε₂_pos : 0 < ε₂ := by
      rw [← hφ₂0]
      exact hφ₂_mono h0_in2 hδ'_pow2_in (pow_pos hδ'_pos m')
    refine ⟨ε₁, ⟨hε₁_pos, hε₁_lt⟩, ε₂, ⟨hε₂_pos, hε₂_lt⟩, ?_⟩
    ext z
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h_sub1 : Set.Icc 0 (δ' ^ n') ⊆ Set.Icc (-η₁) η₁ := fun y hy =>
        ⟨h0_in1.1.trans hy.1, hy.2.trans hδ'_pow1_in.2⟩
      have ht_in : t ∈ Set.Icc (φ₁ 0) (φ₁ (δ' ^ n')) := ⟨hφ₁0.symm ▸ ht0.le, ht1⟩
      obtain ⟨s, hs_icc, rfl⟩ := intermediate_value_Icc (pow_pos hδ'_pos n').le
        (hφ₁_cont.mono h_sub1) ht_in
      have hs_pos : 0 < s := by
        rcases eq_or_lt_of_le hs_icc.1 with rfl | hs_pos
        · exfalso; rw [hφ₁0] at ht0; exact lt_irrefl 0 ht0
        · exact hs_pos
      let w : ℝ := s ^ ((n' : ℝ)⁻¹)
      have hw_pos : 0 < w := Real.rpow_pos_of_pos hs_pos _
      have hw_le' : w ≤ δ' := by
        have hle : s ≤ δ' ^ n' := hs_icc.2
        have hrp := Real.rpow_le_rpow hs_pos.le hle (inv_nonneg.mpr (Nat.cast_nonneg n'))
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδ'_pos.le,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn'_pos)), Real.rpow_one] at hrp
        exact hrp
      have hw_le : w ≤ δ := hw_le'.trans hδ'_le
      have hw_icc : w ∈ Set.Icc (-δ) δ := ⟨by linarith, hw_le⟩
      have hw_n' : w ^ n' = s := by
        dsimp [w]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn'_pos)), Real.rpow_one]
      have hw_m'_pos : 0 < w ^ m' := pow_pos hw_pos m'
      have hw_m'_le : w ^ m' ≤ δ' ^ m' := pow_le_pow_left₀ hw_pos.le hw_le' m'
      refine ⟨φ₂ (w ^ m'), ⟨?_, ?_⟩, ?_⟩
      · rw [← hφ₂0]
        exact hφ₂_mono h0_in2 (hw_pow_in2 w hw_icc) hw_m'_pos
      · rcases eq_or_lt_of_le hw_m'_le with h_eq_m | h_lt_m
        · rw [h_eq_m]
        · exact (hφ₂_mono (hw_pow_in2 w hw_icc) hδ'_pow2_in h_lt_m).le
      · rw [← hw_n']
        exact (hF_eq w hw_icc).symm
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h_sub2 : Set.Icc 0 (δ' ^ m') ⊆ Set.Icc (-η₂) η₂ := fun y hy =>
        ⟨h0_in2.1.trans hy.1, hy.2.trans hδ'_pow2_in.2⟩
      have ht_in : t ∈ Set.Icc (φ₂ 0) (φ₂ (δ' ^ m')) := ⟨hφ₂0.symm ▸ ht0.le, ht1⟩
      obtain ⟨s, hs_icc, rfl⟩ := intermediate_value_Icc (pow_pos hδ'_pos m').le
        (hφ₂_cont.mono h_sub2) ht_in
      have hs_pos : 0 < s := by
        rcases eq_or_lt_of_le hs_icc.1 with rfl | hs_pos
        · exfalso; rw [hφ₂0] at ht0; exact lt_irrefl 0 ht0
        · exact hs_pos
      let w : ℝ := s ^ ((m' : ℝ)⁻¹)
      have hw_pos : 0 < w := Real.rpow_pos_of_pos hs_pos _
      have hw_le' : w ≤ δ' := by
        have hle : s ≤ δ' ^ m' := hs_icc.2
        have hrp := Real.rpow_le_rpow hs_pos.le hle (inv_nonneg.mpr (Nat.cast_nonneg m'))
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδ'_pos.le,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm'_pos)), Real.rpow_one] at hrp
        exact hrp
      have hw_le : w ≤ δ := hw_le'.trans hδ'_le
      have hw_icc : w ∈ Set.Icc (-δ) δ := ⟨by linarith, hw_le⟩
      have hw_m' : w ^ m' = s := by
        dsimp [w]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm'_pos)), Real.rpow_one]
      have hw_n'_pos : 0 < w ^ n' := pow_pos hw_pos n'
      have hw_n'_le : w ^ n' ≤ δ' ^ n' := pow_le_pow_left₀ hw_pos.le hw_le' n'
      refine ⟨φ₁ (w ^ n'), ⟨?_, ?_⟩, ?_⟩
      · rw [← hφ₁0]
        exact hφ₁_mono h0_in1 (hw_pow_in1 w hw_icc) hw_n'_pos
      · rcases eq_or_lt_of_le hw_n'_le with h_eq_n | h_lt_n
        · rw [h_eq_n]
        · exact (hφ₁_mono (hw_pow_in1 w hw_icc) hδ'_pow1_in h_lt_n).le
      · rw [← hw_m']
        exact hF_eq w hw_icc
  · -- Part (b): parity analysis at -w
    intro ρ hρ
    have h_small : ∀ᶠ w in 𝓝 (0 : ℝ),
        |φ₁ (w ^ n')| < ρ ∧ |φ₁ ((-w) ^ n')| < ρ ∧
        |φ₂ (w ^ m')| < ρ ∧ |φ₂ ((-w) ^ m')| < ρ := by
      have hc1 : ContinuousAt (fun w : ℝ => |φ₁ (w ^ n')|) 0 :=
        ((hφ₁_an.continuousAt.comp_of_eq (continuousAt_id.pow n')
          (by simp [zero_pow (Nat.ne_of_gt hn'_pos)]))).abs
      have hc2 : ContinuousAt (fun w : ℝ => |φ₁ ((-w) ^ n')|) 0 :=
        ((hφ₁_an.continuousAt.comp_of_eq ((continuousAt_id.neg).pow n')
          (by simp [zero_pow (Nat.ne_of_gt hn'_pos)]))).abs
      have hc3 : ContinuousAt (fun w : ℝ => |φ₂ (w ^ m')|) 0 :=
        ((hφ₂_an.continuousAt.comp_of_eq (continuousAt_id.pow m')
          (by simp [zero_pow (Nat.ne_of_gt hm'_pos)]))).abs
      have hc4 : ContinuousAt (fun w : ℝ => |φ₂ ((-w) ^ m')|) 0 :=
        ((hφ₂_an.continuousAt.comp_of_eq ((continuousAt_id.neg).pow m')
          (by simp [zero_pow (Nat.ne_of_gt hm'_pos)]))).abs
      refine (hc1.eventually (gt_mem_nhds (by simpa [hφ₁0, zero_pow (Nat.ne_of_gt hn'_pos)] using hρ))).and
        ((hc2.eventually (gt_mem_nhds (by simpa [hφ₁0, zero_pow (Nat.ne_of_gt hn'_pos)] using hρ))).and
        ((hc3.eventually (gt_mem_nhds (by simpa [hφ₂0, zero_pow (Nat.ne_of_gt hm'_pos)] using hρ))).and
        (hc4.eventually (gt_mem_nhds (by simpa [hφ₂0, zero_pow (Nat.ne_of_gt hm'_pos)] using hρ)))))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp h_small
    let w : ℝ := min δ (δ₁ / 2)
    have hw_pos : 0 < w := lt_min hδ_pos (half_pos hδ₁_pos)
    have hw_le : w ≤ δ := min_le_left _ _
    have hw_in_ball : w ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hw_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos)
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hδ₁_ball hw_in_ball
    have hw_icc : w ∈ Set.Icc (-δ) δ := ⟨by linarith, hw_le⟩
    have hnw_icc : (-w) ∈ Set.Icc (-δ) δ := ⟨by linarith, by linarith⟩
    have h_not_both_even : ¬ (Even m' ∧ Even n') := by
      rintro ⟨hm_ev, hn_ev⟩
      have h2m : 2 ∣ m' := hm_ev.two_dvd
      have h2n : 2 ∣ n' := hn_ev.two_dvd
      have h2g : 2 ∣ Nat.gcd m' n' := Nat.dvd_gcd h2m h2n
      rw [h_cop] at h2g
      omega
    rcases Nat.even_or_odd m' with hm_ev | hm_odd
    · have hn_odd : Odd n' := by
        rcases Nat.even_or_odd n' with hn_ev | hn_odd
        · exact False.elim (h_not_both_even ⟨hm_ev, hn_ev⟩)
        · exact hn_odd
      right; left
      have h_nw_n' : (-w) ^ n' = - (w ^ n') := hn_odd.neg_pow w
      have h_nw_m' : (-w) ^ m' = w ^ m' := hm_ev.neg_pow w
      have hu1_neg : φ₁ ((-w) ^ n') < 0 := by
        rw [← hφ₁0]
        refine hφ₁_mono (hw_pow_in1 (-w) hnw_icc) h0_in1 ?_
        rw [h_nw_n']; linarith [pow_pos hw_pos n']
      have hu2_pos : 0 < φ₁ (w ^ n') := by
        rw [← hφ₁0]
        exact hφ₁_mono h0_in1 (hw_pow_in1 w hw_icc) (pow_pos hw_pos n')
      refine ⟨φ₁ ((-w) ^ n'), ⟨(abs_lt.mp hb2).1, hu1_neg⟩,
        φ₁ (w ^ n'), ⟨hu2_pos, (abs_lt.mp hb1).2⟩, ?_⟩
      calc α (φ₁ ((-w) ^ n')) = β (φ₂ ((-w) ^ m')) := hF_eq (-w) hnw_icc
        _ = β (φ₂ (w ^ m')) := by rw [h_nw_m']
        _ = α (φ₁ (w ^ n')) := (hF_eq w hw_icc).symm
    · rcases Nat.even_or_odd n' with hn_ev | hn_odd
      · right; right
        have h_nw_n' : (-w) ^ n' = w ^ n' := hn_ev.neg_pow w
        have h_nw_m' : (-w) ^ m' = - (w ^ m') := hm_odd.neg_pow w
        have hv1_neg : φ₂ ((-w) ^ m') < 0 := by
          rw [← hφ₂0]
          refine hφ₂_mono (hw_pow_in2 (-w) hnw_icc) h0_in2 ?_
          rw [h_nw_m']; linarith [pow_pos hw_pos m']
        have hv2_pos : 0 < φ₂ (w ^ m') := by
          rw [← hφ₂0]
          exact hφ₂_mono h0_in2 (hw_pow_in2 w hw_icc) (pow_pos hw_pos m')
        refine ⟨φ₂ ((-w) ^ m'), ⟨(abs_lt.mp hb4).1, hv1_neg⟩,
          φ₂ (w ^ m'), ⟨hv2_pos, (abs_lt.mp hb3).2⟩, ?_⟩
        calc β (φ₂ ((-w) ^ m')) = α (φ₁ ((-w) ^ n')) := (hF_eq (-w) hnw_icc).symm
          _ = α (φ₁ (w ^ n')) := by rw [h_nw_n']
          _ = β (φ₂ (w ^ m')) := hF_eq w hw_icc
      · left
        have h_nw_n' : (-w) ^ n' = - (w ^ n') := hn_odd.neg_pow w
        have h_nw_m' : (-w) ^ m' = - (w ^ m') := hm_odd.neg_pow w
        have hu'_neg : φ₁ ((-w) ^ n') < 0 := by
          rw [← hφ₁0]
          refine hφ₁_mono (hw_pow_in1 (-w) hnw_icc) h0_in1 ?_
          rw [h_nw_n']; linarith [pow_pos hw_pos n']
        have hv'_neg : φ₂ ((-w) ^ m') < 0 := by
          rw [← hφ₂0]
          refine hφ₂_mono (hw_pow_in2 (-w) hnw_icc) h0_in2 ?_
          rw [h_nw_m']; linarith [pow_pos hw_pos m']
        exact ⟨φ₁ ((-w) ^ n'), ⟨(abs_lt.mp hb2).1, hu'_neg⟩,
          φ₂ ((-w) ^ m'), ⟨(abs_lt.mp hb4).1, hv'_neg⟩, hF_eq (-w) hnw_icc⟩

/-! ### Section 2: One-Sided Local Injectivity & Finite Injective Partition -/

lemma analytic_not_locally_constant_at {γ : ℝ → ℂ}
    (hγ : AnalyticOnNhd ℝ γ (Set.Icc 0 1))
    (hnc : ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, γ s ≠ γ t)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ¬ ∀ᶠ u in 𝓝 (0 : ℝ), γ (c + u) = γ c := by
  intro h_ev
  have h_freq : ∃ᶠ x in 𝓝[≠] c, γ x = γ c := by
    have h_nhds : ∀ᶠ x in 𝓝 c, γ x = γ c := by
      have h_sub : ContinuousAt (fun x : ℝ => x - c) c := by fun_prop
      have h1 : ∀ᶠ x in 𝓝 c, γ (c + (x - c)) = γ c :=
        h_sub.tendsto.eventually (by simpa using h_ev)
      filter_upwards [h1] with x hx
      simpa using hx
    exact h_nhds.filter_mono nhdsWithin_le_nhds |>.frequently
  have h_eqOn : Set.EqOn γ (fun _ => γ c) (Set.Icc 0 1) :=
    hγ.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_Icc (0 : ℝ) 1).isPreconnected hc h_freq
  rcases hnc with ⟨s, hs, t, ht, hst⟩
  exact hst ((h_eqOn hs).trans (h_eqOn ht).symm)

lemma analytic_one_sided_inj {α : ℝ → ℂ} (hα : AnalyticAt ℝ α 0)
    (hnc : ¬ ∀ᶠ u in 𝓝 (0 : ℝ), α u = α 0) :
    ∃ δ > 0, Set.InjOn α (Set.Icc (-δ) 0) ∧ Set.InjOn α (Set.Icc 0 δ) := by
  obtain ⟨m, g, hm, hg_an, hg0, hα_fac⟩ := analyticAt_pow_smul_factor hα hnc
  let c : ℂ := star (g 0)
  let r : ℝ → ℝ := fun u => Complex.re (c * g u)
  have hr_an : AnalyticAt ℝ r 0 :=
    (Complex.reCLM.analyticAt _).comp ((analyticAt_const (v := c)).mul hg_an)
  have hr0 : 0 < r 0 := by
    change 0 < Complex.re (star (g 0) * g 0)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr hg0)
  let x : ℝ → ℝ := fun u => u ^ m * r u
  have hx_eq : ∀ᶠ u in 𝓝 (0 : ℝ), x u = Complex.re (c * (α u - α 0)) := by
    filter_upwards [hα_fac] with u hu
    rw [hu, Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul]
  let q : ℝ → ℝ := fun u => (m : ℝ) * r u + u * deriv r u
  have hq_cont : ContinuousAt q 0 :=
    ((continuousAt_const.mul hr_an.continuousAt).add
      (continuousAt_id.mul hr_an.deriv.continuousAt))
  have hq0 : 0 < q 0 := by
    simp [q]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) hr0
  have h_near : ∀ᶠ u in 𝓝 (0 : ℝ),
      x u = Complex.re (c * (α u - α 0)) ∧ AnalyticAt ℝ r u ∧ 0 < q u :=
    hx_eq.and (hr_an.eventually_analyticAt.and (hq_cont.eventually (lt_mem_nhds hq0)))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.mem_nhds_iff.mp h_near
  let δ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have h_sub : Set.Icc (-δ) δ ⊆ Metric.ball (0 : ℝ) δ₀ := by
    intro u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    rcases hu with ⟨hu1, hu2⟩
    dsimp [δ] at hu1 hu2
    constructor <;> linarith
  have hx_cont : ContinuousOn x (Set.Icc (-δ) δ) := fun u hu => by
    have hru := (hδ₀_ball (h_sub hu)).2.1
    exact ((continuousAt_id.pow m).mul hru.continuousAt).continuousWithinAt
  have hx_deriv : ∀ u ∈ Set.Icc (-δ) δ, HasDerivAt x (u ^ (m - 1) * q u) u := by
    intro u hu
    have hru_an := (hδ₀_ball (h_sub hu)).2.1
    have hd_pow : HasDerivAt (fun t : ℝ => t ^ m) ((m : ℝ) * u ^ (m - 1)) u :=
      hasDerivAt_pow m u
    have hd_r : HasDerivAt r (deriv r u) u := (AnalyticAt.hasStrictDerivAt hru_an).hasDerivAt
    have hd_mul := hd_pow.mul hd_r
    have h_val : (m : ℝ) * u ^ (m - 1) * r u + u ^ m * deriv r u = u ^ (m - 1) * q u := by
      have hm_eq : u ^ m = u ^ (m - 1) * u := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      rw [hm_eq]
      dsimp [q]
      ring
    rw [h_val] at hd_mul
    exact hd_mul
  have hx_inj_pos : Set.InjOn x (Set.Icc 0 δ) := by
    refine (strictMonoOn_of_deriv_pos (convex_Icc 0 δ)
      (hx_cont.mono (fun u hu => ⟨by linarith [hu.1], hu.2⟩)) ?_).injOn
    intro u hu
    rw [interior_Icc] at hu
    have hu_icc : u ∈ Set.Icc (-δ) δ := ⟨by linarith [hu.1], hu.2.le⟩
    rw [(hx_deriv u hu_icc).deriv]
    exact mul_pos (pow_pos hu.1 _) (hδ₀_ball (h_sub hu_icc)).2.2
  have hx_inj_neg : Set.InjOn x (Set.Icc (-δ) 0) := by
    have h_cont_neg : ContinuousOn x (Set.Icc (-δ) 0) :=
      hx_cont.mono (fun u hu => ⟨hu.1, by linarith [hu.2]⟩)
    rcases Nat.even_or_odd (m - 1) with hm_ev | hm_odd
    · refine (strictMonoOn_of_deriv_pos (convex_Icc (-δ) 0) h_cont_neg ?_).injOn
      intro u hu
      rw [interior_Icc] at hu
      have hu_icc : u ∈ Set.Icc (-δ) δ := ⟨hu.1.le, by linarith [hu.2]⟩
      rw [(hx_deriv u hu_icc).deriv]
      have hu_pow_pos : 0 < u ^ (m - 1) := by
        have h_eq : u ^ (m - 1) = (-u) ^ (m - 1) := (hm_ev.neg_pow u).symm
        rw [h_eq]
        exact pow_pos (by linarith [hu.2]) _
      exact mul_pos hu_pow_pos (hδ₀_ball (h_sub hu_icc)).2.2
    · refine (strictAntiOn_of_deriv_neg (convex_Icc (-δ) 0) h_cont_neg ?_).injOn
      intro u hu
      rw [interior_Icc] at hu
      have hu_icc : u ∈ Set.Icc (-δ) δ := ⟨hu.1.le, by linarith [hu.2]⟩
      rw [(hx_deriv u hu_icc).deriv]
      have hu_pow_neg : u ^ (m - 1) < 0 := by
        have h_eq : u ^ (m - 1) = -((-u) ^ (m - 1)) := by
          have := hm_odd.neg_pow u
          linarith
        rw [h_eq]
        exact neg_lt_zero.mpr (pow_pos (by linarith [hu.2]) _)
      exact mul_neg_of_neg_of_pos hu_pow_neg (hδ₀_ball (h_sub hu_icc)).2.2
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · intro u hu v hv huv
    apply hx_inj_neg hu hv
    have hu_icc : u ∈ Set.Icc (-δ) δ := ⟨hu.1, by linarith [hu.2]⟩
    have hv_icc : v ∈ Set.Icc (-δ) δ := ⟨hv.1, by linarith [hv.2]⟩
    rw [(hδ₀_ball (h_sub hu_icc)).1, (hδ₀_ball (h_sub hv_icc)).1, huv]
  · intro u hu v hv huv
    apply hx_inj_pos hu hv
    have hu_icc : u ∈ Set.Icc (-δ) δ := ⟨by linarith [hu.1], hu.2⟩
    have hv_icc : v ∈ Set.Icc (-δ) δ := ⟨by linarith [hv.1], hv.2⟩
    rw [(hδ₀_ball (h_sub hu_icc)).1, (hδ₀_ball (h_sub hv_icc)).1, huv]

lemma finite_inj_partition {γ : ℝ → ℂ} (hγ : AnalyticOnNhd ℝ γ (Set.Icc 0 1))
    (hnc : ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, γ s ≠ γ t) :
    ∃ (N : ℕ) (a : Fin (N + 1) → ℝ),
      1 ≤ N ∧ StrictMono a ∧ a 0 = 0 ∧ a ⟨N, Nat.lt_succ_self N⟩ = 1 ∧
      ∀ i : Fin N, Set.InjOn γ (Set.Icc (a i.castSucc) (a i.succ)) := by
  have h_loc : ∀ c ∈ Set.Icc (0 : ℝ) 1,
      ∃ δ > 0, Set.InjOn γ (Set.Icc (c - δ) c) ∧ Set.InjOn γ (Set.Icc c (c + δ)) := by
    intro c hc
    have hα : AnalyticAt ℝ (fun u => γ (c + u)) 0 :=
      (hγ c hc).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
    have hα_nc : ¬ ∀ᶠ u in 𝓝 (0 : ℝ), γ (c + u) = γ (c + 0) := by
      simpa using analytic_not_locally_constant_at hγ hnc hc
    obtain ⟨δ, hδ_pos, h_neg, h_pos⟩ := analytic_one_sided_inj hα hα_nc
    refine ⟨δ, hδ_pos, ?_, ?_⟩
    · intro x hx y hy hxy
      have h1 := h_neg (show x - c ∈ Set.Icc (-δ) 0 by constructor <;> linarith [hx.1, hx.2])
        (show y - c ∈ Set.Icc (-δ) 0 by constructor <;> linarith [hy.1, hy.2])
        (by simpa [add_sub_cancel] using hxy)
      linarith
    · intro x hx y hy hxy
      have h1 := h_pos (show x - c ∈ Set.Icc 0 δ by constructor <;> linarith [hx.1, hx.2])
        (show y - c ∈ Set.Icc 0 δ by constructor <;> linarith [hy.1, hy.2])
        (by simpa [add_sub_cancel] using hxy)
      linarith
  have h_loc' : ∀ c : Set.Icc (0 : ℝ) 1,
      ∃ δ > 0, Set.InjOn γ (Set.Icc ((c : ℝ) - δ) c) ∧ Set.InjOn γ (Set.Icc (c : ℝ) ((c : ℝ) + δ)) :=
    fun c => h_loc c.1 c.2
  choose δ hδ_pos hδ_inj_left hδ_inj_right using h_loc'
  have h_cov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ c : Set.Icc (0 : ℝ) 1, Metric.ball (c : ℝ) (δ c) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos ⟨x, hx⟩)⟩
  obtain ⟨F₀, hF₀_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun c : Set.Icc (0 : ℝ) 1 => Metric.ball (c : ℝ) (δ c))
    (fun c => Metric.isOpen_ball) h_cov
  have hF₀_cov' : Set.Icc (0 : ℝ) 1 ⊆ ⋃ c : F₀, Metric.ball (c.1 : ℝ) (δ c.1) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (hF₀_cov hx) with ⟨c, hc, hxc⟩
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hxc⟩
  obtain ⟨r, hr_pos, hr_leb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun c : F₀ => Metric.isOpen_ball) hF₀_cov'
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / r)
  have hM_pos : 1 ≤ M := by
    have : (0 : ℝ) < 1 / r := one_div_pos.mpr hr_pos
    have : (0 : ℝ) < M := this.trans hM_gt
    exact Nat.cast_pos.mp this
  have hr_M : (1 : ℝ) / (M : ℝ) < r := by
    have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    exact (div_lt_comm₀ hr_pos hM_real).mp hM_gt
  let S : Finset ℝ :=
    F₀.image (fun c : Set.Icc (0 : ℝ) 1 => (c : ℝ)) ∪
    (Finset.range (M + 1)).image (fun k : ℕ => (k : ℝ) / (M : ℝ))
  have h0_mem : (0 : ℝ) ∈ S := by
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩)
    simp
  have h1_mem : (1 : ℝ) ∈ S := by
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨M, Finset.mem_range.mpr (by omega), ?_⟩)
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hM_ne]
  have hS_sub : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨c, _, rfl⟩
      exact c.2
    · rcases Finset.mem_image.mp hx2 with ⟨k, hk, rfl⟩
      have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hM_nonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      refine ⟨div_nonneg (Nat.cast_nonneg k) hM_nonneg, ?_⟩
      exact div_le_one_of_le₀ (Nat.cast_le.mpr hk_le) hM_nonneg
  have hS_card : 2 ≤ S.card := by
    have h_sub : ({0, 1} : Finset ℝ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({0, 1} : Finset ℝ).card := by norm_num
      _ ≤ S.card := Finset.card_le_card h_sub
  let N := S.card - 1
  have hN_pos : 1 ≤ N := by omega
  have hS_eq : S.card = N + 1 := by omega
  let a : Fin (N + 1) → ℝ := S.orderEmbOfFin hS_eq
  have ha_strict : StrictMono a := (S.orderEmbOfFin hS_eq).strictMono
  have ha_mem : ∀ i, a i ∈ S := fun i => Finset.orderEmbOfFin_mem S hS_eq i
  have ha_0 : a 0 = 0 := by
    apply le_antisymm
    · have h0_in_range : (0 : ℝ) ∈ Set.range a := by
        simpa [a, Finset.range_orderEmbOfFin] using h0_mem
      rcases h0_in_range with ⟨j, hj⟩
      rw [← hj]
      exact ha_strict.monotone (Fin.zero_le j)
    · exact (hS_sub (a 0) (ha_mem 0)).1
  have ha_N : a ⟨N, Nat.lt_succ_self N⟩ = 1 := by
    apply le_antisymm
    · exact (hS_sub _ (ha_mem _)).2
    · have h1_in_range : (1 : ℝ) ∈ Set.range a := by
        simpa [a, Finset.range_orderEmbOfFin] using h1_mem
      rcases h1_in_range with ⟨j, hj⟩
      rw [← hj]
      exact ha_strict.monotone (Fin.le_last j)
  refine ⟨N, a, hN_pos, ha_strict, ha_0, ha_N, ?_⟩
  intro i
  have hai_lt : a i.castSucc < a i.succ := ha_strict Fin.castSucc_lt_succ
  have hai_mem_icc : a i.castSucc ∈ Set.Icc (0 : ℝ) 1 := hS_sub _ (ha_mem _)
  have hai1_mem_icc : a i.succ ∈ Set.Icc (0 : ℝ) 1 := hS_sub _ (ha_mem _)
  have h_gap : a i.succ - a i.castSucc < r := by
    have hai_lt_one : a i.castSucc < 1 := lt_of_lt_of_le hai_lt hai1_mem_icc.2
    let k : ℕ := Nat.floor (a i.castSucc * (M : ℝ)) + 1
    have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hk_le_M : k ≤ M := by
      have h_prod_lt : a i.castSucc * (M : ℝ) < (M : ℝ) := by
        simpa using mul_lt_mul_of_pos_right hai_lt_one hM_real_pos
      have hfl : Nat.floor (a i.castSucc * (M : ℝ)) < M :=
        (Nat.floor_lt (mul_nonneg hai_mem_icc.1 hM_real_pos.le)).mpr h_prod_lt
      omega
    have hk_mem_S : ((k : ℝ) / (M : ℝ)) ∈ S :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    have hk_gt : a i.castSucc < (k : ℝ) / (M : ℝ) := by
      rw [lt_div_iff₀ hM_real_pos]
      simpa [k] using Nat.lt_floor_add_one (a i.castSucc * (M : ℝ))
    have hk_le_next : (k : ℝ) / (M : ℝ) - a i.castSucc ≤ 1 / (M : ℝ) := by
      have h_floor_le : ((Nat.floor (a i.castSucc * (M : ℝ)) : ℕ) : ℝ) ≤ a i.castSucc * (M : ℝ) :=
        Nat.floor_le (mul_nonneg hai_mem_icc.1 hM_real_pos.le)
      rw [sub_le_iff_le_add, div_le_iff₀ hM_real_pos, add_mul, one_div_mul_cancel hM_real_pos.ne']
      have hk_cast : (k : ℝ) = ((Nat.floor (a i.castSucc * (M : ℝ)) : ℕ) : ℝ) + 1 := by
        simp [k]
      rw [hk_cast]
      linarith
    have h_next_le_k : a i.succ ≤ (k : ℝ) / (M : ℝ) := by
      have hk_in_range : ((k : ℝ) / (M : ℝ)) ∈ Set.range a := by
        simpa [a, Finset.range_orderEmbOfFin] using hk_mem_S
      rcases hk_in_range with ⟨j, hj⟩
      rw [← hj]
      have hj_gt : i.castSucc < j := by
        rw [← ha_strict.lt_iff_lt, hj]
        exact hk_gt
      have hj_ge : i.succ ≤ j := by
        change (i.castSucc : ℕ) + 1 ≤ (j : ℕ)
        exact hj_gt
      exact ha_strict.monotone hj_ge
    linarith
  obtain ⟨⟨c, hcF⟩, hc_ball⟩ := hr_leb (a i.castSucc) hai_mem_icc
  have ha0_in_ball : a i.castSucc ∈ Metric.ball (c : ℝ) (δ c) :=
    hc_ball (Metric.mem_ball_self hr_pos)
  have ha1_in_ball : a i.succ ∈ Metric.ball (c : ℝ) (δ c) := by
    apply hc_ball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hai_lt)]
    exact h_gap
  have hc_mem_S : (c : ℝ) ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, hcF, rfl⟩)
  have hc_not_Ioo : ¬ (a i.castSucc < (c : ℝ) ∧ (c : ℝ) < a i.succ) := by
    rintro ⟨h1, h2⟩
    have hc_in_range : (c : ℝ) ∈ Set.range a := by
      simpa [a, Finset.range_orderEmbOfFin] using hc_mem_S
    rcases hc_in_range with ⟨j, hj⟩
    rw [← hj] at h1 h2
    rw [ha_strict.lt_iff_lt] at h1 h2
    change (i.castSucc : ℕ) < (j : ℕ) at h1
    change (j : ℕ) < (i.castSucc : ℕ) + 1 at h2
    omega
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha0_in_ball ha1_in_ball
  rcases le_or_gt (c : ℝ) (a i.castSucc) with h_le | h_gt
  · refine (hδ_inj_right c).mono ?_
    intro x hx
    exact ⟨h_le.trans hx.1, hx.2.trans (by linarith [ha1_in_ball.2])⟩
  · have h_le' : a i.succ ≤ (c : ℝ) := by
      by_contra h_contra
      exact hc_not_Ioo ⟨h_gt, lt_of_not_ge h_contra⟩
    refine (hδ_inj_left c).mono ?_
    intro x hx
    exact ⟨(by linarith [ha0_in_ball.1, hx.1] : (c : ℝ) - δ c ≤ x), hx.2.trans h_le'⟩

/-! ### Section 3: Finite Frontier Lemma & Embedded Finite Graph -/

lemma subseq_of_frequently {P : ℕ → Prop} (hP : ∃ᶠ k in atTop, P k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P (φ n) := by
  have h_next : ∀ m, ∃ k, m ≤ k ∧ P k := by
    intro m
    exact Filter.frequently_atTop.mp hP m
  choose next h_le h_p using h_next
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ ?_
    intro n
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (h_le (φ n + 1))
  have hφ_p : ∀ n, P (φ n) := by
    intro n
    induction n with
    | zero => exact h_p 0
    | succ n _ => exact h_p (φ n + 1)
  exact ⟨φ, hφ_strict, hφ_p⟩

noncomputable def compactInjHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf_cont : ContinuousOn f K) (hf_inj : Set.InjOn f K) :
    K ≃ₜ (f '' K : Set Y) :=
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K ≃ (f '' K : Set Y) := Equiv.Set.imageOfInjOn f K hf_inj
  have he_cont : Continuous e := by
    refine Continuous.subtype_mk ?_ _
    exact continuousOn_iff_continuous_domRestrict.mp hf_cont
  Continuous.homeoOfEquivCompactToT2 he_cont

lemma interval_partition_mem {K : ℕ} (hK : 1 ≤ K) {a : Fin (K + 1) → ℝ} (_ha : StrictMono a)
    {x : ℝ} (hx : x ∈ Set.Icc (a 0) (a ⟨K, Nat.lt_succ_self K⟩)) :
    ∃ i : Fin K, x ∈ Set.Icc (a i.castSucc) (a i.succ) := by
  let S : Finset (Fin K) := Finset.univ.filter (fun i : Fin K => a i.castSucc ≤ x)
  have h0_mem : (⟨0, hK⟩ : Fin K) ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hx.1⟩
  let i := S.max' ⟨⟨0, hK⟩, h0_mem⟩
  have hi_mem : i ∈ S := Finset.max'_mem S ⟨⟨0, hK⟩, h0_mem⟩
  have hi_le : a i.castSucc ≤ x := (Finset.mem_filter.mp hi_mem).2
  refine ⟨i, hi_le, ?_⟩
  by_cases hi_last : i.1 + 1 = K
  · have h_eq : i.succ = ⟨K, Nat.lt_succ_self K⟩ := Fin.ext hi_last
    rw [h_eq]
    exact hx.2
  · have hj_lt : i.1 + 1 < K := by omega
    let j : Fin K := ⟨i.1 + 1, hj_lt⟩
    have hij : i < j := Nat.lt_succ_self i.1
    have hj_not : j ∉ S := fun hj_mem => not_lt_of_ge (Finset.le_max' S j hj_mem) hij
    rw [Finset.mem_filter] at hj_not
    have h_lt : x < a j.castSucc := lt_of_not_ge (fun h => hj_not ⟨Finset.mem_univ _, h⟩)
    have h_eq : j.castSucc = i.succ := rfl
    rw [← h_eq]
    exact h_lt.le

lemma subinterval_of_disjoint_range {K : ℕ} (hK : 1 ≤ K) {a : Fin (K + 1) → ℝ} (ha : StrictMono a)
    {u v : ℝ} (huv : u < v) (hu : a 0 ≤ u) (hv : v ≤ a ⟨K, Nat.lt_succ_self K⟩)
    (h_disj : Disjoint (Set.Ioo u v) (Set.range a)) :
    ∃ i : Fin K, Set.Icc u v ⊆ Set.Icc (a i.castSucc) (a i.succ) := by
  let mid := (u + v) / 2
  have hmid_ioo : mid ∈ Set.Ioo u v := by
    dsimp [mid]
    constructor <;> linarith
  have hmid_icc : mid ∈ Set.Icc (a 0) (a ⟨K, Nat.lt_succ_self K⟩) :=
    ⟨hu.trans hmid_ioo.1.le, hmid_ioo.2.le.trans hv⟩
  obtain ⟨i, hi_icc⟩ := interval_partition_mem hK ha hmid_icc
  refine ⟨i, fun x hx => ⟨?_, ?_⟩⟩
  · have h_le : a i.castSucc ≤ u := by
      by_contra h_gt
      have h1 : u < a i.castSucc := lt_of_not_ge h_gt
      have h2 : a i.castSucc < v := lt_of_le_of_lt hi_icc.1 hmid_ioo.2
      exact Set.disjoint_left.mp h_disj ⟨h1, h2⟩ ⟨i.castSucc, rfl⟩
    exact h_le.trans hx.1
  · have h_le : v ≤ a i.succ := by
      by_contra h_gt
      have h1 : a i.succ < v := lt_of_not_ge h_gt
      have h2 : u < a i.succ := lt_of_lt_of_le hmid_ioo.1 hi_icc.2
      exact Set.disjoint_left.mp h_disj ⟨h2, h1⟩ ⟨i.succ, rfl⟩
    exact hx.2.trans h_le

lemma finite_frontier_of_one_sided_interval {S : Set ℝ} (hS : IsCompact S)
    (h_right : ∀ s ∈ S,
      (∃ u : ℕ → ℝ, (∀ k, s < u k) ∧ Tendsto u atTop (𝓝 s) ∧ ∀ k, u k ∈ S) →
      ∃ ε > 0, Set.Icc s (s + ε) ⊆ S)
    (h_left : ∀ s ∈ S,
      (∃ u : ℕ → ℝ, (∀ k, u k < s) ∧ Tendsto u atTop (𝓝 s) ∧ ∀ k, u k ∈ S) →
      ∃ ε > 0, Set.Icc (s - ε) s ⊆ S) :
    (frontier S).Finite := by
  have hS_closed : IsClosed S := hS.isClosed
  have h_fr_eq : frontier S = S \ interior S := by
    rw [frontier_eq_closure_inter_closure, hS_closed.closure_eq, closure_compl]
    rfl
  have h_fr_sub : frontier S ⊆ S := by
    rw [h_fr_eq]; exact Set.sdiff_subset
  have h_fr_compact : IsCompact (frontier S) :=
    hS.of_isClosed_subset isClosed_frontier h_fr_sub
  have h_iso : ∀ s ∈ frontier S, ∃ ρ > 0, Metric.ball s ρ ∩ frontier S ⊆ {s} := by
    intro s hs
    have hs_S : s ∈ S := h_fr_sub hs
    have hR : ∃ ρR > 0, Set.Ioo s (s + ρR) ∩ frontier S = ∅ := by
      by_cases h_ex : ∃ δ > 0, Set.Ioc s (s + δ) ∩ S = ∅
      · rcases h_ex with ⟨δ, hδ_pos, hδ_empty⟩
        refine ⟨δ, hδ_pos, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
        rintro x ⟨hx_ioo, hx_fr⟩
        have hx_ioc : x ∈ Set.Ioc s (s + δ) := ⟨hx_ioo.1, hx_ioo.2.le⟩
        have hx_S : x ∈ S := h_fr_sub hx_fr
        exact Set.eq_empty_iff_forall_notMem.mp hδ_empty x ⟨hx_ioc, hx_S⟩
      · have h_seq : ∀ k : ℕ, ∃ y ∈ Set.Ioc s (s + 1 / ((k : ℝ) + 1)), y ∈ S := by
          intro k
          by_contra h_none
          apply h_ex
          refine ⟨1 / ((k : ℝ) + 1), one_div_pos.mpr (by positivity), ?_⟩
          exact Set.eq_empty_iff_forall_notMem.mpr (fun y hy => h_none ⟨y, hy.1, hy.2⟩)
        choose u hu_ioc hu_S using h_seq
        have hu_gt : ∀ k, s < u k := fun k => (hu_ioc k).1
        have hu_lim : Tendsto u atTop (𝓝 s) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
            (fun k => (hu_gt k).le) (fun k => (hu_ioc k).2)
          have ht : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.add ht
        obtain ⟨ε, hε_pos, hε_sub⟩ := h_right s hs_S ⟨u, hu_gt, hu_lim, hu_S⟩
        refine ⟨ε, hε_pos, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
        rintro x ⟨hx_ioo, hx_fr⟩
        have hx_int : x ∈ interior S :=
          interior_mono hε_sub (by rw [interior_Icc]; exact hx_ioo)
        rw [h_fr_eq] at hx_fr
        exact hx_fr.2 hx_int
    have hL : ∃ ρL > 0, Set.Ioo (s - ρL) s ∩ frontier S = ∅ := by
      by_cases h_ex : ∃ δ > 0, Set.Ico (s - δ) s ∩ S = ∅
      · rcases h_ex with ⟨δ, hδ_pos, hδ_empty⟩
        refine ⟨δ, hδ_pos, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
        rintro x ⟨hx_ioo, hx_fr⟩
        have hx_ico : x ∈ Set.Ico (s - δ) s := ⟨hx_ioo.1.le, hx_ioo.2⟩
        have hx_S : x ∈ S := h_fr_sub hx_fr
        exact Set.eq_empty_iff_forall_notMem.mp hδ_empty x ⟨hx_ico, hx_S⟩
      · have h_seq : ∀ k : ℕ, ∃ y ∈ Set.Ico (s - 1 / ((k : ℝ) + 1)) s, y ∈ S := by
          intro k
          by_contra h_none
          apply h_ex
          refine ⟨1 / ((k : ℝ) + 1), one_div_pos.mpr (by positivity), ?_⟩
          exact Set.eq_empty_iff_forall_notMem.mpr (fun y hy => h_none ⟨y, hy.1, hy.2⟩)
        choose u hu_ico hu_S using h_seq
        have hu_lt : ∀ k, u k < s := fun k => (hu_ico k).2
        have hu_lim : Tendsto u atTop (𝓝 s) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
            (fun k => (hu_ico k).1) (fun k => (hu_lt k).le)
          have ht : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.sub ht
        obtain ⟨ε, hε_pos, hε_sub⟩ := h_left s hs_S ⟨u, hu_lt, hu_lim, hu_S⟩
        refine ⟨ε, hε_pos, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
        rintro x ⟨hx_ioo, hx_fr⟩
        have hx_int : x ∈ interior S :=
          interior_mono hε_sub (by rw [interior_Icc]; exact hx_ioo)
        rw [h_fr_eq] at hx_fr
        exact hx_fr.2 hx_int
    rcases hR with ⟨ρR, hρR_pos, hρR_empty⟩
    rcases hL with ⟨ρL, hρL_pos, hρL_empty⟩
    refine ⟨min ρL ρR, lt_min hρL_pos hρR_pos, ?_⟩
    rintro x ⟨hx_ball, hx_fr⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx_ball
    rcases lt_trichotomy x s with hxs | rfl | hsx
    · exfalso
      have hx_ioo : x ∈ Set.Ioo (s - ρL) s := ⟨by linarith [min_le_left ρL ρR], hxs⟩
      exact Set.eq_empty_iff_forall_notMem.mp hρL_empty x ⟨hx_ioo, hx_fr⟩
    · rfl
    · exfalso
      have hx_ioo : x ∈ Set.Ioo s (s + ρR) := ⟨hsx, by linarith [min_le_right ρL ρR]⟩
      exact Set.eq_empty_iff_forall_notMem.mp hρR_empty x ⟨hx_ioo, hx_fr⟩
  have h_iso' : ∀ s : frontier S, ∃ ρ > 0, Metric.ball (s : ℝ) ρ ∩ frontier S ⊆ {(s : ℝ)} :=
    fun s => h_iso s.1 s.2
  choose ρ hρ_pos hρ_sub using h_iso'
  have h_cov : frontier S ⊆ ⋃ s : frontier S, Metric.ball (s : ℝ) (ρ s) :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ_pos ⟨x, hx⟩)⟩
  obtain ⟨t, ht_cov⟩ := h_fr_compact.elim_finite_subcover
    (fun s : frontier S => Metric.ball (s : ℝ) (ρ s)) (fun _ => Metric.isOpen_ball) h_cov
  have h_fin_sub : frontier S ⊆ ⋃ s ∈ t, ({(s : ℝ)} : Set ℝ) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (ht_cov hx) with ⟨s, hs_t, hxs⟩
    have hx_eq : x ∈ ({(s : ℝ)} : Set ℝ) := hρ_sub s ⟨hxs, hx⟩
    exact Set.mem_iUnion₂.mpr ⟨s, hs_t, hx_eq⟩
  exact ((t.finite_toSet.biUnion (fun _ _ => Set.finite_singleton _))).subset h_fin_sub

structure EmbeddedGraph (γ : ℝ → ℂ) where
  V : Finset ℂ
  two_le_card : 2 ≤ V.card
  m : ℕ
  one_le_m : 1 ≤ m
  e : Fin m → ℝ → ℂ
  cont : ∀ k, ContinuousOn (e k) (Set.Icc 0 1)
  inj : ∀ k, Set.InjOn (e k) (Set.Icc 0 1)
  end0 : ∀ k, e k 0 ∈ V
  end1 : ∀ k, e k 1 ∈ V
  ne : ∀ k, e k 0 ≠ e k 1
  disj_V : ∀ k, Disjoint (e k '' Set.Ioo 0 1) (V : Set ℂ)
  disj_edges : ∀ k l, k ≠ l → Disjoint (e k '' Set.Ioo 0 1) (e l '' Set.Ioo 0 1)
  cover : γ '' Set.Icc 0 1 = ⋃ k : Fin m, e k '' Set.Icc 0 1
  V_sub : (V : Set ℂ) ⊆ γ '' Set.Icc 0 1

lemma embeddedGraph_of_analytic {γ : ℝ → ℂ}
    (hγ : AnalyticOnNhd ℝ γ (Set.Icc 0 1))
    (hnc : ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, γ s₀ ≠ γ t₀) :
    Nonempty (EmbeddedGraph γ) := by
  obtain ⟨s₀, hs₀, t₀, ht₀, hst₀⟩ := hnc
  have hnc' : ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, γ s ≠ γ t :=
    ⟨s₀, hs₀, t₀, ht₀, hst₀⟩
  obtain ⟨N, a, hN_pos, ha_strict, ha_0, ha_N, ha_inj⟩ := finite_inj_partition hγ hnc'
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
    fun x hx => (hγ x hx).continuousAt.continuousWithinAt
  have ha_mem_icc : ∀ k : Fin (N + 1), a k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [← ha_0]; exact ha_strict.monotone (Fin.zero_le k)
    · rw [← ha_N]; exact ha_strict.monotone (Fin.le_last k)
  let I : Fin N → Set ℝ := fun i => Set.Icc (a i.castSucc) (a i.succ)
  have hI_sub : ∀ i, I i ⊆ Set.Icc 0 1 := fun i _ hx =>
    ⟨(ha_mem_icc i.castSucc).1.trans hx.1, hx.2.trans (ha_mem_icc i.succ).2⟩
  have hI_compact : ∀ i, IsCompact (I i) := fun _ => isCompact_Icc
  let S : Fin N → Fin N → Set ℝ := fun i j => {s ∈ I i | γ s ∈ γ '' I j}
  have hS_compact : ∀ i j, IsCompact (S i j) := by
    intro i j
    have h_im_comp : IsCompact (γ '' I j) :=
      (hI_compact j).image_of_continuousOn (hγ_cont.mono (hI_sub j))
    have h_cl_on : IsClosed ((I i) ∩ γ ⁻¹' (γ '' I j)) := by
      have h_pre := (hγ_cont.mono (hI_sub i)).preimage_isClosed_of_isClosed
        (hI_compact i).isClosed h_im_comp.isClosed
      simpa [Set.inter_comm] using h_pre
    exact (hI_compact i).of_isClosed_subset h_cl_on (fun x hx => hx.1)
  have hS_fr_fin : ∀ i j : Fin N, (frontier (S i j)).Finite := by
    intro i j
    refine finite_frontier_of_one_sided_interval (hS_compact i j) ?_ ?_
    · intro s hs_S ⟨u, hu_gt, hu_lim, hu_S⟩
      have hs_I : s ∈ I i := hs_S.1
      have hs_lt_end : s < a i.succ := lt_of_lt_of_le (hu_gt 0) (hu_S 0).1.2
      have h_t_ex : ∀ k, ∃ t ∈ I j, γ t = γ (u k) := by
        intro k
        rcases (hu_S k).2 with ⟨t, ht, htu⟩
        exact ⟨t, ht, htu⟩
      choose t ht_I ht_eq using h_t_ex
      obtain ⟨t_lim, ht_lim_I, φ, hφ_strict, ht_φ_lim⟩ :=
        (hI_compact j).tendsto_subseq ht_I
      have hγ_lim_u : Tendsto (fun k => γ (u (φ k))) atTop (𝓝 (γ s)) :=
        (hγ s (hI_sub i hs_I)).continuousAt.tendsto.comp (hu_lim.comp hφ_strict.tendsto_atTop)
      have hγ_lim_t : Tendsto (fun k => γ (t (φ k))) atTop (𝓝 (γ t_lim)) :=
        (hγ t_lim (hI_sub j ht_lim_I)).continuousAt.tendsto.comp ht_φ_lim
      have hγ_eq_st : γ s = γ t_lim := by
        refine tendsto_nhds_unique hγ_lim_u ?_
        simpa [ht_eq] using hγ_lim_t
      have ht_ne : ∀ k, t (φ k) ≠ t_lim := by
        intro k h_eq_t
        have h_eq_u : γ (u (φ k)) = γ s := by
          rw [← ht_eq, h_eq_t, hγ_eq_st]
        have hu_eq_s := ha_inj i (hu_S (φ k)).1 hs_I h_eq_u
        exact (hu_gt (φ k)).ne' hu_eq_s
      have hα_an : AnalyticAt ℝ (fun x => γ (s + x)) 0 :=
        (hγ s (hI_sub i hs_I)).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
      have hα_nc : ¬ ∀ᶠ x in 𝓝 (0 : ℝ), γ (s + x) = γ (s + 0) := by
        simpa using analytic_not_locally_constant_at hγ hnc' (hI_sub i hs_I)
      have h_freq_gt_or_lt : (∃ᶠ k in atTop, t_lim < t (φ k)) ∨
          (∃ᶠ k in atTop, t (φ k) < t_lim) := by
        by_contra h_neither
        rw [not_or, not_frequently, not_frequently] at h_neither
        obtain ⟨k, hk1, hk2⟩ := (h_neither.1.and h_neither.2).exists
        exact ht_ne k (le_antisymm (not_lt.mp hk1) (not_lt.mp hk2))
      rcases h_freq_gt_or_lt with h_gt | h_lt
      · obtain ⟨ψ, hψ_strict, ht_ψ_gt⟩ := subseq_of_frequently h_gt
        have ht_lt_end : t_lim < a j.succ :=
          lt_of_lt_of_le (ht_ψ_gt 0) (ht_I (φ (ψ 0))).2
        have hβ_an : AnalyticAt ℝ (fun y => γ (t_lim + y)) 0 :=
          (hγ t_lim (hI_sub j ht_lim_I)).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
        have hβ_nc : ¬ ∀ᶠ y in 𝓝 (0 : ℝ), γ (t_lim + y) = γ (t_lim + 0) := by
          simpa using analytic_not_locally_constant_at hγ hnc' (hI_sub j ht_lim_I)
        have ⟨h_branch, _⟩ := analytic_half_branch_lemma
          hα_an hβ_an hα_nc hβ_nc (by simpa using hγ_eq_st)
          (u := fun k => u (φ (ψ k)) - s) (v := fun k => t (φ (ψ k)) - t_lim)
          (fun k => sub_pos.mpr (hu_gt (φ (ψ k))))
          (fun k => sub_pos.mpr (ht_ψ_gt k))
          (by
            have h1 := ((hu_lim.comp hφ_strict.tendsto_atTop).comp hψ_strict.tendsto_atTop).sub_const s
            simpa using h1)
          (by
            have h1 := (ht_φ_lim.comp hψ_strict.tendsto_atTop).sub_const t_lim
            simpa using h1)
          (fun k => by simp [ht_eq])
        obtain ⟨ε₁, hε₁_ioo, ε₂, hε₂_ioo, h_im_eq⟩ :=
          h_branch (a i.succ - s) (sub_pos.mpr hs_lt_end) (a j.succ - t_lim) (sub_pos.mpr ht_lt_end)
        refine ⟨ε₁, hε₁_ioo.1, fun x hx => ?_⟩
        refine ⟨⟨hs_I.1.trans hx.1, hx.2.trans (by linarith [hε₁_ioo.2])⟩, ?_⟩
        rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
        · exact hs_S.2
        · have hx_im : γ (s + (x - s)) ∈ (fun x => γ (s + x)) '' Set.Ioc 0 ε₁ :=
            ⟨x - s, ⟨sub_pos.mpr hx_pos, by linarith [hx.2]⟩, rfl⟩
          rw [h_im_eq] at hx_im
          rcases hx_im with ⟨y, hy, hy_eq⟩
          refine ⟨t_lim + y, ⟨ht_lim_I.1.trans (by linarith [hy.1]), by linarith [hy.2, hε₂_ioo.2]⟩, ?_⟩
          simpa [add_sub_cancel] using hy_eq
      · obtain ⟨ψ, hψ_strict, ht_ψ_lt⟩ := subseq_of_frequently h_lt
        have ht_gt_start : a j.castSucc < t_lim :=
          lt_of_le_of_lt (ht_I (φ (ψ 0))).1 (ht_ψ_lt 0)
        have hβ_an : AnalyticAt ℝ (fun y => γ (t_lim - y)) 0 :=
          (hγ t_lim (hI_sub j ht_lim_I)).comp_of_eq (analyticAt_const.sub analyticAt_id) (by simp)
        have hβ_nc : ¬ ∀ᶠ y in 𝓝 (0 : ℝ), γ (t_lim - y) = γ (t_lim - 0) := by
          intro h_ev
          apply analytic_not_locally_constant_at hγ hnc' (hI_sub j ht_lim_I)
          have h_neg : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by
            simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto
          filter_upwards [h_neg.eventually h_ev] with u hu
          simpa [sub_eq_add_neg] using hu
        have ⟨h_branch, _⟩ := analytic_half_branch_lemma
          hα_an hβ_an hα_nc hβ_nc (by simpa using hγ_eq_st)
          (u := fun k => u (φ (ψ k)) - s) (v := fun k => t_lim - t (φ (ψ k)))
          (fun k => sub_pos.mpr (hu_gt (φ (ψ k))))
          (fun k => sub_pos.mpr (ht_ψ_lt k))
          (by
            have h1 := ((hu_lim.comp hφ_strict.tendsto_atTop).comp hψ_strict.tendsto_atTop).sub_const s
            simpa using h1)
          (by
            have h1 : Tendsto (fun k => t_lim - (t ∘ φ ∘ ψ) k) atTop (𝓝 (t_lim - t_lim)) :=
              tendsto_const_nhds.sub (ht_φ_lim.comp hψ_strict.tendsto_atTop)
            simpa using h1)
          (fun k => by simp [ht_eq])
        obtain ⟨ε₁, hε₁_ioo, ε₂, hε₂_ioo, h_im_eq⟩ :=
          h_branch (a i.succ - s) (sub_pos.mpr hs_lt_end) (t_lim - a j.castSucc) (sub_pos.mpr ht_gt_start)
        refine ⟨ε₁, hε₁_ioo.1, fun x hx => ?_⟩
        refine ⟨⟨hs_I.1.trans hx.1, hx.2.trans (by linarith [hε₁_ioo.2])⟩, ?_⟩
        rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
        · exact hs_S.2
        · have hx_im : γ (s + (x - s)) ∈ (fun x => γ (s + x)) '' Set.Ioc 0 ε₁ :=
            ⟨x - s, ⟨sub_pos.mpr hx_pos, by linarith [hx.2]⟩, rfl⟩
          rw [h_im_eq] at hx_im
          rcases hx_im with ⟨y, hy, hy_eq⟩
          refine ⟨t_lim - y, ⟨by linarith [hy.2, hε₂_ioo.2], (by linarith [hy.1] : t_lim - y ≤ t_lim).trans ht_lim_I.2⟩, ?_⟩
          simpa [add_sub_cancel] using hy_eq
    · intro s hs_S ⟨u, hu_lt, hu_lim, hu_S⟩
      have hs_I : s ∈ I i := hs_S.1
      have hs_gt_start : a i.castSucc < s := lt_of_le_of_lt (hu_S 0).1.1 (hu_lt 0)
      have h_t_ex : ∀ k, ∃ t ∈ I j, γ t = γ (u k) := by
        intro k
        rcases (hu_S k).2 with ⟨t, ht, htu⟩
        exact ⟨t, ht, htu⟩
      choose t ht_I ht_eq using h_t_ex
      obtain ⟨t_lim, ht_lim_I, φ, hφ_strict, ht_φ_lim⟩ :=
        (hI_compact j).tendsto_subseq ht_I
      have hγ_lim_u : Tendsto (fun k => γ (u (φ k))) atTop (𝓝 (γ s)) :=
        (hγ s (hI_sub i hs_I)).continuousAt.tendsto.comp (hu_lim.comp hφ_strict.tendsto_atTop)
      have hγ_lim_t : Tendsto (fun k => γ (t (φ k))) atTop (𝓝 (γ t_lim)) :=
        (hγ t_lim (hI_sub j ht_lim_I)).continuousAt.tendsto.comp ht_φ_lim
      have hγ_eq_st : γ s = γ t_lim := by
        refine tendsto_nhds_unique hγ_lim_u ?_
        simpa [ht_eq] using hγ_lim_t
      have ht_ne : ∀ k, t (φ k) ≠ t_lim := by
        intro k h_eq_t
        have h_eq_u : γ (u (φ k)) = γ s := by
          rw [← ht_eq, h_eq_t, hγ_eq_st]
        have hu_eq_s := ha_inj i (hu_S (φ k)).1 hs_I h_eq_u
        exact (hu_lt (φ k)).ne hu_eq_s
      have hα_an : AnalyticAt ℝ (fun x => γ (s - x)) 0 :=
        (hγ s (hI_sub i hs_I)).comp_of_eq (analyticAt_const.sub analyticAt_id) (by simp)
      have hα_nc : ¬ ∀ᶠ x in 𝓝 (0 : ℝ), γ (s - x) = γ (s - 0) := by
        intro h_ev
        apply analytic_not_locally_constant_at hγ hnc' (hI_sub i hs_I)
        have h_neg : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by
          simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto
        filter_upwards [h_neg.eventually h_ev] with u hu
        simpa [sub_eq_add_neg] using hu
      have h_freq_gt_or_lt : (∃ᶠ k in atTop, t_lim < t (φ k)) ∨
          (∃ᶠ k in atTop, t (φ k) < t_lim) := by
        by_contra h_neither
        rw [not_or, not_frequently, not_frequently] at h_neither
        obtain ⟨k, hk1, hk2⟩ := (h_neither.1.and h_neither.2).exists
        exact ht_ne k (le_antisymm (not_lt.mp hk1) (not_lt.mp hk2))
      rcases h_freq_gt_or_lt with h_gt | h_lt
      · obtain ⟨ψ, hψ_strict, ht_ψ_gt⟩ := subseq_of_frequently h_gt
        have ht_lt_end : t_lim < a j.succ :=
          lt_of_lt_of_le (ht_ψ_gt 0) (ht_I (φ (ψ 0))).2
        have hβ_an : AnalyticAt ℝ (fun y => γ (t_lim + y)) 0 :=
          (hγ t_lim (hI_sub j ht_lim_I)).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
        have hβ_nc : ¬ ∀ᶠ y in 𝓝 (0 : ℝ), γ (t_lim + y) = γ (t_lim + 0) := by
          simpa using analytic_not_locally_constant_at hγ hnc' (hI_sub j ht_lim_I)
        have ⟨h_branch, _⟩ := analytic_half_branch_lemma
          hα_an hβ_an hα_nc hβ_nc (by simpa using hγ_eq_st)
          (u := fun k => s - u (φ (ψ k))) (v := fun k => t (φ (ψ k)) - t_lim)
          (fun k => sub_pos.mpr (hu_lt (φ (ψ k))))
          (fun k => sub_pos.mpr (ht_ψ_gt k))
          (by
            have h1 : Tendsto (fun k => s - (u ∘ φ ∘ ψ) k) atTop (𝓝 (s - s)) :=
              tendsto_const_nhds.sub ((hu_lim.comp hφ_strict.tendsto_atTop).comp hψ_strict.tendsto_atTop)
            simpa using h1)
          (by
            have h1 := (ht_φ_lim.comp hψ_strict.tendsto_atTop).sub_const t_lim
            simpa using h1)
          (fun k => by simp [ht_eq])
        obtain ⟨ε₁, hε₁_ioo, ε₂, hε₂_ioo, h_im_eq⟩ :=
          h_branch (s - a i.castSucc) (sub_pos.mpr hs_gt_start) (a j.succ - t_lim) (sub_pos.mpr ht_lt_end)
        refine ⟨ε₁, hε₁_ioo.1, fun x hx => ?_⟩
        refine ⟨⟨by linarith [hx.1, hε₁_ioo.2], hx.2.trans hs_I.2⟩, ?_⟩
        rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
        · exact hs_S.2
        · have hx_im : γ (s - (s - x)) ∈ (fun x => γ (s - x)) '' Set.Ioc 0 ε₁ :=
            ⟨s - x, ⟨sub_pos.mpr hx_lt, by linarith [hx.1]⟩, rfl⟩
          rw [h_im_eq] at hx_im
          rcases hx_im with ⟨y, hy, hy_eq⟩
          refine ⟨t_lim + y, ⟨ht_lim_I.1.trans (by linarith [hy.1]), by linarith [hy.2, hε₂_ioo.2]⟩, ?_⟩
          simpa [sub_sub_cancel] using hy_eq
      · obtain ⟨ψ, hψ_strict, ht_ψ_lt⟩ := subseq_of_frequently h_lt
        have ht_gt_start : a j.castSucc < t_lim :=
          lt_of_le_of_lt (ht_I (φ (ψ 0))).1 (ht_ψ_lt 0)
        have hβ_an : AnalyticAt ℝ (fun y => γ (t_lim - y)) 0 :=
          (hγ t_lim (hI_sub j ht_lim_I)).comp_of_eq (analyticAt_const.sub analyticAt_id) (by simp)
        have hβ_nc : ¬ ∀ᶠ y in 𝓝 (0 : ℝ), γ (t_lim - y) = γ (t_lim - 0) := by
          intro h_ev
          apply analytic_not_locally_constant_at hγ hnc' (hI_sub j ht_lim_I)
          have h_neg : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by
            simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto
          filter_upwards [h_neg.eventually h_ev] with u hu
          simpa [sub_eq_add_neg] using hu
        have ⟨h_branch, _⟩ := analytic_half_branch_lemma
          hα_an hβ_an hα_nc hβ_nc (by simpa using hγ_eq_st)
          (u := fun k => s - u (φ (ψ k))) (v := fun k => t_lim - t (φ (ψ k)))
          (fun k => sub_pos.mpr (hu_lt (φ (ψ k))))
          (fun k => sub_pos.mpr (ht_ψ_lt k))
          (by
            have h1 : Tendsto (fun k => s - (u ∘ φ ∘ ψ) k) atTop (𝓝 (s - s)) :=
              tendsto_const_nhds.sub ((hu_lim.comp hφ_strict.tendsto_atTop).comp hψ_strict.tendsto_atTop)
            simpa using h1)
          (by
            have h1 : Tendsto (fun k => t_lim - (t ∘ φ ∘ ψ) k) atTop (𝓝 (t_lim - t_lim)) :=
              tendsto_const_nhds.sub (ht_φ_lim.comp hψ_strict.tendsto_atTop)
            simpa using h1)
          (fun k => by simp [ht_eq])
        obtain ⟨ε₁, hε₁_ioo, ε₂, hε₂_ioo, h_im_eq⟩ :=
          h_branch (s - a i.castSucc) (sub_pos.mpr hs_gt_start) (t_lim - a j.castSucc) (sub_pos.mpr ht_gt_start)
        refine ⟨ε₁, hε₁_ioo.1, fun x hx => ?_⟩
        refine ⟨⟨by linarith [hx.1, hε₁_ioo.2], hx.2.trans hs_I.2⟩, ?_⟩
        rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
        · exact hs_S.2
        · have hx_im : γ (s - (s - x)) ∈ (fun x => γ (s - x)) '' Set.Ioc 0 ε₁ :=
            ⟨s - x, ⟨sub_pos.mpr hx_lt, by linarith [hx.1]⟩, rfl⟩
          rw [h_im_eq] at hx_im
          rcases hx_im with ⟨y, hy, hy_eq⟩
          refine ⟨t_lim - y, ⟨by linarith [hy.2, hε₂_ioo.2], (by linarith [hy.1] : t_lim - y ≤ t_lim).trans ht_lim_I.2⟩, ?_⟩
          simpa [sub_sub_cancel] using hy_eq
  let F_set : Set ℝ := Set.range a ∪ {s₀, t₀} ∪ ⋃ (i : Fin N) (j : Fin N), frontier (S i j)
  have hF_fin : F_set.Finite := by
    refine ((Set.finite_range a).union ((Set.finite_singleton s₀).union (Set.finite_singleton t₀))).union ?_
    exact Set.finite_iUnion (fun i => Set.finite_iUnion (fun j => hS_fr_fin i j))
  let P_set : Set ℝ := {t ∈ Set.Icc 0 1 | γ t ∈ γ '' F_set}
  have hP_fin : P_set.Finite := by
    have hP_sub : P_set ⊆ ⋃ i : Fin N, (P_set ∩ I i) := by
      intro x hx
      have hx_icc : x ∈ Set.Icc (a 0) (a ⟨N, Nat.lt_succ_self N⟩) := by
        simpa [ha_0, ha_N] using hx.1
      obtain ⟨i, hi⟩ := interval_partition_mem hN_pos ha_strict hx_icc
      exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
    refine (Set.finite_iUnion fun i : Fin N => ?_).subset hP_sub
    have h_inj : Set.InjOn γ (P_set ∩ I i) := (ha_inj i).mono Set.inter_subset_right
    have h_maps : Set.MapsTo γ (P_set ∩ I i) (γ '' F_set) := fun x hx => hx.1.2
    exact ((hF_fin.image γ).subset (Set.image_subset_iff.mpr h_maps)).of_finite_image h_inj
  let P_finset : Finset ℝ := hP_fin.toFinset
  have h0_P : (0 : ℝ) ∈ P_finset := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨le_rfl, zero_le_one⟩, ⟨0, ?_, rfl⟩⟩
    exact Set.mem_union_left _ (Set.mem_union_left _ ⟨0, ha_0⟩)
  have h1_P : (1 : ℝ) ∈ P_finset := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨zero_le_one, le_rfl⟩, ⟨1, ?_, rfl⟩⟩
    exact Set.mem_union_left _ (Set.mem_union_left _ ⟨⟨N, Nat.lt_succ_self N⟩, ha_N⟩)
  have hs0_P : s₀ ∈ P_finset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hs₀, ⟨s₀, Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_insert s₀ {t₀})), rfl⟩⟩
  have ht0_P : t₀ ∈ P_finset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨ht₀, ⟨t₀, Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_insert_of_mem s₀ rfl)), rfl⟩⟩
  have hP_card : 2 ≤ P_finset.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ P_finset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({0, 1} : Finset ℝ).card := by norm_num
      _ ≤ P_finset.card := Finset.card_le_card hsub
  let M := P_finset.card - 1
  have hM_pos : 1 ≤ M := by omega
  have hP_eq : P_finset.card = M + 1 := by omega
  let b : Fin (M + 1) → ℝ := P_finset.orderEmbOfFin hP_eq
  have hb_strict : StrictMono b := (P_finset.orderEmbOfFin hP_eq).strictMono
  have hb_mem : ∀ r, b r ∈ P_set := fun r =>
    (Set.Finite.mem_toFinset hP_fin).mp (Finset.orderEmbOfFin_mem P_finset hP_eq r)
  have hb_0 : b 0 = 0 := by
    apply le_antisymm
    · have h0_range : (0 : ℝ) ∈ Set.range b := by
        simpa [b, Finset.range_orderEmbOfFin] using h0_P
      rcases h0_range with ⟨r, hr⟩
      rw [← hr]; exact hb_strict.monotone (Fin.zero_le r)
    · exact (hb_mem 0).1.1
  have hb_M : b ⟨M, Nat.lt_succ_self M⟩ = 1 := by
    apply le_antisymm
    · exact (hb_mem _).1.2
    · have h1_range : (1 : ℝ) ∈ Set.range b := by
        simpa [b, Finset.range_orderEmbOfFin] using h1_P
      rcases h1_range with ⟨r, hr⟩
      rw [← hr]; exact hb_strict.monotone (Fin.le_last r)
  have hb_gap_disj_P : ∀ r : Fin M, Disjoint (Set.Ioo (b r.castSucc) (b r.succ)) P_set := by
    intro r
    refine Set.disjoint_left.mpr fun x hx hxP => ?_
    have hx_fin : x ∈ P_finset := (Set.Finite.mem_toFinset hP_fin).mpr hxP
    have hx_range : x ∈ Set.range b := by
      simpa [b, Finset.range_orderEmbOfFin] using hx_fin
    rcases hx_range with ⟨q, hq⟩
    rw [← hq] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [hb_strict.lt_iff_lt] at hx1 hx2
    change (r.castSucc : ℕ) < (q : ℕ) at hx1
    change (q : ℕ) < (r.castSucc : ℕ) + 1 at hx2
    omega
  have ha_sub_P : Set.range a ⊆ P_set := by
    rintro _ ⟨k, rfl⟩
    exact ⟨ha_mem_icc k, ⟨a k, Set.mem_union_left _ (Set.mem_union_left _ ⟨k, rfl⟩), rfl⟩⟩
  have hb_in_I : ∀ r : Fin M, ∃ i : Fin N,
      Set.Icc (b r.castSucc) (b r.succ) ⊆ I i := by
    intro r
    refine subinterval_of_disjoint_range hN_pos ha_strict (hb_strict Fin.castSucc_lt_succ)
      (by rw [ha_0]; exact (hb_mem _).1.1) (by rw [ha_N]; exact (hb_mem _).1.2) ?_
    exact (hb_gap_disj_P r).mono_right ha_sub_P
  choose idx h_sub_I using hb_in_I
  let V : Finset ℂ := P_finset.image γ
  have hV_set : (V : Set ℂ) = γ '' P_set := by
    ext z
    simp [V, P_finset]
  have hV_card : 2 ≤ V.card := by
    have h_sub : ({γ s₀, γ t₀} : Finset ℂ) ⊆ V := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_image_of_mem γ hs0_P
      · exact Finset.mem_image_of_mem γ ht0_P
    calc 2 = ({γ s₀, γ t₀} : Finset ℂ).card := (Finset.card_pair hst₀).symm
      _ ≤ V.card := Finset.card_le_card h_sub
  have hb_inj : ∀ r : Fin M, Set.InjOn γ (Set.Icc (b r.castSucc) (b r.succ)) :=
    fun r => (ha_inj (idx r)).mono (h_sub_I r)
  have hb_open_disj_V : ∀ r : Fin M,
      Disjoint (γ '' Set.Ioo (b r.castSucc) (b r.succ)) (V : Set ℂ) := by
    intro r
    rw [hV_set]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, hxp⟩
    have hxP : x ∈ P_set := by
      refine ⟨⟨(hb_mem _).1.1.trans hx.1.le, hx.2.le.trans (hb_mem _).1.2⟩, ?_⟩
      rw [← hxp]
      exact hp.2
    exact Set.disjoint_left.mp (hb_gap_disj_P r) hx hxP
  have hb_open_dichotomy : ∀ r s : Fin M,
      ¬ Disjoint (γ '' Set.Ioo (b r.castSucc) (b r.succ))
                 (γ '' Set.Ioo (b s.castSucc) (b s.succ)) →
      γ '' Set.Ioo (b r.castSucc) (b r.succ) =
      γ '' Set.Ioo (b s.castSucc) (b s.succ) := by
    have h_half : ∀ r s : Fin M,
        ¬ Disjoint (γ '' Set.Ioo (b r.castSucc) (b r.succ))
                   (γ '' Set.Ioo (b s.castSucc) (b s.succ)) →
        γ '' Set.Ioo (b r.castSucc) (b r.succ) ⊆
        γ '' Set.Ioo (b s.castSucc) (b s.succ) := by
      intro r s h_nd
      rw [Set.not_disjoint_iff] at h_nd
      rcases h_nd with ⟨z₀, ⟨x₀, hx₀, rfl⟩, ⟨y₀, hy₀, hy₀_eq⟩⟩
      let i := idx r
      let j := idx s
      let U := Set.Ioo (b r.castSucc) (b r.succ)
      let U' := Set.Ioo (b s.castSucc) (b s.succ)
      have hU_sub_Ii : U ⊆ I i := fun x hx => h_sub_I r ⟨hx.1.le, hx.2.le⟩
      have hU'_sub_Ij : U' ⊆ I j := fun y hy => h_sub_I s ⟨hy.1.le, hy.2.le⟩
      have hU_disj_fr : Disjoint U (frontier (S i j)) := by
        refine (hb_gap_disj_P r).mono_right ?_
        intro x hx
        have hx_S : x ∈ S i j := (hS_compact i j).isClosed.frontier_subset hx
        exact ⟨hI_sub i hx_S.1, ⟨x, Set.mem_union_right _
          (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hx⟩⟩), rfl⟩⟩
      have hU_sub_S : U ⊆ S i j := by
        have h_int_sub : U ⊆ interior (S i j) := by
          refine isPreconnected_Ioo.subset_left_of_subset_union isOpen_interior
            (hS_compact i j).isClosed.isOpen_compl ?_ ?_ ?_
          · exact disjoint_compl_right.mono_left interior_subset
          · intro x hx
            by_cases hx_S : x ∈ S i j
            · by_cases hx_int : x ∈ interior (S i j)
              · exact Or.inl hx_int
              · exfalso
                have hx_fr : x ∈ frontier (S i j) := by
                  rw [frontier_eq_closure_inter_closure, (hS_compact i j).isClosed.closure_eq,
                    closure_compl]
                  exact ⟨hx_S, hx_int⟩
                exact Set.disjoint_left.mp hU_disj_fr hx hx_fr
            · exact Or.inr hx_S
          · refine ⟨x₀, hx₀, ?_⟩
            have hx₀_S : x₀ ∈ S i j :=
              ⟨hU_sub_Ii hx₀, ⟨y₀, hU'_sub_Ij hy₀, hy₀_eq⟩⟩
            by_contra hx₀_nint
            have hx₀_fr : x₀ ∈ frontier (S i j) := by
              rw [frontier_eq_closure_inter_closure, (hS_compact i j).isClosed.closure_eq,
                closure_compl]
              exact ⟨hx₀_S, hx₀_nint⟩
            exact Set.disjoint_left.mp hU_disj_fr hx₀ hx₀_fr
        exact h_int_sub.trans interior_subset
      let e_j := compactInjHomeo (hI_compact j) (hγ_cont.mono (hI_sub j)) (ha_inj j)
      let g_U : U → ℝ := fun x => (e_j.symm ⟨γ x.1, (hU_sub_S x.2).2⟩ : ℝ)
      have hg_U_cont : Continuous g_U := by
        refine continuous_subtype_val.comp (e_j.symm.continuous.comp ?_)
        refine Continuous.subtype_mk ?_ _
        exact continuousOn_iff_continuous_domRestrict.mp
          (hγ_cont.mono (fun x hx => hI_sub i (hU_sub_Ii hx)))
      let W : Set ℝ := Set.range g_U
      have hγ_gU : ∀ x : U, γ (g_U x) = γ x.1 := by
        intro x
        have h_app := e_j.apply_symm_apply ⟨γ x.1, (hU_sub_S x.2).2⟩
        exact congrArg Subtype.val h_app
      have hW_conn : IsPreconnected W := by
        have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
        simpa [W] using isPreconnected_range hg_U_cont
      have hy₀_mem_W : y₀ ∈ W := by
        have hx₀_g : g_U ⟨x₀, hx₀⟩ = y₀ := by
          apply ha_inj j (e_j.symm _).2 (hU'_sub_Ij hy₀)
          rw [hγ_gU ⟨x₀, hx₀⟩, hy₀_eq]
        exact ⟨⟨x₀, hx₀⟩, hx₀_g⟩
      have hW_disj_P : Disjoint W P_set := by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨x, rfl⟩ hwP
        have h_in_V : γ (g_U x) ∈ (V : Set ℂ) := by
          rw [hV_set]; exact ⟨_, hwP, rfl⟩
        rw [hγ_gU x] at h_in_V
        exact Set.disjoint_left.mp (hb_open_disj_V r) ⟨x.1, x.2, rfl⟩ h_in_V
      have hW_sub_U' : W ⊆ U' := by
        intro w hw
        constructor
        · by_contra h_le
          have h_w_le : w ≤ b s.castSucc := le_of_not_gt h_le
          have hb_mem_W : b s.castSucc ∈ W :=
            hW_conn.Icc_subset hw hy₀_mem_W ⟨h_w_le, hy₀.1.le⟩
          exact Set.disjoint_left.mp hW_disj_P hb_mem_W (hb_mem s.castSucc)
        · by_contra h_le
          have h_w_ge : b s.succ ≤ w := le_of_not_gt h_le
          have hb_mem_W : b s.succ ∈ W :=
            hW_conn.Icc_subset hy₀_mem_W hw ⟨hy₀.2.le, h_w_ge⟩
          exact Set.disjoint_left.mp hW_disj_P hb_mem_W (hb_mem s.succ)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨g_U ⟨x, hx⟩, hW_sub_U' ⟨⟨x, hx⟩, rfl⟩, hγ_gU ⟨x, hx⟩⟩
    intro r s h_nd
    exact Set.Subset.antisymm (h_half r s h_nd)
      (h_half s r (by rwa [disjoint_comm]))
  let reps : Finset (Fin M) := Finset.univ.filter (fun r : Fin M =>
    ∀ s : Fin M, s < r →
      γ '' Set.Ioo (b s.castSucc) (b s.succ) ≠ γ '' Set.Ioo (b r.castSucc) (b r.succ))
  have h0_reps : (⟨0, hM_pos⟩ : Fin M) ∈ reps := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun s hs => ?_⟩
    exact absurd hs (Nat.not_lt_zero s.1)
  let m := reps.card
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr ⟨⟨0, hM_pos⟩, h0_reps⟩
  let rep : Fin m ↪o Fin M := reps.orderEmbOfFin rfl
  let e : Fin m → ℝ → ℂ := fun k t =>
    γ ((1 - t) * b (rep k).castSucc + t * b (rep k).succ)
  have h_aff_map : ∀ (r : Fin M), Set.MapsTo
      (fun t : ℝ => (1 - t) * b r.castSucc + t * b r.succ)
      (Set.Icc 0 1) (Set.Icc (b r.castSucc) (b r.succ)) := by
    intro r t ht
    have hlt : b r.castSucc < b r.succ := hb_strict Fin.castSucc_lt_succ
    constructor <;> nlinarith [ht.1, ht.2]
  have h_aff_ioo : ∀ (r : Fin M),
      (fun t : ℝ => (1 - t) * b r.castSucc + t * b r.succ) '' Set.Ioo 0 1 =
      Set.Ioo (b r.castSucc) (b r.succ) := by
    intro r
    have hlt : b r.castSucc < b r.succ := hb_strict Fin.castSucc_lt_succ
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      constructor <;> nlinarith [ht.1, ht.2]
    · intro hx
      let t := (x - b r.castSucc) / (b r.succ - b r.castSucc)
      refine ⟨t, ⟨div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hlt),
        (div_lt_one (sub_pos.mpr hlt)).mpr (by linarith [hx.2])⟩, ?_⟩
      dsimp [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
  have h_aff_icc : ∀ (r : Fin M),
      (fun t : ℝ => (1 - t) * b r.castSucc + t * b r.succ) '' Set.Icc 0 1 =
      Set.Icc (b r.castSucc) (b r.succ) := by
    intro r
    have hlt : b r.castSucc < b r.succ := hb_strict Fin.castSucc_lt_succ
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact h_aff_map r ht
    · intro hx
      let t := (x - b r.castSucc) / (b r.succ - b r.castSucc)
      refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le,
        (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hx.2])⟩, ?_⟩
      dsimp [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
  have he_im_ioo : ∀ k : Fin m,
      e k '' Set.Ioo 0 1 = γ '' Set.Ioo (b (rep k).castSucc) (b (rep k).succ) := by
    intro k
    dsimp [e]
    rw [← Set.image_image (f := fun t => (1 - t) * b (rep k).castSucc + t * b (rep k).succ)
      (g := γ), h_aff_ioo (rep k)]
  have he_im_icc : ∀ k : Fin m,
      e k '' Set.Icc 0 1 = γ '' Set.Icc (b (rep k).castSucc) (b (rep k).succ) := by
    intro k
    dsimp [e]
    rw [← Set.image_image (f := fun t => (1 - t) * b (rep k).castSucc + t * b (rep k).succ)
      (g := γ), h_aff_icc (rep k)]
  refine ⟨⟨V, hV_card, m, hm_pos, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k
    have h_lin : Continuous (fun t : ℝ => (1 - t) * b (rep k).castSucc + t * b (rep k).succ) := by
      fun_prop
    refine hγ_cont.comp h_lin.continuousOn (fun t ht => ?_)
    have h_icc := h_aff_map (rep k) ht
    exact ⟨(hb_mem _).1.1.trans h_icc.1, h_icc.2.trans (hb_mem _).1.2⟩
  · intro k t₁ ht₁ t₂ ht₂ h_eq
    have h_inj_γ := hb_inj (rep k) (h_aff_map (rep k) ht₁) (h_aff_map (rep k) ht₂) h_eq
    have hlt : b (rep k).castSucc < b (rep k).succ := hb_strict Fin.castSucc_lt_succ
    nlinarith
  · intro k
    dsimp [e]
    have h0_eq : (1 - (0 : ℝ)) * b (rep k).castSucc + 0 * b (rep k).succ = b (rep k).castSucc := by ring
    rw [h0_eq, Finset.mem_image]
    exact ⟨b (rep k).castSucc, (Set.Finite.mem_toFinset hP_fin).mpr (hb_mem _), rfl⟩
  · intro k
    dsimp [e]
    have h1_eq : (1 - (1 : ℝ)) * b (rep k).castSucc + 1 * b (rep k).succ = b (rep k).succ := by ring
    rw [h1_eq, Finset.mem_image]
    exact ⟨b (rep k).succ, (Set.Finite.mem_toFinset hP_fin).mpr (hb_mem _), rfl⟩
  · intro k
    dsimp [e]
    have h0_eq : (1 - (0 : ℝ)) * b (rep k).castSucc + 0 * b (rep k).succ = b (rep k).castSucc := by ring
    have h1_eq : (1 - (1 : ℝ)) * b (rep k).castSucc + 1 * b (rep k).succ = b (rep k).succ := by ring
    rw [h0_eq, h1_eq]
    intro h_eq
    have h_b_eq := hb_inj (rep k) ⟨le_rfl, (hb_strict Fin.castSucc_lt_succ).le⟩
      ⟨(hb_strict Fin.castSucc_lt_succ).le, le_rfl⟩ h_eq
    exact (hb_strict Fin.castSucc_lt_succ).ne h_b_eq
  · intro k
    rw [he_im_ioo k]
    exact hb_open_disj_V (rep k)
  · intro k l hkl
    rw [he_im_ioo k, he_im_ioo l]
    by_contra h_nd
    have h_im_eq := hb_open_dichotomy (rep k) (rep l) h_nd
    have hk_mem : rep k ∈ reps := Finset.orderEmbOfFin_mem reps rfl k
    have hl_mem : rep l ∈ reps := Finset.orderEmbOfFin_mem reps rfl l
    rcases lt_trichotomy k l with h_lt | rfl | h_gt
    · exact (Finset.mem_filter.mp hl_mem).2 (rep k) (rep.strictMono h_lt) h_im_eq
    · exact hkl rfl
    · exact (Finset.mem_filter.mp hk_mem).2 (rep l) (rep.strictMono h_gt) h_im_eq.symm
  · have h_icc_eq : ∀ r : Fin M, ∃ k : Fin m,
        γ '' Set.Icc (b r.castSucc) (b r.succ) = e k '' Set.Icc 0 1 := by
      intro r
      let S_eq : Finset (Fin M) := Finset.univ.filter (fun s : Fin M =>
        γ '' Set.Ioo (b s.castSucc) (b s.succ) = γ '' Set.Ioo (b r.castSucc) (b r.succ))
      have hr_mem : r ∈ S_eq := by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩
      let s₀' := S_eq.min' ⟨r, hr_mem⟩
      have hs₀_mem : s₀' ∈ reps := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun s hs h_eq => ?_⟩
        have hs₀_S : s₀' ∈ S_eq := Finset.min'_mem S_eq ⟨r, hr_mem⟩
        have hs_S : s ∈ S_eq := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, h_eq.trans (Finset.mem_filter.mp hs₀_S).2⟩
        exact not_lt_of_ge (Finset.min'_le S_eq s hs_S) hs
      have hs₀_range : s₀' ∈ Set.range rep := by
        simpa [rep, Finset.range_orderEmbOfFin] using hs₀_mem
      rcases hs₀_range with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [he_im_icc k, hk]
      have h_oo_eq : γ '' Set.Ioo (b s₀'.castSucc) (b s₀'.succ) =
          γ '' Set.Ioo (b r.castSucc) (b r.succ) :=
        (Finset.mem_filter.mp (Finset.min'_mem S_eq ⟨r, hr_mem⟩)).2
      have h_cl_eq : ∀ q : Fin M,
          closure (γ '' Set.Ioo (b q.castSucc) (b q.succ)) =
          γ '' Set.Icc (b q.castSucc) (b q.succ) := by
        intro q
        have hq_sub : Set.Icc (b q.castSucc) (b q.succ) ⊆ Set.Icc 0 1 := fun x hx =>
          ⟨(hb_mem _).1.1.trans hx.1, hx.2.trans (hb_mem _).1.2⟩
        have hq_comp : IsCompact (γ '' Set.Icc (b q.castSucc) (b q.succ)) :=
          isCompact_Icc.image_of_continuousOn (hγ_cont.mono hq_sub)
        apply le_antisymm
        · exact hq_comp.isClosed.closure_subset_iff.mpr
            (Set.image_mono Set.Ioo_subset_Icc_self)
        · rintro _ ⟨x, hx, rfl⟩
          have h_cl_ioo : Set.Icc (b q.castSucc) (b q.succ) =
              closure (Set.Ioo (b q.castSucc) (b q.succ)) :=
            (closure_Ioo (hb_strict (Fin.castSucc_lt_succ : q.castSucc < q.succ)).ne).symm
          rw [h_cl_ioo] at hx
          have h_seq : ∃ u : ℕ → ℝ, (∀ n, u n ∈ Set.Ioo (b q.castSucc) (b q.succ)) ∧
              Tendsto u atTop (𝓝 x) :=
            mem_closure_iff_seq_limit.mp hx
          rcases h_seq with ⟨u, hu_ioo, hu_lim⟩
          refine mem_closure_iff_seq_limit.mpr ⟨fun n => γ (u n), fun n => ⟨u n, hu_ioo n, rfl⟩, ?_⟩
          exact (hγ x (hq_sub (by rwa [h_cl_ioo]))).continuousAt.tendsto.comp hu_lim
      rw [← h_cl_eq r, ← h_cl_eq s₀', h_oo_eq]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_b : x ∈ Set.Icc (b 0) (b ⟨M, Nat.lt_succ_self M⟩) := by
        simpa [hb_0, hb_M] using hx
      obtain ⟨r, hr⟩ := interval_partition_mem hM_pos hb_strict hx_b
      obtain ⟨k, hk⟩ := h_icc_eq r
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rw [← hk]
      exact ⟨x, hr, rfl⟩
    · intro hz
      rcases Set.mem_iUnion.mp hz with ⟨k, x, hx, rfl⟩
      have h_icc := h_aff_map (rep k) hx
      exact ⟨_, ⟨(hb_mem _).1.1.trans h_icc.1, h_icc.2.trans (hb_mem _).1.2⟩, rfl⟩
  · rw [hV_set]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, rfl⟩

/-! ### Section 4: Gluing Curves & Homeomorphisms to `[0, 1]` and `Circle` -/

noncomputable def gluePaths (L : ℕ) (f : Fin L → ℝ → ℂ) (t : ℝ) : ℂ :=
  if ht : 0 ≤ t then
    if hLt : t < L then
      f ⟨Nat.floor t, Nat.floor_lt ht |>.mpr hLt⟩ (t - (Nat.floor t : ℝ))
    else if hL : 0 < L then
      f ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ 1
    else 0
  else 0

lemma gluePaths_eq_on_Icc {L : ℕ} (f : Fin L → ℝ → ℂ)
    (h_match : ∀ i : Fin L, (hi : i.1 + 1 < L) → f i 1 = f ⟨i.1 + 1, hi⟩ 0)
    (i : Fin L) {t : ℝ} (ht : t ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1)) :
    gluePaths L f t = f i (t - (i : ℝ)) := by
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.1
  have ht_nonneg : 0 ≤ t := hi_nonneg.trans ht.1
  have hL_pos : 0 < L := lt_of_le_of_lt (Nat.zero_le i.1) i.2
  rcases eq_or_lt_of_le ht.2 with h_eq_end | h_lt_end
  · have ht_val : t = (i : ℝ) + 1 := h_eq_end
    have h_sub : t - (i : ℝ) = 1 := by linarith
    rw [h_sub]
    by_cases hi1 : i.1 + 1 < L
    · have ht_lt_L : t < (L : ℝ) := by
        rw [ht_val]
        exact_mod_cast hi1
      have h_fl : Nat.floor t = i.1 + 1 := by
        rw [ht_val, show (i : ℝ) + 1 = ((i.1 + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      dsimp [gluePaths]
      rw [dif_pos ht_nonneg, dif_pos ht_lt_L]
      have h_arg : t - ((Nat.floor t : ℕ) : ℝ) = 0 := by
        rw [h_fl, ht_val]; push_cast; ring
      have h_fin : (⟨Nat.floor t, Nat.floor_lt ht_nonneg |>.mpr ht_lt_L⟩ : Fin L) = ⟨i.1 + 1, hi1⟩ :=
        Fin.ext h_fl
      rw [h_fin, h_arg, ← h_match i hi1]
    · have hi1_eq : i.1 + 1 = L := by omega
      have ht_ge_L : ¬ t < (L : ℝ) := by
        rw [ht_val, not_lt]
        exact_mod_cast hi1_eq.ge
      dsimp [gluePaths]
      rw [dif_pos ht_nonneg, dif_neg ht_ge_L, dif_pos hL_pos]
      have h_fin : (⟨L - 1, Nat.sub_lt hL_pos zero_lt_one⟩ : Fin L) = i := by
        rw [Fin.ext_iff]; simp; omega
      rw [h_fin]
  · have ht_lt_L : t < (L : ℝ) := by
      have hi1_le : ((i.1 + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast i.2
      push_cast at hi1_le
      linarith
    have h_fl : Nat.floor t = i.1 := by
      rw [Nat.floor_eq_iff ht_nonneg]
      exact ⟨ht.1, h_lt_end⟩
    dsimp [gluePaths]
    rw [dif_pos ht_nonneg, dif_pos ht_lt_L]
    have h_fin : (⟨Nat.floor t, Nat.floor_lt ht_nonneg |>.mpr ht_lt_L⟩ : Fin L) = i :=
      Fin.ext h_fl
    rw [h_fin, h_fl]

lemma continuousOn_gluePaths {L : ℕ} (hL : 1 ≤ L) (f : Fin L → ℝ → ℂ)
    (hf_cont : ∀ i : Fin L, ContinuousOn (f i) (Set.Icc 0 1))
    (h_match : ∀ i : Fin L, (hi : i.1 + 1 < L) → f i 1 = f ⟨i.1 + 1, hi⟩ 0) :
    ContinuousOn (gluePaths L f) (Set.Icc 0 (L : ℝ)) := by
  have h_union : Set.Icc (0 : ℝ) (L : ℝ) = ⋃ i : Fin L, Set.Icc (i : ℝ) ((i : ℝ) + 1) := by
    ext t
    constructor
    · intro ht
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · refine Set.mem_iUnion.mpr ⟨⟨L - 1, Nat.sub_lt hL zero_lt_one⟩, ?_⟩
        have h1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
          rw [Nat.cast_sub hL, Nat.cast_one]
        rw [h1]
        constructor <;> linarith
      · have h_fl_lt : Nat.floor t < L := (Nat.floor_lt ht.1).mpr ht_lt
        refine Set.mem_iUnion.mpr ⟨⟨Nat.floor t, h_fl_lt⟩, ?_⟩
        exact ⟨Nat.floor_le ht.1, (Nat.lt_floor_add_one t).le⟩
    · intro ht
      rcases Set.mem_iUnion.mp ht with ⟨i, hi1, hi2⟩
      have h1 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.1
      have h2 : (i : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast i.2
      exact ⟨h1.trans hi1, hi2.trans h2⟩
  rw [h_union, continuousOn_iff_isClosed]
  intro K hK
  refine ⟨⋃ i : Fin L, (gluePaths L f ⁻¹' K ∩ Set.Icc (i : ℝ) ((i : ℝ) + 1)), ?_, ?_⟩
  · refine isClosed_iUnion_of_finite fun i : Fin L => ?_
    have h_piece_cont : ContinuousOn (gluePaths L f) (Set.Icc (i : ℝ) ((i : ℝ) + 1)) := by
      refine ContinuousOn.congr ?_ (fun t ht => gluePaths_eq_on_Icc f h_match i ht)
      have h_sub : Continuous (fun t : ℝ => t - (i : ℝ)) := by fun_prop
      exact (hf_cont i).comp h_sub.continuousOn (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    simpa [Set.inter_comm] using
      h_piece_cont.preimage_isClosed_of_isClosed isClosed_Icc hK
  · rw [← Set.inter_iUnion]
    simp [Set.inter_assoc]

lemma gluePaths_image {L : ℕ} (hL : 1 ≤ L) (f : Fin L → ℝ → ℂ)
    (h_match : ∀ i : Fin L, (hi : i.1 + 1 < L) → f i 1 = f ⟨i.1 + 1, hi⟩ 0) :
    gluePaths L f '' Set.Icc 0 (L : ℝ) = ⋃ i : Fin L, f i '' Set.Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · let i : Fin L := ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩
      have hi_icc : (L : ℝ) ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) := by
        have h1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL, Nat.cast_one]
        change (L : ℝ) ∈ Set.Icc ((L - 1 : ℕ) : ℝ) (((L - 1 : ℕ) : ℝ) + 1)
        rw [h1]; constructor <;> linarith
      rw [gluePaths_eq_on_Icc f h_match i hi_icc]
      exact Set.mem_iUnion.mpr ⟨i, _, ⟨by linarith [hi_icc.1], by linarith [hi_icc.2]⟩, rfl⟩
    · let i : Fin L := ⟨Nat.floor t, (Nat.floor_lt ht.1).mpr ht_lt⟩
      have hi_icc : t ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) :=
        ⟨Nat.floor_le ht.1, (Nat.lt_floor_add_one t).le⟩
      rw [gluePaths_eq_on_Icc f h_match i hi_icc]
      exact Set.mem_iUnion.mpr ⟨i, _, ⟨by linarith [hi_icc.1], by linarith [hi_icc.2]⟩, rfl⟩
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨i, s, hs, rfl⟩
    have ht_icc : (i : ℝ) + s ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht_L : (i : ℝ) + s ∈ Set.Icc 0 (L : ℝ) := by
      have h1 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.1
      have h2 : (i : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast i.2
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨(i : ℝ) + s, ht_L, ?_⟩
    rw [gluePaths_eq_on_Icc f h_match i ht_icc]
    ring_nf

lemma homeo_Icc_of_glued_path {L : ℕ} (hL : 1 ≤ L) {p : ℝ → ℂ} {K : Set ℂ}
    (hp_cont : ContinuousOn p (Set.Icc 0 (L : ℝ)))
    (hp_inj : Set.InjOn p (Set.Icc 0 (L : ℝ)))
    (hp_im : p '' Set.Icc 0 (L : ℝ) = K) :
    Nonempty (K ≃ₜ (Set.Icc (0 : ℝ) 1 : Set ℝ)) := by
  let h_im := compactInjHomeo isCompact_Icc hp_cont hp_inj
  have h_K : (p '' Set.Icc (0 : ℝ) (L : ℝ) : Set ℂ) ≃ₜ K := Homeomorph.setCongr hp_im
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let s_fun : (Set.Icc (0 : ℝ) (L : ℝ) : Set ℝ) → (Set.Icc (0 : ℝ) 1 : Set ℝ) :=
    fun x => ⟨x.1 / (L : ℝ), ⟨div_nonneg x.2.1 hL_pos.le,
      div_le_one_of_le₀ x.2.2 hL_pos.le⟩⟩
  let s_inv : (Set.Icc (0 : ℝ) 1 : Set ℝ) → (Set.Icc (0 : ℝ) (L : ℝ) : Set ℝ) :=
    fun y => ⟨y.1 * (L : ℝ), ⟨mul_nonneg y.2.1 hL_pos.le,
      by nlinarith [y.2.2]⟩⟩
  let h_scale : (Set.Icc (0 : ℝ) (L : ℝ) : Set ℝ) ≃ₜ (Set.Icc (0 : ℝ) 1 : Set ℝ) :=
    { toFun := s_fun
      invFun := s_inv
      left_inv := fun x => by ext; simp [s_fun, s_inv, hL_pos.ne']
      right_inv := fun y => by ext; simp [s_fun, s_inv, hL_pos.ne']
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.div_const _) _
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _ }
  exact ⟨h_K.symm.trans (h_im.symm.trans h_scale)⟩

lemma homeo_circle_of_glued_cycle {L : ℕ} (hL : 1 ≤ L) {p : ℝ → ℂ} {K : Set ℂ}
    (hp_cont : ContinuousOn p (Set.Icc 0 (L : ℝ)))
    (hp_per : p 0 = p (L : ℝ))
    (hp_inj : Set.InjOn p (Set.Ico 0 (L : ℝ)))
    (hp_sub : p '' Set.Icc 0 (L : ℝ) ⊆ K) :
    ∃ S : Set ℂ, S ⊆ K ∧ Nonempty (S ≃ₜ Circle) := by
  let S : Set ℂ := p '' Set.Icc 0 (L : ℝ)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have : Fact (0 < (L : ℝ)) := ⟨hL_pos⟩
  have hS_ico : S = p '' Set.Ico 0 (L : ℝ) := by
    apply le_antisymm
    · rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · exact ⟨0, ⟨le_rfl, hL_pos⟩, hp_per⟩
      · exact ⟨t, ⟨ht.1, ht_lt⟩, rfl⟩
    · exact Set.image_mono Set.Ico_subset_Icc_self
  let g : AddCircle (L : ℝ) → ℂ := AddCircle.liftIco (L : ℝ) 0 p
  have hg_cont : Continuous g :=
    AddCircle.liftIco_continuous (by simpa using hp_per) (by simpa using hp_cont)
  have hg_eq_coe : ∀ t ∈ Set.Ico (0 : ℝ) (L : ℝ), g (t : AddCircle (L : ℝ)) = p t := by
    intro t ht
    exact AddCircle.liftIco_coe_apply (by simpa using ht)
  have h_coe_surj : ∀ q : AddCircle (L : ℝ),
      ∃ t ∈ Set.Ico (0 : ℝ) (L : ℝ), (t : AddCircle (L : ℝ)) = q := by
    intro q
    let t := (AddCircle.equivIco (L : ℝ) 0 q).1
    have ht : t ∈ Set.Ico (0 : ℝ) (L : ℝ) := by
      simpa using (AddCircle.equivIco (L : ℝ) 0 q).2
    refine ⟨t, ht, ?_⟩
    apply (AddCircle.equivIco (L : ℝ) 0).injective
    have h1 := AddCircle.equivIco_coe_eq (p := (L : ℝ)) (a := (0 : ℝ)) (by simpa using ht)
    rw [h1]
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ h_eq
    obtain ⟨t₁, ht₁, rfl⟩ := h_coe_surj q₁
    obtain ⟨t₂, ht₂, rfl⟩ := h_coe_surj q₂
    rw [hg_eq_coe t₁ ht₁, hg_eq_coe t₂ ht₂] at h_eq
    have ht_eq := hp_inj ht₁ ht₂ h_eq
    rw [ht_eq]
  have hg_range : Set.range g = S := by
    rw [hS_ico]
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨t, ht, rfl⟩ := h_coe_surj q
      exact ⟨t, ht, (hg_eq_coe t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(t : AddCircle (L : ℝ)), hg_eq_coe t ht⟩
  let e_S : AddCircle (L : ℝ) ≃ S :=
    (Equiv.ofInjective g hg_inj).trans (Equiv.setCongr hg_range)
  have he_cont : Continuous e_S := by
    refine Continuous.subtype_mk hg_cont _
  have h_homeo_AC : AddCircle (L : ℝ) ≃ₜ S := Continuous.homeoOfEquivCompactToT2 he_cont
  have h_circle : AddCircle (L : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle hL_pos.ne'
  exact ⟨S, hp_sub, ⟨h_homeo_AC.symm.trans h_circle⟩⟩

/-! ### Section 5: Multigraph Dichotomy & Tree Degree Bound -/

lemma analytic_preimage_singleton_finite {γ : ℝ → ℂ}
    (hγ : AnalyticOnNhd ℝ γ (Set.Icc 0 1))
    (hnc : ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, γ s₀ ≠ γ t₀)
    (v : ℂ) :
    ({t ∈ Set.Icc (0 : ℝ) 1 | γ t = v}).Finite := by
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t = v}
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
    fun x hx => (hγ x hx).continuousAt.continuousWithinAt
  have hT_closed : IsClosed T := by
    have hT_eq : T = Set.Icc 0 1 ∩ γ ⁻¹' {v} := by ext x; simp [T]
    rw [hT_eq]
    exact hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := v))
  have hT_comp : IsCompact T := isCompact_Icc.of_isClosed_subset hT_closed (fun _ hx => hx.1)
  have h_iso : ∀ t : T, ∃ ρ > 0, Metric.ball (t : ℝ) ρ ∩ T ⊆ {(t : ℝ)} := by
    rintro ⟨t, ht⟩
    have hα : AnalyticAt ℝ (fun u => γ (t + u) - γ t) 0 :=
      ((hγ t ht.1).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)).sub analyticAt_const
    rcases hα.eventually_eq_zero_or_eventually_ne_zero with h_zero | h_ne
    · exfalso
      apply analytic_not_locally_constant_at hγ hnc ht.1
      filter_upwards [h_zero] with u hu
      exact sub_eq_zero.mp hu
    · rw [eventually_nhdsWithin_iff] at h_ne
      obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp h_ne
      refine ⟨ρ, hρ_pos, fun x hx => ?_⟩
      by_contra hx_ne
      change x ∈ Metric.ball t ρ ∧ x ∈ T at hx
      have hx_sub : x - t ∈ Metric.ball (0 : ℝ) ρ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        rw [Metric.mem_ball, Real.dist_eq] at hx
        exact hx.1
      have h_ne_0 : γ (t + (x - t)) - γ t ≠ 0 := hρ_ball hx_sub (sub_ne_zero.mpr hx_ne)
      apply h_ne_0
      rw [add_sub_cancel, hx.2.2, ht.2, sub_self]
  choose ρ hρ_pos hρ_sub using h_iso
  have h_cov : T ⊆ ⋃ t : T, Metric.ball (t : ℝ) (ρ t) :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ_pos ⟨x, hx⟩)⟩
  obtain ⟨F, hF_cov⟩ := hT_comp.elim_finite_subcover
    (fun t : T => Metric.ball (t : ℝ) (ρ t)) (fun _ => Metric.isOpen_ball) h_cov
  have h_fin_sub : T ⊆ ⋃ t ∈ F, ({(t : ℝ)} : Set ℝ) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (hF_cov hx) with ⟨t, htF, hxt⟩
    exact Set.mem_iUnion₂.mpr ⟨t, htF, hρ_sub t ⟨hxt, hx⟩⟩
  exact (F.finite_toSet.biUnion (fun _ _ => Set.finite_singleton _)).subset h_fin_sub

lemma glued_cycle_injOn {γ : ℝ → ℂ} (G : EmbeddedGraph γ) {L : ℕ} (hL : 2 ≤ L)
    (w : Fin L → ℂ) (hw_V : ∀ i, w i ∈ G.V) (hw_inj : Function.Injective w)
    (k : Fin L → Fin G.m) (hk_inj : Function.Injective k)
    (f : Fin L → ℝ → ℂ)
    (hf_inj : ∀ i, Set.InjOn (f i) (Set.Icc 0 1))
    (hf_0 : ∀ i, f i 0 = w i)
    (hf_1 : ∀ i, f i 1 = w ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)
    (hf_ioo : ∀ i, f i '' Set.Ioo 0 1 = G.e (k i) '' Set.Ioo 0 1) :
    Set.InjOn (gluePaths L f) (Set.Ico 0 (L : ℝ)) := by
  have h_match : ∀ i : Fin L, (hi : i.1 + 1 < L) → f i 1 = f ⟨i.1 + 1, hi⟩ 0 := by
    intro i hi
    rw [hf_1 i, hf_0 ⟨i.1 + 1, hi⟩]
    congr 1
    ext; simp [Nat.mod_eq_of_lt hi]
  intro t₁ ht₁ t₂ ht₂ h_eq
  have hfl₁ : Nat.floor t₁ < L := (Nat.floor_lt ht₁.1).mpr ht₁.2
  have hfl₂ : Nat.floor t₂ < L := (Nat.floor_lt ht₂.1).mpr ht₂.2
  let i₁ : Fin L := ⟨Nat.floor t₁, hfl₁⟩
  let i₂ : Fin L := ⟨Nat.floor t₂, hfl₂⟩
  let s₁ : ℝ := t₁ - (i₁ : ℝ)
  let s₂ : ℝ := t₂ - (i₂ : ℝ)
  have hs₁_ico : s₁ ∈ Set.Ico 0 1 := by
    dsimp [s₁, i₁]
    exact ⟨sub_nonneg.mpr (Nat.floor_le ht₁.1), sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t₁)⟩
  have hs₂_ico : s₂ ∈ Set.Ico 0 1 := by
    dsimp [s₂, i₂]
    exact ⟨sub_nonneg.mpr (Nat.floor_le ht₂.1), sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t₂)⟩
  have ht₁_icc : t₁ ∈ Set.Icc (i₁ : ℝ) ((i₁ : ℝ) + 1) :=
    ⟨Nat.floor_le ht₁.1, (Nat.lt_floor_add_one t₁).le⟩
  have ht₂_icc : t₂ ∈ Set.Icc (i₂ : ℝ) ((i₂ : ℝ) + 1) :=
    ⟨Nat.floor_le ht₂.1, (Nat.lt_floor_add_one t₂).le⟩
  rw [gluePaths_eq_on_Icc f h_match i₁ ht₁_icc, gluePaths_eq_on_Icc f h_match i₂ ht₂_icc] at h_eq
  change f i₁ s₁ = f i₂ s₂ at h_eq
  rcases eq_or_lt_of_le hs₁_ico.1 with hs1_0 | hs1_pos
  · rcases eq_or_lt_of_le hs₂_ico.1 with hs2_0 | hs2_pos
    · rw [← hs1_0, hf_0, ← hs2_0, hf_0] at h_eq
      have hi_eq := hw_inj h_eq
      dsimp [s₁, s₂] at hs1_0 hs2_0
      rw [hi_eq] at hs1_0
      linarith [hs1_0, hs2_0]
    · exfalso
      have h_in_V : f i₁ s₁ ∈ (G.V : Set ℂ) := by rw [← hs1_0, hf_0]; exact hw_V i₁
      have h_in_ioo : f i₂ s₂ ∈ G.e (k i₂) '' Set.Ioo 0 1 := by
        rw [← hf_ioo i₂]; exact ⟨s₂, ⟨hs2_pos, hs₂_ico.2⟩, rfl⟩
      rw [← h_eq] at h_in_ioo
      exact Set.disjoint_left.mp (G.disj_V (k i₂)) h_in_ioo h_in_V
  · rcases eq_or_lt_of_le hs₂_ico.1 with hs2_0 | hs2_pos
    · exfalso
      have h_in_V : f i₂ s₂ ∈ (G.V : Set ℂ) := by rw [← hs2_0, hf_0]; exact hw_V i₂
      have h_in_ioo : f i₁ s₁ ∈ G.e (k i₁) '' Set.Ioo 0 1 := by
        rw [← hf_ioo i₁]; exact ⟨s₁, ⟨hs1_pos, hs₁_ico.2⟩, rfl⟩
      rw [h_eq] at h_in_ioo
      exact Set.disjoint_left.mp (G.disj_V (k i₁)) h_in_ioo h_in_V
    · have h1 : f i₁ s₁ ∈ G.e (k i₁) '' Set.Ioo 0 1 := by
        rw [← hf_ioo i₁]; exact ⟨s₁, ⟨hs1_pos, hs₁_ico.2⟩, rfl⟩
      have h2 : f i₁ s₁ ∈ G.e (k i₂) '' Set.Ioo 0 1 := by
        rw [h_eq, ← hf_ioo i₂]; exact ⟨s₂, ⟨hs2_pos, hs₂_ico.2⟩, rfl⟩
      have hk_eq : k i₁ = k i₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (G.disj_edges (k i₁) (k i₂) hne) h1 h2
      have hi_eq := hk_inj hk_eq
      have h_eq' : f i₁ s₁ = f i₁ s₂ := by rw [← hi_eq] at h_eq; exact h_eq
      have hs_eq := hf_inj i₁ ⟨hs1_pos.le, hs₁_ico.2.le⟩ ⟨hs2_pos.le, hs₂_ico.2.le⟩ h_eq'
      dsimp [s₁, s₂] at hs_eq
      rw [hi_eq] at hs_eq
      linarith

lemma glued_path_injOn {γ : ℝ → ℂ} (G : EmbeddedGraph γ) {L : ℕ} (hL : 1 ≤ L)
    (w : Fin (L + 1) → ℂ) (hw_V : ∀ j, w j ∈ G.V) (hw_inj : Function.Injective w)
    (k : Fin L → Fin G.m) (hk_inj : Function.Injective k)
    (f : Fin L → ℝ → ℂ)
    (hf_inj : ∀ i, Set.InjOn (f i) (Set.Icc 0 1))
    (hf_0 : ∀ i, f i 0 = w i.castSucc)
    (hf_1 : ∀ i, f i 1 = w i.succ)
    (hf_ioo : ∀ i, f i '' Set.Ioo 0 1 = G.e (k i) '' Set.Ioo 0 1) :
    Set.InjOn (gluePaths L f) (Set.Icc 0 (L : ℝ)) := by
  have h_match : ∀ i : Fin L, (hi : i.1 + 1 < L) → f i 1 = f ⟨i.1 + 1, hi⟩ 0 := by
    intro i hi
    rw [hf_1 i, hf_0 ⟨i.1 + 1, hi⟩]
    rfl
  have h_decomp : ∀ t ∈ Set.Icc (0 : ℝ) (L : ℝ),
      ∃ i : Fin L, t ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · refine ⟨⟨L - 1, Nat.sub_lt hL zero_lt_one⟩, ?_⟩
      have h1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL, Nat.cast_one]
      change (L : ℝ) ∈ Set.Icc ((L - 1 : ℕ) : ℝ) (((L - 1 : ℕ) : ℝ) + 1)
      rw [h1]; constructor <;> linarith
    · refine ⟨⟨Nat.floor t, (Nat.floor_lt ht.1).mpr ht_lt⟩, ?_⟩
      exact ⟨Nat.floor_le ht.1, (Nat.lt_floor_add_one t).le⟩
  intro t₁ ht₁ t₂ ht₂ h_eq
  obtain ⟨i₁, hi₁⟩ := h_decomp t₁ ht₁
  obtain ⟨i₂, hi₂⟩ := h_decomp t₂ ht₂
  let s₁ : ℝ := t₁ - (i₁ : ℝ)
  let s₂ : ℝ := t₂ - (i₂ : ℝ)
  have hs₁_icc : s₁ ∈ Set.Icc 0 1 := ⟨by linarith [hi₁.1], by linarith [hi₁.2]⟩
  have hs₂_icc : s₂ ∈ Set.Icc 0 1 := ⟨by linarith [hi₂.1], by linarith [hi₂.2]⟩
  rw [gluePaths_eq_on_Icc f h_match i₁ hi₁, gluePaths_eq_on_Icc f h_match i₂ hi₂] at h_eq
  change f i₁ s₁ = f i₂ s₂ at h_eq
  have h_case : ∀ (i : Fin L) (s : ℝ), s ∈ Set.Icc 0 1 →
      (s = 0 ∨ s = 1) ∨ s ∈ Set.Ioo 0 1 := by
    intro i s hs
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · exact Or.inl (Or.inl rfl)
    · rcases eq_or_lt_of_le hs.2 with rfl | h1
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨h0, h1⟩
  have h_end_V : ∀ (i : Fin L) (s : ℝ), s = 0 ∨ s = 1 →
      ∃ j : Fin (L + 1), f i s = w j ∧ (j : ℝ) = (i : ℝ) + s := by
    intro i s hs
    rcases hs with rfl | rfl
    · exact ⟨i.castSucc, hf_0 i, by simp⟩
    · exact ⟨i.succ, hf_1 i, by simp [Fin.val_succ]⟩
  rcases h_case i₁ s₁ hs₁_icc with hs1_end | hs1_ioo
  · rcases h_case i₂ s₂ hs₂_icc with hs2_end | hs2_ioo
    · obtain ⟨j₁, hj1_eq, hj1_val⟩ := h_end_V i₁ s₁ hs1_end
      obtain ⟨j₂, hj2_eq, hj2_val⟩ := h_end_V i₂ s₂ hs2_end
      rw [hj1_eq, hj2_eq] at h_eq
      have hj_eq := hw_inj h_eq
      subst hj_eq
      linarith [hj1_val, hj2_val]
    · exfalso
      obtain ⟨j₁, hj1_eq, _⟩ := h_end_V i₁ s₁ hs1_end
      have h_in_V : f i₁ s₁ ∈ (G.V : Set ℂ) := by rw [hj1_eq]; exact hw_V j₁
      have h_in_ioo : f i₂ s₂ ∈ G.e (k i₂) '' Set.Ioo 0 1 := by
        rw [← hf_ioo i₂]; exact ⟨s₂, hs2_ioo, rfl⟩
      rw [← h_eq] at h_in_ioo
      exact Set.disjoint_left.mp (G.disj_V (k i₂)) h_in_ioo h_in_V
  · rcases h_case i₂ s₂ hs₂_icc with hs2_end | hs2_ioo
    · exfalso
      obtain ⟨j₂, hj2_eq, _⟩ := h_end_V i₂ s₂ hs2_end
      have h_in_V : f i₂ s₂ ∈ (G.V : Set ℂ) := by rw [hj2_eq]; exact hw_V j₂
      have h_in_ioo : f i₁ s₁ ∈ G.e (k i₁) '' Set.Ioo 0 1 := by
        rw [← hf_ioo i₁]; exact ⟨s₁, hs1_ioo, rfl⟩
      rw [h_eq] at h_in_ioo
      exact Set.disjoint_left.mp (G.disj_V (k i₁)) h_in_ioo h_in_V
    · have h1 : f i₁ s₁ ∈ G.e (k i₁) '' Set.Ioo 0 1 := by
        rw [← hf_ioo i₁]; exact ⟨s₁, hs1_ioo, rfl⟩
      have h2 : f i₁ s₁ ∈ G.e (k i₂) '' Set.Ioo 0 1 := by
        rw [h_eq, ← hf_ioo i₂]; exact ⟨s₂, hs2_ioo, rfl⟩
      have hk_eq : k i₁ = k i₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (G.disj_edges (k i₁) (k i₂) hne) h1 h2
      have hi_eq := hk_inj hk_eq
      subst hi_eq
      have hs_eq := hf_inj i₁ hs₁_icc hs₂_icc h_eq
      linarith

noncomputable def orientedEdge {γ : ℝ → ℂ} (G : EmbeddedGraph γ) (k : Fin G.m)
    (u : ℂ) (t : ℝ) : ℂ :=
  if G.e k 0 = u then G.e k t else G.e k (1 - t)

lemma orientedEdge_cont {γ : ℝ → ℂ} (G : EmbeddedGraph γ) (k : Fin G.m) (u : ℂ) :
    ContinuousOn (orientedEdge G k u) (Set.Icc 0 1) := by
  unfold orientedEdge
  split_ifs
  · exact G.cont k
  · exact (G.cont k).comp (continuous_const.sub continuous_id).continuousOn
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)

lemma orientedEdge_inj {γ : ℝ → ℂ} (G : EmbeddedGraph γ) (k : Fin G.m) (u : ℂ) :
    Set.InjOn (orientedEdge G k u) (Set.Icc 0 1) := by
  unfold orientedEdge
  split_ifs
  · exact G.inj k
  · intro t₁ ht₁ t₂ ht₂ h_eq
    have h_1t := G.inj k ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
      ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ h_eq
    linarith

lemma orientedEdge_zero {γ : ℝ → ℂ} (G : EmbeddedGraph γ) (k : Fin G.m) {u w : ℂ}
    (huw : ({G.e k 0, G.e k 1} : Set ℂ) = {u, w}) :
    orientedEdge G k u 0 = u := by
  unfold orientedEdge
  split_ifs with h
  · exact h
  · have hu_mem : u ∈ ({G.e k 0, G.e k 1} : Set ℂ) := by rw [huw]; exact Set.mem_insert _ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_mem
    rcases hu_mem with rfl | rfl
    · exact absurd rfl h
    · simp

lemma orientedEdge_one {γ : ℝ → ℂ} (G : EmbeddedGraph γ) (k : Fin G.m) {u w : ℂ}
    (huw : ({G.e k 0, G.e k 1} : Set ℂ) = {u, w}) (_hne : u ≠ w) :
    orientedEdge G k u 1 = w := by
  unfold orientedEdge
  split_ifs with h
  · have h1_mem : G.e k 1 ∈ ({u, w} : Set ℂ) := by rw [← huw]; exact Set.mem_insert_of_mem _ rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1_mem
    rcases h1_mem with h1 | h1
    · exact absurd (h.trans h1.symm) (G.ne k)
    · exact h1
  · have h0_mem : G.e k 0 ∈ ({u, w} : Set ℂ) := by rw [← huw]; exact Set.mem_insert _ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0_mem
    rcases h0_mem with h0 | h0
    · exact absurd h0 h
    · simpa using h0

lemma orientedEdge_image_ioo {γ : ℝ → ℂ} (G : EmbeddedGraph γ) (k : Fin G.m) (u : ℂ) :
    orientedEdge G k u '' Set.Ioo 0 1 = G.e k '' Set.Ioo 0 1 := by
  unfold orientedEdge
  split_ifs
  · rfl
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by ring_nf⟩

lemma orientedEdge_image_icc {γ : ℝ → ℂ} (G : EmbeddedGraph γ) (k : Fin G.m) (u : ℂ) :
    orientedEdge G k u '' Set.Icc 0 1 = G.e k '' Set.Icc 0 1 := by
  unfold orientedEdge
  split_ifs
  · rfl
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by ring_nf⟩

lemma circle_of_edge_cycle {γ : ℝ → ℂ} (G : EmbeddedGraph γ) {L : ℕ} (hL : 2 ≤ L)
    (w : Fin L → ℂ) (hw_V : ∀ i, w i ∈ G.V) (hw_inj : Function.Injective w)
    (idx : Fin L → Fin G.m) (hidx_inj : Function.Injective idx)
    (h_edge : ∀ i : Fin L, ({G.e (idx i) 0, G.e (idx i) 1} : Set ℂ) =
      {w i, w ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩}) :
    ∃ S : Set ℂ, S ⊆ γ '' Set.Icc 0 1 ∧ Nonempty (S ≃ₜ Circle) := by
  let f : Fin L → ℝ → ℂ := fun i => orientedEdge G (idx i) (w i)
  have hf_cont : ∀ i, ContinuousOn (f i) (Set.Icc 0 1) := fun i => orientedEdge_cont G (idx i) (w i)
  have hf_inj : ∀ i, Set.InjOn (f i) (Set.Icc 0 1) := fun i => orientedEdge_inj G (idx i) (w i)
  have hf_0 : ∀ i, f i 0 = w i := fun i => orientedEdge_zero G (idx i) (h_edge i)
  have hf_1 : ∀ i, f i 1 = w ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro i
    refine orientedEdge_one G (idx i) (h_edge i) ?_
    intro h_eq
    have h_mod := hw_inj h_eq
    have h_val : i.1 = (i.1 + 1) % L := congrArg Fin.val h_mod
    have hi_lt : i.1 < L := i.2
    by_cases h_last : i.1 + 1 < L
    · rw [Nat.mod_eq_of_lt h_last] at h_val; omega
    · have h_eq_L : i.1 + 1 = L := by omega
      rw [h_eq_L, Nat.mod_self] at h_val; omega
  have hf_ioo : ∀ i, f i '' Set.Ioo 0 1 = G.e (idx i) '' Set.Ioo 0 1 :=
    fun i => orientedEdge_image_ioo G (idx i) (w i)
  have h_match : ∀ i : Fin L, (hi : i.1 + 1 < L) → f i 1 = f ⟨i.1 + 1, hi⟩ 0 := by
    intro i hi
    rw [hf_1 i, hf_0 ⟨i.1 + 1, hi⟩]
    congr 1; ext; simp [Nat.mod_eq_of_lt hi]
  let p := gluePaths L f
  have hp_cont : ContinuousOn p (Set.Icc 0 (L : ℝ)) :=
    continuousOn_gluePaths (by omega) f hf_cont h_match
  have hp_per : p 0 = p (L : ℝ) := by
    let i0 : Fin L := ⟨0, by omega⟩
    let iL : Fin L := ⟨L - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (i0 : ℝ) ((i0 : ℝ) + 1) := by simp [i0]
    have hL_mem : (L : ℝ) ∈ Set.Icc (iL : ℝ) ((iL : ℝ) + 1) := by
      have h1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      change (L : ℝ) ∈ Set.Icc ((L - 1 : ℕ) : ℝ) (((L - 1 : ℕ) : ℝ) + 1)
      rw [h1]; constructor <;> linarith
    dsimp [p]
    rw [gluePaths_eq_on_Icc f h_match i0 h0, gluePaths_eq_on_Icc f h_match iL hL_mem]
    have hs0 : (0 : ℝ) - (i0 : ℝ) = 0 := by simp [i0]
    have hsL : (L : ℝ) - (iL : ℝ) = 1 := by
      have h1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      change (L : ℝ) - ((L - 1 : ℕ) : ℝ) = 1
      rw [h1]; ring
    rw [hs0, hsL, hf_0 i0, hf_1 iL]
    congr 1; ext; simp [i0, iL]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hp_inj : Set.InjOn p (Set.Ico 0 (L : ℝ)) :=
    glued_cycle_injOn G hL w hw_V hw_inj idx hidx_inj f hf_inj hf_0 hf_1 hf_ioo
  have hp_sub : p '' Set.Icc 0 (L : ℝ) ⊆ γ '' Set.Icc 0 1 := by
    rw [G.cover, gluePaths_image (by omega) f h_match]
    refine Set.iUnion_subset fun i => ?_
    rw [orientedEdge_image_icc]
    exact Set.subset_iUnion (fun k => G.e k '' Set.Icc 0 1) (idx i)
  exact homeo_circle_of_glued_cycle (by omega) hp_cont hp_per hp_inj hp_sub

lemma path_of_edge_walk {γ : ℝ → ℂ} (G : EmbeddedGraph γ) {L : ℕ} (hL : 1 ≤ L)
    (w : Fin (L + 1) → ℂ) (hw_V : ∀ j, w j ∈ G.V) (hw_inj : Function.Injective w)
    (idx : Fin L → Fin G.m) (hidx_inj : Function.Injective idx)
    (h_edge : ∀ i : Fin L, ({G.e (idx i) 0, G.e (idx i) 1} : Set ℂ) = {w i.castSucc, w i.succ})
    (h_surj_edges : Function.Surjective idx) :
    Nonempty ((γ '' Set.Icc 0 1 : Set ℂ) ≃ₜ (Set.Icc (0 : ℝ) 1 : Set ℝ)) := by
  let f : Fin L → ℝ → ℂ := fun i => orientedEdge G (idx i) (w i.castSucc)
  have hf_cont : ∀ i, ContinuousOn (f i) (Set.Icc 0 1) :=
    fun i => orientedEdge_cont G (idx i) (w i.castSucc)
  have hf_inj : ∀ i, Set.InjOn (f i) (Set.Icc 0 1) :=
    fun i => orientedEdge_inj G (idx i) (w i.castSucc)
  have hf_0 : ∀ i, f i 0 = w i.castSucc := fun i => orientedEdge_zero G (idx i) (h_edge i)
  have hf_1 : ∀ i, f i 1 = w i.succ := by
    intro i
    refine orientedEdge_one G (idx i) (h_edge i) ?_
    intro h_eq
    have h_fin := hw_inj h_eq
    have h_val : i.1 = i.1 + 1 := congrArg Fin.val h_fin
    omega
  have hf_ioo : ∀ i, f i '' Set.Ioo 0 1 = G.e (idx i) '' Set.Ioo 0 1 :=
    fun i => orientedEdge_image_ioo G (idx i) (w i.castSucc)
  have h_match : ∀ i : Fin L, (hi : i.1 + 1 < L) → f i 1 = f ⟨i.1 + 1, hi⟩ 0 := by
    intro i hi
    rw [hf_1 i, hf_0 ⟨i.1 + 1, hi⟩]
    rfl
  let p := gluePaths L f
  have hp_cont : ContinuousOn p (Set.Icc 0 (L : ℝ)) :=
    continuousOn_gluePaths hL f hf_cont h_match
  have hp_inj : Set.InjOn p (Set.Icc 0 (L : ℝ)) :=
    glued_path_injOn G hL w hw_V hw_inj idx hidx_inj f hf_inj hf_0 hf_1 hf_ioo
  have hp_im : p '' Set.Icc 0 (L : ℝ) = γ '' Set.Icc 0 1 := by
    rw [G.cover, gluePaths_image hL f h_match]
    apply le_antisymm
    · refine Set.iUnion_subset fun i => ?_
      rw [orientedEdge_image_icc]
      exact Set.subset_iUnion (fun k => G.e k '' Set.Icc 0 1) (idx i)
    · refine Set.iUnion_subset fun k => ?_
      obtain ⟨i, rfl⟩ := h_surj_edges k
      rw [← orientedEdge_image_icc G (idx i) (w i.castSucc)]
      exact Set.subset_iUnion (fun i => f i '' Set.Icc 0 1) i
  exact homeo_Icc_of_glued_path hL hp_cont hp_inj hp_im

def GraphAdj {γ : ℝ → ℂ} (G : EmbeddedGraph γ) (u w : G.V) : Prop :=
  ∃ k : Fin G.m, ({G.e k 0, G.e k 1} : Set ℂ) = {u.1, w.1}

lemma graphAdj_symm {γ : ℝ → ℂ} (G : EmbeddedGraph γ) {u w : G.V}
    (h : GraphAdj G u w) : GraphAdj G w u := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, by rw [hk, Set.pair_comm]⟩

lemma graphAdj_ne {γ : ℝ → ℂ} (G : EmbeddedGraph γ) {u w : G.V}
    (h : GraphAdj G u w) : u ≠ w := by
  rcases h with ⟨k, hk⟩
  intro heq
  subst heq
  have h0 : G.e k 0 ∈ ({u.1} : Set ℂ) := by
    have : G.e k 0 ∈ ({G.e k 0, G.e k 1} : Set ℂ) := Set.mem_insert _ _
    rwa [hk, Set.pair_eq_singleton] at this
  have h1 : G.e k 1 ∈ ({u.1} : Set ℂ) := by
    have : G.e k 1 ∈ ({G.e k 0, G.e k 1} : Set ℂ) := Set.mem_insert_of_mem _ rfl
    rwa [hk, Set.pair_eq_singleton] at this
  exact G.ne k (h0.trans h1.symm)

def HasWalk {γ : ℝ → ℂ} (G : EmbeddedGraph γ) (avoid : Set G.V) (u w : G.V) (n : ℕ) : Prop :=
  ∃ p : Fin (n + 1) → G.V, p 0 = u ∧ p ⟨n, Nat.lt_succ_self n⟩ = w ∧
    (∀ i : Fin n, GraphAdj G (p i.castSucc) (p i.succ)) ∧ (∀ j, p j ∉ avoid)

lemma hasWalk_shortcut {γ : ℝ → ℂ} (G : EmbeddedGraph γ) {avoid : Set G.V} {u w : G.V} :
    ∀ n, HasWalk G avoid u w n →
    ∃ n' ≤ n, ∃ p : Fin (n' + 1) → G.V,
      Function.Injective p ∧ p 0 = u ∧ p ⟨n', Nat.lt_succ_self n'⟩ = w ∧
      (∀ i : Fin n', GraphAdj G (p i.castSucc) (p i.succ)) ∧ (∀ j, p j ∉ avoid) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨p, hp0, hpn, hadj, hav⟩
    by_cases hinj : Function.Injective p
    · exact ⟨n, le_rfl, p, hinj, hp0, hpn, hadj, hav⟩
    · have h_dup : ∃ i j : Fin (n + 1), i < j ∧ p i = p j := by
        rw [Function.Injective] at hinj
        push Not at hinj
        rcases hinj with ⟨i, j, hpij, hne⟩
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact ⟨i, j, hij, hpij⟩
        · exact absurd rfl hne
        · exact ⟨j, i, hji, hpij.symm⟩
      rcases h_dup with ⟨i, j, hij, hpij⟩
      let d := j.1 - i.1
      have hd_pos : 1 ≤ d := by omega
      let n' := n - d
      have hn'_lt : n' < n := by
        have hi_lt : i.1 < n := lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.2)
        omega
      let q : Fin (n' + 1) → G.V := fun r =>
        if hr : r.1 ≤ i.1 then p ⟨r.1, by omega⟩ else p ⟨r.1 + d, by omega⟩
      have hq_walk : HasWalk G avoid u w n' := by
        refine ⟨q, ?_, ?_, ?_, ?_⟩
        · simp only [q]; split_ifs with h0
          · exact hp0
          · simp at h0
        · simp only [q]; split_ifs with hn
          · have h_last' : j.1 = n := by omega
            have h_i_eq : (⟨n', by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp at hn ⊢; omega)
            rw [h_i_eq, hpij]
            have h_j_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h_last'
            rw [h_j_eq, hpn]
          · have h_n_eq : (⟨n' + d, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
              Fin.ext (by simp at hn ⊢; omega)
            rw [h_n_eq, hpn]
        · intro r
          simp only [q]; split_ifs with h0 h1 h1'
          · exact hadj ⟨r.1, by omega⟩
          · have hr_eq : r.1 = i.1 := by simp at h0 h1; omega
            have hj_lt_n : j.1 < n := by simp at h0 h1; omega
            have h_r : (⟨(r.castSucc).1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp; exact hr_eq)
            have h_succ : (⟨(r.succ).1 + d, by omega⟩ : Fin (n + 1)) =
                ⟨j.1 + 1, Nat.succ_lt_succ hj_lt_n⟩ := Fin.ext (by simp; omega)
            rw [h_r, hpij, h_succ]
            exact hadj ⟨j.1, hj_lt_n⟩
          · exfalso; simp at h0 h1'; omega
          · have h_step := hadj ⟨r.1 + d, by omega⟩
            convert h_step using 2 <;> (apply Fin.ext; simp; try omega)
        · intro r
          dsimp [q]
          split_ifs <;> exact hav _
      obtain ⟨n'', hn''_le, p', hp'_inj, hp'0, hp'n, hp'adj, hp'av⟩ := ih n' hn'_lt hq_walk
      exact ⟨n'', hn''_le.trans hn'_lt.le, p', hp'_inj, hp'0, hp'n, hp'adj, hp'av⟩

lemma hasWalk_snoc {γ : ℝ → ℂ} (G : EmbeddedGraph γ) {avoid : Set G.V} {u x y : G.V} {n : ℕ}
    (hw : HasWalk G avoid u x n) (hy_av : y ∉ avoid) (hxy : GraphAdj G x y) :
    HasWalk G avoid u y (n + 1) := by
  rcases hw with ⟨p, hp0, hpn, hadj, hav⟩
  let q : Fin (n + 2) → G.V := fun k =>
    if hk : k.1 ≤ n then p ⟨k.1, Nat.lt_succ_of_le hk⟩ else y
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · simp only [q]; split_ifs with h0
    · exact hp0
    · simp at h0
  · simp only [q]; split_ifs with h1
    · exfalso; simp at h1
    · rfl
  · intro i
    simp only [q]; split_ifs with h0 h1 h1'
    · exact hadj ⟨i.1, by simp at h1; omega⟩
    · have hi_eq : i.1 = n := by simp at h0 h1; omega
      have h_pn : (⟨(i.castSucc).1, Nat.lt_succ_of_le h0⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (by simp; exact hi_eq)
      rw [h_pn, hpn]
      exact hxy
    · exfalso; simp at h0 h1'; omega
    · exfalso; simp at h0; omega
  · intro j
    dsimp [q]
    split_ifs
    · exact hav _
    · exact hy_av

lemma embeddedGraph_connected {γ : ℝ → ℂ} (G : EmbeddedGraph γ)
    (hγ_cont : ContinuousOn γ (Set.Icc 0 1)) (u w : G.V) :
    ∃ n, HasWalk G ∅ u w n := by
  by_contra h_none
  let V₁ : Set G.V := {x : G.V | ∃ n, HasWalk G ∅ u x n}
  have hu_V1 : u ∈ V₁ := ⟨0, fun _ => u, rfl, rfl, fun i => Fin.elim0 i, fun _ h => h⟩
  have hw_not_V1 : w ∉ V₁ := h_none
  have hV1_closed_adj : ∀ {x y : G.V}, x ∈ V₁ → GraphAdj G x y → y ∈ V₁ := by
    rintro x y ⟨n, hw⟩ hxy
    exact ⟨n + 1, hasWalk_snoc G hw (fun h => h) hxy⟩
  let S₁ : Finset (Fin G.m) := Finset.univ.filter (fun k : Fin G.m =>
    (⟨G.e k 0, G.end0 k⟩ : G.V) ∈ V₁)
  have hS1_mem : ∀ k : Fin G.m,
      (k ∈ S₁ ↔ (⟨G.e k 0, G.end0 k⟩ : G.V) ∈ V₁) ∧
      (k ∈ S₁ ↔ (⟨G.e k 1, G.end1 k⟩ : G.V) ∈ V₁) := by
    intro k
    have h0_iff : k ∈ S₁ ↔ (⟨G.e k 0, G.end0 k⟩ : G.V) ∈ V₁ := by
      simp [S₁]
    have hadj01 : GraphAdj G ⟨G.e k 0, G.end0 k⟩ ⟨G.e k 1, G.end1 k⟩ := ⟨k, rfl⟩
    refine ⟨h0_iff, ?_⟩
    rw [h0_iff]
    exact ⟨fun h0 => hV1_closed_adj h0 hadj01,
      fun h1 => hV1_closed_adj h1 (graphAdj_symm G hadj01)⟩
  let K₁ : Set ℂ := ⋃ k ∈ S₁, G.e k '' Set.Icc 0 1
  let K₂ : Set ℂ := ⋃ k ∈ S₁ᶜ, G.e k '' Set.Icc 0 1
  have hK1_closed : IsClosed K₁ :=
    isClosed_biUnion_finset fun k _ =>
      (isCompact_Icc.image_of_continuousOn (G.cont k)).isClosed
  have hK2_closed : IsClosed K₂ :=
    isClosed_biUnion_finset fun k _ =>
      (isCompact_Icc.image_of_continuousOn (G.cont k)).isClosed
  have h_cov : γ '' Set.Icc 0 1 ⊆ K₁ ∪ K₂ := by
    rw [G.cover]
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨k, hzk⟩
    by_cases hk : k ∈ S₁
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨k, hk, hzk⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_compl.mpr hk, hzk⟩)
  have h_disj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    rintro z hz1 hz2
    rcases Set.mem_iUnion₂.mp hz1 with ⟨k, hk1, t₁, ht1, rfl⟩
    rcases Set.mem_iUnion₂.mp hz2 with ⟨l, hl2, t₂, ht2, h_eq⟩
    have hl_not : l ∉ S₁ := Finset.mem_compl.mp hl2
    have hkl : k ≠ l := fun heq => hl_not (heq ▸ hk1)
    by_cases hzV : G.e k t₁ ∈ (G.V : Set ℂ)
    · have ht1_end : t₁ = 0 ∨ t₁ = 1 := by
        by_contra h_not
        have ht1_ioo : t₁ ∈ Set.Ioo 0 1 :=
          ⟨lt_of_le_of_ne ht1.1 (fun h => h_not (Or.inl h.symm)),
           lt_of_le_of_ne ht1.2 (fun h => h_not (Or.inr h))⟩
        exact Set.disjoint_left.mp (G.disj_V k) ⟨t₁, ht1_ioo, rfl⟩ hzV
      have ht2_end : t₂ = 0 ∨ t₂ = 1 := by
        by_contra h_not
        have ht2_ioo : t₂ ∈ Set.Ioo 0 1 :=
          ⟨lt_of_le_of_ne ht2.1 (fun h => h_not (Or.inl h.symm)),
           lt_of_le_of_ne ht2.2 (fun h => h_not (Or.inr h))⟩
        have hzV' : G.e l t₂ ∈ (G.V : Set ℂ) := by rw [h_eq]; exact hzV
        exact Set.disjoint_left.mp (G.disj_V l) ⟨t₂, ht2_ioo, rfl⟩ hzV'
      have h_v_in : (⟨G.e k t₁, hzV⟩ : G.V) ∈ V₁ := by
        rcases ht1_end with rfl | rfl
        · exact (hS1_mem k).1.mp hk1
        · exact (hS1_mem k).2.mp hk1
      have h_v_not : (⟨G.e k t₁, hzV⟩ : G.V) ∉ V₁ := by
        rcases ht2_end with rfl | rfl
        · intro h_mem
          apply hl_not
          refine (hS1_mem l).1.mpr ?_
          have h_sub : (⟨G.e l 0, G.end0 l⟩ : G.V) = ⟨G.e k t₁, hzV⟩ := Subtype.ext h_eq
          rw [h_sub]; exact h_mem
        · intro h_mem
          apply hl_not
          refine (hS1_mem l).2.mpr ?_
          have h_sub : (⟨G.e l 1, G.end1 l⟩ : G.V) = ⟨G.e k t₁, hzV⟩ := Subtype.ext h_eq
          rw [h_sub]; exact h_mem
      exact h_v_not h_v_in
    · have ht1_ioo : t₁ ∈ Set.Ioo 0 1 := by
        refine ⟨lt_of_le_of_ne ht1.1 ?_, lt_of_le_of_ne ht1.2 ?_⟩
        · intro h; rw [← h] at hzV; exact hzV (G.end0 k)
        · intro h; rw [h] at hzV; exact hzV (G.end1 k)
      have ht2_ioo : t₂ ∈ Set.Ioo 0 1 := by
        refine ⟨lt_of_le_of_ne ht2.1 ?_, lt_of_le_of_ne ht2.2 ?_⟩
        · intro h; exact hzV (by rw [← h_eq, ← h]; exact G.end0 l)
        · intro h; exact hzV (by rw [← h_eq, h]; exact G.end1 l)
      exact Set.disjoint_left.mp (G.disj_edges k l hkl)
        ⟨t₁, ht1_ioo, rfl⟩ ⟨t₂, ht2_ioo, h_eq⟩
  have h_in_K_dichotomy : ∀ x : G.V,
      (x ∈ V₁ → x.1 ∈ K₁) ∧ (x ∉ V₁ → x.1 ∈ K₂) := by
    intro x
    have hx_cov : x.1 ∈ ⋃ k : Fin G.m, G.e k '' Set.Icc 0 1 := by
      rw [← G.cover]; exact G.V_sub x.2
    rcases Set.mem_iUnion.mp hx_cov with ⟨k, t, ht, htk⟩
    have ht_end : t = 0 ∨ t = 1 := by
      by_contra h_not
      have ht_ioo : t ∈ Set.Ioo 0 1 :=
        ⟨lt_of_le_of_ne ht.1 (fun h => h_not (Or.inl h.symm)),
         lt_of_le_of_ne ht.2 (fun h => h_not (Or.inr h))⟩
      exact Set.disjoint_left.mp (G.disj_V k) ⟨t, ht_ioo, htk⟩ x.2
    constructor
    · intro hxV1
      have hk_S1 : k ∈ S₁ := by
        rcases ht_end with rfl | rfl
        · exact (hS1_mem k).1.mpr (by convert hxV1 using 1; exact Subtype.ext htk)
        · exact (hS1_mem k).2.mpr (by convert hxV1 using 1; exact Subtype.ext htk)
      exact Set.mem_iUnion₂.mpr ⟨k, hk_S1, t, ht, htk⟩
    · intro hxV1
      have hk_not_S1 : k ∉ S₁ := by
        rcases ht_end with rfl | rfl
        · intro hk1; apply hxV1; convert (hS1_mem k).1.mp hk1 using 1; exact Subtype.ext htk.symm
        · intro hk1; apply hxV1; convert (hS1_mem k).2.mp hk1 using 1; exact Subtype.ext htk.symm
      exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_compl.mpr hk_not_S1, t, ht, htk⟩
  have hu_K1 : u.1 ∈ K₁ := (h_in_K_dichotomy u).1 hu_V1
  have hw_K2 : w.1 ∈ K₂ := (h_in_K_dichotomy w).2 hw_not_V1
  have hK_conn : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ_cont
  have h_sub_or := (isPreconnected_iff_subset_of_disjoint_closed.mp hK_conn) K₁ K₂
    hK1_closed hK2_closed h_cov (by
      apply Set.eq_empty_of_forall_notMem
      rintro z ⟨_, hz1, hz2⟩
      exact Set.disjoint_left.mp h_disj hz1 hz2)
  rcases h_sub_or with h_sub1 | h_sub2
  · exact Set.disjoint_left.mp h_disj (h_sub1 (G.V_sub w.2)) hw_K2
  · exact Set.disjoint_left.mp h_disj hu_K1 (h_sub2 (G.V_sub u.2))

def HasCycle {γ : ℝ → ℂ} (G : EmbeddedGraph γ) : Prop :=
  ∃ (L : ℕ), 3 ≤ L ∧ ∃ (w : Fin L → G.V), Function.Injective w ∧
    ∀ i : Fin L, GraphAdj G (w i) (w ⟨(i.1 + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩)

lemma circle_of_hasCycle {γ : ℝ → ℂ} (G : EmbeddedGraph γ)
    (_h_no_para : ∀ k l : Fin G.m,
      ({G.e k 0, G.e k 1} : Set ℂ) = {G.e l 0, G.e l 1} → k = l)
    (h_cyc : HasCycle G) :
    ∃ S : Set ℂ, S ⊆ γ '' Set.Icc 0 1 ∧ Nonempty (S ≃ₜ Circle) := by
  rcases h_cyc with ⟨L, hL, w, hw_inj, hw_adj⟩
  choose idx h_idx_edge using hw_adj
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    have h_sets : ({(w i).1, (w ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩).1} : Set ℂ) =
        {(w j).1, (w ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩).1} := by
      rw [← h_idx_edge i, hij, h_idx_edge j]
    have h_wi_mem : (w i).1 ∈
        ({(w j).1, (w ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩).1} : Set ℂ) := by
      rw [← h_sets]; exact Set.mem_insert _ _
    have h_wi1_mem : (w ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩).1 ∈
        ({(w j).1, (w ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩).1} : Set ℂ) := by
      rw [← h_sets]; exact Set.mem_insert_of_mem _ rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_wi_mem h_wi1_mem
    have h_eq1 : i = j ∨ i = ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      rcases h_wi_mem with h | h
      · exact Or.inl (hw_inj (Subtype.ext h))
      · exact Or.inr (hw_inj (Subtype.ext h))
    have h_eq2 : ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = j ∨
        (⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      rcases h_wi1_mem with h | h
      · exact Or.inl (hw_inj (Subtype.ext h))
      · exact Or.inr (hw_inj (Subtype.ext h))
    rcases h_eq1 with rfl | h_i_eq
    · rfl
    · rcases h_eq2 with h_j_eq | h_same
      · exfalso
        have h1 : i.1 = (j.1 + 1) % L := congrArg Fin.val h_i_eq
        have h2 : (i.1 + 1) % L = j.1 := congrArg Fin.val h_j_eq
        have h1_lt : i.1 < L := i.2
        have h2_lt : j.1 < L := j.2
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2_lt) with hj_last | hj_lt
        · have hj1 : (j.1 + 1) % L = 0 := by
            have hj_eq : j.1 + 1 = L := hj_last
            rw [hj_eq, Nat.mod_self]
          rw [hj1] at h1
          have hi1 : (i.1 + 1) % L = 1 := by rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hi1] at h2
          omega
        · rw [Nat.mod_eq_of_lt hj_lt] at h1
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1_lt) with hi_last | hi_lt
          · have hi1 : (i.1 + 1) % L = 0 := by
              have hi_eq : i.1 + 1 = L := hi_last
              rw [hi_eq, Nat.mod_self]
            rw [hi1] at h2
            omega
          · rw [Nat.mod_eq_of_lt hi_lt] at h2
            omega
      · exfalso
        have h1 : i.1 = (j.1 + 1) % L := congrArg Fin.val h_i_eq
        have h2 : (i.1 + 1) % L = (j.1 + 1) % L := congrArg Fin.val h_same
        have h_val : i.1 = (i.1 + 1) % L := h1.trans h2.symm
        have hi_lt : i.1 < L := i.2
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi_lt) with hi_last | hi_lt'
        · have hmod : (i.1 + 1) % L = 0 := by
            have hi_eq : i.1 + 1 = L := hi_last
            rw [hi_eq, Nat.mod_self]
          omega
        · rw [Nat.mod_eq_of_lt hi_lt'] at h_val; omega
  exact circle_of_edge_cycle G (by omega) (fun i => (w i).1) (fun i => (w i).2)
    (fun i j h => hw_inj (Subtype.ext h)) idx hidx_inj h_idx_edge

lemma acyclic_degree_le_two {γ : ℝ → ℂ} (G : EmbeddedGraph γ)
    (hγ : AnalyticOnNhd ℝ γ (Set.Icc 0 1))
    (hnc : ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, γ s₀ ≠ γ t₀)
    (h_no_para : ∀ k l : Fin G.m,
      ({G.e k 0, G.e k 1} : Set ℂ) = {G.e l 0, G.e l 1} → k = l)
    (h_no_cyc : ¬ HasCycle G)
    (v : G.V) :
    (Finset.univ.filter (GraphAdj G v)).card ≤ 2 := by
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
    fun x hx => (hγ x hx).continuousAt.continuousWithinAt
  let N_v : Finset G.V := Finset.univ.filter (GraphAdj G v)
  by_cases hNv_empty : N_v = ∅
  · change N_v.card ≤ 2; rw [hNv_empty, Finset.card_empty]; norm_num
  have h_no_cross : ∀ u₁ u₂ : G.V, u₁ ∈ N_v → u₂ ∈ N_v → u₁ ≠ u₂ →
      ¬ ∃ n, HasWalk G {v} u₁ u₂ n := by
    intro u₁ u₂ hu1 hu2 hne ⟨n, hw⟩
    obtain ⟨n', _, p, hp_inj, hp0, hpn, hadj, hav⟩ := hasWalk_shortcut G n hw
    have hn'_pos : 1 ≤ n' := by
      by_contra h0
      have h_eq0 : n' = 0 := by omega
      subst h_eq0
      exact hne (hp0.symm.trans hpn)
    apply h_no_cyc
    let L := n' + 2
    let w : Fin L → G.V := fun i =>
      if hi : i.1 = 0 then v else p ⟨i.1 - 1, by omega⟩
    refine ⟨L, by omega, w, ?_, ?_⟩
    · intro i j hij
      change (if hi : i.1 = 0 then v else p ⟨i.1 - 1, by omega⟩) =
        (if hj : j.1 = 0 then v else p ⟨j.1 - 1, by omega⟩) at hij
      by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
      · exact Fin.ext (hi0.trans hj0.symm)
      · rw [dif_pos hi0, dif_neg hj0] at hij
        exact absurd hij.symm (hav ⟨j.1 - 1, by omega⟩)
      · rw [dif_neg hi0, dif_pos hj0] at hij
        exact absurd hij (hav ⟨i.1 - 1, by omega⟩)
      · rw [dif_neg hi0, dif_neg hj0] at hij
        have h_sub := hp_inj hij
        have h_val : i.1 - 1 = j.1 - 1 := congrArg Fin.val h_sub
        exact Fin.ext (by omega)
    · intro i
      change GraphAdj G (if hi : i.1 = 0 then v else p ⟨i.1 - 1, by omega⟩)
        (if hi' : (i.1 + 1) % L = 0 then v else p ⟨(i.1 + 1) % L - 1, by have := Nat.mod_lt (i.1 + 1) (by omega : 0 < L); omega⟩)
      by_cases hi0 : i.1 = 0
      · have hi1 : (i.1 + 1) % L = 1 := by rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [dif_pos hi0]
        have h_ne0 : ¬ ((i.1 + 1) % L = 0) := by omega
        rw [dif_neg h_ne0]
        have h_p0 : (⟨(i.1 + 1) % L - 1, by have := Nat.mod_lt (i.1 + 1) (by omega : 0 < L); omega⟩ : Fin (n' + 1)) = 0 := Fin.ext (by simp; omega)
        rw [h_p0, hp0]
        exact (Finset.mem_filter.mp hu1).2
      · by_cases hi_last : i.1 = n' + 1
        · have hi1 : (i.1 + 1) % L = 0 := by
            have heq : i.1 + 1 = L := by omega
            rw [heq, Nat.mod_self]
          rw [dif_neg hi0, dif_pos hi1]
          have h_pn : (⟨i.1 - 1, by omega⟩ : Fin (n' + 1)) = ⟨n', Nat.lt_succ_self n'⟩ :=
            Fin.ext (by simp; omega)
          rw [h_pn, hpn]
          exact graphAdj_symm G (Finset.mem_filter.mp hu2).2
        · have hi_lt_L : i.1 + 1 < L := by omega
          have hi1 : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt hi_lt_L
          have h_ne0 : ¬ ((i.1 + 1) % L = 0) := by omega
          rw [dif_neg hi0, dif_neg h_ne0]
          have h_step := hadj ⟨i.1 - 1, by omega⟩
          convert h_step using 2
          · apply Fin.ext; simp
          · apply Fin.ext; simp [hi1]; omega
  let W : G.V → Set G.V := fun u => {x : G.V | ∃ n, HasWalk G {v} u x n}
  have hu_in_W : ∀ u ∈ N_v, u ∈ W u := fun u hu => by
    refine ⟨0, fun _ => u, rfl, rfl, fun i => Fin.elim0 i, fun _ h => ?_⟩
    have hv_eq : u = v := h
    exact (graphAdj_ne G (Finset.mem_filter.mp hu).2).symm hv_eq
  have hW_disj : ∀ u₁ u₂, u₁ ∈ N_v → u₂ ∈ N_v → u₁ ≠ u₂ → Disjoint (W u₁) (W u₂) := by
    intro u₁ u₂ hu1 hu2 hne
    rw [Set.disjoint_left]
    rintro x ⟨n1, p1, hp1_0, hp1_n, hp1_adj, hp1_av⟩ ⟨n2, p2, hp2_0, hp2_n, hp2_adj, hp2_av⟩
    apply h_no_cross u₁ u₂ hu1 hu2 hne
    refine ⟨n1 + n2, ?_⟩
    let q : Fin (n1 + n2 + 1) → G.V := fun i =>
      if hi : i.1 ≤ n1 then p1 ⟨i.1, by omega⟩ else p2 ⟨n2 - (i.1 - n1), by omega⟩
    refine ⟨q, ?_, ?_, ?_, ?_⟩
    · dsimp only [q]
      have h0 : (0 : Fin (n1 + n2 + 1)).1 ≤ n1 := Nat.zero_le _
      rw [dif_pos h0]
      exact hp1_0
    · dsimp only [q]
      by_cases hn2 : n2 = 0
      · subst hn2
        have hle : (⟨n1 + 0, Nat.lt_succ_self (n1 + 0)⟩ : Fin (n1 + 0 + 1)).1 ≤ n1 := by simp
        rw [dif_pos hle]
        have h_eq1 : (⟨(⟨n1 + 0, Nat.lt_succ_self (n1 + 0)⟩ : Fin (n1 + 0 + 1)).1, by omega⟩ : Fin (n1 + 1)) =
            ⟨n1, Nat.lt_succ_self n1⟩ := Fin.ext (by simp)
        rw [h_eq1, hp1_n, ← hp2_n]
        exact hp2_0
      · have hgt : ¬ (⟨n1 + n2, Nat.lt_succ_self _⟩ : Fin (n1 + n2 + 1)).1 ≤ n1 := by simp; omega
        rw [dif_neg hgt]
        have h_eq0 : (⟨n2 - ((⟨n1 + n2, Nat.lt_succ_self (n1 + n2)⟩ : Fin (n1 + n2 + 1)).1 - n1), by omega⟩ : Fin (n2 + 1)) = 0 :=
          Fin.ext (by simp)
        rw [h_eq0, hp2_0]
    · intro i
      dsimp only [q]
      by_cases hi1 : i.1 + 1 ≤ n1
      · have hi0' : (i.castSucc : Fin (n1 + n2 + 1)).1 ≤ n1 := by simp; omega
        have hi1' : (i.succ : Fin (n1 + n2 + 1)).1 ≤ n1 := by simp; exact hi1
        rw [dif_pos hi0', dif_pos hi1']
        exact hp1_adj ⟨i.1, by omega⟩
      · by_cases hi0 : i.1 ≤ n1
        · have hi_eq : i.1 = n1 := by omega
          have hi0' : (i.castSucc : Fin (n1 + n2 + 1)).1 ≤ n1 := by simp; exact hi0
          have hi1' : ¬ (i.succ : Fin (n1 + n2 + 1)).1 ≤ n1 := by simp; omega
          rw [dif_pos hi0', dif_neg hi1']
          have hp1_end : p1 ⟨(i.castSucc : Fin (n1 + n2 + 1)).1, by omega⟩ =
              p2 ⟨n2, Nat.lt_succ_self n2⟩ := by
            have h1 : (⟨(i.castSucc : Fin (n1 + n2 + 1)).1, by omega⟩ : Fin (n1 + 1)) =
                ⟨n1, Nat.lt_succ_self n1⟩ := Fin.ext (by simp; exact hi_eq)
            rw [h1, hp1_n, hp2_n]
          rw [hp1_end]
          have hn2_pos : 1 ≤ n2 := by omega
          have h_step := graphAdj_symm G (hp2_adj ⟨n2 - 1, by omega⟩)
          convert h_step using 2
          · apply Fin.ext; simp; omega
          · apply Fin.ext; simp [hi_eq]
        · have hi0' : ¬ (i.castSucc : Fin (n1 + n2 + 1)).1 ≤ n1 := by simp; omega
          have hi1' : ¬ (i.succ : Fin (n1 + n2 + 1)).1 ≤ n1 := by simp; omega
          rw [dif_neg hi0', dif_neg hi1']
          have h_step := graphAdj_symm G (hp2_adj ⟨n2 - (i.1 + 1 - n1), by omega⟩)
          convert h_step using 2
          · apply Fin.ext; simp; omega
          · apply Fin.ext; simp
    · intro j
      dsimp [q]
      split_ifs <;> [exact hp1_av _; exact hp2_av _]
  let C_edges : G.V → Finset (Fin G.m) := fun u => Finset.univ.filter (fun k : Fin G.m =>
    ((⟨G.e k 0, G.end0 k⟩ : G.V) = v ∨ (⟨G.e k 0, G.end0 k⟩ : G.V) ∈ W u) ∧
    ((⟨G.e k 1, G.end1 k⟩ : G.V) = v ∨ (⟨G.e k 1, G.end1 k⟩ : G.V) ∈ W u))
  let C_set : G.V → Set ℂ := fun u => (⋃ k ∈ C_edges u, G.e k '' Set.Icc 0 1) \ {v.1}
  have hC_cover : ∀ z ∈ γ '' Set.Icc (0 : ℝ) 1 \ {v.1}, ∃ u ∈ N_v, z ∈ C_set u := by
    rintro z ⟨hzK, hzv⟩
    rw [G.cover] at hzK
    rcases Set.mem_iUnion.mp hzK with ⟨k, hzk⟩
    let a0 : G.V := ⟨G.e k 0, G.end0 k⟩
    let a1 : G.V := ⟨G.e k 1, G.end1 k⟩
    have ha_ne : a0 ≠ a1 := fun h => G.ne k (congrArg Subtype.val h)
    have h_endpoint_W : ∀ a : G.V, a ≠ v → ∃ u ∈ N_v, a ∈ W u := by
      intro a ha_ne_v
      obtain ⟨n, hw⟩ := embeddedGraph_connected G hγ_cont v a
      obtain ⟨n', _, p, hp_inj, hp0, hpn, hadj, _⟩ := hasWalk_shortcut G n hw
      have hn'_pos : 1 ≤ n' := by
        by_contra h0
        have heq0 : n' = 0 := by omega
        subst heq0
        exact ha_ne_v (hp0.symm.trans hpn).symm
      let u : G.V := p ⟨1, by omega⟩
      have hu_Nv : u ∈ N_v := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h0 := hadj ⟨0, hn'_pos⟩
        change GraphAdj G (p 0) (p ⟨1, by omega⟩) at h0
        rwa [hp0] at h0
      refine ⟨u, hu_Nv, n' - 1, ?_⟩
      let q : Fin ((n' - 1) + 1) → G.V := fun r => p ⟨r.1 + 1, by omega⟩
      refine ⟨q, rfl, ?_, ?_, ?_⟩
      · change p ⟨(n' - 1) + 1, by omega⟩ = a
        convert hpn using 1; congr 1; apply Fin.ext; simp; omega
      · intro i
        change GraphAdj G (p ⟨i.1 + 1, by omega⟩) (p ⟨(i.succ).1 + 1, by omega⟩)
        convert hadj ⟨i.1 + 1, by omega⟩ using 2 <;> (apply Fin.ext; simp)
      · intro r h_eq
        have h_fin := hp_inj (h_eq.trans hp0.symm)
        have h_val : r.1 + 1 = 0 := congrArg Fin.val h_fin
        omega
    have h_W_adj : ∀ {u x y : G.V}, x ∈ W u → y ≠ v → GraphAdj G x y → y ∈ W u := by
      rintro u x y ⟨n, hw⟩ hyv hxy
      exact ⟨n + 1, hasWalk_snoc G hw hyv hxy⟩
    by_cases ha0 : a0 = v
    · have ha1_ne : a1 ≠ v := by rw [← ha0]; exact ha_ne.symm
      have ha1_Nv : a1 ∈ N_v := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [← ha0]; exact ⟨k, rfl⟩
      refine ⟨a1, ha1_Nv, ?_, hzv⟩
      refine Set.mem_iUnion₂.mpr ⟨k, ?_, hzk⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl ha0, Or.inr (hu_in_W a1 ha1_Nv)⟩
    · obtain ⟨u, hu_Nv, ha0_W⟩ := h_endpoint_W a0 ha0
      refine ⟨u, hu_Nv, ?_, hzv⟩
      refine Set.mem_iUnion₂.mpr ⟨k, ?_, hzk⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Or.inr ha0_W, ?_⟩
      by_cases ha1 : a1 = v
      · exact Or.inl ha1
      · exact Or.inr (h_W_adj ha0_W ha1 ⟨k, rfl⟩)
  -- Disjointness of C_set u₁ and C_set u₂
  have hC_disj : ∀ u₁ u₂, u₁ ∈ N_v → u₂ ∈ N_v → u₁ ≠ u₂ → Disjoint (C_set u₁) (C_set u₂) := by
    intro u₁ u₂ hu1 hu2 hne
    rw [Set.disjoint_left]
    rintro z ⟨hz1, hzv⟩ ⟨hz2, _⟩
    rcases Set.mem_iUnion₂.mp hz1 with ⟨k₁, hk1, t₁, ht1, rfl⟩
    rcases Set.mem_iUnion₂.mp hz2 with ⟨k₂, hk2, t₂, ht2, h_eq⟩
    have hk1_mem := (Finset.mem_filter.mp hk1).2
    have hk2_mem := (Finset.mem_filter.mp hk2).2
    by_cases hzV : G.e k₁ t₁ ∈ (G.V : Set ℂ)
    · have ht1_end : t₁ = 0 ∨ t₁ = 1 := by
        by_contra h_not
        have ht1_ioo : t₁ ∈ Set.Ioo 0 1 :=
          ⟨lt_of_le_of_ne ht1.1 (fun h => h_not (Or.inl h.symm)),
           lt_of_le_of_ne ht1.2 (fun h => h_not (Or.inr h))⟩
        exact Set.disjoint_left.mp (G.disj_V k₁) ⟨t₁, ht1_ioo, rfl⟩ hzV
      have ht2_end : t₂ = 0 ∨ t₂ = 1 := by
        by_contra h_not
        have ht2_ioo : t₂ ∈ Set.Ioo 0 1 :=
          ⟨lt_of_le_of_ne ht2.1 (fun h => h_not (Or.inl h.symm)),
           lt_of_le_of_ne ht2.2 (fun h => h_not (Or.inr h))⟩
        have hzV' : G.e k₂ t₂ ∈ (G.V : Set ℂ) := by rw [h_eq]; exact hzV
        exact Set.disjoint_left.mp (G.disj_V k₂) ⟨t₂, ht2_ioo, rfl⟩ hzV'
      let zV : G.V := ⟨G.e k₁ t₁, hzV⟩
      have hzV_ne_v : zV ≠ v := fun h => hzv (congrArg Subtype.val h)
      have hzV_W1 : zV ∈ W u₁ := by
        rcases ht1_end with rfl | rfl
        · exact hk1_mem.1.resolve_left hzV_ne_v
        · exact hk1_mem.2.resolve_left hzV_ne_v
      have hzV_W2 : zV ∈ W u₂ := by
        rcases ht2_end with rfl | rfl
        · have hz2_eq : (⟨G.e k₂ 0, G.end0 k₂⟩ : G.V) = zV := Subtype.ext h_eq
          rw [← hz2_eq] at hzV_ne_v ⊢
          exact hk2_mem.1.resolve_left hzV_ne_v
        · have hz2_eq : (⟨G.e k₂ 1, G.end1 k₂⟩ : G.V) = zV := Subtype.ext h_eq
          rw [← hz2_eq] at hzV_ne_v ⊢
          exact hk2_mem.2.resolve_left hzV_ne_v
      exact Set.disjoint_left.mp (hW_disj u₁ u₂ hu1 hu2 hne) hzV_W1 hzV_W2
    · have ht1_ioo : t₁ ∈ Set.Ioo 0 1 := by
        refine ⟨lt_of_le_of_ne ht1.1 ?_, lt_of_le_of_ne ht1.2 ?_⟩
        · intro h; rw [← h] at hzV; exact hzV (G.end0 k₁)
        · intro h; rw [h] at hzV; exact hzV (G.end1 k₁)
      have ht2_ioo : t₂ ∈ Set.Ioo 0 1 := by
        refine ⟨lt_of_le_of_ne ht2.1 ?_, lt_of_le_of_ne ht2.2 ?_⟩
        · intro h; exact hzV (by rw [← h_eq, ← h]; exact G.end0 k₂)
        · intro h; exact hzV (by rw [← h_eq, h]; exact G.end1 k₂)
      have hk_eq : k₁ = k₂ := by
        by_contra hk_ne
        exact Set.disjoint_left.mp (G.disj_edges k₁ k₂ hk_ne)
          ⟨t₁, ht1_ioo, rfl⟩ ⟨t₂, ht2_ioo, h_eq⟩
      rw [← hk_eq] at hk2_mem
      have h0_ne_1 : (⟨G.e k₁ 0, G.end0 k₁⟩ : G.V) ≠ ⟨G.e k₁ 1, G.end1 k₁⟩ :=
        fun h => G.ne k₁ (congrArg Subtype.val h)
      by_cases h0v : (⟨G.e k₁ 0, G.end0 k₁⟩ : G.V) = v
      · have h1v : (⟨G.e k₁ 1, G.end1 k₁⟩ : G.V) ≠ v := fun h => h0_ne_1 (h0v.trans h.symm)
        exact Set.disjoint_left.mp (hW_disj u₁ u₂ hu1 hu2 hne)
          (hk1_mem.2.resolve_left h1v) (hk2_mem.2.resolve_left h1v)
      · exact Set.disjoint_left.mp (hW_disj u₁ u₂ hu1 hu2 hne)
          (hk1_mem.1.resolve_left h0v) (hk2_mem.1.resolve_left h0v)
  have hC_sub_K : ∀ u, C_set u ⊆ γ '' Set.Icc (0 : ℝ) 1 \ {v.1} := by
    intro u z ⟨hzU, hzv⟩
    refine ⟨?_, hzv⟩
    rw [G.cover]
    rcases Set.mem_iUnion₂.mp hzU with ⟨k, _, hzk⟩
    exact Set.mem_iUnion.mpr ⟨k, hzk⟩
  have hC_closed_compl : ∀ u ∈ N_v, IsClosed (γ '' Set.Icc (0 : ℝ) 1 \ C_set u) := by
    intro u hu
    have h_not_in_C : ∀ k ∉ C_edges u, Disjoint (G.e k '' Set.Icc 0 1 \ {v.1}) (C_set u) := by
      intro k hk
      rw [Set.disjoint_left]
      rintro z ⟨hzk, hzv⟩ hzCu
      have hz_other : ∃ u' ∈ N_v, u' ≠ u ∧ z ∈ C_set u' := by
        obtain ⟨u', hu', hzCu'⟩ := hC_cover z ⟨by rw [G.cover]; exact Set.mem_iUnion.mpr ⟨k, hzk⟩, hzv⟩
        by_cases hu_eq : u' = u
        · exfalso
          apply hk
          rcases hzCu with ⟨hzU, _⟩
          rcases Set.mem_iUnion₂.mp hzU with ⟨l, hl, t₂, ht2, h_eq2⟩
          rcases hzk with ⟨t₁, ht1, h_eq1⟩
          have h_eq : G.e k t₁ = G.e l t₂ := h_eq1.trans h_eq2.symm
          have hl_mem := (Finset.mem_filter.mp hl).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          by_cases hzV : G.e k t₁ ∈ (G.V : Set ℂ)
          · have ht1_end : t₁ = 0 ∨ t₁ = 1 := by
              by_contra h_not
              exact Set.disjoint_left.mp (G.disj_V k) ⟨t₁,
                ⟨lt_of_le_of_ne ht1.1 (fun h => h_not (Or.inl h.symm)),
                 lt_of_le_of_ne ht1.2 (fun h => h_not (Or.inr h))⟩, rfl⟩ hzV
            have ht2_end : t₂ = 0 ∨ t₂ = 1 := by
              by_contra h_not
              have hzV' : G.e l t₂ ∈ (G.V : Set ℂ) := by rw [← h_eq]; exact hzV
              exact Set.disjoint_left.mp (G.disj_V l) ⟨t₂,
                ⟨lt_of_le_of_ne ht2.1 (fun h => h_not (Or.inl h.symm)),
                 lt_of_le_of_ne ht2.2 (fun h => h_not (Or.inr h))⟩, rfl⟩ hzV'
            let zV : G.V := ⟨G.e k t₁, hzV⟩
            have hzV_ne : zV ≠ v := fun h => hzv (h_eq1.symm.trans (congrArg Subtype.val h))
            have hzV_W : zV ∈ W u := by
              rcases ht2_end with rfl | rfl
              · have h_sub : (⟨G.e l 0, G.end0 l⟩ : G.V) = zV := Subtype.ext h_eq.symm
                rw [← h_sub] at hzV_ne ⊢; exact hl_mem.1.resolve_left hzV_ne
              · have h_sub : (⟨G.e l 1, G.end1 l⟩ : G.V) = zV := Subtype.ext h_eq.symm
                rw [← h_sub] at hzV_ne ⊢; exact hl_mem.2.resolve_left hzV_ne
            have h_W_step : ∀ {x y : G.V}, x ∈ W u → y ≠ v → GraphAdj G x y → y ∈ W u := by
              rintro x y ⟨n, hw⟩ hyv hxy
              exact ⟨n + 1, hasWalk_snoc G hw hyv hxy⟩
            rcases ht1_end with rfl | rfl
            · have h0_W : (⟨G.e k 0, G.end0 k⟩ : G.V) ∈ W u := by
                have : (⟨G.e k 0, G.end0 k⟩ : G.V) = zV := Subtype.ext rfl
                rw [this]; exact hzV_W
              refine ⟨Or.inr h0_W, ?_⟩
              by_cases h1v : (⟨G.e k 1, G.end1 k⟩ : G.V) = v
              · exact Or.inl h1v
              · exact Or.inr (h_W_step h0_W h1v ⟨k, rfl⟩)
            · have h1_W : (⟨G.e k 1, G.end1 k⟩ : G.V) ∈ W u := by
                have : (⟨G.e k 1, G.end1 k⟩ : G.V) = zV := Subtype.ext rfl
                rw [this]; exact hzV_W
              refine ⟨?_, Or.inr h1_W⟩
              by_cases h0v : (⟨G.e k 0, G.end0 k⟩ : G.V) = v
              · exact Or.inl h0v
              · exact Or.inr (h_W_step h1_W h0v ⟨k, by simp [Set.pair_comm]⟩)
          · have ht1_ioo : t₁ ∈ Set.Ioo 0 1 := by
              refine ⟨lt_of_le_of_ne ht1.1 ?_, lt_of_le_of_ne ht1.2 ?_⟩
              · intro h; rw [← h] at hzV; exact hzV (G.end0 k)
              · intro h; rw [h] at hzV; exact hzV (G.end1 k)
            have ht2_ioo : t₂ ∈ Set.Ioo 0 1 := by
              refine ⟨lt_of_le_of_ne ht2.1 ?_, lt_of_le_of_ne ht2.2 ?_⟩
              · intro h; rw [← h] at h_eq; rw [h_eq] at hzV; exact hzV (G.end0 l)
              · intro h; rw [h] at h_eq; rw [h_eq] at hzV; exact hzV (G.end1 l)
            have hkl : k = l := by
              by_contra hne
              exact Set.disjoint_left.mp (G.disj_edges k l hne) ⟨t₁, ht1_ioo, rfl⟩ ⟨t₂, ht2_ioo, h_eq.symm⟩
            rw [hkl]; exact hl_mem
        · exact ⟨u', hu', hu_eq, hzCu'⟩
      rcases hz_other with ⟨u', hu', hne, hzCu'⟩
      exact Set.disjoint_left.mp (hC_disj u' u hu' hu hne) hzCu' hzCu
    have h_eq : γ '' Set.Icc (0 : ℝ) 1 \ C_set u =
        {v.1} ∪ ⋃ k ∈ (C_edges u)ᶜ, G.e k '' Set.Icc 0 1 := by
      ext z
      constructor
      · rintro ⟨hzK, hzn⟩
        by_cases hzv : z = v.1
        · exact Or.inl hzv
        · right
          rw [G.cover] at hzK
          rcases Set.mem_iUnion.mp hzK with ⟨k, hzk⟩
          refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_compl.mpr ?_, hzk⟩
          intro hkC
          exact hzn ⟨Set.mem_iUnion₂.mpr ⟨k, hkC, hzk⟩, hzv⟩
      · rintro (rfl | hzU)
        · refine ⟨G.V_sub v.2, fun h => h.2 rfl⟩
        · rcases Set.mem_iUnion₂.mp hzU with ⟨k, hk_compl, hzk⟩
          have hk_not : k ∉ C_edges u := Finset.mem_compl.mp hk_compl
          refine ⟨by rw [G.cover]; exact Set.mem_iUnion.mpr ⟨k, hzk⟩, ?_⟩
          intro hzCu
          exact Set.disjoint_left.mp (h_not_in_C k hk_not) ⟨hzk, hzCu.2⟩ hzCu
    rw [h_eq]
    refine isClosed_singleton.union (isClosed_biUnion_finset fun k _ => ?_)
    exact (isCompact_Icc.image_of_continuousOn (G.cont k)).isClosed
  -- Near v, C_set u lies in the interior of the unique edge e (edgeOf v u)
  have hC_ball : ∀ u ∈ N_v, ∃ k ∈ C_edges u, ∃ r > 0,
      C_set u ∩ Metric.ball v.1 r ⊆ G.e k '' Set.Ioo 0 1 ∧
      ({G.e k 0, G.e k 1} : Set ℂ) = {v.1, u.1} := by
    intro u hu
    obtain ⟨k₀, hk₀_pair⟩ := (Finset.mem_filter.mp hu).2
    have hk₀_C : k₀ ∈ C_edges u := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h0 : G.e k₀ 0 ∈ ({v.1, u.1} : Set ℂ) := by rw [← hk₀_pair]; exact Set.mem_insert _ _
      have h1 : G.e k₀ 1 ∈ ({v.1, u.1} : Set ℂ) := by rw [← hk₀_pair]; exact Set.mem_insert_of_mem _ rfl
      constructor
      · rcases h0 with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (by convert hu_in_W u hu using 1; exact Subtype.ext h)
      · rcases h1 with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (by convert hu_in_W u hu using 1; exact Subtype.ext h)
    let Bad : Set ℂ := {u.1} ∪ ⋃ k ∈ (C_edges u).erase k₀, G.e k '' Set.Icc 0 1
    have hBad_closed : IsClosed Bad :=
      isClosed_singleton.union (isClosed_biUnion_finset fun k _ =>
        (isCompact_Icc.image_of_continuousOn (G.cont k)).isClosed)
    have hv_not_Bad : v.1 ∉ Bad := by
      rintro (h | hzU)
      · exact graphAdj_ne G (Finset.mem_filter.mp hu).2 (Subtype.ext h)
      · rcases Set.mem_iUnion₂.mp hzU with ⟨k, hk_er, t, ht, htk⟩
        have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk_er).1
        have hk_C := (Finset.mem_filter.mp (Finset.mem_erase.mp hk_er).2).2
        have ht_end : t = 0 ∨ t = 1 := by
          by_contra h_not
          exact Set.disjoint_left.mp (G.disj_V k) ⟨t,
            ⟨lt_of_le_of_ne ht.1 (fun h => h_not (Or.inl h.symm)),
             lt_of_le_of_ne ht.2 (fun h => h_not (Or.inr h))⟩, htk⟩ v.2
        have h_pair_eq : ({G.e k 0, G.e k 1} : Set ℂ) = {v.1, u.1} := by
          have ha_ne : (⟨G.e k 0, G.end0 k⟩ : G.V) ≠ ⟨G.e k 1, G.end1 k⟩ :=
            fun h => G.ne k (congrArg Subtype.val h)
          rcases ht_end with rfl | rfl
          · have h0v : (⟨G.e k 0, G.end0 k⟩ : G.V) = v := Subtype.ext htk
            have h1_ne : (⟨G.e k 1, G.end1 k⟩ : G.V) ≠ v := by rw [← h0v]; exact ha_ne.symm
            have h1W : (⟨G.e k 1, G.end1 k⟩ : G.V) ∈ W u := hk_C.2.resolve_left h1_ne
            have h1_Nv : (⟨G.e k 1, G.end1 k⟩ : G.V) ∈ N_v := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              rw [← h0v]; exact ⟨k, rfl⟩
            have h1_eq_u : (⟨G.e k 1, G.end1 k⟩ : G.V) = u := by
              by_contra h_ne
              exact Set.disjoint_left.mp (hW_disj _ u h1_Nv hu h_ne)
                (hu_in_W _ h1_Nv) h1W
            rw [htk, show G.e k 1 = u.1 from congrArg Subtype.val h1_eq_u]
          · have h1v : (⟨G.e k 1, G.end1 k⟩ : G.V) = v := Subtype.ext htk
            have h0_ne : (⟨G.e k 0, G.end0 k⟩ : G.V) ≠ v := by rw [← h1v]; exact ha_ne
            have h0W : (⟨G.e k 0, G.end0 k⟩ : G.V) ∈ W u := hk_C.1.resolve_left h0_ne
            have h0_Nv : (⟨G.e k 0, G.end0 k⟩ : G.V) ∈ N_v := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              rw [← h1v]; exact ⟨k, by simp [Set.pair_comm]⟩
            have h0_eq_u : (⟨G.e k 0, G.end0 k⟩ : G.V) = u := by
              by_contra h_ne
              exact Set.disjoint_left.mp (hW_disj _ u h0_Nv hu h_ne)
                (hu_in_W _ h0_Nv) h0W
            rw [htk, show G.e k 0 = u.1 from congrArg Subtype.val h0_eq_u, Set.pair_comm]
        exact hk_ne (h_no_para k k₀ (h_pair_eq.trans hk₀_pair.symm))
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hBad_closed.isOpen_compl v.1 hv_not_Bad
    refine ⟨k₀, hk₀_C, r, hr_pos, ?_, hk₀_pair⟩
    rintro z ⟨⟨hzU, hzv⟩, hz_ball⟩
    have hz_not_Bad : z ∉ Bad := hr_ball hz_ball
    rcases Set.mem_iUnion₂.mp hzU with ⟨k, hkC, t, ht, rfl⟩
    have hk_eq : k = k₀ := by
      by_contra hk_ne
      exact hz_not_Bad (Or.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hk_ne, hkC⟩, t, ht, rfl⟩))
    rcases hk_eq.symm with rfl
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · intro ht0
      rw [← ht0] at hzv hz_not_Bad
      have h0_mem : G.e k₀ 0 ∈ ({v.1, u.1} : Set ℂ) := by rw [← hk₀_pair]; exact Set.mem_insert _ _
      rcases h0_mem with h | h
      · exact hzv h
      · exact hz_not_Bad (Or.inl h)
    · intro ht1
      rw [ht1] at hzv hz_not_Bad
      have h1_mem : G.e k₀ 1 ∈ ({v.1, u.1} : Set ℂ) := by rw [← hk₀_pair]; exact Set.mem_insert_of_mem _ rfl
      rcases h1_mem with h | h
      · exact hzv h
      · exact hz_not_Bad (Or.inl h)
  -- Partition [0, 1] by T ∪ {0, 1}
  let T_set : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t = v.1}
  have hT_fin : T_set.Finite := analytic_preimage_singleton_finite hγ hnc v.1
  let T_pts : Finset ℝ := hT_fin.toFinset ∪ {0, 1}
  have hT_card : 2 ≤ T_pts.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ T_pts := Finset.subset_union_right
    calc 2 = ({0, 1} : Finset ℝ).card := by norm_num
      _ ≤ T_pts.card := Finset.card_le_card hsub
  let R := T_pts.card - 1
  have hR_pos : 1 ≤ R := by omega
  have hT_eq : T_pts.card = R + 1 := by omega
  let s : Fin (R + 1) → ℝ := T_pts.orderEmbOfFin hT_eq
  have hs_strict : StrictMono s := (T_pts.orderEmbOfFin hT_eq).strictMono
  have hs_mem : ∀ q, s q ∈ Set.Icc (0 : ℝ) 1 := by
    intro q
    have hq := Finset.orderEmbOfFin_mem T_pts hT_eq q
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact ((Set.Finite.mem_toFinset hT_fin).mp h1).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h0 | h1
      · change (T_pts.orderEmbOfFin hT_eq) q ∈ Set.Icc (0 : ℝ) 1
        rw [h0]; exact ⟨le_rfl, zero_le_one⟩
      · change (T_pts.orderEmbOfFin hT_eq) q ∈ Set.Icc (0 : ℝ) 1
        rw [h1]; exact ⟨zero_le_one, le_rfl⟩
  have hs_0 : s 0 = 0 := by
    apply le_antisymm
    · have h0_in : (0 : ℝ) ∈ Set.range s := by
        rw [show Set.range s = (T_pts : Set ℝ) from Finset.range_orderEmbOfFin T_pts hT_eq]
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_insert_self 0 {1}))
      rcases h0_in with ⟨q, hq⟩
      rw [← hq]; exact hs_strict.monotone (Fin.zero_le q)
    · exact (hs_mem 0).1
  have hs_R : s ⟨R, Nat.lt_succ_self R⟩ = 1 := by
    apply le_antisymm
    · exact (hs_mem _).2
    · have h1_in : (1 : ℝ) ∈ Set.range s := by
        rw [show Set.range s = (T_pts : Set ℝ) from Finset.range_orderEmbOfFin T_pts hT_eq]
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)))
      rcases h1_in with ⟨q, hq⟩
      rw [← hq]; exact hs_strict.monotone (Fin.le_last q)
  have hs_interior_T : ∀ q : Fin (R + 1), 0 < q.1 → q.1 < R → γ (s q) = v.1 := by
    intro q hq0 hqR
    have hq_mem := Finset.orderEmbOfFin_mem T_pts hT_eq q
    rcases Finset.mem_union.mp hq_mem with h1 | h2
    · exact ((Set.Finite.mem_toFinset hT_fin).mp h1).2
    · exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h0 | h1
      · have hq_eq : q = 0 := hs_strict.injective (by rw [hs_0]; exact h0)
        have : q.1 = 0 := congrArg Fin.val hq_eq
        omega
      · have hq_eq : q = ⟨R, Nat.lt_succ_self R⟩ := hs_strict.injective (by rw [hs_R]; exact h1)
        have : q.1 = R := congrArg Fin.val hq_eq
        omega
  have hs_gap_ne_v : ∀ q : Fin R, ∀ t ∈ Set.Ioo (s q.castSucc) (s q.succ), γ t ≠ v.1 := by
    intro q t ht h_eq
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(hs_mem _).1.trans ht.1.le, ht.2.le.trans (hs_mem _).2⟩
    have ht_T : t ∈ T_pts :=
      Finset.mem_union_left _ ((Set.Finite.mem_toFinset hT_fin).mpr ⟨ht_icc, h_eq⟩)
    have ht_range : t ∈ Set.range s := by
      simpa [s, Finset.range_orderEmbOfFin] using ht_T
    rcases ht_range with ⟨j, rfl⟩
    rcases ht with ⟨h1, h2⟩
    rw [hs_strict.lt_iff_lt] at h1 h2
    change (q.castSucc : ℕ) < j.1 at h1
    change j.1 < (q.castSucc : ℕ) + 1 at h2
    omega
  -- Map each interval (s q.castSucc, s q.succ) into a unique C_set (c q)
  have hc_ex : ∀ q : Fin R, ∃ u ∈ N_v,
      γ '' Set.Ioo (s q.castSucc) (s q.succ) ⊆ C_set u := by
    intro q
    let mid := (s q.castSucc + s q.succ) / 2
    have hlt : s q.castSucc < s q.succ := hs_strict Fin.castSucc_lt_succ
    have hmid_ioo : mid ∈ Set.Ioo (s q.castSucc) (s q.succ) := by
      dsimp [mid]; constructor <;> linarith
    have hmid_icc : mid ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hs_mem _).1.trans hmid_ioo.1.le, hmid_ioo.2.le.trans (hs_mem _).2⟩
    obtain ⟨u, hu_Nv, hmid_Cu⟩ := hC_cover (γ mid)
      ⟨⟨mid, hmid_icc, rfl⟩, hs_gap_ne_v q mid hmid_ioo⟩
    refine ⟨u, hu_Nv, ?_⟩
    have h_sub_K : Set.Ioo (s q.castSucc) (s q.succ) ⊆ γ ⁻¹' (γ '' Set.Icc 0 1) :=
      fun t ht => ⟨t, ⟨(hs_mem _).1.trans ht.1.le, ht.2.le.trans (hs_mem _).2⟩, rfl⟩
    have h_ioo_conn : IsPreconnected (Set.Ioo (s q.castSucc) (s q.succ)) := isPreconnected_Ioo
    have h_cl_in_K : IsClosed (γ '' Set.Icc (0 : ℝ) 1 \ C_set u) := hC_closed_compl u hu_Nv
    -- Actually, show Ioo ⊆ γ ⁻¹' C_set u directly using IsPreconnected on γ '' Ioo
    have h_im_conn : IsPreconnected (γ '' Set.Ioo (s q.castSucc) (s q.succ)) := by
      refine h_ioo_conn.image γ (hγ_cont.mono fun t ht =>
        ⟨(hs_mem _).1.trans ht.1.le, ht.2.le.trans (hs_mem _).2⟩)
    let K_u := C_set u
    let K_other := γ '' Set.Icc (0 : ℝ) 1 \ C_set u
    have h_open_u : IsOpen (Set.Ioo (s q.castSucc) (s q.succ) ∩ γ ⁻¹' K_otherᶜ) := by
      rw [Metric.isOpen_iff]
      intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(hs_mem _).1.trans ht.1.1.le, ht.1.2.le.trans (hs_mem _).2⟩
      have h_cont_t : ContinuousAt γ t := (hγ t ht_icc).continuousAt
      have h_open_K : IsOpen K_otherᶜ := h_cl_in_K.isOpen_compl
      have h_nhds : Set.Ioo (s q.castSucc) (s q.succ) ∩ γ ⁻¹' K_otherᶜ ∈ 𝓝 t :=
        Filter.inter_mem (isOpen_Ioo.mem_nhds ht.1) (h_cont_t.preimage_mem_nhds (h_open_K.mem_nhds ht.2))
      exact Metric.mem_nhds_iff.mp h_nhds
    have h_cl_other : IsClosed (γ '' Set.Icc (0 : ℝ) 1 \ ⋃ u' ∈ N_v.erase u, C_set u') := by
      by_cases h_er : (N_v.erase u).Nonempty
      · have h_eq : γ '' Set.Icc (0 : ℝ) 1 \ ⋃ u' ∈ N_v.erase u, C_set u' =
            ⋂ u' ∈ N_v.erase u, (γ '' Set.Icc (0 : ℝ) 1 \ C_set u') := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and, Set.mem_iInter]
          exact ⟨fun ⟨hzK, hnot⟩ u' hu' => ⟨hzK, hnot u' hu'⟩,
            fun h => let ⟨u', hu'⟩ := h_er; ⟨(h u' hu').1, fun u'' hu'' => (h u'' hu'').2⟩⟩
        rw [h_eq]
        exact isClosed_biInter fun u' hu' => hC_closed_compl u' (Finset.mem_of_mem_erase hu')
      · rw [Finset.not_nonempty_iff_eq_empty] at h_er
        simp [h_er, (isCompact_Icc.image_of_continuousOn hγ_cont).isClosed]
    let K_rest := γ '' Set.Icc (0 : ℝ) 1 \ ⋃ u' ∈ N_v.erase u, C_set u'
    have h_open_other : IsOpen (Set.Ioo (s q.castSucc) (s q.succ) ∩ γ ⁻¹' K_restᶜ) := by
      rw [Metric.isOpen_iff]
      intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(hs_mem _).1.trans ht.1.1.le, ht.1.2.le.trans (hs_mem _).2⟩
      have h_cont_t : ContinuousAt γ t := (hγ t ht_icc).continuousAt
      have h_nhds : Set.Ioo (s q.castSucc) (s q.succ) ∩ γ ⁻¹' K_restᶜ ∈ 𝓝 t :=
        Filter.inter_mem (isOpen_Ioo.mem_nhds ht.1)
          (h_cont_t.preimage_mem_nhds (h_cl_other.isOpen_compl.mem_nhds ht.2))
      exact Metric.mem_nhds_iff.mp h_nhds
    have h_disj_AB : Disjoint (Set.Ioo (s q.castSucc) (s q.succ) ∩ γ ⁻¹' K_otherᶜ)
        (Set.Ioo (s q.castSucc) (s q.succ) ∩ γ ⁻¹' K_restᶜ) := by
      rw [Set.disjoint_left]
      rintro t ⟨ht_ioo, ht1⟩ ⟨_, ht2⟩
      have htK : γ t ∈ γ '' Set.Icc (0 : ℝ) 1 := h_sub_K ht_ioo
      have ht_Cu : γ t ∈ C_set u := by
        by_contra hn; exact ht1 ⟨htK, hn⟩
      have ht_rest : γ t ∈ ⋃ u' ∈ N_v.erase u, C_set u' := by
        by_contra hn; exact ht2 ⟨htK, hn⟩
      rcases Set.mem_iUnion₂.mp ht_rest with ⟨u', hu', ht_Cu'⟩
      exact Set.disjoint_left.mp (hC_disj u u' hu_Nv (Finset.mem_of_mem_erase hu')
        (Finset.ne_of_mem_erase hu').symm) ht_Cu ht_Cu'
    have h_cov_AB : Set.Ioo (s q.castSucc) (s q.succ) ⊆
        (Set.Ioo (s q.castSucc) (s q.succ) ∩ γ ⁻¹' K_otherᶜ) ∪
        (Set.Ioo (s q.castSucc) (s q.succ) ∩ γ ⁻¹' K_restᶜ) := by
      intro t ht
      have htK : γ t ∈ γ '' Set.Icc (0 : ℝ) 1 := h_sub_K ht
      obtain ⟨u', hu', ht_Cu'⟩ := hC_cover (γ t) ⟨htK, hs_gap_ne_v q t ht⟩
      by_cases hu_eq : u' = u
      · subst hu_eq
        exact Or.inl ⟨ht, fun h => h.2 ht_Cu'⟩
      · exact Or.inr ⟨ht, fun h => h.2 (Set.mem_iUnion₂.mpr ⟨u', Finset.mem_erase.mpr ⟨hu_eq, hu'⟩, ht_Cu'⟩)⟩
    have h_sub_or := h_ioo_conn.subset_or_subset h_open_u h_open_other h_disj_AB h_cov_AB
    rcases h_sub_or with h_subA | h_subB
    · rintro _ ⟨t, ht, rfl⟩
      have htA := h_subA ht
      by_contra hn
      exact htA.2 ⟨h_sub_K ht, hn⟩
    · exfalso
      have hmidB := h_subB hmid_ioo
      exact hmidB.2 ⟨⟨mid, hmid_icc, rfl⟩, fun h => by
        rcases Set.mem_iUnion₂.mp h with ⟨u', hu', hmid_Cu'⟩
        exact Set.disjoint_left.mp (hC_disj u u' hu_Nv (Finset.mem_of_mem_erase hu')
          (Finset.ne_of_mem_erase hu').symm) hmid_Cu hmid_Cu'⟩
  choose c hc_Nv hc_im using hc_ex
  have hc_surj : ∀ u ∈ N_v, ∃ q : Fin R, c q = u := by
    intro u hu
    obtain ⟨t, ht_icc, ht_eq⟩ := G.V_sub u.2
    have htu_ne : γ t ≠ v.1 := by rw [ht_eq]; exact fun h => graphAdj_ne G (Finset.mem_filter.mp hu).2 (Subtype.ext h.symm)
    have ht_s : t ∈ Set.Icc (s 0) (s ⟨R, Nat.lt_succ_self R⟩) := by
      simpa [hs_0, hs_R] using ht_icc
    obtain ⟨q, hq⟩ := interval_partition_mem hR_pos hs_strict ht_s
    by_cases h_end0 : t = 0
    · refine ⟨⟨0, hR_pos⟩, ?_⟩
      by_contra h_ne
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h_open_Cu : (γ '' Set.Icc (0 : ℝ) 1 \ C_set u)ᶜ ∈ 𝓝 (γ 0) :=
        (hC_closed_compl u hu).isOpen_compl.mem_nhds (fun h => h.2 (by
          rw [← h_end0, ht_eq]
          obtain ⟨k, _, r, _, _, hk_pair⟩ := hC_ball u hu
          -- Actually u.1 ∈ C_set u directly!
          have hu_in : u.1 ∈ C_set u := by
            refine ⟨Set.mem_iUnion₂.mpr ⟨k, ?_, ?_⟩, fun h => graphAdj_ne G (Finset.mem_filter.mp hu).2 (Subtype.ext (Set.mem_singleton_iff.mp h).symm)⟩
            · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              have h0 : G.e k 0 ∈ ({v.1, u.1} : Set ℂ) := by rw [← hk_pair]; exact Set.mem_insert _ _
              have h1 : G.e k 1 ∈ ({v.1, u.1} : Set ℂ) := by rw [← hk_pair]; exact Set.mem_insert_of_mem _ rfl
              constructor
              · rcases h0 with h | h
                · exact Or.inl (Subtype.ext h)
                · exact Or.inr (by convert hu_in_W u hu using 1; exact Subtype.ext h)
              · rcases h1 with h | h
                · exact Or.inl (Subtype.ext h)
                · exact Or.inr (by convert hu_in_W u hu using 1; exact Subtype.ext h)
            · have hu_mem : u.1 ∈ ({G.e k 0, G.e k 1} : Set ℂ) := by rw [hk_pair]; exact Set.mem_insert_of_mem _ rfl
              rcases hu_mem with hu0 | hu1
              · exact ⟨0, ⟨le_rfl, zero_le_one⟩, hu0.symm⟩
              · exact ⟨1, ⟨zero_le_one, le_rfl⟩, hu1.symm⟩
          exact hu_in))
      have h_near := (hγ 0 h0_mem).continuousAt.preimage_mem_nhds h_open_Cu
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp h_near
      let x := min (δ / 2) ((s (⟨0, hR_pos⟩ : Fin R).succ) / 2)
      have hx_ioo : x ∈ Set.Ioo (s (⟨0, hR_pos⟩ : Fin R).castSucc) (s (⟨0, hR_pos⟩ : Fin R).succ) := by
        have hs0_eq : s (⟨0, hR_pos⟩ : Fin R).castSucc = 0 := hs_0
        have hs1_pos : 0 < s (⟨0, hR_pos⟩ : Fin R).succ := by
          rw [← hs_0]; exact hs_strict (show (0 : Fin (R + 1)) < (⟨0, hR_pos⟩ : Fin R).succ by simp [Fin.lt_def])
        rw [hs0_eq]
        exact ⟨lt_min (half_pos hδ_pos) (half_pos hs1_pos),
          lt_of_le_of_lt (min_le_right _ _) (half_lt_self hs1_pos)⟩
      have hx_ball : x ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by
          have hs1_pos : 0 < s (⟨0, hR_pos⟩ : Fin R).succ := by
            rw [← hs_0]; exact hs_strict (show (0 : Fin (R + 1)) < (⟨0, hR_pos⟩ : Fin R).succ by simp [Fin.lt_def])
          exact lt_min (half_pos hδ_pos) (half_pos hs1_pos))]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have hx_Cu : γ x ∈ C_set u := by
        by_contra hn
        exact hδ_ball hx_ball ⟨⟨x, ⟨(hs_mem _).1.trans hx_ioo.1.le, hx_ioo.2.le.trans (hs_mem _).2⟩, rfl⟩, hn⟩
      have hx_C0 : γ x ∈ C_set (c ⟨0, hR_pos⟩) := hc_im ⟨0, hR_pos⟩ ⟨x, hx_ioo, rfl⟩
      exact Set.disjoint_left.mp (hC_disj (c ⟨0, hR_pos⟩) u (hc_Nv _) hu h_ne) hx_C0 hx_Cu
    · by_cases h_end1 : t = 1
      · refine ⟨⟨R - 1, Nat.sub_lt hR_pos zero_lt_one⟩, ?_⟩
        by_contra h_ne
        let qL : Fin R := ⟨R - 1, Nat.sub_lt hR_pos zero_lt_one⟩
        have hqL_succ : s qL.succ = 1 := by
          have : qL.succ = ⟨R, Nat.lt_succ_self R⟩ := Fin.ext (by simp [qL]; omega)
          rw [this, hs_R]
        have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
        have h_open_Cu : (γ '' Set.Icc (0 : ℝ) 1 \ C_set u)ᶜ ∈ 𝓝 (γ 1) :=
          (hC_closed_compl u hu).isOpen_compl.mem_nhds (fun h => h.2 (by
            rw [← h_end1, ht_eq]
            obtain ⟨k, _, r, _, _, hk_pair⟩ := hC_ball u hu
            refine ⟨Set.mem_iUnion₂.mpr ⟨k, ?_, ?_⟩, fun h => graphAdj_ne G (Finset.mem_filter.mp hu).2 (Subtype.ext (Set.mem_singleton_iff.mp h).symm)⟩
            · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              have h0 : G.e k 0 ∈ ({v.1, u.1} : Set ℂ) := by rw [← hk_pair]; exact Set.mem_insert _ _
              have h1 : G.e k 1 ∈ ({v.1, u.1} : Set ℂ) := by rw [← hk_pair]; exact Set.mem_insert_of_mem _ rfl
              constructor
              · rcases h0 with h | h
                · exact Or.inl (Subtype.ext h)
                · exact Or.inr (by convert hu_in_W u hu using 1; exact Subtype.ext h)
              · rcases h1 with h | h
                · exact Or.inl (Subtype.ext h)
                · exact Or.inr (by convert hu_in_W u hu using 1; exact Subtype.ext h)
            · have hu_mem : u.1 ∈ ({G.e k 0, G.e k 1} : Set ℂ) := by rw [hk_pair]; exact Set.mem_insert_of_mem _ rfl
              rcases hu_mem with hu0 | hu1
              · exact ⟨0, ⟨le_rfl, zero_le_one⟩, hu0.symm⟩
              · exact ⟨1, ⟨zero_le_one, le_rfl⟩, hu1.symm⟩))
        have h_near := (hγ 1 h1_mem).continuousAt.preimage_mem_nhds h_open_Cu
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp h_near
        have hqL_lt : s qL.castSucc < 1 := by rw [← hqL_succ]; exact hs_strict Fin.castSucc_lt_succ
        let x := max (1 - δ / 2) ((s qL.castSucc + 1) / 2)
        have hx_ioo : x ∈ Set.Ioo (s qL.castSucc) (s qL.succ) := by
          rw [hqL_succ]
          exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
        have hx_ball : x ∈ Metric.ball (1 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor
          · linarith [le_max_left (1 - δ / 2) ((s qL.castSucc + 1) / 2)]
          · linarith [max_lt (by linarith : 1 - δ / 2 < 1) (by linarith : (s qL.castSucc + 1) / 2 < 1)]
        have hx_Cu : γ x ∈ C_set u := by
          by_contra hn
          exact hδ_ball hx_ball ⟨⟨x, ⟨(hs_mem _).1.trans hx_ioo.1.le, hx_ioo.2.le.trans (hs_mem _).2⟩, rfl⟩, hn⟩
        have hx_Cq : γ x ∈ C_set (c qL) := hc_im qL ⟨x, hx_ioo, rfl⟩
        exact Set.disjoint_left.mp (hC_disj (c qL) u (hc_Nv qL) hu h_ne) hx_Cq hx_Cu
      · have ht_not_T : t ∉ T_pts := by
          intro htT
          rcases Finset.mem_union.mp htT with h1 | h2
          · exact htu_ne ((Set.Finite.mem_toFinset hT_fin).mp h1).2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with rfl | rfl <;> contradiction
        have ht_not_range : t ∉ Set.range s := by
          simpa [s, Finset.range_orderEmbOfFin] using ht_not_T
        have ht_ioo : t ∈ Set.Ioo (s q.castSucc) (s q.succ) :=
          ⟨lt_of_le_of_ne hq.1 (fun h => ht_not_range ⟨q.castSucc, h⟩),
           lt_of_le_of_ne hq.2 (fun h => ht_not_range ⟨q.succ, h.symm⟩)⟩
        have ht_Cq : γ t ∈ C_set (c q) := hc_im q ⟨t, ht_ioo, rfl⟩
        -- u.1 ∈ C_set u, and C_set are disjoint!
        obtain ⟨k, _, _, _, _, hk_pair⟩ := hC_ball u hu
        have hu_in : u.1 ∈ C_set u := by
          refine ⟨Set.mem_iUnion₂.mpr ⟨k, ?_, ?_⟩, fun h => graphAdj_ne G (Finset.mem_filter.mp hu).2 (Subtype.ext (Set.mem_singleton_iff.mp h).symm)⟩
          · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            have h0 : G.e k 0 ∈ ({v.1, u.1} : Set ℂ) := by rw [← hk_pair]; exact Set.mem_insert _ _
            have h1 : G.e k 1 ∈ ({v.1, u.1} : Set ℂ) := by rw [← hk_pair]; exact Set.mem_insert_of_mem _ rfl
            constructor
            · rcases h0 with h | h
              · exact Or.inl (Subtype.ext h)
              · exact Or.inr (by convert hu_in_W u hu using 1; exact Subtype.ext h)
            · rcases h1 with h | h
              · exact Or.inl (Subtype.ext h)
              · exact Or.inr (by convert hu_in_W u hu using 1; exact Subtype.ext h)
          · have hu_mem : u.1 ∈ ({G.e k 0, G.e k 1} : Set ℂ) := by rw [hk_pair]; exact Set.mem_insert_of_mem _ rfl
            rcases hu_mem with hu0 | hu1
            · exact ⟨0, ⟨le_rfl, zero_le_one⟩, hu0.symm⟩
            · exact ⟨1, ⟨zero_le_one, le_rfl⟩, hu1.symm⟩
        refine ⟨q, ?_⟩
        by_contra h_ne
        rw [ht_eq] at ht_Cq
        exact Set.disjoint_left.mp (hC_disj (c q) u (hc_Nv q) hu h_ne) ht_Cq hu_in
  -- Transition uniqueness via analytic_half_branch_lemma part (b)
  let HasTrans : G.V → G.V → Prop := fun u w =>
    ∃ q : Fin R, ∃ hq : q.1 + 1 < R,
      (c q = u ∧ c ⟨q.1 + 1, hq⟩ = w) ∨ (c q = w ∧ c ⟨q.1 + 1, hq⟩ = u)
  have h_trans_symm : ∀ u w, HasTrans u w → HasTrans w u := by
    rintro u w ⟨q, hq, h | h⟩
    · exact ⟨q, hq, Or.inr h⟩
    · exact ⟨q, hq, Or.inl h⟩
  have h_trans_uniq : ∀ u w₁ w₂ : G.V, u ∈ N_v → w₁ ∈ N_v → w₂ ∈ N_v →
      u ≠ w₁ → u ≠ w₂ → HasTrans u w₁ → HasTrans u w₂ → w₁ = w₂ := by
    intro u w₁ w₂ hu hw1 hw2 huw1 huw2 ht1 ht2
    obtain ⟨k₀, _, r, hr_pos, hr_sub, hk₀_pair⟩ := hC_ball u hu
    let e₀ := orientedEdge G k₀ v.1
    have he₀_0 : e₀ 0 = v.1 := orientedEdge_zero G k₀ hk₀_pair
    have he₀_cont : ContinuousOn e₀ (Set.Icc 0 1) := orientedEdge_cont G k₀ v.1
    have he₀_inj : Set.InjOn e₀ (Set.Icc 0 1) := orientedEdge_inj G k₀ v.1
    have he₀_ioo : e₀ '' Set.Ioo 0 1 = G.e k₀ '' Set.Ioo 0 1 := orientedEdge_image_ioo G k₀ v.1
    let h_u := compactInjHomeo isCompact_Icc he₀_cont he₀_inj
    have h_half_setup : ∀ (w : G.V), HasTrans u w → u ≠ w →
        ∃ (α : ℝ → ℂ) (ε : ℝ), 0 < ε ∧ AnalyticAt ℝ α 0 ∧ ContinuousOn α (Set.Icc 0 ε) ∧
          (¬ ∀ᶠ x in 𝓝 (0 : ℝ), α x = α 0) ∧ α 0 = v.1 ∧
          (∀ x ∈ Set.Ioo 0 ε, α x ∈ C_set u ∩ Metric.ball v.1 r) ∧
          (∀ x ∈ Set.Ioo (-ε) 0, α x ∈ C_set w) := by
      rintro w ⟨q, hq, ⟨hcL, hcR⟩ | ⟨hcL, hcR⟩⟩ huw
      · let q' : Fin R := ⟨q.1 + 1, hq⟩
        let t₀ := s q.succ
        have ht₀_eq : γ t₀ = v.1 := hs_interior_T q.succ (by simp [Fin.val_succ]) (by simp [Fin.val_succ]; omega)
        have ht₀_icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := hs_mem _
        have h_lt1 : s q.castSucc < t₀ := hs_strict Fin.castSucc_lt_succ
        have h_lt2 : t₀ < s q'.succ := by
          have : q.succ = q'.castSucc := Fin.ext rfl
          dsimp only [t₀]; rw [this]; exact hs_strict Fin.castSucc_lt_succ
        let α : ℝ → ℂ := fun x => γ (t₀ - x)
        have hα_an : AnalyticAt ℝ α 0 :=
          (hγ t₀ ht₀_icc).comp_of_eq (analyticAt_const.sub analyticAt_id) (by simp)
        have hα_nc : ¬ ∀ᶠ x in 𝓝 (0 : ℝ), α x = α 0 := by
          intro h_ev
          apply analytic_not_locally_constant_at hγ hnc ht₀_icc
          have h_neg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
            simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto
          filter_upwards [h_neg.eventually h_ev] with x hx
          simpa [α, sub_eq_add_neg] using hx
        have h_near : ∀ᶠ x in 𝓝 (0 : ℝ), α x ∈ Metric.ball v.1 r :=
          hα_an.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by
            have hα0 : α 0 = v.1 := by simpa [α] using ht₀_eq
            rw [hα0]
            exact Metric.mem_ball_self hr_pos))
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp h_near
        let ε := min (δ / 2) (min (t₀ - s q.castSucc) (s q'.succ - t₀))
        have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (lt_min (sub_pos.mpr h_lt1) (sub_pos.mpr h_lt2))
        have hα_cont : ContinuousOn α (Set.Icc 0 ε) := by
          refine hγ_cont.comp (continuous_const.sub continuous_id).continuousOn (fun x hx => ?_)
          have h_sub_ge : s q.castSucc ≤ t₀ - x := by
            linarith [hx.2, min_le_right (δ / 2) (min (t₀ - s q.castSucc) (s q'.succ - t₀)),
              min_le_left (t₀ - s q.castSucc) (s q'.succ - t₀)]
          exact ⟨(hs_mem _).1.trans h_sub_ge, (by linarith [hx.1] : t₀ - x ≤ t₀).trans ht₀_icc.2⟩
        refine ⟨α, ε, hε_pos, hα_an, hα_cont, hα_nc, by simpa [α] using ht₀_eq, ?_, ?_⟩
        · intro x hx
          refine ⟨?_, ?_⟩
          · rw [← hcL]
            refine hc_im q ⟨t₀ - x, ⟨?_, ?_⟩, rfl⟩
            · linarith [hx.2, min_le_right (δ / 2) (min (t₀ - s q.castSucc) (s q'.succ - t₀)),
                min_le_left (t₀ - s q.castSucc) (s q'.succ - t₀)]
            · linarith [hx.1]
          · apply hδ_ball
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
            exact lt_of_lt_of_le hx.2 ((min_le_left _ _).trans (half_lt_self hδ_pos).le)
        · intro x hx
          rw [← hcR]
          refine hc_im q' ⟨t₀ - x, ⟨?_, ?_⟩, rfl⟩
          · have : q.succ = q'.castSucc := Fin.ext rfl
            rw [← this]; linarith [hx.2]
          · linarith [hx.1, min_le_right (δ / 2) (min (t₀ - s q.castSucc) (s q'.succ - t₀)),
              min_le_right (t₀ - s q.castSucc) (s q'.succ - t₀)]
      · let q' : Fin R := ⟨q.1 + 1, hq⟩
        let t₀ := s q.succ
        have ht₀_eq : γ t₀ = v.1 := hs_interior_T q.succ (by simp [Fin.val_succ]) (by simp [Fin.val_succ]; omega)
        have ht₀_icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := hs_mem _
        have h_lt1 : s q.castSucc < t₀ := hs_strict Fin.castSucc_lt_succ
        have h_lt2 : t₀ < s q'.succ := by
          have : q.succ = q'.castSucc := Fin.ext rfl
          dsimp only [t₀]; rw [this]; exact hs_strict Fin.castSucc_lt_succ
        let α : ℝ → ℂ := fun x => γ (t₀ + x)
        have hα_an : AnalyticAt ℝ α 0 :=
          (hγ t₀ ht₀_icc).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
        have hα_nc : ¬ ∀ᶠ x in 𝓝 (0 : ℝ), α x = α 0 := by
          simpa [α] using analytic_not_locally_constant_at hγ hnc ht₀_icc
        have h_near : ∀ᶠ x in 𝓝 (0 : ℝ), α x ∈ Metric.ball v.1 r :=
          hα_an.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by
            have hα0 : α 0 = v.1 := by simpa [α] using ht₀_eq
            rw [hα0]
            exact Metric.mem_ball_self hr_pos))
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp h_near
        let ε := min (δ / 2) (min (t₀ - s q.castSucc) (s q'.succ - t₀))
        have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (lt_min (sub_pos.mpr h_lt1) (sub_pos.mpr h_lt2))
        have hα_cont : ContinuousOn α (Set.Icc 0 ε) := by
          refine hγ_cont.comp (continuous_const.add continuous_id).continuousOn (fun x hx => ?_)
          have h_add_le : t₀ + x ≤ s q'.succ := by
            linarith [hx.2, min_le_right (δ / 2) (min (t₀ - s q.castSucc) (s q'.succ - t₀)),
              min_le_right (t₀ - s q.castSucc) (s q'.succ - t₀)]
          exact ⟨ht₀_icc.1.trans (by linarith [hx.1]), h_add_le.trans (hs_mem _).2⟩
        refine ⟨α, ε, hε_pos, hα_an, hα_cont, hα_nc, by simpa [α] using ht₀_eq, ?_, ?_⟩
        · intro x hx
          refine ⟨?_, ?_⟩
          · rw [← hcR]
            refine hc_im q' ⟨t₀ + x, ⟨?_, ?_⟩, rfl⟩
            · have : q.succ = q'.castSucc := Fin.ext rfl
              rw [← this]; linarith [hx.1]
            · linarith [hx.2, min_le_right (δ / 2) (min (t₀ - s q.castSucc) (s q'.succ - t₀)),
                min_le_right (t₀ - s q.castSucc) (s q'.succ - t₀)]
          · apply hδ_ball
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
            exact lt_of_lt_of_le hx.2 ((min_le_left _ _).trans (half_lt_self hδ_pos).le)
        · intro x hx
          rw [← hcL]
          refine hc_im q ⟨t₀ + x, ⟨?_, ?_⟩, rfl⟩
          · linarith [hx.1, min_le_right (δ / 2) (min (t₀ - s q.castSucc) (s q'.succ - t₀)),
              min_le_left (t₀ - s q.castSucc) (s q'.succ - t₀)]
          · linarith [hx.2]
    obtain ⟨α, ε₁, hε₁_pos, hα_an, hα_cont, hα_nc, hα0, hα_pos, hα_neg⟩ := h_half_setup w₁ ht1 huw1
    obtain ⟨β, ε₂, hε₂_pos, hβ_an, hβ_cont, hβ_nc, hβ0, hβ_pos, hβ_neg⟩ := h_half_setup w₂ ht2 huw2
    let ε := min ε₁ ε₂ / 2
    have hε_pos : 0 < ε := half_pos (lt_min hε₁_pos hε₂_pos)
    have hε_lt1 : ε < ε₁ := lt_of_lt_of_le (half_lt_self (lt_min hε₁_pos hε₂_pos)) (min_le_left _ _)
    have hε_lt2 : ε < ε₂ := lt_of_lt_of_le (half_lt_self (lt_min hε₁_pos hε₂_pos)) (min_le_right _ _)
    have hα_pos' : ∀ x ∈ Set.Icc 0 ε, α x ∈ e₀ '' Set.Icc 0 1 := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, he₀_0.trans hα0.symm⟩
      · have h_in := hr_sub (hα_pos x ⟨hx_pos, hx.2.trans_lt hε_lt1⟩)
        rw [← he₀_ioo] at h_in
        rcases h_in with ⟨t, ht, hte⟩
        exact ⟨t, Set.Ioo_subset_Icc_self ht, hte⟩
    have hβ_pos' : ∀ y ∈ Set.Icc 0 ε, β y ∈ e₀ '' Set.Icc 0 1 := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, he₀_0.trans hβ0.symm⟩
      · have h_in := hr_sub (hβ_pos y ⟨hy_pos, hy.2.trans_lt hε_lt2⟩)
        rw [← he₀_ioo] at h_in
        rcases h_in with ⟨t, ht, hte⟩
        exact ⟨t, Set.Ioo_subset_Icc_self ht, hte⟩
    let f₁ : ℝ → ℝ := fun x =>
      if hx : x ∈ Set.Icc 0 ε then (h_u.symm ⟨α x, hα_pos' x hx⟩ : ℝ) else 0
    let f₂ : ℝ → ℝ := fun y =>
      if hy : y ∈ Set.Icc 0 ε then (h_u.symm ⟨β y, hβ_pos' y hy⟩ : ℝ) else 0
    have hf₁_mem : ∀ x ∈ Set.Icc 0 ε, f₁ x ∈ Set.Icc 0 1 := by
      intro x hx; dsimp [f₁]; rw [dif_pos hx]; exact (h_u.symm _).2
    have hf₂_mem : ∀ y ∈ Set.Icc 0 ε, f₂ y ∈ Set.Icc 0 1 := by
      intro y hy; dsimp [f₂]; rw [dif_pos hy]; exact (h_u.symm _).2
    have hf₁_eq : ∀ x (hx : x ∈ Set.Icc 0 ε), e₀ (f₁ x) = α x := by
      intro x hx
      dsimp [f₁]; rw [dif_pos hx]
      exact congrArg Subtype.val (h_u.apply_symm_apply ⟨α x, hα_pos' x hx⟩)
    have hf₂_eq : ∀ y (hy : y ∈ Set.Icc 0 ε), e₀ (f₂ y) = β y := by
      intro y hy
      dsimp [f₂]; rw [dif_pos hy]
      exact congrArg Subtype.val (h_u.apply_symm_apply ⟨β y, hβ_pos' y hy⟩)
    have hf₁_0 : f₁ 0 = 0 := by
      apply he₀_inj (hf₁_mem 0 ⟨le_rfl, hε_pos.le⟩) ⟨le_rfl, zero_le_one⟩
      rw [hf₁_eq 0 ⟨le_rfl, hε_pos.le⟩, hα0, he₀_0]
    have hf₂_0 : f₂ 0 = 0 := by
      apply he₀_inj (hf₂_mem 0 ⟨le_rfl, hε_pos.le⟩) ⟨le_rfl, zero_le_one⟩
      rw [hf₂_eq 0 ⟨le_rfl, hε_pos.le⟩, hβ0, he₀_0]
    have hf₁_pos : ∀ x ∈ Set.Ioc 0 ε, 0 < f₁ x := by
      intro x hx
      have hx_icc : x ∈ Set.Icc 0 ε := ⟨hx.1.le, hx.2⟩
      have hf_icc : f₁ x ∈ Set.Icc 0 1 := hf₁_mem x hx_icc
      refine lt_of_le_of_ne hf_icc.1 ?_
      intro h0
      have h_eq : α x = v.1 := by rw [← hf₁_eq x hx_icc, ← h0, he₀_0]
      exact (hα_pos x ⟨hx.1, hx.2.trans_lt hε_lt1⟩).1.2 h_eq
    have hf₂_pos : ∀ y ∈ Set.Ioc 0 ε, 0 < f₂ y := by
      intro y hy
      have hy_icc : y ∈ Set.Icc 0 ε := ⟨hy.1.le, hy.2⟩
      have hf_icc : f₂ y ∈ Set.Icc 0 1 := hf₂_mem y hy_icc
      refine lt_of_le_of_ne hf_icc.1 ?_
      intro h0
      have h_eq : β y = v.1 := by rw [← hf₂_eq y hy_icc, ← h0, he₀_0]
      exact (hβ_pos y ⟨hy.1, hy.2.trans_lt hε_lt2⟩).1.2 h_eq
    have hf₁_cont : ContinuousOn f₁ (Set.Icc 0 ε) := by
      let g₁ : (Set.Icc (0 : ℝ) ε) → ℝ := fun x => (h_u.symm ⟨α x.1, hα_pos' x.1 x.2⟩ : ℝ)
      have hg₁_cont : Continuous g₁ := by
        refine continuous_subtype_val.comp (h_u.symm.continuous.comp ?_)
        refine Continuous.subtype_mk ?_ _
        exact continuousOn_iff_continuous_domRestrict.mp (hα_cont.mono (fun x hx => ⟨hx.1, hx.2.trans hε_lt1.le⟩))
      rw [continuousOn_iff_continuous_domRestrict]
      refine hg₁_cont.congr (fun x => ?_)
      dsimp [g₁, Set.domRestrict, f₁]; rw [dif_pos x.2]
    have hf₂_cont : ContinuousOn f₂ (Set.Icc 0 ε) := by
      let g₂ : (Set.Icc (0 : ℝ) ε) → ℝ := fun y => (h_u.symm ⟨β y.1, hβ_pos' y.1 y.2⟩ : ℝ)
      have hg₂_cont : Continuous g₂ := by
        refine continuous_subtype_val.comp (h_u.symm.continuous.comp ?_)
        refine Continuous.subtype_mk ?_ _
        exact continuousOn_iff_continuous_domRestrict.mp (hβ_cont.mono (fun y hy => ⟨hy.1, hy.2.trans hε_lt2.le⟩))
      rw [continuousOn_iff_continuous_domRestrict]
      refine hg₂_cont.congr (fun y => ?_)
      dsimp [g₂, Set.domRestrict, f₂]; rw [dif_pos y.2]
    let δ_seq : ℕ → ℝ := fun k => min ε (1 / ((k : ℝ) + 1))
    have hδ_pos : ∀ k, 0 < δ_seq k := fun k => lt_min hε_pos (one_div_pos.mpr (by positivity))
    have hδ_le_eps : ∀ k, δ_seq k ≤ ε := fun k => min_le_left _ _
    have h_seq_ex : ∀ k : ℕ, ∃ u_k ∈ Set.Ioo 0 (δ_seq k), ∃ v_k ∈ Set.Ioo 0 (δ_seq k),
        α u_k = β v_k := by
      intro k
      let m_k := min (f₁ (δ_seq k)) (f₂ (δ_seq k)) / 2
      have hm_pos : 0 < m_k :=
        half_pos (lt_min (hf₁_pos _ ⟨hδ_pos k, hδ_le_eps k⟩) (hf₂_pos _ ⟨hδ_pos k, hδ_le_eps k⟩))
      have hm_le1 : m_k ∈ Set.Icc (f₁ 0) (f₁ (δ_seq k)) := by
        rw [hf₁_0]
        exact ⟨hm_pos.le, (half_le_self (lt_min (hf₁_pos _ ⟨hδ_pos k, hδ_le_eps k⟩)
          (hf₂_pos _ ⟨hδ_pos k, hδ_le_eps k⟩)).le).trans (min_le_left _ _)⟩
      have hm_le2 : m_k ∈ Set.Icc (f₂ 0) (f₂ (δ_seq k)) := by
        rw [hf₂_0]
        exact ⟨hm_pos.le, (half_le_self (lt_min (hf₁_pos _ ⟨hδ_pos k, hδ_le_eps k⟩)
          (hf₂_pos _ ⟨hδ_pos k, hδ_le_eps k⟩)).le).trans (min_le_right _ _)⟩
      have h_sub_δ : Set.Icc 0 (δ_seq k) ⊆ Set.Icc 0 ε := fun x hx => ⟨hx.1, hx.2.trans (hδ_le_eps k)⟩
      obtain ⟨u_k, hu_icc, hu_val⟩ := intermediate_value_Icc (hδ_pos k).le (hf₁_cont.mono h_sub_δ) hm_le1
      obtain ⟨v_k, hv_icc, hv_val⟩ := intermediate_value_Icc (hδ_pos k).le (hf₂_cont.mono h_sub_δ) hm_le2
      have hu_pos : 0 < u_k := by
        rcases eq_or_lt_of_le hu_icc.1 with rfl | h_pos
        · exfalso; rw [hf₁_0] at hu_val; exact hm_pos.ne hu_val
        · exact h_pos
      have hv_pos : 0 < v_k := by
        rcases eq_or_lt_of_le hv_icc.1 with rfl | h_pos
        · exfalso; rw [hf₂_0] at hv_val; exact hm_pos.ne hv_val
        · exact h_pos
      have hu_lt : u_k < δ_seq k := by
        rcases eq_or_lt_of_le hu_icc.2 with rfl | h_lt
        · exfalso
          have h1 : m_k < f₁ (δ_seq k) :=
            lt_of_lt_of_le (half_lt_self (lt_min (hf₁_pos _ ⟨hδ_pos k, hδ_le_eps k⟩)
              (hf₂_pos _ ⟨hδ_pos k, hδ_le_eps k⟩))) (min_le_left _ _)
          linarith
        · exact h_lt
      have hv_lt : v_k < δ_seq k := by
        rcases eq_or_lt_of_le hv_icc.2 with rfl | h_lt
        · exfalso
          have h2 : m_k < f₂ (δ_seq k) :=
            lt_of_lt_of_le (half_lt_self (lt_min (hf₁_pos _ ⟨hδ_pos k, hδ_le_eps k⟩)
              (hf₂_pos _ ⟨hδ_pos k, hδ_le_eps k⟩))) (min_le_right _ _)
          linarith
        · exact h_lt
      refine ⟨u_k, ⟨hu_pos, hu_lt⟩, v_k, ⟨hv_pos, hv_lt⟩, ?_⟩
      rw [← hf₁_eq u_k (h_sub_δ hu_icc), ← hf₂_eq v_k (h_sub_δ hv_icc), hu_val, hv_val]
    choose u_seq hu_ioo v_seq hv_ioo h_seq_eq using h_seq_ex
    have hu_lim : Tendsto u_seq atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (hu_ioo k).1.le)
        (fun k => (hu_ioo k).2.le.trans (min_le_right _ _))
    have hv_lim : Tendsto v_seq atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (hv_ioo k).1.le)
        (fun k => (hv_ioo k).2.le.trans (min_le_right _ _))
    have ⟨_, h_branch_b⟩ := analytic_half_branch_lemma hα_an hβ_an hα_nc hβ_nc (hα0.trans hβ0.symm)
      (fun k => (hu_ioo k).1) (fun k => (hv_ioo k).1) hu_lim hv_lim h_seq_eq
    rcases h_branch_b ε hε_pos with ⟨u', hu', v', hv', huv'⟩ |
        ⟨⟨u₁, hu1, u₂, hu2, hu12⟩ | ⟨v₁, hv1, v₂, hv2, hv12⟩⟩
    · have h1 : α u' ∈ C_set w₁ := hα_neg u' ⟨by linarith [hu'.1, hε_lt1], hu'.2⟩
      have h2 : β v' ∈ C_set w₂ := hβ_neg v' ⟨by linarith [hv'.1, hε_lt2], hv'.2⟩
      rw [huv'] at h1
      by_contra h_ne
      exact Set.disjoint_left.mp (hC_disj w₁ w₂ hw1 hw2 h_ne) h1 h2
    · exfalso
      have h1 : α u₁ ∈ C_set w₁ := hα_neg u₁ ⟨by linarith [hu1.1, hε_lt1], hu1.2⟩
      have h2 : α u₂ ∈ C_set u := (hα_pos u₂ ⟨hu2.1, hu2.2.trans hε_lt1⟩).1
      rw [hu12] at h1
      exact Set.disjoint_left.mp (hC_disj w₁ u hw1 hu huw1.symm) h1 h2
    · exfalso
      have h1 : β v₁ ∈ C_set w₂ := hβ_neg v₁ ⟨by linarith [hv1.1, hε_lt2], hv1.2⟩
      have h2 : β v₂ ∈ C_set u := (hβ_pos v₂ ⟨hv2.1, hv2.2.trans hε_lt2⟩).1
      rw [hv12] at h1
      exact Set.disjoint_left.mp (hC_disj w₂ u hw2 hu huw2.symm) h1 h2
  -- Show range c has card ≤ 2 by induction on prefix length
  have h_prefix : ∀ k : ℕ, (hk : k < R) →
      (∀ j : Fin R, j.1 ≤ k → c j = c ⟨0, hR_pos⟩) ∨
      ∃ u₁ : G.V, u₁ ∈ N_v ∧ u₁ ≠ c ⟨0, hR_pos⟩ ∧ HasTrans (c ⟨0, hR_pos⟩) u₁ ∧
        ∀ j : Fin R, j.1 ≤ k → c j = c ⟨0, hR_pos⟩ ∨ c j = u₁ := by
    intro k hk
    induction k with
    | zero =>
      left
      intro j hj
      have hj0 : j = ⟨0, hR_pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
      rw [hj0]
    | succ k ih =>
      rcases ih (by omega) with h_all | ⟨u₁, hu1_Nv, hu1_ne, ht01, h_in⟩
      · let q_cur : Fin R := ⟨k + 1, hk⟩
        let q_prev : Fin R := ⟨k, by omega⟩
        have h_prev_eq : c q_prev = c ⟨0, hR_pos⟩ := h_all q_prev (le_refl k)
        by_cases hc_eq : c q_cur = c ⟨0, hR_pos⟩
        · left
          intro j hj
          rcases eq_or_lt_of_le hj with hj_eq | hj_lt
          · have : j = q_cur := Fin.ext hj_eq
            rw [this, hc_eq]
          · exact h_all j (Nat.lt_succ_iff.mp hj_lt)
        · right
          refine ⟨c q_cur, hc_Nv q_cur, hc_eq, ?_, ?_⟩
          · refine ⟨q_prev, hk, Or.inl ⟨h_prev_eq, rfl⟩⟩
          · intro j hj
            rcases eq_or_lt_of_le hj with hj_eq | hj_lt
            · right; have : j = q_cur := Fin.ext hj_eq; rw [this]
            · left; exact h_all j (Nat.lt_succ_iff.mp hj_lt)
      · right
        refine ⟨u₁, hu1_Nv, hu1_ne, ht01, ?_⟩
        intro j hj
        rcases eq_or_lt_of_le hj with hj_eq | hj_lt
        · let q_cur : Fin R := ⟨k + 1, hk⟩
          let q_prev : Fin R := ⟨k, by omega⟩
          have hj_cur : j = q_cur := Fin.ext hj_eq
          rw [hj_cur]
          rcases h_in q_prev (le_refl k) with h_p0 | h_p1
          · by_cases h_cur0 : c q_cur = c ⟨0, hR_pos⟩
            · exact Or.inl h_cur0
            · right
              exact h_trans_uniq (c ⟨0, hR_pos⟩) (c q_cur) u₁
                (hc_Nv _) (hc_Nv _) hu1_Nv (Ne.symm h_cur0) hu1_ne.symm
                ⟨q_prev, hk, Or.inl ⟨h_p0, rfl⟩⟩ ht01
          · by_cases h_cur1 : c q_cur = u₁
            · exact Or.inr h_cur1
            · left
              exact h_trans_uniq u₁ (c q_cur) (c ⟨0, hR_pos⟩)
                hu1_Nv (hc_Nv _) (hc_Nv _) (Ne.symm h_cur1) hu1_ne
                ⟨q_prev, hk, Or.inl ⟨h_p1, rfl⟩⟩ (h_trans_symm _ _ ht01)
        · exact h_in j (Nat.lt_succ_iff.mp hj_lt)
  rcases h_prefix (R - 1) (Nat.sub_lt hR_pos zero_lt_one) with h_all | ⟨u₁, hu1_Nv, _, _, h_in⟩
  · have h_sub : N_v ⊆ {c ⟨0, hR_pos⟩} := by
      intro u hu
      obtain ⟨q, rfl⟩ := hc_surj u hu
      rw [Finset.mem_singleton]
      exact h_all q (Nat.le_sub_one_of_lt q.2)
    calc N_v.card ≤ ({c ⟨0, hR_pos⟩} : Finset G.V).card := Finset.card_le_card h_sub
      _ = 1 := Finset.card_singleton _
      _ ≤ 2 := by norm_num
  · have h_sub : N_v ⊆ {c ⟨0, hR_pos⟩, u₁} := by
      intro u hu
      obtain ⟨q, rfl⟩ := hc_surj u hu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact h_in q (Nat.le_sub_one_of_lt q.2)
    calc N_v.card ≤ ({c ⟨0, hR_pos⟩, u₁} : Finset G.V).card := Finset.card_le_card h_sub
      _ ≤ 2 := Finset.card_le_two

/-! ### Section 6: Acyclic Connected Graph of Max Degree ≤ 2 is a Path -/

lemma path_of_acyclic_deg_le_two {γ : ℝ → ℂ} (G : EmbeddedGraph γ)
    (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (h_no_para : ∀ k l : Fin G.m,
      ({G.e k 0, G.e k 1} : Set ℂ) = {G.e l 0, G.e l 1} → k = l)
    (h_no_cyc : ¬ HasCycle G)
    (h_deg : ∀ v : G.V, (Finset.univ.filter (GraphAdj G v)).card ≤ 2) :
    Nonempty ((γ '' Set.Icc 0 1 : Set ℂ) ≃ₜ (Set.Icc (0 : ℝ) 1 : Set ℝ)) := by
  let IsInjWalk : ℕ → Prop := fun L =>
    ∃ w : Fin (L + 1) → G.V, Function.Injective w ∧
      ∀ i : Fin L, GraphAdj G (w i.castSucc) (w i.succ)
  have h_len_bound : ∀ L, IsInjWalk L → L < G.V.card := by
    rintro L ⟨w, hw_inj, _⟩
    have h1 := Fintype.card_le_of_injective w hw_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at h1
    omega
  have h1_walk : IsInjWalk 1 := by
    let k0 : Fin G.m := ⟨0, G.one_le_m⟩
    let w : Fin 2 → G.V := ![⟨G.e k0 0, G.end0 k0⟩, ⟨G.e k0 1, G.end1 k0⟩]
    refine ⟨w, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; exact G.ne k0 (congrArg Subtype.val hij)
      · exfalso; exact G.ne k0 (congrArg Subtype.val hij).symm
      · rfl
    · intro i
      fin_cases i
      exact ⟨k0, rfl⟩
  let L_finset : Finset ℕ := (Finset.range G.V.card).filter IsInjWalk
  have h1_mem : 1 ∈ L_finset := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr (h_len_bound 1 h1_walk), h1_walk⟩
  let L := L_finset.max' ⟨1, h1_mem⟩
  have hL_mem : L ∈ L_finset := Finset.max'_mem L_finset ⟨1, h1_mem⟩
  have hL_pos : 1 ≤ L := Finset.le_max' L_finset 1 h1_mem
  have hL_walk : IsInjWalk L := (Finset.mem_filter.mp hL_mem).2
  have hL_max : ¬ IsInjWalk (L + 1) := by
    intro h_succ
    have h_mem : L + 1 ∈ L_finset := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (h_len_bound (L + 1) h_succ), h_succ⟩
    exact not_lt_of_ge (Finset.le_max' L_finset (L + 1) h_mem) (Nat.lt_succ_self L)
  rcases hL_walk with ⟨w, hw_inj, hw_adj⟩
  have h_no_out_0 : ∀ x : G.V, GraphAdj G (w 0) x → x ∈ Set.range w := by
    intro x h_adj
    by_contra hx_out
    apply hL_max
    let w' : Fin (L + 2) → G.V := Fin.cons x w
    refine ⟨w', ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
      · rfl
      · simp only [w', Fin.cons_zero, Fin.cons_succ] at hij; exact absurd ⟨j', hij.symm⟩ hx_out
      · simp only [w', Fin.cons_zero, Fin.cons_succ] at hij; exact absurd ⟨i', hij⟩ hx_out
      · simp only [w', Fin.cons_succ] at hij; rw [hw_inj hij]
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · change GraphAdj G x (w 0)
        exact graphAdj_symm G h_adj
      · change GraphAdj G (w i'.castSucc) (w i'.succ)
        exact hw_adj i'
  have h_no_out_L : ∀ x : G.V, GraphAdj G (w ⟨L, Nat.lt_succ_self L⟩) x → x ∈ Set.range w := by
    intro x h_adj
    by_contra hx_out
    apply hL_max
    let w' : Fin (L + 2) → G.V := Fin.snoc w x
    refine ⟨w', ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> intro hij
      · rfl
      · simp only [w', Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd ⟨j', hij.symm⟩ hx_out
      · simp only [w', Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd ⟨i', hij⟩ hx_out
      · simp only [w', Fin.snoc_castSucc] at hij; rw [hw_inj hij]
    · intro i
      by_cases hi : i.1 < L
      · have hi1 : i.castSucc = Fin.castSucc ⟨i.1, Nat.lt_succ_of_lt hi⟩ := Fin.ext rfl
        have hi2 : i.succ = Fin.castSucc ⟨i.1 + 1, Nat.succ_lt_succ hi⟩ := Fin.ext rfl
        dsimp [w']; rw [hi1, hi2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hw_adj ⟨i.1, hi⟩
      · have hi_eq : i.1 = L := by omega
        have hi1 : i.castSucc = Fin.castSucc ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hi_eq
        have hi2 : i.succ = Fin.last (L + 1) := Fin.ext (by simp [hi_eq])
        dsimp [w']; rw [hi1, hi2, Fin.snoc_castSucc, Fin.snoc_last]
        exact h_adj
  have h_range_closed : ∀ (j : Fin (L + 1)) (x : G.V), GraphAdj G (w j) x → x ∈ Set.range w := by
    intro j x h_adj
    by_cases hj0 : j.1 = 0
    · have : j = 0 := Fin.ext hj0
      rw [this] at h_adj
      exact h_no_out_0 x h_adj
    · by_cases hjL : j.1 = L
      · have : j = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hjL
        rw [this] at h_adj
        exact h_no_out_L x h_adj
      · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        have hj_lt : j.1 < L := by omega
        let j_prev : Fin (L + 1) := ⟨j.1 - 1, by omega⟩
        let j_next : Fin (L + 1) := ⟨j.1 + 1, Nat.succ_lt_succ hj_lt⟩
        have h_ne : w j_prev ≠ w j_next := by
          intro h_eq
          have h_fin := hw_inj h_eq
          have : j.1 - 1 = j.1 + 1 := congrArg Fin.val h_fin
          omega
        have h_adj_prev : GraphAdj G (w j) (w j_prev) := by
          have h1 := graphAdj_symm G (hw_adj ⟨j.1 - 1, by omega⟩)
          convert h1 using 2 <;> (ext; simp [j_prev]; try omega)
        have h_adj_next : GraphAdj G (w j) (w j_next) := by
          have h1 := hw_adj ⟨j.1, hj_lt⟩
          convert h1 using 2 <;> ext <;> simp [j_next]
        let N_j := Finset.univ.filter (GraphAdj G (w j))
        have h_pair_sub : {w j_prev, w j_next} ⊆ N_j := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hy with rfl | rfl <;> assumption
        have h_card_eq : ({w j_prev, w j_next} : Finset G.V).card = N_j.card := by
          have h1 : 2 = ({w j_prev, w j_next} : Finset G.V).card := (Finset.card_pair h_ne).symm
          have h2 : ({w j_prev, w j_next} : Finset G.V).card ≤ N_j.card := Finset.card_le_card h_pair_sub
          have h3 : N_j.card ≤ 2 := h_deg (w j)
          omega
        have h_eq_fin : ({w j_prev, w j_next} : Finset G.V) = N_j :=
          Finset.eq_of_subset_of_card_le h_pair_sub (le_of_eq h_card_eq.symm)
        have hx_in : x ∈ N_j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_adj⟩
        rw [← h_eq_fin] at hx_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
        rcases hx_in with rfl | rfl
        · exact ⟨j_prev, rfl⟩
        · exact ⟨j_next, rfl⟩
  have hw_surj : Function.Surjective w := by
    intro v
    obtain ⟨n, p, hp0, hpn, hadj, _⟩ := embeddedGraph_connected G hγ_cont (w 0) v
    have h_all_in : ∀ i : Fin (n + 1), p i ∈ Set.range w := by
      intro i
      induction i using Fin.induction with
      | zero => rw [hp0]; exact ⟨0, rfl⟩
      | succ i ih =>
        rcases ih with ⟨j, hj⟩
        have hadj_i := hadj i
        rw [← hj] at hadj_i
        exact h_range_closed j (p i.succ) hadj_i
    rw [← hpn]
    exact h_all_in ⟨n, Nat.lt_succ_self n⟩
  choose idx h_idx_edge using hw_adj
  have hw_adj' : ∀ i : Fin L, GraphAdj G (w i.castSucc) (w i.succ) := fun i => ⟨idx i, h_idx_edge i⟩
  have hidx_inj : Function.Injective idx := by
    intro i₁ i₂ hij
    have h_sets : ({(w i₁.castSucc).1, (w i₁.succ).1} : Set ℂ) =
        {(w i₂.castSucc).1, (w i₂.succ).1} := by
      rw [← h_idx_edge i₁, hij, h_idx_edge i₂]
    have h1 : (w i₁.castSucc).1 ∈ ({(w i₂.castSucc).1, (w i₂.succ).1} : Set ℂ) := by
      rw [← h_sets]; exact Set.mem_insert _ _
    have h2 : (w i₁.succ).1 ∈ ({(w i₂.castSucc).1, (w i₂.succ).1} : Set ℂ) := by
      rw [← h_sets]; exact Set.mem_insert_of_mem _ rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Fin.castSucc_injective L (hw_inj (Subtype.ext h1))
    · exact Fin.castSucc_injective L (hw_inj (Subtype.ext h1))
    · exfalso
      have ha := congrArg Fin.val (hw_inj (Subtype.ext h1))
      have hb := congrArg Fin.val (hw_inj (Subtype.ext h2))
      change i₁.1 = i₂.1 + 1 at ha
      change i₁.1 + 1 = i₂.1 at hb
      omega
    · exfalso
      have ha := congrArg Fin.val (hw_inj (Subtype.ext h1))
      have hb := congrArg Fin.val (hw_inj (Subtype.ext h2))
      change i₁.1 = i₂.1 + 1 at ha
      change i₁.1 + 1 = i₂.1 + 1 at hb
      omega
  have hidx_surj : Function.Surjective idx := by
    intro k
    let u0 : G.V := ⟨G.e k 0, G.end0 k⟩
    let u1 : G.V := ⟨G.e k 1, G.end1 k⟩
    obtain ⟨j0, hj0⟩ := hw_surj u0
    obtain ⟨j1, hj1⟩ := hw_surj u1
    have hne_j : j0 ≠ j1 := by
      intro h_eq; rw [h_eq, hj1] at hj0
      exact G.ne k (congrArg Subtype.val hj0).symm
    have h_step_or : j0.1 + 1 = j1.1 ∨ j1.1 + 1 = j0.1 := by
      by_contra h_not
      apply h_no_cyc
      rcases lt_trichotomy j0.1 j1.1 with h01 | h_eq | h10
      · have h_gap : j0.1 + 2 ≤ j1.1 := by omega
        let C_len := j1.1 - j0.1 + 1
        let cw : Fin C_len → G.V := fun r => w ⟨j0.1 + r.1, by omega⟩
        refine ⟨C_len, by omega, cw, ?_, ?_⟩
        · intro r₁ r₂ hr
          have := hw_inj hr
          exact Fin.ext (by have := congrArg Fin.val this; simp at this; omega)
        · intro r
          dsimp [cw]
          by_cases hr_last : r.1 + 1 < C_len
          · have hmod : (r.1 + 1) % C_len = r.1 + 1 := Nat.mod_eq_of_lt hr_last
            have hstep := hw_adj' ⟨j0.1 + r.1, by omega⟩
            convert hstep using 2 <;> (ext; simp [hmod]; try ring)
          · have hr_eq : r.1 + 1 = C_len := by omega
            have hmod : (r.1 + 1) % C_len = 0 := by rw [hr_eq, Nat.mod_self]
            have h_left : (⟨j0.1 + r.1, by omega⟩ : Fin (L + 1)) = j1 := Fin.ext (by simp [C_len]; omega)
            have h_right : (⟨j0.1 + (r.1 + 1) % C_len, by omega⟩ : Fin (L + 1)) = j0 :=
              Fin.ext (by simp [hmod])
            rw [h_left, h_right, hj0, hj1]
            exact ⟨k, by simp [u0, u1, Set.pair_comm]⟩
      · exact False.elim (hne_j (Fin.ext h_eq))
      · have h_gap : j1.1 + 2 ≤ j0.1 := by omega
        let C_len := j0.1 - j1.1 + 1
        let cw : Fin C_len → G.V := fun r => w ⟨j1.1 + r.1, by omega⟩
        refine ⟨C_len, by omega, cw, ?_, ?_⟩
        · intro r₁ r₂ hr
          have := hw_inj hr
          exact Fin.ext (by have := congrArg Fin.val this; simp at this; omega)
        · intro r
          dsimp [cw]
          by_cases hr_last : r.1 + 1 < C_len
          · have hmod : (r.1 + 1) % C_len = r.1 + 1 := Nat.mod_eq_of_lt hr_last
            have hstep := hw_adj' ⟨j1.1 + r.1, by omega⟩
            convert hstep using 2 <;> (ext; simp [hmod]; try ring)
          · have hr_eq : r.1 + 1 = C_len := by omega
            have hmod : (r.1 + 1) % C_len = 0 := by rw [hr_eq, Nat.mod_self]
            have h_left : (⟨j1.1 + r.1, by omega⟩ : Fin (L + 1)) = j0 := Fin.ext (by simp [C_len]; omega)
            have h_right : (⟨j1.1 + (r.1 + 1) % C_len, by omega⟩ : Fin (L + 1)) = j1 :=
              Fin.ext (by simp [hmod])
            rw [h_left, h_right, hj0, hj1]
            exact ⟨k, rfl⟩
    rcases h_step_or with h01 | h10
    · let i : Fin L := ⟨j0.1, by omega⟩
      refine ⟨i, h_no_para (idx i) k ?_⟩
      rw [h_idx_edge i]
      have hi0 : i.castSucc = j0 := Fin.ext rfl
      have hi1 : i.succ = j1 := Fin.ext h01
      rw [hi0, hi1, hj0, hj1]
    · let i : Fin L := ⟨j1.1, by omega⟩
      refine ⟨i, h_no_para (idx i) k ?_⟩
      rw [h_idx_edge i]
      have hi0 : i.castSucc = j1 := Fin.ext rfl
      have hi1 : i.succ = j0 := Fin.ext h10
      rw [hi0, hi1, hj0, hj1, Set.pair_comm]
  exact path_of_edge_walk G hL_pos (fun j => (w j).1) (fun j => (w j).2)
    (fun j₁ j₂ h => hw_inj (Subtype.ext h)) idx hidx_inj h_idx_edge hidx_surj

end OMA.Mo76563

theorem OMA.solution : type_of% @OMA.S_mo_76563.main := by
  intro γ hγ hnc
  obtain ⟨G⟩ := OMA.Mo76563.embeddedGraph_of_analytic hγ hnc
  by_cases h_para : ∃ k l : Fin G.m, k ≠ l ∧
      ({G.e k 0, G.e k 1} : Set ℂ) = {G.e l 0, G.e l 1}
  · rcases h_para with ⟨k, l, hkl, h_same⟩
    right
    let w : Fin 2 → ℂ := ![G.e k 0, G.e k 1]
    have hw_V : ∀ i, w i ∈ G.V := fun i => by fin_cases i <;> [exact G.end0 k; exact G.end1 k]
    have hw_inj : Function.Injective w := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [w] at hij
      · rfl
      · exact absurd hij (G.ne k)
      · exact absurd hij.symm (G.ne k)
      · rfl
    let idx : Fin 2 → Fin G.m := ![k, l]
    have hidx_inj : Function.Injective idx := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [idx] at hij
      · rfl
      · exact absurd hij hkl
      · exact absurd hij.symm hkl
      · rfl
    refine OMA.Mo76563.circle_of_edge_cycle G (by norm_num) w hw_V hw_inj idx hidx_inj ?_
    intro i; fin_cases i
    · rfl
    · simpa [w, idx, Set.pair_comm] using h_same.symm
  · push Not at h_para
    have h_no_para : ∀ k l : Fin G.m,
        ({G.e k 0, G.e k 1} : Set ℂ) = {G.e l 0, G.e l 1} → k = l :=
      fun k l heq => by_contra fun hne => h_para k l hne heq
    by_cases h_cyc : OMA.Mo76563.HasCycle G
    · right
      exact OMA.Mo76563.circle_of_hasCycle G h_no_para h_cyc
    · left
      have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
        fun x hx => (hγ x hx).continuousAt.continuousWithinAt
      exact OMA.Mo76563.path_of_acyclic_deg_le_two G hγ_cont h_no_para h_cyc
        (OMA.Mo76563.acyclic_degree_le_two G hγ hnc h_no_para h_cyc)
