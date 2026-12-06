import OMAStatements.S_mo_265241

namespace OMA.X_mo_265241

open Filter Topology

/-- The Cayley parametrisation of the unit circle near `1`. -/
noncomputable def cay (t : ℝ) : ℂ := (1 + t * Complex.I) / (1 - t * Complex.I)

lemma den_ne (t : ℝ) : (1 - (t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

lemma cay_norm (t : ℝ) : ‖cay t‖ = 1 := by
  unfold cay
  rw [norm_div]
  have : (1 - (t : ℂ) * Complex.I) = (starRingEnd ℂ) (1 + t * Complex.I) := by
    simp [sub_eq_add_neg]
  rw [this, Complex.norm_conj]
  apply div_self
  intro h
  rw [norm_eq_zero] at h
  have := congrArg Complex.re h
  simp at this

lemma cay_ne_one {t : ℝ} (ht : t ≠ 0) : cay t ≠ 1 := by
  unfold cay
  intro h
  rw [div_eq_one_iff_eq (den_ne t)] at h
  have := congrArg Complex.im h
  simp at this
  apply ht
  linarith

lemma cay_tendsto : Tendsto cay (𝓝[≠] (0 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hc : ContinuousAt cay 0 := by
      unfold cay
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · simp
    have h1 : cay 0 = 1 := by simp [cay]
    have := hc.tendsto
    rw [h1] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact cay_ne_one ht

lemma freq_circle (P : ℂ → Prop) (h : ∀ a : ℂ, ‖a‖ = 1 → P a) : ∃ᶠ a in 𝓝[≠] (1 : ℂ), P a := by
  have : ∃ᶠ t in 𝓝[≠] (0 : ℝ), P (cay t) :=
    Eventually.frequently (Eventually.of_forall fun t => h _ (cay_norm t))
  exact cay_tendsto.frequently this

end OMA.X_mo_265241

open OMA.X_mo_265241 OMA.S_mo_265241 Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_265241.main := by
  intro n G z hG hconn _ hz _ hrot f hf hinv
  -- rotations are biholomorphisms fixing z
  have hbi : ∀ a : ℂ, ‖a‖ = 1 → IsBiholomorphism G (rotation z a) := by
    intro a ha
    have ha0 : a ≠ 0 := by
      intro h; rw [h] at ha; simp at ha
    have hd : ∀ b : ℂ, DifferentiableOn ℂ (rotation z b) G := by
      intro b
      unfold OMA.S_mo_265241.rotation
      apply Differentiable.differentiableOn
      fun_prop
    refine ⟨hrot a ha, hd a, rotation z a⁻¹, hrot a⁻¹ (by rw [norm_inv, ha, inv_one]), hd _, ?_, ?_⟩
    · intro x _
      simp [OMA.S_mo_265241.rotation, smul_smul, inv_mul_cancel₀ ha0]
    · intro x _
      simp [OMA.S_mo_265241.rotation, smul_smul, mul_inv_cancel₀ ha0]
  have hfix : ∀ a : ℂ, rotation z a z = z := by
    intro a; simp [OMA.S_mo_265241.rotation]
  have hrotinv : ∀ a : ℂ, ‖a‖ = 1 → ∀ x ∈ G, f (rotation z a x) = f x :=
    fun a ha => hinv _ (hbi a ha) (hfix a)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG z hz
  -- f is constant near z
  have hloc : ∀ w : Space n, ‖w‖ < r / 2 → f (z + w) = f z := by
    intro w hw
    have hin : ∀ a : ℂ, a ∈ Metric.ball (0 : ℂ) 2 → z + a • w ∈ G := by
      intro a ha
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      rw [Metric.mem_ball, dist_zero_right] at ha
      have h0 : 0 ≤ ‖w‖ := norm_nonneg w
      nlinarith [norm_nonneg a]
    have hg : AnalyticOnNhd ℂ (fun a : ℂ => f (z + a • w)) (Metric.ball (0 : ℂ) 2) := by
      intro a ha
      have h1 : AnalyticAt ℂ (fun a : ℂ => z + a • w) a := by fun_prop
      exact AnalyticAt.comp_of_eq (f := fun a : ℂ => z + a • w) (g := f) (hf _ (hin a ha)) h1 rfl
    have hconst : AnalyticOnNhd ℂ (fun _ : ℂ => f (z + w)) (Metric.ball (0 : ℂ) 2) :=
      analyticOnNhd_const
    have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by simp
    have hfreq : ∃ᶠ a in 𝓝[≠] (1 : ℂ), (fun a : ℂ => f (z + a • w)) a = (fun _ : ℂ => f (z + w)) a := by
      apply freq_circle
      intro a ha
      have hzw : z + w ∈ G := by simpa using hin 1 h1mem
      have := hrotinv a ha (z + w) hzw
      simpa [OMA.S_mo_265241.rotation] using this
    have heq := hg.eqOn_of_preconnected_of_frequently_eq hconst
      (convex_ball (0 : ℂ) 2).isPreconnected h1mem hfreq
    have h0 := heq (show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 by simp)
    simpa using h0.symm
  have hev : f =ᶠ[𝓝 z] fun _ => f z := by
    have : Metric.ball z (r / 2) ∈ 𝓝 z := Metric.ball_mem_nhds z (by linarith)
    filter_upwards [this] with x hx
    have := hloc (x - z) (by rwa [Metric.mem_ball, dist_eq_norm] at hx)
    simpa using this
  have := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn hz hev
  intro x hx
  exact this hx
