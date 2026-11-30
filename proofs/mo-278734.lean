import OMAStatements.S_mo_278734

-- Problem: positive invariance of the triangle for a two-compartment ODE (MathOverflow 278734)
-- Upstream: formal-conjectures statements/mo-278734.lean (declaration OMA.S_mo_278734.main)
-- Credit: @yhay81
-- Proof: with s = 1 - q - r the system is q' = u s - δ q, r' = δ q - γ r, s' = γ r - u s.
-- N = min(q,0)^2 + min(r,0)^2 + min(s,0)^2 is absolutely continuous with N' <= K N a.e.
-- (K = umax + δ + γ), so N e^{-Kt} is nonincreasing by the FTC for absolutely continuous
-- functions; N(0) = 0 gives N = 0, i.e. q, r, s >= 0 on [0, T].

namespace OMA.P278734

open OMA.S_mo_278734 Set Filter

/-- `φ y = (min y 0)^2`. -/
noncomputable def φ (y : ℝ) : ℝ := (min y 0) ^ 2

theorem hasDerivAt_φ (y : ℝ) : HasDerivAt φ (2 * min y 0) y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have : φ =ᶠ[nhds y] fun z => z ^ 2 := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      simp [φ, min_eq_left (mem_Iio.1 hz).le]
    rw [min_eq_left hy.le]
    have h2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    exact h2.congr_of_eventuallyEq this
  · subst hy
    simp only [min_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    simp only [φ, zero_add, min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, smul_zero, Real.norm_eq_abs]
    have h1 : |min h 0 ^ 2| ≤ |h| * |h| := by
      rw [abs_pow, sq]
      have : |min h 0| ≤ |h| := by
        have := abs_min_sub_min_le_max h 0 0 0
        simpa using this
      exact mul_le_mul this this (abs_nonneg _) (abs_nonneg _)
    calc |min h 0 ^ 2| ≤ |h| * |h| := h1
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)
  · have : φ =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      simp [φ, min_eq_right (mem_Ioi.1 hz).le]
    rw [min_eq_right hy.le, mul_zero]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq this

theorem ac_min {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => min (f t) 0) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hs => lt_of_le_of_lt ?_ (h E hE hs)⟩
  apply Finset.sum_le_sum
  intro i _
  simp only [Real.dist_eq]
  have := abs_min_sub_min_le_max (f (E.2 i).1) 0 (f (E.2 i).2) 0
  simpa using this

theorem ac_φ {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => φ (f t)) a b := by
  have h := (ac_min hf).mul (ac_min hf)
  convert h using 1
  funext t
  simp [φ, sq]

theorem min_facts (x : ℝ) : min x 0 ≤ 0 ∧ min x 0 ≤ x ∧ min x 0 * x = (min x 0) ^ 2 := by
  refine ⟨min_le_right _ _, min_le_left _ _, ?_⟩
  rcases le_total x 0 with h | h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right h]; ring

/-- The key pointwise inequality `N' ≤ K N`. -/
theorem key_ineq (δ γ umax u qx rx : ℝ) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ umax) :
    let sx := 1 - qx - rx
    let q' := u * (1 - qx - rx) - δ * qx
    let r' := δ * qx - γ * rx
    2 * min qx 0 * q' + 2 * min rx 0 * r' + 2 * min sx 0 * (-q' - r') ≤
      (umax + δ + γ) * (φ qx + φ rx + φ sx) := by
  intro sx q' r'
  obtain ⟨ha0, haq, haa⟩ := min_facts qx
  obtain ⟨hb0, hbr, hbb⟩ := min_facts rx
  obtain ⟨hc0, hcs, hcc⟩ := min_facts sx
  set a := min qx 0
  set b := min rx 0
  set c := min sx 0
  have hs : 1 - qx - rx = sx := rfl
  simp only [φ, q', r', hs]
  have h1 : a * u * sx ≤ a * u * c :=
    mul_le_mul_of_nonpos_left hcs (mul_nonpos_of_nonpos_of_nonneg ha0 hu0)
  have h2 : b * δ * qx ≤ b * δ * a :=
    mul_le_mul_of_nonpos_left haq (mul_nonpos_of_nonpos_of_nonneg hb0 hδ)
  have h3 : c * γ * rx ≤ c * γ * b :=
    mul_le_mul_of_nonpos_left hbr (mul_nonpos_of_nonpos_of_nonneg hc0 hγ)
  have h4 : u * (a - c) ^ 2 ≥ 0 := mul_nonneg hu0 (sq_nonneg _)
  have h5 : δ * (a - b) ^ 2 ≥ 0 := mul_nonneg hδ (sq_nonneg _)
  have h6 : γ * (b - c) ^ 2 ≥ 0 := mul_nonneg hγ (sq_nonneg _)
  have h7 : u * (a ^ 2 + c ^ 2) ≤ umax * (a ^ 2 + c ^ 2) :=
    mul_le_mul_of_nonneg_right hu1 (by positivity)
  have h8 : 0 ≤ umax * b ^ 2 := mul_nonneg (hu0.trans hu1) (sq_nonneg _)
  have h9 : 0 ≤ δ * c ^ 2 := mul_nonneg hδ (sq_nonneg _)
  have h10 : 0 ≤ γ * a ^ 2 := mul_nonneg hγ (sq_nonneg _)
  have h11 : 0 ≤ δ * a ^ 2 := mul_nonneg hδ (sq_nonneg _)
  have h12 : 0 ≤ γ * b ^ 2 := mul_nonneg hγ (sq_nonneg _)
  have h13 : 0 ≤ u * c ^ 2 := mul_nonneg hu0 (sq_nonneg _)
  nlinarith [haa, hbb, hcc]

end OMA.P278734

open OMA.S_mo_278734 OMA.P278734 Set in
theorem OMA.solution : type_of% @OMA.S_mo_278734.main := by
  intro δ γ umax T u q r hδ hγ hu hq hr hq' hr' h0 t ht
  obtain ⟨ht0, htT⟩ := ht
  have hT : 0 ≤ T := ht0.trans htT
  let s : ℝ → ℝ := fun x => 1 - q x - r x
  let K : ℝ := umax + δ + γ
  let N : ℝ → ℝ := fun x => φ (q x) + φ (r x) + φ (s x)
  let G : ℝ → ℝ := fun x => N x * Real.exp (-K * x)
  have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) 0 T :=
    (contDiff_const.contDiffOn).absolutelyContinuousOnInterval
  have hs : AbsolutelyContinuousOnInterval s 0 T := (h1.sub hq).sub hr
  have hN : AbsolutelyContinuousOnInterval N 0 T := ((ac_φ hq).add (ac_φ hr)).add (ac_φ hs)
  have hE : AbsolutelyContinuousOnInterval (fun x : ℝ => Real.exp (-K * x)) 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop
  have hG : AbsolutelyContinuousOnInterval G 0 T := hN.mul hE
  -- the derivative of `G` is nonpositive almost everywhere
  have hder : ∀ᵐ x, x ∈ Ioo 0 T → deriv G x ≤ 0 := by
    filter_upwards [hq', hr'] with x hx1 hx2 hx
    have dq := hx1 hx
    have dr := hx2 hx
    set q' := u x * (1 - q x - r x) - δ * q x
    set r' := δ * q x - γ * r x
    have ds : HasDerivAt s (0 - q' - r') x := ((hasDerivAt_const x (1 : ℝ)).sub dq).sub dr
    have dN : HasDerivAt N (2 * min (q x) 0 * q' + 2 * min (r x) 0 * r' +
        2 * min (s x) 0 * (0 - q' - r')) x := by
      have a1 := (hasDerivAt_φ (q x)).comp x dq
      have a2 := (hasDerivAt_φ (r x)).comp x dr
      have a3 := (hasDerivAt_φ (s x)).comp x ds
      exact (a1.add a2).add a3
    have dE : HasDerivAt (fun y : ℝ => Real.exp (-K * y)) (Real.exp (-K * x) * (-K)) x := by
      have := ((hasDerivAt_id x).const_mul (-K)).exp
      simpa using this
    have dG := dN.mul dE
    rw [show deriv G x = _ from dG.deriv]
    have e0 : (0 - q' - r') = -q' - r' := by ring
    rw [e0]
    have hk := key_ineq δ γ umax (u x) (q x) (r x) hδ hγ (hu x).1 (hu x).2
    have hexp := Real.exp_pos (-K * x)
    have : (2 * min (q x) 0 * q' + 2 * min (r x) 0 * r' + 2 * min (s x) 0 * (-q' - r')) -
        K * N x ≤ 0 := by
      have : N x = φ (q x) + φ (r x) + φ (1 - q x - r x) := rfl
      rw [this]; linarith
    nlinarith
  -- `G` does not increase on `[0, t]`
  have hGt : G t ≤ G 0 := by
    have hac : AbsolutelyContinuousOnInterval G 0 t :=
      hG.mono (by
        rw [uIcc_of_le ht0, uIcc_of_le hT]
        exact Icc_subset_Icc le_rfl htT)
    have hftc := hac.integral_deriv_eq_sub
    have hint : ∫ x in (0 : ℝ)..t, deriv G x ≤ 0 := by
      have : 0 ≤ ∫ x in (0 : ℝ)..t, -deriv G x := by
        apply intervalIntegral.integral_nonneg_of_ae_restrict ht0
        rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc.symm]
        rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hder] with x hx hxI
        have : x ∈ Ioo 0 T := ⟨hxI.1, lt_of_lt_of_le hxI.2 htT⟩
        simpa using hx this
      rw [intervalIntegral.integral_neg] at this
      linarith
    linarith
  have hq0 := h0.1
  have hr0 := h0.2.2.1
  have hs0 : 0 ≤ s 0 := by have := h0.2.2.2.2; simp only [s]; linarith
  have hG0 : G 0 = 0 := by
    simp only [G, N, φ, min_eq_right hq0, min_eq_right hr0, min_eq_right hs0]
    ring
  have hNt : N t ≤ 0 := by
    have hpos := Real.exp_pos (-K * t)
    have : G t ≤ 0 := hG0 ▸ hGt
    simp only [G] at this
    nlinarith
  have hφ1 : φ (q t) = 0 := by
    have := sq_nonneg (min (q t) 0); have := sq_nonneg (min (r t) 0)
    have := sq_nonneg (min (s t) 0); simp only [N, φ] at hNt ⊢; linarith
  have hφ2 : φ (r t) = 0 := by
    have := sq_nonneg (min (q t) 0); have := sq_nonneg (min (r t) 0)
    have := sq_nonneg (min (s t) 0); simp only [N, φ] at hNt ⊢; linarith
  have hφ3 : φ (s t) = 0 := by
    have := sq_nonneg (min (q t) 0); have := sq_nonneg (min (r t) 0)
    have := sq_nonneg (min (s t) 0); simp only [N, φ] at hNt ⊢; linarith
  have nn : ∀ y : ℝ, φ y = 0 → 0 ≤ y := by
    intro y hy
    simp only [φ, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hy
    by_contra hneg
    push_neg at hneg
    rw [min_eq_left hneg.le] at hy
    linarith
  have a := nn _ hφ1
  have b := nn _ hφ2
  have c := nn _ hφ3
  simp only [s] at c
  refine ⟨a, by linarith, b, by linarith, by linarith⟩
