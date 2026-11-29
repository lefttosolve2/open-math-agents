import OMAStatements.S_mo_484988

/-! The two complex coordinates form a unit-sphere curve. A compensating phase
makes its endpoints antipodal. The length bound for antipodes and the exact
coordinate speed then give the integral inequality. -/

namespace OMA.MO484988

open MeasureTheory Set
open scoped InnerProductSpace

/-- A continuously differentiable path on the unit sphere joining antipodes has length at least π. -/
theorem antipodal_length_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {γ γ' : ℝ → E} (hγ' : Continuous γ')
    (hderiv : ∀ t, HasDerivAt γ (γ' t) t) (hunit : ∀ t, ‖γ t‖ = 1)
    (hanti : γ b = -γ a) :
    Real.pi ≤ ∫ t in a..b, ‖γ' t‖ := by
  let L : ℝ := ∫ t in a..b, ‖γ' t‖
  change Real.pi ≤ L
  by_contra! hL
  have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _)
  let r := (L + Real.pi) / 4
  have hr0 : 0 < r := by dsimp [r]; linarith [Real.pi_pos]
  have hrπ : r < Real.pi / 2 := by dsimp [r]; linarith
  let c := Real.sin r
  have hc0 : 0 ≤ c := (Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_pos])).le
  have hc1 : c < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hrπ
  let u (t : ℝ) : ℝ := ⟪γ b, γ t⟫_ℝ
  let u' (t : ℝ) : ℝ := ⟪γ b, γ' t⟫_ℝ
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hu : Continuous u := continuous_const.inner hγ
  have hu' : Continuous u' := continuous_const.inner hγ'
  have hua : u a = -1 := by
    dsimp [u]
    rw [hanti, inner_neg_left, real_inner_self_eq_norm_sq, hunit]
    norm_num
  have hub : u b = 1 := by
    dsimp [u]
    rw [real_inner_self_eq_norm_sq, hunit]
    norm_num
  have huabs (t : ℝ) : |u t| ≤ 1 := by
    simpa [u, hunit] using abs_real_inner_le_norm (γ b) (γ t)
  have hud (t : ℝ) : HasDerivAt u (u' t) t := by
    simpa [u, u'] using (hasDerivAt_const t (γ b)).inner ℝ (hderiv t)
  have htangent (t : ℝ) : ⟪γ t, γ' t⟫_ℝ = 0 := by
    have hd := (hderiv t).inner ℝ (hderiv t)
    have hconst : (fun s => ⟪γ s, γ s⟫_ℝ) = fun _ => (1 : ℝ) := by
      funext s
      rw [real_inner_self_eq_norm_sq, hunit]
      norm_num
    rw [hconst] at hd
    have hzero := hd.unique (hasDerivAt_const t (1 : ℝ))
    have hsym : ⟪γ' t, γ t⟫_ℝ = ⟪γ t, γ' t⟫_ℝ := real_inner_comm _ _
    simp only [hsym] at hzero
    linarith only [hzero]
  have hbound (t : ℝ) : |u' t| ≤ Real.sqrt (1 - (u t)^2) * ‖γ' t‖ := by
    let p := γ b - u t • γ t
    have hp : ⟪p, γ' t⟫_ℝ = u' t := by
      simp [p, u', inner_sub_left, real_inner_smul_left, htangent]
    have hnorm : ‖p‖ ^ 2 = 1 - (u t)^2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hunit, hunit, Real.norm_eq_abs,
        mul_one, sq_abs]
      change (1 : ℝ)^2 - 2 * (u t * u t) + (u t)^2 = 1 - (u t)^2
      ring
    rw [← hp, ← hnorm, Real.sqrt_sq (norm_nonneg _)]
    exact abs_real_inner_le_norm _ _
  have hscaled (t : ℝ) : |c * u t| < 1 := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact (mul_le_mul_of_nonneg_left (huabs t) hc0).trans_lt (by simpa using hc1)
  have hpos (t : ℝ) : 0 < 1 - (c * u t)^2 := by
    rw [← sq_abs]
    nlinarith [hscaled t, abs_nonneg (c * u t)]
  let w (t : ℝ) := (c * u' t) / Real.sqrt (1 - (c * u t)^2)
  have hw : Continuous w :=
    (continuous_const.mul hu').div
      (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_const.mul hu).pow 2)))
      (fun t => (Real.sqrt_pos.2 (hpos t)).ne')
  have hwd (t : ℝ) : HasDerivAt (fun s => Real.arcsin (c * u s)) (w t) t := by
    have hs := abs_lt.mp (hscaled t)
    simpa only [Function.comp_def, one_div_mul_eq_div, w] using
      (Real.hasDerivAt_arcsin hs.1.ne' hs.2.ne).comp t ((hud t).const_mul c)
  have hmono (t : ℝ) : w t ≤ ‖γ' t‖ := by
    dsimp [w]
    apply (div_le_iff₀ (Real.sqrt_pos.2 (hpos t))).2
    have hcsq : c^2 ≤ 1 := by nlinarith
    have hs (s : ℝ) : (c * u s)^2 ≤ (u s)^2 := by
      rw [mul_pow]
      simpa using mul_le_mul_of_nonneg_right hcsq (sq_nonneg (u s))
    have hsqrt : Real.sqrt (1 - (u t)^2) ≤ Real.sqrt (1 - (c * u t)^2) :=
      Real.sqrt_le_sqrt (sub_le_sub_left (hs t) 1)
    calc
      c * u' t ≤ c * |u' t| := mul_le_mul_of_nonneg_left (le_abs_self _) hc0
      _ ≤ |u' t| := by simpa using mul_le_mul_of_nonneg_right hc1.le (abs_nonneg (u' t))
      _ ≤ Real.sqrt (1 - (u t)^2) * ‖γ' t‖ := hbound t
      _ ≤ ‖γ' t‖ * Real.sqrt (1 - (c * u t)^2) := by
        rw [mul_comm ‖γ' t‖]
        exact mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
  have hwInt := hw.intervalIntegrable (μ := volume) a b
  have hcompare : (∫ t in a..b, w t) ≤ L :=
    intervalIntegral.integral_mono_on hab hwInt (hγ'.norm.intervalIntegrable _ _) (fun t _ => hmono t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hwd t) hwInt, hua, hub,
    mul_one, mul_neg, mul_one, Real.arcsin_neg] at hcompare
  have har : Real.arcsin c = r := Real.arcsin_sin (by linarith [Real.pi_pos]) hrπ.le
  rw [har] at hcompare
  dsimp [r] at hcompare
  linarith

end OMA.MO484988

namespace OMA.MO484988

open Filter MeasureTheory Set
open scoped Topology

/-- Distribute the compensating phase proportionally to a regularized speed. -/
theorem compensation_bound {T : ℝ} (hT : 0 < T) {v q : ℝ → ℝ}
    (hv : Continuous v) (hv0 : ∀ t, 0 ≤ v t) (hq : Continuous q)
    (hpath :
      ∀ (ψ ψ' : ℝ → ℝ), Continuous ψ' → (∀ t, HasDerivAt ψ (ψ' t) t) →
        ψ 0 = 0 → ψ T = -Real.pi →
        Real.pi ≤ ∫ t in 0..T, Real.sqrt ((v t)^2 + (ψ' t + q t)^2)) :
    Real.pi^2 ≤ (∫ t in 0..T, v t)^2 + ((∫ t in 0..T, q t) - Real.pi)^2 := by
  let L := ∫ t in 0..T, v t
  let B := (∫ t in 0..T, q t) - Real.pi
  change Real.pi^2 ≤ L^2 + B^2
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg_of_forall hT.le hv0
  have hperturb (ε : ℝ) (he : 0 < ε) : Real.pi^2 ≤ (L + ε * T)^2 + B^2 := by
    let W := L + ε * T
    have hW : 0 < W := add_pos_of_nonneg_of_pos hL (mul_pos he hT)
    let k := B / W
    let w (t : ℝ) := v t + ε
    have hw : Continuous w := hv.add continuous_const
    have hw0 (t : ℝ) : 0 ≤ w t := add_nonneg (hv0 t) he.le
    have hwInt : (∫ t in 0..T, w t) = W := by
      dsimp [w, W, L]
      rw [intervalIntegral.integral_add (hv.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, mul_comm T ε]
    let ψ' (t : ℝ) := k * w t - q t
    have hcψ' : Continuous ψ' := (continuous_const.mul hw).sub hq
    let ψ (t : ℝ) := ∫ s in 0..t, ψ' s
    have hψd (t : ℝ) : HasDerivAt ψ (ψ' t) t :=
      intervalIntegral.integral_hasDerivAt_right (hcψ'.intervalIntegrable _ _)
        hcψ'.aestronglyMeasurable.stronglyMeasurableAtFilter hcψ'.continuousAt
    have hψ0 : ψ 0 = 0 := intervalIntegral.integral_same
    have hwMul : Continuous (fun t => k * w t) := continuous_const.mul hw
    have hψT : ψ T = -Real.pi := by
      dsimp [ψ, ψ']
      rw [intervalIntegral.integral_sub (hwMul.intervalIntegrable _ _)
        (hq.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hwInt]
      change B / W * W - (∫ t in 0..T, q t) = -Real.pi
      rw [div_mul_cancel₀ _ hW.ne']
      dsimp [B]
      ring
    let D := Real.sqrt (1+k^2)
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    have hDsq : D^2 = 1 + k^2 := Real.sq_sqrt (by positivity)
    have hf (t : ℝ) : Real.sqrt ((v t)^2 + (ψ' t + q t)^2) ≤ D * w t := by
      have hvt : (v t)^2 ≤ (w t)^2 :=
        (sq_le_sq₀ (hv0 t) (hw0 t)).2 (le_add_of_nonneg_right he.le)
      have heq : (v t)^2 + (ψ' t + q t)^2 ≤ (D * w t)^2 := calc
        _ = (v t)^2 + (k * w t)^2 := by simp [ψ']
        _ ≤ (w t)^2 + (k * w t)^2 := add_le_add hvt le_rfl
        _ = (D * w t)^2 := by rw [mul_pow D (w t), hDsq]; ring
      rw [← Real.sqrt_sq (mul_nonneg hD (hw0 t))]
      exact Real.sqrt_le_sqrt heq
    have hNorm : Continuous (fun t => Real.sqrt ((v t)^2 + (ψ' t + q t)^2)) :=
      Real.continuous_sqrt.comp ((hv.pow 2).add ((hcψ'.add hq).pow 2))
    have hDMul : Continuous (fun t => D * w t) := continuous_const.mul hw
    have hcompare := intervalIntegral.integral_mono_on (μ := volume) hT.le (hNorm.intervalIntegrable _ _)
      (hDMul.intervalIntegrable _ _) (fun t _ => hf t)
    rw [intervalIntegral.integral_const_mul, hwInt] at hcompare
    have hpi := (hpath ψ ψ' hcψ' hψd hψ0 hψT).trans hcompare
    have hpisq := (sq_le_sq₀ Real.pi_pos.le (mul_nonneg hD hW.le)).2 hpi
    have hp : (D * W)^2 = W^2 + B^2 := calc
      (D * W)^2 = (1 + k^2) * W^2 := by rw [mul_pow, hDsq]
      _ = W^2 + (k * W)^2 := by ring
      _ = W^2 + B^2 := by dsimp [k]; rw [div_mul_cancel₀ _ hW.ne']
    rwa [hp] at hpisq
  have hcont : Continuous (fun ε : ℝ => (L + ε * T)^2 + B^2) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => (L + ε * T)^2 + B^2)
      (𝓝[>] (0 : ℝ)) (𝓝 (L^2 + B^2)) := by
    have h := hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ))
    unfold ContinuousWithinAt at h
    simpa only [zero_mul, add_zero] using h
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  exact ge_of_tendsto hlim (hevent.mono fun ε he => hperturb ε he)

/-- The scalar reduction from the prescribed curve speed to the periodic integral bound. -/
theorem periodic_inequality_of_phase {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hpath :
      ∀ (ψ ψ' : ℝ → ℝ), Continuous ψ' → (∀ t, HasDerivAt ψ (ψ' t) t) →
        ψ 0 = 0 → ψ (2 * Real.pi) = -Real.pi →
        Real.pi ≤ ∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt ((deriv θ t)^2 / 4 + (Real.sin (θ t))^2 / 4 +
            (ψ' t + (Real.sin (θ t / 2))^2)^2)) :
    4 * Real.pi^2 ≤ (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (θ t))^2 +
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (Real.sin (θ t)^2 + deriv θ t^2))^2 := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := mul_pos (by norm_num) Real.pi_pos
  let v (t : ℝ) := Real.sqrt (Real.sin (θ t)^2 + deriv θ t^2) / 2
  let q (t : ℝ) := (Real.sin (θ t / 2))^2
  have hcos : Continuous (fun t => Real.cos (θ t)) :=
    Real.continuous_cos.comp hθ.continuous
  have hv : Continuous v := by dsimp [v]; fun_prop (disch := exact hθ.continuous_deriv_one)
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hv0 (t : ℝ) : 0 ≤ v t := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hvSq (t : ℝ) : (v t)^2 = (deriv θ t)^2 / 4 + (Real.sin (θ t))^2 / 4 := by
    dsimp [v]
    rw [div_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    ring
  have hpath' :
      ∀ (ψ ψ' : ℝ → ℝ), Continuous ψ' → (∀ t, HasDerivAt ψ (ψ' t) t) →
        ψ 0 = 0 → ψ T = -Real.pi →
        Real.pi ≤ ∫ t in 0..T, Real.sqrt ((v t)^2 + (ψ' t + q t)^2) := by
    intro ψ ψ' hc hd h0 hT
    simpa only [hvSq] using hpath ψ ψ' hc hd h0 hT
  have h := compensation_bound hT hv hv0 hq hpath'
  have hqeq (t : ℝ) : q t = 1/2 - (1/2) * Real.cos (θ t) := by
    have ht := Real.cos_two_mul (θ t / 2)
    rw [show 2 * (θ t / 2) = θ t by ring] at ht
    dsimp [q]
    nlinarith [Real.sin_sq_add_cos_sq (θ t / 2)]
  have hqInt : (∫ t in 0..T, q t) =
      Real.pi - (∫ t in 0..T, Real.cos (θ t)) / 2 := by
    have hc : Continuous (fun t => (1 / 2 : ℝ) * Real.cos (θ t)) :=
      continuous_const.mul hcos
    simp_rw [hqeq]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, T]
    ring
  have hvInt : (∫ t in 0..T, v t) =
      (∫ t in 0..T, Real.sqrt (Real.sin (θ t)^2 + deriv θ t^2)) / 2 := by
    exact intervalIntegral.integral_div _ _
  rw [hqInt, hvInt] at h
  linarith only [show Real.pi^2 ≤
      ((∫ t in 0..T, Real.sqrt (Real.sin (θ t)^2 + deriv θ t^2)) / 2)^2 +
      (Real.pi - (∫ t in 0..T, Real.cos (θ t)) / 2 - Real.pi)^2 from h]

end OMA.MO484988

namespace MO484988

abbrev CurveSpace := WithLp 2 (ℂ × ℂ)

noncomputable def unitPhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

noncomputable def twistedCurve (θ ψ : ℝ → ℝ) (t : ℝ) : CurveSpace :=
  WithLp.toLp 2
    (unitPhase (ψ t) * (Real.cos (θ t / 2) : ℂ),
      unitPhase (ψ t + t) * (Real.sin (θ t / 2) : ℂ))

noncomputable def twistedVelocity (θ θ' ψ ψ' : ℝ → ℝ) (t : ℝ) : CurveSpace :=
  WithLp.toLp 2
    (unitPhase (ψ t) *
      ((-(θ' t / 2) * Real.sin (θ t / 2) : ℝ) +
        (ψ' t * Real.cos (θ t / 2) : ℝ) * Complex.I),
      unitPhase (ψ t + t) *
      (((θ' t / 2) * Real.cos (θ t / 2) : ℝ) +
        ((ψ' t + 1) * Real.sin (θ t / 2) : ℝ) * Complex.I))

private theorem phase_deriv {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => unitPhase (f s))
      (unitPhase (f t) * ((f' : ℂ) * Complex.I)) t :=
  (h.ofReal_comp.mul_const Complex.I).cexp

theorem curve_deriv {θ θ' ψ ψ' : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (θ' t) t) (hψ : HasDerivAt ψ (ψ' t) t) :
    HasDerivAt (twistedCurve θ ψ) (twistedVelocity θ θ' ψ ψ' t) t := by
  have hp := phase_deriv hψ
  have hpt := phase_deriv (hψ.add (hasDerivAt_id t))
  have hc := ((hθ.div_const 2).cos).ofReal_comp
  have hs := ((hθ.div_const 2).sin).ofReal_comp
  have h := (hp.mul hc).prodMk (hpt.mul hs)
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.toContinuousLinearMap
  have hn : HasDerivAt (twistedCurve θ ψ)
      (e
        (unitPhase (ψ t) * ((ψ' t : ℂ) * Complex.I) * (Real.cos (θ t / 2) : ℂ) +
          unitPhase (ψ t) * ((-Real.sin (θ t / 2) * (θ' t / 2) : ℝ) : ℂ),
          unitPhase (ψ t + t) * ((ψ' t + 1 : ℝ) : ℂ) * Complex.I * (Real.sin (θ t / 2) : ℂ) +
            unitPhase (ψ t + t) * ((Real.cos (θ t / 2) * (θ' t / 2) : ℝ) : ℂ))) t := by
    have hd := e.hasFDerivAt.comp_hasDerivAt t h
    simpa only [Pi.add_apply, id_eq, mul_assoc] using! hd
  convert hn using 1
  change WithLp.toLp 2 (_, _) = WithLp.toLp 2 (_, _)
  apply congrArg (WithLp.toLp 2)
  apply Prod.ext
  · dsimp
    push_cast
    ring
  · dsimp
    push_cast
    ring

theorem velocity_continuous {θ θ' ψ ψ' : ℝ → ℝ}
    (hθ : Continuous θ) (hθ' : Continuous θ') (hψ : Continuous ψ) (hψ' : Continuous ψ') :
    Continuous (twistedVelocity θ θ' ψ ψ') := by
  change Continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm ∘ _)
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.continuous.comp
  unfold unitPhase
  fun_prop

theorem curve_unit (θ ψ : ℝ → ℝ) (t : ℝ) : ‖twistedCurve θ ψ t‖ = 1 := by
  have h : ‖twistedCurve θ ψ t‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖unitPhase (ψ t) * (Real.cos (θ t / 2) : ℂ)‖ ^ 2 +
      ‖unitPhase (ψ t + t) * (Real.sin (θ t / 2) : ℂ)‖ ^ 2 = 1
    simp only [norm_mul, unitPhase, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq (θ t / 2)]
  exact (sq_eq_sq₀ (norm_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)).mp (by simpa using h)

private theorem norm_sq_components (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem velocity_norm_sq (θ θ' ψ ψ' : ℝ → ℝ) (t : ℝ) :
    ‖twistedVelocity θ θ' ψ ψ' t‖ ^ 2 =
      (θ' t) ^ 2 / 4 + (Real.sin (θ t)) ^ 2 / 4 +
        (ψ' t + (Real.sin (θ t / 2)) ^ 2) ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖unitPhase (ψ t) *
      ((-(θ' t / 2) * Real.sin (θ t / 2) : ℝ) +
        (ψ' t * Real.cos (θ t / 2) : ℝ) * Complex.I)‖ ^ 2 +
    ‖unitPhase (ψ t + t) *
      (((θ' t / 2) * Real.cos (θ t / 2) : ℝ) +
        ((ψ' t + 1) * Real.sin (θ t / 2) : ℝ) * Complex.I)‖ ^ 2 = _
  simp only [norm_mul, unitPhase, Complex.norm_exp_ofReal_mul_I, one_mul, norm_sq_components]
  let s := Real.sin (θ t / 2)
  let c := Real.cos (θ t / 2)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsin : Real.sin (θ t) = 2 * s * c := by
    rw [show θ t = 2 * (θ t / 2) by ring, Real.sin_two_mul]
  rw [hsin]
  change (-(θ' t / 2) * s) ^ 2 + (ψ' t * c) ^ 2 +
    (((θ' t / 2) * c) ^ 2 + ((ψ' t + 1) * s) ^ 2) =
    (θ' t) ^ 2 / 4 + (2 * s * c) ^ 2 / 4 + (ψ' t + s ^ 2) ^ 2
  have hc : c ^ 2 = 1 - s ^ 2 := by linarith
  calc
    _ = ((θ' t / 2) ^ 2) * (s ^ 2 + c ^ 2) + (ψ' t) ^ 2 * c ^ 2 +
        (ψ' t + 1) ^ 2 * s ^ 2 := by ring
    _ = (θ' t) ^ 2 / 4 + (2 * s * c) ^ 2 / 4 + (ψ' t + s ^ 2) ^ 2 := by
      rw [hsc]
      have hsq : (2 * s * c) ^ 2 / 4 = s ^ 2 * c ^ 2 := by ring
      rw [hsq, hc]
      ring

theorem curve_antipodal {θ ψ : ℝ → ℝ} (hθ : Function.Periodic θ (2 * Real.pi))
    (hψ0 : ψ 0 = 0) (hψT : ψ (2 * Real.pi) = -Real.pi) :
    twistedCurve θ ψ (2 * Real.pi) = -twistedCurve θ ψ 0 := by
  have hθT : θ (2 * Real.pi) = θ 0 := by simpa only [zero_add] using hθ 0
  have hneg : unitPhase (-Real.pi) = -1 := by
    rw [unitPhase, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  have hpos : unitPhase Real.pi = -1 := Complex.exp_pi_mul_I
  have hzero : unitPhase 0 = 1 := by simp [unitPhase]
  have hsum : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simp [twistedCurve, hθT, hψ0, hψT, hsum, hneg, hpos, hzero,
    ← WithLp.toLp_neg, Prod.neg_mk]

end MO484988

namespace OMA.MO484988

open _root_.MO484988

/-- The registered smooth periodic integral inequality. -/
theorem periodic_inequality (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ)
    (hθperiod : Function.Periodic θ (2 * Real.pi)) :
    4 * Real.pi ^ 2 ≤ (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (θ s)) ^ 2 +
      (∫ s in (0 : ℝ)..(2 * Real.pi), Real.sqrt (Real.sin (θ s) ^ 2 + deriv θ s ^ 2)) ^ 2 := by
  apply periodic_inequality_of_phase hθ
  intro ψ ψ' hψ' hdψ hψ0 hψT
  have hψ : Continuous ψ :=
    continuous_iff_continuousAt.mpr (fun t => (hdψ t).continuousAt)
  have hderiv : ∀ t, HasDerivAt (twistedCurve θ ψ)
      (twistedVelocity θ (deriv θ) ψ ψ' t) t :=
    fun t => curve_deriv (hθ.differentiable_one t).hasDerivAt (hdψ t)
  have hlen := antipodal_length_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    (velocity_continuous hθ.continuous hθ.continuous_deriv_one hψ hψ') hderiv
    (curve_unit θ ψ) (curve_antipodal hθperiod hψ0 hψT)
  have hspeed (t : ℝ) :
      ‖twistedVelocity θ (deriv θ) ψ ψ' t‖ =
        Real.sqrt ((deriv θ t)^2 / 4 + (Real.sin (θ t))^2 / 4 +
          (ψ' t + (Real.sin (θ t / 2))^2)^2) := by
    rw [← velocity_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  simpa only [hspeed] using hlen

end OMA.MO484988

theorem OMA.solution : type_of% @OMA.S_mo_484988.main :=
  OMA.MO484988.periodic_inequality
