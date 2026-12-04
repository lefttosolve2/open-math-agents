import OMAStatements.S_mo_469464

open MeasureTheory Complex.HadamardThreeLines Set Filter
open scoped Topology ContDiff BoundedContinuousFunction Convolution

namespace OMA.S_mo_469464

noncomputable abbrev LOne := Lp ℂ 1 (volume : Measure ℝ)
abbrev BC := BoundedContinuousFunction ℝ ℂ

lemma norm_integral_LOne (f : LOne) : (∫ x, ‖f x‖) = ‖f‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f), Lp.norm_def, eLpNorm_one_eq_lintegral_enorm]

lemma integral_bound (f : LOne) {v : ℝ → ℂ} {C : ℝ}
    (hC : ∀ x, ‖v x‖ ≤ C) : ‖∫ x, f x * v x‖ ≤ ‖f‖ * C := by
  calc
    _ ≤ ∫ x, ‖f x * v x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f x‖ * C := by
      have hf := memLp_one_iff_integrable.mp (Lp.memLp f)
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hf.norm.mul_const C)
      exact Eventually.of_forall fun x => by
        change ‖f x * v x‖ ≤ ‖f x‖ * C
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const, norm_integral_LOne]

lemma integrable_bdd (f : LOne) {v : ℝ → ℂ} (hv : Continuous v) {C : ℝ}
    (hC : ∀ x, ‖v x‖ ≤ C) : Integrable (fun x => f x * v x) :=
  (memLp_one_iff_integrable.mp (Lp.memLp f)).mul_bdd hv.aestronglyMeasurable (Eventually.of_forall hC)

noncomputable def pairing : LOne →L[ℂ] BC →L[ℂ] ℂ := by
  let lin (f : LOne) : BC →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∫ x, f x * v x
      map_add' := fun v w => by
        simpa only [BoundedContinuousFunction.add_apply, mul_add] using
          integral_add (integrable_bdd f v.continuous v.norm_coe_le_norm) (integrable_bdd f w.continuous w.norm_coe_le_norm)
      map_smul' := fun c v => by
        simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, RingHom.id_apply, ← integral_const_mul]
        congr 1
        funext x
        ring }
  let cl (f : LOne) := (lin f).mkContinuous ‖f‖ (fun v => integral_bound f v.norm_coe_le_norm)
  let all : LOne →ₗ[ℂ] BC →L[ℂ] ℂ :=
    { toFun := cl
      map_add' := fun f g => by
        ext v
        change (∫ x, (f + g) x * v x) = (∫ x, f x * v x) + ∫ x, g x * v x
        rw [← integral_add (integrable_bdd f v.continuous v.norm_coe_le_norm) (integrable_bdd g v.continuous v.norm_coe_le_norm)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c f => by
        ext v
        change (∫ x, (c • f) x * v x) = c * ∫ x, f x * v x
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  apply all.mkContinuous 1
  intro f
  change ‖cl f‖ ≤ 1 * ‖f‖
  rw [one_mul]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

lemma pairing_apply (f : LOne) (v : BC) : pairing f v = ∫ x, f x * v x := rfl

lemma weak_two {u v w : LOne} (h₁ : IsWeakDerivative u v) (h₂ : IsWeakDerivative v w)
    {p : ℝ → ℂ} (hs : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    (∫ x, u x * deriv (deriv p) x) = ∫ x, w x * p x := by
  let φ : TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℂ ⊤ := ⟨p, hs, hc, by simp⟩
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℂ ⊤ :=
    ⟨deriv p, (contDiff_infty_iff_deriv.mp hs).2, hc.deriv, by simp⟩
  have h := h₁ ψ
  change (∫ x, u x * deriv (deriv p) x) = -(∫ x, v x * deriv p x) at h
  have hh := h₂ φ
  change (∫ x, v x * deriv p x) = -(∫ x, w x * p x) at hh
  rw [h, hh, neg_neg]

lemma strip_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : ℂ → E} {c : ℝ} (hc : 0 ≤ c)
    (hco : ContinuousOn G (verticalClosedStrip 0 1)) (hdi : DifferentiableOn ℂ G (verticalStrip 0 1))
    (hb : ∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖G z‖ ≤ M)
    (he : ∀ z, z.re = 0 ∨ z.re = 1 → ‖G z‖ ≤ c) : ‖G (1 / 2)‖ ≤ c := by
  have hd : DiffContOnCl ℂ G (verticalStrip 0 1) := by
    refine ⟨hdi, ?_⟩
    apply hco.mono
    apply closure_minimal _ (isClosed_Icc.preimage Complex.continuous_re)
    exact fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  have hz : (1 / 2 : ℂ) ∈ verticalClosedStrip 0 1 := by
    change (1 / 2 : ℂ).re ∈ Icc (0 : ℝ) 1
    norm_num [Complex.div_re]
  have hb' : BddAbove (norm ∘ G '' verticalClosedStrip 0 1) := by
    obtain ⟨M, hM⟩ := hb
    exact ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM z hz⟩
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' G hz hd hb'
    (fun z hz => he z (Or.inl hz)) (fun z hz => he z (Or.inr hz))
  have hhalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num [Complex.div_re]
  rw [hhalf, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt hc] at h
  exact h

lemma on_left (F : ℂ → LOne) (r : ℝ) (h : ∀ t : ℝ, ‖F ((t : ℂ) * Complex.I)‖ ≤ r)
    (z : ℂ) (hz : z.re = 0) : ‖F z‖ ≤ r := by
  have he := Complex.re_add_im z
  rw [hz, Complex.ofReal_zero, zero_add] at he
  rw [← he]
  exact h z.im

lemma on_right (z : ℂ) (hz : z.re = 1) : 1 + (z.im : ℂ) * Complex.I = z := by
  simpa only [hz, Complex.ofReal_one] using Complex.re_add_im z

lemma nonneg_strip {f : LOne} {r : ℝ} (h : HasStripBoundAtHalf f r) : 0 ≤ r := by
  obtain ⟨F, D₁, D₂, _, _, _, _, _, _, _, _, hT⟩ := h
  exact (norm_nonneg _).trans (hT 0).2.2.1

lemma norm_mid {f : LOne} {r : ℝ} (h : HasStripBoundAtHalf f r) : ‖f‖ ≤ r := by
  have hr := nonneg_strip h
  obtain ⟨F, D₁, D₂, hc, hd, hb, hf, _, _, _, _, hT⟩ := h
  rw [← hf]
  apply strip_bound hr hc hd hb
  intro z hz
  rcases hz with hz | hz
  · exact on_left F r (fun t => (hT t).2.2.1) z hz
  · have H := (hT z.im).2.2.2
    change ‖F (1 + (z.im : ℂ) * Complex.I)‖ + ‖D₁ z.im‖ + ‖D₂ z.im‖ ≤ r at H
    rw [on_right z hz] at H
    linarith [norm_nonneg (D₁ z.im), norm_nonneg (D₂ z.im)]

noncomputable def vp (v : ℝ → ℝ) (a : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (a * (Real.log (v x) : ℂ))

lemma vp_smooth {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x) (a : ℂ) :
    ContDiff ℝ ∞ (vp v a) := by
  have hlog : ContDiff ℝ ∞ (fun x => Real.log (v x)) := hv.log fun x => (hpos x).ne'
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hlog))

lemma vp_compact {v : ℝ → ℝ} (hv : HasCompactSupport (fun x => v x - 1)) (a : ℂ) :
    HasCompactSupport (fun x => vp v a x - 1) := by
  apply hv.mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  have H : v x = 1 := sub_eq_zero.mp hx
  simp [vp, H]

lemma vp_sub_one {v : ℝ → ℝ} (hpos : ∀ x, 0 < v x) (a : ℂ) (x : ℝ) :
    vp v a x = vp v (a - 1) x * (v x : ℂ) := by
  unfold vp
  rw [show a * (Real.log (v x) : ℂ) = (a - 1) * (Real.log (v x) : ℂ) + (Real.log (v x) : ℂ) by ring]
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hpos x)]

lemma expRealDeriv {f : ℝ → ℂ} {a : ℂ} {x : ℝ} (h : HasDerivAt f a x) :
    HasDerivAt (fun y => Complex.exp (f y)) (Complex.exp (f x) * a) x := by
  have hh := (Complex.hasStrictFDerivAt_exp_real (f x)).hasFDerivAt.comp_hasDerivAt x h
  change HasDerivAt (fun y => Complex.exp (f y)) (((Complex.exp (f x) • (1 : ℂ →L[ℝ] ℂ)) : ℂ →L[ℝ] ℂ) a) x
  exact hh

lemma vp_deriv {v : ℝ → ℝ} {u : ℝ → ℝ} (h : ∀ x, HasDerivAt v (u x) x)
    (hpos : ∀ x, 0 < v x) (a : ℂ) (x : ℝ) :
    HasDerivAt (vp v a) (vp v (a - 1) x * (a * (u x : ℂ))) x := by
  have h₁ := ((h x).log (hpos x).ne').ofReal_comp.const_mul a
  have h₂ : HasDerivAt (vp v a) (vp v a x * (a * ↑(u x / v x))) x := expRealDeriv h₁
  have he : vp v (a - 1) x * (a * ↑(u x)) = vp v a x * (a * ↑(u x / v x)) := by
    rw [vp_sub_one hpos a x, Complex.ofReal_div]
    field_simp [show (v x : ℂ) ≠ 0 by exact_mod_cast (hpos x).ne']
  rwa [he]

lemma vp_dd {v u w : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (u x) x)
    (hu : ∀ x, HasDerivAt u (w x) x) (hpos : ∀ x, 0 < v x) (a : ℂ) (x : ℝ) :
    deriv (deriv (fun x => vp v a x - 1)) x =
      vp v (a - 2) x * (a * ((v x * w x : ℝ) : ℂ) + a * (a - 1) * ((u x ^ 2 : ℝ) : ℂ)) := by
  have he : deriv (fun x => vp v a x - 1) = fun x => vp v (a - 1) x * (a * (u x : ℂ)) :=
    funext fun x => ((vp_deriv hv hpos a x).sub_const 1).deriv
  rw [he]
  change deriv (vp v (a - 1) * fun y => a * (u y : ℂ)) x = _
  rw [((vp_deriv hv hpos (a - 1) x).mul ((hu x).ofReal_comp.const_mul a)).deriv]
  rw [vp_sub_one hpos (a - 1) x, show a - 1 - 1 = a - 2 by ring]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  ring

noncomputable def bcWrap (f : ℝ → ℂ) (hf : Continuous f) (hf' : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) : BC :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf (Classical.choose hf') (Classical.choose_spec hf')

noncomputable def evalBC (x : ℝ) : BC →+* ℂ where
  toFun f := f x
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma expBC_apply (f : BC) (x : ℝ) : NormedSpace.exp f x = Complex.exp (f x) := by
  have hc : Continuous (evalBC x : BC → ℂ) := (BoundedContinuousFunction.evalCLM ℂ x).continuous
  have h := NormedSpace.map_exp (evalBC x) hc f
  change NormedSpace.exp f x = NormedSpace.exp (f x) at h
  simpa only [Complex.exp_eq_exp_ℂ] using h

noncomputable def par (z : ℂ) : ℂ := 2 - 2 * z
noncomputable def den (z : ℂ) : ℂ := (1 + z) ^ 2

-- The damped second derivative of v to the power 2 - 2z, as a Banach-valued map.
noncomputable def Kern (L P Q : BC) (z : ℂ) : BC :=
  NormedSpace.exp ((par z - 2) • L) * ((par z / den z) • P + (par z * (par z - 1) / den z) • Q)

lemma Kern_apply (L P Q : BC) (z : ℂ) (x : ℝ) :
    Kern L P Q z x = Complex.exp ((par z - 2) * L x) *
      (par z / den z * P x + par z * (par z - 1) / den z * Q x) := by
  simp [Kern, expBC_apply, smul_eq_mul]

lemma den_ge {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖1 + z‖ := by
  have h := Complex.re_le_norm (1 + z)
  simp only [Complex.add_re, Complex.one_re] at h
  linarith

lemma den_ne {z : ℂ} (hz : 0 ≤ z.re) : den z ≠ 0 := by
  have H := den_ge hz
  intro h
  have : ‖den z‖ = 0 := by rw [h, norm_zero]
  rw [den, norm_pow] at this
  nlinarith

lemma coeff_bounds {z : ℂ} (hz : 0 ≤ z.re) :
    ‖par z / den z‖ ≤ 6 ∧ ‖par z * (par z - 1) / den z‖ ≤ 42 ∧ ‖(den z)⁻¹‖ ≤ 1 := by
  let n := ‖1 + z‖
  have hn : 1 ≤ n := den_ge hz
  have h₁ : ‖par z‖ ≤ 6 * n := by
    rw [show par z = 4 - 2 * (1 + z) by unfold par; ring]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul]
    norm_num [Complex.norm_ofNat]
    linarith
  have h₂ : ‖par z - 1‖ ≤ 7 * n := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_one]
    linarith
  have hn₂ : 0 < n ^ 2 := by positivity
  have hdn : ‖den z‖ = n ^ 2 := by simp [den, n]
  rw [norm_div, norm_div, norm_mul, norm_inv, hdn]
  refine ⟨(div_le_iff₀ hn₂).mpr ?_, (div_le_iff₀ hn₂).mpr ?_, (inv_le_one₀ hn₂).mpr ?_⟩
  · nlinarith
  · calc
      _ ≤ (6 * n) * (7 * n) := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · nlinarith

lemma Kern_diff (L P Q : BC) : DifferentiableOn ℂ (Kern L P Q) {z : ℂ | 0 ≤ z.re} := by
  have hp : Differentiable ℂ par := by unfold par; fun_prop
  have hd : Differentiable ℂ den := by unfold den; fun_prop
  have he : Differentiable ℂ (NormedSpace.exp : BC → BC) :=
    fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).differentiableAt
  refine ((he.comp ((hp.sub_const 2).smul_const L)).differentiableOn).mul ?_
  refine ((hp.differentiableOn.div hd.differentiableOn (fun z hz => den_ne hz)).smul_const P).add ?_
  exact (((hp.mul (hp.sub_const 1)).differentiableOn.div hd.differentiableOn (fun z hz => den_ne hz)).smul_const Q)

lemma norm_vp {v : ℝ → ℝ} (a : ℂ) (x : ℝ) : ‖vp v a x‖ = Real.exp (a.re * Real.log (v x)) := by
  simp [vp, Complex.norm_exp, Complex.mul_re]

lemma par_re (z : ℂ) : (par z).re = 2 - 2 * z.re := by
  norm_num [par, Complex.sub_re, Complex.mul_re]

lemma norm_Kern {v : ℝ → ℝ} (L P Q : BC) (hL : ∀ x, L x = (Real.log (v x) : ℂ))
    {W U : ℝ} (hP : ∀ x, ‖P x‖ ≤ W) (hQ : ∀ x, ‖Q x‖ ≤ U)
    {z : ℂ} (hz : 0 ≤ z.re) (x : ℝ) :
    ‖Kern L P Q z x‖ ≤ ‖vp v (par z - 2) x‖ * (6 * W + 42 * U) := by
  obtain ⟨H₁, H₂, _⟩ := coeff_bounds hz
  rw [Kern_apply, hL, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul H₁ (hP x) (norm_nonneg _) (by norm_num))
    (mul_le_mul H₂ (hQ x) (norm_nonneg _) (by norm_num))

lemma bound_smooth_kernel {f : LOne} {r : ℝ} (hfam : HasStripBoundAtHalf f r)
    {v u w : ℝ → ℝ} (hvs : ContDiff ℝ ∞ v) (hvc : HasCompactSupport (fun x => v x - 1))
    (hv : ∀ x, HasDerivAt v (u x) x) (hu : ∀ x, HasDerivAt u (w x) x)
    {m W U : ℝ} (hm : 0 < m) (hmin : ∀ x, m ≤ v x) (hmax : ∀ x, v x ≤ 3)
    (hW : ∀ x, |v x * w x| ≤ W) (hU : ∀ x, |u x ^ 2| ≤ U) :
    ‖∫ x, f x * (w x : ℂ)‖ ≤ (9 / 4) * (6 * W + 42 * U + 2) * r := by
  have hr := nonneg_strip hfam
  obtain ⟨F, D₁, D₂, hc, hd, hb, hf, _, _, _, _, hT⟩ := hfam
  have hpos x := hm.trans_le (hmin x)
  have huc : ContDiff ℝ ∞ u := by
    rw [← show deriv v = u from funext fun x => (hv x).deriv]
    exact (contDiff_infty_iff_deriv.mp hvs).2
  have hwc : Continuous w := by
    rw [← show deriv u = w from funext fun x => (hu x).deriv]
    exact (contDiff_infty_iff_deriv.mp huc).2.continuous
  let N := max |Real.log m| |Real.log 3|
  have hlog (x : ℝ) : |Real.log (v x)| ≤ N := by
    have h₁ := Real.log_le_log hm (hmin x)
    have h₂ := Real.log_le_log (hpos x) (hmax x)
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log m), le_max_left |Real.log m| |Real.log 3|],
      by linarith [le_abs_self (Real.log 3), le_max_right |Real.log m| |Real.log 3|]⟩
  let L := bcWrap (fun x => (Real.log (v x) : ℂ))
    (Complex.continuous_ofReal.comp ((hvs.log fun x => (hpos x).ne').continuous))
    ⟨N, by simpa only [Complex.norm_real, Real.norm_eq_abs] using hlog⟩
  let P := bcWrap (fun x => ((v x * w x : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (hvs.continuous.mul hwc))
    ⟨W, by simpa only [Complex.norm_real, Real.norm_eq_abs] using hW⟩
  let Q := bcWrap (fun x => ((u x ^ 2 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (huc.continuous.pow 2))
    ⟨U, by simpa only [Complex.norm_real, Real.norm_eq_abs] using hU⟩
  let p (z : ℂ) := fun x => vp v (par z) x - 1
  let G := fun z => pairing (F z) (Kern L P Q z)
  have hker (z : ℂ) (x : ℝ) : Kern L P Q z x = (den z)⁻¹ * deriv (deriv (p z)) x := by
    rw [Kern_apply, show deriv (deriv (p z)) x = _ from vp_dd hv hu hpos (par z) x]
    change vp v (par z - 2) x * (par z / den z * ↑(v x * w x) + par z * (par z - 1) / den z * ↑(u x ^ 2)) = _
    simp only [div_eq_mul_inv]
    ring
  have hex (z : ℂ) : G z = (den z)⁻¹ * ∫ x, F z x * deriv (deriv (p z)) x := by
    change pairing (F z) (Kern L P Q z) = _
    rw [pairing_apply, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change F z x * Kern L P Q z x = (den z)⁻¹ * (F z x * deriv (deriv (p z)) x)
      rw [hker]
      ring
  have W0 : 0 ≤ W := (abs_nonneg _).trans (hW 0)
  have U0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  have hkn (z : ℂ) (hz : 0 ≤ z.re) (x : ℝ) :
      ‖Kern L P Q z x‖ ≤ ‖vp v (par z - 2) x‖ * (6 * W + 42 * U) :=
    norm_Kern L P Q (fun _ => rfl)
      (fun x => by change ‖((v x * w x : ℝ) : ℂ)‖ ≤ W; simpa only [Complex.norm_real, Real.norm_eq_abs] using hW x)
      (fun x => by change ‖((u x ^ 2 : ℝ) : ℂ)‖ ≤ U; simpa only [Complex.norm_real, Real.norm_eq_abs] using hU x) hz x
  have hvn (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) (x : ℝ) : ‖vp v (par z - 2) x‖ ≤ Real.exp (2 * N) := by
    rw [norm_vp, Real.exp_le_exp, Complex.sub_re, par_re, show (2 : ℂ).re = 2 by norm_num]
    have H := mul_le_mul_of_nonneg_left ((neg_le_abs (Real.log (v x))).trans (hlog x)) hz.1
    have H' := mul_le_mul_of_nonneg_right hz.2 (by dsimp [N]; positivity : 0 ≤ N)
    linarith only [H, H']
  have hcl : ContinuousOn (Kern L P Q) (verticalClosedStrip 0 1) :=
    (Kern_diff L P Q).continuousOn.mono fun z hz => hz.1
  have hdl : DifferentiableOn ℂ (Kern L P Q) (verticalStrip 0 1) :=
    (Kern_diff L P Q).mono fun z hz => hz.1.le
  have hcG : ContinuousOn G (verticalClosedStrip 0 1) :=
    (pairing.continuous.comp_continuousOn hc).clm_apply hcl
  have hdG : DifferentiableOn ℂ G (verticalStrip 0 1) :=
    (pairing.differentiable.comp_differentiableOn hd).clm_apply hdl
  have hbG : ∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖G z‖ ≤ M := by
    obtain ⟨M, hM⟩ := hb
    let J := Real.exp (2 * N) * (6 * W + 42 * U)
    refine ⟨M * J, fun z hz => ?_⟩
    have H (x : ℝ) : ‖Kern L P Q z x‖ ≤ J :=
      (hkn z hz.1 x).trans (mul_le_mul_of_nonneg_right (hvn z hz x) (by positivity))
    rw [show G z = ∫ x, F z x * Kern L P Q z x from pairing_apply ..]
    exact (integral_bound (F z) H).trans (mul_le_mul_of_nonneg_right (hM z hz) (by dsimp [J]; positivity))
  have heG (z : ℂ) (hz : z.re = 0 ∨ z.re = 1) : ‖G z‖ ≤ (6 * W + 42 * U + 2) * r := by
    rcases hz with hz | hz
    · rw [show G z = ∫ x, F z x * Kern L P Q z x from pairing_apply ..]
      have hA (x : ℝ) : ‖vp v (par z - 2) x‖ = 1 := by
        rw [norm_vp, Complex.sub_re, par_re, hz]
        norm_num
      have H (x : ℝ) : ‖Kern L P Q z x‖ ≤ 6 * W + 42 * U := by
        simpa only [hA x, one_mul] using hkn z (by rw [hz]) x
      refine (integral_bound (F z) H).trans ?_
      have hF := on_left F r (fun t => (hT t).2.2.1) z hz
      nlinarith [mul_le_mul_of_nonneg_right hF (show 0 ≤ 6 * W + 42 * U by positivity)]
    · obtain ⟨h₁, h₂, _, h₃⟩ := hT z.im
      change IsWeakDerivative (F (1 + (z.im : ℂ) * Complex.I)) (D₁ z.im) at h₁
      change ‖F (1 + (z.im : ℂ) * Complex.I)‖ + ‖D₁ z.im‖ + ‖D₂ z.im‖ ≤ r at h₃
      rw [on_right z hz] at h₁ h₃
      have hD : ‖D₂ z.im‖ ≤ r := by linarith [norm_nonneg (F z), norm_nonneg (D₁ z.im)]
      have hInt := weak_two h₁ h₂ ((vp_smooth hvs hpos (par z)).sub contDiff_const) (vp_compact hvc (par z))
      rw [hex, hInt, norm_mul]
      have hpz (x : ℝ) : ‖p z x‖ ≤ 2 := by
        have hA : ‖vp v (par z) x‖ = 1 := by rw [norm_vp, par_re, hz]; norm_num
        exact (norm_sub_le ..).trans (by rw [hA, norm_one]; norm_num)
      have hdN := (coeff_bounds (show 0 ≤ z.re by rw [hz]; norm_num)).2.2
      have hi := integral_bound (D₂ z.im) hpz
      calc
        _ ≤ 1 * (‖D₂ z.im‖ * 2) := mul_le_mul hdN hi (norm_nonneg _) (by norm_num)
        _ ≤ _ := by nlinarith [mul_nonneg hr W0, mul_nonneg hr U0]
  have hG := strip_bound (by positivity : 0 ≤ (6 * W + 42 * U + 2) * r) hcG hdG hbG heG
  have hhalf : par (1 / 2 : ℂ) = 1 := by unfold par; ring
  have hφ : p (1 / 2) = fun x => (v x : ℂ) - 1 := by
    funext x
    change vp v (par (1 / 2)) x - 1 = _
    rw [hhalf, vp_sub_one hpos 1 x]
    simp [vp]
  have hd₁ : deriv (p (1 / 2)) = fun x => (u x : ℂ) := by
    rw [hφ]
    exact funext fun x => ((hv x).ofReal_comp.sub_const 1).deriv
  have hd₂ : deriv (deriv (p (1 / 2))) = fun x => (w x : ℂ) := by
    rw [hd₁]
    exact funext fun x => ((hu x).ofReal_comp).deriv
  rw [hex, hf, hd₂, norm_mul] at hG
  have hdn : ‖(den (1 / 2 : ℂ))⁻¹‖ = 4 / 9 := by
    rw [show (den (1 / 2 : ℂ))⁻¹ = ((4 / 9 : ℝ) : ℂ) by push_cast; unfold den; norm_num1, Complex.norm_real]
    norm_num
  rw [hdn] at hG
  linarith

noncomputable def smallBump (h : ℝ) (hh : 0 < h) : ContDiffBump (0 : ℝ) :=
  ⟨h / 2, h, by positivity, by linarith⟩

noncomputable def rho (h : ℝ) (hh : 0 < h) : ℝ → ℝ := (smallBump h hh).normed volume

noncomputable def prim (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, u t

noncomputable def bowl (h : ℝ) (hh : 0 < h) (x : ℝ) : ℝ := h + prim (prim (rho h hh)) x

lemma rho_smooth (h : ℝ) (hh : 0 < h) : ContDiff ℝ ∞ (rho h hh) := by
  exact ContDiffBump.contDiff_normed _

lemma rho_bound (h : ℝ) (hh : 0 < h) (x : ℝ) : rho h hh x ≤ 1 / h := by
  have H := (smallBump h hh).normed_le_div_measure_closedBall_rIn (μ := (volume : Measure ℝ)) x
  change rho h hh x ≤ 1 / volume.real (Metric.closedBall (0 : ℝ) (h / 2)) at H
  rw [Measure.real, Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (h / 2))] at H
  convert H using 2
  ring

lemma rho_zero (h : ℝ) (hh : 0 < h) (x : ℝ) (hx : h ≤ |x|) : rho h hh x = 0 := by
  have H : x ∉ Function.support (rho h hh) := by
    rw [rho, ContDiffBump.support_normed_eq]
    simpa [smallBump, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt] using hx
  simpa [Function.mem_support] using H

lemma prim_deriv {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) : HasDerivAt (prim u) (u x) x :=
  (hu.integral_hasStrictDerivAt (a := 0) (b := x)).hasDerivAt

lemma prim_smooth {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (prim u) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (prim_deriv hu.continuous x).differentiableAt, ?_⟩
  rw [show deriv (prim u) = u from funext fun x => (prim_deriv hu.continuous x).deriv]
  exact hu

lemma abs_prim_rho (h : ℝ) (hh : 0 < h) (x : ℝ) : |prim (rho h hh) x| ≤ 1 := by
  have hn : ∀ x, 0 ≤ rho h hh x := fun x => ContDiffBump.nonneg_normed _ x
  have hi : Integrable (rho h hh) := ContDiffBump.integrable_normed _
  unfold prim
  rw [← Real.norm_eq_abs, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  calc
    ‖∫ t in uIoc (0 : ℝ) x, rho h hh t‖ ≤ ∫ t in uIoc (0 : ℝ) x, ‖rho h hh t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, rho h hh t := by
      simp_rw [Real.norm_of_nonneg (hn _)]
      exact setIntegral_le_integral hi (Eventually.of_forall hn)
    _ = 1 := ContDiffBump.integral_normed _

lemma bowl_ge (h : ℝ) (hh : 0 < h) (x : ℝ) : h ≤ bowl h hh x := by
  have hn : ∀ x, 0 ≤ rho h hh x := fun x => ContDiffBump.nonneg_normed _ x
  unfold bowl prim
  suffices 0 ≤ ∫ t in (0 : ℝ)..x, ∫ y in (0 : ℝ)..t, rho h hh y by linarith
  by_cases hx : 0 ≤ x
  · exact intervalIntegral.integral_nonneg hx fun t ht =>
      intervalIntegral.integral_nonneg ht.1 (fun y _ => hn y)
  · rw [intervalIntegral.integral_symm x 0, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg (le_of_not_ge hx)
    intro t ht
    rw [intervalIntegral.integral_symm t 0, neg_neg]
    exact intervalIntegral.integral_nonneg ht.2 (fun y _ => hn y)

lemma bowl_le (h : ℝ) (hh : 0 < h) (x : ℝ) : bowl h hh x ≤ h + |x| := by
  unfold bowl
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (f := prim (rho h hh)) (C := 1) (fun t _ => by simpa [Real.norm_eq_abs] using abs_prim_rho h hh t)
  simp only [Real.norm_eq_abs, sub_zero, one_mul] at H
  exact add_le_add_right ((le_abs_self _).trans H) _

noncomputable def bb : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def beta : ℝ → ℝ := bb

lemma beta_smooth : ContDiff ℝ ∞ beta := bb.contDiff

lemma beta_one (x : ℝ) (hx : |x| ≤ 1) : beta x = 1 := by
  apply bb.one_of_mem_closedBall
  simpa [bb, Metric.mem_closedBall, Real.dist_eq] using hx

lemma beta_zero (x : ℝ) (hx : 2 < |x|) :
    beta x = 0 ∧ deriv beta x = 0 ∧ deriv (deriv beta) x = 0 := by
  have H : x ∉ tsupport beta := by
    change x ∉ tsupport (bb : ℝ → ℝ)
    rw [bb.tsupport_eq]
    simpa [bb, Metric.mem_closedBall, Real.dist_eq, not_le] using hx
  exact ⟨by simpa [Function.mem_support] using fun h => H (subset_tsupport beta h),
    deriv_of_notMem_tsupport H, deriv_of_notMem_tsupport (fun h => H (tsupport_deriv_subset h))⟩

lemma beta_bounds : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |deriv beta x| ≤ B ∧ |deriv (deriv beta) x| ≤ B := by
  have hc : HasCompactSupport beta := bb.hasCompactSupport
  have h1 := (contDiff_infty_iff_deriv.mp beta_smooth).2
  obtain ⟨B1, hB1⟩ := hc.deriv.exists_bound_of_continuous h1.continuous
  obtain ⟨B2, hB2⟩ := hc.deriv.deriv.exists_bound_of_continuous (contDiff_infty_iff_deriv.mp h1).2.continuous
  refine ⟨max 0 (max B1 B2), le_max_left .., fun x => ⟨?_, ?_⟩⟩
  · exact (by simpa only [Real.norm_eq_abs] using hB1 x : |deriv beta x| ≤ B1).trans ((le_max_left ..).trans (le_max_right ..))
  · exact (by simpa only [Real.norm_eq_abs] using hB2 x : |deriv (deriv beta) x| ≤ B2).trans ((le_max_right ..).trans (le_max_right ..))

-- Capping the double primitive leaves only a bounded error in its second derivative.
noncomputable def cap (h : ℝ) (hh : 0 < h) (x : ℝ) : ℝ := 1 + beta x * (bowl h hh x - 1)

noncomputable def capD (h : ℝ) (hh : 0 < h) (x : ℝ) : ℝ :=
  deriv beta x * (bowl h hh x - 1) + beta x * prim (rho h hh) x

noncomputable def capE (h : ℝ) (hh : 0 < h) (x : ℝ) : ℝ :=
  deriv (deriv beta) x * (bowl h hh x - 1) + 2 * deriv beta x * prim (rho h hh) x

lemma cap_smooth (h : ℝ) (hh : 0 < h) : ContDiff ℝ ∞ (cap h hh) := by
  exact contDiff_const.add (beta_smooth.mul ((contDiff_const.add (prim_smooth (prim_smooth (rho_smooth h hh)))).sub contDiff_const))

lemma cap_compact (h : ℝ) (hh : 0 < h) : HasCompactSupport (fun x => cap h hh x - 1) := by
  have he : (fun x => cap h hh x - 1) = beta * fun x => bowl h hh x - 1 := by
    funext x
    simp [cap]
  rw [he]
  exact bb.hasCompactSupport.mul_right

lemma beta_times_rho (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (x : ℝ) : beta x * rho h hh x = rho h hh x := by
  by_cases hx : |x| ≤ 1
  · rw [beta_one x hx, one_mul]
  · rw [rho_zero h hh x (by linarith [lt_of_not_ge hx]), mul_zero]

lemma cap_deriv (h : ℝ) (hh : 0 < h) (x : ℝ) : HasDerivAt (cap h hh) (capD h hh x) x := by
  have hβ := (contDiff_infty_iff_deriv.mp beta_smooth).1 x |>.hasDerivAt
  have hB := (prim_deriv (prim_smooth (rho_smooth h hh)).continuous x).const_add h |>.sub_const 1
  exact (hβ.mul hB).const_add 1

lemma capD_deriv (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (x : ℝ) :
    HasDerivAt (capD h hh) (rho h hh x + capE h hh x) x := by
  have hβ := (contDiff_infty_iff_deriv.mp beta_smooth).1 x |>.hasDerivAt
  have hβ' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp beta_smooth).2).1 x |>.hasDerivAt
  have hB := (prim_deriv (prim_smooth (rho_smooth h hh)).continuous x).const_add h |>.sub_const 1
  have hP := prim_deriv (rho_smooth h hh).continuous x
  have H : HasDerivAt (capD h hh)
    ((deriv (deriv beta) x * (bowl h hh x - 1) + deriv beta x * prim (rho h hh) x) +
      (deriv beta x * prim (rho h hh) x + beta x * rho h hh x)) x :=
    (hβ'.mul hB).add (hβ.mul hP)
  rw [beta_times_rho h hh hh1] at H
  convert H using 1
  unfold capE
  ring

lemma cap_bounds {B : ℝ} (hB : 0 ≤ B) (hBB : ∀ x, |deriv beta x| ≤ B ∧ |deriv (deriv beta) x| ≤ B)
    (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (x : ℝ) :
    h ≤ cap h hh x ∧ cap h hh x ≤ 3 ∧ |capD h hh x| ≤ 2 * B + 1 ∧
      |capE h hh x| ≤ 4 * B ∧ |cap h hh x * (rho h hh x + capE h hh x)| ≤ 2 + 12 * B := by
  have hbl : 0 ≤ beta x := bb.nonneg
  have hbu : beta x ≤ 1 := bb.le_one
  have hb₀ := bowl_ge h hh x
  have hb₁ := bowl_le h hh x
  have hp := abs_prim_rho h hh x
  have hQ : h ≤ cap h hh x ∧ cap h hh x ≤ 3 ∧ |capD h hh x| ≤ 2 * B + 1 ∧ |capE h hh x| ≤ 4 * B := by
    by_cases hx : |x| ≤ 2
    · have hT : |bowl h hh x - 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hh₀ : h ≤ cap h hh x := by
        unfold cap
        nlinarith [mul_nonneg (sub_nonneg.mpr hbu) (sub_nonneg.mpr hh1), mul_nonneg hbl (sub_nonneg.mpr hb₀)]
      have hh₃ : cap h hh x ≤ 3 := by
        unfold cap
        nlinarith [mul_nonneg hbl (show 0 ≤ 3 - bowl h hh x by linarith)]
      refine ⟨hh₀, hh₃, ?_, ?_⟩
      · unfold capD
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hbl]
        have ha := mul_le_mul (hBB x).1 hT (abs_nonneg _) hB
        have hb := mul_le_mul hbu hp (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        nlinarith
      · unfold capE
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have ha := mul_le_mul (hBB x).2 hT (abs_nonneg _) hB
        have hb := mul_le_mul (hBB x).1 hp (abs_nonneg _) hB
        nlinarith
    · obtain ⟨h₀, h₁, h₂⟩ := beta_zero x (lt_of_not_ge hx)
      simp [cap, capD, capE, h₀, h₁, h₂, hh1]
      constructor <;> linarith
  refine ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2, ?_⟩
  have hpos : 0 ≤ cap h hh x := hh.le.trans hQ.1
  have hr : 0 ≤ rho h hh x := ContDiffBump.nonneg_normed _ _
  have hmain : cap h hh x * rho h hh x ≤ 2 := by
    by_cases hx : |x| < h
    · have hb : cap h hh x ≤ 2 * h := by
        unfold cap
        rw [beta_one x (hx.le.trans hh1)]
        linarith
      calc
        _ ≤ (2 * h) * (1 / h) := mul_le_mul hb (rho_bound h hh x) hr (by positivity)
        _ = 2 := by field_simp
    · rw [rho_zero h hh x (le_of_not_gt hx), mul_zero]; norm_num
  rw [mul_add]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (mul_nonneg hpos hr), abs_mul, abs_of_nonneg hpos]
  have H := mul_le_mul hQ.2.1 hQ.2.2.2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  linarith

noncomputable def rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

lemma rad_le (n : ℕ) : rad n ≤ 1 := by
  unfold rad
  apply (div_le_iff₀ (by positivity)).2
  norm_num

lemma ae_approx (f : LOne) : ∀ᵐ b ∂(volume : Measure ℝ),
    Tendsto (fun n : ℕ => ∫ x, f x * (rho (rad n) (rad_pos n) (b - x) : ℂ)) atTop (𝓝 (f b)) := by
  have ht : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := fun n => smallBump (rad n) (rad_pos n)) (K := 2) ht
    (Eventually.of_forall fun n => by change rad n ≤ 2 * (rad n / 2); linarith)
    ((memLp_one_iff_integrable.mp (Lp.memLp f)).locallyIntegrable)
  filter_upwards [h] with b hb
  convert hb using 1
  funext n
  rw [convolution_eq_swap]
  congr 1
  funext x
  simp [rho, Complex.real_smul, mul_comm]

noncomputable def constantK (B : ℝ) : ℝ := (9 / 4) * (6 * (2 + 12 * B) + 42 * (2 * B + 1) ^ 2 + 2) + 4 * B

lemma ae_mid_bound {B : ℝ} (hB : 0 ≤ B) (hBB : ∀ x, |deriv beta x| ≤ B ∧ |deriv (deriv beta) x| ≤ B)
    {f : LOne} {r : ℝ} (hf : HasStripBoundAtHalf f r) :
    ∀ᵐ b ∂(volume : Measure ℝ), ‖f b‖ ≤ constantK B * r := by
  filter_upwards [ae_approx f] with b hb
  apply le_of_tendsto hb.norm
  refine Eventually.of_forall fun n => ?_
  let m := rad n
  have hm : 0 < m := rad_pos n
  have hm1 : m ≤ 1 := rad_le n
  let v := fun x : ℝ => cap m hm (b - x)
  let u := fun x : ℝ => -capD m hm (b - x)
  let w := fun x : ℝ => rho m hm (b - x) + capE m hm (b - x)
  have hvs : ContDiff ℝ ∞ v := (cap_smooth m hm).comp (contDiff_const.sub contDiff_id)
  have hvc : HasCompactSupport (fun x => v x - 1) :=
    (cap_compact m hm).comp_homeomorph ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft b))
  have hv (x : ℝ) : HasDerivAt v (u x) x := by
    simpa [v, u, Function.comp_def] using (cap_deriv m hm (b - x)).comp x ((hasDerivAt_const x b).sub (hasDerivAt_id x))
  have hu (x : ℝ) : HasDerivAt u (w x) x := by
    have H := ((capD_deriv m hm hm1 (b - x)).comp x ((hasDerivAt_const x b).sub (hasDerivAt_id x))).neg
    simp only [Function.comp_def, zero_sub, mul_neg, mul_one, neg_neg] at H
    exact H
  have H x := cap_bounds hB hBB m hm hm1 (b - x)
  have hmain := bound_smooth_kernel hf hvs hvc hv hu hm (fun x => (H x).1) (fun x => (H x).2.1)
    (fun x => (H x).2.2.2.2) (fun x => by
      change |(-capD m hm (b - x)) ^ 2| ≤ (2 * B + 1) ^ 2
      rw [abs_pow, abs_neg]
      gcongr
      exact (H x).2.2.1)
  have heC : Continuous (fun x => (capE m hm (b - x) : ℂ)) := by
    have hc₁ := (contDiff_infty_iff_deriv.mp beta_smooth).2
    have hc₂ := (contDiff_infty_iff_deriv.mp hc₁).2
    unfold capE bowl
    exact Complex.continuous_ofReal.comp
      (((hc₂.continuous.mul ((continuous_const.add (prim_smooth (prim_smooth (rho_smooth m hm))).continuous).sub continuous_const)).add
        ((continuous_const.mul hc₁.continuous).mul (prim_smooth (rho_smooth m hm)).continuous)).comp (continuous_sub_left b))
  have heB (x : ℝ) : ‖(capE m hm (b - x) : ℂ)‖ ≤ 4 * B := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (H x).2.2.2.1
  have hpB (x : ℝ) : ‖(rho m hm (b - x) : ℂ)‖ ≤ 1 / m := by
    have hn : 0 ≤ rho m hm (b - x) := ContDiffBump.nonneg_normed _ _
    rw [Complex.norm_real, Real.norm_of_nonneg hn]
    exact rho_bound m hm _
  have hI : (∫ x, f x * (w x : ℂ)) =
      (∫ x, f x * (rho m hm (b - x) : ℂ)) + ∫ x, f x * (capE m hm (b - x) : ℂ) := by
    simp only [w, Complex.ofReal_add, mul_add]
    exact integral_add (integrable_bdd f (Complex.continuous_ofReal.comp ((rho_smooth m hm).continuous.comp (continuous_sub_left b))) hpB)
      (integrable_bdd f heC heB)
  have herr := integral_bound f heB
  have hn := norm_mid hf
  change ‖∫ x, f x * (rho m hm (b - x) : ℂ)‖ ≤ _
  rw [← add_sub_cancel_right (∫ x, f x * (rho m hm (b - x) : ℂ)) (∫ x, f x * (capE m hm (b - x) : ℂ)), ← hI]
  exact (norm_sub_le ..).trans (by
    unfold constantK
    linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ 4 * B by positivity)])

lemma norm_top_bound (g : Lp ℂ ⊤ (volume : Measure ℝ)) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂(volume : Measure ℝ), ‖g x‖ ≤ c) : ‖g‖ ≤ c := by
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h)).trans_eq (ENNReal.toReal_ofReal hc)

end OMA.S_mo_469464

open OMA.S_mo_469464

theorem OMA.solution : type_of% @OMA.S_mo_469464.main := by
  obtain ⟨B, hB, hBB⟩ := beta_bounds
  let C := constantK B
  have hC : 0 < C := by dsimp [C, constantK]; positivity
  refine ⟨C, hC.le, ?_⟩
  intro f H
  obtain ⟨r, hr⟩ := H
  have h := ae_mid_bound hB hBB hr
  have Hle : eLpNorm (⇑f) ⊤ (volume : Measure ℝ) ≤ ENNReal.ofReal (C * r) :=
    eLpNormEssSup_le_of_ae_bound h
  have hm : MemLp (⇑f) ⊤ (volume : Measure ℝ) := ⟨Lp.aestronglyMeasurable f, Hle.trans_lt ENNReal.ofReal_lt_top⟩
  let g := hm.toLp (⇑f)
  have hg : ∀ᵐ x ∂(volume : Measure ℝ), f x = g x := hm.coeFn_toLp.symm
  refine ⟨g, hg, ?_⟩
  have hinf : ‖g‖ / C ≤ halfInterpolationNorm f := by
    apply le_csInf ⟨r, hr⟩
    intro t ht
    apply (div_le_iff₀ hC).mpr
    rw [mul_comm]
    apply norm_top_bound g (C * t) (mul_nonneg hC.le (nonneg_strip ht))
    filter_upwards [ae_mid_bound hB hBB ht, hg] with x hx hx'
    rwa [← hx']
  exact ((div_le_iff₀ hC).mp hinf).trans_eq (mul_comm _ _)
