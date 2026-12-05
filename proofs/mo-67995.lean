import OMAStatements.S_mo_67995

noncomputable section
namespace OMA.S_mo_67995

section
open MeasureTheory Set Complex

theorem gamma_vertical {s : ℂ} (h : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral h,Complex.GammaIntegral,Real.Gamma_eq_integral h]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp

/-- Two uses of Euler's recursion give an integrable vertical-line envelope. -/
theorem gamma_decay {s : ℂ} (hs : 0 < s.re) :
    (1+s.im^2) * ‖Complex.Gamma s‖ ≤ Real.Gamma s.re + Real.Gamma (s.re+2) := by
  have h0 : s ≠ 0 := by intro h; simp [h] at hs
  have h1 : s+1 ≠ 0 := by
    intro h
    have hz := congrArg Complex.re h
    simp at hz
    linarith
  have hu : 0 < (s+1+1).re := by simp; linarith
  have ha : |s.im| ≤ ‖s+1‖ := by simpa using Complex.abs_im_le_norm (s+1)
  have hb := mul_le_mul ha (Complex.abs_im_le_norm s) (abs_nonneg _) (norm_nonneg (s+1))
  have hc : s.im^2 ≤ ‖s+1‖ * ‖s‖ := by simpa only [← sq, sq_abs] using hb
  have hd := gamma_vertical hu
  rw [Complex.Gamma_add_one (s+1) h1, Complex.Gamma_add_one s h0,norm_mul,norm_mul] at hd
  have hreal : (s+1+1).re = s.re+2 := by simp; ring
  rw [hreal] at hd
  have he := mul_le_mul_of_nonneg_right hc (norm_nonneg (Complex.Gamma s))
  nlinarith [gamma_vertical hs]
end

section
open MeasureTheory Set Complex

def quadratic (x y : ℝ) := (x+y)^2+x^2+y^2


theorem symbol (a l x y : ℝ) :
    denominator a l x y = ((gap a l+quadratic x y : ℝ) : ℂ) + 2*Complex.I*(x+y) := by
  unfold denominator gap quadratic
  push_cast
  linear_combination (norm := ring_nf) -(2*(x:ℂ)^2+2*(x:ℂ)*y+2*(y:ℂ)^2) * Complex.I_sq

theorem real_symbol (a l x y : ℝ) : (denominator a l x y).re = gap a l + quadratic x y := by
  rw [symbol]
  simp [Complex.mul_re,Complex.mul_im]

theorem symbol_pos {a l : ℝ} (h : 0 < gap a l) (x y : ℝ) : 0 < (denominator a l x y).re := by
  rw [real_symbol]; unfold quadratic; positivity

theorem reciprocal_bound {a l : ℝ} (h : 0 < gap a l) (x y : ℝ) :
    ‖(denominator a l x y)⁻¹‖ ≤ (gap a l)⁻¹ := by
  rw [norm_inv]
  have hn : 0 < ‖denominator a l x y‖ := (symbol_pos h x y).trans_le (Complex.re_le_norm _)
  apply (inv_le_inv₀ hn h).2
  have ht := Complex.re_le_norm (denominator a l x y)
  rw [real_symbol] at ht
  unfold quadratic at ht; nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]

theorem reciprocal_laplace {a l : ℝ} (h : 0 < gap a l) (x y : ℝ) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-denominator a l x y * t)) = (denominator a l x y)⁻¹ := by
  rw [integral_exp_mul_complex_Ioi (by simpa using symbol_pos h x y)]
  simp
end

section
open MeasureTheory Complex

@[simp] theorem real_vertical (a t : ℝ) : (vertical a t).re = a := by simp [vertical]
@[simp] theorem imag_vertical (a t : ℝ) : (vertical a t).im = t := by simp [vertical]

theorem continuous_gamma {a : ℝ} (ha : 0 < a) : Continuous (fun t : ℝ => Gamma (vertical a t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (Complex.differentiableAt_Gamma _ (fun n h => ?_)).continuousAt.comp
    (show ContinuousAt (vertical a) t by unfold vertical; fun_prop)
  have he := congrArg Complex.re h
  simp at he
  have hn : 0 ≤ (n:ℝ) := by positivity
  linarith

def cap (a : ℝ) := Real.Gamma a + Real.Gamma (a+2)
def tailWeight (t : ℝ) := (1+t^2)⁻¹

theorem gamma_cap {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖Gamma (vertical a t)‖ ≤ cap a * tailWeight t := by
  have h := gamma_decay (s:=vertical a t) (by simpa using ha)
  simp only [real_vertical,imag_vertical] at h
  rw [tailWeight, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity : (0:ℝ)<1+t^2)).2 (by unfold cap; linarith)


theorem numerator_integrable {a : ℝ} (ha : 0<a) :
    Integrable (fun z : ℝ × ℝ => numerator a z.1 z.2) := by
  have ht : Integrable tailWeight := integrable_inv_one_add_sq
  have hi := (ht.mul_prod ht).const_mul (Real.Gamma a * cap a * cap a)
  have hg := continuous_gamma ha
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (((hg.comp (continuous_fst.add continuous_snd)).mul (hg.comp continuous_fst.neg)).mul
      (hg.comp continuous_snd.neg)).aestronglyMeasurable
  · obtain ⟨x,y⟩ := z
    have h0 := gamma_vertical (s:=vertical a (x+y)) (by simpa using ha)
    have hx := gamma_cap ha (-x)
    have hy := gamma_cap ha (-y)
    simp only [real_vertical] at h0
    have tx : tailWeight (-x) = tailWeight x := by simp [tailWeight]
    have ty : tailWeight (-y) = tailWeight y := by simp [tailWeight]
    rw [tx] at hx; rw [ty] at hy
    change ‖numerator a x y‖ ≤ _
    simp only [numerator,norm_mul]
    calc
      _ ≤ (Real.Gamma a * (cap a * tailWeight x)) * (cap a * tailWeight y) :=
        mul_le_mul (mul_le_mul h0 hx (norm_nonneg _) (le_trans (norm_nonneg _) h0))
          hy (norm_nonneg _) (mul_nonneg (le_trans (norm_nonneg _) h0) (le_trans (norm_nonneg _) hx))
      _ = _ := by ring

theorem quotient_integrable {a l : ℝ} (ha : 0<a) (hl : 0<gap a l) :
    Integrable (fun z : ℝ × ℝ => numerator a z.1 z.2 / denominator a l z.1 z.2) := by
  have hi := (numerator_integrable ha).norm.mul_const (gap a l)⁻¹
  apply hi.mono'
  · have hc : Continuous (fun z : ℝ × ℝ => (denominator a l z.1 z.2)⁻¹) := by
      apply Continuous.inv₀ (show Continuous (fun z : ℝ × ℝ => denominator a l z.1 z.2) by unfold denominator; fun_prop)
      intro z hz
      have hpos := symbol_pos hl z.1 z.2
      rw [hz] at hpos; simpa using hpos
    simpa only [div_eq_mul_inv,Pi.mul_def] using (numerator_integrable ha).1.mul hc.aestronglyMeasurable
  · filter_upwards with z
    simp only [div_eq_mul_inv,norm_mul]
    exact mul_le_mul_of_nonneg_left (reciprocal_bound hl _ _) (norm_nonneg _)
end

section
open MeasureTheory Filter Complex
open scoped Topology

def wave (u v : ℝ) : Plane →L[ℝ] ℝ :=
  -(u/(2*Real.pi)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    -(v/(2*Real.pi)) • ContinuousLinearMap.snd ℝ ℝ ℝ


theorem wave_identity (f : Plane → ℂ) (u v : ℝ) :
    (∫ z : Plane, Real.fourierChar (-wave u v z) • f z) = inverseIntegral f u v := by
  apply integral_congr_ae
  filter_upwards with z
  change (Real.fourierChar (-wave u v z) : ℂ) * f z = _
  rw [Real.fourierChar_apply]
  congr 3
  rw [Complex.ofReal_inj]
  change 2*Real.pi * -(-(u/(2*Real.pi))*z.1 + -(v/(2*Real.pi))*z.2) = _
  field_simp [Real.pi_ne_zero]; ring

theorem wave_bound (u v : ℝ) : u/(2*Real.pi) ≤ ‖wave u v‖ := by
  have hh := (wave u v).le_opNorm ((1,0) : Plane)
  have hu : |u / (2*Real.pi)| ≤ ‖wave u v‖ := by
    simpa [wave,Prod.norm_def,Real.norm_eq_abs,abs_div] using hh
  exact (le_abs_self _).trans hu

theorem first_frequency_limit {γ : Type*} {l : Filter γ} (u v : γ → ℝ)
    (hu : Tendsto u l atTop) (f : Plane → ℂ) :
    Tendsto (fun i => inverseIntegral f (u i) (v i)) l (𝓝 0) := by
  have hu' : Tendsto (fun i => u i/(2*Real.pi)) l atTop := hu.atTop_div_const (by positivity)
  have hs : Tendsto (fun i => wave (u i) (v i)) l (cocompact (StrongDual ℝ Plane)) :=
    (tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop_mono (fun i => wave_bound (u i) (v i)) hu')).mono_right
      Metric.cobounded_le_cocompact
  have h := (tendsto_integral_exp_smul_cocompact f volume).comp hs
  simpa only [Function.comp_def, wave_identity] using h
end

section
open Set MeasureTheory Complex FourierTransform
open scoped FourierTransform

def osc (v : ℝ) : ℂ := Complex.exp ((v:ℂ)*I)
def density (a x : ℝ) : ℝ := Real.exp (a*x-Real.exp x)

@[simp] theorem norm_osc (v : ℝ) : ‖osc v‖ = 1 := by simp [osc,Complex.norm_exp]
theorem osc_add (v w : ℝ) : osc (v+w) = osc v * osc w := by
  simp [osc, add_mul,Complex.exp_add]

theorem integral_exp_sub (g : ℝ → ℂ) :
    (∫ r : ℝ in Ioi 0, g r) = ∫ x : ℝ, Real.exp x • g (Real.exp x) := by
  simpa [image_univ,Real.range_exp,abs_of_pos (Real.exp_pos _)] using
    integral_image_eq_integral_abs_deriv_smul (f:=Real.exp) MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g

theorem integrable_exp_sub (g : ℝ → ℂ) :
    IntegrableOn g (Ioi 0) ↔ Integrable (fun x : ℝ => Real.exp x • g (Real.exp x)) := by
  simpa [image_univ,Real.range_exp,abs_of_pos (Real.exp_pos _)] using
    integrableOn_image_iff_integrableOn_abs_deriv_smul (f:=Real.exp) MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g

theorem euler_sub (a b x : ℝ) :
    Real.exp x • ((Real.exp (-Real.exp x) : ℂ) * (Real.exp x : ℂ) ^ (vertical a b - 1)) =
      osc (b*x) * (density a x : ℂ) := by
  rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne')]
  rw [← Complex.ofReal_log (Real.exp_pos x).le,Real.log_exp]
  simp only [density,osc,vertical,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_sub,
    Complex.ofReal_mul,← Complex.exp_add]
  congr 1
  ring

theorem gamma_log {a : ℝ} (ha : 0<a) (b : ℝ) :
    Gamma (vertical a b) = ∫ x : ℝ, osc (b*x) * (density a x : ℂ) := by
  rw [Complex.Gamma_eq_integral (by simpa using ha : 0<(vertical a b).re),Complex.GammaIntegral,integral_exp_sub]
  simp only [euler_sub]

theorem integrable_density {a : ℝ} (ha : 0<a) : Integrable (fun x => (density a x : ℂ)) := by
  have h := (integrable_exp_sub _).mp (Complex.GammaIntegral_convergent (s:=vertical a 0) (by simpa using ha))
  simpa only [euler_sub,zero_mul,osc,Complex.ofReal_zero,Complex.exp_zero,one_mul] using h

theorem forward_density {a : ℝ} (ha : 0<a) (w : ℝ) :
    𝓕 (fun x => (density a x : ℂ)) w = Gamma (vertical a (-(2*Real.pi)*w)) := by
  rw [Real.fourier_eq',gamma_log ha]
  apply integral_congr_ae
  filter_upwards with x
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul,osc]
  congr 2 <;> push_cast <;> ring
end

section
open MeasureTheory Filter Complex FourierTransform
open scoped FourierTransform

def line (a t : ℝ) := Gamma (vertical a (-t))
theorem line_integrable {a : ℝ} (ha : 0<a) : Integrable (line a) := by
  have hi : Integrable tailWeight := integrable_inv_one_add_sq
  apply (hi.const_mul (cap a)).mono' ((continuous_gamma ha).comp continuous_neg).aestronglyMeasurable
  exact Eventually.of_forall fun t => by simpa [line,tailWeight] using gamma_cap ha (-t)

theorem line_inverse {a : ℝ} (ha : 0<a) (u : ℝ) :
    (∫ z : ℝ, osc (u*z) * line a z) = (2*Real.pi:ℝ) * (density a u : ℂ) := by
  let K : ℝ := 2*Real.pi
  have hK : 0<K := by dsimp [K]; positivity
  let f : ℝ → ℂ := fun x => (density a x : ℂ)
  let g : ℝ → ℂ := fun z => osc (u*z) * line a z
  have hfour (z : ℝ) : 𝓕 f z = line a (K*z) := by
    simpa only [f,line,K,neg_mul] using forward_density ha z
  have hi : Integrable (𝓕 f) := by
    simpa only [funext hfour] using (line_integrable ha).comp_mul_left' hK.ne'
  have hc : Continuous f := by unfold f density; fun_prop
  have h := (integrable_density ha).fourierInv_fourier_eq hi (hc.continuousAt (x:=u))
  have he : (∫ x : ℝ, g (K*x)) = (density a u : ℂ) := by
    rw [← h,Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards with x
    rw [hfour]
    change osc (u*(K*x)) * _ = Complex.exp _ * _
    have eqn : u*(K*x) = 2*Real.pi*(inner ℝ x u) := by
      simp only [K,RCLike.inner_apply,conj_trivial]; ring
    rw [eqn]; rfl
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hK),Complex.real_smul] at he
  change (∫ z : ℝ, g z) = (K:ℂ)*(density a u : ℂ)
  calc
    _ = (K:ℂ)*(((K⁻¹:ℝ):ℂ)*(∫ z : ℝ, g z)) := by push_cast; field_simp [hK.ne']
    _ = _ := by rw [he]

theorem pair_inverse {a : ℝ} (ha : 0<a) (u v : ℝ) :
    inverseIntegral (fun z => line a z.1 * line a z.2) u v =
      ((2*Real.pi:ℝ) * (density a u:ℂ)) * ((2*Real.pi:ℝ) * (density a v:ℂ)) := by
  rw [← line_inverse ha,← line_inverse ha,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  change osc (u*z.1+v*z.2) * _ = _
  rw [osc_add]; ring
end

section
open MeasureTheory Filter Complex

def dot (p z : Plane) := p.1*z.1 + p.2*z.2

theorem mix_inverse {S : Type*} [MeasurableSpace S] {μ : Measure S} [SFinite μ]
    (shift : S → Plane) (hm : Measurable shift) (A : S → ℂ) (hA : Integrable A μ)
    (f : Plane → ℂ) (hf : Integrable f) (u v : ℝ) :
    inverseIntegral (fun z => (∫ s, A s * osc (dot (shift s) z) ∂μ) * f z) u v =
      ∫ s, A s * inverseIntegral f (u+(shift s).1) (v+(shift s).2) ∂μ := by
  let D := fun (z : Plane) (s : S) => osc (dot (u,v) z) * (A s * osc (dot (shift s) z)) * f z
  have ho : Continuous osc := by unfold osc; fun_prop
  have hd : Integrable (Function.uncurry D) (volume.prod μ) := by
    apply (hf.norm.mul_prod hA.norm).mono'
    · have h1 : Measurable (fun p : Plane × S => osc (dot (u,v) p.1)) :=
        ho.measurable.comp (by unfold dot; fun_prop)
      have h2 : Measurable (fun p : Plane × S => osc (dot (shift p.2) p.1)) :=
        ho.measurable.comp (by unfold dot; fun_prop)
      exact (h1.aestronglyMeasurable.mul (hA.1.comp_snd.mul h2.aestronglyMeasurable)).mul hf.1.comp_fst
    · apply Eventually.of_forall
      intro p
      change ‖osc _ * (A _ * osc _) * f _‖ ≤ ‖f _‖ * ‖A _‖
      simp only [norm_mul,norm_osc,one_mul,mul_one]; exact le_of_eq (mul_comm _ _)
  calc
    _ = ∫ z, ∫ s, D z s ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        simp only [D,integral_mul_const,integral_const_mul,dot,osc]
        ring
    _ = ∫ s, ∫ z, D z s ∂volume ∂μ := integral_integral_swap hd
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      dsimp only [inverseIntegral]
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      have h : dot (u+(shift s).1,v+(shift s).2) z = dot (u,v) z + dot (shift s) z := by unfold dot; ring
      change osc _ * (A s * osc _) * f z = A s * (osc (dot (u+(shift s).1,v+(shift s).2) z) * f z)
      rw [h,osc_add]; ring
end

section
open MeasureTheory Complex Filter

theorem density_factor (a u v s : ℝ) :
    density a s * (((2*Real.pi)*density a (u+s))*((2*Real.pi)*density a (v+s))) =
      scaleD a u v * density (3*a) (s+Real.log (rate u v)) := by
  have hr : 0<rate u v := by unfold rate; positivity
  have hex : density a s * density a (u+s) * density a (v+s) =
      Real.exp (a*(u+v) - (3*a)*Real.log (rate u v)) * density (3*a) (s+Real.log (rate u v)) := by
    unfold density
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    rw [Real.exp_add u,Real.exp_add v,Real.exp_add s,Real.exp_log hr]
    unfold rate; ring
  unfold scaleD
  linear_combination (2*Real.pi)^2 * hex

theorem density_mass {a : ℝ} (ha : 0<a) : (∫ s, (density a s:ℂ)) = (Real.Gamma a:ℂ) := by
  simpa [vertical,osc,Complex.Gamma_ofReal] using (gamma_log ha 0).symm

theorem numerator_inverse {a : ℝ} (ha : 0<a) (u v : ℝ) :
    inverseIntegral (fun z => numerator a z.1 z.2) u v = (dirichlet a u v : ℂ) := by
  let f : Plane → ℂ := fun z => line a z.1 * line a z.2
  let A : ℝ → ℂ := fun s => (density a s:ℂ)
  let sh := fun s : ℝ => (s,s)
  have hc (z : Plane) : (∫ s, A s * osc (dot (sh s) z)) * f z = numerator a z.1 z.2 := by
    rw [numerator,gamma_log ha]
    have he : (∫ s, A s * osc (dot (sh s) z)) = ∫ s, osc ((z.1+z.2)*s) * (density a s:ℂ) := by
      apply integral_congr_ae; filter_upwards with s
      have e : dot (sh s) z = (z.1+z.2)*s := by unfold dot sh; ring
      rw [e]; exact mul_comm _ _
    rw [he]; unfold f line; ring
  have h := mix_inverse sh (by unfold sh; fun_prop) A (integrable_density ha) f
    ((line_integrable ha).mul_prod (line_integrable ha)) u v
  simp_rw [hc] at h
  rw [h]
  calc
    _ = ∫ s, (scaleD a u v : ℂ) * (density (3*a) (s+Real.log (rate u v)) : ℂ) := by
      apply integral_congr_ae; filter_upwards with s
      dsimp only [A,sh,f]
      rw [pair_inverse ha]
      exact_mod_cast density_factor a u v s
    _ = _ := by
      rw [integral_const_mul,integral_add_right_eq_self (fun s => (density (3*a) s:ℂ)),
        density_mass (by positivity)]
      simp [dirichlet]
end

section
open MeasureTheory ProbabilityTheory Complex Filter Set

instance : IsProbabilityMeasure std := by unfold std; infer_instance
instance : IsProbabilityMeasure normals := by unfold normals; infer_instance


theorem normal_char (w : ℝ) :
    (∫ g, osc (w*g) ∂std) = Complex.exp (-(w:ℂ)^2/2) := by
  have h := charFun_gaussianReal (μ:=0) (v:=1) w
  rw [charFun_apply_real] at h
  simpa [std,osc,neg_div] using h

theorem heat_char (d t x y : ℝ) (ht : 0≤t) :
    (∫ g, osc (dot (shift d t g) (x,y)) ∂normals) =
      Complex.exp (((-t*quadratic x y:ℝ):ℂ) + ((-d*t*(x+y):ℝ):ℂ)*I) := by
  let k := Real.sqrt t*(2*x+y)
  let j := Real.sqrt (3*t)*y
  have he (g : Plane) : dot (shift d t g) (x,y) =
      -d*t*(x+y)+(k*g.1+j*g.2) := by unfold shift dot k j; ring
  simp_rw [he,osc_add]
  rw [integral_const_mul, normals, integral_prod_mul (fun w : ℝ => osc (k*w)) (fun w : ℝ => osc (j*w)),normal_char,normal_char]
  rw [osc,← Complex.exp_add,← Complex.exp_add]
  congr 1
  have hk : k^2=t*(2*x+y)^2 := by simp only [k,mul_pow,Real.sq_sqrt ht]
  have hj : j^2=3*t*y^2 := by simp only [j,mul_pow,Real.sq_sqrt (show 0 ≤ 3*t by positivity)]
  have hreal : -(k^2)/2 + -(j^2)/2 = -t*quadratic x y := by rw [hk,hj]; unfold quadratic; ring
  have hcast := congrArg (fun b : ℝ => (b:ℂ)) hreal
  push_cast at hcast
  push_cast
  linear_combination hcast

def clocks : Measure (ℝ × Plane) := (volume.restrict (Ioi 0)).prod normals
def timeWeight (c : ℝ) (p : ℝ × Plane) : ℂ := (Real.exp (-c*p.1):ℂ)

theorem weight_integrable {c : ℝ} (hc : 0<c) : Integrable (timeWeight c) clocks := by
  have h : IntegrableOn (fun t : ℝ => Real.exp (-c*t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have hh : Integrable (fun t : ℝ => (Real.exp (-c*t):ℂ)) (volume.restrict (Ioi 0)) := h.ofReal
  exact hh.comp_fst normals

theorem weight_symbol {c : ℝ} (hc : 0<c) (d x y : ℝ) :
    (∫ p, timeWeight c p * osc (dot (shift d p.1 p.2) (x,y)) ∂clocks) =
      (((c+quadratic x y:ℝ):ℂ) + ((d*(x+y):ℝ):ℂ)*I)⁻¹ := by
  have hm : Integrable (fun p => timeWeight c p * osc (dot (shift d p.1 p.2) (x,y))) clocks := by
    apply (weight_integrable hc).norm.mono'
    · apply Continuous.aestronglyMeasurable; unfold timeWeight osc dot shift; fun_prop
    · exact Eventually.of_forall fun p => by simp
  rw [clocks,integral_prod _ hm]
  let D : ℂ := ((c+quadratic x y:ℝ):ℂ) + ((d*(x+y):ℝ):ℂ)*I
  have hdre : D.re = c+quadratic x y := by simp only [D,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
  have hp : 0 < D.re := by rw [hdre]; unfold quadratic; positivity
  calc
    _ = ∫ t : ℝ in Ioi 0, Complex.exp (-D*t) := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro t ht
      change (∫ g, (Real.exp (-c*t):ℂ) * osc (dot (shift d t g) (x,y)) ∂normals) = _
      rw [integral_const_mul,heat_char d t x y (le_of_lt ht),Complex.ofReal_exp,← Complex.exp_add]
      congr 1; unfold D; push_cast; ring
    _ = D⁻¹ := by rw [integral_exp_mul_complex_Ioi (by simpa using hp)]; simp
end

section
open MeasureTheory ProbabilityTheory Filter Set Complex

def peak (a : ℝ) := (2*Real.pi)^2 * Real.Gamma (3*a)

theorem peak_pos {a : ℝ} (ha : 0<a) : 0<peak a := by
  unfold peak; apply mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))

theorem dirichlet_pos {a : ℝ} (ha : 0<a) (u v : ℝ) : 0<dirichlet a u v := by
  dsimp [dirichlet,scaleD]; exact mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))

theorem dirichlet_tilt {a e : ℝ} (ha : 0<a) (he : 0≤e) (hea : e≤a) (u v : ℝ) :
    dirichlet a u v ≤ peak a * Real.exp (e*(u+v)) := by
  have h0 : 1≤rate u v := by unfold rate; linarith [Real.exp_pos u,Real.exp_pos v]
  have hu : u ≤ Real.log (rate u v) := by
    rw [← Real.exp_le_exp,Real.exp_log (by linarith)]; unfold rate; linarith [Real.exp_pos v]
  have hv : v ≤ Real.log (rate u v) := by
    rw [← Real.exp_le_exp,Real.exp_log (by linarith)]; unfold rate; linarith [Real.exp_pos u]
  have hlog := Real.log_nonneg h0
  have he' : a*(u+v)-3*a*Real.log (rate u v) ≤ e*(u+v) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hea) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr hea) (sub_nonneg.mpr hv),
      mul_nonneg ha.le hlog,mul_nonneg he hlog]
  calc
    dirichlet a u v = peak a * Real.exp (a*(u+v)-3*a*Real.log (rate u v)) := by unfold dirichlet scaleD peak; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he') (peak_pos ha).le

theorem dirichlet_le {a : ℝ} (ha : 0<a) (u v : ℝ) : dirichlet a u v ≤ peak a := by
  simpa using dirichlet_tilt ha le_rfl ha.le u v

theorem continuous_dirichlet (a : ℝ) : Continuous (fun z : Plane => dirichlet a z.1 z.2) := by
  have h : ∀ z : Plane, rate z.1 z.2 ≠ 0 := fun z => by unfold rate; positivity
  have hlog : Continuous (fun z : Plane => Real.log (rate z.1 z.2)) :=
    (show Continuous (fun z : Plane => rate z.1 z.2) by unfold rate; fun_prop).log h
  unfold dirichlet scaleD
  fun_prop


theorem value_cont (a d u v : ℝ) : Continuous (fun p : ℝ × Plane => value a d u v p.1 p.2) := by
  exact (continuous_dirichlet a).comp (by unfold shift; fun_prop : Continuous (fun p : ℝ × Plane =>
    (u + (shift d p.1 p.2).1, v + (shift d p.1 p.2).2)))

theorem value_integrable {a : ℝ} (ha : 0<a) (d u v t : ℝ) : Integrable (value a d u v t) normals := by
  apply (integrable_const (μ:=normals) (peak a)).mono'
  · exact ((value_cont a d u v).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun g => by rw [Real.norm_eq_abs,abs_of_pos (show 0 < value a d u v t g from dirichlet_pos ha _ _)]; exact dirichlet_le ha _ _

theorem measurable_profile (a d u v : ℝ) : Measurable (profile a d u v) :=
  (value_cont a d u v).stronglyMeasurable.integral_prod_right.measurable

theorem profile_pos {a : ℝ} (ha : 0<a) (d u v t : ℝ) : 0 < profile a d u v t := by
  apply (integral_pos_iff_support_of_nonneg (fun g => (dirichlet_pos ha _ _).le) (value_integrable ha d u v t)).mpr
  have h : Function.support (value a d u v t) = univ := eq_univ_of_forall fun g => (dirichlet_pos ha _ _).ne'
  change 0 < normals (Function.support (value a d u v t))
  rw [h,measure_univ]; exact zero_lt_one

theorem profile_le {a : ℝ} (ha : 0<a) (d u v t : ℝ) : profile a d u v t ≤ peak a := by
  calc
    _ ≤ ∫ _ : Plane, peak a ∂normals := integral_mono (value_integrable ha _ _ _ _) (integrable_const _) (fun _ => dirichlet_le ha _ _)
    _ = _ := by simp
end

section
open MeasureTheory ProbabilityTheory Filter Set Complex

def generalSymbol (c d x y : ℝ) : ℂ := ((c+quadratic x y:ℝ):ℂ) + ((d*(x+y):ℝ):ℂ)*I
def transform (a c d u v : ℝ) :=
  inverseIntegral (fun z => numerator a z.1 z.2 / generalSymbol c d z.1 z.2) u v

theorem heat_formula {a c : ℝ} (ha : 0<a) (hc : 0<c) (d u v : ℝ) :
    transform a c d u v = (answer a c d u v : ℂ) := by
  letI : SFinite clocks := by unfold clocks; infer_instance
  let sh := fun p : ℝ × Plane => shift d p.1 p.2
  let A := timeWeight c
  let f := fun z : Plane => numerator a z.1 z.2
  have h := mix_inverse sh (by unfold sh shift; fun_prop) A (weight_integrable hc) f (numerator_integrable ha) u v
  have hw (z : Plane) : (∫ s, A s * osc (dot (sh s) z) ∂clocks) * f z =
      numerator a z.1 z.2 / generalSymbol c d z.1 z.2 := by
    rw [weight_symbol hc d z.1 z.2]; exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  simp_rw [hw] at h
  unfold transform
  rw [h]
  let B := fun p : ℝ × Plane => Real.exp (-c*p.1) * value a d u v p.1 p.2
  have hB : Integrable B clocks := by
    apply ((weight_integrable hc).norm.mul_const (peak a)).mono'
    · apply Continuous.aestronglyMeasurable
      exact (by fun_prop : Continuous fun p : ℝ × Plane => Real.exp (-c*p.1)).mul (value_cont a d u v)
    · apply Eventually.of_forall; intro p
      change ‖Real.exp (-c*p.1)*value a d u v p.1 p.2‖ ≤ ‖(Real.exp (-c*p.1):ℂ)‖ * peak a
      rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Complex.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (show 0 ≤ value a d u v p.1 p.2 from (dirichlet_pos ha _ _).le)]
      exact mul_le_mul_of_nonneg_left (dirichlet_le ha _ _) (Real.exp_pos _).le
  calc
    _ = ∫ p, (B p : ℂ) ∂clocks := by
      apply integral_congr_ae; filter_upwards with p
      rw [show inverseIntegral f (u+(sh p).1) (v+(sh p).2) = _ from numerator_inverse ha _ _]
      exact (Complex.ofReal_mul _ _).symm
    _ = ((∫ p, B p ∂clocks : ℝ):ℂ) := integral_ofReal
    _ = _ := by
      congr 1
      rw [clocks,integral_prod _ hB]
      simp only [B,answer,profile,integral_const_mul]

theorem actual_symbol (a l x y : ℝ) :
    generalSymbol (gap a l) 2 x y = denominator a l x y := by
  rw [symbol]; unfold generalSymbol; push_cast; ring

theorem positive_answer {a c : ℝ} (ha : 0<a) (hc : 0<c) (d u v : ℝ) : 0 < answer a c d u v := by
  have hi : IntegrableOn (fun t => Real.exp (-c*t) * profile a d u v t) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mul_const (peak a)).mono'
    · exact ((by fun_prop : Measurable fun t : ℝ => Real.exp (-c*t)).mul (measurable_profile _ _ _ _)).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (profile_pos ha _ _ _ _).le)]
      exact mul_le_mul_of_nonneg_left (profile_le ha _ _ _ _) (Real.exp_pos _).le
  apply (integral_pos_iff_support_of_nonneg _ hi).mpr
  · have h : Function.support (fun t => Real.exp (-c*t)*profile a d u v t) = univ :=
      eq_univ_of_forall fun t => (mul_pos (Real.exp_pos _) (profile_pos ha _ _ _ _)).ne'
    rw [h,Measure.restrict_apply_univ]; simp
  · intro t; exact (mul_pos (Real.exp_pos _) (profile_pos ha _ _ _ _)).le
end

section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

theorem normal_mgf (b : ℝ) : (∫ x, Real.exp (b*x) ∂std) = Real.exp (b^2/2) := by
  have h := congrFun (mgf_id_gaussianReal (μ:=0) (v:=1)) b
  simpa [std,mgf] using h

theorem profile_tilt {a e : ℝ} (ha : 0<a) (he : 0≤e) (hea : e≤a)
    (d u v t : ℝ) (ht : 0≤t) :
    profile a d u v t ≤ (peak a * Real.exp (e*(u+v))) * Real.exp ((-2*d*e+6*e^2)*t) := by
  let k := 3*e*Real.sqrt t
  let j := e*Real.sqrt (3*t)
  let C := peak a * Real.exp (e*(u+v) - 2*d*e*t)
  have hC : Integrable (fun g : Plane => C * (Real.exp (k*g.1) * Real.exp (j*g.2))) normals :=
    ((integrable_exp_mul_gaussianReal (μ:=0) (v:=1) k).mul_prod (integrable_exp_mul_gaussianReal (μ:=0) (v:=1) j)).const_mul C
  calc
    _ ≤ ∫ g : Plane, C * (Real.exp (k*g.1) * Real.exp (j*g.2)) ∂normals := by
      apply integral_mono (value_integrable ha d u v t) hC
      intro g
      apply le_trans (dirichlet_tilt ha he hea _ _)
      apply le_of_eq
      change peak a * Real.exp _ = (peak a * Real.exp _) * _
      rw [mul_assoc,← Real.exp_add,← Real.exp_add]
      congr 2
      unfold shift k j; dsimp; ring
    _ = _ := by
      rw [integral_const_mul,normals,integral_prod_mul (fun x => Real.exp (k*x)) (fun y => Real.exp (j*y)),normal_mgf,normal_mgf]
      dsimp only [C]
      rw [mul_assoc,← Real.exp_add,← Real.exp_add]
      conv_rhs => rw [mul_assoc,← Real.exp_add]
      congr 2
      have hk : k^2 = (3*e)^2*t := by simp only [k,mul_pow,Real.sq_sqrt ht]
      have hj : j^2 = e^2*(3*t) := by simp only [j,mul_pow,Real.sq_sqrt (show 0 ≤ 3*t by positivity)]
      rw [hk,hj]; ring

theorem critical_integrable {a : ℝ} (ha : 0<a) (u v : ℝ) :
    IntegrableOn (profile a 2 u v) (Ioi 0) := by
  let e := min a (1/3)
  have he : 0<e := lt_min ha (by norm_num)
  have hle : e≤a := min_le_left _ _
  have hsmall : e≤1/3 := min_le_right _ _
  have hneg : -2*2*e+6*e^2 < 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) he.le]
  have hi := (integrableOn_exp_mul_Ioi hneg 0).const_mul (peak a*Real.exp (e*(u+v)))
  apply hi.mono' (measurable_profile _ _ _ _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (profile_pos ha 2 u v t).le]
  exact profile_tilt ha he.le hle _ _ _ _ ht.le

theorem at_threshold {a : ℝ} (ha : 0<a) (u v : ℝ) :
    Tendsto (fun c => answer a c 2 u v) (𝓝[>] 0) (𝓝 (∫ t : ℝ in Ioi 0, profile a 2 u v t)) := by
  apply tendsto_integral_filter_of_dominated_convergence (profile a 2 u v)
  · exact Eventually.of_forall fun c => ((by fun_prop : Measurable fun t : ℝ => Real.exp (-c*t)).mul (measurable_profile _ _ _ _)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with c hc
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have hE : Real.exp (-c*t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht.le)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (profile_pos ha 2 u v t).le)]
    exact mul_le_of_le_one_left (profile_pos ha 2 u v t).le hE
  · exact critical_integrable ha u v
  · apply Eventually.of_forall
    intro t
    have h : ContinuousAt (fun c : ℝ => Real.exp (-c*t)*profile a 2 u v t) 0 := by fun_prop
    simpa using (h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
end

section
open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology

def G (z : Plane) := Real.exp (-quadratic z.1 z.2)

theorem gaussian_int : Integrable G := by
  have h := integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)
  apply (h.mul_prod h).mono'
  · apply Continuous.aestronglyMeasurable; unfold G quadratic; fun_prop
  · apply Eventually.of_forall; intro z
    change ‖Real.exp _‖ ≤ Real.exp _ * Real.exp _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold quadratic; nlinarith [sq_nonneg (z.1+z.2)]

theorem gaussian_mass : (∫ z : Plane, G z) = Real.pi/Real.sqrt 3 := by
  change (∫ z : Plane, G z ∂((volume : Measure ℝ).prod volume)) = _
  rw [integral_prod_symm _ gaussian_int]
  have h (y : ℝ) : (∫ x : ℝ, G (x,y)) =
      Real.exp (-(3/2)*y^2) * (Real.pi/2)^(1/2:ℝ) := by
    calc
      _ = ∫ x : ℝ, Real.exp (-(3/2)*y^2) * Real.exp (-2*(x+y/2)^2) := by
        apply integral_congr_ae; filter_upwards with x
        unfold G quadratic; rw [← Real.exp_add]; congr 1; ring
      _ = _ := by
        rw [integral_const_mul,integral_add_right_eq_self (fun x : ℝ => Real.exp (-2*x^2)),
          integral_gaussian]; rw [Real.sqrt_eq_rpow]
  simp_rw [h]
  rw [integral_mul_const,integral_gaussian,← Real.sqrt_eq_rpow,← Real.sqrt_mul (by positivity)]
  rw [show Real.pi / (3/2) * (Real.pi/2) = Real.pi^2/3 by ring]
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq Real.pi_pos.le]

def amplitude (a u v : ℝ) (z : Plane) := osc (dot (u,v) z) * numerator a z.1 z.2

theorem continuous_amplitude {a : ℝ} (ha : 0<a) (u v : ℝ) : Continuous (amplitude a u v) := by
  have hg := continuous_gamma ha
  unfold amplitude numerator
  apply Continuous.mul (by unfold dot osc; fun_prop)
  exact (((hg.comp (continuous_fst.add continuous_snd)).mul (hg.comp continuous_fst.neg)).mul
    (hg.comp continuous_snd.neg))

theorem amp_bound {a : ℝ} (ha : 0<a) (u v : ℝ) (z : Plane) :
    ‖amplitude a u v z‖ ≤ Real.Gamma a ^ 3 := by
  have h (t : ℝ) : ‖Gamma (vertical a t)‖ ≤ Real.Gamma a := by
    simpa only [real_vertical] using gamma_vertical (s:=vertical a t) (by simpa using ha)
  simp only [amplitude,norm_mul,norm_osc,one_mul,numerator,norm_mul]
  calc
    _ ≤ (Real.Gamma a * Real.Gamma a) * Real.Gamma a := by gcongr <;> apply h
    _ = _ := by ring

theorem heat_slice {a : ℝ} (ha : 0<a) {t : ℝ} (ht : 0≤t) (u v : ℝ) :
    (∫ z : Plane, amplitude a u v z * (Real.exp (-t*quadratic z.1 z.2):ℂ)) =
      (profile a 0 u v t : ℂ) := by
  let f := fun z : Plane => numerator a z.1 z.2
  have h := mix_inverse (shift 0 t) (by unfold shift; fun_prop) (fun _ => (1:ℂ))
    (integrable_const (μ:=normals) _) f (numerator_integrable ha) u v
  simp only [one_mul] at h
  simp_rw [heat_char 0 t _ _ ht] at h
  simp only [f,numerator_inverse ha,neg_zero,zero_mul,Complex.ofReal_zero,add_zero,
    ← Complex.ofReal_exp] at h
  calc
    _ = inverseIntegral (fun z => (Real.exp (-t*quadratic z.1 z.2):ℂ) * numerator a z.1 z.2) u v := by
      apply integral_congr_ae; filter_upwards with z
      change (osc (dot (u,v) z)*_) * _ = osc (dot (u,v) z)*(_*_)
      ring
    _ = _ := h.trans (show (∫ s, (value a 0 u v t s : ℂ) ∂normals) = (profile a 0 u v t : ℂ) from integral_ofReal)
end

section
open MeasureTheory Filter Set Complex
open scoped Topology

theorem scaled_slice {a : ℝ} (ha : 0<a) (u v : ℝ) {t : ℝ} (ht : 0<t) :
    (∫ z : Plane, amplitude a u v ((Real.sqrt t)⁻¹ • z) * (G z : ℂ)) =
      ((t * profile a 0 u v t : ℝ):ℂ) := by
  let F := fun z : Plane => amplitude a u v z * (Real.exp (-t*quadratic z.1 z.2):ℂ)
  have h := Measure.integral_comp_smul (volume : Measure Plane) F (Real.sqrt t)⁻¹
  have hpow : |(((Real.sqrt t)⁻¹)^Module.finrank ℝ Plane)⁻¹| = t := by
    simp [Plane,Module.finrank_prod,inv_pow,Real.sq_sqrt ht.le,abs_of_pos ht]
  rw [hpow,show (∫ z, F z) = _ from heat_slice ha ht.le u v,Complex.real_smul,← Complex.ofReal_mul] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with z
  change _ = amplitude a u v ((Real.sqrt t)⁻¹ • z) * _
  congr 1
  have he : -t*quadratic ((Real.sqrt t)⁻¹*z.1) ((Real.sqrt t)⁻¹*z.2) = -quadratic z.1 z.2 := by
    nth_rw 1 [← Real.sq_sqrt ht.le]
    unfold quadratic; field_simp [(Real.sqrt_pos.mpr ht).ne']
  change (Real.exp (-quadratic z.1 z.2) : ℂ) = (Real.exp _ : ℂ)
  rw [← he]; rfl


theorem tail_limit {a : ℝ} (ha : 0<a) (u v : ℝ) :
    Tendsto (fun t => t * profile a 0 u v t) atTop (𝓝 (symmetricTail a)) := by
  let J := fun (t : ℝ) (z : Plane) => amplitude a u v ((Real.sqrt t)⁻¹ • z) * (G z : ℂ)
  have hnum : amplitude a u v 0 = ((Real.Gamma a ^3:ℝ):ℂ) := by
    simp [amplitude,numerator,vertical,osc,dot,Complex.Gamma_ofReal,pow_succ]
  have lim : Tendsto (fun t => ∫ z, J t z) atTop
      (𝓝 (∫ z : Plane, ((Real.Gamma a^3:ℝ):ℂ)*(G z:ℂ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => Real.Gamma a ^ 3 * G z)
    · apply Eventually.of_forall; intro t
      apply Continuous.aestronglyMeasurable
      exact ((continuous_amplitude ha u v).comp (continuous_const_smul _)).mul
        (by unfold G quadratic; fun_prop)
    · apply Eventually.of_forall; intro t
      apply Eventually.of_forall; intro z
      change ‖amplitude _ _ _ _ * (G z:ℂ)‖ ≤ _
      rw [norm_mul,Complex.norm_of_nonneg (show 0 ≤ G z from (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (amp_bound ha _ _ _) (Real.exp_pos _).le
    · exact gaussian_int.const_mul _
    · apply Eventually.of_forall; intro z
      have hs : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹ • z) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).smul_const z
      rw [← hnum]
      exact (((continuous_amplitude ha u v).continuousAt.tendsto.comp hs).mul_const _)
  have hG : (∫ z : Plane, (G z:ℂ)) = ((∫ z : Plane, G z : ℝ):ℂ) := integral_ofReal
  rw [integral_const_mul,hG,gaussian_mass,← Complex.ofReal_mul] at lim
  have h := lim.congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht; exact scaled_slice ha u v ht)
  simpa only [symmetricTail,Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.continuousAt.tendsto.comp h
end

section
open MeasureTheory Filter Set
open scoped Topology

theorem profile_bound_time {a : ℝ} (ha : 0<a) (u v : ℝ) :
    ∃ M : ℝ, 0<M ∧ ∀ t, 0≤t → t*profile a 0 u v t ≤ M := by
  have h := (tail_limit ha u v).eventually (gt_mem_nhds (lt_add_one (symmetricTail a)))
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  let M := max (max R 1 * peak a) (symmetricTail a+1)
  refine ⟨M,lt_of_lt_of_le (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (peak_pos ha)) (le_max_left _ _),?_⟩
  intro t ht
  by_cases h : R≤t
  · exact (hR t h).le.trans (le_max_right _ _)
  · apply le_trans _ (le_max_left _ _)
    exact mul_le_mul (le_trans (le_of_not_ge h) (le_max_left _ _)) (profile_le ha _ _ _ _) (profile_pos ha _ _ _ _).le (le_trans zero_le_one (le_max_right _ _))

def scaled (p : ℝ → ℝ) (L s : ℝ) := Real.exp (-Real.exp (L*(s-1))) * (Real.exp (L*s)*p (Real.exp (L*s)))

theorem scaled_eq (p : ℝ → ℝ) {L : ℝ} (hL : 0<L) :
    (∫ t : ℝ in Ioi 0, Real.exp (-Real.exp (-L)*t)*p t) / L = ∫ s : ℝ, scaled p L s := by
  let f := fun t : ℝ => Real.exp (-Real.exp (-L)*t)*p t
  have hsub : (∫ t in Ioi 0, f t) = ∫ x : ℝ, Real.exp x * f (Real.exp x) := by
    simpa [image_univ,Real.range_exp,abs_of_pos (Real.exp_pos _),smul_eq_mul] using
      integral_image_eq_integral_abs_deriv_smul (f:=Real.exp) MeasurableSet.univ
        (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn f
  have hscale := Measure.integral_comp_mul_left (fun x => Real.exp x * f (Real.exp x)) L
  rw [abs_of_pos (inv_pos.mpr hL), smul_eq_mul,← hsub] at hscale
  rw [div_eq_mul_inv,mul_comm,← hscale]
  apply integral_congr_ae; filter_upwards with s
  dsimp [scaled,f]
  rw [show L*(s-1) = -L+L*s by ring,Real.exp_add]
  ring

def envelope (P M s : ℝ) :=
  (Iic 0).indicator (fun x => P*Real.exp x) s +
  (Ioc 0 1).indicator (fun _ => M) s +
  (Ioi 1).indicator (fun x => (M*Real.exp 1)*Real.exp (-x)) s

theorem envelope_int (P M : ℝ) : Integrable (envelope P M) := by
  apply Integrable.add
  · apply Integrable.add
    · exact (integrable_indicator_iff measurableSet_Iic).2 ((integrableOn_exp_Iic 0).const_mul P)
    · exact (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
  · exact (integrable_indicator_iff measurableSet_Ioi).2 ((integrableOn_exp_neg_Ioi 1).const_mul _)

theorem log_laplace_asymptotic (p : ℝ → ℝ) (hm : Measurable p) (hp : ∀ t, 0≤p t)
    (K P M : ℝ) (hP : ∀ t, p t ≤ P) (hM : ∀ t, 0≤t → t*p t ≤ M)
    (hlim : Tendsto (fun t => t*p t) atTop (𝓝 K)) :
    Tendsto (fun L => (∫ t : ℝ in Ioi 0, Real.exp (-Real.exp (-L)*t)*p t) / L) atTop (𝓝 K) := by
  let target : ℝ → ℝ := (Ioo 0 1).indicator fun _ => K
  have hl : Tendsto (fun L => ∫ s : ℝ, scaled p L s) atTop (𝓝 (∫ s : ℝ, target s)) := by
    apply tendsto_integral_filter_of_dominated_convergence (envelope P M)
    · apply Eventually.of_forall; intro L
      apply Measurable.aestronglyMeasurable; unfold scaled; fun_prop
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
      apply Eventually.of_forall; intro s
      let E := Real.exp (L*s)
      let w := Real.exp (-Real.exp (L*(s-1)))
      have h0 : 0≤E*p E := mul_nonneg (Real.exp_pos _).le (hp _)
      have hw : w≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
      change ‖w*(E*p E)‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
      by_cases hs : s≤0
      · have hE : E≤Real.exp s := Real.exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hL) hs])
        have ho : s ∉ Ioc (0:ℝ) 1 := fun h => (not_lt_of_ge hs) h.1
        have ht : s ∉ Ioi (1:ℝ) := by intro h; change 1<s at h; linarith
        simp only [envelope,indicator_of_mem (show s ∈ Iic (0:ℝ) from hs),indicator_of_notMem ho,indicator_of_notMem ht,add_zero]
        exact (mul_le_of_le_one_left h0 hw).trans ((mul_le_mul hE (hP E) (hp _) (Real.exp_pos _).le).trans_eq (mul_comm _ _))
      · have h1 : s ∉ Iic (0:ℝ) := hs
        by_cases hs' : s≤1
        · simp only [envelope,indicator_of_notMem h1,indicator_of_mem (show s ∈ Ioc (0:ℝ) 1 from ⟨lt_of_not_ge hs,hs'⟩),indicator_of_notMem (show s ∉ Ioi (1:ℝ) from not_lt.mpr hs'),zero_add,add_zero]
          exact (mul_le_of_le_one_left h0 hw).trans (hM _ (Real.exp_pos _).le)
        · have ht : 1<s := lt_of_not_ge hs'
          have ho : s ∉ Ioc (0:ℝ) 1 := fun h => hs' h.2
          simp only [envelope,indicator_of_notMem h1,indicator_of_notMem ho,indicator_of_mem (show s ∈ Ioi (1:ℝ) from ht),zero_add]
          have hw' : w ≤ Real.exp (1-s) := by
            apply Real.exp_le_exp.mpr
            nlinarith [Real.add_one_le_exp (L*(s-1)),mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr ht.le)]
          calc
            _ ≤ Real.exp (1-s)*M := mul_le_mul hw' (hM _ (Real.exp_pos _).le) h0 (Real.exp_pos _).le
            _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring
    · exact envelope_int P M
    · filter_upwards [Measure.ae_ne volume (0:ℝ),Measure.ae_ne volume (1:ℝ)] with s hs0 hs1
      by_cases hpos : 0<s
      · have ht := Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hpos)
        by_cases hlt : s<1
        · have hlow := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hlt))
          have hw := (Real.continuous_exp.continuousAt.tendsto.comp hlow.neg)
          simpa [scaled,target,indicator_of_mem (show s ∈ Ioo (0:ℝ) 1 from ⟨hpos,hlt⟩),Function.comp_def] using hw.mul (hlim.comp ht)
        · have hs : 1<s := lt_of_le_of_ne (le_of_not_gt hlt) hs1.symm
          have hx := Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hs))
          have hw := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx)
          simpa [scaled,target,indicator_of_notMem (show s ∉ Ioo (0:ℝ) 1 from fun h => hlt h.2),Function.comp_def] using hw.mul (hlim.comp ht)
      · have hs : s<0 := lt_of_le_of_ne (le_of_not_gt hpos) hs0
        have hzero := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hs)
        have hlower (L : ℝ) : 0 ≤ scaled p L s := mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hp _))
        have hupper (L : ℝ) : scaled p L s ≤ Real.exp (L*s)*P := by
          apply le_trans (mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (hp _)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)))
          exact mul_le_mul_of_nonneg_left (hP _) (Real.exp_pos _).le
        have h := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hzero.mul_const P) hlower hupper
        simpa [target,indicator_of_notMem (show s ∉ Ioo (0:ℝ) 1 from fun h => hpos h.1)] using h
  have hT : (∫ s : ℝ, target s) = K := by simp [target, integral_indicator measurableSet_Ioo,Real.volume_Ioo]
  rw [hT] at hl
  exact hl.congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL; exact (scaled_eq p hL).symm)
end

section
open MeasureTheory Filter Set Complex
open scoped Topology

theorem original_formula {a l : ℝ} (ha : 0<a) (hc : 0<gap a l) (u v : ℝ) :
    original a l u v = (answer a (gap a l) 2 u v : ℂ) := by
  simpa only [original,transform,actual_symbol] using heat_formula ha hc 2 u v

theorem symmetric_symbol (a l x y : ℝ) :
    symmetricDen a l x y = generalSymbol (l-3*a^2) 0 x y := by
  unfold symmetricDen generalSymbol quadratic
  push_cast
  linear_combination (norm := ring_nf) -(2*(x:ℂ)^2+2*(x:ℂ)*y+2*(y:ℂ)^2) * Complex.I_sq

theorem sym_formula {a l : ℝ} (ha : 0<a) (hc : 0<l-3*a^2) (u v : ℝ) :
    symmetric a l u v = (answer a (l-3*a^2) 0 u v : ℂ) := by
  simpa only [symmetric,transform,symmetric_symbol] using heat_formula ha hc 0 u v

theorem gap_add (a c : ℝ) : gap a (critical a+c) = c := by unfold gap critical; ring

theorem at_critical {a : ℝ} (ha : 0<a) (u v : ℝ) :
    Tendsto (fun c => original a (critical a+c) u v) (𝓝[>] 0)
      (𝓝 ((∫ t : ℝ in Ioi 0, profile a 2 u v t : ℝ):ℂ)) := by
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (at_threshold ha u v)).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with c hc
  rw [original_formula ha (by simpa only [gap_add] using (show 0<c from hc)),gap_add]; rfl

theorem critical_pos {a : ℝ} (ha : 0<a) (u v : ℝ) : 0 < ∫ t : ℝ in Ioi 0, profile a 2 u v t := by
  apply (integral_pos_iff_support_of_nonneg (fun t => (profile_pos ha _ _ _ t).le) (critical_integrable ha u v)).mpr
  have h : Function.support (profile a 2 u v) = univ :=
    eq_univ_of_forall fun t => (profile_pos ha _ _ _ t).ne'
  rw [h,Measure.restrict_apply_univ]; simp

theorem sym_log {a : ℝ} (ha : 0<a) (u v : ℝ) :
    Tendsto (fun c => (symmetric a (3*a^2+c) u v).re / Real.log c⁻¹)
      (𝓝[>] 0) (𝓝 (symmetricTail a)) := by
  obtain ⟨M,_,hM⟩ := profile_bound_time ha u v
  have h := log_laplace_asymptotic (profile a 0 u v) (measurable_profile _ _ _ _)
    (fun t => (profile_pos ha _ _ _ t).le) _ (peak a) M (profile_le ha _ _ _) hM (tail_limit ha u v)
  apply (h.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with c hc
  have hc' : 0 < c := hc
  rw [sym_formula ha (by linarith : 0<3*a^2+c-3*a^2),add_sub_cancel_left,Complex.ofReal_re,Real.log_inv]
  simp only [Function.comp_apply,neg_neg,Real.exp_log hc',answer]

theorem full (a : ℝ) (ha : 0<a) :
    (∀ l, 0 < gap a l →
      Integrable (fun z : Plane => numerator a z.1 z.2 / denominator a l z.1 z.2) ∧
      (∀ u v, original a l u v = (answer a (gap a l) 2 u v : ℂ) ∧ 0 < answer a (gap a l) 2 u v) ∧
      (∀ (u v : ℝ → ℝ), Tendsto u atTop atTop → Tendsto (fun r => original a l (u r) (v r)) atTop (𝓝 0))) ∧
    (∀ u v, 0 < ∫ t : ℝ in Ioi 0, profile a 2 u v t) ∧
    (∀ u v, Tendsto (fun c => original a (critical a+c) u v) (𝓝[>] 0)
        (𝓝 ((∫ t : ℝ in Ioi 0, profile a 2 u v t : ℝ):ℂ))) ∧
    (∀ l, 0 < l-3*a^2 → ∀ u v, symmetric a l u v = (answer a (l-3*a^2) 0 u v : ℂ) ∧
        0 < answer a (l-3*a^2) 0 u v) ∧
    (∀ u v, Tendsto (fun c => (symmetric a (3*a^2+c) u v).re / Real.log c⁻¹)
        (𝓝[>] 0) (𝓝 (symmetricTail a))) := by
  refine ⟨?_, critical_pos ha, at_critical ha, ?_, sym_log ha⟩
  · intro l hc
    exact ⟨quotient_integrable ha hc, fun u v => ⟨original_formula ha hc u v, positive_answer ha hc 2 u v⟩,
      fun u v hu => first_frequency_limit u v hu _⟩
  · intro l hc u v
    exact ⟨sym_formula ha hc u v, positive_answer ha hc 0 u v⟩
end

end OMA.S_mo_67995

theorem OMA.solution : type_of% @OMA.S_mo_67995.main := by
  exact @OMA.S_mo_67995.full
