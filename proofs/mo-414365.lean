import OMAStatements.S_mo_414365

/-!
The gamma reflection formula gives exponential decay on the integration line.
To handle equality at both boundaries we need divergence of the zeta moments.
The function u ↦ −fract(exp u) exp(−u/2) has a jump at zero. Fourier inversion
at continuity points therefore excludes an integrable Fourier transform. Its
transform is ζ(1/2 + 2πiw)/(1/2 + 2πiw). Young’s inequality then rules out
integrability of every even positive moment of ζ, on either half-line.
-/

noncomputable section

section
open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology
namespace ZetaResidue

def fracCut (x : ℝ) : ℂ := (Ioi (1 : ℝ)).indicator (fun t => (↑(Int.fract t : ℝ) : ℂ)) x

lemma measurable_fracCut : Measurable fracCut :=
  (Complex.continuous_ofReal.measurable.comp measurable_fract).indicator measurableSet_Ioi

lemma norm_fracCut (x : ℝ) : ‖fracCut x‖ ≤ 1 := by
  by_cases h : 1 < x
  · simpa [fracCut, h, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
      using (Int.fract_lt_one x).le
  · simp [fracCut, h]

lemma fracCut_local : LocallyIntegrableOn fracCut (Ioi 0) :=
  (locallyIntegrableOn_const (1:ℝ)).mono measurable_fracCut.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa using norm_fracCut t)

lemma fracCut_top : fracCut =O[atTop] fun x:ℝ => x ^ (-(0:ℝ)) :=
  isBigO_of_le _ fun x => by simpa using norm_fracCut x

lemma fracCut_zero (b : ℝ) : fracCut =O[𝓝[>] 0] fun x:ℝ => x ^ (-b) := by
  apply IsBigO.of_bound 1
  filter_upwards [((gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds)] with x hx
  simp [fracCut,not_lt.mpr hx.le]

def fracM (s : ℂ) : ℂ := mellin fracCut (-s)

lemma fracM_diff {s:ℂ} (hs : 0<s.re) : DifferentiableAt ℂ fracM s := by
  exact (mellin_differentiableAt_of_isBigO_rpow fracCut_local fracCut_top
    (show (-s).re < 0 by simpa) (fracCut_zero ((-s).re-1)) (by linarith)).comp s differentiableAt_id.neg

lemma fracM_integrand (s : ℂ) (t : ℝ) :
    (t:ℂ)^(-s-1) • fracCut t =
      (Ioi (1:ℝ)).indicator (fun x:ℝ => (↑(Int.fract x : ℝ) : ℂ)*(x:ℂ)^(-s-1)) t := by
  by_cases h : 1<t <;> simp [fracCut,h, mul_comm]

lemma fracM_eq (s : ℂ) : fracM s = ∫ t:ℝ in Ioi 1, (↑(Int.fract t : ℝ) : ℂ)*(t:ℂ)^(-s-1) := by
  simp_rw [fracM,mellin,fracM_integrand]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num))]

lemma fracM_integrable {s : ℂ} (hs : 0<s.re) :
    IntegrableOn (fun t:ℝ => (↑(Int.fract t : ℝ) : ℂ)*(t:ℂ)^(-s-1)) (Ioi 1) := by
  have h := mellinConvergent_of_isBigO_rpow fracCut_local fracCut_top
    (show (-s).re < 0 by simpa) (fracCut_zero ((-s).re-1)) (by linarith)
  simp only [MellinConvergent,fracM_integrand,IntegrableOn,integrable_indicator_iff measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))] at h
  exact h

end ZetaResidue
end

section
open Set Filter MeasureTheory Complex Asymptotics ArithmeticFunction
open scoped Topology
namespace ZetaResidue

lemma floor_zeta {s:ℂ} (hs : 1<s.re) :
    riemannZeta s = s * ∫ t:ℝ in Ioi 1, (⌊t⌋₊:ℂ)*(t:ℂ)^(-(s+1)) := by
  rw [← LSeries_one_eq_riemannZeta hs]
  have h (n:ℕ) : (∑ _k ∈ Finset.Icc 1 n, (1:ℂ)) = n := by simp
  convert LSeries_eq_mul_integral (1:ℕ→ℂ) zero_le_one hs (LSeriesSummable_one_iff.mpr hs) ?_ using 1
  · simp [h]
  · simp only [Pi.one_apply,h,Real.rpow_one]
    exact isBigO_of_le _ fun n => by simp

lemma frac_identity_large {s:ℂ} (hs : 1<s.re) :
    riemannZeta₁ s = s - (s-1)*s*fracM s := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hp : (-s).re < -1 := by simpa
  have integral_id : (∫ t:ℝ in Ioi 1, (⌊t⌋₊:ℂ)*(t:ℂ)^(-(s+1))) =
      (∫ t:ℝ in Ioi 1, (t:ℂ)^(-s)) - fracM s := by
    rw [fracM_eq,← integral_sub (integrableOn_Ioi_cpow_of_lt hp zero_lt_one)
      (fracM_integrable (by linarith))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have h0 : 0<t := lt_trans zero_lt_one ht
    have hf : (⌊t⌋₊:ℂ) = (t:ℂ) - (Int.fract t:ℝ) := by
      exact_mod_cast (show (⌊t⌋₊:ℝ)=t-Int.fract t by
        rw [natCast_floor_eq_intCast_floor h0.le,Int.fract];ring)
    have eq : (t:ℂ)^(-s) = (t:ℂ)*(t:ℂ)^(-s-1) := by
      calc
        _ = (t:ℂ)^(1+(-s-1)) := by congr 1;ring
        _ = _ := by rw [cpow_add _ _ (ofReal_ne_zero.mpr h0.ne'),cpow_one]
    dsimp only
    rw [hf,eq,show -(s+1) = -s-1 by ring]
    ring
  rw [integral_Ioi_cpow_of_lt hp zero_lt_one] at integral_id
  simp only [ofReal_one,one_cpow] at integral_id
  have e := floor_zeta hs
  rw [integral_id,riemannZeta_eq_inv_sub_mul hs1] at e
  rw [show -s+1= -(s-1) by ring,neg_div_neg_eq] at e
  field_simp [sub_ne_zero.mpr hs1] at e
  linear_combination e

lemma frac_identity {s:ℂ} (hs : 0<s.re) :
    riemannZeta₁ s = s - (s-1)*s*fracM s := by
  let D := {z:ℂ | 0 < z.re}
  have op : IsOpen D := isOpen_lt continuous_const continuous_re
  have cv : Convex ℝ D := (convex_Ioi (0:ℝ)).linear_preimage Complex.reLm
  have H : AnalyticOnNhd ℂ (fun z:ℂ => z-(z-1)*z*fracM z) D := by
    apply DifferentiableOn.analyticOnNhd _ op
    intro z hz
    exact (differentiableAt_id.sub (((differentiableAt_id.sub_const 1).mul differentiableAt_id).mul
      (fracM_diff hz))).differentiableWithinAt
  have H₁ : AnalyticOnNhd ℂ riemannZeta₁ D := fun z _ => differentiable_riemannZeta₁.analyticAt z
  exact H₁.eqOn_of_preconnected_of_eventuallyEq H
    cv.isPreconnected (show (2:ℂ) ∈ D by norm_num [D])
    (eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : 1<(2:ℂ).re))
      fun _ hz => frac_identity_large hz) hs

end ZetaResidue
end

section
open Complex Filter Set MeasureTheory
open scoped ComplexConjugate Topology
namespace CriticalMellin
def line (t:ℝ) : ℂ := 1/2+(t:ℂ)*I

lemma gamma_sq (t:ℝ) : ‖Gamma (line t)‖^2 = Real.pi/Real.cosh (Real.pi*t) := by
  have E : 1-line t = conj (line t) := by
    apply Complex.ext <;> norm_num [line, mul_re, mul_im]
  have sinE : sin (Real.pi*line t) = (Real.cosh (Real.pi*t):ℂ) := by
    have e : (Real.pi:ℂ)*line t = ((Real.pi/2:ℝ):ℂ) + ((Real.pi*t:ℝ):ℂ)*I := by
      dsimp [line];push_cast;ring
    rw [e,sin_add_mul_I,←ofReal_sin,←ofReal_cos,Real.sin_pi_div_two,Real.cos_pi_div_two,
      ← ofReal_cosh];simp
  have main := Complex.Gamma_mul_Gamma_one_sub (line t)
  rw [E,Gamma_conj,Complex.mul_conj,sinE,←ofReal_div] at main
  exact (Complex.sq_norm _).trans (Complex.ofReal_injective main)

lemma line_re (t:ℝ) : (line t).re=1/2 := by norm_num [line,mul_re]

lemma frac_norm (t:ℝ) : ‖ZetaResidue.fracM (line t)‖ ≤ 2 := by
  rw [ZetaResidue.fracM_eq]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ x:ℝ in Ioi 1, x^(-(3:ℝ)/2) := by
      apply setIntegral_mono_on (ZetaResidue.fracM_integrable (s:=line t) (by rw [line_re];norm_num)).norm
        (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one) measurableSet_Ioi
      intro x hx
      have pos : 0<x := zero_lt_one.trans hx
      rw [norm_mul,norm_real,Real.norm_of_nonneg (Int.fract_nonneg _),norm_cpow_eq_rpow_re_of_pos pos,
        sub_re,neg_re,line_re,one_re,show -(1/2:ℝ)-1= -3/2 by norm_num]
      exact mul_le_of_le_one_left (Real.rpow_nonneg pos.le _) (Int.fract_lt_one _).le
    _=2 := by rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one];norm_num

end CriticalMellin
end

section
open Complex Set MeasureTheory Filter
open scoped Topology
namespace CriticalMellin

lemma line_ne_one (t : ℝ) : line t ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [line_re, one_re] at this
  norm_num at this

lemma zeta_line (t : ℝ) :
    riemannZeta (line t) = line t / (line t-1) - line t * ZetaResidue.fracM (line t) := by
  have h := sub_ne_zero.mpr (line_ne_one t)
  rw [riemannZeta_eq_inv_sub_mul (line_ne_one t),
      ZetaResidue.frac_identity (by rw [line_re]; norm_num)]
  field_simp
  <;> ring

lemma line_norm_upper (t : ℝ) : ‖line t‖ ≤ 1/2+|t| := by
  apply (norm_add_le _ _).trans
  simp [norm_div, norm_mul, Real.norm_eq_abs]

lemma zeta_line_norm (t : ℝ) : ‖riemannZeta (line t)‖ ≤ 4*(1+|t|) := by
  have half : 1/2 ≤ ‖line t-1‖ := by
    have h := Complex.abs_re_le_norm (line t-1)
    rw [sub_re, line_re, one_re] at h
    norm_num at h ⊢
    exact h
  have hpos : 0 < ‖line t-1‖ := by linarith
  rw [zeta_line]
  apply (norm_sub_le _ _).trans
  rw [norm_div, norm_mul]
  have A : ‖line t‖ / ‖line t-1‖ ≤ 2 * ‖line t‖ := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_nonneg (norm_nonneg (line t)) (sub_nonneg.mpr half)]
  have B := mul_le_mul_of_nonneg_left (frac_norm t) (norm_nonneg (line t))
  linarith [line_norm_upper t]

def integrand (k:ℕ) (L:ℂ) (t:ℝ) : ℂ :=
  Gamma (line t)^k * riemannZeta (line t)^(2*k) * exp (-(line t)*L)

lemma norm_integrand (k:ℕ) (L:ℂ) (t:ℝ) :
    ‖integrand k L t‖ = ‖Gamma (line t)‖^k * ‖riemannZeta (line t)‖^(2*k) *
      Real.exp (-(L.re/2) + L.im*t) := by
  simp only [integrand, norm_mul, norm_pow, norm_exp]
  congr 2
  rw [mul_re, neg_re, neg_im, line_re]
  have hi : (line t).im=t := by norm_num [line, mul_im]
  rw [hi]
  ring

end CriticalMellin
end

section
open Complex Set MeasureTheory Filter
open scoped Topology
namespace CriticalMellin

lemma cosh_bounds (x:ℝ) : Real.exp |x|/2 ≤ Real.cosh x ∧ Real.cosh x ≤ Real.exp |x| := by
  have hh : Real.cosh x = Real.cosh |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cosh_neg]
  rw [hh, Real.cosh_eq]
  have le : Real.exp (-|x|) ≤ Real.exp |x| := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
  constructor <;> linarith [Real.exp_pos (-|x|)]

lemma gamma_weight (t:ℝ) : 1 ≤ ‖Gamma (line t)‖ * Real.exp (Real.pi * |t| / 2) ∧
    ‖Gamma (line t)‖ * Real.exp (Real.pi * |t| / 2) ≤ 3 := by
  let X := Real.pi*|t|
  have abs_eq : |Real.pi*t|=X := by rw [abs_mul, abs_of_pos Real.pi_pos]
  obtain ⟨ca,cb⟩ := cosh_bounds (Real.pi*t)
  rw [abs_eq] at ca cb
  have he : Real.exp (X/2)^2 = Real.exp X := by
    rw [sq, ← Real.exp_add];congr 1;ring
  have H : (‖Gamma (line t)‖*Real.exp (X/2))^2 = Real.pi*Real.exp X/Real.cosh (Real.pi*t) := by
    rw [mul_pow, gamma_sq, he];ring
  have hp := Real.cosh_pos (Real.pi*t)
  have a : Real.pi ≤ Real.pi*Real.exp X/Real.cosh (Real.pi*t) := by
    apply (le_div_iff₀ hp).mpr
    exact mul_le_mul_of_nonneg_left cb Real.pi_pos.le
  have b : Real.pi*Real.exp X/Real.cosh (Real.pi*t) ≤ 2*Real.pi := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ca)]
  rw [← H] at a b
  change 1 ≤ ‖Gamma (line t)‖*Real.exp (X/2) ∧ ‖Gamma (line t)‖*Real.exp (X/2) ≤ 3
  have hz := mul_nonneg (norm_nonneg (Gamma (line t))) (Real.exp_pos (X/2)).le
  constructor <;> nlinarith [Real.pi_gt_three, Real.pi_lt_four]

end CriticalMellin
end

section
open Real Complex Set Filter MeasureTheory
open scoped Topology FourierTransform
namespace CriticalMellin

def kernel (u:ℝ) : ℂ := -(Int.fract (Real.exp u) * Real.exp (-u/2) : ℝ)
def leftFn (u:ℝ) : ℂ := -(Real.exp u * Real.exp (-u/2) : ℝ)
def rightFn (u:ℝ) : ℂ := -((Real.exp u-1) * Real.exp (-u/2) : ℝ)

lemma kernel_left {u:ℝ} (hu:u<0) : kernel u = leftFn u := by
  rw [kernel, leftFn, Int.fract_eq_self.mpr ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr hu⟩]

lemma kernel_right {u:ℝ} (hu:0<u) (hv:u<Real.log 2) : kernel u = rightFn u := by
  have one : 1 ≤ Real.exp u := (Real.one_lt_exp_iff.mpr hu).le
  have two : Real.exp u < 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp hv
  have fl : ⌊Real.exp u⌋ = (1:ℤ) := Int.floor_eq_iff.mpr (by norm_num at *; exact ⟨one,two⟩)
  simp only [kernel, rightFn, Int.fract, fl, Int.cast_one]

lemma fourier_jump (hf : Integrable kernel) : ¬ Integrable (𝓕 kernel) := by
  intro h
  let g : ℝ → ℂ := 𝓕⁻ (𝓕 kernel)
  have cg : Continuous g := by
    have c : Continuous (𝓕 (𝓕 kernel)) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ h
    change Continuous (fun t:ℝ => 𝓕⁻ (𝓕 kernel) t)
    simp_rw [Real.fourierInv_eq_fourier_neg]
    exact c.comp continuous_neg
  have cl : Continuous leftFn := by unfold leftFn;fun_prop
  have cr : Continuous rightFn := by unfold rightFn;fun_prop
  have leq {x:ℝ} (hx:x<0) : g x = leftFn x := by
    have he : kernel =ᶠ[𝓝 x] leftFn := (gt_mem_nhds hx).mono fun y hy => kernel_left hy
    exact (hf.fourierInv_fourier_eq h (cl.continuousAt.congr he.symm)).trans he.eq_of_nhds
  have req {x:ℝ} (h0:0<x) (h2:x<Real.log 2) : g x = rightFn x := by
    have he : kernel =ᶠ[𝓝 x] rightFn := ((lt_mem_nhds h0).and (gt_mem_nhds h2)).mono
      fun y hy => kernel_right hy.1 hy.2
    exact (hf.fourierInv_fourier_eq h (cr.continuousAt.congr he.symm)).trans he.eq_of_nhds
  have ml : ∀ᶠ t:ℝ in 𝓝[<] 0, t<0 := self_mem_nhdsWithin
  have mr : ∀ᶠ t:ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  have left : g 0=leftFn 0 := tendsto_nhds_unique
    (cg.continuousAt.continuousWithinAt (s:=Iio 0))
    (cl.continuousAt.continuousWithinAt.tendsto.congr'
      (ml.mono fun _ hx => (leq hx).symm))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have right : g 0=rightFn 0 := tendsto_nhds_unique
    (cg.continuousAt.continuousWithinAt (s:=Ioi 0))
    (cr.continuousAt.continuousWithinAt.tendsto.congr'
     ((mr.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h2))).mono
       fun _ hx => (req hx.1 hx.2).symm))
  have := left.symm.trans right
  norm_num [leftFn,rightFn] at this

end CriticalMellin
end

section
open Real Complex Set Filter MeasureTheory
open scoped Topology FourierTransform
namespace CriticalMellin

lemma meas_kernel : Measurable kernel := by
  unfold kernel
  fun_prop

lemma leftFn_exp (u:ℝ) : leftFn u = -(Real.exp (u/2):ℂ) := by
  rw [leftFn, ←Real.exp_add, show u+-u/2=u/2 by ring]

lemma kernel_int : Integrable kernel := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a:=0), integrableOn_union]
  constructor
  · apply Iff.mpr integrableOn_Iic_iff_integrableOn_Iio
    have h : IntegrableOn (fun x:ℝ => Real.exp ((1/2)*x)) (Iio 0) :=
      (integrableOn_exp_mul_Iic (by norm_num : 0<(1/2:ℝ)) 0).mono_set Iio_subset_Iic_self
    apply h.mono' meas_kernel.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iio] with u hu
    rw [kernel_left hu,leftFn_exp,norm_neg,norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact le_of_eq (by congr 1;ring)
  · apply (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) 0).mono'
        meas_kernel.aestronglyMeasurable
    filter_upwards with u
    rw [kernel,norm_neg,norm_real,Real.norm_of_nonneg (mul_nonneg (Int.fract_nonneg _) (exp_pos _).le)]
    rw [show -1/2*u= -u/2 by ring]
    exact mul_le_of_le_one_left (exp_pos _).le (Int.fract_lt_one _).le

lemma ft_nonint : ¬ Integrable (𝓕 kernel) := fourier_jump kernel_int

end CriticalMellin
end

section
open Real Complex Set Filter MeasureTheory
open scoped Topology FourierTransform
namespace CriticalMellin

def twist (t u:ℝ) : ℂ := Complex.exp (-((t*u:ℝ):ℂ)*I) * kernel u

lemma twist_int (t:ℝ) : Integrable (twist t) := by
  apply kernel_int.norm.mono' ((by fun_prop :
    Continuous (fun u:ℝ => Complex.exp (-((t*u:ℝ):ℂ)*I)) ).aestronglyMeasurable.mul
    meas_kernel.aestronglyMeasurable)
  filter_upwards with u
  simp [twist,norm_mul,Complex.norm_exp, mul_re]

lemma left_transform (t:ℝ) :
    (∫ u:ℝ in Iic 0, twist t u) = 1/(line t-1) := by
  have hc : 0 < (1-line t).re := by rw [sub_re,one_re,line_re];norm_num
  have e : (∫ u:ℝ in Iic 0, twist t u) =
      ∫ u:ℝ in Iic 0, -Complex.exp ((1-line t)*(u:ℂ)) := by
    apply setIntegral_congr_ae measurableSet_Iic
    filter_upwards [volume.ae_ne (0:ℝ)] with u hu hmem
    have hn : u<0 := lt_of_le_of_ne hmem hu
    rw [twist,kernel_left hn,leftFn_exp, mul_neg, Complex.ofReal_exp, ←Complex.exp_add]
    congr 2
    unfold line;push_cast;ring
  rw [e,integral_neg,integral_exp_mul_complex_Iic hc]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show 1-line t= -(line t-1) by ring, div_neg, neg_neg]

lemma right_transform (t:ℝ) :
    (∫ u:ℝ in Ioi 0, twist t u) = -ZetaResidue.fracM (line t) := by
  rw [ZetaResidue.fracM_eq, ← integral_neg]
  have h := integral_comp_exp_Ioi
    (fun x:ℝ => -((Int.fract x:ℝ):ℂ)*(x:ℂ)^(-(line t)-1)) 0
  simp only [Real.exp_zero] at h
  simp only [neg_mul] at h
  rw [←h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  change Complex.exp (-((t*u:ℝ):ℂ)*I) * (-(((Int.fract (Real.exp u) * Real.exp (-u/2) : ℝ):ℂ))) =
    (Real.exp u:ℝ) • (-(((Int.fract (Real.exp u):ℝ):ℂ)*(Real.exp u:ℂ)^(-(line t)-1)))
  simp only [Complex.ofReal_mul, Complex.real_smul]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ←Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp,
    Complex.ofReal_exp (-u/2), Complex.ofReal_exp u]
  have ex : Complex.exp (-(↑t*↑u)*I) * Complex.exp ((-u/2:ℝ):ℂ) =
      Complex.exp (u:ℂ) * Complex.exp ((u:ℂ)*(-line t-1)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; unfold line;push_cast;ring
  linear_combination -((Int.fract (Real.exp u):ℝ):ℂ) * ex

lemma transform_eq (w:ℝ) :
    𝓕 kernel w = riemannZeta (line (2*Real.pi*w)) / line (2*Real.pi*w) := by
  let t := 2*Real.pi*w
  have non : line t ≠ 0 := by
    intro e;have h := congrArg Complex.re e;rw [line_re,zero_re] at h;norm_num at h
  rw [Real.fourier_real_eq_integral_exp_smul]
  have e (u:ℝ) : (-2*Real.pi*u*w) = -(t*u) := by dsimp [t];ring
  simp_rw [e, Complex.ofReal_neg, smul_eq_mul]
  change (∫ u:ℝ, twist t u) = riemannZeta (line t)/line t
  rw [←integral_add_compl measurableSet_Iic (twist_int t),compl_Iic,left_transform,right_transform,zeta_line]
  field_simp [non, sub_ne_zero.mpr (line_ne_one t)] <;> ring

end CriticalMellin
end

section
open Real Complex Set Filter MeasureTheory
open scoped Topology FourierTransform
namespace CriticalMellin

lemma line_cont : Continuous line := by unfold line;fun_prop
lemma line_nonzero (t:ℝ) : line t ≠ 0 := by
  intro e
  have h := congrArg Complex.re e;rw [line_re, zero_re] at h;norm_num at h
lemma zeta_cont : Continuous (fun t:ℝ => riemannZeta (line t)) := continuous_iff_continuousAt.mpr
  fun t => (differentiableAt_riemannZeta (line_ne_one t)).continuousAt.comp line_cont.continuousAt
lemma norm_lower (t:ℝ) : 1+‖t‖ ≤ 3*‖line t‖ := by
  have a := Complex.abs_re_le_norm (line t)
  have b := Complex.abs_im_le_norm (line t)
  rw [line_re] at a
  rw [show (line t).im=t by norm_num [line,mul_im]] at b
  rw [Real.norm_eq_abs]
  norm_num at a
  linarith

lemma nonintegrable_moment (n:ℕ) (hn:1<n) :
    ¬ Integrable (fun t:ℝ => ‖riemannZeta (line t)‖ ^ n) := by
  intro hint
  have hp : 1<(n:ℝ) := by exact_mod_cast hn
  let q := Real.conjExponent n
  have conj : (n:ℝ).HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq : 1 < q := (Real.holderConjugate_iff.mp conj.symm).1
  have hj : Integrable (fun t:ℝ => (1+‖t‖)^(-q)) := integrable_one_add_norm (by simpa using hq)
  have dom := ((hint.div_const (n:ℝ)).add (hj.div_const q)).const_mul 3
  have hf : Integrable (fun t:ℝ => riemannZeta (line t)/line t) := by
    apply dom.mono' (zeta_cont.div line_cont line_nonzero).aestronglyMeasurable
    filter_upwards with t
    have pos : 0 < 1+‖t‖ := by positivity
    have cmp : ‖riemannZeta (line t)‖ / ‖line t‖ ≤
        3*(‖riemannZeta (line t)‖ * (1+‖t‖)⁻¹) := by
      apply (div_le_iff₀ (norm_pos_iff.mpr (line_nonzero t))).mpr
      have h := mul_le_mul_of_nonneg_left (norm_lower t) (norm_nonneg (riemannZeta (line t)))
      field_simp [pos.ne'];nlinarith
    have hy := Real.young_inequality_of_nonneg (norm_nonneg (riemannZeta (line t))) (inv_nonneg.mpr pos.le) conj
    rw [Real.rpow_natCast,Real.inv_rpow pos.le,←Real.rpow_neg pos.le] at hy
    simp only [Pi.div_apply,Pi.add_apply,norm_div]
    exact cmp.trans (mul_le_mul_of_nonneg_left hy (by norm_num))
  apply ft_nonint
  change Integrable (fun w:ℝ => 𝓕 kernel w)
  simp_rw [transform_eq]
  exact (integrable_comp_mul_left_iff _ (by positivity : 2*Real.pi ≠ 0)).mpr hf

end CriticalMellin
end

section
open Real Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace CriticalMellin

lemma zeta_even (t:ℝ) : ‖riemannZeta (line (-t))‖ = ‖riemannZeta (line t)‖ := by
  have e : line (-t)= conj (line t) := by
    apply Complex.ext <;> norm_num [line,mul_re,mul_im]
  rw [e,riemannZeta_conj, Complex.norm_conj]

lemma nonint_Ioi (n:ℕ) (hn:1<n) :
    ¬ IntegrableOn (fun t:ℝ => ‖riemannZeta (line t)‖ ^ n) (Ioi 0) := by
  intro h
  apply nonintegrable_moment n hn
  rw [← integrableOn_univ,← Iic_union_Ioi (a:=0),integrableOn_union]
  refine ⟨?_,h⟩
  apply Iff.mpr integrableOn_Iic_iff_integrableOn_Iio
  have hneg : IntegrableOn (fun t:ℝ => ‖riemannZeta (line t)‖^n) (Ioi (-0)) := by simpa using h
  have hn' : IntegrableOn (fun t:ℝ => ‖riemannZeta (line (-t))‖^n) (Iio 0) := hneg.comp_neg_Iio
  simpa only [zeta_even] using hn'

lemma weighted_norm (k:ℕ) (L:ℂ) (t:ℝ) :
    ‖integrand k L t‖ = (‖Gamma (line t)‖*Real.exp (Real.pi*|t|/2))^k *
      ‖riemannZeta (line t)‖^(2*k) *
      Real.exp (-(L.re/2)+L.im*t-(k:ℝ)*(Real.pi*|t|/2)) := by
  rw [norm_integrand,mul_pow,←Real.exp_nat_mul]
  rw [show ‖Gamma (line t)‖^k* Real.exp (↑k * (π * |t| / 2)) * ‖riemannZeta (line t)‖^(2*k) *
      Real.exp (-(L.re/2)+L.im*t-↑k*(π*|t|/2)) =
      ‖Gamma (line t)‖^k*‖riemannZeta (line t)‖^(2*k) *
      (Real.exp (↑k * (π * |t| / 2)) * Real.exp (-(L.re/2)+L.im*t-↑k*(π*|t|/2))) by ring]
  rw [←Real.exp_add]
  congr 2;ring

lemma lower_if (k:ℕ) (L:ℂ) {t:ℝ} (ht:(k:ℝ)*(Real.pi*|t|/2)≤L.im*t) :
    ‖riemannZeta (line t)‖^(2*k)*Real.exp (-(L.re/2)) ≤ ‖integrand k L t‖ := by
  rw [weighted_norm]
  apply mul_le_mul _ (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (gamma_weight t).1)

end CriticalMellin
end

section
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace CriticalMellin

lemma poly_exp {c:ℝ} (hc:0<c) (n:ℕ) :
    Integrable (fun t:ℝ => (1+|t|)^n * Real.exp (-c*|t|)) := by
  have hp (m:ℕ) : IntegrableOn (fun x:ℝ => x^m*Real.exp (-c*x)) (Ioi 0) := by
    simpa only [Real.rpow_natCast,Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(m:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) m]) zero_lt_one hc)
  have allj (d:ℕ) : ∀ j:ℕ, IntegrableOn (fun x:ℝ => (1+x)^d*x^j*Real.exp (-c*x)) (Ioi 0) := by
    induction d with
    | zero => intro j; simpa using hp j
    | succ d ih =>
      intro j
      apply ((ih j).add (ih (j+1))).congr_fun _ measurableSet_Ioi
      intro x _; dsimp; rw [pow_succ, pow_succ]; ring
  have h : IntegrableOn (fun t:ℝ => (1+|t|)^n*Real.exp (-c*|t|)) (Ioi 0) := by
    apply (allj n 0).congr_fun _ measurableSet_Ioi
    intro x hx; simp [abs_of_pos (mem_Ioi.mp hx)]
  rw [← integrableOn_univ,← Iic_union_Ioi (a:=0),integrableOn_union]
  refine ⟨?_,h⟩
  apply Iff.mpr integrableOn_Iic_iff_integrableOn_Iio
  have hn : IntegrableOn (fun t:ℝ => (1+|t|)^n*Real.exp (-c*|t|)) (Ioi (-0)) := by simpa using h
  have hn' : IntegrableOn (fun t:ℝ => (1+|-t|)^n*Real.exp (-c*|-t|)) (Iio 0) := hn.comp_neg_Iio
  simpa only [abs_neg] using hn'

lemma integrand_cont (k:ℕ) (L:ℂ) : Continuous (integrand k L) := by
  have g : Continuous (fun t:ℝ => Gamma (line t)) := continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_Gamma _ (fun m he => by
      have h := congrArg Complex.re he
      rw [line_re,neg_re,natCast_re] at h
      have := Nat.cast_nonneg (α:=ℝ) m;linarith)).comp line_cont.continuousAt
  exact ((g.pow k).mul (zeta_cont.pow (2*k))).mul (Complex.continuous_exp.comp (line_cont.neg.mul continuous_const))

lemma upper_region {k:ℕ} {L:ℂ} (h:|L.im| < (k:ℝ)*Real.pi/2) : Integrable (integrand k L) := by
  let c := (k:ℝ)*Real.pi/2-|L.im|
  have hc : 0<c := sub_pos.mpr h
  have ht := (poly_exp hc (2*k)).const_mul (3^k*4^(2*k)*Real.exp (-(L.re/2)))
  apply ht.mono' (integrand_cont k L).aestronglyMeasurable
  filter_upwards with t
  rw [weighted_norm]
  have B : L.im*t ≤ |L.im| * |t| := by rw [←abs_mul];exact le_abs_self _
  have D : Real.exp (-(L.re/2)+L.im*t-(k:ℝ)*(Real.pi*|t|/2)) ≤
      Real.exp (-(L.re/2))*Real.exp (-c*|t|) := by
    rw [←Real.exp_add,Real.exp_le_exp];dsimp [c];linarith
  calc
    _ ≤ 3^k*(4*(1+|t|))^(2*k)*(Real.exp (-(L.re/2))*Real.exp (-c*|t|)) := by
      gcongr
      · exact (gamma_weight _).2
      · exact zeta_line_norm _
    _ = _ := by rw [mul_pow];ring

lemma lower_region {k:ℕ} (hk:0<k) {L:ℂ} (hi:Integrable (integrand k L)) :
    |L.im| < (k:ℝ)*Real.pi/2 := by
  by_contra! h
  apply nonint_Ioi (2*k) (by omega)
  let C := Real.exp (-(L.re/2))
  have hc : 0<C := Real.exp_pos _
  have tail (e:ℝ) (he: e=1 ∨ e= -1) (hs:(k:ℝ)*Real.pi/2 ≤ L.im*e) :
      IntegrableOn (fun t:ℝ => ‖riemannZeta (line t)‖^(2*k)) (Ioi 0) := by
    have hne : e≠0 := by rcases he with rfl|rfl <;> norm_num
    have a := ((integrable_comp_mul_left_iff _ hne).mpr hi).norm.integrableOn (s:=Ioi 0)
    apply (a.div_const C).mono' ((zeta_cont.norm.pow (2*k)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := mem_Ioi.mp ht
    have eq : |e*t| = t := by rcases he with rfl|rfl <;> simp [abs_of_pos ht']
    have lo := lower_if k L (t:=e*t) (by rw [eq];nlinarith [mul_le_mul_of_nonneg_right hs ht'.le])
    have even : ‖riemannZeta (line (e*t))‖ = ‖riemannZeta (line t)‖ := by
      rcases he with rfl|rfl <;> simp [zeta_even]
    rw [even] at lo
    simp only [Pi.pow_apply,Real.norm_eq_abs,abs_pow,abs_norm]
    exact (le_div_iff₀ hc).mpr lo
  rcases le_total 0 L.im with h0|h0
  · exact tail 1 (Or.inl rfl) (by simpa [abs_of_nonneg h0] using h)
  · exact tail (-1) (Or.inr rfl) (by simpa [abs_of_nonpos h0] using h)

end CriticalMellin
end

section
open Complex Set MeasureTheory
namespace CriticalMellin

lemma integral_criterion (k:ℕ) (L:ℂ) : Integrable (integrand k L) ↔ |L.im| < (k:ℝ)*Real.pi/2 := by
  cases k with
  | succ k => exact ⟨lower_region (Nat.succ_pos k),upper_region⟩
  | zero =>
    refine ⟨fun hi => ?_,upper_region⟩
    exfalso
    let e:ℝ := if 0≤L.im then 1 else -1
    have he : e=1 ∨ e= -1 := by dsimp [e];split <;> simp
    have ne : e≠0 := by rcases he with h|h <;> simp [h]
    have pos : 0 ≤ L.im*e := by dsimp [e];split <;> simp_all <;> linarith
    have a := ((integrable_comp_mul_left_iff _ ne).mpr hi).norm.integrableOn (s:=Ioi 0)
    have c : IntegrableOn (fun _:ℝ => Real.exp (-(L.re/2))) (Ioi 0) := by
      apply a.mono' aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h := lower_if 0 L (t:=e*t) (by simpa [←mul_assoc] using mul_nonneg pos (mem_Ioi.mp ht).le)
      simpa using h
    simpa [integrableOn_const_iff,Real.volume_Ioi,Real.exp_ne_zero] using c

end CriticalMellin

namespace OMA.S_mo_414365

lemma base_ne (k:ℕ) (s:ℂ) : base k s ≠ 0 := by
  unfold base; apply mul_ne_zero _ (Complex.exp_ne_zero _)
  exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)

lemma norm_prefactor (k:ℕ) (s L:ℂ) : Integrable (contour k s L) ↔ Integrable (CriticalMellin.integrand k L) := by
  let a := exp (I*s/2)*I
  have ne : a≠0 := mul_ne_zero (exp_ne_zero _) I_ne_zero
  have eq : contour k s L = fun t:ℝ => a*CriticalMellin.integrand k L t := by
    funext t
    change exp (I*s/2)*CriticalMellin.integrand k L t*I = (exp (I*s/2)*I)*CriticalMellin.integrand k L t
    ring
  rw [eq]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr ne) _

lemma log_exp_base (k:ℕ) (s:ℂ) : exp (continuedLog k s) = base k s := by
  have a : exp ((Real.log (2*Real.pi):ℂ) + ((Real.pi/2:ℝ):ℂ)*I) = 2*(Real.pi:ℂ)*I := by
    rw [exp_add, ← ofReal_exp, Real.exp_log (by positivity)]
    push_cast;rw [exp_pi_div_two_mul_I]
  rw [continuedLog,sub_eq_add_neg,exp_add,exp_nat_mul,a,base,neg_mul]

theorem complete (k : ℕ) (s : ℂ) :
    (∀ L : ℂ, exp L = base k s →
      (Integrable (contour k s L) ↔ |L.im| < (k:ℝ)*Real.pi/2)) ∧
    (Integrable (principalContour k s) ↔ |(base k s).arg| < (k:ℝ)*Real.pi/2) ∧
    exp (continuedLog k s) = base k s ∧
    (Integrable (contour k s (continuedLog k s)) ↔ 0 < s.re ∧ s.re < (k:ℝ)*Real.pi) := by
  have allL (L:ℂ) : Integrable (contour k s L) ↔ |L.im| < (k:ℝ)*Real.pi/2 :=
    (norm_prefactor k s L).trans (CriticalMellin.integral_criterion k L)
  refine ⟨fun L _ => allL L, ?_,log_exp_base k s,?_⟩
  · have e : principalContour k s = contour k s (log (base k s)) := by
      funext t;rw [principalContour,contour,cpow_def_of_ne_zero (base_ne k s),mul_comm (log _)]
    rw [e,allL,log_im]
  · rw [allL,abs_lt]
    have e : (continuedLog k s).im = (k:ℝ)*Real.pi/2-s.re := by
      simp [continuedLog,mul_im,mul_re];ring
    rw [e];constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

end OMA.S_mo_414365
end

theorem OMA.solution : type_of% @OMA.S_mo_414365.main := OMA.S_mo_414365.complete
