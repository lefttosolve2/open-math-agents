import OMAStatements.S_mo_258216

/-!
Whole moment inversion, including arbitrary-mass positive-measure nonexistence.
Credits: @strickvl statement #133663; LuHell MO258216/answer258347;
related density warning by GH from MO, answer259939. See the PR body.
The normalization, moment, and uniform signed-density obstruction arguments
and Lean development below are our own.
-/


open Set MeasureTheory
noncomputable section
namespace Meixner258216


def poissonPrim (q t : ℝ) : ℝ := t+Real.arctan (q*Real.sin (2*t)/(1-q*Real.cos (2*t)))
lemma poisson_denom_pos {q : ℝ} (hq : |q|<1) (t : ℝ) : 0<1-q*Real.cos (2*t) := by
  have hle : |q*Real.cos (2*t)|≤|q| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg q) (Real.abs_cos_le_one _)
  have h : |q*Real.cos (2*t)|<1 := hle.trans_lt hq
  linarith [le_abs_self (q*Real.cos (2*t))]

lemma poisson_deriv {q : ℝ} (hq : |q|<1) (t : ℝ) :
    HasDerivAt (poissonPrim q) ((1-q^2)/(1-2*q*Real.cos (2*t)+q^2)) t := by
  have ht : HasDerivAt (fun s : ℝ => 2*s) 2 t := by simpa using (hasDerivAt_id' t).const_mul 2
  have hB := poisson_denom_pos hq t
  have hD : 0<1-2*q*Real.cos (2*t)+q^2 := by
    have hs := Real.sin_sq_add_cos_sq (2*t)
    nlinarith [sq_pos_of_pos hB,sq_nonneg (q*Real.sin (2*t)),
      congrArg (fun x : ℝ => q^2*x) hs]
  have h := (hasDerivAt_id' t).add
    (((ht.sin.const_mul q).div ((ht.cos.const_mul q).const_sub 1) hB.ne').arctan)
  apply h.congr_deriv
  simp only [Pi.div_apply]
  have hs := Real.sin_sq_add_cos_sq (2*t)
  generalize hc : Real.cos (2*t)=c at hB hD hs ⊢
  generalize hsin : Real.sin (2*t)=s at hs ⊢
  have he : (1-q*c)^2+(q*s)^2=1-2*q*c+q^2 := by
    nlinarith [congrArg (fun x : ℝ => q^2*x) hs]
  have hatan : 1+(q*s/(1-q*c))^2=(1-2*q*c+q^2)/(1-q*c)^2 := by
    field_simp [hB.ne']
    nlinarith [he]
  rw [hatan]
  field_simp [hB.ne',hD.ne']
  nlinarith [congrArg (fun x : ℝ => q^2*x) hs,
    congrArg (fun x : ℝ => q^4*x) hs]

lemma integral_poisson {q : ℝ} (hq : |q|<1) :
    (∫ t in (0:ℝ)..Real.pi,(1-q^2)/(1-2*q*Real.cos (2*t)+q^2))=Real.pi := by
  have hpos (t : ℝ) : 0<1-2*q*Real.cos (2*t)+q^2 := by
    have hb := poisson_denom_pos hq t
    have hs := Real.sin_sq_add_cos_sq (2*t)
    nlinarith [sq_pos_of_pos hb,sq_nonneg (q*Real.sin (2*t)),
      congrArg (fun x : ℝ => q^2*x) hs]
  have hc : Continuous (fun t : ℝ => (1-q^2)/(1-2*q*Real.cos (2*t)+q^2)) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro t;exact (hpos t).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => poisson_deriv hq t) (hc.intervalIntegrable _ _)]
  simp [poissonPrim]


lemma ellipse_denom_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) (t : ℝ) :
    0<a^2*Real.sin t^2+b^2*Real.cos t^2 := by
  by_cases hs : Real.sin t=0
  · have hc : Real.cos t^2=1 := by nlinarith [Real.sin_sq_add_cos_sq t]
    simp [hs,hc]
    positivity
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hs))
      (mul_nonneg (sq_nonneg b) (sq_nonneg _))

lemma integral_ellipse {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ t in (0:ℝ)..Real.pi,(a^2*Real.sin t^2+b^2*Real.cos t^2)⁻¹)=Real.pi/(a*b) := by
  let q : ℝ := (a-b)/(a+b)
  have hab : 0<a+b := add_pos ha hb
  have hq : |q|<1 := by
    apply abs_lt.mpr
    dsimp[q]
    exact ⟨(lt_div_iff₀ hab).mpr (by linarith),(div_lt_iff₀ hab).mpr (by linarith)⟩
  have hquad (t : ℝ) : 0<1-2*q*Real.cos (2*t)+q^2 := by
    have hbq := poisson_denom_pos hq t
    have hs := Real.sin_sq_add_cos_sq (2*t)
    nlinarith [sq_pos_of_pos hbq,sq_nonneg (q*Real.sin (2*t)),
      congrArg (fun x : ℝ => q^2*x) hs]
  have he (t : ℝ) : (1-q^2)/(1-2*q*Real.cos (2*t)+q^2)=
      a*b/(a^2*Real.sin t^2+b^2*Real.cos t^2) := by
    apply (div_eq_div_iff (hquad t).ne' (ellipse_denom_pos ha hb t).ne').mpr
    rw [Real.cos_two_mul]
    have hc : Real.cos t^2=1-Real.sin t^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
    rw [hc]
    dsimp[q]
    field_simp [hab.ne']
    <;> ring
  have h := integral_poisson hq
  simp_rw [he,div_eq_mul_inv] at h
  rw [intervalIntegral.integral_const_mul] at h
  apply (eq_div_iff (mul_ne_zero ha.ne' hb.ne')).mpr
  simpa only [mul_comm] using h

def rawWeight (d u t : ℝ) : ℝ :=
  (2*d*u/Real.pi)*Real.sin t^2/(d^2-4*u*(d-u)*Real.cos t^2)

lemma rawWeight_cont {d u : ℝ} (hu : 0<u) (hud : u<d) (hne : d≠2*u) :
    Continuous (rawWeight d u) := by
  have hd : 0<d := hu.trans hud
  have hA : 0 < |d-2*u| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hden (t : ℝ) : d^2-4*u*(d-u)*Real.cos t^2=
      d^2*Real.sin t^2+|d-2*u|^2*Real.cos t^2 := by
    rw [sq_abs]
    have hs : Real.sin t^2=1-Real.cos t^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
    rw [hs];ring
  unfold rawWeight
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t
  rw [hden]
  exact (ellipse_denom_pos hd hA t).ne'

lemma integral_rawWeight {d u : ℝ} (hu : 0<u) (hud : u<d) (hne : d≠2*u) :
    (∫ t in (0:ℝ)..Real.pi,rawWeight d u t)=(d-|d-2*u|)/(2*(d-u)) := by
  have hd : 0<d := hu.trans hud
  have hdu : 0<d-u := sub_pos.mpr hud
  let A : ℝ := |d-2*u|
  have hA : 0<A := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hAsq : A^2=(d-2*u)^2 := sq_abs _
  let D : ℝ → ℝ := fun t => d^2*Real.sin t^2+A^2*Real.cos t^2
  have hD (t : ℝ) : 0<D t := ellipse_denom_pos hd hA t
  have hdc : Continuous D := by dsimp[D];fun_prop
  have hdi : IntervalIntegrable (fun t => (D t)⁻¹) volume 0 Real.pi :=
    (Continuous.inv₀ hdc (fun t => (hD t).ne')).intervalIntegrable _ _
  have heq : rawWeight d u=(fun t => (d/(2*Real.pi*(d-u)))*(1-A^2*(D t)⁻¹)) := by
    funext t
    have hs : Real.sin t^2=1-Real.cos t^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
    have hden : d^2-4*u*(d-u)*Real.cos t^2=D t := by
      dsimp[D];rw[hAsq,hs];ring
    dsimp[rawWeight]
    rw [hden]
    field_simp [(hD t).ne',Real.pi_ne_zero,hdu.ne']
    dsimp[D]
    rw [hAsq,hs]
    ring
  rw [heq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      (hdi.const_mul (A^2)),intervalIntegral.integral_const_mul,
    integral_ellipse hd hA]
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one]
  change d/(2*Real.pi*(d-u))*(Real.pi-A^2*(Real.pi/(d*A)))=(d-A)/(2*(d-u))
  field_simp [Real.pi_ne_zero,hd.ne',hA.ne',hdu.ne']
  <;> ring

open Set MeasureTheory
open OMA.S_mo_258216
lemma weight_denom_pos {d u : ℝ} (hu : 0<u) (hud : u<d) (hne : d≠2*u) (t : ℝ) :
    0<d^2-4*u*(d-u)*Real.cos t^2 := by
  have he : d^2-4*u*(d-u)*Real.cos t^2=(d-2*u)^2+4*u*(d-u)*Real.sin t^2 := by
    have hs : Real.sin t^2=1-Real.cos t^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
    rw[hs];ring
  rw[he]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)

lemma weight_cont {d u : ℝ} (hu : 0<u) (hud : u<d) :
    Continuous (MeixnerMeasure.angleWeight d u) := by
  change Continuous (fun t : ℝ => if d=2*u then 1/Real.pi else
    (2*d*u/Real.pi)*Real.sin t^2/(d^2-4*u*(d-u)*Real.cos t^2))
  by_cases h : d=2*u
  · simpa only [h,if_true] using
      (continuous_const : Continuous (fun _ : ℝ => (1/Real.pi:ℝ)))
  · simp only [h,if_false]
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro t;exact (weight_denom_pos hu hud h t).ne'

lemma weight_nonneg {d u : ℝ} (hu : 0<u) (hud : u<d) (t : ℝ) :
    0≤MeixnerMeasure.angleWeight d u t := by
  by_cases h : d=2*u
  · simp [MeixnerMeasure.angleWeight,h,Real.pi_pos.le]
  · simp only [MeixnerMeasure.angleWeight,h,if_false]
    have hd : 0<d := hu.trans hud
    exact div_nonneg (by positivity) (weight_denom_pos hu hud h t).le

lemma angleX_cont (u : ℝ) : Continuous (MeixnerMeasure.angleX u) := by
  unfold MeixnerMeasure.angleX;fun_prop

lemma base_mass {d u : ℝ} (hu : 0<u) (hud : u<d) :
    MeixnerLaw.angleBase d u univ=ENNReal.ofReal
      (∫ t in (0:ℝ)..Real.pi,MeixnerMeasure.angleWeight d u t) := by
  unfold MeixnerLaw.angleBase
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [←ofReal_integral_eq_lintegral_ofReal ((weight_cont hu hud).intervalIntegrable _ _).1
    (Filter.Eventually.of_forall (fun t => weight_nonneg hu hud t))]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]

lemma base_finite {d u : ℝ} (hu : 0<u) (hud : u<d) :
    IsFiniteMeasure (MeixnerLaw.angleBase d u) := by
  constructor
  rw [base_mass hu hud]
  exact ENNReal.ofReal_lt_top

lemma angle_mass {d u : ℝ} (hu : 0<u) (hud : u<d) :
    MeixnerLaw.angleLaw d u univ=ENNReal.ofReal
      (∫ t in (0:ℝ)..Real.pi,MeixnerMeasure.angleWeight d u t) := by
  unfold MeixnerLaw.angleLaw
  rw [Measure.map_apply (angleX_cont u).measurable MeasurableSet.univ]
  simpa using base_mass hu hud

lemma angle_finite {d u : ℝ} (hu : 0<u) (hud : u<d) :
    IsFiniteMeasure (MeixnerLaw.angleLaw d u) := by
  constructor
  rw [angle_mass hu hud]
  exact ENNReal.ofReal_lt_top

lemma angle_real_mass {d u : ℝ} (hu : 0<u) (hud : u<d) :
    (MeixnerLaw.angleLaw d u).real univ=
      ∫ t in (0:ℝ)..Real.pi,MeixnerMeasure.angleWeight d u t := by
  rw [Measure.real,angle_mass hu hud,ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg Real.pi_pos.le (fun t ht => weight_nonneg hu hud t)

lemma integral_angle {d u : ℝ} (hu : 0<u) (hud : u<d)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : ℝ,f x ∂MeixnerLaw.angleLaw d u)=
      ∫ t in (0:ℝ)..Real.pi,MeixnerMeasure.angleWeight d u t*f (MeixnerMeasure.angleX u t) := by
  unfold MeixnerLaw.angleLaw
  rw [integral_map (angleX_cont u).aemeasurable hf.aestronglyMeasurable]
  unfold MeixnerLaw.angleBase
  rw [integral_withDensity_eq_integral_toReal_smul
    (weight_cont hu hud).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (weight_nonneg hu hud _),smul_eq_mul]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]

lemma integrable_angle {d u : ℝ} (hu : 0<u) (hud : u<d)
    (f : ℝ → ℝ) (hf : Continuous f) : Integrable f (MeixnerLaw.angleLaw d u) := by
  unfold MeixnerLaw.angleLaw
  apply (integrable_map_measure hf.aestronglyMeasurable (angleX_cont u).aemeasurable).mpr
  unfold MeixnerLaw.angleBase
  rw [integrable_withDensity_iff_integrable_smul'
    (weight_cont hu hud).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (weight_nonneg hu hud _),smul_eq_mul,Function.comp_apply]
  exact ((weight_cont hu hud).mul (hf.comp (angleX_cont u))).intervalIntegrable _ _ |>.1

lemma integral_law {d u β : ℝ} (hu : 0<u) (hud : u<d) (hβ : 0≤β)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : ℝ,f x ∂MeixnerLaw.law d u β)=
      (∫ t in (0:ℝ)..Real.pi,MeixnerMeasure.angleWeight d u t*f (MeixnerMeasure.angleX u t))+
      β/2*(f (MeixnerLaw.atomPoint d u)+f (-MeixnerLaw.atomPoint d u)) := by
  unfold MeixnerLaw.law
  have hi1 := integrable_angle hu hud f hf
  have hd1 : Integrable f (Measure.dirac (MeixnerLaw.atomPoint d u)) := integrable_dirac (by finiteness)
  have hd2 : Integrable f (Measure.dirac (-MeixnerLaw.atomPoint d u)) := integrable_dirac (by finiteness)
  have hi2 : Integrable f (ENNReal.ofReal (β/2) •
      (Measure.dirac (MeixnerLaw.atomPoint d u)+Measure.dirac (-MeixnerLaw.atomPoint d u))) :=
    (hd1.add_measure hd2).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hi1 hi2,integral_angle hu hud f hf,
    MeasureTheory.integral_smul_measure,integral_add_measure hd1 hd2]
  simp [ENNReal.toReal_ofReal (by positivity : 0≤β/2)]




lemma atom_nonneg {d u : ℝ} (hu : 0<u) (hud : u<d) :
    0≤MeixnerSign.atomMass d u := by
  unfold MeixnerSign.atomMass
  split_ifs with h
  · exact div_nonneg (by linarith) (by linarith)
  · rfl

lemma integral_weight {d u : ℝ} (hu : 0<u) (hud : u<d) (hne : d≠2*u) :
    (∫ t in (0:ℝ)..Real.pi,MeixnerMeasure.angleWeight d u t)=
      (d-|d-2*u|)/(2*(d-u)) := by
  simpa only [MeixnerMeasure.angleWeight,hne,if_false,rawWeight] using integral_rawWeight hu hud hne

lemma weight_plus_atoms {d u : ℝ} (hu : 0<u) (hud : u<d) :
    (∫ t in (0:ℝ)..Real.pi,MeixnerMeasure.angleWeight d u t)+2*MeixnerSign.atomMass d u=1 := by
  have hdu : d-u≠0 := (sub_pos.mpr hud).ne'
  by_cases h : d=2*u
  · simp [MeixnerMeasure.angleWeight,h,MeixnerSign.atomMass,not_lt.mpr (le_refl (2*u))]
    <;> field_simp [Real.pi_ne_zero]
  · rw [integral_weight hu hud h]
    by_cases h' : 2*u<d
    · rw [abs_of_nonneg (by linarith : 0≤d-2*u)]
      simp only [MeixnerSign.atomMass,h',if_true]
      field_simp [hdu]
      <;> ring
    · have hd : d<2*u := lt_of_le_of_ne (le_of_not_gt h') h
      rw [abs_of_nonpos (by linarith : d-2*u≤0)]
      simp only [MeixnerSign.atomMass,h',if_false,mul_zero,add_zero]
      field_simp [hdu]
      <;> ring

lemma canonical_mass {d u : ℝ} (hu : 0<u) (hud : u<d) :
    (canonical d u).real univ=1 := by
  letI := angle_finite hu hud
  change (MeixnerLaw.angleLaw d u+ENNReal.ofReal ((2*MeixnerSign.atomMass d u)/2) •
    (Measure.dirac (MeixnerLaw.atomPoint d u)+Measure.dirac (-MeixnerLaw.atomPoint d u))).real univ=1
  have hatom : (ENNReal.ofReal ((2*MeixnerSign.atomMass d u)/2) •
      (Measure.dirac (MeixnerLaw.atomPoint d u)+Measure.dirac (-MeixnerLaw.atomPoint d u))) univ ≠ ⊤ := by
    rw [Measure.smul_apply]
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    simp
  rw [measureReal_add_apply (by finiteness) hatom,angle_real_mass hu hud]
  have hβ : 0≤(2*MeixnerSign.atomMass d u)/2 := by nlinarith [atom_nonneg hu hud]
  simp only [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hβ]
  have hh : (Measure.dirac (MeixnerLaw.atomPoint d u)+
      Measure.dirac (-MeixnerLaw.atomPoint d u)).real univ=(2:ℝ) := by
    norm_num [Measure.real]
  rw[hh]
  nlinarith [weight_plus_atoms hu hud]



lemma central_succ (s : ℕ) : ((s+1).centralBinom:ℝ)=
    2*(2*(s:ℝ)+1)*(s.centralBinom:ℝ)/((s:ℝ)+1) := by
  apply (eq_div_iff (by positivity : (s:ℝ)+1≠0)).mpr
  have h : ((s:ℝ)+1)*((s+1).centralBinom:ℝ)=
      2*(2*(s:ℝ)+1)*(s.centralBinom:ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ s
  nlinarith

lemma cos_even (s : ℕ) : (∫ t in (0:ℝ)..Real.pi,Real.cos t^(2*s))=
    Real.pi*(s.centralBinom:ℝ)/(4:ℝ)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2*(s+1)=2*s+2 by omega,integral_cos_pow]
    simp only [Real.sin_pi,Real.sin_zero,mul_zero,sub_self,zero_div,zero_add]
    rw [ih,central_succ,pow_succ]
    push_cast
    field_simp
    <;> ring

lemma sin_sq_cos_even (s : ℕ) :
    (∫ t in (0:ℝ)..Real.pi,Real.cos t^(2*s)*Real.sin t^2)=
      Real.pi*(catalan s:ℝ)/(2*(4:ℝ)^s) := by
  have he : (fun t : ℝ => Real.cos t^(2*s)*Real.sin t^2)=
      (fun t => Real.cos t^(2*s)-Real.cos t^(2*(s+1))) := by
    funext t
    rw [show 2*(s+1)=2*s+2 by omega,pow_add]
    have hs : Real.sin t^2=1-Real.cos t^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
    rw[hs];ring
  rw [he,intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun t : ℝ => Real.cos t^(2*s))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => Real.cos t^(2*(s+1)))).intervalIntegrable _ _),
    cos_even,cos_even,central_succ,pow_succ]
  have hc : (s.centralBinom:ℝ)=((s:ℝ)+1)*(catalan s:ℝ) := by
    exact_mod_cast (succ_mul_catalan_eq_centralBinom s).symm
  rw[hc]
  field_simp
  <;> ring

lemma scaled_semicircle {u : ℝ} (hu : 0<u) (s : ℕ) :
    (∫ t in (0:ℝ)..Real.pi,(2*Real.sqrt u*Real.cos t)^(2*s)*Real.sin t^2)=
      Real.pi/2*u^s*(catalan s:ℝ) := by
  have hB : (2*Real.sqrt u)^2=4*u := by nlinarith [Real.sq_sqrt hu.le]
  have he : (fun t : ℝ => (2*Real.sqrt u*Real.cos t)^(2*s)*Real.sin t^2)=
      (fun t => (4*u)^s*(Real.cos t^(2*s)*Real.sin t^2)) := by
    funext t
    rw [mul_pow,show (2*Real.sqrt u)^(2*s)=(4*u)^s by rw[pow_mul,hB]]
    ring
  rw [he,intervalIntegral.integral_const_mul,sin_sq_cos_even,mul_pow]
  field_simp
  <;> ring


lemma integrable_canonical {d u : ℝ} (hu : 0<u) (hud : u<d)
    (f : ℝ → ℝ) (hf : Continuous f) : Integrable f (canonical d u) := by
  have hd1 : Integrable f (Measure.dirac (MeixnerLaw.atomPoint d u)) := integrable_dirac (by finiteness)
  have hd2 : Integrable f (Measure.dirac (-MeixnerLaw.atomPoint d u)) := integrable_dirac (by finiteness)
  exact (integrable_angle hu hud f hf).add_measure
    ((hd1.add_measure hd2).smul_measure ENNReal.ofReal_ne_top)

lemma integral_canonical {d u : ℝ} (hu : 0<u) (hud : u<d)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : ℝ,f x ∂canonical d u)=
      (∫ t in (0:ℝ)..Real.pi,MeixnerMeasure.angleWeight d u t*f (MeixnerMeasure.angleX u t))+
      MeixnerSign.atomMass d u*(f (MeixnerLaw.atomPoint d u)+f (-MeixnerLaw.atomPoint d u)) := by
  have h := integral_law hu hud (by nlinarith [atom_nonneg hu hud] : 0≤2*MeixnerSign.atomMass d u) f hf
  change (∫ x : ℝ,f x ∂canonical d u)=_ at h
  convert h using 1 <;> ring

lemma weight_den_identity {d u : ℝ} (hu : 0<u) (hud : u<d) (t : ℝ) :
    MeixnerMeasure.angleWeight d u t*(d^2-(d-u)*(MeixnerMeasure.angleX u t)^2)=
      (2*d*u/Real.pi)*Real.sin t^2 := by
  have hw : (MeixnerMeasure.angleX u t)^2=4*u*Real.cos t^2 := by
    dsimp[MeixnerMeasure.angleX]
    rw[mul_pow]
    have hs : (2*Real.sqrt u)^2=4*u := by nlinarith [Real.sq_sqrt hu.le]
    rw[hs]
  rw[hw]
  by_cases h : d=2*u
  · simp only [MeixnerMeasure.angleWeight,h,if_true]
    have hs : Real.cos t^2=1-Real.sin t^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
    rw[hs]
    field_simp [Real.pi_ne_zero]
    <;> ring
  · simp only [MeixnerMeasure.angleWeight,h,if_false]
    rw [show d^2-(d-u)*(4*u*Real.cos t^2)=d^2-4*u*(d-u)*Real.cos t^2 by ring]
    exact div_mul_cancel₀ _ (weight_denom_pos hu hud h t).ne' 

lemma atom_den_identity {d u : ℝ} (hu : 0<u) (hud : u<d) :
    d^2-(d-u)*(MeixnerLaw.atomPoint d u)^2=0 := by
  unfold MeixnerLaw.atomPoint
  rw[div_pow,Real.sq_sqrt (sub_pos.mpr hud).le]
  field_simp [(sub_pos.mpr hud).ne']
  <;> ring

lemma canonical_moment_rec {d u : ℝ} (hu : 0<u) (hud : u<d) (s : ℕ) :
    d^2*(∫ x : ℝ,x^(2*s) ∂canonical d u)-
      (d-u)*(∫ x : ℝ,x^(2*(s+1)) ∂canonical d u)=d*u^(s+1)*(catalan s:ℝ) := by
  let f : ℝ → ℝ := fun x => d^2*x^(2*s)-(d-u)*x^(2*(s+1))
  have hf : Continuous f := by dsimp[f];fun_prop
  have ha : f (MeixnerLaw.atomPoint d u)=0 := by
    dsimp[f]
    rw [show 2*(s+1)=2*s+2 by omega,pow_add]
    calc
      _ = (MeixnerLaw.atomPoint d u)^(2*s)*(d^2-(d-u)*(MeixnerLaw.atomPoint d u)^2) := by ring
      _ = 0 := by rw[atom_den_identity hu hud,mul_zero]
  have hna : f (-MeixnerLaw.atomPoint d u)=0 := by
    simpa [f,pow_mul] using ha
  have h := integral_canonical hu hud f hf
  rw[ha,hna,add_zero,mul_zero,add_zero] at h
  have hp : (fun t : ℝ => MeixnerMeasure.angleWeight d u t*f (MeixnerMeasure.angleX u t))=
      (fun t => (2*d*u/Real.pi)*((MeixnerMeasure.angleX u t)^(2*s)*Real.sin t^2)) := by
    funext t
    have hw := weight_den_identity hu hud t
    dsimp[f]
    rw [show 2*(s+1)=2*s+2 by omega,pow_add]
    calc
      _ = (MeixnerMeasure.angleX u t)^(2*s)*
          (MeixnerMeasure.angleWeight d u t*(d^2-(d-u)*(MeixnerMeasure.angleX u t)^2)) := by ring
      _ = _ := by rw[hw];ring
  rw[hp,intervalIntegral.integral_const_mul] at h
  change (∫ x : ℝ,f x ∂canonical d u)=
    (2*d*u/Real.pi)*(∫ t in (0:ℝ)..Real.pi,(2*Real.sqrt u*Real.cos t)^(2*s)*Real.sin t^2) at h
  rw[scaled_semicircle hu s] at h
  have hi1 := (integrable_canonical hu hud (fun x => x^(2*s)) (by fun_prop)).const_mul (d^2)
  have hi2 := (integrable_canonical hu hud (fun x => x^(2*(s+1))) (by fun_prop)).const_mul (d-u)
  dsimp[f] at h
  rw [MeasureTheory.integral_sub (f:=fun x : ℝ => d^2*x^(2*s))
      (g:=fun x : ℝ => (d-u)*x^(2*(s+1))) hi1 hi2,
    MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul] at h
  convert h using 1 <;> rw[pow_succ] <;> field_simp [Real.pi_ne_zero] <;> ring

lemma canonical_moment_zero {d u : ℝ} (hu : 0<u) (hud : u<d) :
    (∫ x : ℝ,x^(2*0) ∂canonical d u)=1 := by
  simp [MeasureTheory.integral_const,canonical_mass hu hud]

lemma weight_reflect (d u t : ℝ) :
    MeixnerMeasure.angleWeight d u (Real.pi-t)=MeixnerMeasure.angleWeight d u t := by
  simp [MeixnerMeasure.angleWeight,Real.sin_pi_sub,Real.cos_pi_sub]
lemma angle_reflect (u t : ℝ) :
    MeixnerMeasure.angleX u (Real.pi-t)=-(MeixnerMeasure.angleX u t) := by
  simp [MeixnerMeasure.angleX,Real.cos_pi_sub]

lemma canonical_moment_odd {d u : ℝ} (hu : 0<u) (hud : u<d) (s : ℕ) :
    (∫ x : ℝ,x^(2*s+1) ∂canonical d u)=0 := by
  rw[integral_canonical hu hud (fun x => x^(2*s+1)) (by fun_prop)]
  have ha : (MeixnerLaw.atomPoint d u)^(2*s+1)+(-MeixnerLaw.atomPoint d u)^(2*s+1)=0 := by
    simp [pow_add,pow_mul]
  rw[ha,mul_zero,add_zero]
  let F : ℝ → ℝ := fun t => MeixnerMeasure.angleWeight d u t*(MeixnerMeasure.angleX u t)^(2*s+1)
  have he : (fun t : ℝ => F (Real.pi-t))=(fun t => -F t) := by
    funext t
    dsimp[F]
    rw[weight_reflect,angle_reflect]
    simp [pow_add,pow_mul]
  have h := intervalIntegral.integral_comp_sub_left F Real.pi (a:=0) (b:=Real.pi)
  simp only [sub_self,sub_zero] at h
  rw[he,intervalIntegral.integral_neg] at h
  change (∫ t in (0:ℝ)..Real.pi,F t)=0
  linarith



open Filter Real
open scoped Topology Polynomial


def ballot (s k : ℕ) : ℝ := ((2*s-k).choose s : ℝ)*(k/((2*s-k:ℕ):ℝ))

lemma ballot_zero (s : ℕ) : ballot s 0=0 := by simp[ballot]
lemma ballot_top {s : ℕ} (hs : 0<s) : ballot s s=1 := by
  have he : 2*s-s=s := by omega
  simp [ballot,he,hs.ne']
lemma ballot_above {s k : ℕ} (hs : 0<s) (hk : s<k) : ballot s k=0 := by
  have he : 2*s-k<s := by omega
  simp [ballot,Nat.choose_eq_zero_of_lt he]

lemma ballot_diff {s k : ℕ} (hs : 0<s) (hN : 0<2*s-k) :
    ballot s k=((2*s-k-1).choose (s-1):ℝ)-((2*s-k-1).choose s:ℝ) := by
  let N := 2*s-k
  have hn : 0<N := hN
  have hk : k≤2*s := by omega
  have hNs : (N:ℝ)=2*(s:ℝ)-k := by dsimp[N];rw[Nat.cast_sub hk];push_cast;ring
  change (N.choose s:ℝ)*((k:ℝ)/N)=((N-1).choose (s-1):ℝ)-((N-1).choose s:ℝ)
  by_cases hsN : s≤N
  · have h1 : (N:ℝ)*((N-1).choose (s-1):ℝ)=(N.choose s:ℝ)*s := by
      have h := Nat.add_one_mul_choose_eq (N-1) (s-1)
      rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hs] at h
      exact_mod_cast h
    have h2 : ((N-1).choose s:ℝ)*N=(N.choose s:ℝ)*((N:ℝ)-s) := by
      have h := Nat.choose_mul_succ_eq (N-1) s
      rw [Nat.sub_add_cancel hn] at h
      exact_mod_cast h
    rw [←mul_div_assoc]
    apply (div_eq_iff (by exact_mod_cast hn.ne' : (N:ℝ)≠0)).mpr
    nlinarith
  · have hlt : N<s := lt_of_not_ge hsN
    have hlt1 : N-1<s-1 := by omega
    have hlt2 : N-1<s := by omega
    simp [Nat.choose_eq_zero_of_lt hlt,Nat.choose_eq_zero_of_lt hlt1,Nat.choose_eq_zero_of_lt hlt2]

lemma ballot_rec {s k : ℕ} (hs : 0<s) (hk : 1≤k) (hks : k ≤ s + 1) :
    ballot (s+1) k = ballot (s+1) (k+1) + ballot s (k-1) := by
  rw [ballot_diff (by omega) (by omega),ballot_diff (by omega) (by omega),
    ballot_diff hs (by omega)]
  let N := 2*s+1-k
  have hN : 0<N := by dsimp[N];omega
  have he1 : 2*(s+1)-k-1=N := by dsimp[N];omega
  have he2 : 2*(s+1)-(k+1)-1=N-1 := by dsimp[N];omega
  have he3 : 2*s-(k-1)-1=N-1 := by dsimp[N];omega
  rw [he1,he2,he3]
  have hleft : N.choose s=(N-1).choose (s-1)+(N-1).choose s := by
    have h := Nat.choose_succ_succ (N-1) (s-1)
    simpa [Nat.sub_add_cancel hN,Nat.sub_add_cancel hs] using h
  have hright : N.choose (s+1)=(N-1).choose s+(N-1).choose (s+1) := by
    simpa [Nat.sub_add_cancel hN] using Nat.choose_succ_succ (N-1) s
  simp only [Nat.add_sub_cancel] at *
  rw [hleft,hright]
  push_cast
  ring

lemma ballot_one (s : ℕ) : ballot (s+1) 1=(catalan s:ℝ) := by
  have he : 2*(s+1)-1=2*s+1 := by omega
  unfold ballot
  rw [he]
  norm_num only [Nat.cast_one,one_div]
  have h1 : (2*(s:ℝ)+1)*(s.centralBinom:ℝ)=
      ((2*s+1).choose (s+1):ℝ)*((s:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (2*s) s
  have h2 : ((s:ℝ)+1)*(catalan s:ℝ)=(s.centralBinom:ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom s
  have hN : ((2*s+1:ℕ):ℝ)≠0 := by positivity
  change ((2*s+1).choose (s+1):ℝ)/((2*s+1:ℕ):ℝ)=(catalan s:ℝ)
  apply (div_eq_iff hN).mpr
  apply mul_left_cancel₀ (by positivity : ((s:ℝ)+1)≠0)
  calc
    ((s:ℝ)+1)*((2*s+1).choose (s+1):ℝ) = (2*(s:ℝ)+1)*(s.centralBinom:ℝ) := by nlinarith [h1]
    _ = ((s:ℝ)+1)*((catalan s:ℝ)*((2*s+1:ℕ):ℝ)) := by
      rw [←h2]
      push_cast
      ring



def rowPoly (d u : ℝ) (s : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (s+1),ballot s k*d^k*u^(s-k)

def momentPoly (d u : ℝ) (s : ℕ) : ℝ := if s=0 then 1 else rowPoly d u s

lemma rowPoly_shift (d u : ℝ) (s : ℕ) :
    rowPoly d u (s+1)=∑ j ∈ Finset.range (s+1),ballot (s+1) (j+1)*d^(j+1)*u^(s-j) := by
  unfold rowPoly
  rw [Finset.sum_range_succ']
  simp only [ballot_zero,zero_mul,zero_add,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show s+1-(j+1)=s-j by omega]

lemma rowPoly_rec (d u : ℝ) {s : ℕ} (hs : 0<s) :
    (d-u)*rowPoly d u (s+1)=d^2*rowPoly d u s-d*u^(s+1)*(catalan s:ℝ) := by
  let A : ℝ := ∑ j ∈ Finset.range (s+1),ballot (s+1) (j+1)*d^(j+2)*u^(s-j)
  let B : ℝ := ∑ j ∈ Finset.range (s+1),ballot (s+1) (j+2)*d^(j+2)*u^(s-j)
  have hd : d*rowPoly d u (s+1)=A := by
    rw [rowPoly_shift,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [pow_succ]
    ring
  have hu : u*rowPoly d u (s+1)=ballot (s+1) 1*d*u^(s+1)+B := by
    rw [rowPoly_shift,Finset.mul_sum,Finset.sum_range_succ']
    simp only [Nat.zero_add,pow_zero,mul_one,Nat.sub_zero,pow_one]
    have hB : B=∑ j ∈ Finset.range s,ballot (s+1) (j+2)*d^(j+2)*u^(s-j) := by
      dsimp[B]
      rw[Finset.sum_range_succ]
      simp [ballot_above (by omega : 0 < s + 1) (by omega : s + 1 < s + 2)]
    rw[hB]
    have h0 : u*(ballot (s+1) 1*d*u^s)=ballot (s+1) 1*d*u^(s+1) := by rw[pow_succ];ring
    rw[h0,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j<s := Finset.mem_range.mp hj
    have he : s-(j+1)+1=s-j := by omega
    rw [show (j+1)+1=j+2 by omega,←he,pow_succ u]
    ring
  have hab : A-B=d^2*rowPoly d u s := by
    dsimp[A,B,rowPoly]
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hb : ballot (s+1) (j+1)-ballot (s+1) (j+2)=ballot s j := by
      have h := ballot_rec hs (k:=j+1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h
      rw[show j+1+1=j+2 by omega] at h
      linarith
    calc
      _ = (ballot (s+1) (j+1)-ballot (s+1) (j+2))*d^(j+2)*u^(s-j) := by ring
      _ = _ := by rw[hb,pow_add];ring
  rw[sub_mul,hd,hu,ballot_one]
  linarith

lemma momentPoly_zero (d u : ℝ) : momentPoly d u 0=1 := by simp[momentPoly]
lemma momentPoly_one (d u : ℝ) : momentPoly d u 1=d := by
  norm_num [momentPoly,rowPoly,Finset.sum_range_succ,ballot]
lemma momentPoly_rec (d u : ℝ) (s : ℕ) :
    d^2*momentPoly d u s-(d-u)*momentPoly d u (s+1)=d*u^(s+1)*(catalan s:ℝ) := by
  cases s with
  | zero => simp[momentPoly_zero,momentPoly_one];ring
  | succ s =>
    have h := rowPoly_rec d u (s:=s+1) (by omega)
    simp only [momentPoly,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,if_false]
    linarith



lemma canonical_moment_even {d u : ℝ} (hu : 0 < u) (hud : u < d) (s : ℕ) :
    (∫ x : ℝ,x^(2*s) ∂canonical d u)=momentPoly d u s := by
  induction s with
  | zero => rw [canonical_moment_zero hu hud,momentPoly_zero]
  | succ s ih =>
    have h1 := canonical_moment_rec hu hud s
    have h2 := momentPoly_rec d u s
    rw [ih] at h1
    have hn : d-u ≠ 0 := (sub_pos.mpr hud).ne'
    apply mul_left_cancel₀ hn
    linarith

lemma rowPoly_pos (d u : ℝ) {s : ℕ} (hs : 0 < s) :
    rowPoly d u s=∑ j ∈ Finset.range s,ballot s (j+1)*d^(j+1)*u^(s-(j+1)) := by
  unfold rowPoly
  rw [Finset.sum_range_succ']
  simp only [ballot_zero,zero_mul,zero_add,add_zero]

lemma inverse_even_pos (d c s : ℕ) (hc : 3 ≤ c) (hcd : c < d) (hs : 0 < s) :
    inverseMoment d c (2*s)=CatalanInverse.originalEven d c s := by
  have hcR : (3:ℝ) ≤ c := by exact_mod_cast hc
  have hcdR : (c:ℝ) < d := by exact_mod_cast hcd
  have ha : 0 < (d:ℝ)-1 := by linarith
  have hb : 0 < (c:ℝ)-1 := by linarith
  have hab : (d:ℝ)-1-((c:ℝ)-1) ≠ 0 := by linarith
  dsimp only [inverseMoment]
  rw [canonical_moment_even (d:=(d:ℝ)) ha (by linarith),canonical_moment_even (d:=(d:ℝ)) hb (by linarith)]
  simp only [momentPoly,hs.ne',if_false,rowPoly_pos _ _ hs,
    zero_pow (by omega : 2*s ≠ 0),sub_zero]
  unfold CatalanInverse.originalEven
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div,
    Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < s := Finset.mem_range.mp hj
  have he : s-(j+1)+1=s-j := by omega
  change (((d:ℝ)-1)*(ballot s (j+1)*(d:ℝ)^(j+1)*((d:ℝ)-1)^(s-(j+1)))-
    ((c:ℝ)-1)*(ballot s (j+1)*(d:ℝ)^(j+1)*((c:ℝ)-1)^(s-(j+1))))/
    ((d:ℝ)-1-((c:ℝ)-1))=_
  rw [show (d:ℝ)-1-((c:ℝ)-1)=(d:ℝ)-c by ring]
  rw [div_pow]
  have hpa : ((d:ℝ)-1)^(s-j) ≠ 0 := pow_ne_zero _ ha.ne'
  have hea : ((d:ℝ)-1)*((d:ℝ)-1)^(s-(j+1))=((d:ℝ)-1)^(s-j) := by
    rw [←he,pow_succ];ring
  have heb : ((c:ℝ)-1)*((c:ℝ)-1)^(s-(j+1))=((c:ℝ)-1)^(s-j) := by
    rw [←he,pow_succ];ring
  have hdc : (d:ℝ)-(c:ℝ) ≠ 0 := by linarith
  change _ = ballot s (j+1)*(d:ℝ)^(j+1)*
    (((d:ℝ)-1)^(s-j)/((d:ℝ)-c))*(1-(((c:ℝ)-1)^(s-j)/((d:ℝ)-1)^(s-j)))
  have hl : ((d:ℝ)-1)*(ballot s (j+1)*(d:ℝ)^(j+1)*((d:ℝ)-1)^(s-(j+1)))=
      ballot s (j+1)*(d:ℝ)^(j+1)*((d:ℝ)-1)^(s-j) := by rw [←hea];ring
  have hr : ((c:ℝ)-1)*(ballot s (j+1)*(d:ℝ)^(j+1)*((c:ℝ)-1)^(s-(j+1)))=
      ballot s (j+1)*(d:ℝ)^(j+1)*((c:ℝ)-1)^(s-j) := by rw [←heb];ring
  rw [hl,hr]
  field_simp
  <;> ring

lemma inverse_posted (d c : ℕ) (hc : 3 ≤ c) (hcd : c < d) (n : ℕ) :
    inverseMoment d c n=postedMoment d c n := by
  have hcR : (3:ℝ) ≤ c := by exact_mod_cast hc
  have hcdR : (c:ℝ) < d := by exact_mod_cast hcd
  have ha : 0 < (d:ℝ)-1 := by linarith
  have hb : 0 < (c:ℝ)-1 := by linarith
  unfold postedMoment
  split_ifs with hn
  · have he : n=2*(n/2) := by omega
    by_cases hz : n/2=0
    · have hn0 : n=0 := by omega
      subst n
      simp only [Nat.zero_div, CatalanInverse.originalEven,Finset.range_zero,Finset.sum_empty]
      dsimp only [inverseMoment]
      have h0a := canonical_moment_zero ha (by linarith)
      have h0b := canonical_moment_zero (d:=(d:ℝ)) hb (by linarith)
      norm_num only [Nat.mul_zero] at h0a h0b
      rw [h0a,h0b,pow_zero]
      have hdc : (d:ℝ)-(c:ℝ) ≠ 0 := by linarith
      field_simp [hdc]
      <;> ring
    · calc
        inverseMoment d c n = inverseMoment d c (2*(n/2)) := congrArg (inverseMoment d c) he
        _ = _ := inverse_even_pos d c (n/2) hc hcd (Nat.pos_of_ne_zero hz)
  · have he : n=2*(n/2)+1 := by omega
    dsimp only [inverseMoment]
    rw [he,canonical_moment_odd (d:=(d:ℝ)) ha (by linarith),canonical_moment_odd (d:=(d:ℝ)) hb (by linarith)]
    simp



def theta (u x : ℝ) : ℝ := Real.arccos (x/(2*Real.sqrt u))

lemma width_pos {u : ℝ} (hu : 0<u) : 0<2*Real.sqrt u := by positivity
lemma width_sq {u : ℝ} (hu : 0<u) : (2*Real.sqrt u)^2=4*u := by
  nlinarith [Real.sq_sqrt hu.le]
lemma ratio_bounds {u x : ℝ} (hu : 0<u) (hx : x∈Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u)) :
    -1<x/(2*Real.sqrt u) ∧ x/(2*Real.sqrt u)<1 := by
  constructor
  · apply (lt_div_iff₀ (width_pos hu)).mpr
    simpa using hx.1
  · exact (div_lt_one (width_pos hu)).mpr hx.2
lemma theta_bounds {u x : ℝ} (hu : 0<u) (hx : x∈Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u)) :
    theta u x∈Ioo (0:ℝ) Real.pi :=
  ⟨Real.arccos_pos.mpr (ratio_bounds hu hx).2,Real.arccos_lt_pi.mpr (ratio_bounds hu hx).1⟩
lemma angle_theta {u x : ℝ} (hu : 0<u) (hx : x∈Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u)) :
    MeixnerMeasure.angleX u (theta u x)=x := by
  dsimp[MeixnerMeasure.angleX,theta]
  rw[Real.cos_arccos (ratio_bounds hu hx).1.le (ratio_bounds hu hx).2.le]
  field_simp [(width_pos hu).ne']
lemma theta_antitone {u l r : ℝ} (hu : 0<u) (hlr : l≤r) : theta u r≤theta u l :=
  Real.antitone_arccos ((div_le_div_iff_of_pos_right (width_pos hu)).mpr hlr)

lemma angle_mem {u t : ℝ} (hu : 0<u) (ht : t∈Ioo (0:ℝ) Real.pi) :
    MeixnerMeasure.angleX u t∈Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u) := by
  have hc1 : Real.cos t<1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ)≤0) ht.2.le ht.1
  have hc2 : -1<Real.cos t := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi ht.1.le (le_refl Real.pi) ht.2
  dsimp[MeixnerMeasure.angleX]
  constructor <;> nlinarith [mul_pos (width_pos hu) (sub_pos.mpr hc1),mul_pos (width_pos hu) (by linarith : 0<Real.cos t+1)]

lemma density_denom_pos {d u x : ℝ} (hu : 0<u) (hud : u<d)
    (hx : x∈Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u)) :
    0<d^2-(d-u)*x^2 := by
  have hs : x^2<4*u := by
    nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0<2*Real.sqrt u+x),width_sq hu]
  nlinarith [mul_lt_mul_of_pos_left hs (sub_pos.mpr hud),sq_nonneg (d-2*u)]

lemma density_cont {d u : ℝ} (hu : 0<u) (hud : u<d) :
    ContinuousOn (MeixnerChange.density d u) (Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u)) := by
  unfold MeixnerChange.density
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  exact (density_denom_pos hu hud hx).ne'

lemma density_jac {d u t : ℝ} (hu : 0<u) (hud : u<d) (ht : t∈Ioo (0:ℝ) Real.pi) :
    MeixnerChange.density d u (MeixnerMeasure.angleX u t)*(2*Real.sqrt u*Real.sin t)=
      MeixnerMeasure.angleWeight d u t := by
  have hs : 0<Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hden := density_denom_pos hu hud (angle_mem hu ht)
  have he : (2*Real.sqrt u*Real.sin t)^2=4*u-(MeixnerMeasure.angleX u t)^2 := by
    dsimp[MeixnerMeasure.angleX]
    have hh := congrArg (fun z : ℝ => 4*u*z) (Real.sin_sq_add_cos_sq t)
    nlinarith [width_sq hu]
  have hsqrt : Real.sqrt (4*u-(MeixnerMeasure.angleX u t)^2)=2*Real.sqrt u*Real.sin t := by
    rw [←he,Real.sqrt_sq (mul_nonneg (width_pos hu).le hs.le)]
  have hraw : MeixnerChange.density d u (MeixnerMeasure.angleX u t)*(2*Real.sqrt u*Real.sin t)=
      (2*d*u/Real.pi)*Real.sin t^2/(d^2-4*u*(d-u)*Real.cos t^2) := by
    unfold MeixnerChange.density
    rw [hsqrt]
    dsimp[MeixnerMeasure.angleX] at hden ⊢
    have h4 : (2*Real.sqrt u*Real.cos t)^2=4*u*Real.cos t^2 := by
      rw[mul_pow,width_sq hu]
    rw[h4] at hden ⊢
    field_simp [hden.ne',Real.pi_ne_zero]
    simp only [Real.sq_sqrt hu.le]
  rw[hraw]
  by_cases h : d=2*u
  · simp only [MeixnerMeasure.angleWeight,h,if_true]
    subst d
    have hcos : Real.cos t^2=1-Real.sin t^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
    rw[hcos]
    have he : (2*u)^2-4*u*(2*u-u)*(1-Real.sin t^2)=4*u^2*Real.sin t^2 := by ring
    rw[he]
    field_simp [Real.pi_ne_zero,hu.ne',hs.ne']
    <;> ring
  · simp [MeixnerMeasure.angleWeight,h]

lemma preimage_angle_interval {u l r : ℝ} (hu : 0<u)
    (hl : l∈Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u))
    (hr : r∈Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u)) (hlr : l≤r) :
    (MeixnerMeasure.angleX u ⁻¹' Icc l r) ∩ Ioc (0:ℝ) Real.pi=Icc (theta u r) (theta u l) := by
  have htl := theta_bounds hu hl
  have htr := theta_bounds hu hr
  have hb := width_pos hu
  have hcl : Real.cos (theta u l)=l/(2*Real.sqrt u) :=
    Real.cos_arccos (ratio_bounds hu hl).1.le (ratio_bounds hu hl).2.le
  have hcr : Real.cos (theta u r)=r/(2*Real.sqrt u) :=
    Real.cos_arccos (ratio_bounds hu hr).1.le (ratio_bounds hu hr).2.le
  ext t
  constructor
  · intro h
    obtain ⟨⟨hlx,hxr⟩,ht⟩ := h
    have ht' : t∈Icc (0:ℝ) Real.pi := ⟨ht.1.le,ht.2⟩
    constructor
    · apply (Real.strictAntiOn_cos.le_iff_ge ht' ⟨htr.1.le,htr.2.le⟩).mp
      rw[hcr]
      exact (le_div_iff₀ hb).mpr (by simpa [MeixnerMeasure.angleX,mul_comm] using hxr)
    · apply (Real.strictAntiOn_cos.le_iff_ge ⟨htl.1.le,htl.2.le⟩ ht').mp
      rw[hcl]
      exact (div_le_iff₀ hb).mpr (by simpa [MeixnerMeasure.angleX,mul_comm] using hlx)
  · intro ht
    have hti : t∈Icc (0:ℝ) Real.pi := ⟨htr.1.le.trans ht.1,ht.2.trans htl.2.le⟩
    have hlc := (Real.strictAntiOn_cos.le_iff_ge ⟨htl.1.le,htl.2.le⟩ hti).mpr ht.2
    have hrc := (Real.strictAntiOn_cos.le_iff_ge hti ⟨htr.1.le,htr.2.le⟩).mpr ht.1
    rw[hcl] at hlc
    rw[hcr] at hrc
    refine ⟨⟨?_,?_⟩,⟨htr.1.trans_le ht.1,ht.2.trans htl.2.le⟩⟩
    · simpa [MeixnerMeasure.angleX,mul_comm] using (div_le_iff₀ hb).mp hlc
    · simpa [MeixnerMeasure.angleX,mul_comm] using (le_div_iff₀ hb).mp hrc



lemma angle_interval {d u l r : ℝ} (hu : 0<u) (hud : u<d)
    (hl : l∈Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u))
    (hr : r∈Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u)) (hlr : l≤r) :
    (MeixnerLaw.angleLaw d u).real (Icc l r)=
      ∫ t in theta u r..theta u l,MeixnerMeasure.angleWeight d u t := by
  unfold MeixnerLaw.angleLaw
  rw [map_measureReal_apply (angleX_cont u).measurable measurableSet_Icc]
  unfold MeixnerLaw.angleBase
  rw [Measure.real,withDensity_apply _ ((angleX_cont u).measurable measurableSet_Icc),
    Measure.restrict_restrict ((angleX_cont u).measurable measurableSet_Icc),
    preimage_angle_interval hu hl hr hlr]
  have hi : IntegrableOn (MeixnerMeasure.angleWeight d u) (Icc (theta u r) (theta u l)) volume :=
    ContinuousOn.integrableOn_compact isCompact_Icc (weight_cont hu hud).continuousOn
  rw [←ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun t => weight_nonneg hu hud t)),
    ENNReal.toReal_ofReal (integral_nonneg (fun t => weight_nonneg hu hud t)),
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (theta_antitone hu hlr)]

lemma density_substitution {d u l r : ℝ} (hu : 0<u) (hud : u<d)
    (hl : l∈Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u))
    (hr : r∈Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u)) (hlr : l≤r) :
    (∫ t in theta u r..theta u l,MeixnerMeasure.angleWeight d u t)=
      ∫ x in l..r,MeixnerChange.density d u x := by
  have hθ : theta u r≤theta u l := theta_antitone hu hlr
  have htI (t : ℝ) (ht : t∈uIcc (theta u r) (theta u l)) : t∈Ioo (0:ℝ) Real.pi := by
    have htt : t∈Icc (theta u r) (theta u l) := by simpa only [uIcc_of_le hθ] using ht
    exact ⟨(theta_bounds hu hr).1.trans_le htt.1,htt.2.trans_lt (theta_bounds hu hl).2⟩
  have hd (t : ℝ) (ht : t∈uIcc (theta u r) (theta u l)) :
      HasDerivAt (MeixnerMeasure.angleX u) (-(2*Real.sqrt u*Real.sin t)) t := by
    exact ((Real.hasDerivAt_cos t).const_mul (2*Real.sqrt u)).congr_deriv (by ring)
  have hdc : ContinuousOn (fun t => -(2*Real.sqrt u*Real.sin t)) (uIcc (theta u r) (theta u l)) :=
    (by fun_prop : Continuous (fun t : ℝ => -(2*Real.sqrt u*Real.sin t))).continuousOn
  have hρ : ContinuousOn (MeixnerChange.density d u)
      (MeixnerMeasure.angleX u '' uIcc (theta u r) (theta u l)) := by
    apply (density_cont hu hud).mono
    rintro x ⟨t,ht,rfl⟩
    exact angle_mem hu (htI t ht)
  have H := intervalIntegral.integral_comp_mul_deriv' hd hdc hρ
  rw [angle_theta hu hr,angle_theta hu hl,intervalIntegral.integral_symm l r] at H
  have he : (∫ t in theta u r..theta u l,
      (MeixnerChange.density d u ∘ MeixnerMeasure.angleX u) t * -(2*Real.sqrt u*Real.sin t))=
      -(∫ t in theta u r..theta u l,MeixnerMeasure.angleWeight d u t) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have h := density_jac hu hud (htI t ht)
    dsimp[Function.comp_def]
    nlinarith
  rw[he] at H
  linarith

lemma angle_density {d u : ℝ} (hu : 0<u) (hud : u<d) (l r : ℝ)
    (hl : -(2*Real.sqrt u)<l) (hlr : l≤r) (hr : r<2*Real.sqrt u) :
    (MeixnerLaw.angleLaw d u).real (Icc l r)=∫ x in l..r,MeixnerChange.density d u x := by
  have hl' : l∈Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u) := ⟨hl,hlr.trans_lt hr⟩
  have hr' : r∈Ioo (-(2*Real.sqrt u)) (2*Real.sqrt u) := ⟨hl.trans_le hlr,hr⟩
  exact (angle_interval hu hud hl' hr' hlr).trans (density_substitution hu hud hl' hr' hlr)




lemma integrable_on_support (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ}
    (hs : ∀ᵐ x ∂μ,x∈Icc a b) (f : ℝ → ℝ) (hf : Continuous f) : Integrable f μ := by
  have hi : IntegrableOn f (Icc a b) μ :=
    ContinuousOn.integrableOn_compact isCompact_Icc hf.continuousOn
  have he : μ.restrict (Icc a b)=μ := Measure.restrict_eq_self_of_ae_mem hs
  simpa only [IntegrableOn,he] using hi

lemma polynomial_integral_eq (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ} (hμ : ∀ᵐ x ∂μ,x∈Icc a b) (hν : ∀ᵐ x ∂ν,x∈Icc a b)
    (hm : ∀ n : ℕ,(∫ x : ℝ,x^n ∂μ)=(∫ x : ℝ,x^n ∂ν)) (p : ℝ[X]) :
    (∫ x : ℝ,p.eval x ∂μ)=(∫ x : ℝ,p.eval x ∂ν) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (f:=fun x : ℝ => p.eval x) (g:=fun x : ℝ => q.eval x)
      (integrable_on_support μ hμ _ (by fun_prop)) (integrable_on_support μ hμ _ (by fun_prop)),
      integral_add (f:=fun x : ℝ => p.eval x) (g:=fun x : ℝ => q.eval x)
      (integrable_on_support ν hν _ (by fun_prop)) (integrable_on_support ν hν _ (by fun_prop)),hp,hq]
  | monomial n c =>
    simp only [Polynomial.eval_monomial,integral_const_mul,hm n]

lemma compact_moment_ext (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ} (hμ : ∀ᵐ x ∂μ,x∈Icc a b) (hν : ∀ᵐ x ∂ν,x∈Icc a b)
    (hm : ∀ n : ℕ,(∫ x : ℝ,x^n ∂μ)=(∫ x : ℝ,x^n ∂ν)) : μ=ν := by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_abs_sub_eq_zero
  apply le_antisymm ?_ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  simp only [zero_add]
  let D : ℝ := 1+μ.real univ+ν.real univ
  have hD : 0<D := by dsimp[D];positivity
  let δ : ℝ := ε/D
  have hδ : 0<δ := div_pos hε hD
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn a b f f.continuous.continuousOn δ hδ
  have hpμ := integrable_on_support μ hμ (fun x => p.eval x) (by fun_prop)
  have hpν := integrable_on_support ν hν (fun x => p.eval x) (by fun_prop)
  have hI := polynomial_integral_eq μ ν hμ hν hm p
  have hbμ : |(∫ x : ℝ,f x ∂μ)-(∫ x : ℝ,p.eval x ∂μ)|≤δ*μ.real univ := by
    rw [←integral_sub (f.integrable μ) hpμ]
    apply (by exact MeasureTheory.norm_integral_le_of_norm_le_const :
      (∀ᵐ x ∂μ,‖f x-p.eval x‖≤δ) → |∫ x : ℝ,f x-p.eval x ∂μ|≤δ*μ.real univ)
    filter_upwards [hμ] with x hx
    simpa only [Real.norm_eq_abs,abs_sub_comm] using (hp x hx).le
  have hbν : |(∫ x : ℝ,f x ∂ν)-(∫ x : ℝ,p.eval x ∂ν)|≤δ*ν.real univ := by
    rw [←integral_sub (f.integrable ν) hpν]
    apply (by exact MeasureTheory.norm_integral_le_of_norm_le_const :
      (∀ᵐ x ∂ν,‖f x-p.eval x‖≤δ) → |∫ x : ℝ,f x-p.eval x ∂ν|≤δ*ν.real univ)
    filter_upwards [hν] with x hx
    simpa only [Real.norm_eq_abs,abs_sub_comm] using (hp x hx).le
  calc
    _ = |((∫ x : ℝ,f x ∂μ)-(∫ x : ℝ,p.eval x ∂μ))-
        ((∫ x : ℝ,f x ∂ν)-(∫ x : ℝ,p.eval x ∂ν))| := by rw[hI]; congr 1; ring
    _ ≤ |(∫ x : ℝ,f x ∂μ)-(∫ x : ℝ,p.eval x ∂μ)|+
        |(∫ x : ℝ,f x ∂ν)-(∫ x : ℝ,p.eval x ∂ν)| := abs_sub _ _
    _ ≤ δ*μ.real univ+δ*ν.real univ := add_le_add hbμ hbν
    _ ≤ ε := by
      dsimp[δ]
      rw [←mul_add,div_mul_eq_mul_div]
      apply (div_le_iff₀ hD).mpr
      dsimp[D]
      nlinarith



lemma support_of_moment_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hi : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) μ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hm : ∀ n : ℕ, 1 ≤ n → (∫ x : ℝ,x^(2*n) ∂μ) ≤ C*R^(2*n)) :
    ∀ᵐ x ∂μ,x ∈ Icc (-R) R := by
  have htail : ∀ r : ℝ,R < r → μ {x | r ≤ |x|}=0 := by
    intro r hr
    have hr0 : 0 < r := hR.trans hr
    let S : Set ℝ := {x | r ≤ |x|}
    have hb : ∀ n : ℕ,1 ≤ n → μ.real S ≤ C*((R/r)^2)^n := by
      intro n hn
      have hp : ∀ x : ℝ,x^(2*n)=|x|^(2*n) := by
        intro x
        rw [pow_mul,pow_mul,sq_abs]
      have hs : S ⊆ {x : ℝ | r^(2*n) ≤ x^(2*n)} := by
        intro x hx
        change r^(2*n) ≤ x^(2*n)
        rw [hp x]
        exact pow_le_pow_left₀ hr0.le hx _
      have hnonneg : 0 ≤ᵐ[μ] (fun x : ℝ => x^(2*n)) := by
        filter_upwards with x
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg x) n
      have hmark := mul_meas_ge_le_integral_of_nonneg hnonneg (hi (2*n)) (r^(2*n))
      have hineq : r^(2*n)*μ.real S ≤ C*R^(2*n) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hs) (by positivity)).trans (hmark.trans (hm n hn))
      calc
        μ.real S ≤ C*R^(2*n)/r^(2*n) :=
          (le_div_iff₀ (by positivity : 0 < r^(2*n))).mpr (by simpa only [mul_comm] using hineq)
        _ = C*((R/r)^2)^n := by rw [div_pow,pow_mul];ring
    have hq0 : 0 ≤ (R/r)^2 := sq_nonneg _
    have hq1 : (R/r)^2 < 1 := by
      have hratio : 0 < R/r := div_pos hR hr0
      have hratio1 : R/r < 1 := (div_lt_one hr0).mpr hr
      nlinarith
    have ht : Tendsto (fun n : ℕ => C*((R/r)^2)^n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1))
    have hz : μ.real S=0 := by
      apply le_antisymm ?_ (measureReal_nonneg)
      exact ge_of_tendsto ht (Filter.eventually_atTop.2 ⟨1,fun n hn => hb n hn⟩)
    exact (measureReal_eq_zero_iff).mp hz
  have hae : ∀ᵐ x ∂μ,|x| ≤ R := (ae_le_const_iff_forall_gt_measure_zero (fun x : ℝ => |x|) R).mpr htail
  filter_upwards [hae] with x hx
  exact abs_le.mp hx



lemma canonical_finite {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    IsFiniteMeasure (canonical d u) := by
  letI := angle_finite hu hud
  constructor
  change (MeixnerLaw.angleLaw d u+
    ENNReal.ofReal ((2*MeixnerSign.atomMass d u)/2) •
      (Measure.dirac (MeixnerLaw.atomPoint d u)+Measure.dirac (-MeixnerLaw.atomPoint d u))) univ < ⊤
  simp only [Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _)]
  exact ENNReal.add_lt_top.mpr ⟨by finiteness,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)⟩

lemma angle_abs (u t : ℝ) (hu : 0 ≤ u) :
    |MeixnerMeasure.angleX u t| ≤ 2*Real.sqrt u := by
  unfold MeixnerMeasure.angleX
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt u)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one t)

lemma canonical_support {d u R : ℝ} (hu : 0 < u) (hud : u < d)
    (hw : 2*Real.sqrt u ≤ R) (hat : |MeixnerLaw.atomPoint d u| ≤ R) :
    ∀ᵐ x ∂canonical d u,x ∈ Icc (-R) R := by
  change ∀ᵐ x ∂MeixnerLaw.angleLaw d u+
    ENNReal.ofReal ((2*MeixnerSign.atomMass d u)/2) •
      (Measure.dirac (MeixnerLaw.atomPoint d u)+Measure.dirac (-MeixnerLaw.atomPoint d u)),
      x ∈ Icc (-R) R
  apply ae_add_measure_iff.mpr
  constructor
  · unfold MeixnerLaw.angleLaw
    apply (ae_map_iff (angleX_cont u).aemeasurable measurableSet_Icc).mpr
    exact Filter.Eventually.of_forall (fun t => abs_le.mp ((angle_abs u t hu.le).trans hw))
  · apply Measure.ae_smul_measure
    apply ae_add_measure_iff.mpr
    constructor
    · exact (ae_dirac_iff measurableSet_Icc).mpr (abs_le.mp hat)
    · exact (ae_dirac_iff measurableSet_Icc).mpr (abs_le.mp (by simpa using hat))

lemma canonical_support_nat {d u : ℝ} (hd : 2 ≤ d) (hu : 0 < u) (hud : u ≤ d-1) :
    ∀ᵐ x ∂canonical d u,x ∈ Icc (-(2*d)) (2*d) := by
  apply canonical_support hu (by linarith)
  · have hs : Real.sqrt u ≤ d := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
    linarith
  · unfold MeixnerLaw.atomPoint
    have hs : 1 ≤ Real.sqrt (d-u) := Real.one_le_sqrt.mpr (by linarith)
    have hs0 : 0 < Real.sqrt (d-u) := by linarith
    rw [abs_of_nonneg (by positivity)]
    have hb : d/Real.sqrt (d-u) ≤ d := (div_le_iff₀ hs0).mpr (by nlinarith)
    linarith

lemma canonical_moment_bound {d u R : ℝ} (hu : 0 < u) (hud : u < d)
    (hR : 0 ≤ R) (hs : ∀ᵐ x ∂canonical d u,x ∈ Icc (-R) R) (n : ℕ) :
    (∫ x : ℝ,x^(2*n) ∂canonical d u) ≤ R^(2*n) := by
  letI := canonical_finite hu hud
  have h : |∫ x : ℝ,x^(2*n) ∂canonical d u| ≤ R^(2*n)*(canonical d u).real univ := by
    rw [←Real.norm_eq_abs]
    apply MeasureTheory.norm_integral_le_of_norm_le_const
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) _
  rw [canonical_mass hu hud,mul_one] at h
  exact (le_abs_self _).trans h

lemma canonical_eq_angle {d u : ℝ} (h : d ≤ 2*u) :
    canonical d u=MeixnerLaw.angleLaw d u := by
  simp [canonical,MeixnerLaw.law,MeixnerSign.atomMass,not_lt.mpr h]



lemma positive_moment_domination (τ ρa ρb : Measure ℝ)
    [IsFiniteMeasure τ] [IsFiniteMeasure ρa] [IsFiniteMeasure ρb]
    {R A B : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A-B=1)
    (hτ : ∀ᵐ x ∂τ,x ∈ Icc (-R) R)
    (ha : ∀ᵐ x ∂ρa,x ∈ Icc (-R) R) (hb : ∀ᵐ x ∂ρb,x ∈ Icc (-R) R)
    (hma : ρa.real univ=1) (hmb : ρb.real univ=1)
    (hm : ∀ n : ℕ,0 < n → (∫ x : ℝ,x^n ∂τ)=
      A*(∫ x : ℝ,x^n ∂ρa)-B*(∫ x : ℝ,x^n ∂ρb)) :
    ∀ s : Set ℝ,MeasurableSet s → 0 ∉ s → B*ρb.real s ≤ A*ρa.real s := by
  let Ann : NNReal := ⟨A,hA⟩
  let Bnn : NNReal := ⟨B,hB⟩
  let mnn : NNReal := ⟨τ.real univ,measureReal_nonneg⟩
  have h0 : ∀ᵐ x ∂Measure.dirac (0:ℝ),x ∈ Icc (-R) R :=
    (ae_dirac_iff measurableSet_Icc).mpr ⟨by linarith,hR⟩
  have hBsup := Measure.ae_smul_measure hb Bnn
  have hAsup := Measure.ae_smul_measure ha Ann
  have hmsup := Measure.ae_smul_measure h0 mnn
  have he : τ+Bnn • ρb+Measure.dirac (0:ℝ)=Ann • ρa+mnn • Measure.dirac (0:ℝ) := by
    apply compact_moment_ext _ _
      (ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr ⟨hτ,hBsup⟩,h0⟩)
      (ae_add_measure_iff.mpr ⟨hAsup,hmsup⟩)
    intro n
    have hiτ := integrable_on_support τ hτ (fun x : ℝ => x^n) (by fun_prop)
    have hia := integrable_on_support ρa ha (fun x : ℝ => x^n) (by fun_prop)
    have hib := integrable_on_support ρb hb (fun x : ℝ => x^n) (by fun_prop)
    have hi0 : Integrable (fun x : ℝ => x^n) (Measure.dirac (0:ℝ)) := integrable_dirac (by finiteness)
    have hiB : Integrable (fun x : ℝ => x^n) (Bnn • ρb) := hib.smul_measure ENNReal.coe_ne_top
    have hiA : Integrable (fun x : ℝ => x^n) (Ann • ρa) := hia.smul_measure ENNReal.coe_ne_top
    have him : Integrable (fun x : ℝ => x^n) (mnn • Measure.dirac (0:ℝ)) := hi0.smul_measure ENNReal.coe_ne_top
    rw [integral_add_measure (hiτ.add_measure hiB) hi0,integral_add_measure hiτ hiB,
      integral_add_measure hiA him,integral_smul_nnreal_measure,integral_smul_nnreal_measure,
      integral_smul_nnreal_measure,integral_dirac]
    change (∫ x : ℝ,x^n ∂τ)+B*(∫ x : ℝ,x^n ∂ρb)+(0:ℝ)^n=
      A*(∫ x : ℝ,x^n ∂ρa)+τ.real univ*(0:ℝ)^n
    cases n with
    | zero => simp only [pow_zero,integral_const,smul_eq_mul,mul_one,hma,hmb];linarith
    | succ n => rw [hm (n+1) (by omega),zero_pow (by omega : n+1 ≠ 0)];ring
  intro s hs hzero
  have hδ : (Measure.dirac (0:ℝ)).real s=0 := by
    simp [Measure.real,Measure.dirac_apply',hs,hzero]
  have hre := congrArg (fun μ : Measure ℝ => μ.real s) he
  change (τ+Bnn • ρb+Measure.dirac (0:ℝ)).real s=
    (Ann • ρa+mnn • Measure.dirac (0:ℝ)).real s at hre
  rw [measureReal_add_apply (by finiteness) (by finiteness),
    measureReal_add_apply (by finiteness) (by finiteness),
    measureReal_add_apply (by finiteness) (by finiteness)] at hre
  simp only [measureReal_nnreal_smul_apply,hδ,mul_zero,add_zero] at hre
  change τ.real s+B*ρb.real s=A*ρa.real s at hre
  linarith [show 0 ≤ τ.real s from measureReal_nonneg]




lemma pointwise_le_of_interval_integral_le {f g : ℝ → ℝ} {L U : ℝ}
    (hf : ContinuousOn f (Ioo L U)) (hg : ContinuousOn g (Ioo L U))
    (hi : ∀ l r : ℝ,L < l → l ≤ r → r < U →
      (∫ x in l..r,f x) ≤ ∫ x in l..r,g x) :
    ∀ x ∈ Ioo L U,f x ≤ g x := by
  intro x hx
  by_contra hnot
  have hlt : g x < f x := lt_of_not_ge hnot
  have hfc : ContinuousAt f x := hf.continuousAt (isOpen_Ioo.mem_nhds hx)
  have hgc : ContinuousAt g x := hg.continuousAt (isOpen_Ioo.mem_nhds hx)
  have hevent : ∀ᶠ y in 𝓝 x,y ∈ Ioo L U ∧ g y < f y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx,hgc.eventually_lt hfc hlt] with y hy hylt
    exact ⟨hy,hylt⟩
  obtain ⟨v,w,hxvw,hvw⟩ := hevent.exists_Ioo_subset
  let l := (v+x)/2
  let r := (x+w)/2
  have hl : v < l := by dsimp[l];linarith[hxvw.1]
  have hr : r < w := by dsimp[r];linarith[hxvw.2]
  have hlx : l < x := by dsimp[l];linarith[hxvw.1]
  have hxr : x < r := by dsimp[r];linarith[hxvw.2]
  have hsub : Icc l r ⊆ Ioo v w := fun y hy => ⟨hl.trans_le hy.1,hy.2.trans_lt hr⟩
  have hsubJ : Icc l r ⊆ Ioo L U := fun y hy => (hvw (hsub hy)).1
  have hstrict : (∫ y in l..r,g y) < ∫ y in l..r,f y :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (hlx.trans hxr) (hg.mono hsubJ) (hf.mono hsubJ)
      (fun y hy => (hvw (hsub ⟨hy.1.le,hy.2⟩)).2.le)
      ⟨x,⟨hlx.le,hxr.le⟩,hlt⟩
  exact (not_lt_of_ge (hi l r (hsubJ ⟨le_rfl,(hlx.trans hxr).le⟩).1
    (hlx.trans hxr).le (hsubJ ⟨(hlx.trans hxr).le,le_rfl⟩).2)) hstrict



lemma density_obstruction {d b : ℝ} (hd : 2 < d) (hb : d ≤ 2*b) (hba : b < d-1) :
    let x := Real.sqrt (2*d-1)
    x ∈ Ioo (0:ℝ) (2*Real.sqrt b) ∧
    x ∈ Ioo (0:ℝ) (2*Real.sqrt (d-1)) ∧
    (d-1)*MeixnerChange.density d (d-1) x < b*MeixnerChange.density d b x := by
  dsimp only
  let x := Real.sqrt (2*d-1)
  let a := d-1
  have ha : 0 < a := by dsimp[a];linarith
  have hb0 : 0 < b := by linarith
  have hbd : b < d := by linarith
  have hx0 : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hx2 : x^2=2*d-1 := Real.sq_sqrt (by linarith)
  have hxb : x < 2*Real.sqrt b := by nlinarith [width_sq hb0,Real.sqrt_nonneg b]
  have hxa : x < 2*Real.sqrt a := by nlinarith [width_sq ha,Real.sqrt_nonneg a]
  refine ⟨⟨hx0,hxb⟩,⟨hx0,hxa⟩,?_⟩
  let Da := d^2-(d-a)*x^2
  let Db := d^2-(d-b)*x^2
  have hDa : 0 < Da := density_denom_pos ha (by dsimp[a];linarith) ⟨by linarith,hxa⟩
  have hDb : 0 < Db := density_denom_pos hb0 hbd ⟨by linarith,hxb⟩
  have hsa : 0 ≤ 4*a-x^2 := by dsimp[a] at *;nlinarith
  have hsb : 0 ≤ 4*b-x^2 := by nlinarith
  let t := a-b
  let q := b-d/2
  have ht : 0 < t := by dsimp[t,a];linarith
  have hq : 0 ≤ q := by dsimp[q];linarith
  have hK : 0 < 4*a^2*t*q+(d-2)*((3*d-2)*q+d^2/2) := by
    have hd2 : 0 < d^2/2 := by positivity
    have h1 : 0 ≤ 4*a^2*t*q := by positivity
    have h2 : 0 ≤ (3*d-2)*q := mul_nonneg (by linarith) hq
    exact add_pos_of_nonneg_of_pos h1 (mul_pos (by linarith) (by linarith))
  have hP : 0 < b^2*(4*b-x^2)*Da^2-a^2*(4*a-x^2)*Db^2 := by
    have he : b^2*(4*b-x^2)*Da^2-a^2*(4*a-x^2)*Db^2=
        t*a^2*(4*a^2*t*q+(d-2)*((3*d-2)*q+d^2/2)) := by
      dsimp[Da,Db,t,q,a]
      rw [hx2]
      ring
    rw [he]
    exact mul_pos (mul_pos ht (sq_pos_of_pos ha)) hK
  have hsq : (a*Real.sqrt (4*a-x^2)*Db)^2 < (b*Real.sqrt (4*b-x^2)*Da)^2 := by
    simp only [mul_pow,Real.sq_sqrt hsa,Real.sq_sqrt hsb]
    nlinarith only [hP]
  have hcross : a*Real.sqrt (4*a-x^2)*Db < b*Real.sqrt (4*b-x^2)*Da := by
    have hleft : 0 ≤ a*Real.sqrt (4*a-x^2)*Db := by positivity
    have hright : 0 ≤ b*Real.sqrt (4*b-x^2)*Da := by positivity
    nlinarith
  have hratio : a*Real.sqrt (4*a-x^2)/Da < b*Real.sqrt (4*b-x^2)/Db :=
    (div_lt_div_iff₀ hDa hDb).mpr hcross
  have hcoef : 0 < d/(2*Real.pi) := div_pos (by linarith) (by positivity)
  have hfinal := mul_lt_mul_of_pos_left hratio hcoef
  change a*MeixnerChange.density d a x < b*MeixnerChange.density d b x
  unfold MeixnerChange.density
  dsimp only [Da,Db] at hfinal
  calc
    _ = d/(2*Real.pi)*(a*Real.sqrt (4*a-x^2)/(d^2-(d-a)*x^2)) := by ring
    _ < d/(2*Real.pi)*(b*Real.sqrt (4*b-x^2)/(d^2-(d-b)*x^2)) := hfinal
    _ = _ := by ring



lemma atom_obstruction {d b : ℝ} (hd : 2 < d) (hb : 0 < b) (h2b : 2*b < d) :
    ∃ p : ℝ,0 < p ∧
      (canonical d (d-1)).real {p}=0 ∧ 0 < (canonical d b).real {p} := by
  have ha : 0 < d-1 := by linarith
  have hbd : b < d := by linarith
  letI := canonical_finite hb hbd
  letI := angle_finite hb hbd
  let p := MeixnerLaw.atomPoint d b
  have hp : 0 < p := div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  have hp2 : p^2=d^2/(d-b) := by
    dsimp[p,MeixnerLaw.atomPoint]
    rw [div_pow,Real.sq_sqrt (by linarith : 0 ≤ d-b)]
  have hcross : d^2 < 4*(d-1)*(d-b) := by
    have h1 : d^2 < (2*d)*(d-b) := by nlinarith
    have h2 : (2*d)*(d-b) < 4*(d-1)*(d-b) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    exact h1.trans h2
  have hp2a : p^2 < 4*(d-1) := by rw[hp2];exact (div_lt_iff₀ (by linarith)).mpr hcross
  have hpa : p < 2*Real.sqrt (d-1) := by nlinarith [width_sq ha,Real.sqrt_nonneg (d-1)]
  have hma : (canonical d (d-1)).real {p}=0 := by
    rw [canonical_eq_angle (by linarith : d ≤ 2*(d-1))]
    have h := angle_density ha (by linarith : d-1 < d) p p
      (by linarith [width_pos ha]) le_rfl hpa
    simpa only [Set.Icc_self,intervalIntegral.integral_same] using h
  have hatom : 0 < MeixnerSign.atomMass d b := by
    simp only [MeixnerSign.atomMass,h2b,if_true]
    exact div_pos (by linarith) (by linarith)
  have hlow : ENNReal.ofReal (MeixnerSign.atomMass d b) ≤ canonical d b {p} := by
    change ENNReal.ofReal (MeixnerSign.atomMass d b) ≤
      (MeixnerLaw.angleLaw d b+ENNReal.ofReal ((2*MeixnerSign.atomMass d b)/2) •
        (Measure.dirac p+Measure.dirac (-p))) {p}
    rw [Measure.add_apply,Measure.smul_apply,Measure.add_apply]
    simp only [Measure.dirac_apply_of_mem (mem_singleton p),show (2*MeixnerSign.atomMass d b)/2=
      MeixnerSign.atomMass d b by ring]
    calc
      _ ≤ ENNReal.ofReal (MeixnerSign.atomMass d b)*(1+Measure.dirac (-p) {p}) :=
        le_mul_of_one_le_right bot_le (by simp)
      _ ≤ _ := le_add_of_nonneg_left bot_le
  have hlowR : MeixnerSign.atomMass d b ≤ (canonical d b).real {p} := by
    have h := ENNReal.toReal_mono (by finiteness : canonical d b {p} ≠ ⊤) hlow
    simpa only [Measure.real,ENNReal.toReal_ofReal hatom.le] using h
  exact ⟨p,hp,hma,hatom.trans_le hlowR⟩

lemma canonical_non_domination {d b : ℝ} (hd : 2 < d) (hb : 0 < b) (hba : b < d-1) :
    ¬ (∀ s : Set ℝ,MeasurableSet s → 0 ∉ s →
      b*(canonical d b).real s ≤ (d-1)*(canonical d (d-1)).real s) := by
  intro hdom
  have ha : 0 < d-1 := by linarith
  have hbd : b < d := by linarith
  by_cases h2b : 2*b < d
  · obtain ⟨p,hp,hma,hmb⟩ := atom_obstruction hd hb h2b
    have h := hdom {p} (measurableSet_singleton p) (by simp only [mem_singleton_iff]; exact hp.ne'.symm)
    rw [hma,mul_zero] at h
    exact (not_le_of_gt (mul_pos hb hmb)) h
  · have h2b' : d ≤ 2*b := le_of_not_gt h2b
    have hw : 2*Real.sqrt b ≤ 2*Real.sqrt (d-1) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hba.le) (by norm_num)
    let f : ℝ → ℝ := fun x => b*MeixnerChange.density d b x
    let g : ℝ → ℝ := fun x => (d-1)*MeixnerChange.density d (d-1) x
    have hf : ContinuousOn f (Ioo (0:ℝ) (2*Real.sqrt b)) := by
      apply continuousOn_const.mul
      exact (density_cont hb hbd).mono (fun x hx => ⟨by linarith [width_pos hb,hx.1],hx.2⟩)
    have hg : ContinuousOn g (Ioo (0:ℝ) (2*Real.sqrt b)) := by
      apply continuousOn_const.mul
      exact (density_cont ha (by linarith)).mono
        (fun x hx => ⟨by linarith [width_pos ha,hx.1],hx.2.trans_le hw⟩)
    have hI : ∀ l r : ℝ,0 < l → l ≤ r → r < 2*Real.sqrt b →
        (∫ x in l..r,f x) ≤ ∫ x in l..r,g x := by
      intro l r hl hlr hr
      have h := hdom (Icc l r) measurableSet_Icc (by intro hz; exact (not_le_of_gt hl) hz.1)
      rw [canonical_eq_angle h2b',canonical_eq_angle (by linarith : d ≤ 2*(d-1)),
        angle_density hb hbd l r (by linarith [width_pos hb]) hlr hr,
        angle_density ha (by linarith) l r (by linarith [width_pos ha]) hlr (hr.trans_le hw)] at h
      simpa only [f,g,intervalIntegral.integral_const_mul] using h
    have hpoint := pointwise_le_of_interval_integral_le hf hg hI
    obtain ⟨hxb,hxa,hbad⟩ := density_obstruction hd h2b' hba
    exact (not_lt_of_ge (hpoint _ hxb)) hbad



lemma no_positive_measure (d c : ℕ) (hc : 3 ≤ c) (hcd : c < d) :
    ¬ ∃ τ : Measure ℝ, IsFiniteMeasure τ ∧
      (∀ k : ℕ,Integrable (fun x : ℝ => x^k) τ) ∧
      (∀ k : ℕ,(∫ x : ℝ,x^(k+1) ∂τ)=postedMoment d c (k+1)) := by
  rintro ⟨τ,hfinite,hi,hm⟩
  letI := hfinite
  have hcR : (3:ℝ) ≤ c := by exact_mod_cast hc
  have hcdR : (c:ℝ) < d := by exact_mod_cast hcd
  have hd : (2:ℝ) < d := by linarith
  let a : ℝ := (d:ℝ)-1
  let b : ℝ := (c:ℝ)-1
  have ha : 0 < a := by dsimp[a];linarith
  have hb : 0 < b := by dsimp[b];linarith
  have had : a < d := by dsimp[a];linarith
  have hbd : b < d := by dsimp[b];linarith
  have hba : b < a := by dsimp[a,b];linarith
  have hab : 0 < a-b := sub_pos.mpr hba
  let A := a/(a-b)
  let B := b/(a-b)
  have hA : 0 ≤ A := (div_pos ha hab).le
  have hB : 0 ≤ B := (div_pos hb hab).le
  have hAB : A-B=1 := by dsimp[A,B];field_simp [hab.ne'] <;> ring
  letI := canonical_finite ha had
  letI := canonical_finite hb hbd
  have hpos : ∀ n : ℕ,0 < n → (∫ x : ℝ,x^n ∂τ)=
      A*(∫ x : ℝ,x^n ∂canonical d a)-B*(∫ x : ℝ,x^n ∂canonical d b) := by
    intro n hn
    have he : n-1+1=n := by omega
    have h := hm (n-1)
    rw [he,←inverse_posted d c hc hcd n] at h
    dsimp only [inverseMoment] at h
    rw [zero_pow hn.ne',sub_zero] at h
    exact h
  let R : ℝ := 2*d
  have hR : 0 < R := by dsimp[R];linarith
  have hsa : ∀ᵐ x ∂canonical d a,x ∈ Icc (-R) R :=
    canonical_support_nat hd.le ha (by dsimp[a];rfl)
  have hsb : ∀ᵐ x ∂canonical d b,x ∈ Icc (-R) R :=
    canonical_support_nat hd.le hb (by dsimp[b];linarith)
  have hτbound : ∀ n : ℕ,1 ≤ n → (∫ x : ℝ,x^(2*n) ∂τ) ≤ A*R^(2*n) := by
    intro n hn
    have h1 := canonical_moment_bound ha had hR.le hsa n
    have h2 : 0 ≤ ∫ x : ℝ,x^(2*n) ∂canonical d b := by
      apply integral_nonneg
      intro x
      change 0 ≤ x^(2*n)
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg x) n
    rw [hpos (2*n) (by omega)]
    exact (sub_le_self _ (mul_nonneg hB h2)).trans (mul_le_mul_of_nonneg_left h1 hA)
  have hsτ := support_of_moment_bound τ hi hA hR hτbound
  have hdom := positive_moment_domination τ (canonical d a) (canonical d b)
    hR.le hA hB hAB hsτ hsa hsb (canonical_mass ha had) (canonical_mass hb hbd) hpos
  have hdom' : ∀ s : Set ℝ,MeasurableSet s → 0 ∉ s →
      b*(canonical d b).real s ≤ a*(canonical d a).real s := by
    intro s hs hzero
    have h := mul_le_mul_of_nonneg_left (hdom s hs hzero) hab.le
    have h1 : (a-b)*B=b := by dsimp[B];field_simp [hab.ne']
    have h2 : (a-b)*A=a := by dsimp[A];field_simp [hab.ne']
    simpa only [←mul_assoc,h1,h2] using h
  exact canonical_non_domination hd hb hba hdom'


lemma root :
  (∀ d u : ℝ, 0 < u → u < d → (canonical d u).real univ = 1 ∧
    ∀ l r : ℝ, -(2*sqrt u) < l → l ≤ r → r < 2*sqrt u →
      (MeixnerLaw.angleLaw d u).real (Icc l r) = ∫ x in l..r, MeixnerChange.density d u x) ∧
  ∀ d c : ℕ, 3 ≤ c → c < d →
    (∀ n, inverseMoment d c n = postedMoment d c n) ∧
    ¬ ∃ τ : Measure ℝ, IsFiniteMeasure τ ∧
      (∀ k : ℕ, Integrable (fun x : ℝ => x^k) τ) ∧
      (∀ k : ℕ, (∫ x : ℝ, x^(k+1) ∂τ) = postedMoment d c (k+1))  := by
  constructor
  · intro d u hu hud
    exact ⟨canonical_mass hu hud,fun l r hl hlr hr => angle_density hu hud l r hl hlr hr⟩
  · intro d c hc hcd
    exact ⟨inverse_posted d c hc hcd,no_positive_measure d c hc hcd⟩


end Meixner258216

theorem OMA.solution : type_of% @OMA.S_mo_258216.main := Meixner258216.root
