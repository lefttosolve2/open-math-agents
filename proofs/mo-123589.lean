import OMAStatements.S_mo_123589

namespace G
open scoped Real

open MeasureTheory ProbabilityTheory Set Complex OMA.S_mo_123589

noncomputable def lg (y : ℝ) : ℝ := Real.exp y / (1+Real.exp y)

lemma lPs (y : ℝ) : 0 < lg y := by
  unfold lg
  positivity

lemma lL1 (y : ℝ) : lg y < 1 := by
  unfold lg
  have h : 0 < 1+Real.exp y := by positivity
  apply (div_lt_iff₀ h).mpr
  linarith

lemma l1s (y : ℝ) : 1 - lg y=1 / (1+Real.exp y) := by
  unfold lg
  field_simp
  ring

lemma lDv (y : ℝ) :
    HasDerivAt lg (lg y*(1 - lg y)) y := by
  have hd : (((fun _ : ℝ => (1 : ℝ))+Real.exp) y) ≠ 0 := by
    change 1+Real.exp y ≠ 0
    positivity
  have h := (Real.hasDerivAt_exp y).div
    ((hasDerivAt_const y (1 : ℝ)).add (Real.hasDerivAt_exp y)) hd
  apply h.congr_deriv
  change (Real.exp y*(1+Real.exp y) - Real.exp y*(0+Real.exp y)) /
    (1+Real.exp y)^2=_
  rw [l1s]
  unfold lg
  field_simp
  ring

lemma lIj : Function.Injective lg := by
  apply StrictMono.injective
  apply strictMono_of_deriv_pos
  intro y
  rw [(lDv y).deriv]
  exact mul_pos (lPs _) (sub_pos.mpr (lL1 _))

lemma lRg : lg '' (univ : Set ℝ)=Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨y,_,rfl⟩
    exact ⟨lPs _,lL1 _⟩
  · intro h
    have hd : 0 < 1 - u := sub_pos.mpr h.2
    refine ⟨Real.log (u / (1 - u)),mem_univ _,?_⟩
    unfold lg
    rw [Real.exp_log (div_pos h.1 hd)]
    field_simp
    ring

noncomputable def sh (n y : ℝ) : ℝ :=
  Real.exp (n / 2*y - n*Real.log (1+Real.exp y))

noncomputable def ph (x : ℝ) : ℂ := exp (I*(x : ℂ))

lemma pAd (x y : ℝ) : ph (x+y)=ph x*ph y := by
  simp [ph,mul_add,exp_add]

lemma pRe (x : ℝ) : (ph x).re=Real.cos x := by
  simp [ph,exp_re]

lemma pNm (x : ℝ) : ‖ph x‖=1 := by
  simp [ph,Complex.norm_exp]

noncomputable def bP (n z : ℝ) : ℂ := (n / 2 : ℝ)+I*z

noncomputable def bM (n z : ℝ) : ℂ := (n / 2 : ℝ) - I*z

noncomputable def bS (n z u : ℝ) : ℂ :=
  (u : ℂ) ^ (bP n z - 1)*(1 - (u : ℂ)) ^ (bM n z - 1)

lemma bSc (n z y : ℝ) :
    |lg y*(1 - lg y)| • bS n z (lg y) =
      ph (z*y)*(sh n y : ℂ) := by
  have h₁ := lPs y
  have h₂ := sub_pos.mpr (lL1 y)
  have h₃ : 0 < 1+Real.exp y := by positivity
  have L₁ : Real.log (lg y)=y - Real.log (1+Real.exp y) := by
    unfold lg
    rw [Real.log_div (Real.exp_pos _).ne' h₃.ne',Real.log_exp]
  have L₂ : Real.log (1 - lg y)=-Real.log (1+Real.exp y) := by
    rw [l1s,Real.log_div one_ne_zero h₃.ne',Real.log_one,zero_sub]
  have hJ : lg y*(1 - lg y) =
      Real.exp (Real.log (lg y)+Real.log (1 - lg y)) := by
    rw [Real.exp_add,Real.exp_log h₁,Real.exp_log h₂]
  rw [abs_of_pos (mul_pos h₁ h₂),Complex.real_smul,hJ]
  unfold bS ph sh
  rw [show (1 - (lg y : ℂ))=((1 - lg y : ℝ) : ℂ) by push_cast; rfl]
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr h₁.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr h₂.ne'),
    ← ofReal_log h₁.le,← ofReal_log h₂.le,L₁,L₂]
  push_cast
  simp only [← exp_add]
  congr 1
  unfold bP bM
  push_cast
  ring

lemma bTr (n z : ℝ) (hn : 0 < n) :
    Integrable (fun y => ph (z*y)*(sh n y : ℂ)) ∧
      (∫ y : ℝ,ph (z*y)*(sh n y : ℂ))=gammaQuot n z := by
  have hp : 0 < (bP n z).re := by simpa [bP] using half_pos hn
  have hm : 0 < (bM n z).re := by simpa [bM] using half_pos hn
  have hsub : ∀ x ∈ (univ : Set ℝ),HasDerivWithinAt lg
      (lg x*(1 - lg x)) univ x :=
    fun x _ => (lDv x).hasDerivWithinAt
  have hint := integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ hsub lIj.injOn (bS n z)
  rw [lRg] at hint
  have hbeta : IntegrableOn (bS n z) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hp hm)
  have h := hint.mp hbeta
  simp only [bSc,integrableOn_univ] at h
  refine ⟨h,?_⟩
  have he := integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ hsub lIj.injOn (bS n z)
  rw [lRg] at he
  simp only [bSc,Measure.restrict_univ] at he
  rw [← he,← integral_Ioc_eq_integral_Ioo]
  have hB : Complex.betaIntegral (bP n z) (bM n z) =
      ∫ u in Ioc 0 1,bS n z u :=
    intervalIntegral.integral_of_le (by norm_num)
  rw [← hB]
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hp hm]
  have hsum : bP n z+bM n z=(n : ℂ) := by
    unfold bP bM
    push_cast
    ring
  rw [hsum]
  rfl

lemma sIn {n : ℝ} (hn : 0 < n) : Integrable (sh n) := by
  have h := (bTr n 0 hn).1.re
  simpa [RCLike.re_eq_complex_re,ph] using h

lemma gRl (n z : ℝ) : ((gammaQuot n z).re : ℂ)=gammaQuot n z := by
  have htwo : starRingEnd ℂ (2 : ℂ)=2 := by
    rw [show (2 : ℂ)=(1 : ℂ)+1 by norm_num,map_add,map_one]
  have h₁ : starRingEnd ℂ (bP n z)=bM n z := by
    simp [bP,bM,sub_eq_add_neg,htwo]
  have h₂ : Gamma (bM n z)=starRingEnd ℂ (Gamma (bP n z)) := by
    rw [← Gamma_conj,h₁]
  have hReal : gammaQuot n z =
      ((Complex.normSq (Gamma (bP n z)) / Real.Gamma n : ℝ) : ℂ) := by
    change Gamma (bP n z)*Gamma (bM n z) / Gamma (n : ℂ)=_
    rw [h₂,Complex.mul_conj,Complex.Gamma_ofReal,ofReal_div]
  rw [hReal,ofReal_re]

lemma shC {n : ℝ} (hn : 0 < n) (a z : ℝ) :
    (∫ y : ℝ,Real.cos ((y+a)*z)*sh n y) =
      Real.cos (a*z)*(gammaQuot n z).re := by
  have heq (y : ℝ) : ph ((y+a)*z)*(sh n y : ℂ) =
      ph (a*z)*(ph (z*y)*(sh n y : ℂ)) := by
    rw [show (y+a)*z=a*z+z*y by ring,pAd,mul_assoc]
  have h := bTr n z hn
  have hint := h.1.const_mul (ph (a*z))
  simp only [← heq] at hint
  have hI : (∫ y : ℝ,ph ((y+a)*z)*(sh n y : ℂ)) =
      ph (a*z)*gammaQuot n z := by
    simp only [heq,MeasureTheory.integral_const_mul,h.2]
  have hr : (∫ y : ℝ,Real.cos ((y+a)*z)*sh n y) =
      (∫ y : ℝ,ph ((y+a)*z)*(sh n y : ℂ)).re := by
    simpa [RCLike.re_eq_complex_re,mul_re,pRe] using integral_re hint
  rw [hr,hI,← gRl n z]
  simp [mul_re,pRe]

noncomputable def dc (v : NNReal) (z : ℝ) : ℝ := Real.exp (-(v : ℝ) / 2*z ^ 2)

lemma dIn {v : NNReal} (hv : 0 < v) : Integrable (dc v) := by
  have hb : 0 < (v : ℝ) / 2 := half_pos (by exact_mod_cast hv)
  have hfun : dc v=fun z : ℝ => Real.exp (-((v : ℝ) / 2)*z ^ 2) := by
    funext z
    unfold dc
    congr 1
    ring
  rw [hfun]
  exact integrable_exp_neg_mul_sq hb

lemma gCs (v : NNReal) (hv : 0 < v) (a : ℝ) :
    (∫ z : ℝ,Real.cos (a*z)*dc v z)=2*π*gaussianPDFReal 0 v a := by
  let B : ℝ := (v : ℝ) / 2
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hb : 0 < B := half_pos hv'
  have hp := Real.pi_pos
  have hF := fourierIntegral_gaussian (b := (B : ℂ)) (by simpa using hb) (a : ℂ)
  have hI : Integrable (fun z : ℝ => ph (a*z)*(dc v z : ℂ)) := by
    apply (dIn hv).mono'
    · apply Continuous.aestronglyMeasurable
      unfold ph dc
      fun_prop
    · exact ae_of_all _ fun z => by
        have hd : 0 < dc v z := Real.exp_pos _
        rw [norm_mul,pNm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have h₁ (z : ℝ) : exp (I*(a : ℂ)*z)=ph (a*z) := by
    simp [ph,mul_assoc]
  have h₂ (z : ℝ) : exp (-(B : ℂ)*(z : ℂ) ^ 2)=(dc v z : ℂ) := by
    unfold dc B
    rw [ofReal_exp]
    congr 1
    push_cast
    ring
  simp only [h₁,h₂] at hF
  have hpow : ((π : ℂ) / (B : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (π / B) : ℂ) := by
    rw [Real.sqrt_eq_rpow,ofReal_cpow (by positivity)]
    push_cast
    norm_num
  have hexp : (-(a : ℂ) ^ 2 / (4*(B : ℂ))) =
      ((-a ^ 2 / (2*(v : ℝ)) : ℝ) : ℂ) := by
    unfold B
    push_cast
    ring_nf
  rw [hpow,hexp,← ofReal_exp,← ofReal_mul] at hF
  have hr : (∫ z : ℝ,Real.cos (a*z)*dc v z) =
      (∫ z : ℝ,ph (a*z)*(dc v z : ℂ)).re := by
    simpa [RCLike.re_eq_complex_re,mul_re,pRe] using integral_re hI
  rw [hr,hF,ofReal_re,gaussianPDFReal_def]
  have hroot : Real.sqrt (π / B)*Real.sqrt (2*π*(v : ℝ))=2*π := by
    rw [← Real.sqrt_mul (show 0 ≤ π / B by positivity)]
    have hf : π / B*(2*π*(v : ℝ))=(2*π) ^ 2 := by
      unfold B
      field_simp [hv'.ne']
    rw [hf,Real.sqrt_sq (by positivity)]
  have hrn : Real.sqrt (2*π*(v : ℝ)) ≠ 0 := by positivity
  have hroot' := (eq_div_iff hrn).mpr hroot
  rw [hroot']
  simp [sub_zero,div_eq_mul_inv]
  <;> ring

lemma cCs {n : ℝ} (hn : 0 < n) {v : NNReal} (hv : 0 < v) (a : ℝ) :
    (∫ y : ℝ,sh n y*gaussianPDFReal 0 v (y+a)) =
      (1 / (2*π)) *
        (∫ z : ℝ,Real.cos (a*z)*dc v z*(gammaQuot n z).re) := by
  let K (y z : ℝ) := sh n y*(Real.cos ((y+a)*z)*dc v z)
  have hint : Integrable (Function.uncurry K) (volume.prod volume) := by
    apply ((sIn hn).mul_prod (dIn hv)).mono'
    · apply Continuous.aestronglyMeasurable
      have hlog : Continuous (fun y : ℝ => Real.log (1+Real.exp y)) :=
        Continuous.log (by fun_prop) (fun y => by positivity)
      have hshape : Continuous (sh n) := by
        unfold sh
        fun_prop
      unfold Function.uncurry K dc
      fun_prop
    · exact ae_of_all _ fun p => by
        have hsh : 0 ≤ sh n p.1 := (Real.exp_pos _).le
        have hd : 0 ≤ dc v p.2 := (Real.exp_pos _).le
        simp only [Function.uncurry,K,Real.norm_eq_abs,abs_mul,abs_of_nonneg hsh,
          abs_of_nonneg hd]
        exact mul_le_mul_of_nonneg_left
          (by simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hd) hsh
  have hleft (y : ℝ) : (∫ z : ℝ,K y z) =
      (2*π)*(sh n y*gaussianPDFReal 0 v (y+a)) := by
    unfold K
    rw [MeasureTheory.integral_const_mul,gCs v hv]
    ring
  have hright (z : ℝ) : (∫ y : ℝ,K y z) =
      Real.cos (a*z)*dc v z*(gammaQuot n z).re := by
    have he (y : ℝ) : K y z=(Real.cos ((y+a)*z)*sh n y)*dc v z := by
      unfold K
      ring
    simp_rw [he,MeasureTheory.integral_mul_const,shC hn a z]
    ring
  have he := integral_integral_swap hint
  simp only [hleft,hright,MeasureTheory.integral_const_mul] at he
  rw [← he]
  field_simp [Real.pi_ne_zero]

lemma gTl (c n : ℝ) (hc : 0 < c) (v : NNReal) (hv : 0 < v) (y : ℝ) :
    gaussianPDFReal 0 v (y+Real.log c)*(c+Real.exp (y+Real.log c)) ^ (-n) =
      (c ^ (-n / 2)*Real.exp ((v : ℝ)*n ^ 2 / 8)) *
        (sh n y*gaussianPDFReal 0 v (y+Real.log c+(v : ℝ)*n / 2)) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have he : 0 < 1+Real.exp y := by positivity
  have heq : c+Real.exp (y+Real.log c)=c*(1+Real.exp y) := by
    rw [Real.exp_add,Real.exp_log hc]
    ring
  rw [heq,Real.rpow_def_of_pos (mul_pos hc he),Real.log_mul hc.ne' he.ne',
    Real.rpow_def_of_pos hc]
  simp only [gaussianPDFReal_def,sub_zero,sh]
  let D := (Real.sqrt (2*π*(v : ℝ)))⁻¹
  let A := -(y+Real.log c)^2 / (2*(v : ℝ))
  let B := (Real.log c+Real.log (1+Real.exp y))*(-n)
  let A' := Real.log c*(-n / 2)
  let B' := (v : ℝ)*n^2 / 8
  let C' := n / 2*y - n*Real.log (1+Real.exp y)
  let D' := -(y+Real.log c+(v : ℝ)*n / 2)^2 / (2*(v : ℝ))
  have hexp : A+B=A'+B'+C'+D' := by
    dsimp [A,B,A',B',C',D']
    field_simp [hv'.ne']
    ring
  change D*Real.exp A*Real.exp B =
    Real.exp A'*Real.exp B'*(Real.exp C'*(D*Real.exp D'))
  calc
    _=D*Real.exp (A+B) := by rw [Real.exp_add,mul_assoc]
    _=D*Real.exp (A'+B'+C'+D') := by rw [hexp]
    _=_ := by simp only [Real.exp_add]; ring

end G

open MeasureTheory ProbabilityTheory OMA.S_mo_123589 G
open scoped Real

theorem OMA.solution : type_of% @OMA.S_mo_123589.main := by
  intro c n v hc hn hv
  rw [integral_gaussianReal_eq_integral_smul hv.ne']
  simp only [smul_eq_mul]
  rw [← integral_add_right_eq_self
    (fun x : ℝ => gaussianPDFReal 0 v x*(c+Real.exp x) ^ (-n)) (Real.log c)]
  simp only [gTl c n hc v hv,MeasureTheory.integral_const_mul]
  let a := Real.log c+(v : ℝ)*n / 2
  have hshift (y : ℝ) : y+Real.log c+(v : ℝ)*n / 2=y+a := by
    unfold a
    ring
  simp only [hshift,cCs hn hv a]
  have he :
      (∫ z : ℝ,Real.cos (a*z)*Real.exp ((v : ℝ)/2*(n^2/4-z^2))*(gammaQuot n z).re) =
        Real.exp ((v : ℝ)*n ^ 2 / 8) *
          (∫ z : ℝ,Real.cos (a*z)*dc v z*(gammaQuot n z).re) := by
    rw [← MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only []
      rw [show (v : ℝ)/2*(n^2/4-z^2)=(v : ℝ)*n^2/8+(-(v : ℝ)/2*z^2) by ring,
        Real.exp_add]
      unfold dc
      ring
  rw [show Real.log c+(v : ℝ)*n / 2=a from rfl,he]
  ring
