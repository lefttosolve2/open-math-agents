import OMAStatements.S_mo_483839

/-! An explicit shifted-autocorrelation witness for Helfgott's question.
Uses: H A Helfgott, MathOverflow 483839 (question); @Aryan-Poonacha (formalization);
Mathlib Fourier convolution and differentiation. The construction and proof are original here. -/

open MeasureTheory Set Filter Convolution
open scoped Topology FourierTransform ComplexConjugate
namespace Helfgott
noncomputable def r : ℝ := Real.exp (-10)
noncomputable def N (u:ℝ):ℝ := 1-2*r*Real.cos u+r^2
noncomputable def N1 (u:ℝ):ℝ := 2*r*Real.sin u
noncomputable def N2 (u:ℝ):ℝ := 2*r*Real.cos u
noncomputable def D (u:ℝ):ℝ := 100+u^2
noncomputable def B (u:ℝ):ℝ := N u/D u
noncomputable def B1 (u:ℝ):ℝ := N1 u/D u-(2*u*N u)/(D u)^2
noncomputable def B2 (u:ℝ):ℝ := N2 u/D u-(2*N1 u*(2*u)+2*N u)/(D u)^2+
  2*N u*(2*u)^2/(D u)^3
lemma r_pos : 0<r := Real.exp_pos _
lemma r_small : r  ≤  1/1000 := by
  have he: (2:ℝ)  ≤  Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)  ≤  2) he 10
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1024) hh
  have hr : r  ≤  1/1024 := by simpa only [r,Real.exp_neg,one_div] using hi
  exact le_trans hr (by norm_num)
lemma N_bounds (u:ℝ) : 1/2  ≤  N u ∧ N u  ≤  2 := by
  have hc1 := mul_le_mul_of_nonneg_left (Real.cos_le_one u) r_pos.le
  have hc2 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos u) r_pos.le
  have hr2 : r^2  ≤  r := by nlinarith [mul_nonneg r_pos.le (show 0 ≤ 1-r by linarith [r_small])]
  dsimp [N]
  constructor <;> nlinarith [r_small,r_pos,sq_nonneg r]
lemma N_pos (u:ℝ) : 0<N u := lt_of_lt_of_le (by norm_num) (N_bounds u).1
lemma D_pos (u:ℝ) : 0<D u := by dsimp [D];positivity
lemma D_large (u:ℝ) : 100 ≤ D u := by dsimp [D];nlinarith [sq_nonneg u]
lemma B_pos (u:ℝ) : 0<B u := div_pos (N_pos u) (D_pos u)
lemma N_hasDeriv (u:ℝ) : HasDerivAt N (N1 u) u := by
  convert! ((hasDerivAt_const u (1:ℝ)).sub ((Real.hasDerivAt_cos u).const_mul (2*r))).add_const (r^2)
    using 1 <;> dsimp [N,N1] <;> ring
lemma N1_hasDeriv (u:ℝ) : HasDerivAt N1 (N2 u) u := by
  convert! (Real.hasDerivAt_sin u).const_mul (2*r) using 1 <;> dsimp [N1,N2] <;> ring
lemma D_hasDeriv (u:ℝ) : HasDerivAt D (2*u) u := by
  convert! ((hasDerivAt_id u).pow 2).const_add 100 using 1 <;> dsimp [D,id] <;> ring
lemma B_hasDeriv (u:ℝ) : HasDerivAt B (B1 u) u := by
  convert! (N_hasDeriv u).div (D_hasDeriv u) (D_pos u).ne' using 1 <;>
    dsimp [B,B1] <;> field_simp [(D_pos u).ne'] <;> ring
lemma B1_hasDeriv (u:ℝ) : HasDerivAt B1 (B2 u) u := by
  have hn := ((hasDerivAt_id u).const_mul 2).mul (N_hasDeriv u)
  have hd := (D_hasDeriv u).pow 2
  convert! ((N1_hasDeriv u).div (D_hasDeriv u) (D_pos u).ne').sub
    (hn.div hd (pow_ne_zero 2 (D_pos u).ne')) using 1 <;>
    dsimp [B1,B2,id] <;> field_simp [(D_pos u).ne'] <;> ring
lemma N1_bound (u:ℝ) : |N1 u|  ≤  N u/100 := by
  have hs : |N1 u|  ≤  2*r := by
    dsimp [N1]
    rw [abs_mul,abs_of_pos (show 0<2*r from mul_pos (by norm_num) r_pos)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one u)
      (show 0 ≤ 2*r from mul_nonneg (by norm_num) r_pos.le)
  linarith [r_small,(N_bounds u).1]
lemma ratio_bound (u:ℝ) : |2*u/D u|  ≤  1/10 := by
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (D_pos u)]
  apply (div_le_iff₀ (D_pos u)).mpr
  dsimp [D]
  nlinarith [sq_nonneg (|u|-10),sq_abs u]
lemma B1_bound (u:ℝ) : |B1 u|  ≤  B u/8 := by
  have hn : |N1 u/N u|  ≤  1/100 := by
    rw [abs_div,abs_of_pos (N_pos u)]
    apply (div_le_iff₀ (N_pos u)).mpr
    linarith [N1_bound u]
  have hd := ratio_bound u
  have hratio : |N1 u/N u-2*u/D u|  ≤  11/100 := by
    rcases abs_le.mp hn with ⟨hn1,hn2⟩
    rcases abs_le.mp hd with ⟨hd1,hd2⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have heq : B1 u=B u*(N1 u/N u-2*u/D u) := by
    dsimp [B1,B]
    field_simp [(N_pos u).ne',(D_pos u).ne'] <;> ring
  rw [heq,abs_mul,abs_of_pos (B_pos u)]
  have hmul := mul_le_mul_of_nonneg_left hratio (B_pos u).le
  nlinarith [B_pos u]
lemma B2_pi_lower : -(B Real.pi)/2  ≤  B2 Real.pi := by
  let u:=Real.pi
  have hn : (-1/100:ℝ)  ≤  (-2*r)/N u := by
    apply (le_div_iff₀ (N_pos u)).mpr
    linarith [r_small,(N_bounds u).1]
  have hd : (-1/50:ℝ)  ≤  (-2:ℝ)/D u := by
    apply (le_div_iff₀ (D_pos u)).mpr
    linarith [D_large u]
  have hp : 0 ≤ 8*u^2/(D u)^2 := by positivity
  have hl : (-1/2:ℝ)  ≤  (-2*r)/N u-2/D u+8*u^2/(D u)^2 := by
    simp only [neg_div] at hd
    linarith
  have heq : B2 u=B u*((-2*r)/N u-2/D u+8*u^2/(D u)^2) := by
    dsimp [B2,B,N1,N2,u]
    rw [Real.sin_pi,Real.cos_pi]
    field_simp [(D_pos Real.pi).ne',(N_pos Real.pi).ne'] <;> ring
  have hm := mul_le_mul_of_nonneg_left hl (B_pos u).le
  rw [heq]
  nlinarith
noncomputable def C (u:ℝ):ℝ := 1+Real.cos (3*u)/5
noncomputable def C1 (u:ℝ):ℝ := -(3/5:ℝ)*Real.sin (3*u)
noncomputable def C2 (u:ℝ):ℝ := -(9/5:ℝ)*Real.cos (3*u)
noncomputable def E (u:ℝ):ℝ := B u*C u
noncomputable def E1 (u:ℝ):ℝ := B1 u*C u+B u*C1 u
noncomputable def E2 (u:ℝ):ℝ := B2 u*C u+2*B1 u*C1 u+B u*C2 u
lemma C_hasDeriv (u:ℝ) : HasDerivAt C (C1 u) u := by
  convert! (((Real.hasDerivAt_cos (3*u)).comp u ((hasDerivAt_id u).const_mul 3)).div_const 5).const_add 1
    using 1 <;> dsimp [C,C1,id] <;> ring
lemma C1_hasDeriv (u:ℝ) : HasDerivAt C1 (C2 u) u := by
  convert! ((Real.hasDerivAt_sin (3*u)).comp u ((hasDerivAt_id u).const_mul 3)).const_mul (-(3/5:ℝ))
    using 1 <;> dsimp [C1,C2,id] <;> ring
lemma E_hasDeriv (u:ℝ) : HasDerivAt E (E1 u) u := by
  convert! (B_hasDeriv u).mul (C_hasDeriv u) using 1 <;> rfl
lemma E1_hasDeriv (u:ℝ) : HasDerivAt E1 (E2 u) u := by
  convert! ((B1_hasDeriv u).mul (C_hasDeriv u)).add ((B_hasDeriv u).mul (C1_hasDeriv u))
    using 1 <;> dsimp [E1,E2] <;> ring
lemma C_bounds (u:ℝ) : 4/5  ≤  C u ∧ C u  ≤  6/5 := by
  dsimp [C]
  constructor <;> linarith [Real.neg_one_le_cos (3*u),Real.cos_le_one (3*u)]
lemma C1_upper (u:ℝ) : C1 u  ≤  3/5 := by
  dsimp [C1]
  linarith [Real.neg_one_le_sin (3*u)]
lemma E_margin (u:ℝ) : B u/20  ≤  E u-E1 u := by
  have hC := C_bounds u
  have hB1 : B1 u  ≤  B u/8 := le_trans (le_abs_self _) (B1_bound u)
  have hBC := mul_le_mul_of_nonneg_left hC.1 (B_pos u).le
  have hB1C := mul_le_mul hB1 hC.2 (show 0 ≤ C u by linarith) (show 0 ≤ B u/8 from (div_pos (B_pos u) (by norm_num)).le)
  have hBC1 := mul_le_mul_of_nonneg_left (C1_upper u) (B_pos u).le
  dsimp [E,E1]
  nlinarith
lemma E_good (u:ℝ) : 0 ≤ E u-E1 u := by
  have h:=E_margin u
  linarith [B_pos u]
lemma E_bad : E Real.pi-E2 Real.pi<0 := by
  have hc : Real.cos (3*Real.pi)= -1 := by rw [Real.cos_three_mul];norm_num
  have hs : Real.sin (3*Real.pi)=0 := by rw [Real.sin_three_mul];norm_num
  dsimp [E,E2,C,C1,C2]
  rw [hc,hs]
  nlinarith [B_pos Real.pi,B2_pi_lower]

noncomputable def χ (u t:ℝ):ℂ := Complex.exp ((u*t:ℝ)*Complex.I)
noncomputable def TF (F:ℝ→ℂ) (u:ℝ):ℂ := ∫ t:ℝ,χ u t*F t
noncomputable def TR (F:ℝ→ℝ) (u:ℝ):ℂ := TF (fun t=>(F t:ℂ)) u
lemma TF_eq_fourier (F:ℝ→ℂ) (u:ℝ) : TF F u=𝓕 F (-u/(2*Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold TF χ
  apply integral_congr_ae
  filter_upwards [] with t
  have hp : -2*Real.pi*t*(-u/(2*Real.pi))=u*t := by
    field_simp [Real.pi_ne_zero] <;> ring
  rw [hp]
  rfl
lemma TF_convolution (F G:ℝ→ℂ) (hF:Integrable F) (hG:Integrable G) (u:ℝ) :
    TF (F ⋆[ContinuousLinearMap.mul ℂ ℂ] G) u=TF F u*TF G u := by
  rw [TF_eq_fourier,Real.fourier_mul_convolution_eq hF hG,
    ←TF_eq_fourier,←TF_eq_fourier]
lemma χ_neg (u t:ℝ) : χ u (-t)=conj (χ u t) := by
  unfold χ
  rw [←Complex.exp_conj]
  congr 1
  simp <;> push_cast <;> ring
lemma TR_reflect (h:ℝ→ℝ) (u:ℝ) : TR (fun t=>h (-t)) u=conj (TR h u) := by
  unfold TR TF
  rw [←integral_neg_eq_self (fun t:ℝ=>χ u t*(h (-t):ℂ)) volume]
  simp only [neg_neg]
  calc
    _ = ∫ t:ℝ,conj (χ u t*(h t:ℂ)) := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [χ_neg]
      simp
    _ = _ := integral_conj
noncomputable def fR (t:ℝ):ℝ := (Icc (0:ℝ) 1).indicator (fun t=>Real.exp (-10*t)) t
noncomputable def gR (t:ℝ):ℝ := fR (-t)
noncomputable def kR : ℝ→ℝ := fR ⋆[ContinuousLinearMap.mul ℝ ℝ] gR
lemma fR_meas : Measurable fR := by
  exact (show Continuous (fun t:ℝ=>Real.exp (-10*t)) by fun_prop).measurable.indicator measurableSet_Icc
lemma gR_meas : Measurable gR := fR_meas.comp measurable_neg
lemma fR_int : Integrable fR := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact (show Continuous (fun t:ℝ=>Real.exp (-10*t)) by fun_prop).integrableOn_Icc
lemma gR_int : Integrable gR := fR_int.comp_neg
lemma fR_compact : HasCompactSupport fR := by
  apply HasCompactSupport.intro (K:=Icc (0:ℝ) 1) isCompact_Icc
  intro t ht
  simp [fR,ht]
lemma gR_compact : HasCompactSupport gR := by
  apply HasCompactSupport.intro (K:=Icc (-1:ℝ) 0) isCompact_Icc
  intro t ht
  have hn : -t∉Icc (0:ℝ) 1 := by
    intro h
    apply ht
    constructor <;> linarith [h.1,h.2]
  simp [gR,fR,hn]
lemma kR_compact : HasCompactSupport kR :=
  fR_compact.convolution (ContinuousLinearMap.mul ℝ ℝ) gR_compact
lemma fR_bound (t:ℝ) : |fR t| ≤ 1 := by
  by_cases ht:t∈Icc (0:ℝ) 1
  · simp only [fR,indicator_of_mem ht,Real.abs_exp]
    have h : -10*t ≤ 0 := by nlinarith [ht.1]
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr h
  · simp [fR,ht]
lemma gR_bound (t:ℝ) : |gR t| ≤ 1 := fR_bound (-t)
lemma fR_cont_at (x:ℝ) (hx0:x ≠ 0) (hx1:x ≠ 1) : ContinuousAt fR x := by
  have hc : ContinuousOn (fun t:ℝ=>Real.exp (-10*t)) (interior (Icc (0:ℝ) 1)) := by fun_prop
  have hf : x∉frontier (Icc (0:ℝ) 1) := by
    rw [frontier_Icc (by norm_num : (0:ℝ) ≤ 1)]
    simp [hx0,hx1]
  exact hc.continuousAt_indicator hf
lemma kR_cont : Continuous kR := by
  apply continuous_iff_continuousAt.mpr
  intro x0
  change ContinuousAt (fun x:ℝ=>∫ t:ℝ,fR t*gR (x-t)) x0
  have hm (x:ℝ) : AEStronglyMeasurable (fun t:ℝ=>fR t*gR (x-t)) volume := by
    exact fR_int.aestronglyMeasurable.convolution_integrand_snd'
      (ContinuousLinearMap.mul ℝ ℝ) gR_meas.aestronglyMeasurable
  have hb (x t:ℝ) : ‖fR t*gR (x-t)‖ ≤ ‖fR t‖ := by
    rw [norm_mul]
    have hg : ‖gR (x-t)‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using gR_bound (x-t)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hg (norm_nonneg (fR t))
  apply continuousAt_of_dominated
    (Eventually.of_forall hm) (Eventually.of_forall (fun x=>ae_of_all _ (hb x))) fR_int.norm
  have h0 : ∀ᵐ t:ℝ∂volume,t ≠ x0 := ae_iff.mpr (by simp)
  have h1 : ∀ᵐ t:ℝ∂volume,t ≠ x0+1 := ae_iff.mpr (by simp)
  filter_upwards [h0,h1] with t ht0 ht1
  have hc : ContinuousAt fR (t-x0) := fR_cont_at _ (sub_ne_zero.mpr ht0) (by intro h;apply ht1;linarith)
  have hd : ContinuousAt (fun x:ℝ=>fR (t-x)) x0 :=
    hc.comp (continuousAt_const.sub continuousAt_id)
  convert! (continuousAt_const.mul hd : ContinuousAt (fun x:ℝ=>fR t*fR (t-x)) x0) using 1 <;>
    funext x <;> simp [gR,neg_sub,Pi.mul_apply]
lemma kR_int : Integrable kR := fR_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) gR_int
lemma TR_fR (u:ℝ) : TR fR u=
    (Complex.exp ((-10:ℂ)+(u:ℂ)*Complex.I)-1)/((-10:ℂ)+(u:ℂ)*Complex.I) := by
  let q:ℂ:=(-10:ℂ)+(u:ℂ)*Complex.I
  have hq:q ≠ 0 := by
    intro h
    have hh:=congrArg Complex.re h
    norm_num [q] at hh
  have hi : (fun t:ℝ=>χ u t*(fR t:ℂ))=
      (Icc (0:ℝ) 1).indicator (fun t=>Complex.exp (q*t)) := by
    funext t
    by_cases ht:t∈Icc (0:ℝ) 1
    · rw [indicator_of_mem ht]
      simp only [fR,indicator_of_mem ht,χ]
      rw [Complex.ofReal_exp,←Complex.exp_add]
      congr 1
      dsimp [q]
      push_cast
      ring
    · simp [fR,ht]
  unfold TR TF
  rw [hi,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simpa using (integral_exp_mul_complex (a:=0) (b:=1) hq)
lemma lift_convolution : (fun t=>(kR t:ℂ))=
    (fun t=>(fR t:ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun t=>(gR t:ℂ)) := by
  funext t
  change ((∫ s:ℝ,fR s*gR (t-s):ℝ):ℂ)=∫ s:ℝ,(fR s:ℂ)*(gR (t-s):ℂ)
  simp_rw [←Complex.ofReal_mul]
  rw [integral_complex_ofReal]
lemma TR_kR (u:ℝ) : TR kR u=(B u:ℂ) := by
  have heq : TR kR u=TR fR u*TR gR u := by
    unfold TR
    rw [lift_convolution]
    convert! TF_convolution (fun t=>(fR t:ℂ)) (fun t=>(gR t:ℂ)) fR_int.ofReal gR_int.ofReal u using 1
  have hg : TR gR u=conj (TR fR u) := TR_reflect fR u
  rw [hg,Complex.mul_conj,TR_fR] at heq
  rw [heq]
  apply congrArg Complex.ofReal
  let q:ℂ:=(-10:ℂ)+(u:ℂ)*Complex.I
  have hD : Complex.normSq q=D u := by
    norm_num [q,Complex.normSq_apply,D] <;> ring
  have he : Complex.normSq (Complex.exp q)=r^2 := by
    rw [Complex.normSq_eq_norm_sq,Complex.norm_exp]
    simp [q,r]
  have hr : (Complex.exp q).re=r*Real.cos u := by
    rw [Complex.exp_re]
    simp [q,r]
  change Complex.normSq ((Complex.exp q-1)/q)=B u
  rw [Complex.normSq_div,Complex.normSq_sub,he,hD]
  simp only [map_one,mul_one,hr]
  dsimp [B,N]
  ring


lemma χ_norm (u t:ℝ) : ‖χ u t‖=1 := by simp [χ,Complex.norm_exp]
lemma χ_cont (u:ℝ) : Continuous (χ u) := by unfold χ;fun_prop
lemma TF_int {F:ℝ→ℂ} (hF:Integrable F) (u:ℝ) : Integrable (fun t:ℝ=>χ u t*F t) := by
  apply hF.mono ((χ_cont u).aestronglyMeasurable.mul hF.aestronglyMeasurable)
  filter_upwards [] with t
  simpa only [Pi.mul_apply,norm_mul,χ_norm,one_mul] using (le_rfl : ‖F t‖ ≤ ‖F t‖)
lemma TF_const_mul (F:ℝ→ℂ) (a:ℂ) (u:ℝ) : TF (fun t=>a*F t) u=a*TF F u := by
  unfold TF
  rw [←integral_const_mul]
  congr 1
  funext t
  ring
lemma TF_add (F G:ℝ→ℂ) (hF:Integrable F) (hG:Integrable G) (u:ℝ) :
    TF (fun t=>F t+G t) u=TF F u+TF G u := by
  unfold TF
  simp_rw [mul_add]
  exact integral_add (TF_int hF u) (TF_int hG u)
lemma TF_sub (F G:ℝ→ℂ) (hF:Integrable F) (hG:Integrable G) (u:ℝ) :
    TF (fun t=>F t-G t) u=TF F u-TF G u := by
  unfold TF
  simp_rw [mul_sub]
  exact integral_sub (TF_int hF u) (TF_int hG u)
lemma χ_add (u t a:ℝ) : χ u (t+a)=χ u a*χ u t := by
  unfold χ
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
lemma TF_shift (F:ℝ→ℂ) (a u:ℝ) : TF (fun t=>F (t-a)) u=χ u a*TF F u := by
  change (∫ t:ℝ,χ u t*F (t-a))=χ u a*(∫ t:ℝ,χ u t*F t)
  have hi:=integral_add_right_eq_self (fun t:ℝ=>χ u t*F (t-a)) a (μ:=volume)
  calc
    _ = ∫ t:ℝ,χ u (t+a)*F t := by simpa only [add_sub_cancel_right] using hi.symm
    _ = _ := by
      simp_rw [χ_add,mul_assoc]
      rw [integral_const_mul]
lemma TF_hasDeriv {F:ℝ→ℂ} (hF:Integrable F)
    (hm:Integrable (fun t:ℝ=>(t:ℂ)*F t)) (u:ℝ) :
    HasDerivAt (TF F) (Complex.I*TF (fun t:ℝ=>(t:ℂ)*F t) u) u := by
  have hmr : Integrable (fun t:ℝ=>t • F t) := by simpa only [Complex.real_smul] using hm
  have hscale : HasDerivAt (fun v:ℝ=>-v/(2*Real.pi)) (-1/(2*Real.pi)) u := by
    convert! (hasDerivAt_id u).neg.div_const (2*Real.pi) using 1 <;> dsimp [id] <;> ring
  have hd := (Real.hasDerivAt_fourier hF hmr (-u/(2*Real.pi))).scomp (x:=u) hscale
  have hw : 𝓕 (fun t:ℝ=>(-2*Real.pi*Complex.I*t) • F t) (-u/(2*Real.pi))=
      (((-2*Real.pi:ℝ):ℂ)*Complex.I)*TF (fun t:ℝ=>(t:ℂ)*F t) u := by
    calc
      _ = TF (fun t:ℝ=>(-2*Real.pi*Complex.I*t) • F t) u := (TF_eq_fourier _ u).symm
      _ = _ := by
        have hfun : (fun t:ℝ=>(-2*Real.pi*Complex.I*t) • F t)=
            (fun t:ℝ=>((( -2*Real.pi:ℝ):ℂ)*Complex.I)*((t:ℂ)*F t)) := by
          funext t
          simp only [smul_eq_mul]
          push_cast
          ring
        rw [hfun]
        exact TF_const_mul (fun t:ℝ=>(t:ℂ)*F t) (((-2*Real.pi:ℝ):ℂ)*Complex.I) u
  convert! hd using 1
  · funext v
    exact TF_eq_fourier F v
  · rw [hw]
    simp only [Complex.real_smul]
    push_cast
    field_simp [Real.pi_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring
lemma lift_deriv {e:ℝ→ℝ} {v u:ℝ} (h:HasDerivAt e v u) :
    HasDerivAt (fun x=>(e x:ℂ)) (v:ℂ) u := by
  convert! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x:=u) h using 1 <;> rfl
lemma weighted_int (h:ℝ→ℝ) (hc:Continuous h) (hs:HasCompactSupport h)
    (P:ℝ→ℂ) (hP:Continuous P) : Integrable (fun t:ℝ=>P t*(h t:ℂ)) := by
  have hcont : Continuous (fun t:ℝ=>P t*(h t:ℂ)) := by fun_prop
  have hsupp : HasCompactSupport (fun t:ℝ=>P t*(h t:ℂ)) := by
    apply HasCompactSupport.intro hs.isCompact
    intro t ht
    have h0:h t=0 := image_eq_zero_of_notMem_tsupport ht
    simp [h0]
  exact hcont.integrable_of_hasCompactSupport hsupp



def Good (F:ℝ→ℂ) : Prop := ∀ u:ℝ,∃ q:ℝ,0 ≤ q ∧ TF F u=(q:ℂ)
lemma build_witness (h e e1 e2:ℝ→ℝ) (u0:ℝ) (hc:Continuous h) (hs:HasCompactSupport h)
    (he:∀ u:ℝ,TR h u=(e u:ℂ))
    (hd:∀ u:ℝ,HasDerivAt e (e1 u) u) (hd1:∀ u:ℝ,HasDerivAt e1 (e2 u) u)
    (hpos:∀ u:ℝ,0 ≤ e u-e1 u) (hneg:e u0-e2 u0<0) :
    ∃ F:ℝ→ℂ,Continuous F ∧ HasCompactSupport F ∧ Good F ∧
      (∀ t:ℝ,∃ q:ℝ,F t*(1+Complex.I*(t:ℂ))=(q:ℂ)) ∧
      ¬Good (fun t:ℝ=>F t*(1+Complex.I*(t:ℂ))) := by
  let hC:ℝ→ℂ:=fun t=>(h t:ℂ)
  let M:ℝ→ℂ:=fun t=>(t:ℂ)*hC t
  let M2:ℝ→ℂ:=fun t=>(t:ℂ)^2*hC t
  have he0 (u:ℝ) : TF hC u=(e u:ℂ) := he u
  have hH:Integrable hC := by
    simpa only [one_mul] using weighted_int h hc hs (fun _=>1) continuous_const
  have hM:Integrable M := weighted_int h hc hs (fun t:ℝ=>(t:ℂ)) (by fun_prop)
  have hM2:Integrable M2 := weighted_int h hc hs (fun t:ℝ=>(t:ℂ)^2) (by fun_prop)
  have hM2eq:(fun t:ℝ=>(t:ℂ)*M t)=M2 := by funext t;dsimp [M,M2];ring
  have hI (u:ℝ) : Complex.I*TF M u=(e1 u:ℂ) := by
    have ha:HasDerivAt (TF hC) (e1 u:ℂ) u :=
      (lift_deriv (hd u)).congr_of_eventuallyEq (Eventually.of_forall he0)
    exact (TF_hasDeriv hH hM u).unique ha
  have hMfreq (u:ℝ) : TF M u= -Complex.I*(e1 u:ℂ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hI]
    simp [←mul_assoc,Complex.I_mul_I]
  have hM2freq (u:ℝ) : TF M2 u= -(e2 u:ℂ) := by
    have hMM:Integrable (fun t:ℝ=>(t:ℂ)*M t) := by rw [hM2eq];exact hM2
    have ha:=TF_hasDeriv hM hMM u
    have hb:HasDerivAt (TF M) (-Complex.I*(e2 u:ℂ)) u :=
      ((lift_deriv (hd1 u)).const_mul (-Complex.I)).congr_of_eventuallyEq
        (Eventually.of_forall hMfreq)
    have hh:=ha.unique hb
    rw [hM2eq] at hh
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hh]
    ring
  let F:ℝ→ℂ:=fun t=>hC t*(1-Complex.I*(t:ℂ))
  have hFexpr:F=(fun t=>hC t-Complex.I*M t) := by funext t;dsimp [F,M];ring
  have hFfreq (u:ℝ) : TF F u=((e u-e1 u:ℝ):ℂ) := by
    rw [hFexpr,TF_sub _ _ hH (hM.const_mul Complex.I),TF_const_mul,he0,hI]
    push_cast
    rfl
  have hprod (t:ℝ) : F t*(1+Complex.I*(t:ℂ))=((h t*(1+t^2):ℝ):ℂ) := by
    dsimp [F,hC]
    push_cast
    ring_nf <;> simp [Complex.I_sq] <;> ring
  have hGexpr:(fun t:ℝ=>F t*(1+Complex.I*(t:ℂ)))=(fun t=>hC t+M2 t) := by
    funext t
    rw [hprod]
    dsimp [hC,M2]
    push_cast
    ring
  have hGfreq (u:ℝ) : TF (fun t:ℝ=>F t*(1+Complex.I*(t:ℂ))) u=((e u-e2 u:ℝ):ℂ) := by
    rw [hGexpr,TF_add _ _ hH hM2,he0,hM2freq]
    push_cast
    ring
  have hFcont:Continuous F := by dsimp [F,hC];fun_prop
  have hFsupp:HasCompactSupport F := by
    apply HasCompactSupport.intro hs.isCompact
    intro t ht
    have h0:h t=0 := image_eq_zero_of_notMem_tsupport ht
    simp [F,hC,h0]
  refine ⟨F,hFcont,hFsupp,?_,?_,?_⟩
  · intro u
    exact ⟨e u-e1 u,hpos u,hFfreq u⟩
  · intro t
    exact ⟨h t*(1+t^2),hprod t⟩
  · intro hgood
    obtain ⟨q,hq,hval⟩:=hgood u0
    rw [hGfreq] at hval
    have hr:=congrArg Complex.re hval
    simp only [Complex.ofReal_re] at hr
    linarith


lemma TR_add (f g:ℝ→ℝ) (hf:Integrable f) (hg:Integrable g) (u:ℝ) :
    TR (fun t=>f t+g t) u=TR f u+TR g u := by
  simpa only [TR,Complex.ofReal_add] using
    TF_add (fun t=>(f t:ℂ)) (fun t=>(g t:ℂ)) hf.ofReal hg.ofReal u
lemma TR_const_mul (f:ℝ→ℝ) (a u:ℝ) : TR (fun t=>a*f t) u=(a:ℂ)*TR f u := by
  simpa only [TR,Complex.ofReal_mul] using TF_const_mul (fun t=>(f t:ℂ)) (a:ℂ) u
lemma TR_shift (f:ℝ→ℝ) (a u:ℝ) : TR (fun t=>f (t-a)) u=χ u a*TR f u :=
  TF_shift (fun t=>(f t:ℂ)) a u
lemma shift_compact (a:ℝ) : HasCompactSupport (fun t=>kR (t-a)) := by
  simpa only [Function.comp_def,Homeomorph.coe_subRight] using
    kR_compact.comp_homeomorph (Homeomorph.subRight a)
lemma shift_int (a:ℝ) : Integrable (fun t=>kR (t-a)) := by
  have hk:Continuous kR:=kR_cont
  have hc:Continuous (fun t:ℝ=>kR (t-a)) := by fun_prop
  exact hc.integrable_of_hasCompactSupport (shift_compact a)
noncomputable def H (t:ℝ):ℝ := kR t+(1/10:ℝ)*(kR (t-3)+kR (t-(-3)))
lemma H_cont : Continuous H := by
  unfold H
  have hk:Continuous kR:=kR_cont
  fun_prop
lemma H_compact : HasCompactSupport H := by
  have hsum:HasCompactSupport (fun t=>kR (t-3)+kR (t-(-3))) :=
    (shift_compact 3).add (shift_compact (-3))
  have hscale:HasCompactSupport (fun t=>(1/10:ℝ)*(kR (t-3)+kR (t-(-3)))) :=
    hsum.mul_left (f:=fun _:ℝ=>(1/10:ℝ))
  exact kR_compact.add hscale
lemma TR_H (u:ℝ) : TR H u=(E u:ℂ) := by
  have hi:Integrable (fun t:ℝ=>(1/10:ℝ)*(kR (t-3)+kR (t-(-3)))) :=
    ((shift_int 3).add (shift_int (-3))).const_mul (1/10:ℝ)
  have heq : TR H u=TR kR u+(1/10:ℂ)*
      (TR (fun t=>kR (t-3)) u+TR (fun t=>kR (t-(-3))) u) := by
    unfold H
    rw [TR_add _ _ kR_int hi,TR_const_mul,
      TR_add _ _ (shift_int 3) (shift_int (-3))]
    norm_num
  rw [TR_shift kR 3 u,TR_shift kR (-3) u] at heq
  simp only [TR_kR] at heq
  have hp:χ u 3+χ u (-3)=((2*Real.cos (3*u):ℝ):ℂ) := by
    rw [χ_neg,Complex.add_conj]
    simp [χ,Complex.exp_re,mul_comm]
  rw [heq]
  calc
    _ = (1+(1/10:ℂ)*(χ u 3+χ u (-3)))*(B u:ℂ) := by ring
    _ = _ := by
      rw [hp]
      dsimp [E,C]
      push_cast
      ring
lemma whole : ∃ F:ℝ→ℂ,Continuous F ∧ HasCompactSupport F ∧ Good F ∧
    (∀ t:ℝ,∃ q:ℝ,F t*(1+Complex.I*(t:ℂ))=(q:ℂ)) ∧
    ¬Good (fun t:ℝ=>F t*(1+Complex.I*(t:ℂ))) :=
  build_witness H E E1 E2 Real.pi H_cont H_compact TR_H E_hasDeriv E1_hasDeriv E_good E_bad

end Helfgott

theorem OMA.solution : type_of% @OMA.S_mo_483839.main := by
  exact Helfgott.whole
