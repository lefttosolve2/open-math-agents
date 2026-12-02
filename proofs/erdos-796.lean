import OMAStatements.S_erdos_796
import Mathlib
section S0
namespace MeasureTheory
variable {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E]
variable {μ:Measure α} {s:Set α}
end MeasureTheory
end S0
section S1
namespace Complex
lemma rP (x:ℝ):HasDerivAt ofReal 1 x:=
  HasDerivAt.ofReal_comp <| hasDerivAt_id x
lemma mz (x:ℝ):DifferentiableAt ℝ ofReal x:=
  (rP x).differentiableAt
end Complex
lemma DifferentiableAt.comp_ofReal {e:ℂ → ℂ} {z:ℝ} (hf:DifferentiableAt ℂ e z):
    DifferentiableAt ℝ (fun x:ℝ ↦ e x) z:=
  hf.hasDerivAt.comp_ofReal.differentiableAt
lemma deriv.comp_ofReal {e:ℂ → ℂ} {z:ℝ} (hf:DifferentiableAt ℂ e z):
    deriv (fun x:ℝ ↦ e x) z = deriv e z:=
  hf.hasDerivAt.comp_ofReal.deriv
lemma DifferentiableAt.ofReal_comp {z:ℝ} {f:ℝ → ℝ} (hf:DifferentiableAt ℝ f z):
    DifferentiableAt ℝ (fun (y:ℝ) ↦ (f y:ℂ)) z:=
  hf.hasDerivAt.ofReal_comp.differentiableAt
open Complex ContinuousLinearMap in
lemma HasDerivAt.of_hasDerivAt_ofReal_comp {z:ℝ} {f:ℝ → ℝ} {u:ℂ}
    (hf:HasDerivAt (fun y ↦ (f y:ℂ)) u z):
    ∃ u':ℝ,u = u' ∧ HasDerivAt f u' z:= by
  lift u to ℝ
  · have H:= (imCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt.deriv
    simp only [Function.comp_def,imCLM_apply,ofReal_im,deriv_const] at H
    rwa [eq_comm,comp_apply,imCLM_apply,toSpanSingleton_apply_one] at H
  refine ⟨u,rfl,?_⟩
  convert! (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt
  rw [comp_apply,toSpanSingleton_apply_one,reCLM_apply,ofReal_re]
lemma DifferentiableAt.ofReal_comp_iff {z:ℝ} {f:ℝ → ℝ}:
    DifferentiableAt ℝ (fun (y:ℝ) ↦ (f y:ℂ)) z ↔ DifferentiableAt ℝ f z:= by
  refine ⟨fun H ↦ ?_,ofReal_comp⟩
  obtain ⟨u,_,hu₂⟩:= H.hasDerivAt.of_hasDerivAt_ofReal_comp
  exact HasDerivAt.differentiableAt hu₂
lemma Differentiable.ofReal_comp_iff {f:ℝ → ℝ}:
    Differentiable ℝ (fun (y:ℝ) ↦ (f y:ℂ)) ↔ Differentiable ℝ f:=
  forall_congr' fun _ ↦ DifferentiableAt.ofReal_comp_iff
lemma deriv.ofReal_comp {z:ℝ} {f:ℝ → ℝ}:
    deriv (fun (y:ℝ) ↦ (f y:ℂ)) z = deriv f z:= by
  by_cases hf:DifferentiableAt ℝ f z
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have hf':= mt DifferentiableAt.ofReal_comp_iff.mp hf
    rw [deriv_zero_of_not_differentiableAt hf,deriv_zero_of_not_differentiableAt hf',
      Complex.ofReal_zero]
end S1
section S2
open scoped ContDiff
theorem MeasureTheory.setIntegral_integral_swap {α:Type*} {β:Type*} {E:Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ:MeasureTheory.Measure α}
    {ν:MeasureTheory.Measure β} [NormedAddCommGroup E]
    [MeasureTheory.SigmaFinite ν] [NormedSpace ℝ E] [MeasureTheory.SigmaFinite μ]
    (f:α → β → E) {s:Set α} {t:Set β}
    (hf:IntegrableOn (f.uncurry) (s ×ˢ t) (μ.prod ν)):
    (∫ (x:α) in s,∫ (y:β) in t,f x y ∂ν ∂μ)
      = ∫ (y:β) in t,∫ (x:α) in s,f x y ∂μ ∂ν:= by
  apply integral_integral_swap
  convert hf.integrable
  exact Measure.prod_restrict s t
open Complex Topology Filter Real MeasureTheory Set
variable {𝕂:Type*} [RCLike 𝕂]
lemma MeasureTheory.integral_comp_mul_right_I0i_haar
    (f:ℝ → 𝕂) {a:ℝ} (ha:0 < a):
    ∫ (y:ℝ) in Ioi 0,f (y * a) / y = ∫ (y:ℝ) in Ioi 0,f y / y:= by
  have:= integral_comp_mul_right_Ioi (fun y ↦ f y / y) 0 ha
  simp only [RCLike.ofReal_mul,zero_mul,eq_inv_smul_iff₀ (ne_of_gt ha)] at this
  rw [← integral_smul] at this
  rw [← this,setIntegral_congr_fun (by simp)]
  intro _ _
  simp only [RCLike.real_smul_eq_coe_mul]
  rw [mul_comm (a:𝕂),div_mul,mul_div_assoc,div_self ?_,mul_one]
  exact (RCLike.ofReal_ne_zero).mpr <| ne_of_gt ha
lemma MeasureTheory.integral_comp_mul_left_I0i_haar
    (f:ℝ → 𝕂) {a:ℝ} (ha:0 < a):
    ∫ (y:ℝ) in Ioi 0,f (a * y) / y = ∫ (y:ℝ) in Ioi 0,f y / y:= by
  convert integral_comp_mul_right_I0i_haar f ha using 5;ring
lemma MeasureTheory.integral_comp_rpow_I0i_haar_real (f:ℝ → ℝ) {p:ℝ} (hp:p ≠ 0):
    ∫ (y:ℝ) in Ioi 0,|p| * f (y ^ p) / y = ∫ (y:ℝ) in Ioi 0,f y / y:= by
  rw [← integral_comp_rpow_Ioi (fun y ↦ f y / y) hp,setIntegral_congr_fun (by simp)]
  intro y hy
  have ypos:0 < y:= mem_Ioi.mp hy
  simp only [rpow_sub_one ypos.ne',smul_eq_mul]
  field_simp
lemma MeasureTheory.integral_comp_inv_I0i_haar (f:ℝ → 𝕂):
    ∫ (y:ℝ) in Ioi 0,f (1 / y) / y = ∫ (y:ℝ) in Ioi 0,f y / y:= by
  have:= integral_comp_rpow_Ioi (fun y ↦ f y / y) (p:= -1) (by simp)
  rw [← this,setIntegral_congr_fun (by simp)]
  intro y hy
  have:(y:𝕂) ≠ 0:= (RCLike.ofReal_ne_zero).mpr <| LT.lt.ne' hy
  simp only [abs_neg,abs_one,rpow_neg_one,map_inv₀,div_inv_eq_mul,
    RCLike.real_smul_eq_coe_mul,RCLike.algebraMap_eq_ofReal]
  ring_nf
  simp [field]
lemma MeasureTheory.integral_comp_div_I0i_haar
    (f:ℝ → 𝕂) {a:ℝ} (ha:0 < a):
    ∫ (y:ℝ) in Ioi 0,f (a / y) / y = ∫ (y:ℝ) in Ioi 0,f y / y:= by
  calc
    _ = ∫ (y:ℝ) in Ioi 0,f (a * y) / y:= ?_
    _ = _:= integral_comp_mul_left_I0i_haar f ha
  convert (integral_comp_inv_I0i_haar fun y ↦ f (a * (1 / y))).symm using 4
  · rw [mul_one_div]
  · rw [one_div_one_div]
lemma Function.support_abs {α:Type*} (f:α → 𝕂):
    (fun x ↦ ‖f x‖).support = f.support:= by
  simp only [support,ne_eq];simp_rw [norm_ne_zero_iff]
@[simp]
lemma Function.support_ofReal {f:ℝ → ℝ}:
    (fun x ↦ ((f x):ℂ)).support = f.support:= by
  apply Function.support_comp_eq (g:= ofReal);simp
lemma Function.support_mul_subset_of_subset {s:Set ℝ} {f g:ℝ → 𝕂}
    (fSupp:f.support ⊆ s):(f * g).support ⊆ s:= by
  simp_rw [support_mul',inter_subset,subset_union_of_subset_right fSupp]
lemma Function.support_deriv_subset_Icc {a b:ℝ} {f:ℝ → 𝕂}
    (fSupp:f.support ⊆ Set.Icc a b):
    (deriv f).support ⊆ Set.Icc a b:= by
    have:= support_deriv_subset (f:= fun x ↦ f x)
    dsimp [tsupport] at this
    have:= subset_trans this <| closure_mono fSupp
    rwa [closure_Icc] at this
lemma SetIntegral.integral_eq_integral_inter_of_support_subset {μ:Measure ℝ}
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t:Set ℝ} {f:ℝ → E} (h:f.support ⊆ t) (ht:MeasurableSet t):
    ∫ x in s,f x ∂μ = ∫ x in s ∩ t,f x ∂μ:= by
  rw [← setIntegral_indicator ht,indicator_eq_self.2 h]
lemma SetIntegral.integral_eq_integral_inter_of_support_subset_Icc {a b} {μ:Measure ℝ}
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s:Set ℝ} {f:ℝ → E} (h:f.support ⊆ Icc a b) (hs:Icc a b ⊆ s):
    ∫ x in s,f x ∂μ = ∫ x in Icc a b,f x ∂μ:= by
  rw [SetIntegral.integral_eq_integral_inter_of_support_subset h measurableSet_Icc,
      inter_eq_self_of_subset_right hs]
lemma intervalIntegral.norm_integral_le_of_norm_le_const' {a b C:ℝ}
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f:ℝ → E} (hab:a ≤ b) (h:∀ x ∈ (Icc a b),‖f x‖ ≤ C):
    ‖∫ x in a..b,f x‖ ≤ C * |b - a|:= by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact fun x hx ↦ h x <| mem_Icc_of_Ioc <| uIoc_of_le hab ▸ hx
lemma Filter.TendstoAtZero_of_support_in_Icc {a b:ℝ} (f:ℝ → 𝕂) (ha:0 < a)
    (fSupp:f.support ⊆ Set.Icc a b):
    Tendsto f (𝓝[>]0) (𝓝 0):= by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioo_mem_nhdsGT ha] with c hc;replace hc:= (mem_Ioo.mp hc).2
  have h:c ∉ Icc a b:= fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h;simp
lemma Filter.TendstoAtTop_of_support_in_Icc {a b:ℝ} (f:ℝ → 𝕂)
    (fSupp:f.support ⊆ Set.Icc a b):
    Tendsto f atTop (𝓝 0):= by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioi_mem_atTop b] with c hc;rw [mem_Ioi] at hc
  have h:c ∉ Icc a b:= fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h;simp
lemma Filter.BigO_zero_atZero_of_support_in_Icc {a b:ℝ} (f:ℝ → 𝕂) (ha:0 < a)
    (fSupp:f.support ⊆ Set.Icc a b):
    f =O[𝓝[>] 0] fun _ ↦ (0:ℝ):= by
  refine Eventually.isBigO ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith:(0:ℝ) < a)] with c hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h,(mem_Ioo.mp hc).2]
lemma Filter.BigO_zero_atTop_of_support_in_Icc {a b:ℝ} (f:ℝ → 𝕂)
    (fSupp:f.support ⊆ Set.Icc a b):
    f =O[atTop] fun _ ↦ (0:ℝ):= by
  refine Eventually.isBigO ?_
  filter_upwards [Ioi_mem_atTop b] with c hc;replace hc:= mem_Ioi.mp hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h]
lemma deriv.yt {f:ℝ → ℝ}:
    deriv (fun x:ℝ ↦ (f x:ℂ)) = (fun x ↦ ((deriv f) x:ℂ)):=
  funext fun _ ↦ deriv.ofReal_comp
lemma vK (f g:ℝ → ℂ)
    (fDiff:DifferentiableOn ℝ f (Ioi 0))
    (gDiff:DifferentiableOn ℝ g (Ioi 0))
    (fDerivgInt:IntegrableOn (f * deriv g) (Ioi 0))
    (gDerivfInt:IntegrableOn (deriv f * g) (Ioi 0))
    (lim_at_zero:Tendsto (f * g) (𝓝[>] 0) (𝓝 0))
    (lim_at_inf:Tendsto (f * g) atTop (𝓝 0)):
    ∫ x in Ioi 0,f x * deriv g x = -∫ x in Ioi 0,deriv f x * g x:= by
  simpa using integral_Ioi_mul_deriv_eq_deriv_mul
    (fun x hx ↦ fDiff.hasDerivAt (Ioi_mem_nhds hx))
    (fun x hx ↦ gDiff.hasDerivAt (Ioi_mem_nhds hx))
    fDerivgInt gDerivfInt lim_at_zero lim_at_inf
lemma lb {a b:ℝ} (f g:ℝ → ℂ) (ha:0 < a)
    (h:a ≤ b)
    (fSupp:f.support ⊆ Set.Icc a b)
    (fDiff:DifferentiableOn ℝ f (Ioi 0))
    (gDiff:DifferentiableOn ℝ g (Ioi 0))
    (fderivCont:ContinuousOn (deriv f) (Ioi 0))
    (gderivCont:ContinuousOn (deriv g) (Ioi 0)):
    ∫ x in Ioi 0,f x * deriv g x = -∫ x in Ioi 0,deriv f x * g x:= by
  have Icc_sub:Icc a b ⊆ Ioi 0:= (Icc_subset_Ioi_iff h).mpr ha
  have fderivSupp:= Function.support_deriv_subset_Icc fSupp
  have fgSupp:(f * g).support ⊆ Icc a b:= Function.support_mul_subset_of_subset fSupp
  have fDerivgInt:IntegrableOn (f * deriv g) (Ioi 0):= by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fSupp).mp
    exact fDiff.continuousOn.mono Icc_sub |>.mul (gderivCont.mono Icc_sub) |>.integrableOn_Icc
  have gDerivfInt:IntegrableOn (deriv f * g) (Ioi 0):= by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fderivSupp).mp
    exact fderivCont.mono Icc_sub |>.mul (gDiff.continuousOn.mono Icc_sub) |>.integrableOn_Icc
  have lim_at_zero:Tendsto (f * g) (𝓝[>]0) (𝓝 0):=
    TendstoAtZero_of_support_in_Icc (f * g) ha fgSupp
  have lim_at_inf:Tendsto (f * g) atTop (𝓝 0):= TendstoAtTop_of_support_in_Icc (f * g) fgSupp
  apply vK f g fDiff gDiff fDerivgInt gDerivfInt lim_at_zero lim_at_inf
noncomputable def ba (f g:ℝ → 𝕂) (x:ℝ):𝕂:=
  ∫ y in Ioi 0,f y * g (x / y) / y
lemma d7 (f g:ℝ → 𝕂) {x:ℝ} (xpos:0 < x):
    ba f g x = ba g f x:= by
  unfold ba
  calc
    _ = ∫ y in Ioi 0,f (y * x) * g (1 / y) / y:= ?_
    _ = _:= ?_
  · rw [← integral_comp_mul_right_I0i_haar (fun y ↦ f y * g (x / y)) xpos]
    simp [div_mul_cancel_right₀ <| ne_of_gt xpos]
  · convert (integral_comp_inv_I0i_haar fun y ↦ f (y * x) * g (1 / y)).symm using 3
    rw [one_div_one_div,mul_comm,mul_comm_div,one_mul]
open Pointwise in
open Pointwise in
lemma qJ (f g:ℝ → ℂ) (s:ℂ)
    (hf:IntegrableOn (fun x y ↦ f y * g (x / y) / (y:ℂ) * (x:ℂ) ^ (s - 1)).uncurry
      (Ioi 0 ×ˢ Ioi 0)):
    mellin (ba f g) s = mellin f s * mellin g s:= by
  dsimp [mellin,ba]
  set f₁:ℝ × ℝ → ℂ:=
    fun ⟨x,y⟩ ↦ f y * g (x / y) / (y:ℂ) * (x:ℂ) ^ (s - 1)
  calc
    _ = ∫ (x:ℝ) in Ioi 0,∫ (y:ℝ) in Ioi 0,f₁ (x,y):= ?_
    _ = ∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,f₁ (x,y):=
        setIntegral_integral_swap _ hf
    _ = ∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,
        f y * g (x / y) / ↑y * ↑x ^ (s - 1):= rfl
    _ = ∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,
        f y * g (x * y / y) / ↑y * ↑(x * y) ^ (s - 1) * y:= ?_
    _ = ∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * (g x * ↑x ^ (s - 1)):= ?_
    _ = ∫ (y:ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * ∫ (x:ℝ) in Ioi 0,g x * ↑x ^ (s - 1):= ?_
    _ = _:= integral_mul_const _ _
  <;> try (rw [setIntegral_congr_fun (by simp)];intro y hy;simp only [ofReal_mul])
  · simp only [integral_mul_const,f₁,mul_comm]
  · simp only [integral_mul_const]
    have:= integral_comp_mul_right_Ioi
      (fun x ↦ f y * g (x / y) / (y:ℂ) * (x:ℂ) ^ (s - 1)) 0 hy
    have y_ne_zeroℂ:(y:ℂ) ≠ 0:= slitPlane_ne_zero (Or.inl hy)
    field_simp at this ⊢
    simp only [ofReal_mul,one_div,mul_zero,real_smul,ofReal_inv,field] at this ⊢
    rw [← this]
    field_simp
    congr with x
    ring_nf
  · rw [setIntegral_congr_fun (by simp)]
    intro x hx
    have y_ne_zeroℝ:y ≠ 0:= ne_of_gt (mem_Ioi.mp hy)
    have y_ne_zeroℂ:(y:ℂ) ≠ 0:= by exact_mod_cast y_ne_zeroℝ
    field_simp
    rw [mul_cpow_ofReal_nonneg hy.le hx.le]
    ring
  · apply integral_const_mul
  · congr <;> ext <;> ring
lemma xe {ν:ℝ → ℝ} (diffν:ContDiff ℝ 1 ν)
    (suppν:ν.support ⊆ Set.Icc (1 / 2) 2)
    {s:ℂ} (hs:s ≠ 0):
    ∫ (x:ℝ) in Ioi 0,(ν x) * (x:ℂ) ^ (s - 1) =
    - (1 / s) * ∫ (x:ℝ) in Ioi 0,(deriv ν x) * (x:ℂ) ^ s:= by
  let g (s:ℂ):= fun (x:ℝ) ↦ x ^ s / s
  have gderiv {s:ℂ} (hs:s ≠ 0) {x:ℝ} (hx:x ∈ Ioi 0):
      deriv (g s) x = x ^ (s - 1):= by
    have:= HasDerivAt.cpow_const (c:= s) (hasDerivAt_id (x:ℂ)) (Or.inl hx)
    simp_rw [mul_one,id_eq] at this
    rw [deriv_div_const,deriv.comp_ofReal (e:= fun x ↦ x ^ s)]
    · rw [this.deriv,mul_div_right_comm,div_self hs,one_mul]
    · apply hasDerivAt_deriv_iff.mp
      simp only [this.deriv,this]
  calc
    _ = ∫ (x:ℝ) in Ioi 0,↑(ν x) * deriv (@g s) x:= ?_
    _ = -∫ (x:ℝ) in Ioi 0,deriv (fun x ↦ ↑(ν x)) x * @g s x:= ?_
    _ = -∫ (x:ℝ) in Ioi 0,deriv ν x * @g s x:= ?_
    _ = -∫ (x:ℝ) in Ioi 0,deriv ν x * x ^ s / s:= by simp only [mul_div,g]
    _ = _:= ?_
  · rw [setIntegral_congr_fun (by simp)]
    intro _ hx
    simp only [gderiv hs hx]
  · apply lb (ν ·) (g s)
      (a:= 1 / 2) (b:= 2) (by norm_num) (by norm_num)
    · simpa only [Function.support_subset_iff,ne_eq,ofReal_eq_zero]
    · exact (Differentiable.ofReal_comp_iff.mpr
        (diffν.differentiable (by norm_num))).differentiableOn
    · refine DifferentiableOn.div_const ?_ s
      intro a ha
      refine DifferentiableAt.comp_ofReal (e:= fun x ↦ x ^ s) ?_ |>.differentiableWithinAt
      apply differentiableAt_fun_id.cpow (differentiableAt_const s) <| by exact Or.inl ha
    · simp only [deriv.yt]
      exact continuous_ofReal.comp (diffν.continuous_deriv (by norm_num)) |>.continuousOn
    · apply ContinuousOn.congr (f:= fun (x:ℝ) ↦ (x:ℂ) ^ (s - 1)) ?_
        fun x hx ↦ gderiv hs hx
      exact Continuous.continuousOn (by continuity) |>.cpow continuousOn_const (by simp)
  · congr;funext;congr
    apply (hasDerivAt_deriv_iff.mpr ?_).ofReal_comp.deriv
    exact diffν.contDiffAt.differentiableAt (by norm_num)
  · simp only [neg_mul,neg_inj]
    conv => lhs;rhs;intro;rw [← mul_one_div,mul_comm]
    rw [integral_const_mul]
lemma yL {ν:ℝ → ℝ} (diffν:ContDiff ℝ 1 ν)
    (suppν:ν.support ⊆ Set.Icc (1 / 2) 2):
    ∃ C > 0,∀ (σ₁:ℝ) (_:0 < σ₁) (s:ℂ) (_:σ₁ ≤ s.re) (_:s.re ≤ 2),
    ‖mellin (fun x ↦ (ν x:ℂ)) s‖ ≤ C * ‖s‖⁻¹:= by
  let f:= fun (x:ℝ) ↦ ‖deriv ν x‖
  have cont:ContinuousOn f (Icc (1 / 2) 2):=
    (Continuous.comp (by continuity) <| diffν.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨a,_,max⟩:= isCompact_Icc.exists_isMaxOn (f:= f) (by norm_num) cont
  let σ₂:ℝ:= 2
  let C:ℝ:= f a * 2 ^ σ₂ * (3 / 2)
  have mainBnd:∀ (σ₁:ℝ),0 < σ₁ → ∀ (s:ℂ),σ₁ ≤ s.re → s.re ≤ 2 →
      ‖mellin (fun x ↦ (ν x:ℂ)) s‖ ≤ C * ‖s‖⁻¹:= by
    intro σ₁ σ₁pos s hs₁ hs₂
    have s_ne_zero:s ≠ 0:= fun h ↦ by linarith [zero_re ▸ h ▸ hs₁]
    simp only [mellin,f,xe diffν suppν s_ne_zero,norm_mul,smul_eq_mul,mul_comm]
    gcongr
    · simp
    calc
      _ ≤ ∫ (x:ℝ) in Ioi 0,‖(deriv ν x * (x:ℂ) ^ s)‖:= ?_
      _ = ∫ (x:ℝ) in Icc (1 / 2) 2,‖(deriv ν x * (x:ℂ) ^ s)‖:= ?_
      _ ≤ ‖∫ (x:ℝ) in Icc (1 / 2) 2,‖(deriv ν x * (x:ℂ) ^ s)‖‖:=
          le_abs_self _
      _ ≤ _:= ?_
    · simp_rw [norm_integral_le_integral_norm]
    · apply SetIntegral.integral_eq_integral_inter_of_support_subset_Icc
      · simp only [Function.support_abs,Function.support_mul,Function.support_ofReal]
        apply subset_trans (by apply inter_subset_left) <| Function.support_deriv_subset_Icc suppν
      · exact (Icc_subset_Ioi_iff (by norm_num)).mpr (by norm_num)
    · have:= intervalIntegral.norm_integral_le_of_norm_le_const' (C:= f a * 2 ^ σ₂)
        (f:= fun x ↦ f x * ‖(x:ℂ) ^ s‖) (a:= (1 / 2:ℝ)) (b:= 2) (by norm_num) ?_
      · simp only [Real.norm_eq_abs,norm_real,norm_mul] at this ⊢
        rwa [(by norm_num:|(2:ℝ) - 1 / 2| = 3 / 2),
            intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc] at this
      · intro x hx;
        have f_bound:= isMaxOn_iff.mp max x hx
        have pow_bound:‖(x:ℂ) ^ s‖ ≤ 2 ^ σ₂:= by
          rw [norm_cpow_eq_rpow_re_of_pos (by linarith [mem_Icc.mp hx])]
          have xpos:0 ≤ x:= by linarith [(mem_Icc.mp hx).1]
          have h:= rpow_le_rpow xpos (mem_Icc.mp hx).2 (by linarith:0 ≤ s.re)
          exact le_trans h <| rpow_le_rpow_of_exponent_le (by norm_num) hs₂
        convert! mul_le_mul f_bound pow_bound (norm_nonneg _) ?_ using 1 <;> simp [f]
  have Cnonneg:0 ≤ C:= by
    have hh:= mainBnd 1 (by norm_num) ((3:ℂ) / 2) (by norm_num) (by norm_num)
    have hhh:0 ≤ ‖mellin (fun x ↦ (ν x:ℂ)) ((3:ℂ) / 2)‖:= by positivity
    have hhhh:0 < ‖(3:ℂ) / 2‖⁻¹:= by norm_num
    have:= hhh.trans hh
    exact (mul_nonneg_iff_of_pos_right hhhh).mp this
  by_cases CeqZero:C = 0
  · refine ⟨1,by linarith,?_⟩
    intro ε εpos s hs₁ hs₂
    have:= mainBnd ε εpos s hs₁ hs₂
    rw [CeqZero,zero_mul] at this
    have:0 ≤ 1 * ‖s‖⁻¹:= by positivity
    linarith
  · exact ⟨C,lt_of_le_of_ne Cnonneg fun a ↦ CeqZero (id (Eq.symm a)),mainBnd⟩
noncomputable def bO (ν:ℝ → ℝ) (ε:ℝ):ℝ → ℝ:=
  fun x ↦ ν (x ^ (1 / ε)) / ε
lemma xJ {ν:ℝ → ℝ} (mass_one:∫ x in Ioi 0,ν x / x = 1) {ε:ℝ}
    (εpos:0 < ε):∫ x in Ioi 0,((bO ν ε) x) / x = 1:=
  calc
    _ = ∫ (x:ℝ) in Ioi 0,(|1/ε| * x ^ (1 / ε - 1)) •
      ((fun z ↦ (ν z) / z) (x ^ (1 / ε))):= by
      apply setIntegral_congr_ae measurableSet_Ioi
      filter_upwards with x hx
      simp only [smul_eq_mul,abs_of_pos (one_div_pos.mpr εpos)]
      symm;calc
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε)) * x ^ (1 / ε - 1) * (1 / ε):= by ring
        _ = _:= by rw [rpow_sub hx,rpow_one]
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε) * x ^ (1 / ε) / x) * (1/ ε):= by ring
        _ = _:= by rw [div_mul_cancel₀ _ (ne_of_gt (rpow_pos_of_pos hx (1/ε)))]
        _ = (ν (x ^ (1 / ε)) / ε / x):= by ring
    _ = 1:= by
      rw [integral_comp_rpow_Ioi (fun z ↦ (ν z) / z),← mass_one]
      simp only [ne_eq,div_eq_zero_iff,one_ne_zero,εpos.ne',or_self,not_false_eq_true]
lemma ua {ν:ℝ → ℝ} {ε:ℝ} (εpos:0 < ε)
    (suppν:ν.support ⊆ Icc (1 / 2) 2):
    (fun x ↦ if x < 0 then 0 else bO ν ε x).support ⊆ Icc (2 ^ (-ε)) (2 ^ ε):= by
  unfold bO
  simp only [one_div,Function.support_subset_iff,ne_eq,ite_eq_left_iff,not_lt,div_eq_zero_iff,
    not_forall,exists_prop,mem_Icc,and_imp]
  intro x hx h;push Not at h
  have:= suppν <| Function.mem_support.mpr h.1
  simp only [one_div,mem_Icc] at this
  have hl:= (le_rpow_inv_iff_of_pos (by norm_num) hx εpos).mp this.1
  rw [inv_rpow (by norm_num) ε,← rpow_neg (by norm_num)] at hl
  refine ⟨hl,(rpow_inv_le_iff_of_pos ?_ (by norm_num) εpos).mp this.2⟩
  linarith [(by apply rpow_nonneg (by norm_num):0 ≤ (2:ℝ) ^ (-ε))]
lemma mr {ν:ℝ → ℝ} {ε x:ℝ} (εpos:0 < ε) (xnonneg:0 ≤ x)
    (suppν:ν.support ⊆ Icc (1 / 2) 2):
    bO ν ε x ≠ 0 → x ∈ Icc (2 ^ (-ε)) (2 ^ ε):= by
  intro h
  have:(fun x ↦ if x < 0 then 0 else bO ν ε x) x = bO ν ε x:= by
    simp [xnonneg]
  rw [← this] at h
  exact (Function.support_subset_iff.mp <| ua εpos suppν) _ h
lemma nv {ν:ℝ → ℝ} {ε x:ℝ} (εpos:0 < ε) (xnonneg:0 ≤ x)
    (suppν:ν.support ⊆ Icc (1 / 2) 2):
    x ∉ Icc (2 ^ (-ε)) (2 ^ ε) → bO ν ε x = 0:= by
  contrapose!;exact mr εpos xnonneg suppν
lemma ko {ν:ℝ → ℝ} {ε:ℝ} (εpos:0 < ε)
    (diffν:ContDiff ℝ 1 ν):Continuous (fun x ↦ bO ν ε x):= by
  apply diffν.continuous.comp (g:= ν) _ |>.div_const
  exact continuous_id.rpow_const fun _ ↦ Or.inr <| div_nonneg (by norm_num) εpos.le
lemma qM {ν:ℝ → ℝ} {ε:ℝ} (εpos:0 < ε)
    (diffν:ContDiff ℝ 1 ν):Continuous (fun x ↦ (bO ν ε x:ℂ)):=
  continuous_ofReal.comp <| ko εpos diffν
theorem qV (ν:ℝ → ℝ) {ε:ℝ} (εpos:ε > 0) (s:ℂ):
    mellin (fun x ↦ (bO ν ε x:ℂ)) s = mellin (fun x ↦ (ν x:ℂ)) (ε * s):= by
  unfold bO
  push_cast
  rw [mellin_div_const,mellin_comp_rpow (fun x ↦ (ν x:ℂ)),abs_of_nonneg (by positivity)]
  simp only [one_div,inv_inv,ofReal_inv,div_inv_eq_mul,real_smul]
  rw [mul_div_cancel_left₀ _ (ne_zero_of_re_pos εpos)]
  ring_nf
lemma qd {ν:ℝ → ℝ} (diffν:ContDiff ℝ 1 ν)
    (suppν:ν.support ⊆ Set.Icc (1 / 2) 2)
    (mass_one:∫ x in Set.Ioi 0,ν x / x = 1):
    (fun (ε:ℝ) ↦ (mellin (fun x ↦ (ν x:ℂ)) ε) - 1) =O[𝓝[>]0] id:= by
  have diff:DifferentiableWithinAt ℝ
      (fun (ε:ℝ) ↦ mellin (fun x ↦ (ν x:ℂ)) ε - 1) (Ioi 0) 0:= by
    apply DifferentiableAt.differentiableWithinAt
    simp only [(differentiableAt_const _).fun_sub_iff_left]
    refine DifferentiableAt.comp_ofReal ?_
    refine mellin_differentiableAt_of_isBigO_rpow (a:= 1) (b:= -1) ?_ ?_ (by simp) ?_ (by simp)
    · apply (Continuous.continuousOn ?_).locallyIntegrableOn (by simp)
      have:= diffν.continuous;continuity
    · apply Asymptotics.IsBigO.trans_le (g':= fun _ ↦ (0:ℝ)) ?_ (by simp)
      apply BigO_zero_atTop_of_support_in_Icc (a:= 1 / 2) (b:= 2)
      rwa [ν.support_ofReal]
    · apply Asymptotics.IsBigO.trans_le (g':= fun _ ↦ (0:ℝ)) ?_ (by simp)
      apply BigO_zero_atZero_of_support_in_Icc (a:= 1 / 2) (b:= 2) (ha:= (by norm_num))
      rwa [ν.support_ofReal]
  have:= ofReal_zero ▸ diff.isBigO_sub
  simp only [sub_sub_sub_cancel_right,sub_zero] at this
  convert! this using 1
  simp only [mellin,zero_sub,cpow_neg_one,smul_eq_mul]
  funext ε
  congr 1
  symm
  calc (∫ (t:ℝ) in Ioi 0,(↑t)⁻¹ * ↑(ν t):ℂ)
      = ∫ (t:ℝ) in Ioi 0,((ν t / t:ℝ):ℂ):=
        integral_congr_ae (Filter.Eventually.of_forall fun t => by push_cast;ring)
    _ = ((∫ t in Ioi 0,ν t / t:ℝ):ℂ):= integral_ofReal
    _ = 1:= by rw [mass_one,ofReal_one]
lemma zo (s:ℂ) (h:s.re > 0):
    mellin (fun x ↦ (if 0 < x ∧ x ≤ 1 then 1 else 0:ℂ)) s = 1 / s:= by
  have hf:(fun x:ℝ ↦ (if 0 < x ∧ x ≤ 1 then 1 else 0:ℂ)) =
      (Set.Ioc (0:ℝ) 1).indicator (fun _:ℝ => (1:ℂ)):= by
    ext x
    simp [Set.indicator]
  exact (congrArg (fun g => mellin g s) hf).trans (hasMellin_one_Ioc h).right
noncomputable def aT (ν:ℝ → ℝ) (ε:ℝ):ℝ → ℝ:=
  ba (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) (bO ν ε)
lemma kh {ε:ℝ} (εpos:0 < ε):
    (1 - 2 ^ (-ε)) / ε < Real.log 2:= by
  apply (div_lt_iff₀' εpos).mpr
  have:1 - 1 / (2:ℝ) ^ ε = ((2:ℝ) ^ ε - 1) / (2:ℝ) ^ ε:= by
    rw [sub_div,div_self (by positivity)]
  rw [← Real.log_rpow (by norm_num),rpow_neg (by norm_num),inv_eq_one_div (2 ^ ε),this]
  set c:= (2:ℝ) ^ ε
  have hc:1 < c:= by
    rw [← rpow_zero (2:ℝ)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num) εpos
  apply (div_lt_iff₀' (by positivity)).mpr <| lt_sub_iff_add_lt'.mp ?_
  let f:= (fun x ↦ x * Real.log x - x)
  rw [(by simp [f]:-1 = f 1),(by simp [f]:c * Real.log c - c = f c)]
  have mono:StrictMonoOn f <| Ici 1:= by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · apply continuousOn_id.mul (continuousOn_id.log ?_) |>.sub continuousOn_id
      intro x hx;simp only [mem_Ici] at hx;simp only [id_eq,ne_eq];linarith
    · intro x hx;simp only [nonempty_Iio,interior_Ici',mem_Ioi] at hx
      dsimp only [f]
      rw [deriv_fun_sub,deriv_fun_mul,Real.deriv_log,deriv_id'',one_mul,mul_inv_cancel₀]
      · simp [log_pos hx]
      · linarith
      · simp only [differentiableAt_fun_id]
      · simp only [differentiableAt_log_iff,ne_eq];linarith
      · exact differentiableAt_fun_id.mul <| differentiableAt_fun_id.log (by linarith)
      · simp only [differentiableAt_fun_id]
  exact mono (by rw [mem_Ici]) (mem_Ici.mpr <| le_of_lt hc) hc
lemma qb {x ε:ℝ} (hx:x ≤ 1 - Real.log 2 * ε) (εpos:0 < ε):
    x < 2 ^ (-ε):= by
  calc
    x ≤ 1 - Real.log 2 * ε:= hx
    _ < 2 ^ (-ε):= ?_
  rw [sub_lt_iff_lt_add,add_comm,← sub_lt_iff_lt_add]
  exact (div_lt_iff₀ εpos).mp <| kh εpos
lemma sM {ν:ℝ → ℝ} (suppν:ν.support ⊆ Icc (1 / 2) 2)
    (mass_one:∫ x in Ioi 0,ν x / x = 1):
    ∃ (c:ℝ),0 < c ∧ c = Real.log 2 ∧
      ∀ (ε x) (_:0 < ε),0 < x → x ≤ 1 - c * ε → aT ν ε x = 1:= by
  set c:= Real.log 2;use c
  refine ⟨log_pos (by norm_num),rfl,?_⟩
  intro ε x εpos xpos hx
  have hx2:= qb hx εpos
  rewrite [← xJ mass_one εpos]
  unfold aT ba
  calc
    _ = ∫ (y:ℝ) in Ioi 0,
        indicator (Ioc 0 1) (fun y ↦ bO ν ε (x / y) / ↑y) y:= ?_
    _ = ∫ (y:ℝ) in Ioi 0,bO ν ε (x / y) / y:= ?_
    _ = _:= integral_comp_div_I0i_haar (fun y ↦ bO ν ε y) xpos
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    by_cases h:y ≤ 1 <;> simp [indicator,mem_Ioi.mp hy,h]
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    have:y ≠ 0:= by
      rintro rfl
      simp at hy
    simp only [indicator_apply_eq_self,mem_Ioc,not_and,not_le,div_eq_zero_iff,this,or_false]
    intro hy2;replace hy2:= hy2 <| mem_Ioi.mp hy
    apply nv εpos ?_ suppν
    · simp only [mem_Icc,not_and,not_le];intro
      linarith [(by apply (div_lt_iff₀ (by linarith)).mpr;nlinarith:x / y < 2 ^ (-ε))]
    · rw [le_div_iff₀ (by linarith),zero_mul];exact xpos.le
lemma qc {x ε:ℝ} (hx:1 + (2 * Real.log 2) * ε ≤ x)
    (hε:ε ∈ Ioo 0 1):
    2 ^ ε < x:= by
  calc
    x ≥ 1 + (2 * Real.log 2) * ε:= hx
    _ > 2 ^ ε:= ?_
  refine lt_add_of_sub_left_lt <| (div_lt_iff₀ hε.1).mp ?_
  calc
    2 * Real.log 2 > 2 * (1 - 2 ^ (-ε)) / ε:= ?_
    _ > 2 ^ ε * (1 - 2 ^ (-ε)) / ε:= ?_
    _ = (2 ^ ε - 1) / ε:= ?_
  · field_simp
    exact kh hε.1
  · have:(2:ℝ) ^ ε < 2:= by
      have h:= rpow_lt_rpow_of_exponent_lt (x:= 2) (by norm_num) hε.2
      rwa [Real.rpow_one] at h
    have pos:0 < (1 - 2 ^ (-ε)) / ε:= by
      refine div_pos ?_ hε.1
      rw [sub_pos]
      have h:= rpow_lt_rpow_of_exponent_lt (x:= 2) (by norm_num) (neg_lt_zero.mpr hε.1)
      rwa [Real.rpow_zero] at h
    have:= (mul_lt_mul_iff_left₀ pos).mpr this
    ring_nf at this ⊢
    exact this
  · have:(2:ℝ) ^ ε * (2:ℝ) ^ (-ε) = (2:ℝ) ^ (ε - ε):= by
      rw [← rpow_add (by norm_num),add_neg_cancel,sub_self]
    conv => lhs;lhs;ring_nf;rhs;simp [this]
lemma pD {x y ε:ℝ} (hε:ε ∈ Ioo 0 1) (hy:y ∈ Ioc 0 1)
  (hx2:2 ^ ε < x):
    2 < (x / y) ^ (1 / ε):= by
  obtain ⟨εpos,ε1⟩:= hε
  obtain ⟨ypos,y1⟩:= hy
  calc
    _ > (2 ^ ε / y) ^ (1 / ε):= ?_
    _ = 2 / y ^ (1 / ε):= ?_
    _ ≥ 2 / y:= ?_
    _ ≥ 2:= ?_
  · rw [gt_iff_lt,div_rpow,div_rpow,lt_div_iff₀,mul_comm_div,div_self,mul_one]
    <;> try positivity
    · exact rpow_lt_rpow (by positivity) hx2 (by positivity)
    · exact LT.lt.le <| lt_trans (by positivity) hx2
  · rw [div_rpow,← rpow_mul,mul_div_cancel₀ 1 <| ne_of_gt εpos,rpow_one] <;> positivity
  · have:y ^ (1 / ε) ≤ y:= by
      nth_rewrite 2 [← rpow_one y]
      exact rpow_le_rpow_of_exponent_ge ypos y1 (by linarith [one_lt_one_div εpos ε1])
    have pos:0 < y ^ (1 / ε):= rpow_pos_of_pos ypos _
    rw [ge_iff_le,div_le_iff₀,div_mul_eq_mul_div,le_div_iff₀',mul_comm] <;> try linarith
  · rw [ge_iff_le,le_div_iff₀ <| ypos];exact (mul_le_iff_le_one_right zero_lt_two).mpr y1
lemma hG {ν:ℝ → ℝ} (suppν:ν.support ⊆ Icc (1 / 2) 2):
    ∃ (c:ℝ),0 < c ∧ c = 2 * Real.log 2 ∧
      ∀ (ε x) (_:ε ∈ Ioo 0 1),1 + c * ε ≤ x → aT ν ε x = 0:= by
  set c:= 2 * Real.log 2;use c
  constructor
  · simp only [c,zero_lt_two,mul_pos_iff_of_pos_left];exact log_pos (by norm_num)
  constructor
  · rfl
  intro ε x hε hx
  have hx2:= qc hx hε
  unfold aT ba
  simp only [ite_mul,one_mul,zero_mul,RCLike.ofReal_real_eq_id,id_eq]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have ypos:= mem_Ioi.mp hy
  by_cases y1:y ≤ 1
  swap
  · simp [ypos,y1]
  simp only [mem_Ioi.mp hy,y1,and_self,↓reduceIte,div_eq_zero_iff];left
  apply nv hε.1 ?_ suppν
  on_goal 1 =>
    simp only [mem_Icc,not_and,not_le]
  on_goal 2 =>
    suffices h:2 ^ ε < x / y by
      linarith [(by apply rpow_pos_of_pos (by norm_num):0 < (2:ℝ) ^ ε)]
  all_goals
  try intro
  have:x / y = ((x / y) ^ (1 / ε)) ^ ε:= by
    rw [← rpow_mul]
    simp only [one_div,inv_mul_cancel₀ (ne_of_gt hε.1),rpow_one]
    apply div_nonneg_iff.mpr;left;
    exact ⟨(le_trans (rpow_pos_of_pos (by norm_num) ε).le) hx2.le,ypos.le⟩
  rw [this]
  refine rpow_lt_rpow (by norm_num) ?_ hε.1
  exact pD hε ⟨ypos,y1⟩ hx2
lemma kk {ν:ℝ → ℝ} (νnonneg:∀ x > 0,0 ≤ ν x)
     {x ε:ℝ} (xpos:0 < x) (εpos:0 < ε):
    0 ≤ bO ν ε x:= by
  dsimp [bO]
  have:0 < x ^ (1 / ε):= by positivity
  have:0 ≤ ν (x ^ (1 / ε)):= νnonneg _ this
  positivity
lemma qK {f g:ℝ → ℝ} (f_nonneg:∀ x > 0,0 ≤ f x)
    (g_nonneg:∀ x > 0,0 ≤ g x) {x:ℝ} (xpos:0 < x):
    0 ≤ ba f g x:= by
  dsimp [ba]
  apply MeasureTheory.setIntegral_nonneg
  · exact measurableSet_Ioi
  · intro y ypos;simp only [mem_Ioi] at ypos
    have:0 ≤ f y:= f_nonneg _ ypos
    have:0 < x / y:= by positivity
    have:0 ≤ g (x / y):= g_nonneg _ this
    positivity
lemma sy {ν:ℝ → ℝ} (νnonneg:∀ x > 0,0 ≤ ν x) {ε x:ℝ}
    (xpos:0 < x) (εpos:0 < ε):0 ≤ aT ν ε x:= by
  dsimp [aT]
  apply qK ?_ ?_ xpos
  · intro y hy;by_cases h:y ≤ 1 <;> simp [h,hy]
  · intro y ypos;exact kk νnonneg ypos εpos
lemma wC {x ε:ℝ} {ν:ℝ → ℝ} (xpos:0 < x) (εpos:0 < ε)
    (mass_one:∫ x in Ioi 0,ν x / x = 1):
    ∫ (y:ℝ) in Ioi 0,ν ((x / y) ^ (1 / ε)) / ε / y = 1:= by
    calc
      _ = ∫ (y:ℝ) in Ioi 0,(ν (y ^ (1 / ε)) / ε) / y:= ?_
      _ = ∫ (y:ℝ) in Ioi 0,ν y / y:= ?_
      _ = 1:= mass_one
    · have:= integral_comp_div_I0i_haar (fun y ↦ ν ((x / y) ^ (1 / ε)) / ε) xpos
      convert! this.symm using 1
      congr;funext y;congr;field_simp [mul_comm]
    · have:= integral_comp_rpow_I0i_haar_real (fun y ↦ ν y) (one_div_ne_zero εpos.ne')
      rw [← this,abs_of_pos <| one_div_pos.mpr εpos]
      field_simp
lemma tu {ν:ℝ → ℝ} (νnonneg:∀ x > 0,0 ≤ ν x)
    (mass_one:∫ x in Ioi 0,ν x / x = 1) {ε:ℝ} (εpos:0 < ε) {x:ℝ} (xpos:0 < x):
    aT ν ε x ≤ 1:= by
  unfold aT ba bO
  have:= wC xpos εpos mass_one
  calc
    _ = ∫ (y:ℝ) in Ioi 0,
        (fun y ↦ if y ∈ Ioc 0 1 then 1 else 0) y * (ν ((x / y) ^ (1 / ε)) / ε / y):= ?_
    _ ≤ ∫ (y:ℝ) in Ioi 0,(ν ((x / y) ^ (1 / ε)) / ε) / y:= ?_
    _ = 1:= this
  · rw [setIntegral_congr_fun (by simp)]
    simp only [ite_mul,one_mul,zero_mul,RCLike.ofReal_real_eq_id,id_eq,mem_Ioc]
    intro y hy;aesop
  · refine setIntegral_mono_on ?_ (integrable_of_integral_eq_one this) (by simp) ?_
    · refine integrable_of_integral_eq_one this |>.bdd_mul ?_
        (ae_of_all _ <| by aesop)
      have:(fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) =
          indicator (Ioc 0 1) (1:ℝ → ℝ):= by
        aesop
      simp only [mem_Ioc,this,measurableSet_Ioc,aestronglyMeasurable_indicator_iff]
      exact aestronglyMeasurable_one
    · simp only [ite_mul,one_mul,zero_mul]
      intro y hy
      by_cases h:y ≤ 1
      · aesop
      field_simp
      simp only [mem_Ioc,h,and_false,↓reduceIte,one_div,mul_zero]
      simp only [mem_Ioi] at hy
      apply div_nonneg
      · apply νnonneg;exact rpow_pos_of_pos (div_pos xpos <| mem_Ioi.mp hy) _
      · positivity
lemma sY {ν:ℝ → ℝ} (diffν:ContDiff ℝ 1 ν)
    (suppν:ν.support ⊆ Icc (1 / 2) 2)
    {ε:ℝ} (εpos:0 < ε) {s:ℂ} (hs:0 < s.re):
    mellin (fun x ↦ (aT ν ε x:ℂ)) s =
      s⁻¹ * mellin (fun x ↦ (ν x:ℂ)) (ε * s):= by
  let f':ℝ → ℂ:= fun x ↦ bO ν ε x
  let f:ℝ → ℂ:= fun x ↦ bO ν ε x / x
  let g:ℝ → ℂ:= fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0
  let F:ℝ × ℝ → ℂ:= Function.uncurry fun x y ↦ f y * g (x / y) * (x:ℂ) ^ (s - 1)
  let S:= {⟨x,y⟩:ℝ × ℝ | 0 < x ∧ x ≤ y ∧ 2 ^ (-ε) ≤ y ∧ y ≤ 2 ^ ε}
  let F':ℝ × ℝ → ℂ:= piecewise S (fun ⟨x,y⟩ ↦ f y * (x:ℂ) ^ (s - 1))
     (fun _ ↦ 0)
  let Tx:= Ioc 0 ((2:ℝ) ^ ε)
  let Ty:= Icc ((2:ℝ) ^ (-ε)) ((2:ℝ) ^ ε)
  have Seq:S = (Tx ×ˢ Ty) ∩ {(x,y):ℝ × ℝ | x ≤ y}:= by
    ext ⟨x,y⟩;constructor
    · exact fun h ↦ ⟨⟨⟨h.1,le_trans h.2.1 h.2.2.2⟩,⟨h.2.2.1,h.2.2.2⟩⟩,h.2.1⟩
    · exact fun h ↦ ⟨h.1.1.1,⟨h.2,h.1.2.1,h.1.2.2⟩⟩
  have SsubI:S ⊆ Ioi 0 ×ˢ Ioi 0:=
    fun z hz ↦ ⟨hz.1,lt_of_lt_of_le (by apply rpow_pos_of_pos;norm_num) hz.2.2.1⟩
  have SsubT:S ⊆ Tx ×ˢ Ty:= by simp_rw [Seq,inter_subset_left]
  have Smeas:MeasurableSet S:= by
    rw [Seq];apply MeasurableSet.inter ?_ <| measurableSet_le measurable_fst measurable_snd
    simp [measurableSet_prod,Tx,Ty]
  have int_F:IntegrableOn F (Ioi 0 ×ˢ Ioi 0):= by
    apply IntegrableOn.congr_fun (f:= F') ?_ ?_ (by simp [measurableSet_prod]);swap
    · simp only [F,F',f,g,mul_ite,mul_one,mul_zero]
      intro ⟨x,y⟩ hz
      by_cases hS:⟨x,y⟩ ∈ S <;> simp only [hS,piecewise]
      <;> simp only [mem_prod,mem_Ioi,mem_setOf_eq,not_and,not_le,S] at hz hS
      · simp [div_pos hz.1 hz.2,(div_le_one hz.2).mpr hS.2.1]
      · by_cases hxy:x / y ≤ 1
        swap
        · simp [hxy]
        have hy:y ∉ Icc (2 ^ (-ε)) (2 ^ ε):= by
          simp only [mem_Icc,not_and,not_le];exact hS hz.1 <| (div_le_one hz.2).mp hxy
        simp [nv εpos hz.2.le suppν hy]
    · apply Integrable.piecewise Smeas ?_ integrableOn_zero
      simp only [IntegrableOn,Measure.restrict_restrict_of_subset SsubI]
      apply MeasureTheory.Integrable.mono_measure ?_
      · apply MeasureTheory.Measure.restrict_mono' SsubT.eventuallyLE le_rfl
      have:volume.restrict (Tx ×ˢ Ty) = (volume.restrict Tx).prod (volume.restrict Ty):= by
        rw [Measure.prod_restrict,MeasureTheory.Measure.volume_eq_prod]
      conv => rw [this];lhs;intro;rw [mul_comm]
      apply MeasureTheory.Integrable.mul_prod (f:= fun x ↦ (x:ℂ) ^ (s - 1))
        (μ:= Measure.restrict volume Tx)
      · simp only [Tx]
        rw [← IntegrableOn,integrableOn_Ioc_iff_integrableOn_Ioo,
          intervalIntegral.integrableOn_Ioo_cpow_iff]
        · simp [hs]
        · apply rpow_pos_of_pos (by norm_num)
      · apply (ContinuousOn.div ?_ ?_ ?_).integrableOn_compact isCompact_Icc
        · exact (qM εpos diffν).continuousOn
        · exact continuous_ofReal.continuousOn
        · intro x hx;simp only [mem_Icc] at hx;simp only [ofReal_ne_zero]
          linarith [(by apply rpow_pos_of_pos (by norm_num):(0:ℝ) < 2 ^ (-ε))]
  have:mellin (ba g f') s = mellin g s * mellin f' s:= by
    rw [mul_comm,← qJ f' g s
      (by convert int_F using 1;simp only [f',F,f];field_simp)]
    dsimp [mellin];rw [setIntegral_congr_fun (by simp)]
    intro x hx;simp_rw [d7 _ _ <| mem_Ioi.mp hx]
  convert! this using 1
  · congr;funext x;convert! integral_ofReal.symm
    simp only [ba,RCLike.ofReal_div,ite_mul,one_mul,zero_mul,@apply_ite ℝ ℂ,
      algebraMap.coe_zero,g];rfl
  · rw [zo s hs,qV ν εpos s]
    simp
lemma fT {ν:ℝ → ℝ} (diffν:ContDiff ℝ 1 ν)
    (suppν:ν.support ⊆ Set.Icc (1 / 2) 2):
    ∃ (C:ℝ) (_:0 < C),∀ (σ₁:ℝ) (_:0 < σ₁)
    (s) (_:σ₁ ≤ s.re) (_:s.re ≤ 2) (ε:ℝ) (_:0 < ε) (_:ε < 1),
    ‖mellin (fun x ↦ (aT ν ε x:ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹:= by
  obtain ⟨C,Cpos,hC⟩:= yL diffν suppν
  refine ⟨C,Cpos,?_⟩
  intro σ₁ σ₁pos s hs1 hs2 ε εpos ε_lt_one
  rw [sY diffν suppν εpos <| lt_of_le_of_lt' hs1 σ₁pos]
  have hh1:ε * σ₁ ≤ (ε * s).re:= by
    simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    nlinarith
  have hh2:(ε * s).re ≤ 2:= by
    simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    nlinarith
  calc
    ‖s⁻¹ * mellin (fun x ↦ (ν x:ℂ)) (ε * s)‖ =
        ‖s⁻¹‖ * ‖mellin (fun x ↦ (ν x:ℂ)) (ε * s)‖:= by simp
    _ ≤ ‖s⁻¹‖ * (C * (ε * ‖s‖)⁻¹):= by
      gcongr
      convert! hC (ε * σ₁) (by positivity) (ε * s) hh1 hh2
      simp [abs_eq_self.mpr εpos.le]
    _ = C * (ε * ‖s‖ ^ 2)⁻¹:= by
      simp only [norm_inv,mul_inv_rev]
      ring
lemma sX {ν:ℝ → ℝ} (diffν:ContDiff ℝ 1 ν)
    (suppν:ν.support ⊆ Icc (1 / 2) 2)
    (mass_one:∫ x in Ioi 0,ν x / x = 1):
    (fun ε ↦ mellin (fun x ↦ (aT ν ε x:ℂ)) 1 - 1) =O[𝓝[>]0] id:= by
  have h:= qd diffν suppν mass_one
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨c,hc⟩:= h
  use c
  filter_upwards [hc,Ioo_mem_nhdsGT (by linarith:(0:ℝ) < 1)] with ε hε hε'
  rw [sY diffν suppν hε'.1 (s:= 1) (by norm_num)]
  simp only [inv_one,mul_one,one_mul,id_eq,Real.norm_eq_abs]
  exact hε
lemma lh {SmoothingF:ℝ → ℝ}
    (diffSmoothingF:ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos:∀ x > 0,0 ≤ SmoothingF x)
    (suppSmoothingF:SmoothingF.support ⊆ Icc (1 / 2) 2)
    {ε:ℝ} (εpos:0 < ε) {y:ℝ} (ypos:0 < y):
    ContinuousAt (fun x ↦ aT SmoothingF ε x) y:= by
  apply ContinuousAt.congr
    (f:= (fun x ↦ ba (bO SmoothingF ε)
      (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) x)) _
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply d7 _ _ hx
  apply continuousAt_of_dominated (bound:= (fun x ↦ 2 ^ ε * bO SmoothingF ε x))
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · apply Measurable.mul
      · exact Continuous.measurable <| ko εpos diffSmoothingF
      · apply Measurable.ite _ (by fun_prop) (by fun_prop)
        apply MeasurableSet.congr (s:= Ici x) (by measurability)
        ext a
        constructor
        · intro ha
          have apos:0 < a:= lt_of_lt_of_le hx ha
          constructor
          · exact div_pos hx apos
          · exact (div_le_one apos).mpr ha
        · intro ha
          have:0 < a:= (div_pos_iff_of_pos_left hx).mp ha.1
          exact (div_le_one this).mp ha.2
    · fun_prop
  · filter_upwards [lt_mem_nhds ypos] with x hx
    filter_upwards [ae_restrict_mem (by measurability)] with t ht
    simp only [mul_ite,mul_one,mul_zero,RCLike.ofReal_real_eq_id,id_eq,norm_div,norm_eq_abs]
    by_cases! h:bO SmoothingF ε t = 0
    · simp [h]
    have:= mr εpos ht.le suppSmoothingF h
    have dsnonneg:0 ≤ bO SmoothingF ε t:= by
      apply kk <;> assumption
    calc
      _ ≤ |bO SmoothingF ε t| / |t|:= by
        gcongr
        · split_ifs with h
          · apply le_refl
          · exact dsnonneg
      _ ≤ _:= by
        rw [_root_.abs_of_nonneg dsnonneg,mul_comm,div_eq_mul_one_div,_root_.abs_of_pos ht]
        gcongr
        apply (one_div_le ht (by bound)).mpr
        · convert this.1 using 1
          rw [div_eq_iff (by positivity),← rpow_add (by norm_num),neg_add_cancel,rpow_zero]
  · apply Integrable.const_mul
    apply (integrable_indicator_iff (by measurability)).mp
    apply (integrableOn_iff_integrable_of_support_subset (s:= Icc (2 ^ (-ε)) (2 ^ ε)) _).mp
    · apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply ContinuousOn.congr (f:= bO SmoothingF ε)
      · apply Continuous.continuousOn
        apply ko<;> assumption
      · intro x hx
        have:x ∈ Ioi 0:= by
          apply mem_Ioi.mpr
          apply lt_of_lt_of_le (by bound) hx.1
        rw [indicator,if_pos this]
    · unfold indicator
      simp_rw [mem_Ioi]
      apply Function.support_subset_iff.mpr
      simp only [ne_eq,ite_eq_right_iff,Classical.not_imp,mem_Icc,and_imp]
      intro x hx
      apply mr εpos hx.le suppSmoothingF
  · have:∀ᵐ (a:ℝ) ∂volume.restrict (Ioi 0),a ≠ y:= by
      apply ae_iff.mpr
      simp
    filter_upwards [ae_restrict_mem (by measurability),this] with x hx hx2
    simp only [mem_Ioi] at hx
    apply ContinuousAt.div_const
    apply ContinuousAt.mul (by fun_prop)
    have:(fun x_1 ↦ if 0 < x_1 / x ∧ x_1 / x ≤ 1 then 1 else 0) =
        (Ioc 0 x).indicator (fun _ ↦ (1:ℝ)):= by
      ext t
      unfold indicator
      simp [div_pos_iff_of_pos_right,div_le_one₀,hx]
    rw [this]
    apply ContinuousOn.continuousAt_indicator (by fun_prop)
    simp [frontier_Ioc hx,ypos.ne',hx2.symm]
lemma sN {Ψ:ℝ → ℝ} {ε:ℝ} (diffΨ:ContDiff ℝ 1 Ψ)
    (suppΨ:Ψ.support ⊆ Icc (1 / 2) 2) (hε:ε ∈ Ioo 0 1)
    (Ψnonneg:∀ x > 0,0 ≤ Ψ x) (mass_one:∫ x in Ioi 0,Ψ x / x = 1)
    {s:ℂ} (hs:0 < s.re):MellinConvergent (fun x ↦ (aT Ψ ε x:ℂ)) s:= by
  apply mellinConvergent_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ lh diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c,cpos,ceq,hc⟩:= hG suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero,norm_zero,neg_mul,one_mul,norm_eq_abs,abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real,norm_eq_abs,neg_zero,rpow_zero,one_mem,CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| sy Ψnonneg hx hε.1]
    exact tu Ψnonneg mass_one hε.1 hx
lemma ci {Ψ:ℝ → ℝ} {ε:ℝ} (diffΨ:ContDiff ℝ 1 Ψ)
    (suppΨ:Ψ.support ⊆ Icc (1 / 2) 2) (hε:ε ∈ Ioo 0 1)
    (Ψnonneg:∀ x > 0,0 ≤ Ψ x) (mass_one:∫ x in Ioi 0,Ψ x / x = 1)
    {s:ℂ} (hs:0 < s.re):
    DifferentiableAt ℂ (mellin (fun x ↦ (aT Ψ ε x:ℂ))) s:= by
  apply mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ lh diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c,cpos,ceq,hc⟩:= hG suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero,norm_zero,neg_mul,one_mul,norm_eq_abs,abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real,norm_eq_abs,neg_zero,rpow_zero,one_mem,CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| sy Ψnonneg hx hε.1]
    exact tu Ψnonneg mass_one hε.1 hx
end S2
section S3
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap BigOperators
open scoped ContDiff
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n:ℕ}
structure CS (n:ℕ) (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun:ℝ → E
  h1:ContDiff ℝ n toFun
  h2:HasCompactSupport toFun
structure trunc extends (CS 2 ℝ) where
  h3:(Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4:toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1
structure W1 (n:ℕ) (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun:ℝ → E
  smooth:ContDiff ℝ n toFun
  integrable:∀ ⦃k⦄,k ≤ n → Integrable (iteratedDeriv k toFun)
abbrev W21:= W1 2 ℂ
section lemmas
end lemmas
namespace CS
variable {f:CS n E} {R x v:ℝ}
instance:CoeFun (CS n E) (fun _ => ℝ → E) where coe:= CS.toFun
instance:Coe (CS n ℝ) (CS n ℂ) where coe f:= ⟨fun x => f x,
  w1.of_le (mod_cast le_top) |>.comp f.h1,f.h2.comp_left (g:= ofReal) rfl⟩
instance:Neg (CS n E) where neg:= neg
instance:HSMul ℝ (CS n E) (CS n E) where hSMul:= smul
end CS
namespace trunc
instance:CoeFun trunc (fun _ => ℝ → ℝ) where coe f:= f.toFun
instance:Coe trunc (CS 2 ℝ) where coe:= trunc.toCS
@[simp] lemma zero_at {g:trunc}:g 0 = 1:= g.zero.eq_of_nhds
end trunc
namespace W1
instance:CoeFun (W1 n E) (fun _ => ℝ → E) where coe:= W1.toFun
instance:Sub (W1 n E) where sub:= sub
end W1
namespace W21
variable {f:W21}
noncomputable def norm (f:ℝ → ℂ):ℝ:=
    (∫ v,‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v,‖deriv (deriv f) v‖)
noncomputable instance:Norm W21 where norm:= norm ∘ W1.toFun
noncomputable instance:Coe 𝓢(ℝ,ℂ) W21 where coe:= W1.of_Schwartz
instance:Coe (CS 2 ℂ) W21 where coe:= zR
instance:HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f:= ⟨g * f,g.h1.mul f.smooth,g.h2.mul_right⟩
instance:HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f:= (g:CS 2 ℂ) * f
end W21
end S3
section S4
open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators
local instance {E:Type*}:Coe (E → ℝ) (E → ℂ):= ⟨fun f n => f n⟩
section lemmas
@[simp] lemma F_neg {f:ℝ → ℂ} {u:ℝ}:𝓕 (fun x => -f x) u = - 𝓕 f u:= by
  simp [fourier_eq,integral_neg]
@[simp] lemma F_add {f g:ℝ → ℂ} (hf:Integrable f) (hg:Integrable g) (x:ℝ):
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x:= by
  have:Continuous fun p:ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2:= continuous_inner
  have:= fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x
@[simp] lemma F_sub {f g:ℝ → ℂ} (hf:Integrable f) (hg:Integrable g) (x:ℝ):
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x:= by
  simpa [sub_eq_add_neg,Pi.neg_def] using F_add hf hg.neg x
@[simp] lemma F_mul {f:ℝ → ℂ} {c:ℂ} {u:ℝ}:
    𝓕 (fun x => c * f x) u = c * 𝓕 f u:= by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u
end lemmas
@[simp] lemma wj:deriv ofReal = fun _ => 1:= by
  ext x;exact ((hasDerivAt_id x).ofReal_comp).deriv
end S4
section S5
namespace Int
variable {R:Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] [FloorRing R]
end Int
end S5
section S6
open Filter Real
theorem Real.tendsto_pow_log_div_pow_atTop (a:ℝ) (b:ℝ) (ha:0 < a):
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0):= by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith
end S6
section S7
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end S7
section S8
namespace Complex
end Complex
end S8
section S9
open Complex Set Topology
open scoped Interval
variable {z w:ℂ} {c:ℝ}
namespace Rectangle
end Rectangle
def aG (z w:ℂ):Set ℂ:=
  [[z.re,w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im,w.im]] ∪
    [[z.re,w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im,w.im]]
theorem Set.left_not_mem_uIoo {a b:ℝ}:a ∉ Set.uIoo a b:=
  fun ⟨h1,h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))
theorem Set.right_not_mem_uIoo {a b:ℝ}:b ∉ Set.uIoo a b:=
  fun ⟨h1,h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))
theorem Set.ne_left_of_mem_uIoo {a b c:ℝ} (hc:c ∈ Set.uIoo a b):c ≠ a:=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)
theorem Set.ne_right_of_mem_uIoo {a b c:ℝ} (hc:c ∈ Set.uIoo a b):c ≠ b:=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)
lemma a1 (z w:ℂ):aG z w ⊆ Rectangle z w:= by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h:= hx
  · exact ⟨h.1,h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc,h.2⟩
  · exact ⟨h.1,h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc,h.2⟩
lemma fL {z w p:ℂ}
    (h:p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im):
    Disjoint (aG z w) {p}:= by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [aG,Set.mem_union,not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2,fun hc ↦ h.1 hc.1⟩,fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩
lemma d9 {z w p:ℂ}:
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im):= by
  simp_rw [← mem_interior_iff_mem_nhds,Rectangle,Complex.interior_reProdIm,uIoo,uIcc,
    interior_Icc]
lemma gV (z w:ℂ):
    MapsTo (fun (y:ℝ) => ↑z.re + ↑y * I) [[z.im,w.im]] (aG z w):=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq,aG]
lemma gL (z w:ℂ):
    MapsTo (fun (y:ℝ) => ↑w.re + ↑y * I) [[z.im,w.im]] (aG z w):=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq,aG]
lemma gW (z w:ℂ):
    MapsTo (fun (x:ℝ) => ↑x + z.im * I) [[z.re,w.re]] (aG z w):=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq,aG]
lemma gM (z w:ℂ):
    MapsTo (fun (x:ℝ) => ↑x + w.im * I) [[z.re,w.re]] (aG z w):=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq,aG]
theorem dE {z w p:ℂ}
    (hp:Rectangle z w ∈ 𝓝 p):
    p ∉ aG z w:= by
  refine Set.disjoint_right.mp (fL ?_) rfl
  have h1:= d9.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1,Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2,Set.ne_right_of_mem_uIoo h1.2⟩
end S9
section S10
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g:ℂ → E} {z w p c A:ℂ}
  {x x₁ x₂ y y₁ y₂ σ:ℝ}
noncomputable def ck (f:ℂ → E) (x₁ x₂ y:ℝ):E:=
    ∫ x in x₁..x₂,f (x + y * I)
noncomputable def aW (f:ℂ → E) (x y₁ y₂:ℝ):E:=
    I • ∫ y in y₁..y₂,f (x + y * I)
noncomputable def zP (f:ℂ → E) (x₁ x₂ y:ℝ):E:=
    (1 / (2 * π * I)) • ck f x₁ x₂ y
noncomputable def aj (f:ℂ → E) (z w:ℂ):E:=
    ck f z.re w.re z.im - ck f z.re w.re w.im +
    aW f w.re z.im w.im - aW f z.re z.im w.im
noncomputable abbrev al (f:ℂ → E) (z w:ℂ):E:=
    (1 / (2 * π * I)) • aj f z w
noncomputable def eP (f:ℂ → E) (σ:ℝ):E:=
    I • ∫ t:ℝ,f (σ + t * I)
noncomputable abbrev nu (f:ℂ → E) (σ:ℝ):E:=
    (1 / (2 * π * I)) • eP f σ
lemma fc (a b:ℝ)
    (hf:Integrable (fun t:ℝ ↦ f (σ + t * I))):
    eP f σ =
      I • (∫ t in Iic a,f (σ + t * I)) + aW f σ a b +
      I • ∫ t in Ici b,f (σ + t * I):= by
  simp_rw [eP,aW,← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict,add_sub_cancel,
    integral_Iic_eq_integral_Iio,integral_Iio_add_Ici hf.restrict hf.restrict]
abbrev ax (f:ℂ → E) (s:Set ℂ):Prop:=
    DifferentiableOn ℂ f s
theorem dI [CompleteSpace E]
    {s:Set ℂ} {c:ℂ} (hc:s ∈ nhds c)
    (hd:ax f (s \ {c}))
    (hb:BddAbove (norm ∘ f '' (s \ {c}))):
    ∃ (g:ℂ → E),
      ax g s ∧ Set.EqOn f g (s \ {c}):=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h:z = c then (hz.2 h).elim
      else by simp [h]⟩
theorem ax.vanishesOnRectangle [CompleteSpace E]
    {U:Set ℂ} (f_holo:ax f U)
    (hU:Rectangle z w ⊆ U):
    aj f z w = 0:=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)
theorem sO (h:Set.EqOn f g (aG z w)):
    aj f z w = aj g z w:= by
  unfold aj aW
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa,by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa,by simp⟩
  · exact Or.inr ⟨by simp,by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp,by simpa⟩
theorem lL (h:Set.EqOn f g (aG z w)):
    al f z w = al g z w:= by
  rw [al,sO h]
def ar (f:ℂ → E) (z w:ℂ):Prop:=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im
theorem ar.add {f g:ℂ → E}
    (hf:ar f z w) (hg:ar g z w):
    aj (f + g) z w = aj f z w + aj g z w:= by
  dsimp [aj,ck,aW]
  have h₁:= intervalIntegral.integral_add hf.1 hg.1
  have h₂:= intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃:= intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄:= intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁,h₂,h₃,h₄]
  module
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf:ContinuousOn f (aG z w)):
    ar f z w:=
  ⟨(hf.comp (by fun_prop) (gW z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (gM z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (gL z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (gV z w)).intervalIntegrable⟩
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderIntegrable (hf:ContinuousOn f (Rectangle z w)):
    ar f z w:=
  ContinuousOn.rectangleBorder_integrable (hf.mono (a1 z w))
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderNoPIntegrable
    (hf:ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder:p ∉ aG z w):
    ar f z w:= by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨a1 z w,disjoint_singleton_right.mpr pNotOnBorder⟩
theorem ax.rectangleBorderIntegrable'
    (hf:ax f (Rectangle z w \ {p})) (hp:Rectangle z w ∈ nhds p):
    ar f z w:=
  hf.continuousOn.rectangleBorderNoPIntegrable (dE hp)
theorem ax.rectangleBorderIntegrable (hf:ax f (Rectangle z w)):
    ar f z w:= hf.continuousOn.rectangleBorderIntegrable
theorem aj.translate (f:ℂ → E) (z w p:ℂ):
    aj (fun s => f (s - p)) z w = aj f (z - p) (w - p):= by
  simp_rw [aj,ck,aW,sub_re,sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]
theorem aj.translate' (f:ℂ → E) (z w p:ℂ):
    al (fun s => f (s - p)) z w = al f (z - p) (w - p):= by
  simp_rw [al,aj.translate]
lemma Complex.inv_re_add_im:(x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2):= by
  rw [Complex.inv_def,div_eq_mul_inv]
  congr <;> simp [conj_ofReal,normSq] <;> ring
lemma sq_add_sq_ne_zero (hy:y ≠ 0):x ^ 2 + y ^ 2 ≠ 0:= by
  linarith [sq_nonneg x,sq_pos_iff.mpr hy]
lemma ir (hy:y ≠ 0):
    Continuous fun x => x / (x ^ 2 + y ^ 2):=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)
lemma p2 (hy:y ≠ 0):
    ∫ x in x₁..x₂,x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2:= by
  let f (x:ℝ):ℝ:= Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x}:= HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x}:HasDerivAt f (x / (x ^ 2 + y ^ 2)) x:= by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3:deriv f = fun x => x / (x ^ 2 + y ^ 2):= funext (fun _ => e2.deriv)
  have e4:Continuous (deriv f):= by simpa only [e3] using ir hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)
lemma pn (hy:y ≠ 0):
    ∫ x in x₁..x₂,y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y):= by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy,← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right,← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring
lemma ex (hy:y ≠ 0):
    ∫ x:ℝ in x₁..x₂,A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)):= by
  have e1 {x:ℝ}:A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2):= by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2:IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂:= by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (ir hy))
  have e3:IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂:= by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1),integral_sub e2 e3,mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    p2 hy,pn hy]
lemma gX (hx:x ≠ 0):
    ∫ y:ℝ in y₁..y₂,A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)):= by
  have l1 {y:ℝ}:A / (x + y * I) = A / I / (y + ↑(-x) * I):= by
    have e1:x + y * I ≠ 0:= by
      contrapose! hx
      simpa using congr_arg re hx
    have e2:y + I * ↑(-x) ≠ 0:= by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2:-x ≠ 0:= by rwa [neg_ne_zero]
  simp_rw [l1,ex l2]
lemma mA {z w c:ℂ}
    (h1:z.re < 0) (h2:z.im < 0) (h3:0 < w.re) (h4:0 < w.im):
    aj (fun s => c / s) z w = 2 * I * π * c:= by
  simp only [aj,ck,aW,smul_eq_mul]
  rw [gX h1.ne,gX h3.ne.symm]
  rw [ex h2.ne,ex h4.ne.symm]
  have l1:z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹:= by group
  have l3:= arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4:w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹:= by group
  have l6:= arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1:z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹:= by group
  have r3:= arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4:w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹:= by group
  have r6:= arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div,inv_I,mul_neg,neg_mul,I_sq,neg_neg,arctan_neg,ofReal_neg,
    sub_neg_eq_add]
  rw [l1,l3,l4,l6,r1,r3,r4,r6]
  ring_nf
  simp only [I_sq,ofReal_sub,ofReal_mul,ofReal_ofNat,ofReal_div,ofReal_neg,ofReal_one]
  ring_nf
theorem kM
    (zRe_le_wRe:z.re ≤ w.re) (zIm_le_wIm:z.im ≤ w.im)
    (pInRectInterior:Rectangle z w ∈ 𝓝 p):
    al (fun s => c / (s - p)) z w = c:= by
  simp only [d9,uIoo_of_le zRe_le_wRe,uIoo_of_le zIm_le_wIm,
    mem_reProdIm,mem_Ioo] at pInRectInterior
  rw [aj.translate',al]
  have:1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c:= by
    field_simp
  rwa [mA]
  all_goals simp [*]
lemma jR {f g:ℂ → ℂ} {z w p A:ℂ}
    (zRe_le_wRe:z.re ≤ w.re) (zIm_le_wIm:z.im ≤ w.im)
    (pInRectInterior:Rectangle z w ∈ 𝓝 p) (gHolo:ax g (Rectangle z w))
    (principalPart:Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})):
    al f z w = A:= by
  have principalPart':Set.EqOn f (g + (fun s ↦ A / (s - p))) (Rectangle z w \ {p}):=
    fun s hs => by rw [Pi.add_apply,← principalPart hs,Pi.sub_apply,sub_add_cancel]
  have:Set.EqOn f (g + (fun s ↦ A / (s - p))) (aG z w):=
    principalPart'.mono <| Set.subset_sdiff.mpr
      ⟨a1 z w,
        disjoint_singleton_right.mpr
          (dE pInRectInterior)⟩
  rw [lL this]
  have t1:ar g z w:=
    gHolo.rectangleBorderIntegrable
  have t2:ax (fun s ↦ A / (s - p)) (Rectangle z w \ {p}):= by
    apply DifferentiableOn.mono (t:= {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by
          rw [sub_ne_zero]
          exact hx
    · rintro s ⟨_,hs⟩
      exact hs
  have t3:ar (fun s ↦ A / (s - p)) z w:=
    ax.rectangleBorderIntegrable' t2 pInRectInterior
  rw [al,ar.add t1 t3,smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl),smul_zero,zero_add]
  exact kM zRe_le_wRe zIm_le_wIm pInRectInterior
lemma mq {f:ℂ → ℂ} {p:ℂ}
    (f_near_p:f =O[𝓝[≠] p] (1:ℂ → ℂ)):
    ∃ U ∈ 𝓝 p,BddAbove (norm ∘ f '' (U \ {p})):= by
  simp only [isBigO_iff,Pi.one_apply,one_mem,CStarRing.norm_of_mem_unitary,mul_one] at f_near_p
  obtain ⟨c,hc⟩:= f_near_p
  dsimp [Filter.Eventually,nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U,hU,⟨U_is_open,p_in_U⟩⟩:= mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply,mem_image,Set.mem_sdiff,mem_singleton_iff] at hy
    obtain ⟨x,⟨x_in_U,x_not_p⟩,fxy⟩:= hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U
theorem mR {z w p:ℂ} {f:ℂ → ℂ}
    (f_cont:ContinuousOn f (Rectangle z w \ {p}))
    (f_near_p:f =O[𝓝[≠] p] (1:ℂ → ℂ)):
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})):= by
  obtain ⟨V,V_in_nhds,V_prop⟩:= mq f_near_p
  rw [mem_nhds_iff] at V_in_nhds
  obtain ⟨W,W_subset,W_open,p_in_W⟩:= V_in_nhds
  set U:= Rectangle z w
  have:U \ {p} = (U \ W) ∪ ((U ∩ W) \ {p}):= by
    ext x
    simp only [Set.mem_sdiff,mem_singleton_iff,mem_union,mem_inter_iff]
    constructor
    · intro ⟨xu,x_not_p⟩
      tauto
    · intro h
      rcases h with ⟨h1,h2⟩ | ⟨⟨h1,h2⟩,h3⟩
      · refine ⟨h1,?_⟩
        intro h
        rw [← h] at p_in_W
        exact h2 p_in_W
      · tauto
  rw [this,image_union]
  apply BddAbove.union
  · apply IsCompact.bddAbove_image
    · apply IsCompact.diff _ W_open
      exact IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
    · apply f_cont.norm.mono
      apply Set.sdiff_subset_sdiff_right
      simpa
  · exact V_prop.mono
      (image_mono <| Set.sdiff_subset_sdiff_left <| subset_trans inter_subset_right W_subset)
theorem jh {f:ℂ → ℂ} {z w p A:ℂ}
    (zRe_le_wRe:z.re ≤ w.re) (zIm_le_wIm:z.im ≤ w.im)
    (pInRectInterior:Rectangle z w ∈ 𝓝 p) (fHolo:ax f (Rectangle z w \ {p}))
    (near_p:(f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1:ℂ → ℂ)):
    al f z w = A:= by
  set g:= f - (fun s ↦ A / (s - p))
  have gHolo:ax g (Rectangle z w \ {p}):= by
    apply DifferentiableOn.sub fHolo
    intro s hs
    have:s - p ≠ 0:= sub_ne_zero.mpr hs.2
    exact DifferentiableWithinAt.div (by fun_prop) (by fun_prop) this
  have:= mR gHolo.continuousOn near_p
  obtain ⟨h,⟨hHolo,hEq⟩⟩:= dI pInRectInterior gHolo this
  exact jR zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq
end S10
section S11
open Finset
open scoped BigOperators
variable {𝕜:Type*} [AddCommGroup 𝕜]
end S11
section S12
open Finset Interval MeasureTheory
variable {𝕜:Type*} [RCLike 𝕜] {f:ℝ → 𝕜} {a b:ℝ}
noncomputable def B1 (x:ℝ):ℝ:= x - ⌊x⌋₊ - 1 / 2
lemma sL:AEStronglyMeasurable B1:= by
  unfold B1
  fun_prop
lemma xt {x:ℝ} (hx:0 ≤ x):|B1 x| ≤ 1 / 2:= by
  unfold B1
  refine abs_le.mpr ⟨?_,?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]
lemma pm (c:𝕜) (hab:a ≤ b) (h_int:IntervalIntegrable (deriv f) volume a b)
    (hf_diff:∀ t ∈ Set.Icc a b,DifferentiableAt ℝ f t):
    ∫ t in a..b,(t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b,f t:= by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have:∀ t ∈ [[a,b]],HasDerivAt (fun (t:ℝ) ↦ t + c) 1 t:= by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K:= 𝕜)) using 1
    simp
  replace hf_diff:= fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp
lemma nB (ha:0 ≤ a) (hab:a ≤ b) (h_cont:ContinuousOn (deriv f) [[a,b]]):
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b:= by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) ((RCLike.ofRealCLM (K:= 𝕜)).continuous.comp_aestronglyMeasurable sL) (M:= 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab,Set.mem_Icc] at hx
  norm_cast
  rw [RCLike.ofRealCLM_apply,RCLike.norm_ofReal]
  exact xt (by linarith)
lemma m1 (ha:0 ≤ a) (hab:a ≤ b)
    (hf_diff:∀ t ∈ Set.Icc a b,DifferentiableAt ℝ f t) (h_cont:ContinuousOn (deriv f) [[a,b]]):
    ∫ t in a..b,deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b,f t) - ∫ t in a..b,deriv f t * B1 t:= by
  calc
  _ = ∫ t in a..b,(deriv f t * (t + 1 / 2) -deriv f t * B1 t):= by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b,deriv f t * (t + 1 / 2)) - ∫ t in a..b,deriv f t * B1 t:= by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (nB ha hab h_cont)
  _ = _:= by
    conv => lhs;arg 1;arg 1;ext;rw [mul_comm]
    rw [pm _ hab h_cont.intervalIntegrable hf_diff]
theorem fJ (ha:0 ≤ a) (hab:a ≤ b)
    (hf_diff:∀ t ∈ Set.Icc a b,DifferentiableAt ℝ f t)
    (h_cont:ContinuousOn (deriv f) [[a,b]]):
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b,f t) + ∫ t in a..b,deriv f t * B1 t:= by
  have:= sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one,sum_const,Nat.card_Icc,tsub_zero,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at this
  rw [this,← intervalIntegral.integral_of_le hab]
  rw [m1 ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end S12
section S13
open Complex Topology Filter Interval Set Asymptotics
lemma gx (a x s:ℂ):a / x ^ s = a * x ^ (-s):= by
  rw [div_eq_mul_inv,cpow_neg]
lemma r0 (x s:ℂ):1 / x ^ s = x ^ (-s):= by
  convert gx 1 x s using 1;simp
lemma o4 (a x s:ℝ) (hx:0 ≤ x):a / x ^ s = a * x ^ (-s):= by
  rw [div_eq_mul_inv,Real.rpow_neg hx]
lemma gC {x y s:ℝ} (hx:0 ≤ x) (hy:0 ≤ y):
    x ^ (-s) / y ^ (-s) = (y / x) ^ s:= by
  rw [div_eq_mul_inv,Real.rpow_neg hx,Real.rpow_neg hy,Real.div_rpow hy hx];field_simp
lemma sh {x y s:ℝ} (hx:0 ≤ x) (hy:0 ≤ y):
    x ^ s / y ^ s = (y / x) ^ (-s):= by
  convert gC (s:= -s) hx hy using 1;simp only [neg_neg]
theorem wD {f:ℂ → ℂ} {p:ℂ} {U:Set ℂ}
    (hU:U ∈ 𝓝 p)
    (hf:ax f (U \ {p}))
    {A:ℂ}
    (h_limit:Tendsto (fun s ↦ (s - p) * f s) (𝓝[≠] p) (𝓝 A)):
    ∃ V ∈ 𝓝 p,
    BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (V \ {p})):= by
  have h_event:∀ᶠ s in 𝓝[≠] p,‖(s - p) * f s - A‖ < 1:= by
    simp_rw [← dist_eq_norm_sub]
    exact h_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_nhds:
      ∀ᶠ s in 𝓝 p,s ≠ p → ‖(s - p) * f s - A‖ < 1:= by
    exact (eventually_nhdsWithin_iff).1 h_event
  rcases (eventually_nhds_iff.1 h_event_nhds) with ⟨V₀,hV₀_mem,hV₀_prop⟩
  have h_bound:
      ∀ s,s ∈ V₀ \ {p} → ‖(s - p) * f s‖ ≤ ‖A‖ + 1:= by
    intro s hs
    rcases hs with ⟨hV₀,hsne⟩
    calc ‖(s - p) * f s‖ = ‖((s - p) * f s - A) + A‖:= by
          ring_nf
        _ ≤ ‖(s - p) * f s - A‖ + ‖A‖:= norm_add_le ((s - p) * f s - A) A
        _ ≤ 1 + ‖A‖:= add_le_add_left (le_of_lt (hV₀_mem s hV₀ hsne)) ‖A‖
        _ = ‖A‖ + 1:= add_comm 1 ‖A‖
  have h_bdd:
      BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (V₀ \ {p})):= by
    refine ⟨‖A‖ + 1,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact h_bound s hs
  set W:Set ℂ:= V₀ ∩ U with hW_def
  have hW_mem:(W:Set ℂ) ∈ 𝓝 p:= inter_mem (IsOpen.mem_nhds hV₀_prop.1 hV₀_prop.2) hU
  have h_subset_V₀:(W \ {p}) ⊆ (V₀ \ {p}):= by
    intro z hz;exact ⟨hz.1.1,hz.2⟩
  have h_prod_holo:ax (fun z ↦ (z - p) * f z) (W \ {p}):= by
    have h_id:ax (fun z:ℂ ↦ z - p) (W \ {p}):=
      Differentiable.differentiableOn (Differentiable.sub_const differentiable_fun_id p)
    have hfW:ax f (W \ {p}):= by
      apply hf.mono
      exact Set.sdiff_subset_sdiff_left inter_subset_right
    simpa using! h_id.mul hfW
  have h_bdd_W:BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (W \ {p})):=
    h_bdd.mono (image_mono h_subset_V₀)
  obtain ⟨g,hg_holo,hg_eq⟩:=
    dI hW_mem h_prod_holo h_bdd_W
  have h_event_eq:
      (fun z ↦ g z) =ᶠ[𝓝[≠] p] fun z ↦ (z - p) * f z:= by
    have hW_diff_mem:(W \ {p}:Set ℂ) ∈ 𝓝[≠] p:=
      sdiff_mem_nhdsWithin_compl hW_mem {p}
    exact (hg_eq.eventuallyEq_of_mem hW_diff_mem).symm
  have h_tendsto_gA:Tendsto g (𝓝[≠] p) (𝓝 A):=
      h_limit.congr' (id (EventuallyEq.symm h_event_eq))
  have hpW:p ∈ W:= by
    exact mem_of_mem_nhds hW_mem
  have h_cont_g:ContinuousAt g p:= by
    apply (hg_holo.continuousOn.continuousWithinAt hpW).continuousAt hW_mem
  have h_tendsto_gp:Tendsto g (𝓝[≠] p) (𝓝 (g p)):=
    h_cont_g.tendsto.mono_left inf_le_left
  have g_p_eq:g p = A:=
    tendsto_nhds_unique' (NormedField.nhdsNE_neBot p) h_tendsto_gp h_tendsto_gA
  let q:ℂ → ℂ:= fun z ↦ (g z - A) / (z - p)
  have h_deriv:HasDerivAt g (deriv g p) p:= by
    exact DifferentiableOn.hasDerivAt hg_holo hW_mem
  have h_q_limit:Tendsto q (𝓝[≠] p) (𝓝 (deriv g p)):= by
    rw [hasDerivAt_iff_tendsto_slope] at h_deriv
    unfold slope at h_deriv
    simp only [vsub_eq_sub,smul_eq_mul,inv_mul_eq_div,g_p_eq] at h_deriv
    exact h_deriv
  have h_event_q:∀ᶠ z in 𝓝[≠] p,‖q z - deriv g p‖ < 1:= by
    simp_rw [← dist_eq_norm_sub]
    exact h_q_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_q_nhds:∀ᶠ z in 𝓝 p,z ≠ p → ‖q z - deriv g p‖ < 1:= by
    simpa using (eventually_nhdsWithin_iff).1 h_event_q
  rcases (eventually_nhds_iff.1 h_event_q_nhds) with
    ⟨V₁,hV₁_mem,hV₁_prop⟩
  have h_q_bound:
      ∀ z,z ∈ V₁ \ {p} → ‖q z‖ ≤ ‖deriv g p‖ + 1:= by
    intro z hz
    rcases hz with ⟨hV₁,hz_ne⟩
    calc ‖q z‖ = ‖(q z - deriv g p) + (deriv g p)‖:= by
          ring_nf
        _ ≤ ‖q z - deriv g p‖ + ‖deriv g p‖:= norm_add_le (q z - deriv g p) (deriv g p)
        _ ≤ 1 + ‖deriv g p‖:= add_le_add_left (le_of_lt (hV₁_mem z hV₁ hz_ne)) ‖deriv g p‖
        _ = ‖deriv g p‖ + 1:= add_comm 1 ‖deriv g p‖
  have h_eq_diff:
      EqOn (fun z ↦ f z - A * (z - p)⁻¹) q (W \ {p}):= by
    intro z hz
    simp only
    have hz_ne:(z - p) ≠ 0:= sub_ne_zero.mpr hz.2
    have hgz:g z = (z - p) * f z:= by
      exact id (EqOn.symm hg_eq) hz
    simp only [hgz,q]
    field_simp
  apply mq
  rw [isBigO_iff]
  use ‖deriv g p‖ + 1
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [IsOpen.mem_nhds hV₁_prop.1 hV₁_prop.2,hW_mem] with z hV₁ hW z_ne_p
  specialize h_eq_diff ⟨hW,z_ne_p⟩
  simp only [Pi.sub_apply,Pi.one_apply,one_mem,CStarRing.norm_of_mem_unitary,
    mul_one] at h_eq_diff ⊢
  rw [h_eq_diff]
  exact h_q_bound _ ⟨hV₁,z_ne_p⟩
theorem tg {s:ℂ} (s_ne_one:s ≠ 1):
  AnalyticAt ℂ riemannZeta s:= by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [eventually_ne_nhds s_ne_one] with z hz using differentiableAt_riemannZeta hz
theorem dJ {s:ℂ} (s_ne_one:s ≠ 1):
    DifferentiableAt ℂ (deriv riemannZeta) s:= by
  exact (tg s_ne_one).deriv.differentiableAt
theorem vw:
    ∃ U ∈ 𝓝 1,BddAbove (norm ∘ (riemannZeta - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})):= by
  have zeta_holc:ax riemannZeta (univ \ {1}):= by
    intro y hy
    exact DifferentiableAt.differentiableWithinAt <| differentiableAt_riemannZeta hy.2
  convert wD univ_mem zeta_holc riemannZeta_residue_one using 6
  simp
theorem pu (f g:ℂ → ℂ) (U:Set ℂ) (p:ℂ)
    (hU_open:IsOpen U)
    (h_eq:EqOn f g (U \ {p})):
    EqOn (deriv f) (deriv g) (U \ {p}):= by
  intro x hx
  apply EventuallyEq.deriv_eq
  filter_upwards [IsOpen.mem_nhds (hU_open.sdiff isClosed_singleton) hx] with t ht using h_eq ht
theorem mQ
    (f:ℂ → ℂ) {U:Set ℂ} {p:ℂ} (hU:IsOpen U) (hp:p ∈ U) (hf:ax f U):
    (deriv f) =O[𝓝[≠] p] (1:ℂ → ℂ):= by
  have U_in_filter:U ∈ 𝓝 p:= by
    exact IsOpen.mem_nhds hU hp
  have T:= (analyticOn_iff_differentiableOn hU).mpr hf
  have T2:ContDiffOn ℂ 1 f U:=
      DifferentiableOn.contDiffOn hf hU
  have T3:ContinuousOn (fun x ↦ ((deriv f) x)) U:= by
    apply T2.continuousOn_deriv_of_isOpen hU (by simp)
  have T4:= T3.continuousAt U_in_filter
  have T5:(deriv f) =O[𝓝 p] (1:ℂ → ℂ):=
    T4.norm.isBoundedUnder_le.isBigO_one ℂ
  exact Asymptotics.IsBigO.mono T5 inf_le_left
theorem oK {g:ℂ → ℂ} (A p x:ℂ) (hg:DifferentiableAt ℂ g x):
    deriv ((fun _ ↦ A) + g * fun s ↦ s - p) x = deriv g x * (x - p) + g x:= by
  rw [deriv_add (by fun_prop) (by fun_prop),deriv_const,deriv_mul hg (by fun_prop)]
  simp
lemma x6 {x p:ℂ} (hp:x ≠ p):
  deriv (fun z => (z - p)⁻¹) x = -((x - p) ^ 2)⁻¹:= by
  rw [deriv_fun_inv'' (by fun_prop) (by grind)]
  simp
  field
theorem oL (f:ℂ → ℂ) (A x p:ℂ)
    (hf:DifferentiableAt ℂ f x) (hp:x ≠ p):
    deriv (f - (fun z ↦ A * (z - p)⁻¹)) x = deriv f x + A * ((x - p) ^ 2)⁻¹:= by
  have h1:DifferentiableAt ℂ (fun z => (z - p)⁻¹) x:= by
    fun_prop (disch:= grind)
  rw [deriv_sub hf (h1.const_mul A),deriv_const_mul A h1,x6 hp]
  ring
theorem v0 {f:ℂ → ℂ} {p:ℂ} {U:Set ℂ}
    (U_in_nhds:U ∈ 𝓝 p) {A:ℂ} (A_ne_zero:A ≠ 0)
    (f_near_p:BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))):
    ∃ V ∈ 𝓝 p,IsOpen V ∧ ∀ s ∈ V \ {p},f s ≠ 0:= by
  have h_decomp:∀ s,f s = (f s - A * (s - p)⁻¹) + A * (s - p)⁻¹:= by
    intro s
    ring
  obtain ⟨M,hM⟩:= f_near_p
  have A_norm_pos:0 < ‖A‖:= norm_pos_iff.mpr A_ne_zero
  let δ:= ‖A‖ / (‖M‖ + 1)
  have δ_pos:0 < δ:= by
    refine div_pos A_norm_pos (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)
  obtain ⟨V,hV_open,hV_mem,hV_sub⟩:∃ V,IsOpen V ∧ p ∈ V ∧ V ⊆ U ∩ Metric.ball p δ:= by
    obtain ⟨W,hW_sub,hW_open,hW_mem⟩:= mem_nhds_iff.mp U_in_nhds
    let V:= W ∩ Metric.ball p δ
    have VNp:V ∈ 𝓝 p:= (𝓝 p).inter_mem (IsOpen.mem_nhds hW_open hW_mem)
      (Metric.ball_mem_nhds p δ_pos)
    exact ⟨V,IsOpen.inter hW_open Metric.isOpen_ball,mem_of_mem_nhds VNp,
      inter_subset_inter_left _ hW_sub⟩
  use V,mem_nhds_iff.mpr ⟨V,subset_refl V,hV_open,hV_mem⟩,hV_open
  intro s hs
  have hs_in_U:s ∈ U:= hV_sub hs.1 |>.1
  have hs_near_p:dist s p < δ:= hV_sub hs.1 |>.2
  have hs_ne_p:s ≠ p:= hs.2
  rw [h_decomp s]
  have bound_first:‖f s - A * (s - p)⁻¹‖ ≤ M:= by
    apply hM
    exact ⟨s,⟨hs_in_U,hs_ne_p⟩,rfl⟩
  have large_second:‖M‖ + 1 < ‖A * (s - p)⁻¹‖:= by
    rw [norm_mul,norm_inv,← div_eq_mul_inv]
    rw [lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs_ne_p))]
    rw [mul_comm,← lt_div_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)]
    rw [dist_eq_norm_sub] at hs_near_p
    exact hs_near_p
  by_contra h_zero
  rw [add_eq_zero_iff_eq_neg] at h_zero
  rw [h_zero,norm_neg] at bound_first
  have:‖M‖ + 1 < ‖M‖:= (lt_of_lt_of_le (lt_of_lt_of_le large_second bound_first)
    (Real.le_norm_self M))
  norm_num at this
theorem wv {f:ℂ → ℂ} {p:ℂ} {U:Set ℂ}
    (U_is_open:IsOpen U)
    (non_zero:∀ x ∈ U \ {p},f x ≠ 0)
    (holc:ax f (U \ {p}))
    (U_in_nhds:U ∈ 𝓝 p) {A:ℂ} (A_ne_zero:A ≠ 0)
    (f_near_p:BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))):
    (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1:ℂ → ℂ):= by
  have simpleHolo:ax (fun s ↦ A / (s - p)) (U \ {p}):= by
    apply DifferentiableOn.mono (t:= {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by rw [sub_ne_zero];exact hx
    · rintro s ⟨_,hs⟩;exact hs
  have f_minus_pole_is_holomorphic:ax (f - (fun s ↦ A * (s - p)⁻¹)) (U \ {p}):= by
    exact (DifferentiableOn.sub_iff_right holc).mpr simpleHolo
  let ⟨g,⟨g_is_holomorphic,g_is_f_minus_pole⟩⟩:= dI
    U_in_nhds f_minus_pole_is_holomorphic f_near_p
  let h:= (fun _ ↦ A) + g * (fun (s:ℂ) ↦ (s - p))
  have linear_is_holomorphic:ax (fun (s:ℂ) ↦ (s - p)) U:= by
    exact DifferentiableOn.sub_const differentiableOn_id p
  have h_is_holomorphic:ax h U:= by
    have T:= DifferentiableOn.mul g_is_holomorphic linear_is_holomorphic
    exact DifferentiableOn.const_add A T
  have h_continuous:ContinuousOn h U:=
    by exact DifferentiableOn.continuousOn h_is_holomorphic
  have deriv_h_identity:∀x ∈ (U \ {p}),(deriv h) x = f x + (deriv f x) * (x - p):= by
    intro x x_in_u_not_p
    have x_in_u:x ∈ U:= by exact Set.mem_of_mem_sdiff x_in_u_not_p
    have x_not_p:x ≠ p:= by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2
    have weird:U ∈ 𝓝 x:= by
      exact IsOpen.mem_nhds (U_is_open) (x_in_u)
    rw [oK,← g_is_f_minus_pole x_in_u_not_p,
      ← pu _ _ U p U_is_open g_is_f_minus_pole x_in_u_not_p,
      oL]
    · simp only [Pi.sub_apply]
      have:= sub_ne_zero_of_ne x_not_p
      field_simp
      ring
    · apply holc.differentiableAt
      exact Filter.inter_mem weird <| compl_singleton_mem_nhds x_not_p
    · exact x_not_p
    · exact g_is_holomorphic.differentiableAt weird
  have h_identity:∀x ∈ (U \ {p}),h x = (f x) * (x - p):= by
    intro x x_in_u_not_p
    have hyp_x_not_p:x ≠ p:= by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2
    simp only [h,Pi.add_apply,Pi.mul_apply]
    rw [← g_is_f_minus_pole x_in_u_not_p]
    simp only [Pi.sub_apply]
    field [sub_ne_zero.mpr hyp_x_not_p]
  have log_deriv_f_plus_pole_equal_log_deriv_h:
      EqOn (deriv f * f⁻¹ + fun s ↦ (s - p)⁻¹) ((deriv h) * h⁻¹) (U \ {p}):= by
    simp only [Set.mem_sdiff,mem_singleton_iff,ne_eq,and_imp,Function.comp_apply,Pi.sub_apply,
      DifferentiableOn.sub_iff_right,differentiableOn_const,DifferentiableOn.fun_sub_iff_left,
      holc] at *
    intro x hyp_x
    have x_not_p:x ≠ p:= by
      exact ((Set.mem_sdiff x).mp hyp_x).2
    have x_in_u:x ∈ U:= by exact Set.mem_of_mem_sdiff hyp_x
    simp only [Pi.add_apply,Pi.mul_apply,Pi.inv_apply]
    rw [deriv_h_identity _ x_in_u x_not_p,h_identity _ x_in_u x_not_p]
    field [sub_ne_zero.mpr x_not_p,non_zero x (x_in_u) x_not_p]
  have h_inv_bounded:
      h⁻¹ =O[𝓝[≠] p] (1:ℂ → ℂ):= by
    have:ContinuousAt h⁻¹ p:= by
      apply ContinuousOn.continuousAt h_continuous U_in_nhds |>.inv₀
      simp [h,A_ne_zero]
    exact Asymptotics.IsBigO.mono (this.norm.isBoundedUnder_le.isBigO_one ℂ) inf_le_left
  have h_deriv_bounded:
        (deriv h) =O[𝓝[≠] p] (1:ℂ → ℂ):=
          mQ h U_is_open
            (by exact mem_of_mem_nhds U_in_nhds) h_is_holomorphic
  have h_log_deriv_bounded:
    ((deriv h) * h⁻¹) =O[𝓝[≠] p] (1:ℂ → ℂ):= by
      have T:= Asymptotics.IsBigO.mul h_deriv_bounded h_inv_bounded
      exact IsBigO.of_const_mul_right T
  have u_not_p_in_filter:U \ {p} ∈ 𝓝[≠] p:= by
    exact sdiff_mem_nhdsWithin_compl U_in_nhds {p}
  have T:= Set.EqOn.eventuallyEq_of_mem log_deriv_f_plus_pole_equal_log_deriv_h u_not_p_in_filter
  exact EventuallyEq.trans_isBigO T h_log_deriv_bounded
theorem wW {f:ℂ → ℂ} {p:ℂ} {U:Set ℂ}
    (non_zero:∀ x ∈ U \ {p},f x ≠ 0)
    (holc:ax f (U \ {p}))
    (U_in_nhds:U ∈ 𝓝 p) {A:ℂ} (A_ne_zero:A ≠ 0)
    (f_near_p:BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))):
    (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1:ℂ → ℂ):=
    by
      let ⟨U',⟨a,b,c⟩⟩:= mem_nhds_iff.mp U_in_nhds
      have W:(U' \ {p}) ⊆ U':= by
        exact Set.sdiff_subset
      have T:(U' \ {p}) ⊆ (U \ {p}):= by
        exact Set.sdiff_subset_sdiff a (subset_refl _)
      refine wv b ?_ ?_ (IsOpen.mem_nhds b c) A_ne_zero ?_
      · intro x hyp_x
        exact non_zero x <| T hyp_x
      · exact DifferentiableOn.mono holc T
      · exact (f_near_p.mono (image_mono (Set.sdiff_subset_sdiff a (subset_refl _))))
lemma vS {f:ℂ → ℂ} {p:ℂ}
    {U:Set ℂ} (hU:U ∈ 𝓝 p) (bdd:BddAbove (norm ∘ f '' (U \ {p}))):
    f =O[𝓝[≠] p] (1:ℂ → ℂ):= by
  dsimp [BddAbove,upperBounds] at bdd
  rcases bdd with ⟨C,hC⟩
  have h:∀ x ∈ U \ {p},‖f x‖ ≤ C:= by
    intro x hx
    have fx_is_norm:‖f x‖ ∈ norm ∘ f ''(U \ {p}):= by
      exact ⟨x,hx,rfl⟩
    exact hC fx_is_norm
  rw [Asymptotics.isBigO_iff]
  use C
  rw [eventually_nhdsWithin_iff]
  simp only [Set.mem_sdiff,mem_singleton_iff,and_imp,mem_compl_iff,Pi.one_apply,one_mem,
    CStarRing.norm_of_mem_unitary,mul_one] at h ⊢
  filter_upwards [hU] using h
theorem v3 {f:ℂ → ℂ} {p:ℂ} {U:Set ℂ}
    (non_zero:∀ x ∈ U \ {p},f x ≠ 0)
    (holc:ax f (U \ {p}))
    (U_in_nhds:U ∈ 𝓝 p) {A:ℂ} (A_ne_zero:A ≠ 0)
    (f_near_p:BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))):
    ∃ V ∈ 𝓝 p,BddAbove (norm ∘ (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) '' (V \ {p})):= by
  apply mq
  exact wW non_zero holc U_in_nhds A_ne_zero f_near_p
theorem yJ {f g:ℂ → ℂ} {p:ℂ} {U:Set ℂ}
    (g_holc:ax g U) (U_in_nhds:U ∈ 𝓝 p) {A:ℂ}
    (f_near_p:(f - (fun s ↦ A * (s - p)⁻¹)) =O[𝓝[≠] p] (1:ℂ → ℂ)):
    (f * g - (fun s ↦ A * g p * (s - p)⁻¹)) =O[𝓝[≠] p] (1:ℂ → ℂ):= by
  have:(f * g - fun s ↦ A * g p * (s - p)⁻¹)
      = (f - A • fun s ↦ (s - p)⁻¹) * g + fun s ↦ (A * (g s - g p) / (s - p)):= by
    ext;simp;ring
  rw[this]
  have p_in_U:p ∈ U:= mem_of_mem_nhds U_in_nhds
  refine Asymptotics.IsBigO.add ?_ ?_
  · rw[← mul_one (1:ℂ → ℂ)]
    refine Asymptotics.IsBigO.mul f_near_p ?_
    have g_cont:ContinuousAt g p:= by
      exact (g_holc.continuousOn.continuousWithinAt p_in_U).continuousAt U_in_nhds
    have:= g_cont.norm.isBoundedUnder_le.isBigO_one ℂ
    exact IsBigO.mono this inf_le_left
  ·
    suffices (fun s ↦ A * ((s - p)⁻¹ * (g s - g p))) =O[𝓝[≠] p] 1 by
      convert! this using 2
      rw[div_eq_mul_inv]
      ring
    apply Asymptotics.IsBigO.const_mul_left
    have g_diff:HasDerivAt g (deriv g p) p:=
        (DifferentiableOn.differentiableAt g_holc U_in_nhds).hasDerivAt
    rw [hasDerivAt_iff_isLittleO] at g_diff
    apply Asymptotics.IsLittleO.isBigO at g_diff
    have:(fun x' ↦ deriv g p * (x' - p)) =O[𝓝 p] fun x' ↦ x' - p:= by
      apply Asymptotics.IsBigO.const_mul_left
      exact Asymptotics.isBigO_refl (fun x ↦ x - p) (𝓝 p)
    have h1:= g_diff.add this
    have h2:(fun x ↦ g x - g p) =O[𝓝 p] fun x' ↦ x' - p:= by
      convert! h1 using 2
      simp
      ring
    refine (Asymptotics.isBigO_mul_iff_isBigO_div ?_).mpr ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_compl_iff,mem_singleton_iff] at hx
      exact inv_ne_zero (sub_ne_zero.mpr hx)
    · simp only [div_inv_eq_mul]
      refine Asymptotics.IsBigO.mono ?_ inf_le_left
      simpa
theorem kf:
    ∃ U ∈ 𝓝 1,BddAbove (norm ∘ (-((deriv riemannZeta) / riemannZeta) - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})):= by
  obtain ⟨U,U_in_nhds,hU⟩:= vw
  have hU':BddAbove (norm ∘ (riemannZeta - fun s ↦ 1 * (s - 1)⁻¹) '' (U \ {1})):= by
    simp only [Function.comp_apply,Pi.sub_apply,one_mul] at hU ⊢
    exact hU
  obtain ⟨V,V_in_nhds,V_is_open,hV⟩:= v0 U_in_nhds one_ne_zero hU'
  let W:= V ∩ interior U
  have hW:∀ s ∈ W \ {1},riemannZeta s ≠ 0:= by
    intro s hs
    have s_in_V_diff:s ∈ V \ {1}:= ⟨hs.1.1,hs.2⟩
    exact hV s s_in_V_diff
  have ζ_holc:ax riemannZeta (W \ {1}):= by
    intro y hy
    simp only [Set.mem_sdiff,mem_singleton_iff] at hy
    refine DifferentiableAt.differentiableWithinAt ?_
    apply differentiableAt_riemannZeta hy.2
  have W_in_nhds:W ∈ 𝓝 1:= by
    refine inter_mem V_in_nhds ?_
    exact interior_mem_nhds.mpr U_in_nhds
  have:= v3 hW ζ_holc W_in_nhds one_ne_zero
  have HW:BddAbove (norm ∘ (riemannZeta - fun s ↦ (s - 1)⁻¹) '' (W \ {1})):= by
    obtain ⟨c,hc⟩:= bddAbove_def.mp hU
    apply bddAbove_def.mpr
    use c
    rintro y ⟨x,x_in_W,fxy⟩
    apply hc
    exact ⟨x,⟨interior_subset x_in_W.1.2,x_in_W.2⟩,fxy⟩
  simp only [one_mul] at this
  have aux:∀ a,‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖ = ‖(deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹‖:= by
    intro a
    calc ‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖
         = ‖-((deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹)‖:= by ring_nf
       _ = ‖(deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹‖:= by rw [norm_neg]
  simp only [Function.comp_apply,Pi.sub_apply] at hU
  simp only [Function.comp_apply,Pi.sub_apply,Pi.neg_apply,Pi.div_apply,aux]
  apply this HW
theorem n3:
    (-(deriv riemannZeta) / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1:ℂ → ℂ):= by
  obtain ⟨U,hU,bdd⟩:= kf
  convert vS hU bdd using 2
  rw [neg_div]
noncomputable def fW (N:ℕ) (s:ℂ):ℂ:=
  (∑ n ∈ Finset.range (N + 1),1 / (n:ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) / (x:ℂ) ^ (s + 1)
lemma vx (N:ℕ) (s:ℂ):fW N s =
    (∑ n ∈ Finset.range (N + 1),1 / (n:ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-(s + 1))):= by
  simp_rw [fW,gx];ring
lemma Real.differentiableAt_cpow_const_of_ne (s:ℂ) {x:ℝ} (xpos:0 < x):
    DifferentiableAt ℝ (fun (x:ℝ) ↦ (x:ℂ) ^ s) x:= by
  apply DifferentiableAt.comp_ofReal (e:= fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])
lemma Complex.one_div_cpow_eq {s:ℂ} {x:ℝ} (x_ne:x ≠ 0):
    1 / (x:ℂ) ^ s = (x:ℂ) ^ (-s):= by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne,neg_add_cancel,cpow_zero]
lemma wt {φ:ℝ → ℂ} {a b:ℝ} (apos:0 ≤ a) (a_lt_b:a < b)
    (φDiff:∀ x ∈ [[a,b]],HasDerivAt φ (deriv φ x) x)
    (derivφCont:ContinuousOn (deriv φ) [[a,b]]):
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,φ n =
      (∫ x in a..b,φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b,(⌊x⌋ + 1 / 2 - x) * deriv φ x:= by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert fJ apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x:ℝ) in a..b,(↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t:ℝ) in a..b,deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le,mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring
lemma nK {a b:ℕ} (ha:a ∈ Ioo 0 b) {x:ℝ} (x_in:x ∈ [[(a:ℝ),b]]):
    0 < x:= by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le),mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1:(0:ℝ) < a)]
lemma x9 {a b:ℕ} {s:ℂ} (s_ne_one:s ≠ 1) (ha:a ∈ Ioo 0 b):
    (∫ (x:ℝ) in a..b,1 / (x:ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s):= by
  convert integral_cpow (a:= a) (b:= b) (r:= -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
    exact (nK ha hx).ne'
  · norm_cast;ring_nf
  · right;refine ⟨(by grind),?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| nK ha hx
lemma v7 {s:ℂ} {x:ℝ} (xpos:0 < x):
    HasDerivAt (fun (t:ℝ) ↦ 1 / (t:ℂ) ^ s) (deriv (fun (t:ℝ) ↦ 1 / (t:ℂ) ^ s) x) x:= by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff,xpos.ne'])
lemma qU {s:ℂ} (s_ne_zero:s ≠ 0) {x:ℝ} (xpos:0 < x):
    deriv (fun (t:ℝ) ↦ 1 / (t:ℂ) ^ s) x = (fun (x:ℝ) ↦ -s * (x:ℂ) ^ (-(s + 1))) x:= by
  let r:= -s - 1
  have r_add1_ne_zero:r + 1 ≠ 0:= fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero,r] at hr
  have r_ne_neg1:r ≠ -1:= fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv:= hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have:= hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero:(y:ℂ) = 0
    · simp only [y_zero,ne_eq,s_ne_zero,not_false_eq_true,zero_cpow,div_zero,
      r_add1_ne_zero,zero_div,mul_zero]
    · have:(y:ℂ) ^ s ≠ 0:= fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div,sub_add_cancel,cpow_neg,neg_mul,r]
      field_simp
  · simp only [r]
    ring_nf
lemma th {s:ℂ} (s_ne_zero:s ≠ 0) {a b:ℕ} (ha:a ∈ Ioo 0 b):
    ContinuousOn (deriv (fun (t:ℝ) ↦ 1 / (t:ℂ) ^ s)) [[a,b]]:= by
  have:EqOn _ (fun (t:ℝ) ↦ -s * (t:ℂ) ^ (-(s + 1))) [[a,b]]:=
    fun x hx ↦ qU s_ne_zero <| nK ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c:= -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| nK ha hx
lemma yA {a b:ℕ} {s:ℂ} (s_ne_one:s ≠ 1) (s_ne_zero:s ≠ 0) (ha:a ∈ Ioo 0 b):
    ∑ n ∈ Finset.Ioc a b,1 / (n:ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b,(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-(s + 1)):= by
  let φ:= fun (x:ℝ) ↦ 1 / (x:ℂ) ^ s
  let φ':= fun (x:ℝ) ↦ -s * (x:ℂ) ^ (-(s + 1))
  have xpos:∀ x ∈ [[(a:ℝ),b]],0 < x:= fun x hx ↦ nK ha hx
  have φDiff:∀ x ∈ [[(a:ℝ),b]],HasDerivAt φ (deriv φ x) x:=
    fun x hx ↦ v7 (xpos x hx)
  have φderiv:∀ x ∈ [[(a:ℝ),b]],deriv φ x = φ' x:= by
    exact fun x hx ↦ qU s_ne_zero (xpos x hx)
  have derivφCont:ContinuousOn (deriv φ) [[a,b]]:= th s_ne_zero ha
  convert wt (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast,Nat.floor_natCast,← intervalIntegral.integral_const_mul]
    simp_rw [mul_div,← mul_div,φ,x9 s_ne_one ha]
    conv => rhs;rw [sub_eq_add_neg]
    congr;any_goals norm_cast;simp only [one_div,add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg,intervalIntegral.integral_congr]
    simp only [φ,one_div] at φderiv
    intro x hx;simp_rw [φderiv x hx,φ'];ring_nf
lemma pI {a b x:ℝ} (apos:0 < a) (hx:x ∈ Icc a b):0 < x:=
  lt_of_lt_of_le apos hx.1
lemma q3 {a b x:ℝ} (apos:0 < a) (a_lt_b:a < b) (hx:x ∈ [[a,b]]):0 < x:=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1
lemma xx {a b:ℝ} {c:ℝ} (apos:0 < a) (a_lt_b:a < b)
    (h:c ≠ 0 ∧ 0 ∉ [[a,b]]):
    ∫ (x:ℝ) in a..b,1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c:= by
  rw [(by ring:(a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have:= integral_rpow (a:= a) (b:= b) (r:= -c-1) (Or.inr ⟨by simp [h.1],h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have:0 ≤ x:= (q3 apos a_lt_b hx).le
  simp [o4 _ _ _ this,sub_eq_add_neg,add_comm]
lemma iH (x:ℝ):‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2:=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]),(by linarith [Int.floor_le x])⟩
lemma w9 (x:ℝ) (hx:0 < x) (s:ℂ):
      ‖(⌊x⌋ + 1 / 2 - (x:ℝ)) / (x:ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re):= by
  simp_rw [norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hx,← norm_real]
  simp
lemma xw {a b:ℝ} (apos:0 < a) (a_lt_b:a < b) {s:ℂ}:
  ∫ (x:ℝ) in a..b,‖(↑⌊x⌋ + (1:ℝ) / 2 - ↑x) / (x:ℂ) ^ (s + 1)‖ =
    ∫ (x:ℝ) in a..b,|⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re:= by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ w9 x (q3 apos a_lt_b hx) s
lemma w8 {a b:ℝ} (apos:0 < a) {s:ℂ} (x:ℝ)
  (h:x ∈ Icc a b):|↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1):= by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (iH x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (pI apos h)
lemma tG {a b:ℝ} (apos:0 < a) (a_lt_b:a < b) {s:ℂ} (σpos:0 < s.re):
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b:= by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| pI apos hx)
  · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [pI apos hx]
open MeasureTheory in
lemma io:Measurable fun (u:ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u:= by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
open MeasureTheory in
lemma w7 {a b:ℝ} {s:ℂ}:
    let g:ℝ → ℝ:= fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)):= by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp io
lemma w6 {a b:ℝ} (apos:0 < a) (a_lt_b:a < b) {s:ℂ} (σpos:0 < s.re):
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b:= by
  set g:ℝ → ℝ:= (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply tG apos a_lt_b σpos |>.mono_fun w7 ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs,one_div,norm_inv,abs_div,_root_.abs_abs]
  conv => rw [div_eq_mul_inv,← one_div];rhs;rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (iH x) <| by norm_num
lemma xv {a b:ℝ} (apos:0 < a) (a_lt_b:a < b) {s:ℂ} (σpos:0 < s.re):
  ∫ (x:ℝ) in a..b,|⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x:ℝ) in a..b,1 / x ^ (s.re + 1):= by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact w8 apos
  · exact w6 apos a_lt_b σpos
  · exact tG apos a_lt_b σpos
lemma yc {a b:ℝ} (apos:0 < a) (a_lt_b:a < b) {s:ℂ} (σpos:0 < s.re):
    ∫ x in a..b,‖(⌊x⌋ + 1 / 2 - x) / (x:ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re:= by
  calc
    _ = ∫ x in a..b,|(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re:= xw apos a_lt_b
    _ ≤ ∫ x in a..b,1 / x ^ (s.re + 1):= xv apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re:= ?_
  refine xx (c:= s.re) apos a_lt_b ⟨ne_of_gt σpos,?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| q3 apos a_lt_b h
lemma Finset.Ioc_eq_Ico (M N:ℕ):Finset.Ioc N M = Finset.Ico (N + 1) (M + 1):= by
  ext a;simp only [Finset.mem_Ioc,Finset.mem_Ico];constructor <;> intro ⟨h₁,h₂⟩ <;> omega
lemma Finset.Icc_eq_Ico (M N:ℕ):Finset.Icc N M = Finset.Ico N (M + 1):= by
  ext a;simp only [Finset.mem_Icc,Finset.mem_Ico];constructor <;> intro ⟨h₁,h₂⟩ <;> omega
lemma s7 {N:ℕ} {f:ℕ → ℂ} (hf:Summable f):
    Tendsto (fun (k:ℕ) ↦ ∑ n ∈ Finset.Ico N k,f n) atTop (𝓝 (∑' (n:ℕ),f (n + N))):= by
  have:= Summable.hasSum_iff_tendsto_nat hf (m:= ∑' (n:ℕ),f n) |>.mp hf.hasSum
  have const:= tendsto_const_nhds (α:= ℕ) (x:= ∑ i ∈ Finset.range N,f i) (f:= atTop)
  have:= Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N,add_comm,add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith
lemma Complex.cpow_tendsto {s:ℂ} (s_re_gt:1 < s.re):
    Tendsto (fun (x:ℕ) ↦ (x:ℂ) ^ (1 - s)) atTop (𝓝 0):= by
  have one_sub_s_re_ne:(1 - s).re ≠ 0:= by simp only [sub_re,one_re];linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re,one_re,neg_sub]:(1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop;simp [s_re_gt]
lemma Complex.cpow_inv_tendsto {s:ℂ} (hs:0 < s.re):
    Tendsto (fun (x:ℕ) ↦ ((x:ℂ) ^ s)⁻¹) atTop (𝓝 0):= by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv,Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
lemma vn:∃ C,∀ (x:ℝ),‖⌊x⌋ + 1 / 2 - x‖ ≤ C:= by
  use 1 / 2;exact iH
lemma yx {N:ℕ} {s:ℂ} (s_re_gt:1 < s.re):
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k,1 / (n:ℂ) ^ s) atTop
    (𝓝 (∑' (n:ℕ),1 / (n + N + 1:ℂ) ^ s)):= by
  let f:= fun (n:ℕ) ↦ 1 / (n:ℂ) ^ s
  have hf:= summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert s7 (f:= fun n ↦ f (n + 1)) (N:= N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr;ext n;simp only [one_div,Nat.cast_add,Nat.cast_one,f]
  · rwa [summable_nat_add_iff (k:= 1)]
lemma ej {N:ℕ} (N_pos:0 < N) {s:ℂ} (s_re_gt:0 < s.re):
    MeasureTheory.IntegrableOn (fun (x:ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume:= by
  obtain ⟨c,hc⟩:= vn
  apply MeasureTheory.Integrable.bdd_mul (c:= c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc;simp only [← Complex.norm_real];simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
lemma yy {N:ℕ} (N_pos:0 < N) {s:ℂ} (s_re_gt:1 < s.re):
    ∑' (n:ℕ),1 / (n + N + 1:ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-(s + 1)):= by
  have s_ne_zero:s ≠ 0:= fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one:s ≠ 1:= fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X:= ℂ) (Y:= ℕ) (l:= atTop)
    (f:= fun k ↦ ((k:ℂ) ^ (1 - s) - (N:ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x:ℝ) in (N:ℝ)..k,(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-(s + 1)))
    (b:= (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁:= fun (k:ℕ) ↦ ∑ n ∈ Finset.Ioc N k,1 / (n:ℂ) ^ s) (l₁:= atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact yA (a:= N) (b:= k) s_ne_one s_ne_zero ⟨N_pos,hk⟩
    · exact yx s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring:-↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div,one_mul,one_div,(by congr;ring:𝓝 (0:ℂ) = 𝓝 ((0:ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div,one_mul,one_div,cpow_neg];exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a:= N)
        (b:= (fun (n:ℕ) ↦ (n:ℝ)))
        (ej N_pos <| by positivity) tendsto_natCast_atTop_atTop
open MeasureTheory in
lemma vo (N:ℕ) (Npos:1 ≤ N) {σ t:ℝ} (σpos:0 < σ):
    ‖∫ x in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) / (x:ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ:= by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x:= atTop (α:= ℝ)) (f:= fun (t:ℝ) ↦ ∫ (x:ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x:ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ:= volume) (l:= atTop) (b:= id)
      (f:= fun (x:ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x:ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N:ℝ))]
      intro u hu
      simp only [id_eq,intervalIntegral.integral_of_le hu,norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx;beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! ej (s:= σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv,cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1:ℝ)] with t ht
    have:(N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ:=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! yc (a:= N) (b:= t) (by positivity) (by linarith) ?_ <;> simp [σpos]
lemma wl (N:ℕ) (Npos:1 ≤ N) {σ t:ℝ} (hσ:σ ∈ Ioc 0 2) (ht:2 ≤ |t|):
    ‖(σ + t * I) * ∫ x in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) / (x:ℂ) ^ ((σ + t * I) + 1)‖
    ≤ 2 * |t| * N ^ (-σ) / σ:= by
  rw [norm_mul,mul_div_assoc]
  rw [Set.mem_Ioc] at hσ
  apply mul_le_mul ?_ (vo N Npos hσ.1) (norm_nonneg _) (by positivity)
  refine le_trans (by apply norm_add_le) ?_
  simp only [Complex.norm_of_nonneg hσ.1.le,Complex.norm_mul,norm_real,Real.norm_eq_abs,norm_I,
    mul_one]
  linarith [hσ.2]
lemma uc:IsOpen {z:ℂ | z ≠ 1 ∧ 0 < z.re}:= by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g:= fun (z:ℂ) ↦ z.re) (by continuity) (by continuity)
open MeasureTheory in
lemma mx {r:ℝ} (rneg:r < 0) {N:ℕ} (Npos:0 < N):
    IntegrableOn (fun (x:ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N:= by
  apply IntegrableOn.mono_set (hst:= Set.Ioi_subset_Ici <| le_refl (N:ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g:= fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx;left;contrapose! Npos with h;exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx;simp only [id_eq];contrapose! Npos with h;exact_mod_cast h ▸ mem_Ici.mp hx
  · have:= isLittleO_log_rpow_atTop (r:= -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually,Filter.eventually_atTop] at this
    obtain ⟨C,hC⟩:= this
    have hh:= hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have:= Filter.eventually_atTop.mp hh
    obtain ⟨x₀,hx₀⟩:= this
    filter_upwards [hh,Filter.mem_atTop x₀,Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul,Real.norm_eq_abs,_root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos:0 < y:= by linarith
    have:y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2):= by
      rw [← Real.rpow_add y_pos];ring_nf
    rw [this,abs_mul]
    have y_gt:y ≥ x₀:= by linarith
    have:= hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc,mul_comm C,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc:= this) (a:= |y ^ (r - 1)|) (ha:= by simp)
  · have:= integrableOn_Ioi_rpow_iff (s:= r / 2 - 1) (t:= N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1
open MeasureTheory in
lemma oE {N:ℕ} (Npos:0 < N) {s:ℂ} (s_re_gt:0 < s.re):
    IntegrableOn (fun (x:ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume:= by
  simp_rw [mul_assoc]
  obtain ⟨c,hc⟩:= vn
  apply Integrable.bdd_mul (c:= c) ?_ ?_ ?_
  · simp only [neg_add_rev,mul_neg,add_comm,← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane];linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx;simp only [id_eq];linarith [mem_Ioi.mp hx]
    · simp only [norm_mul,norm_real]
      have:= mx (r:= -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff,norm_eq_zero,Real.log_eq_zero]
      left
      have xpos:0 < x:= by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos,Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x;simp only [← Complex.norm_real];simp
open MeasureTheory in
lemma se {N:ℕ} (Npos:0 < N) {s:ℂ} (hs:s ∈ {s | 0 < s.re}):
  HasDerivAt (fun z ↦ ∫ x in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-z - 1))
    (∫ x in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (- s - 1) * (- Real.log x)) s:= by
  simp only [mem_setOf_eq] at hs
  set f:ℝ → ℂ:= fun x ↦ (⌊x⌋:ℂ) + 1 / 2 - x
  set F:ℂ → ℝ → ℂ:= fun s x ↦ (x:ℂ) ^ (- s - 1) * f x
  set F':ℂ → ℝ → ℂ:= fun s x ↦ (x:ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε:= s.re / 2
  have ε_pos:0 < ε:= by aesop
  set bound:ℝ → ℝ:= fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ:Measure ℝ:= volume.restrict (Ioi (N:ℝ))
  have hF_meas:∀ᶠ (z:ℂ) in 𝓝 s,AEStronglyMeasurable (F z) μ:= by
    have:{z:ℂ | 0 < z.re} ∈ 𝓝 s:= by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re},fun ⦃a⦄ a ↦ a,isOpen_lt continuous_const Complex.continuous_re,hs⟩
    filter_upwards [this] with z hz
    convert! ej Npos hz |>.aestronglyMeasurable using 1
    simp only [F,f];ext x;ring_nf
  have hF_int:Integrable (F s) μ:= by
    convert! ej Npos hs |>.integrable using 1
    simp only [F,f];ext x;ring_nf
  have hF'_meas:AEStronglyMeasurable (F' s) μ:= by
    convert! oE Npos hs |>.aestronglyMeasurable using 1
    simp only [F',f];ext x;ring_nf
  have IoiSubIoi1:(Ioi (N:ℝ)) ⊆ {x | 1 < x}:=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast];omega) <| mem_Ioi.mp hx
  have measSetIoi1:MeasurableSet {x:ℝ | 1 < x}:= (isOpen_lt' 1).measurableSet
  have h_bound1:
    ∀ᵐ (x:ℝ) ∂volume.restrict {x | 1 < x},∀ z ∈ Metric.ball s ε,‖F' z x‖ ≤ bound x:= by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F',f,bound]
    calc _ = ‖(x:ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖:= by
            simp only [mul_neg,one_div,neg_mul,norm_neg,norm_mul,norm_real,Real.norm_eq_abs,
              ← (by simp:(((⌊x⌋ + 2⁻¹ - x):ℝ):ℂ) = (⌊x⌋:ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖:= ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)|:= by simp
         _ ≤ _:= ?_
    · congr! 2
      simp only [Real.norm_eq_abs,norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re,neg_re,one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm,← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball,ε,Complex.dist_eq] at hz
      apply le_trans (b:= 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (iH _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul,Real.abs_rpow_of_nonneg (by linarith:0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left;exact hx.le)
        have:= abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re,neg_le_sub_iff_le_add,tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound:∀ᵐ x ∂μ,∀ z ∈ Metric.ball s ε,‖F' z x‖ ≤ bound x:= by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable:Integrable bound μ:= by
    simp only [bound]
    convert! mx (r:= -s.re / 2) (by linarith) Npos using 0
  have h_diff:∀ᵐ x ∂μ,∀ z ∈ Metric.ball s ε,HasDerivAt (fun w ↦ F w x) (F' z x) z:= by
    simp only [F,F',f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1,self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c:= fun (w:ℂ) ↦ (x:ℂ) ^ (-w-1))
      (c':= (x:ℂ) ^ (-z-1) * -Real.log x) (d:= (⌊x⌋:ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h:= fun w ↦ -w-1) (h':= -1) (h₂:= fun w ↦ x ^ w)
      (h₂':= x ^ (-z-1) * Real.log x) (x:= z) ?_ ?_ using 0
    · simp only [mul_neg,mul_one];congr! 2
    · convert! HasDerivAt.const_cpow (c:= (x:ℂ)) (f:= fun w ↦ w) (f':= 1) (x:= -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one,mul_eq_mul_left_iff,cpow_eq_zero_iff,ofReal_eq_zero,ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball,ε,Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have:= (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re,neg_re,one_re,neg_le_sub_iff_le_add,le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:= F) (F':= F') (x₀:= s)
    (s:= Metric.ball s ε) (bound:= bound) (μ:= μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a;simp only [one_div,F,f];ring_nf
  · simp only [one_div,mul_neg,neg_mul,neg_inj,F',f];ring_nf
noncomputable def ζ₀' (N:ℕ) (s:ℂ):ℂ:=
    ∑ n ∈ Finset.range (N + 1),-1 / (n:ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (- s - 1) * (- Real.log x))
lemma rD {N:ℕ} (Npos:0 < N) (s:ℂ):
    HasDerivAt (fun x:ℂ ↦ -(N:ℂ) ^ (-x) / 2) (-((- Real.log N) * (N:ℂ) ^ (-s)) / 2) s:= by
  convert! hasDerivAt_neg' s |>.const_cpow (c:= N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]
lemma ss (N:ℕ) {z:ℂ} (z_ne_zero:z ≠ 0):
    HasDerivAt (fun z ↦ -(N:ℂ) ^ z / z)
      (((N:ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z:= by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c:= fun z ↦ - (N:ℂ) ^ z) (d:= fun z ↦ z⁻¹)
    (c':= - (N:ℂ) ^ z * Real.log N)
    (d':= - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log,neg_mul,mul_neg,neg_neg]
    ring_nf
  · simp only [natCast_log,neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c:= (N:ℂ)) (f:= id) (f':= 1) (x:= z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq,mul_one]
  · exact hasDerivAt_inv z_ne_zero
lemma tK {N:ℕ} (Npos:0 < N) {s:ℂ} (reS_pos:0 < s.re) (s_ne_one:s ≠ 1):
    HasDerivAt (fW N) (ζ₀' N s) s:= by
  unfold fW ζ₀'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c:= n) (by aesop) using 1
    all_goals (ring_nf;simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂:= fun z ↦ -(N:ℂ) ^ z / z) (h:= fun z ↦ 1 - z) (h':= -1)
      (h₂':= ((N:ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N:ℝ) * (N:ℂ) ^ (1 - s) / (1 - s)))
      (x:= s) ?_ ?_ using 1
    · ring_nf
    · exact ss N (by rw [sub_ne_zero];exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1;simp
  · convert! rD Npos s using 1;simp only [natCast_log,neg_mul,neg_neg]
  · simp_rw [gx,neg_add,← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| se Npos reS_pos using 1
lemma qL {N:ℕ} (N_pos:0 < N):
    ax (fW N) {s:ℂ | s ≠ 1 ∧ 0 < s.re}:=
  fun _ ⟨hs₁,hs₂⟩ ↦ (tK N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt
lemma kN:
    ax riemannZeta {s:ℂ | s ≠ 1}:= by
  intro z hz
  simp only [mem_setOf_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt
lemma u7:IsPathConnected {z:ℂ | z ≠ 1 ∧ 0 < z.re}:= by
  use (2:ℂ)
  constructor
  · simp
  intro w hw;simp only [ne_eq,mem_setOf_eq] at hw
  by_cases w_im:w.im = 0
  · apply JoinedIn.trans (y:= 1 + I)
    · let f:ℝ → ℂ:= fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont:Continuous f:= by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval,ne_eq,image_subset_iff,preimage_setOf_eq,add_re,mul_re,one_re,
        I_re,add_zero,ofReal_re,one_mul,add_im,one_im,I_im,zero_add,ofReal_im,mul_zero,
        sub_zero,re_ofNat,sub_re,im_ofNat,sub_im,sub_self,f]
      intro x hx;simp only [mem_Icc] at hx
      refine ⟨?_,by linarith⟩
      intro h
      rw [Complex.ext_iff] at h;simp [(by apply And.right;simpa [w_im] using h:x = 0)] at h
    · let f:ℝ → ℂ:= fun t ↦ w * t + (1 + I) * (1 - t)
      have cont:Continuous f:= by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval,ne_eq,image_subset_iff,preimage_setOf_eq,add_re,mul_re,
        ofReal_re,ofReal_im,mul_zero,sub_zero,one_re,I_re,add_zero,sub_re,one_mul,add_im,
        one_im,I_im,zero_add,sub_im,sub_self,f]
      intro x hx;simp only [mem_Icc] at hx
      simp only [mem_setOf_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have:x = 1:= by linarith [(by apply And.right;simpa [w_im] using h:1 - x = 0)]
        rw [Complex.ext_iff,one_re,one_im];exact ⟨by simpa [this,w_im] using h,w_im⟩
      · by_cases hxx:x = 0
        · simp only [hxx];linarith
        · have:0 < x:= lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have:0 ≤ 1 - x:= by linarith
          have:= hw.2
          positivity
  · let f:ℝ → ℂ:= fun t ↦ w * t + 2 * (1 - t)
    have cont:Continuous f:= by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval,ne_eq,image_subset_iff,preimage_setOf_eq,add_re,mul_re,ofReal_re,
      ofReal_im,mul_zero,sub_zero,re_ofNat,sub_re,one_re,im_ofNat,sub_im,one_im,sub_self,
      f]
    intro x hx;simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right;simpa [w_im] using h:x = 0)] at h
    · by_cases hxx:x = 0
      · simp only [hxx];linarith
      · have:0 < x:= lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have:0 ≤ 1 - x:= by linarith
        have:= hw.2
        positivity
lemma wT {N:ℕ} (N_pos:0 < N) {s:ℂ} (reS_pos:0 < s.re) (s_ne_one:s ≠ 1):
    fW N s = riemannZeta s:= by
  let f:= riemannZeta
  let g:= fW N
  let U:= {z:ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an:AnalyticOnNhd ℂ f U:= by
    apply (kN.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq,setOf_subset_setOf,and_imp,U]
    exact fun a ha _ ↦ ha
  have g_an:AnalyticOnNhd ℂ g U:= (qL N_pos).analyticOnNhd uc
  have preconU:IsPreconnected U:= by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected uc).mpr u7
  have h2:(2:ℂ) ∈ U:= by simp [U]
  have s_mem:s ∈ U:= by simp [U,reS_pos,s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem:{z:ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ):= by
    apply mem_nhds_iff.mpr
    use {z:ℂ | 1 < z.re}
    simp only [setOf_subset_setOf,imp_self,forall_const,mem_setOf_eq,re_ofNat,
      Nat.one_lt_ofNat,and_true,true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g,zeta_eq_tsum_one_div_nat_cpow hz,vx]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg,← yy N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast
lemma t9 {N:ℕ} (N_pos:0 < N) {s:ℂ} (reS_pos:0 < s.re)
    (s_ne_one:s ≠ 1):
    deriv (fW N) s = (deriv riemannZeta) s:= by
  let U:= {z:ℂ | z ≠ 1 ∧ 0 < z.re}
  have {x:ℂ} (hx:x ∈ U):fW N x = riemannZeta x:= by
    simp only [mem_setOf_eq,U] at hx;exact wT (N:= N) N_pos hx.2 hx.1
  refine deriv_eqOn uc ?_ (by simp [s_ne_one,reS_pos])
  intro x hx
  have hriemannZeta:= kN.mono (by aesop)|>.hasDerivAt (s:= U) <|
    uc.mem_nhds hx
  exact hriemannZeta.hasDerivWithinAt.congr (fun y hy ↦ this hy) (this hx)
lemma zl {α:Type*} [Preorder α] {a b c d:α}:a ≤ b → b ≤ c → c ≤ d → a ≤ d:=
  fun hab hbc hcd ↦ le_trans (le_trans hab hbc) hcd
lemma zk {α:Type*} [Preorder α] {a b c d:α}:a < b → b < c → c < d → a < d:=
  fun hab hbc hcd ↦ lt_trans (lt_trans hab hbc) hcd
lemma yv {E:Type*} [SeminormedAddGroup E] (a:E) (b:E) (c:E) (d:E) (e:E):
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖:= by
  apply le_trans <| norm_add_le (a + b + c + d) e
  simp only [add_le_add_iff_right];apply norm_add₄_le
lemma yu {E:Type*} [SeminormedAddGroup E] (a:E) (b:E) (c:E) (d:E) (e:E)
    (f:E):
    ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖:= by
  apply le_trans <| norm_add_le (a + b + c + d + e) f
  simp only [add_le_add_iff_right];apply yv
lemma yG {α:Type*} {a b c d e f:α} [MulZeroClass α] [Preorder α] [PosMulMono α]
    [MulPosMono α] (h₁:a ≤ b) (h₂:c ≤ d) (h₃:e ≤ f) (c0:0 ≤ c) (b0:0 ≤ b)
    (e0:0 ≤ e):a * c * e ≤ b * d * f:= by
  apply mul_le_mul (mul_le_mul h₁ h₂ c0 b0) h₃ e0 <| mul_nonneg b0 <| le_trans c0 h₂
lemma wk {n:ℕ} {t A σ:ℝ} (Apos:0 < A) (σpos:0 < σ) (n_le_t:n ≤ |t|)
    (σ_ge:(1:ℝ) - A / Real.log |t| ≤ σ):
    ‖(n:ℂ) ^ (-(σ + t * I))‖ ≤ (n:ℝ)⁻¹ * Real.exp A:= by
  set s:= σ + t * I
  by_cases n0:n = 0
  · simp_rw [n0,CharP.cast_eq_zero,inv_zero,zero_mul]
    rw [Complex.zero_cpow ?_]
    · simp
    · exact fun h ↦ σpos.ne' <| zero_eq_neg.mp <| zero_re ▸ h ▸ (by simp [s])
  have n_gt_0:0 < n:= Nat.pos_of_ne_zero n0
  have n_gt_0':(0:ℝ) < (n:ℝ):= Nat.cast_pos.mpr n_gt_0
  have n_ge_1:1 ≤ (n:ℝ):= Nat.one_le_cast.mpr <| Nat.succ_le_of_lt n_gt_0
  calc
    _ = |((n:ℝ) ^ (-σ))|:= ?_
    _ ≤ Real.exp (Real.log n * -σ):= Real.abs_rpow_le_exp_log_mul (n:ℝ) (-σ)
    _ ≤ Real.exp (Real.log n * -(1 - A / Real.log t)):= ?_
    _ ≤ Real.exp (- Real.log n + A):= Real.exp_le_exp_of_le ?_
    _ ≤ _:= by rw [Real.exp_add,Real.exp_neg,Real.exp_log n_gt_0']
  · have:‖(n:ℂ) ^ (-s)‖ = n ^ (-s.re):= norm_cpow_eq_rpow_re_of_pos n_gt_0' (-s)
    rw [this,abs_eq_self.mpr <| Real.rpow_nonneg n_gt_0'.le _];simp [s]
  · apply Real.exp_le_exp_of_le <| mul_le_mul_of_nonneg_left _ <| Real.log_nonneg n_ge_1
    rw [neg_sub,neg_le_sub_iff_le_add,add_comm,← Real.log_abs];linarith
  · simp only [neg_sub,le_neg_add_iff_add_le]
    ring_nf
    conv => rw [mul_comm,← mul_assoc,← Real.log_abs];rhs;rw [← one_mul A]
    gcongr
    by_cases ht1:|t| = 1
    · simp [ht1]
    apply (inv_mul_le_iff₀ ?_).mpr
    · convert! Real.log_le_log n_gt_0' n_le_t using 1;rw [mul_one]
    · exact Real.log_pos <| lt_of_le_of_ne (le_trans n_ge_1 n_le_t) <| fun t ↦ ht1 (t.symm)
lemma bo {t:ℝ} (t_ge:3 ≤ t):1 < Real.log t:=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
lemma jl {A σ t:ℝ} (hA:A ∈ Ioc 0 (1 / 2)) (t_gt:3 < |t|)
    (σ_ge:1 - A / Real.log |t| ≤ σ):
    let N:= ⌊|t|⌋₊;
    0 < N ∧ N ≤ |t| ∧ 1 < Real.log |t| ∧ 1 - A < σ ∧ 0 < σ ∧ σ + t * I ≠ 1:= by
  intro N
  have Npos:0 < N:= Nat.floor_pos.mpr (by linarith)
  have N_le_t:N ≤ |t|:= Nat.floor_le <| abs_nonneg _
  have logt_gt:= bo t_gt.le
  have σ_gt:1 - A < σ:= by
    apply lt_of_lt_of_le ((sub_lt_sub_iff_left (a:= 1)).mpr ?_) σ_ge
    exact (div_lt_iff₀ (by linarith)).mpr <| lt_mul_right hA.1 logt_gt
  refine ⟨Npos,N_le_t,logt_gt,σ_gt,by linarith [hA.2],?_⟩
  contrapose! t_gt
  simp only [Complex.ext_iff,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,
    sub_self,add_zero,one_re,add_im,mul_im,zero_add,one_im] at t_gt
  norm_num [t_gt.2]
lemma mb {A σ t:ℝ} (t_ge:3 < |t|) (σ_ge:1 - A / Real.log |t| ≤ σ):
      |t| ^ (1 - σ) ≤ Real.exp A:= by
  have:|t| ^ (1 - σ) ≤ |t| ^ (A / Real.log |t|):=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  apply le_trans this ?_
  conv => lhs;lhs;rw [← Real.exp_log (by linarith:0 < |t|)]
  rw [div_eq_mul_inv,Real.rpow_mul (by positivity),← Real.exp_mul,← Real.exp_mul,mul_comm,
    ← mul_assoc,inv_mul_cancel₀,one_mul]
  apply Real.log_ne_zero.mpr;split_ands <;> linarith
lemma tP (N:ℕ) (Npos:0 < N):
    ∑ x ∈ Finset.Ico 0 N,((x:ℝ))⁻¹ = ∑ x ∈ Finset.Ico 1 N,((x:ℝ))⁻¹:= by
  have:Finset.Ico 1 N ⊆ Finset.Ico 0 N:= by
    intro x hx
    simp only [Finset.mem_Ico,Nat.Ico_zero_eq_range,Finset.mem_range] at hx ⊢
    exact hx.2
  rw [← Finset.sum_sdiff (s₁:= Finset.Ico 1 N) (s₂:= Finset.Ico 0 N) this]
  have:Finset.Ico 0 N \ Finset.Ico 1 N = Finset.range 1:= by
    ext a
    simp only [Nat.Ico_zero_eq_range,Finset.mem_sdiff,Finset.mem_range,Finset.mem_Ico,not_and,
      not_lt,Finset.range_one,Finset.mem_singleton]
    exact ⟨fun _ ↦ by omega,fun ha ↦ ⟨by simp [ha,Npos],by omega⟩⟩
  rw [this];simp
lemma ye {A C σ t:ℝ} (hA:A ∈ Ioc 0 (1 / 2))
    (σ_ge:1 - A / Real.log |t| ≤ σ) (t_gt:3 < |t|) (hC:2 ≤ C):let N:= ⌊|t|⌋₊;
    ‖∑ n ∈ Finset.range (N + 1),(n:ℂ) ^ (-(σ + t * I))‖ ≤
      Real.exp A * C * Real.log |t|:= by
  intro N
  obtain ⟨Npos,N_le_t,_,_,σPos,_⟩:= jl hA t_gt σ_ge
  have logt_gt:= bo t_gt.le
  have (n:ℕ) (hn:n ∈ Finset.range (N + 1)):= wk (n:= n) hA.1 σPos ?_ σ_ge
  · replace:= norm_sum_le_of_le (Finset.range (N + 1)) this
    rw [← Finset.sum_mul,mul_comm _ (Real.exp A)] at this
    rw [mul_assoc]
    apply le_trans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
    have:1 + Real.log (N:ℝ) ≤ C * Real.log |t|:= by
      by_cases hN:N = 1
      · simp only [hN,Nat.cast_one,Real.log_one,add_zero]
        have:2 * 1 ≤ C * Real.log |t|:= mul_le_mul hC logt_gt.le (by linarith) (by linarith)
        linarith
      · rw [(by ring:C * Real.log |t| = Real.log |t| + (C - 1) * Real.log |t|),
          ← one_mul <| Real.log (N:ℝ)]
        apply add_le_add logt_gt.le
        refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
        exact Real.log_le_log (by positivity) N_le_t
    refine le_trans ?_ this
    convert! harmonic_eq_sum_Icc ▸ harmonic_le_one_add_log N
    · simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Finset.range_eq_Ico]
      rw [tP (N + 1) (by linarith)];congr! 1
  · simp only [Finset.mem_range] at hn
    linarith [(by exact_mod_cast (by omega:n ≤ N):(n:ℝ) ≤ N)]
lemma Nat.self_div_floor_bound {t:ℝ} (t_ge:1 ≤ |t|):let N:= ⌊|t|⌋₊;
    (|t| / N) ∈ Icc 1 2:= by
  intro N
  have Npos:0 < N:= Nat.floor_pos.mpr (by linarith)
  have N_le_t:N ≤ |t|:= Nat.floor_le <| abs_nonneg _
  constructor
  · apply le_div_iff₀ (by simp [Npos]) |>.mpr;simp [N_le_t]
  · apply div_le_iff₀ (by positivity) |>.mpr
    suffices |t| < N + 1 by linarith [(by exact_mod_cast (by omega):1 ≤ (N:ℝ))]
    apply Nat.lt_floor_add_one
lemma yd {σ t:ℝ} (t_ge:3 < |t|) (σ_le:σ ≤ 2):(|t| / ⌊|t|⌋₊) ^ σ ≤ 4:= by
  obtain ⟨h₁,h₂⟩:= Nat.self_div_floor_bound (by linarith)
  calc _ ≤ ((|t| / ↑⌊|t|⌋₊) ^ (2:ℝ)):= by gcongr
       _ ≤ (2:ℝ) ^ (2:ℝ):= by gcongr
       _ = 4:= by norm_num
lemma ma {σ t:ℝ} (t_ge:3 < |t|) (hσ:σ ∈ Ioc (1 / 2) 2)
    (neOne:σ + t * I ≠ 1) (Npos:0 < ⌊|t|⌋₊) (N_le_t:⌊|t|⌋₊ ≤ |t|):
    ⌊|t|⌋₊ ^ (1 - σ) / ‖1 - (σ + t * I)‖ ≤ |t| ^ (1 - σ) * 2 ∧
    ⌊|t|⌋₊ ^ (-σ) / 2 ≤ |t| ^ (1 - σ) ∧ ⌊|t|⌋₊ ^ (-σ) / σ ≤ 8 * |t| ^ (-σ):= by
  have bnd:= yd t_ge hσ.2
  have bnd':(|t| / ⌊|t|⌋₊) ^ σ ≤ 2 * |t|:= by linarith
  split_ands
  · apply (div_le_iff₀ <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm).mpr
    conv => rw [mul_assoc];rhs;rw [mul_comm]
    apply (div_le_iff₀ <| Real.rpow_pos_of_pos (by linarith) _).mp
    rw [sh (by positivity) (by positivity),neg_sub]
    refine zl ?_ bnd' ?_
    · exact Real.rpow_le_rpow_of_exponent_le (one_le_div (by positivity) |>.mpr N_le_t) (by simp)
    · apply (mul_le_mul_iff_right₀ (by norm_num)).mpr;simpa using abs_im_le_norm (1 - (σ + t * I))
  · apply div_le_iff₀ (by norm_num) |>.mpr
    rw [Real.rpow_sub (by linarith),Real.rpow_one,div_mul_eq_mul_div,mul_comm]
    apply div_le_iff₀ (by positivity) |>.mp
    convert! bnd' using 1
    rw [← Real.rpow_neg (by linarith),gC (by positivity) (by positivity)]
  · apply div_le_iff₀ (by linarith [hσ.1]) |>.mpr
    rw [mul_assoc,mul_comm,mul_assoc]
    apply div_le_iff₀' (by positivity) |>.mp
    apply le_trans ?_ (by linarith [hσ.1]:4 ≤ σ * 8)
    convert! bnd using 1;exact gC (by positivity) (by positivity)
lemma x8 {A σ t:ℝ} (hA:A ∈ Ioc 0 (1 / 2)) (t_gt:3 < |t|)
    (hσ:σ ∈ Icc (1 - A / Real.log |t|) 2):
    let C:= Real.exp A * (5 + 8 * 2);
    let N:= ⌊|t|⌋₊;
    let s:= σ + t * I;
    ‖∑ n ∈ Finset.range (N + 1),1 / (n:ℂ) ^ s‖ + ‖(N:ℂ) ^ (1 - s) / (1 - s)‖
    + ‖(N:ℂ) ^ (-s) / 2‖
    + ‖s * ∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) / (x:ℂ) ^ (s + 1)‖
    ≤ C * Real.log |t|:= by
  intros C N s
  obtain ⟨Npos,N_le_t,logt_gt,σ_gt,σPos,neOne⟩:= jl hA t_gt hσ.1
  replace σ_gt:1 / 2 < σ:= by linarith [hA.2]
  calc
    _ ≤ Real.exp A * 2 * Real.log |t| + ‖N ^ (1 - s) / (1 - s)‖ + ‖(N:ℂ) ^ (-s) / 2‖ +
      ‖s * ∫ x in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) / (x:ℂ) ^ (s + 1)‖:= ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + ‖N ^ (1 - s) / (1 - s)‖ + ‖(N:ℂ) ^ (-s) / 2‖ +
      2 * |t| * N ^ (-σ) / σ:= ?_
    _ = Real.exp A * 2 * Real.log |t| + N ^ (1 - σ) / ‖(1 - s)‖ + N ^ (-σ) / 2 +
      2 * |t| * N ^ (-σ) / σ:= ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + |t| ^ (1 - σ) * 2 +
        |t| ^ (1 - σ) + 2 * |t| * (8 * |t| ^ (-σ)):= ?_
    _ = Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * |t| ^ (1 - σ):= ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * Real.exp A * 1:= ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * Real.exp A * Real.log |t|:= ?_
    _ = _:= by ring
  · simp only [add_le_add_iff_right,r0]
    convert ye (C:= 2) hA hσ.1 t_gt le_rfl using 1
  · simp only [add_le_add_iff_left];exact wl N (by linarith) ⟨σPos,hσ.2⟩ (by linarith)
  · simp only [norm_div,RCLike.norm_ofNat,s]
    congr <;> (convert norm_natCast_cpow_of_pos Npos _;simp)
  · have ⟨h₁,h₂,h₃⟩:= ma t_gt ⟨σ_gt,hσ.2⟩ neOne Npos N_le_t
    gcongr
    rw [mul_div_assoc]
    gcongr
  · ring_nf;conv => lhs;rhs;lhs;rw [mul_comm |t|]
    rw [← Real.rpow_add_one (by positivity)];ring_nf
  · simp only [Real.log_abs,add_le_add_iff_left,mul_one]
    exact mul_le_mul_iff_right₀ (by positivity) |>.mpr <| mb t_gt hσ.1
  · simp only [add_le_add_iff_left]
    apply mul_le_mul_iff_right₀ (by norm_num [Real.exp_pos]) |>.mpr <| logt_gt.le
lemma tt:
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)) (C:ℝ) (_:0 < C),∀ (σ:ℝ) (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Icc (1 - A / Real.log |t|) 2),‖riemannZeta (σ + t * I)‖ ≤ C * Real.log |t|:= by
  let A:= (1 / 2:ℝ)
  let C:= Real.exp A * (5 + 8 * 2)
  refine ⟨A,⟨by norm_num,by norm_num⟩,C,(by positivity),?_⟩
  intro σ t t_gt ⟨σ_ge,σ_le⟩
  obtain ⟨Npos,_,_,_,σPos,neOne⟩:= jl ⟨by norm_num,by norm_num⟩ t_gt σ_ge
  rw [← wT Npos (by simp [σPos]) neOne]
  apply le_trans (by apply norm_add₄_le) ?_
  convert! x8 ⟨by norm_num,le_rfl⟩ t_gt ⟨σ_ge,σ_le⟩ using 1;simp
lemma iL (n:ℕ):‖(n:ℂ).log‖ = (n:ℝ).log:= by
  have:= Complex.ofReal_log (x:= (n:ℝ)) (Nat.cast_nonneg n)
  rw [(by simp:((n:ℝ):ℂ) = (n:ℂ))] at this
  rw [← this,Complex.norm_of_nonneg]
  exact Real.log_natCast_nonneg n
lemma Finset.Icc0_eq (N:ℕ):Finset.Icc 0 N = {0} ∪ Finset.Icc 1 N:= by
  refine Finset.ext_iff.mpr ?_
  intro a
  cases a
  · simp only [Finset.mem_Icc,le_refl,zero_le,and_self,Finset.mem_union,Finset.mem_singleton,
    nonpos_iff_eq_zero,one_ne_zero,and_true,or_false]
  · simp only [Finset.mem_Icc,le_add_iff_nonneg_left,zero_le,true_and,Finset.mem_union,
    Finset.mem_singleton,add_eq_zero,one_ne_zero,and_false,false_or]
lemma sf (N:ℕ):
    ∑ i ∈ Finset.Icc 0 N,(i:ℝ)⁻¹ = ∑ i ∈ Finset.Icc 1 N,(i:ℝ)⁻¹:= by
  rw [Finset.Icc0_eq,Finset.sum_union]
  · simp only [Finset.sum_singleton,CharP.cast_eq_zero,inv_zero,zero_add]
  · simp only [Finset.disjoint_singleton_left,Finset.mem_Icc,nonpos_iff_eq_zero,one_ne_zero,
    zero_le,and_true,not_false_eq_true]
lemma ur (N:ℕ):∑ i ∈ Finset.Icc 0 N,(i:ℝ)⁻¹ = (harmonic N:ℝ):= by
  rw [sf,harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
lemma vQ {A C σ t:ℝ} (hA:A ∈ Ioc 0 (1 / 2))
    (σ_ge:1 - A / Real.log |t| ≤ σ) (t_gt:3 < |t|) (hC:2 ≤ C):let N:= ⌊|t|⌋₊;
    ‖∑ n ∈ Finset.range (N + 1),-1 / (n:ℂ) ^ (σ + t * I) * (Real.log n)‖
      ≤ Real.exp A * C * (Real.log |t|) ^ 2:= by
  intro N
  obtain ⟨Npos,N_le_t,_,_,σPos,_⟩:= jl hA t_gt σ_ge
  have logt_gt:= bo t_gt.le
  have logN_pos:0 ≤ Real.log N:= Real.log_nonneg (by norm_cast)
  have fact0 {n:ℕ} (hn:n ≤ N):n ≤ |t|:= by linarith [(by exact_mod_cast hn:(n:ℝ) ≤ N)]
  have fact1 {n:ℕ} (hn:n ≤ N):
    ‖(n:ℂ) ^ (-(σ + t * I))‖ ≤ (n:ℝ)⁻¹ * A.exp:= wk hA.1 σPos (fact0 hn) σ_ge
  have fact2 {n:ℕ} (hn:n ≤ N):Real.log n ≤ Real.log |t|:= by
    cases n
    · simp only [CharP.cast_eq_zero,Real.log_zero];linarith
    · exact Real.log_le_log (by exact_mod_cast Nat.add_one_pos _) (fact0 hn)
  have fact3 (n:ℕ) (hn:n ≤ N):
    ‖-1 / (n:ℂ) ^ (σ + t * I) * (Real.log n)‖ ≤ (n:ℝ)⁻¹ * Real.exp A * (Real.log |t|):= by
    convert! mul_le_mul (fact1 hn) (fact2 hn) (Real.log_natCast_nonneg n) (by positivity)
    simp only [norm_mul,norm_div,norm_neg,norm_one,one_div,natCast_log,← norm_inv,cpow_neg]
    congr;exact iL n
  have:= norm_sum_le_of_le (Finset.range (N + 1))
    (by simp only [Finset.mem_range,Nat.lt_succ_iff];exact fact3)
  rw [← Finset.sum_mul,← Finset.sum_mul,mul_comm _ A.exp,mul_assoc] at this
  rw [mul_assoc]
  apply le_trans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
  rw [pow_two,← mul_assoc,Finset.range_eq_Ico,← Finset.Icc_eq_Ico,ur]
  apply le_trans (mul_le_mul (h₁:= harmonic_le_one_add_log (n:= N)) (le_refl (Real.log |t|))
    (by linarith) (by linarith))
  apply (mul_le_mul_iff_left₀ (by linarith)).mpr
  rw [(by ring:C * Real.log |t| = Real.log |t| + (C - 1) * Real.log |t|),
      ← one_mul <| Real.log (N:ℝ)]
  refine add_le_add logt_gt.le <| mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
  exact Real.log_le_log (by positivity) N_le_t
lemma vP {A σ t:ℝ} (t_gt:3 < |t|) (hσ:σ ∈ Icc (1 - A / |t|.log) 2):
    let N:= ⌊|t|⌋₊;
    let s:= ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 →
    1 / 2 < σ → ‖-↑N ^ (1 - s) / (1 - s) ^ 2‖ ≤ A.exp * 2 * (1 / 3):= by
  intro N s Npos N_le_t neOne σ_gt
  dsimp only [s]
  simp_rw [norm_div,norm_neg,norm_pow,norm_natCast_cpow_of_pos Npos _,
    sub_re,one_re,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,
    mul_one,sub_self,add_zero]
  have h:= ma t_gt ⟨σ_gt,hσ.2⟩ neOne Npos N_le_t |>.1
  rw [(by ring_nf:N ^ (1 - σ) / ‖1 - (↑σ + ↑t * I)‖ ^ 2 =
          N ^ (1 - σ) / ‖1 - (↑σ + ↑t * I)‖ * 1 / ‖1 - (↑σ + ↑t * I)‖)]
  apply mul_le_mul ?_ ?_ (inv_nonneg.mpr <| norm_nonneg _) ?_
  · rw [mul_one];exact le_trans h (by gcongr;exact mb t_gt hσ.1)
  · rw [inv_eq_one_div,div_le_iff₀ <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm,
        mul_comm,← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num),one_mul]
    apply le_trans t_gt.le ?_
    rw [← abs_neg];convert! abs_im_le_norm (1 - (σ + t * I));simp
  · exact mul_nonneg (Real.exp_nonneg _) (by norm_num)
theorem vO {A σ t:ℝ} (t_gt:3 < |t|) (hσ:σ ∈ Icc (1 - A / |t|.log) 2):
    let N:= ⌊|t|⌋₊;
    let s:= ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖↑(N:ℝ).log * ↑N ^ (1 - s) / (1 - s)‖ ≤ A.exp * 2 * |t|.log:= by
  intro N s Npos N_le_t neOne σ_gt
  rw [norm_div,norm_mul,mul_div_assoc,mul_comm]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · have h:= ma t_gt ⟨σ_gt,hσ.2⟩ neOne Npos N_le_t |>.1
    convert le_trans h ?_ using 1
    · simp [s,norm_natCast_cpow_of_pos Npos _,N]
    · gcongr;exact mb t_gt hσ.1
  · rw [natCast_log,iL]
    exact Real.log_le_log (by positivity) N_le_t
theorem vN {A σ t:ℝ} (t_gt:3 < |t|) (hσ:σ ∈ Icc (1 - A / |t|.log) 2):
    let N:= ⌊|t|⌋₊;
    let s:= ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖↑(N:ℝ).log * (N:ℂ) ^ (-s) / 2‖ ≤ A.exp * |t|.log:= by
  intro N s Npos N_le_t neOne σ_gt
  rw [norm_div,norm_mul,mul_div_assoc,mul_comm,RCLike.norm_ofNat]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · have h:= ma t_gt ⟨σ_gt,hσ.2⟩ neOne Npos N_le_t |>.2.1
    convert le_trans h (mb t_gt hσ.1) using 1
    simp [s,norm_natCast_cpow_of_pos Npos _,N]
  · rw [natCast_log,iL]
    exact Real.log_le_log (by positivity) N_le_t
theorem vM {A σ t:ℝ} (t_gt:3 < |t|) (hσ:σ ∈ Icc (1 - A / |t|.log) 2):
    let N:= ⌊|t|⌋₊;
    let s:= ↑σ + ↑t * I;
    0 < N → 1 / 2 < σ →
    ‖1 * ∫ (x:ℝ) in Ioi (N:ℝ),(↑⌊x⌋ + 1 / 2 - ↑x) * (x:ℂ) ^ (-s - 1)‖ ≤
    1 / 3 * (2 * |t| * ↑N ^ (-σ) / σ):= by
  intro N s Npos σ_gt
  have neZero:s ≠ 0:= by
    contrapose! σ_gt
    simp only [Complex.ext_iff,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,
      sub_self,add_zero,zero_re,add_im,mul_im,zero_add,zero_im,s] at σ_gt
    linarith
  have:1 = 1 / s * s:= by field_simp
  nth_rewrite 1 [this]
  rw [mul_assoc,norm_mul]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · simp only [s,norm_div,norm_one]
    apply one_div_le_one_div (norm_pos_iff.mpr neZero) (by norm_num) |>.mpr
    apply le_trans t_gt.le ?_
    convert! abs_im_le_norm (σ + t * I);simp
  · have hσ:σ ∈ Ioc 0 2:= ⟨(by linarith),hσ.2⟩
    simp only [s]
    have:= wl N (by omega) hσ (by linarith)
    simp only [gx] at this
    convert! this using 1;congr;funext x;ring_nf
theorem qY {A σ t:ℝ} (t_gt:3 < |t|) (hσ:σ ∈ Icc (1 - A / |t|.log) 2):
    let N:= ⌊|t|⌋₊;
    0 < N → ↑N ≤ |t| → ↑σ + ↑t * I ≠ 1 → 1 / 2 < σ →
    2 * |t| * ↑N ^ (-σ) / σ ≤ 2 * (8 * A.exp):= by
  intro N Npos N_le_t neOne σ_gt
  rw [mul_div_assoc,mul_assoc]
  apply mul_le_mul_iff_right₀ (by norm_num) |>.mpr
  have h:= ma t_gt ⟨σ_gt,hσ.2⟩ neOne Npos N_le_t |>.2.2
  apply le_trans (mul_le_mul_iff_right₀ (a:= |t|) (by positivity) |>.mpr h) ?_
  rw [← mul_assoc,mul_comm _ 8,mul_assoc]
  gcongr
  convert! mb t_gt hσ.1 using 1
  rw [mul_comm,← Real.rpow_add_one (by positivity)];ring_nf
lemma uH {x σ t:ℝ} (hx:1 ≤ x):
    let s:= ↑σ + ↑t * I;
    ‖(↑⌊x⌋ + 1 / 2 - ↑x) * (x:ℂ) ^ (-s - 1) * -↑x.log‖ = |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log:= by
  have xpos:0 < x:= lt_of_lt_of_le (by norm_num) hx
  have:‖(x.log:ℂ)‖ = x.log:= Complex.norm_of_nonneg <| Real.log_nonneg hx
  simp [← norm_real,this,Complex.norm_cpow_eq_rpow_re_of_pos xpos,← Real.norm_eq_abs,← ofReal_ofNat,
    ← ofReal_inv,← ofReal_add,← ofReal_sub,← ofReal_intCast,one_div]
lemma uG {x σ:ℝ} (hx:1 ≤ x):
    |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log ≤ x ^ (-σ - 1) * x.log:= by
  rw [← one_mul (x ^ (-σ - 1) * Real.log x),mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by bound)
  exact le_trans (iH x) (by norm_num)
lemma uF {x σ:ℝ} (xpos:0 < x) (σnz:σ ≠ 0):
    HasDerivAt (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t))
      (x ^ (-σ - 1) * Real.log x) x:= by
  have h1:= Real.hasDerivAt_rpow_const (p:= -σ) (Or.inl xpos.ne.symm)
  have h2:= h1.const_mul (1 / σ^2)
  have cancel:1 / σ^2 * σ = 1 / σ:= by field_simp
  rw [neg_mul,mul_neg,← mul_assoc,cancel] at h2
  have h3:= Real.hasDerivAt_log xpos.ne.symm
  have h4:= HasDerivAt.mul (h1.const_mul (1 / σ)) h3
  have cancel:= Real.rpow_add xpos (-σ) (-1)
  have:-σ + -1 = -σ - 1:= by rfl
  rw [← Real.rpow_neg_one x,mul_assoc (1 / σ) (x ^ (-σ)),← cancel,this] at h4
  convert! h2.add h4 |>.neg using 1
  field_simp;ring
lemma nT {a σ:ℝ} (apos:0 < a) (σnz:σ ≠ 0):
    ∀ x ∈ Ici a,HasDerivAt (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t))
      (x ^ (-σ - 1) * Real.log x) x:= by
  intro x hx
  simp at hx
  exact uF (by linarith) σnz
lemma kO {a σ:ℝ} (ha:1 ≤ a):
    ∀ x ∈ Ioi a,0 ≤ x ^ (-σ - 1) * Real.log x:= by
  intro x hx
  simp at hx
  bound
lemma kj {σ:ℝ} (σpos:0 < σ):
    Tendsto (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t)) atTop (nhds 0):= by
  have h1:= tendsto_rpow_neg_atTop σpos
  have h2:= h1.const_mul (1 / σ^2)
  have h3:Tendsto (fun t:ℝ ↦ t ^ (-σ) * Real.log t) atTop (nhds 0):= by
    have:= Real.tendsto_pow_log_div_pow_atTop σ 1 σpos
    simp only [Real.rpow_one] at this
    apply Tendsto.congr' _ this
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [mul_comm]
    apply o4 _ _ _ hx
  have h4:= h3.const_mul (1 / σ)
  have h5:= (h2.add h4).neg
  convert h5 using 1
  · ext;ring
  simp
open MeasureTheory in
lemma o6 {a σ:ℝ} (σpos:0 < σ) (ha:1 ≤ a):
    IntegrableOn (fun x ↦ x ^ (-σ - 1) * Real.log x) (Ioi a) volume:= by
  apply integrableOn_Ioi_deriv_of_nonneg' (l:= 0)
  · exact nT (by linarith) (by linarith)
  · exact kO ha
  · exact kj σpos
open MeasureTheory in
lemma uE {a σ:ℝ} (σpos:0 < σ) (ha:1 ≤ a):
    IntegrableOn (fun x ↦ |(↑⌊x⌋ + (1:ℝ) / 2 - x)| * x ^ (-σ - 1) * Real.log x)
      (Ioi a) volume:= by
  simp_rw [mul_assoc]
  apply Integrable.bdd_mul (c:= 1 / 2) <| o6 σpos ha
  · exact Measurable.aestronglyMeasurable <| Measurable.abs io
  apply ae_of_all
  intro x
  simp only [Real.norm_eq_abs,_root_.abs_abs]
  exact iH x
open MeasureTheory in
lemma ow {a σ:ℝ} (ha:1 ≤ a) (σpos:0 < σ):
    ∫ (x:ℝ) in Ioi a,x ^ (-σ - 1) * Real.log x =
      1 / σ^2 * a ^ (-σ) + 1 / σ * a ^ (-σ) * Real.log a:= by
  convert integral_Ioi_of_hasDerivAt_of_nonneg'
    (nT (by linarith) (by linarith))
    (kO ha) (kj σpos) using 1
  ring
open MeasureTheory in
theorem vL {A σ t:ℝ} (t_gt:3 < |t|) (hσ:σ ∈ Icc (1 - A / |t|.log) 2):
    let N:= ⌊|t|⌋₊;
    let s:= ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖s * ∫ (x:ℝ) in Ioi (N:ℝ),(↑⌊x⌋ + 1 / 2 - ↑x) * (x:ℂ) ^ (-s - 1) * -↑x.log‖ ≤
      6 * |t| * ↑N ^ (-σ) / σ * |t|.log:= by
  intro N s Npos N_le_t neOne σ_gt
  have σpos:0 < σ:= lt_trans (by norm_num) σ_gt
  rw [norm_mul,(by ring:6 * |t| * ↑N ^ (-σ) / σ * Real.log |t| = (2 * |t|) * (3 * ↑N ^ (-σ) / σ * Real.log |t|))]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply le_trans (by apply norm_add_le)
    simp [abs_of_pos σpos]
    linarith [hσ.2]
  apply le_trans (by apply norm_integral_le_integral_norm)
  calc ∫ (x:ℝ) in Ioi (N:ℝ),‖(↑⌊x⌋ + 1 / 2 - ↑x) * (x:ℂ) ^ (-s - 1) * -↑x.log‖
    _ = ∫ (x:ℝ) in Ioi (N:ℝ),|(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log:= by
      apply setIntegral_congr_fun (by measurability)
      intro x hx
      simp only [mem_Ioi] at hx
      exact uH (lt_of_le_of_lt (mod_cast Npos) hx).le
    _ ≤ ∫ (x:ℝ) in Ioi (N:ℝ),x ^ (-σ - 1) * x.log:= by
      apply setIntegral_mono_on _ _ (by measurability)
      · intro x hx
        exact uG (lt_of_le_of_lt (mod_cast Npos) hx).le
      · apply uE σpos (mod_cast Npos)
      apply o6 σpos (mod_cast Npos)
    _ = 1 / σ^2 * N ^ (-σ) + 1 / σ * N ^ (-σ) * Real.log N:=
      ow (mod_cast Npos) σpos
    _ ≤ 3 * ↑N ^ (-σ) / σ * |t|.log:= by
      have h2:1 / σ * ↑N ^ (-σ) * Real.log ↑N ≤ ↑N ^ (-σ) / σ * Real.log |t|:= calc
        _ = ↑N ^ (-σ) / σ * Real.log N:= by ring
        _ ≤ _:= by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.log_le_log (mod_cast Npos) N_le_t
      have:2 ≤ 2 * Real.log |t|:= by
        nth_rewrite 1 [← mul_one 2]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact bo t_gt.le |>.le
      have h1:1 / σ^2 * ↑N ^ (-σ) ≤ 2 * ↑N ^ (-σ) / σ * Real.log |t|:= calc
        1 / σ^2 * ↑N ^ (-σ) = (↑N ^ (-σ) / σ) * (1 / σ):= by ring
        _ ≤ ↑N ^ (-σ) / σ * (2 * Real.log |t|):= by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply le_trans _ this
          exact (one_div_le σpos (by norm_num)).mpr σ_gt.le
        _ = _:= by ring
      convert! add_le_add h1 h2 using 1
      ring
lemma vI {A σ t:ℝ} (hA:A ∈ Ioc 0 (1 / 2)) (t_gt:3 < |t|)
    (hσ:σ ∈ Icc (1 - A / Real.log |t|) 2):
    let C:= Real.exp A * 59;
    let N:= ⌊|t|⌋₊;
    let s:= σ + t * I;
    ‖∑ n ∈ Finset.range (N + 1),-1 / (n:ℂ) ^ s * (Real.log n)‖ +
      ‖-(N:ℂ) ^ (1 - s) / (1 - s) ^ 2‖ +
      ‖(Real.log N) * (N:ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N) * (N:ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-s - 1) * -(Real.log x)‖
        ≤ C * Real.log |t| ^ 2:= by
  intros C N s
  obtain ⟨Npos,N_le_t,logt_gt,σ_gt,_,neOne⟩:= jl hA t_gt hσ.1
  replace σ_gt:1 / 2 < σ:= by linarith [hA.2]
  calc _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      ‖-(N:ℂ) ^ (1 - s) / (1 - s) ^ 2‖ +
      ‖(Real.log N) * (N:ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N) * (N:ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-s - 1) * -(Real.log x)‖:= by
        gcongr;exact vQ hA hσ.1 t_gt (by simp:(2:ℝ) ≤ 2)
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      ‖(Real.log N) * (N:ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N) * (N:ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-s - 1) * -(Real.log x)‖:= by
        gcongr;exact vP t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      ‖(Real.log N) * (N:ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-s - 1) * -(Real.log x)‖:= by
        gcongr;exact vO t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      ‖(1 * ∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-s - 1) * -(Real.log x)‖:= by
        gcongr;exact vN t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      1 / 3 * (2 * |t| * N ^ (-σ) / σ) +
      ‖s * ∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-s - 1) * -(Real.log x)‖:= by
        gcongr;exact vM t_gt hσ Npos σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      1 / 3 * (2 * (8 * Real.exp A)) +
      ‖s * ∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-s - 1) * -(Real.log x)‖:= by
        gcongr;exact qY t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      1 / 3 * (2 * (8 * Real.exp A)) +
      (6 * |t| * N ^ (-σ) / σ) * (Real.log |t|):= by
        gcongr;exact vL t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      1 / 3 * (2 * (8 * Real.exp A)) +
      (6 * (8 * Real.exp A)) * (Real.log |t|):= by
        gcongr;convert mul_le_mul_of_nonneg_left (qY t_gt hσ Npos N_le_t neOne σ_gt) (by norm_num:(0:ℝ) ≤ 3) using 1 <;> ring
    _ ≤ _:= by
      simp only [C]
      ring_nf
      rw [(by ring:A.exp * |t|.log ^ 2 * 59 = A.exp * |t|.log ^ 2 * 6 + A.exp * |t|.log ^ 2 * 51 +
        A.exp * |t|.log ^ 2 * 2)]
      nth_rewrite 1 [← mul_one A.exp]
      gcongr
      swap
      · nth_rewrite 1 [← mul_one |t|.log,(by ring:|t|.log ^ 2 = |t|.log * |t|.log)]
        gcongr
      nlinarith
lemma rS:
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)) (C:ℝ) (_:0 < C),∀ (σ:ℝ) (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Icc (1 - A / Real.log |t|) 2),
    ‖(deriv riemannZeta) (σ + t * I)‖ ≤ C * Real.log |t| ^ 2:= by
  obtain ⟨A,hA,_,_,_⟩:= tt
  let C:= Real.exp A * 59
  refine ⟨A,hA,C,by positivity,?_⟩
  intro σ t t_gt ⟨σ_ge,σ_le⟩
  obtain ⟨Npos,N_le_t,_,_,σPos,neOne⟩:= jl hA t_gt σ_ge
  rw [← t9 Npos (by simp [σPos]) neOne]
  set N:ℕ:= ⌊|t|⌋₊
  rw [(tK Npos (s:= σ + t * I) (by simp [σPos]) neOne).deriv]
  dsimp only [ζ₀']
  rw [← add_assoc]
  set aa:= ∑ n ∈ Finset.range (N + 1),-1 / (n:ℂ) ^ (σ + t * I) * (Real.log n)
  set bb:= -(N:ℂ) ^ (1 - (σ + t * I)) / (1 - (σ + t * I)) ^ 2
  set cc:= (Real.log N) * (N:ℂ) ^ (1 - (σ + t * I)) / (1 - (σ + t * I))
  set dd:= (Real.log N) * (N:ℂ) ^ (-(σ + t * I)) / 2
  set ee:= 1 * ∫ x in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-(σ + t * I) - 1)
  set ff:= (σ + t * I) * ∫ x in Ioi (N:ℝ),(⌊x⌋ + 1 / 2 - x) * (x:ℂ) ^ (-(σ + t * I) - 1) * -(Real.log x)
  rw [(by ring:aa + (bb + cc) + dd + ee + ff = aa + bb + cc + dd + ee + ff)]
  apply le_trans (by apply yu) ?_
  convert vI hA t_gt ⟨σ_ge,σ_le⟩
lemma la {f:ℝ → ℝ} (a x:ℝ)
    (f_mono:StrictMono f) (f_iso:Isometry f):
    Tendsto (fun y ↦ f y + a) (𝓝[>] x) (𝓝[>] (f x + a)):= by
  refine tendsto_iff_forall_eventually_mem.mpr ?_
  intro v hv
  simp only [mem_nhdsWithin] at hv
  obtain ⟨u,hu,hu2,hu3⟩:= hv
  let t:= {x | f x + a ∈ u}
  have:t ∩ Ioi x ∈ 𝓝[>] x:= by
    simp only [mem_nhdsWithin]
    use t
    simp only [subset_inter_iff,inter_subset_left,inter_subset_right,and_self,
      and_true,t,mem_setOf_eq]
    refine ⟨?_,by simp [hu2]⟩
    simp only [Metric.isOpen_iff,gt_iff_lt,mem_setOf_eq] at hu ⊢
    intro x hx
    obtain ⟨ε,εpos,hε⟩:= hu (f x + a) hx
    simp only [Metric.ball,setOf_subset_setOf] at hε ⊢
    exact ⟨ε,εpos,fun _ hy ↦ hε (by simp [isometry_iff_dist_eq.mp f_iso,hy])⟩
  filter_upwards [this]
  intro b hb
  simp only [mem_inter_iff,mem_setOf_eq,mem_Ioi,t] at hb
  refine hu3 ?_
  simp only [mem_inter_iff,mem_Ioi,add_lt_add_iff_right]
  exact ⟨hb.1,f_mono hb.2⟩
lemma na (a x:ℝ):
    Tendsto (fun y ↦ y + a) (𝓝[>] x) (𝓝[>] (x + a)):=
  la a x strictMono_id isometry_id
lemma j7:
    (fun x:ℝ ↦ riemannZeta (1 + x)) =O[𝓝[>] 0] (fun x ↦ (1:ℂ) / x):= by
  have:(fun w:ℂ ↦ riemannZeta (1 + w)) =O[𝓝[≠] 0] (1 / ·):= by
    have H:Tendsto (fun w ↦ w * riemannZeta (1 + w)) (𝓝[≠] 0) (𝓝 1):= by
      convert Tendsto.comp (f:= fun w ↦ 1 + w) riemannZeta_residue_one ?_ using 1
      · ext w
        simp only [Function.comp_apply,add_sub_cancel_left]
      · refine tendsto_iff_comap.mpr <| map_le_iff_le_comap.mp <| Eq.le ?_
        convert Homeomorph.map_punctured_nhds_eq (Homeomorph.addLeft (1:ℂ)) 0 using 2 <;> simp
    exact ((Asymptotics.isBigO_mul_iff_isBigO_div eventually_mem_nhdsWithin).mp <|
      Tendsto.isBigO_one ℂ H).trans <| Asymptotics.isBigO_refl ..
  exact (isBigO_comp_ofReal_nhds_ne this).mono <| nhdsGT_le_nhdsNE 0
lemma vH:
    (fun σ:ℝ ↦ riemannZeta σ) =O[𝓝[>](1:ℝ)] (fun σ ↦ (1:ℂ) / (σ - 1)):= by
  have:= na (a:= -1) (x:= 1)
  simp only [add_neg_cancel,← sub_eq_add_neg] at this
  have:= j7.comp_tendsto this
  convert this using 1 <;> {ext;simp}
lemma rR:
    ∃ (c:ℝ) (_:0 < c),∀ (σ:ℝ) (_:σ ∈ Ioc 1 2),‖riemannZeta σ‖ ≤ c / (σ - 1):= by
  have:= vH
  rw [Asymptotics.isBigO_iff] at this
  obtain ⟨c,U,hU,V,hV,h⟩:= this
  obtain ⟨T,hT,T_open,h1T⟩:= mem_nhds_iff.mp hU
  obtain ⟨ε,εpos,hε⟩:= Metric.isOpen_iff.mp T_open 1 h1T
  simp only [Metric.ball] at hε
  replace hε:Ico 1 (1 + ε) ⊆ U:= by
    refine subset_trans (subset_trans ?_ hε) hT
    intro x hx
    simp only [mem_Ico] at hx
    simp only [dist,abs_lt]
    exact ⟨by linarith,by linarith⟩
  let W:= Icc (1 + ε) 2
  have W_compact:IsCompact {ofReal z | z ∈ W}:=
    IsCompact.image isCompact_Icc continuous_ofReal
  have cont:ContinuousOn riemannZeta {ofReal z | z ∈ W}:= by
    apply HasDerivAt.continuousOn (f':= (deriv riemannZeta))
    intro σ hσ
    exact (differentiableAt_riemannZeta (by contrapose! hσ;simp [W,hσ,εpos])).hasDerivAt
  obtain ⟨C,hC⟩:= IsCompact.exists_bound_of_continuousOn W_compact cont
  let C':= max (C + 1) 1
  replace hC:∀ (σ:ℝ),σ ∈ W → ‖riemannZeta σ‖ < C':= by
    intro σ hσ
    simp only [lt_max_iff,C']
    have:= hC σ
    simp only [mem_setOf_eq,ofReal_inj,exists_eq_right] at this
    exact Or.inl <| lt_of_le_of_lt (this hσ) (by norm_num)
  have Cpos:0 < C':= by simp [C']
  use max (2 * C') c,(by simp [Cpos])
  intro σ ⟨σ_ge,σ_le⟩
  by_cases hσ:σ ∈ U ∩ V
  · simp only [← h,mem_setOf_eq] at hσ
    apply le_trans hσ ?_
    norm_cast
    have:0 ≤ 1 / (σ - 1):= by apply one_div_nonneg.mpr;linarith
    simp only [Real.norm_eq_abs,abs_eq_self.mpr this,mul_div,mul_one]
    exact div_le_div₀ (by simp [Cpos.le]) (by simp) (by linarith) (by rfl)
  · replace hσ:σ ∈ W:= by
      simp only [mem_inter_iff,hV σ_ge,and_true] at hσ
      simp only [mem_Icc,σ_le,and_true,W]
      contrapose! hσ;exact hε ⟨σ_ge.le,hσ⟩
    apply le_trans (hC σ hσ).le ((le_div_iff₀ (by linarith)).mpr ?_)
    rw [le_max_iff,mul_comm 2];exact Or.inl <| mul_le_mul_of_nonneg_left (by linarith) Cpos.le
lemma lB {x:ℝ} (hx:0 < x) (y:ℝ):
    ‖riemannZeta (1 + x) ^ 3 * riemannZeta (1 + x + I * y) ^ 4 * riemannZeta (1 + x + 2 * I * y)‖ ≥ 1:= by
  have h₀:1 < (1 + x:ℂ).re:= by simp[hx]
  have h₁:1 < (1 + x + I * y).re:= by simp [hx]
  have h₂:1 < (1 + x + 2 * I * y).re:= by simp [hx]
  simpa only [one_pow,norm_mul,norm_pow,DirichletCharacter.LSeries_modOne_eq,
    LSeries_one_eq_riemannZeta,h₀,h₁,h₂] using
    DirichletCharacter.norm_LSeries_product_ge_one (1:DirichletCharacter ℂ 1) hx y
theorem uC {σ t:ℝ} (this:1 ≤ ‖riemannZeta σ‖ ^ (3:ℝ) * ‖riemannZeta (σ + I * t)‖ ^ (4:ℝ) * ‖riemannZeta (σ + 2 * I * t)‖):
  ‖riemannZeta σ‖ ^ ((3:ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1:ℝ) / 4) * ‖riemannZeta (σ + t * I)‖ ≥ 1:= by
  use (one_le_pow_iff_of_nonneg (by bound) four_ne_zero).1 (by_contra (this.not_gt ∘ ?_))
  simp_rw [mul_pow,← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _)]
  norm_num [mul_right_comm,mul_comm (t:ℂ),mul_pow]
lemma tH {σ t:ℝ} (σ_gt:1 < σ):
    ‖riemannZeta σ‖ ^ ((3:ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1:ℝ) / 4) * ‖riemannZeta (σ + t * I)‖ ≥ 1:= by
  have:= lB (x:= σ - 1) (by linarith) t
  simp_rw [ge_iff_le,norm_mul,norm_pow,ofReal_sub,ofReal_one,add_sub_cancel,← Real.rpow_natCast]
    at this
  apply uC this
lemma xb {σ t:ℝ} (σ_gt:1 < σ):
    1 / (‖riemannZeta σ‖ ^ ((3:ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1:ℝ) / 4)) ≤ ‖riemannZeta (σ + t * I)‖:= by
  have:= tH (t:= t) σ_gt
  exact (div_le_iff₀' (pos_of_mul_pos_left (one_pos.trans_le this) (norm_nonneg _))).mpr this
theorem uB (A:ℝ) (ha:A ∈ Ioc 0 (1 / 2)) (t:ℝ)
  (ht_2:3 < |2 * t|):0 < A / Real.log |2 * t|:= by
  exact div_pos ha.1 <| Real.log_pos (by linarith)
theorem uA {C:ℝ}
  {σ t:ℝ}
  (ζ_2t_bound:‖riemannZeta (σ + (2 * t) * I)‖ ≤ C * Real.log |2 * t|):
  ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1:ℝ) / 4) ≤ (C * Real.log |2 * t|) ^ ((1:ℝ) / 4):= by
  bound
theorem uz (C:ℝ) (c_near:ℝ) {σ:ℝ} (t:ℝ) (σ_gt:1 < σ):
  c_near ^ ((3:ℝ) / 4) * ((-1 + σ) ^ ((3:ℝ) / 4))⁻¹ * C ^ ((1:ℝ) / 4) * Real.log |t * 2| ^ ((1:ℝ) / 4) =
    c_near ^ ((3:ℝ) / 4) * C ^ ((1:ℝ) / 4) * Real.log |t * 2| ^ ((1:ℝ) / 4) * (-1 + σ) ^ (-(3:ℝ) / 4):= by
  exact (symm) (.trans (by rw [neg_div,Real.rpow_neg (by linarith)]) (by ring))
theorem uy (C:ℝ) (hC:0 < C)
  (c_near:ℝ) (hc_near:0 < c_near) {σ:ℝ} (t:ℝ) (ht:3 < |t|)
  (σ_gt:1 < σ)
   :
  0 < c_near ^ ((3:ℝ) / 4) * (σ - 1) ^ (-(3:ℝ) / 4) * C ^ ((1:ℝ) / 4) * Real.log |2 * t| ^ ((1:ℝ) / 4):= by
  match sub_pos.mpr σ_gt with | S => match Real.log_pos (by simp;linarith:abs (2 *t) > 1) with | S => positivity
theorem ux
  {σ:ℝ} (t:ℝ)
  (this:‖riemannZeta σ‖ ^ ((3:ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1:ℝ) / 4) * ‖riemannZeta (σ + t * I)‖ ≥ 1):
  0 < ‖riemannZeta σ‖ ^ ((3:ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1:ℝ) / 4):=
  pos_of_mul_pos_left (this.trans_lt' zero_lt_one) (norm_nonneg _)
lemma xa:
    ∃ c > 0,∀ {σ:ℝ} (_:σ ∈ Ioc 1 2) (t:ℝ) (_:3 < |t|),
    c * (σ - 1) ^ ((3:ℝ) / 4) / (Real.log |t|) ^ ((1:ℝ) / 4) ≤ ‖riemannZeta (σ + t * I)‖:= by
  obtain ⟨A,ha,C,hC,h_upper⟩:= tt
  obtain ⟨c_near,hc_near,h_near⟩:= rR
  use 1 / (c_near ^ ((3:ℝ) / 4) * (2 * C) ^ ((1:ℝ) / 4)),by positivity
  intro σ hσ t ht
  obtain ⟨σ_gt,σ_le⟩:= hσ
  have lower:= xb (t:= t) σ_gt
  apply le_trans _ lower
  have ζ_σ_bound:‖riemannZeta σ‖ ≤ c_near / (σ - 1):= by
    exact h_near σ ⟨σ_gt,σ_le⟩
  have ht_2:3 < |2 * t|:= by simp only [abs_mul,Nat.abs_ofNat];linarith
  have σ_in_range:σ ∈ Icc (1 - A / Real.log |2 * t|) 2:= by
    constructor
    ·
      have:0 < A / Real.log |2 * t|:= by
        exact uB A ha t ht_2
      nlinarith
    · exact σ_le
  have ζ_2t_bound:= h_upper σ (2 * t) ht_2 σ_in_range
  have denom_bound:‖riemannZeta σ‖ ^ ((3:ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1:ℝ) / 4) ≤
      (c_near / (σ - 1)) ^ ((3:ℝ) / 4) * (C * Real.log |2 * t|) ^ ((1:ℝ) / 4):= by
    apply mul_le_mul
    · apply Real.rpow_le_rpow (norm_nonneg _) ζ_σ_bound (by norm_num)
    · apply uA
      convert ζ_2t_bound
      norm_cast
    · apply Real.rpow_nonneg (norm_nonneg _)
    · apply Real.rpow_nonneg (div_nonneg (by linarith) (by linarith))
  have:(c_near / (σ - 1)) ^ ((3:ℝ) / 4) * (C * Real.log |2 * t|) ^ ((1:ℝ) / 4) =
         c_near ^ ((3:ℝ) / 4) * (σ - 1) ^ (-(3:ℝ) / 4) * C ^ ((1:ℝ) / 4) * (Real.log |2 * t|) ^ ((1:ℝ) / 4):= by
    rw [Real.div_rpow (by linarith) (by linarith),Real.mul_rpow (by linarith) (Real.log_nonneg (by linarith))]
    ring_nf
    exact uz _ _ _ σ_gt
  rw [this] at denom_bound
  have pos_left:0 < c_near ^ ((3:ℝ) / 4) * (σ - 1) ^ (-(3:ℝ) / 4) * C ^ ((1:ℝ) / 4) * (Real.log |2 * t|) ^ ((1:ℝ) / 4):= by
    apply uy C hC c_near hc_near t ht σ_gt
  have pos_right:0 < ‖riemannZeta σ‖ ^ ((3:ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1:ℝ) / 4):= by
    apply ux _ <| tH (t:= t) σ_gt
  use (div_le_div_of_nonneg_left zero_le_one pos_right denom_bound).trans' ?_
  simp_rw [abs_mul,abs_two,neg_div,Real.rpow_neg (sub_pos.2 σ_gt).le] at *
  have hlog:0 < Real.log |t|:= Real.log_pos <| ht.trans' <| by norm_num
  have:0 < Real.log |t| ^ (1 / 4:ℝ):= Real.rpow_pos_of_pos hlog _
  have hlog2:0 < Real.log (2 * |t|):= Real.log_pos <| ht_2.trans' <| by norm_num
  have:0 < Real.log (2 * |t|) ^ (1 / 4:ℝ):= Real.rpow_pos_of_pos hlog2 (1 / 4)
  field_simp
  rw [Real.mul_rpow two_pos.le hC.le]
  move_mul [C ^ (1 / 4)]
  rw [mul_le_mul_iff_left₀]
  swap
  · positivity
  rw [← Real.mul_rpow two_pos.le hlog.le]
  apply Real.rpow_le_rpow hlog2.le ?_ (by norm_num)
  rw [← Real.log_rpow (ht.trans' (by norm_num))]
  apply Real.log_le_log (ht_2.trans' (by norm_num))
  rw [Real.rpow_two,sq]
  gcongr
  exact ht.trans' (by norm_num) |>.le
lemma yb {σ t:ℝ} (σ_gt:1 < σ):
    1 / ‖riemannZeta (σ + t * I)‖ ≤ ‖riemannZeta σ‖ ^ ((3:ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1:ℝ) / 4):= by
  apply (div_le_iff₀ ?_).mpr
  · apply (Real.rpow_le_rpow_iff (z:= 4) (by norm_num) ?_ (by norm_num)).mp
    · simp only [Real.one_rpow]
      rw [Real.mul_rpow,Real.mul_rpow,← Real.rpow_mul,← Real.rpow_mul]
      · simp only [isUnit_iff_ne_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
          IsUnit.div_mul_cancel,Real.rpow_one]
        conv => rw [mul_assoc];rhs;rhs;rw [mul_comm]
        rw [← mul_assoc]
        have:= lB (x:= σ - 1) (by linarith) t
        simp_rw [ge_iff_le,norm_mul,norm_pow,ofReal_sub,ofReal_one,add_sub_cancel,← Real.rpow_natCast] at this
        convert this using 3 <;> ring_nf
      any_goals ring_nf
      any_goals apply norm_nonneg
      any_goals apply Real.rpow_nonneg <| norm_nonneg _
      apply mul_nonneg <;> apply Real.rpow_nonneg <| norm_nonneg _
    · refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> simp [Real.rpow_nonneg]
  · have s_ne_one:σ + t * I ≠ 1:= by
      contrapose! σ_gt;apply le_of_eq;apply And.left;simpa [Complex.ext_iff] using σ_gt
    simpa using riemannZeta_ne_zero_of_one_le_re (by simp [σ_gt.le])
lemma ya:
    ∃ C > 0,∀ {σ:ℝ} (_:σ ∈ Ioc 1 2) (t:ℝ) (_:3 < |t|),
    1 / ‖riemannZeta (σ + t * I)‖ ≤ C * (σ - 1) ^ (-(3:ℝ) / 4) * (Real.log |t|) ^ ((1:ℝ) / 4):= by
  obtain ⟨A,ha,C,hC,h⟩:= tt
  obtain ⟨c,hc,h_inv⟩:= rR
  refine ⟨(2 * C) ^ ((1:ℝ)/ 4) * c ^ ((3:ℝ)/ 4),by positivity,?_⟩
  intro σ hσ t t_gt
  obtain ⟨σ_gt,σ_le⟩:= hσ
  have ht':3 < |2 * t|:= by simp only [abs_mul,Nat.abs_ofNat];linarith
  have hnezero:((σ - 1) / c) ^ (-3 / 4:ℝ) ≠ 0:= by
    have:(σ - 1) / c ≠ 0:= ne_of_gt <| div_pos (by linarith) hc
    contrapose! this
    rwa [Real.rpow_eq_zero (div_nonneg (by linarith) hc.le) (by norm_num)] at this
  calc
    _ ≤ ‖‖riemannZeta σ‖ ^ (3 / 4:ℝ) * ‖riemannZeta (↑σ + 2 * ↑t * I)‖ ^ (1 / 4:ℝ)‖:= ?_
    _ ≤ ‖((σ - 1) / c) ^ (-3 / 4:ℝ) * ‖riemannZeta (↑σ + 2 * ↑t * I)‖ ^ (1 / 4:ℝ)‖:= ?_
    _ ≤ ‖((σ - 1) / c) ^ (-3 / 4:ℝ) * C ^ (1 / 4:ℝ) * (Real.log |2 * t|) ^ (1 / 4:ℝ)‖:= ?_
    _ ≤ ‖((σ - 1) / c) ^ (-3 / 4:ℝ) * C ^ (1 / 4:ℝ) * (Real.log (|t| ^ 2)) ^ (1 / 4:ℝ)‖:= ?_
    _ = ‖((σ - 1)) ^ (-3 / 4:ℝ) * c ^ (3 / 4:ℝ) * (C ^ (1 / 4:ℝ) * (Real.log (|t| ^ 2)) ^ (1 / 4:ℝ))‖:= ?_
    _ = ‖((σ - 1)) ^ (-3 / 4:ℝ) * c ^ (3 / 4:ℝ) * ((2 * C) ^ (1 / 4:ℝ) * Real.log |t| ^ (1 / 4:ℝ))‖:= ?_
    _ = _:= ?_
  · simp only [norm_mul]
    convert yb σ_gt using 2
    <;> exact abs_eq_self.mpr <| Real.rpow_nonneg (norm_nonneg _) _
  · have bnd1:‖riemannZeta σ‖ ^ (3 / 4:ℝ) ≤ ((σ - 1) / c) ^ (-(3:ℝ) / 4):= by
      have:((σ - 1) / c) ^ (-(3:ℝ) / 4) = (((σ - 1) / c) ^ (-1:ℝ)) ^ (3 / 4:ℝ):= by
        rw [← Real.rpow_mul ?_]
        · ring_nf
        · exact div_nonneg (by linarith) hc.le
      rw [this]
      apply Real.rpow_le_rpow (by simp [norm_nonneg]) ?_ (by norm_num)
      convert! h_inv σ ⟨σ_gt,σ_le⟩ using 1;simp [Real.rpow_neg_one,inv_div]
    simp only [norm_mul]
    apply (mul_le_mul_iff_left₀ ?_).mpr
    · convert! bnd1 using 1
      · exact abs_eq_self.mpr <| Real.rpow_nonneg (norm_nonneg _) _
      · exact abs_eq_self.mpr <| Real.rpow_nonneg (div_nonneg (by linarith) hc.le) _
    · apply lt_iff_le_and_ne.mpr ⟨(by simp),?_⟩
      have:riemannZeta (↑σ + 2 * ↑t * I) ≠ 0:= by
        apply riemannZeta_ne_zero_of_one_le_re (by simp [σ_gt.le])
      symm;exact fun h2 ↦ this (by simpa using h2)
  · replace h:= h σ (2 * t) (by simpa using ht') ⟨?_,σ_le⟩
    · have:0 ≤ Real.log |2 * t|:= Real.log_nonneg (by linarith)
      conv => rhs;rw [mul_assoc,← Real.mul_rpow hC.le this]
      rw [norm_mul,norm_mul]
      conv => rhs;rhs;rw [Real.norm_rpow_of_nonneg <| mul_nonneg hC.le this]
      conv => lhs;rhs;rw [Real.norm_rpow_of_nonneg <| norm_nonneg _]
      apply (mul_le_mul_iff_right₀ ?_).mpr
      · apply Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
        convert h using 1
        · simp
        · rw [Real.norm_eq_abs,abs_eq_self.mpr <| mul_nonneg hC.le this]
      · simpa only [Real.norm_eq_abs,abs_pos]
    · linarith [(div_nonneg ha.1.le (Real.log_nonneg (by linarith)):0 ≤ A / Real.log |2 * t|)]
  · simp only [Real.log_abs,norm_mul]
    apply (mul_le_mul_iff_right₀ ?_).mpr
    · rw [← Real.log_abs,Real.norm_rpow_of_nonneg <| Real.log_nonneg (by linarith)]
      have:1 ≤ |(|t| ^ 2)|:= by
        simp only [_root_.sq_abs,_root_.abs_pow,one_le_sq_iff_one_le_abs]
        linarith
      conv => rhs;rw [← Real.log_abs,Real.norm_rpow_of_nonneg <| Real.log_nonneg this]
      apply Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
      · rw [Real.norm_eq_abs,abs_eq_self.mpr <| Real.log_nonneg (by linarith)]
        rw [abs_eq_self.mpr <| Real.log_nonneg this,abs_mul,Real.log_abs,Nat.abs_ofNat]
        apply Real.log_le_log (mul_pos (by norm_num) (by linarith)) (by nlinarith)
    · apply mul_pos (abs_pos.mpr hnezero) (abs_pos.mpr ?_)
      have:C ≠ 0:= ne_of_gt hC
      contrapose! this;rwa [Real.rpow_eq_zero (by linarith) (by norm_num)] at this
  · have:(-3:ℝ) / 4 = -((3:ℝ)/ 4):= by norm_num
    simp only [norm_mul,mul_eq_mul_right_iff,this,← mul_assoc];left;left
    conv => lhs;rw [Real.div_rpow (by linarith) hc.le,Real.rpow_neg hc.le,div_inv_eq_mul,norm_mul]
  · simp only [Real.log_pow,Nat.cast_ofNat,norm_mul,Real.norm_eq_abs]
    congr! 1
    rw [Real.mul_rpow (by norm_num) hC.le,Real.mul_rpow (by norm_num) <|
        Real.log_nonneg (by linarith),abs_mul,abs_mul,← mul_assoc,mul_comm _ |2 ^ (1 / 4)|]
  · simp only [norm_mul,Real.norm_eq_abs]
    have:(2 * C) ^ ((1:ℝ)/ 4) * c ^ ((3:ℝ)/ 4) =
      |(2 * C) ^ ((1:ℝ)/ 4) * c ^ ((3:ℝ)/ 4)|:= by
      rw [abs_eq_self.mpr (by apply mul_nonneg <;> (apply Real.rpow_nonneg;linarith))]
    rw [this,abs_mul,abs_eq_self.mpr (by apply Real.rpow_nonneg;linarith),abs_eq_self.mpr (by positivity),
      abs_eq_self.mpr (by positivity),abs_eq_self.mpr (by apply Real.rpow_nonneg (Real.log_nonneg (by linarith)))]
    ring_nf
lemma yw {t:ℝ} {f:ℂ → ℂ} (diff:∀ (σ:ℝ),DifferentiableAt ℂ f (↑σ + ↑t * I)):
    (deriv fun {σ₂:ℝ} ↦ f (σ₂ + t * I)) = fun (σ:ℝ) ↦ deriv f (σ + t * I):= by
  ext σ
  have:= deriv_comp (h:= fun (σ:ℝ) ↦ σ + t * I) (h₂:= f) σ (diff σ) ?_
  · simp only [deriv_add_const',_root_.wj,mul_one] at this
    exact this
  · apply DifferentiableAt.add_const _ <| mz σ
lemma t7 {σ₁ σ₂ t:ℝ} (t_ne_zero:t ≠ 0):
    (∫ σ in σ₁..σ₂,(deriv riemannZeta) (σ + t * I)) = riemannZeta (σ₂ + t * I) - riemannZeta (σ₁ + t * I):= by
  have diff:∀ (σ:ℝ),DifferentiableAt ℂ riemannZeta (σ + t * I):= by
    intro σ
    refine differentiableAt_riemannZeta ?_
    contrapose! t_ne_zero;apply And.right;simpa [Complex.ext_iff] using t_ne_zero
  apply intervalIntegral.integral_deriv_eq_sub'
  · exact yw diff
  · intro s _
    apply DifferentiableAt.comp
    · exact (diff s).restrictScalars ℝ
    · exact DifferentiableAt.add_const (c:= t * I) <| mz _
  · apply ContinuousOn.comp (g:= (deriv riemannZeta)) ?_ ?_ (mapsTo_image _ _)
    · apply HasDerivAt.continuousOn (f':= deriv <| (deriv riemannZeta))
      intro x hx
      apply hasDerivAt_deriv_iff.mpr
      replace hx:x ≠ 1:= by
        contrapose! hx
        simp only [hx,mem_image,Complex.ext_iff,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,
          I_im,mul_one,sub_self,add_zero,one_re,add_im,mul_im,zero_add,one_im,not_exists,
          not_and]
        exact fun _ _ _ ↦ t_ne_zero
      exact dJ hx
    · exact continuous_ofReal.continuousOn.add continuousOn_const
lemma vm:
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)) (C:ℝ) (_:0 < C),∀ (σ₁ σ₂:ℝ) (t:ℝ) (_:3 < |t|)
    (_:1 - A / Real.log |t| ≤ σ₁) (_:σ₂ ≤ 2) (_:σ₁ < σ₂),
    ‖riemannZeta (σ₂ + t * I) - riemannZeta (σ₁ + t * I)‖ ≤ C * Real.log |t| ^ 2 * (σ₂ - σ₁):= by
  obtain ⟨A,hA,C,Cpos,hC⟩:= rS
  refine ⟨A,hA,C,Cpos,?_⟩
  intro σ₁ σ₂ t t_gt σ₁_ge σ₂_le σ₁_lt_σ₂
  have t_ne_zero:t ≠ 0:= by contrapose! t_gt;simp only [t_gt,abs_zero,Nat.ofNat_nonneg]
  rw [← t7 t_ne_zero]
  convert intervalIntegral.norm_integral_le_of_norm_le_const ?_ using 1
  · congr;rw [_root_.abs_of_nonneg (by linarith)]
  · intro σ hσ;rw [uIoc_of_le σ₁_lt_σ₂.le,mem_Ioc] at hσ
    exact hC σ t t_gt ⟨le_trans σ₁_ge hσ.1.le,le_trans hσ.2 σ₂_le⟩
lemma tI {t:ℝ} (bo:1 < Real.log |t|):Real.log |t| < Real.log |t| ^ (9:ℝ):= by
  nth_rewrite 1 [← Real.rpow_one <| Real.log |t|]
  exact mod_cast Real.rpow_lt_rpow_left_iff (y:= 1) (z:= 9) bo |>.mpr (by norm_num)
lemma q4 {t:ℝ} (bo:1 < Real.log |t|):Real.log |t| ≤ Real.log |t| ^ (9:ℝ):=
    tI bo |>.le
lemma xc {A C₁ C₂:ℝ} (Apos:0 < A) (C₁pos:0 < C₁) (C₂pos:0 < C₂)
    (hA:A ≤ 1 / 2 * (C₁ / (C₂ * 2)) ^ (4:ℝ)):
    0 < (C₁ * A ^ (3 / 4:ℝ) - C₂ * 2 * A)⁻¹:= by
  simp only [inv_pos,sub_pos]
  apply div_lt_iff₀ (by positivity) |>.mp
  rw [div_eq_mul_inv,← Real.rpow_neg (by positivity),mul_assoc]
  apply lt_div_iff₀' (by positivity) |>.mp
  nth_rewrite 1 [← Real.rpow_one A]
  rw [← Real.rpow_add (by positivity)]
  norm_num
  apply Real.rpow_lt_rpow_iff (z:= 4) (by positivity) (by positivity) (by positivity) |>.mp
  rw [← Real.rpow_mul (by positivity)]
  norm_num
  apply lt_of_le_of_lt hA
  rw [div_mul_comm,mul_one,Real.rpow_ofNat]
  apply half_lt_self
  positivity
lemma y7:
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)) (C:ℝ) (_:0 < C),∀ (σ:ℝ) (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Ico (1 - A / (Real.log |t|) ^ (9:ℝ)) (1 + A / (Real.log |t|) ^ (9:ℝ))),
    1 / ‖riemannZeta (σ + t * I)‖ ≤ C * (Real.log |t|) ^ (7:ℝ):= by
  obtain ⟨C',C'pos,hC₁⟩:= ya
  obtain ⟨A',hA',C₂,C₂pos,hC₂⟩:= vm
  set C₁:= 1 / C'
  let A:= min A' <| (1 / 2:ℝ) * (C₁ / (C₂ * 2)) ^ (4:ℝ)
  have Apos:0 < A:= by have:= hA'.1;positivity
  have Ale:A ≤ 1 / 2:= by dsimp only [A];apply min_le_iff.mpr;left;exact hA'.2
  set C:= (C₁ * A ^ (3 / 4:ℝ) - C₂ * 2 * A)⁻¹
  have Cpos:0 < C:= by
    refine xc (by positivity) (by positivity) (by positivity) ?_
    apply min_le_right
  refine ⟨A,⟨Apos,by linarith [hA'.2]⟩,C,Cpos,?_⟩
  intro σ t t_gt hσ
  have bo:= bo t_gt.le
  have σ_ge:1 - A / Real.log |t| ≤ σ:= by
    apply le_trans ?_ hσ.1
    suffices A / Real.log |t| ^ (9:ℝ) ≤ A / Real.log |t| by linarith
    exact div_le_div₀ Apos.le (by rfl) (by positivity) <| q4 bo
  obtain ⟨_,_,neOne⟩:= jl ⟨Apos,Ale⟩ t_gt σ_ge
  set σ':= 1 + A / Real.log |t| ^ (9:ℝ)
  have σ'_gt:1 < σ':= by simp only [σ',lt_add_iff_pos_right];positivity
  have σ'_le:σ' ≤ 2:= by
    simp only [σ']
    suffices A / Real.log |t| ^ (9:ℝ) < 1 by linarith
    apply div_lt_one (by positivity) |>.mpr
    exact zk (by linarith) bo <| tI bo
  set s:= σ + t * I
  set s':= σ' + t * I
  by_cases h0:‖riemannZeta s‖ ≠ 0
  swap
  · simp only [ne_eq,not_not] at h0;simp only [h0,div_zero];positivity
  apply div_le_iff₀ (by positivity) |>.mpr <| div_le_iff₀' (by positivity) |>.mp ?_
  have pos_aux:0 < (σ' - 1):= by linarith
  calc
    _ ≥ ‖riemannZeta s'‖ - ‖riemannZeta s - riemannZeta s'‖:= ?_
    _ ≥ C₁ * (σ' - 1) ^ ((3:ℝ)/ 4) * Real.log |t| ^ ((-1:ℝ)/ 4) - C₂ * Real.log |t| ^ 2 * (σ' - σ):= ?_
    _ ≥ C₁ * (A / Real.log |t| ^ (9:ℝ)) ^ ((3:ℝ)/ 4) * Real.log |t| ^ ((-1:ℝ)/ 4) - C₂ * Real.log |t| ^ (2:ℝ) * 2 * A / Real.log |t| ^ (9:ℝ):= ?_
    _ ≥ C₁ * A ^ ((3:ℝ)/ 4) * Real.log |t| ^ (-7:ℝ) - C₂ * 2 * A * Real.log |t| ^ (-7:ℝ):= ?_
    _ = (C₁ * A ^ ((3:ℝ)/ 4) - C₂ * 2 * A) * Real.log |t| ^ (-7:ℝ):= by ring
    _ ≥ _:= ?_
  · apply ge_iff_le.mpr
    convert norm_sub_norm_le (a:= riemannZeta s') (b:= riemannZeta s' - riemannZeta s) using 1
    · rw [(by simp:riemannZeta s' - riemannZeta s = -(riemannZeta s - riemannZeta s'))];simp only [norm_neg]
    · simp
  · apply sub_le_sub
    · have:= one_div_le ?_ (by positivity) |>.mp <| hC₁ ⟨σ'_gt,σ'_le⟩ t t_gt
      · convert this using 1
        rw [one_div,mul_inv_rev,mul_comm,mul_inv_rev,mul_comm _ C'⁻¹]
        simp only [one_div C',C₁]
        congr <;> (rw [← Real.rpow_neg (by linarith),neg_div]);rw [neg_neg]
      · apply norm_pos_iff.mpr <| riemannZeta_ne_zero_of_one_lt_re (by simp [σ'_gt])
    · rw [(by simp:riemannZeta s - riemannZeta s' = -(riemannZeta s' - riemannZeta s)),norm_neg]
      refine hC₂ σ σ' t t_gt ?_ σ'_le <| by rw [Set.mem_Ico] at hσ;exact hσ.2
      apply le_trans ?_ hσ.1
      rw [tsub_le_iff_right,← add_sub_right_comm,le_sub_iff_add_le,add_le_add_iff_left]
      exact div_le_div₀ hA'.1.le (by simp [A]) (by positivity) <| q4 bo
  · apply sub_le_sub (by simp only [add_sub_cancel_left,σ'];exact_mod_cast le_rfl) ?_
    rw [mul_div_assoc,mul_assoc _ 2 _]
    apply mul_le_mul (by exact_mod_cast le_rfl) ?_ (by linarith [hσ.2]) (by positivity)
    suffices h:σ' + (1 - A / Real.log |t| ^ (9:ℝ)) ≤ (1 + A / Real.log |t| ^ (9:ℝ)) + σ by
      simp only [tsub_le_iff_right]
      convert! le_sub_right_of_add_le h using 1;ring_nf
    exact add_le_add (by linarith) (by linarith [hσ.1])
  · simp_rw [tsub_le_iff_right,div_eq_mul_inv _ (Real.log |t| ^ (9:ℝ))]
    rw [← Real.rpow_neg (by positivity),Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_mul (by positivity)]
    ring_nf
    conv => rhs;lhs;rw [mul_assoc,← Real.rpow_add (by positivity)]
    rw [(by ring:C₂ * Real.log |t| ^ (2:ℝ) * A * Real.log |t| ^ (-9:ℝ) * 2 = C₂ * (Real.log |t| ^ (2:ℝ) * Real.log |t| ^ (-9:ℝ)) * A * 2)]
    rw [← Real.rpow_add (by positivity)];norm_num;group;exact le_rfl
  · apply div_le_iff₀ (by positivity) |>.mpr
    conv => rw [mul_assoc];rhs;rhs;rw [mul_comm C,← mul_assoc,← Real.rpow_add (by positivity)]
    have:= inv_inv C ▸ mul_inv_cancel₀ (a:= C⁻¹) (by positivity) |>.symm.le
    simpa [C] using this
lemma yB:
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)) (c:ℝ) (_:0 < c),
    ∀ (σ:ℝ)
    (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Ico (1 - A / (Real.log |t|) ^ (9:ℝ)) 1),
    c / (Real.log |t|) ^ (7:ℝ) ≤ ‖riemannZeta (σ + t * I)‖:= by
  obtain ⟨C₁,C₁pos,hC₁⟩:= xa
  obtain ⟨A',hA',C₂,C₂pos,hC₂⟩:= vm
  let A:= min A' ((C₁ / (4 * C₂)) ^ 4)
  have hA:A ∈ Ioc 0 (1 / 2):=
    ⟨lt_min hA'.1 (by positivity),(min_le_left A' _).trans hA'.2⟩
  let C:= C₁ * A ^ ((3:ℝ) /4) - 2 * C₂ * A
  have hc_pos:0 < C:= by
    have:= A.rpow_le_rpow hA.1.le (min_le_right _ _) (inv_pos.mpr four_pos).le
    erw [Real.pow_rpow_inv_natCast (div_pos C₁pos (mul_pos four_pos C₂pos)).le four_ne_zero,
      le_div_iff₀ (mul_pos four_pos C₂pos)] at this
    norm_num [mul_assoc,C,mul_left_comm,C₂pos,hA.1,
      (mul_le_mul_of_nonneg_right this (A.rpow_nonneg hA.1.le _)).trans_lt',←A.rpow_add]
  refine ⟨A,hA,C,hc_pos,fun σ t L ⟨σ_low_bound,σ_le_one⟩=>?_⟩
  let σ':= 1 + A / Real.log |t| ^ (9:ℝ)
  have triangular:‖riemannZeta (σ + t * I)‖ ≥ ‖riemannZeta (σ' + t * I)‖ - ‖riemannZeta (σ + t * I) - riemannZeta (σ' + t * I)‖:= by
    apply sub_le_iff_le_add.mpr.comp (sub_sub_self @_ (@_:ℂ)▸norm_sub_le _ _).trans
      (by rw [add_comm])
  have one_leLogT:1 ≤ Real.log |t|:= (bo L.le).le
  have one_half_le_log_pow:1 / 2 ≤ Real.log |t| ^ 9:=
    one_half_lt_one.le.trans <| one_le_pow₀ one_leLogT
  have σ'_ge:1 ≤ σ':= by
    simp_all only [gt_iff_lt,mem_Ioc,Real.log_abs,one_div,and_imp,tsub_le_iff_right,
      lt_inf_iff,div_pos_iff_of_pos_left,Nat.ofNat_pos,mul_pos_iff_of_pos_left,pow_pos,
      and_self,inf_le_iff,true_or,sub_pos,mem_Ico,and_true,ofReal_add,ofReal_one,
      ofReal_div,ge_iff_le,le_add_iff_nonneg_right,A,C,σ']
    apply div_nonneg
    · apply le_min
      · linarith
      · have:(C₁ / (4 * C₂)) ^ 4 = ((C₁ / (4 * C₂)) ^ 2) ^ 2:= by ring
        rw [this]
        apply sq_nonneg
    · positivity
  have right_sub:-‖riemannZeta (σ + t * I) - riemannZeta (σ' + t * I)‖ ≥ - C₂ * Real.log |t| ^ 2 * (σ' - σ):= by
    change - C₂ * Real.log |t| ^ 2 * (σ' - σ) ≤ -‖riemannZeta (σ + t * I) - riemannZeta (σ' + t * I)‖
    have:= hC₂ σ σ' t L ?_ ?_ ?_
    · convert! neg_le_neg this using 1
      · ring
      · congr! 1
        have:riemannZeta (↑σ + ↑t * I) - riemannZeta (↑σ' + ↑t * I) =
            - (riemannZeta (↑σ' + ↑t * I) - riemannZeta (↑σ + ↑t * I)):= by ring
        rw [this,norm_neg]
    · have:1 - A' / Real.log |t| ≤ (1:ℝ) - A / (Real.log |t|) ^ (9:ℝ):= by
        gcongr
        · exact hA'.1.le
        · bound
        · rw [← Real.rpow_one (Real.log |t|),← Real.rpow_mul (by linarith),one_mul]
          exact Real.rpow_le_rpow_of_exponent_le one_leLogT Nat.one_le_ofNat
      linarith
    · have:σ' ≤ 1 + A:= by
        simp_all only [gt_iff_lt,mem_Ioc,Real.log_abs,one_div,and_imp,tsub_le_iff_right,
          lt_inf_iff,div_pos_iff_of_pos_left,Nat.ofNat_pos,mul_pos_iff_of_pos_left,pow_pos,
          and_self,inf_le_iff,true_or,sub_pos,mem_Ico,and_true,ofReal_add,ofReal_one,
          ofReal_div,ge_iff_le,le_add_iff_nonneg_right,add_le_add_iff_left,le_inf_iff,
          σ',A,C]
        have:1 ≤ Real.log t ^ (9:ℝ):= Real.one_le_rpow one_leLogT (Nat.ofNat_nonneg' 9)
        refine ⟨?_,?_⟩
        · rw [← min_div_div_right]
          · rw [min_le_iff]
            left
            bound
          · exact le_trans (zero_le_one) this
        · rw [← min_div_div_right]
          · rw [min_le_iff]
            right
            bound
          · exact le_trans (zero_le_one) this
      · bound [hA.2]
    · linarith
  have right':-‖riemannZeta (σ + t * I) - riemannZeta (σ' + t * I)‖ ≥ - C₂ * 2 * A / Real.log |t| ^ 7:= by
    have:= (abs t).log_pos (by bound)
    refine right_sub.trans' ((div_le_iff₀ (pow_pos this 7)).2 @?_|>.trans
      (mul_le_mul_of_nonpos_left (sub_le_sub_left σ_low_bound (1+_))
        (by ·linear_combination C₂*this*(.log |t|))))
    exact (mod_cast (by linear_combination (2 *_* A) *div_self ↑(pow_pos this 09).ne'))
  have left_sub:‖riemannZeta (σ' + t * I)‖ ≥ C₁ * (σ' - 1) ^ ((3:ℝ) /4) / Real.log |t| ^ 4:= by
    use (hC₁ ⟨lt_add_of_pos_right (1) (by bound[hA.1]),
      add_le_of_le_sub_left ((div_le_iff₀ (by bound)).2 (hA.2.trans (?_)))⟩ t L).trans' ?_
    · norm_num only [one_mul,Real.rpow_ofNat,one_half_le_log_pow]
    · simp_all only [gt_iff_lt,mem_Ioc,lt_inf_iff,div_pos_iff_of_pos_left,Nat.ofNat_pos,
        mul_pos_iff_of_pos_left,pow_pos,and_self,inf_le_iff,true_or,sub_pos,mem_Ico,
        ofReal_add,ofReal_one,ofReal_div,ge_iff_le,le_add_iff_nonneg_right,neg_mul,
        neg_le_neg_iff,add_sub_cancel_left,σ',A,C]
      gcongr
      have:Real.log |t| ^ ((1:ℝ) / 4) ≤ Real.log |t| ^ (4:ℝ):=
        Real.rpow_le_rpow_of_exponent_le one_leLogT (by norm_num)
      exact_mod_cast this
  have left':‖riemannZeta (σ' + t * I)‖ ≥ C₁ * A ^ ((3:ℝ) /4) / Real.log |t| ^ 7:= by
    contrapose! hC₁
    use σ',⟨lt_add_of_pos_right 1<|by bound[hA'.1],
      add_le_of_le_sub_left ((div_le_iff₀ (by bound)).2 (hA.2.trans ?_))⟩,t,L,hC₁.trans_le ?_
    · norm_num only [one_mul,Real.rpow_ofNat,one_half_le_log_pow]
    · norm_num only [σ',add_sub_cancel_left,A.div_rpow hA.1.le,mul_div,pow_pos,L.trans',
        ←Real.rpow_natCast,←Real.rpow_mul,le_of_lt,Real.log_pos,refl,div_div,←Real.rpow_sub]
      rw [Real.div_rpow hA.1.le,← Real.rpow_mul (by linarith),← mul_div_assoc,div_div,← Real.rpow_add (by linarith)]
      · norm_num
      · apply Real.rpow_nonneg (by linarith)
  have ineq:‖riemannZeta (σ + t * I)‖ ≥ (C₁ * A ^ ((3:ℝ) /4) - C₂ * 2 * A) / Real.log |t| ^ 7:= by
    linear_combination left'+triangular+right'
  rw [mul_comm C₂] at ineq
  exact_mod_cast ineq
def pP (n:ℝ):Prop:= ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)),
    ∀ (σ:ℝ) (t:ℝ) (_:3 < |t|) (_:σ ∈ Ico (1 - A / (Real.log |t|) ^ n) 1),
    riemannZeta (σ + t * I) ≠ 0
lemma x7:pP 9:= by
  obtain ⟨A,hA,c,hc,h_lower⟩:= yB
  refine ⟨A,hA,?_⟩
  intro σ t ht hσ h_zero
  have:= h_lower σ t ht hσ
  rw [h_zero,norm_zero] at this
  have pos_bound:0 < c / (Real.log |t|) ^ (7:ℝ):= by
    apply div_pos hc
    apply Real.rpow_pos_of_pos
    apply Real.log_pos
    linarith
  linarith
lemma xf:
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)) (C:ℝ) (_:0 < C),∀ (σ:ℝ) (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Ico (1 - A / Real.log |t| ^ (9:ℝ)) (1 + A / Real.log |t| ^ (9:ℝ))),
      ‖(deriv riemannZeta) (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ C * Real.log |t| ^ (9:ℝ):= by
  obtain ⟨A,hA,C,hC,h⟩:= y7
  obtain ⟨A',hA',C',hC',h'⟩:= rS
  use min A A',⟨lt_min hA.1 hA'.1,min_le_of_right_le hA'.2⟩,C * C',mul_pos hC hC'
  intro σ t t_gt ⟨σ_ge,σ_lt⟩
  have logt_gt:(1:ℝ) < Real.log |t|:= bo t_gt.le
  have σ_ge':1 - A / Real.log |t| ^ (9:ℝ) ≤ σ:= by
    apply le_trans (tsub_le_tsub_left ?_ 1) σ_ge
    apply div_le_div_of_nonneg_right (min_le_left A A')
    apply Real.rpow_nonneg
    linarith
  have σ_ge'':1 - A' / Real.log |t| ≤ σ:= by
    apply le_trans (tsub_le_tsub_left ?_ 1) σ_ge
    apply div_le_div₀ hA'.1.le (min_le_right A A') (lt_trans (by norm_num) logt_gt) ?_
    rw [← Real.rpow_one (Real.log |t|),← Real.rpow_mul (by linarith),one_mul]
    exact Real.rpow_le_rpow_of_exponent_le logt_gt.le Nat.one_le_ofNat
  replace h:= h σ t t_gt ⟨σ_ge',by calc
    σ < 1 + min A A' / Real.log |t| ^ (9:ℝ):= σ_lt
    _ ≤ 1 + A / Real.log |t| ^ (9:ℝ):= by gcongr;simp⟩
  replace h':= h' σ t t_gt ⟨σ_ge'',by
   calc
    σ ≤ 1 + min A A' / Real.log |t| ^ (9:ℝ):= by linarith [σ_lt]
    _ ≤ 1 + (1/2) / Real.log |t| ^ (9:ℝ):= by gcongr;simp [Set.mem_Ioc] at hA' hA ⊢;simp [hA.2]
    _ ≤ 1 + (1/2) / 1:= by
          gcongr
          calc
            1 ≤ Real.log |t|:= by linarith
            _ ≤ (Real.log |t|) ^ (9:ℝ):= Real.self_le_rpow_of_one_le (by linarith) (by linarith)
    _ ≤ 2:= by linarith
    ⟩
  simp only [norm_div]
  convert! mul_le_mul h h' (by simp) ?_ using 1 <;> (norm_cast;ring_nf);positivity
lemma zx:ContinuousOn riemannZeta (univ \ {1}):= by
  apply continuousOn_of_forall_continuousAt (fun x hx ↦ ?_)
  apply DifferentiableAt.continuousAt (𝕜:= ℂ)
  convert differentiableAt_riemannZeta ?_
  simp only [Set.mem_sdiff,mem_univ,mem_singleton_iff,true_and] at hx
  exact hx
lemma sW (T:ℝ):
    ∃ (σ:ℝ) (_:σ < 1),∀ (t:ℝ) (_:|t| ≤ T)
    (σ':ℝ) (_:σ' ≥ σ),riemannZeta (σ' + t * I) ≠ 0:= by
  by_contra! h
  have hn (n:ℕ):= h (1 - 1 / (n + 1)) (sub_lt_self _ (by positivity))
  have:∃ (tn:ℕ → ℝ) (σn:ℕ → ℝ),(∀ n,σn n ≤ 1) ∧
    (∀ n,(1:ℝ) - 1 / (n + 1) ≤ σn n) ∧ (∀ n,|tn n| ≤ T) ∧
    (∀ n,riemannZeta (σn n + tn n * I) = 0):= by
    choose t ht σ' hσ' hriemannZeta using hn
    refine ⟨t,σ',?_,hσ',ht,hriemannZeta⟩
    intro n
    by_contra! hσn
    have:= riemannZeta_ne_zero_of_one_lt_re (s:= σ' n + t n * I)
    simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,
      add_zero,ne_eq] at this
    exact this hσn (hriemannZeta n)
  choose t σ' hσ'_le hσ'_ge ht hriemannZeta using this
  have σTo1:Filter.Tendsto σ' Filter.atTop (𝓝 1):= by
    use sub_zero (1:ℝ)▸tendsto_order.2 ⟨fun A B=>? _,fun A B=>?_⟩
    · apply (((tendsto_inv_atTop_nhds_zero_nat.comp
        (Filter.tendsto_add_atTop_nat (1))).congr (by norm_num)).const_sub 1).eventually_const_lt
          B|>.mono (hσ'_ge ·|>.trans_lt')
    · norm_num[(hσ'_le _).trans_lt,B.trans_le']
  have:∃ (t₀:ℝ) (subseq:ℕ → ℕ),
      Filter.Tendsto (t ∘ subseq) Filter.atTop (𝓝 t₀) ∧
      Filter.Tendsto subseq Filter.atTop Filter.atTop:= by
    refine (isCompact_Icc.isSeqCompact fun and => abs_le.1 (ht and)).imp fun and ⟨x,A,B,_⟩ => ?_
    use A,by omega,B.tendsto_atTop
  obtain ⟨t₀,subseq,tTendsto,subseqTendsto⟩:= this
  have σTo1:Filter.Tendsto (σ' ∘ subseq) Filter.atTop (𝓝 1):=
    σTo1.comp subseqTendsto
  have (n:ℕ):riemannZeta (σ' (subseq n) + I * (t (subseq n))) = 0:= by
    convert hriemannZeta (subseq n) using 3
    ring
  have ToOneT0:Filter.Tendsto (fun n ↦ (σ' (subseq n):ℂ) + Complex.I * (t (subseq n))) Filter.atTop
      (𝓝[≠]((1:ℂ) + I * t₀)):= by
    simp_rw [tendsto_nhdsWithin_iff,Function.comp_def] at tTendsto ⊢
    constructor
    · exact (σTo1.ofReal.add (tTendsto.ofReal.const_mul _)).trans (by simp)
    · filter_upwards with n
      apply ne_of_apply_ne riemannZeta
      rw [this]
      apply Ne.symm
      apply riemannZeta_ne_zero_of_one_le_re
      simp only [add_re,one_re,mul_re,I_re,ofReal_re,zero_mul,I_im,ofReal_im,mul_zero,
        sub_self,add_zero,le_refl]
  by_cases ht₀:t₀ = 0
  · have ZetaBlowsUp:∀ᶠ s in 𝓝[≠](1:ℂ),‖riemannZeta s‖ ≥ 1:= by
      simp_all only [ge_iff_le,one_div,tsub_le_iff_right,Function.comp_def,ofReal_zero,
        mul_zero,add_zero,norm_eq_sqrt_real_inner,Complex.inner,mul_re,conj_re,conj_im,
        mul_neg,sub_neg_eq_add,Real.one_le_sqrt,eventually_nhdsWithin_iff,mem_compl_iff,
        mem_singleton_iff]
      contrapose! h
      simp_all only [ne_eq]
      delta abs at*
      exfalso
      simp_rw [Metric.nhds_basis_ball.frequently_iff]at*
      choose! I A B using h
      choose a s using exists_seq_strictAnti_tendsto (0:ℝ)
      apply ((isCompact_closedBall _ _).isSeqCompact
        fun and=>(A _ (s.2.1 and)).le.trans (s.2.2.bddAbove_range.some_mem ⟨and,rfl⟩)).elim
      simp only [Metric.mem_ball,dist_eq_norm_sub] at A
      refine fun and ⟨a,H,S,M⟩=> ?_
      refine absurd (tendsto_nhds_unique M (tendsto_sub_nhds_zero_iff.1
        ((squeeze_zero_norm fun and=>le_of_lt (A _ (s.2.1 _)))
          (s.2.2.comp S.tendsto_atTop)))) fun and=>?_
      norm_num[*,Function.comp_def] at M
      have:=@riemannZeta_residue_one
      use one_ne_zero (tendsto_nhds_unique (this.comp (tendsto_nhdsWithin_iff.2
        ⟨M,.of_forall (by norm_num[*])⟩)) (squeeze_zero_norm ?_
          ((M.sub_const 1).norm.trans (by rw [sub_self,norm_zero]))))
      use fun and =>.trans (norm_mul_le_of_le ↑(le_rfl) (Complex.norm_def _▸Real.sqrt_le_one.mpr
        (B ↑_ (s.2.1 ↑_)).right.le)) (by rw [mul_one])
    have ZetaNonZ:∀ᶠ s in 𝓝[≠](1:ℂ),riemannZeta s ≠ 0:= by
      filter_upwards [ZetaBlowsUp]
      intro s hs hfalse
      rw [hfalse] at hs
      simp only [norm_zero,ge_iff_le] at hs
      linarith
    rw [ht₀] at ToOneT0
    simp only [ofReal_zero,mul_zero,add_zero] at ToOneT0
    rcases (ToOneT0.eventually ZetaNonZ).exists with ⟨n,hn⟩
    exact hn (this n)
  · have zetaIsZero:riemannZeta (1 + Complex.I * t₀) = 0:= by
      have cont:= @zx
      use isClosed_singleton.isSeqClosed
        this
        (.comp
          (cont.continuousAt.comp (eventually_ne_nhds (by field_simp;simp [ht₀])).mono
            fun and=>.intro ⟨⟩)
          (ToOneT0.trans (inf_le_left)))
    exact riemannZeta_ne_zero_of_one_le_re (s:= 1 + I * t₀) (by simp) zetaIsZero
lemma qX {S:Set ℂ} (s_ne_one:1 ∉ S)
    (nonzero:∀ s ∈ S,riemannZeta s ≠ 0):
    ax (fun s ↦ (deriv riemannZeta) s / riemannZeta s) S:= by
  apply DifferentiableOn.div _ _ nonzero <;> intro s hs <;> apply DifferentiableAt.differentiableWithinAt
  · apply dJ
    exact ne_of_mem_of_not_mem hs s_ne_one
  · apply differentiableAt_riemannZeta
    exact ne_of_mem_of_not_mem hs s_ne_one
theorem tp:
    ∃ (σ₂:ℝ) (_:σ₂ < 1),ax (fun (s:ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
      (([[σ₂,2]] ×ℂ [[-3,3]]) \ {1}):= by
  obtain ⟨σ₂,hσ₂_lt_one,hζ_ne_zero⟩:= sW 3
  refine ⟨σ₂,hσ₂_lt_one,?_⟩
  let U:= ([[σ₂,2]] ×ℂ [[-3,3]]) \ {1}
  have s_in_U_im_le3:∀ s ∈ U,|s.im| ≤ 3:= by
    intro s hs
    rw [Set.mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox,_hne⟩
    rcases hbox with ⟨hre,him⟩
    simp only [Set.mem_preimage] at him
    obtain ⟨him_lower,him_upper⟩:= him
    apply abs_le.2
    simp only [neg_le_self_iff,Nat.ofNat_nonneg,inf_of_le_left] at him_lower
    simp only [neg_le_self_iff,Nat.ofNat_nonneg,sup_of_le_right] at him_upper
    exact ⟨him_lower,him_upper⟩
  have s_in_U_re_ges2:∀ s ∈ U,σ₂ ≤ s.re:= by
    intro s hs
    rw [Set.mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox,_hne⟩
    rcases hbox with ⟨hre,_him⟩
    simp only [Set.mem_preimage] at hre
    obtain ⟨hre_lower,hre_upper⟩:= hre
    have:min σ₂ 2 = σ₂:= by
      apply min_eq_left
      linarith [hσ₂_lt_one]
    rwa [← this]
  apply qX
  · exact Set.notMem_sdiff_of_mem rfl
  · intro s hs
    rw[← re_add_im s]
    apply hζ_ne_zero
    · apply s_in_U_im_le3 _ hs
    · apply s_in_U_re_ges2 _ hs
lemma sR:∃ (σ₂:ℝ)
  (_:σ₂ ∈ Ioo 0 1),ax (fun (s:ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
    (([[σ₂,2]] ×ℂ [[-3,3]]) \ {1}):= by
  obtain ⟨σ₂',σ₂'_lt_one,holo2'⟩:= tp
  let σ₂:ℝ:= max σ₂' (1 / 2)
  have σ₂_pos:0 < σ₂:= by bound
  have σ₂_lt_one:σ₂ < 1:= by bound
  refine ⟨σ₂,⟨σ₂_pos,σ₂_lt_one⟩,holo2'.mono (fun s hs ↦ ?_)⟩
  simp only [neg_le_self_iff,Nat.ofNat_nonneg,uIcc_of_le,Set.mem_sdiff,mem_reProdIm,mem_Icc,
    mem_singleton_iff] at hs ⊢
  refine ⟨?_,hs.2⟩
  refine ⟨?_,hs.1.2⟩
  rcases hs.1.1 with ⟨left,right⟩
  constructor
  · apply le_trans _ left
    apply min_le_min_right
    apply le_max_left
  · rw [max_eq_right (by linarith)] at right ⊢
    exact right
def eR (n:ℝ):Prop:= ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)),
    ∀ (T:ℝ) (_:3 ≤ T),
    ax (fun (s:ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
      (((Icc ((1:ℝ) - A / Real.log T ^ n) 2) ×ℂ (Icc (-T) T)) \ {1})
lemma rC {n:ℝ} (ZetaZeroFree:pP n) (n_pos:0 < n):
  eR n:= by
  obtain ⟨A,A_inter,restOfZetaZeroFree⟩:= ZetaZeroFree
  obtain ⟨σ₁,σ₁_lt_one,noZerosInBox⟩:= sW 3
  let A₀:= min A ((1 - σ₁) * Real.log 3 ^ n)
  refine ⟨A₀,?_,?_⟩
  · constructor
    · apply lt_min A_inter.1
      bound
    · exact le_trans (min_le_left _ _) A_inter.2
  intro T hT
  apply qX
  · exact Set.notMem_sdiff_of_mem rfl
  intro s hs
  rcases le_or_gt 1 s.re with one_le|lt_one
  · exact riemannZeta_ne_zero_of_one_le_re one_le
  rw [← re_add_im s]
  have:= Complex.mem_reProdIm.mp hs.1
  rcases lt_or_ge 3 |s.im| with gt3|le3
  · apply restOfZetaZeroFree _ _ gt3
    refine ⟨?_,lt_one⟩
    calc
      _ ≤ 1 - A₀ / Real.log T ^ n:= by
        gcongr
        · exact A_inter.1.le
        · bound
        · bound
        · bound
        · exact abs_le.mpr ⟨this.2.1,this.2.2⟩
      _ ≤ _:= by exact this.1.1
  · apply noZerosInBox _ le3
    calc
      _ ≥ 1 - A₀ / Real.log T ^ n:= by exact this.1.1
      _ ≥ 1 - A₀ / Real.log 3 ^ n:= by
        gcongr
        apply le_min A_inter.1.le
        bound
      _ ≥ 1 - (((1 - σ₁) * Real.log 3 ^ n)) / Real.log 3 ^ n:= by
        gcongr
        apply min_le_right
      _ = _:= by field_simp;simp
theorem sS:eR 9:= by
  apply rC x7 Nat.ofNat_pos'
theorem i8 (f:ℕ → ℂ)
    (h:Summable f):Summable (fun n ↦ (f n).re):= by
  rcases h with ⟨s,hs⟩
  exact ⟨s.re,hasSum_re hs⟩
open ArithmeticFunction (vonMangoldt)
open scoped ComplexOrder in
theorem bY
    (σ₀ σ₁ t:ℝ) (σ₀_gt_one:1 < σ₀) (σ₀_lt_σ₁:σ₀ ≤ σ₁):
    ‖(- (deriv riemannZeta) (σ₁ + t * I) / riemannZeta (σ₁ + t * I))‖ ≤ ‖(deriv riemannZeta) σ₀ / riemannZeta σ₀‖:= by
  let s₁:= σ₁ + t * I
  have s₁_re_eq_sigma:s₁.re = σ₁:= by
    rw [add_re,ofReal_re,mul_I_re,ofReal_im]
    ring
  have s₀_re_eq_sigma:(↑σ₀:ℂ).re = σ₀:= by
    rw [ofReal_re]
  let s₀:= σ₀
  have σ₁_gt_one:1 < σ₁:= by exact lt_of_le_of_lt' σ₀_lt_σ₁ σ₀_gt_one
  have s₀_gt_one:1 < (↑σ₀:ℂ).re:= by exact σ₀_gt_one
  have s₁_re_geq_one:1 < s₁.re:= by exact lt_of_lt_of_eq σ₁_gt_one (id (Eq.symm s₁_re_eq_sigma))
  rw [← (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₁_re_geq_one)]
  unfold LSeries
  have summable_von_mangoldt_at_σ₀:Summable (fun i ↦ LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀ i):= by
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt σ₀_gt_one
  have summable_re_von_mangoldt_at_σ₀:
      Summable (fun i ↦ (LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀ i).re):= by
    exact i8 (LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀)
      summable_von_mangoldt_at_σ₀
  have summable_abs_value:Summable (fun i ↦ ‖LSeries.term (fun n ↦ ↑(vonMangoldt n)) s₁ i‖):= by
    rw [summable_norm_iff]
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt s₁_re_geq_one
  apply le_trans <| norm_tsum_le_tsum_norm summable_abs_value
  rw [← norm_neg,← neg_div,← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₀_gt_one]
  unfold LSeries
  rw [← re_eq_norm.mpr,re_tsum summable_von_mangoldt_at_σ₀]
  · apply Summable.tsum_mono summable_abs_value summable_re_von_mangoldt_at_σ₀
    intro n
    beta_reduce
    apply le_trans <| LSeries.norm_term_le_of_re_le_re (s:= σ₀) _ _ _
    · rw [re_eq_norm.mpr]
      apply LSeries.term_nonneg
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
    · rwa [s₁_re_eq_sigma,s₀_re_eq_sigma]
  · apply tsum_nonneg
    intro n
    apply LSeries.term_nonneg
    exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
theorem tw:∃C ≥ 0,∀(σ₀ t:ℝ),1 < σ₀ →
    ‖- (deriv riemannZeta) (σ₀ + t * I) / riemannZeta (σ₀ + t * I)‖ ≤ (σ₀ - 1)⁻¹ + C:= by
  let ⟨U,⟨U_in_nhds,zeta_residue_on_U⟩⟩:= kf
  let ⟨open_in_U,⟨open_in_U_subs_U,open_in_U_is_open,one_in_open_U⟩⟩:=
    mem_nhds_iff.mp U_in_nhds
  let ⟨ε₀,⟨ε_pos,metric_ball_around_1_is_in_U'⟩⟩:=
    EMetric.isOpen_iff.mp open_in_U_is_open (1:ℂ) one_in_open_U
  let ε:= if ε₀ = ⊤ then ENNReal.ofReal 1 else ε₀
  have O1:ε ≠ ⊤:= by
    unfold ε
    by_cases h:ε₀ = ⊤ <;> simp [*]
  have metric_ball_around_1_is_in_U:
    Metric.eball (1:ℂ) ε ⊆ U:= by
      unfold ε
      by_cases h:ε₀ = ⊤
      · simp only [↓reduceIte,ENNReal.ofReal_one,h]
        have T:Metric.eball (1:ℂ) 1 ⊆ Metric.eball 1 ε₀:= by
          simp [*]
        exact subset_trans (subset_trans T metric_ball_around_1_is_in_U') open_in_U_subs_U
      · simp only [h,↓reduceIte]
        exact subset_trans metric_ball_around_1_is_in_U' open_in_U_subs_U
  have O2:ε ≠ 0:= by
    unfold ε
    by_cases h:ε₀ = ⊤
    · simp [*]
    · simp only [↓reduceIte,ne_eq,h]
      exact pos_iff_ne_zero.mp ε_pos
  let metric_ball_around_1:= Metric.eball (1:ℂ) ε
  let ε_div_two:= ε / 2
  let boundary:= ENNReal.toReal (1 + ε_div_two)
  let ⟨bound,⟨bound_pos,bound_prop⟩⟩:=
      BddAbove.exists_ge zeta_residue_on_U 0
  have boundary_geq_one:1 < boundary:= by
      unfold boundary
      have Z:(1:ENNReal).toReal = 1:= by rfl
      rw [←Z]
      have U:ε_div_two ≠ ⊤:= by
        refine ENNReal.div_ne_top O1 ?_
        simp
      simp only [ENNReal.toReal_one,ne_eq,ENNReal.one_ne_top,not_false_eq_true,
        ENNReal.toReal_add _ U,lt_add_iff_pos_right,gt_iff_lt]
      refine ENNReal.toReal_pos ?_ ?_
      · unfold ε_div_two
        simp [*]
      · exact U
  let const:ℝ:= bound
  let final_const:ℝ:= (boundary - 1)⁻¹ + const
  have final_const_pos:final_const ≥ 0:= by bound
  have const_le_final_const:const ≤ final_const:= by bound
  refine ⟨final_const,final_const_pos,fun σ₀ t σ₀_gt ↦ ?_⟩
  have U4:ENNReal.ofReal 1 ≠ ⊤:= by exact ENNReal.ofReal_ne_top
  have Z0:ε_div_two.toReal < ε.toReal:= by
    exact ENNReal.toReal_strict_mono O1 <| ENNReal.half_lt_self O2 O1
  by_cases! h:σ₀ ≤ boundary
  · have σ₀_in_ball:(↑σ₀:ℂ) ∈ metric_ball_around_1:= by
      unfold metric_ball_around_1
      unfold Metric.eball
      simp only [mem_setOf_eq]
      rw [edist_dist,dist_eq_norm]
      norm_cast
      have U:0 ≤ σ₀ - 1:= by linarith
      simp only [Real.norm_of_nonneg U,gt_iff_lt]
      simp only [ENNReal.ofReal_lt_iff_lt_toReal U O1]
      calc
        _ ≤ boundary - 1:= by linarith
        _ = ENNReal.toReal (1 + ε_div_two) - 1:= rfl
        _ = ENNReal.toReal (1 + ε_div_two) - ENNReal.toReal (ENNReal.ofReal 1):= by simp
        _ ≤ ENNReal.toReal (1 + ε_div_two - ENNReal.ofReal 1):= ENNReal.le_toReal_sub U4
        _ = ENNReal.toReal (ε_div_two):= by
          simp only [ENNReal.ofReal_one,ENNReal.addLECancellable_iff_ne,ne_eq,
            ENNReal.one_ne_top,not_false_eq_true,AddLECancellable.add_tsub_cancel_left]
        _ < ε.toReal:= Z0
    have σ₀_in_U:(↑σ₀:ℂ) ∈ (U \ {1}):= by
      refine Set.mem_sdiff_singleton.mpr ?_
      constructor
      · exact metric_ball_around_1_is_in_U σ₀_in_ball
      · by_contra a
        have U:σ₀ = 1:= by exact ofReal_eq_one.mp a
        rw [U] at σ₀_gt
        linarith
    have bdd:= Set.forall_mem_image.mp bound_prop (σ₀_in_U)
    simp only [Function.comp_apply,Pi.sub_apply,Pi.neg_apply,Pi.div_apply] at bdd
    calc
      _ ≤ ‖(deriv riemannZeta) σ₀ / riemannZeta σ₀‖:= by
        exact bY σ₀ σ₀ t (σ₀_gt) (by simp)
      _ = ‖- (deriv riemannZeta) σ₀ / riemannZeta σ₀‖:= by simp only [Complex.norm_div,norm_neg]
      _ = ‖(- (deriv riemannZeta) σ₀ / riemannZeta σ₀ - (σ₀ - 1)⁻¹) + (σ₀ - 1)⁻¹‖:= by
        simp only [Complex.norm_div,norm_neg,ofReal_inv,ofReal_sub,ofReal_one,sub_add_cancel]
      _ ≤ ‖(- (deriv riemannZeta) σ₀ / riemannZeta σ₀ - (σ₀ - 1)⁻¹)‖ + ‖(σ₀ - 1)⁻¹‖:= by
        have Z:= norm_add_le (- (deriv riemannZeta) σ₀ / riemannZeta σ₀ - (σ₀ - 1)⁻¹) ((σ₀ - 1)⁻¹)
        norm_cast at Z
      _ ≤ const + ‖(σ₀ - 1)⁻¹‖:= by
        have U:= add_le_add_left bdd ‖(σ₀ - 1)⁻¹‖
        ring_nf at U
        ring_nf
        norm_cast at U
        norm_cast
      _ ≤ const + (σ₀ - 1)⁻¹:= by
        simp [norm_inv]
        have pos:0 ≤ σ₀ - 1:= by
          linarith
        simp [abs_of_nonneg pos]
      _ = (σ₀ - 1)⁻¹ + const:= by
        rw [add_comm]
      _ ≤ (σ₀ - 1)⁻¹ + final_const:= by
        simp [const_le_final_const]
  · have boundary_in_ball:(↑boundary:ℂ) ∈ metric_ball_around_1:= by
      unfold metric_ball_around_1
      unfold Metric.eball
      simp only [mem_setOf_eq]
      rw [edist_dist,dist_eq_norm]
      norm_cast
      have U:0 ≤ boundary - 1:= by linarith
      simp only [Real.norm_of_nonneg U,gt_iff_lt]
      simp only [ENNReal.ofReal_lt_iff_lt_toReal U O1]
      calc
        _ = ENNReal.toReal (1 + ε_div_two) - 1:= rfl
        _ = ENNReal.toReal (1 + ε_div_two) - ENNReal.toReal (ENNReal.ofReal 1):= by simp
        _ ≤ ENNReal.toReal (1 + ε_div_two - ENNReal.ofReal 1):= ENNReal.le_toReal_sub U4
        _ = ENNReal.toReal (ε_div_two):= by
          simp only [ENNReal.ofReal_one,ENNReal.addLECancellable_iff_ne,ne_eq,
            ENNReal.one_ne_top,not_false_eq_true,AddLECancellable.add_tsub_cancel_left]
        _ < ε.toReal:= Z0
    have boundary_in_U:(↑boundary:ℂ) ∈ U \ {1}:= by
      refine Set.mem_sdiff_singleton.mpr ?_
      constructor
      · exact metric_ball_around_1_is_in_U boundary_in_ball
      · by_contra a
        norm_cast at a
        norm_cast at boundary_geq_one
        simp [←a] at boundary_geq_one
    have bdd:= Set.forall_mem_image.mp bound_prop (boundary_in_U)
    calc
      _ ≤ ‖(deriv riemannZeta) boundary / riemannZeta boundary‖:= by
        exact bY boundary σ₀ t
          (boundary_geq_one) (by linarith)
      _ = ‖- (deriv riemannZeta) boundary / riemannZeta boundary‖:= by simp only [Complex.norm_div,norm_neg]
      _ = ‖(- (deriv riemannZeta) boundary / riemannZeta boundary - (boundary - 1)⁻¹) + (boundary - 1)⁻¹‖:= by
        simp only [Complex.norm_div,norm_neg,ofReal_inv,ofReal_sub,ofReal_one,sub_add_cancel]
      _ ≤ ‖(- (deriv riemannZeta) boundary / riemannZeta boundary - (boundary - 1)⁻¹)‖ + ‖(boundary - 1)⁻¹‖:= by
        have Z:= norm_add_le (- (deriv riemannZeta) boundary / riemannZeta boundary - (boundary - 1)⁻¹) ((boundary - 1)⁻¹)
        norm_cast at Z
      _ ≤ const + ‖(boundary - 1)⁻¹‖:= by
        have U9:= add_le_add_left bdd ‖(boundary - 1)⁻¹‖
        ring_nf at U9
        ring_nf
        norm_cast at U9
        norm_cast
        simpa [*] using! U9
      _ ≤ const + (boundary - 1)⁻¹:= by
        simp [norm_inv]
        have pos:0 ≤ boundary - 1:= by
          linarith
        simp [abs_of_nonneg pos]
      _ = (boundary - 1)⁻¹ + const:= by
        rw [add_comm]
      _ = final_const:= by rfl
      _ ≤ _:= by bound
def ki (n₁ n₂:ℝ):Prop:= ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2))
  (C:ℝ) (_:0 < C),∀ (σ:ℝ) (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Ici (1 - A / Real.log |t| ^ n₁)),‖(deriv riemannZeta) (σ + t * I) / riemannZeta (σ + t * I)‖ ≤
      C * Real.log |t| ^ n₂
lemma t8:ki 9 9:= by
  let ⟨A,pf_A,C,C_pos,ζbd_in⟩:= xf
  let ⟨C_triv,⟨pf_C_triv,ζbd_out⟩⟩:= tw
  have T0:A > 0:= pf_A.1
  have ha:1 ≤ A⁻¹:= by
    simp only [one_div,mem_Ioc,true_and,T0] at pf_A
    have U:= (inv_le_inv₀ (by positivity) (by positivity)).mpr pf_A
    simp only [inv_inv] at U
    linarith
  refine ⟨A,pf_A,((1 + C + C_triv) * A⁻¹),(by positivity),fun σ t hyp_t hyp_σ ↦ ?_⟩
  have logt_gt':(1:ℝ) < Real.log |t| ^ (9:ℝ):= by
    calc
      1 < Real.log |t|:= bo hyp_t.le
      _ ≤ (Real.log |t|) ^ (9:ℝ):= q4 (bo hyp_t.le)
  have logt_gt'':(1:ℝ) < 1 + A / Real.log |t| ^ (9:ℝ):= by
    simp only [lt_add_iff_pos_right,div_pos_iff_of_pos_left,T0]
    positivity
  have T1:∀⦃σ:ℝ⦄,1 + A / Real.log |t| ^ (9:ℝ) ≤ σ → 1 < σ:= by
    intros
    linarith
  have T2:∀⦃σ:ℝ⦄,1 + A / Real.log |t| ^ (9:ℝ) ≤ σ → A / Real.log |t| ^ (9:ℝ) ≤ σ - 1:= by
    intro σ' hyp_σ'
    calc
      A / Real.log |t| ^ (9:ℝ) = (1 + A / Real.log |t| ^ (9:ℝ)) - 1:= by ring_nf
      _ ≤ σ' - 1:= by gcongr
  by_cases h:σ ∈ Ico (1 - A / Real.log |t| ^ (9:ℝ)) (1 + A / Real.log |t| ^ (9:ℝ))
  · calc
      ‖(deriv riemannZeta) (↑σ + ↑t * I) / riemannZeta (↑σ + ↑t * I)‖ ≤ C * Real.log |t| ^ 9:= ζbd_in σ t hyp_t h
      _ ≤ ((1 + C + C_triv) * A⁻¹) * Real.log |t| ^ (9:ℝ):= by
          gcongr
          · calc
              C ≤ 1 + C:= by simp only [le_add_iff_nonneg_left,zero_le_one]
              _ ≤ (1 + C + C_triv) * 1:= by simp only [mul_one,le_add_iff_nonneg_right];positivity
              _ ≤ (1 + C + C_triv) * A⁻¹:= by gcongr
  · simp only [mem_Ico,tsub_le_iff_right,not_and,not_lt,mem_Ici] at h hyp_σ
    replace h:= h hyp_σ
    calc
      ‖(deriv riemannZeta) (σ + t * I) / riemannZeta (σ + t * I)‖ = ‖-(deriv riemannZeta) (σ + t * I) / riemannZeta (σ + t * I)‖:= by simp only [Complex.norm_div,
        norm_neg]
      _ ≤ (σ - 1)⁻¹ + C_triv:= ζbd_out σ t (by exact T1 h)
      _ ≤ (A / Real.log |t| ^ (9:ℝ))⁻¹ + C_triv:= by
          gcongr
          · exact T2 h
      _ ≤ (A / Real.log |t| ^ (9:ℝ))⁻¹ + C_triv * A⁻¹:= by
          gcongr
          exact le_mul_of_one_le_right pf_C_triv ha
      _ ≤ (1 + C_triv) * A⁻¹ * Real.log |t| ^ (9:ℝ):= by
          simp only [inv_div]
          ring_nf
          gcongr
          · simp only [inv_pos,le_mul_iff_one_le_left,T0]
            linarith
      _ ≤ (1 + C + C_triv) * A⁻¹ * Real.log |t| ^ (9:ℝ):= by gcongr;simp only [le_add_iff_nonneg_right];positivity
end S13
section S14
open scoped Complex ComplexConjugate
theorem wz (f:ℂ → ℂ) (p:ℂ):
    deriv (fun z ↦ conj (f (conj z))) (conj p) = conj (deriv f p):= by
  trans deriv (conj ∘ f ∘ conj) (conj p)
  · rfl
  simp
theorem nk (s:ℂ):
    deriv riemannZeta (conj s) = conj (deriv riemannZeta s):= by
  simp [← wz]
theorem intervalIntegral_conj {f:ℝ → ℂ} {a b:ℝ}:
    ∫ (x:ℝ) in a..b,conj (f x) = conj (∫ (x:ℝ) in a..b,f x):= by
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,integral_conj,← RCLike.conj_smul,
    ← intervalIntegral.intervalIntegral_eq_integral_uIoc]
end S14
section S15
namespace Function
variable {α:Type*} [Zero α]
theorem y2:support (id:α → α) = {0}ᶜ:= by
  ext;simp
theorem support_id' {α:Type*} [Zero α]:support (fun x:α ↦ x) = {0}ᶜ:=
  y2
end Function
end S15
section S16
open MeasureTheory Set Real
open scoped ContDiff
lemma qm {a b c d:ℝ} (h1:a < b) (h3:c < d):
    ∃ Ψ:ℝ → ℝ,(ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d):= by
  have:= exists_contMDiff_zero_iff_one_iff_of_isClosed (n:= ⊤)
    (modelWithCornersSelf ℝ ℝ) (s:= Set.Iic a ∪ Set.Ici d) (t:= Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left,Set.disjoint_iff,Set.subset_def,
        Set.mem_inter_iff,Set.mem_Iic,Set.mem_Icc,Set.mem_empty_iff_false,
        and_imp,imp_false,not_le,Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ,hΨSmooth,hΨrange,hΨ0,hΨ1⟩:= this
  simp only [Set.mem_union,Set.mem_Iic,Set.mem_Ici,Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff,mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth,?_,?_,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K:= Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff,ne_eq,mem_Icc,← hΨ0,not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp,Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and,mem_Ioo,not_and_or,not_lt] using hx
  · ext x
    simp only [Function.mem_support,ne_eq,mem_Ioo,← hΨ0,not_or,not_le]
lemma xd:
    ∃ (ν:ℝ → ℝ),(ContDiff ℝ ∞ ν) ∧ (∀ x,0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0,ν x / x = 1:= by
  suffices h:∃ (ν:ℝ → ℝ),(ContDiff ℝ ∞ ν) ∧ (∀ x,0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0,ν x / x by
    obtain ⟨ν,hν,hνnonneg,hνsupp,hνpos⟩:= h
    let c:= (∫ x in Ici 0,ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c,fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos),?_,?_⟩
    · rw [Function.support_div,Function.support_const (ne_of_lt hνpos).symm,inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _,integral_div c,div_self <| ne_of_gt hνpos,c]
  have:= qm (a:= 1 / 2) (b:= 1) (c:= 3 / 2) (d:= 2)
    (by linarith) (by linarith)
  obtain ⟨ν,hνContDiff,_,hν0,hν1,hνSupport⟩:= this
  use ν,hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc,Pi.one_apply,Pi.le_def,mem_Ioo] at hν0 hν1
  simp only [hνSupport,subset_def,mem_Ioo,mem_Icc,and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith,by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div,measurableSet_Ici,Measure.restrict_apply',
        hνSupport,Function.support_id']
      have:(Ioo (1 / 2:ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2:= by
        ext x
        simp only [one_div,mem_inter_iff,mem_Ioo,mem_compl_iff,mem_singleton_iff,mem_Ici]
        bound
      simp only [this,volume_Ioo,ENNReal.ofReal_pos,sub_pos,gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def,Pi.zero_apply]
      intro y
      by_cases h:y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport,mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support,ne_eq,not_not] at h
        simp [h]
    · have:(fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2:= by
        rw [Function.support_div,hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc,ne_eq,and_imp,id_eq]
      intros;linarith
end S16
section S17
namespace Chebyshev
open Nat hiding log
open scoped Nat.Prime
open Real Finset
open ArithmeticFunction hiding log id
end Chebyshev
end S17
section S18
open Set Function Filter Complex Real
open ArithmeticFunction (vonMangoldt)
open scoped Chebyshev
namespace Chebyshev
theorem psi_eq_sum_range (x:ℝ):
    ψ x = ∑ n ∈ Finset.range (⌊x⌋₊ + 1),vonMangoldt n:= by
  rw [psi_eq_sum_Icc,Nat.range_succ_eq_Icc_zero]
end Chebyshev
theorem tm (s:ℂ) (hs:1 < s.re):
    - deriv riemannZeta s / riemannZeta s = ∑' n,vonMangoldt n / (n:ℂ) ^ s:= by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  dsimp [LSeries,LSeries.term]
  nth_rewrite 2 [Summable.tsum_eq_add_tsum_ite (b:= 0) ?_]
  · simp
  · have:= ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    dsimp [LSeriesSummable] at this
    convert! this;rename ℕ => n
    by_cases h:n = 0 <;> simp [LSeries.term,h]
noncomputable abbrev ag
    (SmoothingF:ℝ → ℝ) (ε:ℝ) (X:ℝ):ℂ → ℂ:=
  fun s ↦ (- deriv riemannZeta s) / riemannZeta s *
    mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) s * (X:ℂ) ^ s
noncomputable def fm (SmoothingF:ℝ → ℝ) (ε:ℝ) (X:ℝ):ℂ:=
  nu (ag SmoothingF ε X) ((1:ℝ) + (Real.log X)⁻¹)
open ComplexConjugate
lemma cU
    {SmoothingF:ℝ → ℝ} {ε X:ℝ} (Xpos:0 < X) (s:ℂ):
    ag SmoothingF ε X (conj s) =
      conj (ag SmoothingF ε X s):= by
  unfold ag
  simp only [map_mul,map_div₀,map_neg]
  congr
  · exact nk s
  · exact riemannZeta_conj s
  · unfold mellin
    rw[← integral_conj]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x xpos
    simp only [smul_eq_mul,map_mul,Complex.conj_ofReal]
    congr
    nth_rw 1 [← map_one conj]
    rw[← map_sub,Complex.cpow_conj,Complex.conj_ofReal]
    rw[Complex.arg_ofReal_of_nonneg xpos.le]
    exact Real.pi_ne_zero.symm
  · rw[Complex.cpow_conj,Complex.conj_ofReal]
    rw[Complex.arg_ofReal_of_nonneg Xpos.le]
    exact Real.pi_ne_zero.symm
open MeasureTheory
lemma cz {SmoothingF:ℝ → ℝ}
    (diffSmoothingF:ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos:∀ x > 0,0 ≤ SmoothingF x)
    (suppSmoothingF:support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one:∫ (x:ℝ) in Ioi 0,SmoothingF x / x = 1)
    {ε:ℝ} (εpos:0 < ε) (ε_lt_one:ε < 1) {σ:ℝ} (σ_gt:1 < σ) (σ_le:σ ≤ 2):
    MeasureTheory.Integrable
      (fun (y:ℝ) ↦ mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (σ + y * I)):= by
  obtain ⟨c,cpos,hc⟩:= fT diffSmoothingF suppSmoothingF
  apply Integrable.mono' (g:= (fun t ↦ c / ε * 1 / (1 + t ^ 2)))
  · apply Integrable.const_mul integrable_inv_one_add_sq
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro x
    have:= ci diffSmoothingF suppSmoothingF ⟨εpos,ε_lt_one⟩
      SmoothingFpos mass_one (s:= σ + x * I) (by simp only [add_re,ofReal_re,mul_re,I_re,
        mul_zero,ofReal_im,I_im,mul_one,sub_self,add_zero];linarith) |>.continuousAt
    fun_prop
  · filter_upwards [] with t
    calc
      _≤ c / ε * 1 / (σ^2 + t^2):= by
        convert hc (σ / 2) (by linarith) (σ + t * I) (by simp only [add_re,ofReal_re,mul_re,
          I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,add_zero,half_le_self_iff];linarith)
          (by simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,
            sub_self,add_zero];linarith) ε εpos ε_lt_one using 1
        simp only [mul_one,Complex.sq_norm,normSq_apply,add_re,ofReal_re,mul_re,I_re,
          mul_zero,ofReal_im,I_im,sub_self,add_zero,add_im,mul_im,zero_add,mul_inv_rev]
        ring_nf
      _ ≤ _:= by
        gcongr;nlinarith
lemma gU {SmoothingF:ℝ → ℝ}
    (diffSmoothingF:ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos:∀ x > 0,0 ≤ SmoothingF x)
    (suppSmoothingF:support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one:∫ (x:ℝ) in Ioi 0,SmoothingF x / x = 1) {X:ℝ}
    (X_pos:0 < X) {ε:ℝ} (εpos:0 < ε)
    (ε_lt_one:ε < 1) {σ:ℝ} (σ_gt:1 < σ) (σ_le:σ ≤ 2):
    ∫ (t:ℝ),
      ∑' (n:ℕ),(ArithmeticFunction.vonMangoldt n) / (n:ℂ) ^ (σ + t * I) *
        mellin (fun x ↦ ↑(aT SmoothingF ε x)) (σ + t * I) * (X:ℂ) ^ (σ + t * I) =
    ∑' (n:ℕ),
      ∫ (t:ℝ),(ArithmeticFunction.vonMangoldt n) / (n:ℂ) ^ (σ + ↑t * I) *
        mellin (fun x ↦ ↑(aT SmoothingF ε x)) (σ + ↑t * I) * (X:ℂ) ^ (σ + t * I):= by
  have cont_mellin_smooth:Continuous fun (a:ℝ) ↦
      mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (σ + ↑a * I):= by
    rw [← continuousOn_univ]
    refine ContinuousOn.comp' ?_ ?_ ?_ (t:= {z:ℂ | 0 < z.re})
    · refine continuousOn_of_forall_continuousAt ?_
      intro z hz
      exact (ci diffSmoothingF suppSmoothingF ⟨εpos,ε_lt_one⟩
        SmoothingFpos mass_one hz).continuousAt
    · fun_prop
    · simp only [mapsTo_univ_iff,mem_setOf_eq,add_re,ofReal_re,mul_re,I_re,mul_zero,
        ofReal_im,I_im,mul_one,sub_self,add_zero,forall_const];linarith
  have abs_two:∀ a:ℝ,∀ i:ℕ,‖(i:ℂ) ^ ((σ:ℂ) + ↑a * I)‖₊ = i ^ σ:= by
    intro a i
    simp_rw [← norm_toNNReal]
    rw [norm_natCast_cpow_of_re_ne_zero _ (by simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,
      ofReal_im,I_im,mul_one,sub_self,add_zero,ne_eq];linarith)]
    simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,
      add_zero,Real.toNNReal_of_nonneg <| rpow_nonneg (y:= σ) (x:= i) (by linarith)]
    norm_cast
  rw [MeasureTheory.integral_tsum]
  · have x_neq_zero:X ≠ 0:= by linarith
    intro i
    by_cases i_eq_zero:i = 0
    · simpa [i_eq_zero] using aestronglyMeasurable_const
    · apply Continuous.aestronglyMeasurable
      have hzcont:Continuous fun t:ℝ => (σ:ℂ) + t * I:= by continuity
      have hi0c:(i:ℂ) ≠ 0:= by exact_mod_cast i_eq_zero
      have hicpow:Continuous fun t:ℝ => (i:ℂ) ^ ((σ:ℂ) + t * I):=
        Continuous.const_cpow hzcont (Or.inl hi0c)
      have hicpow_ne:∀ t:ℝ,(i:ℂ) ^ ((σ:ℂ) + t * I) ≠ 0:= by
        intro t ht
        exact hi0c ((Complex.cpow_eq_zero_iff _ _).mp ht).1
      have hX0c:(X:ℂ) ≠ 0:= by exact_mod_cast x_neq_zero
      have hXcpow:Continuous fun t:ℝ => (X:ℂ) ^ ((σ:ℂ) + t * I):=
        Continuous.const_cpow hzcont (Or.inl hX0c)
      have hdiv:Continuous fun t:ℝ =>
          (ArithmeticFunction.vonMangoldt i:ℂ) / (i:ℂ) ^ ((σ:ℂ) + t * I):=
        continuous_const.div hicpow hicpow_ne
      exact (hdiv.mul cont_mellin_smooth).mul hXcpow
  · rw [← lt_top_iff_ne_top]
    simp_rw [enorm_mul,enorm_eq_nnnorm,nnnorm_div,← norm_toNNReal,
      Complex.norm_cpow_eq_rpow_re_of_pos X_pos,norm_toNNReal,abs_two]
    simp only [nnnorm_real,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,
      sub_self,add_zero]
    simp_rw [MeasureTheory.lintegral_mul_const' (r:= ↑(X ^ σ).toNNReal) (hr:= by simp),
      ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top ?_ ENNReal.coe_lt_top
    conv =>
      arg 1
      arg 1
      intro i
      rw [MeasureTheory.lintegral_const_mul' (hr:= by simp)]
    rw [ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top
    · rw [lt_top_iff_ne_top,ENNReal.tsum_coe_ne_top_iff_summable_coe]
      push_cast
      convert (ArithmeticFunction.LSeriesSummable_vonMangoldt (s:= σ)
        (by simp only [ofReal_re];linarith)).norm
      rw [LSeries.term_def]
      split_ifs with h <;> simp[h]
    · simp_rw [← enorm_eq_nnnorm]
      rw [← MeasureTheory.hasFiniteIntegral_iff_enorm]
      exact cz diffSmoothingF SmoothingFpos suppSmoothingF
            mass_one εpos ε_lt_one σ_gt σ_le |>.hasFiniteIntegral
theorem qH {SmoothingF:ℝ → ℝ}
    (diffSmoothingF:ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos:∀ x > 0,0 ≤ SmoothingF x)
    (suppSmoothingF:Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one:∫ x in Ioi (0:ℝ),SmoothingF x / x = 1)
    {X:ℝ} (X_gt:3 < X) {ε:ℝ} (εpos:0 < ε) (ε_lt_one:ε < 1):
    fm SmoothingF ε X =
      ∑' n,ArithmeticFunction.vonMangoldt n * aT SmoothingF ε (n / X):= by
  dsimp [fm,ag,nu,eP]
  set σ:ℝ:= 1 + (Real.log X)⁻¹
  have log_gt:1 < Real.log X:= bo X_gt.le
  have σ_gt:1 < σ:= by
    simp only [σ]
    have:0 < (Real.log X)⁻¹:= by
      simp only [inv_pos]
      linarith
    linarith
  have σ_le:σ ≤ 2:= by
    simp only [σ]
    have:(Real.log X)⁻¹ < 1:= inv_lt_one_of_one_lt₀ log_gt
    linarith
  calc
    _ = 1 / (2 * π * I) * (I * ∫ (t:ℝ),∑' n,vonMangoldt n / (n:ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(aT SmoothingF ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)):= ?_
    _ = 1 / (2 * π * I) * (I * ∑' n,∫ (t:ℝ),vonMangoldt n / (n:ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(aT SmoothingF ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)):= ?_
    _ = 1 / (2 * π * I) * (I * ∑' n,vonMangoldt n * ∫ (t:ℝ),
      mellin (fun x ↦ ↑(aT SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n:ℂ)) ^ (σ + ↑t * I)):= ?_
    _ = 1 / (2 * π) * (∑' n,vonMangoldt n * ∫ (t:ℝ),
      mellin (fun x ↦ ↑(aT SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n:ℂ)) ^ (σ + ↑t * I)):= ?_
    _ = ∑' n,vonMangoldt n * (1 / (2 * π) * ∫ (t:ℝ),
      mellin (fun x ↦ ↑(aT SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n:ℂ)) ^ (σ + ↑t * I)):= ?_
    _ = ∑' n,vonMangoldt n * (1 / (2 * π) * ∫ (t:ℝ),
      mellin (fun x ↦ ↑(aT SmoothingF ε x)) (σ + ↑t * I) *
        ((n:ℂ) / X) ^ (-(σ + ↑t * I))):= ?_
    _ = _:= ?_
  · congr;ext t
    rw [tm]
    · rw [← tsum_mul_right,← tsum_mul_right]
    · simp [σ_gt]
  · congr
    exact gU diffSmoothingF SmoothingFpos
      suppSmoothingF mass_one (by linarith) εpos ε_lt_one σ_gt σ_le
  · field_simp;congr;ext n;rw [← MeasureTheory.integral_const_mul];congr;ext t
    by_cases n_ne_zero:n = 0
    · simp [n_ne_zero]
    rw [mul_div_assoc,mul_assoc]
    congr
    rw [(div_eq_iff ?_).mpr]
    · have:= @mul_cpow_ofReal_nonneg (a:= X / (n:ℝ)) (b:= (n:ℝ)) (r:= σ + I * t) ?_ ?_
      · push_cast at this ⊢
        rw [← this,div_mul_cancel₀]
        · simp only [ne_eq,Nat.cast_eq_zero,n_ne_zero,not_false_eq_true]
      · apply div_nonneg (by linarith:0 ≤ X);simp
      · simp
    · simp only [ne_eq,cpow_eq_zero_iff,Nat.cast_eq_zero,n_ne_zero,false_and,
        not_false_eq_true]
  · conv => rw [← mul_assoc,div_mul];lhs;lhs;rhs;simp
  · simp_rw [← tsum_mul_left,← mul_assoc,mul_comm]
  · have ht (t:ℝ):-(σ + t * I) = (-1) * (σ + t * I):= by simp
    have hn (n:ℂ):(n / X) ^ (-1:ℂ) = X / n:= by simp [cpow_neg_one]
    have (n:ℕ):(log ((n:ℂ) / (X:ℂ)) * -1).im = 0:= by
      simp [Complex.log_im,arg_eq_zero_iff,div_nonneg (Nat.cast_nonneg _) (by linarith:0 ≤ X)]
    have h (n:ℕ) (t:ℝ):((n:ℂ) / X) ^ ((-1:ℂ) * (σ + t * I)) =
        ((n / X) ^ (-1:ℂ)) ^ (σ + ↑t * I):= by
      rw [cpow_mul] <;> {rw [this n];simp [Real.pi_pos,Real.pi_nonneg]}
    conv => rhs;lhs;intro n;rhs;rhs;rhs;intro t;rhs;rw [ht t,h n t];lhs;rw [hn]
  · push_cast
    congr
    ext n
    by_cases n_zero:n = 0
    · simp [n_zero]
    have n_pos:0 < n:= by
      simpa only [n_zero,gt_iff_lt,false_or] using (Nat.eq_zero_or_pos n)
    congr
    have:= mellinInv_mellin_eq σ (f:= fun x ↦ (aT SmoothingF ε x:ℂ)) (x:= n / X)
      ?_ ?_ ?_ ?_
    · beta_reduce at this
      dsimp [mellinInv,eP] at this
      convert! this using 4
      · norm_cast
      · rw [mul_comm]
        norm_cast
    · exact div_pos (by exact_mod_cast n_pos) (by linarith:0 < X)
    · apply sN diffSmoothingF suppSmoothingF ⟨εpos,ε_lt_one⟩
        SmoothingFpos mass_one
      simp only [ofReal_re]
      linarith
    · dsimp [VerticalIntegrable]
      apply cz diffSmoothingF SmoothingFpos
        suppSmoothingF mass_one εpos ε_lt_one σ_gt σ_le
    · refine ContinuousAt.comp (g:= ofReal) RCLike.continuous_ofReal.continuousAt ?_
      exact lh diffSmoothingF SmoothingFpos suppSmoothingF
        εpos (by positivity)
theorem qI {aT:(ℝ → ℝ) → ℝ → ℝ → ℝ} (SmoothingF:ℝ → ℝ)
    (c₁:ℝ) (c₁_pos:0 < c₁) (c₁_lt:c₁ < 1)
    (c₂:ℝ) (c₂_pos:0 < c₂) (c₂_lt:c₂ < 2)
    (hc₂:∀ (ε x:ℝ),ε ∈ Ioo 0 1 → 1 + c₂ * ε ≤ x → aT SmoothingF ε x = 0)
    (C:ℝ) (C_eq:C = 6 * (3 * c₁ + c₂))
    (ε:ℝ) (ε_pos:0 < ε) (ε_lt_one:ε < 1)
    (X:ℝ) (X_pos:0 < X) (X_gt_three:3 < X)
    (X_bound_1:1 ≤ X * ε * c₁) (X_bound_2:1 ≤ X * ε * c₂)
    (smooth1BddAbove:∀ (n:ℕ),0 < n → aT SmoothingF ε (↑n / X) ≤ 1)
    (smooth1BddBelow:∀ (n:ℕ),0 < n → aT SmoothingF ε (↑n / X) ≥ 0)
    (smoothIs1:∀ (n:ℕ),0 < n → ↑n ≤ X * (1 - c₁ * ε) →
      aT SmoothingF ε (↑n / X) = 1)
    (smoothIs0:∀ (n:ℕ),1 + c₂ * ε ≤ ↑n / X → aT SmoothingF ε (↑n / X) = 0):
  ‖(↑((∑' (n:ℕ),ArithmeticFunction.vonMangoldt n * aT SmoothingF ε (↑n / X))):ℂ) -
      ψ X‖ ≤
    C * ε * X * Real.log X:= by
  norm_cast
  let F:= aT SmoothingF ε
  let n₀:= ⌈X * (1 - c₁ * ε)⌉₊
  have n₀_pos:0 < n₀:= by
    simp only [Nat.ceil_pos,n₀]
    subst C_eq
    simp_all only [mem_Ioo,and_imp,ge_iff_le,implies_true,mul_pos_iff_of_pos_left,sub_pos]
    exact mul_lt_one_of_nonneg_of_lt_one_left c₁_pos.le c₁_lt ε_lt_one.le
  have n₀_inside_le_X:X * (1 - c₁ * ε) ≤ X:= by
    nth_rewrite 2 [← mul_one X]
    apply mul_le_mul_of_nonneg_left _ X_pos.le
    apply sub_le_self
    positivity
  have n₀_le:n₀ ≤ X * ((1 - c₁ * ε)) + 1:= by
    simp only [n₀]
    exact le_of_lt (Nat.ceil_lt_add_one (by bound))
  have n₀_gt:X * ((1 - c₁ * ε)) ≤ n₀:= by
    simp only [n₀]
    exact Nat.le_ceil (X * (1 - c₁ * ε))
  have sumvonMangoldt:Summable (fun (n:ℕ) ↦ vonMangoldt n * F (n / X)):= by
    exact (summable_of_ne_finset_zero fun a s=>mul_eq_zero_of_right _
    (hc₂ _ _ (⟨ε_pos,ε_lt_one⟩) ((le_div_iff₀ X_pos).2 (Nat.ceil_le.1 (not_lt.1
    (s ∘ Finset.mem_range.2))))))
  have sumΛn₀ (n₀:ℕ):Summable (fun n ↦ vonMangoldt (n + n₀) * F ((n + n₀) / X)):= by
    exact_mod_cast sumvonMangoldt.comp_injective fun Q => by omega
  rw[← Summable.sum_add_tsum_nat_add' (k:= n₀) (mod_cast sumΛn₀ n₀)]
  let n₁:= ⌊X * (1 + c₂ * ε)⌋₊
  have n₁_pos:0 < n₁:= by
    dsimp only [n₁]
    apply Nat.le_floor
    rw[Nat.succ_eq_add_one,zero_add]
    norm_cast
    apply one_le_mul_of_one_le_of_one_le (by linarith)
    apply le_add_of_nonneg_right
    positivity
  have n₁_ge:X * (1 + c₂ * ε) - 1 ≤ n₁:= by
    simp only [tsub_le_iff_right,n₁]
    exact le_of_lt (Nat.lt_floor_add_one (X * (1 + c₂ * ε)))
  have n₁_le:(n₁:ℝ) ≤ X * (1 + c₂ * ε):= by
    simp only [n₁]
    exact Nat.floor_le (by bound)
  have n₁_ge_n₀:n₀ ≤ n₁:= by
    exact_mod_cast le_imp_le_of_le_of_le n₀_le n₁_ge (by linarith)
  have n₁_sub_n₀:(n₁:ℝ) - n₀ ≤ X * ε * (c₂ + c₁):= by
    calc
      (n₁:ℝ) - n₀ ≤ X * (1 + c₂ * ε) - n₀:= by
                        exact sub_le_sub_right n₁_le ↑n₀
       _ ≤ X * (1 + c₂ * ε) - (X * (1 - c₁ * ε)):= by
          exact tsub_le_tsub_left n₀_gt (X * (1 + c₂ * ε))
       _ = X * ε * (c₂ + c₁):= by ring
  rw[show (∑' (n:ℕ),vonMangoldt (n + n₀:) * F ((n + n₀:) / X)) =
      (∑ n ∈ Finset.range (n₁ - n₀),vonMangoldt (n + n₀) * F ((n + n₀) / X)) +
      (∑' (n:ℕ),vonMangoldt (n + n₁:) * F ((n + n₁:) / X)) by
    rw[← Summable.sum_add_tsum_nat_add' (k:= n₁ - n₀)]
    · congr! 5
      · simp only [Nat.cast_add]
      · omega
      · congr! 1
        norm_cast
        omega
    · convert sumΛn₀ ((n₁ - n₀) + n₀) using 4
      · omega
      · congr! 1
        norm_cast
        omega]
  rw [show(∑' (n:ℕ),vonMangoldt (n + n₁) * F (↑(n + n₁) / X)) = vonMangoldt (n₁) * F (↑n₁ / X) by
    have:(∑' (n:ℕ),vonMangoldt (n + n₁) * F (↑(n + n₁) / X)) =
        vonMangoldt (n₁) * F (↑n₁ / X) + (∑' (n:ℕ),vonMangoldt (n + 1 + n₁) * F (↑(n + 1 + n₁) / X)):= by
      let fTemp:= fun n ↦ vonMangoldt (n + n₁) * F ((↑n + ↑n₁) / X)
      have hTemp (n:ℕ):fTemp n = vonMangoldt (n + n₁) * F (↑(n + n₁) / X):= by rw[Nat.cast_add]
      rw[← tsum_congr hTemp,← tsum_congr fun n ↦ (hTemp (n + 1))]
      have:vonMangoldt n₁ * F (↑n₁ / X) = fTemp 0:= by
        dsimp only [fTemp]
        rw[← Nat.cast_add,zero_add]
      rw[this]
      exact Summable.tsum_eq_zero_add (sumΛn₀ n₁)
    rw[this]
    apply add_eq_left.mpr
    convert tsum_zero with n
    convert mul_zero _
    apply smoothIs0
    rw[← mul_le_mul_iff_left₀ X_pos]
    rw [(by field_simp:↑(n + 1 + n₁) / X * X = ↑(n + 1 + n₁)),
      (by ring:(1 + c₂ * ε) * X = 1 + (X * (1 + c₂ * ε) - 1)),Nat.cast_add,Nat.cast_add]
    bound]
  have X_le_floor_add_one:X ≤ ↑⌊X + 1⌋₊:= by
    rw[Nat.floor_add_one (by linarith),Nat.cast_add,Nat.cast_one]
    apply le_trans <| Nat.le_ceil X
    exact_mod_cast Nat.ceil_le_floor_add_one X
  have floor_X_add_one_le_self:↑⌊X + 1⌋₊ ≤ X + 1:= Nat.floor_le (by positivity)
  rw [show ψ X =
      (∑ x ∈ Finset.range n₀,vonMangoldt x) +
      ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀),vonMangoldt (x + ↑n₀) by
    field_simp
    simp only [add_comm _ n₀]
    rw [← Finset.sum_range_add,Nat.add_sub_of_le,Chebyshev.psi_eq_sum_range,
      Nat.floor_add_one X_pos.le]
    dsimp only [n₀]
    exact Nat.ceil_le.mpr (by linarith)]
  rw [show ∑ n ∈ Finset.range n₀,vonMangoldt n * F (↑n / X) =
      ∑ n ∈ Finset.range n₀,vonMangoldt n by
    apply Finset.sum_congr rfl
    intro n hn
    obtain rfl|n_zero:= eq_or_ne n 0
    · simp only [ArithmeticFunction.map_zero,CharP.cast_eq_zero,zero_div,zero_mul]
    · convert mul_one _
      apply smoothIs1 n (Nat.zero_lt_of_ne_zero n_zero) ?_
      simp only [Finset.mem_range,n₀] at hn
      exact Nat.lt_ceil.mp hn |>.le]
  have vonBnd1:
    ∀ n ∈ Finset.range (n₁ - n₀),‖vonMangoldt (n + n₀)‖ ≤ Real.log (X * (1 + c₂ * ε)):= by
    intro n hn
    have n_add_n0_le_n1:(n:ℝ) + n₀ ≤ n₁:= by
      apply le_of_lt
      rw[Finset.mem_range] at hn
      rw[← add_lt_add_iff_right (-↑n₀),add_neg_cancel_right,add_comm,← sub_eq_neg_add]
      exact_mod_cast hn
    have inter1:‖ vonMangoldt (n + n₀)‖ ≤ Real.log (↑n + ↑n₀):= by
      rw[Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,← Nat.cast_add]
      apply ArithmeticFunction.vonMangoldt_le_log
    have inter2:Real.log (↑n + ↑n₀) ≤ Real.log (↑n₁):= by
      exact_mod_cast Real.log_le_log (by positivity) n_add_n0_le_n1
    have inter3:Real.log (↑n₁) ≤ Real.log (X * (1 + c₂ * ε)):= by
      exact Real.log_le_log (by bound) (by linarith)
    exact le_imp_le_of_le_of_le inter1 inter3 inter2
  have bnd1:
    ∑ n ∈ Finset.range (n₁ - n₀),‖vonMangoldt (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖
    ≤ (n₁ - n₀) * Real.log (X * (1 + c₂ * ε)):= by
    have:(n₁ - n₀) * Real.log (X * (1 + c₂ * ε)) =
        (∑ n ∈ Finset.range (n₁ - n₀),Real.log (X * (1 + c₂ * ε))):= by
      rw[← Nat.cast_sub]
      · nth_rewrite 1 [← Finset.card_range (n₁ - n₀)]
        rw[Finset.cast_card,Finset.sum_const,smul_one_mul]
        exact Eq.symm (Finset.sum_const (Real.log (X * (1 + c₂ * ε))))
      exact n₁_ge_n₀
    rw [this]
    apply Finset.sum_le_sum
    intro n hn
    rw [← mul_one (Real.log (X * (1 + c₂ * ε)))]
    apply mul_le_mul (vonBnd1 _ hn) _ (norm_nonneg _) (log_nonneg (by bound))
    rw[Real.norm_of_nonneg,← Nat.cast_add]
    · dsimp only [F]
      apply smooth1BddAbove
      bound
    rw[← Nat.cast_add]
    dsimp only [F]
    apply smooth1BddBelow
    bound
  have bnd2:
    ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀),‖vonMangoldt (x + n₀)‖ ≤ (⌊X + 1⌋₊ - n₀) * Real.log (X + 1):= by
    have:(⌊X + 1⌋₊ - n₀) * Real.log (X + 1) =
        (∑ n ∈ Finset.range (⌊X + 1⌋₊ - n₀),Real.log (X + 1)):= by
      rw[← Nat.cast_sub]
      · nth_rewrite 1 [← Finset.card_range (⌊X + 1⌋₊ - n₀)]
        rw[Finset.cast_card,Finset.sum_const,smul_one_mul]
        exact Eq.symm (Finset.sum_const (Real.log (X + 1)))
      simp only [Nat.ceil_le,n₀]
      exact Preorder.le_trans (X * (1 - c₁ * ε)) X (↑⌊X + 1⌋₊) n₀_inside_le_X
        X_le_floor_add_one
    rw[this]
    apply Finset.sum_le_sum
    intro n hn
    have n_add_n0_le_X_add_one:(n:ℝ) + n₀ ≤ X + 1:= by
      rw[Finset.mem_range] at hn
      rw [← add_le_add_iff_right (-↑n₀),add_assoc,← sub_eq_add_neg,sub_self,add_zero,
        ← sub_eq_add_neg]
      have temp:(n:ℝ) < ⌊X + 1⌋₊ - n₀:= by
        rw [← Nat.cast_sub,Nat.cast_lt]
        · exact hn
        simp only [Nat.ceil_le,n₀]
        exact le_trans n₀_inside_le_X X_le_floor_add_one
      have:↑⌊X + 1⌋₊ - ↑n₀ ≤ X + 1 - ↑n₀:= by
        apply sub_le_sub_right floor_X_add_one_le_self
      exact le_of_lt (lt_of_le_of_lt' this temp)
    have inter1:‖ vonMangoldt (n + n₀)‖ ≤ Real.log (↑n + ↑n₀):= by
      rw[Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,← Nat.cast_add]
      apply ArithmeticFunction.vonMangoldt_le_log
    apply le_trans inter1
    exact_mod_cast Real.log_le_log (by positivity) (n_add_n0_le_X_add_one)
  clear vonBnd1
  have inter1:Real.log (X * (1 + c₂ * ε)) ≤ Real.log (3 * X):= by
    apply Real.log_le_log (by positivity)
    have const_le_2:1 + c₂ * ε ≤ 3:= by
      have:(3:ℝ) = 1 + 2:= by ring
      rw[this]
      apply add_le_add_right
      rw[← mul_one 2]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    rw[mul_comm]
    exact mul_le_mul const_le_2 (by rfl) (by positivity) (by positivity)
  calc
    _ = ‖∑ n ∈ Finset.range (n₁ - n₀),vonMangoldt (n + n₀) * F ((↑n + ↑n₀) / X) -
          ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀),vonMangoldt (x + n₀) + vonMangoldt n₁ * F (↑n₁ / X)‖:= by
      congr 1
      ring
    _ ≤ (∑ n ∈ Finset.range (n₁ - n₀),‖vonMangoldt (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖) +
        ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀),‖vonMangoldt (x + n₀)‖ +
        ‖vonMangoldt n₁‖ * ‖F (↑n₁ / X)‖:= by
      apply norm_add_le_of_le
      · apply norm_sub_le_of_le
        · apply norm_sum_le_of_le
          intro b hb
          exact norm_mul_le_of_le (by rfl) (by rfl)
        apply norm_sum_le_of_le
        intro b hb
        rfl
      exact_mod_cast norm_mul_le_of_le (by rfl) (by rfl)
    _ ≤ 2 * (X * ε * (3 * c₁ + c₂)) * Real.log X + Real.log (3 * X):= by
      apply add_le_add
      · apply le_trans <| add_le_add bnd1 bnd2
        rw [(by ring:2 * (X * ε * (3 * c₁ + c₂)) = 2 * (X * ε * (c₁ + c₂)) + 4 * (X * ε * c₁)),add_mul]
        apply add_le_add
        · calc
            _ ≤ (X * ε * (c₂ + c₁)) * (Real.log (X) + Real.log (3)):= by
              apply mul_le_mul n₁_sub_n₀ _ (log_nonneg (by linarith)) (by positivity)
              rw[← Real.log_mul (by positivity) (by positivity)]
              nth_rewrite 3 [mul_comm]
              exact inter1
            _ ≤ 2 * ((X * ε * (c₂ + c₁)) * Real.log X):= by
              rw[two_mul,mul_add]
              bound
            _ = _:= by ring
        calc
          _ ≤ 2 * (X * ε * c₁) * (Real.log (X) + Real.log (3)):= by
            apply mul_le_mul _ _ (log_nonneg (by linarith)) (by positivity)
            · rw [(by ring:2 * (X * ε * c₁) = (X * (1 + ε * c₁)) - (X * (1 - ε * c₁)))]
              apply sub_le_sub
              · apply le_trans floor_X_add_one_le_self
                ring_nf
                rw[add_comm,add_le_add_iff_left]
                exact X_bound_1
              nth_rewrite 2 [mul_comm]
              exact n₀_gt
            rw[← Real.log_mul (by positivity) (by norm_num),mul_comm]
            exact Real.log_le_log (by positivity) (by linarith)
          _ = 2 * (X * ε * c₁ * Real.log X) + 2 * (X * ε * c₁ * Real.log 3):= by ring
          _ ≤ 2 * (X * ε * c₁ * Real.log X) + 2 * (X * ε * c₁ * Real.log X):= by gcongr
          _ = _:= by ring
      · apply le_trans _ inter1
        rw[← mul_one (Real.log (X * (1 + c₂ * ε)))]
        apply mul_le_mul _ _ (norm_nonneg _) (log_nonneg (by bound))
        · rw[Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact le_trans ArithmeticFunction.vonMangoldt_le_log <|
            Real.log_le_log (mod_cast n₁_pos) n₁_le
        rw[Real.norm_of_nonneg <| smooth1BddBelow _ n₁_pos]
        apply smooth1BddAbove _ n₁_pos
    _ ≤ 2 * (X * ε * (3 * c₁ + c₂)) * (Real.log X + (Real.log X + Real.log 3)):= by
      rw [← Real.log_mul (by positivity) (by positivity),mul_comm X 3]
      nth_rewrite 2 [mul_add]
      apply add_le_add_right
      nth_rewrite 1 [← one_mul (Real.log (3 * X))]
      apply mul_le_mul_of_nonneg_right _ (log_nonneg (by linarith))
      linarith
    _ = 4 * (X * ε * (3 * c₁ + c₂)) * Real.log X +
          2 * (X * ε * (3 * c₁ + c₂)) * Real.log 3:= by ring
    _ ≤ 4 * (X * ε * (3 * c₁ + c₂)) * Real.log X +
          2 * (X * ε * (3 * c₁ + c₂)) * Real.log X:= by gcongr
    _ = _:= by
      rw [C_eq]
      ring
theorem tk {SmoothingF:ℝ → ℝ}
    (diffSmoothingF:ContDiff ℝ 1 SmoothingF)
    (suppSmoothingF:Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg:∀ x > 0,0 ≤ SmoothingF x)
    (mass_one:∫ x in Ioi 0,SmoothingF x / x = 1):
    ∃ C > 0,∀ (X:ℝ) (_:3 < X) (ε:ℝ) (_:0 < ε) (_:ε < 1) (_:2 < X * ε),
    ‖fm SmoothingF ε X - ψ X‖ ≤ C * ε * X * Real.log X:= by
  obtain ⟨c₁,c₁_pos,c₁_eq,hc₁⟩:= sM suppSmoothingF mass_one
  obtain ⟨c₂,c₂_pos,c₂_eq,hc₂⟩:= hG suppSmoothingF
  have c₁_lt:c₁ < 1:= by
    rw[c₁_eq]
    exact lt_trans (Real.log_two_lt_d9) (by norm_num)
  have c₂_lt:c₂ < 2:= by
    rw[c₂_eq]
    nth_rewrite 3 [← mul_one 2]
    apply mul_lt_mul'
    · rfl
    · exact lt_trans (Real.log_two_lt_d9) (by norm_num)
    · exact Real.log_nonneg (by norm_num)
    · positivity
  let C:ℝ:= 6 * (3 * c₁ + c₂)
  have C_eq:C = 6 * (3 * c₁ + c₂):= rfl
  clear_value C
  have Cpos:0 < C:= by
    rw [C_eq]
    positivity
  refine ⟨C,Cpos,fun X X_ge_C ε εpos ε_lt_one ↦ ?_⟩
  have X_gt_zero:(0:ℝ) < X:= by linarith
  have n_on_X_pos {n:ℕ} (npos:0 < n):
      0 < n / X:= by
    have:(0:ℝ) < n:= by exact_mod_cast npos
    positivity
  have smooth1BddAbove (n:ℕ) (npos:0 < n):
      aT SmoothingF ε (n / X) ≤ 1:=
    tu SmoothingFnonneg mass_one εpos (n_on_X_pos npos)
  have smooth1BddBelow (n:ℕ) (npos:0 < n):
      aT SmoothingF ε (n / X) ≥ 0:=
    sy SmoothingFnonneg (n_on_X_pos npos) εpos
  have smoothIs1 (n:ℕ) (npos:0 < n) (n_le:n ≤ X * (1 - c₁ * ε)):
      aT SmoothingF ε (↑n / X) = 1:= by
    apply hc₁ (ε:= ε) (n / X) εpos (n_on_X_pos npos)
    exact (div_le_iff₀' X_gt_zero).mpr n_le
  have smoothIs0 (n:ℕ) (n_le:(1 + c₂ * ε) ≤ n / X):=
    hc₂ (ε:= ε) (n / X) ⟨εpos,ε_lt_one⟩ n_le
  have ε_pos:ε > 0:= by linarith
  have X_pos:X > 0:= by linarith
  have X_gt_three:3 < X:= by linarith
  intro X_bound
  have X_bound_1:1 ≤ X * ε * c₁:= by
    rw[c₁_eq,← div_le_iff₀]
    · have:1 / Real.log 2 < 2:= by
        nth_rewrite 2 [← one_div_one_div 2]
        rw[one_div_lt_one_div]
        · exact lt_of_le_of_lt (by norm_num) (Real.log_two_gt_d9)
        · exact Real.log_pos (by norm_num)
        norm_num
      exact le_of_lt (gt_trans X_bound this)
    exact Real.log_pos (by norm_num)
  have X_bound_2:1 ≤ X * ε * c₂:= by
    rw[c₂_eq,← div_le_iff₀]
    · have:1 / (2 * Real.log 2) < 2:= by
        nth_rewrite 3 [← one_div_one_div 2]
        · rw[one_div_lt_one_div,← one_mul (1 / 2)]
          · apply mul_lt_mul
            · norm_num
            · apply le_of_lt
              exact lt_trans (by norm_num) (Real.log_two_gt_d9)
            repeat norm_num
          · norm_num
            exact Real.log_pos (by norm_num)
          · norm_num
      exact le_of_lt (gt_trans X_bound this)
    norm_num
    exact Real.log_pos (by norm_num)
  rw [qH diffSmoothingF SmoothingFnonneg suppSmoothingF
    mass_one (by linarith) εpos ε_lt_one]
  convert qI SmoothingF c₁ c₁_pos c₁_lt c₂ c₂_pos c₂_lt hc₂ C C_eq ε
    ε_pos ε_lt_one X X_pos X_gt_three X_bound_1 X_bound_2 smooth1BddAbove smooth1BddBelow
    smoothIs1 smoothIs0
def eV (n₁ n₂:ℝ) (A C:ℝ):Prop:= ∀ (σ:ℝ) (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Ici (1 - A / Real.log |t| ^ n₁)),‖(deriv riemannZeta) (σ + t * I) / riemannZeta (σ + t * I)‖ ≤
    C * Real.log |t| ^ n₂
noncomputable def I₁ (SmoothingF:ℝ → ℝ) (ε X T:ℝ):ℂ:=
  (1 / (2 * π * I)) * (I * (∫ t:ℝ in Iic (-T),
      ag SmoothingF ε X ((1 + (Real.log X)⁻¹) + t * I)))
noncomputable def I₂ (SmoothingF:ℝ → ℝ) (ε T X σ₁:ℝ):ℂ:=
  (1 / (2 * π * I)) * ((∫ σ in σ₁..(1 + (Real.log X)⁻¹),
    ag SmoothingF ε X (σ - T * I)))
noncomputable def I₃₇ (SmoothingF:ℝ → ℝ) (ε T X σ₁:ℝ):ℂ:=
  (1 / (2 * π * I)) * (I * (∫ t in (-T)..T,
    ag SmoothingF ε X (σ₁ + t * I)))
noncomputable def I₈ (SmoothingF:ℝ → ℝ) (ε T X σ₁:ℝ):ℂ:=
  (1 / (2 * π * I)) * ((∫ σ in σ₁..(1 + (Real.log X)⁻¹),
    ag SmoothingF ε X (σ + T * I)))
noncomputable def I₉ (SmoothingF:ℝ → ℝ) (ε X T:ℝ):ℂ:=
  (1 / (2 * π * I)) * (I * (∫ t:ℝ in Ici T,
      ag SmoothingF ε X ((1 + (Real.log X)⁻¹) + t * I)))
noncomputable def I₃ (SmoothingF:ℝ → ℝ) (ε T X σ₁:ℝ):ℂ:=
  (1 / (2 * π * I)) * (I * (∫ t in (-T)..(-3),
    ag SmoothingF ε X (σ₁ + t * I)))
noncomputable def I₇ (SmoothingF:ℝ → ℝ) (ε T X σ₁:ℝ):ℂ:=
  (1 / (2 * π * I)) * (I * (∫ t in (3:ℝ)..T,
    ag SmoothingF ε X (σ₁ + t * I)))
noncomputable def I₄ (SmoothingF:ℝ → ℝ) (ε X σ₁ σ₂:ℝ):ℂ:=
  (1 / (2 * π * I)) * ((∫ σ in σ₂..σ₁,
    ag SmoothingF ε X (σ - 3 * I)))
noncomputable def I₆ (SmoothingF:ℝ → ℝ) (ε X σ₁ σ₂:ℝ):ℂ:=
  (1 / (2 * π * I)) * ((∫ σ in σ₂..σ₁,
    ag SmoothingF ε X (σ + 3 * I)))
noncomputable def I₅ (SmoothingF:ℝ → ℝ) (ε X σ₂:ℝ):ℂ:=
  (1 / (2 * π * I)) *
    (I * (∫ t in (-3)..3,ag SmoothingF ε X (σ₂ + t * I)))
theorem g7 {f:ℂ → ℂ} (s:ℂ) (hf:DifferentiableAt ℂ f s):
    ContinuousAt (fun (x:ℝ) ↦ f (s.re + x * I)) s.im:= by
  apply ContinuousAt.comp _ (by fun_prop)
  convert hf.continuousAt
  simp
def fb (σ₂:ℝ):Prop:=
    ax (fun (s:ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
    (((uIcc σ₂ 2) ×ℂ (uIcc (-3) 3)) \ {1})
theorem gi {σ₀:ℝ} (σ₀_gt:1 < σ₀):
  ∀(t:ℝ),‖(-(deriv riemannZeta) (σ₀ + t * I) / riemannZeta (σ₀ + t * I))‖ ≤ ‖((deriv riemannZeta) σ₀ / riemannZeta σ₀)‖:=
  fun _ ↦ bY _ _ _ σ₀_gt <| le_refl _
theorem j9 {σ₀:ℝ} (σ₀_gt:1 < σ₀):
    ∃ c > 0,∀(t:ℝ),‖(deriv riemannZeta) (σ₀ + t * I) / riemannZeta (σ₀ + t * I)‖ ≤ c:= by
  refine ⟨1 + ‖((deriv riemannZeta) σ₀ / riemannZeta σ₀)‖,(by positivity),fun t ↦ ?_⟩
  have:= gi σ₀_gt t
  rw [neg_div,norm_neg] at this
  exact le_trans this (lt_one_add _).le
theorem eZ {SmoothingF:ℝ → ℝ} {ε:ℝ} (ε_pos:0 < ε)
    (ε_lt_one:ε < 1)
    {X:ℝ} (X_gt:3 < X)
    {σ₀:ℝ} (σ₀_gt:1 < σ₀) (σ₀_le_2:σ₀ ≤ 2)
    (suppSmoothingF:support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg:∀ x > 0,0 ≤ SmoothingF x)
    (mass_one:∫ (x:ℝ) in Ioi 0,SmoothingF x / x = 1)
    (ContDiffSmoothingF:ContDiff ℝ 1 SmoothingF)
    :
    Integrable (fun (t:ℝ) ↦
      ag SmoothingF ε X (σ₀ + (t:ℂ) * I)) volume:= by
  obtain ⟨C,C_pos,hC⟩:= j9 σ₀_gt
  let c:ℝ:= C * X ^ σ₀
  have:∀ t,‖(fun (t:ℝ) ↦ (- deriv riemannZeta (σ₀ + (t:ℂ) * I)) /
    riemannZeta (σ₀ + (t:ℂ) * I) *
    (X:ℂ) ^ (σ₀ + (t:ℂ) * I)) t‖ ≤ c:= by
    intro t
    simp only [Complex.norm_mul,c]
    gcongr
    · convert! hC t using 1
      simp
    · rw [Complex.norm_cpow_eq_rpow_re_of_nonneg]
      · simp
      · linarith
      · simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,
          add_zero,ne_eq]
        linarith
  convert (cz ContDiffSmoothingF SmoothingFnonneg
    suppSmoothingF mass_one ε_pos ε_lt_one σ₀_gt σ₀_le_2).bdd_mul
      (c:= c) ?_ (ae_of_all _ this) using 2
  · unfold ag
    ring
  · apply Continuous.aestronglyMeasurable
    rw [← continuousOn_univ]
    intro t _
    let s:= σ₀ + (t:ℂ) * I
    have s_ne_one:s ≠ 1:= by
      intro h
      have:σ₀ = 1:= by
        have:= congr_arg Complex.re h
        simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,
          sub_self,add_zero,one_re,s] at this
        exact this
      linarith [σ₀_gt]
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · have diffriemannZeta:= differentiableAt_riemannZeta s_ne_one
      apply ContinuousAt.div
      · apply ContinuousAt.neg
        have:DifferentiableAt ℂ (fun s ↦ deriv riemannZeta s) s:=
          dJ s_ne_one
        convert g7 (s:= σ₀ + (t:ℂ) * I) this <;> simp
      · convert g7 (s:= σ₀ + (t:ℂ) * I) diffriemannZeta <;> simp
      · apply riemannZeta_ne_zero_of_one_lt_re
        simp [σ₀_gt]
    · apply ContinuousAt.comp _ (by fun_prop)
      apply continuousAt_const_cpow
      norm_cast
      linarith
theorem tj {SmoothingF:ℝ → ℝ} {ε:ℝ} (ε_pos:0 < ε)
    (ε_lt_one:ε < 1)
    (X:ℝ) (X_gt:3 < X)
    {T:ℝ} (T_pos:0 < T) {σ₁:ℝ}
    (σ₁_pos:0 < σ₁) (σ₁_lt_one:σ₁ < 1)
    (holoOn:ax ((deriv riemannZeta) / riemannZeta) ((Icc σ₁ 2) ×ℂ (Icc (-T) T) \ {1}))
    (suppSmoothingF:Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg:∀ x > 0,0 ≤ SmoothingF x)
    (mass_one:∫ x in Ioi 0,SmoothingF x / x = 1)
    (ContDiffSmoothingF:ContDiff ℝ 1 SmoothingF):
    fm SmoothingF ε X =
      I₁ SmoothingF ε X T -
      I₂ SmoothingF ε T X σ₁ +
      I₃₇ SmoothingF ε T X σ₁ +
      I₈ SmoothingF ε T X σ₁ +
      I₉ SmoothingF ε X T
      + mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) 1 * X:= by
  unfold fm
  unfold nu
  have X_eq_gt_one:1 < 1 + (Real.log X)⁻¹:= by
    nth_rewrite 1 [← add_zero 1]
    bound
  have X_eq_lt_two:(1 + (Real.log X)⁻¹) < 2:= by
    rw[← one_add_one_eq_two]
    gcongr
    exact inv_lt_one_of_one_lt₀ <| bo X_gt.le
  have X_eq_le_two:1 + (Real.log X)⁻¹ ≤ 2:= X_eq_lt_two.le
  rw [fc (a:= -T) (b:= T)]
  swap
  · exact eZ ε_pos ε_lt_one X_gt X_eq_gt_one
      X_eq_le_two suppSmoothingF SmoothingFnonneg mass_one ContDiffSmoothingF
  · have temp:↑(1 + (Real.log X)⁻¹) = (1:ℂ) + ↑(Real.log X)⁻¹:= by simp
    unfold I₁
    simp only [smul_eq_mul,mul_add,temp,sub_eq_add_neg,add_assoc,add_left_cancel_iff]
    unfold I₉
    nth_rewrite 6 [add_comm]
    simp only [← add_assoc]
    rw [add_right_cancel_iff,
        ← add_right_inj (1 / (2 * ↑π * I) *
          -aW (ag SmoothingF ε X) (1 + (Real.log X)⁻¹) (-T) T),
        ← mul_add,← sub_eq_neg_add,sub_self,mul_zero]
    unfold aW I₂ I₃₇ I₈
    simp only [smul_eq_mul,temp,← add_assoc,← mul_neg,← mul_add]
    let fTempRR:ℝ → ℝ → ℂ:= fun x ↦ fun y ↦
      ag SmoothingF ε X ((x:ℝ) + (y:ℝ) * I)
    let fTempC:ℂ → ℂ:= fun z ↦ fTempRR z.re z.im
    have:∫ (y:ℝ) in -T..T,
        ag SmoothingF ε X (1 + ↑(Real.log X)⁻¹ + ↑y * I) =
        ∫ (y:ℝ) in -T..T,fTempRR (1 + (Real.log X)⁻¹) y:= by
        unfold fTempRR
        simp only [temp]
    rw[this]
    have:∫ (σ₀:ℝ) in σ₁..1 + (Real.log X)⁻¹,
        ag SmoothingF ε X (↑σ₀ - ↑T * I) =
        ∫ (x:ℝ) in σ₁..1 + (Real.log X)⁻¹,fTempRR x (-T):= by
        unfold fTempRR
        simp only [ofReal_neg,neg_mul,sub_eq_add_neg]
    rw[this]
    have:∫ (t:ℝ) in -T..T,
        ag SmoothingF ε X (↑σ₁ + ↑t * I) =
        ∫ (y:ℝ) in -T..T,fTempRR σ₁ y:= rfl
    rw[this]
    have:∫ (σ₀:ℝ) in σ₁..1 + (Real.log X)⁻¹,
        ag SmoothingF ε X (↑σ₀ + ↑T * I) =
        ∫ (x:ℝ) in σ₁..1 + (Real.log X)⁻¹,fTempRR x T:= rfl
    rw[this]
    have:(((I * -∫ (y:ℝ) in -T..T,fTempRR (1 + (Real.log X)⁻¹) y) +
        -∫ (x:ℝ) in σ₁..1 + (Real.log X)⁻¹,fTempRR x (-T)) +
        I * ∫ (y:ℝ) in -T..T,fTempRR σ₁ y) +
        ∫ (x:ℝ) in σ₁..1 + (Real.log X)⁻¹,fTempRR x T =
        -(2 * ↑π * I) * al fTempC (σ₁ - T * I) (1 + ↑(Real.log X)⁻¹ + T * I):= by
        unfold al aj ck aW fTempC
        simp only [mul_neg,one_div,mul_inv_rev,inv_I,neg_mul,sub_im,ofReal_im,mul_im,
          ofReal_re,I_im,mul_one,I_re,mul_zero,add_zero,zero_sub,ofReal_neg,add_re,
          neg_re,mul_re,sub_self,neg_zero,add_im,neg_im,zero_add,sub_re,sub_zero,
          ofReal_inv,one_re,inv_re,normSq_ofReal,div_self_mul_self',one_im,inv_im,
          zero_div,ofReal_add,ofReal_one,smul_eq_mul,neg_neg]
        ring_nf
        simp only [I_sq,neg_mul,one_mul,ne_eq,ofReal_eq_zero,pi_ne_zero,not_false_eq_true,
          mul_inv_cancel_right₀,sub_neg_eq_add,I_pow_three]
        ring_nf
    rw[this]
    field_simp
    rw[mul_comm,eq_comm,neg_add_eq_zero]
    have pInRectangleInterior:
        (Rectangle (σ₁ - ↑T * I) (1 + (Real.log X)⁻¹ + T * I) ∈ nhds 1):= by
      refine d9.mpr ?_
      refine mem_reProdIm.mpr ?_
      simp only [sub_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,
        sub_zero,ofReal_inv,add_re,one_re,inv_re,normSq_ofReal,div_self_mul_self',add_zero,
        sub_im,mul_im,zero_sub,add_im,one_im,inv_im,neg_zero,zero_div,zero_add]
      constructor
      · unfold uIoo
        rw [min_eq_left (by linarith),max_eq_right (by linarith)]
        exact mem_Ioo.mpr ⟨σ₁_lt_one,(by linarith)⟩
      · unfold uIoo
        rw [min_eq_left (by linarith),max_eq_right (by linarith)]
        exact mem_Ioo.mpr ⟨(by linarith),(by linarith)⟩
    apply jh
    · simp;linarith
    · simp;linarith
    · simp only [one_div]
      exact pInRectangleInterior
    · apply DifferentiableOn.mul
      · apply DifferentiableOn.mul
        · simp only [re_add_im]
          have:(fun z ↦ -(deriv riemannZeta) z / riemannZeta z) = -((deriv riemannZeta) / riemannZeta):= by ext;simp;ring
          rw [this]
          apply DifferentiableOn.neg
          apply holoOn.mono
          apply Set.sdiff_subset_sdiff_left
          apply reProdIm_subset_iff'.mpr
          left
          simp only [sub_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,
            sub_zero,one_div,ofReal_inv,add_re,one_re,inv_re,normSq_ofReal,
            div_self_mul_self',add_zero,sub_im,mul_im,zero_sub,add_im,one_im,inv_im,
            neg_zero,zero_div,zero_add]
          constructor <;> apply uIcc_subset_Icc <;> constructor <;> linarith
        · intro s hs
          apply DifferentiableAt.differentiableWithinAt
          simp only [re_add_im]
          apply ci ContDiffSmoothingF suppSmoothingF ⟨ε_pos,ε_lt_one⟩
            SmoothingFnonneg mass_one
          have:= mem_reProdIm.mp hs.1 |>.1
          simp only [sub_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,
            sub_zero,one_div,ofReal_inv,add_re,one_re,inv_re,normSq_ofReal,
            div_self_mul_self',add_zero] at this
          rw [uIcc_of_le (by linarith)] at this
          linarith [this.1]
      · intro s hs
        apply DifferentiableAt.differentiableWithinAt
        simp only [re_add_im]
        apply DifferentiableAt.const_cpow (by fun_prop)
        left
        norm_cast
        linarith
    · let U:Set ℂ:= Rectangle (σ₁ - ↑T * I) (1 + (Real.log X)⁻¹ + T * I)
      let f:ℂ → ℂ:= fun z ↦ -(deriv riemannZeta) z / riemannZeta z
      let g:ℂ → ℂ:= fun z ↦ mellin (fun x ↦ ↑(aT SmoothingF ε x)) z * ↑X ^ z
      unfold fTempC fTempRR ag
      simp only [re_add_im]
      have g_holc:ax g U:= by
        intro u uInU
        apply DifferentiableAt.differentiableWithinAt
        simp only [g]
        apply DifferentiableAt.mul
        · apply ci ContDiffSmoothingF suppSmoothingF ⟨ε_pos,ε_lt_one⟩
            SmoothingFnonneg mass_one
          simp only [ofReal_inv,U] at uInU
          unfold Rectangle at uInU
          rw[Complex.mem_reProdIm] at uInU
          have:= uInU.1
          simp only [sub_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,
            sub_zero,add_re,one_re,inv_re,normSq_ofReal,div_self_mul_self',add_zero] at this
          rw [uIcc_of_le (by linarith)] at this
          linarith [this.1]
        · unfold HPow.hPow instHPow
          apply DifferentiableAt.const_cpow differentiableAt_fun_id
          left
          norm_cast
          linarith
      have f_near_p:(f - fun (z:ℂ) => 1 * (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1:ℂ → ℂ):= by
        simp only [one_mul,f]
        exact n3
      convert yJ g_holc pInRectangleInterior f_near_p using 1
      ext
      simp [f,g]
      ring
lemma lg (r:ℝ) (a b:ℝ) (h1:r ∈ Set.Icc (min a b) (max a b)) (h2:a < b):
    a ≤ r ∧ r ≤ b:= by
  have min_eq:min a b = a:= min_eq_left (le_of_lt h2)
  have max_eq:max a b = b:= max_eq_right (le_of_lt h2)
  rw [min_eq,max_eq] at h1
  rw [← @mem_Icc]
  exact h1
lemma li {s a b e σ:ℝ} {f:ℂ → ℂ}
    (hf:IntegrableOn (fun t:ℝ ↦ f (σ + t * I)) (Icc s e))
    (hab:s < a ∧ a < b ∧ b < e):
    aW f σ s e =
    aW f σ s a +
    aW f σ a b +
    aW f σ b e:= by
  dsimp [aW]
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at hf
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:= a),
    ← intervalIntegral.integral_add_adjacent_intervals (a:= a) (b:= b)]
  · ring
  all_goals
    apply IntervalIntegrable.mono_set hf
    apply uIcc_subset_uIcc <;> apply mem_uIcc_of_le <;> linarith
lemma kQ {s a b e σ:ℝ} {f:ℂ → ℂ}
    (hf:IntegrableOn (fun t:ℝ ↦ f (σ + t * I)) (Icc s e))
    (hab:s < a ∧ a < b ∧ b < e):
    (1:ℂ) / (2 * π * I) * (aW f σ s e) =
    (1:ℂ) / (2 * π * I) * (aW f σ s a) +
    (1:ℂ) / (2 * π * I) * (aW f σ a b) +
    (1:ℂ) / (2 * π * I) * (aW f σ b e):= by
  have:(1:ℂ) / (2 * π * I) * (aW f σ s a) +
      (1:ℂ) / (2 * π * I) * (aW f σ a b) +
      (1:ℂ) / (2 * π * I) * (aW f σ b e) =
        (1:ℂ) / (2 * π * I) * ((aW f σ s a) +
    (aW f σ a b) +
    (aW f σ b e)):= by ring
  rw [this]
  clear this
  rw [← li hf hab]
theorem qa {T σ₁:ℝ} (σ₁lt:σ₁ < 1)
  (holoOn:ax ((deriv riemannZeta) / riemannZeta) (Icc σ₁ 2 ×ℂ Icc (-T) T \ {1})):
  ContinuousOn (fun (t:ℝ) ↦ -(deriv riemannZeta) (σ₁ + t * I) / riemannZeta (σ₁ + t * I)) (Icc (-T) T):= by
  rw [show (fun (t:ℝ) ↦ -(deriv riemannZeta) (↑σ₁ + ↑t * I) / riemannZeta (↑σ₁ + ↑t * I)) =
      -((deriv riemannZeta) / riemannZeta) ∘ (fun (t:ℝ) ↦ ↑σ₁ + ↑t * I) by ext;simp;ring_nf]
  apply ContinuousOn.neg
  apply holoOn.continuousOn.comp (by fun_prop)
  intro t ht
  simp only [Set.mem_sdiff,mem_singleton_iff]
  constructor
  · apply mem_reProdIm.mpr
    simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,
      add_zero,add_im,mul_im,zero_add,left_mem_Icc,ht,and_true]
    linarith
  · intro h
    replace h:= congr_arg re h
    simp at h
    linarith
theorem ti {SmoothingF:ℝ → ℝ} {ε:ℝ} (ε_pos:0 < ε) (ε_lt_one:ε < 1)
    (X:ℝ) (_:3 < X)
    {T:ℝ} (T_pos:3 < T) {σ₁ σ₂:ℝ}
    (σ₂_pos:0 < σ₂) (σ₁_lt_one:σ₁ < 1)
    (σ₂_lt_σ₁:σ₂ < σ₁)
    (holoOn:ax ((deriv riemannZeta) / riemannZeta) ((Icc σ₁ 2) ×ℂ (Icc (-T) T) \ {1}))
    (holoOn2:ax (ag SmoothingF ε X)
      (Icc σ₂ 2 ×ℂ Icc (-3) 3 \ {1}))
    (suppSmoothingF:Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg:∀ x > 0,0 ≤ SmoothingF x)
    (mass_one:∫ x in Ioi 0,SmoothingF x / x = 1)
    (diff_SmoothingF:ContDiff ℝ 1 SmoothingF):
    I₃₇ SmoothingF ε T X σ₁ =
      I₃ SmoothingF ε T X σ₁ -
      I₄ SmoothingF ε X σ₁ σ₂ +
      I₅ SmoothingF ε X σ₂ +
      I₆ SmoothingF ε X σ₁ σ₂ +
      I₇ SmoothingF ε T X σ₁:= by
  let z:ℂ:= σ₂ - 3 * I
  let w:ℂ:= σ₁ + 3 * I
  have σ₁_pos:0 < σ₁:= by linarith
  have sub:z.Rectangle w ⊆ Icc σ₂ 2 ×ℂ Icc (-3) 3 \ {1}:= by
    intro x hx
    constructor
    ·
      simp only [Rectangle,uIcc] at hx
      rw [Complex.mem_reProdIm] at hx ⊢
      obtain ⟨hx_re,hx_im⟩:= hx
      have hzw_re:z.re < w.re:= by
        simpa [z,w] using σ₂_lt_σ₁
      have x_re_bounds:z.re ≤ x.re ∧ x.re ≤ w.re:= by
        exact lg x.re z.re w.re hx_re hzw_re
      have x_re_in_Icc:x.re ∈ Icc σ₂ 2:= by
        have ⟨h_left,h_right⟩:= x_re_bounds
        have h_left':σ₂ ≤ x.re:= by
          simpa [z] using h_left
        have h_right':x.re ≤ 2:= by
          apply le_trans h_right
          have:w.re ≤ 2:= by
            simp [w]
            linarith
          exact this
        exact ⟨h_left',h_right'⟩
      have hzw_im:z.im < w.im:= by
        norm_num [z,w]
      have x_im_bounds:z.im ≤ x.im ∧ x.im ≤ w.im:= by
        exact lg x.im z.im w.im hx_im hzw_im
      have x_im_in_Icc:x.im ∈ Icc (-3) 3:= by
        have ⟨h_left,h_right⟩:= x_im_bounds
        have h_left':-3 ≤ x.im:= by
          simpa [z] using h_left
        have h_right':x.im ≤ 3:= by
          simpa [w] using h_right
        exact ⟨h_left',h_right'⟩
      exact ⟨x_re_in_Icc,x_im_in_Icc⟩
    · simp only [mem_singleton_iff]
      have x_re_upper:x.re ≤ σ₁:= by
        simp only [Rectangle,uIcc] at hx
        rw [Complex.mem_reProdIm] at hx
        obtain ⟨hx_re,_⟩:= hx
        have hzw_re:z.re < w.re:= by
          simpa [z,w] using σ₂_lt_σ₁
        have x_re_bounds:z.re ≤ x.re ∧ x.re ≤ w.re:= by
          exact lg x.re z.re w.re hx_re hzw_re
        have x_re_upper':x.re ≤ w.re:= x_re_bounds.2
        have hw_re:w.re = σ₁:= by simp [w]
        linarith
      have h_x_ne_one:x ≠ 1:= by
        intro h_eq
        have h_re:x.re = 1:= by rw [h_eq,Complex.one_re]
        have h1:1 ≤ σ₁:= by
          rw [← h_re]
          exact x_re_upper
        linarith
      exact h_x_ne_one
  have zero_over_box:= ax.vanishesOnRectangle holoOn2 sub
  have splitting:I₃₇ SmoothingF ε T X σ₁ =
    I₃ SmoothingF ε T X σ₁ + I₅ SmoothingF ε X σ₁ + I₇ SmoothingF ε T X σ₁:= by
    unfold I₃₇ I₃ I₅ I₇
    apply kQ
    · apply ContinuousOn.integrableOn_Icc
      unfold ag
      apply ContinuousOn.mul
      · apply ContinuousOn.mul
        · apply qa σ₁_lt_one holoOn
        · apply continuousOn_of_forall_continuousAt
          intro t t_mem
          have:= ci diff_SmoothingF suppSmoothingF ⟨ε_pos,ε_lt_one⟩
            SmoothingFnonneg mass_one (s:= ↑σ₁ + ↑t * I) (by simpa)
          simpa using g7 _ this
      · apply continuousOn_of_forall_continuousAt
        intro t t_mem
        apply ContinuousAt.comp
        · refine continuousAt_const_cpow' ?_
          intro h
          have:σ₁ = 0:= by
            have h_real:(↑σ₁ + ↑t * I).re = (0:ℂ).re:= by
              rw [h]
            simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,
              sub_self,add_zero,zero_re] at h_real
            exact h_real
          linarith
        ·
          apply ContinuousAt.add
          · exact continuousAt_const
          · apply ContinuousAt.mul
            · apply continuous_ofReal.continuousAt
            · exact continuousAt_const
    · refine ⟨by linarith,by linarith,by linarith⟩
  calc I₃₇ SmoothingF ε T X σ₁ =
        I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * π * I)) * (0:ℂ):= by simp
    _ = I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * π * I)) *
        (aj (ag SmoothingF ε X) z w):= by rw [← zero_over_box]
    _ = I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * π * I)) *
        (ck (ag SmoothingF ε X) z.re w.re z.im
        - ck (ag SmoothingF ε X) z.re w.re w.im
        + aW (ag SmoothingF ε X) w.re z.im w.im
        - aW (ag SmoothingF ε X) z.re z.im w.im):= by
      simp [aj]
    _ = I₃₇ SmoothingF ε T X σ₁ -
        ((1 / (2 * π * I)) * ck (ag SmoothingF ε X) z.re w.re z.im
        - (1 / (2 * π * I)) * ck (ag SmoothingF ε X) z.re w.re w.im
        + (1 / (2 * π * I)) * aW (ag SmoothingF ε X) w.re z.im w.im
        - (1 / (2 * π * I)) *
            aW (ag SmoothingF ε X) z.re z.im w.im):= by ring
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - (1 / (2 * π * I)) * ck (ag SmoothingF ε X) z.re w.re w.im
    + (1 / (2 * π * I)) * aW (ag SmoothingF ε X) w.re z.im w.im
    - (1 / (2 * π * I)) * aW (ag SmoothingF ε X) z.re z.im w.im):= by
      simp only [one_div,mul_inv_rev,inv_I,neg_mul,ck,sub_im,ofReal_im,mul_im,
        re_ofNat,I_im,mul_one,im_ofNat,I_re,mul_zero,add_zero,zero_sub,ofReal_neg,
        ofReal_ofNat,sub_re,ofReal_re,mul_re,sub_self,sub_zero,add_re,add_im,zero_add,
        sub_neg_eq_add,I₄,sub_right_inj,add_left_inj,neg_inj,mul_eq_mul_left_iff,mul_eq_zero,
        I_ne_zero,inv_eq_zero,ofReal_eq_zero,OfNat.ofNat_ne_zero,or_false,false_or,z,w]
      left
      rfl
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + (1 / (2 * π * I)) * aW (ag SmoothingF ε X) w.re z.im w.im
    - (1 / (2 * π * I)) * aW (ag SmoothingF ε X) z.re z.im w.im):= by
      simp only [one_div,mul_inv_rev,inv_I,neg_mul,ck,add_im,ofReal_im,mul_im,
        re_ofNat,I_im,mul_one,im_ofNat,I_re,mul_zero,add_zero,zero_add,ofReal_ofNat,sub_re,
        ofReal_re,mul_re,sub_self,sub_zero,add_re,sub_neg_eq_add,sub_im,zero_sub,I₆,w,z]
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - (1 / (2 * π * I)) * aW (ag SmoothingF ε X) z.re z.im w.im):= by
      simp only [one_div,mul_inv_rev,inv_I,neg_mul,aW,add_re,ofReal_re,mul_re,
        re_ofNat,I_re,mul_zero,im_ofNat,I_im,mul_one,sub_self,add_zero,sub_im,ofReal_im,
        mul_im,zero_sub,add_im,zero_add,smul_eq_mul,sub_re,sub_zero,sub_neg_eq_add,I₅,
        w,z]
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - I₅ SmoothingF ε X σ₂):= by
      simp only [I₅,one_div,mul_inv_rev,inv_I,neg_mul,aW,sub_re,ofReal_re,mul_re,
        re_ofNat,I_re,mul_zero,im_ofNat,I_im,mul_one,sub_self,sub_zero,sub_im,ofReal_im,
        mul_im,add_zero,zero_sub,add_im,zero_add,smul_eq_mul,sub_neg_eq_add,z,w]
    _ = I₃ SmoothingF ε T X σ₁
    + I₅ SmoothingF ε X σ₁
    + I₇ SmoothingF ε T X σ₁
    - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - I₅ SmoothingF ε X σ₂):= by
      rw [splitting]
    _ = I₃ SmoothingF ε T X σ₁
    - I₄ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₂
    + I₆ SmoothingF ε X σ₁ σ₂
    + I₇ SmoothingF ε T X σ₁:= by
      ring
theorem rd (x:ℝ) (hx:x ≠ 0):
  MeasureTheory.Integrable (fun (t:ℝ) ↦ (‖x + t * I‖^2)⁻¹):= by
  have h1:∀ t:ℝ,‖x + t * I‖^2 = x^2 + t^2:= by
    intro t
    rw [← normSq_eq_norm_sq,normSq_add_mul_I]
  simp_rw [h1]
  apply integrable_comp_mul_left_iff _ hx |>.mp
  have:(fun t ↦ (x ^ 2 + (x * t) ^ 2) ⁻¹) = (fun t ↦ (1 / x ^ 2) * (1 + t ^ 2) ⁻¹):= by
    ext
    field_simp
  rw [this]
  apply integrable_inv_one_add_sq.const_mul
theorem iE
  (s:Set ℝ)
  (h:(univ:Set ℝ) \ {0} ⊆ s):
  s ∈ (MeasureTheory.ae volume):= by
  have h_zero_null:volume ({0}:Set ℝ) = 0:= by
    exact volume_singleton
  have h_compl_subset:sᶜ ⊆ {0}:= by
    intro x hx
    by_contra h_not_zero
    have:x ∈ univ \ {0}:= ⟨trivial,h_not_zero⟩
    exact hx (h this)
  have h_compl_measure:volume sᶜ ≤ volume ({0}:Set ℝ):=
    measure_mono h_compl_subset
  have h_compl_zero:volume sᶜ = 0:= by
    rw [h_zero_null] at h_compl_measure
    exact le_antisymm h_compl_measure (by positivity)
  rwa [mem_ae_iff]
theorem u9 (x:ℝ) (T:ℝ) (T_large:3 < T):
    ∫ (t:ℝ) in Iic (-T),(‖x + t * I‖ ^ 2)⁻¹ ≤ T⁻¹:= by
  have T00:∀ (x t:ℝ),t^2 ≤ ‖x + t * I‖^2:= by
    intro x t
    rw [Complex.norm_add_mul_I x t]
    ring_nf
    rw [Real.sq_sqrt _]
    · simp only [le_add_iff_nonneg_right];positivity
    · positivity
  have T0:∀ (x t:ℝ),t ≠ 0 → (‖x + t * I‖^2)⁻¹ ≤ (t^2)⁻¹:= by
    intro x t hyp
    have U0:0 < t^2:= by positivity
    have U1:0 < ‖x + t * I‖^2:= by
      rw [Complex.norm_add_mul_I x t,
        Real.sq_sqrt _]
      · positivity
      · positivity
    rw [inv_le_inv₀ U1 U0]
    exact (T00 x t)
  have T1:(fun (t:ℝ) ↦ (‖x + t * I‖^2)⁻¹) ≤ᶠ[ae (volume.restrict (Iic (-T)))] (fun (t:ℝ) ↦ (t^2)⁻¹):= by
    unfold Filter.EventuallyLE
    unfold Filter.Eventually
    simp_all only [ne_eq,measurableSet_Iic,ae_restrict_eq]
    refine mem_inf_of_left ?_
    · refine Filter.mem_sets.mp ?_
      · have U:{x_1:ℝ | x_1 ≠ 0} ⊆ {x_1:ℝ | (‖x + x_1 * I‖ ^ 2)⁻¹ ≤ (x_1 ^ 2)⁻¹}:= by
          rw [Set.setOf_subset_setOf]
          intro t hyp_t
          exact T0 x t hyp_t
        have U1:{x_1:ℝ | x_1 ≠ 0} = (univ \ {0}):= by
          apply Set.ext
          intro x
          simp_all only [ne_eq,setOf_subset_setOf,not_false_eq_true,implies_true,
            mem_setOf_eq,Set.mem_sdiff,mem_univ,mem_singleton_iff,true_and]
        rw [U1] at U
        exact iE _ U
  have T3:Integrable (fun (t:ℝ) ↦ (t^2)⁻¹) (volume.restrict (Iic (-T))):= by
    have D3:= integrableOn_Ioi_rpow_of_lt (by norm_num:(-2:ℝ) < -1)
      (by linarith:0 < T) |>.comp_neg
    simp only [rpow_neg_ofNat,Int.reduceNeg,zpow_neg,neg_Ioi] at D3
    have D4:=
      (integrableOn_Iic_iff_integrableOn_Iio'
        (by
          refine EReal.coe_ennreal_ne_coe_ennreal_iff.mp ?_
          simp_all only [ne_eq,measurableSet_Iic,ae_restrict_eq,measure_singleton,
            EReal.coe_ennreal_zero,EReal.coe_ennreal_top,EReal.zero_ne_top,not_false_eq_true])).mpr D3
    simp_all only [ne_eq,measurableSet_Iic,ae_restrict_eq]
    unfold IntegrableOn at D4
    have eq_fun:(fun (x:ℝ) ↦ ((-x)^2)⁻¹) = fun x ↦ (x^2)⁻¹:= by
      funext x
      simp_all only [even_two,Even.neg_pow]
    simp_all only [even_two,Even.neg_pow]
    norm_cast at D4
    simp_all only [even_two,Even.neg_pow]
  calc
    _ ≤ ∫ (t:ℝ) in Iic (-T),(t^2)⁻¹:= by
      apply MeasureTheory.integral_mono_of_nonneg _ T3 T1
      filter_upwards [] with x
      simp
    _ = _:= by
      rw [← integral_comp_neg_Ioi]
      conv => lhs;arg 2;ext x;rw [show ((-x) ^ 2)⁻¹ = x ^ (-2:ℝ) by simp [zpow_ofNat]]
      rw[integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
      ring_nf
      rw [rpow_neg_one]
lemma yN (X₀:ℝ) (X₀pos:X₀ > 0) {k:ℝ} (k_pos:0 < k):∃ C ≥ 1,∀ X ≥ X₀,Real.log X ^ k ≤ C * X:= by
  have ⟨M,hM⟩:= Filter.eventually_atTop.mp (isLittleO_log_rpow_rpow_atTop k zero_lt_one).eventuallyLE
  let f:= fun X ↦ Real.log X ^ k / X
  set I:= Icc X₀ M with defI
  have:0 ∉ I:= notMem_Icc_of_lt X₀pos
  have f_cont:ContinuousOn f (Icc X₀ M):= by
    unfold f
    refine ContinuousOn.div₀ (ContinuousOn.rpow (continuousOn_log.mono ?_) continuousOn_const (fun _ _ ↦ Or.inr k_pos)) (continuousOn_id' _) (fun x hx h ↦ ?_)
    · simp only [subset_compl_singleton_iff,← defI,this,not_false_eq_true]
    · rw [← defI,h] at hx
      exact this hx
  have ⟨C₁,hC₁⟩:= isCompact_Icc.exists_bound_of_continuousOn f_cont
  use max C₁ 1,le_max_right C₁ 1
  intro X hX
  have Xpos:X > 0:= lt_of_lt_of_le X₀pos hX
  by_cases hXM:X ≤ M
  · rw[← div_le_iff₀ Xpos]
    calc
      f X ≤ ‖f X‖:= le_norm_self _
      _ ≤ C₁:= hC₁ X ⟨hX,hXM⟩
      _ ≤ max C₁ 1:= le_max_left C₁ 1
  · calc
      Real.log X ^ k ≤ ‖Real.log X ^ k‖:= le_norm_self _
      _ ≤ ‖X ^ 1‖:= by exact_mod_cast hM X (by linarith[hXM])
      _ = 1 * X:= by
        rw[pow_one,one_mul]
        apply norm_of_nonneg
        exact Xpos.le
      _ ≤ max C₁ 1 * X:= by
        rw[mul_le_mul_iff_left₀ Xpos]
        exact le_max_right C₁ 1
def xF (SmoothingF:ℝ → ℝ):Prop:= ∃ C > 0,∀(ε:ℝ) (_:0 < ε)
    (_:ε < 1)
    (X:ℝ) (_:3 < X)
    {T:ℝ} (_:3 < T),
    ‖I₁ SmoothingF ε X T‖ ≤ C * X * Real.log X / (ε * T)
theorem zj
    {SmoothingF:ℝ → ℝ}
    (suppSmoothingF:Function.support SmoothingF ⊆ Icc (1 / 2) 2) (ContDiffSmoothingF:ContDiff ℝ 1 SmoothingF)
    (SmoothingFnonneg:∀ x > 0,0 ≤ SmoothingF x)
    (mass_one:∫ x in Ioi 0,SmoothingF x / x = 1):
    xF SmoothingF:= by
  obtain ⟨M,⟨M_is_pos,M_bounds_mellin_hard⟩⟩:=
    fT ContDiffSmoothingF suppSmoothingF
  have G0:∃K > 0,∀(t σ:ℝ),1 < σ → σ < 2 → ‖(deriv riemannZeta) (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ K * (σ - 1)⁻¹:= by
    let ⟨K',⟨K'_pos,K'_bounds_zeta⟩⟩:= tw
    use (2 * (K' + 1))
    use (by positivity)
    intro t σ cond cond2
    have T0:0 < K' + 1:= by positivity
    have T1:1 ≤ (σ - 1)⁻¹:= by
      have U:σ - 1 ≤ 1:= by linarith
      have U1:= (inv_le_inv₀ (by positivity) (by exact sub_pos.mpr cond)).mpr U
      simp_all only [one_div,support_subset_iff,ne_eq,mem_Icc,mul_inv_rev,ge_iff_le,Complex.norm_div,
        norm_neg,tsub_le_iff_right,inv_one]
    have T:(K' + 1) * 1 ≤ (K' + 1) * (σ - 1)⁻¹:=
      by
        exact (mul_le_mul_iff_right₀ T0).mpr T1
    have U:= calc
      ‖(deriv riemannZeta) (σ + t * I) / riemannZeta (σ + t * I)‖ = ‖-(deriv riemannZeta) (σ + t * I) / riemannZeta (σ + t * I)‖:= by
        rw [← norm_neg _,mul_comm,neg_div' _ _]
      _ ≤ (σ - 1)⁻¹ + K':= K'_bounds_zeta σ t cond
      _ ≤ (σ - 1)⁻¹ + (K' + 1):= by aesop
      _ ≤ (K' + 1) * (σ - 1)⁻¹ + (K' + 1):= by aesop
      _ ≤ (K' + 1) * (σ - 1)⁻¹ + (K' + 1) * (σ - 1)⁻¹:= by linarith
      _ = 2 * (K' + 1) * (σ - 1)⁻¹:= by
        ring_nf
    exact U
  obtain ⟨K,⟨K_is_pos,K_bounds_zeta_at_any_t'⟩⟩:= G0
  have C_final_pos:|π|⁻¹ * 2⁻¹ * (Real.exp 1 * K * M) > 0:= by
    positivity
  use (|π|⁻¹ * 2⁻¹ * (Real.exp 1 * K * M))
  use C_final_pos
  intro eps eps_pos eps_less_one X X_large T T_large
  let pts_re:= 1 + (Real.log X)⁻¹
  let pts:= fun (t:ℝ) ↦ (pts_re + t * I)
  have pts_re_triv:∀(t:ℝ),(pts t).re = pts_re:= by
    intro t
    unfold pts
    simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,
      add_zero]
  have pts_re_ge_one:1 < pts_re:= by
    unfold pts_re
    simp only [lt_add_iff_pos_right,inv_pos]
    have U:1 < X:= by linarith
    exact Real.log_pos U
  have pts_re_le_one:pts_re < 2:= by
    unfold pts_re
    have Z:Real.log 3 < Real.log X:=
      by
        refine log_lt_log ?_ X_large
        simp only [Nat.ofNat_pos]
    have Z01:1 < Real.log 3:= bo le_rfl
    have Zpos0:0 < Real.log 3:= by positivity
    have Zpos1:0 < Real.log X:= by calc
      0 < Real.log 3:= Zpos0
      _ < Real.log X:= Z
    have Z1:(Real.log X)⁻¹ < (Real.log 3)⁻¹:= (inv_lt_inv₀ Zpos1 Zpos0).mpr Z
    have Z02:(Real.log 3)⁻¹ < 1:= by
      have T01:= (inv_lt_inv₀ ?_ ?_).mpr Z01
      · simp only [inv_one] at T01
        exact T01
      · exact Zpos0
      simp only [zero_lt_one]
    have Z2:1 + (Real.log X)⁻¹ < 1 + (Real.log 3)⁻¹:= by
      exact (add_lt_add_iff_left 1).mpr Z1
    have Z3:1 + (Real.log 3)⁻¹ < 2:= by
      calc
        1 + (Real.log 3)⁻¹ < 1 + 1:= by linarith
        _ = 2:= by ring_nf
    calc
      1 + (Real.log X)⁻¹ < 1 + (Real.log 3)⁻¹:= Z2
      _ < 2:= Z3
  have inve:(pts_re - 1)⁻¹ = Real.log X:= by
    unfold pts_re
    simp_all only [one_div,support_subset_iff,ne_eq,mem_Icc,mul_inv_rev,gt_iff_lt,
      Complex.norm_div,add_sub_cancel_left,inv_inv]
  have K_bounds_zeta_at_any_t:
      ∀(t:ℝ),‖(deriv riemannZeta) (pts t) / riemannZeta (pts t)‖ ≤ K * Real.log X:= by
    intro t
    rw [←inve]
    exact K_bounds_zeta_at_any_t' t pts_re pts_re_ge_one pts_re_le_one
  have pts_re_pos:pts_re > 0:= by
    unfold pts_re
    positivity
  have triv_pts_lo_bound:∀(t:ℝ),pts_re ≤ (pts t).re:= by
    intro t
    unfold pts_re
    exact Eq.ge (pts_re_triv t)
  have triv_pts_up_bound:∀(t:ℝ),(pts t).re ≤ 2:= by
    intro t
    unfold pts
    refine EReal.coe_le_coe_iff.mp ?_
    · simp_all only [one_div,support_subset_iff,ne_eq,mem_Icc,mul_inv_rev,gt_iff_lt,
      Complex.norm_div,le_refl,implies_true,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,
      I_im,mul_one,sub_self,add_zero,EReal.coe_le_coe_iff]
      exact le_of_lt pts_re_le_one
  have pts_re_ge_1:pts_re > 1:= by
    unfold pts_re
    exact pts_re_ge_one
  have X_pos_triv:0 < X:= by positivity
  let f:= fun (t:ℝ) ↦ ag SmoothingF eps X (pts t)
  have G:∀(t:ℝ),‖f t‖ ≤ (K * M) * Real.log X * (eps * ‖pts t‖^2)⁻¹ * X^pts_re:= by
    intro t
    let M_bounds_mellin_easy:= fun (t:ℝ) ↦
      M_bounds_mellin_hard pts_re pts_re_pos (pts t) (triv_pts_lo_bound t) (triv_pts_up_bound t)
        eps eps_pos eps_less_one
    let zeta_part:= (fun (t:ℝ) ↦ -(deriv riemannZeta) (pts t) / riemannZeta (pts t))
    let mellin_part:= (fun (t:ℝ) ↦ mellin (fun x ↦ (aT SmoothingF eps x:ℂ)) (pts t))
    let X_part:= (fun (t:ℝ) ↦ (↑X:ℂ) ^ (pts t))
    let g:= fun (t:ℝ) ↦ (zeta_part t) * (mellin_part t) * (X_part t)
    have X_part_eq:∀(t:ℝ),‖X_part t‖ = X^pts_re:= by
      intro t
      have U:= Complex.norm_cpow_eq_rpow_re_of_pos (X_pos_triv) (pts t)
      rw [pts_re_triv t] at U
      exact U
    have X_part_bound:∀(t:ℝ),‖X_part t‖ ≤ X^pts_re:= by
      intro t
      rw [←X_part_eq]
    have mellin_bound:∀(t:ℝ),‖mellin_part t‖ ≤ M * (eps * ‖pts t‖ ^ 2)⁻¹:= by
      intro t
      exact M_bounds_mellin_easy t
    have X_part_and_mellin_bound:
        ∀(t:ℝ),‖mellin_part t * X_part t‖ ≤ M * (eps * ‖pts t‖^2)⁻¹ * X^pts_re:= by
      intro t
      exact norm_mul_le_of_le (mellin_bound t) (X_part_bound t)
    have T2:∀(t:ℝ),‖zeta_part t‖ = ‖(deriv riemannZeta) (pts t) / riemannZeta (pts t)‖:= by
      intro t
      unfold zeta_part
      simp only [Complex.norm_div,norm_neg]
    have zeta_bound:∀(t:ℝ),‖zeta_part t‖ ≤ K * Real.log X:= by
      intro t
      unfold zeta_part
      rw [T2]
      exact K_bounds_zeta_at_any_t t
    have g_bound:∀(t:ℝ),‖zeta_part t * (mellin_part t * X_part t)‖ ≤
        (K * Real.log X) * (M * (eps * ‖pts t‖^2)⁻¹ * X^pts_re):= by
      intro t
      exact norm_mul_le_of_le (zeta_bound t) (X_part_and_mellin_bound t)
    have T1:f = g:= rfl
    have final_bound_pointwise:
        ‖f t‖ ≤ K * Real.log X * (M * (eps * ‖pts t‖^2)⁻¹ * X^pts_re):= by
      rw [T1]
      unfold g
      rw [mul_assoc]
      exact g_bound t
    have trivialize:
        K * Real.log X * (M * (eps * ‖pts t‖^2)⁻¹ * X^pts_re) =
          (K * M) * Real.log X * (eps * ‖pts t‖^2)⁻¹ * X^pts_re:= by ring_nf
    rw [trivialize] at final_bound_pointwise
    exact final_bound_pointwise
  have σ₀_gt:1 < pts_re:= pts_re_ge_1
  have σ₀_le_2:pts_re ≤ 2:= by
    unfold pts_re
    exact
      Preorder.le_trans (1 + (Real.log X)⁻¹) (pts (SmoothingF (SmoothingF M))).re 2
        (triv_pts_lo_bound (SmoothingF (SmoothingF M)))
        (triv_pts_up_bound (SmoothingF (SmoothingF M)))
  have f_integrable:= eZ eps_pos eps_less_one X_large σ₀_gt
    σ₀_le_2 suppSmoothingF SmoothingFnonneg mass_one ContDiffSmoothingF
  have S:X^pts_re = rexp 1 * X:= by
    unfold pts_re
    calc
      X ^ (1 + (Real.log X)⁻¹) = X * X ^ ((Real.log X)⁻¹):= by
        refine rpow_one_add' ?_ ?_
        · positivity
        · exact Ne.symm (ne_of_lt pts_re_pos)
      _ = X * rexp 1:= by
        refine (mul_right_inj' ?_).mpr ?_
        · exact Ne.symm (ne_of_lt X_pos_triv)
        · refine rpow_inv_log X_pos_triv ?_
          · by_contra h
            simp_all only [one_div,support_subset_iff,ne_eq,mem_Icc,mul_inv_rev,gt_iff_lt,
              Complex.norm_div,Nat.not_ofNat_lt_one]
      _ = rexp 1 * X:= by ring_nf
  have pts_re_neq_zero:pts_re ≠ 0:= by
    by_contra h
    rw [h] at pts_re_ge_1
    simp only [gt_iff_lt] at pts_re_ge_1
    norm_cast at pts_re_ge_1
  have Z:=
    by
      calc
        ‖∫ (t:ℝ) in Iic (-T),f t‖ ≤ ∫ (t:ℝ) in Iic (-T),‖f t‖:= MeasureTheory.norm_integral_le_integral_norm f
        _ ≤ ∫ (t:ℝ) in Iic (-T),(K * M) * Real.log X * (eps * ‖pts t‖ ^ 2)⁻¹ * X ^ pts_re:= by
            refine integral_mono ?_ ?_ (fun t ↦ G t)
            · refine Integrable.norm ?_
              · unfold f
                exact MeasureTheory.Integrable.restrict f_integrable
            · have equ:∀(t:ℝ),(K * M) * Real.log X * (eps * ‖pts t‖ ^ 2)⁻¹ * X ^ pts_re = (K * M) * Real.log X * eps⁻¹ * X ^ pts_re * (‖pts t‖^2)⁻¹:= by
                   intro t;ring_nf
              have fun_equ:(fun (t:ℝ) ↦ ((K * M) * Real.log X * (eps * ‖pts t‖ ^ 2)⁻¹ * X ^ pts_re)) = (fun (t:ℝ) ↦ ((K * M) * Real.log X * eps⁻¹ * X ^ pts_re * (‖pts t‖^2)⁻¹)):= by
                   funext t
                   exact equ t
              rw [fun_equ]
              have simple_int:MeasureTheory.Integrable (fun (t:ℝ) ↦ (‖pts t‖^2)⁻¹)
                := by
                   unfold pts
                   exact rd pts_re (pts_re_neq_zero)
              have U:= MeasureTheory.Integrable.const_mul simple_int
                ((K * M) * Real.log X * eps⁻¹ * X ^ pts_re)
              refine MeasureTheory.Integrable.restrict ?_
              exact U
        _ = (K * M) * Real.log X * X ^ pts_re * eps⁻¹ *
              ∫ (t:ℝ) in Iic (-T),(‖pts t‖ ^ 2)⁻¹:= by
              have simpli_fun:
                  (fun (t:ℝ) ↦ (K * M) * Real.log X * (eps * ‖pts t‖ ^ 2)⁻¹ * X ^ pts_re) =
                    (fun (t:ℝ) ↦ ((K * M) * Real.log X * X ^ pts_re * eps⁻¹ * (‖pts t‖^2)⁻¹)):=
                by funext t;ring_nf
              rw [simpli_fun]
              exact MeasureTheory.integral_const_mul ((K * M) * Real.log X * X ^ pts_re * eps⁻¹)
                (fun (t:ℝ) ↦ (‖pts t‖^2)⁻¹)
        _ ≤ (K * M) * Real.log X * X ^ pts_re * eps⁻¹ * T⁻¹:= by
              have U:= u9 (pts_re) T (T_large)
              unfold pts
              simp only [ge_iff_le]
              have U2:0 ≤ (K * M) * Real.log X * X ^ pts_re * eps⁻¹:= by
                simp_all only [one_div,support_subset_iff,ne_eq,mem_Icc,mul_inv_rev,gt_iff_lt,
                  Complex.norm_div,le_refl,implies_true,inv_pos,mul_nonneg_iff_of_pos_right]
                refine Left.mul_nonneg ?_ ?_
                · refine Left.mul_nonneg ?_ ?_
                  · exact Left.mul_nonneg (by positivity) (by positivity)
                  · refine log_nonneg ?_
                    · linarith
                · refine Left.mul_nonneg ?_ ?_
                  · exact exp_nonneg 1
                  · exact le_of_lt X_pos_triv
              exact mul_le_mul_of_nonneg_left U U2
        _ = (Real.exp 1 * K * M) * Real.log X * X * eps⁻¹ * T⁻¹:= by
          rw [S]
          ring_nf
        _ = (Real.exp 1 * K * M) * X * Real.log X / (eps * T):= by ring_nf
  unfold I₁
  unfold f at Z
  unfold pts at Z
  have Z3:(↑pts_re:ℂ) = 1 + (Real.log X)⁻¹:= by unfold pts_re;norm_cast
  rw [Z3] at Z
  rw [Complex.norm_mul (1 / (2 * ↑π * I)) _]
  simp only [one_div,mul_inv_rev,inv_I,neg_mul,norm_neg,Complex.norm_mul,norm_I,norm_inv,
    norm_real,norm_eq_abs,Complex.norm_ofNat,one_mul,ofReal_inv,ge_iff_le]
  have Z2:0 ≤ |π|⁻¹ * 2⁻¹:= by positivity
  simp only [ofReal_inv] at Z
  simp only [ge_iff_le]
  have Z4:= mul_le_mul_of_nonneg_left Z Z2
  ring_nf
  ring_nf at Z4
  exact Z4
lemma zU {SmoothingF:ℝ → ℝ} {ε X T:ℝ} (Xpos:0 < X):
    I₉ SmoothingF ε X T = conj (I₁ SmoothingF ε X T):= by
  unfold I₉ I₁
  simp only [map_mul,map_div₀,conj_I,conj_ofReal,conj_ofNat,map_one]
  rw [neg_mul,mul_neg,← neg_mul]
  congr
  · ring
  · rw [← integral_conj,← integral_comp_neg_Ioi,integral_Ici_eq_integral_Ioi]
    apply setIntegral_congr_fun <| measurableSet_Ioi
    intro t ht
    simp only
    rw[← cU Xpos]
    simp
def xz (SmoothingF:ℝ → ℝ):Prop:= ∃ C > 0,∀{ε:ℝ} (_:0 < ε)
    (_:ε < 1)
    (X:ℝ) (_:3 < X)
    {T:ℝ} (_:3 < T),
    ‖I₉ SmoothingF ε X T‖ ≤ C * X * Real.log X / (ε * T)
theorem zJ
    {SmoothingF:ℝ → ℝ}
    (suppSmoothingF:Function.support SmoothingF ⊆ Icc (1 / 2) 2) (ContDiffSmoothingF:ContDiff ℝ 1 SmoothingF)
    (SmoothingFnonneg:∀ x > 0,0 ≤ SmoothingF x)
    (mass_one:∫ x in Ioi 0,SmoothingF x / x = 1):
    xz SmoothingF:= by
  obtain ⟨C,Cpos,bound⟩:= zj suppSmoothingF ContDiffSmoothingF SmoothingFnonneg mass_one
  refine ⟨C,Cpos,?_⟩
  intro ε εpos ε_lt_one X X_gt T T_gt
  specialize bound ε εpos ε_lt_one X X_gt T_gt
  rwa [zU (by linarith),norm_conj]
lemma tB {X:ℝ} (X_ge:3 ≤ X):(1 + (Real.log X)⁻¹) < 2:= by
  rw[← one_add_one_eq_two]
  refine (add_lt_add_iff_left 1).mpr ?_
  refine inv_lt_one_of_one_lt₀ (bo X_ge)
def xE (n:ℝ) (SmoothingF:ℝ → ℝ) (A:ℝ):Prop:= ∃ (C:ℝ) (_:0 < C),
    ∀(X:ℝ) (_:3 < X) {ε:ℝ} (_:0 < ε)
    (_:ε < 1) {T:ℝ} (_:3 < T),
    let σ₁:ℝ:= 1 - A / (Real.log T) ^ n
    ‖I₂ SmoothingF ε T X σ₁‖ ≤ C * X / (ε * T)
lemma xQ {SmoothingF:ℝ → ℝ}
    (suppSmoothingF:Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF:ContDiff ℝ 1 SmoothingF)
    {n₁ n₂:ℝ} (n₁_pos:0 < n₁) (n₂_pos:0 < n₂) {A C₂:ℝ} (has_bound:eV n₁ n₂ A C₂) (C₂pos:0 < C₂) (A_in:A ∈ Ioc 0 (1 / 2)):
    xE n₁ SmoothingF A:= by
  have ⟨C₁,C₁pos,Mbd⟩:= fT ContDiffSmoothingF suppSmoothingF
  have:= (yN 3 (by norm_num) n₂_pos)
  obtain ⟨C₃,⟨C₃_gt,hC₃⟩⟩:= this
  let C':ℝ:= C₁ * C₂ * C₃ * rexp 1
  have:C' > 0:= by positivity
  use ‖1/(2*π*I)‖ * (2 * C'),by
    refine Right.mul_pos ?_ ?_
    · rw[norm_pos_iff]
      simp[pi_ne_zero]
    · simp[this]
  intro X X_gt ε ε_pos ε_lt_one T T_gt σ₁
  have Xpos:0 < X:= lt_trans (by simp only [Nat.ofNat_pos]) X_gt
  have Tpos:0 < T:= lt_trans (by norm_num) T_gt
  unfold I₂
  rw[norm_mul,mul_assoc (c:= X),← mul_div]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have interval_length_nonneg:σ₁ ≤ 1 + (Real.log X)⁻¹:= by
    dsimp[σ₁]
    rw[sub_le_iff_le_add]
    nth_rw 1 [← add_zero 1]
    rw[add_assoc]
    apply add_le_add_right
    refine Left.add_nonneg ?_ ?_
    · rw[inv_nonneg,log_nonneg_iff Xpos]
      exact le_trans (by norm_num) (le_of_lt X_gt)
    · refine div_nonneg ?_ ?_
      · exact A_in.1.le
      apply Real.rpow_nonneg
      rw[log_nonneg_iff Tpos]
      exact le_trans (by norm_num) (le_of_lt T_gt)
  have σ₁pos:0 < σ₁:= by
    rw[sub_pos]
    calc
      A / Real.log T ^ n₁ ≤ 1 / 2 / Real.log T ^ n₁:= by
        refine div_le_div_of_nonneg_right (A_in.2) ?_
        apply Real.rpow_nonneg
        rw[log_nonneg_iff Tpos]
        exact le_trans (by norm_num) (le_of_lt T_gt)
      _ ≤ 1 / 2 / 1:= by
        refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Real.one_le_rpow ?_ n₁_pos.le)
        rw[Real.le_log_iff_exp_le Tpos]
        linarith [Real.exp_one_lt_d9]
      _ < 1:= by norm_num
  suffices ∀ σ ∈ Ioc σ₁ (1 + (Real.log X)⁻¹),
      ‖ag SmoothingF ε X (↑σ - ↑T * I)‖ ≤ C' * X / (ε * T) by
    calc
      ‖∫ (σ:ℝ) in σ₁..1 + (Real.log X)⁻¹,
          ag SmoothingF ε X (↑σ - ↑T * I)‖ ≤
          C' * X / (ε * T) * |1 + (Real.log X)⁻¹ - σ₁|:= by
        refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
        convert this using 3
        apply uIoc_of_le
        exact interval_length_nonneg
      _ ≤ C' * X / (ε * T) * 2:= by
        apply mul_le_mul_of_nonneg_left
        · rw[abs_of_nonneg (sub_nonneg.mpr interval_length_nonneg)]
          calc
            1 + (Real.log X)⁻¹ - σ₁ ≤ 1 + (Real.log X)⁻¹:= by linarith
            _ ≤ 2:= (tB X_gt.le).le
        positivity
      _ = 2 * C' * X / (ε * T):= by ring
  intro σ hσ
  unfold ag
  have log_deriv_zeta_bound:‖(deriv riemannZeta) (σ - T * I) / riemannZeta (σ - T * I)‖ ≤ C₂ * (C₃ * T):= by
    calc
      ‖(deriv riemannZeta) (σ - (T:ℝ) * I) / riemannZeta (σ - (T:ℝ) * I)‖ = ‖(deriv riemannZeta) (σ + (-T:ℝ) * I) / riemannZeta (σ + (-T:ℝ) * I)‖:= by
        have Z:σ - (T:ℝ) * I = σ + (- T:ℝ) * I:= by simp;ring_nf
        simp [Z]
      _ ≤ C₂ * Real.log |-T| ^ n₂:= has_bound σ (-T)
          (by simp only [abs_neg];rw [abs_of_pos Tpos];exact T_gt)
          (by unfold σ₁ at hσ;simp only [mem_Ioc,abs_neg,log_abs,mem_Ici,
            tsub_le_iff_right] at hσ ⊢;replace hσ:= hσ.1;linarith)
      _ ≤ C₂ * Real.log T ^ n₂:= by simp
      _ ≤ C₂ * (C₃ * T):= by gcongr;exact hC₃ T (by linarith)
  calc
    ‖-(deriv riemannZeta) (σ - T * I) / riemannZeta (σ - T * I) * mellin (fun x ↦ (aT SmoothingF ε x:ℂ))
        (σ - T * I) * X ^ (σ - T * I)‖ =
        ‖-(deriv riemannZeta) (σ - T * I) / riemannZeta (σ - T * I)‖ * ‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ))
        (σ - T * I)‖ * ‖(X:ℂ) ^ (σ - T * I)‖:= by
      repeat rw[norm_mul]
    _ ≤ C₂ * (C₃ * T) * (C₁ * (ε * ‖σ - T * I‖ ^ 2)⁻¹) * (rexp 1 * X):= by
      apply yG
      · rw[neg_div,norm_neg]
        exact log_deriv_zeta_bound
      · refine Mbd σ₁ σ₁pos _ ?_ ?_ ε ε_pos ε_lt_one
        · simp only [mem_Ioc,sub_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,
            sub_self,sub_zero,σ₁] at hσ ⊢
          linarith
        · simp only [mem_Ioc,sub_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,
            sub_self,sub_zero,σ₁] at hσ ⊢
          linarith[tB X_gt.le]
      · rw[cpow_def_of_ne_zero]
        · rw[norm_exp,← ofReal_log,re_ofReal_mul]
          · simp only [sub_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,
              sub_zero]
            rw [← le_log_iff_exp_le,Real.log_mul (exp_ne_zero 1),Real.log_exp,← le_div_iff₀',add_comm,add_div,div_self,one_div]
            · exact hσ.2
            · refine (Real.log_pos ?_).ne.symm
              linarith
            · apply Real.log_pos
              linarith
            · linarith
            · positivity
          · positivity
        · exact_mod_cast Xpos.ne.symm
      · positivity
      · positivity
      · positivity
    _ = (C' * X * T) / (ε * ‖σ - T * I‖ ^ 2):= by ring
    _ ≤ C' * X / (ε * T):= by
      have:‖σ - T * I‖ ^ 2 ≥ T ^ 2:= by
        calc
          ‖σ - T * I‖ ^ 2 = ‖σ + (-T:ℝ) * I‖ ^ 2:= by
            congr 2
            push_cast
            ring
          _ = normSq (σ + (-T:ℝ) * I):= (normSq_eq_norm_sq _).symm
          _ = σ^2 + (-T)^2:= by
            rw[Complex.normSq_add_mul_I]
          _ ≥ T^2:= by
            rw[neg_sq]
            exact le_add_of_nonneg_left (sq_nonneg _)
      calc
        C' * X * T / (ε * ‖↑σ - ↑T * I‖ ^ 2) ≤ C' * X * T / (ε * T ^ 2):= by
          rw[div_le_div_iff_of_pos_left,mul_le_mul_iff_right₀]
          · exact this
          · exact ε_pos
          · positivity
          · apply mul_pos ε_pos
            exact lt_of_lt_of_le (pow_pos Tpos 2) this
          · positivity
        _ = C' * X / (ε * T):= by
          field_simp
lemma zV {SmoothingF:ℝ → ℝ}
    {X ε T σ₁:ℝ} (T_gt:3 < T):
    I₈ SmoothingF ε X T σ₁ = -conj (I₂ SmoothingF ε X T σ₁):= by
  unfold I₂ I₈
  rw[map_mul,← neg_mul]
  congr
  · simp[conj_ofNat]
  · rw[← intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro σ hσ
    simp only []
    rw[← cU]
    · simp only [map_sub,conj_ofReal,map_mul,conj_I,mul_neg,sub_neg_eq_add]
    · exact lt_trans (by norm_num) T_gt
def xA (n:ℝ) (SmoothingF:ℝ → ℝ) (A:ℝ):Prop:= ∃ (C:ℝ) (_:0 < C),
    ∀(X:ℝ) (_:3 < X) {ε:ℝ} (_:0 < ε)
    (_:ε < 1)
    {T:ℝ} (_:3 < T),
    let σ₁:ℝ:= 1 - A / (Real.log T) ^ n
    ‖I₈ SmoothingF ε T X σ₁‖ ≤ C * X / (ε * T)
lemma y8 {SmoothingF:ℝ → ℝ}
    (suppSmoothingF:Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF:ContDiff ℝ 1 SmoothingF)
    {n₁ n₂:ℝ} (n₁_pos:0 < n₁) (n₂_pos:0 < n₂) {A C₂:ℝ} (has_bound:eV n₁ n₂ A C₂) (C₂_pos:0 < C₂) (A_in:A ∈ Ioc 0 (1 / 2)):
    xA n₁ SmoothingF A:= by
  obtain ⟨C,hC,i2Bound⟩:= xQ suppSmoothingF ContDiffSmoothingF n₁_pos n₂_pos has_bound C₂_pos A_in
  use C,hC
  intro X hX ε hε0 hε1 T hT σ₁
  let i2Bound:= i2Bound X hX hε0 hε1 hT
  rw[zV hX,norm_neg,norm_conj]
  exact i2Bound
lemma Real.log_le_const_mul_rpow {c x:ℝ} (hc:0 < c) (hx:0 < x):
    Real.log x ≤ c * x ^ (1 / c):= by
  have h:= Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / c));rw [Real.log_rpow hx] at h
  have h':= mul_le_mul_of_nonneg_left h hc.le;field_simp at h'
  nlinarith [Real.rpow_pos_of_pos hx (1 / c)]
lemma mJ:
  ∀ n:ℝ,(n_pos:0 < n) →
    ∃ C:ℝ,0 < C ∧ ∀ T > 3,∫ x in Ioo 3 T,(Real.log x) ^ n / x ^ 2 < C:= by
  intro n n_pos
  set c:ℝ:= 2 * n with cDef
  have cpos:0 < c:= by linarith
  set g:ℝ → ℝ:= fun x => c ^ n * x ^ (-(3 / 2):ℝ) with gDef
  have g_nonneg:∀ x ∈ Ioi (3:ℝ),0 ≤ g x:= by
    intro x hx;simp only [mem_Ioi] at hx
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have gInt_nonneg:0 ≤ ∫ x in Ioi (3:ℝ),g x:= setIntegral_nonneg measurableSet_Ioi g_nonneg
  have g_integrable:IntegrableOn g (Ioi 3):=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)) _
  have g_mono:∀ x ∈ Ioi (3:ℝ),Real.log x ^ n / x ^ 2 ≤ g x:= by
    intro x hx;simp only [mem_Ioi] at hx
    have xpos:0 < x:= by linarith
    have logxPos:0 < Real.log x:= by
      rw [Real.log_pos_iff xpos.le]
      linarith
    have logBnd:= Real.rpow_le_rpow logxPos.le (Real.log_le_const_mul_rpow cpos xpos) n_pos.le
    rw [Real.mul_rpow cpos.le (Real.rpow_nonneg xpos.le _),← Real.rpow_mul xpos.le,cDef] at logBnd
    field_simp at logBnd
    have:- ((3:ℝ) / 2) = (1 / 2) - 2:= by norm_num
    simp only [cDef,gDef,this,Real.rpow_sub xpos,← mul_div_assoc,rpow_ofNat]
    exact (div_le_div_iff_of_pos_right (sq_pos_iff.mpr (ne_of_gt xpos))).mpr logBnd
  refine ⟨1 + (∫ x in Ioi (3:ℝ),g x),by linarith,fun T _ => ?_⟩
  calc
    _ ≤ ∫ (x:ℝ) in Ioo 3 T,g x:= by
      refine setIntegral_mono_on (IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc
        (ContinuousOn.div (ContinuousOn.rpow_const (ContinuousOn.log (continuousOn_id' _)
        (fun x hx ↦ ?_)) ?_) (ContinuousOn.fun_pow (continuousOn_id' _) _)
        (fun x hx ↦ pow_ne_zero _ ?_))) Ioo_subset_Icc_self)
        (IntegrableOn.mono_set g_integrable Ioo_subset_Ioi_self) measurableSet_Ioo
        (fun x hx ↦ g_mono x hx.1)
      · linarith [hx.1]
      · simp only [mem_Icc,ne_eq,log_eq_zero,not_or,n_pos.le,or_true,implies_true]
      · linarith [hx.1]
    _ ≤ ∫ (x:ℝ) in Ioi 3,g x:= by
      refine setIntegral_mono_set g_integrable ?_ (LE.le.eventuallyLE Ioo_subset_Ioi_self)
      exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx ↦ g_nonneg x hx)
  linarith
def xD (n:ℝ) (SmoothingF:ℝ → ℝ) (A:ℝ):Prop:= ∃ (C:ℝ) (_:0 < C),
    ∀ (X:ℝ) (_:3 < X)
      {ε:ℝ} (_:0 < ε) (_:ε < 1)
      {T:ℝ} (_:3 < T),
      let σ₁:ℝ:= 1 - A / (Real.log T) ^ n
      ‖I₃ SmoothingF ε T X σ₁‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε
set_option maxHeartbeats 400000 in
theorem xP {SmoothingF:ℝ → ℝ}
    (suppSmoothingF:Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF:ContDiff ℝ 1 SmoothingF)
    {n₁ n₂:ℝ} (n₁_pos:0 < n₁) (n₂_pos:0 < n₂) {A CriemannZeta:ℝ} (hCriemannZeta:eV n₁ n₂ A CriemannZeta) (Cζpos:0 < CriemannZeta) (hA:A ∈ Ioc 0 (1 / 2)):
    xD n₁ SmoothingF A:= by
  obtain ⟨CM,CMpos,CMhyp⟩:= fT ContDiffSmoothingF suppSmoothingF
  obtain ⟨Cint,Cintpos,Cinthyp⟩:= mJ n₂ n₂_pos
  use Cint * CM * CriemannZeta
  have:Cint * CM > 0:= mul_pos Cintpos CMpos
  have:Cint * CM * CriemannZeta > 0:= mul_pos this Cζpos
  use this
  intro X Xgt3 ε εgt0 εlt1 T Tgt3 σ₁
  unfold I₃
  unfold ag
  have Xpos:= zero_lt_three.trans Xgt3
  have Tgt3':-T < -3:= neg_lt_neg_iff.mpr Tgt3
  have t_bounds:∀ t ∈ Ioo (-T) (-3),3 < |t| ∧ |t| < T:= by
    intro t ht
    have:|t| = -t:= by
      refine abs_of_neg ?_
      exact ht.2.trans (by norm_num)
    rw [← Set.neg_mem_Ioo_iff,mem_Ioo] at ht
    rwa [this]
  have logt2gt1_bounds:
      ∀ t,t ∈ Set.Icc (-T) (-3) → Real.log |t| ^ n₂ > 1:= by
    intro t ht
    refine Real.one_lt_rpow ?_ n₂_pos
    have:|t| = -t:= by
        refine abs_of_neg ?_
        exact ht.2.trans_lt (by norm_num)
    rw [this,Real.lt_log_iff_exp_lt (by linarith [ht.2])]
    linarith [ht.2,Real.exp_one_lt_d9]
  have Aoverlogt2gtAoverlogT2_bounds:∀ t,3 < |t| ∧ |t| < T →
        A / Real.log |t| ^ n₁ > A / Real.log T ^ n₁:= by
    intro t ht
    refine div_lt_div_of_pos_left hA.1 ?_ ?_
    · exact zero_lt_one.trans <| Real.one_lt_rpow (bo ht.1.le) n₁_pos
    · have h1:= log_lt_log (zero_lt_three.trans ht.1) ht.2
      have h2:= bo ht.1.le
      have h3:0 ≤ Real.log |t|:= zero_le_one.trans h2.le
      apply Real.rpow_lt_rpow h3 h1 n₁_pos
  have AoverlogT1in0half:A / Real.log T ^ n₁ ∈ Ioo 0 (1/2):= by
    have logT1gt1:1 < Real.log T ^ n₁:= by
      have bo:1 < Real.log T:= bo Tgt3.le
      exact Real.one_lt_rpow bo n₁_pos
    have logT9pos:= zero_lt_one.trans logT1gt1
    constructor
    · exact div_pos hA.1 logT9pos
    · rw [div_lt_comm₀ logT9pos one_half_pos,div_lt_iff₀' one_half_pos]
      apply hA.2.trans_lt
      rwa [lt_mul_iff_one_lt_right one_half_pos]
  have σ₁lt1:σ₁ < 1:= by
    unfold σ₁
    linarith[AoverlogT1in0half.1]
  have σ₁pos:0 < σ₁:= by
    unfold σ₁
    linarith[AoverlogT1in0half.2]
  have quotient_bound:
      ∀ t ∈ Ioo (-T) (-3),Real.log |t| ^ n₂ / (σ₁ ^ 2 + t ^ 2) ≤ Real.log |t| ^ n₂ / t ^ 2:= by
    intro t ht
    have loght:= logt2gt1_bounds t (Ioo_subset_Icc_self ht)
    have logpos:Real.log |t| ^ n₂ > 0:= zero_lt_one.trans loght
    have denom_le:t ^ 2 ≤ σ₁ ^ 2 + t ^ 2:= (le_add_iff_nonneg_left _).mpr <| sq_nonneg σ₁
    have denom_pos:0 < t ^ 2:= by
      apply sq_pos_of_ne_zero
      rintro rfl
      norm_num [mem_Ioo] at ht
    have denom2_pos:0 < σ₁ ^ 2 + t ^ 2:= add_pos_of_nonneg_of_pos (sq_nonneg _) denom_pos
    exact (div_le_div_iff_of_pos_left logpos denom2_pos denom_pos).mpr denom_le
  have MellinBound:∀ (t:ℝ),
      ‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (σ₁ + t * I)‖ ≤
        CM * (ε * ‖(σ₁ + t * I)‖ ^ 2)⁻¹:= by
    intro t
    refine CMhyp σ₁ σ₁pos _ ?_ ?_ _ εgt0 εlt1 <;> simp [σ₁lt1.le.trans one_le_two]
  have logzetabnd:∀ t:ℝ,3 < |t| ∧ |t| < T → ‖(deriv riemannZeta) (↑σ₁ + ↑t * I) / riemannZeta (↑σ₁ + ↑t * I)‖ ≤ CriemannZeta * Real.log (|t|:ℝ) ^ n₂:= by
    intro t tbounds
    apply hCriemannZeta
    · exact tbounds.1
    · unfold σ₁
      rw [mem_Ici,sub_le_sub_iff_left]
      exact (Aoverlogt2gtAoverlogT2_bounds t tbounds).le
  let f t:= (-(deriv riemannZeta) (↑σ₁ + ↑t * I) / riemannZeta (↑σ₁ + ↑t * I)) *
        mellin (fun x ↦ ↑(aT SmoothingF ε x)) (↑σ₁ + ↑t * I) *
        ↑X ^ (↑σ₁ + ↑t * I)
  let g t:= CriemannZeta * CM * Real.log |t| ^ n₂ / (ε * ‖↑σ₁ + ↑t * I‖ ^ 2) * X ^ σ₁
  have bound_integral:∀ t ∈ Ioo (-T) (-3),‖f t‖ ≤ g t:= by
    intro t ht
    unfold f
    have:‖(-(deriv riemannZeta) (↑σ₁ + ↑t * I) / riemannZeta (↑σ₁ + ↑t * I)) *
            mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑σ₁ + ↑t * I) *
            ↑X ^ (↑σ₁ + ↑t * I)‖ ≤ ‖(deriv riemannZeta) (↑σ₁ + ↑t * I) / riemannZeta (↑σ₁ + ↑t * I)‖ *
            ‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑σ₁ + ↑t * I)‖ *
            ‖(↑(X:ℝ):ℂ) ^ (↑σ₁ + ↑t * I)‖:= by
      simp [norm_neg]
    have:‖(deriv riemannZeta) (↑σ₁ + ↑t * I) / riemannZeta (↑σ₁ + ↑t * I)‖ *
            ‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑σ₁ + ↑t * I)‖ *
            ‖(↑X:ℂ) ^ (↑σ₁ + ↑t * I)‖ ≤ (CriemannZeta * Real.log |t| ^ n₂) *
            (CM * (ε * ‖↑σ₁ + ↑t * I‖ ^ 2)⁻¹) * X ^ σ₁:= by
      have Xσ_bound:‖↑(X:ℂ) ^ (↑σ₁ + ↑t * I)‖ = X ^ σ₁:= by
        simp [norm_cpow_eq_rpow_re_of_pos Xpos]
      obtain ⟨ht_gt3,ht_ltT⟩:= t_bounds _ ht
      have logtgt1:1 < Real.log |t|:= bo ht_gt3.le
      have hriemannZeta:= logzetabnd t ⟨ht_gt3,ht_ltT⟩
      have hmellin:= MellinBound t
      rw[Xσ_bound]
      gcongr
    have:(CriemannZeta * Real.log |t| ^ n₂) * (CM * (ε * ‖↑σ₁ + ↑t * I‖ ^ 2)⁻¹) * X ^ σ₁ = g t:= by
      unfold g
      ring_nf
    linarith
  have int_with_f:
      ∫ (t:ℝ) in (-T)..(-3),
        -(deriv riemannZeta) (↑σ₁ + ↑t * I) / riemannZeta (↑σ₁ + ↑t * I) *
          mellin (fun x ↦ ↑(aT SmoothingF ε x)) (↑σ₁ + ↑t * I) *
          ↑X ^ (↑σ₁ + ↑t * I) =
      ∫ (t:ℝ) in (-T)..(-3),f t:= by
    simp only [f]
  rw[int_with_f]
  apply (norm_mul_le _ _).trans
  rw [Complex.norm_mul,Complex.norm_I,one_mul]
  have:‖1 / (2 * ↑π * I)‖ * ‖∫ (t:ℝ) in (-T)..(-3),f ↑t‖ ≤ ‖∫ (t:ℝ) in (-T)..(-3),f ↑t‖:= by
    apply mul_le_of_le_one_left
    · apply norm_nonneg
    · simp only [one_div,norm_inv]
      apply inv_le_one_of_one_le₀
      simp only [Complex.norm_mul,Complex.norm_ofNat,norm_real,norm_eq_abs,pi_nonneg,
        abs_of_nonneg,norm_I,mul_one]
      apply one_le_mul_of_one_le_of_one_le one_le_two
      exact le_trans (by norm_num) pi_gt_three.le
  apply le_trans this
  apply le_trans (intervalIntegral.norm_integral_le_integral_norm Tgt3'.le)
  have ne_zero_of_mem_uIcc (x) (hx:x ∈ uIcc (-T) (-3)):x ≠ 0:= by
    rintro rfl
    norm_num [mem_uIcc] at hx
    linarith
  have cont1:ContinuousOn (fun t ↦ Real.log |t| ^ n₂) (uIcc (-T) (-3)):= by
    exact ContinuousOn.rpow (ContinuousOn.log continuous_abs.continuousOn (fun x hx ↦ abs_ne_zero.mpr (ne_zero_of_mem_uIcc x hx))) continuousOn_const (fun _ _ ↦ Or.inr n₂_pos)
  have g_cont:ContinuousOn g (uIcc (-T) (-3)):= by
    unfold g
    refine .mul ?_ continuousOn_const
    refine ContinuousOn.div ?_ ?_ ?_
    · exact continuousOn_const.mul cont1
    · fun_prop
    · intro x hx
      apply mul_ne_zero εgt0.ne'
      have:0 < σ₁ ^ 2 + x ^ 2:= add_pos_of_pos_of_nonneg (sq_pos_of_pos σ₁pos) (sq_nonneg x)
      simp only [Complex.sq_norm,normSq_add_mul_I,ne_eq,this.ne',not_false_eq_true]
  have int_normf_le_int_g:∫ (t:ℝ) in (-T)..(-3),‖f ↑t‖
                        ≤ ∫ (t:ℝ) in (-T)..(-3),g ↑t:= by
    by_cases h_int:IntervalIntegrable (fun t:ℝ ↦ ‖f t‖) volume (-T) (-3)
    · exact intervalIntegral.integral_mono_on_of_le_Ioo
        Tgt3'.le h_int g_cont.intervalIntegrable bound_integral
    · rw [intervalIntegral.integral_undef h_int]
      apply intervalIntegral.integral_nonneg Tgt3'.le
      intro t ht
      unfold g
      have:= logt2gt1_bounds t ht
      positivity
  apply le_trans int_normf_le_int_g
  unfold g
  simp only [σ₁]
  have:X ^ (1 - A / Real.log T ^ n₁) = X * X ^ (- A / Real.log T ^ n₁):= by
    rw [sub_eq_add_neg,Real.rpow_add Xpos,Real.rpow_one,neg_div]
  rw[this]
  have Bound_of_log_int:∫ (t:ℝ) in (-T)..(-3),Real.log |t| ^ n₂ / (ε * ‖↑σ₁ + ↑t * I‖ ^ 2) ≤ Cint / ε:= by
    have:∫ (t:ℝ) in (-T)..(-3),Real.log |t| ^ n₂ / (ε * ‖↑σ₁ + ↑t * I‖ ^ 2)
        = (1 / ε) * ∫ t in (-T)..(-3),Real.log |t| ^ n₂ / ‖↑σ₁ + ↑t * I‖ ^ 2:= by
      rw [← intervalIntegral.integral_const_mul]
      congr with t
      field_simp [εgt0]
    rw[this]
    have bound:∫ t in (-T)..(-3),Real.log |t| ^ n₂ / ‖↑σ₁ + ↑t * I‖ ^ 2 ≤ Cint:= by
      simp_rw [Complex.sq_norm,normSq_add_mul_I]
      have:∫ t in (-T)..(-3),Real.log |t| ^ n₂ / (σ₁ ^ 2 + t ^ 2)
            ≤ ∫ t in (-T)..(-3),Real.log |t| ^ n₂ / t ^ 2:= by
        refine intervalIntegral.integral_mono_on_of_le_Ioo Tgt3'.le ?_ ?_ ?_
        · have cont:ContinuousOn (fun t ↦ Real.log |t| ^ n₂ / (σ₁ ^ 2 + t ^ 2)) (Set.uIcc (-T) (-3)):= by
            refine ContinuousOn.div cont1 ?_ ?_
            · refine ContinuousOn.add ?_ ?_
              · exact continuousOn_const
              · refine ContinuousOn.pow ?_ 2
                exact continuousOn_id' _
            · intro t ht
              have h1:0 < t ^ 2:= pow_two_pos_of_ne_zero (ne_zero_of_mem_uIcc t ht)
              have h2:0 < σ₁ ^ 2:= sq_pos_of_pos σ₁pos
              exact (add_pos_of_pos_of_nonneg h2 h1.le).ne'
          apply cont.intervalIntegrable
        · have cont:ContinuousOn (fun t ↦ Real.log |t| ^ n₂ / t ^ 2) (Set.uIcc (-T) (-3)):= by
            refine ContinuousOn.div cont1 ?_ ?_
            · refine ContinuousOn.pow ?_ 2
              exact continuousOn_id' _
            · intro t ht
              exact pow_ne_zero 2 (ne_zero_of_mem_uIcc t ht)
          apply cont.intervalIntegrable
        · intro x hx
          exact quotient_bound x hx
      apply le_trans this
      rw [← intervalIntegral.integral_comp_neg]
      simp only [abs_neg,log_abs,even_two,Even.neg_pow]
      rw [intervalIntegral.integral_of_le Tgt3.le,MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact (Cinthyp T Tgt3).le
    rw [mul_comm,
      ← mul_div_assoc,mul_one]
    exact (div_le_div_iff_of_pos_right εgt0).mpr bound
  have factor_out_constants:
  ∫ (t:ℝ) in (-T)..(-3),CriemannZeta * CM * Real.log |t| ^ n₂ / (ε * ‖↑σ₁ + ↑t * I‖ ^ 2) * (X * X ^ (-A / Real.log T ^ n₁))
  = CriemannZeta * CM * (X * X ^ (-A / Real.log T ^ n₁)) * ∫ (t:ℝ) in (-T)..(-3),Real.log |t| ^ n₂ / (ε * ‖↑σ₁ + ↑t * I‖ ^ 2):= by
     rw [mul_assoc,← mul_assoc (CriemannZeta * CM),← mul_assoc]
     field_simp
     simp only [log_abs]
     rw [← intervalIntegral.integral_const_mul]
     apply intervalIntegral.integral_congr
     intro t ht
     ring_nf
  rw [factor_out_constants]
  have:CriemannZeta * CM * (X * X ^ (-A / Real.log T ^ n₁)) * ∫ (t:ℝ) in (-T)..(-3),Real.log |t| ^ n₂ / (ε * ‖↑σ₁ + ↑t * I‖ ^ 2)
        ≤ CriemannZeta * CM * ((X:ℝ) * X ^ (-A / Real.log T ^ n₁)) * (Cint / ε):= by
    apply mul_le_mul_of_nonneg_left
    · exact Bound_of_log_int
    · positivity
  apply le_trans this
  ring_nf
  field_simp
  rfl
lemma zW {SmoothingF:ℝ → ℝ} {ε X T σ₁:ℝ} (Xpos:0 < X):
    I₇ SmoothingF ε T X σ₁ = conj (I₃ SmoothingF ε T X σ₁):= by
  unfold I₃ I₇
  simp only [map_mul,map_div₀,conj_I,conj_ofReal,conj_ofNat,map_one]
  rw [neg_mul,mul_neg,← neg_mul]
  congr
  · ring
  · rw [← intervalIntegral_conj,← intervalIntegral.integral_comp_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only
    rw [← cU Xpos]
    simp
def xB (n:ℝ) (SmoothingF:ℝ → ℝ) (A:ℝ):Prop:= ∃ (C:ℝ) (_:0 < C),
    ∀ (X:ℝ) (_:3 < X)
      {ε:ℝ} (_:0 < ε) (_:ε < 1)
      {T:ℝ} (_:3 < T),
      let σ₁:ℝ:= 1 - A / (Real.log T) ^ n
      ‖I₇ SmoothingF ε T X σ₁‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε
theorem y9 {SmoothingF:ℝ → ℝ}
    (suppSmoothingF:Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF:ContDiff ℝ 1 SmoothingF)
    {n₁ n₂:ℝ} (n₁_pos:0 < n₁) (n₂_pos:0 < n₂) {A CriemannZeta:ℝ} (hCriemannZeta:eV n₁ n₂ A CriemannZeta) (Cζpos:0 < CriemannZeta) (hA:A ∈ Ioc 0 (1 / 2)):
    xB n₁ SmoothingF A:= by
  obtain ⟨C,Cpos,bound⟩:= xP suppSmoothingF ContDiffSmoothingF n₁_pos n₂_pos hCriemannZeta Cζpos hA
  refine ⟨C,Cpos,fun X X_gt ε εpos ε_lt_one T T_gt ↦ ?_⟩
  specialize bound X X_gt εpos ε_lt_one T_gt
  intro σ₁
  rwa [zW (by linarith),norm_conj]
def uU (n:ℝ) (SmoothingF:ℝ → ℝ) (A σ₂:ℝ):Prop:= ∃ (C:ℝ) (_:0 ≤ C) (Tlb:ℝ) (_:3 < Tlb),
    ∀ (X:ℝ) (_:3 < X)
    {ε:ℝ} (_:0 < ε) (_:ε < 1)
    {T:ℝ} (_:Tlb < T),
    let σ₁:ℝ:= 1 - A / (Real.log T) ^ n
    ‖I₄ SmoothingF ε X σ₁ σ₂‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε
lemma xO {SmoothingF:ℝ → ℝ}
    (suppSmoothingF:Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF:ContDiff ℝ 1 SmoothingF)
    {σ₂:ℝ} (h_logDeriv_holo:fb σ₂) (hσ₂:σ₂ ∈ Ioo 0 1)
    {n:ℝ} (n_pos:n > 0) {A:ℝ} (hA:A ∈ Ioc 0 (1 / 2)):
    uU n SmoothingF A σ₂:= by
  have reOne:re 1 = 1:= rfl
  have imOne:im 1 = 0:= rfl
  have reThree:re 3 = 3:= rfl
  have imThree:im 3 = 0:= rfl
  unfold uU I₄ ag
  let S:Set ℝ:= (fun (t:ℝ) ↦ ↑‖-(deriv riemannZeta) (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I) / riemannZeta (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I)‖₊) '' Icc 0 1
  let C':ℝ:= sSup S
  have bddAboveS:BddAbove S:= by
    refine IsCompact.bddAbove ?_
    unfold S
    refine IsCompact.image_of_continuousOn ?_ ?_
    · exact isCompact_Icc
    · refine ContinuousOn.norm ?_
      have:(fun (t:ℝ) ↦ -(deriv riemannZeta) (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I) / riemannZeta (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I)) =
        (fun (t:ℝ) ↦ -((deriv riemannZeta) (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I) / riemannZeta (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I))):= by
        apply funext
        intro x
        apply neg_div
      rw[this]
      refine ContinuousOn.neg ?_
      have:(fun (t:ℝ) ↦ (deriv riemannZeta) (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I) / riemannZeta (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I)) =
        (((deriv riemannZeta) / riemannZeta) ∘ (fun (t:ℝ) ↦ (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I))):= rfl
      rw[this]
      apply h_logDeriv_holo.continuousOn.comp' (by fun_prop)
      unfold MapsTo
      intro x xInIcc
      simp only [neg_le_self_iff,Nat.ofNat_nonneg,uIcc_of_le,Set.mem_sdiff,mem_singleton_iff]
      have:¬↑σ₂ + ↑x * (1 - ↑σ₂) - 3 * I = 1:= by
        by_contra h
        rw[Complex.ext_iff,sub_re,add_re,sub_im,add_im] at h
        repeat rw[mul_im] at h
        repeat rw[mul_re] at h
        rw[sub_im,sub_re,reOne,imOne,reThree,imThree,I_im,I_re] at h
        repeat rw[ofReal_re] at h
        repeat rw[ofReal_im] at h
        ring_nf at h
        obtain ⟨_,ripGoal⟩:= h
        linarith
      refine ⟨?_,this⟩
      rw [mem_reProdIm]
      simp only [sub_re,add_re,ofReal_re,mul_re,one_re,ofReal_im,sub_im,one_im,sub_self,
        mul_zero,sub_zero,re_ofNat,I_re,im_ofNat,I_im,mul_one,add_im,mul_im,zero_mul,
        add_zero,zero_sub,mem_Icc,le_refl,neg_le_self_iff,Nat.ofNat_nonneg,and_self,and_true]
      rw [Set.uIcc_of_le]
      · rw [mem_Icc]
        constructor
        · simp only [le_add_iff_nonneg_right]
          apply mul_nonneg
          · exact xInIcc.1
          · linarith [hσ₂.2]
        · have:σ₂ + x * (1 - σ₂) = σ₂ * (1 - x) + x:= by ring
          rw [this]
          clear this
          have:(2:ℝ) = 1 * 1 + 1:= by norm_num
          rw [this]
          clear this
          gcongr
          · linarith [xInIcc.2]
          · exact hσ₂.2.le
          · linarith [xInIcc.1]
          · exact xInIcc.2
      · linarith [hσ₂.2]
  have CPrimeNonneg:0 ≤ C':= by
    apply Real.sSup_nonneg
    intro x x_in_S
    obtain ⟨t,ht,rfl⟩:= x_in_S
    exact NNReal.coe_nonneg _
  obtain ⟨D,Dpos,MellinSmooth1bBound⟩:= fT ContDiffSmoothingF suppSmoothingF
  let C:ℝ:= C' * D / sInf ((fun t => ‖ σ₂ + (t:ℝ) * (1 - σ₂) - 3 * I ‖₊ ^ 2) '' Set.Icc 0 1)
  use C
  have sInfPos:0 < sInf ((fun (t:ℝ) ↦ ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊ ^ 2) '' Icc 0 1):= by
    refine (IsCompact.lt_sInf_iff_of_continuous ?_ ?_ ?_ 0).mpr ?_
    · exact isCompact_Icc
    · exact Nonempty.of_subtype
    · have:(fun (t:ℝ) ↦ ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊ ^ 2) =
        (fun (t:ℝ) ↦ ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊ * ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊):= by
        apply funext
        intro x
        rw[pow_two]
      rw[this]
      have:ContinuousOn (fun (t:ℝ) ↦ ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊) (Icc 0 1):= by
        refine ContinuousOn.nnnorm ?_
        refine ContinuousOn.sub ?_ (by exact continuousOn_const)
        refine ContinuousOn.add (by exact continuousOn_const) ?_
        exact ContinuousOn.mul (by exact Complex.continuous_ofReal.continuousOn) (by exact continuousOn_const)
      exact ContinuousOn.mul (by exact this) (by exact this)
    · intro x xLoc
      apply pow_pos
      have temp:|(↑σ₂ + ↑x * (1 - ↑σ₂) - 3 * I).im| ≤
        ‖↑σ₂ + ↑x * (1 - ↑σ₂) - 3 * I‖₊:= by apply Complex.abs_im_le_norm
      rw[sub_im,add_im,mul_im,mul_im,I_re,I_im,sub_im,sub_re] at temp
      repeat rw[ofReal_re] at temp
      repeat rw[ofReal_im] at temp
      rw[reThree,imOne] at temp
      ring_nf at temp ⊢
      rw[(by ring:σ₂ - σ₂ * x + x - I * 3 = σ₂ - σ₂ * x + (x - I * 3))] at temp ⊢
      rw[abs_of_neg,neg_neg] at temp
      · have:(3:NNReal) ≤ ‖↑σ₂ - ↑σ₂ * ↑x + (↑x - I * 3)‖₊:= temp
        positivity
      · rw[neg_lt_zero]
        norm_num
  have CNonneg:0 ≤ C:= by
    unfold C
    apply mul_nonneg
    · exact mul_nonneg (by exact CPrimeNonneg) (by exact Dpos.le)
    · rw[inv_nonneg]
      norm_cast
      convert sInfPos.le using 5
      norm_cast
  use CNonneg
  let Tlb:ℝ:= max 4 (max (rexp (A ^ (n:ℝ)⁻¹)) (rexp ((A / (1 - σ₂)) ^ (n:ℝ)⁻¹)))
  use Tlb
  have:3 < Tlb:= by
    unfold Tlb
    rw[lt_max_iff]
    refine Or.inl ?_
    norm_num
  use this
  intro X X_gt_three ε ε_pos ε_lt_one T T_gt_Tlb σ₁
  have σ₂_le_σ₁:σ₂ ≤ σ₁:= by
    have logTlb_pos:0 < Real.log Tlb:= by
      rw[← Real.log_one]
      exact log_lt_log (by norm_num) (by linarith)
    have logTlb_nonneg:0 ≤ Real.log Tlb:= le_of_lt (by exact logTlb_pos)
    have expr_nonneg:0 ≤ A / (1 - σ₂):= by
      apply div_nonneg
      · linarith [hA.1]
      · rw[sub_nonneg]
        exact le_of_lt hσ₂.2
    have temp:σ₂ ≤ 1 - A / Real.log Tlb ^ n:= by
      have:rexp ((A / (1 - σ₂)) ^ (n:ℝ)⁻¹) ≤ Tlb:= by
        unfold Tlb
        nth_rewrite 2 [max_comm]
        rw[max_left_comm]
        apply le_max_of_le_left (by rfl)
      rw[← Real.le_log_iff_exp_le] at this
      · have h1:0 ≤ (A / (1 - σ₂)) ^ (n:ℝ)⁻¹:= by apply Real.rpow_nonneg (by exact expr_nonneg)
        rw[← Real.rpow_le_rpow_iff h1 logTlb_nonneg n_pos] at this
        have h:((A / (1 - σ₂)) ^ (n:ℝ)⁻¹) ^ (n:ℝ) = A / (1 - σ₂):= by
          apply rpow_inv_rpow (by exact expr_nonneg)
          exact Ne.symm (Std.ne_of_lt n_pos)
        rw[h,div_le_iff₀,mul_comm,← div_le_iff₀] at this
        · linarith
        · exact rpow_pos_of_pos (by exact logTlb_pos) _
        · rw[sub_pos]
          exact hσ₂.2
      · positivity
    have:1 - A / Real.log Tlb ^ n ≤ 1 - A / Real.log T ^ n:= by
      apply sub_le_sub (by rfl)
      apply div_le_div₀
      · exact le_of_lt (by exact hA.1)
      · rfl
      · apply Real.rpow_pos_of_pos
        apply Real.log_pos
        linarith
      · exact Real.rpow_le_rpow logTlb_nonneg (log_le_log (by linarith) T_gt_Tlb.le) n_pos.le
    exact le_trans temp this
  have minσ₂σ₁:min σ₂ σ₁ = σ₂:= min_eq_left (by exact σ₂_le_σ₁)
  have maxσ₂σ₁:max σ₂ σ₁ = σ₁:= max_eq_right (by exact σ₂_le_σ₁)
  have σ₁_lt_one:σ₁ < 1:= by
    rw[← sub_zero 1]
    unfold σ₁
    apply sub_lt_sub_left
    apply div_pos (by exact hA.1)
    apply Real.rpow_pos_of_pos
    rw[← Real.log_one]
    exact log_lt_log (by norm_num) (by linarith)
  rw[norm_mul,← one_mul C]
  have:1 * C * X * X ^ (-A / Real.log T ^ n) / ε = 1 * (C * X * X ^ (-A / Real.log T ^ n) / ε):= by ring
  rw[this]
  apply mul_le_mul
  · rw[norm_div,norm_one]
    repeat rw[norm_mul]
    rw[Complex.norm_two,Complex.norm_real,Real.norm_of_nonneg pi_nonneg,Complex.norm_I,mul_one]
    have:1 / (2 * π) < 1 / 6:= by
      rw[_root_.one_div_lt_one_div]
      · refine (div_lt_iff₀' ?_).mp ?_
        · norm_num
        ring_nf
        refine gt_iff_lt.mpr ?_
        exact Real.pi_gt_three
      · positivity
      · norm_num
    exact le_of_lt (lt_trans this (by norm_num))
  · let f:ℝ → ℂ:= fun σ ↦ (-(deriv riemannZeta) (↑σ - 3 * I) / riemannZeta (↑σ - 3 * I) * mellin (fun x ↦ ↑(aT SmoothingF ε x)) (↑σ - 3 * I) * ↑X ^ (↑σ - 3 * I))
    have temp:‖∫ (σ:ℝ) in σ₂..σ₁,-(deriv riemannZeta) (↑σ - 3 * I) / riemannZeta (↑σ - 3 * I) * mellin (fun x ↦ ↑(aT SmoothingF ε x)) (↑σ - 3 * I) * ↑X ^ (↑σ - 3 * I)‖ ≤
      C * X * X ^ (-A / Real.log T ^ n) / ε * |σ₁ - σ₂|:= by
      have:∀ x ∈ Set.uIoc σ₂ σ₁,‖f x‖ ≤ C * X * X ^ (-A / Real.log T ^ n) / ε:= by
        intro x xInIoc
        let t:ℝ:= (x - σ₂) / (1 - σ₂)
        have tInIcc:t ∈ Icc 0 1:= by
          unfold t
          constructor
          · apply div_nonneg
            · rw[sub_nonneg]
              unfold uIoc at xInIoc
              rw[minσ₂σ₁] at xInIoc
              exact le_of_lt (by exact xInIoc.1)
            · rw[sub_nonneg]
              apply le_of_lt (by exact hσ₂.2)
          · rw[div_le_one]
            · refine sub_le_sub ?_ (by rfl)
              unfold uIoc at xInIoc
              rw[maxσ₂σ₁] at xInIoc
              apply le_trans xInIoc.2
              exact le_of_lt (by exact σ₁_lt_one)
            · rw[sub_pos]
              exact hσ₂.2
        have tExpr:(↑σ₂ + t * (1 - ↑σ₂) - 3 * I) = (↑x - 3 * I):= by
          unfold t
          simp only [ofReal_div,ofReal_sub,ofReal_one,sub_left_inj]
          rw[div_mul_comm,div_self]
          · simp only [one_mul,add_sub_cancel]
          · refine sub_ne_zero_of_ne ?_
            apply Ne.symm
            rw[Complex.ofReal_ne_one]
            exact ne_of_lt (by exact hσ₂.2)
        unfold f
        simp only [Complex.norm_mul]
        have:C * X * X ^ (-A / Real.log T ^ n) / ε =
          (C / ε) * (X * X ^ (-A / Real.log T ^ n)):= by ring
        rw[this]
        have temp:‖-(deriv riemannZeta) (↑x - 3 * I) / riemannZeta (↑x - 3 * I)‖ * ‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑x - 3 * I)‖ ≤
          C / ε:= by
          unfold C
          rw[div_div]
          nth_rewrite 2 [div_eq_mul_inv]
          have temp:‖-(deriv riemannZeta) (↑x - 3 * I) / riemannZeta (↑x - 3 * I)‖ ≤ C':= by
            unfold C'
            have:‖-(deriv riemannZeta) (↑x - 3 * I) / riemannZeta (↑x - 3 * I)‖ ∈
              (fun (t:ℝ) ↦ ↑‖-(deriv riemannZeta) (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I) / riemannZeta (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I)‖₊) '' Icc 0 1:= by
              rw[Set.mem_image]
              use t
              constructor
              · exact tInIcc
              · rw[tExpr]
                rfl
            exact le_csSup (by exact bddAboveS) (by exact this)
          have:‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑x - 3 * I)‖ ≤
            D * ((sInf ((fun (t:ℝ) ↦ ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊ ^ 2) '' Icc 0 1)) * ε)⁻¹:= by
            nth_rewrite 3 [mul_comm]
            let s:ℂ:= x - 3 * I
            have:mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑x - 3 * I) =
              mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) s:= rfl
            rw[this]
            have temp:σ₂ ≤ s.re:= by
              unfold s
              rw[sub_re,mul_re,I_re,I_im,reThree,imThree,ofReal_re]
              ring_nf
              apply le_of_lt
              unfold uIoc at xInIoc
              rw[minσ₂σ₁] at xInIoc
              exact xInIoc.1
            have:s.re ≤ 2:= by
              unfold s
              rw[sub_re,mul_re,I_re,I_im,reThree,imThree,ofReal_re]
              ring_nf
              have:x < 1:= by
                unfold uIoc at xInIoc
                rw[maxσ₂σ₁] at xInIoc
                exact lt_of_le_of_lt xInIoc.2 σ₁_lt_one
              linarith
            have temp:‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) s‖ ≤ D * (ε * ‖s‖ ^ 2)⁻¹:= by
              exact MellinSmooth1bBound σ₂ hσ₂.1 s temp this ε ε_pos ε_lt_one
            have:D * (ε * ‖s‖ ^ 2)⁻¹ ≤ D * (ε * ↑(sInf ((fun (t:ℝ) ↦ ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊ ^ 2) '' Icc 0 1)))⁻¹:= by
              refine mul_le_mul (by rfl) ?_ ?_ (by exact le_of_lt (by exact Dpos))
              · rw[inv_le_inv₀]
                · apply mul_le_mul (by rfl)
                  · rw[NNReal.coe_sInf]
                    apply csInf_le
                    · apply NNReal.bddBelow_coe
                    · unfold s
                      rw[Set.mem_image]
                      let xNorm:NNReal:= ‖x - 3 * I‖₊ ^ 2
                      use xNorm
                      constructor
                      · rw[Set.mem_image]
                        use t
                        exact ⟨tInIcc,by rw[tExpr]⟩
                      · rfl
                  · exact le_of_lt (by exact sInfPos)
                  · exact le_of_lt (by exact ε_pos)
                · apply mul_pos (ε_pos)
                  refine sq_pos_of_pos ?_
                  refine norm_pos_iff.mpr ?_
                  refine ne_zero_of_re_pos ?_
                  unfold s
                  rw[sub_re,mul_re,I_re,I_im,reThree,imThree,ofReal_re]
                  ring_nf
                  unfold uIoc at xInIoc
                  rw[minσ₂σ₁] at xInIoc
                  exact lt_trans hσ₂.1 xInIoc.1
                · exact mul_pos (ε_pos) (sInfPos)
              · rw[inv_nonneg]
                apply mul_nonneg (by exact le_of_lt (by exact ε_pos))
                exact sq_nonneg ‖s‖
            exact le_trans temp this
          rw[mul_assoc]
          apply mul_le_mul (by exact temp) (by exact this)
          · have this:0 ≤ |(mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑x - 3 * I)).re|:= by
              apply abs_nonneg
            exact le_trans this (by refine Complex.abs_re_le_norm ?_)
          · exact CPrimeNonneg
        have:‖(X:ℂ) ^ (↑x - 3 * I)‖ ≤
          X * X ^ (-A / Real.log T ^ n):= by
          nth_rewrite 2 [← Real.rpow_one X]
          rw[← Real.rpow_add]
          · rw[Complex.norm_cpow_of_ne_zero]
            · rw[sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,reThree,imThree]
              ring_nf
              rw[Complex.norm_of_nonneg]
              · rw[Complex.arg_ofReal_of_nonneg]
                · rw[zero_mul,neg_zero,Real.exp_zero]
                  simp only [inv_one,mul_one]
                  refine rpow_le_rpow_of_exponent_le ?_ ?_
                  · linarith
                  · unfold uIoc at xInIoc
                    rw[maxσ₂σ₁] at xInIoc
                    unfold σ₁ at xInIoc
                    ring_nf at xInIoc
                    exact xInIoc.2
                · positivity
              · positivity
            · refine ne_zero_of_re_pos ?_
              rw[ofReal_re]
              positivity
          · positivity
        apply mul_le_mul
        · exact temp
        · exact this
        · rw[Complex.norm_cpow_eq_rpow_re_of_pos]
          · rw[sub_re,mul_re,ofReal_re,I_re,I_im,reThree,imThree]
            ring_nf
            apply Real.rpow_nonneg
            positivity
          · positivity
        · exact div_nonneg CNonneg (le_of_lt ε_pos)
      exact intervalIntegral.norm_integral_le_of_norm_le_const this
    have:C * X * X ^ (-A / Real.log T ^ n) / ε * |σ₁ - σ₂| ≤
      C * X * X ^ (-A / Real.log T ^ n) / ε:= by
      have:|σ₁ - σ₂| ≤ 1:= by
        rw[abs_of_nonneg]
        · rw[← sub_zero 1]
          exact sub_le_sub σ₁_lt_one.le hσ₂.1.le
        · rw[sub_nonneg]
          exact σ₂_le_σ₁
      bound
    exact le_trans temp this
  · simp only [norm_nonneg]
  norm_num
lemma zX {SmoothingF:ℝ → ℝ} {ε X σ₁ σ₂:ℝ} (Xpos:0 < X):
    I₆ SmoothingF ε X σ₁ σ₂ = -conj (I₄ SmoothingF ε X σ₁ σ₂):= by
  unfold I₆ I₄
  simp only [map_mul,map_div₀,conj_ofReal,conj_I,map_one,conj_ofNat]
  rw [← neg_mul]
  congr
  · ring
  · rw [← intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro σ hσ
    simp only
    rw[← cU Xpos]
    simp [conj_ofNat]
def xC (n:ℝ) (SmoothingF:ℝ → ℝ) (A σ₂:ℝ):Prop:= ∃ (C:ℝ) (_:0 ≤ C) (Tlb:ℝ) (_:3 < Tlb),
    ∀ (X:ℝ) (_:3 < X)
    {ε:ℝ} (_:0 < ε) (_:ε < 1)
    {T:ℝ} (_:Tlb < T),
    let σ₁:ℝ:= 1 - A / (Real.log T) ^ n
    ‖I₆ SmoothingF ε X σ₁ σ₂‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε
lemma za {SmoothingF:ℝ → ℝ}
    (suppSmoothingF:Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF:ContDiff ℝ 1 SmoothingF)
    {σ₂:ℝ} (h_logDeriv_holo:fb σ₂) (hσ₂:σ₂ ∈ Ioo 0 1)
    {n:ℝ} (n_pos:0 < n) {A:ℝ} (hA:A ∈ Ioc 0 (1 / 2)):
    xC n SmoothingF A σ₂:= by
  obtain ⟨C,Cpos,Tlb,Tlb_gt,bound⟩:= xO suppSmoothingF ContDiffSmoothingF h_logDeriv_holo hσ₂ n_pos hA
  refine ⟨C,Cpos,Tlb,Tlb_gt,fun X X_gt ε εpos ε_lt_one T T_gt ↦ ?_⟩
  specialize bound X X_gt εpos ε_lt_one T_gt
  intro σ₁
  rwa [zX (by linarith),norm_neg,norm_conj]
def uT (SmoothingF:ℝ → ℝ) (σ₂:ℝ):Prop:= ∃ (C:ℝ) (_:0 < C),
    ∀ (X:ℝ) (_:3 < X) {ε:ℝ} (_:0 < ε) (_:ε < 1),
    ‖I₅ SmoothingF ε X σ₂‖ ≤ C * X ^ σ₂ / ε
lemma zK {SmoothingF:ℝ → ℝ}
    (suppSmoothingF:Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF:ContDiff ℝ 1 SmoothingF)
    {σ₂:ℝ} (h_logDeriv_holo:fb σ₂) (hσ₂:σ₂ ∈ Ioo 0 1):
    uT SmoothingF σ₂:= by
  unfold fb ax at h_logDeriv_holo
  let zeta'_zeta_on_line:= fun (t:ℝ) ↦ (deriv riemannZeta) (σ₂ + t * I) / riemannZeta (σ₂ + t * I)
  have subst:{σ₂} ×ℂ uIcc (-3) 3 ⊆ (uIcc σ₂ 2 ×ℂ uIcc (-3) 3) \ {1}:= by
    simp! only [neg_le_self_iff,Nat.ofNat_nonneg,uIcc_of_le]
    simp_all only [one_div,support_subset_iff,ne_eq,mem_Icc,neg_le_self_iff,
      Nat.ofNat_nonneg,uIcc_of_le]
    intro z hyp_z
    simp only [mem_reProdIm,mem_singleton_iff,mem_Icc] at hyp_z
    simp only [Set.mem_sdiff,mem_reProdIm,mem_Icc,mem_singleton_iff]
    constructor
    · constructor
      · rw [hyp_z.1]
        apply left_mem_uIcc
      · exact hyp_z.2
    · push Not
      by_contra h
      rw [h] at hyp_z
      simp only [one_re,one_im,Left.neg_nonpos_iff,Nat.ofNat_nonneg,and_self,and_true] at hyp_z
      linarith [hσ₂.2]
  have zeta'_zeta_cont:= (h_logDeriv_holo.mono subst).continuousOn
  have is_compact':IsCompact ({σ₂} ×ℂ uIcc (-3) 3):= by
    refine IsCompact.reProdIm ?_ ?_
    · exact isCompact_singleton
    · exact isCompact_uIcc
  let ⟨zeta_bound,zeta_prop⟩:=
    IsCompact.exists_bound_of_continuousOn (is_compact') zeta'_zeta_cont
  let ⟨M,⟨M_is_pos,M_bounds_mellin_hard⟩⟩:=
    fT ContDiffSmoothingF suppSmoothingF
  clear is_compact' zeta'_zeta_cont subst zeta'_zeta_on_line h_logDeriv_holo
  unfold uT I₅ ag
  let mellin_prop:∀ (t ε:ℝ),
  0 < ε → ε < 1 → ‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑σ₂ + ↑t * I)‖ ≤ M * (ε * ‖↑σ₂ + ↑t * I‖ ^ 2)⁻¹:=
    fun (t:ℝ) ↦ (M_bounds_mellin_hard σ₂ (by linarith[hσ₂.1]) (σ₂ + t * I) (by simp only [add_re,
      ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,add_zero,le_refl]) (by simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,add_zero];linarith[hσ₂.2]))
  simp only [mul_inv_rev] at mellin_prop
  let Const:= 1 + (σ₂^2)⁻¹ * (abs zeta_bound) * M
  let C:= |π|⁻¹ * 2⁻¹ * 6 * Const
  use C
  have C_pos:0 < C:= by positivity
  use C_pos
  clear C_pos
  intros X X_gt ε ε_pos ε_lt_one
  have mellin_bound:= fun (t:ℝ) ↦ mellin_prop t ε ε_pos ε_lt_one
  have U:0 < σ₂^2:= by
    exact sq_pos_of_pos (by linarith[hσ₂.1])
  have easy_bound:∀(t:ℝ),(‖↑σ₂ + ↑t * I‖^2)⁻¹ ≤ (σ₂^2)⁻¹:=
    by
      intro t
      rw [inv_le_inv₀]
      · rw [Complex.sq_norm,Complex.normSq_apply]
        simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,
          add_zero,add_im,mul_im,zero_add]
        ring_nf
        simp only [le_add_iff_nonneg_right]
        exact zpow_two_nonneg t
      · rw [Complex.sq_norm,Complex.normSq_apply]
        simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,
          add_zero,add_im,mul_im,zero_add]
        ring_nf
        positivity
      positivity
  have T1:∀(t:ℝ),t ∈ uIoc (-3) (3:ℝ) → ‖-(deriv riemannZeta) (↑σ₂ + ↑t * I) / riemannZeta (↑σ₂ + ↑t * I) * mellin (fun x ↦ ↑(aT SmoothingF ε x)) (↑σ₂ + ↑t * I) *
          (↑X:ℂ) ^ (↑σ₂ + ↑t * I)‖ ≤ Const * ε⁻¹ * X ^ σ₂:= by
    intro t hyp_t
    have Z:= by
      calc
        ‖(-(deriv riemannZeta) (↑σ₂ + ↑t * I) / riemannZeta (↑σ₂ + ↑t * I)) * (mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑σ₂ + ↑t * I)) *
        (↑X:ℂ) ^ (↑σ₂ + ↑t * I)‖ = ‖-(deriv riemannZeta) (↑σ₂ + ↑t * I) / riemannZeta (↑σ₂ + ↑t * I)‖ * ‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑σ₂ + ↑t * I)‖ * ‖(↑X:ℂ) ^ (↑σ₂ + ↑t * I)‖:= by simp only [Complex.norm_mul,
          Complex.norm_div,norm_neg]
        _ ≤ ‖(deriv riemannZeta) (↑σ₂ + ↑t * I) / riemannZeta (↑σ₂ + ↑t * I)‖ * ‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑σ₂ + ↑t * I)‖ * ‖(↑X:ℂ) ^ (↑σ₂ + ↑t * I)‖:= by simp only [Complex.norm_div,
          norm_neg,le_refl]
        _ ≤ zeta_bound * ‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑σ₂ + ↑t * I)‖ * ‖(↑X:ℂ) ^ (↑σ₂ + ↑t * I)‖:=
          by
            have U:= zeta_prop (↑σ₂ + t * I) (by
                simp only [neg_le_self_iff,Nat.ofNat_nonneg,uIcc_of_le]
                simp only [mem_reProdIm,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,
                  mul_one,sub_self,add_zero,mem_singleton_iff,add_im,mul_im,zero_add,mem_Icc]
                constructor
                · trivial
                · refine mem_Icc.mp ?_
                  · refine mem_Icc_of_Ioc ?_
                    · have T:(-3:ℝ) ≤ 3:= by simp only [neg_le_self_iff,Nat.ofNat_nonneg]
                      rw [←Set.uIoc_of_le T]
                      exact hyp_t)
            simp only [Complex.norm_div] at U
            simp only [Complex.norm_div,ge_iff_le]
            linear_combination U * ‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑σ₂ + ↑t * I)‖ * ‖(↑X:ℂ) ^ (↑σ₂ + ↑t * I)‖
        _ ≤ abs zeta_bound * ‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑σ₂ + ↑t * I)‖ * ‖(↑X:ℂ) ^ (↑σ₂ + ↑t * I)‖:= by
          have U:zeta_bound ≤ abs zeta_bound:= by simp only [le_abs_self]
          linear_combination (U * ‖mellin (fun x ↦ (aT SmoothingF ε x:ℂ)) (↑σ₂ + ↑t * I)‖ * ‖(↑X:ℂ) ^ (↑σ₂ + ↑t * I)‖)
        _ ≤ abs zeta_bound * M * ((‖↑σ₂ + ↑t * I‖ ^ 2)⁻¹ * ε⁻¹) * ‖(↑X:ℂ) ^ (↑σ₂ + ↑t * I)‖:= by
          have U:= mellin_bound t
          linear_combination (abs zeta_bound) * U * ‖(↑X:ℂ) ^ (↑σ₂ + ↑t * I)‖
        _ ≤ abs zeta_bound * M * (σ₂^2)⁻¹ * ε⁻¹ * ‖(↑X:ℂ) ^ (↑σ₂ + ↑t * I)‖:= by
          linear_combination (abs zeta_bound * M * easy_bound t * ε⁻¹ * ‖(↑X:ℂ) ^ (↑σ₂ + ↑t * I)‖)
        _ = abs zeta_bound * M * (σ₂^2)⁻¹ * ε⁻¹ * X ^ (σ₂):= by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos]
          · simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,
              sub_self,add_zero]
          positivity
        _ ≤ Const * ε⁻¹ * X ^ σ₂:= by
          unfold Const
          ring_nf
          simp only [inv_pow,le_add_iff_nonneg_right,inv_pos,mul_nonneg_iff_of_pos_left,ε_pos]
          positivity
    exact Z
  simp only [one_div,mul_inv_rev,inv_I,neg_mul,norm_neg,Complex.norm_mul,norm_I,norm_inv,
    norm_real,norm_eq_abs,Complex.norm_ofNat,one_mul,ge_iff_le]
  have Z:=
    intervalIntegral.norm_integral_le_of_norm_le_const T1
  simp only [ge_iff_le]
  have S:|π|⁻¹ * 2⁻¹ * (Const * ε⁻¹ * X ^ σ₂ * |3 + 3|) = C * X ^ σ₂ / ε:= by
    unfold C
    ring_nf
  simp only [sub_neg_eq_add] at Z
  simp only [← S,ge_iff_le]
  linear_combination (|π|⁻¹ * 2⁻¹ * Z)
def dT (n₁ n₂:ℝ):Prop:= ∃ A C:ℝ,0 < C ∧ A ∈ Ioc 0 (1 / 2) ∧ eV n₁ n₂ A C
    ∧ ∀ (T:ℝ) (_:3 ≤ T),
    ax (fun (s:ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
    (((Icc ((1:ℝ) - A / Real.log T ^ n₁) 2) ×ℂ (Icc (-T) T)) \ {1})
lemma oU {n₁ n₂:ℝ}
  (LogDerivZetaBndUnif:ki n₁ n₂)
  (LogDerivZetaHolcLargeT:eR n₁):
  dT n₁ n₂:= by
  obtain ⟨A₁,A₁_in,C,C_pos,zeta_bnd⟩:= LogDerivZetaBndUnif
  obtain ⟨A₂,A₂_in,holo⟩:= LogDerivZetaHolcLargeT
  refine ⟨min A₁ A₂,C,C_pos,?_,?_,?_⟩
  · exact ⟨lt_min A₁_in.1 A₂_in.1,le_trans (min_le_left _ _) A₁_in.2⟩
  · intro σ T hT hσ
    apply zeta_bnd _ _ hT
    apply mem_Ici.mpr (le_trans _ hσ)
    gcongr
    · bound
    · apply min_le_left
  · intro T hT
    apply (holo _ hT).mono
    intro s hs
    simp only [Set.mem_sdiff,mem_singleton_iff,mem_reProdIm] at hs ⊢
    refine ⟨?_,hs.2⟩
    refine ⟨?_,hs.1.2⟩
    refine ⟨?_,hs.1.1.2⟩
    apply le_trans _ hs.1.1.1
    gcongr
    · bound
    · apply min_le_right
lemma pE:dT 9 9:= by
  exact oU t8 sS
lemma sr {ν:ℝ → ℝ} (diffν:ContDiff ℝ 1 ν)
    (suppν:ν.support ⊆ Icc (1 / 2) 2)
    (mass_one:∫ x in Ioi 0,ν x / x = 1):
    ∃ ε₀ c:ℝ,0 < ε₀ ∧ 0 < c ∧
    ∀ ε ∈ Ioo 0 ε₀,‖mellin (fun x ↦ (aT ν ε x:ℂ)) 1 - 1‖ ≤ c * ε:= by
  have:= sX diffν suppν mass_one
  rw [Asymptotics.isBigO_iff'] at this
  rcases this with ⟨c,cpos,hc⟩
  unfold Filter.Eventually at hc
  rw [mem_nhdsGT_iff_exists_Ioo_subset] at hc
  rcases hc with ⟨ε₀,ε₀pos,h⟩
  refine ⟨ε₀,c,ε₀pos,cpos,fun ε hε ↦ ?_⟩
  specialize h hε
  rw [mem_setOf_eq,id_eq,norm_of_nonneg hε.1.le] at h
  exact h
open Filter Topology
lemma y0 (c:ℝ) {B:ℝ} (B_le:B < 1):Tendsto
    (fun x ↦ x * Real.exp (-c * (Real.log x) ^ B)) atTop atTop:= by
  have coeff_to_zero {B:ℝ} (B_le:B < 1):
      Tendsto (fun x ↦ Real.log x ^ (B - 1)) atTop (𝓝 0):= by
    have B_minus_1_neg:B - 1 < 0:= by linarith
    rw [← Real.zero_rpow (ne_of_lt B_minus_1_neg),
      zero_rpow (ne_of_lt B_minus_1_neg)]
    have one_minus_B_pos:0 < 1 - B:= by linarith
    rw [show B - 1 = -(1 - B) by ring]
    have:∀ᶠ (x:ℝ) in atTop,Real.log x ^ (-(1 - B)) = (Real.log x ^ ((1 - B)))⁻¹:= by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      apply Real.rpow_neg
      exact Real.log_nonneg hx
    rw [tendsto_congr' this]
    apply tendsto_inv_atTop_zero.comp
    apply (tendsto_rpow_atTop one_minus_B_pos).comp
    exact tendsto_log_atTop
  have log_sub_log_pow_inf (c:ℝ) {B:ℝ} (B_le:B < 1):
      Tendsto (fun (x:ℝ) ↦ Real.log x - c * Real.log x ^ B) atTop atTop:= by
    have factor_form:∀ x > 1,Real.log x - c * Real.log x ^ B =
        Real.log x * (1 - c * Real.log x ^ (B - 1)):= by
      intro x hx
      ring_nf
      congr! 1
      rw [mul_assoc,mul_comm (Real.log x),mul_assoc]
      congr! 1
      have log_pos:0 < Real.log x:= Real.log_pos hx
      rw [(by simp:Real.log x ^ (-1 + B) * Real.log x =
        Real.log x ^ (-1 + B) * (Real.log x) ^ (1:ℝ))]
      rw [← Real.rpow_add log_pos]
      ring_nf
    have coeff_to_one:Tendsto (fun x ↦ 1 - c * Real.log x ^ (B - 1)) atTop (𝓝 1):= by
      specialize coeff_to_zero B_le
      apply Tendsto.const_mul c at coeff_to_zero
      convert (tendsto_const_nhds (x:= (1:ℝ)) (f:= (atTop:Filter ℝ))).sub coeff_to_zero
      ring
    have eventually_factored:∀ᶠ x in atTop,Real.log x - c * Real.log x ^ B =
    Real.log x * (1 - c * Real.log x ^ (B - 1)):= by
      filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      exact factor_form x hx
    rw [tendsto_congr' eventually_factored]
    apply Tendsto.atTop_mul_pos (by norm_num:(0:ℝ) < 1) tendsto_log_atTop coeff_to_one
  have x_εx_eq (c B:ℝ):∀ᶠ (x:ℝ) in atTop,x * rexp (-c * Real.log x ^ B) =
        rexp (Real.log x - c * Real.log x ^ B):= by
    filter_upwards [eventually_gt_atTop 0] with x hx_pos
    conv =>
      enter [1,1]
      rw [(Real.exp_log hx_pos).symm]
    rw [← Real.exp_add]
    ring_nf
  rw [tendsto_congr' (x_εx_eq c B)]
  exact tendsto_exp_atTop.comp (log_sub_log_pow_inf c B_le)
lemma xG {n₁ n₂:ℝ}
  (LogDerivZetaBoundedAndHolo:dT n₁ n₂)
  (n₁_pos:0 < n₁) (n₂_pos:0 < n₂):∃ c > 0,
  (ψ - id) =O[atTop]
    fun (x:ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1:ℝ) / (1 + n₁))):= by
  have ⟨ν,ContDiffν,ν_nonneg',ν_supp,ν_massOne'⟩:= xd
  have ContDiff1ν:ContDiff ℝ 1 ν:= by exact ContDiffν.of_le (by simp)
  have ν_nonneg:∀ x > 0,0 ≤ ν x:= fun x _ ↦ ν_nonneg' x
  have ν_massOne:∫ x in Ioi 0,ν x / x = 1:= by rwa [← integral_Ici_eq_integral_Ioi]
  obtain ⟨A,C_bnd,C_bnd_pos,A_in_Ioc,zeta_bnd,holo1⟩:= LogDerivZetaBoundedAndHolo
  obtain ⟨σ₂,σ₂InIoo,holo2⟩:= sR
  obtain ⟨c_close,c_close_pos,h_close⟩:= tk ContDiff1ν ν_supp ν_nonneg ν_massOne
  obtain ⟨ε_main,C_main,ε_main_pos,C_main_pos,h_main⟩:= sr ContDiff1ν ν_supp ν_massOne
  obtain ⟨c₁,c₁pos,hc₁⟩:= zj ν_supp ContDiff1ν ν_nonneg ν_massOne
  obtain ⟨c₂,c₂pos,hc₂⟩:= xQ ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₃,c₃pos,hc₃⟩:= xP ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₅,c₅pos,hc₅⟩:= zK ν_supp ContDiff1ν holo2 σ₂InIoo
  obtain ⟨c₇,c₇pos,hc₇⟩:= y9 ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₈,c₈pos,hc₈⟩:= y8 ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₉,c₉pos,hc₉⟩:= zJ ν_supp ContDiff1ν ν_nonneg ν_massOne
  obtain ⟨c₄,c₄pos,Tlb₄,Tlb₄bnd,hc₄⟩:= xO ν_supp ContDiff1ν holo2 σ₂InIoo n₁_pos A_in_Ioc
  obtain ⟨c₆,c₆pos,Tlb₆,Tlb₆bnd,hc₆⟩:= za ν_supp ContDiff1ν holo2 σ₂InIoo n₁_pos A_in_Ioc
  let C':= c_close + C_main
  let C'':= c₁ + c₂ + c₈ + c₉
  let C''':= c₃ + c₄ + c₆ + c₇
  let c:ℝ:= A ^ ((1:ℝ) / (1 + n₁)) / 4
  have cpos:0 < c:= by
    simp_all only [one_div,support_subset_iff,ne_eq,mem_Icc,gt_iff_lt,mem_Ioo,and_imp,
      mem_Ioc,Nat.ofNat_pos,neg_le_self_iff,Nat.ofNat_nonneg,uIcc_of_le,
      div_pos_iff_of_pos_right,c]
    obtain ⟨left,right⟩:= A_in_Ioc
    positivity
  refine ⟨c,cpos,?_⟩
  rw [Asymptotics.isBigO_iff]
  let C:ℝ:= C' + C'' + C''' + c₅
  refine ⟨C,?_⟩
  let c_εx:ℝ:= A ^ ((1:ℝ) / (1 + n₁)) / 2
  have c_εx_pos:0 < c_εx:= by
    simp_all only [one_div,support_subset_iff,ne_eq,mem_Icc,gt_iff_lt,mem_Ioo,and_imp,
      mem_Ioc,Nat.ofNat_pos,neg_le_self_iff,Nat.ofNat_nonneg,uIcc_of_le,
      div_pos_iff_of_pos_right,c,c_εx]
  let c_Tx:ℝ:= A ^ ((1:ℝ) / (1 + n₁))
  have c_Tx_pos:0 < c_Tx:= by
    simp_all only [one_div,support_subset_iff,ne_eq,mem_Icc,gt_iff_lt,mem_Ioo,and_imp,
      mem_Ioc,Nat.ofNat_pos,neg_le_self_iff,Nat.ofNat_nonneg,uIcc_of_le,
      div_pos_iff_of_pos_right,c,c_εx,c_Tx]
  let εx:= (fun x ↦ Real.exp (-c_εx * (Real.log x) ^ ((1:ℝ) / (1 + n₁))))
  let Tx:= (fun x ↦ Real.exp (c_Tx * (Real.log x) ^ ((1:ℝ) / (1 + n₁))))
  have one_div_succ_n₁_pos:0 < (1:ℝ) / (1 + n₁):= by
    simp only [one_div,inv_pos]
    linarith
  have one_div_succ_n₁_lt_one:(1:ℝ) / (1 + n₁) < 1:= by
    rw [one_div,inv_lt_one₀ (one_div_pos.mp one_div_succ_n₁_pos)]
    norm_num [n₁_pos]
  have Tx_to_inf:Tendsto Tx atTop atTop:= by
    unfold Tx
    apply tendsto_exp_atTop.comp
    apply Tendsto.pos_mul_atTop c_Tx_pos tendsto_const_nhds
    exact (tendsto_rpow_atTop one_div_succ_n₁_pos).comp Real.tendsto_log_atTop
  have ex_to_zero:Tendsto εx atTop (𝓝 0):= by
    unfold εx
    apply Real.tendsto_exp_atBot.comp
    have this (x):-c_εx * Real.log x ^ ((1:ℝ) / (1 + n₁)) = -(c_εx * Real.log x ^ ((1:ℝ) / (1 + n₁))):= by
      ring
    simp_rw [this]
    rw [tendsto_neg_atBot_iff]
    apply Tendsto.const_mul_atTop c_εx_pos
    exact (tendsto_rpow_atTop one_div_succ_n₁_pos).comp tendsto_log_atTop
  have eventually_εx_lt_one:∀ᶠ (x:ℝ) in atTop,εx x < 1:= by
    apply (tendsto_order.mp ex_to_zero).2
    norm_num
  have eventually_2_lt:∀ᶠ (x:ℝ) in atTop,2 < x * εx x:= by
    have:= y0 c_εx one_div_succ_n₁_lt_one
    exact this.eventually_gt_atTop 2
  have eventually_T_gt_3:∀ᶠ (x:ℝ) in atTop,3 < Tx x:= by
    exact Tx_to_inf.eventually_gt_atTop 3
  have eventually_T_gt_Tlb₄:∀ᶠ (x:ℝ) in atTop,Tlb₄ < Tx x:= by
    exact Tx_to_inf.eventually_gt_atTop _
  have eventually_T_gt_Tlb₆:∀ᶠ (x:ℝ) in atTop,Tlb₆ < Tx x:= by
    exact Tx_to_inf.eventually_gt_atTop _
  have eventually_σ₂_lt_σ₁:∀ᶠ (x:ℝ) in atTop,σ₂ < 1 - A / (Real.log (Tx x)) ^ n₁:= by
    apply (tendsto_order.mp ?_).1
    · exact σ₂InIoo.2
    have:= tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop n₁_pos).comp
      (tendsto_log_atTop.comp Tx_to_inf))
    have:= Tendsto.const_mul (b:= A) this
    convert (tendsto_const_nhds (x:= (1:ℝ))).sub this using 2
    · simp only [comp_apply,div_eq_mul_inv]
    · simp
  have eventually_ε_lt_ε_main:∀ᶠ (x:ℝ) in atTop,εx x < ε_main:= by
    apply (tendsto_order.mp ex_to_zero).2
    assumption
  have event_logX_ge:∀ᶠ (x:ℝ) in atTop,1 ≤ Real.log x:= by
    apply Real.tendsto_log_atTop.eventually_ge_atTop
  have event_1_aux_1 {const1 const2:ℝ} (const1pos:0 < const1) (const2pos:0 < const2):
    ∀ᶠ (x:ℝ) in atTop,
    rexp (-const1 * Real.log x ^ const2) * Real.log x ≤
    rexp 0:= by
      have:= ((isLittleO_log_rpow_atTop const2pos).bound const1pos)
      have:∀ᶠ (x:ℝ) in atTop,Real.log (Real.log x) ≤
          const1 * (Real.log x) ^ const2:= by
        have:= tendsto_log_atTop.eventually this
        filter_upwards [this,eventually_gt_atTop 10] with x hx x_gt
        convert hx using 1
        · rw [Real.norm_of_nonneg]
          exact Real.log_nonneg (bo (by linarith)).le
        · congr! 1
          rw [Real.norm_of_nonneg]
          apply Real.rpow_nonneg
          apply Real.log_nonneg
          linarith
      have loglogx:∀ᶠ (x:ℝ) in atTop,
          Real.log x = rexp (Real.log (Real.log x)):= by
        filter_upwards [eventually_gt_atTop 3] with x hx
        rw [Real.exp_log]
        apply Real.log_pos
        linarith
      filter_upwards [loglogx,this] with x loglogx hx
      conv =>
        enter [1,2]
        rw [loglogx]
      rw [← Real.exp_add]
      apply Real.exp_monotone
      grw [hx]
      simp
  have event_1_aux {const1 const1' const2:ℝ} (const1bnds:const1' < const1)
    (const2pos:0 < const2):
    ∀ᶠ (x:ℝ) in atTop,
    rexp (-const1 * Real.log x ^ const2) * Real.log x ≤
    rexp (-const1' * Real.log x ^ const2):= by
      have:0 < const1 - const1':= by linarith
      filter_upwards [event_1_aux_1 this const2pos] with x hx
      have:rexp (-const1 * Real.log x ^ const2) * Real.log x
        = rexp (-(const1') * Real.log x ^ const2)
          * rexp (-(const1 - const1') * Real.log x ^ const2) * Real.log x:= by
          congr! 1
          rw [← Real.exp_add]
          congr! 1
          ring
      rw [this,
        mul_assoc]
      grw [hx]
      simp
  have event_1:∀ᶠ (x:ℝ) in atTop,C' * (εx x) * x * Real.log x ≤
      C' * x * rexp (-c * Real.log x ^ ((1:ℝ) / (1 + n₁))):= by
    unfold c εx c_εx
    have const1bnd:(A ^ ((1:ℝ) / (1 + n₁)) / 4) < (A ^ ((1:ℝ) / (1 + n₁)) / 2):= by
        linarith
    have this (x):
      C' * rexp (-(A ^ ((1:ℝ) / (1 + n₁)) / 2) * Real.log x ^ ((1:ℝ) / (1 + n₁))) * x * Real.log x =
      C' * x * (rexp (-(A ^ ((1:ℝ) / (1 + n₁)) / 2) * Real.log x ^ ((1:ℝ) / (1 + n₁))) * Real.log x):= by ring
    simp_rw [this]
    filter_upwards [event_1_aux const1bnd one_div_succ_n₁_pos,eventually_gt_atTop 3] with x x_bnd x_gt
    grw [x_bnd]
  have event_2:∀ᶠ (x:ℝ) in atTop,C'' * x * Real.log x / (εx x * Tx x) ≤
      C'' * x * rexp (-c * Real.log x ^ ((1:ℝ) / (1 + n₁))):= by
    unfold c εx c_εx Tx c_Tx
    set const2:ℝ:= 1 / (1 + n₁)
    have const2bnd:0 < const2:= one_div_succ_n₁_pos
    set const1:= (A ^ const2 / 2)
    set const1':= (A ^ const2 / 4)
    have this (x):-(-const1 * Real.log x ^ const2 + A ^ const2 * Real.log x ^ const2) =
      -(A ^ const2 - const1) * Real.log x ^ const2:= by ring
    simp_rw [← Real.exp_add,div_eq_mul_inv,← Real.exp_neg,this]
    have const1bnd:const1' < (A ^ const2 - const1):= by
      unfold const1' const1
      linarith
    filter_upwards [event_1_aux const1bnd const2bnd,eventually_gt_atTop 3] with x x_bnd x_gt
    rw [mul_assoc]
    conv =>
      enter [1,2]
      rw [mul_comm]
    grw [x_bnd]
  have event_3_aux {const1 const1' const2:ℝ} (const2_eq:const2 = 1 / (1 + n₁))
    (const1_eq:const1 = (A ^ const2 / 2)) (const1'_eq:const1' = (A ^ const2 / 4)):
    ∀ᶠ (x:ℝ) in atTop,
      x ^ (-A / Real.log (rexp (A ^ const2 * Real.log x ^ const2)) ^ (n₁:ℝ)) *
      rexp (-(-const1 * Real.log x ^ const2)) ≤
      rexp (-const1' * Real.log x ^ const2):= by
    have:∀ᶠ (x:ℝ) in atTop,x = rexp (Real.log x):= by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.exp_log hx]
    filter_upwards [this,eventually_gt_atTop 3] with x hx x_gt_3
    have logxpos:0 < Real.log x:= by apply Real.log_pos;linarith
    conv =>
      enter [1,1,1]
      rw [hx]
    rw [← Real.exp_mul,Real.log_exp,Real.mul_rpow]
    · have {y:ℝ} (ypos:0 < y):y / (y ^ const2) ^ (n₁:ℝ) = y ^ const2:= by
        rw [← Real.rpow_mul ypos.le,
          div_eq_mul_inv]
        rw [← Real.rpow_neg ypos.le]
        conv =>
          enter [1,1]
          rw [← Real.rpow_one y]
        rw [← Real.rpow_add ypos,const2_eq]
        field_simp
        ring_nf
      rw [div_mul_eq_div_div,neg_div,this (A_in_Ioc.1),mul_div]
      conv =>
        enter [1,1,1,1]
        rw [mul_comm]
      rw [← mul_div,this (y:= Real.log x) logxpos,← Real.exp_add]
      apply Real.exp_monotone
      have:-A ^ const2 * Real.log x ^ const2 + -(-const1 * Real.log x ^ const2)
       = (-(A ^ const2 - const1) * Real.log x ^ const2):= by ring
      rw [this]
      gcongr
      rw [const1'_eq,const1_eq]
      have:0 ≤ A ^ const2:= by
        apply Real.rpow_nonneg A_in_Ioc.1.le
      linarith
    · rw [const2_eq]
      positivity
    · apply Real.rpow_nonneg
      apply Real.log_nonneg
      linarith
  have event_3:∀ᶠ (x:ℝ) in atTop,C''' * x * x ^ (-A / Real.log (Tx x) ^ n₁) / (εx x) ≤
      C''' * x * rexp (-c * Real.log x ^ ((1:ℝ) / (1 + n₁))):= by
    unfold c Tx c_Tx εx c_εx
    set const2:ℝ:= 1 / (1 + n₁) with const2eq
    set const1:= (A ^ const2 / 2) with const1eq
    set const1':= (A ^ const2 / 4) with const1'eq
    conv =>
      enter [1,x,1]
      rw [div_eq_mul_inv,← Real.exp_neg]
    filter_upwards [event_3_aux const2eq const1eq const1'eq,
      eventually_gt_atTop 3] with x x_bnd x_gt
    have this (x):C''' * x * x ^ (-A / Real.log (rexp (A ^ const2 * Real.log x ^ const2)) ^ n₁)
        * rexp (-(-const1 * Real.log x ^ const2))
      = C''' * x * (x ^ (-A / Real.log (rexp (A ^ const2 * Real.log x ^ const2)) ^ (n₁:ℝ))
        * rexp (-(-const1 * Real.log x ^ const2))):= by
      ring
    rw [this]
    grw [x_bnd]
  have event_4_aux4 {pow2:ℝ} (pow2_neg:pow2 < 0) {c:ℝ} (cpos:0 < c) (c':ℝ):
      Tendsto (fun x ↦ c' * Real.log x ^ pow2) atTop (𝓝 0):= by
    rw [← mul_zero c']
    apply Tendsto.const_mul
    have:= tendsto_rpow_neg_atTop (y:= -pow2) (by linarith)
    rw [neg_neg] at this
    apply this.comp
    exact Real.tendsto_log_atTop
  have event_4_aux3 {pow2:ℝ} (pow2_neg:pow2 < 0) {c:ℝ} (cpos:0 < c) (c':ℝ):
      ∀ᶠ (x:ℝ) in atTop,c' * (Real.log x) ^ pow2 < c:= by
    apply (event_4_aux4 pow2_neg cpos c').eventually_lt_const
    exact cpos
  have event_4_aux2 {c1:ℝ} (c1pos:0 < c1) (c2:ℝ) {pow1:ℝ} (pow1_lt:pow1 < 1):
      ∀ᶠ (x:ℝ) in atTop,0 ≤ Real.log x * (c1 - c2 * (Real.log x) ^ (pow1 - 1)):= by
    filter_upwards [eventually_gt_atTop 3,event_4_aux3 (by linarith:pow1 - 1 < 0)
      (by linarith:0 < c1 / 2) c2] with x x_gt hx
    have:0 ≤ Real.log x:= by
      apply Real.log_nonneg
      linarith
    apply mul_nonneg this
    linarith
  have event_4_aux1 {const1:ℝ} (const1_lt:const1 < 1) (const2 const3:ℝ)
      {pow1:ℝ} (pow1_lt:pow1 < 1):∀ᶠ (x:ℝ) in atTop,
      const1 * Real.log x + const2 * Real.log x ^ pow1
        ≤ Real.log x - const3 * Real.log x ^ pow1:= by
    filter_upwards [event_4_aux2 (by linarith:0 < 1 - const1) (const2 + const3) pow1_lt,
      eventually_gt_atTop 3] with x hx x_gt
    have:
      Real.log x - const3 * Real.log x ^ pow1 - (const1 * Real.log x + const2 * Real.log x ^ pow1)
      = (1 - const1) * Real.log x - (const2 + const3) * Real.log x ^ pow1:= by ring
    rw [← sub_nonneg,this]
    convert hx using 1
    ring_nf
    congr! 1
    · have:Real.log x * const2 * Real.log x ^ (-1 + pow1)
          = const2 * Real.log x ^ pow1:= by
        rw [mul_assoc,mul_comm,mul_assoc]
        congr! 1
        conv =>
          enter [1,2]
          rw [← Real.rpow_one (Real.log x)]
        rw [← Real.rpow_add (Real.log_pos (by linarith))]
        ring_nf
      rw [this]
    have:Real.log x * const3 * Real.log x ^ (-1 + pow1)
        = const3 * Real.log x ^ pow1:= by
      rw [mul_assoc,mul_comm,mul_assoc]
      congr! 1
      conv =>
        enter [1,2]
        rw [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add (Real.log_pos (by linarith))]
      ring_nf
    rw [this]
  have event_4_aux:∀ᶠ (x:ℝ) in atTop,
      c₅ * rexp (σ₂ * Real.log x + (A ^ ((1:ℝ) / (1 + n₁)) / 2) * Real.log x ^ ((1:ℝ) / (1 + n₁))) ≤
      c₅ * rexp (Real.log x - (A ^ ((1:ℝ) / (1 + n₁)) / 4) * Real.log x ^ ((1:ℝ) / (1 + n₁))):= by
    filter_upwards [eventually_gt_atTop 3,event_4_aux1 σ₂InIoo.2 (A ^ ((1:ℝ) / (1 + n₁)) / 2)
      (A ^ ((1:ℝ) / (1 + n₁)) / 4) one_div_succ_n₁_lt_one] with x x_gt hx
    rw [mul_le_mul_iff_right₀ c₅pos]
    apply Real.exp_monotone
    convert hx
  have event_4:∀ᶠ (x:ℝ) in atTop,c₅ * x ^ σ₂ / (εx x) ≤
      c₅ * x * rexp (-c * Real.log x ^ ((1:ℝ) / (1 + n₁))):= by
    unfold εx c_εx c
    filter_upwards [event_4_aux,eventually_gt_atTop 0] with x hx xpos
    convert hx using 1
    · rw [← mul_div]
      congr! 1
      rw [div_eq_mul_inv,← Real.exp_neg]
      conv =>
        enter [1,1,1]
        rw [← Real.exp_log xpos]
      rw [← exp_mul,← Real.exp_add]
      ring_nf
    · rw [mul_assoc]
      congr! 1
      conv =>
        enter [1,1]
        rw [← Real.exp_log xpos]
      rw [← Real.exp_add]
      ring_nf
  filter_upwards [eventually_gt_atTop 3,eventually_εx_lt_one,eventually_2_lt,
    eventually_T_gt_3,eventually_T_gt_Tlb₄,eventually_T_gt_Tlb₆,
      eventually_σ₂_lt_σ₁,eventually_ε_lt_ε_main,event_logX_ge,event_1,event_2,
      event_3,event_4] with X X_gt_3 ε_lt_one ε_X T_gt_3 T_gt_Tlb₄ T_gt_Tlb₆
      σ₂_lt_σ₁ ε_lt_ε_main logX_ge event_1 event_2 event_3 event_4
  clear eventually_εx_lt_one eventually_2_lt eventually_T_gt_3 eventually_T_gt_Tlb₄
    eventually_T_gt_Tlb₆ eventually_σ₂_lt_σ₁ eventually_ε_lt_ε_main event_logX_ge
  let ε:ℝ:= εx X
  have ε_pos:0 < ε:= by positivity
  specialize h_close X X_gt_3 ε ε_pos ε_lt_one ε_X
  let ψ_ε_of_X:= fm ν ε X
  let T:ℝ:= Tx X
  specialize holo1 T T_gt_3.le
  let σ₁:ℝ:= 1 - A / (Real.log T) ^ n₁
  have σ₁pos:0 < σ₁:= by calc
    1 - A / (Real.log T) ^ n₁ >= 1 - (1/2) / 1 ^ n₁:= by
      gcongr
      · exact A_in_Ioc.2
      · exact (bo T_gt_3.le).le
    _ > 0:= by norm_num
  have σ₁_lt_one:σ₁ < 1:= by
    apply sub_lt_self
    apply div_pos A_in_Ioc.1
    bound
  rw [uIcc_of_le (by linarith),uIcc_of_le (by linarith)] at holo2
  have holo2a:ax (ag ν ε X)
      (Icc σ₂ 2 ×ℂ Icc (-3) 3 \ {1}):= by
    apply DifferentiableOn.mul
    · apply DifferentiableOn.mul
      · rw [(by ext;ring:(fun s ↦ -(deriv riemannZeta) s / riemannZeta s) = (fun s ↦ -((deriv riemannZeta) s / riemannZeta s)))]
        apply DifferentiableOn.neg holo2
      · intro s hs
        apply DifferentiableAt.differentiableWithinAt
        apply ci ContDiff1ν ν_supp ⟨ε_pos,ε_lt_one⟩ ν_nonneg ν_massOne
        linarith [mem_reProdIm.mp hs.1 |>.1.1,σ₂InIoo.1]
    · intro s hs
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.const_cpow (by fun_prop)
      left
      norm_cast
      linarith
  have ψ_ε_diff:‖ψ_ε_of_X - mellin (fun x ↦ (aT ν ε x:ℂ)) 1 * X‖ ≤ ‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖
    + ‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖ + ‖I₅ ν ε X σ₂‖ + ‖I₆ ν ε X σ₁ σ₂‖ + ‖I₇ ν ε T X σ₁‖
    + ‖I₈ ν ε T X σ₁‖ + ‖I₉ ν ε X T‖:= by
    unfold ψ_ε_of_X
    rw [tj ε_pos ε_lt_one X X_gt_3 (T:= T) (by linarith)
      σ₁pos σ₁_lt_one holo1 ν_supp ν_nonneg ν_massOne ContDiff1ν]
    rw [ti ε_pos ε_lt_one X X_gt_3 (T:= T) (by linarith)
      σ₂InIoo.1 σ₁_lt_one σ₂_lt_σ₁ holo1 holo2a ν_supp ν_nonneg ν_massOne ContDiff1ν]
    ring_nf
    iterate 5
      apply le_trans (by apply norm_add_le)
      gcongr
    rw [(by ring:I₁ ν ε X T - I₂ ν ε T X σ₁ + I₃ ν ε T X σ₁ - I₄ ν ε X σ₁ σ₂ = (I₁ ν ε X T - I₂ ν ε T X σ₁) + (I₃ ν ε T X σ₁ - I₄ ν ε X σ₁ σ₂))]
    apply le_trans (by apply norm_add_le)
    rw [(by ring:‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖ + ‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖ =
      (‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖) + (‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖))]
    gcongr <;> apply le_trans (by apply norm_sub_le) <;> rfl
  specialize h_main ε ⟨ε_pos,ε_lt_ε_main⟩
  have main:‖mellin (fun x ↦ (aT ν ε x:ℂ)) 1 * X - X‖ ≤ C_main * ε * X:= by
    nth_rewrite 2 [← one_mul X]
    push_cast
    rw [← sub_mul,norm_mul]
    gcongr
    rw [norm_real,norm_of_nonneg (by linarith)]
  specialize hc₁ ε ε_pos ε_lt_one X X_gt_3 T_gt_3
  specialize hc₂ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₃ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₅ X X_gt_3 ε_pos ε_lt_one
  specialize hc₇ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₈ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₉ ε_pos ε_lt_one X X_gt_3 T_gt_3
  specialize hc₄ X X_gt_3 ε_pos ε_lt_one T_gt_Tlb₄
  specialize hc₆ X X_gt_3 ε_pos ε_lt_one T_gt_Tlb₆
  clear ν_nonneg ν_massOne ContDiff1ν ν_supp holo2
  have C'bnd:c_close * ε * X * Real.log X + C_main * ε * X ≤ C' * ε * X * Real.log X:= by
    have:C_main * ε * X * 1 ≤ C_main * ε * X * Real.log X:= by
      gcongr
    linarith
  have C''bnd:c₁ * X * Real.log X / (ε * T) + c₂ * X / (ε * T) + c₈ * X / (ε * T)
    + c₉ * X * Real.log X / (ε * T) ≤ C'' * X * Real.log X / (ε * T):= by
    unfold C''
    rw [(by ring:(c₁ + c₂ + c₈ + c₉) * X * Real.log X / (ε * T)
      = c₁ * X * Real.log X / (ε * T) + c₂ * X * Real.log X / (ε * T)
        + c₈ * X * Real.log X / (ε * T) + c₉ * X * Real.log X / (ε * T))]
    have:c₂ * X / (ε * T) * 1 ≤ c₂ * X / (ε * T) * Real.log X:= by
      gcongr
    have:c₂ * X / (ε * T) ≤ c₂ * X * Real.log X / (ε * T):= by
      ring_nf at this ⊢
      linarith
    grw [this]
    have:c₈ * X / (ε * T) * 1 ≤ c₈ * X / (ε * T) * Real.log X:= by
      gcongr
    have:c₈ * X / (ε * T) ≤ c₈ * X * Real.log X / (ε * T):= by
      ring_nf at this ⊢
      linarith
    grw [this]
  have C'''bnd:c₃ * X * X ^ (-A / Real.log T ^ n₁) / ε
                    + c₄ * X * X ^ (-A / Real.log T ^ n₁) / ε
                    + c₆ * X * X ^ (-A / Real.log T ^ n₁) / ε
                    + c₇ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  ≤ C''' * X * X ^ (-A / Real.log T ^ n₁) / ε:= by
    apply le_of_eq
    ring
  calc
    _ = ‖(ψ X - ψ_ε_of_X) + (ψ_ε_of_X - X)‖:= by ring_nf;norm_cast
    _ ≤ ‖ψ X - ψ_ε_of_X‖ + ‖ψ_ε_of_X - X‖:= norm_add_le _ _
    _ = ‖ψ X - ψ_ε_of_X‖ + ‖(ψ_ε_of_X - mellin (fun x ↦ (aT ν ε x:ℂ)) 1 * X)
                  + (mellin (fun x ↦ (aT ν ε x:ℂ)) 1 * X - X)‖:= by ring_nf
    _ ≤ ‖ψ X - ψ_ε_of_X‖ + ‖ψ_ε_of_X - mellin (fun x ↦ (aT ν ε x:ℂ)) 1 * X‖
                  + ‖mellin (fun x ↦ (aT ν ε x:ℂ)) 1 * X - X‖:= by
                    rw [add_assoc]
                    gcongr
                    apply norm_add_le
    _ = ‖ψ X - ψ_ε_of_X‖ + ‖mellin (fun x ↦ (aT ν ε x:ℂ)) 1 * X - X‖
                  + ‖ψ_ε_of_X - mellin (fun x ↦ (aT ν ε x:ℂ)) 1 * X‖:= by ring
    _ ≤ ‖ψ X - ψ_ε_of_X‖ + ‖mellin (fun x ↦ (aT ν ε x:ℂ)) 1 * X - X‖
                  + (‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖ + ‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖
                  + ‖I₅ ν ε X σ₂‖ + ‖I₆ ν ε X σ₁ σ₂‖ + ‖I₇ ν ε T X σ₁‖ + ‖I₈ ν ε T X σ₁‖
                  + ‖I₉ ν ε X T‖):= by gcongr
    _ ≤ c_close * ε * X * Real.log X + C_main * ε * X
                  + (c₁ * X * Real.log X / (ε * T) + c₂ * X / (ε * T)
                  + c₃ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₄ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₅ * X ^ σ₂ / ε
                  + c₆ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₇ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₈ * X / (ε * T)
                  + c₉ * X * Real.log X / (ε * T)):= by
      gcongr
      convert! h_close using 1
      rw [← norm_neg]
      congr
      ring
    _ = (c_close * ε * X * Real.log X + C_main * ε * X)
                  + ((c₁ * X * Real.log X / (ε * T) + c₂ * X / (ε * T)
                  + c₈ * X / (ε * T)
                  + c₉ * X * Real.log X / (ε * T))
                  + (c₃ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₄ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₆ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₇ * X * X ^ (-A / Real.log T ^ n₁) / ε)
                  + c₅ * X ^ σ₂ / ε
                  ):= by ring
    _ ≤ C' * ε * X * Real.log X
                  + (C'' * X * Real.log X / (ε * T)
                  + C''' * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₅ * X ^ σ₂ / ε
                  ):= by
      gcongr
    _ = C' * ε * X * Real.log X
                  + C'' * X * Real.log X / (ε * T)
                  + C''' * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₅ * X ^ σ₂ / ε
                    := by ring
    _ ≤ C' * X * rexp (-c * Real.log X ^ ((1:ℝ) / (1 + n₁)))
                  + C'' * X * rexp (-c * Real.log X ^ ((1:ℝ) / (1 + n₁)))
                  + C''' * X * rexp (-c * Real.log X ^ ((1:ℝ) / (1 + n₁)))
                  + c₅ * X * rexp (-c * Real.log X ^ ((1:ℝ) / (1 + n₁)))
                    := by
      gcongr
    _ = C * X * rexp (-c * Real.log X ^ ((1:ℝ) / (1 + n₁)))
                    := by ring
    _ = _:= by
      rw [Real.norm_of_nonneg]
      · rw [← mul_assoc]
      · positivity
theorem zp:∃ c > 0,
    (ψ - id) =O[atTop]
      fun (x:ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1:ℝ) / 10)):= by
  have:= xG pE (by linarith) (by linarith);ring_nf at this
  simpa only [gt_iff_lt,one_div,neg_mul] using this
end S18
section RSSNIP
namespace RS_prime
open scoped Topology
open Chebyshev Finset Nat Real MeasureTheory Filter Asymptotics
theorem pntBigO:(θ - id) =O[atTop] fun (x:ℝ) ↦ x / log x ^ 2:= by
  obtain ⟨c,hc⟩:= zp
  have hl:(ψ - id) =O[atTop] fun (x:ℝ) ↦ x / log x ^ 2:= by
    have h_exp:(fun x:ℝ => exp (-c * (log x) ^ (1 / 10:ℝ))) =O[atTop]
      (fun x:ℝ => (log x) ^ (-2:ℝ)):= by
      have h_exp:Tendsto (fun x:ℝ => exp (-c * (log x) ^ (1 / 10:ℝ)) * (log x) ^ 2)
        atTop (𝓝 0):= by
        suffices h_y:Tendsto (fun y:ℝ => exp (-c * y) * y ^ 20) atTop (nhds 0) by
          have h_subst:Tendsto (fun x:ℝ => exp (-c * (log x) ^ (1 / 10:ℝ)) *
          ((log x) ^ (1 / 10:ℝ)) ^ 20) atTop (𝓝 0):=
          h_y.comp (tendsto_rpow_atTop (by norm_num) |> Tendsto.comp <| tendsto_log_atTop)
          refine h_subst.congr' ?_
          filter_upwards [eventually_gt_atTop 1] with x hx
          rw [← rpow_natCast,← rpow_mul (log_nonneg hx.le)]
          norm_num
        suffices h_z:Tendsto (fun z:ℝ => exp (-z) * (z / c) ^ 20) atTop (nhds 0) by
          convert h_z.comp (tendsto_id.const_mul_atTop hc.1) using 2
          norm_num [hc.1.ne']
        convert (tendsto_pow_mul_exp_neg_atTop_nhds_zero 20).div_const (c ^ 20) using 2 <;> ring
      rw [isBigO_iff]
      obtain ⟨M,hM⟩:= eventually_atTop.mp (h_exp.eventually (Metric.ball_mem_nhds _ zero_lt_one))
      norm_cast
      norm_num
      refine ⟨1,Max.max M 2,fun x hx => ?_⟩
      rw [← div_eq_mul_inv,le_div_iff₀ (sq_pos_of_pos <| log_pos <| by grind [le_max_right M 2])]
      have:= abs_lt.mp (hM x <| le_trans (le_max_left M 2) hx)
      norm_num at *
      nlinarith
    refine hc.2.trans ?_
    convert! (isBigO_refl (fun x:ℝ => x) atTop).mul h_exp using 2
    simp [field]
  have:θ - id = (ψ - id) + (θ - ψ):= by ring
  refine this ▸ hl.add (isBigO_iff.2 ⟨432,?_⟩)
  filter_upwards [Ioi_mem_atTop 1] with x hx
  simp only [Pi.sub_apply,norm_eq_abs,norm_div,norm_pow,sq_abs,mul_div]
  have nonnegx:0 ≤ x:= by grind
  calc
  _ ≤ 2 * √x * log x:= by rw [← neg_sub,abs_neg];exact abs_psi_sub_theta_le_sqrt_mul_log hx.le
  _ ≤ _:= by
    rw [le_div_iff₀ (sq_pos_of_pos (log_pos hx)),mul_assoc,← pow_succ' _ 2]
    simp only [reduceAdd]
    have:log x ^ 3 ≤ 216 * x ^ (1 / 2:ℝ):= by
      have:= rpow_le_rpow (log_nonneg hx.le) (log_le_rpow_div nonnegx
        (by grind:0 < 1 / (6:ℝ))) (by grind:0 ≤ (3:ℝ))
      simp only [rpow_ofNat,one_div,div_inv_eq_mul,mul_comm,
        mul_rpow (by grind:0 ≤ (6:ℝ)) (rpow_nonneg nonnegx _),← rpow_mul nonnegx] at this
      norm_num at this
      exact this
    have:= mul_le_mul_of_nonneg_left this (mul_nonneg (by simp:0 ≤ (2:ℝ)) (by simp:0 ≤ √x))
    rw [← sqrt_eq_rpow,mul_comm 216 √x,← mul_assoc,mul_assoc 2 √x √x,mul_self_sqrt nonnegx,
      ← mul_comm 216,← mul_assoc] at this
    nth_rewrite 3 [← abs_of_nonneg nonnegx] at this
    norm_num at this
    exact this
end RS_prime
end RSSNIP
section QPIBLOCK
namespace Erdos796
open Filter Topology Asymptotics MeasureTheory intervalIntegral
open scoped BigOperators Nat.Prime
theorem qj:
    (Chebyshev.theta - id) =O[atTop] (fun x:ℝ => x / Real.log x ^ 2):=
  RS_prime.pntBigO
theorem primeCounting_sub_main_isBigO:
    (fun x:ℝ => (Nat.primeCounting ⌊x⌋₊:ℝ) - x / Real.log x) =O[atTop]
      (fun x:ℝ => x / Real.log x ^ 2):= by
  have hinvLog:(fun x:ℝ => (Real.log x)⁻¹) =O[atTop] (fun _x:ℝ => (1:ℝ)):= by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hxpos:0 < x:= (Real.exp_pos 1).trans_le hx
    have hlog:1 ≤ Real.log x:= (Real.le_log_iff_exp_le hxpos).2 hx
    have hlog0:0 ≤ Real.log x:= by linarith
    simp only [Real.norm_eq_abs,norm_one,mul_one,abs_inv]
    rw [abs_of_nonneg hlog0]
    exact (inv_le_one₀ (by linarith)).2 hlog
  have hfirst:(fun x:ℝ => (Chebyshev.theta x - x) / Real.log x) =O[atTop]
      (fun x:ℝ => x / Real.log x ^ 2):= by
    have hmul:= qj.mul hinvLog
    apply hmul.congr'
    · filter_upwards with x
      simp only [Pi.sub_apply,id_eq]
      rw [div_eq_mul_inv]
    · filter_upwards with x
      simp only [mul_one]
  have hsum:= hfirst.add Chebyshev.integral_theta_div_log_sq_isBigO
  apply hsum.congr'
  · filter_upwards [eventually_ge_atTop 2] with x hx
    rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
    ring
  · exact Eventually.of_forall fun _ => rfl
end Erdos796
open Filter Topology Asymptotics Real in
theorem zI:
    (fun x:ℝ ↦ (Nat.primeCounting ⌊x⌋₊:ℝ)) ~[atTop] fun x ↦ x / Real.log x:= by
  have hzero:∀ᶠ x in atTop,(1:ℝ) = 0 → Real.log x = 0:= by
    filter_upwards with x h1
    exact (one_ne_zero h1).elim
  have hinv:(fun x:ℝ => (Real.log x)⁻¹) =o[atTop] fun _:ℝ => (1:ℝ):= by
    simpa using (Real.isLittleO_const_log_atTop (c:= 1)).inv_rev hzero
  have hmul:= hinv.mul_isBigO (isBigO_refl (fun x:ℝ => x / Real.log x) atTop)
  have hf:(fun x:ℝ => x / Real.log x ^ 2) =
      fun x:ℝ => (Real.log x)⁻¹ * (x / Real.log x):= by
    funext x
    ring
  have hg:(fun x:ℝ => x / Real.log x) =
      fun x:ℝ => (1:ℝ) * (x / Real.log x):= by
    funext x
    ring
  have hsmall:(fun x:ℝ => x / Real.log x ^ 2) =o[atTop] fun x:ℝ => x / Real.log x:= by
    simpa [hf,hg] using hmul
  exact Erdos796.primeCounting_sub_main_isBigO.trans_isLittleO hsmall
end QPIBLOCK
namespace Real
open Filter Asymptotics
theorem inv_log_eq_o_one:(fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)):= by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext;simp
end Real
section Issue1584
open MeasureTheory Set Filter Topology
end Issue1584
namespace Mertens
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
lemma sum_Ioc_one_eq_sum_Ioc_zero {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf:f 1 = 0):
    ∑ n ∈ Ioc 1 x,f n = ∑ n ∈ Ioc 0 x,f n:= by
  rw [(by rfl:Ioc 0 x = Icc 1 x),← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem sum_log_le {x:ℝ} (hx:1 ≤ x):
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊,log n ≤ x * log x:= by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊,log x:= by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x:= by simp
  _ ≤ _:= by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma wZ {a b:ℝ} (ha:1 ≤ a) (hab:a ≤ b):
    ∫ t in a..b,log t ≤ log b * (b - a):= by
  apply le_of_abs_le
  have:∀ t ∈ Set.uIoc a b,‖log t‖ ≤ log b:= by
    intro t ht
    rw [Set.uIoc_of_le hab,Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs,intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem y3 {x:ℝ} (hx:1 ≤ x):
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊,log n ≥ x * log x - 2 * x:= by
  have one_le_floor:1 ≤ ⌊x⌋₊:= by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊,log n:= by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1),log n:= by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊,log ((n + 1:ℕ)):= by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊,log t:= by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all;linarith))
  _ = (∫ t in 1..x,log t) - ∫ t in ⌊x⌋₊..x,log t:= by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add,intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x,log t) - log x:= by
    gcongr
    grw [wZ (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x:= by simp only [integral_log,log_one,mul_zero,sub_zero,ge_iff_le,
    tsub_le_iff_right,sub_add_cancel,le_add_iff_nonneg_right,zero_le_one]
  _ ≥ _:= by linarith [log_le_self (by linarith:0 ≤ x)]
theorem sum_log_eq_sum_mangoldt {x:ℝ}:
    ∑ n ∈ Ioc 0 ⌊x⌋₊,log n = ∑ d ∈ Ioc 0 ⌊x⌋₊,vonMangoldt d * ⌊x / d⌋₊:= by
  have:∀ n:ℕ,log n = (vonMangoldt * zeta) n:= by simp [vonMangoldt_mul_zeta]
  simp_rw [this,sum_Ioc_mul_zeta_eq_sum,← Nat.floor_div_natCast]
noncomputable abbrev E₁vonMangoldt (x:ℝ):ℝ:= ∑ d ∈ Ioc 0 ⌊ x ⌋₊,(vonMangoldt d) / d - log x
theorem E₁vonMangoldt.ge {x:ℝ} (hx:1 ≤ x):
    E₁vonMangoldt x ≥ -2:= by
  unfold E₁vonMangoldt
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊,vonMangoldt d / d ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊,vonMangoldt d * (x / d):= by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊,vonMangoldt d * ⌊x / d⌋₊:= by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x:=
    sum_log_eq_sum_mangoldt ▸ y3 hx
  _ = _:= by ring
theorem E₁vonMangoldt.le {x:ℝ} (hx:1 ≤ x):
    E₁vonMangoldt x ≤ log 4 + 4:= by
  unfold E₁vonMangoldt
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊,vonMangoldt d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊,vonMangoldt d * (x / d):= by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊,vonMangoldt d * (⌊x / d⌋₊ + 1):= by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊,log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊,vonMangoldt d:= by
    simp_rw [mul_add,mul_one]
    rw [Finset.sum_add_distrib,sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x:= by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _:= by ring
noncomputable abbrev E₁p (x:ℝ):ℝ:= ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p) / p - log x
theorem sum_log_prime_div_eq (x:ℝ):∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p) / p = log x + E₁p x:= by
    grind
theorem E₁p.le_E₁vonMangoldt (x:ℝ):
    E₁p x ≤ E₁vonMangoldt x:= by
    unfold E₁p E₁vonMangoldt;rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have:0 ≤ vonMangoldt p:= vonMangoldt_nonneg
    positivity
theorem E₁p.le {x:ℝ} (hx:1 ≤ x):
    E₁p x ≤ log 4 + 4:= by
    linarith [E₁vonMangoldt.le hx,E₁p.le_E₁vonMangoldt x]
noncomputable abbrev E₁:ℝ:= ∑' p:ℕ,if p.Prime then (log p) / (p*(p-1)) else 0
lemma E₁.summand_nonneg (p:ℕ):0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0:= by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p:ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
theorem E₁.summable:Summable (fun p:ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0):= by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num:1 < (3:ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num:0 < (1:ℝ) / 2)]
    · have denom:(n:ℝ) * ((n:ℝ) - 1) ≥ n ^ 2/ 2:= by
        rw [sq,mul_div_assoc]
        gcongr
        suffices (n:ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc,← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n:ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
theorem E₁.nonneg:E₁ ≥ 0:=
  tsum_nonneg E₁.summand_nonneg
theorem E₁vonMangoldt.le_E₁p_add_E₁ {x:ℝ} (hx:1 ≤ x):
    E₁vonMangoldt x ≤ E₁p x + E₁:= by
  unfold E₁vonMangoldt E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊,vonMangoldt d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply,ite_div,zero_div,← sum_filter,Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊,∑ p ∈ Ioc 0 ⌊x ^ (1 / (k:ℝ))⌋₊ with Nat.Prime p,log p / (p ^ k:ℕ):= by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all;linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊,∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p / (p ^ k:ℕ):= by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast;linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊),∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p / (p ^ k:ℕ):= by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,(log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊),∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p / (p ^ k:ℕ):= by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _:= by
    gcongr
    rw [sum_comm]
    conv => lhs;arg 2;ext p;arg 2;ext k;rw [← mul_one_div,Nat.cast_pow,← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p / (p * (p - 1)):= by
      gcongr with p hp
      simp only [mem_filter,mem_Ioc] at hp
      conv => rhs;rw [← mul_one_div]
      gcongr
      rw [(by rfl:Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊ + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have:(p:ℝ) ≠ 0:= by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _:= by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p
theorem E₁p.ge {x:ℝ} (hx:1 ≤ x):
    E₁p x ≥ -2 - E₁:= by
    linarith [E₁vonMangoldt.le_E₁p_add_E₁ hx,E₁vonMangoldt.ge hx]
lemma sum_Ioc_one_eq_sum_Icc_zero {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf1:f 1 = 0) (hf0:f 0 = 0):
    ∑ n ∈ Ioc 1 x,f n = ∑ n ∈ Icc 0 x,f n:= by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1,← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
lemma deriv_log_log {x:ℝ} (hx:1 < x):
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x):= by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp;grind),deriv_log]
  field
lemma integral_one_div_mul_log {x:ℝ} (hx:2 ≤ x):
    ∫ t in 2..x,1 / (t * log t) = log (log x) - log (log 2):= by
  rw [← intervalIntegral.integral_deriv_eq_sub (f:= fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    have:log t ≠ 0:= by simp;grind
    fun_prop (disch:= grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f:= (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
      have:log t ≠ 0:= by simp;grind
      fun_prop (disch:= grind)
    · intro t ht
      rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
lemma intervalIntegrable_one_div_mul_log {x:ℝ} (hx:2 ≤ x):
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x:= by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
  have:log t ≠ 0:= by simp;grind
  fun_prop (disch:= grind)
section
open MeasureTheory Set
namespace LogZetaInteg
end LogZetaInteg
end
section
open MeasureTheory Set
end
noncomputable def M:ℝ:= (∫ t in Set.Ioi 2,E₁p t / (t * log t^2)) + 1 - log (log 2)
noncomputable abbrev E₂p (x:ℝ):ℝ:= ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(1:ℝ) / p - log (log x) - M
theorem sum_prime_div_eq (x:ℝ):∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(1:ℝ) / p = log (log x) + M + E₂p x:= by
    ring
end Mertens
namespace Erdos796
open scoped BigOperators Nat.Prime
def ah (n:ℕ):Finset ℕ:= Finset.Icc 1 n
def aw (U V:Finset ℕ) (m:ℕ):ℕ:=
  ((U ×ˢ V).filter fun uv => uv.1 * uv.2 = m).card
def b5 (A:Finset ℕ) (m:ℕ):ℕ:=
  ((A ×ˢ A).filter fun ab => ab.1 < ab.2 ∧ ab.1 * ab.2 = m).card
def Admissible (n:ℕ) (A:Finset ℕ):Prop:=
  A ⊆ ah n ∧ ∀ m:ℕ,b5 A m ≤ 2
noncomputable def g3 (n:ℕ):ℕ:= by
  classical
  exact ((ah n).powerset.filter (Admissible n)).sup Finset.card
def Compatible (U:ℕ → Finset ℕ):Prop:=
  (∀ j:ℕ,U j ⊆ ah j) ∧
    ∀ i j m:ℕ,aw (U i) (U j) m ≤ 2
def a8 (J:ℕ) (U:ℕ → Finset ℕ):Prop:=
  (∀ j ≤ J,U j ⊆ ah j) ∧
    ∀ i ≤ J,∀ j ≤ J,∀ m:ℕ,
      aw (U i) (U j) m ≤ 2
def ao (n j:ℕ):ℕ:=
  ((Finset.Ioc n.sqrt n).filter fun q => q.Prime ∧ n / q = j).card
def bd (n:ℕ) (U:ℕ → Finset ℕ):ℕ:=
  ∑ j ∈ Finset.Icc 1 n.sqrt,ao n j * (U j).card
def dw (U:ℕ → Finset ℕ) (j:ℕ):ℤ:=
  (U j).card - 1 - Nat.primeCounting j
def a9 (U:ℕ → Finset ℕ) (j:ℕ):ℝ:= dw U j
noncomputable def cofactorWeight (j:ℕ):ℝ:=
  1 / ((j:ℝ) * (j + 1:ℕ))
noncomputable def aI (U:ℕ → Finset ℕ) (j:ℕ):ℝ:=
  cofactorWeight (j + 1) * a9 U (j + 1)
def bF (U:ℕ → Finset ℕ):Prop:=
  Summable (aI U)
noncomputable def aC (U:ℕ → Finset ℕ):ℝ:=
  ∑' j:ℕ,aI U j
noncomputable def Gamma:ℝ:=
  sSup {x:ℝ | ∃ U:ℕ → Finset ℕ,
    Compatible U ∧ bF U ∧ aC U = x}
@[simp] theorem mem_positiveIcc {n x:ℕ}:x ∈ ah n ↔ 1 ≤ x ∧ x ≤ n:= by
  simp [ah]
theorem fw {J:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U):a8 J U:= by
  constructor
  · intro j _
    exact hU.1 j
  · intro i _ j _ m
    exact hU.2 i j m
end Erdos796
namespace Erdos796
open Filter Topology
noncomputable def leadingTerm (n:ℕ):ℝ:=
  (n:ℝ) * Real.log (Real.log n) / Real.log n
noncomputable def ac (n:ℕ):ℝ:=
  (n:ℝ) / Real.log n
def iP (c:ℝ):Prop:=
  Tendsto
    (fun n:ℕ =>
      ((g3 n:ℝ) - leadingTerm n) / ac n)
    atTop (𝓝 c)
def pJ:Prop:=
  ∃ c:ℝ,iP c
end Erdos796
namespace Erdos796
open scoped BigOperators
def nq:ℕ → Finset ℕ:= fun _ => ∅
@[simp] theorem emptyFamily_apply (j:ℕ):nq j = ∅:= rfl
theorem s9:Compatible nq:= by
  constructor
  · intro j
    simp [nq]
  · intro i j m
    simp [aw,nq]
theorem vE {U:ℕ → Finset ℕ} (hU:Compatible U) (j:ℕ):
    (U j).card ≤ j:= by
  calc
    (U j).card ≤ (ah j).card:= Finset.card_le_card (hU.1 j)
    _ = j:= by simp [ah]
def pG (n:ℕ):ℕ:=
  ∑ j ∈ Finset.Icc 1 n.sqrt,ao n j * j
theorem r7 {U:ℕ → Finset ℕ} (hU:Compatible U) (n:ℕ):
    bd n U ≤ pG n:= by
  unfold bd pG
  apply Finset.sum_le_sum
  intro j _
  exact Nat.mul_le_mul_left _ (vE hU j)
def pF (n:ℕ):Set ℕ:=
  {k | ∃ U:ℕ → Finset ℕ,Compatible U ∧ bd n U = k}
theorem up (n:ℕ):(pF n).Nonempty:= by
  refine ⟨0,nq,s9,?_⟩
  simp [bd,nq]
theorem oZ (n:ℕ):BddAbove (pF n):= by
  refine ⟨pG n,?_⟩
  intro k hk
  rcases hk with ⟨U,hU,rfl⟩
  exact r7 hU n
noncomputable def G (n:ℕ):ℕ:= sSup (pF n)
theorem v9 (n:ℕ):G n ∈ pF n:= by
  exact Nat.sSup_mem (up n) (oZ n)
theorem xR (n:ℕ):
    ∃ U:ℕ → Finset ℕ,Compatible U ∧ bd n U = G n:= by
  exact v9 n
theorem pH {U:ℕ → Finset ℕ} (hU:Compatible U) (n:ℕ):
    bd n U ≤ G n:= by
  have hm:bd n U ∈ pF n:= ⟨U,hU,rfl⟩
  exact le_csSup (oZ n) hm
end Erdos796
namespace Erdos796
noncomputable def eU (n:ℕ):Finset (Finset ℕ):= by
  classical
  exact (ah n).powerset.filter (Admissible n)
theorem wx (n:ℕ):Admissible n ∅:= by
  constructor
  · simp
  · intro m
    simp [b5]
theorem oS (n:ℕ):
    (eU n).Nonempty:= by
  classical
  refine ⟨∅,?_⟩
  simp [eU,wx]
theorem y6 {n:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    A.card ≤ g3 n:= by
  classical
  unfold g3
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA.1,hA⟩
theorem yI (n:ℕ):
    ∃ A:Finset ℕ,Admissible n A ∧ A.card = g3 n:= by
  classical
  let candidates:= eU n
  have hcandidates:candidates.Nonempty:= by
    simpa [candidates] using oS n
  obtain ⟨A,hA,hmax⟩:=
    Finset.exists_mem_eq_sup candidates hcandidates Finset.card
  refine ⟨A,?_,?_⟩
  · have hA':A ∈ (ah n).powerset.filter (Admissible n):= by
      simpa [candidates,eU] using hA
    exact (Finset.mem_filter.mp hA').2
  · simpa [g3,candidates,eU] using hmax.symm
end Erdos796
namespace Erdos796
open scoped BigOperators Nat.Prime
def ak (n:ℕ):Finset ℕ:=
  (Finset.Ioc n.sqrt n).filter Nat.Prime
@[simp] theorem mem_largePrimes {n q:ℕ}:
    q ∈ ak n ↔ n.sqrt < q ∧ q ≤ n ∧ q.Prime:= by
  simp [ak,and_assoc]
def gb (n:ℕ) (U:ℕ → Finset ℕ):Finset (Σ _q:ℕ,ℕ):=
  (ak n).sigma fun q => U (n / q)
@[simp] theorem mk_mem_liftParameters {n q u:ℕ} {U:ℕ → Finset ℕ}:
    (⟨q,u⟩:Σ _q:ℕ,ℕ) ∈ gb n U ↔
      q ∈ ak n ∧ u ∈ U (n / q):= by
  simp [gb]
def l0 (qu:Σ _q:ℕ,ℕ):ℕ:= qu.1 * qu.2
def ic (n:ℕ) (U:ℕ → Finset ℕ):Finset ℕ:=
  (gb n U).image l0
theorem x3 {n a:ℕ} {U:ℕ → Finset ℕ}:
    a ∈ ic n U ↔
      ∃ q u:ℕ,q ∈ ak n ∧ u ∈ U (n / q) ∧ q * u = a:= by
  classical
  constructor
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨⟨q,u⟩,hqu,rfl⟩
    exact ⟨q,u,(mk_mem_liftParameters.mp hqu).1,
      (mk_mem_liftParameters.mp hqu).2,rfl⟩
  · rintro ⟨q,u,hq,hu,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨q,u⟩,mk_mem_liftParameters.mpr ⟨hq,hu⟩,rfl⟩
theorem ea {n q:ℕ} (hq:n.sqrt < q):
    n / q ≤ n.sqrt:= by
  by_contra h
  have hdiv:n.sqrt < n / q:= Nat.lt_of_not_ge h
  have hleft:(n.sqrt + 1) * (n.sqrt + 1) ≤ q * (n / q):=
    Nat.mul_le_mul (Nat.succ_le_iff.mpr hq) (Nat.succ_le_iff.mpr hdiv)
  have hright:q * (n / q) ≤ n:= by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self n q
  exact (Nat.not_lt_of_ge (hleft.trans hright)) (Nat.lt_succ_sqrt n)
theorem sD {n q:ℕ} (hq:q ∈ ak n):
    n / q ∈ Finset.Icc 1 n.sqrt:= by
  rw [Finset.mem_Icc]
  have hq':= mem_largePrimes.mp hq
  have hqpos:0 < q:= hq'.2.2.pos
  constructor
  · exact (Nat.le_div_iff_mul_le hqpos).mpr (by simpa using hq'.2.1)
  · exact ea hq'.1
theorem o2 {n q u:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U) (hq:q ∈ ak n) (hu:u ∈ U (n / q)):
    1 ≤ u ∧ u ≤ n.sqrt:= by
  have hu':= hU.1 (n / q) hu
  rw [mem_positiveIcc] at hu'
  exact ⟨hu'.1,hu'.2.trans (ea (mem_largePrimes.mp hq).1)⟩
theorem sb {n q u Q v:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U)
    (hq:q ∈ ak n) (_hu:u ∈ U (n / q))
    (hQ:Q ∈ ak n) (hv:v ∈ U (n / Q))
    (heq:q * u = Q * v):q = Q ∧ u = v:= by
  have hqp:= (mem_largePrimes.mp hq).2.2
  have hQp:= (mem_largePrimes.mp hQ).2.2
  have hvb:= o2 hU hQ hv
  have hqdvd:q ∣ Q * v:= by
    rw [← heq]
    exact ⟨u,rfl⟩
  have hqQ:q ∣ Q:= by
    rcases hqp.dvd_mul.mp hqdvd with hqQ | hqv
    · exact hqQ
    · have hqle:q ≤ v:= Nat.le_of_dvd (Nat.zero_lt_of_lt hvb.1) hqv
      exact False.elim ((not_lt_of_ge (hqle.trans hvb.2)) (mem_largePrimes.mp hq).1)
  have hqeq:q = Q:= (Nat.prime_dvd_prime_iff_eq hqp hQp).mp hqQ
  subst Q
  exact ⟨rfl,Nat.mul_left_cancel hqp.pos heq⟩
theorem dQ {n q r x:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U) (hq:q ∈ ak n)
    (hr:r ∈ ak n) (hx:x ∈ U (n / r)):¬ q ∣ x:= by
  intro hqx
  have hxb:= o2 hU hr hx
  have hqle:q ≤ x:= Nat.le_of_dvd (Nat.zero_lt_of_lt hxb.1) hqx
  exact (Nat.not_lt_of_ge (hqle.trans hxb.2)) (mem_largePrimes.mp hq).1
theorem eK {n q r x s y:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U) (hq:q ∈ ak n)
    (hr:r ∈ ak n) (hx:x ∈ U (n / r))
    (hs:s ∈ ak n) (hy:y ∈ U (n / s))
    (hdiv:q ∣ (r * x) * (s * y)):q = r ∨ q = s:= by
  have hqp:= (mem_largePrimes.mp hq).2.2
  rcases hqp.dvd_mul.mp hdiv with hleft | hright
  · rcases hqp.dvd_mul.mp hleft with hqr | hqx
    · exact Or.inl <| (Nat.prime_dvd_prime_iff_eq hqp
        (mem_largePrimes.mp hr).2.2).mp hqr
    · exact False.elim <| dQ hU hq hr hx hqx
  · rcases hqp.dvd_mul.mp hright with hqs | hqy
    · exact Or.inr <| (Nat.prime_dvd_prime_iff_eq hqp
        (mem_largePrimes.mp hs).2.2).mp hqs
    · exact False.elim <| dQ hU hq hs hy hqy
theorem rn {n q u Q v r x s y:ℕ}
    {U:ℕ → Finset ℕ} (hU:Compatible U)
    (hq:q ∈ ak n) (_hu:u ∈ U (n / q))
    (hQ:Q ∈ ak n) (_hv:v ∈ U (n / Q))
    (hr:r ∈ ak n) (hx:x ∈ U (n / r))
    (hs:s ∈ ak n) (hy:y ∈ U (n / s))
    (hne:q ≠ Q) (hprod:(q * u) * (Q * v) = (r * x) * (s * y)):
    (q = r ∧ Q = s) ∨ (q = s ∧ Q = r):= by
  have hqdvd:q ∣ (r * x) * (s * y):= by
    rw [← hprod]
    exact ⟨u * (Q * v),by ac_rfl⟩
  have hQdvd:Q ∣ (r * x) * (s * y):= by
    rw [← hprod]
    exact ⟨v * (q * u),by ac_rfl⟩
  rcases eK hU hq hr hx hs hy hqdvd with hqr | hqs
  · rcases eK hU hQ hr hx hs hy hQdvd with hQr | hQs
    · exact False.elim <| hne (hqr.trans hQr.symm)
    · exact Or.inl ⟨hqr,hQs⟩
  · rcases eK hU hQ hr hx hs hy hQdvd with hQr | hQs
    · exact Or.inr ⟨hqs,hQr⟩
    · exact False.elim <| hne (hqs.trans hQs.symm)
theorem nL {n q u v s x y:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U)
    (hq:q ∈ ak n) (_hu:u ∈ U (n / q)) (_hv:v ∈ U (n / q))
    (hs:s ∈ ak n) (hx:x ∈ U (n / q)) (hy:y ∈ U (n / s))
    (hprod:(q * u) * (q * v) = (q * x) * (s * y)):q = s:= by
  have hqp:= (mem_largePrimes.mp hq).2.2
  have hcancel:u * (q * v) = x * (s * y):= by
    apply Nat.mul_left_cancel hqp.pos
    calc
      q * (u * (q * v)) = (q * u) * (q * v):= by ac_rfl
      _ = (q * x) * (s * y):= hprod
      _ = q * (x * (s * y)):= by ac_rfl
  have hdiv:q ∣ x * (s * y):= by
    rw [← hcancel]
    exact ⟨u * v,by ac_rfl⟩
  rcases hqp.dvd_mul.mp hdiv with hqx | hqsy
  · exact False.elim <| dQ hU hq hq hx hqx
  · rcases hqp.dvd_mul.mp hqsy with hqs | hqy
    · exact (Nat.prime_dvd_prime_iff_eq hqp (mem_largePrimes.mp hs).2.2).mp hqs
    · exact False.elim <| dQ hU hq hs hy hqy
theorem rW {n q u v r x s y:ℕ}
    {U:ℕ → Finset ℕ} (hU:Compatible U)
    (hq:q ∈ ak n) (hu:u ∈ U (n / q)) (hv:v ∈ U (n / q))
    (hr:r ∈ ak n) (hx:x ∈ U (n / r))
    (hs:s ∈ ak n) (hy:y ∈ U (n / s))
    (hprod:(q * u) * (q * v) = (r * x) * (s * y)):
    r = q ∧ s = q:= by
  have hqdvd:q ∣ (r * x) * (s * y):= by
    rw [← hprod]
    exact ⟨u * (q * v),by ac_rfl⟩
  rcases eK hU hq hr hx hs hy hqdvd with hqr | hqs
  · subst r
    have hlast:= nL hU hq hu hv hs hx hy hprod
    exact ⟨rfl,hlast.symm⟩
  · subst s
    have hprod':(q * u) * (q * v) = (q * y) * (r * x):= by
      calc
        (q * u) * (q * v) = (r * x) * (q * y):= hprod
        _ = (q * y) * (r * x):= by ac_rfl
    have hlast:= nL hU hq hu hv hr hy hx hprod'
    exact ⟨hlast.symm,rfl⟩
theorem pO {q Q u v x y:ℕ}
    (hq:0 < q) (hQ:0 < Q)
    (hprod:(q * u) * (Q * v) = (q * x) * (Q * y)):u * v = x * y:= by
  apply Nat.mul_left_cancel (Nat.mul_pos hq hQ)
  calc
    (q * Q) * (u * v) = (q * u) * (Q * v):= by ac_rfl
    _ = (q * x) * (Q * y):= hprod
    _ = (q * Q) * (x * y):= by ac_rfl
theorem si {q Q u v x y:ℕ}
    (hq:0 < q) (hQ:0 < Q)
    (hprod:(q * u) * (Q * v) = (Q * x) * (q * y)):u * v = y * x:= by
  apply Nat.mul_left_cancel (Nat.mul_pos hq hQ)
  calc
    (q * Q) * (u * v) = (q * u) * (Q * v):= by ac_rfl
    _ = (Q * x) * (q * y):= hprod
    _ = (q * Q) * (y * x):= by ac_rfl
abbrev u0 (n:ℕ) (U:ℕ → Finset ℕ):=
  {a:ℕ // a ∈ ic n U}
noncomputable def mg (n:ℕ) (U:ℕ → Finset ℕ)
    (a:u0 n U):Σ _q:ℕ,ℕ:=
  Classical.choose (Finset.mem_image.mp a.property)
theorem pM (n:ℕ) (U:ℕ → Finset ℕ)
    (a:u0 n U):mg n U a ∈ gb n U:=
  (Classical.choose_spec (Finset.mem_image.mp a.property)).1
theorem nP (n:ℕ) (U:ℕ → Finset ℕ)
    (a:u0 n U):l0 (mg n U a) = a:=
  (Classical.choose_spec (Finset.mem_image.mp a.property)).2
def bW (n:ℕ) (U:ℕ → Finset ℕ) (m:ℕ):
    Finset (ℕ × ℕ):=
  ((ic n U ×ˢ ic n U).filter fun ab =>
    ab.1 < ab.2 ∧ ab.1 * ab.2 = m)
abbrev au (n:ℕ) (U:ℕ → Finset ℕ) (m:ℕ):=
  {ab:ℕ × ℕ // ab ∈ bW n U m}
theorem p1 {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):r.1.1 ∈ ic n U:= by
  exact (Finset.mem_product.mp (Finset.mem_filter.mp r.property).1).1
theorem pj {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):r.1.2 ∈ ic n U:= by
  exact (Finset.mem_product.mp (Finset.mem_filter.mp r.property).1).2
theorem f1 {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):r.1.1 < r.1.2:=
  (Finset.mem_filter.mp r.property).2.1
theorem qq {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):r.1.1 * r.1.2 = m:=
  (Finset.mem_filter.mp r.property).2.2
noncomputable def ad {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):Σ _q:ℕ,ℕ:=
  mg n U ⟨r.1.1,p1 r⟩
noncomputable def af {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):Σ _q:ℕ,ℕ:=
  mg n U ⟨r.1.2,pj r⟩
theorem dC {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):
    ad r ∈ gb n U:=
  pM n U _
theorem da {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):
    af r ∈ gb n U:=
  pM n U _
theorem jY {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):
    (ad r).1 ∈ ak n:=
  (mk_mem_liftParameters.mp (dC r)).1
theorem eS {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):
    (ad r).2 ∈ U (n / (ad r).1):=
  (mk_mem_liftParameters.mp (dC r)).2
theorem vv {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):
    (af r).1 ∈ ak n:=
  (mk_mem_liftParameters.mp (da r)).1
theorem es {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):
    (af r).2 ∈ U (n / (af r).1):=
  (mk_mem_liftParameters.mp (da r)).2
theorem mw {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):
    l0 (ad r) = r.1.1:=
  nP n U _
theorem lA {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):
    l0 (af r) = r.1.2:=
  nP n U _
theorem aY {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):
    l0 (ad r) * l0 (af r) = m:= by
  rw [mw,lA]
  exact qq r
noncomputable def cR {n m:ℕ} {U:ℕ → Finset ℕ}
    (q:ℕ) (r:au n U m):ℕ × ℕ:=
  if (ad r).1 = q then
    ((ad r).2,(af r).2)
  else
    ((af r).2,(ad r).2)
theorem di {n m:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U) (b r:au n U m)
    (hne:(ad b).1 ≠ (af b).1):
    ((ad r).1 = (ad b).1 ∧
      (af r).1 = (af b).1) ∨
    ((ad r).1 = (af b).1 ∧
      (af r).1 = (ad b).1):= by
  have hbL:= mk_mem_liftParameters.mp (dC b)
  have hbR:= mk_mem_liftParameters.mp (da b)
  have hrL:= mk_mem_liftParameters.mp (dC r)
  have hrR:= mk_mem_liftParameters.mp (da r)
  have hprod:
      ((ad b).1 * (ad b).2) *
          ((af b).1 * (af b).2) =
        ((ad r).1 * (ad r).2) *
          ((af r).1 * (af r).2):= by
    exact (aY b).trans
      (aY r).symm
  rcases rn hU
      hbL.1 hbL.2 hbR.1 hbR.2 hrL.1 hrL.2 hrR.1 hrR.2 hne hprod with
    hsame | hswap
  · exact Or.inl ⟨hsame.1.symm,hsame.2.symm⟩
  · exact Or.inr ⟨hswap.2.symm,hswap.1.symm⟩
theorem tT {n m:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U) (b r:au n U m)
    (hne:(ad b).1 ≠ (af b).1):
    cR (ad b).1 r ∈
      ((U (n / (ad b).1) ×ˢ
          U (n / (af b).1)).filter fun uv =>
        uv.1 * uv.2 = (ad b).2 * (af b).2):= by
  have hbL:= mk_mem_liftParameters.mp (dC b)
  have hbR:= mk_mem_liftParameters.mp (da b)
  have hrL:= mk_mem_liftParameters.mp (dC r)
  have hrR:= mk_mem_liftParameters.mp (da r)
  have hprod:
      ((ad b).1 * (ad b).2) *
          ((af b).1 * (af b).2) =
        ((ad r).1 * (ad r).2) *
          ((af r).1 * (af r).2):= by
    exact (aY b).trans
      (aY r).symm
  have horient:= di hU b r hne
  by_cases hleft:(ad r).1 = (ad b).1
  · rw [cR,if_pos hleft]
    rcases horient with hsame | hswap
    · apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_product.mpr
        constructor
        · have hmem:= eS r
          rw [hleft] at hmem
          exact hmem
        · have hmem:= es r
          rw [hsame.2] at hmem
          exact hmem
      · apply (pO (q:= (ad b).1)
          (Q:= (af b).1)
          (u:= (ad b).2) (v:= (af b).2)
          (x:= (ad r).2) (y:= (af r).2)
          (mem_largePrimes.mp hbL.1).2.2.pos
          (mem_largePrimes.mp hbR.1).2.2.pos ?_).symm
        simpa only [hleft,hsame.2] using hprod
    · exact False.elim <| hne (hleft.symm.trans hswap.1)
  · rw [cR,if_neg hleft]
    rcases horient with hsame | hswap
    · exact False.elim <| hleft hsame.1
    · apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_product.mpr
        constructor
        · have hmem:= es r
          rw [hswap.2] at hmem
          exact hmem
        · have hmem:= eS r
          rw [hswap.1] at hmem
          exact hmem
      · apply (si (q:= (ad b).1)
          (Q:= (af b).1)
          (u:= (ad b).2) (v:= (af b).2)
          (x:= (ad r).2) (y:= (af r).2)
          (mem_largePrimes.mp hbL.1).2.2.pos
          (mem_largePrimes.mp hbR.1).2.2.pos ?_).symm
        simpa only [hswap.1,hswap.2] using hprod
theorem dg {n m:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U) (b r:au n U m)
    (hne:(ad b).1 ≠ (af b).1)
    (hleft:(ad r).1 = (ad b).1):
    (ad r).1 = (ad b).1 ∧
      (af r).1 = (af b).1:= by
  refine ⟨hleft,?_⟩
  rcases di hU b r hne with hsame | hswap
  · exact hsame.2
  · exact False.elim <| hne (hleft.symm.trans hswap.1)
theorem de {n m:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U) (b r:au n U m)
    (hne:(ad b).1 ≠ (af b).1)
    (hleft:(ad r).1 ≠ (ad b).1):
    (ad r).1 = (af b).1 ∧
      (af r).1 = (ad b).1:= by
  rcases di hU b r hne with hsame | hswap
  · exact False.elim <| hleft hsame.1
  · exact hswap
theorem aX {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):
    r.1.1 = (ad r).1 * (ad r).2:= by
  calc
    r.1.1 = l0 (ad r):= (mw r).symm
    _ = (ad r).1 * (ad r).2:= rfl
theorem aV {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):
    r.1.2 = (af r).1 * (af r).2:= by
  calc
    r.1.2 = l0 (af r):= (lA r).symm
    _ = (af r).1 * (af r).2:= rfl
theorem pZ {n m:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U) (b:au n U m)
    (hne:(ad b).1 ≠ (af b).1):
    Function.Injective (fun r:au n U m =>
      cR (n:= n) (m:= m) (U:= U) (ad b).1 r):= by
  intro r s hcode
  by_cases hr:(ad r).1 = (ad b).1
  · have hrp:= dg hU b r hne hr
    by_cases hs:(ad s).1 = (ad b).1
    · have hsp:= dg hU b s hne hs
      have hc1:= congrArg Prod.fst hcode
      have hc2:= congrArg Prod.snd hcode
      simp only [cR,if_pos hr,if_pos hs] at hc1 hc2
      apply Subtype.ext
      apply Prod.ext
      · calc
          r.1.1 = (ad r).1 * (ad r).2:=
            aX r
          _ = (ad b).1 * (ad r).2:= by rw [hrp.1]
          _ = (ad b).1 * (ad s).2:= by rw [hc1]
          _ = (ad s).1 * (ad s).2:= by rw [hsp.1]
          _ = s.1.1:= (aX s).symm
      · calc
          r.1.2 = (af r).1 * (af r).2:=
            aV r
          _ = (af b).1 * (af r).2:= by rw [hrp.2]
          _ = (af b).1 * (af s).2:= by rw [hc2]
          _ = (af s).1 * (af s).2:= by rw [hsp.2]
          _ = s.1.2:= (aV s).symm
    · have hsp:= de hU b s hne hs
      have hc1:= congrArg Prod.fst hcode
      have hc2:= congrArg Prod.snd hcode
      simp only [cR,if_pos hr,if_neg hs] at hc1 hc2
      have hcross1:r.1.1 = s.1.2:= by
        calc
          r.1.1 = (ad r).1 * (ad r).2:=
            aX r
          _ = (ad b).1 * (ad r).2:= by rw [hrp.1]
          _ = (ad b).1 * (af s).2:= by rw [hc1]
          _ = (af s).1 * (af s).2:= by rw [hsp.2]
          _ = s.1.2:= (aV s).symm
      have hcross2:r.1.2 = s.1.1:= by
        calc
          r.1.2 = (af r).1 * (af r).2:=
            aV r
          _ = (af b).1 * (af r).2:= by rw [hrp.2]
          _ = (af b).1 * (ad s).2:= by rw [hc2]
          _ = (ad s).1 * (ad s).2:= by rw [hsp.1]
          _ = s.1.1:= (aX s).symm
      have hrlt:= f1 r
      have hslt:= f1 s
      omega
  · have hrp:= de hU b r hne hr
    by_cases hs:(ad s).1 = (ad b).1
    · have hsp:= dg hU b s hne hs
      have hc1:= congrArg Prod.fst hcode
      have hc2:= congrArg Prod.snd hcode
      simp only [cR,if_neg hr,if_pos hs] at hc1 hc2
      have hcross1:r.1.2 = s.1.1:= by
        calc
          r.1.2 = (af r).1 * (af r).2:=
            aV r
          _ = (ad b).1 * (af r).2:= by rw [hrp.2]
          _ = (ad b).1 * (ad s).2:= by rw [hc1]
          _ = (ad s).1 * (ad s).2:= by rw [hsp.1]
          _ = s.1.1:= (aX s).symm
      have hcross2:r.1.1 = s.1.2:= by
        calc
          r.1.1 = (ad r).1 * (ad r).2:=
            aX r
          _ = (af b).1 * (ad r).2:= by rw [hrp.1]
          _ = (af b).1 * (af s).2:= by rw [hc2]
          _ = (af s).1 * (af s).2:= by rw [hsp.2]
          _ = s.1.2:= (aV s).symm
      have hrlt:= f1 r
      have hslt:= f1 s
      omega
    · have hsp:= de hU b s hne hs
      have hc1:= congrArg Prod.fst hcode
      have hc2:= congrArg Prod.snd hcode
      simp only [cR,if_neg hr,if_neg hs] at hc1 hc2
      apply Subtype.ext
      apply Prod.ext
      · calc
          r.1.1 = (ad r).1 * (ad r).2:=
            aX r
          _ = (af b).1 * (ad r).2:= by rw [hrp.1]
          _ = (af b).1 * (ad s).2:= by rw [hc2]
          _ = (ad s).1 * (ad s).2:= by rw [hsp.1]
          _ = s.1.1:= (aX s).symm
      · calc
          r.1.2 = (af r).1 * (af r).2:=
            aV r
          _ = (ad b).1 * (af r).2:= by rw [hrp.2]
          _ = (ad b).1 * (af s).2:= by rw [hc1]
          _ = (af s).1 * (af s).2:= by rw [hsp.2]
          _ = s.1.2:= (aV s).symm
theorem ix {n m:ℕ}
    {U:ℕ → Finset ℕ} (hU:Compatible U)
    (b:au n U m)
    (hne:(ad b).1 ≠ (af b).1):
    (bW n U m).card ≤ 2:= by
  classical
  let target:Finset (ℕ × ℕ):=
    ((U (n / (ad b).1) ×ˢ
        U (n / (af b).1)).filter fun uv =>
      uv.1 * uv.2 = (ad b).2 * (af b).2)
  let code:au n U m → {uv:ℕ × ℕ // uv ∈ target}:=
    fun r => ⟨cR (ad b).1 r,by
      simpa [target] using tT hU b r hne⟩
  have hcode:Function.Injective code:= by
    intro r s hrs
    apply pZ hU b hne
    exact congrArg Subtype.val hrs
  have hcard:= Fintype.card_le_of_injective code hcode
  rw [Fintype.card_coe,Fintype.card_coe] at hcard
  calc
    (bW n U m).card ≤ target.card:= hcard
    _ = aw
        (U (n / (ad b).1))
        (U (n / (af b).1))
        ((ad b).2 * (af b).2):= by
          rfl
    _ ≤ 2:= hU.2 _ _ _
noncomputable def e8 {n m:ℕ} {U:ℕ → Finset ℕ}
    (r:au n U m):ℕ × ℕ:=
  ((ad r).2,(af r).2)
theorem c6 {n m:ℕ}
    {U:ℕ → Finset ℕ} (hU:Compatible U)
    (b r:au n U m)
    (heq:(ad b).1 = (af b).1):
    (ad r).1 = (ad b).1 ∧
      (af r).1 = (ad b).1:= by
  have hbRv:= es b
  rw [← heq] at hbRv
  have hprod:
      ((ad b).1 * (ad b).2) *
          ((ad b).1 * (af b).2) =
        ((ad r).1 * (ad r).2) *
          ((af r).1 * (af r).2):= by
    have h:= (aY b).trans
      (aY r).symm
    change
      ((ad b).1 * (ad b).2) *
          ((af b).1 * (af b).2) =
        ((ad r).1 * (ad r).2) *
          ((af r).1 * (af r).2) at h
    rw [← heq] at h
    exact h
  exact rW hU
    (jY b) (eS b) hbRv
    (jY r) (eS r)
    (vv r) (es r) hprod
theorem kX {n m:ℕ}
    {U:ℕ → Finset ℕ} (hU:Compatible U)
    (b r:au n U m)
    (heq:(ad b).1 = (af b).1):
    e8 r ∈
      ((U (n / (ad b).1) ×ˢ
          U (n / (ad b).1)).filter fun uv =>
        uv.1 * uv.2 = (ad b).2 * (af b).2):= by
  have hrp:= c6 hU b r heq
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_product.mpr
    constructor
    · have hmem:= eS r
      rw [hrp.1] at hmem
      exact hmem
    · have hmem:= es r
      rw [hrp.2] at hmem
      exact hmem
  · have hprod:
        ((ad b).1 * (ad b).2) *
            ((ad b).1 * (af b).2) =
          ((ad b).1 * (ad r).2) *
            ((ad b).1 * (af r).2):= by
      have h:= (aY b).trans
        (aY r).symm
      change
        ((ad b).1 * (ad b).2) *
            ((af b).1 * (af b).2) =
          ((ad r).1 * (ad r).2) *
            ((af r).1 * (af r).2) at h
      rw [← heq,hrp.1,hrp.2] at h
      exact h
    exact (pO
      (mem_largePrimes.mp (jY b)).2.2.pos
      (mem_largePrimes.mp (jY b)).2.2.pos hprod).symm
theorem iv {n m:ℕ}
    {U:ℕ → Finset ℕ} (hU:Compatible U)
    (b:au n U m)
    (heq:(ad b).1 = (af b).1):
    Function.Injective (fun r:au n U m => e8 r):= by
  intro r s hcode
  have hrp:= c6 hU b r heq
  have hsp:= c6 hU b s heq
  have hc1:= congrArg Prod.fst hcode
  have hc2:= congrArg Prod.snd hcode
  simp only [e8] at hc1 hc2
  apply Subtype.ext
  apply Prod.ext
  · calc
      r.1.1 = (ad r).1 * (ad r).2:=
        aX r
      _ = (ad b).1 * (ad r).2:= by rw [hrp.1]
      _ = (ad b).1 * (ad s).2:= by rw [hc1]
      _ = (ad s).1 * (ad s).2:= by rw [hsp.1]
      _ = s.1.1:= (aX s).symm
  · calc
      r.1.2 = (af r).1 * (af r).2:=
        aV r
      _ = (ad b).1 * (af r).2:= by rw [hrp.2]
      _ = (ad b).1 * (af s).2:= by rw [hc2]
      _ = (af s).1 * (af s).2:= by rw [hsp.2]
      _ = s.1.2:= (aV s).symm
theorem iw {n m:ℕ}
    {U:ℕ → Finset ℕ} (hU:Compatible U)
    (b:au n U m)
    (heq:(ad b).1 = (af b).1):
    (bW n U m).card ≤ 2:= by
  classical
  let target:Finset (ℕ × ℕ):=
    ((U (n / (ad b).1) ×ˢ
        U (n / (ad b).1)).filter fun uv =>
      uv.1 * uv.2 = (ad b).2 * (af b).2)
  let code:au n U m → {uv:ℕ × ℕ // uv ∈ target}:=
    fun r => ⟨e8 r,by
      simpa [target] using kX hU b r heq⟩
  have hcode:Function.Injective code:= by
    intro r s hrs
    apply iv hU b heq
    exact congrArg Subtype.val hrs
  have hcard:= Fintype.card_le_of_injective code hcode
  rw [Fintype.card_coe,Fintype.card_coe] at hcard
  calc
    (bW n U m).card ≤ target.card:= hcard
    _ = aw
        (U (n / (ad b).1))
        (U (n / (ad b).1))
        ((ad b).2 * (af b).2):= by
          rfl
    _ ≤ 2:= hU.2 _ _ _
theorem ph {n:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U):ic n U ⊆ ah n:= by
  intro a ha
  rcases x3.mp ha with ⟨q,u,hq,hu,rfl⟩
  rw [mem_positiveIcc]
  have hub:= (mem_positiveIcc.mp (hU.1 (n / q) hu))
  have hqpos:0 < q:= (mem_largePrimes.mp hq).2.2.pos
  constructor
  · exact Nat.mul_pos hqpos hub.1
  · have:u * q ≤ n:= (Nat.le_div_iff_mul_le hqpos).mp hub.2
    simpa [Nat.mul_comm] using this
theorem wY {n:ℕ} {U:ℕ → Finset ℕ} (hU:Compatible U):
    Set.InjOn l0 (gb n U):= by
  rintro ⟨q,u⟩ hqu ⟨Q,v⟩ hQv heq
  have h:= sb hU
    (mk_mem_liftParameters.mp hqu).1 (mk_mem_liftParameters.mp hqu).2
    (mk_mem_liftParameters.mp hQv).1 (mk_mem_liftParameters.mp hQv).2 heq
  cases h.1
  cases h.2
  rfl
theorem pA {n:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U):
    (ic n U).card = ∑ q ∈ ak n,(U (n / q)).card:= by
  classical
  rw [ic,Finset.card_image_iff.mpr (wY hU)]
  exact Finset.card_sigma _ _
theorem cI (n:ℕ) (U:ℕ → Finset ℕ):
    (∑ q ∈ ak n,(U (n / q)).card) = bd n U:= by
  classical
  let indices:= Finset.Icc 1 n.sqrt
  have hmaps:∀ q ∈ ak n,n / q ∈ indices:= by
    intro q hq
    simpa [indices] using sD hq
  calc
    ∑ q ∈ ak n,(U (n / q)).card =
        ∑ j ∈ indices,
          ∑ q ∈ ak n with n / q = j,(U j).card:= by
            symm
            exact Finset.sum_fiberwise_of_maps_to' hmaps (fun j => (U j).card)
    _ = ∑ j ∈ indices,ao n j * (U j).card:= by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_const_nat (m:= (U j).card) (fun _ _ => rfl)]
      congr 1
      simp only [ao,ak]
      congr 1
      ext q
      simp [and_assoc,and_left_comm,and_comm]
    _ = bd n U:= by
      simp [bd,indices]
theorem pB {n:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U):
    (ic n U).card = bd n U:= by
  rw [pA hU,cI]
theorem og {n m:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U):(bW n U m).card ≤ 2:= by
  classical
  by_cases hempty:bW n U m = ∅
  · simp [hempty]
  · obtain ⟨ab,hab⟩:= Finset.nonempty_iff_ne_empty.mpr hempty
    let b:au n U m:= ⟨ab,hab⟩
    by_cases hne:(ad b).1 ≠ (af b).1
    · exact ix hU b hne
    · exact iw hU b (not_ne_iff.mp hne)
theorem wX {n:ℕ} {U:ℕ → Finset ℕ} (hU:Compatible U):
    Admissible n (ic n U):= by
  constructor
  · exact ph hU
  · intro m
    change (bW n U m).card ≤ 2
    exact og hU
theorem od {n:ℕ} {U:ℕ → Finset ℕ}
    (hU:Compatible U):bd n U ≤ g3 n:= by
  calc
    bd n U = (ic n U).card:= (pB hU).symm
    _ ≤ g3 n:= y6 (wX hU)
theorem wS (n:ℕ):G n ≤ g3 n:= by
  obtain ⟨U,hU,hscore⟩:= xR n
  calc
    G n = bd n U:= hscore.symm
    _ ≤ g3 n:= od hU
alias G_le_g3:= wS
end Erdos796
namespace Erdos796
open Filter Topology
def cY (J j:ℕ):Finset ℕ:=
  (Finset.Ioc J j).filter Nat.Prime
def ai (J:ℕ) (U:ℕ → Finset ℕ) (j:ℕ):Finset ℕ:=
  if j ≤ J then U j else U J ∪ cY J j
@[simp] theorem canonicalExtension_of_le {J j:ℕ} {U:ℕ → Finset ℕ}
    (hj:j ≤ J):ai J U j = U j:= by
  simp [ai,hj]
@[simp] theorem canonicalExtension_of_lt {J j:ℕ} {U:ℕ → Finset ℕ}
    (hj:J < j):ai J U j = U J ∪ cY J j:= by
  have hnot:¬j ≤ J:= Nat.not_le_of_lt hj
  simp [ai,hnot]
theorem ce {J j p:ℕ}:
    p ∈ cY J j ↔ J < p ∧ p ≤ j ∧ p.Prime:= by
  simp [cY,and_assoc]
theorem vz {J j:ℕ}:
    cY J j = Nat.primesLE j \ Nat.primesLE J:= by
  ext p
  simp only [ce,Finset.mem_sdiff,Nat.mem_primesLE]
  constructor
  · rintro ⟨hJp,hpj,hp⟩
    exact ⟨⟨hpj,hp⟩,fun h => (Nat.not_le_of_lt hJp) h.1⟩
  · rintro ⟨⟨hpj,hp⟩,hnot⟩
    have hJp:J < p:= by
      by_contra h
      exact hnot ⟨Nat.le_of_not_gt h,hp⟩
    exact ⟨hJp,hpj,hp⟩
theorem q2 {J j:ℕ} (hJj:J ≤ j):
    (cY J j).card = Nat.primeCounting j - Nat.primeCounting J:= by
  rw [vz]
  rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono hJj)]
  simp
theorem wy {J j:ℕ} {U:ℕ → Finset ℕ}
    (hU:U J ⊆ ah J):
    Disjoint (U J) (cY J j):= by
  refine Finset.disjoint_left.mpr ?_
  intro x hxU hxP
  have hxle:x ≤ J:= (mem_positiveIcc.mp (hU hxU)).2
  have hxgt:J < x:= (ce.mp hxP).1
  omega
theorem ry {J:ℕ} {U:ℕ → Finset ℕ}
    (hU:a8 J U) (j:ℕ):
    ai J U j ⊆ ah j:= by
  by_cases hj:j ≤ J
  · simpa [ai,hj] using hU.1 j hj
  · rw [canonicalExtension_of_lt (Nat.lt_of_not_ge hj)]
    intro x hx
    rcases Finset.mem_union.mp hx with hxOld | hxNew
    · have hxIcc:= mem_positiveIcc.mp (hU.1 J le_rfl hxOld)
      exact mem_positiveIcc.mpr ⟨hxIcc.1,hxIcc.2.trans (Nat.le_of_lt (Nat.lt_of_not_ge hj))⟩
    · have hp:= ce.mp hxNew
      exact mem_positiveIcc.mpr ⟨hp.2.2.one_le,hp.2.1⟩
theorem sK {J j:ℕ} {U:ℕ → Finset ℕ}
    (hJj:J < j) (hU:U J ⊆ ah J):
    (ai J U j).card =
      (U J).card + (Nat.primeCounting j - Nat.primeCounting J):= by
  rw [canonicalExtension_of_lt hJj]
  rw [Finset.card_union_of_disjoint (wy hU)]
  rw [q2 hJj.le]
theorem i5 {J j:ℕ} {U:ℕ → Finset ℕ}
    (hJj:J < j) (hU:U J ⊆ ah J):
    dw (ai J U) j = dw U J:= by
  rw [dw,dw,sK hJj hU]
  have hπ:Nat.primeCounting J ≤ Nat.primeCounting j:=
    Nat.monotone_primeCounting hJj.le
  push_cast [Nat.cast_sub hπ]
  ring
theorem gd {J j:ℕ} {U:ℕ → Finset ℕ}
    (hJj:J < j) (hU:U J ⊆ ah J):
    a9 (ai J U) j = a9 U J:= by
  simp only [a9,i5 hJj hU]
theorem t0 (j:ℕ) (hj:0 < j):
    cofactorWeight j =
      (1:ℝ) / j - 1 / (j + 1:ℕ):= by
  have hj0:(j:ℝ) ≠ 0:= by positivity
  have hj10:((j + 1:ℕ):ℝ) ≠ 0:= by positivity
  rw [cofactorWeight]
  field_simp
  push_cast
  ring
noncomputable def ef (J N:ℕ):ℝ:=
  ∑ k ∈ Finset.range N,cofactorWeight (J + 1 + k)
theorem nn (J N:ℕ):
    ef J N =
      (1:ℝ) / (J + 1:ℕ) - 1 / (J + N + 1:ℕ):= by
  induction N with
  | zero => simp [ef]
  | succ N ih =>
      rw [ef,Finset.sum_range_succ,← ef,ih]
      rw [t0 (J + 1 + N) (by omega)]
      push_cast
      ring
theorem ew (j:ℕ):0 ≤ cofactorWeight j:= by
  rw [cofactorWeight]
  positivity
theorem pN (J:ℕ):
    HasSum (fun k:ℕ => cofactorWeight (J + 1 + k))
      ((1:ℝ) / (J + 1:ℕ)):= by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun k => ew (J + 1 + k))]
  change Tendsto (fun N:ℕ => ef J N) atTop
    (𝓝 ((1:ℝ) / (J + 1:ℕ)))
  have hinv:Tendsto (fun N:ℕ => (1:ℝ) / (J + N + 1:ℕ)) atTop (𝓝 0):= by
    have h:= (tendsto_one_div_atTop_nhds_zero_nat (𝕜:= ℝ)).comp
      (tendsto_add_atTop_nat (J + 1))
    exact h.congr' (Eventually.of_forall fun N => by
      norm_num [Nat.cast_add]
      ring)
  have hlim:Tendsto
      (fun N:ℕ => (1:ℝ) / (J + 1:ℕ) - 1 / (J + N + 1:ℕ))
      atTop (𝓝 ((1:ℝ) / (J + 1:ℕ))):= by
    have hconst:Tendsto
        (fun _:ℕ => (1:ℝ) / (J + 1:ℕ)) atTop
        (𝓝 ((1:ℝ) / (J + 1:ℕ))):= tendsto_const_nhds
    simpa using hconst.sub hinv
  exact hlim.congr' (Eventually.of_forall fun N => (nn J N).symm)
end Erdos796
namespace Erdos796
open scoped BigOperators Nat.Prime
def jn:ℕ → Finset ℕ:= fun _ => {1}
def eF (n:ℕ):ℕ:=
  ∑ j ∈ Finset.Icc 1 n.sqrt,
    ao n j * (1 + Nat.primeCounting j)
def ei (n:ℕ):Finset (ℕ × ℕ):=
  (Nat.primesLE n ×ˢ Nat.primesLE n).filter fun pq =>
    pq.1 ≤ pq.2 ∧ pq.1 * pq.2 ≤ n
def a6 (n:ℕ):ℕ:= (ei n).card
theorem sc (n:ℕ):
    ak n = cY n.sqrt n:= rfl
theorem wA (n:ℕ):
    (ak n).card =
      Nat.primeCounting n - Nat.primeCounting n.sqrt:= by
  rw [sc]
  exact q2 (Nat.sqrt_le_self n)
theorem ty (n:ℕ):
    (∑ j ∈ Finset.Icc 1 n.sqrt,ao n j) =
      Nat.primeCounting n - Nat.primeCounting n.sqrt:= by
  have hregroup:= cI n jn
  have hleft:
      (∑ q ∈ ak n,(jn (n / q)).card) =
        (ak n).card:= by
    simp [jn]
  have hright:
      bd n jn =
        ∑ j ∈ Finset.Icc 1 n.sqrt,ao n j:= by
    simp [bd,jn]
  rw [hleft,hright] at hregroup
  exact hregroup.symm.trans (wA n)
end Erdos796
namespace Erdos796
open scoped BigOperators Nat.Prime
def b6 (n:ℕ):Finset (ℕ × ℕ):=
  (Nat.primesLE n.sqrt ×ˢ Nat.primesLE n.sqrt).filter fun pq => pq.1 ≤ pq.2
def eJ (n:ℕ):Finset (Σ _q:ℕ,ℕ):=
  (ak n).sigma fun q => Nat.primesLE (n / q)
def cM (n:ℕ):Finset (ℕ × ℕ):=
  (eJ n).image fun qp => (qp.2,qp.1)
@[simp] theorem mem_smallSemiprimePairs {n p q:ℕ}:
    (p,q) ∈ b6 n ↔
      p.Prime ∧ p ≤ n.sqrt ∧ q.Prime ∧ q ≤ n.sqrt ∧ p ≤ q:= by
  simp [b6,Nat.mem_primesLE,and_assoc,and_left_comm,
    and_comm]
@[simp] theorem mem_largeSemiprimeParameters {n q p:ℕ}:
    (⟨q,p⟩:Σ _q:ℕ,ℕ) ∈ eJ n ↔
      q ∈ ak n ∧ p ∈ Nat.primesLE (n / q):= by
  simp [eJ]
@[simp] theorem mem_largeSemiprimePairs {n p q:ℕ}:
    (p,q) ∈ cM n ↔
      q ∈ ak n ∧ p ∈ Nat.primesLE (n / q):= by
  classical
  constructor
  · intro hpq
    rcases Finset.mem_image.mp hpq with ⟨⟨r,a⟩,hra,heq⟩
    have hr:r ∈ ak n ∧ a ∈ Nat.primesLE (n / r):=
      mem_largeSemiprimeParameters.mp hra
    have hap:a = p:= congrArg Prod.fst heq
    have hrq:r = q:= congrArg Prod.snd heq
    simpa [hap,hrq] using hr
  · rintro ⟨hq,hp⟩
    exact Finset.mem_image.mpr
      ⟨⟨q,p⟩,mem_largeSemiprimeParameters.mpr ⟨hq,hp⟩,rfl⟩
theorem fN (n:ℕ):
    Disjoint (b6 n) (cM n):= by
  rw [Finset.disjoint_left]
  intro pq hsmall hlarge
  rcases pq with ⟨p,q⟩
  have hs:= mem_smallSemiprimePairs.mp hsmall
  have hl:= mem_largeSemiprimePairs.mp hlarge
  exact (Nat.not_lt_of_ge hs.2.2.2.1) (mem_largePrimes.mp hl.1).1
theorem fA (n:ℕ):
    ei n = b6 n ∪ cM n:= by
  classical
  ext pq
  rcases pq with ⟨p,q⟩
  simp only [ei,Finset.mem_filter,Finset.mem_product,
    Finset.mem_union,mem_smallSemiprimePairs,mem_largeSemiprimePairs]
  constructor
  · rintro ⟨⟨hp,hq⟩,hpq,hprod⟩
    by_cases hqs:q ≤ n.sqrt
    · left
      exact ⟨(Nat.mem_primesLE.mp hp).2,
        hpq.trans hqs,
        (Nat.mem_primesLE.mp hq).2,hqs,hpq⟩
    · right
      have hqprime:= (Nat.mem_primesLE.mp hq).2
      have hqpos:0 < q:= hqprime.pos
      exact ⟨mem_largePrimes.mpr
          ⟨Nat.lt_of_not_ge hqs,(Nat.mem_primesLE.mp hq).1,hqprime⟩,
        Nat.mem_primesLE.mpr ⟨
          (Nat.le_div_iff_mul_le hqpos).mpr hprod,
          (Nat.mem_primesLE.mp hp).2⟩⟩
  · rintro (hsmall | hlarge)
    · rcases hsmall with ⟨hpprime,hps,hqprime,hqs,hpq⟩
      have hsle:n.sqrt ≤ n:= Nat.sqrt_le_self n
      exact ⟨⟨Nat.mem_primesLE.mpr ⟨hps.trans hsle,hpprime⟩,
          Nat.mem_primesLE.mpr ⟨hqs.trans hsle,hqprime⟩⟩,
        hpq,
        (Nat.mul_le_mul hps hqs).trans (Nat.sqrt_le n)⟩
    · rcases hlarge with ⟨hq,hp⟩
      have hq':= mem_largePrimes.mp hq
      have hp':= Nat.mem_primesLE.mp hp
      have hqpos:0 < q:= hq'.2.2.pos
      have hpqprod:p * q ≤ n:= (Nat.le_div_iff_mul_le hqpos).mp hp'.1
      have hpqorder:p ≤ q:= by
        exact hp'.1.trans (ea hq'.1) |>.trans hq'.1.le
      have hpleprod:p ≤ p * q:= Nat.le_mul_of_pos_right p hqpos
      exact ⟨⟨Nat.mem_primesLE.mpr ⟨hpleprod.trans hpqprod,hp'.2⟩,
          Nat.mem_primesLE.mpr ⟨hq'.2.1,hq'.2.2⟩⟩,
        hpqorder,hpqprod⟩
theorem u2:
    Set.InjOn (fun pq:ℕ × ℕ => s(pq.1,pq.2))
      {pq:ℕ × ℕ | pq.1 ≤ pq.2}:= by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
  rw [Sym2.mk_eq_mk_iff] at heq
  rcases heq with heq | heq
  · exact heq
  · have hac:a = d:= congrArg Prod.fst heq
    have hbc:b = c:= congrArg Prod.snd heq
    subst d
    subst c
    have hab':a = b:= Nat.le_antisymm hab hcd
    subst b
    rfl
theorem rm (n:ℕ):
    (b6 n).image (fun pq => s(pq.1,pq.2)) =
      (Nat.primesLE n.sqrt).sym2:= by
  classical
  ext z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨⟨p,q⟩,hpq,rfl⟩
    exact Finset.mk_mem_sym2_iff.mpr
      ⟨Nat.mem_primesLE.mpr
          ⟨(mem_smallSemiprimePairs.mp hpq).2.1,
            (mem_smallSemiprimePairs.mp hpq).1⟩,
        Nat.mem_primesLE.mpr
          ⟨(mem_smallSemiprimePairs.mp hpq).2.2.2.1,
            (mem_smallSemiprimePairs.mp hpq).2.2.1⟩⟩
  · intro hz
    induction z using Sym2.inductionOn with
    | _ p q =>
      have hpq:= Finset.mk_mem_sym2_iff.mp hz
      rcases le_total p q with hpqle | hqple
      · exact Finset.mem_image.mpr ⟨(p,q),
          mem_smallSemiprimePairs.mpr
            ⟨(Nat.mem_primesLE.mp hpq.1).2,
              (Nat.mem_primesLE.mp hpq.1).1,
              (Nat.mem_primesLE.mp hpq.2).2,
              (Nat.mem_primesLE.mp hpq.2).1,hpqle⟩,
          rfl⟩
      · exact Finset.mem_image.mpr ⟨(q,p),
          mem_smallSemiprimePairs.mpr
            ⟨(Nat.mem_primesLE.mp hpq.2).2,
              (Nat.mem_primesLE.mp hpq.2).1,
              (Nat.mem_primesLE.mp hpq.1).2,
              (Nat.mem_primesLE.mp hpq.1).1,hqple⟩,
          Sym2.eq_swap⟩
theorem lH (n:ℕ):
    (b6 n).card =
      Nat.primeCounting n.sqrt * (Nat.primeCounting n.sqrt + 1) / 2:= by
  classical
  have himage:
      ((b6 n).image (fun pq => s(pq.1,pq.2))).card =
        (b6 n).card:= by
    rw [Finset.card_image_iff.mpr]
    intro a ha b hb hab
    exact u2
      (by simpa using (mem_smallSemiprimePairs.mp ha).2.2.2.2)
      (by simpa using (mem_smallSemiprimePairs.mp hb).2.2.2.2) hab
  rw [rm,Finset.card_sym2] at himage
  rw [← himage,Nat.primesLE_card_eq_primeCounting,Nat.choose_two_right]
  simp [Nat.mul_comm]
theorem sl (n:ℕ):
    (cM n).card =
      ∑ j ∈ Finset.Icc 1 n.sqrt,
        ao n j * Nat.primeCounting j:= by
  classical
  have hinj:Function.Injective
      (fun qp:Σ _q:ℕ,ℕ => (qp.2,qp.1)):= by
    rintro ⟨q,p⟩ ⟨r,a⟩ h
    cases h
    rfl
  calc
    (cM n).card = (eJ n).card:= by
      rw [cM,Finset.card_image_iff.mpr]
      exact fun _ _ _ _ h => hinj h
    _ = ∑ q ∈ ak n,(Nat.primesLE (n / q)).card:= by
      exact Finset.card_sigma _ _
    _ = ∑ q ∈ ak n,Nat.primeCounting (n / q):= by simp
    _ = ∑ j ∈ Finset.Icc 1 n.sqrt,
        ao n j * Nat.primeCounting j:= by
      simpa [bd] using
        (cI n (fun j => Nat.primesLE j))
theorem mG (n:ℕ):
    (∑ j ∈ Finset.Icc 1 n.sqrt,
        ao n j * Nat.primeCounting j) =
      a6 n -
        Nat.primeCounting n.sqrt * (Nat.primeCounting n.sqrt + 1) / 2:= by
  have hcard:
      a6 n =
        (b6 n).card + (cM n).card:= by
    rw [a6,fA,
      Finset.card_union_of_disjoint (fN n)]
  rw [lH,sl] at hcard
  omega
end Erdos796
namespace Erdos796
open scoped BigOperators Nat.Prime
theorem nJ (n:ℕ):
    eF n =
      (Nat.primeCounting n - Nat.primeCounting n.sqrt) +
      (a6 n -
        Nat.primeCounting n.sqrt *
          (Nat.primeCounting n.sqrt + 1) / 2):= by
  unfold eF
  calc
    (∑ j ∈ Finset.Icc 1 n.sqrt,
        ao n j * (1 + Nat.primeCounting j)) =
        ∑ j ∈ Finset.Icc 1 n.sqrt,
          (ao n j +
            ao n j * Nat.primeCounting j):= by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.mul_add,Nat.mul_one]
    _ = (∑ j ∈ Finset.Icc 1 n.sqrt,ao n j) +
        ∑ j ∈ Finset.Icc 1 n.sqrt,
          ao n j * Nat.primeCounting j:= by
      exact Finset.sum_add_distrib
    _ = _:= by
      rw [ty,mG]
end Erdos796
namespace Erdos796
def ld (J x:ℕ):Prop:= 1 ≤ x ∧ x ≤ J
def np (J x:ℕ):Prop:= J < x ∧ x.Prime
theorem gB {J p x:ℕ} (hp:np J p) (hx:ld J x):
    ¬p ∣ x:= by
  rcases hp with ⟨hJp,hpPrime⟩
  rcases hx with ⟨hxPos,hxJ⟩
  intro hpx
  have hle:p ≤ x:= Nat.le_of_dvd hxPos hpx
  omega
theorem nj {J a b c d:ℕ}
    (ha:np J a)
    (hc:ld J c ∨ np J c)
    (hd:ld J d ∨ np J d)
    (hprod:a * b = c * d):
    (a = c ∧ b = d) ∨ (a = d ∧ b = c):= by
  have hadvd:a ∣ c * d:= ⟨b,hprod.symm⟩
  rcases ha.2.dvd_or_dvd hadvd with hac | had
  · rcases hc with hcOld | hcNew
    · exact (gB ha hcOld hac).elim
    · have hacEq:a = c:=
        (Nat.prime_dvd_prime_iff_eq ha.2 hcNew.2).mp hac
      left
      refine ⟨hacEq,?_⟩
      subst c
      exact Nat.eq_of_mul_eq_mul_left ha.2.pos hprod
  · rcases hd with hdOld | hdNew
    · exact (gB ha hdOld had).elim
    · have hadEq:a = d:=
        (Nat.prime_dvd_prime_iff_eq ha.2 hdNew.2).mp had
      right
      refine ⟨hadEq,?_⟩
      subst d
      exact Nat.eq_of_mul_eq_mul_left ha.2.pos
        (hprod.trans (Nat.mul_comm c a))
theorem tZ {J a b c d:ℕ}
    (hc:ld J c ∨ np J c)
    (hd:ld J d ∨ np J d)
    (habNew:np J a ∨ np J b)
    (hprod:a * b = c * d):
    (a = c ∧ b = d) ∨ (a = d ∧ b = c):= by
  rcases habNew with haNew | hbNew
  · exact nj haNew hc hd hprod
  · have hswap:b * a = c * d:= by simpa [Nat.mul_comm] using hprod
    rcases nj hbNew hc hd hswap with h | h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩
theorem bT {J i x:ℕ} {U:ℕ → Finset ℕ}
    (hU:a8 J U)
    (hx:x ∈ ai J U i):
    ld J x ∨ np J x:= by
  by_cases hi:i ≤ J
  · rw [canonicalExtension_of_le hi] at hx
    have hxIcc:= mem_positiveIcc.mp (hU.1 i hi hx)
    exact Or.inl ⟨hxIcc.1,hxIcc.2.trans hi⟩
  · rw [canonicalExtension_of_lt (Nat.lt_of_not_ge hi)] at hx
    rcases Finset.mem_union.mp hx with hxOld | hxNew
    · have hxIcc:= mem_positiveIcc.mp (hU.1 J le_rfl hxOld)
      exact Or.inl hxIcc
    · exact Or.inr ⟨(ce.mp hxNew).1,(ce.mp hxNew).2.2⟩
theorem il {J i x:ℕ} {U:ℕ → Finset ℕ}
    (hx:x ∈ ai J U i) (hxOld:ld J x):
    x ∈ U (min i J):= by
  by_cases hi:i ≤ J
  · rw [canonicalExtension_of_le hi] at hx
    simpa [Nat.min_eq_left hi] using hx
  · have hJi:J < i:= Nat.lt_of_not_ge hi
    rw [canonicalExtension_of_lt hJi] at hx
    rcases Finset.mem_union.mp hx with hxBase | hxNew
    · simpa [Nat.min_eq_right hJi.le] using hxBase
    · have hxgt:J < x:= (ce.mp hxNew).1
      rcases hxOld with ⟨_,hxle⟩
      omega
theorem s3 {J a b x y:ℕ}
    (ha:ld J a) (hb:ld J b)
    (hx:ld J x ∨ np J x)
    (hy:ld J y ∨ np J y)
    (hprod:x * y = a * b):
    ld J x ∧ ld J y:= by
  constructor
  · rcases hx with hxOld | hxNew
    · exact hxOld
    · have hxdvd:x ∣ a * b:= ⟨y,hprod.symm⟩
      rcases hxNew.2.dvd_or_dvd hxdvd with hxa | hxb
      · exact (gB hxNew ha hxa).elim
      · exact (gB hxNew hb hxb).elim
  · rcases hy with hyOld | hyNew
    · exact hyOld
    · have hydvd:y ∣ a * b:=
        ⟨x,hprod.symm.trans (Nat.mul_comm x y)⟩
      rcases hyNew.2.dvd_or_dvd hydvd with hya | hyb
      · exact (gB hyNew ha hya).elim
      · exact (gB hyNew hb hyb).elim
theorem dn {J:ℕ} {U:ℕ → Finset ℕ}
    (hU:a8 J U):Compatible (ai J U):= by
  constructor
  · exact ry hU
  · intro i j m
    let R:Finset (ℕ × ℕ):=
      ((ai J U i).product (ai J U j)).filter
        fun xy => xy.1 * xy.2 = m
    change R.card ≤ 2
    by_cases hOldRep:∃ z ∈ R,ld J z.1 ∧ ld J z.2
    · rcases hOldRep with ⟨z,hzR,hzOld⟩
      let Rold:Finset (ℕ × ℕ):=
        ((U (min i J)).product (U (min j J))).filter
          fun xy => xy.1 * xy.2 = m
      have hsubset:R ⊆ Rold:= by
        intro w hwR
        have hw:= Finset.mem_filter.mp hwR
        have hz:= Finset.mem_filter.mp hzR
        have hwMem:= Finset.mem_product.mp hw.1
        have hwClassLeft:= bT hU hwMem.1
        have hwClassRight:= bT hU hwMem.2
        have hwProd:w.1 * w.2 = z.1 * z.2:= hw.2.trans hz.2.symm
        have hwOld:= s3 hzOld.1 hzOld.2
          hwClassLeft hwClassRight hwProd
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hw.2⟩
        · exact il hwMem.1 hwOld.1
        · exact il hwMem.2 hwOld.2
      calc
        R.card ≤ Rold.card:= Finset.card_le_card hsubset
        _ = aw (U (min i J)) (U (min j J)) m:= rfl
        _ ≤ 2:= hU.2 (min i J) (Nat.min_le_right _ _) (min j J)
          (Nat.min_le_right _ _) m
    · by_cases hR:R.Nonempty
      · let z:ℕ × ℕ:= hR.choose
        have hzR:z ∈ R:= hR.choose_spec
        have hz:= Finset.mem_filter.mp hzR
        have hzMem:= Finset.mem_product.mp hz.1
        have hzClassLeft:= bT hU hzMem.1
        have hzClassRight:= bT hU hzMem.2
        have hzNew:np J z.1 ∨ np J z.2:= by
          rcases hzClassLeft with hzOldLeft | hzNewLeft
          · rcases hzClassRight with hzOldRight | hzNewRight
            · exact (hOldRep ⟨z,hzR,hzOldLeft,hzOldRight⟩).elim
            · exact Or.inr hzNewRight
          · exact Or.inl hzNewLeft
        have hsubset:R ⊆ {z,(z.2,z.1)}:= by
          intro w hwR
          have hw:= Finset.mem_filter.mp hwR
          have hwMem:= Finset.mem_product.mp hw.1
          have hwClassLeft:= bT hU hwMem.1
          have hwClassRight:= bT hU hwMem.2
          have hprod:z.1 * z.2 = w.1 * w.2:= hz.2.trans hw.2.symm
          rcases tZ hwClassLeft hwClassRight hzNew hprod with hEq | hSwap
          · have:w = z:= by
              apply Prod.ext
              · exact hEq.1.symm
              · exact hEq.2.symm
            simp [this]
          · have:w = (z.2,z.1):= by
              apply Prod.ext
              · exact hSwap.2.symm
              · exact hSwap.1.symm
            simp [this]
        exact (Finset.card_le_card hsubset).trans Finset.card_le_two
      · simp [Finset.not_nonempty_iff_eq_empty.mp hR]
end Erdos796
namespace Erdos796
def g0:Set ℝ:=
  {x:ℝ | ∃ U:ℕ → Finset ℕ,
    Compatible U ∧ bF U ∧ aC U = x}
theorem dc:Gamma = sSup g0:= rfl
def fR (j:ℕ):Finset ℕ:=
  if j = 1 then {1} else ∅
theorem tM:a8 1 fR:= by
  constructor
  · intro j hj
    obtain rfl | rfl:j = 0 ∨ j = 1:= by omega
    · simp [fR,ah]
    · simp [fR,ah]
  · intro i hi j hj m
    have hi':i = 0 ∨ i = 1:= by omega
    have hj':j = 0 ∨ j = 1:= by omega
    unfold aw
    calc
      ((fR i ×ˢ fR j).filter
          fun uv => uv.1 * uv.2 = m).card ≤
          (fR i ×ˢ fR j).card:= Finset.card_filter_le _ _
      _ ≤ 2:= by
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
          simp [fR]
def ga:ℕ → Finset ℕ:= ai 1 fR
theorem s2:Compatible ga:= by
  exact dn tM
theorem lG:dw fR 1 = 0:= by
  norm_num [dw,fR,Nat.primeCounting]
theorem tS (j:ℕ) (hj:1 ≤ j):
    dw ga j = 0:= by
  rcases hj.eq_or_lt with rfl | hj
  · exact lG
  · rw [ga,i5 hj]
    · exact lG
    · simp [fR,ah]
theorem vy (j:ℕ) (hj:1 ≤ j):
    a9 ga j = 0:= by
  simp [a9,tS j hj]
@[simp] theorem primeFamily_cofactorTerm (k:ℕ):
    aI ga k = 0:= by
  rw [aI,vy (k + 1) (by omega),mul_zero]
theorem pe:bF ga:= by
  have hzero:aI ga = fun _ => 0:= by
    funext k
    exact primeFamily_cofactorTerm k
  rw [bF,hzero]
  exact summable_zero
theorem rc:aC ga = 0:= by
  have hzero:aI ga = fun _ => 0:= by
    funext k
    exact primeFamily_cofactorTerm k
  rw [aC,hzero,tsum_zero]
theorem oV:(0:ℝ) ∈ g0:= by
  exact ⟨ga,s2,
    pe,rc⟩
theorem o3:g0.Nonempty:=
  ⟨0,oV⟩
end Erdos796
namespace Erdos796
open Filter Topology
def g5:Prop:=
  Tendsto
    (fun n:ℕ => ((g3 n:ℝ) - (G n:ℝ)) / ac n)
    atTop (𝓝 0)
def iZ:Prop:=
  Tendsto
    (fun n:ℕ => ((G n:ℝ) - (eF n:ℝ)) / ac n)
    atTop (𝓝 Gamma)
def eH (M:ℝ):Prop:=
  Tendsto
    (fun n:ℕ =>
      ((eF n:ℝ) - leadingTerm n) / ac n)
    atTop (𝓝 (1 + M))
theorem ob (n:ℕ):
    ((g3 n:ℝ) - leadingTerm n) / ac n =
      ((g3 n:ℝ) - (G n:ℝ)) / ac n +
      ((G n:ℝ) - (eF n:ℝ)) / ac n +
      ((eF n:ℝ) - leadingTerm n) / ac n:= by
  ring
theorem fj (M:ℝ)
    (hStructural:g5)
    (hModel:iZ)
    (hBaseline:eH M):
    iP (1 + M + Gamma):= by
  have hsum:= (hStructural.add hModel).add hBaseline
  have hsum':Tendsto
      (fun n:ℕ =>
        ((g3 n:ℝ) - (G n:ℝ)) / ac n +
      ((G n:ℝ) - (eF n:ℝ)) / ac n +
      ((eF n:ℝ) - leadingTerm n) / ac n)
      atTop (𝓝 (1 + M + Gamma)):= by
    simpa [add_assoc,add_left_comm,add_comm] using hsum
  exact hsum'.congr' <| Eventually.of_forall fun n =>
    (ob n).symm
end Erdos796
namespace Erdos796
open Filter Topology
def mo (E:ℕ → ℕ):Prop:=
  Tendsto (fun n:ℕ => (E n:ℝ) / ac n)
    atTop (𝓝 0)
def fy (E:ℕ → ℕ):Prop:=
  ∀ᶠ n:ℕ in atTop,
    ∀ A:Finset ℕ,Admissible n A → A.card ≤ G n + E n
theorem po {E:ℕ → ℕ}
    (hUpper:fy E):
    ∀ᶠ n:ℕ in atTop,g3 n ≤ G n + E n:= by
  filter_upwards [hUpper] with n hn
  obtain ⟨A,hA,hcard⟩:= yI n
  rw [← hcard]
  exact hn A hA
theorem iu
    {E:ℕ → ℕ}
    (hUpper:fy E)
    (hNegligible:mo E):
    g5:= by
  have hg3upper:= po hUpper
  apply squeeze_zero'
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      rw [ac]
      have hnpos:(0:ℝ) < (n:ℝ):= by exact_mod_cast (show 0 < n by omega)
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    have hgap:(G n:ℝ) ≤ (g3 n:ℝ):= by
      exact_mod_cast wS n
    exact div_nonneg (sub_nonneg.mpr hgap) hscale.le
  · filter_upwards [Filter.eventually_ge_atTop 2,hg3upper] with n hn hupper
    have hscale:0 < ac n:= by
      rw [ac]
      have hnpos:(0:ℝ) < (n:ℝ):= by exact_mod_cast (show 0 < n by omega)
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    have hupperReal:(g3 n:ℝ) ≤ (G n:ℝ) + (E n:ℝ):= by
      exact_mod_cast hupper
    have hgap:(g3 n:ℝ) - (G n:ℝ) ≤ (E n:ℝ):= by
      linarith
    exact (div_le_div_iff_of_pos_right hscale).mpr hgap
  · exact hNegligible
end Erdos796
namespace Erdos796
namespace PruningArithmetic
def iJ (Y t:ℕ):Prop:=
  ∀ p:ℕ,p.Prime → p ∣ t → p ≤ Y
def d5 (Z t:ℕ):Prop:=
  ∀ p:ℕ,p.Prime → p ∣ t → p ≤ Z
theorem d5.of_dvd {Z a b:ℕ} (hb:d5 Z b) (hab:a ∣ b):
    d5 Z a:= by
  intro p hp hpa
  exact hb p hp (hpa.trans hab)
theorem dH
    {Y Z t:ℕ} (hY:1 ≤ Y) (ht:Y < t) (hsmooth:d5 Z t):
    ∃ d:ℕ,d ∣ t ∧ Y < d ∧ d ≤ Y * Z:= by
  let P:ℕ → Prop:= fun d => d ∣ t ∧ Y < d
  have hex:∃ d:ℕ,P d:= ⟨t,dvd_rfl,ht⟩
  let d:= Nat.find hex
  have hdP:P d:= Nat.find_spec hex
  have hddiv:d ∣ t:= hdP.1
  have hYd:Y < d:= hdP.2
  have hdpos:0 < d:= lt_of_lt_of_le (by omega:0 < Y) hYd.le
  have hdneone:d ≠ 1:= by omega
  obtain ⟨p,hpprime,hpd⟩:= Nat.ne_one_iff_exists_prime_dvd.mp hdneone
  have hpt:p ∣ t:= hpd.trans hddiv
  have hpZ:p ≤ Z:= hsmooth p hpprime hpt
  have hquotDvdD:d / p ∣ d:= by
    exact ⟨p,(Nat.div_mul_cancel hpd).symm⟩
  have hquotDvdT:d / p ∣ t:= hquotDvdD.trans hddiv
  have hquotLt:d / p < d:= Nat.div_lt_self hdpos hpprime.one_lt
  have hminimal:¬P (d / p):= Nat.find_min hex hquotLt
  have hquotLe:d / p ≤ Y:= by
    by_contra h
    exact hminimal ⟨hquotDvdT,Nat.lt_of_not_ge h⟩
  refine ⟨d,hddiv,hYd,?_⟩
  calc
    d = (d / p) * p:= (Nat.div_mul_cancel hpd).symm
    _ ≤ Y * Z:= Nat.mul_le_mul hquotLe hpZ
theorem nC
    {Y Z t:ℕ} (hZ:2 ≤ Z) (hZY:Z ≤ Y)
    (hsmooth:d5 Z t) (ht:Y ^ 4 ≤ t):
    ∃ d:ℕ,d ∣ t ∧ Y < d ∧ d ≤ Y * Z:= by
  have hY:2 ≤ Y:= hZ.trans hZY
  have hYltPow:Y < Y ^ 4:= by
    simpa only [pow_one] using
      (Nat.pow_lt_pow_right (by omega:1 < Y) (by norm_num:1 < 4))
  exact dH (by omega)
    (hYltPow.trans_le ht) hsmooth
def aA (Y t:ℕ):Prop:=
  ∃ a b c:ℕ,Y < a ∧ Y < b ∧ Y < c ∧ t = a * b * c
theorem dr
    {Y Z q t:ℕ} (hZ:2 ≤ Z) (hZY:Z ≤ Y)
    (hq:Y < q) (hsmooth:d5 Z t) (ht:Y ^ 4 ≤ t):
    aA Y (q * t):= by
  obtain ⟨d,hdt,hYd,hdYZ⟩:=
    nC hZ hZY hsmooth ht
  have hY:2 ≤ Y:= hZ.trans hZY
  have hdY2:d ≤ Y ^ 2:= by
    calc
      d ≤ Y * Z:= hdYZ
      _ ≤ Y * Y:= Nat.mul_le_mul_left Y hZY
      _ = Y ^ 2:= by ring
  have htEq:t = d * (t / d):= by
    rw [Nat.mul_comm,Nat.div_mul_cancel hdt]
  have hquot:Y < t / d:= by
    by_contra h
    have hquotLe:t / d ≤ Y:= Nat.le_of_not_gt h
    have htLe:t ≤ Y ^ 3:= by
      rw [htEq]
      calc
        d * (t / d) ≤ Y ^ 2 * Y:= Nat.mul_le_mul hdY2 hquotLe
        _ = Y ^ 3:= by ring
    have hpow:Y ^ 3 < Y ^ 4:=
      Nat.pow_lt_pow_right (by omega:1 < Y) (by norm_num)
    exact (Nat.not_lt_of_ge (ht.trans htLe)) hpow
  exact ⟨q,d,t / d,hq,hYd,hquot,by
    exact (congrArg (fun x => q * x) htEq).trans (by ring)⟩
theorem iR
    {Y t:ℕ} (hY:2 ≤ Y) (hsmooth:iJ Y t)
    (ht:Y ^ 6 < t):aA Y t:= by
  have hsmoothZ:d5 Y t:= hsmooth
  have hYt:Y < t:= by
    have hpow:Y < Y ^ 6:= by
      simpa only [pow_one] using
        (Nat.pow_lt_pow_right (by omega:1 < Y) (by norm_num:1 < 6))
    exact hpow.trans ht
  obtain ⟨d₁,hd₁t,hYd₁,hd₁Y⟩:=
    dH (by omega) hYt hsmoothZ
  have hd₁Y2:d₁ ≤ Y ^ 2:= by simpa [pow_two] using hd₁Y
  let t₁:= t / d₁
  have htEq:t = d₁ * t₁:= by
    dsimp [t₁]
    rw [Nat.mul_comm,Nat.div_mul_cancel hd₁t]
  have ht₁gt:Y ^ 4 < t₁:= by
    by_contra h
    have ht₁le:t₁ ≤ Y ^ 4:= Nat.le_of_not_gt h
    have htle:t ≤ Y ^ 6:= by
      rw [htEq]
      calc
        d₁ * t₁ ≤ Y ^ 2 * Y ^ 4:= Nat.mul_le_mul hd₁Y2 ht₁le
        _ = Y ^ 6:= by ring
    exact (Nat.not_lt_of_ge htle) ht
  have ht₁dvd:t₁ ∣ t:= by
    exact ⟨d₁,by simpa [Nat.mul_comm] using htEq⟩
  have ht₁smooth:d5 Y t₁:= hsmoothZ.of_dvd ht₁dvd
  obtain ⟨d₂,hd₂t₁,hYd₂,hd₂Y⟩:=
    dH (by omega)
      ((show Y < Y ^ 4 by
        simpa only [pow_one] using
          (Nat.pow_lt_pow_right (by omega:1 < Y) (by norm_num:1 < 4))).trans
        ht₁gt) ht₁smooth
  have hd₂Y2:d₂ ≤ Y ^ 2:= by simpa [pow_two] using hd₂Y
  let d₃:= t₁ / d₂
  have ht₁Eq:t₁ = d₂ * d₃:= by
    dsimp [d₃]
    rw [Nat.mul_comm,Nat.div_mul_cancel hd₂t₁]
  have hYd₃:Y < d₃:= by
    by_contra h
    have hd₃le:d₃ ≤ Y:= Nat.le_of_not_gt h
    have ht₁le:t₁ ≤ Y ^ 3:= by
      rw [ht₁Eq]
      calc
        d₂ * d₃ ≤ Y ^ 2 * Y:= Nat.mul_le_mul hd₂Y2 hd₃le
        _ = Y ^ 3:= by ring
    have hpow:Y ^ 3 < Y ^ 4:=
      Nat.pow_lt_pow_right (by omega:1 < Y) (by norm_num)
    exact (Nat.not_lt_of_ge hpow.le) (ht₁gt.trans_le ht₁le)
  exact ⟨d₁,d₂,d₃,hYd₁,hYd₂,hYd₃,by
    rw [htEq,ht₁Eq]
    ring⟩
theorem dK
    {Y t:ℕ} (hY:2 ≤ Y) (hsmooth:iJ Y t)
    (hno:¬aA Y t):
    t ≤ Y ^ 6:= by
  by_contra h
  exact hno (iR hY hsmooth
    (Nat.lt_of_not_ge h))
end PruningArithmetic
end Erdos796
namespace Erdos796
namespace PruningNormalForms
open PruningArithmetic
def am (n:ℕ):ℕ:=
  if h:n.primeFactors.Nonempty then n.primeFactors.max' h else 1
theorem lE {n:ℕ} (hn:1 < n):
    (am n).Prime:= by
  have hne:n.primeFactors.Nonempty:= Nat.nonempty_primeFactors.mpr hn
  rw [am,dif_pos hne]
  exact Nat.prime_of_mem_primeFactors (Finset.max'_mem _ _)
theorem ng {n:ℕ} (hn:1 < n):
    am n ∣ n:= by
  have hne:n.primeFactors.Nonempty:= Nat.nonempty_primeFactors.mpr hn
  rw [am,dif_pos hne]
  exact Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ _)
theorem cV {n p:ℕ} (hn:1 < n)
    (hp:p.Prime) (hpn:p ∣ n):p ≤ am n:= by
  have hne:n.primeFactors.Nonempty:= Nat.nonempty_primeFactors.mpr hn
  have hmem:p ∈ n.primeFactors:= hp.mem_primeFactors hpn (by omega)
  rw [am,dif_pos hne]
  exact Finset.le_max' _ _ hmem
theorem ok {Y n k:ℕ}
    (h:aA Y n) (hk:0 < k):
    aA Y (n * k):= by
  obtain ⟨u,v,w,hYu,hYv,hYw,hn⟩:= h
  have huk:u ≤ u * k:= by
    have h1k:1 ≤ k:= by omega
    simpa using Nat.mul_le_mul_left u h1k
  refine ⟨u * k,v,w,hYu.trans_le huk,hYv,hYw,?_⟩
  rw [hn]
  ring
def vJ (Y Z t:ℕ):Prop:=
  d5 Z t ∧ t < Y ^ 4
def v8 (Y Z t:ℕ):Prop:=
  let r:= am t
  let s:= t / r
  ¬d5 Z t ∧
    r.Prime ∧ r ∣ t ∧ Z < r ∧ t = r * s ∧ s < Y ^ 4
theorem pW
    {Y Z a q t:ℕ} (hZ:2 ≤ Z) (hZY:Z ≤ Y)
    (hq:Y < q) (ha:a = q * t)
    (hno:¬aA Y a) (hsmooth:d5 Z t):
    t < Y ^ 4:= by
  by_contra h
  have ht:Y ^ 4 ≤ t:= Nat.le_of_not_gt h
  have hlarge:aA Y (q * t):=
    dr hZ hZY hq hsmooth ht
  apply hno
  rw [ha]
  exact hlarge
theorem oP
    {Y Z a:ℕ} (hZ:2 ≤ Z) (hZY:Z ≤ Y) (ha1:1 < a)
    (hqY:Y < am a)
    (hno:¬aA Y a):
    let q:= am a
    let t:= a / q
    q.Prime ∧ q ∣ a ∧ a = q * t ∧
      (vJ Y Z t ∨ v8 Y Z t):= by
  let q:= am a
  let t:= a / q
  have hqprime:q.Prime:= by
    dsimp [q]
    exact lE ha1
  have hqa:q ∣ a:= by
    dsimp [q]
    exact ng ha1
  have ha:a = q * t:= by
    dsimp [t]
    rw [Nat.mul_comm,Nat.div_mul_cancel hqa]
  refine ⟨hqprime,hqa,ha,?_⟩
  by_cases hsmooth:d5 Z t
  · left
    exact ⟨hsmooth,
      pW hZ hZY hqY ha hno hsmooth⟩
  · right
    have htpos:0 < t:= by
      by_contra h
      have htzero:t = 0:= Nat.eq_zero_of_not_pos h
      rw [htzero,Nat.mul_zero] at ha
      omega
    have hnotsmooth:
        ∃ p:ℕ,∃ _:p.Prime,∃ _:p ∣ t,Z < p:= by
      simpa only [d5,not_forall,not_le] using hsmooth
    obtain ⟨p,hpprime,hpt,hZp⟩:= hnotsmooth
    have ht1:1 < t:= by
      have hple:p ≤ t:= Nat.le_of_dvd htpos hpt
      exact hpprime.one_lt.trans_le hple
    let r:= am t
    let s:= t / r
    have hrprime:r.Prime:= by
      dsimp [r]
      exact lE ht1
    have hrt:r ∣ t:= by
      dsimp [r]
      exact ng ht1
    have hZr:Z < r:= by
      have hpr:p ≤ r:= by
        dsimp [r]
        exact cV ht1 hpprime hpt
      exact hZp.trans_le hpr
    have ht:t = r * s:= by
      dsimp [s]
      rw [Nat.mul_comm,Nat.div_mul_cancel hrt]
    have hsdvd:s ∣ t:= by
      exact ⟨r,by simpa [Nat.mul_comm] using ht⟩
    have hslt:s < Y ^ 4:= by
      by_contra h
      have hslarge:Y ^ 4 ≤ s:= Nat.le_of_not_gt h
      by_cases hYr:Y < r
      · have hYs:Y < s:= by
          have hY:2 ≤ Y:= hZ.trans hZY
          have hpow:Y < Y ^ 4:= by
            simpa only [pow_one] using
              (Nat.pow_lt_pow_right (by omega:1 < Y)
                (by norm_num:1 < 4))
          exact hpow.trans_le hslarge
        apply hno
        refine ⟨q,r,s,hqY,hYr,hYs,?_⟩
        calc
          a = q * t:= ha
          _ = q * (r * s):= congrArg (fun x => q * x) ht
          _ = q * r * s:= by ring
      · have hrY:r ≤ Y:= Nat.le_of_not_gt hYr
        have hsmoothY:iJ Y s:= by
          intro ℓ hℓprime hℓs
          have hℓt:ℓ ∣ t:= hℓs.trans hsdvd
          exact (cV ht1 hℓprime hℓt).trans hrY
        have hlarge:aA Y (q * s):=
          dr
            (hZ.trans hZY) (le_refl Y) hqY hsmoothY hslarge
        have hrpos:0 < r:= hrprime.pos
        have hlarge':aA Y ((q * s) * r):=
          ok hlarge hrpos
        apply hno
        have heq:a = (q * s) * r:= by
          calc
            a = q * t:= ha
            _ = q * (r * s):= congrArg (fun x => q * x) ht
            _ = (q * s) * r:= by ring
        rw [heq]
        exact hlarge'
    exact ⟨hsmooth,hrprime,hrt,hZr,ht,hslt⟩
end PruningNormalForms
end Erdos796
namespace Erdos796
namespace PruningClassification
open PruningArithmetic PruningNormalForms
theorem yF (Y:ℕ):iJ Y 1:= by
  intro p hp hpdvd
  exact False.elim (hp.not_dvd_one hpdvd)
theorem rh {Y a:ℕ}
    (ha:0 < a) (hnot:¬iJ Y a):1 < a:= by
  by_contra h
  have ha1:a = 1:= by omega
  exact hnot (ha1 ▸ yF Y)
theorem k1
    {Y a:ℕ} (ha1:1 < a) (hnot:¬iJ Y a):
    Y < am a:= by
  by_contra h
  have hle:am a ≤ Y:= Nat.le_of_not_gt h
  apply hnot
  intro p hp hpa
  exact (cV ha1 hp hpa).trans hle
def bB (Y Z a:ℕ):Prop:=
  let q:= am a
  let t:= a / q
  q.Prime ∧ q ∣ a ∧ Y < q ∧ a = q * t ∧
    d5 Z t ∧ t < Y ^ 4
def aD (Y Z a:ℕ):Prop:=
  let q:= am a
  let t:= a / q
  let r:= am t
  let s:= t / r
  q.Prime ∧ q ∣ a ∧ Y < q ∧ a = q * t ∧
    ¬d5 Z t ∧ r.Prime ∧ r ∣ t ∧ Z < r ∧
      t = r * s ∧ s < Y ^ 4
theorem pV
    {Y Z a:ℕ} (hZ:2 ≤ Z) (hZY:Z ≤ Y)
    (ha:0 < a) (hnotSmooth:¬iJ Y a)
    (hnoTriple:¬aA Y a):
    bB Y Z a ∨ aD Y Z a:= by
  have ha1:= rh ha hnotSmooth
  have hqY:= k1 ha1 hnotSmooth
  have hnormal:= oP hZ hZY ha1 hqY hnoTriple
  dsimp only at hnormal
  rcases hnormal with ⟨hqprime,hqa,haqt,hsmooth | hsplit⟩
  · left
    exact ⟨hqprime,hqa,hqY,haqt,hsmooth.1,hsmooth.2⟩
  · right
    exact ⟨hqprime,hqa,hqY,haqt,hsplit.1,hsplit.2.1,
      hsplit.2.2.1,hsplit.2.2.2.1,hsplit.2.2.2.2.1,
      hsplit.2.2.2.2.2⟩
end PruningClassification
end Erdos796
namespace Erdos796
namespace PruningPartition
open PruningArithmetic PruningClassification
noncomputable def c8 (Y:ℕ) (A:Finset ℕ):Finset ℕ:= by
  classical
  exact A.filter (iJ Y)
noncomputable def bk (Y Z:ℕ) (A:Finset ℕ):Finset ℕ:= by
  classical
  exact A.filter (bB Y Z)
noncomputable def splitNormalPiece (Y Z:ℕ) (A:Finset ℕ):Finset ℕ:= by
  classical
  exact A.filter (aD Y Z)
@[simp] theorem mem_ySmoothPiece {Y a:ℕ} {A:Finset ℕ}:
    a ∈ c8 Y A ↔ a ∈ A ∧ iJ Y a:= by
  classical
  simp [c8]
@[simp] theorem mem_smoothNormalPiece {Y Z a:ℕ} {A:Finset ℕ}:
    a ∈ bk Y Z A ↔
      a ∈ A ∧ bB Y Z a:= by
  classical
  simp [bk]
@[simp] theorem mem_splitNormalPiece {Y Z a:ℕ} {A:Finset ℕ}:
    a ∈ splitNormalPiece Y Z A ↔
      a ∈ A ∧ aD Y Z a:= by
  classical
  simp [splitNormalPiece]
theorem jZ
    {Y Z a:ℕ} (hZ:2 ≤ Z) (hZY:Z ≤ Y)
    (ha:0 < a) (hnoTriple:¬aA Y a):
    iJ Y a ∨
      bB Y Z a ∨ aD Y Z a:= by
  by_cases hsmooth:iJ Y a
  · exact Or.inl hsmooth
  · exact Or.inr
      (pV hZ hZY ha hsmooth hnoTriple)
theorem nz {Y Z a:ℕ}
    (h:bB Y Z a):¬iJ Y a:= by
  dsimp [bB] at h
  intro hsmooth
  have hqle:= hsmooth _ h.1 h.2.1
  omega
theorem oa {Y Z a:ℕ}
    (h:aD Y Z a):¬iJ Y a:= by
  dsimp [aD] at h
  intro hsmooth
  have hqle:= hsmooth _ h.1 h.2.1
  omega
theorem kT {Y Z a:ℕ}
    (hs:bB Y Z a)
    (ht:aD Y Z a):False:= by
  dsimp [bB] at hs
  dsimp [aD] at ht
  exact ht.2.2.2.2.1 hs.2.2.2.2.1
theorem oJ (Y Z:ℕ) (A:Finset ℕ):
    Disjoint (c8 Y A) (bk Y Z A):= by
  classical
  rw [Finset.disjoint_left]
  intro a ha hs
  exact (nz
    (mem_smoothNormalPiece.mp hs).2) (mem_ySmoothPiece.mp ha).2
theorem pt (Y Z:ℕ) (A:Finset ℕ):
    Disjoint (c8 Y A) (splitNormalPiece Y Z A):= by
  classical
  rw [Finset.disjoint_left]
  intro a ha hs
  exact (oa
    (mem_splitNormalPiece.mp hs).2) (mem_ySmoothPiece.mp ha).2
theorem mL (Y Z:ℕ) (A:Finset ℕ):
    Disjoint (bk Y Z A) (splitNormalPiece Y Z A):= by
  classical
  rw [Finset.disjoint_left]
  intro a hs ht
  exact kT
    (mem_smoothNormalPiece.mp hs).2 (mem_splitNormalPiece.mp ht).2
theorem qA (Y Z:ℕ) (A:Finset ℕ):
    Disjoint (c8 Y A ∪ bk Y Z A)
      (splitNormalPiece Y Z A):= by
  classical
  rw [Finset.disjoint_left]
  intro a ha ht
  rcases Finset.mem_union.mp ha with hy | hs
  · exact (Finset.disjoint_left.mp (pt Y Z A))
      hy ht
  · exact (Finset.disjoint_left.mp (mL Y Z A))
      hs ht
theorem q9
    {Y Z:ℕ} {A:Finset ℕ}
    (hZ:2 ≤ Z) (hZY:Z ≤ Y)
    (hpos:∀ a ∈ A,0 < a)
    (hnoTriple:∀ a ∈ A,¬aA Y a):
    A ⊆ c8 Y A ∪
      bk Y Z A ∪ splitNormalPiece Y Z A:= by
  classical
  intro a ha
  rcases jZ hZ hZY
      (hpos a ha) (hnoTriple a ha) with hy | hs | ht
  · exact Finset.mem_union_left _
      (Finset.mem_union_left _ (mem_ySmoothPiece.mpr ⟨ha,hy⟩))
  · exact Finset.mem_union_left _
      (Finset.mem_union_right _ (mem_smoothNormalPiece.mpr ⟨ha,hs⟩))
  · exact Finset.mem_union_right _
      (mem_splitNormalPiece.mpr ⟨ha,ht⟩)
theorem tN
    {Y Z:ℕ} {A:Finset ℕ}
    (hZ:2 ≤ Z) (hZY:Z ≤ Y)
    (hpos:∀ a ∈ A,0 < a)
    (hnoTriple:∀ a ∈ A,¬aA Y a):
    c8 Y A ∪ bk Y Z A ∪
        splitNormalPiece Y Z A = A:= by
  apply Finset.Subset.antisymm
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ht
    · rcases Finset.mem_union.mp ha with hy | hs
      · exact (mem_ySmoothPiece.mp hy).1
      · exact (mem_smoothNormalPiece.mp hs).1
    · exact (mem_splitNormalPiece.mp ht).1
  · exact q9 hZ hZY hpos hnoTriple
theorem lI
    {Y Z:ℕ} {A:Finset ℕ}
    (hZ:2 ≤ Z) (hZY:Z ≤ Y)
    (hpos:∀ a ∈ A,0 < a)
    (hnoTriple:∀ a ∈ A,¬aA Y a):
    A.card = (c8 Y A).card +
      (bk Y Z A).card + (splitNormalPiece Y Z A).card:= by
  have hcard:= congrArg Finset.card
    (tN hZ hZY hpos hnoTriple)
  rw [Finset.card_union_of_disjoint (qA Y Z A),
    Finset.card_union_of_disjoint (oJ Y Z A)] at hcard
  exact hcard.symm
theorem qi
    {Y:ℕ} {A:Finset ℕ} (hY:2 ≤ Y)
    (hpos:∀ a ∈ A,0 < a)
    (hnoTriple:∀ a ∈ A,¬aA Y a):
    c8 Y A ⊆ ah (Y ^ 6):= by
  intro a ha
  have ha':= mem_ySmoothPiece.mp ha
  exact mem_positiveIcc.mpr
    ⟨hpos a ha'.1,
      dK
        hY ha'.2 (hnoTriple a ha'.1)⟩
theorem gw
    {n Y Z:ℕ} {A:Finset ℕ} (hA:A ⊆ ah n)
    (hZ:2 ≤ Z) (hZY:Z ≤ Y)
    (hnoTriple:∀ a ∈ A,¬aA Y a):
    A.card = (c8 Y A).card +
      (bk Y Z A).card + (splitNormalPiece Y Z A).card:= by
  apply lI hZ hZY
  · intro a ha
    exact (mem_positiveIcc.mp (hA ha)).1
  · exact hnoTriple
end PruningPartition
end Erdos796
namespace Erdos796
open scoped Nat.Prime
namespace PruningCounts
open PruningArithmetic
def fe (N R:ℕ):Finset ℕ:=
  (Nat.primesLE N ×ˢ ah R).image fun qt => qt.1 * qt.2
theorem k8 (N R:ℕ):
    (fe N R).card ≤
      Nat.primeCounting N * R:= by
  calc
    (fe N R).card ≤
        (Nat.primesLE N ×ˢ ah R).card:= Finset.card_image_le
    _ = Nat.primeCounting N * R:= by
      simp [ah]
theorem card_le_primeCounting_mul_of_factorization
    {B:Finset ℕ} {N R:ℕ}
    (hfactor:∀ a ∈ B,∃ q ∈ Nat.primesLE N,
      ∃ t ∈ ah R,a = q * t):
    B.card ≤ Nat.primeCounting N * R:= by
  have hsub:B ⊆ fe N R:= by
    intro a ha
    rcases hfactor a ha with ⟨q,hq,t,ht,rfl⟩
    exact Finset.mem_image.mpr
      ⟨(q,t),Finset.mem_product.mpr ⟨hq,ht⟩,rfl⟩
  exact (Finset.card_le_card hsub).trans
    (k8 N R)
def boundedPrimeSquareProducts (N R:ℕ):Finset ℕ:=
  (Nat.primesLE N ×ˢ ah R).image fun qs => qs.2 * qs.1 * qs.1
theorem card_boundedPrimeSquareProducts_le (N R:ℕ):
    (boundedPrimeSquareProducts N R).card ≤
      Nat.primeCounting N * R:= by
  calc
    (boundedPrimeSquareProducts N R).card ≤
        (Nat.primesLE N ×ˢ ah R).card:= Finset.card_image_le
    _ = Nat.primeCounting N * R:= by
      simp [ah]
end PruningCounts
end Erdos796
namespace Erdos796
open PruningArithmetic
def IsSmoothAt (Z x:ℕ):Prop:=
  1 ≤ x ∧ d5 Z x
def dy (Z x:ℕ):Prop:=
  Z < x ∧ x.Prime
theorem bR {Z p x:ℕ}
    (hp:dy Z p) (hx:IsSmoothAt Z x):¬p ∣ x:= by
  intro hpx
  have hle:p ≤ Z:= hx.2 p hp.2 hpx
  exact (Nat.not_lt_of_ge hle) hp.1
def b2 (Z:ℕ) (S:ℕ → Finset ℕ) (j:ℕ):Finset ℕ:=
  S j ∪ cY Z j
@[simp]
theorem jq {Z j x:ℕ} {S:ℕ → Finset ℕ}:
    x ∈ b2 Z S j ↔ x ∈ S j ∨ x ∈ cY Z j:= by
  simp [b2]
theorem bX
    {Z j x:ℕ} {S:ℕ → Finset ℕ}
    (hSrange:∀ i,S i ⊆ ah i)
    (hSmooth:∀ i,∀ y ∈ S i,d5 Z y)
    (hx:x ∈ b2 Z S j):
    IsSmoothAt Z x ∨ dy Z x:= by
  rcases jq.mp hx with hxS | hxP
  · have hxpos:= (mem_positiveIcc.mp (hSrange j hxS)).1
    exact Or.inl ⟨hxpos,hSmooth j x hxS⟩
  · have hp:= ce.mp hxP
    exact Or.inr ⟨hp.1,hp.2.2⟩
theorem gK
    {Z j x:ℕ} {S:ℕ → Finset ℕ}
    (hx:x ∈ b2 Z S j) (hxSmooth:IsSmoothAt Z x):
    x ∈ S j:= by
  rcases jq.mp hx with hxS | hxP
  · exact hxS
  · have hp:= ce.mp hxP
    exfalso
    exact bR ⟨hp.1,hp.2.2⟩ hxSmooth
      (dvd_refl x)
theorem iq {Z a b c d:ℕ}
    (ha:dy Z a)
    (hc:IsSmoothAt Z c ∨ dy Z c)
    (hd:IsSmoothAt Z d ∨ dy Z d)
    (hprod:a * b = c * d):
    (a = c ∧ b = d) ∨ (a = d ∧ b = c):= by
  have hadvd:a ∣ c * d:= ⟨b,hprod.symm⟩
  rcases ha.2.dvd_or_dvd hadvd with hac | had
  · rcases hc with hcSmooth | hcNew
    · exact (bR ha hcSmooth hac).elim
    · have hacEq:a = c:=
        (Nat.prime_dvd_prime_iff_eq ha.2 hcNew.2).mp hac
      left
      refine ⟨hacEq,?_⟩
      subst c
      exact Nat.eq_of_mul_eq_mul_left ha.2.pos hprod
  · rcases hd with hdSmooth | hdNew
    · exact (bR ha hdSmooth had).elim
    · have hadEq:a = d:=
        (Nat.prime_dvd_prime_iff_eq ha.2 hdNew.2).mp had
      right
      refine ⟨hadEq,?_⟩
      subst d
      exact Nat.eq_of_mul_eq_mul_left ha.2.pos
        (hprod.trans (Nat.mul_comm c a))
theorem ps {Z a b c d:ℕ}
    (hc:IsSmoothAt Z c ∨ dy Z c)
    (hd:IsSmoothAt Z d ∨ dy Z d)
    (habNew:dy Z a ∨ dy Z b)
    (hprod:a * b = c * d):
    (a = c ∧ b = d) ∨ (a = d ∧ b = c):= by
  rcases habNew with haNew | hbNew
  · exact iq haNew hc hd hprod
  · have hswap:b * a = c * d:= by simpa [Nat.mul_comm] using hprod
    rcases iq hbNew hc hd hswap with h | h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩
theorem pa {Z a b x y:ℕ}
    (ha:IsSmoothAt Z a) (hb:IsSmoothAt Z b)
    (hx:IsSmoothAt Z x ∨ dy Z x)
    (hy:IsSmoothAt Z y ∨ dy Z y)
    (hprod:x * y = a * b):
    IsSmoothAt Z x ∧ IsSmoothAt Z y:= by
  constructor
  · rcases hx with hxSmooth | hxNew
    · exact hxSmooth
    · have hxdvd:x ∣ a * b:= ⟨y,hprod.symm⟩
      rcases hxNew.2.dvd_or_dvd hxdvd with hxa | hxb
      · exact (bR hxNew ha hxa).elim
      · exact (bR hxNew hb hxb).elim
  · rcases hy with hySmooth | hyNew
    · exact hySmooth
    · have hydvd:y ∣ a * b:=
        ⟨x,hprod.symm.trans (Nat.mul_comm x y)⟩
      rcases hyNew.2.dvd_or_dvd hydvd with hya | hyb
      · exact (bR hyNew ha hya).elim
      · exact (bR hyNew hb hyb).elim
theorem rZ
    {Z:ℕ} {S:ℕ → Finset ℕ}
    (hSrange:∀ j,S j ⊆ ah j) (j:ℕ):
    b2 Z S j ⊆ ah j:= by
  intro x hx
  rcases jq.mp hx with hxS | hxP
  · exact hSrange j hxS
  · have hp:= ce.mp hxP
    exact mem_positiveIcc.mpr ⟨hp.2.2.one_le,hp.2.1⟩
theorem pw
    {Z:ℕ} {S:ℕ → Finset ℕ}
    (hS:Compatible S)
    (hSmooth:∀ j,∀ x ∈ S j,d5 Z x):
    Compatible (b2 Z S):= by
  constructor
  · exact rZ hS.1
  · intro i j m
    let R:Finset (ℕ × ℕ):=
      ((b2 Z S i).product
        (b2 Z S j)).filter fun xy => xy.1 * xy.2 = m
    change R.card ≤ 2
    by_cases hSmoothRep:∃ z ∈ R,IsSmoothAt Z z.1 ∧ IsSmoothAt Z z.2
    · rcases hSmoothRep with ⟨z,hzR,hzSmooth⟩
      let Rold:Finset (ℕ × ℕ):=
        ((S i).product (S j)).filter fun xy => xy.1 * xy.2 = m
      have hsubset:R ⊆ Rold:= by
        intro w hwR
        have hw:= Finset.mem_filter.mp hwR
        have hz:= Finset.mem_filter.mp hzR
        have hwMem:= Finset.mem_product.mp hw.1
        have hwClassLeft:= bX hS.1 hSmooth hwMem.1
        have hwClassRight:= bX hS.1 hSmooth hwMem.2
        have hwProd:w.1 * w.2 = z.1 * z.2:= hw.2.trans hz.2.symm
        have hwSmooth:= pa hzSmooth.1 hzSmooth.2
          hwClassLeft hwClassRight hwProd
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hw.2⟩
        · exact gK hwMem.1 hwSmooth.1
        · exact gK hwMem.2 hwSmooth.2
      calc
        R.card ≤ Rold.card:= Finset.card_le_card hsubset
        _ = aw (S i) (S j) m:= rfl
        _ ≤ 2:= hS.2 i j m
    · by_cases hR:R.Nonempty
      · let z:ℕ × ℕ:= hR.choose
        have hzR:z ∈ R:= hR.choose_spec
        have hz:= Finset.mem_filter.mp hzR
        have hzMem:= Finset.mem_product.mp hz.1
        have hzClassLeft:= bX hS.1 hSmooth hzMem.1
        have hzClassRight:= bX hS.1 hSmooth hzMem.2
        have hzNew:dy Z z.1 ∨ dy Z z.2:= by
          rcases hzClassLeft with hzSmoothLeft | hzNewLeft
          · rcases hzClassRight with hzSmoothRight | hzNewRight
            · exact (hSmoothRep ⟨z,hzR,hzSmoothLeft,hzSmoothRight⟩).elim
            · exact Or.inr hzNewRight
          · exact Or.inl hzNewLeft
        have hsubset:R ⊆ {z,(z.2,z.1)}:= by
          intro w hwR
          have hw:= Finset.mem_filter.mp hwR
          have hwMem:= Finset.mem_product.mp hw.1
          have hwClassLeft:= bX hS.1 hSmooth hwMem.1
          have hwClassRight:= bX hS.1 hSmooth hwMem.2
          have hprod:z.1 * z.2 = w.1 * w.2:= hz.2.trans hw.2.symm
          rcases ps hwClassLeft hwClassRight hzNew hprod with
            hEq | hSwap
          · have:w = z:= by
              apply Prod.ext
              · exact hEq.1.symm
              · exact hEq.2.symm
            simp [this]
          · have:w = (z.2,z.1):= by
              apply Prod.ext
              · exact hSwap.2.symm
              · exact hSwap.1.symm
            simp [this]
        exact (Finset.card_le_card hsubset).trans Finset.card_le_two
      · simp [Finset.not_nonempty_iff_eq_empty.mp hR]
theorem ro
    {Z j:ℕ} {S:ℕ → Finset ℕ}
    (hSrange:∀ i,S i ⊆ ah i)
    (hSmooth:∀ i,∀ x ∈ S i,d5 Z x):
    Disjoint (S j) (cY Z j):= by
  refine Finset.disjoint_left.mpr ?_
  intro x hxS hxP
  have hxpos:= (mem_positiveIcc.mp (hSrange j hxS)).1
  have hp:= ce.mp hxP
  exact bR ⟨hp.1,hp.2.2⟩
    ⟨hxpos,hSmooth j x hxS⟩ (dvd_refl x)
theorem te
    {Z j:ℕ} {S:ℕ → Finset ℕ}
    (hSrange:∀ i,S i ⊆ ah i)
    (hSmooth:∀ i,∀ x ∈ S i,d5 Z x):
    (b2 Z S j).card = (S j).card + (cY Z j).card:= by
  rw [b2,
    Finset.card_union_of_disjoint (ro hSrange hSmooth)]
end Erdos796
namespace Erdos796
def cd (A:Finset ℕ):Prop:=
  ∀ ⦃a b c d:ℕ⦄,
    a ∈ A → b ∈ A → c ∈ A → d ∈ A →
    a * b = c * d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)
theorem fH {A:Finset ℕ} {m:ℕ}
    {x₁ x₂ x₃:ℕ × ℕ}
    (h₁:x₁.1 ∈ A ∧ x₁.2 ∈ A ∧ x₁.1 * x₁.2 = m)
    (h₂:x₂.1 ∈ A ∧ x₂.2 ∈ A ∧ x₂.1 * x₂.2 = m)
    (h₃:x₃.1 ∈ A ∧ x₃.2 ∈ A ∧ x₃.1 * x₃.2 = m)
    (h₁₂:x₁ ≠ x₂) (h₁₃:x₁ ≠ x₃) (h₂₃:x₂ ≠ x₃):
    3 ≤ aw A A m:= by
  let S:Finset (ℕ × ℕ):= {x₁,x₂,x₃}
  have hcard:S.card = 3:= by
    simp [S,h₁₂,h₁₃,h₂₃]
  have hsub:S ⊆ (A ×ˢ A).filter (fun uv => uv.1 * uv.2 = m):= by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁.1,h₁.2.1⟩,h₁.2.2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂.1,h₂.2.1⟩,h₂.2.2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₃.1,h₃.2.1⟩,h₃.2.2⟩
  rw [aw]
  rw [← hcard]
  exact Finset.card_le_card hsub
theorem kp {A:Finset ℕ}
    (hconv:∀ m:ℕ,aw A A m ≤ 2):
    cd A:= by
  intro a b c d ha hb hc hd hprod
  by_cases hab:a = b
  · subst b
    by_cases hcd:c = d
    · subst d
      have hac:a = c:= by
        apply (mul_self_inj (Nat.zero_le a) (Nat.zero_le c)).mp
        exact hprod
      exact Or.inl ⟨hac,hac⟩
    · have h₁₂:(a,a) ≠ (c,d):= by
        intro h
        have hac:a = c:= congrArg Prod.fst h
        have had:a = d:= congrArg Prod.snd h
        exact hcd (hac.symm.trans had)
      have h₁₃:(a,a) ≠ (d,c):= by
        intro h
        have had:a = d:= congrArg Prod.fst h
        have hac:a = c:= congrArg Prod.snd h
        exact hcd (hac.symm.trans had)
      have h₂₃:(c,d) ≠ (d,c):= by
        intro h
        exact hcd (congrArg Prod.fst h)
      have hthree:3 ≤ aw A A (a * a):=
        fH
          ⟨ha,ha,rfl⟩
          ⟨hc,hd,hprod.symm⟩
          ⟨hd,hc,by simpa [Nat.mul_comm] using hprod.symm⟩
          h₁₂ h₁₃ h₂₃
      have hupper:= hconv (a * a)
      omega
  · by_cases hacbd:a = c ∧ b = d
    · exact Or.inl hacbd
    · by_cases hadbc:a = d ∧ b = c
      · exact Or.inr hadbc
      · have h₁₂:(a,b) ≠ (b,a):= by
          intro h
          exact hab (congrArg Prod.fst h)
        have h₁₃:(a,b) ≠ (c,d):= by
          intro h
          apply hacbd
          exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
        have h₂₃:(b,a) ≠ (c,d):= by
          intro h
          apply hadbc
          exact ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩
        have hthree:3 ≤ aw A A (a * b):=
          fH
            ⟨ha,hb,rfl⟩
            ⟨hb,ha,Nat.mul_comm b a⟩
            ⟨hc,hd,hprod.symm⟩
            h₁₂ h₁₃ h₂₃
        have hupper:= hconv (a * b)
        omega
theorem jM {U:ℕ → Finset ℕ}
    (hU:Compatible U) (j:ℕ):cd (U j):= by
  exact kp (hU.2 j j)
end Erdos796
namespace Erdos796
open scoped BigOperators
namespace CollisionCleaning
structure cD where
  a:ℕ
  b:ℕ
  c:ℕ
  d:ℕ
  deriving DecidableEq
def yM (e:cD):Prop:=
  e.a ≤ e.b ∧ e.c ≤ e.d ∧ (e.a,e.b) ≠ (e.c,e.d) ∧ e.a * e.b = e.c * e.d
def jS (e:cD) (A:Finset ℕ):Prop:=
  yM e ∧ e.a ∈ A ∧ e.b ∈ A ∧ e.c ∈ A ∧ e.d ∈ A
def CrossCompatibleOn (Q:Finset ℕ) (T:ℕ → Finset ℕ):Prop:=
  ∀ i ∈ Q,∀ j ∈ Q,i ≠ j → ∀ m:ℕ,
    aw (T i) (T j) m ≤ 2
theorem dq
    {A B:Finset ℕ} {m:ℕ} {x₁ x₂ x₃:ℕ × ℕ}
    (h₁:x₁.1 ∈ A ∧ x₁.2 ∈ B ∧ x₁.1 * x₁.2 = m)
    (h₂:x₂.1 ∈ A ∧ x₂.2 ∈ B ∧ x₂.1 * x₂.2 = m)
    (h₃:x₃.1 ∈ A ∧ x₃.2 ∈ B ∧ x₃.1 * x₃.2 = m)
    (h₁₂:x₁ ≠ x₂) (h₁₃:x₁ ≠ x₃) (h₂₃:x₂ ≠ x₃):
    3 ≤ aw A B m:= by
  let S:Finset (ℕ × ℕ):= {x₁,x₂,x₃}
  have hcard:S.card = 3:= by
    simp [S,h₁₂,h₁₃,h₂₃]
  have hsub:S ⊆ (A ×ˢ B).filter (fun uv => uv.1 * uv.2 = m):= by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h₁.1,h₁.2.1⟩,h₁.2.2⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h₂.1,h₂.2.1⟩,h₂.2.2⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h₃.1,h₃.2.1⟩,h₃.2.2⟩
  rw [aw,← hcard]
  exact Finset.card_le_card hsub
theorem mC
    {e:cD} {A B:Finset ℕ}
    (heA:jS e A) (heB:jS e B):
    3 ≤ aw A B (e.a * e.b):= by
  rcases heA with ⟨he,haA,hbA,hcA,hdA⟩
  rcases heB with ⟨_,haB,hbB,hcB,hdB⟩
  rcases he with ⟨hab,hcd,hpairs,hprod⟩
  by_cases hne:e.a ≠ e.b
  · apply dq
      (x₁:= (e.a,e.b)) (x₂:= (e.b,e.a)) (x₃:= (e.c,e.d))
    · exact ⟨haA,hbB,rfl⟩
    · exact ⟨hbA,haB,Nat.mul_comm _ _⟩
    · exact ⟨hcA,hdB,hprod.symm⟩
    · intro h
      exact hne (congrArg Prod.fst h)
    · exact hpairs
    · intro h
      have hbc:e.b = e.c:= congrArg Prod.fst h
      have had:e.a = e.d:= congrArg Prod.snd h
      have hba:e.b ≤ e.a:= by simpa [hbc,had] using hcd
      exact hne (Nat.le_antisymm hab hba)
  · have haa:e.a = e.b:= not_ne_iff.mp hne
    have hcdne:e.c ≠ e.d:= by
      intro hcc
      have hsq:e.a * e.a = e.c * e.c:= by simpa [haa,hcc] using hprod
      have hac:e.a = e.c:= by
        exact (mul_self_inj (Nat.zero_le _) (Nat.zero_le _)).mp hsq
      apply hpairs
      exact Prod.ext hac (haa.symm.trans (hac.trans hcc))
    apply dq
      (x₁:= (e.a,e.a)) (x₂:= (e.c,e.d)) (x₃:= (e.d,e.c))
    · exact ⟨haA,haB,by simp [haa]⟩
    · exact ⟨hcA,hdB,hprod.symm.trans (by simp [haa])⟩
    · exact ⟨hdA,hcB,by simpa [Nat.mul_comm,haa] using hprod.symm⟩
    · intro h
      have hac:e.a = e.c:= congrArg Prod.fst h
      have had:e.a = e.d:= congrArg Prod.snd h
      exact hcdne (hac.symm.trans had)
    · intro h
      have had:e.a = e.d:= congrArg Prod.fst h
      have hac:e.a = e.c:= congrArg Prod.snd h
      exact hcdne (hac.symm.trans had)
    · intro h
      exact hcdne (congrArg Prod.fst h)
theorem kz
    {Q:Finset ℕ} {T:ℕ → Finset ℕ}
    (hcross:CrossCompatibleOn Q T) {e:cD}
    {i j:ℕ} (hi:i ∈ Q) (hj:j ∈ Q)
    (hei:jS e (T i)) (hej:jS e (T j)):
    i = j:= by
  by_contra hij
  have hlower:= mC hei hej
  have hupper:= hcross i hi j hj hij (e.a * e.b)
  omega
theorem kx {A:Finset ℕ}
    (hunique:cd A) (m:ℕ):
    aw A A m ≤ 2:= by
  rw [aw]
  let S:= (A ×ˢ A).filter fun uv => uv.1 * uv.2 = m
  by_cases hS:S = ∅
  · simp [S,hS]
  · obtain ⟨p,hp⟩:= Finset.nonempty_iff_ne_empty.mpr hS
    have hpdata:p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 * p.2 = m:= by
      have hp':= Finset.mem_filter.mp hp
      have hpA:= Finset.mem_product.mp hp'.1
      exact ⟨hpA.1,hpA.2,hp'.2⟩
    have hsub:S ⊆ {p,(p.2,p.1)}:= by
      intro q hq
      have hqdata:q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 * q.2 = m:= by
        have hq':= Finset.mem_filter.mp hq
        have hqA:= Finset.mem_product.mp hq'.1
        exact ⟨hqA.1,hqA.2,hq'.2⟩
      have hprod:q.1 * q.2 = p.1 * p.2:= hqdata.2.2.trans hpdata.2.2.symm
      rcases hunique hqdata.1 hqdata.2.1 hpdata.1 hpdata.2.1 hprod with h | h
      · have:q = p:= Prod.ext h.1 h.2
        simp [this]
      · have:q = (p.2,p.1):= Prod.ext h.1 h.2
        simp [this]
    change S.card ≤ 2
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
theorem j0 {A:Finset ℕ}
    (hno:∀ e:cD,¬ jS e A):
    cd A:= by
  intro a b c d ha hb hc hd hprod
  by_cases hab:a ≤ b
  · by_cases hcd:c ≤ d
    · by_cases hp:(a,b) = (c,d)
      · exact Or.inl ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩
      · exact False.elim (hno ⟨a,b,c,d⟩ ⟨⟨hab,hcd,hp,hprod⟩,
          ha,hb,hc,hd⟩)
    · have hdc:d ≤ c:= Nat.le_of_lt (lt_of_not_ge hcd)
      by_cases hp:(a,b) = (d,c)
      · exact Or.inr ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩
      · exact False.elim (hno ⟨a,b,d,c⟩ ⟨⟨hab,hdc,hp,
          by simpa [Nat.mul_comm] using hprod⟩,ha,hb,hd,hc⟩)
  · have hba:b ≤ a:= Nat.le_of_lt (lt_of_not_ge hab)
    by_cases hcd:c ≤ d
    · by_cases hp:(b,a) = (c,d)
      · exact Or.inr ⟨congrArg Prod.snd hp,congrArg Prod.fst hp⟩
      · exact False.elim (hno ⟨b,a,c,d⟩ ⟨⟨hba,hcd,hp,
          by simpa [Nat.mul_comm] using hprod⟩,hb,ha,hc,hd⟩)
    · have hdc:d ≤ c:= Nat.le_of_lt (lt_of_not_ge hcd)
      by_cases hp:(b,a) = (d,c)
      · exact Or.inl ⟨congrArg Prod.snd hp,congrArg Prod.fst hp⟩
      · exact False.elim (hno ⟨b,a,d,c⟩ ⟨⟨hba,hdc,hp,
          by simpa [Nat.mul_comm] using hprod⟩,hb,ha,hd,hc⟩)
def cT (R:ℕ):Finset cD:=
  ((ah R ×ˢ ah R) ×ˢ
      (ah R ×ˢ ah R)).image
    fun p => ⟨p.1.1,p.1.2,p.2.1,p.2.2⟩
@[simp]
theorem tV {R:ℕ} {e:cD}:
    e ∈ cT R ↔
      e.a ∈ ah R ∧ e.b ∈ ah R ∧
        e.c ∈ ah R ∧ e.d ∈ ah R:= by
  constructor
  · intro he
    rw [cT] at he
    rcases Finset.mem_image.mp he with ⟨p,hp,rfl⟩
    have hp':= Finset.mem_product.mp hp
    have hp₁:= Finset.mem_product.mp hp'.1
    have hp₂:= Finset.mem_product.mp hp'.2
    exact ⟨hp₁.1,hp₁.2,hp₂.1,hp₂.2⟩
  · rintro ⟨ha,hb,hc,hd⟩
    rw [cT]
    exact Finset.mem_image.mpr
      ⟨((e.a,e.b),(e.c,e.d)),
        Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨ha,hb⟩,
            Finset.mem_product.mpr ⟨hc,hd⟩⟩,rfl⟩
theorem tf (R:ℕ):
    (cT R).card = R ^ 4:= by
  let f:(ℕ × ℕ) × (ℕ × ℕ) → cD:=
    fun p => ⟨p.1.1,p.1.2,p.2.1,p.2.2⟩
  have hf:Function.Injective f:= by
    intro p q hpq
    rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
    rcases q with ⟨⟨a',b'⟩,⟨c',d'⟩⟩
    simp only [f,cD.mk.injEq] at hpq
    simp only [Prod.mk.injEq]
    exact ⟨⟨hpq.1,hpq.2.1⟩,hpq.2.2.1,hpq.2.2.2⟩
  rw [cT,Finset.card_image_of_injective _ hf]
  simp [ah]
  ring
noncomputable def fs
    (R:ℕ) (Q:Finset ℕ) (T:ℕ → Finset ℕ):
    Finset cD:= by
  classical
  exact (cT R).filter fun e =>
    ∃ q ∈ Q,jS e (T q)
theorem mv {R:ℕ} {Q:Finset ℕ}
    {T:ℕ → Finset ℕ} {e:cD}:
    e ∈ fs R Q T ↔
      e ∈ cT R ∧ ∃ q ∈ Q,jS e (T q):= by
  classical
  simp [fs]
noncomputable def l8
    (Q:Finset ℕ) (T:ℕ → Finset ℕ) (e:cD):ℕ:= by
  classical
  exact if h:∃ q ∈ Q,jS e (T q) then Classical.choose h else 0
theorem qQ {Q:Finset ℕ} {T:ℕ → Finset ℕ}
    {e:cD} (he:∃ q ∈ Q,jS e (T q)):
    l8 Q T e ∈ Q ∧ jS e (T (l8 Q T e)):= by
  classical
  rw [l8,dif_pos he]
  exact Classical.choose_spec he
noncomputable def dk
    (R:ℕ) (Q:Finset ℕ) (T:ℕ → Finset ℕ):Finset (ℕ × ℕ):= by
  classical
  exact (fs R Q T).image fun e =>
    (l8 Q T e,e.a)
theorem t4 {R:ℕ} {Q:Finset ℕ}
    {T:ℕ → Finset ℕ}:
    (dk R Q T).card ≤ R ^ 4:= by
  classical
  calc
    (dk R Q T).card ≤ (fs R Q T).card:= by
      exact Finset.card_image_le
    _ ≤ (cT R).card:= by
      exact Finset.card_filter_le _ _
    _ = R ^ 4:= tf R
theorem nl {R:ℕ} {Q:Finset ℕ}
    {T:ℕ → Finset ℕ} {qx:ℕ × ℕ}
    (hqx:qx ∈ dk R Q T):
    qx.1 ∈ Q ∧ qx.2 ∈ T qx.1:= by
  classical
  rcases Finset.mem_image.mp hqx with ⟨e,he,rfl⟩
  have hex:= (mv.mp he).2
  have hspec:= qQ hex
  exact ⟨hspec.1,hspec.2.2.1⟩
noncomputable def eo
    (R:ℕ) (Q:Finset ℕ) (T:ℕ → Finset ℕ) (q:ℕ):Finset ℕ:= by
  classical
  exact (T q).filter fun x => (q,x) ∉ dk R Q T
theorem ds {R:ℕ} {Q:Finset ℕ}
    {T:ℕ → Finset ℕ} (q:ℕ):
    eo R Q T q ⊆ T q:= by
  classical
  exact Finset.filter_subset _ _
noncomputable def fS
    (R:ℕ) (Q:Finset ℕ) (T:ℕ → Finset ℕ) (q:ℕ):Finset ℕ:= by
  classical
  exact (T q).filter fun x => (q,x) ∈ dk R Q T
theorem iV
    {R:ℕ} {Q:Finset ℕ} {T:ℕ → Finset ℕ} (q:ℕ):
    (T q).card - (eo R Q T q).card =
      (fS R Q T q).card:= by
  classical
  have hpartition:= (T q).card_filter_add_card_filter_not
    (fun x => (q,x) ∈ dk R Q T)
  change (fS R Q T q).card +
      (eo R Q T q).card = (T q).card at hpartition
  omega
theorem gf
    {R:ℕ} {Q:Finset ℕ} {T:ℕ → Finset ℕ}:
    ∑ q ∈ Q,(fS R Q T q).card =
      (dk R Q T).card:= by
  classical
  let D:= dk R Q T
  have hmap:Set.MapsTo Prod.fst (D:Set (ℕ × ℕ)) (Q:Set ℕ):= by
    intro qx hqx
    exact (nl hqx).1
  have hfiber (q:ℕ) (hq:q ∈ Q):
      (D.filter fun qx => qx.1 = q).card =
        (fS R Q T q).card:= by
    refine Finset.card_bij (fun qx _ => qx.2) ?_ ?_ ?_
    · intro qx hqx
      have hqx':= Finset.mem_filter.mp hqx
      have hfirst:qx.1 = q:= hqx'.2
      have hsupp:= nl hqx'.1
      apply Finset.mem_filter.mpr
      constructor
      · simpa [hfirst] using hsupp.2
      · have hpair:qx = (q,qx.2):= Prod.ext hfirst rfl
        change (q,qx.2) ∈ D
        rw [← hpair]
        exact hqx'.1
    · intro x hx y hy hxy
      apply Prod.ext
      · exact (Finset.mem_filter.mp hx).2.trans
          (Finset.mem_filter.mp hy).2.symm
      · exact hxy
    · intro x hx
      have hx':= Finset.mem_filter.mp hx
      refine ⟨(q,x),Finset.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
      simpa [D] using hx'.2
  calc
    ∑ q ∈ Q,(fS R Q T q).card =
        ∑ q ∈ Q,(D.filter fun qx => qx.1 = q).card:= by
      apply Finset.sum_congr rfl
      intro q hq
      exact (hfiber q hq).symm
    _ = D.card:= by
      symm
      exact Finset.card_eq_sum_card_fiberwise hmap
    _ = (dk R Q T).card:= rfl
theorem lj
    {R:ℕ} {Q:Finset ℕ} {T:ℕ → Finset ℕ}:
    ∑ q ∈ Q,((T q).card - (eo R Q T q).card) ≤ R ^ 4:= by
  calc
    ∑ q ∈ Q,((T q).card - (eo R Q T q).card) =
        ∑ q ∈ Q,(fS R Q T q).card:= by
      apply Finset.sum_congr rfl
      intro q _
      exact iV q
    _ = (dk R Q T).card:=
      gf
    _ ≤ R ^ 4:= t4
theorem oX {A A' B B':Finset ℕ} {m:ℕ}
    (hA:A' ⊆ A) (hB:B' ⊆ B):
    aw A' B' m ≤ aw A B m:= by
  rw [aw,aw]
  apply Finset.card_le_card
  intro p hp
  have hp':= Finset.mem_filter.mp hp
  have hpAB:= Finset.mem_product.mp hp'.1
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hA hpAB.1,hB hpAB.2⟩,hp'.2⟩
theorem ri
    {R:ℕ} {Q:Finset ℕ} {T:ℕ → Finset ℕ}
    (hrange:∀ q ∈ Q,T q ⊆ ah R)
    (hcross:CrossCompatibleOn Q T)
    {q:ℕ} (hq:q ∈ Q) (e:cD):
    ¬jS e (eo R Q T q):= by
  classical
  intro heclean
  have heT:jS e (T q):= by
    exact ⟨heclean.1,
      ds q heclean.2.1,
      ds q heclean.2.2.1,
      ds q heclean.2.2.2.1,
      ds q heclean.2.2.2.2⟩
  have heUniv:e ∈ cT R:= by
    rw [tV]
    exact ⟨hrange q hq heT.2.1,hrange q hq heT.2.2.1,
      hrange q hq heT.2.2.2.1,hrange q hq heT.2.2.2.2⟩
  have heOcc:e ∈ fs R Q T:=
    mv.mpr ⟨heUniv,⟨q,hq,heT⟩⟩
  have hspec:= qQ
    (show ∃ i ∈ Q,jS e (T i) from ⟨q,hq,heT⟩)
  have zm:l8 Q T e = q:=
    kz hcross hspec.1 hq hspec.2 heT
  have hdeleted:(q,e.a) ∈ dk R Q T:= by
    rw [dk]
    apply Finset.mem_image.mpr
    exact ⟨e,heOcc,by simp [zm]⟩
  have heaClean:= heclean.2.1
  exact (Finset.mem_filter.mp heaClean).2 hdeleted
theorem py
    {R:ℕ} {Q:Finset ℕ} {T:ℕ → Finset ℕ}
    (hrange:∀ q ∈ Q,T q ⊆ ah R)
    (hcross:CrossCompatibleOn Q T)
    {q:ℕ} (hq:q ∈ Q) (m:ℕ):
    aw (eo R Q T q) (eo R Q T q) m ≤ 2:= by
  apply kx
  apply j0
  exact ri hrange hcross hq
theorem qB
    {R:ℕ} {Q:Finset ℕ} {T:ℕ → Finset ℕ}
    (hrange:∀ q ∈ Q,T q ⊆ ah R)
    (hcross:CrossCompatibleOn Q T):
    ∀ i ∈ Q,∀ j ∈ Q,∀ m:ℕ,
      aw (eo R Q T i)
        (eo R Q T j) m ≤ 2:= by
  intro i hi j hj m
  by_cases hij:i = j
  · subst j
    exact py hrange hcross hi m
  · exact (oX (ds i) (ds j)).trans
      (hcross i hi j hj hij m)
theorem exists_compatible_cleaning
    {R:ℕ} {Q:Finset ℕ} {T:ℕ → Finset ℕ}
    (hrange:∀ q ∈ Q,T q ⊆ ah R)
    (hcross:CrossCompatibleOn Q T):
    ∃ S:ℕ → Finset ℕ,
      (∀ q ∈ Q,S q ⊆ T q) ∧
      (∀ i ∈ Q,∀ j ∈ Q,∀ m:ℕ,
        aw (S i) (S j) m ≤ 2) ∧
      (∑ q ∈ Q,((T q).card - (S q).card) ≤ R ^ 4):= by
  refine ⟨eo R Q T,?_,?_,?_⟩
  · intro q _
    exact ds q
  · exact qB hrange hcross
  · exact lj
end CollisionCleaning
end Erdos796
namespace Erdos796
namespace SmoothFiberCross
def bp (A:Finset ℕ) (R q:ℕ):Finset ℕ:=
  (ah R).filter fun u => q * u ∈ A
@[simp]
theorem ed {A:Finset ℕ} {R q u:ℕ}:
    u ∈ bp A R q ↔ u ∈ ah R ∧ q * u ∈ A:= by
  simp [bp]
theorem o5 (A:Finset ℕ) (R q:ℕ):
    bp A R q ⊆ ah R:=
  Finset.filter_subset _ _
theorem fZ
    {R q Q u v:ℕ} (hq:q.Prime) (hQ:Q.Prime) (hneq:q ≠ Q)
    (hqR:R < q) (_hu:u ∈ ah R) (hv:v ∈ ah R):
    q * u ≠ Q * v:= by
  intro heq
  have hqdvd:q ∣ Q * v:= by
    rw [← heq]
    exact dvd_mul_right q u
  rcases hq.dvd_or_dvd hqdvd with hqQ | hqv
  · exact hneq ((Nat.prime_dvd_prime_iff_eq hq hQ).mp hqQ)
  · have hvPos:0 < v:= (mem_positiveIcc.mp hv).1
    have hqvle:q ≤ v:= Nat.le_of_dvd hvPos hqv
    have hvR:v ≤ R:= (mem_positiveIcc.mp hv).2
    omega
def strictOrder (a b:ℕ):ℕ × ℕ:=
  if a < b then (a,b) else (b,a)
theorem nY
    {A:Finset ℕ} {a b M:ℕ} (ha:a ∈ A) (hb:b ∈ A)
    (hne:a ≠ b) (hprod:a * b = M):
    strictOrder a b ∈
      (A ×ˢ A).filter (fun xy => xy.1 < xy.2 ∧ xy.1 * xy.2 = M):= by
  by_cases hab:a < b
  · simp [strictOrder,hab,ha,hb,hprod]
  · have hba:b < a:= Nat.lt_of_le_of_ne (Nat.le_of_not_gt hab) hne.symm
    simp [strictOrder,hab,ha,hb,hba,Nat.mul_comm,hprod]
theorem vs {a b c d:ℕ}
    (h:strictOrder a b = strictOrder c d):
    (a = c ∧ b = d) ∨ (a = d ∧ b = c):= by
  by_cases hablt:a < b <;> by_cases hcdlt:c < d
  · simp [strictOrder,hablt,hcdlt,Prod.ext_iff] at h
    exact Or.inl h
  · simp [strictOrder,hablt,hcdlt,Prod.ext_iff] at h
    exact Or.inr h
  · simp [strictOrder,hablt,hcdlt,Prod.ext_iff] at h
    exact Or.inr ⟨h.2,h.1⟩
  · simp [strictOrder,hablt,hcdlt,Prod.ext_iff] at h
    exact Or.inl ⟨h.2,h.1⟩
def jV (q Q:ℕ) (uv:ℕ × ℕ):ℕ × ℕ:=
  strictOrder (q * uv.1) (Q * uv.2)
theorem tR
    {A:Finset ℕ} {R q Q m:ℕ}
    (hq:q.Prime) (hQ:Q.Prime) (hneq:q ≠ Q)
    (hqR:R < q) {uv:ℕ × ℕ}
    (huv:uv ∈
      ((bp A R q ×ˢ bp A R Q).filter
        fun uv => uv.1 * uv.2 = m)):
    jV q Q uv ∈
      ((A ×ˢ A).filter fun xy =>
        xy.1 < xy.2 ∧ xy.1 * xy.2 = q * Q * m):= by
  have huv':= Finset.mem_filter.mp huv
  have hmem:= Finset.mem_product.mp huv'.1
  have hu:= ed.mp hmem.1
  have hv:= ed.mp hmem.2
  apply nY hu.2 hv.2
  · exact fZ hq hQ hneq hqR hu.1 hv.1
  · calc
      (q * uv.1) * (Q * uv.2) = q * Q * (uv.1 * uv.2):= by ring
      _ = q * Q * m:= by rw [huv'.2]
theorem n4
    {A:Finset ℕ} {R q Q m:ℕ}
    (hq:q.Prime) (hQ:Q.Prime) (hneq:q ≠ Q)
    (hqR:R < q):
    Set.InjOn (jV q Q)
      (((bp A R q ×ˢ bp A R Q).filter
        fun uv => uv.1 * uv.2 = m):Set (ℕ × ℕ)):= by
  intro uv huv xy hxy heq
  have huv':= Finset.mem_filter.mp huv
  have hxy':= Finset.mem_filter.mp hxy
  have huvMem:= Finset.mem_product.mp huv'.1
  have hxyMem:= Finset.mem_product.mp hxy'.1
  have hu:= (ed.mp huvMem.1).1
  have hv:= (ed.mp huvMem.2).1
  have hx:= (ed.mp hxyMem.1).1
  have hy:= (ed.mp hxyMem.2).1
  have hquv:q * uv.1 ≠ Q * uv.2:=
    fZ hq hQ hneq hqR hu hv
  have hqxy:q * xy.1 ≠ Q * xy.2:=
    fZ hq hQ hneq hqR hx hy
  have hunordered:= vs heq
  rcases hunordered with hsame | hswap
  · apply Prod.ext
    · exact Nat.eq_of_mul_eq_mul_left hq.pos hsame.1
    · exact Nat.eq_of_mul_eq_mul_left hQ.pos hsame.2
  · exfalso
    exact fZ hq hQ hneq hqR hu hy hswap.1
theorem jC
    {A:Finset ℕ} {R q Q m:ℕ}
    (hq:q.Prime) (hQ:Q.Prime) (hneq:q ≠ Q)
    (hqR:R < q):
    aw (bp A R q) (bp A R Q) m ≤
      b5 A (q * Q * m):= by
  let S:= ((bp A R q ×ˢ bp A R Q).filter
    fun uv => uv.1 * uv.2 = m)
  let P:= ((A ×ˢ A).filter fun xy =>
    xy.1 < xy.2 ∧ xy.1 * xy.2 = q * Q * m)
  have hmap:S.image (jV q Q) ⊆ P:= by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨uv,huv,rfl⟩
    exact tR hq hQ hneq hqR huv
  calc
    aw (bp A R q) (bp A R Q) m = S.card:= rfl
    _ = (S.image (jV q Q)).card:= by
      symm
      apply Finset.card_image_of_injOn
      exact n4 hq hQ hneq hqR
    _ ≤ P.card:= Finset.card_le_card hmap
    _ = b5 A (q * Q * m):= rfl
theorem gn
    {n R:ℕ} {A Qs:Finset ℕ}
    (hA:Admissible n A)
    (hprime:∀ q ∈ Qs,q.Prime)
    (hlarge:∀ q ∈ Qs,R < q):
    CollisionCleaning.CrossCompatibleOn Qs (bp A R):= by
  intro q hq Q hQ hneq m
  exact (jC
    (hprime q hq) (hprime Q hQ) hneq (hlarge q hq)).trans
      (hA.2 (q * Q * m))
end SmoothFiberCross
end Erdos796
namespace Erdos796
open scoped BigOperators
namespace BucketCompression
def fq (Q:Finset ℕ) (bucket:ℕ → ℕ) (j:ℕ):Finset ℕ:=
  Q.filter fun q => bucket q = j
def b3 (Q:Finset ℕ) (bucket:ℕ → ℕ):Finset ℕ:=
  Q.image bucket
theorem mf {Q:Finset ℕ} {bucket:ℕ → ℕ} {j q:ℕ}:
    q ∈ fq Q bucket j ↔ q ∈ Q ∧ bucket q = j:= by
  simp [fq]
@[simp]
theorem nr {Q:Finset ℕ} {bucket:ℕ → ℕ} {j:ℕ}:
    j ∈ b3 Q bucket ↔ ∃ q ∈ Q,bucket q = j:= by
  simp [b3]
theorem p8 {Q:Finset ℕ} {bucket:ℕ → ℕ}
    {j:ℕ} (hj:j ∈ b3 Q bucket):
    (fq Q bucket j).Nonempty:= by
  rcases nr.mp hj with ⟨q,hq,rfl⟩
  exact ⟨q,mf.mpr ⟨hq,rfl⟩⟩
noncomputable def representative
    (Q:Finset ℕ) (bucket:ℕ → ℕ) (S:ℕ → Finset ℕ) (j:ℕ):ℕ:= by
  classical
  exact if h:(fq Q bucket j).Nonempty then
    Classical.choose
      (Finset.exists_max_image (fq Q bucket j)
        (fun q => (S q).card) h)
  else 0
theorem lf
    {Q:Finset ℕ} {bucket:ℕ → ℕ} {S:ℕ → Finset ℕ} {j:ℕ}
    (hj:j ∈ b3 Q bucket):
    representative Q bucket S j ∈ fq Q bucket j ∧
      ∀ q ∈ fq Q bucket j,
        (S q).card ≤ (S (representative Q bucket S j)).card:= by
  classical
  have hne:= p8 hj
  rw [representative,dif_pos hne]
  exact Classical.choose_spec
    (Finset.exists_max_image (fq Q bucket j)
      (fun q => (S q).card) hne)
theorem iW
    {Q:Finset ℕ} {bucket:ℕ → ℕ} {S:ℕ → Finset ℕ} {j:ℕ}
    (hj:j ∈ b3 Q bucket):
    representative Q bucket S j ∈ Q:=
  (mf.mp (lf hj).1).1
theorem tQ
    {Q:Finset ℕ} {bucket:ℕ → ℕ} {S:ℕ → Finset ℕ} {j:ℕ}
    (hj:j ∈ b3 Q bucket):
    bucket (representative Q bucket S j) = j:=
  (mf.mp (lf hj).1).2
theorem iN
    {Q:Finset ℕ} {bucket:ℕ → ℕ} {S:ℕ → Finset ℕ}
    {j q:ℕ} (hj:j ∈ b3 Q bucket)
    (hq:q ∈ Q) (hbq:bucket q = j):
    (S q).card ≤ (S (representative Q bucket S j)).card:=
  (lf hj).2 q (mf.mpr ⟨hq,hbq⟩)
noncomputable def bt
    (Q:Finset ℕ) (bucket:ℕ → ℕ) (S:ℕ → Finset ℕ) (j:ℕ):
    Finset ℕ:= by
  classical
  exact if j ∈ b3 Q bucket then S (representative Q bucket S j)
    else ∅
theorem b1
    {Q:Finset ℕ} {bucket:ℕ → ℕ} {S:ℕ → Finset ℕ} {j:ℕ}
    (hj:j ∈ b3 Q bucket):
    bt Q bucket S j = S (representative Q bucket S j):= by
  classical
  simp [bt,hj]
theorem cj
    {Q:Finset ℕ} {bucket:ℕ → ℕ} {S:ℕ → Finset ℕ} {j:ℕ}
    (hj:j ∉ b3 Q bucket):
    bt Q bucket S j = ∅:= by
  classical
  simp [bt,hj]
theorem tb
    {Q:Finset ℕ} {bucket:ℕ → ℕ} {S:ℕ → Finset ℕ}
    (hrange:∀ q ∈ Q,S q ⊆ ah (bucket q)) (j:ℕ):
    bt Q bucket S j ⊆ ah j:= by
  classical
  by_cases hj:j ∈ b3 Q bucket
  · have hmem:representative Q bucket S j ∈ Q:=
      iW (Q:= Q) (bucket:= bucket) (S:= S) hj
    have hb:bucket (representative Q bucket S j) = j:=
      tQ (Q:= Q) (bucket:= bucket) (S:= S) hj
    rw [b1 hj]
    intro x hx
    have hr:= hrange _ hmem hx
    simpa [hb] using hr
  · rw [cj hj]
    exact Finset.empty_subset _
theorem p4
    {Q:Finset ℕ} {bucket:ℕ → ℕ} {S:ℕ → Finset ℕ}
    (hcompat:∀ q ∈ Q,∀ r ∈ Q,∀ m:ℕ,
      aw (S q) (S r) m ≤ 2):
    ∀ i j m:ℕ,
      aw (bt Q bucket S i)
        (bt Q bucket S j) m ≤ 2:= by
  classical
  intro i j m
  by_cases hi:i ∈ b3 Q bucket
  · by_cases hj:j ∈ b3 Q bucket
    · rw [b1 hi,b1 hj]
      exact hcompat _
        (iW (Q:= Q) (bucket:= bucket) (S:= S) hi) _
        (iW (Q:= Q) (bucket:= bucket) (S:= S) hj) m
    · rw [cj hj]
      simp [aw]
  · rw [cj hi]
    simp [aw]
theorem jx
    {Q:Finset ℕ} {bucket:ℕ → ℕ} {S:ℕ → Finset ℕ}
    (hrange:∀ q ∈ Q,S q ⊆ ah (bucket q))
    (hcompat:∀ q ∈ Q,∀ r ∈ Q,∀ m:ℕ,
      aw (S q) (S r) m ≤ 2):
    Compatible (bt Q bucket S):= by
  exact ⟨tb hrange,
    p4 hcompat⟩
end BucketCompression
end Erdos796
namespace Erdos796
open scoped BigOperators
namespace SmoothStructural
open SmoothFiberCross BucketCompression
theorem cofactorFiber_subset_quotient
    {n R q:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    (hq:q ∈ ak n):
    bp A R q ⊆ ah (n / q):= by
  intro u hu
  have hu':= ed.mp hu
  have hqu:= mem_positiveIcc.mp (hA.1 hu'.2)
  have hqpos:= (mem_largePrimes.mp hq).2.2.pos
  apply mem_positiveIcc.mpr
  constructor
  · exact (mem_positiveIcc.mp hu'.1).1
  · apply (Nat.le_div_iff_mul_le hqpos).mpr
    simpa [Nat.mul_comm] using hqu.2
theorem largePrime_gt_cofactorRange
    {n R q:ℕ} (hR:R ≤ n.sqrt) (hq:q ∈ ak n):
    R < q:=
  hR.trans_lt (mem_largePrimes.mp hq).1
theorem largePrimes_are_prime {n q:ℕ} (hq:q ∈ ak n):
    q.Prime:=
  (mem_largePrimes.mp hq).2.2
end SmoothStructural
end Erdos796
namespace Erdos796
open scoped BigOperators
namespace SmoothAugmentation
open PruningArithmetic SmoothFiberCross BucketCompression CollisionCleaning
noncomputable def aP
    (A:Finset ℕ) (R Z q:ℕ):Finset ℕ:= by
  classical
  exact (bp A R q).filter (d5 Z)
@[simp]
theorem mu
    {A:Finset ℕ} {R Z q u:ℕ}:
    u ∈ aP A R Z q ↔
      u ∈ ah R ∧ q * u ∈ A ∧ d5 Z u:= by
  classical
  simp [aP,and_assoc]
theorem bZ
    (A:Finset ℕ) (R Z q:ℕ):
    aP A R Z q ⊆ bp A R q:= by
  classical
  exact Finset.filter_subset _ _
theorem mW
    (A:Finset ℕ) (R Z q:ℕ):
    aP A R Z q ⊆ ah R:=
  (bZ A R Z q).trans
    (o5 A R q)
theorem pb
    {A:Finset ℕ} {R Z q u:ℕ}
    (hu:u ∈ aP A R Z q):d5 Z u:=
  (mu.mp hu).2.2
theorem j2
    {n R Z:ℕ} {A Qs:Finset ℕ}
    (hA:Admissible n A)
    (hprime:∀ q ∈ Qs,q.Prime)
    (hlarge:∀ q ∈ Qs,R < q):
    CrossCompatibleOn Qs (aP A R Z):= by
  intro q hq Q hQ hneq m
  exact (oX
      (bZ A R Z q)
      (bZ A R Z Q)).trans
    (gn hA hprime hlarge q hq Q hQ hneq m)
theorem lu
    {n R Z:ℕ} {A Qs:Finset ℕ}
    (hA:Admissible n A)
    (hprime:∀ q ∈ Qs,q.Prime)
    (hlarge:∀ q ∈ Qs,R < q):
    ∃ S:ℕ → Finset ℕ,
      (∀ q ∈ Qs,S q ⊆ aP A R Z q) ∧
      (∀ i ∈ Qs,∀ j ∈ Qs,∀ m:ℕ,
        aw (S i) (S j) m ≤ 2) ∧
      (∑ q ∈ Qs,
        ((aP A R Z q).card - (S q).card) ≤ R ^ 4):= by
  apply exists_compatible_cleaning
  · intro q _
    exact mW A R Z q
  · exact j2 hA hprime hlarge
theorem rr
    {Z:ℕ} {Q:Finset ℕ} {bucket:ℕ → ℕ}
    {S:ℕ → Finset ℕ}
    (hSmooth:∀ q ∈ Q,∀ x ∈ S q,d5 Z x):
    ∀ j,∀ x ∈ bt Q bucket S j,d5 Z x:= by
  intro j x hx
  by_cases hj:j ∈ b3 Q bucket
  · rw [b1 hj] at hx
    exact hSmooth _ (iW hj) x hx
  · rw [cj hj] at hx
    simp at hx
def primeTailScore (n Z:ℕ):ℕ:=
  ∑ j ∈ Finset.Icc 1 n.sqrt,
    ao n j * (cY Z j).card
theorem pg
    {n Z:ℕ} {S:ℕ → Finset ℕ}
    (hSrange:∀ j,S j ⊆ ah j)
    (hSmooth:∀ j,∀ x ∈ S j,d5 Z x):
    bd n (b2 Z S) =
      bd n S + primeTailScore n Z:= by
  unfold bd primeTailScore
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [te hSrange hSmooth]
  exact Nat.mul_add _ _ _
theorem q8
    {n:ℕ} {S:ℕ → Finset ℕ}
    (_hrange:∀ q ∈ ak n,S q ⊆ ah (n / q)):
    ∑ q ∈ ak n,(S q).card ≤
      bd n
        (bt (ak n) (fun q => n / q) S):= by
  let V:= bt (ak n) (fun q => n / q) S
  calc
    ∑ q ∈ ak n,(S q).card ≤
        ∑ q ∈ ak n,(V (n / q)).card:= by
      apply Finset.sum_le_sum
      intro q hq
      have hj:n / q ∈
          b3 (ak n) (fun r => n / r):=
        nr.mpr ⟨q,hq,rfl⟩
      rw [show V (n / q) =
          S (representative (ak n) (fun r => n / r) S (n / q)) by
        exact b1 hj]
      exact iN hj hq rfl
    _ = bd n V:= cI n V
theorem jA
    {n R Z:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    (hR:R ≤ n.sqrt):
    (∑ q ∈ ak n,
        (aP A R Z q).card) + primeTailScore n Z ≤
      G n + R ^ 4:= by
  obtain ⟨S,hSsub,hScompat,hcost⟩:=
    lu hA
      (fun q hq => SmoothStructural.largePrimes_are_prime hq)
      (fun q hq => SmoothStructural.largePrime_gt_cofactorRange hR hq)
  let V:= bt (ak n) (fun q => n / q) S
  let U:= b2 Z V
  have hSrange:∀ q ∈ ak n,
      S q ⊆ ah (n / q):= by
    intro q hq
    exact (hSsub q hq).trans
      ((bZ A R Z q).trans
        (SmoothStructural.cofactorFiber_subset_quotient hA hq))
  have hV:Compatible V:= jx hSrange hScompat
  have hVsmooth:∀ j,∀ x ∈ V j,d5 Z x:= by
    apply rr
    intro q hq x hx
    exact pb (hSsub q hq hx)
  have hU:Compatible U:= pw hV hVsmooth
  have hscore:bd n U = bd n V + primeTailScore n Z:=
    pg hV.1 hVsmooth
  have hcleaned:
      ∑ q ∈ ak n,(S q).card ≤ bd n V:=
    q8 hSrange
  have hsplit:
      ∑ q ∈ ak n,
          (aP A R Z q).card =
        (∑ q ∈ ak n,
          ((aP A R Z q).card - (S q).card)) +
        ∑ q ∈ ak n,(S q).card:= by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hcard:= Finset.card_le_card (hSsub q hq)
    omega
  have hmodel:bd n U ≤ G n:= pH hU n
  rw [hsplit]
  omega
end SmoothAugmentation
end Erdos796
namespace Erdos796
namespace Bipartite
variable {X Y:Type*} [DecidableEq X] [DecidableEq Y]
def C4Free (E:Finset (X × Y)):Prop:=
  ∀ ⦃x₁ x₂:X⦄ ⦃y₁ y₂:Y⦄,
    (x₁,y₁) ∈ E →
    (x₁,y₂) ∈ E →
    (x₂,y₁) ∈ E →
    (x₂,y₂) ∈ E →
    x₁ = x₂ ∨ y₁ = y₂
end Bipartite
end Erdos796
namespace Erdos796
namespace Bipartite
open scoped BigOperators
variable {X Y:Type*} [DecidableEq X] [DecidableEq Y]
def leftDegree (E:Finset (X × Y)) (L:Finset X) (y:Y):ℕ:=
  (L.filter fun x => (x,y) ∈ E).card
def fr (E:Finset (X × Y)) (R:Finset Y)
    (s:Finset X):Finset Y:=
  R.filter fun y => ∀ x ∈ s,(x,y) ∈ E
def edgeCount (E:Finset (X × Y)) (L:Finset X) (R:Finset Y):ℕ:=
  ∑ y ∈ R,leftDegree E L y
theorem nG {E:Finset (X × Y)} (hE:C4Free E)
    (R:Finset Y) {s:Finset X} (hs:s.card = 2):
    (fr E R s).card ≤ 1:= by
  rcases Finset.card_eq_two.mp hs with ⟨x₁,x₂,hxx,rfl⟩
  rw [Finset.card_le_one_iff]
  intro y₁ y₂ hy₁ hy₂
  have h₁:= (Finset.mem_filter.mp hy₁).2
  have h₂:= (Finset.mem_filter.mp hy₂).2
  exact
    (hE (h₁ x₁ (by simp)) (h₂ x₁ (by simp))
      (h₁ x₂ (by simp)) (h₂ x₂ (by simp))).resolve_left hxx
theorem mE {E:Finset (X × Y)} (hE:C4Free E)
    (L:Finset X) (R:Finset Y):
    (∑ s ∈ L.powersetCard 2,(fr E R s).card) ≤
      Nat.choose L.card 2:= by
  calc
    (∑ s ∈ L.powersetCard 2,(fr E R s).card)
        ≤ ∑ _s ∈ L.powersetCard 2,1:= by
          apply Finset.sum_le_sum
          intro s hs
          exact nG hE R
            (Finset.mem_powersetCard.mp hs).2
    _ = (L.powersetCard 2).card:= by simp
    _ = Nat.choose L.card 2:= Finset.card_powersetCard 2 L
theorem f6
    (E:Finset (X × Y)) (L:Finset X) (R:Finset Y):
    (∑ s ∈ L.powersetCard 2,(fr E R s).card) =
      ∑ y ∈ R,Nat.choose (leftDegree E L y) 2:= by
  let rel:Finset X → Y → Prop:= fun s y => ∀ x ∈ s,(x,y) ∈ E
  have hbelow (y:Y):
      (L.powersetCard 2).bipartiteBelow rel y =
        (L.filter fun x => (x,y) ∈ E).powersetCard 2:= by
    ext s
    simp only [Finset.mem_bipartiteBelow,Finset.mem_powersetCard,
      rel]
    constructor
    · rintro ⟨⟨hsL,hscard⟩,hsE⟩
      exact ⟨fun x hx => Finset.mem_filter.mpr ⟨hsL hx,hsE x hx⟩,hscard⟩
    · rintro ⟨hs,hscard⟩
      exact ⟨⟨fun x hx => (Finset.mem_filter.mp (hs hx)).1,hscard⟩,
        fun x hx => (Finset.mem_filter.mp (hs hx)).2⟩
  calc
    (∑ s ∈ L.powersetCard 2,(fr E R s).card) =
        ∑ s ∈ L.powersetCard 2,(R.bipartiteAbove rel s).card:= by
          rfl
    _ = ∑ y ∈ R,((L.powersetCard 2).bipartiteBelow rel y).card:= by
          simpa using
            (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
              (r:= rel) (s:= L.powersetCard 2) (t:= R))
    _ = ∑ y ∈ R,Nat.choose (leftDegree E L y) 2:= by
          apply Finset.sum_congr rfl
          intro y hy
          rw [hbelow,Finset.card_powersetCard]
          rfl
theorem sum_choose_leftDegree_le_choose {E:Finset (X × Y)} (hE:C4Free E)
    (L:Finset X) (R:Finset Y):
    (∑ y ∈ R,Nat.choose (leftDegree E L y) 2) ≤ Nat.choose L.card 2:= by
  rw [← f6 E L R]
  exact mE hE L R
theorem uh
    (E:Finset (X × Y)) (L:Finset X) (R:Finset Y):
    (∑ y ∈ R,(leftDegree E L y:ℝ) ^ 2) =
      (edgeCount E L R:ℝ) +
        2 * ∑ y ∈ R,(Nat.choose (leftDegree E L y) 2:ℝ):= by
  have hterm (d:ℕ):
      (d:ℝ) ^ 2 = (d:ℝ) + 2 * (Nat.choose d 2:ℝ):= by
    rw [Nat.cast_choose_two]
    ring
  calc
    (∑ y ∈ R,(leftDegree E L y:ℝ) ^ 2) =
        ∑ y ∈ R,((leftDegree E L y:ℝ) +
          2 * (Nat.choose (leftDegree E L y) 2:ℝ)):= by
            apply Finset.sum_congr rfl
            intro y hy
            exact hterm (leftDegree E L y)
    _ = (edgeCount E L R:ℝ) +
        2 * ∑ y ∈ R,(Nat.choose (leftDegree E L y) 2:ℝ):= by
          simp only [Finset.sum_add_distrib,Finset.mul_sum]
          simp [edgeCount]
theorem w0 {E:Finset (X × Y)} (hE:C4Free E)
    (L:Finset X) (R:Finset Y):
    (edgeCount E L R:ℝ) ^ 2 ≤
      (R.card:ℝ) *
        ((edgeCount E L R:ℝ) + 2 * (Nat.choose L.card 2:ℝ)):= by
  have hpairsNat:= sum_choose_leftDegree_le_choose hE L R
  have hpairs:
      (∑ y ∈ R,(Nat.choose (leftDegree E L y) 2:ℝ)) ≤
        (Nat.choose L.card 2:ℝ):= by
    exact_mod_cast hpairsNat
  have hsquares:
      (∑ y ∈ R,(leftDegree E L y:ℝ) ^ 2) ≤
        (edgeCount E L R:ℝ) + 2 * (Nat.choose L.card 2:ℝ):= by
    rw [uh E L R]
    gcongr
  calc
    (edgeCount E L R:ℝ) ^ 2 =
        (∑ y ∈ R,(leftDegree E L y:ℝ)) ^ 2:= by
          simp [edgeCount]
    _ ≤ (R.card:ℝ) * ∑ y ∈ R,(leftDegree E L y:ℝ) ^ 2:= by
          exact sq_sum_le_card_mul_sum_sq
    _ ≤ (R.card:ℝ) *
        ((edgeCount E L R:ℝ) + 2 * (Nat.choose L.card 2:ℝ)):= by
          exact mul_le_mul_of_nonneg_left hsquares (Nat.cast_nonneg R.card)
theorem edgeCount_le_card_add_sqrt {E:Finset (X × Y)} (hE:C4Free E)
    (L:Finset X) (R:Finset Y):
    (edgeCount E L R:ℝ) ≤
      (R.card:ℝ) +
        Real.sqrt (2 * (R.card:ℝ) * (Nat.choose L.card 2:ℝ)):= by
  set e:ℝ:= (edgeCount E L R:ℝ)
  set r:ℝ:= (R.card:ℝ)
  set c:ℝ:= (Nat.choose L.card 2:ℝ)
  have he:0 ≤ e:= by positivity
  have hr:0 ≤ r:= by positivity
  have hc:0 ≤ c:= by positivity
  have hq:e ^ 2 ≤ r * (e + 2 * c):= by
    simpa [e,r,c] using w0 hE L R
  have hrad:0 ≤ 2 * r * c:= mul_nonneg (mul_nonneg (by norm_num) hr) hc
  have hsqrt:0 ≤ Real.sqrt (2 * r * c):= Real.sqrt_nonneg _
  have hsqrt_sq:Real.sqrt (2 * r * c) ^ 2 = 2 * r * c:=
    Real.sq_sqrt hrad
  by_cases her:e ≤ r
  · dsimp [e,r,c]
    dsimp [e,r,c] at her hsqrt
    linarith
  · have hre:r ≤ e:= (lt_of_not_ge her).le
    have hshift:0 ≤ e - r:= sub_nonneg.mpr hre
    have hshift_sq:(e - r) ^ 2 ≤ 2 * r * c:= by
      nlinarith [mul_nonneg hr (sub_nonneg.mpr hre)]
    have hshift_le:e - r ≤ Real.sqrt (2 * r * c):= by
      nlinarith
    dsimp [e,r,c] at hshift_le ⊢
    linarith
end Bipartite
end Erdos796
namespace Erdos796
open scoped Nat.Prime
namespace PairwiseOverlap
def ap (u q r:ℕ):ℕ:= u * q * r
theorem oD
    {u v q r Q R:ℕ}
    (hv:0 < v)
    (hq:q.Prime) (hr:r.Prime) (hQ:Q.Prime) (hR:R.Prime)
    (hvq:v < q) (hvr:v < r)
    (hqr:r < q) (hQR:R < Q)
    (heq:ap u q r = ap v Q R):
    u = v ∧ q = Q ∧ r = R:= by
  have hqdvd:q ∣ v * Q * R:= by
    refine ⟨u * r,?_⟩
    calc
      v * Q * R = u * q * r:= heq.symm
      _ = q * (u * r):= by ring
  have hrdvd:r ∣ v * Q * R:= by
    refine ⟨u * q,?_⟩
    calc
      v * Q * R = u * q * r:= heq.symm
      _ = r * (u * q):= by ring
  have hq_cases:q = Q ∨ q = R:= by
    rcases hq.dvd_mul.mp hqdvd with hqvQ | hqR'
    · rcases hq.dvd_mul.mp hqvQ with hqv | hqQ'
      · have hqle:q ≤ v:= Nat.le_of_dvd hv hqv
        exact False.elim ((Nat.not_lt_of_ge hqle) hvq)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hQ).mp hqQ')
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hR).mp hqR')
  have hr_cases:r = Q ∨ r = R:= by
    rcases hr.dvd_mul.mp hrdvd with hrvQ | hrR'
    · rcases hr.dvd_mul.mp hrvQ with hrv | hrQ'
      · have hrle:r ≤ v:= Nat.le_of_dvd hv hrv
        exact False.elim ((Nat.not_lt_of_ge hrle) hvr)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hQ).mp hrQ')
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hR).mp hrR')
  have hprimePairs:q = Q ∧ r = R:= by
    rcases hq_cases with hqQ | hqR'
    · rcases hr_cases with hrQ' | hrR'
      · exfalso
        subst Q
        exact (Nat.ne_of_lt hqr) hrQ'
      · exact ⟨hqQ,hrR'⟩
    · rcases hr_cases with hrQ' | hrR'
      · exfalso
        subst Q
        subst R
        exact (Nat.not_lt_of_ge hqr.le) hQR
      · exfalso
        exact (Nat.ne_of_lt hqr) (hqR'.trans hrR'.symm).symm
  rcases hprimePairs with ⟨rfl,rfl⟩
  have huv:u = v:= by
    apply Nat.mul_right_cancel (Nat.mul_pos hq.pos hr.pos)
    simpa [ap,mul_assoc] using heq
  exact ⟨huv,rfl,rfl⟩
structure aO where
  multiplier:ℕ
  largePrime:ℕ
  smallPrime:ℕ
  deriving DecidableEq
def sZ (u q r:ℕ):aO:= ⟨u,q,r⟩
def aO.value (d:aO):ℕ:=
  ap d.multiplier d.largePrime d.smallPrime
def aO.Valid (s t:ℕ) (Q R:Finset ℕ)
    (d:aO):Prop:=
  (d.multiplier = s ∨ d.multiplier = t) ∧
    d.largePrime ∈ Q ∧ d.smallPrime ∈ R ∧
    d.largePrime.Prime ∧ d.smallPrime.Prime ∧
    d.smallPrime < d.largePrime
theorem tL
    {s t:ℕ} {Q R:Finset ℕ}
    (hs:0 < s) (ht:0 < t)
    (hQ:∀ q ∈ Q,s < q ∧ t < q)
    (hR:∀ r ∈ R,s < r ∧ t < r):
    Set.InjOn aO.value
      {d | aO.Valid s t Q R d}:= by
  intro d hd e he hvalue
  have hd':= hd
  have he':= he
  rcases hd' with ⟨hdu,hdq,hdr,hdqp,hdrp,hdrq⟩
  rcases he' with ⟨heu,heq,her,heqp,herp,herq⟩
  have heupos:0 < e.multiplier:= heu.elim (fun h => h ▸ hs) (fun h => h ▸ ht)
  have hdQ:= hQ d.largePrime hdq
  have hdR:= hR d.smallPrime hdr
  have heQ:= hQ e.largePrime heq
  have heR:= hR e.smallPrime her
  have hbound (u:ℕ) (hu:u = s ∨ u = t) (x:ℕ)
      (hx:s < x ∧ t < x):u < x:= by
    rcases hu with rfl | rfl
    · exact hx.1
    · exact hx.2
  have hfactor:= oD
    heupos hdqp hdrp heqp herp
    (hbound e.multiplier heu d.largePrime hdQ)
    (hbound e.multiplier heu d.smallPrime hdR)
    hdrq herq hvalue
  cases d
  cases e
  simp_all
theorem xn
    {s t:ℕ} {Q R:Finset ℕ}
    {d e:aO}
    (hinj:Set.InjOn aO.value
      {x | aO.Valid s t Q R x})
    (hd:aO.Valid s t Q R d)
    (he:aO.Valid s t Q R e)
    (hne:d ≠ e):d.value ≠ e.value:= by
  intro hvalue
  exact hne (hinj hd he hvalue)
def strictOrder (a b:ℕ):ℕ × ℕ:=
  if a < b then (a,b) else (b,a)
theorem strictOrder_fst_lt_snd {a b:ℕ} (hab:a ≠ b):
    (strictOrder a b).1 < (strictOrder a b).2:= by
  unfold strictOrder
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (Nat.le_of_not_gt h) hab.symm
theorem strictOrder_members {A:Finset ℕ} {a b:ℕ}
    (ha:a ∈ A) (hb:b ∈ A):
    (strictOrder a b).1 ∈ A ∧ (strictOrder a b).2 ∈ A:= by
  unfold strictOrder
  split_ifs <;> simp_all
theorem strictOrder_product (a b:ℕ):
    (strictOrder a b).1 * (strictOrder a b).2 = a * b:= by
  unfold strictOrder
  split_ifs <;> simp [Nat.mul_comm]
theorem o9 {a b c d:ℕ}
    (h:strictOrder a b = strictOrder c d):
    (a = c ∧ b = d) ∨ (a = d ∧ b = c):= by
  have hsab:s((strictOrder a b).1,(strictOrder a b).2) = s(a,b):= by
    unfold strictOrder
    split_ifs <;> simp [Sym2.eq_swap]
  have hscd:s((strictOrder c d).1,(strictOrder c d).2) = s(c,d):= by
    unfold strictOrder
    split_ifs <;> simp [Sym2.eq_swap]
  have hs:s(a,b) = s(c,d):= by
    rw [← hsab,h,hscd]
  rw [Sym2.eq_iff] at hs
  rcases hs with hs | hs
  · exact Or.inl hs
  · exact Or.inr hs
theorem strictOrder_ne_of_cross_ne {a b c d:ℕ}
    (hac:a ≠ c) (had:a ≠ d):
    strictOrder a b ≠ strictOrder c d:= by
  intro h
  rcases o9 h with hparallel | hcross
  · exact hac hparallel.1
  · exact had hcross.1
theorem four_strict_solutions_le_count
    {A:Finset ℕ} {m:ℕ} {x₁ x₂ x₃ x₄:ℕ × ℕ}
    (h₁:x₁.1 ∈ A ∧ x₁.2 ∈ A ∧ x₁.1 < x₁.2 ∧ x₁.1 * x₁.2 = m)
    (h₂:x₂.1 ∈ A ∧ x₂.2 ∈ A ∧ x₂.1 < x₂.2 ∧ x₂.1 * x₂.2 = m)
    (h₃:x₃.1 ∈ A ∧ x₃.2 ∈ A ∧ x₃.1 < x₃.2 ∧ x₃.1 * x₃.2 = m)
    (h₄:x₄.1 ∈ A ∧ x₄.2 ∈ A ∧ x₄.1 < x₄.2 ∧ x₄.1 * x₄.2 = m)
    (h₁₂:x₁ ≠ x₂) (h₁₃:x₁ ≠ x₃) (h₁₄:x₁ ≠ x₄)
    (h₂₃:x₂ ≠ x₃) (h₂₄:x₂ ≠ x₄) (h₃₄:x₃ ≠ x₄):
    4 ≤ b5 A m:= by
  let S:Finset (ℕ × ℕ):= {x₁,x₂,x₃,x₄}
  have hcard:S.card = 4:= by
    simp [S,h₁₂,h₁₃,h₁₄,h₂₃,h₂₄,h₃₄]
  have hsub:S ⊆
      (A ×ˢ A).filter fun ab => ab.1 < ab.2 ∧ ab.1 * ab.2 = m:= by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h₁.1,h₁.2.1⟩,h₁.2.2⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h₂.1,h₂.2.1⟩,h₂.2.2⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h₃.1,h₃.2.1⟩,h₃.2.2⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h₄.1,h₄.2.1⟩,h₄.2.2⟩
  rw [b5,← hcard]
  exact Finset.card_le_card hsub
def a4 (A:Finset ℕ) (s t:ℕ) (Q R:Finset ℕ):
    Finset (ℕ × ℕ):=
  (Q ×ˢ R).filter fun qr =>
    qr.1.Prime ∧ qr.2.Prime ∧ qr.2 < qr.1 ∧
      ap s qr.1 qr.2 ∈ A ∧
      ap t qr.1 qr.2 ∈ A
@[simp] theorem mem_overlapGraph {A:Finset ℕ} {s t:ℕ}
    {Q R:Finset ℕ} {q r:ℕ}:
    (q,r) ∈ a4 A s t Q R ↔
      q ∈ Q ∧ r ∈ R ∧ q.Prime ∧ r.Prime ∧ r < q ∧
        ap s q r ∈ A ∧
        ap t q r ∈ A:= by
  simp [a4,and_assoc]
theorem p3
    {A:Finset ℕ} {s t:ℕ} {Q R:Finset ℕ}
    (hs:0 < s) (ht:0 < t) (hst:s ≠ t)
    (hQ:∀ q ∈ Q,s < q ∧ t < q)
    (hR:∀ r ∈ R,s < r ∧ t < r)
    {q₁ q₂ r₁ r₂:ℕ}
    (h₁₁:(q₁,r₁) ∈ a4 A s t Q R)
    (h₁₂:(q₁,r₂) ∈ a4 A s t Q R)
    (h₂₁:(q₂,r₁) ∈ a4 A s t Q R)
    (h₂₂:(q₂,r₂) ∈ a4 A s t Q R)
    (hq:q₁ ≠ q₂) (hr:r₁ ≠ r₂):
    4 ≤ b5 A (s * t * q₁ * q₂ * r₁ * r₂):= by
  have e₁₁:= mem_overlapGraph.mp h₁₁
  have e₁₂:= mem_overlapGraph.mp h₁₂
  have e₂₁:= mem_overlapGraph.mp h₂₁
  have e₂₂:= mem_overlapGraph.mp h₂₂
  let s₁₁:= sZ s q₁ r₁
  let s₁₂:= sZ s q₁ r₂
  let s₂₁:= sZ s q₂ r₁
  let s₂₂:= sZ s q₂ r₂
  let t₁₁:= sZ t q₁ r₁
  let t₁₂:= sZ t q₁ r₂
  let t₂₁:= sZ t q₂ r₁
  let t₂₂:= sZ t q₂ r₂
  have vs₁₁:s₁₁.Valid s t Q R:=
    ⟨Or.inl rfl,e₁₁.1,e₁₁.2.1,e₁₁.2.2.1,e₁₁.2.2.2.1,
      e₁₁.2.2.2.2.1⟩
  have vs₁₂:s₁₂.Valid s t Q R:=
    ⟨Or.inl rfl,e₁₂.1,e₁₂.2.1,e₁₂.2.2.1,e₁₂.2.2.2.1,
      e₁₂.2.2.2.2.1⟩
  have vs₂₁:s₂₁.Valid s t Q R:=
    ⟨Or.inl rfl,e₂₁.1,e₂₁.2.1,e₂₁.2.2.1,e₂₁.2.2.2.1,
      e₂₁.2.2.2.2.1⟩
  have vs₂₂:s₂₂.Valid s t Q R:=
    ⟨Or.inl rfl,e₂₂.1,e₂₂.2.1,e₂₂.2.2.1,e₂₂.2.2.2.1,
      e₂₂.2.2.2.2.1⟩
  have vt₁₁:t₁₁.Valid s t Q R:=
    ⟨Or.inr rfl,e₁₁.1,e₁₁.2.1,e₁₁.2.2.1,e₁₁.2.2.2.1,
      e₁₁.2.2.2.2.1⟩
  have vt₁₂:t₁₂.Valid s t Q R:=
    ⟨Or.inr rfl,e₁₂.1,e₁₂.2.1,e₁₂.2.2.1,e₁₂.2.2.2.1,
      e₁₂.2.2.2.2.1⟩
  have vt₂₁:t₂₁.Valid s t Q R:=
    ⟨Or.inr rfl,e₂₁.1,e₂₁.2.1,e₂₁.2.2.1,e₂₁.2.2.2.1,
      e₂₁.2.2.2.2.1⟩
  have vt₂₂:t₂₂.Valid s t Q R:=
    ⟨Or.inr rfl,e₂₂.1,e₂₂.2.1,e₂₂.2.2.1,e₂₂.2.2.2.1,
      e₂₂.2.2.2.2.1⟩
  have hinj:= tL hs ht hQ hR
  have value_ne {d e:aO}
      (vd:d.Valid s t Q R) (ve:e.Valid s t Q R) (hde:d ≠ e):
      d.value ≠ e.value:= xn hinj vd ve hde
  have multiplier_ne {q r Q' R':ℕ}:
      sZ s q r ≠ sZ t Q' R':= by
    intro h
    exact hst (congrArg aO.multiplier h)
  have large_ne {u r R':ℕ}:sZ u q₁ r ≠ sZ u q₂ R':= by
    intro h
    exact hq (congrArg aO.largePrime h)
  have small_ne {u q Q':ℕ}:sZ u q r₁ ≠ sZ u Q' r₂:= by
    intro h
    exact hr (congrArg aO.smallPrime h)
  let x₁:= strictOrder s₁₁.value t₂₂.value
  let x₂:= strictOrder s₁₂.value t₂₁.value
  let x₃:= strictOrder s₂₁.value t₁₂.value
  let x₄:= strictOrder s₂₂.value t₁₁.value
  have hne₁:s₁₁.value ≠ t₂₂.value:=
    value_ne vs₁₁ vt₂₂ multiplier_ne
  have hne₂:s₁₂.value ≠ t₂₁.value:=
    value_ne vs₁₂ vt₂₁ multiplier_ne
  have hne₃:s₂₁.value ≠ t₁₂.value:=
    value_ne vs₂₁ vt₁₂ multiplier_ne
  have hne₄:s₂₂.value ≠ t₁₁.value:=
    value_ne vs₂₂ vt₁₁ multiplier_ne
  have hx₁:x₁.1 ∈ A ∧ x₁.2 ∈ A ∧ x₁.1 < x₁.2 ∧
      x₁.1 * x₁.2 = s * t * q₁ * q₂ * r₁ * r₂:= by
    refine ⟨(strictOrder_members e₁₁.2.2.2.2.2.1
      e₂₂.2.2.2.2.2.2).1,
      (strictOrder_members e₁₁.2.2.2.2.2.1
      e₂₂.2.2.2.2.2.2).2,strictOrder_fst_lt_snd hne₁,?_⟩
    rw [strictOrder_product]
    simp only [s₁₁,t₂₂,aO.value,sZ,
      ap]
    ring
  have hx₂:x₂.1 ∈ A ∧ x₂.2 ∈ A ∧ x₂.1 < x₂.2 ∧
      x₂.1 * x₂.2 = s * t * q₁ * q₂ * r₁ * r₂:= by
    refine ⟨(strictOrder_members e₁₂.2.2.2.2.2.1
      e₂₁.2.2.2.2.2.2).1,
      (strictOrder_members e₁₂.2.2.2.2.2.1
      e₂₁.2.2.2.2.2.2).2,strictOrder_fst_lt_snd hne₂,?_⟩
    rw [strictOrder_product]
    simp only [s₁₂,t₂₁,aO.value,sZ,
      ap]
    ring
  have hx₃:x₃.1 ∈ A ∧ x₃.2 ∈ A ∧ x₃.1 < x₃.2 ∧
      x₃.1 * x₃.2 = s * t * q₁ * q₂ * r₁ * r₂:= by
    refine ⟨(strictOrder_members e₂₁.2.2.2.2.2.1
      e₁₂.2.2.2.2.2.2).1,
      (strictOrder_members e₂₁.2.2.2.2.2.1
      e₁₂.2.2.2.2.2.2).2,strictOrder_fst_lt_snd hne₃,?_⟩
    rw [strictOrder_product]
    simp only [s₂₁,t₁₂,aO.value,sZ,
      ap]
    ring
  have hx₄:x₄.1 ∈ A ∧ x₄.2 ∈ A ∧ x₄.1 < x₄.2 ∧
      x₄.1 * x₄.2 = s * t * q₁ * q₂ * r₁ * r₂:= by
    refine ⟨(strictOrder_members e₂₂.2.2.2.2.2.1
      e₁₁.2.2.2.2.2.2).1,
      (strictOrder_members e₂₂.2.2.2.2.2.1
      e₁₁.2.2.2.2.2.2).2,strictOrder_fst_lt_snd hne₄,?_⟩
    rw [strictOrder_product]
    simp only [s₂₂,t₁₁,aO.value,sZ,
      ap]
    ring
  have hx₁₂:x₁ ≠ x₂:= strictOrder_ne_of_cross_ne
    (value_ne vs₁₁ vs₁₂ small_ne)
    (value_ne vs₁₁ vt₂₁ multiplier_ne)
  have hx₁₃:x₁ ≠ x₃:= strictOrder_ne_of_cross_ne
    (value_ne vs₁₁ vs₂₁ large_ne)
    (value_ne vs₁₁ vt₁₂ multiplier_ne)
  have hx₁₄:x₁ ≠ x₄:= strictOrder_ne_of_cross_ne
    (value_ne vs₁₁ vs₂₂ large_ne)
    (value_ne vs₁₁ vt₁₁ multiplier_ne)
  have hx₂₃:x₂ ≠ x₃:= strictOrder_ne_of_cross_ne
    (value_ne vs₁₂ vs₂₁ large_ne)
    (value_ne vs₁₂ vt₁₂ multiplier_ne)
  have hx₂₄:x₂ ≠ x₄:= strictOrder_ne_of_cross_ne
    (value_ne vs₁₂ vs₂₂ large_ne)
    (value_ne vs₁₂ vt₁₁ multiplier_ne)
  have hx₃₄:x₃ ≠ x₄:= strictOrder_ne_of_cross_ne
    (value_ne vs₂₁ vs₂₂ small_ne)
    (value_ne vs₂₁ vt₁₁ multiplier_ne)
  exact four_strict_solutions_le_count hx₁ hx₂ hx₃ hx₄
    hx₁₂ hx₁₃ hx₁₄ hx₂₃ hx₂₄ hx₃₄
theorem u6
    {n:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    {s t:ℕ} {Q R:Finset ℕ}
    (hs:0 < s) (ht:0 < t) (hst:s ≠ t)
    (hQ:∀ q ∈ Q,s < q ∧ t < q)
    (hR:∀ r ∈ R,s < r ∧ t < r):
    Bipartite.C4Free (a4 A s t Q R):= by
  intro q₁ q₂ r₁ r₂ h₁₁ h₁₂ h₂₁ h₂₂
  by_cases hq:q₁ = q₂
  · exact Or.inl hq
  by_cases hr:r₁ = r₂
  · exact Or.inr hr
  exfalso
  have hlower:= p3 hs ht hst hQ hR
    h₁₁ h₁₂ h₂₁ h₂₂ hq hr
  have hupper:= hA.2 (s * t * q₁ * q₂ * r₁ * r₂)
  omega
theorem n9
    (A:Finset ℕ) (s t:ℕ) (Q R:Finset ℕ):
    Bipartite.edgeCount (a4 A s t Q R) Q R =
      (a4 A s t Q R).card:= by
  classical
  have hmap:Set.MapsTo Prod.snd
      (a4 A s t Q R:Set (ℕ × ℕ)) (R:Set ℕ):= by
    intro qr hqr
    exact (mem_overlapGraph.mp hqr).2.1
  have hfiber (r:ℕ) (hr:r ∈ R):
      ((a4 A s t Q R).filter fun qr => qr.2 = r).card =
        Bipartite.leftDegree (a4 A s t Q R) Q r:= by
    rw [Bipartite.leftDegree]
    refine Finset.card_bij (fun qr _ => qr.1) ?_ ?_ ?_
    · intro qr hqr
      have hgraph:= (Finset.mem_filter.mp hqr).1
      have hreq:= (Finset.mem_filter.mp hqr).2
      exact Finset.mem_filter.mpr
        ⟨(mem_overlapGraph.mp hgraph).1,by simpa [← hreq] using hgraph⟩
    · intro qr₁ h₁ qr₂ h₂ hfst
      apply Prod.ext hfst
      exact (Finset.mem_filter.mp h₁).2.trans
        (Finset.mem_filter.mp h₂).2.symm
    · intro q hq
      have hqQ:= (Finset.mem_filter.mp hq).1
      have hqrGraph:= (Finset.mem_filter.mp hq).2
      exact ⟨(q,r),Finset.mem_filter.mpr ⟨hqrGraph,rfl⟩,rfl⟩
  calc
    Bipartite.edgeCount (a4 A s t Q R) Q R =
        ∑ r ∈ R,
          ((a4 A s t Q R).filter fun qr => qr.2 = r).card:= by
      apply Finset.sum_congr rfl
      intro r hr
      exact (hfiber r hr).symm
    _ = (a4 A s t Q R).card:= by
      symm
      exact Finset.card_eq_sum_card_fiberwise hmap
theorem rg
    {n:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    {s t:ℕ} {Q R:Finset ℕ}
    (hs:0 < s) (ht:0 < t) (hst:s ≠ t)
    (hQ:∀ q ∈ Q,s < q ∧ t < q)
    (hR:∀ r ∈ R,s < r ∧ t < r):
    (Bipartite.edgeCount (a4 A s t Q R) Q R:ℝ) ≤
      (R.card:ℝ) +
        Real.sqrt (2 * (R.card:ℝ) * (Nat.choose Q.card 2:ℝ)):=
  Bipartite.edgeCount_le_card_add_sqrt
    (u6 hA hs ht hst hQ hR) Q R
theorem oY
    {n:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    {s t:ℕ} {Q R:Finset ℕ}
    (hs:0 < s) (ht:0 < t) (hst:s ≠ t)
    (hQ:∀ q ∈ Q,s < q ∧ t < q)
    (hR:∀ r ∈ R,s < r ∧ t < r):
    ((a4 A s t Q R).card:ℝ) ≤
      (R.card:ℝ) +
        Real.sqrt (2 * (R.card:ℝ) * (Nat.choose Q.card 2:ℝ)):= by
  rw [← n9]
  exact rg hA hs ht hst hQ hR
end PairwiseOverlap
end Erdos796
namespace Erdos796
open scoped BigOperators
theorem ou
    {ι α:Type*} [DecidableEq ι] [DecidableEq α]
    (S:Finset ι) (F:ι → Finset α) (a:ι) (K:ℕ)
    (hpair:∀ j ∈ S,(F a ∩ F j).card ≤ K):
    (F a ∩ S.biUnion F).card ≤ S.card * K:= by
  have hsub:F a ∩ S.biUnion F ⊆ S.biUnion fun j => F a ∩ F j:= by
    intro x hx
    have hx':= Finset.mem_inter.mp hx
    rcases Finset.mem_biUnion.mp hx'.2 with ⟨j,hj,hxj⟩
    exact Finset.mem_biUnion.mpr
      ⟨j,hj,Finset.mem_inter.mpr ⟨hx'.1,hxj⟩⟩
  calc
    (F a ∩ S.biUnion F).card ≤
        (S.biUnion fun j => F a ∩ F j).card:= Finset.card_le_card hsub
    _ ≤ ∑ j ∈ S,(F a ∩ F j).card:= Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ S,K:= by
      apply Finset.sum_le_sum
      intro j hj
      exact hpair j hj
    _ = S.card * K:= by simp
theorem fz
    {ι α:Type*} [DecidableEq ι] [DecidableEq α]
    (S:Finset ι) (F:ι → Finset α) (K:ℕ)
    (hpair:∀ i ∈ S,∀ j ∈ S,i ≠ j → (F i ∩ F j).card ≤ K):
    ∑ i ∈ S,(F i).card ≤ (S.biUnion F).card + S.card ^ 2 * K:= by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have hpairS:
          ∀ i ∈ S,∀ j ∈ S,i ≠ j → (F i ∩ F j).card ≤ K:= by
        intro i hi j hj hij
        exact hpair i (Finset.mem_insert_of_mem hi)
          j (Finset.mem_insert_of_mem hj) hij
      have hih:= ih hpairS
      have hinter:(F a ∩ S.biUnion F).card ≤ S.card * K:= by
        apply ou
        intro j hj
        exact hpair a (Finset.mem_insert_self a S)
          j (Finset.mem_insert_of_mem hj) (by aesop)
      have hunion:= Finset.card_union_add_card_inter (F a) (S.biUnion F)
      rw [Finset.sum_insert ha,Finset.biUnion_insert,
        Finset.card_insert_of_notMem ha]
      nlinarith [hih,hinter,hunion]
end Erdos796
namespace Erdos796
open scoped BigOperators Nat.Prime
namespace SemiprimeFibers
open PairwiseOverlap
def b7 (A:Finset ℕ) (s:ℕ)
    (Q R:Finset ℕ):Finset (ℕ × ℕ):=
  (Q ×ˢ R).filter fun qr =>
    qr.1.Prime ∧ qr.2.Prime ∧ qr.2 < qr.1 ∧
      ap s qr.1 qr.2 ∈ A
@[simp]
theorem e9 {A:Finset ℕ} {s:ℕ}
    {Q R:Finset ℕ} {q r:ℕ}:
    (q,r) ∈ b7 A s Q R ↔
      q ∈ Q ∧ r ∈ R ∧ q.Prime ∧ r.Prime ∧ r < q ∧
        ap s q r ∈ A:= by
  simp [b7,and_assoc]
theorem rl
    (A:Finset ℕ) (s t:ℕ) (Q R:Finset ℕ):
    b7 A s Q R ∩ b7 A t Q R =
      a4 A s t Q R:= by
  ext qr
  rcases qr with ⟨q,r⟩
  simp only [Finset.mem_inter,e9,mem_overlapGraph]
  tauto
theorem eW
    (A:Finset ℕ) (M:Finset ℕ) (Q R:Finset ℕ) (K:ℕ)
    (hoverlap:∀ s ∈ M,∀ t ∈ M,s ≠ t →
      (a4 A s t Q R).card ≤ K):
    ∑ s ∈ M,(b7 A s Q R).card ≤
      (M.biUnion fun s => b7 A s Q R).card +
        M.card ^ 2 * K:= by
  apply fz
  intro s hs t ht hst
  rw [rl]
  exact hoverlap s hs t ht hst
end SemiprimeFibers
end Erdos796
namespace Erdos796
open scoped BigOperators Nat.Prime
namespace SemiprimeTailBudget
open PairwiseOverlap
def cP (n Z:ℕ):Finset (Σ _Q:ℕ,ℕ):=
  (ak n).sigma fun Q => cY Z (n / Q)
@[simp]
theorem f0 {n Z Q r:ℕ}:
    (⟨Q,r⟩:Σ _Q:ℕ,ℕ) ∈ cP n Z ↔
      Q ∈ ak n ∧ r ∈ cY Z (n / Q):= by
  simp [cP]
theorem mj {n Z Q r:ℕ}
    (hQr:(⟨Q,r⟩:Σ _Q:ℕ,ℕ) ∈ cP n Z):
    n.sqrt < Q ∧ Q ≤ n ∧ Q.Prime ∧
      Z < r ∧ r ≤ n / Q ∧ r.Prime ∧ r < Q ∧ Q * r ≤ n:= by
  have hmem:= f0.mp hQr
  have hQ:= mem_largePrimes.mp hmem.1
  have hr:= ce.mp hmem.2
  have hquot:n / Q ≤ n.sqrt:= ea hQ.1
  have hrQ:r < Q:= (hr.2.1.trans hquot).trans_lt hQ.1
  have hQrle:Q * r ≤ n:= by
    have hQpos:0 < Q:= hQ.2.2.pos
    simpa [Nat.mul_comm] using
      (Nat.le_div_iff_mul_le hQpos).mp hr.2.1
  exact ⟨hQ.1,hQ.2.1,hQ.2.2,hr.1,hr.2.1,hr.2.2,
    hrQ,hQrle⟩
theorem vc (n Z:ℕ):
    (cP n Z).card =
      SmoothAugmentation.primeTailScore n Z:= by
  rw [cP,Finset.card_sigma]
  calc
    (∑ Q ∈ ak n,(cY Z (n / Q)).card) =
        bd n (fun j => cY Z j):=
      cI n (fun j => cY Z j)
    _ = SmoothAugmentation.primeTailScore n Z:= by
      rfl
def bg (n Z:ℕ) (A:Finset ℕ) (s:ℕ):
    Finset (Σ _Q:ℕ,ℕ):=
  (cP n Z).filter fun Qr =>
    0 < s ∧ ap s Qr.1 Qr.2 ∈ A
@[simp]
theorem lC {n Z s Q r:ℕ} {A:Finset ℕ}:
    (⟨Q,r⟩:Σ _Q:ℕ,ℕ) ∈ bg n Z A s ↔
      0 < s ∧ Q ∈ ak n ∧
        r ∈ cY Z (n / Q) ∧
        ap s Q r ∈ A:= by
  simp [bg,and_assoc,and_left_comm]
def bS (n Z:ℕ) (A:Finset ℕ) (s t:ℕ):
    Finset (Σ _Q:ℕ,ℕ):=
  (cP n Z).filter fun Qr =>
    0 < s ∧ 0 < t ∧
      ap s Qr.1 Qr.2 ∈ A ∧
      ap t Qr.1 Qr.2 ∈ A
@[simp]
theorem cO {n Z s t Q r:ℕ} {A:Finset ℕ}:
    (⟨Q,r⟩:Σ _Q:ℕ,ℕ) ∈
        bS n Z A s t ↔
      Q ∈ ak n ∧ r ∈ cY Z (n / Q) ∧
        0 < s ∧ 0 < t ∧
        ap s Q r ∈ A ∧
        ap t Q r ∈ A:= by
  simp [bS,and_assoc,and_left_comm,and_comm]
theorem qw
    (n Z:ℕ) (A:Finset ℕ) (s t:ℕ):
    bg n Z A s ∩ bg n Z A t =
      bS n Z A s t:= by
  ext Qr
  rcases Qr with ⟨Q,r⟩
  simp only [Finset.mem_inter,lC,
    cO]
  tauto
def me (n Z:ℕ) (A M:Finset ℕ):
    Finset (Σ _Q:ℕ,ℕ):=
  M.biUnion fun s => bg n Z A s
theorem ku
    (n Z:ℕ) (A M:Finset ℕ):
    me n Z A M ⊆ cP n Z:= by
  intro Qr hQr
  rcases Finset.mem_biUnion.mp hQr with ⟨s,hs,hEdge⟩
  exact (Finset.mem_filter.mp hEdge).1
theorem kc
    (n Z:ℕ) (A M:Finset ℕ):
    (me n Z A M).card ≤
      SmoothAugmentation.primeTailScore n Z:= by
  calc
    (me n Z A M).card ≤ (cP n Z).card:=
      Finset.card_le_card (ku n Z A M)
    _ = SmoothAugmentation.primeTailScore n Z:= vc n Z
theorem gg
    {n Z K:ℕ} {A M:Finset ℕ}
    (hoverlap:∀ s ∈ M,∀ t ∈ M,s ≠ t →
      (bS n Z A s t).card ≤ K):
    ∑ s ∈ M,(bg n Z A s).card ≤
      SmoothAugmentation.primeTailScore n Z + M.card ^ 2 * K:= by
  have hbonf:
      ∑ s ∈ M,(bg n Z A s).card ≤
        (me n Z A M).card + M.card ^ 2 * K:= by
    apply fz
    intro s hs t ht hst
    rw [qw]
    exact hoverlap s hs t ht hst
  exact hbonf.trans (Nat.add_le_add_right
    (kc n Z A M) _)
end SemiprimeTailBudget
end Erdos796
namespace Erdos796
open scoped BigOperators Nat.Prime
namespace SplitNormalCounting
open PruningNormalForms PruningClassification PruningPartition
  PairwiseOverlap SemiprimeTailBudget
def ct (a:ℕ):ℕ:= am a
def yS (a:ℕ):ℕ:= a / ct a
def el (a:ℕ):ℕ:= am (yS a)
def gz (a:ℕ):ℕ:= yS a / el a
noncomputable def bv
    (n Y Z W:ℕ) (A:Finset ℕ):Finset ℕ:= by
  classical
  exact (splitNormalPiece Y Z A).filter fun a =>
    n.sqrt < ct a ∧ ct a ≠ el a ∧ gz a < W
noncomputable def aE
    (Y Z:ℕ) (A:Finset ℕ):Finset ℕ:= by
  classical
  exact (splitNormalPiece Y Z A).filter fun a => ct a = el a
noncomputable def bq
    (n Y Z:ℕ) (A:Finset ℕ):Finset ℕ:= by
  classical
  exact (splitNormalPiece Y Z A).filter fun a =>
    ct a ≠ el a ∧ ct a ≤ n.sqrt
theorem mm
    {n Y Z W a:ℕ} {A:Finset ℕ}:
    a ∈ bv n Y Z W A ↔
      a ∈ A ∧ aD Y Z a ∧
        n.sqrt < ct a ∧ ct a ≠ el a ∧ gz a < W:= by
  classical
  simp [bv,and_assoc]
@[simp]
theorem fu
    {Y Z a:ℕ} {A:Finset ℕ}:
    a ∈ aE Y Z A ↔
      a ∈ A ∧ aD Y Z a ∧
        ct a = el a:= by
  classical
  simp [aE,and_assoc]
@[simp]
theorem r8
    {n Y Z a:ℕ} {A:Finset ℕ}:
    a ∈ bq n Y Z A ↔
      a ∈ A ∧ aD Y Z a ∧
        ct a ≠ el a ∧ ct a ≤ n.sqrt:= by
  classical
  simp [bq,and_assoc]
theorem vW
    {n Y Z a:ℕ} {A:Finset ℕ}
    (hA:Admissible n A) (ha:a ∈ A)
    (hform:aD Y Z a):0 < gz a:= by
  have hapos:= (mem_positiveIcc.mp (hA.1 ha)).1
  dsimp [aD] at hform
  change 0 < a / am a /
    am (a / am a)
  by_contra hs
  have hs0:a / am a /
      am (a / am a) = 0:=
    Nat.eq_zero_of_not_pos hs
  have ht0:a / am a = 0:= by
    calc
      a / am a =
          am (a / am a) *
            (a / am a /
              am (a / am a)):=
        hform.2.2.2.2.2.2.2.2.1
      _ = 0:= by rw [hs0,Nat.mul_zero]
  rw [ht0,Nat.mul_zero] at hform
  omega
theorem fi
    {Y Z a:ℕ} (hform:aD Y Z a):
    a = gz a * ct a * el a:= by
  let q:= am a
  let t:= a / q
  let r:= am t
  let s:= t / r
  have haqt:a = q * t:= by
    simpa [q,t,aD] using hform.2.2.2.1
  have htrs:t = r * s:= by
    simpa [q,t,r,s,aD] using
      hform.2.2.2.2.2.2.2.2.1
  change a = s * q * r
  calc
    a = q * t:= haqt
    _ = q * (r * s):= congrArg (fun x => q * x) htrs
    _ = s * q * r:= by ring
theorem ox
    {Y Z a:ℕ} (hform:aD Y Z a):
    (ct a).Prime ∧ ct a ∣ a:= by
  simpa [ct,aD] using ⟨hform.1,hform.2.1⟩
theorem mc
    {Y Z a:ℕ} (hform:aD Y Z a):
    (el a).Prime ∧ Z < el a:= by
  dsimp [aD,el,yS,ct] at hform ⊢
  exact ⟨hform.2.2.2.2.2.1,hform.2.2.2.2.2.2.2.1⟩
theorem vt
    {Y Z a:ℕ} (hform:aD Y Z a):
    gz a < Y ^ 4:= by
  simpa [gz,el,yS,ct,aD] using
    hform.2.2.2.2.2.2.2.2.2
noncomputable def jU
    (n Z:ℕ) (A M:Finset ℕ):Finset ℕ:= by
  classical
  exact (M.sigma fun s => bg n Z A s).image fun p =>
    ap p.1 p.2.1 p.2.2
theorem tU
    {n Z a:ℕ} {A M:Finset ℕ}:
    a ∈ jU n Z A M ↔
      ∃ s ∈ M,∃ Q r:ℕ,
        (⟨Q,r⟩:Σ _Q:ℕ,ℕ) ∈ bg n Z A s ∧
          ap s Q r = a:= by
  classical
  constructor
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨⟨s,⟨Q,r⟩⟩,hp,rfl⟩
    have hp':= Finset.mem_sigma.mp hp
    exact ⟨s,hp'.1,Q,r,hp'.2,rfl⟩
  · rintro ⟨s,hs,Q,r,hQr,rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨⟨s,⟨Q,r⟩⟩,Finset.mem_sigma.mpr ⟨hs,hQr⟩,rfl⟩
theorem nZ
    {n Y Z W:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    bv n Y Z W A ⊆
      jU n Z A (ah (W - 1)):= by
  intro a ha
  have ha':= mm.mp ha
  have hform:= ha'.2.1
  let q:= ct a
  let r:= el a
  let s:= gz a
  have hspos:0 < s:= by
    dsimp [s]
    exact vW hA ha'.1 hform
  have hsW:s ∈ ah (W - 1):= by
    apply mem_positiveIcc.mpr
    omega
  have hqpd:= ox hform
  have hrp:= mc hform
  have hapos:= (mem_positiveIcc.mp (hA.1 ha'.1)).1
  have hqleA:q ≤ a:= Nat.le_of_dvd hapos hqpd.2
  have hqleN:q ≤ n:= hqleA.trans (mem_positiveIcc.mp (hA.1 ha'.1)).2
  have hqLarge:q ∈ ak n:=
    mem_largePrimes.mpr ⟨ha'.2.2.1,hqleN,hqpd.1⟩
  have hqrle:q * r ≤ n:= by
    have hsone:1 ≤ s:= hspos
    have hqrs:q * r ≤ s * q * r:= by
      have hmul:= Nat.mul_le_mul_left (q * r) hsone
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hmul
    have hvalue:s * q * r = a:= by
      simpa [s,q,r] using (fi hform).symm
    rw [hvalue] at hqrs
    exact hqrs.trans (mem_positiveIcc.mp (hA.1 ha'.1)).2
  have hrquot:r ≤ n / q:= by
    apply (Nat.le_div_iff_mul_le hqpd.1.pos).mpr
    simpa [q,Nat.mul_comm] using hqrle
  have hrNew:r ∈ cY Z (n / q):=
    ce.mpr ⟨hrp.2,hrquot,hrp.1⟩
  have hedge:(⟨q,r⟩:Σ _q:ℕ,ℕ) ∈
      bg n Z A s:= by
    apply lC.mpr
    have hvalue:ap s q r = a:= by
      simpa [ap,s,q,r] using
        (fi hform).symm
    exact ⟨hspos,hqLarge,hrNew,hvalue ▸ ha'.1⟩
  have hvalue:ap s q r = a:= by
    simpa [ap,s,q,r] using
      (fi hform).symm
  exact tU.mpr
    ⟨s,hsW,q,r,hedge,hvalue⟩
theorem oO
    (n Z:ℕ) (A M:Finset ℕ):
    (jU n Z A M).card ≤
      ∑ s ∈ M,(bg n Z A s).card:= by
  classical
  calc
    (jU n Z A M).card ≤
        (M.sigma fun s => bg n Z A s).card:=
      Finset.card_image_le
    _ = ∑ s ∈ M,(bg n Z A s).card:= by simp
theorem qD
    {n Y Z W:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    (bv n Y Z W A).card ≤
      ∑ s ∈ ah (W - 1),
        (bg n Z A s).card:=
  (Finset.card_le_card (nZ hA)).trans
    (oO n Z A (ah (W - 1)))
theorem jz
    {n Y Z:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    aE Y Z A ⊆
      PruningCounts.boundedPrimeSquareProducts n.sqrt (Y ^ 4):= by
  intro a ha
  have ha':= fu.mp ha
  have hform:= ha'.2.1
  let q:= ct a
  let s:= gz a
  have hspos:0 < s:= by
    dsimp [s]
    exact vW hA ha'.1 hform
  have hsle:s ≤ Y ^ 4:= (vt hform).le
  have hvalue:= fi hform
  have hqr:el a = q:= ha'.2.2.symm
  have hqpd:= ox hform
  have hqqleA:q * q ≤ a:= by
    rw [hvalue,hqr]
    nlinarith
  have hqqleN:q * q ≤ n:=
    hqqleA.trans (mem_positiveIcc.mp (hA.1 ha'.1)).2
  have hqsqrt:q ≤ n.sqrt:= Nat.le_sqrt.mpr hqqleN
  rw [PruningCounts.boundedPrimeSquareProducts]
  apply Finset.mem_image.mpr
  refine ⟨(q,s),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact Nat.mem_primesLE.mpr ⟨hqsqrt,hqpd.1⟩
  · exact mem_positiveIcc.mpr ⟨hspos,hsle⟩
  · rw [hvalue,hqr]
theorem nE
    {n Y Z:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    (aE Y Z A).card ≤
      Nat.primeCounting n.sqrt * Y ^ 4:=
  (Finset.card_le_card (jz hA)).trans
    (PruningCounts.card_boundedPrimeSquareProducts_le n.sqrt (Y ^ 4))
end SplitNormalCounting
end Erdos796
namespace Erdos796
namespace Tripartite
open scoped BigOperators
variable {X Y Z:Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
def K222Free (H:Finset (X × Y × Z)):Prop:=
  ∀ ⦃x₁ x₂:X⦄ ⦃y₁ y₂:Y⦄ ⦃z₁ z₂:Z⦄,
    (x₁,y₁,z₁) ∈ H →
    (x₁,y₁,z₂) ∈ H →
    (x₁,y₂,z₁) ∈ H →
    (x₁,y₂,z₂) ∈ H →
    (x₂,y₁,z₁) ∈ H →
    (x₂,y₁,z₂) ∈ H →
    (x₂,y₂,z₁) ∈ H →
    (x₂,y₂,z₂) ∈ H →
    x₁ = x₂ ∨ y₁ = y₂ ∨ z₁ = z₂
def fC (H:Finset (X × Y × Z)) (L:Finset X) (y:Y) (z:Z):ℕ:=
  (L.filter fun x => (x,y,z) ∈ H).card
def dW (H:Finset (X × Y × Z)) (M:Finset Y) (R:Finset Z)
    (s:Finset X):Finset (Y × Z):=
  (M ×ˢ R).filter fun yz => ∀ x ∈ s,(x,yz.1,yz.2) ∈ H
def edgeCount (H:Finset (X × Y × Z)) (L:Finset X)
    (M:Finset Y) (R:Finset Z):ℕ:=
  ∑ y ∈ M,∑ z ∈ R,fC H L y z
def a7 (H:Finset (X × Y × Z)) (L:Finset X)
    (M:Finset Y) (R:Finset Z):ℕ:=
  ∑ y ∈ M,∑ z ∈ R,Nat.choose (fC H L y z) 2
@[simp]
theorem q0 {H:Finset (X × Y × Z)} {M:Finset Y}
    {R:Finset Z} {s:Finset X} {y:Y} {z:Z}:
    (y,z) ∈ dW H M R s ↔
      y ∈ M ∧ z ∈ R ∧ ∀ x ∈ s,(x,y,z) ∈ H:= by
  simp [dW,and_assoc]
theorem v4 {H:Finset (X × Y × Z)} (hH:K222Free H)
    (M:Finset Y) (R:Finset Z) {s:Finset X} (hs:s.card = 2):
    Bipartite.C4Free (dW H M R s):= by
  rcases Finset.card_eq_two.mp hs with ⟨x₁,x₂,hxx,rfl⟩
  intro y₁ y₂ z₁ z₂ hyz₁₁ hyz₁₂ hyz₂₁ hyz₂₂
  simp only [q0] at hyz₁₁ hyz₁₂ hyz₂₁ hyz₂₂
  have hbox:= hH
    (hyz₁₁.2.2 x₁ (by simp)) (hyz₁₂.2.2 x₁ (by simp))
    (hyz₂₁.2.2 x₁ (by simp)) (hyz₂₂.2.2 x₁ (by simp))
    (hyz₁₁.2.2 x₂ (by simp)) (hyz₁₂.2.2 x₂ (by simp))
    (hyz₂₁.2.2 x₂ (by simp)) (hyz₂₂.2.2 x₂ (by simp))
  exact (hbox.resolve_left hxx).imp id id
theorem px (H:Finset (X × Y × Z))
    (M:Finset Y) (R:Finset Z) (s:Finset X):
    Bipartite.edgeCount (dW H M R s) M R =
      (dW H M R s).card:= by
  classical
  have hmap:Set.MapsTo Prod.snd
      (dW H M R s:Set (Y × Z)) (R:Set Z):= by
    intro yz hyz
    exact (q0.mp hyz).2.1
  have hfiber (z:Z) (hz:z ∈ R):
      ((dW H M R s).filter fun yz => yz.2 = z).card =
        Bipartite.leftDegree (dW H M R s) M z:= by
    rw [Bipartite.leftDegree]
    refine Finset.card_bij (fun yz _ => yz.1) ?_ ?_ ?_
    · intro yz hyz
      have hyzLink:= (Finset.mem_filter.mp hyz).1
      have hyzEq:= (Finset.mem_filter.mp hyz).2
      have hyzMem:= q0.mp hyzLink
      exact Finset.mem_filter.mpr
        ⟨hyzMem.1,by simpa [← hyzEq] using hyzLink⟩
    · intro yz₁ h₁ yz₂ h₂ hfst
      apply Prod.ext hfst
      exact (Finset.mem_filter.mp h₁).2.trans
        (Finset.mem_filter.mp h₂).2.symm
    · intro y hy
      have hyM:= (Finset.mem_filter.mp hy).1
      have hyzLink:= (Finset.mem_filter.mp hy).2
      exact ⟨(y,z),Finset.mem_filter.mpr ⟨hyzLink,rfl⟩,rfl⟩
  calc
    Bipartite.edgeCount (dW H M R s) M R =
        ∑ z ∈ R,
          ((dW H M R s).filter fun yz => yz.2 = z).card:= by
      apply Finset.sum_congr rfl
      intro z hz
      exact (hfiber z hz).symm
    _ = (dW H M R s).card:= by
      symm
      exact Finset.card_eq_sum_card_fiberwise hmap
theorem jF
    (H:Finset (X × Y × Z)) (L:Finset X)
    (M:Finset Y) (R:Finset Z):
    a7 H L M R =
      ∑ s ∈ L.powersetCard 2,(dW H M R s).card:= by
  classical
  let rel:Finset X → (Y × Z) → Prop:=
    fun s yz => ∀ x ∈ s,(x,yz.1,yz.2) ∈ H
  have habove (s:Finset X):
      (M ×ˢ R).bipartiteAbove rel s = dW H M R s:= by
    ext yz
    simp [rel,dW]
  have hbelow (yz:Y × Z):
      (L.powersetCard 2).bipartiteBelow rel yz =
        (L.filter fun x => (x,yz.1,yz.2) ∈ H).powersetCard 2:= by
    ext s
    simp only [Finset.mem_bipartiteBelow,Finset.mem_powersetCard,rel]
    constructor
    · rintro ⟨⟨hsL,hscard⟩,hsH⟩
      exact ⟨fun x hx => Finset.mem_filter.mpr ⟨hsL hx,hsH x hx⟩,hscard⟩
    · rintro ⟨hs,hscard⟩
      exact ⟨⟨fun x hx => (Finset.mem_filter.mp (hs hx)).1,hscard⟩,
        fun x hx => (Finset.mem_filter.mp (hs hx)).2⟩
  calc
    a7 H L M R =
        ∑ yz ∈ M ×ˢ R,Nat.choose (fC H L yz.1 yz.2) 2:= by
          simp [a7,Finset.sum_product]
    _ = ∑ yz ∈ M ×ˢ R,
        ((L.powersetCard 2).bipartiteBelow rel yz).card:= by
          apply Finset.sum_congr rfl
          intro yz hyz
          rw [hbelow,Finset.card_powersetCard]
          rfl
    _ = ∑ s ∈ L.powersetCard 2,
        ((M ×ˢ R).bipartiteAbove rel s).card:= by
          exact
            (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
              (r:= rel) (s:= L.powersetCard 2) (t:= M ×ˢ R)).symm
    _ = ∑ s ∈ L.powersetCard 2,(dW H M R s).card:= by
          apply Finset.sum_congr rfl
          intro s hs
          rw [habove]
theorem sG {H:Finset (X × Y × Z)}
    (hH:K222Free H) (L:Finset X) (M:Finset Y) (R:Finset Z):
    (a7 H L M R:ℝ) ≤
      (Nat.choose L.card 2:ℝ) *
        ((R.card:ℝ) +
          Real.sqrt (2 * (R.card:ℝ) * (Nat.choose M.card 2:ℝ))):= by
  rw [jF]
  simp only [Nat.cast_sum]
  calc
    (∑ s ∈ L.powersetCard 2,((dW H M R s).card:ℝ)) ≤
        ∑ _s ∈ L.powersetCard 2,
          ((R.card:ℝ) +
            Real.sqrt (2 * (R.card:ℝ) *
              (Nat.choose M.card 2:ℝ))):= by
          apply Finset.sum_le_sum
          intro s hs
          have hcard:= (Finset.mem_powersetCard.mp hs).2
          have hk:= Bipartite.edgeCount_le_card_add_sqrt
            (v4 hH M R hcard) M R
          rw [px] at hk
          exact hk
    _ = (Nat.choose L.card 2:ℝ) *
        ((R.card:ℝ) +
          Real.sqrt (2 * (R.card:ℝ) *
            (Nat.choose M.card 2:ℝ))):= by
          rw [Finset.sum_const,Finset.card_powersetCard]
          ring
theorem eL (H:Finset (X × Y × Z))
    (L:Finset X) (M:Finset Y) (R:Finset Z):
    edgeCount H L M R =
      ∑ yz ∈ M ×ˢ R,fC H L yz.1 yz.2:= by
  simp [edgeCount,Finset.sum_product]
theorem qP
    (H:Finset (X × Y × Z)) (L:Finset X)
    (M:Finset Y) (R:Finset Z):
    (∑ yz ∈ M ×ˢ R,(fC H L yz.1 yz.2:ℝ) ^ 2) =
      (edgeCount H L M R:ℝ) +
        2 * (a7 H L M R:ℝ):= by
  have hterm (d:ℕ):
      (d:ℝ) ^ 2 = (d:ℝ) + 2 * (Nat.choose d 2:ℝ):= by
    rw [Nat.cast_choose_two]
    ring
  have hpairs:
      (∑ yz ∈ M ×ˢ R,
        (Nat.choose (fC H L yz.1 yz.2) 2:ℝ)) =
        (a7 H L M R:ℝ):= by
    rw [a7]
    push_cast
    rw [Finset.sum_product]
  calc
    (∑ yz ∈ M ×ˢ R,(fC H L yz.1 yz.2:ℝ) ^ 2) =
        ∑ yz ∈ M ×ˢ R,
          ((fC H L yz.1 yz.2:ℝ) +
            2 * (Nat.choose (fC H L yz.1 yz.2) 2:ℝ)):= by
          apply Finset.sum_congr rfl
          intro yz hyz
          exact hterm (fC H L yz.1 yz.2)
    _ = (edgeCount H L M R:ℝ) +
        2 * (a7 H L M R:ℝ):= by
          simp only [Finset.sum_add_distrib]
          rw [eL]
          simp only [Nat.cast_sum]
          rw [← Finset.mul_sum]
          rw [hpairs]
end Tripartite
end Erdos796
namespace Erdos796
namespace Tripartite
open scoped BigOperators
variable {X Y Z:Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
def sT (H:Finset (X × Y × Z)):Finset (X × Z × Y):=
  H.image fun p => (p.1,p.2.2,p.2.1)
@[simp]
theorem jT {H:Finset (X × Y × Z)} {x:X} {y:Y} {z:Z}:
    (x,z,y) ∈ sT H ↔ (x,y,z) ∈ H:= by
  simp [sT,Prod.ext_iff]
theorem mh {H:Finset (X × Y × Z)} (hH:K222Free H):
    K222Free (sT H):= by
  intro x₁ x₂ z₁ z₂ y₁ y₂ h₁₁₁ h₁₁₂ h₁₂₁ h₁₂₂
    h₂₁₁ h₂₁₂ h₂₂₁ h₂₂₂
  have h:= hH
    (jT.mp h₁₁₁) (jT.mp h₁₂₁)
    (jT.mp h₁₁₂) (jT.mp h₁₂₂)
    (jT.mp h₂₁₁) (jT.mp h₂₂₁)
    (jT.mp h₂₁₂) (jT.mp h₂₂₂)
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
@[simp]
theorem tF (H:Finset (X × Y × Z)) (L:Finset X)
    (y:Y) (z:Z):
    fC (sT H) L z y = fC H L y z:= by
  simp [fC]
theorem sF (H:Finset (X × Y × Z))
    (L:Finset X) (M:Finset Y) (R:Finset Z):
    a7 (sT H) L R M = a7 H L M R:= by
  simp only [a7,tF]
  rw [Finset.sum_comm]
@[simp]
theorem zL (H:Finset (X × Y × Z)):
    (sT H).card = H.card:= by
  rw [sT,Finset.card_image_of_injective]
  intro p q hpq
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨x',y',z'⟩
  simp only [Prod.mk.injEq] at hpq
  simp only [Prod.mk.injEq]
  aesop
theorem jp {H:Finset (X × Y × Z)}
    {L:Finset X} {M:Finset Y} {R:Finset Z}
    (hsub:H ⊆ L ×ˢ (M ×ˢ R)):
    sT H ⊆ L ×ˢ (R ×ˢ M):= by
  intro p hp
  rcases p with ⟨x,z,y⟩
  have hold:(x,y,z) ∈ H:= jT.mp hp
  have hs:= Finset.mem_product.mp (hsub hold)
  have hsMR:= Finset.mem_product.mp hs.2
  exact Finset.mem_product.mpr
    ⟨hs.1,Finset.mem_product.mpr ⟨hsMR.2,hsMR.1⟩⟩
def dv (H:Finset (X × Y × Z)):Finset (Y × Z × X):=
  H.image fun p => (p.2.1,p.2.2,p.1)
@[simp]
theorem e6 {H:Finset (X × Y × Z)}
    {x:X} {y:Y} {z:Z}:
    (y,z,x) ∈ dv H ↔ (x,y,z) ∈ H:= by
  simp [dv,Prod.ext_iff]
@[simp]
theorem zu (H:Finset (X × Y × Z)):
    (dv H).card = H.card:= by
  rw [dv,Finset.card_image_of_injective]
  intro p q hpq
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨x',y',z'⟩
  simp only [Prod.mk.injEq] at hpq
  simp only [Prod.mk.injEq]
  aesop
theorem eG {H:Finset (X × Y × Z)} (hH:K222Free H):
    K222Free (dv H):= by
  intro y₁ y₂ z₁ z₂ x₁ x₂ h₁₁₁ h₁₁₂ h₁₂₁ h₁₂₂
    h₂₁₁ h₂₁₂ h₂₂₁ h₂₂₂
  have h:= hH
    (e6.mp h₁₁₁) (e6.mp h₁₂₁)
    (e6.mp h₂₁₁) (e6.mp h₂₂₁)
    (e6.mp h₁₁₂) (e6.mp h₁₂₂)
    (e6.mp h₂₁₂) (e6.mp h₂₂₂)
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
theorem cJ {H:Finset (X × Y × Z)}
    {L:Finset X} {M:Finset Y} {R:Finset Z}
    (hsub:H ⊆ L ×ˢ (M ×ˢ R)):
    dv H ⊆ M ×ˢ (R ×ˢ L):= by
  intro p hp
  rcases p with ⟨y,z,x⟩
  have hold:(x,y,z) ∈ H:= e6.mp hp
  have hs:= Finset.mem_product.mp (hsub hold)
  have hsMR:= Finset.mem_product.mp hs.2
  exact Finset.mem_product.mpr
    ⟨hsMR.1,Finset.mem_product.mpr ⟨hsMR.2,hs.1⟩⟩
theorem i2 {H:Finset (X × Y × Z)}
    (hH:K222Free H) (L:Finset X) (M:Finset Y) (R:Finset Z):
    (a7 H L M R:ℝ) ≤
      (Nat.choose L.card 2:ℝ) *
        ((M.card:ℝ) +
          Real.sqrt (2 * (M.card:ℝ) * (Nat.choose R.card 2:ℝ))):= by
  have h:= sG (mh hH) L R M
  simpa [sF] using h
theorem ia
    (H:Finset (X × Y × Z)) (L:Finset X) (M:Finset Y)
    (R:Finset Z):
    (edgeCount H L M R:ℝ) ≤
      (M.card:ℝ) * (R.card:ℝ) +
        Real.sqrt
          (2 * ((M.card:ℝ) * (R.card:ℝ)) *
            (a7 H L M R:ℝ)):= by
  set e:ℝ:= (edgeCount H L M R:ℝ)
  set b:ℝ:= (M.card:ℝ) * (R.card:ℝ)
  set s:ℝ:= (a7 H L M R:ℝ)
  have he:0 ≤ e:= by positivity
  have hb:0 ≤ b:= by positivity
  have hs:0 ≤ s:= by positivity
  have hcs:e ^ 2 ≤ b * (e + 2 * s):= by
    have h:
        (edgeCount H L M R:ℝ) ^ 2 ≤
          ((M ×ˢ R).card:ℝ) *
            ∑ yz ∈ M ×ˢ R,(fC H L yz.1 yz.2:ℝ) ^ 2:= by
      rw [eL]
      push_cast
      exact sq_sum_le_card_mul_sum_sq
    rw [Finset.card_product,Nat.cast_mul,qP] at h
    simpa [e,b,s] using h
  have hrad:0 ≤ 2 * b * s:= by positivity
  have hsqrt:0 ≤ Real.sqrt (2 * b * s):= Real.sqrt_nonneg _
  have hsqrt_sq:Real.sqrt (2 * b * s) ^ 2 = 2 * b * s:=
    Real.sq_sqrt hrad
  by_cases heb:e ≤ b
  · dsimp [e,b,s]
    dsimp [e,b,s] at heb hsqrt
    linarith
  · have hbe:b ≤ e:= (lt_of_not_ge heb).le
    have hshift:0 ≤ e - b:= sub_nonneg.mpr hbe
    have hshift_sq:(e - b) ^ 2 ≤ 2 * b * s:= by
      nlinarith [mul_nonneg hb (sub_nonneg.mpr hbe)]
    have hshift_le:e - b ≤ Real.sqrt (2 * b * s):= by
      nlinarith
    dsimp [e,b,s] at hshift_le ⊢
    linarith
noncomputable def realFourthRoot (x:ℝ):ℝ:= Real.sqrt (Real.sqrt x)
theorem realFourthRoot_nonneg (x:ℝ):0 ≤ realFourthRoot x:= by
  exact Real.sqrt_nonneg _
theorem realFourthRoot_mono {x y:ℝ} (hxy:x ≤ y):
    realFourthRoot x ≤ realFourthRoot y:= by
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hxy)
theorem nc {x:ℝ} (hx:1 ≤ x):
    Real.sqrt x ≤ x:= by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith
theorem mX {x:ℝ} (hx:1 ≤ x):
    realFourthRoot x ≤ x:= by
  have hsx:1 ≤ Real.sqrt x:= Real.one_le_sqrt.mpr hx
  exact (nc hsx).trans (nc hx)
theorem realFourthRoot_pos_of_one_le {x:ℝ} (hx:1 ≤ x):
    0 < realFourthRoot x:= by
  have:1 ≤ realFourthRoot x:= by
    exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx)
  linarith
theorem lq {y:ℝ} (hy:0 ≤ y):
    realFourthRoot y * Real.sqrt (y * Real.sqrt y) = y:= by
  calc
    realFourthRoot y * Real.sqrt (y * Real.sqrt y) =
        realFourthRoot y * (Real.sqrt y * realFourthRoot y):= by
          rw [Real.sqrt_mul hy]
          rfl
    _ = Real.sqrt y * realFourthRoot y ^ 2:= by ring
    _ = Real.sqrt y * Real.sqrt y:= by
          rw [realFourthRoot,Real.sq_sqrt (Real.sqrt_nonneg y)]
    _ = y:= Real.mul_self_sqrt hy
theorem kt {H:Finset (X × Y × Z)}
    (hH:K222Free H) (L:Finset X) (M:Finset Y) (R:Finset Z)
    (hL:0 < L.card) (hLM:L.card ≤ M.card) (hMR:M.card ≤ R.card):
    (a7 H L M R:ℝ) ≤
      3 * (L.card:ℝ) ^ 2 * (R.card:ℝ) *
        Real.sqrt (M.card:ℝ):= by
  have hbase:= i2 hH L M R
  have hchooseLNat:= Nat.choose_le_pow L.card 2
  have hchooseRNat:= Nat.choose_le_pow R.card 2
  have hchooseL:(Nat.choose L.card 2:ℝ) ≤ (L.card:ℝ) ^ 2:= by
    exact_mod_cast hchooseLNat
  have hchooseR:(Nat.choose R.card 2:ℝ) ≤ (R.card:ℝ) ^ 2:= by
    exact_mod_cast hchooseRNat
  have hy0:0 ≤ (M.card:ℝ):= by positivity
  have hz0:0 ≤ (R.card:ℝ):= by positivity
  have hsqrty:0 ≤ Real.sqrt (M.card:ℝ):= Real.sqrt_nonneg _
  have hsqrty_sq:Real.sqrt (M.card:ℝ) ^ 2 = (M.card:ℝ):=
    Real.sq_sqrt hy0
  have hsqrt_choose:
      Real.sqrt
          (2 * (M.card:ℝ) * (Nat.choose R.card 2:ℝ)) ≤
        2 * (R.card:ℝ) * Real.sqrt (M.card:ℝ):= by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hmulg:= mul_le_mul_of_nonneg_left hchooseR hy0
      nlinarith
  have hy1Nat:1 ≤ M.card:= by omega
  have hy1:(1:ℝ) ≤ (M.card:ℝ):= by exact_mod_cast hy1Nat
  have hone_sqrty:(1:ℝ) ≤ Real.sqrt (M.card:ℝ):=
    Real.one_le_sqrt.mpr hy1
  have hymr:(M.card:ℝ) ≤ (R.card:ℝ):= by exact_mod_cast hMR
  have hy_le:
      (M.card:ℝ) ≤
        (R.card:ℝ) * Real.sqrt (M.card:ℝ):= by
    calc
      (M.card:ℝ) ≤ (R.card:ℝ):= hymr
      _ ≤ (R.card:ℝ) * Real.sqrt (M.card:ℝ):= by
        nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hone_sqrty)]
  calc
    (a7 H L M R:ℝ) ≤
        (Nat.choose L.card 2:ℝ) *
          ((M.card:ℝ) +
            Real.sqrt
              (2 * (M.card:ℝ) * (Nat.choose R.card 2:ℝ))):= hbase
    _ ≤ (L.card:ℝ) ^ 2 *
          ((M.card:ℝ) +
            2 * (R.card:ℝ) * Real.sqrt (M.card:ℝ)):= by
      gcongr
    _ ≤ 3 * (L.card:ℝ) ^ 2 * (R.card:ℝ) *
        Real.sqrt (M.card:ℝ):= by
      nlinarith [sq_nonneg (L.card:ℝ)]
theorem oI {H:Finset (X × Y × Z)}
    (hH:K222Free H) (L:Finset X) (M:Finset Y) (R:Finset Z)
    (hL:0 < L.card) (hLM:L.card ≤ M.card) (hMR:M.card ≤ R.card):
    (edgeCount H L M R:ℝ) ≤
      (M.card:ℝ) * (R.card:ℝ) +
        3 * (L.card:ℝ) * (R.card:ℝ) *
          Real.sqrt ((M.card:ℝ) * Real.sqrt (M.card:ℝ)):= by
  have hedge:= ia H L M R
  have hpair:= kt hH L M R hL hLM hMR
  have hx0:0 ≤ (L.card:ℝ):= by positivity
  have hy0:0 ≤ (M.card:ℝ):= by positivity
  have hz0:0 ≤ (R.card:ℝ):= by positivity
  have hsqrty:0 ≤ Real.sqrt (M.card:ℝ):= Real.sqrt_nonneg _
  have hthree:
      0 ≤ 3 * (L.card:ℝ) * (R.card:ℝ) *
        Real.sqrt ((M.card:ℝ) * Real.sqrt (M.card:ℝ)):= by
    positivity
  have hthree_sq:
      Real.sqrt ((M.card:ℝ) * Real.sqrt (M.card:ℝ)) ^ 2 =
        (M.card:ℝ) * Real.sqrt (M.card:ℝ):= by
    exact Real.sq_sqrt (mul_nonneg hy0 hsqrty)
  have hscaled:= mul_le_mul_of_nonneg_left hpair
    (mul_nonneg (mul_nonneg (by norm_num:(0:ℝ) ≤ 2) hy0) hz0)
  have hrad_le:
      2 * ((M.card:ℝ) * (R.card:ℝ)) *
          (a7 H L M R:ℝ) ≤
        6 * (L.card:ℝ) ^ 2 * (M.card:ℝ) *
          (R.card:ℝ) ^ 2 * Real.sqrt (M.card:ℝ):= by
    calc
      2 * ((M.card:ℝ) * (R.card:ℝ)) *
          (a7 H L M R:ℝ) =
          2 * (M.card:ℝ) * (R.card:ℝ) *
            (a7 H L M R:ℝ):= by ring
      _ ≤ 2 * (M.card:ℝ) * (R.card:ℝ) *
          (3 * (L.card:ℝ) ^ 2 * (R.card:ℝ) *
            Real.sqrt (M.card:ℝ)):= hscaled
      _ = 6 * (L.card:ℝ) ^ 2 * (M.card:ℝ) *
          (R.card:ℝ) ^ 2 * Real.sqrt (M.card:ℝ):= by ring
  have hcoarse_to_square:
      6 * (L.card:ℝ) ^ 2 * (M.card:ℝ) *
          (R.card:ℝ) ^ 2 * Real.sqrt (M.card:ℝ) ≤
        (3 * (L.card:ℝ) * (R.card:ℝ) *
          Real.sqrt ((M.card:ℝ) * Real.sqrt (M.card:ℝ))) ^ 2:= by
    rw [mul_pow,hthree_sq]
    have hnonneg:
        0 ≤ (L.card:ℝ) ^ 2 * (M.card:ℝ) *
          (R.card:ℝ) ^ 2 * Real.sqrt (M.card:ℝ):= by
      positivity
    nlinarith
  have hsqrt:
      Real.sqrt
          (2 * ((M.card:ℝ) * (R.card:ℝ)) *
            (a7 H L M R:ℝ)) ≤
        3 * (L.card:ℝ) * (R.card:ℝ) *
          Real.sqrt ((M.card:ℝ) * Real.sqrt (M.card:ℝ)):= by
    rw [Real.sqrt_le_iff]
    constructor
    · exact hthree
    · exact hrad_le.trans hcoarse_to_square
  linarith
theorem f7
    {H:Finset (X × Y × Z)} (hH:K222Free H)
    (L:Finset X) (M:Finset Y) (R:Finset Z)
    (hL:0 < L.card) (hLM:L.card ≤ M.card) (hMR:M.card ≤ R.card):
    realFourthRoot (L.card:ℝ) * (edgeCount H L M R:ℝ) ≤
      4 * (L.card:ℝ) * (M.card:ℝ) * (R.card:ℝ):= by
  have hedge:= oI hH L M R hL hLM hMR
  have hx0:0 ≤ (L.card:ℝ):= by positivity
  have hy0:0 ≤ (M.card:ℝ):= by positivity
  have hz0:0 ≤ (R.card:ℝ):= by positivity
  have hxy:(L.card:ℝ) ≤ (M.card:ℝ):= by exact_mod_cast hLM
  have hx1Nat:1 ≤ L.card:= by omega
  have hx1:(1:ℝ) ≤ (L.card:ℝ):= by exact_mod_cast hx1Nat
  have hq0:0 ≤ realFourthRoot (L.card:ℝ):=
    realFourthRoot_nonneg _
  have hq_le_x:realFourthRoot (L.card:ℝ) ≤ (L.card:ℝ):=
    mX hx1
  have hq_le_qy:
      realFourthRoot (L.card:ℝ) ≤ realFourthRoot (M.card:ℝ):=
    realFourthRoot_mono hxy
  have ht0:
      0 ≤ Real.sqrt ((M.card:ℝ) * Real.sqrt (M.card:ℝ)):=
    Real.sqrt_nonneg _
  have hqt:
      realFourthRoot (L.card:ℝ) *
          Real.sqrt ((M.card:ℝ) * Real.sqrt (M.card:ℝ)) ≤
        (M.card:ℝ):= by
    calc
      realFourthRoot (L.card:ℝ) *
          Real.sqrt ((M.card:ℝ) * Real.sqrt (M.card:ℝ)) ≤
          realFourthRoot (M.card:ℝ) *
            Real.sqrt ((M.card:ℝ) * Real.sqrt (M.card:ℝ)):=
        mul_le_mul_of_nonneg_right hq_le_qy ht0
      _ = (M.card:ℝ):=
        lq hy0
  have hfirst:
      realFourthRoot (L.card:ℝ) *
          ((M.card:ℝ) * (R.card:ℝ)) ≤
        (L.card:ℝ) * ((M.card:ℝ) * (R.card:ℝ)):=
    mul_le_mul_of_nonneg_right hq_le_x (mul_nonneg hy0 hz0)
  have hsecond:
      (3 * (L.card:ℝ) * (R.card:ℝ)) *
          (realFourthRoot (L.card:ℝ) *
            Real.sqrt ((M.card:ℝ) * Real.sqrt (M.card:ℝ))) ≤
        (3 * (L.card:ℝ) * (R.card:ℝ)) * (M.card:ℝ):=
    mul_le_mul_of_nonneg_left hqt (by positivity)
  have hweighted:= mul_le_mul_of_nonneg_left hedge hq0
  calc
    realFourthRoot (L.card:ℝ) * (edgeCount H L M R:ℝ) ≤
        realFourthRoot (L.card:ℝ) *
          ((M.card:ℝ) * (R.card:ℝ) +
            3 * (L.card:ℝ) * (R.card:ℝ) *
              Real.sqrt ((M.card:ℝ) * Real.sqrt (M.card:ℝ))):=
      hweighted
    _ = realFourthRoot (L.card:ℝ) *
          ((M.card:ℝ) * (R.card:ℝ)) +
        (3 * (L.card:ℝ) * (R.card:ℝ)) *
          (realFourthRoot (L.card:ℝ) *
            Real.sqrt ((M.card:ℝ) * Real.sqrt (M.card:ℝ))):= by ring
    _ ≤ (L.card:ℝ) * ((M.card:ℝ) * (R.card:ℝ)) +
        (3 * (L.card:ℝ) * (R.card:ℝ)) * (M.card:ℝ):=
      add_le_add hfirst hsecond
    _ = 4 * (L.card:ℝ) * (M.card:ℝ) * (R.card:ℝ):= by ring
theorem gS
    {H:Finset (X × Y × Z)} (hH:K222Free H)
    (L:Finset X) (M:Finset Y) (R:Finset Z)
    (hL:0 < L.card) (hLM:L.card ≤ M.card) (hMR:M.card ≤ R.card):
    (edgeCount H L M R:ℝ) ≤
      (4 * (L.card:ℝ) * (M.card:ℝ) * (R.card:ℝ)) /
        realFourthRoot (L.card:ℝ):= by
  have hq:0 < realFourthRoot (L.card:ℝ):= by
    have hx1Nat:1 ≤ L.card:= by omega
    apply realFourthRoot_pos_of_one_le
    exact_mod_cast hx1Nat
  rw [le_div_iff₀ hq]
  simpa [mul_comm] using
    f7 hH L M R hL hLM hMR
theorem edgeCount_eq_card_of_subset_product
    {H:Finset (X × Y × Z)} {L:Finset X} {M:Finset Y} {R:Finset Z}
    (hsub:H ⊆ L ×ˢ (M ×ˢ R)):
    edgeCount H L M R = H.card:= by
  have hmap:Set.MapsTo Prod.snd
      (H:Set (X × Y × Z)) ((M ×ˢ R:Finset (Y × Z)):Set (Y × Z)):= by
    intro e he
    exact (Finset.mem_product.mp (hsub he)).2
  have hfiber (yz:Y × Z) (hyz:yz ∈ M ×ˢ R):
      (H.filter fun e => e.2 = yz).card = fC H L yz.1 yz.2:= by
    rw [fC]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      have heH:= (Finset.mem_filter.mp he).1
      have heyz:= (Finset.mem_filter.mp he).2
      have heLMR:= Finset.mem_product.mp (hsub heH)
      exact Finset.mem_filter.mpr
        ⟨heLMR.1,by simpa [← heyz] using heH⟩
    · intro e₁ he₁ e₂ he₂ hfst
      apply Prod.ext hfst
      exact (Finset.mem_filter.mp he₁).2.trans
        (Finset.mem_filter.mp he₂).2.symm
    · intro x hx
      have hxL:= (Finset.mem_filter.mp hx).1
      have hxyz:= (Finset.mem_filter.mp hx).2
      exact ⟨(x,yz),Finset.mem_filter.mpr ⟨hxyz,rfl⟩,rfl⟩
  calc
    edgeCount H L M R =
        ∑ yz ∈ M ×ˢ R,fC H L yz.1 yz.2:=
      eL H L M R
    _ = ∑ yz ∈ M ×ˢ R,(H.filter fun e => e.2 = yz).card:= by
      apply Finset.sum_congr rfl
      intro yz hyz
      exact (hfiber yz hyz).symm
    _ = H.card:= by
      symm
      exact Finset.card_eq_sum_card_fiberwise hmap
theorem bn
    {H:Finset (X × Y × Z)} (hH:K222Free H)
    (L:Finset X) (M:Finset Y) (R:Finset Z)
    (hsub:H ⊆ L ×ˢ (M ×ˢ R))
    (hL:0 < L.card) (hLM:L.card ≤ M.card) (hMR:M.card ≤ R.card):
    (H.card:ℝ) ≤
      (4 * (L.card:ℝ) * (M.card:ℝ) * (R.card:ℝ)) /
        realFourthRoot (L.card:ℝ):= by
  rw [← edgeCount_eq_card_of_subset_product hsub]
  exact gS hH L M R hL hLM hMR
theorem card_le_four_mul_div_fourthRoot_min
    {H:Finset (X × Y × Z)} (hH:K222Free H)
    (L:Finset X) (M:Finset Y) (R:Finset Z)
    (hsub:H ⊆ L ×ˢ (M ×ˢ R))
    (hL:0 < L.card) (hM:0 < M.card) (hR:0 < R.card):
    (H.card:ℝ) ≤
      (4 * (L.card:ℝ) * (M.card:ℝ) * (R.card:ℝ)) /
        realFourthRoot (Nat.min L.card (Nat.min M.card R.card):ℝ):= by
  by_cases hLM:L.card ≤ M.card
  · by_cases hLR:L.card ≤ R.card
    · by_cases hMR:M.card ≤ R.card
      · have hb:= bn
            hH L M R hsub hL hLM hMR
        simpa [Nat.min_eq_left hMR,Nat.min_eq_left hLM] using hb
      · have hRM:R.card ≤ M.card:= (lt_of_not_ge hMR).le
        have hb:= bn
          (mh hH) L R M (jp hsub)
          hL hLR hRM
        calc
          (H.card:ℝ) = ((sT H).card:ℝ):= by simp
          _ ≤ (4 * (L.card:ℝ) * (R.card:ℝ) * (M.card:ℝ)) /
              realFourthRoot (L.card:ℝ):= hb
          _ = (4 * (L.card:ℝ) * (M.card:ℝ) * (R.card:ℝ)) /
              realFourthRoot
                (Nat.min L.card (Nat.min M.card R.card):ℝ):= by
            have hmin:Nat.min L.card (Nat.min M.card R.card) = L.card:= by
              exact Nat.min_eq_left (le_min hLM hLR)
            rw [hmin]
            ring
    · have hRL:R.card ≤ L.card:= (lt_of_not_ge hLR).le
      have hRM:R.card ≤ M.card:= hRL.trans hLM
      have hrot:K222Free (dv (dv H)):=
        eG (eG hH)
      have hsubrot:
          dv (dv H) ⊆ R ×ˢ (L ×ˢ M):=
        cJ (cJ hsub)
      have hb:= bn
        hrot R L M hsubrot hR hRL hLM
      calc
        (H.card:ℝ) = ((dv (dv H)).card:ℝ):= by simp
        _ ≤ (4 * (R.card:ℝ) * (L.card:ℝ) * (M.card:ℝ)) /
            realFourthRoot (R.card:ℝ):= hb
        _ = (4 * (L.card:ℝ) * (M.card:ℝ) * (R.card:ℝ)) /
            realFourthRoot
              (Nat.min L.card (Nat.min M.card R.card):ℝ):= by
          have hmin:Nat.min L.card (Nat.min M.card R.card) = R.card:= by
            apply Nat.le_antisymm
            · exact (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
            · exact Nat.le_min_of_le_of_le hRL
                (Nat.le_min_of_le_of_le hRM (Nat.le_refl _))
          rw [hmin]
          ring
  · have hML:M.card ≤ L.card:= (lt_of_not_ge hLM).le
    by_cases hMR:M.card ≤ R.card
    · by_cases hLR:L.card ≤ R.card
      · have hrot:= eG hH
        have hsrot:= cJ hsub
        have hb:= bn
          (mh hrot) M L R (jp hsrot)
          hM hML hLR
        calc
          (H.card:ℝ) = ((sT (dv H)).card:ℝ):= by simp
          _ ≤ (4 * (M.card:ℝ) * (L.card:ℝ) * (R.card:ℝ)) /
              realFourthRoot (M.card:ℝ):= hb
          _ = (4 * (L.card:ℝ) * (M.card:ℝ) * (R.card:ℝ)) /
              realFourthRoot
                (Nat.min L.card (Nat.min M.card R.card):ℝ):= by
            have hmin:Nat.min L.card (Nat.min M.card R.card) = M.card:= by
              apply Nat.le_antisymm
              · exact (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
              · exact Nat.le_min_of_le_of_le hML
                  (Nat.le_min_of_le_of_le (Nat.le_refl _) hMR)
            rw [hmin]
            ring
      · have hRL:R.card ≤ L.card:= (lt_of_not_ge hLR).le
        have hrot:= eG hH
        have hsrot:= cJ hsub
        have hb:= bn
          hrot M R L hsrot hM hMR hRL
        calc
          (H.card:ℝ) = ((dv H).card:ℝ):= by simp
          _ ≤ (4 * (M.card:ℝ) * (R.card:ℝ) * (L.card:ℝ)) /
              realFourthRoot (M.card:ℝ):= hb
          _ = (4 * (L.card:ℝ) * (M.card:ℝ) * (R.card:ℝ)) /
              realFourthRoot
                (Nat.min L.card (Nat.min M.card R.card):ℝ):= by
            have hmin:Nat.min L.card (Nat.min M.card R.card) = M.card:= by
              apply Nat.le_antisymm
              · exact (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
              · exact Nat.le_min_of_le_of_le hML
                  (Nat.le_min_of_le_of_le (Nat.le_refl _) hMR)
            rw [hmin]
            ring
    · have hRM:R.card ≤ M.card:= (lt_of_not_ge hMR).le
      have hRL:R.card ≤ L.card:= hRM.trans hML
      have hrot:K222Free (dv (dv H)):=
        eG (eG hH)
      have hsrot:
          dv (dv H) ⊆ R ×ˢ (L ×ˢ M):=
        cJ (cJ hsub)
      have hb:= bn
        (mh hrot) R M L (jp hsrot)
        hR hRM hML
      calc
        (H.card:ℝ) = ((sT (dv (dv H))).card:ℝ):= by simp
        _ ≤ (4 * (R.card:ℝ) * (M.card:ℝ) * (L.card:ℝ)) /
            realFourthRoot (R.card:ℝ):= hb
        _ = (4 * (L.card:ℝ) * (M.card:ℝ) * (R.card:ℝ)) /
            realFourthRoot
              (Nat.min L.card (Nat.min M.card R.card):ℝ):= by
          have hmin:Nat.min L.card (Nat.min M.card R.card) = R.card:= by
            apply Nat.le_antisymm
            · exact (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
            · exact Nat.le_min_of_le_of_le hRL
                (Nat.le_min_of_le_of_le hRM (Nat.le_refl _))
          rw [hmin]
          ring
end Tripartite
end Erdos796
namespace Erdos796
namespace AdmissibleTriples
def av (p:ℕ × ℕ × ℕ):ℕ:=
  p.1 * p.2.1 * p.2.2
def bz (H:Finset (ℕ × ℕ × ℕ)):Prop:=
  Set.InjOn av (H:Set (ℕ × ℕ × ℕ))
def cv (H:Finset (ℕ × ℕ × ℕ))
    (A:Finset ℕ):Prop:=
  ∀ p ∈ H,av p ∈ A
theorem nm
    {n:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    {H:Finset (ℕ × ℕ × ℕ)} (hproducts:cv H A)
    {p:ℕ × ℕ × ℕ} (hp:p ∈ H):
    0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2:= by
  have hmem:= hproducts p hp
  have hpos:0 < av p:=
    (mem_positiveIcc.mp (hA.1 hmem)).1
  simp [av] at hpos
  exact ⟨hpos.1.1,hpos.1.2,hpos.2⟩
theorem d8
    {H:Finset (ℕ × ℕ × ℕ)}
    (hinj:bz H)
    {p q:ℕ × ℕ × ℕ} (hp:p ∈ H) (hq:q ∈ H)
    (hpq:p ≠ q):av p ≠ av q:= by
  intro heq
  exact hpq (hinj hp hq heq)
theorem tY
    {A:Finset ℕ} {H:Finset (ℕ × ℕ × ℕ)}
    (hinj:bz H) (hproducts:cv H A)
    {x₁ x₂ y₁ y₂ z₁ z₂:ℕ}
    (h₁₁₁:(x₁,y₁,z₁) ∈ H)
    (h₁₁₂:(x₁,y₁,z₂) ∈ H)
    (h₁₂₁:(x₁,y₂,z₁) ∈ H)
    (h₁₂₂:(x₁,y₂,z₂) ∈ H)
    (h₂₁₁:(x₂,y₁,z₁) ∈ H)
    (h₂₁₂:(x₂,y₁,z₂) ∈ H)
    (h₂₂₁:(x₂,y₂,z₁) ∈ H)
    (h₂₂₂:(x₂,y₂,z₂) ∈ H)
    (hx:x₁ ≠ x₂) (hy:y₁ ≠ y₂) (hz:z₁ ≠ z₂):
    4 ≤ b5 A (x₁ * x₂ * y₁ * y₂ * z₁ * z₂):= by
  let a₁:= av (x₁,y₁,z₁)
  let b₁:= av (x₂,y₂,z₂)
  let a₂:= av (x₁,y₁,z₂)
  let b₂:= av (x₂,y₂,z₁)
  let a₃:= av (x₁,y₂,z₁)
  let b₃:= av (x₂,y₁,z₂)
  let a₄:= av (x₁,y₂,z₂)
  let b₄:= av (x₂,y₁,z₁)
  let r₁:= PairwiseOverlap.strictOrder a₁ b₁
  let r₂:= PairwiseOverlap.strictOrder a₂ b₂
  let r₃:= PairwiseOverlap.strictOrder a₃ b₃
  let r₄:= PairwiseOverlap.strictOrder a₄ b₄
  have ha₁:a₁ ∈ A:= hproducts _ h₁₁₁
  have hb₁:b₁ ∈ A:= hproducts _ h₂₂₂
  have ha₂:a₂ ∈ A:= hproducts _ h₁₁₂
  have hb₂:b₂ ∈ A:= hproducts _ h₂₂₁
  have ha₃:a₃ ∈ A:= hproducts _ h₁₂₁
  have hb₃:b₃ ∈ A:= hproducts _ h₂₁₂
  have ha₄:a₄ ∈ A:= hproducts _ h₁₂₂
  have hb₄:b₄ ∈ A:= hproducts _ h₂₁₁
  have hne₁:a₁ ≠ b₁:= d8 hinj h₁₁₁ h₂₂₂ (by
    simp [hx])
  have hne₂:a₂ ≠ b₂:= d8 hinj h₁₁₂ h₂₂₁ (by
    simp [hx])
  have hne₃:a₃ ≠ b₃:= d8 hinj h₁₂₁ h₂₁₂ (by
    simp [hx])
  have hne₄:a₄ ≠ b₄:= d8 hinj h₁₂₂ h₂₁₁ (by
    simp [hx])
  have hr₁:r₁.1 ∈ A ∧ r₁.2 ∈ A ∧ r₁.1 < r₁.2 ∧
      r₁.1 * r₁.2 = x₁ * x₂ * y₁ * y₂ * z₁ * z₂:= by
    refine ⟨(PairwiseOverlap.strictOrder_members ha₁ hb₁).1,
      (PairwiseOverlap.strictOrder_members ha₁ hb₁).2,
      PairwiseOverlap.strictOrder_fst_lt_snd hne₁,?_⟩
    rw [PairwiseOverlap.strictOrder_product]
    simp only [a₁,b₁,av]
    ring
  have hr₂:r₂.1 ∈ A ∧ r₂.2 ∈ A ∧ r₂.1 < r₂.2 ∧
      r₂.1 * r₂.2 = x₁ * x₂ * y₁ * y₂ * z₁ * z₂:= by
    refine ⟨(PairwiseOverlap.strictOrder_members ha₂ hb₂).1,
      (PairwiseOverlap.strictOrder_members ha₂ hb₂).2,
      PairwiseOverlap.strictOrder_fst_lt_snd hne₂,?_⟩
    rw [PairwiseOverlap.strictOrder_product]
    simp only [a₂,b₂,av]
    ring
  have hr₃:r₃.1 ∈ A ∧ r₃.2 ∈ A ∧ r₃.1 < r₃.2 ∧
      r₃.1 * r₃.2 = x₁ * x₂ * y₁ * y₂ * z₁ * z₂:= by
    refine ⟨(PairwiseOverlap.strictOrder_members ha₃ hb₃).1,
      (PairwiseOverlap.strictOrder_members ha₃ hb₃).2,
      PairwiseOverlap.strictOrder_fst_lt_snd hne₃,?_⟩
    rw [PairwiseOverlap.strictOrder_product]
    simp only [a₃,b₃,av]
    ring
  have hr₄:r₄.1 ∈ A ∧ r₄.2 ∈ A ∧ r₄.1 < r₄.2 ∧
      r₄.1 * r₄.2 = x₁ * x₂ * y₁ * y₂ * z₁ * z₂:= by
    refine ⟨(PairwiseOverlap.strictOrder_members ha₄ hb₄).1,
      (PairwiseOverlap.strictOrder_members ha₄ hb₄).2,
      PairwiseOverlap.strictOrder_fst_lt_snd hne₄,?_⟩
    rw [PairwiseOverlap.strictOrder_product]
    simp only [a₄,b₄,av]
    ring
  have hval {p q:ℕ × ℕ × ℕ} (hp:p ∈ H) (hq:q ∈ H)
      (hpq:p ≠ q):av p ≠ av q:=
    d8 hinj hp hq hpq
  have hr₁₂:r₁ ≠ r₂:= PairwiseOverlap.strictOrder_ne_of_cross_ne
    (hval h₁₁₁ h₁₁₂ (by simp [hz]))
    (hval h₁₁₁ h₂₂₁ (by simp [hx,hy]))
  have hr₁₃:r₁ ≠ r₃:= PairwiseOverlap.strictOrder_ne_of_cross_ne
    (hval h₁₁₁ h₁₂₁ (by simp [hy]))
    (hval h₁₁₁ h₂₁₂ (by simp [hx,hz]))
  have hr₁₄:r₁ ≠ r₄:= PairwiseOverlap.strictOrder_ne_of_cross_ne
    (hval h₁₁₁ h₁₂₂ (by simp [hy,hz]))
    (hval h₁₁₁ h₂₁₁ (by simp [hx]))
  have hr₂₃:r₂ ≠ r₃:= PairwiseOverlap.strictOrder_ne_of_cross_ne
    (hval h₁₁₂ h₁₂₁ (by simp [hy]))
    (hval h₁₁₂ h₂₁₂ (by simp [hx]))
  have hr₂₄:r₂ ≠ r₄:= PairwiseOverlap.strictOrder_ne_of_cross_ne
    (hval h₁₁₂ h₁₂₂ (by simp [hy]))
    (hval h₁₁₂ h₂₁₁ (by simp [hx]))
  have hr₃₄:r₃ ≠ r₄:= PairwiseOverlap.strictOrder_ne_of_cross_ne
    (hval h₁₂₁ h₁₂₂ (by simp [hz]))
    (hval h₁₂₁ h₂₁₁ (by simp [hx]))
  exact PairwiseOverlap.four_strict_solutions_le_count
    hr₁ hr₂ hr₃ hr₄ hr₁₂ hr₁₃ hr₁₄ hr₂₃ hr₂₄ hr₃₄
theorem s4
    {n:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    {H:Finset (ℕ × ℕ × ℕ)}
    (hinj:bz H) (hproducts:cv H A):
    Tripartite.K222Free H:= by
  intro x₁ x₂ y₁ y₂ z₁ z₂ h₁₁₁ h₁₁₂ h₁₂₁ h₁₂₂
    h₂₁₁ h₂₁₂ h₂₂₁ h₂₂₂
  by_cases hx:x₁ = x₂
  · exact Or.inl hx
  by_cases hy:y₁ = y₂
  · exact Or.inr (Or.inl hy)
  by_cases hz:z₁ = z₂
  · exact Or.inr (Or.inr hz)
  exfalso
  have hlower:= tY hinj hproducts
    h₁₁₁ h₁₁₂ h₁₂₁ h₁₂₂
    h₂₁₁ h₂₁₂ h₂₂₁ h₂₂₂ hx hy hz
  have hupper:= hA.2 (x₁ * x₂ * y₁ * y₂ * z₁ * z₂)
  omega
theorem g4
    {n:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    {H:Finset (ℕ × ℕ × ℕ)}
    (hinj:bz H) (hproducts:cv H A)
    (L M R:Finset ℕ) (hsub:H ⊆ L ×ˢ (M ×ˢ R))
    (hL:0 < L.card) (hM:0 < M.card) (hR:0 < R.card):
    (H.card:ℝ) ≤
      (4 * (L.card:ℝ) * (M.card:ℝ) * (R.card:ℝ)) /
        Tripartite.realFourthRoot
          (Nat.min L.card (Nat.min M.card R.card):ℝ):=
  Tripartite.card_le_four_mul_div_fourthRoot_min
    (s4 hA hinj hproducts) L M R hsub hL hM hR
end AdmissibleTriples
end Erdos796
namespace Erdos796
open scoped BigOperators
namespace BoxPruning
open AdmissibleTriples
theorem card_biUnion_le_card_mul_of_uniform
    {ι α:Type*} [DecidableEq ι] [DecidableEq α]
    (I:Finset ι) (H:ι → Finset α) (C:ℝ)
    (hC:∀ i ∈ I,((H i).card:ℝ) ≤ C):
    ((I.biUnion H).card:ℝ) ≤ (I.card:ℝ) * C:= by
  have hunionNat:(I.biUnion H).card ≤ ∑ i ∈ I,(H i).card:=
    Finset.card_biUnion_le
  have hunionReal:((I.biUnion H).card:ℝ) ≤
      ∑ i ∈ I,((H i).card:ℝ):= by
    exact_mod_cast hunionNat
  calc
    ((I.biUnion H).card:ℝ) ≤ ∑ i ∈ I,((H i).card:ℝ):= hunionReal
    _ ≤ ∑ _i ∈ I,C:= by
      apply Finset.sum_le_sum
      intro i hi
      exact hC i hi
    _ = (I.card:ℝ) * C:= by simp
end BoxPruning
end Erdos796
namespace Erdos796
namespace DyadicBoxes
open scoped BigOperators
def dL (x:ℕ):ℕ:= Nat.log 2 x
def bP (n k:ℕ):Finset ℕ:=
  (ah n).filter fun x => dL x = k
@[simp] theorem mem_scaleInterval {n k x:ℕ}:
    x ∈ bP n k ↔
      1 ≤ x ∧ x ≤ n ∧ dL x = k:= by
  simp [bP,and_assoc]
theorem fx {n k x:ℕ}
    (hx:x ∈ bP n k):
    2 ^ k ≤ x ∧ x < 2 ^ (k + 1):= by
  have hx':= mem_scaleInterval.mp hx
  have hx0:x ≠ 0:= by omega
  have hk:Nat.log 2 x = k:= by
    simpa [dL] using hx'.2.2
  constructor
  · rw [← hk]
    exact Nat.pow_log_le_self 2 hx0
  · have h:= Nat.lt_pow_succ_log_self Nat.one_lt_two x
    rw [← hk]
    simpa [Nat.succ_eq_add_one] using h
theorem eI (n k:ℕ):
    bP n k ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1)):= by
  intro x hx
  exact Finset.mem_Ico.mpr (fx hx)
theorem ek (n k:ℕ):
    (bP n k).card ≤ 2 ^ k:= by
  calc
    (bP n k).card ≤
        (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card:=
      Finset.card_le_card (eI n k)
    _ = 2 ^ k:= by
      rw [Nat.card_Ico,pow_succ]
      omega
def dY (n:ℕ):Finset ℕ:=
  Finset.range (Nat.log 2 n + 1)
@[simp] theorem mem_scaleIndices {n k:ℕ}:
    k ∈ dY n ↔ k ≤ Nat.log 2 n:= by
  simp [dY]
@[simp] theorem card_scaleIndices (n:ℕ):
    (dY n).card = Nat.log 2 n + 1:= by
  simp [dY]
theorem cE {n x:ℕ}
    (hx:x ∈ ah n):
    dL x ∈ dY n:= by
  rw [mem_scaleIndices]
  exact Nat.log_mono_right (mem_positiveIcc.mp hx).2
theorem ev {n x:ℕ} (hx:x ∈ ah n):
    x ∈ bP n (dL x):= by
  exact mem_scaleInterval.mpr
    ⟨(mem_positiveIcc.mp hx).1,(mem_positiveIcc.mp hx).2,rfl⟩
def eb (p:ℕ × ℕ × ℕ):ℕ × ℕ × ℕ:=
  (dL p.1,dL p.2.1,dL p.2.2)
def bK (n:ℕ):Finset (ℕ × ℕ × ℕ):=
  dY n ×ˢ (dY n ×ˢ dY n)
@[simp] theorem mem_tripleScaleIndices {n:ℕ} {ijk:ℕ × ℕ × ℕ}:
    ijk ∈ bK n ↔
      ijk.1 ≤ Nat.log 2 n ∧
      ijk.2.1 ≤ Nat.log 2 n ∧
      ijk.2.2 ≤ Nat.log 2 n:= by
  simp [bK]
@[simp] theorem card_tripleScaleIndices (n:ℕ):
    (bK n).card = (Nat.log 2 n + 1) ^ 3:= by
  simp [bK]
  ring
def ji (n:ℕ) (ijk:ℕ × ℕ × ℕ):
    Finset (ℕ × ℕ × ℕ):=
  bP n ijk.1 ×ˢ
    (bP n ijk.2.1 ×ˢ bP n ijk.2.2)
@[simp] theorem mem_tripleBox {n:ℕ} {ijk:ℕ × ℕ × ℕ}
    {p:ℕ × ℕ × ℕ}:
    p ∈ ji n ijk ↔
      p.1 ∈ bP n ijk.1 ∧
      p.2.1 ∈ bP n ijk.2.1 ∧
      p.2.2 ∈ bP n ijk.2.2:= by
  simp [ji,and_assoc]
def co (n:ℕ):Finset (ℕ × ℕ × ℕ):=
  ah n ×ˢ (ah n ×ˢ ah n)
@[simp] theorem mem_tripleAmbient {n:ℕ} {p:ℕ × ℕ × ℕ}:
    p ∈ co n ↔
      p.1 ∈ ah n ∧ p.2.1 ∈ ah n ∧
        p.2.2 ∈ ah n:= by
  simp [co,and_assoc]
theorem dM {n:ℕ} {p:ℕ × ℕ × ℕ}
    (hp:p ∈ co n):
    eb p ∈ bK n:= by
  have hp':= mem_tripleAmbient.mp hp
  exact Finset.mem_product.mpr
    ⟨cE hp'.1,
      Finset.mem_product.mpr
        ⟨cE hp'.2.1,
          cE hp'.2.2⟩⟩
def a0 (_n:ℕ) (H:Finset (ℕ × ℕ × ℕ))
    (ijk:ℕ × ℕ × ℕ):Finset (ℕ × ℕ × ℕ):=
  H.filter fun p => eb p = ijk
@[simp] theorem mem_tripleBoxPart {n:ℕ} {H:Finset (ℕ × ℕ × ℕ)}
    {ijk p:ℕ × ℕ × ℕ}:
    p ∈ a0 n H ijk ↔ p ∈ H ∧ eb p = ijk:= by
  simp [a0]
theorem bG (n:ℕ) (H:Finset (ℕ × ℕ × ℕ))
    (ijk:ℕ × ℕ × ℕ):a0 n H ijk ⊆ H:=
  Finset.filter_subset _ _
theorem nU {n:ℕ}
    {H:Finset (ℕ × ℕ × ℕ)} (hH:H ⊆ co n)
    (ijk:ℕ × ℕ × ℕ):
    a0 n H ijk ⊆ ji n ijk:= by
  intro p hp
  have hp':= mem_tripleBoxPart.mp hp
  have hamb:= mem_tripleAmbient.mp (hH hp'.1)
  have hs:= congrArg Prod.fst hp'.2
  have hm:= congrArg (fun q => q.2.1) hp'.2
  have hr:= congrArg (fun q => q.2.2) hp'.2
  apply mem_tripleBox.mpr
  exact ⟨mem_scaleInterval.mpr
      ⟨(mem_positiveIcc.mp hamb.1).1,(mem_positiveIcc.mp hamb.1).2,hs⟩,
    mem_scaleInterval.mpr
      ⟨(mem_positiveIcc.mp hamb.2.1).1,
        (mem_positiveIcc.mp hamb.2.1).2,hm⟩,
    mem_scaleInterval.mpr
      ⟨(mem_positiveIcc.mp hamb.2.2).1,
        (mem_positiveIcc.mp hamb.2.2).2,hr⟩⟩
def aN (n:ℕ) (H:Finset (ℕ × ℕ × ℕ)):
    Finset (ℕ × ℕ × ℕ):=
  (bK n).filter fun ijk =>
    (a0 n H ijk).Nonempty
@[simp] theorem mem_activeTripleBoxIndices
    {n:ℕ} {H:Finset (ℕ × ℕ × ℕ)} {ijk:ℕ × ℕ × ℕ}:
    ijk ∈ aN n H ↔
      ijk ∈ bK n ∧
        (a0 n H ijk).Nonempty:= by
  simp [aN]
theorem ey (n:ℕ)
    (H:Finset (ℕ × ℕ × ℕ)):
    (aN n H).card ≤ (Nat.log 2 n + 1) ^ 3:= by
  calc
    (aN n H).card ≤ (bK n).card:=
      Finset.card_filter_le _ _
    _ = (Nat.log 2 n + 1) ^ 3:= card_tripleScaleIndices n
theorem fg {n:ℕ}
    {H:Finset (ℕ × ℕ × ℕ)} (hH:H ⊆ co n):
    (aN n H).biUnion (a0 n H) = H:= by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨ijk,hijk,hpart⟩
    exact (mem_tripleBoxPart.mp hpart).1
  · intro hp
    have hamb:= hH hp
    have hidx:eb p ∈ bK n:=
      dM hamb
    have hpart:p ∈ a0 n H (eb p):=
      mem_tripleBoxPart.mpr ⟨hp,rfl⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨eb p,
      mem_activeTripleBoxIndices.mpr ⟨hidx,⟨p,hpart⟩⟩,hpart⟩
end DyadicBoxes
end Erdos796
namespace Erdos796
namespace TriplePruning
open scoped BigOperators
open PruningArithmetic AdmissibleTriples DyadicBoxes
noncomputable def c4 (Y:ℕ) (A:Finset ℕ):Finset ℕ:= by
  classical
  exact A.filter (aA Y)
@[simp] theorem mem_badElements {Y a:ℕ} {A:Finset ℕ}:
    a ∈ c4 Y A ↔ a ∈ A ∧ aA Y a:= by
  classical
  simp [c4]
theorem vG (Y:ℕ) (A:Finset ℕ):
    c4 Y A ⊆ A:= by
  classical
  exact Finset.filter_subset _ _
noncomputable def ep (Y a:ℕ):ℕ × ℕ × ℕ:= by
  classical
  exact if h:aA Y a then
    (Classical.choose h,
      Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec h)))
  else (0,0,0)
theorem nt {Y a:ℕ} (h:aA Y a):
    Y < (ep Y a).1 ∧
      Y < (ep Y a).2.1 ∧
      Y < (ep Y a).2.2 ∧
      a = av (ep Y a):= by
  classical
  simpa [ep,dif_pos h,av] using
    (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec h)))
noncomputable def bh (Y:ℕ) (A:Finset ℕ):
    Finset (ℕ × ℕ × ℕ):= by
  classical
  exact (c4 Y A).image (ep Y)
@[simp] theorem mem_chosenTriples {Y:ℕ} {A:Finset ℕ}
    {p:ℕ × ℕ × ℕ}:
    p ∈ bh Y A ↔
      ∃ a ∈ c4 Y A,ep Y a = p:= by
  classical
  simp [bh]
theorem d6 {Y a:ℕ}
    (h:aA Y a):
    av (ep Y a) = a:=
  (nt h).2.2.2.symm
theorem rt {Y:ℕ} {A:Finset ℕ}:
    Set.InjOn (ep Y) (c4 Y A:Set ℕ):= by
  intro a ha b hb hab
  have haBad:= (mem_badElements.mp ha).2
  have hbBad:= (mem_badElements.mp hb).2
  calc
    a = av (ep Y a):= (nt haBad).2.2.2
    _ = av (ep Y b):= congrArg av hab
    _ = b:= d6 hbBad
@[simp] theorem card_chosenTriples (Y:ℕ) (A:Finset ℕ):
    (bh Y A).card = (c4 Y A).card:= by
  classical
  rw [bh,Finset.card_image_iff]
  exact rt
theorem ol (Y:ℕ) (A:Finset ℕ):
    bz (bh Y A):= by
  intro p hp q hq hpq
  rcases mem_chosenTriples.mp hp with ⟨a,ha,rfl⟩
  rcases mem_chosenTriples.mp hq with ⟨b,hb,rfl⟩
  have haBad:= (mem_badElements.mp ha).2
  have hbBad:= (mem_badElements.mp hb).2
  have hab:a = b:= by
    rw [d6 haBad,
      d6 hbBad] at hpq
    exact hpq
  subst b
  rfl
theorem gD (Y:ℕ) (A:Finset ℕ):
    cv (bh Y A) A:= by
  intro p hp
  rcases mem_chosenTriples.mp hp with ⟨a,ha,rfl⟩
  rw [d6 (mem_badElements.mp ha).2]
  exact (mem_badElements.mp ha).1
theorem i6 {Y:ℕ} {A:Finset ℕ}
    {p:ℕ × ℕ × ℕ} (hp:p ∈ bh Y A):
    Y < p.1 ∧ Y < p.2.1 ∧ Y < p.2.2:= by
  rcases mem_chosenTriples.mp hp with ⟨a,ha,rfl⟩
  have hs:= nt (mem_badElements.mp ha).2
  exact ⟨hs.1,hs.2.1,hs.2.2.1⟩
theorem coordinate_le_tripleProduct
    {p:ℕ × ℕ × ℕ} (hp:0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2):
    p.1 ≤ av p ∧ p.2.1 ≤ av p ∧
      p.2.2 ≤ av p:= by
  dsimp [av]
  constructor
  · simpa [Nat.mul_assoc] using
      Nat.le_mul_of_pos_right p.1 (Nat.mul_pos hp.2.1 hp.2.2)
  constructor
  · calc
      p.2.1 ≤ p.1 * p.2.1:= Nat.le_mul_of_pos_left _ hp.1
      _ ≤ p.1 * p.2.1 * p.2.2:=
        Nat.le_mul_of_pos_right _ hp.2.2
  · calc
      p.2.2 ≤ p.2.1 * p.2.2:= Nat.le_mul_of_pos_left _ hp.2.1
      _ ≤ p.1 * (p.2.1 * p.2.2):=
        Nat.le_mul_of_pos_left _ hp.1
      _ = p.1 * p.2.1 * p.2.2:= by ring
theorem dG
    {n Y:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    bh Y A ⊆ co n:= by
  intro p hp
  have hgt:= i6 hp
  have hpos:0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2:= by omega
  have hleProd:= coordinate_le_tripleProduct hpos
  have hprodA:= gD Y A p hp
  have hprodN:= (mem_positiveIcc.mp (hA.1 hprodA)).2
  exact mem_tripleAmbient.mpr
    ⟨mem_positiveIcc.mpr ⟨hpos.1,hleProd.1.trans hprodN⟩,
      mem_positiveIcc.mpr ⟨hpos.2.1,hleProd.2.1.trans hprodN⟩,
      mem_positiveIcc.mpr ⟨hpos.2.2,hleProd.2.2.trans hprodN⟩⟩
def fullScaleInterval (k:ℕ):Finset ℕ:=
  Finset.Ico (2 ^ k) (2 ^ (k + 1))
@[simp] theorem mem_fullScaleInterval {k x:ℕ}:
    x ∈ fullScaleInterval k ↔ 2 ^ k ≤ x ∧ x < 2 ^ (k + 1):= by
  simp [fullScaleInterval]
@[simp] theorem card_fullScaleInterval (k:ℕ):
    (fullScaleInterval k).card = 2 ^ k:= by
  rw [fullScaleInterval,Nat.card_Ico,pow_succ]
  omega
def l9 (ijk:ℕ × ℕ × ℕ):Finset (ℕ × ℕ × ℕ):=
  fullScaleInterval ijk.1 ×ˢ
    (fullScaleInterval ijk.2.1 ×ˢ fullScaleInterval ijk.2.2)
@[simp] theorem mem_fullTripleBox {ijk:ℕ × ℕ × ℕ}
    {p:ℕ × ℕ × ℕ}:
    p ∈ l9 ijk ↔
      p.1 ∈ fullScaleInterval ijk.1 ∧
      p.2.1 ∈ fullScaleInterval ijk.2.1 ∧
      p.2.2 ∈ fullScaleInterval ijk.2.2:= by
  simp [l9,and_assoc]
@[simp] theorem card_fullTripleBox (ijk:ℕ × ℕ × ℕ):
    (l9 ijk).card =
      2 ^ ijk.1 * (2 ^ ijk.2.1 * 2 ^ ijk.2.2):= by
  simp [l9]
theorem tripleBoxPart_subset_fullTripleBox
    {n:ℕ} {H:Finset (ℕ × ℕ × ℕ)}
    (hH:H ⊆ co n) (ijk:ℕ × ℕ × ℕ):
    a0 n H ijk ⊆ l9 ijk:= by
  intro p hp
  have hpbox:= nU hH ijk hp
  have hpbox':= mem_tripleBox.mp hpbox
  exact mem_fullTripleBox.mpr
    ⟨by simpa [fullScaleInterval] using
        eI n ijk.1 hpbox'.1,
      by simpa [fullScaleInterval] using
        eI n ijk.2.1 hpbox'.2.1,
      by simpa [fullScaleInterval] using
        eI n ijk.2.2 hpbox'.2.2⟩
theorem p6
    {n Y:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    {ijk:ℕ × ℕ × ℕ}:
    ((a0 n (bh Y A) ijk).card:ℝ) ≤
      (4 * (2 ^ ijk.1:ℝ) * (2 ^ ijk.2.1:ℝ) *
          (2 ^ ijk.2.2:ℝ)) /
        Tripartite.realFourthRoot
          (Nat.min (2 ^ ijk.1)
            (Nat.min (2 ^ ijk.2.1) (2 ^ ijk.2.2)):ℝ):= by
  let H:= a0 n (bh Y A) ijk
  have hsub:H ⊆
      fullScaleInterval ijk.1 ×ˢ
        (fullScaleInterval ijk.2.1 ×ˢ fullScaleInterval ijk.2.2):=
    tripleBoxPart_subset_fullTripleBox (dG hA) ijk
  have hinj:bz H:= by
    intro p hp q hq heq
    exact ol Y A
      (bG n (bh Y A) ijk hp)
      (bG n (bh Y A) ijk hq) heq
  have hproducts:cv H A:= by
    intro p hp
    exact gD Y A p
      (bG n (bh Y A) ijk hp)
  simpa only [H,card_fullScaleInterval,Nat.cast_pow,Nat.cast_ofNat] using
    g4 hA hinj hproducts
      (fullScaleInterval ijk.1) (fullScaleInterval ijk.2.1)
      (fullScaleInterval ijk.2.2) hsub (by simp) (by simp) (by simp)
theorem qE
    {n Y:ℕ} {A:Finset ℕ}:
    (aN n (bh Y A)).card ≤
      (Nat.log 2 n + 1) ^ 3:=
  ey n (bh Y A)
theorem p9
    {n Y:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    {ijk:ℕ × ℕ × ℕ}
    (hijk:ijk ∈ aN n (bh Y A)):
    (Y:ℝ) / 2 ≤
        (Nat.min (2 ^ ijk.1)
          (Nat.min (2 ^ ijk.2.1) (2 ^ ijk.2.2)):ℝ) ∧
      (2 ^ ijk.1:ℝ) * (2 ^ ijk.2.1:ℝ) *
          (2 ^ ijk.2.2:ℝ) ≤ (n:ℝ):= by
  rcases (mem_activeTripleBoxIndices.mp hijk).2 with ⟨p,hp⟩
  have hpChosen:p ∈ bh Y A:=
    bG n (bh Y A) ijk hp
  have hgt:= i6 hpChosen
  have hpFull:= tripleBoxPart_subset_fullTripleBox
    (dG hA) ijk hp
  have hb:= mem_fullTripleBox.mp hpFull
  have hb1:= mem_fullScaleInterval.mp hb.1
  have hb2:= mem_fullScaleInterval.mp hb.2.1
  have hb3:= mem_fullScaleInterval.mp hb.2.2
  have hside1:(Y:ℝ) / 2 ≤ (2 ^ ijk.1:ℝ):= by
    have hNat:Y < 2 ^ (ijk.1 + 1):= hgt.1.trans hb1.2
    have hReal:(Y:ℝ) < ((2 ^ (ijk.1 + 1):ℕ):ℝ):= by
      exact_mod_cast hNat
    norm_num [pow_succ] at hReal ⊢
    linarith
  have hside2:(Y:ℝ) / 2 ≤ (2 ^ ijk.2.1:ℝ):= by
    have hNat:Y < 2 ^ (ijk.2.1 + 1):= hgt.2.1.trans hb2.2
    have hReal:(Y:ℝ) < ((2 ^ (ijk.2.1 + 1):ℕ):ℝ):= by
      exact_mod_cast hNat
    norm_num [pow_succ] at hReal ⊢
    linarith
  have hside3:(Y:ℝ) / 2 ≤ (2 ^ ijk.2.2:ℝ):= by
    have hNat:Y < 2 ^ (ijk.2.2 + 1):= hgt.2.2.trans hb3.2
    have hReal:(Y:ℝ) < ((2 ^ (ijk.2.2 + 1):ℕ):ℝ):= by
      exact_mod_cast hNat
    norm_num [pow_succ] at hReal ⊢
    linarith
  constructor
  · rw [Nat.cast_min,Nat.cast_min,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_pow]
    exact le_min hside1 (le_min hside2 hside3)
  · have hvolumeProduct:
        2 ^ ijk.1 * (2 ^ ijk.2.1 * 2 ^ ijk.2.2) ≤
          p.1 * (p.2.1 * p.2.2):=
      Nat.mul_le_mul hb1.1 (Nat.mul_le_mul hb2.1 hb3.1)
    have hvolumeTriple:
        2 ^ ijk.1 * (2 ^ ijk.2.1 * 2 ^ ijk.2.2) ≤
          av p:= by
      simpa [av,Nat.mul_assoc] using hvolumeProduct
    have hproductN:av p ≤ n:= by
      have hproductA:= gD Y A p hpChosen
      exact (mem_positiveIcc.mp (hA.1 hproductA)).2
    have hvolumeN:
        (2 ^ ijk.1 * 2 ^ ijk.2.1) * 2 ^ ijk.2.2 ≤ n:= by
      simpa [Nat.mul_assoc] using hvolumeTriple.trans hproductN
    exact_mod_cast hvolumeN
theorem pC
    {n Y:ℕ} {A:Finset ℕ} (hA:Admissible n A) (hY:2 ≤ Y)
    {ijk:ℕ × ℕ × ℕ}
    (hijk:ijk ∈ aN n (bh Y A)):
    ((a0 n (bh Y A) ijk).card:ℝ) ≤
      (4 * (n:ℝ)) /
        Tripartite.realFourthRoot ((Y:ℝ) / 2):= by
  have hbox:= p6 hA (Y:= Y) (ijk:= ijk)
  have hscale:= p9 hA hijk
  have hhalf:(1:ℝ) ≤ (Y:ℝ) / 2:= by
    have hYReal:(2:ℝ) ≤ (Y:ℝ):= by exact_mod_cast hY
    linarith
  have hrootPos:
      0 < Tripartite.realFourthRoot ((Y:ℝ) / 2):=
    Tripartite.realFourthRoot_pos_of_one_le hhalf
  have hrootMono:
      Tripartite.realFourthRoot ((Y:ℝ) / 2) ≤
        Tripartite.realFourthRoot
          (Nat.min (2 ^ ijk.1)
            (Nat.min (2 ^ ijk.2.1) (2 ^ ijk.2.2)):ℝ):=
    Tripartite.realFourthRoot_mono hscale.1
  have hnumerator:
      4 * (2 ^ ijk.1:ℝ) * (2 ^ ijk.2.1:ℝ) *
          (2 ^ ijk.2.2:ℝ) ≤ 4 * (n:ℝ):= by
    linarith
  exact hbox.trans
    (div_le_div₀ (by positivity) hnumerator hrootPos hrootMono)
theorem mN
    {n Y:ℕ} {A:Finset ℕ} (hA:Admissible n A) (hY:2 ≤ Y):
    ((c4 Y A).card:ℝ) ≤
      (((Nat.log 2 n + 1) ^ 3:ℕ):ℝ) *
        ((4 * (n:ℝ)) /
          Tripartite.realFourthRoot ((Y:ℝ) / 2)):= by
  let I:= aN n (bh Y A)
  let H:= a0 n (bh Y A)
  let C:ℝ:=
    (4 * (n:ℝ)) / Tripartite.realFourthRoot ((Y:ℝ) / 2)
  have huniform:∀ ijk ∈ I,((H ijk).card:ℝ) ≤ C:= by
    intro ijk hijk
    exact pC hA hY hijk
  have hunion:= BoxPruning.card_biUnion_le_card_mul_of_uniform
    I H C huniform
  have hcover:I.biUnion H = bh Y A:= by
    simpa [I,H] using
      (fg (dG hA))
  rw [hcover,card_chosenTriples] at hunion
  have hcard:(I.card:ℝ) ≤
      (((Nat.log 2 n + 1) ^ 3:ℕ):ℝ):= by
    exact_mod_cast qE (n:= n) (Y:= Y) (A:= A)
  have hC:0 ≤ C:= by
    dsimp [C]
    exact div_nonneg (by positivity)
      (Tripartite.realFourthRoot_nonneg _)
  calc
    ((c4 Y A).card:ℝ) ≤ (I.card:ℝ) * C:= hunion
    _ ≤ (((Nat.log 2 n + 1) ^ 3:ℕ):ℝ) * C:=
      mul_le_mul_of_nonneg_right hcard hC
    _ = (((Nat.log 2 n + 1) ^ 3:ℕ):ℝ) *
        ((4 * (n:ℝ)) /
          Tripartite.realFourthRoot ((Y:ℝ) / 2)):= rfl
end TriplePruning
end Erdos796
namespace Erdos796
namespace LargeMultiplierPruning
open scoped BigOperators
open PruningClassification SplitNormalCounting
open AdmissibleTriples DyadicBoxes
def a3 (a:ℕ):ℕ × ℕ × ℕ:=
  (gz a,ct a,el a)
theorem aR
    {Y Z a:ℕ} (hform:aD Y Z a):
    av (a3 a) = a:= by
  simpa [a3,av] using
    (fi hform).symm
noncomputable def aB
    (n Y Z W:ℕ) (A:Finset ℕ):Finset ℕ:= by
  classical
  exact (PruningPartition.splitNormalPiece Y Z A).filter fun a =>
    ct a ≠ el a ∧ W ≤ gz a
@[simp] theorem mem_splitAnyLargeMultiplierPiece
    {n Y Z W a:ℕ} {A:Finset ℕ}:
    a ∈ aB n Y Z W A ↔
      a ∈ A ∧ aD Y Z a ∧
        ct a ≠ el a ∧ W ≤ gz a:= by
  classical
  simp [aB,and_assoc]
noncomputable def az
    (n Y Z W:ℕ) (A:Finset ℕ):Finset (ℕ × ℕ × ℕ):= by
  classical
  exact (aB n Y Z W A).image
    a3
@[simp] theorem mem_anyLargeMultiplierTriples
    {n Y Z W:ℕ} {A:Finset ℕ} {p:ℕ × ℕ × ℕ}:
    p ∈ az n Y Z W A ↔
      ∃ a ∈ aB n Y Z W A,
        a3 a = p:= by
  classical
  simp [az]
theorem eC
    {n Y Z W:ℕ} {A:Finset ℕ}:
    Set.InjOn a3
      (aB n Y Z W A:Set ℕ):= by
  intro a ha b hb hab
  have haForm:= (mem_splitAnyLargeMultiplierPiece.mp ha).2.1
  have hbForm:= (mem_splitAnyLargeMultiplierPiece.mp hb).2.1
  calc
    a = av (a3 a):=
      (aR haForm).symm
    _ = av (a3 b):= congrArg av hab
    _ = b:= aR hbForm
@[simp] theorem card_anyLargeMultiplierTriples
    (n Y Z W:ℕ) (A:Finset ℕ):
    (az n Y Z W A).card =
      (aB n Y Z W A).card:= by
  classical
  rw [az,Finset.card_image_iff]
  exact eC
theorem iC
    (n Y Z W:ℕ) (A:Finset ℕ):
    bz (az n Y Z W A):= by
  intro p hp q hq hpq
  rcases mem_anyLargeMultiplierTriples.mp hp with ⟨a,ha,rfl⟩
  rcases mem_anyLargeMultiplierTriples.mp hq with ⟨b,hb,rfl⟩
  have haForm:= (mem_splitAnyLargeMultiplierPiece.mp ha).2.1
  have hbForm:= (mem_splitAnyLargeMultiplierPiece.mp hb).2.1
  have hab:a = b:= by
    calc
      a = av (a3 a):=
        (aR haForm).symm
      _ = av (a3 b):= hpq
      _ = b:= aR hbForm
  subst b
  rfl
theorem dj
    (n Y Z W:ℕ) (A:Finset ℕ):
    cv (az n Y Z W A) A:= by
  intro p hp
  rcases mem_anyLargeMultiplierTriples.mp hp with ⟨a,ha,rfl⟩
  rw [aR
    (mem_splitAnyLargeMultiplierPiece.mp ha).2.1]
  exact (mem_splitAnyLargeMultiplierPiece.mp ha).1
theorem iD
    {n Y Z W:ℕ} {A:Finset ℕ} {p:ℕ × ℕ × ℕ}
    (hp:p ∈ az n Y Z W A):
    W ≤ p.1 ∧ Y < p.2.1 ∧ Z < p.2.2:= by
  rcases mem_anyLargeMultiplierTriples.mp hp with ⟨a,ha,rfl⟩
  have ha':= mem_splitAnyLargeMultiplierPiece.mp ha
  have hform:= ha'.2.1
  have hq:Y < ct a:= by
    simpa [ct,aD] using hform.2.2.1
  have hr:Z < el a:= (mc hform).2
  exact ⟨ha'.2.2.2,hq,hr⟩
theorem cH
    {n Y Z W:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    az n Y Z W A ⊆ co n:= by
  intro p hp
  have hproducts:= dj n Y Z W A
  have hpos:= nm hA hproducts hp
  have hle:= TriplePruning.coordinate_le_tripleProduct hpos
  have hprodN:= (mem_positiveIcc.mp (hA.1 (hproducts p hp))).2
  exact mem_tripleAmbient.mpr
    ⟨mem_positiveIcc.mpr ⟨hpos.1,hle.1.trans hprodN⟩,
      mem_positiveIcc.mpr ⟨hpos.2.1,hle.2.1.trans hprodN⟩,
      mem_positiveIcc.mpr ⟨hpos.2.2,hle.2.2.trans hprodN⟩⟩
theorem jP
    {n Y Z W:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    {ijk:ℕ × ℕ × ℕ}:
    ((a0 n
        (az n Y Z W A) ijk).card:ℝ) ≤
      (4 * (2 ^ ijk.1:ℝ) * (2 ^ ijk.2.1:ℝ) *
          (2 ^ ijk.2.2:ℝ)) /
        Tripartite.realFourthRoot
          (Nat.min (2 ^ ijk.1)
            (Nat.min (2 ^ ijk.2.1) (2 ^ ijk.2.2)):ℝ):= by
  let H:= a0 n (az n Y Z W A) ijk
  have hsub:H ⊆
      TriplePruning.fullScaleInterval ijk.1 ×ˢ
        (TriplePruning.fullScaleInterval ijk.2.1 ×ˢ
          TriplePruning.fullScaleInterval ijk.2.2):=
    TriplePruning.tripleBoxPart_subset_fullTripleBox
      (cH hA) ijk
  have hinj:bz H:= by
    intro p hp q hq heq
    exact iC n Y Z W A
      (bG n
        (az n Y Z W A) ijk hp)
      (bG n
        (az n Y Z W A) ijk hq)
      heq
  have hproducts:cv H A:= by
    intro p hp
    exact dj n Y Z W A p
      (bG n
        (az n Y Z W A) ijk hp)
  simpa only [H,TriplePruning.card_fullScaleInterval,Nat.cast_pow,
    Nat.cast_ofNat] using
    g4 hA hinj hproducts
      (TriplePruning.fullScaleInterval ijk.1)
      (TriplePruning.fullScaleInterval ijk.2.1)
      (TriplePruning.fullScaleInterval ijk.2.2)
      hsub (by simp) (by simp) (by simp)
theorem jQ
    {n Y Z W:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    (hWZ:W ≤ Z) (hZY:Z ≤ Y) {ijk:ℕ × ℕ × ℕ}
    (hijk:ijk ∈
      aN n (az n Y Z W A)):
    (W:ℝ) / 2 ≤
        (Nat.min (2 ^ ijk.1)
          (Nat.min (2 ^ ijk.2.1) (2 ^ ijk.2.2)):ℝ) ∧
      (2 ^ ijk.1:ℝ) * (2 ^ ijk.2.1:ℝ) *
          (2 ^ ijk.2.2:ℝ) ≤ (n:ℝ):= by
  rcases (mem_activeTripleBoxIndices.mp hijk).2 with ⟨p,hp⟩
  have hpLarge:p ∈ az n Y Z W A:=
    bG n (az n Y Z W A) ijk hp
  have hcoords:= iD hpLarge
  have hpFull:= TriplePruning.tripleBoxPart_subset_fullTripleBox
    (cH hA) ijk hp
  have hb:= TriplePruning.mem_fullTripleBox.mp hpFull
  have hb1:= TriplePruning.mem_fullScaleInterval.mp hb.1
  have hb2:= TriplePruning.mem_fullScaleInterval.mp hb.2.1
  have hb3:= TriplePruning.mem_fullScaleInterval.mp hb.2.2
  have hWp1:W ≤ p.1:= hcoords.1
  have hWp2:W ≤ p.2.1:= hWZ.trans (hZY.trans hcoords.2.1.le)
  have hWp3:W ≤ p.2.2:= hWZ.trans hcoords.2.2.le
  have hside1:(W:ℝ) / 2 ≤ (2 ^ ijk.1:ℝ):= by
    have hNat:W < 2 ^ (ijk.1 + 1):= hWp1.trans_lt hb1.2
    have hReal:(W:ℝ) < ((2 ^ (ijk.1 + 1):ℕ):ℝ):= by
      exact_mod_cast hNat
    norm_num [pow_succ] at hReal ⊢
    linarith
  have hside2:(W:ℝ) / 2 ≤ (2 ^ ijk.2.1:ℝ):= by
    have hNat:W < 2 ^ (ijk.2.1 + 1):= hWp2.trans_lt hb2.2
    have hReal:(W:ℝ) < ((2 ^ (ijk.2.1 + 1):ℕ):ℝ):= by
      exact_mod_cast hNat
    norm_num [pow_succ] at hReal ⊢
    linarith
  have hside3:(W:ℝ) / 2 ≤ (2 ^ ijk.2.2:ℝ):= by
    have hNat:W < 2 ^ (ijk.2.2 + 1):= hWp3.trans_lt hb3.2
    have hReal:(W:ℝ) < ((2 ^ (ijk.2.2 + 1):ℕ):ℝ):= by
      exact_mod_cast hNat
    norm_num [pow_succ] at hReal ⊢
    linarith
  constructor
  · rw [Nat.cast_min,Nat.cast_min,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_pow]
    exact le_min hside1 (le_min hside2 hside3)
  · have hvolumeProduct:
        2 ^ ijk.1 * (2 ^ ijk.2.1 * 2 ^ ijk.2.2) ≤
          p.1 * (p.2.1 * p.2.2):=
      Nat.mul_le_mul hb1.1 (Nat.mul_le_mul hb2.1 hb3.1)
    have hvolumeTriple:
        2 ^ ijk.1 * (2 ^ ijk.2.1 * 2 ^ ijk.2.2) ≤
          av p:= by
      simpa [av,Nat.mul_assoc] using hvolumeProduct
    have hproductN:av p ≤ n:= by
      have hproductA:= dj
        n Y Z W A p hpLarge
      exact (mem_positiveIcc.mp (hA.1 hproductA)).2
    have hvolumeN:
        (2 ^ ijk.1 * 2 ^ ijk.2.1) * 2 ^ ijk.2.2 ≤ n:= by
      simpa [Nat.mul_assoc] using hvolumeTriple.trans hproductN
    exact_mod_cast hvolumeN
theorem jg
    {n Y Z W:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    (hW:2 ≤ W) (hWZ:W ≤ Z) (hZY:Z ≤ Y)
    {ijk:ℕ × ℕ × ℕ}
    (hijk:ijk ∈
      aN n (az n Y Z W A)):
    ((a0 n
        (az n Y Z W A) ijk).card:ℝ) ≤
      (4 * (n:ℝ)) /
        Tripartite.realFourthRoot ((W:ℝ) / 2):= by
  have hbox:= jP hA
    (Y:= Y) (Z:= Z) (W:= W) (ijk:= ijk)
  have hscale:= jQ hA hWZ hZY hijk
  have hhalf:(1:ℝ) ≤ (W:ℝ) / 2:= by
    have hWReal:(2:ℝ) ≤ (W:ℝ):= by exact_mod_cast hW
    linarith
  have hrootPos:0 < Tripartite.realFourthRoot ((W:ℝ) / 2):=
    Tripartite.realFourthRoot_pos_of_one_le hhalf
  have hrootMono:
      Tripartite.realFourthRoot ((W:ℝ) / 2) ≤
        Tripartite.realFourthRoot
          (Nat.min (2 ^ ijk.1)
            (Nat.min (2 ^ ijk.2.1) (2 ^ ijk.2.2)):ℝ):=
    Tripartite.realFourthRoot_mono hscale.1
  have hnumerator:
      4 * (2 ^ ijk.1:ℝ) * (2 ^ ijk.2.1:ℝ) *
          (2 ^ ijk.2.2:ℝ) ≤ 4 * (n:ℝ):= by
    linarith
  exact hbox.trans
    (div_le_div₀ (by positivity) hnumerator hrootPos hrootMono)
theorem fG
    {n Y Z W:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    (hW:2 ≤ W) (hWZ:W ≤ Z) (hZY:Z ≤ Y):
    ((aB n Y Z W A).card:ℝ) ≤
      (((Nat.log 2 n + 1) ^ 3:ℕ):ℝ) *
        ((4 * (n:ℝ)) /
          Tripartite.realFourthRoot ((W:ℝ) / 2)):= by
  let H:= az n Y Z W A
  let I:= aN n H
  let P:= a0 n H
  let C:ℝ:=
    (4 * (n:ℝ)) / Tripartite.realFourthRoot ((W:ℝ) / 2)
  have huniform:∀ ijk ∈ I,((P ijk).card:ℝ) ≤ C:= by
    intro ijk hijk
    exact jg hA hW hWZ hZY hijk
  have hunion:= BoxPruning.card_biUnion_le_card_mul_of_uniform
    I P C huniform
  have hcover:I.biUnion P = H:= by
    simpa [I,P,H] using
      (fg
        (cH hA))
  rw [hcover] at hunion
  have hcardNat:I.card ≤ (Nat.log 2 n + 1) ^ 3:= by
    simpa [I,H] using
      ey n
        (az n Y Z W A)
  have hcard:(I.card:ℝ) ≤
      (((Nat.log 2 n + 1) ^ 3:ℕ):ℝ):= by
    exact_mod_cast hcardNat
  have hC:0 ≤ C:= by
    dsimp [C]
    exact div_nonneg (by positivity)
      (Tripartite.realFourthRoot_nonneg _)
  rw [← card_anyLargeMultiplierTriples n Y Z W A]
  calc
    ((az n Y Z W A).card:ℝ) ≤
        (I.card:ℝ) * C:= by simpa [H] using hunion
    _ ≤ (((Nat.log 2 n + 1) ^ 3:ℕ):ℝ) * C:=
      mul_le_mul_of_nonneg_right hcard hC
    _ = (((Nat.log 2 n + 1) ^ 3:ℕ):ℝ) *
        ((4 * (n:ℝ)) /
          Tripartite.realFourthRoot ((W:ℝ) / 2)):= rfl
end LargeMultiplierPruning
end Erdos796
namespace Erdos796
open Filter Topology
open scoped BigOperators Nat.Prime
noncomputable def aQ (n:ℕ):ℝ:=
  ∑ p ∈ Nat.primesLE n,(p:ℝ)⁻¹
def gE (M:ℝ):Prop:=
  Tendsto
    (fun n:ℕ => aQ n - Real.log (Real.log n))
    atTop (nhds M)
def ft (M:ℝ):Prop:=
  Tendsto
    (fun n:ℕ =>
      ((a6 n:ℝ) - leadingTerm n) / ac n)
    atTop (nhds M)
def aL:Prop:=
  Tendsto
    (fun n:ℕ => (Nat.primeCounting n:ℝ) / ac n)
    atTop (nhds 1)
def bi (n:ℕ):ℕ:=
  Nat.primeCounting n.sqrt * (Nat.primeCounting n.sqrt + 1) / 2
noncomputable def cn (n:ℕ):ℝ:=
  ((Nat.primeCounting n:ℝ) -
      (Nat.primeCounting n.sqrt:ℝ) -
      (bi n:ℝ)) /
    ac n
def dR:Prop:=
  Tendsto
    (fun n:ℕ =>
      (Nat.primeCounting n.sqrt:ℝ) / ac n)
    atTop (nhds 0)
def cW:Prop:=
  Tendsto
    (fun n:ℕ => (bi n:ℝ) / ac n)
    atTop (nhds 0)
theorem nM (n:ℕ):
    Nat.primeCounting n.sqrt ≤ Nat.primeCounting n:=
  Nat.monotone_primeCounting (Nat.sqrt_le_self n)
theorem kU (n:ℕ):
    bi n ≤ a6 n:= by
  have hcard:
      a6 n =
        (b6 n).card + (cM n).card:= by
    rw [a6,fA,
      Finset.card_union_of_disjoint (fN n)]
  rw [lH] at hcard
  simpa [bi] using
    (show Nat.primeCounting n.sqrt * (Nat.primeCounting n.sqrt + 1) / 2 ≤
        a6 n by omega)
theorem gN (n:ℕ):
    ((eF n:ℝ) - leadingTerm n) / ac n =
      ((a6 n:ℝ) - leadingTerm n) / ac n +
        cn n:= by
  have hbase:
      eF n =
        (Nat.primeCounting n - Nat.primeCounting n.sqrt) +
          (a6 n - bi n):= by
    simpa [bi] using nJ n
  rw [hbase,Nat.cast_add,
    Nat.cast_sub (nM n),
    Nat.cast_sub (kU n)]
  unfold cn
  ring
theorem jo:Tendsto Nat.sqrt atTop atTop:= by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (b * b)] with n hn
  exact Nat.le_sqrt.mpr hn
theorem b8:
    Tendsto (fun n:ℕ => (n.sqrt:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp jo
theorem ca:
    ∀ᶠ n:ℕ in atTop,
      Real.log (n:ℝ) ≤ 3 * Real.log (n.sqrt:ℝ):= by
  filter_upwards [eventually_ge_atTop 9] with n hn
  have hsqrt:3 ≤ n.sqrt:= by
    rw [Nat.le_sqrt]
    omega
  have hnlt:n < (n.sqrt + 1) * (n.sqrt + 1):= Nat.lt_succ_sqrt n
  have hcube:(n.sqrt + 1) * (n.sqrt + 1) ≤ n.sqrt ^ 3:= by
    nlinarith
  have hnle:(n:ℝ) ≤ (n.sqrt:ℝ) ^ 3:= by
    exact_mod_cast hnlt.le.trans hcube
  calc
    Real.log (n:ℝ) ≤ Real.log ((n.sqrt:ℝ) ^ 3):=
      Real.log_le_log (by positivity) hnle
    _ = 3 * Real.log (n.sqrt:ℝ):= by
      rw [Real.log_pow]
      norm_num
theorem oC:
    Tendsto
      (fun n:ℕ =>
        (((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ)) /
          ac n))
      atTop (nhds 0):= by
  have hupper:Tendsto (fun n:ℕ => (3:ℝ) / (n.sqrt:ℝ))
      atTop (nhds 0):=
    tendsto_const_nhds.div_atTop b8
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 9] with n hn
    have hsqrt:3 ≤ n.sqrt:= by
      rw [Nat.le_sqrt]
      omega
    have hlogn:0 ≤ Real.log (n:ℝ):= Real.log_nonneg (by norm_num;omega)
    have hlogsqrt:0 < Real.log (n.sqrt:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n.sqrt by omega))
    simp only [ac]
    positivity
  · filter_upwards [eventually_ge_atTop 9,
      ca] with n hn hlog
    have hsqrt:3 ≤ n.sqrt:= by
      rw [Nat.le_sqrt]
      omega
    have hxpos:0 < (n.sqrt:ℝ):= by positivity
    have hnpos:0 < (n:ℝ):= by positivity
    have hlogsqrt:0 < Real.log (n.sqrt:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n.sqrt by omega))
    have hsquare:(n.sqrt:ℝ) * (n.sqrt:ℝ) ≤ (n:ℝ):= by
      exact_mod_cast Nat.sqrt_le n
    unfold ac
    calc
      ((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ)) /
          ((n:ℝ) / Real.log n) =
          (n.sqrt:ℝ) * Real.log n /
            ((n:ℝ) * Real.log (n.sqrt:ℝ)):= by field
      _ ≤ (n.sqrt:ℝ) *
          (3 * Real.log (n.sqrt:ℝ)) /
            ((n:ℝ) * Real.log (n.sqrt:ℝ)):= by gcongr
      _ = 3 * (n.sqrt:ℝ) / (n:ℝ):= by field
      _ ≤ 3 / (n.sqrt:ℝ):= by
        rw [div_le_div_iff₀ hnpos hxpos]
        nlinarith
  · exact hupper
theorem kR:
    Tendsto
      (fun n:ℕ =>
        (((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ)) ^ 2 /
          ac n))
      atTop (nhds 0):= by
  have hlogtop:Tendsto (fun n:ℕ => Real.log (n.sqrt:ℝ))
      atTop atTop:= Real.tendsto_log_atTop.comp b8
  have hupper:Tendsto
      (fun n:ℕ => (3:ℝ) / Real.log (n.sqrt:ℝ))
      atTop (nhds 0):= tendsto_const_nhds.div_atTop hlogtop
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 9] with n hn
    have hsqrt:3 ≤ n.sqrt:= by
      rw [Nat.le_sqrt]
      omega
    have hlogsqrt:0 < Real.log (n.sqrt:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n.sqrt by omega))
    have hlogn:0 ≤ Real.log (n:ℝ):= Real.log_nonneg (by norm_num;omega)
    simp only [ac]
    positivity
  · filter_upwards [eventually_ge_atTop 9,
      ca] with n hn hlog
    have hsqrt:3 ≤ n.sqrt:= by
      rw [Nat.le_sqrt]
      omega
    have hxpos:0 < (n.sqrt:ℝ):= by positivity
    have hnpos:0 < (n:ℝ):= by positivity
    have hlogsqrt:0 < Real.log (n.sqrt:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n.sqrt by omega))
    have hsquare:(n.sqrt:ℝ) ^ 2 ≤ (n:ℝ):= by
      simpa [pow_two] using (show
        (n.sqrt:ℝ) * (n.sqrt:ℝ) ≤ (n:ℝ) by
          exact_mod_cast Nat.sqrt_le n)
    unfold ac
    calc
      (((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ)) ^ 2) /
          ((n:ℝ) / Real.log n) =
          (n.sqrt:ℝ) ^ 2 * Real.log n /
            ((n:ℝ) * Real.log (n.sqrt:ℝ) ^ 2):= by field
      _ ≤ (n.sqrt:ℝ) ^ 2 *
          (3 * Real.log (n.sqrt:ℝ)) /
            ((n:ℝ) * Real.log (n.sqrt:ℝ) ^ 2):= by gcongr
      _ = 3 * (n.sqrt:ℝ) ^ 2 /
          ((n:ℝ) * Real.log (n.sqrt:ℝ)):= by field
      _ ≤ 3 / Real.log (n.sqrt:ℝ):= by
        rw [div_le_div_iff₀ (mul_pos hnpos hlogsqrt) hlogsqrt]
        nlinarith
  · exact hupper
theorem gm:
    ∀ᶠ n:ℕ in atTop,
      (Nat.primeCounting n.sqrt:ℝ) ≤
        (Real.log 4 + 1) * (n.sqrt:ℝ) /
          Real.log (n.sqrt:ℝ):= by
  have h:= b8.eventually
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  filter_upwards [h] with n hn
  simpa using hn
theorem jr:dR:= by
  let C:ℝ:= Real.log 4 + 1
  have hC:0 ≤ C:= by
    dsimp [C]
    positivity
  have hupper:Tendsto
      (fun n:ℕ => C *
        ((((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ)) /
          ac n)))
      atTop (nhds 0):= by
    simpa using oC.const_mul C
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 9] with n hn
    have hlogn:0 < Real.log (n:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hscale:0 < ac n:= by
      simp only [ac]
      positivity
    positivity
  · filter_upwards [eventually_ge_atTop 9,
      gm] with n hn hcheb
    have hlogn:0 < Real.log (n:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hscale:0 < ac n:= by
      simp only [ac]
      positivity
    change (Nat.primeCounting n.sqrt:ℝ) / ac n ≤
      C * (((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ)) /
        ac n)
    calc
      (Nat.primeCounting n.sqrt:ℝ) / ac n ≤
          (C * ((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ))) /
            ac n:= by
        apply div_le_div_of_nonneg_right
        · have hlogsqrt:Real.log (n.sqrt:ℝ) ≠ 0:= by
            have hsqrt:3 ≤ n.sqrt:= by
              rw [Nat.le_sqrt]
              omega
            have:1 < (n.sqrt:ℝ):= by
              exact_mod_cast (show 1 < n.sqrt by omega)
            exact (Real.log_pos this).ne'
          simpa [C,div_eq_mul_inv,mul_assoc] using hcheb
        · exact hscale.le
      _ = C * (((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ)) /
          ac n):= by ring
  · exact hupper
theorem vr {r:ℕ} (hr:0 < r):
    r * (r + 1) / 2 ≤ r ^ 2:= by
  have hnum:r * (r + 1) ≤ (r ^ 2) * 2:= by
    nlinarith
  have hdiv:= Nat.div_mul_le_self (r * (r + 1)) 2
  have htwice:(r * (r + 1) / 2) * 2 ≤ (r ^ 2) * 2:=
    hdiv.trans hnum
  omega
theorem gI:
    cW:= by
  let C:ℝ:= Real.log 4 + 1
  have hC:0 ≤ C:= by
    dsimp [C]
    positivity
  have hupper:Tendsto
      (fun n:ℕ => C ^ 2 *
        ((((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ)) ^ 2 /
          ac n)))
      atTop (nhds 0):= by
    simpa using kR.const_mul (C ^ 2)
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 9] with n hn
    have hscale:0 < ac n:= by
      simp only [ac]
      have hlogn:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    positivity
  · filter_upwards [eventually_ge_atTop 9,
      gm] with n hn hcheb
    have hsqrt:3 ≤ n.sqrt:= by
      rw [Nat.le_sqrt]
      omega
    have hscale:0 < ac n:= by
      simp only [ac]
      have hlogn:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    have hprimeTwo:(2:ℕ).Prime:= Nat.prime_two
    have htwoMem:2 ∈ Nat.primesLE n.sqrt:=
      Nat.mem_primesLE.mpr ⟨by omega,hprimeTwo⟩
    have hrpos:0 < Nat.primeCounting n.sqrt:= by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_pos.mpr ⟨2,htwoMem⟩
    have htriangle:
        (bi n:ℝ) ≤
          (Nat.primeCounting n.sqrt:ℝ) ^ 2:= by
      exact_mod_cast vr hrpos
    have hrootpos:0 ≤
        (n.sqrt:ℝ) / Real.log (n.sqrt:ℝ):= by
      have hlogsqrt:0 < Real.log (n.sqrt:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n.sqrt by omega))
      positivity
    have hprime_nonneg:0 ≤ (Nat.primeCounting n.sqrt:ℝ):= by positivity
    have hcheb':(Nat.primeCounting n.sqrt:ℝ) ≤
        C * ((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ)):= by
      simpa [C,div_eq_mul_inv,mul_assoc] using hcheb
    have hsquare:(Nat.primeCounting n.sqrt:ℝ) ^ 2 ≤
        (C * ((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ))) ^ 2:= by
      nlinarith
    change (bi n:ℝ) / ac n ≤
      C ^ 2 *
        ((((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ)) ^ 2 /
          ac n))
    calc
      (bi n:ℝ) / ac n ≤
          (Nat.primeCounting n.sqrt:ℝ) ^ 2 / ac n:= by
        exact div_le_div_of_nonneg_right htriangle hscale.le
      _ ≤ (C * ((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ))) ^ 2 /
          ac n:= by
        exact div_le_div_of_nonneg_right hsquare hscale.le
      _ = C ^ 2 *
          ((((n.sqrt:ℝ) / Real.log (n.sqrt:ℝ)) ^ 2 /
            ac n)):= by ring
  · exact hupper
theorem oQ (n:ℕ):
    cn n =
      (Nat.primeCounting n:ℝ) / ac n -
      (Nat.primeCounting n.sqrt:ℝ) / ac n -
      (bi n:ℝ) / ac n:= by
  unfold cn
  ring
theorem kd
    (hPNT:aL)
    (hRootPrime:dR)
    (hRootPairs:cW):
    Tendsto cn atTop (nhds 1):= by
  have h:= hPNT.sub hRootPrime |>.sub hRootPairs
  simpa only [sub_zero] using
    h.congr' (Eventually.of_forall fun n =>
      (oQ n).symm)
theorem eY (M:ℝ)
    (hSemiprime:ft M)
    (hPNT:aL)
    (hRootPrime:dR)
    (hRootPairs:cW):
    eH M:= by
  have hsum:= hSemiprime.add
    (kd hPNT hRootPrime hRootPairs)
  have hsum':Tendsto
      (fun n:ℕ =>
        ((a6 n:ℝ) - leadingTerm n) / ac n +
          cn n)
      atTop (nhds (1 + M)):= by
    simpa [add_comm] using hsum
  exact hsum'.congr' <| Eventually.of_forall fun n =>
    (gN n).symm
theorem jO (M:ℝ)
    (hSemiprime:ft M)
    (hPNT:aL):
    eH M:=
  eY M hSemiprime hPNT
    jr gI
end Erdos796
namespace Erdos796
open Filter Topology
namespace PruningScales
def aq (n:ℕ):ℕ:= Nat.log 2 n + 1
def W (n:ℕ):ℕ:= aq n ^ 20
def Z (n:ℕ):ℕ:= aq n ^ 96
def Y (n:ℕ):ℕ:= aq n ^ 112
def R (n:ℕ):ℕ:= aq n ^ 448
theorem tJ (n:ℕ):R n = Y n ^ 4:= by
  simp [R,Y,← pow_mul]
theorem iK:Tendsto aq atTop atTop:= by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (2 ^ b)] with n hn
  have hlog:b ≤ Nat.log 2 n:=
    Nat.le_log_of_pow_le (by norm_num) hn
  exact hlog.trans (Nat.le_succ _)
noncomputable def aJ:ℝ:= (Real.log 2)⁻¹ + 1
theorem i3:0 ≤ aJ:= by
  unfold aJ
  positivity
theorem dm:
    ∀ᶠ n:ℕ in atTop,(1:ℝ) ≤ Real.log (n:ℝ):= by
  have hlog:Tendsto (fun n:ℕ => Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact hlog.eventually (eventually_ge_atTop 1)
theorem fv:
    ∀ᶠ n:ℕ in atTop,
      (aq n:ℝ) ≤
        aJ * Real.log (n:ℝ):= by
  filter_upwards [dm] with n hlog
  have hnatlog:(Nat.log 2 n:ℝ) ≤ Real.logb 2 n:=
    Real.natLog_le_logb n 2
  rw [aq,Nat.cast_add,Nat.cast_one]
  calc
    (Nat.log 2 n:ℝ) + 1 ≤ Real.logb 2 n + 1:=
      by linarith
    _ = Real.log (n:ℝ) * (Real.log 2)⁻¹ + 1:= by
      rw [Real.logb,div_eq_mul_inv]
    _ ≤ Real.log (n:ℝ) * (Real.log 2)⁻¹ +
        Real.log (n:ℝ):= by linarith
    _ = aJ * Real.log (n:ℝ):= by
      unfold aJ
      ring
theorem f5 (k:ℕ):
    Tendsto (fun n:ℕ => (aq n:ℝ) ^ k / (n:ℝ))
      atTop (nhds 0):= by
  have hbase:Tendsto
      (fun n:ℕ => Real.log (n:ℝ) ^ k / (n:ℝ))
      atTop (nhds 0):= by
    have h:= (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    exact h.congr fun n => by simp
  have hupper:Tendsto
      (fun n:ℕ => aJ ^ k *
        (Real.log (n:ℝ) ^ k / (n:ℝ)))
      atTop (nhds 0):= by
    simpa using hbase.const_mul (aJ ^ k)
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 1] with n hn
    positivity
  · filter_upwards [eventually_ge_atTop 1,dm,
      fv] with n hn hlogOne hLlog
    have hL:(0:ℝ) ≤ (aq n:ℝ):= by positivity
    have hlog:(0:ℝ) ≤ Real.log (n:ℝ):= by linarith
    have hp:(aq n:ℝ) ^ k ≤
        (aJ * Real.log (n:ℝ)) ^ k:= by
      exact pow_le_pow_left₀ hL hLlog k
    have hnpos:(0:ℝ) < (n:ℝ):= by positivity
    calc
      (aq n:ℝ) ^ k / (n:ℝ) ≤
          (aJ * Real.log (n:ℝ)) ^ k /
            (n:ℝ):=
        (div_le_div_iff_of_pos_right hnpos).mpr hp
      _ = aJ ^ k *
          (Real.log (n:ℝ) ^ k / (n:ℝ)):= by
        rw [mul_pow]
        ring
  · exact hupper
theorem bA (k:ℕ):
    Tendsto
      (fun n:ℕ => (aq n:ℝ) ^ k / ac n)
      atTop (nhds 0):= by
  have hbase:Tendsto
      (fun n:ℕ => Real.log (n:ℝ) ^ (k + 1) / (n:ℝ))
      atTop (nhds 0):= by
    have h:=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (k + 1) one_ne_zero).comp
        tendsto_natCast_atTop_atTop
    exact h.congr fun n => by simp
  have hupper:Tendsto
      (fun n:ℕ => aJ ^ k *
        (Real.log (n:ℝ) ^ (k + 1) / (n:ℝ)))
      atTop (nhds 0):= by
    simpa using hbase.const_mul (aJ ^ k)
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 1,
      dm] with n hn hlogOne
    have hnpos:(0:ℝ) < (n:ℝ):= by positivity
    have hlog:(0:ℝ) < Real.log (n:ℝ):= by linarith
    simp only [ac]
    positivity
  · filter_upwards [eventually_ge_atTop 1,dm,
      fv] with n hn hlogOne hLlog
    have hL:(0:ℝ) ≤ (aq n:ℝ):= by positivity
    have hlog:(0:ℝ) < Real.log (n:ℝ):= by linarith
    have hp:(aq n:ℝ) ^ k ≤
        (aJ * Real.log (n:ℝ)) ^ k:= by
      exact pow_le_pow_left₀ hL hLlog k
    have hnpos:(0:ℝ) < (n:ℝ):= by positivity
    unfold ac
    calc
      (aq n:ℝ) ^ k / ((n:ℝ) / Real.log (n:ℝ)) =
          (aq n:ℝ) ^ k * Real.log (n:ℝ) /
            (n:ℝ):= by field_simp
      _ ≤ (aJ * Real.log (n:ℝ)) ^ k *
          Real.log (n:ℝ) / (n:ℝ):= by
        exact (div_le_div_iff_of_pos_right hnpos).mpr
          (mul_le_mul_of_nonneg_right hp hlog.le)
      _ = aJ ^ k *
          (Real.log (n:ℝ) ^ (k + 1) / (n:ℝ)):= by
        rw [mul_pow,pow_succ]
        ring
  · exact hupper
theorem bs (k:ℕ):
    Tendsto
      (fun n:ℕ =>
        ((aq n:ℝ) ^ k * (n.sqrt:ℝ)) / ac n)
      atTop (nhds 0):= by
  have hbase:Tendsto
      (fun n:ℕ =>
        Real.log (n.sqrt:ℝ) ^ (k + 1) / (n.sqrt:ℝ))
      atTop (nhds 0):= by
    have h:=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (k + 1) one_ne_zero).comp
        b8
    exact h.congr fun n => by simp
  let C:ℝ:= aJ ^ k * 3 ^ (k + 1)
  have hC:0 ≤ C:= by
    dsimp [C]
    exact mul_nonneg (pow_nonneg i3 k)
      (pow_nonneg (by norm_num) (k + 1))
  have hupper:Tendsto
      (fun n:ℕ => C *
        (Real.log (n.sqrt:ℝ) ^ (k + 1) / (n.sqrt:ℝ)))
      atTop (nhds 0):= by
    simpa using hbase.const_mul C
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 9] with n hn
    have hlog:0 ≤ Real.log (n:ℝ):=
      Real.log_nonneg (by norm_num;omega)
    simp only [ac]
    positivity
  · filter_upwards [eventually_ge_atTop 9,
      fv,
      ca] with n hn hLlog hlogsqrt
    let x:ℝ:= n.sqrt
    let ell:ℝ:= Real.log (n:ℝ)
    let ellS:ℝ:= Real.log (n.sqrt:ℝ)
    have hnpos:(0:ℝ) < (n:ℝ):= by positivity
    have hxpos:0 < x:= by
      dsimp [x]
      positivity
    have hellpos:0 < ell:= by
      dsimp [ell]
      exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hellSpos:0 < ellS:= by
      dsimp [ellS]
      exact Real.log_pos (by
        exact_mod_cast (show 1 < n.sqrt by
          have hsqrt:3 ≤ n.sqrt:= by
            rw [Nat.le_sqrt]
            omega
          omega))
    have hxsq:x * x ≤ (n:ℝ):= by
      dsimp [x]
      exact_mod_cast Nat.sqrt_le n
    have hxdiv:x / (n:ℝ) ≤ 1 / x:= by
      rw [div_le_div_iff₀ hnpos hxpos]
      nlinarith
    have hLpow:(aq n:ℝ) ^ k ≤
        (aJ * ell) ^ k:= by
      exact pow_le_pow_left₀ (by positivity) (by simpa [ell] using hLlog) k
    have hellpow:ell ^ (k + 1) ≤ (3 * ellS) ^ (k + 1):= by
      exact pow_le_pow_left₀ hellpos.le
        (by simpa [ell,ellS] using hlogsqrt) (k + 1)
    unfold ac
    change ((aq n:ℝ) ^ k * x) / ((n:ℝ) / ell) ≤
      C * (ellS ^ (k + 1) / x)
    calc
      ((aq n:ℝ) ^ k * x) / ((n:ℝ) / ell) =
          ((aq n:ℝ) ^ k * ell) * (x / (n:ℝ)):= by
        field_simp
      _ ≤ ((aq n:ℝ) ^ k * ell) * (1 / x):= by
        exact mul_le_mul_of_nonneg_left hxdiv
          (mul_nonneg (by positivity) hellpos.le)
      _ ≤ ((aJ * ell) ^ k * ell) * (1 / x):= by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hLpow hellpos.le) (by positivity)
      _ = (aJ ^ k * ell ^ (k + 1)) / x:= by
        rw [mul_pow,pow_succ]
        field_simp
      _ ≤ (aJ ^ k * (3 * ellS) ^ (k + 1)) / x:= by
        apply (div_le_div_iff_of_pos_right hxpos).mpr
        exact mul_le_mul_of_nonneg_left hellpow
          (pow_nonneg i3 k)
      _ = C * (ellS ^ (k + 1) / x):= by
        dsimp [C]
        rw [mul_pow]
        ring
  · exact hupper
theorem fa {n:ℕ} (hn:0 < n):
    Real.log (n:ℝ) ≤ (aq n:ℝ):= by
  have hnlt:n < 2 ^ aq n:= by
    simpa [aq] using
      (Nat.lt_pow_succ_log_self (b:= 2) (by norm_num) n)
  have hcast:(n:ℝ) < ((2 ^ aq n:ℕ):ℝ):= by
    exact_mod_cast hnlt
  have hloglt:= Real.log_lt_log (by positivity) hcast
  have hlogpow:Real.log (((2 ^ aq n:ℕ):ℝ)) =
      (aq n:ℝ) * Real.log 2:= by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  rw [hlogpow] at hloglt
  have hlogTwo:Real.log 2 ≤ (1:ℝ):= by
    have:= Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at this ⊢
    exact this
  calc
    Real.log (n:ℝ) ≤ (aq n:ℝ) * Real.log 2:= hloglt.le
    _ ≤ (aq n:ℝ) * 1:=
      mul_le_mul_of_nonneg_left hlogTwo (Nat.cast_nonneg _)
    _ = (aq n:ℝ):= by ring
theorem jG:
    Tendsto
      (fun n:ℕ => Real.log (n:ℝ) / (aq n:ℝ) ^ 7)
      atTop (nhds 0):= by
  have hLtop:Tendsto (fun n:ℕ => (aq n:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp iK
  have hinv:Tendsto (fun n:ℕ => (1:ℝ) / (aq n:ℝ))
      atTop (nhds 0):= tendsto_const_nhds.div_atTop hLtop
  have hupper:Tendsto
      (fun n:ℕ => (1:ℝ) / (aq n:ℝ) ^ 6)
      atTop (nhds 0):= by
    have hpow:= hinv.pow 6
    have heq:
        (fun n:ℕ => ((1:ℝ) / (aq n:ℝ)) ^ 6) =ᶠ[atTop]
          (fun n:ℕ => (1:ℝ) / (aq n:ℝ) ^ 6):= by
      apply Eventually.of_forall
      intro n
      change ((1:ℝ) / (aq n:ℝ)) ^ 6 =
        (1:ℝ) / (aq n:ℝ) ^ 6
      rw [div_pow]
      norm_num
    have ht:= hpow.congr' heq
    simpa using ht
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog:0 ≤ Real.log (n:ℝ):=
      Real.log_nonneg (by exact_mod_cast hn)
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hLpos:(0:ℝ) < (aq n:ℝ):= by
      exact_mod_cast (show 0 < aq n by simp [aq])
    have hlogL:Real.log (n:ℝ) ≤ (aq n:ℝ):=
      fa (by omega)
    apply (div_le_iff₀ (pow_pos hLpos 7)).mpr
    calc
      Real.log (n:ℝ) ≤ (aq n:ℝ):= hlogL
      _ = ((1:ℝ) / (aq n:ℝ) ^ 6) *
          (aq n:ℝ) ^ 7:= by
        field_simp
theorem zQ (n:ℕ):
    Real.sqrt (Z n:ℝ) = (aq n:ℝ) ^ 48:= by
  have hnonneg:0 ≤ (aq n:ℝ) ^ 48:= by positivity
  have hpow:((Z n:ℕ):ℝ) = ((aq n:ℝ) ^ 48) ^ 2:= by
    rw [Z,Nat.cast_pow,← pow_mul]
  rw [hpow,Real.sqrt_sq_eq_abs,abs_of_nonneg hnonneg]
theorem ni:
    ∀ᶠ n:ℕ in atTop,
      1 < W n ∧ W n < Z n ∧ Z n < Y n ∧ Y n < R n:= by
  filter_upwards [iK.eventually
      (eventually_ge_atTop 2)] with n hn
  have hbase:1 < aq n:= hn
  have h20_96:20 < 96:= by omega
  have h96_112:96 < 112:= by omega
  have hY:1 < Y n:= by
    exact one_lt_pow₀ hbase (by norm_num)
  constructor
  · exact one_lt_pow₀ hbase (by norm_num)
  constructor
  · exact Nat.pow_lt_pow_right hbase h20_96
  constructor
  · exact Nat.pow_lt_pow_right hbase h96_112
  · rw [tJ]
    simpa only [pow_one] using
      Nat.pow_lt_pow_right hY (by norm_num:1 < 4)
theorem ut:
    ∀ᶠ n:ℕ in atTop,R n ≤ n.sqrt:= by
  have hratio:= f5 896
  have hlt:∀ᶠ n:ℕ in atTop,
      (aq n:ℝ) ^ 896 / (n:ℝ) < 1:=
    hratio.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 1))
  filter_upwards [eventually_ge_atTop 1,hlt] with n hn hratioOne
  have hnpos:(0:ℝ) < (n:ℝ):= by positivity
  have hpowReal:(aq n:ℝ) ^ 896 < (n:ℝ):= by
    exact (div_lt_one hnpos).mp hratioOne
  have hpowNat:aq n ^ 896 ≤ n:= by
    exact_mod_cast hpowReal.le
  rw [Nat.le_sqrt]
  have hRR:R n * R n = aq n ^ 896:= by
    rw [R,← pow_add]
  rwa [hRR]
theorem lv:
    ∀ᶠ n:ℕ in atTop,
      2 ≤ Z n ∧ Z n ≤ Y n ∧ R n = Y n ^ 4 ∧
        R n ≤ n.sqrt ∧ W n ≤ Z n:= by
  filter_upwards [ni,ut] with n hord hR
  exact ⟨by omega,hord.2.2.1.le,tJ n,hR,hord.2.1.le⟩
end PruningScales
end Erdos796
namespace Erdos796
open Filter Topology
namespace ElementaryPruningErrors
open PruningScales
theorem xs (n:ℕ):
    ((Y n ^ 6:ℕ):ℝ) = (aq n:ℝ) ^ 672:= by
  rw [Y,Nat.cast_pow,Nat.cast_pow,← pow_mul]
theorem w3 (n:ℕ):
    ((R n ^ 4:ℕ):ℝ) = (aq n:ℝ) ^ 1792:= by
  rw [R,Nat.cast_pow,Nat.cast_pow,← pow_mul]
theorem w2 (n:ℕ):
    ((Y n ^ 4:ℕ):ℝ) = (aq n:ℝ) ^ 448:= by
  rw [Y,Nat.cast_pow,Nat.cast_pow,← pow_mul]
theorem q1 (n:ℕ):
    ((W n ^ 2:ℕ):ℝ) = (aq n:ℝ) ^ 40:= by
  rw [W,Nat.cast_pow,Nat.cast_pow,← pow_mul]
theorem Y_pow_six_negligible:
    Tendsto (fun n:ℕ => ((Y n ^ 6:ℕ):ℝ) / ac n)
      atTop (nhds 0):= by
  exact (bA 672).congr'
    (Eventually.of_forall fun n => by
      exact congrArg (fun x:ℝ => x / ac n)
        (xs n).symm)
theorem R_pow_four_negligible:
    Tendsto (fun n:ℕ => ((R n ^ 4:ℕ):ℝ) / ac n)
      atTop (nhds 0):= by
  exact (bA 1792).congr'
    (Eventually.of_forall fun n => by
      exact congrArg (fun x:ℝ => x / ac n)
        (w3 n).symm)
theorem qn (n:ℕ):
    Nat.primeCounting n.sqrt ≤ n.sqrt:= by
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact (Finset.card_le_card (show Nat.primesLE n.sqrt ⊆
      ah n.sqrt by
    intro p hp
    have hp':= Nat.mem_primesLE.mp hp
    exact mem_positiveIcc.mpr ⟨hp'.2.one_le,hp'.1⟩)).trans_eq (by
      simp [ah])
theorem primeCounting_sqrt_mul_Y_pow_four_negligible:
    Tendsto
      (fun n:ℕ =>
        ((Nat.primeCounting n.sqrt * Y n ^ 4:ℕ):ℝ) /
          ac n)
      atTop (nhds 0):= by
  have hupper:= bs 448
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    exact div_nonneg (Nat.cast_nonneg _) hscale.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    apply (div_le_div_iff_of_pos_right hscale).mpr
    have hp:(Nat.primeCounting n.sqrt:ℝ) ≤ (n.sqrt:ℝ):= by
      exact_mod_cast qn n
    have hnum:((Nat.primeCounting n.sqrt * Y n ^ 4:ℕ):ℝ) =
        (Nat.primeCounting n.sqrt:ℝ) * (aq n:ℝ) ^ 448:= by
      rw [Nat.cast_mul,w2]
    rw [hnum]
    calc
      (Nat.primeCounting n.sqrt:ℝ) * (aq n:ℝ) ^ 448 ≤
          (n.sqrt:ℝ) * (aq n:ℝ) ^ 448:=
        mul_le_mul_of_nonneg_right hp
          (pow_nonneg (Nat.cast_nonneg _) 448)
      _ = (aq n:ℝ) ^ 448 * (n.sqrt:ℝ):= mul_comm _ _
theorem one_div_secondOrder_tendsto_zero:
    Tendsto (fun n:ℕ => (1:ℝ) / ac n)
      atTop (nhds 0):= by
  simpa using bA 0
theorem mI (n:ℕ):
    Nat.primeCounting n.sqrt ^ 2 ≤ 2 * bi n + 1:= by
  let p:= Nat.primeCounting n.sqrt
  have hprod:p ^ 2 ≤ p * (p + 1):= by
    dsimp [p]
    nlinarith
  have hround:p * (p + 1) ≤ 2 * (p * (p + 1) / 2) + 1:= by
    omega
  exact hprod.trans (by simpa [p,bi] using hround)
theorem primeCounting_sqrt_sq_negligible:
    Tendsto
      (fun n:ℕ => ((Nat.primeCounting n.sqrt ^ 2:ℕ):ℝ) /
        ac n)
      atTop (nhds 0):= by
  have htri:Tendsto
      (fun n:ℕ => (2:ℝ) *
        ((bi n:ℝ) / ac n))
      atTop (nhds 0):= by
    simpa using gI.const_mul 2
  have hupper:Tendsto
      (fun n:ℕ =>
        ((2 * bi n + 1:ℕ):ℝ) /
          ac n)
      atTop (nhds 0):= by
    have hsum:= htri.add one_div_secondOrder_tendsto_zero
    have heq:
        (fun n:ℕ =>
          ((2 * bi n + 1:ℕ):ℝ) /
            ac n) =ᶠ[atTop]
        (fun n:ℕ =>
          2 * ((bi n:ℝ) / ac n) +
            1 / ac n):= by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hscale:ac n ≠ 0:= by
        unfold ac
        have hlog:0 < Real.log (n:ℝ):=
          Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        positivity
      push_cast
      field_simp
    have ht:= hsum.congr' heq.symm
    simpa using ht
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    apply (div_le_div_iff_of_pos_right hscale).mpr
    have hcast:((Nat.primeCounting n.sqrt ^ 2:ℕ):ℝ) ≤
        ((2 * bi n + 1:ℕ):ℝ):= by
      exact_mod_cast mI n
    exact hcast
  · exact hupper
end ElementaryPruningErrors
end Erdos796
namespace Erdos796
open Filter Topology
namespace BoxPruningError
open PruningScales
theorem sC {x:ℝ} (hx:0 ≤ x):
    Tripartite.realFourthRoot (x ^ 4) = x:= by
  unfold Tripartite.realFourthRoot
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg x)]
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg hx]
theorem ju {x:ℝ} (hx:0 ≤ x):
    x / 2 ≤ Tripartite.realFourthRoot (x ^ 4 / 2):= by
  have harg:(x / 2) ^ 4 ≤ x ^ 4 / 2:= by
    have hx4:0 ≤ x ^ 4:= pow_nonneg hx 4
    nlinarith [hx4]
  have hmono:= Tripartite.realFourthRoot_mono harg
  rw [sC (div_nonneg hx (by norm_num))] at hmono
  exact hmono
theorem vC (n:ℕ):
    (aq n:ℝ) ^ 5 / 2 ≤
      Tripartite.realFourthRoot ((W n:ℝ) / 2):= by
  let L:ℝ:= aq n
  have h:= ju
    (x:= L ^ 5) (pow_nonneg (Nat.cast_nonneg _) 5)
  have hpow:(L ^ 5) ^ 4 = (W n:ℝ):= by
    dsimp [L]
    rw [W,Nat.cast_pow,← pow_mul]
  rwa [hpow] at h
theorem vB (n:ℕ):
    (aq n:ℝ) ^ 28 / 2 ≤
      Tripartite.realFourthRoot ((Y n:ℝ) / 2):= by
  let L:ℝ:= aq n
  have h:= ju
    (x:= L ^ 28) (pow_nonneg (Nat.cast_nonneg _) 28)
  have hpow:(L ^ 28) ^ 4 = (Y n:ℝ):= by
    dsimp [L]
    rw [Y,Nat.cast_pow,← pow_mul]
  rwa [hpow] at h
noncomputable def badPruningMajorant (n:ℕ):ℝ:=
  (((Nat.log 2 n + 1) ^ 3:ℕ):ℝ) *
    ((4 * (n:ℝ)) /
      Tripartite.realFourthRoot ((Y n:ℝ) / 2))
noncomputable def largeMultiplierMajorant (n:ℕ):ℝ:=
  (((Nat.log 2 n + 1) ^ 3:ℕ):ℝ) *
    ((4 * (n:ℝ)) /
      Tripartite.realFourthRoot ((W n:ℝ) / 2))
noncomputable def badPruningError (n:ℕ):ℕ:=
  Nat.ceil (badPruningMajorant n)
noncomputable def largeMultiplierError (n:ℕ):ℕ:=
  Nat.ceil (largeMultiplierMajorant n)
theorem t6 {n:ℕ} (hn:2 ≤ n):
    badPruningMajorant n ≤
      8 * (n:ℝ) / (aq n:ℝ) ^ 25:= by
  let L:ℝ:= aq n
  have hLpos:0 < L:= by
    dsimp [L]
    exact_mod_cast (show 0 < aq n by simp [aq])
  have hrootLower:L ^ 28 / 2 ≤
      Tripartite.realFourthRoot ((Y n:ℝ) / 2):= by
    change (aq n:ℝ) ^ 28 / 2 ≤
      Tripartite.realFourthRoot ((Y n:ℝ) / 2)
    exact vB n
  have hhalfPos:0 < L ^ 28 / 2:= by positivity
  have hdiv:
      (4 * (n:ℝ)) /
          Tripartite.realFourthRoot ((Y n:ℝ) / 2) ≤
        (4 * (n:ℝ)) / (L ^ 28 / 2):= by
    exact div_le_div₀ (by positivity) le_rfl hhalfPos hrootLower
  have hcast:
      ((((Nat.log 2 n + 1) ^ 3:ℕ):ℝ)) = L ^ 3:= by
    dsimp [L,aq]
    rw [Nat.cast_pow]
  rw [badPruningMajorant,hcast]
  calc
    L ^ 3 *
        ((4 * (n:ℝ)) /
          Tripartite.realFourthRoot ((Y n:ℝ) / 2)) ≤
        L ^ 3 * ((4 * (n:ℝ)) / (L ^ 28 / 2)):=
      mul_le_mul_of_nonneg_left hdiv (pow_nonneg hLpos.le 3)
    _ = 8 * (n:ℝ) / L ^ 25:= by
      field_simp [hLpos.ne']
      ring
theorem qv {n:ℕ} (hn:2 ≤ n):
    largeMultiplierMajorant n ≤
      8 * (n:ℝ) / (aq n:ℝ) ^ 2:= by
  let L:ℝ:= aq n
  have hLpos:0 < L:= by
    dsimp [L]
    exact_mod_cast (show 0 < aq n by simp [aq])
  have hrootLower:L ^ 5 / 2 ≤
      Tripartite.realFourthRoot ((W n:ℝ) / 2):= by
    change (aq n:ℝ) ^ 5 / 2 ≤
      Tripartite.realFourthRoot ((W n:ℝ) / 2)
    exact vC n
  have hhalfPos:0 < L ^ 5 / 2:= by positivity
  have hdiv:
      (4 * (n:ℝ)) /
          Tripartite.realFourthRoot ((W n:ℝ) / 2) ≤
        (4 * (n:ℝ)) / (L ^ 5 / 2):= by
    exact div_le_div₀ (by positivity) le_rfl hhalfPos hrootLower
  have hcast:
      ((((Nat.log 2 n + 1) ^ 3:ℕ):ℝ)) = L ^ 3:= by
    dsimp [L,aq]
    rw [Nat.cast_pow]
  rw [largeMultiplierMajorant,hcast]
  calc
    L ^ 3 *
        ((4 * (n:ℝ)) /
          Tripartite.realFourthRoot ((W n:ℝ) / 2)) ≤
        L ^ 3 * ((4 * (n:ℝ)) / (L ^ 5 / 2)):=
      mul_le_mul_of_nonneg_left hdiv (pow_nonneg hLpos.le 3)
    _ = 8 * (n:ℝ) / L ^ 2:= by
      field_simp [hLpos.ne']
      ring
theorem ip (k:ℕ) (hk:0 < k):
    Tendsto (fun n:ℕ => (1:ℝ) / (aq n:ℝ) ^ k)
      atTop (nhds 0):= by
  have hLtop:Tendsto (fun n:ℕ => (aq n:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp iK
  have hpowTop:Tendsto (fun n:ℕ => (aq n:ℝ) ^ k)
      atTop atTop:= (tendsto_pow_atTop (α:= ℝ) hk.ne').comp hLtop
  exact tendsto_const_nhds.div_atTop hpowTop
theorem oR:
    Tendsto (fun n:ℕ => badPruningMajorant n / ac n)
      atTop (nhds 0):= by
  have hupper:Tendsto
      (fun n:ℕ => 8 * ((1:ℝ) / (aq n:ℝ) ^ 24))
      atTop (nhds 0):= by
    simpa using (ip 24 (by norm_num)).const_mul 8
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    have hmajorNonneg:0 ≤ badPruningMajorant n:= by
      unfold badPruningMajorant
      exact mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (by positivity)
          (Tripartite.realFourthRoot_nonneg _))
    exact div_nonneg hmajorNonneg hscale.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    let L:ℝ:= aq n
    have hLpos:0 < L:= by
      dsimp [L]
      exact_mod_cast (show 0 < aq n by simp [aq])
    have hnpos:(0:ℝ) < (n:ℝ):= by positivity
    have hlog:0 < Real.log (n:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hscale:0 < ac n:= by
      unfold ac
      positivity
    have hmajor:= t6 hn
    have hlogL:Real.log (n:ℝ) ≤ L:= by
      simpa [L] using fa (show 0 < n by omega)
    calc
      badPruningMajorant n / ac n ≤
          (8 * (n:ℝ) / L ^ 25) / ac n:=
        (div_le_div_iff_of_pos_right hscale).mpr (by simpa [L] using hmajor)
      _ = 8 * (Real.log (n:ℝ) / L ^ 25):= by
        unfold ac
        field_simp [hnpos.ne',hlog.ne',hLpos.ne']
      _ ≤ 8 * (L / L ^ 25):= by
        exact mul_le_mul_of_nonneg_left
          ((div_le_div_iff_of_pos_right (pow_pos hLpos 25)).mpr hlogL)
          (by norm_num)
      _ = 8 * ((1:ℝ) / L ^ 24):= by
        field_simp [hLpos.ne']
theorem lT:
    Tendsto
      (fun n:ℕ => largeMultiplierMajorant n / ac n)
      atTop (nhds 0):= by
  have hupper:Tendsto
      (fun n:ℕ => 8 * ((1:ℝ) / (aq n:ℝ)))
      atTop (nhds 0):= by
    simpa using (ip 1 (by norm_num)).const_mul 8
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    have hmajorNonneg:0 ≤ largeMultiplierMajorant n:= by
      unfold largeMultiplierMajorant
      exact mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (by positivity)
          (Tripartite.realFourthRoot_nonneg _))
    exact div_nonneg hmajorNonneg hscale.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    let L:ℝ:= aq n
    have hLpos:0 < L:= by
      dsimp [L]
      exact_mod_cast (show 0 < aq n by simp [aq])
    have hnpos:(0:ℝ) < (n:ℝ):= by positivity
    have hlog:0 < Real.log (n:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hscale:0 < ac n:= by
      unfold ac
      positivity
    have hmajor:= qv hn
    have hlogL:Real.log (n:ℝ) ≤ L:= by
      simpa [L] using fa (show 0 < n by omega)
    calc
      largeMultiplierMajorant n / ac n ≤
          (8 * (n:ℝ) / L ^ 2) / ac n:=
        (div_le_div_iff_of_pos_right hscale).mpr (by simpa [L] using hmajor)
      _ = 8 * (Real.log (n:ℝ) / L ^ 2):= by
        unfold ac
        field_simp [hnpos.ne',hlog.ne',hLpos.ne']
      _ ≤ 8 * (L / L ^ 2):= by
        exact mul_le_mul_of_nonneg_left
          ((div_le_div_iff_of_pos_right (pow_pos hLpos 2)).mpr hlogL)
          (by norm_num)
      _ = 8 * ((1:ℝ) / L):= by
        field_simp [hLpos.ne']
theorem nQ
    {f:ℕ → ℝ}
    (hf:∀ n,0 ≤ f n)
    (hlim:Tendsto (fun n:ℕ => f n / ac n)
      atTop (nhds 0)):
    Tendsto (fun n:ℕ => (Nat.ceil (f n):ℝ) / ac n)
      atTop (nhds 0):= by
  have hone:= ElementaryPruningErrors.one_div_secondOrder_tendsto_zero
  have hupper:Tendsto
      (fun n:ℕ => f n / ac n +
        1 / ac n) atTop (nhds 0):= by
    simpa using hlim.add hone
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    exact div_nonneg (Nat.cast_nonneg _) hscale.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    have hceil:(Nat.ceil (f n):ℝ) ≤ f n + 1:=
      (le_of_lt (Nat.ceil_lt_add_one (hf n)))
    calc
      (Nat.ceil (f n):ℝ) / ac n ≤
          (f n + 1) / ac n:=
        (div_le_div_iff_of_pos_right hscale).mpr hceil
      _ = f n / ac n + 1 / ac n:= by ring
theorem badPruningError_negligible:
    Tendsto (fun n:ℕ => (badPruningError n:ℝ) / ac n)
      atTop (nhds 0):= by
  exact nQ
    (fun n => by
      unfold badPruningMajorant
      exact mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (by positivity)
          (Tripartite.realFourthRoot_nonneg _)))
    oR
theorem largeMultiplierError_negligible:
    Tendsto
      (fun n:ℕ => (largeMultiplierError n:ℝ) / ac n)
      atTop (nhds 0):= by
  exact nQ
    (fun n => by
      unfold largeMultiplierMajorant
      exact mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (by positivity)
          (Tripartite.realFourthRoot_nonneg _)))
    lT
end BoxPruningError
end Erdos796
namespace Erdos796
open scoped BigOperators Nat.Prime
namespace DyadicOverlapBound
open DyadicBoxes PairwiseOverlap SemiprimeTailBudget
def bU (n Z:ℕ):Finset ℕ:=
  (dY n).filter fun k =>
    Z < 2 ^ (k + 1) ∧ 2 ^ k ≤ n.sqrt
@[simp]
theorem o0 {n Z k:ℕ}:
    k ∈ bU n Z ↔
      k ∈ dY n ∧ Z < 2 ^ (k + 1) ∧
        2 ^ k ≤ n.sqrt:= by
  simp [bU]
def dl
    (n Z:ℕ) (A:Finset ℕ) (s t k:ℕ):
    Finset (Σ _Q:ℕ,ℕ):=
  (bS n Z A s t).filter fun Qr =>
    dL Qr.2 = k
@[simp]
theorem o1
    {n Z s t k Q r:ℕ} {A:Finset ℕ}:
    (⟨Q,r⟩:Σ _Q:ℕ,ℕ) ∈ dl n Z A s t k ↔
      (⟨Q,r⟩:Σ _Q:ℕ,ℕ) ∈ bS n Z A s t ∧
        dL r = k:= by
  simp [dl]
theorem lR
    {n Z s t Q r:ℕ} {A:Finset ℕ}
    (hQr:(⟨Q,r⟩:Σ _Q:ℕ,ℕ) ∈
      bS n Z A s t):
    dL r ∈ bU n Z:= by
  have hmem:= cO.mp hQr
  have hQ:= mem_largePrimes.mp hmem.1
  have hr:= ce.mp hmem.2.1
  have hrpos:0 < r:= hr.2.2.pos
  have hrleN:r ≤ n:= hr.2.1.trans (Nat.div_le_self n Q)
  have hrIcc:r ∈ ah n:=
    mem_positiveIcc.mpr ⟨hrpos,hrleN⟩
  have hrScale:= fx (ev hrIcc)
  have hrleSqrt:r ≤ n.sqrt:=
    hr.2.1.trans (ea hQ.1)
  exact o0.mpr
    ⟨cE hrIcc,
      hr.1.trans hrScale.2,hrScale.1.trans hrleSqrt⟩
theorem jd
    (n Z:ℕ) (A:Finset ℕ) (s t:ℕ):
    (bS n Z A s t).card =
      ∑ k ∈ bU n Z,
        (dl n Z A s t k).card:= by
  let H:= bS n Z A s t
  let κ:(Σ _Q:ℕ,ℕ) → ℕ:= fun Qr => dL Qr.2
  have hmap:Set.MapsTo κ (H:Set (Σ _Q:ℕ,ℕ))
      (bU n Z:Set ℕ):= by
    intro Qr hQr
    rcases Qr with ⟨Q,r⟩
    exact lR hQr
  simpa [H,κ,dl] using
    (Finset.card_eq_sum_card_fiberwise hmap)
def tz:(Σ _Q:ℕ,ℕ) → ℕ × ℕ:=
  fun Qr => (Qr.1,Qr.2)
theorem ra:Function.Injective tz:= by
  rintro ⟨Q,r⟩ ⟨Q',r'⟩ h
  have hQ:Q = Q':= congrArg Prod.fst h
  have hr:r = r':= congrArg Prod.snd h
  subst Q'
  subst r'
  rfl
def gA
    (n Z:ℕ) (A:Finset ℕ) (s t k:ℕ):Finset (ℕ × ℕ):=
  (dl n Z A s t k).image tz
theorem w4
    (n Z:ℕ) (A:Finset ℕ) (s t k:ℕ):
    (gA n Z A s t k).card =
      (dl n Z A s t k).card:= by
  rw [gA,Finset.card_image_of_injective]
  exact ra
@[simp]
theorem kH
    {n Z s t k Q r:ℕ} {A:Finset ℕ}:
    (Q,r) ∈ gA n Z A s t k ↔
      (⟨Q,r⟩:Σ _Q:ℕ,ℕ) ∈ bS n Z A s t ∧
        dL r = k:= by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨⟨Q',r'⟩,hpart,heq⟩
    have hQ:Q' = Q:= congrArg Prod.fst heq
    have hr:r' = r:= congrArg Prod.snd heq
    subst Q'
    subst r'
    exact o1.mp hpart
  · rintro ⟨hOverlap,hscale⟩
    exact Finset.mem_image.mpr
      ⟨⟨Q,r⟩,o1.mpr ⟨hOverlap,hscale⟩,rfl⟩
def jk
    (n Z:ℕ) (A:Finset ℕ) (s t k:ℕ):Finset ℕ:=
  (gA n Z A s t k).image Prod.fst
def g1
    (n Z:ℕ) (A:Finset ℕ) (s t k:ℕ):Finset ℕ:=
  (gA n Z A s t k).image Prod.snd
@[simp]
theorem oy
    {n Z s t k Q:ℕ} {A:Finset ℕ}:
    Q ∈ jk n Z A s t k ↔
      ∃ r:ℕ,(Q,r) ∈ gA n Z A s t k:= by
  simp [jk]
@[simp]
theorem jW
    {n Z s t k r:ℕ} {A:Finset ℕ}:
    r ∈ g1 n Z A s t k ↔
      ∃ Q:ℕ,(Q,r) ∈ gA n Z A s t k:= by
  simp [g1]
theorem n2
    (n Z:ℕ) (A:Finset ℕ) (s t k:ℕ):
    gA n Z A s t k ⊆
      a4 A s t (jk n Z A s t k)
        (g1 n Z A s t k):= by
  rintro ⟨Q,r⟩ hEdge
  have hscale:= kH.mp hEdge
  have hmem:= cO.mp hscale.1
  have uZ:(⟨Q,r⟩:Σ _Q:ℕ,ℕ) ∈ cP n Z:=
    f0.mpr ⟨hmem.1,hmem.2.1⟩
  rcases mj uZ with
    ⟨hroot,hQn,hQprime,hZr,hrquot,hrprime,hrQ,hQr⟩
  exact mem_overlapGraph.mpr
    ⟨oy.mpr ⟨r,hEdge⟩,
      jW.mpr ⟨Q,hEdge⟩,
      hQprime,hrprime,hrQ,
      hmem.2.2.2.2.1,hmem.2.2.2.2.2⟩
theorem p0
    {n Z s t k:ℕ} {A:Finset ℕ}
    (hsZ:s < Z) (htZ:t < Z):
    ∀ Q ∈ jk n Z A s t k,s < Q ∧ t < Q:= by
  intro Q hQ
  rcases oy.mp hQ with ⟨r,hEdge⟩
  have hmem:= cO.mp (kH.mp hEdge).1
  have uZ:(⟨Q,r⟩:Σ _Q:ℕ,ℕ) ∈ cP n Z:=
    f0.mpr ⟨hmem.1,hmem.2.1⟩
  rcases mj uZ with
    ⟨hroot,hQn,hQprime,hZr,hrquot,hrprime,hrQ,hQr⟩
  exact ⟨(hsZ.trans hZr).trans hrQ,(htZ.trans hZr).trans hrQ⟩
theorem pf
    {n Z s t k:ℕ} {A:Finset ℕ}
    (hsZ:s < Z) (htZ:t < Z):
    ∀ r ∈ g1 n Z A s t k,s < r ∧ t < r:= by
  intro r hr
  rcases jW.mp hr with ⟨Q,hEdge⟩
  have hmem:= cO.mp (kH.mp hEdge).1
  have hnew:= ce.mp hmem.2.1
  exact ⟨hsZ.trans hnew.1,htZ.trans hnew.1⟩
theorem fK
    (n Z:ℕ) (A:Finset ℕ) (s t k:ℕ):
    g1 n Z A s t k ⊆ bP n k:= by
  intro r hr
  rcases jW.mp hr with ⟨Q,hEdge⟩
  have hscale:= kH.mp hEdge
  have hmem:= cO.mp hscale.1
  have hnew:= ce.mp hmem.2.1
  have hrpos:0 < r:= hnew.2.2.pos
  have hrle:r ≤ n:= hnew.2.1.trans (Nat.div_le_self n Q)
  exact mem_scaleInterval.mpr ⟨hrpos,hrle,hscale.2⟩
theorem rv
    (n Z:ℕ) (A:Finset ℕ) (s t k:ℕ):
    (g1 n Z A s t k).card ≤ 2 ^ k:=
  (Finset.card_le_card
    (fK n Z A s t k)).trans
      (ek n k)
theorem iU
    (n Z:ℕ) (A:Finset ℕ) (s t k:ℕ):
    jk n Z A s t k ⊆ ah (n / 2 ^ k):= by
  intro Q hQ
  rcases oy.mp hQ with ⟨r,hEdge⟩
  have hscale:= kH.mp hEdge
  have hmem:= cO.mp hscale.1
  have uZ:(⟨Q,r⟩:Σ _Q:ℕ,ℕ) ∈ cP n Z:=
    f0.mpr ⟨hmem.1,hmem.2.1⟩
  rcases mj uZ with
    ⟨hroot,hQn,hQprime,hZr,hrquot,hrprime,hrQ,hQr⟩
  have hrIcc:r ∈ bP n k:=
    fK n Z A s t k
      (jW.mpr ⟨Q,hEdge⟩)
  have hpwr:2 ^ k ≤ r:= (fx hrIcc).1
  have hQpow:Q * 2 ^ k ≤ n:=
    (Nat.mul_le_mul_left Q hpwr).trans hQr
  have hpowpos:0 < 2 ^ k:= pow_pos (by norm_num) _
  exact mem_positiveIcc.mpr
    ⟨hQprime.one_le,(Nat.le_div_iff_mul_le hpowpos).mpr hQpow⟩
theorem ot
    (n Z:ℕ) (A:Finset ℕ) (s t k:ℕ):
    (jk n Z A s t k).card ≤ n / 2 ^ k:= by
  have hcard:= Finset.card_le_card
    (iU n Z A s t k)
  simpa [ah] using hcard
noncomputable def cx (n k:ℕ):ℝ:=
  (2 ^ k:ℕ) +
    Real.sqrt
      (2 * (2 ^ k:ℕ) *
        (Nat.choose (n / 2 ^ k) 2:ℝ))
noncomputable def dB (n k:ℕ):ℕ:=
  Nat.ceil (cx n k)
noncomputable def bL (n Z:ℕ):ℕ:=
  ∑ k ∈ bU n Z,dB n k
theorem gj
    {n Z s t k:ℕ} {A:Finset ℕ}
    (hA:Admissible n A) (hs:0 < s) (ht:0 < t)
    (hst:s ≠ t) (hsZ:s < Z) (htZ:t < Z):
    ((dl n Z A s t k).card:ℝ) ≤
      cx n k:= by
  let L:= jk n Z A s t k
  let R:= g1 n Z A s t k
  have hsub:gA n Z A s t k ⊆ a4 A s t L R:= by
    simpa [L,R] using n2 n Z A s t k
  have hcard:
      ((gA n Z A s t k).card:ℝ) ≤
        ((a4 A s t L R).card:ℝ):= by
    exact_mod_cast Finset.card_le_card hsub
  have hKST:
      ((a4 A s t L R).card:ℝ) ≤
        (R.card:ℝ) +
          Real.sqrt (2 * (R.card:ℝ) *
            (Nat.choose L.card 2:ℝ)):= by
    exact oY hA hs ht hst
      (by simpa [L] using
        (p0
          (A:= A) (k:= k) hsZ htZ))
      (by simpa [R] using
        (pf
          (A:= A) (k:= k) hsZ htZ))
  have hRnat:R.card ≤ 2 ^ k:= by
    simpa [R] using rv n Z A s t k
  have hLnat:L.card ≤ n / 2 ^ k:= by
    simpa [L] using ot n Z A s t k
  have hRreal:(R.card:ℝ) ≤ (2 ^ k:ℕ):= by
    exact_mod_cast hRnat
  have hChooseNat:Nat.choose L.card 2 ≤
      Nat.choose (n / 2 ^ k) 2:= Nat.choose_le_choose 2 hLnat
  have hChooseReal:(Nat.choose L.card 2:ℝ) ≤
      (Nat.choose (n / 2 ^ k) 2:ℝ):= by
    exact_mod_cast hChooseNat
  have hrad:
      2 * (R.card:ℝ) * (Nat.choose L.card 2:ℝ) ≤
        2 * (2 ^ k:ℕ) *
          (Nat.choose (n / 2 ^ k) 2:ℝ):= by
    have htwoR:2 * (R.card:ℝ) ≤ 2 * (2 ^ k:ℕ):= by
      exact mul_le_mul_of_nonneg_left hRreal (by norm_num)
    exact mul_le_mul htwoR hChooseReal (by positivity) (by positivity)
  calc
    ((dl n Z A s t k).card:ℝ) =
        ((gA n Z A s t k).card:ℝ):= by
      exact_mod_cast (w4 n Z A s t k).symm
    _ ≤ ((a4 A s t L R).card:ℝ):= hcard
    _ ≤ (R.card:ℝ) +
          Real.sqrt (2 * (R.card:ℝ) *
            (Nat.choose L.card 2:ℝ)):= hKST
    _ ≤ (2 ^ k:ℕ) +
          Real.sqrt (2 * (2 ^ k:ℕ) *
            (Nat.choose (n / 2 ^ k) 2:ℝ)):= by
      exact add_le_add hRreal (Real.sqrt_le_sqrt hrad)
    _ = cx n k:= rfl
theorem iB
    {n Z s t k:ℕ} {A:Finset ℕ}
    (hA:Admissible n A) (hs:0 < s) (ht:0 < t)
    (hst:s ≠ t) (hsZ:s < Z) (htZ:t < Z):
    (dl n Z A s t k).card ≤ dB n k:= by
  have hreal:= gj
    hA hs ht hst hsZ htZ (k:= k)
  have hceil:cx n k ≤
      (dB n k:ℝ):= by
    simpa [dB] using Nat.le_ceil (cx n k)
  exact_mod_cast hreal.trans hceil
theorem gT
    {n Z s t:ℕ} {A:Finset ℕ}
    (hA:Admissible n A) (hs:0 < s) (ht:0 < t)
    (hst:s ≠ t) (hsZ:s < Z) (htZ:t < Z):
    (bS n Z A s t).card ≤ bL n Z:= by
  rw [jd]
  rw [bL]
  apply Finset.sum_le_sum
  intro k hk
  exact iB
    hA hs ht hst hsZ htZ
theorem eE
    {n Z W s t:ℕ} {A:Finset ℕ}
    (hA:Admissible n A) (hs:0 < s) (ht:0 < t)
    (hst:s ≠ t) (hsW:s < W) (htW:t < W) (hWZ:W ≤ Z):
    (bS n Z A s t).card ≤ bL n Z:=
  gT
    hA hs ht hst (hsW.trans_le hWZ) (htW.trans_le hWZ)
theorem oN (m:ℕ):
    (Nat.choose m 2:ℝ) ≤ (m:ℝ) ^ 2 / 2:= by
  rw [Nat.cast_choose_two]
  have hsub:((m - 1:ℕ):ℝ) ≤ (m:ℝ):= by
    exact_mod_cast Nat.sub_le m 1
  have hm:(0:ℝ) ≤ (m:ℝ):= by positivity
  have hmul:= mul_le_mul_of_nonneg_left hsub hm
  nlinarith
theorem ul
    {n Z k:ℕ} (hZ:0 < Z) (hk:k ∈ bU n Z):
    cx n k ≤
      (n.sqrt:ℝ) + 2 * (n:ℝ) / Real.sqrt (Z:ℝ):= by
  let P:ℕ:= 2 ^ k
  let M:ℕ:= n / P
  have hk':= o0.mp hk
  have hPsqrtNat:P ≤ n.sqrt:= by simpa [P] using hk'.2.2
  have hZPNat:Z ≤ 2 * P:= by
    have hreach:= hk'.2.1
    dsimp [P]
    rw [pow_succ] at hreach
    omega
  have hPMNat:P * M ≤ n:= by
    dsimp [M]
    simpa [Nat.mul_comm] using Nat.div_mul_le_self n P
  have hPsqrt:(P:ℝ) ≤ (n.sqrt:ℝ):= by
    exact_mod_cast hPsqrtNat
  have hZP:(Z:ℝ) ≤ 2 * (P:ℝ):= by
    exact_mod_cast hZPNat
  have hPM:(P:ℝ) * (M:ℝ) ≤ (n:ℝ):= by
    exact_mod_cast hPMNat
  have hPMnonneg:0 ≤ (P:ℝ) * (M:ℝ):= by positivity
  have hnnonneg:0 ≤ (n:ℝ):= by positivity
  have hPMsq:((P:ℝ) * (M:ℝ)) ^ 2 ≤ (n:ℝ) ^ 2:=
    (sq_le_sq₀ hPMnonneg hnnonneg).2 hPM
  have hchoose:= oN M
  have hrad:
      2 * (P:ℝ) * (Nat.choose M 2:ℝ) ≤
        (P:ℝ) * (M:ℝ) ^ 2:= by
    calc
      2 * (P:ℝ) * (Nat.choose M 2:ℝ) ≤
          2 * (P:ℝ) * ((M:ℝ) ^ 2 / 2):= by
        exact mul_le_mul_of_nonneg_left hchoose (by positivity)
      _ = (P:ℝ) * (M:ℝ) ^ 2:= by ring
  have hcross:
      (P:ℝ) * (M:ℝ) ^ 2 * (Z:ℝ) ≤
        2 * (n:ℝ) ^ 2:= by
    calc
      (P:ℝ) * (M:ℝ) ^ 2 * (Z:ℝ) ≤
          (P:ℝ) * (M:ℝ) ^ 2 * (2 * (P:ℝ)):= by
        exact mul_le_mul_of_nonneg_left hZP (by positivity)
      _ = 2 * ((P:ℝ) * (M:ℝ)) ^ 2:= by ring
      _ ≤ 2 * (n:ℝ) ^ 2:=
        mul_le_mul_of_nonneg_left hPMsq (by norm_num)
  have hradZ:
      (2 * (P:ℝ) * (Nat.choose M 2:ℝ)) * (Z:ℝ) ≤
        2 * (n:ℝ) ^ 2:=
    (mul_le_mul_of_nonneg_right hrad (by positivity)).trans hcross
  have hZreal:(0:ℝ) < (Z:ℝ):= by exact_mod_cast hZ
  have hsqrtZ:0 < Real.sqrt (Z:ℝ):= Real.sqrt_pos.2 hZreal
  have hsqrtBound:
      Real.sqrt (2 * (P:ℝ) * (Nat.choose M 2:ℝ)) ≤
        2 * (n:ℝ) / Real.sqrt (Z:ℝ):= by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · rw [div_pow,Real.sq_sqrt hZreal.le,le_div_iff₀ hZreal]
      nlinarith [hradZ]
  change (P:ℝ) +
      Real.sqrt (2 * (P:ℝ) * (Nat.choose M 2:ℝ)) ≤ _
  exact add_le_add hPsqrt hsqrtBound
theorem sj (n Z:ℕ):
    (bU n Z).card ≤ Nat.log 2 n + 1:= by
  calc
    (bU n Z).card ≤ (dY n).card:=
      Finset.card_filter_le _ _
    _ = Nat.log 2 n + 1:= card_scaleIndices n
theorem rf
    {n Z k:ℕ} (hZ:0 < Z) (hk:k ∈ bU n Z):
    (dB n k:ℝ) ≤
      (n.sqrt:ℝ) + 2 * (n:ℝ) / Real.sqrt (Z:ℝ) + 1:= by
  have hnonneg:0 ≤ cx n k:= by
    simp only [cx]
    positivity
  have hceil:(dB n k:ℝ) <
      cx n k + 1:= by
    simpa [dB] using
      (Nat.ceil_lt_add_one hnonneg)
  have hadd:cx n k + 1 ≤
      (n.sqrt:ℝ) + 2 * (n:ℝ) / Real.sqrt (Z:ℝ) + 1:= by
    simpa only [add_comm] using
      (add_le_add_right (ul hZ hk) 1)
  exact (le_of_lt hceil).trans hadd
theorem lr
    {n Z:ℕ} (hZ:0 < Z):
    (bL n Z:ℝ) ≤
      ((bU n Z).card:ℝ) *
        ((n.sqrt:ℝ) + 2 * (n:ℝ) / Real.sqrt (Z:ℝ) + 1):= by
  rw [bL,Nat.cast_sum]
  calc
    ∑ k ∈ bU n Z,(dB n k:ℝ) ≤
        ∑ _k ∈ bU n Z,
          ((n.sqrt:ℝ) + 2 * (n:ℝ) / Real.sqrt (Z:ℝ) + 1):= by
      apply Finset.sum_le_sum
      intro k hk
      exact rf hZ hk
    _ = ((bU n Z).card:ℝ) *
          ((n.sqrt:ℝ) + 2 * (n:ℝ) / Real.sqrt (Z:ℝ) + 1):= by
      simp
      ring
theorem qo
    {n Z:ℕ} (hZ:0 < Z):
    (bL n Z:ℝ) ≤
      (Nat.log 2 n + 1:ℕ) *
        ((n.sqrt:ℝ) + 2 * (n:ℝ) / Real.sqrt (Z:ℝ) + 1):= by
  refine (lr hZ).trans ?_
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast sj n Z
  · positivity
end DyadicOverlapBound
end Erdos796
namespace Erdos796
open Filter Topology
namespace OverlapPruningError
open PruningScales ElementaryPruningErrors DyadicOverlapBound
noncomputable def overlapError (n:ℕ):ℕ:=
  W n ^ 2 * bL n (Z n)
theorem zn (n:ℕ):
    ((W n ^ 2:ℕ):ℝ) = (aq n:ℝ) ^ 40:=
  q1 n
theorem overlapError_negligible:
    Tendsto (fun n:ℕ => (overlapError n:ℝ) / ac n)
      atTop (nhds 0):= by
  let upper:ℕ → ℝ:= fun n =>
    ((aq n:ℝ) ^ 41 * (n.sqrt:ℝ)) / ac n +
      2 * (Real.log (n:ℝ) / (aq n:ℝ) ^ 7) +
      (aq n:ℝ) ^ 41 / ac n
  have hfirst:= bs 41
  have hmiddle:Tendsto
      (fun n:ℕ => 2 *
        (Real.log (n:ℝ) / (aq n:ℝ) ^ 7))
      atTop (nhds 0):= by
    simpa using jG.const_mul 2
  have hlast:= bA 41
  have hupper:Tendsto upper atTop (nhds 0):= by
    simpa [upper,add_assoc] using (hfirst.add hmiddle).add hlast
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    exact div_nonneg (Nat.cast_nonneg _) hscale.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    let L:ℝ:= aq n
    have hnpos:(0:ℝ) < (n:ℝ):= by positivity
    have hlog:0 < Real.log (n:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hLpos:0 < L:= by
      dsimp [L]
      exact_mod_cast (show 0 < aq n by simp [aq])
    have hscale:0 < ac n:= by
      unfold ac
      positivity
    have hZpos:0 < Z n:= by simp [Z,aq]
    have hK:= qo (n:= n) (Z:= Z n) hZpos
    have hK':(bL n (Z n):ℝ) ≤
        L * ((n.sqrt:ℝ) + 2 * (n:ℝ) / L ^ 48 + 1):= by
      rw [zQ] at hK
      simpa [L,aq] using hK
    have hcastError:(overlapError n:ℝ) =
        L ^ 40 * (bL n (Z n):ℝ):= by
      rw [overlapError,Nat.cast_mul,zn]
    rw [hcastError]
    calc
      L ^ 40 * (bL n (Z n):ℝ) /
          ac n ≤
        L ^ 40 *
            (L * ((n.sqrt:ℝ) + 2 * (n:ℝ) / L ^ 48 + 1)) /
          ac n:= by
        apply (div_le_div_iff_of_pos_right hscale).mpr
        exact mul_le_mul_of_nonneg_left hK'
          (pow_nonneg hLpos.le 40)
      _ = upper n:= by
        dsimp [upper,L]
        unfold ac
        have hn0:(n:ℝ) ≠ 0:= hnpos.ne'
        have hlog0:Real.log (n:ℝ) ≠ 0:= hlog.ne'
        have hL0:(aq n:ℝ) ≠ 0:= by
          exact_mod_cast (show aq n ≠ 0 by simp [aq])
        field_simp [hn0,hlog0,hL0]
end OverlapPruningError
end Erdos796
namespace Erdos796
open scoped BigOperators Nat.Prime
namespace NormalFormCounting
open PruningNormalForms PruningClassification PruningPartition
  SmoothFiberCross SmoothAugmentation
noncomputable def c9
    (n Y Z:ℕ) (A:Finset ℕ):Finset ℕ:= by
  classical
  exact (bk Y Z A).filter fun a =>
    am a ≤ n.sqrt
noncomputable def cy
    (n Y Z:ℕ) (A:Finset ℕ):Finset ℕ:= by
  classical
  exact (bk Y Z A).filter fun a =>
    n.sqrt < am a
@[simp]
theorem fO
    {n Y Z a:ℕ} {A:Finset ℕ}:
    a ∈ c9 n Y Z A ↔
      a ∈ A ∧ bB Y Z a ∧
        am a ≤ n.sqrt:= by
  classical
  simp [c9,and_assoc]
@[simp]
theorem fP
    {n Y Z a:ℕ} {A:Finset ℕ}:
    a ∈ cy n Y Z A ↔
      a ∈ A ∧ bB Y Z a ∧
        n.sqrt < am a:= by
  classical
  simp [cy,and_assoc]
theorem mM
    (n Y Z:ℕ) (A:Finset ℕ):
    Disjoint (c9 n Y Z A)
      (cy n Y Z A):= by
  classical
  rw [Finset.disjoint_left]
  intro a ha hb
  have hle:= (fO.mp ha).2.2
  have hlt:= (fP.mp hb).2.2
  omega
theorem n1
    (n Y Z:ℕ) (A:Finset ℕ):
    c9 n Y Z A ∪
        cy n Y Z A = bk Y Z A:= by
  classical
  ext a
  simp only [Finset.mem_union,fO,
    fP,mem_smoothNormalPiece]
  by_cases h:am a ≤ n.sqrt
  · simp [h,Nat.not_lt_of_ge h]
  · have h':n.sqrt < am a:= Nat.lt_of_not_ge h
    simp [h,h']
theorem k4
    (n Y Z:ℕ) (A:Finset ℕ):
    (bk Y Z A).card =
      (c9 n Y Z A).card +
        (cy n Y Z A).card:= by
  rw [← n1]
  exact Finset.card_union_of_disjoint
    (mM n Y Z A)
theorem kI
    {n Y Z a:ℕ} {A:Finset ℕ}
    (hA:Admissible n A) (ha:a ∈ A)
    (hform:bB Y Z a):
    0 < a / am a:= by
  dsimp [bB] at hform
  have hapos:= (mem_positiveIcc.mp (hA.1 ha)).1
  have hqpos:= hform.1.pos
  by_contra ht
  have ht0:a / am a = 0:= Nat.eq_zero_of_not_pos ht
  rw [ht0,Nat.mul_zero] at hform
  omega
theorem op
    {n Y Z:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    (c9 n Y Z A).card ≤
      Nat.primeCounting n.sqrt * Y ^ 4:= by
  apply PruningCounts.card_le_primeCounting_mul_of_factorization
  intro a ha
  have ha':= fO.mp ha
  let q:= am a
  let t:= a / q
  have hform:= ha'.2.1
  dsimp [bB] at hform
  have htpos:0 < t:= by
    dsimp [t,q]
    exact kI hA ha'.1 ha'.2.1
  have htle:t ≤ Y ^ 4:= hform.2.2.2.2.2.le
  refine ⟨q,Nat.mem_primesLE.mpr ⟨ha'.2.2,hform.1⟩,
    t,mem_positiveIcc.mpr ⟨htpos,htle⟩,?_⟩
  exact hform.2.2.2.1
noncomputable def er
    (n:ℕ) (A:Finset ℕ) (R Z:ℕ):Finset (Σ _q:ℕ,ℕ):= by
  classical
  exact (ak n).sigma fun q => aP A R Z q
noncomputable def g2
    (n:ℕ) (A:Finset ℕ) (R Z:ℕ):Finset ℕ:= by
  classical
  exact (er n A R Z).image fun qu => qu.1 * qu.2
@[simp]
theorem fd
    {n R Z q u:ℕ} {A:Finset ℕ}:
    (⟨q,u⟩:Σ _q:ℕ,ℕ) ∈ er n A R Z ↔
      q ∈ ak n ∧ u ∈ aP A R Z q:= by
  classical
  simp [er]
theorem sI
    {n R Z a:ℕ} {A:Finset ℕ}:
    a ∈ g2 n A R Z ↔
      ∃ q u:ℕ,q ∈ ak n ∧
        u ∈ aP A R Z q ∧ q * u = a:= by
  classical
  constructor
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨⟨q,u⟩,hqu,rfl⟩
    exact ⟨q,u,(fd.mp hqu).1,
      (fd.mp hqu).2,rfl⟩
  · rintro ⟨q,u,hq,hu,rfl⟩
    exact Finset.mem_image.mpr
      ⟨⟨q,u⟩,fd.mpr ⟨hq,hu⟩,rfl⟩
theorem j1
    {n Y Z:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    cy n Y Z A ⊆
      g2 n A (Y ^ 4) Z:= by
  intro a ha
  have ha':= fP.mp ha
  let q:= am a
  let t:= a / q
  have hform:= ha'.2.1
  dsimp [bB] at hform
  have hapos:= (mem_positiveIcc.mp (hA.1 ha'.1)).1
  have hqleA:q ≤ a:= Nat.le_of_dvd hapos hform.2.1
  have hqleN:q ≤ n:= hqleA.trans (mem_positiveIcc.mp (hA.1 ha'.1)).2
  have hqLarge:q ∈ ak n:=
    mem_largePrimes.mpr ⟨ha'.2.2,hqleN,hform.1⟩
  have htpos:0 < t:= by
    dsimp [t,q]
    exact kI hA ha'.1 ha'.2.1
  have htmem:t ∈ aP A (Y ^ 4) Z q:= by
    apply mu.mpr
    exact ⟨mem_positiveIcc.mpr ⟨htpos,hform.2.2.2.2.2.le⟩,
      hform.2.2.2.1.symm ▸ ha'.1,hform.2.2.2.2.1⟩
  exact sI.mpr
    ⟨q,t,hqLarge,htmem,hform.2.2.2.1.symm⟩
theorem nF
    (n:ℕ) (A:Finset ℕ) (R Z:ℕ):
    (g2 n A R Z).card ≤
      ∑ q ∈ ak n,(aP A R Z q).card:= by
  classical
  calc
    (g2 n A R Z).card ≤
        (er n A R Z).card:= Finset.card_image_le
    _ = ∑ q ∈ ak n,
        (aP A R Z q).card:= by
      simp [er]
theorem oq
    {n Y Z:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    (cy n Y Z A).card ≤
      ∑ q ∈ ak n,
        (aP A (Y ^ 4) Z q).card:=
  (Finset.card_le_card (j1 hA)).trans
    (nF n A (Y ^ 4) Z)
theorem ru
    {n Y Z:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    (bk Y Z A).card ≤
      Nat.primeCounting n.sqrt * Y ^ 4 +
        ∑ q ∈ ak n,
          (aP A (Y ^ 4) Z q).card:= by
  rw [k4]
  exact Nat.add_le_add (op hA)
    (oq hA)
end NormalFormCounting
end Erdos796
namespace Erdos796
namespace TailBudgetBound
open scoped BigOperators
open SplitNormalCounting SemiprimeTailBudget DyadicOverlapBound
theorem sk (W:ℕ):
    (ah (W - 1)).card ≤ W:= by
  simp [ah]
theorem card_splitTailPiece_le_primeTailScore_add_overlap
    {n Y Z W:ℕ} {A:Finset ℕ}
    (hA:Admissible n A) (hWZ:W ≤ Z):
    (bv n Y Z W A).card ≤
      SmoothAugmentation.primeTailScore n Z +
        W ^ 2 * bL n Z:= by
  let M:= ah (W - 1)
  let K:= bL n Z
  have hoverlap:∀ s ∈ M,∀ t ∈ M,s ≠ t →
      (bS n Z A s t).card ≤ K:= by
    intro s hs t ht hst
    have hs':= mem_positiveIcc.mp hs
    have ht':= mem_positiveIcc.mp ht
    have hsW:s < W:= by omega
    have htW:t < W:= by omega
    exact eE
      hA hs'.1 ht'.1 hst hsW htW hWZ
  have hsum:= gg hoverlap
  have hpiece:= qD
    (n:= n) (Y:= Y) (Z:= Z) (W:= W) hA
  have hMcard:M.card ≤ W:= by
    simpa [M] using sk W
  have hsq:M.card ^ 2 ≤ W ^ 2:= Nat.pow_le_pow_left hMcard 2
  calc
    (bv n Y Z W A).card ≤
        ∑ s ∈ M,(bg n Z A s).card:= by
      simpa [M] using hpiece
    _ ≤ SmoothAugmentation.primeTailScore n Z + M.card ^ 2 * K:= hsum
    _ ≤ SmoothAugmentation.primeTailScore n Z + W ^ 2 * K:= by
      exact Nat.add_le_add_left (Nat.mul_le_mul_right K hsq) _
    _ = SmoothAugmentation.primeTailScore n Z +
        W ^ 2 * bL n Z:= rfl
end TailBudgetBound
end Erdos796
namespace Erdos796
open scoped BigOperators Nat.Prime
namespace SmallPrimeBudget
open PruningNormalForms PruningClassification PairwiseOverlap
  SemiprimeFibers SplitNormalCounting
noncomputable def aS
    (n Y Z W:ℕ) (A:Finset ℕ):Finset ℕ:= by
  classical
  exact (bq n Y Z A).filter fun a => gz a < W
@[simp] theorem mem_lowMultiplierSmallPrimePiece
    {n Y Z W a:ℕ} {A:Finset ℕ}:
    a ∈ aS n Y Z W A ↔
      a ∈ A ∧ aD Y Z a ∧
        ct a ≠ el a ∧ ct a ≤ n.sqrt ∧
          gz a < W:= by
  classical
  simp [aS,and_assoc]
def bV (n Y:ℕ):Finset ℕ:=
  (Nat.primesLE n.sqrt).filter fun q => Y < q
def bM (n Z:ℕ):Finset ℕ:=
  (Nat.primesLE n.sqrt).filter fun r => Z < r
@[simp] theorem mem_firstPrimeVertices {n Y q:ℕ}:
    q ∈ bV n Y ↔ q.Prime ∧ q ≤ n.sqrt ∧ Y < q:= by
  simp [bV,Nat.mem_primesLE,and_left_comm,
    and_comm]
@[simp] theorem mem_secondPrimeVertices {n Z r:ℕ}:
    r ∈ bM n Z ↔ r.Prime ∧ r ≤ n.sqrt ∧ Z < r:= by
  simp [bM,Nat.mem_primesLE,and_left_comm,
    and_comm]
def bH (n Y Z:ℕ) (A:Finset ℕ) (s:ℕ):
    Finset (ℕ × ℕ):=
  b7 A s (bV n Y)
    (bM n Z)
@[simp] theorem mem_smallPrimeFiber
    {n Y Z s q r:ℕ} {A:Finset ℕ}:
    (q,r) ∈ bH n Y Z A s ↔
      q.Prime ∧ q ≤ n.sqrt ∧ Y < q ∧
        r.Prime ∧ r ≤ n.sqrt ∧ Z < r ∧ r < q ∧
          ap s q r ∈ A:= by
  simp [bH,and_assoc,and_left_comm,and_comm]
noncomputable def ml
    (n Y Z W:ℕ) (A:Finset ℕ):Finset ℕ:= by
  classical
  exact ((ah (W - 1)).sigma fun s =>
    bH n Y Z A s).image fun p =>
      ap p.1 p.2.1 p.2.2
theorem gQ
    {n Y Z W:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    aS n Y Z W A ⊆
      ml n Y Z W A:= by
  classical
  intro a ha
  have ha':= mem_lowMultiplierSmallPrimePiece.mp ha
  have hform:= ha'.2.1
  have hqpd:= ox hform
  have hrp:= mc hform
  have hspos:0 < gz a:= vW hA ha'.1 hform
  have hsM:gz a ∈ ah (W - 1):= by
    exact mem_positiveIcc.mpr ⟨hspos,by omega⟩
  have hqY:Y < ct a:= by
    simpa [ct,aD] using hform.2.2.1
  have hapos:0 < a:= (mem_positiveIcc.mp (hA.1 ha'.1)).1
  have ha1:1 < a:= by
    have hqle:ct a ≤ a:= Nat.le_of_dvd hapos hqpd.2
    exact hqpd.1.one_lt.trans_le hqle
  have hrdvd:el a ∣ a:= by
    refine ⟨gz a * ct a,?_⟩
    calc
      a = gz a * ct a * el a:= fi hform
      _ = el a * (gz a * ct a):= by ring
  have hrleq:el a ≤ ct a:= by
    simpa [ct] using
      (cV ha1 hrp.1 hrdvd)
  have hrq:el a < ct a:= by
    omega
  have hrsqrt:el a ≤ n.sqrt:= hrq.le.trans ha'.2.2.2.1
  have hqmem:ct a ∈ bV n Y:=
    mem_firstPrimeVertices.mpr ⟨hqpd.1,ha'.2.2.2.1,hqY⟩
  have hrmem:el a ∈ bM n Z:=
    mem_secondPrimeVertices.mpr ⟨hrp.1,hrsqrt,hrp.2⟩
  have hedge:(ct a,el a) ∈
      bH n Y Z A (gz a):= by
    have hvalue:ap (gz a) (ct a) (el a) = a:= by
      simpa [ap] using (fi hform).symm
    have hmembership:
        ap (gz a) (ct a) (el a) ∈ A:= by
      rw [hvalue]
      exact ha'.1
    exact e9.mpr
      ⟨hqmem,hrmem,hqpd.1,hrp.1,hrq,hmembership⟩
  apply Finset.mem_image.mpr
  refine ⟨⟨gz a,(ct a,el a)⟩,
    Finset.mem_sigma.mpr ⟨hsM,hedge⟩,?_⟩
  simpa [ap] using (fi hform).symm
theorem os
    (n Y Z W:ℕ) (A:Finset ℕ):
    (ml n Y Z W A).card ≤
      ∑ s ∈ ah (W - 1),
        (bH n Y Z A s).card:= by
  classical
  calc
    (ml n Y Z W A).card ≤
        ((ah (W - 1)).sigma fun s =>
          bH n Y Z A s).card:= Finset.card_image_le
    _ = ∑ s ∈ ah (W - 1),
        (bH n Y Z A s).card:= by simp
theorem je
    {n Y Z W:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    (aS n Y Z W A).card ≤
      ∑ s ∈ ah (W - 1),
        (bH n Y Z A s).card:=
  (Finset.card_le_card
      (gQ hA)).trans
    (os n Y Z W A)
noncomputable def b9 (n:ℕ):ℝ:=
  (n.sqrt:ℝ) +
    Real.sqrt
      (2 * (n.sqrt:ℝ) * (Nat.choose n.sqrt 2:ℝ))
theorem kv (n Y:ℕ):
    bV n Y ⊆ ah n.sqrt:= by
  intro q hq
  have hq':= mem_firstPrimeVertices.mp hq
  exact mem_positiveIcc.mpr ⟨hq'.1.one_le,hq'.2.1⟩
theorem j4 (n Z:ℕ):
    bM n Z ⊆ ah n.sqrt:= by
  intro r hr
  have hr':= mem_secondPrimeVertices.mp hr
  exact mem_positiveIcc.mpr ⟨hr'.1.one_le,hr'.2.1⟩
theorem nH (n Y:ℕ):
    (bV n Y).card ≤ n.sqrt:= by
  have h:= Finset.card_le_card (kv n Y)
  simpa [ah] using h
theorem m7 (n Z:ℕ):
    (bM n Z).card ≤ n.sqrt:= by
  have h:= Finset.card_le_card (j4 n Z)
  simpa [ah] using h
theorem k6
    {n Y Z W s t:ℕ} {A:Finset ℕ}
    (hA:Admissible n A) (hs:0 < s) (ht:0 < t)
    (hst:s ≠ t) (hsW:s < W) (htW:t < W)
    (hWZ:W ≤ Z) (hZY:Z ≤ Y):
    ((a4 A s t (bV n Y)
      (bM n Z)).card:ℝ) ≤ b9 n:= by
  let Q:= bV n Y
  let R:= bM n Z
  have hQmult:∀ q ∈ Q,s < q ∧ t < q:= by
    intro q hq
    have hq':= mem_firstPrimeVertices.mp hq
    exact ⟨hsW.trans_le hWZ |>.trans_le hZY |>.trans hq'.2.2,
      htW.trans_le hWZ |>.trans_le hZY |>.trans hq'.2.2⟩
  have hRmult:∀ r ∈ R,s < r ∧ t < r:= by
    intro r hr
    have hr':= mem_secondPrimeVertices.mp hr
    exact ⟨hsW.trans_le hWZ |>.trans hr'.2.2,
      htW.trans_le hWZ |>.trans hr'.2.2⟩
  have hKST:
      ((a4 A s t Q R).card:ℝ) ≤
        (R.card:ℝ) +
          Real.sqrt
            (2 * (R.card:ℝ) * (Nat.choose Q.card 2:ℝ)):=
    oY hA hs ht hst hQmult hRmult
  have hRnat:R.card ≤ n.sqrt:= by
    simpa [R] using m7 n Z
  have hQnat:Q.card ≤ n.sqrt:= by
    simpa [Q] using nH n Y
  have hRreal:(R.card:ℝ) ≤ (n.sqrt:ℝ):= by
    exact_mod_cast hRnat
  have hChooseNat:Nat.choose Q.card 2 ≤ Nat.choose n.sqrt 2:=
    Nat.choose_le_choose 2 hQnat
  have hChooseReal:(Nat.choose Q.card 2:ℝ) ≤
      (Nat.choose n.sqrt 2:ℝ):= by
    exact_mod_cast hChooseNat
  have hrad:
      2 * (R.card:ℝ) * (Nat.choose Q.card 2:ℝ) ≤
        2 * (n.sqrt:ℝ) * (Nat.choose n.sqrt 2:ℝ):= by
    have htwoR:2 * (R.card:ℝ) ≤ 2 * (n.sqrt:ℝ):=
      mul_le_mul_of_nonneg_left hRreal (by norm_num)
    exact mul_le_mul htwoR hChooseReal (by positivity) (by positivity)
  calc
    ((a4 A s t (bV n Y)
        (bM n Z)).card:ℝ) =
        ((a4 A s t Q R).card:ℝ):= rfl
    _ ≤ (R.card:ℝ) +
        Real.sqrt
          (2 * (R.card:ℝ) * (Nat.choose Q.card 2:ℝ)):= hKST
    _ ≤ (n.sqrt:ℝ) +
        Real.sqrt
          (2 * (n.sqrt:ℝ) * (Nat.choose n.sqrt 2:ℝ)):=
      add_le_add hRreal (Real.sqrt_le_sqrt hrad)
    _ = b9 n:= rfl
theorem k5
    {n Y Z W s t:ℕ} {A:Finset ℕ}
    (hA:Admissible n A) (hs:0 < s) (ht:0 < t)
    (hst:s ≠ t) (hsW:s < W) (htW:t < W)
    (hWZ:W ≤ Z) (hZY:Z ≤ Y):
    (a4 A s t (bV n Y)
      (bM n Z)).card ≤ Nat.ceil (b9 n):= by
  have hreal:= k6
    hA hs ht hst hsW htW hWZ hZY
  have hceil:b9 n ≤ (Nat.ceil (b9 n):ℝ):= by
    simpa using Nat.le_ceil (b9 n)
  exact_mod_cast hreal.trans hceil
theorem gv
    (n Y Z:ℕ) (A M:Finset ℕ):
    (M.biUnion fun s => bH n Y Z A s).card ≤
      Nat.primeCounting n.sqrt ^ 2:= by
  let P:= Nat.primesLE n.sqrt
  have hsub:(M.biUnion fun s => bH n Y Z A s) ⊆
      P ×ˢ P:= by
    intro qr hqr
    rcases Finset.mem_biUnion.mp hqr with ⟨s,hs,hEdge⟩
    have hEdge':= e9.mp hEdge
    exact Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hEdge'.1).1,
        (Finset.mem_filter.mp hEdge'.2.1).1⟩
  calc
    (M.biUnion fun s => bH n Y Z A s).card ≤
        (P ×ˢ P).card:= Finset.card_le_card hsub
    _ = P.card ^ 2:= by simp [pow_two]
    _ = Nat.primeCounting n.sqrt ^ 2:= by
      dsimp [P]
      rw [Nat.primesLE_card_eq_primeCounting]
theorem k7
    {n Y Z W:ℕ} {A:Finset ℕ}
    (hA:Admissible n A) (hWZ:W ≤ Z) (hZY:Z ≤ Y):
    (aS n Y Z W A).card ≤
      Nat.primeCounting n.sqrt ^ 2 +
        W ^ 2 * Nat.ceil (b9 n):= by
  let M:= ah (W - 1)
  have hoverlap:∀ s ∈ M,∀ t ∈ M,s ≠ t →
      (a4 A s t (bV n Y)
        (bM n Z)).card ≤ Nat.ceil (b9 n):= by
    intro s hs t ht hst
    have hs':= mem_positiveIcc.mp hs
    have ht':= mem_positiveIcc.mp ht
    exact k5 hA hs'.1 ht'.1 hst
      (by omega) (by omega) hWZ hZY
  have hbonf:
      ∑ s ∈ M,(bH n Y Z A s).card ≤
        (M.biUnion fun s => bH n Y Z A s).card +
          M.card ^ 2 * Nat.ceil (b9 n):= by
    simpa [bH] using
      (eW A M
        (bV n Y) (bM n Z)
        (Nat.ceil (b9 n)) hoverlap)
  have hunion:
      (M.biUnion fun s => bH n Y Z A s).card ≤
        Nat.primeCounting n.sqrt ^ 2:=
    gv n Y Z A M
  have hMcard:M.card ≤ W:= by
    dsimp [M]
    simp [ah]
  have herror:M.card ^ 2 * Nat.ceil (b9 n) ≤
      W ^ 2 * Nat.ceil (b9 n):= by
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hMcard 2)
  calc
    (aS n Y Z W A).card ≤
        ∑ s ∈ M,(bH n Y Z A s).card:= by
      simpa [M] using je hA
    _ ≤ (M.biUnion fun s => bH n Y Z A s).card +
        M.card ^ 2 * Nat.ceil (b9 n):= hbonf
    _ ≤ Nat.primeCounting n.sqrt ^ 2 +
        W ^ 2 * Nat.ceil (b9 n):= Nat.add_le_add hunion herror
end SmallPrimeBudget
end Erdos796
namespace Erdos796
open Filter Topology
namespace SmallPrimeError
open PruningScales SmallPrimeBudget ElementaryPruningErrors
noncomputable def smallPrimeError (n:ℕ):ℕ:=
  W n ^ 2 * Nat.ceil (b9 n)
noncomputable def cQ (n:ℕ):ℝ:=
  Real.sqrt ((n:ℝ) * (n.sqrt:ℝ))
noncomputable def cq (n:ℕ):ℝ:=
  (aq n:ℝ) ^ 40 *
    ((n.sqrt:ℝ) + 2 * cQ n + 1)
theorem g6 (n:ℕ):
    0 ≤ cQ n:= by
  exact Real.sqrt_nonneg _
theorem lZ (n:ℕ):
    b9 n ≤
      (n.sqrt:ℝ) + 2 * cQ n:= by
  let s:ℝ:= n.sqrt
  let N:ℝ:= n
  have hs0:0 ≤ s:= by positivity
  have hN0:0 ≤ N:= by positivity
  have hchooseNat:Nat.choose n.sqrt 2 ≤ n.sqrt ^ 2:=
    Nat.choose_le_pow n.sqrt 2
  have hchoose:(Nat.choose n.sqrt 2:ℝ) ≤ s ^ 2:= by
    dsimp [s]
    exact_mod_cast hchooseNat
  have hss:s * s ≤ N:= by
    dsimp [s,N]
    exact_mod_cast Nat.sqrt_le n
  have hrad:
      2 * s * (Nat.choose n.sqrt 2:ℝ) ≤ 2 * N * s:= by
    calc
      2 * s * (Nat.choose n.sqrt 2:ℝ) ≤
          2 * s * s ^ 2:=
        mul_le_mul_of_nonneg_left hchoose (mul_nonneg (by norm_num) hs0)
      _ = 2 * (s * s) * s:= by ring
      _ ≤ 2 * N * s:= by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hss (by norm_num)) hs0
  have hsqrtRad:
      Real.sqrt
          (2 * s * (Nat.choose n.sqrt 2:ℝ)) ≤
        Real.sqrt (2 * N * s):=
    Real.sqrt_le_sqrt hrad
  have hNs0:0 ≤ N * s:= mul_nonneg hN0 hs0
  have hsqrtTwo:
      Real.sqrt (2 * N * s) ≤ 2 * Real.sqrt (N * s):= by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hsquare:= Real.sq_sqrt hNs0
      nlinarith
  unfold b9 cQ
  change s +
      Real.sqrt (2 * s * (Nat.choose n.sqrt 2:ℝ)) ≤
    s + 2 * Real.sqrt (N * s)
  exact add_le_add le_rfl (hsqrtRad.trans hsqrtTwo)
theorem m6 (n:ℕ):
    (smallPrimeError n:ℝ) ≤ cq n:= by
  have hK0:0 ≤ b9 n:= by
    unfold b9
    positivity
  have hceil:(Nat.ceil (b9 n):ℝ) ≤ b9 n + 1:=
    le_of_lt (Nat.ceil_lt_add_one hK0)
  have hfactor:
      (Nat.ceil (b9 n):ℝ) ≤
        (n.sqrt:ℝ) + 2 * cQ n + 1:= by
    have hK:= lZ n
    linarith
  rw [smallPrimeError,Nat.cast_mul,q1]
  unfold cq
  exact mul_le_mul_of_nonneg_left hfactor
    (pow_nonneg (Nat.cast_nonneg _) 40)
theorem m0
    {x y:ℝ} (hx:0 ≤ x) (hy:0 ≤ y) (hxy:x ^ 4 ≤ y):
    x ≤ Tripartite.realFourthRoot y:= by
  unfold Tripartite.realFourthRoot
  apply (Real.le_sqrt hx (Real.sqrt_nonneg y)).2
  apply (Real.le_sqrt (sq_nonneg x) hy).2
  nlinarith
theorem fE:
    Tendsto
      (fun n:ℕ =>
        ((aq n:ℝ) ^ 40 * cQ n) /
          ac n)
      atTop (nhds 0):= by
  have hbase:= f5 164
  have hroot:Tendsto
      (fun n:ℕ =>
        Tripartite.realFourthRoot
          ((aq n:ℝ) ^ 164 / (n:ℝ)))
      atTop (nhds 0):= by
    have h:= hbase.sqrt.sqrt
    simpa [Tripartite.realFourthRoot] using h
  refine squeeze_zero' ?_ ?_ hroot
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    exact div_nonneg
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 40)
        (g6 n)) hscale.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    let L:ℝ:= aq n
    let N:ℝ:= n
    let s:ℝ:= n.sqrt
    let t:ℝ:= cQ n
    have hNpos:0 < N:= by
      dsimp [N]
      positivity
    have hLpos:0 < L:= by
      dsimp [L]
      exact_mod_cast (show 0 < aq n by simp [aq])
    have hs0:0 ≤ s:= by positivity
    have ht0:0 ≤ t:= by
      dsimp [t]
      exact g6 n
    have hlog:0 < Real.log (n:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlogL:Real.log (n:ℝ) ≤ L:= by
      simpa [L] using fa (show 0 < n by omega)
    have hss:s * s ≤ N:= by
      dsimp [s,N]
      exact_mod_cast Nat.sqrt_le n
    have htsq:t ^ 2 = N * s:= by
      dsimp [t,cQ,N,s]
      exact Real.sq_sqrt (by positivity)
    have ht4:t ^ 4 ≤ N ^ 3:= by
      calc
        t ^ 4 = (t ^ 2) ^ 2:= by ring
        _ = (N * s) ^ 2:= by rw [htsq]
        _ = N ^ 2 * (s * s):= by ring
        _ ≤ N ^ 2 * N:=
          mul_le_mul_of_nonneg_left hss (sq_nonneg N)
        _ = N ^ 3:= by ring
    have hnormalized:
        (L ^ 41 * t / N) ^ 4 ≤ L ^ 164 / N:= by
      calc
        (L ^ 41 * t / N) ^ 4 =
            L ^ 164 * t ^ 4 / N ^ 4:= by
          rw [div_pow,mul_pow,← pow_mul]
        _ ≤ L ^ 164 * N ^ 3 / N ^ 4:= by
          apply (div_le_div_iff_of_pos_right (pow_pos hNpos 4)).2
          exact mul_le_mul_of_nonneg_left ht4
            (pow_nonneg hLpos.le 164)
        _ = L ^ 164 / N:= by
          field_simp [hNpos.ne']
    have hrootBound:
        L ^ 41 * t / N ≤
          Tripartite.realFourthRoot (L ^ 164 / N):= by
      exact m0
        (div_nonneg
          (mul_nonneg (pow_nonneg hLpos.le 41) ht0) hNpos.le)
        (div_nonneg (pow_nonneg hLpos.le 164) hNpos.le)
        hnormalized
    have hnumerator:
        L ^ 40 * Real.log (n:ℝ) * t ≤ L ^ 41 * t:= by
      have hmul:= mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogL
          (pow_nonneg hLpos.le 40)) ht0
      simpa [pow_succ] using hmul
    calc
      ((aq n:ℝ) ^ 40 * cQ n) /
          ac n =
          L ^ 40 * Real.log (n:ℝ) * t / N:= by
        dsimp [L,N,t]
        unfold ac
        field_simp [hNpos.ne',hlog.ne']
      _ ≤ L ^ 41 * t / N:=
        (div_le_div_iff_of_pos_right hNpos).2 hnumerator
      _ ≤ Tripartite.realFourthRoot (L ^ 164 / N):= hrootBound
      _ = Tripartite.realFourthRoot
          ((aq n:ℝ) ^ 164 / (n:ℝ)):= by rfl
theorem lN:
    Tendsto
      (fun n:ℕ => cq n / ac n)
      atTop (nhds 0):= by
  have hfirst:= bs 40
  have hmiddle:= fE
  have hlast:= bA 40
  have hsum:= (hfirst.add (hmiddle.const_mul 2)).add hlast
  have heq:
      (fun n:ℕ =>
        ((aq n:ℝ) ^ 40 * (n.sqrt:ℝ)) /
            ac n +
          2 * (((aq n:ℝ) ^ 40 * cQ n) /
            ac n) +
          (aq n:ℝ) ^ 40 / ac n) =ᶠ[atTop]
        (fun n:ℕ =>
          cq n / ac n):= by
    exact Eventually.of_forall fun n => by
      unfold cq
      ring
  have h:= hsum.congr' heq
  simpa using h
theorem smallPrimeError_negligible:
    Tendsto
      (fun n:ℕ => (smallPrimeError n:ℝ) / ac n)
      atTop (nhds 0):= by
  refine squeeze_zero' ?_ ?_ lN
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    exact div_nonneg (Nat.cast_nonneg _) hscale.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      have hlog:0 < Real.log (n:ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    exact (div_le_div_iff_of_pos_right hscale).2
      (m6 n)
end SmallPrimeError
end Erdos796
namespace Erdos796
open scoped BigOperators
open Filter
namespace StructuralFiniteBound
open PruningScales PruningArithmetic PruningPartition
  SplitNormalCounting LargeMultiplierPruning NormalFormCounting
  SmoothAugmentation TriplePruning SmallPrimeBudget
theorem uw
    {n:ℕ} {A B:Finset ℕ} (hBA:B ⊆ A)
    (hA:Admissible n A):Admissible n B:= by
  constructor
  · exact hBA.trans hA.1
  · intro m
    exact (Finset.card_le_card (by
      intro ab hab
      have hab':= Finset.mem_filter.mp hab
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr
          ⟨hBA (Finset.mem_product.mp hab'.1).1,
            hBA (Finset.mem_product.mp hab'.1).2⟩,
        hab'.2⟩)).trans (hA.2 m)
noncomputable def rL (Y:ℕ) (A:Finset ℕ):Finset ℕ:=
  A \ c4 Y A
@[simp] theorem mem_survivors {Y a:ℕ} {A:Finset ℕ}:
    a ∈ rL Y A ↔ a ∈ A ∧ ¬aA Y a:= by
  classical
  constructor
  · intro ha
    have ha':= Finset.mem_sdiff.mp ha
    refine ⟨ha'.1,?_⟩
    intro hbad
    exact ha'.2 (mem_badElements.mpr ⟨ha'.1,hbad⟩)
  · rintro ⟨ha,hno⟩
    exact Finset.mem_sdiff.mpr ⟨ha,by
      intro hbad
      exact hno (mem_badElements.mp hbad).2⟩
theorem ws (Y:ℕ) (A:Finset ℕ):
    rL Y A ⊆ A:= by
  intro a ha
  exact (mem_survivors.mp ha).1
theorem ug
    {n Y:ℕ} {A:Finset ℕ} (hA:Admissible n A):
    Admissible n (rL Y A):=
  uw (ws Y A) hA
theorem rx (Y:ℕ) (A:Finset ℕ):
    A.card = (c4 Y A).card + (rL Y A).card:= by
  have h:= Finset.card_sdiff_add_card_eq_card (vG Y A)
  simpa [rL,Nat.add_comm] using h.symm
theorem kS
    (n Y Z W:ℕ) (A:Finset ℕ):
    splitNormalPiece Y Z A ⊆
      aE Y Z A ∪
        aS n Y Z W A ∪
          aB n Y Z W A ∪
            bv n Y Z W A:= by
  intro a ha
  have ha':= mem_splitNormalPiece.mp ha
  simp only [Finset.mem_union]
  by_cases hqr:ct a = el a
  · exact Or.inl <| Or.inl <| Or.inl <|
      fu.mpr ⟨ha'.1,ha'.2,hqr⟩
  · by_cases hs:gz a < W
    · by_cases hq:ct a ≤ n.sqrt
      · exact Or.inl <| Or.inl <| Or.inr <|
          mem_lowMultiplierSmallPrimePiece.mpr
            ⟨ha'.1,ha'.2,hqr,hq,hs⟩
      · exact Or.inr <|
          mm.mpr
            ⟨ha'.1,ha'.2,Nat.lt_of_not_ge hq,hqr,hs⟩
    · exact Or.inl <| Or.inr <|
        mem_splitAnyLargeMultiplierPiece.mpr
          ⟨ha'.1,ha'.2,hqr,Nat.le_of_not_gt hs⟩
theorem kB
    (n Y Z W:ℕ) (A:Finset ℕ):
    (splitNormalPiece Y Z A).card ≤
      (aE Y Z A).card +
        (aS n Y Z W A).card +
          (aB n Y Z W A).card +
            (bv n Y Z W A).card:= by
  let P₁:= aE Y Z A
  let P₂:= aS n Y Z W A
  let P₃:= aB n Y Z W A
  let P₄:= bv n Y Z W A
  have hsub:splitNormalPiece Y Z A ⊆ P₁ ∪ P₂ ∪ P₃ ∪ P₄:= by
    simpa [P₁,P₂,P₃,P₄] using
      kS n Y Z W A
  calc
    (splitNormalPiece Y Z A).card ≤ (P₁ ∪ P₂ ∪ P₃ ∪ P₄).card:=
      Finset.card_le_card hsub
    _ ≤ (P₁ ∪ P₂ ∪ P₃).card + P₄.card:=
      Finset.card_union_le _ _
    _ ≤ ((P₁ ∪ P₂).card + P₃.card) + P₄.card:=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ ((P₁.card + P₂.card) + P₃.card) + P₄.card:=
      Nat.add_le_add_right
        (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ = (aE Y Z A).card +
        (aS n Y Z W A).card +
          (aB n Y Z W A).card +
            (bv n Y Z W A).card:= rfl
theorem lx
    {n:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    (hY:2 ≤ Y n):
    (c4 (Y n) A).card ≤
      BoxPruningError.badPruningError n:= by
  have hreal:= mN hA hY
  have hmajor:((c4 (Y n) A).card:ℝ) ≤
      BoxPruningError.badPruningMajorant n:= by
    change ((c4 (Y n) A).card:ℝ) ≤
      (((Nat.log 2 n + 1) ^ 3:ℕ):ℝ) *
        ((4 * (n:ℝ)) /
          Tripartite.realFourthRoot ((Y n:ℝ) / 2))
    exact hreal
  have hceil:BoxPruningError.badPruningMajorant n ≤
      (BoxPruningError.badPruningError n:ℝ):= by
    unfold BoxPruningError.badPruningError
    exact Nat.le_ceil (BoxPruningError.badPruningMajorant n)
  exact_mod_cast hmajor.trans hceil
theorem eB
    {n:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    (hW:2 ≤ W n) (hWZ:W n ≤ Z n) (hZY:Z n ≤ Y n):
    (aB n (Y n) (Z n) (W n) A).card ≤
      BoxPruningError.largeMultiplierError n:= by
  have hreal:= fG
    hA hW hWZ hZY
  have hmajor:
      ((aB n (Y n) (Z n) (W n) A).card:ℝ) ≤
        BoxPruningError.largeMultiplierMajorant n:= by
    change
      ((aB n (Y n) (Z n) (W n) A).card:ℝ) ≤
        (((Nat.log 2 n + 1) ^ 3:ℕ):ℝ) *
          ((4 * (n:ℝ)) /
            Tripartite.realFourthRoot ((W n:ℝ) / 2))
    exact hreal
  have hceil:BoxPruningError.largeMultiplierMajorant n ≤
      (BoxPruningError.largeMultiplierError n:ℝ):= by
    unfold BoxPruningError.largeMultiplierError
    exact Nat.le_ceil (BoxPruningError.largeMultiplierMajorant n)
  exact_mod_cast hmajor.trans hceil
noncomputable def jm (n:ℕ):ℕ:=
  BoxPruningError.badPruningError n +
    Y n ^ 6 +
    2 * (Nat.primeCounting n.sqrt * Y n ^ 4) +
    Nat.primeCounting n.sqrt ^ 2 +
    W n ^ 2 * Nat.ceil (b9 n) +
    BoxPruningError.largeMultiplierError n +
    R n ^ 4 +
    OverlapPruningError.overlapError n
theorem jf
    {n:ℕ} {A:Finset ℕ} (hA:Admissible n A)
    (hZ:2 ≤ Z n) (hZY:Z n ≤ Y n)
    (hW:2 ≤ W n) (hWZ:W n ≤ Z n)
    (hRY:R n = Y n ^ 4) (hRsqrt:R n ≤ n.sqrt):
    A.card ≤ G n + jm n:= by
  let S:= rL (Y n) A
  have hS:Admissible n S:= by
    simpa [S] using (ug (Y:= Y n) hA)
  have hno:∀ a ∈ S,¬aA (Y n) a:= by
    intro a ha
    exact (mem_survivors.mp (by simpa [S] using ha)).2
  have hY:2 ≤ Y n:= hZ.trans hZY
  have hdecomp:
      A.card = (c4 (Y n) A).card + S.card:= by
    simpa [S] using rx (Y n) A
  have hpart:
      S.card = (c8 (Y n) S).card +
        (bk (Y n) (Z n) S).card +
          (splitNormalPiece (Y n) (Z n) S).card:=
    gw
      hS.1 hZ hZY hno
  have hbad:(c4 (Y n) A).card ≤
      BoxPruningError.badPruningError n:=
    lx hA hY
  have hySmooth:(c8 (Y n) S).card ≤ Y n ^ 6:= by
    have hsub:= qi hY
      (fun a ha => (mem_positiveIcc.mp (hS.1 ha)).1) hno
    have hcard:= Finset.card_le_card hsub
    simpa [ah] using hcard
  have hsmooth:
      (bk (Y n) (Z n) S).card ≤
        Nat.primeCounting n.sqrt * Y n ^ 4 +
          ∑ q ∈ ak n,
            (aP S (Y n ^ 4) (Z n) q).card:=
    ru hS
  have hsplit:
      (splitNormalPiece (Y n) (Z n) S).card ≤
        (aE (Y n) (Z n) S).card +
          (aS n (Y n) (Z n) (W n) S).card +
            (aB n (Y n) (Z n) (W n) S).card +
              (bv n (Y n) (Z n) (W n) S).card:=
    kB n (Y n) (Z n) (W n) S
  have hrepeated:
      (aE (Y n) (Z n) S).card ≤
        Nat.primeCounting n.sqrt * Y n ^ 4:=
    nE hS
  have hsmall:
      (aS n (Y n) (Z n) (W n) S).card ≤
        Nat.primeCounting n.sqrt ^ 2 +
          W n ^ 2 * Nat.ceil (b9 n):=
    k7 hS hWZ hZY
  have hlarge:
      (aB n (Y n) (Z n) (W n) S).card ≤
        BoxPruningError.largeMultiplierError n:=
    eB
      hS hW hWZ hZY
  have uZ:
      (bv n (Y n) (Z n) (W n) S).card ≤
        primeTailScore n (Z n) +
          OverlapPruningError.overlapError n:= by
    simpa [OverlapPruningError.overlapError] using
      (TailBudgetBound.card_splitTailPiece_le_primeTailScore_add_overlap
        (n:= n) (Y:= Y n) (Z:= Z n) (W:= W n) hS hWZ)
  have hYfour:Y n ^ 4 ≤ n.sqrt:= by
    rw [← hRY]
    exact hRsqrt
  have hjoint:
      (∑ q ∈ ak n,
          (aP S (Y n ^ 4) (Z n) q).card) +
        primeTailScore n (Z n) ≤ G n + R n ^ 4:= by
    simpa [hRY] using
      (jA
        (R:= Y n ^ 4) (Z:= Z n) hS hYfour)
  dsimp [jm]
  omega
theorem pQ:
    fy jm:= by
  filter_upwards [ni,
      lv] with n hord hscale
  rcases hscale with ⟨hZ,hZY,hRY,hRsqrt,hWZ⟩
  have hW:2 ≤ W n:= by omega
  intro A hA
  exact jf
    hA hZ hZY hW hWZ hRY hRsqrt
theorem ql:
    mo jm:= by
  have hbad:= BoxPruningError.badPruningError_negligible
  have hy:= ElementaryPruningErrors.Y_pow_six_negligible
  have hprime:=
    ElementaryPruningErrors.primeCounting_sqrt_mul_Y_pow_four_negligible
  have hprimeTwo:Tendsto
      (fun n:ℕ =>
        ((2 * (Nat.primeCounting n.sqrt * Y n ^ 4):ℕ):ℝ) /
          ac n)
      atTop (nhds 0):= by
    have h:= hprime.const_mul (2:ℝ)
    have heq:
        (fun n:ℕ =>
          (2:ℝ) *
            (((Nat.primeCounting n.sqrt * Y n ^ 4:ℕ):ℝ) /
              ac n)) =ᶠ[atTop]
        (fun n:ℕ =>
          ((2 * (Nat.primeCounting n.sqrt * Y n ^ 4):ℕ):ℝ) /
            ac n):= by
      exact Eventually.of_forall fun n => by
        push_cast
        ring
    simpa only [mul_zero] using h.congr' heq
  have hprimeSq:=
    ElementaryPruningErrors.primeCounting_sqrt_sq_negligible
  have hsmall:= SmallPrimeError.smallPrimeError_negligible
  have hlarge:= BoxPruningError.largeMultiplierError_negligible
  have hclean:= ElementaryPruningErrors.R_pow_four_negligible
  have hoverlap:= OverlapPruningError.overlapError_negligible
  have hsum:=
    ((((((hbad.add hy).add hprimeTwo).add hprimeSq).add hsmall).add
      hlarge).add hclean).add hoverlap
  have hsumZero:Tendsto
      (fun n:ℕ =>
        (BoxPruningError.badPruningError n:ℝ) / ac n +
          ((Y n ^ 6:ℕ):ℝ) / ac n +
          (2 * (Nat.primeCounting n.sqrt * Y n ^ 4):ℕ) /
            ac n +
          ((Nat.primeCounting n.sqrt ^ 2:ℕ):ℝ) /
            ac n +
          (SmallPrimeError.smallPrimeError n:ℝ) / ac n +
          (BoxPruningError.largeMultiplierError n:ℝ) /
            ac n +
          ((R n ^ 4:ℕ):ℝ) / ac n +
          (OverlapPruningError.overlapError n:ℝ) /
            ac n)
      atTop (nhds 0):= by
    simpa only [add_zero] using hsum
  unfold mo
  apply hsumZero.congr'
  exact Eventually.of_forall fun n => by
    unfold jm SmallPrimeError.smallPrimeError
    push_cast
    ring
theorem structuralReduction:g5:=
  iu
    pQ ql
end StructuralFiniteBound
end Erdos796
namespace Erdos796
open scoped BigOperators
namespace GammaBound
def edgeProduct (e:ℕ × ℕ):ℕ:= e.1 * e.2
theorem edgeCount_eq_card_of_subset_product
    {E:Finset (ℕ × ℕ)} {L R:Finset ℕ} (hE:E ⊆ L ×ˢ R):
    Bipartite.edgeCount E L R = E.card:= by
  have hmap:Set.MapsTo Prod.snd (E:Set (ℕ × ℕ)) (R:Set ℕ):= by
    intro e he
    exact (Finset.mem_product.mp (hE he)).2
  have hfiber (y:ℕ) (hy:y ∈ R):
      (E.filter fun e => e.2 = y).card = Bipartite.leftDegree E L y:= by
    rw [Bipartite.leftDegree]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      have heE:= (Finset.mem_filter.mp he).1
      have hey:= (Finset.mem_filter.mp he).2
      have heLR:= Finset.mem_product.mp (hE heE)
      exact Finset.mem_filter.mpr
        ⟨heLR.1,by simpa [← hey] using heE⟩
    · intro e₁ he₁ e₂ he₂ hfst
      apply Prod.ext hfst
      exact (Finset.mem_filter.mp he₁).2.trans
        (Finset.mem_filter.mp he₂).2.symm
    · intro x hx
      have hxL:= (Finset.mem_filter.mp hx).1
      have hxyE:= (Finset.mem_filter.mp hx).2
      refine ⟨(x,y),Finset.mem_filter.mpr ⟨hxyE,rfl⟩,rfl⟩
  calc
    Bipartite.edgeCount E L R =
        ∑ y ∈ R,(E.filter fun e => e.2 = y).card:= by
          apply Finset.sum_congr rfl
          intro y hy
          exact (hfiber y hy).symm
    _ = E.card:= by
      symm
      exact Finset.card_eq_sum_card_fiberwise hmap
theorem pv (d:ℕ):
    d ≤ 1 + Nat.choose d 2:= by
  rcases d with _ | _ | d
  · simp
  · simp
  · rw [Nat.choose_succ_succ]
    rw [Nat.choose_one_right]
    omega
theorem edgeCount_le_card_add_choose
    {E:Finset (ℕ × ℕ)} (hfree:Bipartite.C4Free E)
    (L R:Finset ℕ):
    Bipartite.edgeCount E L R ≤ R.card + Nat.choose L.card 2:= by
  have hpair:= Bipartite.sum_choose_leftDegree_le_choose hfree L R
  calc
    Bipartite.edgeCount E L R =
        ∑ y ∈ R,Bipartite.leftDegree E L y:= rfl
    _ ≤ ∑ y ∈ R,(1 + Nat.choose (Bipartite.leftDegree E L y) 2):= by
      apply Finset.sum_le_sum
      intro y hy
      exact pv _
    _ = R.card + ∑ y ∈ R,
        Nat.choose (Bipartite.leftDegree E L y) 2:= by
      simp [Finset.sum_add_distrib]
    _ ≤ R.card + Nat.choose L.card 2:= Nat.add_le_add_left hpair _
end GammaBound
end Erdos796
namespace Erdos796
open scoped BigOperators
namespace SidonCardBound
noncomputable def bI (N:ℕ):ℝ:= (N:ℝ) ^ (1 / 3:ℝ)
noncomputable def ie (N:ℕ):ℝ:= (N:ℝ) ^ (1 / 2:ℝ)
noncomputable def aZ (N:ℕ):ℝ:= (N:ℝ) ^ (2 / 3:ℝ)
theorem mi {N:ℕ} (hN:0 < N):
    bI N * aZ N = N:= by
  rw [bI,aZ,← Real.rpow_add (by exact_mod_cast hN)]
  norm_num
theorem yT {N:ℕ} (hN:0 < N):
    bI N ^ 2 = aZ N:= by
  rw [bI,aZ,← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity:(0:ℝ) ≤ N)]
  norm_num
theorem sJ {a:ℕ} {t:ℝ}
    (ht:2 ≤ t) (ha0:a ≠ 0) (hat:t < a)
    (hprime:∀ p:ℕ,p.Prime → p ∣ a → (p:ℝ) ≤ t):
    ∃ d:ℕ,d ∣ a ∧ t < d ∧ (d:ℝ) ≤ t ^ 2:= by
  induction a using Nat.strong_induction_on with
  | h a ih =>
      by_cases hasmall:(a:ℝ) ≤ t ^ 2
      · exact ⟨a,dvd_rfl,hat,hasmall⟩
      · have ha1:a ≠ 1:= by
          intro ha
          subst a
          norm_num at hat
          linarith
        obtain ⟨p,hpPrime,hpDvd⟩:= Nat.exists_prime_and_dvd ha1
        let b:= a / p
        have haPos:0 < a:= Nat.pos_of_ne_zero ha0
        have hbLt:b < a:= by
          exact Nat.div_lt_self haPos hpPrime.one_lt
        have hbp:b * p = a:= by
          exact Nat.div_mul_cancel hpDvd
        have hpLe:(p:ℝ) ≤ t:= hprime p hpPrime hpDvd
        have hbPos:0 < b:= by
          by_contra hb
          have hb0:b = 0:= Nat.eq_zero_of_not_pos hb
          rw [hb0,zero_mul] at hbp
          exact ha0 hbp.symm
        have hbNe:b ≠ 0:= Nat.ne_of_gt hbPos
        have hbDvd:b ∣ a:= ⟨p,hbp.symm⟩
        have hbt:t < (b:ℝ):= by
          by_contra hnot
          have hbLe:(b:ℝ) ≤ t:= le_of_not_gt hnot
          have hcast:(a:ℝ) = (b:ℝ) * p:= by exact_mod_cast hbp.symm
          have:(a:ℝ) ≤ t ^ 2:= by
            rw [hcast,pow_two]
            exact mul_le_mul hbLe hpLe (by positivity) (by linarith)
          exact hasmall this
        have hprimeB:∀ q:ℕ,q.Prime → q ∣ b → (q:ℝ) ≤ t:= by
          intro q hqPrime hqDvd
          exact hprime q hqPrime (hqDvd.trans hbDvd)
        obtain ⟨d,hdB,htd,hdSq⟩:=
          ih b hbLt hbNe hbt hprimeB
        exact ⟨d,hdB.trans hbDvd,htd,hdSq⟩
def bD (N a:ℕ):Prop:=
  ∃ p:ℕ,p.Prime ∧ p ∣ a ∧ aZ N < p
theorem s8 {N a:ℕ} (hN:8 ≤ N)
    (haPos:0 < a) (haN:a ≤ N) (hnotLarge:¬bD N a):
    ∃ v u:ℕ,a = v * u ∧ 1 ≤ v ∧ 1 ≤ u ∧
      (v:ℝ) ≤ ie N ∧ (u:ℝ) ≤ aZ N:= by
  have hNpos:0 < N:= by omega
  have hnpos:(0:ℝ) < N:= by exact_mod_cast hNpos
  have htNonneg:0 ≤ bI N:= Real.rpow_nonneg hnpos.le _
  have hsNonneg:0 ≤ aZ N:= Real.rpow_nonneg hnpos.le _
  have htTwo:2 ≤ bI N:= by
    have h8:(8:ℝ) ≤ N:= by exact_mod_cast hN
    have hmono:= Real.rpow_le_rpow (by norm_num:(0:ℝ) ≤ 8) h8
      (by norm_num:(0:ℝ) ≤ (1 / 3:ℝ))
    norm_num [bI] at hmono ⊢
    exact hmono
  have hprimeLe:∀ p:ℕ,p.Prime → p ∣ a →
      (p:ℝ) ≤ aZ N:= by
    intro p hp hpa
    by_contra hpnot
    apply hnotLarge
    exact ⟨p,hp,hpa,lt_of_not_ge hpnot⟩
  by_cases hsmall:(a:ℝ) ≤ aZ N
  · have hhalfOne:(1:ℝ) ≤ ie N:= by
      have hnOne:(1:ℝ) ≤ N:= by exact_mod_cast (show 1 ≤ N by omega)
      exact Real.one_le_rpow hnOne (by norm_num)
    exact ⟨1,a,by simp,by simp,haPos,by simpa using hhalfOne,hsmall⟩
  · have htscale:bI N ≤ aZ N:= by
      rw [← yT hNpos]
      nlinarith
    have hfind:∃ d:ℕ,d ∣ a ∧ (bI N:ℝ) ≤ d ∧
        (d:ℝ) ≤ aZ N:= by
      by_cases hp:∃ p:ℕ,p.Prime ∧ p ∣ a ∧ bI N ≤ p
      · obtain ⟨p,hpPrime,hpDvd,htp⟩:= hp
        exact ⟨p,hpDvd,htp,hprimeLe p hpPrime hpDvd⟩
      · have hprimeT:∀ p:ℕ,p.Prime → p ∣ a →
            (p:ℝ) ≤ bI N:= by
          intro p hpPrime hpDvd
          have hp':= not_exists.mp hp p
          push Not at hp'
          exact (hp' hpPrime hpDvd).le
        have hat:bI N < (a:ℝ):=
          htscale.trans_lt (lt_of_not_ge hsmall)
        obtain ⟨d,hd,htd,hdSq⟩:=
          sJ htTwo (Nat.ne_of_gt haPos) hat hprimeT
        exact ⟨d,hd,htd.le,by simpa [yT hNpos] using hdSq⟩
    obtain ⟨d,hdDvd,htd,hds⟩:= hfind
    let e:= a / d
    have hed:e * d = a:= Nat.div_mul_cancel hdDvd
    have hdPos:0 < d:= by
      have:(0:ℝ) < d:=
        lt_of_lt_of_le (by linarith:(0:ℝ) < bI N) htd
      exact_mod_cast this
    have hePos:0 < e:= by
      by_contra he
      have he0:e = 0:= Nat.eq_zero_of_not_pos he
      rw [he0,zero_mul] at hed
      exact (Nat.ne_of_gt haPos) hed.symm
    have heS:(e:ℝ) ≤ aZ N:= by
      have hea:(e:ℝ) * d = a:= by exact_mod_cast hed
      have haNreal:(a:ℝ) ≤ N:= by exact_mod_cast haN
      have hts:bI N * aZ N = (N:ℝ):=
        mi hNpos
      by_contra heNot
      have hse:aZ N < (e:ℝ):= lt_of_not_ge heNot
      have hprodLt:(N:ℝ) < (e:ℝ) * d:= by
        rw [← hts]
        calc
          bI N * aZ N < bI N * (e:ℝ):=
            mul_lt_mul_of_pos_left hse (by linarith)
          _ ≤ (d:ℝ) * e:=
            mul_le_mul_of_nonneg_right htd (by positivity)
          _ = (e:ℝ) * d:= by ring
      linarith
    let v:= min d e
    let u:= max d e
    have hdOne:1 ≤ d:= hdPos
    have heOne:1 ≤ e:= hePos
    have hvPos:1 ≤ v:= by
      exact le_min hdOne heOne
    have huPos:1 ≤ u:= by
      exact hdOne.trans (le_max_left d e)
    have hprodVU:v * u = a:= by
      rw [min_mul_max]
      simpa [Nat.mul_comm] using hed
    have huS:(u:ℝ) ≤ aZ N:= by
      simp only [u,Nat.cast_max]
      exact max_le hds heS
    have hvSq:(v:ℝ) ^ 2 ≤ (N:ℝ):= by
      have hvd:v ≤ d:= min_le_left _ _
      have hve:v ≤ e:= min_le_right _ _
      have hvdR:(v:ℝ) ≤ d:= by exact_mod_cast hvd
      have hveR:(v:ℝ) ≤ e:= by exact_mod_cast hve
      have hea:(e:ℝ) * d = a:= by exact_mod_cast hed
      have haNreal:(a:ℝ) ≤ N:= by exact_mod_cast haN
      calc
        (v:ℝ) ^ 2 = (v:ℝ) * v:= by ring
        _ ≤ (e:ℝ) * d:=
          mul_le_mul hveR hvdR (by positivity) (by positivity)
        _ = a:= hea
        _ ≤ N:= haNreal
    have hvHalf:(v:ℝ) ≤ ie N:= by
      rw [ie,← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le hvSq
    exact ⟨v,u,hprodVU.symm,hvPos,huPos,hvHalf,huS⟩
def em (E:Finset (ℕ × ℕ)):Finset ℕ:=
  E.image GammaBound.edgeProduct
noncomputable def largePrime (N a:ℕ):ℕ:=
  by
    classical
    exact if h:bD N a then Classical.choose h else 1
theorem tD {N a:ℕ} (h:bD N a):
    (largePrime N a).Prime ∧ largePrime N a ∣ a ∧
      aZ N < largePrime N a:= by
  rw [largePrime,dif_pos h]
  exact Classical.choose_spec h
noncomputable def ts (N a:ℕ):ℕ × ℕ:=
  (a / largePrime N a,largePrime N a)
theorem ns {N a:ℕ} (h:bD N a):
    GammaBound.edgeProduct (ts N a) = a:= by
  rw [GammaBound.edgeProduct,ts]
  exact Nat.div_mul_cancel (tD h).2.1
noncomputable def nR {N a:ℕ} (hN:8 ≤ N)
    (haPos:0 < a) (haN:a ≤ N) (hnot:¬bD N a):
    {vu:ℕ × ℕ //
      a = vu.1 * vu.2 ∧ 1 ≤ vu.1 ∧ 1 ≤ vu.2 ∧
        (vu.1:ℝ) ≤ ie N ∧
        (vu.2:ℝ) ≤ aZ N}:= by
  let hex:= s8 hN haPos haN hnot
  let v:= Classical.choose hex
  let hu:= Classical.choose_spec hex
  let u:= Classical.choose hu
  have hspec:= Classical.choose_spec hu
  exact ⟨(v,u),hspec⟩
noncomputable def dx (N a:ℕ) (hN:8 ≤ N):ℕ × ℕ:=
  by
    classical
    exact if h:0 < a ∧ a ≤ N ∧ ¬bD N a then
      (nR hN h.1 h.2.1 h.2.2).1
    else (1,a)
theorem rQ {N a:ℕ} (hN:8 ≤ N) (haPos:0 < a)
    (haN:a ≤ N) (hnot:¬bD N a):
    a = (dx N a hN).1 * (dx N a hN).2 ∧
      1 ≤ (dx N a hN).1 ∧
      1 ≤ (dx N a hN).2 ∧
      ((dx N a hN).1:ℝ) ≤ ie N ∧
      ((dx N a hN).2:ℝ) ≤ aZ N:= by
  rw [dx,dif_pos ⟨haPos,haN,hnot⟩]
  exact (nR hN haPos haN hnot).2
theorem kn {N a:ℕ} (hN:8 ≤ N) (haPos:0 < a)
    (haN:a ≤ N) (hnot:¬bD N a):
    GammaBound.edgeProduct (dx N a hN) = a:= by
  rw [GammaBound.edgeProduct]
  exact (rQ hN haPos haN hnot).1.symm
noncomputable def vk (N:ℕ) (U:Finset ℕ):Finset ℕ:= by
  classical
  exact U.filter (bD N)
noncomputable def qO (N:ℕ) (U:Finset ℕ):Finset ℕ:= by
  classical
  exact U.filter (fun a => ¬bD N a)
@[simp] theorem mem_largePart {N:ℕ} {U:Finset ℕ} {a:ℕ}:
    a ∈ vk N U ↔ a ∈ U ∧ bD N a:= by
  classical
  simp [vk]
@[simp] theorem mem_balancedPart {N:ℕ} {U:Finset ℕ} {a:ℕ}:
    a ∈ qO N U ↔ a ∈ U ∧ ¬bD N a:= by
  classical
  simp [qO]
noncomputable def cm (N:ℕ) (U:Finset ℕ):Finset (ℕ × ℕ):= by
  classical
  exact (vk N U).image (ts N)
noncomputable def bx (N:ℕ) (U:Finset ℕ) (hN:8 ≤ N):
    Finset (ℕ × ℕ):= by
  classical
  exact (qO N U).image (fun a => dx N a hN)
noncomputable def fV (N:ℕ):Finset ℕ:=
  Finset.Icc 1 ⌊bI N⌋₊
def iG (N:ℕ):Finset ℕ:= Nat.primesLE N
noncomputable def d0 (N:ℕ):Finset ℕ:=
  Finset.Icc 1 ⌊ie N⌋₊
noncomputable def cC (N:ℕ):Finset ℕ:=
  Finset.Icc 1 ⌊aZ N⌋₊
theorem v5 (N:ℕ):
    ((fV N).card:ℝ) ≤ bI N:= by
  have ht:0 ≤ bI N:= Real.rpow_nonneg (by positivity) _
  have hcard:(fV N).card = ⌊bI N⌋₊:= by
    simp [fV]
  rw [hcard]
  exact Nat.floor_le ht
theorem w5 (N:ℕ):
    (iG N).card = Nat.primeCounting N:= by
  exact Nat.primesLE_card_eq_primeCounting N
theorem uu (N:ℕ):
    ((d0 N).card:ℝ) ≤ ie N:= by
  have ht:0 ≤ ie N:= Real.rpow_nonneg (by positivity) _
  have hcard:(d0 N).card = ⌊ie N⌋₊:= by
    simp [d0]
  rw [hcard]
  exact Nat.floor_le ht
theorem t5 (N:ℕ):
    ((cC N).card:ℝ) ≤ aZ N:= by
  have ht:0 ≤ aZ N:= Real.rpow_nonneg (by positivity) _
  have hcard:(cC N).card = ⌊aZ N⌋₊:= by
    simp [cC]
  rw [hcard]
  exact Nat.floor_le ht
theorem tW {N:ℕ} {U:Finset ℕ} (hN:8 ≤ N)
    (hU:U ⊆ ah N) {a:ℕ} (ha:a ∈ vk N U):
    ts N a ∈ fV N ×ˢ iG N:= by
  have ha':= mem_largePart.mp ha
  have haIcc:= mem_positiveIcc.mp (hU ha'.1)
  have hp:= tD ha'.2
  let p:= largePrime N a
  let b:= a / p
  have hNpos:0 < N:= by omega
  have htPos:0 < bI N:= Real.rpow_pos_of_pos (by exact_mod_cast hNpos) _
  have hbp:b * p = a:= Nat.div_mul_cancel hp.2.1
  have hbPos:0 < b:= by
    by_contra hb
    have hb0:b = 0:= Nat.eq_zero_of_not_pos hb
    rw [hb0,zero_mul] at hbp
    omega
  have hbLt:(b:ℝ) < bI N:= by
    by_contra hbnot
    have htb:bI N ≤ (b:ℝ):= le_of_not_gt hbnot
    have hNid:bI N * aZ N = (N:ℝ):=
      mi hNpos
    have hcast:(b:ℝ) * p = a:= by exact_mod_cast hbp
    have hNa:(N:ℝ) < a:= by
      rw [← hNid,← hcast]
      calc
        bI N * aZ N < bI N * (p:ℝ):=
          mul_lt_mul_of_pos_left hp.2.2 htPos
        _ ≤ (b:ℝ) * p:=
          mul_le_mul_of_nonneg_right htb (by positivity)
    have haNreal:(a:ℝ) ≤ N:= by exact_mod_cast haIcc.2
    linarith
  have hbFloor:b ≤ ⌊bI N⌋₊:=
    Nat.le_floor hbLt.le
  have hpLeA:p ≤ a:= Nat.le_of_dvd haIcc.1 hp.2.1
  have hpLeN:p ≤ N:= hpLeA.trans haIcc.2
  apply Finset.mem_product.mpr
  constructor
  · exact Finset.mem_Icc.mpr ⟨hbPos,hbFloor⟩
  · exact Nat.mem_primesLE.mpr ⟨hpLeN,hp.1⟩
theorem sn {N:ℕ} {U:Finset ℕ} (hN:8 ≤ N)
    (hU:U ⊆ ah N) {a:ℕ} (ha:a ∈ qO N U):
    dx N a hN ∈ d0 N ×ˢ cC N:= by
  have ha':= mem_balancedPart.mp ha
  have haIcc:= mem_positiveIcc.mp (hU ha'.1)
  have hs:= rQ hN (by omega) haIcc.2 ha'.2
  have hvFloor:(dx N a hN).1 ≤ ⌊ie N⌋₊:=
    Nat.le_floor hs.2.2.2.1
  have huFloor:(dx N a hN).2 ≤ ⌊aZ N⌋₊:=
    Nat.le_floor hs.2.2.2.2
  apply Finset.mem_product.mpr
  exact ⟨Finset.mem_Icc.mpr ⟨hs.2.1,hvFloor⟩,
    Finset.mem_Icc.mpr ⟨hs.2.2.1,huFloor⟩⟩
theorem gY {S:Finset ℕ} {f:ℕ → ℕ × ℕ}
    (hprod:∀ a ∈ S,GammaBound.edgeProduct (f a) = a):
    Set.InjOn GammaBound.edgeProduct (S.image f:Set (ℕ × ℕ)):= by
  intro e he e' he' heq
  rcases Finset.mem_image.mp he with ⟨a,ha,rfl⟩
  rcases Finset.mem_image.mp he' with ⟨a',ha',rfl⟩
  have haa':a = a':= (hprod a ha).symm.trans (heq.trans (hprod a' ha'))
  subst a'
  rfl
theorem dO (N:ℕ) (U:Finset ℕ):
    Set.InjOn GammaBound.edgeProduct
      (cm N U:Set (ℕ × ℕ)):= by
  rw [cm]
  apply gY
  intro a ha
  exact ns (mem_largePart.mp ha).2
theorem c3 {N:ℕ} (U:Finset ℕ) (hN:8 ≤ N)
    (hU:U ⊆ ah N):
    Set.InjOn GammaBound.edgeProduct
      (bx N U hN:Set (ℕ × ℕ)):= by
  rw [bx]
  apply gY
  intro a ha
  have ha':= mem_balancedPart.mp ha
  have haIcc:= mem_positiveIcc.mp (hU ha'.1)
  exact kn hN (by omega) haIcc.2 ha'.2
theorem iY {N:ℕ} {U:Finset ℕ}:
    ∀ e ∈ cm N U,GammaBound.edgeProduct e ∈ U:= by
  intro e he
  rw [cm] at he
  rcases Finset.mem_image.mp he with ⟨a,ha,rfl⟩
  rw [ns (mem_largePart.mp ha).2]
  exact (mem_largePart.mp ha).1
theorem f3 {N:ℕ} {U:Finset ℕ} (hN:8 ≤ N)
    (hU:U ⊆ ah N):
    ∀ e ∈ bx N U hN,GammaBound.edgeProduct e ∈ U:= by
  intro e he
  rw [bx] at he
  rcases Finset.mem_image.mp he with ⟨a,ha,rfl⟩
  have ha':= mem_balancedPart.mp ha
  have haIcc:= mem_positiveIcc.mp (hU ha'.1)
  rw [kn hN (by omega) haIcc.2 ha'.2]
  exact ha'.1
theorem vD {N:ℕ} {U:Finset ℕ} (hN:8 ≤ N)
    (hU:U ⊆ ah N):
    U.erase 1 ⊆
      em (cm N U) ∪ em (bx N U hN):= by
  intro a ha
  have haU:= (Finset.mem_erase.mp ha).2
  by_cases hlarge:bD N a
  · apply Finset.mem_union_left
    rw [em]
    apply Finset.mem_image.mpr
    refine ⟨ts N a,?_,ns hlarge⟩
    rw [cm]
    exact Finset.mem_image.mpr ⟨a,mem_largePart.mpr ⟨haU,hlarge⟩,rfl⟩
  · apply Finset.mem_union_right
    rw [em]
    apply Finset.mem_image.mpr
    have haIcc:= mem_positiveIcc.mp (hU haU)
    refine ⟨dx N a hN,?_,
      kn hN (by omega) haIcc.2 hlarge⟩
    rw [bx]
    exact Finset.mem_image.mpr
      ⟨a,mem_balancedPart.mpr ⟨haU,hlarge⟩,rfl⟩
structure lc (U:Finset ℕ) where
  cm:Finset (ℕ × ℕ)
  bx:Finset (ℕ × ℕ)
  fV:Finset ℕ
  iG:Finset ℕ
  d0:Finset ℕ
  cC:Finset ℕ
  tC:cm ⊆ fV ×ˢ iG
  qT:bx ⊆ d0 ×ˢ cC
  iY:∀ e ∈ cm,GammaBound.edgeProduct e ∈ U
  f3:∀ e ∈ bx,GammaBound.edgeProduct e ∈ U
  dO:
    Set.InjOn GammaBound.edgeProduct (cm:Set (ℕ × ℕ))
  c3:
    Set.InjOn GammaBound.edgeProduct (bx:Set (ℕ × ℕ))
  covers:U.erase 1 ⊆ em cm ∪ em bx
noncomputable def eT {N:ℕ} (U:Finset ℕ) (hN:8 ≤ N)
    (hU:U ⊆ ah N):lc U where
  cm:= cm N U
  bx:= bx N U hN
  fV:= fV N
  iG:= iG N
  d0:= d0 N
  cC:= cC N
  tC:= by
    intro e he
    rw [cm] at he
    rcases Finset.mem_image.mp he with ⟨a,ha,rfl⟩
    exact tW hN hU ha
  qT:= by
    intro e he
    rw [bx] at he
    rcases Finset.mem_image.mp he with ⟨a,ha,rfl⟩
    exact sn hN hU ha
  iY:= iY
  f3:= f3 hN hU
  dO:= dO N U
  c3:= c3 U hN hU
  covers:= vD hN hU
theorem go
    {U:Finset ℕ} {E:Finset (ℕ × ℕ)}
    (hmem:∀ e ∈ E,GammaBound.edgeProduct e ∈ U)
    (hinj:Set.InjOn GammaBound.edgeProduct (E:Set (ℕ × ℕ)))
    (hSidon:cd U):
    Bipartite.C4Free E:= by
  intro x₁ x₂ y₁ y₂ h11 h12 h21 h22
  let a:= x₁ * y₁
  let b:= x₁ * y₂
  let c:= x₂ * y₁
  let d:= x₂ * y₂
  have ha:a ∈ U:= hmem (x₁,y₁) h11
  have hb:b ∈ U:= hmem (x₁,y₂) h12
  have hc:c ∈ U:= hmem (x₂,y₁) h21
  have hd:d ∈ U:= hmem (x₂,y₂) h22
  have hprod:a * d = b * c:= by
    dsimp [a,b,c,d]
    ring
  rcases hSidon ha hd hb hc hprod with hparallel | hcross
  · right
    have hab:a = b:= hparallel.1
    exact congrArg Prod.snd (hinj h11 h12 hab)
  · left
    have hac:a = c:= hcross.1
    exact congrArg Prod.fst (hinj h11 h21 hac)
theorem gZ {E:Finset (ℕ × ℕ)}
    (hinj:Set.InjOn GammaBound.edgeProduct (E:Set (ℕ × ℕ))):
    (em E).card = E.card:= by
  exact Finset.card_image_iff.mpr hinj
theorem lw
    {E:Finset (ℕ × ℕ)} (hfree:Bipartite.C4Free E)
    (L R:Finset ℕ):
    (Bipartite.edgeCount E L R:ℝ) ≤
      (R.card:ℝ) + (L.card:ℝ) * Real.sqrt (R.card:ℝ):= by
  have hbase:= Bipartite.edgeCount_le_card_add_sqrt hfree L R
  have hL:0 ≤ (L.card:ℝ):= by positivity
  have hR:0 ≤ (R.card:ℝ):= by positivity
  have hsqrtR:0 ≤ Real.sqrt (R.card:ℝ):= Real.sqrt_nonneg _
  have hsqrtR_sq:Real.sqrt (R.card:ℝ) ^ 2 = (R.card:ℝ):=
    Real.sq_sqrt hR
  have hrad:
      Real.sqrt
          (2 * (R.card:ℝ) * (Nat.choose L.card 2:ℝ)) ≤
        (L.card:ℝ) * Real.sqrt (R.card:ℝ):= by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · rw [Nat.cast_choose_two]
      calc
        2 * (R.card:ℝ) *
              ((L.card:ℝ) * ((L.card:ℝ) - 1) / 2) =
            (R.card:ℝ) *
              ((L.card:ℝ) * ((L.card:ℝ) - 1)):= by ring
        _ ≤ (R.card:ℝ) * ((L.card:ℝ) * (L.card:ℝ)):= by
          gcongr
          linarith
        _ = ((L.card:ℝ) * Real.sqrt (R.card:ℝ)) ^ 2:= by
          rw [mul_pow,hsqrtR_sq]
          ring
  linarith
theorem sm {U:Finset ℕ} (C:lc U):
    (U.erase 1).card ≤ C.cm.card + C.bx.card:= by
  calc
    (U.erase 1).card ≤
        (em C.cm ∪ em C.bx).card:=
      Finset.card_le_card C.covers
    _ ≤ (em C.cm).card +
        (em C.bx).card:=
      Finset.card_union_le _ _
    _ = C.cm.card + C.bx.card:= by
      rw [gZ C.dO,
        gZ C.c3]
theorem qC (U:Finset ℕ):
    (U.card:ℝ) - 1 ≤ ((U.erase 1).card:ℝ):= by
  classical
  by_cases h1:1 ∈ U
  · have hcard:= Finset.card_erase_add_one h1
    have hcardReal:((U.erase 1).card:ℝ) + 1 = U.card:= by
      exact_mod_cast hcard
    linarith
  · rw [Finset.erase_eq_of_notMem h1]
    linarith
theorem f9
    {U:Finset ℕ} {N:ℕ} (C:lc U)
    (hSidon:cd U)
    {x y z:ℝ} (hx:0 ≤ x) (hy:0 ≤ y) (_hz:0 ≤ z)
    (hlargeLeft:(C.fV.card:ℝ) ≤ x)
    (hlargeRight:(C.iG.card:ℝ) ≤ Nat.primeCounting N)
    (hbalancedLeft:(C.d0.card:ℝ) ≤ y)
    (hbalancedRight:(C.cC.card:ℝ) ≤ z):
    (U.card:ℝ) - 1 - Nat.primeCounting N ≤
      x ^ 2 / 2 + z + y * Real.sqrt z:= by
  have hlargeFree:Bipartite.C4Free C.cm:=
    go C.iY
      C.dO hSidon
  have hbalancedFree:Bipartite.C4Free C.bx:=
    go C.f3
      C.c3 hSidon
  have hlargeCount:
      (C.cm.card:ℝ) ≤
        (C.iG.card:ℝ) +
          (Nat.choose C.fV.card 2:ℝ):= by
    have hcount:= GammaBound.edgeCount_le_card_add_choose hlargeFree
      C.fV C.iG
    rw [GammaBound.edgeCount_eq_card_of_subset_product C.tC] at hcount
    exact_mod_cast hcount
  have hchoose:
      (Nat.choose C.fV.card 2:ℝ) ≤ x ^ 2 / 2:= by
    rw [Nat.cast_choose_two]
    have hcard_nonneg:0 ≤ (C.fV.card:ℝ):= by positivity
    nlinarith
  have hlarge:
      (C.cm.card:ℝ) ≤
        (Nat.primeCounting N:ℝ) + x ^ 2 / 2:= by
    exact hlargeCount.trans (add_le_add hlargeRight hchoose)
  have hbalancedCount:
      (C.bx.card:ℝ) ≤
        (C.cC.card:ℝ) +
          (C.d0.card:ℝ) *
            Real.sqrt (C.cC.card:ℝ):= by
    rw [← GammaBound.edgeCount_eq_card_of_subset_product C.qT]
    exact lw hbalancedFree
      C.d0 C.cC
  have hsqrt_mono:
      Real.sqrt (C.cC.card:ℝ) ≤ Real.sqrt z:=
    Real.sqrt_le_sqrt hbalancedRight
  have hbalanced:
      (C.bx.card:ℝ) ≤ z + y * Real.sqrt z:= by
    refine hbalancedCount.trans ?_
    gcongr
  have hcoverNat:= sm C
  have hcover:
      ((U.erase 1).card:ℝ) ≤
        (C.cm.card:ℝ) + C.bx.card:= by
    exact_mod_cast hcoverNat
  have herase:= qC U
  linarith
theorem kb
    {U:Finset ℕ} {N:ℕ} (hN:1 ≤ N) (C:lc U)
    (hSidon:cd U)
    (hlargeLeft:
      (C.fV.card:ℝ) ≤ (N:ℝ) ^ (1 / 3:ℝ))
    (hlargeRight:(C.iG.card:ℝ) ≤ Nat.primeCounting N)
    (hbalancedLeft:
      (C.d0.card:ℝ) ≤ (N:ℝ) ^ (1 / 2:ℝ))
    (hbalancedRight:
      (C.cC.card:ℝ) ≤ (N:ℝ) ^ (2 / 3:ℝ)):
    (U.card:ℝ) - 1 - Nat.primeCounting N ≤
      (N:ℝ) ^ (5 / 6:ℝ) +
        (3 / 2:ℝ) * (N:ℝ) ^ (2 / 3:ℝ):= by
  let n:ℝ:= N
  have hn:0 < n:= by
    have hNpos:0 < N:= lt_of_lt_of_le Nat.zero_lt_one hN
    have hNposReal:(0:ℝ) < (N:ℝ):= by exact_mod_cast hNpos
    simpa [n] using hNposReal
  have hcore:= f9 C hSidon
    (x:= n ^ (1 / 3:ℝ)) (y:= n ^ (1 / 2:ℝ))
    (z:= n ^ (2 / 3:ℝ))
    (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hn.le _)
    (Real.rpow_nonneg hn.le _) hlargeLeft hlargeRight hbalancedLeft hbalancedRight
  have hx2:(n ^ (1 / 3:ℝ)) ^ 2 = n ^ (2 / 3:ℝ):= by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hn.le]
    norm_num
  have hsqrt:Real.sqrt (n ^ (2 / 3:ℝ)) = n ^ (1 / 3:ℝ):= by
    rw [Real.sqrt_eq_rpow]
    calc
      (n ^ (2 / 3:ℝ)) ^ (1 / 2:ℝ) =
          n ^ ((2 / 3:ℝ) * (1 / 2:ℝ)):=
        (Real.rpow_mul hn.le _ _).symm
      _ = n ^ (1 / 3:ℝ):= by norm_num
  have hprod:
      n ^ (1 / 2:ℝ) * n ^ (1 / 3:ℝ) = n ^ (5 / 6:ℝ):= by
    rw [← Real.rpow_add hn]
    norm_num
  dsimp [n] at hcore hx2 hsqrt hprod ⊢
  rw [hx2,hsqrt,hprod] at hcore
  linarith
theorem oc {N:ℕ} (hN:8 ≤ N)
    {U:Finset ℕ} (hU:U ⊆ ah N)
    (hSidon:cd U):
    (U.card:ℝ) - 1 - Nat.primeCounting N ≤
      (N:ℝ) ^ (5 / 6:ℝ) +
        (3 / 2:ℝ) * (N:ℝ) ^ (2 / 3:ℝ):= by
  let C:= eT U hN hU
  apply kb (by omega) C hSidon
  · simpa [C,eT,bI] using v5 N
  · simp [C,eT,w5]
  · simpa [C,eT,ie] using uu N
  · simpa [C,eT,aZ] using t5 N
theorem p5 {U:ℕ → Finset ℕ} (hU:Compatible U)
    {j:ℕ} (hj:8 ≤ j):
    ((U j).card:ℝ) - 1 - Nat.primeCounting j ≤
      (j:ℝ) ^ (5 / 6:ℝ) +
        (3 / 2:ℝ) * (j:ℝ) ^ (2 / 3:ℝ):= by
  exact oc hj (hU.1 j)
    (jM hU j)
theorem compatible_fiber_excess_le {U:ℕ → Finset ℕ} (hU:Compatible U)
    {j:ℕ} (hj:8 ≤ j):
    a9 U j ≤
      (j:ℝ) ^ (5 / 6:ℝ) +
        (3 / 2:ℝ) * (j:ℝ) ^ (2 / 3:ℝ):= by
  have h:= p5 hU hj
  simpa [a9,dw,Int.cast_sub,Int.cast_natCast] using h
end SidonCardBound
end Erdos796
namespace Erdos796
noncomputable def aH (B:ℕ → ℝ) (k:ℕ):ℝ:=
  cofactorWeight (k + 1) * B (k + 1)
theorem m5 {U:ℕ → Finset ℕ}
    {B:ℕ → ℝ} (hB:∀ j:ℕ,a9 U j ≤ B j) (k:ℕ):
    aI U k ≤ aH B k:= by
  rw [aI,aH]
  exact mul_le_mul_of_nonneg_left (hB (k + 1))
    (ew (k + 1))
theorem kL {U:ℕ → Finset ℕ} {B:ℕ → ℝ}
    (hU:bF U)
    (hB:∀ j:ℕ,a9 U j ≤ B j)
    (hSummable:Summable (aH B)):
    aC U ≤ ∑' k:ℕ,aH B k:= by
  rw [aC]
  exact Summable.tsum_le_tsum
    (m5 hB)
    hU hSummable
theorem cG {B:ℕ → ℝ}
    (hBound:∀ (U:ℕ → Finset ℕ),Compatible U →
      ∀ j:ℕ,a9 U j ≤ B j)
    (hSummable:Summable (aH B)):
    BddAbove g0:= by
  refine ⟨∑' k:ℕ,aH B k,?_⟩
  intro x hx
  rcases hx with ⟨U,hCompat,hValue,rfl⟩
  exact kL hValue (hBound U hCompat) hSummable
end Erdos796
namespace Erdos796
noncomputable def cp (j:ℕ):ℝ:=
  3 * (j:ℝ) ^ (5 / 6:ℝ)
theorem oW (j:ℕ):0 ≤ cp j:= by
  rw [cp]
  positivity
theorem oA (k:ℕ):
    0 ≤ aH cp k:= by
  rw [aH]
  exact mul_nonneg (ew _) (oW _)
theorem mB (k:ℕ):
    aH cp k ≤
      3 * (1 / |(k:ℝ) + 1| ^ (7 / 6:ℝ)):= by
  let x:ℝ:= (k:ℝ) + 1
  have hx:0 < x:= by positivity
  have hx1:0 < x + 1:= by positivity
  have hden:0 < x * (x + 1):= mul_pos hx hx1
  have hpow:0 < x ^ (7 / 6:ℝ):= Real.rpow_pos_of_pos hx _
  have hpowadd:
      x ^ (5 / 6:ℝ) * x ^ (7 / 6:ℝ) = x ^ (2:ℝ):= by
    rw [← Real.rpow_add hx]
    norm_num
  have hsquare:x ^ (2:ℝ) = x * x:= by
    calc
      x ^ (2:ℝ) = x ^ (2:ℕ):= Real.rpow_natCast x 2
      _ = x * x:= pow_two x
  change
    (1 / (((k + 1:ℕ):ℝ) * ((k + 1 + 1:ℕ):ℝ))) *
        (3 * (((k + 1:ℕ):ℝ) ^ (5 / 6:ℝ))) ≤ _
  push_cast
  rw [abs_of_pos hx]
  change (1 / (x * (x + 1))) * (3 * x ^ (5 / 6:ℝ)) ≤
    3 * (1 / x ^ (7 / 6:ℝ))
  rw [one_div,one_div]
  rw [show (x * (x + 1))⁻¹ * (3 * x ^ (5 / 6:ℝ)) =
      (3 * x ^ (5 / 6:ℝ)) / (x * (x + 1)) by ring]
  change (3 * x ^ (5 / 6:ℝ)) / (x * (x + 1)) ≤
    3 / x ^ (7 / 6:ℝ)
  rw [div_le_div_iff₀ hden hpow]
  rw [mul_assoc,hpowadd,hsquare]
  nlinarith
theorem gH:
    Summable (aH cp):= by
  have hp:Summable
      (fun k:ℕ => 1 / |(k:ℝ) + 1| ^ (7 / 6:ℝ)):=
    (Real.summable_one_div_nat_add_rpow 1 (7 / 6:ℝ)).2 (by norm_num)
  have h3:Summable
      (fun k:ℕ => 3 * (1 / |(k:ℝ) + 1| ^ (7 / 6:ℝ))):=
    hp.mul_left 3
  exact Summable.of_nonneg_of_le
    oA mB h3
end Erdos796
namespace Erdos796.Certificate
open scoped BigOperators
inductive rM
  | A | B | C | D | E | F | G
  deriving DecidableEq,Repr
end Erdos796.Certificate
namespace Erdos796
open scoped BigOperators
end Erdos796
namespace Erdos796
end Erdos796
namespace Erdos796
noncomputable def aK (j:ℕ):ℝ:=
  (j:ℝ) ^ (5 / 6:ℝ) + (3 / 2:ℝ) * (j:ℝ) ^ (2 / 3:ℝ)
noncomputable def cS (j:ℕ):ℝ:=
  if j < 8 then (j:ℝ) else aK j
theorem tE {U:ℕ → Finset ℕ} (hU:Compatible U) (j:ℕ):
    a9 U j ≤ (j:ℝ):= by
  have hcardNat:(U j).card ≤ j:= by
    have hsub:= Finset.card_le_card (hU.1 j)
    simpa [ah] using hsub
  have hcard:((U j).card:ℝ) ≤ (j:ℝ):= by
    exact_mod_cast hcardNat
  have hprime:0 ≤ (Nat.primeCounting j:ℝ):= by positivity
  have hreal:
      ((U j).card:ℝ) - 1 - (Nat.primeCounting j:ℝ) ≤ (j:ℝ):= by
    linarith
  simpa [a9,dw,Int.cast_sub,Int.cast_natCast] using hreal
theorem eO
    (U:ℕ → Finset ℕ) (hU:Compatible U) (j:ℕ):
    a9 U j ≤ cS j:= by
  by_cases hj:8 ≤ j
  · have hnot:¬j < 8:= by omega
    rw [cS,if_neg hnot]
    exact SidonCardBound.compatible_fiber_excess_le hU hj
  · have hjlt:j < 8:= by omega
    rw [cS,if_pos hjlt]
    exact tE hU j
theorem pr (j:ℕ):
    0 ≤ aK j:= by
  rw [aK]
  positivity
theorem cX {j:ℕ} (hj:1 ≤ j):
    aK j ≤ cp j:= by
  have hjReal:(1:ℝ) ≤ (j:ℝ):= by exact_mod_cast hj
  have hpowers:
      (j:ℝ) ^ (2 / 3:ℝ) ≤ (j:ℝ) ^ (5 / 6:ℝ):=
    Real.rpow_le_rpow_of_exponent_le hjReal (by norm_num)
  rw [aK,cp]
  calc
    (j:ℝ) ^ (5 / 6:ℝ) +
          (3 / 2:ℝ) * (j:ℝ) ^ (2 / 3:ℝ) ≤
        (j:ℝ) ^ (5 / 6:ℝ) +
          (3 / 2:ℝ) * (j:ℝ) ^ (5 / 6:ℝ):= by
      gcongr
    _ ≤ 3 * (j:ℝ) ^ (5 / 6:ℝ):= by
      have hnonneg:0 ≤ (j:ℝ) ^ (5 / 6:ℝ):= by positivity
      linarith
theorem gk (k:ℕ):
    0 ≤ aH aK k:= by
  rw [aH]
  exact mul_nonneg (ew _) (pr _)
theorem lM (k:ℕ):
    aH aK k ≤
      aH cp k:= by
  rw [aH,aH]
  exact mul_le_mul_of_nonneg_left
    (cX (Nat.succ_le_succ (Nat.zero_le k)))
    (ew _)
theorem fI:
    Summable (aH aK):= by
  exact Summable.of_nonneg_of_le gk
    lM gH
theorem gR:
    aH aK =ᶠ[Filter.atTop]
      aH cS:= by
  filter_upwards [Filter.eventually_ge_atTop 7] with k hk
  have hnot:¬k + 1 < 8:= by omega
  simp [aH,cS,hnot]
theorem nW:
    Summable (aH cS):=
  fI.congr_atTop
    gR
theorem kl:BddAbove g0:=
  cG
    eO nW
end Erdos796
namespace Erdos796
open scoped BigOperators
noncomputable def db (n:ℕ) (U:ℕ → Finset ℕ):ℝ:=
  ∑ j ∈ Finset.Icc 1 n.sqrt,
    (ao n j:ℝ) * a9 U j
theorem sg (U:ℕ → Finset ℕ) (j:ℕ):
    a9 U j =
      ((U j).card:ℝ) - 1 - (Nat.primeCounting j:ℝ):= by
  simp [a9,dw,Int.cast_sub,Int.cast_natCast]
theorem iT
    (n:ℕ) (U:ℕ → Finset ℕ):
    (bd n U:ℝ) - (eF n:ℝ) = db n U:= by
  rw [bd,eF,db]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [sg]
  ring
theorem eX
    (n:ℕ) (U:ℕ → Finset ℕ):
    ((bd n U:ℝ) - (eF n:ℝ)) / ac n =
      db n U / ac n:= by
  rw [iT]
end Erdos796
namespace Erdos796
open Filter Topology
open scoped BigOperators Nat.Prime
noncomputable def fp (U:ℕ → Finset ℕ) (j:ℕ):ℝ:=
  max (a9 U j) 0
theorem vb (U:ℕ → Finset ℕ) (j:ℕ):
    a9 U j ≤ fp U j:=
  le_max_left _ _
theorem oz (U:ℕ → Finset ℕ) (j:ℕ):
    0 ≤ fp U j:=
  le_max_right _ _
def a5 (K:ℕ):Finset ℕ:=
  Finset.Ico K (2 * K)
def fl (n K:ℕ):Finset ℕ:=
  (ak n).filter fun q => n / q ∈ a5 K
@[simp] theorem mem_dyadicBlockPrimes {n K q:ℕ}:
    q ∈ fl n K ↔
      q ∈ ak n ∧ n / q ∈ a5 K:= by
  exact Finset.mem_filter
theorem mP (n j:ℕ):
    ao n j =
      ((ak n).filter fun q => n / q = j).card:= by
  simp only [ao,ak]
  congr 1
  ext q
  simp [and_assoc,and_left_comm,and_comm]
theorem nX (n K:ℕ):
    (∑ j ∈ a5 K,ao n j) =
      (fl n K).card:= by
  classical
  let S:= fl n K
  have hmaps:∀ q ∈ S,n / q ∈ a5 K:= by
    intro q hq
    exact (Finset.mem_filter.mp hq).2
  calc
    ∑ j ∈ a5 K,ao n j =
        ∑ j ∈ a5 K,
          ∑ q ∈ S with n / q = j,1:= by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mP]
      simp only [Finset.sum_const,smul_eq_mul,mul_one]
      apply congrArg Finset.card
      apply Finset.ext
      intro q
      constructor
      · intro hq
        have hq':= Finset.mem_filter.mp hq
        apply Finset.mem_filter.mpr
        refine ⟨?_,hq'.2⟩
        show q ∈ S
        exact mem_dyadicBlockPrimes.mpr
          ⟨hq'.1,by simpa [hq'.2] using hj⟩
      · intro hq
        have hq':= Finset.mem_filter.mp hq
        have hS:q ∈ fl n K:= by exact hq'.1
        exact Finset.mem_filter.mpr
          ⟨(mem_dyadicBlockPrimes.mp hS).1,hq'.2⟩
    _ = ∑ q ∈ S,1:=
      Finset.sum_fiberwise_of_maps_to' hmaps (fun _ => 1)
    _ = S.card:= by simp
    _ = (fl n K).card:= rfl
theorem mK {n K:ℕ} (hK:0 < K):
    fl n K ⊆ Nat.primesLE (n / K):= by
  intro q hq
  have hq':= Finset.mem_filter.mp hq
  have hlarge:= mem_largePrimes.mp hq'.1
  have hblock:K ≤ n / q:= (Finset.mem_Ico.mp hq'.2).1
  have hmul:K * q ≤ n:=
    (Nat.le_div_iff_mul_le hlarge.2.2.pos).mp hblock
  have hqle:q ≤ n / K:=
    (Nat.le_div_iff_mul_le hK).mpr (by simpa [Nat.mul_comm] using hmul)
  exact Nat.mem_primesLE.mpr ⟨hqle,hlarge.2.2⟩
theorem jy {n K:ℕ} (hK:0 < K):
    (∑ j ∈ a5 K,ao n j) ≤
      Nat.primeCounting (n / K):= by
  rw [nX]
  simpa only [Nat.primesLE_card_eq_primeCounting] using
    Finset.card_le_card (mK hK)
noncomputable def bf
    (n K:ℕ) (U:ℕ → Finset ℕ):ℝ:=
  ∑ j ∈ a5 K,
    (ao n j:ℝ) * fp U j
theorem ky
    {U:ℕ → Finset ℕ} (hU:Compatible U) {j:ℕ} (hj:8 ≤ j):
    fp U j ≤ cp j:= by
  apply max_le
  · exact (SidonCardBound.compatible_fiber_excess_le hU hj).trans
      (cX (by omega))
  · exact oW j
theorem ka
    {U:ℕ → Finset ℕ} (hU:Compatible U) {K j:ℕ}
    (hK:8 ≤ K) (hj:j ∈ a5 K):
    fp U j ≤ 6 * (K:ℝ) ^ (5 / 6:ℝ):= by
  have hjBounds:= Finset.mem_Ico.mp hj
  have hj8:8 ≤ j:= hK.trans hjBounds.1
  have hjle:j ≤ 2 * K:= hjBounds.2.le
  have hfirst:fp U j ≤ 3 * (j:ℝ) ^ (5 / 6:ℝ):= by
    simpa [cp] using ky hU hj8
  have hmono:
      (j:ℝ) ^ (5 / 6:ℝ) ≤
        ((2 * K:ℕ):ℝ) ^ (5 / 6:ℝ):= by
    apply Real.rpow_le_rpow
    · positivity
    · exact_mod_cast hjle
    · norm_num
  have htwo:(2:ℝ) ^ (5 / 6:ℝ) ≤ 2:=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hKpow:0 ≤ (K:ℝ) ^ (5 / 6:ℝ):= by positivity
  calc
    fp U j ≤ 3 * (j:ℝ) ^ (5 / 6:ℝ):= hfirst
    _ ≤ 3 * ((2 * K:ℕ):ℝ) ^ (5 / 6:ℝ):= by gcongr
    _ = 3 * ((2:ℝ) ^ (5 / 6:ℝ) *
        (K:ℝ) ^ (5 / 6:ℝ)):= by
      norm_num only [Nat.cast_mul,Nat.cast_ofNat]
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ 6 * (K:ℝ) ^ (5 / 6:ℝ):= by
      nlinarith [mul_le_mul_of_nonneg_right htwo hKpow]
theorem ta
    {U:ℕ → Finset ℕ} (hU:Compatible U) {n K:ℕ} (hK:8 ≤ K):
    bf n K U ≤
      6 * (Nat.primeCounting (n / K):ℝ) *
        (K:ℝ) ^ (5 / 6:ℝ):= by
  let C:ℝ:= 6 * (K:ℝ) ^ (5 / 6:ℝ)
  have hC:0 ≤ C:= by
    dsimp [C]
    positivity
  have hpoint:∀ j ∈ a5 K,
      (ao n j:ℝ) * fp U j ≤
        (ao n j:ℝ) * C:= by
    intro j hj
    exact mul_le_mul_of_nonneg_left
      (by simpa [C] using ka hU hK hj)
      (by positivity)
  have hsum:bf n K U ≤
      (∑ j ∈ a5 K,(ao n j:ℝ)) * C:= by
    unfold bf
    calc
      (∑ j ∈ a5 K,
          (ao n j:ℝ) * fp U j) ≤
          ∑ j ∈ a5 K,
            (ao n j:ℝ) * C:=
        Finset.sum_le_sum hpoint
      _ = (∑ j ∈ a5 K,
          (ao n j:ℝ)) * C:= by
        rw [Finset.sum_mul]
  have hcountNat:= jy
    (n:= n) (K:= K) (by omega)
  have hcount:
      (∑ j ∈ a5 K,(ao n j:ℝ)) ≤
        (Nat.primeCounting (n / K):ℝ):= by
    exact_mod_cast hcountNat
  calc
    bf n K U ≤
        (∑ j ∈ a5 K,
          (ao n j:ℝ)) * C:= hsum
    _ ≤ (Nat.primeCounting (n / K):ℝ) * C:=
      mul_le_mul_of_nonneg_right hcount hC
    _ = 6 * (Nat.primeCounting (n / K):ℝ) *
        (K:ℝ) ^ (5 / 6:ℝ):= by
      dsimp [C]
      ring
noncomputable def bm:ℝ:=
  (2:ℝ) ^ (-(1 / 6:ℝ))
theorem g9:0 ≤ bm:= by
  rw [bm]
  positivity
theorem hD:bm < 1:= by
  rw [bm]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
theorem pS (K R:ℕ) (hK:0 < K):
    (∑ r ∈ Finset.range R,
        (((2 ^ r) * K:ℕ):ℝ) ^ (-(1 / 6:ℝ))) ≤
      (K:ℝ) ^ (-(1 / 6:ℝ)) *
        (1 - bm)⁻¹:= by
  have hterm:∀ r:ℕ,
      ((((2 ^ r) * K:ℕ):ℝ) ^ (-(1 / 6:ℝ))) =
        (K:ℝ) ^ (-(1 / 6:ℝ)) * bm ^ r:= by
    intro r
    norm_num only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_pow_comm (by norm_num:(0:ℝ) ≤ 2)]
    rw [bm]
    ring
  rw [Finset.sum_congr rfl (fun r _ => hterm r),← Finset.mul_sum]
  have hsummable:Summable (fun r:ℕ => bm ^ r):=
    summable_geometric_of_lt_one g9 hD
  have hfinite:
      (∑ r ∈ Finset.range R,bm ^ r) ≤
        ∑' r:ℕ,bm ^ r:=
    hsummable.sum_le_tsum (Finset.range R)
      (fun r _ => pow_nonneg g9 r)
  calc
    (K:ℝ) ^ (-(1 / 6:ℝ)) *
        ∑ r ∈ Finset.range R,bm ^ r ≤
      (K:ℝ) ^ (-(1 / 6:ℝ)) *
        ∑' r:ℕ,bm ^ r:= by
          gcongr
    _ = (K:ℝ) ^ (-(1 / 6:ℝ)) *
        (1 - bm)⁻¹:= by
      rw [tsum_geometric_of_lt_one g9
        hD]
theorem gu
    {U:ℕ → Finset ℕ} (hU:Compatible U) {n K:ℕ} (hK:8 ≤ K)
    {C:ℝ}
    (hprime:(Nat.primeCounting (n / K):ℝ) ≤
      C * ac n / (K:ℝ)):
    bf n K U ≤
      6 * C * ac n *
        (K:ℝ) ^ (-(1 / 6:ℝ)):= by
  have hbasic:= ta hU hK (n:= n)
  have hKpos:(0:ℝ) < (K:ℝ):= by positivity
  have hKpow:0 ≤ (K:ℝ) ^ (5 / 6:ℝ):= by positivity
  have hmul:= mul_le_mul_of_nonneg_right hprime hKpow
  calc
    bf n K U ≤
        6 * (Nat.primeCounting (n / K):ℝ) *
          (K:ℝ) ^ (5 / 6:ℝ):= hbasic
    _ ≤ 6 * (C * ac n / (K:ℝ)) *
          (K:ℝ) ^ (5 / 6:ℝ):= by nlinarith
    _ = 6 * C * ac n *
          (K:ℝ) ^ (-(1 / 6:ℝ)):= by
      rw [show -(1 / 6:ℝ) = 5 / 6 - 1 by norm_num,
        Real.rpow_sub_one hKpos.ne']
      field_simp
theorem fD
    {U:ℕ → Finset ℕ} (hU:Compatible U)
    {n K R:ℕ} (hK:8 ≤ K) {C:ℝ} (hC:0 ≤ C)
    (hscale:0 ≤ ac n)
    (hprime:∀ r < R,
      (Nat.primeCounting (n / ((2 ^ r) * K)):ℝ) ≤
        C * ac n / (((2 ^ r) * K:ℕ):ℝ)):
    (∑ r ∈ Finset.range R,
        bf n ((2 ^ r) * K) U) ≤
      6 * C * ac n *
        ((K:ℝ) ^ (-(1 / 6:ℝ)) *
          (1 - bm)⁻¹):= by
  have hpoint:∀ r ∈ Finset.range R,
      bf n ((2 ^ r) * K) U ≤
        6 * C * ac n *
          (((2 ^ r) * K:ℕ):ℝ) ^ (-(1 / 6:ℝ)):= by
    intro r hr
    have hKr:8 ≤ (2 ^ r) * K:= by
      have hpowpos:0 < 2 ^ r:= by positivity
      nlinarith
    exact gu hU hKr
      (hprime r (Finset.mem_range.mp hr))
  have hfactor:0 ≤ 6 * C * ac n:= by positivity
  calc
    (∑ r ∈ Finset.range R,
        bf n ((2 ^ r) * K) U) ≤
      ∑ r ∈ Finset.range R,
        6 * C * ac n *
          (((2 ^ r) * K:ℕ):ℝ) ^ (-(1 / 6:ℝ)):=
      Finset.sum_le_sum hpoint
    _ = (6 * C * ac n) *
        ∑ r ∈ Finset.range R,
          (((2 ^ r) * K:ℕ):ℝ) ^ (-(1 / 6:ℝ)):= by
      rw [Finset.mul_sum]
    _ ≤ (6 * C * ac n) *
        ((K:ℝ) ^ (-(1 / 6:ℝ)) *
          (1 - bm)⁻¹):= by
      exact mul_le_mul_of_nonneg_left
        (pS K R (by omega)) hfactor
    _ = 6 * C * ac n *
        ((K:ℝ) ^ (-(1 / 6:ℝ)) *
          (1 - bm)⁻¹):= rfl
noncomputable def cN:ℝ:=
  3 * (Real.log 4 + 1)
theorem i1:0 ≤ cN:= by
  rw [cN]
  positivity
theorem jK:
    ∀ᶠ n:ℕ in atTop,∀ K:ℕ,0 < K → K ≤ n.sqrt →
      (Nat.primeCounting (n / K):ℝ) ≤
        cN * ac n / (K:ℝ):= by
  have hcheb:=
    Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num)
  rcases (eventually_atTop.1 hcheb) with ⟨x₀,hx₀⟩
  have hsqrtLarge:∀ᶠ n:ℕ in atTop,x₀ ≤ (n.sqrt:ℝ):=
    b8.eventually (eventually_ge_atTop x₀)
  filter_upwards [eventually_ge_atTop 9,hsqrtLarge,
    ca] with n hn hsqrtX hlog K hK hKsqrt
  let m:= n / K
  have hsqrt3:3 ≤ n.sqrt:= by
    rw [Nat.le_sqrt]
    omega
  have hmge:n.sqrt ≤ m:= by
    apply (Nat.le_div_iff_mul_le hK).mpr
    have hmul:n.sqrt * K ≤ n.sqrt * n.sqrt:=
      Nat.mul_le_mul_left n.sqrt hKsqrt
    exact hmul.trans (Nat.sqrt_le n)
  have hm3:3 ≤ m:= hsqrt3.trans hmge
  have hmX:x₀ ≤ (m:ℝ):=
    hsqrtX.trans (by exact_mod_cast hmge)
  have hpi:(Nat.primeCounting m:ℝ) ≤
      (Real.log 4 + 1) * (m:ℝ) / Real.log (m:ℝ):= by
    simpa using hx₀ (m:ℝ) hmX
  have hA:0 ≤ Real.log 4 + 1:= by positivity
  have hlogn:0 < Real.log (n:ℝ):=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogm:0 < Real.log (m:ℝ):=
    Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hlogsqrt_le_logm:
      Real.log (n.sqrt:ℝ) ≤ Real.log (m:ℝ):=
    Real.log_le_log (by positivity) (by exact_mod_cast hmge)
  have hlognm:Real.log (n:ℝ) ≤ 3 * Real.log (m:ℝ):=
    hlog.trans (mul_le_mul_of_nonneg_left hlogsqrt_le_logm (by norm_num))
  have hratio:
      (m:ℝ) / Real.log (m:ℝ) ≤
        (3 * (m:ℝ)) / Real.log (n:ℝ):= by
    have hmnonneg:(0:ℝ) ≤ (m:ℝ):= by positivity
    rw [div_le_div_iff₀ hlogm hlogn]
    nlinarith [mul_le_mul_of_nonneg_left hlognm hmnonneg]
  have hmK:m * K ≤ n:= by
    simpa [m] using Nat.div_mul_le_self n K
  have hmReal:(m:ℝ) ≤ (n:ℝ) / (K:ℝ):= by
    rw [le_div_iff₀ (by positivity:(0:ℝ) < (K:ℝ))]
    exact_mod_cast hmK
  calc
    (Nat.primeCounting (n / K):ℝ) =
        (Nat.primeCounting m:ℝ):= rfl
    _ ≤ (Real.log 4 + 1) * (m:ℝ) / Real.log (m:ℝ):= hpi
    _ = (Real.log 4 + 1) *
        ((m:ℝ) / Real.log (m:ℝ)):= by ring
    _ ≤ (Real.log 4 + 1) *
        ((3 * (m:ℝ)) / Real.log (n:ℝ)):=
      mul_le_mul_of_nonneg_left hratio hA
    _ ≤ (Real.log 4 + 1) *
        ((3 * ((n:ℝ) / (K:ℝ))) / Real.log (n:ℝ)):= by
      gcongr
    _ = cN * ac n / (K:ℝ):= by
      rw [cN,ac]
      field_simp
noncomputable def a2:ℝ:=
  6 * cN * (1 - bm)⁻¹
theorem pY:0 ≤ a2:= by
  have hden:0 < 1 - bm:=
    sub_pos.mpr hD
  rw [a2]
  exact mul_nonneg (mul_nonneg (by norm_num) i1)
    (le_of_lt (inv_pos.mpr hden))
theorem kw:
    ∀ᶠ n:ℕ in atTop,
      ∀ (U:ℕ → Finset ℕ),Compatible U →
      ∀ K R:ℕ,8 ≤ K →
        (∀ r < R,(2 ^ r) * K ≤ n.sqrt) →
        (∑ r ∈ Finset.range R,
            bf n ((2 ^ r) * K) U) ≤
          a2 * ac n *
            (K:ℝ) ^ (-(1 / 6:ℝ)):= by
  filter_upwards [jK,
    eventually_ge_atTop 9] with n huniform hn U hU K R hK hblocks
  have hscale:0 ≤ ac n:= by
    rw [ac]
    positivity
  have hsum:= fD hU hK
    i1 hscale
    (fun r hr => huniform ((2 ^ r) * K) (by positivity) (hblocks r hr))
  calc
    (∑ r ∈ Finset.range R,
        bf n ((2 ^ r) * K) U) ≤
      6 * cN * ac n *
        ((K:ℝ) ^ (-(1 / 6:ℝ)) *
          (1 - bm)⁻¹):= hsum
    _ = a2 * ac n *
        (K:ℝ) ^ (-(1 / 6:ℝ)):= by
      rw [a2]
      ring
theorem f8:
    ∀ᶠ n:ℕ in atTop,
      ∀ (U:ℕ → Finset ℕ),Compatible U →
      ∀ K R:ℕ,8 ≤ K →
        (∀ r < R,(2 ^ r) * K ≤ n.sqrt) →
        (∑ r ∈ Finset.range R,
            bf n ((2 ^ r) * K) U) /
              ac n ≤
          a2 *
            (K:ℝ) ^ (-(1 / 6:ℝ)):= by
  filter_upwards [kw,
    eventually_ge_atTop 9] with n hsum hn U hU K R hK hblocks
  have hscale:0 < ac n:= by
    rw [ac]
    exact div_pos (by positivity)
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  rw [div_le_iff₀ hscale]
  have h:= hsum U hU K R hK hblocks
  nlinarith
theorem f4:
    Tendsto
      (fun K:ℕ => a2 *
        (K:ℝ) ^ (-(1 / 6:ℝ)))
      atTop (nhds 0):= by
  have hpow:Tendsto
      (fun K:ℕ => (K:ℝ) ^ (-(1 / 6:ℝ)))
      atTop (nhds 0):=
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 1 / 6 by norm_num)).comp
      tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.mul hpow
theorem ll
    (n K R:ℕ) (U:ℕ → Finset ℕ):
    (∑ r ∈ Finset.range R,
        bf n ((2 ^ r) * K) U) =
      ∑ j ∈ Finset.Ico K ((2 ^ R) * K),
        (ao n j:ℝ) * fp U j:= by
  induction R with
  | zero => simp
  | succ R ih =>
      rw [Finset.sum_range_succ,ih]
      rw [show bf n ((2 ^ R) * K) U =
          ∑ j ∈ Finset.Ico ((2 ^ R) * K) ((2 ^ (R + 1)) * K),
            (ao n j:ℝ) * fp U j by
        rw [bf,a5,pow_succ]
        congr 2
        simp [Nat.mul_comm,Nat.mul_left_comm]]
      rw [Finset.sum_Ico_consecutive]
      · have hpow:(1:ℕ) ≤ 2 ^ R:= one_le_pow₀ (by omega)
        simpa using Nat.mul_le_mul_right K hpow
      · rw [pow_succ]
        have hdouble:2 ^ R ≤ (2 ^ R) * 2:= by omega
        exact Nat.mul_le_mul_right K hdouble
theorem va (K x:ℕ) (hK:0 < K):
    ∃ R:ℕ,(∀ r < R,(2 ^ r) * K ≤ x) ∧ x < (2 ^ R) * K:= by
  have hexPow:∃ R:ℕ,x < 2 ^ R:=
    pow_unbounded_of_one_lt x (by norm_num:(1:ℕ) < 2)
  have hex:∃ R:ℕ,x < (2 ^ R) * K:= by
    obtain ⟨R,hR⟩:= hexPow
    have hmul:2 ^ R ≤ (2 ^ R) * K:= by
      have hKone:1 ≤ K:= hK
      simpa using Nat.mul_le_mul_left (2 ^ R) hKone
    exact ⟨R,hR.trans_le hmul⟩
  let R:= Nat.find hex
  refine ⟨R,?_,Nat.find_spec hex⟩
  intro r hr
  exact Nat.le_of_not_gt (Nat.find_min hex hr)
noncomputable def cg
    (n K:ℕ) (U:ℕ → Finset ℕ):ℝ:=
  ∑ j ∈ Finset.Ico K (n.sqrt + 1),
    (ao n j:ℝ) * fp U j
theorem jL:
    ∀ᶠ n:ℕ in atTop,
      ∀ (U:ℕ → Finset ℕ),Compatible U →
      ∀ K R:ℕ,8 ≤ K →
        (∀ r < R,(2 ^ r) * K ≤ n.sqrt) →
        (∑ j ∈ Finset.Ico K ((2 ^ R) * K),
            (ao n j:ℝ) * fp U j) /
              ac n ≤
          a2 *
            (K:ℝ) ^ (-(1 / 6:ℝ)):= by
  filter_upwards [f8] with
    n hn U hU K R hK hblocks
  rw [← ll]
  exact hn U hU K R hK hblocks
theorem d4:
    ∀ᶠ n:ℕ in atTop,
      ∀ (U:ℕ → Finset ℕ),Compatible U →
      ∀ K:ℕ,8 ≤ K →
        cg n K U / ac n ≤
          a2 *
            (K:ℝ) ^ (-(1 / 6:ℝ)):= by
  filter_upwards [jL,
    eventually_ge_atTop 9] with n hinterval hn U hU K hK
  have hscale:0 < ac n:= by
    rw [ac]
    exact div_pos (by positivity)
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  by_cases hKsqrt:K ≤ n.sqrt
  · obtain ⟨R,hblocks,hcover⟩:= va K n.sqrt (by omega)
    have hsub:Finset.Ico K (n.sqrt + 1) ⊆
        Finset.Ico K ((2 ^ R) * K):= by
      intro j hj
      have hj':= Finset.mem_Ico.mp hj
      exact Finset.mem_Ico.mpr ⟨hj'.1,hj'.2.trans_le (by omega)⟩
    have hsumle:cg n K U ≤
        ∑ j ∈ Finset.Ico K ((2 ^ R) * K),
          (ao n j:ℝ) * fp U j:= by
      unfold cg
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => mul_nonneg (by positivity) (oz U j))
    have hdivle:cg n K U / ac n ≤
        (∑ j ∈ Finset.Ico K ((2 ^ R) * K),
          (ao n j:ℝ) * fp U j) /
            ac n:=
      (div_le_div_iff_of_pos_right hscale).mpr hsumle
    exact hdivle.trans (hinterval U hU K R hK hblocks)
  · have hend:n.sqrt + 1 ≤ K:= by omega
    rw [cg,Finset.Ico_eq_empty_of_le hend]
    simp only [Finset.sum_empty,zero_div]
    exact mul_nonneg pY (by positivity)
end Erdos796
namespace Erdos796
open Filter Topology
open scoped BigOperators
noncomputable def bl (J:ℕ) (U:ℕ → Finset ℕ):ℝ:=
  ∑ k ∈ Finset.range J,aI U k
theorem kA
    {J k:ℕ} {U:ℕ → Finset ℕ} (hk:k < J):
    aI (ai J U) k = aI U k:= by
  have hle:k + 1 ≤ J:= by omega
  rw [aI,aI]
  congr 1
  simp [a9,dw,canonicalExtension_of_le hle]
theorem kZ
    (J:ℕ) (U:ℕ → Finset ℕ):
    bl J (ai J U) = bl J U:= by
  rw [bl,bl]
  apply Finset.sum_congr rfl
  intro k hk
  exact kA (Finset.mem_range.mp hk)
theorem k3
    {J:ℕ} {U:ℕ → Finset ℕ} (hU:a8 J U)
    (k:ℕ):
    aI (ai J U) (k + J) =
      a9 U J * cofactorWeight (J + 1 + k):= by
  have hgt:J < k + J + 1:= by omega
  have hsubset:U J ⊆ ah J:= hU.1 J le_rfl
  rw [aI]
  change cofactorWeight (k + J + 1) *
      a9 (ai J U) (k + J + 1) = _
  rw [gd hgt hsubset]
  rw [show k + J + 1 = J + 1 + k by omega]
  ring
theorem h6
    {J:ℕ} {U:ℕ → Finset ℕ} (hU:a8 J U):
    HasSum (fun k:ℕ => aI (ai J U) (k + J))
      (a9 U J / (J + 1:ℕ)):= by
  have h:= (pN J).mul_left (a9 U J)
  convert h using 1
  · rfl
  · funext k
    exact k3 hU k
  · push_cast
    ring
theorem eN
    {J:ℕ} {U:ℕ → Finset ℕ} (hU:a8 J U):
    HasSum (aI (ai J U))
      (bl J U + a9 U J / (J + 1:ℕ)):= by
  have hfull:=
    (hasSum_nat_add_iff (f:= aI (ai J U)) J).mp
      (h6 hU)
  have hhead:
      (∑ i ∈ Finset.range J,aI (ai J U) i) =
        bl J U:= by
    rw [← kZ J U,bl]
  rw [hhead] at hfull
  simpa [add_comm] using hfull
theorem ly
    {J:ℕ} {U:ℕ → Finset ℕ} (hU:a8 J U):
    bF (ai J U):=
  (eN hU).summable
theorem du
    {J:ℕ} {U:ℕ → Finset ℕ} (hU:a8 J U):
    aC (ai J U) =
      bl J U + a9 U J / (J + 1:ℕ):=
  (eN hU).tsum_eq
theorem td {U:ℕ → Finset ℕ}
    (hU:Compatible U) (hValue:bF U):
    aC U ≤ Gamma:= by
  rw [dc]
  exact le_csSup kl ⟨U,hU,hValue,rfl⟩
theorem dt (U:ℕ → Finset ℕ) (J:ℕ):
    -((1:ℝ) + Nat.primeCounting J) ≤ a9 U J:= by
  have hcard:0 ≤ ((U J).card:ℝ):= by positivity
  have hreal:
      -((1:ℝ) + Nat.primeCounting J) ≤
        ((U J).card:ℝ) - 1 - Nat.primeCounting J:= by
    linarith
  simpa [a9,dw,Int.cast_sub,Int.cast_natCast] using hreal
theorem iS
    {J:ℕ} {U:ℕ → Finset ℕ} (hU:a8 J U):
    bl J U ≤
      Gamma + ((1:ℝ) + Nat.primeCounting J) / (J + 1:ℕ):= by
  have hcompat:Compatible (ai J U):=
    dn hU
  have hvalue:bF (ai J U):=
    ly hU
  have hGamma:= td hcompat hvalue
  rw [du hU] at hGamma
  have hden:(0:ℝ) ≤ ((J + 1:ℕ):ℝ):= by positivity
  have htailLower:
      -(((1:ℝ) + Nat.primeCounting J) / (J + 1:ℕ)) ≤
        a9 U J / (J + 1:ℕ):= by
    have h:= div_le_div_of_nonneg_right
      (dt U J) hden
    simpa only [neg_div] using h
  linarith
theorem m4
    {U:ℕ → Finset ℕ} (hValue:bF U) (J:ℕ):
    aC U =
      (∑' k:ℕ,aI U (k + J)) + bl J U:= by
  have uZ:Summable (fun k:ℕ => aI U (k + J)):=
    (summable_nat_add_iff J).mpr hValue
  have hfull:=
    (hasSum_nat_add_iff (f:= aI U) J).mp uZ.hasSum
  simpa [aC,bl] using hfull.tsum_eq
theorem jN
    {U:ℕ → Finset ℕ} (hU:Compatible U)
    (hValue:bF U) (J:ℕ):
    aC (ai J U) - aC U =
      a9 U J / (J + 1:ℕ) -
        ∑' k:ℕ,aI U (k + J):= by
  have hPrefix:a8 J U:= fw hU
  rw [du hPrefix,
    m4 hValue J]
  ring
theorem dV
    {U:ℕ → Finset ℕ} (hU:Compatible U)
    (hValue:bF U) (J:ℕ):
    |aC (ai J U) - aC U| ≤
      |a9 U J / (J + 1:ℕ)| +
        |∑' k:ℕ,aI U (k + J)|:= by
  rw [jN hU hValue J]
  exact abs_sub _ _
theorem q5 (U:ℕ → Finset ℕ)
    (_hValue:bF U):
    Tendsto (fun J:ℕ => ∑' k:ℕ,aI U (k + J))
      atTop (nhds 0):=
  tendsto_sum_nat_add (aI U)
end Erdos796
namespace Erdos796
open Filter Topology
open scoped BigOperators Nat.Prime
theorem gl {n q j:ℕ}
    (hq:0 < q) (hj:0 < j):
    n / q = j ↔ n / (j + 1) < q ∧ q ≤ n / j:= by
  constructor
  · intro h
    have hjle:j ≤ n / q:= h.ge
    have hjlt:n / q < j + 1:= by omega
    have hjmul:j * q ≤ n:= (Nat.le_div_iff_mul_le hq).mp hjle
    have hnlt:n < (j + 1) * q:= (Nat.div_lt_iff_lt_mul hq).mp hjlt
    constructor
    · exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mpr (by
        simpa [Nat.mul_comm] using hnlt)
    · exact (Nat.le_div_iff_mul_le hj).mpr (by
        simpa [Nat.mul_comm] using hjmul)
  · rintro ⟨hlower,hupper⟩
    have hnlt:n < q * (j + 1):=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp hlower
    have hqmul:q * j ≤ n:= (Nat.le_div_iff_mul_le hj).mp hupper
    have hjle:j ≤ n / q:= (Nat.le_div_iff_mul_le hq).mpr (by
      simpa [Nat.mul_comm] using hqmul)
    have hjlt:n / q < j + 1:= (Nat.div_lt_iff_lt_mul hq).mpr (by
      simpa [Nat.mul_comm] using hnlt)
    omega
theorem sB {n d:ℕ} (hd:0 < d)
    (hlarge:(d + 1) * (d + 1) ≤ n):
    n.sqrt < n / d:= by
  have hdsqrt:d + 1 ≤ n.sqrt:= Nat.le_sqrt.mpr hlarge
  rw [Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le hd]
  nlinarith [Nat.sqrt_le n]
theorem rz {n j:ℕ} (hj:0 < j)
    (hlarge:(j + 2) * (j + 2) ≤ n):
    ((Finset.Ioc n.sqrt n).filter fun q => q.Prime ∧ n / q = j) =
      cY (n / (j + 1)) (n / j):= by
  have hsqrt:n.sqrt < n / (j + 1):= by
    apply sB (d:= j + 1) (by omega)
    simpa [Nat.add_assoc] using hlarge
  ext q
  simp only [Finset.mem_filter,Finset.mem_Ioc,ce]
  constructor
  · rintro ⟨⟨hroot,hqn⟩,hprime,hdiv⟩
    have hinterval:= (gl hprime.pos hj).mp hdiv
    exact ⟨hinterval.1,hinterval.2,hprime⟩
  · rintro ⟨hlower,hupper,hprime⟩
    refine ⟨⟨hsqrt.trans hlower,?_⟩,hprime,?_⟩
    · exact hupper.trans (Nat.div_le_self n j)
    · exact (gl hprime.pos hj).mpr
        ⟨hlower,hupper⟩
theorem m9 {n j:ℕ} (hj:0 < j)
    (hlarge:(j + 2) * (j + 2) ≤ n):
    ao n j =
      Nat.primeCounting (n / j) - Nat.primeCounting (n / (j + 1)):= by
  rw [ao,rz hj hlarge]
  exact q2 (Nat.div_le_div_left (Nat.le_succ j) hj)
theorem kJ (d:ℕ) (hd:0 < d):
    Tendsto (fun n:ℕ => ((n / d:ℕ):ℝ) / (n:ℝ))
      atTop (nhds (1 / (d:ℝ))):= by
  have hmod:Tendsto (fun n:ℕ => ((n % d:ℕ):ℝ) / (n:ℝ))
      atTop (nhds 0):= tendsto_mod_div_atTop_nhds_zero_nat hd
  have hmain:Tendsto
      (fun n:ℕ =>
        (1 - ((n % d:ℕ):ℝ) / (n:ℝ)) / (d:ℝ))
      atTop (nhds ((1 - 0) / (d:ℝ))):=
    (tendsto_const_nhds.sub hmod).div_const (d:ℝ)
  have heq:∀ᶠ n:ℕ in atTop,
      ((n / d:ℕ):ℝ) / (n:ℝ) =
        (1 - ((n % d:ℕ):ℝ) / (n:ℝ)) / (d:ℝ):= by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0:(n:ℝ) ≠ 0:= by positivity
    have hd0:(d:ℝ) ≠ 0:= by positivity
    have hdecomp:
        ((n % d:ℕ):ℝ) + (d:ℝ) * ((n / d:ℕ):ℝ) = (n:ℝ):= by
      exact_mod_cast Nat.mod_add_div n d
    field_simp
    linarith
  simpa using hmain.congr' (heq.mono fun _ h => h.symm)
theorem oe (d:ℕ) (hd:0 < d):
    Tendsto
      (fun n:ℕ => Real.log ((n / d:ℕ):ℝ) / Real.log (n:ℝ))
      atTop (nhds 1):= by
  have hratio:= kJ d hd
  have hdreal:(0:ℝ) < (d:ℝ):= by exact_mod_cast hd
  have hlimit_ne:(1 / (d:ℝ)) ≠ 0:= by positivity
  have hlogratio:Tendsto
      (fun n:ℕ => Real.log (((n / d:ℕ):ℝ) / (n:ℝ)))
      atTop (nhds (Real.log (1 / (d:ℝ)))):=
    (Real.continuousAt_log hlimit_ne).tendsto.comp hratio
  have hlogn:Tendsto (fun n:ℕ => Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall:Tendsto
      (fun n:ℕ =>
        Real.log (((n / d:ℕ):ℝ) / (n:ℝ)) / Real.log (n:ℝ))
      atTop (nhds 0):= hlogratio.div_atTop hlogn
  have hone:Tendsto (fun _:ℕ => (1:ℝ)) atTop (nhds 1):=
    tendsto_const_nhds
  have hsum:Tendsto
      (fun n:ℕ =>
        Real.log (((n / d:ℕ):ℝ) / (n:ℝ)) / Real.log (n:ℝ) + 1)
      atTop (nhds (0 + 1)):= hsmall.add hone
  have heq:∀ᶠ n:ℕ in atTop,
      Real.log ((n / d:ℕ):ℝ) / Real.log (n:ℝ) =
        Real.log (((n / d:ℕ):ℝ) / (n:ℝ)) / Real.log (n:ℝ) + 1:= by
    filter_upwards [eventually_ge_atTop (d + 1)] with n hn
    have hdn:d ≤ n:= by omega
    have hnpos:0 < n:= hd.trans_le hdn
    have hquotpos:0 < n / d:= Nat.div_pos hdn hd
    have hn0:(n:ℝ) ≠ 0:= by positivity
    have hquot0:((n / d:ℕ):ℝ) ≠ 0:= by positivity
    rw [Real.log_div hquot0 hn0]
    have hlogn0:Real.log (n:ℝ) ≠ 0:= by
      have:1 < n:= by omega
      exact (Real.log_pos (by exact_mod_cast this)).ne'
    field_simp
    ring
  simpa using hsum.congr' (heq.mono fun _ h => h.symm)
theorem j5 (d:ℕ) (hd:0 < d):
    Tendsto
      (fun n:ℕ =>
        ac (n / d) * (Real.log (n:ℝ) / (n:ℝ)))
      atTop (nhds (1 / (d:ℝ))):= by
  have hratio:= kJ d hd
  have hlogratio:= oe d hd
  have hinv:Tendsto
      (fun n:ℕ =>
        (Real.log ((n / d:ℕ):ℝ) / Real.log (n:ℝ))⁻¹)
      atTop (nhds (1:ℝ)):= by
    simpa using hlogratio.inv₀ one_ne_zero
  have hprod:Tendsto
      (fun n:ℕ =>
        (((n / d:ℕ):ℝ) / (n:ℝ)) *
          (Real.log ((n / d:ℕ):ℝ) / Real.log (n:ℝ))⁻¹)
      atTop (nhds ((1 / (d:ℝ)) * 1)):= hratio.mul hinv
  have heq:∀ᶠ n:ℕ in atTop,
      ac (n / d) * (Real.log (n:ℝ) / (n:ℝ)) =
        (((n / d:ℕ):ℝ) / (n:ℝ)) *
          (Real.log ((n / d:ℕ):ℝ) / Real.log (n:ℝ))⁻¹:= by
    filter_upwards [eventually_ge_atTop (2 * d)] with n hn
    have hm2:2 ≤ n / d:= by
      rw [Nat.le_div_iff_mul_le hd]
      exact hn
    have hn2:2 ≤ n:= by
      calc
        2 ≤ 2 * d:= by omega
        _ ≤ n:= hn
    have hn0:(n:ℝ) ≠ 0:= by positivity
    have hm0:((n / d:ℕ):ℝ) ≠ 0:= by positivity
    have hlogn0:Real.log (n:ℝ) ≠ 0:=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    have hlogm0:Real.log ((n / d:ℕ):ℝ) ≠ 0:=
      (Real.log_pos (by exact_mod_cast (show 1 < n / d by omega))).ne'
    simp only [ac]
    field_simp
  simpa using hprod.congr' (heq.mono fun _ h => h.symm)
theorem fB
    (hPNT:aL) (d:ℕ) (hd:0 < d):
    Tendsto
      (fun n:ℕ =>
        (Real.log (n:ℝ) / (n:ℝ)) *
          (Nat.primeCounting (n / d):ℝ))
      atTop (nhds (1 / (d:ℝ))):= by
  have hquotTop:Tendsto (fun n:ℕ => n / d) atTop atTop:=
    Nat.tendsto_div_const_atTop hd.ne'
  have hpnt:Tendsto
      (fun n:ℕ =>
        (Nat.primeCounting (n / d):ℝ) /
          ac (n / d))
      atTop (nhds 1):= hPNT.comp hquotTop
  have hscale:= j5 d hd
  have hprod:Tendsto
      (fun n:ℕ =>
        ((Nat.primeCounting (n / d):ℝ) /
            ac (n / d)) *
          (ac (n / d) *
            (Real.log (n:ℝ) / (n:ℝ))))
      atTop (nhds (1 * (1 / (d:ℝ)))):= hpnt.mul hscale
  have heq:∀ᶠ n:ℕ in atTop,
      (Real.log (n:ℝ) / (n:ℝ)) *
          (Nat.primeCounting (n / d):ℝ) =
        ((Nat.primeCounting (n / d):ℝ) /
            ac (n / d)) *
          (ac (n / d) *
            (Real.log (n:ℝ) / (n:ℝ))):= by
    filter_upwards [eventually_ge_atTop (2 * d)] with n hn
    have hm2:2 ≤ n / d:= by
      rw [Nat.le_div_iff_mul_le hd]
      exact hn
    have hscale0:ac (n / d) ≠ 0:= by
      simp only [ac]
      have hmpos:(0:ℝ) < (n / d:ℕ):= by positivity
      have hlogmpos:0 < Real.log ((n / d:ℕ):ℝ):=
        Real.log_pos (by exact_mod_cast (show 1 < n / d by omega))
      positivity
    field_simp
  simpa using hprod.congr' (heq.mono fun _ h => h.symm)
theorem h9 (j:ℕ) (hj:0 < j):
    ∀ᶠ n:ℕ in atTop,
      ao n j =
        Nat.primeCounting (n / j) -
          Nat.primeCounting (n / (j + 1)):= by
  filter_upwards [eventually_ge_atTop ((j + 2) * (j + 2))] with n hn
  exact m9 hj hn
theorem kg
    (hPNT:aL) (j:ℕ) (hj:0 < j):
    Tendsto
      (fun n:ℕ =>
        (Real.log (n:ℝ) / (n:ℝ)) * (ao n j:ℝ))
      atTop (nhds (cofactorWeight j)):= by
  have hjterm:= fB hPNT j hj
  have hsucc:0 < j + 1:= Nat.succ_pos j
  have hsuccTerm:= fB hPNT (j + 1) hsucc
  have hdiff:Tendsto
      (fun n:ℕ =>
        (Real.log (n:ℝ) / (n:ℝ)) *
            (Nat.primeCounting (n / j):ℝ) -
          (Real.log (n:ℝ) / (n:ℝ)) *
            (Nat.primeCounting (n / (j + 1)):ℝ))
      atTop
      (nhds (1 / (j:ℝ) - 1 / ((j + 1:ℕ):ℝ))):=
    hjterm.sub hsuccTerm
  have heq:∀ᶠ n:ℕ in atTop,
      (Real.log (n:ℝ) / (n:ℝ)) * (ao n j:ℝ) =
        (Real.log (n:ℝ) / (n:ℝ)) *
            (Nat.primeCounting (n / j):ℝ) -
          (Real.log (n:ℝ) / (n:ℝ)) *
            (Nat.primeCounting (n / (j + 1)):ℝ):= by
    filter_upwards [h9 j hj] with n hn
    have hdiv:n / (j + 1) ≤ n / j:=
      Nat.div_le_div_left (Nat.le_succ j) hj
    have hpi:Nat.primeCounting (n / (j + 1)) ≤
        Nat.primeCounting (n / j):= Nat.monotone_primeCounting hdiv
    rw [hn,Nat.cast_sub hpi]
    ring
  have hweight:
      1 / (j:ℝ) - 1 / ((j + 1:ℕ):ℝ) = cofactorWeight j:= by
    unfold cofactorWeight
    norm_num only [Nat.cast_add,Nat.cast_one]
    have hj0:(j:ℝ) ≠ 0:= by positivity
    have hsucc0:(j:ℝ) + 1 ≠ 0:= by positivity
    field_simp
    ring
  rw [← hweight]
  exact hdiff.congr' (heq.mono fun _ h => h.symm)
end Erdos796
namespace Erdos796
open Filter Topology
open scoped BigOperators Nat.Prime
noncomputable def dz (n:ℕ):ℝ:=
  ∑ j ∈ Finset.Icc 1 n.sqrt,(ao n j:ℝ)
noncomputable def cr
    (J n:ℕ) (U:ℕ → Finset ℕ):ℝ:=
  ∑ k ∈ Finset.range J,
    (ao n (k + 1):ℝ) *
      (a9 U (k + 1) - a9 U J)
noncomputable def cF
    (J:ℕ) (U:ℕ → Finset ℕ):ℝ:=
  ∑ k ∈ Finset.range J,
    cofactorWeight (k + 1) *
      (a9 U (k + 1) - a9 U J)
theorem ij (J:ℕ) (f:ℕ → ℝ):
    (∑ j ∈ Finset.Icc 1 J,f j) =
      ∑ k ∈ Finset.range J,f (k + 1):= by
  classical
  have hset:
      (Finset.range J).image (fun k:ℕ => k + 1) =
        Finset.Icc 1 J:= by
    ext j
    simp only [Finset.mem_image,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨k,hk,rfl⟩
      omega
    · rintro ⟨hj1,hjJ⟩
      refine ⟨j - 1,by omega,by omega⟩
  rw [← hset]
  refine Finset.sum_image (s:= Finset.range J) (f:= f)
    (g:= fun k:ℕ => k + 1) ?_
  exact Set.injOn_of_injective (by
    intro x y hxy
    exact Nat.add_right_cancel hxy)
theorem lW (f:ℕ → ℝ):
    ∀ᶠ n:ℕ in atTop,
      f n / ac n =
        (Real.log (n:ℝ) / (n:ℝ)) * f n:= by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0:(n:ℝ) ≠ 0:= by positivity
  have hlog0:Real.log (n:ℝ) ≠ 0:=
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  simp only [ac]
  field_simp
theorem eg
    (hPNT:aL) (j:ℕ) (hj:0 < j):
    Tendsto
      (fun n:ℕ => (ao n j:ℝ) / ac n)
      atTop (nhds (cofactorWeight j)):= by
  have h:= kg hPNT j hj
  exact h.congr' ((lW
    (fun n:ℕ => (ao n j:ℝ))).mono fun _ hn => hn.symm)
theorem uf (n:ℕ):
    dz n =
      (Nat.primeCounting n:ℝ) -
        (Nat.primeCounting n.sqrt:ℝ):= by
  rw [dz,← Nat.cast_sum,ty,
    Nat.cast_sub (nM n)]
theorem gs
    (hPNT:aL):
    Tendsto
      (fun n:ℕ => dz n / ac n)
      atTop (nhds 1):= by
  have hsqrt:Tendsto
      (fun n:ℕ =>
        (Nat.primeCounting n.sqrt:ℝ) / ac n)
      atTop (nhds 0):= jr
  have hdiff:= hPNT.sub hsqrt
  have heq:∀ n:ℕ,
      dz n / ac n =
        (Nat.primeCounting n:ℝ) / ac n -
          (Nat.primeCounting n.sqrt:ℝ) / ac n:= by
    intro n
    rw [uf]
    ring
  simpa using hdiff.congr'
    (Eventually.of_forall fun n => (heq n).symm)
theorem fo
    (hPNT:aL) (J:ℕ) (U:ℕ → Finset ℕ):
    Tendsto
      (fun n:ℕ =>
        cr J n U / ac n)
      atTop (nhds (cF J U)):= by
  have hsum:Tendsto
      (fun n:ℕ =>
        ∑ k ∈ Finset.range J,
          ((ao n (k + 1):ℝ) / ac n) *
            (a9 U (k + 1) - a9 U J))
      atTop
      (nhds (∑ k ∈ Finset.range J,
        cofactorWeight (k + 1) *
          (a9 U (k + 1) - a9 U J))):= by
    apply tendsto_finsetSum
    intro k hk
    exact (eg hPNT (k + 1)
      (by omega)).mul_const (a9 U (k + 1) - a9 U J)
  have heq:∀ n:ℕ,
      cr J n U / ac n =
        ∑ k ∈ Finset.range J,
          ((ao n (k + 1):ℝ) / ac n) *
            (a9 U (k + 1) - a9 U J):= by
    intro n
    rw [cr,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  simpa [cF] using hsum.congr'
    (Eventually.of_forall fun n => (heq n).symm)
theorem k0
    {J n:ℕ} {U:ℕ → Finset ℕ} (hU:a8 J U)
    (hJsqrt:J ≤ n.sqrt):
    db n (ai J U) =
      a9 U J * dz n +
        cr J n U:= by
  classical
  have hUnion:
      Finset.Icc 1 J ∪ Finset.Ioc J n.sqrt =
        Finset.Icc 1 n.sqrt:= by
    ext j
    simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  have hDisjoint:
      Disjoint (Finset.Icc 1 J) (Finset.Ioc J n.sqrt):= by
    refine Finset.disjoint_left.mpr ?_
    intro j hjHead hjTail
    simp only [Finset.mem_Icc] at hjHead
    simp only [Finset.mem_Ioc] at hjTail
    omega
  have hHead:
      (∑ j ∈ Finset.Icc 1 J,
        (ao n j:ℝ) *
          a9 (ai J U) j) =
        ∑ j ∈ Finset.Icc 1 J,
          (ao n j:ℝ) * a9 U j:= by
    apply Finset.sum_congr rfl
    intro j hj
    have hjle:j ≤ J:= (Finset.mem_Icc.mp hj).2
    rw [show a9 (ai J U) j = a9 U j by
      simp [a9,dw,canonicalExtension_of_le hjle]]
  have hTail:
      (∑ j ∈ Finset.Ioc J n.sqrt,
        (ao n j:ℝ) *
          a9 (ai J U) j) =
        ∑ j ∈ Finset.Ioc J n.sqrt,
          (ao n j:ℝ) * a9 U J:= by
    apply Finset.sum_congr rfl
    intro j hj
    have hJj:J < j:= (Finset.mem_Ioc.mp hj).1
    rw [gd hJj (hU.1 J le_rfl)]
  have hTotal:
      dz n =
        (∑ j ∈ Finset.Icc 1 J,(ao n j:ℝ)) +
          ∑ j ∈ Finset.Ioc J n.sqrt,(ao n j:ℝ):= by
    rw [dz,← hUnion,Finset.sum_union hDisjoint]
  have hCorrection:
      cr J n U =
        ∑ j ∈ Finset.Icc 1 J,
          (ao n j:ℝ) * (a9 U j - a9 U J):= by
    rw [cr]
    exact (ij J (fun j =>
      (ao n j:ℝ) * (a9 U j - a9 U J))).symm
  have hHeadAlgebra:
      (∑ j ∈ Finset.Icc 1 J,
        (ao n j:ℝ) * a9 U j) =
        a9 U J *
            (∑ j ∈ Finset.Icc 1 J,(ao n j:ℝ)) +
          ∑ j ∈ Finset.Icc 1 J,
            (ao n j:ℝ) * (a9 U j - a9 U J):= by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hTailAlgebra:
      (∑ j ∈ Finset.Ioc J n.sqrt,
        (ao n j:ℝ) * a9 U J) =
        a9 U J *
          (∑ j ∈ Finset.Ioc J n.sqrt,(ao n j:ℝ)):= by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [db,← hUnion,Finset.sum_union hDisjoint,
    hHead,hTail,hTotal,hCorrection,hHeadAlgebra,hTailAlgebra]
  ring
theorem pT (J:ℕ):
    (∑ k ∈ Finset.range J,cofactorWeight (k + 1)) =
      1 - 1 / (J + 1:ℕ):= by
  simpa [ef,Nat.add_comm,Nat.add_left_comm,
    Nat.add_assoc] using (nn 0 J)
theorem nI
    (J:ℕ) (U:ℕ → Finset ℕ):
    cF J U =
      bl J U -
        a9 U J * (1 - 1 / (J + 1:ℕ)):= by
  have hconst:
      (∑ k ∈ Finset.range J,
        cofactorWeight (k + 1) * a9 U J) =
        a9 U J *
          ∑ k ∈ Finset.range J,cofactorWeight (k + 1):= by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [cF]
  calc
    (∑ k ∈ Finset.range J,
        cofactorWeight (k + 1) *
          (a9 U (k + 1) - a9 U J)) =
        ∑ k ∈ Finset.range J,
          (cofactorWeight (k + 1) * a9 U (k + 1) -
            cofactorWeight (k + 1) * a9 U J):= by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = (∑ k ∈ Finset.range J,
          cofactorWeight (k + 1) * a9 U (k + 1)) -
        ∑ k ∈ Finset.range J,
          cofactorWeight (k + 1) * a9 U J:=
      by rw [Finset.sum_sub_distrib]
    _ = bl J U -
        a9 U J *
          ∑ k ∈ Finset.range J,cofactorWeight (k + 1):= by
      rw [hconst,bl]
      simp only [aI]
    _ = bl J U -
        a9 U J * (1 - 1 / (J + 1:ℕ)):= by
      rw [pT]
theorem iz
    {J:ℕ} {U:ℕ → Finset ℕ} (hU:a8 J U):
    a9 U J + cF J U =
      aC (ai J U):= by
  rw [nI,
    du hU]
  ring
theorem ov
    (hPNT:aL) {J:ℕ} {U:ℕ → Finset ℕ}
    (hU:a8 J U):
    Tendsto
      (fun n:ℕ =>
        db n (ai J U) /
          ac n)
      atTop (nhds (aC (ai J U))):= by
  have htotal:=
    (gs hPNT).const_mul
      (a9 U J)
  have hhead:=
    fo hPNT J U
  have hsum:= htotal.add hhead
  have heq:∀ᶠ n:ℕ in atTop,
      a9 U J * (dz n / ac n) +
          cr J n U / ac n =
        db n (ai J U) /
          ac n:= by
    filter_upwards [eventually_ge_atTop (J * J)] with n hn
    have hJsqrt:J ≤ n.sqrt:= Nat.le_sqrt.mpr hn
    rw [k0 hU hJsqrt]
    ring
  rw [← iz hU]
  simpa using hsum.congr' heq
theorem qF
    (hPNT:aL) {J:ℕ} {U:ℕ → Finset ℕ}
    (hU:a8 J U):
    Tendsto
      (fun n:ℕ =>
        ((bd n (ai J U):ℝ) -
            (eF n:ℝ)) /
          ac n)
      atTop (nhds (aC (ai J U))):= by
  have h:= ov hPNT hU
  exact h.congr' (Eventually.of_forall fun n =>
    (eX n
      (ai J U)).symm)
end Erdos796
namespace Erdos796
open Filter Topology
open scoped BigOperators Nat.Prime
noncomputable def cu (J:ℕ):ℝ:=
  ((1:ℝ) + Nat.primeCounting J) / (J + 1:ℕ)
theorem j6:
    Tendsto
      (fun J:ℕ => ac J / (J + 1:ℕ))
      atTop (nhds 0):= by
  have hratio:Tendsto
      (fun J:ℕ => (J:ℝ) / ((J:ℝ) + 1))
      atTop (nhds 1):= tendsto_natCast_div_add_atTop (1:ℝ)
  have hlog:Tendsto (fun J:ℕ => Real.log (J:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinvlog:Tendsto
      (fun J:ℕ => (1:ℝ) / Real.log (J:ℝ))
      atTop (nhds 0):= tendsto_const_nhds.div_atTop hlog
  have hprod:= hratio.mul hinvlog
  have heq:∀ J:ℕ,
      ac J / (J + 1:ℕ) =
        ((J:ℝ) / ((J:ℝ) + 1)) *
          ((1:ℝ) / Real.log (J:ℝ)):= by
    intro J
    simp only [ac,Nat.cast_add,Nat.cast_one]
    ring
  simpa using hprod.congr' (Eventually.of_forall fun J => (heq J).symm)
theorem ik (hPNT:aL):
    Tendsto cu atTop (nhds 0):= by
  have hprime:Tendsto
      (fun J:ℕ => (Nat.primeCounting J:ℝ) / (J + 1:ℕ))
      atTop (nhds 0):= by
    have hprod:= hPNT.mul j6
    have heq:∀ᶠ J:ℕ in atTop,
        (Nat.primeCounting J:ℝ) / (J + 1:ℕ) =
          ((Nat.primeCounting J:ℝ) / ac J) *
            (ac J / (J + 1:ℕ)):= by
      filter_upwards [eventually_ge_atTop 2] with J hJ
      have hscale:ac J ≠ 0:= by
        rw [ac]
        exact div_ne_zero (by positivity)
          (Real.log_pos (by exact_mod_cast (show 1 < J by omega))).ne'
      field_simp
    simpa using hprod.congr' (heq.mono fun _ h => h.symm)
  have hone:Tendsto
      (fun J:ℕ => (1:ℝ) / (J + 1:ℕ))
      atTop (nhds 0):= by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:= ℝ))
  have hsum:= hone.add hprime
  have heq:∀ J:ℕ,
      cu J =
        (1:ℝ) / (J + 1:ℕ) +
          (Nat.primeCounting J:ℝ) / (J + 1:ℕ):= by
    intro J
    rw [cu,add_div]
  simpa only [zero_add] using
    hsum.congr' (Eventually.of_forall fun J => (heq J).symm)
theorem lp:
    Tendsto
      (fun J:ℕ => cp J / (J + 1:ℕ))
      atTop (nhds 0):= by
  have hratio:Tendsto
      (fun J:ℕ => (J:ℝ) / ((J:ℝ) + 1))
      atTop (nhds 1):= tendsto_natCast_div_add_atTop (1:ℝ)
  have hpow:Tendsto
      (fun J:ℕ => (J:ℝ) ^ (-(1 / 6:ℝ)))
      atTop (nhds 0):=
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 1 / 6 by norm_num)).comp
      tendsto_natCast_atTop_atTop
  have hthree:Tendsto (fun _:ℕ => (3:ℝ)) atTop (nhds 3):=
    tendsto_const_nhds
  have hprod:Tendsto
      (fun J:ℕ =>
        (3 * ((J:ℝ) / ((J:ℝ) + 1))) *
          (J:ℝ) ^ (-(1 / 6:ℝ)))
      atTop (nhds ((3 * 1) * 0)):= (hthree.mul hratio).mul hpow
  have heq:∀ᶠ J:ℕ in atTop,
      cp J / (J + 1:ℕ) =
        (3 * ((J:ℝ) / ((J:ℝ) + 1))) *
          (J:ℝ) ^ (-(1 / 6:ℝ)):= by
    filter_upwards [eventually_ge_atTop 1] with J hJ
    have hJ0:(J:ℝ) ≠ 0:= by positivity
    rw [cp,
      show -(1 / 6:ℝ) = 5 / 6 - 1 by norm_num,
      Real.rpow_sub_one hJ0]
    norm_num only [Nat.cast_add,Nat.cast_one]
    field_simp
  simpa using hprod.congr' (heq.mono fun _ h => h.symm)
theorem m8
    (hPNT:aL) {U:ℕ → Finset ℕ} (hU:Compatible U):
    Tendsto (fun J:ℕ => a9 U J / (J + 1:ℕ))
      atTop (nhds 0):= by
  have hlower:Tendsto (fun J:ℕ => -cu J)
      atTop (nhds 0):= by
    simpa using (ik hPNT).neg
  have hupper:= lp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [eventually_ge_atTop 8] with J hJ
    have hden:(0:ℝ) ≤ ((J + 1:ℕ):ℝ):= by positivity
    have h:= div_le_div_of_nonneg_right
      (dt U J) hden
    change -cu J ≤ a9 U J / (J + 1:ℕ)
    rw [cu]
    convert h using 1
    · rfl
    push_cast
    ring
  · filter_upwards [eventually_ge_atTop 8] with J hJ
    have hexcess:a9 U J ≤ cp J:=
      (SidonCardBound.compatible_fiber_excess_le hU hJ).trans
        (cX (by omega))
    exact div_le_div_of_nonneg_right hexcess (by positivity)
theorem jb
    (hPNT:aL) {U:ℕ → Finset ℕ}
    (hU:Compatible U) (hValue:bF U):
    Tendsto
      (fun J:ℕ => aC (ai J U))
      atTop (nhds (aC U)):= by
  have hcanonicalAbs:Tendsto
      (fun J:ℕ => |a9 U J / (J + 1:ℕ)|)
      atTop (nhds 0):= by
    simpa using (m8 hPNT hU).abs
  have htailAbs:Tendsto
      (fun J:ℕ => |∑' k:ℕ,aI U (k + J)|)
      atTop (nhds 0):= by
    simpa using (q5 U hValue).abs
  have hbound:= hcanonicalAbs.add htailAbs
  have habsDiff:Tendsto
      (fun J:ℕ =>
        |aC (ai J U) - aC U|)
      atTop (nhds 0):= by
    apply squeeze_zero'
    · exact Eventually.of_forall fun J => abs_nonneg _
    · exact Eventually.of_forall fun J =>
        dV hU hValue J
    · simpa using hbound
  have hdiff:Tendsto
      (fun J:ℕ =>
        aC (ai J U) - aC U)
      atTop (nhds 0):= by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using habsDiff
  have hsum:= hdiff.add
    (show Tendsto (fun _:ℕ => aC U) atTop
      (nhds (aC U)) from tendsto_const_nhds)
  have heq:∀ J:ℕ,
      (aC (ai J U) - aC U) +
          aC U = aC (ai J U):= by
    intro J
    ring
  have hsum':Tendsto
      (fun J:ℕ =>
        (aC (ai J U) - aC U) +
          aC U)
      atTop (nhds (aC U)):= by
    simpa using hsum
  exact hsum'.congr' (Eventually.of_forall heq)
theorem lV
    (hPNT:aL) {a:ℝ} (ha:a < Gamma):
    ∃ (J:ℕ) (U:ℕ → Finset ℕ),a8 J U ∧
      a < aC (ai J U):= by
  have haSup:a < sSup g0:= by
    simpa [dc] using ha
  obtain ⟨x,hxScores,hax⟩:=
    exists_lt_of_lt_csSup o3 haSup
  rcases hxScores with ⟨U,hU,hValue,rfl⟩
  have hlimit:= jb hPNT hU hValue
  have hevent:∀ᶠ J:ℕ in atTop,
      a < aC (ai J U):=
    (tendsto_order.1 hlimit).1 a hax
  obtain ⟨J,hJ⟩:= hevent.exists
  exact ⟨J,U,fw hU,hJ⟩
noncomputable def et
    (J n:ℕ) (U:ℕ → Finset ℕ):ℝ:=
  ∑ k ∈ Finset.range J,
    ((ao n (k + 1):ℝ) / ac n) *
      a9 U (k + 1)
noncomputable def cK (J n:ℕ):ℝ:=
  ∑ k ∈ Finset.range J,
    |(ao n (k + 1):ℝ) / ac n -
        cofactorWeight (k + 1)| *
      (((k + 1:ℕ):ℝ) + 1 + Nat.primeCounting (k + 1))
theorem oT
    {U:ℕ → Finset ℕ} (hU:Compatible U) (j:ℕ):
    |a9 U j| ≤ (j:ℝ) + 1 + Nat.primeCounting j:= by
  rw [abs_le]
  constructor
  · have hlower:= dt U j
    have hjnonneg:(0:ℝ) ≤ (j:ℝ):= by positivity
    linarith
  · have hupper:= tE hU j
    have hprime:(0:ℝ) ≤ Nat.primeCounting j:= by positivity
    linarith
theorem ks
    (hPNT:aL) (J:ℕ):
    Tendsto (cK J) atTop (nhds 0):= by
  unfold cK
  have hsum:Tendsto
      (fun n:ℕ =>
        ∑ k ∈ Finset.range J,
          |(ao n (k + 1):ℝ) / ac n -
              cofactorWeight (k + 1)| *
            (((k + 1:ℕ):ℝ) + 1 + Nat.primeCounting (k + 1)))
      atTop (nhds (∑ _k ∈ Finset.range J,(0:ℝ))):= by
    apply tendsto_finsetSum
    intro k hk
    have hbucket:= eg
      hPNT (k + 1) (by omega)
    have hdiff:Tendsto
        (fun n:ℕ =>
          (ao n (k + 1):ℝ) / ac n -
            cofactorWeight (k + 1))
        atTop (nhds 0):= by
      have hconst:Tendsto
          (fun _:ℕ => cofactorWeight (k + 1)) atTop
          (nhds (cofactorWeight (k + 1))):= tendsto_const_nhds
      simpa using hbucket.sub hconst
    have habs:Tendsto
        (fun n:ℕ =>
          |(ao n (k + 1):ℝ) / ac n -
            cofactorWeight (k + 1)|)
        atTop (nhds 0):= by
      simpa using hdiff.abs
    simpa using habs.mul_const
      (((k + 1:ℕ):ℝ) + 1 + Nat.primeCounting (k + 1))
  simpa using hsum
theorem r2
    {U:ℕ → Finset ℕ} (hU:Compatible U) (J n:ℕ):
    et J n U ≤
      bl J U + cK J n:= by
  rw [et,bl,cK,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  simp only [aI]
  let a:ℝ:= (ao n (k + 1):ℝ) / ac n
  let w:ℝ:= cofactorWeight (k + 1)
  let e:ℝ:= a9 U (k + 1)
  let B:ℝ:= (((k + 1:ℕ):ℝ) + 1 + Nat.primeCounting (k + 1))
  have he:|e| ≤ B:= by
    simpa [e,B] using oT hU (k + 1)
  calc
    a * e = w * e + (a - w) * e:= by ring
    _ ≤ w * e + |(a - w) * e|:= by
      have hle:= le_abs_self ((a - w) * e)
      linarith
    _ = w * e + |a - w| * |e|:= by rw [abs_mul]
    _ ≤ w * e + |a - w| * B:= by
      have hmul:= mul_le_mul_of_nonneg_left he (abs_nonneg (a - w))
      linarith
noncomputable def md
    (n K:ℕ) (U:ℕ → Finset ℕ):ℝ:=
  ∑ j ∈ Finset.Ico K (n.sqrt + 1),
    (ao n j:ℝ) * a9 U j
theorem nA
    {n J:ℕ} (U:ℕ → Finset ℕ) (hJsqrt:J ≤ n.sqrt):
    db n U =
      (∑ j ∈ Finset.Icc 1 J,
        (ao n j:ℝ) * a9 U j) +
        md n (J + 1) U:= by
  classical
  have hUnion:
      Finset.Icc 1 J ∪ Finset.Ico (J + 1) (n.sqrt + 1) =
        Finset.Icc 1 n.sqrt:= by
    ext j
    simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_Ico]
    omega
  have hDisjoint:
      Disjoint (Finset.Icc 1 J) (Finset.Ico (J + 1) (n.sqrt + 1)):= by
    refine Finset.disjoint_left.mpr ?_
    intro j hjHead hjTail
    simp only [Finset.mem_Icc] at hjHead
    simp only [Finset.mem_Ico] at hjTail
    omega
  rw [db,← hUnion,Finset.sum_union hDisjoint,
    md]
theorem fF
    (n J:ℕ) (U:ℕ → Finset ℕ):
    (∑ j ∈ Finset.Icc 1 J,
      (ao n j:ℝ) * a9 U j) / ac n =
        et J n U:= by
  rw [Finset.sum_div]
  rw [ij]
  rw [et]
  apply Finset.sum_congr rfl
  intro k hk
  ring
theorem kV
    (n K:ℕ) (U:ℕ → Finset ℕ):
    md n K U ≤ cg n K U:= by
  rw [md,cg]
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (vb U j) (by positivity)
theorem fn
    {n J:ℕ} {U:ℕ → Finset ℕ} (hJsqrt:J ≤ n.sqrt)
    (hscale:0 < ac n):
    db n U / ac n ≤
      et J n U +
        cg n (J + 1) U / ac n:= by
  rw [nA U hJsqrt,add_div,
    fF]
  have uZ:= (div_le_div_iff_of_pos_right hscale).mpr
    (kV n (J + 1) U)
  linarith
noncomputable def eu (J:ℕ):ℝ:=
  cu J + a2 *
    ((J + 1:ℕ):ℝ) ^ (-(1 / 6:ℝ))
theorem lS
    (hPNT:aL):
    Tendsto eu atTop (nhds 0):= by
  have uZ:Tendsto
      (fun J:ℕ => a2 *
        ((J + 1:ℕ):ℝ) ^ (-(1 / 6:ℝ)))
      atTop (nhds 0):=
    f4.comp (tendsto_add_atTop_nat 1)
  have hsum:= (ik hPNT).add uZ
  have heq:∀ J:ℕ,
      eu J =
        cu J + a2 *
          ((J:ℝ) + 1) ^ (-(1 / 6:ℝ)):= by
    intro J
    simp [eu]
  have hsum':Tendsto
      (fun J:ℕ => cu J + a2 *
        ((J:ℝ) + 1) ^ (-(1 / 6:ℝ)))
      atTop (nhds 0):= by
    simpa only [Nat.cast_add,Nat.cast_one,zero_add] using hsum
  exact hsum'.congr' (Eventually.of_forall fun J => (heq J).symm)
theorem qy
    (hPNT:aL) {b:ℝ} (hb:Gamma < b):
    ∀ᶠ n:ℕ in atTop,
      ((G n:ℝ) - (eF n:ℝ)) / ac n < b:= by
  let δ:ℝ:= b - Gamma
  have hδ:0 < δ:= sub_pos.mpr hb
  have hcutEvent:∀ᶠ J:ℕ in atTop,
      eu J < δ / 2:=
    (lS hPNT).eventually
      (Iio_mem_nhds (half_pos hδ))
  have hlargeJ:∀ᶠ J:ℕ in atTop,8 ≤ J + 1:= by
    filter_upwards [eventually_ge_atTop 7] with J hJ
    omega
  obtain ⟨J,hcut,hJ8⟩:= (hcutEvent.and hlargeJ).exists
  have happEvent:∀ᶠ n:ℕ in atTop,
      cK J n < δ / 2:=
    (ks hPNT J).eventually
      (Iio_mem_nhds (half_pos hδ))
  filter_upwards [happEvent,d4,
    eventually_ge_atTop (max 9 (J * J))] with n happ uZ hn
  obtain ⟨U,hU,hscore⟩:= xR n
  have hn9:9 ≤ n:= (le_max_left 9 (J * J)).trans hn
  have hnJJ:J * J ≤ n:= (le_max_right 9 (J * J)).trans hn
  have hJsqrt:J ≤ n.sqrt:= Nat.le_sqrt.mpr hnJJ
  have hscale:0 < ac n:= by
    rw [ac]
    exact div_pos (by positivity)
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  have hGidentity:
      ((G n:ℝ) - (eF n:ℝ)) / ac n =
        db n U / ac n:= by
    rw [← hscore]
    exact eX n U
  have hsplit:= fn
    (U:= U) hJsqrt hscale
  have hprefix:= r2 hU J n
  have hGamma:bl J U ≤ Gamma + cu J:= by
    simpa [cu] using
      iS
        (fw hU:a8 J U)
  have htailBound:
      cg n (J + 1) U / ac n ≤
        a2 *
          ((J + 1:ℕ):ℝ) ^ (-(1 / 6:ℝ)):=
    uZ U hU (J + 1) hJ8
  rw [hGidentity]
  rw [eu] at hcut
  dsimp [δ] at hδ hcut happ ⊢
  nlinarith
theorem qz
    (hPNT:aL) {a:ℝ} (ha:a < Gamma):
    ∀ᶠ n:ℕ in atTop,
      a < ((G n:ℝ) - (eF n:ℝ)) / ac n:= by
  obtain ⟨J,U,hPrefix,hvalue⟩:=
    lV hPNT ha
  have hcanonical:= qF hPNT hPrefix
  have hcanonicalEvent:∀ᶠ n:ℕ in atTop,
      a < ((bd n (ai J U):ℝ) -
          (eF n:ℝ)) / ac n:=
    (tendsto_order.1 hcanonical).1 a hvalue
  have hCompat:Compatible (ai J U):=
    dn hPrefix
  filter_upwards [hcanonicalEvent,eventually_ge_atTop 2] with n hcan hn
  have hscale:0 < ac n:= by
    rw [ac]
    exact div_pos (by positivity)
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  have hscoreNat:bd n (ai J U) ≤ G n:=
    pH hCompat n
  have hscore:
      (bd n (ai J U):ℝ) ≤ (G n:ℝ):= by
    exact_mod_cast hscoreNat
  have hnormalized:
      ((bd n (ai J U):ℝ) -
          (eF n:ℝ)) / ac n ≤
        ((G n:ℝ) - (eF n:ℝ)) / ac n:= by
    rw [div_le_div_iff_of_pos_right hscale]
    linarith
  exact hcan.trans_le hnormalized
theorem jc
    (hPNT:aL):iZ:= by
  unfold iZ
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    exact qz hPNT ha
  · intro b hb
    exact qy hPNT hb
end Erdos796
namespace Erdos796
open Filter Topology Asymptotics
theorem qR:aL:= by
  have hEqReal:= zI
  have hEqNat:
      (fun n:ℕ => (Nat.primeCounting n:ℝ)) ~[atTop]
        (fun n:ℕ => (n:ℝ) / Real.log (n:ℝ)):= by
    convert hEqReal.comp_tendsto tendsto_natCast_atTop_atTop using 1
    · rfl
    · ext n
      simp
    · rfl
  have hdenom:∀ᶠ n:ℕ in atTop,
      (n:ℝ) / Real.log (n:ℝ) ≠ 0:= by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0:(n:ℝ) ≠ 0:= by positivity
    have hlog0:Real.log (n:ℝ) ≠ 0:=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    exact div_ne_zero hn0 hlog0
  have hratio:= (isEquivalent_iff_tendsto_one hdenom).mp hEqNat
  unfold aL ac
  exact hratio
end Erdos796
namespace Erdos796
open scoped BigOperators Nat.Prime
def ec (n p:ℕ):Finset ℕ:=
  (Nat.primesLE (n / p)).filter fun q => p ≤ q
@[simp]
theorem nN {n p q:ℕ}:
    q ∈ ec n p ↔ q.Prime ∧ q ≤ n / p ∧ p ≤ q:= by
  constructor
  · intro hq
    have hq':= Finset.mem_filter.mp hq
    have hp:= Nat.mem_primesLE.mp hq'.1
    exact ⟨hp.2,hp.1,hq'.2⟩
  · rintro ⟨hqprime,hqle,hpq⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hqle,hqprime⟩,hpq⟩
theorem tO {n p q:ℕ}
    (hpq:(p,q) ∈ ei n):p ≤ n.sqrt:= by
  have h:= Finset.mem_filter.mp hpq
  have hmem:= Finset.mem_product.mp h.1
  have hcond:= h.2
  rw [Nat.le_sqrt]
  exact (Nat.mul_le_mul_left p hcond.1).trans hcond.2
theorem rb (n:ℕ):
    Set.MapsTo Prod.fst (ei n:Set (ℕ × ℕ))
      (Nat.primesLE n.sqrt:Set ℕ):= by
  intro pq hpq
  have h:= Finset.mem_filter.mp hpq
  have hmem:= Finset.mem_product.mp h.1
  exact Nat.mem_primesLE.mpr
    ⟨tO hpq,(Nat.mem_primesLE.mp hmem.1).2⟩
theorem kD
    {n p:ℕ} (hp:p ∈ Nat.primesLE n.sqrt):
    ((ei n).filter fun pq => pq.1 = p).card =
      (ec n p).card:= by
  have hp':= Nat.mem_primesLE.mp hp
  have hppos:= hp'.2.pos
  refine Finset.card_bij (fun pq _ => pq.2) ?_ ?_ ?_
  · intro pq hpq
    have hpq':= Finset.mem_filter.mp hpq
    have hpair:= Finset.mem_filter.mp hpq'.1
    have hmem:= Finset.mem_product.mp hpair.1
    have hcond:= hpair.2
    have hpEq:pq.1 = p:= hpq'.2
    apply nN.mpr
    refine ⟨(Nat.mem_primesLE.mp hmem.2).2,?_,?_⟩
    · apply (Nat.le_div_iff_mul_le hppos).mpr
      simpa [hpEq,Nat.mul_comm] using hcond.2
    · simpa [hpEq] using hcond.1
  · intro a ha b hb hsnd
    apply Prod.ext
    · exact (Finset.mem_filter.mp ha).2.trans
        (Finset.mem_filter.mp hb).2.symm
    · exact hsnd
  · intro q hq
    have hq':= nN.mp hq
    have hqle:q ≤ n:= by
      have hdivle:n / p ≤ n:= Nat.div_le_self _ _
      exact hq'.2.1.trans hdivle
    have hple:p ≤ n:=
      hp'.1.trans (Nat.sqrt_le_self n)
    refine ⟨(p,q),Finset.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_product.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hple,hp'.2⟩,
          Nat.mem_primesLE.mpr ⟨hqle,hq'.1⟩⟩
    · exact ⟨hq'.2.2,by
        simpa [Nat.mul_comm] using
          (Nat.le_div_iff_mul_le hppos).mp hq'.2.1⟩
theorem um {p n:ℕ}
    (hp:p ∈ Nat.primesLE n.sqrt):
    ((Nat.primesLE (n / p)).filter fun q => ¬p ≤ q) =
      Nat.primesLE (p - 1):= by
  have hp':= Nat.mem_primesLE.mp hp
  have hppos:= hp'.2.pos
  have hpsq:p * p ≤ n:= Nat.le_sqrt.mp hp'.1
  have hpdiv:p ≤ n / p:= (Nat.le_div_iff_mul_le hppos).mpr hpsq
  ext q
  simp only [Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hqn,hqprime⟩,hnot⟩
    exact ⟨by omega,hqprime⟩
  · rintro ⟨hqp,hqprime⟩
    have hqle:q ≤ n / p:= hqp.trans (by omega)
    exact ⟨⟨hqle,hqprime⟩,by omega⟩
theorem iM {n p:ℕ}
    (hp:p ∈ Nat.primesLE n.sqrt):
    (ec n p).card =
      Nat.primeCounting (n / p) - Nat.primeCounting (p - 1):= by
  have hpartition:= (Nat.primesLE (n / p)).card_filter_add_card_filter_not
    (fun q => p ≤ q)
  change (ec n p).card +
      ((Nat.primesLE (n / p)).filter fun q => ¬p ≤ q).card =
        (Nat.primesLE (n / p)).card at hpartition
  rw [um hp,Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting] at hpartition
  omega
theorem ez (n:ℕ):
    a6 n =
      ∑ p ∈ Nat.primesLE n.sqrt,
        (Nat.primeCounting (n / p) - Nat.primeCounting (p - 1)):= by
  rw [a6]
  calc
    (ei n).card =
        ∑ p ∈ Nat.primesLE n.sqrt,
          ((ei n).filter fun pq => pq.1 = p).card:=
      Finset.card_eq_sum_card_fiberwise (rb n)
    _ = ∑ p ∈ Nat.primesLE n.sqrt,(ec n p).card:= by
      apply Finset.sum_congr rfl
      intro p hp
      exact kD hp
    _ = ∑ p ∈ Nat.primesLE n.sqrt,
        (Nat.primeCounting (n / p) - Nat.primeCounting (p - 1)):= by
      apply Finset.sum_congr rfl
      intro p hp
      exact iM hp
end Erdos796
namespace Erdos796
open Filter Topology Asymptotics
open Real Finset Interval MeasureTheory
open scoped BigOperators
theorem nd (n:ℕ):
    Nat.primesLE n = (Finset.Ioc 0 n).filter Nat.Prime:= by
  ext p
  simp only [Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Ioc]
  constructor
  · rintro ⟨hpn,hp⟩
    exact ⟨⟨hp.pos,hpn⟩,hp⟩
  · rintro ⟨⟨_,hpn⟩,hp⟩
    exact ⟨hpn,hp⟩
private theorem ui {x:ℝ} (hx:2 ≤ x)
    (f:ℕ → ℝ):
    ∑ n ∈ Ioc 1 ⌊x⌋₊,f n / log n =
      (∑ n ∈ Ioc 1 ⌊x⌋₊,f n) / log x +
        ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊t⌋₊,f n) / (t * log t ^ 2):= by
  let g:ℕ → ℝ:= fun n => if n < 2 then 0 else f n
  trans ∑ n ∈ Icc 0 ⌊x⌋₊,(log n)⁻¹ * g n
  · rw [← Mertens.sum_Ioc_one_eq_sum_Icc_zero
      (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn => ?_
    have hn1:¬n ≤ 1:= by simp_all
    simp [g,hn1]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f:= fun n => (log n)⁻¹)
      (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx,mul_comm,← div_eq_mul_inv,
      ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← Mertens.sum_Ioc_one_eq_sum_Icc_zero
        (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn => ?_
      simp only [mem_Ioc] at hn
      have hn1:¬n ≤ 1:= by linarith
      simp [g,hn1]
    · rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht => ?_
      simp only [Set.mem_Ioc] at ht
      rw [← Mertens.sum_Ioc_one_eq_sum_Icc_zero
        (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn => ?_
      simp only [mem_Ioc] at hn
      have hn1:¬n ≤ 1:= by linarith
      simp [g,hn1]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have hlog:log t ≠ 0:= by simp;grind
    fun_prop (disch:= grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht =>
      ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1;ext y;rw [deriv_inv_log]
    have hlog:log t ^ 2 ≠ 0:= by simp;grind
    fun_prop (disch:= grind)
theorem br {x:ℝ}
    (c:ℝ) (hx:2 ≤ x):
    MeasureTheory.IntegrableOn (fun t => c / (t * log t ^ 2))
      (Set.Ioi x) MeasureTheory.volume:= by
  conv => arg 1;ext t;rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  have hEq:Set.EqOn (fun t:ℝ => t⁻¹ / (log t) ^ 2)
      (fun t:ℝ => 1 / (t * log t ^ 2)) (Set.Ioi x):= by
    intro t _
    simp [div_eq_mul_inv,mul_inv,mul_comm,mul_left_comm]
  exact (integrableOn_congr_fun hEq measurableSet_Ioi).mp
    (integrableOn_inv_div_log_sq_Ioi (c:= x) (by linarith))
private theorem wa:
    ∃ c > 0,∀ x ≥ 1,|Mertens.E₁p x| ≤ c:= by
  refine ⟨log 4 + 6 + Mertens.E₁,?_,?_⟩
  · have hlog:0 < log 4:= log_pos (by norm_num)
    have hE:= Mertens.E₁.nonneg
    linarith
  · intro x hx
    rw [abs_le']
    constructor
    · have hle:= Mertens.E₁p.le hx
      have hE:= Mertens.E₁.nonneg
      linarith
    · have hge:= Mertens.E₁p.ge hx
      have hlog:0 ≤ log 4:= (log_pos (by norm_num)).le
      linarith
theorem bE {x:ℝ}
    (hx:2 ≤ x):
    MeasureTheory.IntegrableOn
      (fun t => Mertens.E₁p t / (t * log t ^ 2))
      (Set.Ioi x) MeasureTheory.volume:= by
  obtain ⟨c,hcpos,hc⟩:= wa
  apply MeasureTheory.Integrable.mono
    (br c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div,norm_eq_abs,norm_mul,norm_pow,sq_abs,
      abs_of_pos hcpos]
    gcongr
    exact hc t (by linarith)
theorem fQ {x:ℝ} (c:ℝ)
    (hx:2 ≤ x):
    ∫ t in Set.Ioi x,c / (t * log t ^ 2) = c / log x:= by
  have hderiv:∀ t ∈ Set.Ici x,
      HasDerivAt (fun y => -c / log y) (c / (t * log t ^ 2)) t:= by
    intro t ht
    simp only [Set.mem_Ici] at ht
    have htpos:0 < t:= by linarith
    have htne:t ≠ 0:= ne_of_gt htpos
    have hlogpos:0 < log t:= log_pos (by linarith)
    have hlog:log t ≠ 0:= hlogpos.ne'
    exact ((hasDerivAt_const t (-c)).fun_div
      (Real.hasDerivAt_log htne) hlog).congr_deriv (by
        field_simp [hlog]
        ring)
  have htend:Tendsto (fun y:ℝ => -c / log y) atTop (𝓝 0):= by
    have h:= tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c)
    simpa [div_eq_mul_inv] using h
  have hint:= MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (m:= 0) hderiv (br c hx) htend
  calc
    ∫ t in Set.Ioi x,c / (t * log t ^ 2) = 0 - -c / log x:= hint
    _ = c / log x:= by ring
theorem wm {x:ℝ} (hx:2 ≤ x):
    Mertens.E₂p x = Mertens.E₁p x / log x -
      ∫ t in Set.Ioi x,Mertens.E₁p t / (t * log t ^ 2):= by
  unfold Mertens.E₂p
  rw [sum_filter,← Mertens.sum_Ioc_one_eq_sum_Ioc_zero
    (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have hterm (n:ℕ):
      (if Nat.Prime n then (1:ℝ) / n else 0) =
        (if Nat.Prime n then log n / n else 0) / log n:= by
    split_ifs with hn
    · have hlog:log n ≠ 0:= by simp;grind [hn.two_le]
      field
    · simp
  simp_rw [hterm]
  rw [ui hx,
    Mertens.sum_Ioc_one_eq_sum_Ioc_zero
      (Nat.le_floor (by grind)) (by simp),← sum_filter]
  rw [Mertens.sum_log_prime_div_eq]
  have hint:
      ∫ t in 2..x,
          (∑ n ∈ Ioc 1 ⌊t⌋₊,
            if Nat.Prime n then log (n:ℝ) / (n:ℝ) else 0) /
              (t * log t ^ 2) =
        ∫ t in 2..x,
          (1 / (t * log t) +
            Mertens.E₁p t / (t * log t ^ 2)):= by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [Mertens.sum_Ioc_one_eq_sum_Ioc_zero
      (Nat.le_floor (by grind)) (by simp),← sum_filter,
      Mertens.sum_log_prime_div_eq]
    field
  rw [hint,intervalIntegral.integral_add]
  · rw [Mertens.integral_one_div_mul_log hx,add_div,
      div_self (by simp;grind)]
    unfold Mertens.M
    calc
      _ = Mertens.E₁p x / log x +
          (∫ t in 2..x,Mertens.E₁p t / (t * log t ^ 2)) -
            (∫ t in Set.Ioi 2,
              Mertens.E₁p t / (t * log t ^ 2)):= by ring
      _ = _:= by
        rw [← intervalIntegral.integral_interval_add_Ioi
          (bE (by rfl))
          (bE hx)]
        ring
  · exact Mertens.intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact (bE (x:= 2) (by rfl)).mono
      (by grind) (by rfl)
private theorem wE {x:ℝ} (hx:2 ≤ x):
    |Mertens.E₂p x| ≤ (log 4 + 6 + Mertens.E₁) / log x:= by
  have hlog:0 < log x:= by apply log_pos;linarith
  rw [wm hx,abs_le']
  constructor
  · grw [Mertens.E₁p.le (by linarith)]
    have hint:
        ∫ t in Set.Ioi x,Mertens.E₁p t / (t * log t ^ 2) ≥
          (-2 - Mertens.E₁) / log x:= calc
      _ ≥ ∫ t in Set.Ioi x,
          (-2 - Mertens.E₁) / (t * log t ^ 2):= by
        apply MeasureTheory.setIntegral_mono_on
          (br (-2 - Mertens.E₁) hx)
          (bE hx) (by measurability)
        intro y hy
        simp at hy
        have hy1:1 < y:= by linarith
        have hylog:0 < log y:= log_pos hy1
        gcongr
        exact Mertens.E₁p.ge (by linarith)
      _ = _:= fQ (-2 - Mertens.E₁) hx
    grw [hint]
    grind
  · grw [Mertens.E₁p.ge (by linarith)]
    have hint:
        ∫ t in Set.Ioi x,Mertens.E₁p t / (t * log t ^ 2) ≤
          (log 4 + 4) / log x:= calc
      _ ≤ ∫ t in Set.Ioi x,
          (log 4 + 4) / (t * log t ^ 2):= by
        apply MeasureTheory.setIntegral_mono_on
          (bE hx)
          (br (log 4 + 4) hx)
          (by measurability)
        intro y hy
        simp at hy
        have hy1:1 < y:= by linarith
        have hylog:0 < log y:= log_pos hy1
        gcongr
        exact Mertens.E₁p.le (by linarith)
      _ = _:= fQ (log 4 + 4) hx
    grw [hint]
    grind
private theorem xg:
    Mertens.E₂p =O[atTop] (fun x => 1 / log x):= by
  simp only [one_div,isBigO_iff,norm_eq_abs,norm_inv,eventually_atTop,
    ge_iff_le]
  use log 4 + 6 + Mertens.E₁,2
  intro x hx
  convert wE hx using 1
  have hlog:0 < log x:= by apply log_pos;linarith
  grind [abs_of_pos hlog]
theorem sH:
    Tendsto Mertens.E₂p atTop (nhds 0):=
  (isLittleO_one_iff ℝ).mp
    (xg.trans_isLittleO Real.inv_log_eq_o_one)
theorem nf:
    gE Mertens.M:= by
  have herrorNat:Tendsto (fun n:ℕ => Mertens.E₂p (n:ℝ))
      atTop (nhds 0):=
    sH.comp tendsto_natCast_atTop_atTop
  have heq:
      (fun n:ℕ => aQ n - Real.log (Real.log (n:ℝ))) =
        (fun n:ℕ => Mertens.M + Mertens.E₂p (n:ℝ)):= by
    funext n
    have hsum:= Mertens.sum_prime_div_eq (n:ℝ)
    rw [Nat.floor_natCast] at hsum
    have hfin:= nd n
    unfold aQ
    rw [hfin]
    simp only [Finset.sum_filter] at hsum ⊢
    have hsum':
        (∑ p ∈ Finset.Ioc 0 n,
          if p.Prime then (p:ℝ)⁻¹ else 0) =
          Real.log (Real.log (n:ℝ)) + Mertens.M +
            Mertens.E₂p (n:ℝ):= by
      simpa [one_div] using hsum
    rw [hsum']
    ring
  rw [gE]
  have ht:Tendsto
      (fun n:ℕ => Mertens.M + Mertens.E₂p (n:ℝ))
      atTop (nhds Mertens.M):= by
    have hconst:Tendsto (fun _n:ℕ => Mertens.M)
        atTop (nhds Mertens.M):= tendsto_const_nhds
    simpa only [add_zero] using hconst.add herrorNat
  exact ht.congr' (Eventually.of_forall fun n => (congrFun heq n).symm)
end Erdos796
namespace Erdos796
open Filter Topology Asymptotics
theorem kr:
    Tendsto
      (fun n:ℕ =>
        aQ n.sqrt -
          Real.log (Real.log (n.sqrt:ℝ)))
      atTop (nhds Mertens.M):= by
  exact nf.comp jo
theorem gP:
    Tendsto
      (fun n:ℕ =>
        aQ n.sqrt / Real.log (n.sqrt:ℝ))
      atTop (nhds 0):= by
  have hden:Tendsto
      (fun n:ℕ => Real.log (n.sqrt:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp b8
  have herr:Tendsto
      (fun n:ℕ =>
        (aQ n.sqrt -
            Real.log (Real.log (n.sqrt:ℝ))) /
          Real.log (n.sqrt:ℝ))
      atTop (nhds 0):=
    kr.div_atTop hden
  have hlog:Tendsto
      (fun n:ℕ =>
        Real.log (Real.log (n.sqrt:ℝ)) /
          Real.log (n.sqrt:ℝ))
      atTop (nhds 0):= by
    exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hden
  have hsum:= herr.add hlog
  simpa only [zero_add] using hsum.congr'
    (Eventually.of_forall fun n => by ring)
end Erdos796
namespace Erdos796
open Filter Topology Asymptotics
open Real Finset Interval MeasureTheory
open scoped BigOperators Nat.Prime
noncomputable def b4 (n:ℕ):ℝ:=
  ∑ p ∈ Nat.primesLE n.sqrt,
    (Real.log (p:ℝ) / (p:ℝ)) /
      (Real.log (n:ℝ) - Real.log (p:ℝ))
noncomputable def cb (n:ℕ):ℝ:=
  let L:= Real.log (n:ℝ);
  -1 + L / (L - Real.log 2) +
    Real.log (L - Real.log 2) - Real.log (L / 2)
private noncomputable def bJ:ℝ:=
  Real.log 4 + 6 + Mertens.E₁
private theorem rO:0 < bJ:= by
  unfold bJ
  have hlog:0 < Real.log 4:= Real.log_pos (by norm_num)
  have hE:= Mertens.E₁.nonneg
  linarith
private theorem gF {x:ℝ} (hx:1 ≤ x):
    |Mertens.E₁p x| ≤ bJ:= by
  rw [abs_le']
  constructor
  · have hle:= Mertens.E₁p.le hx
    have hE:= Mertens.E₁.nonneg
    unfold bJ
    linarith
  · have hge:= Mertens.E₁p.ge hx
    have hlog:0 ≤ Real.log 4:= (Real.log_pos (by norm_num)).le
    unfold bJ
    linarith
private theorem s1 (m:ℕ):
    Nat.primesLE m = (Finset.Icc 0 m).filter Nat.Prime:= by
  ext p
  simp only [Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨hpm,hp⟩
    exact ⟨⟨Nat.zero_le p,hpm⟩,hp⟩
  · rintro ⟨⟨_,hpm⟩,hp⟩
    exact ⟨hpm,hp⟩
private theorem en {n:ℕ} (hn:4 ≤ n)
    {t:ℝ} (ht:t ∈ Set.Icc 2 (Real.sqrt (n:ℝ))):
    0 < Real.log (n:ℝ) - Real.log t:= by
  have hnpos:0 < (n:ℝ):= by positivity
  have hLpos:0 < Real.log (n:ℝ):=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have htpos:0 < t:= by linarith [ht.1]
  have hlogs:Real.log t ≤ Real.log (Real.sqrt (n:ℝ)):=
    Real.log_le_log htpos ht.2
  rw [Real.log_sqrt hnpos.le] at hlogs
  linarith
private theorem km {n:ℕ} (hn:4 ≤ n)
    {t:ℝ} (ht:t ∈ Set.Icc 2 (Real.sqrt (n:ℝ))):
    deriv (fun y:ℝ =>
      (Real.log (n:ℝ) - Real.log y)⁻¹) t =
      1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2):= by
  have htne:t ≠ 0:= by linarith [ht.1]
  have hden:Real.log (n:ℝ) - Real.log t ≠ 0:=
    ne_of_gt (en hn ht)
  have hbase:HasDerivAt
      (fun y:ℝ => Real.log (n:ℝ) - Real.log y)
      (-(1 / t)) t:= by
    exact ((hasDerivAt_const t (Real.log (n:ℝ))).sub
      (Real.hasDerivAt_log htne)).congr_deriv (by ring)
  calc
    deriv (fun y:ℝ => (Real.log (n:ℝ) - Real.log y)⁻¹) t =
        -(-(1 / t)) / (Real.log (n:ℝ) - Real.log t) ^ 2:=
      (hbase.inv hden).deriv
    _ = 1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2):= by
      field_simp [htne,hden]
private theorem eM {n:ℕ}
    (hn:4 ≤ n):
    IntervalIntegrable
      (deriv (fun y:ℝ =>
        (Real.log (n:ℝ) - Real.log y)⁻¹))
      MeasureTheory.volume 2 (Real.sqrt (n:ℝ)):= by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le]
  · let d:ℝ → ℝ:= fun t =>
      1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2)
    have hd:IntegrableOn d (Set.Icc 2 (Real.sqrt (n:ℝ))):=
      ContinuousOn.integrableOn_Icc fun t ht =>
        ContinuousAt.continuousWithinAt (by
          have htne:t ≠ 0:= by linarith [ht.1]
          have hden:Real.log (n:ℝ) - Real.log t ≠ 0:=
            ne_of_gt (en hn ht)
          dsimp [d]
          exact continuousAt_const.div
            (continuousAt_id.mul
              ((continuousAt_const.sub (Real.continuousAt_log htne)).pow 2))
            (mul_ne_zero htne (pow_ne_zero 2 hden)))
    apply hd.congr
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
    exact (km hn ht).symm
  · have:(2:ℝ) ^ 2 ≤ n:= by exact_mod_cast hn
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by simpa using this)
private theorem pl {n:ℕ} (hn:4 ≤ n):
    ∫ t in 2..Real.sqrt (n:ℝ),
        1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2) =
      2 / Real.log (n:ℝ) -
        1 / (Real.log (n:ℝ) - Real.log 2):= by
  let f:ℝ → ℝ:= fun t =>
    (Real.log (n:ℝ) - Real.log t)⁻¹
  have hsqrt:2 ≤ Real.sqrt (n:ℝ):= by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hn
  have hdiff:∀ t ∈ Set.Icc (2:ℝ) (Real.sqrt (n:ℝ)),
      DifferentiableAt ℝ f t:= by
    intro t ht
    have htne:t ≠ 0:= by linarith [ht.1]
    have hden:Real.log (n:ℝ) - Real.log t ≠ 0:=
      ne_of_gt (en hn ht)
    dsimp [f]
    fun_prop
  have hdiff':∀ t ∈ [[(2:ℝ),Real.sqrt (n:ℝ)]],
      DifferentiableAt ℝ f t:= by
    intro t ht
    rw [Set.uIcc_of_le hsqrt] at ht
    exact hdiff t ht
  have hint:= intervalIntegral.integral_deriv_eq_sub hdiff'
    (eM hn)
  have heq:
      (∫ t in 2..Real.sqrt (n:ℝ),
        1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2)) =
        f (Real.sqrt (n:ℝ)) - f 2:= by
    rw [← hint]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hsqrt,Set.mem_Icc] at ht
    exact km hn ht |>.symm
  rw [heq]
  have hnpos:0 < (n:ℝ):= by positivity
  have hL:Real.log (n:ℝ) ≠ 0:= by
    exact ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  dsimp [f]
  rw [Real.log_sqrt hnpos.le]
  field_simp
  ring_nf
private theorem jw {n:ℕ} (hn:4 ≤ n)
    {t:ℝ} (ht:t ∈ Set.Icc 2 (Real.sqrt (n:ℝ))):
    deriv (fun y:ℝ =>
      Real.log (n:ℝ) /
          (Real.log (n:ℝ) - Real.log y) +
        Real.log (Real.log (n:ℝ) - Real.log y)) t =
      Real.log t /
        (t * (Real.log (n:ℝ) - Real.log t) ^ 2):= by
  have htne:t ≠ 0:= by linarith [ht.1]
  have hden:Real.log (n:ℝ) - Real.log t ≠ 0:=
    ne_of_gt (en hn ht)
  have hbase:HasDerivAt
      (fun y:ℝ => Real.log (n:ℝ) - Real.log y)
      (-(1 / t)) t:= by
    exact ((hasDerivAt_const t (Real.log (n:ℝ))).sub
      (Real.hasDerivAt_log htne)).congr_deriv (by ring)
  have hquot:= (hasDerivAt_const t (Real.log (n:ℝ))).div hbase hden
  have hlog:= hbase.log hden
  calc
    deriv (fun y:ℝ =>
        Real.log (n:ℝ) / (Real.log (n:ℝ) - Real.log y) +
          Real.log (Real.log (n:ℝ) - Real.log y)) t =
        deriv (((fun _:ℝ => Real.log (n:ℝ)) /
          fun y:ℝ => Real.log (n:ℝ) - Real.log y) +
          fun y:ℝ => Real.log (Real.log (n:ℝ) - Real.log y)) t:= rfl
    _ = (0 * (Real.log (n:ℝ) - Real.log t) -
          Real.log (n:ℝ) * -(1 / t)) /
          (Real.log (n:ℝ) - Real.log t) ^ 2 +
        -(1 / t) / (Real.log (n:ℝ) - Real.log t):=
      (hquot.add hlog).deriv
    _ = Real.log t / (t * (Real.log (n:ℝ) - Real.log t) ^ 2):= by
      field_simp [hden]
      ring
private theorem tX {n:ℕ} (hn:4 ≤ n):
    ∫ t in 2..Real.sqrt (n:ℝ),
        Real.log t /
          (t * (Real.log (n:ℝ) - Real.log t) ^ 2) =
      (Real.log (n:ℝ) /
          (Real.log (n:ℝ) -
            Real.log (Real.sqrt (n:ℝ))) +
        Real.log (Real.log (n:ℝ) -
          Real.log (Real.sqrt (n:ℝ)))) -
      (Real.log (n:ℝ) /
          (Real.log (n:ℝ) - Real.log 2) +
        Real.log (Real.log (n:ℝ) - Real.log 2)):= by
  let F:ℝ → ℝ:= fun t =>
    Real.log (n:ℝ) /
        (Real.log (n:ℝ) - Real.log t) +
      Real.log (Real.log (n:ℝ) - Real.log t)
  have hsqrt:2 ≤ Real.sqrt (n:ℝ):= by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hn
  have hdiff:∀ t ∈ [[(2:ℝ),Real.sqrt (n:ℝ)]],
      DifferentiableAt ℝ F t:= by
    intro t ht
    rw [Set.uIcc_of_le hsqrt] at ht
    have htne:t ≠ 0:= by linarith [ht.1]
    have hden:Real.log (n:ℝ) - Real.log t ≠ 0:=
      ne_of_gt (en hn ht)
    dsimp [F]
    fun_prop
  have hdcont:ContinuousOn
      (fun t:ℝ => Real.log t /
        (t * (Real.log (n:ℝ) - Real.log t) ^ 2))
      (Set.Icc 2 (Real.sqrt (n:ℝ))):= by
    intro t ht
    have htne:t ≠ 0:= by linarith [ht.1]
    have hden:Real.log (n:ℝ) - Real.log t ≠ 0:=
      ne_of_gt (en hn ht)
    exact ContinuousAt.continuousWithinAt
      ((Real.continuousAt_log htne).div
        (continuousAt_id.mul
          ((continuousAt_const.sub (Real.continuousAt_log htne)).pow 2))
        (mul_ne_zero htne (pow_ne_zero 2 hden)))
  have hdint:IntervalIntegrable (deriv F) MeasureTheory.volume
      2 (Real.sqrt (n:ℝ)):= by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hsqrt]
    apply (hdcont.integrableOn_Icc).congr
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
    exact (jw hn ht).symm
  have hint:= intervalIntegral.integral_deriv_eq_sub hdiff hdint
  change _ = F (Real.sqrt (n:ℝ)) - F 2
  rw [← hint]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hsqrt,Set.mem_Icc] at ht
  exact (jw hn ht).symm
private theorem lQ {n:ℕ} (hn:4 ≤ n):
    cb n =
      Real.log (Real.sqrt (n:ℝ)) /
          (Real.log (n:ℝ) - Real.log (Real.sqrt (n:ℝ))) -
        ∫ t in 2..Real.sqrt (n:ℝ),
          Real.log t /
            (t * (Real.log (n:ℝ) - Real.log t) ^ 2):= by
  rw [tX hn]
  unfold cb
  have hnpos:0 < (n:ℝ):= by positivity
  have hL:Real.log (n:ℝ) ≠ 0:=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  rw [Real.log_sqrt hnpos.le]
  field_simp
  ring_nf
private noncomputable def e7 (k:ℕ):ℝ:=
  if k.Prime then Real.log (k:ℝ) / (k:ℝ) else 0
@[simp] private theorem logPrimeCoeff_zero:e7 0 = 0:= by
  simp [e7,Nat.not_prime_zero]
@[simp] private theorem logPrimeCoeff_one:e7 1 = 0:= by
  simp [e7,Nat.not_prime_one]
private theorem rN (x:ℝ):
    ∑ k ∈ Finset.Icc 0 ⌊x⌋₊,e7 k =
      Real.log x + Mertens.E₁p x:= by
  have hsets:
      (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime =
        (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime:= by
    ext k
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_,hkx⟩,hk⟩
      exact ⟨⟨hk.pos,hkx⟩,hk⟩
    · rintro ⟨⟨_,hkx⟩,hk⟩
      exact ⟨⟨Nat.zero_le k,hkx⟩,hk⟩
  unfold e7
  rw [← Finset.sum_filter,hsets]
  exact Mertens.sum_log_prime_div_eq x
private theorem sE {n:ℕ} (hn:4 ≤ n):
    b4 n =
      (Real.log (n:ℝ) -
          Real.log (Real.sqrt (n:ℝ)))⁻¹ *
        (Real.log (Real.sqrt (n:ℝ)) +
          Mertens.E₁p (Real.sqrt (n:ℝ))) -
      ∫ t in 2..Real.sqrt (n:ℝ),
        (1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2)) *
          (Real.log t + Mertens.E₁p t):= by
  let f:ℝ → ℝ:= fun t =>
    (Real.log (n:ℝ) - Real.log t)⁻¹
  let s:ℝ:= Real.sqrt (n:ℝ)
  have hsqrt:2 ≤ s:= by
    dsimp [s]
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hn
  have hdiff:∀ t ∈ Set.Icc (2:ℝ) s,
      DifferentiableAt ℝ f t:= by
    intro t ht
    have htne:t ≠ 0:= by linarith [ht.1]
    have hden:Real.log (n:ℝ) - Real.log t ≠ 0:= by
      apply ne_of_gt
      apply en hn
      simpa [s] using ht
    dsimp [f]
    fun_prop
  have hfint:IntegrableOn (deriv f) (Set.Icc (2:ℝ) s):= by
    have hi:= eM hn
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hsqrt] at hi
    simpa [f,s] using hi
  have hab:= sum_mul_eq_sub_integral_mul₁ e7
    (f:= f) logPrimeCoeff_zero logPrimeCoeff_one s hdiff hfint
  rw [← intervalIntegral.integral_of_le hsqrt] at hab
  have hab':
      ∑ k ∈ Finset.Icc 0 ⌊s⌋₊,f k * e7 k =
        f s * (Real.log s + Mertens.E₁p s) -
          ∫ t in 2..s,
            (1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2)) *
              (Real.log t + Mertens.E₁p t):= by
    rw [hab,rN]
    apply congrArg (fun z:ℝ =>
      f s * (Real.log s + Mertens.E₁p s) - z)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hsqrt,Set.mem_Icc] at ht
    dsimp [f]
    rw [km hn (by simpa [s] using ht),
      rN]
  rw [← hab']
  dsimp [s,f]
  unfold b4
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt,s1]
  simp only [Finset.sum_filter,e7]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mem_Icc] at hp
  by_cases hprime:p.Prime
  · simp only [hprime,if_true]
    simp [div_eq_mul_inv,mul_comm,mul_assoc]
  · simp only [hprime,if_false]
    simp
private theorem mY {n:ℕ} (hn:4 ≤ n):
    IntervalIntegrable
      (fun t:ℝ =>
        (1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2)) *
          Mertens.E₁p t)
      MeasureTheory.volume 2 (Real.sqrt (n:ℝ)):= by
  have hsqrt:2 ≤ Real.sqrt (n:ℝ):= by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hsqrt]
  let d:ℝ → ℝ:= fun t =>
    1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2)
  have hdcont:ContinuousOn d
      (Set.Icc 2 (Real.sqrt (n:ℝ))):= by
    intro t ht
    have htne:t ≠ 0:= by linarith [ht.1]
    have hden:Real.log (n:ℝ) - Real.log t ≠ 0:=
      ne_of_gt (en hn ht)
    exact ContinuousAt.continuousWithinAt (by
      dsimp [d]
      exact continuousAt_const.div
        (continuousAt_id.mul
          ((continuousAt_const.sub (Real.continuousAt_log htne)).pow 2))
        (mul_ne_zero htne (pow_ne_zero 2 hden)))
  have hmajor:IntegrableOn (fun t => bJ * d t)
      (Set.Icc 2 (Real.sqrt (n:ℝ))):=
    (continuousOn_const.mul hdcont).integrableOn_Icc
  refine MeasureTheory.Integrable.mono hmajor ?_ ?_
  · exact Measurable.aestronglyMeasurable (by
      fun_prop)
  · filter_upwards
      [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
    have hdnonneg:0 ≤ d t:= by
      dsimp [d]
      exact one_div_nonneg.mpr
        (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
    have hE:= gF (show 1 ≤ t by linarith [ht.1])
    simp only [norm_mul,norm_eq_abs]
    rw [abs_of_nonneg hdnonneg,abs_of_pos rO]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hE hdnonneg
private theorem pX {n:ℕ} (hn:4 ≤ n):
    b4 n - cb n =
      (2 / Real.log (n:ℝ)) *
          Mertens.E₁p (Real.sqrt (n:ℝ)) -
        ∫ t in 2..Real.sqrt (n:ℝ),
          (1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2)) *
            Mertens.E₁p t:= by
  have hsqrt:2 ≤ Real.sqrt (n:ℝ):= by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hn
  have hmainInt:IntervalIntegrable
      (fun t:ℝ =>
        (1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2)) *
          Real.log t)
      MeasureTheory.volume 2 (Real.sqrt (n:ℝ)):= by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hsqrt]
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have htne:t ≠ 0:= by linarith [ht.1]
    have hden:Real.log (n:ℝ) - Real.log t ≠ 0:=
      ne_of_gt (en hn ht)
    exact ContinuousAt.continuousWithinAt (by
      exact (continuousAt_const.div
        (continuousAt_id.mul
          ((continuousAt_const.sub (Real.continuousAt_log htne)).pow 2))
        (mul_ne_zero htne (pow_ne_zero 2 hden))).mul
          (Real.continuousAt_log htne))
  have herrorInt:= mY hn
  have hsplit:
      (∫ t in 2..Real.sqrt (n:ℝ),
        (1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2)) *
          (Real.log t + Mertens.E₁p t)) =
      (∫ t in 2..Real.sqrt (n:ℝ),
        (1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2)) *
          Real.log t) +
      ∫ t in 2..Real.sqrt (n:ℝ),
        (1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2)) *
          Mertens.E₁p t:= by
    rw [← intervalIntegral.integral_add hmainInt herrorInt]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [sE hn,lQ hn,
    hsplit]
  have hnpos:0 < (n:ℝ):= by positivity
  have hL:Real.log (n:ℝ) ≠ 0:=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  rw [Real.log_sqrt hnpos.le]
  field_simp
  ring
private theorem n8 {n:ℕ} (hn:4 ≤ n):
    |b4 n - cb n| ≤
      4 * bJ / Real.log (n:ℝ):= by
  have hsqrt:2 ≤ Real.sqrt (n:ℝ):= by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hn
  have hLpos:0 < Real.log (n:ℝ):=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hden2:0 < Real.log (n:ℝ) - Real.log 2:= by
    exact sub_pos.mpr (Real.strictMonoOn_log (by norm_num)
      (show (n:ℝ) ∈ Set.Ioi 0 by
        simp only [Set.mem_Ioi]
        exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast (show 2 < n by omega)))
  let d:ℝ → ℝ:= fun t =>
    1 / (t * (Real.log (n:ℝ) - Real.log t) ^ 2)
  have hdcont:ContinuousOn d
      (Set.Icc 2 (Real.sqrt (n:ℝ))):= by
    intro t ht
    have htne:t ≠ 0:= by linarith [ht.1]
    have hden:Real.log (n:ℝ) - Real.log t ≠ 0:=
      ne_of_gt (en hn ht)
    exact ContinuousAt.continuousWithinAt (by
      dsimp [d]
      exact continuousAt_const.div
        (continuousAt_id.mul
          ((continuousAt_const.sub (Real.continuousAt_log htne)).pow 2))
        (mul_ne_zero htne (pow_ne_zero 2 hden)))
  have hmajorInt:IntervalIntegrable (fun t => bJ * d t)
      MeasureTheory.volume 2 (Real.sqrt (n:ℝ)):= by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hsqrt]
    exact (continuousOn_const.mul hdcont).integrableOn_Icc
  have hintegral:
      ‖∫ t in 2..Real.sqrt (n:ℝ),d t * Mertens.E₁p t‖ ≤
        bJ *
          (2 / Real.log (n:ℝ) -
            1 / (Real.log (n:ℝ) - Real.log 2)):= by
    calc
      _ ≤ ∫ t in 2..Real.sqrt (n:ℝ),bJ * d t:= by
        apply intervalIntegral.norm_integral_le_of_norm_le hsqrt
        · filter_upwards with t ht
          have ht':t ∈ Set.Icc 2 (Real.sqrt (n:ℝ)):=
            ⟨ht.1.le,ht.2⟩
          have hdnonneg:0 ≤ d t:= by
            dsimp [d]
            exact one_div_nonneg.mpr
              (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
          have hE:= gF
            (show 1 ≤ t by linarith [ht.1])
          simp only [norm_mul,norm_eq_abs]
          rw [abs_of_nonneg hdnonneg]
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hE hdnonneg
        · exact hmajorInt
      _ = bJ *
          (2 / Real.log (n:ℝ) -
            1 / (Real.log (n:ℝ) - Real.log 2)):= by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        simpa [d] using pl hn
  have hintegral':
      ‖∫ t in 2..Real.sqrt (n:ℝ),d t * Mertens.E₁p t‖ ≤
        2 * bJ / Real.log (n:ℝ):= by
    calc
      _ ≤ bJ *
          (2 / Real.log (n:ℝ) -
            1 / (Real.log (n:ℝ) - Real.log 2)):= hintegral
      _ ≤ 2 * bJ / Real.log (n:ℝ):= by
        have hK:= rO.le
        have hrecip:0 ≤
            1 / (Real.log (n:ℝ) - Real.log 2):= by positivity
        calc
          _ ≤ bJ * (2 / Real.log (n:ℝ)):= by
            gcongr
            linarith
          _ = _:= by ring
  rw [pX hn]
  calc
    |(2 / Real.log (n:ℝ)) *
          Mertens.E₁p (Real.sqrt (n:ℝ)) -
        ∫ t in 2..Real.sqrt (n:ℝ),d t * Mertens.E₁p t| ≤
        |(2 / Real.log (n:ℝ)) *
          Mertens.E₁p (Real.sqrt (n:ℝ))| +
        ‖∫ t in 2..Real.sqrt (n:ℝ),d t * Mertens.E₁p t‖:= by
      exact abs_sub _ _
    _ ≤ 2 * bJ / Real.log (n:ℝ) +
        2 * bJ / Real.log (n:ℝ):= by
      gcongr
      rw [abs_mul,abs_of_pos (show 0 < 2 / Real.log (n:ℝ) by positivity)]
      have hE:= gF
        (show 1 ≤ Real.sqrt (n:ℝ) by linarith)
      calc
        (2 / Real.log (n:ℝ)) *
            |Mertens.E₁p (Real.sqrt (n:ℝ))| ≤
            (2 / Real.log (n:ℝ)) * bJ:= by gcongr
        _ = _:= by ring
    _ = 4 * bJ / Real.log (n:ℝ):= by ring
theorem j8:
    Tendsto cb atTop (nhds (Real.log 2)):= by
  have hLtop:Tendsto (fun n:ℕ => Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinvL:Tendsto
      (fun n:ℕ => (Real.log (n:ℝ))⁻¹) atTop (nhds 0):=
    hLtop.inv_tendsto_atTop
  have hu:Tendsto
      (fun n:ℕ => 1 - Real.log 2 * (Real.log (n:ℝ))⁻¹)
      atTop (nhds 1):= by
    have hone:Tendsto (fun _n:ℕ => (1:ℝ)) atTop (nhds 1):=
      tendsto_const_nhds
    have hlogtwo:Tendsto (fun _n:ℕ => Real.log 2)
        atTop (nhds (Real.log 2)):= tendsto_const_nhds
    have:= hone.sub (hlogtwo.mul hinvL)
    simpa using this
  have huinv:Tendsto
      (fun n:ℕ =>
        (1 - Real.log 2 * (Real.log (n:ℝ))⁻¹)⁻¹)
      atTop (nhds 1):= by
    simpa using hu.inv₀ one_ne_zero
  have htwou:Tendsto
      (fun n:ℕ =>
        2 * (1 - Real.log 2 * (Real.log (n:ℝ))⁻¹))
      atTop (nhds 2):= by
    simpa using tendsto_const_nhds.mul hu
  have hlog:Tendsto
      (fun n:ℕ => Real.log
        (2 * (1 - Real.log 2 * (Real.log (n:ℝ))⁻¹)))
      atTop (nhds (Real.log 2)):=
    (Real.continuousAt_log (by norm_num)).tendsto.comp htwou
  have hsimple:Tendsto
      (fun n:ℕ =>
        -1 +
          (1 - Real.log 2 * (Real.log (n:ℝ))⁻¹)⁻¹ +
          Real.log
            (2 * (1 - Real.log 2 * (Real.log (n:ℝ))⁻¹)))
      atTop (nhds (Real.log 2)):= by
    have hminus:Tendsto (fun _n:ℕ => (-1:ℝ))
        atTop (nhds (-1)):= tendsto_const_nhds
    have:= (hminus.add huinv).add hlog
    simpa using this
  have heq:∀ᶠ n:ℕ in atTop,
      cb n =
        -1 +
          (1 - Real.log 2 * (Real.log (n:ℝ))⁻¹)⁻¹ +
          Real.log
            (2 * (1 - Real.log 2 * (Real.log (n:ℝ))⁻¹)):= by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hLpos:0 < Real.log (n:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hden:0 < Real.log (n:ℝ) - Real.log 2:= by
      exact sub_pos.mpr (Real.strictMonoOn_log (by norm_num)
        (show (n:ℝ) ∈ Set.Ioi 0 by
          simp only [Set.mem_Ioi]
          exact_mod_cast (show 0 < n by omega))
        (by exact_mod_cast (show 2 < n by omega)))
    have hfrac:
        Real.log (n:ℝ) /
            (Real.log (n:ℝ) - Real.log 2) =
          (1 - Real.log 2 * (Real.log (n:ℝ))⁻¹)⁻¹:= by
      field_simp
    have hratio:
        (Real.log (n:ℝ) - Real.log 2) /
            (Real.log (n:ℝ) / 2) =
          2 * (1 - Real.log 2 * (Real.log (n:ℝ))⁻¹):= by
      field_simp
    have hhalf:Real.log (n:ℝ) / 2 ≠ 0:= by positivity
    have hlogeq:
        Real.log (Real.log (n:ℝ) - Real.log 2) -
            Real.log (Real.log (n:ℝ) / 2) =
          Real.log
            (2 * (1 - Real.log 2 * (Real.log (n:ℝ))⁻¹)):= by
      rw [← Real.log_div (ne_of_gt hden) hhalf,hratio]
    dsimp [cb]
    rw [hfrac,← hlogeq]
    ring
  exact hsimple.congr' (heq.mono fun _ h => h.symm)
private theorem ja:
    Tendsto
      (fun n:ℕ => b4 n - cb n)
      atTop (nhds 0):= by
  have hLtop:Tendsto (fun n:ℕ => Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper:Tendsto
      (fun n:ℕ => 4 * bJ / Real.log (n:ℝ))
      atTop (nhds 0):= tendsto_const_nhds.div_atTop hLtop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero'
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [eventually_ge_atTop 4] with n hn
    simpa [Real.norm_eq_abs] using n8 hn
  · exact hupper
theorem lP:
    Tendsto b4 atTop (nhds (Real.log 2)):= by
  have hsum:= j8.add
    ja
  simpa only [add_zero] using hsum.congr'
    (Eventually.of_forall fun n => by ring)
theorem mZ:
    Tendsto
      (fun n:ℕ =>
        Real.log (n.sqrt:ℝ) / Real.log (n:ℝ))
      atTop (nhds (1 / 2:ℝ)):= by
  have hLtop:Tendsto (fun n:ℕ => Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall:Tendsto
      (fun n:ℕ => Real.log 2 / Real.log (n:ℝ))
      atTop (nhds 0):= tendsto_const_nhds.div_atTop hLtop
  have hlower:Tendsto
      (fun n:ℕ => (1 / 2:ℝ) -
        Real.log 2 / Real.log (n:ℝ))
      atTop (nhds (1 / 2:ℝ)):= by
    have hhalf:Tendsto (fun _n:ℕ => (1 / 2:ℝ))
        atTop (nhds (1 / 2:ℝ)):= tendsto_const_nhds
    simpa using hhalf.sub hsmall
  have hupper:Tendsto (fun _n:ℕ => (1 / 2:ℝ))
      atTop (nhds (1 / 2:ℝ)):= tendsto_const_nhds
  apply hlower.squeeze' hupper
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hs:2 ≤ n.sqrt:= by
      rw [Nat.le_sqrt]
      omega
    have hspos:0 < (n.sqrt:ℝ):= by positivity
    have hnpos:0 < (n:ℝ):= by positivity
    have hLpos:0 < Real.log (n:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hsqrtlt:Real.sqrt (n:ℝ) < 2 * (n.sqrt:ℝ):= by
      calc
        Real.sqrt (n:ℝ) < (n.sqrt:ℝ) + 1:=
          Real.real_sqrt_lt_nat_sqrt_succ
        _ ≤ 2 * (n.sqrt:ℝ):= by
          exact_mod_cast (show n.sqrt + 1 ≤ 2 * n.sqrt by omega)
    have hlogsLower:
        Real.log (n:ℝ) / 2 - Real.log 2 ≤
          Real.log (n.sqrt:ℝ):= by
      have hstrict:= Real.strictMonoOn_log
        (show Real.sqrt (n:ℝ) ∈ Set.Ioi 0 by
          simp only [Set.mem_Ioi]
          positivity)
        (show 2 * (n.sqrt:ℝ) ∈ Set.Ioi 0 by
          simp only [Set.mem_Ioi]
          positivity)
        hsqrtlt
      rw [Real.log_sqrt hnpos.le,
        Real.log_mul (by norm_num:(2:ℝ) ≠ 0)
          (ne_of_gt hspos)] at hstrict
      linarith
    rw [le_div_iff₀ hLpos]
    calc
      ((1 / 2:ℝ) - Real.log 2 / Real.log (n:ℝ)) *
          Real.log (n:ℝ) =
          Real.log (n:ℝ) / 2 - Real.log 2:= by field_simp
      _ ≤ Real.log (n.sqrt:ℝ):= hlogsLower
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hs:2 ≤ n.sqrt:= by
      rw [Nat.le_sqrt]
      omega
    have hspos:0 < (n.sqrt:ℝ):= by positivity
    have hnpos:0 < (n:ℝ):= by positivity
    have hLpos:0 < Real.log (n:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlogle:
        Real.log (n.sqrt:ℝ) ≤ Real.log (n:ℝ) / 2:= by
      have h:= Real.log_le_log hspos
        (Real.nat_sqrt_le_real_sqrt (a:= n))
      simpa [Real.log_sqrt hnpos.le] using h
    rw [div_le_iff₀ hLpos]
    calc
      Real.log (n.sqrt:ℝ) ≤ Real.log (n:ℝ) / 2:= hlogle
      _ = (1 / 2:ℝ) * Real.log (n:ℝ):= by ring
theorem gO:
    Tendsto
      (fun n:ℕ =>
        Real.log (Real.log (n.sqrt:ℝ)) -
          Real.log (Real.log (n:ℝ)))
      atTop (nhds (-Real.log 2)):= by
  have hratio:= mZ
  have hlogratio:Tendsto
      (fun n:ℕ => Real.log
        (Real.log (n.sqrt:ℝ) / Real.log (n:ℝ)))
      atTop (nhds (Real.log (1 / 2:ℝ))):=
    (Real.continuousAt_log (by norm_num)).tendsto.comp hratio
  have heq:∀ᶠ n:ℕ in atTop,
      Real.log (Real.log (n.sqrt:ℝ)) -
          Real.log (Real.log (n:ℝ)) =
        Real.log
          (Real.log (n.sqrt:ℝ) / Real.log (n:ℝ)):= by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hs:2 ≤ n.sqrt:= by
      rw [Nat.le_sqrt]
      omega
    have hlogs:Real.log (n.sqrt:ℝ) ≠ 0:=
      ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n.sqrt by omega)))
    have hlogn:Real.log (n:ℝ) ≠ 0:=
      ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
    exact (Real.log_div hlogs hlogn).symm
  have hvalue:Real.log (1 / 2:ℝ) = -Real.log 2:= by
    rw [Real.log_div (by norm_num:(1:ℝ) ≠ 0)
      (by norm_num:(2:ℝ) ≠ 0)]
    simp
  rw [← hvalue]
  exact hlogratio.congr' (heq.mono fun _ h => h.symm)
theorem jE:
    Tendsto
      (fun n:ℕ =>
        aQ n.sqrt - Real.log (Real.log (n:ℝ)))
      atTop (nhds (Mertens.M - Real.log 2)):= by
  have hM:Tendsto
      (fun n:ℕ =>
        aQ n.sqrt -
          Real.log (Real.log (n.sqrt:ℝ)))
      atTop (nhds Mertens.M):=
    nf.comp jo
  have hsum:= hM.add gO
  simpa only [sub_eq_add_neg] using hsum.congr'
    (Eventually.of_forall fun n => by ring)
noncomputable def c5 (n:ℕ):ℝ:=
  ∑ p ∈ Nat.primesLE n.sqrt,
    Real.log (n:ℝ) /
      ((p:ℝ) * Real.log ((n:ℝ) / (p:ℝ)))
theorem gh
    {n:ℕ} (hn:4 ≤ n):
    c5 n =
      aQ n.sqrt + b4 n:= by
  unfold c5 aQ b4
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hp':= Nat.mem_primesLE.mp hp
  have hp0:(p:ℝ) ≠ 0:= by exact_mod_cast hp'.2.ne_zero
  have hn0:(n:ℝ) ≠ 0:= by positivity
  have htp:(p:ℝ) ∈ Set.Icc 2 (Real.sqrt (n:ℝ)):= by
    constructor
    · exact_mod_cast hp'.2.two_le
    · exact (show (p:ℝ) ≤ (n.sqrt:ℝ) by exact_mod_cast hp'.1) |>.trans
        Real.nat_sqrt_le_real_sqrt
  have hden:Real.log (n:ℝ) - Real.log (p:ℝ) ≠ 0:=
    ne_of_gt (en hn htp)
  rw [Real.log_div hn0 hp0]
  field_simp
  ring
theorem jD:
    Tendsto
      (fun n:ℕ =>
        c5 n - Real.log (Real.log (n:ℝ)))
      atTop (nhds Mertens.M):= by
  have hsum:= jE.add
    lP
  have heq:∀ᶠ n:ℕ in atTop,
      (aQ n.sqrt - Real.log (Real.log (n:ℝ))) +
          b4 n =
        c5 n - Real.log (Real.log (n:ℝ)):= by
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [gh hn]
    ring
  have ht:= hsum.congr' heq
  convert ht using 1
  ring_nf
end Erdos796
namespace Erdos796
open Filter Topology
open scoped BigOperators Nat.Prime
def cf (n:ℕ):ℕ:=
  ∑ p ∈ Nat.primesLE n.sqrt,Nat.primeCounting (n / p)
theorem d3 (n:ℕ):
    cf n = a6 n +
      ∑ p ∈ Nat.primesLE n.sqrt,Nat.primeCounting (p - 1):= by
  rw [cf,ez,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hp':= Nat.mem_primesLE.mp hp
  have hppos:0 < p:= hp'.2.pos
  have hpdiv:p ≤ n / p:=
    (Nat.le_div_iff_mul_le hppos).2 (Nat.le_sqrt.mp hp'.1)
  have hpred:Nat.primeCounting (p - 1) ≤
      Nat.primeCounting (n / p):=
    Nat.monotone_primeCounting (by omega)
  omega
theorem hO (n:ℕ):
    (∑ p ∈ Nat.primesLE n.sqrt,Nat.primeCounting (p - 1)) ≤
      Nat.primeCounting n.sqrt ^ 2:= by
  calc
    (∑ p ∈ Nat.primesLE n.sqrt,Nat.primeCounting (p - 1)) ≤
        ∑ _p ∈ Nat.primesLE n.sqrt,
          Nat.primeCounting n.sqrt:= by
      apply Finset.sum_le_sum
      intro p hp
      exact Nat.monotone_primeCounting (by
        have hp':= (Nat.mem_primesLE.mp hp).1
        omega)
    _ = Nat.primeCounting n.sqrt ^ 2:= by
      rw [Finset.sum_const,Nat.nsmul_eq_mul,
        Nat.primesLE_card_eq_primeCounting]
      simp [pow_two]
theorem lO (n:ℕ):
    a6 n ≤ cf n:= by
  rw [d3]
  omega
theorem i9 (n:ℕ):
    cf n ≤
      a6 n + Nat.primeCounting n.sqrt ^ 2:= by
  rw [d3]
  exact Nat.add_le_add_left
    (hO n) _
theorem e5:
    Tendsto
      (fun n:ℕ =>
        ((cf n:ℝ) - (a6 n:ℝ)) /
          ac n)
      atTop (nhds 0):= by
  refine squeeze_zero' ?_ ?_
    ElementaryPruningErrors.primeCounting_sqrt_sq_negligible
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      exact div_pos (by positivity)
        (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
    exact div_nonneg (sub_nonneg.mpr (by
      exact_mod_cast lO n)) hscale.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hscale:0 < ac n:= by
      unfold ac
      exact div_pos (by positivity)
        (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
    rw [div_le_div_iff_of_pos_right hscale]
    have hupper:= i9 n
    have hupperReal:(cf n:ℝ) ≤
        (a6 n:ℝ) +
          (Nat.primeCounting n.sqrt ^ 2:ℕ):= by
      exact_mod_cast hupper
    linarith
end Erdos796
namespace Erdos796
open Filter Topology Asymptotics MeasureTheory intervalIntegral
open scoped BigOperators Nat.Prime
noncomputable def dA (n:ℕ):ℝ:=
  ∑ p ∈ Nat.primesLE n.sqrt,
    ((Nat.primeCounting (n / p):ℝ) -
      ((n:ℝ) / (p:ℝ)) /
        Real.log ((n:ℝ) / (p:ℝ)))
theorem floor_natCast_div_natCast (n p:ℕ):
    ⌊(n:ℝ) / (p:ℝ)⌋₊ = n / p:= by
  rw [Nat.floor_div_natCast,Nat.floor_natCast]
theorem nx:
    ∃ C:ℝ,0 < C ∧ ∀ᶠ n:ℕ in atTop,
      |dA n| ≤
        C * (n:ℝ) * aQ n.sqrt /
          Real.log (n.sqrt:ℝ) ^ 2:= by
  obtain ⟨C,hCpos,hC⟩:=
    (isBigO_iff').mp primeCounting_sub_main_isBigO
  rcases Filter.eventually_atTop.mp hC with ⟨X,hX⟩
  refine ⟨C,hCpos,?_⟩
  have hsqrtTop:Tendsto (fun n:ℕ => (n.sqrt:ℝ)) atTop atTop:=
    b8
  filter_upwards [hsqrtTop.eventually (Ici_mem_atTop (max X 3))] with n hn
  have hsqrtThree:(3:ℝ) ≤ (n.sqrt:ℝ):= hn.trans' (le_max_right X 3)
  have hlogS:0 < Real.log (n.sqrt:ℝ):=
    Real.log_pos (by linarith)
  have hterm:∀ p ∈ Nat.primesLE n.sqrt,
      |(Nat.primeCounting (n / p):ℝ) -
          ((n:ℝ) / (p:ℝ)) /
            Real.log ((n:ℝ) / (p:ℝ))| ≤
        C * ((n:ℝ) / (p:ℝ)) /
          Real.log (n.sqrt:ℝ) ^ 2:= by
    intro p hp
    have hp':= Nat.mem_primesLE.mp hp
    have hpPos:0 < p:= hp'.2.pos
    have hpCastPos:(0:ℝ) < (p:ℝ):= by exact_mod_cast hpPos
    have hsquare:n.sqrt * p ≤ n:= by
      exact (Nat.mul_le_mul_left n.sqrt hp'.1).trans (Nat.sqrt_le n)
    have hquot:(n.sqrt:ℝ) ≤ (n:ℝ) / (p:ℝ):= by
      rw [le_div_iff₀ hpCastPos]
      exact_mod_cast hsquare
    have hquotX:X ≤ (n:ℝ) / (p:ℝ):=
      (le_max_left X 3).trans hn |>.trans hquot
    have hraw:= hX _ hquotX
    rw [floor_natCast_div_natCast] at hraw
    have hlogQ:Real.log (n.sqrt:ℝ) ≤
        Real.log ((n:ℝ) / (p:ℝ)):=
      Real.log_le_log (by positivity) hquot
    have hquotNonneg:0 ≤ (n:ℝ) / (p:ℝ):= by positivity
    have hmainNonneg:0 ≤
        ((n:ℝ) / (p:ℝ)) /
          Real.log ((n:ℝ) / (p:ℝ)) ^ 2:= by positivity
    rw [Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hmainNonneg] at hraw
    calc
      |(Nat.primeCounting (n / p):ℝ) -
          ((n:ℝ) / (p:ℝ)) /
            Real.log ((n:ℝ) / (p:ℝ))| ≤
          C * (((n:ℝ) / (p:ℝ)) /
            Real.log ((n:ℝ) / (p:ℝ)) ^ 2):= hraw
      _ ≤ C * ((n:ℝ) / (p:ℝ)) /
          Real.log (n.sqrt:ℝ) ^ 2:= by
        have hsq:Real.log (n.sqrt:ℝ) ^ 2 ≤
            Real.log ((n:ℝ) / (p:ℝ)) ^ 2:= by nlinarith
        rw [mul_div_assoc]
        gcongr
  calc
    |dA n| ≤
        ∑ p ∈ Nat.primesLE n.sqrt,
          |(Nat.primeCounting (n / p):ℝ) -
            ((n:ℝ) / (p:ℝ)) /
              Real.log ((n:ℝ) / (p:ℝ))|:= by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Nat.primesLE n.sqrt,
        C * ((n:ℝ) / (p:ℝ)) /
          Real.log (n.sqrt:ℝ) ^ 2:= by
      exact Finset.sum_le_sum hterm
    _ = C * (n:ℝ) * aQ n.sqrt /
          Real.log (n.sqrt:ℝ) ^ 2:= by
      unfold aQ
      simp_rw [div_eq_mul_inv]
      rw [show
        C * (n:ℝ) * (∑ p ∈ Nat.primesLE n.sqrt,(p:ℝ)⁻¹) *
            (Real.log (n.sqrt:ℝ) ^ 2)⁻¹ =
          (C * (n:ℝ) * (Real.log (n.sqrt:ℝ) ^ 2)⁻¹) *
            (∑ p ∈ Nat.primesLE n.sqrt,(p:ℝ)⁻¹) by ring,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
theorem pc:
    Tendsto
      (fun n:ℕ => dA n / ac n)
      atTop (nhds 0):= by
  obtain ⟨C,hCpos,hbound⟩:= nx
  have hupper:Tendsto
      (fun n:ℕ =>
        (3 * C) *
          (aQ n.sqrt / Real.log (n.sqrt:ℝ)))
      atTop (nhds 0):= by
    simpa using
      gP.const_mul (3 * C)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (g:= fun n:ℕ =>
    (3 * C) *
      (aQ n.sqrt / Real.log (n.sqrt:ℝ)))
  · filter_upwards with n
    positivity
  · filter_upwards [hbound,eventually_ge_atTop 9,
      ca] with n hb hn hlog
    have hnPos:(0:ℝ) < (n:ℝ):= by positivity
    have hlogN:0 < Real.log (n:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hsqrt:3 ≤ n.sqrt:= by
      rw [Nat.le_sqrt]
      omega
    have hlogS:0 < Real.log (n.sqrt:ℝ):=
      Real.log_pos (by exact_mod_cast (show 1 < n.sqrt by omega))
    have hH:0 ≤ aQ n.sqrt:= by
      unfold aQ
      positivity
    rw [Real.norm_eq_abs]
    calc
      |dA n / ac n| =
          |dA n| / ac n:= by
        have hscale:0 < ac n:= by
          unfold ac
          positivity
        rw [abs_div,abs_of_pos hscale]
      _ ≤
          (C * (n:ℝ) * aQ n.sqrt /
            Real.log (n.sqrt:ℝ) ^ 2) /
            ac n:= by
        apply div_le_div_of_nonneg_right hb
        unfold ac
        positivity
      _ = C * aQ n.sqrt * Real.log (n:ℝ) /
          Real.log (n.sqrt:ℝ) ^ 2:= by
        unfold ac
        field_simp
      _ ≤ 3 * C * aQ n.sqrt /
          Real.log (n.sqrt:ℝ):= by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlogS) hlogS]
        have hfac:0 ≤
            C * aQ n.sqrt * Real.log (n.sqrt:ℝ):= by
          positivity
        calc
          C * aQ n.sqrt * Real.log (n:ℝ) *
                Real.log (n.sqrt:ℝ) =
              (C * aQ n.sqrt * Real.log (n.sqrt:ℝ)) *
                Real.log (n:ℝ):= by ring
          _ ≤ (C * aQ n.sqrt * Real.log (n.sqrt:ℝ)) *
                (3 * Real.log (n.sqrt:ℝ)):=
            mul_le_mul_of_nonneg_left hlog hfac
          _ = 3 * C * aQ n.sqrt *
                Real.log (n.sqrt:ℝ) ^ 2:= by ring
      _ = (3 * C) *
          (aQ n.sqrt / Real.log (n.sqrt:ℝ)):= by ring
  · exact hupper
theorem eD:
    ∀ᶠ n:ℕ in atTop,
      (cf n:ℝ) / ac n =
        c5 n +
          dA n / ac n:= by
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hnPos:0 < n:= by omega
  have hn0:(n:ℝ) ≠ 0:= by positivity
  have hlogN:Real.log (n:ℝ) ≠ 0:=
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  rw [cf,Nat.cast_sum]
  unfold c5 dA
  rw [Finset.sum_div,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hp':= Nat.mem_primesLE.mp hp
  have hp0:(p:ℝ) ≠ 0:= by exact_mod_cast hp'.2.ne_zero
  have hpn:p < n:= hp'.1.trans_lt (Nat.sqrt_lt_self (by omega))
  have hloglt:Real.log (p:ℝ) < Real.log (n:ℝ):=
    Real.strictMonoOn_log
      (show (p:ℝ) ∈ Set.Ioi 0 by
        simp only [Set.mem_Ioi]
        exact_mod_cast hp'.2.pos)
      (show (n:ℝ) ∈ Set.Ioi 0 by
        simp only [Set.mem_Ioi]
        exact_mod_cast hnPos)
      (by exact_mod_cast hpn)
  have hlogQ:Real.log ((n:ℝ) / (p:ℝ)) ≠ 0:= by
    rw [Real.log_div hn0 hp0]
    linarith
  unfold ac
  field_simp
  ring
theorem gt:
    Tendsto
      (fun n:ℕ =>
        (cf n:ℝ) / ac n -
          Real.log (Real.log (n:ℝ)))
      atTop (nhds Mertens.M):= by
  have hsum:= jD.add
    pc
  have heq:∀ᶠ n:ℕ in atTop,
      (c5 n - Real.log (Real.log (n:ℝ))) +
          dA n / ac n =
        (cf n:ℝ) / ac n -
          Real.log (Real.log (n:ℝ)):= by
    filter_upwards [eD]
      with n hn
    rw [hn]
    ring
  simpa only [add_zero] using hsum.congr' heq
theorem u5:ft Mertens.M:= by
  have h:= gt.sub
    e5
  rw [ft]
  have heq:
      (fun n:ℕ =>
        (cf n:ℝ) / ac n -
            Real.log (Real.log (n:ℝ)) -
          ((cf n:ℝ) - (a6 n:ℝ)) /
            ac n) =ᶠ[atTop]
      (fun n:ℕ =>
        ((a6 n:ℝ) - leadingTerm n) /
          ac n):= by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0:(n:ℝ) ≠ 0:= by positivity
    have hlogN:Real.log (n:ℝ) ≠ 0:=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    unfold leadingTerm ac
    field_simp
    ring
  have ht:= h.congr' heq
  simpa only [sub_zero] using ht
end Erdos796
namespace Erdos796
open scoped BigOperators Interval
end Erdos796
namespace Erdos796
open Real Finset
end Erdos796
namespace Erdos796
open Filter Topology Asymptotics
open Real Finset Interval MeasureTheory
open ArithmeticFunction hiding log
open scoped BigOperators
end Erdos796
namespace Erdos796
theorem vF:eH Mertens.M:=
  jO Mertens.M u5 qR
theorem s6:iP (1 + Mertens.M + Gamma):=
  fj Mertens.M StructuralFiniteBound.structuralReduction
    (jc qR) vF
theorem erdosProblem796:pJ:=
  ⟨1 + Mertens.M + Gamma,s6⟩
end Erdos796
namespace Erdos796
open Filter Topology
theorem wR (A:Finset ℕ) (m:ℕ):
    b5 A m = (OMA.S_erdos_796.factorPairs A m).card:= rfl
theorem iO (n:ℕ) (A:Finset ℕ):
    Admissible n A ↔ A ⊆ Finset.Icc 1 n ∧
      ∀ m:ℕ,(OMA.S_erdos_796.factorPairs A m).card < 3:= by
  constructor
  · intro h
    exact ⟨h.1,fun m => by have hh:= h.2 m;rw [wR A m] at hh;omega⟩
  · intro h
    exact ⟨h.1,fun m => by have hh:= h.2 m;rw [← wR A m] at hh;omega⟩
theorem x5 (n:ℕ):g3 n = OMA.S_erdos_796.g 3 n:= by
  classical
  let S:Set ℕ:= {a | ∃ A:Finset ℕ,A ⊆ Finset.Icc 1 n ∧ A.card = a ∧
    ∀ m:ℕ,(OMA.S_erdos_796.factorPairs A m).card < 3}
  have hSnonempty:S.Nonempty:= by
    refine ⟨0,∅,?_,rfl,?_⟩
    · intro x hx;exact False.elim (Finset.notMem_empty x hx)
    · intro m;simp [OMA.S_erdos_796.factorPairs]
  have hSbound:∀ b ∈ S,b ≤ (Finset.Icc 1 n).card:= by
    intro a ha
    rcases ha with ⟨A,hsub,rfl,hbound⟩
    exact Finset.card_le_card hsub
  change ((ah n).powerset.filter (Admissible n)).sup Finset.card = sSup S
  apply le_antisymm
  · apply Finset.sup_le
    intro A hA
    have hA':= Finset.mem_filter.mp hA
    have hadm:Admissible n A:= hA'.2
    apply le_csSup
    · exact ⟨(Finset.Icc 1 n).card,hSbound⟩
    · refine ⟨A,?_,rfl,?_⟩
      · exact (iO n A).mp hadm |>.1
      · exact (iO n A).mp hadm |>.2
  · apply csSup_le hSnonempty
    intro a ha
    rcases ha with ⟨A,hsub,rfl,hbound⟩
    apply Finset.le_sup
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,?_⟩
    · exact hsub
    · exact (iO n A).mpr ⟨hsub,hbound⟩
theorem contest_of_external (h0:pJ):
    ∃ (c:ℝ) (ε:ℕ → ℝ),Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n:ℕ in atTop,
        (OMA.S_erdos_796.g 3 n:ℝ) =
          Real.log (Real.log (n:ℝ)) / Real.log (n:ℝ) * (n:ℝ) +
            (c + ε n) * ((n:ℝ) / Real.log (n:ℝ)):= by
  rcases h0 with ⟨c,hc⟩
  let ε:ℕ → ℝ:= fun n => ((g3 n:ℝ) - leadingTerm n) / ac n - c
  refine ⟨c,ε,?_,?_⟩
  · have hsub:= hc.sub (tendsto_const_nhds (x:= c))
    have hz:c - c = 0:= sub_self c
    simpa [ε,hz] using hsub
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0nat:n ≠ 0:= by omega
    have hn0:(n:ℝ) ≠ 0:= Nat.cast_ne_zero.mpr hn0nat
    have hn1:1 < n:= by omega
    have hlog:Real.log (n:ℝ) ≠ 0:= (Real.log_pos (by exact_mod_cast hn1)).ne'
    have hscale:ac n ≠ 0:= by
      rw [ac]
      exact div_ne_zero hn0 hlog
    rw [← x5 n]
    simp only [ε]
    unfold leadingTerm ac
    field_simp [hscale]
    ring
end Erdos796
theorem OMA.solution:type_of% @OMA.S_erdos_796.main:= by
  exact Erdos796.contest_of_external Erdos796.erdosProblem796
