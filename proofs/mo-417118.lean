import OMAStatements.S_mo_417118
import Mathlib

namespace OMA.Aux417118
open MeasureTheory Set Filter Complex
open scoped FourierTransform SchwartzMap Topology BigOperators RealInnerProductSpace

noncomputable def freq (n : ℕ) : ℝ := Real.log n / (2*Real.pi)
noncomputable def wave (n : ℕ) (t : ℝ) : ℂ := (n:ℂ)^(-((t:ℂ)*I))
lemma wave_eq (n : ℕ) (hn : 0<n) (t : ℝ) :
    wave n t = exp (((-2*Real.pi*(t*freq n):ℝ):ℂ)*I) := by
  rw [wave,cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),show (n:ℂ) = ((n:ℝ):ℂ) by simp,
    ← Complex.ofReal_log (by positivity)]
  congr 1; dsimp [freq]; push_cast; field_simp [Real.pi_ne_zero] <;> ring
lemma cont_wave (n : ℕ) (hn : 0<n) : Continuous (wave n) := by
  simp_rw [funext (wave_eq n hn)]; fun_prop
lemma at_node (f : 𝓢(ℝ, ℂ)) (hf : Function.support f ⊆ Ioo 0 4) (n : ℕ) (hn : 0<n) :
    (𝓕 f) (freq n) = ∫ t in (0:ℝ)..4, f t * wave n t := by
  change 𝓕 (f : ℝ → ℂ) (freq n) = _
  rw [Real.fourier_eq',intervalIntegral.integral_of_le (by norm_num)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ioc (0:ℝ) 4)
    (f := fun t => f t * wave n t) (by
      intro x hx; have he : f x = 0 := by
        by_contra h; exact hx ((Ioo_subset_Ioc_self) (hf h))
      simp [he])]
  apply integral_congr_ae; filter_upwards with x
  rw [wave_eq n hn]; simp [real_inner_comm,Real.inner_apply,mul_comm,mul_left_comm,mul_assoc]

noncomputable def weight (b : ℝ) (n : ℕ) : ℝ := 2*Real.pi*(n+b)
def localBound (b : ℝ) : Prop := ∀ N : ℕ, ∀ a : ℕ → ℂ,
    (∫ t in (0:ℝ)..4, ‖∑ n ∈ Finset.Icc 1 N, a n * wave n t‖^2) ≤
      ∑ n ∈ Finset.Icc 1 N, weight b n * ‖a n‖^2

lemma from_constants (c d : ℝ)
    (h : ∀ T : ℝ, 0 < T → ∀ (N : ℕ) (a : ℕ → ℂ),
      (∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2) ≤
        ∑ n ∈ Finset.Icc 1 N, (c*T+2*Real.pi*n+d)*‖a n‖^2) :
    ∃ b : ℝ, 1 ≤ b ∧ localBound b := by
  let b := max 1 ((4*c+d)/(2*Real.pi))
  refine ⟨b,le_max_left ..,?_⟩
  intro N a
  refine (h 4 (by norm_num) N a).trans (Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hb : (4*c+d)/(2*Real.pi) ≤ b := le_max_right .. 
  rw [div_le_iff₀ (by positivity)] at hb
  dsimp [weight];linarith

lemma dual (b : ℝ) (hb : 1 ≤ b) (h : localBound b) (f : 𝓢(ℝ, ℂ))
    (hf : Function.support f ⊆ Ioo 0 4) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖(𝓕 f) (freq n)‖^2 / weight b n ≤ ∫ x, ‖(𝓕 f) x‖^2 := by
  classical
  let S := Finset.Icc 1 N
  let F := fun n => (𝓕 f) (freq n)
  let a := fun n => star (F n) / (weight b n : ℝ)
  let A := fun t => ∑ n ∈ S, a n * wave n t
  have hw (n : ℕ) : 0 < weight b n := by dsimp [weight];positivity
  have hA : Continuous A := by
    apply continuous_finsetSum; intro n hn; exact continuous_const.mul (cont_wave n (Finset.mem_Icc.mp hn).1)
  have hFF := f.continuous
  have hi : (∫ t in (0:ℝ)..4, f t*A t) = ∑ n ∈ S, a n * F n := by
    simp only [A,Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n hn
      have hF := at_node f hf n (Finset.mem_Icc.mp hn).1
      rw [show F n = _ from hF, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro x hx;ring
    · intro n hn
      exact (hFF.mul (continuous_const.mul (cont_wave n (Finset.mem_Icc.mp hn).1))).intervalIntegrable ..
  have hsum (n : ℕ) : (a n * F n).re = ‖F n‖^2 / weight b n := by
    rw [show a n * F n = (star (F n)*F n)/(weight b n : ℝ) by dsimp [a];ring]
    simp [Complex.star_def,Complex.normSq_apply,Complex.sq_norm]
  have hnorm (n : ℕ) : weight b n * ‖a n‖^2 = ‖F n‖^2 / weight b n := by
    simp only [a,norm_div,norm_star,Complex.norm_real, Real.norm_eq_abs,abs_of_pos (hw n)]
    field_simp [(hw n).ne'] <;> ring
  have hbound := h N a
  change (∫ t in (0:ℝ)..4, ‖A t‖^2) ≤ _ at hbound
  simp_rw [hnorm] at hbound
  have hpoint (t : ℝ) : 2*(f t*A t).re ≤ ‖f t‖^2 + ‖A t‖^2 := by
    have hle := Complex.re_le_norm (f t*A t);rw [norm_mul] at hle
    nlinarith [sq_nonneg (‖f t‖-‖A t‖)]
  have hI : (∫ t in (0:ℝ)..4, 2*(f t*A t).re) ≤ (∫ t in (0:ℝ)..4, ‖f t‖^2+‖A t‖^2) := intervalIntegral.integral_mono_on (a := (0:ℝ)) (b := 4) (by norm_num)
    ((continuous_const.mul (Complex.continuous_re.comp (hFF.mul hA))).intervalIntegrable ..)
    (((hFF.norm.pow 2).add (hA.norm.pow 2)).intervalIntegrable ..) (fun t _ => hpoint t)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (f := fun t => ‖f t‖^2) (g := fun t => ‖A t‖^2)
    ((hFF.norm.pow 2).intervalIntegrable ..) ((hA.norm.pow 2).intervalIntegrable ..)] at hI
  have hre : (∫ t in (0:ℝ)..4, (f t * A t).re) = (∫ t in (0:ℝ)..4,f t*A t).re := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤4)]
    exact integral_re (((hFF.mul hA).integrableOn_Icc (a := 0) (b := 4)).mono_set Ioc_subset_Icc_self)
  rw [hre,hi,Complex.re_sum] at hI
  simp_rw [hsum] at hI
  rw [SchwartzMap.integral_norm_sq_fourier, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc (0:ℝ) 4) (f := fun t => ‖f t‖^2) (by
      intro t ht; have hz : f t = 0 := by by_contra he; exact ht (Ioo_subset_Ioc_self (hf he))
      simp [hz]), ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤4)]
  dsimp [S,F] at *
  linarith

def strip : Set ℂ := {z | 0 ≤ z.re ∧ z.re < 1}
def regionR : Set ℂ := {z | 0 < z.re ∧ z.re < 1}
lemma openR : IsOpen regionR :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
lemma subR : regionR ⊆ strip := fun _ h => ⟨h.1.le,h.2⟩
lemma strip_unique (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f strip)
    (hz : ∀ z : ℂ, z.re=0 → |z.im|<1 → f z=0) :
    ∀ z ∈ strip, f z = 0 := by
  classical
  let g := fun z : ℂ => if 0≤z.re then f z ^ 2 else 0
  let V : Set ℂ := {z | z.re < 1 ∧ |z.im| < 1}
  have hV : IsOpen V := (isOpen_lt continuous_re continuous_const).inter
    (isOpen_lt continuous_im.abs continuous_const)
  have hpre : IsPreconnected V := by
    have hc := (convex_halfSpace_re_lt (1:ℝ)).inter
      ((convex_halfSpace_im_gt (-1:ℝ)).inter (convex_halfSpace_im_lt (1:ℝ)))
    convert! hc.isPreconnected using 1
    ext z; simp [V,abs_lt]
  have hg : DifferentiableOn ℂ g V := by
    intro z h
    have hv := h.1
    by_cases hp : 0<z.re
    · have he : g =ᶠ[𝓝 z] fun u => f u^2 := by
        filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hp] with u hu
        simp [g,hu.le]
      exact (((hd z ⟨hp.le,hv⟩).differentiableAt (mem_of_superset (openR.mem_nhds ⟨hp,hv⟩) subR)).pow 2).congr_of_eventuallyEq he |>.differentiableWithinAt
    by_cases hm : z.re<0
    · have he : g =ᶠ[𝓝 z] fun _ => (0:ℂ) := by
        filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hm] with u hu
        simp [g,not_le.mpr hu]
      exact (differentiableAt_const (𝕜 := ℂ) (0:ℂ)).congr_of_eventuallyEq he |>.differentiableWithinAt
    have he : z.re=0 := by linarith
    have hz0 := hz z he h.2
    have hs : z ∈ strip := ⟨by rw [he],hv⟩
    have ha : HasDerivWithinAt g 0 strip z := by
      have H := ((hd z hs).hasDerivWithinAt.pow 2)
      simp [hz0] at H
      exact H.congr (fun u hu => by simp [g,hu.1]) (by simp [g,hs.1])
    let L : Set ℂ := {u | u.re < 0}
    have hb : HasDerivWithinAt g 0 L z := (hasDerivWithinAt_const z L (0:ℂ)).congr
      (fun u hu => if_neg (not_le.mpr hu)) (by simp [g,hs.1,hz0])
    apply (ha.union hb).differentiableWithinAt.differentiableAt ?_ |>.differentiableWithinAt
    apply mem_of_superset ((isOpen_lt continuous_re continuous_const).mem_nhds hv)
    intro u hu; by_cases e : 0 ≤ u.re
    · exact Or.inl ⟨e,hu⟩
    · exact Or.inr (lt_of_not_ge e)
  have hvan : EqOn g (fun _ => 0) V := by
    apply (hg.analyticOnNhd hV).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hpre (z₀ := -1)
    · norm_num [V]
    · have hneg : (-1:ℂ).re<0 := by norm_num
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hneg] with z hz
      simp [g,not_le.mpr hz]
  have hr : EqOn f (fun _ => 0) regionR := by
    apply ((hd.mono subR).analyticOnNhd openR).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      ((convex_halfSpace_re_gt (0:ℝ)).inter (convex_halfSpace_re_lt (1:ℝ))).isPreconnected
      (z₀ := 1/2)
    · norm_num [regionR]
    · have H : (1/2:ℂ) ∈ V := by norm_num [V]
      have P : (1/2:ℂ) ∈ regionR := by norm_num [regionR]
      filter_upwards [hV.mem_nhds H,openR.mem_nhds P] with u hu hpr
      have := hvan hu
      simpa [g,hpr.1.le] using this
  intro z h
  by_cases hp : 0<z.re
  · exact hr ⟨hp,h.2⟩
  have e : z.re=0 := by linarith [h.1]
  let u := fun n : ℕ => z+((1/((n:ℝ)+2):ℝ):ℂ)
  have hu (n : ℕ) : u n ∈ regionR := by
    dsimp [u,regionR]; simp only [Complex.add_re,Complex.ofReal_re,e,zero_add,Set.mem_setOf_eq]
    exact ⟨by positivity,(div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩
  have ht : Tendsto u atTop (𝓝 z) := by
    have H : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [u] using tendsto_const_nhds (x:=z) |>.add (Complex.continuous_ofReal.continuousAt.tendsto.comp H)
  have H := (hd z h).continuousWithinAt.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ht (Eventually.of_forall fun n => subR (hu n)))
  exact tendsto_nhds_unique H (by simpa only [Function.comp_def,funext (fun n => hr (hu n))] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0)))

noncomputable abbrev B := lp (fun _ : ℝ => ℂ) ⊤
noncomputable def wt (x : ℝ) := (1+x^2)*Real.exp (-max x 0)
lemma wt_pos (x : ℝ) : 0<wt x := by unfold wt; positivity
noncomputable def raw (f : 𝓢(ℝ,ℂ)) (k : ℕ) (z : ℂ) (x : ℝ) :=
  (wt x : ℂ) * (x:ℂ)^k * f x * exp (z*x)
lemma raw_norm (f : 𝓢(ℝ,ℂ)) (k : ℕ) (z : ℂ) (x : ℝ) :
    ‖raw f k z x‖ = (1+x^2)*‖x‖^k*‖f x‖*Real.exp (-max x 0+z.re*x) := by
  simp only [raw,norm_mul,norm_pow,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wt_pos x),wt,Real.exp_add]
  rw [abs_of_pos (by positivity : 0 < 1+x^2),abs_of_pos (Real.exp_pos _)] <;> ring
noncomputable def Cst (f : 𝓢(ℝ,ℂ)) (k : ℕ) :=
  SchwartzMap.seminorm ℝ k 0 f + SchwartzMap.seminorm ℝ (k+2) 0 f
lemma raw_major (f : 𝓢(ℝ,ℂ)) (k : ℕ) (z : ℂ) (hz : z ∈ strip) (x : ℝ) :
    ‖raw f k z x‖ ≤ Cst f k := by
  rw [raw_norm]
  have he : -max x 0+z.re*x≤0 := by
    rcases le_or_gt x 0 with h|h
    · rw [max_eq_right h];nlinarith [mul_nonpos_of_nonneg_of_nonpos hz.1 h]
    · rw [max_eq_left h.le];nlinarith [mul_nonneg (sub_nonneg.mpr hz.2.le) h.le]
  have h1 := SchwartzMap.norm_pow_mul_le_seminorm ℝ f k x
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ f (k+2) x
  have he' : Real.exp (-max x 0+z.re*x)≤1 := Real.exp_le_one_iff.mpr he
  calc
    _ ≤ (1+x^2)*‖x‖^k*‖f x‖ := mul_le_of_le_one_right (by positivity) he'
    _ = ‖x‖^k*‖f x‖ + ‖x‖^(k+2)*‖f x‖ := by rw [pow_add,Real.norm_eq_abs,sq_abs];ring
    _ ≤ _ := add_le_add h1 h2
noncomputable def curve (f : 𝓢(ℝ,ℂ)) (k : ℕ) (z : ℂ) : B := by
  classical
  exact if hz : z ∈ strip then ⟨raw f k z,memℓp_infty ⟨Cst f k,by
    rintro _ ⟨x,rfl⟩; exact raw_major _ _ _ hz x⟩⟩ else 0
lemma curve_apply (f : 𝓢(ℝ,ℂ)) (k : ℕ) {z : ℂ} (hz : z ∈ strip) (x : ℝ) :
    curve f k z x = raw f k z x := by simp [curve,hz]
lemma series_err (a d : ℂ) : ‖exp (a+d)-exp a-d*exp a‖ ≤
    3*‖d‖^2*max ‖exp a‖ ‖exp (a+d)‖ := by
  by_cases h : ‖d‖≤1
  · have he : exp (a+d)-exp a-d*exp a = (exp d-1-d)*exp a := by rw [exp_add];ring
    rw [he,norm_mul]
    calc
      _ ≤ ‖d‖^2*‖exp a‖ := mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_one_sub_id_le h) (norm_nonneg _)
      _ ≤ _ := mul_le_mul (by nlinarith [sq_nonneg ‖d‖]) (le_max_left ..) (norm_nonneg _) (by positivity)
  · have H := (norm_sub_le (exp (a+d)-exp a) (d*exp a)).trans
        (add_le_add_left (norm_sub_le _ _) _)
    rw [norm_mul] at H
    let m := max ‖exp a‖ ‖exp (a+d)‖
    have hA : ‖exp a‖ ≤ m := le_max_left _ _
    have hB : ‖exp (a+d)‖ ≤ m := le_max_right _ _
    have ha := mul_le_mul_of_nonneg_left hA (norm_nonneg d)
    change _≤3*‖d‖^2*m
    have hm : 0≤ m := (norm_nonneg _).trans hA
    nlinarith [mul_nonneg (by nlinarith [sq_nonneg (‖d‖-1)] : 0≤3*‖d‖^2-‖d‖-2) hm]
lemma curve_deriv (f : 𝓢(ℝ,ℂ)) (k : ℕ) {z : ℂ} (hz : z ∈ strip) :
    HasDerivWithinAt (curve f k) (curve f (k+1) z) strip z := by
  apply HasDerivWithinAt.of_isLittleO
  apply Asymptotics.IsBigO.trans_isLittleO (g := fun y : ℂ => ‖y-z‖^2)
    _ ((Asymptotics.isLittleO_pow_sub_sub z (by decide : 1<2)).mono nhdsWithin_le_nhds)
  apply Asymptotics.IsBigO.of_bound (3*Cst f (k+2))
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply lp.norm_le_of_forall_le (by dsimp [Cst]; positivity)
  intro x
  simp only [lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    curve_apply f _ hy,curve_apply f _ hz,raw]
  let D : ℂ := (y-z)*x
  let A : ℂ := z*x
  let W : ℂ := (wt x : ℂ)*(x:ℂ)^k*f x
  have hE : A+D=y*x := by dsimp [A,D];ring
  have he := series_err A D
  rw [hE] at he
  have eq : (wt x:ℂ)*(x:ℂ)^k*f x*exp (y*x) - wt x*(x:ℂ)^k*f x*exp (z*x) -
      (y-z)*(wt x*(x:ℂ)^(k+1)*f x*exp (z*x)) = W*(exp (y*x)-exp A-D*exp A) := by
    dsimp [W,A,D];rw [pow_succ];ring
  rw [eq,norm_mul]
  have hnorm (s : ℂ) (hs : s ∈ strip) : ‖W‖*‖(x:ℂ)‖^2*‖exp (s*x)‖ ≤ Cst f (k+2) := by
    convert! raw_major f (k+2) s hs x using 1
    simp [raw,W,norm_mul,norm_pow,pow_add];ring
  have H := mul_le_mul_of_nonneg_left he (norm_nonneg W)
  dsimp [D] at H
  rw [norm_mul (y-z) (x:ℂ),mul_pow] at H
  rcases le_total ‖exp A‖ ‖exp (y*x)‖ with hh|hh
  · rw [max_eq_right hh] at H
    nlinarith [mul_le_mul_of_nonneg_right (hnorm y hy) (sq_nonneg ‖y-z‖)]
  · rw [max_eq_left hh] at H
    nlinarith [mul_le_mul_of_nonneg_right (hnorm z hz) (sq_nonneg ‖y-z‖)]

lemma strip_subspace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℂ E) (hc : IsClosed (S : Set E)) (v : ℂ → E)
    (hd : DifferentiableOn ℂ v strip)
    (hi : ∀ z : ℂ, z.re = 0 → |z.im| < 1 → v z ∈ S) :
    ∀ z ∈ strip, v z ∈ S := by
  letI : IsClosed (S : Set E) := hc
  intro z hz
  by_contra hn
  have hne : S.mkQL (v z) ≠ 0 := fun h => hn ((Submodule.Quotient.mk_eq_zero S).mp h)
  obtain ⟨L,_,hL⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hne)
  have hD : DifferentiableOn ℂ (fun u => L (S.mkQL (v u))) strip :=
    L.differentiable.comp_differentiableOn (S.mkQL.differentiable.comp_differentiableOn hd)
  have hh := strip_unique _ hD (fun u hu hu' => by
    have hq : S.mkQL (v u) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (hi u hu hu')
    rw [hq,map_zero]) z hz
  rw [hL] at hh
  exact (norm_ne_zero_iff.mpr hne) (Complex.ofReal_eq_zero.mp hh)

noncomputable def jets (f g : 𝓢(ℝ,ℂ)) (z : ℂ) : B × B :=
  (curve f 0 z, curve g 0 z + z • curve f 0 z)
lemma jets_in_subspace (S : Submodule ℂ (B × B)) (hc : IsClosed (S : Set (B×B)))
    (f g : 𝓢(ℝ,ℂ)) (hi : ∀ z : ℂ, z.re = 0 → |z.im|<1 → jets f g z ∈ S) :
    ∀ z ∈ strip, jets f g z ∈ S := by
  apply strip_subspace S hc _ _ hi
  intro z hz
  exact (curve_deriv f 0 hz).differentiableWithinAt.prodMk
    ((curve_deriv g 0 hz).differentiableWithinAt.add
      (differentiableWithinAt_id.smul (curve_deriv f 0 hz).differentiableWithinAt))

lemma freq_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ freq n := div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
lemma freq_step (n : ℕ) (hn : 1 ≤ n) :
    0  ≤  freq (n+1)-freq n ∧ freq (n+1)-freq n  ≤  1/(2*Real.pi*n) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have h1 : 0<(n:ℝ)+1 := by positivity
  dsimp [freq]; push_cast
  rw [← sub_div, ← Real.log_div h1.ne' hn'.ne']
  have hh : 1 ≤ ((n:ℝ)+1)/n := (le_div_iff₀ hn').2 (by linarith)
  refine ⟨div_nonneg (Real.log_nonneg hh) (by positivity),?_⟩
  have h := Real.log_le_sub_one_of_pos (div_pos h1 hn')
  calc
    _  ≤  (((n:ℝ)+1)/n-1)/(2*Real.pi) := by gcongr
    _ = _ := by field_simp <;> ring

lemma freq_exp (n : ℕ) (hn : 1 ≤ n) : Real.exp (freq n)^2  ≤  Real.sqrt n := by
  have hp := Real.pi_gt_three
  have hlog := Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ))
  rw [← Real.exp_nat_mul,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by exact_mod_cast hn : 0<(n:ℝ))]
  apply Real.exp_le_exp.mpr
  norm_num [freq]; field_simp; nlinarith [mul_le_mul_of_nonneg_right hp.le hlog]

lemma cell_integral (F : 𝓢(ℝ,ℂ)) (a c M : ℝ) (hac : a ≤ c) (hM : 0 ≤ M)
    (h0 : ∀ t∈Icc a c, ‖F t‖  ≤  M) (h1 : ∀ t∈Icc a c, ‖deriv F t‖  ≤  M) :
    (∫ t in a..c, ‖F t‖^2)  ≤  (c-a)*‖F a‖^2 + 2*M^2*(c-a)^2 := by
  have hf := F.differentiable
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x (_ : x∈Icc a c) => (hf x).hasDerivAt.hasDerivWithinAt) (fun x hx => h1 x (Ico_subset_Icc_self hx))
  have hpt (t : ℝ) (ht : t∈Icc a c) : ‖F t‖^2  ≤  ‖F a‖^2+2*M^2*(c-a) := by
    have he := (norm_sub_norm_le (F t) (F a)).trans (H t ht)
    have hsum : ‖F t‖+‖F a‖  ≤  2*M := by linarith [h0 t ht,h0 a (left_mem_Icc.mpr hac)]
    have hdiff : ‖F t‖-‖F a‖  ≤  M*(c-a) := he.trans (by gcongr;exact ht.2)
    nlinarith [mul_le_mul hdiff hsum (by positivity : 0 ≤ ‖F t‖+‖F a‖) (mul_nonneg hM (sub_nonneg.mpr hac))]
  have hi := intervalIntegral.integral_mono_on hac ((F.continuous.norm.pow 2).intervalIntegrable ..)
    (continuous_const.intervalIntegrable (μ:=volume) a c) hpt
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  exact hi.trans_eq (by ring)

lemma sampling_cell (b L : ℝ) (hb : 1 ≤ b) (hL : 0 ≤ L) (F : 𝓢(ℝ,ℂ))
    (hF : ∀ t : ℝ, wt t*‖F t‖ ≤ L ∧ wt t*‖deriv F t‖ ≤ L) (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in freq n..freq (n+1), ‖F t‖^2)  ≤  ‖F (freq n)‖^2 / weight b n +
      (b+2)*L^2*Real.sqrt (n+1)/(n:ℝ)^2 := by
  have hpos : 0<(n:ℝ) := by exact_mod_cast hn
  have hp := Real.pi_gt_three
  let c := freq (n+1)
  let a := freq n
  let M := L*Real.exp c
  have ⟨hl,hu⟩ := freq_step n hn
  change 0 ≤ c-a at hl
  change c-a ≤ _ at hu
  have ha : a ≤ c := by linarith
  have hM : 0 ≤ M := mul_nonneg hL (Real.exp_pos _).le
  have h0 (t : ℝ) (ht : t∈Icc a c) (s : ℝ) (hs : 0 ≤ s) (he : wt t*s ≤ L) : s ≤ M := by
    have ht' : 0 ≤ t := (freq_nonneg hn).trans ht.1
    rw [wt,max_eq_left ht'] at he
    have hineq : Real.exp (-t)*s ≤ L := by nlinarith [mul_nonneg (sq_nonneg t) (mul_nonneg (Real.exp_pos (-t)).le hs)]
    rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)] at hineq
    exact hineq.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hL)
  have hi := cell_integral F a c M ha hM
    (fun t ht => h0 t ht _ (norm_nonneg _) (hF t).1) (fun t ht => h0 t ht _ (norm_nonneg _) (hF t).2)
  have hMa := h0 a (left_mem_Icc.mpr ha) _ (norm_nonneg _) (hF a).1
  have hsq : ‖F a‖^2 ≤ M^2 := by gcongr
  have hu' : c-a ≤ 1/(n:ℝ) := hu.trans (by gcongr; nlinarith)
  have hd : c-a  ≤  1/weight b n + b/(n:ℝ)^2 := by
    refine hu.trans ?_
    dsimp [weight]
    have hw : 0<(n:ℝ)+b := by positivity
    have H : (1/(2*Real.pi*n):ℝ) = 1/(2*Real.pi*(n+b)) + b/(n*(n+b)*(2*Real.pi)) := by field_simp <;> ring
    rw [H]; gcongr
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2*Real.pi-1) (mul_nonneg hpos.le hw.le),mul_nonneg hpos.le (by linarith : 0 ≤ b)]
  have hA : M^2  ≤  L^2*Real.sqrt (n+1) := by
    dsimp [M,c]; rw [mul_pow];gcongr;exact_mod_cast freq_exp (n+1) (by omega)
  change (∫ t in a..c, _)  ≤  _
  calc
    _  ≤  _ := hi
    _  ≤  (1/weight b n + b/(n:ℝ)^2) * ‖F a‖^2 + 2*M^2*(1/(n:ℝ))^2 := by gcongr
    _ = ‖F a‖^2/weight b n + ((b*‖F a‖^2+2*M^2)/(n:ℝ)^2) := by ring
    _  ≤  ‖F a‖^2/weight b n + ((b+2)*M^2/(n:ℝ)^2) := by gcongr; nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ b)]
    _  ≤  _ := by rw [mul_assoc (b+2)];gcongr

lemma sqrt_tail (t : ℝ) (ht : 1  ≤  t) :
    Real.sqrt (t+1)/t^2  ≤  8*(1/Real.sqrt t - 1/Real.sqrt (t+1)) := by
  let A := Real.sqrt t
  let B' := Real.sqrt (t+1)
  have ha : 0<A := Real.sqrt_pos.2 (by linarith)
  have hb : 0<B' := Real.sqrt_pos.2 (by linarith)
  have h1 : A^2=t := Real.sq_sqrt (by linarith)
  have h2 : B'^2=t+1 := Real.sq_sqrt (by linarith)
  change B'/t^2  ≤  8*(1/A-1/B')
  have hBA : B' ≤ 2*A := by by_contra! hh; nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 2*A+B' by positivity)]
  have hplus : 1/A - 1/B' = 1/(A*B'*(A+B')) := by
    field_simp; nlinarith
  rw [hplus,mul_one_div,div_le_div_iff₀ (by positivity : 0<t^2) (by positivity)]
  calc
    B'*(A*B'*(A+B')) = B'^2*A*(A+B') := by ring
    _  ≤  (2*t)*A*(3*A) := by gcongr <;> nlinarith
    _  ≤  8*t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (by norm_num : (0:ℝ) ≤ 2),congrArg (fun x : ℝ => x*t) h1]

lemma square_integrable (F : 𝓢(ℝ,ℂ)) : Integrable (fun x => ‖F x‖^2) := by
  simpa using (F.memLp (μ:=volume) (p:=2)).integrable_norm_pow (by norm_num)

lemma truncated_sampling (b L : ℝ) (hb : 1 ≤ b) (hL : 0 ≤ L) (h : localBound b)
    (f : 𝓢(ℝ,ℂ)) (hf : Function.support f ⊆ Ioo 0 4)
    (hF : ∀ t : ℝ, wt t*‖(𝓕 f) t‖ ≤ L ∧ wt t*‖deriv (𝓕 f : 𝓢(ℝ,ℂ)) t‖ ≤ L)
    (K : ℕ) (hK : 2 ≤ K) :
    ‖(𝓕 f) 0‖^2 / weight b 1  ≤  (∫ x in Iic (freq K), ‖(𝓕 f) x‖^2) +
      (b+2)*L^2*8/Real.sqrt K := by
  let F := 𝓕 f
  let D := (b+2)*L^2*8
  let Q := fun n : ℕ => ‖F (freq n)‖^2/weight b n
  have hQ (n : ℕ) : 0 ≤ Q n := by dsimp [Q,weight]; positivity
  have hfreq : freq 1 = 0 := by norm_num [freq]
  have H (M : ℕ) (hm : K ≤ M) : (∫ x in freq K..freq M, ‖F x‖^2)  ≤ 
      (∑ n ∈ Finset.Ico K M, Q n) + D*(1/Real.sqrt K-1/Real.sqrt M) := by
    induction M,hm using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have ht := sampling_cell b L hb hL F hF n (by omega)
      have hs := sqrt_tail (n:ℝ) (by exact_mod_cast (show 1 ≤ n by omega))
      have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (b+2)*L^2)
      rw [← intervalIntegral.integral_add_adjacent_intervals (f:=fun t => ‖F t‖^2)
        ((F.continuous.norm.pow 2).intervalIntegrable (μ:=volume) (freq K) (freq n))
        ((F.continuous.norm.pow 2).intervalIntegrable (μ:=volume) (freq n) (freq (n+1))),
        Finset.sum_Ico_succ_top hn]
      simp only [Nat.cast_add,Nat.cast_one]
      dsimp only [D,Q] at *
      linear_combination ih + ht + hh
  have H' (M : ℕ) (hm : K ≤ M) : Q 1 + (∫ x in freq K..freq M, ‖F x‖^2)  ≤ 
      (∫ x, ‖F x‖^2) + D/Real.sqrt K := by
    have hinc : insert 1 (Finset.Ico K M) ⊆ Finset.Icc 1 M := by
      intro n hn; simp only [Finset.mem_insert,Finset.mem_Ico,Finset.mem_Icc] at *;omega
    have hin : 1 ∉ Finset.Ico K M := by simp;omega
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f:=Q) hinc (fun n _ _ => hQ n)
    rw [Finset.sum_insert hin] at hs
    have hd : (∑ n ∈ Finset.Icc 1 M, Q n)  ≤  ∫ x, ‖F x‖^2 := dual b hb h f hf M
    have hD : 0 ≤ D := by dsimp [D];positivity
    have hp := mul_nonneg hD (by positivity : 0 ≤ 1/Real.sqrt M)
    have hc := H M hm
    linarith [show D*(1/Real.sqrt K) = D/Real.sqrt K by ring]
  have tend : Tendsto freq atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by positivity)
  have ht := intervalIntegral_tendsto_integral_Ioi (freq K) (square_integrable F).integrableOn tend
  have hh := le_of_tendsto ((tendsto_const_nhds (x:=Q 1)).add ht)
    ((eventually_ge_atTop K).mono fun M hm => H' M hm)
  have hd := integral_add_compl measurableSet_Iic (square_integrable F) (s:=Iic (freq K))
  rw [compl_Iic] at hd
  simpa only [Q,hfreq,F] using (show Q 1  ≤  (∫ x in Iic (freq K), ‖F x‖^2) + D/Real.sqrt K by linarith)

lemma at_zero (F : 𝓢(ℝ,ℂ)) (x : ℝ) : curve F 0 0 x = wt x*F x := by
  have hz : (0:ℂ) ∈ strip := by norm_num [strip]
  simp [curve_apply _ _ hz,raw]
noncomputable def valMap : 𝓢(ℝ,ℂ) →ₗ[ℂ] B where
  toFun f := curve f 0 0
  map_add' f g := by ext x; simp [at_zero,mul_add]
  map_smul' c f := by ext x; simp [at_zero,smul_eq_mul,mul_left_comm]
noncomputable def pack : 𝓢(ℝ,ℂ) →ₗ[ℂ] B×B :=
  valMap.prod (valMap.comp (SchwartzMap.derivCLM ℂ ℂ).toLinearMap)
lemma pack_fst (F : 𝓢(ℝ,ℂ)) (x : ℝ) : (pack F).1 x = wt x*F x := at_zero ..
lemma pack_snd (F : 𝓢(ℝ,ℂ)) (x : ℝ) : (pack F).2 x = wt x*deriv F x := at_zero ..
def supported : Submodule ℂ 𝓢(ℝ,ℂ) where
  carrier := {f | ∀ t, t ∉ Ioo 0 4 → f t = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg t ht; simp [hf t ht,hg t ht]
  smul_mem' := by intro c f hf t ht; simp [hf t ht]
noncomputable def allowed : Submodule ℂ (B×B) :=
  supported.map (pack.comp (FourierTransform.fourierCLM ℂ 𝓢(ℝ,ℂ)).toLinearMap)
lemma mem_allowed (j : B×B) : j ∈ allowed ↔ ∃ f : 𝓢(ℝ,ℂ), Function.support f ⊆ Ioo 0 4 ∧ pack (𝓕 f) = j := by
  constructor
  · rintro ⟨f,hf,e⟩; exact ⟨f,fun t ht => by by_contra hn;exact ht (hf t hn),e⟩
  · rintro ⟨f,hf,e⟩; exact ⟨f,fun t ht => by by_contra hn; exact ht (hf hn),e⟩
lemma pack_norm_bound (F : 𝓢(ℝ,ℂ)) (t : ℝ) :
    wt t*‖F t‖  ≤  ‖pack F‖ ∧ wt t*‖deriv F t‖  ≤  ‖pack F‖ := by
  constructor
  · have h := (lp.norm_apply_le_norm ENNReal.top_ne_zero (pack F).1 t).trans (norm_fst_le _)
    simpa [pack_fst,norm_mul,Real.norm_eq_abs,abs_of_pos (wt_pos _)] using h
  · have h := (lp.norm_apply_le_norm ENNReal.top_ne_zero (pack F).2 t).trans (norm_snd_le _)
    simpa [pack_snd,norm_mul,Real.norm_eq_abs,abs_of_pos (wt_pos _)] using h
lemma closed_sampling (b : ℝ) (hb : 1 ≤ b) (h : localBound b) (G : 𝓢(ℝ,ℂ))
    (hG : pack G ∈ allowed.topologicalClosure) :
    ‖G 0‖^2/weight b 1  ≤  ∫ x, ‖G x‖^2 := by
  change pack G ∈ closure (allowed : Set (B×B)) at hG
  obtain ⟨j,hj,hlim⟩ := mem_closure_iff_seq_limit.mp hG
  choose f hf he using fun i => (mem_allowed (j i)).1 (hj i)
  have hseq : Tendsto (fun i => pack (𝓕 (f i))) atTop (𝓝 (pack G)) := by simpa only [he] using hlim
  have hpoint (x : ℝ) : Tendsto (fun i => (𝓕 (f i)) x) atTop (𝓝 (G x)) := by
    have hv := ((lp.evalCLM ℂ (fun _ : ℝ => ℂ) ⊤ x).continuous.tendsto _).comp ((continuous_fst.tendsto _).comp hseq)
    change Tendsto (fun i => (pack (𝓕 (f i))).1 x) _ (𝓝 ((pack G).1 x)) at hv
    simp only [pack_fst] at hv
    have hw : (wt x : ℂ) ≠ 0 := by exact_mod_cast (wt_pos x).ne'
    simpa [←mul_assoc,hw] using (tendsto_const_nhds (x:=(wt x:ℂ)⁻¹)).mul hv
  let L := ‖pack G‖+1
  have hL : 0 ≤ L := by dsimp [L];positivity
  have hbd : ∀ᶠ i in atTop, ‖pack (𝓕 (f i))‖  ≤  L := hseq.norm.eventually_le_const (by dsimp [L];linarith)
  have hLsq (K : ℕ) (hK : 2 ≤ K) : ‖G 0‖^2/weight b 1  ≤  (∫ x, ‖G x‖^2) + (b+2)*L^2*8/Real.sqrt K := by
    let μ : Measure ℝ := volume.restrict (Iic (freq K))
    let C := L*Real.exp (freq K)
    have hC : 0 ≤ C := mul_nonneg hL (Real.exp_pos _).le
    have hdom : ∀ᶠ i in atTop, ∀ᵐ x ∂μ, ‖‖(𝓕 (f i)) x‖^2‖  ≤  C^2*(1+x^2)⁻¹ := by
      filter_upwards [hbd] with i hi
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Iic (freq K)) measurableSet_Iic] with x hx
      have hW := ((pack_norm_bound (𝓕 (f i)) x).1.trans hi)
      have hx' : max x 0  ≤  freq K := max_le hx (freq_nonneg (by omega))
      have hE := Real.exp_le_exp.mpr hx'
      rw [wt,Real.exp_neg] at hW
      have hs : ‖(𝓕 (f i)) x‖*(1+x^2)  ≤  C := by
        calc
          _  ≤  L*Real.exp (max x 0) := (div_le_iff₀ (Real.exp_pos _)).mp (by convert! hW using 1 <;> ring)
          _  ≤  _ := mul_le_mul_of_nonneg_left hE hL
      rw [Real.norm_of_nonneg (sq_nonneg _),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      have hn : ‖(𝓕 (f i)) x‖  ≤  C := by nlinarith [mul_nonneg (norm_nonneg ((𝓕 (f i)) x)) (sq_nonneg x)]
      nlinarith [mul_le_mul_of_nonneg_left hs (norm_nonneg ((𝓕 (f i)) x)),mul_le_mul_of_nonneg_right hn hC]
    have hI : Tendsto (fun i => ∫ x, ‖(𝓕 (f i)) x‖^2 ∂μ) atTop (𝓝 (∫ x, ‖G x‖^2 ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun x => C^2*(1+x^2)⁻¹)
      · exact Eventually.of_forall fun i => (((𝓕 (f i)).continuous.norm.pow 2).aestronglyMeasurable)
      · exact hdom
      · exact (integrable_inv_one_add_sq.const_mul (C^2)).integrableOn
      · exact Eventually.of_forall fun x => (hpoint x).norm.pow 2
    have hh := le_of_tendsto_of_tendsto (((hpoint 0).norm.pow 2).div_const _) (hI.add_const ((b+2)*L^2*8/Real.sqrt K)) (by
      filter_upwards [hbd] with i hi
      exact truncated_sampling b L hb hL h (f i) (hf i) (fun t => ⟨((pack_norm_bound _ t).1.trans hi),((pack_norm_bound _ t).2.trans hi)⟩) K hK)
    exact hh.trans (add_le_add_left (setIntegral_le_integral (square_integrable G) (Eventually.of_forall fun x => sq_nonneg _) ) _)
  have hK := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hterm := tendsto_const_nhds (x:=(b+2)*L^2*8) |>.div_atTop hK
  apply le_of_tendsto_of_tendsto tendsto_const_nhds _ ((eventually_ge_atTop 2).mono fun i hi => hLsq i hi)
  simpa using (tendsto_const_nhds (x:=∫ x, ‖G x‖^2)).add hterm

noncomputable def shifted (f : 𝓢(ℝ,ℂ)) (d : ℝ) := f.compSubConstCLM ℂ (-d)
lemma shifted_apply (f : 𝓢(ℝ,ℂ)) (d t : ℝ) : shifted f d t = f (t+d) := by simp [shifted]
noncomputable def phase (d : ℝ) : ℂ := (2*Real.pi*d:ℝ)*I
lemma phase_re (d : ℝ) : (phase d).re=0 := by simp [phase]
lemma fourier_shifted (f : 𝓢(ℝ,ℂ)) (d x : ℝ) :
    (𝓕 (shifted f d)) x = (𝓕 f) x * exp (phase d*x) := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ ℝ) (f : ℝ → ℂ) d) x
  change VectorFourier.fourierIntegral _ _ _ ((shifted f d) : ℝ → ℂ) x = _
  rw [show ((shifted f d) : ℝ → ℂ) = f ∘ fun t => t + d from funext (shifted_apply f d)]
  rw [h]
  change (Real.fourierChar (innerₗ ℝ d x) : ℂ) * (𝓕 f) x = _
  rw [Real.fourierChar_apply,innerₗ_apply_apply]
  simp [phase,Real.inner_apply,Circle.exp, mul_assoc,mul_comm,mul_left_comm]
lemma pack_shifted (f : 𝓢(ℝ,ℂ)) (d : ℝ) :
    pack (𝓕 (shifted f d)) = jets (𝓕 f) (SchwartzMap.derivCLM ℂ ℂ (𝓕 f)) (phase d) := by
  have hz : phase d ∈ strip := by simp [strip,phase_re]
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => exp (phase d*t)) (phase d*exp (phase d*x)) x := by
    exact (by
      convert! ((Complex.hasDerivAt_exp (phase d*x)).comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).const_mul (phase d))).comp_ofReal using 1 <;> simp [mul_comm])
  apply Prod.ext
  · ext x; simp [pack_fst,jets,curve_apply _ _ hz,raw,fourier_shifted,mul_assoc]
  · ext x
    rw [pack_snd]
    have he : ((𝓕 (shifted f d) : 𝓢(ℝ,ℂ)) : ℝ → ℂ) = fun t : ℝ => (𝓕 f) t * exp (phase d*t) := funext (fourier_shifted f d)
    have de := (((𝓕 f : 𝓢(ℝ,ℂ)).hasDerivAt x).mul (hd x)).deriv
    have hx := (congrArg (fun k : ℝ → ℂ => deriv k x) he).trans de
    rw [hx]
    change _ = curve (SchwartzMap.derivCLM ℂ ℂ (𝓕 f)) 0 (phase d) x + phase d * curve (𝓕 f) 0 (phase d) x
    simp [curve_apply _ _ hz,raw,SchwartzMap.derivCLM_apply]; ring
lemma all_shifts (f : 𝓢(ℝ,ℂ)) (hf : Function.support f ⊆ Ioo 1 3) (d : ℝ) :
    pack (𝓕 (shifted f d)) ∈ allowed.topologicalClosure := by
  rw [pack_shifted]
  apply jets_in_subspace _ allowed.isClosed_topologicalClosure _ _ _ _ (by simp [strip,phase_re])
  intro z hz hzi
  let t := z.im/(2*Real.pi)
  have hr : 2*Real.pi*t = z.im := by dsimp [t];field_simp
  have he : phase t = z := by dsimp only [phase];rw [hr];apply Complex.ext <;> simp [hz]
  rw [← he,← pack_shifted]
  apply allowed.le_topologicalClosure
  apply (mem_allowed _).2
  refine ⟨shifted f t,?_,rfl⟩
  have hpi := Real.pi_gt_three
  have ht : |t|<1 := by dsimp [t];rw [abs_div,abs_of_pos (by positivity : 0<2*Real.pi),div_lt_one (by positivity)];linarith
  intro x hx
  have hs : x+t ∈ Ioo (1:ℝ) 3 := hf (by simpa [Function.mem_support,shifted_apply] using hx)
  exact ⟨by linarith [hs.1,(abs_lt.mp ht).2], by linarith [hs.2,(abs_lt.mp ht).1]⟩

lemma bump_exists : ∃ f : 𝓢(ℝ,ℂ), Function.support f ⊆ Ioo 1 3 ∧ (𝓕 f) 0 ≠ 0 := by
  let g : ContDiffBump (2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let ff := fun t : ℝ => (g t : ℂ)
  have hc : HasCompactSupport ff := g.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)
  let f : 𝓢(ℝ,ℂ) := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp g.contDiff)
  have hf (t : ℝ) : f t = (g t : ℂ) := rfl
  refine ⟨f,?_,?_⟩
  · intro t ht; have h : t∈Function.support g := by simpa [Function.mem_support,hf] using ht
    rw [g.support_eq,Metric.mem_ball,Real.dist_eq] at h
    change |t-2| < 1 at h
    exact ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩
  · change 𝓕 (f : ℝ → ℂ) 0 ≠ 0
    simp only [Real.fourier_eq',inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,hf]
    rw [integral_complex_ofReal];exact_mod_cast (g.integral_pos (μ:=volume)).ne'

lemma violate (b : ℝ) (hb : 1  ≤  b) (h : localBound b) : False := by
  classical
  obtain ⟨f,hf,h0⟩ := bump_exists
  let u := fun i : ℕ => shifted f (4*(i:ℝ))
  have hu (i : ℕ) : pack (𝓕 (u i)) ∈ allowed.topologicalClosure := all_shifts f hf _
  have hdis (i k : ℕ) (t : ℝ) (hi : u i t ≠ 0) (hk : u k t ≠ 0) : i = k := by
    have hI := hf (show t+4*(i:ℝ) ∈ Function.support f by simpa [u,shifted_apply,Function.mem_support] using hi)
    have hK := hf (show t+4*(k:ℝ) ∈ Function.support f by simpa [u,shifted_apply,Function.mem_support] using hk)
    by_contra he
    rcases lt_or_gt_of_ne he with H|H
    · have hn : (i:ℝ)+1 ≤ k := by exact_mod_cast H
      linarith [hI.1,hK.2]
    · have hn : (k:ℝ)+1 ≤ i := by exact_mod_cast H
      linarith [hK.1,hI.2]
  let A := ‖(𝓕 f) 0‖^2
  let U := ∫ x, ‖f x‖^2
  have hA : 0<A := sq_pos_of_pos (norm_pos_iff.mpr h0)
  have hW : 0<weight b 1 := by dsimp [weight]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (weight b 1*U/A))
  have hpos : 0<(N:ℝ) := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_left ..)) hN
  have hn : weight b 1*U < (N:ℝ)*A := (div_lt_iff₀ hA).mp ((le_max_right ..).trans_lt hN)
  let S := Finset.range N
  let G := ∑ i ∈ S, u i
  have hG : pack (𝓕 G) ∈ allowed.topologicalClosure := by
    simp only [G,FourierTransform.fourier_sum,map_sum]
    exact Submodule.sum_mem _ (fun i _ => hu i)
  have hhit := closed_sampling b hb h (𝓕 G) hG
  rw [SchwartzMap.integral_norm_sq_fourier] at hhit
  have hatzero : (𝓕 G) 0 = (N:ℂ)*(𝓕 f) 0 := by
    simp [G,S,u,FourierTransform.fourier_sum,fourier_shifted,nsmul_eq_mul]
  have ints : (∫ x, ‖G x‖^2) = N*U := by
    have H (t : ℝ) : ‖G t‖^2 = ∑ i ∈ S, ‖u i t‖^2 := by
      simp only [G,SchwartzMap.sum_apply]
      by_cases he : ∃ i∈S, u i t ≠ 0
      · obtain ⟨i,hi,hn⟩ := he
        have hzero (k : ℕ) (hk : k≠i) : u k t = 0 := by by_contra hh;exact hk (hdis k i t hh hn)
        rw [Finset.sum_eq_single i (fun k _ hk => hzero k hk) (fun h => (h hi).elim),
          Finset.sum_eq_single i (fun k _ hk => by simp [hzero k hk]) (fun h => (h hi).elim)]
      · push_neg at he
        rw [Finset.sum_eq_zero (fun i hi => he i hi),Finset.sum_eq_zero (fun i hi => by simp [he i hi])]
        simp
    simp_rw [H]
    rw [integral_finsetSum _ (fun i _ => square_integrable (u i))]
    have hv (i : ℕ) : (∫ x, ‖u i x‖^2) = U := by
      simpa only [u,shifted_apply,U] using integral_add_right_eq_self (μ:=volume) (fun x : ℝ => ‖f x‖^2) (4*(i:ℝ))
    simp [hv,S,nsmul_eq_mul]
  rw [hatzero,ints,norm_mul,mul_pow,Complex.norm_natCast,div_le_iff₀ hW] at hhit
  change (N:ℝ)^2*A  ≤  N*U*weight b 1 at hhit
  nlinarith [mul_lt_mul_of_pos_left hn hpos]

end OMA.Aux417118

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417118.main) := by
  rintro ⟨c,d,h⟩
  obtain ⟨b,hb,hh⟩ := OMA.Aux417118.from_constants c d h
  exact OMA.Aux417118.violate b hb hh

