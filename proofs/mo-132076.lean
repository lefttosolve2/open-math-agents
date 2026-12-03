import OMAStatements.S_mo_132076

/-! An explicit nontrivial classical solution with the prescribed degenerate-boundary data.
Uses: kenneth, MathOverflow132076 (question); @Aryan-Poonacha (formalization);
Mathlib dominated convergence, differentiation under integrals and improper-integral FTC.
The scalar kernel and complete witness argument were developed independently here. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Degenerate
noncomputable def q (z:ℝ):ℝ := ∫ s:ℝ in Ioi 1, Real.exp (-z*s)/s^2
noncomputable def R (z:ℝ):ℝ := ∫ s:ℝ in Ioi 1, Real.exp (-z*s)/s
lemma power_eq (s:ℝ) : s^(-2:ℝ)=1/s^2 := by
  rw [show (-2:ℝ)=-(2:ℕ) by norm_num,Real.rpow_neg_natCast]
  simp
lemma weight_int : Integrable (fun s:ℝ=>1/s^2) (volume.restrict (Ioi (1:ℝ))) := by
  have h:IntegrableOn (fun s:ℝ=>s^(-2:ℝ)) (Ioi (1:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  exact h.congr_fun (fun s hs=>power_eq s) measurableSet_Ioi
lemma weight_value : (∫ s:ℝ in Ioi 1, 1/s^2) = 1 := by
  convert! integral_Ioi_rpow_of_lt (a:=(-2:ℝ)) (c:=1) (by norm_num) (by norm_num) using 1 <;> norm_num [power_eq]
lemma kernel_meas (z:ℝ) : AEStronglyMeasurable (fun s:ℝ=>Real.exp (-z*s)/s^2) (volume.restrict (Ioi (1:ℝ))) := by
  exact (show Measurable (fun s:ℝ=>Real.exp (-z*s)/s^2) by fun_prop).aestronglyMeasurable
lemma kernel_bound {z s:ℝ} (hz:0  ≤  z) (hs:1<s) : ‖Real.exp (-z*s)/s^2‖  ≤  1/s^2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg s))]
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (sq_nonneg s)
lemma q_int {z:ℝ} (hz:0  ≤  z) : Integrable (fun s:ℝ=>Real.exp (-z*s)/s^2) (volume.restrict (Ioi (1:ℝ))) := by
  apply weight_int.mono' (kernel_meas z)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact kernel_bound hz hs
lemma q_bounds {z:ℝ} (hz:0  ≤  z) : 0  ≤  q z ∧ q z  ≤  1 := by
  constructor
  · exact integral_nonneg (fun s=>div_nonneg (Real.exp_pos _).le (sq_nonneg s))
  · calc
      q z   ≤   ∫ s:ℝ in Ioi 1,1/s^2 := by
        apply integral_mono_ae (q_int hz) weight_int
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact le_trans (le_abs_self _) (kernel_bound hz hs)
      _ = 1 := weight_value
lemma q_zero : q 0=1 := by simpa [q] using weight_value
lemma q_cont : ContinuousOn q (Ici 0) := by
  intro z hz
  apply tendsto_integral_filter_of_dominated_convergence (fun s:ℝ=>1/s^2)
  · exact Eventually.of_forall (fun _=>kernel_meas _)
  · filter_upwards [self_mem_nhdsWithin] with w hw
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact kernel_bound hw hs
  · exact weight_int
  · apply ae_of_all
    intro s
    have h:Continuous (fun w:ℝ=>Real.exp (-w*s)/s^2) := by fun_prop
    exact h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
lemma q_pos {z:ℝ} (hz:0  ≤  z) : 0<q z := by
  apply (integral_pos_iff_support_of_nonneg (fun s:ℝ=>div_nonneg (Real.exp_pos _).le (sq_nonneg s)) (q_int hz)).mpr
  have hsub : Ioi (1:ℝ) ⊆ Function.support (fun s:ℝ=>Real.exp (-z*s)/s^2) := by
    intro s hs
    exact ne_of_gt (div_pos (Real.exp_pos _) (sq_pos_of_pos (lt_trans zero_lt_one hs)))
  have hp : (0:ℝ≥0∞)<(volume.restrict (Ioi (1:ℝ))) (Ioi 1) := by simp
  exact lt_of_lt_of_le hp (measure_mono hsub)

noncomputable def J (n:ℕ) (z:ℝ):ℝ := ∫ s:ℝ in Ioi 1,Real.exp (-z*s)/s^n
lemma J_meas (n:ℕ) (z:ℝ) : AEStronglyMeasurable (fun s:ℝ=>Real.exp (-z*s)/s^n) (volume.restrict (Ioi (1:ℝ))) := by
  exact (show Measurable (fun s:ℝ=>Real.exp (-z*s)/s^n) by fun_prop).aestronglyMeasurable
lemma J_bound (n:ℕ) {s w a:ℝ} (hs:1<s) (ha:a  ≤  w) :
    ‖Real.exp (-w*s)/s^n‖  ≤  Real.exp (-a*s) := by
  have hs0:0  ≤  s:=by linarith
  have hsn:1  ≤  s^n:=one_le_pow₀ hs.le
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Real.exp_pos _).le (pow_nonneg hs0 _))]
  calc
    _   ≤   Real.exp (-w*s) := div_le_self (Real.exp_pos _).le hsn
    _   ≤   _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) hs0)
lemma J_int (n:ℕ) {z:ℝ} (hz:0<z) : Integrable (fun s:ℝ=>Real.exp (-z*s)/s^n) (volume.restrict (Ioi (1:ℝ))) := by
  apply (integrableOn_exp_mul_Ioi (a:=-z) (by linarith) 1).mono' (J_meas n z)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact J_bound n hs le_rfl
lemma J_hasDeriv (n:ℕ) {z:ℝ} (hz:0<z) : HasDerivAt (J (n+1)) (-J n z) z := by
  have hd (s w:ℝ) (hs:1<s) : HasDerivAt (fun w:ℝ=>Real.exp (-w*s)/s^(n+1))
      (-Real.exp (-w*s)/s^n) w := by
    have hsne:s  ≠  0:=by linarith
    convert! (((hasDerivAt_id w).neg.mul_const s).exp).div_const (s^(n+1)) using 1
    simp only [id,Pi.neg_apply]
    field_simp [hsne,pow_succ] <;> ring_nf
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=(volume.restrict (Ioi (1:ℝ)))) (F:=fun w s:ℝ=>Real.exp (-w*s)/s^(n+1))
    (F':=fun w s:ℝ=> -Real.exp (-w*s)/s^n)
    (bound:=fun s:ℝ=>Real.exp (-(z/2)*s))
    (s:=Ioi (z/2)) (x₀:=z) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall (fun _=>J_meas (n+1) _)) (J_int (n+1) hz)
    (show AEStronglyMeasurable (fun s:ℝ=> -Real.exp (-z*s)/s^n) (volume.restrict (Ioi (1:ℝ))) from (show Measurable (fun s:ℝ=> -Real.exp (-z*s)/s^n) by fun_prop).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      intro w hw
      simpa only [neg_div,norm_neg] using J_bound n hs hw.le)
    (integrableOn_exp_mul_Ioi (a:=-(z/2)) (by linarith) 1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      intro w hw
      exact hd s w hs)
  convert! hh.2 using 1 <;> simp only [J,neg_div,integral_neg]
lemma J_zero {z:ℝ} (hz:0<z) : J 0 z=Real.exp (-z)/z := by
  have h:=integral_exp_mul_Ioi (a:=-z) (by linarith) 1
  simpa [J] using h
lemma q_hasDeriv {z:ℝ} (hz:0<z) : HasDerivAt q (-R z) z := by
  convert! J_hasDeriv 1 hz using 1 <;> simp only [J,q,R,pow_one]
lemma R_hasDeriv {z:ℝ} (hz:0<z) : HasDerivAt R (-Real.exp (-z)/z) z := by
  have hh:=J_hasDeriv 0 hz
  rw [J_zero hz] at hh
  convert! hh using 1
  · funext w
    simp only [R,J,zero_add,pow_one]
  · simp only [neg_div]
lemma q_ode {z:ℝ} (hz:0<z) : q z+z*R z=Real.exp (-z) := by
  have hd (s:ℝ) (hs:s∈Ici (1:ℝ)) :
      HasDerivAt (fun s:ℝ=> -Real.exp (-z*s)/s)
        (Real.exp (-z*s)/s^2+z*(Real.exp (-z*s)/s)) s := by
    have hsne:s  ≠  0:=(lt_of_lt_of_le zero_lt_one hs).ne'
    convert! (((hasDerivAt_id s).const_mul (-z)).exp.neg).div (hasDerivAt_id s) hsne using 1 <;>
      simp only [id,Pi.neg_apply] <;> field_simp [hsne] <;> ring
  have hiR:Integrable (fun s:ℝ=>Real.exp (-z*s)/s) (volume.restrict (Ioi (1:ℝ))) := by
    simpa only [pow_one] using J_int 1 hz
  have hi: Integrable (fun s:ℝ=>Real.exp (-z*s)/s^2+z*(Real.exp (-z*s)/s)) (volume.restrict (Ioi (1:ℝ))) :=
    (J_int 2 hz).add (hiR.const_mul z)
  have he: Tendsto (fun s:ℝ=>Real.exp (-z*s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hz))
  have ht:Tendsto (fun s:ℝ=> -Real.exp (-z*s)/s) atTop (𝓝 0) := by
    convert! he.neg.mul tendsto_inv_atTop_zero using 1 <;> simp [div_eq_mul_inv]
  have h:=integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht
  rw [integral_add (J_int 2 hz) (hiR.const_mul z),integral_const_mul] at h
  simpa only [q,R,pow_one,mul_one,neg_div,zero_sub,neg_neg,div_one] using h


noncomputable def Z (p:ℝ×ℝ):ℝ := 2*(1-p.1)/(p.1*p.2)
noncomputable def W (p:ℝ×ℝ):ℝ := p.1*p.2*q (Z p)
noncomputable def U (p:ℝ×ℝ):ℝ := p.1+W p
noncomputable def Ux (p:ℝ×ℝ):ℝ := 1+p.2*q (Z p)+2/p.1*R (Z p)
noncomputable def Uxx (p:ℝ×ℝ):ℝ := 2*Real.exp (-Z p)/(p.1^2*(1-p.1))
noncomputable def Ut (p:ℝ×ℝ):ℝ := p.1*Real.exp (-Z p)
def ClosedSquare : Set (ℝ×ℝ) := (Icc 0 1).prod (Icc 0 1)
def InteriorSquare : Set (ℝ×ℝ) := (Ioo 0 1).prod (Ioo 0 1)
lemma Z_nonneg {p:ℝ×ℝ} (hp:p∈ClosedSquare) : 0 ≤ Z p :=
  div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hp.1.2)) (mul_nonneg hp.1.1 hp.2.1)
lemma Z_pos {p:ℝ×ℝ} (hp:p∈InteriorSquare) : 0<Z p :=
  div_pos (mul_pos (by norm_num) (sub_pos.mpr hp.1.2)) (mul_pos hp.1.1 hp.2.1)
lemma W_bound {p:ℝ×ℝ} (hp:p∈ClosedSquare) : ‖W p‖ ≤ p.1*p.2 := by
  obtain ⟨h0,h1⟩:=q_bounds (Z_nonneg hp)
  have hxt:0 ≤ p.1*p.2:=mul_nonneg hp.1.1 hp.2.1
  rw [W,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hxt h0)]
  exact mul_le_of_le_one_right hxt h1
lemma Z_cont {s:Set (ℝ×ℝ)} (h:∀ p∈s,p.1*p.2 ≠ 0) : ContinuousOn Z s := by
  unfold Z
  exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)).div
    (continuousOn_fst.mul continuousOn_snd) h
lemma U_cont : ContinuousOn U ClosedSquare := by
  intro p hp
  by_cases hzero:p.1=0 ∨ p.2=0
  · have hprod:p.1*p.2=0:=by rcases hzero with h|h <;> simp [h]
    have hw:W p=0:=by dsimp [W];rw [hprod,zero_mul]
    have ht:Tendsto (fun v:ℝ×ℝ=>v.1*v.2) (𝓝[ClosedSquare] p) (𝓝 0) := by
      rw [←hprod]
      exact (continuous_fst.mul continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hW:Tendsto W (𝓝[ClosedSquare] p) (𝓝 0) := by
      apply squeeze_zero_norm'
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact W_bound hv
      · exact ht
    have hcw:ContinuousWithinAt W ClosedSquare p := by
      change Tendsto W (𝓝[ClosedSquare] p) (𝓝 (W p))
      rw [hw]
      exact hW
    exact continuous_fst.continuousWithinAt.add hcw
  · have hx:p.1 ≠ 0:=fun h=>hzero (Or.inl h)
    have ht:p.2 ≠ 0:=fun h=>hzero (Or.inr h)
    have hz:ContinuousWithinAt Z ClosedSquare p := by
      have h:ContinuousAt Z p := by
        unfold Z
        exact (continuous_const.mul (continuous_const.sub continuous_fst)).continuousAt.div
          (continuous_fst.mul continuous_snd).continuousAt (mul_ne_zero hx ht)
      exact h.continuousWithinAt
    have hq:ContinuousWithinAt (fun v=>q (Z v)) ClosedSquare p :=
      (q_cont (Z p) (Z_nonneg hp)).comp hz (fun v hv=>Z_nonneg hv)
    exact continuous_fst.continuousWithinAt.add
      ((continuous_fst.continuousWithinAt.mul continuous_snd.continuousWithinAt).mul hq)
lemma Zx {x t:ℝ} (hx:0<x) (ht:0<t) :
    HasDerivAt (fun x:ℝ=>Z (x,t)) (-2/(x^2*t)) x := by
  convert! (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).const_mul 2).div
    ((hasDerivAt_id x).mul_const t) (mul_ne_zero hx.ne' ht.ne') using 1 <;>
    simp only [id,Pi.sub_apply] <;> field_simp [hx.ne',ht.ne'] <;> ring
lemma Zt {x t:ℝ} (hx:0<x) (ht:0<t) :
    HasDerivAt (fun t:ℝ=>Z (x,t)) (-Z (x,t)/t) t := by
  convert! (hasDerivAt_const t (2*(1-x))).div
    ((hasDerivAt_id t).const_mul x) (mul_ne_zero hx.ne' ht.ne') using 1 <;>
    simp only [Z,id] <;> field_simp [hx.ne',ht.ne'] <;> ring
lemma Ux_deriv {x t:ℝ} (hx:x∈Ioo (0:ℝ) 1) (ht:0<t) :
    HasDerivAt (fun x:ℝ=>U (x,t)) (Ux (x,t)) x := by
  have hz:0<Z (x,t):=div_pos (by nlinarith [hx.2]) (mul_pos hx.1 ht)
  have hd:=(hasDerivAt_id x).add (((hasDerivAt_id x).mul_const t).mul ((q_hasDeriv hz).comp x (Zx hx.1 ht)))
  convert! hd using 1 <;>
    simp only [Ux,id,Function.comp_apply] <;> field_simp [hx.1.ne',ht.ne'] <;> ring
lemma Uxx_deriv {x t:ℝ} (hx:x∈Ioo (0:ℝ) 1) (ht:0<t) :
    HasDerivAt (fun x:ℝ=>Ux (x,t)) (Uxx (x,t)) x := by
  have hz:0<Z (x,t):=div_pos (by nlinarith [hx.2]) (mul_pos hx.1 ht)
  have hq:=(q_hasDeriv hz).comp x (Zx hx.1 ht)
  have hR:=(R_hasDeriv hz).comp x (Zx hx.1 ht)
  have hi:=(hasDerivAt_const x (2:ℝ)).div (hasDerivAt_id x) hx.1.ne'
  have hd:=((hq.const_mul t).const_add 1).add (hi.mul hR)
  convert! hd using 1 <;>
    simp only [Uxx,Z,id,Function.comp_apply,Pi.div_apply] <;>
    field_simp [hx.1.ne',ht.ne',sub_ne_zero.mpr hx.2.ne'] <;> ring
lemma Ut_deriv {x t:ℝ} (hx:x∈Ioo (0:ℝ) 1) (ht:0<t) :
    HasDerivAt (fun t:ℝ=>U (x,t)) (Ut (x,t)) t := by
  have hz:0<Z (x,t):=div_pos (by nlinarith [hx.2]) (mul_pos hx.1 ht)
  have hd:=((((hasDerivAt_id t).const_mul x).mul ((q_hasDeriv hz).comp t (Zt hx.1 ht))).const_add x)
  have hval: x*q (Z (x,t))+x*Z (x,t)*R (Z (x,t))=Ut (x,t) := by
    calc
      _ = x*(q (Z (x,t))+Z (x,t)*R (Z (x,t))) := by ring
      _ = _ := by rw [q_ode hz];rfl
  convert! hd using 1
  rw [←hval]
  simp only [id,Function.comp_apply]
  field_simp [ht.ne'] <;> ring
lemma Ux_cont : ContinuousOn Ux InteriorSquare := by
  have hz:ContinuousOn Z InteriorSquare:=Z_cont (fun p hp=>mul_ne_zero hp.1.1.ne' hp.2.1.ne')
  have hq:ContinuousOn (fun p=>q (Z p)) InteriorSquare :=
    q_cont.comp hz (fun p hp=>(Z_pos hp).le)
  have hR:ContinuousOn R (Ioi 0):=fun z hz=>(R_hasDeriv hz).continuousAt.continuousWithinAt
  have hRc:ContinuousOn (fun p=>R (Z p)) InteriorSquare:=hR.comp hz (fun p hp=>Z_pos hp)
  exact (continuousOn_const.add (continuousOn_snd.mul hq)).add
    ((continuousOn_const.div continuousOn_fst (fun p hp=>hp.1.1.ne')).mul hRc)
lemma Uxx_cont : ContinuousOn Uxx InteriorSquare := by
  unfold Uxx
  have hz:ContinuousOn Z InteriorSquare:=Z_cont (fun p hp=>mul_ne_zero hp.1.1.ne' hp.2.1.ne')
  exact (continuousOn_const.mul (Real.continuous_exp.continuousOn.comp hz.neg (fun _ _=>mem_univ _))).div
    (continuousOn_fst.pow 2 |>.mul (continuousOn_const.sub continuousOn_fst))
    (fun p hp=>mul_ne_zero (pow_ne_zero _ hp.1.1.ne') (sub_ne_zero.mpr hp.1.2.ne'))
lemma Ut_cont : ContinuousOn Ut InteriorSquare := by
  unfold Ut
  have hz:ContinuousOn Z InteriorSquare:=Z_cont (fun p hp=>mul_ne_zero hp.1.1.ne' hp.2.1.ne')
  exact continuousOn_fst.mul (Real.continuous_exp.continuousOn.comp hz.neg (fun _ _=>mem_univ _))
lemma whole : let Ω:Set (ℝ×ℝ):=InteriorSquare
    ∃ u ux uxx ut:ℝ×ℝ→ℝ,
    ContinuousOn u ClosedSquare ∧ ContinuousOn ux Ω ∧ ContinuousOn uxx Ω ∧ ContinuousOn ut Ω ∧
    (∀ p∈Ω,HasDerivAt (fun x=>u (x,p.2)) (ux p) p.1 ∧
      HasDerivAt (fun x=>ux (x,p.2)) (uxx p) p.1 ∧
      HasDerivAt (fun t=>u (p.1,t)) (ut p) p.2 ∧
      ut p=(1/2:ℝ)*p.1^3*(1-p.1)*uxx p) ∧
    (∀ x∈Ioo (0:ℝ) 1,u (x,0)=x) ∧ (∀ t∈Ioo (0:ℝ) 1,u (0,t)=0) ∧
      ∃ p∈Ω,u p ≠ p.1 := by
  refine ⟨U,Ux,Uxx,Ut,U_cont,Ux_cont,Uxx_cont,Ut_cont,?_,?_,?_,?_⟩
  · intro p hp
    refine ⟨Ux_deriv hp.1 hp.2.1,Uxx_deriv hp.1 hp.2.1,Ut_deriv hp.1 hp.2.1,?_⟩
    dsimp [Ut,Uxx]
    field_simp [hp.1.1.ne',sub_ne_zero.mpr hp.1.2.ne'] <;> ring
  · intro x hx
    simp [U,W]
  · intro t ht
    simp [U,W]
  · refine ⟨(1/2,1/2),by exact ⟨⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩⟩,?_⟩
    have hh:0<q (Z ((1/2:ℝ),(1/2:ℝ))) := q_pos (by norm_num [Z])
    dsimp [U,W]
    nlinarith

end Degenerate

theorem OMA.solution : type_of% @OMA.S_mo_132076.main := by
  exact Degenerate.whole
