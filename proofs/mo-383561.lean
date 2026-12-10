import OMAStatements.S_mo_383561


section

namespace FelixPush
abbrev Space := OMA.S_mo_383561.Space 3
noncomputable def height (x : Space) : ℝ := (2+x 2-x 0*x 1)^2
end FelixPush
end

section

namespace FelixPush
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def base : Measure ℝ := volume.restrict (Icc (-1) 1)
def osc (r : ℝ) : ℂ := Complex.exp ((r:ℂ)*Complex.I)
def q0 (q a b c : ℝ) : ℂ :=
  ∫ p : ℝ×ℝ, osc (q+a*p.1+b*p.2+c*p.1*p.2) ∂base.prod base

theorem qq : base univ=2 := by
  simp [base, Real.volume_Icc];norm_num
instance base_finite : IsFiniteMeasure base := ⟨by rw [qq];norm_num⟩
theorem qj : base.real univ=2 := by rw [Measure.real,qq];norm_num

theorem qE : Continuous osc := by unfold osc;fun_prop
theorem qm (r:ℝ) : ‖osc r‖=1 := by simp [osc,Complex.norm_exp]
theorem qF (a b:ℝ) : osc (a+b)=osc a*osc b := by simp [osc,add_mul,Complex.exp_add]
theorem qD {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsFiniteMeasure μ]
    (g:X→ℝ) (hg:Measurable g) : Integrable (fun x=>osc (g x)) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · exact (qE.measurable.comp hg).aestronglyMeasurable
  · filter_upwards with x;simp only [qm,le_refl]

def q1 (a b:ℝ) := ∫ v, osc (a+b*v) ∂base

theorem qg (u v:ℝ) : ‖q1 u v‖ ≤ 2 := by
  calc
    _ ≤ ∫ _x:ℝ, (1:ℝ) ∂base := by simpa [q1,qm] using
       norm_integral_le_integral_norm (μ:=base) (fun x:ℝ => osc (u+v*x))
    _ = _ := by simp [qj]

theorem qk (u v:ℝ) (hv:v≠0) : ‖q1 u v‖ ≤ 2/|v| := by
  have eq : q1 u v = osc u * (v⁻¹ • (2*(Real.sin v):ℂ)) := by
    unfold q1
    simp_rw [qF]
    rw [integral_const_mul]
    congr 1
    change (∫ x in Icc (-1:ℝ) 1, osc (v*x))=_
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
    rw [intervalIntegral.integral_comp_mul_left osc hv]
    simp only [mul_one,mul_neg,osc]
    congr 1
    exact integral_exp_mul_I_eq_sin v
  rw [eq,norm_mul,qm,one_mul,norm_smul,Real.norm_eq_abs,abs_inv,norm_mul]
  simp only [Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one v) (show 0 ≤ |v|⁻¹*2 by positivity)
  linarith [show (2:ℝ)/|v| = |v|⁻¹*2 by ring]

theorem ql (q a b c:ℝ) : q0 q a b c = ∫ u, q1 (q+a*u) (b+c*u) ∂base := by
  unfold q0
  rw [integral_prod _ (qD _ (by fun_prop))]
  apply integral_congr_ae;filter_upwards with u
  unfold q1
  apply integral_congr_ae;filter_upwards with v
  congr 1;ring

theorem qA (q a b c:ℝ) : q0 q a b c=q0 q b a c := by
  unfold q0
  rw [←integral_prod_swap (μ:=base) (ν:=base) (fun p:ℝ×ℝ=>osc (q+a*p.1+b*p.2+c*p.1*p.2))]
  apply integral_congr_ae;filter_upwards with p
  rcases p with ⟨u,v⟩; change osc (q+a*v+b*u+c*v*u)=osc (q+b*u+a*v+c*u*v);congr 1;ring

theorem qB (q a b c:ℝ) : AEStronglyMeasurable (fun u=> q1 (q+a*u) (b+c*u)) base := by
  let g (p:ℝ×ℝ) := osc ((q+a*p.1)+(b+c*p.1)*p.2)
  have h:Integrable g (base.prod base) := qD _ (by fun_prop)
  exact h.integral_prod_left.aestronglyMeasurable

end
end FelixPush
end

section

namespace FelixPush
open MeasureTheory Set
open scoped ENNReal
noncomputable section

private theorem qx (q a b c:ℝ) : Integrable (fun u=>‖q1 (q+a*u) (b+c*u)‖) base := by
  apply (integrable_const (2:ℝ)).mono' (qB q a b c).norm
  filter_upwards with u;simp only [Real.norm_of_nonneg (norm_nonneg _)];exact qg _ _

private theorem qf (q a b c R:ℝ) (hr:1≤R) (h:R/32 ≤ |b|-|c|) :
    ‖q0 q a b c‖ ≤ 200/Real.sqrt R := by
  have hR:0<R := by linarith
  have hcomp : ∀ᵐ u ∂base, ‖q1 (q+a*u) (b+c*u)‖ ≤ 64/R := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(-1:ℝ)) (b:=1))] with u hu
    have hu' : |u|≤1 := abs_le.mpr hu
    have ha := abs_sub_abs_le_abs_sub b (-(c*u))
    have hc':|b|-|c|≤|b+c*u| := by
      have htri := abs_add_le (b+c*u) (-(c*u))
      rw [add_neg_cancel_right,abs_neg,abs_mul] at htri
      nlinarith [mul_le_mul_of_nonneg_left hu' (abs_nonneg c)]
    have hp : 0 < |b+c*u| := by linarith
    exact (qk _ _ (abs_pos.mp hp)).trans ((div_le_div_iff₀ hp hR).mpr (by linarith))
  rw [ql]
  calc
    _ ≤ _ := norm_integral_le_integral_norm _
    _ ≤ ∫ _u:ℝ,64/R ∂base := integral_mono_ae (qx _ _ _ _) (integrable_const _) hcomp
    _ = 2*(64/R) := by simp [qj]
    _ ≤ _ := by
      have hs := Real.one_le_sqrt.mpr hr
      have hs' := Real.sq_sqrt hR.le
      have pp : 0<Real.sqrt R := by positivity
      rw [mul_div_assoc',div_le_div_iff₀ hR pp]
      nlinarith [mul_nonneg pp.le (sub_nonneg.mpr hs)]

private theorem qC (q a b c R:ℝ) (hr:1≤R) (h:R/32 ≤ |c|) :
    ‖q0 q a b c‖ ≤ 200/Real.sqrt R := by
  let s := Real.sqrt R
  have hR : 0<R := by linarith
  have hs : 0<s := Real.sqrt_pos.mpr hR
  have hs2:s^2=R := Real.sq_sqrt hR.le
  have hc : 0 < |c| := by linarith
  let v := -b/c
  let m := s/|c|
  have hm : 0 < m := div_pos hs hc
  let W := Icc (v-m) (v+m)
  have hW : MeasurableSet W := measurableSet_Icc
  have mass : base.real W ≤ 2*m := by
    rw [base,measureReal_restrict_apply hW]
    calc
      _ ≤ volume.real W := measureReal_mono inter_subset_left (by dsimp [W];rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top)
      _ = _ := by rw [Real.volume_real_Icc_of_le (by linarith: v-m≤v+m)];ring
  have member {u:ℝ} (hu : |b+c*u| ≤ s) : u ∈ W := by
    have heq : b+c*u=c*(u-v) := by dsimp [v];field_simp [abs_pos.mp hc];ring
    rw [heq,abs_mul] at hu
    have dist : |u-v|≤ m := (le_div_iff₀ hc).mpr (by linarith)
    rw [abs_le] at dist
    exact ⟨by linarith [dist.1],by linarith [dist.2]⟩
  have hpt (u:ℝ) : ‖q1 (q+a*u) (b+c*u)‖ ≤ 2/s+W.indicator (fun _ => (2:ℝ)) u := by
    by_cases hu:u∈W
    · rw [indicator_of_mem hu];linarith [qg (q+a*u) (b+c*u),div_pos (by norm_num:0<(2:ℝ)) hs]
    · rw [indicator_of_notMem hu,add_zero]
      have hu' : s < |b+c*u| := lt_of_not_ge (fun H => hu (member H))
      exact (qk _ _ (abs_pos.mp (lt_trans hs hu'))).trans ((div_le_div_iff₀ (lt_trans hs hu') hs).mpr (by linarith))
  rw [ql]
  have hI := (integrable_const (μ:=base) (2:ℝ)).indicator hW
  calc
    _ ≤ _ := norm_integral_le_integral_norm _
    _ ≤ ∫ u, 2/s+W.indicator (fun _ => (2:ℝ)) u ∂base := integral_mono (qx _ _ _ _) ((integrable_const _).add hI) hpt
    _ = 2*(2/s)+ base.real W *2 := by rw [integral_add (integrable_const _) hI,integral_indicator_const _ hW,integral_const,qj];rfl
    _ ≤ 2*(2/s)+4*m := by linarith
    _ ≤ _ := by
      change _ ≤ 200/s
      have H : m≤32/s := by
        change s/|c| ≤ _
        apply (div_le_div_iff₀ hc hs).mpr
        nlinarith
      linarith [show 2*(2/s)+4*(32/s)≤200/s by field_simp;norm_num]

theorem qy (q a b c R:ℝ) (hr:1≤R)
    (hc:R/32≤|c| ∨ (R/32≤|a|-|c| ∨ R/32≤|b|-|c|)) :
    ‖q0 q a b c‖ ≤ 200/Real.sqrt R := by
  rcases hc with h|h|h
  · exact qC q a b c R hr h
  · rw [qA];exact qf q b a c R hr h
  · exact qf q a b c R hr h

end
end FelixPush
end

section
namespace FelixPush
noncomputable section
private def level (x : Space) := 2 + x 2 - x 0*x 1
private def q5 (x v : Space) := v 2 - v 0*x 1 - x 0*v 1

theorem qd : ContDiff ℝ ⊤ height := by
  unfold height
  fun_prop

private theorem q4 (x v : Space) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => (x + t • v) k) (v k) 0 := by
  simpa [Pi.smul_apply,smul_eq_mul] using (((hasDerivAt_id (0:ℝ)).mul_const (v k)).const_add (x k))

private theorem qn (x v : Space) :
    HasDerivAt (fun t : ℝ => level (x+t • v)) (q5 x v) 0 := by
  have h := ((q4 x v 2).const_add 2).sub ((q4 x v 0).mul (q4 x v 1))
  convert! h using 1; simp [q5]; ring

private theorem qu (x v : Space) :
    fderiv ℝ height x v = 2 * level x * q5 x v := by
  rw [← (qd.differentiable (by simp) x).lineDeriv_eq_fderiv]
  change deriv (fun t : ℝ => level (x+t • v)^2) 0 = _
  simpa [Pi.pow_def] using ((qn x v).pow 2).deriv

private theorem qo (x u v : Space) :
    fderiv ℝ (fun y => fderiv ℝ height y u) x v =
      2 * q5 x v * q5 x u + 2 * level x * (-(u 0 * v 1) - v 0 * u 1) := by
  simp_rw [qu]
  have hd : DifferentiableAt ℝ (fun y => 2 * level y * q5 y u) x := by
    unfold q5 level
    fun_prop
  rw [← hd.lineDeriv_eq_fderiv]
  have hlin := (((hasDerivAt_const (0:ℝ) (u 2)).sub ((q4 x v 1).const_mul (u 0))).sub
    ((q4 x v 0).mul_const (u 1)))
  have h := ((qn x v).const_mul 2).mul hlin
  change deriv (fun t : ℝ => 2 * level (x+t • v) * q5 (x+t • v) u) 0 = _
  simpa [Pi.mul_def,Pi.sub_def,q5] using h.deriv

theorem qp (x : Space) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    (OMA.S_mo_383561.hess height x).det ≠ 0 := by
  have he : (OMA.S_mo_383561.hess height x).det = -8 * level x ^ 2 := by
    rw [Matrix.det_fin_three]
    simp only [OMA.S_mo_383561.hess, qo, q5]
    have h02 : (0:Fin 3) ≠ 2 := by decide
    have h12 : (1:Fin 3) ≠ 2 := by decide
    have h01 : (0:Fin 3) ≠ 1 := by decide
    simp [h02,h02.symm,h12,h12.symm,h01,h01.symm,level]
    ring
  rw [he]
  have h01 : x 0 * x 1 ≤ 1 := mul_le_one₀ (hx 0).2 (hx 1).1 (hx 1).2
  have hp : 0 < level x := by unfold level; linarith [(hx 2).1]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hp.ne')
end
end FelixPush
end

section

open MeasureTheory Set
open scoped ENNReal

namespace FelixPush
noncomputable section

def q7 : Measure ℝ := volume.restrict (Icc (-1:ℝ) 1)
def coord (u : ℝ) := (2+u)/4
def q6 (p : ℝ×ℝ) : Space := ![coord p.1, coord p.2, coord p.1 * coord p.2]
def μ : Measure Space := (4:ℝ≥0∞)⁻¹ • (q7.prod q7).map q6

theorem q8 : Continuous q6 := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [q6,coord] <;> fun_prop

theorem qr : q7 univ = 2 := by
  simp only [q7,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

instance rawBase_finite : IsFiniteMeasure q7 := ⟨by rw [qr]; norm_num⟩

theorem qi : (q7.prod q7) univ = 4 := by
  rw [← Set.univ_prod_univ, Measure.prod_prod,qr]
  norm_num

theorem μ_probability : IsProbabilityMeasure μ := by
  constructor
  rw [μ,Measure.smul_apply, Measure.map_apply q8.measurable .univ,preimage_univ,
    qi, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

def qs : Set (ℝ×ℝ) := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
def qh : Set Space := q6 '' qs

theorem qc : IsCompact qh :=
  (isCompact_Icc.prod isCompact_Icc).image q8

theorem qw (x : Space) (hx : x ∈ qh) : ∀ i, 0 < x i ∧ x i < 1 := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hp
  have ha : 0 < coord p.1 ∧ coord p.1 < 1 := by unfold coord; constructor <;> linarith
  have hb : 0 < coord p.2 ∧ coord p.2 < 1 := by unfold coord; constructor <;> linarith
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact ⟨mul_pos ha.1 hb.1, mul_lt_one_of_nonneg_of_lt_one_right ha.2.le hb.1.le hb.2⟩

theorem qv : μ qhᶜ = 0 := by
  have hμ : (q7.prod q7) qsᶜ = 0 := by
    have hw : MeasurableSet qs := measurableSet_Icc.prod measurableSet_Icc
    rw [measure_compl hw (measure_ne_top _ _)]
    change (q7.prod q7) univ - (q7.prod q7) (_ ×ˢ _) = 0
    rw [qi,Measure.prod_prod]
    simp [q7,Real.volume_Icc]
    norm_num
  rw [μ,Measure.smul_apply,Measure.map_apply q8.measurable qc.measurableSet.compl]
  have hs : q6 ⁻¹' qhᶜ ⊆ qsᶜ := fun x hh hx => hh ⟨x,hx,rfl⟩
  rw [measure_mono_null hs hμ]
  simp

theorem qt (p : ℝ × ℝ) : height (q6 p) = 4 := by
  simp [q6,height]
  ring

theorem qa : Measurable (OMA.S_mo_383561.graph height) := by
  apply measurable_pi_lambda
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [OMA.S_mo_383561.graph, Fin.snoc_last]
    unfold height
    fun_prop
  · simp only [OMA.S_mo_383561.graph, Fin.snoc_castSucc]
    exact measurable_pi_apply i

theorem q9 {d : ℕ} (ξ : OMA.S_mo_383561.Space d) :
    Measurable (fun x : OMA.S_mo_383561.Space d =>
      Complex.exp ((-2*Real.pi*(∑ i, ξ i*x i):ℝ)*Complex.I)) := by fun_prop

theorem vertical (t : ℝ) :
    ‖OMA.S_mo_383561.transform (μ.map (OMA.S_mo_383561.graph height)) (Pi.single (3 : Fin 4) t)‖ = 1 := by
  let φ (x : OMA.S_mo_383561.Space 4) :=
    Complex.exp ((-2*Real.pi*(∑ i, ((Pi.single (3:Fin 4) t : OMA.S_mo_383561.Space 4) i)*x i):ℝ)*Complex.I)
  have hm : Measurable φ := q9 _
  have he (p : ℝ × ℝ) : φ (OMA.S_mo_383561.graph height (q6 p)) =
      Complex.exp ((-2*Real.pi*(t*4):ℝ)*Complex.I) := by
    unfold φ
    rw [Finset.sum_eq_single (3:Fin 4)]
    · simp only [Pi.single_eq_same]
      have hlast : OMA.S_mo_383561.graph height (q6 p) (3:Fin 4) = 4 :=
        (Fin.snoc_last (n:=3) ..).trans (qt p)
      rw [hlast]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  change ‖∫ x, φ x ∂μ.map (OMA.S_mo_383561.graph height)‖ = 1
  rw [integral_map qa.aemeasurable hm.aestronglyMeasurable,μ,integral_smul_measure]
  have hm2 : Measurable (fun x => φ (OMA.S_mo_383561.graph height x)) := hm.comp qa
  rw [integral_map q8.measurable.aemeasurable hm2.aestronglyMeasurable]
  simp only [he,integral_const, Measure.real,qi,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_smul]
  rw [show (4:ℝ)⁻¹ *4 = 1 by norm_num,one_smul]
  exact Complex.norm_exp_ofReal_mul_I _

end
end FelixPush
end

section

namespace FelixPush
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def qb (ξ : Space) : ℝ := -2*Real.pi*(ξ 0/2+ξ 1/2+ξ 2/4)
def q2 (ξ : Space) (j : Fin 3) : ℝ := -2*Real.pi*(ξ j/4 + ξ 2/8)
def q3 (ξ : Space) : ℝ := -2*Real.pi*ξ 2/16

theorem qz (ξ : Space) :
    ‖OMA.S_mo_383561.transform μ ξ‖ =
      (4:ℝ)⁻¹ * ‖q0 (qb ξ) (q2 ξ 0) (q2 ξ 1) (q3 ξ)‖ := by
  have hm := q9 ξ
  unfold OMA.S_mo_383561.transform μ
  rw [integral_smul_measure, integral_map q8.measurable.aemeasurable hm.aestronglyMeasurable,
    norm_smul,ENNReal.toReal_inv,ENNReal.toReal_ofNat, Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ)⁻¹)]
  congr 2
  unfold q0 osc
  apply integral_congr_ae
  filter_upwards with p
  congr 3
  simp [Fin.sum_univ_succ, q6,coord,qb,q2,q3]
  ring

theorem qe (ξ : Space) (hr : 1 ≤ ‖ξ‖) :
    ‖ξ‖ /32 ≤ |q3 ξ| ∨
    ‖ξ‖ /32 ≤ |q2 ξ 0|-|q3 ξ| ∨
    ‖ξ‖ /32 ≤ |q2 ξ 1|-|q3 ξ| := by
  by_contra! h
  obtain ⟨hc,ha,hb⟩ := h
  apply (lt_irrefl ‖ξ‖)
  apply (pi_norm_lt_iff (by linarith : 0 < ‖ξ‖)).mpr
  have hpi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have scale (x : ℝ) : |x| ≤ |(2*Real.pi)*x| := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) hpi
  have lin (j : Fin 3) (hj : |q2 ξ j| - |q3 ξ| < ‖ξ‖/32) : |ξ j| < ‖ξ‖ := by
    have he : (2*Real.pi)*ξ j = (-4)*q2 ξ j + 8*q3 ξ := by
      unfold q2 q3; ring
    apply (scale _).trans_lt
    rw [he]
    apply (abs_add_le ..).trans_lt
    rw [abs_mul,abs_mul]
    norm_num
    linarith
  intro j
  rw [Real.norm_eq_abs]
  fin_cases j
  · exact lin 0 ha
  · exact lin 1 hb
  · change |ξ 2| < ‖ξ‖
    apply (scale _).trans_lt
    rw [show 2*Real.pi*ξ 2 = -16*q3 ξ by unfold q3; ring, abs_mul]
    norm_num
    linarith

theorem input_decay
    (H : ∀ q a b c R : ℝ, 1 ≤ R →
      (R/32 ≤ |c| ∨ R/32 ≤ |a|-|c| ∨ R/32 ≤ |b|-|c|) →
      ‖q0 q a b c‖ ≤ 200/Real.sqrt R)
    (ξ : Space) (hr : 1 ≤ ‖ξ‖) : ‖OMA.S_mo_383561.transform μ ξ‖ ≤ 50/Real.sqrt ‖ξ‖ := by
  rw [qz]
  have h := H (qb ξ) (q2 ξ 0) (q2 ξ 1) (q3 ξ) ‖ξ‖ hr (qe ξ hr)
  calc
    _ ≤ (4:ℝ)⁻¹*(200 / Real.sqrt ‖ξ‖) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

end
end FelixPush
end

section

open FelixPush in
theorem OMA.solution : type_of% @OMA.S_mo_383561.main := by
  exact ⟨μ, height, μ_probability, ⟨qh, qc, qw, qv⟩,
    qd, qp, ⟨50, by norm_num, input_decay qy⟩, vertical⟩
end
