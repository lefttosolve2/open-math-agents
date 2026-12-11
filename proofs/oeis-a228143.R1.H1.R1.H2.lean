import OMAReductions.R_oeis_a228143_R1_H1_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.DenseEmbedding
noncomputable section
open Complex MeasureTheory Metric Set
open scoped Topology Interval
namespace AperyMoments
def _eb (F:ℂ→ℂ) (a b c d:ℝ) :ℂ:=
  (∫ x:ℝ in a..b,F (x+c*I))-(∫ x:ℝ in a..b,F (x+d*I))+
    I*(∫ y:ℝ in c..d,F (b+y*I))-I*(∫ y:ℝ in c..d,F (a+y*I))
theorem _fi (F:ℂ→ℂ) (a b c d:ℝ)
    (hc:ContinuousOn F ([[a,b]] ×ℂ [[c,d]]))
    (hd: ∀z∈([[a,b]] ×ℂ [[c,d]]),z.im≠0→DifferentiableAt ℂ F z)
    (hs: ∀y∈Ioo (min c d) (max c d),y≠0) :
    _eb F a b c d=0:=by
  apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F
    (⟨a,c⟩:ℂ) (⟨b,d⟩:ℂ) hc
  intro z hz
  apply (hd z ?_ (hs z.im hz.2)).differentiableWithinAt
  exact ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩
theorem _jr (a:ℝ) :
    ∀y∈Ioo (min a 0) (max a 0),y≠0:=by
  intro y hy he
  subst y
  rcases le_total a 0 with h | h
  · rw [max_eq_right h] at hy
    exact (lt_irrefl 0) hy.2
  · rw [min_eq_right h] at hy
    exact (lt_irrefl 0) hy.1
theorem _eh (F:ℂ→ℂ) (a b c d x:ℝ)
    (hc:ContinuousOn F ([[a,b]] ×ℂ [[c,d]])) (hx:x∈[[a,b]]) :
    IntervalIntegrable (fun y:ℝ=>F (x+y*I)) volume c d:=by
  apply ContinuousOn.intervalIntegrable
  apply hc.comp (by fun_prop)
  intro y hy
  simpa using (show (x+y*I:ℂ)∈([[a,b]] ×ℂ [[c,d]]) from by
    simpa [mem_reProdIm] using And.intro hx hy)
theorem _qd (F:ℂ→ℂ) (a b c d:ℝ)
    (hc:ContinuousOn F ([[a,b]] ×ℂ [[c,d]]))
    (hd: ∀z∈([[a,b]] ×ℂ [[c,d]]),z.im≠0→DifferentiableAt ℂ F z) :
    _eb F a b c d=0:=by
  by_cases hz: (0:ℝ)∈[[c,d]]
  · have hleft: ([[a,b]] ×ℂ [[c,0]]) ⊆ ([[a,b]] ×ℂ [[c,d]]) :=by
      intro z hz'
      exact ⟨hz'.1,uIcc_subset_uIcc_left hz hz'.2⟩
    have hright: ([[a,b]] ×ℂ [[0,d]]) ⊆ ([[a,b]] ×ℂ [[c,d]]) :=by
      intro z hz'
      exact ⟨hz'.1,uIcc_subset_uIcc_right hz hz'.2⟩
    have hcL:=hc.mono hleft
    have hcR:=hc.mono hright
    have hl:=_fi F a b c 0 hcL
      (fun z hz'=>hd z (hleft hz')) (_jr c)
    have hr:=_fi F a b 0 d hcR
      (fun z hz'=>hd z (hright hz')) (by simpa only [min_comm,max_comm] using _jr d)
    have haL:=_eh F a b c 0 a hcL left_mem_uIcc
    have haR:=_eh F a b 0 d a hcR left_mem_uIcc
    have hbL:=_eh F a b c 0 b hcL right_mem_uIcc
    have hbR:=_eh F a b 0 d b hcR right_mem_uIcc
    have ha:=intervalIntegral.integral_add_adjacent_intervals haL haR
    have hb:=intervalIntegral.integral_add_adjacent_intervals hbL hbR
    unfold _eb at*
    rw [←ha,←hb]
    linear_combination hl+hr
  · apply _fi F a b c d hc hd
    intro y hy he
    subst y
    exact hz ⟨hy.1.le,hy.2.le⟩
theorem _dB {F:ℂ→ℂ} {c:ℂ} {r:ℝ}
    (hcont:ContinuousOn F (ball c r))
    (hd: ∀z∈ball c r,z.im≠0→DifferentiableAt ℂ F z) :
    DifferentiableOn ℂ F (ball c r) :=by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball).mp
  refine ⟨?_,hcont⟩
  intro z w hrect
  rw [←add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq]
  exact _qd F z.re w.re z.im w.im
    (hcont.mono hrect) (fun x hx=>hd x (hrect hx))
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
theorem _nd (x c:ℝ) :
    ((x:ℂ)+c*I)⁻¹=(x/(c^2+x^2):ℝ)-(c/(c^2+x^2):ℝ)*I:=by
  apply Complex.ext<;>
    simp only [Complex.inv_re,Complex.inv_im,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_add,sub_zero,zero_sub]
  · congr 1; ring
  · rw [neg_div]; congr 1; ring
private theorem _nk {a b c:ℝ} (hc:c≠0) :
    (∫ x:ℝ in a..b,x / (c^2+x^2)) =
      (Real.log (c^2+b^2)-Real.log (c^2+a^2))/2:=by
  have hn (x:ℝ) :c^2+x^2≠0:=by positivity
  have hD (x:ℝ) :HasDerivAt (fun t:ℝ=>Real.log (c^2+t^2)/2)
      (x/(c^2+x^2)) x:=by
    have hq:HasDerivAt (fun t:ℝ=>c^2+t^2) (2*x) x:=by
      have hpoly:HasDerivAt (fun t:ℝ=>t^2) (2*x) x:=by
        have hi:HasDerivAt (fun t:ℝ=>t) 1 x:=hasDerivAt_id x
        simpa only [Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one] using hi.fun_pow 2
      exact hpoly.const_add (c^2)
    convert ((Real.hasDerivAt_log (hn x)).comp x hq).div_const 2 using 1
    all_goals try rfl
    all_goals field_simp
  have hi:IntervalIntegrable (fun t:ℝ=>t/(c^2+t^2)) volume a b:=
    (continuous_id.div (by fun_prop) hn).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hD x) hi]
  ring
theorem _ne (a b c:ℝ) (hc:c≠0) :
    (∫ x:ℝ in a..b,((x:ℂ)+c*I)⁻¹)=
      ((Real.log (c^2+b^2)-Real.log (c^2+a^2))/2:ℝ)-
        (Real.arctan (b/c)-Real.arctan (a/c):ℝ)*I:=by
  have hn (x:ℝ) :c^2+x^2≠0:=by positivity
  have h1:Continuous (fun x:ℝ=> (x/(c^2+x^2):ℝ)) :=
    continuous_id.div (by fun_prop) hn
  have h2:Continuous (fun x:ℝ=> (c/(c^2+x^2):ℝ)) :=
    continuous_const.div (by fun_prop) hn
  have h1c:IntervalIntegrable (fun x:ℝ=> ((x/(c^2+x^2):ℝ):ℂ)) volume a b:=
    (Complex.continuous_ofReal.comp h1).intervalIntegrable a b
  have h2c:IntervalIntegrable (fun x:ℝ=> ((c/(c^2+x^2):ℝ):ℂ)*I) volume a b:=
    ((Complex.continuous_ofReal.comp h2).mul continuous_const).intervalIntegrable a b
  simp_rw [_nd]
  rw [intervalIntegral.integral_sub h1c h2c,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal,
    _nk hc,integral_div_sq_add_sq]
theorem _hi (r c:ℝ) (hc:c≠0) :
    (∫ x:ℝ in -r..r,((x:ℂ)+c*I)⁻¹)= -(2*Real.arctan (r/c):ℝ)*I:=by
  rw [_ne (-r) r c hc]
  simp [neg_div,Real.arctan_neg]
  ring
theorem _nh {c:ℝ} (hc:0<c) :
    Tendsto (fun r:ℝ=> ∫ x:ℝ in -r..r,((x:ℂ)+c*I)⁻¹) atTop (𝓝 (-Real.pi*I)) :=by
  simp_rw [_hi _ c (ne_of_gt hc)]
  have h:=Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
    (tendsto_id.atTop_div_const hc)
  have hh:= ((Complex.continuous_ofReal.tendsto _).comp
    (h.const_mul 2)).neg.mul_const I
  convert hh using 1<;>norm_num
  ring
theorem _ng {c:ℝ} (hc:c<0) :
    Tendsto (fun r:ℝ=> ∫ x:ℝ in -r..r,((x:ℂ)+c*I)⁻¹) atTop (𝓝 (Real.pi*I)) :=by
  simp_rw [_hi _ c (ne_of_lt hc)]
  have h:=Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds |>.comp
    (tendsto_id.atTop_div_const_of_neg hc)
  have hh:= ((Complex.continuous_ofReal.tendsto _).comp
    (h.const_mul 2)).neg.mul_const I
  convert hh using 1<;>norm_num
  ring
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology Interval
theorem _rh (F:ℂ→ℂ) (z w:ℂ)
    (hF: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v) (hw:0<w.im) :
    ContinuousAt (dslope F z) w:=by
  by_cases he:w=z
  · subst w
    exact continuousAt_dslope_same.mpr (hF z hw)
  · exact (continuousAt_dslope_of_ne he).mpr (hF w hw).continuousAt
theorem _ri (F:ℂ→ℂ) (z:ℂ) (a b c d:ℝ)
    (hF: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v) (hc:0<c) (hcd:c≤d) :
    _eb (dslope F z) a b c d=0:=by
  have hpos: ∀w∈([[a,b]] ×ℂ [[c,d]]),0<w.im:=by
    intro w hw
    have ht:c≤w.im:=by simpa only [min_eq_left hcd] using hw.2.1
    exact hc.trans_le ht
  have hcont:ContinuousOn (dslope F z) ([[a,b]] ×ℂ [[c,d]]) :=by
    intro w hw
    exact (_rh F z w hF (hpos w hw)).continuousWithinAt
  apply integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (dslope F z) (⟨a,c⟩:ℂ) (⟨b,d⟩:ℂ) {z} (countable_singleton z) hcont
  intro w hw
  apply (differentiableAt_dslope_of_ne (show w≠z by simpa using hw.2)).mpr
  apply hF w
  have hc':min c d=c:=min_eq_left hcd
  have ht:c<w.im:=by simpa only [hc'] using hw.1.2.1
  exact hc.trans ht
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
def _aw (z:ℂ) (c x:ℝ) :ℂ:=z.re+x+c*I
def _az (F:ℂ→ℂ) (z:ℂ) (c x:ℝ) :ℂ:=
  F (_aw z c x)/(_aw z c x-z)
theorem _mW (z:ℂ) (c x:ℝ) :
    _aw z c x-z=(x:ℂ)+(c-z.im)*I:=by
  apply Complex.ext<;>simp [_aw]
theorem _hd (z:ℂ) {c:ℝ} (hc:c≠z.im) (x:ℝ) :
    _aw z c x≠z:=by
  intro he
  have hi:=congrArg Complex.im he
  simp only [_aw,add_im,mul_im,ofReal_re,ofReal_im,I_im,I_re,
    zero_add,mul_one,mul_zero,add_zero] at hi
  exact hc hi
theorem _hc (F:ℂ→ℂ) (z:ℂ) (c:ℝ)
    (hF: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v) (hc:0<c) (hcz:c≠z.im) :
    Continuous (_az F z c) :=by
  have hp:Continuous (_aw z c) :=by unfold _aw; fun_prop
  have hfc:Continuous (fun x=>F (_aw z c x)) :=by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hF _ (by simpa [_aw] using hc)).continuousAt.comp hp.continuousAt
  exact hfc.div (hp.sub continuous_const) (fun x=>sub_ne_zero.mpr (_hd z hcz x))
theorem _mn (F:ℂ→ℂ) (z:ℂ) (c x:ℝ) (hc:c≠z.im) :
    dslope F z (_aw z c x)=
      _az F z c x-F z*((x:ℂ)+(c-z.im)*I)⁻¹:=by
  rw [dslope_of_ne F (_hd z hc x),slope_def_module,smul_eq_mul]
  rw [_az,_mW]
  ring
theorem _mo (F:ℂ→ℂ) (z:ℂ) (c a b:ℝ)
    (hF: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v) (hc:0<c) (hcz:c≠z.im) :
    (∫ x:ℝ in a..b,dslope F z (_aw z c x))=
      (∫ x:ℝ in a..b,_az F z c x)-
        F z*(∫ x:ℝ in a..b,((x:ℂ)+(c-z.im)*I)⁻¹) :=by
  have hi:Continuous (fun x:ℝ=> ((x:ℂ)+(c-z.im)*I)⁻¹) :=by
    apply Continuous.inv₀ (by fun_prop)
    intro x he
    have hh:=congrArg Complex.im he
    simp at hh
    exact hcz (by linarith)
  have hfi:IntervalIntegrable (fun x:ℝ=>F z*((x:ℂ)+(c-z.im)*I)⁻¹) volume a b:=
    (continuous_const.mul hi).intervalIntegrable a b
  simp_rw [_mn F z c _ hcz]
  rw [intervalIntegral.integral_sub
    ((_hc F z c hF hc hcz).intervalIntegrable a b)
    hfi,intervalIntegral.integral_const_mul]
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
def _bh (c:ℝ) :ℂ:=if 0<c then -Real.pi*I else Real.pi*I
theorem _nf {c:ℝ} (hc:c≠0) :
    Tendsto (fun r:ℝ=> ∫ x:ℝ in -r..r,((x:ℂ)+c*I)⁻¹) atTop (𝓝 (_bh c)) :=by
  by_cases hp:0<c
  · simpa [_bh,hp] using _nh hp
  · simpa [_bh,hp] using _ng (show c<0 by rcases lt_or_gt_of_ne hc with h|h; exact h; exact False.elim (hp h))
theorem _hg (G:ℂ→ℂ) (z:ℂ) (c r:ℝ) :
    (∫ x:ℝ in -r..r,G (_aw z c x))=
      ∫ x:ℝ in z.re-r..z.re+r,G ((x:ℂ)+c*I) :=by
  have h:=intervalIntegral.integral_comp_add_left (f:=fun x:ℝ=>G ((x:ℂ)+c*I))
    (a:= -r) (b:=r) z.re
  simpa only [_aw,Complex.ofReal_add,sub_eq_add_neg] using h
theorem _jQ (F:ℂ→ℂ) (z:ℂ) (c d r:ℝ)
    (hF: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v) (hc:0<c) (hcd:c≤d) :
    (∫ x:ℝ in -r..r,dslope F z (_aw z c x))-
    (∫ x:ℝ in -r..r,dslope F z (_aw z d x))+
      I*(∫ y:ℝ in c..d,dslope F z ((z.re+r:ℝ)+y*I))-
      I*(∫ y:ℝ in c..d,dslope F z ((z.re-r:ℝ)+y*I))=0:=by
  rw [_hg,_hg]
  exact _ri F z (z.re-r) (z.re+r) c d hF hc hcd
theorem _gI (F:ℂ→ℂ) (z:ℂ) (c:ℝ)
    (hF: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v) (hc:0<c) (hcz:c≠z.im)
    (hI:Integrable (_az F z c)) :
    Tendsto (fun r:ℝ=> ∫ x:ℝ in -r..r,dslope F z (_aw z c x)) atTop
      (𝓝 ((∫ x:ℝ,_az F z c x)-F z*_bh (c-z.im))) :=by
  have h1:=intervalIntegral_tendsto_integral hI tendsto_neg_atTop_atBot tendsto_id
  have h2:=_nf (sub_ne_zero.mpr hcz)
  have h:=h1.sub (h2.const_mul (F z))
  have he (r:ℝ) :
      (∫ x:ℝ in -r..r,dslope F z (_aw z c x))=
      (∫ x:ℝ in -r..r,_az F z c x)-F z*(∫ x:ℝ in -r..r,((x:ℂ)+(c-z.im:ℝ)*I)⁻¹) :=by
    simpa only [Complex.ofReal_sub] using _mo F z c (-r) r hF hc hcz
  exact h.congr (fun r=> (he r).symm)
theorem _na (F:ℂ→ℂ) (z:ℂ) (c d:ℝ)
    (hF: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v) (hc:0<c) (hcd:c≤d)
    (hcz:c≠z.im) (hdz:d≠z.im)
    (hIc:Integrable (_az F z c)) (hId:Integrable (_az F z d))
    (hR:Tendsto (fun r:ℝ=> ∫ y:ℝ in c..d,dslope F z ((z.re+r:ℝ)+y*I)) atTop (𝓝 0))
    (hL:Tendsto (fun r:ℝ=> ∫ y:ℝ in c..d,dslope F z ((z.re-r:ℝ)+y*I)) atTop (𝓝 0)) :
    (∫ x:ℝ,_az F z c x)-(∫ x:ℝ,_az F z d x)=
      F z*(_bh (c-z.im)-_bh (d-z.im)) :=by
  have h1:=_gI F z c hF hc hcz hIc
  have h2:=_gI F z d hF (hc.trans_le hcd) hdz hId
  have h:= ((h1.sub h2).add (hR.const_mul I)).sub (hL.const_mul I)
  have he:Tendsto (fun r:ℝ=>
      (∫ x:ℝ in -r..r,dslope F z (_aw z c x))-
      (∫ x:ℝ in -r..r,dslope F z (_aw z d x))+
        I*(∫ y:ℝ in c..d,dslope F z ((z.re+r:ℝ)+y*I))-
        I*(∫ y:ℝ in c..d,dslope F z ((z.re-r:ℝ)+y*I))) atTop (𝓝 0) :=by
    simpa only [_jQ F z c d _ hF hc hcd] using
      (tendsto_const_nhds:Tendsto (fun _:ℝ=> (0:ℂ)) atTop (𝓝 0))
  have hh:=tendsto_nhds_unique h he
  simp only [mul_zero,add_zero,sub_zero] at hh
  linear_combination hh
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology Interval
theorem _gJ (F:ℂ→ℂ) (z w:ℂ) (r M:ℝ)
    (hr:0<r) (hd:r≤‖w-z‖) (hF: ‖F w‖≤M) :
    ‖dslope F z w‖≤(M+‖F z‖)/r:=by
  have hw:w≠z:=sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le hd))
  rw [dslope_of_ne F hw,slope_def_field,norm_div]
  exact div_le_div₀ (add_nonneg ((norm_nonneg _).trans hF) (norm_nonneg _))
    ((norm_sub_le (F w) (F z)).trans (add_le_add hF le_rfl)) hr hd
theorem _rl (z:ℂ) (r y:ℝ) :
    |r|≤‖((z.re+r:ℝ)+y*I:ℂ)-z‖ :=by
  have h:=Complex.abs_re_le_norm (((z.re+r:ℝ)+y*I:ℂ)-z)
  simpa using h
theorem _rk (z:ℂ) (r y:ℝ) :
    |r|≤‖((z.re-r:ℝ)+y*I:ℂ)-z‖ :=by
  have h:=Complex.abs_re_le_norm (((z.re-r:ℝ)+y*I:ℂ)-z)
  simpa using h
theorem _oP (F:ℂ→ℂ) (z:ℂ) (r M c d:ℝ)
    (hr:0<r) (hF: ∀y∈Ι c d,‖F ((z.re+r:ℝ)+y*I)‖≤M) :
    ‖∫ y:ℝ in c..d,dslope F z ((z.re+r:ℝ)+y*I)‖≤(M+‖F z‖)/r*|d-c| :=by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  apply _gJ F z _ r M hr _ (hF y hy)
  simpa only [abs_of_pos hr] using _rl z r y
theorem _oO (F:ℂ→ℂ) (z:ℂ) (r M c d:ℝ)
    (hr:0<r) (hF: ∀y∈Ι c d,‖F ((z.re-r:ℝ)+y*I)‖≤M) :
    ‖∫ y:ℝ in c..d,dslope F z ((z.re-r:ℝ)+y*I)‖≤(M+‖F z‖)/r*|d-c| :=by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  apply _gJ F z _ r M hr _ (hF y hy)
  simpa only [abs_of_pos hr] using _rk z r y
theorem _rn (F:ℂ→ℂ) (z:ℂ) (M c d:ℝ)
    (hF: ∀ᶠr:ℝ in atTop,∀y∈Ι c d,‖F ((z.re+r:ℝ)+y*I)‖≤M) :
    Tendsto (fun r:ℝ=> ∫ y:ℝ in c..d,dslope F z ((z.re+r:ℝ)+y*I)) atTop (𝓝 0) :=by
  have ht:Tendsto (fun r:ℝ=> (M+‖F z‖)/r*|d-c|) atTop (𝓝 0) :=by
    have h:=tendsto_bdd_div_atTop_nhds_zero
      (b:=M+‖F z‖) (B:=M+‖F z‖)
      (Eventually.of_forall (fun _=>le_rfl)) (Eventually.of_forall (fun _=>le_rfl)) tendsto_id
    simpa using h.mul_const |d-c|
  apply squeeze_zero_norm' _ ht
  filter_upwards [hF,eventually_gt_atTop (0:ℝ)] with r hfr hr
  exact _oP F z r M c d hr hfr
theorem _rm (F:ℂ→ℂ) (z:ℂ) (M c d:ℝ)
    (hF: ∀ᶠr:ℝ in atTop,∀y∈Ι c d,‖F ((z.re-r:ℝ)+y*I)‖≤M) :
    Tendsto (fun r:ℝ=> ∫ y:ℝ in c..d,dslope F z ((z.re-r:ℝ)+y*I)) atTop (𝓝 0) :=by
  have ht:Tendsto (fun r:ℝ=> (M+‖F z‖)/r*|d-c|) atTop (𝓝 0) :=by
    have h:=tendsto_bdd_div_atTop_nhds_zero
      (b:=M+‖F z‖) (B:=M+‖F z‖)
      (Eventually.of_forall (fun _=>le_rfl)) (Eventually.of_forall (fun _=>le_rfl)) tendsto_id
    simpa using h.mul_const |d-c|
  apply squeeze_zero_norm' _ ht
  filter_upwards [hF,eventually_gt_atTop (0:ℝ)] with r hfr hr
  exact _oO F z r M c d hr hfr
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology Interval
theorem _jP (F:ℂ→ℂ) (z w:ℂ) (C:ℝ)
    (hC:0≤C) (hw:0<‖w‖) (hz:2*‖z‖≤‖w‖) (hF: ‖F w‖≤C/‖w‖) :
    ‖F w/(w-z)‖≤2*C/‖w‖^2:=by
  have hd: ‖w‖/2≤‖w-z‖ :=by
    have h:=norm_sub_norm_le w z
    linarith
  rw [norm_div]
  have h:=div_le_div₀ (div_nonneg hC (norm_nonneg _)) hF (by positivity:0<‖w‖/2) hd
  calc _≤ (C/‖w‖)/(‖w‖/2) :=h
       _=_:=by field
theorem _rj (F:ℂ→ℂ) (z:ℂ) (C R c d:ℝ)
    (hC:0≤C) (hc:0<c) (hcd:c≤d)
    (hF: ∀w:ℂ,0<w.im→R≤‖w‖→‖F w‖≤C/‖w‖) :
    (∀ᶠr:ℝ in atTop,∀y∈Ι c d,‖F ((z.re+r:ℝ)+y*I)‖≤C) ∧
    (∀ᶠr:ℝ in atTop,∀y∈Ι c d,‖F ((z.re-r:ℝ)+y*I)‖≤C) :=by
  have hpoint (w:ℂ) (hwim:0<w.im) (hwn:max R 1≤‖w‖) : ‖F w‖≤C:=
    (hF w hwim ((le_max_left _ _).trans hwn)).trans
      (div_le_self hC ((le_max_right _ _).trans hwn))
  constructor
  · filter_upwards [eventually_ge_atTop (|z.re|+max R 1)] with r hr
    intro y hy
    have hyc:c<y:=by simpa only [min_eq_left hcd] using hy.1
    apply hpoint _ (by simpa using hc.trans hyc)
    have h:=Complex.re_le_norm (((z.re+r:ℝ)+y*I):ℂ)
    simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_self,add_zero] at h
    linarith [neg_abs_le z.re]
  · filter_upwards [eventually_ge_atTop (|z.re|+max R 1)] with r hr
    intro y hy
    have hyc:c<y:=by simpa only [min_eq_left hcd] using hy.1
    apply hpoint _ (by simpa using hc.trans hyc)
    have h:= (abs_le.mp (Complex.abs_re_le_norm (((z.re-r:ℝ)+y*I):ℂ))).1
    simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_self,add_zero] at h
    linarith [le_abs_self z.re]
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
theorem _mV (F:ℂ→ℂ) (z:ℂ) (C R c x:ℝ)
    (hC:0≤C) (hR:0≤R) (hc:0<c)
    (hF: ∀w:ℂ,0<w.im→R≤‖w‖→‖F w‖≤C/‖w‖)
    (hx:2*(|z.re|+R+1)≤|x|) :
    ‖_az F z c x‖≤4*C*(1+x^2)⁻¹:=by
  let w:=_aw z c x
  have hwim:0<w.im:=by simpa [w,_aw] using hc
  have hreal: |x|≤‖w‖+|z.re| :=by
    calc |x|=|w.re-z.re| :=by simp [w,_aw]
         _≤|w.re|+|z.re| :=abs_sub _ _
         _≤‖w‖+|z.re| :=add_le_add (Complex.abs_re_le_norm _) le_rfl
  have hxa:0< |x| :=by linarith [abs_nonneg z.re]
  have hwhalf: |x|/2≤‖w‖ :=by linarith
  have hwR:R≤‖w‖ :=by linarith [abs_nonneg z.re]
  have hden: |x|≤‖w-z‖ :=by
    have hh:=Complex.abs_re_le_norm (w-z)
    simpa [w,_aw] using hh
  have hnum: ‖F w‖≤C/(|x|/2) :=
    (hF w hwim hwR).trans (div_le_div_of_nonneg_left hC (by positivity) hwhalf)
  have hh:=div_le_div₀ (div_nonneg hC (by positivity:0≤|x|/2)) hnum hxa hden
  change ‖F w/(w-z)‖≤_
  rw [norm_div]
  calc _≤(C/(|x|/2))/|x| :=hh
       _=2*C/x^2:=by rw [←sq_abs x]; field
       _≤4*C*(1+x^2)⁻¹:=by
         rw [←div_eq_mul_inv]
         apply (div_le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hxa)) (by positivity)).mpr
         have hx2:1≤x^2:=by nlinarith [sq_abs x,abs_nonneg z.re]
         nlinarith [mul_nonneg hC (sub_nonneg.mpr hx2)]
theorem _dH (F:ℂ→ℂ) (z:ℂ) (C R c:ℝ)
    (hC:0≤C) (hR:0≤R) (hc:0<c) (hcz:c≠z.im)
    (hhol: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v)
    (hF: ∀w:ℂ,0<w.im→R≤‖w‖→‖F w‖≤C/‖w‖) :
    Integrable (_az F z c) :=by
  have hcont:=_hc F z c hhol hc hcz
  apply hcont.locallyIntegrable.integrable_of_isBigO_cocompact
    (g:=fun x:ℝ=> (1+x^2)⁻¹) _ (integrable_inv_one_add_sq.integrableAtFilter _)
  apply isBigO_iff.mpr
  refine ⟨4*C,?_⟩
  filter_upwards [(tendsto_norm_cocompact_atTop (E:=ℝ)).eventually
    (eventually_ge_atTop (2*(|z.re|+R+1)))] with x hx
  have hb:=_mV F z C R c x hC hR hc hF (by simpa using hx)
  simpa only [Real.norm_eq_abs,abs_of_pos (by positivity:0<(1+x^2)⁻¹)] using hb
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
private theorem _nj {c:ℝ} (hc:c≠0) :
    Integrable (fun x:ℝ=> (1+(c*x)^2)⁻¹) :=
  integrable_inv_one_add_sq.comp_mul_left' hc
private theorem _nl (c:ℝ) :
    (∫ x:ℝ, (1+(c*x)^2)⁻¹)=|c|⁻¹*Real.pi:=by
  rw [Measure.integral_comp_mul_left (fun x:ℝ=> (1+x^2)⁻¹),integral_univ_inv_one_add_sq]
  simp [smul_eq_mul]
theorem _ha (c x:ℝ) (hc:c≠0) :
    (c^2+x^2)⁻¹=(c^2)⁻¹*(1+(c⁻¹*x)^2)⁻¹:=by
  field_simp
theorem _mR (c:ℝ) (hc:c≠0) :
    Integrable (fun x:ℝ=> (c^2+x^2)⁻¹) :=by
  have h:= (_nj (inv_ne_zero hc)).const_mul ((c^2)⁻¹)
  simpa only [←_ha c _ hc] using h
theorem _mS (c:ℝ) (hc:0<c) :
    (∫ x:ℝ,(c^2+x^2)⁻¹)=Real.pi/c:=by
  simp_rw [_ha c _ (ne_of_gt hc)]
  rw [integral_const_mul,_nl,abs_of_pos (inv_pos.mpr hc)]
  field_simp
theorem _qu (a c:ℝ) (hc:c≠0) :
    Integrable (fun x:ℝ=> (c^2+(a+x)^2)⁻¹) :=by
  exact (_mR c hc).comp_add_left a
theorem _qv (a c:ℝ) (hc:0<c) :
    (∫ x:ℝ,(c^2+(a+x)^2)⁻¹)=Real.pi/c:=by
  exact (integral_add_left_eq_self (fun x:ℝ=> (c^2+x^2)⁻¹) a).trans (_mS c hc)
theorem _nb (F:ℂ→ℂ) (z:ℂ) (C R c:ℝ)
    (hC:0≤C) (hR:0≤R) (hc:0<c) (hcR:R≤c) (hcz:2*‖z‖≤c)
    (hhol: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v)
    (hF: ∀w:ℂ,0<w.im→R≤‖w‖→‖F w‖≤C/‖w‖) :
    ‖∫ x:ℝ,_az F z c x‖≤2*C*(Real.pi/c) :=by
  have hne:c≠z.im:=by have hz:=Complex.im_le_norm z; linarith [norm_nonneg z]
  have hI:=_dH F z C R c hC hR hc hne hhol hF
  have hmaj:= (_qu z.re c (ne_of_gt hc)).const_mul (2*C)
  have hb (x:ℝ) : ‖_az F z c x‖≤2*C*(c^2+(z.re+x)^2)⁻¹:=by
    let w:=_aw z c x
    have hw:c≤‖w‖ :=by simpa [w,_aw] using Complex.im_le_norm w
    have hwim:0<w.im:=by simpa [w,_aw] using hc
    have hn: ‖w‖^2=c^2+(z.re+x)^2:=by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [w,_aw,pow_two]
      ring
    have hb:=_jP F z w C hC (hc.trans_le hw) (hcz.trans hw)
      (hF w hwim (hcR.trans hw))
    rw [hn,div_eq_mul_inv] at hb
    exact hb
  calc ‖∫ x:ℝ,_az F z c x‖≤∫ x:ℝ,‖_az F z c x‖ :=norm_integral_le_integral_norm _
       _≤∫ x:ℝ,2*C*(c^2+(z.re+x)^2)⁻¹:=integral_mono_ae hI.norm hmaj (Eventually.of_forall hb)
       _=2*C*(Real.pi/c) :=by rw [integral_const_mul,_qv z.re c hc]
theorem _nc (F:ℂ→ℂ) (z:ℂ) (C R:ℝ)
    (hC:0≤C) (hR:0≤R)
    (hhol: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v)
    (hF: ∀w:ℂ,0<w.im→R≤‖w‖→‖F w‖≤C/‖w‖) :
    Tendsto (fun c:ℝ=> ∫ x:ℝ,_az F z c x) atTop (𝓝 0) :=by
  have ht:Tendsto (fun c:ℝ=>2*C*(Real.pi/c)) atTop (𝓝 0) :=by
    have h:=tendsto_bdd_div_atTop_nhds_zero (b:=Real.pi) (B:=Real.pi)
      (Eventually.of_forall (fun _=>le_rfl)) (Eventually.of_forall (fun _=>le_rfl)) tendsto_id
    simpa using h.const_mul (2*C)
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop R,eventually_ge_atTop (2*‖z‖)] with c hc hcR hcz
  exact _nb F z C R c hC hR hc hcR hcz hhol hF
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
theorem _mZ (F:ℂ→ℂ) (z:ℂ) (C R c d:ℝ)
    (hC:0≤C) (hR:0≤R) (hc:0<c) (hcd:c≤d)
    (hcz:c≠z.im) (hdz:d≠z.im)
    (hhol: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v)
    (hF: ∀w:ℂ,0<w.im→R≤‖w‖→‖F w‖≤C/‖w‖) :
    (∫ x:ℝ,_az F z c x)-(∫ x:ℝ,_az F z d x)=
      F z*(_bh (c-z.im)-_bh (d-z.im)) :=by
  have hv:=_rj F z C R c d hC hc hcd hF
  exact _na F z c d hhol hc hcd hcz hdz
    (_dH F z C R c hC hR hc hcz hhol hF)
    (_dH F z C R d hC hR (hc.trans_le hcd) hdz hhol hF)
    (_rn F z C c d hv.1)
    (_rm F z C c d hv.2)
theorem _hf (F:ℂ→ℂ) (z:ℂ) (C R c:ℝ)
    (hC:0≤C) (hR:0≤R) (hc:0<c) (hcz:c≠z.im)
    (hhol: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v)
    (hF: ∀w:ℂ,0<w.im→R≤‖w‖→‖F w‖≤C/‖w‖) :
    (∫ x:ℝ,_az F z c x)=F z*(_bh (c-z.im)+Real.pi*I) :=by
  have hh:=_nc F z C R hC hR hhol hF
  have he: (fun d:ℝ=> (∫ x:ℝ,_az F z c x)-(∫ x:ℝ,_az F z d x))
      =ᶠ[atTop] (fun _=>F z*(_bh (c-z.im)+Real.pi*I)) :=by
    filter_upwards [eventually_ge_atTop c,eventually_gt_atTop z.im] with d hcd hdz
    rw [_mZ F z C R c d hC hR hc hcd hcz (ne_of_gt hdz) hhol hF]
    simp only [_bh,if_pos (sub_pos.mpr hdz),neg_mul,sub_neg_eq_add]
  have ht:=tendsto_const_nhds.congr' he.symm
  have hu:=tendsto_nhds_unique (hh.const_sub (∫ x:ℝ,_az F z c x)) ht
  simpa only [sub_zero] using hu
theorem _hh (F:ℂ→ℂ) (z:ℂ) (c:ℝ) :
    (∫ x:ℝ,_az F z c x)=
      ∫ x:ℝ,F ((x:ℂ)+c*I)/((x:ℂ)+c*I-z) :=by
  have h:=integral_add_left_eq_self (μ:=volume) (fun x:ℝ=>F ((x:ℂ)+c*I)/((x:ℂ)+c*I-z)) z.re
  simpa only [_az,_aw,Complex.ofReal_add] using h
theorem _mX (F:ℂ→ℂ) (z:ℂ) (C R c:ℝ)
    (hC:0≤C) (hR:0≤R) (hc:0<c) (hcz:c<z.im)
    (hhol: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v)
    (hF: ∀w:ℂ,0<w.im→R≤‖w‖→‖F w‖≤C/‖w‖) :
    (∫ x:ℝ,F ((x:ℂ)+c*I)/((x:ℂ)+c*I-z))=(2*Real.pi*I)*F z:=by
  rw [←_hh,_hf F z C R c hC hR hc (ne_of_lt hcz) hhol hF]
  rw [_bh,if_neg (by linarith: ¬0<c-z.im)]
  ring
theorem _mY (F:ℂ→ℂ) (z:ℂ) (C R c:ℝ)
    (hC:0≤C) (hR:0≤R) (hc:0<c) (hcz:z.im<c)
    (hhol: ∀v:ℂ,0<v.im→DifferentiableAt ℂ F v)
    (hF: ∀w:ℂ,0<w.im→R≤‖w‖→‖F w‖≤C/‖w‖) :
    (∫ x:ℝ,F ((x:ℂ)+c*I)/((x:ℂ)+c*I-z))=0:=by
  rw [←_hh,_hf F z C R c hC hR hc (ne_of_gt hcz) hhol hF]
  rw [_bh,if_pos (sub_pos.mpr hcz)]
  ring
end AperyMoments
end
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace AperyMoments
def _aR (n:ℕ) (α:ℝ) :ℝ:=
  ∑ k ∈ Finset.range (n+1), ((n.choose k:ℝ) * (2*n - k).choose n) ^2*α^k
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _aa (m:ℝ) :ℝ:=
  ∫ θ in (0:ℝ)..Real.pi / 2, (1 - m*Real.sin θ^2) ^ (-(1 / 2:ℝ))
theorem _br {m:ℝ} (hm:m<1) (θ:ℝ) :
    0<1 - m*Real.sin θ^2:=by
  have hs:=Real.sin_sq_le_one θ
  have hs0:=sq_nonneg (Real.sin θ)
  by_cases hm0:0≤m
  · nlinarith [mul_le_mul_of_nonneg_left hs hm0]
  · have h:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hm0) hs0
    linarith
theorem _gM {m:ℝ} (hm:m<1) :
    Continuous (fun θ:ℝ=> (1 - m*Real.sin θ^2) ^ (-(1 / 2:ℝ))) :=by
  apply Continuous.rpow_const (by fun_prop)
  intro θ
  exact Or.inl (ne_of_gt (_br hm θ))
theorem _ch {m:ℝ} (hm:m<1) :
    IntervalIntegrable (fun θ:ℝ=> (1 - m*Real.sin θ^2) ^ (-(1 / 2:ℝ)))
      volume 0 (Real.pi / 2) :=
  (_gM hm).intervalIntegrable _ _
theorem _bm {m:ℝ} (hm:m<1) :0<_aa m:=by
  apply intervalIntegral.integral_pos (by positivity)
    (_gM hm).continuousOn
  · intro θ _
    exact (Real.rpow_pos_of_pos (_br hm θ) _).le
  · exact ⟨0, ⟨le_rfl,by positivity⟩,
      Real.rpow_pos_of_pos (_br hm 0) _⟩
theorem _gP:_aa 0=Real.pi / 2:=by
  simp [_aa]
theorem _gK:ContinuousOn _aa (Iio 1) :=by
  rw [continuousOn_iff_continuous_domRestrict]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  apply Continuous.rpow_const (by fun_prop)
  intro p
  exact Or.inl (ne_of_gt (_br p.1.property p.2))
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _cV (k θ:ℝ) :ℝ:=Real.arcsin (k*Real.sin θ)
def _cW (k θ:ℝ) :ℝ:=
  k*Real.cos θ / Real.sqrt (1 - (k*Real.sin θ) ^2)
theorem _ft {k:ℝ} (hk0:0<k) (hk1:k<1) (θ:ℝ) :
    |k*Real.sin θ| <1:=by
  rw [abs_mul,abs_of_pos hk0]
  exact (mul_le_of_le_one_right hk0.le (Real.abs_sin_le_one θ)).trans_lt hk1
theorem _jz {k:ℝ} (hk0:0<k) (hk1:k<1) (θ:ℝ) :
    HasDerivAt (_cV k) (_cW k θ) θ:=by
  have ha:=abs_lt.mp (_ft hk0 hk1 θ)
  have h:= (Real.hasDerivAt_arcsin (ne_of_gt ha.1) (ne_of_lt ha.2)).comp θ
    ((Real.hasDerivAt_sin θ).const_mul k)
  have hd:_cW k θ=
      (1 / Real.sqrt (1 - (k*Real.sin θ)^2)) * (k*Real.cos θ) :=by
    unfold _cW
    ring
  rw [hd]
  exact h
theorem _aF {a:ℝ} (ha:0≤a) :
    a^ (-(1 / 2:ℝ)) = (Real.sqrt a)⁻¹:=by
  rw [Real.rpow_neg ha, ←Real.sqrt_eq_rpow]
theorem _jE {k:ℝ} (hk0:0<k) (hk1:k<1) :
    (∫ θ in (0:ℝ)..Real.arcsin k, (1 - Real.sin θ^2 / k^2) ^ (-(1 / 2:ℝ))) =
      k*_aa (k^2) :=by
  have he:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a:= (0:ℝ)) (b:=Real.pi / 2)
    (f:=_cV k) (f':=_cW k)
    (g:=fun θ=> (1 - Real.sin θ^2 / k^2) ^ (-(1 / 2:ℝ)))
    (by unfold _cV; fun_prop)
    (fun θ _=>_jz hk0 hk1 θ)
    (by
      intro θ hθ
      rw [min_eq_left (by positivity),max_eq_right (by positivity)] at hθ
      apply div_nonneg (mul_nonneg hk0.le _) (Real.sqrt_nonneg _)
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩).le)
  simp only [_cV,Real.sin_zero,mul_zero,Real.arcsin_zero,
    Real.sin_pi_div_two,mul_one] at he
  rw [←he,_aa, ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  have hne: ∀ᵐ θ:ℝ ∂volume,θ≠Real.pi / 2:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (Real.pi / 2) :
      volume {Real.pi / 2} =0)
  filter_upwards [hne] with θ hθne hθ
  rw [uIoc_of_le (by positivity)] at hθ
  have hcos:0<Real.cos θ:=Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1,Real.pi_pos],lt_of_le_of_ne hθ.2 hθne⟩
  have ha:=abs_lt.mp (_ft hk0 hk1 θ)
  have hb:0<1 - (k*Real.sin θ) ^2:=by nlinarith
  dsimp only [Function.comp_apply,_cV,_cW]
  rw [Real.sin_arcsin ha.1.le ha.2.le]
  have hs: (k*Real.sin θ) ^2 / k^2=Real.sin θ^2:=by field_simp
  rw [hs,show 1 - Real.sin θ^2=Real.cos θ^2 by nlinarith [Real.sin_sq_add_cos_sq θ],
    _aF (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos hcos,
    _aF (by nlinarith [show (k*Real.sin θ) ^2=k^2*Real.sin θ^2 by ring])]
  rw [show (k*Real.sin θ) ^2=k^2*Real.sin θ^2 by ring]
  field_simp
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
def _aX (a θ:ℝ) :ℝ:=
  Real.sqrt (a^2+ (1 - a^2) *Real.sin θ^2)
def _cj (a θ:ℝ) :ℝ:=
  (1 - a^2) *Real.sin θ*Real.cos θ / _aX a θ
def _aG (a r:ℝ) :ℝ:=
  ((1 - r^2) * (r^2 - a^2)) ^ (-(1 / 2:ℝ))
theorem _ip {a:ℝ} (ha:0<a) (ha1:a<1) (θ:ℝ) :
    0<a^2+ (1 - a^2) *Real.sin θ^2:=by
  have h1:0<1 - a^2:=by nlinarith
  nlinarith [sq_pos_of_pos ha,mul_nonneg h1.le (sq_nonneg (Real.sin θ))]
theorem _pi {a:ℝ} (ha:0<a) (ha1:a<1) (θ:ℝ) :
    HasDerivAt (_aX a) (_cj a θ) θ:=by
  have h:= ((((Real.hasDerivAt_sin θ).pow 2).const_mul (1 - a^2)).const_add (a^2)).sqrt
    (_ip ha ha1 θ).ne'
  convert h using 1
  · rfl
  · unfold _cj _aX
    simp only [Nat.reduceSub,pow_one,Pi.pow_apply]
    ring
theorem _pj {a θ:ℝ} (ha:0<a) (ha1:a<1)
    (hθ:θ ∈ Ioo 0 (Real.pi / 2)) :0≤_cj a θ:=by
  have hs:=Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have hc:=Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
  have hb:0<1 - a^2:=by nlinarith
  unfold _cj _aX
  positivity
theorem _pp {a θ:ℝ} (ha:0<a) (ha1:a<1)
    (hθ:θ ∈ Ioo 0 (Real.pi / 2)) :
    _aG a (_aX a θ) *_cj a θ=
      (1 - (1 - a^2) *Real.cos θ^2) ^ (-(1 / 2:ℝ)) :=by
  have hs:=Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have hc:=Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
  have hb:0<1 - a^2:=by nlinarith
  have hbase:=_ip ha ha1 θ
  have hsq:_aX a θ^2=a^2+ (1 - a^2) *Real.sin θ^2:=
    Real.sq_sqrt hbase.le
  have he: (1 - _aX a θ^2) * (_aX a θ^2 - a^2) =
      ((1 - a^2) *Real.sin θ*Real.cos θ) ^2:=by
    rw [hsq]
    rw [mul_pow,mul_pow,show Real.cos θ^2=1 - Real.sin θ^2 by nlinarith [Real.sin_sq_add_cos_sq θ]]
    ring
  have hr:1 - (1 - a^2) *Real.cos θ^2=a^2+ (1 - a^2) *Real.sin θ^2:=by
    rw [show Real.cos θ^2=1 - Real.sin θ^2 by nlinarith [Real.sin_sq_add_cos_sq θ]]
    ring
  unfold _aG _cj
  rw [he,_aF (sq_nonneg _),Real.sqrt_sq_eq_abs,
    abs_of_pos (mul_pos (mul_pos hb hs) hc),hr,_aF hbase.le]
  unfold _aX
  field_simp
theorem _ms {m:ℝ} :
    (∫ θ in (0:ℝ)..Real.pi / 2, (1 - m*Real.cos θ^2) ^ (-(1 / 2:ℝ))) =_aa m:=by
  have h:=intervalIntegral.integral_comp_sub_left
    (fun θ=> (1 - m*Real.sin θ^2) ^ (-(1 / 2:ℝ)))
    (a:= (0:ℝ)) (b:=Real.pi / 2) (Real.pi / 2)
  simpa only [Real.sin_pi_div_two_sub,sub_self,sub_zero,_aa] using h
theorem _po {a:ℝ} (ha:0<a) (ha1:a<1) :
    (∫ r in a..1,_aG a r) =_aa (1 - a^2) :=by
  have h:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a:= (0:ℝ)) (b:=Real.pi / 2)
    (f:=_aX a) (f':=_cj a) (g:=_aG a)
    (by unfold _aX; fun_prop)
    (fun θ _=>_pi ha ha1 θ)
    (fun θ hθ=>_pj ha ha1 (by
      simpa only [min_eq_left (by positivity: (0:ℝ) ≤Real.pi / 2),max_eq_right (by positivity: (0:ℝ) ≤Real.pi / 2)] using hθ))
  have h0:_aX a 0=a:=by
    simp only [_aX,Real.sin_zero,zero_pow (by norm_num: (2:ℕ) ≠0),mul_zero,add_zero,
      Real.sqrt_sq_eq_abs,abs_of_pos ha]
  have h1:_aX a (Real.pi / 2) =1:=by
    simp [_aX]
  rw [h0,h1] at h
  rw [←h, ←_ms]
  apply intervalIntegral.integral_congr_ae
  have hne: ∀ᵐ θ:ℝ ∂volume,θ≠Real.pi / 2:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (Real.pi / 2) :volume {Real.pi / 2} =0)
  filter_upwards [hne] with θ hne hθ
  rw [uIoc_of_le (by positivity)] at hθ
  exact _pp ha ha1 ⟨hθ.1,lt_of_le_of_ne hθ.2 hne⟩
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
def _as (t:ℝ) :ℝ:= (1 - t^2) ^ (-(1 / 2:ℝ))
theorem _fd {θ:ℝ} (hθ:θ ∈ Ioo 0 (Real.pi / 2)) :
    _as (Real.sin θ) *Real.cos θ=1:=by
  have hc:0<Real.cos θ:=Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
  unfold _as
  rw [show 1 - Real.sin θ^2=Real.cos θ^2 by nlinarith [Real.sin_sq_add_cos_sq θ],
    _aF (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos hc,inv_mul_cancel₀ hc.ne']
theorem _dT:IntervalIntegrable _as volume 0 1:=by
  have h:=intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (a:= (0:ℝ)) (b:=Real.pi / 2) (f:=Real.sin) (f':=Real.cos) (g:=_as)
    Real.continuous_sin.continuousOn (fun θ _=>Real.hasDerivAt_sin θ)
    (fun θ hθ=> (Real.cos_pos_of_mem_Ioo ⟨by
      rw [min_eq_left (by positivity)] at hθ
      linarith [hθ.1,Real.pi_pos],by simpa only [max_eq_right (by positivity: (0:ℝ) ≤Real.pi / 2)] using hθ.2⟩).le)
  simp only [Real.sin_zero,Real.sin_pi_div_two] at h
  apply h.mp
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
  apply (integrableOn_congr_fun (fun θ hθ=>_fd hθ) measurableSet_Ioo).mpr
  exact (continuous_const:Continuous (fun _:ℝ=> (1:ℝ))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
theorem _ph: (∫ t in (0:ℝ)..1,_as t) =Real.pi / 2:=by
  have h:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a:= (0:ℝ)) (b:=Real.pi / 2) (f:=Real.sin) (f':=Real.cos) (g:=_as)
    Real.continuous_sin.continuousOn (fun θ _=>Real.hasDerivAt_sin θ)
    (fun θ hθ=> (Real.cos_pos_of_mem_Ioo ⟨by
      rw [min_eq_left (by positivity)] at hθ
      linarith [hθ.1,Real.pi_pos],by simpa only [max_eq_right (by positivity: (0:ℝ) ≤Real.pi / 2)] using hθ.2⟩).le)
  simp only [Real.sin_zero,Real.sin_pi_div_two] at h
  rw [←h]
  calc
    _= ∫ _θ in (0:ℝ)..Real.pi / 2, (1:ℝ) :=by
      apply intervalIntegral.integral_congr_ae
      have hne: ∀ᵐ θ:ℝ ∂volume,θ≠Real.pi / 2:=by
        apply ae_iff.mpr
        simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (Real.pi / 2) :volume {Real.pi / 2} =0)
      filter_upwards [hne] with θ hne hθ
      rw [uIoc_of_le (by positivity)] at hθ
      exact _fd ⟨hθ.1,lt_of_le_of_ne hθ.2 hne⟩
    _=_:=by simp
theorem _dS {t:ℝ} (ht:t ∈ Icc 0 1) :0≤_as t:=
  Real.rpow_nonneg (by nlinarith [ht.1,ht.2]) _
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _ax:Set ℂ:= {z | z.im≠0∨z.re<1}
def _ai (z:ℂ) :ℂ:=
  ∫ θ in (0:ℝ)..Real.pi / 2,
    (1 - z* (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ))
theorem _dd {z:ℂ} (hz:z ∈ _ax) (θ:ℝ) :
    1 - z* (Real.sin θ:ℂ) ^2 ∈ Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff]
  rw [←Complex.ofReal_pow]
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.sub_im,
    Complex.one_im,Complex.mul_im,zero_add,zero_sub]
  rcases hz with hz | hz
  · by_cases hs:Real.sin θ=0
    · left; simp [hs]
    · right
      exact neg_ne_zero.mpr (mul_ne_zero hz (pow_ne_zero 2 hs))
  · left
    exact _br hz θ
theorem _ce {z:ℂ} (hz:z ∈ _ax) :
    Continuous (fun θ:ℝ=> (1 - z* (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ))) :=
  Continuous.cpow (by fun_prop) continuous_const (_dd hz)
theorem _dp:ContinuousOn _ai _ax:=by
  rw [continuousOn_iff_continuous_domRestrict]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  apply Continuous.cpow (by fun_prop) continuous_const
  intro p
  exact _dd p.1.property p.2
theorem _fL {m:ℝ} (hm:m<1) :
    _ai m= (_aa m:ℂ) :=by
  unfold _ai _aa
  rw [←intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [Complex.ofReal_cpow (_br hm θ).le]
  push_cast
  norm_num
def _cd (z:ℂ) (θ:ℝ) :ℂ:=
  (-(1 / 2:ℂ)) * (1 - z* (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ) - 1) *
    (-(Real.sin θ:ℂ) ^2)
theorem _kq {z:ℂ} (hz:z ∈ _ax) (θ:ℝ) :
    HasDerivAt (fun z:ℂ=> (1 - z* (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ)))
      (_cd z θ) z:=by
  simpa only [_cd,one_mul,id_eq] using
    (((hasDerivAt_id z).mul_const ((Real.sin θ:ℂ) ^2)).const_sub 1).cpow_const
      (c:= -(1 / 2:ℂ)) (_dd hz θ)
theorem _kc:
    ContinuousOn (fun p:ℂ × ℝ=>_cd p.1 p.2)
      (_ax ×ˢ univ) :=by
  unfold _cd
  apply ContinuousOn.mul
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.cpow_const (by fun_prop)
    intro p hp
    exact _dd hp.1 p.2
  · fun_prop
theorem _eC:IsOpen _ax:=by
  exact (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (isOpen_lt Complex.continuous_re continuous_const)
theorem _kb {z:ℂ} (hz:z ∈ _ax) :
    Continuous (_cd z) :=by
  unfold _cd
  apply Continuous.mul
  · apply Continuous.mul continuous_const
    exact Continuous.cpow (by fun_prop) continuous_const (_dd hz)
  · fun_prop
theorem _fJ {z:ℂ} (hz:z ∈ _ax) :
    DifferentiableAt ℂ _ai z:=by
  obtain ⟨ε,hε,he⟩ :=Metric.isOpen_iff.mp _eC z hz
  have hc:Metric.closedBall z (ε / 2) ⊆ _ax:=
    (Metric.closedBall_subset_ball (by linarith)).trans he
  have hcompact:= (isCompact_closedBall z (ε / 2)).prod (isCompact_Icc:IsCompact (Icc (0:ℝ) (Real.pi/2)))
  obtain ⟨C,hC⟩ :=hcompact.exists_bound_of_continuousOn
    (_kc.mono (fun p hp=> ⟨hc hp.1,mem_univ _⟩))
  have hder:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z θ=> (1 - z* (Real.sin θ:ℂ) ^2) ^ (-(1/2:ℂ)))
    (F':=_cd) (μ:=volume)
    (bound:=fun _=>C) (a:=0) (b:=Real.pi / 2)
    (s:=Metric.ball z (ε / 2)) (Metric.ball_mem_nhds z (by linarith))
    (by
      filter_upwards [_eC.mem_nhds hz] with w hw
      exact (_ce hw).aestronglyMeasurable)
    ((_ce hz).intervalIntegrable _ _)
    (_kb hz).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ hθ w hw=>hC (w,θ)
      ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hw).le,by
        rw [uIoc_of_le (by positivity)] at hθ
        exact ⟨hθ.1.le,hθ.2⟩⟩)
    (intervalIntegrable_const)
    (Filter.Eventually.of_forall fun θ _ w hw=>
      _kq (hc (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hw).le)) θ)
  exact hder.2.differentiableAt
theorem _kg:DifferentiableOn ℂ _ai _ax:=
  fun _ hz=> (_fJ hz).differentiableWithinAt
theorem _em:AnalyticOnNhd ℂ _ai _ax:=
  _kg.analyticOnNhd _eC
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Asymptotics
open scoped Topology
namespace AperyMoments
theorem _nr (x:ℝ) :
    IntegrableAtFilter (fun t:ℝ=> ‖t - x‖ ^ (-(1 / 2:ℝ))) (𝓝 x) volume:=by
  have hlocal:LocallyIntegrable (fun t:ℝ=> ‖t‖ ^ (-(1 / 2:ℝ))) volume:=by
    apply locallyIntegrable_of_norm_le_rpow (C:=1) (α:= (1 / 2:ℝ))
      (by simp) (by norm_num)
    · exact Filter.Eventually.of_forall fun t=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _),one_mul]
    · exact (measurable_id.norm.pow measurable_const).aestronglyMeasurable
  obtain ⟨s,hs,hi⟩ :=hlocal 0
  refine ⟨(fun t:ℝ=>t - x) ⁻¹' s, ?_, ?_⟩
  · exact ((continuous_id.sub continuous_const).tendsto x).eventually (by simpa using hs)
  · exact ((measurePreserving_sub_right volume x).integrableOn_comp_preimage
      (MeasurableEquiv.subRight x).measurableEmbedding).mpr hi
theorem _iN {f:ℝ→ℝ} {x f':ℝ}
    (hf:Measurable f) (hd:HasDerivAt f f' x) (hder:f'≠0) (hzero:f x=0) :
    IntegrableAtFilter (fun t=> ‖f t‖ ^ (-(1 / 2:ℝ))) (𝓝 x) volume:=by
  have ht:= (hd.hasDerivAtFilter le_rfl).isTheta_sub hder
  have ht': (fun t=>f t - f x) =Θ[𝓝 x] (fun t=>t - x) :=
    ⟨ht.1.comp_tendsto (tendsto_id.prodMk tendsto_const_pure),
      ht.2.comp_tendsto (tendsto_id.prodMk tendsto_const_pure)⟩
  have hn:=ht'.norm_left.norm_right
  have hp:=hn.rpow (r:= -(1 / 2:ℝ))
    (Filter.Eventually.of_forall fun _=>norm_nonneg _)
    (Filter.Eventually.of_forall fun _=>norm_nonneg _)
  simp only [hzero,sub_zero] at hp
  apply hp.1.integrableAtFilter _ (_nr x)
  exact (hf.norm.pow measurable_const).stronglyMeasurable.stronglyMeasurableAtFilter
theorem _mG {m:ℝ} (hm:1<m) :
    LocallyIntegrable (fun θ:ℝ=> ‖1 - m*Real.sin θ^2‖ ^ (-(1 / 2:ℝ))) volume:=by
  intro θ
  let f:ℝ→ℝ:=fun t=>1 - m*Real.sin t^2
  have hf:Continuous f:=by fun_prop
  by_cases hz:f θ=0
  · apply _iN hf.measurable
      ((((Real.hasDerivAt_sin θ).pow 2).const_mul m).const_sub 1) _ hz
    have hs:Real.sin θ≠0:=by intro h; simp [f,h] at hz
    have hc:Real.cos θ≠0:=by
      intro h
      have htrig:=Real.sin_sq_add_cos_sq θ
      dsimp [f] at hz
      rw [h] at htrig
      nlinarith
    simp only [neg_ne_zero,mul_ne_zero_iff,Nat.reduceSub,pow_one]
    exact ⟨ne_of_gt (by linarith), ⟨⟨by norm_num,hs⟩,hc⟩⟩
  · have ho:IsOpen {t | f t≠0} :=isOpen_ne_fun hf continuous_const
    have hcont:ContinuousOn (fun t=> ‖f t‖ ^ (-(1 / 2:ℝ))) {t | f t≠0} :=
      hf.norm.continuousOn.rpow_const (fun t ht=>Or.inl (norm_ne_zero_iff.mpr ht))
    have hi:=hcont.integrableAt_nhdsWithin (μ:=volume) ho.measurableSet hz
    rwa [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hz)] at hi
 theorem elliptic_cut_majorant_intervalIntegrable {m:ℝ} (hm:1<m) (a b:ℝ) :
    IntervalIntegrable (fun θ:ℝ=> ‖1 - m*Real.sin θ^2‖ ^ (-(1 / 2:ℝ)))
      volume a b:=by
  have hi:= (_mG hm).integrableOn_isCompact
    (k:=uIcc a b) isCompact_uIcc
  exact ⟨hi.mono_set (fun t ht=> ⟨(min_le_left a b).trans ht.1.le,ht.2.trans (le_max_right a b)⟩),
    hi.mono_set (fun t ht=> ⟨(min_le_right a b).trans ht.1.le,ht.2.trans (le_max_left a b)⟩)⟩
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _mI {m:ℝ} (_hm:1<m) :
    Set.Subsingleton {θ:ℝ | θ ∈ Icc 0 (Real.pi / 2) ∧1 - m*Real.sin θ^2=0} :=by
  intro θ hθ φ hφ
  have hsθ:=Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.1
    (hθ.1.2.trans (by linarith [Real.pi_pos]))
  have hsφ:=Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.1
    (hφ.1.2.trans (by linarith [Real.pi_pos]))
  have hsq:Real.sin θ^2=Real.sin φ^2:=by nlinarith [hθ.2,hφ.2]
  have hsin:Real.sin θ=Real.sin φ:=by nlinarith
  exact Real.strictMonoOn_sin.injOn ⟨by linarith [hθ.1.1,Real.pi_pos],hθ.1.2⟩
    ⟨by linarith [hφ.1.1,Real.pi_pos],hφ.1.2⟩ hsin
theorem _dF {m:ℝ} (hm:1<m) :
    ∀ᵐ θ:ℝ,θ ∈ Icc 0 (Real.pi / 2) →1 - m*Real.sin θ^2≠0:=by
  have hzero:= (_mI hm).countable.measure_zero volume
  apply ae_iff.mpr
  simpa only [not_forall,Classical.not_imp,not_not,exists_prop] using hzero
theorem _dz {a:ℝ} (ha:a≠0) (p:ℂ) :
    ContinuousWithinAt (fun z:ℂ=>z^p) {z:ℂ | 0≤z.im} (a:ℂ) :=by
  by_cases hp:0<a
  · exact (continuousAt_cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl hp))).continuousWithinAt
  · have hneg:a<0:=lt_of_le_of_ne (le_of_not_gt hp) ha
    have hlog:=Complex.continuousWithinAt_log_of_re_neg_of_im_zero
      (show (a:ℂ).re<0 from hneg) (show (a:ℂ).im=0 from rfl)
    have he:=Complex.continuous_exp.continuousAt.comp_continuousWithinAt (hlog.mul_const p)
    apply he.congr_of_eventuallyEq
    · filter_upwards [(continuousWithinAt_id (s:= {z:ℂ | 0≤z.im})).tendsto.eventually_ne
        (show (a:ℂ) ≠0 by exact_mod_cast ha)] with z hz
      exact Complex.cpow_def_of_ne_zero hz p
    · exact Complex.cpow_def_of_ne_zero (by exact_mod_cast ha) p
theorem _mK (m ε θ:ℝ) :
    (1 - ((m:ℂ) - Complex.I*ε) * (Real.sin θ:ℂ) ^2).re=
      1 - m*Real.sin θ^2:=by
  rw [←Complex.ofReal_pow]
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.mul_im,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,one_mul,zero_add,sub_zero]
theorem _mJ (m ε θ:ℝ) :
    (1 - ((m:ℂ) - Complex.I*ε) * (Real.sin θ:ℂ) ^2).im=ε*Real.sin θ^2:=by
  rw [←Complex.ofReal_pow]
  simp only [Complex.sub_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,one_mul,zero_add,sub_zero,zero_sub,neg_mul,neg_neg]
theorem _eH (m ε θ:ℝ)
    (hθ:1 - m*Real.sin θ^2≠0) :
    ‖(1 - ((m:ℂ) - Complex.I*ε) * (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ))‖ ≤
      ‖1 - m*Real.sin θ^2‖ ^ (-(1 / 2:ℝ)) :=by
  have hn:=Complex.norm_cpow_real
    (1 - ((m:ℂ) - Complex.I*ε) * (Real.sin θ:ℂ) ^2) (-(1 / 2:ℝ))
  simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hn
  rw [hn]
  apply Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hθ) _ (by norm_num)
  have hr:=Complex.abs_re_le_norm
    (1 - ((m:ℂ) - Complex.I*ε) * (Real.sin θ:ℂ) ^2)
  rw [_mK m ε θ] at hr
  simpa only [Real.norm_eq_abs] using hr
theorem _mL (m θ:ℝ) (hθ:1 - m*Real.sin θ^2≠0) :
    Tendsto (fun ε:ℝ=>
      (1 - ((m:ℂ) - Complex.I*ε) * (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ)))
      (𝓝[>] 0) (𝓝 ((1 - (m:ℂ) * (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ)))) :=by
  have hbase:Tendsto (fun ε:ℝ=>
      1 - ((m:ℂ) - Complex.I*ε) * (Real.sin θ:ℂ) ^2)
      (𝓝[>] 0) (𝓝 ((1 - m*Real.sin θ^2:ℝ) :ℂ)) :=by
    convert (show Continuous (fun ε:ℝ=>
      1 - ((m:ℂ) - Complex.I*ε) * (Real.sin θ:ℂ) ^2) by fun_prop).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds using 1
    push_cast
    simp
  have hwithin:Tendsto (fun ε:ℝ=>
      1 - ((m:ℂ) - Complex.I*ε) * (Real.sin θ:ℂ) ^2)
      (𝓝[>] 0) (𝓝[{z:ℂ | 0≤z.im}] ((1 - m*Real.sin θ^2:ℝ) :ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hbase, ?_⟩
  · convert (_dz hθ (-(1 / 2:ℂ))).tendsto.comp hwithin using 1<;>push_cast<;>rfl
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [_mJ]
    exact mul_nonneg (le_of_lt hε) (sq_nonneg _)
theorem _kj {m:ℝ} (hm:1<m) :
    Tendsto (fun ε:ℝ=>_ai ((m:ℂ) - Complex.I*ε))
      (𝓝[>] 0) (𝓝 (_ai m)) :=by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun θ:ℝ=> ‖1 - m*Real.sin θ^2‖ ^ (-(1 / 2:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hz: (m:ℂ) - Complex.I*ε ∈ _ax:=by
      left
      simpa using ne_of_gt hε
    exact (_ce hz).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro ε
    filter_upwards [_dF hm] with θ hθ hmem
    rw [uIoc_of_le (by positivity)] at hmem
    exact _eH m ε θ (hθ ⟨hmem.1.le,hmem.2⟩)
  · exact elliptic_cut_majorant_intervalIntegrable hm _ _
  · filter_upwards [_dF hm] with θ hθ hmem
    rw [uIoc_of_le (by positivity)] at hmem
    exact _mL m θ (hθ ⟨hmem.1.le,hmem.2⟩)
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _pA (p:ℂ) :Measurable (fun a:ℝ=> (a:ℂ) ^p) :=by
  apply measurable_of_continuousOn_compl_singleton (0:ℝ)
  intro a ha
  exact (Complex.continuousAt_ofReal_cpow_const a p (Or.inr ha)).continuousWithinAt
theorem _dq {m:ℝ} (hm:1<m) :
    IntervalIntegrable (fun θ:ℝ=>
      (1 - (m:ℂ) * (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ))) volume 0 (Real.pi / 2) :=by
  have he θ: (1 - (m:ℂ) * (Real.sin θ:ℂ) ^2) = ((1 - m*Real.sin θ^2:ℝ) :ℂ) :=by
    push_cast; rfl
  have hmeas:Measurable (fun θ:ℝ=>
      (1 - (m:ℂ) * (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ))) :=by
    simp_rw [he]
    exact (_pA _).comp (by fun_prop)
  apply (elliptic_cut_majorant_intervalIntegrable hm 0 (Real.pi / 2)).mono_fun hmeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun θ=>by
    dsimp only
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h:=Complex.norm_cpow_real (1 - (m:ℂ) * (Real.sin θ:ℂ) ^2) (-(1 / 2:ℝ))
    simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at h
    rw [h,he,Complex.norm_real]
theorem _aV {a:ℝ} (ha:0≤a) :
    (a:ℂ) ^ (-(1 / 2:ℂ)) = ((a^ (-(1 / 2:ℝ)) :ℝ) :ℂ) :=by
  have h:=Complex.ofReal_cpow ha (-(1 / 2:ℝ))
  push_cast at h
  exact h.symm
theorem _cI {a:ℝ} (ha:a<0) :
    (a:ℂ) ^ (-(1 / 2:ℂ)) = -Complex.I* (((-a) ^ (-(1 / 2:ℝ)) :ℝ) :ℂ) :=by
  have h:=Complex.cpow_ofReal (a:ℂ) (-(1 / 2:ℝ))
  simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_neg ha,Complex.arg_ofReal_of_neg ha] at h
  rw [show Real.pi* (-(1 / 2:ℝ)) = -(Real.pi / 2) by ring,
    Real.cos_neg,Real.cos_pi_div_two,Real.sin_neg,Real.sin_pi_div_two] at h
  simpa [mul_comm] using h
theorem _hm (a:ℝ) :
    ((a:ℂ) ^ (-(1 / 2:ℂ))).re=
      if 0≤a then a^ (-(1 / 2:ℝ)) else 0:=by
  split_ifs with ha
  · rw [_aV ha,Complex.ofReal_re]
  · rw [_cI (lt_of_not_ge ha)]
    simp
theorem _nn (a:ℝ) :
    ((a:ℂ) ^ (-(1 / 2:ℂ))).im=
      if 0≤a then 0 else -((-a) ^ (-(1 / 2:ℝ))) :=by
  split_ifs with ha
  · rw [_aV ha,Complex.ofReal_im]
  · rw [_cI (lt_of_not_ge ha)]
    simp
theorem _kd {m:ℝ} (hm:1<m) :
    (_ai m).re= ∫ θ in (0:ℝ)..Real.pi / 2,
      if 0≤1 - m*Real.sin θ^2 then (1 - m*Real.sin θ^2) ^ (-(1 / 2:ℝ)) else 0:=by
  change Complex.reCLM (_ai m) =_
  rw [_ai, ←Complex.reCLM.intervalIntegral_comp_comm (_dq hm)]
  apply intervalIntegral.integral_congr
  intro θ _
  change ((1 - (m:ℂ) * (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ))).re=_
  rw [show 1 - (m:ℂ) * (Real.sin θ:ℂ) ^2= ((1 - m*Real.sin θ^2:ℝ) :ℂ) by push_cast; rfl]
  exact _hm _
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _dA (m:ℝ) :ℝ:=Real.arcsin (Real.sqrt m)⁻¹
theorem _gy {m:ℝ} (hm:1<m) :_dA m ∈ Ioo 0 (Real.pi / 2) :=by
  have hs:=Real.sq_sqrt (by linarith:0≤m)
  have hp:=Real.sqrt_nonneg m
  have h1:1<Real.sqrt m:=by nlinarith
  exact ⟨Real.arcsin_pos.mpr (inv_pos.mpr (by linarith)),
    Real.arcsin_lt_pi_div_two.mpr ((inv_lt_one₀ (by linarith)).mpr h1)⟩
theorem _mH {m θ:ℝ} (hm:1<m) (hθ:θ ∈ Icc 0 (Real.pi / 2)) :
    0≤1 - m*Real.sin θ^2↔θ≤_dA m:=by
  have hm0:0<m:=by linarith
  have hr:=Real.sqrt_pos.mpr hm0
  have hs:=Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have h1:1<Real.sqrt m:=by nlinarith [Real.sq_sqrt hm0.le]
  have hk: (Real.sqrt m)⁻¹≤1:= (inv_le_one₀ hr).mpr h1.le
  have hb:0≤1 - m*Real.sin θ^2↔Real.sqrt m*Real.sin θ≤1:=by
    calc
      0≤1 - m*Real.sin θ^2↔m*Real.sin θ^2≤1:=sub_nonneg
      _↔ (Real.sqrt m*Real.sin θ) ^2≤ (1:ℝ) ^2:=by
        rw [mul_pow,Real.sq_sqrt hm0.le,one_pow]
      _↔Real.sqrt m*Real.sin θ≤1:=sq_le_sq₀ (mul_nonneg hr.le hs) zero_le_one
  rw [hb]
  have he:Real.sqrt m*Real.sin θ≤1↔Real.sin θ≤ (Real.sqrt m)⁻¹:=by
    rw [←one_div,le_div_iff₀ hr,mul_comm]
  rw [he, ←Real.sin_arcsin (by linarith [inv_pos.mpr hr]) hk]
  exact Real.strictMonoOn_sin.le_iff_le ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
    (Real.arcsin_mem_Icc _)
theorem _ke {m:ℝ} (hm:1<m) :
    (_ai m).re= ∫ θ in (0:ℝ).._dA m,
      (1 - m*Real.sin θ^2) ^ (-(1 / 2:ℝ)) :=by
  rw [_kd hm]
  calc
    _= ∫ θ in (0:ℝ)..Real.pi / 2,
        {θ | θ≤_dA m}.indicator
          (fun θ=> (1 - m*Real.sin θ^2) ^ (-(1 / 2:ℝ))) θ:=by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le (by positivity)] at hθ
      simp only [Set.indicator,mem_ofPred_eq,_mH hm hθ]
    _=_:=intervalIntegral.integral_indicator
      ⟨(_gy hm).1.le, (_gy hm).2.le⟩
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _gO {m:ℝ} (hm:m<1) :
    _aa m= (1 - m) ^ (-(1 / 2:ℝ)) *_aa (m / (m - 1)) :=by
  have hm1:m - 1<0:=by linarith
  have hparam:m / (m - 1) <1:= (div_lt_one_of_neg hm1).mpr (by linarith)
  have hswap:=intervalIntegral.integral_comp_sub_left
    (fun θ:ℝ=> (1 - m*Real.sin θ^2) ^ (-(1 / 2:ℝ)))
    (a:=0) (b:=Real.pi / 2) (Real.pi / 2)
  simp only [sub_self,sub_zero] at hswap
  unfold _aa
  rw [←hswap, ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [Real.sin_pi_div_two_sub]
  have he:1 - m*Real.cos θ^2=
      (1 - m) * (1 - (m / (m - 1)) *Real.sin θ^2) :=by
    have htrig:=Real.sin_sq_add_cos_sq θ
    have hc:Real.cos θ^2=1 - Real.sin θ^2:=by linarith
    rw [hc]
    field_simp [hm1.ne]
    ring
  rw [he,Real.mul_rpow (by linarith) (_br hparam θ).le]
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _en {m:ℝ} (hm:1<m) :
    (_ai m).re=m^ (-(1 / 2:ℝ)) *_aa m⁻¹:=by
  have hm0:0<m:=by linarith
  have hr:=Real.sqrt_pos.mpr hm0
  have h1:1<Real.sqrt m:=by nlinarith [Real.sq_sqrt hm0.le]
  have hk0:=inv_pos.mpr hr
  have hk1:= (inv_lt_one₀ hr).mpr h1
  have h:=_jE hk0 hk1
  have he (θ:ℝ) :Real.sin θ^2 / ((Real.sqrt m)⁻¹) ^2=m*Real.sin θ^2:=by
    rw [div_eq_mul_inv,inv_pow,inv_inv,Real.sq_sqrt hm0.le,mul_comm]
  simp_rw [he] at h
  rw [_ke hm]
  change (∫ θ in (0:ℝ)..Real.arcsin (Real.sqrt m)⁻¹,
    (1 - m*Real.sin θ^2) ^ (-(1 / 2:ℝ))) =_
  rw [h,inv_pow,Real.sq_sqrt hm0.le,_aF hm0.le]
theorem _no {c:ℝ} (hc:0<c) (b:ℝ) :
    (((-c*b:ℝ) :ℂ) ^ (-(1 / 2:ℂ))).im=
      -(c^ (-(1 / 2:ℝ))) * ((b:ℂ) ^ (-(1 / 2:ℂ))).re:=by
  rw [_nn,_hm]
  by_cases hb:0≤b
  · by_cases hb0:b=0
    · subst b
      norm_num
    · have hbp:0<b:=lt_of_le_of_ne hb (Ne.symm hb0)
      have hn: ¬0≤ -c*b:=not_le.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hbp)
      rw [if_neg hn,if_pos hb,show -(-c*b) =c*b by ring,
        Real.mul_rpow hc.le hb]
      ring
  · have hn:0≤ -c*b:=mul_nonneg_of_nonpos_of_nonpos (by linarith) (le_of_not_ge hb)
    rw [if_pos hn,if_neg hb,mul_zero]
 theorem complexEllipticK_cut_im_parameter_relation {m:ℝ} (hm:1<m) :
    (_ai m).im= -((m - 1) ^ (-(1 / 2:ℝ))) *
      (_ai ((m / (m - 1) :ℝ) :ℂ)).re:=by
  have hc:0<m - 1:=by linarith
  have hμ:1<m / (m - 1) := (lt_div_iff₀ hc).mpr (by linarith)
  let g:ℝ→ℝ:=fun θ=>
    ((1 - ((m / (m - 1) :ℝ) :ℂ) * (Real.sin θ:ℂ)^2) ^ (-(1/2:ℂ))).re
  have hr: (∫ θ in (0:ℝ)..Real.pi/2,g θ) = (_ai ((m/(m-1) :ℝ) :ℂ)).re:=
    Complex.reCLM.intervalIntegral_comp_comm (_dq hμ)
  have hs: (∫ θ in (0:ℝ)..Real.pi/2,g (Real.pi/2-θ)) = ∫ θ in (0:ℝ)..Real.pi/2,g θ:=by
    simpa only [sub_self,sub_zero] using
      intervalIntegral.integral_comp_sub_left g (a:=0) (b:=Real.pi/2) (Real.pi/2)
  change Complex.imCLM (_ai m) =_
  rw [_ai, ←Complex.imCLM.intervalIntegral_comp_comm (_dq hm)]
  calc
    _= ∫ θ in (0:ℝ)..Real.pi/2, -((m-1)^(-(1/2:ℝ))) *g (Real.pi/2-θ) :=by
      apply intervalIntegral.integral_congr
      intro θ _
      have he:1 - m*Real.sin θ^2=
          -(m-1) * (1 - (m/(m-1)) *Real.sin (Real.pi/2-θ)^2) :=by
        rw [Real.sin_pi_div_two_sub]
        have hs:Real.sin θ^2=1 - Real.cos θ^2:=by nlinarith [Real.sin_sq_add_cos_sq θ]
        rw [hs]
        field_simp [hc.ne']
        ring
      have h:=_no hc
        (1 - (m/(m-1)) *Real.sin (Real.pi/2-θ)^2)
      rw [←he] at h
      dsimp [g]
      convert h using 1<;>push_cast<;>rfl
    _= -((m-1)^(-(1/2:ℝ))) * (_ai ((m/(m-1) :ℝ) :ℂ)).re:=by
      rw [intervalIntegral.integral_const_mul,hs,hr]
 theorem complexEllipticK_cut_imaginary_connection {m:ℝ} (hm:1<m) :
    (_ai m).im= -_aa (1 - m) :=by
  have hc:0<m - 1:=by linarith
  have hm0:0<m:=by linarith
  have hμ:1<m / (m - 1) := (lt_div_iff₀ hc).mpr (by linarith)
  rw [complexEllipticK_cut_im_parameter_relation hm,_en hμ]
  have ht:=_gO (m:=1-m) (by linarith)
  have he:1-(1-m) =m:=by ring
  have hp: (1-m)/(1-m-1) = (m/(m-1))⁻¹:=by field_simp [hm0.ne',hc.ne']; ring
  rw [he,hp] at ht
  rw [ht]
  have hprod: (m-1)^(-(1/2:ℝ)) * (m/(m-1))^(-(1/2:ℝ)) =m^(-(1/2:ℝ)) :=by
    rw [←Real.mul_rpow hc.le (div_nonneg hm0.le hc.le)]
    congr 1
    field_simp [hc.ne']
  rw [←hprod]
  ring
theorem _kf {m:ℝ} (hm:1<m) :
    _ai m= ((m^ (-(1/2:ℝ)) *_aa m⁻¹:ℝ) :ℂ) -
      Complex.I* (_aa (1-m) :ℂ) :=by
  apply Complex.ext
  · simpa using _en hm
  · simpa using complexEllipticK_cut_imaginary_connection hm
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _ae (z:ℂ) (t:ℝ) :ℂ:=
  ((t:ℂ) ^2+z) ^ (-(1 / 2:ℂ)) *
    (1+z* (t:ℂ) ^2) ^ (-(1 / 2:ℂ))
def _aD (z:ℂ) :ℂ:=
  ∫ t in Ioi (0:ℝ),_ae z t
theorem _hS {z:ℂ} {δ M:ℝ} (hδ:0<δ)
    (him:z.im≤ -δ) (hM: ‖z‖ ≤M) (t:ℝ) :
    (1+t^2≤ (1+ (1+M) / δ) * ‖(t:ℂ) ^2+z‖) ∧
    (1+t^2≤ (1+ (1+M) / δ) * ‖1+z* (t:ℂ) ^2‖) :=by
  have hM0:0≤M:= (norm_nonneg z).trans hM
  have hAδ:δ≤ ‖(t:ℂ) ^2+z‖ :=by
    have h:=Complex.abs_im_le_norm ((t:ℂ) ^2+z)
    rw [←Complex.ofReal_pow] at h
    simp only [Complex.add_im,Complex.ofReal_im,zero_add] at h
    simpa only [Complex.ofReal_pow] using (by linarith:δ≤ -z.im).trans ((neg_le_abs _).trans h)
  have hBδ:δ*t^2≤ ‖1+z* (t:ℂ) ^2‖ :=by
    have h:=Complex.abs_im_le_norm (1+z* (t:ℂ) ^2)
    rw [←Complex.ofReal_pow] at h
    simp only [Complex.add_im,Complex.one_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add] at h
    have hh:=mul_le_mul_of_nonneg_right (show δ≤ -z.im by linarith) (sq_nonneg t)
    exact hh.trans (by simpa only [neg_mul,Complex.ofReal_pow] using (neg_le_abs (z.im*t^2)).trans h)
  have hA:t^2≤ ‖(t:ℂ) ^2+z‖ +M:=by
    have h:=norm_sub_le ((t:ℂ) ^2+z) z
    simp only [add_sub_cancel_right,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
    exact h.trans (add_le_add le_rfl hM)
  have hB:1≤ ‖1+z* (t:ℂ) ^2‖ +M*t^2:=by
    have h:=norm_sub_le (1+z* (t:ℂ) ^2) (z* (t:ℂ) ^2)
    simp only [add_sub_cancel_right,norm_one,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hM (sq_nonneg t)))
  constructor
  · have h:=mul_le_mul_of_nonneg_left hAδ (show 0≤ (1+M) / δ by positivity)
    have he: (1+M) / δ*δ=1+M:=div_mul_cancel₀ _ hδ.ne'
    rw [he] at h
    nlinarith
  · have h:=mul_le_mul_of_nonneg_left hBδ (show 0≤ (1+M) / δ by positivity)
    have he: (1+M) / δ* (δ*t^2) = (1+M) *t^2:=by field_simp [hδ.ne']
    rw [he] at h
    nlinarith
theorem _hK {z:ℂ} {δ M:ℝ} (hδ:0<δ)
    (him:z.im≤ -δ) (hM: ‖z‖ ≤M) (t:ℝ) :
    ‖_ae z t‖ ≤ (1+ (1+M) / δ) / (1+t^2) :=by
  have hM0:0≤M:= (norm_nonneg z).trans hM
  let C:=1+ (1+M) / δ
  have hC:0<C:=by dsimp [C]; positivity
  have hr:0< (1+t^2) / C:=by positivity
  obtain ⟨hA,hB⟩ :=_hS hδ him hM t
  have ha:=Real.rpow_le_rpow_of_nonpos hr ((div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hA)) (by norm_num: (-(1/2:ℝ)) ≤0)
  have hb:=Real.rpow_le_rpow_of_nonpos hr ((div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hB)) (by norm_num: (-(1/2:ℝ)) ≤0)
  have hnA:=Complex.norm_cpow_real ((t:ℂ)^2+z) (-(1/2:ℝ))
  have hnB:=Complex.norm_cpow_real (1+z*(t:ℂ)^2) (-(1/2:ℝ))
  simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hnA hnB
  rw [_ae,norm_mul,hnA,hnB]
  apply (mul_le_mul ha hb (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hr.le _)).trans_eq
  rw [←Real.rpow_add hr,show -(1/2:ℝ) + -(1/2:ℝ) = -1 by norm_num,
    Real.rpow_neg_one,inv_div]
theorem _cL {z:ℂ} (hz:z.im<0) (t:ℝ) :
    (t:ℂ)^2+z ∈ Complex.slitPlane∧1+z*(t:ℂ)^2 ∈ Complex.slitPlane:=by
  constructor
  · apply Complex.mem_slitPlane_iff.mpr
    right
    rw [←Complex.ofReal_pow]
    simpa only [Complex.add_im,Complex.ofReal_im,zero_add] using hz.ne
  · by_cases ht:t=0
    · subst t
      norm_num [Complex.mem_slitPlane_iff]
    · apply Complex.mem_slitPlane_iff.mpr
      right
      rw [←Complex.ofReal_pow]
      simpa only [Complex.add_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_add] using mul_ne_zero hz.ne (pow_ne_zero 2 ht)
theorem _dK {z:ℂ} (hz:z.im<0) :
    Continuous (_ae z) :=by
  unfold _ae
  apply Continuous.mul
  · exact Continuous.cpow (by fun_prop) continuous_const
      (fun t=> (_cL hz t).1)
  · exact Continuous.cpow (by fun_prop) continuous_const
      (fun t=> (_cL hz t).2)
theorem _dh {z:ℂ} (hz:z.im<0) :
    Integrable (_ae z) volume:=by
  have hi:=integrable_inv_one_add_sq.const_mul (1+ (1+ ‖z‖) / (-z.im))
  apply hi.mono' (_dK hz).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t=>by
    simpa only [div_eq_mul_inv] using _hK (neg_pos.mpr hz) (by simp) (le_refl ‖z‖) t
def _aW (z:ℂ) (t:ℝ) :ℂ:=
  (-(1 / 2:ℂ)) *_ae z t*
    (((t:ℂ)^2+z)⁻¹+ (t:ℂ)^2* (1+z*(t:ℂ)^2)⁻¹)
theorem _oe {z:ℂ} (hz:z.im<0) (t:ℝ) :
    HasDerivAt (fun z=>_ae z t) (_aW z t) z:=by
  obtain ⟨hA,hB⟩ :=_cL hz t
  have ha:= ((hasDerivAt_const z ((t:ℂ)^2)).add (hasDerivAt_id z)).cpow_const
    (c:= -(1/2:ℂ)) hA
  have hb:= (((hasDerivAt_id z).mul_const ((t:ℂ)^2)).const_add 1).cpow_const
    (c:= -(1/2:ℂ)) hB
  have he:_aW z t=
      (-(1/2:ℂ) * (((t:ℂ)^2+z)^(-(1/2:ℂ)-1))) *
        ((1+z*(t:ℂ)^2)^(-(1/2:ℂ))) +
      (((t:ℂ)^2+z)^(-(1/2:ℂ))) *
        (-(1/2:ℂ) * ((1+z*(t:ℂ)^2)^(-(1/2:ℂ)-1)) * (t:ℂ)^2) :=by
    simp only [_aW,_ae,Pi.add_apply,id_eq,zero_add,one_mul,mul_one]
    rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hA),
      Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hB)]
    simp only [Complex.cpow_one,div_eq_mul_inv]
    ring
  rw [he]
  simpa only [_ae,Pi.add_apply,id_eq,zero_add,one_mul,mul_one]
    using ha.fun_mul hb
theorem _od {z:ℂ} (hz:z.im<0) :
    Continuous (_aW z) :=by
  unfold _aW
  apply Continuous.mul
  · exact continuous_const.mul (_dK hz)
  · apply Continuous.add
    · exact Continuous.inv₀ (by fun_prop)
        (fun t=>Complex.slitPlane_ne_zero (_cL hz t).1)
    · apply Continuous.mul (by fun_prop)
      exact Continuous.inv₀ (by fun_prop)
        (fun t=>Complex.slitPlane_ne_zero (_cL hz t).2)
theorem _oc {z:ℂ} {δ M:ℝ} (hδ:0<δ)
    (him:z.im≤ -δ) (hM: ‖z‖ ≤M) (t:ℝ) :
    ‖_aW z t‖ ≤ (1+ (1+M) / δ) ^2 / (1+t^2) :=by
  have hz:z.im<0:=lt_of_le_of_lt him (neg_neg_of_pos hδ)
  let C:=1+ (1+M) / δ
  have hM0:0≤M:= (norm_nonneg z).trans hM
  have hC:0≤C:=by dsimp [C]; positivity
  obtain ⟨hA,hB⟩ :=_hS hδ him hM t
  obtain ⟨hAs,hBs⟩ :=_cL hz t
  have ha: ‖((t:ℂ)^2+z)⁻¹‖ ≤C:=by
    rw [norm_inv,inv_eq_one_div,div_le_iff₀ (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hAs))]
    nlinarith [sq_nonneg t]
  have hb: ‖(t:ℂ)^2* (1+z*(t:ℂ)^2)⁻¹‖ ≤C:=by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_inv,
      ←div_eq_mul_inv,div_le_iff₀ (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hBs))]
    nlinarith [sq_nonneg t]
  have hs:= (norm_add_le (((t:ℂ)^2+z)⁻¹) ((t:ℂ)^2* (1+z*(t:ℂ)^2)⁻¹)).trans
    (add_le_add ha hb)
  have hk:=_hK hδ him hM t
  change ‖_aW z t‖ ≤C^2 / (1+t^2)
  rw [_aW,norm_mul,norm_mul]
  have hp: ‖(-(1 / 2:ℂ))‖ = (1 / 2:ℝ) :=by norm_num
  rw [hp]
  calc
    _≤ (1 / 2:ℝ) * ‖_ae z t‖ * (C+C) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _=C* ‖_ae z t‖ :=by ring
    _≤C* (C / (1+t^2)) :=mul_le_mul_of_nonneg_left hk hC
    _=C^2 / (1+t^2) :=by ring
theorem _nU {z:ℂ} (hz:z.im<0) :
    DifferentiableAt ℂ _aD z:=by
  let δ:= -z.im / 2
  let M:= ‖z‖ +δ
  let C:=1+ (1+M) / δ
  have hδ:0<δ:=by dsimp [δ]; linarith
  have hnear: ∀ w ∈ Metric.ball z δ,w.im≤ -δ∧ ‖w‖ ≤M:=by
    intro w hw
    have hd: ‖w - z‖ <δ:=by simpa only [Metric.mem_ball,dist_eq_norm] using hw
    have hi:= (le_abs_self (w.im - z.im)).trans (Complex.abs_im_le_norm (w-z))
    have hn: ‖w‖ ≤ ‖w-z‖+‖z‖ :=by
      simpa only [sub_add_cancel] using norm_add_le (w-z) z
    constructor
    · dsimp [δ] at hd ⊢
      linarith
    · dsimp [M]
      linarith
  have hd:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=_ae) (F':=_aW)
    (μ:=volume.restrict (Ioi (0:ℝ))) (bound:=fun t=>C^2 / (1+t^2))
    (s:=Metric.ball z δ) (Metric.ball_mem_nhds z hδ)
    (by
      filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
      exact (_dK
        (lt_of_le_of_lt (hnear w hw).1 (neg_neg_of_pos hδ))).aestronglyMeasurable)
    (_dh hz).integrableOn
    (_od hz).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t w hw=>
      _oc hδ (hnear w hw).1 (hnear w hw).2 t)
    (by
      change IntegrableOn (fun t:ℝ=>C^2 / (1+t^2)) (Ioi 0) volume
      simpa only [div_eq_mul_inv] using
        ((integrable_inv_one_add_sq.const_mul (C^2)).integrableOn:
          IntegrableOn (fun t:ℝ=>C^2* (1+t^2)⁻¹) (Ioi 0) volume))
    (Filter.Eventually.of_forall fun t w hw=>_oe
      (lt_of_le_of_lt (hnear w hw).1 (neg_neg_of_pos hδ)) t)
  exact hd.2.differentiableAt
theorem _nT:
    AnalyticOnNhd ℂ _aD {z:ℂ | z.im<0} :=by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt Complex.continuous_im continuous_const)
  intro z hz
  exact (_nU hz).differentiableWithinAt
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _bj (z t:ℝ) :ℝ:=
  (t^2+z) ^ (-(1 / 2:ℝ)) * (1+z*t^2) ^ (-(1 / 2:ℝ))
theorem _dM {z:ℝ} (hz:0<z) (t:ℝ) :
    _ae (z:ℂ) t= (_bj z t:ℂ) :=by
  unfold _ae _bj
  have ha: ((t:ℂ)^2+(z:ℂ)) = ((t^2+z:ℝ):ℂ) :=by push_cast; rfl
  have hb: (1+(z:ℂ)*(t:ℂ)^2) = ((1+z*t^2:ℝ):ℂ) :=by push_cast; rfl
  rw [ha,hb,_aV (by positivity),_aV (by positivity)]
  push_cast
  rfl
theorem _qo {z:ℝ} (hz:0<z) :
    (fun t:ℝ=>Real.arctan (Real.sqrt z*t)) '' Ioi 0=Ioo 0 (Real.pi / 2) :=by
  have hr:=Real.sqrt_pos.mpr hz
  ext θ
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨Real.arctan_pos.mpr (mul_pos hr ht), (Real.arctan_mem_Ioo _).2⟩
  · intro hθ
    refine ⟨Real.tan θ / Real.sqrt z,div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2) hr, ?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ hr.ne']
    exact Real.arctan_tan (by linarith [hθ.1,Real.pi_pos]) hθ.2
theorem _oi {z:ℝ} (hz:0<z) (t:ℝ) :
    (Real.sqrt z / (1+ (Real.sqrt z*t) ^2)) *
      (1 - (1 - z^2) *Real.cos (Real.arctan (Real.sqrt z*t)) ^2) ^ (-(1 / 2:ℝ)) =
      _bj z t:=by
  have ha:0<t^2+z:=by positivity
  have hb:0<1+z*t^2:=by positivity
  have hr:=Real.sqrt_pos.mpr hz
  have hsa:=Real.sqrt_pos.mpr ha
  have hsb:=Real.sqrt_pos.mpr hb
  have hd:1+ (Real.sqrt z*t) ^2=1+z*t^2:=by
    rw [mul_pow,Real.sq_sqrt hz.le]
  rw [Real.cos_arctan,hd,div_pow,one_pow,Real.sq_sqrt hb.le]
  have he:1 - (1 - z^2) * (1 / (1+z*t^2)) =z* (t^2+z) / (1+z*t^2) :=by
    field_simp
    ring
  rw [he,_aF (by positivity),Real.sqrt_div (by positivity),Real.sqrt_mul hz.le]
  unfold _bj
  rw [_aF ha.le,_aF hb.le]
  field_simp [hr.ne',hsa.ne',hsb.ne']
  rw [Real.sq_sqrt hb.le]
theorem _dJ {z:ℝ} (hz:0<z) :
    _aD (z:ℂ) = (_aa (1 - z^2) :ℂ) :=by
  have hr:=Real.sqrt_pos.mpr hz
  let g:ℝ→ℝ:=fun θ=> (1 - (1-z^2)*Real.cos θ^2)^(-(1/2:ℝ))
  have hder t:HasDerivAt (fun t:ℝ=>Real.arctan (Real.sqrt z*t))
      (Real.sqrt z / (1+(Real.sqrt z*t)^2)) t:=by
    have h:= (Real.hasDerivAt_arctan (Real.sqrt z*t)).comp t
      ((hasDerivAt_id t).const_mul (Real.sqrt z))
    rw [show Real.sqrt z / (1+(Real.sqrt z*t)^2) =
      (1 / (1+(Real.sqrt z*t)^2)) * (Real.sqrt z*1) by ring]
    exact h
  have hi:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t (_:t ∈ Ioi (0:ℝ)) => (hder t).hasDerivWithinAt)
    (fun a _ b _ h=>mul_left_cancel₀ hr.ne' (Real.arctan_injective h)) g
  rw [_qo hz] at hi
  have he: (∫ t in Ioi (0:ℝ),_bj z t) =_aa (1-z^2) :=by
    calc
      _= ∫ θ in Ioo (0:ℝ) (Real.pi/2),g θ:=by
        rw [hi]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _
        dsimp only
        rw [abs_of_pos (by positivity:0<Real.sqrt z / (1+(Real.sqrt z*t)^2))]
        exact (_oi hz t).symm
      _= ∫ θ in (0:ℝ)..Real.pi/2,g θ:=by
        rw [intervalIntegral.integral_of_le (by positivity),integral_Ioc_eq_integral_Ioo]
      _=_aa (1-z^2) :=by
        have h:=intervalIntegral.integral_comp_sub_left
          (fun θ:ℝ=> (1-(1-z^2)*Real.sin θ^2)^(-(1/2:ℝ)))
          (a:=0) (b:=Real.pi/2) (Real.pi/2)
        simpa only [g,_aa,sub_self,sub_zero,Real.sin_pi_div_two_sub] using h
  unfold _aD
  simp_rw [_dM hz]
  rw [integral_complex_ofReal,he]
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _hP {c θ:ℝ} (hc:0<c)
    (hθ:θ ∈ Ioo 0 (Real.pi / 2)) :
    ((c - (Real.sqrt c*Real.sin θ) ^2) ^ (-(1 / 2:ℝ)) *
      (1 - c* (Real.sqrt c*Real.sin θ) ^2) ^ (-(1 / 2:ℝ))) *
      (Real.sqrt c*Real.cos θ) =
        (1 - c^2*Real.sin θ^2) ^ (-(1 / 2:ℝ)) :=by
  have hs:0<Real.sqrt c:=Real.sqrt_pos.2 hc
  have hcos:0<Real.cos θ:=Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
  have hsq:=Real.sq_sqrt hc.le
  have hbase:c - (Real.sqrt c*Real.sin θ) ^2=
      (Real.sqrt c*Real.cos θ) ^2:=by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hbase,_aF (sq_nonneg _),Real.sqrt_sq_eq_abs,
    abs_of_pos (mul_pos hs hcos)]
  have harg:1 - c* (Real.sqrt c*Real.sin θ) ^2=
      1 - c^2*Real.sin θ^2:=by rw [mul_pow,hsq]; ring
  rw [harg]
  field_simp
theorem _hN {c:ℝ} (hc:0<c) (_hc1:c<1) :
    (∫ t in (0:ℝ)..Real.sqrt c,
      (c - t^2) ^ (-(1 / 2:ℝ)) *
        (1 - c*t^2) ^ (-(1 / 2:ℝ))) =_aa (c^2) :=by
  have hs:0<Real.sqrt c:=Real.sqrt_pos.2 hc
  have he:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a:= (0:ℝ)) (b:=Real.pi / 2)
    (f:=fun θ=>Real.sqrt c*Real.sin θ)
    (f':=fun θ=>Real.sqrt c*Real.cos θ)
    (g:=fun t=> (c - t^2) ^ (-(1 / 2:ℝ)) *
      (1 - c*t^2) ^ (-(1 / 2:ℝ)))
    (by fun_prop)
    (fun θ _=> (Real.hasDerivAt_sin θ).const_mul _)
    (by
      intro θ hθ
      rw [min_eq_left (by positivity),max_eq_right (by positivity)] at hθ
      exact mul_nonneg hs.le (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩).le)
  simp only [Real.sin_zero,mul_zero,Real.sin_pi_div_two,mul_one] at he
  rw [←he,_aa]
  apply intervalIntegral.integral_congr_ae
  have hne: ∀ᵐ θ:ℝ ∂volume,θ≠Real.pi / 2:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using
      (measure_singleton (Real.pi / 2) :volume {Real.pi / 2} =0)
  filter_upwards [hne] with θ hθne hθ
  rw [uIoc_of_le (by positivity)] at hθ
  exact _hP hc
    ⟨hθ.1,lt_of_le_of_ne hθ.2 hθne⟩
theorem _hO {c:ℝ} (hc:0<c) (hc1:c<1) :
    IntervalIntegrable (fun t=> (c - t^2) ^ (-(1 / 2:ℝ)) *
      (1 - c*t^2) ^ (-(1 / 2:ℝ))) volume 0 (Real.sqrt c) :=by
  have hi:=intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (a:= (0:ℝ)) (b:=Real.pi / 2)
    (f:=fun θ=>Real.sqrt c*Real.sin θ)
    (f':=fun θ=>Real.sqrt c*Real.cos θ)
    (g:=fun t=> (c - t^2) ^ (-(1 / 2:ℝ)) *
      (1 - c*t^2) ^ (-(1 / 2:ℝ)))
    (by fun_prop)
    (fun θ _=> (Real.hasDerivAt_sin θ).const_mul _)
    (by
      intro θ hθ
      rw [min_eq_left (by positivity),max_eq_right (by positivity)] at hθ
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩).le)
  simp only [Real.sin_zero,mul_zero,Real.sin_pi_div_two,mul_one] at hi
  apply hi.mp
  apply (_ch (show c^2<1 by nlinarith)).congr_ae
  have hne: ∀ᵐ θ:ℝ ∂volume,θ≠Real.pi / 2:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using
      (measure_singleton (Real.pi / 2) :volume {Real.pi / 2} =0)
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [hne] with θ hθne hθ
  rw [uIoc_of_le (by positivity)] at hθ
  exact (_hP hc
    ⟨hθ.1,lt_of_le_of_ne hθ.2 hθne⟩).symm
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _aS (c θ:ℝ) :ℝ:=
  Real.sqrt c / Real.sqrt (1 - (1 - c^2) *Real.sin θ^2)
def _bK (c θ:ℝ) :ℝ:=
  Real.sqrt c* (1 - c^2) *Real.sin θ*Real.cos θ /
    ((1 - (1 - c^2) *Real.sin θ^2) *
      Real.sqrt (1 - (1 - c^2) *Real.sin θ^2))
theorem _eV {c:ℝ} (hc:0<c) (θ:ℝ) :
    0<1 - (1 - c^2) *Real.sin θ^2:=
  _br (by nlinarith:1 - c^2<1) θ
theorem _eU {c:ℝ} (hc:0<c) (θ:ℝ) :
    HasDerivAt (_aS c) (_bK c θ) θ:=by
  have hb:=_eV hc θ
  have h:= (hasDerivAt_const θ (Real.sqrt c)).div
    (((hasDerivAt_const θ (1:ℝ)).sub
      (((Real.hasDerivAt_sin θ).pow 2).const_mul (1 - c^2))).sqrt hb.ne')
    (Real.sqrt_pos.2 hb).ne'
  have he:_bK c θ=
      (0*Real.sqrt (1 - (1-c^2)*Real.sin θ^2) -
        Real.sqrt c* ((0 - (1-c^2)*(2*Real.sin θ*Real.cos θ)) /
          (2*Real.sqrt (1 - (1-c^2)*Real.sin θ^2)))) /
        Real.sqrt (1 - (1-c^2)*Real.sin θ^2)^2:=by
    unfold _bK
    simp only [zero_mul,zero_sub]
    rw [Real.sq_sqrt hb.le]
    field_simp
  rw [he]
  change HasDerivAt (fun x:ℝ=>Real.sqrt c / Real.sqrt
    (1 - (1 - c^2) *Real.sin x^2)) _ θ
  convert! h using 1<;>first | rfl | simp [pow_one] | (funext x; rfl)
theorem _hU {c:ℝ} (hc:0<c) :
    Continuous (_aS c) :=
  continuous_iff_continuousAt.mpr fun θ=> (_eU hc θ).continuousAt
theorem _hV {c θ:ℝ} (hc:0<c) (hc1:c<1)
    (hθ:θ ∈ Ioo 0 (Real.pi / 2)) :0≤_bK c θ:=by
  unfold _bK
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by nlinarith))
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])).le)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩).le
  · exact mul_nonneg (_eV hc θ).le (Real.sqrt_nonneg _)
theorem _op {c θ:ℝ} (hc:0<c) (hc1:c<1)
    (hθ:θ ∈ Ioo 0 (Real.pi / 2)) :
    ((_aS c θ^2 - c) ^ (-(1 / 2:ℝ)) *
      (1 - c*_aS c θ^2) ^ (-(1 / 2:ℝ))) *
      _bK c θ=
        (1 - (1 - c^2) *Real.sin θ^2) ^ (-(1 / 2:ℝ)) :=by
  let D:=1 - (1 - c^2) *Real.sin θ^2
  let m:=1 - c^2
  have hD:0<D:=_eV hc θ
  have hm:0<m:=by dsimp [m]; nlinarith
  have hsin:0<Real.sin θ:=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have hcos:0<Real.cos θ:=Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
  have hsqc:=Real.sq_sqrt hc.le
  have hsqD:=Real.sq_sqrt hD.le
  have hsqm:=Real.sq_sqrt hm.le
  have hA:_aS c θ^2 - c=
      c*m*Real.sin θ^2 / D:=by
    unfold _aS
    change (Real.sqrt c / Real.sqrt D) ^2 - c=_
    rw [div_pow,hsqc,hsqD]
    field_simp
    dsimp [D,m]
    ring
  have hB:1 - c*_aS c θ^2=
      m*Real.cos θ^2 / D:=by
    unfold _aS
    change 1 - c* (Real.sqrt c / Real.sqrt D) ^2=_
    rw [div_pow,hsqc,hsqD]
    field_simp
    dsimp [D,m]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hApos:0<c*m*Real.sin θ^2 / D:=by positivity
  have hBpos:0<m*Real.cos θ^2 / D:=by positivity
  rw [hA,hB,_aF hApos.le,_aF hBpos.le,
    Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity:0≤c*m),Real.sqrt_mul hc.le,
    Real.sqrt_mul hm.le,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,
    abs_of_pos hsin,abs_of_pos hcos,_aF hD.le]
  change _* (Real.sqrt c*m*Real.sin θ*Real.cos θ /
    (D*Real.sqrt D)) = (Real.sqrt D)⁻¹
  field_simp
  nlinarith [hsqm]
theorem _dN {c:ℝ} (hc:0<c) :
    _aS c 0=Real.sqrt c∧
    _aS c (Real.pi / 2) = (Real.sqrt c)⁻¹:=by
  constructor
  · simp [_aS]
  · simp only [_aS,Real.sin_pi_div_two,one_pow,mul_one]
    rw [show 1 - (1 - c^2) =c^2 by ring,Real.sqrt_sq hc.le]
    have h:=Real.sq_sqrt hc.le
    have hs:= (Real.sqrt_pos.2 hc).ne'
    field_simp
    nlinarith
theorem _hW {c:ℝ} (hc:0<c) (hc1:c<1) :
    (fun θ=> ((_aS c θ^2 - c) ^ (-(1 / 2:ℝ)) *
      (1 - c*_aS c θ^2) ^ (-(1 / 2:ℝ))) *
      _bK c θ) =ᵐ[volume.restrict (uIoc 0 (Real.pi / 2))]
    (fun θ=> (1 - (1 - c^2) *Real.sin θ^2) ^ (-(1 / 2:ℝ))) :=by
  have hne: ∀ᵐ θ:ℝ ∂volume,θ≠Real.pi / 2:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using
      (measure_singleton (Real.pi / 2) :volume {Real.pi / 2} =0)
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [hne] with θ hθne hθ
  rw [uIoc_of_le (by positivity)] at hθ
  exact _op hc hc1 ⟨hθ.1,lt_of_le_of_ne hθ.2 hθne⟩
theorem _ok {c:ℝ} (hc:0<c) (hc1:c<1) :
    (∫ t in Real.sqrt c..(Real.sqrt c)⁻¹,
      (t^2 - c) ^ (-(1 / 2:ℝ)) *
        (1 - c*t^2) ^ (-(1 / 2:ℝ))) =_aa (1 - c^2) :=by
  have he:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a:= (0:ℝ)) (b:=Real.pi / 2)
    (f:=_aS c) (f':=_bK c)
    (g:=fun t=> (t^2 - c) ^ (-(1 / 2:ℝ)) *
      (1 - c*t^2) ^ (-(1 / 2:ℝ)))
    (_hU hc).continuousOn
    (fun θ _=>_eU hc θ)
    (by
      intro θ hθ
      rw [min_eq_left (by positivity),max_eq_right (by positivity)] at hθ
      exact _hV hc hc1 hθ)
  rw [(_dN hc).1, (_dN hc).2] at he
  rw [←he,_aa]
  exact intervalIntegral.integral_congr_ae_restrict (_hW hc hc1)
theorem _ol {c:ℝ} (hc:0<c) (hc1:c<1) :
    IntervalIntegrable (fun t=> (t^2 - c) ^ (-(1 / 2:ℝ)) *
      (1 - c*t^2) ^ (-(1 / 2:ℝ))) volume (Real.sqrt c) (Real.sqrt c)⁻¹:=by
  have hi:=intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (a:= (0:ℝ)) (b:=Real.pi / 2)
    (f:=_aS c) (f':=_bK c)
    (g:=fun t=> (t^2 - c) ^ (-(1 / 2:ℝ)) *
      (1 - c*t^2) ^ (-(1 / 2:ℝ)))
    (_hU hc).continuousOn
    (fun θ _=>_eU hc θ)
    (by
      intro θ hθ
      rw [min_eq_left (by positivity),max_eq_right (by positivity)] at hθ
      exact _hV hc hc1 hθ)
  rw [(_dN hc).1, (_dN hc).2] at hi
  exact hi.mp ((_ch (show 1 - c^2<1 by nlinarith)).congr_ae
    (_hW hc hc1).symm)
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _dG {a:ℝ} (ha:0<a) :
    (fun t:ℝ=>t⁻¹) '' Ioi a⁻¹=Ioo 0 a:=by
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hu0:0<u:= (inv_pos.2 ha).trans hu
    exact ⟨inv_pos.2 hu0, (inv_lt_comm₀ hu0 ha).2 hu⟩
  · intro ht
    refine ⟨t⁻¹, ?_,inv_inv t⟩
    exact (inv_lt_inv₀ ha ht.1).2 ht.2
theorem _gX {c t:ℝ} (ht:0<t)
    (hA:0<c*t^2 - 1) (hB:0<t^2 - c) :
    |-(t^2)⁻¹| *
      ((c - (t⁻¹) ^2) ^ (-(1 / 2:ℝ)) *
        (1 - c* (t⁻¹) ^2) ^ (-(1 / 2:ℝ))) =
      (t^2 - c) ^ (-(1 / 2:ℝ)) *
        (c*t^2 - 1) ^ (-(1 / 2:ℝ)) :=by
  have heA:c - (t⁻¹) ^2= (c*t^2 - 1) / t^2:=by field_simp
  have heB:1 - c* (t⁻¹) ^2= (t^2 - c) / t^2:=by field_simp
  rw [heA,heB,_aF (by positivity),_aF (by positivity),
    _aF hB.le,_aF hA.le,
    Real.sqrt_div hA.le,Real.sqrt_div hB.le,Real.sqrt_sq ht.le,
    abs_neg,abs_of_pos (by positivity:0< (t^2)⁻¹)]
  field_simp
theorem _cF {c t:ℝ} (hc:0<c) (hc1:c<1)
    (ht: (Real.sqrt c)⁻¹<t) :0<c*t^2 - 1∧0<t^2 - c:=by
  have hs:=Real.sqrt_pos.2 hc
  have hs1:Real.sqrt c<1:=by
    nlinarith [Real.sq_sqrt hc.le]
  have hst:1<Real.sqrt c*t:=by
    have:=mul_lt_mul_of_pos_left ht hs
    simpa only [mul_inv_cancel₀ hs.ne'] using this
  have ht0:0<t:= (inv_pos.2 hs).trans ht
  have hsq:=Real.sq_sqrt hc.le
  have hmul: (Real.sqrt c*t) ^2=c*t^2:=by rw [mul_pow,hsq]
  constructor
  · nlinarith [sq_nonneg (Real.sqrt c*t - 1)]
  · have:1<t:=by nlinarith
    nlinarith
theorem _oo {c:ℝ} (hc:0<c) (hc1:c<1) :
    (∫ t in Ioi (Real.sqrt c)⁻¹,
      (t^2 - c) ^ (-(1 / 2:ℝ)) *
        (c*t^2 - 1) ^ (-(1 / 2:ℝ))) =_aa (c^2) :=by
  have he:=integral_image_eq_integral_abs_deriv_smul
    (s:=Ioi (Real.sqrt c)⁻¹) (f:=fun t:ℝ=>t⁻¹)
    (f':=fun t=> -(t^2)⁻¹) measurableSet_Ioi
    (fun t ht=> (hasDerivAt_inv (ne_of_gt
      ((inv_pos.2 (Real.sqrt_pos.2 hc)).trans ht))).hasDerivWithinAt)
    (fun _ _ _ _ h=>inv_injective h)
    (fun t=> (c - t^2) ^ (-(1 / 2:ℝ)) *
      (1 - c*t^2) ^ (-(1 / 2:ℝ)))
  rw [_dG (Real.sqrt_pos.2 hc)] at he
  have hcongr: (∫ t in Ioi (Real.sqrt c)⁻¹,
      |-(t^2)⁻¹| • ((c - (t⁻¹) ^2) ^ (-(1 / 2:ℝ)) *
        (1 - c* (t⁻¹) ^2) ^ (-(1 / 2:ℝ)))) =
      ∫ t in Ioi (Real.sqrt c)⁻¹,
        (t^2 - c) ^ (-(1 / 2:ℝ)) *
          (c*t^2 - 1) ^ (-(1 / 2:ℝ)) :=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact _gX ((inv_pos.2 (Real.sqrt_pos.2 hc)).trans ht)
      (_cF hc hc1 ht).1 (_cF hc hc1 ht).2
  rw [hcongr] at he
  rw [←he, ←integral_Ioc_eq_integral_Ioo, ←intervalIntegral.integral_of_le
    (Real.sqrt_nonneg c)]
  exact _hN hc hc1
theorem _on {c:ℝ} (hc:0<c) (hc1:c<1) :
    IntegrableOn (fun t=> (t^2 - c) ^ (-(1 / 2:ℝ)) *
      (c*t^2 - 1) ^ (-(1 / 2:ℝ))) (Ioi (Real.sqrt c)⁻¹) :=by
  have hi:=integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s:=Ioi (Real.sqrt c)⁻¹) (f:=fun t:ℝ=>t⁻¹)
    (f':=fun t=> -(t^2)⁻¹) measurableSet_Ioi
    (fun t ht=> (hasDerivAt_inv (ne_of_gt
      ((inv_pos.2 (Real.sqrt_pos.2 hc)).trans ht))).hasDerivWithinAt)
    (fun _ _ _ _ h=>inv_injective h)
    (fun t=> (c - t^2) ^ (-(1 / 2:ℝ)) *
      (1 - c*t^2) ^ (-(1 / 2:ℝ)))
  rw [_dG (Real.sqrt_pos.2 hc)] at hi
  have hfirst:= (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (Real.sqrt_nonneg c)).mp (_hO hc hc1)
  apply (hi.mp hfirst).congr
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall fun t ht=>
    _gX ((inv_pos.2 (Real.sqrt_pos.2 hc)).trans ht)
      (_cF hc hc1 ht).1 (_cF hc hc1 ht).2
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _nq {a:ℝ} (ha:a≤0) :
    (a:ℂ) ^ (-(1 / 2:ℂ)) = -Complex.I* (((-a) ^ (-(1 / 2:ℝ)) :ℝ) :ℂ) :=by
  rcases ha.lt_or_eq with h | rfl
  · exact _cI h
  · norm_num [Complex.zero_cpow,Real.zero_rpow]
theorem _eQ {c t:ℝ} (hc:0<c) (hc1:c<1)
    (ht:t ∈ Icc 0 (Real.sqrt c)) :
    _ae (-c) t= -Complex.I*
      (((c - t^2) ^ (-(1 / 2:ℝ)) *
        (1 - c*t^2) ^ (-(1 / 2:ℝ)) :ℝ) :ℂ) :=by
  have hsq:=Real.sq_sqrt hc.le
  have ht2:t^2≤c:=by nlinarith [Real.sqrt_nonneg c,ht.1,ht.2]
  have hB:0≤1 - c*t^2:=by nlinarith
  unfold _ae
  rw [show (t:ℂ) ^2+ -(c:ℂ) = ((t^2 - c:ℝ) :ℂ) by push_cast; ring,
    show 1+ -(c:ℂ) * (t:ℂ) ^2= ((1 - c*t^2:ℝ) :ℂ) by push_cast; ring,
    _nq (by linarith),_aV hB]
  rw [show -(t^2 - c) =c - t^2 by ring]
  push_cast
  ring
theorem _eR {c t:ℝ} (hc:0<c)
    (ht:t ∈ Icc (Real.sqrt c) (Real.sqrt c)⁻¹) :
    _ae (-c) t=
      (((t^2 - c) ^ (-(1 / 2:ℝ)) *
        (1 - c*t^2) ^ (-(1 / 2:ℝ)) :ℝ) :ℂ) :=by
  have hs:=Real.sqrt_pos.2 hc
  have hsq:=Real.sq_sqrt hc.le
  have ht0:0≤t:=hs.le.trans ht.1
  have hA:0≤t^2 - c:=by nlinarith [ht.1]
  have hst:Real.sqrt c*t≤1:=by
    have h:=mul_le_mul_of_nonneg_left ht.2 hs.le
    simpa only [mul_inv_cancel₀ hs.ne'] using h
  have hB:0≤1 - c*t^2:=by
    have he: (Real.sqrt c*t) ^2=c*t^2:=by rw [mul_pow,hsq]
    nlinarith [mul_nonneg hs.le ht0]
  unfold _ae
  rw [show (t:ℂ) ^2+ -(c:ℂ) = ((t^2 - c:ℝ) :ℂ) by push_cast; ring,
    show 1+ -(c:ℂ) * (t:ℂ) ^2= ((1 - c*t^2:ℝ) :ℂ) by push_cast; ring,
    _aV hA,_aV hB,
    Complex.ofReal_mul]
theorem _eS {c t:ℝ} (hc:0<c) (hc1:c<1)
    (ht: (Real.sqrt c)⁻¹<t) :
    _ae (-c) t= -Complex.I*
      (((t^2 - c) ^ (-(1 / 2:ℝ)) *
        (c*t^2 - 1) ^ (-(1 / 2:ℝ)) :ℝ) :ℂ) :=by
  have h:=_cF hc hc1 ht
  unfold _ae
  rw [show (t:ℂ) ^2+ -(c:ℂ) = ((t^2 - c:ℝ) :ℂ) by push_cast; ring,
    show 1+ -(c:ℂ) * (t:ℂ) ^2= ((1 - c*t^2:ℝ) :ℂ) by push_cast; ring,
    _aV h.2.le,_cI (by linarith [h.1])]
  rw [show -(1 - c*t^2) =c*t^2 - 1 by ring]
  push_cast
  ring
theorem _hQ {c:ℝ} (hc:0<c) (hc1:c<1) :
    IntervalIntegrable (_ae (-c)) volume 0 (Real.sqrt c) ∧
    IntervalIntegrable (_ae (-c)) volume (Real.sqrt c) (Real.sqrt c)⁻¹∧
    IntegrableOn (_ae (-c)) (Ioi (Real.sqrt c)⁻¹) :=by
  have hs:=Real.sqrt_pos.2 hc
  have hs1:Real.sqrt c<1:=by nlinarith [Real.sq_sqrt hc.le]
  have hab:Real.sqrt c≤ (Real.sqrt c)⁻¹:=by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hs).2
    nlinarith
  have hfirst:=_hO hc hc1
  have hmiddle:=_ol hc hc1
  have htail:=_on hc hc1
  constructor
  · apply IntervalIntegrable.congr (fun t ht=> ?_)
      (IntervalIntegrable.const_mul (⟨hfirst.1.ofReal,hfirst.2.ofReal⟩ :
        IntervalIntegrable (fun t=> (((c - t^2) ^ (-(1 / 2:ℝ)) *
          (1 - c*t^2) ^ (-(1 / 2:ℝ)) :ℝ) :ℂ)) volume 0 (Real.sqrt c)) (-Complex.I))
    rw [uIoc_of_le hs.le] at ht
    exact (_eQ hc hc1 ⟨ht.1.le,ht.2⟩).symm
  constructor
  · apply IntervalIntegrable.congr (fun t ht=> ?_)
      (⟨hmiddle.1.ofReal,hmiddle.2.ofReal⟩ :
        IntervalIntegrable (fun t=> (((t^2 - c) ^ (-(1 / 2:ℝ)) *
          (1 - c*t^2) ^ (-(1 / 2:ℝ)) :ℝ) :ℂ)) volume
          (Real.sqrt c) (Real.sqrt c)⁻¹)
    rw [uIoc_of_le hab] at ht
    exact (_eR hc ⟨ht.1.le,ht.2⟩).symm
  · exact IntegrableOn.congr_fun (htail.ofReal.const_mul (-Complex.I))
      (fun t ht=> (_eS hc hc1 ht).symm) measurableSet_Ioi
theorem _eT {c:ℝ} (hc:0<c) (hc1:c<1) :
    IntegrableOn (_ae (-c)) (Ioi (0:ℝ)) :=by
  have hi:=_hQ hc hc1
  have hab:0≤ (Real.sqrt c)⁻¹:=by positivity
  have hf:= (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hi.1.trans hi.2.1)
  rw [←Ioc_union_Ioi_eq_Ioi hab]
  exact hf.union hi.2.2
theorem _hI {c:ℝ} (hc:0<c) (hc1:c<1) :
    _aD (-c) = (_aa (1 - c^2) :ℂ) -
      2*Complex.I* (_aa (c^2) :ℂ) :=by
  have hs:=Real.sqrt_pos.2 hc
  have hs1:Real.sqrt c<1:=by nlinarith [Real.sq_sqrt hc.le]
  have hab:Real.sqrt c≤ (Real.sqrt c)⁻¹:=by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hs).2
    nlinarith
  have hi:=_hQ hc hc1
  have hfirst: (∫ t in (0:ℝ)..Real.sqrt c,_ae (-c) t) =
      -Complex.I* (_aa (c^2) :ℂ) :=by
    calc
      _= ∫ t in (0:ℝ)..Real.sqrt c, -Complex.I*
        (((c - t^2) ^ (-(1 / 2:ℝ)) *
          (1 - c*t^2) ^ (-(1 / 2:ℝ)) :ℝ) :ℂ) :=by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hs.le] at ht
        exact _eQ hc hc1 ht
      _=_:=by rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
        _hN hc hc1]
  have hmiddle: (∫ t in Real.sqrt c..(Real.sqrt c)⁻¹,_ae (-c) t) =
      (_aa (1 - c^2) :ℂ) :=by
    calc
      _= ∫ t in Real.sqrt c..(Real.sqrt c)⁻¹,
        (((t^2 - c) ^ (-(1 / 2:ℝ)) *
          (1 - c*t^2) ^ (-(1 / 2:ℝ)) :ℝ) :ℂ) :=by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hab] at ht
        exact _eR hc ht
      _=_:=by rw [intervalIntegral.integral_ofReal,_ok hc hc1]
  have htail: (∫ t in Ioi (Real.sqrt c)⁻¹,_ae (-c) t) =
      -Complex.I* (_aa (c^2) :ℂ) :=by
    calc
      _= ∫ t in Ioi (Real.sqrt c)⁻¹, -Complex.I*
        (((t^2 - c) ^ (-(1 / 2:ℝ)) *
          (c*t^2 - 1) ^ (-(1 / 2:ℝ)) :ℝ) :ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht=>_eS hc hc1 ht
      _=_:=by rw [integral_const_mul,integral_complex_ofReal,_oo hc hc1]
  unfold _aD
  rw [←intervalIntegral.integral_interval_add_Ioi' (hi.1.trans hi.2.1) hi.2.2,
    ←intervalIntegral.integral_add_adjacent_intervals hi.1 hi.2.1,
    hfirst,hmiddle,htail]
  ring
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
set_option maxHeartbeats 800000 in
theorem _ns {a b:ℝ} (ha:a≠0) (hb:0<b) :
    Tendsto (fun ε:ℝ=> ((a:ℂ) - Complex.I*ε*b) ^ (-(1 / 2:ℂ)))
      (𝓝[>] 0) (𝓝 (starRingEnd ℂ ((a:ℂ) ^ (-(1 / 2:ℂ))))) :=by
  have ht:Tendsto (fun ε:ℝ=> (a:ℂ) +Complex.I*ε*b)
      (𝓝[>] 0) (𝓝[{z:ℂ | 0≤z.im}] (a:ℂ)) :=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · convert (show Continuous (fun ε:ℝ=> (a:ℂ) +Complex.I*ε*b) by
        fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1
      simp
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0<ε at hε
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,
        Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
        zero_mul,one_mul,mul_zero,zero_add,sub_zero]
      positivity
  have hp:= (_dz ha (-(1 / 2:ℂ))).tendsto.comp ht
  have hconj:=Complex.continuous_conj.continuousAt.tendsto.comp hp
  apply hconj.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hz: (a:ℂ) +Complex.I*ε*b ∈ Complex.slitPlane:=by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simpa using (mul_pos hε hb).ne'
  have he:=Complex.conj_cpow ((a:ℂ) +Complex.I*ε*b) (-(1 / 2:ℂ))
    (Complex.slitPlane_arg_ne_pi hz)
  have hreal:starRingEnd ℂ (-(1 / 2:ℂ)) = -(1 / 2:ℂ) :=by
    apply Complex.ext<;>norm_num
  rw [hreal] at he
  simpa [sub_eq_add_neg] using he.symm
set_option maxHeartbeats 800000 in
theorem _eK {a:ℝ} (ha:a≠0) (y:ℝ) :
    ‖((a:ℂ) - Complex.I*y) ^ (-(1 / 2:ℂ))‖ ≤
      ‖(a:ℂ) ^ (-(1 / 2:ℂ))‖ :=by
  have h1:=Complex.norm_cpow_real ((a:ℂ) - Complex.I*y) (-(1 / 2:ℝ))
  have h2:=Complex.norm_cpow_real (a:ℂ) (-(1 / 2:ℝ))
  simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at h1 h2
  rw [h1,h2,Complex.norm_real]
  apply Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr ha) _ (by norm_num)
  simpa using Complex.abs_re_le_norm ((a:ℂ) - Complex.I*y)
set_option maxHeartbeats 800000 in
theorem _of {c:ℝ} (hc:0<c) :
    ∀ᵐ t:ℝ ∂volume.restrict (Ioi 0),t^2 - c≠0∧1 - c*t^2≠0:=by
  have hne (a:ℝ) : ∀ᵐ t:ℝ ∂volume,t≠a:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton a:volume {a} =0)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [hne (Real.sqrt c),hne (Real.sqrt c)⁻¹] with t hta htb ht
  have ht0:0<t:=ht
  have hs:=Real.sqrt_pos.2 hc
  have hsq:=Real.sq_sqrt hc.le
  constructor
  · intro he
    apply hta
    nlinarith
  · intro he
    apply htb
    have hmul:Real.sqrt c*t=1:=by
      have hh: (Real.sqrt c*t) ^2=c*t^2:=by rw [mul_pow,hsq]
      nlinarith [mul_pos hs ht]
    rw [inv_eq_one_div]
    apply (eq_div_iff hs.ne').2
    linarith
set_option maxHeartbeats 800000 in
theorem _hM (c ε t:ℝ)
    (hA:t^2 - c≠0) (hB:1 - c*t^2≠0) :
    ‖_ae (-(c:ℂ) - Complex.I*ε) t‖ ≤
      ‖_ae (-c) t‖ :=by
  unfold _ae
  have hAeq: (t:ℂ) ^2+ (-(c:ℂ) - Complex.I*ε) =
      ((t^2 - c:ℝ) :ℂ) - Complex.I*ε:=by push_cast; ring
  have hBeq:1+ (-(c:ℂ) - Complex.I*ε) * (t:ℂ) ^2=
      ((1 - c*t^2:ℝ) :ℂ) - Complex.I* ((ε*t^2:ℝ) :ℂ) :=by push_cast; ring
  have hA0: (t:ℂ) ^2+ -(c:ℂ) = ((t^2 - c:ℝ) :ℂ) :=by push_cast; ring
  have hB0:1+ -(c:ℂ) * (t:ℂ) ^2= ((1 - c*t^2:ℝ) :ℂ) :=by push_cast; ring
  rw [hAeq,hBeq,hA0,hB0,norm_mul,norm_mul]
  exact mul_le_mul (_eK hA ε)
    (_eK hB (ε*t^2)) (norm_nonneg _) (norm_nonneg _)
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _eJ {a:ℝ} (ha:0<a) (z:ℂ) :
    ((a:ℂ) *z) ^ (-(1 / 2:ℂ)) =
      ((a^ (-(1 / 2:ℝ)) :ℝ) :ℂ) *z^ (-(1 / 2:ℂ)) :=by
  by_cases hz:z=0
  · subst z
    norm_num [Complex.zero_cpow]
  have ha0: (a:ℂ) ≠0:=Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hz),Complex.log_ofReal_mul ha hz,
    add_mul,Complex.exp_add,Complex.ofReal_log ha.le,
    ←Complex.cpow_def_of_ne_zero ha0, ←Complex.cpow_def_of_ne_zero hz,
    _aV ha.le]
theorem _hL (z:ℂ) {t:ℝ} (ht:0<t) :
    |-(t^2)⁻¹| • _ae z t⁻¹=_ae z t:=by
  have ht0: (t:ℂ) ≠0:=Complex.ofReal_ne_zero.mpr ht.ne'
  have hA: ((t⁻¹:ℝ) :ℂ) ^2+z=
      (((t^2)⁻¹:ℝ) :ℂ) * (1+z* (t:ℂ) ^2) :=by
    push_cast
    field_simp
  have hB:1+z* ((t⁻¹:ℝ) :ℂ) ^2=
      (((t^2)⁻¹:ℝ) :ℂ) * ((t:ℂ) ^2+z) :=by
    push_cast
    field_simp
  have hpow: ((t^2)⁻¹) ^ (-(1 / 2:ℝ)) =t:=by
    rw [_aF (by positivity),Real.sqrt_inv,Real.sqrt_sq ht.le,inv_inv]
  unfold _ae
  rw [hA,hB,_eJ (by positivity),
    _eJ (by positivity),hpow,
    abs_neg,abs_of_pos (by positivity:0< (t^2)⁻¹)]
  rw [Complex.real_smul]
  push_cast
  field_simp
theorem _dL (z:ℂ)
    (hi:IntervalIntegrable (_ae z) volume 0 1) :
    IntegrableOn (_ae z) (Ioi (0:ℝ)) :=by
  have hinv:=integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s:=Ioi (1:ℝ)) (f:=fun t:ℝ=>t⁻¹)
    (f':=fun t=> -(t^2)⁻¹) measurableSet_Ioi
    (fun t ht=> (hasDerivAt_inv (ne_of_gt (by linarith [show 1<t from ht] :0<t))).hasDerivWithinAt)
    (fun _ _ _ _ h=>inv_injective h) (_ae z)
  rw [show (fun t:ℝ=>t⁻¹) '' Ioi 1=Ioo 0 1 by
    simpa using _dG (by norm_num: (0:ℝ) <1)] at hinv
  have hfirst:= (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)).mp hi
  have htail:IntegrableOn (_ae z) (Ioi (1:ℝ)) :=
    IntegrableOn.congr_fun (hinv.mp hfirst)
      (fun t ht=>_hL z (by linarith [show 1<t from ht])) measurableSet_Ioi
  rw [←Ioc_union_Ioi_eq_Ioi (by norm_num: (0:ℝ) ≤1)]
  exact hi.1.union htail
theorem _eP {z:ℂ}
    (hi:IntegrableOn (_ae z) (Ioi (0:ℝ))) :
    _aD z=2* ∫ t in (0:ℝ)..1,_ae z t:=by
  have he:=integral_image_eq_integral_abs_deriv_smul
    (s:=Ioi (1:ℝ)) (f:=fun t:ℝ=>t⁻¹)
    (f':=fun t=> -(t^2)⁻¹) measurableSet_Ioi
    (fun t ht=> (hasDerivAt_inv (ne_of_gt (by linarith [show 1<t from ht] :0<t))).hasDerivWithinAt)
    (fun _ _ _ _ h=>inv_injective h) (_ae z)
  rw [show (fun t:ℝ=>t⁻¹) '' Ioi 1=Ioo 0 1 by
    simpa using _dG (by norm_num: (0:ℝ) <1)] at he
  have ht: (∫ t in Ioi (1:ℝ), |-(t^2)⁻¹| • _ae z t⁻¹) =
      ∫ t in Ioi (1:ℝ),_ae z t:=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact _hL z (by linarith [show 1<t from ht])
  rw [ht, ←integral_Ioc_eq_integral_Ioo, ←intervalIntegral.integral_of_le (by norm_num: (0:ℝ) ≤1)] at he
  unfold _aD
  rw [←intervalIntegral.integral_interval_add_Ioi' ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num: (0:ℝ) ≤1)).mpr
      (hi.mono_set Ioc_subset_Ioi_self)) (hi.mono_set (Ioi_subset_Ioi (by norm_num: (0:ℝ) ≤1))),
    ←he]
  ring
theorem _nV {z:ℂ} (hz:z.im<0) :
    _aD z=2* ∫ t in (0:ℝ)..1,_ae z t:=
  _eP (_dh hz).integrableOn
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _bg (z:ℂ) :ℂ:=2* ∫ t in (0:ℝ)..1,_ae z t
theorem _bZ {z:ℂ} (hz:0<z.re) (t:ℝ) :
    (t:ℂ) ^2+z ∈ Complex.slitPlane∧1+z* (t:ℂ) ^2 ∈ Complex.slitPlane:=by
  constructor<;>apply Complex.mem_slitPlane_iff.mpr<;>left
  · rw [←Complex.ofReal_pow]
    simp only [Complex.add_re,Complex.ofReal_re]
    positivity
  · rw [←Complex.ofReal_pow]
    simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    positivity
theorem _cR {z:ℂ} (hz:0<z.re) :
    Continuous (_ae z) :=by
  unfold _ae
  exact (Continuous.cpow (by fun_prop) continuous_const
    (fun t=> (_bZ hz t).1)).mul
    (Continuous.cpow (by fun_prop) continuous_const
      (fun t=> (_bZ hz t).2))
theorem _dg {z:ℂ} (hz:0<z.re) :
    _aD z=_bg z:=
  _eP (_dL z
    ((_cR hz).intervalIntegrable _ _))
theorem _qk {z:ℂ} (hz:0<z.re) (t:ℝ) :
    HasDerivAt (fun z=>_ae z t) (_aW z t) z:=by
  obtain ⟨hA,hB⟩ :=_bZ hz t
  have ha:= ((hasDerivAt_const z ((t:ℂ)^2)).add (hasDerivAt_id z)).cpow_const
    (c:= -(1/2:ℂ)) hA
  have hb:= (((hasDerivAt_id z).mul_const ((t:ℂ)^2)).const_add 1).cpow_const
    (c:= -(1/2:ℂ)) hB
  convert! ha.mul hb using 1<;>try rfl
  · simp only [_aW,_ae,Pi.add_apply,id_eq,zero_add,one_mul,mul_one]
    rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hA),
      Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hB)]
    simp only [Complex.cpow_one,div_eq_mul_inv]
    ring
theorem _iG:
    ContinuousOn (fun p:ℂ × ℝ=>_aW p.1 p.2)
      ({z:ℂ | 0<z.re} ×ˢ univ) :=by
  unfold _aW _ae
  apply ContinuousOn.mul
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.mul
    · exact ContinuousOn.cpow_const (by fun_prop)
        (fun p hp=> (_bZ hp.1 p.2).1)
    · exact ContinuousOn.cpow_const (by fun_prop)
        (fun p hp=> (_bZ hp.1 p.2).2)
  · apply ContinuousOn.add
    · exact ContinuousOn.inv₀ (by fun_prop)
        (fun p hp=>Complex.slitPlane_ne_zero (_bZ hp.1 p.2).1)
    · exact ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop)
        (fun p hp=>Complex.slitPlane_ne_zero (_bZ hp.1 p.2).2))
theorem _qj {z:ℂ} (hz:0<z.re) :
    Continuous (_aW z) :=by
  have h:=_iG.comp
    (show ContinuousOn (fun t:ℝ=> (z,t)) univ by fun_prop)
    (fun _ _=> ⟨hz,mem_univ _⟩)
  exact continuousOn_univ.mp h
theorem _gZ {z:ℂ} (hz:0<z.re) :
    DifferentiableAt ℂ _bg z:=by
  have hopen:IsOpen {z:ℂ | 0<z.re} :=isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨ε,hε,he⟩ :=Metric.isOpen_iff.mp hopen z hz
  have hc:Metric.closedBall z (ε / 2) ⊆ {z:ℂ | 0<z.re} :=
    (Metric.closedBall_subset_ball (by linarith)).trans he
  have hcompact:= (isCompact_closedBall z (ε / 2)).prod
    (isCompact_Icc:IsCompact (Icc (0:ℝ) 1))
  obtain ⟨C,hC⟩ :=hcompact.exists_bound_of_continuousOn
    (_iG.mono (fun p hp=> ⟨hc hp.1,mem_univ _⟩))
  have hd:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=_ae) (F':=_aW) (μ:=volume)
    (bound:=fun _=>C) (a:=0) (b:=1)
    (s:=Metric.ball z (ε / 2)) (Metric.ball_mem_nhds z (by linarith))
    (by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact (_cR hw).aestronglyMeasurable)
    ((_cR hz).intervalIntegrable _ _)
    (_qj hz).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht w hw=>hC (w,t)
      ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hw).le,by
        rw [uIoc_of_le (by norm_num: (0:ℝ) ≤1)] at ht
        exact ⟨ht.1.le,ht.2⟩⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ w hw=>_qk
      (hc (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hw).le)) t)
  exact hd.2.differentiableAt.const_mul 2
theorem _mN:
    AnalyticOnNhd ℂ _bg {z:ℂ | 0<z.re} :=by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro z hz
  exact (_gZ hz).differentiableWithinAt
theorem _ql {z:ℂ} (hz:0<z.re) :
    1 - z^2 ∈ _ax:=by
  by_cases him:z.im=0
  · right
    simp only [Complex.sub_re,Complex.one_re,pow_two,Complex.mul_re,him,mul_zero,sub_zero]
    nlinarith
  · left
    simp only [Complex.sub_im,Complex.one_im,pow_two,Complex.mul_im,zero_sub,neg_ne_zero]
    have hm:=mul_ne_zero hz.ne' him
    intro he
    apply hm
    nlinarith
theorem _oQ:
    AnalyticOnNhd ℂ (fun z:ℂ=>_ai (1 - z^2)) {z:ℂ | 0<z.re} :=by
  intro z hz
  exact (_em (1 - z^2) (_ql hz)).comp (f:=fun z:ℂ=>1 - z^2)
    (show AnalyticAt ℂ (fun z:ℂ=>1 - z^2) z by fun_prop)
theorem _mQ {x:ℝ} (hx:0<x) :
    _bg (x:ℂ) =_ai (1 - (x:ℂ) ^2) :=by
  rw [←_dg hx,_dJ hx,
    show 1 - (x:ℂ) ^2= ((1 - x^2:ℝ) :ℂ) by push_cast; rfl,
    _fL (by nlinarith:1 - x^2<1)]
theorem _nY {z:ℂ} (hz:0<z.re) :
    _aD z=_ai (1 - z^2) :=by
  have he:=_mN.eqOn_of_preconnected_of_mem_closure
    _oQ (convex_halfSpace_re_gt 0).isPreconnected
    (z₀:= (1:ℂ)) (by simp: (1:ℂ) ∈ {z:ℂ | 0<z.re})
  have hclosure: (1:ℂ) ∈ closure
      ({z:ℂ | _bg z=_ai (1 - z^2)} \ {1}) :=by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((1+ε / 2:ℝ) :ℂ), ⟨_mQ (by positivity), ?_⟩, ?_⟩
    · simp only [mem_singleton_iff]
      intro h
      have hreal:=congrArg Complex.re h
      simp only [Complex.ofReal_re,Complex.one_re] at hreal
      linarith
    · rw [dist_comm,dist_eq_norm,show ((1+ε / 2:ℝ) :ℂ) - 1= ((ε / 2:ℝ) :ℂ) by push_cast; ring,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      linarith
  rw [_dg hz]
  exact he hclosure hz
theorem _hH {z:ℂ} (hz:0<z.re) :
    DifferentiableAt ℂ _aD z:=by
  apply (_gZ hz).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
  exact _dg hw
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _cE {m n:ℝ} (hmn:m≤n) (hn:n<1) :_aa m≤_aa n:=by
  apply intervalIntegral.integral_mono (by positivity)
    (_ch (hmn.trans_lt hn)) (_ch hn)
  intro θ
  apply Real.rpow_le_rpow_of_nonpos (_br hn θ) _ (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hmn (sq_nonneg (Real.sin θ))]
theorem _oj {x:ℝ} (hx:0<x) :
    Continuous (_bj x) :=by
  unfold _bj
  apply Continuous.mul
  · exact Continuous.rpow_const (by fun_prop) (fun t=>Or.inl (by positivity))
  · exact Continuous.rpow_const (by fun_prop) (fun t=>Or.inl (by positivity))
theorem _mv {x:ℝ} (hx:0<x) :
    _aa (1 - x^2) =2* ∫ t in (0:ℝ)..1,_bj x t:=by
  have h:=_dg (z:= (x:ℂ)) hx
  rw [_dJ hx,_bg] at h
  simp_rw [_dM hx] at h
  rw [intervalIntegral.integral_ofReal] at h
  exact_mod_cast h
theorem _py {x t:ℝ} (hx:0<x) (ht:0<t) :
    (t^2+x) ^ (-(1 / 2:ℝ)) ≤
      t^ (-(3 / 4:ℝ)) *x^ (-(1 / 8:ℝ)) :=by
  have hA:0<t^2+x:=by positivity
  have hpow:t^6*x≤ (t^2+x) ^4:=by
    have h3:=pow_le_pow_left₀ (sq_nonneg t) (show t^2≤t^2+x by linarith) 3
    have hh:=mul_le_mul h3 (show x≤t^2+x by nlinarith) hx.le (by positivity)
    convert! hh using 1<;>try ring
  have hr:=Real.rpow_le_rpow_of_nonpos (by positivity:0<t^6*x) hpow
    (by norm_num: -(1 / 8:ℝ) ≤0)
  rw [←Real.rpow_natCast_mul hA.le,Real.mul_rpow (by positivity) hx.le,
    ←Real.rpow_natCast_mul ht.le] at hr
  norm_num at hr
  exact hr
theorem _cD {x:ℝ} (hx:0<x) :
    _aa (1 - x^2) ≤8*x^ (-(1 / 8:ℝ)) :=by
  rw [_mv hx]
  have hright:IntervalIntegrable (fun t:ℝ=>
      t^ (-(3 / 4:ℝ)) *x^ (-(1 / 8:ℝ))) volume 0 1:=
    IntervalIntegrable.mul_const (intervalIntegral.intervalIntegrable_rpow' (by norm_num)) _
  have hbound:=intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume)
    (by norm_num: (0:ℝ) ≤1) ((_oj hx).intervalIntegrable _ _) hright
    (fun t ht=>by
      have h1:=_py hx ht.1
      have h2:=Real.rpow_le_rpow_of_nonpos (by norm_num: (0:ℝ) <1)
        (show 1≤1+x*t^2 by nlinarith [mul_nonneg hx.le (sq_nonneg t)])
        (by norm_num: -(1 / 2:ℝ) ≤0)
      rw [Real.one_rpow] at h2
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _)
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg hx.le _))).trans_eq (mul_one _))
  rw [intervalIntegral.integral_mul_const,integral_rpow (Or.inl (by norm_num: (-1:ℝ) < -(3 / 4:ℝ)))] at hbound
  norm_num at hbound
  nlinarith
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _np (a:ℝ) :
    ‖(a:ℂ) ^ (-(1 / 2:ℂ))‖ =
      ((a:ℂ) ^ (-(1 / 2:ℂ))).re - ((a:ℂ) ^ (-(1 / 2:ℂ))).im:=by
  by_cases ha:0≤a
  · rw [_aV ha]
    simp only [Complex.norm_real,Complex.ofReal_re,Complex.ofReal_im,sub_zero,Real.norm_eq_abs]
    exact abs_of_nonneg (Real.rpow_nonneg ha _)
  · have hneg:a<0:=lt_of_not_ge ha
    rw [_cI hneg]
    simp [Complex.norm_real,Real.norm_eq_abs]
    exact Real.rpow_nonneg (by linarith) _
theorem _oM (a:ℝ) :
    ‖(a:ℂ) ^ (-(1 / 2:ℂ))‖ = ‖a‖ ^ (-(1 / 2:ℝ)) :=by
  simpa only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.norm_real] using Complex.norm_cpow_real (a:ℂ) (-(1 / 2:ℝ))
theorem _gW {m:ℝ} (hm:1<m) :
    (∫ θ in (0:ℝ)..Real.pi / 2, ‖1 - m*Real.sin θ^2‖ ^ (-(1 / 2:ℝ))) =
      m^ (-(1 / 2:ℝ)) *_aa m⁻¹+_aa (1 - m) :=by
  let f:ℝ→ℂ:=fun θ=> (1 - (m:ℂ) * (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ))
  have hi:=_dq hm
  have he θ: ‖1 - m*Real.sin θ^2‖ ^ (-(1 / 2:ℝ)) =RCLike.re (f θ) - RCLike.im (f θ) :=by
    rw [←_oM,_np]
    have hbase: ((1 - m*Real.sin θ^2:ℝ) :ℂ) =1 - (m:ℂ) * (Real.sin θ:ℂ) ^2:=by push_cast; rfl
    rw [hbase]
    rfl
  have hire:IntegrableOn f (Ioc 0 (Real.pi / 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hi
  simp_rw [he]
  rw [intervalIntegral.integral_of_le (by positivity: (0:ℝ) ≤Real.pi / 2),
    integral_sub hire.re hire.im,integral_re hire,integral_im hire,
    ←intervalIntegral.integral_of_le (by positivity: (0:ℝ) ≤Real.pi / 2)]
  change (_ai (m:ℂ)).re - (_ai (m:ℂ)).im=_
  rw [_kf hm]
  simp
theorem _ko {m ε:ℝ} (hm:1<m) (hε:0<ε) :
    ‖_ai ((m:ℂ) - Complex.I*ε)‖ ≤
      m^ (-(1 / 2:ℝ)) *_aa m⁻¹+_aa (1 - m) :=by
  have hz: (m:ℂ) - Complex.I*ε ∈ _ax:=by
    left
    simpa using (neg_neg_of_pos hε).ne
  have hi:= (_ce hz).intervalIntegrable (μ:=volume) 0 (Real.pi / 2)
  unfold _ai
  calc
    _≤ ∫ θ in (0:ℝ)..Real.pi / 2,
        ‖(1 - ((m:ℂ) - Complex.I*ε) * (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ))‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by positivity)
    _≤ ∫ θ in (0:ℝ)..Real.pi / 2, ‖1 - m*Real.sin θ^2‖ ^ (-(1 / 2:ℝ)) :=by
      apply intervalIntegral.integral_mono_ae_restrict (by positivity) hi.norm (elliptic_cut_majorant_intervalIntegrable hm _ _)
      filter_upwards [ae_restrict_of_ae (_dF hm),ae_restrict_mem measurableSet_Icc] with θ hθ hmem
      exact _eH m ε θ (hθ hmem)
    _=_:=_gW hm
theorem _kp {m:ℝ} (hm:m<1) (ε:ℝ) :
    ‖_ai ((m:ℂ) - Complex.I*ε)‖ ≤_aa m:=by
  have hz: (m:ℂ) - Complex.I*ε ∈ _ax:=by right; simpa using hm
  have hi:= (_ce hz).intervalIntegrable (μ:=volume) 0 (Real.pi / 2)
  unfold _ai _aa
  calc
    _≤ ∫ θ in (0:ℝ)..Real.pi / 2,
        ‖(1 - ((m:ℂ) - Complex.I*ε) * (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ))‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by positivity)
    _≤_:=by
      apply intervalIntegral.integral_mono (by positivity) hi.norm (_ch hm)
      intro θ
      have hbase:=_br hm θ
      simpa [Real.norm_eq_abs,abs_of_pos hbase] using _eH m ε θ hbase.ne'
theorem _gL {m:ℝ} (hm0:0≤m) (hm1:m<1) :
    _aa m≤ (Real.pi / 2) * (1 - m) ^ (-(1 / 2:ℝ)) :=by
  unfold _aa
  calc
    _≤ ∫ _θ in (0:ℝ)..Real.pi / 2, (1 - m) ^ (-(1 / 2:ℝ)) :=by
      apply intervalIntegral.integral_mono (by positivity) (_ch hm1) intervalIntegrable_const
      intro θ
      apply Real.rpow_le_rpow_of_nonpos (by linarith:0<1 - m)
      · nlinarith [Real.sin_sq_le_one θ]
      · norm_num
    _=_:=by simp
theorem _mt {m:ℝ} (hm:1<m) :
    m^ (-(1 / 2:ℝ)) *_aa m⁻¹+_aa (1 - m) ≤
      (Real.pi / 2) * ((m - 1) ^ (-(1 / 2:ℝ)) +1) :=by
  have hm0:0<m:=by linarith
  have hmi:m⁻¹<1:= (inv_lt_one₀ hm0).mpr hm
  have hp:=_gL (inv_nonneg.mpr hm0.le) hmi
  have hscale:=mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hm0.le (-(1 / 2:ℝ)))
  have he:m^ (-(1 / 2:ℝ)) * (1 - m⁻¹) ^ (-(1 / 2:ℝ)) =
      (m - 1) ^ (-(1 / 2:ℝ)) :=by
    rw [←Real.mul_rpow hm0.le (by linarith:0≤1 - m⁻¹)]
    congr 1
    field_simp
  have hlow:=_cE (show 1 - m≤0 by linarith) (by norm_num: (0:ℝ) <1)
  rw [_gP] at hlow
  have he':m^ (-(1 / 2:ℝ)) * ((Real.pi / 2) * (1 - m⁻¹) ^ (-(1 / 2:ℝ))) =
      (Real.pi / 2) * (m - 1) ^ (-(1 / 2:ℝ)) :=by rw [←he]; ring
  rw [he'] at hscale
  linarith
theorem _km {z:ℂ} (hz:z.re<1) :
    ‖_ai z‖ ≤_aa z.re:=by
  have h:=_kp hz (-z.im)
  have he: (z.re:ℂ) - Complex.I* (-z.im:ℝ) =z:=by apply Complex.ext<;>simp
  rwa [he] at h
theorem _kl {z:ℂ} (hz:z.im<0) (hre:1<z.re) :
    ‖_ai z‖ ≤ (Real.pi / 2) * ((z.re - 1) ^ (-(1 / 2:ℝ)) +1) :=by
  have h:=_ko hre (neg_pos.mpr hz)
  have he: (z.re:ℂ) - Complex.I* (-z.im:ℝ) =z:=by apply Complex.ext<;>simp
  rw [he] at h
  exact h.trans (_mt hre)
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _ba (m:ℝ) :ℝ:=
  if m≤1 then _aa m else m^ (-(1 / 2:ℝ)) *_aa m⁻¹
def _ay (z:ℝ) :ℝ:=_aa (1 - z^2 / 16) / (2*Real.pi^2)
def _ad (z:ℝ) :ℝ:=if |z| <4 then _ay z else 0
def _ah (b w:ℝ) :ℝ:=
  (Real.pi)⁻¹* ∫ θ in (0:ℝ)..Real.pi,_ad (w - b*Real.cos θ)
def _aL (b w:ℝ) :ℝ:=
  (Real.pi)⁻¹* ∫ θ in (0:ℝ)..Real.pi,_ay (w - b*Real.cos θ)
def _bx (b w:ℝ) :ℝ:=
  (Real.pi^3)⁻¹* ∫ u in b..w,
    _ba ((w - u) ^2 / 16) / Real.sqrt (u^2 - b^2)
def _an (α s:ℝ) :ℝ:=Real.sqrt s+α / Real.sqrt s
theorem _dD {m:ℝ} (hm:m≤1) :0≤_aa m:=by
  apply intervalIntegral.integral_nonneg (by positivity)
  intro θ _
  apply Real.rpow_nonneg
  have hs:=Real.sin_sq_le_one θ
  by_cases hm0:0≤m
  · nlinarith [mul_le_mul_of_nonneg_left hs hm0]
  · have h:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hm0) (sq_nonneg (Real.sin θ))
    linarith
theorem _mx {m:ℝ} (hm:0≤m) :0≤_ba m:=by
  unfold _ba
  split_ifs with h
  · exact _dD h
  · have hm1:1<m:=lt_of_not_ge h
    exact mul_nonneg (Real.rpow_nonneg hm _) (_dD (by
      rw [inv_le_one₀ (by positivity)]
      exact hm1.le))
theorem _dI (z:ℝ) :0≤_ay z:=
  div_nonneg (_dD (by nlinarith [sq_nonneg z])) (by positivity)
theorem _bJ (z:ℝ) :0≤_ad z:=by
  unfold _ad
  split_ifs
  · exact _dI z
  · rfl
theorem _hp (z:ℝ) :_ad z≤_ay z:=by
  unfold _ad
  split_ifs
  · rfl
  · exact _dI z
theorem _bw (b w:ℝ) :0≤_ah b w:=by
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg Real.pi_pos.le (fun θ _=>_bJ _)
theorem _kR (b w:ℝ) :0≤_aL b w:=by
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg Real.pi_pos.le (fun θ _=>_dI _)
theorem _kw {b w:ℝ} (hbw:b≤w) :
    0≤_bx b w:=by
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg hbw
  intro u _
  exact div_nonneg (_mx (by positivity)) (Real.sqrt_nonneg _)
theorem _nB:ContinuousOn _ay (Ioi 0) :=by
  apply ContinuousOn.div_const
  apply _gK.comp (by fun_prop)
  intro z hz
  change 1 - z^2 / 16<1
  nlinarith [sq_pos_of_pos (show 0<z from hz)]
theorem _iM {b w:ℝ} (hb:0≤b) (hbw:b<w) :
    Continuous (fun θ:ℝ=>_ay (w - b*Real.cos θ)) :=by
  apply _nB.comp_continuous (by fun_prop)
  intro θ
  change 0<w - b*Real.cos θ
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hb]
theorem _fn {b w:ℝ} (hb:0≤b) (hbw:b<w) :
    _ah b w≤_aL b w:=by
  have hc:=_iM hb hbw
  have hi:=hc.intervalIntegrable (μ:=volume) 0 Real.pi
  have hm:Measurable (fun θ:ℝ=>_ad (w - b*Real.cos θ)) :=by
    apply Measurable.ite
    · exact measurableSet_lt (by fun_prop) measurable_const
    · exact hc.measurable
    · exact measurable_const
  have hs:IntervalIntegrable (fun θ:ℝ=>_ad (w - b*Real.cos θ))
      volume 0 Real.pi:=hi.mono_fun hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ=>by
          dsimp only
          rw [Real.norm_eq_abs,Real.norm_eq_abs,
            abs_of_nonneg (_bJ _),abs_of_nonneg (_dI _)]
          exact _hp _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact intervalIntegral.integral_mono Real.pi_pos.le hs hi (fun θ=>_hp _)
theorem _cP {α s:ℝ} (hα:0≤α) (hs:0<s) (hne:s≠α) :
    2*Real.sqrt α<_an α s:=by
  have hsa:=Real.sq_sqrt hα
  have hss:=Real.sq_sqrt hs.le
  have hsp:=Real.sqrt_pos.mpr hs
  have hne':Real.sqrt s - Real.sqrt α≠0:=by
    intro h
    apply hne
    nlinarith
  have he:_an α s*Real.sqrt s=s+α:=by
    unfold _an
    rw [add_mul,div_mul_cancel₀ _ hsp.ne']
    nlinarith
  nlinarith [sq_pos_of_ne_zero hne']
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _gQ {z:ℂ} (hz:z ∈ Complex.slitPlane) (t:ℝ) :
    (t:ℂ) ^2+z ∈ Complex.slitPlane∧1+z* (t:ℂ) ^2 ∈ Complex.slitPlane:=by
  rcases Complex.mem_slitPlane_iff.mp hz with hre | him
  · exact _bZ hre t
  constructor
  · apply Complex.mem_slitPlane_iff.mpr
    right
    rw [←Complex.ofReal_pow]
    simpa only [Complex.add_im,Complex.ofReal_im,zero_add] using him
  · by_cases ht:t=0
    · subst t
      norm_num [Complex.mem_slitPlane_iff]
    · apply Complex.mem_slitPlane_iff.mpr
      right
      rw [←Complex.ofReal_pow]
      simpa only [Complex.add_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_add] using mul_ne_zero him (pow_ne_zero 2 ht)
theorem _mP:
    ContinuousOn _bg Complex.slitPlane:=by
  rw [continuousOn_iff_continuous_domRestrict]
  unfold _bg
  apply Continuous.mul continuous_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold _ae
  apply Continuous.mul
  · exact Continuous.cpow (by fun_prop) continuous_const
      (fun p=> (_gQ p.1.property p.2).1)
  · exact Continuous.cpow (by fun_prop) continuous_const
      (fun p=> (_gQ p.1.property p.2).2)
theorem _mO {z:ℂ} (hz:z ∈ Complex.slitPlane) :
    ContinuousAt _bg z:=
  _mP.continuousAt (Complex.isOpen_slitPlane.mem_nhds hz)
def _bi (m:ℂ) :ℂ:=Complex.I*Complex.sqrt (m - 1)
theorem _nS (m:ℂ) :1 - _bi m^2=m:=by
  unfold _bi
  rw [mul_pow,Complex.I_sq,Complex.sqrt,Complex.cpow_ofNat_inv_pow]
  ring
theorem _hG {m:ℂ} (hm:m.im<0) :0< (_bi m).re:=by
  have hsq:Complex.sqrt (m - 1) ^2=m - 1:=by
    exact Complex.cpow_ofNat_inv_pow (m - 1) 2
  have him:=congrArg Complex.im hsq
  have hre:0≤ (Complex.sqrt (m - 1)).re:=by
    rw [Complex.sqrt,Complex.cpow_inv_two_re]
    positivity
  simp only [pow_two,Complex.mul_im,Complex.sub_im,Complex.one_im,sub_zero] at him
  simp only [_bi,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
  nlinarith
theorem _nQ {m:ℝ} (hm:1<m) :
    ContinuousAt _bi (m:ℂ) :=by
  unfold _bi
  apply ContinuousAt.const_mul
  apply (Complex.continuousAt_sqrt (Or.inl (by simpa using (show 0≤m - 1 by linarith)))).comp
    (f:=fun z:ℂ=>z - 1)
  fun_prop
theorem _nR {m:ℝ} (hm:1<m) :
    _bi (m:ℂ) ∈ Complex.slitPlane:=by
  apply Complex.mem_slitPlane_iff.mpr
  right
  have he: (_bi (m:ℂ)).im=Real.sqrt (m - 1) :=by
    simp only [_bi,Complex.mul_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,zero_add]
    rw [show (m:ℂ) - 1= ((m - 1:ℝ) :ℂ) by push_cast; rfl,
      Complex.re_sqrt_ofReal]
  rw [he]
  exact (Real.sqrt_pos.2 (by linarith)).ne'
theorem _fK {m:ℂ} (hm:m.im<0) :
    _ai m=_bg (_bi m) :=by
  rw [←_dg (_hG hm),
    _nY (_hG hm),_nS]
theorem _ki {m:ℝ} (hm:1<m) :
    Tendsto _ai (𝓝[{z:ℂ | z.im<0}] (m:ℂ)) (𝓝 (_ai m)) :=by
  have hc:= (_mO
    (_nR hm)).comp (_nQ hm)
  have ht:Tendsto (fun ε:ℝ=>_bg
      (_bi ((m:ℂ) - Complex.I*ε))) (𝓝[>] 0)
      (𝓝 (_bg (_bi (m:ℂ)))) :=by
    apply hc.tendsto.comp
    convert (show Continuous (fun ε:ℝ=> (m:ℂ) - Complex.I*ε) by
      fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1
    simp
  have he:_bg (_bi (m:ℂ)) =_ai m:=by
    apply tendsto_nhds_unique ht
    apply (_kj hm).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact _fK (by simpa using neg_neg_of_pos (show 0<ε from hε))
  rw [←he]
  apply hc.tendsto.mono_left nhdsWithin_le_nhds |>.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (_fK hz).symm
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _am (b:ℝ) (w:ℂ) (v:ℝ) :ℂ:=
  ((w - b) * (v:ℂ) / 4) ^2
def _av (b:ℝ) (w:ℂ) (v:ℝ) :ℂ:=
  ((b* (1+v) :ℝ) :ℂ) +w* ((1 - v:ℝ) :ℂ)
def _al (b:ℝ) (w:ℂ) (v:ℝ) :ℂ:=
  _ai (_am b w v) *_av b w v^ (-(1 / 2:ℂ))
def _ac (v:ℝ) :ℝ:= (1 - v) ^ (-(1 / 2:ℝ))
def _au (b:ℝ) (w:ℂ) :ℂ:=
  ((b:ℂ) - w) * (((b:ℂ) - w) ^ (-(1 / 2:ℂ))) / (Real.pi:ℂ) *
    ∫ v in (0:ℝ)..1,_al b w v* (_ac v:ℂ)
theorem _hT {q:ℂ} (hq:q.im<0) :q^2 ∈ _ax:=by
  by_cases hre:q.re=0
  · right
    simp only [pow_two,Complex.mul_re,hre,zero_mul,zero_sub]
    nlinarith [sq_nonneg q.im]
  · left
    simp only [pow_two,Complex.mul_im]
    intro he
    apply mul_ne_zero hre hq.ne
    nlinarith
theorem _ex {b v:ℝ} {w:ℂ} (hw:w.im<0)
    (hv:v ∈ Icc 0 1) :_am b w v ∈ _ax:=by
  rcases hv.1.eq_or_lt with he | hv0
  · have:v=0:=he.symm
    subst v
    norm_num [_am,_ax]
  · apply _hT
    have hh: (((w - b) * (v:ℂ) / 4) :ℂ).im=w.im*v / 4:=by simp
    rw [hh]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hw hv0) (by norm_num)
theorem _lj {b v:ℝ} (hb:0<b) {w:ℂ} (hw:w.im<0)
    (hv:v ∈ Icc 0 1) :_av b w v ∈ Complex.slitPlane:=by
  rcases hv.2.lt_or_eq with hv1 | rfl
  · apply Complex.mem_slitPlane_iff.mpr
    right
    have hh: (_av b w v).im=w.im* (1 - v) :=by
      simp [_av]
    rw [hh]
    exact (mul_neg_of_neg_of_pos hw (by linarith)).ne
  · apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [_av] using (mul_pos hb (by norm_num: (0:ℝ) <2))
def _aM (b:ℝ) :Set ℂ:=
  {w | w.im<0∨ (-b<w.re∧w.re<b∧ ‖w - b‖ <4)}
theorem _lp (b:ℝ) :IsOpen (_aM b) :=by
  exact (isOpen_lt Complex.continuous_im continuous_const).union
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (show Continuous (fun w:ℂ=> ‖w - (b:ℂ)‖) by fun_prop) continuous_const)))
theorem _gn {b v:ℝ} {w:ℂ}
    (hw: ‖w - b‖ <4) (hv:v ∈ Icc 0 1) :
    _am b w v ∈ _ax:=by
  have hq: ‖(w - b) * (v:ℂ) / 4‖ <1:=by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv.1]
    norm_num
    have hh:=mul_le_of_le_one_right (norm_nonneg (w - b)) hv.2
    linarith
  right
  have hn:=Complex.abs_re_le_norm (_am b w v)
  have hnorm: ‖_am b w v‖ <1:=by
    unfold _am
    rw [norm_pow]
    nlinarith [norm_nonneg ((w - b) * (v:ℂ) / 4)]
  exact (le_abs_self _).trans_lt (hn.trans_lt hnorm)
theorem _dv {b v:ℝ} (hb:0<b) {w:ℂ}
    (hw: -b<w.re) (hv:v ∈ Icc 0 1) :_av b w v ∈ Complex.slitPlane:=by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have he: (_av b w v).re= (b+w.re) * (1 - v) +2*b*v:=by
    simp only [_av,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    ring
  rw [he]
  rcases hv.2.lt_or_eq with hv1 | rfl
  · have hfirst:0< (b+w.re) * (1 - v) :=mul_pos (by linarith) (by linarith)
    nlinarith [mul_nonneg hb.le hv.1]
  · nlinarith
theorem _dw {b v:ℝ} {w:ℂ}
    (hw:w ∈ _aM b) (hv:v ∈ Icc 0 1) :
    _am b w v ∈ _ax:=by
  rcases hw with hw | hw
  · exact _ex hw hv
  · exact _gn hw.2.2 hv
theorem _es {b v:ℝ} (hb:0<b) {w:ℂ}
    (hw:w ∈ _aM b) (hv:v ∈ Icc 0 1) :
    _av b w v ∈ Complex.slitPlane:=by
  rcases hw with hw | hw
  · exact _lj hb hw hv
  · exact _dv hb hw.1 hv
theorem _lB {b:ℝ} {w:ℂ}
    (hw:w ∈ _aM b) : (b:ℂ) - w ∈ Complex.slitPlane:=by
  apply Complex.mem_slitPlane_iff.mpr
  rcases hw with hw | hw
  · right
    simpa using hw.ne
  · left
    simp only [Complex.sub_re,Complex.ofReal_re]
    linarith [hw.2.1]
theorem _lG {b:ℝ} (hb:0<b) :
    ContinuousOn (fun p:ℂ × ℝ=>_al b p.1 p.2)
      (_aM b ×ˢ Icc 0 1) :=by
  unfold _al
  apply ContinuousOn.mul
  · apply _dp.comp
    · unfold _am
      fun_prop
    · intro p hp
      exact _dw hp.1 hp.2
  · apply ContinuousOn.cpow_const
    · unfold _av
      fun_prop
    · intro p hp
      exact _es hb hp.1 hp.2
theorem _gr {b:ℝ} (hb:0<b) {w:ℂ} (hw:w ∈ _aM b) :
    ContinuousOn (_al b w) (Icc 0 1) :=
  (_lG hb).comp (f:=fun v:ℝ=> (w,v))
    (by fun_prop) (fun v hv=> ⟨hw,hv⟩)
theorem _aQ:IntervalIntegrable _ac volume 0 1:=by
  have h:= (intervalIntegral.intervalIntegrable_rpow' (a:= (0:ℝ)) (b:=1)
    (by norm_num: (-1:ℝ) < -(1 / 2:ℝ))).comp_sub_left 1
  change IntervalIntegrable (fun v:ℝ=> (1 - v) ^ (-(1 / 2:ℝ))) volume 0 1
  simpa only [sub_zero,sub_self] using h.symm
theorem _cB {b:ℝ} (hb:0<b) {w:ℂ} (hw:w ∈ _aM b) :
    IntervalIntegrable (fun v=>_al b w v* (_ac v:ℂ)) volume 0 1:=by
  have hi:IntervalIntegrable (fun v=> (_ac v:ℂ)) volume 0 1:=
    ⟨_aQ.1.ofReal,_aQ.2.ofReal⟩
  apply IntervalIntegrable.continuousOn_mul hi
  rw [uIcc_of_le (by norm_num: (0:ℝ) ≤1)]
  exact _gr hb hw
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _cA (b:ℝ) (w:ℂ) (v:ℝ) :ℂ:=
  (deriv _ai (_am b w v) *
    ((w - b) * ((v^2:ℝ) :ℂ) / 8)) *
      _av b w v^ (-(1 / 2:ℂ)) +
  _ai (_am b w v) *
    ((-(1 / 2:ℂ)) *_av b w v^ (-(1 / 2:ℂ) - 1) * ((1 - v:ℝ) :ℂ))
theorem _lx (b v:ℝ) (w:ℂ) :
    HasDerivAt (fun w=>_am b w v)
      ((w - b) * ((v^2:ℝ) :ℂ) / 8) w:=by
  have h:= ((((hasDerivAt_id w).sub_const (b:ℂ)).mul_const (v:ℂ)).div_const 4).pow 2
  convert! h using 1<;>try rfl
  · simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul,id_eq]
    push_cast
    ring
theorem _li (b v:ℝ) (w:ℂ) :
    HasDerivAt (fun w=>_av b w v) ((1 - v:ℝ) :ℂ) w:=by
  unfold _av
  simpa only [one_mul,id_eq] using
    (((hasDerivAt_id w).mul_const ((1 - v:ℝ) :ℂ)).const_add ((b* (1+v) :ℝ) :ℂ))
theorem _lH {b v:ℝ} (hb:0<b) {w:ℂ} (hw:w ∈ _aM b)
    (hv:v ∈ Icc 0 1) :
    HasDerivAt (fun w=>_al b w v) (_cA b w v) w:=by
  have hK:= (_fJ (_dw hw hv)).hasDerivAt.comp w
    (_lx b v w)
  have hB:= (_li b v w).cpow_const
    (c:= -(1 / 2:ℂ)) (_es hb hw hv)
  exact hK.mul hB
theorem _gq {b:ℝ} (hb:0<b) :
    ContinuousOn (fun p:ℂ × ℝ=>_cA b p.1 p.2)
      (_aM b ×ˢ Icc 0 1) :=by
  have hpar:ContinuousOn (fun p:ℂ × ℝ=>_am b p.1 p.2)
      (_aM b ×ˢ Icc 0 1) :=by unfold _am; fun_prop
  have hbase:ContinuousOn (fun p:ℂ × ℝ=>_av b p.1 p.2)
      (_aM b ×ˢ Icc 0 1) :=by unfold _av; fun_prop
  have hmap:MapsTo (fun p:ℂ × ℝ=>_am b p.1 p.2)
      (_aM b ×ˢ Icc 0 1) _ax:=
    fun p hp=>_dw hp.1 hp.2
  have hslit p (hp:p ∈ (_aM b ×ˢ Icc (0:ℝ) 1)) :=
    _es hb hp.1 hp.2
  unfold _cA
  exact ((_em.deriv.continuousOn.comp hpar hmap).mul
    (by fun_prop)).mul (hbase.cpow_const hslit) |>.add
    ((_dp.comp hpar hmap).mul
      ((continuousOn_const.mul (hbase.cpow_const hslit)).mul (by fun_prop)))
theorem _lD {b:ℝ} (hb:0<b) {w:ℂ}
    (hw:w ∈ _aM b) :ContinuousOn (_cA b w) (Icc 0 1) :=
  (_gq hb).comp (f:=fun v:ℝ=> (w,v))
    (by fun_prop) (fun v hv=> ⟨hw,hv⟩)
theorem _lE {b:ℝ} (hb:0<b) {w:ℂ} (hw:w ∈ _aM b) :
    IntervalIntegrable (fun v=>_cA b w v* (_ac v:ℂ)) volume 0 1:=by
  have hi:IntervalIntegrable (fun v=> (_ac v:ℂ)) volume 0 1:=
    ⟨_aQ.1.ofReal,_aQ.2.ofReal⟩
  apply IntervalIntegrable.continuousOn_mul hi
  rw [uIcc_of_le (by norm_num: (0:ℝ) ≤1)]
  exact _lD hb hw
theorem _fT {b:ℝ} (hb:0<b) {w:ℂ} (hw:w ∈ _aM b) :
    DifferentiableAt ℂ (_au b) w:=by
  have hopen:=_lp b
  obtain ⟨ε,hε,he⟩ :=Metric.isOpen_iff.mp hopen w hw
  have hc:Metric.closedBall w (ε / 2) ⊆ _aM b:=
    (Metric.closedBall_subset_ball (by linarith)).trans he
  have hcompact:= (isCompact_closedBall w (ε / 2)).prod
    (isCompact_Icc:IsCompact (Icc (0:ℝ) 1))
  obtain ⟨C,hC⟩ :=hcompact.exists_bound_of_continuousOn
    ((_gq hb).mono (fun p hp=> ⟨hc hp.1,hp.2⟩))
  have hd:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun w v=>_al b w v* (_ac v:ℂ))
    (F':=fun w v=>_cA b w v* (_ac v:ℂ)) (μ:=volume)
    (bound:=fun v=>C* |_ac v|) (a:=0) (b:=1)
    (s:=Metric.ball w (ε / 2)) (Metric.ball_mem_nhds w (by linarith))
    (by
      filter_upwards [hopen.mem_nhds hw] with z hz
      have hi:=_cB hb hz
      rw [intervalIntegrable_iff] at hi
      exact hi.aestronglyMeasurable)
    (_cB hb hw)
    (by
      have hi:=_lE hb hw
      rw [intervalIntegrable_iff] at hi
      exact hi.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v hv z hz=>by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply hC (z,v)
      refine ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz).le, ?_⟩
      rw [uIoc_of_le (by norm_num: (0:ℝ) ≤1)] at hv
      exact ⟨hv.1.le,hv.2⟩)
    (IntervalIntegrable.const_mul _aQ.abs C)
    (Filter.Eventually.of_forall fun v hv z hz=>by
      rw [uIoc_of_le (by norm_num: (0:ℝ) ≤1)] at hv
      exact (_lH hb
        (hc (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz).le)) ⟨hv.1.le,hv.2⟩).mul_const _)
  have hslit:=_lB hw
  have hpow:= ((hasDerivAt_id w).const_sub (b:ℂ)).cpow_const
    (c:= -(1 / 2:ℂ)) hslit
  exact (((differentiableAt_const (b:ℂ)).sub differentiableAt_id).mul hpow.differentiableAt).div_const _ |>.mul hd.2.differentiableAt
theorem _kH {b:ℝ} (hb:0<b) :
    AnalyticOnNhd ℂ (_au b) {w:ℂ | w.im<0} :=by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt Complex.continuous_im continuous_const)
  intro w hw
  exact (_fT hb (Or.inl hw)).differentiableWithinAt
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
def _bE (b w:ℝ) :ℝ:=
  (b - w) * (b - w) ^ (-(1 / 2:ℝ)) / Real.pi*
    ∫ v in (0:ℝ)..1,
      _aa (((w - b) *v / 4) ^2) *
        (b* (1+v) +w* (1 - v)) ^ (-(1 / 2:ℝ)) *_ac v
theorem _gj {b w:ℝ} (hb2:b≤2)
    (hl: -b<w) (hr:w<b) : (w:ℂ) ∈ _aM b:=by
  right
  refine ⟨hl,hr, ?_⟩
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith:w - b<0)]
  linarith
theorem _lI {b w v:ℝ} (hb:0<b) (hb2:b≤2)
    (hl: -b<w) (hr:w<b) (hv:v ∈ Icc 0 1) :
    _al b (w:ℂ) v=
      ((_aa (((w - b) *v / 4) ^2) *
        (b* (1+v) +w* (1 - v)) ^ (-(1 / 2:ℝ)) :ℝ) :ℂ) :=by
  have hp:_am b (w:ℂ) v= ((((w - b) *v / 4) ^2:ℝ) :ℂ) :=by
    unfold _am
    push_cast
    rfl
  have hB:_av b (w:ℂ) v= ((b* (1+v) +w* (1 - v) :ℝ) :ℂ) :=by
    unfold _av
    push_cast
    rfl
  have hm:=_dw (_gj hb2 hl hr) hv
  rw [hp] at hm
  have hm1: ((w - b) *v / 4) ^2<1:=hm.resolve_left (by simp only [Complex.ofReal_im,ne_eq,not_not])
  have hbase:=Complex.mem_slitPlane_iff.mp (_dv (w:= (w:ℂ)) hb hl hv)
  rw [hB] at hbase
  have hb0:0<b* (1+v) +w* (1 - v) :=hbase.resolve_right (by simp)
  unfold _al
  rw [hp,hB,_fL hm1,_aV hb0.le,Complex.ofReal_mul]
theorem _kJ {b w:ℝ} (hb:0<b) (hb2:b≤2)
    (hl: -b<w) (hr:w<b) :
    _au b (w:ℂ) = (_bE b w:ℂ) :=by
  unfold _au _bE
  rw [←Complex.ofReal_sub,_aV (by linarith:0≤b - w)]
  have he: (∫ v in (0:ℝ)..1,_al b (w:ℂ) v* (_ac v:ℂ)) =
      ((∫ v in (0:ℝ)..1,
        _aa (((w - b) *v / 4) ^2) *
          (b* (1+v) +w* (1 - v)) ^ (-(1 / 2:ℝ)) *_ac v:ℝ) :ℂ) :=by
    rw [←intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (by norm_num: (0:ℝ) ≤1)] at hv
    dsimp only
    rw [_lI hb hb2 hl hr hv,Complex.ofReal_mul]
    push_cast
    rfl
  rw [he]
  push_cast
  rfl
theorem _kI {b w:ℝ} (hb:0<b) (hb2:b≤2)
    (hl: -b<w) (hr:w<b) :
    Tendsto (_au b) (𝓝[{z:ℂ | z.im<0}] (w:ℂ))
      (𝓝 (_bE b w:ℂ)) :=by
  rw [←_kJ hb hb2 hl hr]
  exact (_fT hb
    (_gj hb2 hl hr)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
def _cg (b:ℝ) :Set ℂ:= {w | -b<w.re∧ ‖w - b‖ <4}
theorem _lF (b:ℝ) :IsOpen (_cg b) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (show Continuous (fun w:ℂ=> ‖w - (b:ℂ)‖) by fun_prop) continuous_const)
theorem _dy {b:ℝ} (hb:0<b) :
    ContinuousOn (fun p:ℂ × ℝ=>_al b p.1 p.2)
      (_cg b ×ˢ Icc 0 1) :=by
  unfold _al
  apply ContinuousOn.mul
  · apply _dp.comp
    · unfold _am
      fun_prop
    · intro p hp
      exact _gn hp.1.2 hp.2
  · apply ContinuousOn.cpow_const
    · unfold _av
      fun_prop
    · intro p hp
      exact _dv hb hp.1.1 hp.2
theorem _lM {b:ℝ} (hb:0<b) {w:ℂ}
    (hw:w ∈ _cg b) :
    ContinuousAt (fun z:ℂ=> ∫ v in (0:ℝ)..1,
      _al b z v* (_ac v:ℂ)) w:=by
  have hopen:=_lF b
  obtain ⟨ε,hε,he⟩ :=Metric.isOpen_iff.mp hopen w hw
  have hc:closedBall w (ε / 2) ⊆ _cg b:=
    (closedBall_subset_ball (by linarith)).trans he
  have hcompact:= (isCompact_closedBall w (ε / 2)).prod (isCompact_Icc:IsCompact (Icc (0:ℝ) 1))
  obtain ⟨C,hC⟩ :=hcompact.exists_bound_of_continuousOn
    ((_dy hb).mono (fun p hp=> ⟨hc hp.1,hp.2⟩))
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun v=>C* |_ac v|)
  · filter_upwards [hopen.mem_nhds hw] with z hz
    have hcont:ContinuousOn (_al b z) (Icc 0 1) :=
      (_dy hb).comp (f:=fun v:ℝ=> (z,v))
        (by fun_prop) (fun v hv=> ⟨hz,hv⟩)
    have hi:IntervalIntegrable (fun v=> (_ac v:ℂ)) volume 0 1:=
      ⟨_aQ.1.ofReal,_aQ.2.ofReal⟩
    have hprod:=IntervalIntegrable.continuousOn_mul hi
      (by simpa only [uIcc_of_le (by norm_num: (0:ℝ) ≤1)] using hcont)
    exact hprod.def'.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds w (by linarith:0<ε / 2)] with z hz
    apply Eventually.of_forall
    intro v hv
    rw [uIoc_of_le (by norm_num: (0:ℝ) ≤1)] at hv
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact hC (z,v) ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz).le,hv.1.le,hv.2⟩
  · exact IntervalIntegrable.const_mul _aQ.abs C
  · apply Eventually.of_forall
    intro v hv
    rw [uIoc_of_le (by norm_num: (0:ℝ) ≤1)] at hv
    have hcont:ContinuousOn (fun z:ℂ=>_al b z v) (_cg b) :=
      (_dy hb).comp (f:=fun z:ℂ=> (z,v))
        (by fun_prop) (fun z hz=> ⟨hz,hv.1.le,hv.2⟩)
    exact (hcont.continuousAt (hopen.mem_nhds hw)).tendsto.mul_const _
theorem _kO {b w:ℝ} (hb:0<b)
    (hw:b<w) (hw4:w<b+4) :
    Tendsto (_au b) (𝓝[{z:ℂ | z.im<0}] (w:ℂ))
      (𝓝 (_au b (w:ℂ))) :=by
  have hdisk: (w:ℂ) ∈ _cg b:=by
    constructor
    · simpa using (show -b<w by linarith)
    · rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hw)]
      linarith
  have hbase:Tendsto (fun z:ℂ=> (b:ℂ) - z)
      (𝓝[{z:ℂ | z.im<0}] (w:ℂ))
      (𝓝[{z:ℂ | 0≤z.im}] ((b - w:ℝ) :ℂ)) :=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_sub] using
        (show ContinuousAt (fun z:ℂ=> (b:ℂ) - z) (w:ℂ) by fun_prop).tendsto.mono_left (nhdsWithin_le_nhds (s:= {z:ℂ | z.im<0}))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using (neg_pos.mpr hz).le
  have hp:= (_dz (by linarith:b - w≠0) (-(1 / 2:ℂ))).tendsto.comp hbase
  have hi:= (_lM hb hdisk).tendsto.mono_left (nhdsWithin_le_nhds (s:= {z:ℂ | z.im<0}))
  have hbse:= (show ContinuousAt (fun z:ℂ=> (b:ℂ) - z) (w:ℂ) by fun_prop).tendsto.mono_left (nhdsWithin_le_nhds (s:= {z:ℂ | z.im<0}))
  have h:= ((hbse.mul hp).div_const (Real.pi:ℂ)).mul hi
  unfold _au
  simpa only [Complex.ofReal_sub,Function.comp_def] using h
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _iI {b:ℝ} (hb:0<b) :
    (fun θ:ℝ=>b*Real.cos θ) '' Ioo 0 Real.pi=Ioo (-b) b:=by
  ext u
  constructor
  · rintro ⟨θ,hθ,rfl⟩
    have hlow:=Real.strictAntiOn_cos ⟨hθ.1.le,hθ.2.le⟩ ⟨Real.pi_pos.le,le_rfl⟩ hθ.2
    have hhigh:=Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨hθ.1.le,hθ.2.le⟩ hθ.1
    simp only [Real.cos_pi,Real.cos_zero] at hlow hhigh
    constructor<;>nlinarith
  · intro hu
    have hlow: -1<u / b:= (lt_div_iff₀ hb).2 (by linarith [hu.1])
    have hhigh:u / b<1:= (div_lt_iff₀ hb).2 (by linarith [hu.2])
    refine ⟨Real.arccos (u / b), ⟨Real.arccos_pos.2 hhigh,Real.arccos_lt_pi.2 hlow⟩, ?_⟩
    dsimp only
    rw [Real.cos_arccos hlow.le hhigh.le]
    field_simp
theorem _iJ {b θ:ℝ} (hb:0<b) (hθ:θ ∈ Ioo 0 Real.pi) :
    Real.sqrt (b^2 - (b*Real.cos θ) ^2) =b*Real.sin θ:=by
  have he:b^2 - (b*Real.cos θ) ^2= (b*Real.sin θ) ^2:=by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [he,Real.sqrt_sq (mul_nonneg hb.le (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)]
theorem _fy {b:ℝ} (hb:0<b) (F:ℝ→ℂ) :
    (∫ u in Ioo (-b) b, (Real.sqrt (b^2 - u^2))⁻¹ • F u) =
      ∫ θ in (0:ℝ)..Real.pi,F (b*Real.cos θ) :=by
  have he:=integral_image_eq_integral_abs_deriv_smul
    (s:=Ioo (0:ℝ) Real.pi) (f:=fun θ:ℝ=>b*Real.cos θ)
    (f':=fun θ=>b* -Real.sin θ) measurableSet_Ioo
    (fun θ _=> ((Real.hasDerivAt_cos θ).const_mul b).hasDerivWithinAt)
    (fun θ hθ φ hφ heq=>Real.strictAntiOn_cos.injOn
      ⟨hθ.1.le,hθ.2.le⟩ ⟨hφ.1.le,hφ.2.le⟩ (mul_left_cancel₀ hb.ne' heq))
    (fun u=> (Real.sqrt (b^2 - u^2))⁻¹ • F u)
  rw [_iI hb] at he
  rw [he,intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  have hs:=Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  dsimp only
  rw [_iJ hb hθ,abs_of_neg (mul_neg_of_pos_of_neg hb (neg_neg_of_pos hs)),
    mul_neg,neg_neg,smul_smul,mul_inv_cancel₀ (mul_pos hb hs).ne',one_smul]
theorem _fx {b:ℝ} (hb:0<b) (F:ℝ→ℂ) :
    IntegrableOn (fun u=> (Real.sqrt (b^2 - u^2))⁻¹ • F u) (Ioo (-b) b) ↔
      IntervalIntegrable (fun θ=>F (b*Real.cos θ)) volume 0 Real.pi:=by
  have hi:=integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s:=Ioo (0:ℝ) Real.pi) (f:=fun θ:ℝ=>b*Real.cos θ)
    (f':=fun θ=>b* -Real.sin θ) measurableSet_Ioo
    (fun θ _=> ((Real.hasDerivAt_cos θ).const_mul b).hasDerivWithinAt)
    (fun θ hθ φ hφ heq=>Real.strictAntiOn_cos.injOn
      ⟨hθ.1.le,hθ.2.le⟩ ⟨hφ.1.le,hφ.2.le⟩ (mul_left_cancel₀ hb.ne' heq))
    (fun u=> (Real.sqrt (b^2 - u^2))⁻¹ • F u)
  rw [_iI hb] at hi
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
  apply hi.trans
  apply integrableOn_congr_fun _ measurableSet_Ioo
  intro θ hθ
  have hs:=Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  dsimp only
  rw [_iJ hb hθ,abs_of_neg (mul_neg_of_pos_of_neg hb (neg_neg_of_pos hs)),
    mul_neg,neg_neg,smul_smul,mul_inv_cancel₀ (mul_pos hb hs).ne',one_smul]
theorem _jC {b:ℝ} (hb:0<b) (F:ℝ→ℝ) :
    (∫ u in Ioo (-b) b, (Real.sqrt (b^2 - u^2))⁻¹*F u) =
      ∫ θ in (0:ℝ)..Real.pi,F (b*Real.cos θ) :=by
  have h:=_fy hb (fun u=> (F u:ℂ))
  simp_rw [Complex.real_smul, ←Complex.ofReal_mul] at h
  rw [integral_complex_ofReal,intervalIntegral.integral_ofReal] at h
  exact_mod_cast h
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _jT {b w v:ℝ} (hb:0<b)
    (hl: -b<w) (hr:w<b) (hv:v ∈ Ioo 0 1) :
    (b - w) * (_aa ((w - (w+ (b - w) *v)) ^2 / 16) /
      Real.sqrt (b^2 - (w+ (b - w) *v) ^2)) =
    (b - w) * (b - w) ^ (-(1 / 2:ℝ)) *
      (_aa (((w - b) *v / 4) ^2) *
        (b* (1+v) +w* (1 - v)) ^ (-(1 / 2:ℝ)) *_ac v) :=by
  have ha:0<b - w:=sub_pos.mpr hr
  have hc:0<b* (1+v) +w* (1 - v) :=by
    have:=mul_pos (by linarith:0<b+w) (by linarith [hv.2] :0<1 - v)
    nlinarith [mul_pos hb hv.1]
  have hd:0<1 - v:=by linarith [hv.2]
  have he:b^2 - (w+ (b - w) *v) ^2=
      ((b - w) * (1 - v)) * (b* (1+v) +w* (1 - v)) :=by ring
  have hp: (w - (w+ (b - w) *v)) ^2 / 16= (((w - b) *v / 4) ^2) :=by ring
  rw [hp,div_eq_mul_inv, ←_aF (by rw [he]; positivity),he,
    Real.mul_rpow (mul_nonneg ha.le hd.le) hc.le,Real.mul_rpow ha.le (by linarith [hv.2])]
  unfold _ac
  ring
theorem _jS {b w:ℝ} (hb:0<b)
    (hl: -b<w) (hr:w<b) :
    _bE b w=Real.pi⁻¹* ∫ u in w..b,
      _aa ((w - u) ^2 / 16) / Real.sqrt (b^2 - u^2) :=by
  have he:=intervalIntegral.smul_integral_comp_add_mul
    (a:= (0:ℝ)) (b:=1)
    (fun u:ℝ=>_aa ((w - u) ^2 / 16) / Real.sqrt (b^2 - u^2)) (b - w) w
  simp only [smul_eq_mul,mul_zero,add_zero,mul_one,add_sub_cancel] at he
  rw [←he, ←intervalIntegral.integral_const_mul]
  have hi: (∫ v in (0:ℝ)..1, (b - w) *
      (_aa ((w - (w+ (b - w) *v)) ^2 / 16) /
        Real.sqrt (b^2 - (w+ (b - w) *v) ^2))) =
      (b - w) * (b - w) ^ (-(1 / 2:ℝ)) *
        ∫ v in (0:ℝ)..1,_aa (((w - b) *v / 4) ^2) *
          (b* (1+v) +w* (1 - v)) ^ (-(1 / 2:ℝ)) *_ac v:=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (by norm_num: (0:ℝ) ≤1)]
    have hne: ∀ᵐ v:ℝ ∂volume,v≠1:=by
      apply ae_iff.mpr
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (1:ℝ) :volume {(1:ℝ)} =0)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hne] with v hv hv1
    exact _jT hb hl hr ⟨hv.1,lt_of_le_of_ne hv.2 hv1⟩
  rw [hi]
  unfold _bE
  ring
theorem _jR {b w:ℝ} (hb:0<b)
    (hl: -b<w) (hr:w<b) :
    _bE b w=Real.pi⁻¹* ∫ θ in (0:ℝ)..Real.pi,
      (Ioi w).indicator (fun u=>_aa ((w - u) ^2 / 16)) (b*Real.cos θ) :=by
  rw [_jS hb hl hr, ←_jC hb]
  congr 1
  rw [intervalIntegral.integral_of_le hr.le,integral_Ioc_eq_integral_Ioo]
  have hi: (fun u:ℝ=> (Real.sqrt (b^2 - u^2))⁻¹*
      (Ioi w).indicator (fun u=>_aa ((w - u) ^2 / 16)) u) =
      (Ioi w).indicator (fun u=>_aa ((w - u) ^2 / 16) /
        Real.sqrt (b^2 - u^2)) :=by
    funext u
    by_cases hu:u ∈ Ioi w<;>simp [hu,div_eq_mul_inv,mul_comm]
  rw [hi,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have hs:Ioi w ∩ Ioo (-b) b=Ioo w b:=by
    ext u
    simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
    constructor
    · rintro ⟨hu,hu'⟩
      exact ⟨hu,hu'.2⟩
    · intro hu
      exact ⟨hu.1,lt_trans hl hu.1,hu.2⟩
  rw [hs]
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _ab (b:ℝ) (w:ℂ) :ℝ:=
  Real.sqrt ((w.re - b) ^2 - w.im^2) / 4
theorem _lz (b v:ℝ) (w:ℂ) :
    (_am b w v).re= ((w.re - b) ^2 - w.im^2) *v^2 / 16:=by
  unfold _am
  rw [pow_two]
  simp [Complex.mul_re,Complex.mul_im]
  ring
theorem _ly (b v:ℝ) (w:ℂ) :
    (_am b w v).im= (w.re - b) *w.im*v^2 / 8:=by
  unfold _am
  rw [pow_two]
  simp [Complex.mul_re,Complex.mul_im]
  ring
theorem _lA {b:ℝ} {w:ℂ}
    (hw:0≤ (w.re - b) ^2 - w.im^2) (v:ℝ) :
    (_am b w v).re= (_ab b w*v) ^2:=by
  rw [_lz]
  unfold _ab
  rw [mul_pow,div_pow,Real.sq_sqrt hw]
  ring
theorem _cw (b:ℝ) :Continuous (_ab b) :=by
  unfold _ab
  fun_prop
theorem _cx {b w:ℝ} (hw:b≤w) :
    _ab b (w:ℂ) = (w - b) / 4:=by
  simp only [_ab,Complex.ofReal_re,Complex.ofReal_im,zero_pow (by norm_num: (2:ℕ) ≠0),sub_zero,
    Real.sqrt_sq (sub_nonneg.mpr hw)]
theorem _gl {b:ℝ} {w:ℂ}
    (hw:0< (w.re - b) ^2 - w.im^2) (v:ℝ) :
    (_am b w (v / _ab b w)).re=v^2:=by
  have hA:_ab b w≠0:=ne_of_gt (by unfold _ab; positivity)
  rw [_lA hw.le]
  congr 1
  field_simp
theorem _gp {b:ℝ} {w:ℂ}
    (hw:0< (w.re - b) ^2 - w.im^2) (v:ℝ) :
    (_am b w ((1+ (_ab b w - 1) *v) / _ab b w)).re=
      (1+ (_ab b w - 1) *v) ^2:=by
  exact _gl hw _
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _cv (v:ℝ) :ℝ:=
  v^ (-(1 / 2:ℝ)) * (1 - v) ^ (-(1 / 2:ℝ))
theorem _ll:
    IntervalIntegrable _cv volume 0 1:=by
  have hf:IntervalIntegrable (fun v:ℝ=>v^ (-(1 / 2:ℝ))) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hg:ContinuousOn (fun v:ℝ=> (1 - v) ^ (-(1 / 2:ℝ))) (Icc 0 (1 / 2)) :=by
    apply ContinuousOn.rpow_const (by fun_prop)
    intro v hv
    left
    linarith [hv.2]
  have hi:IntervalIntegrable _cv volume 0 (1 / 2) :=by
    apply hf.mul_continuousOn
    simpa only [uIcc_of_le (by norm_num: (0:ℝ) ≤1 / 2)] using hg
  have hj:IntervalIntegrable (fun v:ℝ=> (1 - v) ^ (-(1 / 2:ℝ))) volume (1 / 2) 1:=by
    have h:= (intervalIntegral.intervalIntegrable_rpow' (a:= (0:ℝ)) (b:=1 / 2)
      (r:= -(1 / 2:ℝ)) (by norm_num)).comp_sub_left 1
    norm_num at h
    exact h.symm
  have hk:ContinuousOn (fun v:ℝ=>v^ (-(1 / 2:ℝ))) (Icc (1 / 2) 1) :=by
    apply continuousOn_id.rpow_const
    intro v hv
    left
    change v≠0
    linarith [hv.1]
  have hl:IntervalIntegrable _cv volume (1 / 2) 1:=by
    apply hj.continuousOn_mul
    simpa only [uIcc_of_le (by norm_num: (1 / 2:ℝ) ≤1)] using hk
  exact hi.trans hl
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _gm {b v:ℝ} {w:ℂ}
    (hw:w.im<0) (hb:b<w.re) (hv:0<v) : (_am b w v).im<0:=by
  rw [_ly]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hb) hw) (sq_pos_of_pos hv)) (by norm_num)
theorem _lm {b:ℝ} {w:ℂ}
    (hw:0< (w.re - b) ^2 - w.im^2) {v:ℝ} (hv:v ∈ Ioo 0 1) :
    ‖_ai (_am b w (v / _ab b w))‖ ≤
      (Real.pi / 2) * (1 - v) ^ (-(1 / 2:ℝ)) :=by
  have hre:=_gl hw v
  have hv2:v^2<1:=by nlinarith [hv.1,hv.2]
  have h:=_km (by rw [hre]; exact hv2)
  rw [hre] at h
  apply h.trans
  apply (_gL (sq_nonneg v) hv2).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by linarith [hv.2] :0<1 - v)
    (by nlinarith [hv.1,hv.2] :1 - v≤1 - v^2) (by norm_num)
theorem _lo {b δ:ℝ} (hδ:0<δ) {w:ℂ}
    (hw:w.im<0) (hb:b<w.re) (hscale:δ≤_ab b w - 1)
    {v:ℝ} (hv:v ∈ Ioo 0 1) :
    ‖_ai (_am b w
      ((1+ (_ab b w - 1) *v) / _ab b w))‖ ≤
      ((Real.pi / 2) * (δ^ (-(1 / 2:ℝ)) +1)) *v^ (-(1 / 2:ℝ)) :=by
  have hA:1<_ab b w:=by linarith
  have hA0:0<_ab b w:=by linarith
  have hraw:0< (w.re - b) ^2 - w.im^2:=by
    have hs:0<Real.sqrt ((w.re - b) ^2 - w.im^2) :=by
      dsimp [_ab] at hA0
      linarith
    exact Real.sqrt_pos.mp hs
  have hcv:0< (_ab b w - 1) *v:=mul_pos (by linarith) hv.1
  have hx:0< (1+ (_ab b w - 1) *v) / _ab b w:=by positivity
  have hre:=_gp hraw v
  have hm:1< (1+ (_ab b w - 1) *v) ^2:=by nlinarith
  have h:=_kl (_gm hw hb hx)
    (by rw [hre]; exact hm)
  rw [hre] at h
  have hlower:δ*v≤ (1+ (_ab b w - 1) *v) ^2 - 1:=by
    nlinarith [mul_le_mul_of_nonneg_right hscale hv.1.le,sq_nonneg ((_ab b w - 1) *v)]
  have hp:=Real.rpow_le_rpow_of_nonpos (mul_pos hδ hv.1) hlower
    (by norm_num: (-(1 / 2:ℝ)) ≤0)
  rw [Real.mul_rpow hδ.le hv.1.le] at hp
  have hone:1≤v^ (-(1 / 2:ℝ)) :=by
    simpa using Real.rpow_le_rpow_of_nonpos hv.1 hv.2.le (by norm_num: (-(1 / 2:ℝ)) ≤0)
  apply h.trans
  nlinarith [Real.pi_pos]
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _bv (c:ℝ) (z:ℂ) (s:ℝ) :ℂ:=
  Real.sqrt c • _ae z (Real.sqrt c*s)
def _bk (c:ℝ) (z:ℂ) (s:ℝ) :ℂ:=
  (Iic (Real.sqrt c)⁻¹).indicator (_bv c z) s
theorem _fk {c:ℝ} (hc:0<c) (z:ℂ)
    (hz:z.re= -c) (s:ℝ) :
    _bv c z s=
      (((s^2 - 1:ℝ) :ℂ) +Complex.I* (z.im / c:ℝ)) ^ (-(1 / 2:ℂ)) *
        (1+z* ((c*s^2:ℝ) :ℂ)) ^ (-(1 / 2:ℂ)) :=by
  have hsq:=Real.sq_sqrt hc.le
  have hs:=Real.sqrt_pos.2 hc
  have hA: ((Real.sqrt c*s:ℝ) :ℂ) ^2+z=
      (c:ℂ) * (((s^2 - 1:ℝ) :ℂ) +Complex.I* (z.im / c:ℝ)) :=by
    have hzc:z= -(c:ℂ) +Complex.I* (z.im:ℂ) :=by
      apply Complex.ext<;>simp [hz]
    rw [←Complex.ofReal_pow,mul_pow,hsq]
    conv_lhs=>rw [hzc]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hc.ne']
    ring
  have hB:1+z* ((Real.sqrt c*s:ℝ) :ℂ) ^2=
      1+z* ((c*s^2:ℝ) :ℂ) :=by
    rw [←Complex.ofReal_pow,mul_pow,hsq]
  unfold _bv _ae
  rw [hA,hB,_eJ hc,_aF hc.le,Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
theorem _gA {c L:ℝ} (hc:0<c)
    (hL: (Real.sqrt c)⁻¹≤L) (z:ℂ) :
    (∫ s in (0:ℝ)..L,_bk c z s) =
      ∫ t in (0:ℝ)..1,_ae z t:=by
  unfold _bk
  have he: (∫ s in (0:ℝ)..L, (Iic (Real.sqrt c)⁻¹).indicator
      (_bv c z) s) = ∫ s in (0:ℝ)..(Real.sqrt c)⁻¹,
        _bv c z s:=intervalIntegral.integral_indicator ⟨by positivity,hL⟩
  rw [he]
  unfold _bv
  rw [intervalIntegral.integral_smul,intervalIntegral.smul_integral_comp_mul_left]
  simp [(Real.sqrt_pos.2 hc).ne']
theorem _pz:
    LocallyIntegrable (fun s:ℝ=> ‖s^2 - 1‖ ^ (-(1 / 2:ℝ))) volume:=by
  intro s
  let f:ℝ→ℝ:=fun t=>t^2 - 1
  have hf:Continuous f:=by fun_prop
  by_cases hz:f s=0
  · apply _iN hf.measurable
      (((hasDerivAt_id s).pow 2).sub_const 1) _ hz
    dsimp [f] at hz
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,id_eq]
    intro h
    nlinarith
  · have ho:IsOpen {t | f t≠0} :=isOpen_ne_fun hf continuous_const
    have hcont:ContinuousOn (fun t=> ‖f t‖ ^ (-(1 / 2:ℝ))) {t | f t≠0} :=
      hf.norm.continuousOn.rpow_const (fun t ht=>Or.inl (norm_ne_zero_iff.mpr ht))
    have hi:=hcont.integrableAt_nhdsWithin (μ:=volume) ho.measurableSet hz
    rwa [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hz)] at hi
theorem _eI {δ:ℝ} (hδ:0<δ) {z:ℂ} (hz:δ≤z.re) :
    ‖z^ (-(1 / 2:ℂ))‖ ≤δ^ (-(1 / 2:ℝ)) :=by
  have hn:=Complex.norm_cpow_real z (-(1 / 2:ℝ))
  simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hn
  rw [hn]
  exact Real.rpow_le_rpow_of_nonpos hδ
    (hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))) (by norm_num)
theorem _lZ {c δ:ℝ} (hc:0<c) (hδ:0<δ)
    (hcδ:c≤1 - δ) (z:ℂ) (hz:z.re= -c) {s:ℝ}
    (hs:0≤s) (hne:s^2 - 1≠0) :
    ‖_bk c z s‖ ≤
      δ^ (-(1 / 2:ℝ)) * ‖s^2 - 1‖ ^ (-(1 / 2:ℝ)) :=by
  by_cases hcut:s≤ (Real.sqrt c)⁻¹
  · rw [_bk,Set.indicator_of_mem (show s ∈ Iic (Real.sqrt c)⁻¹ from hcut),_fk hc z hz,
      norm_mul]
    have hfirst: ‖(((s^2 - 1:ℝ) :ℂ) +Complex.I* (z.im / c:ℝ)) ^ (-(1 / 2:ℂ))‖ ≤
        ‖s^2 - 1‖ ^ (-(1 / 2:ℝ)) :=by
      have hb:=_eK hne (-(z.im / c))
      have hn:=Complex.norm_cpow_real ((s^2 - 1:ℝ) :ℂ) (-(1 / 2:ℝ))
      simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hn
      rw [hn,Complex.norm_real] at hb
      simpa only [Complex.ofReal_neg,mul_neg,sub_neg_eq_add] using hb
    have hst:Real.sqrt c*s≤1:=by
      have h:=mul_le_mul_of_nonneg_left hcut (Real.sqrt_nonneg c)
      simpa only [mul_inv_cancel₀ (Real.sqrt_pos.2 hc).ne'] using h
    have hs2:c*s^2≤1:=by
      have hh: (Real.sqrt c*s) ^2=c*s^2:=by rw [mul_pow,Real.sq_sqrt hc.le]
      nlinarith [mul_nonneg (Real.sqrt_nonneg c) hs]
    have hsecond:δ≤ (1+z* ((c*s^2:ℝ) :ℂ)).re:=by
      simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero,hz]
      nlinarith
    calc
      _≤ ‖s^2 - 1‖ ^ (-(1 / 2:ℝ)) *δ^ (-(1 / 2:ℝ)) :=
        mul_le_mul hfirst (_eI hδ hsecond) (norm_nonneg _)
          (Real.rpow_nonneg (norm_nonneg _) _)
      _=_:=mul_comm _ _
  · rw [_bk,Set.indicator_of_notMem (show s ∉ Iic (Real.sqrt c)⁻¹ from hcut),norm_zero]
    positivity
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _aZ (b:ℝ) (w:ℂ) (v:ℝ) :ℂ:=
  ((_ab b w)⁻¹:ℝ) •
    (_al b w (v / _ab b w) * (_ac (v / _ab b w) :ℂ))
def _aN (b:ℝ) (w:ℂ) (v:ℝ) :ℝ:=
  (1+ (_ab b w - 1) *v) / _ab b w
def _aU (b:ℝ) (w:ℂ) (v:ℝ) :ℂ:=
  (1 - (_ab b w)⁻¹:ℝ) •
    (_al b w (_aN b w v) * (_ac (_aN b w v) :ℂ))
theorem _ew {b:ℝ} {w:ℂ} (hA:1<_ab b w)
    {v:ℝ} (hv:v ∈ Ioo 0 1) :v / _ab b w ∈ Ioo 0 1:=by
  constructor
  · exact div_pos hv.1 (by linarith)
  · apply (div_lt_one (by linarith:0<_ab b w)).mpr
    linarith [hv.2]
theorem _ez {b:ℝ} {w:ℂ} (hA:1<_ab b w)
    {v:ℝ} (hv:v ∈ Ioo 0 1) :_aN b w v ∈ Ioo 0 1:=by
  have hA0:0<_ab b w:=by linarith
  unfold _aN
  constructor
  · exact div_pos (by nlinarith [mul_pos (by linarith:0<_ab b w - 1) hv.1]) hA0
  · apply (div_lt_one hA0).mpr
    nlinarith [hv.2]
theorem _lS (b:ℝ) {w:ℂ}
    (hA:_ab b w≠0) (v:ℝ) :
    1 - _aN b w v=
      ((_ab b w - 1) / _ab b w) * (1 - v) :=by
  unfold _aN
  field_simp
  ring
theorem _gg {b v:ℝ} (hb:0<b) {w:ℂ} (hw:b≤w.re)
    (hv:v ∈ Icc 0 1) :
    ‖_av b w v^ (-(1 / 2:ℂ))‖ ≤ (2*b) ^ (-(1 / 2:ℝ)) :=by
  apply _eI (by positivity)
  unfold _av
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero]
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hv.2)]
theorem _lu {b δ M:ℝ} (hδ:0<δ) {w:ℂ}
    (hscale:δ≤_ab b w - 1) (hM:_ab b w≤M)
    {v:ℝ} (hv:v ∈ Icc 0 1) :
    _ac (v / _ab b w) ≤ (δ / M) ^ (-(1 / 2:ℝ)) :=by
  have hA:0<_ab b w:=by linarith
  have hM0:0<M:=hA.trans_le hM
  have hratio:δ / M≤ (_ab b w - 1) / _ab b w:=by
    apply (div_le_div_iff₀ hM0 hA).mpr
    nlinarith [mul_le_mul_of_nonneg_left hM hδ.le,mul_le_mul_of_nonneg_right hscale hM0.le]
  have hbase:δ / M≤1 - v / _ab b w:=by
    have hsmall:= (div_le_div_of_nonneg_right hv.2 hA.le)
    have he: (_ab b w - 1) / _ab b w=1 - 1 / _ab b w:=by field_simp
    rw [he] at hratio
    linarith
  exact Real.rpow_le_rpow_of_nonpos (div_pos hδ hM0) hbase (by norm_num)
theorem _lT {b δ M:ℝ} (hδ:0<δ) {w:ℂ}
    (hscale:δ≤_ab b w - 1) (hM:_ab b w≤M)
    {v:ℝ} (hv:v ∈ Ioo 0 1) :
    _ac (_aN b w v) ≤
      (δ / M) ^ (-(1 / 2:ℝ)) * (1 - v) ^ (-(1 / 2:ℝ)) :=by
  have hA:0<_ab b w:=by linarith
  have hM0:0<M:=hA.trans_le hM
  have hk:0< (_ab b w - 1) / _ab b w:=div_pos (hδ.trans_le hscale) hA
  have hratio:δ / M≤ (_ab b w - 1) / _ab b w:=by
    apply (div_le_div_iff₀ hM0 hA).mpr
    nlinarith [mul_le_mul_of_nonneg_left hM hδ.le,mul_le_mul_of_nonneg_right hscale hM0.le]
  unfold _ac
  rw [_lS b hA.ne',Real.mul_rpow hk.le (by linarith [hv.2])]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith [hv.2]) _)
  exact Real.rpow_le_rpow_of_nonpos (div_pos hδ hM0) hratio (by norm_num)
def _db (b δ M:ℝ) :ℝ:=
  (Real.pi / 2) * (2*b) ^ (-(1 / 2:ℝ)) * (δ / M) ^ (-(1 / 2:ℝ))
def _eu (b δ M:ℝ) :ℝ:=
  _db b δ M* (δ^ (-(1 / 2:ℝ)) +1)
theorem _lr {b δ M:ℝ} (hb:0<b) (hδ:0<δ) {w:ℂ}
    (hw:b<w.re) (hscale:δ≤_ab b w - 1) (hM:_ab b w≤M)
    {v:ℝ} (hv:v ∈ Ioo 0 1) :
    ‖_aZ b w v‖ ≤_db b δ M*_ac v:=by
  have hv0:0<v:=hv.1
  have hv1:0<1 - v:=by linarith [hv.2]
  have hA:1<_ab b w:=by linarith
  have hA0:0<_ab b w:=by linarith
  have hM0:0<M:=hA0.trans_le hM
  have hp:=_ew hA hv
  have hraw:0< (w.re - b) ^2 - w.im^2:=by
    have hs:0<Real.sqrt ((w.re - b) ^2 - w.im^2) :=by
      dsimp [_ab] at hA0
      linarith
    exact Real.sqrt_pos.mp hs
  have hK:=_lm hraw hv
  have hB:=_gg hb hw.le ⟨hp.1.le,hp.2.le⟩
  have hW:=_lu hδ hscale hM ⟨hv.1.le,hv.2.le⟩
  have hwgt:0≤_ac (v / _ab b w) :=
    Real.rpow_nonneg (by linarith [hp.2]) _
  have hcoeff: (_ab b w)⁻¹≤1:= (inv_le_one₀ hA0).mpr hA.le
  have hreg: ‖_al b w (v / _ab b w)‖ ≤
      ((Real.pi / 2) * (1 - v) ^ (-(1 / 2:ℝ))) * (2*b) ^ (-(1 / 2:ℝ)) :=by
    unfold _al
    rw [norm_mul]
    exact mul_le_mul hK hB (norm_nonneg _) (by positivity)
  unfold _aZ
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA0),norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hwgt]
  calc
    _≤ ‖_al b w (v / _ab b w)‖ *_ac (v / _ab b w) :=by
      exact (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (norm_nonneg _) hwgt)).trans_eq (one_mul _)
    _≤ (((Real.pi / 2) * (1 - v) ^ (-(1 / 2:ℝ))) * (2*b) ^ (-(1 / 2:ℝ))) *
        (δ / M) ^ (-(1 / 2:ℝ)) :=
      mul_le_mul hreg hW hwgt (by positivity)
    _=_:=by unfold _db _ac; ring
theorem _lP {b δ M:ℝ} (hb:0<b) (hδ:0<δ) {w:ℂ}
    (hwim:w.im<0) (hw:b<w.re) (hscale:δ≤_ab b w - 1)
    (hM:_ab b w≤M) {v:ℝ} (hv:v ∈ Ioo 0 1) :
    ‖_aU b w v‖ ≤_eu b δ M*_cv v:=by
  have hv0:0<v:=hv.1
  have hv1:0<1 - v:=by linarith [hv.2]
  have hA:1<_ab b w:=by linarith
  have hA0:0<_ab b w:=by linarith
  have hM0:0<M:=hA0.trans_le hM
  have hp:=_ez hA hv
  have hK:=_lo hδ hwim hw hscale hv
  have hB:=_gg hb hw.le ⟨hp.1.le,hp.2.le⟩
  have hW:=_lT hδ hscale hM hv
  have hwgt:0≤_ac (_aN b w v) :=
    Real.rpow_nonneg (by linarith [hp.2]) _
  have hcoeff0:0<1 - (_ab b w)⁻¹:=by
    have:= (inv_lt_one₀ hA0).mpr hA
    linarith
  have hcoeff:1 - (_ab b w)⁻¹≤1:=by linarith [inv_pos.mpr hA0]
  have hreg: ‖_al b w (_aN b w v)‖ ≤
      (((Real.pi / 2) * (δ^ (-(1 / 2:ℝ)) +1)) *v^ (-(1 / 2:ℝ))) *
        (2*b) ^ (-(1 / 2:ℝ)) :=by
    unfold _al
    rw [norm_mul]
    exact mul_le_mul hK hB (norm_nonneg _) (by positivity)
  unfold _aU
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hcoeff0,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hwgt]
  calc
    _≤ ‖_al b w (_aN b w v)‖ *_ac (_aN b w v) :=by
      exact (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (norm_nonneg _) hwgt)).trans_eq (one_mul _)
    _≤ ((((Real.pi / 2) * (δ^ (-(1 / 2:ℝ)) +1)) *v^ (-(1 / 2:ℝ))) *
        (2*b) ^ (-(1 / 2:ℝ))) *
        ((δ / M) ^ (-(1 / 2:ℝ)) * (1 - v) ^ (-(1 / 2:ℝ))) :=
      mul_le_mul hreg hW hwgt (by positivity)
    _=_:=by unfold _eu _db _cv; ring
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _dx (b w v:ℝ) :
    _am b (w:ℂ) v= ((((w - b) *v / 4) ^2:ℝ) :ℂ) :=by
  unfold _am
  push_cast
  rfl
theorem _lw {b w:ℝ} (hw:b<w) {u:ℂ→ℝ}
    (hu:ContinuousAt u (w:ℂ)) (hu0:0<u (w:ℂ))
    (hm: ((w - b) *u (w:ℂ) / 4) ^2≠1) :
    Tendsto (fun z:ℂ=>_ai (_am b z (u z)))
      (𝓝[{z:ℂ | z.im<0}] (w:ℂ))
      (𝓝 (_ai (_am b (w:ℂ) (u (w:ℂ))))) :=by
  have hcont:ContinuousAt (fun z:ℂ=>_am b z (u z)) (w:ℂ) :=by
    unfold _am
    fun_prop
  rcases lt_or_gt_of_ne hm with hm | hm
  · have hdomain:_am b (w:ℂ) (u (w:ℂ)) ∈ _ax:=by
      right
      rw [_dx]
      exact hm
    exact ((_em _ hdomain).continuousAt.comp (f:=fun z:ℂ=>_am b z (u z)) hcont).tendsto.mono_left nhdsWithin_le_nhds
  · rw [_dx]
    apply (_ki hm).comp
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [_dx] using hcont.tendsto.mono_left
        (nhdsWithin_le_nhds (s:= {z:ℂ | z.im<0}))
    · have hr: ∀ᶠ z:ℂ in 𝓝[{z:ℂ | z.im<0}] (w:ℂ),b<z.re:=
        (Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hw)
      have hv: ∀ᶠ z:ℂ in 𝓝[{z:ℂ | z.im<0}] (w:ℂ),0<u z:=
        (hu.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hu0)
      filter_upwards [hr,hv,self_mem_nhdsWithin] with z hz hvz him
      exact _gm him hz hvz
theorem _gx {b w:ℝ} (hb:0<b) (hw:b<w) {u:ℂ→ℝ}
    (hu:ContinuousAt u (w:ℂ)) (huI:u (w:ℂ) ∈ Ioo 0 1)
    (hm: ((w - b) *u (w:ℂ) / 4) ^2≠1) :
    Tendsto (fun z:ℂ=>_al b z (u z) * (_ac (u z) :ℂ))
      (𝓝[{z:ℂ | z.im<0}] (w:ℂ))
      (𝓝 (_al b (w:ℂ) (u (w:ℂ)) * (_ac (u (w:ℂ)) :ℂ))) :=by
  have hbase:=_dv (w:= (w:ℂ)) hb
    (by simpa using (show -b<w by linarith)) ⟨huI.1.le,huI.2.le⟩
  have hbcont:ContinuousAt (fun z:ℂ=>_av b z (u z)) (w:ℂ) :=by
    unfold _av
    fun_prop
  have hpow:= (continuousAt_cpow_const (b:= -(1 / 2:ℂ)) hbase).comp (f:=fun z:ℂ=>_av b z (u z)) hbcont
  have hwcont:ContinuousAt (fun z:ℂ=> (_ac (u z) :ℂ)) (w:ℂ) :=by
    apply Complex.continuous_ofReal.continuousAt.comp
    unfold _ac
    exact (continuousAt_const.sub hu).rpow_const (Or.inl (by change 1 - u (w:ℂ) ≠0; linarith [huI.2]))
  unfold _al
  exact ((_lw hw hu huI.1 hm).mul
    (hpow.tendsto.mono_left nhdsWithin_le_nhds)).mul (hwcont.tendsto.mono_left nhdsWithin_le_nhds)
theorem _ls {b w:ℝ} (hb:0<b) (hw:b+4<w)
    {v:ℝ} (hv:v ∈ Ioo 0 1) :
    Tendsto (fun z:ℂ=>_aZ b z v)
      (𝓝[{z:ℂ | z.im<0}] (w:ℂ)) (𝓝 (_aZ b (w:ℂ) v)) :=by
  have hA:1<_ab b (w:ℂ) :=by rw [_cx (by linarith)]; linarith
  have hA0:_ab b (w:ℂ) ≠0:=by linarith
  have hu:ContinuousAt (fun z:ℂ=>v / _ab b z) (w:ℂ) :=
    continuousAt_const.div (_cw b).continuousAt hA0
  have hp:=_ew hA hv
  have hm: ((w - b) * (v / _ab b (w:ℂ)) / 4) ^2≠1:=by
    rw [_cx (by linarith)]
    have he: (w - b) * (v / ((w - b) / 4)) / 4=v:=by field_simp [show w - b≠0 by linarith]
    rw [he]
    nlinarith [hv.1,hv.2]
  have h:=_gx hb (by linarith:b<w) hu hp hm
  have hc:= ((_cw b).continuousAt.inv₀ hA0).tendsto.mono_left
    (nhdsWithin_le_nhds (s:= {z:ℂ | z.im<0}))
  exact hc.smul h
theorem _lQ {b w:ℝ} (hb:0<b) (hw:b+4<w)
    {v:ℝ} (hv:v ∈ Ioo 0 1) :
    Tendsto (fun z:ℂ=>_aU b z v)
      (𝓝[{z:ℂ | z.im<0}] (w:ℂ)) (𝓝 (_aU b (w:ℂ) v)) :=by
  have hA:1<_ab b (w:ℂ) :=by rw [_cx (by linarith)]; linarith
  have hA0:_ab b (w:ℂ) ≠0:=by linarith
  have hu:ContinuousAt (fun z:ℂ=>_aN b z v) (w:ℂ) :=by
    unfold _aN
    exact (continuousAt_const.add (((_cw b).continuousAt.sub continuousAt_const).mul continuousAt_const)).div
      (_cw b).continuousAt hA0
  have hp:=_ez hA hv
  have hraw:0< (((w:ℂ).re - b) ^2 - (w:ℂ).im^2) :=by simp; nlinarith
  have hm: ((w - b) *_aN b (w:ℂ) v / 4) ^2≠1:=by
    have he:=_gp hraw v
    rw [_dx] at he
    change ((w - b) *_aN b (w:ℂ) v / 4) ^2=_ at he
    rw [he]
    have hpv:=mul_pos (sub_pos.mpr hA) hv.1
    nlinarith
  have h:=_gx hb (by linarith:b<w) hu hp hm
  have hc:= ((show ContinuousAt (fun _:ℂ=> (1:ℝ)) (w:ℂ) from continuousAt_const).sub ((_cw b).continuousAt.inv₀ hA0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:= {z:ℂ | z.im<0}))
  exact hc.smul h
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _ar (b a v:ℝ) :ℝ:=
  (b - a) * (b - a) ^ (-(1 / 2:ℝ)) *
    (b+a+ (b - a) *v) ^ (-(1 / 2:ℝ)) * (1 - v) ^ (-(1 / 2:ℝ))
theorem _fv {b a v:ℝ} (hl: -b<a) (hr:a<b)
    (hv:v ∈ Ioo 0 1) :
    (b - a) * (Real.sqrt (b^2 - (a+ (b - a) *v) ^2))⁻¹=
      _ar b a v:=by
  have ha:0<b - a:=sub_pos.mpr hr
  have hc:0<b+a+ (b - a) *v:=by nlinarith [mul_pos ha hv.1]
  have hd:0<1 - v:=by linarith [hv.2]
  have he:b^2 - (a+ (b - a) *v) ^2=
      ((b - a) * (1 - v)) * (b+a+ (b - a) *v) :=by ring
  rw [←_aF (by rw [he]; positivity),he,
    Real.mul_rpow (mul_nonneg ha.le hd.le) hc.le,Real.mul_rpow ha.le hd.le]
  unfold _ar
  ring
theorem _fz {b a:ℝ} (hl: -b<a) (hr:a<b) (F:ℝ→ℂ) :
    (∫ u in a..b, (Real.sqrt (b^2 - u^2))⁻¹ • F u) =
      ∫ v in (0:ℝ)..1,_ar b a v • F (a+ (b - a) *v) :=by
  have he:=intervalIntegral.smul_integral_comp_add_mul (a:= (0:ℝ)) (b:=1)
    (fun u:ℝ=> (Real.sqrt (b^2 - u^2))⁻¹ • F u) (b - a) a
  simp only [mul_zero,add_zero,mul_one,add_sub_cancel] at he
  rw [←he, ←intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr_ae
  have hne: ∀ᵐ v:ℝ ∂volume,v≠1:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (1:ℝ) :volume {(1:ℝ)} =0)
  filter_upwards [hne] with v hv1 hv
  rw [uIoc_of_le (by norm_num: (0:ℝ) ≤1)] at hv
  rw [smul_smul,_fv hl hr ⟨hv.1,lt_of_le_of_ne hv.2 hv1⟩]
theorem _jD {b a:ℝ} (hl: -b<a) (hr:a<b) (F:ℝ→ℂ) :
    (∫ u in (-b)..a, (Real.sqrt (b^2 - u^2))⁻¹ • F u) =
      ∫ v in (0:ℝ)..1,_ar b (-a) v • F (a - (b+a) *v) :=by
  have he:=intervalIntegral.integral_comp_neg (a:= -a) (b:=b)
    (fun u:ℝ=> (Real.sqrt (b^2 - u^2))⁻¹ • F u)
  simp only [neg_neg,neg_sq] at he
  rw [←he,_fz (by linarith: -b< -a) (by linarith: -a<b)]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [show -(-a+ (b - -a) *v) =a - (b+a) *v by ring]
theorem _fw {b a v:ℝ} (hl: -b<a) (hr:a<b)
    (hv:v ∈ Icc 0 1) :0≤_ar b a v:=by
  have ha:0<b - a:=sub_pos.mpr hr
  have hc:0<b+a+ (b - a) *v:=by nlinarith [mul_nonneg ha.le hv.1]
  unfold _ar
  exact mul_nonneg (mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg ha.le _))
    (Real.rpow_nonneg hc.le _)) (Real.rpow_nonneg (by linarith [hv.2]) _)
theorem _fu {b a v δ R:ℝ} (hδ:0<δ)
    (ha:δ≤b - a) (hb:δ≤b+a) (hR:b - a≤R) (hv:v ∈ Ioo 0 1) :
    _ar b a v≤
      (R*δ^ (-(1 / 2:ℝ)) *δ^ (-(1 / 2:ℝ))) * (1 - v) ^ (-(1 / 2:ℝ)) :=by
  have ha0:0<b - a:=hδ.trans_le ha
  have hR0:0<R:=ha0.trans_le hR
  have hb0:0<b+a+ (b - a) *v:=by nlinarith [mul_pos ha0 hv.1]
  have hp:=Real.rpow_le_rpow_of_nonpos hδ ha (by norm_num: (-(1 / 2:ℝ)) ≤0)
  have hq:=Real.rpow_le_rpow_of_nonpos hδ
    (show δ≤b+a+ (b - a) *v by nlinarith [mul_pos ha0 hv.1])
    (by norm_num: (-(1 / 2:ℝ)) ≤0)
  unfold _ar
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith [hv.2]) _)
  apply mul_le_mul (mul_le_mul hR hp (Real.rpow_nonneg ha0.le _) (by linarith)) hq
    (Real.rpow_nonneg hb0.le _) (by positivity)
theorem _ej {b a:ℝ} (hb:0<b) (hl: -b<a) (hr:a<b)
    (F:ℝ→ℂ) (hi:IntervalIntegrable (fun θ=>F (b*Real.cos θ)) volume 0 Real.pi) :
    (∫ θ in (0:ℝ)..Real.pi,F (b*Real.cos θ)) =
      (∫ v in (0:ℝ)..1,_ar b (-a) v • F (a - (b+a) *v)) +
      (∫ v in (0:ℝ)..1,_ar b a v • F (a+ (b - a) *v)) :=by
  have hu:= (_fx hb F).mpr hi
  have hu':IntervalIntegrable (fun u=> (Real.sqrt (b^2 - u^2))⁻¹ • F u) volume (-b) b:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr hu
  have hul:=hu'.mono_set (show uIcc (-b) a ⊆ uIcc (-b) b by
    rw [uIcc_of_le hl.le,uIcc_of_le (by linarith: -b≤b)]
    exact Icc_subset_Icc le_rfl hr.le)
  have hur:=hu'.mono_set (show uIcc a b ⊆ uIcc (-b) b by
    rw [uIcc_of_le hr.le,uIcc_of_le (by linarith: -b≤b)]
    exact Icc_subset_Icc hl.le le_rfl)
  rw [←_fy hb, ←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le (by linarith: -b≤b),
    ←intervalIntegral.integral_add_adjacent_intervals hul hur,
    _jD hl hr,_fz hl hr]
theorem _fA {b a:ℝ} (hl: -b<a) (hr:a<b) (F:ℝ→ℂ) :
    IntervalIntegrable (fun u=> (Real.sqrt (b^2 - u^2))⁻¹ • F u) volume a b↔
      IntervalIntegrable (fun v=>_ar b a v • F (a+ (b - a) *v)) volume 0 1:=by
  have ha:0<b - a:=sub_pos.mpr hr
  have hi:=integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s:=Ioo (0:ℝ) 1) (f:=fun v:ℝ=> (b - a) *v+a) (f':=fun _=>b - a)
    measurableSet_Ioo (fun v _=>by simpa only [mul_one,id_eq] using (((hasDerivAt_id v).const_mul (b - a)).add_const a).hasDerivWithinAt)
    (fun _ _ _ _ he=>mul_left_cancel₀ ha.ne' (add_right_cancel he))
    (fun u:ℝ=> (Real.sqrt (b^2 - u^2))⁻¹ • F u)
  rw [image_affine_Ioo ha,mul_zero,zero_add,mul_one,sub_add_cancel] at hi
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le,
    intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)]
  apply hi.trans
  apply integrableOn_congr_fun _ measurableSet_Ioo
  intro v hv
  dsimp only
  rw [abs_of_pos ha,add_comm ((b - a) *v) a,smul_smul,_fv hl hr hv]
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _di (c:ℝ) :
    Tendsto (fun z:ℂ=> -z.re) (𝓝[{z:ℂ | z.im<0}] (-(c:ℂ))) (𝓝 c) :=by
  convert! Complex.continuous_re.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1<;>simp
theorem _fb {c:ℝ} (hc:0<c) :
    Tendsto (fun z:ℂ=> (Real.sqrt (-z.re))⁻¹)
      (𝓝[{z:ℂ | z.im<0}] (-(c:ℂ))) (𝓝 (Real.sqrt c)⁻¹) :=
  ((Real.continuous_sqrt.tendsto c).comp (_di c)).inv₀
    (Real.sqrt_pos.2 hc).ne'
theorem _qn {c s:ℝ} (hc:0<c) (hc1:c<1)
    (hs:0≤s) (hcut:s< (Real.sqrt c)⁻¹) (hne:s^2 - 1≠0) :
    Tendsto (fun z:ℂ=>_bv (-z.re) z s)
      (𝓝[{z:ℂ | z.im<0}] (-(c:ℂ)))
      (𝓝 (starRingEnd ℂ (_bv c (-c) s))) :=by
  let l:=𝓝[{z:ℂ | z.im<0}] (-(c:ℂ))
  have hcpos: ∀ᶠ z:ℂ in l,0< -z.re:=
    (_di c).eventually (Ioi_mem_nhds hc)
  have heps:Tendsto (fun z:ℂ=> -z.im / (-z.re)) l (𝓝[>] (0:ℝ)) :=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have him:Tendsto (fun z:ℂ=> -z.im) l (𝓝 (0:ℝ)) :=by
        convert! Complex.continuous_im.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1<;>simp
      have hd:=him.div (_di c) hc.ne'
      rw [zero_div] at hd
      exact hd
    · filter_upwards [hcpos,self_mem_nhdsWithin] with z hz hzim
      exact div_pos (neg_pos.2 hzim) hz
  have hfirst:= (_ns hne (by norm_num: (0:ℝ) <1)).comp heps
  have hst:Real.sqrt c*s<1:=by
    have h:=mul_lt_mul_of_pos_left hcut (Real.sqrt_pos.2 hc)
    simpa only [mul_inv_cancel₀ (Real.sqrt_pos.2 hc).ne'] using h
  have hs2:c*s^2<1:=by
    have hh: (Real.sqrt c*s) ^2=c*s^2:=by rw [mul_pow,Real.sq_sqrt hc.le]
    nlinarith [mul_nonneg (Real.sqrt_nonneg c) hs]
  have hB:0<1 - c^2*s^2:=by nlinarith
  have hbase:Tendsto (fun z:ℂ=>1+z* (((-z.re) *s^2:ℝ) :ℂ)) l
      (𝓝 ((1 - c^2*s^2:ℝ) :ℂ)) :=by
    convert (show Continuous (fun z:ℂ=>1+z* (((-z.re) *s^2:ℝ) :ℂ)) by
      fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1
    simp
    ring
  have hsecond:= (continuousAt_cpow_const (b:= (-(1 / 2:ℂ)))
    (a:= ((1 - c^2*s^2:ℝ) :ℂ))
    (Complex.mem_slitPlane_iff.mpr (Or.inl hB))).tendsto.comp hbase
  have hprod:=hfirst.mul hsecond
  have hvalue:starRingEnd ℂ (_bv c (-c) s) =
      starRingEnd ℂ (((s^2 - 1:ℝ) :ℂ) ^ (-(1 / 2:ℂ))) *
        ((1 - c^2*s^2:ℝ) :ℂ) ^ (-(1 / 2:ℂ)) :=by
    rw [_fk hc (-c) (by simp),map_mul]
    simp only [Complex.neg_im,Complex.ofReal_im,neg_zero,zero_div,Complex.ofReal_zero,
      mul_zero,add_zero]
    congr 1
    rw [show 1+ -(c:ℂ) * ((c*s^2:ℝ) :ℂ) =
      ((1 - c^2*s^2:ℝ) :ℂ) by push_cast; ring,
      _aV hB.le,Complex.conj_ofReal]
  rw [hvalue]
  apply hprod.congr'
  filter_upwards [hcpos] with z hz
  rw [_fk hz z (by simp)]
  dsimp only [Function.comp_apply]
  congr 2
  push_cast
  ring
theorem _ma {c s:ℝ} (hc:0<c) (hc1:c<1)
    (hs:0≤s) (hne:s^2 - 1≠0) (hend:s≠ (Real.sqrt c)⁻¹) :
    Tendsto (fun z:ℂ=>_bk (-z.re) z s)
      (𝓝[{z:ℂ | z.im<0}] (-(c:ℂ)))
      (𝓝 (starRingEnd ℂ (_bk c (-c) s))) :=by
  rcases lt_or_gt_of_ne hend with hcut | hcut
  · have hevent:= (_fb hc).eventually (Ioi_mem_nhds hcut)
    rw [_bk,Set.indicator_of_mem
      (show s ∈ Iic (Real.sqrt c)⁻¹ from hcut.le)]
    apply (_qn hc hc1 hs hcut hne).congr'
    filter_upwards [hevent] with z hz
    exact (Set.indicator_of_mem (show s ∈ Iic (Real.sqrt (-z.re))⁻¹ from hz.le) _).symm
  · have hevent:= (_fb hc).eventually (Iio_mem_nhds hcut)
    rw [_bk,Set.indicator_of_notMem
      (show s ∉ Iic (Real.sqrt c)⁻¹ from not_le_of_gt hcut),map_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent] with z hz
    exact (Set.indicator_of_notMem (show s ∉ Iic (Real.sqrt (-z.re))⁻¹ from not_le_of_gt hz) _).symm
theorem _nW {c:ℝ} (hc:0<c) (hc1:c<1) :
    Tendsto _aD (𝓝[{z:ℂ | z.im<0}] (-(c:ℂ)))
      (𝓝 ((_aa (1 - c^2) :ℂ) +2*Complex.I* (_aa (c^2) :ℂ))) :=by
  let δ:= (1 - c) / 2
  let L:= (Real.sqrt c)⁻¹+1
  have hδ:0<δ:=by dsimp [δ]; linarith
  have hL:0≤L:=by dsimp [L]; positivity
  have hcδ:c<1 - δ:=by dsimp [δ]; linarith
  have hend: (Real.sqrt c)⁻¹<L:=by dsimp [L]; linarith
  let l:=𝓝[{z:ℂ | z.im<0}] (-(c:ℂ))
  have hnear: ∀ᶠ z:ℂ in l,0< -z.re∧ -z.re≤1 - δ∧
      (Real.sqrt (-z.re))⁻¹≤L∧z.im<0:=by
    filter_upwards [(_di c).eventually (Ioi_mem_nhds hc),
      (_di c).eventually (Iio_mem_nhds hcδ),
      (_fb hc).eventually (Iio_mem_nhds hend),
      self_mem_nhdsWithin] with z hz1 hz2 hz3 hz4
    exact ⟨hz1,hz2.le,hz3.le,hz4⟩
  have hne (a:ℝ) : ∀ᵐ s:ℝ ∂volume,s≠a:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton a:volume {a} =0)
  have hi:IntervalIntegrable (fun s:ℝ=>
      δ^ (-(1 / 2:ℝ)) * ‖s^2 - 1‖ ^ (-(1 / 2:ℝ))) volume 0 L:=by
    have hm:=_pz.integrableOn_isCompact
      (k:=Icc (0:ℝ) L) isCompact_Icc
    apply IntervalIntegrable.const_mul
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr hm
  have ht:Tendsto (fun z:ℂ=> ∫ s in (0:ℝ)..L,_bk (-z.re) z s) l
      (𝓝 (∫ s in (0:ℝ)..L,starRingEnd ℂ (_bk c (-c) s))) :=by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s:ℝ=>δ^ (-(1 / 2:ℝ)) * ‖s^2 - 1‖ ^ (-(1 / 2:ℝ)))
    · filter_upwards [hnear] with z hz
      have hcont:Continuous (_bv (-z.re) z) :=by
        unfold _bv
        exact (show Continuous (fun _:ℝ=>Real.sqrt (-z.re)) from continuous_const).smul ((_dK hz.2.2.2).comp
          (show Continuous (fun s:ℝ=>Real.sqrt (-z.re) *s) by fun_prop))
      exact hcont.aestronglyMeasurable.indicator measurableSet_Iic
    · filter_upwards [hnear] with z hz
      filter_upwards [hne 1,hne (-1)] with s hs1 hsm hs
      rw [uIoc_of_le hL] at hs
      apply _lZ hz.1 hδ hz.2.1 z (by simp) hs.1.le
      intro he
      apply hs1
      nlinarith [hs.1]
    · exact hi
    · filter_upwards [hne 1,hne (-1),hne (Real.sqrt c)⁻¹] with s hs1 hsm hsend hs
      rw [uIoc_of_le hL] at hs
      apply _ma hc hc1 hs.1.le _ hsend
      intro he
      apply hs1
      nlinarith [hs.1]
  have hlimit: (∫ s in (0:ℝ)..L,starRingEnd ℂ (_bk c (-c) s)) =
      starRingEnd ℂ (∫ t in (0:ℝ)..1,_ae (-c) t) :=by
    rw [intervalIntegral.integral_of_le hL,integral_conj,
      ←intervalIntegral.integral_of_le hL,_gA hc hend.le]
  rw [hlimit] at ht
  have htwolim:=ht.const_mul (2:ℂ)
  have htarget:2*starRingEnd ℂ (∫ t in (0:ℝ)..1,_ae (-c) t) =
      (_aa (1 - c^2) :ℂ) +2*Complex.I* (_aa (c^2) :ℂ) :=by
    have htwo:starRingEnd ℂ (2:ℂ) =2:=by apply Complex.ext<;>norm_num
    rw [←htwo, ←map_mul, ←_eP
      (_eT hc hc1),_hI hc hc1]
    simp [htwo]
  rw [htarget] at htwolim
  apply htwolim.congr'
  filter_upwards [hnear] with z hz
  rw [_gA hz.1 hz.2.2.1,
    _nV hz.2.2.2]
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
def _ao (z:ℂ) :ℂ:=
  _aD (z / 4) / ((2*Real.pi^2:ℝ) :ℂ)
theorem _fY:
    AnalyticOnNhd ℂ _ao {z:ℂ | z.im<0} :=by
  intro z hz
  have hd: (z / 4).im<0:=by simpa using div_neg_of_neg_of_pos hz (by norm_num: (0:ℝ) <4)
  exact ((_nT (z / 4) hd).comp
    (f:=fun z:ℂ=>z / 4) (show AnalyticAt ℂ (fun z:ℂ=>z / 4) z by fun_prop)).div_const
theorem _ga {x:ℝ} (hx:0<x) :
    _ao (x:ℂ) = (_ay x:ℂ) :=by
  unfold _ao _ay
  rw [show (x:ℂ) / 4= ((x / 4:ℝ) :ℂ) by push_cast; rfl,
    _dJ (by positivity)]
  push_cast
  congr 2
  ring_nf
theorem _kS {z:ℂ} (hz:0<z.re) :
    ContinuousAt _ao z:=by
  have hd:0< (z / 4).re:=by simpa using div_pos hz (by norm_num: (0:ℝ) <4)
  exact ((_hH hd).continuousAt.comp (f:=fun z:ℂ=>z / 4)
    (show ContinuousAt (fun z:ℂ=>z / 4) z by fun_prop)).div_const _
theorem _kU {x:ℝ} (hx:0<x) :
    Tendsto _ao (𝓝[{z:ℂ | z.im<0}] (x:ℂ))
      (𝓝 (_ay x:ℂ)) :=by
  rw [←_ga hx]
  exact (_kS hx).tendsto.mono_left nhdsWithin_le_nhds
theorem _kT {x:ℝ} (hx:0<x) (hx4:x<4) :
    Tendsto _ao (𝓝[{z:ℂ | z.im<0}] (-(x:ℂ)))
      (𝓝 ((_ay x:ℂ) +Complex.I* (_aa (x^2 / 16) :ℂ) /
        ((Real.pi^2:ℝ) :ℂ))) :=by
  have hmap:Tendsto (fun z:ℂ=>z / 4)
      (𝓝[{z:ℂ | z.im<0}] (-(x:ℂ)))
      (𝓝[{z:ℂ | z.im<0}] (-((x / 4:ℝ) :ℂ))) :=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · convert (show Continuous (fun z:ℂ=>z / 4) by fun_prop).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds using 1
      push_cast
      ring_nf
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using div_neg_of_neg_of_pos hz (by norm_num: (0:ℝ) <4)
  have h:= ((_nW
    (by positivity:0<x / 4) (by linarith:x / 4<1)).comp hmap).div_const
      (((2*Real.pi^2:ℝ) :ℂ))
  convert h using 1
  · rfl
  · unfold _ay
    rw [show (x / 4) ^2=x^2 / 16 by ring]
    push_cast
    ring_nf
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _eM:Set ℂ:= {z | z.im<0∨0<z.re}
theorem _nt:IsOpen _eM:=
  (isOpen_lt Complex.continuous_im continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_re)
theorem _eq:
    AnalyticOnNhd ℂ _ao _eM:=by
  apply DifferentiableOn.analyticOnNhd _ _nt
  intro z hz
  rcases hz with hz | hz
  · exact (_fY z hz).differentiableAt.differentiableWithinAt
  · have hd:0< (z / 4).re:=by simpa using div_pos hz (by norm_num: (0:ℝ) <4)
    exact (((_hH hd).comp z
      (show DifferentiableAt ℂ (fun z:ℂ=>z / 4) z by fun_prop)).div_const _).differentiableWithinAt
def _aI (b:ℝ) (w:ℂ) :ℂ:=
  (Real.pi:ℂ)⁻¹* ∫ θ in (0:ℝ)..Real.pi,_ao (w - (b*Real.cos θ:ℝ))
def _bM (b:ℝ) :Set ℂ:= {w | w.im<0∨b<w.re}
theorem _fm (b:ℝ) :IsOpen (_bM b) :=
  (isOpen_lt Complex.continuous_im continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_re)
theorem _er {b:ℝ} (hb:0≤b) {w:ℂ}
    (hw:w ∈ _bM b) (θ:ℝ) :
    w - (b*Real.cos θ:ℝ) ∈ _eM:=by
  rcases hw with hw | hw
  · left
    simpa using hw
  · right
    simp only [Complex.sub_re,Complex.ofReal_re]
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hb]
theorem _da {b:ℝ} (hb:0≤b) {w:ℂ}
    (hw:w ∈ _bM b) :
    Continuous (fun θ:ℝ=>_ao (w - (b*Real.cos θ:ℝ))) :=by
  apply continuous_iff_continuousAt.mpr
  intro θ
  exact (_eq _ (_er hb hw θ)).continuousAt.comp (f:=fun θ:ℝ=>w - (b*Real.cos θ:ℝ))
    (show ContinuousAt (fun θ:ℝ=>w - (b*Real.cos θ:ℝ)) θ by fun_prop)
theorem _gc {b:ℝ} (hb:0≤b) :
    ContinuousOn (fun p:ℂ × ℝ=>deriv _ao (p.1 - (b*Real.cos p.2:ℝ)))
      (_bM b ×ˢ univ) :=by
  apply _eq.deriv.continuousOn.comp (by fun_prop)
  intro p hp
  exact _er hb hp.1 p.2
theorem _lc {b:ℝ} (hb:0≤b) {w:ℂ}
    (hw:w ∈ _bM b) :
    Continuous (fun θ:ℝ=>deriv _ao (w - (b*Real.cos θ:ℝ))) :=by
  have h:= (_gc hb).comp
    (show ContinuousOn (fun θ:ℝ=> (w,θ)) univ by fun_prop)
    (fun _ _=> ⟨hw,mem_univ _⟩)
  exact continuousOn_univ.mp h
theorem _ld {b:ℝ} (hb:0≤b) {w:ℂ}
    (hw:w ∈ _bM b) (θ:ℝ) :
    HasDerivAt (fun w:ℂ=>_ao (w - (b*Real.cos θ:ℝ)))
      (deriv _ao (w - (b*Real.cos θ:ℝ))) w:=by
  simpa only [Function.comp_def,mul_one,id_eq] using ((_eq _ (_er hb hw θ)).differentiableAt.hasDerivAt).comp w
    ((hasDerivAt_id w).sub_const ((b*Real.cos θ:ℝ) :ℂ))
theorem _gd {b:ℝ} (hb:0≤b) {w:ℂ}
    (hw:w ∈ _bM b) :DifferentiableAt ℂ (_aI b) w:=by
  obtain ⟨ε,hε,he⟩ :=Metric.isOpen_iff.mp (_fm b) w hw
  have hc:Metric.closedBall w (ε / 2) ⊆ _bM b:=
    (Metric.closedBall_subset_ball (by linarith)).trans he
  have hcompact:= (isCompact_closedBall w (ε / 2)).prod
    (isCompact_Icc:IsCompact (Icc (0:ℝ) Real.pi))
  obtain ⟨C,hC⟩ :=hcompact.exists_bound_of_continuousOn
    ((_gc hb).mono (fun p hp=> ⟨hc hp.1,mem_univ _⟩))
  have hd:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun w θ=>_ao (w - (b*Real.cos θ:ℝ)))
    (F':=fun w θ=>deriv _ao (w - (b*Real.cos θ:ℝ))) (μ:=volume)
    (bound:=fun _=>C) (a:=0) (b:=Real.pi)
    (s:=Metric.ball w (ε / 2)) (Metric.ball_mem_nhds w (by linarith))
    (by
      filter_upwards [(_fm b).mem_nhds hw] with z hz
      exact (_da hb hz).aestronglyMeasurable)
    ((_da hb hw).intervalIntegrable _ _)
    (_lc hb hw).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ hθ z hz=>hC (z,θ)
      ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz).le,by
        rw [uIoc_of_le Real.pi_pos.le] at hθ
        exact ⟨hθ.1.le,hθ.2⟩⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ z hz=>_ld hb
      (hc (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz).le)) θ)
  exact hd.2.differentiableAt.const_mul _
theorem _kZ {b:ℝ} (hb:0≤b) :
    AnalyticOnNhd ℂ (_aI b) (_bM b) :=by
  apply DifferentiableOn.analyticOnNhd _ (_fm b)
  intro w hw
  exact (_gd hb hw).differentiableWithinAt
theorem _le {b w:ℝ} (hb:0≤b) (hw:b<w) :
    _aI b (w:ℂ) = (_aL b w:ℂ) :=by
  unfold _aI _aL
  have he θ:_ao ((w:ℂ) - (b*Real.cos θ:ℝ)) =
      (_ay (w - b*Real.cos θ) :ℂ) :=by
    rw [←Complex.ofReal_sub]
    exact _ga (by nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hb])
  simp_rw [he]
  rw [intervalIntegral.integral_ofReal]
  push_cast
  rfl
theorem _lf {b w:ℝ} (hb:0≤b) (hw:b<w) :
    Filter.Tendsto (_aI b) (nhdsWithin (w:ℂ) {z:ℂ | z.im<0})
      (nhds (_aL b w:ℂ)) :=by
  rw [←_le hb hw]
  exact (_gd hb (Or.inr hw)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _og {c t:ℝ} (hc:0<c) (hc1:c<1)
    (ht:0<t) :
    ‖_ae (-c) t‖ = (_ae (-c) t).re -
      (_ae (-c) t).im:=by
  have hphase (a:ℝ) (ha:0≤a) : ‖-Complex.I* (a:ℂ)‖ =
      (-Complex.I* (a:ℂ)).re - (-Complex.I* (a:ℂ)).im:=by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have hreal (a:ℝ) (ha:0≤a) : ‖(a:ℂ)‖ = (a:ℂ).re - (a:ℂ).im:=by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  by_cases hfirst:t≤Real.sqrt c
  · rw [_eQ hc hc1 ⟨ht.le,hfirst⟩]
    apply hphase
    have ht2:t^2≤c:=by nlinarith [Real.sq_sqrt hc.le,Real.sqrt_nonneg c]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by nlinarith) _)
  · by_cases hmid:t≤ (Real.sqrt c)⁻¹
    · rw [_eR hc ⟨(lt_of_not_ge hfirst).le,hmid⟩]
      apply hreal
      have hs:=Real.sqrt_pos.2 hc
      have hst:Real.sqrt c*t≤1:=by
        simpa only [mul_inv_cancel₀ hs.ne'] using mul_le_mul_of_nonneg_left hmid hs.le
      have he: (Real.sqrt c*t) ^2=c*t^2:=by rw [mul_pow,Real.sq_sqrt hc.le]
      exact mul_nonneg (Real.rpow_nonneg (by nlinarith [Real.sq_sqrt hc.le]) _)
        (Real.rpow_nonneg (by nlinarith [mul_pos hs ht]) _)
    · rw [_eS hc hc1 (lt_of_not_ge hmid)]
      apply hphase
      have hh:=_cF hc hc1 (lt_of_not_ge hmid)
      exact mul_nonneg (Real.rpow_nonneg hh.2.le _) (Real.rpow_nonneg hh.1.le _)
theorem _om {c:ℝ} (hc:0<c) (hc1:c<1) :
    (∫ t in Ioi (0:ℝ), ‖_ae (-c) t‖) =
      _aa (1 - c^2) +2*_aa (c^2) :=by
  have hi:=_eT hc hc1
  calc
    _= ∫ t in Ioi (0:ℝ), (_ae (-c) t).re -
        (_ae (-c) t).im:=
      setIntegral_congr_fun measurableSet_Ioi fun t ht=>_og hc hc1 ht
    _=_:=by
      change (∫ t in Ioi (0:ℝ),RCLike.re (_ae (-c) t) -
        RCLike.im (_ae (-c) t)) =_
      rw [integral_sub hi.re hi.im,integral_re hi,integral_im hi]
      change (_aD (-c)).re - (_aD (-c)).im=_
      rw [_hI hc hc1]
      simp
theorem _nX {c ε:ℝ}
    (hc:0<c) (hc1:c<1) (hε:0<ε) :
    ‖_aD (-(c:ℂ) - Complex.I*ε)‖ ≤
      _aa (1 - c^2) +2*_aa (c^2) :=by
  have hz: (-(c:ℂ) - Complex.I*ε).im<0:=by simpa using neg_neg_of_pos hε
  have hi:=_eT hc hc1
  unfold _aD
  calc
    _≤ ∫ t in Ioi (0:ℝ), ‖_ae (-(c:ℂ) - Complex.I*ε) t‖ :=
      norm_integral_le_integral_norm _
    _≤ ∫ t in Ioi (0:ℝ), ‖_ae (-c) t‖ :=by
      apply integral_mono_ae (_dh hz).integrableOn.norm hi.norm
      filter_upwards [_of hc] with t ht
      exact _hM c ε t ht.1 ht.2
    _=_:=_om hc hc1
theorem _hR {c:ℝ} (hc:0<c) :
    (∫ t in Ioi (0:ℝ), ‖_ae (c:ℂ) t‖) =
      _aa (1 - c^2) :=by
  have hi:=_dL (c:ℂ)
    ((_cR hc).intervalIntegrable 0 1)
  have he: (fun t:ℝ=> ‖_ae (c:ℂ) t‖) =
      (fun t:ℝ=>RCLike.re (_ae (c:ℂ) t)) :=by
    funext t
    rw [_dM hc]
    have hnonneg:0≤_bj c t:=by
      unfold _bj
      positivity
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnonneg]
  rw [he,integral_re hi]
  change (_aD (c:ℂ)).re=_
  rw [_dJ hc]
  rfl
theorem _hJ {c ε:ℝ}
    (hc:0<c) (hε:0<ε) :
    ‖_aD ((c:ℂ) - Complex.I*ε)‖ ≤
      _aa (1 - c^2) :=by
  have hz: ((c:ℂ) - Complex.I*ε).im<0:=by simpa using neg_neg_of_pos hε
  have hi:=_dL (c:ℂ)
    ((_cR hc).intervalIntegrable 0 1)
  unfold _aD
  calc
    _≤ ∫ t in Ioi (0:ℝ), ‖_ae ((c:ℂ) - Complex.I*ε) t‖ :=
      norm_integral_le_integral_norm _
    _≤ ∫ t in Ioi (0:ℝ), ‖_ae (c:ℂ) t‖ :=by
      apply integral_mono_ae (_dh hz).integrableOn.norm hi.norm
      apply Filter.Eventually.of_forall
      intro t
      simpa using _hM (-c) ε t
        (by nlinarith [sq_nonneg t] :t^2 - -c≠0)
        (by nlinarith [mul_nonneg hc.le (sq_nonneg t)] :1 - -c*t^2≠0)
    _=_:=_hR hc
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _ob {R:ℝ} (hR:0<R) (hR1:R<1)
    {z:ℂ} (hz:z.im<0) (hne:z.re≠0) (hbound: |z.re| ≤R) :
    ‖_aD z‖ ≤8* |z.re| ^ (-(1 / 8:ℝ)) +2*_aa (R^2) :=by
  have hR2:R^2<1:=by nlinarith
  have hK:0<_aa (R^2) :=_bm hR2
  have he:z= (z.re:ℂ) - Complex.I* (-z.im:ℝ) :=by
    apply Complex.ext<;>simp
  have hε:0< -z.im:=neg_pos.mpr hz
  rcases lt_or_gt_of_ne hne with hc | hc
  · have hc0:0< -z.re:=neg_pos.mpr hc
    have hc1: -z.re<1:=by simpa [abs_of_neg hc] using hbound.trans_lt hR1
    have hv:=_nX hc0 hc1 hε
    have he': -(↑(-z.re) :ℂ) - Complex.I* (-z.im:ℝ) =z:=by apply Complex.ext<;>simp
    rw [he'] at hv
    have hm: (-z.re) ^2≤R^2:=by rw [abs_of_neg hc] at hbound; nlinarith
    have hmK:=_cE hm hR2
    have hpow:=_cD hc0
    rw [abs_of_neg hc]
    linarith
  · have hv:=_hJ hc hε
    rw [←he] at hv
    rw [abs_of_pos hc]
    linarith [_cD hc]
theorem _gb {R:ℝ} (hR:0<R) (hR4:R<4)
    {z:ℂ} (hz:z.im<0) (hne:z.re≠0) (hbound: |z.re| ≤R) :
    ‖_ao z‖ ≤
      (8* (|z.re| / 4) ^ (-(1 / 8:ℝ)) +2*_aa ((R / 4) ^2)) /
        (2*Real.pi^2) :=by
  have h:=_ob (R:=R / 4) (by positivity)
    (by linarith) (z:=z / 4) (by simpa using div_neg_of_neg_of_pos hz (by norm_num: (0:ℝ) <4))
    (by simpa using div_ne_zero hne (by norm_num: (4:ℝ) ≠0))
    (by simpa [abs_div] using div_le_div_of_nonneg_right hbound (by norm_num: (0:ℝ) ≤4))
  unfold _ao
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity:0<2*Real.pi^2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [abs_div] using h
theorem _kW {δ R c v:ℝ} (hδ:0<δ) (hR4:R<4)
    (hc:δ≤c) (hcR:c≤R) (hv:v ∈ Ioo 0 1) {z:ℂ} (hz:z.im<0)
    (hre: |z.re| =c*v) :
    ‖_ao z‖ ≤
      ((8* (δ / 4) ^ (-(1 / 8:ℝ)) +2*_aa ((R / 4) ^2)) /
        (2*Real.pi^2)) *v^ (-(1 / 8:ℝ)) :=by
  have hc0:=hδ.trans_le hc
  have hR0:=hc0.trans_le hcR
  have hcv:=mul_pos hc0 hv.1
  have hne:z.re≠0:=abs_pos.mp (hre.symm ▸ hcv)
  have hbound: |z.re| ≤R:=by rw [hre]; nlinarith [hv.2]
  have hh:=_gb hR0 hR4 hz hne hbound
  rw [hre,show c*v / 4= (c / 4) *v by ring,
    Real.mul_rpow (by positivity:0≤c / 4) hv.1.le] at hh
  have hp:=Real.rpow_le_rpow_of_nonpos (by positivity:0<δ / 4)
    (div_le_div_of_nonneg_right hc (by norm_num: (0:ℝ) ≤4))
    (by norm_num: (-(1 / 8:ℝ)) ≤0)
  have hpow:1≤v^ (-(1 / 8:ℝ)) :=by
    simpa using Real.rpow_le_rpow_of_nonpos hv.1 hv.2.le
      (by norm_num: (-(1 / 8:ℝ)) ≤0)
  have hK:0≤_aa ((R / 4) ^2) := (_bm (by nlinarith: (R / 4) ^2<1)).le
  have hnum:8* ((c / 4) ^ (-(1 / 8:ℝ)) *v^ (-(1 / 8:ℝ))) +
      2*_aa ((R / 4) ^2) ≤
      (8* (δ / 4) ^ (-(1 / 8:ℝ)) +2*_aa ((R / 4) ^2)) *v^ (-(1 / 8:ℝ)) :=by
    nlinarith [mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hv.1.le (-(1 / 8:ℝ))),
      mul_le_mul_of_nonneg_left hpow hK]
  calc
    _≤_:=hh
    _≤ ((8* (δ / 4) ^ (-(1 / 8:ℝ)) +2*_aa ((R / 4) ^2)) *
        v^ (-(1 / 8:ℝ))) / (2*Real.pi^2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _=_:=by ring
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _bS (v:ℝ) :ℝ:=
  v^ (-(1 / 8:ℝ)) * (1 - v) ^ (-(1 / 2:ℝ))
theorem _gf:
    IntervalIntegrable _bS volume 0 1:=by
  have hf:IntervalIntegrable (fun v:ℝ=>v^ (-(1 / 8:ℝ))) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hg:ContinuousOn (fun v:ℝ=> (1 - v) ^ (-(1 / 2:ℝ))) (Icc 0 (1 / 2)) :=by
    apply ContinuousOn.rpow_const (by fun_prop)
    intro v hv
    left
    linarith [hv.2]
  have hi:IntervalIntegrable _bS volume 0 (1 / 2) :=by
    apply hf.mul_continuousOn
    simpa only [uIcc_of_le (by norm_num: (0:ℝ) ≤1 / 2)] using hg
  have hj:IntervalIntegrable (fun v:ℝ=> (1 - v) ^ (-(1 / 2:ℝ))) volume (1 / 2) 1:=by
    have h:= (intervalIntegral.intervalIntegrable_rpow' (a:= (0:ℝ)) (b:=1 / 2)
      (r:= -(1 / 2:ℝ)) (by norm_num)).comp_sub_left 1
    norm_num at h
    exact h.symm
  have hk:ContinuousOn (fun v:ℝ=>v^ (-(1 / 8:ℝ))) (Icc (1 / 2) 1) :=by
    apply continuousOn_id.rpow_const
    intro v hv
    left
    change v≠0
    linarith [hv.1]
  have hl:IntervalIntegrable _bS volume (1 / 2) 1:=by
    apply hj.continuousOn_mul
    simpa only [uIcc_of_le (by norm_num: (1 / 2:ℝ) ≤1)] using hk
  exact hi.trans hl
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
def _bo (b:ℝ) (w:ℂ) (σ v:ℝ) :ℂ:=
  _ar b w.re v •
    _ao (((σ* (b - w.re) *v:ℝ) :ℂ) +Complex.I* (w.im:ℂ))
def _aA (x:ℝ) :ℂ:=
  (_ay x:ℂ) +
    if x<0 then Complex.I* (_aa (x^2 / 16) :ℂ) / (Real.pi^2:ℝ) else 0
theorem _kV {x:ℝ} (hx:x≠0) (hx4: |x| <4) :
    Tendsto _ao (𝓝[{z:ℂ | z.im<0}] (x:ℂ)) (𝓝 (_aA x)) :=by
  rcases lt_or_gt_of_ne hx with hx | hx
  · have h:=_kT (neg_pos.mpr hx)
      (by simpa [abs_of_neg hx] using hx4)
    have he:_ay (-x) =_ay x:=by simp [_ay]
    simpa [_aA,hx,he] using h
  · simpa [_aA,not_lt.mpr hx.le] using _kU hx
theorem _jA {b a v:ℝ} (hl: -b<a) (hr:a<b)
    (hv:v ∈ Ioo 0 1) :ContinuousAt (fun a=>_ar b a v) a:=by
  have ha:b - a≠0:= (sub_pos.mpr hr).ne'
  have hc:b+a+ (b - a) *v≠0:=by nlinarith [mul_pos (sub_pos.mpr hr) hv.1]
  unfold _ar
  exact (((show ContinuousAt (fun a:ℝ=>b - a) a by fun_prop).mul
    ((show ContinuousAt (fun a:ℝ=>b - a) a by fun_prop).rpow_const (Or.inl ha))).mul
    ((show ContinuousAt (fun a:ℝ=>b+a+ (b - a) *v) a by fun_prop).rpow_const
      (Or.inl hc))).mul continuousAt_const
theorem _jc {b a σ v:ℝ} (hb2:b≤2) (hl: -b<a) (hr:a<b)
    (hσ: |σ| =1) (hv:v ∈ Ioo 0 1) :
    Tendsto (fun w:ℂ=>_bo b w σ v)
      (𝓝[{z:ℂ | z.im<0}] (a:ℂ))
      (𝓝 (_ar b a v • _aA (σ* (b - a) *v))) :=by
  have hxabs: |σ* (b - a) *v| = (b - a) *v:=by
    rw [abs_mul,abs_mul,hσ,abs_of_pos (sub_pos.mpr hr),abs_of_pos hv.1,one_mul]
  have hx:σ* (b - a) *v≠0:=abs_pos.mp (by rw [hxabs]; exact mul_pos (sub_pos.mpr hr) hv.1)
  have hx4: |σ* (b - a) *v| <4:=by rw [hxabs]; nlinarith [hv.2]
  have hp:Tendsto (fun w:ℂ=> ((σ* (b - w.re) *v:ℝ) :ℂ) +Complex.I* (w.im:ℂ))
      (𝓝[{z:ℂ | z.im<0}] (a:ℂ))
      (𝓝[{z:ℂ | z.im<0}] ((σ* (b - a) *v:ℝ) :ℂ)) :=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh:ContinuousAt (fun w:ℂ=> ((σ* (b - w.re) *v:ℝ) :ℂ) +Complex.I* (w.im:ℂ)) (a:ℂ) :=by fun_prop
      simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa using hw
  have hreal:Tendsto (fun w:ℂ=>w.re)
      (𝓝[{z:ℂ | z.im<0}] (a:ℂ)) (𝓝 a) :=
    Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hw:= (_jA hl hr hv).tendsto.comp hreal
  exact hw.smul ((_kV hx hx4).comp hp)
theorem _lh {b:ℝ} (hb:0<b) {w:ℂ}
    (hw:w.im<0) (hl: -b<w.re) (hr:w.re<b) :
    _aI b w= (Real.pi:ℂ)⁻¹*
      ((∫ v in (0:ℝ)..1,_bo b (-starRingEnd ℂ w) 1 v) +
        (∫ v in (0:ℝ)..1,_bo b w (-1) v)) :=by
  unfold _aI
  rw [_ej hb hl hr (fun u:ℝ=>_ao (w - (u:ℂ)))
    ((_da hb.le (Or.inl hw)).intervalIntegrable 0 Real.pi)]
  congr 2
  · apply intervalIntegral.integral_congr
    intro v _
    unfold _bo
    simp only [Complex.neg_re,Complex.conj_re,Complex.neg_im,Complex.conj_im,neg_neg,one_mul]
    apply congrArg (fun z:ℂ=>_ar b (-w.re) v • _ao z)
    apply Complex.ext<;>simp
  · apply intervalIntegral.integral_congr
    intro v _
    unfold _bo
    apply congrArg (fun z:ℂ=>_ar b w.re v • _ao z)
    apply Complex.ext<;>simp; ring
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
def _cU (δ R:ℝ) :ℝ:=
  (R*δ^ (-(1 / 2:ℝ)) *δ^ (-(1 / 2:ℝ))) *
    ((8* (δ / 4) ^ (-(1 / 8:ℝ)) +2*_aa ((R / 4) ^2)) / (2*Real.pi^2))
theorem _ja {b δ R σ:ℝ} (hδ:0<δ) (hR4:R<4)
    (hσ: |σ| =1) {w:ℂ} (hw:w.im<0)
    (hl:δ≤b+w.re) (hr:δ≤b - w.re) (hR:b - w.re≤R)
    {v:ℝ} (hv:v ∈ Ioo 0 1) :
    ‖_bo b w σ v‖ ≤_cU δ R*_bS v:=by
  have ha0:0<b - w.re:=hδ.trans_le hr
  have hR0:=ha0.trans_le hR
  have hweight:=_fw (by linarith: -b<w.re) (by linarith:w.re<b)
    ⟨hv.1.le,hv.2.le⟩
  have hP:=_kW hδ hR4 hr hR hv
    (z:= ((σ* (b - w.re) *v:ℝ) :ℂ) +Complex.I* (w.im:ℂ))
    (by simpa using hw) (by
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.I_re,zero_mul,Complex.I_im,Complex.ofReal_im,mul_zero,sub_self,add_zero]
      rw [abs_mul,abs_mul,hσ,abs_of_pos ha0,abs_of_pos hv.1,one_mul])
  have hW:=_fu hδ hr hl hR hv
  unfold _bo
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hweight]
  have hB:0≤R*δ^ (-(1 / 2:ℝ)) *δ^ (-(1 / 2:ℝ)) :=by positivity
  calc
    _≤ ((R*δ^ (-(1 / 2:ℝ)) *δ^ (-(1 / 2:ℝ))) * (1 - v) ^ (-(1 / 2:ℝ))) *
        (((8* (δ / 4) ^ (-(1 / 8:ℝ)) +2*_aa ((R / 4) ^2)) /
        (2*Real.pi^2)) *v^ (-(1 / 8:ℝ))) :=
      mul_le_mul hW hP (norm_nonneg _) (mul_nonneg hB (Real.rpow_nonneg (by linarith [hv.2]) _))
    _=_:=by unfold _cU _bS; ring
theorem _jb {b σ:ℝ} {w:ℂ} (hw:w.im<0)
    (hl: -b<w.re) (hr:w.re<b) :
    ContinuousOn (_bo b w σ) (Ioo 0 1) :=by
  have hW:ContinuousOn (_ar b w.re) (Ioo 0 1) :=by
    unfold _ar
    apply ContinuousOn.mul
    · apply continuousOn_const.mul
      apply ContinuousOn.rpow_const (by fun_prop)
      intro v hv
      left
      have ha:=sub_pos.mpr hr
      nlinarith [mul_pos ha hv.1]
    · apply ContinuousOn.rpow_const (by fun_prop)
      intro v hv
      left
      linarith [hv.2]
  apply hW.smul
  intro v _
  have hz: (((σ* (b - w.re) *v:ℝ) :ℂ) +Complex.I* (w.im:ℂ)).im<0:=by simpa using hw
  exact ((_fY _ hz).continuousAt.comp
    (f:=fun v:ℝ=> ((σ* (b - w.re) *v:ℝ) :ℂ) +Complex.I* (w.im:ℂ))
    (by fun_prop)).continuousWithinAt
theorem _iZ {b a σ:ℝ} (hb2:b≤2) (hl: -b<a) (hr:a<b)
    (hσ: |σ| =1) :
    Tendsto (fun w:ℂ=> ∫ v in (0:ℝ)..1,_bo b w σ v)
      (𝓝[{z:ℂ | z.im<0}] (a:ℂ))
      (𝓝 (∫ v in (0:ℝ)..1,_ar b a v • _aA (σ* (b - a) *v))) :=by
  let δ:ℝ:=min (b - a) (b+a) / 2
  let R:ℝ:= (max (b - a) (b+a) +4) / 2
  have hmin:0<min (b - a) (b+a) :=lt_min (by linarith) (by linarith)
  have hδ:0<δ:=by dsimp [δ]; positivity
  have hδr:δ<b - a:=by dsimp [δ]; linarith [min_le_left (b - a) (b+a)]
  have hδl:δ<b+a:=by dsimp [δ]; linarith [min_le_right (b - a) (b+a)]
  have hm4:max (b - a) (b+a) <4:=max_lt (by linarith) (by linarith)
  have hR4:R<4:=by dsimp [R]; linarith
  have hRr:b - a<R:=by dsimp [R]; linarith [le_max_left (b - a) (b+a)]
  have hRl:b+a<R:=by dsimp [R]; linarith [le_max_right (b - a) (b+a)]
  have hnear: ∀ᶠ w:ℂ in 𝓝[{z:ℂ | z.im<0}] (a:ℂ),
      δ<b - w.re∧b - w.re<R∧δ<b+w.re∧b+w.re<R∧w.im<0:=by
    have hright:Tendsto (fun w:ℂ=>b - w.re) (𝓝[{z:ℂ | z.im<0}] (a:ℂ)) (𝓝 (b - a)) :=
      ((show Continuous (fun w:ℂ=>b - w.re) by fun_prop).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hleft:Tendsto (fun w:ℂ=>b+w.re) (𝓝[{z:ℂ | z.im<0}] (a:ℂ)) (𝓝 (b+a)) :=
      ((show Continuous (fun w:ℂ=>b+w.re) by fun_prop).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    filter_upwards [hright.eventually (Ioo_mem_nhds hδr hRr),
      hleft.eventually (Ioo_mem_nhds hδl hRl),self_mem_nhdsWithin] with w hw1 hw2 hw3
    exact ⟨hw1.1,hw1.2,hw2.1,hw2.2,hw3⟩
  simp_rw [intervalIntegral.integral_of_le (by norm_num: (0:ℝ) ≤1),integral_Ioc_eq_integral_Ioo]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun v=>_cU δ R*_bS v)
  · filter_upwards [hnear] with w hw
    exact (_jb hw.2.2.2.2 (by linarith [hw.2.2.1]) (by linarith [hw.1])).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [hnear] with w hw
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact _ja hδ hR4 hσ hw.2.2.2.2 hw.2.2.1.le hw.1.le hw.2.1.le hv
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)).mp
      (IntervalIntegrable.const_mul _gf (_cU δ R))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact _jc hb2 hl hr hσ hv
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
def _aJ (a:ℝ) (n:ℕ) :ℂ:=
  (a:ℂ) - Complex.I* ((1 / ((n:ℝ) +1) :ℝ) :ℂ)
theorem _bW (a:ℝ) (n:ℕ) : (_aJ a n).re=a:=by
  simp [_aJ]
theorem _cM (a:ℝ) (n:ℕ) : (_aJ a n).im<0:=by
  simp only [_aJ,Complex.sub_im,Complex.ofReal_im,Complex.mul_im,
    Complex.I_re,zero_mul,Complex.I_im,Complex.ofReal_re,one_mul,zero_add,zero_sub]
  exact neg_neg_of_pos (by positivity)
theorem _cN (a:ℝ) :
    Tendsto (_aJ a) atTop (𝓝[{z:ℂ | z.im<0}] (a:ℂ)) :=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h:= (tendsto_const_nhds (x:= (a:ℂ))).sub ((tendsto_const_nhds (x:=Complex.I)).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))))
    convert h using 1<;>simp
    funext n
    simp [_aJ]
  · exact Eventually.of_forall (_cM a)
theorem _iO {b a σ:ℝ} (hb2:b≤2) (hl: -b<a) (hr:a<b)
    (hσ: |σ| =1) :
    IntervalIntegrable (fun v=>_ar b a v • _aA (σ* (b - a) *v))
      volume 0 1:=by
  let δ:ℝ:=min (b - a) (b+a)
  let R:ℝ:=max (b - a) (b+a)
  have hδ:0<δ:=lt_min (by linarith) (by linarith)
  have hR4:R<4:=max_lt (by linarith) (by linarith)
  have hmeas (n:ℕ) :AEStronglyMeasurable (_bo b (_aJ a n) σ)
      (volume.restrict (Ioo 0 1)) :=
    (_jb (_cM a n)
      (by simpa [_bW] using hl)
      (by simpa [_bW] using hr)).aestronglyMeasurable measurableSet_Ioo
  have hbound (n:ℕ) : ∀ᵐ v:ℝ ∂volume.restrict (Ioo 0 1),
      ‖_bo b (_aJ a n) σ v‖ ≤
        _cU δ R*_bS v:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact _ja hδ hR4 hσ (_cM a n)
      (by simpa only [_bW] using min_le_right (b - a) (b+a))
      (by simpa only [_bW] using min_le_left (b - a) (b+a))
      (by simpa only [_bW] using le_max_left (b - a) (b+a)) hv
  have hlim: ∀ᵐ v:ℝ ∂volume.restrict (Ioo 0 1),
      Tendsto (fun n=>_bo b (_aJ a n) σ v) atTop
        (𝓝 (_ar b a v • _aA (σ* (b - a) *v))) :=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact (_jc hb2 hl hr hσ hv).comp (_cN a)
  have hi:IntegrableOn (fun v=>_cU δ R*_bS v) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)).mp
      (IntervalIntegrable.const_mul _gf _)
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)).mpr
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim,
    hasFiniteIntegral_of_dominated_convergence hi.hasFiniteIntegral hbound hlim⟩
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _lU:ContinuousOn _ac (Ioo 0 1) :=by
  unfold _ac
  apply ContinuousOn.rpow_const (by fun_prop)
  intro v hv
  left
  linarith [hv.2]
theorem _gw {b:ℝ} (hb:0<b) {w:ℂ} (hw:w.im<0)
    {q:ℝ→ℝ} (hq:ContinuousOn q (Ioo 0 1)) (hqi: ∀ v ∈ Ioo 0 1,q v ∈ Ioo 0 1) :
    ContinuousOn (fun v=>_al b w (q v) * (_ac (q v) :ℂ)) (Ioo 0 1) :=by
  apply ContinuousOn.mul
  · exact (_gr hb (Or.inl hw)).comp hq
      (fun v hv=> ⟨(hqi v hv).1.le, (hqi v hv).2.le⟩)
  · exact Complex.continuous_ofReal.continuousOn.comp (_lU.comp hq hqi)
      (fun _ _=>mem_univ _)
theorem _lt {b:ℝ} (hb:0<b) {w:ℂ} (hw:w.im<0)
    (hA:1<_ab b w) :ContinuousOn (_aZ b w) (Ioo 0 1) :=by
  unfold _aZ
  apply (show ContinuousOn (fun _:ℝ=> (_ab b w)⁻¹) (Ioo 0 1) from continuousOn_const).smul
  exact _gw hb hw (by fun_prop)
    (fun _ hv=>_ew hA hv)
theorem _lR {b:ℝ} (hb:0<b) {w:ℂ} (hw:w.im<0)
    (hA:1<_ab b w) :ContinuousOn (_aU b w) (Ioo 0 1) :=by
  unfold _aU
  apply (show ContinuousOn (fun _:ℝ=>1 - (_ab b w)⁻¹) (Ioo 0 1) from continuousOn_const).smul
  exact _gw hb hw (by unfold _aN; fun_prop)
    (fun _ hv=>_ez hA hv)
theorem _gz (a:ℝ) (F:ℂ→ℝ→ℂ) (f:ℝ→ℂ) (bound:ℝ→ℝ)
    (hm: ∀ᶠ z in 𝓝[{z:ℂ | z.im<0}] (a:ℂ),AEStronglyMeasurable (F z) (volume.restrict (Ioo 0 1)))
    (hb: ∀ᶠ z in 𝓝[{z:ℂ | z.im<0}] (a:ℂ), ∀ᵐ v:ℝ ∂volume.restrict (Ioo 0 1), ‖F z v‖ ≤bound v)
    (hi:IntegrableOn bound (Ioo 0 1))
    (hl: ∀ᵐ v:ℝ ∂volume.restrict (Ioo 0 1),
      Tendsto (fun z=>F z v) (𝓝[{z:ℂ | z.im<0}] (a:ℂ)) (𝓝 (f v))) :
    IntervalIntegrable f volume 0 1∧
      Tendsto (fun z=> ∫ v in (0:ℝ)..1,F z v) (𝓝[{z:ℂ | z.im<0}] (a:ℂ))
        (𝓝 (∫ v in (0:ℝ)..1,f v)) :=by
  have hs:=_cN a
  obtain ⟨N,hN⟩ :=eventually_atTop.mp (hs.eventually (hm.and hb))
  have hshift:Tendsto (fun n:ℕ=>_aJ a (n+N)) atTop
      (𝓝[{z:ℂ | z.im<0}] (a:ℂ)) :=hs.comp (tendsto_add_atTop_nat N)
  have hmeas (n:ℕ) :AEStronglyMeasurable (F (_aJ a (n+N))) (volume.restrict (Ioo 0 1)) :=
    (hN (n+N) (by omega)).1
  have hbound (n:ℕ) : ∀ᵐ v:ℝ ∂volume.restrict (Ioo 0 1),
      ‖F (_aJ a (n+N)) v‖ ≤bound v:= (hN (n+N) (by omega)).2
  have hlim: ∀ᵐ v:ℝ ∂volume.restrict (Ioo 0 1),
      Tendsto (fun n:ℕ=>F (_aJ a (n+N)) v) atTop (𝓝 (f v)) :=by
    filter_upwards [hl] with v hv
    exact hv.comp hshift
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)).mpr
    exact ⟨aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim,
      hasFiniteIntegral_of_dominated_convergence hi.hasFiniteIntegral hbound hlim⟩
  · simp_rw [intervalIntegral.integral_of_le (by norm_num: (0:ℝ) ≤1),integral_Ioc_eq_integral_Ioo]
    exact tendsto_integral_filter_of_dominated_convergence bound hm hb hi hl
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _ev {b w:ℝ} (hw:b+4<w) :
    ∃ δ:ℝ,0<δ∧ ∃ M:ℝ,
      ∀ᶠ z:ℂ in 𝓝[{z:ℂ | z.im<0}] (w:ℂ),
        b<z.re∧δ≤_ab b z - 1∧_ab b z≤M∧z.im<0:=by
  let A:=_ab b (w:ℂ)
  have hA:1<A:=by dsimp [A]; rw [_cx (by linarith)]; linarith
  let δ:= (A - 1) / 2
  let M:=A+1
  have hδ:0<δ:=by dsimp [δ]; linarith
  refine ⟨δ,hδ,M, ?_⟩
  have hcont:Tendsto (_ab b) (𝓝[{z:ℂ | z.im<0}] (w:ℂ)) (𝓝 A) :=
    (_cw b).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hre:Tendsto (fun z:ℂ=>z.re) (𝓝[{z:ℂ | z.im<0}] (w:ℂ)) (𝓝 w) :=
    Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlow:1+δ<A:=by dsimp [δ]; linarith
  have hhigh:A<M:=by dsimp [M]; linarith
  filter_upwards [hcont.eventually (Ioo_mem_nhds hlow hhigh),
    hre.eventually (Ioi_mem_nhds (show b<w by linarith)),self_mem_nhdsWithin] with z hz hr hi
  exact ⟨hr,by linarith [hz.1],hz.2.le,hi⟩
theorem _gk {b w:ℝ} (hb:0<b) (hw:b+4<w) :
    IntervalIntegrable (_aZ b (w:ℂ)) volume 0 1∧
      Tendsto (fun z=> ∫ v in (0:ℝ)..1,_aZ b z v)
        (𝓝[{z:ℂ | z.im<0}] (w:ℂ))
        (𝓝 (∫ v in (0:ℝ)..1,_aZ b (w:ℂ) v)) :=by
  obtain ⟨δ,hδ,M,hnear⟩ :=_ev hw
  apply _gz w (_aZ b)
    (_aZ b (w:ℂ)) (fun v=>_db b δ M*_ac v)
  · filter_upwards [hnear] with z hz
    exact (_lt hb hz.2.2.2 (by linarith [hz.2.1])).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [hnear] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact _lr hb hδ hz.1 hz.2.1 hz.2.2.1 hv
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)).mp
      (IntervalIntegrable.const_mul _aQ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact _ls hb hw hv
theorem _gt {b w:ℝ} (hb:0<b) (hw:b+4<w) :
    IntervalIntegrable (_aU b (w:ℂ)) volume 0 1∧
      Tendsto (fun z=> ∫ v in (0:ℝ)..1,_aU b z v)
        (𝓝[{z:ℂ | z.im<0}] (w:ℂ))
        (𝓝 (∫ v in (0:ℝ)..1,_aU b (w:ℂ) v)) :=by
  obtain ⟨δ,hδ,M,hnear⟩ :=_ev hw
  apply _gz w (_aU b)
    (_aU b (w:ℂ)) (fun v=>_eu b δ M*_cv v)
  · filter_upwards [hnear] with z hz
    exact (_lR hb hz.2.2.2 (by linarith [hz.2.1])).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [hnear] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact _lP hb hδ hz.2.2.2 hz.1 hz.2.1 hz.2.2.1 hv
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)).mp
      (IntervalIntegrable.const_mul _ll _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact _lQ hb hw hv
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _ei (F:ℝ→ℂ) (a:ℝ) {c:ℝ} (hc:0<c) :
    IntervalIntegrable F volume a (a+c) ↔
      IntervalIntegrable (fun v:ℝ=>c • F (a+c*v)) volume 0 1:=by
  have hi:=integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s:=Ioo (0:ℝ) 1) (f:=fun v:ℝ=>c*v+a) (f':=fun _=>c)
    measurableSet_Ioo (fun v _=>by simpa only [mul_one,id_eq] using
      (((hasDerivAt_id v).const_mul c).add_const a).hasDerivWithinAt)
    (fun _ _ _ _ he=>mul_left_cancel₀ hc.ne' (add_right_cancel he)) F
  rw [image_affine_Ioo hc,mul_zero,zero_add,mul_one,add_comm c a] at hi
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith:a≤a+c),
    intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)]
  simpa only [abs_of_pos hc,add_comm] using hi
theorem _fs (F:ℝ→ℂ) (a c:ℝ) :
    (∫ u in a..a+c,F u) = ∫ v in (0:ℝ)..1,c • F (a+c*v) :=by
  rw [intervalIntegral.integral_smul]
  simpa only [mul_zero,add_zero,mul_one] using
    (intervalIntegral.smul_integral_comp_add_mul (a:= (0:ℝ)) (b:=1) F c a).symm
theorem _gu {b:ℝ} {w:ℂ}
    (hA:_ab b w≠0) (v:ℝ) :
    _aN b w v=
      (_ab b w)⁻¹+ (1 - (_ab b w)⁻¹) *v:=by
  unfold _aN
  field_simp
theorem _ln {b:ℝ} {w:ℂ} (hA:1<_ab b w)
    (hfirst:IntervalIntegrable (_aZ b w) volume 0 1)
    (hsecond:IntervalIntegrable (_aU b w) volume 0 1) :
    IntervalIntegrable (fun v=>_al b w v* (_ac v:ℂ)) volume 0 1:=by
  have hA0:0<_ab b w:=by linarith
  have hinv: (_ab b w)⁻¹<1:= (inv_lt_one₀ hA0).mpr hA
  let F:ℝ→ℂ:=fun v=>_al b w v* (_ac v:ℂ)
  have hf:IntervalIntegrable F volume 0 (_ab b w)⁻¹:=by
    have h:= (_ei F 0 (inv_pos.mpr hA0)).mpr (by
      unfold _aZ at hfirst
      simpa only [F,zero_add,div_eq_inv_mul] using hfirst)
    simpa only [zero_add] using h
  have hs:IntervalIntegrable F volume (_ab b w)⁻¹ 1:=by
    have h:= (_ei F (_ab b w)⁻¹
      (sub_pos.mpr hinv)).mpr (by
        unfold _aU at hsecond
        simp_rw [_gu hA0.ne'] at hsecond
        exact hsecond)
    simpa only [add_sub_cancel] using h
  exact hf.trans hs
theorem _gh {b:ℝ} {w:ℂ} (hA:1<_ab b w)
    (hi:IntervalIntegrable (fun v=>_al b w v* (_ac v:ℂ)) volume 0 1) :
    (∫ v in (0:ℝ)..1,_al b w v* (_ac v:ℂ)) =
      (∫ v in (0:ℝ)..1,_aZ b w v) +
      (∫ v in (0:ℝ)..1,_aU b w v) :=by
  have hA0:0<_ab b w:=by linarith
  have hinv: (_ab b w)⁻¹<1:= (inv_lt_one₀ hA0).mpr hA
  have hinv0:= (inv_pos.mpr hA0).le
  have hf:=hi.mono_set (show uIcc 0 (_ab b w)⁻¹ ⊆ uIcc 0 1 by
    rw [uIcc_of_le hinv0,uIcc_of_le (by norm_num: (0:ℝ) ≤1)]
    exact Icc_subset_Icc le_rfl hinv.le)
  have hs:=hi.mono_set (show uIcc (_ab b w)⁻¹ 1 ⊆ uIcc 0 1 by
    rw [uIcc_of_le hinv.le,uIcc_of_le (by norm_num: (0:ℝ) ≤1)]
    exact Icc_subset_Icc hinv0 le_rfl)
  rw [←intervalIntegral.integral_add_adjacent_intervals hf hs]
  have hfirst:=_fs (fun v=>_al b w v* (_ac v:ℂ))
    0 (_ab b w)⁻¹
  simp only [zero_add, ←div_eq_inv_mul] at hfirst
  have hsecond:=_fs (fun v=>_al b w v* (_ac v:ℂ))
    (_ab b w)⁻¹ (1 - (_ab b w)⁻¹)
  simp only [add_sub_cancel] at hsecond
  rw [hfirst,hsecond]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  unfold _aU
  rw [_gu hA0.ne']
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _ir {r t:ℝ} (hr:0<r) (hr1:r<1) (ht:t ∈ Icc 0 1) :
    r*_aG (r*t) r=_as r*_as t:=by
  have h1:0≤1 - r^2:=by nlinarith
  have h2:0≤1 - t^2:=by nlinarith [ht.1,ht.2]
  unfold _aG _as
  rw [show (1 - r^2) * (r^2 - (r*t) ^2) =r^2* ((1 - r^2) * (1 - t^2)) by ring,
    Real.mul_rpow (sq_nonneg _) (mul_nonneg h1 h2),Real.mul_rpow h1 h2,
    ←Real.rpow_natCast_mul hr.le]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp
theorem _iq (F:ℝ→ℂ) {r:ℝ} (hr:0<r) (hr1:r<1) :
    (∫ z in (0:ℝ)..r,F z* (_aG z r:ℂ)) =
      _as r • ∫ t in (0:ℝ)..1,F (r*t) * (_as t:ℂ) :=by
  have h:=intervalIntegral.smul_integral_comp_mul_left
    (a:= (0:ℝ)) (b:=1) (fun z=>F z* (_aG z r:ℂ)) r
  simp only [mul_zero,mul_one] at h
  rw [←h, ←intervalIntegral.integral_smul, ←intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num: (0:ℝ) ≤1)] at ht
  dsimp only
  rw [Complex.real_smul,Complex.real_smul]
  have he:=congrArg Complex.ofReal (_ir hr hr1 ht)
  push_cast at he
  calc
    _=F (r*t) * ((r:ℂ) * (_aG (r*t) r:ℂ)) :=by ring
    _=_:=by rw [he]; ring
theorem _is {F:ℝ→ℂ} (hF:Continuous F) (r:ℝ) :
    IntervalIntegrable (fun t=>F (r*t) * (_as t:ℂ)) volume 0 1:=by
  have hi:IntervalIntegrable (fun t=> (_as t:ℂ)) volume 0 1:=
    ⟨_dT.1.ofReal,_dT.2.ofReal⟩
  apply IntervalIntegrable.continuousOn_mul hi
  exact (hF.comp (continuous_const.mul continuous_id)).continuousOn
theorem _pl {F:ℝ→ℂ} (hF:Continuous F)
    {r:ℝ} (hr:0<r) (hr1:r<1) :
    IntervalIntegrable (fun z=>F z* (_aG z r:ℂ)) volume 0 r:=by
  have hi:=IntervalIntegrable.smul (_is hF r) (_as r)
  have hj:IntervalIntegrable (fun t=>r • (F (r*t) * (_aG (r*t) r:ℂ))) volume 0 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)] at hi ⊢
    apply (integrableOn_congr_fun _ measurableSet_Ioo).mp hi
    intro t ht
    dsimp only [Pi.smul_apply]
    rw [Complex.real_smul,Complex.real_smul]
    have he:=congrArg Complex.ofReal (_ir hr hr1 ⟨ht.1.le,ht.2.le⟩)
    push_cast at he
    calc
      _=F (r*t) * ((_as r:ℂ) * (_as t:ℂ)) :=by ring
      _=F (r*t) * ((r:ℂ) * (_aG (r*t) r:ℂ)) :=by rw [he]
      _=_:=by ring
  have h:= (_ei (fun z=>F z* (_aG z r:ℂ)) 0 hr).mpr (by
    simpa only [zero_add] using hj)
  simpa only [zero_add] using h
theorem _pq {F:ℝ→ℂ} (hF:Continuous F)
    {M r:ℝ} (hM: ∀ t ∈ Icc (0:ℝ) 1, ‖F t‖ ≤M) (hr:r ∈ Icc 0 1) :
    (∫ t in (0:ℝ)..1, ‖F (r*t) * (_as t:ℂ)‖) ≤M* (Real.pi / 2) :=by
  calc
    _≤ ∫ t in (0:ℝ)..1,M*_as t:=by
      apply intervalIntegral.integral_mono_on (by norm_num) (_is hF r).norm
        (IntervalIntegrable.const_mul _dT M)
      intro t ht
      have hrt:r*t ∈ Icc (0:ℝ) 1:= ⟨mul_nonneg hr.1 ht.1, (mul_le_mul_of_nonneg_left ht.2 hr.1).trans (by simpa using hr.2)⟩
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (_dS ht)]
      exact mul_le_mul_of_nonneg_right (hM _ hrt) (_dS ht)
    _=_:=by rw [intervalIntegral.integral_const_mul,_ph]
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
def _aP (F:ℝ→ℂ) (r z:ℝ) :ℂ:=
  (Ioo 0 r).indicator (fun z=>F z* (_aG z r:ℂ)) z
theorem _pk {r z:ℝ} (hr:r ∈ Icc 0 1) (hz:z ∈ Icc 0 r) :
    0≤_aG z r:=by
  apply Real.rpow_nonneg
  apply mul_nonneg<;>nlinarith [hr.1,hr.2,hz.1,hz.2]
theorem _pm (F:ℝ→ℝ) {r:ℝ} (hr:0<r) (hr1:r<1) :
    (∫ z in (0:ℝ)..r,F z*_aG z r) =
      _as r* ∫ t in (0:ℝ)..1,F (r*t) *_as t:=by
  have h:=_iq (fun z=> (F z:ℂ)) hr hr1
  simp only [Complex.real_smul, ←Complex.ofReal_mul,intervalIntegral.integral_ofReal] at h
  exact Complex.ofReal_injective h
theorem _pn {F:ℝ→ℂ} (hF:Continuous F)
    {M r:ℝ} (hM: ∀ t ∈ Icc (0:ℝ) 1, ‖F t‖ ≤M) (hr:0<r) (hr1:r<1) :
    (∫ z in (0:ℝ)..r, ‖F z* (_aG z r:ℂ)‖) ≤
      _as r* (M* (Real.pi / 2)) :=by
  have he: (∫ z in (0:ℝ)..r, ‖F z* (_aG z r:ℂ)‖) =
      ∫ z in (0:ℝ)..r, ‖F z‖ *_aG z r:=by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hr.le] at hz
    dsimp only
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (_pk ⟨hr.le,hr1.le⟩ hz)]
  rw [he,_pm (fun z=> ‖F z‖) hr hr1]
  have hh: (∫ t in (0:ℝ)..1, ‖F (r*t)‖ *_as t) ≤M* (Real.pi / 2) :=by
    have h:=_pq hF hM ⟨hr.le,hr1.le⟩
    convert h using 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num: (0:ℝ) ≤1)] at ht
    dsimp only
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (_dS ht)]
  exact mul_le_mul_of_nonneg_left hh (_dS ⟨hr.le,hr1.le⟩)
theorem _px {F:ℝ→ℂ} (hF:Continuous F) :
    Measurable (fun p:ℝ × ℝ=>_aP F p.1 p.2) :=by
  simp only [_aP,Set.indicator_apply,Set.mem_Ioo]
  change Measurable (fun p:ℝ × ℝ=>if 0<p.2∧p.2<p.1 then
    F p.2* (_aG p.2 p.1:ℂ) else 0)
  apply Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst))
  · unfold _aG
    fun_prop
  · exact measurable_const
theorem _pu {F:ℝ→ℂ} (hF:Continuous F)
    {r:ℝ} (hr:0<r) (hr1:r<1) :
    IntegrableOn (_aP F r) (Ioo 0 1) :=by
  have hi:= (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mp (_pl hF hr hr1)
  exact (hi.integrable_indicator measurableSet_Ioo).integrableOn
theorem _pv {F:ℝ→ℂ} {r:ℝ} (hr:0<r) (hr1:r<1) :
    (∫ z in Ioo (0:ℝ) 1, ‖_aP F r z‖) =
      ∫ z in (0:ℝ)..r, ‖F z* (_aG z r:ℂ)‖ :=by
  have he: (fun z=> ‖_aP F r z‖) =
      (Ioo 0 r).indicator (fun z=> ‖F z* (_aG z r:ℂ)‖) :=by
    funext z
    by_cases hz:z ∈ Ioo 0 r<;>simp [_aP,hz]
  rw [he,integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo le_rfl hr1.le),
    intervalIntegral.integral_of_le hr.le,integral_Ioc_eq_integral_Ioo]
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
theorem _it {F:ℝ→ℂ} (hF:Continuous F)
    {M:ℝ} (hM: ∀ t ∈ Icc (0:ℝ) 1, ‖F t‖ ≤M) :
    Integrable (fun p:ℝ × ℝ=>_aP F p.1 p.2)
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1))) :=by
  have hm:= (_px hF).aestronglyMeasurable
    (μ:= (volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1)))
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact _pu hF hr.1 hr.2
  · have hi:= (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)).mp _dT
    apply (hi.mul_const (M* (Real.pi / 2))).mono' hm.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>norm_nonneg _)),
      _pv hr.1 hr.2]
    exact _pn hF hM hr.1 hr.2
theorem _pw (F:ℝ→ℂ) {r:ℝ} (hr:0<r) (hr1:r<1) :
    (∫ z in Ioo (0:ℝ) 1,_aP F r z) =
      _as r • ∫ t in (0:ℝ)..1,F (r*t) * (_as t:ℂ) :=by
  unfold _aP
  rw [integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo le_rfl hr1.le),
    ←integral_Ioc_eq_integral_Ioo, ←intervalIntegral.integral_of_le hr.le]
  exact _iq F hr hr1
theorem _iu (F:ℝ→ℂ) {z:ℝ} (hz:0<z) (hz1:z<1) :
    (∫ r in Ioo (0:ℝ) 1,_aP F r z) =
      F z* (_aa (1 - z^2) :ℂ) :=by
  have he: (∫ r in Ioo (0:ℝ) 1,_aP F r z) =
      ∫ r in Ioo (0:ℝ) 1,
        (Ioo z 1).indicator (fun r=>F z* (_aG z r:ℂ)) r:=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    by_cases hzr:z<r
    · simp only [_aP,indicator_of_mem (show z ∈ Ioo 0 r from ⟨hz,hzr⟩),
        indicator_of_mem (show r ∈ Ioo z 1 from ⟨hzr,hr.2⟩)]
    · simp only [_aP,indicator_of_notMem (show z ∉ Ioo 0 r from fun h=>hzr h.2),
        indicator_of_notMem (show r ∉ Ioo z 1 from fun h=>hzr h.1)]
  rw [he,integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo hz.le le_rfl),
    ←integral_Ioc_eq_integral_Ioo, ←intervalIntegral.integral_of_le hz1.le,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,_po hz hz1]
theorem _ps {F:ℝ→ℂ} (hF:Continuous F)
    {M:ℝ} (hM: ∀ t ∈ Icc (0:ℝ) 1, ‖F t‖ ≤M) :
    (∫ z in Ioo (0:ℝ) 1,F z* (_aa (1 - z^2) :ℂ)) =
      ∫ r in Ioo (0:ℝ) 1,
        _as r • ∫ t in (0:ℝ)..1,F (r*t) * (_as t:ℂ) :=by
  have h:=integral_integral_swap (f:=_aP F) (_it hF hM)
  change (∫ r in Ioo (0:ℝ) 1, ∫ z in Ioo (0:ℝ) 1,_aP F r z) =
    (∫ z in Ioo (0:ℝ) 1, ∫ r in Ioo (0:ℝ) 1,_aP F r z) at h
  calc
    _= ∫ z in Ioo (0:ℝ) 1, ∫ r in Ioo (0:ℝ) 1,_aP F r z:=by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro z hz
      exact (_iu F hz.1 hz.2).symm
    _= ∫ r in Ioo (0:ℝ) 1, ∫ z in Ioo (0:ℝ) 1,_aP F r z:=h.symm
    _=_:=by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      exact _pw F hr.1 hr.2
theorem _pr {F:ℝ→ℂ} (hF:Continuous F)
    {M:ℝ} (hM: ∀ t ∈ Icc (0:ℝ) 1, ‖F t‖ ≤M) :
    IntegrableOn (fun z=>F z* (_aa (1 - z^2) :ℂ)) (Ioo 0 1) :=by
  have hi:= (_it hF hM).integral_prod_right
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact _iu F hz.1 hz.2
theorem _pt {F:ℝ→ℝ} (hF:Continuous F)
    {M:ℝ} (hM: ∀ t ∈ Icc (0:ℝ) 1, |F t| ≤M) :
    (∫ z in Ioo (0:ℝ) 1,F z*_aa (1 - z^2)) =
      ∫ r in Ioo (0:ℝ) 1,
        _as r* ∫ t in (0:ℝ)..1,F (r*t) *_as t:=by
  have h:=_ps (Complex.continuous_ofReal.comp hF)
    (show ∀ t ∈ Icc (0:ℝ) 1, ‖(F t:ℂ)‖ ≤M from by simpa only [Complex.norm_real,Real.norm_eq_abs] using hM)
  simp only [Function.comp_def,Complex.real_smul, ←Complex.ofReal_mul,intervalIntegral.integral_ofReal,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _mp:
    IntegrableOn (fun z:ℝ=>_aa (1 - z^2)) (Ioo 0 1) :=by
  have hi:=_pr (show Continuous (fun _:ℝ=> (1:ℂ)) from continuous_const)
    (show ∀ t ∈ Icc (0:ℝ) 1, ‖(1:ℂ)‖ ≤1 by intros; norm_num)
  have hr:=hi.re
  change IntegrableOn (fun z:ℝ=> ((1:ℂ) * (_aa (1 - z^2) :ℂ)).re) (Ioo 0 1) at hr
  simpa only [one_mul,Complex.ofReal_re] using hr
def _bc (n:ℕ) :ℝ:= ∫ t in (0:ℝ)..1,t^n*_as t
theorem _mq (n:ℕ) :
    (∫ z in Ioo (0:ℝ) 1,z^n*_aa (1 - z^2)) =_bc n^2:=by
  have h:=_pt (show Continuous (fun z:ℝ=>z^n) by fun_prop)
    (show ∀ t ∈ Icc (0:ℝ) 1, |t^n| ≤1 by
      intro t ht
      rw [abs_of_nonneg (pow_nonneg ht.1 _)]
      exact pow_le_one₀ ht.1 ht.2)
  have hin (r:ℝ) : (∫ t in (0:ℝ)..1, (r*t) ^n*_as t) =r^n*_bc n:=by
    simp only [mul_pow,mul_assoc,intervalIntegral.integral_const_mul,_bc]
  simp_rw [hin] at h
  have hout: (∫ r in Ioo (0:ℝ) 1,_as r* (r^n*_bc n)) =
      _bc n*_bc n:=by
    rw [show (fun r:ℝ=>_as r* (r^n*_bc n)) =
      (fun r=>_bc n* (r^n*_as r)) by funext r; ring,
      integral_const_mul, ←integral_Ioc_eq_integral_Ioo,
      ←intervalIntegral.integral_of_le (by norm_num: (0:ℝ) ≤1)]
    rfl
  rw [hout] at h
  simpa only [pow_two] using h
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
theorem _pg (n:ℕ) :
    _bc n= ∫ θ in (0:ℝ)..Real.pi / 2,Real.sin θ^n:=by
  have h:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a:= (0:ℝ)) (b:=Real.pi / 2) (f:=Real.sin) (f':=Real.cos)
    (g:=fun t=>t^n*_as t)
    Real.continuous_sin.continuousOn (fun θ _=>Real.hasDerivAt_sin θ)
    (fun θ hθ=> (Real.cos_pos_of_mem_Ioo ⟨by
      rw [min_eq_left (by positivity)] at hθ
      linarith [hθ.1,Real.pi_pos],by simpa only [max_eq_right (by positivity: (0:ℝ) ≤Real.pi / 2)] using hθ.2⟩).le)
  simp only [Real.sin_zero,Real.sin_pi_div_two] at h
  unfold _bc
  rw [←h]
  apply intervalIntegral.integral_congr_ae
  have hne: ∀ᵐ θ:ℝ ∂volume,θ≠Real.pi / 2:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (Real.pi / 2) :volume {Real.pi / 2} =0)
  filter_upwards [hne] with θ hne hθ
  rw [uIoc_of_le (by positivity)] at hθ
  dsimp only [Function.comp_apply]
  rw [mul_assoc,_fd ⟨hθ.1,lt_of_le_of_ne hθ.2 hne⟩,mul_one]
theorem _pf (n:ℕ) :
    _bc (2*n) = (Real.pi / 2) * (n.centralBinom:ℝ) / 4^n:=by
  rw [_pg]
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [show 2* (n+1) =2*n+2 by omega,integral_sin_pow]
    simp only [Real.sin_zero,zero_pow (by omega:2*n+1≠0),Real.cos_zero,zero_mul,
      Real.sin_pi_div_two,one_pow,Real.cos_pi_div_two,mul_zero,sub_self,zero_div,zero_add]
    rw [ih]
    have hb:=congrArg (fun k:ℕ=> (k:ℝ)) (Nat.succ_mul_centralBinom_succ n)
    push_cast at hb
    push_cast
    rw [pow_succ]
    have hn0: (n:ℝ) +1≠0:=by positivity
    field_simp
    nlinarith [hb]
theorem _lX (n:ℕ) :
    (∫ θ in (0:ℝ)..Real.pi,Real.cos θ^ (2*n)) =Real.pi* (n.centralBinom:ℝ) / 4^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [show 2* (n+1) =2*n+2 by omega,integral_cos_pow]
    simp only [Real.sin_pi,mul_zero,Real.sin_zero,sub_self,zero_div,zero_add]
    rw [ih]
    have hb:=congrArg (fun k:ℕ=> (k:ℝ)) (Nat.succ_mul_centralBinom_succ n)
    push_cast at hb
    push_cast
    rw [pow_succ]
    field_simp
    nlinarith [hb]
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _hq (x:ℝ) :_ad (-x) =_ad x:=by
  simp [_ad,_ay]
theorem _eg (b a:ℝ) :_ah b (-a) =_ah b a:=by
  unfold _ah
  congr 1
  have he:=intervalIntegral.integral_comp_sub_left (a:= (0:ℝ)) (b:=Real.pi)
    (fun θ:ℝ=>_ad (a - b*Real.cos θ)) Real.pi
  simp only [sub_self,sub_zero] at he
  rw [←he]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [Real.cos_pi_sub]
  rw [show -a - b*Real.cos θ= -(a - b* -Real.cos θ) by ring,_hq]
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _hr {t:ℝ} (ht:t ∈ Ioo 0 1) :
    _ad (4*t) =_aa (1 - t^2) / (2*Real.pi^2) :=by
  unfold _ad _ay
  rw [if_pos (by rw [abs_of_pos (by linarith [ht.1] :0<4*t)]; linarith [ht.2])]
  congr 2
  ring
theorem _mr (n:ℕ) :
    IntervalIntegrable (fun t:ℝ=>t^n*_aa (1 - t^2)) volume 0 1:=by
  have hi:= (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)).mpr _mp
  exact IntervalIntegrable.continuousOn_mul hi (by fun_prop)
theorem _nH (n:ℕ) :
    IntervalIntegrable (fun t:ℝ=> (4*t) ^n*_ad (4*t)) volume 0 1:=by
  have hi:=IntervalIntegrable.const_mul (_mr n) ((4:ℝ) ^n / (2*Real.pi^2))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)] at hi ⊢
  apply (integrableOn_congr_fun _ measurableSet_Ioo).mp hi
  intro t ht
  dsimp only
  rw [_hr ht,mul_pow]
  ring
theorem _eO (n:ℕ) :
    IntervalIntegrable (fun c:ℝ=>c^n*_ad c) volume 0 4:=by
  have h:= (IntervalIntegrable.comp_mul_left_iff (f:=fun c:ℝ=>c^n*_ad c)
    (a:= (0:ℝ)) (b:=4) (by norm_num: (4:ℝ) ≠0)).mp
      (by simpa using _nH n)
  exact h
theorem _hx (n:ℕ) (c:ℝ) :
    (-c) ^n*_ad (-c) = (-1:ℝ) ^n* (c^n*_ad c) :=by
  rw [_hq,neg_pow]
  ring
theorem _hy (n:ℕ) :
    IntervalIntegrable (fun c:ℝ=>c^n*_ad c) volume (-4) 0:=by
  have h:IntervalIntegrable (fun c:ℝ=> (-c) ^n*_ad (-c)) volume 0 4:=by
    simp_rw [_hx]
    exact IntervalIntegrable.const_mul (_eO n) ((-1:ℝ) ^n)
  have hh:=h.comp_sub_left 0
  simpa only [sub_zero,zero_sub,neg_neg] using hh.symm
theorem _hv (n:ℕ) :Integrable (fun c:ℝ=>c^n*_ad c) :=by
  have hi:= (_hy n).trans (_eO n)
  have hset:= (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (-4:ℝ) ≤4)).mp hi
  have he: (Ioo (-4:ℝ) 4).indicator (fun c=>c^n*_ad c) =
      (fun c=>c^n*_ad c) :=by
    funext c
    by_cases hc:c ∈ Ioo (-4:ℝ) 4
    · exact indicator_of_mem hc _
    · rw [indicator_of_notMem hc]
      have hnot: ¬|c| <4:=by simpa only [abs_lt,mem_Ioo] using hc
      simp only [_ad,if_neg hnot,mul_zero]
  rw [←he]
  exact hset.integrable_indicator measurableSet_Ioo
theorem _nG (n:ℕ) :
    (∫ c in (0:ℝ)..4,c^n*_ad c) =
      (4^ (n+1) / (2*Real.pi^2)) *_bc n^2:=by
  have h:=intervalIntegral.smul_integral_comp_mul_left (a:= (0:ℝ)) (b:=1)
    (fun c:ℝ=>c^n*_ad c) 4
  simp only [mul_zero,mul_one,smul_eq_mul] at h
  rw [←h]
  have he: (∫ t in (0:ℝ)..1, (4*t) ^n*_ad (4*t)) =
      (4^n / (2*Real.pi^2)) *_bc n^2:=by
    calc
      _= ∫ t in (0:ℝ)..1, (4^n / (2*Real.pi^2)) * (t^n*_aa (1 - t^2)) :=by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le (by norm_num: (0:ℝ) ≤1)]
        have hne: ∀ᵐ t:ℝ ∂volume,t≠1:=by
          apply ae_iff.mpr
          simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (1:ℝ) :volume {(1:ℝ)} =0)
        filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hne] with t ht hne
        rw [_hr ⟨ht.1,lt_of_le_of_ne ht.2 hne⟩,mul_pow]
        ring
      _=_:=by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (by norm_num: (0:ℝ) ≤1),
          integral_Ioc_eq_integral_Ioo,_mq]
  rw [he,pow_succ]
  ring
theorem _hw (n:ℕ) :
    (∫ c:ℝ,c^n*_ad c) =
      (1+ (-1:ℝ) ^n) * ((4^ (n+1) / (2*Real.pi^2)) *_bc n^2) :=by
  have he: (∫ c:ℝ,c^n*_ad c) = ∫ c in (-4:ℝ)..4,c^n*_ad c:=by
    rw [intervalIntegral.integral_of_le (by norm_num: (-4:ℝ) ≤4),integral_Ioc_eq_integral_Ioo]
    have hfun: (Ioo (-4:ℝ) 4).indicator (fun c=>c^n*_ad c) =
        (fun c=>c^n*_ad c) :=by
      funext c
      by_cases hc:c ∈ Ioo (-4:ℝ) 4
      · exact indicator_of_mem hc _
      · rw [indicator_of_notMem hc]
        have hnot: ¬|c| <4:=by simpa only [abs_lt,mem_Ioo] using hc
        simp only [_ad,if_neg hnot,mul_zero]
    conv_lhs=>rw [←hfun]
    exact integral_indicator measurableSet_Ioo
  rw [he, ←intervalIntegral.integral_add_adjacent_intervals
    (_hy n) (_eO n)]
  have hn:=intervalIntegral.integral_comp_neg (fun c:ℝ=>c^n*_ad c)
    (a:= (0:ℝ)) (b:=4)
  simp only [neg_zero] at hn
  simp_rw [_hx] at hn
  rw [intervalIntegral.integral_const_mul] at hn
  rw [←hn,_nG]
  ring
theorem _hu (n:ℕ) :
    (∫ c:ℝ,c^ (2*n) *_ad c) = (n.centralBinom:ℝ) ^2:=by
  rw [_hw,_pf]
  simp only [pow_mul,neg_one_sq,one_pow,one_add_one_eq_two]
  have hp:Real.pi≠0:=Real.pi_ne_zero
  rw [pow_succ,pow_mul]
  field_simp
  have he: (4:ℝ) ^ (n*2) =16^n:=by rw [Nat.mul_comm,pow_mul]; norm_num
  ring_nf
  rw [he]
theorem _nF (n:ℕ) :
    (∫ c:ℝ,c^ (2*n+1) *_ad c) =0:=by
  rw [_hw]
  simp [pow_add,pow_mul]
theorem _ny:Integrable _ad:=by
  simpa only [pow_zero,one_mul] using _hv 0
theorem _ho: (∫ c:ℝ,_ad c) =1:=by
  simpa using _hu 0
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
theorem _dC:Measurable _aa:=by
  have hm:Measurable (fun p:ℝ × ℝ=> (1 - p.1*Real.sin p.2^2) ^ (-(1 / 2:ℝ))) :=by fun_prop
  have h:=hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 (Real.pi / 2)))
  have he:_aa= (fun m:ℝ=> ∫ θ in Ioc (0:ℝ) (Real.pi / 2),
      (1 - m*Real.sin θ^2) ^ (-(1 / 2:ℝ))) :=by
    funext m
    exact intervalIntegral.integral_of_le (by positivity)
  rw [he]
  exact h.measurable
theorem _cJ:Measurable _ad:=by
  unfold _ad _ay
  apply Measurable.ite (isOpen_lt continuous_abs continuous_const).measurableSet
  · exact (_dC.comp (by fun_prop)).div_const _
  · exact measurable_const
theorem _be (b:ℝ) :Measurable (_ah b) :=by
  have hm:Measurable (fun p:ℝ × ℝ=>_ad (p.1 - b*Real.cos p.2)) :=
    _cJ.comp (by fun_prop)
  have h:=hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 Real.pi))
  have he:_ah b= (fun w:ℝ=>Real.pi⁻¹* ∫ θ in Ioc (0:ℝ) Real.pi,
      _ad (w - b*Real.cos θ)) :=by
    funext w
    unfold _ah
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [he]
  exact h.measurable.const_mul _
theorem _eN {x:ℝ} (hx:4≤ |x|) :_ad x=0:=by
  unfold _ad
  exact if_neg (not_lt.mpr hx)
theorem _iV {b w:ℝ} (hb:0≤b) (hw:4+b≤ |w|) :
    _ah b w=0:=by
  unfold _ah
  have he: (fun θ:ℝ=>_ad (w - b*Real.cos θ)) =0:=by
    funext θ
    apply _eN
    have hu: |b*Real.cos θ| ≤b:=by
      rw [abs_mul,abs_of_nonneg hb]
      nlinarith [Real.abs_cos_le_one θ]
    have h:=abs_sub_abs_le_abs_sub w (b*Real.cos θ)
    linarith
  rw [he]
  change Real.pi⁻¹* (∫ _θ in (0:ℝ)..Real.pi, (0:ℝ)) =0
  simp
def _aT (b:ℝ) (F:ℝ→ℂ) (θ w:ℝ) :ℂ:=
  F w* (_ad (w - b*Real.cos θ) :ℂ)
theorem _jj (b:ℝ) {F:ℝ→ℂ} (hF:Continuous F) :
    Measurable (fun p:ℝ × ℝ=>_aT b F p.1 p.2) :=by
  unfold _aT
  exact (hF.measurable.comp measurable_snd).mul
    (Complex.continuous_ofReal.measurable.comp (_cJ.comp (by fun_prop)))
theorem _jk {b M:ℝ} (hb:0≤b) {F:ℝ→ℂ}
    (hM: ∀ w ∈ Icc (-(4+b)) (4+b), ‖F w‖ ≤M) (θ w:ℝ) :
    ‖_aT b F θ w‖ ≤M*_ad (w - b*Real.cos θ) :=by
  unfold _aT
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (_bJ _)]
  by_cases hzero:_ad (w - b*Real.cos θ) =0
  · simp [hzero]
  · have hx: |w - b*Real.cos θ| <4:=by
      by_contra h
      exact hzero (_eN (le_of_not_gt h))
    have hu: |b*Real.cos θ| ≤b:=by
      rw [abs_mul,abs_of_nonneg hb]
      nlinarith [Real.abs_cos_le_one θ]
    have hw: |w| ≤4+b:=by
      have h:=abs_add_le (w - b*Real.cos θ) (b*Real.cos θ)
      rw [sub_add_cancel] at h
      linarith
    exact mul_le_mul_of_nonneg_right (hM w (abs_le.mp hw)) (_bJ _)
theorem _hs (u:ℝ) :Integrable (fun w=>_ad (w - u)) :=by
  exact (measurePreserving_sub_right volume u).integrable_comp_of_integrable _ny
theorem _nz (u:ℝ) : (∫ w:ℝ,_ad (w - u)) =1:=by
  rw [integral_sub_right_eq_self,_ho]
theorem _jg {b M:ℝ} (hb:0≤b) {F:ℝ→ℂ}
    (hF:Continuous F) (hM: ∀ w ∈ Icc (-(4+b)) (4+b), ‖F w‖ ≤M) (θ:ℝ) :
    Integrable (_aT b F θ) :=by
  have hm:Measurable (_aT b F θ) :=
    (_jj b hF).comp (measurable_const.prodMk measurable_id)
  exact ((_hs (b*Real.cos θ)).const_mul M).mono'
    hm.aestronglyMeasurable (Eventually.of_forall (_jk hb hM θ))
theorem _qU {b M:ℝ} (hb:0≤b) {F:ℝ→ℂ}
    (hF:Continuous F) (hM: ∀ w ∈ Icc (-(4+b)) (4+b), ‖F w‖ ≤M) (θ:ℝ) :
    (∫ w:ℝ, ‖_aT b F θ w‖) ≤M:=by
  calc
    _≤ ∫ w:ℝ,M*_ad (w - b*Real.cos θ) :=by
      apply integral_mono (_jg hb hF hM θ).norm
        ((_hs (b*Real.cos θ)).const_mul M)
      exact _jk hb hM θ
    _=_:=by rw [integral_const_mul,_nz,mul_one]
theorem _jh {b M:ℝ} (hb:0≤b) {F:ℝ→ℂ}
    (hF:Continuous F) (hM: ∀ w ∈ Icc (-(4+b)) (4+b), ‖F w‖ ≤M) :
    Integrable (fun p:ℝ × ℝ=>_aT b F p.1 p.2)
      ((volume.restrict (Ioc 0 Real.pi)).prod volume) :=by
  have hm:= (_jj b hF).aestronglyMeasurable
    (μ:= (volume.restrict (Ioc 0 Real.pi)).prod volume)
  apply (integrable_prod_iff hm).mpr
  constructor
  · exact Eventually.of_forall (_jg hb hF hM)
  · have hi:IntegrableOn (fun _:ℝ=>M) (Ioc 0 Real.pi) :=integrableOn_const (hs:=measure_Ioc_lt_top.ne)
    apply hi.mono' hm.norm.integral_prod_right'
    exact Eventually.of_forall fun θ=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]
      exact _qU hb hF hM θ
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
theorem _ji (b:ℝ) (F:ℝ→ℂ) (w:ℝ) :
    (∫ θ in Ioc (0:ℝ) Real.pi,_aT b F θ w) =
      (Real.pi:ℂ) * (F w* (_ah b w:ℂ)) :=by
  unfold _aT _ah
  rw [integral_const_mul,integral_complex_ofReal,
    intervalIntegral.integral_of_le Real.pi_pos.le]
  push_cast
  field_simp
theorem _jl {b M:ℝ} (hb:0≤b) {F:ℝ→ℂ}
    (hF:Continuous F) (hM: ∀ w ∈ Icc (-(4+b)) (4+b), ‖F w‖ ≤M) :
    Integrable (fun w=>F w* (_ah b w:ℂ)) :=by
  have h:= (_jh hb hF hM).integral_prod_right
  have hi:=h.const_mul (Real.pi:ℂ)⁻¹
  have he: (fun w=> (Real.pi:ℂ)⁻¹* ∫ θ in Ioc (0:ℝ) Real.pi,_aT b F θ w) =
      (fun w=>F w* (_ah b w:ℂ)) :=by
    funext w
    rw [_ji, ←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),one_mul]
  rwa [he] at hi
theorem _qV (b:ℝ) (F:ℝ→ℂ) (θ:ℝ) :
    (∫ w:ℝ,_aT b F θ w) =
      ∫ c:ℝ,F (c+b*Real.cos θ) * (_ad c:ℂ) :=by
  have h:=integral_add_right_eq_self (μ:=volume) (_aT b F θ) (b*Real.cos θ)
  simpa only [_aT,add_sub_cancel_right] using h.symm
theorem _qW {b M:ℝ} (hb:0≤b) {F:ℝ→ℂ}
    (hF:Continuous F) (hM: ∀ w ∈ Icc (-(4+b)) (4+b), ‖F w‖ ≤M) :
    (∫ w:ℝ,F w* (_ah b w:ℂ)) =
      (Real.pi:ℂ)⁻¹* ∫ θ in (0:ℝ)..Real.pi,
        ∫ c:ℝ,F (c+b*Real.cos θ) * (_ad c:ℂ) :=by
  have h:=integral_integral_swap (f:=_aT b F) (_jh hb hF hM)
  have hr: (∫ w:ℝ, ∫ θ in Ioc (0:ℝ) Real.pi,_aT b F θ w) =
      (Real.pi:ℂ) * ∫ w:ℝ,F w* (_ah b w:ℂ) :=by
    simp_rw [_ji]
    exact integral_const_mul _ _
  rw [hr] at h
  simp_rw [_qV] at h
  rw [←intervalIntegral.integral_of_le Real.pi_pos.le] at h
  rw [h, ←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),one_mul]
theorem _jm {b M:ℝ} (hb:0≤b) {F:ℝ→ℝ}
    (hF:Continuous F) (hM: ∀ w ∈ Icc (-(4+b)) (4+b), |F w| ≤M) :
    (∫ w:ℝ,F w*_ah b w) =
      Real.pi⁻¹* ∫ θ in (0:ℝ)..Real.pi,
        ∫ c:ℝ,F (c+b*Real.cos θ) *_ad c:=by
  have h:=_qW hb (Complex.continuous_ofReal.comp hF)
    (show ∀ w ∈ Icc (-(4+b)) (4+b), ‖(F w:ℂ)‖ ≤M from by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hM)
  simp only [Function.comp_def, ←Complex.ofReal_mul,integral_complex_ofReal,
    intervalIntegral.integral_ofReal, ←Complex.ofReal_inv] at h
  exact Complex.ofReal_injective h
theorem _bn {b:ℝ} (hb:0≤b) :Integrable (_ah b) :=by
  have hi:=_jl hb (show Continuous (fun _:ℝ=> (1:ℂ)) from continuous_const)
    (show ∀ w ∈ Icc (-(4+b)) (4+b), ‖(1:ℂ)‖ ≤1 by intros; norm_num)
  have hr:=hi.re
  change Integrable (fun w:ℝ=> ((1:ℂ) * (_ah b w:ℂ)).re) at hr
  simpa only [one_mul,Complex.ofReal_re] using hr
theorem _iX {b:ℝ} (hb:0≤b) : (∫ w:ℝ,_ah b w) =1:=by
  have h:=_jm hb (show Continuous (fun _:ℝ=> (1:ℝ)) from continuous_const)
    (show ∀ w ∈ Icc (-(4+b)) (4+b), |(1:ℝ)| ≤1 by intros; norm_num)
  simpa [_ho] using h
end AperyMoments
end
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace AperyMoments
theorem _rd (f:ℕ→ℝ) (n:ℕ) :
    (∑ j ∈ Finset.range (2*n+1),f j) =
      (∑ j ∈ Finset.range (n+1),f (2*j)) + ∑ j ∈ Finset.range n,f (2*j+1) :=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [show 2* (n+1) +1= (2*n+1) +1+1 by omega]
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ (f:=fun j=>f (2*j)) (n+1),
      Finset.sum_range_succ (f:=fun j=>f (2*j+1)) n]
    rw [show 2*n+1+1=2* (n+1) by omega]
    ring
theorem _nJ (n:ℕ) (u:ℝ) :
    (∫ c:ℝ, (c+u) ^n*_ad c) =
      ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ) *u^ (n - j) *
        (∫ c:ℝ,c^j*_ad c) :=by
  have he: (fun c:ℝ=> (c+u) ^n*_ad c) =
      (fun c=> ∑ j ∈ Finset.range (n+1), ((n.choose j:ℝ) *u^ (n - j)) * (c^j*_ad c)) :=by
    funext c
    rw [add_pow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    exact integral_const_mul _ _
  · intro j _
    exact (_hv j).const_mul _
theorem _nI (n:ℕ) (u:ℝ) :
    (∫ c:ℝ, (c+u) ^ (2*n) *_ad c) =
      ∑ j ∈ Finset.range (n+1), ((2*n).choose (2*j) :ℝ) *
        u^ (2* (n - j)) * (j.centralBinom:ℝ) ^2:=by
  rw [_nJ,_rd]
  have hodd: (∑ j ∈ Finset.range n, ((2*n).choose (2*j+1) :ℝ) *
      u^ (2*n - (2*j+1)) * ∫ c:ℝ,c^ (2*j+1) *_ad c) =0:=by
    simp only [_nF,mul_zero,Finset.sum_const_zero]
  rw [hodd,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [_hu,Nat.mul_sub_left_distrib]
end AperyMoments
end
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace AperyMoments
theorem _qS {b:ℝ} (hb:0≤b) (n:ℕ) :
    Integrable (fun w:ℝ=>w^n*_ah b w) :=by
  have hi:=_jl hb (show Continuous (fun w:ℝ=> ((w^n:ℝ) :ℂ)) by fun_prop)
    (show ∀ w ∈ Icc (-(4+b)) (4+b), ‖((w^n:ℝ) :ℂ)‖ ≤ (4+b) ^n by
      intro w hw
      rw [Complex.norm_real,Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg w) (abs_le.mpr hw) n)
  have hr:=hi.re
  change Integrable (fun w:ℝ=> (((w^n:ℝ) :ℂ) * (_ah b w:ℂ)).re) at hr
  simpa only [←Complex.ofReal_mul,Complex.ofReal_re] using hr
theorem _qP {b:ℝ} (hb:0≤b) (n:ℕ) :
    (∫ w:ℝ,w^ (2*n) *_ah b w) =
      ∑ j ∈ Finset.range (n+1), ((2*n).choose (2*j) :ℝ) * (j.centralBinom:ℝ) ^2*
        (b^2 / 4) ^ (n - j) * ((n - j).centralBinom:ℝ) :=by
  have h:=_jm hb (show Continuous (fun w:ℝ=>w^ (2*n)) by fun_prop)
    (show ∀ w ∈ Icc (-(4+b)) (4+b), |w^ (2*n)| ≤ (4+b) ^ (2*n) by
      intro w hw
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg w) (abs_le.mpr hw) (2*n))
  rw [h]
  simp_rw [_nI]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have he: (fun θ:ℝ=> ((2*n).choose (2*j) :ℝ) *
        (b*Real.cos θ) ^ (2* (n - j)) * (j.centralBinom:ℝ) ^2) =
        (fun θ=> (((2*n).choose (2*j) :ℝ) *b^ (2* (n - j)) * (j.centralBinom:ℝ) ^2) *
          Real.cos θ^ (2* (n - j))) :=by funext θ; rw [mul_pow]; ring
    rw [he,intervalIntegral.integral_const_mul,_lX,div_pow,pow_mul]
    field_simp
  · intro j _
    apply Continuous.intervalIntegrable
    fun_prop
theorem _qQ {b:ℝ} (_hb:0≤b) (n:ℕ) :
    (∫ w:ℝ,w^ (2*n+1) *_ah b w) =0:=by
  have h:=integral_neg_eq_self (μ:=volume) (fun w:ℝ=>w^ (2*n+1) *_ah b w)
  have he: (fun w:ℝ=> (-w) ^ (2*n+1) *_ah b (-w)) =
      (fun w=> -(w^ (2*n+1) *_ah b w)) :=by
    funext w
    rw [_eg]
    simp [pow_add,pow_mul]
  rw [he,integral_neg] at h
  linarith
theorem _qR {α:ℝ} (hα:0≤α) (n:ℕ) :
    (∫ w:ℝ,w^ (2*n) *_ah (2*Real.sqrt α) w) =
      ∑ j ∈ Finset.range (n+1), ((2*n).choose (2*j) :ℝ) * (j.centralBinom:ℝ) ^2*
        α^ (n - j) * ((n - j).centralBinom:ℝ) :=by
  rw [_qP (by positivity)]
  have he: (2*Real.sqrt α) ^2 / 4=α:=by rw [mul_pow,Real.sq_sqrt hα]; ring
  rw [he]
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
def _aq (h:ℝ→ℝ) (z:ℂ) (t:ℝ) :ℂ:= (h t:ℂ) / (z - t)
def _bH (h:ℝ→ℝ) (z:ℂ) (t:ℝ) :ℂ:= -(h t:ℂ) / (z - t) ^2
def _aj (h:ℝ→ℝ) (z:ℂ) :ℂ:= ∫ t:ℝ,_aq h z t
theorem _eA {h:ℝ→ℝ} (hh:Measurable h) (z:ℂ) :
    Measurable (_aq h z) :=by
  unfold _aq
  exact (Complex.continuous_ofReal.measurable.comp hh).div (by fun_prop)
theorem _mc {h:ℝ→ℝ} (hh:Measurable h) (z:ℂ) :
    Measurable (_bH h z) :=by
  unfold _bH
  exact (Complex.continuous_ofReal.measurable.comp hh).neg.div (by fun_prop)
theorem _gB {h:ℝ→ℝ} {z:ℂ} {δ:ℝ} (hδ:0<δ)
    (hsep: ∀ t,h t≠0→δ≤ ‖z - t‖) (t:ℝ) :
    ‖_aq h z t‖ ≤ |h t| / δ:=by
  by_cases ht:h t=0
  · simp [_aq,ht]
  · unfold _aq
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hδ (hsep t ht)
theorem _mb {h:ℝ→ℝ} {z:ℂ} {δ:ℝ} (hδ:0<δ)
    (hsep: ∀ t,h t≠0→δ≤ ‖z - t‖) (t:ℝ) :
    ‖_bH h z t‖ ≤ |h t| / δ^2:=by
  by_cases ht:h t=0
  · simp [_bH,ht]
  · unfold _bH
    rw [norm_div,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ)
    nlinarith [hsep t ht,norm_nonneg (z - t)]
theorem _bU {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {z:ℂ} {δ:ℝ} (hδ:0<δ) (hsep: ∀ t,h t≠0→δ≤ ‖z - t‖) :
    Integrable (_aq h z) :=
  (hi.abs.div_const δ).mono' (_eA hh z).aestronglyMeasurable
    (Eventually.of_forall (_gB hδ hsep))
theorem _md {h:ℝ→ℝ} {z:ℂ} {t:ℝ}
    (hsep:h t≠0→z - t≠0) :
    HasDerivAt (fun w=>_aq h w t) (_bH h z t) z:=by
  by_cases ht:h t=0
  · simpa only [_aq,_bH,ht,Complex.ofReal_zero,neg_zero,zero_div] using
      (hasDerivAt_const z (0:ℂ))
  · have hd:= ((hasDerivAt_id z).sub_const (t:ℂ)).inv (hsep ht)
    have hd':=hd.const_mul (h t:ℂ)
    convert! hd' using 1<;>try rfl
    · unfold _bH
      simp only [one_mul,div_eq_mul_inv,neg_mul,mul_neg,id_eq]
theorem _cC {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {z:ℂ} {δ:ℝ} (hδ:0<δ) (hsep: ∀ t,h t≠0→δ≤ ‖z - t‖) :
    DifferentiableAt ℂ (_aj h) z:=by
  have hδ2:0<δ / 2:=by positivity
  have hnear: ∀ w ∈ ball z (δ / 2), ∀ t,h t≠0→δ / 2≤ ‖w - t‖ :=by
    intro w hw t ht
    have hd: ‖z - w‖ <δ / 2:=by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hw
    have hn:=norm_add_le (z - w) (w - (t:ℂ))
    rw [sub_add_sub_cancel] at hn
    linarith [hsep t ht]
  have hd:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=_aq h) (F':=_bH h) (μ:=volume)
    (bound:=fun t=> |h t| / (δ / 2) ^2) (s:=ball z (δ / 2)) (ball_mem_nhds z hδ2)
    (Eventually.of_forall fun w=> (_eA hh w).aestronglyMeasurable)
    (_bU hh hi hδ hsep)
    (_mc hh z).aestronglyMeasurable
    (Eventually.of_forall fun t w hw=>_mb hδ2 (hnear w hw) t)
    (hi.abs.div_const _)
    (Eventually.of_forall fun t w hw=>_md (fun ht=>
      norm_pos_iff.mp (hδ2.trans_le (hnear w hw t ht))))
  exact hd.2.differentiableAt
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _cX (B:ℝ) :Set ℂ:= {z | z.im≠0∨B< |z.re|}
theorem _jH (B:ℝ) :IsOpen (_cX B) :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_re.abs)
theorem _bQ {z:ℂ} (_hz:z.im≠0) (t:ℝ) :
    |z.im| ≤ ‖z - t‖ :=by
  simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using Complex.abs_im_le_norm (z - t)
theorem _fI {B:ℝ} {z:ℂ} {t:ℝ} (ht: |t| ≤B) :
    |z.re| - B≤ ‖z - t‖ :=by
  have h:=abs_sub_abs_le_abs_sub z.re t
  have h':=Complex.abs_re_le_norm (z - t)
  simp only [Complex.sub_re,Complex.ofReal_re] at h'
  linarith
theorem _mf {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {B:ℝ} (hs: ∀ t,h t≠0→ |t| ≤B) :
    AnalyticOnNhd ℂ (_aj h) (_cX B) :=by
  apply DifferentiableOn.analyticOnNhd _ (_jH B)
  intro z hz
  rcases hz with hz | hz
  · exact (_cC hh hi (abs_pos.mpr hz)
      (fun t _=>_bQ hz t)).differentiableWithinAt
  · exact (_cC hh hi (sub_pos.mpr hz)
      (fun t ht=>_fI (hs t ht))).differentiableWithinAt
def _ap (b:ℝ) :ℂ→ℂ:=_aj (_ah b)
theorem _dl {b t:ℝ} (hb:0≤b) (ht:_ah b t≠0) :
    |t| ≤4+b:=by
  by_contra h
  exact ht (_iV hb (le_of_not_ge h))
theorem _iQ {b:ℝ} (hb:0≤b) :
    AnalyticOnNhd ℂ (_ap b) (_cX (4+b)) :=
  _mf (_be b) (_bn hb)
    (fun _ ht=>_dl hb ht)
theorem _qx {b:ℝ} (hb:0≤b) {z:ℂ}
    (hz:z ∈ _cX (4+b)) :Integrable (_aq (_ah b) z) :=by
  rcases hz with hz | hz
  · exact _bU (_be b) (_bn hb)
      (abs_pos.mpr hz) (fun t _=>_bQ hz t)
  · exact _bU (_be b) (_bn hb)
      (sub_pos.mpr hz) (fun _ ht=>_fI (_dl hb ht))
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
def _bV (F:ℂ→ℂ) (a r:ℝ) (z:ℂ) :ℂ:=
  ∫ t in (a - r)..(a+r), (F (t:ℂ) - F z) / (z - t)
theorem _fe {a r t:ℝ} (_hr:0≤r) (ht:t ∈ Icc (a - r) (a+r)) :
    (t:ℂ) ∈ closedBall (a:ℂ) r:=by
  rw [mem_closedBall,dist_eq_norm, ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor<;>linarith [ht.1,ht.2]
theorem _nP {F:ℂ→ℂ} {a r:ℝ} {K:NNReal}
    (hF:LipschitzOnWith K F (closedBall (a:ℂ) (2*r)))
    {z:ℂ} (hz:z ∈ closedBall (a:ℂ) (2*r)) {t:ℝ}
    (ht: (t:ℂ) ∈ closedBall (a:ℂ) (2*r)) :
    ‖(F (t:ℂ) - F z) / (z - t)‖ ≤ (K:ℝ) :=by
  by_cases hzt:z - (t:ℂ) =0
  · rw [hzt,div_zero,norm_zero]
    exact K.coe_nonneg
  · rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hzt)).mpr
    simpa only [norm_sub_rev] using hF.norm_sub_le ht hz
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
def _bt (h:ℝ→ℝ) (a r:ℝ) :ℝ→ℝ:= (Icc (a - r) (a+r))ᶜ.indicator h
theorem _eB (h:ℝ→ℝ) {s:Set ℝ} (hs:MeasurableSet s) (z:ℂ) :
    _aj (s.indicator h) z= ∫ t in s,_aq h z t:=by
  unfold _aj
  have he:_aq (s.indicator h) z=s.indicator (_aq h z) :=by
    funext t
    by_cases ht:t ∈ s<;>simp [_aq,ht]
  rw [he,integral_indicator hs]
theorem _ii {h:ℝ→ℝ} (hh:Measurable h) (a r:ℝ) :
    Measurable (_bt h a r) :=hh.indicator measurableSet_Icc.compl
theorem _ih {h:ℝ→ℝ} (hi:Integrable h) (a r:ℝ) :
    Integrable (_bt h a r) :=hi.indicator measurableSet_Icc.compl
theorem _ij (h:ℝ→ℝ) {a r:ℝ} (_hr:0<r) (t:ℝ)
    (ht:_bt h a r t≠0) :r≤ ‖(a:ℂ) - t‖ :=by
  have hout:t ∉ Icc (a - r) (a+r) :=by
    intro hmem
    exact ht (indicator_of_notMem (by simpa using hmem) h)
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  by_contra hh
  have habs:=abs_lt.mp (lt_of_not_ge hh)
  exact hout ⟨by linarith,by linarith⟩
theorem _oV {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {a r:ℝ} (hr:0<r) :
    ContinuousAt (_aj (_bt h a r)) (a:ℂ) :=
  (_cC (_ii hh a r)
    (_ih hi a r) hr (_ij h hr)).continuousAt
theorem _nO {F:ℂ→ℂ} {a r:ℝ} (hr:0<r) {K:NNReal}
    (hF:LipschitzOnWith K F (closedBall (a:ℂ) (2*r))) {z:ℂ} (hz:z.im≠0) :
    IntervalIntegrable (fun t:ℝ=> (F (t:ℂ) - F z) / (z - t)) volume (a - r) (a+r) :=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith:a - r≤a+r)]
  have hFr:ContinuousOn (fun t:ℝ=>F (t:ℂ)) (Icc (a - r) (a+r)) :=by
    apply hF.continuousOn.comp (by fun_prop)
    intro t ht
    exact (closedBall_subset_closedBall (by linarith:r≤2*r)) (_fe hr.le ht)
  apply ContinuousOn.div (hFr.sub continuousOn_const) (by fun_prop)
  intro t _ he
  have h:=congrArg Complex.im he
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at h
  exact hz h
theorem _kt {z:ℂ} (hz:z.im≠0) (a b:ℝ) :
    IntervalIntegrable (fun t:ℝ=> (z - t)⁻¹) volume a b:=by
  apply Continuous.intervalIntegrable
  apply Continuous.inv₀ (by fun_prop)
  intro t ht
  have h:=congrArg Complex.im ht
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at h
  exact hz h
theorem _gH {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {F:ℂ→ℂ} {a r:ℝ} (hr:0<r) {K:NNReal}
    (hF:LipschitzOnWith K F (closedBall (a:ℂ) (2*r)))
    (heq: ∀ t ∈ Icc (a - r) (a+r), (h t:ℂ) =F (t:ℂ))
    {z:ℂ} (hz:z.im≠0) :
    _aj h z=_aj (_bt h a r) z+
      _bV F a r z+F z* ∫ t in (a - r)..(a+r), (z - t)⁻¹:=by
  have hiK:=_bU hh hi (abs_pos.mpr hz) (fun t _=>_bQ hz t)
  have hs:=integral_add_compl (s:=Icc (a - r) (a+r)) measurableSet_Icc hiK
  have hout:_aj (_bt h a r) z=
      ∫ t in (Icc (a - r) (a+r))ᶜ,_aq h z t:=
    _eB h measurableSet_Icc.compl z
  have hin: (∫ t in Icc (a - r) (a+r),_aq h z t) =
      _bV F a r z+F z* ∫ t in (a - r)..(a+r), (z - t)⁻¹:=by
    rw [integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le (by linarith:a - r≤a+r)]
    unfold _bV
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add
      (_nO hr hF hz)
      (IntervalIntegrable.const_mul (_kt hz _ _) (F z))]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith:a - r≤a+r)] at ht
    dsimp only
    unfold _aq
    rw [heq t ht]
    ring
  change _=_aj h z at hs
  rw [hin, ←hout] at hs
  rw [←hs]
  ring
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
theorem _hF {F:ℂ→ℂ} {a r:ℝ} (hr:0<r) {K:NNReal}
    (hF:LipschitzOnWith K F (closedBall (a:ℂ) (2*r)))
    {z₀:ℂ} (hz₀:z₀ ∈ ball (a:ℂ) r) :
    ContinuousAt (_bV F a r) z₀:=by
  have hFr:ContinuousOn (fun t:ℝ=>F (t:ℂ)) (Ioc (a - r) (a+r)) :=by
    apply hF.continuousOn.comp (by fun_prop)
    intro t ht
    exact (closedBall_subset_closedBall (by linarith:r≤2*r))
      (_fe hr.le ⟨ht.1.le,ht.2⟩)
  have hFa:ContinuousAt F z₀:=hF.continuousOn.continuousAt
    (mem_of_superset (isOpen_ball.mem_nhds hz₀)
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith:r≤2*r))))
  change Tendsto _ _ _
  unfold _bV
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _:ℝ=> (K:ℝ))
  · apply Eventually.of_forall
    intro z
    rw [uIoc_of_le (by linarith:a - r≤a+r)]
    exact ((hFr.aestronglyMeasurable measurableSet_Ioc).sub aestronglyMeasurable_const).mul
      ((show Measurable (fun t:ℝ=> (z - (t:ℂ))⁻¹) by fun_prop).aestronglyMeasurable)
  · filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    apply Eventually.of_forall
    intro t ht
    rw [uIoc_of_le (by linarith:a - r≤a+r)] at ht
    apply _nP hF
    · exact (closedBall_subset_closedBall (by linarith:r≤2*r)) (ball_subset_closedBall hz)
    · exact (closedBall_subset_closedBall (by linarith:r≤2*r))
        (_fe hr.le ⟨ht.1.le,ht.2⟩)
  · exact intervalIntegrable_const
  · have hne: ∀ᵐ t:ℝ ∂volume,t≠z₀.re:=by
      apply ae_iff.mpr
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton z₀.re:volume {z₀.re} =0)
    filter_upwards [hne] with t ht _
    have hden:z₀ - (t:ℂ) ≠0:=by
      intro he
      have hre:=congrArg Complex.re he
      simp only [Complex.sub_re,Complex.ofReal_re,Complex.zero_re] at hre
      exact ht (sub_eq_zero.mp hre).symm
    exact ((continuousAt_const.sub hFa).div (by fun_prop) hden).tendsto
end AperyMoments
end
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace AperyMoments
def _bP (a b:ℝ) (z:ℂ) :ℂ:= ∫ t in a..b, (z-(t:ℂ))⁻¹
theorem _fD (a b:ℝ) {z:ℂ} (hz:z.im≠0) :
    _bP a b z=Complex.log (z-a)-Complex.log (z-b) :=by
  have hn (t:ℝ) :z-(t:ℂ) ≠0:=by
    intro h
    have:=congrArg Complex.im h
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at this
    exact hz this
  have hd (t:ℝ) :HasDerivAt (fun s:ℝ=> -Complex.log (z-s)) (z-t)⁻¹ t:=by
    have hs:z-(t:ℂ) ∈ Complex.slitPlane:=by
      right
      simpa using hz
    have h:= ((Complex.hasDerivAt_log hs).comp (t:ℂ)
      ((hasDerivAt_id (t:ℂ)).const_sub z)).neg
    simpa using h.comp_ofReal
  have hc:Continuous (fun t:ℝ=> (z-(t:ℂ))⁻¹) :=
    (continuous_const.sub Complex.continuous_ofReal).inv₀ hn
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t)
    (hc.intervalIntegrable a b)
  simpa only [_bP,neg_sub_neg] using h
theorem _rf (b x:ℝ) (hxb:x<b) :
    Tendsto (fun z:ℂ=>Complex.log (z-b))
      (𝓝[{z:ℂ | 0<z.im}] (x:ℂ))
      (𝓝 ((Real.log (b-x) :ℂ) +Real.pi*Complex.I)) :=by
  have hs:Tendsto (fun z:ℂ=>z-b)
      (𝓝[{z:ℂ | 0<z.im}] (x:ℂ))
      (𝓝[{z:ℂ | 0≤z.im}] ((x-b:ℝ):ℂ)) :=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_sub,Pi.sub_apply,id_eq] using
        ((show Continuous (fun z:ℂ=>z-b) by fun_prop).tendsto (x:ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using le_of_lt hz
  have h:= (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z:= ((x-b:ℝ):ℂ)) (by simpa using sub_neg.mpr hxb) (by simp)).comp hs
  have he: ‖((x-b:ℝ):ℂ)‖=b-x:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hxb)]
    ring
  simpa only [he,Function.comp_def] using h
theorem _re (b x:ℝ) (hxb:x<b) :
    Tendsto (fun z:ℂ=>Complex.log (z-b))
      (𝓝[{z:ℂ | z.im<0}] (x:ℂ))
      (𝓝 ((Real.log (b-x) :ℂ) - Real.pi*Complex.I)) :=by
  have hs:Tendsto (fun z:ℂ=>z-b)
      (𝓝[{z:ℂ | z.im<0}] (x:ℂ))
      (𝓝[{z:ℂ | z.im<0}] ((x-b:ℝ):ℂ)) :=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_sub,Pi.sub_apply,id_eq] using
        ((show Continuous (fun z:ℂ=>z-b) by fun_prop).tendsto (x:ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
  have h:= (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z:= ((x-b:ℝ):ℂ)) (by simpa using sub_neg.mpr hxb) (by simp)).comp hs
  have he: ‖((x-b:ℝ):ℂ)‖=b-x:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hxb)]
    ring
  simpa only [he,Function.comp_def] using h
theorem _jn (a x:ℝ) (hax:a<x) :
    Tendsto (fun z:ℂ=>Complex.log (z-a)) (𝓝 (x:ℂ))
      (𝓝 (Real.log (x-a) :ℂ)) :=by
  have hs: (x:ℂ)-a ∈ Complex.slitPlane:=by
    left
    simpa using sub_pos.mpr hax
  have h:= (Complex.hasDerivAt_log hs).continuousAt.tendsto.comp
    ((show Continuous (fun z:ℂ=>z-a) by fun_prop).tendsto (x:ℂ))
  simpa only [Function.comp_def, ←Complex.ofReal_sub,
    ←Complex.ofReal_log (le_of_lt (sub_pos.mpr hax))] using h
theorem _jJ (a b x:ℝ) (hax:a<x) (hxb:x<b) :
    Tendsto (_bP a b) (𝓝[{z:ℂ | 0<z.im}] (x:ℂ))
      (𝓝 ((Real.log (x-a) :ℂ)-(Real.log (b-x) :ℂ)-Real.pi*Complex.I)) :=by
  have h:= ((_jn a x hax).mono_left nhdsWithin_le_nhds).sub
    (_rf b x hxb)
  have he: (fun z:ℂ=>Complex.log (z-a)-Complex.log (z-b)) =ᶠ[
      𝓝[{z:ℂ | 0<z.im}] (x:ℂ)] _bP a b:=by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (_fD a b (ne_of_gt hz)).symm
  simpa only [sub_add_eq_sub_sub] using h.congr' he
theorem _jI (a b x:ℝ) (hax:a<x) (hxb:x<b) :
    Tendsto (_bP a b) (𝓝[{z:ℂ | z.im<0}] (x:ℂ))
      (𝓝 ((Real.log (x-a) :ℂ)-(Real.log (b-x) :ℂ)+Real.pi*Complex.I)) :=by
  have h:= ((_jn a x hax).mono_left nhdsWithin_le_nhds).sub
    (_re b x hxb)
  have he: (fun z:ℂ=>Complex.log (z-a)-Complex.log (z-b)) =ᶠ[
      𝓝[{z:ℂ | z.im<0}] (x:ℂ)] _bP a b:=by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (_fD a b (ne_of_lt hz)).symm
  simpa only [sub_sub_eq_add_sub,sub_add_eq_add_sub] using h.congr' he
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
theorem _ig {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {a r:ℝ} (hr:0<r) {z:ℂ} (hz:z ∈ ball (a:ℂ) r) :
    DifferentiableAt ℂ (_aj (_bt h a r)) z:=by
  have hn: ‖z - (a:ℂ)‖ <r:=by simpa only [mem_ball,dist_eq_norm] using hz
  apply _cC (_ii hh a r)
    (_ih hi a r) (sub_pos.mpr hn)
  intro t ht
  have hs:=_ij h hr t ht
  have ht':=norm_sub_le_norm_sub_add_norm_sub (a:ℂ) z (t:ℂ)
  rw [norm_sub_rev (a:ℂ) z] at ht'
  linarith
def _ct (h:ℝ→ℝ) (F:ℂ→ℂ) (a r x:ℝ) :ℂ:=
  _aj (_bt h a r) (x:ℂ) +
    _bV F a r (x:ℂ) +
    F (x:ℂ) * ((Real.log (x - (a - r)) :ℂ) - (Real.log (a+r - x) :ℂ))
theorem _mm {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {F:ℂ→ℂ} {a r:ℝ} (hr:0<r) {K:NNReal}
    (hF:LipschitzOnWith K F (closedBall (a:ℂ) (2*r)))
    (heq: ∀ t ∈ Icc (a - r) (a+r), (h t:ℂ) =F (t:ℂ))
    {x:ℝ} (hx:x ∈ Ioo (a - r) (a+r)) :
    Tendsto (_aj h) (𝓝[{z:ℂ | 0<z.im}] (x:ℂ))
      (𝓝 (_ct h F a r x - Real.pi*Complex.I*F (x:ℂ))) :=by
  have hxb: (x:ℂ) ∈ ball (a:ℂ) r:=by
    rw [mem_ball,dist_eq_norm, ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor<;>linarith [hx.1,hx.2]
  have hcF:ContinuousAt F (x:ℂ) :=hF.continuousOn.continuousAt
    (mem_of_superset (isOpen_ball.mem_nhds hxb)
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith:r≤2*r))))
  have ho:= ((_ig hh hi hr hxb).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s:= {z:ℂ | 0<z.im}))
  have hR:= (_hF hr hF hxb).tendsto.mono_left
    (nhdsWithin_le_nhds (s:= {z:ℂ | 0<z.im}))
  have hI:=_jJ (a-r) (a+r) x hx.1 hx.2
  have hl:= (ho.add hR).add ((hcF.tendsto.mono_left nhdsWithin_le_nhds).mul hI)
  have he: (fun z=>_aj (_bt h a r) z+
      _bV F a r z+F z*_bP (a-r) (a+r) z) =ᶠ[
      𝓝[{z:ℂ | 0<z.im}] (x:ℂ)] _aj h:=by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (_gH hh hi hr hF heq (ne_of_gt hz)).symm
  convert hl.congr' he using 1
  congr 1
  unfold _ct
  ring
theorem _ml {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {F:ℂ→ℂ} {a r:ℝ} (hr:0<r) {K:NNReal}
    (hF:LipschitzOnWith K F (closedBall (a:ℂ) (2*r)))
    (heq: ∀ t ∈ Icc (a - r) (a+r), (h t:ℂ) =F (t:ℂ))
    {x:ℝ} (hx:x ∈ Ioo (a - r) (a+r)) :
    Tendsto (_aj h) (𝓝[{z:ℂ | z.im<0}] (x:ℂ))
      (𝓝 (_ct h F a r x+Real.pi*Complex.I*F (x:ℂ))) :=by
  have hxb: (x:ℂ) ∈ ball (a:ℂ) r:=by
    rw [mem_ball,dist_eq_norm, ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor<;>linarith [hx.1,hx.2]
  have hcF:ContinuousAt F (x:ℂ) :=hF.continuousOn.continuousAt
    (mem_of_superset (isOpen_ball.mem_nhds hxb)
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith:r≤2*r))))
  have ho:= ((_ig hh hi hr hxb).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s:= {z:ℂ | z.im<0}))
  have hR:= (_hF hr hF hxb).tendsto.mono_left
    (nhdsWithin_le_nhds (s:= {z:ℂ | z.im<0}))
  have hI:=_jI (a-r) (a+r) x hx.1 hx.2
  have hl:= (ho.add hR).add ((hcF.tendsto.mono_left nhdsWithin_le_nhds).mul hI)
  have he: (fun z=>_aj (_bt h a r) z+
      _bV F a r z+F z*_bP (a-r) (a+r) z) =ᶠ[
      𝓝[{z:ℂ | z.im<0}] (x:ℂ)] _aj h:=by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (_gH hh hi hr hF heq (ne_of_lt hz)).symm
  convert hl.congr' he using 1
  congr 1
  unfold _ct
  ring
end AperyMoments
end
section
open Set Filter
open scoped Topology
namespace AperyMoments
theorem _dP:Dense {z:ℂ | z.im≠0} :=by
  rw [Metric.dense_iff]
  intro z r hr
  by_cases hz:z.im=0
  · refine ⟨z+ (r / 2:ℝ) *Complex.I, ?_, ?_⟩
    · rw [Metric.mem_ball,dist_eq_norm]
      simpa [norm_mul,abs_of_pos hr] using (show r / 2<r by linarith)
    · simp only [mem_ofPred_eq,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero,hz,
        zero_add]
      exact ne_of_gt (half_pos hr)
  · exact ⟨z,Metric.mem_ball_self hr,hz⟩
theorem _du {F:ℂ→ℂ} {c:ℂ} {r:ℝ}
    (hcont: ∀ z ∈ Metric.ball c r,z.im≠0→ContinuousAt F z)
    (hl: ∀ x:ℝ, (x:ℂ) ∈ Metric.ball c r→
      Tendsto F (𝓝[{z:ℂ | z.im<0}] (x:ℂ)) (𝓝 (F (x:ℂ))))
    (hu: ∀ x:ℝ, (x:ℂ) ∈ Metric.ball c r→
      Tendsto F (𝓝[{z:ℂ | 0<z.im}] (x:ℂ)) (𝓝 (F (x:ℂ)))) :
    ContinuousOn F (Metric.ball c r) :=by
  let S:Set ℂ:= {z | z.im≠0}
  have hlim: ∀ z ∈ Metric.ball c r,Tendsto F (𝓝[S] z) (𝓝 (F z)) :=by
    intro z hz
    by_cases hi:z.im=0
    · have he: (z.re:ℂ) =z:=by apply Complex.ext<;>simp [hi]
      have hs:S= {z:ℂ | z.im<0} ∪ {z:ℂ | 0<z.im} :=by
        ext w
        simp only [S,mem_ofPred_eq,mem_union]
        exact ne_iff_lt_or_gt
      rw [hs,nhdsWithin_union]
      have h1:=hl z.re (by simpa [he] using hz)
      have h2:=hu z.re (by simpa [he] using hz)
      simpa only [he] using h1.sup h2
    · exact (hcont z hz hi).tendsto.mono_left nhdsWithin_le_nhds
  have hsub: ∀ z ∈ Metric.ball c r,
      Tendsto (fun w:S=>F w) (comap Subtype.val (𝓝 z)) (𝓝 (F z)) :=by
    intro z hz
    change Tendsto (F ∘ Subtype.val) _ _
    rw [←tendsto_map'_iff]
    simpa only [map_comap,Subtype.range_val,nhdsWithin] using hlim z hz
  intro z hz
  have hn:Metric.ball c r ∈ 𝓝 z:=Metric.isOpen_ball.mem_nhds hz
  have hext:ContinuousAt (_dP.extend (fun w:S=>F w)) z:=by
    apply _dP.continuousAt_extend
    filter_upwards [hn] with w hw
    exact ⟨F w,hsub w hw⟩
  have heq:F=ᶠ[𝓝 z] _dP.extend (fun w:S=>F w) :=by
    filter_upwards [hn] with w hw
    exact (_dP.extend_eq_of_tendsto (hsub w hw)).symm
  exact (hext.congr_of_eventuallyEq heq).continuousWithinAt
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
def _bp (h:ℝ→ℝ) (F:ℂ→ℂ) (a r:ℝ) (z:ℂ) :ℂ:=
  if z.im<0 then _aj h z - 2*Real.pi*Complex.I*F z
  else if 0<z.im then _aj h z
  else _ct h F a r z.re - Real.pi*Complex.I*F z
theorem _el (h:ℝ→ℝ) (F:ℂ→ℂ) (a r:ℝ)
    {z:ℂ} (hz:0<z.im) :_bp h F a r z=_aj h z:=by
  simp [_bp,hz,not_lt.mpr hz.le]
theorem _ek (h:ℝ→ℝ) (F:ℂ→ℂ) (a r:ℝ)
    {z:ℂ} (hz:z.im<0) :_bp h F a r z=
      _aj h z - 2*Real.pi*Complex.I*F z:=by
  simp [_bp,hz]
theorem _fH (h:ℝ→ℝ) (F:ℂ→ℂ) (a r x:ℝ) :
    _bp h F a r (x:ℂ) =
      _ct h F a r x - Real.pi*Complex.I*F (x:ℂ) :=by
  simp [_bp]
theorem _fG {h:ℝ→ℝ}
    (hh:Measurable h) (hi:Integrable h) {F:ℂ→ℂ} {a r:ℝ} {z:ℂ}
    (hF:DifferentiableAt ℂ F z) (hz:z.im≠0) :
    DifferentiableAt ℂ (_bp h F a r) z:=by
  have hg:=_cC hh hi (abs_pos.mpr hz)
    (fun t _=>_bQ hz t)
  rcases lt_or_gt_of_ne hz with hz | hz
  · apply (hg.sub (hF.const_mul (2*Real.pi*Complex.I))).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (Iio_mem_nhds hz)] with w hw
    exact _ek h F a r hw
  · apply hg.congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hz)] with w hw
    exact _el h F a r hw
theorem _jM {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {F:ℂ→ℂ} {a r:ℝ} (hr:0<r) {K:NNReal}
    (hF:LipschitzOnWith K F (closedBall (a:ℂ) (2*r)))
    (hA:AnalyticOnNhd ℂ F (ball (a:ℂ) r))
    (heq: ∀ t ∈ Icc (a - r) (a+r), (h t:ℂ) =F (t:ℂ)) :
    ContinuousOn (_bp h F a r) (ball (a:ℂ) r) :=by
  apply _du
  · intro z hz hzi
    exact (_fG hh hi (hA z hz).differentiableAt hzi).continuousAt
  · intro x hx
    have hxi:x ∈ Ioo (a-r) (a+r) :=by
      rw [mem_ball,dist_eq_norm, ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt] at hx
      constructor<;>linarith [hx.1,hx.2]
    have hl:= (_ml hh hi hr hF heq hxi).sub
      (((hA (x:ℂ) hx).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s:= {z:ℂ | z.im<0}))).const_mul (2*Real.pi*Complex.I))
    have he: (fun z=>_aj h z - 2*Real.pi*Complex.I*F z) =ᶠ[
        𝓝[{z:ℂ | z.im<0}] (x:ℂ)] _bp h F a r:=by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (_ek h F a r hz).symm
    rw [_fH]
    convert hl.congr' he using 1
    congr 1
    ring
  · intro x hx
    have hxi:x ∈ Ioo (a-r) (a+r) :=by
      rw [mem_ball,dist_eq_norm, ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt] at hx
      constructor<;>linarith [hx.1,hx.2]
    rw [_fH]
    apply (_mm hh hi hr hF heq hxi).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (_el h F a r hz).symm
theorem _jL {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {F:ℂ→ℂ} {a r:ℝ} (hr:0<r) {K:NNReal}
    (hF:LipschitzOnWith K F (closedBall (a:ℂ) (2*r)))
    (hA:AnalyticOnNhd ℂ F (ball (a:ℂ) r))
    (heq: ∀ t ∈ Icc (a - r) (a+r), (h t:ℂ) =F (t:ℂ)) :
    AnalyticOnNhd ℂ (_bp h F a r) (ball (a:ℂ) r) :=by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  apply _dB
    (_jM hh hi hr hF hA heq)
  intro z hz hzi
  exact _fG hh hi (hA z hz).differentiableAt hzi
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _iP {b a:ℝ} (hb:0<b) (hb2:b≤2)
    (hl: -b<a) (hr:a<b) :
    IntervalIntegrable (fun θ=>_aA (a - b*Real.cos θ)) volume 0 Real.pi:=by
  have hright:IntervalIntegrable
      (fun u=> (Real.sqrt (b^2 - u^2))⁻¹ • _aA (a - u)) volume a b:=by
    apply (_fA hl hr _).mpr
    have h:=_iO hb2 hl hr (by norm_num: |(-1:ℝ)| =1)
    convert h using 1
    ext v
    congr 2
    ring
  have hleft':IntervalIntegrable
      (fun u=> (Real.sqrt (b^2 - u^2))⁻¹ • _aA (a+u)) volume (-a) b:=by
    apply (_fA (by linarith: -b< -a) (by linarith: -a<b) _).mpr
    have h:=_iO hb2 (by linarith: -b< -a) (by linarith: -a<b)
      (by norm_num: |(1:ℝ)| =1)
    convert h using 1
    ext v
    congr 2
    ring
  have hleft:IntervalIntegrable
      (fun u=> (Real.sqrt (b^2 - u^2))⁻¹ • _aA (a - u)) volume (-b) a:=by
    have h:= (IntervalIntegrable.iff_comp_neg).mp hleft'
    simpa only [neg_neg,neg_sq, ←sub_eq_add_neg] using h.symm
  apply (_fx hb (fun u=>_aA (a - u))).mp
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith: -b≤b)).mp (hleft.trans hright)
theorem _jU {b a θ:ℝ} (hb:0≤b) (hb2:b≤2)
    (hl: -b<a) (hr:a<b) : |a - b*Real.cos θ| <4:=by
  rw [abs_lt]
  constructor<;>nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hb,
    mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hb]
theorem _hl (a b:ℝ) :
    (Complex.I* (a:ℂ) / (b:ℂ)).re=0:=by
  rw [div_eq_mul_inv, ←Complex.ofReal_inv]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,one_mul,zero_add,sub_zero]
theorem _hk (a b:ℝ) :
    (Complex.I* (a:ℂ) / (b:ℂ)).im=a / b:=by
  rw [div_eq_mul_inv, ←Complex.ofReal_inv]
  simp only [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,one_mul,zero_add,sub_zero]
  rfl
theorem _nE (x:ℝ) : (_aA x).re=_ay x:=by
  unfold _aA
  split_ifs<;>simp only [Complex.add_re,Complex.ofReal_re,_hl,add_zero]
theorem _nD (a u:ℝ) :
    (_aA (a - u)).im=
      ((Ioi a).indicator (fun u=>_aa ((a - u) ^2 / 16)) u) / Real.pi^2:=by
  unfold _aA
  by_cases h:a<u
  · rw [if_pos (by linarith),Set.indicator_of_mem (show u ∈ Ioi a from h)]
    simp only [Complex.add_im,Complex.ofReal_im,_hk,zero_add]
  · rw [if_neg (by linarith),Set.indicator_of_notMem (show u ∉ Ioi a from h)]
    simp
theorem _qw {b a:ℝ} (hb:0<b) (hb2:b≤2)
    (hl: -b<a) (hr:a<b) :
    (Real.pi:ℂ)⁻¹* (∫ θ in (0:ℝ)..Real.pi,_aA (a - b*Real.cos θ)) =
      (_ah b a:ℂ) +Complex.I* (_bE b a:ℂ) / (Real.pi^2:ℝ) :=by
  have hi:=_iP hb hb2 hl hr
  have hire:IntegrableOn (fun θ=>_aA (a - b*Real.cos θ)) (Ioc 0 Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hi
  have hre: (∫ θ in (0:ℝ)..Real.pi,_aA (a - b*Real.cos θ)).re=
      ∫ θ in (0:ℝ)..Real.pi,_ad (a - b*Real.cos θ) :=by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_of_le Real.pi_pos.le]
    change RCLike.re (∫ θ in Ioc (0:ℝ) Real.pi,_aA (a - b*Real.cos θ)) =_
    rw [←integral_re hire]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro θ _
    dsimp only
    rw [show RCLike.re (_aA (a - b*Real.cos θ)) =
      (_aA (a - b*Real.cos θ)).re from rfl,_nE]
    exact (if_pos (_jU hb.le hb2 hl hr)).symm
  have him: (∫ θ in (0:ℝ)..Real.pi,_aA (a - b*Real.cos θ)).im=
      (∫ θ in (0:ℝ)..Real.pi,
        (Ioi a).indicator (fun u=>_aa ((a - u) ^2 / 16)) (b*Real.cos θ)) / Real.pi^2:=by
    rw [←intervalIntegral.integral_div,intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    change RCLike.im (∫ θ in Ioc (0:ℝ) Real.pi,_aA (a - b*Real.cos θ)) =_
    rw [←integral_im hire]
    exact setIntegral_congr_fun measurableSet_Ioc fun θ _=>_nD a (b*Real.cos θ)
  apply Complex.ext
  · rw [←Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.add_re,_hl,add_zero,hre]
    rfl
  · rw [←Complex.ofReal_inv]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.add_im,_hk,zero_add,him]
    rw [_jR hb hl hr]
    ring
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _oJ (a:ℝ) :
    Tendsto (fun w:ℂ=> -starRingEnd ℂ w)
      (𝓝[{z:ℂ | z.im<0}] (a:ℂ)) (𝓝[{z:ℂ | z.im<0}] (-(a:ℂ))) :=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (show ContinuousAt (fun w:ℂ=> -starRingEnd ℂ w) (a:ℂ) by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    simpa using hw
theorem _la {b a:ℝ} (hb:0<b) (hb2:b≤2)
    (hl: -b<a) (hr:a<b) :
    Tendsto (_aI b) (𝓝[{z:ℂ | z.im<0}] (a:ℂ))
      (𝓝 ((_ah b a:ℂ) +Complex.I* (_bE b a:ℂ) / (Real.pi^2:ℝ))) :=by
  have hright:=_iZ hb2 hl hr (by norm_num: |(-1:ℝ)| =1)
  have hleft:= (_iZ hb2 (by linarith: -b< -a) (by linarith: -a<b)
    (by norm_num: |(1:ℝ)| =1)).comp (by simpa only [Complex.ofReal_neg] using _oJ a)
  have ht:= (hleft.add hright).const_mul (Real.pi:ℂ)⁻¹
  have he: (Real.pi:ℂ)⁻¹*
      ((∫ v in (0:ℝ)..1,_ar b (-a) v • _aA (1* (b - -a) *v)) +
      (∫ v in (0:ℝ)..1,_ar b a v • _aA (-1* (b - a) *v))) =
      (_ah b a:ℂ) +Complex.I* (_bE b a:ℂ) / (Real.pi^2:ℝ) :=by
    rw [←_qw hb hb2 hl hr]
    congr 1
    rw [_ej hb hl hr (fun u=>_aA (a - u))
      (_iP hb hb2 hl hr)]
    congr 1
    · apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      rw [show a - (a - (b+a) *v) =1* (b - -a) *v by ring]
    · apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      rw [show a - (a+ (b - a) *v) = -1* (b - a) *v by ring]
  rw [he] at ht
  apply ht.congr'
  have hreal:Tendsto (fun w:ℂ=>w.re) (𝓝[{z:ℂ | z.im<0}] (a:ℂ)) (𝓝 a) :=
    Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hreal.eventually (Ioo_mem_nhds hl hr),self_mem_nhdsWithin] with w hw hwim
  exact (_lh hb hwim hw.1 hw.2).symm
def _at (b:ℝ) (w:ℂ) :ℂ:=
  _aI b w - Complex.I*_au b w / ((Real.pi^2:ℝ) :ℂ)
theorem _eo {b a:ℝ} (hb:0<b) (hb2:b≤2)
    (hl: -b<a) (hr:a<b) :
    Tendsto (_at b) (𝓝[{z:ℂ | z.im<0}] (a:ℂ))
      (𝓝 (_ah b a:ℂ)) :=by
  have h:= (_la hb hb2 hl hr).sub
    (((_kI hb hb2 hl hr).const_mul Complex.I).div_const
      ((Real.pi^2:ℝ) :ℂ))
  unfold _at
  simpa only [add_sub_cancel_right] using h
theorem _cZ {b:ℝ} (hb:0<b) :
    AnalyticOnNhd ℂ (_at b) {z:ℂ | z.im<0} :=by
  intro z hz
  exact (_kZ hb.le z (Or.inl hz)).sub
    (((analyticAt_const:AnalyticAt ℂ (fun _:ℂ=>Complex.I) z).mul
      (_kH hb z hz)).div_const)
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
def _aE (b:ℝ) (z:ℂ) :ℂ:=
  if z.im<0 then _at b z
  else if 0<z.im then starRingEnd ℂ (_at b (starRingEnd ℂ z))
  else (_ah b z.re:ℂ)
theorem _cQ (b x:ℝ) :
    _aE b (x:ℂ) = (_ah b x:ℂ) :=by
  simp [_aE]
theorem _cn {b:ℝ} {z:ℂ} (hz:z.im<0) :
    _aE b z=_at b z:=by
  simp [_aE,hz]
theorem _ec {b:ℝ} {z:ℂ} (hz:0<z.im) :
    _aE b z=starRingEnd ℂ (_at b (starRingEnd ℂ z)) :=by
  simp [_aE,hz,not_lt.mpr hz.le]
theorem _iC {b:ℝ} (hb:0<b) {z:ℂ} (hz:z.im<0) :
    DifferentiableAt ℂ (_aE b) z:=by
  apply (_cZ hb z hz).differentiableAt.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_im.continuousAt.eventually (Iio_mem_nhds hz)] with w hw
  exact _cn hw
theorem _iD {b:ℝ} (hb:0<b) {z:ℂ} (hz:0<z.im) :
    DifferentiableAt ℂ (_aE b) z:=by
  have hc: (starRingEnd ℂ z).im<0:=by simpa using neg_neg_of_pos hz
  have hd:= (_cZ hb (starRingEnd ℂ z) hc).differentiableAt.conj_conj
  simp only [starRingEnd_apply,star_star] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hz)] with w hw
  exact _ec hw
theorem _qh {b a:ℝ} (hb:0<b) (hb2:b≤2)
    (hl: -b<a) (hr:a<b) :
    Tendsto (_aE b) (𝓝[{z:ℂ | z.im<0}] (a:ℂ))
      (𝓝 (_aE b (a:ℂ))) :=by
  rw [_cQ]
  apply (_eo hb hb2 hl hr).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (_cn hz).symm
theorem _ks (a:ℝ) :
    Tendsto (starRingEnd ℂ) (𝓝[{z:ℂ | 0<z.im}] (a:ℂ))
      (𝓝[{z:ℂ | z.im<0}] (a:ℂ)) :=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (show ContinuousAt (starRingEnd ℂ) (a:ℂ) by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using neg_neg_of_pos hz
theorem _qi {b a:ℝ} (hb:0<b) (hb2:b≤2)
    (hl: -b<a) (hr:a<b) :
    Tendsto (_aE b) (𝓝[{z:ℂ | 0<z.im}] (a:ℂ))
      (𝓝 (_aE b (a:ℂ))) :=by
  rw [_cQ]
  have h:= ((show Continuous (starRingEnd ℂ) by fun_prop).continuousAt.tendsto.comp
    ((_eo hb hb2 hl hr).comp (_ks a)))
  simp only [Complex.conj_ofReal] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (_ec hz).symm
theorem _qe (b:ℝ) (z:ℂ) :
    _aE b (starRingEnd ℂ z) =starRingEnd ℂ (_aE b z) :=by
  by_cases hl:z.im<0
  · rw [_ec (by simpa using neg_pos.mpr hl),_cn hl]
    simp
  · by_cases hu:0<z.im
    · rw [_cn (by simpa using neg_neg_of_pos hu),_ec hu]
      simp
    · have hz:z.im=0:=le_antisymm (le_of_not_gt hu) (le_of_not_gt hl)
      simp [_aE,hz]
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
theorem _dU (a b:ℝ) : (a:ℂ) ∈ ball (0:ℂ) b↔ |a| <b:=by
  simp [Metric.mem_ball,dist_eq_norm,Complex.norm_real,Real.norm_eq_abs]
theorem _iB {b:ℝ} (hb:0<b) (hb2:b≤2) :
    ContinuousOn (_aE b) (ball (0:ℂ) b) :=by
  apply _du
  · intro z _ hz
    rcases lt_or_gt_of_ne hz with hz | hz
    · exact (_iC hb hz).continuousAt
    · exact (_iD hb hz).continuousAt
  · intro a ha
    have h:=abs_lt.mp ((_dU a b).mp ha)
    exact _qh hb hb2 h.1 h.2
  · intro a ha
    have h:=abs_lt.mp ((_dU a b).mp ha)
    exact _qi hb hb2 h.1 h.2
theorem _qf {b:ℝ} (hb:0<b) (hb2:b≤2) :
    DifferentiableOn ℂ (_aE b) (ball (0:ℂ) b) :=by
  apply _dB (_iB hb hb2)
  intro z _ hz
  rcases lt_or_gt_of_ne hz with hz | hz
  · exact _iC hb hz
  · exact _iD hb hz
theorem _fj {b:ℝ} (hb:0<b) (hb2:b≤2) :
    AnalyticOnNhd ℂ (_aE b) (ball (0:ℂ) b) :=
  (_qf hb hb2).analyticOnNhd isOpen_ball
theorem _qg {b:ℝ} (hb:0<b) (hb2:b≤2) {z:ℂ}
    (hz:z ∈ ball (0:ℂ) b) :_aE b (-z) =_aE b z:=by
  have hf:=_fj hb hb2
  have hg:AnalyticOnNhd ℂ (fun z=>_aE b (-z)) (ball (0:ℂ) b) :=by
    intro z hz
    have hn: -z ∈ ball (0:ℂ) b:=by simpa [Metric.mem_ball,dist_eq_norm] using hz
    exact (hf (-z) hn).comp (f:=fun z:ℂ=> -z) (by fun_prop)
  have he:=hg.eqOn_of_preconnected_of_mem_closure hf (convex_ball (0:ℂ) b).isPreconnected
    (z₀:= (0:ℂ)) (mem_ball_self hb)
  apply he _ hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨((ε / 2:ℝ) :ℂ), ⟨?_, ?_⟩, ?_⟩
  · change _aE b (-((ε / 2:ℝ) :ℂ)) =_aE b ((ε / 2:ℝ) :ℂ)
    rw [←Complex.ofReal_neg,_cQ,_cQ,_eg]
  · simp only [mem_singleton_iff]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  · simpa [dist_eq_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε] using
      (show ε / 2<ε by linarith)
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
theorem _jw {F:ℂ→ℂ} {a:ℂ} (hA:AnalyticAt ℂ F a)
    {R:ℝ} (hR:0<R) : ∃ r:ℝ,0<r∧2*r<R∧
      ∃ K:NNReal,LipschitzOnWith K F (closedBall a (2*r)) :=by
  obtain ⟨K,s,hs,hK⟩ := (hA.contDiffAt (n:=1)).exists_lipschitzOnWith
  obtain ⟨ε,hε,hsub⟩ :=Metric.mem_nhds_iff.mp hs
  let r:=min ε R / 4
  have hp:0<r:=by dsimp [r]; positivity
  have he:2*r<ε:=by dsimp [r]; have:=min_le_left ε R; linarith
  have hrr:2*r<R:=by dsimp [r]; have:=min_le_right ε R; linarith
  refine ⟨r,hp,hrr,K,hK.mono ?_⟩
  exact (closedBall_subset_ball he).trans hsub
def _bO (b a r:ℝ) :ℂ→ℂ:=
  _bp (_ah b) (_aE b) a r
theorem _je (b a r:ℝ) {z:ℂ} (hz:0<z.im) :
    _bO b a r z=_ap b z:=
  _el _ _ _ _ hz
theorem _qN (b a r:ℝ) {z:ℂ} (hz:z.im<0) :
    _bO b a r z=_ap b z -
      2*Real.pi*Complex.I*_at b z:=by
  rw [_bO,_ek _ _ _ _ hz,_cn hz]
  rfl
theorem _qM {b a:ℝ} (hb:0<b) (hb2:b≤2)
    (ha: |a| <b) : ∃ r:ℝ,0<r∧
      AnalyticOnNhd ℂ (_bO b a r) (ball (a:ℂ) r) :=by
  have hAa:=_fj hb hb2 (a:ℂ)
    ((_dU a b).mpr ha)
  obtain ⟨r,hr,hrr,K,hK⟩ :=_jw hAa (sub_pos.mpr ha)
  refine ⟨r,hr,_jL (_be b)
    (_bn hb.le) hr hK ?_ ?_⟩
  · intro z hz
    apply _fj hb hb2 z
    rw [mem_ball,dist_zero_right]
    have hn: ‖z - (a:ℂ)‖ <r:=by simpa only [mem_ball,dist_eq_norm] using hz
    have hs:=norm_add_le (z - (a:ℂ)) (a:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hs
    linarith
  · intro t _
    exact (_cQ b t).symm
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
theorem _jo (x:ℝ) :
    NeBot (𝓝[{z:ℂ | 0<z.im}] (x:ℂ)) :=by
  apply nhdsWithin_neBot.mpr
  intro s hs
  obtain ⟨ε,hε,hsub⟩ :=Metric.mem_nhds_iff.mp hs
  refine ⟨(x:ℂ) + (ε/2:ℝ)*Complex.I,hsub ?_, ?_⟩
  · rw [mem_ball,dist_eq_norm]
    simpa [norm_mul,abs_of_pos hε] using (show ε/2<ε by linarith)
  · simpa using half_pos hε
def _fl (b x:ℝ) :ℂ:=
  limUnder (𝓝[{z:ℂ | 0<z.im}] (x:ℂ)) (_ap b)
def _aK (b:ℝ) (z:ℂ) :ℂ:=
  if z.im<0 then _ap b z - 2*Real.pi*Complex.I*_at b z
  else if 0<z.im then _ap b z
  else _fl b z.re
theorem _dt (b:ℝ) {z:ℂ} (hz:0<z.im) :
    _aK b z=_ap b z:=by
  simp [_aK,hz,not_lt.mpr hz.le]
theorem _ds (b:ℝ) {z:ℂ} (hz:z.im<0) :
    _aK b z=_ap b z -
      2*Real.pi*Complex.I*_at b z:=by
  simp [_aK,hz]
theorem _kG (b x:ℝ) :
    _aK b (x:ℂ) =_fl b x:=by
  simp [_aK]
theorem _qC {b a r x:ℝ}
    (hA:AnalyticOnNhd ℂ (_bO b a r) (ball (a:ℂ) r))
    (hx: (x:ℂ) ∈ ball (a:ℂ) r) :
    _fl b x=_bO b a r (x:ℂ) :=by
  let:=_jo x
  have hl:= (hA (x:ℂ) hx).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:= {z:ℂ | 0<z.im}))
  have he:_bO b a r=ᶠ[𝓝[{z:ℂ | 0<z.im}] (x:ℂ)]
      _ap b:=by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact _je b a r hz
  exact (hl.congr' he).limUnder_eq
theorem _kE {b a r:ℝ}
    (hA:AnalyticOnNhd ℂ (_bO b a r) (ball (a:ℂ) r)) :
    EqOn (_aK b) (_bO b a r) (ball (a:ℂ) r) :=by
  intro z hz
  rcases lt_trichotomy z.im 0 with hl | he | hu
  · rw [_ds b hl,_qN b a r hl]
  · have hre: (z.re:ℂ) =z:=by apply Complex.ext<;>simp [he]
    rw [←hre,_kG]
    exact _qC hA (by simpa [hre] using hz)
  · rw [_dt b hu,_je b a r hu]
theorem _fQ {b a:ℝ} (hb:0<b) (hb2:b≤2)
    (ha: |a| <b) :AnalyticAt ℂ (_aK b) (a:ℂ) :=by
  obtain ⟨r,hr,hA⟩ :=_qM hb hb2 ha
  apply (hA (a:ℂ) (mem_ball_self hr)).congr
  filter_upwards [ball_mem_nhds (a:ℂ) hr] with z hz
  exact (_kE hA hz).symm
theorem _kD {b:ℝ} (hb:0<b)
    {z:ℂ} (hz:z.im≠0) :DifferentiableAt ℂ (_aK b) z:=by
  have hg:= (_iQ hb.le z (Or.inl hz)).differentiableAt
  rcases lt_or_gt_of_ne hz with hz | hz
  · have hH:= (_cZ hb z hz).differentiableAt
    apply (hg.sub (hH.const_mul (2*Real.pi*Complex.I))).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (Iio_mem_nhds hz)] with w hw
    exact _ds b hw
  · apply hg.congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hz)] with w hw
    exact _dt b hw
def _dr (b:ℝ) :Set ℂ:= {z | z.im≠0∨ |z.re| <b}
theorem _kC (b:ℝ) :IsOpen (_dr b) :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (isOpen_lt Complex.continuous_re.abs continuous_const)
theorem _fR {b:ℝ} (hb:0<b) (hb2:b≤2) :
    AnalyticOnNhd ℂ (_aK b) (_dr b) :=by
  apply DifferentiableOn.analyticOnNhd _ (_kC b)
  intro z hz
  by_cases hi:z.im=0
  · have hre: (z.re:ℂ) =z:=by apply Complex.ext<;>simp [hi]
    have ha: |z.re| <b:=hz.resolve_left (not_not.mpr hi)
    have hA:=_fQ hb hb2 ha
    simpa only [hre] using hA.differentiableAt.differentiableWithinAt
  · exact (_kD hb hi).differentiableWithinAt
end AperyMoments
end
noncomputable section
namespace AperyMoments
def _ag (α:ℝ) (s:ℂ) :ℂ:=Complex.sqrt s+ (α:ℂ)/Complex.sqrt s
theorem _bf {s:ℂ} (hs:0<s.im) :
    0< (Complex.sqrt s).re∧0< (Complex.sqrt s).im∧
      Complex.normSq (Complex.sqrt s)=‖s‖ :=by
  have hb:=abs_lt.mp (Complex.abs_re_lt_norm.mpr (ne_of_gt hs))
  have hp:0< (‖s‖+s.re)/2:=by linarith
  have hm:0< (‖s‖-s.re)/2:=by linarith
  have hr: (Complex.sqrt s).re=Real.sqrt ((‖s‖+s.re)/2) :=by
    exact Complex.cpow_inv_two_re s
  have hi: (Complex.sqrt s).im=Real.sqrt ((‖s‖-s.re)/2) :=by
    exact Complex.cpow_inv_two_im_eq_sqrt hs.le
  refine ⟨hr ▸ Real.sqrt_pos.mpr hp,hi ▸ Real.sqrt_pos.mpr hm, ?_⟩
  rw [Complex.normSq_apply,hr,hi]
  nlinarith [Real.sq_sqrt hp.le,Real.sq_sqrt hm.le]
theorem _cb {s:ℂ} (hs:0<s.im) : ‖Complex.sqrt s‖^2=‖s‖ :=by
  rw [←Complex.normSq_eq_norm_sq]
  exact (_bf hs).2.2
theorem _fg {s:ℂ} (hs:0<s.im) (α:ℝ) :
    (_ag α s).re=(Complex.sqrt s).re*(1+α/‖s‖) :=by
  simp only [_ag,Complex.add_re,Complex.div_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul, (_bf hs).2.2]
  ring
theorem _dV {s:ℂ} (hs:0<s.im) (α:ℝ) :
    (_ag α s).im=(Complex.sqrt s).im*(1-α/‖s‖) :=by
  simp only [_ag,Complex.add_im,Complex.div_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul, (_bf hs).2.2]
  ring
theorem _iw {s:ℂ} (hs:0<s.im) {α:ℝ} (hα:0<α) :
    0< (_ag α s).re:=by
  rw [_fg hs]
  exact mul_pos (_bf hs).1 (by positivity)
theorem _bD {s:ℂ} (hs:0<s.im) (α:ℝ) :
    ((_ag α s).im<0↔ ‖s‖ <α) ∧
    ((_ag α s).im=0↔ ‖s‖ =α) ∧
    (0< (_ag α s).im↔α< ‖s‖) :=by
  have hnorm:0< ‖s‖ :=norm_pos_iff.mpr (by intro he; subst s; simp at hs)
  have hq:= (_bf hs).2.1
  rw [_dV hs]
  constructor
  · have he: (Complex.sqrt s).im*(1-α/‖s‖)<0↔1-α/‖s‖<0:=by
      constructor
      · intro h; nlinarith
      · exact mul_neg_of_pos_of_neg hq
    rw [he,sub_neg,one_lt_div hnorm]
  constructor
  · rw [mul_eq_zero,or_iff_right (ne_of_gt hq),sub_eq_zero,eq_div_iff (ne_of_gt hnorm)]
    simp
  · rw [mul_pos_iff_of_pos_left hq,sub_pos,div_lt_one hnorm]
theorem _pO {s:ℂ} (hs:0<s.im) {α:ℝ}
    (hα:0<α) (hn: ‖s‖=α) :
    0< (_ag α s).re∧ (_ag α s).re<2*Real.sqrt α∧
      (_ag α s).im=0:=by
  have hp:=_bf hs
  have hnorm: (Complex.sqrt s).re^2+(Complex.sqrt s).im^2=α:=by
    simpa only [Complex.normSq_apply,sq,hn] using hp.2.2
  have hlt: (Complex.sqrt s).re<Real.sqrt α:=by
    have:=Real.sq_sqrt hα.le
    have:=Real.sqrt_nonneg α
    nlinarith [sq_pos_of_pos hp.2.1]
  refine ⟨_iw hs hα, ?_, (_bD hs α).2.1.mpr hn⟩
  rw [_fg hs,hn,div_self (ne_of_gt hα)]
  linarith
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
def _bu (α:ℝ) (s:ℂ) :ℂ:=
  _aK (2*Real.sqrt α) (_ag α s) / Complex.sqrt s
theorem _ff (α:ℝ) {s:ℂ} (hs:s ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (_ag α) s:=by
  have hq:=Complex.differentiableAt_sqrt hs
  have hne:Complex.sqrt s≠0:=by
    unfold Complex.sqrt
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hs))
  exact hq.add ((differentiableAt_const (α:ℂ)).div hq hne)
theorem _pM {α:ℝ} (hα:0<α)
    {s:ℂ} (hs:0<s.im) :_ag α s ∈ _dr (2*Real.sqrt α) :=by
  by_cases hi: (_ag α s).im=0
  · have hn:= (_bD hs α).2.1.mp hi
    have hp:=_pO hs hα hn
    exact Or.inr (by rw [abs_of_pos hp.1]; exact hp.2.1)
  · exact Or.inl hi
theorem _iA {α:ℝ} (hα:0<α) (hα1:α≤1)
    {s:ℂ} (hs:0<s.im) :DifferentiableAt ℂ (_bu α) s:=by
  have hb:0<2*Real.sqrt α:=by positivity
  have hb2:2*Real.sqrt α≤2:=by
    have hh:Real.sqrt α≤1:= (Real.sqrt_le_one).mpr hα1
    linarith
  have hsl:s ∈ Complex.slitPlane:=Or.inr (ne_of_gt hs)
  have hc:= (_fR hb hb2 _
    (_pM hα hs)).differentiableAt
  apply (hc.comp s (_ff α hsl)).div (Complex.differentiableAt_sqrt hsl)
  intro he
  have hp:= (_bf hs).1
  rw [he] at hp
  simp at hp
theorem _ea {α:ℝ} {s:ℂ} (hs:0<s.im) (hn:α< ‖s‖) :
    _bu α s=_ap (2*Real.sqrt α) (_ag α s) /
      Complex.sqrt s:=by
  unfold _bu
  rw [_dt _ ((_bD hs α).2.2.mpr hn)]
theorem _dZ {α:ℝ} {s:ℂ} (hs:0<s.im) (hn: ‖s‖ <α) :
    _bu α s=
      (_ap (2*Real.sqrt α) (_ag α s) -
        2*Real.pi*Complex.I*_at (2*Real.sqrt α) (_ag α s)) /
      Complex.sqrt s:=by
  unfold _bu
  rw [_ds _ ((_bD hs α).1.mpr hn)]
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
def _cr (b:ℝ) (z:ℂ) :ℂ:=
  starRingEnd ℂ (_at b (-starRingEnd ℂ z))
theorem _jF {b:ℝ} (hb:0<b) :
    AnalyticOnNhd ℂ (_cr b) {z:ℂ | z.im<0} :=by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt Complex.continuous_im continuous_const)
  intro z hz
  have hh: (-starRingEnd ℂ z).im<0:=by simpa using hz
  have h:= ((_cZ hb (-starRingEnd ℂ z) hh).differentiableAt.comp
    (starRingEnd ℂ z) (show DifferentiableAt ℂ (fun z:ℂ=> -z) (starRingEnd ℂ z) by fun_prop)).conj_conj
  have hd:DifferentiableAt ℂ (_cr b) z:=by
    unfold _cr
    simpa only [Function.comp_def,starRingEnd_apply,star_star] using h
  exact hd.differentiableWithinAt
theorem _jG {b:ℝ} (hb:0<b) (hb2:b≤2)
    {z:ℂ} (hz:z.im<0) (hball:z ∈ ball (0:ℂ) b) :
    _cr b z=_at b z:=by
  have hh: (-starRingEnd ℂ z).im<0:=by simpa using hz
  have hconj:starRingEnd ℂ z ∈ ball (0:ℂ) b:=by
    simpa [Metric.mem_ball,dist_eq_norm] using hball
  unfold _cr
  rw [←_cn hh,_qg hb hb2 hconj,
    _qe]
  simp only [starRingEnd_apply,star_star]
  exact _cn hz
theorem _kz {b:ℝ} (hb:0<b) (hb2:b≤2)
    {z:ℂ} (hz:z.im<0) :
    _at b z=starRingEnd ℂ (_at b (-starRingEnd ℂ z)) :=by
  let z₀:ℂ:= -Complex.I* ((b / 2:ℝ) :ℂ)
  have hz₀:z₀.im<0:=by dsimp [z₀]; simp; linarith
  have hzball:z₀ ∈ ball (0:ℂ) b:=by
    simp only [Metric.mem_ball,dist_zero_right,z₀,norm_mul,norm_neg,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity:0<b / 2)]
    linarith
  have heq:_at b=ᶠ[𝓝 z₀] _cr b:=by
    filter_upwards [isOpen_ball.mem_nhds hzball,
      (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz₀] with w hw hwim
    exact (_jG hb hb2 hwim hw).symm
  exact (_cZ hb).eqOn_of_preconnected_of_eventuallyEq
    (_jF hb) (convex_halfSpace_im_lt 0).isPreconnected hz₀ heq hz
theorem _kA {b y:ℝ} (hb:0<b) (hb2:b≤2)
    (hy:0<y) : (_at b (-Complex.I* (y:ℂ))).im=0:=by
  have hz: (-Complex.I* (y:ℂ)).im<0:=by simpa using neg_neg_of_pos hy
  have h:=_kz hb hb2 hz
  have he: -starRingEnd ℂ (-Complex.I* (y:ℂ)) = -Complex.I* (y:ℂ) :=by simp
  rw [he] at h
  have hi:=congrArg Complex.im h
  simp only [Complex.conj_im] at hi
  linarith
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
theorem _dc (h:ℝ→ℝ) (z:ℂ) :
    _aj h (starRingEnd ℂ z) =starRingEnd ℂ (_aj h z) :=by
  unfold _aj _aq
  rw [←integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun t=>by simp)
theorem _mg {h:ℝ→ℝ} (he: ∀ t,h (-t) =h t) (z:ℂ) :
    _aj h (-z) = -_aj h z:=by
  unfold _aj
  rw [←integral_neg_eq_self (μ:=volume) (_aq h (-z)), ←integral_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  simp only [_aq,he,Complex.ofReal_neg]
  rw [show -z - -(t:ℂ) = -(z - t) by ring,div_neg]
theorem _iR (b y:ℝ) :
    (_ap b (Complex.I* (y:ℂ))).re=0:=by
  have hc:=_dc (_ah b) (Complex.I* (y:ℂ))
  have hn:=_mg (_eg b) (Complex.I* (y:ℂ))
  have he:starRingEnd ℂ (Complex.I* (y:ℂ)) = -(Complex.I* (y:ℂ)) :=by simp
  rw [he,hn] at hc
  have hr:=congrArg Complex.re hc
  change -(_ap b (Complex.I* (y:ℂ))).re=
    (_ap b (Complex.I* (y:ℂ))).re at hr
  linarith
theorem _fS {b y:ℝ} (hb:0<b) (hb2:b≤2)
    (hy:y≠0) : (_aK b (Complex.I* (y:ℂ))).re=0:=by
  rcases lt_or_gt_of_ne hy with hy | hy
  · rw [_ds b (by simpa using hy)]
    have hH:=_kA hb hb2 (neg_pos.mpr hy)
    have he: -Complex.I* ((-y:ℝ) :ℂ) =Complex.I* (y:ℂ) :=by simp
    rw [he] at hH
    simp [Complex.mul_re,Complex.mul_im,hH,_iR]
  · rw [_dt b (by simpa using hy)]
    exact _iR b y
theorem _kF {b:ℝ} (hb:0<b) (hb2:b≤2) (y:ℝ) :
    (_aK b (Complex.I* (y:ℂ))).re=0:=by
  by_cases hy:y=0
  · subst y
    simp only [Complex.ofReal_zero,mul_zero]
    have hc:= (_fQ hb hb2 (by simpa using hb: |(0:ℝ)| <b)).continuousAt
    have hc':ContinuousAt (_aK b) (Complex.I* ((0:ℝ) :ℂ)) :=by simpa using hc
    have ht:Tendsto (fun t:ℝ=> (_aK b (Complex.I* (t:ℂ))).re)
        (𝓝[>] (0:ℝ)) (𝓝 ((_aK b 0).re)) :=by
      have hcomp:=Complex.continuous_re.continuousAt.comp
        (hc'.comp (f:=fun t:ℝ=>Complex.I* (t:ℂ)) (show ContinuousAt (fun t:ℝ=>Complex.I* (t:ℂ)) 0 by fun_prop))
      simpa only [Function.comp_def,Complex.ofReal_zero,mul_zero] using hcomp.tendsto.mono_left nhdsWithin_le_nhds
    have hz:Tendsto (fun t:ℝ=> (_aK b (Complex.I* (t:ℂ))).re)
        (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (_fS hb hb2 (ne_of_gt ht)).symm
    exact tendsto_nhds_unique ht hz
  · exact _fS hb hb2 hy
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
def _bB (s:ℂ) :ℂ:=Complex.I*Complex.sqrt (-s)
def _cK (α:ℝ) (s:ℂ) :ℂ:=_bB s+ (α:ℂ) / _bB s
def _bs (α:ℝ) (s:ℂ) :ℂ:=
  _aK (2*Real.sqrt α) (_cK α s) / _bB s
theorem _nM {s:ℂ} (hs:0<s.im) :_bB s=Complex.sqrt s:=by
  have hn: (-s).im<0:=by simpa using neg_neg_of_pos hs
  apply Complex.ext
  · simp only [_bB,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,
      zero_sub,Complex.sqrt,Complex.cpow_inv_two_im_eq_neg_sqrt hn,
      Complex.cpow_inv_two_re,norm_neg,Complex.neg_re,neg_neg]
    congr 2
    ring
  · simp only [_bB,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
      zero_add,Complex.sqrt,Complex.cpow_inv_two_re,
      Complex.cpow_inv_two_im_eq_sqrt hs.le,norm_neg,Complex.neg_re,sub_eq_add_neg]
theorem _hC (α:ℝ) {s:ℂ} (hs:0<s.im) :
    _bs α s=_bu α s:=by
  simp only [_bs,_bu,_cK,_ag,_nM hs]
theorem _hE {x:ℝ} (hx:x<0) :_bB (x:ℂ) =
    Complex.I* (Real.sqrt (-x) :ℂ) :=by
  rw [_bB, ←Complex.ofReal_neg]
  congr 1
  apply Complex.ext
  · exact Complex.re_sqrt_ofReal
  · simp [Complex.sqrt,Complex.cpow_inv_two_im_eq_sqrt,abs_of_neg hx]
theorem _nL {s:ℂ} (hs:s.re<0) :
    DifferentiableAt ℂ _bB s:=by
  have hsl: -s ∈ Complex.slitPlane:=Or.inl (by simpa using neg_pos.mpr hs)
  exact ((Complex.differentiableAt_sqrt hsl).comp s (differentiableAt_id.neg)).const_mul Complex.I
theorem _nN {s:ℂ} (hs:s.re<0) :_bB s≠0:=by
  apply mul_ne_zero Complex.I_ne_zero
  unfold Complex.sqrt
  apply Complex.cpow_ne_zero_iff.mpr
  left
  intro he
  have hre:=congrArg Complex.re he
  simp only [Complex.neg_re,Complex.zero_re] at hre
  linarith
theorem _hA (α:ℝ) {x:ℝ} (hx:x<0) :
    _cK α (x:ℂ) =
      Complex.I* ((Real.sqrt (-x) - α / Real.sqrt (-x) :ℝ) :ℂ) :=by
  have hn: (Real.sqrt (-x) :ℂ) ≠0:=Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hx)))
  rw [_cK,_hE hx]
  push_cast
  field_simp
  linear_combination (α:ℂ) *Complex.I_sq
theorem _nK {α:ℝ} (hα:0<α) {x:ℝ} (hx:x<0) :
    _cK α (x:ℂ) ∈ _dr (2*Real.sqrt α) :=by
  rw [_hA α hx]
  right
  simpa using (show 0<2*Real.sqrt α by positivity)
theorem _hB {α:ℝ} (hα:0<α) (hα1:α≤1)
    {x:ℝ} (hx:x<0) :DifferentiableAt ℂ (_bs α) (x:ℂ) :=by
  have hb:0<2*Real.sqrt α:=by positivity
  have hb2:2*Real.sqrt α≤2:=by
    have hh:Real.sqrt α≤1:=Real.sqrt_le_one.mpr hα1
    linarith
  have hs: (x:ℂ).re<0:=hx
  have hq:=_nL hs
  have hn:=_nN hs
  have hr:DifferentiableAt ℂ (_cK α) (x:ℂ) :=
    hq.add ((differentiableAt_const (α:ℂ)).div hq hn)
  exact (((_fR hb hb2 _ (_nK hα hx)).differentiableAt).comp
    (x:ℂ) hr).div hq hn
theorem _hD {α:ℝ} (hα:0<α) (hα1:α≤1)
    {x:ℝ} (hx:x<0) : (_bs α (x:ℂ)).im=0:=by
  have hb:0<2*Real.sqrt α:=by positivity
  have hb2:2*Real.sqrt α≤2:=by
    have hh:Real.sqrt α≤1:=Real.sqrt_le_one.mpr hα1
    linarith
  unfold _bs
  rw [_hA α hx,_hE hx]
  have hc:=_kF hb hb2 (Real.sqrt (-x) - α / Real.sqrt (-x))
  push_cast at hc
  simp [Complex.div_im,hc]
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
def _af (α:ℝ) (s:ℂ) :ℂ:=
  if 0<s.im then _bu α s
  else if s.im<0 then starRingEnd ℂ (_bu α (starRingEnd ℂ s))
  else if s.re<0 then _bs α s
  else _ap (2*Real.sqrt α) (_ag α s) / Complex.sqrt s
theorem _bY (α:ℝ) {s:ℂ} (hs:0<s.im) :
    _af α s=_bu α s:=by simp [_af,hs]
theorem _eX (α:ℝ) {s:ℂ} (hs:s.im<0) :
    _af α s=starRingEnd ℂ (_bu α (starRingEnd ℂ s)) :=by
  simp [_af,hs,not_lt.mpr hs.le]
theorem _eY (α:ℝ) {x:ℝ} (hx:x<0) :
    _af α (x:ℂ) =_bs α (x:ℂ) :=by simp [_af,hx]
theorem _bX {α:ℝ} (hα:0<α) (hα1:α≤1)
    {s:ℂ} (hs:s.im≠0) :DifferentiableAt ℂ (_af α) s:=by
  rcases lt_or_gt_of_ne hs with hs | hs
  · have hsc:0< (starRingEnd ℂ s).im:=by simpa using neg_pos.mpr hs
    have hd:= (_iA hα hα1 hsc).conj_conj
    simp only [starRingEnd_apply,star_star] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (Iio_mem_nhds hs)] with z hz
    exact _eX α hz
  · apply (_iA hα hα1 hs).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hs)] with z hz
    exact _bY α hz
theorem _oE {α:ℝ} (hα:0<α) (hα1:α≤1)
    {x:ℝ} (hx:x<0) :
    Tendsto (_af α) (𝓝[{z:ℂ | 0<z.im}] (x:ℂ))
      (𝓝 (_af α (x:ℂ))) :=by
  rw [_eY α hx]
  apply ((_hB hα hα1 hx).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [_bY α hz,_hC α hz]
theorem _oD {α:ℝ} (hα:0<α) (hα1:α≤1)
    {x:ℝ} (hx:x<0) :
    Tendsto (_af α) (𝓝[{z:ℂ | z.im<0}] (x:ℂ))
      (𝓝 (_af α (x:ℂ))) :=by
  have hc:= (_hB hα hα1 hx).continuousAt
  have hcc:ContinuousAt (fun z:ℂ=>starRingEnd ℂ (_bs α (starRingEnd ℂ z))) (x:ℂ) :=by
    apply (show Continuous (starRingEnd ℂ) by fun_prop).continuousAt.comp
    have hc':ContinuousAt (_bs α) (starRingEnd ℂ (x:ℂ)) :=by simpa using hc
    exact hc'.comp (f:=starRingEnd ℂ) (by fun_prop)
  have he:starRingEnd ℂ (_bs α (x:ℂ)) =_bs α (x:ℂ) :=by
    apply Complex.ext<;>simp [_hD hα hα1 hx]
  have hl:=hcc.tendsto.mono_left (nhdsWithin_le_nhds (s:= {z:ℂ | z.im<0}))
  simp only [Complex.conj_ofReal,he] at hl
  rw [_eY α hx]
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [_eX α hz,_hC α (by simpa using neg_pos.mpr hz)]
theorem _hZ {α:ℝ} (hα:0<α) (hα1:α≤1)
    {a:ℝ} (ha:a<0) :AnalyticAt ℂ (_af α) (a:ℂ) :=by
  have hr:0< -a/2:=by linarith
  have hneg: ∀ x:ℝ, (x:ℂ) ∈ ball (a:ℂ) (-a/2) →x<0:=by
    intro x hx
    rw [mem_ball,dist_eq_norm, ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt] at hx
    linarith [hx.2]
  have hc:ContinuousOn (_af α) (ball (a:ℂ) (-a/2)) :=by
    apply _du
    · intro z _ hz
      exact (_bX hα hα1 hz).continuousAt
    · intro x hx
      exact _oD hα hα1 (hneg x hx)
    · intro x hx
      exact _oE hα hα1 (hneg x hx)
  have hd:=_dB hc
    (fun z _ hz=>_bX hα hα1 hz)
  exact hd.analyticOnNhd isOpen_ball _ (mem_ball_self hr)
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
def _aB (α:ℝ) (s:ℂ) :ℂ:=
  _ap (2*Real.sqrt α) (_ag α s) / Complex.sqrt s
theorem _bR {x:ℝ} (hx:0≤x) :
    Complex.sqrt (x:ℂ) = (Real.sqrt x:ℂ) :=by
  apply Complex.ext
  · exact Complex.re_sqrt_ofReal
  · simp [Complex.sqrt,Complex.cpow_inv_two_im_eq_sqrt,abs_of_nonneg hx]
theorem _dW (α:ℝ) {x:ℝ} (hx:0≤x) :
    _ag α (x:ℂ) = (_an α x:ℂ) :=by
  simp only [_ag,_bR hx,_an,Complex.ofReal_add,
    Complex.ofReal_div]
theorem _fh {α x:ℝ} (hα:0<α) (hα1:α≤1) (hx:64<x) :
    4+2*Real.sqrt α<_an α x:=by
  have hs:Real.sqrt α≤1:=Real.sqrt_le_one.mpr hα1
  have hxp:0<x:=by linarith
  have hsx:=Real.sqrt_nonneg x
  have hsq:=Real.sq_sqrt hxp.le
  have h8:8<Real.sqrt x:=by nlinarith
  have hdiv:0<α / Real.sqrt x:=by positivity
  unfold _an
  linarith
theorem _ie {α:ℝ} (hα:0<α) (hα1:α≤1)
    {x:ℝ} (hx:64<x) :DifferentiableAt ℂ (_aB α) (x:ℂ) :=by
  have hxp:0<x:=by linarith
  have hb:0≤2*Real.sqrt α:=by positivity
  have hr:=_fh hα hα1 hx
  have hdom:_ag α (x:ℂ) ∈ _cX (4+2*Real.sqrt α) :=by
    right
    rw [_dW α hxp.le,Complex.ofReal_re,abs_of_pos (by have:=Real.sqrt_nonneg α; linarith:0<_an α x)]
    exact hr
  have hsl: (x:ℂ) ∈ Complex.slitPlane:=Or.inl hxp
  have hn:Complex.sqrt (x:ℂ) ≠0:=by
    rw [_bR hxp.le]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hxp))
  exact (((_iQ hb _ hdom).differentiableAt).comp
    (x:ℂ) (_ff α hsl)).div (Complex.differentiableAt_sqrt hsl) hn
theorem _qA (b x:ℝ) :
    (_ap b (x:ℂ)).im=0:=by
  have he:=_dc (_ah b) (x:ℂ)
  rw [Complex.conj_ofReal] at he
  have hi:=congrArg Complex.im he
  change (_ap b (x:ℂ)).im= -(_ap b (x:ℂ)).im at hi
  linarith
theorem _oU (α:ℝ) {x:ℝ} (hx:0≤x) :
    (_aB α (x:ℂ)).im=0:=by
  simp only [_aB,_dW α hx,_bR hx,
    Complex.div_im,_qA,Complex.ofReal_im,zero_mul,mul_zero,sub_self,
    zero_div]
theorem _fa (α:ℝ) {x:ℝ} (hx:0≤x) :
    _af α (x:ℂ) =_aB α (x:ℂ) :=by
  simp [_af,not_lt.mpr hx,_aB]
theorem _eZ (α:ℝ) {s:ℂ} (hs:0<s.im) (hn:α< ‖s‖) :
    _af α s=_aB α s:=by
  rw [_bY α hs,_ea hs hn]
  rfl
theorem _oF (α:ℝ) {s:ℂ} (hs:s.im<0) (hn:α< ‖s‖) :
    _af α s=starRingEnd ℂ (_aB α (starRingEnd ℂ s)) :=by
  rw [_eX α hs,_ea (by simpa using neg_pos.mpr hs)
    (by simpa using hn)]
  rfl
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
theorem _oB {α:ℝ} (hα:0<α) (hα1:α≤1)
    {x:ℝ} (hx:64<x) :
    Tendsto (_af α) (𝓝[{z:ℂ | 0<z.im}] (x:ℂ))
      (𝓝 (_af α (x:ℂ))) :=by
  have hxp:0<x:=by linarith
  have hnx:α< ‖(x:ℂ)‖ :=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hxp]; linarith
  have hn: ∀ᶠ z:ℂ in 𝓝 (x:ℂ),α< ‖z‖ :=continuous_norm.continuousAt.eventually (Ioi_mem_nhds hnx)
  rw [_fa α hxp.le]
  apply ((_ie hα hα1 hx).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hn] with z hz hzn
  exact (_eZ α hz hzn).symm
theorem _oA {α:ℝ} (hα:0<α) (hα1:α≤1)
    {x:ℝ} (hx:64<x) :
    Tendsto (_af α) (𝓝[{z:ℂ | z.im<0}] (x:ℂ))
      (𝓝 (_af α (x:ℂ))) :=by
  have hxp:0<x:=by linarith
  have hnx:α< ‖(x:ℂ)‖ :=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hxp]; linarith
  have hn: ∀ᶠ z:ℂ in 𝓝 (x:ℂ),α< ‖z‖ :=continuous_norm.continuousAt.eventually (Ioi_mem_nhds hnx)
  have hc:= (_ie hα hα1 hx).continuousAt
  have hcc:ContinuousAt (fun z:ℂ=>starRingEnd ℂ (_aB α (starRingEnd ℂ z))) (x:ℂ) :=by
    apply (show Continuous (starRingEnd ℂ) by fun_prop).continuousAt.comp
    have hc':ContinuousAt (_aB α) (starRingEnd ℂ (x:ℂ)) :=by simpa using hc
    exact hc'.comp (f:=starRingEnd ℂ) (by fun_prop)
  have he:starRingEnd ℂ (_aB α (x:ℂ)) =_aB α (x:ℂ) :=by
    apply Complex.ext<;>simp [_oU α hxp.le]
  have hl:=hcc.tendsto.mono_left (nhdsWithin_le_nhds (s:= {z:ℂ | z.im<0}))
  simp only [Complex.conj_ofReal,he] at hl
  rw [_fa α hxp.le]
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hn] with z hz hzn
  exact (_oF α hz hzn).symm
theorem _hY {α:ℝ} (hα:0<α) (hα1:α≤1)
    {a:ℝ} (ha:64<a) :AnalyticAt ℂ (_af α) (a:ℂ) :=by
  have hr:0< (a-64)/2:=by linarith
  have hlarge: ∀ x:ℝ, (x:ℂ) ∈ ball (a:ℂ) ((a-64)/2) →64<x:=by
    intro x hx
    rw [mem_ball,dist_eq_norm, ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt] at hx
    linarith [hx.1]
  have hc:ContinuousOn (_af α) (ball (a:ℂ) ((a-64)/2)) :=by
    apply _du
    · intro z _ hz
      exact (_bX hα hα1 hz).continuousAt
    · intro x hx
      exact _oA hα hα1 (hlarge x hx)
    · intro x hx
      exact _oB hα hα1 (hlarge x hx)
  have hd:=_dB hc
    (fun z _ hz=>_bX hα hα1 hz)
  exact hd.analyticOnNhd isOpen_ball _ (mem_ball_self hr)
def _hX:Set ℂ:= {z | z.im≠0∨z.re<0∨64<z.re}
theorem _oq:IsOpen _hX:=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union
    ((isOpen_lt Complex.continuous_re continuous_const).union (isOpen_lt continuous_const Complex.continuous_re))
theorem _or {α:ℝ} (hα:0<α) (hα1:α≤1) :
    AnalyticOnNhd ℂ (_af α) _hX:=by
  apply DifferentiableOn.analyticOnNhd _ _oq
  intro z hz
  by_cases hi:z.im=0
  · have hre: (z.re:ℂ) =z:=by apply Complex.ext<;>simp [hi]
    rcases hz.resolve_left (not_not.mpr hi) with hn | hp
    · have hA:=_hZ hα hα1 hn
      simpa only [hre] using hA.differentiableAt.differentiableWithinAt
    · have hA:=_hY hα hα1 hp
      simpa only [hre] using hA.differentiableAt.differentiableWithinAt
  · exact (_bX hα hα1 hi).differentiableWithinAt
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _iS {b:ℝ} (hb:0≤b) {z:ℂ}
    (hz:4+b< ‖z‖) : ‖_ap b z‖ ≤1 / (‖z‖-(4+b)) :=by
  have hδ:0< ‖z‖-(4+b) :=sub_pos.mpr hz
  have hsep: ∀ t:ℝ,_ah b t≠0→ ‖z‖-(4+b) ≤ ‖z-t‖ :=by
    intro t ht
    have hs:=_dl hb ht
    have hn:=norm_add_le (z-(t:ℂ)) (t:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hn
    linarith
  have hh:=_be b
  have hi:=_bn hb
  have hiK:=_bU hh hi hδ hsep
  calc
    ‖_ap b z‖ ≤ ∫ t:ℝ, ‖_aq (_ah b) z t‖ :=
      norm_integral_le_integral_norm _
    _≤ ∫ t:ℝ, |_ah b t| / (‖z‖-(4+b)) :=
      integral_mono hiK.norm (hi.abs.div_const _) (_gB hδ hsep)
    _=1 / (‖z‖-(4+b)) :=by
      simp_rw [abs_of_nonneg (_bw b _)]
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const,_iX hb]
theorem _qz {b:ℝ} (hb:0≤b) {z:ℂ}
    (hz:5+b≤ ‖z‖) : ‖_ap b z‖ ≤1:=by
  have hδ:0< ‖z‖-(4+b) :=by linarith
  apply (_iS hb (by linarith)).trans
  rw [div_le_iff₀ hδ]
  linarith
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _eD {m:ℝ} (hm:m<1) :
    _aa m≤8* (1 - m) ^ (-(1 / 16:ℝ)) :=by
  have hp:0<1 - m:=sub_pos.mpr hm
  have h:=_cD (Real.sqrt_pos.mpr hp)
  rw [Real.sq_sqrt hp.le,sub_sub_cancel] at h
  have he: (Real.sqrt (1 - m)) ^ (-(1 / 8:ℝ)) = (1 - m) ^ (-(1 / 16:ℝ)) :=by
    rw [Real.sqrt_eq_rpow, ←Real.rpow_mul hp.le]
    norm_num
  rwa [he] at h
theorem _mu {m:ℝ} (hm:1<m) :
    m^ (-(1 / 2:ℝ)) *_aa m⁻¹+_aa (1 - m) ≤
      8* (m - 1) ^ (-(1 / 16:ℝ)) +Real.pi / 2:=by
  have hm0:0<m:=by linarith
  have hp:0<m - 1:=by linarith
  have hmi:m⁻¹<1:= (inv_lt_one₀ hm0).mpr hm
  have h:=mul_le_mul_of_nonneg_left (_eD hmi)
    (Real.rpow_nonneg hm0.le (-(1 / 2:ℝ)))
  have he:m^ (-(1 / 2:ℝ)) * (1 - m⁻¹) ^ (-(1 / 16:ℝ)) =
      m^ (-(7 / 16:ℝ)) * (m - 1) ^ (-(1 / 16:ℝ)) :=by
    rw [show 1 - m⁻¹= (m - 1) *m⁻¹ by field_simp,
      Real.mul_rpow hp.le (inv_nonneg.mpr hm0.le),Real.inv_rpow hm0.le,
      ←Real.rpow_neg hm0.le]
    rw [mul_left_comm, ←Real.rpow_add hm0]
    norm_num
    ring
  have hpow:m^ (-(7 / 16:ℝ)) ≤1:=by
    simpa using Real.rpow_le_rpow_of_nonpos (by norm_num: (0:ℝ) <1) hm.le
      (by norm_num: -(7 / 16:ℝ) ≤0)
  have hscale:m^ (-(1 / 2:ℝ)) *_aa m⁻¹≤8* (m - 1) ^ (-(1 / 16:ℝ)) :=by
    calc
      _≤8* (m^ (-(1 / 2:ℝ)) * (1 - m⁻¹) ^ (-(1 / 16:ℝ))) :=by nlinarith [h]
      _=8* (m^ (-(7 / 16:ℝ)) * (m - 1) ^ (-(1 / 16:ℝ))) :=by rw [he]
      _≤_:=by nlinarith [mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hp.le (-(1 / 16:ℝ)))]
  have hlow:=_cE (show 1 - m≤0 by linarith) (by norm_num: (0:ℝ) <1)
  rw [_gP] at hlow
  linarith
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _gY (z:ℂ) (θ:ℝ)
    (hne:1 - ‖z‖ *Real.sin θ^2≠0) :
    ‖(1 - z* (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ))‖ ≤
      ‖1 - ‖z‖ *Real.sin θ^2‖ ^ (-(1 / 2:ℝ)) :=by
  have hnorm: ‖(1:ℂ)‖ - ‖z* (Real.sin θ:ℂ) ^2‖ =1 - ‖z‖ *Real.sin θ^2:=by
    simp only [norm_one,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have h:=abs_norm_sub_norm_le (1:ℂ) (z* (Real.sin θ:ℂ) ^2)
  rw [hnorm, ←Real.norm_eq_abs] at h
  have hr:=Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hne) h (by norm_num: -(1 / 2:ℝ) ≤0)
  simpa only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    using (Complex.norm_cpow_real (1 - z* (Real.sin θ:ℂ) ^2) (-(1 / 2:ℝ))).trans_le hr
theorem _fN {z:ℂ} (hz:z ∈ _ax) (hn:1< ‖z‖) :
    ‖_ai z‖ ≤
      ‖z‖ ^ (-(1 / 2:ℝ)) *_aa ‖z‖⁻¹+_aa (1 - ‖z‖) :=by
  have hi:= (_ce hz).intervalIntegrable (μ:=volume) 0 (Real.pi / 2)
  unfold _ai
  calc
    _≤ ∫ θ in (0:ℝ)..Real.pi / 2,
        ‖(1 - z* (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ))‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by positivity)
    _≤ ∫ θ in (0:ℝ)..Real.pi / 2, ‖1 - ‖z‖ *Real.sin θ^2‖ ^ (-(1 / 2:ℝ)) :=by
      apply intervalIntegral.integral_mono_ae_restrict (by positivity) hi.norm
        (elliptic_cut_majorant_intervalIntegrable hn _ _)
      filter_upwards [ae_restrict_of_ae (_dF hn),
        ae_restrict_mem measurableSet_Icc] with θ hθ hmem
      exact _gY z θ (hθ hmem)
    _=_:=_gW hn
theorem _fO {z:ℂ} (hz:z ∈ _ax) (hn: ‖z‖ <1) :
    ‖_ai z‖ ≤_aa ‖z‖ :=by
  have hi:= (_ce hz).intervalIntegrable (μ:=volume) 0 (Real.pi / 2)
  unfold _ai _aa
  calc
    _≤ ∫ θ in (0:ℝ)..Real.pi / 2,
        ‖(1 - z* (Real.sin θ:ℂ) ^2) ^ (-(1 / 2:ℂ))‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by positivity)
    _≤_:=by
      apply intervalIntegral.integral_mono (by positivity) hi.norm (_ch hn)
      intro θ
      have hp:=_br hn θ
      simpa only [Real.norm_eq_abs,abs_of_pos hp] using _gY z θ hp.ne'
theorem _fM {z:ℂ} (hz:z ∈ _ax) (hn: ‖z‖ ≠1) :
    ‖_ai z‖ ≤8* |1 - ‖z‖| ^ (-(1 / 16:ℝ)) +Real.pi / 2:=by
  rcases lt_or_gt_of_ne hn with h | h
  · have hb:= (_fO hz h).trans (_eD h)
    rw [abs_of_pos (sub_pos.mpr h)]
    linarith [Real.pi_pos]
  · have hb:= (_fN hz h).trans (_mu h)
    have ha: |1 - ‖z‖| = ‖z‖ - 1:=by rw [abs_of_neg (by linarith:1 - ‖z‖ <0)]; ring
    rwa [ha]
theorem _gN {m:ℝ} (hm:0<m) :
    _aa (1 - m) ≤8*m^ (-(7 / 16:ℝ)) :=by
  rw [_gO (by linarith:1 - m<1),sub_sub_cancel]
  have he: (1 - m) / (1 - m - 1) =1 - m⁻¹:=by
    rw [show 1 - m - 1= -m by ring]
    field_simp
    ring
  rw [he]
  have h:=mul_le_mul_of_nonneg_left (_eD (sub_lt_self 1 (inv_pos.mpr hm)))
    (Real.rpow_nonneg hm.le (-(1 / 2:ℝ)))
  rw [sub_sub_cancel,Real.inv_rpow hm.le, ←Real.rpow_neg hm.le] at h
  have hp:m^ (-(1 / 2:ℝ)) * (8*m^ (- -(1 / 16:ℝ))) =
      8*m^ (-(7 / 16:ℝ)) :=by
    rw [mul_left_comm, ←Real.rpow_add hm]
    norm_num
  rwa [hp] at h
theorem _mF {m:ℝ} (hm:2≤m) :
    m^ (-(1 / 2:ℝ)) *_aa m⁻¹+_aa (1 - m) ≤
      (_aa (1 / 2) +8) *m^ (-(7 / 16:ℝ)) :=by
  have hm0:0<m:=by linarith
  have hi:m⁻¹≤1 / 2:=by exact (inv_le_comm₀ hm0 (by norm_num)).mpr (by norm_num; exact hm)
  have hk:=_cE hi (by norm_num: (1 / 2:ℝ) <1)
  have hp:m^ (-(1 / 2:ℝ)) ≤m^ (-(7 / 16:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hmul:=mul_le_mul hp hk (_bm (by linarith:m⁻¹<1)).le
    (Real.rpow_nonneg hm0.le (-(7 / 16:ℝ)))
  have hn:=_gN hm0
  nlinarith
theorem _kh {z:ℂ} (hz:z ∈ _ax) (hn:2≤ ‖z‖) :
    ‖_ai z‖ ≤ (_aa (1 / 2) +8) * ‖z‖ ^ (-(7 / 16:ℝ)) :=
  (_fN hz (by linarith)).trans (_mF hn)
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _dR {p:ℝ} (hp:p<1) :
    LocallyIntegrable (fun t:ℝ=> ‖t‖ ^ (-p)) volume:=by
  apply locallyIntegrable_of_norm_le_rpow (E:=ℝ) (C:=1) (α:=p) (by simp) (by simpa using hp)
  · exact Eventually.of_forall fun t=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _),one_mul]
  · exact (measurable_id.norm.pow measurable_const).aestronglyMeasurable
theorem _dQ {p:ℝ} (hp:p<1) (a b:ℝ) :
    IntervalIntegrable (fun t:ℝ=> ‖t‖ ^ (-p)) volume a b:=by
  have hi:= (_dR hp).integrableOn_isCompact (k:=uIcc a b) isCompact_uIcc
  exact ⟨hi.mono_set (fun t ht=> ⟨(min_le_left a b).trans ht.1.le,ht.2.trans (le_max_right a b)⟩),
    hi.mono_set (fun t ht=> ⟨(min_le_right a b).trans ht.1.le,ht.2.trans (le_max_left a b)⟩)⟩
def _ee (p:ℝ) :ℝ:= ∫ t in (-2:ℝ)..2, ‖t‖ ^ (-p)
theorem _qs (p:ℝ) :0≤_ee p:=by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t _
  exact Real.rpow_nonneg (norm_nonneg t) _
theorem _ef {p:ℝ} (hp:p<1) (a:ℝ) :
    IntervalIntegrable (fun v:ℝ=> ‖v - a‖ ^ (-p)) volume 0 1:=by
  have h:= (_dQ hp (-a) (1 - a)).comp_sub_right a
  simpa using h
theorem _qt {p a:ℝ} (hp:p<1) (ha0:0≤a) (ha2:a≤2) :
    (∫ v in (0:ℝ)..1, ‖v - a‖ ^ (-p)) ≤_ee p:=by
  rw [intervalIntegral.integral_comp_sub_right (fun t:ℝ=> ‖t‖ ^ (-p))]
  unfold _ee
  apply intervalIntegral.integral_mono_interval
  · linarith
  · linarith
  · linarith
  · exact Eventually.of_forall fun t=>Real.rpow_nonneg (norm_nonneg t) _
  · exact _dQ hp _ _
theorem _rq {a v:ℝ} (hv:v≤1) :
    ‖v - a‖ ^ (-(1 / 16:ℝ)) * (1 - v) ^ (-(1 / 2:ℝ)) ≤
      ‖v - a‖ ^ (-(1 / 4:ℝ)) / 4+ (1 - v) ^ (-(2 / 3:ℝ)) / (4 / 3) :=by
  have h:=Real.young_inequality_of_nonneg
    (Real.rpow_nonneg (norm_nonneg (v - a)) (-(1 / 16:ℝ)))
    (Real.rpow_nonneg (sub_nonneg.mpr hv) (-(1 / 2:ℝ)))
    (show (4:ℝ).HolderConjugate (4 / 3) by rw [Real.holderConjugate_iff]; norm_num)
  rw [←Real.rpow_mul (norm_nonneg (v - a)), ←Real.rpow_mul (sub_nonneg.mpr hv)] at h
  norm_num at h ⊢
  exact h
theorem _cG {p:ℝ} (hp:p<1) :
    IntervalIntegrable (fun v:ℝ=> (1 - v) ^ (-p)) volume 0 1:=by
  have h:= (intervalIntegral.intervalIntegrable_rpow' (a:= (0:ℝ)) (b:=1)
    (show (-1:ℝ) < -p by linarith)).comp_sub_left 1
  simpa only [sub_zero,sub_self] using h.symm
def _dn:ℝ:=_ee (1 / 4) / 4+
  (∫ v in (0:ℝ)..1, (1 - v) ^ (-(2 / 3:ℝ))) / (4 / 3)
theorem _ro:0≤_dn:=by
  unfold _dn
  have h:0≤ ∫ v in (0:ℝ)..1, (1 - v) ^ (-(2 / 3:ℝ)) :=by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro v hv
    exact Real.rpow_nonneg (by linarith [hv.2]) _
  have hn:=_qs (1 / 4)
  positivity
theorem _jp (a:ℝ) :
    IntervalIntegrable (fun v:ℝ=> ‖v - a‖ ^ (-(1 / 4:ℝ)) / 4+
      (1 - v) ^ (-(2 / 3:ℝ)) / (4 / 3)) volume 0 1:=
  (IntervalIntegrable.div_const (_ef (by norm_num: (1 / 4:ℝ) <1) a) 4).add
    (IntervalIntegrable.div_const (_cG (by norm_num: (2 / 3:ℝ) <1)) (4 / 3))
theorem _rp {a:ℝ} (ha0:0≤a) (ha2:a≤2) :
    (∫ v in (0:ℝ)..1, ‖v - a‖ ^ (-(1 / 4:ℝ)) / 4+
      (1 - v) ^ (-(2 / 3:ℝ)) / (4 / 3)) ≤_dn:=by
  rw [intervalIntegral.integral_add
    (IntervalIntegrable.div_const (_ef (by norm_num: (1 / 4:ℝ) <1) a) 4)
    (IntervalIntegrable.div_const (_cG (by norm_num: (2 / 3:ℝ) <1)) (4 / 3)),
    intervalIntegral.integral_div,intervalIntegral.integral_div]
  unfold _dn
  have h:=_qt (by norm_num: (1 / 4:ℝ) <1) ha0 ha2
  linarith
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _go (b:ℝ) (w:ℂ) {v:ℝ} (hv:0≤v) :
    ‖_am b w v‖ = (‖w - b‖ *v / 4) ^2:=by
  unfold _am
  simp only [norm_pow,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hv]
  norm_num
theorem _id {t:ℝ} (ht:0≤t) :
    |1 - t| ≤ |1 - t^2| :=by
  rw [show 1 - t^2= (1 - t) * (1+t) by ring,abs_mul,abs_of_nonneg (by linarith:0≤1+t)]
  nlinarith [abs_nonneg (1 - t)]
theorem _lq {b:ℝ} {w:ℂ} {v:ℝ}
    (hz:_am b w v ∈ _ax) (hD:2≤ ‖w - b‖)
    (hv:0≤v) (hne:v≠ (‖w - b‖ / 4)⁻¹) :
    ‖_ai (_am b w v)‖ ≤
      (8* (1 / 2:ℝ) ^ (-(1 / 16:ℝ))) * ‖v - (‖w - b‖ / 4)⁻¹‖ ^ (-(1 / 16:ℝ)) +Real.pi / 2:=by
  let A:ℝ:= ‖w - b‖ / 4
  have hA:0<A:=by dsimp [A]; positivity
  have he:1 - A*v= -A* (v - A⁻¹) :=by field_simp; ring
  have hn:1 - A*v≠0:=by rw [he]; exact mul_ne_zero (neg_ne_zero.mpr hA.ne') (sub_ne_zero.mpr hne)
  have hnorm: ‖_am b w v‖ = (A*v) ^2:=by rw [_go b w hv]; dsimp [A]; ring
  have hs: ‖_am b w v‖ ≠1:=by
    rw [hnorm]
    intro h
    have hAv:0≤A*v:=mul_nonneg hA.le hv
    have:A*v=1:=by nlinarith
    exact hn (by linarith)
  have h:=_fM hz hs
  rw [hnorm] at h
  have hp:=Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hn)
    (_id (mul_nonneg hA.le hv)) (by norm_num: -(1 / 16:ℝ) ≤0)
  have hf: |1 - A*v| ^ (-(1 / 16:ℝ)) =A^ (-(1 / 16:ℝ)) * ‖v - A⁻¹‖ ^ (-(1 / 16:ℝ)) :=by
    rw [he,abs_mul,abs_neg,abs_of_pos hA,Real.mul_rpow hA.le (abs_nonneg _),Real.norm_eq_abs]
  have hscale:A^ (-(1 / 16:ℝ)) ≤ (1 / 2:ℝ) ^ (-(1 / 16:ℝ)) :=by
    apply Real.rpow_le_rpow_of_nonpos (by norm_num)
    · dsimp [A]; linarith
    · norm_num
  rw [hf] at hp
  have hm:=mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg (norm_nonneg (v - A⁻¹)) (-(1 / 16:ℝ)))
  dsimp only [A] at h hp hm
  nlinarith
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
def _bG (b:ℝ) :ℝ:=
  b^ (-(1 / 2:ℝ)) * ((8* (1 / 2:ℝ) ^ (-(1 / 16:ℝ))) *_dn+
    (Real.pi / 2) * ∫ v in (0:ℝ)..1,_ac v)
theorem _gv {b:ℝ} (hb:0<b) :0≤_bG b:=by
  unfold _bG
  have h:0≤ ∫ v in (0:ℝ)..1,_ac v:=by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro v hv
    exact Real.rpow_nonneg (sub_nonneg.mpr hv.2) _
  have hn:=_ro
  positivity
theorem _et {b:ℝ} {w:ℂ} {v:ℝ}
    (hb:0<b) (hw:0≤w.re) (hv:v ∈ Icc 0 1) :
    ‖_av b w v^ (-(1 / 2:ℂ))‖ ≤b^ (-(1 / 2:ℝ)) :=by
  apply _eI hb
  simp only [_av,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  nlinarith [mul_nonneg hw (sub_nonneg.mpr hv.2),mul_nonneg hb.le hv.1]
theorem _lV {b:ℝ} {w:ℂ} {v:ℝ}
    (hb:0<b) (hw:w.im<0) (hre:0≤w.re) (hD:2≤ ‖w - b‖)
    (hv:v ∈ Icc 0 1) (hne:v≠ (‖w - b‖ / 4)⁻¹) :
    ‖_al b w v* (_ac v:ℂ)‖ ≤b^ (-(1 / 2:ℝ)) *
      ((8* (1 / 2:ℝ) ^ (-(1 / 16:ℝ))) *
        (‖v - (‖w - b‖ / 4)⁻¹‖ ^ (-(1 / 4:ℝ)) / 4+ (1 - v) ^ (-(2 / 3:ℝ)) / (4 / 3)) +
        (Real.pi / 2) *_ac v) :=by
  have hk:=_lq (_ex hw hv) hD hv.1 hne
  have hbse:=_et hb hre hv
  have hwgt:0≤_ac v:=Real.rpow_nonneg (sub_nonneg.mpr hv.2) _
  have hk0:0≤ (8* (1 / 2:ℝ) ^ (-(1 / 16:ℝ))) *
      ‖v - (‖w - b‖ / 4)⁻¹‖ ^ (-(1 / 16:ℝ)) +Real.pi / 2:=by positivity
  have hprod:=mul_le_mul_of_nonneg_right
    (mul_le_mul hk hbse (norm_nonneg _) hk0) hwgt
  have hy:=_rq (a:= (‖w - b‖ / 4)⁻¹) hv.2
  have hb0:0≤b^ (-(1 / 2:ℝ)) :=Real.rpow_nonneg hb.le _
  have hc0:0≤8* (1 / 2:ℝ) ^ (-(1 / 16:ℝ)) :=by positivity
  have hy':=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hc0) hb0
  unfold _al
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hwgt]
  unfold _ac at*
  nlinarith [hprod,hy']
theorem _lv {b:ℝ} {w:ℂ}
    (hb:0<b) (hw:w.im<0) (hre:0≤w.re) (hD:2≤ ‖w - b‖) :
    ‖∫ v in (0:ℝ)..1,_al b w v* (_ac v:ℂ)‖ ≤_bG b:=by
  let a:ℝ:= (‖w - b‖ / 4)⁻¹
  let k:ℝ:=8* (1 / 2:ℝ) ^ (-(1 / 16:ℝ))
  have hD0:0< ‖w - b‖ / 4:=by positivity
  have ha0:0≤a:= (inv_pos.mpr hD0).le
  have ha2:a≤2:=by
    dsimp [a]
    apply (inv_le_comm₀ hD0 (by norm_num)).mpr
    linarith
  have hi:=_cB hb (Or.inl hw)
  have hm:=IntervalIntegrable.const_mul ((IntervalIntegrable.const_mul
    (_jp a) k).add
      (IntervalIntegrable.const_mul _aQ (Real.pi / 2))) (b^ (-(1 / 2:ℝ)))
  calc
    _≤ ∫ v in (0:ℝ)..1, ‖_al b w v* (_ac v:ℂ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _≤ ∫ v in (0:ℝ)..1,b^ (-(1 / 2:ℝ)) *
        (k* (‖v - a‖ ^ (-(1 / 4:ℝ)) / 4+ (1 - v) ^ (-(2 / 3:ℝ)) / (4 / 3)) +
          (Real.pi / 2) *_ac v) :=by
      apply intervalIntegral.integral_mono_ae_restrict (by norm_num) hi.norm hm
      filter_upwards [ae_restrict_of_ae (show ∀ᵐ v:ℝ ∂volume,v≠a from by
          apply ae_iff.mpr
          simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton a:volume {a} =0)),ae_restrict_mem measurableSet_Icc] with v hv hmem
      exact _lV hb hw hre hD hmem hv
    _≤_bG b:=by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (IntervalIntegrable.const_mul (_jp a) k)
          (IntervalIntegrable.const_mul _aQ (Real.pi / 2)),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
      unfold _bG
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hb.le _)
      have hh:=mul_le_mul_of_nonneg_left (_rp ha0 ha2)
        (show 0≤k by dsimp [k]; positivity)
      dsimp only [k] at hh
      linarith
theorem _fW {b M:ℝ} {w:ℂ}
    (hb:0<b) (hw:w.im<0) (hre:0≤w.re)
    (hD:2≤ ‖w - b‖) (hM: ‖w - b‖ ≤M) :
    ‖_au b w‖ ≤ (M / Real.pi) *_bG b:=by
  have hpow: ‖((b:ℂ) - w) ^ (-(1 / 2:ℂ))‖ = ‖w - b‖ ^ (-(1 / 2:ℝ)) :=by
    have h:=Complex.norm_cpow_real ((b:ℂ) - w) (-(1 / 2:ℝ))
    simpa only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
      norm_sub_rev] using h
  have hp: ‖w - b‖ ^ (-(1 / 2:ℝ)) ≤1:=by
    simpa using Real.rpow_le_rpow_of_nonpos (by norm_num: (0:ℝ) <1)
      (show 1≤ ‖w - b‖ by linarith) (by norm_num: -(1 / 2:ℝ) ≤0)
  have hpre: ‖((b:ℂ) - w) * (((b:ℂ) - w) ^ (-(1 / 2:ℂ))) / (Real.pi:ℂ)‖ ≤M / Real.pi:=by
    rw [norm_div,norm_mul,hpow,norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    calc
      ‖w - b‖ * ‖w - b‖ ^ (-(1 / 2:ℝ)) ≤ ‖w - b‖ :=by nlinarith [norm_nonneg (w - b)]
      _≤M:=hM
  unfold _au
  rw [norm_mul]
  exact mul_le_mul hpre (_lv hb hw hre hD) (norm_nonneg _)
    (div_nonneg (by linarith) Real.pi_pos.le)
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
def _aC (q:ℂ) (t:ℝ) :ℂ:=_ai ((q* (t:ℂ)) ^2)
theorem _eG {q:ℂ} (hq:q.im<0) {t:ℝ} (ht:0≤t) :
    (q* (t:ℂ)) ^2 ∈ _ax:=by
  rcases ht.eq_or_lt with h | h
  · subst t
    norm_num [_ax]
  · apply _hT
    simpa using mul_neg_of_neg_of_pos hq h
theorem _eE {q:ℂ} (hq:q.im<0) :
    ContinuousOn (_aC q) (Ici 0) :=
  _dp.comp (by fun_prop)
    (fun _ ht=>_eG hq ht)
theorem _eF {q:ℂ} (hq:q.im<0) {L:ℝ} (hL:0≤L) :
    IntervalIntegrable (_aC q) volume 0 L:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hL]
  exact (_eE hq).mono (fun _ ht=>ht.1)
theorem _dE {q:ℂ} (hq: ‖q‖ =1) {t:ℝ} (ht:0≤t) :
    ‖(q* (t:ℂ)) ^2‖ =t^2:=by
  simp only [norm_pow,norm_mul,hq,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
theorem _mB {q:ℂ} (hq:q.im<0) (hn: ‖q‖ =1)
    {t:ℝ} (ht:0≤t) (hne:t≠1) :
    ‖_aC q t‖ ≤8* ‖t - 1‖ ^ (-(1 / 16:ℝ)) +Real.pi / 2:=by
  have hsq: ‖(q* (t:ℂ)) ^2‖ ≠1:=by
    rw [_dE hn ht]
    intro h
    exact hne (by nlinarith)
  have h:=_fM (_eG hq ht) hsq
  rw [_dE hn ht] at h
  have hp:=Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))
    (_id ht) (by norm_num: -(1 / 16:ℝ) ≤0)
  have he: |1 - t| = ‖t - 1‖ :=by rw [Real.norm_eq_abs,abs_sub_comm]
  rw [he] at hp
  unfold _aC
  linarith
def _by:ℝ:=
  8* (∫ t in (0:ℝ)..2, ‖t - 1‖ ^ (-(1 / 16:ℝ))) +Real.pi
theorem _gU:
    IntervalIntegrable (fun t:ℝ=> ‖t - 1‖ ^ (-(1 / 16:ℝ))) volume 0 2:=by
  have h:= (_dQ (by norm_num: (1 / 16:ℝ) <1) (-1) 1).comp_sub_right 1
  convert h using 1<;>norm_num
theorem _gR:0≤_by:=by
  unfold _by
  have h:0≤ ∫ t in (0:ℝ)..2, ‖t - 1‖ ^ (-(1 / 16:ℝ)) :=by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t _
    exact Real.rpow_nonneg (norm_nonneg _) _
  positivity
theorem _mA {q:ℂ} (hq:q.im<0) (hn: ‖q‖ =1) :
    (∫ t in (0:ℝ)..2, ‖_aC q t‖) ≤_by:=by
  have hi:=IntervalIntegrable.add (IntervalIntegrable.const_mul _gU 8)
    (intervalIntegrable_const (c:=Real.pi / 2))
  calc
    _≤ ∫ t in (0:ℝ)..2,8* ‖t - 1‖ ^ (-(1 / 16:ℝ)) +Real.pi / 2:=by
      apply intervalIntegral.integral_mono_ae_restrict (by norm_num)
        (_eF hq (by norm_num: (0:ℝ) ≤2)).norm hi
      have he: ∀ᵐ t:ℝ ∂volume,t≠1:=by
        apply ae_iff.mpr
        simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (1:ℝ) :volume {(1:ℝ)} =0)
      filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Icc] with t ht hm
      exact _mB hq hn hm.1 ht
    _=_:=by
      rw [intervalIntegral.integral_add (IntervalIntegrable.const_mul _gU 8) intervalIntegrable_const,
        intervalIntegral.integral_const_mul]
      simp [_by]
theorem _gS {q:ℂ} (hq:q.im<0) (hn: ‖q‖ =1)
    {t:ℝ} (ht:2≤t) :
    ‖_aC q t‖ ≤ (_aa (1 / 2) +8) *t^ (-(7 / 8:ℝ)) :=by
  have ht0:0≤t:=by linarith
  have h:=_kh (_eG hq ht0)
    (by rw [_dE hn ht0]; nlinarith)
  rw [_dE hn ht0, ←Real.rpow_natCast_mul ht0] at h
  norm_num at h
  exact h
theorem _mz {q:ℂ} (hq:q.im<0) (hn: ‖q‖ =1)
    {L:ℝ} (hL:2≤L) :
    (∫ t in (0:ℝ)..L, ‖_aC q t‖) ≤
      _by+8* (_aa (1 / 2) +8) *L^ (1 / 8:ℝ) :=by
  have hi:=_eF hq (by linarith:0≤L)
  have hi2:IntervalIntegrable (fun t=> ‖_aC q t‖) volume 2 L:=by
    exact (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hL]
      exact (_eE hq).norm.mono (fun t ht=>by change 0≤t; linarith [ht.1])))
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (_eF hq (by norm_num: (0:ℝ) ≤2)).norm hi2]
  have hk:0≤_aa (1 / 2) +8:=by linarith [_bm (by norm_num: (1 / 2:ℝ) <1)]
  have hr:IntervalIntegrable (fun t:ℝ=>t^ (-(7 / 8:ℝ))) volume 2 L:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have htail: (∫ t in (2:ℝ)..L, ‖_aC q t‖) ≤
      8* (_aa (1 / 2) +8) *L^ (1 / 8:ℝ) :=by
    calc
      _≤ ∫ t in (2:ℝ)..L, (_aa (1 / 2) +8) *t^ (-(7 / 8:ℝ)) :=by
        apply intervalIntegral.integral_mono_on hL hi2 (IntervalIntegrable.const_mul hr _)
        intro t ht
        exact _gS hq hn ht.1
      _= (_aa (1 / 2) +8) * ((L^ (1 / 8:ℝ) - 2^ (1 / 8:ℝ)) / (1 / 8)) :=by
        rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num: (-1:ℝ) < -(7 / 8:ℝ)))]
        norm_num
      _≤_:=by nlinarith [Real.rpow_nonneg (by norm_num: (0:ℝ) ≤2) (1 / 8:ℝ)]
  linarith [_mA hq hn]
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _gT {q:ℂ} (hq:q.im<0) {A:ℝ} (hA:0≤A) :
    ContinuousOn (fun v:ℝ=> ‖_aC q (A*v)‖) (Icc 0 1) :=
  (_eE hq).norm.comp (by fun_prop) (fun _ hv=>mul_nonneg hA hv.1)
theorem _mC {q:ℂ} (hq:q.im<0) (hn: ‖q‖ =1)
    {A:ℝ} (hA:4≤A) :
    (∫ v in (0:ℝ)..(1 / 2), ‖_aC q (A*v)‖) ≤
      (_by+8* (_aa (1 / 2) +8)) *A^ (-(7 / 8:ℝ)) :=by
  have hA0:0<A:=by linarith
  rw [intervalIntegral.integral_comp_mul_left (fun t=> ‖_aC q t‖) hA0.ne']
  simp only [mul_zero,smul_eq_mul]
  have hi:=_mz hq hn (show 2≤A* (1 / 2) by linarith)
  have hp: (A* (1 / 2)) ^ (1 / 8:ℝ) ≤A^ (1 / 8:ℝ) :=by
    apply Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hp1:1≤A^ (1 / 8:ℝ) :=by
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hk:0≤_aa (1 / 2) +8:=by linarith [_bm (by norm_num: (1 / 2:ℝ) <1)]
  have hs:=_gR
  have hb: (∫ t in (0:ℝ)..A* (1 / 2), ‖_aC q t‖) ≤
      (_by+8* (_aa (1 / 2) +8)) *A^ (1 / 8:ℝ) :=by
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity:0≤8* (_aa (1 / 2) +8)),
      mul_le_mul_of_nonneg_left hp1 hs]
  have he:A⁻¹*A^ (1 / 8:ℝ) =A^ (-(7 / 8:ℝ)) :=by
    rw [←Real.rpow_neg_one, ←Real.rpow_add hA0]
    norm_num
  calc
    _≤A⁻¹* ((_by+8* (_aa (1 / 2) +8)) *A^ (1 / 8:ℝ)) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hA0.le)
    _=_:=by rw [mul_left_comm,he]
theorem _mD {q:ℂ} (hq:q.im<0) (hn: ‖q‖ =1)
    {A v:ℝ} (hA:4≤A) (hv:1 / 2≤v) :
    ‖_aC q (A*v)‖ ≤ (_aa (1 / 2) +8) *
      A^ (-(7 / 8:ℝ)) * (1 / 2:ℝ) ^ (-(7 / 8:ℝ)) :=by
  have hA0:0≤A:=by linarith
  have hv0:0≤v:=by linarith
  have hAv:2≤A*v:=by nlinarith
  have h:=_gS hq hn hAv
  rw [Real.mul_rpow hA0 hv0] at h
  have hp:=Real.rpow_le_rpow_of_nonpos (by norm_num: (0:ℝ) <1 / 2) hv
    (by norm_num: -(7 / 8:ℝ) ≤0)
  have hk:0≤_aa (1 / 2) +8:=by linarith [_bm (by norm_num: (1 / 2:ℝ) <1)]
  have hh:=mul_le_mul_of_nonneg_left hp
    (mul_nonneg hk (Real.rpow_nonneg hA0 (-(7 / 8:ℝ))))
  nlinarith
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _bI:ℝ:= (1 / 2:ℝ) ^ (-(1 / 2:ℝ)) *
    (_by+8* (_aa (1 / 2) +8)) +
  ((_aa (1 / 2) +8) * (1 / 2:ℝ) ^ (-(7 / 8:ℝ))) *
    ∫ v in (0:ℝ)..1,_ac v
theorem _gV {q:ℂ} (hq:q.im<0) {A:ℝ} (hA:0≤A) :
    IntervalIntegrable (fun v:ℝ=> ‖_aC q (A*v)‖ *_ac v) volume 0 1:=by
  apply IntervalIntegrable.continuousOn_mul _aQ
  simpa only [uIcc_of_le (by norm_num: (0:ℝ) ≤1)] using _gT hq hA
theorem _my:0≤_bI:=by
  have hK:=_bm (by norm_num: (1 / 2:ℝ) <1)
  have hS:=_gR
  have hW:0≤ ∫ v in (0:ℝ)..1,_ac v:=by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro v hv
    exact Real.rpow_nonneg (sub_nonneg.mpr hv.2) _
  unfold _bI
  positivity
theorem _mE {q:ℂ} (hq:q.im<0) (hn: ‖q‖ =1)
    {A:ℝ} (hA:4≤A) :
    (∫ v in (0:ℝ)..1, ‖_aC q (A*v)‖ *_ac v) ≤
      _bI*A^ (-(7 / 8:ℝ)) :=by
  have hA0:0≤A:=by linarith
  have hsub1:uIcc (0:ℝ) (1 / 2) ⊆ uIcc 0 1:=by
    rw [uIcc_of_le (by norm_num: (0:ℝ) ≤1 / 2),uIcc_of_le (by norm_num: (0:ℝ) ≤1)]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have hsub2:uIcc (1 / 2:ℝ) 1 ⊆ uIcc 0 1:=by
    rw [uIcc_of_le (by norm_num: (1 / 2:ℝ) ≤1),uIcc_of_le (by norm_num: (0:ℝ) ≤1)]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have hi:=_gV hq hA0
  have hf:IntervalIntegrable (fun v:ℝ=> ‖_aC q (A*v)‖) volume 0 1:=by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (by norm_num: (0:ℝ) ≤1)] using _gT hq hA0
  have hi1:=IntervalIntegrable.mono_set hi hsub1
  have hi2:=IntervalIntegrable.mono_set hi hsub2
  have hw2:=IntervalIntegrable.mono_set _aQ hsub2
  have hfirst: (∫ v in (0:ℝ)..(1 / 2), ‖_aC q (A*v)‖ *_ac v) ≤
      (1 / 2:ℝ) ^ (-(1 / 2:ℝ)) *
        ((_by+8* (_aa (1 / 2) +8)) *A^ (-(7 / 8:ℝ))) :=by
    calc
      _≤ ∫ v in (0:ℝ)..(1 / 2), (1 / 2:ℝ) ^ (-(1 / 2:ℝ)) * ‖_aC q (A*v)‖ :=by
        apply intervalIntegral.integral_mono_on (by norm_num) hi1
          (IntervalIntegrable.const_mul (IntervalIntegrable.mono_set hf hsub1) _)
        intro v hv
        have hp:_ac v≤ (1 / 2:ℝ) ^ (-(1 / 2:ℝ)) :=by
          apply Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hv.2]) (by norm_num)
        nlinarith [norm_nonneg (_aC q (A*v))]
      _≤_:=by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (_mC hq hn hA) (by positivity)
  have hsecond: (∫ v in (1 / 2:ℝ)..1, ‖_aC q (A*v)‖ *_ac v) ≤
      ((_aa (1 / 2) +8) *A^ (-(7 / 8:ℝ)) * (1 / 2:ℝ) ^ (-(7 / 8:ℝ))) *
        ∫ v in (0:ℝ)..1,_ac v:=by
    calc
      _≤ ∫ v in (1 / 2:ℝ)..1,
          ((_aa (1 / 2) +8) *A^ (-(7 / 8:ℝ)) * (1 / 2:ℝ) ^ (-(7 / 8:ℝ))) *_ac v:=by
        apply intervalIntegral.integral_mono_on (by norm_num) hi2 (IntervalIntegrable.const_mul hw2 _)
        intro v hv
        exact mul_le_mul_of_nonneg_right (_mD hq hn hA hv.1)
          (Real.rpow_nonneg (sub_nonneg.mpr hv.2) _)
      _≤_:=by
        rw [intervalIntegral.integral_const_mul]
        apply mul_le_mul_of_nonneg_left _
        · have hK:=_bm (by norm_num: (1 / 2:ℝ) <1)
          positivity
        · apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) le_rfl _ _aQ
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          exact Real.rpow_nonneg (sub_nonneg.mpr hv.2) _
  rw [←intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  unfold _bI
  nlinarith [hfirst,hsecond]
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _cy (b:ℝ) :ℝ:=
  Real.pi⁻¹*b^ (-(1 / 2:ℝ)) *_bI* (4:ℝ) ^ (7 / 8:ℝ)
theorem _gi {b:ℝ} (hb:0<b) :0≤_cy b:=by
  unfold _cy
  have h:=_my
  positivity
theorem _lW {D:ℝ} (hD:0<D) :
    D*D^ (-(1 / 2:ℝ)) * (D / 4) ^ (-(7 / 8:ℝ)) =
      (4:ℝ) ^ (7 / 8:ℝ) *D^ (-(3 / 8:ℝ)) :=by
  rw [show D / 4=D* (4:ℝ)⁻¹ by ring,Real.mul_rpow hD.le (by norm_num),Real.inv_rpow (by norm_num: (0:ℝ) ≤4),
    ←Real.rpow_neg (by norm_num: (0:ℝ) ≤4)]
  have hp:D*D^ (-(1 / 2:ℝ)) *D^ (-(7 / 8:ℝ)) =D^ (-(3 / 8:ℝ)) :=by
    conv_lhs=>lhs; lhs; rw [←Real.rpow_one D]
    rw [←Real.rpow_add hD, ←Real.rpow_add hD]
    norm_num
  norm_num only [neg_neg]
  calc
    _= (4:ℝ) ^ (7 / 8:ℝ) * (D*D^ (-(1 / 2:ℝ)) *D^ (-(7 / 8:ℝ))) :=by ring
    _=_:=by rw [hp]
theorem _kL {b:ℝ} {w:ℂ} (hb:0<b) (hw:w.im<0)
    (hre:0≤w.re) (hD:16≤ ‖w - b‖) :
    ‖_au b w‖ ≤_cy b* ‖w - b‖ ^ (-(3 / 8:ℝ)) :=by
  let D:ℝ:= ‖w - b‖
  let q:ℂ:= (w - b) / (D:ℂ)
  have hD0:0<D:=by dsimp [D]; linarith
  have hq:q.im<0:=by
    dsimp [q]
    rw [Complex.div_ofReal_im]
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact div_neg_of_neg_of_pos hw hD0
  have hqn: ‖q‖ =1:=by
    dsimp [q]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD0]
    exact div_self hD0.ne'
  have hparam (v:ℝ) :q* ((D / 4*v:ℝ) :ℂ) = (w - b) * (v:ℂ) / 4:=by
    dsimp [q]
    push_cast
    field_simp [show (D:ℂ) ≠0 from Complex.ofReal_ne_zero.mpr hD0.ne']
  have hk (v:ℝ) :_ai (_am b w v) =_aC q (D / 4*v) :=by
    unfold _aC _am
    rw [hparam]
  have hi:=_cB hb (Or.inl hw)
  have hA:4≤D / 4:=by dsimp [D]; linarith
  have hri:=_gV hq (by positivity:0≤D / 4)
  have hI: ‖∫ v in (0:ℝ)..1,_al b w v* (_ac v:ℂ)‖ ≤
      b^ (-(1 / 2:ℝ)) * (_bI* (D / 4) ^ (-(7 / 8:ℝ))) :=by
    calc
      _≤ ∫ v in (0:ℝ)..1, ‖_al b w v* (_ac v:ℂ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _≤ ∫ v in (0:ℝ)..1,b^ (-(1 / 2:ℝ)) *
          (‖_aC q (D / 4*v)‖ *_ac v) :=by
        apply intervalIntegral.integral_mono_on (by norm_num) hi.norm (IntervalIntegrable.const_mul hri _)
        intro v hv
        have hW:0≤_ac v:=Real.rpow_nonneg (sub_nonneg.mpr hv.2) _
        unfold _al
        rw [norm_mul,norm_mul,hk,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hW]
        have h:=mul_le_mul_of_nonneg_left (_et hb hre hv)
          (norm_nonneg (_aC q (D / 4*v)))
        have h':=mul_le_mul_of_nonneg_right h hW
        nlinarith
      _≤_:=by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (_mE hq hqn hA) (Real.rpow_nonneg hb.le _)
  have hpre: ‖((b:ℂ) - w) * (((b:ℂ) - w) ^ (-(1 / 2:ℂ))) / (Real.pi:ℂ)‖ =
      D*D^ (-(1 / 2:ℝ)) / Real.pi:=by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have hp:=Complex.norm_cpow_real ((b:ℂ) - w) (-(1 / 2:ℝ))
    simpa only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
      norm_sub_rev,D] using congrArg (fun r:ℝ=> ‖(b:ℂ) - w‖ *r / Real.pi) hp
  unfold _au
  rw [norm_mul,hpre]
  calc
    _≤ (D*D^ (-(1 / 2:ℝ)) / Real.pi) *
        (b^ (-(1 / 2:ℝ)) * (_bI* (D / 4) ^ (-(7 / 8:ℝ)))) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _=_:=by
      unfold _cy
      rw [show (D*D^ (-(1 / 2:ℝ)) / Real.pi) *
          (b^ (-(1 / 2:ℝ)) * (_bI* (D / 4) ^ (-(7 / 8:ℝ)))) =
          (Real.pi⁻¹*b^ (-(1 / 2:ℝ)) *_bI) *
            (D*D^ (-(1 / 2:ℝ)) * (D / 4) ^ (-(7 / 8:ℝ))) by ring,
        _lW hD0]
      dsimp [D]
      ring
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _oL {z:ℂ} {a c:ℝ} (ha:0≤a) (hc:0≤c)
    (hz: -‖z‖ / 2≤z.re) :
    (a+c* ‖z‖) / 2≤ ‖(a:ℂ) + (c:ℂ) *z‖ :=by
  have hn: ‖(a:ℂ) + (c:ℂ) *z‖ ^2=
      a^2+2*a*c*z.re+c^2* ‖z‖ ^2:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      add_zero,zero_add,sub_zero]
    ring
  have hp:=mul_nonneg (mul_nonneg ha hc) (show 0≤2*z.re+ ‖z‖ by linarith)
  have hs:=sq_nonneg (a - c* ‖z‖)
  have hN:=norm_nonneg ((a:ℂ) + (c:ℂ) *z)
  have hS:0≤a+c* ‖z‖ :=by positivity
  nlinarith
theorem _hn {z:ℂ} {a c:ℝ} (ha:0≤a) (hc:0≤c)
    (hz: -‖z‖ / 2≤z.re) (hp:0<a+c* ‖z‖) :
    ‖((a:ℂ) + (c:ℂ) *z) ^ (-(1 / 2:ℂ))‖ ≤
      (1 / 2:ℝ) ^ (-(1 / 2:ℝ)) * (a+c* ‖z‖) ^ (-(1 / 2:ℝ)) :=by
  have h:=Real.rpow_le_rpow_of_nonpos (by positivity:0< (a+c* ‖z‖) / 2)
    (_oL ha hc hz) (by norm_num: -(1 / 2:ℝ) ≤0)
  have hn:=Complex.norm_cpow_real ((a:ℂ) + (c:ℂ) *z) (-(1 / 2:ℝ))
  simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hn
  rw [hn]
  have he: (a+c* ‖z‖) / 2= (1 / 2:ℝ) * (a+c* ‖z‖) :=by ring
  rw [he,Real.mul_rpow (by norm_num) hp.le] at h
  exact h
theorem _oh {z:ℂ} (hz0:z≠0)
    (hz: -‖z‖ / 2≤z.re) (t:ℝ) :
    ‖_ae z t‖ ≤
      ((1 / 2:ℝ) ^ (-(1 / 2:ℝ))) ^2* ‖_ae (‖z‖ :ℂ) t‖ :=by
  have hR:0< ‖z‖ :=norm_pos_iff.mpr hz0
  have h1:=_hn (sq_nonneg t) (by norm_num: (0:ℝ) ≤1) hz (by positivity)
  have h2:=_hn (by norm_num: (0:ℝ) ≤1) (sq_nonneg t) hz (by positivity)
  have he1: ((t^2:ℝ) :ℂ) + ((1:ℝ) :ℂ) *z= (t:ℂ) ^2+z:=by push_cast; ring
  have he2: ((1:ℝ) :ℂ) + ((t^2:ℝ) :ℂ) *z=1+z* (t:ℂ) ^2:=by push_cast; ring
  rw [he1] at h1
  rw [he2] at h2
  simp only [one_mul] at h1
  rw [mul_comm (t^2) ‖z‖] at h2
  have hh:=mul_le_mul h1 h2 (norm_nonneg _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
  rw [_dM hR,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤_bj ‖z‖ t by unfold _bj; positivity)]
  unfold _ae _bj
  rw [norm_mul]
  nlinarith [hh]
theorem _nZ {z:ℂ} (him:z.im<0)
    (hz: -‖z‖ / 2≤z.re) :
    ‖_aD z‖ ≤ ((1 / 2:ℝ) ^ (-(1 / 2:ℝ))) ^2*_aa (1 - ‖z‖ ^2) :=by
  have hz0:z≠0:=by intro h; simp [h] at him
  have hR:=norm_pos_iff.mpr hz0
  have hi:=_dL (‖z‖ :ℂ)
    ((_cR hR).intervalIntegrable 0 1)
  unfold _aD
  calc
    _≤ ∫ t in Ioi (0:ℝ), ‖_ae z t‖ :=norm_integral_le_integral_norm _
    _≤ ∫ t in Ioi (0:ℝ), ((1 / 2:ℝ) ^ (-(1 / 2:ℝ))) ^2* ‖_ae (‖z‖ :ℂ) t‖ :=by
      apply integral_mono_ae (_dh him).integrableOn.norm (hi.norm.const_mul _)
      exact Filter.Eventually.of_forall (_oh hz0 hz)
    _=_:=by rw [integral_const_mul,_hR hR]
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _de:ℝ:=
  (((1 / 2:ℝ) ^ (-(1 / 2:ℝ))) ^2*8 / (2*Real.pi^2)) * (4:ℝ) ^ (7 / 8:ℝ)
theorem _hz:0≤_de:=by
  unfold _de
  positivity
theorem _oa {z:ℂ} (him:z.im<0)
    (hz: -‖z‖ / 2≤z.re) :
    ‖_aD z‖ ≤ (((1 / 2:ℝ) ^ (-(1 / 2:ℝ))) ^2*8) *
      ‖z‖ ^ (-(7 / 8:ℝ)) :=by
  have hz0:z≠0:=by intro h; simp [h] at him
  have hR:0< ‖z‖ :=norm_pos_iff.mpr hz0
  have hK:=_gN (sq_pos_of_pos hR)
  rw [←Real.rpow_natCast_mul hR.le] at hK
  norm_num at hK
  have hh:=mul_le_mul_of_nonneg_left hK (sq_nonneg ((1 / 2:ℝ) ^ (-(1 / 2:ℝ))))
  nlinarith [_nZ him hz]
theorem _kX {z:ℂ} (him:z.im<0)
    (hz: -‖z‖ / 2≤z.re) :
    ‖_ao z‖ ≤_de* ‖z‖ ^ (-(7 / 8:ℝ)) :=by
  have hn: ‖z / 4‖ = ‖z‖ / 4:=by rw [norm_div]; norm_num
  have him': (z / 4).im<0:=by simpa using div_neg_of_neg_of_pos him (by norm_num: (0:ℝ) <4)
  have hz': -‖z / 4‖ / 2≤ (z / 4).re:=by
    have hr: (z / 4).re=z.re / 4:=by simp
    rw [hn,hr]
    linarith
  have h:=_oa him' hz'
  rw [hn] at h
  have he: (‖z‖ / 4) ^ (-(7 / 8:ℝ)) = (4:ℝ) ^ (7 / 8:ℝ) * ‖z‖ ^ (-(7 / 8:ℝ)) :=by
    rw [show ‖z‖ / 4= (4:ℝ)⁻¹* ‖z‖ by ring,
      Real.mul_rpow (by norm_num) (norm_nonneg z),Real.inv_rpow (by norm_num: (0:ℝ) ≤4),
      ←Real.rpow_neg (by norm_num: (0:ℝ) ≤4)]
    norm_num
  rw [he] at h
  unfold _ao
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity:0<2*Real.pi^2)]
  have hd:=div_le_div_of_nonneg_right h (by positivity:0≤2*Real.pi^2)
  unfold _de
  convert! hd using 1<;>try ring
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _bN:ℝ:=_de* (2:ℝ) ^ (7 / 8:ℝ)
theorem _iT:0≤_bN:=by
  unfold _bN
  have h:=_hz
  positivity
theorem _qY {b:ℝ} {w:ℂ} (hb:0≤b) (hre:0≤w.re)
    (hn:4*b≤ ‖w‖) (θ:ℝ) :
    ‖w‖ / 2≤ ‖w - (b*Real.cos θ:ℝ)‖ ∧
      -‖w - (b*Real.cos θ:ℝ)‖ / 2≤ (w - (b*Real.cos θ:ℝ)).re:=by
  have hu: |b*Real.cos θ| ≤b:=by
    rw [abs_mul,abs_of_nonneg hb]
    nlinarith [Real.abs_cos_le_one θ]
  have hu':b*Real.cos θ≤b:= (le_abs_self _).trans hu
  have hh:=norm_sub_norm_le w ((b*Real.cos θ:ℝ) :ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  simp only [Complex.sub_re,Complex.ofReal_re]
  constructor<;>linarith
theorem _kY {b:ℝ} {w:ℂ} (hb:0<b)
    (him:w.im<0) (hre:0≤w.re) (hn:4*b≤ ‖w‖) (θ:ℝ) :
    ‖_ao (w - (b*Real.cos θ:ℝ))‖ ≤
      _bN* ‖w‖ ^ (-(7 / 8:ℝ)) :=by
  have hs:=_qY hb.le hre hn θ
  have hi: (w - (b*Real.cos θ:ℝ)).im<0:=by simpa using him
  have h:=_kX hi hs.2
  have hw0:0< ‖w‖ :=by linarith
  have hp:=Real.rpow_le_rpow_of_nonpos (by positivity:0< ‖w‖ / 2) hs.1
    (by norm_num: -(7 / 8:ℝ) ≤0)
  have he: (‖w‖ / 2) ^ (-(7 / 8:ℝ)) = (2:ℝ) ^ (7 / 8:ℝ) * ‖w‖ ^ (-(7 / 8:ℝ)) :=by
    rw [show ‖w‖ / 2= (2:ℝ)⁻¹* ‖w‖ by ring,
      Real.mul_rpow (by norm_num) hw0.le,Real.inv_rpow (by norm_num: (0:ℝ) ≤2),
      ←Real.rpow_neg (by norm_num: (0:ℝ) ≤2)]
    norm_num
  rw [he] at hp
  have hh:=mul_le_mul_of_nonneg_left hp _hz
  unfold _bN
  nlinarith
theorem _lb {b:ℝ} {w:ℂ} (hb:0<b)
    (him:w.im<0) (hre:0≤w.re) (hn:4*b≤ ‖w‖) :
    ‖_aI b w‖ ≤_bN* ‖w‖ ^ (-(7 / 8:ℝ)) :=by
  have hi:= (_da hb.le (Or.inl him)).intervalIntegrable
    (μ:=volume) 0 Real.pi
  have hI: ‖∫ θ in (0:ℝ)..Real.pi,_ao (w - (b*Real.cos θ:ℝ))‖ ≤
      Real.pi* (_bN* ‖w‖ ^ (-(7 / 8:ℝ))) :=by
    calc
      _≤ ∫ θ in (0:ℝ)..Real.pi, ‖_ao (w - (b*Real.cos θ:ℝ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le
      _≤ ∫ _θ in (0:ℝ)..Real.pi,_bN* ‖w‖ ^ (-(7 / 8:ℝ)) :=by
        apply intervalIntegral.integral_mono Real.pi_pos.le hi.norm intervalIntegrable_const
        exact _kY hb him hre hn
      _=_:=by simp; ring
  unfold _aI
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have h:=mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr Real.pi_pos.le)
  simpa only [←mul_assoc,inv_mul_cancel₀ Real.pi_ne_zero,one_mul] using h
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _cp (b:ℝ) :ℝ:=
  _bN+_cy b* (2:ℝ) ^ (3 / 8:ℝ) / Real.pi^2
theorem _fB {b:ℝ} (hb:0<b) :0≤_cp b:=by
  unfold _cp
  have hS:=_iT
  have hC:=_gi hb
  positivity
theorem _kx {b:ℝ} {w:ℂ} (hb:0<b)
    (him:w.im<0) (hre:0≤w.re) (hn:4*b+32≤ ‖w‖) :
    ‖_at b w‖ ≤_cp b* ‖w‖ ^ (-(3 / 8:ℝ)) :=by
  have hw0:0< ‖w‖ :=by linarith
  have hdist: ‖w‖ - b≤ ‖w - b‖ :=by
    have h:=norm_sub_norm_le w (b:ℂ)
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] using h
  have hD:16≤ ‖w - b‖ :=by linarith
  have hhalf: ‖w‖ / 2≤ ‖w - b‖ :=by linarith
  have hS:=_lb hb him hre (by linarith:4*b≤ ‖w‖)
  have hC:=_kL hb him hre hD
  have hpS: ‖w‖ ^ (-(7 / 8:ℝ)) ≤ ‖w‖ ^ (-(3 / 8:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpC:=Real.rpow_le_rpow_of_nonpos (by positivity:0< ‖w‖ / 2) hhalf
    (by norm_num: -(3 / 8:ℝ) ≤0)
  have he: (‖w‖ / 2) ^ (-(3 / 8:ℝ)) = (2:ℝ) ^ (3 / 8:ℝ) * ‖w‖ ^ (-(3 / 8:ℝ)) :=by
    rw [show ‖w‖ / 2= (2:ℝ)⁻¹* ‖w‖ by ring,
      Real.mul_rpow (by norm_num) hw0.le,Real.inv_rpow (by norm_num: (0:ℝ) ≤2),
      ←Real.rpow_neg (by norm_num: (0:ℝ) ≤2)]
    norm_num
  rw [he] at hpC
  have hs:=mul_le_mul_of_nonneg_left hpS _iT
  have hc:=mul_le_mul_of_nonneg_left hpC (_gi hb)
  have hnorm: ‖Complex.I*_au b w / ((Real.pi^2:ℝ) :ℂ)‖ =
      ‖_au b w‖ / Real.pi^2:=by
    rw [norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
  unfold _at
  calc
    _≤ ‖_aI b w‖ + ‖Complex.I*_au b w / ((Real.pi^2:ℝ) :ℂ)‖ :=norm_sub_le _ _
    _= ‖_aI b w‖ + ‖_au b w‖ / Real.pi^2:=by rw [hnorm]
    _≤_bN* ‖w‖ ^ (-(3 / 8:ℝ)) +
        (_cy b* ((2:ℝ) ^ (3 / 8:ℝ) * ‖w‖ ^ (-(3 / 8:ℝ)))) / Real.pi^2:=by
      apply add_le_add (hS.trans hs)
      exact div_le_div_of_nonneg_right (hC.trans hc) (sq_nonneg _)
    _=_:=by unfold _cp; ring
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _oN {s:ℂ} (hs:0<s.im) : ‖Complex.sqrt s‖ =Real.sqrt ‖s‖ :=by
  rw [←_cb hs,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
theorem _pL {α D:ℝ} (hα:0<α) (hD:0<D)
    {s:ℂ} (hs:0<s.im) (hn: ‖s‖ ≤α/2)
    (hq: ‖Complex.sqrt s‖ ≤α/(2*D)) :D≤ ‖_ag α s‖ :=by
  have hqp:0< ‖Complex.sqrt s‖ :=norm_pos_iff.mpr (by
    intro he
    have hp:= (_bf hs).1
    rw [he] at hp
    simp at hp)
  have ht:=norm_sub_le (_ag α s) (Complex.sqrt s)
  rw [show _ag α s - Complex.sqrt s= (α:ℂ)/Complex.sqrt s by unfold _ag; ring,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hα] at ht
  have ht':= (div_le_iff₀ hqp).mp ht
  have hq':= (le_div_iff₀ (by positivity:0<2*D)).mp hq
  have hsquare:=_cb hs
  nlinarith
theorem _ic {α:ℝ} (hα:0<α) :
    ∃ ε C:ℝ,0<ε∧0≤C∧ ∀ s:ℂ,0<s.im→ ‖s‖ <ε→
      ‖_af α s‖ ≤C / Real.sqrt ‖s‖ :=by
  let b:=2*Real.sqrt α
  let D:=4*b+32
  let ε:=min (α/2) ((α/(2*D))^2)
  let C:=1+2*Real.pi*_cp b
  have hb:0<b:=by dsimp [b]; positivity
  have hD:0<D:=by dsimp [D]; linarith
  have hε:0<ε:=by dsimp [ε]; positivity
  have hC:0≤C:=by dsimp [C]; have:=_fB hb; positivity
  refine ⟨ε,C,hε,hC,?_⟩
  intro s hs hsn
  have hsa: ‖s‖ <α/2:=hsn.trans_le (min_le_left _ _)
  have hsq: ‖s‖ < (α/(2*D))^2:=hsn.trans_le (min_le_right _ _)
  have hq: ‖Complex.sqrt s‖ ≤α/(2*D) :=by
    have hp:0<α/(2*D) :=by positivity
    have hn:=norm_nonneg (Complex.sqrt s)
    have he:=_cb hs
    nlinarith
  have hr:=_pL hα hD hs hsa.le hq
  have hrim: (_ag α s).im<0:= (_bD hs α).1.mpr (by linarith)
  have hrre:= (_iw hs hα).le
  have hg: ‖_ap b (_ag α s)‖ ≤1:=
    _qz hb.le (by dsimp [D] at hr; linarith)
  have hH:=_kx hb hrim hrre hr
  have hp: ‖_ag α s‖ ^ (-(3/8:ℝ)) ≤1:=
    Real.rpow_le_one_of_one_le_of_nonpos (by dsimp [D] at hr; linarith) (by norm_num)
  have hHb: ‖_at b (_ag α s)‖ ≤_cp b:=
    hH.trans (by simpa using mul_le_mul_of_nonneg_left hp (_fB hb))
  rw [_bY α hs,_dZ hs (by linarith),norm_div,_oN hs]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  change ‖_ap b (_ag α s) -
    2*Real.pi*Complex.I*_at b (_ag α s)‖ ≤C
  apply (norm_sub_le _ _).trans
  have hn: ‖2*Real.pi*Complex.I*_at b (_ag α s)‖ =
      2*Real.pi*‖_at b (_ag α s)‖ :=by
    simp [Real.pi_pos.le]
  rw [hn]
  have hh:=mul_le_mul_of_nonneg_left hHb (show 0≤2*Real.pi by positivity)
  dsimp [C]
  linarith
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _dO {α:ℝ} (hα:0<α) (hα1:α≤1)
    {s:ℂ} (hs:0<s.im) (hn:256≤ ‖s‖) :
    ‖_af α s‖ ≤2 / ‖s‖ :=by
  let q:= ‖Complex.sqrt s‖
  let b:=2*Real.sqrt α
  have hq0:0≤q:=norm_nonneg _
  have hqs:q^2= ‖s‖ :=_cb hs
  have hq:16≤q:=by nlinarith
  have hqp:0<q:=by linarith
  have hb:0≤b:=by dsimp [b]; positivity
  have hb2:b≤2:=by
    have he:Real.sqrt α≤1:=Real.sqrt_le_one.mpr hα1
    dsimp [b]
    linarith
  have hr:=norm_sub_le (_ag α s) ((α:ℂ)/Complex.sqrt s)
  rw [show _ag α s - (α:ℂ)/Complex.sqrt s=Complex.sqrt s by unfold _ag; ring,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hα] at hr
  change q≤ ‖_ag α s‖ +α/q at hr
  have hd:α/q≤1:= (div_le_iff₀ hqp).mpr (by linarith)
  have hhalf:q/2≤ ‖_ag α s‖-(4+b) :=by linarith
  have hrp:4+b< ‖_ag α s‖ :=by linarith
  have hg:=_iS hb hrp
  have hg': ‖_ap b (_ag α s)‖ ≤2/q:=by
    apply hg.trans
    calc
      1/(‖_ag α s‖-(4+b)) ≤1/(q/2) :=
        div_le_div_of_nonneg_left zero_le_one (by linarith) hhalf
      _=2/q:=by field_simp
  rw [_bY α hs,_ea hs (by linarith),norm_div]
  change ‖_ap b (_ag α s)‖ / q≤2/‖s‖
  apply (div_le_div_of_nonneg_right hg' hq0).trans_eq
  rw [←hqs]
  field_simp
end AperyMoments
end
noncomputable section
open MeasureTheory
namespace AperyMoments
theorem _eW {α c:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hc:0<c) (hcz:c≠z.im) :
    Integrable (fun x:ℝ=>_af α ((x:ℂ)+c*Complex.I)/((x:ℂ)+c*Complex.I-z)) :=by
  have hi:=_dH (_af α) z 2 256 c
    (by norm_num) (by norm_num) hc hcz
    (fun _ hv=>_bX hα hα1 hv.ne')
    (fun _ hv hn=>_dO hα hα1 hv hn)
  have ht:= (measurePreserving_sub_right volume z.re).integrable_comp_of_integrable hi
  simpa only [_az,_aw,Function.comp_def,Complex.ofReal_sub,
    add_sub_cancel] using ht
theorem _ov {α c:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hc:0<c) (hcz:c<z.im) :
    (∫ x:ℝ,_af α ((x:ℂ)+c*Complex.I)/((x:ℂ)+c*Complex.I-z)) =
      (2*Real.pi*Complex.I)*_af α z:=
  _mX (_af α) z 2 256 c
    (by norm_num) (by norm_num) hc hcz
    (fun _ hv=>_bX hα hα1 hv.ne')
    (fun _ hv hn=>_dO hα hα1 hv hn)
theorem _ow {α c:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hc:0<c) (hcz:z.im<c) :
    (∫ x:ℝ,_af α ((x:ℂ)+c*Complex.I)/((x:ℂ)+c*Complex.I-z)) =0:=
  _mY (_af α) z 2 256 c
    (by norm_num) (by norm_num) hc hcz
    (fun _ hv=>_bX hα hα1 hv.ne')
    (fun _ hv hn=>_dO hα hα1 hv hn)
def _aO (α c:ℝ) (z:ℂ) (x:ℝ) :ℂ:=
  _af α ((x:ℂ)+c*Complex.I)/((x:ℂ)+c*Complex.I-z) -
    starRingEnd ℂ (_af α ((x:ℂ)+c*Complex.I))/((x:ℂ)-c*Complex.I-z)
theorem _ou {α c:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hc:0<c) (hz:0<z.im) :
    (∫ x:ℝ,starRingEnd ℂ (_af α ((x:ℂ)+c*Complex.I))/
      ((x:ℂ)-c*Complex.I-z)) =0:=by
  have he:=_ow (z:=starRingEnd ℂ z) hα hα1 hc
    (by simp; linarith)
  have hh:=congrArg (starRingEnd ℂ) he
  rw [←integral_conj] at hh
  simpa only [map_div₀,map_sub,map_add,Complex.conj_ofReal,map_mul,Complex.conj_I,
    mul_neg, ←sub_eq_add_neg,starRingEnd_self_apply,map_zero] using hh
theorem _ia {α c:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hc:0<c) (hz:0<z.im) :
    Integrable (fun x:ℝ=>starRingEnd ℂ (_af α ((x:ℂ)+c*Complex.I))/
      ((x:ℂ)-c*Complex.I-z)) :=by
  have hi:=_eW (z:=starRingEnd ℂ z) hα hα1 hc
    (by simp; linarith)
  have hh:Integrable (fun x:ℝ=>starRingEnd ℂ
      (_af α ((x:ℂ)+c*Complex.I)/((x:ℂ)+c*Complex.I-starRingEnd ℂ z))) :=by
    apply hi.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun x=>le_of_eq (Complex.norm_conj _))
  simpa only [map_div₀,map_sub,map_add,Complex.conj_ofReal,map_mul,Complex.conj_I,
    mul_neg, ←sub_eq_add_neg,starRingEnd_self_apply] using hh
theorem _fc {α c:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hc:0<c) (hcz:c<z.im) :
    Integrable (_aO α c z) :=
  (_eW hα hα1 hc hcz.ne).sub
    (_ia hα hα1 hc (hc.trans hcz))
theorem _oX {α c:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hc:0<c) (hcz:c<z.im) :
    (∫ x:ℝ,_aO α c z x) = (2*Real.pi*Complex.I)*_af α z:=by
  unfold _aO
  rw [integral_sub (_eW hα hα1 hc hcz.ne)
    (_ia hα hα1 hc (hc.trans hcz)),
    _ov hα hα1 hc hcz,
    _ou hα hα1 hc (hc.trans hcz),sub_zero]
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex
def _bC (A z:ℂ) (x c:ℝ) :ℂ:=
  A/((x:ℂ)+c*I-z)-starRingEnd ℂ A/((x:ℂ)-c*I-z)
theorem _il (A z:ℂ) (x c:ℝ)
    (hp: (x:ℂ)+c*I-z≠0) (hm: (x:ℂ)-c*I-z≠0) :
    _bC A z x c=
      (2*I*(A.im:ℂ))/((x:ℂ)+c*I-z) -
      (2*I*(c:ℂ)*starRingEnd ℂ A)/
        (((x:ℂ)+c*I-z)*((x:ℂ)-c*I-z)) :=by
  have hA:A=(A.re:ℂ)+(A.im:ℂ)*I:= (Complex.re_add_im A).symm
  unfold _bC
  field_simp [hp,hm]
  rw [hA]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp only [Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  simp only [mul_zero,mul_one,add_zero,zero_add]
  ring
theorem _he {z:ℂ} {c:ℝ} (hz:0<z.im)
    (hc:0≤c) (hcz:c≤z.im/2) (x:ℝ) :
    z.im/2≤‖(x:ℂ)+c*I-z‖ ∧z.im/2≤‖(x:ℂ)-c*I-z‖ :=by
  constructor
  · have hi:=Complex.abs_im_le_norm ((x:ℂ)+c*I-z)
    have he: ((x:ℂ)+c*I-z).im=c-z.im:=by simp
    rw [he,abs_of_nonpos (by linarith)] at hi
    linarith
  · have hi:=Complex.abs_im_le_norm ((x:ℂ)-c*I-z)
    have he: ((x:ℂ)-c*I-z).im= -c-z.im:=by simp
    rw [he,abs_of_nonpos (by linarith)] at hi
    linarith
theorem _oW {z:ℂ} {c:ℝ} (hz:0<z.im)
    (hc:0≤c) (hcz:c≤z.im/2) (A:ℂ) (x:ℝ) :
    ‖_bC A z x c‖≤4*|A.im|/z.im+8*c*‖A‖/z.im^2:=by
  obtain ⟨hp,hm⟩ :=_he hz hc hcz x
  have hp0:0<‖(x:ℂ)+c*I-z‖ :=lt_of_lt_of_le (by positivity) hp
  have hm0:0<‖(x:ℂ)-c*I-z‖ :=lt_of_lt_of_le (by positivity) hm
  rw [_il A z x c (norm_pos_iff.mp hp0) (norm_pos_iff.mp hm0)]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_div,norm_mul,norm_ofNat,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hc,Complex.norm_conj]
  have h1:2*|A.im|/‖(x:ℂ)+c*I-z‖≤4*|A.im|/z.im:=by
    apply (div_le_div_iff₀ hp0 hz).mpr
    nlinarith [abs_nonneg A.im]
  have h2:2*c*‖A‖/(‖(x:ℂ)+c*I-z‖*‖(x:ℂ)-c*I-z‖)≤8*c*‖A‖/z.im^2:=by
    apply (div_le_div_iff₀ (mul_pos hp0 hm0) (sq_pos_of_pos hz)).mpr
    have hh:z.im^2/4≤‖(x:ℂ)+c*I-z‖*‖(x:ℂ)-c*I-z‖ :=by nlinarith
    have hn:0≤c*‖A‖ :=mul_nonneg hc (norm_nonneg A)
    nlinarith
  exact add_le_add h1 h2
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _iy (α:ℝ) {x:ℝ} (hx:0<x) :
    Tendsto (_ag α) (𝓝 (x:ℂ)) (𝓝 (_an α x:ℂ)) :=by
  have hs: (x:ℂ) ∈ Complex.slitPlane:=Or.inl hx
  simpa only [_dW α hx.le] using (_ff α hs).continuousAt.tendsto
theorem _bF {x:ℝ} (hx:0<x) :
    Tendsto (fun z:ℂ=> ‖z‖) (𝓝 (x:ℂ)) (𝓝 x) :=by
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] using continuous_norm.tendsto (x:ℂ)
theorem _iz {α x:ℝ} (hx:0<x) (hαx:α<x) :
    Tendsto (_ag α) (𝓝[{s:ℂ | 0<s.im}] (x:ℂ))
      (𝓝[{w:ℂ | 0<w.im}] (_an α x:ℂ)) :=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(_iy α hx).mono_left nhdsWithin_le_nhds, ?_⟩
  have hn:= (_bF hx).eventually (Ioi_mem_nhds hαx)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hn] with s hs hsn
  exact (_bD hs α).2.2.mpr hsn
theorem _dX {α x:ℝ} (hx:0<x) (hxα:x<α) :
    Tendsto (_ag α) (𝓝[{s:ℂ | 0<s.im}] (x:ℂ))
      (𝓝[{w:ℂ | w.im<0}] (_an α x:ℂ)) :=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(_iy α hx).mono_left nhdsWithin_le_nhds, ?_⟩
  have hn:= (_bF hx).eventually (Iio_mem_nhds hxα)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hn] with s hs hsn
  exact (_bD hs α).1.mpr hsn
theorem _ix {α x:ℝ} (hx:0<x) (hne:x≠α) :
    Tendsto (_ag α) (𝓝[{s:ℂ | 0<s.im}] (x:ℂ))
      (𝓝[{w:ℂ | w.im≠0}] (_an α x:ℂ)) :=by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (_dX hx h).mono_right
      (nhdsWithin_mono _ (fun _ hi=>ne_of_lt hi))
  · exact (_iz hx h).mono_right
      (nhdsWithin_mono _ (fun _ hi=>ne_of_gt hi))
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _hj {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    (x:ℝ) :Tendsto (fun z:ℂ=> (z.im:ℂ) *_aj h z)
      (𝓝[{z:ℂ | z.im≠0}] (x:ℂ)) (𝓝 0) :=by
  have he (z:ℂ) : (z.im:ℂ) *_aj h z=
      ∫ t:ℝ, (z.im:ℂ) *_aq h z t:=by
    rw [_aj,integral_const_mul]
  simp_rw [he]
  have hz: (0:ℂ) = ∫ _t:ℝ, (0:ℂ) :=by simp
  rw [hz]
  apply tendsto_integral_filter_of_dominated_convergence (fun t=> |h t|)
  · apply Eventually.of_forall
    intro z
    exact (aestronglyMeasurable_const.mul (_eA hh z).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    apply Eventually.of_forall
    intro t
    have hd:0< ‖z - (t:ℂ)‖ :=by
      have hb:=_bQ hz t
      exact (abs_pos.mpr hz).trans_le hb
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,_aq,norm_div,
      Complex.norm_real,Real.norm_eq_abs]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right (_bQ hz t) (abs_nonneg (h t))
  · exact hi.abs
  · have hne: ∀ᵐ t:ℝ ∂volume,t≠x:=by
      apply ae_iff.mpr
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton x:volume {x} =0)
    filter_upwards [hne] with t ht
    have hd: (x:ℂ) - t≠0:=by
      rw [←Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht.symm)
    have hc:ContinuousAt (fun z:ℂ=> (z.im:ℂ) *_aq h z t) (x:ℂ) :=by
      unfold _aq
      exact (by fun_prop:ContinuousAt (fun z:ℂ=> (z.im:ℂ)) (x:ℂ)).mul
        (continuousAt_const.div (by fun_prop) hd)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _fr (f:ℝ→ℝ) (x:ℝ) {y:ℝ} (hy:0<y) :
    y* (∫ u:ℝ,f (x+y*u)) = ∫ t:ℝ,f t:=by
  have he:=Measure.integral_comp_mul_left (fun t=>f (x+t)) y
  rw [abs_of_pos (inv_pos.mpr hy),smul_eq_mul] at he
  rw [he, ←mul_assoc,mul_inv_cancel₀ (ne_of_gt hy),one_mul]
  exact integral_add_left_eq_self f x
theorem _gF {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {z:ℂ} (hz:0<z.im) :
    (_aj h z).im=
      -(∫ u:ℝ,h (z.re+z.im*u) * (1+u^2)⁻¹) :=by
  have hiK:=_bU hh hi hz
    (fun t _=>by simpa only [abs_of_pos hz] using _bQ (ne_of_gt hz) t)
  have him:=integral_im hiK
  change (∫ t:ℝ, (_aq h z t).im) = (∫ t:ℝ,_aq h z t).im at him
  rw [_aj, ←him]
  rw [←_fr (fun t=> (_aq h z t).im) z.re hz]
  rw [←integral_const_mul, ←integral_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have hden: (z.re - (z.re+z.im*u))^2+z.im^2=z.im^2* (1+u^2) :=by ring
  have hu: (1:ℝ) +u^2≠0:=by positivity
  simp only [_aq,Complex.div_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.sub_im,Complex.sub_re,sub_zero,zero_mul,Complex.normSq_apply]
  field_simp
  ring
theorem _mk {h:ℝ→ℝ} (hh:Measurable h)
    (hi:Integrable h) {M:ℝ} (hM: ∀ t, |h t| ≤M) {x:ℝ} (hc:ContinuousAt h x) :
    Tendsto (fun z:ℂ=> (_aj h z).im)
      (𝓝[{z:ℂ | 0<z.im}] (x:ℂ)) (𝓝 (-Real.pi*h x)) :=by
  have hlim:Tendsto (fun z:ℂ=> ∫ u:ℝ,h (z.re+z.im*u) * (1+u^2)⁻¹)
      (𝓝[{z:ℂ | 0<z.im}] (x:ℂ)) (𝓝 (∫ u:ℝ,h x* (1+u^2)⁻¹)) :=by
    apply tendsto_integral_filter_of_dominated_convergence (fun u:ℝ=>M* (1+u^2)⁻¹)
    · apply Eventually.of_forall
      intro z
      exact ((hh.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    · apply Eventually.of_forall
      intro z
      apply Eventually.of_forall
      intro u
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity:0≤ (1+u^2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
    · exact integrable_inv_one_add_sq.const_mul M
    · apply Eventually.of_forall
      intro u
      have ht:Tendsto (fun z:ℂ=>z.re+z.im*u)
          (𝓝[{z:ℂ | 0<z.im}] (x:ℂ)) (𝓝 x) :=by
        simpa using (show ContinuousAt (fun z:ℂ=>z.re+z.im*u) (x:ℂ) by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
      exact (hc.tendsto.comp ht).mul_const _
  have he: (fun z:ℂ=> -(∫ u:ℝ,h (z.re+z.im*u) * (1+u^2)⁻¹)) =ᶠ[
      𝓝[{z:ℂ | 0<z.im}] (x:ℂ)] (fun z=> (_aj h z).im) :=by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (_gF hh hi hz).symm
  have hl:=hlim.neg.congr' he
  convert hl using 1
  congr 1
  rw [integral_const_mul,integral_univ_inv_one_add_sq]
  ring
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
theorem _gC (h:ℝ→ℝ) (x:ℝ) :
    (_aj h (x:ℂ)).im=0:=by
  have he:=_dc h (x:ℂ)
  rw [Complex.conj_ofReal] at he
  have hi:=congrArg Complex.im he
  change (_aj h (x:ℂ)).im= -(_aj h (x:ℂ)).im at hi
  linarith
theorem _mh {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {s:Set ℝ} (hs:MeasurableSet s) {z:ℂ} (hz:z.im≠0) :
    _aj h z=_aj (s.indicator h) z+
      _aj (sᶜ.indicator h) z:=by
  rw [_eB h hs,_eB h hs.compl]
  exact (integral_add_compl hs (_bU hh hi (abs_pos.mpr hz)
    (fun t _=>_bQ hz t))).symm
theorem _gG {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {x:ℝ} (hc:ContinuousAt h x) :
    Tendsto (fun z:ℂ=> (_aj h z).im)
      (𝓝[{z:ℂ | 0<z.im}] (x:ℂ)) (𝓝 (-Real.pi*h x)) :=by
  have hn: ∀ᶠ t in 𝓝 x, |h t| < |h x| +1:=hc.abs.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨ε,hε,hsub⟩ :=Metric.mem_nhds_iff.mp hn
  let r:=ε/2
  have hr:0<r:=by dsimp [r]; positivity
  let k:ℝ→ℝ:= (Icc (x-r) (x+r)).indicator h
  have hk:Measurable k:=hh.indicator measurableSet_Icc
  have hki:Integrable k:=hi.indicator measurableSet_Icc
  have hkbound: ∀ t, |k t| ≤ |h x|+1:=by
    intro t
    by_cases ht:t ∈ Icc (x-r) (x+r)
    · dsimp only [k]
      rw [indicator_of_mem ht]
      have hmem:t ∈ ball x ε:=by
        rw [mem_ball,Real.dist_eq,abs_lt]
        dsimp [r] at ht
        constructor<;>linarith [ht.1,ht.2]
      exact le_of_lt (hsub hmem)
    · dsimp only [k]
      rw [indicator_of_notMem ht,abs_zero]
      positivity
  have hkc:ContinuousAt k x:=by
    apply hc.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds (by linarith:x-r<x) (by linarith:x<x+r)] with t ht
    exact indicator_of_mem ht h
  have hkx:k x=h x:=by
    dsimp only [k]
    exact indicator_of_mem (show x ∈ Icc (x-r) (x+r) from ⟨by linarith,by linarith⟩) h
  have hl:=_mk hk hki hkbound hkc
  rw [hkx] at hl
  have ho:= ((show ContinuousAt (fun z:ℂ=> (_aj (_bt h x r) z).im) (x:ℂ) from
    Complex.continuous_im.continuousAt.comp (_oV hh hi hr)).tendsto).mono_left
      (nhdsWithin_le_nhds (s:= {z:ℂ | 0<z.im}))
  rw [_gC] at ho
  have hsum:=hl.add ho
  simp only [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [_mh hh hi measurableSet_Icc (ne_of_gt hz),Complex.add_im]
  rfl
theorem _mj {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {x:ℝ} (hc:ContinuousAt h x) :
    Tendsto (fun z:ℂ=> (_aj h z).im)
      (𝓝[{z:ℂ | z.im<0}] (x:ℂ)) (𝓝 (Real.pi*h x)) :=by
  have ht:Tendsto (starRingEnd ℂ) (𝓝[{z:ℂ | z.im<0}] (x:ℂ))
      (𝓝[{z:ℂ | 0<z.im}] (x:ℂ)) :=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show ContinuousAt (starRingEnd ℂ) (x:ℂ) by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using neg_pos.mpr hz
  have hl:= ((_gG hh hi hc).comp ht).neg
  simpa only [Function.comp_def,_dc,Complex.conj_im,neg_mul,neg_neg] using hl
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace AperyMoments
theorem _nv {t:ℝ} (ht:0<t) (ht4:t≠4) :
    ContinuousAt _ad t:=by
  by_cases hh:t<4
  · have hm:1 - t^2/16<1:=by nlinarith [sq_pos_of_pos ht]
    have hK:= (_gK.continuousAt (Iio_mem_nhds hm)).comp
      (f:=fun u:ℝ=>1-u^2/16) (by fun_prop)
    apply (hK.div_const (2*Real.pi^2)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht hh] with u hu
    simp [_ad,_ay,abs_of_pos hu.1,hu.2]
  · have hgt:4<t:=lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm ht4)
    apply (show ContinuousAt (fun _:ℝ=> (0:ℝ)) t from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hgt] with u hu
    change 4<u at hu
    have hup:0<u:=by linarith
    simp [_ad,abs_of_pos hup,not_lt.mpr hu.le]
theorem _nu {δ t:ℝ} (hδ:0<δ) (ht:δ≤t) :
    |_ad t| ≤_aa (1-δ^2/16) / (2*Real.pi^2) :=by
  rw [abs_of_nonneg (_bJ t)]
  have hm:1-δ^2/16<1:=by nlinarith [sq_pos_of_pos hδ]
  by_cases hh: |t| <4
  · rw [_ad,if_pos hh,_ay]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply _cE _ hm
    nlinarith
  · rw [_ad,if_neg hh]
    exact div_nonneg (_dD hm.le) (by positivity)
theorem _lY {b:ℝ} (hb:0<b) (w c:ℝ) :
    volume {θ:ℝ | θ ∈ Icc 0 Real.pi∧w-b*Real.cos θ=c} =0:=by
  apply Set.Subsingleton.measure_zero
  intro θ hθ φ hφ
  apply Real.strictAntiOn_cos.injOn hθ.1 hφ.1
  nlinarith [hθ.2,hφ.2]
theorem _iU {b w:ℝ} (hb:0<b) (hw:b<w) :
    ContinuousAt (_ah b) w:=by
  let δ:= (w-b)/2
  have hδ:0<δ:=by dsimp [δ]; linarith
  let M:=_aa (1-δ^2/16)/(2*Real.pi^2)
  change Tendsto _ _ _
  unfold _ah
  apply Tendsto.const_mul
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _:ℝ=>M)
  · apply Eventually.of_forall
    intro u
    exact (_cJ.comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (show w-δ<w by linarith)] with u hu
    change w-δ<u at hu
    apply Eventually.of_forall
    intro θ _
    rw [Real.norm_eq_abs]
    apply _nu hδ
    have hcos:=Real.cos_le_one θ
    have hm:=mul_le_mul_of_nonneg_left hcos hb.le
    dsimp [δ] at*
    linarith
  · exact intervalIntegrable_const
  · have hne: ∀ᵐ θ:ℝ ∂volume,θ ∉ {θ:ℝ | θ ∈ Icc 0 Real.pi∧w-b*Real.cos θ=4} :=by
      apply ae_iff.mpr
      simpa only [not_not,Set.ofPred_mem_eq] using _lY hb w 4
    filter_upwards [hne] with θ hθ hθI
    rw [uIoc_of_le Real.pi_pos.le] at hθI
    have hpos:0<w-b*Real.cos θ:=by
      have hm:=mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hb.le
      linarith
    have hnot:w-b*Real.cos θ≠4:=by
      intro he
      exact hθ ⟨⟨hθI.1.le,hθI.2⟩,he⟩
    exact ((_nv hpos hnot).comp (f:=fun u:ℝ=>u-b*Real.cos θ)
      (by fun_prop)).tendsto
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _qZ {α x:ℝ} (_hα:0≤α) (hx:0<x) (hne:x≠α) :
    Tendsto (fun s:ℂ=> (Complex.sqrt s).im*
      (_ap (2*Real.sqrt α) (_ag α s)).re)
      (𝓝[{s:ℂ | 0<s.im}] (x:ℂ)) (𝓝 0) :=by
  have hh:=_be (2*Real.sqrt α)
  have hi:=_bn (show 0≤2*Real.sqrt α by positivity)
  have hv:= (_hj hh hi (_an α x)).comp
    (_ix hx hne)
  have hvr:=Complex.continuous_re.continuousAt.tendsto.comp hv
  simp only [Function.comp_def,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.zero_re] at hvr
  have hn:= (_bF hx).mono_left
    (nhdsWithin_le_nhds (s:= {s:ℂ | 0<s.im}))
  have hd:Tendsto (fun s:ℂ=>1-α/‖s‖) (𝓝[{s:ℂ | 0<s.im}] (x:ℂ))
      (𝓝 (1-α/x)) :=tendsto_const_nhds.sub (tendsto_const_nhds.div hn (ne_of_gt hx))
  have hd0:1-α/x≠0:=by
    intro he
    apply hne
    have hd':= (sub_eq_zero.mp he)
    simpa using (eq_div_iff (ne_of_gt hx)).mp hd'
  have hl:=hvr.div hd hd0
  simp only [zero_div] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin,hd.eventually (eventually_ne_nhds hd0)] with s hs hds
  change ((_ag α s).im* (_ap (2*Real.sqrt α) (_ag α s)).re) /
    (1-α/‖s‖) =_
  rw [_dV hs]
  field_simp
theorem _if {α x L:ℝ} (hα:0≤α) (hx:0<x) (hne:x≠α)
    (hg:Tendsto (fun s:ℂ=> (_ap (2*Real.sqrt α) (_ag α s)).im)
      (𝓝[{s:ℂ | 0<s.im}] (x:ℂ)) (𝓝 L)) :
    Tendsto (fun s:ℂ=> (_aB α s).im)
      (𝓝[{s:ℂ | 0<s.im}] (x:ℂ)) (𝓝 (L / Real.sqrt x)) :=by
  have hq:Tendsto Complex.sqrt (𝓝[{s:ℂ | 0<s.im}] (x:ℂ)) (𝓝 (Real.sqrt x:ℂ)) :=by
    simpa only [_bR hx.le] using
      (Complex.differentiableAt_sqrt (z:= (x:ℂ)) (Or.inl hx)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hqr:=Complex.continuous_re.continuousAt.tendsto.comp hq
  have hqn:= (show Continuous Complex.normSq by fun_prop).continuousAt.tendsto.comp hq
  simp only [Complex.ofReal_re] at hqr
  have hnorm:Complex.normSq (Real.sqrt x:ℂ) =x:=by simp [Complex.normSq_apply, ←pow_two,Real.sq_sqrt hx.le]
  rw [hnorm] at hqn
  have hv:=_qZ hα hx hne
  have hl:= ((hg.mul hqr).sub hv).div hqn (ne_of_gt hx)
  simp only [sub_zero] at hl
  have he: (L*Real.sqrt x)/x=L/Real.sqrt x:=by
    have hs:=Real.sq_sqrt hx.le
    have hp:=Real.sqrt_pos.mpr hx
    apply (div_eq_div_iff (ne_of_gt hx) (ne_of_gt hp)).mpr
    linear_combination L*hs
  rw [he] at hl
  convert hl using 1
  funext s
  simp only [_aB,Complex.div_im,Function.comp_def,Pi.div_apply]
  ring
theorem _oS {α x:ℝ} (hα:0<α) (hx:0<x) (hαx:α<x) :
    Tendsto (fun s:ℂ=> (_aB α s).im)
      (𝓝[{s:ℂ | 0<s.im}] (x:ℂ))
      (𝓝 ((-Real.pi*_ah (2*Real.sqrt α) (_an α x))/Real.sqrt x)) :=by
  apply _if hα.le hx (ne_of_gt hαx)
  exact (_gG (_be _)
    (_bn (by positivity))
    (_iU (by positivity) (_cP hα.le hx (ne_of_gt hαx)))).comp
      (_iz hx hαx)
theorem _oR {α x:ℝ} (hα:0<α) (hx:0<x) (hxα:x<α) :
    Tendsto (fun s:ℂ=> (_aB α s).im)
      (𝓝[{s:ℂ | 0<s.im}] (x:ℂ))
      (𝓝 ((Real.pi*_ah (2*Real.sqrt α) (_an α x))/Real.sqrt x)) :=by
  apply _if hα.le hx (ne_of_lt hxα)
  exact (_mj (_be _)
    (_bn (by positivity))
    (_iU (by positivity) (_cP hα.le hx (ne_of_lt hxα)))).comp
      (_dX hx hxα)
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _bL (b w:ℝ) :ℂ:=
  Real.pi⁻¹ • ∫ u in b..w,
    (Real.sqrt (u^2 - b^2))⁻¹ • _ai (((w - u) ^2 / 16:ℝ) :ℂ)
theorem _iH {b w v:ℝ} (hb:0<b) (hw:b<w) (hv:v ∈ Icc 0 1) :
    (w - b) * (Real.sqrt ((w - (w - b) *v) ^2 - b^2))⁻¹=
      (w - b) * (w - b) ^ (-(1 / 2:ℝ)) *
        ((b* (1+v) +w* (1 - v)) ^ (-(1 / 2:ℝ)) *_ac v) :=by
  have ha:0<w - b:=sub_pos.mpr hw
  have hc:0<b* (1+v) +w* (1 - v) :=by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hv.2)]
  have hd:0≤1 - v:=sub_nonneg.mpr hv.2
  have hs: (w - (w - b) *v) ^2 - b^2=
      ((w - b) * (1 - v)) * (b* (1+v) +w* (1 - v)) :=by ring
  rw [←_aF (by rw [hs]; positivity),hs,
    Real.mul_rpow (mul_nonneg ha.le hd) hc.le,Real.mul_rpow ha.le hd]
  unfold _ac
  ring
theorem _iE {b w:ℝ} (hb:0<b) (hw:b<w) :
    _bL b w= ((w - b) * (w - b) ^ (-(1 / 2:ℝ)) / Real.pi) •
      ∫ v in (0:ℝ)..1,
        ((b* (1+v) +w* (1 - v)) ^ (-(1 / 2:ℝ)) *_ac v) •
          _ai (((((w - b) *v / 4) ^2:ℝ)) :ℂ) :=by
  have he:=intervalIntegral.smul_integral_comp_sub_mul (a:= (0:ℝ)) (b:=1)
    (fun u:ℝ=> (Real.sqrt (u^2 - b^2))⁻¹ • _ai (((w - u) ^2 / 16:ℝ) :ℂ)) (w - b) w
  simp only [mul_zero,sub_zero,mul_one,sub_sub_cancel] at he
  unfold _bL
  rw [←he, ←intervalIntegral.integral_smul]
  have hi: (∫ v in (0:ℝ)..1, (w - b) •
      ((Real.sqrt ((w - (w - b) *v) ^2 - b^2))⁻¹ • _ai ((((w - b) *v) ^2 / 16:ℝ) :ℂ))) =
      ((w - b) * (w - b) ^ (-(1 / 2:ℝ))) •
        ∫ v in (0:ℝ)..1,
          ((b* (1+v) +w* (1 - v)) ^ (-(1 / 2:ℝ)) *_ac v) •
            _ai (((((w - b) *v / 4) ^2:ℝ)) :ℂ) :=by
    rw [←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (by norm_num: (0:ℝ) ≤1)] at hv
    dsimp only
    rw [smul_smul,_iH hb hw hv,smul_smul]
    rw [show ((((w - b) *v) ^2 / 16:ℝ) :ℂ) = (((((w - b) *v / 4) ^2:ℝ)) :ℂ) by congr 1; ring]
  rw [hi,smul_smul]
  congr 1
  ring
theorem _fV {b w:ℝ} (hb:0<b) (hw:b<w) :
    _au b (w:ℂ) =Complex.I*_bL b w:=by
  rw [_iE hb hw]
  unfold _au
  rw [←Complex.ofReal_sub,_cI (by linarith:b - w<0),
    show -(b - w) =w - b by ring]
  have he: (∫ v in (0:ℝ)..1,_al b (w:ℂ) v* (_ac v:ℂ)) =
      ∫ v in (0:ℝ)..1,
        ((b* (1+v) +w* (1 - v)) ^ (-(1 / 2:ℝ)) *_ac v) •
          _ai (((((w - b) *v / 4) ^2:ℝ)) :ℂ) :=by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (by norm_num: (0:ℝ) ≤1)] at hv
    have hbase:_av b (w:ℂ) v= ((b* (1+v) +w* (1 - v) :ℝ) :ℂ) :=by
      unfold _av
      push_cast
      rfl
    have hpos:0<b* (1+v) +w* (1 - v) :=by
      nlinarith [mul_nonneg (sub_pos.mpr hw).le (sub_nonneg.mpr hv.2)]
    dsimp only
    unfold _al _am
    have hp: (((w:ℂ) - b) * (v:ℂ) / 4) ^2= (((((w - b) *v / 4) ^2:ℝ)) :ℂ) :=by push_cast; rfl
    rw [hp,hbase,_aV hpos.le,Complex.real_smul]
    push_cast
    ring
  rw [he,Complex.real_smul]
  push_cast
  ring
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _gs {b w:ℝ} (hb:0<b) (hw:b+4<w) :
    IntervalIntegrable (fun v=>_al b (w:ℂ) v* (_ac v:ℂ)) volume 0 1:=by
  have hA:1<_ab b (w:ℂ) :=by
    rw [_cx (by linarith)]
    linarith
  exact _ln hA (_gk hb hw).1
    (_gt hb hw).1
theorem _lL {b w:ℝ} (hb:0<b) (hw:b+4<w) :
    Tendsto (fun z:ℂ=> ∫ v in (0:ℝ)..1,_al b z v* (_ac v:ℂ))
      (𝓝[{z:ℂ | z.im<0}] (w:ℂ))
      (𝓝 (∫ v in (0:ℝ)..1,_al b (w:ℂ) v* (_ac v:ℂ))) :=by
  have hA:1<_ab b (w:ℂ) :=by
    rw [_cx (by linarith)]
    linarith
  have h:= (_gk hb hw).2.add (_gt hb hw).2
  rw [←_gh hA (_gs hb hw)] at h
  apply h.congr'
  obtain ⟨δ,hδ,M,hnear⟩ :=_ev hw
  filter_upwards [hnear] with z hz
  exact (_gh (by linarith [hz.2.1])
    (_cB hb (Or.inl hz.2.2.2))).symm
theorem _lC {b w:ℝ} (hw:b<w) :
    Tendsto (fun z:ℂ=> ((b:ℂ) - z) * (((b:ℂ) - z) ^ (-(1 / 2:ℂ))) / (Real.pi:ℂ))
      (𝓝[{z:ℂ | z.im<0}] (w:ℂ))
      (𝓝 (((b:ℂ) - (w:ℂ)) * (((b:ℂ) - (w:ℂ)) ^ (-(1 / 2:ℂ))) / (Real.pi:ℂ))) :=by
  have hbase:Tendsto (fun z:ℂ=> (b:ℂ) - z)
      (𝓝[{z:ℂ | z.im<0}] (w:ℂ))
      (𝓝[{z:ℂ | 0≤z.im}] ((b - w:ℝ) :ℂ)) :=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_sub] using
        (show ContinuousAt (fun z:ℂ=> (b:ℂ) - z) (w:ℂ) by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using (neg_pos.mpr hz).le
  have hp:= (_dz (by linarith:b - w≠0) (-(1 / 2:ℂ))).tendsto.comp hbase
  have hbse:= (show ContinuousAt (fun z:ℂ=> (b:ℂ) - z) (w:ℂ) by fun_prop).tendsto.mono_left
    (nhdsWithin_le_nhds (s:= {z:ℂ | z.im<0}))
  simpa only [Complex.ofReal_sub,Function.comp_def] using (hbse.mul hp).div_const (Real.pi:ℂ)
theorem _kN {b w:ℝ} (hb:0<b) (hw:b+4<w) :
    Tendsto (_au b) (𝓝[{z:ℂ | z.im<0}] (w:ℂ))
      (𝓝 (_au b (w:ℂ))) :=by
  unfold _au
  exact (_lC (by linarith:b<w)).mul
    (_lL hb hw)
theorem _fU {b w:ℝ} (hb:0<b) (hw:b<w)
    (hne:w≠b+4) :
    Tendsto (_au b) (𝓝[{z:ℂ | z.im<0}] (w:ℂ))
      (𝓝 (_au b (w:ℂ))) :=by
  rcases lt_or_gt_of_ne hne with h | h
  · exact _kO hb hw h
  · exact _kN hb h
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
theorem _kk {m:ℝ} (hm:m≤1) :
    _ai m= (_aa m:ℂ) :=by
  unfold _ai _aa
  rw [←intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro θ _
  have hp:0≤1 - m*Real.sin θ^2:=by
    nlinarith [sq_nonneg (Real.cos θ),Real.sin_sq_add_cos_sq θ,
      mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (Real.sin θ))]
  dsimp only
  rw [Complex.ofReal_cpow hp]
  push_cast
  norm_num
theorem _kn (m:ℝ) :
    (_ai m).re=_ba m:=by
  unfold _ba
  split_ifs with h
  · rw [_kk h,Complex.ofReal_re]
  · exact _en (lt_of_not_ge h)
theorem _lK {b w v:ℝ} (hb:0<b) (hw:b<w)
    (hv:v ∈ Icc 0 1) :
    _al b (w:ℂ) v* (_ac v:ℂ) =
      ((b* (1+v) +w* (1 - v)) ^ (-(1 / 2:ℝ)) *_ac v) •
        _ai (((((w - b) *v / 4) ^2:ℝ)) :ℂ) :=by
  have hbase:_av b (w:ℂ) v= ((b* (1+v) +w* (1 - v) :ℝ) :ℂ) :=by
    unfold _av
    push_cast
    rfl
  have hpos:0<b* (1+v) +w* (1 - v) :=by
    nlinarith [mul_nonneg (sub_pos.mpr hw).le (sub_nonneg.mpr hv.2)]
  unfold _al _am
  have hp: (((w:ℂ) - b) * (v:ℂ) / 4) ^2= (((((w - b) *v / 4) ^2:ℝ)) :ℂ) :=by push_cast; rfl
  rw [hp,hbase,_aV hpos.le,Complex.real_smul]
  push_cast
  ring
theorem _lJ {b w:ℝ} (hb:0<b) (hw:b<w)
    (hne:w≠b+4) :
    IntervalIntegrable (fun v=>_al b (w:ℂ) v* (_ac v:ℂ)) volume 0 1:=by
  rcases lt_or_gt_of_ne hne with h | h
  · have hdisk: (w:ℂ) ∈ _cg b:=by
      constructor
      · simp only [Complex.ofReal_re]; linarith
      · rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hw)]
        linarith
    have hcont:ContinuousOn (_al b (w:ℂ)) (Icc 0 1) :=
      (_dy hb).comp (f:=fun v:ℝ=> ((w:ℂ),v))
        (by fun_prop) (fun _ hv=> ⟨hdisk,hv⟩)
    have hi:IntervalIntegrable (fun v=> (_ac v:ℂ)) volume 0 1:=
      ⟨_aQ.1.ofReal,_aQ.2.ofReal⟩
    exact IntervalIntegrable.continuousOn_mul hi
      (by simpa only [uIcc_of_le (by norm_num: (0:ℝ) ≤1)] using hcont)
  · exact _gs hb h
theorem _iF {b w:ℝ} (hb:0<b) (hw:b<w)
    (hne:w≠b+4) :
    (_bL b w).re=Real.pi^2*_bx b w:=by
  let J:ℝ→ℂ:=fun v=>
    ((b* (1+v) +w* (1 - v)) ^ (-(1 / 2:ℝ)) *_ac v) •
      _ai (((((w - b) *v / 4) ^2:ℝ)) :ℂ)
  have hi:IntervalIntegrable J volume 0 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)]
    have h:= (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ) ≤1)).mp
      (_lJ hb hw hne)
    apply (integrableOn_congr_fun _ measurableSet_Ioo).mp h
    intro v hv
    exact _lK hb hw ⟨hv.1.le,hv.2.le⟩
  have hre: (∫ v in (0:ℝ)..1,J v).re= ∫ v in (0:ℝ)..1,
      ((b* (1+v) +w* (1 - v)) ^ (-(1 / 2:ℝ)) *_ac v) *
        _ba (((w - b) *v / 4) ^2) :=by
    rw [intervalIntegral.integral_of_le (by norm_num: (0:ℝ) ≤1),
      intervalIntegral.integral_of_le (by norm_num: (0:ℝ) ≤1)]
    change RCLike.re (∫ v in Ioc (0:ℝ) 1,J v) =_
    rw [←integral_re hi.1]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v _
    change (J v).re=_
    simp only [J,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,_kn]
  rw [_iE hb hw]
  change (((w - b) * (w - b) ^ (-(1 / 2:ℝ)) / Real.pi) • ∫ v in (0:ℝ)..1,J v).re=_
  rw [Complex.smul_re,hre]
  have he:=intervalIntegral.smul_integral_comp_sub_mul (a:= (0:ℝ)) (b:=1)
    (fun u:ℝ=>_ba ((w - u) ^2 / 16) / Real.sqrt (u^2 - b^2)) (w - b) w
  simp only [mul_zero,sub_zero,mul_one,sub_sub_cancel,smul_eq_mul] at he
  unfold _bx
  rw [←he, ←intervalIntegral.integral_const_mul]
  have hj: (∫ v in (0:ℝ)..1, (w - b) *
      (_ba (((w - b) *v) ^2 / 16) / Real.sqrt ((w - (w - b) *v) ^2 - b^2))) =
      ((w - b) * (w - b) ^ (-(1 / 2:ℝ))) * ∫ v in (0:ℝ)..1,
        ((b* (1+v) +w* (1 - v)) ^ (-(1 / 2:ℝ)) *_ac v) *
          _ba (((w - b) *v / 4) ^2) :=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (by norm_num: (0:ℝ) ≤1)] at hv
    dsimp only
    rw [div_eq_mul_inv,show (w - b) * (_ba (((w - b) *v) ^2 / 16) *
        (Real.sqrt ((w - (w - b) *v) ^2 - b^2))⁻¹) =
        ((w - b) * (Real.sqrt ((w - (w - b) *v) ^2 - b^2))⁻¹) *
          _ba (((w - b) *v) ^2 / 16) by ring,
      _iH hb hw hv]
    rw [show (((w - b) *v) ^2 / 16) = (((w - b) *v / 4) ^2) by ring]
    ring
  rw [hj]
  simp only [smul_eq_mul]
  field_simp
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _fP {b w:ℝ} (hb:0<b) (hw:b<w)
    (hne:w≠b+4) :
    Tendsto (_at b) (𝓝[{z:ℂ | z.im<0}] (w:ℂ))
      (𝓝 ((_aL b w:ℂ) +_bL b w / ((Real.pi^2:ℝ) :ℂ))) :=by
  have hc:=_fU hb hw hne
  rw [_fV hb hw] at hc
  have h:= (_lf hb.le hw).sub
    ((hc.const_mul Complex.I).div_const ((Real.pi^2:ℝ) :ℂ))
  have he: (_aL b w:ℂ) - Complex.I* (Complex.I*_bL b w) /
      ((Real.pi^2:ℝ) :ℂ) =
      (_aL b w:ℂ) +_bL b w / ((Real.pi^2:ℝ) :ℂ) :=by
    rw [←mul_assoc,Complex.I_mul_I]
    ring
  rw [he] at h
  unfold _at
  exact h
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
def _ak (α s:ℝ) :ℝ:=
  if 0<s∧s≠α then
    let b:=2*Real.sqrt α
    let w:=_an α s
    if α<s then _ah b w / Real.sqrt s
    else (2*_aL b w - _ah b w+
      2*_bx b w) / Real.sqrt s
  else 0
theorem _cm {α:ℝ} (hα:0≤α) (s:ℝ) :
    0≤_ak α s:=by
  unfold _ak
  split_ifs with hs hαs
  · exact div_nonneg (_bw _ _) (Real.sqrt_nonneg _)
  · have hw:=_cP hα hs.1 hs.2
    have hh:=_fn (show 0≤2*Real.sqrt α by positivity) hw
    have hT:=_kR (2*Real.sqrt α) (_an α s)
    have hJ:=_kw hw.le
    exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
  · exact le_rfl
theorem _dY {α s:ℝ} (hα:0<α) (hα1:α≤1)
    (hs:s ∉ Icc 0 64) :_ak α s=0:=by
  by_cases hp:0<s
  · have hlarge:64<s:=by
      by_contra hn
      exact hs ⟨hp.le,le_of_not_gt hn⟩
    have hαs:α<s:=by linarith
    have hw:=_fh hα hα1 hlarge
    have hwpos:0<_an α s:=by have:=Real.sqrt_nonneg α; linarith
    rw [_ak,if_pos ⟨hp,ne_of_gt hαs⟩]
    dsimp only
    rw [if_pos hαs]
    rw [_iV (by positivity)
      (by rw [abs_of_pos hwpos]; exact hw.le),zero_div]
  · simp [_ak,hp]
theorem _oy {α x:ℝ} (hα:0<α) (hx:0<x) (hαx:α<x) :
    Tendsto (fun s:ℂ=> (_af α s).im)
      (𝓝[{s:ℂ | 0<s.im}] (x:ℂ)) (𝓝 (-Real.pi*_ak α x)) :=by
  have hl:=_oS hα hx hαx
  have hn:= (_bF hx).eventually (Ioi_mem_nhds hαx)
  have he: (fun s:ℂ=> (_aB α s).im) =ᶠ[𝓝[{s:ℂ | 0<s.im}] (x:ℂ)]
      (fun s=> (_af α s).im) :=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hn] with s hs hsn
    rw [_eZ α hs hsn]
  have hv:=hl.congr' he
  convert hv using 1
  congr 1
  rw [_ak,if_pos ⟨hx,ne_of_gt hαx⟩]
  dsimp only
  rw [if_pos hαx]
  ring
theorem _lN {α x:ℝ} (hα:0<α) (hx:0<x)
    (hxα:x<α) (hne:_an α x≠2*Real.sqrt α+4) :
    Tendsto (fun s:ℂ=> (2*Real.pi*Complex.I*
      _at (2*Real.sqrt α) (_ag α s) / Complex.sqrt s).im)
      (𝓝[{s:ℂ | 0<s.im}] (x:ℂ))
      (𝓝 (2*Real.pi*(_aL (2*Real.sqrt α) (_an α x) +
        _bx (2*Real.sqrt α) (_an α x))/Real.sqrt x)) :=by
  have hb:0<2*Real.sqrt α:=by positivity
  have hw:=_cP hα.le hx (ne_of_lt hxα)
  have hH:= (_fP hb hw hne).comp (_dX hx hxα)
  have hq:Tendsto Complex.sqrt (𝓝[{s:ℂ | 0<s.im}] (x:ℂ)) (𝓝 (Real.sqrt x:ℂ)) :=by
    simpa only [_bR hx.le] using
      (Complex.differentiableAt_sqrt (z:= (x:ℂ)) (Or.inl hx)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hqn: (Real.sqrt x:ℂ) ≠0:=Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hx))
  have hl:=Complex.continuous_im.continuousAt.tendsto.comp
    ((hH.const_mul (2*Real.pi*Complex.I)).div hq hqn)
  have hB: ((_aL (2*Real.sqrt α) (_an α x) :ℂ) +
      _bL (2*Real.sqrt α) (_an α x) / ((Real.pi^2:ℝ) :ℂ)).re=
      _aL (2*Real.sqrt α) (_an α x) +
        _bx (2*Real.sqrt α) (_an α x) :=by
    rw [Complex.add_re,Complex.ofReal_re,div_eq_mul_inv, ←Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [_iF hb hw hne]
    field_simp
  convert hl using 1
  · funext s
    rfl
  · congr 1
    symm
    rw [div_eq_mul_inv, ←Complex.ofReal_inv]
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,Complex.im_ofNat,Complex.re_ofNat,zero_mul,mul_zero,
      add_zero,zero_add,sub_zero,mul_one,hB]
    ring
theorem _ox {α x:ℝ} (hα:0<α) (hx:0<x)
    (hxα:x<α) (hne:_an α x≠2*Real.sqrt α+4) :
    Tendsto (fun s:ℂ=> (_af α s).im)
      (𝓝[{s:ℂ | 0<s.im}] (x:ℂ)) (𝓝 (-Real.pi*_ak α x)) :=by
  have hl:= (_oR hα hx hxα).sub
    (_lN hα hx hxα hne)
  have hn:= (_bF hx).eventually (Iio_mem_nhds hxα)
  have he: (fun s:ℂ=> (_aB α s).im - (2*Real.pi*Complex.I*
      _at (2*Real.sqrt α) (_ag α s) / Complex.sqrt s).im) =ᶠ[
      𝓝[{s:ℂ | 0<s.im}] (x:ℂ)] (fun s=> (_af α s).im) :=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hn] with s hs hsn
    rw [_bY α hs,_dZ hs hsn,sub_div,Complex.sub_im]
    rfl
  have hv:=hl.congr' he
  convert hv using 1
  congr 1
  rw [_ak,if_pos ⟨hx,ne_of_lt hxα⟩]
  dsimp only
  rw [if_neg (not_lt.mpr hxα.le)]
  ring
end AperyMoments
end
noncomputable section
namespace AperyMoments
theorem _fq {s:ℂ} (hs:0<s.im) :
    2*(Complex.sqrt s).re*(Complex.sqrt s).im=s.im:=by
  have hp:=_bf hs
  have hr: (Complex.sqrt s).re^2= (‖s‖+s.re)/2:=by
    have he: (Complex.sqrt s).re=Real.sqrt ((‖s‖+s.re)/2) :=Complex.cpow_inv_two_re s
    rw [he,Real.sq_sqrt]
    linarith [Complex.abs_re_le_norm s,neg_le_abs s.re]
  have hi: (Complex.sqrt s).im^2= (‖s‖-s.re)/2:=by
    have he: (Complex.sqrt s).im=Real.sqrt ((‖s‖-s.re)/2) :=Complex.cpow_inv_two_im_eq_sqrt hs.le
    rw [he,Real.sq_sqrt]
    linarith [Complex.re_le_norm s]
  have hn: ‖s‖^2=s.re^2+s.im^2:=by rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  have he: (2*(Complex.sqrt s).re*(Complex.sqrt s).im)^2=s.im^2:=by
    rw [mul_pow,mul_pow,hr,hi]
    nlinarith
  nlinarith [mul_pos hp.1 hp.2.1]
theorem _pP {α:ℝ} (hα:0≤α) {s:ℂ}
    (hs:0<s.im) (hre:0≤s.re) :Real.sqrt α≤ (_ag α s).re:=by
  have hp:=_bf hs
  have hq:0< ‖Complex.sqrt s‖ := (lt_of_lt_of_le hp.1 (Complex.re_le_norm _))
  have hn:=_cb hs
  have hr: (Complex.sqrt s).re^2= (‖s‖+s.re)/2:=by
    have he: (Complex.sqrt s).re=Real.sqrt ((‖s‖+s.re)/2) :=Complex.cpow_inv_two_re s
    rw [he,Real.sq_sqrt]
    positivity
  have hqr: ‖Complex.sqrt s‖/2≤ (Complex.sqrt s).re:=by nlinarith
  have hs0:0< ‖s‖ :=by nlinarith
  have ha:=Real.sqrt_nonneg α
  have ha2:=Real.sq_sqrt hα
  have hsum:2*‖Complex.sqrt s‖*Real.sqrt α≤ ‖s‖+α:=by
    nlinarith [sq_nonneg (‖Complex.sqrt s‖-Real.sqrt α)]
  have hm:=mul_le_mul_of_nonneg_right hqr (show 0≤ ‖s‖+α by positivity)
  have hm':=mul_le_mul_of_nonneg_left hsum (show 0≤ ‖Complex.sqrt s‖/2 by positivity)
  rw [_fg hs]
  have he: (Complex.sqrt s).re*(1+α/‖s‖) =
      ((Complex.sqrt s).re*(‖s‖+α))/‖s‖ :=by field_simp
  rw [he,le_div_iff₀ hs0]
  nlinarith
def _aH (α y:ℝ) :ℝ:=Real.sqrt (α^2-y^2)
theorem _hb {α y:ℝ} (hα:0<α) (hy:0≤y) (hyα:y≤α/2) :
    α/2≤_aH α y∧_aH α y≤α∧
      (_aH α y)^2+y^2=α^2:=by
  have hbase:0≤α^2-y^2:=by nlinarith
  have hs:=Real.sq_sqrt hbase
  have hn:=Real.sqrt_nonneg (α^2-y^2)
  unfold _aH
  constructor
  · nlinarith
  constructor<;>nlinarith
theorem _ni {α y t a:ℝ} (_hα:0<α)
    (ha:a^2+y^2=α^2) :
    (‖(t:ℂ)+y*Complex.I‖-α)*(‖(t:ℂ)+y*Complex.I‖+α) = (t-a)*(t+a) :=by
  have hn: ‖(t:ℂ)+y*Complex.I‖^2=t^2+y^2:=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp
    ring
  nlinarith
theorem _pJ {α y t a:ℝ} (hα:0<α) (hy:0<y)
    (ht:0≤t) (ha:0≤a) (ha2:a^2+y^2=α^2) :
    |(_ag α ((t:ℂ)+y*Complex.I)).im| =
      y*|t-a| *(t+a)/(2*(Complex.sqrt ((t:ℂ)+y*Complex.I)).re*
        ‖(t:ℂ)+y*Complex.I‖*(‖(t:ℂ)+y*Complex.I‖+α)) :=by
  let s:ℂ:= (t:ℂ)+y*Complex.I
  have hs:0<s.im:=by simpa [s] using hy
  have hp:=_bf hs
  have hqr:0< (Complex.sqrt s).re:=hp.1
  have hn:0< ‖s‖ := (lt_of_lt_of_le hs (Complex.im_le_norm s))
  have hnp:0< ‖s‖+α:=by positivity
  have hprod:=_fq hs
  have hdelta: |‖s‖-α| *(‖s‖+α) = |t-a| *(t+a) :=by
    have hh:=congrArg abs (_ni (t:=t) hα ha2)
    change |(‖s‖-α)*(‖s‖+α)| = |(t-a)*(t+a)| at hh
    simpa only [abs_mul,abs_of_pos hnp,abs_of_nonneg (add_nonneg ht ha)] using hh
  have hqi: (Complex.sqrt s).im=y/(2*(Complex.sqrt s).re) :=by
    apply (eq_div_iff (by positivity:2*(Complex.sqrt s).re≠0)).mpr
    have he:s.im=y:=by simp [s]
    rw [he] at hprod
    nlinarith
  change |(_ag α s).im| =_
  rw [_dV hs,abs_mul,abs_of_pos hp.2.1,hqi]
  have he:1-α/‖s‖ = (‖s‖-α)/‖s‖ :=by field_simp
  rw [he,abs_div,abs_of_pos hn]
  change y/(2*(Complex.sqrt s).re)*(|‖s‖-α|/‖s‖) =
    y*|t-a| *(t+a)/(2*(Complex.sqrt s).re*‖s‖*(‖s‖+α))
  apply (eq_div_iff (by positivity:2*(Complex.sqrt s).re*‖s‖*(‖s‖+α) ≠0)).mpr
  field_simp [hqr.ne',hn.ne']
  nlinarith [congrArg (fun r:ℝ=>y*r) hdelta]
def _cH (α δ N:ℝ) :ℝ:=
  δ/(2*Real.sqrt N*N*(N+α))
theorem _mT {α δ N:ℝ} (hα:0<α) (hδ:0<δ) (hN:0<N) :
    0<_cH α δ N:=by
  unfold _cH
  positivity
theorem _pK {α δ N y t a:ℝ}
    (hα:0<α) (hδ:0<δ) (hN:0<N) (hy:0<y)
    (ht:δ≤t) (ha:0≤a) (ha2:a^2+y^2=α^2)
    (hbound: ‖(t:ℂ)+y*Complex.I‖ ≤N) :
    _cH α δ N*y*|t-a| ≤ |(_ag α ((t:ℂ)+y*Complex.I)).im| :=by
  let s:ℂ:= (t:ℂ)+y*Complex.I
  have hs:0<s.im:=by simpa [s] using hy
  have hqr:= (_bf hs).1
  have hn:0< ‖s‖ :=hs.trans_le (Complex.im_le_norm s)
  have hq: (Complex.sqrt s).re≤Real.sqrt N:=by
    have hsq:=_cb hs
    have hr:=Complex.re_le_norm (Complex.sqrt s)
    have hroot:=Real.sq_sqrt hN.le
    have hp:=Real.sqrt_nonneg N
    nlinarith [norm_nonneg (Complex.sqrt s)]
  have hden:2*(Complex.sqrt s).re*‖s‖*(‖s‖+α) ≤2*Real.sqrt N*N*(N+α) :=by
    gcongr
  have hden0:0<2*(Complex.sqrt s).re*‖s‖*(‖s‖+α) :=by positivity
  rw [_pJ hα hy (hδ.le.trans ht) ha ha2]
  change _cH α δ N*y*|t-a| ≤
    y*|t-a| *(t+a)/(2*(Complex.sqrt s).re*‖s‖*(‖s‖+α))
  calc
    _=y*|t-a| *δ/(2*Real.sqrt N*N*(N+α)) :=by unfold _cH; ring
    _≤y*|t-a| *(t+a)/(2*Real.sqrt N*N*(N+α)) :=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith:δ≤t+a) (by positivity)
    _≤_:=div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hy.le (abs_nonneg _)) (add_nonneg (hδ.le.trans ht) ha)) hden0 hden
theorem _pN {α δ N:ℝ} (hα:0≤α) (hδ:0<δ) {s:ℂ}
    (hs:0<s.im) (hl:δ≤ ‖s‖) (hu: ‖s‖ ≤N) :
    ‖_ag α s‖ ≤Real.sqrt N+α/Real.sqrt δ:=by
  have hq:=_cb hs
  have hN:0<N:=hδ.trans_le (hl.trans hu)
  have hlow:Real.sqrt δ≤ ‖Complex.sqrt s‖ :=by
    have hp:=Real.sqrt_nonneg δ
    have hn:=norm_nonneg (Complex.sqrt s)
    nlinarith [Real.sq_sqrt hδ.le]
  have hhigh: ‖Complex.sqrt s‖ ≤Real.sqrt N:=by
    have hp:=Real.sqrt_nonneg N
    have hn:=norm_nonneg (Complex.sqrt s)
    nlinarith [Real.sq_sqrt hN.le]
  unfold _ag
  calc
    _≤ ‖Complex.sqrt s‖+‖(α:ℂ)/Complex.sqrt s‖ :=norm_add_le _ _
    _= ‖Complex.sqrt s‖+α/‖Complex.sqrt s‖ :=by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hα]
    _≤_:=add_le_add hhigh (div_le_div_of_nonneg_left hα (Real.sqrt_pos.mpr hδ) hlow)
theorem _rc {δ:ℝ} (hδ:0<δ) {s:ℂ}
    (hs:0<s.im) (hre:0≤s.re) (hl:δ≤ ‖s‖) :
    Real.sqrt δ/2≤ (Complex.sqrt s).re:=by
  have hp:= (_bf hs).1
  have hr: (Complex.sqrt s).re^2= (‖s‖+s.re)/2:=by
    have he: (Complex.sqrt s).re=Real.sqrt ((‖s‖+s.re)/2) :=Complex.cpow_inv_two_re s
    rw [he,Real.sq_sqrt]
    positivity
  have hn:=Real.sqrt_nonneg δ
  nlinarith [Real.sq_sqrt hδ.le]
theorem _ra {δ:ℝ} (hδ:0<δ) {s:ℂ}
    (hs:0<s.im) (hre:0≤s.re) (hl:δ≤ ‖s‖) :
    |(Complex.sqrt s).im| ≤s.im/Real.sqrt δ:=by
  have hp:=_bf hs
  rw [abs_of_pos hp.2.1,le_div_iff₀ (Real.sqrt_pos.mpr hδ)]
  have hr:=_rc hδ hs hre hl
  have he:=_fq hs
  nlinarith [mul_le_mul_of_nonneg_right hr hp.2.1.le]
theorem _rb {δ:ℝ} (hδ:0<δ) {s:ℂ}
    (hs:0<s.im) (hl:δ≤ ‖s‖) :Real.sqrt δ≤ ‖Complex.sqrt s‖ :=by
  have hn:=norm_nonneg (Complex.sqrt s)
  have hr:=Real.sqrt_nonneg δ
  nlinarith [Real.sq_sqrt hδ.le,_cb hs]
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter
open scoped Topology
theorem _oT {α x:ℝ} (_hα:0≤α)
    (hx:0<x) (hne:x≠α) :
    Tendsto (fun s:ℂ=>(s.im:ℂ)*_aB α s)
      (𝓝[{s:ℂ | 0<s.im}] (x:ℂ)) (𝓝 0) :=by
  have hv:= (_hj
    (_be (2*Real.sqrt α))
    (_bn (by positivity)) (_an α x)).comp
      (_ix hx hne)
  have hq:Tendsto Complex.sqrt (𝓝[{s:ℂ | 0<s.im}] (x:ℂ))
      (𝓝 (Real.sqrt x:ℂ)) :=by
    simpa only [_bR hx.le] using
      (Complex.differentiableAt_sqrt (z:= (x:ℂ)) (Or.inl hx)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  have hqr:=Complex.continuous_re.continuousAt.tendsto.comp hq
  have hn:= (_bF hx).mono_left
    (nhdsWithin_le_nhds (s:= {s:ℂ | 0<s.im}))
  have hd:Tendsto (fun s:ℂ=>1-α/‖s‖) (𝓝[{s:ℂ | 0<s.im}] (x:ℂ))
      (𝓝 (1-α/x)) :=tendsto_const_nhds.sub (tendsto_const_nhds.div hn (ne_of_gt hx))
  have hd0:1-α/x≠0:=by
    intro he
    apply hne
    have hh:= (eq_div_iff (ne_of_gt hx)).mp (sub_eq_zero.mp he)
    linarith
  have hdc:Tendsto (fun s:ℂ=>((1-α/‖s‖:ℝ):ℂ))
      (𝓝[{s:ℂ | 0<s.im}] (x:ℂ)) (𝓝 ((1-α/x:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hd
  have hqrc:=Complex.continuous_ofReal.continuousAt.tendsto.comp hqr
  have hl:= (((hqrc.const_mul 2).div hdc (Complex.ofReal_ne_zero.mpr hd0)).mul hv).div hq
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hx)))
  simp only [mul_zero,zero_div] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin,hd.eventually (eventually_ne_nhds hd0)] with s hs hds
  change (2*((Complex.sqrt s).re:ℂ)/((1-α/‖s‖:ℝ):ℂ)*
      (((_ag α s).im:ℂ)*_ap (2*Real.sqrt α) (_ag α s)))/
      Complex.sqrt s=(s.im:ℂ)*_aB α s
  rw [_dV hs]
  have hp:=_fq hs
  have hpc: (2:ℂ)*((Complex.sqrt s).re:ℂ)*((Complex.sqrt s).im:ℂ)=(s.im:ℂ) :=by exact_mod_cast hp
  unfold _aB
  rw [Complex.ofReal_mul]
  have hdC: ((1-α/‖s‖:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr hds
  calc
    _= ((2*((Complex.sqrt s).re:ℂ)*((Complex.sqrt s).im:ℂ))*
        _ap (2*Real.sqrt α) (_ag α s)/Complex.sqrt s)*
        (((1-α/‖s‖:ℝ):ℂ)/((1-α/‖s‖:ℝ):ℂ)) :=by ring
    _=_:=by rw [div_self hdC,mul_one,hpc]; ring
theorem _oz {α x:ℝ} (hα:0<α)
    (hx:0<x) (hne:x≠α) (hcut:_an α x≠2*Real.sqrt α+4) :
    Tendsto (fun s:ℂ=>(s.im:ℂ)*_af α s)
      (𝓝[{s:ℂ | 0<s.im}] (x:ℂ)) (𝓝 0) :=by
  have ho:=_oT hα.le hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hw:=_cP hα.le hx hne
    have hH:= (_fP (by positivity:0<2*Real.sqrt α) hw hcut).comp
      (_dX hx hlt)
    have hq:Tendsto Complex.sqrt (𝓝[{s:ℂ | 0<s.im}] (x:ℂ))
        (𝓝 (Real.sqrt x:ℂ)) :=by
      simpa only [_bR hx.le] using
        (Complex.differentiableAt_sqrt (z:= (x:ℂ)) (Or.inl hx)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
    have hi:Tendsto (fun s:ℂ=>(s.im:ℂ)) (𝓝[{s:ℂ | 0<s.im}] (x:ℂ)) (𝓝 0) :=by
      have hi:= (Complex.continuous_ofReal.comp Complex.continuous_im).tendsto (x:ℂ)
      have hi':=hi.mono_left (nhdsWithin_le_nhds (s:= {s:ℂ | 0<s.im}))
      change Tendsto (fun s:ℂ=>(s.im:ℂ)) _ (𝓝 (0:ℂ)) at hi'
      exact hi'
    have hc:=hi.mul ((hH.const_mul (2*Real.pi*I)).div hq
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hx))))
    simp only [zero_mul] at hc
    have hl:=ho.sub hc
    simp only [sub_zero] at hl
    apply hl.congr'
    have hn:= (_bF hx).eventually (Iio_mem_nhds hlt)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hn] with s hs hsn
    rw [_bY α hs,_dZ hs hsn]
    simp only [_aB,sub_div,mul_sub,Function.comp_def,Pi.div_apply]
  · apply ho.congr'
    have hn:= (_bF hx).eventually (Ioi_mem_nhds hgt)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hn] with s hs hsn
    rw [_eZ α hs hsn]
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter Polynomial
open scoped Topology
namespace AperyMoments
theorem _pZ (α B:ℝ) :
    Set.Finite {x:ℝ | 0<x∧_an α x=B} :=by
  let p:Polynomial ℝ:=X^2+C (2*α-B^2)*X+C (α^2)
  have hp:p≠0:=by
    intro he
    have hc:=congrArg (fun q:Polynomial ℝ=>q.coeff 2) he
    simp only [p,Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_mul_X,Polynomial.coeff_C] at hc
    norm_num at hc
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro x hx
  have hs:0<Real.sqrt x:=Real.sqrt_pos.mpr hx.1
  have he:B*Real.sqrt x=x+α:=by
    rw [←hx.2,_an,add_mul,div_mul_cancel₀ _ (ne_of_gt hs), ←pow_two,
      Real.sq_sqrt hx.1.le]
  have hsq:=congrArg (fun t:ℝ=>t^2) he
  rw [mul_pow,Real.sq_sqrt hx.1.le] at hsq
  change p.eval x=0
  simp only [p,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_C]
  nlinarith
def _bz (α:ℝ) :Set ℝ:=
  {0,α} ∪ {x:ℝ | 0<x∧_an α x=2*Real.sqrt α+4}
theorem _eL (α:ℝ) : (_bz α).Finite:=
  (Set.toFinite {0,α}).union (_pZ α (2*Real.sqrt α+4))
theorem _ib {α x:ℝ} (hα:0<α) (hx:0<x)
    (he:x ∉ _bz α) :
    Tendsto (fun s:ℂ=> (_af α s).im)
      (𝓝[{s:ℂ | 0<s.im}] (x:ℂ)) (𝓝 (-Real.pi*_ak α x)) :=by
  have hne:x≠α:=by
    intro heq
    exact he (Or.inl (by simp [heq]))
  have hn:_an α x≠2*Real.sqrt α+4:=by
    intro heq
    exact he (Or.inr ⟨hx,heq⟩)
  rcases lt_or_gt_of_ne hne with h | h
  · exact _ox hα hx h hn
  · exact _oy hα hx h
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter
open scoped Topology
theorem _im {ι:Type*} {l:Filter ι}
    {A:ι→ℂ} {t c:ι→ℝ} {x L:ℝ} {z:ℂ} (hz:0<z.im)
    (ht:Tendsto t l (𝓝 x)) (hc:Tendsto c l (𝓝 0))
    (hi:Tendsto (fun i=>(A i).im) l (𝓝 L))
    (hv:Tendsto (fun i=>(c i:ℂ)*A i) l (𝓝 0)) :
    Tendsto (fun i=>_bC (A i) z (t i) (c i)) l
      (𝓝 (2*I*(L:ℂ)/((x:ℂ)-z))) :=by
  have htc:=Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have hcc:=Complex.continuous_ofReal.continuousAt.tendsto.comp hc
  have hic:=Complex.continuous_ofReal.continuousAt.tendsto.comp hi
  have hp:= (htc.add (hcc.mul_const I)).sub_const z
  have hm:= (htc.sub (hcc.mul_const I)).sub_const z
  simp only [Complex.ofReal_zero,zero_mul,add_zero,sub_zero] at hp hm
  have hxz: (x:ℂ)-z≠0:=by
    intro h
    have hh:=congrArg Complex.im h
    simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im] at hh
    linarith
  have hvc:=Complex.continuous_conj.continuousAt.tendsto.comp hv
  simp only [map_zero] at hvc
  have hl:= ((hic.const_mul (2*I)).div hp hxz).sub
    ((hvc.const_mul (2*I)).div (hp.mul hm) (mul_ne_zero hxz hxz))
  simp only [mul_zero,zero_div,sub_zero] at hl
  apply hl.congr'
  filter_upwards [hp.eventually (eventually_ne_nhds hxz),hm.eventually (eventually_ne_nhds hxz)]
    with i hpi hmi
  rw [_il _ _ _ _ hpi hmi]
  simp only [Function.comp_def,Pi.div_apply,map_mul,Complex.conj_ofReal,mul_assoc]
theorem _in {ι:Type*} {l:Filter ι}
    {t c:ι→ℝ} {α x:ℝ} {z:ℂ} (hα:0<α) (hx:0<x)
    (he:x∉_bz α) (hz:0<z.im)
    (ht:Tendsto t l (𝓝 x)) (hc:Tendsto c l (𝓝 0)) (hcp: ∀ᶠ i in l,0<c i) :
    Tendsto (fun i=>_aO α (c i) z (t i)) l
      (𝓝 ((2*Real.pi*I)*(_ak α x:ℂ)/(z-(x:ℂ)))) :=by
  have hne:x≠α:=by intro h; exact he (Or.inl (by simp [h]))
  have hcut:_an α x≠2*Real.sqrt α+4:=by
    intro h; exact he (Or.inr ⟨hx,h⟩)
  have htc:=Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have hcc:=Complex.continuous_ofReal.continuousAt.tendsto.comp hc
  have hpath:Tendsto (fun i=>(t i:ℂ)+(c i:ℂ)*I) l
      (𝓝[{s:ℂ | 0<s.im}] (x:ℂ)) :=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Function.comp_def,Complex.ofReal_zero,zero_mul,add_zero] using htc.add (hcc.mul_const I)
    · simpa using hcp
  have hi:= (_ib hα hx he).comp hpath
  have hv:= (_oz hα hx hne hcut).comp hpath
  simp only [Function.comp_def,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add] at hv
  have hl:=_im hz ht hc hi hv
  convert hl using 1
  · rfl
  · congr 1
    push_cast
    rw [show (x:ℂ)-z= -(z-(x:ℂ)) by ring,div_neg]
    ring
end AperyMoments
end
noncomputable section
namespace AperyMoments
theorem _kr (A q:ℂ) (hq:q≠0) :
    |(A/q).im| ≤ |A.im|/‖q‖ + |q.im| *‖A‖/‖q‖^2:=by
  have hn:=norm_pos_iff.mpr hq
  rw [Complex.div_im, ←sub_div,abs_div,abs_of_pos (Complex.normSq_pos.mpr hq),Complex.normSq_eq_norm_sq]
  have hh:=abs_sub (A.im*q.re) (A.re*q.im)
  simp only [abs_mul] at hh
  have h₁:=mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm q) (abs_nonneg A.im)
  have h₂:=mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm A) (abs_nonneg q.im)
  calc
    _≤ (|A.im| *‖q‖+‖A‖*|q.im|)/‖q‖^2:=by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith
    _=_:=by field_simp
theorem _jq {A E q:ℂ} {d K H y:ℝ}
    (hd:0<d) (hq:d≤ ‖q‖) (hy:0≤y) (hy1:y≤1)
    (hK:0≤K) (hA: |A.im| ≤K) (hH:0≤H) (hE: ‖E‖ ≤H)
    (hqi: |q.im| ≤y/d) :
    |((A-E)/q).im|+y*‖(A-E)/q‖ ≤
      (K+2*H)/d+y*‖A‖*(1/d+1/d^3) :=by
  have hqp:0< ‖q‖ :=hd.trans_le hq
  have hqn:q≠0:=norm_pos_iff.mp hqp
  have hAi:=_kr A q hqn
  have hAi': |(A/q).im| ≤K/d+y*‖A‖/d^3:=by
    apply hAi.trans
    apply add_le_add
    · exact div_le_div₀ hK hA hd hq
    · have hsq:d^2≤ ‖q‖^2:=by nlinarith
      calc
        _≤ (y/d)*‖A‖/d^2:=by
          apply div_le_div₀ (mul_nonneg (div_nonneg hy hd.le) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hqi (norm_nonneg _)) (sq_pos_of_pos hd) hsq
        _=_:=by ring
  have hEn: ‖E/q‖ ≤H/d:=by
    rw [norm_div]
    exact div_le_div₀ hH hE hd hq
  have hAn: ‖A/q‖ ≤ ‖A‖/d:=by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg A) hd hq
  have hI: |((A-E)/q).im| ≤ |(A/q).im|+‖E/q‖ :=by
    rw [sub_div,Complex.sub_im]
    exact (abs_sub _ _).trans (add_le_add le_rfl (Complex.abs_im_le_norm _))
  have hN: ‖(A-E)/q‖ ≤ ‖A/q‖+‖E/q‖ :=by rw [sub_div]; exact norm_sub_le _ _
  have hh:=mul_le_mul_of_nonneg_left (hN.trans (add_le_add hAn hEn)) hy
  have he:=mul_le_mul_of_nonneg_right hy1 (div_nonneg hH hd.le)
  have hEq: (K+2*H)/d+y*‖A‖*(1/d+1/d^3) =K/d+H/d+H/d+y*(‖A‖/d)+y*‖A‖/d^3:=by ring
  rw [hEq]
  linarith
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
def _bb:ℝ:=8* (4:ℝ) ^ (1/8:ℝ) / (2*Real.pi^2)
theorem _df:0≤_bb:=by unfold _bb; positivity
theorem _nA {x:ℝ} (hx:x≠0) :
    _ad x≤_bb* |x| ^ (-(1/8:ℝ)) :=by
  by_cases hs: |x| <4
  · have hp:0< |x|/4:=by positivity
    have hK:=_cD hp
    have he:1-(|x|/4)^2=1-x^2/16:=by rw [div_pow,sq_abs]; ring
    rw [he] at hK
    have hpow: (|x|/4) ^ (-(1/8:ℝ)) = |x| ^ (-(1/8:ℝ)) * (4:ℝ) ^ (1/8:ℝ) :=by
      rw [show |x|/4= |x| * (4:ℝ)⁻¹ by ring,Real.mul_rpow (abs_nonneg _) (by norm_num),
        Real.inv_rpow (by norm_num: (0:ℝ) ≤4), ←Real.rpow_neg (by norm_num: (0:ℝ) ≤4)]
      norm_num
    rw [hpow] at hK
    rw [_ad,if_pos hs,_ay]
    apply (div_le_div_of_nonneg_right hK (by positivity:0≤2*Real.pi^2)).trans_eq
    unfold _bb
    ring
  · rw [_ad,if_neg hs]
    exact mul_nonneg _df (Real.rpow_nonneg (abs_nonneg _) _)
theorem _nw {x:ℝ} (hx:x≠0) :
    _ad x^4≤_bb^4* ‖x‖ ^ (-(1/2:ℝ)) :=by
  have h:=pow_le_pow_left₀ (_bJ x) (_nA hx) 4
  rw [mul_pow] at h
  have he: (|x| ^ (-(1/8:ℝ))) ^4= ‖x‖ ^ (-(1/2:ℝ)) :=by
    rw [←Real.rpow_natCast, ←Real.rpow_mul (abs_nonneg x),Real.norm_eq_abs]
    norm_num
  rwa [he] at h
theorem _nx:Integrable (fun x:ℝ=>_ad x^4) :=by
  have hp:= (_dR (by norm_num: (1/2:ℝ) <1)).integrableOn_isCompact
    (k:=Icc (-4:ℝ) 4) isCompact_Icc
  have hi:IntegrableOn (fun x:ℝ=>_ad x^4) (Icc (-4) 4) :=by
    apply (hp.const_mul (_bb^4)).mono' (_cJ.pow_const 4).aestronglyMeasurable
    have hn: ∀ᵐ x:ℝ ∂volume,x≠0:=by
      apply ae_iff.mpr
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (0:ℝ) :volume {(0:ℝ)} =0)
    filter_upwards [ae_restrict_of_ae hn] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤_ad x^4)]
    exact _nw hx
  have he: (fun x:ℝ=>_ad x^4) = (Icc (-4:ℝ) 4).indicator (fun x=>_ad x^4) :=by
    funext x
    by_cases hx:x ∈ Icc (-4:ℝ) 4
    · simp [hx]
    · have ha:4≤ |x| :=by
        by_contra hn
        have hh:=abs_lt.mp (lt_of_not_ge hn)
        exact hx ⟨hh.1.le,hh.2.le⟩
      simp [hx,_eN ha]
  rw [he]
  exact hi.integrable_indicator measurableSet_Icc
end AperyMoments
end
noncomputable section
namespace AperyMoments
def _bA:ℝ:=_aa ((1/2:ℝ)^2) / Real.pi^2
theorem _ht:0≤_bA:=by
  unfold _bA
  exact div_nonneg (_bm (by norm_num)).le (sq_nonneg _)
theorem _fZ {z:ℂ} (hz:z.im<0)
    (hre: -2≤z.re) (hne:z.re≠0) :
    ‖_ao z‖ ≤_bb* |z.re|^(-(1/8:ℝ)) +_bA:=by
  have hh: ‖_ao z‖ ≤
      (8*(|z.re|/4)^(-(1/8:ℝ))+2*_aa ((1/2:ℝ)^2))/(2*Real.pi^2) :=by
    rcases lt_or_gt_of_ne hne with hn | hp
    · simpa only [show (2/4:ℝ) =1/2 by norm_num] using _gb (by norm_num: (0:ℝ)<2) (by norm_num) hz hne
        (by rw [abs_of_neg hn]; linarith)
    · have hv:=_hJ
        (show 0<z.re/4 by positivity) (show 0< -z.im/4 by linarith)
      have he: ((z.re/4:ℝ) :ℂ)-Complex.I*(-z.im/4:ℝ) =z/4:=by
        apply Complex.ext<;>simp; ring
      rw [he] at hv
      unfold _ao
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity:0<2*Real.pi^2)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hK:= (_bm (by norm_num: (1/2:ℝ)^2<1)).le
      rw [abs_of_pos hp]
      linarith [_cD (show 0<z.re/4 by positivity)]
  have he: (|z.re|/4)^(-(1/8:ℝ)) =
      (4:ℝ)^(1/8:ℝ)*|z.re|^(-(1/8:ℝ)) :=by
    rw [Real.div_rpow (abs_nonneg _) (by norm_num),Real.rpow_neg (by norm_num: (0:ℝ) ≤4)]
    simp only [div_eq_mul_inv,inv_inv]
    ring
  rw [he] at hh
  unfold _bb _bA
  convert hh using 1; ring
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
def _ca (a v:ℝ) :ℝ:=
  ‖v-a‖^(-(1/2:ℝ))/4+ (1-v)^(-(2/3:ℝ))/(4/3)
def _ed:ℝ:=
  (∫ t in (-3:ℝ)..3, ‖t‖^(-(1/2:ℝ)))/4+
    (∫ v in (0:ℝ)..1, (1-v)^(-(2/3:ℝ)))/(4/3)
theorem _qq {a v:ℝ} (hv:v≤1) :
    0≤_ca a v:=by
  unfold _ca
  exact add_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num))
    (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hv) _) (by norm_num))
theorem _iK (a:ℝ) :
    IntervalIntegrable (_ca a) volume 0 1:=
  ((_ef (by norm_num: (1/2:ℝ)<1) a).div_const 4).add
    ((_cG (by norm_num: (2/3:ℝ)<1)).div_const (4/3))
theorem _qr {a v:ℝ} (hv:v≤1) :
    ‖v-a‖^(-(1/8:ℝ))*(1-v)^(-(1/2:ℝ)) ≤_ca a v:=by
  have h:=Real.young_inequality_of_nonneg
    (Real.rpow_nonneg (norm_nonneg (v-a)) (-(1/8:ℝ)))
    (Real.rpow_nonneg (sub_nonneg.mpr hv) (-(1/2:ℝ)))
    (show (4:ℝ).HolderConjugate (4/3) by rw [Real.holderConjugate_iff]; norm_num)
  rw [←Real.rpow_mul (norm_nonneg (v-a)), ←Real.rpow_mul (sub_nonneg.mpr hv)] at h
  norm_num at h
  exact h
theorem _iL {a:ℝ} (ha: |a| ≤2) :
    (∫ v in (0:ℝ)..1,_ca a v) ≤_ed:=by
  have ha':=abs_le.mp ha
  have hp: (∫ v in (0:ℝ)..1, ‖v-a‖^(-(1/2:ℝ))) ≤
      ∫ t in (-3:ℝ)..3, ‖t‖^(-(1/2:ℝ)) :=by
    rw [intervalIntegral.integral_comp_sub_right (fun t:ℝ=> ‖t‖^(-(1/2:ℝ)))]
    apply intervalIntegral.integral_mono_interval
    · linarith [ha'.2]
    · linarith
    · linarith [ha'.1]
    · exact Eventually.of_forall (fun t=>Real.rpow_nonneg (norm_nonneg t) _)
    · exact _dQ (by norm_num: (1/2:ℝ)<1) _ _
  unfold _ca _ed
  rw [intervalIntegral.integral_add
    ((_ef (by norm_num: (1/2:ℝ)<1) a).div_const 4)
    ((_cG (by norm_num: (2/3:ℝ)<1)).div_const (4/3)),
    intervalIntegral.integral_div,intervalIntegral.integral_div]
  linarith
theorem _qp:0≤_ed:=by
  apply le_trans _ (_iL (a:=0) (by norm_num))
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro v hv
  exact _qq hv.2
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
def _cT (b:ℝ) :ℝ:=
  _bb*b^(-(1/8:ℝ))*_ed+
    _bA*(∫ v in (0:ℝ)..1, (1-v)^(-(1/2:ℝ)))
theorem _jB {b v:ℝ} (hb:0<b) (hv:v ∈ Ioo 0 1) :
    _ar b 0 v≤ (1-v)^(-(1/2:ℝ)) :=by
  have h:=_fu (b:=b) (a:=0) (v:=v) (δ:=b) (R:=b) hb (by simp) (by simp) (by simp) hv
  have he:b*b^(-(1/2:ℝ))*b^(-(1/2:ℝ)) =1:=by
    rw [mul_assoc, ←Real.rpow_add hb]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ hb.ne'
  simpa only [he,one_mul] using h
theorem _qL {b c v:ℝ} {w:ℂ} (hb:0<b) (hb2:b≤2)
    (hc: |c| =b) (hw:w.im<0) (hl:b/2≤w.re) (_hu:w.re≤2*b)
    (hv:v ∈ Ioo 0 1) (hne:v≠w.re/c) :
    ‖_ar b 0 v • _ao (w-(c*v:ℝ))‖ ≤
      (_bb*b^(-(1/8:ℝ)))*_ca (w.re/c) v+
        _bA*(1-v)^(-(1/2:ℝ)) :=by
  have hc0:c≠0:=by intro h; simp [h] at hc; linarith
  have hcv: |c*v| ≤b:=by rw [abs_mul,hc,abs_of_pos hv.1]; nlinarith [hv.2]
  have hr: (w-(c*v:ℝ)).re=w.re-c*v:=by simp
  have he: |w.re-c*v| =b*‖v-w.re/c‖ :=by
    have he:w.re-c*v= -(c*(v-w.re/c)) :=by field_simp; ring
    rw [he,abs_neg,abs_mul,hc,Real.norm_eq_abs]
  have hn: (w-(c*v:ℝ)).re≠0:=by
    rw [hr]
    intro h
    apply hne
    apply (eq_div_iff hc0).mpr
    nlinarith
  have hP:=_fZ (z:=w-(c*v:ℝ))
    (by simpa using hw) (by rw [hr]; have:=le_abs_self (c*v); linarith) hn
  rw [hr,he,Real.mul_rpow hb.le (norm_nonneg _)] at hP
  have hW:=_jB hb hv
  have hW0:=_fw (a:=0) (by linarith: -b<0) hb ⟨hv.1.le,hv.2.le⟩
  have hA:=_df
  have hB:=_ht
  have hp:=Real.rpow_nonneg hb.le (-(1/8:ℝ))
  have hq:=Real.rpow_nonneg (norm_nonneg (v-w.re/c)) (-(1/8:ℝ))
  have hE:=Real.rpow_nonneg (by linarith [hv.2] :0≤1-v) (-(1/2:ℝ))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hW0]
  have hh:=mul_le_mul hW hP (norm_nonneg _) hE
  have hy:=mul_le_mul_of_nonneg_left (_qr (a:=w.re/c) hv.2.le)
    (mul_nonneg hA hp)
  nlinarith
theorem _jd {b c:ℝ} {w:ℂ} (hb:0<b) (hb2:b≤2)
    (hc: |c| =b) (hw:w.im<0) (hl:b/2≤w.re) (hu:w.re≤2*b) :
    ‖∫ v in (0:ℝ)..1,_ar b 0 v • _ao (w-(c*v:ℝ))‖ ≤
      _cT b:=by
  let a:=w.re/c
  have ha: |a| ≤2:=by
    dsimp only [a]
    rw [abs_div,hc,abs_of_nonneg (by linarith:0≤w.re)]
    exact (div_le_iff₀ hb).mpr hu
  have hi:= ((_iK a).const_mul
    (_bb*b^(-(1/8:ℝ)))).add
    ((_cG (by norm_num: (1/2:ℝ)<1)).const_mul _bA)
  have hn: ∀ᵐ v:ℝ ∂volume,v≠a∧v≠1:=by
    have h₁: ∀ᵐ v:ℝ ∂volume,v≠a:=by
      apply ae_iff.mpr
      simp
    have h₂: ∀ᵐ v:ℝ ∂volume,v≠1:=by
      apply ae_iff.mpr
      simp
    exact h₁.and h₂
  have hbound:=intervalIntegral.norm_integral_le_of_norm_le (f:=fun v:ℝ=>
    _ar b 0 v • _ao (w-(c*v:ℝ))) (by norm_num: (0:ℝ) ≤1)
    (show ∀ᵐ v:ℝ ∂volume,v ∈ Ioc (0:ℝ) 1→
      ‖_ar b 0 v • _ao (w-(c*v:ℝ))‖ ≤
        (_bb*b^(-(1/8:ℝ)))*_ca a v+
          _bA*(1-v)^(-(1/2:ℝ)) from by
      filter_upwards [hn] with v hv hmem
      exact _qL hb hb2 hc hw hl hu
        ⟨hmem.1,lt_of_le_of_ne hmem.2 hv.2⟩ hv.1) hi
  apply hbound.trans
  rw [intervalIntegral.integral_add
    ((_iK a).const_mul _)
    ((_cG (by norm_num: (1/2:ℝ)<1)).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold _cT
  exact add_le_add (mul_le_mul_of_nonneg_left (_iL ha)
    (mul_nonneg _df (Real.rpow_nonneg hb.le _))) le_rfl
def _cS (b:ℝ) :ℝ:=2*Real.pi⁻¹*_cT b
theorem _qJ {b:ℝ} (hb:0<b) :
    0≤_cT b:=by
  have hi:0≤ ∫ v in (0:ℝ)..1, (1-v)^(-(1/2:ℝ)) :=by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro v hv
    exact Real.rpow_nonneg (by linarith [hv.2]) _
  unfold _cT
  exact add_nonneg (mul_nonneg (mul_nonneg _df (Real.rpow_nonneg hb.le _))
    _qp) (mul_nonneg _ht hi)
theorem _qI {b:ℝ} (hb:0<b) :0≤_cS b:=by
  unfold _cS
  exact mul_nonneg (by positivity) (_qJ hb)
theorem _ge {b:ℝ} {w:ℂ} (hb:0<b) (hb2:b≤2)
    (hw:w.im<0) (hl:b/2≤w.re) (hu:w.re≤2*b) :
    ‖_aI b w‖ ≤_cS b:=by
  have hi:= (_da hb.le (Or.inl hw)).intervalIntegrable
    (μ:=volume) 0 Real.pi
  have hs:=_ej (a:=0) hb (by linarith) hb
    (fun u:ℝ=>_ao (w-u)) hi
  simp only [neg_zero,add_zero,sub_zero,zero_sub,zero_add] at hs
  have hleft:=_jd hb hb2 (c:= -b)
    (by rw [abs_neg,abs_of_pos hb]) hw hl hu
  have hright:=_jd hb hb2 (c:=b) (abs_of_pos hb) hw hl hu
  have he: (fun v:ℝ=>_ar b 0 v • _ao (w-(-b*v:ℝ))) =
      (fun v:ℝ=>_ar b 0 v • _ao (w-(-(b*v) :ℝ))) :=by
    funext v
    rw [neg_mul]
  rw [he] at hleft
  unfold _aI
  rw [hs,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have hn:=norm_add_le
    (∫ v in (0:ℝ)..1,_ar b 0 v • _ao (w-(-(b*v) :ℝ)))
    (∫ v in (0:ℝ)..1,_ar b 0 v • _ao (w-(b*v:ℝ)))
  have hh: ‖(∫ v in (0:ℝ)..1,_ar b 0 v • _ao (w-(-(b*v) :ℝ))) +
      (∫ v in (0:ℝ)..1,_ar b 0 v • _ao (w-(b*v:ℝ)))‖ ≤
      2*_cT b:=by linarith
  have h:=mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr Real.pi_pos.le)
  unfold _cS
  nlinarith
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _bT (b:ℝ) :ℝ:=
  Real.pi⁻¹*_aa (1 / 2) *b^ (-(1 / 2:ℝ)) *
    ∫ v in (0:ℝ)..1,_ac v
theorem _cz {b:ℝ} (hb:0<b) :0≤_bT b:=by
  have hK:=_bm (by norm_num: (1 / 2:ℝ) <1)
  have hW:0≤ ∫ v in (0:ℝ)..1,_ac v:=by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro v hv
    exact Real.rpow_nonneg (sub_nonneg.mpr hv.2) _
  unfold _bT
  positivity
theorem _ep {b:ℝ} {w:ℂ} (hb:0<b)
    (him:w.im<0) (hre:0≤w.re) (hD: ‖w - b‖ ≤2) :
    ‖_au b w‖ ≤_bT b* ‖w - b‖ ^ (1 / 2:ℝ) :=by
  have hD0:0< ‖w - b‖ :=by
    apply norm_pos_iff.mpr
    intro he
    have h:=congrArg Complex.im he
    simp at h
    linarith
  have hi:=_cB hb (Or.inl him)
  have hI: ‖∫ v in (0:ℝ)..1,_al b w v* (_ac v:ℂ)‖ ≤
      (_aa (1 / 2) *b^ (-(1 / 2:ℝ))) * ∫ v in (0:ℝ)..1,_ac v:=by
    calc
      _≤ ∫ v in (0:ℝ)..1, ‖_al b w v* (_ac v:ℂ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _≤ ∫ v in (0:ℝ)..1, (_aa (1 / 2) *b^ (-(1 / 2:ℝ))) *_ac v:=by
        apply intervalIntegral.integral_mono_on (by norm_num) hi.norm
          (IntervalIntegrable.const_mul _aQ _)
        intro v hv
        have hm: ‖_am b w v‖ ≤1 / 2:=by
          rw [_go b w hv.1]
          have hmul:0≤ ‖w - b‖ *v∧ ‖w - b‖ *v≤2:=
            ⟨mul_nonneg (norm_nonneg _) hv.1,by nlinarith [mul_le_mul_of_nonneg_left hv.2 (norm_nonneg (w - b))]⟩
          nlinarith
        have hK:= (_fO (_ex him hv)
          (by linarith: ‖_am b w v‖ <1)).trans
          (_cE hm (by norm_num: (1 / 2:ℝ) <1))
        have hB:=_et hb hre hv
        have hW:0≤_ac v:=Real.rpow_nonneg (sub_nonneg.mpr hv.2) _
        unfold _al
        rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hW]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hK hB (norm_nonneg _) (_bm (by norm_num: (1 / 2:ℝ) <1)).le) hW
      _=_:=intervalIntegral.integral_const_mul _ _
  have hp: ‖w - b‖ * ‖w - b‖ ^ (-(1 / 2:ℝ)) = ‖w - b‖ ^ (1 / 2:ℝ) :=by
    conv_lhs=>lhs; rw [←Real.rpow_one ‖w - b‖]
    rw [←Real.rpow_add hD0]
    norm_num
  have hcp:=Complex.norm_cpow_real ((b:ℂ) - w) (-(1 / 2:ℝ))
  simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    norm_sub_rev] at hcp
  unfold _au
  rw [norm_mul,norm_div,norm_mul,hcp,norm_sub_rev,hp,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have h:=mul_le_mul_of_nonneg_left hI (by positivity:0≤ ‖w - b‖ ^ (1 / 2:ℝ) / Real.pi)
  unfold _bT
  convert! h using 1<;>try ring
end AperyMoments
end
noncomputable section
namespace AperyMoments
def _cq (b:ℝ) :ℝ:=_cS b+
  _bT b*(2:ℝ)^(1/2:ℝ)/Real.pi^2
theorem _ky {b:ℝ} {w:ℂ} (hb:0<b) (hb2:b≤2)
    (hw:w.im<0) (hD: ‖w-(b:ℂ)‖ ≤b/2) :
    ‖_at b w‖ ≤_cq b:=by
  have hr:=Complex.abs_re_le_norm (w-(b:ℂ))
  simp only [Complex.sub_re,Complex.ofReal_re] at hr
  have hr':=abs_le.mp (hr.trans hD)
  have hS:=_ge hb hb2 hw (by linarith) (by linarith)
  have hC:=_ep hb hw (by linarith) (hD.trans (by linarith))
  have hp:=Real.rpow_le_rpow (norm_nonneg (w-(b:ℂ))) (hD.trans (by linarith:b/2≤2))
    (by norm_num: (0:ℝ) ≤1/2)
  have hC':=hC.trans (mul_le_mul_of_nonneg_left hp (_cz hb))
  unfold _at _cq
  calc
    _≤ ‖_aI b w‖ + ‖Complex.I*_au b w/((Real.pi^2:ℝ) :ℂ)‖ :=
      norm_sub_le _ _
    _= ‖_aI b w‖ + ‖_au b w‖/Real.pi^2:=by
      rw [norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
    _≤_:=add_le_add hS (div_le_div_of_nonneg_right hC' (sq_nonneg _))
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _fp (b:ℝ) :ℝ:=max (_cS b)
  (_bb*b^(-(1/8:ℝ))+_bA)
theorem _qT {b:ℝ} (hb:0<b) :0≤_fp b:=
  (_qI hb).trans (le_max_left _ _)
theorem _lg {b:ℝ} {w:ℂ} (hb:0<b) (hb2:b≤2)
    (hw:w.im<0) (hre:b/2≤w.re) : ‖_aI b w‖ ≤_fp b:=by
  by_cases hu:w.re≤2*b
  · exact (_ge hb hb2 hw hre hu).trans (le_max_left _ _)
  · have hpoint (θ:ℝ) : ‖_ao (w-(b*Real.cos θ:ℝ))‖ ≤
        _bb*b^(-(1/8:ℝ))+_bA:=by
      have hr:b≤ (w-(b*Real.cos θ:ℝ)).re:=by
        simp only [Complex.sub_re,Complex.ofReal_re]
        nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hb.le]
      have hp:0< (w-(b*Real.cos θ:ℝ)).re:=hb.trans_le hr
      have hh:=_fZ (z:=w-(b*Real.cos θ:ℝ))
        (by simpa using hw) (by linarith) hp.ne'
      rw [abs_of_pos hp] at hh
      have ht:=mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hb hr (by norm_num: -(1/8:ℝ) ≤0)) _df
      linarith
    have hI:=intervalIntegral.norm_integral_le_of_norm_le_const
      (a:= (0:ℝ)) (b:=Real.pi)
      (f:=fun θ:ℝ=>_ao (w-(b*Real.cos θ:ℝ))) (fun θ _=>hpoint θ)
    simp only [sub_zero,abs_of_pos Real.pi_pos] at hI
    unfold _aI
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    apply le_trans _ (le_max_right _ _)
    have hh:=mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr Real.pi_pos.le)
    simpa only [mul_comm _ Real.pi, ←mul_assoc,inv_mul_cancel₀ Real.pi_ne_zero,mul_inv_cancel₀ Real.pi_ne_zero,one_mul] using hh
def _ey (b R:ℝ) :ℝ:=max
  (_bT b*(2:ℝ)^(1/2:ℝ))
  (((R+b)/Real.pi)*_bG b)
theorem _lO {b R:ℝ} (hb:0<b) :0≤_ey b R:=
  (mul_nonneg (_cz hb) (by positivity)).trans (le_max_left _ _)
theorem _kM {b R:ℝ} {w:ℂ} (hb:0<b)
    (hw:w.im<0) (hre:0≤w.re) (hn: ‖w‖ ≤R) :
    ‖_au b w‖ ≤_ey b R:=by
  by_cases hD: ‖w-(b:ℂ)‖ ≤2
  · have h:=_ep hb hw hre hD
    have hp:=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hD (by norm_num: (0:ℝ) ≤1/2))
      (_cz hb)
    exact (h.trans hp).trans (le_max_left _ _)
  · have hM: ‖w-(b:ℂ)‖ ≤R+b:=by
      have h:=norm_sub_le w (b:ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] at h
      linarith
    exact (_fW hb hw hre (le_of_not_ge hD) hM).trans (le_max_right _ _)
def _cs (b R:ℝ) :ℝ:=_fp b+_ey b R/Real.pi^2
theorem _fC {b R:ℝ} (hb:0<b) :0≤_cs b R:=
  add_nonneg (_qT hb) (div_nonneg (_lO hb) (sq_nonneg _))
theorem _kB {b R:ℝ} {w:ℂ} (hb:0<b) (hb2:b≤2)
    (hw:w.im<0) (hre:b/2≤w.re) (hn: ‖w‖ ≤R) :
    ‖_at b w‖ ≤_cs b R:=by
  have hS:=_lg hb hb2 hw hre
  have hC:=_kM hb hw (by linarith) hn
  unfold _at _cs
  calc
    _≤ ‖_aI b w‖+‖Complex.I*_au b w/((Real.pi^2:ℝ) :ℂ)‖ :=norm_sub_le _ _
    _= ‖_aI b w‖+‖_au b w‖/Real.pi^2:=by
      rw [norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
    _≤_:=add_le_add hS (div_le_div_of_nonneg_right hC (sq_nonneg _))
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _co (b:ℝ) :ℝ:=
  8* (b/(2*Real.pi^2)) ^ (-(1/8:ℝ)) / (2*Real.pi^2)
def _cu (b:ℝ) :ℝ:=
  Real.pi⁻¹* (_co b* ∫ θ in (0:ℝ)..Real.pi,θ^ (-(1/4:ℝ)))
theorem _jx {b:ℝ} (hb:0<b) :0≤_co b:=by
  unfold _co
  positivity
theorem _kP {b:ℝ} (hb:0<b) :0≤_cu b:=by
  have hi:0≤ ∫ θ in (0:ℝ)..Real.pi,θ^ (-(1/4:ℝ)) :=by
    apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro θ hθ
    exact Real.rpow_nonneg hθ.1 _
  unfold _cu
  exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (mul_nonneg (_jx hb) hi)
theorem _jy {b w θ:ℝ} (hb:0<b) (hw:b≤w)
    (hθ:θ ∈ Ioo 0 Real.pi) :_ay (w-b*Real.cos θ) ≤
      _co b*θ^ (-(1/4:ℝ)) :=by
  let A:=b/(2*Real.pi^2)
  have hA:0<A:=by dsimp [A]; positivity
  have hcos:=Real.cos_le_one_sub_mul_cos_sq (show |θ| ≤Real.pi by rw [abs_of_pos hθ.1]; exact hθ.2.le)
  have hmul:=mul_le_mul_of_nonneg_left hcos hb.le
  have heA:4*A=b*(2/Real.pi^2) :=by dsimp [A]; ring
  have hc:A*θ^2≤ (w-b*Real.cos θ)/4:=by nlinarith
  have hcp:0< (w-b*Real.cos θ)/4:=lt_of_lt_of_le (mul_pos hA (sq_pos_of_pos hθ.1)) hc
  have hK:=_cD hcp
  have hp:=Real.rpow_le_rpow_of_nonpos (mul_pos hA (sq_pos_of_pos hθ.1)) hc (by norm_num: -(1/8:ℝ) ≤0)
  have he: (A*θ^2) ^ (-(1/8:ℝ)) =A^ (-(1/8:ℝ)) *θ^ (-(1/4:ℝ)) :=by
    rw [Real.mul_rpow hA.le (sq_nonneg θ), ←Real.rpow_natCast_mul hθ.1.le]
    norm_num
  rw [he] at hp
  have hm:1-((w-b*Real.cos θ)/4)^2=1-(w-b*Real.cos θ)^2/16:=by ring
  rw [hm] at hK
  unfold _ay _co
  calc
    _≤ (8* (A^ (-(1/8:ℝ)) *θ^ (-(1/4:ℝ)))) / (2*Real.pi^2) :=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact hK.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
    _=_:=by dsimp [A]; ring
theorem _fX {b w:ℝ} (hb:0<b) (hw:b<w) :
    _aL b w≤_cu b:=by
  have hi:= (_iM hb.le hw).intervalIntegrable (μ:=volume) 0 Real.pi
  have hpow:IntervalIntegrable (fun θ:ℝ=>θ^ (-(1/4:ℝ))) volume 0 Real.pi:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hm:=intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le hi
    (IntervalIntegrable.const_mul hpow (_co b))
    (fun θ hθ=>_jy hb hw.le hθ)
  rw [intervalIntegral.integral_const_mul] at hm
  exact mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr Real.pi_pos.le)
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _qG {b x:ℝ} (hb:0<b) (hb2:b≤2)
    (hx:3*b/4≤x) (hxb:x<b) :_ah b x≤_cq b:=by
  have ht:= (_eo hb hb2 (by linarith) hxb).comp
    (_cN x)
  have hd:= ((tendsto_nhds_of_tendsto_nhdsWithin (_cN x)).sub_const
    (b:ℂ)).norm
  have hn: ‖(x:ℂ)-(b:ℂ)‖ <b/2:=by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hxb)]
    linarith
  have he:=hd.eventually (Iio_mem_nhds hn)
  have h:=le_of_tendsto ht.norm (show ∀ᶠ n:ℕ in atTop,
      ‖_at b (_aJ x n)‖ ≤_cq b from by
    filter_upwards [he] with n hn
    exact _ky hb hb2 (_cM x n) hn.le)
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (_bw b x)] using h
theorem _qF {b:ℝ} (hb:0<b) (hb2:b≤2) :
    ∃ C:ℝ,0≤C∧ ∀ x:ℝ, |_ah b x| ≤C:=by
  have hc:ContinuousOn (fun x:ℝ=>_aE b (x:ℂ)) (Icc 0 (3*b/4)) :=by
    apply (_iB hb hb2).comp (by fun_prop)
    intro x hx
    rw [_dU,abs_of_nonneg hx.1]
    linarith [hx.2]
  obtain ⟨C,hC⟩ :=isCompact_Icc.exists_bound_of_continuousOn hc
  let M:=max 0 (max C (max (_cq b)
    (max (_cu b) (_ah b b))))
  have hM0:0≤M:=le_max_left _ _
  have hMC:C≤M:= (le_max_left _ _).trans (le_max_right _ _)
  have hMA:_cq b≤M:= (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hMT:_cu b≤M:= (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hMb:_ah b b≤M:= (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hp: ∀ x:ℝ,0≤x→_ah b x≤M:=by
    intro x hx
    by_cases hxc:x≤3*b/4
    · have hh:=hC x ⟨hx,hxc⟩
      rw [_cQ,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (_bw b x)] at hh
      exact hh.trans hMC
    · rcases lt_trichotomy x b with hxb | hxb | hxb
      · exact (_qG hb hb2 (by linarith) hxb).trans hMA
      · simpa only [hxb] using hMb
      · exact ((_fn hb.le hxb).trans
          (_fX hb hxb)).trans hMT
  refine ⟨M,hM0,fun x=> ?_⟩
  rw [abs_of_nonneg (_bw b x)]
  by_cases hx:0≤x
  · exact hp x hx
  · have hh:=hp (-x) (by linarith)
    rwa [_eg] at hh
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
theorem _gE {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {M:ℝ} (hM: ∀ t, |h t| ≤M) {z:ℂ} (hz:0<z.im) :
    |(_aj h z).im| ≤M*Real.pi:=by
  rw [_gF hh hi hz,abs_neg, ←Real.norm_eq_abs]
  calc
    _≤ ∫ u:ℝ,M*(1+u^2)⁻¹:=by
      apply norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul M)
      apply Eventually.of_forall
      intro u
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity:0≤ (1+u^2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
    _=_:=by rw [integral_const_mul,integral_univ_inv_one_add_sq]
theorem _mi {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    {M:ℝ} (hM: ∀ t, |h t| ≤M) (z:ℂ) : |(_aj h z).im| ≤M*Real.pi:=by
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · have hc:0< (starRingEnd ℂ z).im:=by simpa using neg_pos.mpr hz
    have he:=_gE hh hi hM hc
    rw [_dc] at he
    simpa using he
  · have he:z= (z.re:ℂ) :=by apply Complex.ext<;>simp [hz]
    rw [he,_gC,abs_zero]
    exact mul_nonneg ((abs_nonneg (h 0)).trans (hM 0)) Real.pi_pos.le
  · exact _gE hh hi hM hz
theorem _qE {b:ℝ} (hb:0<b) (hb2:b≤2) :
    ∃ C:ℝ,0≤C∧ ∀ z:ℂ, |(_ap b z).im| ≤C:=by
  obtain ⟨M,hM0,hM⟩ :=_qF hb hb2
  exact ⟨M*Real.pi,mul_nonneg hM0 Real.pi_pos.le,
    _mi (_be b) (_bn hb.le) hM⟩
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _cY (u:ℝ) :ℝ:= (1+u^2) ^ (-(2/3:ℝ))
def _do:ℝ:= ∫ u:ℝ,_cY u
theorem _jO:Integrable _cY:=by
  have hi:=integrable_rpow_neg_one_add_norm_sq (E:=ℝ) (μ:=volume)
    (r:=4/3) (by norm_num)
  unfold _cY
  simpa only [Real.norm_eq_abs,sq_abs,show -(4/3:ℝ)/2= -(2/3:ℝ) by norm_num] using hi
theorem _jN:0≤_do:=
  integral_nonneg (fun u=>Real.rpow_nonneg (by positivity:0≤1+u^2) _)
theorem _fF {z:ℂ} (hz:z.im≠0) (u:ℝ) :
    ‖z-(z.re+|z.im| *u:ℝ)‖ ^ (-(4/3:ℝ)) =
      |z.im| ^ (-(4/3:ℝ)) *_cY u:=by
  have hδ:0< |z.im| :=abs_pos.mpr hz
  have hsq: ‖z-(z.re+|z.im| *u:ℝ)‖^2= |z.im|^2*(1+u^2) :=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
    nlinarith [sq_abs z.im]
  have hn: ‖z-(z.re+|z.im| *u:ℝ)‖ = |z.im| *Real.sqrt (1+u^2) :=by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hδ.le (Real.sqrt_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),hsq]
  rw [hn,Real.mul_rpow hδ.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    ←Real.rpow_mul (by positivity:0≤1+u^2)]
  unfold _cY
  norm_num
theorem _fE {z:ℂ} (hz:z.im≠0) :
    Integrable (fun t:ℝ=> ‖z-(t:ℂ)‖ ^ (-(4/3:ℝ))) :=by
  have hδ: |z.im| ≠0:=ne_of_gt (abs_pos.mpr hz)
  have hi:= (measurePreserving_sub_right volume z.re).integrable_comp_of_integrable
    (_jO.comp_div hδ)
  apply (hi.const_mul (|z.im| ^ (-(4/3:ℝ)))).congr
  apply Filter.Eventually.of_forall
  intro t
  have he:=_fF hz ((t-z.re)/|z.im|)
  have ha:z.re+|z.im| * ((t-z.re)/|z.im|) =t:=by field_simp; ring
  rw [ha] at he
  exact he.symm
theorem _jK {z:ℂ} (hz:z.im≠0) :
    (∫ t:ℝ, ‖z-(t:ℂ)‖ ^ (-(4/3:ℝ))) =
      |z.im| ^ (-(1/3:ℝ)) *_do:=by
  have hδ:=abs_pos.mpr hz
  rw [←_fr (fun t:ℝ=> ‖z-(t:ℂ)‖ ^ (-(4/3:ℝ))) z.re hδ]
  simp_rw [_fF hz]
  rw [integral_const_mul, ←mul_assoc]
  have he: |z.im| * |z.im| ^ (-(4/3:ℝ)) = |z.im| ^ (-(1/3:ℝ)) :=by
    calc
      _= |z.im| ^ (1:ℝ) * |z.im| ^ (-(4/3:ℝ)) :=by rw [Real.rpow_one]
      _= |z.im| ^ ((1:ℝ) + -(4/3:ℝ)) := (Real.rpow_add hδ _ _).symm
      _=_:=by norm_num
  rw [he]
  rfl
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
theorem _iY (b:ℝ) :
    Integrable (fun p:ℝ × ℝ=>_ad (p.2-b*Real.cos p.1)^4)
      ((volume.restrict (Ioc 0 Real.pi)).prod volume) :=by
  have hm:Measurable (fun p:ℝ × ℝ=>_ad (p.2-b*Real.cos p.1)^4) :=
    (_cJ.comp (by fun_prop)).pow_const 4
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · apply Eventually.of_forall
    intro θ
    exact (measurePreserving_sub_right volume (b*Real.cos θ)).integrable_comp_of_integrable
      _nx
  · have he: (fun θ:ℝ=> ∫ w:ℝ, ‖_ad (w-b*Real.cos θ)^4‖) =
        (fun _:ℝ=> ∫ w:ℝ,_ad w^4) :=by
      funext θ
      simp_rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤_ad (_:ℝ)^4)]
      exact integral_sub_right_eq_self (μ:=volume) (fun w:ℝ=>_ad w^4) (b*Real.cos θ)
    rw [he]
    exact integrableOn_const (hs:=measure_Ioc_lt_top.ne)
theorem _oK {x:ℝ} (hx:0≤x) :x≤1+x^4:=by
  by_cases h:x≤1
  · nlinarith [sq_nonneg (x^2)]
  · have h1:1≤x:=le_of_not_ge h
    have h2:x≤x^2:=by nlinarith
    have h4:x^2≤x^4:=by nlinarith [sq_nonneg (x^2-1)]
    linarith
theorem _qH (b:ℝ) :
    ∀ᵐ w:ℝ ∂volume,_ah b w^4≤
      Real.pi⁻¹* ∫ θ in Ioc (0:ℝ) Real.pi,_ad (w-b*Real.cos θ)^4:=by
  filter_upwards [(_iY b).prod_left_ae] with w hw
  have hf4:IntegrableOn (fun θ:ℝ=>_ad (w-b*Real.cos θ)^4) (Ioc 0 Real.pi) :=hw
  have hf:IntegrableOn (fun θ:ℝ=>_ad (w-b*Real.cos θ)) (Ioc 0 Real.pi) :=by
    have hi:IntegrableOn (fun _:ℝ=> (1:ℝ)) (Ioc 0 Real.pi) :=
      integrableOn_const (hs:=measure_Ioc_lt_top.ne)
    apply (hi.add hf4).mono' (_cJ.comp (by fun_prop)).aestronglyMeasurable
    apply Eventually.of_forall
    intro θ
    dsimp only [Function.comp_def,Pi.add_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (_bJ _)]
    exact _oK (_bJ _)
  have hzero:volume (Ioc (0:ℝ) Real.pi) ≠0:=by simp [Real.volume_Ioc,Real.pi_pos]
  have htop:volume (Ioc (0:ℝ) Real.pi) ≠ ⊤ :=measure_Ioc_lt_top.ne
  have hj:= (convexOn_pow (𝕜:=ℝ) 4).map_set_average_le (by fun_prop) isClosed_Ici hzero htop
    (Eventually.of_forall (fun θ:ℝ=>_bJ (w-b*Real.cos θ))) hf hf4
  simp only [setAverage_eq,Real.volume_real_Ioc,sub_zero,max_eq_left Real.pi_pos.le,smul_eq_mul] at hj
  unfold _ah
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  exact hj
theorem _iW (b:ℝ) :Integrable (fun w:ℝ=>_ah b w^4) :=by
  have hi:= (_iY b).integral_prod_right.const_mul Real.pi⁻¹
  apply hi.mono' ((_be b).pow_const 4).aestronglyMeasurable
  filter_upwards [_qH b] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤_ah b w^4)]
  exact hw
end AperyMoments
end
noncomputable section
open Set MeasureTheory
namespace AperyMoments
def _dm (b:ℝ) :ℝ:= ∫ t:ℝ,_ah b t^4
theorem _qK (b:ℝ) :0≤_dm b:=
  integral_nonneg (fun _=>by positivity)
theorem _qy (b:ℝ) (z:ℂ) (t:ℝ) :
    ‖_aq (_ah b) z t‖ ≤
      _ah b t^4/4+ ‖z-(t:ℂ)‖^(-(4/3:ℝ))/(4/3) :=by
  have h:=Real.young_inequality_of_nonneg (_bw b t)
    (inv_nonneg.mpr (norm_nonneg (z-(t:ℂ))))
    (show (4:ℝ).HolderConjugate (4/3) by rw [Real.holderConjugate_iff]; norm_num)
  have hp: (_ah b t) ^ (4:ℝ) =_ah b t^4:=by norm_cast
  rw [hp,Real.inv_rpow (norm_nonneg _), ←Real.rpow_neg (norm_nonneg _)] at h
  simpa only [_aq,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (_bw b t),norm_mul,norm_inv,div_eq_mul_inv] using h
theorem _qB {b:ℝ} (hb:0≤b) {z:ℂ}
    (hz:z.im≠0) : ‖_ap b z‖ ≤
      _dm b/4+ |z.im|^(-(1/3:ℝ))*_do/(4/3) :=by
  have hi:=_qx hb (Or.inl hz)
  calc
    ‖_ap b z‖ ≤ ∫ t:ℝ, ‖_aq (_ah b) z t‖ :=
      norm_integral_le_integral_norm _
    _≤ ∫ t:ℝ, (_ah b t^4/4+ ‖z-(t:ℂ)‖^(-(4/3:ℝ))/(4/3)) :=
      integral_mono hi.norm ((_iW b).div_const 4 |>.add
        ((_fE hz).div_const (4/3))) (_qy b z)
    _=_:=by
      rw [integral_add ((_iW b).div_const 4)
        ((_fE hz).div_const (4/3))]
      have h₁: (∫ t:ℝ,_ah b t^4/4) =_dm b/4:=by
        simp only [div_eq_mul_inv,integral_mul_const,_dm]
      have h₂: (∫ t:ℝ, ‖z-(t:ℂ)‖^(-(4/3:ℝ))/(4/3)) =
          (∫ t:ℝ, ‖z-(t:ℂ)‖^(-(4/3:ℝ)))/(4/3) :=by
        simp only [div_eq_mul_inv,integral_mul_const]
      rw [h₁,h₂,_jK hz]
end AperyMoments
end
noncomputable section
namespace AperyMoments
theorem _oI {α δ N K:ℝ} (hα:0<α) (hα1:α≤1)
    (hδ:0<δ) (hK:0≤K)
    (hKi: ∀ z:ℂ, |(_ap (2*Real.sqrt α) z).im| ≤K)
    {s:ℂ} (hs:0<s.im) (hs1:s.im≤1) (hre:0≤s.re)
    (hl:δ≤ ‖s‖) (hu: ‖s‖ ≤N) (hne: ‖s‖ ≠α) :
    |(_af α s).im|+s.im*‖_af α s‖ ≤
      (K+2*(2*Real.pi*_cs (2*Real.sqrt α) (Real.sqrt N+α/Real.sqrt δ)))/Real.sqrt δ+
        s.im*‖_ap (2*Real.sqrt α) (_ag α s)‖*
          (1/Real.sqrt δ+1/(Real.sqrt δ)^3) :=by
  let b:=2*Real.sqrt α
  let R:=Real.sqrt N+α/Real.sqrt δ
  let H:=2*Real.pi*_cs b R
  have hb:0<b:=by dsimp [b]; positivity
  have hb2:b≤2:=by
    dsimp only [b]
    have hh:Real.sqrt α≤1:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hα1
    linarith
  have hH:0≤H:=mul_nonneg (by positivity) (_fC hb)
  have hr:b/2≤ (_ag α s).re:=by
    simpa only [b,mul_div_cancel_left₀ _ (by norm_num: (2:ℝ) ≠0)] using
      _pP hα.le hs hre
  have hR: ‖_ag α s‖ ≤R:=_pN hα.le hδ hs hl hu
  have hd:=Real.sqrt_pos.mpr hδ
  have hq:=_rb hδ hs hl
  have hqi:=_ra hδ hs hre hl
  rw [_bY α hs]
  rcases lt_or_gt_of_ne hne with hinner | houter
  · rw [_dZ hs hinner]
    have haux:=_kB hb hb2 ((_bD hs α).1.mpr hinner) hr hR
    have hE: ‖(2*Real.pi*Complex.I)*_at b (_ag α s)‖ ≤H:=by
      rw [norm_mul,norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_ofNat,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left haux (by positivity)
    exact _jq hd hq hs.le hs1 hK (hKi _) hH hE hqi
  · rw [_ea hs houter]
    have he:=_jq (A:=_ap b (_ag α s))
      (E:=0) hd hq hs.le hs1 hK (hKi _) hH (by simpa using hH) hqi
    simpa only [sub_zero] using he
theorem _oH {α δ N:ℝ} (hα:0<α) (hα1:α≤1) (hδ:0<δ) :
    ∃ C:ℝ,0≤C∧ ∀ s:ℂ,0<s.im→s.im≤1→0≤s.re→
      δ≤ ‖s‖ → ‖s‖ ≤N→ ‖s‖ ≠α→
      |(_af α s).im|+s.im*‖_af α s‖ ≤
        C*(1+s.im*|(_ag α s).im|^(-(1/3:ℝ))) :=by
  let b:=2*Real.sqrt α
  have hb:0<b:=by dsimp [b]; positivity
  have hb2:b≤2:=by
    dsimp only [b]
    have hh:Real.sqrt α≤1:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hα1
    linarith
  obtain ⟨K,hK,hKi⟩ :=_qE hb hb2
  let H:=2*Real.pi*_cs b (Real.sqrt N+α/Real.sqrt δ)
  let D:= (K+2*H)/Real.sqrt δ
  let L:=1/Real.sqrt δ+1/(Real.sqrt δ)^3
  let G₀:=_dm b/4
  let G₁:=_do/(4/3)
  have hH:0≤H:=mul_nonneg (by positivity) (_fC hb)
  have hD:0≤D:=by dsimp [D]; positivity
  have hL:0≤L:=by dsimp [L]; positivity
  have hG₀:0≤G₀:=div_nonneg (_qK b) (by norm_num)
  have hG₁:0≤G₁:=div_nonneg _jN (by norm_num)
  refine ⟨D+L*(G₀+G₁),add_nonneg hD (mul_nonneg hL (add_nonneg hG₀ hG₁)),?_⟩
  intro s hs hs1 hre hl hu hne
  let p:= |(_ag α s).im|^(-(1/3:ℝ))
  have hp:0≤p:=Real.rpow_nonneg (abs_nonneg _) _
  have hi: (_ag α s).im≠0:=by
    intro he
    exact hne ((_bD hs α).2.1.mp he)
  have hg:=_qB hb.le hi
  have hg': ‖_ap b (_ag α s)‖ ≤G₀+G₁*p:=by
    convert hg using 1; dsimp [G₀,G₁,p]; ring
  have hw:=_oI hα hα1 hδ hK hKi hs hs1 hre hl hu hne
  change |(_af α s).im|+s.im*‖_af α s‖ ≤
    D+s.im*‖_ap b (_ag α s)‖*L at hw
  have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg' hs.le) hL
  have hsmall:=mul_le_mul_of_nonneg_right hs1 (mul_nonneg hL hG₀)
  have hrest:0≤ (D+L*G₀)*s.im*p:=by positivity
  have hremain:0≤L*G₁:=mul_nonneg hL hG₁
  change _≤ (D+L*(G₀+G₁))*(1+s.im*p)
  nlinarith
end AperyMoments
end
noncomputable section
namespace AperyMoments
theorem _rr {κ y x:ℝ} (hκ:0<κ) (hy:0<y)
    (hy1:y≤1) (hx:0<x) :
    y*(κ*y*x)^(-(1/3:ℝ)) ≤κ^(-(1/3:ℝ))*x^(-(1/3:ℝ)) :=by
  have he:y*y^(-(1/3:ℝ)) =y^(2/3:ℝ) :=by
    calc
      _=y^(1:ℝ)*y^(-(1/3:ℝ)) :=by rw [Real.rpow_one]
      _=y^((1:ℝ)+-(1/3:ℝ)) := (Real.rpow_add hy _ _).symm
      _=_:=by norm_num
  rw [Real.mul_rpow (mul_nonneg hκ.le hy.le) hx.le,Real.mul_rpow hκ.le hy.le]
  have hpow:y^(2/3:ℝ) ≤1:=Real.rpow_le_one hy.le hy1 (by norm_num)
  have hh:=mul_le_mul_of_nonneg_right hpow
    (mul_nonneg (Real.rpow_nonneg hκ.le (-(1/3:ℝ))) (Real.rpow_nonneg hx.le (-(1/3:ℝ))))
  rw [←he] at hh
  nlinarith
theorem _oG {α δ R:ℝ} (hα:0<α) (hα1:α≤1)
    (hδ:0<δ) (hR:0<R) :
    ∃ C:ℝ,0≤C∧ ∀ y t:ℝ,0<y→y≤α/2→y≤1→δ≤t→t≤R→
      t≠_aH α y→
      |(_af α ((t:ℂ)+y*Complex.I)).im|+
        y*‖_af α ((t:ℂ)+y*Complex.I)‖ ≤
        C*(1+‖t-_aH α y‖^(-(1/3:ℝ))) :=by
  obtain ⟨C,hC,hbound⟩ :=_oH (N:=R+1) hα hα1 hδ
  let κ:=_cH α δ (R+1)
  have hκ:0<κ:=_mT hα hδ (by linarith)
  let P:=κ^(-(1/3:ℝ))
  have hP:0≤P:=Real.rpow_nonneg hκ.le _
  refine ⟨C*(1+P),mul_nonneg hC (by positivity),?_⟩
  intro y t hy hyα hy1 ht htR hne
  let s:ℂ:= (t:ℂ)+y*Complex.I
  have hs:0<s.im:=by simpa [s] using hy
  have hre:0≤s.re:=by simpa [s] using hδ.le.trans ht
  have hl:δ≤ ‖s‖ :=by
    have hh:=Complex.re_le_norm s
    have he:s.re=t:=by simp [s]
    rw [he] at hh
    exact ht.trans hh
  have hu: ‖s‖ ≤R+1:=by
    have hh:=norm_add_le (t:ℂ) ((y:ℂ)*Complex.I)
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (hδ.trans_le ht),abs_of_pos hy] at hh
    dsimp [s]
    linarith
  have ha:=_hb hα hy.le hyα
  have hm:=_pK hα hδ (by linarith:0<R+1) hy ht
    (show 0≤_aH α y by unfold _aH; positivity) ha.2.2 hu
  have hx:0< |t-_aH α y| :=abs_pos.mpr (sub_ne_zero.mpr hne)
  have hmpos:0< |(_ag α s).im| := (mul_pos (mul_pos hκ hy) hx).trans_le hm
  have hsn: ‖s‖ ≠α:=by
    intro he
    have hi:= (_bD hs α).2.1.mpr he
    rw [hi,abs_zero] at hmpos
    exact lt_irrefl 0 hmpos
  have hw:=hbound s hs (by simpa [s] using hy1) hre hl hu hsn
  have hp:=Real.rpow_le_rpow_of_nonpos (mul_pos (mul_pos hκ hy) hx) hm
    (by norm_num: -(1/3:ℝ) ≤0)
  have hmul:= (mul_le_mul_of_nonneg_left hp hy.le).trans (_rr hκ hy hy1 hx)
  have hpow:0≤ ‖t-_aH α y‖^(-(1/3:ℝ)) :=Real.rpow_nonneg (norm_nonneg _) _
  rw [←Real.norm_eq_abs] at hmul
  change y*|(_ag α s).im|^(-(1/3:ℝ)) ≤P*‖t-_aH α y‖^(-(1/3:ℝ)) at hmul
  have hCmul:=mul_le_mul_of_nonneg_left hmul hC
  have hrest:0≤C*(P+‖t-_aH α y‖^(-(1/3:ℝ))) :=by positivity
  change |(_af α s).im|+y*‖_af α s‖ ≤_
  have he:s.im=y:=by simp [s]
  rw [he] at hw
  nlinarith
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex
theorem _pa {α δ R:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hδ:0<δ) (hR:0<R) (hz:0<z.im) :
    ∃ C:ℝ,0≤C∧ ∀ y t:ℝ,0<y→y≤α/2→y≤1→y≤z.im/2→
      δ≤t→t≤R→t≠_aH α y→
      ‖_aO α y z t‖≤C*(1+‖t-_aH α y‖^(-(1/3:ℝ))) :=by
  obtain ⟨C,hC,hbound⟩ :=_oG hα hα1 hδ hR
  let D:=4/z.im+8/z.im^2
  have hD:0≤D:=by dsimp [D]; positivity
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro y t hy hyα hy1 hyz htδ htR hne
  have hk:=_oW hz hy.le hyz
    (_af α ((t:ℂ)+y*I)) t
  have hw:=hbound y t hy hyα hy1 htδ htR hne
  have hA:0≤|(_af α ((t:ℂ)+y*I)).im| :=abs_nonneg _
  have hB:0≤y*‖_af α ((t:ℂ)+y*I)‖ :=by positivity
  have h1:0≤4/z.im:=by positivity
  have h2:0≤8/z.im^2:=by positivity
  have hm:=mul_le_mul_of_nonneg_left hw hD
  change ‖_bC (_af α ((t:ℂ)+y*I)) z t y‖≤_
  dsimp [D] at hm ⊢
  have hk': ‖_bC (_af α ((t:ℂ)+y*I)) z t y‖≤
      (4/z.im)*|(_af α ((t:ℂ)+y*I)).im|+
      (8/z.im^2)*(y*‖_af α ((t:ℂ)+y*I)‖) :=by convert hk using 1; ring
  nlinarith [mul_nonneg h1 hB,mul_nonneg h2 hA]
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
def _bq (α δ R:ℝ) (z:ℂ) (y u:ℝ) :ℂ:=
  (Icc δ R).indicator (_aO α y z) (_aH α y+u)
def _cc (α δ R:ℝ) (z:ℂ) (u:ℝ) :ℂ:=
  (Icc δ R).indicator (fun x=>(2*Real.pi*I)*(_ak α x:ℂ)/(z-(x:ℂ))) (α+u)
theorem _mU {α:ℝ} (hα:0≤α) :
    Tendsto (_aH α) (𝓝 (0:ℝ)) (𝓝 α) :=by
  have h:Continuous (_aH α) :=by unfold _aH; fun_prop
  simpa only [_aH,zero_pow (by decide:2≠0),sub_zero,Real.sqrt_sq hα] using h.tendsto 0
theorem _jY {α δ R:ℝ} {z:ℂ} (hα:0<α)
    (hδ:0<δ) (hz:0<z.im) (u:ℝ)
    (he:α+u∉_bz α) (hleft:α+u≠δ) (hright:α+u≠R) :
    Tendsto (fun y=>_bq α δ R z y u) (𝓝[>] (0:ℝ))
      (𝓝 (_cc α δ R z u)) :=by
  have ht:= ((_mU hα.le).add_const u).mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hc:Tendsto (fun y:ℝ=>y) (𝓝[>] (0:ℝ)) (𝓝 0) :=nhdsWithin_le_nhds
  by_cases hx:α+u∈Icc δ R
  · have hxi:α+u∈Ioo δ R:= ⟨lt_of_le_of_ne hx.1 hleft.symm,lt_of_le_of_ne hx.2 hright⟩
    have hev:=ht.eventually (isOpen_Ioo.mem_nhds hxi)
    have hl:=_in hα (hδ.trans_le hx.1) he hz ht hc self_mem_nhdsWithin
    rw [_cc,indicator_of_mem hx]
    apply hl.congr'
    filter_upwards [hev] with y hy
    simp only [_bq,indicator_of_mem (show _aH α y+u∈Icc δ R from ⟨hy.1.le,hy.2.le⟩)]
  · have hev:=ht.eventually (isClosed_Icc.isOpen_compl.mem_nhds hx)
    rw [_cc,indicator_of_notMem hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with y hy
    simp only [_bq,indicator_of_notMem hy]
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
theorem _jV {α δ R y:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hy:0<y) (hyz:y<z.im) :
    Integrable (_bq α δ R z y) :=by
  have hi:= (_fc hα hα1 hy hyz).indicator (s:=Icc δ R) measurableSet_Icc
  exact (measurePreserving_add_left volume (_aH α y)).integrable_comp_of_integrable hi
theorem _jX {α δ R:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hδ:0<δ) (hR:0<R) (hz:0<z.im) :
    ∃ C:ℝ,0≤C∧ ∀ y:ℝ,0<y→y≤α/2→y≤1→y≤z.im/2→
      ∀ᵐ u:ℝ, ‖_bq α δ R z y u‖≤
        (Icc (-α) R).indicator (fun u=>C*(1+‖u‖^(-(1/3:ℝ)))) u:=by
  obtain ⟨C,hC,hbound⟩ :=_pa hα hα1 hδ hR hz
  refine ⟨C,hC,?_⟩
  intro y hy hyα hy1 hyz
  have ha:=_hb hα hy.le hyα
  have hne: ∀ᵐ u:ℝ,u≠0:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (0:ℝ) :volume {(0:ℝ)}=0)
  filter_upwards [hne] with u hu
  by_cases ht:_aH α y+u∈Icc δ R
  · have huK:u∈Icc (-α) R:=by constructor<;>linarith [ht.1,ht.2]
    rw [_bq,indicator_of_mem ht,indicator_of_mem huK]
    have hh:=hbound y (_aH α y+u) hy hyα hy1 hyz ht.1 ht.2 (by simpa using hu)
    simpa only [add_sub_cancel_left] using hh
  · rw [_bq,indicator_of_notMem ht,norm_zero]
    exact indicator_nonneg (fun u _=>by positivity) u
theorem _ka (α R C:ℝ) :
    Integrable ((Icc (-α) R).indicator (fun u:ℝ=>C*(1+‖u‖^(-(1/3:ℝ))))) :=by
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  apply Integrable.const_mul
  exact (continuous_const.integrableOn_Icc (a:= -α) (b:=R)).add
    ((_dR (by norm_num: (1/3:ℝ)<1)).integrableOn_isCompact isCompact_Icc)
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
theorem _jZ {α δ R:ℝ} {z:ℂ}
    (hα:0<α) (hδ:0<δ) (hz:0<z.im) :
    ∀ᵐ u:ℝ,Tendsto (fun y=>_bq α δ R z y u) (𝓝[>] (0:ℝ))
      (𝓝 (_cc α δ R z u)) :=by
  let E:=_bz α ∪ {δ,R}
  have hE:E.Finite:= (_eL α).union (Set.toFinite _)
  have hpre: ((fun u:ℝ=>α+u) ⁻¹' E).Finite:=
    Set.Finite.preimage (fun u _ v _ h=>by linarith) hE
  have he: ∀ᵐ u:ℝ,α+u∉E:=by
    apply ae_iff.mpr
    simp only [not_not]
    exact hpre.measure_zero volume
  filter_upwards [he] with u hu
  have hex:α+u∉_bz α:=fun h=>hu (Or.inl h)
  have hl:α+u≠δ:=by intro h; exact hu (Or.inr (by simp [h]))
  have hr:α+u≠R:=by intro h; exact hu (Or.inr (by simp [h]))
  exact _jY hα hδ hz u hex hl hr
theorem _jW {α δ R:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hδ:0<δ) (hR:0<R) (hz:0<z.im) :
    Tendsto (fun y=>∫ u:ℝ,_bq α δ R z y u) (𝓝[>] (0:ℝ))
      (𝓝 (∫ u:ℝ,_cc α δ R z u)) :=by
  obtain ⟨C,hC,hbound⟩ :=_jX hα hα1 hδ hR hz
  have hev: ∀ᶠ y:ℝ in 𝓝[>] (0:ℝ),0<y∧y≤α/2∧y≤1∧y≤z.im/2:=by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity: (0:ℝ)<α/2)),
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1)),
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity: (0:ℝ)<z.im/2))] with y hy hya hy1 hyz
    exact ⟨hy,hya.le,hy1.le,hyz.le⟩
  apply tendsto_integral_filter_of_dominated_convergence
    ((Icc (-α) R).indicator (fun u:ℝ=>C*(1+‖u‖^(-(1/3:ℝ)))))
  · filter_upwards [hev] with y hy
    exact (_jV hα hα1 hy.1 (by linarith [hy.2.2.2])).aestronglyMeasurable
  · filter_upwards [hev] with y hy
    exact hbound y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
  · exact _ka α R C
  · exact _jZ hα hδ hz
theorem _oY {α δ R:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hδ:0<δ) (hR:0<R) (hz:0<z.im) :
    Tendsto (fun y=>∫ x in Icc δ R,_aO α y z x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in Icc δ R,(2*Real.pi*I)*(_ak α x:ℂ)/(z-(x:ℂ)))) :=by
  have hl:=_jW hα hα1 hδ hR hz
  have h1 (y:ℝ) : (∫ u:ℝ,_bq α δ R z y u)=
      ∫ x in Icc δ R,_aO α y z x:=by
    unfold _bq
    rw [integral_add_left_eq_self,integral_indicator measurableSet_Icc]
  have h2: (∫ u:ℝ,_cc α δ R z u)=
      ∫ x in Icc δ R,(2*Real.pi*I)*(_ak α x:ℂ)/(z-(x:ℂ)) :=by
    unfold _cc
    rw [integral_add_left_eq_self,integral_indicator measurableSet_Icc]
  simpa only [h1,h2] using hl
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
theorem _ik {z:ℂ} {c:ℝ} (hz:0<z.im)
    (hc:0≤c) (hcz:c≤z.im/2) (A:ℂ) (x:ℝ) :
    ‖_bC A z x c‖≤4*‖A‖/z.im:=by
  obtain ⟨hp,hm⟩ :=_he hz hc hcz x
  have hp0:0<‖(x:ℂ)+c*I-z‖ :=lt_of_lt_of_le (by positivity) hp
  have hm0:0<‖(x:ℂ)-c*I-z‖ :=lt_of_lt_of_le (by positivity) hm
  unfold _bC
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_div,Complex.norm_conj]
  have h1: ‖A‖/‖(x:ℂ)+c*I-z‖≤2*‖A‖/z.im:=by
    apply (div_le_div_iff₀ hp0 hz).mpr
    nlinarith [norm_nonneg A]
  have h2: ‖A‖/‖(x:ℂ)-c*I-z‖≤2*‖A‖/z.im:=by
    apply (div_le_div_iff₀ hm0 hz).mpr
    nlinarith [norm_nonneg A]
  calc
    _≤2*‖A‖/z.im+2*‖A‖/z.im:=add_le_add h1 h2
    _=_:=by ring
theorem _oC {α δ R:ℝ}
    (hα:0<α) (hα1:α≤1) (hδ:0<δ) :
    ∃ C:ℝ,0≤C∧ ∀ x y:ℝ, -R≤x→x≤ -δ→0≤y→y≤1→
      ‖_af α ((x:ℂ)+y*I)‖≤C:=by
  let K:Set (ℝ×ℝ) :=Icc (-R) (-δ) ×ˢ Icc 0 1
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have hc:ContinuousOn (fun p:ℝ×ℝ=>_af α ((p.1:ℂ)+p.2*I)) K:=by
    intro p hp
    have hn: ((p.1:ℂ)+p.2*I).re<0:=by simp only [Complex.add_re,Complex.ofReal_re,
      Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]; linarith [hp.1.2]
    have hf:ContinuousAt (fun p:ℝ×ℝ=>(p.1:ℂ)+p.2*I) p:=by fun_prop
    exact (((_or hα hα1) _ (Or.inr (Or.inl hn))).continuousAt.comp (f:=fun p:ℝ×ℝ=>(p.1:ℂ)+p.2*I) hf).continuousWithinAt
  obtain ⟨C,hC⟩ :=hK.exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x y hxR hxδ hy0 hy1
  exact (hC (x,y) ⟨⟨hxR,hxδ⟩,⟨hy0,hy1⟩⟩).trans (le_max_left _ _)
theorem _pe {α:ℝ} {z:ℂ}
    (hα:0<α) (hz:0<z.im) :
    ∃ δ C:ℝ,0<δ∧0≤C∧ ∀ x y:ℝ, |x|<δ→0<y→y<δ→y≤z.im/2→x≠0→
      ‖_aO α y z x‖≤C/Real.sqrt |x| :=by
  obtain ⟨ε,A,hε,hA,hbound⟩ :=_ic hα
  refine ⟨ε/3,4*A/z.im,by positivity,by positivity,?_⟩
  intro x y hx hy hyδ hyz hxn
  have hn: ‖(x:ℂ)+y*I‖<ε:=by
    have hh:=norm_add_le (x:ℂ) ((y:ℂ)*I)
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy] at hh
    linarith
  have hs:0<((x:ℂ)+y*I).im:=by simpa using hy
  have hm:=hbound _ hs hn
  have hre: |x|≤‖(x:ℂ)+y*I‖ :=by simpa using Complex.abs_re_le_norm ((x:ℂ)+y*I)
  have hsqrt:0<Real.sqrt |x| :=Real.sqrt_pos.mpr (abs_pos.mpr hxn)
  have hm': ‖_af α ((x:ℂ)+y*I)‖≤A/Real.sqrt |x| :=
    hm.trans (div_le_div_of_nonneg_left hA hsqrt (Real.sqrt_le_sqrt hre))
  have hk:=_ik hz hy.le hyz
    (_af α ((x:ℂ)+y*I)) x
  change ‖_bC (_af α ((x:ℂ)+y*I)) z x y‖≤_
  calc
    _≤4*‖_af α ((x:ℂ)+y*I)‖/z.im:=hk
    _≤4*(A/Real.sqrt |x|)/z.im:=div_le_div_of_nonneg_right (by linarith) hz.le
    _=_:=by ring
theorem _pb {α:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) {x y:ℝ} (hy:0<y)
    (hx:256≤|x|) (hxz:2*|z.re|≤|x|) :
    ‖_aO α y z x‖≤8/|x|^2:=by
  have hx0:0< |x| :=by linarith
  have hsn: |x|≤‖(x:ℂ)+y*I‖ :=by simpa using Complex.abs_re_le_norm ((x:ℂ)+y*I)
  have hM:=_dO hα hα1 (by simpa using hy) (hx.trans hsn)
  have hM': ‖_af α ((x:ℂ)+y*I)‖≤2/|x| :=
    hM.trans (div_le_div_of_nonneg_left (by norm_num) hx0 hsn)
  have hdiff: |x|/2≤|x-z.re| :=by
    have hh:=abs_add_le (x-z.re) z.re
    rw [sub_add_cancel] at hh
    linarith
  have hp: |x|/2≤‖(x:ℂ)+y*I-z‖ :=by
    have hh:=Complex.abs_re_le_norm ((x:ℂ)+y*I-z)
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] at hh
    exact hdiff.trans hh
  have hm: |x|/2≤‖(x:ℂ)-y*I-z‖ :=by
    have hh:=Complex.abs_re_le_norm ((x:ℂ)-y*I-z)
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero] at hh
    exact hdiff.trans hh
  have bound (d:ℝ) (hd: |x|/2≤d) : ‖_af α ((x:ℂ)+y*I)‖/d≤4/|x|^2:=by
    have hd0:0<d:=lt_of_lt_of_le (by positivity) hd
    calc
      _≤ (2/|x|)/(|x|/2) :=div_le_div₀ (by positivity) hM' (by positivity) hd
      _=_:=by field_simp; ring
  unfold _aO
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_div,Complex.norm_conj]
  have h1:=bound _ hp
  have h2:=bound _ hm
  calc
    _≤4/|x|^2+4/|x|^2:=add_le_add h1 h2
    _=_:=by ring
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
def _ci (α δ R:ℝ) (z:ℂ) (y x:ℝ) :ℂ:=
  (Icc δ R)ᶜ.indicator (_aO α y z) x
theorem _nm (δ:ℝ) :
    IntegrableOn (fun x:ℝ=>1/Real.sqrt |x|) (Icc (-δ) δ) :=by
  have hi:= (_dR (by norm_num: (1/2:ℝ)<1)).integrableOn_isCompact
    (k:=Icc (-δ) δ) isCompact_Icc
  convert hi using 1
  funext x
  rw [Real.norm_eq_abs,_aF (abs_nonneg x)]
  exact one_div _
theorem _mM {α:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hz:0<z.im) :
    ∃ δ R:ℝ,0<δ∧0<R∧δ<R∧ ∃ B:ℝ→ℝ,Integrable B∧
      (∀ x,0≤B x) ∧ ∀ᶠ y:ℝ in 𝓝[>] (0:ℝ),
        ∀ᵐ x:ℝ, ‖_ci α δ R z y x‖≤B x:=by
  obtain ⟨ε,A,hε,hA,hzero⟩ :=_pe hα hz
  let δ:=min (ε/2) 1
  let R:=257+2*|z.re|+δ
  have hδ:0<δ:=by dsimp [δ]; positivity
  have hδε:δ<ε:= (min_le_left _ _).trans_lt (by linarith)
  have hR:0<R:=by dsimp [R]; positivity
  have hδR:δ<R:=by dsimp [R]; linarith [abs_nonneg z.re]
  obtain ⟨C,hC,hneg⟩ :=_oC (R:=R) hα hα1 hδ
  let D:=4*C/z.im
  have hD:0≤D:=by dsimp [D]; positivity
  let B:=fun x:ℝ=>(Icc (-δ) δ).indicator (fun x=>A/Real.sqrt |x|) x+
    (Icc (-R) R).indicator (fun _=>D) x+16/(1+x^2)
  have hB0 (x:ℝ) :0≤B x:=by
    dsimp [B]
    exact add_nonneg (add_nonneg (indicator_nonneg (fun _ _=>by positivity) x)
      (indicator_nonneg (fun _ _=>hD) x)) (by positivity)
  have hBI:Integrable B:=by
    have h1:Integrable ((Icc (-δ) δ).indicator (fun x:ℝ=>A/Real.sqrt |x|)) :=by
      apply IntegrableOn.integrable_indicator _ measurableSet_Icc
      change Integrable (fun x:ℝ=>A/Real.sqrt |x|) (volume.restrict (Icc (-δ) δ))
      simpa only [mul_one_div] using (_nm δ).const_mul A
    have h2:Integrable ((Icc (-R) R).indicator (fun _:ℝ=>D)) :=
      continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
    have h3:Integrable (fun x:ℝ=>16/(1+x^2)) :=by
      simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul 16
    exact (h1.add h2).add h3
  refine ⟨δ,R,hδ,hR,hδR,B,hBI,hB0,?_⟩
  have hev: ∀ᶠ y:ℝ in 𝓝[>] (0:ℝ),0<y∧y<ε∧y≤1∧y≤z.im/2:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hε),
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1)),
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity: (0:ℝ)<z.im/2))] with y hy hyε hy1 hyz
    exact ⟨hy,hyε,hy1.le,hyz.le⟩
  filter_upwards [hev] with y hy
  have hne: ∀ᵐ x:ℝ,x≠0:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (0:ℝ) :volume {(0:ℝ)}=0)
  filter_upwards [hne] with x hx0
  by_cases hx:x∈Icc δ R
  · rw [_ci,indicator_of_notMem (by simpa using hx),norm_zero]
    exact hB0 x
  · rw [_ci,indicator_of_mem hx]
    by_cases hsmall: |x|≤δ
    · have hmem:x∈Icc (-δ) δ:=abs_le.mp hsmall
      have hb:=hzero x y (hsmall.trans_lt hδε) hy.1 hy.2.1 hy.2.2.2 hx0
      dsimp [B]
      rw [indicator_of_mem hmem]
      have hn1:=indicator_nonneg (s:=Icc (-R) R) (fun _ _=>hD) x
      have hn2:0≤16/(1+x^2) :=by positivity
      linarith
    · by_cases hmid: |x|≤R
      · have hxneg:x≤ -δ:=by
          have habs:=abs_le.mp hmid
          rcases le_total x 0 with hn | hp
          · rw [abs_of_nonpos hn] at hsmall
            linarith
          · exact False.elim (hx ⟨by rw [abs_of_nonneg hp] at hsmall; linarith,habs.2⟩)
        have hm:=hneg x y (abs_le.mp hmid).1 hxneg hy.1.le hy.2.2.1
        have hk:=_ik hz hy.1.le hy.2.2.2
          (_af α ((x:ℂ)+y*I)) x
        have hd: ‖_aO α y z x‖≤D:=hk.trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hz.le)
        dsimp [B]
        rw [indicator_of_mem (show x∈Icc (-R) R from abs_le.mp hmid)]
        have hn1:=indicator_nonneg (s:=Icc (-δ) δ) (fun x _=>show 0≤A/Real.sqrt |x| by positivity) x
        have hn2:0≤16/(1+x^2) :=by positivity
        linarith
      · have hlarge:256≤|x| :=by dsimp [R] at hmid; linarith [abs_nonneg z.re]
        have hxz:2*|z.re|≤|x| :=by dsimp [R] at hmid; linarith
        have hk:=_pb hα hα1 hy.1 hlarge hxz
        have hs:1≤x^2:=by nlinarith [sq_abs x]
        have ht:8/|x|^2≤16/(1+x^2) :=by
          rw [sq_abs]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          nlinarith
        dsimp [B]
        have hn1:=indicator_nonneg (s:=Icc (-δ) δ) (fun x _=>show 0≤A/Real.sqrt |x| by positivity) x
        have hn2:=indicator_nonneg (s:=Icc (-R) R) (fun _ _=>hD) x
        linarith
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
theorem _pd {α x:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hx:x<0) (hz:0<z.im) :
    Tendsto (fun y:ℝ=>_aO α y z x) (𝓝[>] (0:ℝ)) (𝓝 0) :=by
  have hc:Tendsto (fun y:ℝ=>y) (𝓝[>] (0:ℝ)) (𝓝 0) :=nhdsWithin_le_nhds
  have hcc:=Complex.continuous_ofReal.continuousAt.tendsto.comp hc
  have hp:Tendsto (fun y:ℝ=>(x:ℂ)+y*I) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)) :=by
    simpa only [Function.comp_def,Complex.ofReal_zero,zero_mul,add_zero] using
      (hcc.mul_const I).const_add (x:ℂ)
  have hM:= (_hZ hα hα1 hx).continuousAt.tendsto.comp hp
  have hi:=Complex.continuous_im.continuousAt.tendsto.comp hM
  rw [_eY α hx,_hD hα hα1 hx] at hi
  have hv:=hcc.mul hM
  simp only [Complex.ofReal_zero,zero_mul] at hv
  have hl:=_im (t:=fun _:ℝ=>x) hz tendsto_const_nhds hc hi hv
  simpa only [Function.comp_def,Complex.ofReal_zero,mul_zero,zero_div,_aO,_bC] using hl
theorem _pc {α:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hz:0<z.im) :
    ∀ᵐ x:ℝ,Tendsto (fun y:ℝ=>_aO α y z x) (𝓝[>] (0:ℝ))
      (𝓝 ((2*Real.pi*I)*(_ak α x:ℂ)/(z-(x:ℂ)))) :=by
  have he: ∀ᵐ x:ℝ,x∉_bz α:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using (_eL α).measure_zero volume
  filter_upwards [he] with x hx
  have hx0:x≠0:=by intro h; exact hx (Or.inl (by simp [h]))
  rcases lt_or_gt_of_ne hx0 with hn | hp
  · have hd:_ak α x=0:=by simp [_ak,not_lt.mpr hn.le]
    simpa only [hd,Complex.ofReal_zero,mul_zero,zero_div] using
      _pd hα hα1 hn hz
  · exact _in hα hp hx hz tendsto_const_nhds
      nhdsWithin_le_nhds self_mem_nhdsWithin
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
theorem _nC:Measurable _ay:=by
  unfold _ay
  exact (_dC.comp (by fun_prop)).div_const _
theorem _mw:Measurable _ba:=by
  unfold _ba
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) _dC
  exact (by fun_prop:Measurable (fun m:ℝ=>m^ (-(1/2:ℝ)))).mul
    (_dC.comp measurable_inv)
theorem _kQ (b:ℝ) :Measurable (_aL b) :=by
  have hm:Measurable (fun p:ℝ × ℝ=>_ay (p.1 - b*Real.cos p.2)) :=
    _nC.comp (by fun_prop)
  have h:=hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 Real.pi))
  have he:_aL b= (fun w:ℝ=>Real.pi⁻¹* ∫ θ in Ioc (0:ℝ) Real.pi,
      _ay (w - b*Real.cos θ)) :=by
    funext w
    unfold _aL
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [he]
  exact h.measurable.const_mul _
theorem _kv (b:ℝ) :Measurable (_bx b) :=by
  let f:ℝ→ℝ→ℝ:=fun w u=>_ba ((w-u)^2/16) / Real.sqrt (u^2-b^2)
  have hf:Measurable (Function.uncurry f) :=
    (_mw.comp (by fun_prop)).div (by fun_prop)
  have hL:Measurable (fun p:ℝ × ℝ=> (Ioc b p.1).indicator (f p.1) p.2) :=by
    simp only [indicator_apply,mem_Ioc]
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)) hf measurable_const
  have hR:Measurable (fun p:ℝ × ℝ=> (Ioc p.1 b).indicator (f p.1) p.2) :=by
    simp only [indicator_apply,mem_Ioc]
    exact Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) hf measurable_const
  have hl:= (hL.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  have hr:= (hR.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  simp only [integral_indicator measurableSet_Ioc] at hl hr
  exact (hl.sub hr).const_mul _
theorem _cl (α:ℝ) :Measurable (_ak α) :=by
  have hr:Measurable (_an α) :=by unfold _an; fun_prop
  unfold _ak
  apply Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_eq_fun measurable_id measurable_const).compl)
  · apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
    · exact ((_be _).comp hr).div (by fun_prop)
    · exact ((((_kQ _).comp hr).const_mul 2).sub
        ((_be _).comp hr) |>.add
        (((_kv _).comp hr).const_mul 2)).div (by fun_prop)
  · exact measurable_const
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
def _cf (b R:ℝ) :ℝ:=
  _bT b* (2:ℝ) ^ (1/2:ℝ) + ((R+1)/Real.pi)*_bG b
theorem _lk {b R:ℝ} (hb:0<b) (hR:0≤R) :
    0≤_cf b R:=by
  have he:=_cz hb
  have hw:=_gv hb
  unfold _cf
  positivity
theorem _kK {b R w:ℝ} (hb:0<b) (hw:b<w)
    (hne:w≠b+4) (hR:w-b≤R) :
    ‖_au b (w:ℂ)‖ ≤_cf b R:=by
  have hRp:0≤R:=by linarith
  have hc:= (_fU hb hw hne).comp (_cN w)
  have hcn:=continuous_norm.continuousAt.tendsto.comp hc
  simp only [Function.comp_def] at hcn
  apply le_of_tendsto hcn
  by_cases hd:w-b<2
  · have hdlim:Tendsto (fun n=> ‖_aJ w n - (b:ℂ)‖) atTop (𝓝 (w-b)) :=by
      have ht:= (show Continuous (fun z:ℂ=> ‖z-(b:ℂ)‖) by fun_prop).continuousAt.tendsto.comp
        ((_cN w).mono_right nhdsWithin_le_nhds)
      simpa only [Function.comp_def, ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hw)] using ht
    filter_upwards [hdlim.eventually (Iio_mem_nhds hd)] with n hn
    have he:=_ep hb (_cM w n)
      (by rw [_bW]; linarith) (le_of_lt hn)
    have hp:=Real.rpow_le_rpow (norm_nonneg (_aJ w n-(b:ℂ))) (le_of_lt hn)
      (by norm_num: (0:ℝ) ≤1/2)
    have hh:=mul_le_mul_of_nonneg_left hp (_cz hb)
    have hnon:0≤ ((R+1)/Real.pi)*_bG b:=
      mul_nonneg (div_nonneg (by linarith) Real.pi_pos.le) (_gv hb)
    unfold _cf
    linarith
  · apply Eventually.of_forall
    intro n
    have hlow:2≤ ‖_aJ w n-(b:ℂ)‖ :=by
      have ht:=Complex.re_le_norm (_aJ w n-(b:ℂ))
      simp only [Complex.sub_re,_bW,Complex.ofReal_re] at ht
      linarith
    have hn: (1:ℝ)/((n:ℝ)+1) ≤1:=by
      apply (div_le_iff₀ (by positivity:0< (n:ℝ)+1)).mpr
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have hhigh: ‖_aJ w n-(b:ℂ)‖ ≤R+1:=by
      have he:_aJ w n-(b:ℂ) = ((w-b:ℝ) :ℂ) -
          Complex.I* ((1/((n:ℝ)+1) :ℝ) :ℂ) :=by unfold _aJ; push_cast; ring
      rw [he]
      apply (norm_sub_le _ _).trans
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hw),norm_mul,
        Complex.norm_I,one_mul,abs_of_nonneg (by positivity:0≤ (1:ℝ)/((n:ℝ)+1))]
      linarith
    have he:=_fW hb (_cM w n)
      (by rw [_bW]; linarith) hlow hhigh
    have hnon:0≤_bT b* (2:ℝ) ^ (1/2:ℝ) :=
      mul_nonneg (_cz hb) (by positivity)
    unfold _cf
    linarith
theorem _ku {b R w:ℝ} (hb:0<b) (hw:b<w)
    (hne:w≠b+4) (hR:w-b≤R) :
    _bx b w≤_cf b R / Real.pi^2:=by
  have hn:=_kK hb hw hne hR
  rw [_fV hb hw] at hn
  simp only [norm_mul,Complex.norm_I,one_mul] at hn
  have hr:=Complex.re_le_norm (_bL b w)
  rw [_iF hb hw hne] at hr
  apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
  nlinarith
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AperyMoments
theorem _pV {α:ℝ} (hα:0<α) :
    ∃ ε C:ℝ,0<ε∧0≤C∧ ∀ x:ℝ,0<x→x<ε→x ∉ _bz α→
      _ak α x≤C / Real.sqrt x:=by
  obtain ⟨ε,C,hε,hC,hbound⟩ :=_ic hα
  refine ⟨ε,C/Real.pi,hε,div_nonneg hC Real.pi_pos.le,?_⟩
  intro x hx hxε he
  let:=_jo x
  have hl:= (_ib hα hx he).neg
  simp only [neg_mul,neg_neg] at hl
  have hnx:= (_bF hx).mono_left
    (nhdsWithin_le_nhds (s:= {s:ℂ | 0<s.im}))
  have hr:= (tendsto_const_nhds (x:=C)).div (Real.continuous_sqrt.continuousAt.tendsto.comp hnx)
    (ne_of_gt (Real.sqrt_pos.mpr hx))
  have hi:Real.pi*_ak α x≤C / Real.sqrt x:=
    le_of_tendsto_of_tendsto hl hr (by
      filter_upwards [self_mem_nhdsWithin,hnx.eventually (Iio_mem_nhds hxε)] with s hs hsn
      exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (hbound s hs hsn)))
  have hi':= (le_div_iff₀ (Real.sqrt_pos.mpr hx)).mp hi
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hx),le_div_iff₀ Real.pi_pos]
  nlinarith
theorem _pS {α δ:ℝ} (hα:0<α) (hδ:0<δ) :
    ∃ C:ℝ,0≤C∧ ∀ x ∈ Icc δ 64,x ∉ _bz α→
      _ak α x≤C:=by
  let b:=2*Real.sqrt α
  let R:=8+α/Real.sqrt δ
  let T:=_cu b
  let J:=_cf b R/Real.pi^2
  let C:= (2*(T+J))/Real.sqrt δ+T/Real.sqrt δ
  have hb:0<b:=by dsimp [b]; positivity
  have hR:0≤R:=by dsimp [R]; positivity
  have hT:0≤T:=_kP hb
  have hJ:0≤J:=div_nonneg (_lk hb hR) (sq_nonneg _)
  have hC:0≤C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x hx he
  have hxp:0<x:=hδ.trans_le hx.1
  have hxs:Real.sqrt δ≤Real.sqrt x:=Real.sqrt_le_sqrt hx.1
  have hsp:0<Real.sqrt δ:=Real.sqrt_pos.mpr hδ
  have hn:x≠α:=by intro heq; exact he (Or.inl (by simp [heq]))
  have hw:=_cP hα.le hxp hn
  have hne:_an α x≠b+4:=by
    intro heq
    exact he (Or.inr ⟨hxp,heq⟩)
  have ht:=_fX hb hw
  have hh:=_fn hb.le hw
  have hx8:Real.sqrt x≤8:=by
    have hs:=Real.sq_sqrt hxp.le
    have hp:=Real.sqrt_nonneg x
    nlinarith [hx.2]
  have hwr:_an α x - b≤R:=by
    have hd:=div_le_div_of_nonneg_left hα.le hsp hxs
    unfold _an
    dsimp [R]
    linarith
  have hj:=_ku hb hw hne hwr
  rw [_ak,if_pos ⟨hxp,hn⟩]
  dsimp only
  by_cases hαx:α<x
  · rw [if_pos hαx]
    have hfirst:_ah b (_an α x)/Real.sqrt x≤T/Real.sqrt δ:=
      (div_le_div_of_nonneg_right (hh.trans ht) (Real.sqrt_nonneg x)).trans
        (div_le_div_of_nonneg_left hT hsp hxs)
    have hnon:0≤2*(T+J)/Real.sqrt δ:=by positivity
    change _≤C
    dsimp [C]
    linarith
  · rw [if_neg hαx]
    have hnum:2*_aL b (_an α x) - _ah b (_an α x) +
        2*_bx b (_an α x) ≤2*(T+J) :=by
      have hn':=_bw b (_an α x)
      change _aL b (_an α x) ≤T at ht
      change _bx b (_an α x) ≤J at hj
      linarith
    have hfirst:= (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg x)).trans
      (div_le_div_of_nonneg_left (show 0≤2*(T+J) by positivity) hsp hxs)
    have hnon:0≤T/Real.sqrt δ:=by positivity
    change _≤C
    dsimp [C]
    linarith
end AperyMoments
end
noncomputable section
open Set MeasureTheory Filter
namespace AperyMoments
theorem _dk {α:ℝ} (hα:0<α) (hα1:α≤1) :
    Integrable (_ak α) :=by
  obtain ⟨ε,A,hε,hA,hnear⟩ :=_pV hα
  let δ:=min (ε/2) 1
  have hδ:0<δ:=by dsimp [δ]; positivity
  have hδε:δ<ε:= (min_le_left (ε/2) 1).trans_lt (by linarith)
  have hδ64:δ≤64:= (min_le_right (ε/2) 1).trans (by norm_num)
  obtain ⟨B,hB,hfar⟩ :=_pS hα hδ
  have he: ∀ᵐ x:ℝ ∂volume,x ∉ _bz α:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using (_eL α).measure_zero volume
  have hipow:IntegrableOn (fun x:ℝ=>x^ (-(1/2:ℝ))) (Ioo 0 δ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hiNear:IntegrableOn (_ak α) (Ioo 0 δ) :=by
    apply (hipow.const_mul A).mono' (_cl α).aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae he,self_mem_ae_restrict measurableSet_Ioo] with x hex hx
    rw [Real.norm_eq_abs,abs_of_nonneg (_cm hα.le x)]
    have hh:=hnear x hx.1 (hx.2.trans hδε) hex
    simpa only [div_eq_mul_inv, ←_aF hx.1.le] using hh
  have hiFar:IntegrableOn (_ak α) (Icc δ 64) :=by
    have hic:IntegrableOn (fun _:ℝ=>B) (Icc δ 64) :=continuous_const.integrableOn_Icc
    apply hic.mono' (_cl α).aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae he,self_mem_ae_restrict measurableSet_Icc] with x hex hx
    rw [Real.norm_eq_abs,abs_of_nonneg (_cm hα.le x)]
    exact hfar x hx hex
  have hset:Ioo (0:ℝ) δ ∪ Icc δ 64=Ioc 0 64:=by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact ⟨hx.1,hx.2.le.trans hδ64⟩
      · exact ⟨hδ.trans_le hx.1,hx.2⟩
    · intro hx
      by_cases hh:x<δ
      · exact Or.inl ⟨hx.1,hh⟩
      · exact Or.inr ⟨le_of_not_gt hh,hx.2⟩
  have hi:IntegrableOn (_ak α) (Ioc 0 64) :=by
    rw [←hset]
    exact hiNear.union hiFar
  have hz: ∀ x:ℝ,x ∉ Ioc 0 64→_ak α x=0:=by
    intro x hx
    by_cases hx0:x=0
    · subst x
      simp [_ak]
    · apply _dY hα hα1
      intro hmem
      exact hx ⟨lt_of_le_of_ne hmem.1 (Ne.symm hx0),hmem.2⟩
  have hid:_ak α= (Ioc 0 64).indicator (_ak α) :=by
    funext x
    by_cases hx:x ∈ Ioc 0 64
    · simp [hx]
    · simp [hx,hz x hx]
  rw [hid]
  exact hi.integrable_indicator measurableSet_Ioc
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
theorem _pW {α:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hz:z.im≠0) :
    Integrable (_aq (_ak α) z) :=by
  apply _bU (_cl α)
    (_dk hα hα1) (abs_pos.mpr hz)
  intro t _
  simpa using Complex.abs_im_le_norm (z-(t:ℂ))
theorem _oZ {α:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hz:0<z.im) :
    Tendsto (fun y:ℝ=>∫ x:ℝ,_aO α y z x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x:ℝ,(2*Real.pi*I)*(_ak α x:ℂ)/(z-(x:ℂ)))) :=by
  obtain ⟨δ,R,hδ,hR,_,B,hBI,_,hbound⟩ :=_mM hα hα1 hz
  have hsmall: ∀ᶠ y:ℝ in 𝓝[>] (0:ℝ),0<y∧y<z.im:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hz)] with y hy hyz
    exact ⟨hy,hyz⟩
  have hout:Tendsto (fun y=>∫ x:ℝ,_ci α δ R z y x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x:ℝ,(Icc δ R)ᶜ.indicator
        (fun x=>(2*Real.pi*I)*(_ak α x:ℂ)/(z-(x:ℂ))) x)) :=by
    apply tendsto_integral_filter_of_dominated_convergence B
    · filter_upwards [hsmall] with y hy
      exact ((_fc hα hα1 hy.1 hy.2).indicator
        (s:= (Icc δ R)ᶜ) measurableSet_Icc.compl).aestronglyMeasurable
    · exact hbound
    · exact hBI
    · filter_upwards [_pc hα hα1 hz] with x hx
      by_cases he:x∈(Icc δ R)ᶜ
      · simpa only [_ci,indicator_of_mem he] using hx
      · simp only [_ci,indicator_of_notMem he]
        exact tendsto_const_nhds
  simp only [_ci,integral_indicator measurableSet_Icc.compl] at hout
  have hin:=_oY hα hα1 hδ hR hz
  have hsum:=hin.add hout
  have hKI:Integrable (fun x:ℝ=>(2*Real.pi*I)*(_ak α x:ℂ)/(z-(x:ℂ))) :=by
    simpa only [_aq,mul_div_assoc] using
      (_pW hα hα1 hz.ne').const_mul (2*Real.pi*I)
  rw [integral_add_compl measurableSet_Icc hKI] at hsum
  apply hsum.congr'
  filter_upwards [hsmall] with y hy
  exact integral_add_compl measurableSet_Icc (_fc hα hα1 hy.1 hy.2)
theorem _ot {α:ℝ} {z:ℂ}
    (hα:0<α) (hα1:α≤1) (hz:0<z.im) :
    _af α z=_aj (_ak α) z:=by
  have hl:=_oZ hα hα1 hz
  have hc:Tendsto (fun y:ℝ=>∫ x:ℝ,_aO α y z x) (𝓝[>] (0:ℝ))
      (𝓝 ((2*Real.pi*I)*_af α z)) :=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hz)] with y hy hyz
    exact (_oX hα hα1 hy hyz).symm
  have he:=tendsto_nhds_unique hc hl
  have he': (2*Real.pi*I)*_af α z=
      (2*Real.pi*I)*_aj (_ak α) z:=by
    simpa only [_aj,_aq,mul_div_assoc,integral_const_mul] using he
  exact mul_left_cancel₀ (by exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) he'
end AperyMoments
end
noncomputable section
open Polynomial
open scoped BigOperators
namespace AperyMoments
theorem _jv (N r:ℕ) (hr:r≤N) :
    (∑ k ∈ Finset.range (r+1),
      C ((-1:ℝ)^k*r.choose k) *X^k* (1+X)^(N-k)) =
        (1+X:Polynomial ℝ)^(N-r) :=by
  have hbin:=add_pow (-X:Polynomial ℝ) (1+X) r
  have hsum: (∑ k ∈ Finset.range (r+1),
      C ((-1:ℝ)^k*r.choose k) *X^k* (1+X)^(N-k)) =
      (1+X)^(N-r) * (∑ k ∈ Finset.range (r+1),
        (-X)^k* (1+X)^(r-k) * (r.choose k:Polynomial ℝ)) :=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkr:k≤r:=by simpa using Finset.mem_range.mp hk
    have he:N-k= (N-r)+(r-k) :=by omega
    rw [he,pow_add,neg_pow]
    simp only [map_mul,map_pow,map_neg,map_one,C_eq_natCast]
    ring
  rw [hsum, ←hbin]
  have he: (-X:Polynomial ℝ)+(1+X)=1:=by ring
  rw [he,one_pow,mul_one]
theorem _ju (N r:ℕ) (hr:r≤N) :
    (∑ k ∈ Finset.range (r+1), (-1:ℝ)^k*r.choose k* (N-k).choose (r-k)) =
      ((N-r).choose r:ℝ) :=by
  have h:=congrArg (fun p:Polynomial ℝ=>p.coeff r) (_jv N r hr)
  rw [finsetSum_coeff,coeff_one_add_X_pow] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkr:k≤r:=by simpa using Finset.mem_range.mp hk
  simp only [mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_pos hkr,coeff_one_add_X_pow]
end AperyMoments
end
noncomputable section
open scoped BigOperators
namespace AperyMoments
def _aY (m:ℕ) (α:ℝ) :ℝ:=
  ∑ j ∈ Finset.range (m+1), ((2*m).choose (2*j) :ℝ) *
    (j.centralBinom:ℝ)^2*α^(m-j) * ((m-j).centralBinom:ℝ)
theorem _qX (n r k:ℕ) (hr:r≤n) (hk:k≤r) :
    (2*n-k).choose k* (2*(n-k)).choose (2*(n-r)) * (r-k).centralBinom=
      (2*n-r).choose r*r.choose k* (2*n-k).choose (r-k) :=by
  have h1:=Nat.choose_mul (n:=2*n-k) (k:=2*r-k) (s:=k) (by omega)
  have h2:=Nat.choose_mul (n:=2*r-k) (k:=r) (s:=k) hk
  have h3:=Nat.choose_mul (n:=2*n-k) (k:=2*r-k) (s:=r-k) (by omega)
  have hs1: (2*(n-k)).choose (2*(n-r)) = (2*(n-k)).choose (2*(r-k)) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hs2: (2*r-k).choose r= (2*r-k).choose (r-k) :=
    Nat.choose_symm_of_eq_add (by omega)
  have e1:2*n-k-k=2*(n-k) :=by omega
  have e2:2*r-k-k=2*(r-k) :=by omega
  have e3:2*n-k-(r-k)=2*n-r:=by omega
  have e4:2*r-k-(r-k)=r:=by omega
  rw [e1,e2] at h1
  rw [e2] at h2
  rw [e3,e4] at h3
  rw [hs1,Nat.centralBinom]
  calc
    _= (2*n-k).choose (2*r-k) * ((2*r-k).choose k* (2*(r-k)).choose (r-k)) :=by rw [←h1]; ring
    _= (2*n-k).choose (2*r-k) * ((2*r-k).choose r*r.choose k) :=by rw [←h2]
    _= ((2*n-r).choose r*r.choose k) * (2*n-k).choose (r-k) :=by rw [hs2]; nlinarith [h3]
theorem _qa (n r:ℕ) (hr:r≤n) :
    n.choose r* (2*n-r).choose n= (2*n-r).choose r* (n-r).centralBinom:=by
  have h:=Nat.choose_mul (n:=2*n-r) (k:=n) (s:=r) hr
  have he:2*n-r-r=2*(n-r) :=by omega
  rw [he] at h
  simpa only [Nat.centralBinom,Nat.mul_comm] using h
theorem _rg (n:ℕ) (f:ℕ→ℕ→ℝ) :
    (∑ k ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-k+1),f k j) =
      ∑ r ∈ Finset.range (n+1), ∑ k ∈ Finset.range (r+1),f k (n-r) :=by
  change (∑ k ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-k+1), (fun a:Σ _:ℕ,ℕ=>f a.1 a.2) ⟨k,j⟩) =
    ∑ r ∈ Finset.range (n+1), ∑ k ∈ Finset.range (r+1), (fun a:Σ _:ℕ,ℕ=>f a.2 (n-a.1)) ⟨r,k⟩
  rw [←Finset.sum_sigma (Finset.range (n+1)) (fun k=>Finset.range (n-k+1)) (fun a:Σ _:ℕ,ℕ=>f a.1 a.2),
    ←Finset.sum_sigma (Finset.range (n+1)) (fun r=>Finset.range (r+1)) (fun a:Σ _:ℕ,ℕ=>f a.2 (n-a.1))]
  apply Finset.sum_bij (fun a _=> ⟨n-a.2,a.1⟩)
  · intro a ha
    simp only [Finset.mem_sigma,Finset.mem_range] at ha ⊢
    omega
  · intro a ha b hb he
    simp only [Finset.mem_sigma,Finset.mem_range] at ha hb
    have h1:=congrArg Sigma.fst he
    have h2:=congrArg Sigma.snd he
    apply Sigma.ext
    · exact h2
    · have:a.2=b.2:=by dsimp at h1; omega
      exact heq_of_eq this
  · intro b hb
    simp only [Finset.mem_sigma,Finset.mem_range] at hb
    refine ⟨⟨b.2,n-b.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma,Finset.mem_range]
      omega
    · apply Sigma.ext
      · dsimp; omega
      · rfl
  · intro a ha
    simp only [Finset.mem_sigma,Finset.mem_range] at ha
    change f a.1 a.2=f a.1 (n-(n-a.2))
    congr 1
    omega
theorem _qb (n:ℕ) (α:ℝ) :
    (∑ k ∈ Finset.range (n+1), (-α)^k* ((2*n-k).choose k:ℝ) *
      _aY (n-k) α) =_aR n α:=by
  unfold _aY _aR
  simp only [Finset.mul_sum]
  rw [_rg]
  apply Finset.sum_congr rfl
  intro r hrange
  have hr:r≤n:=by simpa using Finset.mem_range.mp hrange
  have hsum: (∑ k ∈ Finset.range (r+1),
      (-α)^k* ((2*n-k).choose k:ℝ) *
      (((2*(n-k)).choose (2*(n-r)) :ℝ) * ((n-r).centralBinom:ℝ)^2*
        α^(n-k-(n-r)) * ((n-k-(n-r)).centralBinom:ℝ))) =
      ((n-r).centralBinom:ℝ)^2* ((2*n-r).choose r:ℝ) *α^r*
        ∑ k ∈ Finset.range (r+1), (-1:ℝ)^k*r.choose k* (2*n-k).choose (r-k) :=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hkRange
    have hk:k≤r:=by simpa using Finset.mem_range.mp hkRange
    have he:n-k-(n-r)=r-k:=by omega
    have hp:α^k*α^(r-k)=α^r:=by rw [←pow_add,Nat.add_sub_of_le hk]
    have hf:=congrArg (fun a:ℕ=> (a:ℝ)) (_qX n r k hr hk)
    simp only [Nat.cast_mul] at hf
    rw [he,neg_pow]
    calc
      _= (-1:ℝ)^k*
          (((2*n-k).choose k:ℝ) * (2*(n-k)).choose (2*(n-r)) * (r-k).centralBinom) *
          ((n-r).centralBinom:ℝ)^2* (α^k*α^(r-k)) :=by ring
      _=_:=by rw [hf,hp]; ring
  rw [hsum,_ju (2*n) r (by omega)]
  have hf:=congrArg (fun a:ℕ=> (a:ℝ)) (_qa n r hr)
  simp only [Nat.cast_mul] at hf
  rw [hf]
  ring
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
def _bl (h:ℝ→ℝ) (y:ℝ) (n:ℕ) (w:ℝ) :ℂ:=
  (h w:ℂ)*((w:ℂ)/(y:ℂ))^n/(y:ℂ)
theorem _me (h:ℝ→ℝ) (y:ℝ) (n:ℕ) :
    (∫ w:ℝ,_bl h y n w)=((∫ w:ℝ,(w^n*h w:ℝ)):ℂ)/(y:ℂ)^(n+1) :=by
  have he (w:ℝ) :_bl h y n w=((w^n*h w:ℝ):ℂ)/(y:ℂ)^(n+1) :=by
    simp only [_bl,Complex.ofReal_mul,Complex.ofReal_pow,div_pow,pow_succ]
    ring
  simp_rw [he]
  rw [integral_div,integral_complex_ofReal]
theorem _gD {h:ℝ→ℝ} (hh:Measurable h) (hi:Integrable h)
    (hn: ∀w,0≤h w) {B y:ℝ} (hB:0≤B) (hy:B<y)
    (hs: ∀w,h w≠0→|w|≤B) :
    HasSum (fun n=> ((∫ w:ℝ,(w^n*h w:ℝ)):ℂ)/(y:ℂ)^(n+1)) (_aj h (y:ℂ)) :=by
  have hyp:0<y:=hB.trans_lt hy
  have hyr:B/y<1:= (div_lt_one hyp).mpr hy
  have hsum:=summable_geometric_of_lt_one (div_nonneg hB hyp.le) hyr
  have hlim (w:ℝ) :HasSum (fun n=>_bl h y n w) (_aq h (y:ℂ) w) :=by
    by_cases hw:h w=0
    · simp [_bl,_aq,hw]
    · have hratio: ‖(w:ℂ)/(y:ℂ)‖<1:=by
        rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hyp]
        exact (div_lt_one hyp).mpr ((hs w hw).trans_lt hy)
      have hh:= (hasSum_geometric_of_norm_lt_one hratio).mul_left ((h w:ℂ)/(y:ℂ))
      convert! hh using 1<;>try rfl
      · funext n; unfold _bl; ring
      · unfold _aq
        have hyc: (y:ℂ) ≠0:=by exact_mod_cast hyp.ne'
        have hd: (y:ℂ)*(1-(w:ℂ)/(y:ℂ)) = (y:ℂ)-w:=by field_simp
        rw [←hd]
        simp only [div_eq_mul_inv,mul_inv]
        ring
  have hbound (n:ℕ) (w:ℝ) : ‖_bl h y n w‖≤h w*(B/y)^n/y:=by
    by_cases hw:h w=0
    · simp [_bl,hw]
    · simp only [_bl,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hyp,abs_of_nonneg (hn w)]
      gcongr
      · exact hn w
      · exact hs w hw
  have he:=hasSum_integral_of_dominated_convergence
    (F:=fun n w=>_bl h y n w)
    (f:=_aq h (y:ℂ)) (fun n w=>h w*(B/y)^n/y)
    (fun n=> (show Measurable (_bl h y n) by
      unfold _bl
      exact ((Complex.continuous_ofReal.measurable.comp hh).mul ((by fun_prop:Measurable (fun w:ℝ=> (w:ℂ)/(y:ℂ))).pow_const n)).div_const _).aestronglyMeasurable)
    (fun n=>Eventually.of_forall (hbound n))
    (Eventually.of_forall (fun w=> (hsum.mul_left (h w)).div_const y))
    (by
      simp_rw [tsum_div_const,tsum_mul_left]
      exact (hi.mul_const _).div_const y)
    (Eventually.of_forall hlim)
  simpa only [_me,_aj] using he
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory Finset
open scoped Topology
theorem _fo {α:ℝ} (hα:0≤α) (m:ℕ) :
    _aY m α=∫ w:ℝ,w^(2*m)*_ah (2*Real.sqrt α) w:=
  (_qR hα m).symm
theorem _jf {α:ℝ} (hα:0≤α) (m:ℕ) :
    0≤_aY m α:=by
  rw [_fo hα]
  apply integral_nonneg
  intro w
  exact mul_nonneg (by rw [pow_mul]; positivity) (_bw _ _)
theorem _qO {α:ℝ} (hα:0≤α) (hα1:α≤1) (m:ℕ) :
    _aY m α≤36^m:=by
  have hb:0≤2*Real.sqrt α:=by positivity
  have hmass:=_iX hb
  have hi:=_bn hb
  have hpow:=_qS hb (2*m)
  rw [_fo hα]
  have hbound (w:ℝ) :w^(2*m)*_ah (2*Real.sqrt α) w≤
      36^m*_ah (2*Real.sqrt α) w:=by
    by_cases hw:_ah (2*Real.sqrt α) w=0
    · simp [hw]
    · have hs:=_dl hb hw
      have hsqrt:Real.sqrt α≤1:=Real.sqrt_le_one.mpr hα1
      have hw6: |w|≤6:=by linarith
      have hpower:w^(2*m)≤36^m:=by
        calc
          _≤ |w^(2*m)| :=le_abs_self _
          _= |w|^(2*m) :=abs_pow _ _
          _≤ (6:ℝ)^(2*m) :=pow_le_pow_left₀ (abs_nonneg w) hw6 _
          _=36^m:=by rw [pow_mul]; norm_num
      exact mul_le_mul_of_nonneg_right hpower (_bw _ _)
  have h:=integral_mono hpow (hi.const_mul (36^m)) hbound
  rw [integral_const_mul,hmass,mul_one] at h
  exact h
theorem _qD {α y:ℝ} (hα:0≤α)
    (hy:4+2*Real.sqrt α<y) :
    HasSum (fun m=>(_aY m α:ℂ)/(y:ℂ)^(2*m+1))
      (_ap (2*Real.sqrt α) (y:ℂ)) :=by
  have hb:0≤2*Real.sqrt α:=by positivity
  have hfull:=_gD (_be (2*Real.sqrt α))
    (_bn hb) (_bw _) (by positivity) hy
    (fun w hw=>_dl hb hw)
  simp_rw [integral_complex_ofReal] at hfull
  have hinj:Function.Injective (fun m:ℕ=>2*m) :=by intro a b h; dsimp at h; omega
  have hz (n:ℕ) (hn:n∉Set.range (fun m:ℕ=>2*m)) :
      ((∫ w:ℝ,w^n*_ah (2*Real.sqrt α) w:ℝ):ℂ)/(y:ℂ)^(n+1)=0:=by
    have hodd:n=2*(n/2)+1:=by
      have hmod:=Nat.mod_two_eq_zero_or_one n
      have hnot:n≠2*(n/2) :=by intro he; exact hn ⟨n/2,he.symm⟩
      omega
    rw [hodd,_qQ hb,Complex.ofReal_zero,zero_div]
  have he:= (hinj.hasSum_iff hz).mpr hfull
  simpa only [Function.comp_def,_ap,←_fo hα] using he
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Finset
open scoped Topology
def _bd (α R:ℝ) (m k:ℕ) :ℂ:=
  (_aY m α:ℂ)*(- (α:ℂ))^k*((2*m+k).choose k:ℂ)/
    (R:ℂ)^(m+k+1)
theorem _pF {α R:ℝ} (hα:0≤α) (hR:0<R) (m k:ℕ) :
    ‖_bd α R m k‖=
      _aY m α*α^k*((2*m+k).choose k:ℝ)/R^(m+k+1) :=by
  simp [_bd,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hα,
    abs_of_nonneg (_jf hα m),abs_of_pos hR]
theorem _pD {α R:ℝ} (hα:0≤α) (hα1:α≤1)
    (hR:0<R) (m k:ℕ) :
    ‖_bd α R m k‖≤R⁻¹*(144/R)^m*(2/R)^k:=by
  rw [_pF hα hR]
  have hc: ((2*m+k).choose k:ℝ)≤2^(2*m+k) :=by
    exact_mod_cast Nat.choose_le_two_pow (2*m+k) k
  have ha:α^k≤1:=pow_le_one₀ hα hα1
  have hm:=_qO hα hα1 m
  have hb:_aY m α*α^k*((2*m+k).choose k:ℝ)≤
      36^m*2^(2*m+k) :=by
    have hmα:_aY m α*α^k≤36^m:=by
      calc
        _≤_aY m α*1:=
          mul_le_mul_of_nonneg_left ha (_jf hα m)
        _≤36^m:=by simpa using hm
    exact mul_le_mul hmα hc (by positivity) (by positivity)
  calc
    _≤ (36^m*2^(2*m+k))/R^(m+k+1) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _=R⁻¹*(144/R)^m*(2/R)^k:=by
      have hp: (36:ℝ)^m*2^(2*m+k)=144^m*2^k:=by
        rw [pow_add,pow_mul,←mul_assoc,←mul_pow]
        norm_num
      rw [hp]
      simp only [div_pow,pow_add]
      field_simp
theorem _pG {α R:ℝ} (hα:0≤α) (hα1:α≤1)
    (hR:256<R) :Summable (fun p:ℕ×ℕ=>_bd α R p.1 p.2) :=by
  have hR0:0<R:=by linarith
  have h1: |144/R|<1:=by rw [abs_of_nonneg (by positivity)]; exact (div_lt_one hR0).mpr (by linarith)
  have h2: |2/R|<1:=by rw [abs_of_nonneg (by positivity)]; exact (div_lt_one hR0).mpr (by linarith)
  have hs1:=summable_geometric_of_abs_lt_one h1
  have hs2:=summable_geometric_of_abs_lt_one h2
  have hs:= (hs1.mul_of_nonneg hs2 (fun _=>by positivity) (fun _=>by positivity)).mul_left R⁻¹
  apply Summable.of_norm_bounded hs
  intro p
  simpa only [mul_assoc] using _pD hα hα1 hR0 p.1 p.2
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Finset
open scoped Topology
def _dj (α R:ℝ) (m:ℕ) :ℂ:=
  (_aY m α:ℂ)/(R:ℂ)^(m+1)/
    (1+(α:ℂ)/(R:ℂ))^(2*m+1)
theorem _pE {α R:ℝ} (hα:0≤α) (hα1:α≤1)
    (hR:256<R) (m:ℕ) :
    HasSum (_bd α R m) (_dj α R m) :=by
  have hR0:0<R:=by linarith
  have hn: ‖(-(α:ℂ))/(R:ℂ)‖<1:=by
    simp only [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hα,
      abs_of_pos hR0]
    exact (div_lt_one hR0).mpr (by linarith)
  have hs:= (hasSum_choose_mul_geometric_of_norm_lt_one (2*m) hn).mul_left
    ((_aY m α:ℂ)/(R:ℂ)^(m+1))
  convert! hs using 1<;>try rfl
  · funext k
    rw [show (k+2*m).choose (2*m)=(2*m+k).choose k by
      rw [Nat.add_comm]; exact Nat.choose_symm_of_eq_add (by omega)]
    simp only [_bd,div_pow,pow_add,pow_one]
    ring
  · simp only [_dj,neg_div,sub_neg_eq_add]
    ring
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Finset
open scoped Topology
theorem _pH {α R:ℝ} (hR:0<R) (m:ℕ) :
    _dj α R m=
      ((_aY m α:ℂ)/(_an α R:ℂ)^(2*m+1))/
        (Real.sqrt R:ℂ) :=by
  have hs0: (Real.sqrt R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hR))
  have hR0: (R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  have hs: (Real.sqrt R:ℂ)^2=(R:ℂ) :=by exact_mod_cast Real.sq_sqrt hR.le
  have hy: (_an α R:ℂ)=(Real.sqrt R:ℂ)*(1+(α:ℂ)/(R:ℂ)) :=by
    simp only [_an,Complex.ofReal_add,Complex.ofReal_div]
    field_simp
    linear_combination -(α:ℂ) *hs
  rw [hy]
  have hp: (Real.sqrt R:ℂ)^(2*m+1)*(Real.sqrt R:ℂ)=(R:ℂ)^(m+1) :=by
    rw [←pow_succ,show 2*m+1+1=2*(m+1) by omega,pow_mul,hs]
  simp only [_dj,mul_pow,div_div]
  congr 1
  rw [mul_assoc,mul_comm ((1+(α:ℂ)/(R:ℂ))^(2*m+1)),←mul_assoc,hp]
theorem _pI {α R:ℝ} (hα:0<α) (hα1:α≤1)
    (hR:256<R) :HasSum (_dj α R) (_aB α (R:ℂ)) :=by
  have hR0:0<R:=by linarith
  have hs:= (_qD hα.le
    (_fh hα hα1 (by linarith:64<R))).div_const (Real.sqrt R:ℂ)
  simpa only [←_pH hR0,_aB,_dW α hR0.le,
    _bR hR0.le] using hs
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Finset
open scoped Topology
theorem _pC (α R:ℝ) (n:ℕ) :
    (∑ p∈Finset.antidiagonal n,_bd α R p.2 p.1)=
      (_aR n α:ℂ)/(R:ℂ)^(n+1) :=by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun k m=>_bd α R m k)]
  have he: (∑ k∈range (n+1), (-(α:ℂ))^k*((2*n-k).choose k:ℂ)*
      (_aY (n-k) α:ℂ))=(_aR n α:ℂ) :=by
    exact_mod_cast _qb n α
  rw [←he,Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  have hk':k≤n:=Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [_bd]
  rw [show 2*(n-k)+k=2*n-k by omega,show n-k+k+1=n+1 by omega]
  ring
theorem _qc {α R:ℝ} (hα:0<α) (hα1:α≤1)
    (hR:256<R) :
    HasSum (fun n=>(_aR n α:ℂ)/(R:ℂ)^(n+1))
      (_aB α (R:ℂ)) :=by
  have hs:=_pG hα.le hα1 hR
  have ht:=hs.hasSum.prod_fiberwise (_pE hα.le hα1 hR)
  have he:=ht.unique (_pI hα hα1 hR)
  have hd:HasSum (fun p:ℕ×ℕ=>_bd α R p.1 p.2)
      (_aB α (R:ℂ)) :=he ▸ hs.hasSum
  have hswap:HasSum (fun p:ℕ×ℕ=>_bd α R p.2 p.1)
      (_aB α (R:ℂ)) := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hd
  have hsig:=Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hswap
  have hf (n:ℕ) :HasSum
      (fun p:Finset.antidiagonal n=>_bd α R p.val.2 p.val.1)
      ((_aR n α:ℂ)/(R:ℂ)^(n+1)) :=by
    have heq: (∑ p:Finset.antidiagonal n,_bd α R p.val.2 p.val.1)=
        (_aR n α:ℂ)/(R:ℂ)^(n+1) :=by
      rw [Finset.sum_coe_sort (Finset.antidiagonal n) (fun p:ℕ×ℕ=>_bd α R p.2 p.1)]
      exact _pC α R n
    rw [←heq]
    exact hasSum_fintype _
  exact hsig.sigma hf
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
theorem _pQ {α R:ℝ}
    (hα:0<α) (hα1:α≤1) (hR:64<R) :
    DifferentiableAt ℂ (_aj (_ak α)) (R:ℂ) :=by
  apply _cC (_cl α)
    (_dk hα hα1) (sub_pos.mpr hR)
  intro t ht
  have hs:t∈Icc 0 64:=by
    by_contra hn
    exact ht (_dY hα hα1 hn)
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hs.2] :0<R-t)]
  linarith [hs.2]
theorem _os {α R:ℝ}
    (hα:0<α) (hα1:α≤1) (hR:64<R) :
    _af α (R:ℂ)=_aj (_ak α) (R:ℂ) :=by
  have hc:Tendsto (fun y:ℝ=>(y:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) :=by
    exact (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hp:Tendsto (fun y:ℝ=>(R:ℂ)+y*I) (𝓝[>] (0:ℝ)) (𝓝 (R:ℂ)) :=by
    simpa only [zero_mul,add_zero] using (hc.mul_const I).const_add (R:ℂ)
  have hM:= (_hY hα hα1 hR).continuousAt.tendsto.comp hp
  have hG:= (_pQ hα hα1 hR).continuousAt.tendsto.comp hp
  have he: (fun y:ℝ=>_af α ((R:ℂ)+y*I)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun y=>_aj (_ak α) ((R:ℂ)+y*I)) :=by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact _ot hα hα1 (by simpa using hy)
  exact tendsto_nhds_unique (hM.congr' he) hG
theorem _pR {α R:ℝ}
    (hα:0<α) (hα1:α≤1) (hR:256<R) :
    HasSum (fun n=>(_aR n α:ℂ)/(R:ℂ)^(n+1))
      (_aj (_ak α) (R:ℂ)) :=by
  have hs:=_qc hα hα1 hR
  rw [←_fa α (by linarith:0≤R),
    _os hα hα1 (by linarith:64<R)] at hs
  exact hs
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Filter Set
open scoped Topology NNReal ENNReal
theorem _qm {a b:ℕ→ℝ} {r:ℝ} (hr:0<r)
    (ha:Summable (fun n=>a n*r^n)) (hb:Summable (fun n=>b n*r^n))
    (he: ∀ t:ℝ,0<t→t<r→ (∑' n,a n*t^n)=(∑' n,b n*t^n)) :a=b:=by
  let p:=FormalMultilinearSeries.ofScalars ℝ a
  let q:=FormalMultilinearSeries.ofScalars ℝ b
  let ρ:ℝ≥0:= ⟨r,hr.le⟩
  have hp: (ρ:ℝ≥0∞)≤p.radius:=by
    apply FormalMultilinearSeries.le_radius_of_summable
    change Summable (fun n=>‖p n‖*r^n)
    simpa only [p,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,
      Real.norm_eq_abs,abs_of_pos hr] using ha.norm
  have hq: (ρ:ℝ≥0∞)≤q.radius:=by
    apply FormalMultilinearSeries.le_radius_of_summable
    change Summable (fun n=>‖q n‖*r^n)
    simpa only [q,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,
      Real.norm_eq_abs,abs_of_pos hr] using hb.norm
  have hρ: (0:ℝ≥0∞)<ρ:=by exact_mod_cast hr
  have hpa:= (p.hasFPowerSeriesOnBall (hρ.trans_le hp)).hasFPowerSeriesAt
  have hqa:= (q.hasFPowerSeriesOnBall (hρ.trans_le hq)).hasFPowerSeriesAt
  have hepos: ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),p.sum t=q.sum t:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hr)] with t ht htr
    change FormalMultilinearSeries.ofScalarsSum a t=FormalMultilinearSeries.ofScalarsSum b t
    simpa only [FormalMultilinearSeries.ofScalars_sum_eq,smul_eq_mul] using he t ht htr
  have hefreq: ∃ᶠ t:ℝ in 𝓝[≠] (0:ℝ),p.sum t=q.sum t:=
    hepos.frequently.filter_mono (nhdsWithin_mono _ (fun t ht=>ne_of_gt ht))
  have hevent:= (hpa.analyticAt.frequently_eq_iff_eventually_eq hqa.analyticAt).mp hefreq
  exact FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (hpa.eq_formalMultilinearSeries_of_eventually hqa hevent)
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Complex Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 400000 in
def _ck (α:ℝ) (n:ℕ) :ℝ:=
  ∫ t:ℝ,t^n*_ak α t
set_option maxHeartbeats 400000 in
theorem _pB {α R:ℝ}
    (hα:0<α) (hα1:α≤1) (hR:64<R) :
    HasSum (fun n=>(_ck α n:ℂ)/(R:ℂ)^(n+1))
      (_aj (_ak α) (R:ℂ)) :=by
  have hs:=_gD (_cl α)
    (_dk hα hα1) (_cm hα.le)
    (by norm_num: (0:ℝ)≤64) hR (fun t ht=>by
      have hh:t∈Icc 0 64:=by
        by_contra hn
        exact ht (_dY hα hα1 hn)
      rw [abs_of_nonneg hh.1]
      exact hh.2)
  simp_rw [integral_complex_ofReal] at hs
  exact hs
set_option maxHeartbeats 400000 in
theorem _io {a:ℕ→ℝ} {t:ℝ} {G:ℂ} (ht:0<t)
    (hs:HasSum (fun n=>(a n:ℂ)/((t⁻¹:ℝ):ℂ)^(n+1)) G) :
    HasSum (fun n=>a n*t^n) (G.re/t) :=by
  have hr:=Complex.hasSum_re hs
  simp only [←Complex.ofReal_pow,←Complex.ofReal_div,Complex.ofReal_re] at hr
  convert! hr.div_const t using 1<;>try rfl
  funext n
  simp only [inv_pow,pow_succ,div_eq_mul_inv]
  field_simp
set_option maxHeartbeats 400000 in
theorem _iv {α:ℝ} (hα:0<α) (hα1:α≤1) (n:ℕ) :
    _ck α n=_aR n α:=by
  have hd (t:ℝ) (ht:0<t) (ht1:t≤(1/1024:ℝ)) :256<t⁻¹:=by
    rw [lt_inv_comm₀ (by norm_num) ht]
    linarith
  have hM (t:ℝ) (ht:0<t) (ht1:t≤(1/1024:ℝ)) :
      HasSum (fun n=>_ck α n*t^n)
        ((_aj (_ak α) ((t⁻¹:ℝ):ℂ)).re/t) :=
    _io (a:=_ck α) (t:=t)
      (G:=_aj (_ak α) ((t⁻¹:ℝ):ℂ)) ht
      (_pB (R:=t⁻¹) hα hα1
      (by have:=hd t ht ht1; linarith:64<t⁻¹))
  have hP (t:ℝ) (ht:0<t) (ht1:t≤(1/1024:ℝ)) :
      HasSum (fun n=>_aR n α*t^n)
        ((_aj (_ak α) ((t⁻¹:ℝ):ℂ)).re/t) :=
    _io (a:=fun n=>_aR n α) (t:=t)
      (G:=_aj (_ak α) ((t⁻¹:ℝ):ℂ)) ht
      (_pR (R:=t⁻¹) hα hα1 (hd t ht ht1))
  have he:=_qm (a:=_ck α)
    (b:=fun n=>_aR n α) (by norm_num: (0:ℝ)<1/1024)
    (hM _ (by norm_num) le_rfl).summable (hP _ (by norm_num) le_rfl).summable
    (fun t ht htr=>(hM t ht htr.le).tsum_eq.trans (hP t ht htr.le).tsum_eq.symm)
  exact congrFun he n
end AperyMoments
end
noncomputable section
namespace AperyMoments
open Set MeasureTheory Filter
open scoped ENNReal
def _cO (α:ℝ) :Measure ℝ:=
  volume.withDensity (fun t=>ENNReal.ofReal (_ak α t))
theorem _pT {α:ℝ} (hα:0<α) (hα1:α≤1) :
    (∫ t:ℝ,_ak α t)=1:=by
  simpa [_ck,_aR] using _iv hα hα1 0
theorem _pY {α:ℝ} (hα:0<α) (hα1:α≤1) :
    IsProbabilityMeasure (_cO α) :=by
  constructor
  rw [_cO,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal
      (_dk hα hα1)
      (Eventually.of_forall (_cm hα.le)),
    _pT hα hα1,ENNReal.ofReal_one]
theorem _pU {α:ℝ} (hα:0<α) (hα1:α≤1) (n:ℕ) :
    Integrable (fun t:ℝ=>t^n*_ak α t) :=by
  apply ((_dk hα hα1).const_mul (64^n:ℝ)).mono'
    (((measurable_id.pow_const n).mul (_cl α)).aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  change ‖t^n*_ak α t‖≤64^n*_ak α t
  simp only [norm_mul,Real.norm_eq_abs]
  rw [abs_of_nonneg (_cm hα.le t)]
  by_cases ht:_ak α t=0
  · simp [ht]
  · have hs:t∈Icc 0 64:=by
      by_contra hn
      exact ht (_dY hα hα1 hn)
    rw [abs_pow,abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 n)
      (_cm hα.le t)
theorem _pX {α:ℝ} (hα:0<α) (hα1:α≤1) (n:ℕ) :
    Integrable (fun t:ℝ=>t^n) (_cO α) ∧
      (∫ t:ℝ,t^n ∂_cO α)=_aR n α:=by
  have hm:Measurable (fun t=>ENNReal.ofReal (_ak α t)) :=
    (_cl α).ennreal_ofReal
  have hf: ∀ᵐ t:ℝ,ENNReal.ofReal (_ak α t)<∞ :=
    Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)
  have hnon (t:ℝ) : (ENNReal.ofReal (_ak α t)).toReal=
      _ak α t:=ENNReal.toReal_ofReal (_cm hα.le t)
  constructor
  · unfold _cO
    rw [integrable_withDensity_iff_integrable_smul' hm hf]
    simpa only [hnon,smul_eq_mul,mul_comm] using _pU hα hα1 n
  · rw [_cO,integral_withDensity_eq_integral_toReal_smul hm hf]
    simpa only [hnon,smul_eq_mul,mul_comm,_ck] using _iv hα hα1 n
end AperyMoments
end
namespace OMA.S_oeis_a228143
open scoped BigOperators ENNReal
open MeasureTheory
def a228143_aperyZetaThreeSum (n:ℕ) :ℕ:=
  ∑ j ∈ Finset.range (n+1), (n.choose j)^2* ((n+j).choose j)^2
theorem _jt (n:ℕ) :
    AperyMoments._aR n 1= (a228143_aperyZetaThreeSum n:ℝ) :=by
  unfold AperyMoments._aR a228143_aperyZetaThreeSum
  rw [←Finset.sum_range_reflect (fun k=> ((n.choose k:ℝ) * (2*n-k).choose n)^2* (1:ℝ)^k)]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hjn:j≤n:=by
    have:=Finset.mem_range.mp hj
    omega
  have hN:2*n-(n-j)=n+j:=by omega
  have hC: (n+j).choose n=(n+j).choose j:=Nat.choose_symm_of_eq_add rfl
  rw [Nat.choose_symm hjn,hN,hC,one_pow,mul_one,mul_pow]
theorem _js (w:ℝ→ℝ≥0∞)
    (hp:IsProbabilityMeasure (volume.withDensity w))
    (hm: ∀ n,Integrable (fun t:ℝ=>t^n) (volume.withDensity w) ∧
      (∫ t:ℝ,t^n ∂(volume.withDensity w)) =AperyMoments._aR n 1) :
    ∃ μ:Measure ℝ,IsProbabilityMeasure μ∧NullSingletonClass μ∧
      (∀ k:ℕ,Integrable (fun t:ℝ=>t^k) μ) ∧
      ∀ k:ℕ, ∫ t:ℝ,t^k ∂μ= (a228143_aperyZetaThreeSum k:ℝ) :=
  ⟨volume.withDensity w,hp,inferInstance,fun n=> (hm n).1,
    fun n=> (hm n).2.trans (_jt n)⟩
end OMA.S_oeis_a228143
namespace OMA.S_oeis_a228143
open MeasureTheory
theorem a228143_aperyZetaThree_atomless:
    ∃ μ:Measure ℝ,IsProbabilityMeasure μ∧NullSingletonClass μ∧
      (∀ k:ℕ,Integrable (fun t:ℝ=>t^k) μ) ∧
      ∀ k:ℕ, ∫ t:ℝ,t^k ∂μ= (a228143_aperyZetaThreeSum k:ℝ) :=by
  apply _js
    (fun t=>ENNReal.ofReal (AperyMoments._ak 1 t))
  · exact AperyMoments._pY (α:=1) (by norm_num) (by norm_num)
  · exact AperyMoments._pX (α:=1) (by norm_num) (by norm_num)
end OMA.S_oeis_a228143

/- A005259: Lean port of Knowledge Sense, Apéry polynomials as Stieltjes moment sequences,
13 October 2026, b95a52a54597e8b01c1a28486f2a9b29a3a54c58, Apache-2.0.
https://github.com/KnowledgeSense/math/tree/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Apery-Polynomials-as-Stieltjes-Moment-Sequences-October-13-2026
Changes: Lean 4.33.1 compatibility, scope flattening, unused declaration removal and compact helper names,
and specialization to the exact A005259 atomless moment statement. Known result, not a first proof.
For the prior moment representation see also J. Edgar, https://arxiv.org/abs/2005.10733 .
-/

open OMA.S_oeis_a228143 in
theorem OMA.solution : OMA.R_oeis_a228143_R1_H1_R1.H2 :=
  a228143_aperyZetaThree_atomless

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
