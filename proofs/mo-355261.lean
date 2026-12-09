import OMAStatements.S_mo_355261
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
noncomputable section
open MeasureTheory Set Filter Topology Bornology TopologicalSpace OMA.S_mo_355261
open ENNReal (ofReal)
open Function (uncurry onFun)
open Finset (sum_congr sum_nonneg sum_le_sum sum_range_succ sum_add_distrib sum_sub_distrib sum_const_zero)
open ContinuousLinearMap (lsmul smulRight)
open EuclideanSpace (single)
open scoped Classical Convolution
abbrev e:ℕ∞:=⊤
alias l:=norm_nonneg
alias o:=Real.rpow_nonneg
alias O:=mul_le_mul_of_nonneg_left
alias Y:=Real.norm_eq_abs
alias aa:=mul_le_mul_of_nonneg_right
alias ac:=ae_of_all
alias ad:=ENNReal.toReal_ofReal
alias ae:=ENNReal.ofReal_ne_top
alias af:=Real.rpow_mul
alias ag:=Measure.prod_restrict
alias ah:=ENNReal.toReal_nonneg
alias ai:=image_eq_zero_of_notMem_tsupport
alias ak:=Real.norm_of_nonneg
alias al:=integral_const_mul
alias an:=Real.rpow_le_rpow
alias ao:=integral_nonneg
alias ap:=measurableSet_Ioo
alias aq:=integral_congr_ae
alias ar:=Measure.restrict_mono
alias au:=ENNReal.ofReal_rpow_of_nonneg
alias av:=Real.enorm_eq_ofReal
alias aw:=mul_one_div_cancel
alias ax:=HasCompactSupport.of_support_subset_isCompact
alias ay:=Real.rpow_one
alias az:=eLpNorm_eq_lintegral_rpow_enorm_toReal
alias aA:=ofReal_integral_eq_lintegral_ofReal
alias aB:=real_inner_smul_right
alias aC:=indicator_of_notMem
alias aD:=Real.mul_rpow
alias aE:=lt_of_lt_of_le
alias aF:=mul_nonneg
alias aG:=sq_nonneg
alias aH:=indicator_of_mem
alias aI:=integral_indicator
alias aJ:=integral_sub
alias aK:=Real.rpow_two
alias aL:=ENNReal.ofReal_le_ofReal
alias aM:=Real.volume_Ioo
alias aN:=abs_nonneg
alias aO:=abs_real_inner_le_norm
alias aP:=integral_add
alias aQ:=Real.zero_rpow
alias aR:=integral_mono
alias aS:=continuous_const
alias aT:=real_inner_self_eq_norm_sq
alias aU:=zero_lt_one
alias aV:=Measure.restrict_apply_univ
alias aW:=real_inner_smul_left
alias aX:=ENNReal.rpow_lt_top_of_nonneg
alias aY:=tendsto_integral_of_dominated_convergence
alias aZ:=continuous_id
alias a3:=le_max_left
alias a4:=norm_smul
alias a5:=min_le_right
alias a6:=le_of_eq
alias a7:=min_le_left
alias a8:=Real.geom_mean_le_arith_mean2_weighted
alias a9:=div_lt_iff₀
alias ba:=abs_of_nonneg
alias bb:=mul_div_cancel₀
alias bc:=Real.rpow_add_one
alias bd:=smul_eq_mul
alias be:=Real.rpow_pos_of_pos
alias bg:=abs_of_pos
alias bh:=continuous_snd
alias bi:=lintegral_congr
alias bj:=integral_prod_symm
alias bk:=ae_restrict_of_forall_mem
alias bl:=eLpNorm_add_le
alias bn:=setIntegral_congr_fun
alias bo:=ENNReal.ofReal_toReal
alias bp:=Real.dist_eq
alias bq:=isClosed_tsupport
alias br:=one_div_mul_eq_div
alias bs:=eLpNorm_congr_ae
alias bt:=ENNReal.ofReal_lt_top
alias bu:=setIntegral_eq_integral_of_forall_compl_eq_zero
alias bv:=enorm_norm
alias bw:=tendsto_const_nhds
alias bx:=ENNReal.ofReal_add
alias bz:=ENNReal.toReal_mono
alias bA:=dist_eq_norm
alias bB:=lt_of_le_of_lt
alias bC:=inner_sub_left
alias bD:=PiLp.continuous_toLp
alias bE:=one_div_mul_cancel
alias bF:=Measure.volume_eq_prod
alias bG:=integral_mul_norm_le_Lp_mul_Lq
alias bH:=real_inner_comm
alias bI:=ENNReal.tendsto_atTop_zero_of_tsum_ne_top
alias bJ:=setIntegral_mono_set
alias bK:=PiLp.continuous_ofLp
alias bL:=mul_le_mul
alias bM:=ENNReal.add_lt_add
alias bN:=ENNReal.toReal_rpow
alias bO:=ENNReal.toReal_le_of_le_ofReal
alias bP:=Real.rpow_add
alias bQ:=le_max_right
alias bR:=pow_le_pow_left₀
alias bS:=isCompact_Icc
alias bT:=norm_sub_le
alias bU:=abs_mul
alias bV:=le_trans
alias bW:=Lp.coeFn_sub
alias bX:=tendsto_one_div_add_atTop_nhds_zero_nat
alias bY:=intervalIntegral.integral_of_le
alias bZ:=measurable_snd
alias b0:=ENNReal.mul_lt_top
alias b1:=Metric.ball_mem_nhds
alias b2:=div_le_div_of_nonneg_right
alias b3:=Nat.cast_nonneg
alias b4:=norm_integral_le_integral_norm
alias b5:=half_pos
alias b6:=one_le_two
alias b7:=tendsto_nhds_unique
alias b8:=NNReal.rpow_add_le_mul_rpow_add_rpow
alias b9:=Lp.norm_def
alias ca:=cauchySeq_tendsto_of_complete
alias cb:=ENNReal.ofReal_tsum_of_nonneg
alias cd:=continuous_pi
alias ce:=hasDerivAt_id'
alias cf:=intervalIntegral.integral_eq_sub_of_hasDerivAt
alias cg:=summable_geometric_of_lt_one
alias ch:=ENNReal.ofReal_lt_ofReal_iff
alias ci:=ENNReal.ofReal_mul
alias cj:=mul_comm
alias ck:=integrable_const
alias cl:=add_le_add_right
alias cm:=setIntegral_const
alias cn:=mul_lt_mul_of_pos_left
alias co:=integral_eq_zero_of_ae
alias cp:=EuclideanSpace.norm_eq
alias cq:=ENNReal.tendsto_ofReal
alias cr:=add_sub_cancel_left
alias ct:=Nat.le_succ
alias cu:=two_pos
alias cv:=add_zero
alias cw:=Finset.sum_range_succ
alias cx:=mul_assoc
alias cy:=PiLp.norm_apply_le
alias cz:=ENNReal.toReal_add
alias cA:=add_pos_of_nonneg_of_pos
alias cB:=mul_zero
alias cC:=lt_of_eq_of_lt
alias cD:=MemLp.of_bound
alias cE:=Real.rpow_natCast
alias cF:=Measure.prod_prod
alias cG:=tendsto_pow_atTop_nhds_zero_of_lt_one
alias cH:=abs_integral_le_integral_abs
alias cI:=Real.sqrt_sq_eq_abs
alias cJ:=sq_abs
alias cK:=ENNReal.tendsto_toReal
alias cL:=gt_mem_nhds
alias cM:=integral_prod
alias cN:=hasDerivAt_const
alias cO:=add_nonneg
alias cP:=nonneg_of_mul_nonneg_right
alias cQ:=exists_hasDerivAt_eq_slope
alias cR:=intervalIntegral.integral_add_adjacent_intervals
alias cT:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
alias cV:=inner_sub_right
alias cW:=inner_add_right
alias cX:=ae_restrict_mem
alias cY:=sub_zero
alias cZ:=le_abs_self
alias c3:=div_mul_cancel₀
alias c4:=ENNReal.tsum_le_tsum
alias c5:=le_div_iff₀
alias c6:=exists_nat_gt
alias c7:=one_mul
alias c8:=div_pos
alias c9:=ENNReal.zero_ne_top
alias da:=lt_min
alias db:=sub_eq_add_neg
alias dc:=integral_mono_ae
alias dd:=continuous_inner
alias de:=setIntegral_le_integral
alias dh:=zero_le_two
alias di:=integral_mul_const
alias dj:=ENNReal.ofReal_one
alias dl:=sub_self
alias dm:=subset_tsupport
alias dn:=mul_le_of_le_one_left
alias dp:=one_div
alias dr:=measure_mono_null
alias ds:=HasFDerivAt.comp_hasDerivAt
alias dt:=Set.prod_mono_right
alias dx:=div_nonneg
alias dy:=eLpNorm_neg
alias dA:=lt_of_le_of_ne
alias dB:=norm_sub_rev
alias dC:=setIntegral_eq_zero_of_forall_eq_zero
alias dD:=add_le_add
alias dE:=abs_of_neg
alias dF:=ENNReal.toReal_mul
alias dI:=ENNReal.mul_ne_top
alias dJ:=congr_arg
alias dK:=tendsto_iff_norm_sub_tendsto_zero
alias dL:=hasDerivAt_iff_tendsto_slope_zero
alias dM:=lintegral_tsum
alias dN:=le_of_sq_le_sq
alias dO:=Finset.mul_sum
alias dP:=Function.comp_def
alias dQ:=Metric.isBounded_iff_subset_ball
alias dR:=intervalIntegral.integral_congr
alias dS:=zero_smul
alias dT:=integral_eq_zero_iff_of_nonneg
alias dU:=hasDerivAt_id
alias dV:=div_le_iff₀
alias dX:=smul_sub
alias dY:=isCompact_closedBall
alias dZ:=ENNReal.toReal_ofNat
alias d0:=ENNReal.continuous_rpow_const
alias d1:=add_le_add_left
alias d2:=setIntegral_mono_on
alias d3:=eventually_ge_atTop
alias d4:=Metric.tendsto_nhds
alias d5:=ENNReal.ofReal_zero
alias d6:=mul_one
alias d7:=max_eq_right
alias d8:=half_lt_self
alias d9:=Finset.sum_congr
alias ec:=one_smul
alias ed:=smul_apply
alias ee:=abs_add_le
alias ef:=inner_add_left
alias eg:=ge_of_tendsto'
alias eh:=integrableOn_const
alias ej:=Measure.restrict_restrict
alias ek:=abs_neg
alias el:=Set.prod_mono
alias en:=two_ne_zero
alias eo:=PiLp.single_apply
alias ep:=Nat.lt_succ_of_lt
alias er:=strictMono_id
alias es:=Lp.coeFn_smul
alias et:=measurableSet_closedBall
alias eu:=Real.holderConjugate_iff
alias ev:=ENNReal.zero_rpow_of_pos
alias ew:=ENNReal.toReal_lt_toReal
alias ex:=measurable_const
alias ey:=continuous_apply
alias ez:=ae_restrict_iff'
alias eA:=abs_sub
alias eB:=abs_div
alias eC:=subset_rfl
alias eD:=not_and_or
alias eE:=ae_lt_top'
alias eI:=mem_preimage
alias eJ:=integral_neg
alias eK:=abs_sub_comm
alias eL:=Prod.dist_eq
alias eM:=Lp.coeFn_add
alias eN:=le_add_of_nonneg_right
alias eO:=inv_mul_cancel_left₀
alias eP:=dist_zero_right
alias eQ:=lt_of_mul_lt_mul_left
alias eR:=lintegral_eq_zero_iff
alias eS:=integral_smul_measure
alias eT:=integral_nonneg_of_ae
alias eU:=if_pos
alias eV:=zero_add
alias eW:=norm_add_le
alias eX:=le_antisymm
alias eY:=div_le_self
alias eZ:=integral_const
alias e3:=div_eq_inv_mul
alias e4:=Nat.lt_floor_add_one
alias e5:=Metric.tendsto_atTop
alias e6:=add_assoc
alias e7:=div_le_one_of_le₀
alias e8:=integral_zero
alias e9:=Real.rpow_neg
alias fa:=Pi.smul_apply
alias fb:=not_le
alias fd:=one_lt_two
alias fe:=ENNReal.toReal_pos
alias ff:=aestronglyMeasurable_indicator_iff
alias fh:=zero_mul
alias fi:=sub_smul
alias fl:=squeeze_zero
alias fo:=measurableSet_Icc
alias fp:=inv_mul_cancel₀
alias fq:=Real.rpow_neg_one
alias fr:=Real.rpow_lt_rpow
alias ft:=Nat.le_succ_of_le
alias fu:=withDensity_absolutelyContinuous
alias fv:=volume_preserving_piFinSuccAbove
alias fw:=PiLp.inner_apply
alias fx:=Nat.lt_succ_self
alias fy:=Nat.floor_eq_iff
alias fz:=Measure.real_def
alias fA:=eLpNorm_one_eq_lintegral_enorm
alias fB:=zero_le_one
alias fC:=dist_nonneg
alias fD:=Metric.ball_subset_closedBall
alias fE:=closure_minimal
alias fF:=Real.volume_Icc
alias fG:=Metric.mem_ball
alias fH:=integral_Ioc_eq_integral_Ioo
alias fI:=ENNReal.mul_lt_mul_iff_right
alias fJ:=neg_mul
alias fK:=mul_add
alias fL:=ae_mono
alias fM:=continuous_iff_continuousAt
alias fN:=Real.rpow_le_rpow_of_nonpos
alias fO:=PiLp.volume_preserving_toLp
alias fP:=max_le
alias fQ:=add_smul
alias fR:=abs_zero
alias fS:=mem_iUnion
alias fT:=measurable_fst
alias fU:=lt_or_gt_of_ne
alias fV:=div_eq_mul_inv
alias fW:=Real.rpow_zero
alias fX:=integral_sub_right_eq_self
alias fY:=aestronglyMeasurable_const
alias fZ:=Real.continuous_rpow_const
abbrev f3{α:Type*}[MeasureSpace α](u:Set α):Measure α:=volume.restrict u
abbrev f4:=Space
abbrev f5:=NormedAddCommGroup
abbrev f6:=NormedSpace
abbrev f7:=FiniteDimensional
abbrev f8:=MeasurableSpace
abbrev f9:=MeasureSpace
abbrev ga:=BorelSpace
abbrev gb:=@MeasureTheory.IsFiniteMeasure
abbrev gc:=@MeasureTheory.IsProbabilityMeasure
abbrev gf:=HasContDiffBump
abbrev gg:=@ContDiffBump
abbrev gh:=@TopologicalSpace.SeparableSpace
abbrev gi:=@Bornology.IsBounded
abbrev gj:=@HasCompactSupport
abbrev gl:=@MeasureTheory.AEStronglyMeasurable
abbrev gn:=@MeasureTheory.LocallyIntegrable
abbrev go:=@StrictMono
abbrev gp:=@MeasurableSet
abbrev gr:=@DifferentiableAt
abbrev gu:=@OMA.S_mo_355261.IsCylinderDirichletWeakSol
abbrev gv:=@OMA.S_mo_355261.IsSmoothNonlinearity
namespace P12
def gF {n:ℕ} (gA gz:ℝ) (M:f4 n →L[ℝ] f4 n):Prop :=
 (∀ u v:f4 n,inner ℝ (M u) v=inner ℝ u (M v))∧∀ v:f4 n,gA*‖v‖^2 ≤ inner ℝ (M v) v∧inner ℝ (M v) v≤gz*‖v‖^2
def jo {n:ℕ} (a b:f4 n):f4 n →L[ℝ] f4 n:=(innerSL ℝ b).smulRight a
lemma kI {n:ℕ} (a b v:f4 n):
  jo a b v=inner ℝ b v•a:=rfl
def lamLo (p gS gU:ℝ):ℝ:=gS^(2/p)/(2+2*(gU/gS)^2)
def lamHi (p gS gU:ℝ):ℝ:=gU^(2/p)*(2+2*(gU/gS)^2)
def mL (p gS gU:ℝ):ℝ:=(lamLo p gS gU)^(p/2)
def lM (p gS gU:ℝ):ℝ:=(lamHi p gS gU)^(p/2)
lemma lA {p gS gU:ℝ} (ip:0<gS):0<lamLo p gS gU:=by
 unfold lamLo;exact c8 (be ip _) (by positivity)
lemma kl {p gS gU:ℝ} (hp:1<p) (ip:0<gS) (hC:gS≤gU):
  lamLo p gS gU≤lamHi p gS gU:=by
 unfold lamLo lamHi
 have hK:(1:ℝ)≤2+2*(gU/gS)^2:=by
  have:(0:ℝ)≤(gU/gS)^2:=aG _;linarith
 have h1:gS^(2/p)/(2+2*(gU/gS)^2)≤gS^(2/p):=eY (o ip.le _) hK;have h2:gS^(2/p)≤gU^(2/p):=an ip.le hC (by positivity)
 have h3:gU^(2/p)≤gU^(2/p)*(2+2*(gU/gS)^2):=le_mul_of_one_le_right (o (ip.le.trans hC) _) hK;exact h1.trans (h2.trans h3)
lemma nq {p gS gU:ℝ} (ip:0<gS):0<mL p gS gU:=be (lA ip) _
lemma kr {p gS gU:ℝ} (hp:1<p) (ip:0<gS) (hC:gS≤gU):
  mL p gS gU≤lM p gS gU :=
 an (lA ip).le (kl hp ip hC) (by positivity)
lemma gF.quad_nonneg {n:ℕ} {gA gz:ℝ} {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (h1:0≤gA) (v:f4 n):
  0 ≤ inner ℝ (M v) v :=
 bV (aF h1 (aG ‖v‖)) (hM.2 v).1
lemma gF.quad_pos {n:ℕ} {gA gz:ℝ} {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (h1:0<gA) {v:f4 n} (hv:v≠0):
  0 < inner ℝ (M v) v :=
 aE (mul_pos h1 (sq_pos_of_pos (norm_pos_iff.mpr hv))) (hM.2 v).1
lemma gF.cauchy_schwarz {n:ℕ} {gA gz:ℝ} {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (h1:0≤gA) (u v:f4 n):
  (inner ℝ (M u) v)^2 ≤ inner ℝ (M u) u*inner ℝ (M v) v:=by
 by_cases hvv:inner ℝ (M v) v=0
 ·have nh:∀ t:ℝ,0 ≤ inner ℝ (M u) u+2*t*inner ℝ (M u) v:=by
   intro t;have h0:=hM.quad_nonneg h1 (u+t•v)
   have pB:inner ℝ (M (u+t•v)) (u+t•v)=inner ℝ (M u) u+2*t*inner ℝ (M u) v+t^2*inner ℝ (M v) v:=by
    simp only[map_add,map_smul,ef,cW,aW,aB]
    have hs:inner ℝ (M v) u=inner ℝ (M u) v:=by
     rw[hM.1 v u,bH]
    rw[hs];ring
   rw[pB,hvv] at h0;linarith
  have tg:inner ℝ (M u) v=0:=by
   by_contra mE
   have FL:=nh (-(inner ℝ (M u) u+1)/(2*inner ℝ (M u) v))
   have qZ:2*(-(inner ℝ (M u) u+1)/(2*inner ℝ (M u) v))*inner ℝ (M u) v=-(inner ℝ (M u) u+1):=by
    field_simp[mE]
   linarith
  simp[tg,hvv]
 ·have Aj:0 < inner ℝ (M v) v:=dA (hM.quad_nonneg h1 v) (Ne.symm hvv)
  set t:ℝ:=-inner ℝ (M u) v/inner ℝ (M v) v;have h0:=hM.quad_nonneg h1 (u+t•v)
  have pB:inner ℝ (M (u+t•v)) (u+t•v)=inner ℝ (M u) u+2*t*inner ℝ (M u) v+t^2*inner ℝ (M v) v:=by
   simp only[map_add,map_smul,ef,cW,aW,aB];have hs:inner ℝ (M v) u=inner ℝ (M u) v:=by rw[hM.1 v u,bH]
   rw[hs];ring
  rw[pB] at h0;have qZ:0≤(inner ℝ (M u) u+2*t*inner ℝ (M u) v+t^2*inner ℝ (M v) v)*inner ℝ (M v) v:=aF h0 Aj.le
  have Az:(inner ℝ (M u) u+2*t*inner ℝ (M u) v+t^2*inner ℝ (M v) v)*inner ℝ (M v) v=inner ℝ (M u) u*inner ℝ (M v) v-(inner ℝ (M u) v)^2:=by
   simp only[t];field_simp[hvv];ring
  linarith
lemma gF.norm_apply_sq_le {n:ℕ} {gA gz:ℝ} {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (h1:0≤gA) (v:f4 n):
  ‖M v‖^2≤gz*inner ℝ (M v) v:=by
 by_cases hmv:M v=0
 ·simp[hmv]
 ·have kn:0<‖M v‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hmv)
  have rX:=hM.cauchy_schwarz h1 v (M v);rw[aT] at rX;have hup:=(hM.2 (M v)).2;have nl:(‖M v‖^2)^2 ≤ inner ℝ (M v) v*(gz*‖M v‖^2):=rX.trans (O hup (hM.quad_nonneg h1 v));nlinarith
lemma gF.opNorm_le {n:ℕ} {gA gz:ℝ} {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (h1:0≤gA) (h2:0≤gz):
  ‖M‖≤gz:=by
 refine ContinuousLinearMap.opNorm_le_bound M h2 (fun v=>?_)
 have oF:‖M v‖^2≤(gz*‖v‖)^2:=by
  calc
   ‖M v‖^2≤gz*inner ℝ (M v) v:=hM.norm_apply_sq_le h1 v
   _≤gz*(gz*‖v‖^2):=O (hM.2 v).2 h2
   _=(gz*‖v‖)^2:=by ring
 exact dN oF (aF h2 (l v))
def ja {n:ℕ} (p gS gU:ℝ) (F G:f4 n):f4 n →L[ℝ] f4 n :=
 if G≠0∧gS*‖G‖^p ≤ inner ℝ F G∧‖F‖≤gU*‖G‖^(p-1) then
  let g:f4 n:=‖G‖⁻¹•G;let α:ℝ:=inner ℝ F G/‖G‖^p;let h:f4 n:=α⁻¹•((‖G‖^(p-1))⁻¹•F - α•g)
  α^(2/p)•(ContinuousLinearMap.id ℝ (f4 n)+jo g h+jo h g+jo h h)
 else
  gS^(2/p)•ContinuousLinearMap.id ℝ (f4 n)
lemma jW {n:ℕ} {p gS gU:ℝ}
  (hp:1<p) (ip:0<gS) (hC:gS≤gU) (F G:f4 n):
  gF (lamLo p gS gU) (lamHi p gS gU) (ja p gS gU F G):=by
 have uG:0<gU:=ip.trans_le hC
 have hK:(2:ℝ)≤2+2*(gU/gS)^2:=by
  have:(0:ℝ)≤(gU/gS)^2:=aG _;linarith
 unfold ja;split_ifs with un
 ·rcases un with⟨hG,ok,hgrow⟩
  set r:ℝ:=‖G‖;have hr:0<r:=norm_pos_iff.mpr hG;have nD:0<r^p:=be hr p;set g:f4 n:=r⁻¹•G;set α:ℝ:=inner ℝ F G/r^p;set h:f4 n:=α⁻¹•((r^(p-1))⁻¹•F - α•g);have qH:gS≤α:=(c5 nD).mpr ok;have nC:0<α:=ip.trans_le qH
  have xI:α≤gU:=by
   rw[dV nD]
   calc
    inner ℝ F G≤‖F‖*‖G‖:=real_inner_le_norm F G
    _≤gU*r^(p-1)*r :=
     aa hgrow hr.le
    _=gU*(r^(p-1)*r^(1:ℝ)):=by rw[ay];ring
    _=gU*r^p:=by rw[← bP hr];ring_nf
  have pA:‖g‖=1:=by
   rw[show g=r⁻¹•G from rfl,a4,Y,bg (inv_pos.mpr hr)];exact fp hr.ne'
  have hgg:inner ℝ g g=1:=by rw[aT,pA,one_pow]
  have hhg:inner ℝ h g=0:=by
   simp only[h,g,aW,bC,aB,aT]
   have nZ:r^p=r^(p-1)*r:=by
    rw[← bc hr.ne'];ring_nf
   have h1:(r^(p-1))⁻¹*inner ℝ F G=α*r:=by
    simp only[α,nZ];field_simp[hr.ne',(be hr (p-1)).ne']
   have h2:r⁻¹*‖G‖^2=r:=by change r⁻¹*r^2=r;field_simp[hr.ne']
   rw[h1,h2,dl,cB,cB]
  have vJ:‖h‖≤gU/gS:=by
   have vO:‖(r^(p-1))⁻¹•F‖≤gU:=by
    rw[a4,Y,bg (inv_pos.mpr (be hr _))];exact(inv_mul_le_iff₀ (be hr _)).mpr (by linarith)
   have AD:‖(r^(p-1))⁻¹•F - α•g‖^2≤gU^2:=by
    have pB:‖(r^(p-1))⁻¹•F - α•g‖^2=‖(r^(p-1))⁻¹•F‖^2 - α^2:=by
     rw[norm_sub_sq_real,show ‖α•g‖=α by
      rw[a4,Y,bg nC,pA,d6],
      aW,aB]
     have nZ:r^p=r^(p-1)*r:=by
      rw[← bc hr.ne'];ring_nf
     have Ck:(r^(p-1))⁻¹*(α*inner ℝ F g)=α^2:=by
      simp only[g,aB,α,nZ];field_simp[hr.ne',(be hr (p-1)).ne']
     linarith
    have oF:‖(r^(p-1))⁻¹•F‖^2≤gU^2:=bR (l _) vO 2;nlinarith[aG α]
   have ii:‖(r^(p-1))⁻¹•F - α•g‖≤gU:=dN AD uG.le
   rw[show ‖h‖=α⁻¹*‖(r^(p-1))⁻¹•F - α•g‖ by
    rw[show h=_ from rfl,a4,Y,bg (inv_pos.mpr nC)],
    e3]
   calc
     α⁻¹*‖(r^(p-1))⁻¹•F - α•g‖≤α⁻¹*gU:=O ii (inv_nonneg.mpr nC.le)
    _≤gS⁻¹*gU:=aa
      (inv_anti₀ ip qH) uG.le
  set B:f4 n →L[ℝ] f4 n:=ContinuousLinearMap.id ℝ (f4 n)+jo g h+jo h g+jo h h;refine⟨?_,?_⟩
  ·intro u v
   simp only[ed,add_apply,ContinuousLinearMap.id_apply,kI,aW,aB,ef,cW];have i8:inner ℝ u g=inner ℝ g u:=bH g u;have kb:inner ℝ u h=inner ℝ h u:=bH h u;have xp:inner ℝ v g=inner ℝ g v:=bH g v;have BV:inner ℝ v h=inner ℝ h v:=bH h v;rw[show inner ℝ u ((r^(p-1))⁻¹•F - α•g)=inner ℝ ((r^(p-1))⁻¹•F - α•g) u from bH _ _,i8];ring
  ·intro v
   set a:ℝ:=inner ℝ g v;set w:f4 n:=v-a•g
   have CZ:inner ℝ g w=0:=by
    rw[show w=v-a•g from rfl,cV,aB,hgg,d6];exact dl a
   have wB:‖v‖^2=a^2+‖w‖^2:=by
    have tu:v=a•g+w:=by simp[w]
    conv_lhs=>rw[tu]
    rw[norm_add_sq_real,a4,Y,pA,d6,cJ,aW,CZ];ring
   have hhv:inner ℝ h v=inner ℝ h w:=by
    have tu:v=a•g+w:=by simp[w]
    conv_lhs=>rw[tu]
    rw[cW,aB,hhg,cB,eV]
   set b:ℝ:=inner ℝ h w
   have F4:b^2≤(gU/gS)^2*‖w‖^2:=by
    have h1:|b|≤‖h‖*‖w‖:=aO h w;have h2:|b|≤gU/gS*‖w‖:=h1.trans (aa vJ (l w));have h3:=bR (aN b) h2 2;rw[cJ] at h3;linarith[show(gU/gS*‖w‖)^2=(gU/gS)^2*‖w‖^2 by ring]
   have hBv:inner ℝ (B v) v=(a+b)^2+‖w‖^2:=by
    simp only[B,add_apply,ContinuousLinearMap.id_apply,kI,ef,aW,hhv];rw[aT,wB];ring
   have BT:(a+b)^2+‖w‖^2≤(2+2*(gU/gS)^2)*(a^2+‖w‖^2):=by
    have h2ab:(a+b)^2≤2*a^2+2*b^2:=by nlinarith[aG (a-b)]
    nlinarith[aG a,aG ‖w‖,aG (gU/gS)]
   have BU:a^2+‖w‖^2≤(2+2*(gU/gS)^2)*((a+b)^2+‖w‖^2):=by
    have ha:a^2≤2*(a+b)^2+2*b^2:=by nlinarith[aG (a+2*b)]
    nlinarith[aG (a+b),aG ‖w‖,aG (gU/gS)]
   have ES:inner ℝ ((α^(2/p)•B) v) v=α^(2/p)*((a+b)^2+‖w‖^2):=by
    rw[ed,aW,hBv]
   rw[ES,wB];have u3:gS^(2/p)≤α^(2/p):=an ip.le qH (by positivity)
   have u4:α^(2/p)≤gU^(2/p):=an nC.le xI (by positivity)
   refine⟨?_,?_⟩
   ·unfold lamLo
    rw[div_mul_eq_mul_div,dV (by positivity)]
    calc
      gS^(2/p)*(a^2+‖w‖^2)≤α^(2/p)*(a^2+‖w‖^2):=aa u3 (by positivity)
     _≤α^(2/p)*((2+2*(gU/gS)^2)*((a+b)^2+‖w‖^2)):=
       O BU (by positivity)
     _=α^(2/p)*((a+b)^2+‖w‖^2)*(2+2*(gU/gS)^2):=by ring
   ·unfold lamHi
    calc
      α^(2/p)*((a+b)^2+‖w‖^2)≤gU^(2/p)*((a+b)^2+‖w‖^2):=aa u4 (by positivity)
     _≤gU^(2/p)*((2+2*(gU/gS)^2)*(a^2+‖w‖^2)):=
       O BT (by positivity)
     _=gU^(2/p)*(2+2*(gU/gS)^2)*(a^2+‖w‖^2):=by ring
 ·refine⟨?_,?_⟩
  ·intro u v
   simp[real_inner_smul_left,real_inner_smul_right]
  ·intro v
   simp only[ed,ContinuousLinearMap.id_apply,aW,aT];refine⟨?_,?_⟩
   ·unfold lamLo
    exact aa
     (eY (o ip.le _) (by linarith)) (aG ‖v‖)
   ·unfold lamHi
    have h1:gS^(2/p)≤gU^(2/p):=an ip.le hC (by positivity)
    have h2:gU^(2/p)≤gU^(2/p)*(2+2*(gU/gS)^2):=le_mul_of_one_le_right (o uG.le _) (by linarith)
    exact aa (h1.trans h2) (aG ‖v‖)
lemma jC {n:ℕ}:
  Continuous (fun ab:f4 n × f4 n=>jo ab.1 ab.2):=by
 have Ev:(fun ab:f4 n × f4 n=>jo ab.1 ab.2)=
   fun ab=>ContinuousLinearMap.smulRightL ℝ (f4 n) (f4 n)
    (InnerProductSpace.toDual ℝ (f4 n) ab.2) ab.1:=by
  ext ⟨a,b⟩ v;simp[jo,InnerProductSpace.toDual_apply_apply]
 rw[Ev]
 exact((ContinuousLinearMap.smulRightL ℝ (f4 n) (f4 n)).continuous.comp
  ((InnerProductSpace.toDual ℝ (f4 n)).continuous.comp bh)).clm_apply continuous_fst
lemma lR {n:ℕ} (p gS gU:ℝ):
  Measurable (fun fg:f4 n × f4 n=>ja p gS gU fg.1 fg.2):=by
 have Cc:Measurable (fun fg:f4 n × f4 n=>‖fg.2‖^p):=measurable_snd.norm.pow_const p
 have AJ:Measurable (fun fg:f4 n × f4 n=>‖fg.2‖^(p-1)):=measurable_snd.norm.pow_const (p-1)
 have vI:Measurable (fun fg:f4 n × f4 n=>inner ℝ fg.1 fg.2):=(continuous_fst.inner bh).measurable
 have tY:gp {fg:f4 n × f4 n | fg.2≠0}:=(isClosed_eq bh aS).measurableSet.compl;have q4:gp {fg:f4 n × f4 n | gS*‖fg.2‖^p ≤ inner ℝ fg.1 fg.2}:=measurableSet_le (measurable_const.mul Cc) vI;have hm3:gp {fg:f4 n × f4 n | ‖fg.1‖≤gU*‖fg.2‖^(p-1)}:=measurableSet_le continuous_fst.norm.measurable (measurable_const.mul AJ)
 have hs:gp {fg:f4 n × f4 n |
   fg.2≠0∧gS*‖fg.2‖^p ≤ inner ℝ fg.1 fg.2∧‖fg.1‖≤gU*‖fg.2‖^(p-1)}:=tY.inter (q4.inter hm3)
 have hg:Measurable (fun fg:f4 n × f4 n=>‖fg.2‖⁻¹•fg.2):=measurable_snd.norm.inv.smul bZ
 have sK:Measurable (fun fg:f4 n × f4 n=>inner ℝ fg.1 fg.2/‖fg.2‖^p):=vI.div Cc
 have hh:Measurable (fun fg:f4 n × f4 n =>
   (inner ℝ fg.1 fg.2/‖fg.2‖^p)⁻¹ •
    ((‖fg.2‖^(p-1))⁻¹•fg.1 -
     (inner ℝ fg.1 fg.2/‖fg.2‖^p)•(‖fg.2‖⁻¹•fg.2))):=
  sK.inv.smul ((AJ.inv.smul fT).sub (sK.smul hg))
 have vp:=jC.measurable.comp (hg.prodMk hh);have tK:=jC.measurable.comp (hh.prodMk hg);have hr3:=jC.measurable.comp (hh.prodMk hh);have FU:Measurable (fun _:f4 n × f4 n=>ContinuousLinearMap.id ℝ (f4 n)):=ex
 have kL:=((FU.add vp).add tK).add hr3;exact Measurable.ite hs ((sK.pow_const (2/p)).smul kL) ex
def gC {n:ℕ} (p:ℝ) (M:f4 n →L[ℝ] f4 n) (ζ:f4 n):f4 n:=(inner ℝ (M ζ) ζ)^((p-2)/2)•M ζ
def gB {n:ℕ} (p:ℝ) (M:f4 n →L[ℝ] f4 n) (ζ:f4 n):ℝ:=(1/p)*(inner ℝ (M ζ) ζ)^(p/2)
@[simp] lemma opOfMat_zero {n:ℕ} (p:ℝ) (M:f4 n →L[ℝ] f4 n):
  gC p M 0=0:=by
 simp[gC]
@[simp] lemma potOfMat_zero {n:ℕ} {p:ℝ} (hp:0<p) (M:f4 n →L[ℝ] f4 n):
  gB p M 0=0:=by
 simp[gB,Real.zero_rpow (by positivity:p/2≠0)]
lemma mR {n:ℕ} {p gS gU:ℝ} (hp:1<p) (ip:0<gS)
  {F G:f4 n} (ok:gS*‖G‖^p ≤ inner ℝ F G)
  (hgrow:‖F‖≤gU*‖G‖^(p-1)):
  gC p (ja p gS gU F G) G=F:=by
 by_cases hG:G=0
 ·subst hG
  rw[opOfMat_zero]
  have hF0:‖F‖≤0:=by
   simpa [aQ (by linarith:p-1≠0)] using hgrow
  exact(norm_le_zero_iff.mp hF0).symm
 ·have gV:p≠0:=by linarith
  have un:G≠0∧gS*‖G‖^p ≤ inner ℝ F G∧‖F‖≤gU*‖G‖^(p-1):=⟨hG,ok,hgrow⟩;set r:ℝ:=‖G‖;have hr:0<r:=norm_pos_iff.mpr hG;have nD:0<r^p:=be hr p;set g:f4 n:=r⁻¹•G;set α:ℝ:=inner ℝ F G/r^p;have sK:0<α:=aE ip ((c5 nD).mpr ok);set h:f4 n:=α⁻¹•((r^(p-1))⁻¹•F - α•g)
  have hM:ja p gS gU F G=α^(2/p)•(ContinuousLinearMap.id ℝ (f4 n)+jo g h+jo h g+jo h h):=by
   unfold ja;rw[eU un]
  have hgG:inner ℝ g G=r:=by
   simp only[g,aW,aT];change r⁻¹*r^2=r;field_simp[hr.ne']
  have hhG:inner ℝ h G=0:=by
   simp only[h,g,aW,bC,aT]
   have h1:(r^(p-1))⁻¹*inner ℝ F G=α*r:=by
    simp only[α,fV]
    have nZ:r^p=r^(p-1)*r:=by
     rw[← bc hr.ne'];ring_nf
    rw[nZ,mul_inv];field_simp[hr.ne']
   have h2:r⁻¹*r^2=r:=by field_simp[hr.ne']
   rw[h1,h2,dl,cB]
  have Gc:ja p gS gU F G G=(α^(2/p-1)*r^(2-p))•F:=by
   rw[hM];simp only[ed,add_apply,ContinuousLinearMap.id_apply,kI,hhG,hgG,dS,cv]
   have hgh:G+r•h=(α⁻¹*r*(r^(p-1))⁻¹)•F:=by
    simp only[h,g,dX,smul_smul];have h1:r*(α⁻¹*(α*r⁻¹))=1:=by field_simp[hr.ne',sK.ne']
    rw[h1,ec,add_sub_cancel];congr 1;ring
   rw[hgh,smul_smul];congr 1
   have ha:α^(2/p)*α⁻¹=α^(2/p-1):=by
    rw[← fq α,← bP sK];ring_nf
   have hb:r*(r^(p-1))⁻¹=r^(2-p):=by
    rw[← e9 hr.le,cj,← bc hr.ne'];ring_nf
   calc
     α^(2/p)*(α⁻¹*r*(r^(p-1))⁻¹)=(α^(2/p)*α⁻¹)*(r*(r^(p-1))⁻¹):=by ring
    _=α^(2/p-1)*r^(2-p):=by rw[ha,hb]
  have EW:inner ℝ (ja p gS gU F G G) G=α^(2/p)*r^2:=by
   rw[Gc,aW];have hFG:inner ℝ F G=α*r^p:=(div_eq_iff nD.ne').mp rfl;rw[hFG]
   have ha:α^(2/p-1)*α=α^(2/p):=by
    rw[← bc sK.ne'];ring_nf
   have hb:r^(2-p)*r^p=r^(2:ℝ):=by
    rw[← bP hr];ring_nf
   rw[aK] at hb
   calc
     α^(2/p-1)*r^(2-p)*(α*r^p)=(α^(2/p-1)*α)*(r^(2-p)*r^p):=by ring
    _=α^(2/p)*r^2:=by rw[ha,hb]
  unfold gC;rw[EW,Gc,smul_smul]
  suffices qp:(α^(2/p)*r^2)^((p-2)/2)*(α^(2/p-1)*r^(2-p))=1 by rw[qp,ec]
  rw[aD (o sK.le _) (aG r),← af sK.le,← aK r,← af hr.le]
  have sE:α^(2/p*((p-2)/2))*α^(2/p-1)=1:=by
   rw[← bP sK];have:2/p*((p-2)/2)+(2/p-1)=0:=by field_simp[gV];ring
   rw[this,fW]
  have hcb:r^(2*((p-2)/2))*r^(2-p)=1:=by
   rw[← bP hr];have:2*((p-2)/2)+(2-p)=0:=by ring
   rw[this,fW]
  calc
   α^(2/p*((p-2)/2))*r^(2*((p-2)/2))*(α^(2/p-1)*r^(2-p))
   =(α^(2/p*((p-2)/2))*α^(2/p-1))*
     (r^(2*((p-2)/2))*r^(2-p)):=by ring
   _=1:=by rw[sE,hcb,d6]
lemma iY {n:ℕ} {p gA gz:ℝ} (hp:1<p)
  (h1:0<gA) (il:gA≤gz) {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (ζ:f4 n):
  gA^(p/2)*‖ζ‖^p ≤ inner ℝ (gC p M ζ) ζ∧‖gC p M ζ‖≤gz^(p/2)*‖ζ‖^(p-1):=by
 have h2:0<gz:=h1.trans_le il;by_cases rx:ζ=0
 ·subst rx
  simp[Real.zero_rpow (by linarith:p≠0),Real.zero_rpow (by linarith:p-1≠0)]
 ·have hq:0 < inner ℝ (M ζ) ζ:=hM.quad_pos h1 rx
  have ys:inner ℝ (gC p M ζ) ζ=(inner ℝ (M ζ) ζ)^(p/2):=by
   rw[gC,aW];rw[← bc hq.ne'];congr 1;ring
  refine⟨?_,?_⟩
  ·rw[ys]
   calc
     gA^(p/2)*‖ζ‖^p=(gA*‖ζ‖^2)^(p/2):=by
      rw[aD h1.le (aG ‖ζ‖),← aK ‖ζ‖,← af (l ζ)];ring_nf
    _≤(inner ℝ (M ζ) ζ)^(p/2):=
      an (by positivity) (hM.2 ζ).1 (by positivity)
  ·have AL:‖M ζ‖≤gz^((1:ℝ)/2)*(inner ℝ (M ζ) ζ)^((1:ℝ)/2):=by
    have oF:=hM.norm_apply_sq_le h1.le ζ
    have qP:(gz^((1:ℝ)/2)*(inner ℝ (M ζ) ζ)^((1:ℝ)/2))^2=gz*inner ℝ (M ζ) ζ:=by
     rw[mul_pow,← cE (gz^_),← cE ((inner ℝ _ _)^_),← af h2.le,← af hq.le];norm_num
    rw[← qP] at oF;exact dN oF (by positivity)
   rw[gC,a4,Y,bg (be hq _)]
   calc
     (inner ℝ (M ζ) ζ)^((p-2)/2)*‖M ζ‖≤(inner ℝ (M ζ) ζ)^((p-2)/2)*(gz^((1:ℝ)/2)*(inner ℝ (M ζ) ζ)^((1:ℝ)/2)):=O AL (by positivity)
    _=gz^((1:ℝ)/2)*(inner ℝ (M ζ) ζ)^((p-1)/2):=by
      have qZ:(inner ℝ (M ζ) ζ)^((p-2)/2)*(inner ℝ (M ζ) ζ)^((1:ℝ)/2)=(inner ℝ (M ζ) ζ)^((p-1)/2):=by
       rw[← bP hq];congr 1;ring
      calc
       (inner ℝ (M ζ) ζ)^((p-2)/2)*(gz^((1:ℝ)/2)*(inner ℝ (M ζ) ζ)^((1:ℝ)/2))
       =gz^((1:ℝ)/2)*
         ((inner ℝ (M ζ) ζ)^((p-2)/2)*(inner ℝ (M ζ) ζ)^((1:ℝ)/2)):=by ring
       _=gz^((1:ℝ)/2)*(inner ℝ (M ζ) ζ)^((p-1)/2):=by rw[qZ]
    _≤gz^((1:ℝ)/2)*(gz*‖ζ‖^2)^((p-1)/2):=
      O
       (an hq.le (hM.2 ζ).2 (by linarith)) (by positivity)
    _=gz^(p/2)*‖ζ‖^(p-1):=by
      rw[aD h2.le (aG ‖ζ‖),← aK ‖ζ‖,← af (l ζ),← cx,← bP h2];have i8:(1:ℝ)/2+(p-1)/2=p/2:=by ring
      have kb:(2:ℝ)*((p-1)/2)=p-1:=by ring
      rw[i8,kb]
lemma kS {n:ℕ} {M:f4 n →L[ℝ] f4 n}
  (Dj:∀ u v,inner ℝ (M u) v=inner ℝ u (M v)) (ζ:f4 n):
  HasFDerivAt (fun v=>inner ℝ (M v) v) ((2:ℝ)•innerSL ℝ (M ζ)) ζ:=by
 have h1:HasFDerivAt (fun v:f4 n=>M v) M ζ:=M.hasFDerivAt
 have h2:HasFDerivAt (fun v:f4 n=>v) (ContinuousLinearMap.id ℝ (f4 n)) ζ:=hasFDerivAt_id ζ
 refine(h1.inner ℝ h2).congr_fderiv ?_
 ext w;change inner ℝ (M ζ) w+inner ℝ (M w) ζ=2*inner ℝ (M ζ) w;have:inner ℝ (M w) ζ=inner ℝ (M ζ) w:=by rw[Dj w ζ,bH]
 linarith
lemma j4 {n:ℕ} {p gA gz:ℝ} (hp:1<p)
  (h1:0<gA) (il:gA≤gz) {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (ζ:f4 n):
  HasFDerivAt (gB p M) (innerSL ℝ (gC p M ζ)) ζ:=by
 have h2:0<gz:=h1.trans_le il;by_cases rx:ζ=0
 ·subst rx
  rw[opOfMat_zero,map_zero,hasFDerivAt_iff_isLittleO_nhds_zero];rw[Asymptotics.isLittleO_iff];intro c hc;have kn:0<(c/((1/p)*gz^(p/2)))^(1/(p-1)):=by positivity
  filter_upwards[b1 (0:f4 n) kn] with h hh
  simp only[eV,potOfMat_zero (by linarith:0<p),cY,zero_apply,Y]
  have rM:0 ≤ inner ℝ (M h) h:=hM.quad_nonneg h1.le h
  have vs:0≤gB p M h:=by
   unfold gB;exact aF (by positivity) (o rM _)
  rw[ba vs];by_cases hh0:h=0
  ·subst hh0;simp[potOfMat_zero (by linarith:0<p)]
  ·have Ce:0<‖h‖:=norm_pos_iff.mpr hh0
   have DW:‖h‖<(c/((1/p)*gz^(p/2)))^(1/(p-1)):=by
    simpa [eP] using hh
   have Dy:‖h‖^(p-1)≤c/((1/p)*gz^(p/2)):=by
    calc
      ‖h‖^(p-1)≤((c/((1/p)*gz^(p/2)))^(1/(p-1)))^(p-1):=an Ce.le DW.le (by linarith)
     _=c/((1/p)*gz^(p/2)):=by
       rw[← af (by positivity),bE (by linarith),ay]
   have hK:0<(1/p)*gz^(p/2):=by positivity
   calc
     gB p M h≤(1/p)*(gz*‖h‖^2)^(p/2):=by
      unfold gB
      exact O
       (an rM (hM.2 h).2 (by positivity)) (by positivity)
    _=(1/p)*gz^(p/2)*‖h‖^(p-1)*‖h‖:=by
      rw[aD h2.le (aG ‖h‖),← aK ‖h‖,← af Ce.le]
      have:‖h‖^(2*(p/2))=‖h‖^(p-1)*‖h‖:=by
       rw[← bc Ce.ne'];congr 1;ring
      rw[this];ring
    _≤c*‖h‖:=by
      refine aa ?_ Ce.le
      have:=O Dy hK.le;rwa[bb _ hK.ne'] at this
 ·have hq:0 < inner ℝ (M ζ) ζ:=hM.quad_pos h1 rx
  have ye:=kS hM.1 ζ
  have nD:HasFDerivAt (fun v=>(inner ℝ (M v) v)^(p/2))
    ((p/2*(inner ℝ (M ζ) ζ)^(p/2-1))•((2:ℝ)•innerSL ℝ (M ζ))) ζ :=
   ye.rpow_const (Or.inl hq.ne')
  refine(nD.const_mul (1/p)).congr_fderiv ?_
  ext w;simp only[ed,innerSL_apply_apply,gC,aW,bd];have pB:p/2-1=(p-2)/2:=by ring
  rw[pB];field_simp[show p≠0 by linarith]
lemma jj {n:ℕ} {p gA gz:ℝ}
  (h1:0<gA) {M:f4 n →L[ℝ] f4 n} (hM:gF gA gz M)
  (η d:f4 n) {s:ℝ} (hs:η+s•d≠0):
  HasDerivAt (fun t:ℝ=>inner ℝ (gC p M (η+t•d)) d)
   ((inner ℝ (M (η+s•d)) (η+s•d))^((p-2)/2)*inner ℝ (M d) d +
    (p-2)*(inner ℝ (M (η+s•d)) (η+s•d))^((p-4)/2)*(inner ℝ (M (η+s•d)) d)^2) s:=by
 set v:ℝ→f4 n:=fun t=>η+t•d
 have hv:HasDerivAt v d s:=(((dU s).smul_const d).const_add η).congr_deriv (by simp)
 have qR:0 < inner ℝ (M (v s)) (v s):=hM.quad_pos h1 hs
 have ye:HasDerivAt (fun t=>inner ℝ (M (v t)) (v t))
   (2*inner ℝ (M (v s)) d) s :=
  ((kS hM.1 (v s)).comp_hasDerivAt s hv).congr_deriv (by
   simp[innerSL_apply_apply])
 have nD:HasDerivAt (fun t=>(inner ℝ (M (v t)) (v t))^((p-2)/2))
   ((2*inner ℝ (M (v s)) d)*((p-2)/2)*(inner ℝ (M (v s)) (v s))^((p-2)/2-1)) s :=
  ye.rpow_const (Or.inl qR.ne')
 have tZ:HasDerivAt (fun t=>inner ℝ (M (v t)) d) (inner ℝ (M d) d) s:=by
  have hMv:HasDerivAt (fun t=>M (v t)) (M d) s:=M.hasFDerivAt.comp_hasDerivAt s hv
  exact(hMv.inner ℝ (cN s d)).congr_deriv (by simp)
 have yI:(fun t:ℝ=>inner ℝ (gC p M (v t)) d)=fun t=>(inner ℝ (M (v t)) (v t))^((p-2)/2)*inner ℝ (M (v t)) d:=by
  ext t;simp[gC,real_inner_smul_left]
 rw[yI];refine(nD.mul tZ).congr_deriv ?_
 have:(p-2)/2-1=(p-4)/2:=by ring
 rw[this];ring
lemma lQ {n:ℕ} {p gA gz:ℝ}
  (h1:0<gA) {M:f4 n →L[ℝ] f4 n} (hM:gF gA gz M)
  (v d:f4 n) (hv:v≠0):
  min 1 (p-1)*(inner ℝ (M v) v)^((p-2)/2)*inner ℝ (M d) d ≤
   (inner ℝ (M v) v)^((p-2)/2)*inner ℝ (M d) d+(p-2)*(inner ℝ (M v) v)^((p-4)/2)*(inner ℝ (M v) d)^2:=by
 have hq:0 < inner ℝ (M v) v:=hM.quad_pos h1 hv;have hdd:0 ≤ inner ℝ (M d) d:=hM.quad_nonneg h1.le d;by_cases hp2:2≤p
 ·have mZ:min 1 (p-1)=1:=min_eq_left (by linarith)
  rw[mZ,c7];have:0≤(p-2)*(inner ℝ (M v) v)^((p-4)/2)*(inner ℝ (M v) d)^2:=aF (aF (by linarith) (o hq.le _)) (aG _)
  linarith
 ·push Not at hp2
  have mZ:min 1 (p-1)=p-1:=min_eq_right (by linarith)
  rw[mZ];have rX:=hM.cauchy_schwarz h1.le v d
  have qZ:(inner ℝ (M v) v)^((p-4)/2)*(inner ℝ (M v) d)^2≤(inner ℝ (M v) v)^((p-2)/2)*inner ℝ (M d) d:=by
   calc
     (inner ℝ (M v) v)^((p-4)/2)*(inner ℝ (M v) d)^2≤(inner ℝ (M v) v)^((p-4)/2)*(inner ℝ (M v) v*inner ℝ (M d) d):=O rX (o hq.le _)
    _=(inner ℝ (M v) v)^((p-2)/2)*inner ℝ (M d) d:=by
      rw[← cx];congr 1
      rw[← bc hq.ne'];congr 1;ring
  nlinarith
lemma iz {n:ℕ} {p gA gz:ℝ} (hp:1<p)
  (h1:0<gA) (il:gA≤gz) {X:Type*} [TopologicalSpace X]
  {M:X→f4 n →L[ℝ] f4 n} (mj:Continuous M)
  (hM:∀ x,gF gA gz (M x)):
  Continuous (fun q:X × f4 n=>gC p (M q.1) q.2):=by
 rw[fM]
 rintro ⟨xu,pT⟩
 by_cases nS:pT=0
 ·subst nS
  rw[ContinuousAt,dK,d4];intro ε iH;have h2:0<gz:=h1.trans_le il;have gG:0<(ε/gz^(p/2))^(1/(p-1)):=by positivity
  have lV:∀ᶠ q:X × f4 n in nhds (xu,(0:f4 n)),‖q.2‖<(ε/gz^(p/2))^(1/(p-1)):=by
   have:Metric.ball (0:f4 n) ((ε/gz^(p/2))^(1/(p-1)))∈nhds (0:f4 n):=b1 0 gG;filter_upwards[continuous_snd.continuousAt.preimage_mem_nhds this] with q hq
   simpa [eP] using hq
  filter_upwards[lV] with⟨x,ζ⟩ z4
  simp only[opOfMat_zero,cY,eP,ak (l _)];by_cases rx:ζ=0
  ·simp[rx,iH]
  ·have hn:0<‖ζ‖:=norm_pos_iff.mpr rx
   calc
     ‖gC p (M x) ζ‖≤gz^(p/2)*‖ζ‖^(p-1):=(iY hp h1 il (hM x) ζ).2
    _<gz^(p/2)*((ε/gz^(p/2))^(1/(p-1)))^(p-1):=
      cn (fr hn.le z4 (by linarith)) (by positivity)
    _=ε:=by
      rw[← af (by positivity),bE (by linarith),ay,bb _ (by positivity)]
 ·have om:Continuous (fun q:X × f4 n=>M q.1 q.2):=(mj.comp continuous_fst).clm_apply bh
  have nh:Continuous (fun q:X × f4 n=>inner ℝ (M q.1 q.2) q.2):=om.inner bh
  have kn:inner ℝ (M xu pT) pT≠0:=((hM xu).quad_pos h1 nS).ne';exact((nh.continuousAt.rpow_const (Or.inl kn)).smul om.continuousAt)
lemma mh {n:ℕ} {p gA gz:ℝ} (hp:1<p)
  (h1:0<gA) (il:gA≤gz) {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M):Continuous (gC p M):=by
 rw[fM];intro pT;by_cases nS:pT=0
 ·subst nS
  rw[ContinuousAt,d4];intro ε iH;have h2:0<gz:=h1.trans_le il
  filter_upwards[b1 (0:f4 n)
   (show 0<(ε/gz^(p/2))^(1/(p-1)) by positivity)] with ζ rx
  simp only[opOfMat_zero,eP] at rx ⊢;by_cases hz:ζ=0
  ·simp[hz,iH]
  ·calc
    ‖gC p M ζ‖≤gz^(p/2)*‖ζ‖^(p-1):=(iY hp h1 il hM ζ).2
    _<gz^(p/2)*((ε/gz^(p/2))^(1/(p-1)))^(p-1):=
      cn (fr (l ζ) (by simpa using rx) (by linarith))
       (by positivity)
    _=ε:=by
      rw[← af (by positivity),bE (by linarith),ay,bb _ (by positivity)]
 ·exact(((M.continuous.inner aZ).continuousAt.rpow_const
   (Or.inl (hM.quad_pos h1 nS).ne')).smul M.continuous.continuousAt)
lemma nO {n:ℕ} {p gA gz:ℝ} (hp:1<p)
  (h1:0<gA) (il:gA≤gz)
  {M:f4 n × ℝ→f4 n →L[ℝ] f4 n}
  (mj:ContDiff ℝ e M)
  (hM:∀ xt,gF gA gz (M xt)):
  gv p (fun x t ζ=>gC p (M (x,t)) ζ):=by
 let F:(f4 n × ℝ) × f4 n→f4 n:=fun q=>gC p (M q.1) q.2
 have om:ContDiff ℝ e (fun q:(f4 n × ℝ) × f4 n=>M q.1 q.2):=(mj.comp contDiff_fst).clm_apply contDiff_snd
 have nh:ContDiff ℝ e (fun q:(f4 n × ℝ) × f4 n=>inner ℝ (M q.1 q.2) q.2):=om.inner ℝ contDiff_snd
 refine⟨iz hp h1 il mj.continuous hM,?_,?_,?_⟩
 ·intro q hq
  have kn:inner ℝ (M q.1 q.2) q.2≠0:=((hM q.1).quad_pos h1 hq).ne';exact((nh.contDiffAt.rpow_const_of_ne kn).smul om.contDiffAt).contDiffWithinAt
 ·intro ζ
  by_cases rx:ζ=0
  ·subst rx
   simpa [opOfMat_zero] using (contDiff_const:ContDiff ℝ e
    (fun _:f4 n × ℝ=>(0:f4 n)))
  ·have uu:ContDiff ℝ e (fun xt:f4 n × ℝ=>M xt ζ):=mj.clm_apply contDiff_const
   have Ds:ContDiff ℝ e (fun xt:f4 n × ℝ=>inner ℝ (M xt ζ) ζ):=uu.inner ℝ contDiff_const
   rw[contDiff_iff_contDiffAt];intro xt;have kn:inner ℝ (M xt ζ) ζ≠0:=((hM xt).quad_pos h1 rx).ne';exact(Ds.contDiffAt.rpow_const_of_ne kn).smul uu.contDiffAt
 ·intro m hm
  have pB:(p-2)/2=(m:ℝ):=by rw[hm];ring
  change ContDiff ℝ e (fun q:(f4 n × ℝ) × f4 n=>gC p (M q.1) q.2)
  have E6:(fun q:(f4 n × ℝ) × f4 n=>gC p (M q.1) q.2)=fun q=>(inner ℝ (M q.1 q.2) q.2)^m•M q.1 q.2:=by
   ext q;simp only[gC,pB,cE]
  rw[E6];exact(nh.pow m).smul om
lemma jr {n:ℕ} (η d:f4 n) (hd:d≠0)
  {s₁ kj:ℝ} (h1:η+s₁•d=0) (h2:η+kj•d=0):s₁=kj:=by
 have ii:(s₁ - kj)•d=0:=by
  rw[fi]
  calc
   s₁•d-kj•d=(η+s₁•d)-(η+kj•d):=by abel
   _=0:=by rw[h1,h2,dl]
 exact sub_eq_zero.mp ((smul_eq_zero.mp ii).resolve_right hd)
lemma ix {n:ℕ} {p gA gz:ℝ} (hp:1<p)
  (h1:0<gA) (il:gA≤gz) {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (η d:f4 n) (hd:d≠0)
  {a b B:ℝ} (oJ:a≤b)
  (hB:∀ s∈Ioo a b,η+s•d≠0 →
   B≤min 1 (p-1)*(inner ℝ (M (η+s•d)) (η+s•d))^((p-2)/2)*inner ℝ (M d) d):
  B*(b-a) ≤ inner ℝ (gC p M (η+b•d)-gC p M (η+a•d)) d:=by
 let g:ℝ→ℝ:=fun t=>inner ℝ (gC p M (η+t•d)) d-B*t
 have hcM:Continuous (gC p M):=mh hp h1 il hM
 have sA:Continuous g :=
  ((hcM.comp (continuous_const.add (continuous_id.smul aS))).inner
   aS).sub (continuous_const.mul aZ)
 have nX:∀ u v:ℝ,a≤u→u≤v→v≤b→(∀ s∈Ioo u v,η+s•d≠0)→g u≤g v:=by
  intro u v hau huv hvb hnz
  have lq:MonotoneOn g (Icc u v):=by
   refine monotoneOn_of_deriv_nonneg (convex_Icc u v) sA.continuousOn ?_ ?_
   ·intro s hs
    rw[interior_Icc] at hs
    exact((jj (p:=p) (gA:=gA) (gz:=gz) h1 hM η d (hnz s hs)).sub
     ((ce s).const_mul B)).differentiableAt.differentiableWithinAt
   ·intro s hs
    rw[interior_Icc] at hs
    have Bk:HasDerivAt g
      ((inner ℝ (M (η+s•d)) (η+s•d))^((p-2)/2)*inner ℝ (M d) d +
       (p-2)*(inner ℝ (M (η+s•d)) (η+s•d))^((p-4)/2)*(inner ℝ (M (η+s•d)) d)^2-B*1) s :=
     (jj (p:=p) (gA:=gA) (gz:=gz) h1 hM η d (hnz s hs)).sub
      ((ce s).const_mul B)
    rw[Bk.deriv];have vB:=lQ (p:=p) (gz:=gz) h1 hM (η+s•d) d (hnz s hs);have hBs:=hB s ⟨bB hau hs.1,aE hs.2 hvb⟩ (hnz s hs);linarith
  exact lq (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
 have DZ:g a≤g b:=by
  by_cases w4:∃ sb∈Ioo a b,η+sb•d=0
  ·rcases w4 with⟨sb,rI,wx⟩
   have i8:g a≤g sb:=nX a sb le_rfl rI.1.le rI.2.le
    (fun s hs hzs=>hs.2.ne (jr η d hd hzs wx))
   have kb:g sb≤g b:=nX sb b rI.1.le rI.2.le le_rfl
    (fun s hs hzs=>hs.1.ne' (jr η d hd hzs wx))
   exact i8.trans kb
  ·push Not at w4
   exact nX a b le_rfl oJ le_rfl w4
 dsimp only[g] at DZ;rw[bC];linarith
lemma jJ {n:ℕ} {p gA gz:ℝ} (hp:1<p)
  (h1:0<gA) (il:gA≤gz) {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (ζ η:f4 n):
  0 ≤ inner ℝ (gC p M ζ - gC p M η) (ζ - η):=by
 by_cases h:ζ=η
 ·subst h;simp
 ·have hd:ζ - η≠0:=sub_ne_zero.mpr h
  have h0:=ix hp h1 il hM η (ζ - η) hd
   (a:=0) (b:=1) (B:=0) (by
    norm_num) (fun s _ hnz=>by
    have mZ:0<min 1 (p-1):=da aU (by linarith)
    exact aF (aF mZ.le
     (o ((hM.quad_pos h1 hnz).le) _)) (hM.quad_nonneg h1.le _))
  simpa using h0
lemma ji {n:ℕ} {p gA gz:ℝ} (hp2:2≤p)
  (h1:0<gA) (il:gA≤gz) {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (ζ η:f4 n):
  (4:ℝ)^(1-p)*gA^(p/2)*‖ζ - η‖^p ≤ inner ℝ (gC p M ζ - gC p M η) (ζ - η):=by
 have hp:1<p:=by linarith
 set d:f4 n:=ζ - η;by_cases hd:d=0
 ·simp[d,hd,sub_eq_zero.mp hd,Real.zero_rpow (by linarith:p≠0)]
 ·have DB:0<‖d‖:=norm_pos_iff.mpr hd
  have jB:(∀ s∈Ioo (0:ℝ) (1/4),‖d‖/4≤‖η+s•d‖)∨(∀ s∈Ioo (3/4:ℝ) 1,‖d‖/4≤‖η+s•d‖):=by
   by_contra jO
   push Not at jO
   rcases jO with⟨⟨s₁,wH,DJ⟩,⟨kj,wG,DI⟩⟩
   have lu:(kj-s₁)*‖d‖=‖(η+kj•d)-(η+s₁•d)‖:=by
    have:(η+kj•d)-(η+s₁•d)=(kj-s₁)•d:=by rw[fi];abel
    rw[this,a4,Y,bg (by linarith[wH.2,wG.1])]
   have Ar:‖(η+kj•d)-(η+s₁•d)‖≤‖η+kj•d‖+‖η+s₁•d‖:=bT _ _;have A6:(1/2:ℝ)*‖d‖≤(kj-s₁)*‖d‖:=aa (by linarith[wH.2,wG.1]) DB.le
   linarith
  set B:ℝ:=(4:ℝ)^(2-p)*gA^(p/2)*‖d‖^p
  have xl:∀ s:ℝ,‖d‖/4≤‖η+s•d‖→
    B≤min 1 (p-1)*(inner ℝ (M (η+s•d)) (η+s•d))^((p-2)/2)*inner ℝ (M d) d:=by
   intro s hns;have mZ:min 1 (p-1)=1:=min_eq_left (by linarith)
   rw[mZ,c7]
   have hq:gA*(‖d‖/4)^2 ≤ inner ℝ (M (η+s•d)) (η+s•d):=
    bV (O
     (bR (by positivity) hns 2) h1.le) (hM.2 _).1
   calc
    B=(gA*(‖d‖/4)^2)^((p-2)/2)*(gA*‖d‖^2):=by
      simp only[B,div_pow];rw[aD h1.le (by positivity),Real.div_rpow (aG ‖d‖) (by positivity),← aK ‖d‖,← af DB.le]
      have Fi:((4:ℝ)^2)^((p-2)/2)=(4:ℝ)^(p-2):=by
       rw[show(4:ℝ)^2=(4:ℝ)^(2:ℝ) by norm_num,← af (by norm_num)];congr 1;ring
      have h4i:((4:ℝ)^(p-2))⁻¹=(4:ℝ)^(-(p-2)):=(e9 (by norm_num:(0:ℝ)≤4) (p-2)).symm
      simp_rw[Fi,fV,h4i]
      have DN:gA^((p-2)/2)*gA=gA^(p/2):=by
       rw[← bc h1.ne'];congr 1;ring
      have Ed:‖d‖^(2*((p-2)/2))*‖d‖^(2:ℝ)=‖d‖^p:=by
       rw[← bP DB];congr 1;ring
      have BV:(4:ℝ)^(-(p-2))=(4:ℝ)^(2-p):=by congr 1;ring
      rw[BV]
      calc
        (4:ℝ)^(2-p)*gA^(p/2)*‖d‖^p=(4:ℝ)^(2-p)*(gA^((p-2)/2)*gA)*(‖d‖^(2*((p-2)/2))*‖d‖^(2:ℝ)):=by rw[DN,Ed]
       _=gA^((p-2)/2)*(‖d‖^(2*((p-2)/2))*(4:ℝ)^(2-p))*
          (gA*‖d‖^(2:ℝ)):=by ring
    _≤(inner ℝ (M (η+s•d)) (η+s•d))^((p-2)/2)*inner ℝ (M d) d:=by
      have rM:0 ≤ inner ℝ (M (η+s•d)) (η+s•d):=bV (by positivity) hq
      exact bL (an (by positivity) hq (by linarith))
       (hM.2 d).1 (by positivity) (o rM _)
  have tL:B*(1/4) ≤ inner ℝ (gC p M ζ - gC p M η) d:=by
   have p7:∀ a b:ℝ,0≤a→a≤b→b≤1 →
     inner ℝ (gC p M (η+b•d)-gC p M (η+a•d)) d ≤ inner ℝ (gC p M ζ - gC p M η) d:=by
    intro a b ha oJ hb
    have hL:0 ≤ inner ℝ (gC p M (η+a•d)-gC p M (η+(0:ℝ)•d)) d:=by
     by_cases y3:a=0
     ·simp[y3]
     ·have:=jJ hp h1 il hM (η+a•d) η
      have ii:(η+a•d) - η=a•d:=by abel
      rw[ii,aB] at this;simpa using cP this (dA ha (Ne.symm y3))
    have hR:0 ≤ inner ℝ (gC p M (η+(1:ℝ)•d)-gC p M (η+b•d)) d:=by
     by_cases y0:b=1
     ·simp[y0]
     ·have:=jJ hp h1 il hM (η+(1:ℝ)•d) (η+b•d)
      have ii:(η+(1:ℝ)•d)-(η+b•d)=(1-b)•d:=by
       rw[fi];abel
      rw[ii,aB] at this;exact cP this (by linarith[dA hb y0])
    have CO:η+(1:ℝ)•d=ζ:=by simp[d]
    have xD:η+(0:ℝ)•d=η:=by simp
    rw[xD] at hL;rw[CO] at hR;simp only[bC] at hL hR ⊢;linarith
   rcases jB with hL | hR
   ·have i8:=ix hp h1 il hM η d hd
     (a:=0) (b:=1/4) (B:=B) (by norm_num) (fun s hs _=>xl s (hL s hs))
    exact(by linarith:B*(1/4)≤_).trans
     (p7 0 (1/4) le_rfl (by norm_num) (by norm_num))
   ·have kb:=ix hp h1 il hM η d hd
     (a:=3/4) (b:=1) (B:=B) (by norm_num) (fun s hs _=>xl s (hR s hs))
    exact(by linarith:B*(1/4)≤_).trans
     (p7 (3/4) 1 (by norm_num) (by norm_num) le_rfl)
  refine bV ?_ tL
  simp only[B]
  have h4:(4:ℝ)^(2-p)*(1/4)=(4:ℝ)^(1-p):=by
   rw[dp,← fq (4:ℝ),← bP (by norm_num:(0:ℝ)<4)]
   congr 1;ring
  have heq4:(4:ℝ)^(2-p)*gA^(p/2)*‖d‖^p*(1/4)=(4:ℝ)^(1-p)*gA^(p/2)*‖d‖^p:=by
   calc
     (4:ℝ)^(2-p)*gA^(p/2)*‖d‖^p*(1/4)=((4:ℝ)^(2-p)*(1/4))*gA^(p/2)*‖d‖^p:=by ring
    _=(4:ℝ)^(1-p)*gA^(p/2)*‖d‖^p:=by rw[h4]
  exact a6 heq4.symm
lemma jh {n:ℕ} {p gA gz:ℝ} (hp:1<p) (hp2:p<2)
  (h1:0<gA) (il:gA≤gz) {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (ζ η:f4 n):
  (p-1)*gz^((p-2)/2)*gA*(‖ζ‖+‖η‖)^(p-2)*‖ζ - η‖^2 ≤ inner ℝ (gC p M ζ - gC p M η) (ζ - η):=by
 have h2:0<gz:=h1.trans_le il;by_cases h:ζ=η
 ·subst h;simp
 ·have hd:ζ - η≠0:=sub_ne_zero.mpr h
  have kL:0<‖ζ‖+‖η‖:=by
   by_contra j3
   have CQ:ζ=0:=norm_le_zero_iff.mp (by linarith[l ζ,l η])
   have xD:η=0:=norm_le_zero_iff.mp (by linarith[l ζ,l η])
   exact h (CQ.trans xD.symm)
  set B:ℝ:=(p-1)*gz^((p-2)/2)*gA*(‖ζ‖+‖η‖)^(p-2)*‖ζ - η‖^2
  have oH:=ix hp h1 il hM η (ζ - η) hd
   (a:=0) (b:=1) (B:=B) (by
    norm_num) (fun s hs hnz=>by
    have mZ:min 1 (p-1)=p-1:=min_eq_right (by linarith)
    rw[mZ]
    have oi:η+s•(ζ - η)=(1-s)•η+s•ζ:=by
     rw[fi,dX,ec];abel
    have wO:‖η+s•(ζ - η)‖≤‖ζ‖+‖η‖:=by
     rw[oi]
     calc
       ‖(1-s)•η+s•ζ‖≤‖(1-s)•η‖+‖s•ζ‖:=eW _ _
      _=(1-s)*‖η‖+s*‖ζ‖:=by
        rw[a4,a4,Y,Y,bg (sub_pos.mpr hs.2),bg hs.1]
      _≤1*‖η‖+1*‖ζ‖:=dD
        (aa (by linarith[hs.1]) (l η))
        (aa hs.2.le (l ζ))
      _=‖ζ‖+‖η‖:=by ring
    have qR:0 < inner ℝ (M (η+s•(ζ - η))) (η+s•(ζ - η)):=hM.quad_pos h1 hnz
    have AC:inner ℝ (M (η+s•(ζ - η))) (η+s•(ζ - η))≤gz*(‖ζ‖+‖η‖)^2 :=
     (hM.2 _).2.trans (O
      (bR (l _) wO 2) h2.le)
    have FO:(gz*(‖ζ‖+‖η‖)^2)^((p-2)/2)≤(inner ℝ (M (η+s•(ζ - η))) (η+s•(ζ - η)))^((p-2)/2):=fN qR AC (by linarith)
    have qP:(gz*(‖ζ‖+‖η‖)^2)^((p-2)/2)=gz^((p-2)/2)*(‖ζ‖+‖η‖)^(p-2):=by
     rw[aD h2.le (aG _),← aK (‖ζ‖+‖η‖),← af kL.le];ring_nf
    calc
     B=(p-1)*(gz^((p-2)/2)*(‖ζ‖+‖η‖)^(p-2))*(gA*‖ζ - η‖^2):=by simp only[B];ring
     _≤(p-1)*(inner ℝ (M (η+s•(ζ - η))) (η+s•(ζ - η)))^((p-2)/2)*
        inner ℝ (M (ζ - η)) (ζ - η):=by
       refine bL (O ?_ (by linarith))
        (hM.2 _).1 (by positivity) (by positivity)
       rwa[← qP])
  simpa using oH
lemma lP {n:ℕ} {p gA gz:ℝ} (hp:1<p)
  (h1:0<gA) (il:gA≤gz) {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) {ζ η:f4 n} (mE:ζ≠η):
  0 < inner ℝ (gC p M ζ - gC p M η) (ζ - η):=by
 have hd:0<‖ζ - η‖:=norm_pos_iff.mpr (sub_ne_zero.mpr mE);by_cases hp2:2≤p
 ·exact aE (by positivity) (ji hp2 h1 il hM ζ η)
 ·push Not at hp2
  have kL:0<‖ζ‖+‖η‖:=aE hd
   ((bT ζ η).trans (le_rfl))
  have h2:0<gz:=h1.trans_le il;exact aE (by positivity) (jh hp hp2 h1 il hM ζ η)
lemma j9 {n:ℕ} {p gA gz:ℝ} (hp:1<p)
  (h1:0<gA) (il:gA≤gz) {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (ζ η:f4 n):
  inner ℝ (gC p M η) (ζ - η)≤gB p M ζ - gB p M η:=by
 let g:ℝ→ℝ:=fun t=>gB p M (η+t•(ζ - η))
 have FX:∀ t:ℝ,HasDerivAt g (inner ℝ (gC p M (η+t•(ζ - η))) (ζ - η)) t:=by
  intro t;have hv:HasDerivAt (fun s:ℝ=>η+s•(ζ - η)) (ζ - η) t:=(((dU t).smul_const (ζ - η)).const_add η).congr_deriv (by simp)
  exact(j4 hp h1 il hM (η+t•(ζ - η))).comp_hasDerivAt t hv
 obtain⟨c,hc,hmv⟩:=cQ g _ (zero_lt_one' ℝ)
  (fun t _=>(FX t).differentiableAt.continuousAt.continuousWithinAt)
  (fun t _=>FX t)
 have x9:gB p M ζ - gB p M η=inner ℝ (gC p M (η+c•(ζ - η))) (ζ - η):=by
  have hg1:g 1=gB p M ζ:=by simp[g]
  have oS:g 0=gB p M η:=by simp[g]
  rw[hg1,oS,cY,div_one] at hmv;exact hmv.symm
 rw[x9];have hm:=jJ hp h1 il hM (η+c•(ζ - η)) η;have ii:(η+c•(ζ - η)) - η=c•(ζ - η):=by abel
 rw[ii,aB] at hm;have ku:0 ≤ inner ℝ (gC p M (η+c•(ζ - η))-gC p M η) (ζ - η):=cP hm hc.1;rw[bC] at ku;linarith
lemma jp {n:ℕ} {p gA gz:ℝ} (hp:1<p)
  (h1:0<gA) (il:gA≤gz) {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (ζ η:f4 n):
  (1/2:ℝ)*inner ℝ (gC p M ((2⁻¹:ℝ)•((2⁻¹:ℝ)•(ζ+η)+ζ)) -
    gC p M ((2⁻¹:ℝ)•(ζ+η)))
    ((2⁻¹:ℝ)•((2⁻¹:ℝ)•(ζ+η)+ζ)-(2⁻¹:ℝ)•(ζ+η))≤
   (1/2)*gB p M ζ+(1/2)*gB p M η -
    gB p M ((2⁻¹:ℝ)•(ζ+η)):=by
 set m:f4 n:=(2⁻¹:ℝ)•(ζ+η);set q:f4 n:=(2⁻¹:ℝ)•(m+ζ);have i8:=j9 hp h1 il hM ζ q;have kb:=j9 hp h1 il hM q m;have xp:=j9 hp h1 il hM η m
 have CP:ζ - q=q-m:=by
  simp only[q];ext i;simp;ring
 have CL:η - m=-(2:ℝ)•(q-m):=by
  simp only[q,m];ext i;simp;ring
 rw[CP] at i8;rw[CL,aB] at xp;simp only[bC];linarith
lemma ju {n:ℕ} {p gA gz:ℝ} (hp2:2≤p)
  (h1:0<gA) (il:gA≤gz) {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (ζ η:f4 n):
  (2:ℝ)^(1-4*p)*gA^(p/2)*‖ζ - η‖^p ≤
   (1/2)*gB p M ζ+(1/2)*gB p M η -
    gB p M ((2⁻¹:ℝ)•(ζ+η)):=by
 have hp:1<p:=by linarith
 set m:f4 n:=(2⁻¹:ℝ)•(ζ+η);set q:f4 n:=(2⁻¹:ℝ)•(m+ζ)
 have zC:q-m=(4⁻¹:ℝ)•(ζ - η):=by
  simp only[q,m];ext i;simp;ring
 have yk:‖q-m‖=4⁻¹*‖ζ - η‖:=by
  rw[zC,a4,Y];norm_num
 have yb:=ji hp2 h1 il hM q m;have yT:=jp hp h1 il hM ζ η;refine bV ?_ ((O yb (by norm_num)).trans yT)
 rw[yk,aD (by norm_num) (l _)]
 have qp:(1/2:ℝ)*(4:ℝ)^(1-p)*(4⁻¹:ℝ)^p=(2:ℝ)^(1-4*p):=by
  have h4a:(4:ℝ)^(1-p)=(2:ℝ)^(2*(1-p)):=by
   rw[show(4:ℝ)=(2:ℝ)^(2:ℝ) by norm_num,← af (by norm_num)]
  have h4b:(4⁻¹:ℝ)^p=(2:ℝ)^(-(2*p)):=by
   rw[show(4⁻¹:ℝ)=(2:ℝ)^(-(2:ℝ)) by norm_num,← af (by norm_num)]
   congr 1;ring
  have Fk:(1/2:ℝ)=(2:ℝ)^(-(1:ℝ)):=by norm_num
  rw[h4a,h4b,Fk,← bP (by norm_num),← bP (by norm_num)]
  congr 1;ring
 have heq:(1/2:ℝ)*((4:ℝ)^(1-p)*gA^(p/2)*((4⁻¹:ℝ)^p*‖ζ - η‖^p))=(2:ℝ)^(1-4*p)*gA^(p/2)*‖ζ - η‖^p:=by
  calc
    (1/2:ℝ)*((4:ℝ)^(1-p)*gA^(p/2)*((4⁻¹:ℝ)^p*‖ζ - η‖^p))=((1/2:ℝ)*(4:ℝ)^(1-p)*(4⁻¹:ℝ)^p)*gA^(p/2)*‖ζ - η‖^p:=by ring
   _=(2:ℝ)^(1-4*p)*gA^(p/2)*‖ζ - η‖^p:=by rw[qp]
 exact a6 heq.symm
lemma jt {n:ℕ} {p gA gz:ℝ} (hp:1<p) (hp2:p<2)
  (h1:0<gA) (il:gA≤gz) {M:f4 n →L[ℝ] f4 n}
  (hM:gF gA gz M) (ζ η:f4 n):
  (1/32:ℝ)*(p-1)*gz^((p-2)/2)*gA*((2:ℝ)*(‖ζ‖+‖η‖))^(p-2)*‖ζ - η‖^2 ≤
   (1/2)*gB p M ζ+(1/2)*gB p M η -
    gB p M ((2⁻¹:ℝ)•(ζ+η)):=by
 by_cases h:ζ=η
 ·subst h;have Fj:(2⁻¹:ℝ)•(ζ+ζ)=ζ:=by ext i;simp;ring
  rw[Fj];simp[sub_self];ring_nf;rfl
 ·set m:f4 n:=(2⁻¹:ℝ)•(ζ+η)
  set q:f4 n:=(2⁻¹:ℝ)•(m+ζ)
  have zC:q-m=(4⁻¹:ℝ)•(ζ - η):=by
   simp only[q,m];ext i;simp;ring
  have yk:‖q-m‖=4⁻¹*‖ζ - η‖:=by
   rw[zC,a4,Y];norm_num
  have yb:=jh hp hp2 h1 il hM q m;have yT:=jp hp h1 il hM ζ η
  have vr:0<‖q‖+‖m‖:=
   aE (norm_pos_iff.mpr (by
    rw[zC];exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr h))) (bT q m)
  have FR:‖m‖≤(1/2)*(‖ζ‖+‖η‖):=by
   calc
    ‖m‖=(1/2)*‖ζ+η‖:=by rw[show m=_ from rfl,a4];norm_num
    _≤(1/2)*(‖ζ‖+‖η‖):=O (eW _ _) (by norm_num)
  have FQ:‖q‖≤‖ζ‖+‖η‖:=by
   calc
    ‖q‖=(1/2)*‖m+ζ‖:=by rw[show q=_ from rfl,a4];norm_num
    _≤(1/2)*(‖m‖+‖ζ‖):=O (eW _ _) (by norm_num)
    _≤‖ζ‖+‖η‖:=by linarith[l ζ,l η]
  have pn:‖q‖+‖m‖≤2*(‖ζ‖+‖η‖):=by
   linarith[l ζ,l η]
  have nD:(2*(‖ζ‖+‖η‖))^(p-2)≤(‖q‖+‖m‖)^(p-2):=fN vr pn (by linarith)
  have h2:0<gz:=h1.trans_le il;refine bV ?_ ((O yb (by norm_num)).trans yT)
  rw[yk]
  calc
   (1/32:ℝ)*(p-1)*gz^((p-2)/2)*gA*(2*(‖ζ‖+‖η‖))^(p-2)*‖ζ - η‖^2
   =(1/2:ℝ)*((p-1)*gz^((p-2)/2)*gA *
      (2*(‖ζ‖+‖η‖))^(p-2)*(4⁻¹*‖ζ - η‖)^2):=by ring
   _≤(1/2:ℝ)*((p-1)*gz^((p-2)/2)*gA *
      (‖q‖+‖m‖)^(p-2)*(4⁻¹*‖ζ - η‖)^2):=by
     refine O (aa
      (O nD (by positivity)) (aG _)) (by norm_num)
def jy (G:Type*) [f5 G] [f6 ℝ G] [gf G]
  {δ:ℝ} (gG:0<δ):gg (0:G):=
 ⟨δ/2,δ,b5 gG,d8 gG⟩
def gM (G:Type*) [f5 G] [f6 ℝ G] [gf G]
  [f9 G] {δ:ℝ} (gG:0<δ):G→ℝ :=
 (jy G gG).normed volume
def gR {G E:Type*} [f5 G] [f6 ℝ G] [gf G]
  [f9 G] [f5 E] [f6 ℝ E]
  {δ:ℝ} (gG:0<δ) (f:G→E):G→E :=
 convolution (gM G gG) f (lsmul ℝ ℝ) volume
lemma iV {G:Type*} [f5 G] [f6 ℝ G]
  [f7 ℝ G] [f9 G] [ga G]
  [(volume:Measure G).IsAddHaarMeasure] (x:G):
  MeasurePreserving (fun y:G=>x-y) volume volume :=
by
 have h:(fun y:G=>x-y)=(fun z:G=>x+z) ∘ Neg.neg:=funext (fun _=>db _ _)
 rw[h];exact(measurePreserving_add_left volume x).comp ⟨measurable_neg,Measure.map_neg_eq_self volume⟩
lemma lc (n:ℕ):(volume:Measure (f4 n × ℝ)).IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure volume volume
lemma iq (G:Type*) [f5 G] [f6 ℝ G]
  [gf G] [f9 G] [ga G]
  [f7 ℝ G] [(volume:Measure G).IsAddHaarMeasure]
  {δ:ℝ} (gG:0<δ) (x:G):
  0≤gM G gG x :=
 (jy G gG).nonneg_normed x
lemma iL (G:Type*) [f5 G] [f6 ℝ G]
  [gf G] [f9 G] [ga G]
  [f7 ℝ G] [(volume:Measure G).IsAddHaarMeasure]
  {δ:ℝ} (gG:0<δ):
  ∫ x:G,gM G gG x=1 :=
 (jy G gG).integral_normed
lemma iy (G:Type*) [f5 G] [f6 ℝ G]
  [gf G] [f9 G] [ga G]
  [f7 ℝ G] [(volume:Measure G).IsAddHaarMeasure]
  {δ:ℝ} (gG:0<δ):
  Integrable (gM G gG) volume :=
 ((jy G gG).contDiff_normed (n:=e)).continuous.integrable_of_hasCompactSupport
  (jy G gG).hasCompactSupport_normed
lemma iW (G:Type*) [f5 G] [f6 ℝ G]
  [gf G] [f9 G] [ga G]
  [f7 ℝ G] [(volume:Measure G).IsAddHaarMeasure]
  {δ:ℝ} (gG:0<δ):
  Function.support (gM G gG)⊆Metric.ball (0:G) δ:=by
 rw[gM,(jy G gG).support_normed_eq];rfl
lemma kR {G E:Type*} [f5 G] [f6 ℝ G]
  [gf G] [f9 G] [ga G]
  [f7 ℝ G] [(volume:Measure G).IsAddHaarMeasure]
  [f5 E] [f6 ℝ E]
  {δ:ℝ} (gG:0<δ) {f:G→E} (hf:gn f volume):
  ContDiff ℝ e (gR gG f):=
 (jy G gG).hasCompactSupport_normed.contDiff_convolution_left
  (lsmul ℝ ℝ) (jy G gG).contDiff_normed hf
lemma i6 {n:ℕ} {gA gz δ:ℝ} (h1:0≤gA) (h2:0≤gz)
  (gG:0<δ) {M:f4 n × ℝ→f4 n →L[ℝ] f4 n}
  (ET:gl M volume)
  (hM:∀ q,gF gA gz (M q)):
  gn M volume∧∀ q,gF gA gz (gR gG M q):=by
 have _:(volume:Measure (f4 n × ℝ)).IsAddHaarMeasure:=lc n
 have qe:gn M volume:=by
  intro q;refine⟨Metric.ball q 1,b1 q aU,?_⟩
  exact Measure.integrableOn_of_bounded measure_ball_lt_top.ne ET
   (Eventually.of_forall (fun z=>(hM z).opNorm_le h1 h2))
 refine⟨qe,fun q=>?_⟩
 have oH:Integrable (fun y:f4 n × ℝ=>gM (f4 n × ℝ) gG y•M (q-y))
   volume:=by
  have xB:=iy (f4 n × ℝ) gG;have ii:gl (fun y:f4 n × ℝ=>M (q-y)) volume:=ET.comp_quasiMeasurePreserving (iV q).quasiMeasurePreserving
  refine(xB.mul_const gz).mono' (xB.aestronglyMeasurable.smul ii)
   (Eventually.of_forall (fun y=>?_))
  rw[a4,Y,ba (iq _ gG y)];exact O ((hM (q-y)).opNorm_le h1 h2) (iq _ gG y)
 have nj:∀ u v:f4 n,
   inner ℝ (gR gG M q u) v=∫ y:f4 n × ℝ,gM (f4 n × ℝ) gG y*inner ℝ (M (q-y) u) v:=by
  intro u v;let L:(f4 n →L[ℝ] f4 n)→L[ℝ] ℝ:=(innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (f4 n) u)
  have hL:∀ T:f4 n →L[ℝ] f4 n,L T=inner ℝ (T u) v:=fun T=>by
   simp[L,real_inner_comm]
  rw[← hL (gR gG M q)];have q3:gR gG M q=∫ y,gM (f4 n × ℝ) gG y•M (q-y):=rfl;rw[q3,← L.integral_comp_comm oH];congr 1;ext y
  show L (gM (f4 n × ℝ) gG y•M (q-y))=_;rw[hL];simp only[ed,aW]
 refine⟨?_,?_⟩
 ·intro u v
  rw[nj u v];let R:(f4 n →L[ℝ] f4 n)→L[ℝ] ℝ:=((innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (f4 n) v));have hR:inner ℝ u (gR gG M q v)=R (gR gG M q):=by simp[R]
  rw[hR];have q3:gR gG M q=∫ y,gM (f4 n × ℝ) gG y•M (q-y):=rfl;rw[q3];rw[← R.integral_comp_comm oH];congr 1;ext y;change gM (f4 n × ℝ) gG y*inner ℝ (M (q-y) u) v=inner ℝ u (gM (f4 n × ℝ) gG y•M (q-y) v);rw[aB,← (hM (q-y)).1 u v]
 ·intro v
  rw[nj v v];have xB:=iy (f4 n × ℝ) gG;have uZ:=iL (f4 n × ℝ) gG
  have qh:Integrable (fun y:f4 n × ℝ=>gM (f4 n × ℝ) gG y*inner ℝ (M (q-y) v) v) volume:=by
   let L:(f4 n →L[ℝ] f4 n)→L[ℝ] ℝ:=(innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (f4 n) v);refine(L.integrable_comp oH).congr (Eventually.of_forall (fun y=>?_))
   change inner ℝ v (gM (f4 n × ℝ) gG y•M (q-y) v)=_;rw[aB,bH]
  refine⟨?_,?_⟩
  ·have j3:∫ y,gM (f4 n × ℝ) gG y*(gA*‖v‖^2)≤∫ y,gM (f4 n × ℝ) gG y*inner ℝ (M (q-y) v) v :=
    aR (xB.mul_const _) qh (fun y=>O ((hM (q-y)).2 v).1 (iq _ gG y))
   rwa[di,uZ,c7] at j3
  ·have j3:∫ y,gM (f4 n × ℝ) gG y*inner ℝ (M (q-y) v) v≤∫ y,gM (f4 n × ℝ) gG y*(gz*‖v‖^2):=
    aR qh (xB.mul_const _) (fun y=>O ((hM (q-y)).2 v).2 (iq _ gG y))
   rwa[di,uZ,c7] at j3
lemma iZ {G E:Type*} [f5 G] [f6 ℝ G]
  [gf G] [f9 G] [ga G]
  [f7 ℝ G] [(volume:Measure G).IsAddHaarMeasure]
  [f5 E] [f6 ℝ E] [f7 ℝ E]
  {r δ:ℝ} (hr:1≤r) (gG:0<δ) {f:G→E}
  (hf:MemLp f (ofReal r) volume):
  MemLp (gR gG f) (ofReal r) volume∧(∫ x:G,‖gR gG f x‖^r)≤∫ x:G,‖f x‖^r:=by
 have iO:0<r:=aE aU hr;have xB:=iy G gG;have qG:∀ y,0≤gM G gG y:=iq G gG;have uZ:∫ y:G,gM G gG y=1:=iL G gG;let ν:Measure G:=volume.withDensity (fun y=>ofReal (gM G gG y))
 have s5:ν univ=1:=by
  simp only[ν,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ];rw[← aA xB (Eventually.of_forall qG),uZ,dj]
 have z1:gc ν:=⟨s5⟩
 have zF:Integrable (fun x:G=>‖f x‖^r) volume:=by
  simpa [ad iO.le] using
   hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr iO) ae
 have lH:Integrable (fun p:G × G=>‖f (p.1-p.2)‖^r) (volume.prod ν):=by
  have wP:gl (fun p:G × G=>‖f (p.1-p.2)‖^r) (volume.prod ν):=by
   have ii:MeasurePreserving (fun p:G × G=>(p.1-p.2,p.2))
     (volume.prod volume) (volume.prod volume):=
    measurePreserving_sub_prod volume volume
   have vZ:gl (fun p:G × G=>‖f (p.1-p.2)‖^r)
     (volume.prod volume):=
    (zF.aestronglyMeasurable.comp_fst).comp_measurePreserving ii
   have hac:(volume:Measure G).prod ν ≪ (volume:Measure G).prod (volume:Measure G):=
    Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
     (fu (volume:Measure G) _)
   exact vZ.mono_ac hac
  rw[integrable_prod_iff' wP];refine⟨Eventually.of_forall (fun y=>?_),?_⟩
  ·simpa using zF.comp_sub_right y
  ·have DP:(fun y:G=>∫ x:G,‖‖f (x-y)‖^r‖)=fun _:G=>∫ x:G,‖f x‖^r:=by
    ext y;simp_rw[ak (o (l _) _)]
    exact fX (fun x:G=>‖f x‖^r) y
   rw[DP];exact ck _
 have tP:∀ᵐ x:G ∂volume,‖gR gG f x‖^r≤∫ y:G,‖f (x-y)‖^r ∂ν:=by
  filter_upwards[lH.prod_right_ae] with x hx
  have vw:MemLp (fun y:G=>‖f (x-y)‖) (ofReal r) ν:=by
   have md:gl (fun y:G=>‖f (x-y)‖) ν :=
    (hf.aestronglyMeasurable.norm.comp_quasiMeasurePreserving
     (iV x).quasiMeasurePreserving).mono_ac
     (fu _ _)
   refine⟨md,?_⟩
   rw[az (ENNReal.ofReal_ne_zero_iff.mpr iO)
    ae]
   simp only[ad iO.le,dp];refine aX (inv_nonneg.mpr iO.le) ?_
   have ol:(∫⁻ y,‖‖f (x-y)‖‖ₑ^r ∂ν)=∫⁻ y,‖‖f (x-y)‖^r‖ₑ ∂ν :=
    bi (fun y=>by
     rw[av (l (f (x-y))),av (o (l (f (x-y))) r),au (l (f (x-y))) iO.le])
   exact(cC ol hx.2).ne
  have zo:Integrable (fun y:G=>‖f (x-y)‖) ν:=vw.integrable (by simpa using hr)
  have n7:‖gR gG f x‖≤∫ y:G,‖f (x-y)‖ ∂ν:=by
   calc
     ‖gR gG f x‖=‖∫ y:G,gM G gG y•f (x-y)‖:=rfl
    _≤∫ y:G,‖gM G gG y•f (x-y)‖:=b4 _
    _=∫ y:G,gM G gG y*‖f (x-y)‖:=by
      congr 1;ext y;rw[a4,Y,ba (qG y)]
    _=∫ y:G,‖f (x-y)‖ ∂ν:=by
      have DE:Measurable (fun y:G=>ofReal (gM G gG y)):=(((jy G gG).contDiff_normed (n:=e)).continuous.measurable).ennreal_ofReal
      have hwd:=integral_withDensity_eq_integral_toReal_smul
       (μ:=(volume:Measure G)) DE
       (ac _ (fun _=>bt))
       (fun y:G=>‖f (x-y)‖)
      rw[hwd];congr 1;ext y;rw[ad (qG y),bd]
  have pw:(∫ y:G,‖f (x-y)‖ ∂ν)^r≤∫ y:G,‖f (x-y)‖^r ∂ν :=
   (convexOn_rpow hr).map_integral_le
    (continuousOn_id.rpow_const (fun _ _=>Or.inr iO.le))
    isClosed_Ici (ac _ (fun _=>l _)) zo hx
  exact(an (l _) n7 iO.le).trans pw
 have qr:gl (gR gG f) volume:=by
  have qe:gn f volume:=hf.locallyIntegrable (by simpa using hr)
  exact(kR gG qe).continuous.aestronglyMeasurable
 have qd:Integrable (fun x:G=>∫ y:G,‖f (x-y)‖^r ∂ν) volume:=lH.integral_prod_left
 have oQ:Integrable (fun x:G=>‖gR gG f x‖^r) volume :=
  qd.mono' ((continuous_id.rpow_const (fun _=>Or.inr iO.le)).comp_aestronglyMeasurable qr.norm)
   (by
     filter_upwards[tP] with x hx
     rwa[ak (o (l _) _)])
 have nG:(∫ x:G,‖gR gG f x‖^r)≤∫ x:G,‖f x‖^r:=by
  calc
    (∫ x:G,‖gR gG f x‖^r)≤∫ x:G,∫ y:G,‖f (x-y)‖^r ∂ν:=dc oQ qd tP
   _=∫ y:G,∫ x:G,‖f (x-y)‖^r ∂volume ∂ν:=by
     rw[← cM _ lH,bj _ lH]
   _=∫ _:G,(∫ x:G,‖f x‖^r) ∂ν:=by
     congr 1;ext y;exact fX (fun x:G=>‖f x‖^r) y
   _=∫ x:G,‖f x‖^r:=by simp[integral_const,probReal_univ]
 have yo:MemLp (gR gG f) (ofReal r) volume:=by
  refine⟨qr,?_⟩
  rw[az (ENNReal.ofReal_ne_zero_iff.mpr iO)
   ae,ad iO.le]
  refine aX (by positivity) ?_
  have j1:=oQ.2;refine(cC (bi (fun x=>?_)) j1).ne
  rw[← bv (gR gG f x),av (l _),av (o (l _) _),au (l _) iO.le]
 exact⟨yo,nG⟩
lemma l5 {G E:Type*} [f5 G] [f6 ℝ G]
  [gf G] [f9 G] [ga G]
  [f7 ℝ G] [(volume:Measure G).IsAddHaarMeasure]
  [f5 E] [f6 ℝ E] [f7 ℝ E]
  {r δ:ℝ} (hr:1≤r) (gG:0<δ) {f:G→E}
  (hf:MemLp f (ofReal r) volume):
  eLpNorm (gR gG f) (ofReal r) volume≤eLpNorm f (ofReal r) volume:=by
 have iO:0<r:=aE aU hr;have⟨hm,j3⟩:=iZ hr gG hf
 have zF:Integrable (fun x:G=>‖f x‖^r) volume:=by
  simpa [ad iO.le] using
   hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr iO) ae
 have hmr:Integrable (fun x:G=>‖gR gG f x‖^r) volume:=by
  simpa [ad iO.le] using
   hm.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr iO) ae
 have Bu:∀ g:G→E,Integrable (fun x=>‖g x‖^r) volume →
   eLpNorm g (ofReal r) volume=(ofReal (∫ x,‖g x‖^r))^(1/r):=by
  intro g hg
  rw[az (ENNReal.ofReal_ne_zero_iff.mpr iO)
   ae,ad iO.le,
   aA hg
    (Eventually.of_forall (fun _=>o (l _) _))]
  congr 1;refine bi (fun x=>?_)
  rw[← bv (g x),av (l _),au (l _) iO.le]
 rw[Bu _ hmr,Bu _ zF];exact ENNReal.rpow_le_rpow (aL j3) (by positivity)
lemma iQ {G E:Type*} [f5 G] [f6 ℝ G]
  [gf G] [f9 G] [ga G]
  [f7 ℝ G] [(volume:Measure G).IsAddHaarMeasure]
  [f5 E] [f6 ℝ E]
  {δ:ℝ} (gG:0<δ) {f:G→E} (hf:gn f volume) (x:G):
  Integrable (fun y:G=>gM G gG y•f (x-y)) volume:=by
 have ii:gn (fun y:G=>f (x-y)) volume:=by
  intro y;refine⟨Metric.ball y 1,b1 y aU,?_⟩
  have DQ:(fun z:G=>x-z) ⁻¹' Metric.ball (x-y) 1=Metric.ball y 1:=by
   ext z;simp only[eI,fG,bA,show x-z-(x-y)=-(z-y) by abel,norm_neg]
  have nk:IntegrableOn f (Metric.ball (x-y) 1) volume:=(hf.integrableOn_isCompact (dY (x-y) 1)).mono_set fD;rw[← DQ]
  have D3:MeasurableEmbedding (fun z:G=>x-z):=by
   have:(fun z:G=>x-z)=(fun w:G=>x+w) ∘ (fun z:G=>-z):=by
    ext z;simp[sub_eq_add_neg]
   rw[this];exact(Homeomorph.addLeft x).isClosedEmbedding.measurableEmbedding.comp (Homeomorph.neg G).isClosedEmbedding.measurableEmbedding
  exact((iV x).integrableOn_comp_preimage D3).mpr nk
 have hC:∃ C:ℝ,∀ y,‖gM G gG y‖≤C:=by
  have hkn:gj (gM G gG):=(jy G gG).hasCompactSupport_normed;have hcn:Continuous (gM G gG):=((jy G gG).contDiff_normed (n:=e)).continuous;obtain⟨C,hC⟩:=hkn.isCompact.exists_bound_of_continuousOn hcn.continuousOn;refine⟨max C 0,fun y=>?_⟩
  by_cases hy:y∈tsupport (gM G gG)
  ·exact(hC y hy).trans (a3 _ _)
  ·rw[ai hy,norm_zero];exact bQ _ _
 rcases hC with⟨C,hC⟩;have nk:IntegrableOn (fun y:G=>C*‖f (x-y)‖) (Metric.closedBall 0 δ) volume:=(ii.integrableOn_isCompact (dY 0 δ)).norm.const_mul C
 refine Integrable.mono' (nk.integrable_indicator et)
  (((jy G gG).contDiff_normed (n:=e)).continuous.aestronglyMeasurable.smul ii.aestronglyMeasurable)
  (Eventually.of_forall (fun y=>?_))
 by_cases hy:y∈Metric.closedBall (0:G) δ
 ·simp only[aH hy,a4]
  exact aa (hC y) (l _)
 ·have h0:gM G gG y=0:=by
   by_contra mE
   exact hy (fD (iW G gG mE))
  simp[indicator_of_notMem hy,h0]
lemma nd {G E:Type*} [f5 G] [f6 ℝ G]
  [gf G] [f9 G] [ga G]
  [f7 ℝ G] [(volume:Measure G).IsAddHaarMeasure]
  [f5 E] [f6 ℝ E]
  {δ:ℝ} (gG:0<δ) {f g:G→E}
  (hf:gn f volume) (hg:gn g volume):
  gR gG (f-g)=gR gG f-gR gG g:=by
 ext x;change (∫ y,gM G gG y•(f (x-y)-g (x-y)))=(∫ y,gM G gG y•f (x-y)) - ∫ y,gM G gG y•g (x-y);simp_rw[dX]
 exact aJ (iQ gG hf x) (iQ gG hg x)
lemma mS {G E:Type*} [f5 G] [f6 ℝ G]
  [gf G] [f9 G] [ga G]
  [f7 ℝ G] [(volume:Measure G).IsAddHaarMeasure]
  [f5 E] [f6 ℝ E] [f7 ℝ E]
  {r:ℝ} (hr:1≤r) {g:G→E} (sA:Continuous g) (hgk:gj g)
  {ε:ℝ} (iH:0<ε):
  ∃ h7:ℝ,0<h7∧∀ (δ:ℝ) (gG:0<δ),δ≤h7→eLpNorm (gR gG g-g) (ofReal r) volume≤ofReal ε:=by
 have nD:(1:ENNReal)≤ofReal r:=by simpa using hr
 have iO:0<r:=aE aU hr;have kU:MemLp g (ofReal r) volume:=sA.memLp_of_hasCompactSupport hgk;obtain⟨R,hR⟩:=(dQ (0:G)).mp hgk.isCompact.isBounded;set S:Set G:=Metric.closedBall (0:G) (|R|+1);have y4:volume S<⊤:=measure_closedBall_lt_top;set zt:ℝ:=(volume S).toReal+1;set η:ℝ:=ε/zt^(1/r);have kK:0<η:=by positivity
 obtain⟨hO,gL,hgu'⟩:=Metric.uniformContinuous_iff.mp
  (hgk.uniformContinuous_of_continuous sA) η kK
 refine⟨min hO 1,da gL aU,fun δ gG nf=>?_⟩
 have A3:gn g volume:=kU.locallyIntegrable nD
 have oG:∀ x:G,‖gR gG g x-g x‖≤S.indicator (fun _=>η) x:=fun x=>by
  by_cases hx:x∈S
  ·rw[aH hx]
   have h1:=iQ gG A3 x;have h2:=(iy G gG).smul_const (g x)
   have lu:gR gG g x-g x=∫ y:G,gM G gG y•(g (x-y)-g x):=by
    have DX:(∫ y:G,gM G gG y•g x)=g x:=by
     rw[integral_smul_const,iL G gG,ec]
    change (∫ y,gM G gG y•g (x-y))-g x=_
    conv_lhs=>rw[← DX]
    rw[← aJ h1 h2];exact aq (ac _ (fun _=>(dX _ _ _).symm))
   rw[lu]
   refine(b4 _).trans ((aR
    ((h1.sub h2).congr (ac _ (fun _=>(dX _ _ _).symm))).norm
    ((iy G gG).mul_const η) (fun y=>?_)).trans
    (by rw[di,iL G gG,c7]))
   by_cases hy:gM G gG y=0
   ·simp[hy]
   ·have FG:‖y‖<hO:=(by simpa using iW G gG hy:‖y‖<δ).trans_le
     (nf.trans (a7 _ _))
    rw[a4,Y,ba (iq G gG y)]
    exact O
     (by simpa [bA] using (hgu' (by simpa [bA] using FG)).le)
     (iq G gG y)
  ·rw[aC hx]
   have hxn:|R|+1<‖x‖:=by simpa [S,Metric.mem_closedBall,bA] using hx
   have DX:g x=0:=ai (fun hm=>by
    have:‖x‖<R:=by simpa using hR hm
    linarith[cZ R])
   have hmx:gR gG g x=0:=by
    show(∫ y:G,gM G gG y•g (x-y))=0
    refine co (ac _ (fun y=>?_))
    by_cases hy:gM G gG y=0
    ·simp[hy]
    ·have FG:‖y‖<1:=(by simpa using iW G gG hy:‖y‖<δ).trans_le
      (nf.trans (a5 _ _))
     have oS:g (x-y)=0:=ai (fun hm=>by
      have:‖x-y‖<R:=by simpa using hR hm
      linarith[cZ R,norm_sub_norm_le x y])
     simp[oS]
   simp[hmx,DX]
 have yt:eLpNorm (S.indicator (fun _:G=>η)) (ofReal r) volume=ofReal η*volume S^(1/r):=by
  simpa [ad iO.le,av kK.le] using
   eLpNorm_indicator_const (μ:=(volume:Measure G)) (c:=η) et
    (ENNReal.ofReal_ne_zero_iff.mpr iO) ae
 have lq:eLpNorm (gR gG g-g) (ofReal r) volume≤eLpNorm (S.indicator (fun _:G=>η)) (ofReal r) volume:=eLpNorm_mono_real fun x=>oG x
 refine lq.trans ?_
 have hvS:volume S^(1/r)=ofReal ((volume S).toReal^(1/r)):=by
  have h1:=au (x:=(volume S).toReal) ah (one_div_nonneg.mpr iO.le);rw[bo y4.ne] at h1;exact h1
 rw[yt,hvS,← ci kK.le];refine aL ?_
 calc
   η*(volume S).toReal^(1/r)≤η*zt^(1/r):=O
    (an ah (by dsimp[zt];linarith) (by positivity)) kK.le
  _=ε:=c3 ε (by positivity)
lemma kk {G E:Type*} [f5 G] [f6 ℝ G]
  [gf G] [f9 G] [ga G]
  [f7 ℝ G] [(volume:Measure G).IsAddHaarMeasure]
  [f5 E] [f6 ℝ E] [f7 ℝ E]
  {r:ℝ} (hr:1≤r) {f:G→E} (hf:MemLp f (ofReal r) volume)
  {ε:ℝ} (iH:0<ε):
  ∃ h7:ℝ,0<h7∧∀ (δ:ℝ) (gG:0<δ),δ≤h7→eLpNorm (gR gG f-f) (ofReal r) volume<ofReal ε:=by
 have nD:(1:ENNReal)≤ofReal r:=by simpa using hr
 obtain⟨g,hgk,Ck,sA,kU⟩:=
  MemLp.exists_hasCompactSupport_eLpNorm_sub_le ae hf
   (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith:0<ε/4)))
 obtain⟨h7,iR,uP⟩:=mS hr sA hgk (by linarith:0<ε/4)
 refine⟨h7,iR,fun δ gG nf=>?_⟩
 have Cg:MemLp (gR gG f) (ofReal r) volume:=(iZ hr gG hf).1;have Cf:MemLp (gR gG g) (ofReal r) volume:=(iZ hr gG kU).1
 have i8:eLpNorm (gR gG f-gR gG g) (ofReal r) volume≤ofReal (ε/4):=by
  rw[← nd gG (hf.locallyIntegrable nD) (kU.locallyIntegrable nD)];exact(l5 hr gG (hf.sub kU)).trans Ck
 have xp:eLpNorm (g-f) (ofReal r) volume≤ofReal (ε/4):=by
  rw[show g-f=-(f-g) by ext x;simp,dy];exact Ck
 have il:eLpNorm ((gR gG f-gR gG g)+(gR gG g-g))
   (ofReal r) volume≤ofReal (ε/2):=
  (bl (Cg.sub Cf).aestronglyMeasurable (Cf.sub kU).aestronglyMeasurable nD).trans
   ((dD i8 (uP δ gG nf)).trans (a6 (by
    rw[← bx (by positivity) (by positivity)];congr 1;ring)))
 rw[show gR gG f-f=((gR gG f-gR gG g)+(gR gG g-g))+(g-f) from
  funext (fun x=>by simp only[Pi.sub_apply,Pi.add_apply];abel)]
 refine(bl ((Cg.sub Cf).add (Cf.sub kU)).aestronglyMeasurable
  (kU.sub hf).aestronglyMeasurable nD).trans_lt ((dD il xp).trans_lt ?_)
 rw[← bx (by positivity) (by positivity)]
 exact(ch iH).mpr (by linarith)
lemma jT {α E:Type*} [f8 α] {μ:Measure α}
  [f5 E] {f:ℕ→α→E} {g:α→E}
  (hm:∀ k:ℕ,gl (f k-g) μ)
  (h:∀ k:ℕ,eLpNorm (f k-g) 1 μ≤ofReal (((1/2:ℝ))^k)):
  ∀ᵐ x ∂μ,Tendsto (fun k=>f k x) atTop (nhds (g x)):=by
 have j1:(∫⁻ x,∑' k:ℕ,‖(f k-g) x‖ₑ ∂μ)<⊤:=by
  rw[dM (fun k=>(hm k).enorm)]
  calc
    (∑' k:ℕ,∫⁻ x,‖f k x-g x‖ₑ ∂μ)≤∑' k:ℕ,ofReal ((1/2:ℝ)^k):=by
     refine c4 (fun k=>?_)
     simpa [fA] using h k
   _=ofReal (∑' k:ℕ,(1/2:ℝ)^k):=
     (cb (fun k=>by positivity)
      (cg (by norm_num) (by norm_num))).symm
   _<⊤:=bt
 filter_upwards[eE (AEMeasurable.tsum (fun k=>(hm k).enorm)) j1.ne]
  with x hx
 have sM:Tendsto (fun k=>‖f k x-g x‖ₑ) atTop (nhds 0):=bI hx.ne
 rw[dK];have mN:Tendsto (fun k=>(‖f k x-g x‖ₑ).toReal) atTop (nhds (0:ENNReal).toReal):=(cK c9).comp sM
 simpa using mN
lemma jQ {n:ℕ} {p gS gU:ℝ}
  (hp:1<p) (ip:0<gS) (hC:gS≤gU)
  {Q':Set (f4 n × ℝ)} (lv:gp Q') (v5:volume Q'<⊤)
  {F G:f4 n × ℝ→f4 n}
  (pI:gl F (volume.restrict Q'))
  (hGm:MemLp G (ofReal p) (f3 Q'))
  (po:∀ q∈Q',gS*‖G q‖^p ≤ inner ℝ (F q) (G q)∧‖F q‖≤gU*‖G q‖^(p-1)):
  ∃ g7:ℕ→f4 n→ℝ→f4 n→f4 n,∃ jf:ℕ→f4 n × ℝ→f4 n →L[ℝ] f4 n,
   (∀ k:ℕ,ContDiff ℝ e (jf k)∧(∀ q,gF (lamLo p gS gU) (lamHi p gS gU) (jf k q))∧(∀ x t ζ,g7 k x t ζ=gC p (jf k (x,t)) ζ)∧gv p (g7 k)∧
    (∀ x t ζ,mL p gS gU*‖ζ‖^p ≤ inner ℝ (g7 k x t ζ) ζ∧‖g7 k x t ζ‖≤lM p gS gU*‖ζ‖^(p-1)))∧
   Tendsto (fun k:ℕ=>∫ q in Q',‖g7 k q.1 q.2 (G q)-F q‖^(p/(p-1))) atTop (nhds 0):=by
 have _:(volume:Measure (f4 n × ℝ)).IsAddHaarMeasure:=lc n;set gA:=lamLo p gS gU;set gz:=lamHi p gS gU;have h1:0<gA:=lA ip;have il:gA≤gz:=kl hp ip hC;have h2:0<gz:=h1.trans_le il
 obtain⟨M,r3⟩:∃ M:f4 n × ℝ→f4 n →L[ℝ] f4 n,∀ q,
   M q=if q∈Q' then ja p gS gU (F q) (G q)
    else gS^(2/p)•ContinuousLinearMap.id ℝ (f4 n):=
  ⟨fun q=>if q∈Q' then ja p gS gU (F q) (G q)
   else gS^(2/p)•ContinuousLinearMap.id ℝ (f4 n),fun _=>rfl⟩
 have oq:∀ q,gF gA gz (M q):=by
  intro q;rw[r3 q];split_ifs
  ·exact jW hp ip hC (F q) (G q)
  ·simpa [ja] using jW hp ip hC 0 0
 have mK:gl M volume:=by
  let M0:f4 n × ℝ→f4 n →L[ℝ] f4 n:=fun q=>ja p gS gU (F q) (G q)
  have BJ:gl M0 (volume.restrict Q'):=
   ((lR p gS gU).comp_aemeasurable
    (pI.aemeasurable.prodMk hGm.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have BI:gl (Q'.indicator M0) volume:=(ff lv).mpr BJ
  have mj:gl
    (Q'ᶜ.indicator (fun _:f4 n × ℝ=>gS^(2/p)•ContinuousLinearMap.id ℝ (f4 n))) volume :=
   aestronglyMeasurable_const.indicator lv.compl
  refine(BI.add mj).congr (Eventually.of_forall (fun q=>?_))
  rw[r3 q];by_cases hq:q∈Q' <;> simp[M0,hq]
 let oL:f4 n →L[ℝ] f4 n:=gS^(2/p)•ContinuousLinearMap.id ℝ (f4 n);let D:f4 n × ℝ→f4 n →L[ℝ] f4 n:=fun q=>M q-oL
 have zg:MemLp D (ofReal 1) volume:=by
  have zh:Integrable D volume:=by
   have qw:Integrable (Q'.indicator (fun _:f4 n × ℝ=>gz+‖oL‖)) volume:=(integrable_indicator_iff lv).mpr (eh v5.ne)
   refine qw.mono' (mK.sub fY) (ac _ (fun q=>?_))
   by_cases hq:q∈Q'
   ·rw[aH hq]
    exact(bT _ _).trans (dD ((oq q).opNorm_le h1.le h2.le) le_rfl)
   ·rw[aC hq]
    simp[D,r3 q,hq,oL]
  rw[dj,memLp_one_iff_integrable];exact zh
 have nX:∀ k:ℕ,∃ (δ:ℝ) (gG:0<δ),
   eLpNorm (gR gG M-M) 1 (f3 Q')≤ofReal ((1/2:ℝ)^k):=by
  intro k
  obtain⟨h7,iR,gG⟩:=kk (le_rfl:(1:ℝ)≤1) zg
   (show(0:ℝ)<(1/2:ℝ)^k by positivity)
  refine⟨h7,iR,?_⟩
  have heq:gR iR M-M=gR iR D-D:=by
   have BH:=(i6 h1.le h2.le iR mK oq).1;have ii:gR iR D=gR iR M-gR iR (fun _=>oL):=nd iR BH (locallyIntegrable_const oL)
   have hc:∀ q:f4 n × ℝ,gR iR (fun _:f4 n × ℝ=>oL) q=oL:=fun q=>by
    show(∫ y:f4 n × ℝ,gM (f4 n × ℝ) iR y•oL)=oL
    rw[integral_smul_const,iL (f4 n × ℝ) iR,ec]
   ext q
   have oF:gR iR D q=gR iR M q-oL:=by
    rw[ii,Pi.sub_apply,hc q]
   simp only[Pi.sub_apply,oF,D];abel_nf
  rw[heq];refine(eLpNorm_mono_measure (gR iR D-D) Measure.restrict_le_self).trans ?_
  have h0:=(gG h7 iR le_rfl).le;rwa[dj] at h0
 choose Cz mw u2 using nX
 obtain⟨jf,m6⟩:∃ jf:ℕ→f4 n × ℝ→f4 n →L[ℝ] f4 n,∀ k,jf k=gR (mw k) M:=⟨fun k=>gR (mw k) M,fun _=>rfl⟩
 obtain⟨g7,kT⟩:∃ g7:ℕ→f4 n→ℝ→f4 n→f4 n,∀ k x t ζ,g7 k x t ζ=gC p (jf k (x,t)) ζ:=⟨fun k x t ζ=>gC p (jf k (x,t)) ζ,fun _ _ _ _=>rfl⟩
 have k1:∀ k,ContDiff ℝ e (jf k):=fun k=>by
  rw[m6 k]
  exact kR (mw k)
   (i6 h1.le h2.le (mw k) mK oq).1
 have nJ:∀ k q,gF gA gz (jf k q):=fun k q=>by
  rw[m6 k];exact(i6 h1.le h2.le (mw k) mK oq).2 q
 have ro:∀ k,gv p (g7 k):=fun k=>by
  have heq:g7 k=fun x t ζ=>gC p (jf k (x,t)) ζ:=funext (fun x=>funext (fun t=>funext (fun ζ=>kT k x t ζ)))
  rw[heq];exact nO hp h1 il (k1 k) (nJ k)
 have ov:∀ k x t ζ,mL p gS gU*‖ζ‖^p ≤ inner ℝ (g7 k x t ζ) ζ∧‖g7 k x t ζ‖≤lM p gS gU*‖ζ‖^(p-1):=fun k x t ζ=>by
  rw[kT k x t ζ];exact iY hp h1 il (nJ k (x,t)) ζ
 refine⟨g7,jf,fun k=>⟨k1 k,nJ k,kT k,ro k,ov k⟩,?_⟩
 have Bt:∀ᵐ q ∂(f3 Q'),Tendsto (fun k=>jf k q) atTop (nhds (M q)):=
  jT
   (fun k=>(k1 k).continuous.aestronglyMeasurable.restrict.sub mK.restrict)
   (fun k=>by rw[m6 k];exact u2 k)
 set p':ℝ:=p/(p-1);have ps:0<p':=c8 (by linarith) (by linarith)
 set pP:ℝ:=gU+lM p gS gU
 have v8:Integrable (fun q=>pP^p'*‖G q‖^p) (volume.restrict Q'):=by
  have hG0:Integrable (fun q=>‖G q‖^p) (volume.restrict Q'):=by
   simpa [ad (by linarith:0≤p)] using
    hGm.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr (by linarith))
     ae
  exact hG0.const_mul (pP^p')
 have uf:∀ k,gl
   (fun q:f4 n × ℝ=>‖g7 k q.1 q.2 (G q)-F q‖^p') (volume.restrict Q'):=by
  intro k;have Fd:Continuous (fun q:(f4 n × ℝ) × f4 n=>gC p (jf k q.1) q.2):=iz hp h1 il (k1 k).continuous (nJ k)
  have Ff:gl (fun q:f4 n × ℝ=>g7 k q.1 q.2 (G q))
    (volume.restrict Q'):=
   (Fd.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hGm.aestronglyMeasurable)).congr (ac _ (fun q=>(kT k q.1 q.2 (G q)).symm))
  exact((Ff.sub pI).norm.aemeasurable.pow_const p').aestronglyMeasurable
 have rh:∀ k,∀ᵐ q ∂(f3 Q'),‖‖g7 k q.1 q.2 (G q)-F q‖^p'‖≤pP^p'*‖G q‖^p:=by
  intro k;filter_upwards[cX lv] with q hq
  rw[ak (o (l _) _)]
  have kL:‖g7 k q.1 q.2 (G q)-F q‖≤pP*‖G q‖^(p-1):=by
   calc
     ‖g7 k q.1 q.2 (G q)-F q‖≤‖g7 k q.1 q.2 (G q)‖+‖F q‖:=bT _ _
    _≤lM p gS gU*‖G q‖^(p-1)+gU*‖G q‖^(p-1):=
      dD (ov k q.1 q.2 (G q)).2 (po q hq).2
    _=pP*‖G q‖^(p-1):=by simp only[pP];ring
  calc
    ‖g7 k q.1 q.2 (G q)-F q‖^p'≤(pP*‖G q‖^(p-1))^p':=an (l _) kL ps.le
   _=pP^p'*‖G q‖^p:=by
     have BS:0≤pP:=cO (ip.le.trans hC) ((nq ip).le.trans
      (kr hp ip hC))
     rw[aD BS (o (l _) _),← af (l _)];have:(p-1)*p'=p:=bb p (by linarith)
     rw[this]
 have nI:∀ᵐ q ∂(f3 Q'),Tendsto (fun k=>‖g7 k q.1 q.2 (G q)-F q‖^p') atTop (nhds 0):=by
  filter_upwards[Bt,cX lv] with q hqM hq
  have hFq:gC p (M q) (G q)=F q:=by
   rw[r3 q,eU hq];exact mR hp ip (po q hq).1 (po q hq).2
  have yj:Tendsto (fun k=>gC p (jf k q) (G q)) atTop
    (nhds (gC p (M q) (G q))):=by
   by_cases hGq:G q=0
   ·simp[hGq]
   ·have om:Tendsto (fun k=>jf k q (G q)) atTop (nhds (M q (G q))):=(ContinuousLinearMap.apply ℝ (f4 n) (G q)).continuous.continuousAt.tendsto.comp hqM
    have ye:Tendsto (fun k=>inner ℝ (jf k q (G q)) (G q)) atTop
      (nhds (inner ℝ (M q (G q)) (G q))):=
     om.inner bw
    have kn:inner ℝ (M q (G q)) (G q)≠0:=((oq q).quad_pos h1 hGq).ne';exact(ye.rpow_const (Or.inl kn)).smul om
  rw[hFq] at yj;simp_rw[← kT _ q.1 q.2 (G q)] at yj
  have ym:Tendsto (fun k=>‖g7 k q.1 q.2 (G q)-F q‖) atTop (nhds 0):=tendsto_iff_norm_sub_tendsto_zero.mp yj
  simpa [aQ ps.ne'] using ym.rpow_const (Or.inr ps.le)
 simpa using aY _ uf v8 rh nI
end P12
namespace P3
lemma gW {n:ℕ} {φ:f4 n→ℝ} (kc:ContDiff ℝ e φ):
  Continuous (gradX φ):=by
 unfold gradX;refine(bD 2 (fun _:Fin n=>ℝ)).comp (cd (fun i=>?_))
 exact(kc.continuous_fderiv (by simp)).clm_apply aS
lemma gZ {n:ℕ} {φ:f4 n→ℝ} {x:f4 n}
  (hx:x∉tsupport φ):gradX φ x=0:=by
 have lV:φ =ᶠ[nhds x] 0:=by
  filter_upwards[(bq φ).isOpen_compl.mem_nhds hx] with y hy
  exact ai hy
 have hfd:fderiv ℝ φ x=0:=(lV.fderiv_eq).trans (by simp)
 ext i;simp[gradX,hfd]
lemma hA {n:ℕ} {φ:f4 n→ℝ} (hY:gj φ):
  gj (gradX φ):=
 ax hY.isCompact (fun x hx=>by
  by_contra jO
  exact hx (gZ jO))
lemma sI {n:ℕ} {φ ψ:f4 n→ℝ}
  (kc:ContDiff ℝ e φ) (lk:ContDiff ℝ e ψ):
  gradX (φ+ψ)=gradX φ+gradX ψ:=by
 ext x i;have h1:gr ℝ φ x:=kc.differentiable (by simp) x
 have h2:gr ℝ ψ x:=lk.differentiable (by simp) x
 change fderiv ℝ (fun y=>φ y+ψ y) x (single i 1)=_
 rw[fderiv_fun_add h1 h2];simp[gradX]
lemma rq {n:ℕ} (c:ℝ) {φ:f4 n→ℝ} (kc:ContDiff ℝ e φ):
  gradX (c•φ)=c•gradX φ:=by
 ext x i;have h1:gr ℝ φ x:=kc.differentiable (by simp) x
 change fderiv ℝ (fun y=>c*φ y) x (single i 1)=_
 rw[fderiv_const_mul h1];simp[gradX]
lemma li {n:ℕ} (p:ℝ) (U:Set (f4 n)):
  InW01p p U 0 0:=by
 refine⟨MemLp.zero,MemLp.zero,fun ε iH=>⟨0,contDiff_const,HasCompactSupport.zero,
  by simp,?_,?_⟩⟩
 ·simpa using ENNReal.ofReal_pos.mpr iH
 ·have oS:gradX (0:f4 n→ℝ)=0:=by ext x i;simp[gradX]
  rw[oS];simpa using ENNReal.ofReal_pos.mpr iH
lemma lj {n:ℕ} {p:ℝ} {U:Set (f4 n)} {φ:f4 n→ℝ}
  (kc:ContDiff ℝ e φ) (hY:gj φ) (jA:tsupport φ⊆U):
  InW01p p U φ (gradX φ):=by
 have tY:MemLp φ (ofReal p) (f3 U):=(kc.continuous.memLp_of_hasCompactSupport hY).restrict U;have q4:MemLp (gradX φ) (ofReal p) (f3 U):=((gW kc).memLp_of_hasCompactSupport (hA hY)).restrict U
 refine⟨tY,q4,fun ε iH=>⟨φ,kc,hY,jA,?_,?_⟩⟩ <;>
  simpa using ENNReal.ofReal_pos.mpr iH
lemma InW01p.congr {n:ℕ} {p:ℝ} {U:Set (f4 n)}
  {f f':f4 n→ℝ} {df df':f4 n→f4 n}
  (h:InW01p p U f df)
  (hf:f=ᵐ[f3 U] f') (hdf:df=ᵐ[f3 U] df'):
  InW01p p U f' df':=by
 refine⟨h.1.ae_eq hf,h.2.1.ae_eq hdf,fun ε iH=>?_⟩
 obtain⟨φ,kc,hY,jA,h1,h2⟩:=h.2.2 ε iH;refine⟨φ,kc,hY,jA,?_,?_⟩
 ·rwa[bs (hf.symm.sub (EventuallyEq.refl _ φ))]
 ·rwa[bs (hdf.symm.sub (EventuallyEq.refl _ (gradX φ)))]
lemma InW01p.add {n:ℕ} {p:ℝ} (hp:1<p) {U:Set (f4 n)}
  {ky kx:f4 n→ℝ} {kq kp:f4 n→f4 n}
  (h1:InW01p p U ky kq) (h2:InW01p p U kx kp):
  InW01p p U (ky+kx) (kq+kp):=by
 have qW:(1:ENNReal)≤ofReal p:=by simpa using hp.le
 refine⟨h1.1.add h2.1,h1.2.1.add h2.2.1,fun ε iH=>?_⟩
 obtain⟨k3,o7,t4,By,oU,ob⟩:=h1.2.2 (ε/2) (b5 iH);obtain⟨k2,o6,t3,Bx,oT,oa⟩:=h2.2.2 (ε/2) (b5 iH);refine⟨k3+k2,o7.add o6,t4.add t3,(tsupport_add k3 k2).trans (union_subset By Bx),?_,?_⟩
 ·have uW:MemLp k3 (ofReal p) (f3 U):=(o7.continuous.memLp_of_hasCompactSupport t4).restrict U
  have uV:MemLp k2 (ofReal p) (f3 U):=(o6.continuous.memLp_of_hasCompactSupport t3).restrict U;rw[show ky+kx-(k3+k2)=(ky-k3)+(kx-k2) by abel]
  calc
    eLpNorm ((ky-k3)+(kx-k2)) (ofReal p) (f3 U)≤eLpNorm (ky-k3) _ _+eLpNorm (kx-k2) _ _ :=
     bl (h1.1.sub uW).aestronglyMeasurable
      (h2.1.sub uV).aestronglyMeasurable qW
   _<ofReal (ε/2)+ofReal (ε/2):=bM oU oT
   _=ofReal ε:=by rw[← bx (by positivity) (by positivity)];ring_nf
 ·have yx:MemLp (gradX k3) (ofReal p) (f3 U):=((gW o7).memLp_of_hasCompactSupport (hA t4)).restrict U
  have yv:MemLp (gradX k2) (ofReal p) (f3 U):=((gW o6).memLp_of_hasCompactSupport (hA t3)).restrict U;rw[sI o7 o6,show kq+kp-(gradX k3+gradX k2)=(kq-gradX k3)+(kp-gradX k2) by abel]
  calc
    eLpNorm ((kq-gradX k3)+(kp-gradX k2)) (ofReal p) (f3 U)≤eLpNorm (kq-gradX k3) _ _+eLpNorm (kp-gradX k2) _ _ :=
     bl (h1.2.1.sub yx).aestronglyMeasurable
      (h2.2.1.sub yv).aestronglyMeasurable qW
   _<ofReal (ε/2)+ofReal (ε/2):=bM ob oa
   _=ofReal ε:=by rw[← bx (by positivity) (by positivity)];ring_nf
lemma InW01p.smul {n:ℕ} {p:ℝ} (c:ℝ) {U:Set (f4 n)}
  {f:f4 n→ℝ} {df:f4 n→f4 n} (h:InW01p p U f df):
  InW01p p U (c•f) (c•df):=by
 by_cases hc:c=0
 ·subst hc;simpa using li p U
 ·have sE:0 < |c|:=abs_pos.mpr hc
  refine⟨h.1.const_smul c,h.2.1.const_smul c,fun ε iH=>?_⟩
  obtain⟨φ,kc,hk,hU,hf,hg⟩:=h.2.2 (ε/|c|) (c8 iH sE);refine⟨c•φ,contDiff_const.smul kc,hk.smul_left,(tsupport_smul_subset_right (fun _=>c) φ).trans hU,?_,?_⟩
  ·rw[← dX,eLpNorm_const_smul,← bv,Y,av sE.le]
   calc
     ofReal |c| * eLpNorm (f - φ) _ _<ofReal |c| * ofReal (ε/|c|):=(fI (ENNReal.ofReal_pos.mpr sE).ne' ae).mpr hf
    _=ofReal ε:=by
      rw[← ci sE.le,bb _ sE.ne']
  ·rw[rq c kc,← dX,eLpNorm_const_smul,← bv,Y,av sE.le]
   calc
     ofReal |c| * eLpNorm (df-gradX φ) _ _<ofReal |c| * ofReal (ε/|c|):=(fI (ENNReal.ofReal_pos.mpr sE).ne' ae).mpr hg
    _=ofReal ε:=by
      rw[← ci sE.le,bb _ sE.ne']
lemma InW01p.sub {n:ℕ} {p:ℝ} (hp:1<p) {U:Set (f4 n)}
  {ky kx:f4 n→ℝ} {kq kp:f4 n→f4 n}
  (h1:InW01p p U ky kq) (h2:InW01p p U kx kp):
  InW01p p U (ky-kx) (kq-kp):=by
 simpa [db] using InW01p.add hp h1 (InW01p.smul (-1) h2)
lemma kC {n:ℕ} {p:ℝ} (hp:1<p) {U:Set (f4 n)}
  {np:ℕ→f4 n→ℝ} {lx:ℕ→f4 n→f4 n}
  {f:f4 n→ℝ} {df:f4 n→f4 n}
  (nY:∀ k,InW01p p U (np k) (lx k))
  (hf:MemLp f (ofReal p) (f3 U))
  (hdf:MemLp df (ofReal p) (f3 U))
  (hft:Tendsto (fun k=>eLpNorm (f-np k) (ofReal p) (f3 U))
   atTop (nhds 0))
  (hdft:Tendsto (fun k=>eLpNorm (df-lx k) (ofReal p) (f3 U))
   atTop (nhds 0)):
  InW01p p U f df:=by
 have qW:(1:ENNReal)≤ofReal p:=by simpa using hp.le
 refine⟨hf,hdf,fun ε iH=>?_⟩
 have kn:(0:ENNReal)<ofReal (ε/2):=ENNReal.ofReal_pos.mpr (b5 iH)
 obtain⟨k,AX,DO⟩:=((hft.eventually (cL kn)).and
  (hdft.eventually (cL kn))).exists
 obtain⟨φ,kc,hY,jA,h1,h2⟩:=(nY k).2.2 (ε/2) (b5 iH);refine⟨φ,kc,hY,jA,?_,?_⟩
 ·have qF:MemLp φ (ofReal p) (f3 U):=(kc.continuous.memLp_of_hasCompactSupport hY).restrict U
  rw[show f - φ=(f-np k)+(np k - φ) by abel]
  calc
    eLpNorm ((f-np k)+(np k - φ)) _ _≤eLpNorm (f-np k) _ _+eLpNorm (np k - φ) _ _ :=
     bl (hf.sub (nY k).1).aestronglyMeasurable
      ((nY k).1.sub qF).aestronglyMeasurable qW
   _<ofReal (ε/2)+ofReal (ε/2):=bM AX h1
   _=ofReal ε:=by rw[← bx (by positivity) (by positivity)];ring_nf
 ·have kU:MemLp (gradX φ) (ofReal p) (f3 U):=((gW kc).memLp_of_hasCompactSupport (hA hY)).restrict U
  rw[show df-gradX φ=(df-lx k)+(lx k-gradX φ) by abel]
  calc
    eLpNorm ((df-lx k)+(lx k-gradX φ)) _ _≤eLpNorm (df-lx k) _ _+eLpNorm (lx k-gradX φ) _ _ :=
     bl (hdf.sub (nY k).2.1).aestronglyMeasurable
      ((nY k).2.1.sub kU).aestronglyMeasurable qW
   _<ofReal (ε/2)+ofReal (ε/2):=bM DO h2
   _=ofReal ε:=by rw[← bx (by positivity) (by positivity)];ring_nf
lemma kJ {n:ℕ} {φ ψ:f4 n→ℝ}
  (kc:ContDiff ℝ e φ) (hY:gj φ)
  (lk:ContDiff ℝ e ψ) (lU:gj ψ) (i:Fin n):
  ∫ x:f4 n,φ x*(gradX ψ x).ofLp i=- ∫ x:f4 n,(gradX φ x).ofLp i*ψ x:=by
 cases n with
 | zero=>exact Fin.elim0 i
 | succ n =>
 have kL:(∫ x:f4 (n+1),(φ x*(gradX ψ x).ofLp i+(gradX φ x).ofLp i*ψ x))=0:=by
  let prod:f4 (n+1)→ℝ:=fun x=>φ x*ψ x
  obtain⟨R,hR⟩:=(dQ (0:f4 (n+1))).mp
   (hY.isCompact.union lU.isCompact).isBounded
  set R':ℝ:=max R 1;have Ga:0<R':=aE aU (bQ _ _);let kG:f4 (n+1)→ℝ:=fun x=>φ x*(gradX ψ x).ofLp i+(gradX φ x).ofLp i*ψ x
  have ql:Continuous kG :=
   (kc.continuous.mul ((continuous_pi_iff.mp
    ((bK 2 (fun _:Fin (n+1)=>ℝ)).comp (gW lk))) i)).add
   (((continuous_pi_iff.mp
    ((bK 2 (fun _:Fin (n+1)=>ℝ)).comp (gW kc))) i).mul lk.continuous)
  have Bg:gj kG:=(hY.mul_right).add (lU.mul_left);have vS:Integrable kG volume:=ql.integrable_of_hasCompactSupport Bg
  let eF:ℝ × (Fin n→ℝ) ≃ᵐ f4 (n+1):=
   (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i).symm.trans
    ((EuclideanSpace.equiv (Fin (n+1)) ℝ).toHomeomorph.toMeasurableEquiv).symm
  have AM:MeasurePreserving eF (volume.prod volume) volume :=
   (fO (Fin (n+1))).comp
    (fv (fun _:Fin (n+1)=>ℝ) i).symm
  let F:ℝ × (Fin n→ℝ)→f4 (n+1):=eF;have Ec:Integrable (fun q=>kG (F q)) (volume.prod volume):=AM.integrable_comp_of_integrable vS
  rw[← AM.integral_comp' kG,bj _ Ec];refine co (Eventually.of_forall (fun x'=>?_))
  have AQ:∀ s:ℝ,HasDerivAt (fun t=>prod (F (t,x'))) (kG (F (s,x'))) s:=by
   intro s
   have Cs:HasDerivAt (fun t:ℝ=>F (t,x')) (single i 1) s:=by
    have pr:HasDerivAt (fun t:ℝ=>i.insertNth t x')
      ((single i (1:ℝ)).ofLp) s :=
     hasDerivAt_pi.mpr (fun j=>by
      by_cases hji:j=i
      ·subst hji;simpa [single,eo] using (ce s)
      ·obtain⟨k,rfl⟩:=Fin.exists_succAbove_eq hji
       simpa [Fin.insertNth_apply_succAbove,single,eo,Fin.succAbove_ne] using cN s (x' k))
    exact(PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin (n+1)=>ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s pr
   have Ea:HasDerivAt (fun t=>φ (F (t,x'))) ((gradX φ (F (s,x'))).ofLp i) s:=(kc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s Cs
   have D8:HasDerivAt (fun t=>ψ (F (t,x'))) ((gradX ψ (F (s,x'))).ofLp i) s:=(lk.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s Cs
   exact(Ea.mul D8).congr_deriv (by simp[kG];ring)
  have sk:∀ s:ℝ,R'≤|s|→prod (F (s,x'))=0∧kG (F (s,x'))=0:=by
   intro s hs
   have wO:R'≤‖F (s,x')‖:=by
    calc
     R'≤|s|:=hs
     _=‖(F (s,x')).ofLp i‖:=by simp[F,eF,eF]
     _≤‖F (s,x')‖:=cy (F (s,x')) i
   have jO:F (s,x')∉tsupport φ:=fun hm=>by
    have:‖F (s,x')‖<R:=by simpa using hR (Or.inl hm)
    linarith[a3 R 1]
   simp[prod,kG,ai jO,gZ jO]
  have qb:Continuous (fun s:ℝ=>kG (F (s,x'))):=
   ql.comp ((bD 2 (fun _:Fin (n+1)=>ℝ)).comp
    (cd (fun j=>by
     by_cases hji:j=i
     ·subst hji;exact(continuous_id':Continuous fun s:ℝ=>s).congr fun s=>by simp
     ·obtain⟨k,rfl⟩:=Fin.exists_succAbove_eq hji
      simpa [Fin.insertNth_apply_succAbove] using aS)))
  have p9:∀ s:ℝ,s∉Ioc (-R') R'→kG (F (s,x'))=0:=by
   intro s hs;refine(sk s ?_).2
   rw[mem_Ioc,eD,not_lt,fb] at hs;rcases hs with h | h
   ·rw[abs_of_nonpos (by linarith)];linarith
   ·rw[ba (by linarith)];linarith
  have heq_iv:(∫ s:ℝ,kG (F (s,x')))=∫ s in (-R')..R',kG (F (s,x')):=by
   rw[bY (by linarith:-R'≤R'),← aI measurableSet_Ioc]
   congr 1;ext s;by_cases hs:s∈Ioc (-R') R'
   ·simp[hs]
   ·simp[hs,p9 s hs]
  have yG:(∫ s in (-R')..R',kG (F (s,x')))=prod (F (R',x'))-prod (F (-R',x')):=
   cf (fun s _=>AQ s)
    (qb.intervalIntegrable _ _)
  have FJ:prod (F (R',x'))=0:=(sk R' (by rw[bg Ga])).1
  have FI:prod (F (-R',x'))=0:=(sk (-R') (by rw[ek,bg Ga])).1
  exact heq_iv.trans (yG.trans (by dsimp[prod,F] at FJ FI ⊢;rw[FJ,FI,dl]))
 have h1:Integrable (fun x:f4 (n+1)=>φ x*(gradX ψ x).ofLp i) volume :=
  (kc.continuous.mul ((continuous_pi_iff.mp
   ((bK 2 (fun _:Fin (n+1)=>ℝ)).comp (gW lk))) i))
   |>.integrable_of_hasCompactSupport hY.mul_right
 have h2:Integrable (fun x:f4 (n+1)=>(gradX φ x).ofLp i*ψ x) volume :=
  (((continuous_pi_iff.mp
   ((bK 2 (fun _:Fin (n+1)=>ℝ)).comp (gW kc))) i).mul lk.continuous).integrable_of_hasCompactSupport lU.mul_left
 rw[aP h1 h2] at kL;linarith
lemma InW01p.isWeakGrad {n:ℕ} {p:ℝ} (hp:1<p) {U:Set (f4 n)} (_hU:IsOpen U)
  {f:f4 n→ℝ} {df:f4 n→f4 n} (hf:InW01p p U f df):
  IsWeakGrad U f df:=by
 intro ψ lk lU sY i;set K:Set (f4 n):=tsupport ψ;have v6:gp K:=(bq ψ).measurableSet;have y7:volume K<⊤:=lU.isCompact.measure_lt_top;have uU:Continuous ψ:=lk.continuous;have mF:Continuous (fun x=>(gradX ψ x).ofLp i):=(continuous_pi_iff.mp ((bK 2 (fun _:Fin _=>ℝ)).comp (gW lk))) i
 obtain⟨wi,BF⟩:=lU.isCompact.exists_bound_of_continuousOn uU.continuousOn;obtain⟨wh,BE⟩:=lU.isCompact.exists_bound_of_continuousOn mF.continuousOn;set M:ℝ:=max (max wi wh) 1;have EV:0<M:=aE aU (bQ _ _)
 have qD:∀ x,|ψ x|≤K.indicator (fun _=>M) x:=by
  intro x;by_cases hx:x∈K
  ·simp only[aH hx]
   exact(by simpa using BF x hx:|ψ x|≤wi).trans
    ((a3 wi wh).trans (a3 _ _))
  ·simp[indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport hx]
 have py:∀ x,|(gradX ψ x).ofLp i|≤K.indicator (fun _=>M) x:=by
  intro x;by_cases hx:x∈K
  ·simp only[aH hx]
   exact(by simpa using BE x hx:|(gradX ψ x).ofLp i|≤wh).trans
    ((a3 _ _).trans' (bQ wi wh))
  ·simp[indicator_of_notMem hx,gZ hx]
 set p':ℝ:=p/(p-1)
 have iI:p.HolderConjugate p':=Real.holderConjugate_iff.mpr
  ⟨hp,by simp only[p'];field_simp[show p-1≠0 by linarith,show p≠0 by linarith];ring⟩
 have oZ:MemLp (K.indicator (fun _:f4 n=>M)) (ofReal p')
   (volume.restrict U):=
  (memLp_indicator_const (ofReal p') v6 M (Or.inr y7.ne)).restrict U
 have qf:∀ (g:f4 n→ℝ),MemLp g (ofReal p) (f3 U)→∀ (w:f4 n→ℝ),Continuous w→(∀ x,|w x|≤K.indicator (fun _=>M) x)→
   Integrable (fun x=>g x*w x) (volume.restrict U)∧
    |∫ x in U,g x*w x| ≤
     (eLpNorm g (ofReal p) (f3 U)).toReal *
      (eLpNorm (K.indicator (fun _:f4 n=>M)) (ofReal p')
       (volume.restrict U)).toReal:=by
  intro g kU w hwc hwbd
  have oD:MemLp w (ofReal p') (f3 U):=
   oZ.mono' hwc.aestronglyMeasurable (Eventually.of_forall (fun x=>by
    simpa using hwbd x))
  have yE:Integrable (fun x=>‖g x‖*‖w x‖) (volume.restrict U):=by
   have gV:0<p:=zero_lt_one.trans hp;have hE:0<p':=iI.symm.pos
   have BY:Integrable (fun x=>‖g x‖^p) (volume.restrict U):=by
    simpa [ad gV.le] using kU.integrable_norm_rpow
     (ENNReal.ofReal_ne_zero_iff.mpr gV) ae
   have Fm:Integrable (fun x=>‖w x‖^p') (volume.restrict U):=by
    simpa [ad hE.le] using oD.integrable_norm_rpow
     (ENNReal.ofReal_ne_zero_iff.mpr hE) ae
   have i8:Integrable (fun x=>‖g x‖^p/p) (volume.restrict U):=BY.div_const p
   have kb:Integrable (fun x=>‖w x‖^p'/p') (volume.restrict U):=Fm.div_const p'
   exact(i8.add kb).mono'
    (kU.aestronglyMeasurable.norm.mul hwc.aestronglyMeasurable.norm)
    (ac _ (fun x=>by
     rw[ak (aF (l _) (l _))]
     have yC:=a8 (w₁:=1/p) (w₂:=1/p')
      (p₁:=‖g x‖^p) (p₂:=‖w x‖^p') (by positivity) (by positivity)
      (by positivity) (by positivity) (by simpa [dp] using iI.inv_add_inv_eq_one)
     rwa[← af (l _),← af (l _),aw gV.ne',aw hE.ne',ay,ay,br,br] at yC))
  have oH:Integrable (fun x=>g x*w x) (volume.restrict U):=
   yE.mono' (kU.aestronglyMeasurable.mul hwc.aestronglyMeasurable)
    (Eventually.of_forall (fun x=>by simp))
  refine⟨oH,?_⟩
  calc
    |∫ x in U,g x*w x|≤∫ x in U,|g x*w x|:=cH
   _=∫ x in U,‖g x‖*‖w x‖:=by congr 1;ext x;simp[abs_mul]
   _≤(eLpNorm g (ofReal p) (f3 U)).toReal *
      (eLpNorm w (ofReal p') (f3 U)).toReal:=by
     have gV:0<p:=zero_lt_one.trans hp;have hE:0<p':=iI.symm.pos
     have heq_lp:∀ (r:ℝ) (hr:0<r) (u:f4 n→ℝ),MemLp u (ofReal r) (f3 U)→
       (∫ x in U,‖u x‖^r)^(1/r)=(eLpNorm u (ofReal r) (f3 U)).toReal:=by
      intro r hr u hum
      have vg:Integrable (fun x=>‖u x‖^r) (volume.restrict U):=by
       simpa [ad hr.le] using
        hum.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ae
      have j2:(∫⁻ x in U,‖u x‖ₑ^r)=ofReal (∫ x in U,‖u x‖^r):=by
       rw[aA vg
        (Eventually.of_forall (fun _=>o (l _) _))]
       refine bi (fun x=>?_)
       rw[← bv (u x),av (l _),au (l _) hr.le]
      rw[az (ENNReal.ofReal_ne_zero_iff.mpr hr)
       ae,ad hr.le,j2,
       ← bN,
       ad (ao (fun _=>o (l _) _))]
     rw[← heq_lp p gV g kU,← heq_lp p' hE w oD];exact bG iI kU oD
   _≤(eLpNorm g (ofReal p) (f3 U)).toReal *
      (eLpNorm (K.indicator (fun _:f4 n=>M)) (ofReal p')
       (volume.restrict U)).toReal :=
     O
      (bz oZ.eLpNorm_lt_top.ne (eLpNorm_mono_real hwbd))
      ah
 by_contra mE
 set diff:ℝ:=|(∫ x in U,f x*(gradX ψ x).ofLp i)-(- ∫ x in U,(df x).ofLp i*ψ x)|;have lu:0<diff:=abs_pos.mpr (sub_ne_zero.mpr mE)
 set Cw:ℝ:=(eLpNorm (K.indicator (fun _:f4 n=>M)) (ofReal p')
  (volume.restrict U)).toReal+1
 have Cv:0<Cw:=by positivity
 obtain⟨φ,kc,hY,jA,yF,yz⟩:=hf.2.2 (diff/(3*Cw)) (by positivity)
 have qF:MemLp φ (ofReal p) (f3 U):=(kc.continuous.memLp_of_hasCompactSupport hY).restrict U;have rT:MemLp (gradX φ) (ofReal p) (f3 U):=((gW kc).memLp_of_hasCompactSupport (hA hY)).restrict U
 have DR:∫ x in U,φ x*(gradX ψ x).ofLp i=- ∫ x in U,(gradX φ x).ofLp i*ψ x:=by
  have h1:(∫ x in U,φ x*(gradX ψ x).ofLp i)=∫ x,φ x*(gradX ψ x).ofLp i :=
   bu (fun x hx=>by
    have:x∉tsupport φ:=fun hm=>hx (jA hm)
    simp[image_eq_zero_of_notMem_tsupport this])
  have h2:(∫ x in U,(gradX φ x).ofLp i*ψ x)=∫ x,(gradX φ x).ofLp i*ψ x :=
   bu (fun x hx=>by
    have:x∉tsupport ψ:=fun hm=>hx (sY hm)
    simp[image_eq_zero_of_notMem_tsupport this])
  rw[h1,h2];exact kJ kc hY lk lU i
 have D7:|(∫ x in U,f x*(gradX ψ x).ofLp i) - ∫ x in U,φ x*(gradX ψ x).ofLp i|≤(diff/(3*Cw))*Cw:=by
  have ii:(∫ x in U,f x*(gradX ψ x).ofLp i) - ∫ x in U,φ x*(gradX ψ x).ofLp i=∫ x in U,(f - φ) x*(gradX ψ x).ofLp i:=by
   rw[← aJ (qf f hf.1 _ mF py).1 (qf φ qF _ mF py).1];congr 1;ext x;simp[sub_mul]
  rw[ii]
  refine(qf (f - φ) (hf.1.sub qF) _ mF py).2.trans (bL ?_
   (by simp[Cw]) ah (by positivity))
  exact(bO (by positivity) yF.le)
 have Bi:MemLp (fun x=>(df x).ofLp i) (ofReal p) (f3 U):=
  hf.2.1.norm.mono' (((EuclideanSpace.proj i).continuous).comp_aestronglyMeasurable
   hf.2.1.aestronglyMeasurable) (Eventually.of_forall (fun x=>cy (df x) i))
 have wV:MemLp (fun x=>(gradX φ x).ofLp i) (ofReal p) (f3 U):=
  rT.norm.mono' (((EuclideanSpace.proj i).continuous).comp_aestronglyMeasurable
   rT.aestronglyMeasurable) (Eventually.of_forall (fun x=>cy _ i))
 have Bc:|(∫ x in U,(df x).ofLp i*ψ x) - ∫ x in U,(gradX φ x).ofLp i*ψ x|≤(diff/(3*Cw))*Cw:=by
  have ii:(∫ x in U,(df x).ofLp i*ψ x) - ∫ x in U,(gradX φ x).ofLp i*ψ x=∫ x in U,((df x).ofLp i-(gradX φ x).ofLp i)*ψ x:=by
   rw[← aJ (qf _ Bi _ uU qD).1 (qf _ wV _ uU qD).1];congr 1;ext x;ring
  rw[ii]
  refine(qf _ (Bi.sub wV) _ uU qD).2.trans (bL ?_
   (by simp[Cw]) ah (by positivity))
  have yY:eLpNorm (fun x=>(df x).ofLp i-(gradX φ x).ofLp i) (ofReal p)
    (volume.restrict U)≤eLpNorm (df-gradX φ) (ofReal p) (f3 U):=
   eLpNorm_mono (fun x=>cy (df x-gradX φ x) i)
  exact bO (by positivity) (yY.trans yz.le)
 have uq:(diff/(3*Cw))*Cw=diff/3:=by field_simp[Cv.ne']
 rw[uq] at D7 Bc
 have Ar:diff≤|(∫ x in U,f x*(gradX ψ x).ofLp i) - ∫ x in U,φ x*(gradX ψ x).ofLp i| +
   |(∫ x in U,(df x).ofLp i*ψ x) - ∫ x in U,(gradX φ x).ofLp i*ψ x|:=by
  simp only[diff,DR];set a:=∫ x in U,f x*(gradX ψ x).ofLp i;set b:=∫ x in U,(gradX φ x).ofLp i*ψ x;set c:=∫ x in U,(df x).ofLp i*ψ x;have:a - -c=(a - -b)+(c-b):=by ring
  rw[this];exact ee _ _
 linarith
lemma k5 {n:ℕ} (hn:1≤n) {p:ℝ} (hp:1<p)
  {U:Set (f4 n)} (hUb:gi U):
  ∃ Cp:ℝ,0<Cp∧∀ (f:f4 n→ℝ) (df:f4 n→f4 n),InW01p p U f df →
   eLpNorm f (ofReal p) (f3 U)≤ofReal Cp*eLpNorm df (ofReal p) (f3 U):=by
 cases n with
 | zero=>omega
 | succ n =>
 obtain⟨Fs,BC⟩:=(dQ (0:f4 (n+1))).mp hUb;set R:ℝ:=max Fs 1;have hR:0<R:=aE aU (bQ _ _);have F8:∀ x∈U,‖x‖<R:=fun x hx=>aE (by simpa using BC hx) (a3 _ _)
 let l8:Fin (n+1):=0;refine⟨2*R,by positivity,?_⟩
 have ty:∀ φ:f4 (n+1)→ℝ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U →
   eLpNorm φ (ofReal p) (f3 U)≤ofReal (2*R)*eLpNorm (gradX φ) (ofReal p) (f3 U):=by
  intro φ kc hY jA;have gV:0<p:=by linarith
  let eF:ℝ × (Fin n→ℝ) ≃ᵐ f4 (n+1):=
   (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) l8).symm.trans
    ((EuclideanSpace.equiv (Fin (n+1)) ℝ).toHomeomorph.toMeasurableEquiv).symm
  have wP:MeasurePreserving eF (volume.prod volume) volume :=
   (fO (Fin (n+1))).comp
    (fv (fun _:Fin (n+1)=>ℝ) l8).symm
  let F:ℝ × (Fin n→ℝ)→f4 (n+1):=eF
  have pZ:Integrable (fun x:f4 (n+1)=>|φ x|^p) volume :=
   ((continuous_abs.rpow_const (fun _=>Or.inr gV.le)).comp kc.continuous).integrable_of_hasCompactSupport
    (ax hY.isCompact (fun x hx=>by
     contrapose! hx;simp[image_eq_zero_of_notMem_tsupport hx,Real.zero_rpow gV.ne']))
  have mG:Integrable (fun x:f4 (n+1)=>‖gradX φ x‖^p) volume :=
   ((continuous_norm.rpow_const (fun _=>Or.inr gV.le)).comp (gW kc)).integrable_of_hasCompactSupport
    (ax hY.isCompact (fun x hx=>by
     contrapose! hx
     simp[gZ hx,Real.zero_rpow gV.ne']))
  have zm:∀ x':Fin n→ℝ,(∫ s:ℝ,|φ (F (s,x'))|^p)≤(2*R)^p*∫ s:ℝ,‖gradX φ (F (s,x'))‖^p:=by
   intro x'
   have wI:∀ s:ℝ,R≤|s|→φ (F (s,x'))=0:=by
    intro s hs;refine ai (fun hm=>?_)
    have h1:‖F (s,x')‖<R:=F8 _ (jA hm)
    have h2:|s|≤‖F (s,x')‖:=by
     simpa [F,eF,eF] using cy (F (s,x')) l8
    linarith
   have v9:Continuous (fun s:ℝ=>F (s,x')):=
    (bD 2 (fun _:Fin (n+1)=>ℝ)).comp (cd (fun j=>by
     by_cases hji:j=l8
     ·subst hji;exact(continuous_id':Continuous fun s:ℝ=>s).congr fun s=>by simp
     ·obtain⟨k,rfl⟩:=Fin.exists_succAbove_eq hji
      simpa [Fin.insertNth_apply_succAbove] using aS))
   have yS:∀ s:ℝ,HasDerivAt (fun t=>φ (F (t,x')))
     ((gradX φ (F (s,x'))).ofLp l8) s:=by
    intro s
    have Cs:HasDerivAt (fun t:ℝ=>F (t,x')) (single l8 1) s:=by
     have pr:HasDerivAt (fun t:ℝ=>l8.insertNth t x')
        ((single l8 (1:ℝ)).ofLp) s :=
      hasDerivAt_pi.mpr (fun j=>by
        by_cases hji:j=l8
        ·subst hji;simpa [single,eo] using (ce s)
        ·obtain⟨k,rfl⟩:=Fin.exists_succAbove_eq hji
         simpa [Fin.insertNth_apply_succAbove,single,eo,Fin.succAbove_ne] using cN s (x' k))
     exact(PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin (n+1)=>ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s pr
    exact(kc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s Cs
   have qj:Continuous (fun s:ℝ=>‖gradX φ (F (s,x'))‖):=continuous_norm.comp ((gW kc).comp v9)
   have qk:Integrable (fun s:ℝ=>‖gradX φ (F (s,x'))‖)
     (volume.restrict (Icc (-R) R)):=
    qj.continuousOn.integrableOn_compact bS
   have zE:Integrable (fun s:ℝ=>‖gradX φ (F (s,x'))‖^p)
     (volume.restrict (Icc (-R) R)):=
    ((continuous_id.rpow_const (fun _=>Or.inr gV.le)).comp qj).continuousOn.integrableOn_compact bS
   set B:ℝ:=∫ s in Icc (-R) R,‖gradX φ (F (s,x'))‖
   have oG:∀ s∈Icc (-R) R,|φ (F (s,x'))|≤B:=by
    intro s hs
    have yH:=cf (a:=-R) (b:=s)
     (fun t _=>yS t)
     ((((continuous_pi_iff.mp ((bK 2 (fun _:Fin (n+1)=>ℝ)).comp
      (gW kc))) l8).comp v9).intervalIntegrable _ _)
    rw[wI (-R) (by rw[ek,bg hR]),cY] at yH
    rw[← yH,bY hs.1]
    calc
      |∫ t in Ioc (-R) s,(gradX φ (F (t,x'))).ofLp l8|≤∫ t in Ioc (-R) s,|(gradX φ (F (t,x'))).ofLp l8|:=cH
     _≤∫ t in Ioc (-R) s,‖gradX φ (F (t,x'))‖:=
       d2
        (IntegrableOn.mono_set
         ((((continuous_pi_iff.mp ((bK 2 (fun _:Fin (n+1)=>ℝ)).comp
          (gW kc))) l8).comp v9).abs.continuousOn.integrableOn_compact
          bS) (fun t ht=>⟨ht.1.le,ht.2.trans hs.2⟩))
        (IntegrableOn.mono_set (s:=Ioc (-R) s) (t:=Icc (-R) R) qk (fun t ht=>⟨ht.1.le,ht.2.trans hs.2⟩)) measurableSet_Ioc
        (fun t _=>cy (gradX φ (F (t,x'))) l8)
     _≤B:=bJ qk
       (Eventually.of_forall (fun _=>l _))
       (Eventually.of_forall (fun t ht=>⟨ht.1.le,ht.2.trans hs.2⟩))
   have Gj:B^p≤(2*R)^(p-1)*∫ s in Icc (-R) R,‖gradX φ (F (s,x'))‖^p:=by
    set p':ℝ:=p/(p-1)
    have iI:p.HolderConjugate p':=Real.holderConjugate_iff.mpr
     ⟨hp,by simp only[p'];field_simp[show p-1≠0 by linarith,show p≠0 by linarith];ring⟩
    have rS:=bG iI
     (μ:=volume.restrict (Icc (-R) R))
     (f:=fun s=>‖gradX φ (F (s,x'))‖) (g:=fun _=>(1:ℝ))
     (by
       obtain⟨Cb,hCb⟩:=isCompact_Icc.exists_bound_of_continuousOn qj.continuousOn
       exact(memLp_const Cb).mono' qj.aestronglyMeasurable
        ((cX fo).mono hCb))
     (memLp_const (1:ℝ))
    have qt:0≤B:=setIntegral_nonneg fo (fun _ _=>l _)
    simp only[norm_norm,norm_one,d6] at rS;have zi:=an qt rS gV.le;have t7:0≤∫ s in Icc (-R) R,‖gradX φ (F (s,x'))‖^p:=ao (fun _=>o (l _) _)
    have t6:0≤∫ _:ℝ in Icc (-R) R,(1:ℝ)^p':=ao (fun _=>by positivity)
    rw[aD (o t7 _) (o t6 _),← af t7,← af t6,bE gV.ne',ay] at zi
    have uK:(∫ _:ℝ in Icc (-R) R,(1:ℝ)^p')^(1/p'*p)=(2*R)^(p-1):=by
     simp only[Real.one_rpow,cm,bd,d6,Measure.real,fF,show R - -R=2*R by ring,ad (show(0:ℝ)≤2*R by positivity)]
     congr 1;simp only[p'];field_simp[gV.ne',show p-1≠0 by linarith]
    rw[uK,cj] at zi;exact zi
   calc
     (∫ s:ℝ,|φ (F (s,x'))|^p)=∫ s in Icc (-R) R,|φ (F (s,x'))|^p:=by
      symm
      refine bu (fun s hs=>?_)
      rw[mem_Icc,eD,fb,fb] at hs
      have v2:R≤|s|:=by
       rcases hs with h | h
       ·rw[dE (by linarith)];linarith
       ·rw[bg (by linarith)];linarith
      simp[wI s v2,Real.zero_rpow gV.ne']
    _≤∫ _ in Icc (-R) R,B^p:=by
      refine d2
       (((continuous_abs.rpow_const (fun _=>Or.inr gV.le)).comp
        (kc.continuous.comp v9)).continuousOn.integrableOn_compact bS)
       (eh (by simp[Real.volume_Icc])) fo (fun s hs=>an (aN _) (oG s hs) gV.le)
    _=(2*R)*B^p:=by
      rw[cm,bd,Measure.real,fF,show R - -R=2*R by ring,ad (by positivity:0≤2*R)]
    _≤(2*R)*((2*R)^(p-1)*∫ s in Icc (-R) R,‖gradX φ (F (s,x'))‖^p):=
      O Gj (by positivity)
    _=(2*R)^p*∫ s in Icc (-R) R,‖gradX φ (F (s,x'))‖^p:=by
      rw[← cx];congr 1
      rw[cj,← bc (by positivity:(2*R)≠0)]
      congr 1;ring
    _≤(2*R)^p*∫ s:ℝ,‖gradX φ (F (s,x'))‖^p:=by
      refine O ?_ (by positivity)
      have vL:Integrable (fun s:ℝ=>‖gradX φ (F (s,x'))‖^p) volume :=
       ((continuous_id.rpow_const (fun _=>Or.inr gV.le)).comp qj).integrable_of_hasCompactSupport
        (ax (bS (a:=-R) (b:=R))
         (fun s hs=>by
          contrapose! hs
          rw[mem_Icc,eD,fb,fb] at hs
          have v2:R≤|s|:=by
           rcases hs with h | h
           ·rw[dE (by linarith)];linarith
           ·rw[bg (by linarith)];linarith
          have jO:F (s,x')∉tsupport φ:=fun hm=>by
           have h1:‖F (s,x')‖<R:=F8 _ (jA hm)
           have h2:|s|≤‖F (s,x')‖:=by
            simpa [F,eF,eF] using cy (F (s,x')) l8
           linarith
          simp[gZ jO,Real.zero_rpow gV.ne']))
      exact de vL
       (Eventually.of_forall (fun _=>o (l _) _))
  have nG:(∫ x:f4 (n+1),|φ x|^p)≤(2*R)^p*∫ x:f4 (n+1),‖gradX φ x‖^p:=by
   have FY:=wP.integrable_comp_of_integrable pZ;have FW:=wP.integrable_comp_of_integrable mG;have DT:(∫ q:ℝ × (Fin n→ℝ),|φ (F q)|^p)=∫ x:f4 (n+1),|φ x|^p:=wP.integral_comp' (fun x:f4 (n+1)=>|φ x|^p)
   have DS:(∫ q:ℝ × (Fin n→ℝ),‖gradX φ (F q)‖^p)=∫ x:f4 (n+1),‖gradX φ x‖^p:=wP.integral_comp' (fun x:f4 (n+1)=>‖gradX φ x‖^p)
   rw[← DT,← DS];have x6:(∫ q:ℝ × (Fin n→ℝ),|φ (F q)|^p)=∫ x':Fin n→ℝ,∫ s:ℝ,|φ (F (s,x'))|^p:=bj _ FY;have x5:(∫ q:ℝ × (Fin n→ℝ),‖gradX φ (F q)‖^p)=∫ x':Fin n→ℝ,∫ s:ℝ,‖gradX φ (F (s,x'))‖^p:=bj _ FW;rw[x6,x5,← al];exact aR FY.integral_prod_right (FW.integral_prod_right.const_mul _) zm
  have Bz:(∫ x in U,‖φ x‖^p)=∫ x,|φ x|^p:=by
   simp_rw[Y]
   exact bu (fun x hx=>by
    have:x∉tsupport φ:=fun hm=>hx (jA hm)
    simp[image_eq_zero_of_notMem_tsupport this,Real.zero_rpow gV.ne'])
  have EN:(∫ x in U,‖gradX φ x‖^p)=∫ x,‖gradX φ x‖^p :=
   bu (fun x hx=>by
    have:x∉tsupport φ:=fun hm=>hx (jA hm)
    simp[gZ this,Real.zero_rpow gV.ne'])
  rw[← Bz,← EN] at nG
  have xc:∀ {E:Type} [f5 E] (g:f4 (n+1)→E),Integrable (fun x=>‖g x‖^p) (volume.restrict U)→
    eLpNorm g (ofReal p) (f3 U)=(ofReal (∫ x in U,‖g x‖^p))^(1/p):=by
   intro E _ g yE
   have j2:(∫⁻ x in U,‖g x‖ₑ^p)=ofReal (∫ x in U,‖g x‖^p):=by
    rw[aA yE
     (ac _ (fun _=>o (l _) _))]
    refine bi (fun x=>?_)
    rw[← bv (g x),av (l _),au (l _) gV.le]
   rw[az (ENNReal.ofReal_ne_zero_iff.mpr gV)
    ae,ad gV.le,j2]
  have xz:Integrable (fun x:f4 (n+1)=>‖φ x‖^p) (volume.restrict U):=by
   simpa [Y] using pZ.restrict (s:=U)
  have A7:Integrable (fun x:f4 (n+1)=>‖gradX φ x‖^p) (volume.restrict U):=mG.restrict (s:=U)
  rw[xc φ xz,xc (gradX φ) A7]
  calc
    (ofReal (∫ x in U,‖φ x‖^p))^(1/p)≤(ofReal ((2*R)^p*∫ x in U,‖gradX φ x‖^p))^(1/p):=ENNReal.rpow_le_rpow (aL nG) (by positivity)
   _=ofReal (2*R)*
      (ofReal (∫ x in U,‖gradX φ x‖^p))^(1/p):=by
     have Fl:0≤2*R:=by positivity
     have nD:(ofReal ((2*R)^p))^(1/p)=ofReal (2*R):=by
      have uL:=(au (o Fl p) (one_div_nonneg.mpr gV.le)).symm;rw[← af Fl,aw gV.ne',ay] at uL;exact uL.symm
     rw[ci (o Fl p),ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr gV.le),nD]
 intro f df hf;have qW:(1:ENNReal)≤ofReal p:=by simpa using hp.le
 refine le_of_forall_pos_le_add (fun δ gG=>?_)
 by_cases xF:δ=⊤
 ·simp[xF]
 set η:ℝ:=δ.toReal/(1+2*R);have kK:0<η:=c8 (fe gG.ne' xF) (by positivity)
 obtain⟨φ,kc,hY,jA,yF,yz⟩:=hf.2.2 η kK;have qF:MemLp φ (ofReal p) (f3 U):=(kc.continuous.memLp_of_hasCompactSupport hY).restrict U;have rT:MemLp (gradX φ) (ofReal p) (f3 U):=((gW kc).memLp_of_hasCompactSupport (hA hY)).restrict U
 have hgf:eLpNorm (gradX φ) (ofReal p) (f3 U)≤eLpNorm df (ofReal p) (f3 U)+ofReal η:=by
  rw[show gradX φ=df+-(df-gradX φ) by abel]
  refine(bl hf.2.1.aestronglyMeasurable
   (hf.2.1.sub rT).neg.aestronglyMeasurable qW).trans ?_
  rw[dy];exact cl yz.le _
 calc
   eLpNorm f (ofReal p) (f3 U)=eLpNorm ((f - φ)+φ) (ofReal p) (f3 U):=by
     congr 1;abel
  _≤eLpNorm (f - φ) _ _+eLpNorm φ _ _ :=
    bl (hf.1.sub qF).aestronglyMeasurable qF.aestronglyMeasurable qW
  _≤ofReal η+ofReal (2*R)*
     (eLpNorm df (ofReal p) (f3 U)+ofReal η):=
    dD yF.le ((ty φ kc hY jA).trans (mul_le_mul' le_rfl hgf))
  _=ofReal (2*R)*eLpNorm df (ofReal p) (f3 U)+
     ofReal ((1+2*R)*η):=by
    rw[fK,add_left_comm];congr 1
    rw[← ci (by positivity),← bx kK.le (by positivity)]
    congr 1;ring
  _=ofReal (2*R)*eLpNorm df (ofReal p) (f3 U)+δ:=by
    congr 1
    simp only[η,bb _ (show(1+2*R)≠0 by positivity),bo xF]
lemma ny {α E:Type*} [f8 α] {μ:Measure α}
  [f5 E] {q:ENNReal} (hq:1≤q) {ε:ℝ} (iH:0<ε)
  {a b c:α→E} (ha:gl a μ) (hb:gl b μ)
  (hc:gl c μ) (ha1:eLpNorm a q μ<ofReal (ε/2))
  (y0:eLpNorm b q μ<ofReal (ε/4))
  (nw:eLpNorm c q μ<ofReal (ε/4)):
  eLpNorm (a+(b+c)) q μ<ofReal ε :=
 calc
   eLpNorm (a+(b+c)) q μ≤eLpNorm a q μ+(eLpNorm b q μ+eLpNorm c q μ):=(bl ha (hb.add hc) hq).trans (cl (bl hb hc hq) _)
  _<ofReal (ε/2)+(ofReal (ε/4)+ofReal (ε/4)):=
    bM ha1 (bM y0 nw)
  _=ofReal ε:=by
    rw[← bx (by positivity) (by positivity),← bx (by positivity) (by positivity)];congr 1;ring
lemma j8 {n:ℕ} {p:ℝ} (hp:1<p)
  {U:Set (f4 n)} (hUb:gi U)
  {f:f4 n→ℝ} {df:f4 n→f4 n}
  (hf:InW01p p U f df) (hf2:MemLp f 2 (f3 U))
  {ε:ℝ} (iH:0<ε):
  ∃ φ:f4 n→ℝ,ContDiff ℝ e φ∧gj φ∧tsupport φ⊆U∧eLpNorm (f - φ) 2 (f3 U)<ofReal ε∧eLpNorm (f - φ) (ofReal p) (f3 U)<ofReal ε∧eLpNorm (df-gradX φ) (ofReal p) (f3 U)<ofReal ε:=by
 have gV:0<p:=by linarith
 have qW:(1:ENNReal)≤ofReal p:=by simpa using hp.le
 have uz:volume U<⊤:=hUb.measure_lt_top;let zw:gg (0:ℝ):=⟨1,2,aU,fd⟩;let ζ:ℝ→ℝ:=zw;have ie:ContDiff ℝ e ζ:=zw.contDiff;have km:∀ s,0≤ζ s:=fun s=>zw.nonneg
 have kD:∀ s,ζ s≤1:=fun s=>zw.le_one
 have rv:∀ s,|s|≤1→ζ s=1:=fun s hs=>zw.one_of_mem_closedBall (by simpa [Real.closedBall_eq_Icc,abs_le] using hs)
 have p2:∀ s,2≤|s|→ζ s=0:=fun s hs=>zw.zero_of_le_dist (by simpa [bp] using hs)
 let β:ℕ→ℝ→ℝ:=fun K s=>∫ t in (0:ℝ)..s,ζ (t/((K:ℝ)+1))
 have jb:∀ K,β K 0=0:=fun K=>by simp[β]
 have lD:∀ K s,HasDerivAt (β K) (ζ (s/((K:ℝ)+1))) s:=fun K s =>
  intervalIntegral.integral_hasDerivAt_right
   ((ie.continuous.comp (continuous_id.div_const _)).intervalIntegrable _ _)
   ((ie.continuous.comp (continuous_id.div_const _)).stronglyMeasurableAtFilter _ _)
   (ie.continuous.comp (continuous_id.div_const _)).continuousAt
 have iS:∀ K,ContDiff ℝ e (β K):=fun K=>by
  rw[contDiff_infty_iff_deriv];refine⟨fun s=>(lD K s).differentiableAt,?_⟩
  have hd:deriv (β K)=fun s=>ζ (s/((K:ℝ)+1)):=by
   ext s;exact(lD K s).deriv
  rw[hd];exact ie.comp (contDiff_id.div_const _)
 have kE:∀ K s₁ kj,|β K s₁ - β K kj|≤|s₁ - kj|:=by
  intro K s₁ kj
  have ii:β K s₁ - β K kj=∫ t in kj..s₁,ζ (t/((K:ℝ)+1)):=by
   symm
   exact cf (fun t _=>lD K t)
    ((ie.continuous.comp (continuous_id.div_const _)).intervalIntegrable _ _)
  rw[ii]
  calc
    |∫ t in kj..s₁,ζ (t/((K:ℝ)+1))|≤(1:ℝ) * |s₁ - kj|:=by
     have Cd:=intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=kj) (b:=s₁) (C:=(1:ℝ)) (f:=fun t=>ζ (t/((K:ℝ)+1)))
      (fun t _=>by rw[ak (km _)];exact kD _)
     rwa[Y] at Cd
   _=|s₁ - kj|:=c7 _
 have s6:∀ (K:ℕ) (s:ℝ),|s|≤(K:ℝ)+1→β K s=s:=by
  intro K s hs;have hR:0<(K:ℝ)+1:=by positivity
  have rg:∫ t in (0:ℝ)..s,ζ (t/((K:ℝ)+1))=∫ _ in (0:ℝ)..s,(1:ℝ):=by
   refine dR (fun t ht=>rv _ ?_)
   rw[eB,bg hR,div_le_one hR];rw[mem_uIcc] at ht;rcases ht with⟨h1,h2⟩ | ⟨h1,h2⟩
   ·rw[ba h1];exact h2.trans ((cZ s).trans hs)
   ·rw[abs_of_nonpos h2];linarith[(neg_le_abs s).trans hs]
  simp[β,rg]
 have oO:∀ K s,|β K s|≤2*((K:ℝ)+1):=by
  intro K s;set R:ℝ:=(K:ℝ)+1;have hR:0<R:=by positivity
  by_cases hs:|s|≤2*R
  ·have h0:=kE K s 0;simp only[jb K,cY] at h0;exact h0.trans hs
  ·have jO:=lt_of_not_ge hs
   by_cases zB:0≤s
   ·have Dp:2*R<s:=by rwa[ba zB] at jO
    have jB:β K s=β K (2*R)+∫ t in (2*R)..s,ζ (t/R):=by
     simp only[β]
     exact(cR
      ((ie.continuous.comp (continuous_id.div_const _)).intervalIntegrable _ _)
      ((ie.continuous.comp (continuous_id.div_const _)).intervalIntegrable _ _)).symm
    have p8:∫ t in (2*R)..s,ζ (t/R)=0:=by
     have hc:∫ t in (2*R)..s,ζ (t/R)=∫ _ in (2*R)..s,(0:ℝ):=by
      refine dR (fun t ht=>p2 _ ?_)
      rw[uIcc_of_le Dp.le] at ht;rw[eB,bg hR,c5 hR,ba (by linarith[ht.1])]
      exact ht.1
     simp[hc]
    rw[jB,p8,cv];simpa [jb K,bg hR] using kE K (2*R) 0
   ·have Dp:s < -(2*R):=by
     have:2*R < -s:=by rwa[dE (lt_of_not_ge zB)] at jO
     linarith
    have jB:β K s=β K (-(2*R))+∫ t in (-(2*R))..s,ζ (t/R):=by
     simp only[β]
     exact(cR
      ((ie.continuous.comp (continuous_id.div_const _)).intervalIntegrable _ _)
      ((ie.continuous.comp (continuous_id.div_const _)).intervalIntegrable _ _)).symm
    have p8:∫ t in (-(2*R))..s,ζ (t/R)=0:=by
     have hc:∫ t in (-(2*R))..s,ζ (t/R)=∫ _ in (-(2*R))..s,(0:ℝ):=by
      refine dR (fun t ht=>p2 _ ?_)
      rw[uIcc_of_ge Dp.le] at ht;rw[eB,bg hR,c5 hR,dE (by linarith[ht.2])]
      linarith[ht.2]
     simp[hc]
    rw[jB,p8,cv];simpa [jb K,bg hR] using kE K (-(2*R)) 0
 have vP:Integrable (fun x=>|f x|^(2:ℝ)) (volume.restrict U):=by
  simpa using hf2.integrable_norm_rpow (by norm_num) (by norm_num)
 have vM:Integrable (fun x=>|f x|^p) (volume.restrict U):=by
  simpa [ad gV.le] using
   hf.1.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr gV) ae
 have qn:Integrable (fun x=>‖df x‖^p) (volume.restrict U):=by
  simpa [ad gV.le] using
   hf.2.1.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr gV) ae
 have Au:Tendsto (fun K:ℕ=>∫ x in U,|f x - β K (f x)|^2) atTop (nhds 0):=by
  have htd:=aY (μ:=volume.restrict U) (F:=fun K x=>|f x - β K (f x)|^2) (f:=fun _=>(0:ℝ)) (fun x=>(2:ℝ)^2 * |f x|^2)
   (fun K=>((hf.1.aestronglyMeasurable.sub
    ((iS K).continuous.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)).norm.pow 2))
   (vP.const_mul _)
   (fun K=>Eventually.of_forall (fun x=>by
    simp only[aK,ak (aG _)]
    have j3:|f x - β K (f x)|≤2 * |f x|:=by
     have:|β K (f x)|≤|f x|:=by simpa [Y,jb K] using kE K (f x) 0
     linarith[eA (f x) (β K (f x))]
    have oF:=bR (aN _) j3 2;exact oF.trans (a6 (by ring))))
   (Eventually.of_forall (fun x=>(bw (x:=(0:ℝ))).congr' (by
    obtain⟨oM,os⟩:=exists_nat_ge |f x|;filter_upwards[d3 oM] with K hK
    have:|f x|≤(K:ℝ)+1:=os.trans (by exact_mod_cast ft hK)
    show(0:ℝ)=|f x - β K (f x)|^2;simp[s6 K (f x) this])))
  rwa[e8] at htd
 have htp:Tendsto (fun K:ℕ=>∫ x in U,|f x - β K (f x)|^p) atTop (nhds 0):=by
  simpa using aY (fun x=>(2:ℝ)^p * |f x|^p)
   (fun K=>(((hf.1.aestronglyMeasurable.sub
    ((iS K).continuous.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)).norm).aemeasurable.pow_const p).aestronglyMeasurable)
   (vM.const_mul _)
   (fun K=>Eventually.of_forall (fun x=>by
    simp only[Y,ba (o (aN _) _)]
    have j3:|f x - β K (f x)|≤2 * |f x|:=by
     have:|β K (f x)|≤|f x|:=by simpa [Y,jb K] using kE K (f x) 0
     linarith[eA (f x) (β K (f x))]
    exact(an (aN _) j3 gV.le).trans
     (a6 (aD (by norm_num) (aN _)))))
   (Eventually.of_forall (fun x=>(bw (x:=(0:ℝ))).congr' (by
    obtain⟨oM,os⟩:=exists_nat_ge |f x|;filter_upwards[d3 oM] with K hK
    have:|f x|≤(K:ℝ)+1:=os.trans (by exact_mod_cast ft hK)
    simp[s6 K (f x) this,Real.zero_rpow gV.ne'])))
 have htg:Tendsto (fun K:ℕ=>∫ x in U,‖df x - ζ (f x/((K:ℝ)+1))•df x‖^p) atTop (nhds 0):=by
  simpa using aY (fun x=>‖df x‖^p)
   (fun K=>((hf.2.1.aestronglyMeasurable.sub
    (((ie.continuous.comp (continuous_id.div_const _)).comp_aestronglyMeasurable
     hf.1.aestronglyMeasurable).smul hf.2.1.aestronglyMeasurable)).norm.aemeasurable.pow_const p).aestronglyMeasurable)
   qn
   (fun K=>Eventually.of_forall (fun x=>by
    simp only[Y,ba (o (l _) _)];have ii:df x - ζ (f x/((K:ℝ)+1))•df x=(1 - ζ (f x/((K:ℝ)+1)))•df x:=by rw[fi,ec]
    have DC:‖df x - ζ (f x/((K:ℝ)+1))•df x‖=(1 - ζ (f x/((K:ℝ)+1)))*‖df x‖:=by
     rw[ii,a4,Y,ba (by linarith[kD (f x/((K:ℝ)+1))])]
    exact(a6 (dJ (fun u:ℝ=>u^p) DC)).trans (an (aF (by linarith[kD (f x/((K:ℝ)+1))]) (l _))
     (dn (l _) (by linarith[km (f x/((K:ℝ)+1))])) gV.le)))
   (Eventually.of_forall (fun x=>(bw (x:=(0:ℝ))).congr' (by
    obtain⟨oM,os⟩:=exists_nat_ge |f x|;filter_upwards[d3 oM] with K hK
    have hR:0<(K:ℝ)+1:=by positivity
    have h1:|f x/((K:ℝ)+1)|≤1:=by
     rw[eB,bg hR,div_le_one hR];exact os.trans (by exact_mod_cast ft hK)
    simp[rv _ h1,Real.zero_rpow gV.ne'])))
 have Bc:(0:ℝ)<(ε/2)^2:=by positivity
 have Cl:(0:ℝ)<(ε/2)^p:=by positivity
 obtain⟨K,⟨hK2,hKp⟩,hKg⟩:=(((Au.eventually (cL Bc)).and
  (htp.eventually (cL Cl))).and (htg.eventually (cL Cl))).exists
 set R:ℝ:=(K:ℝ)+1;have hR:0<R:=by positivity
 have nY:∀ m:ℕ,∃ ψ:f4 n→ℝ,
   ContDiff ℝ e ψ∧gj ψ∧tsupport ψ⊆U ∧
    eLpNorm (ψ - f) (ofReal p) (f3 U)<ofReal ((1/2:ℝ)^m/(1+(volume U).toReal))∧
    eLpNorm (gradX ψ - df) (ofReal p) (f3 U)<ofReal ((1/2:ℝ)^m):=by
  intro m;set η:ℝ:=min ((1/2:ℝ)^m/(1+(volume U).toReal)) ((1/2:ℝ)^m);obtain⟨ψ,lk,hk,EL,h1,h2⟩:=hf.2.2 η (by positivity)
  refine⟨ψ,lk,hk,EL,?_,?_⟩
  ·rw[show ψ - f=-(f - ψ) by abel,dy]
   exact aE h1 (aL (a7 _ _))
  ·rw[show gradX ψ - df=-(df-gradX ψ) by abel,dy]
   exact aE h2 (aL (a5 _ _))
 choose h6 lX rt zX wo zW using nY
 have sX:∀ᵐ x ∂(f3 U),Tendsto (fun m=>h6 m x) atTop (nhds (f x)):=by
  have j1:(∫⁻ x in U,∑' m:ℕ,‖(h6 m-f) x‖ₑ)<⊤:=by
   have nF:∀ m,gl (h6 m-f) (volume.restrict U):=fun m=>((lX m).continuous.aestronglyMeasurable.restrict).sub hf.1.aestronglyMeasurable
   rw[dM (fun m=>(nF m).enorm)]
   set cU:ENNReal:=(volume U)^(1-1/p)
   have vY:cU<⊤:=aX (by
    rw[sub_nonneg];exact e7 hp.le gV.le) uz.ne
   have BX:∀ m,(∫⁻ x in U,‖(h6 m-f) x‖ₑ)≤ofReal ((1/2:ℝ)^m)*cU:=by
    intro m;rw[← fA]
    have j3:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p:=1) (q:=ofReal p)
     (μ:=volume.restrict U) qW (nF m)
    simp only[ENNReal.toReal_one,ad gV.le,aV,dp] at j3
    exact j3.trans (mul_le_mul' ((wo m).le.trans (aL
     (eY (by positivity) (by linarith[ah (a:=volume U)]))))
     (a6 (by simp[cU])))
   calc
     (∑' m:ℕ,∫⁻ x in U,‖(h6 m-f) x‖ₑ)≤∑' m:ℕ,ofReal ((1/2:ℝ)^m)*cU:=c4 BX
    _=(∑' m:ℕ,ofReal ((1/2:ℝ)^m))*cU:=ENNReal.tsum_mul_right
    _=ofReal (∑' m:ℕ,(1/2:ℝ)^m)*cU:=by
      rw[cb (fun _=>by positivity)
       (cg (r:=(1/2:ℝ)) (by norm_num) (by norm_num))]
    _<⊤:=b0 bt vY
  have nF:∀ m,gl (h6 m-f) (volume.restrict U):=fun m=>((lX m).continuous.aestronglyMeasurable.restrict).sub hf.1.aestronglyMeasurable
  filter_upwards[eE (AEMeasurable.tsum (fun m=>(nF m).enorm)) j1.ne] with x hx
  have sM:=(cK c9).comp
   (bI hx.ne)
  rw[dK];exact sM.congr fun m=>by dsimp only[Function.comp_apply,Pi.sub_apply];rw[toReal_enorm]
 let iF:ℕ→f4 n→ℝ:=fun m x=>β K (h6 m x)
 have s3:∀ m x,gradX (iF m) x=ζ (h6 m x/R)•gradX (h6 m) x:=by
  intro m x;ext i;have Bm:HasFDerivAt (h6 m) (fderiv ℝ (h6 m) x) x:=((lX m).differentiable (by simp) x).hasFDerivAt
  have Bl:HasDerivAt (β K) (ζ (h6 m x/R)) (h6 m x):=lD K (h6 m x);have uo:HasFDerivAt (iF m) (ζ (h6 m x/R)•fderiv ℝ (h6 m) x) x:=Bl.comp_hasFDerivAt x Bm;simp[gradX,uo.fderiv,smul_apply]
 have vA:Tendsto (fun m=>∫ x in U,|β K (f x)-iF m x|^(2:ℝ))
   atTop (nhds 0):=by
  simpa [e8] using aY
   (F:=fun m x=>|β K (f x)-iF m x|^(2:ℝ)) (f:=fun _=>(0:ℝ))
   (fun _:f4 n=>(4*R)^(2:ℝ))
   (fun m=>(((((iS K).continuous.comp_aestronglyMeasurable hf.1.aestronglyMeasurable).sub (((iS K).continuous.comp (lX m).continuous).aestronglyMeasurable.restrict)).norm).aemeasurable.pow_const 2).aestronglyMeasurable)
   (eh uz.ne)
   (fun m=>Eventually.of_forall (fun x=>by
    have qw:|β K (f x)-iF m x|≤4*R:=by linarith[eA (β K (f x)) (iF m x),oO K (f x),oO K (h6 m x)]
    simp only[aK,ak (aG _)];exact bR (aN _) qw 2))
   (by
     filter_upwards[sX] with x hx
     have hbc:=((iS K).continuous.continuousAt.tendsto.comp hx)
     have ii:Tendsto (fun m=>|β K (f x)-iF m x|) atTop (nhds 0):=by
      simpa [eK] using tendsto_iff_norm_sub_tendsto_zero.mp hbc
     simpa using ii.rpow_const (Or.inr (by norm_num:(0:ℝ)≤2)))
 have vy:Tendsto (fun m=>eLpNorm ((β K ∘ f)-iF m) (ofReal p)
   (volume.restrict U)) atTop (nhds 0):=by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' bw
   (g:=fun _=>(0:ENNReal))
   (h:=fun m=>ofReal ((1/2:ℝ)^m/(1+(volume U).toReal))) ?_
   (Eventually.of_forall (fun _=>bot_le))
   (Eventually.of_forall (fun m=>?_))
  ·rw[← d5]
   exact cq (by simpa using (cG (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).div_const (1+(volume U).toReal))
  ·refine(eLpNorm_mono_enorm (g:=h6 m-f) (fun x=>?_)).trans (wo m).le
   exact enorm_le_iff_norm_le.mpr (by simpa [iF,Y,eK] using kE K (f x) (h6 m x))
 have tX:Tendsto (fun m=>∫ x in U,‖(ζ (f x/R) - ζ (h6 m x/R))•df x‖^p) atTop (nhds 0):=by
  simpa [e8] using aY (μ:=volume.restrict U) (F:=fun m x=>‖(ζ (f x/R) - ζ (h6 m x/R))•df x‖^p) (f:=fun _=>(0:ℝ))
   (fun x=>(2:ℝ)^p*‖df x‖^p)
   (fun m=>((((((ie.continuous.comp (continuous_id.div_const R)).comp_aestronglyMeasurable hf.1.aestronglyMeasurable).sub
    (((ie.continuous.comp (continuous_id.div_const R)).comp (lX m).continuous).aestronglyMeasurable.restrict)).smul hf.2.1.aestronglyMeasurable).norm).aemeasurable.pow_const p).aestronglyMeasurable)
   (qn.const_mul _)
   (fun m=>Eventually.of_forall (fun x=>by
    have heq:‖(ζ (f x/R) - ζ (h6 m x/R))•df x‖=|ζ (f x/R) - ζ (h6 m x/R)| * ‖df x‖:=by
     rw[a4,Y]
    change ‖‖(ζ (f x/R) - ζ (h6 m x/R))•df x‖^p‖≤_;rw[ak (o (l _) _),heq]
    have h2:|ζ (f x/R) - ζ (h6 m x/R)|≤2:=by
     have:=km (f x/R);have:=kD (f x/R);have:=km (h6 m x/R);have:=kD (h6 m x/R);have vn:=eA (ζ (f x/R)) (ζ (h6 m x/R));linarith[vn,km (f x/R),km (h6 m x/R),ba (km (f x/R)),ba (km (h6 m x/R))]
    exact(an (by positivity)
     (aa h2 (l _)) gV.le).trans
     (a6 (aD (by norm_num) (l _)))))
   (by
     filter_upwards[sX] with x hx
     have B6:=(ie.continuous.comp (continuous_id.div_const R)).continuousAt.tendsto.comp hx
     have h0:Tendsto (fun m=>‖(ζ (f x/R) - ζ (h6 m x/R))•df x‖)
       atTop (nhds 0):=by
      have:=(tendsto_iff_norm_sub_tendsto_zero.mp B6).mul_const ‖df x‖;simpa [a4,eK] using this
     simpa [aQ gV.ne'] using h0.rpow_const (Or.inr gV.le))
 have yg:Tendsto (fun m:ℕ=>ofReal ((1/2:ℝ)^m)) atTop (nhds 0):=by
  rw[← d5];exact cq (cG (by norm_num) (by norm_num))
 have mI:∀ {E:Type} [f5 E] {r c:ℝ},0<r→0<c →
   ∀ (g:f4 n→E),gl g (volume.restrict U)→Integrable (fun x=>‖g x‖^r) (volume.restrict U)→(∫ x in U,‖g x‖^r)<c^r→eLpNorm g (ofReal r) (f3 U)<ofReal c:=by
  intro E _ r c hr hc g _ yE j1
  have j2:(∫⁻ x in U,‖g x‖ₑ^r)=ofReal (∫ x in U,‖g x‖^r):=by
   rw[aA yE
    (Eventually.of_forall (fun _=>o (l _) _))]
   refine bi (fun x=>?_)
   rw[← bv (g x),av (l _),au (l _) hr.le]
  rw[az (ENNReal.ofReal_ne_zero_iff.mpr hr)
   ae,ad hr.le,j2]
  calc
    (ofReal (∫ x in U,‖g x‖^r))^(1/r)<(ofReal (c^r))^(1/r):=
     ENNReal.rpow_lt_rpow ((ch (by positivity)).mpr j1)
      (by positivity)
   _=ofReal c:=by
     have uL:=(au (o hc.le r) (one_div_nonneg.mpr hr.le)).symm;rw[← af hc.le,aw hr.ne',ay] at uL;exact uL.symm
 obtain⟨m,⟨⟨q4,wP⟩,hmg1⟩,hmg2⟩:=
  ((((vA.eventually (cL (show(0:ℝ)<(ε/2)^2 by positivity))).and
   (vy.eventually (cL (ENNReal.ofReal_pos.mpr (b5 iH))))).and
   (tX.eventually (cL (show(0:ℝ)<(ε/4)^p by positivity)))).and
   (yg.eventually (cL (ENNReal.ofReal_pos.mpr (by positivity:0<ε/4))))).exists
 refine⟨iF m,(iS K).comp (lX m),(rt m).comp_left (jb K),(tsupport_comp_subset (jb K) (h6 m)).trans (zX m),?_,?_,?_⟩
 ·
  have mU:MemLp (β K ∘ f) 2 (f3 U):=
   hf2.norm.mono' ((iS K).continuous.comp_aestronglyMeasurable hf2.aestronglyMeasurable)
    (Eventually.of_forall (fun x=>by simpa [Y,jb K] using kE K (f x) 0))
  have qE:MemLp (iF m) 2 (f3 U):=
   (((iS K).comp (lX m)).continuous.memLp_of_hasCompactSupport
    ((rt m).comp_left (jb K))).restrict U
  have i8:eLpNorm (f - β K ∘ f) 2 (f3 U)<ofReal (ε/2):=by
   have uI:(2:ENNReal)=ofReal 2:=by norm_num
   have h0:=mI (r:=2) cu (b5 iH) (f - β K ∘ f) (hf2.sub mU).aestronglyMeasurable
    (((hf2.sub mU).integrable_norm_pow (by norm_num:(2:ℕ)≠0)).congr (ac _ fun x=>(aK _).symm))
    (by rw[aK];exact cC (aq (ac _ fun x=>by change ‖f x - β K (f x)‖^(2:ℝ)=|f x - β K (f x)|^2;rw[aK,Y])) hK2)
   rwa[← uI] at h0
  have kb:eLpNorm ((β K ∘ f)-iF m) 2 (f3 U)<ofReal (ε/2):=by
   have uI:(2:ENNReal)=ofReal 2:=by norm_num
   have h0:=mI (r:=2) cu (b5 iH) ((β K ∘ f)-iF m) (mU.sub qE).aestronglyMeasurable
    (((mU.sub qE).integrable_norm_pow (by norm_num:(2:ℕ)≠0)).congr (ac _ fun x=>(aK _).symm))
    (by rw[aK];exact cC (aq (ac _ fun x=>by dsimp only[Pi.sub_apply,Function.comp_apply];rw[Y])) q4)
   rwa[← uI] at h0
  have tG:f-iF m=(f - β K ∘ f)+((β K ∘ f)-iF m):=funext fun x=>by dsimp only[Pi.sub_apply,Pi.add_apply];ring
  rw[tG]
  calc
    eLpNorm ((f - β K ∘ f)+((β K ∘ f)-iF m)) 2 (f3 U)≤eLpNorm (f - β K ∘ f) 2 _+eLpNorm ((β K ∘ f)-iF m) 2 _ :=
     bl (hf2.sub mU).aestronglyMeasurable
      (mU.sub qE).aestronglyMeasurable b6
   _<ofReal (ε/2)+ofReal (ε/2):=bM i8 kb
   _=ofReal ε:=by rw[← bx (by positivity) (by positivity)];ring_nf
 ·
  have pb:MemLp (β K ∘ f) (ofReal p) (f3 U):=
   hf.1.norm.mono' ((iS K).continuous.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)
    (Eventually.of_forall (fun x=>by simpa [Y,jb K] using kE K (f x) 0))
  have xx:MemLp (iF m) (ofReal p) (f3 U):=
   (((iS K).comp (lX m)).continuous.memLp_of_hasCompactSupport
    ((rt m).comp_left (jb K))).restrict U
  have i8:eLpNorm (f - β K ∘ f) (ofReal p) (f3 U)<ofReal (ε/2):=by
   have DU:Integrable (fun x=>‖(f - β K ∘ f) x‖^p) (volume.restrict U):=by
    simpa [ad gV.le] using ((hf.1.sub pb).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr gV) ae)
   exact mI (r:=p) gV (b5 iH) (f - β K ∘ f) (hf.1.sub pb).aestronglyMeasurable DU
    (cC (aq (ac _ fun x=>by dsimp only[Pi.sub_apply,Function.comp_apply];rw[Y])) hKp)
  have tG:f-iF m=(f - β K ∘ f)+((β K ∘ f)-iF m):=funext fun x=>by dsimp only[Pi.sub_apply,Pi.add_apply];ring
  rw[tG]
  calc
    eLpNorm ((f - β K ∘ f)+((β K ∘ f)-iF m)) (ofReal p) (f3 U)≤eLpNorm (f - β K ∘ f) _ _+eLpNorm ((β K ∘ f)-iF m) _ _ :=
     bl (hf.1.sub pb).aestronglyMeasurable
      (pb.sub xx).aestronglyMeasurable qW
   _<ofReal (ε/2)+ofReal (ε/2):=bM i8 wP
   _=ofReal ε:=by rw[← bx (by positivity) (by positivity)];ring_nf
 ·
  let g1:f4 n→f4 n:=fun x=>ζ (f x/R)•df x
  let g2:f4 n→f4 n:=fun x=>ζ (h6 m x/R)•df x
  have oR:MemLp g1 (ofReal p) (f3 U):=
   hf.2.1.norm.mono' (((ie.continuous.comp (continuous_id.div_const R)).comp_aestronglyMeasurable hf.1.aestronglyMeasurable).smul hf.2.1.aestronglyMeasurable)
    (Eventually.of_forall (fun x=>by
     rw[a4,Y,ba (km _)];exact dn (l _) (kD _)))
  have rU:MemLp g2 (ofReal p) (f3 U):=
   hf.2.1.norm.mono' ((((ie.continuous.comp (continuous_id.div_const R)).comp (lX m).continuous).aestronglyMeasurable.restrict).smul hf.2.1.aestronglyMeasurable)
    (Eventually.of_forall (fun x=>by
     rw[a4,Y,ba (km _)];exact dn (l _) (kD _)))
  have yy:MemLp (gradX (iF m)) (ofReal p) (f3 U):=
   ((gW ((iS K).comp (lX m))).memLp_of_hasCompactSupport
    (hA ((rt m).comp_left (jb K)))).restrict U
  have D6:eLpNorm (df-g1) (ofReal p) (f3 U)<ofReal (ε/2):=
   mI gV (b5 iH) (df-g1) (hf.2.1.sub oR).aestronglyMeasurable
    (by
     simpa [ad gV.le] using ((hf.2.1.sub oR).integrable_norm_rpow
     (ENNReal.ofReal_ne_zero_iff.mpr gV) ae))
    hKg
  have D5:eLpNorm (g1-g2) (ofReal p) (f3 U)<ofReal (ε/4):=
   mI gV (by positivity) (g1-g2) (oR.sub rU).aestronglyMeasurable
    (by
     simpa [ad gV.le] using ((oR.sub rU).integrable_norm_rpow
     (ENNReal.ofReal_ne_zero_iff.mpr gV) ae))
    (by simpa [g1,g2,fi] using hmg1)
  have D4:eLpNorm (g2-gradX (iF m)) (ofReal p) (f3 U)<ofReal (ε/4):=by
   refine bB (eLpNorm_mono (g:=gradX (h6 m)-df) (fun x=>?_))
    ((zW m).trans hmg2)
   simp only[g2,Pi.sub_apply,s3 m x,← dX,a4,Y,ba (km _),dB];exact dn (l _) (kD _)
  have jB:df-gradX (iF m)=(df-g1)+((g1-g2)+(g2-gradX (iF m))):=by
   abel
  rw[jB]
  exact ny qW iH (hf.2.1.sub oR).aestronglyMeasurable
   (oR.sub rU).aestronglyMeasurable (rU.sub yy).aestronglyMeasurable
   D6 D5 D4
end P3
namespace P4A
lemma h5 {r:ℝ} (hr:1<r):r.HolderConjugate (r/(r-1)):=
 Real.holderConjugate_iff.mpr ⟨hr,by
  field_simp[show r-1≠0 by linarith,show r≠0 by linarith];ring⟩
lemma l3 {a b r r':ℝ} (ha:0≤a) (hb:0≤b) (iI:r.HolderConjugate r'):
  a*b≤a^r/r+b^r'/r':=by
 have hr:0<r:=iI.pos;have vq:0<r':=iI.symm.pos
 have h:=a8 (w₁:=1/r) (w₂:=1/r')
  (p₁:=a^r) (p₂:=b^r') (by positivity) (by positivity)
  (o ha _) (o hb _) (by simpa [dp] using iI.inv_add_inv_eq_one)
 rwa[← af ha,← af hb,aw hr.ne',aw vq.ne',ay,ay,br,br] at h
lemma gD {α E:Type*} [f8 α] {μ:Measure α}
  [f5 E] {r:ℝ} (hr:0<r) {f:α→E}
  (hf:MemLp f (ofReal r) μ):
  Integrable (fun x=>‖f x‖^r) μ:=by
 simpa [ad hr.le] using
  hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ae
lemma h9 {α E:Type*} [f8 α] {μ:Measure α}
  [f5 E] {r:ℝ} (hr:0<r) {f:α→E}
  (md:gl f μ) (nk:Integrable (fun x=>‖f x‖^r) μ):
  MemLp f (ofReal r) μ:=by
 refine⟨md,?_⟩
 rw[az (ENNReal.ofReal_ne_zero_iff.mpr hr)
  ae,ad hr.le]
 refine aX (by positivity) ?_
 have ol:(∫⁻ x,‖f x‖ₑ^r ∂μ)=∫⁻ x,‖‖f x‖^r‖ₑ ∂μ :=
  bi (fun x=>by
   rw[← bv (f x),av (l (f x)),av (o (l (f x)) r),au (l (f x)) hr.le])
 exact(cC ol nk.2).ne
lemma ir {α E:Type*} [f8 α] {μ:Measure α}
  [f5 E] {r:ℝ} (hr:0<r) {f:α→E}
  (hf:MemLp f (ofReal r) μ):
  (eLpNorm f (ofReal r) μ).toReal^r=∫ x,‖f x‖^r ∂μ:=by
 have nk:=gD hr hf;have ku:0≤∫ x,‖f x‖^r ∂μ:=ao (fun _=>o (l _) _)
 have j2:(∫⁻ x,‖f x‖ₑ^r ∂μ)=ofReal (∫ x,‖f x‖^r ∂μ):=by
  rw[aA nk
   (ac _ (fun _=>o (l _) _))]
  refine bi (fun x=>?_)
  rw[← bv (f x),av (l _),au (l _) hr.le]
 rw[az (ENNReal.ofReal_ne_zero_iff.mpr hr)
  ae,ad hr.le,j2,
  ← bN,ad ku,← af ku,
  bE hr.ne',ay]
lemma g9 {α E:Type*} [f8 α] {μ:Measure α}
  [f5 E] {r:ℝ} (hr:0<r) (u:Lp E (ofReal r) μ):
  ‖u‖^r=∫ x,‖u x‖^r ∂μ:=by
 rw[b9,ir hr (Lp.memLp u)]
lemma hJ {α:Type*} {m:ℕ} [f8 α] {μ:Measure α}
  {r r':ℝ} (iI:r.HolderConjugate r') {f g:α→f4 m}
  (hf:MemLp f (ofReal r) μ) (hg:MemLp g (ofReal r') μ):
  Integrable (fun x=>inner ℝ (f x) (g x)) μ ∧
   |∫ x,inner ℝ (f x) (g x) ∂μ| ≤
    (eLpNorm f (ofReal r) μ).toReal*(eLpNorm g (ofReal r') μ).toReal:=by
 have hr:0<r:=iI.pos;have vq:0<r':=iI.symm.pos;have h1:=(gD hr hf).div_const r;have h2:=(gD vq hg).div_const r'
 have lp:Integrable (fun x=>‖f x‖*‖g x‖) μ :=
  (h1.add h2).mono' (hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm)
   (ac _ (fun x=>by
    rw[ak (aF (l _) (l _))];exact l3 (l _) (l _) iI))
 have oH:Integrable (fun x=>inner ℝ (f x) (g x)) μ :=
  lp.mono' ((@dd ℝ (f4 m) _ _ _).comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
   (ac _ (fun x=>aO (f x) (g x)))
 refine⟨oH,?_⟩
 calc
   |∫ x,inner ℝ (f x) (g x) ∂μ|≤∫ x,|inner ℝ (f x) (g x)| ∂μ:=cH
  _≤∫ x,‖f x‖*‖g x‖ ∂μ :=
    aR oH.abs lp (fun x=>aO _ _)
  _≤(∫ x,‖f x‖^r ∂μ)^(1/r)*(∫ x,‖g x‖^r' ∂μ)^(1/r'):=
    bG iI hf hg
  _=(eLpNorm f (ofReal r) μ).toReal *
     (eLpNorm g (ofReal r') μ).toReal:=by
    rw[← ir hr hf,← ir vq hg,← af ah,← af ah,aw hr.ne',aw vq.ne',ay,ay]
lemma jg {α:Type*} {m:ℕ} [f8 α] {μ:Measure α}
  {p:ℝ} (hp:1<p) (hp2:p<2)
  {f g:α→f4 m} (hf:MemLp f (ofReal p) μ) (hg:MemLp g (ofReal p) μ)
  {c:ℝ} (hc:0<c) {D:α→ℝ} (hDi:Integrable D μ)
  (oG:∀ᵐ x ∂μ,c*(‖f x‖+‖g x‖)^(p-2)*‖f x-g x‖^2≤D x):
  ∫ x,‖f x-g x‖^p ∂μ ≤
   ((∫ x,D x ∂μ)/c)^(p/2)*(∫ x,(‖f x‖+‖g x‖)^p ∂μ)^((2-p)/2):=by
 have gV:0<p:=zero_lt_one.trans hp
 have xi:∀ᵐ x ∂μ,0≤D x:=by
  filter_upwards[oG] with x hx
  refine bV ?_ hx
  by_cases h:f x=g x
  ·simp[h]
  ·have kL:0<‖f x‖+‖g x‖:=aE (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (bT _ _)
   positivity
 set A:α→ℝ:=fun x=>(‖f x‖+‖g x‖)^(p*(p-2)/2)*‖f x-g x‖^p
 set B:α→ℝ:=fun x=>(‖f x‖+‖g x‖)^(p*(2-p)/2)
 set q₁:ℝ:=2/p;set q₂:ℝ:=2/(2-p)
 have hq:q₁.HolderConjugate q₂:=Real.holderConjugate_iff.mpr
  ⟨(one_lt_div gV).mpr hp2,by
   simp only[q₁,q₂];field_simp[gV.ne',show 2-p≠0 by linarith];ring⟩
 have r9:∀ x,0≤A x:=fun x=>aF (o (by positivity) _) (o (l _) _)
 have qt:∀ x,0≤B x:=fun x=>o (by positivity) _
 have xo:∀ᵐ x ∂μ,A x^q₁≤D x/c:=by
  filter_upwards[oG] with x hx
  by_cases h:f x=g x
  ·have hD0:0≤D x:=by simpa [h] using hx
   simp[A,h,Real.zero_rpow gV.ne',Real.zero_rpow hq.pos.ne',div_nonneg hD0 hc.le]
  ·have kL:0<‖f x‖+‖g x‖:=aE (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (bT _ _)
   rw[c5 hc]
   have heq:A x^q₁=(‖f x‖+‖g x‖)^(p-2)*‖f x-g x‖^2:=by
    simp only[A,q₁];rw[aD (o kL.le _) (o (l _) _),← af kL.le,← af (l _),← aK];have e1:p*(p-2)/2*(2/p)=p-2:=by field_simp[gV.ne']
    have e2:p*(2/p)=2:=by field_simp[gV.ne']
    rw[e1,e2]
   rw[heq];linarith
 have tD:Integrable (fun x=>(‖f x‖+‖g x‖)^p) μ :=
  (gD gV (hf.norm.add hg.norm)).congr
   (ac _ (fun x=>by
    simp[Real.norm_of_nonneg (add_nonneg (norm_nonneg (f x)) (norm_nonneg (g x)))]))
 have xm:∀ x,B x^q₂=(‖f x‖+‖g x‖)^p:=fun x=>by
  simp only[B,q₂];rw[← af (by positivity)]
  congr 1;field_simp[show 2-p≠0 by linarith]
 have Gk:MemLp A (ofReal q₁) μ:=by
  have j5:gl A μ:=(((hf.aestronglyMeasurable.norm.add hg.aestronglyMeasurable.norm).aemeasurable.pow_const _).aestronglyMeasurable).mul
   (((hf.sub hg).aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable)
  refine h9 hq.pos j5
   ((hDi.div_const c).mono' ((j5.norm.aemeasurable.pow_const q₁).aestronglyMeasurable) ?_)
  filter_upwards[xo,xi] with x j3 hd
  simp only[ak (r9 x),ak (o (r9 x) _)];exact j3
 have hBm:MemLp B (ofReal q₂) μ:=by
  have j5:gl B μ:=((hf.aestronglyMeasurable.norm.add hg.aestronglyMeasurable.norm).aemeasurable.pow_const _).aestronglyMeasurable;refine h9 hq.symm.pos j5 (tD.congr (ac _ (fun x=>?_)))
  simp[Real.norm_of_nonneg (qt x),xm x]
 have Fg:∀ x,‖f x-g x‖^p=‖A x‖*‖B x‖:=fun x=>by
  rw[ak (r9 x),ak (qt x)];by_cases h:f x=g x
  ·simp[A,h,Real.zero_rpow gV.ne']
  ·have kL:0<‖f x‖+‖g x‖:=aE (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (bT _ _)
   simp only[A,B]
   have uq:(‖f x‖+‖g x‖)^(p*(p-2)/2)*(‖f x‖+‖g x‖)^(p*(2-p)/2)=1:=by
    rw[← bP kL];have:p*(p-2)/2+p*(2-p)/2=0:=by ring
    rw[this,fW]
   calc
     ‖f x-g x‖^p=1*‖f x-g x‖^p:=(c7 _).symm
    _=((‖f x‖+‖g x‖)^(p*(p-2)/2)*(‖f x‖+‖g x‖)^(p*(2-p)/2))*
       ‖f x-g x‖^p:=by rw[uq]
    _=(‖f x‖+‖g x‖)^(p*(p-2)/2)*‖f x-g x‖^p *
       (‖f x‖+‖g x‖)^(p*(2-p)/2):=by ring
 calc
   ∫ x,‖f x-g x‖^p ∂μ=∫ x,‖A x‖*‖B x‖ ∂μ:=by simp_rw[Fg]
  _≤(∫ x,‖A x‖^q₁ ∂μ)^(1/q₁)*(∫ x,‖B x‖^q₂ ∂μ)^(1/q₂):=
    bG hq Gk hBm
  _≤(∫ x,D x/c ∂μ)^(p/2)*(∫ x,(‖f x‖+‖g x‖)^p ∂μ)^((2-p)/2):=by
    have h1q:1/q₁=p/2:=by simp[q₁]
    have h2q:1/q₂=(2-p)/2:=by simp[q₂]
    rw[h1q,h2q]
    refine bL ?_ ?_ (by positivity)
     (o (eT (xi.mono (fun _ h=>dx h hc.le))) _)
    ·refine an (ao (fun _=>o (l _) _))
      (dc (gD hq.pos Gk) (hDi.div_const c) ?_)
      (by positivity)
     filter_upwards[xo] with x j3
     simpa [ak (r9 x)] using j3
    ·refine a6 (dJ (fun z=>z^((2-p)/2)) (aq
      (ac _ (fun x=>by simp[Real.norm_of_nonneg (qt x),xm x]))))
  _=((∫ x,D x ∂μ)/c)^(p/2)*(∫ x,(‖f x‖+‖g x‖)^p ∂μ)^((2-p)/2):=by
    rw[integral_div c D]
lemma o3 {α:Type*} {m:ℕ} [f8 α] {μ:Measure α}
  {r:ℝ} (hr:1<r) [Fact (1≤ofReal r)]
  (vz:2≤r→∀ a b:f4 m,
   (2:ℝ)^(1-4*r)*‖a-b‖^r ≤
    (1/2)*((1/r)*‖a‖^r)+(1/2)*((1/r)*‖b‖^r) -
     (1/r)*‖(2⁻¹:ℝ)•(a+b)‖^r)
  (rO:r<2→∀ a b:f4 m,
   (1/32:ℝ)*(r-1)*(2:ℝ)^(r-2)*(‖a‖+‖b‖)^(r-2)*‖a-b‖^2 ≤
    (1/2)*((1/r)*‖a‖^r)+(1/2)*((1/r)*‖b‖^r) -
     (1/r)*‖(2⁻¹:ℝ)•(a+b)‖^r)
  (n4:∀ a b:f4 m,
   HasDerivAt (fun t:ℝ=>(1/r)*‖a+t•b‖^r)
    (inner ℝ (‖a‖^(r-2)•a) b) 0)
  (Λ:Lp (f4 m) (ofReal r) μ →L[ℝ] ℝ):
  ∃ h:α→f4 m,MemLp h (ofReal (r/(r-1))) μ∧∀ u:Lp (f4 m) (ofReal r) μ,Λ u=∫ x,inner ℝ (h x) (u x) ∂μ:=by
 have iO:0<r:=zero_lt_one.trans hr;set r':ℝ:=r/(r-1);have iI:r.HolderConjugate r':=h5 hr;have pp:0<r':=iI.symm.pos;let E:Lp (f4 m) (ofReal r) μ→ℝ:=fun u=>(1/r)*‖u‖^r - Λ u
 set gS:ℝ:=(2^(1/r)*‖Λ‖)^r'/r'
 have ok:∀ u,(1/(2*r))*‖u‖^r-gS≤E u:=by
  intro u
  have hy:=l3
   (a:=‖u‖/(2:ℝ)^(1/r)) (b:=(2:ℝ)^(1/r)*‖Λ‖)
   (by positivity) (by positivity) iI
  have yq:‖u‖/(2:ℝ)^(1/r)*((2:ℝ)^(1/r)*‖Λ‖)=‖Λ‖*‖u‖:=by
   field_simp[show(2:ℝ)^(1/r)≠0 by positivity]
  have vp:(‖u‖/(2:ℝ)^(1/r))^r/r=(1/(2*r))*‖u‖^r:=by
   rw[Real.div_rpow (l u) (by positivity),← af (by norm_num),bE iO.ne',ay]
   ring
  rw[yq,vp] at hy;have hΛ:Λ u≤‖Λ‖*‖u‖:=(cZ _).trans (Λ.le_opNorm u);have ii:(1/r)*‖u‖^r-(1/(2*r))*‖u‖^r=(1/(2*r))*‖u‖^r:=by ring
  change (1/(2*r))*‖u‖^r-((2:ℝ)^(1/r)*‖Λ‖)^r'/r'≤(1/r)*‖u‖^r - Λ u;linarith
 have sF:BddBelow (range E):=⟨-gS,by
  rintro _ ⟨u,rfl⟩
  have:0≤(1/(2*r))*‖u‖^r:=by positivity
  linarith[ok u]⟩
 set ι:ℝ:=sInf (range E);have pa:∀ u,ι≤E u:=fun u=>csInf_le sF ⟨u,rfl⟩
 have B4:ι≤0:=by
  simpa [E,aQ iO.ne'] using pa 0
 have tV:∀ k:ℕ,∃ u,E u<ι+1/((k:ℝ)+1):=fun k=>by
  obtain⟨_,⟨u,rfl⟩,hu⟩:=exists_lt_of_csInf_lt (range_nonempty E)
   (lt_add_of_pos_right ι (by positivity:0<1/((k:ℝ)+1)))
  exact⟨u,hu⟩
 choose gH ph using tV
 set R:ℝ:=2*r*(1+gS);have F9:0≤R:=by positivity
 have wD:∀ k,∫ x,‖gH k x‖^r ∂μ≤R:=by
  intro k;rw[← g9 iO]
  have h1:E (gH k)≤1:=by
   have:1/((k:ℝ)+1)≤1:=e7 (by linarith[b3 (α:=ℝ) k])
    (by positivity)
   linarith[ph k]
  have h2:=(ok (gH k)).trans h1
  have h3:‖gH k‖^r/(2*r)≤1+gS:=by
   rw[fV];linarith[show 1/(2*r)*‖gH k‖^r=‖gH k‖^r*(2*r)⁻¹ by ring]
  linarith[(dV (show 0<2*r by positivity)).mp h3]
 have qo:∀ j k:ℕ,
   ∫ x,((1/2)*((1/r)*‖gH j x‖^r)+(1/2)*((1/r)*‖gH k x‖^r) -
    (1/r)*‖(2⁻¹:ℝ)•(gH j x+gH k x)‖^r) ∂μ ≤
   (1/2)*(1/((j:ℝ)+1)+1/((k:ℝ)+1)):=by
  intro j k;set uO:Lp (f4 m) (ofReal r) μ:=(2⁻¹:ℝ)•(gH j+gH k)
  have rP:∀ᵐ x ∂μ,(uO:α→f4 m) x=(2⁻¹:ℝ)•(gH j x+gH k x):=by
   filter_upwards[es (2⁻¹:ℝ) (gH j+gH k),eM (gH j) (gH k)] with x h1 h2
   exact h1.trans (by simp only[fa,h2,Pi.add_apply])
  have wS:=gD iO (Lp.memLp (gH j));have Ci:=gD iO (Lp.memLp (gH k))
  have yu:Integrable (fun x=>‖(2⁻¹:ℝ)•(gH j x+gH k x)‖^r) μ :=
   (gD iO (Lp.memLp uO)).congr
    (rP.mono (fun x hx=>by change ‖(uO:α→f4 m) x‖^r=_;rw[hx]))
  have vF:
    ∫ x,((1/2)*((1/r)*‖gH j x‖^r)+(1/2)*((1/r)*‖gH k x‖^r) -
     (1/r)*‖(2⁻¹:ℝ)•(gH j x+gH k x)‖^r) ∂μ =
    (1/2)*E (gH j)+(1/2)*E (gH k)-E uO:=by
   have ia:(∫ x,(1/2)*((1/r)*‖gH j x‖^r) ∂μ)=(1/2)*((1/r)*‖gH j‖^r):=by
    rw[al,al,g9 iO]
   have ib:(∫ x,(1/2)*((1/r)*‖gH k x‖^r) ∂μ)=(1/2)*((1/r)*‖gH k‖^r):=by
    rw[al,al,g9 iO]
   have ic:(∫ x,(1/r)*‖(2⁻¹:ℝ)•(gH j x+gH k x)‖^r ∂μ)=(1/r)*‖uO‖^r:=by
    rw[al,g9 iO uO];congr 1
    exact(aq (rP.mono (fun x hx=>by
     change ‖(uO:α→f4 m) x‖^r=_;rw[hx]))).symm
   have zQ:=aJ
    (((wS.const_mul (1/r)).const_mul (1/2)).add ((Ci.const_mul (1/r)).const_mul (1/2)))
    (yu.const_mul (1/r))
   have zU:=aP ((wS.const_mul (1/r)).const_mul (1/2))
    ((Ci.const_mul (1/r)).const_mul (1/2))
   dsimp only[Pi.sub_apply,Pi.add_apply] at zQ zU;rw[zQ,zU,ia,ib,ic]
   have CT:Λ uO=(1/2)*Λ (gH j)+(1/2)*Λ (gH k):=by
    simp only[uO,map_smul,map_add,bd];ring
   dsimp only[E];rw[CT];ring
  rw[vF];linarith[ph j,ph k,pa uO]
 have vX:CauchySeq gH:=by
  rw[Metric.cauchySeq_iff];intro ε iH
  have qY:∀ j k,‖gH j-gH k‖^r=∫ x,‖gH j x-gH k x‖^r ∂μ:=by
   intro j k;rw[g9 iO];exact aq (by filter_upwards[bW (gH j) (gH k)] with x hx;rw[hx];rfl)
  have oX:∀ j k,Integrable (fun x =>
    (1/2)*((1/r)*‖gH j x‖^r)+(1/2)*((1/r)*‖gH k x‖^r) -
     (1/r)*‖(2⁻¹:ℝ)•(gH j x+gH k x)‖^r) μ:=by
   intro j k;have wS:=gD iO (Lp.memLp (gH j));have Ci:=gD iO (Lp.memLp (gH k))
   have yu:=gD iO
    (((Lp.memLp (gH j)).add (Lp.memLp (gH k))).const_smul (2⁻¹:ℝ))
   exact(((wS.const_mul _).const_mul _).add ((Ci.const_mul _).const_mul _)).sub
    (yu.const_mul _)
  have rh:∃ K:ℕ,∀ j ≥ K,∀ k ≥ K,∫ x,‖gH j x-gH k x‖^r ∂μ<ε^r:=by
   by_cases tK:2≤r
   ·set δ:ℝ:=(2:ℝ)^(1-4*r)*ε^r
    have gG:0<δ:=by positivity
    obtain⟨K,hK⟩:=c6 (1/δ);refine⟨K,fun j hj k hk=>?_⟩
    have h1:(1/2)*(1/((j:ℝ)+1)+1/((k:ℝ)+1))<δ:=by
     have hKj:1/((j:ℝ)+1)<δ:=by
      rw[a9 (by positivity)]
      have:1<(K:ℝ)*δ:=(a9 gG).mp hK;have hjk:(K:ℝ)≤(j:ℝ)+1:=by exact_mod_cast bV hj (ct j)
      nlinarith
     have EY:1/((k:ℝ)+1)<δ:=by
      rw[a9 (by positivity)]
      have:1<(K:ℝ)*δ:=(a9 gG).mp hK;have zD:(K:ℝ)≤(k:ℝ)+1:=by exact_mod_cast bV hk (ct k)
      nlinarith
     linarith
    have h2:(2:ℝ)^(1-4*r)*∫ x,‖gH j x-gH k x‖^r ∂μ≤(1/2)*(1/((j:ℝ)+1)+1/((k:ℝ)+1)):=by
     rw[← al]
     exact(aR
      ((gD iO ((Lp.memLp (gH j)).sub (Lp.memLp (gH k)))).const_mul _)
      (oX j k) (fun x=>vz tK _ _)).trans (qo j k)
    have j1:=bB h2 h1;exact eQ j1 (by positivity:(0:ℝ)≤(2:ℝ)^(1-4*r))
   ·push Not at tK
    set c:ℝ:=(1/32:ℝ)*(r-1)*(2:ℝ)^(r-2);have hc:0<c:=by positivity
    set S:ℝ:=(2:ℝ)^r*(R+1);have hS:0<S:=by positivity
    set δ:ℝ:=c*((ε^r/2)/S^((2-r)/2))^(2/r);have gG:0<δ:=by positivity
    obtain⟨K,hK⟩:=c6 (1/δ);refine⟨K,fun j hj k hk=>?_⟩
    have h1:(1/2)*(1/((j:ℝ)+1)+1/((k:ℝ)+1))<δ:=by
     have hKj:1/((j:ℝ)+1)<δ:=by
      rw[a9 (by positivity)]
      have:1<(K:ℝ)*δ:=(a9 gG).mp hK;have hjk:(K:ℝ)≤(j:ℝ)+1:=by exact_mod_cast bV hj (ct j)
      nlinarith
     have EY:1/((k:ℝ)+1)<δ:=by
      rw[a9 (by positivity)]
      have:1<(K:ℝ)*δ:=(a9 gG).mp hK;have zD:(K:ℝ)≤(k:ℝ)+1:=by exact_mod_cast bV hk (ct k)
      nlinarith
     linarith
    have pn:∫ x,(‖gH j x‖+‖gH k x‖)^r ∂μ≤S:=by
     have AE:∀ x,(‖gH j x‖+‖gH k x‖)^r≤(2:ℝ)^(r-1)*(‖gH j x‖^r+‖gH k x‖^r):=fun x=>by
      have:=b8 ⟨‖gH j x‖,l _⟩
       ⟨‖gH k x‖,l _⟩ hr.le
      exact_mod_cast this
     have rR:=gD iO (Lp.memLp (gH j));have sQ:=gD iO (Lp.memLp (gH k))
     have his:Integrable (fun x=>(‖gH j x‖+‖gH k x‖)^r) μ :=
      ((rR.add sQ).const_mul _).mono'
       ((((Lp.memLp (gH j)).aestronglyMeasurable.norm.add
        (Lp.memLp (gH k)).aestronglyMeasurable.norm).aemeasurable.pow_const r).aestronglyMeasurable)
       (ac _ (fun x=>by
        rw[ak (o (by positivity) _)]
        exact AE x))
     calc
       ∫ x,(‖gH j x‖+‖gH k x‖)^r ∂μ≤∫ x,(2:ℝ)^(r-1)*(‖gH j x‖^r+‖gH k x‖^r) ∂μ:=aR his ((rR.add sQ).const_mul _) AE
      _=(2:ℝ)^(r-1)*((∫ x,‖gH j x‖^r ∂μ)+∫ x,‖gH k x‖^r ∂μ):=by
        rw[al,aP rR sQ]
      _≤(2:ℝ)^(r-1)*(2*R):=
        O (by linarith[wD j,wD k]) (by positivity)
      _=(2:ℝ)^r*R:=by
        rw[← cx,← bc (by norm_num:(2:ℝ)≠0)]
        congr 1;congr 1;ring
      _≤S:=O (by linarith) (by positivity)
    have qQ:=jg hr tK (Lp.memLp (gH j)) (Lp.memLp (gH k)) hc
     (oX j k) (ac _ (fun x=>rO tK _ _))
    have E8:(∫ x,((1/2)*((1/r)*‖gH j x‖^r)+(1/2)*((1/r)*‖gH k x‖^r) -
      (1/r)*‖(2⁻¹:ℝ)•(gH j x+gH k x)‖^r) ∂μ)/c<δ/c :=
     div_lt_div_of_pos_right (bB (qo j k) h1) hc
    have E7:0≤(∫ x,((1/2)*((1/r)*‖gH j x‖^r)+(1/2)*((1/r)*‖gH k x‖^r) -
      (1/r)*‖(2⁻¹:ℝ)•(gH j x+gH k x)‖^r) ∂μ)/c :=
     dx (ao (fun x=>bV (by
      by_cases h:gH j x=gH k x
      ·simp[h]
      ·have:0<‖gH j x‖+‖gH k x‖:=aE (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (bT _ _)
       positivity) (rO tK _ _))) hc.le
    calc
      ∫ x,‖gH j x-gH k x‖^r ∂μ≤(δ/c)^(r/2)*S^((2-r)/2):=by
       refine qQ.trans (bL (an E7 E8.le (by positivity))
        (an (ao (fun _=>o (by positivity) _))
         pn (by linarith))
        (o (ao (fun _=>o (by positivity) _)) _)
        (by positivity))
     _=ε^r/2:=by
       simp only[δ,mul_div_cancel_left₀ _ hc.ne'];rw[← af (by positivity),show(2/r)*(r/2)=1 by field_simp[iO.ne'],ay,c3 _ (by positivity)]
     _<ε^r:=d8 (by positivity)
  obtain⟨K,hK⟩:=rh;refine⟨K,fun j hj k hk=>?_⟩
  rw[bA];by_contra pz
  have h1:ε^r≤‖gH j-gH k‖^r:=an iH.le (le_of_not_gt pz) iO.le;linarith[qY j k,hK j hj k hk]
 obtain⟨hT,Am⟩:=ca vX;have hEc:Continuous E:=(continuous_const.mul (continuous_norm.rpow_const (fun _=>Or.inr iO.le))).sub Λ.continuous
 have zf:E hT=ι:=by
  have wF:Tendsto (fun k=>E (gH k)) atTop (nhds (E hT)):=hEc.continuousAt.tendsto.comp Am
  have Au:Tendsto (fun k=>E (gH k)) atTop (nhds ι):=
   tendsto_of_tendsto_of_tendsto_of_le_of_le bw
    (by
      have h0:Tendsto (fun k:ℕ=>ι+1/((k:ℝ)+1)) atTop (nhds (ι+0)):=tendsto_const_nhds.add (bX (𝕜:=ℝ))
      simpa using h0)
    (fun k=>pa (gH k)) (fun k=>(ph k).le)
  exact b7 wF Au
 let h:α→f4 m:=fun x=>‖hT x‖^(r-2)•hT x
 have hhm:MemLp h (ofReal r') μ:=by
  have j5:gl h μ:=by
   have yI:Measurable (fun v:f4 m=>‖v‖^(r-2)•v):=(measurable_norm.pow_const (r-2)).smul measurable_id
   exact(yI.comp_aemeasurable (Lp.memLp hT).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine h9 pp j5
   ((gD iO (Lp.memLp hT)).congr (ac _ (fun x=>?_)))
  by_cases hx:hT x=0
  ·simp[h,hx,Real.zero_rpow iO.ne',Real.zero_rpow pp.ne']
  ·have hn:0<‖hT x‖:=norm_pos_iff.mpr hx
   simp only[h,a4,Y,bg (be hn _)];rw[← bc hn.ne',← af hn.le];congr 1;simp only[r'];have:r-2+1=r-1:=by ring
   rw[this,bb _ (by linarith)]
 refine⟨h,hhm,fun v=>?_⟩
 have uc:HasDerivAt (fun t:ℝ=>E (hT+t•v))
   ((∫ x,inner ℝ (h x) (v x) ∂μ) - Λ v) 0:=by
  have yh:HasDerivAt (fun t:ℝ=>(1/r)*‖hT+t•v‖^r)
    (∫ x,inner ℝ (h x) (v x) ∂μ) 0:=by
   rw[dL]
   have sn:∀ᶠ t:ℝ in nhdsWithin 0 {(0:ℝ)}ᶜ,
     t⁻¹•((1/r)*‖hT+t•v‖^r-(1/r)*‖hT‖^r)=∫ x,((1/r)*‖hT x+t•v x‖^r-(1/r)*‖hT x‖^r)/t ∂μ:=by
    filter_upwards[self_mem_nhdsWithin] with t (ht:t≠0)
    rw[g9 iO (hT+t•v),g9 iO hT];set xv:Lp (f4 m) (ofReal r) μ:=hT+t•v
    have j5:∀ᵐ x ∂μ,(xv:α→f4 m) x=hT x+t•v x:=by
     filter_upwards[eM hT (t•v),es t v] with x h1 h2
     exact h1.trans (by simp only[Pi.add_apply,h2,fa])
    have rR:Integrable (fun x=>‖hT x+t•v x‖^r) μ :=
     (gD iO (Lp.memLp xv)).congr
      (j5.mono (fun x hx=>by change ‖(xv:α→f4 m) x‖^r=_;rw[hx]))
    have sQ:=gD iO (Lp.memLp hT);have heq1:(∫ x,‖(xv:α→f4 m) x‖^r ∂μ)=∫ x,‖hT x+t•v x‖^r ∂μ:=aq (j5.mono (fun x hx=>by change ‖(xv:α→f4 m) x‖^r=_;rw[hx]))
    have DA:(1/r)*(∫ x,‖(xv:α→f4 m) x‖^r ∂μ) -
      (1/r)*(∫ x,‖hT x‖^r ∂μ)=
      ∫ x,((1/r)*‖hT x+t•v x‖^r-(1/r)*‖hT x‖^r) ∂μ:=by
     rw[heq1,aJ (rR.const_mul _) (sQ.const_mul _),al,al]
    have Ef:(∫ x,((1/r)*‖hT x+t•v x‖^r-(1/r)*‖hT x‖^r)/t ∂μ)=(∫ x,((1/r)*‖hT x+t•v x‖^r-(1/r)*‖hT x‖^r) ∂μ)/t:=integral_div t _;rw[Ef,← DA];simp only[xv,bd,e3]
   refine Tendsto.congr' (sn.mono (fun t h=>by simpa [slope_def_field] using h.symm)) ?_
   let bound:α→ℝ:=fun x=>(‖hT x‖+‖v x‖)^(r-1)*‖v x‖
   have me:Integrable bound μ:=by
    have tC:MemLp (fun x=>‖hT x‖+‖v x‖) (ofReal r) μ:=(Lp.memLp hT).norm.add (Lp.memLp v).norm
    have tR:MemLp (fun x=>(‖hT x‖+‖v x‖)^(r-1)) (ofReal r') μ:=by
     refine h9 pp
      ((tC.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable)
      ((gD iO tC).congr (ac _ (fun x=>?_)))
     have ku:0≤‖hT x‖+‖v x‖:=by positivity
     dsimp only;rw[ak ku,ak (o ku _),
      ← af ku,show(r-1)*r'=r by
       simp only[r'];field_simp[show r-1≠0 by linarith]]
    have h1:=(gD pp tR).div_const r';have h2:=(gD iO (Lp.memLp v)).div_const r
    exact(h1.add h2).mono'
     (tR.aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable.norm)
     (ac _ (fun x=>by
      have ku:0≤(‖hT x‖+‖v x‖)^(r-1):=o (by positivity) _
      rw[ak (aF ku (l _))];have hnr:‖(‖hT x‖+‖v x‖)^(r-1)‖=(‖hT x‖+‖v x‖)^(r-1):=ak ku;have hy:=l3 ku (l (v x)) iI.symm;exact hy.trans (a6 (by change _=‖(‖hT x‖+‖v x‖)^(r-1)‖^r'/r'+‖v x‖^r/r;rw[hnr]))))
   refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ me ?_
   ·refine Eventually.of_forall (fun t=>?_)
    have h1:=gD iO
     ((Lp.memLp hT).add ((Lp.memLp v).const_smul t))
    have h2:=gD iO (Lp.memLp hT);exact(((h1.const_mul _).sub (h2.const_mul _)).div_const t).aestronglyMeasurable
   ·have Bp:Metric.ball (0:ℝ) 1∈nhdsWithin (0:ℝ) {(0:ℝ)}ᶜ:=nhdsWithin_le_nhds (b1 0 aU)
    filter_upwards[self_mem_nhdsWithin,Bp] with t (ht:t≠0) htb
    have wF:|t|≤1:=(by simpa [bp] using htb:|t| < 1).le
    refine ac _ (fun x=>?_)
    let ϕ:ℝ→ℝ:=fun s=>(1/r)*‖hT x+s•v x‖^r
    have hϕd:∀ s,HasDerivAt ϕ
      (inner ℝ (‖hT x+s•v x‖^(r-2)•(hT x+s•v x)) (v x)) s:=by
     intro s;have h0:=n4 (hT x+s•v x) (v x)
     have uo:HasDerivAt (fun τ=>ϕ (s+τ))
       (inner ℝ (‖hT x+s•v x‖^(r-2)•(hT x+s•v x)) (v x)) 0:=by
      simpa [ϕ,fQ,e6] using h0
     have ii:HasDerivAt (fun τ:ℝ=>τ - s) 1 s:=by simpa using (ce s).sub_const s
     have h1:HasDerivAt (fun τ:ℝ=>ϕ (s+(τ - s)))
       (inner ℝ (‖hT x+s•v x‖^(r-2)•(hT x+s•v x)) (v x)) s :=
      (HasDerivAt.comp_of_eq s uo ii (dl s).symm).congr_deriv (d6 _)
     exact h1.congr_of_eventuallyEq (Eventually.of_forall fun τ=>by dsimp;ring_nf)
    have qf:∀ s:ℝ,|s|≤1 →
      |inner ℝ (‖hT x+s•v x‖^(r-2)•(hT x+s•v x)) (v x)|≤bound x:=by
     intro s hs;refine(aO _ _).trans (aa ?_ (l _))
     by_cases hz:hT x+s•v x=0
     ·simp[hz];exact o (by positivity) _
     ·have hn:0<‖hT x+s•v x‖:=norm_pos_iff.mpr hz
      rw[a4,Y,bg (be hn _),← bc hn.ne',show r-2+1=r-1 by ring]
      refine an hn.le ?_ (by linarith)
      calc
       ‖hT x+s•v x‖≤‖hT x‖+‖s•v x‖:=eW _ _
       _=‖hT x‖+|s| * ‖v x‖:=by rw[a4,Y]
       _≤‖hT x‖+1*‖v x‖:=
         cl (aa hs (l _)) _
       _=‖hT x‖+‖v x‖:=by ring
    have DF:∃ c:ℝ,|c|≤1∧(ϕ t - ϕ 0)/t=inner ℝ (‖hT x+c•v x‖^(r-2)•(hT x+c•v x)) (v x):=by
     rcases fU ht with vx | kn
     ·obtain⟨c,hc,hceq⟩:=cQ ϕ _ vx
       (fun s _=>(hϕd s).continuousAt.continuousWithinAt) (fun s _=>hϕd s)
      refine⟨c,by rw[dE hc.2];linarith[hc.1,dE vx],?_⟩
      rw[hceq];field_simp[ht];ring
     ·obtain⟨c,hc,hceq⟩:=cQ ϕ _ kn
       (fun s _=>(hϕd s).continuousAt.continuousWithinAt) (fun s _=>hϕd s)
      refine⟨c,by rw[bg hc.1];linarith[hc.2,bg kn],by simpa [slope_def_field] using hceq.symm⟩
    rcases DF with⟨c,nw,hceq⟩;have FZ:((1/r)*‖hT x+t•v x‖^r-(1/r)*‖hT x‖^r)/t=(ϕ t - ϕ 0)/t:=by simp[ϕ]
    change ‖(r⁻¹*‖hT x+t•v x‖^r-r⁻¹*‖hT x‖^r)/t‖≤bound x;simp only[dp] at FZ;rw[FZ];rw[hceq,Y];exact qf c nw
   ·refine ac _ (fun x=>?_)
    have h0:=(hasDerivAt_iff_tendsto_slope_zero.mp (n4 (hT x) (v x)));simpa [h,bd,e3] using h0
  have z8:HasDerivAt (fun t:ℝ=>Λ (hT+t•v)) (Λ v) 0:=by
   have yI:(fun t:ℝ=>Λ (hT+t•v))=fun t=>Λ hT+t*Λ v:=by
    ext t;simp[map_add,map_smul]
   rw[yI];simpa using ((dU (0:ℝ)).mul_const (Λ v)).const_add (Λ hT)
  exact yh.sub z8
 have mZ:IsLocalMin (fun t:ℝ=>E (hT+t•v)) 0:=Eventually.of_forall (fun t=>by simpa [zf] using pa (hT+t•v))
 linarith[mZ.hasDerivAt_eq_zero uc]
lemma lT {α:Type*} {m:ℕ} [f8 α] {μ:Measure α}
  {r:ℝ} (hr:1<r) [Fact (1≤ofReal r)]
  [Fact (1≤ofReal (r/(r-1)))]
  [gh (Lp (f4 m) (ofReal (r/(r-1))) μ)]
  (ss:∀ Λ:Lp (f4 m) (ofReal (r/(r-1))) μ →L[ℝ] ℝ,
   ∃ h:α→f4 m,MemLp h (ofReal r) μ ∧
    ∀ g:Lp (f4 m) (ofReal (r/(r-1))) μ,Λ g=∫ x,inner ℝ (h x) (g x) ∂μ)
  (tJ:∀ Λ:Lp (f4 m) (ofReal r) μ →L[ℝ] ℝ,
   ∃ h:α→f4 m,MemLp h (ofReal (r/(r-1))) μ ∧
    ∀ u:Lp (f4 m) (ofReal r) μ,Λ u=∫ x,inner ℝ (h x) (u x) ∂μ)
  {C:ℝ} (hC:0≤C) {f:ℕ→α→f4 m}
  (md:∀ k,MemLp (f k) (ofReal r) μ)
  (hfb:∀ k,(eLpNorm (f k) (ofReal r) μ).toReal≤C):
  ∃ (φ:ℕ→ℕ) (iT:α→f4 m) (ls:MemLp iT (ofReal r) μ),go φ∧(eLpNorm iT (ofReal r) μ).toReal≤C ∧
   (∀ g:α→f4 m,MemLp g (ofReal (r/(r-1))) μ →
    Tendsto (fun k=>∫ x,inner ℝ (f (φ k) x) (g x) ∂μ) atTop
     (nhds (∫ x,inner ℝ (iT x) (g x) ∂μ)))∧
   (∀ T:Lp (f4 m) (ofReal r) μ →L[ℝ] ℝ,
    Tendsto (fun k=>T ((md (φ k)).toLp (f (φ k)))) atTop
     (nhds (T (ls.toLp iT)))):=by
 have iO:0<r:=zero_lt_one.trans hr;set r':ℝ:=r/(r-1);have iI:r.HolderConjugate r':=h5 hr;have pp:0<r':=iI.symm.pos;let pair:ℕ→Lp (f4 m) (ofReal r') μ→ℝ:=fun k g=>∫ x,inner ℝ (f k x) (g x) ∂μ
 have n5:∀ k g,|pair k g|≤C*‖g‖:=fun k g=>by
  rw[b9]
  exact(hJ iI (md k) (Lp.memLp g)).2.trans
   (aa (hfb k) ah)
 have oP:∀ k kN kM,|pair k kN-pair k kM|≤C*‖kN-kM‖:=fun k kN kM=>by
  have ii:pair k kN-pair k kM=pair k (kN-kM):=by
   simp only[pair]
   rw[← aJ (hJ iI (md k) (Lp.memLp kN)).1
    (hJ iI (md k) (Lp.memLp kM)).1]
   refine aq ?_
   filter_upwards[bW kN kM] with x hx
   rw[hx,Pi.sub_apply,cV]
  rw[ii];exact n5 k (kN-kM)
 obtain⟨gd,sz⟩:=TopologicalSpace.exists_dense_seq
  (Lp (f4 m) (ofReal r') μ)
 have vo:∀ (j:ℕ) (ψ:ℕ→ℕ),go ψ →
   ∃ (χ:ℕ→ℕ) (ℓ:ℝ),go χ∧Tendsto (fun k=>pair (ψ (χ k)) (gd j)) atTop (nhds ℓ):=by
  intro j ψ _;set B:ℝ:=C*‖gd j‖;have yo:∀ k,pair (ψ k) (gd j)∈Icc (-B) B:=fun k=>abs_le.mp (n5 (ψ k) (gd j))
  obtain⟨ℓ,_,χ,hχ,pv⟩:=isCompact_Icc.tendsto_subseq yo;exact⟨χ,ℓ,hχ,pv⟩
 choose pR ℓ_of mv ru using vo
 let Ψ:ℕ→{ψ:ℕ→ℕ // go ψ}:=fun j =>
  Nat.rec ⟨pR 0 id er,mv 0 id er⟩
   (fun m prev=>⟨prev.1 ∘ pR (m+1) prev.1 prev.2,prev.2.comp (mv (m+1) prev.1 prev.2)⟩) j
 have s9:∀ j,∃ ℓ:ℝ,Tendsto (fun k=>pair ((Ψ j).1 k) (gd j)) atTop (nhds ℓ):=by
  rintro (_ | m)
  ·exact⟨ℓ_of 0 id er,ru 0 id er⟩
  ·exact⟨ℓ_of (m+1) (Ψ m).1 (Ψ m).2,ru (m+1) (Ψ m).1 (Ψ m).2⟩
 have u8:∀ j n,j≤n→∃ σ:ℕ→ℕ,go σ∧(Ψ n).1=(Ψ j).1 ∘ σ:=by
  intro j n hjn
  induction hjn with
  | refl=>exact⟨id,er,rfl⟩
  | @step n _ ih =>
    rcases ih with⟨σ,zx,heq⟩;refine⟨σ ∘ pR (n+1) (Ψ n).1 (Ψ n).2,zx.comp (mv (n+1) (Ψ n).1 (Ψ n).2),?_⟩
    exact funext (fun k=>congr_fun heq (pR (n+1) (Ψ n).1 (Ψ n).2 k))
 let φ:ℕ→ℕ:=fun k=>(Ψ k).1 k
 have sZ:go φ:=by
  refine strictMono_nat_of_lt_succ (fun k=>?_)
  change (Ψ k).1 k<(Ψ k).1 (pR (k+1) (Ψ k).1 (Ψ k).2 (k+1))
  exact(Ψ k).2 (aE (fx k)
   ((mv (k+1) (Ψ k).1 (Ψ k).2).id_le (k+1)))
 have xy:∀ j,∃ ℓ:ℝ,Tendsto (fun k=>pair (φ k) (gd j)) atTop (nhds ℓ):=by
  intro j;obtain⟨ℓ,hℓ⟩:=s9 j;refine⟨ℓ,Metric.tendsto_atTop.mpr (fun ε iH=>?_)⟩
  obtain⟨N,hN⟩:=Metric.tendsto_atTop.mp hℓ ε iH;refine⟨max j N,fun k hk=>?_⟩
  obtain⟨σ,zx,heq⟩:=u8 j k ((a3 _ _).trans hk);have hfk:φ k=(Ψ j).1 (σ k):=congr_fun heq k;rw[hfk];exact hN (σ k) (((bQ _ _).trans hk).trans (zx.id_le k))
 have uX:∀ g:Lp (f4 m) (ofReal r') μ,∃ ℓ:ℝ,Tendsto (fun k=>pair (φ k) g) atTop (nhds ℓ):=by
  intro g;refine ca (Metric.cauchySeq_iff.mpr (fun ε iH=>?_))
  obtain⟨j,hj⟩:=Metric.denseRange_iff.mp sz g (ε/(3*(C+1))) (by positivity)
  obtain⟨ℓ,hℓ⟩:=xy j;obtain⟨N,hN⟩:=Metric.cauchySeq_iff.mp hℓ.cauchySeq (ε/3) (by positivity)
  refine⟨N,fun a ha b hb=>?_⟩
  have F2:|pair (φ a) g-pair (φ a) (gd j)|≤ε/3:=by
   calc
     |pair (φ a) g-pair (φ a) (gd j)|≤C*‖g-gd j‖:=oP (φ a) g (gd j)
    _≤(C+1)*(ε/(3*(C+1))):=
      bL (by linarith) (by simpa [bA] using hj.le)
       (l _) (by positivity)
    _=ε/3:=by field_simp[show C+1≠0 by positivity]
  have xa:|pair (φ b) g-pair (φ b) (gd j)|≤ε/3:=by
   calc
     |pair (φ b) g-pair (φ b) (gd j)|≤C*‖g-gd j‖:=oP (φ b) g (gd j)
    _≤(C+1)*(ε/(3*(C+1))):=
      bL (by linarith) (by simpa [bA] using hj.le)
       (l _) (by positivity)
    _=ε/3:=by field_simp[show C+1≠0 by positivity]
  have sw:|pair (φ a) (gd j)-pair (φ b) (gd j)| < ε/3:=by
   simpa [bp] using hN a ha b hb
  rw[bp]
  have Ar:|pair (φ a) g-pair (φ b) g| ≤
    |pair (φ a) g-pair (φ a) (gd j)|+|pair (φ a) (gd j)-pair (φ b) (gd j)| +
     |pair (φ b) g-pair (φ b) (gd j)|:=by
   have:pair (φ a) g-pair (φ b) g =
     (pair (φ a) g-pair (φ a) (gd j))+(pair (φ a) (gd j)-pair (φ b) (gd j))+-(pair (φ b) g-pair (φ b) (gd j)):=by ring
   rw[this];exact(ee _ _).trans (by rw[ek];linarith[ee (pair (φ a) g-pair (φ a) (gd j)) (pair (φ a) (gd j)-pair (φ b) (gd j))])
  linarith
 choose L hL using uX
 let y6:LinearMap (RingHom.id ℝ) (Lp (f4 m) (ofReal r') μ) ℝ :=
  {
   toFun:=L
   map_add':=fun kN kM=>b7 (hL (kN+kM)) (by
    refine((hL kN).add (hL kM)).congr (fun k=>?_)
    simp only[pair]
    rw[← aP (hJ iI (md (φ k)) (Lp.memLp kN)).1
     (hJ iI (md (φ k)) (Lp.memLp kM)).1]
    refine aq ?_
    filter_upwards[eM kN kM] with x hx
    rw[hx,Pi.add_apply,cW])
   map_smul':=fun c g=>b7 (hL (c•g)) (by
    refine((hL g).const_mul c).congr (fun k=>?_)
    simp only[pair,← al];refine aq ?_
    filter_upwards[es c g] with x hx
    rw[hx,fa,aB])}
 let Λ:Lp (f4 m) (ofReal r') μ →L[ℝ] ℝ :=
  y6.mkContinuous C (fun g=>by
   change |L g|≤C*‖g‖
   exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hL g))
    (Eventually.of_forall (fun k=>n5 (φ k) g)))
 obtain⟨iT,ls,ue⟩:=ss Λ
 have tn:∀ g:α→f4 m,MemLp g (ofReal r') μ →
   Tendsto (fun k=>∫ x,inner ℝ (f (φ k) x) (g x) ∂μ) atTop
    (nhds (∫ x,inner ℝ (iT x) (g x) ∂μ)):=by
  intro g kU;have h1:=hL (kU.toLp g);have h2:Λ (kU.toLp g)=L (kU.toLp g):=rfl;rw[← h2,ue (kU.toLp g)] at h1;have ul:∀ k,pair (φ k) (kU.toLp g)=∫ x,inner ℝ (f (φ k) x) (g x) ∂μ:=fun k=>aq (by filter_upwards[kU.coeFn_toLp] with x hx;rw[hx])
  have um:∫ x,inner ℝ (iT x) ((kU.toLp g) x) ∂μ=∫ x,inner ℝ (iT x) (g x) ∂μ:=aq (by filter_upwards[kU.coeFn_toLp] with x hx;rw[hx])
  simp_rw[ul] at h1;rwa[um] at h1
 have n7:(eLpNorm iT (ofReal r) μ).toReal≤C:=by
  by_cases h0:(eLpNorm iT (ofReal r) μ).toReal=0
  ·linarith
  ·have kn:0<(eLpNorm iT (ofReal r) μ).toReal:=dA ah (Ne.symm h0)
   let nb:α→f4 m:=fun x=>‖iT x‖^(r-2)•iT x
   have qi:∀ x,‖nb x‖^r'=‖iT x‖^r:=fun x=>by
    by_cases hx:iT x=0
    ·simp[nb,hx,Real.zero_rpow iO.ne',Real.zero_rpow pp.ne']
    ·have hn:0<‖iT x‖:=norm_pos_iff.mpr hx
     simp only[nb,a4,Y,bg (be hn _)]
     rw[← bc hn.ne',← af hn.le,
      show(r-2+1)*r'=r by
       simp only[r'];rw[show r-2+1=r-1 by ring,bb _ (by linarith)]]
   have q7:MemLp nb (ofReal r') μ :=
    h9 pp
     ((((measurable_norm.pow_const (r-2)).smul measurable_id).comp_aemeasurable
      ls.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
     ((gD iO ls).congr (ac _ (fun x=>(qi x).symm)))
   have vI:∫ x,inner ℝ (iT x) (nb x) ∂μ=(eLpNorm iT (ofReal r) μ).toReal^r:=by
    rw[ir iO ls];refine aq (ac _ (fun x=>?_))
    by_cases hx:iT x=0
    ·simp[nb,hx,Real.zero_rpow iO.ne']
    ·have hn:0<‖iT x‖:=norm_pos_iff.mpr hx
     simp only[nb,aB,aT];rw[← aK,← bP hn];congr 1;ring
   have j3:∫ x,inner ℝ (iT x) (nb x) ∂μ≤C*(eLpNorm nb (ofReal r') μ).toReal :=
    le_of_tendsto (tn nb q7) (Eventually.of_forall (fun k =>
     (cZ _).trans ((hJ iI (md (φ k)) q7).2.trans
      (aa (hfb (φ k)) ah))))
   have q8:(eLpNorm nb (ofReal r') μ).toReal=(eLpNorm iT (ofReal r) μ).toReal^(r-1):=by
    have h1:=ir pp q7;simp_rw[qi] at h1
    rw[← ir iO ls] at h1
    calc
      (eLpNorm nb (ofReal r') μ).toReal=((eLpNorm nb (ofReal r') μ).toReal^r')^(1/r'):=by
       rw[← af ah,aw pp.ne',ay]
     _=((eLpNorm iT (ofReal r) μ).toReal^r)^(1/r'):=by rw[h1]
     _=(eLpNorm iT (ofReal r) μ).toReal^(r-1):=by
       rw[← af kn.le];congr 1
       simp only[r'];field_simp[iO.ne',show r-1≠0 by linarith]
   rw[vI,q8] at j3
   have jB:(eLpNorm iT (ofReal r) μ).toReal^r =
     (eLpNorm iT (ofReal r) μ).toReal*(eLpNorm iT (ofReal r) μ).toReal^(r-1):=by
    rw[cj,← bc kn.ne'];congr 1;ring
   rw[jB] at j3;exact le_of_mul_le_mul_right j3 (by positivity)
 refine⟨φ,iT,ls,sZ,n7,tn,fun T=>?_⟩
 obtain⟨gT,hgTm,BA⟩:=tJ T;have h1:=tn gT hgTm
 have AV:∀ k,T ((md (φ k)).toLp (f (φ k)))=∫ x,inner ℝ (f (φ k) x) (gT x) ∂μ:=fun k=>by
  rw[BA];refine aq ?_
  filter_upwards[(md (φ k)).coeFn_toLp] with x hx
  rw[hx,bH]
 have BZ:T (ls.toLp iT)=∫ x,inner ℝ (iT x) (gT x) ∂μ:=by
  rw[BA];refine aq ?_
  filter_upwards[ls.coeFn_toLp] with x hx
  rw[hx,bH]
 simp_rw[AV];rw[BZ];exact h1
end P4A
namespace P3B
lemma kO {α:Type*} {n:ℕ} [f8 α] {μ:Measure α}
  {f g:α→f4 n} (hf:gl f μ)
  (hg:gl g μ):gl (fun x=>inner ℝ (f x) (g x)) μ :=
 (@dd ℝ (f4 n) _ _ _).comp_aestronglyMeasurable (hf.prodMk hg)
lemma ks {α:Type*} {n:ℕ} [f8 α] {μ:Measure α}
  {fg:α→f4 n × f4 n} (h:gl fg μ):
  gl (fun x=>inner ℝ (fg x).1 (fg x).2) μ :=
 (@dd ℝ (f4 n) _ _ _).comp_aestronglyMeasurable h
def ka {δ:ℝ} (gG:0<δ):gg (0:ℝ):=⟨δ/2,δ,b5 gG,d8 gG⟩
def gQ {δ:ℝ} (gG:0<δ):ℝ→ℝ:=(ka gG).normed volume
lemma gJ {δ:ℝ} (gG:0<δ):ContDiff ℝ e (gQ gG):=(ka gG).contDiff_normed
lemma k4 {δ:ℝ} (gG:0<δ) {s:ℝ} (hs:δ≤|s|):gQ gG s=0:=by
 by_contra mE
 have hm:s∈Metric.ball (0:ℝ) δ:=by
  have vm:Function.support (gQ gG)=Metric.ball 0 δ:=(ka gG).support_normed_eq;rw[← vm];exact mE
 simp only[fG,bp,cY] at hm;linarith
lemma la {δ:ℝ} (gG:0<δ):
  tsupport (gQ gG)⊆Icc (-δ) δ:=by
 rw[tsupport,gQ,(ka gG).support_normed_eq];have h:=(Metric.closure_ball_subset_closedBall (x:=(0:ℝ)) (ε:=δ));rwa[Real.closedBall_eq_Icc,zero_sub,eV] at h
lemma k7 {δ:ℝ} (gG:0<δ) {s:ℝ} (hs:δ < |s|):
  deriv (gQ gG) s=0:=by
 have lV:gQ gG =ᶠ[nhds s] 0:=by
  filter_upwards[(isOpen_lt aS continuous_abs).mem_nhds hs] with u hu
  exact k4 gG (le_of_lt hu)
 simpa using lV.deriv_eq
lemma kA {δ:ℝ} (gG:0<δ):
  ∃ K:ℝ,0<K∧(∀ s,|gQ gG s|≤K)∧(∀ s,|deriv (gQ gG) s|≤K):=by
 have ut:=(gJ gG).continuous;have nw:Continuous (deriv (gQ gG)):=(gJ gG).continuous_deriv (by simp)
 obtain⟨oM,os⟩:=(bS (a:=-δ) (b:=δ)).exists_bound_of_continuousOn
  ut.continuousOn
 obtain⟨pO,nn⟩:=(bS (a:=-δ) (b:=δ)).exists_bound_of_continuousOn
  nw.continuousOn
 refine⟨max (max oM pO) 1,aE aU (bQ _ _),fun s=>?_,fun s=>?_⟩
 ·by_cases hs:s∈Icc (-δ) δ
  ·exact(by simpa using os s hs:|gQ gG s|≤oM).trans
    ((a3 oM pO).trans (a3 _ _))
  ·have:δ≤|s|:=by
    rw[mem_Icc,eD,fb,fb] at hs;rcases hs with h | h
    ·rw[dE (by linarith)];linarith
    ·rw[bg (by linarith)];linarith
   rw[k4 gG this,fR];exact bV fB (bQ _ _)
 ·by_cases hs:s∈Icc (-δ) δ
  ·exact(by simpa using nn s hs:|deriv (gQ gG) s|≤pO).trans
    ((bQ oM pO).trans (a3 _ _))
  ·have:δ < |s|:=by
    rw[mem_Icc,eD,fb,fb] at hs;rcases hs with h | h
    ·rw[dE (by linarith)];linarith
    ·rw[bg (by linarith)];linarith
   rw[k7 gG this,fR];exact bV fB (bQ _ _)
def gP {E:Type*} [f5 E] [f6 ℝ E]
  (gy gE:ℝ) {δ:ℝ} (gG:0<δ) (F:ℝ→E) (t:ℝ):E :=
 ∫ τ in Ioo gy gE,gQ gG (t - τ)•F τ
def g8 (gy gE:ℝ) {δ:ℝ} (gG:0<δ) (g:ℝ→ℝ) (t:ℝ):ℝ:=∫ τ in Ioo gy gE,deriv (gQ gG) (t - τ)*g τ
lemma jd {α E:Type*} [f8 α] {μ:Measure α}
  [f5 E] {r:ℝ} (hr:0<r) {f:α→E}
  (md:gl f μ) (nk:Integrable (fun x=>‖f x‖^r) μ):
  MemLp f (ofReal r) μ:=by
 refine⟨md,?_⟩
 rw[az (ENNReal.ofReal_ne_zero_iff.mpr hr)
  ae,ad hr.le]
 refine aX (by positivity) ?_
 refine(cC (bi (fun x=>?_)) nk.2).ne
 change ‖f x‖ₑ^r=‖‖f x‖^r‖ₑ;rw[← bv (f x),av (l (f x)),av (o (l (f x)) r),au (l (f x)) hr.le]
lemma gI {α E:Type*} [f8 α] {μ:Measure α}
  [f5 E] {r:ℝ} (hr:0<r) {f:α→E}
  (hf:MemLp f (ofReal r) μ):
  Integrable (fun x=>‖f x‖^r) μ:=by
 simpa [ad hr.le] using
  hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ae
lemma iG {α E:Type*} [f8 α] {μ:Measure α}
  [f5 E] {r:ℝ} (hr:0<r) {f:α→E}
  (hf:MemLp f (ofReal r) μ):
  (eLpNorm f (ofReal r) μ).toReal^r=∫ x,‖f x‖^r ∂μ:=by
 have nk:=gI hr hf;have ku:0≤∫ x,‖f x‖^r ∂μ:=ao (fun _=>o (l _) _)
 have j2:(∫⁻ x,‖f x‖ₑ^r ∂μ)=ofReal (∫ x,‖f x‖^r ∂μ):=by
  rw[aA nk
   (ac _ (fun _=>o (l _) _))]
  refine bi (fun x=>?_)
  rw[← bv (f x),av (l _),au (l _) hr.le]
 rw[az (ENNReal.ofReal_ne_zero_iff.mpr hr)
  ae,ad hr.le,j2,
  ← bN,ad ku,← af ku,
  bE hr.ne',ay]
lemma jz {a b r r':ℝ} (ha:0≤a) (hb:0≤b) (iI:r.HolderConjugate r'):
  a*b≤a^r/r+b^r'/r':=by
 have hr:0<r:=iI.pos;have vq:0<r':=iI.symm.pos
 have h:=a8 (w₁:=1/r) (w₂:=1/r')
  (p₁:=a^r) (p₂:=b^r') (by positivity) (by positivity)
  (o ha _) (o hb _)
  (by simpa [dp] using iI.inv_add_inv_eq_one)
 rwa[← af ha,← af hb,aw hr.ne',aw vq.ne',ay,ay,br,br] at h
lemma iX {n:ℕ} (U:Set (f4 n)) (I:Set ℝ):
  (volume:Measure (f4 n × ℝ)).restrict (U×ˢI)=(volume.restrict U).prod (volume.restrict I):=
 (ag U I).symm
lemma lw {n:ℕ} {U:Set (f4 n)} (hUb:gi U) (gy gE:ℝ):
  gb ((volume:Measure (f4 n × ℝ)).restrict (U×ˢIoo gy gE)):=by
 rw[iX];have _:gb (volume.restrict U):=⟨by simpa using hUb.measure_lt_top⟩
 have _:gb (volume.restrict (Ioo gy gE)):=⟨by simp[Real.volume_Ioo]⟩
 infer_instance
lemma xw {α β γ:Type*} [f8 α] [f8 β] [f8 γ]
  (μ:Measure α) (ν:Measure β) (ρ:Measure γ) [SFinite μ] [SFinite ν] [SFinite ρ]:
  Measure.QuasiMeasurePreserving (fun p:(α × β) × γ=>(p.1.1,p.2))
   ((μ.prod ν).prod ρ) (μ.prod ρ):=by
 refine⟨(measurable_fst.comp fT).prodMk bZ,Measure.AbsolutelyContinuous.mk (fun s hs h0=>?_)⟩
 have hm:Measurable (fun p:(α × β) × γ=>(p.1.1,p.2)):=(measurable_fst.comp fT).prodMk bZ
 have yf:gp ((fun p:(α × β) × γ=>(p.1.1,p.2)) ⁻¹' s):=hs.preimage hm
 rw[Measure.map_apply hm hs,← lintegral_indicator_one yf,lintegral_prod_symm' _ (measurable_one.indicator yf)]
 have sH:∫⁻ c,∫⁻ a,s.indicator (1:α × γ→ENNReal) (a,c) ∂μ ∂ρ=0:=by
  rwa[← lintegral_prod_symm' _ (measurable_one.indicator hs),lintegral_indicator_one hs]
 have ya:∀ᵐ c ∂ρ,(∫⁻ a,s.indicator (1:α × γ→ENNReal) (a,c) ∂μ)=0:=(eR ((measurable_one.indicator hs).lintegral_prod_left')).mp sH;refine(lintegral_congr_ae (ya.mono fun c hc=>?_)).trans lintegral_zero
 have y3:∀ᵐ a ∂μ,s.indicator (1:α × γ→ENNReal) (a,c)=0 :=
  (eR ((measurable_one.indicator hs).comp
   (measurable_id.prodMk ex))).mp hc
 let g:α × β→ENNReal:=fun x=>((fun p:(α × β) × γ=>(p.1.1,p.2)) ⁻¹' s).indicator 1 (x,c)
 have kU:AEMeasurable g (μ.prod ν):=((measurable_one.indicator yf).comp (measurable_id.prodMk ex)).aemeasurable
 exact(lintegral_prod g kU).trans
  ((lintegral_congr_ae (y3.mono fun a ha=>by
   have hy:∀ y:β,g (a,y)=0:=fun y=>by simpa [g,indicator_apply] using ha
   simp[hy])).trans lintegral_zero)
lemma kv {n:ℕ} {E:Type*} [f5 E] [f6 ℝ E]
  [f7 ℝ E] {U:Set (f4 n)} (hUb:gi U)
  {gy gE:ℝ} {K:ℝ} (k:ℝ→ℝ) (qg:Continuous k) (_hkb:∀ s,|k s|≤K)
  {F:f4 n→ℝ→E}
  (zI:Integrable (uncurry F) (volume.restrict (U×ˢIoo gy gE))):
  gl (fun q:f4 n × ℝ=>∫ τ in Ioo gy gE,k (q.2 - τ)•F q.1 τ)
   (volume.restrict (U×ˢIoo gy gE)):=by
 let uT:Measure (f4 n):=volume.restrict U;let sa:Measure ℝ:=volume.restrict (Ioo gy gE);have _:gb uT:=⟨by simpa [uT] using hUb.measure_lt_top⟩
 have _:gb sa:=⟨by simp[sa,Real.volume_Ioo]⟩
 have hQ:(volume:Measure (f4 n × ℝ)).restrict (U×ˢIoo gy gE)=uT.prod sa:=(ag U (Ioo gy gE)).symm
 have Dt:Measure.QuasiMeasurePreserving (fun p:(f4 n × ℝ) × ℝ=>(p.1.1,p.2))
   ((uT.prod sa).prod sa) (uT.prod sa):=
  xw uT sa sa
 have E5:Integrable (uncurry F) (uT.prod sa):=by rwa[← hQ]
 have E4:gl (fun p:(f4 n × ℝ) × ℝ=>F p.1.1 p.2)
   ((uT.prod sa).prod sa):=
  E5.aestronglyMeasurable.comp_quasiMeasurePreserving Dt
 have AS:gl (fun p:(f4 n × ℝ) × ℝ=>k (p.1.2-p.2))
   ((uT.prod sa).prod sa):=
  (qg.comp ((continuous_snd.comp continuous_fst).sub bh)).aestronglyMeasurable
 rw[hQ];exact(AS.smul E4).integral_prod_right'
lemma gY {n:ℕ} {E:Type*} [f5 E] [f6 ℝ E]
  [f7 ℝ E] {U:Set (f4 n)} (hUb:gi U)
  {gy gE r:ℝ} (i7:gy<gE) (hr:1≤r)
  {K:ℝ} (hK:0<K) (k:ℝ→ℝ) (qg:Continuous k) (wR:∀ s,|k s|≤K)
  {F:f4 n→ℝ→E}
  (pI:MemLp (uncurry F) (ofReal r) (volume.restrict (U×ˢIoo gy gE)))
  (t:ℝ):
  MemLp (fun x:f4 n=>∫ τ in Ioo gy gE,k (t - τ)•F x τ)
   (ofReal r) (volume.restrict U):=by
 have iO:0<r:=aE aU hr;have vp:(1:ENNReal)≤ofReal r:=by simpa using hr
 have _:gb (volume.restrict (U×ˢIoo gy gE)):=lw hUb gy gE
 have zI:Integrable (uncurry F)
   ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
  rw[ag U (Ioo gy gE)];exact pI.integrable vp
 have zH:Integrable (fun q:f4 n × ℝ=>‖F q.1 q.2‖^r)
   ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
  rw[ag U (Ioo gy gE)];exact gI iO pI
 have qs:gl (fun x:f4 n=>∫ τ in Ioo gy gE,k (t - τ)•F x τ)
   (volume.restrict U):=by
  have AS:gl (fun q:f4 n × ℝ=>k (t-q.2))
    ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=
   (qg.comp (continuous_const.sub bh)).aestronglyMeasurable
  exact(AS.smul zI.aestronglyMeasurable).integral_prod_right'
 refine jd iO qs ?_
 set L:ℝ:=gE-gy;have hL:0<L:=sub_pos.mpr i7
 refine((zH.integral_prod_left).const_mul (K^r*L^(r-1))).mono'
  ((qs.norm.aemeasurable.pow_const r).aestronglyMeasurable) ?_
 filter_upwards[zI.prod_right_ae,zH.prod_right_ae] with x hx1 hxr
 rw[ak (o (l _) _)];let ν:Measure ℝ:=(ofReal L⁻¹)•volume.restrict (Ioo gy gE)
 have _:gc ν:=⟨by
  rw[Measure.smul_apply,aV,aM,bd,← ci (inv_nonneg.mpr hL.le),fp hL.ne',dj]⟩
 have h1:‖∫ τ in Ioo gy gE,k (t - τ)•F x τ‖≤K*L*∫ τ,‖F x τ‖ ∂ν:=by
  calc
    ‖∫ τ in Ioo gy gE,k (t - τ)•F x τ‖≤∫ τ in Ioo gy gE,‖k (t - τ)•F x τ‖:=b4 _
   _≤∫ τ in Ioo gy gE,K*‖F x τ‖:=by
     refine aR ?_ (hx1.norm.const_mul K) (fun τ=>?_)
     ·exact(hx1.norm.const_mul K).mono'
       (((qg.comp (continuous_const.sub aZ)).aestronglyMeasurable.smul
        hx1.aestronglyMeasurable).norm)
       (ac _ (fun τ=>by
        rw[ak (l _),a4,Y];exact aa (wR _) (l _)))
     ·rw[a4,Y]
      exact aa (wR _) (l _)
   _=K*L*∫ τ,‖F x τ‖ ∂ν:=by
     simp only[ν,al,eS,ad (inv_nonneg.mpr hL.le),bd];field_simp[hL.ne']
 have pw:(∫ τ,‖F x τ‖ ∂ν)^r≤∫ τ,‖F x τ‖^r ∂ν :=
  (convexOn_rpow hr).map_integral_le
   (continuousOn_id.rpow_const (fun _ _=>Or.inr iO.le)) isClosed_Ici
   (ac _ (fun _=>l _))
   (hx1.norm.smul_measure ae)
   (hxr.smul_measure ae)
 calc
   ‖∫ τ in Ioo gy gE,k (t - τ)•F x τ‖^r≤(K*L*∫ τ,‖F x τ‖ ∂ν)^r:=an (l _) h1 iO.le
  _=(K*L)^r*(∫ τ,‖F x τ‖ ∂ν)^r :=
    aD (by positivity) (ao (fun _=>l _))
  _≤(K*L)^r*∫ τ,‖F x τ‖^r ∂ν :=
    O pw (by positivity)
  _=K^r*L^(r-1)*∫ τ in Ioo gy gE,‖F x τ‖^r:=by
    simp only[ν,eS,ad (inv_nonneg.mpr hL.le),bd,aD hK.le hL.le]
    have hLr:L^r*L⁻¹=L^(r-1):=by
     rw[← fq L,← bP hL];ring_nf
    calc
      K^r*L^r*(L⁻¹*∫ τ in Ioo gy gE,‖F x τ‖^r)=K^r*(L^r*L⁻¹)*∫ τ in Ioo gy gE,‖F x τ‖^r:=by ring
     _=K^r*L^(r-1)*∫ τ in Ioo gy gE,‖F x τ‖^r:=by rw[hLr]
lemma jx {n:ℕ} {E:Type*} [f5 E] [f6 ℝ E]
  [f7 ℝ E] {U:Set (f4 n)} (hUb:gi U)
  {gy gE r:ℝ} (hr:1≤r) {F:f4 n→ℝ→E}
  (pI:MemLp (uncurry F) (ofReal r) (volume.restrict (U×ˢIoo gy gE)))
  (na:∀ (δ:ℝ) (gG:0<δ) (g:ℝ→E),MemLp g (ofReal r) volume →
   MemLp (fun t=>∫ y:ℝ,gQ gG y•g (t-y)) (ofReal r) volume∧(∫ t:ℝ,‖∫ y:ℝ,gQ gG y•g (t-y)‖^r)≤∫ t:ℝ,‖g t‖^r)
  (we:∀ (g:ℝ→E),MemLp g (ofReal r) volume→∀ η>0,
   ∃ h7>0,∀ (δ:ℝ) (gG:0<δ),δ≤h7 →
    eLpNorm (fun t=>(∫ y:ℝ,gQ gG y•g (t-y))-g t)
     (ofReal r) volume<ofReal η):
  (∀ (δ:ℝ) (gG:0<δ),
   MemLp (fun q:f4 n × ℝ=>gP gy gE gG (F q.1) q.2) (ofReal r)
    (volume.restrict (U×ˢIoo gy gE)))∧
  (∀ ε:ℝ,0<ε→∃ h7:ℝ,0<h7∧∀ (δ:ℝ) (gG:0<δ),δ≤h7→(∫ q in U×ˢIoo gy gE,‖gP gy gE gG (F q.1) q.2-F q.1 q.2‖^r)<ε):=by
 have iO:0<r:=aE aU hr;have vp:(1:ENNReal)≤ofReal r:=by simpa using hr
 let wg:Set (f4 n × ℝ):=U×ˢIoo gy gE;have _:gb (volume.restrict wg):=lw hUb gy gE;let iP:f4 n→ℝ→E:=fun x t=>(Ioo gy gE).indicator (F x) t
 have mC:∀ (δ:ℝ) (gG:0<δ) (x:f4 n) (t:ℝ),gP gy gE gG (F x) t=∫ y:ℝ,gQ gG y•iP x (t-y):=by
  intro δ gG x t
  have h1:gP gy gE gG (F x) t=∫ τ:ℝ,gQ gG (t - τ)•iP x τ:=by
   unfold gP;rw[← aI ap];congr 1;ext τ;by_cases iU:τ∈Ioo gy gE <;> simp[iP,iU]
  rw[h1,← integral_sub_left_eq_self (fun τ:ℝ=>gQ gG (t - τ)•iP x τ) volume t]
  congr 1;ext y;simp
 have zH:Integrable (fun q:f4 n × ℝ=>‖F q.1 q.2‖^r)
   ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
  rw[ag U (Ioo gy gE)];exact gI iO pI
 have zI:Integrable (uncurry F) ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
  rw[ag U (Ioo gy gE)];exact pI.integrable vp
 have Ct:gl (uncurry F)
   ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
  rw[ag U (Ioo gy gE)];exact pI.aestronglyMeasurable
 have kY:∀ᵐ x ∂(f3 U),MemLp (iP x) (ofReal r) volume:=by
  filter_upwards[zI.prod_right_ae,zH.prod_right_ae] with x hxm hxi
  have j5:gl (iP x) volume:=(ff ap).mpr hxm.aestronglyMeasurable;refine jd iO j5 ?_
  have hi:Integrable ((Ioo gy gE).indicator (fun t=>‖F x t‖^r)) volume:=(integrable_indicator_iff ap).mpr hxi
  refine hi.congr (ac _ (fun t=>?_))
  by_cases ht:t∈Ioo gy gE
  ·simp[iP,ht]
  ·simp[iP,ht,Real.zero_rpow iO.ne']
 have n9:∀ (δ:ℝ) (gG:0<δ),
   MemLp (fun q:f4 n × ℝ=>gP gy gE gG (F q.1) q.2) (ofReal r)
    (volume.restrict wg):=by
  intro δ gG;obtain⟨K,_,hK0,_⟩:=kA gG;have j5:=kv hUb (gQ gG) (gJ gG).continuous hK0 (by rwa[← iX U _] at zI)
  refine jd iO j5 ?_
  rw[iX U _,integrable_prod_iff (by rw[ag U (Ioo gy gE)];exact(j5.norm.aemeasurable.pow_const r).aestronglyMeasurable)]
  refine⟨?_,?_⟩
  ·filter_upwards[kY] with x hxm
   have h1:=gI iO (na δ gG (iP x) hxm).1;exact h1.restrict.congr (ac _ (fun t=>by dsimp only;rw[mC δ gG x t]))
  ·refine(zH.integral_prod_left).mono' ?_ ?_
   ·have EF:gl
      (fun q:f4 n × ℝ=>‖gP gy gE gG (F q.1) q.2‖^r)
      ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
     rw[ag U (Ioo gy gE)];exact(j5.norm.aemeasurable.pow_const r).aestronglyMeasurable
    exact EF.norm.integral_prod_right'
   ·filter_upwards[kY] with x hxm
    rw[ak (ao (fun _=>l _))]
    have h1:=(na δ gG (iP x) hxm).2;have Cx:=gI iO (na δ gG (iP x) hxm).1
    calc
      (∫ t in Ioo gy gE,‖‖gP gy gE gG (F x) t‖^r‖)=∫ t in Ioo gy gE,‖∫ y:ℝ,gQ gG y•iP x (t-y)‖^r:=by
       refine aq (ac _ (fun t=>?_))
       dsimp only
       rw[ak (o (l _) _),mC δ gG x t]
     _≤∫ t:ℝ,‖∫ y:ℝ,gQ gG y•iP x (t-y)‖^r :=
       de Cx
        (ac _ (fun _=>o (l _) _))
     _≤∫ t:ℝ,‖iP x t‖^r:=h1
     _=∫ t in Ioo gy gE,‖F x t‖^r:=by
       rw[← aI ap];congr 1;ext t;by_cases ht:t∈Ioo gy gE
       ·simp[iP,ht]
       ·simp[iP,ht,Real.zero_rpow iO.ne']
 refine⟨n9,fun ε iH=>?_⟩
 by_contra jO
 push Not at jO
 have Ey:∀ m:ℕ,∃ (δ:ℝ) (gG:0<δ),δ≤1/((m:ℝ)+1)∧ε≤∫ q in wg,‖gP gy gE gG (F q.1) q.2-F q.1 q.2‖^r:=fun m=>jO (1/((m:ℝ)+1)) (by positivity)
 choose nr jX u0 u1 using Ey
 let gm:ℕ→f4 n→ℝ:=fun m x=>∫ t in Ioo gy gE,‖gP gy gE (jX m) (F x) t-F x t‖^r
 have yA:∀ m,(∫ x in U,gm m x)=∫ q in wg,‖gP gy gE (jX m) (F q.1) q.2-F q.1 q.2‖^r:=fun m=>by
  have sR:Integrable (fun q:f4 n × ℝ=>‖gP gy gE (jX m) (F q.1) q.2-F q.1 q.2‖^r)
    ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
   rw[ag U (Ioo gy gE)];exact gI iO ((n9 (nr m) (jX m)).sub pI)
  symm;rw[iX U _,cM _ sR]
 have ua:∀ m,gl (gm m) (volume.restrict U):=fun m=>by
  have sR:Integrable (fun q:f4 n × ℝ=>‖gP gy gE (jX m) (F q.1) q.2-F q.1 q.2‖^r)
    ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
   rw[ag U (Ioo gy gE)];exact gI iO ((n9 (nr m) (jX m)).sub pI)
  exact sR.aestronglyMeasurable.integral_prod_right'
 have yB:∀ m,∀ᵐ x ∂(f3 U),‖gm m x‖≤(2:ℝ)^r*∫ t in Ioo gy gE,‖F x t‖^r:=by
  intro m;filter_upwards[kY] with x hxm
  rw[ak (ao (fun _=>o (l _) _))]
  have zK:=(na (nr m) (jX m) (iP x) hxm).1;have h1le:=(na (nr m) (jX m) (iP x) hxm).2;have sR:=gI iO (zK.sub hxm);have Cx:=gI iO zK;have Gl:=gI iO hxm
  calc
    gm m x=∫ t in Ioo gy gE,‖(∫ y:ℝ,gQ (jX m) y•iP x (t-y))-iP x t‖^r:=by
     refine bn ap (fun t ht=>?_)
     simp only[mC,iP,aH ht]
   _≤∫ t:ℝ,‖(∫ y:ℝ,gQ (jX m) y•iP x (t-y))-iP x t‖^r :=
     de sR (ac _ (fun _=>o (l _) _))
   _≤∫ t:ℝ,(2:ℝ)^(r-1)*
      (‖∫ y:ℝ,gQ (jX m) y•iP x (t-y)‖^r+‖iP x t‖^r):=by
     refine aR sR ((Cx.add Gl).const_mul _) (fun t=>?_)
     calc
       ‖(∫ y:ℝ,gQ (jX m) y•iP x (t-y))-iP x t‖^r≤(‖∫ y:ℝ,gQ (jX m) y•iP x (t-y)‖+‖iP x t‖)^r:=an (l _) (bT _ _) iO.le
      _≤(2:ℝ)^(r-1)*
         (‖∫ y:ℝ,gQ (jX m) y•iP x (t-y)‖^r+‖iP x t‖^r):=by
        have:=b8
         ⟨‖∫ y:ℝ,gQ (jX m) y•iP x (t-y)‖,l _⟩
         ⟨‖iP x t‖,l _⟩ hr
        exact_mod_cast this
   _≤(2:ℝ)^(r-1)*(2*∫ t:ℝ,‖iP x t‖^r):=by
     rw[al,aP Cx Gl];exact O (by linarith) (by positivity)
   _=(2:ℝ)^r*∫ t in Ioo gy gE,‖F x t‖^r:=by
     have heq:(∫ t:ℝ,‖iP x t‖^r)=∫ t in Ioo gy gE,‖F x t‖^r:=by
      rw[← aI ap];congr 1;ext t;by_cases ht:t∈Ioo gy gE
      ·simp[iP,ht]
      ·simp[iP,ht,Real.zero_rpow iO.ne']
     rw[heq,← cx,← bc (by norm_num:(2:ℝ)≠0)]
     congr 1;congr 1;ring
 have yD:∀ᵐ x ∂(f3 U),Tendsto (fun m=>gm m x) atTop (nhds 0):=by
  filter_upwards[kY] with x hxm
  rw[e5];intro η kK;obtain⟨h7,iR,pv⟩:=we (iP x) hxm (η^(1/r)) (by positivity)
  obtain⟨M,hM⟩:=c6 (1/h7);refine⟨M,fun m hm=>?_⟩
  have CR:nr m≤h7:=(u0 m).trans (by
   rw[dV (by positivity)]
   have:1<(M:ℝ)*h7:=(a9 iR).mp hM;have ET:(M:ℝ)≤(m:ℝ)+1:=by exact_mod_cast bV hm (ct m)
   nlinarith)
  have j1:=pv (nr m) (jX m) CR;have zK:=(na (nr m) (jX m) (iP x) hxm).1;have sR:=gI iO (zK.sub hxm);have ku:0≤gm m x:=ao (fun _=>o (l _) _)
  rw[bp,cY,ba ku]
  have mN:(eLpNorm (fun t=>(∫ y:ℝ,gQ (jX m) y•iP x (t-y))-iP x t)
    (ofReal r) volume).toReal<η^(1/r):=by
   have:=(ew (zK.sub hxm).eLpNorm_lt_top.ne ae).mpr j1;rwa[ad (by positivity)] at this
  calc
    gm m x≤∫ t:ℝ,‖(∫ y:ℝ,gQ (jX m) y•iP x (t-y))-iP x t‖^r:=by
     have:gm m x=∫ t in Ioo gy gE,‖(∫ y:ℝ,gQ (jX m) y•iP x (t-y))-iP x t‖^r :=
      bn ap (fun t ht=>by
       simp only[mC,iP,aH ht])
     rw[this];exact de sR (ac _ (fun _=>o (l _) _))
   _=(eLpNorm (fun t=>(∫ y:ℝ,gQ (jX m) y•iP x (t-y))-iP x t)
      (ofReal r) volume).toReal^r :=
     (iG iO (zK.sub hxm)).symm
   _<(η^(1/r))^r:=fr ah mN iO
   _=η:=by rw[← af kK.le,bE iO.ne',ay]
 have wQ:Tendsto (fun m=>∫ x in U,gm m x) atTop (nhds 0):=by
  simpa using aY _ ua
   ((zH.integral_prod_left).const_mul ((2:ℝ)^r)) yB yD
 simp_rw[yA] at wQ
 linarith[eg wQ u1]
lemma jV {n:ℕ} {p:ℝ} (hp:1<p)
  {U:Set (f4 n)} (hUb:gi U)
  (og:∀ (f:f4 n→ℝ) (df:f4 n→f4 n),InW01p p U f df→MemLp f 2 (f3 U)→∀ ε>0,
   ∃ ψ:f4 n→ℝ,ContDiff ℝ e ψ∧gj ψ∧tsupport ψ⊆U∧eLpNorm (f - ψ) 2 (f3 U)<ofReal ε∧eLpNorm (f - ψ) (ofReal p) (f3 U)<ofReal ε∧eLpNorm (df-gradX ψ) (ofReal p) (f3 U)<ofReal ε)
  {gy gE:ℝ} (i7:gy<gE)
  {z:f4 n→ℝ→ℝ} {H:f4 n→ℝ→f4 n}
  (mV:MemLp (uncurry z) 2 (volume.restrict (U×ˢIoo gy gE)))
  (pQ:MemLp (uncurry H) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gy gE)))
  (mc:∀ φ:f4 n × ℝ→ℝ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U×ˢIoo gy gE →
   ∫ q in U×ˢIoo gy gE,(- z q.1 q.2*partialT φ q+inner ℝ (H q.1 q.2) (spatialGrad φ q))=0)
  {δ t:ℝ} (gG:0<δ) (hta:gy+δ<t) (htb:t<gE - δ)
  {f:f4 n→ℝ} {df:f4 n→f4 n}
  (hf:InW01p p U f df) (hf2:MemLp f 2 (f3 U)):
  (∫ x in U,g8 gy gE gG (z x) t*f x)+(∫ x in U,inner ℝ (gP gy gE gG (H x) t) (df x))=0:=by
 have gV:0<p:=zero_lt_one.trans hp;set p':ℝ:=p/(p-1)
 have iI:p.HolderConjugate p':=Real.holderConjugate_iff.mpr
  ⟨hp,by simp only[p'];field_simp[show p-1≠0 by linarith,gV.ne'];ring⟩
 have n6:1≤p':=iI.symm.lt.le;obtain⟨K,hK,hK0,hK1⟩:=kA gG
 have mz:MemLp (uncurry z) (ofReal 2)
   (volume.restrict (U×ˢIoo gy gE)):=by simpa using mV
 have vR:MemLp (fun x=>g8 gy gE gG (z x) t) 2 (f3 U):=by
  have h0:MemLp (fun x=>g8 gy gE gG (z x) t) (ofReal 2) (f3 U):=by
   simpa [g8,bd] using gY hUb i7 (by norm_num:(1:ℝ)≤2) hK
    (deriv (gQ gG)) ((gJ gG).continuous_deriv (by simp)) hK1 mz t
  simpa using h0
 have ou:MemLp (fun x=>gP gy gE gG (H x) t) (ofReal p')
   (volume.restrict U):=
  gY hUb i7 n6 hK (gQ gG) (gJ gG).continuous hK0 pQ t
 have ty:∀ ψ:f4 n→ℝ,ContDiff ℝ e ψ→gj ψ→tsupport ψ⊆U →
   (∫ x in U,g8 gy gE gG (z x) t*ψ x)+(∫ x in U,inner ℝ (gP gy gE gG (H x) t) (gradX ψ x))=0:=by
  intro ψ lk lU sY;let χ:ℝ→ℝ:=fun τ=>gQ gG (t - τ)
  have CB:ContDiff ℝ e χ:=(gJ gG).comp (contDiff_const.sub contDiff_id)
  have pY:tsupport χ⊆Icc (t - δ) (t+δ):=by
   refine fE (fun τ iU=>?_) isClosed_Icc
   have hm:t - τ∈tsupport (gQ gG):=dm _ iU;have hI:=la gG hm;exact⟨by linarith[hI.2],by linarith[hI.1]⟩
  have CC:gj χ :=
   ax bS
    ((dm χ).trans pY)
  let φ:f4 n × ℝ→ℝ:=fun q=>ψ q.1*χ q.2
  have it:ContDiff ℝ e φ:=(lk.comp contDiff_fst).mul (CB.comp contDiff_snd)
  have p1:tsupport φ⊆tsupport ψ×ˢtsupport χ:=by
   refine fE (fun q hq=>?_)
    ((bq ψ).prod (bq χ))
   have h1:ψ q.1≠0:=fun h0=>hq (by simp[φ,h0])
   have h2:χ q.2≠0:=fun h0=>hq (by simp[φ,h0])
   exact⟨dm _ h1,dm _ h2⟩
  have hY:gj φ :=
   ax (lU.isCompact.prod CC.isCompact)
    ((dm φ).trans p1)
  have ma:tsupport φ⊆U×ˢIoo gy gE :=
   p1.trans (el sY (pY.trans (fun τ iU=>⟨by linarith[iU.1],by linarith[iU.2]⟩)))
  have hpT:∀ q:f4 n × ℝ,partialT φ q=- (ψ q.1*deriv (gQ gG) (t-q.2)):=by
   intro q
   have D9:HasDerivAt χ (- deriv (gQ gG) (t-q.2)) q.2:=by
    have h1:=((gJ gG).differentiable (by simp) (t-q.2)).hasDerivAt
    have h2:HasDerivAt (fun τ:ℝ=>t - τ) (-1) q.2:=by
     simpa using (ce q.2).const_sub t
    exact(HasDerivAt.comp q.2 h1 h2).congr_deriv (by ring)
   have pD:HasDerivAt (fun s:ℝ=>φ (q.1,q.2+s))
     (partialT φ q) 0:=by
    have rf:HasDerivAt (fun s:ℝ=>(q.1,q.2+s)) ((0:f4 n),(1:ℝ)) 0 :=
     (cN (0:ℝ) q.1).prodMk
      (((ce (0:ℝ)).const_add q.2).congr_deriv (by simp))
    exact ds (0:ℝ) (by simpa using (it.differentiable (by simp) q).hasFDerivAt:HasFDerivAt φ (fderiv ℝ φ q) (q.1,q.2+0)) rf
   have oh:HasDerivAt (fun s:ℝ=>ψ q.1*χ (q.2+s))
     (ψ q.1*(- deriv (gQ gG) (t-q.2))) 0:=by
    have hc:HasDerivAt (fun s:ℝ=>χ (q.2+s)) (- deriv (gQ gG) (t-q.2)) 0:=by
     have sE:HasDerivAt (fun s:ℝ=>q.2+s) 1 0:=by simpa using (ce (0:ℝ)).const_add q.2
     exact(HasDerivAt.comp (0:ℝ) (show HasDerivAt χ (- deriv (gQ gG) (t-q.2)) (q.2+0) by simpa using D9) sE).congr_deriv (by ring)
    exact hc.const_mul (ψ q.1)
   have:=pD.unique oh;linarith
  have hsG:∀ q:f4 n × ℝ,spatialGrad φ q=gQ gG (t-q.2)•gradX ψ q.1:=by
   intro q;ext i
   have pD:HasDerivAt (fun s:ℝ=>φ (q.1+s•single i 1,q.2))
     ((spatialGrad φ q).ofLp i) 0:=by
    have rf:HasDerivAt (fun s:ℝ=>(q.1+s•single i 1,q.2))
      (single i 1,(0:ℝ)) 0 :=
     ((((ce (0:ℝ)).smul_const (single i (1:ℝ))).const_add q.1).congr_deriv (by simp)).prodMk
      (cN (0:ℝ) q.2)
    exact ds (0:ℝ) (by simpa using (it.differentiable (by simp) q).hasFDerivAt:HasFDerivAt φ (fderiv ℝ φ q) (q.1+(0:ℝ)•single i 1,q.2)) rf
   have oh:HasDerivAt
     (fun s:ℝ=>ψ (q.1+s•single i 1)*χ q.2)
     ((gradX ψ q.1).ofLp i*gQ gG (t-q.2)) 0:=by
    have hc:HasDerivAt (fun s:ℝ=>q.1+s•single i 1)
      (single i 1) 0 :=
     (((ce (0:ℝ)).smul_const (single i (1:ℝ))).const_add q.1).congr_deriv (by simp)
    exact((ds (0:ℝ) (by simpa using (lk.differentiable (by simp) q.1).hasFDerivAt:HasFDerivAt ψ (fderiv ℝ ψ q.1) (q.1+(0:ℝ)•single i 1)) hc).mul_const
     (χ q.2))
   have:=pD.unique oh;simp only[PiLp.smul_apply,bd];linarith
  have h0:=mc φ it hY ma
  have _:gb (volume.restrict (U×ˢIoo gy gE)):=
   ⟨by
     rw[aV,bF,cF]
     exact b0 hUb.measure_lt_top (by simp[Real.volume_Ioo])⟩
  obtain⟨B0,ER⟩:=lU.isCompact.exists_bound_of_continuousOn lk.continuous.continuousOn
  have mF:Continuous (gradX ψ):=
   (bD 2 (fun _:Fin n=>ℝ)).comp (cd (fun i=>(lk.continuous_fderiv (by simp)).clm_apply aS))
  have t8:gj (gradX ψ):=
   ax lU.isCompact (fun x hx=>by
    by_contra jO
    have lV:ψ =ᶠ[nhds x] 0:=by
     filter_upwards[(bq ψ).isOpen_compl.mem_nhds jO] with y hy
     exact ai hy
    exact hx (by ext i;simp[gradX,lV.fderiv_eq]))
  obtain⟨Mg,hMg⟩:=t8.isCompact.exists_bound_of_continuousOn mF.continuousOn
  have BG:∀ x,|ψ x|≤max B0 0:=fun x=>by
   by_cases hx:x∈tsupport ψ
   ·exact(by simpa using ER x hx:|ψ x|≤B0).trans (a3 _ _)
   ·simp[image_eq_zero_of_notMem_tsupport hx]
  have EU:∀ x,‖gradX ψ x‖≤max Mg 0:=fun x=>by
   by_cases hx:x∈tsupport (gradX ψ)
   ·exact(hMg x hx).trans (a3 _ _)
   ·simp[image_eq_zero_of_notMem_tsupport hx]
  have rR:Integrable (fun q:f4 n × ℝ=>deriv (gQ gG) (t-q.2)*z q.1 q.2*ψ q.1)
    ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
   rw[ag U (Ioo gy gE)];have FF:Integrable (uncurry z) (volume.restrict (U×ˢIoo gy gE)):=mV.integrable b6
   refine(FF.norm.const_mul (K*max B0 0)).mono'
    (((((gJ gG).continuous_deriv (by simp)).comp
     (continuous_const.sub bh)).aestronglyMeasurable.mul
     FF.aestronglyMeasurable).mul (lk.continuous.comp continuous_fst).aestronglyMeasurable)
    (ac _ (fun q=>by
     simp only[Y,bU]
     calc
       |deriv (gQ gG) (t-q.2)| * |z q.1 q.2| * |ψ q.1|≤K * |z q.1 q.2| * max B0 0 :=
        bL (aa (hK1 _) (aN _))
         (BG _) (aN _) (by positivity)
      _=K*max B0 0 * |z q.1 q.2|:=by ring))
  have sQ:Integrable
    (fun q:f4 n × ℝ=>inner ℝ (gQ gG (t-q.2)•H q.1 q.2) (gradX ψ q.1))
    ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
   rw[ag U (Ioo gy gE)];have Ge:Integrable (uncurry H) (volume.restrict (U×ˢIoo gy gE)):=pQ.integrable (by simpa using n6)
   have AS:gl (fun q:f4 n × ℝ=>gQ gG (t-q.2))
     (volume.restrict (U×ˢIoo gy gE)):=
    ((gJ gG).continuous.comp (continuous_const.sub bh)).aestronglyMeasurable
   have EC:gl
     (fun q:f4 n × ℝ=>inner ℝ (gQ gG (t-q.2)•H q.1 q.2) (gradX ψ q.1))
     (volume.restrict (U×ˢIoo gy gE)):=
    kO (AS.smul Ge.aestronglyMeasurable) (mF.comp (continuous_fst:Continuous (Prod.fst:f4 n × ℝ→f4 n))).aestronglyMeasurable
   refine(Ge.norm.const_mul (K*max Mg 0)).mono' EC
    (ac _ (fun q=>by
     rw[Y];refine(aO _ _).trans ?_
     rw[a4,Y]
     calc
       |gQ gG (t-q.2)| * ‖H q.1 q.2‖*‖gradX ψ q.1‖≤K*‖H q.1 q.2‖*max Mg 0 :=
        bL (aa (hK0 _) (l _))
         (EU _) (l _) (by positivity)
      _=K*max Mg 0*‖H q.1 q.2‖:=by ring))
  have AB:(∫ q in U×ˢIoo gy gE,(- z q.1 q.2*partialT φ q+inner ℝ (H q.1 q.2) (spatialGrad φ q)))=
    (∫ x in U,g8 gy gE gG (z x) t*ψ x)+(∫ x in U,inner ℝ (gP gy gE gG (H x) t) (gradX ψ x)):=by
   have oG:∀ q:f4 n × ℝ,- z q.1 q.2*partialT φ q+inner ℝ (H q.1 q.2) (spatialGrad φ q)=
     deriv (gQ gG) (t-q.2)*z q.1 q.2*ψ q.1+inner ℝ (gQ gG (t-q.2)•H q.1 q.2) (gradX ψ q.1):=fun q=>by
    rw[hpT q,hsG q,aW,aB];ring
   simp_rw[oG]
   rw[iX U _,aP rR sQ,cM _ rR,cM _ sQ];congr 1
   ·refine aq (ac _ (fun x=>?_))
    dsimp only;rw[di];rfl
   ·have uD:Integrable (uncurry H)
      ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
     rw[ag U (Ioo gy gE)];exact pQ.integrable (by simpa using n6)
    refine aq ?_
    filter_upwards[uD.prod_right_ae] with x hxi
    let Lx:f4 n →L[ℝ] ℝ:=innerSL ℝ (gradX ψ x);have Gd:∀ v,inner ℝ v (gradX ψ x)=Lx v:=fun v=>bH _ v
    rw[show(∫ τ in Ioo gy gE,inner ℝ (gQ gG (t - τ)•H x τ) (gradX ψ x))=∫ τ in Ioo gy gE,Lx (gQ gG (t - τ)•H x τ) from
     aq (ac _ (fun _=>Gd _)),Gd (gP gy gE gG (H x) t)]
    have x1:Integrable (fun τ=>gQ gG (t - τ)•H x τ)
      (volume.restrict (Ioo gy gE)):=
     (hxi.norm.const_mul K).mono'
      (((gJ gG).continuous.comp
       (continuous_const.sub aZ)).aestronglyMeasurable.smul
       hxi.aestronglyMeasurable)
      (ac _ (fun τ=>by
       rw[a4,Y];exact aa (hK0 _) (l _)))
    have hlc:=(Lx.integral_comp_comm x1).symm;have hL:∀ v:f4 n,Lx v=inner ℝ v (gradX ψ x):=fun v=>by simp[Lx,real_inner_comm]
    have h1:Lx (∫ τ in Ioo gy gE,gQ gG (t - τ)•H x τ)=inner ℝ (gP gy gE gG (H x) t) (gradX ψ x):=hL _;have h2:(∫ τ in Ioo gy gE,Lx (gQ gG (t - τ)•H x τ))=∫ τ in Ioo gy gE,inner ℝ (gQ gG (t - τ)•H x τ) (gradX ψ x):=aq (ac _ fun τ=>hL _)
    exact hlc.symm
  linarith
 have qV:∀ g:f4 n→ℝ,MemLp g 2 (f3 U)→
   Integrable (fun x=>g8 gy gE gG (z x) t*g x) (volume.restrict U)∧
    |∫ x in U,g8 gy gE gG (z x) t*g x| ≤
     (eLpNorm (fun x=>g8 gy gE gG (z x) t) 2 (f3 U)).toReal*(eLpNorm g 2 (f3 U)).toReal:=by
  intro g kU
  have h2:(2:ℝ).HolderConjugate 2:=by
   rw[eu];norm_num
  have ha:MemLp (fun x=>g8 gy gE gG (z x) t) (ofReal 2) (f3 U):=by
   simpa using vR
  have hb:MemLp g (ofReal 2) (f3 U):=by simpa using kU
  have pr:Integrable (fun x=>‖g8 gy gE gG (z x) t‖*‖g x‖) (volume.restrict U):=
   (((gI cu ha).div_const 2).add
    ((gI cu hb).div_const 2)).mono'
    (ha.aestronglyMeasurable.norm.mul hb.aestronglyMeasurable.norm)
    (ac _ (fun x=>by
     rw[ak (aF (l _) (l _))];exact jz (l _) (l _) h2))
  have hi:Integrable (fun x=>g8 gy gE gG (z x) t*g x) (volume.restrict U):=
   pr.mono' (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable)
    (ac _ (fun x=>by rw[Y,bU];exact le_rfl))
  refine⟨hi,?_⟩
  calc
    |∫ x in U,g8 gy gE gG (z x) t*g x|≤∫ x in U,‖g8 gy gE gG (z x) t‖*‖g x‖:=abs_integral_le_integral_abs.trans (a6 (by congr 1;ext x;simp[abs_mul]))
   _≤(∫ x in U,‖g8 gy gE gG (z x) t‖^(2:ℝ))^(1/(2:ℝ))*
      (∫ x in U,‖g x‖^(2:ℝ))^(1/(2:ℝ)):=
     bG h2 ha hb
   _=(eLpNorm (fun x=>g8 gy gE gG (z x) t) 2 (f3 U)).toReal *
      (eLpNorm g 2 (f3 U)).toReal:=by
     rw[← iG cu ha,← iG cu hb,← af ah,← af ah];norm_num
 have qU:∀ dg:f4 n→f4 n,MemLp dg (ofReal p) (f3 U)→
   Integrable (fun x=>inner ℝ (gP gy gE gG (H x) t) (dg x)) (volume.restrict U)∧
    |∫ x in U,inner ℝ (gP gy gE gG (H x) t) (dg x)| ≤
     (eLpNorm (fun x=>gP gy gE gG (H x) t) (ofReal p')
      (volume.restrict U)).toReal *
      (eLpNorm dg (ofReal p) (f3 U)).toReal:=by
  intro dg hdgm
  have pr:Integrable (fun x=>‖gP gy gE gG (H x) t‖*‖dg x‖) (volume.restrict U):=
   (((gI iI.symm.pos ou).div_const p').add
    ((gI gV hdgm).div_const p)).mono'
    (ou.aestronglyMeasurable.norm.mul hdgm.aestronglyMeasurable.norm)
    (ac _ (fun x=>by
     rw[ak (aF (l _) (l _))];exact jz (l _) (l _) iI.symm))
  have hi:Integrable (fun x=>inner ℝ (gP gy gE gG (H x) t) (dg x)) (volume.restrict U):=
   pr.mono' ((@ks _ n _ _) (ou.aestronglyMeasurable.prodMk hdgm.aestronglyMeasurable))
    (ac _ (fun x=>aO _ _))
  refine⟨hi,?_⟩
  calc
    |∫ x in U,inner ℝ (gP gy gE gG (H x) t) (dg x)|≤∫ x in U,‖gP gy gE gG (H x) t‖*‖dg x‖:=
     abs_integral_le_integral_abs.trans
      (aR hi.norm pr (fun _=>aO _ _))
   _≤(∫ x in U,‖gP gy gE gG (H x) t‖^p')^(1/p')*
      (∫ x in U,‖dg x‖^p)^(1/p):=
     bG iI.symm ou hdgm
   _=_:=by
     rw[← iG iI.symm.pos ou,← iG gV hdgm,← af ah,← af ah,aw iI.symm.pos.ne',aw gV.ne',ay,ay]
 by_contra mE
 set val:ℝ:=(∫ x in U,g8 gy gE gG (z x) t*f x)+(∫ x in U,inner ℝ (gP gy gE gG (H x) t) (df x));have ve:0 < |val|:=abs_pos.mpr mE;set lz:ℝ:=(eLpNorm (fun x=>g8 gy gE gG (z x) t) 2 (f3 U)).toReal+(eLpNorm (fun x=>gP gy gE gG (H x) t) (ofReal p') (f3 U)).toReal+1
 have xj:0<lz:=by positivity
 obtain⟨ψ,lk,lU,sY,Bc,_,Cl⟩:=og f df hf hf2 (|val|/(2*lz)) (by positivity)
 have o5:MemLp ψ 2 (f3 U):=(lk.continuous.memLp_of_hasCompactSupport lU).restrict U
 have mF:Continuous (gradX ψ):=
  (bD 2 (fun _:Fin n=>ℝ)).comp (cd (fun i=>(lk.continuous_fderiv (by simp)).clm_apply aS))
 have t8:gj (gradX ψ):=
  ax lU.isCompact (fun x hx=>by
   by_contra jO
   have lV:ψ =ᶠ[nhds x] 0:=by
    filter_upwards[(bq ψ).isOpen_compl.mem_nhds jO] with y hy
    exact ai hy
   exact hx (by ext i;simp[gradX,lV.fderiv_eq]))
 have wU:MemLp (gradX ψ) (ofReal p) (f3 U):=(mF.memLp_of_hasCompactSupport t8).restrict U
 have ii:val=(∫ x in U,g8 gy gE gG (z x) t*(f - ψ) x)+(∫ x in U,inner ℝ (gP gy gE gG (H x) t) ((df-gradX ψ) x)):=by
  have h0:=ty ψ lk lU sY
  have h1:(∫ x in U,g8 gy gE gG (z x) t*(f - ψ) x)=
    (∫ x in U,g8 gy gE gG (z x) t*f x) -
     ∫ x in U,g8 gy gE gG (z x) t*ψ x:=by
   rw[← aJ (qV f hf2).1 (qV ψ o5).1];congr 1;ext x;simp[mul_sub]
  have h2:(∫ x in U,inner ℝ (gP gy gE gG (H x) t) ((df-gradX ψ) x))=
    (∫ x in U,inner ℝ (gP gy gE gG (H x) t) (df x)) -
     ∫ x in U,inner ℝ (gP gy gE gG (H x) t) (gradX ψ x):=by
   rw[← aJ (qU df hf.2.1).1 (qU (gradX ψ) wU).1];congr 1;ext x;simp[inner_sub_right]
  rw[h1,h2];dsimp only[val];linarith
 have y0:=(qV (f - ψ) (hf2.sub o5)).2.trans (O
  (bO (by positivity) Bc.le) ah)
 have F5:=(qU (df-gradX ψ) (hf.2.1.sub wU)).2.trans (O
  (bO (by positivity) Cl.le) ah)
 have kL:|val|≤(lz-1)*(|val|/(2*lz)):=by
  have hc:(eLpNorm (fun x=>g8 gy gE gG (z x) t) 2 (f3 U)).toReal*(|val|/(2*lz))+
    (eLpNorm (fun x=>gP gy gE gG (H x) t) (ofReal p') (f3 U)).toReal*(|val|/(2*lz))=(lz-1)*(|val|/(2*lz)):=by
   rw[← add_mul];congr 1;dsimp only[lz];ring
  calc
   |val|=|(∫ x in U,g8 gy gE gG (z x) t*(f - ψ) x)+∫ x in U,inner ℝ (gP gy gE gG (H x) t) ((df-gradX ψ) x)|:=dJ abs ii
   _≤_:=ee _ _
   _≤_:=dD y0 F5
   _=(lz-1)*(|val|/(2*lz)):=hc
 have j1:(lz-1)*(|val|/(2*lz)) < |val|/2:=by
  have:(lz-1)*(|val|/(2*lz))=((lz-1)/lz)*(|val|/2):=by
   field_simp[xj.ne']
  rw[this];exact mul_lt_of_lt_one_left (b5 ve) ((div_lt_one xj).mpr (by linarith))
 linarith
lemma nR {α:Type*} {n:ℕ} [f8 α] {μ:Measure α}
  {p:ℝ} (hp:1<p) {f g:α→f4 n}
  (hf:MemLp f (ofReal (p/(p-1))) μ) (hg:MemLp g (ofReal p) μ):
  Integrable (fun q=>inner ℝ (f q) (g q)) μ:=by
 have iI:p.HolderConjugate (p/(p-1)):=(Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
 exact(((gI iI.symm.pos hf).div_const (p/(p-1))).add
  ((gI (zero_lt_one.trans hp) hg).div_const p)).mono'
  (kO hf.aestronglyMeasurable hg.aestronglyMeasurable)
  (ac _ fun q=>(aO _ _).trans
   (jz (l _) (l _) iI.symm))
lemma mm {n:ℕ} {p:ℝ} (hp:1<p)
  {U:Set (f4 n)} (hUb:gi U)
  (og:∀ (f:f4 n→ℝ) (df:f4 n→f4 n),InW01p p U f df→MemLp f 2 (f3 U)→∀ ε>0,
   ∃ ψ:f4 n→ℝ,ContDiff ℝ e ψ∧gj ψ∧tsupport ψ⊆U∧eLpNorm (f - ψ) 2 (f3 U)<ofReal ε∧eLpNorm (f - ψ) (ofReal p) (f3 U)<ofReal ε∧eLpNorm (df-gradX ψ) (ofReal p) (f3 U)<ofReal ε)
  {gy gE:ℝ} (i7:gy<gE)
  {z:f4 n→ℝ→ℝ} {dz:f4 n→ℝ→f4 n} {H:f4 n→ℝ→f4 n}
  (mV:MemLp (uncurry z) 2 (volume.restrict (U×ˢIoo gy gE)))
  (th:InLpW01p p U gy gE z dz)
  (pQ:MemLp (uncurry H) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gy gE)))
  (mc:∀ φ:f4 n × ℝ→ℝ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U×ˢIoo gy gE →
   ∫ q in U×ˢIoo gy gE,(- z q.1 q.2*partialT φ q+inner ℝ (H q.1 q.2) (spatialGrad φ q))=0)
  (xg:∀ (δ:ℝ) (gG:0<δ),MemLp (fun q:f4 n × ℝ=>gP gy gE gG (H q.1) q.2)
   (ofReal (p/(p-1))) (volume.restrict (U×ˢIoo gy gE)))
  (hdzmol:∀ (δ:ℝ) (gG:0<δ),MemLp (fun q:f4 n × ℝ=>gP gy gE gG (dz q.1) q.2)
   (ofReal p) (volume.restrict (U×ˢIoo gy gE)))
  (jn jm:ℝ) {hO hX a b:ℝ} (gL:0<hO) (gN:0<hX)
  (oJ:a≤b) (ha:gy+max hO hX<a) (hb:b<gE-max hO hX):
  let W:f4 n→ℝ→ℝ:=fun x t=>jn*gP gy gE gL (z x) t+jm*gP gy gE gN (z x) t
  let dW:f4 n→ℝ→f4 n:=fun x t=>jn•gP gy gE gL (dz x) t+jm•gP gy gE gN (dz x) t
  let HW:f4 n→ℝ→f4 n:=fun x t=>jn•gP gy gE gL (H x) t+jm•gP gy gE gN (H x) t
  (1/2:ℝ)*(∫ x in U,(W x b)^2)-(1/2:ℝ)*(∫ x in U,(W x a)^2)+(∫ q in U×ˢIoo a b,inner ℝ (HW q.1 q.2) (dW q.1 q.2))=0:=by
 intro W dW HW;set p':ℝ:=p/(p-1);have gV:0<p:=zero_lt_one.trans hp
 have iI:p.HolderConjugate p':=Real.holderConjugate_iff.mpr
  ⟨hp,by simp only[p'];field_simp[show p-1≠0 by linarith,gV.ne'];ring⟩
 have _:gb (volume.restrict (U×ˢIoo gy gE)):=lw hUb gy gE;obtain⟨pO,nn,mg,m8⟩:=kA gL;obtain⟨wj,oY,mf,m7⟩:=kA gN;set Kc:ℝ:=|jn| * pO+|jm| * wj+1;have EZ:0<Kc:=by positivity
 let k:ℝ→ℝ:=fun s=>jn*gQ gL s+jm*gQ gN s
 let kd:ℝ→ℝ:=fun s=>jn*deriv (gQ gL) s+jm*deriv (gQ gN) s
 have qg:Continuous k :=
  (continuous_const.mul (gJ gL).continuous).add
   (continuous_const.mul (gJ gN).continuous)
 have AU:Continuous kd :=
  (continuous_const.mul ((gJ gL).continuous_deriv (by simp))).add
   (continuous_const.mul ((gJ gN).continuous_deriv (by simp)))
 have wR:∀ s,|k s|≤Kc:=fun s=>(ee _ _).trans (by
  simp only[bU,Kc];linarith[O (mg s) (aN jn),O (mf s) (aN jm)])
 have yr:∀ s,|kd s|≤Kc:=fun s=>(ee _ _).trans (by
  simp only[bU,Kc];linarith[O (m8 s) (aN jn),O (m7 s) (aN jm)])
 have sy:∀ s,HasDerivAt k (kd s) s:=fun s =>
  ((((gJ gL).differentiable (by simp) s).hasDerivAt).const_mul jn).add
   ((((gJ gN).differentiable (by simp) s).hasDerivAt).const_mul jm)
 let Wt:f4 n→ℝ→ℝ:=fun x t=>jn*g8 gy gE gL (z x) t+jm*g8 gy gE gN (z x) t
 have my:Integrable (fun q:f4 n × ℝ=>‖z q.1 q.2‖^(2:ℝ))
   ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
  rw[ag U (Ioo gy gE)];have mz:MemLp (uncurry z) (ofReal 2) (volume.restrict (U×ˢIoo gy gE)):=by simpa using mV
  exact gI cu mz
 have pc:gl (uncurry z)
   ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
  rw[ag U (Ioo gy gE)];exact mV.aestronglyMeasurable
 have j0:Integrable (uncurry z)
   ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
  rw[ag U (Ioo gy gE)];exact mV.integrable b6
 have sh:∀ᵐ τ ∂(volume.restrict (Ioo gy gE)),MemLp (fun x=>z x τ) 2 (f3 U):=by
  filter_upwards[j0.prod_left_ae,my.prod_left_ae] with τ CI CJ
  have h0:=jd cu CI.aestronglyMeasurable CJ;rwa[show ofReal 2=2 by norm_num] at h0
 have mJ:Integrable (uncurry dz)
   ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
  rw[ag U (Ioo gy gE)];exact th.2.1.integrable (by simpa using hp.le)
 have uy:∀ᵐ x ∂(f3 U),∀ t:ℝ,
   W x t=∫ τ in Ioo gy gE,k (t - τ)*z x τ∧Wt x t=∫ τ in Ioo gy gE,kd (t - τ)*z x τ:=by
  filter_upwards[j0.prod_right_ae] with x hxi t
  have px:∀ g:ℝ→ℝ,Continuous g→(∀ s,|g s|≤Kc+pO+wj)→Integrable (fun τ=>g (t - τ)*z x τ) (volume.restrict (Ioo gy gE)):=by
   intro g sA hgb
   exact(hxi.norm.const_mul (Kc+pO+wj)).mono'
    ((sA.comp (continuous_const.sub aZ)).aestronglyMeasurable.mul
     hxi.aestronglyMeasurable)
    (ac _ (fun τ=>by
     simp only[Y,bU];exact aa (hgb _) (aN _)))
  have h1:=px (gQ gL) (gJ gL).continuous
   (fun s=>(mg s).trans (by linarith))
  have h2:=px (gQ gN) (gJ gN).continuous
   (fun s=>(mf s).trans (by linarith))
  have Bm:=px (deriv (gQ gL)) ((gJ gL).continuous_deriv (by simp))
   (fun s=>(m8 s).trans (by linarith))
  have Bl:=px (deriv (gQ gN)) ((gJ gN).continuous_deriv (by simp))
   (fun s=>(m7 s).trans (by linarith))
  refine⟨?_,?_⟩
  ·simp only[W,gP,bd,← al,← aP (h1.const_mul jn) (h2.const_mul jm),k]
   congr 1;ext τ;ring
  ·simp only[Wt,g8,← al,← aP (Bm.const_mul jn) (Bl.const_mul jm),kd]
   congr 1;ext τ;ring
 have n0:∀ t:ℝ,gy+max hO hX<t→t<gE-max hO hX→(∫ x in U,Wt x t*W x t)+(∫ x in U,inner ℝ (HW x t) (dW x t))=0:=by
  intro t hta htb;have h1a:gy+hO<t:=by linarith[a3 hO hX]
  have zn:t<gE-hO:=by linarith[a3 hO hX]
  have Fk:gy+hX<t:=by linarith[bQ hO hX]
  have zl:t<gE-hX:=by linarith[bQ hO hX]
  have mz:MemLp (uncurry z) (ofReal 2)
    (volume.restrict (U×ˢIoo gy gE)):=by simpa using mV
  have xe:MemLp (fun x=>Wt x t) 2 (f3 U):=by
   have m1:MemLp (fun x=>g8 gy gE gL (z x) t) 2 (f3 U):=by
    have h0:MemLp (fun x=>g8 gy gE gL (z x) t) (ofReal 2) (f3 U):=by
     simpa [g8,bd] using gY hUb i7 (by norm_num) nn _
      ((gJ gL).continuous_deriv (by simp)) m8 mz t
    rwa[show ofReal 2=2 by norm_num] at h0
   have m2:MemLp (fun x=>g8 gy gE gN (z x) t) 2 (f3 U):=by
    have h0:MemLp (fun x=>g8 gy gE gN (z x) t) (ofReal 2) (f3 U):=by
     simpa [g8,bd] using gY hUb i7 (by norm_num) oY _
      ((gJ gN).continuous_deriv (by simp)) m7 mz t
    rwa[show ofReal 2=2 by norm_num] at h0
   exact(m1.const_mul jn).add (m2.const_mul jm)
  have xh:MemLp (fun x=>HW x t) (ofReal p') (f3 U):=
   ((gY hUb i7 iI.symm.lt.le nn _ (gJ gL).continuous
    mg pQ t).const_smul jn).add
   ((gY hUb i7 iI.symm.lt.le oY _ (gJ gN).continuous
    mf pQ t).const_smul jm)
  have r6:Integrable (fun q:f4 n × ℝ=>Wt q.1 t*(k (t-q.2)*z q.1 q.2))
    ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
   have h2:(2:ℝ).HolderConjugate 2:=by rw[eu];norm_num
   have Bw:Integrable (fun x=>‖Wt x t‖^(2:ℝ)) (volume.restrict U):=gI cu (show MemLp (fun x=>Wt x t) (ofReal 2) _ by simpa using xe)
   have _:gb (volume.restrict (Ioo gy gE)):=⟨by simp[Real.volume_Ioo]⟩
   have _:gb (volume.restrict U):=⟨by simpa using hUb.measure_lt_top⟩
   have uh:Integrable (fun q:f4 n × ℝ=>Kc*(‖Wt q.1 t‖^(2:ℝ)/2+‖z q.1 q.2‖^(2:ℝ)/2))
     ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=
    (((Bw.div_const 2).comp_fst _).add (my.div_const 2)).const_mul Kc
   exact uh.mono'
    ((xe.aestronglyMeasurable.comp_fst).mul
     (((qg.comp (continuous_const.sub bh)).aestronglyMeasurable).mul
      pc))
    (ac _ (fun q=>by
     simp only[Y,bU]
     calc
       |Wt q.1 t| * (|k (t-q.2)| * |z q.1 q.2|)=|k (t-q.2)| * (‖Wt q.1 t‖*‖z q.1 q.2‖):=by simp[Real.norm_eq_abs];ring
      _≤Kc*(‖Wt q.1 t‖^(2:ℝ)/2+‖z q.1 q.2‖^(2:ℝ)/2):=
        bL (wR _) (jz (l _) (l _) h2)
         (by positivity) EZ.le))
  have r5:Integrable (fun q:f4 n × ℝ=>inner ℝ (HW q.1 t) (k (t-q.2)•dz q.1 q.2))
    ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
   have BN:=gI iI.symm.pos xh
   have Bd:Integrable (fun q:f4 n × ℝ=>‖dz q.1 q.2‖^p)
     ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=by
    rw[ag U (Ioo gy gE)];exact gI gV th.2.1
   have _:gb (volume.restrict (Ioo gy gE)):=⟨by simp[Real.volume_Ioo]⟩
   have _:gb (volume.restrict U):=⟨by simpa using hUb.measure_lt_top⟩
   have uh:Integrable (fun q:f4 n × ℝ=>Kc*(‖HW q.1 t‖^p'/p'+‖dz q.1 q.2‖^p/p))
     ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=
    (((BN.div_const p').comp_fst _).add (Bd.div_const p)).const_mul Kc
   have y2:gl (fun q:f4 n × ℝ=>k (t-q.2)•dz q.1 q.2)
     ((volume.restrict U).prod (volume.restrict (Ioo gy gE))):=
    ((qg.comp (continuous_const.sub bh)).aestronglyMeasurable).smul
     mJ.aestronglyMeasurable
   exact uh.mono' (kO xh.aestronglyMeasurable.comp_fst y2)
    (ac _ (fun q=>by
     rw[Y];refine(aO _ _).trans ?_
     rw[a4,Y]
     calc
       ‖HW q.1 t‖*(|k (t-q.2)| * ‖dz q.1 q.2‖)=|k (t-q.2)| * (‖HW q.1 t‖*‖dz q.1 q.2‖):=by ring
      _≤Kc*(‖HW q.1 t‖^p'/p'+‖dz q.1 q.2‖^p/p):=
        bL (wR _) (jz (l _) (l _) iI.symm)
         (by positivity) EZ.le))
  have heq1:(∫ x in U,Wt x t*W x t)=∫ τ in Ioo gy gE,k (t - τ)*∫ x in U,Wt x t*z x τ:=by
   have hl:(∫ x in U,Wt x t*W x t)=∫ x in U,∫ τ in Ioo gy gE,Wt x t*(k (t - τ)*z x τ):=by
    refine aq ?_
    filter_upwards[uy] with x hx
    rw[(hx t).1,← al]
   rw[hl,← cM _ r6,bj _ r6];refine aq (ac _ (fun τ=>?_))
   exact(aq (ac _ fun x=>show Wt x t*(k (t - τ)*z x τ)=k (t - τ)*(Wt x t*z x τ) by ring)).trans (al _ _)
  have heq2:(∫ x in U,inner ℝ (HW x t) (dW x t))=∫ τ in Ioo gy gE,k (t - τ)*∫ x in U,inner ℝ (HW x t) (dz x τ):=by
   have hl:(∫ x in U,inner ℝ (HW x t) (dW x t))=∫ x in U,∫ τ in Ioo gy gE,inner ℝ (HW x t) (k (t - τ)•dz x τ):=by
    refine aq ?_
    filter_upwards[mJ.prod_right_ae] with x hxi
    have h1:Integrable (fun τ=>gQ gL (t - τ)•dz x τ)
      (volume.restrict (Ioo gy gE)):=
     (hxi.norm.const_mul pO).mono'
      (((gJ gL).continuous.comp
       (continuous_const.sub aZ)).aestronglyMeasurable.smul
       hxi.aestronglyMeasurable)
      (ac _ (fun τ=>by
       rw[a4,Y];exact aa (mg _) (l _)))
    have h2:Integrable (fun τ=>gQ gN (t - τ)•dz x τ)
      (volume.restrict (Ioo gy gE)):=
     (hxi.norm.const_mul wj).mono'
      (((gJ gN).continuous.comp
       (continuous_const.sub aZ)).aestronglyMeasurable.smul
       hxi.aestronglyMeasurable)
      (ac _ (fun τ=>by
       rw[a4,Y];exact aa (mf _) (l _)))
    have yV:dW x t=∫ τ in Ioo gy gE,k (t - τ)•dz x τ:=by
     simp only[dW,gP,← integral_smul];have i1:Integrable (fun τ=>jn•(gQ gL (t - τ)•dz x τ)) (volume.restrict (Ioo gy gE)):=h1.smul jn
     have i2:Integrable (fun τ=>jm•(gQ gN (t - τ)•dz x τ)) (volume.restrict (Ioo gy gE)):=h2.smul jm
     rw[← aP i1 i2];exact aq (ac _ fun τ=>by simp[k,add_smul,mul_smul])
    rw[yV]
    exact((innerSL ℝ (HW x t)).integral_comp_comm
     (((h1.smul jn).add (h2.smul jm)).congr (ac _ (fun τ=>by
      simp[k,add_smul,mul_smul])))).symm
   rw[hl,← cM _ r5,bj _ r5];refine aq (ac _ (fun τ=>?_))
   exact(aq (ac _ fun x=>show inner ℝ (HW x t) (k (t - τ)•dz x τ)=k (t - τ)*inner ℝ (HW x t) (dz x τ) from aB _ _ _)).trans (al _ _)
  rw[heq1,heq2,← aP
   (r6.integral_prod_right.congr (ac _ (fun τ=>by
    exact(aq (ac _ fun x=>show Wt x t*(k (t - τ)*z x τ)=k (t - τ)*(Wt x t*z x τ) by ring)).trans (al _ _))))
   (r5.integral_prod_right.congr (ac _ (fun τ=>by
    exact(aq (ac _ fun x=>show inner ℝ (HW x t) (k (t - τ)•dz x τ)=k (t - τ)*inner ℝ (HW x t) (dz x τ) from aB _ _ _)).trans (al _ _))))]
  refine co ?_
  filter_upwards[th.2.2,sh,r6.prod_left_ae,r5.prod_left_ae]
   with τ uY xA _ _
  have x6:=jV hp hUb og i7 mV pQ mc gL h1a zn uY xA;have x5:=jV hp hUb og i7 mV pQ mc gN Fk zl uY xA;rw[← fK]
  suffices h0:(∫ x in U,Wt x t*z x τ)+(∫ x in U,inner ℝ (HW x t) (dz x τ))=0 by
   rw[h0,cB];rfl
  have h2c:(2:ℝ).HolderConjugate 2:=by rw[eu];norm_num
  have mz:MemLp (uncurry z) (ofReal 2)
    (volume.restrict (U×ˢIoo gy gE)):=by simpa using mV
  have zS:∀ g:f4 n→ℝ,MemLp g (ofReal 2) (f3 U)→Integrable (fun x=>g x*z x τ) (volume.restrict U):=fun g kU=>by
   have wt:MemLp (fun x=>z x τ) (ofReal 2) (f3 U):=by
    simpa using xA
   exact(((gI cu kU).div_const 2).add
    ((gI cu wt).div_const 2)).mono'
    (kU.aestronglyMeasurable.mul wt.aestronglyMeasurable)
    (ac _ (fun x=>by
     rw[Y,bU];exact jz (aN _) (aN _) h2c))
  have zR:∀ g:f4 n→f4 n,MemLp g (ofReal p') (f3 U)→Integrable (fun x=>inner ℝ (g x) (dz x τ)) (volume.restrict U):=fun g kU =>
   (((gI iI.symm.pos kU).div_const p').add
    ((gI gV uY.2.1).div_const p)).mono'
    ((@ks _ n _ _) (kU.aestronglyMeasurable.prodMk uY.2.1.aestronglyMeasurable))
    (ac _ (fun x=>(aO _ _).trans
     (jz (l _) (l _) iI.symm)))
  have m1:=zS _ (by
   have h0:MemLp (fun x=>g8 gy gE gL (z x) t) (ofReal 2) (f3 U):=by
    simpa [g8,bd] using (gY hUb i7 (by norm_num) nn _ ((gJ gL).continuous_deriv (by simp)) m8 mz t)
   exact h0)
  have m2:=zS _ (by
   have h0:MemLp (fun x=>g8 gy gE gN (z x) t) (ofReal 2) (f3 U):=by
    simpa [g8,bd] using (gY hUb i7 (by norm_num) oY _ ((gJ gN).continuous_deriv (by simp)) m7 mz t)
   exact h0)
  have n1:=zR _ (gY hUb i7 iI.symm.lt.le nn _
   (gJ gL).continuous mg pQ t)
  have n2:=zR _ (gY hUb i7 iI.symm.lt.le oY _
   (gJ gN).continuous mf pQ t)
  have e1:(∫ x in U,Wt x t*z x τ)=
    jn*(∫ x in U,g8 gy gE gL (z x) t*z x τ)+jm*(∫ x in U,g8 gy gE gN (z x) t*z x τ):=by
   simp_rw[Wt,add_mul,cx]
   rw[aP (m1.const_mul jn) (m2.const_mul jm),al,al]
  have e2:(∫ x in U,inner ℝ (HW x t) (dz x τ))=
    jn*(∫ x in U,inner ℝ (gP gy gE gL (H x) t) (dz x τ))+jm*(∫ x in U,inner ℝ (gP gy gE gN (H x) t) (dz x τ)):=by
   simp_rw[HW,ef,aW]
   have n1':Integrable (fun x=>inner ℝ (gP gy gE gL (H x) t) (dz x τ))
     (volume.restrict U):=n1
   have n2':Integrable (fun x=>inner ℝ (gP gy gE gN (H x) t) (dz x τ))
     (volume.restrict U):=n2
   rw[aP (n1'.const_mul jn) (n2'.const_mul jm),al,al]
  have nl:(jn*(∫ x in U,g8 gy gE gL (z x) t*z x τ)+jm*(∫ x in U,g8 gy gE gN (z x) t*z x τ))+
    (jn*(∫ x in U,inner ℝ (gP gy gE gL (H x) t) (dz x τ))+jm*(∫ x in U,inner ℝ (gP gy gE gN (H x) t) (dz x τ)))=
    jn*((∫ x in U,g8 gy gE gL (z x) t*z x τ)+(∫ x in U,inner ℝ (gP gy gE gL (H x) t) (dz x τ)))+
    jm*((∫ x in U,g8 gy gE gN (z x) t*z x τ)+(∫ x in U,inner ℝ (gP gy gE gN (H x) t) (dz x τ))):=by ring
  rw[e1,e2,nl,x6,x5,cB,cB,cv]
 have uE:∀ t:ℝ,HasDerivAt (fun s=>(1/2:ℝ)*∫ x in U,(W x s)^2)
   (∫ x in U,Wt x t*W x t) t:=by
  intro t;let F:ℝ→f4 n→ℝ:=fun s x=>(1/2:ℝ)*(W x s)^2
  let F':ℝ→f4 n→ℝ:=fun s x=>Wt x s*W x s
  let bound:f4 n→ℝ:=fun x=>Kc^2*(∫ τ in Ioo gy gE,|z x τ|)^2
  have me:Integrable bound (volume.restrict U):=by
   set L:ℝ:=gE-gy;have hL:0<L:=sub_pos.mpr i7
   refine((my.integral_prod_left).const_mul (Kc^2*L)).mono'
    (((j0.norm.aestronglyMeasurable.integral_prod_right').pow 2).const_mul (Kc^2))
    ?_
   filter_upwards[j0.prod_right_ae,my.prod_right_ae] with x hx1 hx2
   rw[ak (by positivity)]
   dsimp only[bound]
   have rX:(∫ τ in Ioo gy gE,|z x τ|)^2≤L*∫ τ in Ioo gy gE,‖z x τ‖^(2:ℝ):=by
    let ν:Measure ℝ:=(ofReal L⁻¹)•volume.restrict (Ioo gy gE)
    have _:gc ν:=⟨by
     rw[Measure.smul_apply,aV,aM,bd,← ci (inv_nonneg.mpr hL.le),fp hL.ne',dj]⟩
    have hj:=(convexOn_rpow (by norm_num:(1:ℝ)≤2)).map_integral_le (μ:=ν)
     (continuousOn_id.rpow_const (fun _ _=>Or.inr (by norm_num))) isClosed_Ici
     (ac _ (fun _=>l _))
     (hx1.norm.smul_measure ae)
     (hx2.smul_measure ae)
    simp only[ν,eS,ad (inv_nonneg.mpr hL.le),bd,aK,Y] at hj ⊢;have hj':(L⁻¹*∫ τ in Ioo gy gE,|z x τ|)^2≤L⁻¹*∫ τ in Ioo gy gE,|z x τ|^2:=hj;have:=O hj' (aG L);have yq:L^2*(L⁻¹*∫ τ in Ioo gy gE,|z x τ|)^2=(∫ τ in Ioo gy gE,|z x τ|)^2:=by field_simp[hL.ne']
    have qP:L^2*(L⁻¹*∫ τ in Ioo gy gE,|z x τ|^2)=L*∫ τ in Ioo gy gE,|z x τ|^2:=by field_simp[hL.ne']
    rw[yq,qP] at this;exact this
   calc
     Kc^2*(∫ τ in Ioo gy gE,|z x τ|)^2≤Kc^2*(L*∫ τ in Ioo gy gE,‖z x τ‖^(2:ℝ)):=O rX (aG Kc)
    _=Kc^2*L*∫ τ in Ioo gy gE,‖z x τ‖^(2:ℝ):=by ring
  have mz:MemLp (uncurry z) (ofReal 2)
    (volume.restrict (U×ˢIoo gy gE)):=by simpa using mV
  have BW:ofReal 2=(2:ENNReal):=by norm_num
  have EJ:∀ s,MemLp (fun x=>W x s) 2 (f3 U):=fun s=>by
   have m1:=gY hUb i7 (by norm_num) nn (gQ gL)
    (gJ gL).continuous mg mz s
   have m2:=gY hUb i7 (by norm_num) oY (gQ gN)
    (gJ gN).continuous mf mz s
   rw[BW] at m1 m2;simp only[bd] at m1 m2;exact(m1.const_mul jn).add (m2.const_mul jm)
  have EI:∀ s,gl (fun x=>Wt x s) (volume.restrict U):=fun s=>by
   have m1:=gY hUb i7 (by norm_num) nn (deriv (gQ gL))
    ((gJ gL).continuous_deriv (by simp)) m8 mz s
   have m2:=gY hUb i7 (by norm_num) oY (deriv (gQ gN))
    ((gJ gN).continuous_deriv (by simp)) m7 mz s
   rw[BW] at m1 m2;simp only[bd] at m1 m2;exact((m1.const_mul jn).add (m2.const_mul jm)).aestronglyMeasurable
  have nm:∀ᵐ x ∂(f3 U),(∀ s,HasDerivAt (W x) (Wt x s) s)∧(∀ s,‖F' s x‖≤bound x):=by
   filter_upwards[uy,j0.prod_right_ae] with x hx hxi
   have EK:∀ s,|W x s|≤Kc*∫ τ in Ioo gy gE,|z x τ|:=fun s=>by
    rw[(hx s).1]
    calc
      |∫ τ in Ioo gy gE,k (s - τ)*z x τ|≤∫ τ in Ioo gy gE,|k (s - τ)*z x τ|:=cH
     _≤∫ τ in Ioo gy gE,Kc * |z x τ|:=by
       refine aR ?_ (hxi.norm.const_mul Kc) (fun τ=>?_)
       ·exact(hxi.norm.const_mul Kc).mono'
         (((qg.comp (continuous_const.sub aZ)).aestronglyMeasurable.mul
          hxi.aestronglyMeasurable).norm)
         (ac _ (fun τ=>by
          simp only[Y,abs_abs,bU];exact aa (wR _) (aN _)))
       ·rw[bU];exact aa (wR _) (aN _)
     _=Kc*∫ τ in Ioo gy gE,|z x τ|:=al _ _
   have Bv:∀ s,|Wt x s|≤Kc*∫ τ in Ioo gy gE,|z x τ|:=fun s=>by
    rw[(hx s).2]
    calc
      |∫ τ in Ioo gy gE,kd (s - τ)*z x τ|≤∫ τ in Ioo gy gE,|kd (s - τ)*z x τ|:=cH
     _≤∫ τ in Ioo gy gE,Kc * |z x τ|:=by
       refine aR ?_ (hxi.norm.const_mul Kc) (fun τ=>?_)
       ·exact(hxi.norm.const_mul Kc).mono'
         (((AU.comp (continuous_const.sub aZ)).aestronglyMeasurable.mul
          hxi.aestronglyMeasurable).norm)
         (ac _ (fun τ=>by
          simp only[Y,abs_abs,bU];exact aa (yr _) (aN _)))
       ·rw[bU];exact aa (yr _) (aN _)
     _=Kc*∫ τ in Ioo gy gE,|z x τ|:=al _ _
   refine⟨fun s=>?_,fun s=>?_⟩
   ·have hd:=(cT
     (μ:=volume.restrict (Ioo gy gE))
     (F:=fun u τ=>k (u - τ)*z x τ)
     (F':=fun u τ=>kd (u - τ)*z x τ)
     (bound:=fun τ=>Kc * |z x τ|)
     (b1 s aU)
     (Eventually.of_forall (fun u =>
      ((qg.comp (continuous_const.sub aZ)).aestronglyMeasurable).mul
       hxi.aestronglyMeasurable))
     ((hxi.norm.const_mul Kc).mono'
      (((qg.comp (continuous_const.sub aZ)).aestronglyMeasurable).mul
       hxi.aestronglyMeasurable)
      (ac _ (fun τ=>by
       simp only[Y,bU];exact aa (wR _) (aN _))))
     (((AU.comp (continuous_const.sub aZ)).aestronglyMeasurable).mul
      hxi.aestronglyMeasurable)
     (ac _ (fun τ u _=>by
      simp only[Y,bU];exact aa (yr _) (aN _)))
     (hxi.norm.const_mul Kc)
     (ac _ (fun τ u _=>by
      have h1:HasDerivAt (fun v=>k (v - τ)) (kd (u - τ)) u:=by
       exact(HasDerivAt.comp u (sy (u - τ)) ((ce u).sub_const τ)).congr_deriv (d6 _)
      exact h1.mul_const (z x τ)))).2
    rw[← (hx s).2] at hd;exact hd.congr_of_eventuallyEq (Eventually.of_forall (fun u=>(hx u).1))
   ·dsimp only[F',bound]
    rw[Y,bU]
    calc
      |Wt x s| * |W x s|≤(Kc*∫ τ in Ioo gy gE,|z x τ|)*(Kc*∫ τ in Ioo gy gE,|z x τ|):=
       bL (Bv s) (EK s) (aN _)
        (aF EZ.le (ao (fun _=>aN _)))
     _=Kc^2*(∫ τ in Ioo gy gE,|z x τ|)^2:=by ring
  have hdF:=(cT
   (μ:=volume.restrict U) (F:=F) (F':=F') (bound:=bound)
   (b1 t aU)
   (Eventually.of_forall (fun s=>((EJ s).aestronglyMeasurable.pow 2).const_mul (1/2)))
   ((((EJ t).integrable_norm_pow en).congr (ac _ fun x=>by dsimp only;rw[Y,cJ])).const_mul (1/2))
   ((EI t).mul (EJ t).aestronglyMeasurable)
   (by filter_upwards[nm] with x hx s _;exact hx.2 s)
   me
   (by
     filter_upwards[nm] with x hx s _
     have h1:=((hx.1 s).pow 2).const_mul (1/2:ℝ);exact h1.congr_deriv (by dsimp only[F'];ring))).2
  have D0:(fun s=>∫ x in U,F s x)=fun s=>(1/2:ℝ)*∫ x in U,(W x s)^2:=by
   ext s;exact al (1/2:ℝ) _
  rwa[D0] at hdF
 have za:Integrable (fun q:f4 n × ℝ=>inner ℝ (HW q.1 q.2) (dW q.1 q.2))
   (volume.restrict (U×ˢIoo a b)):=by
  have ii:U×ˢIoo a b⊆U×ˢIoo gy gE :=
   el eC (fun s hs=>⟨by linarith[hs.1,a3 hO hX],by linarith[hs.2,a3 hO hX]⟩)
  clear og mc mV uy mg m8 mf m7
  have E1:MemLp (uncurry HW) (ofReal p')
    (volume.restrict (U×ˢIoo gy gE)):=
   ((xg hO gL).const_smul jn).add ((xg hX gN).const_smul jm)
  have El:MemLp (uncurry dW) (ofReal p)
    (volume.restrict (U×ˢIoo gy gE)):=
   ((hdzmol hO gL).const_smul jn).add ((hdzmol hX gN).const_smul jm)
  have Ew:Integrable (fun q:f4 n × ℝ=>inner ℝ (HW q.1 q.2) (dW q.1 q.2))
    (volume.restrict (U×ˢIoo gy gE)):=nR hp E1 El
  exact Ew.mono_measure (ar ii le_rfl)
 have ux:IntervalIntegrable (fun t=>∫ x in U,Wt x t*W x t) volume a b:=by
  rw[intervalIntegrable_iff_integrableOn_Ioo_of_le oJ]
  have pq:Integrable (fun q:f4 n × ℝ=>inner ℝ (HW q.1 q.2) (dW q.1 q.2))
    ((volume.restrict U).prod (volume.restrict (Ioo a b))):=by
   rwa[ag U _]
  exact(pq.integral_prod_right.neg).congr
   ((cX ap).mono (fun t ht=>by
    have:=n0 t (by linarith[ht.1]) (by linarith[ht.2])
    change -(∫ x in U,inner ℝ (HW x t) (dW x t))=∫ x in U,Wt x t*W x t;linarith))
 have yH:=cf (a:=a) (b:=b)
  (fun t _=>uE t) ux
 have hiv:(∫ t in a..b,∫ x in U,Wt x t*W x t)=- ∫ q in U×ˢIoo a b,inner ℝ (HW q.1 q.2) (dW q.1 q.2):=by
  rw[bY oJ,fH]
  have rg:(∫ t in Ioo a b,∫ x in U,Wt x t*W x t)=∫ t in Ioo a b,- ∫ x in U,inner ℝ (HW x t) (dW x t):=
   bn ap (fun t ht=>by
    linarith[n0 t (by linarith[ht.1]) (by linarith[ht.2])])
  have pq:Integrable (fun q:f4 n × ℝ=>inner ℝ (HW q.1 q.2) (dW q.1 q.2))
    ((volume.restrict U).prod (volume.restrict (Ioo a b))):=by
   rwa[ag U _]
  rw[rg,eJ,← bj _ pq,(ag U _),← bF]
 linarith
end P3B
namespace P3C
open P3B
lemma jw {α:Type*} [f8 α] {μ:Measure α} {f:α→ℝ}
  (hf:MemLp f 2 μ):Integrable (fun x=>(f x)^2) μ:=by
 simpa using hf.integrable_norm_pow (by norm_num:(2:ℕ)≠0)
lemma iJ {n:ℕ} {U:Set (f4 n)} {f:f4 n→ℝ}
  (hf:MemLp f 2 (f3 U)):
  (∫ x in U,(f x)^2)=(eLpNorm f 2 (f3 U)).toReal^2:=by
 have nk:Integrable (fun x=>(f x)^2) (volume.restrict U):=jw hf
 have ku:0≤∫ x in U,(f x)^2:=ao (fun _=>aG _)
 have j2:(∫⁻ x in U,‖f x‖ₑ^(2:ℝ))=ofReal (∫ x in U,(f x)^2):=by
  rw[aA nk (ac _ (fun _=>aG _))]
  refine bi (fun x=>?_)
  rw[← bv (f x),av (l _),au (l _) dh,aK,Y,cJ]
 rw[az (by norm_num) (by norm_num),dZ,j2,← bN,ad ku,← cE _ 2,← af ku]
 norm_num
lemma holder_int_inner {α:Type*} {n:ℕ} [f8 α] {μ:Measure α}
  {p:ℝ} (hp:1<p) {f g:α→f4 n}
  (hf:MemLp f (ofReal (p/(p-1))) μ) (hg:MemLp g (ofReal p) μ):
  Integrable (fun x=>inner ℝ (f x) (g x)) μ ∧
   |∫ x,inner ℝ (f x) (g x) ∂μ| ≤
    (∫ x,‖f x‖^(p/(p-1)) ∂μ)^(1/(p/(p-1)))*(∫ x,‖g x‖^p ∂μ)^(1/p):=by
 set p':ℝ:=p/(p-1);have gV:0<p:=zero_lt_one.trans hp
 have iI:p'.HolderConjugate p:=(Real.holderConjugate_iff.mpr
  ⟨hp,by simp only[p'];field_simp[show p-1≠0 by linarith,gV.ne'];ring⟩).symm
 have h1:Integrable (fun x=>‖f x‖^p') μ:=by
  simpa [ad iI.pos.le] using
   hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr iI.pos) ae
 have h2:Integrable (fun x=>‖g x‖^p) μ:=by
  simpa [ad gV.le] using
   hg.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr gV) ae
 have lp:Integrable (fun x=>‖f x‖*‖g x‖) μ :=
  ((h1.div_const p').add (h2.div_const p)).mono'
   (hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm)
   (ac _ (fun x=>by
    rw[ak (aF (l _) (l _))]
    have h:=a8 (w₁:=1/p') (w₂:=1/p)
     (p₁:=‖f x‖^p') (p₂:=‖g x‖^p) (by positivity) (by positivity)
     (by positivity) (by positivity) (by simpa [dp] using iI.inv_add_inv_eq_one)
    rwa[← af (l _),← af (l _),aw iI.pos.ne',aw gV.ne',ay,ay,br,br] at h))
 have hi:Integrable (fun x=>inner ℝ (f x) (g x)) μ :=
  lp.mono' ((@dd ℝ (f4 n) _ _ _).comp_aestronglyMeasurable
   (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
   (ac _ (fun x=>aO _ _))
 exact⟨hi,(abs_integral_le_integral_abs.trans
  (aR hi.abs lp (fun _=>aO _ _))).trans
  (bG iI hf hg)⟩
lemma mu {n:ℕ} {U:Set (f4 n)} {gw gK:ℝ} (_ht:gw<gK)
  {z:f4 n→ℝ→ℝ} (hz:InC0L2 U (Icc gw gK) z)
  (hzm:gl (uncurry z) (volume.restrict (U×ˢIoo gw gK))):
  MemLp (uncurry z) 2 (volume.restrict (U×ˢIoo gw gK)):=by
 have oj:ContinuousOn (fun t=>(eLpNorm (fun x=>z x t) 2 (f3 U)).toReal)
   (Icc gw gK):=by
  intro t htI;rw[Metric.continuousWithinAt_iff];intro ε iH;obtain⟨δ,gG,jX⟩:=hz.2 t htI ε iH;refine⟨δ,gG,fun s hsI sl=>?_⟩
  rw[bp]
  have h1:eLpNorm (fun x=>z x s) 2 (f3 U)≤
    eLpNorm (fun x=>z x t) 2 (f3 U)+eLpNorm ((fun x=>z x s)-(fun x=>z x t)) 2 (f3 U):=by
   exact(bs (ac _ (fun x=>by
    show z x s=z x t+(z x s-z x t);ring))).trans_le
    (bl (hz.1 t htI).aestronglyMeasurable
     ((hz.1 s hsI).sub (hz.1 t htI)).aestronglyMeasurable b6)
  have h2:eLpNorm (fun x=>z x t) 2 (f3 U)≤
    eLpNorm (fun x=>z x s) 2 (f3 U)+eLpNorm ((fun x=>z x s)-(fun x=>z x t)) 2 (f3 U):=by
   exact(bs (ac _ (fun x=>by
    show z x t=z x s+-(z x s-z x t);ring))).trans_le
    ((bl (hz.1 s hsI).aestronglyMeasurable
     ((hz.1 s hsI).sub (hz.1 t htI)).neg.aestronglyMeasurable b6).trans
     (by rw[dy]))
  have hd:(eLpNorm ((fun x=>z x s)-(fun x=>z x t)) 2 (f3 U)).toReal<ε:=by
   have j1:=jX s hsI (by simpa [bp] using sl)
   have:=(ew ((hz.1 s hsI).sub (hz.1 t htI)).eLpNorm_lt_top.ne
    ae).mpr j1
   rwa[ad iH.le] at this
  have ha:=bz (ENNReal.add_ne_top.mpr ⟨(hz.1 t htI).eLpNorm_lt_top.ne,((hz.1 s hsI).sub (hz.1 t htI)).eLpNorm_lt_top.ne⟩) h1;have hb:=bz (ENNReal.add_ne_top.mpr ⟨(hz.1 s hsI).eLpNorm_lt_top.ne,((hz.1 s hsI).sub (hz.1 t htI)).eLpNorm_lt_top.ne⟩) h2
  rw[cz (hz.1 t htI).eLpNorm_lt_top.ne
   ((hz.1 s hsI).sub (hz.1 t htI)).eLpNorm_lt_top.ne] at ha
  rw[cz (hz.1 s hsI).eLpNorm_lt_top.ne
   ((hz.1 s hsI).sub (hz.1 t htI)).eLpNorm_lt_top.ne] at hb
  rw[abs_lt];exact⟨by linarith,by linarith⟩
 obtain⟨B,hB⟩:=isCompact_Icc.exists_bound_of_continuousOn oj;refine⟨hzm,?_⟩
 rw[az (by norm_num) (by norm_num),dZ]
 refine aX (by norm_num) ?_
 have lp:(∫⁻ q in U×ˢIoo gw gK,‖z q.1 q.2‖ₑ^(2:ℝ))≤ofReal (max B 0^2)*ofReal (gK-gw):=by
  have hma:AEMeasurable (fun q:f4 n × ℝ=>‖z q.1 q.2‖ₑ^(2:ℝ))
    ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=by
   rw[ag U (Ioo gw gK)];exact hzm.aemeasurable.enorm.pow_const (2:ℝ)
  rw[show(volume:Measure (f4 n × ℝ)).restrict (U×ˢIoo gw gK)=(volume.restrict U).prod (volume.restrict (Ioo gw gK)) from(ag U _).symm,lintegral_prod_symm _ hma]
  calc
    (∫⁻ t in Ioo gw gK,∫⁻ x in U,‖z x t‖ₑ^(2:ℝ))≤∫⁻ _ in Ioo gw gK,ofReal (max B 0^2):=by
     refine setLIntegral_mono' ap (fun t htI=>?_)
     have Dh:t∈Icc gw gK:=⟨htI.1.le,htI.2.le⟩;have oF:=iJ (hz.1 t Dh)
     have j2:(∫⁻ x in U,‖z x t‖ₑ^(2:ℝ))=ofReal (∫ x in U,(z x t)^2):=by
      rw[aA (jw (hz.1 t Dh))
       (ac _ (fun _=>aG _))]
      refine bi (fun x=>?_)
      rw[← bv (z x t),av (l _),au (l _) dh,aK,Y,cJ]
     rw[j2,oF];refine aL (bR ah ?_ 2)
     exact(cZ _).trans ((by simpa using hB t Dh:|_|≤B).trans (a3 _ _))
   _=ofReal (max B 0^2)*ofReal (gK-gw):=by
     simp[Real.volume_Ioo]
 exact(bB lp (b0 bt bt)).ne
lemma k6 {n:ℕ} {U:Set (f4 n)} (hUb:gi U) {gw gK:ℝ}
  {z:f4 n→ℝ→ℝ} (hz:InC0L2 U (Icc gw gK) z)
  (mV:MemLp (uncurry z) 2 (volume.restrict (U×ˢIoo gw gK)))
  {s:ℝ} (hs:s∈Ioo gw gK) {ε:ℝ} (iH:0<ε):
  ∃ h7:ℝ,0<h7∧∀ (δ:ℝ) (gG:0<δ),δ≤h7→gw+δ<s→s<gK - δ →
   |(∫ x in U,(gP gw gK gG (z x) s)^2) - ∫ x in U,(z x s)^2| < ε:=by
 have sN:s∈Icc gw gK:=⟨hs.1.le,hs.2.le⟩;set N0:ℝ:=(eLpNorm (fun x=>z x s) 2 (f3 U)).toReal
 set η:ℝ:=min 1 (ε/(2*N0+2));have kK:0<η:=da aU (by positivity)
 obtain⟨h7,iR,jX⟩:=hz.2 s sN η kK;refine⟨h7/2,b5 iR,fun δ gG nf hsa hsb=>?_⟩
 have tB:∀ τ:ℝ,τ∉Ioo gw gK→gQ gG (s - τ)=0:=fun τ iU=>by
  by_contra mE
  have hm:s - τ∈Metric.ball (0:ℝ) δ:=by
   have vm:Function.support (gQ gG)=Metric.ball 0 δ:=(ka gG).support_normed_eq;rwa[← vm]
  have v2:|s - τ| < δ:=by simpa [bp] using hm
  rw[abs_lt] at v2;exact iU ⟨by linarith,by linarith⟩
 have lK:∫ τ in Ioo gw gK,gQ gG (s - τ)=1:=by
  rw[bu tB,integral_sub_left_eq_self (gQ gG) volume s];exact(ka gG).integral_normed
 let ν:Measure ℝ:=(volume.restrict (Ioo gw gK)).withDensity
  (fun τ=>ofReal (gQ gG (s - τ)))
 have lJ:Measurable (fun τ=>gQ gG (s - τ)):=
  ((ka gG).contDiff_normed (n:=e)).continuous.measurable.comp
   (measurable_const.sub measurable_id)
 have ke:∀ τ,0≤gQ gG (s - τ):=fun τ=>(ka gG).nonneg_normed _
 have lr:Integrable (fun τ=>gQ gG (s - τ)) (volume.restrict (Ioo gw gK)):=
  Integrable.restrict ((((ka gG).contDiff_normed (n:=e)).continuous.integrable_of_hasCompactSupport
   (ka gG).hasCompactSupport_normed).comp_sub_left s)
 have _:gc ν:=⟨by
  simp only[ν,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ];rw[← aA lr (ac _ ke),lK,dj]⟩
 obtain⟨K,hK⟩:=(bS (a:=-δ) (b:=δ)).exists_bound_of_continuousOn
  ((ka gG).contDiff_normed (n:=e)).continuous.continuousOn
 have BL:∀ u,gQ gG u≤max K 0:=fun u=>by
  by_cases hu:u∈Icc (-δ) δ
  ·have hku:|gQ gG u|≤K:=by have:=hK u hu;rwa[Y] at this
   exact(cZ _).trans (hku.trans (a3 _ _))
  ·have h0:gQ gG u=0:=by
    by_contra mE
    have hm:u∈Metric.ball (0:ℝ) δ:=by
     have vm:Function.support (gQ gG)=Metric.ball 0 δ:=(ka gG).support_normed_eq;rwa[← vm]
    simp only[fG,bp,cY] at hm;exact hu (abs_le.mp hm.le)
   rw[h0];exact bQ _ _
 have wf:Integrable (fun q:f4 n × ℝ=>(z q.1 q.2)^2)
   ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=by
  rw[ag U (Ioo gw gK)];exact jw mV
 have lG:Integrable (fun q:f4 n × ℝ=>gQ gG (s-q.2)*(z q.1 q.2-z q.1 s)^2)
   ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=by
  have h2s:Integrable (fun q:f4 n × ℝ=>gQ gG (s-q.2)*(z q.1 s)^2)
    ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=
   ((jw (hz.1 s sN)).mul_prod lr).congr (ac _ (fun _=>cj _ _))
  have uh:Integrable (fun q:f4 n × ℝ=>2*(max K 0*(z q.1 q.2)^2+gQ gG (s-q.2)*(z q.1 s)^2))
    ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=
   ((wf.const_mul (max K 0)).add h2s).const_mul 2
  have te:gl (uncurry z)
    ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=by
   rw[ag U (Ioo gw gK)];exact mV.aestronglyMeasurable
  have z9:gl (fun q:f4 n × ℝ=>z q.1 s)
    ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=
   (hz.1 s sN).aestronglyMeasurable.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst
  refine uh.mono'
   ((lJ.comp bZ).aestronglyMeasurable.mul ((te.sub z9).pow 2))
   (ac _ (fun q=>by
    rw[ak (aF (ke _) (aG _))]
    have oF:(z q.1 q.2-z q.1 s)^2≤2*(z q.1 q.2)^2+2*(z q.1 s)^2:=by
     nlinarith[aG (z q.1 q.2+z q.1 s)]
    have AX:gQ gG (s-q.2)*(z q.1 q.2)^2≤max K 0*(z q.1 q.2)^2:=aa (BL _) (aG _);have DO:=O oF (ke q.2)
    calc
      gQ gG (s-q.2)*(z q.1 q.2-z q.1 s)^2≤gQ gG (s-q.2)*(2*(z q.1 q.2)^2+2*(z q.1 s)^2):=DO
     _=2*(gQ gG (s-q.2)*(z q.1 q.2)^2+gQ gG (s-q.2)*(z q.1 s)^2):=by ring
     _≤2*(max K 0*(z q.1 q.2)^2+gQ gG (s-q.2)*(z q.1 s)^2):=by linarith[AX]))
 have tO:∀ᵐ x ∂(f3 U),
   (gP gw gK gG (z x) s-z x s)^2≤∫ τ in Ioo gw gK,gQ gG (s - τ)*(z x τ - z x s)^2:=by
  have Ab:Integrable (uncurry z)
    ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=by
   have _:gb (volume.restrict (U×ˢIoo gw gK)):=
    ⟨by
      rw[aV,show(volume:Measure (f4 n × ℝ)) (U×ˢIoo gw gK)=volume U*volume (Ioo gw gK) from cF U _]
      exact b0 hUb.measure_lt_top (by simp[Real.volume_Ioo])⟩
   rw[ag U (Ioo gw gK)];exact mV.integrable b6
  filter_upwards[Ab.prod_right_ae,lG.prod_right_ae] with x tf hxd
  have ii:gP gw gK gG (z x) s-z x s=∫ τ in Ioo gw gK,gQ gG (s - τ)*(z x τ - z x s):=by
   have h1x:Integrable (fun τ=>gQ gG (s - τ)*z x τ) (volume.restrict (Ioo gw gK)):=
    (tf.abs.const_mul (max K 0)).mono'
     (lJ.aestronglyMeasurable.mul tf.aestronglyMeasurable)
     (ac _ (fun τ=>by
      simp only[Y,bU,ba (ke τ)];exact aa (BL _) (aN _)))
   have h2x:Integrable (fun τ=>gQ gG (s - τ)*z x s) (volume.restrict (Ioo gw gK)):=lr.mul_const (z x s)
   have Ac:z x s=∫ τ in Ioo gw gK,gQ gG (s - τ)*z x s:=by
    rw[di,lK,c7]
   conv_lhs=>rw[Ac]
   simp only[gP,bd];rw[← aJ h1x h2x];congr 1;ext τ;ring
  rw[ii]
  have zm:Integrable (fun τ=>gQ gG (s - τ) * |z x τ - z x s|)
    (volume.restrict (Ioo gw gK)):=
   (lr.add hxd).mono'
    (lJ.aestronglyMeasurable.mul
     (tf.aestronglyMeasurable.sub fY).norm)
    (ac _ (fun τ=>by
     rw[ak (aF (ke τ) (aN _))]
     have zn:|z x τ - z x s|≤1+(z x τ - z x s)^2:=by
      nlinarith[aG (|z x τ - z x s| - 1),cJ (z x τ - z x s)]
     have zl:=O zn (ke τ)
     calc
      gQ gG (s - τ) * |z x τ - z x s|≤gQ gG (s - τ)*(1+(z x τ - z x s)^2):=zl
      _=gQ gG (s - τ)+gQ gG (s - τ)*(z x τ - z x s)^2:=by ring))
  set A:ℝ:=∫ τ in Ioo gw gK,gQ gG (s - τ) * |z x τ - z x s|;set B:ℝ:=∫ τ in Ioo gw gK,gQ gG (s - τ)*(z x τ - z x s)^2
  have nh:∀ lB:ℝ,0≤lB^2-2*lB*A+B:=fun lB=>by
   have hi:Integrable (fun τ=>gQ gG (s - τ)*(lB - |z x τ - z x s|)^2)
     (volume.restrict (Ioo gw gK)):=by
    have heq:(fun τ=>gQ gG (s - τ)*(lB - |z x τ - z x s|)^2)=
      fun τ=>lB^2*gQ gG (s - τ) -
       2*lB*(gQ gG (s - τ) * |z x τ - z x s|)+
       gQ gG (s - τ)*(z x τ - z x s)^2:=by
     ext τ;rw[sub_sq,cJ];ring
    rw[heq];exact((lr.const_mul _).sub (zm.const_mul _)).add hxd
   have ku:0≤∫ τ in Ioo gw gK,gQ gG (s - τ)*(lB - |z x τ - z x s|)^2:=ao (fun τ=>aF (ke _) (aG _))
   have ve:(∫ τ in Ioo gw gK,gQ gG (s - τ)*(lB - |z x τ - z x s|)^2)=lB^2-2*lB*A+B:=by
    have heq:(fun τ=>gQ gG (s - τ)*(lB - |z x τ - z x s|)^2)=
      fun τ=>lB^2*gQ gG (s - τ) -
       2*lB*(gQ gG (s - τ) * |z x τ - z x s|)+
       gQ gG (s - τ)*(z x τ - z x s)^2:=by
     ext τ;rw[sub_sq,cJ];ring
    have ia:=aP ((lr.const_mul (lB^2)).sub (zm.const_mul (2*lB))) hxd;have ib:=aJ (lr.const_mul (lB^2)) (zm.const_mul (2*lB));dsimp only[Pi.add_apply,Pi.sub_apply] at ia ib;rw[heq,ia,ib,al,al,lK,d6]
   linarith
  have Fg:A^2≤B:=by have:=nh A;linarith
  have v1:|∫ τ in Ioo gw gK,gQ gG (s - τ)*(z x τ - z x s)|≤A :=
   abs_integral_le_integral_abs.trans (a6 (by
    congr 1;ext τ;rw[bU,ba (ke τ)]))
  exact(cJ _).symm.le.trans ((bR (aN _) v1 2).trans Fg)
 have n8:MemLp (fun x=>gP gw gK gG (z x) s) 2 (f3 U):=by
  have jZ:MemLp (fun x=>gP gw gK gG (z x) s-z x s) 2 (f3 U):=by
   have j5:gl (fun x=>gP gw gK gG (z x) s) (volume.restrict U):=by
    have te:gl (uncurry z)
      ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=by
     rw[ag U (Ioo gw gK)];exact mV.aestronglyMeasurable
    exact(((lJ.comp bZ).aestronglyMeasurable).smul te).integral_prod_right'
   refine⟨j5.sub (hz.1 s sN).aestronglyMeasurable,?_⟩
   rw[az (by norm_num) (by norm_num),dZ]
   refine aX (by norm_num) ?_
   have hi:Integrable (fun x=>(gP gw gK gG (z x) s-z x s)^2) (volume.restrict U):=
    lG.integral_prod_left.mono'
     ((j5.sub (hz.1 s sN).aestronglyMeasurable).pow 2)
     (tO.mono (fun x hx=>by rwa[ak (aG _)]))
   have ol:(∫⁻ x in U,‖gP gw gK gG (z x) s-z x s‖ₑ^(2:ℝ))=∫⁻ x in U,‖(gP gw gK gG (z x) s-z x s)^2‖ₑ :=
    bi (fun x=>by
     rw[← bv,av (l _),av (aG _),au (l _) dh,aK,Y,cJ])
   exact(cC ol hi.2).ne
  exact(jZ.add (hz.1 s sN)).ae_eq (ac _ (fun x=>by simp))
 have jZ:MemLp (fun x=>gP gw gK gG (z x) s-z x s) 2 (f3 U):=n8.sub (hz.1 s sN)
 have Bh:(∫ x in U,(gP gw gK gG (z x) s-z x s)^2)≤η^2:=by
  calc
    (∫ x in U,(gP gw gK gG (z x) s-z x s)^2)≤∫ x in U,∫ τ in Ioo gw gK,gQ gG (s - τ)*(z x τ - z x s)^2:=dc (jw jZ) lG.integral_prod_left tO
   _=∫ τ in Ioo gw gK,gQ gG (s - τ)*∫ x in U,(z x τ - z x s)^2:=by
     rw[← cM _ lG,bj _ lG];exact aq (ac _ (fun τ=>al (gQ gG (s - τ)) _))
   _≤∫ τ in Ioo gw gK,gQ gG (s - τ)*η^2:=by
     refine aR
      (lG.integral_prod_right.congr (ac _ (fun τ=>al (gQ gG (s - τ)) _)))
      (lr.mul_const (η^2)) (fun τ=>?_)
     by_cases h0:gQ gG (s - τ)=0
     ·simp[h0]
     ·have hm:s - τ∈Metric.ball (0:ℝ) δ:=by
       have vm:Function.support (gQ gG)=Metric.ball 0 δ:=(ka gG).support_normed_eq;rwa[← vm]
      have j1:|τ - s| < h7:=by
       have:|s - τ| < δ:=by simpa [bp] using hm
       rw[eK];linarith
      have zY:τ∈Icc gw gK:=by
       have:|s - τ| < δ:=by simpa [bp] using hm
       rw[abs_lt] at this;exact⟨by linarith,by linarith⟩
      refine O (by rw[iJ (f:=fun x=>z x τ - z x s) ((hz.1 τ zY).sub (hz.1 s sN))];exact bR ah (bO kK.le (jX τ zY j1).le) 2) (ke τ)
   _=η^2:=by rw[di,lK,c7]
 have Cm:(eLpNorm (fun x=>gP gw gK gG (z x) s-z x s) 2 (f3 U)).toReal≤η:=dN (by rwa[← iJ jZ]) kK.le
 set N1:ℝ:=(eLpNorm (fun x=>gP gw gK gG (z x) s) 2 (f3 U)).toReal
 have r2:|N1-N0|≤η:=by
  have ha:eLpNorm (fun x=>gP gw gK gG (z x) s) 2 (f3 U)≤
    eLpNorm (fun x=>z x s) 2 (f3 U)+eLpNorm (fun x=>gP gw gK gG (z x) s-z x s) 2 (f3 U):=by
   have heq:(fun x=>gP gw gK gG (z x) s)=(fun x=>z x s)+(fun x=>gP gw gK gG (z x) s-z x s):=by ext x;simp
   rw[heq];exact bl (hz.1 s sN).aestronglyMeasurable
    jZ.aestronglyMeasurable b6
  have hb:eLpNorm (fun x=>z x s) 2 (f3 U)≤
    eLpNorm (fun x=>gP gw gK gG (z x) s) 2 (f3 U)+eLpNorm (fun x=>gP gw gK gG (z x) s-z x s) 2 (f3 U):=by
   have heq:(fun x=>z x s)=(fun x=>gP gw gK gG (z x) s)+-(fun x=>gP gw gK gG (z x) s-z x s):=by
    ext x;simp
   rw[heq];refine(bl n8.aestronglyMeasurable
    jZ.neg.aestronglyMeasurable b6).trans (a6 (by rw[dy]))
  have ha':=bz (ENNReal.add_ne_top.mpr
   ⟨(hz.1 s sN).eLpNorm_lt_top.ne,jZ.eLpNorm_lt_top.ne⟩) ha
  have Bq:=bz (ENNReal.add_ne_top.mpr
   ⟨n8.eLpNorm_lt_top.ne,jZ.eLpNorm_lt_top.ne⟩) hb
  rw[cz (hz.1 s sN).eLpNorm_lt_top.ne jZ.eLpNorm_lt_top.ne] at ha';rw[cz n8.eLpNorm_lt_top.ne jZ.eLpNorm_lt_top.ne] at Bq;exact abs_le.mpr ⟨by linarith,by linarith⟩
 have EP:N1≤N0+1:=by linarith[(abs_le.mp r2).2,a7 1 (ε/(2*N0+2))]
 have e1:(∫ x in U,(gP gw gK gG (z x) s)^2)=N1^2:=iJ n8;have e0:(∫ x in U,(z x s)^2)=N0^2:=iJ (hz.1 s sN)
 have vN:|N1^2-N0^2| < ε:=by
  rw[show N1^2-N0^2=(N1-N0)*(N1+N0) by ring,bU,ba (cO ah ah)]
  have EQ:0≤N0:=ah;have h1:|N1-N0| * (N1+N0)≤η*(2*N0+1):=bL r2 (by linarith) (by positivity) kK.le
  have h2:η≤ε/(2*N0+2):=a5 _ _;have h3:η*(2*N0+1)≤(ε/(2*N0+2))*(2*N0+1):=aa h2 (by positivity)
  have h4:(ε/(2*N0+2))*(2*N0+1)<(ε/(2*N0+2))*(2*N0+2):=cn (by linarith) (c8 iH (by positivity))
  rw[c3 ε (by positivity)] at h4
  linarith
 have he:|(∫ x in U,(gP gw gK gG (z x) s)^2)-(∫ x in U,(z x s)^2)|=|N1^2-N0^2|:=dJ abs (congr_arg₂ (· - ·) e1 e0)
 exact he.trans_lt vN
end P3C
namespace P4B
open P3B
structure lN (n:ℕ) (p:ℝ) (U:Set (f4 n)):Prop where
 int_sq:∀ f:f4 n→ℝ,MemLp f 2 (f3 U)→(∫ x in U,(f x)^2)=(eLpNorm f 2 (f3 U)).toReal^2
 holder:∀ {α:Type} [f8 α] (μ:Measure α) (f g:α→f4 n),MemLp f (ofReal (p/(p-1))) μ→MemLp g (ofReal p) μ →
  Integrable (fun x=>inner ℝ (f x) (g x)) μ ∧
   |∫ x,inner ℝ (f x) (g x) ∂μ| ≤
    (∫ x,‖f x‖^(p/(p-1)) ∂μ)^(1/(p/(p-1)))*(∫ x,‖g x‖^p ∂μ)^(1/p)
 c0_mem2:∀ gw gK:ℝ,gw<gK→∀ z:f4 n→ℝ→ℝ,InC0L2 U (Icc gw gK) z→gl (uncurry z) (volume.restrict (U×ˢIoo gw gK))→MemLp (uncurry z) 2 (volume.restrict (U×ˢIoo gw gK))
 slice_lim:∀ gw gK:ℝ,∀ z:f4 n→ℝ→ℝ,InC0L2 U (Icc gw gK) z→MemLp (uncurry z) 2 (volume.restrict (U×ˢIoo gw gK))→
  ∀ s∈Ioo gw gK,∀ ε>0,∃ h7>0,∀ (δ:ℝ) (gG:0<δ),δ≤h7→gw+δ<s→s<gK - δ →
   |(∫ x in U,(gP gw gK gG (z x) s)^2) - ∫ x in U,(z x s)^2| < ε
 mol_lp_v:∀ gy gE r:ℝ,1≤r→∀ F:f4 n→ℝ→f4 n,MemLp (uncurry F) (ofReal r) (volume.restrict (U×ˢIoo gy gE))→
  (∀ (δ:ℝ) (gG:0<δ),MemLp (fun q:f4 n × ℝ=>gP gy gE gG (F q.1) q.2)
   (ofReal r) (volume.restrict (U×ˢIoo gy gE)))∧
  (∀ ε>0,∃ h7>0,∀ (δ:ℝ) (gG:0<δ),δ≤h7→(∫ q in U×ˢIoo gy gE,‖gP gy gE gG (F q.1) q.2-F q.1 q.2‖^r)<ε)
 mol_lp_s:∀ gy gE:ℝ,∀ z:f4 n→ℝ→ℝ,MemLp (uncurry z) (ofReal 2) (volume.restrict (U×ˢIoo gy gE))→
  (∀ (δ:ℝ) (gG:0<δ),MemLp (fun q:f4 n × ℝ=>gP gy gE gG (z q.1) q.2)
   (ofReal 2) (volume.restrict (U×ˢIoo gy gE)))∧
  (∀ ε>0,∃ h7>0,∀ (δ:ℝ) (gG:0<δ),δ≤h7→(∫ q in U×ˢIoo gy gE,‖gP gy gE gG (z q.1) q.2-z q.1 q.2‖^(2:ℝ))<ε)
 combo:∀ gy gE:ℝ,gy<gE→∀ (z:f4 n→ℝ→ℝ) (dz H:f4 n→ℝ→f4 n),MemLp (uncurry z) 2 (volume.restrict (U×ˢIoo gy gE))→InLpW01p p U gy gE z dz →
  MemLp (uncurry H) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gy gE))→
  (∀ φ:f4 n × ℝ→ℝ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U×ˢIoo gy gE →
   ∫ q in U×ˢIoo gy gE,(- z q.1 q.2*partialT φ q+inner ℝ (H q.1 q.2) (spatialGrad φ q))=0)→
  ∀ (jn jm hO hX a b:ℝ) (gL:0<hO) (gN:0<hX),a≤b→gy+max hO hX<a→b<gE-max hO hX →
   (1/2:ℝ)*(∫ x in U,(jn*gP gy gE gL (z x) b+jm*gP gy gE gN (z x) b)^2) -
    (1/2:ℝ)*(∫ x in U,(jn*gP gy gE gL (z x) a+jm*gP gy gE gN (z x) a)^2)+
    (∫ q in U×ˢIoo a b,inner ℝ
     (jn•gP gy gE gL (H q.1) q.2+jm•gP gy gE gN (H q.1) q.2)
     (jn•gP gy gE gL (dz q.1) q.2+jm•gP gy gE gN (dz q.1) q.2))=0
lemma lf {α:Type*} [f8 α] {μ:Measure α} {f:α→ℝ}
  (hf:MemLp f 2 μ):Integrable (fun x=>(f x)^2) μ:=by
 simpa using hf.integrable_norm_pow (by norm_num:(2:ℕ)≠0)
lemma j6 {n:ℕ} {U:Set (f4 n)} {f g:f4 n→ℝ}
  (hf:MemLp f 2 (f3 U)) (hg:MemLp g 2 (f3 U)):
  |(eLpNorm f 2 (f3 U)).toReal-(eLpNorm g 2 (f3 U)).toReal|≤(eLpNorm (f-g) 2 (f3 U)).toReal:=by
 have hd:MemLp (f-g) 2 (f3 U):=hf.sub hg
 have h1:eLpNorm f 2 (f3 U)≤eLpNorm g 2 (f3 U)+eLpNorm (f-g) 2 (f3 U):=by
  conv_lhs=>rw[show f=g+(f-g) by ext x;simp]
  exact bl hg.aestronglyMeasurable hd.aestronglyMeasurable b6
 have h2:eLpNorm g 2 (f3 U)≤eLpNorm f 2 (f3 U)+eLpNorm (f-g) 2 (f3 U):=by
  conv_lhs=>rw[show g=f+-(f-g) by ext x;simp]
  exact(bl hf.aestronglyMeasurable hd.neg.aestronglyMeasurable b6).trans
   (by rw[dy])
 have ha:=bz
  (ENNReal.add_ne_top.mpr ⟨hg.eLpNorm_lt_top.ne,hd.eLpNorm_lt_top.ne⟩) h1
 have hb:=bz
  (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne,hd.eLpNorm_lt_top.ne⟩) h2
 rw[cz hg.eLpNorm_lt_top.ne hd.eLpNorm_lt_top.ne] at ha;rw[cz hf.eLpNorm_lt_top.ne hd.eLpNorm_lt_top.ne] at hb;exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma kB {n:ℕ} {p:ℝ} (hp:1<p) {U:Set (f4 n)}
  (ctx:lN n p U) {gy gE:ℝ}
  {dz H:f4 n→ℝ→f4 n}
  (hdz:MemLp (uncurry dz) (ofReal p) (volume.restrict (U×ˢIoo gy gE)))
  (hH:MemLp (uncurry H) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gy gE)))
  {ε:ℝ} (iH:0<ε):
  ∃ h7:ℝ,0<h7∧∀ (δ:ℝ) (gG:0<δ),δ≤h7→∀ a b:ℝ,gy≤a→b≤gE →
   |(∫ q in U×ˢIoo a b,inner ℝ (gP gy gE gG (H q.1) q.2) (gP gy gE gG (dz q.1) q.2)) -
    (∫ q in U×ˢIoo a b,inner ℝ (H q.1 q.2) (dz q.1 q.2))| < ε:=by
 set p':ℝ:=p/(p-1);have gV:0<p:=zero_lt_one.trans hp;have n6:1≤p':=(one_le_div (by linarith)).mpr (by linarith)
 have hE:0<p':=aE aU n6
 have hHr:Integrable (fun q:f4 n × ℝ=>‖H q.1 q.2‖^p')
   (volume.restrict (U×ˢIoo gy gE)):=by
  simpa [uncurry,ad hE.le] using
   hH.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hE) ae
 have Eb:Integrable (fun q:f4 n × ℝ=>‖dz q.1 q.2‖^p)
   (volume.restrict (U×ˢIoo gy gE)):=by
  simpa [uncurry,ad gV.le] using
   hdz.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr gV) ae
 set NH:ℝ:=(∫ q in U×ˢIoo gy gE,‖H q.1 q.2‖^p')^(1/p')+1;set NG:ℝ:=(∫ q in U×ˢIoo gy gE,‖dz q.1 q.2‖^p)^(1/p)+1
 have hNH:0<NH:=cA
  (o (ao (fun _=>o (l _) _)) _) aU
 have Gb:0<NG:=cA
  (o (ao (fun _=>o (l _) _)) _) aU
 set wn:ℝ:=min 1 (ε/(3*NG));set xs:ℝ:=min 1 (ε/(3*(NH+1)));have z3:0<wn:=da aU (by positivity)
 have CM:0<xs:=da aU (by positivity)
 obtain⟨kf,rl⟩:=ctx.mol_lp_v gy gE p' n6 H hH;obtain⟨kg,rm⟩:=ctx.mol_lp_v gy gE p hp.le dz hdz;obtain⟨hO,gL,h1⟩:=rl (wn^p') (by positivity)
 obtain⟨hX,gN,h2⟩:=rm (xs^p) (by positivity)
 refine⟨min hO hX,da gL gN,fun δ gG nf a b ha hb=>?_⟩
 have ii:U×ˢIoo a b⊆U×ˢIoo gy gE:=el eC (Ioo_subset_Ioo ha hb);have eH:=h1 δ gG (nf.trans (a7 _ _));have eG:=h2 δ gG (nf.trans (a5 _ _));let Hm:f4 n × ℝ→f4 n:=fun q=>gP gy gE gG (H q.1) q.2
 let Gm:f4 n × ℝ→f4 n:=fun q=>gP gy gE gG (dz q.1) q.2
 have q1:=ar ii (le_refl (volume:Measure (f4 n × ℝ)));have pH:=(kf δ gG).mono_measure q1;have uQ:=hH.mono_measure q1;have BO:=(kg δ gG).mono_measure q1;have Cr:=hdz.mono_measure q1
 have jB:(∫ q in U×ˢIoo a b,inner ℝ (Hm q) (Gm q)) -
   (∫ q in U×ˢIoo a b,inner ℝ (H q.1 q.2) (dz q.1 q.2))=
   (∫ q in U×ˢIoo a b,inner ℝ (Hm q) (Gm q-dz q.1 q.2))+(∫ q in U×ˢIoo a b,inner ℝ (Hm q-H q.1 q.2) (dz q.1 q.2)):=by
  have i1:=(ctx.holder _ Hm Gm pH BO).1;have i2:=(ctx.holder _ Hm (uncurry dz) pH Cr).1;have i3:=(ctx.holder _ (uncurry H) (uncurry dz) uQ Cr).1
  have s1:(∫ q in U×ˢIoo a b,inner ℝ (Hm q) (Gm q-dz q.1 q.2))=
    (∫ q in U×ˢIoo a b,inner ℝ (Hm q) (Gm q)) -
     (∫ q in U×ˢIoo a b,inner ℝ (Hm q) (dz q.1 q.2)):=by
   simp_rw[cV];exact aJ i1 i2
  have s2:(∫ q in U×ˢIoo a b,inner ℝ (Hm q-H q.1 q.2) (dz q.1 q.2))=
    (∫ q in U×ˢIoo a b,inner ℝ (Hm q) (dz q.1 q.2)) -
     (∫ q in U×ˢIoo a b,inner ℝ (H q.1 q.2) (dz q.1 q.2)):=by
   simp_rw[bC];exact aJ i2 i3
  linarith
 have yW:(∫ q in U×ˢIoo a b,‖Hm q-H q.1 q.2‖^p')^(1/p')≤wn:=by
  have hi:Integrable (fun q=>‖Hm q-H q.1 q.2‖^p')
    (volume.restrict (U×ˢIoo gy gE)):=by
   simpa [uncurry,ad hE.le] using ((kf δ gG).sub hH).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr hE) ae
  have j3:(∫ q in U×ˢIoo a b,‖Hm q-H q.1 q.2‖^p')≤wn^p' :=
   (bJ hi (ac _ (fun _=>o (l _) _))
    (Eventually.of_forall ii)).trans eH.le
  calc
    (∫ q in U×ˢIoo a b,‖Hm q-H q.1 q.2‖^p')^(1/p')≤(wn^p')^(1/p'):=an
     (ao (fun _=>o (l _) _)) j3 (by positivity)
   _=wn:=by rw[← af z3.le,aw hE.ne',ay]
 have yX:(∫ q in U×ˢIoo a b,‖Gm q-dz q.1 q.2‖^p)^(1/p)≤xs:=by
  have hi:Integrable (fun q=>‖Gm q-dz q.1 q.2‖^p)
    (volume.restrict (U×ˢIoo gy gE)):=by
   simpa [uncurry,ad gV.le] using ((kg δ gG).sub hdz).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr gV) ae
  have j3:(∫ q in U×ˢIoo a b,‖Gm q-dz q.1 q.2‖^p)≤xs^p :=
   (bJ hi (ac _ (fun _=>o (l _) _))
    (Eventually.of_forall ii)).trans eG.le
  calc
    (∫ q in U×ˢIoo a b,‖Gm q-dz q.1 q.2‖^p)^(1/p)≤(xs^p)^(1/p):=an
     (ao (fun _=>o (l _) _)) j3 (by positivity)
   _=xs:=by rw[← af CM.le,aw gV.ne',ay]
 have zc:(∫ q in U×ˢIoo a b,‖dz q.1 q.2‖^p)^(1/p)≤NG:=by
  have j3:=bJ Eb
   (ac _ (fun _=>o (l _) _)) (Eventually.of_forall ii)
  exact(an (ao (fun _=>o (l _) _))
   j3 (by positivity)).trans (by dsimp only[NG];linarith)
 have v7:(∫ q in U×ˢIoo a b,‖Hm q‖^p')^(1/p')≤NH+1:=by
  have vC:eLpNorm Hm (ofReal p') (volume.restrict (U×ˢIoo a b))≤
    eLpNorm (uncurry H) (ofReal p') (volume.restrict (U×ˢIoo a b))+
     eLpNorm (Hm-uncurry H) (ofReal p')
      (volume.restrict (U×ˢIoo a b)):=by
   conv_lhs=>rw[show Hm=uncurry H+(Hm-uncurry H) by ext q;simp]
   exact bl uQ.aestronglyMeasurable (pH.sub uQ).aestronglyMeasurable
    (by simpa using n6)
  have Df:∀ g:f4 n × ℝ→f4 n,MemLp g (ofReal p') (volume.restrict (U×ˢIoo a b))→
    (eLpNorm g (ofReal p') (volume.restrict (U×ˢIoo a b))).toReal=(∫ q in U×ˢIoo a b,‖g q‖^p')^(1/p'):=fun g kU=>by
   have yE:Integrable (fun q=>‖g q‖^p') (volume.restrict (U×ˢIoo a b)):=by
    simpa [uncurry,ad hE.le] using
     kU.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hE) ae
   have j2:(∫⁻ q in U×ˢIoo a b,‖g q‖ₑ^p')=ofReal (∫ q in U×ˢIoo a b,‖g q‖^p'):=by
    rw[aA yE
     (ac _ (fun _=>o (l _) _))]
    refine bi (fun q=>?_)
    rw[← bv (g q),av (l _),au (l _) hE.le]
   rw[az (ENNReal.ofReal_ne_zero_iff.mpr hE)
    ae,ad hE.le,j2,← bN,
    ad (ao (fun _=>o (l _) _))]
  have mN:=bz (ENNReal.add_ne_top.mpr
   ⟨uQ.eLpNorm_lt_top.ne,(pH.sub uQ).eLpNorm_lt_top.ne⟩) vC
  rw[cz uQ.eLpNorm_lt_top.ne (pH.sub uQ).eLpNorm_lt_top.ne,Df _ pH,Df _ uQ,Df _ (pH.sub uQ)] at mN
  have E2:(∫ q in U×ˢIoo a b,‖H q.1 q.2‖^p')^(1/p')≤NH :=
   (an (ao (fun _=>o (l _) _))
    (bJ hHr (ac _ (fun _=>o (l _) _))
     (Eventually.of_forall ii)) (by positivity)).trans (by dsimp only[NH];linarith)
  have i8:wn≤1:=a7 _ _
  have htr':(∫ q in U×ˢIoo a b,‖Hm q‖^p')^(1/p')≤(∫ q in U×ˢIoo a b,‖H q.1 q.2‖^p')^(1/p')+(∫ q in U×ˢIoo a b,‖Hm q-H q.1 q.2‖^p')^(1/p'):=by
   simpa [uncurry] using mN
  linarith
 rw[jB]
 have y0:|∫ q in U×ˢIoo a b,inner ℝ (Hm q) (Gm q-dz q.1 q.2)|≤ε/3 :=
  ((ctx.holder _ Hm _ pH (BO.sub Cr)).2.trans
   (bL v7 yX
    (o (ao (fun _=>o (l _) _)) _)
    (by positivity))).trans
   (by
    calc
      (NH+1)*xs≤(NH+1)*(ε/(3*(NH+1))):=O (a5 _ _) (by positivity)
      _=ε/3:=by field_simp[show NH+1≠0 by positivity])
 have F5:|∫ q in U×ˢIoo a b,inner ℝ (Hm q-H q.1 q.2) (dz q.1 q.2)|≤ε/3 :=
  ((ctx.holder _ _ (uncurry dz) (pH.sub uQ) Cr).2.trans
   (bL yW zc
    (o (ao (fun _=>o (l _) _)) _)
    z3.le)).trans
   (by
    calc
      wn*NG≤(ε/(3*NG))*NG:=aa (a5 _ _) Gb.le
      _=ε/3:=by field_simp[Gb.ne'])
 linarith[ee (∫ q in U×ˢIoo a b,inner ℝ (Hm q) (Gm q-dz q.1 q.2))
  (∫ q in U×ˢIoo a b,inner ℝ (Hm q-H q.1 q.2) (dz q.1 q.2))]
lemma kw {n:ℕ} {p:ℝ} (hp:1<p) {U:Set (f4 n)}
  (ctx:lN n p U) {gw gK:ℝ} (ht:gw<gK)
  {z:f4 n→ℝ→ℝ} {dz H:f4 n→ℝ→f4 n}
  (hz:InC0L2 U (Icc gw gK) z)
  (sL:InLpW01p p U gw gK z dz)
  (hH:MemLp (uncurry H) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gw gK)))
  (mc:∀ φ:f4 n × ℝ→ℝ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U×ˢIoo gw gK →
   ∫ q in U×ˢIoo gw gK,(- z q.1 q.2*partialT φ q+inner ℝ (H q.1 q.2) (spatialGrad φ q))=0)
  {s:ℝ} (hs:s∈Icc gw gK):
  (1/2:ℝ)*(∫ x in U,(z x s)^2)-(1/2:ℝ)*(∫ x in U,(z x gw)^2)+(∫ q in U×ˢIoo gw s,inner ℝ (H q.1 q.2) (dz q.1 q.2))=0:=by
 have mV:=ctx.c0_mem2 gw gK ht z hz sL.1.aestronglyMeasurable
 have vH:∀ a b:ℝ,gw<a→a≤b→b<gK →
   (1/2:ℝ)*(∫ x in U,(z x b)^2)-(1/2:ℝ)*(∫ x in U,(z x a)^2)+(∫ q in U×ˢIoo a b,inner ℝ (H q.1 q.2) (dz q.1 q.2))=0:=by
  intro a b ha oJ hb;by_contra mE
  set E0:ℝ:=(1/2:ℝ)*(∫ x in U,(z x b)^2) -
   (1/2:ℝ)*(∫ x in U,(z x a)^2)+
   (∫ q in U×ˢIoo a b,inner ℝ (H q.1 q.2) (dz q.1 q.2))
  have Gg:0 < |E0|:=abs_pos.mpr mE
  obtain⟨hO,gL,h1⟩:=ctx.slice_lim gw gK z hz mV b ⟨aE ha oJ,hb⟩
   (|E0|/2) (b5 Gg)
  obtain⟨hX,gN,h2⟩:=ctx.slice_lim gw gK z hz mV a ⟨ha,bB oJ hb⟩
   (|E0|/2) (b5 Gg)
  obtain⟨zM,xE,h3⟩:=kB hp ctx sL.2.1 hH (show 0 < |E0|/3 by positivity)
  set δ:ℝ:=min (min hO hX) (min zM (min ((a-gw)/2) ((gK-b)/2)));have gG:0<δ:=da (da gL gN) (da xE (da (by linarith) (by linarith)))
  have Ej:gw+δ<a:=by
   have:δ≤(a-gw)/2:=(a5 _ _).trans ((a5 _ _).trans (a7 _ _));linarith
  have Ei:b<gK - δ:=by
   have:δ≤(gK-b)/2:=(a5 _ _).trans ((a5 _ _).trans (a5 _ _));linarith
  have nl:=ctx.combo gw gK ht z dz H mV sL hH mc 1 0 δ δ a b gG gG oJ
   (by rwa[max_self]) (by rwa[max_self])
  simp only[c7,fh,cv,ec,dS] at nl;have eb:=h1 δ gG ((a7 _ _).trans (a7 _ _)) (by linarith) Ei
  have ea:=h2 δ gG ((a7 _ _).trans (a5 _ _)) Ej (by linarith)
  have ei:=h3 δ gG ((a5 _ _).trans (a7 _ _)) a b ha.le hb.le;rw[abs_lt] at eb ea ei
  have pE:(1/2:ℝ)*(∫ x in U,(gP gw gK gG (z x) b)^2) -
    (1/2:ℝ)*(∫ x in U,(gP gw gK gG (z x) a)^2)+
    (∫ q in U×ˢIoo a b,inner ℝ (gP gw gK gG (H q.1) q.2)
     (gP gw gK gG (dz q.1) q.2))=0:=by simpa using nl
  set Mb:ℝ:=∫ x in U,(gP gw gK gG (z x) b)^2;set Ma:ℝ:=∫ x in U,(gP gw gK gG (z x) a)^2;set Mi:ℝ:=∫ q in U×ˢIoo a b,inner ℝ (gP gw gK gG (H q.1) q.2) (gP gw gK gG (dz q.1) q.2);set Zb:ℝ:=∫ x in U,(z x b)^2;set Za:ℝ:=∫ x in U,(z x a)^2;set Zi:ℝ:=∫ q in U×ˢIoo a b,inner ℝ (H q.1 q.2) (dz q.1 q.2);change (1/2)*Mb-(1/2)*Ma+Mi=0 at pE;have Gq:-(|E0|/2)<Mb-Zb∧Mb-Zb < |E0|/2:=eb;have Gr:-(|E0|/2)<Ma-Za∧Ma-Za < |E0|/2:=ea;have Gp:-(|E0|/3)<Mi-Zi∧Mi-Zi < |E0|/3:=ei;have hE0':E0=(1/2)*Zb-(1/2)*Za+Zi:=rfl;rcases fU mE with vx | kn
  ·rw[dE vx] at Gq Gr Gp;linarith
  ·rw[bg kn] at Gq Gr Gp;linarith
 by_cases B9:s=gw
 ·subst B9;simp
 ·have FN:gw<s:=dA hs.1 (Ne.symm B9)
  let am:ℕ→ℝ:=fun m=>gw+(s-gw)/((m:ℝ)+3)
  let bm:ℕ→ℝ:=fun m=>s-(s-gw)/((m:ℝ)+3)
  have nx:∀ m,gw<am m∧am m≤bm m∧bm m<gK:=fun m=>by
   have hd:0<(s-gw)/((m:ℝ)+3):=by positivity
   have h3:(s-gw)/((m:ℝ)+3)≤(s-gw)/3 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num)
     (by linarith[b3 (α:=ℝ) m])
   exact⟨by
    dsimp[am];linarith,by dsimp[am,bm];linarith,
    by dsimp[bm];linarith[hs.2]⟩
  have rK:∀ (u:ℕ→ℝ) (pU:ℝ),pU∈Icc gw gK→(∀ m,u m∈Icc gw gK)→Tendsto u atTop (nhds pU)→Tendsto (fun m=>∫ x in U,(z x (u m))^2) atTop (nhds (∫ x in U,(z x pU)^2)):=by
   intro u pU rH hum hulim
   have sv:Tendsto (fun m=>(eLpNorm (fun x=>z x (u m)) 2
     (volume.restrict U)).toReal) atTop
     (nhds (eLpNorm (fun x=>z x pU) 2 (f3 U)).toReal):=by
    rw[e5];intro ε iH;obtain⟨δ,gG,jX⟩:=hz.2 pU rH ε iH;obtain⟨M,hM⟩:=Metric.tendsto_atTop.mp hulim δ gG;refine⟨M,fun m hm=>?_⟩
    rw[bp];refine(j6 (hz.1 (u m) (hum m)) (hz.1 pU rH)).trans_lt ?_
    have j1:=jX (u m) (hum m) (by simpa [bp] using hM m hm)
    have:=(ew
     ((hz.1 (u m) (hum m)).sub (hz.1 pU rH)).eLpNorm_lt_top.ne ae).mpr j1
    rwa[ad iH.le] at this
   simpa only [← ctx.int_sq _ (hz.1 _ rH),
    show(fun m=>(eLpNorm (fun x=>z x (u m)) 2 (f3 U)).toReal^2)=fun m=>∫ x in U,(z x (u m))^2 from
     funext (fun m=>(ctx.int_sq _ (hz.1 _ (hum m))).symm)] using sv.pow 2
  have w8:Tendsto (fun m:ℕ=>(s-gw)/((m:ℝ)+3)) atTop (nhds 0):=by
   have h1:Tendsto (fun m:ℕ=>(1:ℝ)/((m:ℝ)+1)) atTop (nhds 0):=bX (𝕜:=ℝ)
   have h2:Tendsto (fun m:ℕ=>(s-gw)*(1/(((m+2:ℕ):ℝ)+1))) atTop (nhds ((s-gw)*0)):=tendsto_const_nhds.mul (h1.comp (tendsto_add_atTop_nat 2))
   rw[cB] at h2;exact h2.congr (fun m=>by push_cast;ring)
  have r1:Tendsto am atTop (nhds gw):=by
   simpa [am] using (bw (x:=gw)).add w8
  have rZ:Tendsto bm atTop (nhds s):=by
   simpa [bm] using (bw (x:=s)).sub w8
  have wZ:=(ctx.holder _ (uncurry H) (uncurry dz) hH sL.2.1).1
  have t5:Tendsto (fun m=>∫ q in U×ˢIoo (am m) (bm m),inner ℝ (H q.1 q.2) (dz q.1 q.2)) atTop
    (nhds (∫ q in U×ˢIoo gw s,inner ℝ (H q.1 q.2) (dz q.1 q.2))):=by
   let f0:f4 n × ℝ→ℝ:=fun q=>inner ℝ (H q.1 q.2) (dz q.1 q.2)
   have rQ:∀ a b:ℝ,gw≤a→b≤gK →
     (∫ q in U×ˢIoo a b,f0 q)=∫ q in U×ˢIoo gw gK,(Prod.snd ⁻¹' Ioo a b).indicator f0 q:=fun a b ha hb=>by
    rw[aI (measurableSet_Ioo.preimage bZ),ej (measurableSet_Ioo.preimage bZ)]
    have tH:(Prod.snd ⁻¹' Ioo a b) ∩ U×ˢIoo gw gK=U×ˢIoo a b:=by
     ext ⟨x,t⟩;simp only[mem_inter_iff,mem_prod,eI,mem_Ioo];exact⟨fun⟨ht',hx,_⟩=>⟨hx,ht'⟩,fun⟨hx,ht'⟩=>⟨ht',hx,bB ha ht'.1,aE ht'.2 hb⟩⟩
    rw[tH]
   have oi:Tendsto (fun m=>∫ q in U×ˢIoo gw gK,(Prod.snd ⁻¹' Ioo (am m) (bm m)).indicator f0 q) atTop
     (nhds (∫ q in U×ˢIoo gw gK,(Prod.snd ⁻¹' Ioo gw s).indicator f0 q)):=
    aY (fun q=>‖f0 q‖)
     (fun m=>wZ.aestronglyMeasurable.indicator
      (measurableSet_Ioo.preimage bZ))
     wZ.norm
     (fun m=>ac _ (fun q=>norm_indicator_le_norm_self _ _))
     (ac _ (fun q=>by
      by_cases hq:q.2∈Ioo gw s
      ·exact tendsto_const_nhds.congr' (by
        filter_upwards[r1.eventually (cL hq.1),rZ.eventually (lt_mem_nhds hq.2)] with m h1 h2
        have hm:q∈Prod.snd ⁻¹' Ioo (am m) (bm m):=⟨h1,h2⟩;have h0:q∈Prod.snd ⁻¹' Ioo gw s:=hq;simp[indicator_of_mem hm,indicator_of_mem h0])
      ·by_cases hqe:q.2=gw∨q.2=s
       ·exact tendsto_const_nhds.congr' (Eventually.of_forall (fun m=>by
         have AL:q∉Prod.snd ⁻¹' Ioo (am m) (bm m):=by
          simp only[eI,mem_Ioo,eD,not_lt];have hd:0<(s-gw)/((m:ℝ)+3):=by positivity
          rcases hqe with rfl | rfl
          ·left;dsimp[am];linarith
          ·right;dsimp[bm];linarith
         have ym:q∉Prod.snd ⁻¹' Ioo gw s:=hq;simp[indicator_of_notMem AL,indicator_of_notMem ym]))
       ·exact tendsto_const_nhds.congr' (Eventually.of_forall (fun m=>by
         have AL:q∉Prod.snd ⁻¹' Ioo (am m) (bm m):=fun⟨h1,h2⟩=>
          hq ⟨aE (nx m).1 h1.le,
           bB h2.le (by
            have:0<(s-gw)/((m:ℝ)+3):=by positivity
            dsimp[bm];linarith)⟩
         have ym:q∉Prod.snd ⁻¹' Ioo gw s:=hq;simp[indicator_of_notMem AL,indicator_of_notMem ym]))))
   rw[rQ gw s le_rfl hs.2];exact oi.congr (fun m=>(rQ (am m) (bm m) (nx m).1.le (nx m).2.2.le).symm)
  have p7:=(((rK bm s hs (fun m=>⟨(nx m).1.le.trans (nx m).2.1,(nx m).2.2.le⟩)
   rZ).const_mul (1/2)).sub
   ((rK am gw (left_mem_Icc.mpr ht.le)
    (fun m=>⟨(nx m).1.le,(nx m).2.1.trans (nx m).2.2.le⟩)
    r1).const_mul (1/2))).add t5
  exact b7 p7 (tendsto_const_nhds.congr
   (fun m=>(vH (am m) (bm m) (nx m).1 (nx m).2.1 (nx m).2.2).symm))
lemma ko {n:ℕ} {p:ℝ} (hp:1<p)
  {U:Set (f4 n)} (jY:gp U) (hUb:gi U) (ctx:lN n p U)
  {gw gX gx:ℝ} (htb:gw<gX) (hbt:gX<gx)
  {w:f4 n→ℝ→ℝ} {dw H:f4 n→ℝ→f4 n}
  (hw2:MemLp (uncurry w) 2 (volume.restrict (U×ˢIoo gw gx)))
  (hww:InLpW01p p U gw gx w dw)
  (hH:MemLp (uncurry H) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gw gx)))
  (mc:∀ φ:f4 n × ℝ→ℝ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U×ˢIoo (gw-1) gx →
   ∫ q in U×ˢIoo gw gx,(- w q.1 q.2*partialT φ q+inner ℝ (H q.1 q.2) (spatialGrad φ q))=0):
  ∃ wT:f4 n→ℝ→ℝ,InC0L2 U (Icc gw gX) wT∧((fun x=>wT x gw)=ᵐ[f3 U] 0)∧(uncurry wT=ᵐ[volume.restrict (U×ˢIoo gw gX)] uncurry w)∧
   (∀ s∈Icc gw gX,
    (1/2:ℝ)*(∫ x in U,(wT x s)^2)+(∫ q in U×ˢIoo gw s,inner ℝ (H q.1 q.2) (dw q.1 q.2))=0):=by
 set gy:ℝ:=gw-1;have i7:gy<gx:=by linarith
 have gV:0<p:=zero_lt_one.trans hp;set p':ℝ:=p/(p-1);have n6:1≤p':=(one_le_div (by linarith)).mpr (by linarith)
 have hE:0<p':=aE aU n6;let wE:f4 n→ℝ→ℝ:=fun x t=>if gw<t then w x t else 0
 let lL:f4 n→ℝ→f4 n:=fun x t=>if gw<t then dw x t else 0
 let HE:f4 n→ℝ→f4 n:=fun x t=>if gw<t then H x t else 0
 have mH:∀ {E:Type} [f5 E] (q:ENNReal),q≠0→∀ F:f4 n→ℝ→E,MemLp (uncurry F) q (volume.restrict (U×ˢIoo gw gx))→
   MemLp (uncurry (fun x t=>if gw<t then F x t else 0)) q
    (volume.restrict (U×ˢIoo gy gx)):=fun{E} _ q tM F pI=>by
  have hS:gp (U×ˢIoo gw gx):=jY.prod ap
  have yt:MemLp ((U×ˢIoo gw gx).indicator (uncurry F)) q
    (volume.restrict (U×ˢIoo gy gx)):=
   ((memLp_indicator_iff_restrict hS).mpr pI).restrict _
  refine yt.ae_eq ((cX (jY.prod ap)).mono (fun z hz=>?_))
  by_cases ht:gw<z.2
  ·have hm:z∈U×ˢIoo gw gx:=⟨hz.1,ht,hz.2.2⟩
   rw[aH hm];dsimp[uncurry];rw[eU ht]
  ·have hm:z∉U×ˢIoo gw gx:=fun h=>ht h.2.1
   rw[aC hm];dsimp[uncurry];rw[if_neg ht]
 have vc:MemLp (uncurry wE) 2 (volume.restrict (U×ˢIoo gy gx)):=mH 2 (by norm_num) w hw2
 have si:InLpW01p p U gy gx wE lL:=by
  refine⟨mH _ (ENNReal.ofReal_ne_zero_iff.mpr gV) w hww.1,mH _ (ENNReal.ofReal_ne_zero_iff.mpr gV) dw hww.2.1,?_⟩
  have wW:∀ᵐ t ∂(volume.restrict (Ioo gw gx)),InW01p p U (fun x=>w x t) (fun x=>dw x t):=hww.2.2
  rw[ez ap] at wW ⊢;filter_upwards[wW] with t ht htI
  by_cases h1:gw<t
  ·simpa [wE,lL,h1] using ht ⟨h1,htI.2⟩
  ·simp only[wE,lL,if_neg h1]
   exact⟨MemLp.zero,MemLp.zero,fun ε iH=>⟨0,contDiff_const,HasCompactSupport.zero,
    by simp,by simpa using ENNReal.ofReal_pos.mpr iH,
    by
      have oS:gradX (0:f4 n→ℝ)=0:=by ext x i;simp[gradX]
      rw[oS];simpa using ENNReal.ofReal_pos.mpr iH⟩⟩
 have zG:MemLp (uncurry HE) (ofReal p')
   (volume.restrict (U×ˢIoo gy gx)):=
  mH _ (ENNReal.ofReal_ne_zero_iff.mpr hE) H hH
 have wM:∀ φ:f4 n × ℝ→ℝ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U×ˢIoo gy gx →
   ∫ q in U×ˢIoo gy gx,(- wE q.1 q.2*partialT φ q+inner ℝ (HE q.1 q.2) (spatialGrad φ q))=0:=by
  intro φ kc hY ma;rw[← mc φ kc hY ma];let ig:f4 n × ℝ→ℝ:=fun q=>- w q.1 q.2*partialT φ q+inner ℝ (H q.1 q.2) (spatialGrad φ q)
  have hS:gp (U×ˢIoo gw gx):=jY.prod ap;have ii:U×ˢIoo gw gx⊆U×ˢIoo gy gx:=el eC (fun t ht=>⟨by linarith[ht.1],ht.2⟩)
  have tH:(U×ˢIoo gw gx) ∩ (U×ˢIoo gy gx)=U×ˢIoo gw gx:=inter_eq_left.mpr ii
  conv_rhs=>rw[← tH,← ej hS,← aI hS]
  refine bn (jY.prod ap) (fun q hq=>?_)
  by_cases ht:gw<q.2
  ·have hm:q∈U×ˢIoo gw gx:=⟨hq.1,ht,hq.2.2⟩
   rw[aH hm];dsimp[ig,wE,HE];simp only[eU ht]
  ·have hm:q∉U×ˢIoo gw gx:=fun h=>ht h.2.1
   rw[aC hm];dsimp[ig,wE,HE];simp[if_neg ht]
 have lI:∀ (δ:ℝ) (gG:0<δ) (s:ℝ),s+δ≤gw→∀ x:f4 n,gP gy gx gG (wE x) s=0:=fun δ gG s hs x=>by
  unfold gP;refine co (ac _ (fun τ=>?_))
  by_cases ht:gw<τ
  ·have h0:gQ gG (s - τ)=0:=by
    by_contra mE
    have hm:s - τ∈Metric.ball (0:ℝ) δ:=by
     have vm:Function.support (gQ gG)=Metric.ball 0 δ:=(ka gG).support_normed_eq;rwa[← vm]
    have:|s - τ| < δ:=by simpa [bp] using hm
    rw[abs_lt] at this;linarith
   simp[h0]
  ·simp[wE,ht]
 set nL:ℝ:=min (1/5:ℝ) ((gx-gX)/3);have xG:0<nL:=da (by norm_num) (by linarith)
 set ho:ℝ:=gw-1/2;obtain⟨kf,rl⟩:=ctx.mol_lp_v gy gx p' n6 HE zG;obtain⟨kg,rm⟩:=ctx.mol_lp_v gy gx p hp.le lL si.2.1;obtain⟨pd,xR⟩:=ctx.mol_lp_s gy gx wE (by rwa[show ofReal 2=2 by norm_num])
 have pg:∀ η:ℝ,0<η→∃ h7:ℝ,0<h7∧h7≤nL ∧
   ∀ (hO hX:ℝ) (gL:0<hO) (gN:0<hX),hO≤h7→hX≤h7 →
    ∀ s∈Icc ho gX,(∫ x in U,(gP gy gx gL (wE x) s-gP gy gx gN (wE x) s)^2)<η^2:=by
  intro η kK;set r:ℝ:=η^2/16;have hr:0<r:=by positivity
  obtain⟨zq,od,w3⟩:=rl (r^(p'/2)) (by positivity)
  obtain⟨zp,oc,w2⟩:=rm (r^(p/2)) (by positivity)
  refine⟨min nL (min zq zp),da xG (da od oc),a7 _ _,fun hO hX gL gN q6 q5 s hs=>?_⟩
  have tY:hO≤nL:=q6.trans (a7 _ _);have q4:hX≤nL:=q5.trans (a7 _ _)
  have nl:=ctx.combo gy gx i7 wE lL HE vc si zG wM 1 (-1) hO hX ho s
   gL gN hs.1
   (by
    have:max hO hX≤1/5:=fP (tY.trans (a7 _ _))
      (q4.trans (a7 _ _));dsimp[gy,ho];linarith)
   (by
    have:max hO hX≤(gx-gX)/3:=fP (tY.trans (a5 _ _))
      (q4.trans (a5 _ _));linarith[hs.2])
  have B7:∀ x,gP gy gx gL (wE x) ho=0:=lI hO gL ho (by have:=tY.trans (a7 _ _);dsimp[ho];linarith)
  have mV:∀ x,gP gy gx gN (wE x) ho=0:=lI hX gN ho (by have:=q4.trans (a7 _ _);dsimp[ho];linarith)
  simp only[c7,neg_one_mul,← db,ec,neg_one_smul,B7,mV,cB] at nl
  have ii:U×ˢIoo ho s⊆U×ˢIoo gy gx :=
   el eC (fun u hu=>⟨by dsimp[gy,ho] at *;linarith[hu.1],by linarith[hu.2,hs.2]⟩)
  let dH:f4 n × ℝ→f4 n:=fun q=>gP gy gx gL (HE q.1) q.2-gP gy gx gN (HE q.1) q.2
  let dG:f4 n × ℝ→f4 n:=fun q=>gP gy gx gL (lL q.1) q.2-gP gy gx gN (lL q.1) q.2
  have q1:=ar ii (le_refl (volume:Measure (f4 n × ℝ)));have Em:=((kf hO gL).sub (kf hX gN)).mono_measure q1;have En:=((kg hO gL).sub (kg hX gN)).mono_measure q1;have rS:=(ctx.holder _ dH dG Em En).2
  have y9:(∫ q in U×ˢIoo ho s,‖dH q‖^p')≤(2:ℝ)^p'*r^(p'/2):=by
   have f1:=w3 hO gL (q6.trans ((a5 _ _).trans (a7 _ _)));have f2:=w3 hX gN (q5.trans ((a5 _ _).trans (a7 _ _)))
   have i1:Integrable (fun q=>‖gP gy gx gL (HE q.1) q.2-HE q.1 q.2‖^p')
     (volume.restrict (U×ˢIoo gy gx)):=by
    simpa [uncurry,ad hE.le] using ((kf hO gL).sub zG).integrable_norm_rpow
     (ENNReal.ofReal_ne_zero_iff.mpr hE) ae
   have i2:Integrable (fun q=>‖gP gy gx gN (HE q.1) q.2-HE q.1 q.2‖^p')
     (volume.restrict (U×ˢIoo gy gx)):=by
    simpa [uncurry,ad hE.le] using ((kf hX gN).sub zG).integrable_norm_rpow
     (ENNReal.ofReal_ne_zero_iff.mpr hE) ae
   have FA:Integrable (fun q=>‖dH q‖^p') (volume.restrict (U×ˢIoo gy gx)):=by
    simpa [uncurry,ad hE.le] using
     ((kf hO gL).sub (kf hX gN)).integrable_norm_rpow
     (ENNReal.ofReal_ne_zero_iff.mpr hE) ae
   calc
     (∫ q in U×ˢIoo ho s,‖dH q‖^p')≤∫ q in U×ˢIoo gy gx,‖dH q‖^p':=bJ FA
      (ac _ (fun _=>o (l _) _)) (Eventually.of_forall ii)
    _≤∫ q in U×ˢIoo gy gx,(2:ℝ)^(p' - 1)*
       (‖gP gy gx gL (HE q.1) q.2-HE q.1 q.2‖^p'+‖gP gy gx gN (HE q.1) q.2-HE q.1 q.2‖^p'):=by
      refine aR FA ((i1.add i2).const_mul _) (fun q=>?_)
      have mN:‖dH q‖≤‖gP gy gx gL (HE q.1) q.2-HE q.1 q.2‖+‖gP gy gx gN (HE q.1) q.2-HE q.1 q.2‖:=by
       simpa [dH,dB] using bT
        (gP gy gx gL (HE q.1) q.2-HE q.1 q.2)
        (gP gy gx gN (HE q.1) q.2-HE q.1 q.2)
      refine(an (l _) mN hE.le).trans ?_
      have:=b8 ⟨‖gP gy gx gL (HE q.1) q.2-HE q.1 q.2‖,l _⟩ ⟨‖gP gy gx gN (HE q.1) q.2-HE q.1 q.2‖,l _⟩ n6
      exact_mod_cast this
    _≤(2:ℝ)^(p' - 1)*(2*r^(p'/2)):=by
      rw[al,aP i1 i2];exact O (by linarith) (by positivity)
    _=(2:ℝ)^p'*r^(p'/2):=by
      rw[← cx,← bc (by norm_num:(2:ℝ)≠0)]
      congr 1;congr 1;ring
  have zb:(∫ q in U×ˢIoo ho s,‖dG q‖^p)≤(2:ℝ)^p*r^(p/2):=by
   have f1:=w2 hO gL (q6.trans ((a5 _ _).trans (a5 _ _)));have f2:=w2 hX gN (q5.trans ((a5 _ _).trans (a5 _ _)))
   have i1:Integrable (fun q=>‖gP gy gx gL (lL q.1) q.2-lL q.1 q.2‖^p)
     (volume.restrict (U×ˢIoo gy gx)):=by
    simpa [uncurry,ad gV.le] using
     ((kg hO gL).sub si.2.1).integrable_norm_rpow
     (ENNReal.ofReal_ne_zero_iff.mpr gV) ae
   have i2:Integrable (fun q=>‖gP gy gx gN (lL q.1) q.2-lL q.1 q.2‖^p)
     (volume.restrict (U×ˢIoo gy gx)):=by
    simpa [uncurry,ad gV.le] using
     ((kg hX gN).sub si.2.1).integrable_norm_rpow
     (ENNReal.ofReal_ne_zero_iff.mpr gV) ae
   have FB:Integrable (fun q=>‖dG q‖^p) (volume.restrict (U×ˢIoo gy gx)):=by
    simpa [uncurry,ad gV.le] using
     ((kg hO gL).sub (kg hX gN)).integrable_norm_rpow
     (ENNReal.ofReal_ne_zero_iff.mpr gV) ae
   calc
     (∫ q in U×ˢIoo ho s,‖dG q‖^p)≤∫ q in U×ˢIoo gy gx,‖dG q‖^p:=bJ FB
      (ac _ (fun _=>o (l _) _)) (Eventually.of_forall ii)
    _≤∫ q in U×ˢIoo gy gx,(2:ℝ)^(p-1)*
       (‖gP gy gx gL (lL q.1) q.2-lL q.1 q.2‖^p+‖gP gy gx gN (lL q.1) q.2-lL q.1 q.2‖^p):=by
      refine aR FB ((i1.add i2).const_mul _) (fun q=>?_)
      have mN:‖dG q‖≤‖gP gy gx gL (lL q.1) q.2-lL q.1 q.2‖+‖gP gy gx gN (lL q.1) q.2-lL q.1 q.2‖:=by
       simpa [dG,dB] using bT
        (gP gy gx gL (lL q.1) q.2-lL q.1 q.2)
        (gP gy gx gN (lL q.1) q.2-lL q.1 q.2)
      refine(an (l _) mN gV.le).trans ?_
      have:=b8 ⟨‖gP gy gx gL (lL q.1) q.2-lL q.1 q.2‖,l _⟩ ⟨‖gP gy gx gN (lL q.1) q.2-lL q.1 q.2‖,l _⟩ hp.le
      exact_mod_cast this
    _≤(2:ℝ)^(p-1)*(2*r^(p/2)):=by
      rw[al,aP i1 i2];exact O (by linarith) (by positivity)
    _=(2:ℝ)^p*r^(p/2):=by
      rw[← cx,← bc (by norm_num:(2:ℝ)≠0)]
      congr 1;congr 1;ring
  have n3:|∫ q in U×ˢIoo ho s,inner ℝ (dH q) (dG q)|≤4*r:=by
   refine rS.trans ?_
   calc
    (∫ q in U×ˢIoo ho s,‖dH q‖^p')^(1/p')*(∫ q in U×ˢIoo ho s,‖dG q‖^p)^(1/p)
    ≤((2:ℝ)^p'*r^(p'/2))^(1/p')*
       ((2:ℝ)^p*r^(p/2))^(1/p):=
      bL
       (an (ao (fun _=>o (l _) _))
        y9 (by positivity))
       (an (ao (fun _=>o (l _) _))
        zb (by positivity))
       (o (ao (fun _=>o (l _) _)) _)
       (by positivity)
    _=(2*r^((1:ℝ)/2))*(2*r^((1:ℝ)/2)):=by
      rw[aD (by positivity) (by positivity),aD (by positivity) (by positivity),← af (by norm_num:(0:ℝ)≤2),aw hE.ne',← af (by norm_num:(0:ℝ)≤2),aw gV.ne',ay,← af hr.le,← af hr.le,show p'/2*(1/p')=1/2 by field_simp[hE.ne'],show p/2*(1/p)=1/2 by field_simp[gV.ne']]
    _=4*r:=by
      have:r^((1:ℝ)/2)*r^((1:ℝ)/2)=r:=by
       rw[← bP hr];norm_num
      linarith
  have h4r:4*r=η^2/4:=by dsimp[r];ring
  rw[abs_le] at n3
  have pE:(1/2:ℝ)*(∫ x in U,(gP gy gx gL (wE x) s-gP gy gx gN (wE x) s)^2)+(∫ q in U×ˢIoo ho s,inner ℝ (dH q) (dG q))=0:=by
   simpa [dH,dG,db] using nl
  set Ms:ℝ:=∫ x in U,(gP gy gx gL (wE x) s-gP gy gx gN (wE x) s)^2;set Mi:ℝ:=∫ q in U×ˢIoo ho s,inner ℝ (dH q) (dG q);change (1/2)*Ms+Mi=0 at pE;change -(4*r)≤Mi∧Mi≤4*r at n3;have CN:0<η^2:=sq_pos_of_pos kK;have h4e:4*r=η^2/4:=h4r;change Ms<η^2;linarith[h4e,pE,n3.1,CN]
 have vW:∀ k:ℕ,∃ d:ℝ,0<d∧d≤min nL (1/((k:ℝ)+1))∧
   (∀ (hO hX:ℝ) (gL:0<hO) (gN:0<hX),hO≤d→hX≤d →
    ∀ s∈Icc ho gX,
     (∫ x in U,(gP gy gx gL (wE x) s-gP gy gx gN (wE x) s)^2)<((1/2:ℝ)^k)^2)∧
   (∀ (δ:ℝ) (gG:0<δ),δ≤d →
    (∫ q in U×ˢIoo gy gx,‖gP gy gx gG (wE q.1) q.2-wE q.1 q.2‖^(2:ℝ))<((1/2:ℝ)^k)^2):=fun k=>by
  obtain⟨zq,od,yM,hc⟩:=pg ((1/2:ℝ)^k) (by positivity)
  obtain⟨zp,oc,hw⟩:=xR (((1/2:ℝ)^k)^2) (by positivity)
  set d:=min (min zq zp) (1/((k:ℝ)+1))
  refine⟨d,da (da od oc) (by positivity),le_min (((a7 _ _).trans (a7 _ _)).trans yM) (a5 _ _),
   fun hO hX h1 h2 l1 l2=>hc hO hX h1 h2
    (l1.trans ((a7 _ _).trans (a7 _ _)))
    (l2.trans ((a7 _ _).trans (a7 _ _))),
   fun δ h1 l1=>hw δ h1 (l1.trans ((a7 _ _).trans (a5 _ _)))⟩
 choose d_raw ui rd yU Bj using vW
 let nr:ℕ→ℝ:=fun k=>Nat.rec (d_raw 0) (fun m prev=>min prev (d_raw (m+1))) k
 have g3:∀ k,0<nr k:=fun k=>by
  induction k with
  | zero=>exact ui 0
  | succ m ih=>exact da ih (ui (m+1))
 have jD:∀ k,nr k≤d_raw k:=fun k=>by
  cases k with
  | zero=>exact le_rfl
  | succ m=>exact a5 _ _
 have sf:Antitone nr:=antitone_nat_of_succ_le (fun _=>a7 _ _)
 let wk:ℕ→f4 n→ℝ→ℝ:=fun k x s=>gP gy gx (g3 k) (wE x) s
 have i4:∀ k s,MemLp (fun x=>wk k x s) 2 (f3 U)∧
   ∀ ε>0,∃ η>0,∀ s':ℝ,|s' - s| < η→eLpNorm (fun x=>wk k x s' - wk k x s) 2 (f3 U)<ofReal ε:=by
  intro k s;have qg:Continuous (gQ (g3 k)):=((ka (g3 k)).contDiff_normed (n:=e)).continuous;have zD:gj (gQ (g3 k)):=(ka (g3 k)).hasCompactSupport_normed;obtain⟨K,hK⟩:=zD.isCompact.exists_bound_of_continuousOn qg.continuousOn;set Km:ℝ:=max K 1
  have BL:∀ u,|gQ (g3 k) u|≤Km:=fun u=>by
   by_cases hu:u∈tsupport (gQ (g3 k))
   ·exact(by simpa using hK u hu:|_|≤K).trans (a3 _ _)
   ·simp[image_eq_zero_of_notMem_tsupport hu,Km]
  have hL:0<gx-gy:=sub_pos.mpr i7
  have rE:Integrable (fun q:f4 n × ℝ=>(wE q.1 q.2)^2)
    ((volume.restrict U).prod (volume.restrict (Ioo gy gx))):=by
   rw[ag U _];exact lf vc
  have tm:Integrable (uncurry wE)
    ((volume.restrict U).prod (volume.restrict (Ioo gy gx))):=by
   have _:gb (volume.restrict (U×ˢIoo gy gx)):=
    ⟨by
      rw[aV]
      rw[bF,cF];exact b0 hUb.measure_lt_top (by simp[Real.volume_Ioo])⟩
   rw[ag U _];exact vc.integrable b6
  have Ag:=tm.aestronglyMeasurable
  have A4:∀ (g:ℝ→ℝ) (B:ℝ),0≤B→Continuous g→(∀ τ,|g τ|≤B)→
    MemLp (fun x=>∫ τ in Ioo gy gx,g τ*wE x τ) 2 (f3 U)∧
     (∫ x in U,(∫ τ in Ioo gy gx,g τ*wE x τ)^2)≤B^2*(gx-gy)*∫ q in U×ˢIoo gy gx,(wE q.1 q.2)^2:=by
   intro g B hB sA hgb
   have j5:gl (fun x=>∫ τ in Ioo gy gx,g τ*wE x τ)
     (volume.restrict U):=
    (((sA.comp bh).aestronglyMeasurable).mul Ag).integral_prod_right'
   have oG:∀ᵐ x ∂(f3 U),
     (∫ τ in Ioo gy gx,g τ*wE x τ)^2≤B^2*(gx-gy)*∫ τ in Ioo gy gx,(wE x τ)^2:=by
    filter_upwards[rE.prod_right_ae,tm.prod_right_ae] with x hx2 hx1
    have _:gb (volume.restrict (Ioo gy gx)):=⟨by simp[Real.volume_Ioo]⟩
    have DY:Integrable (fun τ=>|g τ| * |wE x τ|) (volume.restrict (Ioo gy gx)):=
     ((ck (B^2)).add hx2).mono'
      (sA.abs.aestronglyMeasurable.mul hx1.abs.aestronglyMeasurable)
      (ac _ (fun τ=>by
       rw[ak (aF (aN _) (aN _))];have Cj:(g τ)^2≤B^2:=sq_le_sq.mpr (by rw[ba hB];exact hgb τ)
       have oJ:|g τ| * |wE x τ|≤(g τ)^2+(wE x τ)^2:=by
        nlinarith[aG (|g τ| - |wE x τ|),cJ (g τ),cJ (wE x τ)]
       exact oJ.trans (d1 Cj _)))
    set I1:ℝ:=∫ τ in Ioo gy gx,|g τ| * |wE x τ|;set I2:ℝ:=∫ τ in Ioo gy gx,(wE x τ)^2
    have rX:I1^2≤B^2*(gx-gy)*I2:=by
     by_cases hB0:B=0
     ·have h0:I1=0:=co (ac _ (fun τ=>by
       have:g τ=0:=abs_nonpos_iff.mp (by simpa [hB0] using hgb τ)
       simp[this]))
      simp[h0,hB0]
     ·have Gj:0<B:=dA hB (Ne.symm hB0)
      have Fc:0<B^2*(gx-gy):=by positivity
      set lB:ℝ:=I1/(B^2*(gx-gy))
      have vE:0≤lB:=dx
       (ao (fun _=>aF (aN _) (aN _))) Fc.le
      have h0:0≤lB^2*(B^2*(gx-gy))-2*lB*I1+I2:=by
       have j3:(∫ τ in Ioo gy gx,((lB*B)^2-2*lB*(|g τ| * |wE x τ|)+(wE x τ)^2))=lB^2*(B^2*(gx-gy))-2*lB*I1+I2:=by
        have FD:Integrable (fun _:ℝ=>(lB*B)^2) (volume.restrict (Ioo gy gx)):=ck _
        have FC:Integrable (fun τ:ℝ=>2*lB*(|g τ| * |wE x τ|)) (volume.restrict (Ioo gy gx)):=DY.const_mul _
        have F7:=aP (FD.sub FC) hx2;have F6:=aJ FD FC;dsimp only[Pi.add_apply,Pi.sub_apply] at F7 F6;rw[F7,F6,al,cm,bd,Measure.real,aM,ad hL.le];ring
       rw[← j3];refine ao fun τ=>?_
       change 0≤(lB*B)^2-2*lB*(|g τ| * |wE x τ|)+(wE x τ)^2;have hlw:=O (aa (hgb τ) (aN (wE x τ))) vE;nlinarith[aG (lB*B - |wE x τ|),cJ (wE x τ),hlw]
      have qZ:=aF h0 Fc.le
      have Az:(lB^2*(B^2*(gx-gy))-2*lB*I1+I2)*(B^2*(gx-gy))=B^2*(gx-gy)*I2-I1^2:=by
       dsimp only[lB];field_simp[Fc.ne'];ring
      linarith
    have h1:|∫ τ in Ioo gy gx,g τ*wE x τ|≤I1:=abs_integral_le_integral_abs.trans (a6 (by simp[I1,abs_mul]))
    exact(cJ _).symm.le.trans ((bR (aN _) h1 2).trans rX)
   have wK:Integrable (fun x=>(∫ τ in Ioo gy gx,g τ*wE x τ)^2)
     (volume.restrict U):=
    (rE.integral_prod_left.const_mul _).mono' (j5.pow 2)
     (oG.mono (fun x hx=>by rwa[ak (aG _)]))
   have hm:MemLp (fun x=>∫ τ in Ioo gy gx,g τ*wE x τ) 2 (f3 U):=by
    refine⟨j5,?_⟩
    rw[az (by norm_num) (by norm_num),dZ]
    refine aX (by norm_num) ?_
    have ol:(∫⁻ x in U,‖∫ τ in Ioo gy gx,g τ*wE x τ‖ₑ^(2:ℝ))=∫⁻ x in U,‖(∫ τ in Ioo gy gx,g τ*wE x τ)^2‖ₑ :=
     bi (fun x=>by
      rw[← bv,av (l _),av (aG _),au (l _) dh,aK,Y,cJ])
    exact(cC ol wK.2).ne
   refine⟨hm,(dc wK (rE.integral_prod_left.const_mul _) oG).trans ?_⟩
   rw[al,← cM _ rE,ag U _,← bF]
  have yn:MemLp (fun x=>wk k x s) 2 (f3 U):=
   (A4 (fun τ=>gQ (g3 k) (s - τ)) Km (by positivity)
    (qg.comp (continuous_const.sub aZ)) (fun τ=>BL _)).1
  refine⟨yn,fun ε iH=>?_⟩
  set Cw:ℝ:=(gx-gy)*(∫ q in U×ˢIoo gy gx,(wE q.1 q.2)^2)+1
  have Cv:0<Cw:=cA
   (aF hL.le (ao (fun _=>aG _))) aU
  set B:ℝ:=(ε/2)/Cw^((1:ℝ)/2);have hB:0<B:=by positivity
  obtain⟨η,kK,huc⟩:=Metric.uniformContinuous_iff.mp
   (zD.uniformContinuous_of_continuous qg) B hB
  refine⟨η,kK,fun s' sO=>?_⟩
  have ra:=A4 (fun τ=>gQ (g3 k) (s' - τ)-gQ (g3 k) (s - τ))
   B hB.le ((qg.comp (continuous_const.sub aZ)).sub
    (qg.comp (continuous_const.sub aZ)))
   (fun τ=>(by have h1:=huc (show dist (s' - τ) (s - τ)<η by simpa [bp] using sO);rw[bp] at h1;exact h1.le))
  have vl:(fun x=>wk k x s' - wk k x s)=ᵐ[f3 U]
    fun x=>∫ τ in Ioo gy gx,(gQ (g3 k) (s' - τ)-gQ (g3 k) (s - τ))*wE x τ:=by
   filter_upwards[tm.prod_right_ae] with x hx1
   have hi:∀ u:ℝ,Integrable (fun τ=>gQ (g3 k) (u - τ)*wE x τ)
     (volume.restrict (Ioo gy gx)):=fun u =>
    (hx1.abs.const_mul Km).mono'
     ((qg.comp (continuous_const.sub aZ)).aestronglyMeasurable.mul
      hx1.aestronglyMeasurable)
     (ac _ (fun τ=>by
      simp only[Y,bU];exact aa (BL _) (aN _)))
   simp only[wk,gP,bd,← aJ (hi s') (hi s),sub_mul]
  rw[bs vl]
  have x2:(eLpNorm (fun x=>∫ τ in Ioo gy gx,(gQ (g3 k) (s' - τ)-gQ (g3 k) (s - τ))*wE x τ) 2
    (volume.restrict U)).toReal^2≤(ε/2)^2:=by
   rw[← ctx.int_sq _ ra.1]
   calc
    (∫ x in U,(∫ τ in Ioo gy gx,(gQ (g3 k) (s' - τ)-gQ (g3 k) (s - τ))*wE x τ)^2)
    ≤B^2*Cw:=ra.2.trans (by
       rw[cx];exact O (by dsimp[Cw];linarith) (aG B))
    _=(ε/2)^2:=by
      dsimp only[B];rw[div_pow,← cE (Cw^_),← af Cv.le];have:(1:ℝ)/2*(2:ℕ)=1:=by norm_num
      rw[this,ay,c3 _ Cv.ne']
  have mN:(eLpNorm _ 2 (f3 U)).toReal≤ε/2:=dN x2 (by positivity)
  rw[← bo ra.1.eLpNorm_lt_top.ne]
  exact(aL mN).trans_lt
   ((ch iH).mpr (d8 iH))
 let wT:f4 n→ℝ→ℝ:=fun x s=>limUnder atTop (fun k=>wk k x s)
 have qN:∀ k,∀ s∈Icc ho gX,
   eLpNorm (fun x=>wk (k+1) x s-wk k x s) 2 (f3 U)≤ofReal ((1/2:ℝ)^k):=fun k s hs=>by
  have oy:=(i4 (k+1) s).1.sub (i4 k s).1
  have oF:=yU k (nr (k+1)) (nr k) (g3 (k+1)) (g3 k)
   ((sf (ct k)).trans (jD k)) (jD k) s hs
  have Dl:(eLpNorm (fun x=>wk (k+1) x s-wk k x s) 2 (f3 U)).toReal^2<((1/2:ℝ)^k)^2:=(ctx.int_sq _ oy).symm.trans_lt oF
  have mN:(eLpNorm (fun x=>wk (k+1) x s-wk k x s) 2 (f3 U)).toReal≤(1/2:ℝ)^k:=dN Dl.le (by positivity)
  have DL:eLpNorm (fun x=>wk (k+1) x s-wk k x s) 2 (f3 U)≠⊤:=oy.eLpNorm_lt_top.ne
  rw[← bo DL];exact aL mN
 have jM:∀ s∈Icc ho gX,(∀ᵐ x ∂(f3 U),Tendsto (fun k=>wk k x s) atTop (nhds (wT x s)))∧MemLp (fun x=>wT x s) 2 (f3 U)∧
   ∀ k:ℕ,eLpNorm (fun x=>wT x s-wk k x s) 2 (f3 U)≤ofReal (2*(1/2:ℝ)^k):=by
  intro s hs;have _:Fact ((1:ENNReal)≤2):=⟨b6⟩;let uk:ℕ→Lp ℝ 2 (volume.restrict U):=fun k=>((i4 k s).1).toLp (fun x=>wk k x s)
  have oe:∀ k,dist (uk k) (uk (k+1))≤(1/2:ℝ)^k:=fun k=>by
   rw[dist_comm,bA,b9]
   have ol:eLpNorm (uk (k+1)-uk k) 2 (f3 U)=eLpNorm (fun x=>wk (k+1) x s-wk k x s) 2 (f3 U):=
    bs (by
     filter_upwards[bW (uk (k+1)) (uk k),((i4 (k+1) s).1).coeFn_toLp,((i4 k s).1).coeFn_toLp] with x h1 h2 h3
     rw[h1,Pi.sub_apply,h2,h3])
   rw[ol];exact bO (by positivity) (qN k s hs)
  have Et:CauchySeq uk:=cauchySeq_of_le_geometric (1/2) 1 (by norm_num)
   (fun k=>by simpa using oe k)
  obtain⟨u_lim,xX⟩:=ca Et
  have oW:∀ k,dist (uk k) u_lim≤2*(1/2:ℝ)^k:=fun k=>by
   have:=dist_le_of_le_geometric_of_tendsto (1/2) 1 (by norm_num)
    (fun m=>by simpa using oe m) xX k
   have h2:(1:ℝ)*(1/2:ℝ)^k/(1-1/2)=2*(1/2:ℝ)^k:=by ring
   rwa[h2] at this
  have nI:∀ᵐ x ∂(f3 U),Tendsto (fun k=>wk k x s) atTop (nhds ((u_lim:f4 n→ℝ) x)):=by
   have tE:(∫⁻ x in U,∑' k:ℕ,‖wk k x s-(u_lim:f4 n→ℝ) x‖ₑ^(2:ℝ))<⊤:=by
    have q2:∀ k,AEMeasurable (fun x=>‖wk k x s-(u_lim:f4 n→ℝ) x‖ₑ^(2:ℝ))
      (volume.restrict U):=fun k =>
     (((i4 k s).1.sub (Lp.memLp u_lim)).aestronglyMeasurable.enorm.pow_const 2)
    rw[dM q2]
    have tz:∀ k,(∫⁻ x in U,‖wk k x s-(u_lim:f4 n→ℝ) x‖ₑ^(2:ℝ))≤ofReal (4*(1/4:ℝ)^k):=fun k=>by
     have oy:=(i4 k s).1.sub (Lp.memLp u_lim)
     have j2:(∫⁻ x in U,‖wk k x s-(u_lim:f4 n→ℝ) x‖ₑ^(2:ℝ))=
       ofReal ((eLpNorm (fun x=>wk k x s-(u_lim:f4 n→ℝ) x) 2
        (volume.restrict U)).toReal^2):=by
      rw[← ctx.int_sq (fun x=>wk k x s-u_lim x) oy,aA (f:=fun x=>(wk k x s-u_lim x)^2) (lf oy)
       (ac _ (fun _=>aG _))]
      refine bi (fun x=>?_)
      rw[← bv,av (l _),au (l _) dh,aK,Y,cJ]
     rw[j2]
     have heq_d:(eLpNorm (fun x=>wk k x s-(u_lim:f4 n→ℝ) x) 2
       (volume.restrict U)).toReal=dist (uk k) u_lim:=by
      rw[bA,b9];congr 1
      exact bs (by
       filter_upwards[bW (uk k) u_lim,((i4 k s).1).coeFn_toLp]
        with x h1 h2
       rw[h1,Pi.sub_apply,h2])
     rw[heq_d];refine aL ?_
     calc
      dist (uk k) u_lim^2≤(2*(1/2:ℝ)^k)^2:=bR fC (oW k) 2
      _=4*(1/4:ℝ)^k:=by rw[mul_pow,← pow_mul,pow_mul'];norm_num
    calc
      (∑' k:ℕ,∫⁻ x in U,‖wk k x s-(u_lim:f4 n→ℝ) x‖ₑ^(2:ℝ))≤∑' k:ℕ,ofReal (4*(1/4:ℝ)^k):=c4 tz
     _=ofReal (∑' k:ℕ,4*(1/4:ℝ)^k):=
       (cb (fun _=>by positivity)
        ((cg (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).mul_left 4)).symm
     _<⊤:=bt
   have q2:∀ k,AEMeasurable (fun x=>‖wk k x s-(u_lim:f4 n→ℝ) x‖ₑ^(2:ℝ))
     (volume.restrict U):=fun k =>
    (((i4 k s).1.sub (Lp.memLp u_lim)).aestronglyMeasurable.enorm.pow_const 2)
   filter_upwards[eE (AEMeasurable.tsum q2) tE.ne] with x hx
   have sM:=(cK c9).comp
    (bI hx.ne)
   have tF:Tendsto (fun k=>|wk k x s-(u_lim:f4 n→ℝ) x|^2) atTop (nhds 0):=by
    refine sM.congr (fun k=>?_)
    dsimp only[Function.comp_apply];rw[← bN,aK,← bv,toReal_enorm,Y,Y,abs_abs]
   have uw:Tendsto (fun k=>|wk k x s-(u_lim:f4 n→ℝ) x|) atTop (nhds 0):=by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp tF).congr
     (fun k=>Real.sqrt_sq (aN _))
   exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using uw)
  have uv:(u_lim:f4 n→ℝ)=ᵐ[f3 U] (fun x=>wT x s):=nI.mono (fun x hx=>(hx.limUnder_eq).symm)
  refine⟨nI.mono (fun x hx=>by dsimp only[wT];rwa[hx.limUnder_eq]),(Lp.memLp u_lim).ae_eq uv,fun k=>?_⟩
  have ol:eLpNorm (fun x=>wT x s-wk k x s) 2 (f3 U)=eLpNorm (u_lim-uk k) 2 (f3 U):=
   bs (by
    filter_upwards[uv,bW u_lim (uk k),((i4 k s).1).coeFn_toLp]
     with x h0 h1 h2
    rw[h1,Pi.sub_apply,h0,h2])
  rw[ol,← bo (Lp.memLp (u_lim-uk k)).eLpNorm_lt_top.ne,← b9,← bA,dist_comm];exact aL (oW k)
 have pe:InC0L2 U (Icc ho gX) wT:=by
  refine⟨fun s hs=>(jM s hs).2.1,fun s hs ε iH=>?_⟩
  obtain⟨k,hk⟩:∃ k:ℕ,2*(1/2:ℝ)^k<ε/3:=by
   have ht:Tendsto (fun k:ℕ=>2*(1/2:ℝ)^k) atTop (nhds 0):=by
    simpa using (cG (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).const_mul 2
   exact(ht.eventually (cL (by positivity))).exists
  obtain⟨η,kK,CK⟩:=(i4 k s).2 (ε/3) (by positivity)
  refine⟨η,kK,fun s' sO hss'=>?_⟩
  have jB:(fun x=>wT x s' - wT x s)=
    (fun x=>wT x s' - wk k x s')+((fun x=>wk k x s' - wk k x s)+-(fun x=>wT x s-wk k x s)):=by
   ext x;simp
  have m1:=((jM s' sO).2.1.sub (i4 k s').1).aestronglyMeasurable;have m2:=((i4 k s').1.sub (i4 k s).1).aestronglyMeasurable;have m3:=((jM s hs).2.1.sub (i4 k s).1).neg.aestronglyMeasurable;rw[jB]
  calc
    eLpNorm _ 2 (f3 U)≤eLpNorm (fun x=>wT x s' - wk k x s') 2 _ +
      (eLpNorm (fun x=>wk k x s' - wk k x s) 2 _+eLpNorm (fun x=>wT x s-wk k x s) 2 _):=
     (bl m1 (m2.add m3) b6).trans
      (cl ((bl m2 m3 b6).trans
       (a6 (by rw[dy];rfl))) _)
   _<ofReal (ε/3)+(ofReal (ε/3)+ofReal (ε/3)):=
     bM
      (((jM s' sO).2.2 k).trans_lt ((ch (by positivity)).mpr hk))
      (bM (CK s' hss')
       (((jM s hs).2.2 k).trans_lt ((ch (by positivity)).mpr hk)))
   _=ofReal ε:=by
     rw[← bx (by positivity) (by positivity),← bx (by positivity) (by positivity)];ring_nf
 have m9:Icc gw gX⊆Icc ho gX:=fun s hs=>⟨by dsimp[ho];linarith[hs.1],hs.2⟩
 have xS:(fun x=>wT x gw)=ᵐ[f3 U] 0:=by
  suffices h0:eLpNorm (fun x=>wT x gw) 2 (f3 U)=0 from
   (eLpNorm_eq_zero_iff (pe.1 gw (m9 (left_mem_Icc.mpr htb.le))).aestronglyMeasurable (by norm_num)).mp h0
  refine eX (le_of_forall_pos_le_add (fun η kK=>?_)) bot_le
  by_cases xC:η=⊤
  ·simp[xC]
  have iH:0<η.toReal:=fe kK.ne' xC;obtain⟨d,hd,hds⟩:=pe.2 gw (m9 (left_mem_Icc.mpr htb.le)) η.toReal iH;set s':ℝ:=gw-min (d/2) (1/4)
  have AA:s'∈Icc ho gX:=⟨by
   have:min (d/2) (1/4)≤1/4:=a5 _ _;dsimp[s',ho];linarith,
   by
     have:0<min (d/2) (1/4):=da (b5 hd) (by norm_num)
     dsimp[s'];linarith⟩
  have tI:(fun x=>wT x s')=ᵐ[f3 U] 0:=by
   have A6:0<gw-s':=by
    dsimp[s'];linarith[da (b5 hd) (show(0:ℝ)<1/4 by norm_num)]
   obtain⟨K,hK⟩:=c6 (1/(gw-s'));filter_upwards[(jM s' AA).1] with x hx
   refine b7 hx (tendsto_const_nhds.congr' ?_)
   filter_upwards[d3 K] with k hk
   symm;refine lI (nr k) (g3 k) s' ?_ x
   have h1:nr k≤1/((k:ℝ)+1):=(jD k).trans ((rd k).trans (a5 _ _))
   have h2:1/((k:ℝ)+1)≤gw-s':=by
    rw[dV (by positivity)]
    have:1<(K:ℝ)*(gw-s'):=(a9 A6).mp hK;have EY:(K:ℝ)≤(k:ℝ)+1:=by exact_mod_cast bV hk (ct k)
    nlinarith
   linarith
  have j1:=hds s' AA (by
   have h1:min (d/2) (1/4)≤d/2:=a7 _ _;have h2:0<min (d/2) (1/4):=da (b5 hd) (by norm_num)
   rw[show s' - gw=-min (d/2) (1/4) by dsimp[s'];ring,ek,bg h2]
   linarith)
  have heq:eLpNorm (fun x=>wT x s' - wT x gw) 2 (f3 U)=eLpNorm (fun x=>wT x gw) 2 (f3 U):=by
   rw[← dy];exact bs (tI.mono (fun x hx=>by have xL:wT x s'=0:=hx;change -(wT x s' - wT x gw)=wT x gw;rw[xL];ring))
  rw[eV,← bo xC,← heq];exact j1.le
 have xT:uncurry wT=ᵐ[volume.restrict (U×ˢIoo gw gX)] uncurry w:=by
  have ii:U×ˢIoo gw gX⊆U×ˢIoo gy gx:=el eC (fun t ht=>⟨by dsimp[gy];linarith[ht.1],ht.2.trans hbt⟩)
  have xP:∀ᵐ q ∂(volume.restrict (U×ˢIoo gw gX)),Tendsto (fun k=>wk k q.1 q.2) atTop (nhds (w q.1 q.2)):=by
   have kL:(∫⁻ q in U×ˢIoo gy gx,∑' k:ℕ,‖wk k q.1 q.2-wE q.1 q.2‖ₑ^(2:ℝ))<⊤:=by
    have q2:∀ k,AEMeasurable (fun q:f4 n × ℝ=>‖wk k q.1 q.2-wE q.1 q.2‖ₑ^(2:ℝ)) (volume.restrict (U×ˢIoo gy gx)):=fun k=>(((pd (nr k) (g3 k)).sub (by rwa[show ofReal 2=2 by norm_num])).aestronglyMeasurable.enorm.pow_const 2)
    rw[dM q2]
    calc
      (∑' k:ℕ,∫⁻ q in U×ˢIoo gy gx,‖wk k q.1 q.2-wE q.1 q.2‖ₑ^(2:ℝ))≤∑' k:ℕ,ofReal ((1/4:ℝ)^k):=c4 (fun k=>by
       have oy:MemLp (fun q:f4 n × ℝ=>wk k q.1 q.2-wE q.1 q.2)
         (ofReal 2) (volume.restrict (U×ˢIoo gy gx)):=
        (pd (nr k) (g3 k)).sub (by rwa[show ofReal 2=2 by norm_num])
       have sR:Integrable (fun q:f4 n × ℝ=>‖wk k q.1 q.2-wE q.1 q.2‖^(2:ℝ))
         (volume.restrict (U×ˢIoo gy gx)):=by
        simpa using oy.integrable_norm_rpow (by norm_num) ae
       have hl:(∫⁻ q in U×ˢIoo gy gx,‖wk k q.1 q.2-wE q.1 q.2‖ₑ^(2:ℝ))=
         ofReal (∫ q in U×ˢIoo gy gx,‖wk k q.1 q.2-wE q.1 q.2‖^(2:ℝ)):=by
        rw[aA sR
         (ac _ (fun _=>o (l _) _))]
        refine bi (fun q=>?_)
        rw[← bv,av (l _),au (l _) dh]
       rw[hl];refine aL ?_
       have j1:=Bj k (nr k) (g3 k) (jD k);have:((1/2:ℝ)^k)^2=(1/4:ℝ)^k:=by rw[← pow_mul,cj,pow_mul];norm_num
       linarith)
     _=ofReal (∑' k:ℕ,(1/4:ℝ)^k):=
       (cb (fun _=>by positivity)
        (cg (r:=(1/4:ℝ)) (by norm_num) (by norm_num))).symm
     _<⊤:=bt
   have q2:∀ k,AEMeasurable (fun q:f4 n × ℝ=>‖wk k q.1 q.2-wE q.1 q.2‖ₑ^(2:ℝ)) (volume.restrict (U×ˢIoo gy gx)):=fun k=>(((pd (nr k) (g3 k)).sub (by rwa[show ofReal 2=2 by norm_num])).aestronglyMeasurable.enorm.pow_const 2)
   have EE:=ae_restrict_of_ae_restrict_of_subset ii
    (eE (AEMeasurable.tsum q2) kL.ne)
   filter_upwards[EE,cX (jY.prod ap)] with q hq hqI
   have sM:=(cK c9).comp
    (bI hq.ne)
   have tF:Tendsto (fun k=>|wk k q.1 q.2-wE q.1 q.2|^2) atTop (nhds 0):=
    sM.congr (fun k=>by
     dsimp only[Function.comp_apply];rw[← bN,aK,← bv,toReal_enorm,Y,Y,abs_abs])
   have uw:Tendsto (fun k=>|wk k q.1 q.2-wE q.1 q.2|) atTop (nhds 0):=by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp tF).congr
     (fun k=>Real.sqrt_sq (aN _))
   have C2:wE q.1 q.2=w q.1 q.2:=eU hqI.2.1;rw[← C2];exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using uw)
  filter_upwards[xP] with q hq
  exact hq.limUnder_eq
 have qJ:∀ s∈Icc gw gX,
   (1/2:ℝ)*(∫ x in U,(wT x s)^2)+(∫ q in U×ˢIoo gw s,inner ℝ (H q.1 q.2) (dw q.1 q.2))=0:=by
  intro s hs;have sO:s∈Icc ho gX:=m9 hs
  have AW:∀ k,(1/2:ℝ)*(∫ x in U,(wk k x s)^2)+
    (∫ q in U×ˢIoo ho s,
     inner ℝ (gP gy gx (g3 k) (HE q.1) q.2)
      (gP gy gx (g3 k) (lL q.1) q.2))=0:=fun k=>by
   have xa:nr k≤nL:=(jD k).trans ((rd k).trans (a7 _ _))
   have hc:=ctx.combo gy gx i7 wE lL HE vc si zG wM 1 0 (nr k) (nr k)
    ho s (g3 k) (g3 k) sO.1
    (by rw[max_self];have:=xa.trans (a7 _ _);dsimp[gy,ho];linarith)
    (by rw[max_self];have:=xa.trans (a5 _ _);linarith[hs.2])
   have Ad:∀ x,gP gy gx (g3 k) (wE x) ho=0 :=
    lI (nr k) (g3 k) ho
     (by have:=xa.trans (a7 _ _);dsimp[ho];linarith)
   simp only[c7,fh,cv,ec,dS,Ad,zero_pow en,e8,cB,cY] at hc;exact hc
  have rp:Tendsto (fun k=>∫ x in U,(wk k x s)^2) atTop
    (nhds (∫ x in U,(wT x s)^2)):=by
   have yl:Tendsto (fun k=>(eLpNorm (fun x=>wk k x s) 2 (f3 U)).toReal)
     atTop (nhds (eLpNorm (fun x=>wT x s) 2 (f3 U)).toReal):=by
    refine Metric.tendsto_atTop.mpr (fun ε iH=>?_)
    have ht:Tendsto (fun k:ℕ=>2*(1/2:ℝ)^k) atTop (nhds 0):=by
     simpa using (cG (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).const_mul 2
    obtain⟨K,hK⟩:=(ht.eventually (cL iH)).exists;refine⟨K,fun k hk=>?_⟩
    rw[bp,eK]
    exact(j6 (jM s sO).2.1 (i4 k s).1).trans_lt
     (bB (bO (by positivity)
      ((jM s sO).2.2 k))
      (bB (O
       (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by norm_num)) hK))
   have yI:(fun k=>(eLpNorm (fun x=>wk k x s) 2 (f3 U)).toReal^2)=fun k=>∫ x in U,(wk k x s)^2:=funext (fun k=>(ctx.int_sq _ (i4 k s).1).symm)
   simpa only [yI,← ctx.int_sq _ (jM s sO).2.1] using yl.pow 2
  have uJ:Tendsto (fun k=>∫ q in U×ˢIoo ho s,
    inner ℝ (gP gy gx (g3 k) (HE q.1) q.2)
     (gP gy gx (g3 k) (lL q.1) q.2)) atTop
    (nhds (∫ q in U×ˢIoo ho s,inner ℝ (HE q.1 q.2) (lL q.1 q.2))):=by
   rw[e5];intro ε iH;obtain⟨h7,iR,pv⟩:=kB hp ctx si.2.1 zG iH;obtain⟨K,hK⟩:=c6 (1/h7);refine⟨K,fun k hk=>?_⟩
   have j3:nr k≤h7:=((jD k).trans ((rd k).trans (a5 _ _))).trans
    (by
      rw[dV (by positivity)]
      have:1<(K:ℝ)*h7:=(a9 iR).mp hK;have EY:(K:ℝ)≤(k:ℝ)+1:=by exact_mod_cast bV hk (ct k)
      nlinarith)
   simpa [bp] using pv (nr k) (g3 k) j3 ho s
    (by dsimp[gy,ho];linarith) (hs.2.trans hbt.le)
  have uK:(∫ q in U×ˢIoo ho s,inner ℝ (HE q.1 q.2) (lL q.1 q.2))=∫ q in U×ˢIoo gw s,inner ℝ (H q.1 q.2) (dw q.1 q.2):=by
   have hS:gp (U×ˢIoo gw s):=jY.prod ap
   have tH:(U×ˢIoo gw s) ∩ (U×ˢIoo ho s)=U×ˢIoo gw s :=
    inter_eq_left.mpr (el eC (fun t ht=>⟨by dsimp[ho];linarith[ht.1],ht.2⟩))
   conv_rhs=>rw[← tH,← ej hS,← aI hS]
   refine bn (jY.prod ap) (fun q hq=>?_)
   by_cases ht:gw<q.2
   ·have hm:q∈U×ˢIoo gw s:=⟨hq.1,ht,hq.2.2⟩
    simp[HE,lL,ht,indicator_of_mem hm]
   ·have hm:q∉U×ˢIoo gw s:=fun h=>ht h.2.1
    rw[aC hm];simp[HE,lL,ht]
  rw[uK] at uJ
  exact b7 ((rp.const_mul (1/2)).add uJ)
   (tendsto_const_nhds.congr (fun k=>(AW k).symm))
 exact⟨wT,⟨fun s hs=>pe.1 s (m9 hs),
  fun s hs ε iH=>let⟨d,hd,hds⟩:=pe.2 s (m9 hs) ε iH
   ⟨d,hd,fun s' sO h=>hds s' (m9 sO) h⟩⟩,
  xS,xT,qJ⟩
end P4B
namespace P5
open P12
lemma ml {a b r r':ℝ} (ha:0≤a) (hb:0≤b) (iI:r.HolderConjugate r'):
  a*b≤a^r/r+b^r'/r':=by
 have h:=a8 (w₁:=1/r) (w₂:=1/r')
  (p₁:=a^r) (p₂:=b^r') (one_div_nonneg.mpr iI.pos.le)
  (one_div_nonneg.mpr iI.symm.pos.le)
  (o ha _) (o hb _)
  (by simpa [dp] using iI.inv_add_inv_eq_one)
 rwa[← af ha,← af hb,aw iI.pos.ne',aw iI.symm.pos.ne',ay,ay,br,br] at h
lemma sU {a b p ε:ℝ} (hp:1<p) (iH:0<ε) (ha:0≤a) (hb:0≤b):
  a*b≤ε*a^p+((p*ε)^(-(1/p))*b)^(p/(p-1))/(p/(p-1)):=by
 have gV:0<p:=zero_lt_one.trans hp;set p':ℝ:=p/(p-1)
 have iI:p.HolderConjugate p':=Real.holderConjugate_iff.mpr
  ⟨hp,by simp only[p'];field_simp[show p-1≠0 by linarith,gV.ne'];ring⟩
 set s:ℝ:=(p*ε)^(1/p);have hs:0<s:=by positivity
 have h:=a8 (w₁:=1/p) (w₂:=1/p')
  (p₁:=(s*a)^p) (p₂:=(s⁻¹*b)^p') (by positivity) (by positivity)
  (by positivity) (by positivity) (by simpa [dp] using iI.inv_add_inv_eq_one)
 rw[← af (by positivity),← af (by positivity),aw gV.ne',aw iI.symm.pos.ne',ay,ay] at h
 have hl:s*a*(s⁻¹*b)=a*b:=by field_simp[hs.ne']
 have vp:1/p*(s*a)^p=ε*a^p:=by
  rw[aD hs.le ha];dsimp only[s];rw[← af (by positivity),bE gV.ne',ay]
  field_simp[gV.ne']
 have Dm:s⁻¹=(p*ε)^(-(1/p)):=by
  dsimp only[s];rw[e9 (by positivity)]
 rw[hl,vp] at h;refine h.trans (cl ?_ _)
 rw[br];refine b2 (a6 ?_) iI.symm.pos.le
 rw[Dm]
lemma add_rpow_le {p a b:ℝ} (hp:1≤p) (ha:0≤a) (hb:0≤b):
  (a+b)^p≤(2:ℝ)^(p-1)*(a^p+b^p):=by
 have:=b8 ⟨a,ha⟩ ⟨b,hb⟩ hp
 exact_mod_cast this
lemma int_rpow {α E:Type*} [f8 α] {μ:Measure α} [f5 E]
  {r:ℝ} (hr:0<r) {f:α→E} (hf:MemLp f (ofReal r) μ):
  Integrable (fun x=>‖f x‖^r) μ:=by
 simpa [ad hr.le] using
  hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ae
lemma g5 {α E:Type*} [f8 α] {μ:Measure α} [f5 E]
  {r:ℝ} (hr:0<r) {f:α→E} (hm:gl f μ)
  (hi:Integrable (fun x=>‖f x‖^r) μ):MemLp f (ofReal r) μ:=by
 refine⟨hm,?_⟩
 rw[az (ENNReal.ofReal_ne_zero_iff.mpr hr)
  ae,ad hr.le]
 refine aX (by positivity) ?_
 have hc:(∫⁻ x,‖f x‖ₑ^r ∂μ)=∫⁻ x,‖‖f x‖^r‖ₑ ∂μ:=bi (fun x=>by
  rw[← bv (f x),av (l (f x)),av (o (l (f x)) r),au (l (f x)) hr.le])
 exact(cC hc hi.2).ne
lemma h8 {α E:Type*} [f8 α] {μ:Measure α} [f5 E]
  {r:ℝ} (hr:0<r) {f:α→E} (hf:MemLp f (ofReal r) μ):
  (eLpNorm f (ofReal r) μ).toReal^r=∫ x,‖f x‖^r ∂μ:=by
 have hi:=int_rpow hr hf;have ku:0≤∫ x,‖f x‖^r ∂μ:=ao (fun _=>o (l _) _)
 have hl:(∫⁻ x,‖f x‖ₑ^r ∂μ)=ofReal (∫ x,‖f x‖^r ∂μ):=by
  rw[aA hi
   (ac _ (fun _=>o (l _) _))]
  exact bi (fun x=>by
   rw[← bv (f x),av (l _),au (l _) hr.le])
 rw[az (ENNReal.ofReal_ne_zero_iff.mpr hr)
  ae,ad hr.le,hl,← bN,
  ad ku,← af ku,bE hr.ne',ay]
lemma kW {α:Type*} [f8 α] {μ:Measure α} {f:α→ℝ}
  (hf:MemLp f 2 μ):Integrable (fun x=>(f x)^2) μ:=by
 simpa using hf.integrable_norm_pow (by norm_num:(2:ℕ)≠0)
structure ox (n:ℕ) (p gA gz:ℝ) (U:Set (f4 n)) where
 op_struct:∀ M:f4 n →L[ℝ] f4 n,gF gA gz M→∀ ζ:f4 n,
  gA^(p/2)*‖ζ‖^p ≤ inner ℝ (gC p M ζ) ζ∧‖gC p M ζ‖≤gz^(p/2)*‖ζ‖^(p-1)
 op_cont:∀ {X:Type} [TopologicalSpace X] (M:X→f4 n →L[ℝ] f4 n),Continuous M→(∀ x,gF gA gz (M x))→Continuous (fun q:X × f4 n=>gC p (M q.1) q.2)
 pot_deriv:∀ M:f4 n →L[ℝ] f4 n,gF gA gz M→∀ a b:f4 n,HasDerivAt (fun t:ℝ=>gB p M (a+t•b)) (inner ℝ (gC p M a) b) 0
 op_mono:∀ M:f4 n →L[ℝ] f4 n,gF gA gz M→∀ ζ η:f4 n,0 ≤ inner ℝ (gC p M ζ - gC p M η) (ζ - η)
 mid_ge:2≤p→∀ M:f4 n →L[ℝ] f4 n,gF gA gz M→∀ ζ η:f4 n,
  (2:ℝ)^(1-4*p)*gA^(p/2)*‖ζ - η‖^p≤(1/2)*gB p M ζ+(1/2)*gB p M η - gB p M ((2⁻¹:ℝ)•(ζ+η))
 mid_lt:p<2→∀ M:f4 n →L[ℝ] f4 n,gF gA gz M→∀ ζ η:f4 n,
  (1/32:ℝ)*(p-1)*gz^((p-2)/2)*gA*((2:ℝ)*(‖ζ‖+‖η‖))^(p-2)*‖ζ - η‖^2≤(1/2)*gB p M ζ+(1/2)*gB p M η - gB p M ((2⁻¹:ℝ)•(ζ+η))
 rev_hold:∀ {α:Type} [f8 α] (μ:Measure α) (f g:α→f4 n),p<2→MemLp f (ofReal p) μ→MemLp g (ofReal p) μ →
  ∀ c>0,∀ D:α→ℝ,Integrable D μ→(∀ᵐ x ∂μ,c*(‖f x‖+‖g x‖)^(p-2)*‖f x-g x‖^2≤D x)→
   ∫ x,‖f x-g x‖^p ∂μ≤((∫ x,D x ∂μ)/c)^(p/2)*(∫ x,(‖f x‖+‖g x‖)^p ∂μ)^((2-p)/2)
 w0_zero:InW01p p U 0 0
 w0_test:∀ φ:f4 n→ℝ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U→InW01p p U φ (gradX φ)
 w0_congr:∀ f f' df df',InW01p p U f df→f=ᵐ[f3 U] f'→df=ᵐ[f3 U] df'→InW01p p U f' df'
 w0_add:∀ ky kx kq kp,InW01p p U ky kq→InW01p p U kx kp→InW01p p U (ky+kx) (kq+kp)
 w0_smul:∀ (c:ℝ) f df,InW01p p U f df→InW01p p U (c•f) (c•df)
 w0_closed:∀ (fs:ℕ→f4 n→ℝ) (dfs:ℕ→f4 n→f4 n) f df,(∀ k,InW01p p U (fs k) (dfs k))→MemLp f (ofReal p) (f3 U)→MemLp df (ofReal p) (f3 U)→Tendsto (fun k=>eLpNorm (f-fs k) (ofReal p) (f3 U)) atTop (nhds 0)→Tendsto (fun k=>eLpNorm (df-dfs k) (ofReal p) (f3 U)) atTop (nhds 0)→InW01p p U f df
 Cp:ℝ
 hCp:0<Cp
 poincare:∀ f df,InW01p p U f df →
  eLpNorm f (ofReal p) (f3 U)≤ofReal Cp*eLpNorm df (ofReal p) (f3 U)
lemma nu {n:ℕ} {p gA gz:ℝ} (hp2:p<2)
  (sw:∀ (M:f4 n →L[ℝ] f4 n),gF gA gz M→∀ ζ η:f4 n,
   (1/32:ℝ)*(p-1)*gz^((p-2)/2)*gA*(2*(‖ζ‖+‖η‖))^(p-2)*‖ζ - η‖^2 ≤
    (1/2)*gB p M ζ+(1/2)*gB p M η -
     gB p M ((2⁻¹:ℝ)•(ζ+η)))
  {M:f4 n × ℝ→f4 n →L[ℝ] f4 n} (hMs:∀ q,gF gA gz (M q))
  (uj uk:f4 n × ℝ→f4 n) (q:f4 n × ℝ)
  (ku:0≤(1/2)*gB p (M q) (uj q)+(1/2)*gB p (M q) (uk q) -
   gB p (M q) ((2⁻¹:ℝ)•(uj q+uk q))):
  ((1/32:ℝ)*(p-1)*gz^((p-2)/2)*gA*(2:ℝ)^(p-2))*(‖uj q‖+‖uk q‖)^(p-2)*‖uj q-uk q‖^2 ≤
   (1/2)*gB p (M q) (uj q)+(1/2)*gB p (M q) (uk q) -
    gB p (M q) ((2⁻¹:ℝ)•(uj q+uk q)):=by
 have _:=hp2;by_cases h0:‖uj q‖+‖uk q‖=0
 ·have h1:uj q=0:=norm_le_zero_iff.mp (by linarith[l (uj q),l (uk q)])
  have h2:uk q=0:=norm_le_zero_iff.mp (by linarith[l (uj q),l (uk q)])
  rw[h1,h2] at ku ⊢;rw[dl,norm_zero,show(0:ℝ)^2=0 by norm_num,cB];exact ku
 ·have kn:0<‖uj q‖+‖uk q‖:=dA (cO (l _) (l _)) (Ne.symm h0)
  have hm:=sw (M q) (hMs q) (uj q) (uk q);rw[aD dh kn.le] at hm;exact(a6 (by ring)).trans hm
lemma lh {α E:Type*} [f8 α] {μ:Measure α}
  [f5 E] {p R S:ℝ} (hp:1<p) {u v:α→E}
  (hu:MemLp u (ofReal p) μ) (hv:MemLp v (ofReal p) μ)
  (hub:(∫ q,‖u q‖^p ∂μ)≤R) (hvb:(∫ q,‖v q‖^p ∂μ)≤R)
  (hRS:(2:ℝ)^p*R≤S):
  (∫ q,(‖u q‖+‖v q‖)^p ∂μ)≤S:=by
 have gV:0<p:=zero_lt_one.trans hp;have iu:=int_rpow gV hu;have iv:=int_rpow gV hv
 have is0:Integrable (fun q=>(‖u q‖+‖v q‖)^p) μ :=
  ((iu.add iv).const_mul ((2:ℝ)^(p-1))).mono'
   (((hu.aestronglyMeasurable.norm.add hv.aestronglyMeasurable.norm).aemeasurable.pow_const
    p).aestronglyMeasurable)
   (ac _ fun q=>by
    rw[ak (o (by positivity) _)]
    exact add_rpow_le hp.le (l _) (l _))
 calc
   (∫ q,(‖u q‖+‖v q‖)^p ∂μ)≤(2:ℝ)^(p-1)*((∫ q,‖u q‖^p ∂μ)+(∫ q,‖v q‖^p ∂μ)):=by
    rw[← aP iu iv,← al]
    exact aR is0 ((iu.add iv).const_mul _)
     fun _=>add_rpow_le hp.le (l _) (l _)
  _≤(2:ℝ)^(p-1)*(2*R):=
    O (by linarith) (by positivity)
  _=(2:ℝ)^p*R:=by
    rw[← cx,← bc (by norm_num:(2:ℝ)≠0)]
    congr 1;congr 1;ring
  _≤S:=hRS
lemma mP {p cc S τ ε I1 I2 D:ℝ} (hp:1<p) (hp2:p<2)
  (uP:0<cc) (hS:0<S) (iU:0<τ) (iH:0<ε)
  (BM:0≤I1) (xf:0≤I2) (hI1:I1≤cc*((τ*ε^p/2)/S^((2-p)/2))^(2/p))
  (hI2:I2≤S) (qQ:D≤(I1/cc)^(p/2)*I2^((2-p)/2)):
  D<τ*ε^p:=by
 have gV:0<p:=zero_lt_one.trans hp;let d:ℝ:=cc*((τ*ε^p/2)/S^((2-p)/2))^(2/p)
 calc
  D≤(d/cc)^(p/2)*S^((2-p)/2):=
    qQ.trans (bL
     (an (dx BM uP.le) (b2 hI1 uP.le)
      (by positivity))
     (an xf hI2 (by linarith))
     (o xf _) (by positivity))
  _=τ*ε^p/2:=by
    have h1:(d/cc)^(p/2)=(τ*ε^p/2)/S^((2-p)/2):=by
     dsimp only[d];rw[mul_div_cancel_left₀ _ uP.ne',← af (by positivity),show(2/p)*(p/2)=1 by field_simp[gV.ne'],ay]
    rw[h1,c3 _ (by positivity)]
  _<τ*ε^p:=d8 (by positivity)
lemma lg {α E:Type*} [f8 α] {μ:Measure α}
  [f5 E] {p ε:ℝ} [Fact (1≤ofReal p)] (gV:0<p) (iH:0<ε) {f g:α→E}
  (hf:MemLp f (ofReal p) μ) (hg:MemLp g (ofReal p) μ)
  (j1:(∫ x,‖f x-g x‖^p ∂μ)<ε^p):
  dist (hf.toLp f) (hg.toLp g)<ε:=by
 have ol:eLpNorm (hf.toLp f-hg.toLp g) (ofReal p) μ=eLpNorm (f-g) (ofReal p) μ:=bs (by
  filter_upwards[bW (hf.toLp f) (hg.toLp g),hf.coeFn_toLp,hg.coeFn_toLp]
   with x h1 h2 h3;rw[h1,Pi.sub_apply,h2,h3];rfl)
 have Ed:dist (hf.toLp f) (hg.toLp g)^p=∫ x,‖f x-g x‖^p ∂μ:=by
  rw[bA,b9,ol,h8 gV (hf.sub hg)];rfl
 by_contra pz
 linarith[Ed,j1,an iH.le (le_of_not_gt pz) gV.le]
lemma mi {n:ℕ} {p gA gz τ R:ℝ} (hp:1<p) (hp2:p<2)
  (h1:0<gA) (il:gA≤gz) (iU:0<τ) (hR:0≤R)
  {U:Set (f4 n)} {M:f4 n × ℝ→f4 n →L[ℝ] f4 n}
  (hMs:∀ q,gF gA gz (M q))
  (sw:∀ M:f4 n →L[ℝ] f4 n,gF gA gz M→∀ a b:f4 n,
   ((1/32:ℝ)*(p-1)*gz^((p-2)/2)*gA)*(2*(‖a‖+‖b‖))^(p-2)*‖a-b‖^2 ≤
    (1/2)*gB p M a+(1/2)*gB p M b -
     gB p M ((2⁻¹:ℝ)•(a+b)))
  {ta tb:ℝ}
  (hrev0:∀ u v:f4 n × ℝ→f4 n,MemLp u (ofReal p) (volume.restrict (U×ˢIoo ta tb))→MemLp v (ofReal p) (volume.restrict (U×ˢIoo ta tb))→∀ c>0,∀ D:f4 n × ℝ→ℝ,Integrable D (volume.restrict (U×ˢIoo ta tb))→
   (∀ᵐ x ∂(volume.restrict (U×ˢIoo ta tb)),c*(‖u x‖+‖v x‖)^(p-2)*‖u x-v x‖^2≤D x)→
   (∫ x in U×ˢIoo ta tb,‖u x-v x‖^p)≤
    ((∫ x in U×ˢIoo ta tb,D x)/c)^(p/2)*(∫ x in U×ˢIoo ta tb,(‖u x‖+‖v x‖)^p)^((2-p)/2)) {du:f4 n × ℝ→f4 n}
  (hdu:MemLp du (ofReal p) (volume.restrict (U×ˢIoo ta tb)))
  {dg:ℕ→f4 n→f4 n}
  (hdg:∀ j,MemLp (dg j) (ofReal p) (f3 U))
  (jE:∀ g:f4 n→f4 n,MemLp g (ofReal p) (f3 U)→
   MemLp (fun q:f4 n × ℝ=>g q.1) (ofReal p)
    (volume.restrict (U×ˢIoo ta tb))∧
   (∫ q in U×ˢIoo ta tb,‖g q.1‖^p)=τ*∫ x in U,‖g x‖^p)
  (mB:∀ j,(∫ q in U×ˢIoo ta tb,‖du q+dg j q.1‖^p)≤R)
  (pC:∀ j k,Integrable (fun q =>
   (1/2)*gB p (M q) (du q+dg j q.1)+(1/2)*gB p (M q) (du q+dg k q.1) -
    gB p (M q) ((2⁻¹:ℝ)•((du q+dg j q.1)+(du q+dg k q.1))))
   (volume.restrict (U×ˢIoo ta tb)))
  (rW:∀ j k q,0 ≤
   (1/2)*gB p (M q) (du q+dg j q.1)+(1/2)*gB p (M q) (du q+dg k q.1) -
    gB p (M q) ((2⁻¹:ℝ)•((du q+dg j q.1)+(du q+dg k q.1))))
  (nH:∀ j k,(∫ q in U×ˢIoo ta tb,
   ((1/2)*gB p (M q) (du q+dg j q.1)+(1/2)*gB p (M q) (du q+dg k q.1) -
    gB p (M q) ((2⁻¹:ℝ)•((du q+dg j q.1)+(du q+dg k q.1)))))≤
   (1/2)*(1/((j:ℝ)+1)+1/((k:ℝ)+1)))
  {ε:ℝ} (iH:0<ε):
  ∃ K:ℕ,∀ j ≥ K,∀ k ≥ K,(∫ x in U,‖dg j x-dg k x‖^p)<ε^p:=by
 have h2:0<gz:=aE h1 il;have h1p:0<p-1:=sub_pos.mpr hp;let cc:ℝ:=(1/32:ℝ)*(p-1)*gz^((p-2)/2)*gA*(2:ℝ)^(p-2);have uP:0<cc:=by positivity
 let S:ℝ:=(2:ℝ)^p*(R+1);have hS:0<S:=by positivity
 let d:ℝ:=cc*((τ*ε^p/2)/S^((2-p)/2))^(2/p);have hd:0<d:=by positivity
 obtain⟨K,hK⟩:=c6 (1/d);refine⟨K,fun j hj k hk=>?_⟩
 have BK:1<(K:ℝ)*d:=(a9 hd).mp hK
 have j1:(1/2)*(1/((j:ℝ)+1)+1/((k:ℝ)+1))<d:=by
  have i8:1/((j:ℝ)+1)<d:=(a9 (by positivity)).mpr (by
   have Ch:(K:ℝ)≤(j:ℝ)+1:=by exact_mod_cast hj.trans (ct j)
   have:=BK.trans_le (aa Ch hd.le);rwa[cj] at this)
  have kb:1/((k:ℝ)+1)<d:=(a9 (by positivity)).mpr (by
   have hkK:(K:ℝ)≤(k:ℝ)+1:=by exact_mod_cast hk.trans (ct k)
   have:=BK.trans_le (aa hkK hd.le);rwa[cj] at this)
  linarith
 have vj:=hdu.add (jE _ (hdg j)).1;have vk:=hdu.add (jE _ (hdg k)).1
 have qQ:=hrev0 _ _ vj vk cc uP _ (pC j k)
  (ac _ fun q=>nu hp2 sw hMs _ _ q (rW j k q))
 have Av:=lh hp vj vk (mB j) (mB k)
  (O (eN fB)
   (o dh p))
 have hl2:(∫ q in U×ˢIoo ta tb,‖(du q+dg j q.1)-(du q+dg k q.1)‖^p)=τ*∫ x in U,‖dg j x-dg k x‖^p:=by
  simpa only [add_sub_add_left_eq_sub,Pi.sub_apply] using (jE _ ((hdg j).sub (hdg k))).2
 refine eQ ?_ iU.le
 rw[← hl2]
 exact mP hp hp2 uP hS iU iH (ao (rW j k))
  (ao fun _=>o (cO (l _) (l _)) _)
  ((nH j k).trans j1.le) Av qQ
lemma nQ {α zv zu:Type*} [f8 α] {μ:Measure α}
  [f5 zv] [f6 ℝ zv] [f5 zu] [f6 ℝ zu]
  {p C:ℝ} [Fact (1≤ofReal p)] (hC:0<C)
  {ky kx:α→zv} {kN kM:α→zu}
  (oU:MemLp ky (ofReal p) μ) (oT:MemLp kx (ofReal p) μ)
  (ob:MemLp kN (ofReal p) μ) (oa:MemLp kM (ofReal p) μ)
  (Dz:eLpNorm (ky+(-1:ℝ)•kx) (ofReal p) μ≤ofReal C*eLpNorm (kN+(-1:ℝ)•kM) (ofReal p) μ):
  dist (oU.toLp ky) (oT.toLp kx)≤C*dist (ob.toLp kN) (oa.toLp kM):=by
 have cg1:eLpNorm (oU.toLp ky-oT.toLp kx) (ofReal p) μ=eLpNorm (ky+(-1:ℝ)•kx) (ofReal p) μ:=bs (by
  filter_upwards[bW (oU.toLp ky) (oT.toLp kx),oU.coeFn_toLp,oT.coeFn_toLp]
   with x h1 h2 h3;rw[h1];simp[h2,h3,sub_eq_add_neg])
 have cg2:eLpNorm (ob.toLp kN-oa.toLp kM) (ofReal p) μ=eLpNorm (kN+(-1:ℝ)•kM) (ofReal p) μ:=bs (by
  filter_upwards[bW (ob.toLp kN) (oa.toLp kM),ob.coeFn_toLp,oa.coeFn_toLp]
   with x h1 h2 h3;rw[h1];simp[h2,h3,sub_eq_add_neg])
 rw[bA,bA,b9,b9,cg1,cg2];have mE:ofReal C*eLpNorm (kN+(-1:ℝ)•kM) (ofReal p) μ≠⊤:=dI ae (ob.add (oa.const_smul (-1:ℝ))).eLpNorm_lt_top.ne
 exact(bz mE Dz).trans_eq
  (by rw[dF,ad hC.le])
lemma jK {α E:Type*} [f8 α] {μ:Measure α}
  [f5 E] {q:ENNReal} [Fact (1≤q)] (hq:q≠⊤)
  {fs:ℕ→α→E} (md:∀ k,MemLp (fs k) q μ) {iT:Lp E q μ}
  (ht:Tendsto (fun k=>(md k).toLp (fs k)) atTop (nhds iT)):
  Tendsto (fun k=>eLpNorm ((iT:α→E)-fs k) q μ) atTop (nhds 0):=by
 have _:=hq
 have h0:Tendsto (fun k=>ofReal ‖iT-(md k).toLp (fs k)‖) atTop (nhds 0):=by
  simpa only [d5] using cq
   ((tendsto_iff_norm_sub_tendsto_zero.mp ht).congr fun k=>dB _ _)
 refine h0.congr fun k=>?_
 rw[b9,bo (Lp.memLp _).eLpNorm_lt_top.ne]
 exact bs (by
  filter_upwards[bW iT ((md k).toLp (fs k)),(md k).coeFn_toLp] with x a b
  rw[a,Pi.sub_apply,b,Pi.sub_apply])
lemma ms {α E:Type*} [f8 α] {μ:Measure α}
  [f5 E] {q:ENNReal} [Fact (1≤q)] (tM:q≠0)
  {us:ℕ→Lp E q μ} {hT:Lp E q μ} (ht:Tendsto us atTop (nhds hT)):
  ∃ φ:ℕ→ℕ,go φ∧∀ᵐ x ∂μ,Tendsto (fun k=>(us (φ k):α→E) x) atTop (nhds ((hT:α→E) x)):=
 (tendstoInMeasure_of_tendsto_eLpNorm tM
  (fun k=>Lp.aestronglyMeasurable (us k)) (Lp.aestronglyMeasurable hT)
  (by
    have h0:Tendsto (fun k=>ofReal ‖us k-hT‖) atTop (nhds 0):=by
     simpa only [d5] using
      cq (tendsto_iff_norm_sub_tendsto_zero.mp ht)
    refine h0.congr fun k=>?_
    rw[b9,bo (Lp.memLp _).eLpNorm_lt_top.ne];exact bs (bW (us k) hT))).exists_seq_tendsto_ae
lemma qy {α:Type*} [f8 α] {μ:Measure α} {f g:α→ℝ}
  (hf:MemLp f 2 μ) (hg:MemLp g 2 μ):Integrable (fun x=>f x*g x) μ :=
 ((kW hf).add (kW hg)).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  (ac _ fun x=>by
   rw[Y,bU];have h1:0≤(|f x| - |g x|)^2:=aG _;have i8:2*(|f x| * |g x|)≤|f x|^2+|g x|^2:=by linarith[show(|f x| - |g x|)^2=|f x|^2-2*(|f x| * |g x|)+|g x|^2 by ring]
   have ku:0≤|f x| * |g x|:=aF (aN _) (aN _);have h2:=cJ (f x);have h3:=cJ (g x);change |f x| * |g x|≤f x^2+g x^2;linarith)
lemma l9 {α:Type*} [f8 α] {μ:Measure α}
  {fs:ℕ→α→ℝ} {g:α→ℝ} (md:∀ k,MemLp (fs k) 2 μ) (hg:MemLp g 2 μ)
  {iT:Lp ℝ 2 μ} (ht:Tendsto (fun k=>(md k).toLp (fs k)) atTop (nhds iT)):
  Tendsto (fun k=>∫ x,(fs k x-g x)^2 ∂μ) atTop
   (nhds (∫ x,((iT:α→ℝ) x-g x)^2 ∂μ)):=by
 have h1:Tendsto (fun k=>‖(md k).toLp (fs k)-hg.toLp g‖^2) atTop
   (nhds (‖iT-hg.toLp g‖^2)):=((ht.sub_const _).norm).pow 2
 have oF:∀ (u:Lp ℝ 2 μ) (f:α→ℝ),(u:α→ℝ)=ᵐ[μ] f→MemLp f 2 μ→‖u-hg.toLp g‖^2=∫ x,(f x-g x)^2 ∂μ:=fun u f huf Cg=>by
  have uI:ofReal 2=2:=by norm_num
  have hm:MemLp (fun x=>f x-g x) (ofReal 2) μ:=by rw[uI];exact Cg.sub hg
  have hc:eLpNorm (u-hg.toLp g) 2 μ=eLpNorm (fun x=>f x-g x) (ofReal 2) μ:=by
   rw[uI];refine bs ?_
   filter_upwards[bW u (hg.toLp g),huf,hg.coeFn_toLp] with x a b c
   rw[a,Pi.sub_apply,b,c]
  rw[b9,← aK,hc,h8 cu hm];exact aq (ac _ fun x=>by dsimp only;rw[aK,Y,cJ])
 rw[← oF iT iT EventuallyEq.rfl (Lp.memLp iT)];exact h1.congr fun k=>oF _ (fs k) (md k).coeFn_toLp (md k)
lemma kQ {n:ℕ} {p:ℝ} (hp:1<p) [Fact (1≤ofReal p)]
  {U:Set (f4 n)} {ta tb:ℝ} (oE:ta<tb)
  {dgs:ℕ→f4 n→f4 n} (hdgm:∀ k,MemLp (dgs k) (ofReal p) (f3 U))
  {jq:Lp (f4 n) (ofReal p) (volume.restrict U)}
  (ht:Tendsto (fun k=>(hdgm k).toLp (dgs k)) atTop (nhds jq))
  (jE:∀ g:f4 n→f4 n,MemLp g (ofReal p) (f3 U)→
   MemLp (fun q:f4 n × ℝ=>g q.1) (ofReal p)
    (volume.restrict (U×ˢIoo ta tb))∧
   (∫ q in U×ˢIoo ta tb,‖g q.1‖^p)=(tb-ta)*∫ x in U,‖g x‖^p)
{H0:f4 n × ℝ→f4 n}
  (Cq:MemLp H0 (ofReal (p/(p-1))) (volume.restrict (U×ˢIoo ta tb))):
  Tendsto (fun k=>∫ q in U×ˢIoo ta tb,inner ℝ (H0 q) (dgs k q.1-(jq:f4 n→f4 n) q.1))
   atTop (nhds 0):=by
 have gV:0<p:=zero_lt_one.trans hp;have iU:0<tb-ta:=sub_pos.mpr oE;let CH:ℝ:=(∫ q in U×ˢIoo ta tb,‖H0 q‖^(p/(p-1)))^(1/(p/(p-1)))*(tb-ta)^(1/p)
 have ym:Tendsto (fun k=>CH*‖(hdgm k).toLp (dgs k)-jq‖) atTop (nhds 0):=by
  simpa only [cB] using (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul CH
 refine squeeze_zero_norm (fun k=>?_) ym
 have oy:MemLp (fun x=>dgs k x-(jq:f4 n→f4 n) x)
   (ofReal p) (volume.restrict U):=(hdgm k).sub (Lp.memLp jq)
 have iI:(p/(p-1)).HolderConjugate p :=
  (Real.holderConjugate_iff.mpr ⟨hp,by
   field_simp[show p-1≠0 by linarith,gV.ne'];ring⟩).symm
 have hE:0<p/(p-1):=c8 gV (sub_pos.mpr hp)
 have qw:|∫ q in U×ˢIoo ta tb,inner ℝ (H0 q) (dgs k q.1-(jq:f4 n→f4 n) q.1)| ≤
   (∫ q in U×ˢIoo ta tb,‖H0 q‖^(p/(p-1)))^(1/(p/(p-1)))*(∫ q in U×ˢIoo ta tb,‖dgs k q.1-(jq:f4 n→f4 n) q.1‖^p)^(1/p):=by
  let gq:f4 n × ℝ→f4 n:=fun q=>dgs k q.1-(jq:f4 n→f4 n) q.1
  have FV:=(jE _ oy).1
  have FT:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (U×ˢIoo ta tb)) iI
   Cq.aestronglyMeasurable.enorm FV.aestronglyMeasurable.enorm
  have h1:(∫⁻ q in U×ˢIoo ta tb,‖inner ℝ (H0 q) (gq q)‖ₑ)≤∫⁻ q in U×ˢIoo ta tb,‖H0 q‖ₑ*‖gq q‖ₑ:=lintegral_mono fun q=>by
   rw[← bv,← bv (H0 q),← bv (gq q),av (l _),av (l _),av (l _),← ci (l _)];exact aL (norm_inner_le_norm _ _)
  have eF:(∫⁻ q in U×ˢIoo ta tb,‖H0 q‖ₑ^(p/(p-1)))=ofReal (∫ q in U×ˢIoo ta tb,‖H0 q‖^(p/(p-1))):=by
   rw[aA (int_rpow hE Cq)
    (ac _ fun _=>o (l _) _)]
   exact bi fun q=>by
    rw[← bv,av (l _),au (l _) hE.le]
  have eG:(∫⁻ q in U×ˢIoo ta tb,‖gq q‖ₑ^p)=ofReal (∫ q in U×ˢIoo ta tb,‖gq q‖^p):=by
   rw[aA (int_rpow gV FV)
    (ac _ fun _=>o (l _) _)]
   exact bi fun q=>by
    rw[← bv,av (l _),au (l _) gV.le]
  rw[eF,eG] at FT
  have vN:ofReal (∫ q in U×ˢIoo ta tb,‖H0 q‖^(p/(p-1))) ^
     (1/(p/(p-1)))*
    ofReal (∫ q in U×ˢIoo ta tb,‖gq q‖^p)^(1/p)≠⊤ :=
   dI
    (aX (by positivity) ae).ne
    (aX (by positivity) ae).ne
  have mN:=bz vN ((enorm_integral_le_lintegral_enorm _).trans (h1.trans FT));rw[← ofReal_norm,Y,ad (aN _),dF,← bN,← bN,ad (ao fun _=>o (l _) _),ad (ao fun _=>o (l _) _)] at mN
  exact mN
 have heq:‖(hdgm k).toLp (dgs k)-jq‖=(∫ x in U,‖dgs k x-(jq:f4 n→f4 n) x‖^p)^(1/p):=by
  have hc:eLpNorm ((hdgm k).toLp (dgs k)-jq) (ofReal p) (f3 U)=eLpNorm (fun x=>dgs k x-(jq:f4 n→f4 n) x) (ofReal p) (f3 U):=
   bs (by
    filter_upwards[bW ((hdgm k).toLp (dgs k)) jq,(hdgm k).coeFn_toLp] with x a b
    rw[a,Pi.sub_apply,b])
  rw[b9,hc,← h8 gV oy,← af ah,aw gV.ne',ay]
 rw[Y];refine qw.trans (a6 ?_)
 rw[(jE _ oy).2,aD iU.le (ao fun _=>o (l _) _),← heq];dsimp only[CH];ring
lemma l7 {α:Type*} [f8 α] {μ:Measure α}
  {w wp ψ:α→ℝ} (hw:MemLp w 2 μ) (hwp:MemLp wp 2 μ) (lk:MemLp ψ 2 μ):
  HasDerivAt (fun t:ℝ=>(1/2:ℝ)*∫ x,((w x+t*ψ x)-wp x)^2 ∂μ)
   (∫ x,(w x-wp x)*ψ x ∂μ) 0:=by
 have i1:Integrable (fun x=>(w x-wp x)^2) μ:=kW (hw.sub hwp)
 have i2:Integrable (fun x=>ψ x^2) μ:=kW lk
 have FE:Integrable (fun x=>(w x-wp x)*ψ x) μ:=qy (hw.sub hwp) lk
 have AF:(fun t:ℝ=>(1/2:ℝ)*∫ x,((w x+t*ψ x)-wp x)^2 ∂μ)=
   fun t=>(1/2)*(∫ x,(w x-wp x)^2 ∂μ)+t*(∫ x,(w x-wp x)*ψ x ∂μ)+((1/2)*∫ x,(ψ x)^2 ∂μ)*t^2:=by
  ext t
  have heq:(fun x=>((w x+t*ψ x)-wp x)^2)=fun x=>(w x-wp x)^2+(2*t)*((w x-wp x)*ψ x)+t^2*(ψ x)^2:=by
   ext x;ring
  have e1:(∫ x,((w x-wp x)^2+(2*t)*((w x-wp x)*ψ x))+t^2*ψ x^2 ∂μ)=
    (∫ x,(w x-wp x)^2+(2*t)*((w x-wp x)*ψ x) ∂μ)+∫ x,t^2*ψ x^2 ∂μ:=aP (i1.add (FE.const_mul (2*t))) (i2.const_mul (t^2))
  have e2:(∫ x,(w x-wp x)^2+(2*t)*((w x-wp x)*ψ x) ∂μ)=(∫ x,(w x-wp x)^2 ∂μ)+∫ x,(2*t)*((w x-wp x)*ψ x) ∂μ:=aP i1 (FE.const_mul (2*t));rw[heq,e1,e2,al,al];ring
 rw[AF];have zm:HasDerivAt (fun t:ℝ=>(1/2)*∫ x,(w x-wp x)^2 ∂μ) 0 0:=cN _ _
 have h2d:HasDerivAt (fun t:ℝ=>t*∫ x,(w x-wp x)*ψ x ∂μ)
   (1*∫ x,(w x-wp x)*ψ x ∂μ) 0:=(dU 0).mul_const _
 have h3d:HasDerivAt (fun t:ℝ=>((1/2)*∫ x,ψ x^2 ∂μ)*t^2)
   (((1/2)*∫ x,ψ x^2 ∂μ)*((2:ℕ)*(0:ℝ)^(2-1))) 0 :=
  (hasDerivAt_pow 2 (0:ℝ)).const_mul _
 have p7:=(zm.add h2d).add h3d;have ve:(0:ℝ)+1*(∫ x,(w x-wp x)*ψ x ∂μ)+((1/2)*∫ x,ψ x^2 ∂μ)*((2:ℕ)*(0:ℝ)^(2-1))=∫ x,(w x-wp x)*ψ x ∂μ:=by norm_num
 rwa[ve] at p7
lemma pM {n:ℕ} {μ:Measure (f4 n × ℝ)}
  {F:(f4 n × ℝ) × f4 n→f4 n} (hF:Continuous F)
  {v:f4 n × ℝ→f4 n} (hv:gl v μ):
  gl (fun q=>F (q,v q)) μ :=
 hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hv)
lemma kV {n:ℕ} {p gA gz:ℝ} (hp:1<p) (h1:0<gA) (il:gA≤gz)
  {S:Set (f4 n × ℝ)} {M:f4 n × ℝ→f4 n →L[ℝ] f4 n}
  (oj:Continuous (fun q:(f4 n × ℝ) × f4 n=>gC p (M q.1) q.2))
  (t9:∀ q:f4 n × ℝ,∀ ζ:f4 n,‖gC p (M q) ζ‖≤gz^(p/2)*‖ζ‖^(p-1))
  {v:f4 n × ℝ→f4 n} (hv:MemLp v (ofReal p) (f3 S)):
  MemLp (fun q=>gC p (M q) (v q)) (ofReal (p/(p-1))) (f3 S):=by
 have gV:0<p:=zero_lt_one.trans hp;have hE:0<p/(p-1):=c8 gV (sub_pos.mpr hp);have h2:0<gz:=aE h1 il;have j5:gl (fun q=>gC p (M q) (v q)) (volume.restrict S):=pM oj hv.aestronglyMeasurable
 have oG:∀ q:f4 n × ℝ,‖‖gC p (M q) (v q)‖^(p/(p-1))‖≤(gz^(p/2))^(p/(p-1))*‖v q‖^p:=fun q=>by
  rw[ak (o (l _) _)];refine(an (l _) (t9 q (v q)) hE.le).trans (a6 ?_)
  rw[aD (o h2.le _) (o (l _) _),← af (l _),bb p (sub_pos.mpr hp).ne']
 exact g5 hE j5 (((int_rpow gV hv).const_mul _).mono'
  (j5.norm.aemeasurable.pow_const _).aestronglyMeasurable (ac _ oG))
lemma pV {n:ℕ} {p:ℝ} {M:f4 n →L[ℝ] f4 n}
  (tS:∀ a b:f4 n,HasDerivAt (fun t:ℝ=>gB p M (a+t•b))
   (inner ℝ (gC p M a) b) 0)
  (lq:∀ ζ η:f4 n,0 ≤ inner ℝ (gC p M ζ - gC p M η) (ζ - η))
  (a ζ:f4 n):
  inner ℝ (gC p M a) (ζ - a)≤gB p M ζ - gB p M a:=by
 let d:f4 n:=ζ - a;let ϕ:ℝ→ℝ:=fun s=>gB p M (a+s•d)
 let ϕ':ℝ→ℝ:=fun s=>inner ℝ (gC p M (a+s•d)) d
 have hd:∀ s,HasDerivAt ϕ (ϕ' s) s:=fun s=>by
  have hc:HasDerivAt (fun t:ℝ=>ϕ (s+t)) (ϕ' s) 0:=by
   simpa only [ϕ,ϕ',fQ,e6] using tS (a+s•d) d
  rw[dL] at hc ⊢;exact hc.congr fun _=>by simp
 obtain⟨c,hc,hmv⟩:=cQ ϕ ϕ' aU
  (fun s _=>(hd s).continuousAt.continuousWithinAt) (fun s _=>hd s)
 have heq:gB p M ζ - gB p M a=ϕ' c:=by
  have h1:ϕ 1=gB p M ζ:=by simp[ϕ,d]
  have h0:ϕ 0=gB p M a:=by simp[ϕ]
  rw[← h1,← h0];linarith[hmv]
 have hm:0≤c*(ϕ' c-inner ℝ (gC p M a) d):=by
  have h0:=lq (a+c•d) a;rw[cr,aB,bC] at h0;exact h0
 have pz:inner ℝ (gC p M a) d≤ϕ' c:=le_of_sub_nonneg (cP hm hc.1);rwa[heq]
lemma nM {n:ℕ} {p:ℝ} {Qs:Set (f4 n × ℝ)}
  {M:f4 n × ℝ→f4 n →L[ℝ] f4 n}
  {du o1 F:f4 n × ℝ→f4 n} {dgk dw:f4 n→f4 n}
  (Aw:∀ q ζ,inner ℝ (o1 q) (ζ - (du q+dw q.1))≤gB p (M q) ζ - gB p (M q) (du q+dw q.1))
  (i0:Integrable (fun q=>inner ℝ (o1 q-F q) (dgk q.1-dw q.1)) (volume.restrict Qs))
  (ipk:Integrable (fun q=>gB p (M q) (du q+dgk q.1)) (volume.restrict Qs))
  (ips:Integrable (fun q=>gB p (M q) (du q+dw q.1)) (volume.restrict Qs))
  (ifk:Integrable (fun q=>inner ℝ (F q) (dgk q.1)) (volume.restrict Qs))
  (ifs:Integrable (fun q=>inner ℝ (F q) (dw q.1)) (volume.restrict Qs)):
  (∫ q in Qs,gB p (M q) (du q+dw q.1))-(∫ q in Qs,inner ℝ (F q) (dw q.1))≤
   ((∫ q in Qs,gB p (M q) (du q+dgk q.1))-(∫ q in Qs,inner ℝ (F q) (dgk q.1))) -
    ∫ q in Qs,inner ℝ (o1 q-F q) (dgk q.1-dw q.1):=by
 have j3:=aR i0 ((ipk.sub ifk).sub (ips.sub ifs)) fun q=>by
  have h1:=Aw q (du q+dgk q.1);rw[show du q+dgk q.1-(du q+dw q.1)=dgk q.1-dw q.1 by abel] at h1
  dsimp only[Pi.sub_apply]
  have h2:inner ℝ (o1 q-F q) (dgk q.1-dw q.1)=inner ℝ (o1 q) (dgk q.1-dw q.1)-(inner ℝ (F q) (dgk q.1)-inner ℝ (F q) (dw q.1)):=by
   rw[bC,cV,cV]
  linarith[h1,h2]
 have D7:(∫ q in Qs,((gB p (M q) (du q+dgk q.1)-inner ℝ (F q) (dgk q.1)) -
   (gB p (M q) (du q+dw q.1)-inner ℝ (F q) (dw q.1))))=
   ((∫ q in Qs,gB p (M q) (du q+dgk q.1))-(∫ q in Qs,inner ℝ (F q) (dgk q.1))) -
    ((∫ q in Qs,gB p (M q) (du q+dw q.1))-(∫ q in Qs,inner ℝ (F q) (dw q.1))):=
  (aJ (ipk.sub ifk) (ips.sub ifs)).trans
   (congr_arg₂ (· - ·) (aJ ipk ifk) (aJ ips ifs))
 have t0:(∫ q in Qs,inner ℝ (o1 q-F q) (dgk q.1-dw q.1))≤
   ∫ q in Qs,((gB p (M q) (du q+dgk q.1)-inner ℝ (F q) (dgk q.1)) -
    (gB p (M q) (du q+dw q.1)-inner ℝ (F q) (dw q.1))):=j3
 linarith[t0,D7]
lemma mO {ι c:ℝ} {a b:ℕ→ℝ}
  (ha:Tendsto a atTop (nhds c)) (hb:Tendsto b atTop (nhds 0)):
  Tendsto (fun k:ℕ=>ι+1/((k:ℝ)+1)+((1/2)*c-(1/2)*a k)-b k)
   atTop (nhds ι):=by
 have t1:Tendsto (fun k:ℕ=>ι+1/((k:ℝ)+1)) atTop (nhds (ι+0)):=tendsto_const_nhds.add (bX (𝕜:=ℝ))
 have t2:Tendsto (fun k:ℕ=>(1/2)*c-(1/2)*a k) atTop
   (nhds ((1/2)*c-(1/2)*c)):=tendsto_const_nhds.sub (ha.const_mul (1/2))
 simpa using (t1.add t2).sub hb
lemma lb {n:ℕ} {p gA gz:ℝ} (hp:1<p) (h1:0<gA)
  (il:gA≤gz) {U:Set (f4 n)} (js:ox n p gA gz U)
  {ta tb:ℝ}
  {M:f4 n × ℝ→f4 n →L[ℝ] f4 n} (mj:Continuous M)
  (hMs:∀ q,gF gA gz (M q))
  {wp:f4 n→ℝ} (hwp:MemLp wp 2 (f3 U))
  {du F:f4 n × ℝ→f4 n}
  (hdu:MemLp du (ofReal p) (volume.restrict (U×ˢIoo ta tb)))
  (hF:MemLp F (ofReal (p/(p-1))) (volume.restrict (U×ˢIoo ta tb)))
  {w:f4 n→ℝ} {dw:f4 n→f4 n}
  (lZ:InW01p p U w dw) (hw2:MemLp w 2 (f3 U))
  (g6:∀ dg:f4 n→f4 n,MemLp dg (ofReal p) (f3 U)→
   MemLp (fun q:f4 n × ℝ=>dg q.1) (ofReal p)
    (volume.restrict (U×ˢIoo ta tb))∧
   (∫ q in U×ˢIoo ta tb,‖dg q.1‖^p)=(tb-ta)*∫ x in U,‖dg x‖^p)
  (i5:∀ v:f4 n × ℝ→f4 n,MemLp v (ofReal p) (volume.restrict (U×ˢIoo ta tb))→Integrable (fun q=>gB p (M q) (v q)) (volume.restrict (U×ˢIoo ta tb)))
  (iK:∀ f g:f4 n × ℝ→f4 n,MemLp f (ofReal (p/(p-1))) (volume.restrict (U×ˢIoo ta tb))→MemLp g (ofReal p) (volume.restrict (U×ˢIoo ta tb))→Integrable (fun q=>inner ℝ (f q) (g q)) (volume.restrict (U×ˢIoo ta tb)))
  (mZ:∀ g dg,InW01p p U g dg→MemLp g 2 (f3 U)→
   (1/2:ℝ)*(∫ x in U,(w x-wp x)^2)+(∫ q in U×ˢIoo ta tb,gB p (M q) (du q+dw q.1)) -
    (∫ q in U×ˢIoo ta tb,inner ℝ (F q) (dw q.1))≤
   (1/2:ℝ)*(∫ x in U,(g x-wp x)^2)+(∫ q in U×ˢIoo ta tb,gB p (M q) (du q+dg q.1)) -
    (∫ q in U×ˢIoo ta tb,inner ℝ (F q) (dg q.1)))
  (ψ:f4 n→ℝ) (i9:f4 n→f4 n) (lk:InW01p p U ψ i9)
  (o5:MemLp ψ 2 (f3 U)):
  (∫ x in U,(w x-wp x)*ψ x)+(∫ q in U×ˢIoo ta tb,inner ℝ (gC p (M q) (du q+dw q.1)-F q) (i9 q.1))=0:=by
 have gV:0<p:=zero_lt_one.trans hp;have h2:0<gz:=aE h1 il;let p':ℝ:=p/(p-1);have hE:0<p':=c8 gV (sub_pos.mpr hp);let Qs:Set (f4 n × ℝ):=U×ˢIoo ta tb
 let J0 (g:f4 n→ℝ) (dg:f4 n→f4 n):ℝ :=
  (1/2:ℝ)*(∫ x in U,(g x-wp x)^2)+(∫ q in Qs,gB p (M q) (du q+dg q.1))-(∫ q in Qs,inner ℝ (F q) (dg q.1))
 let ϕ (t:ℝ):ℝ:=J0 (w+t•ψ) (dw+t•i9)
 have hϕ_min:∀ t:ℝ,ϕ 0≤ϕ t:=fun t=>by
  have h0e:ϕ 0=J0 w dw:=by simp only[ϕ,dS,cv]
  rw[h0e];exact mZ _ _ (js.w0_add _ _ _ _ lZ (js.w0_smul t _ _ lk))
   (show MemLp (w+t•ψ) 2 (f3 U) from hw2.add (o5.const_smul t))
 have Bm:HasDerivAt (fun t:ℝ=>(1/2:ℝ)*∫ x in U,((w x+t*ψ x)-wp x)^2)
   (∫ x in U,(w x-wp x)*ψ x) 0:=l7 hw2 hwp o5
 have hd3:HasDerivAt (fun t:ℝ=>∫ q in Qs,inner ℝ (F q) (dw q.1+t•i9 q.1))
   (∫ q in Qs,inner ℝ (F q) (i9 q.1)) 0:=by
  have i1:=iK F _ hF (g6 dw lZ.2.1).1;have i2:=iK F _ hF (g6 i9 lk.2.1).1
  have heq:(fun t:ℝ=>∫ q in Qs,inner ℝ (F q) (dw q.1+t•i9 q.1))=fun t=>(∫ q in Qs,inner ℝ (F q) (dw q.1))+t*(∫ q in Qs,inner ℝ (F q) (i9 q.1)):=by
   ext t;simp_rw[cW,aB]
   exact(aP i1 (i2.const_mul t)).trans (by rw[al])
  rw[heq];have i8:HasDerivAt (fun _:ℝ=>∫ q in Qs,inner ℝ (F q) (dw q.1)) 0 0:=cN _ _
  have kb:HasDerivAt (fun t:ℝ=>t*∫ q in Qs,inner ℝ (F q) (i9 q.1)) (1*∫ q in Qs,inner ℝ (F q) (i9 q.1)) 0:=(dU 0).mul_const _
  have uM:=i8.add kb;rw[eV,c7] at uM;exact uM
 have Bl:HasDerivAt (fun t:ℝ=>∫ q in Qs,gB p (M q) (du q+(dw q.1+t•i9 q.1)))
   (∫ q in Qs,inner ℝ (gC p (M q) (du q+dw q.1)) (i9 q.1)) 0:=by
  let bound (q:f4 n × ℝ):ℝ:=gz^(p/2)*(2:ℝ)^(p-1)*(‖du q+dw q.1‖^p+‖i9 q.1‖^p+‖i9 q.1‖^p);have zz:=hdu.add (g6 dw lZ.2.1).1;have tS:=(g6 i9 lk.2.1).1;have Ex:Integrable bound (volume.restrict Qs):=(((int_rpow gV zz).add (int_rpow gV tS)).add (int_rpow gV tS)).const_mul _
  have hF':∀ q:f4 n × ℝ,∀ t∈Metric.ball (0:ℝ) 1,
    HasDerivAt (fun s=>gB p (M q) (du q+(dw q.1+s•i9 q.1)))
     (inner ℝ (gC p (M q) (du q+(dw q.1+t•i9 q.1))) (i9 q.1)) t:=fun q t _=>by
   have hc:=js.pot_deriv (M q) (hMs q) (du q+(dw q.1+t•i9 q.1)) (i9 q.1);rw[dL] at hc ⊢;exact hc.congr fun r=>by simp[add_smul,add_assoc]
  have qw:∀ q:f4 n × ℝ,∀ t∈Metric.ball (0:ℝ) 1,‖inner ℝ (gC p (M q) (du q+(dw q.1+t•i9 q.1))) (i9 q.1)‖≤bound q :=
   fun q t ht=>by
    have wF:|t|≤1:=(by have hb:=Metric.mem_ball.mp ht;rw[bp,cY] at hb;exact hb.le)
    have hnv:‖du q+(dw q.1+t•i9 q.1)‖≤‖du q+dw q.1‖+‖i9 q.1‖:=by
     rw[← e6];refine(eW _ _).trans (cl ?_ _)
     rw[a4,Y];exact dn (l _) wF
    have iI:p.HolderConjugate p':=Real.holderConjugate_iff.mpr
     ⟨hp,by dsimp only[p'];field_simp[show p-1≠0 by linarith,gV.ne'];ring⟩
    have i8:‖gC p (M q) (du q+(dw q.1+t•i9 q.1))‖*‖i9 q.1‖≤gz^(p/2)*((‖du q+dw q.1‖+‖i9 q.1‖)^(p-1)*‖i9 q.1‖):=by
     refine(aa (js.op_struct (M q) (hMs q) _).2
      (l _)).trans ?_
     rw[cx];exact O
      (aa (an (l _) hnv (by linarith))
       (l _)) (by positivity)
    have kb:(‖du q+dw q.1‖+‖i9 q.1‖)^(p-1)*‖i9 q.1‖≤(‖du q+dw q.1‖+‖i9 q.1‖)^p+‖i9 q.1‖^p:=by
     have FM:0≤‖du q+dw q.1‖+‖i9 q.1‖:=cO (l _) (l _);have hy:=ml (o FM (p-1)) (l (i9 q.1)) iI.symm
     have qZ:((‖du q+dw q.1‖+‖i9 q.1‖)^(p-1))^p'=(‖du q+dw q.1‖+‖i9 q.1‖)^p:=by
      rw[← af FM,show(p-1)*p'=p from bb p (by linarith)]
     have F2:(‖du q+dw q.1‖+‖i9 q.1‖)^p/p'≤(‖du q+dw q.1‖+‖i9 q.1‖)^p:=eY (by positivity) iI.symm.lt.le
     have xa:‖i9 q.1‖^p/p≤‖i9 q.1‖^p:=eY (by positivity) hp.le
     rw[qZ] at hy;exact hy.trans (dD F2 xa)
    have xp:(‖du q+dw q.1‖+‖i9 q.1‖)^p≤(2:ℝ)^(p-1)*(‖du q+dw q.1‖^p+‖i9 q.1‖^p):=add_rpow_le hp.le (l _) (l _);have BV:‖i9 q.1‖^p≤(2:ℝ)^(p-1)*‖i9 q.1‖^p:=le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (by linarith))
    refine(norm_inner_le_norm _ _).trans (i8.trans ?_)
    dsimp only[bound];have:(‖du q+dw q.1‖+‖i9 q.1‖)^(p-1)*‖i9 q.1‖≤(2:ℝ)^(p-1)*(‖du q+dw q.1‖^p+‖i9 q.1‖^p+‖i9 q.1‖^p):=by linarith[kb,xp,BV]
    exact(O this (by positivity)).trans_eq (by ring)
  have Fn:MemLp (fun q=>gC p (M q) (du q+dw q.1)) (ofReal p')
    (volume.restrict Qs):=
   kV hp h1 il (js.op_cont M mj hMs)
    (fun q ζ=>(js.op_struct (M q) (hMs q) ζ).2) zz
  exact(cT (F:=fun t q=>gB p (M q) (du q+(dw q.1+t•i9 q.1))) (F':=fun t q=>inner ℝ (gC p (M q) (du q+(dw q.1+t•i9 q.1))) (i9 q.1)) (bound:=bound) (b1 0 aU)
   (Eventually.of_forall fun t=>(i5 _ (zz.add (tS.const_smul t))).aestronglyMeasurable.congr
    (ac _ fun q=>by simp[add_assoc]))
   ((i5 _ zz).congr (ac _ fun q=>by dsimp only[Pi.add_apply];rw[dS,cv]))
   ((iK _ _ Fn tS).aestronglyMeasurable.congr (ac _ fun q=>by dsimp only;rw[dS,cv]))
   (ac _ qw) Ex (ac _ hF')).2.congr_deriv (aq (ac _ fun q=>by dsimp only;rw[dS,cv]))
 have Er:HasDerivAt (fun t:ℝ=>(1/2:ℝ)*∫ x in U,((w+t•ψ) x-wp x)^2)
   (∫ x in U,(w x-wp x)*ψ x) 0:=Bm
 have Ep:HasDerivAt (fun t:ℝ=>∫ q in Qs,gB p (M q) (du q+(dw+t•i9) q.1))
   (∫ q in Qs,inner ℝ (gC p (M q) (du q+dw q.1)) (i9 q.1)) 0:=Bl
 have Eo:HasDerivAt (fun t:ℝ=>∫ q in Qs,inner ℝ (F q) ((dw+t•i9) q.1))
   (∫ q in Qs,inner ℝ (F q) (i9 q.1)) 0:=hd3
 have Be:HasDerivAt ϕ ((∫ x in U,(w x-wp x)*ψ x)+(∫ q in Qs,inner ℝ (gC p (M q) (du q+dw q.1)) (i9 q.1)) -
   (∫ q in Qs,inner ℝ (F q) (i9 q.1))) 0:=(Er.add Ep).sub Eo
 have hz:(∫ x in U,(w x-wp x)*ψ x)+(∫ q in Qs,inner ℝ (gC p (M q) (du q+dw q.1)) (i9 q.1)) -
   (∫ q in Qs,inner ℝ (F q) (i9 q.1))=0 :=
  (IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hϕ_min)) Be
 have zz:=hdu.add (g6 dw lZ.2.1).1;have tS:=(g6 i9 lk.2.1).1
 have Fn:MemLp (fun q=>gC p (M q) (du q+dw q.1)) (ofReal p')
   (volume.restrict Qs):=
  kV hp h1 il (js.op_cont M mj hMs)
   (fun q ζ=>(js.op_struct (M q) (hMs q) ζ).2) zz
 have ii:=aJ (iK _ _ Fn tS) (iK _ _ hF tS)
 have ol:(∫ q in Qs,inner ℝ (gC p (M q) (du q+dw q.1)-F q) (i9 q.1))=
   (∫ q in Qs,inner ℝ (gC p (M q) (du q+dw q.1)) (i9 q.1)) -
    ∫ q in Qs,inner ℝ (F q) (i9 q.1):=
  (aq (ac _ fun q=>bC _ _ _)).trans ii
 linarith[hz,ol]
lemma oz {n:ℕ} {p gA gz ι:ℝ} (hp:1<p) (h1:0<gA) (il:gA≤gz)
  [Fact (1≤ofReal p)] {U:Set (f4 n)} {ta tb:ℝ} (oE:ta<tb)
  {M:f4 n × ℝ→f4 n →L[ℝ] f4 n}
  (oj:Continuous (fun q:(f4 n × ℝ) × f4 n=>gC p (M q.1) q.2))
  (t9:∀ q ζ,‖gC p (M q) ζ‖≤gz^(p/2)*‖ζ‖^(p-1))
  (tS:∀ q a b,HasDerivAt (fun t:ℝ=>gB p (M q) (a+t•b))
   (inner ℝ (gC p (M q) a) b) 0)
  (lq:∀ q ζ η,0 ≤ inner ℝ (gC p (M q) ζ - gC p (M q) η) (ζ - η))
  {wp:f4 n→ℝ} (hwp:MemLp wp 2 (f3 U))
  {du F:f4 n × ℝ→f4 n}
  (hdu:MemLp du (ofReal p) (volume.restrict (U×ˢIoo ta tb)))
  (hF:MemLp F (ofReal (p/(p-1))) (volume.restrict (U×ˢIoo ta tb)))
  {ws:ℕ→f4 n→ℝ} {dgs:ℕ→f4 n→f4 n}
  (oD:∀ k,MemLp (ws k) 2 (f3 U))
  (hdgm:∀ k,MemLp (dgs k) (ofReal p) (f3 U))
  {sV:Lp ℝ 2 (volume.restrict U)}
  {jq:Lp (f4 n) (ofReal p) (volume.restrict U)}
  (hw0:Tendsto (fun k=>(oD k).toLp (ws k)) atTop (nhds sV))
  (hdw0:Tendsto (fun k=>(hdgm k).toLp (dgs k)) atTop (nhds jq))
  (jE:∀ dg:f4 n→f4 n,MemLp dg (ofReal p) (f3 U)→
   MemLp (fun q:f4 n × ℝ=>dg q.1) (ofReal p)
    (volume.restrict (U×ˢIoo ta tb))∧
   (∫ q in U×ˢIoo ta tb,‖dg q.1‖^p)=(tb-ta)*∫ x in U,‖dg x‖^p)
  (vv:∀ v:f4 n × ℝ→f4 n,MemLp v (ofReal p) (volume.restrict (U×ˢIoo ta tb))→Integrable (fun q=>gB p (M q) (v q)) (volume.restrict (U×ˢIoo ta tb)))
  (nj:∀ f g:f4 n × ℝ→f4 n,MemLp f (ofReal (p/(p-1))) (volume.restrict (U×ˢIoo ta tb))→MemLp g (ofReal p) (volume.restrict (U×ˢIoo ta tb))→Integrable (fun q=>inner ℝ (f q) (g q)) (volume.restrict (U×ˢIoo ta tb)))
  (has:∀ k:ℕ,
   (1/2:ℝ)*(∫ x in U,(ws k x-wp x)^2)+(∫ q in U×ˢIoo ta tb,gB p (M q) (du q+dgs k q.1)-inner ℝ (F q) (dgs k q.1)) <
   ι+1/((k:ℝ)+1)):
  (1/2:ℝ)*(∫ x in U,((sV:f4 n→ℝ) x-wp x)^2)+
   (∫ q in U×ˢIoo ta tb,gB p (M q) (du q+(jq:f4 n→f4 n) q.1) -
    inner ℝ (F q) ((jq:f4 n→f4 n) q.1))≤ι:=by
 let Qs:Set (f4 n × ℝ):=U×ˢIoo ta tb;let w:f4 n→ℝ:=sV;let dw:f4 n→f4 n:=jq;have rp:=l9 oD hwp hw0;let o1:f4 n × ℝ→f4 n:=fun q=>gC p (M q) (du q+dw q.1)
 have C4:=hdu.add (jE dw (Lp.memLp jq)).1;have AH:=kV hp h1 il oj t9 C4;have zj:=kQ hp oE hdgm hdw0 jE (AH.sub hF);refine eg (mO rp zj) fun k=>?_
 have j3:(∫ q in Qs,gB p (M q) (du q+dw q.1))-(∫ q in Qs,inner ℝ (F q) (dw q.1))≤
   ((∫ q in Qs,gB p (M q) (du q+dgs k q.1))-(∫ q in Qs,inner ℝ (F q) (dgs k q.1))) -
    ∫ q in Qs,inner ℝ (o1 q-F q) (dgs k q.1-dw q.1):=nM (fun q ζ=>pV (tS q) (lq q) _ ζ)
  (nj _ _ (AH.sub hF) (jE _ ((hdgm k).sub (Lp.memLp jq))).1)
  (vv _ (hdu.add (jE _ (hdgm k)).1)) (vv _ C4)
  (nj F _ hF (jE _ (hdgm k)).1) (nj F _ hF (jE dw (Lp.memLp jq)).1)
 have e1:(∫ q in Qs,gB p (M q) (du q+dw q.1)-inner ℝ (F q) (dw q.1))=(∫ q in Qs,gB p (M q) (du q+dw q.1)) - ∫ q in Qs,inner ℝ (F q) (dw q.1):=aJ (vv _ C4) (nj F _ hF (jE dw (Lp.memLp jq)).1);have e2:(∫ q in Qs,gB p (M q) (du q+dgs k q.1)-inner ℝ (F q) (dgs k q.1))=(∫ q in Qs,gB p (M q) (du q+dgs k q.1)) - ∫ q in Qs,inner ℝ (F q) (dgs k q.1):=aJ (vv _ (hdu.add (jE _ (hdgm k)).1)) (nj F _ hF (jE _ (hdgm k)).1);have hk:=has k;change _≤ι+1/((k:ℝ)+1)+((1/2)*(∫ x in U,(w x-wp x)^2)-(1/2)*(∫ x in U,(ws k x-wp x)^2)) - ∫ q in Qs,inner ℝ (o1 q-F q) (dgs k q.1-dw q.1);linarith[hk,j3,e1,e2]
lemma mt {n:ℕ} {U:Set (f4 n)} {ws:ℕ→f4 n→ℝ}
  (oD:∀ j,MemLp (ws j) 2 (f3 U))
  (sw:∀ j k:ℕ,(1/8:ℝ)*(∫ x in U,(ws j x-ws k x)^2)≤(1/2)*(1/((j:ℝ)+1)+1/((k:ℝ)+1))):
  CauchySeq (fun j=>(oD j).toLp (ws j)):=
 Metric.cauchySeq_iff.mpr fun ε iH=>by
  let d:ℝ:=(1/8)*ε^2;have hd:0<d:=by positivity
  obtain⟨K,hK⟩:=c6 (1/d);have BK:1<(K:ℝ)*d:=(a9 hd).mp hK;refine⟨K,fun j hj k hk=>?_⟩
  have h1:1/((j:ℝ)+1)<d:=(a9 (by positivity)).mpr (by
   have:=BK.trans_le (aa
    (show(K:ℝ)≤(j:ℝ)+1 by exact_mod_cast hj.trans (ct j)) hd.le)
   rwa[cj] at this)
  have h2:1/((k:ℝ)+1)<d:=(a9 (by positivity)).mpr (by
   have:=BK.trans_le (aa
    (show(K:ℝ)≤(k:ℝ)+1 by exact_mod_cast hk.trans (ct k)) hd.le)
   rwa[cj] at this)
  have oF:(∫ x in U,(ws j x-ws k x)^2)<ε^2:=by
   have:=(sw j k).trans_lt (show(1/2)*(1/((j:ℝ)+1)+1/((k:ℝ)+1))<d by linarith)
   dsimp only[d] at this;linarith
  have uI:ofReal 2=2:=by norm_num
  have oy:MemLp (ws j-ws k) (ofReal 2) (f3 U):=by
   rw[uI];exact(oD j).sub (oD k)
  have ol:eLpNorm ((oD j).toLp (ws j)-(oD k).toLp (ws k)) 2 (f3 U)=eLpNorm (ws j-ws k) (ofReal 2) (f3 U):=by
   rw[uI];refine bs ?_
   filter_upwards[bW ((oD j).toLp (ws j)) ((oD k).toLp (ws k)),(oD j).coeFn_toLp,(oD k).coeFn_toLp] with x a b c
   rw[a,Pi.sub_apply,b,c];rfl
  have Eh:dist ((oD j).toLp (ws j)) ((oD k).toLp (ws k))^2=∫ x in U,(ws j x-ws k x)^2:=by
   rw[bA,b9,← aK,ol,h8 cu oy]
   exact aq (ac _ fun x=>by
    dsimp only[Pi.sub_apply];rw[aK,Y,cJ])
  by_contra pz;nlinarith[oF,Eh,le_of_not_gt pz,iH]
lemma mn {n:ℕ} {p gA gz:ℝ} (hp:1<p) (h1:0<gA)
  (il:gA≤gz) {U:Set (f4 n)} (js:ox n p gA gz U)
  {ta tb:ℝ} (oE:ta<tb)
  {M:f4 n × ℝ→f4 n →L[ℝ] f4 n} (mj:Continuous M)
  (hMs:∀ q,gF gA gz (M q))
  {wp:f4 n→ℝ} (hwp:MemLp wp 2 (f3 U))
  {du F:f4 n × ℝ→f4 n}
  (hdu:MemLp du (ofReal p) (volume.restrict (U×ˢIoo ta tb)))
  (hF:MemLp F (ofReal (p/(p-1))) (volume.restrict (U×ˢIoo ta tb))):
  ∃ (w:f4 n→ℝ) (dw:f4 n→f4 n),InW01p p U w dw∧MemLp w 2 (f3 U)∧
   ∀ (ψ:f4 n→ℝ) (i9:f4 n→f4 n),InW01p p U ψ i9→MemLp ψ 2 (f3 U)→
    (∫ x in U,(w x-wp x)*ψ x)+
     (∫ q in U×ˢIoo ta tb,inner ℝ (gC p (M q) (du q+dw q.1)-F q) (i9 q.1))=0:=by
 have gV:0<p:=zero_lt_one.trans hp;have h2:0<gz:=h1.trans_le il;set p':ℝ:=p/(p-1)
 have iI:p.HolderConjugate p':=Real.holderConjugate_iff.mpr
  ⟨hp,by simp only[p'];field_simp[show p-1≠0 by linarith,gV.ne'];ring⟩
 have hE:0<p':=iI.symm.pos;set τ:ℝ:=tb-ta;have iU:0<τ:=sub_pos.mpr oE;let Qs:Set (f4 n × ℝ):=U×ˢIoo ta tb;have _:gb (volume.restrict (Ioo ta tb)):=⟨by simp[Real.volume_Ioo]⟩
 have g6:∀ dg:f4 n→f4 n,MemLp dg (ofReal p) (f3 U)→
   MemLp (fun q:f4 n × ℝ=>dg q.1) (ofReal p) (f3 Qs)∧(∫ q in Qs,‖dg q.1‖^p)=τ*∫ x in U,‖dg x‖^p:=fun dg hdg=>by
  have sR:=int_rpow gV hdg
  have pr:Integrable (fun q:f4 n × ℝ=>‖dg q.1‖^p) (volume.restrict Qs):=by
   rw[show(volume:Measure (f4 n × ℝ)).restrict Qs=(volume.restrict U).prod (volume.restrict (Ioo ta tb)) from(ag U _).symm];exact sR.comp_fst _
  have j5:gl (fun q:f4 n × ℝ=>dg q.1) (volume.restrict Qs):=by
   rw[show(volume:Measure (f4 n × ℝ)).restrict Qs=(volume.restrict U).prod (volume.restrict (Ioo ta tb)) from(ag U _).symm];exact hdg.aestronglyMeasurable.comp_fst
  refine⟨g5 gV j5 pr,?_⟩
  rw[show(volume:Measure (f4 n × ℝ)).restrict Qs=(volume.restrict U).prod (volume.restrict (Ioo ta tb)) from(ag U _).symm,bj _ (by rwa[ag U _])]
  simp[Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal iU.le,τ]
 have i5:∀ v:f4 n × ℝ→f4 n,MemLp v (ofReal p) (f3 Qs)→Integrable (fun q=>gB p (M q) (v q)) (volume.restrict Qs):=fun v hv=>by
  have j5:gl (fun q=>gB p (M q) (v q)) (volume.restrict Qs):=by
   have om:=(isBoundedBilinearMap_apply (𝕜:=ℝ) (E:=f4 n) (F:=f4 n)).continuous.comp_aestronglyMeasurable (mj.aestronglyMeasurable.restrict.prodMk hv.aestronglyMeasurable)
   have ye:=(@dd ℝ (f4 n) _ _ _).comp_aestronglyMeasurable
    (om.prodMk hv.aestronglyMeasurable)
   exact((ye.aemeasurable.pow_const (p/2)).aestronglyMeasurable).const_mul (1/p)
  refine((int_rpow gV hv).const_mul ((1/p)*gz^(p/2))).mono' j5 (ac _ (fun q=>?_))
  have tM:0 ≤ inner ℝ (M q (v q)) (v q):=bV (aF h1.le (aG _)) ((hMs q).2 (v q)).1;rw[ak (show 0≤gB p (M q) (v q) from aF (by positivity) (o tM _))]
  calc
    gB p (M q) (v q)≤(1/p)*(gz*‖v q‖^2)^(p/2):=
     O (an tM ((hMs q).2 (v q)).2 (by positivity))
      (by positivity)
   _=(1/p)*gz^(p/2)*‖v q‖^p:=by
     rw[aD h2.le (aG _),← aK ‖v q‖,← af (l _)];ring_nf
 have iK:∀ f g:f4 n × ℝ→f4 n,MemLp f (ofReal p') (f3 Qs)→MemLp g (ofReal p) (f3 Qs)→Integrable (fun q=>inner ℝ (f q) (g q)) (volume.restrict Qs):=fun f g hf hg =>
  (((int_rpow hE hf).div_const p').add ((int_rpow gV hg).div_const p)).mono'
   ((@dd ℝ (f4 n) _ _ _).comp_aestronglyMeasurable
    (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
   (ac _ (fun q=>(aO _ _).trans
    (ml (l (f q)) (l (g q)) iI.symm)))
 let sS:Type:={wd:(f4 n→ℝ) × (f4 n→f4 n)//
  InW01p p U wd.1 wd.2∧MemLp wd.1 2 (f3 U)}
 let a0:sS:=⟨(0,0),js.w0_zero,MemLp.zero⟩
 let J:sS→ℝ:=fun a =>
  (1/2:ℝ)*(∫ x in U,(a.1.1 x-wp x)^2)+(∫ q in Qs,(gB p (M q) (du q+a.1.2 q.1)-inner ℝ (F q) (a.1.2 q.1)))
 set c0:ℝ:=gA^(p/2);have ut:0<c0:=by positivity
 set s0:ℝ:=(c0/2)^(-(1/p))
 have tQ:∀ q:f4 n × ℝ,∀ ζ:f4 n,
   (c0/(2*p))*‖du q+ζ‖^p -
    ((s0*‖F q‖)^p'/p'+‖F q‖*‖du q‖)≤
   gB p (M q) (du q+ζ)-inner ℝ (F q) ζ:=fun q ζ=>by
  have vt:(c0/p)*‖du q+ζ‖^p≤gB p (M q) (du q+ζ):=by
   unfold gB
   have:(gA*‖du q+ζ‖^2)^(p/2)=c0*‖du q+ζ‖^p:=by
    rw[aD h1.le (aG _),← aK,← af (l _)];dsimp[c0];ring_nf
   calc
    (c0/p)*‖du q+ζ‖^p=(1/p)*(gA*‖du q+ζ‖^2)^(p/2):=by
      rw[this];ring
    _≤(1/p)*(inner ℝ (M q (du q+ζ)) (du q+ζ))^(p/2):=
      O
       (an (by positivity) ((hMs q).2 _).1 (by positivity)) (by positivity)
  have E3:inner ℝ (F q) ζ≤‖F q‖*‖du q+ζ‖+‖F q‖*‖du q‖:=by
   have:‖ζ‖≤‖du q+ζ‖+‖du q‖:=by
    simpa using bT (du q+ζ) (du q)
   exact(cZ _).trans ((aO _ _).trans
    (by nlinarith[l (F q)]))
  have hy:=sU hp (show 0<c0/(2*p) by positivity) (l (du q+ζ))
   (l (F q))
  have Dx:(p*(c0/(2*p)))^(-(1/p))=s0:=by
   dsimp only[s0];congr 1;field_simp[gV.ne']
  rw[cj ‖du q+ζ‖,Dx] at hy;have pB:‖F q‖*(‖du q+ζ‖+‖du q‖)=‖F q‖*‖du q+ζ‖+‖F q‖*‖du q‖:=fK _ _ _;have F3:‖du q+ζ‖*‖F q‖=‖F q‖*‖du q+ζ‖:=cj _ _
  have h1:(c0/p)*‖du q+ζ‖^p=(c0/(2*p))*‖du q+ζ‖^p+(c0/(2*p))*‖du q+ζ‖^p:=by
   field_simp[gV.ne'];ring
  have hy':‖F q‖*‖du q+ζ‖≤(c0/(2*p))*‖du q+ζ‖^p+(s0*‖F q‖)^p'/p':=hy;linarith[vt,E3,hy',h1]
 have r0:Integrable (fun q=>(s0*‖F q‖)^p'/p'+‖F q‖*‖du q‖)
   (volume.restrict Qs):=by
  have i1:Integrable (fun q=>(s0*‖F q‖)^p'/p') (volume.restrict Qs):=
   (((int_rpow hE hF).const_mul (s0^p')).div_const p').congr (ac _ (fun q=>by
    dsimp only;rw[aD (by positivity) (l _)]))
  have i2:Integrable (fun q=>‖F q‖*‖du q‖) (volume.restrict Qs):=
   (((int_rpow hE hF).div_const p').add ((int_rpow gV hdu).div_const p)).mono'
    (hF.aestronglyMeasurable.norm.mul hdu.aestronglyMeasurable.norm)
    (ac _ (fun q=>by
     rw[ak (aF (l _) (l _))]
     have h:=a8 (w₁:=1/p') (w₂:=1/p)
      (p₁:=‖F q‖^p') (p₂:=‖du q‖^p) (by positivity) (by positivity)
      (by positivity) (by positivity) (by simpa [dp] using iI.symm.inv_add_inv_eq_one)
     rwa[← af (l _),← af (l _),aw hE.ne',aw gV.ne',ay,ay,br,br] at h))
  exact i1.add i2
 set qv:ℝ:=∫ q in Qs,((s0*‖F q‖)^p'/p'+‖F q‖*‖du q‖);have zJ:0≤qv:=ao (fun q=>by positivity)
 have r4:∀ a:sS,
   (1/2:ℝ)*(∫ x in U,(a.1.1 x-wp x)^2)+(c0/(2*p))*(∫ q in Qs,‖du q+a.1.2 q.1‖^p)-qv≤J a:=fun a=>by
  have Al:=hdu.add (g6 a.1.2 a.2.1.2.1).1
  have j3:=aR
   (((int_rpow gV Al).const_mul (c0/(2*p))).sub r0)
   ((i5 _ Al).sub (iK F _ hF (g6 a.1.2 a.2.1.2.1).1))
   (fun q=>tQ q (a.1.2 q.1))
  have t0:=(aJ ((int_rpow gV Al).const_mul (c0/(2*p))) r0).symm.trans_le j3;rw[al] at t0;have ku:0≤∫ x in U,(a.1.1 x-wp x)^2:=ao (fun _=>aG _)
  have ha:=d1 t0 ((1/2:ℝ)*∫ x in U,(a.1.1 x-wp x)^2);exact(a6 (add_sub_assoc _ _ _)).trans (cl t0 _)
 have sF:BddBelow (range J):=⟨-qv,by
  rintro _ ⟨a,rfl⟩
  have h1:0≤∫ x in U,(a.1.1 x-wp x)^2:=ao (fun _=>aG _)
  have h2:0≤(c0/(2*p))*∫ q in Qs,‖du q+a.1.2 q.1‖^p:=aF (by positivity) (ao (fun _=>o (l _) _))
  linarith[r4 a]⟩
 set ι:ℝ:=sInf (range J);have B5:∀ a,ι≤J a:=fun a=>csInf_le sF ⟨a,rfl⟩
 have nY:∀ k:ℕ,∃ a:sS,J a<ι+1/((k:ℝ)+1):=fun k=>by
  obtain⟨y,⟨a,rfl⟩,ha⟩:=exists_lt_of_csInf_lt (⟨J a0,a0,rfl⟩:(range J).Nonempty)
   (show ι<ι+1/((k:ℝ)+1) from lt_add_of_pos_right ι (by positivity))
  exact⟨a,ha⟩
 choose as has using nY
 set R:ℝ:=(2*p/c0)*(|J a0|+1+qv);have hR:0≤R:=by positivity
 have mB:∀ k,(∫ q in Qs,‖du q+(as k).1.2 q.1‖^p)≤R:=fun k=>by
  have hJk:J (as k)≤|J a0|+1:=by
   have:1/((k:ℝ)+1)≤1:=e7 (by linarith[b3 (α:=ℝ) k]) (by positivity)
   linarith[has k,B5 a0,cZ (J a0)]
  have ku:0≤∫ x in U,((as k).1.1 x-wp x)^2:=ao (fun _=>aG _)
  have h1:(c0/(2*p))*(∫ q in Qs,‖du q+(as k).1.2 q.1‖^p)≤|J a0|+1+qv:=by
   linarith[r4 (as k)]
  have h2:=O h1 (show 0≤2*p/c0 by positivity)
  rwa[← cx,show 2*p/c0*(c0/(2*p))=1 by
   field_simp[ut.ne',gV.ne'],c7] at h2
 have tW:∀ j k:ℕ,
   (1/8:ℝ)*(∫ x in U,((as j).1.1 x-(as k).1.1 x)^2)+
    (∫ q in Qs,((1/2)*gB p (M q) (du q+(as j).1.2 q.1)+(1/2)*gB p (M q) (du q+(as k).1.2 q.1) -
     gB p (M q) ((2⁻¹:ℝ)•((du q+(as j).1.2 q.1)+(du q+(as k).1.2 q.1)))))≤
   (1/2)*(1/((j:ℝ)+1)+1/((k:ℝ)+1)):=fun j k=>by
  let am:sS:=⟨((2⁻¹:ℝ)•((as j).1.1+(as k).1.1),(2⁻¹:ℝ)•((as j).1.2+(as k).1.2)),js.w0_smul (2⁻¹:ℝ) _ _ (js.w0_add _ _ _ _ (as j).2.1 (as k).2.1),((as j).2.2.add (as k).2.2).const_smul (2⁻¹:ℝ)⟩
  have x3:(1/4:ℝ)*(∫ x in U,((as j).1.1 x-wp x)^2)+(1/4:ℝ)*(∫ x in U,((as k).1.1 x-wp x)^2) -
    (1/2:ℝ)*(∫ x in U,(am.1.1 x-wp x)^2)=
    (1/8:ℝ)*(∫ x in U,((as j).1.1 x-(as k).1.1 x)^2):=by
   have ij:=kW ((as j).2.2.sub hwp);have ik:=kW ((as k).2.2.sub hwp);have im:=kW (am.2.2.sub hwp);have Fz:Integrable (fun x=>(1/4:ℝ)*((as j).1.1 x-wp x)^2) (volume.restrict U):=ij.const_mul _
   have Fy:Integrable (fun x=>(1/4:ℝ)*((as k).1.1 x-wp x)^2) (volume.restrict U):=ik.const_mul _
   have im':Integrable (fun x=>(1/2:ℝ)*(am.1.1 x-wp x)^2) (volume.restrict U):=im.const_mul _
   have hia:(∫ x in U,(1/4:ℝ)*((as j).1.1 x-wp x)^2)+(∫ x in U,(1/4:ℝ)*((as k).1.1 x-wp x)^2)=∫ x in U,((1/4:ℝ)*((as j).1.1 x-wp x)^2+(1/4:ℝ)*((as k).1.1 x-wp x)^2):=(aP Fz Fy).symm
   have hib:(∫ x in U,((1/4:ℝ)*((as j).1.1 x-wp x)^2+(1/4:ℝ)*((as k).1.1 x-wp x)^2)) -
     (∫ x in U,(1/2:ℝ)*(am.1.1 x-wp x)^2)=
     ∫ x in U,((1/4:ℝ)*((as j).1.1 x-wp x)^2+(1/4:ℝ)*((as k).1.1 x-wp x)^2-(1/2:ℝ)*(am.1.1 x-wp x)^2):=(aJ (Fz.add Fy) im').symm
   rw[← al,← al,← al,hia,hib,← al];refine aq (ac _ fun x=>?_)
   change (1/4)*((as j).1.1 x-wp x)^2+(1/4)*((as k).1.1 x-wp x)^2-(1/2)*(2⁻¹*((as j).1.1 x+(as k).1.1 x)-wp x)^2=(1/8)*((as j).1.1 x-(as k).1.1 x)^2;ring
  have hvj:=hdu.add (g6 _ (as j).2.1.2.1).1;have hvk:=hdu.add (g6 _ (as k).2.1.2.1).1;have Al:=hdu.add (g6 _ am.2.1.2.1).1
  have xW:∀ q,du q+am.1.2 q.1=(2⁻¹:ℝ)•((du q+(as j).1.2 q.1)+(du q+(as k).1.2 q.1)):=fun q=>by
   ext i;simp[am];ring
  have pj:=i5 _ hvj;have pk:=i5 _ hvk;have pm:=i5 _ Al;have fj:=iK F _ hF (g6 _ (as j).2.1.2.1).1;have fk:=iK F _ hF (g6 _ (as k).2.1.2.1).1;have fm:=iK F _ hF (g6 _ am.2.1.2.1).1
  have vu:(1/2)*(∫ q in Qs,(gB p (M q) (du q+(as j).1.2 q.1) -
     inner ℝ (F q) ((as j).1.2 q.1)))+
    (1/2)*(∫ q in Qs,(gB p (M q) (du q+(as k).1.2 q.1) -
     inner ℝ (F q) ((as k).1.2 q.1))) -
    (∫ q in Qs,(gB p (M q) (du q+am.1.2 q.1)-inner ℝ (F q) (am.1.2 q.1)))=
    ∫ q in Qs,((1/2)*gB p (M q) (du q+(as j).1.2 q.1)+(1/2)*gB p (M q) (du q+(as k).1.2 q.1) -
     gB p (M q) ((2⁻¹:ℝ)•((du q+(as j).1.2 q.1)+(du q+(as k).1.2 q.1)))):=by
   have c1:=aJ (((pj.sub fj).const_mul (1/2)).add ((pk.sub fk).const_mul (1/2)))
    (pm.sub fm)
   have c2:=aP ((pj.sub fj).const_mul (1/2)) ((pk.sub fk).const_mul (1/2));dsimp only[Pi.sub_apply,Pi.add_apply] at c1 c2;rw[← al,← al,← c2,← c1];refine aq (ac _ (fun q=>?_))
   dsimp only;rw[xW q];simp only[am,fa,Pi.add_apply,aB,cW];ring
  have kL:(1/2)*J (as j)+(1/2)*J (as k)-J am≤(1/2)*(1/((j:ℝ)+1)+1/((k:ℝ)+1)):=by
   linarith[has j,has k,B5 am]
  refine bV (a6 ?_) kL
  rw[← x3,← vu];dsimp only[J];ring
 have _:Fact ((1:ENNReal)≤2):=⟨b6⟩;have _:Fact ((1:ENNReal)≤ofReal p):=⟨by simpa using hp.le⟩
 let Fv:ℕ→Lp ℝ 2 (volume.restrict U):=fun k=>(as k).2.2.toLp (as k).1.1
 let zN:ℕ→Lp ℝ (ofReal p) (volume.restrict U):=fun k=>(as k).2.1.1.toLp (as k).1.1
 let jU:ℕ→Lp (f4 n) (ofReal p) (volume.restrict U):=fun k=>(as k).2.1.2.1.toLp (as k).1.2
 have ni:∀ j k q,0≤(1/2)*gB p (M q) (du q+(as j).1.2 q.1)+(1/2)*gB p (M q) (du q+(as k).1.2 q.1) -
   gB p (M q) ((2⁻¹:ℝ)•((du q+(as j).1.2 q.1)+(du q+(as k).1.2 q.1))):=by
  intro j k q;by_cases hp2:2≤p
  ·exact bV (by positivity) (js.mid_ge hp2 (M q) (hMs q) _ _)
  ·push Not at hp2
   refine bV ?_ (js.mid_lt hp2 (M q) (hMs q) _ _)
   by_cases he:du q+(as j).1.2 q.1=du q+(as k).1.2 q.1
   ·simp[he]
   ·have hs:0<‖du q+(as j).1.2 q.1‖+‖du q+(as k).1.2 q.1‖:=aE (norm_pos_iff.mpr (sub_ne_zero.mpr he)) (bT _ _)
    positivity
 have vd:CauchySeq Fv:=mt (fun j=>(as j).2.2) fun j k=>(eN (ao (ni j k))).trans (tW j k)
 have rV:CauchySeq jU:=Metric.cauchySeq_iff.mpr (fun ε iH=>by
  have x7:∃ K:ℕ,∀ j ≥ K,∀ k ≥ K,∫ x in U,‖(as j).1.2 x-(as k).1.2 x‖^p<ε^p:=by
   have heq_sub:∀ j k q,(du q+(as j).1.2 q.1)-(du q+(as k).1.2 q.1)=(as j).1.2 q.1-(as k).1.2 q.1:=fun _ _ _=>by abel
   have nH:∀ j k,(∫ q in Qs,((1/2)*gB p (M q) (du q+(as j).1.2 q.1)+(1/2)*gB p (M q) (du q+(as k).1.2 q.1) -
     gB p (M q) ((2⁻¹:ℝ)•((du q+(as j).1.2 q.1)+(du q+(as k).1.2 q.1)))))≤
     (1/2)*(1/((j:ℝ)+1)+1/((k:ℝ)+1)):=fun j k=>by
    have:0≤(1/8:ℝ)*∫ x in U,((as j).1.1 x-(as k).1.1 x)^2:=aF (by norm_num) (ao (fun _=>aG _))
    linarith[tW j k]
   have pC:∀ j k,Integrable (fun q=>(1/2)*gB p (M q) (du q+(as j).1.2 q.1)+(1/2)*gB p (M q) (du q+(as k).1.2 q.1) -
     gB p (M q) ((2⁻¹:ℝ)•((du q+(as j).1.2 q.1)+(du q+(as k).1.2 q.1)))) (volume.restrict Qs):=fun j k=>by
    have vj:=hdu.add (g6 _ (as j).2.1.2.1).1;have vk:=hdu.add (g6 _ (as k).2.1.2.1).1
    exact(((i5 _ vj).const_mul _).add ((i5 _ vk).const_mul _)).sub
     (i5 _ ((vj.add vk).const_smul (2⁻¹:ℝ)))
   by_cases hp2:2≤p
   ·set cc:ℝ:=((2:ℝ)^(1-4*p)*c0)*τ
    have uP:0<cc:=by positivity
    obtain⟨K,hK⟩:=c6 (1/(cc*ε^p));refine⟨K,fun j hj k hk=>?_⟩
    have j1:(1/2)*(1/((j:ℝ)+1)+1/((k:ℝ)+1))<cc*ε^p:=by
     have hd:0<cc*ε^p:=by positivity
     have h1:1/((j:ℝ)+1)<cc*ε^p:=(a9 (by positivity)).mpr
      (by
        have:=(a9 hd).mp hK
        have:(K:ℝ)≤(j:ℝ)+1:=by exact_mod_cast hj.trans (ct j)
        nlinarith)
     have h2:1/((k:ℝ)+1)<cc*ε^p:=(a9 (by positivity)).mpr
      (by
        have:=(a9 hd).mp hK
        have:(K:ℝ)≤(k:ℝ)+1:=by exact_mod_cast hk.trans (ct k)
        nlinarith)
     linarith
    have oy:=(g6 _ ((as j).2.1.2.1.sub (as k).2.1.2.1))
    have he:cc*(∫ x in U,‖(as j).1.2 x-(as k).1.2 x‖^p)=∫ q in Qs,((2:ℝ)^(1-4*p)*c0)*‖(as j).1.2 q.1-(as k).1.2 q.1‖^p:=by
     rw[al,show(∫ q in Qs,‖(as j).1.2 q.1-(as k).1.2 q.1‖^p)=τ*∫ x in U,‖(as j).1.2 x-(as k).1.2 x‖^p from oy.2];dsimp[cc];ring
    have vB:=(a6 he).trans (aR ((int_rpow gV oy.1).const_mul _) (pC j k) fun q=>by
     have hm:=js.mid_ge hp2 (M q) (hMs q) (du q+(as j).1.2 q.1) (du q+(as k).1.2 q.1)
     dsimp only;rwa[heq_sub] at hm)
    exact eQ ((vB.trans (nH j k)).trans_lt j1) uP.le
   ·push Not at hp2
    exact mi hp hp2 h1 il iU
     (bV (ao fun _=>o (l _) _) (mB 0))
     hMs (js.mid_lt hp2)
     (fun u v=>js.rev_hold (volume.restrict Qs) u v hp2)
     hdu (fun j=>(as j).2.1.2.1) g6 mB
     pC ni nH iH
  obtain⟨K,hK⟩:=x7;exact⟨K,fun j hj k hk=>lg gV iH (as j).2.1.2.1 (as k).2.1.2.1 (hK j hj k hk)⟩)
 have vb:CauchySeq zN:=Metric.cauchySeq_iff.mpr (fun ε iH=>by
  have hCp:=js.hCp;obtain⟨K,hK⟩:=Metric.cauchySeq_iff.mp rV (ε/js.Cp) (c8 iH hCp);refine⟨K,fun j hj k hk=>?_⟩
  have xQ:=js.w0_add _ _ _ _ (as j).2.1 (js.w0_smul (-1) _ _ (as k).2.1);have Dz:=js.poincare _ _ xQ;have h1:dist (zN j) (zN k)≤js.Cp*dist (jU j) (jU k):=nQ hCp (as j).2.1.1 (as k).2.1.1 (as j).2.1.2.1 (as k).2.1.2.1 Dz
  exact bB h1 (by
   calc
    js.Cp*dist (jU j) (jU k)<js.Cp*(ε/js.Cp):=cn (hK j hj k hk) hCp
    _=ε:=bb _ hCp.ne'))
 obtain⟨w2_0,wA⟩:=ca vd;obtain⟨wp_0,wy⟩:=ca vb;obtain⟨dw_0,w7⟩:=ca rV
 have p5:(w2_0:f4 n→ℝ)=ᵐ[f3 U] (wp_0:f4 n→ℝ):=by
  obtain⟨Fu,CE,ED⟩:=ms en wA;have u9:Tendsto (zN ∘ Fu) atTop (nhds wp_0):=wy.comp CE.tendsto_atTop;obtain⟨φ2,CD,y2⟩:=ms (ENNReal.ofReal_ne_zero_iff.mpr gV) u9
  have Es:∀ k,∀ᵐ x ∂(f3 U),(Fv k:f4 n→ℝ) x=(zN k:f4 n→ℝ) x:=fun k=>by
   filter_upwards[(as k).2.2.coeFn_toLp,(as k).2.1.1.coeFn_toLp] with x h1 h2
   exact h1.trans h2.symm
  filter_upwards[ED,y2,ae_all_iff.mpr Es] with x hx1 hx2 hxk
  exact b7 (hx1.comp CD.tendsto_atTop)
   (hx2.congr (fun m=>(hxk (Fu (φ2 m))).symm))
 let w:f4 n→ℝ:=w2_0;let dw:f4 n→f4 n:=dw_0
 have lZ:InW01p p U w dw:=by
  have qI:InW01p p U wp_0 dw:=js.w0_closed (fun k=>(as k).1.1)
   (fun k=>(as k).1.2) wp_0 dw (fun k=>(as k).2.1) (Lp.memLp wp_0) (Lp.memLp dw_0)
   (jK ae (fun k=>(as k).2.1.1) wy)
   (jK ae (fun k=>(as k).2.1.2.1) w7)
  refine⟨qI.1.ae_eq p5.symm,qI.2.1,fun ε iH=>?_⟩
  obtain⟨φ,i8,kb,xp,BV,h5'⟩:=qI.2.2 ε iH;refine⟨φ,i8,kb,xp,?_,h5'⟩
  have he:eLpNorm (w - φ) (ofReal p) (f3 U)=eLpNorm ((wp_0:f4 n→ℝ) - φ) (ofReal p) (f3 U):=bs (p5.mono fun x hx=>by dsimp only[Pi.sub_apply,w];rw[hx])
  rwa[he]
 let pN:sS:=⟨(w,dw),lZ,Lp.memLp w2_0⟩
 have y8:J pN=ι:=eX
  (oz hp h1 il oE (js.op_cont M mj hMs)
   (fun q ζ=>(js.op_struct (M q) (hMs q) ζ).2)
   (fun q=>js.pot_deriv (M q) (hMs q)) (fun q=>js.op_mono (M q) (hMs q))
   hwp hdu hF (fun k=>(as k).2.2) (fun k=>(as k).2.1.2.1) wA w7
   g6 i5 iK has) (B5 pN)
 refine⟨w,dw,lZ,Lp.memLp w2_0,fun ψ i9 lk o5 =>
  lb hp h1 il js mj hMs hwp hdu hF lZ (Lp.memLp w2_0)
   g6 i5 iK (fun g dg hg Cj=>by
    have hm:J pN≤J ⟨(g,dg),hg,Cj⟩:=by rw[y8];exact B5 ⟨(g,dg),hg,Cj⟩
    dsimp only[J,pN] at hm
    have e1:(∫ q in Qs,gB p (M q) (du q+dw q.1)-inner ℝ (F q) (dw q.1))=(∫ q in Qs,gB p (M q) (du q+dw q.1)) - ∫ q in Qs,inner ℝ (F q) (dw q.1):=
     aJ (i5 _ (hdu.add (g6 dw lZ.2.1).1))
      (iK F _ hF (g6 dw lZ.2.1).1)
    have e2:(∫ q in Qs,gB p (M q) (du q+dg q.1)-inner ℝ (F q) (dg q.1))=(∫ q in Qs,gB p (M q) (du q+dg q.1)) - ∫ q in Qs,inner ℝ (F q) (dg q.1):=
     aJ (i5 _ (hdu.add (g6 dg hg.2.1).1))
      (iK F _ hF (g6 dg hg.2.1).1)
    linarith[hm,e1,e2]) ψ i9 lk o5⟩
end P5
namespace P6
open P5
open P12
lemma iN {r:ℝ} (hr:1<r):r.HolderConjugate (r/(r-1)):=
 Real.holderConjugate_iff.mpr ⟨hr,by
  field_simp[show r-1≠0 by linarith,(zero_lt_one.trans hr).ne'];ring⟩
lemma gO {α:Type*} {m:ℕ} [f8 α] {μ:Measure α} {r:ℝ} (hr:1<r)
  {f g:α→f4 m} (hf:MemLp f (ofReal (r/(r-1))) μ)
  (hg:MemLp g (ofReal r) μ):
  Integrable (fun x=>inner ℝ (f x) (g x)) μ ∧
   (∫ x,|inner ℝ (f x) (g x)| ∂μ)≤
    (eLpNorm f (ofReal (r/(r-1))) μ).toReal*(eLpNorm g (ofReal r) μ).toReal:=by
 have iI:=(iN hr).symm
 have Cd:Integrable (fun x=>‖f x‖*‖g x‖) μ :=
  (((int_rpow iI.pos hf).div_const _).add ((int_rpow iI.symm.pos hg).div_const _)).mono'
   (hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm)
   (ac _ fun x=>by
    rw[ak (aF (l _) (l _))]
    have h:=a8 (w₁:=1/(r/(r-1))) (w₂:=1/r)
     (p₁:=‖f x‖^(r/(r-1))) (p₂:=‖g x‖^r) (one_div_nonneg.mpr iI.pos.le)
     (one_div_nonneg.mpr iI.symm.pos.le) (by positivity) (by positivity)
     (by simpa [dp] using iI.inv_add_inv_eq_one)
    rwa[← af (l _),← af (l _),aw iI.pos.ne',aw iI.symm.pos.ne',ay,ay,br,br] at h)
 have h1:Integrable (fun x=>inner ℝ (f x) (g x)) μ :=
  Cd.mono' ((@dd ℝ (f4 m) _ _ _).comp_aestronglyMeasurable
    (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
   (ac _ fun x=>by rw[Y];exact aO _ _)
 refine⟨h1,(aR h1.abs Cd fun x=>aO _ _).trans ?_⟩
 have hh:=bG iI hf.norm hg.norm;simp only[norm_norm] at hh
 have e1:(∫ x,‖f x‖^(r/(r-1)) ∂μ)^(1/(r/(r-1)))=(eLpNorm f (ofReal (r/(r-1))) μ).toReal:=by
  rw[← h8 iI.pos hf,← af ah,aw iI.pos.ne',ay]
 have e2:(∫ x,‖g x‖^r ∂μ)^(1/r)=(eLpNorm g (ofReal r) μ).toReal:=by
  rw[← h8 iI.symm.pos hg,← af ah,aw iI.symm.pos.ne',ay]
 rwa[e1,e2] at hh
lemma iM {α:Type*} [f8 α] {μ:Measure α} {r:ℝ} (hr:1<r)
  {f g:α→ℝ} (hf:MemLp f (ofReal r) μ)
  (hg:MemLp g (ofReal (r/(r-1))) μ):Integrable (fun x=>f x*g x) μ:=by
 have h:=(gO hr (f:=fun x=>WithLp.toLp 2 fun _:Fin 1=>g x)
  (g:=fun x=>WithLp.toLp 2 fun _:Fin 1=>f x)
  (g5 (iN hr).symm.pos (((bD 2 fun _:Fin 1=>ℝ).comp
   (cd fun _=>aZ)).comp_aestronglyMeasurable hg.aestronglyMeasurable)
   ((int_rpow (iN hr).symm.pos hg).congr (ac _ fun x=>by
    simp[EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs])))
  (g5 (zero_lt_one.trans hr) (((bD 2 fun _:Fin 1=>ℝ).comp
   (cd fun _=>aZ)).comp_aestronglyMeasurable hf.aestronglyMeasurable)
   ((int_rpow (zero_lt_one.trans hr) hf).congr (ac _ fun x=>by
    simp[EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs])))).1
 exact h.congr (ac _ fun x=>by simp[PiLp.inner_apply])
lemma l0 {n:ℕ} {p c0 c1:ℝ} (hp:1<p) (ut:0<c0) (du F ζ ξ:f4 n)
  (hco:c0*‖du+ζ‖^p ≤ inner ℝ ξ (du+ζ)) (t9:‖ξ‖≤c1*‖du+ζ‖^(p-1))
  (nw:0<c1):
  (c0/4)*‖du+ζ‖^p -
   (((p*(c0/4))^(-(1/p))*‖F‖)^(p/(p-1))/(p/(p-1))+((p/(p-1)*(c0/(4*c1^(p/(p-1)))))^(-(1/(p/(p-1))))*‖du‖)^p/p+‖F‖*‖du‖) ≤ inner ℝ (ξ - F) ζ:=by
 have gV:0<p:=zero_lt_one.trans hp;set p':ℝ:=p/(p-1);have iI:p.HolderConjugate p':=iN hp;have hE:0<p':=iI.symm.pos
 have yw:∀ {r r' ε a b:ℝ},r.HolderConjugate r'→0<ε→0≤a→0≤b→a*b≤ε*a^r+((r*ε)^(-(1/r))*b)^r'/r':=by
  intro r r' ε a b hrq iH ha hb;set s:ℝ:=(r*ε)^(1/r);have hs:0<s:=be (mul_pos hrq.pos iH) _
  have h:=a8 (w₁:=1/r) (w₂:=1/r')
   (p₁:=(s*a)^r) (p₂:=(s⁻¹*b)^r') (one_div_nonneg.mpr hrq.pos.le)
   (one_div_nonneg.mpr hrq.symm.pos.le) (by positivity) (by positivity)
   (by simpa [dp] using hrq.inv_add_inv_eq_one)
  rw[← af (by positivity),← af (by positivity),aw hrq.pos.ne',aw hrq.symm.pos.ne',ay,ay,show s*a*(s⁻¹*b)=a*b by field_simp[hs.ne'],
   show(1/r)*(s*a)^r=ε*a^r by
    rw[aD hs.le ha,← af (aF hrq.pos.le iH.le),bE hrq.pos.ne',ay];field_simp[hrq.pos.ne'],
   show s⁻¹=(r*ε)^(-(1/r)) from(e9 (aF hrq.pos.le iH.le) _).symm,
   br] at h
  exact h
 have FU:inner ℝ (ξ - F) ζ=inner ℝ ξ (du+ζ)-inner ℝ ξ du-inner ℝ F (du+ζ)+inner ℝ F du:=by simp only[bC,cW];ring
 have h1:=(cZ _).trans (aO ξ du);have h2:=(cZ _).trans (aO F (du+ζ));have h3:=(neg_le_abs _).trans (aO F du);have hy1:=yw iI (show 0<c0/4 by positivity) (l (du+ζ)) (l F)
 rw[cj ‖du+ζ‖] at hy1
 have hy2:=yw iI.symm (show 0<c0/(4*c1^p') by positivity) (l ξ)
  (l du)
 have hξp:(c0/(4*c1^p'))*‖ξ‖^p'≤(c0/4)*‖du+ζ‖^p:=by
  have hr:=(an (l _) t9 hE.le).trans (a6 (by
   rw[aD nw.le (by positivity),← af (l _),show(p-1)*p'=p from bb p (by linarith)]))
  refine(O hr (by positivity)).trans (a6 ?_)
  field_simp[(be nw p').ne']
 have ku:0≤(c0/4)*‖du+ζ‖^p:=by positivity
 linarith
structure kt (n:ℕ) where
 lamLo:ℝ→ℝ→ℝ→ℝ
 lamHi:ℝ→ℝ→ℝ→ℝ
 c0P:ℝ→ℝ→ℝ→ℝ
 c1P:ℝ→ℝ→ℝ→ℝ
 c01:∀ p gS gU,1<p→0<gS→gS≤gU→0<lamLo p gS gU∧lamLo p gS gU≤lamHi p gS gU∧0<c0P p gS gU∧c0P p gS gU≤c1P p gS gU
 approx:∀ {p gS gU},1<p→0<gS→gS≤gU→∀ {Q':Set (f4 n × ℝ)},gp Q'→volume Q'<⊤→∀ {F G:f4 n × ℝ→f4 n},gl F (volume.restrict Q')→MemLp G (ofReal p) (f3 Q')→(∀ q∈Q',gS*‖G q‖^p ≤ inner ℝ (F q) (G q)∧‖F q‖≤gU*‖G q‖^(p-1))→
  ∃ (g7:ℕ→f4 n→ℝ→f4 n→f4 n)
   (jf:ℕ→f4 n × ℝ→f4 n →L[ℝ] f4 n),
   (∀ k,ContDiff ℝ e (jf k)∧(∀ q,gF (lamLo p gS gU) (lamHi p gS gU) (jf k q))∧(∀ x t ζ,g7 k x t ζ=gC p (jf k (x,t)) ζ)∧gv p (g7 k)∧
    (∀ x t ζ,c0P p gS gU*‖ζ‖^p ≤ inner ℝ (g7 k x t ζ) ζ∧‖g7 k x t ζ‖≤c1P p gS gU*‖ζ‖^(p-1)))∧
   Tendsto (fun k=>∫ q in Q',‖g7 k q.1 q.2 (G q)-F q‖^(p/(p-1))) atTop (nhds 0)
 op_struct:∀ {p l1 l2},1<p→0<l1→l1≤l2→∀ {M:f4 n →L[ℝ] f4 n},gF l1 l2 M→∀ ζ,
  l1^(p/2)*‖ζ‖^p ≤ inner ℝ (gC p M ζ) ζ∧‖gC p M ζ‖≤l2^(p/2)*‖ζ‖^(p-1)
 op_cont:∀ {p l1 l2},1<p→0<l1→l1≤l2→∀ {M:f4 n × ℝ→f4 n →L[ℝ] f4 n},Continuous M→(∀ q,gF l1 l2 (M q))→Continuous (fun q:(f4 n × ℝ) × f4 n=>gC p (M q.1) q.2)
 op_mono:∀ {p l1 l2},1<p→0<l1→l1≤l2→∀ {M:f4 n →L[ℝ] f4 n},gF l1 l2 M→∀ ζ η,0 ≤ inner ℝ (gC p M ζ - gC p M η) (ζ - η)
 op_strict:∀ {p l1 l2},1<p→0<l1→l1≤l2→∀ {M:f4 n →L[ℝ] f4 n},gF l1 l2 M→∀ ζ η,inner ℝ (gC p M ζ - gC p M η) (ζ - η)=0→ζ=η
 simon_ge:∀ {p l1 l2},2≤p→0<l1→l1≤l2→∀ {M:f4 n →L[ℝ] f4 n},gF l1 l2 M→∀ ζ η,
  (4:ℝ)^(1-p)*l1^(p/2)*‖ζ - η‖^p ≤ inner ℝ (gC p M ζ - gC p M η) (ζ - η)
 simon_lt:∀ {p l1 l2},1<p→p<2→0<l1→l1≤l2→∀ {M:f4 n →L[ℝ] f4 n},gF l1 l2 M →
  ∀ ζ η,‖ζ‖+‖η‖≠0 →
   (p-1)*l2^((p-2)/2)*l1*(‖ζ‖+‖η‖)^(p-2)*‖ζ - η‖^2 ≤ inner ℝ (gC p M ζ - gC p M η) (ζ - η)
 rev_hold:∀ {p},1<p→p<2→∀ {μ:Measure (f4 n × ℝ)} {u v:f4 n × ℝ→f4 n},MemLp u (ofReal p) μ→MemLp v (ofReal p) μ→∀ {c},0<c→∀ {D:f4 n × ℝ→ℝ},Integrable D μ→(∀ᵐ q ∂μ,c*(‖u q‖+‖v q‖)^(p-2)*‖u q-v q‖^2≤D q)→
  (∫ q,‖u q-v q‖^p ∂μ)≤
   (c⁻¹*∫ q,D q ∂μ)^(p/2)*((2:ℝ)^(p-1)*((∫ q,‖u q‖^p ∂μ)+∫ q,‖v q‖^p ∂μ))^((2-p)/2)
 w0_zero:∀ (p:ℝ) (U:Set (f4 n)),1<p→InW01p p U 0 0
 w0_test:∀ {p:ℝ} {U:Set (f4 n)},1<p→∀ φ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U→InW01p p U φ (gradX φ)
 w0_congr:∀ {p:ℝ} {U:Set (f4 n)} {f f':f4 n→ℝ} {df df':f4 n→f4 n},InW01p p U f df→f=ᵐ[f3 U] f'→df=ᵐ[f3 U] df'→InW01p p U f' df'
 w0_add:∀ {p:ℝ} {U:Set (f4 n)} {ky kx:f4 n→ℝ} {kq kp:f4 n→f4 n},1<p→InW01p p U ky kq→InW01p p U kx kp→InW01p p U (ky+kx) (kq+kp)
 w0_smul:∀ {p:ℝ} {U:Set (f4 n)} (c:ℝ) {f:f4 n→ℝ} {df:f4 n→f4 n},1<p→InW01p p U f df→InW01p p U (c•f) (c•df)
 w0_closed:∀ {p:ℝ} {U:Set (f4 n)},1<p→∀ (fs:ℕ→f4 n→ℝ) (dfs:ℕ→f4 n→f4 n) f df,(∀ k,InW01p p U (fs k) (dfs k))→MemLp f (ofReal p) (f3 U)→MemLp df (ofReal p) (f3 U)→Tendsto (fun k=>eLpNorm (f-fs k) (ofReal p) (f3 U)) atTop (nhds 0)→Tendsto (fun k=>eLpNorm (df-dfs k) (ofReal p) (f3 U)) atTop (nhds 0)→InW01p p U f df
 w0_weak:∀ {p:ℝ} {U:Set (f4 n)} {f:f4 n→ℝ} {df:f4 n→f4 n},1<p→IsOpen U→InW01p p U f df→IsWeakGrad U f df
 poincare:∀ {p:ℝ} {U:Set (f4 n)},1≤n→1<p→gi U →
  ∃ C>0,∀ f df,InW01p p U f df →
   eLpNorm f (ofReal p) (f3 U)≤ofReal C*eLpNorm df (ofReal p) (f3 U)
 wk_compact:∀ {m:ℕ} {μ:Measure (f4 n × ℝ)} {r:ℝ},1<r →
  ∀ [Fact (1≤ofReal r)] [Fact (1≤ofReal (r/(r-1)))]
   [gh (Lp (f4 m) (ofReal (r/(r-1))) μ)],
  ∀ {C},0≤C→∀ {f:ℕ→f4 n × ℝ→f4 m}
   (md:∀ k,MemLp (f k) (ofReal r) μ),
  (∀ k,(eLpNorm (f k) (ofReal r) μ).toReal≤C)→
  ∃ (φ:ℕ→ℕ) (iT:f4 n × ℝ→f4 m) (ls:MemLp iT (ofReal r) μ),go φ∧(eLpNorm iT (ofReal r) μ).toReal≤C ∧
   (∀ g,MemLp g (ofReal (r/(r-1))) μ →
    Tendsto (fun k=>∫ q,inner ℝ (f (φ k) q) (g q) ∂μ) atTop
     (nhds (∫ q,inner ℝ (iT q) (g q) ∂μ)))∧
   (∀ T:Lp (f4 m) (ofReal r) μ →L[ℝ] ℝ,Tendsto (fun k=>T ((md (φ k)).toLp (f (φ k)))) atTop (nhds (T (ls.toLp iT))))
 energy:∀ {p:ℝ} {U:Set (f4 n)},1<p→IsOpen U→gi U→∀ {gw gK},gw<gK→∀ {z:f4 n→ℝ→ℝ} {dz H:f4 n→ℝ→f4 n},InC0L2 U (Icc gw gK) z→InLpW01p p U gw gK z dz →
  MemLp (uncurry H) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gw gK))→
  (∀ φ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U×ˢIoo gw gK →
   ∫ q in U×ˢIoo gw gK,(- z q.1 q.2*partialT φ q+inner ℝ (H q.1 q.2) (spatialGrad φ q))=0)→
  ∀ s∈Icc gw gK,
   (1/2:ℝ)*(∫ x in U,(z x s)^2)-(1/2:ℝ)*(∫ x in U,(z x gw)^2)+(∫ q in U×ˢIoo gw s,inner ℝ (H q.1 q.2) (dz q.1 q.2))=0
 c0_rep:∀ {p:ℝ} {U:Set (f4 n)},1<p→IsOpen U→gi U→∀ {gw gX gx},gw<gX→gX<gx→∀ {w:f4 n→ℝ→ℝ} {dw H:f4 n→ℝ→f4 n},MemLp (uncurry w) 2 (volume.restrict (U×ˢIoo gw gx))→InLpW01p p U gw gx w dw →
  MemLp (uncurry H) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gw gx))→
  (∀ φ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U×ˢIoo (gw-1) gx →
   ∫ q in U×ˢIoo gw gx,(- w q.1 q.2*partialT φ q+inner ℝ (H q.1 q.2) (spatialGrad φ q))=0)→
  ∃ wT:f4 n→ℝ→ℝ,InC0L2 U (Icc gw gX) wT∧((fun x=>wT x gw)=ᵐ[f3 U] 0)∧(uncurry wT=ᵐ[volume.restrict (U×ˢIoo gw gX)] uncurry w)∧
   (∀ s∈Icc gw gX,(1/2:ℝ)*(∫ x in U,(wT x s)^2)+(∫ q in U×ˢIoo gw s,inner ℝ (H q.1 q.2) (dw q.1 q.2))=0)
 rothe:∀ {p l1 l2:ℝ} {U:Set (f4 n)},1≤n→1<p→0<l1→l1≤l2→IsOpen U→gi U→∀ {ta tb},ta<tb→∀ {M:f4 n × ℝ→f4 n →L[ℝ] f4 n},Continuous M→(∀ q,gF l1 l2 (M q))→∀ {wp},MemLp wp 2 (f3 U)→∀ {du F:f4 n × ℝ→f4 n},MemLp du (ofReal p) (volume.restrict (U×ˢIoo ta tb))→MemLp F (ofReal (p/(p-1))) (volume.restrict (U×ˢIoo ta tb))→
  ∃ (w:f4 n→ℝ) (dw:f4 n→f4 n),InW01p p U w dw∧MemLp w 2 (f3 U)∧
   ∀ ψ i9,InW01p p U ψ i9→MemLp ψ 2 (f3 U)→
    (∫ x in U,(w x-wp x)*ψ x)+(∫ q in U×ˢIoo ta tb,inner ℝ (gC p (M q) (du q+dw q.1)-F q) (i9 q.1))=0
def jG (s:ℝ):f4 1:=WithLp.toLp 2 (fun _=>s)
@[simp] lemma norm_toS1 (s:ℝ):‖jG s‖=|s|:=by
 simp[jG,EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs]
@[simp] lemma inner_toS1 (s t:ℝ):inner ℝ (jG s) (jG t)=s*t:=by
 simp[jG,PiLp.inner_apply,mul_comm]
lemma io {α:Type*} [f8 α] {μ:Measure α} {r:ENNReal} {f:α→ℝ}
  (hf:MemLp f r μ):MemLp (fun x=>jG (f x)) r μ:=by
 have hc:Continuous jG:=(bD 2 _).comp (cd fun _=>aZ)
 refine⟨hc.comp_aestronglyMeasurable hf.aestronglyMeasurable,?_⟩
 have he:eLpNorm (fun x=>jG (f x)) r μ=eLpNorm f r μ:=eLpNorm_congr_norm_ae (ac _ fun x=>by rw[norm_toS1,Y])
 rw[he];exact hf.eLpNorm_lt_top
lemma hD {n:ℕ} {U:Set (f4 n)} {I:Set ℝ} {P:f4 n × ℝ→Prop}
  (h:∀ᵐ q ∂(volume.restrict (U×ˢI)),P q):
  ∀ᵐ t ∂(f3 I),∀ᵐ x ∂(f3 U),P (x,t):=by
 let μ:=(volume:Measure (f4 n × ℝ)).restrict (U×ˢI);let s:=toMeasurable μ {q | ¬ P q};have x8:gp s:=measurableSet_toMeasurable μ _
 have vn:((volume.restrict U).prod (volume.restrict I)) s=0:=by
  rw[ag U I];exact(measure_toMeasurable _).trans h
 rw[Measure.prod_apply_symm x8] at vn;filter_upwards[(eR (measurable_measure_prodMk_right x8)).mp vn] with t ht
 exact dr (fun x (hx:¬ P (x,t))=>subset_toMeasurable μ _ hx) ht
lemma kX {n:ℕ} (fc:kt n) {p:ℝ} (hp:1<p)
  [Fact (1≤ofReal p)] {U:Set (f4 n)} {gw gx:ℝ}
  {ws:ℕ→f4 n→ℝ→ℝ} {jU:ℕ→f4 n→ℝ→f4 n}
  {w:f4 n→ℝ→ℝ} {dw:f4 n→ℝ→f4 n}
  (hws:∀ k,InLpW01p p U gw gx (ws k) (jU k))
  (hw:MemLp (uncurry w) (ofReal p) (volume.restrict (U×ˢIoo gw gx)))
  (hdw:MemLp (uncurry dw) (ofReal p) (volume.restrict (U×ˢIoo gw gx)))
  (Ah:∀ T:Lp (f4 1) (ofReal p)
    (volume.restrict (U×ˢIoo gw gx))→L[ℝ] ℝ,
   Tendsto (fun k=>T ((io (hws k).1).toLp (fun q=>jG (ws k q.1 q.2)))) atTop
    (nhds (T ((io hw).toLp (fun q=>jG (w q.1 q.2))))))
  (yN:∀ T:Lp (f4 n) (ofReal p)
    (volume.restrict (U×ˢIoo gw gx))→L[ℝ] ℝ,
   Tendsto (fun k=>T ((hws k).2.1.toLp (uncurry (jU k)))) atTop
    (nhds (T (hdw.toLp (uncurry dw))))):
  InLpW01p p U gw gx w dw:=by
 have gV:0<p:=zero_lt_one.trans hp;let μ:=(volume:Measure (f4 n × ℝ)).restrict (U×ˢIoo gw gx);let X:=Lp (f4 1) (ofReal p) μ × Lp (f4 n) (ofReal p) μ
 let S:Submodule ℝ X :=
  {carrier:={z | ∀ᵐ t ∂(volume.restrict (Ioo gw gx)),InW01p p U (fun x=>(z.1 (x,t)).ofLp 0) (fun x=>z.2 (x,t))}
   zero_mem':=by
    filter_upwards[hD (Lp.coeFn_zero (f4 1) (ofReal p) μ),hD (Lp.coeFn_zero (f4 n) (ofReal p) μ)] with t h1 h2
    exact fc.w0_congr (fc.w0_zero p U hp) (h1.mono fun x hx=>by simp_all)
     (h2.mono fun x hx=>hx.symm)
   add_mem':=fun{a b} ha hb=>by
    filter_upwards[ha,hb,hD (eM a.1 b.1),hD (eM a.2 b.2)] with t wa wb h1 h2
    exact fc.w0_congr (fc.w0_add hp wa wb) (h1.mono fun x hx=>(dJ (fun v:f4 1=>v.ofLp 0) hx).symm)
     (h2.mono fun x hx=>hx.symm)
   smul_mem':=fun c {a} ha=>by
    filter_upwards[ha,hD (es c a.1),hD (es c a.2)] with t wa h1 h2
    exact fc.w0_congr (fc.w0_smul c hp wa) (h1.mono fun x hx=>(dJ (fun v:f4 1=>v.ofLp 0) hx).symm)
     (h2.mono fun x hx=>hx.symm)}
 have BB:IsClosed (S:Set X):=by
  refine IsSeqClosed.isClosed fun zs z hzs pv=>?_
  have ii:∀ k:ℕ,∃ m,dist (zs m) z<((1/2:ℝ)^k)^(1/p):=fun k =>
   let⟨m,hm⟩:=Metric.tendsto_atTop.mp pv _ (by positivity);⟨m,hm m le_rfl⟩
  choose φ kc using ii
  have yL:∀ᵐ t ∂(volume.restrict (Ioo gw gx)),
    Tendsto (fun k=>∫ x in U,|(z.1 (x,t)).ofLp 0-((zs (φ k)).1 (x,t)).ofLp 0|^p)
     atTop (nhds 0):=by
   have qw:∀ k,(∫ q in U×ˢIoo gw gx,‖z.1 q-(zs (φ k)).1 q‖^p)≤(1/2:ℝ)^k:=fun k=>by
    have hd:‖z.1-(zs (φ k)).1‖≤((1/2:ℝ)^k)^(1/p):=by
     rw[dB];exact(a3 _ _).trans (by have:=(kc k).le;rwa[eL,bA,bA] at this)
    have hi:=int_rpow gV ((Lp.memLp z.1).sub (Lp.memLp (zs (φ k)).1))
    have heq:(∫ q,‖(z.1-(zs (φ k)).1) q‖^p ∂μ)≤(1/2:ℝ)^k:=by
     rw[← h8 gV (Lp.memLp _),← b9]
     exact(an (l _) hd gV.le).trans (a6 (by
      rw[← af (by positivity),bE gV.ne',ay]))
    refine bV (a6 ?_) heq
    exact aq ((bW z.1 (zs (φ k)).1).mono fun q hq=>by dsimp only;rw[hq,Pi.sub_apply])
   have nk:∀ k,Integrable (fun q=>‖z.1 q-(zs (φ k)).1 q‖^p)
     ((volume.restrict U).prod (volume.restrict (Ioo gw gx))):=fun k=>by
    rw[ag U _];exact int_rpow gV ((Lp.memLp z.1).sub (Lp.memLp _))
   have De:(∫⁻ t in Ioo gw gx,∑' k,ofReal (∫ x in U,‖z.1 (x,t)-(zs (φ k)).1 (x,t)‖^p))<⊤:=by
    rw[dM fun k=>(nk k).integral_prod_right.aemeasurable.ennreal_ofReal]
    refine bB (c4 fun k=>?_)
     (by
       rw[← cb (fun _=>by positivity)
        (cg (r:=(1/2:ℝ)) (by norm_num) (by norm_num))]
       exact bt)
    rw[← aA (nk k).integral_prod_right
     (ac _ fun _=>ao fun _=>o (l _) _),
     ← bj _ (nk k),ag U _,← bF]
    exact aL (qw k)
   have hm:AEMeasurable (fun t=>∑' k:ℕ,ofReal (∫ x in U,‖z.1 (x,t)-(zs (φ k)).1 (x,t)‖^p)) (volume.restrict (Ioo gw gx)):=AEMeasurable.tsum fun k=>(nk k).integral_prod_right.aemeasurable.ennreal_ofReal
   filter_upwards[eE hm De.ne] with t ht
   have h0:=(cK c9).comp
    (bI ht.ne)
   have h00:Tendsto (fun k=>(ofReal (∫ x in U,‖z.1 (x,t)-(zs (φ k)).1 (x,t)‖^p)).toReal)
     atTop (nhds 0):=by simpa only [dP,ENNReal.toReal_zero] using h0
   have sH:Tendsto (fun k=>∫ x in U,‖z.1 (x,t)-(zs (φ k)).1 (x,t)‖^p) atTop (nhds 0):=
    h00.congr fun k=>ad (ao fun _=>o (l _) _)
   refine sH.congr fun k=>aq (ac _ fun x=>?_)
   have:‖z.1 (x,t)-(zs (φ k)).1 (x,t)‖=
     |(z.1 (x,t)).ofLp 0-((zs (φ k)).1 (x,t)).ofLp 0|:=by
    simp[EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs]
   rw[this]
  have yK:∀ᵐ t ∂(volume.restrict (Ioo gw gx)),Tendsto (fun k=>∫ x in U,‖z.2 (x,t)-(zs (φ k)).2 (x,t)‖^p) atTop (nhds 0):=by
   have qw:∀ k,(∫ q in U×ˢIoo gw gx,‖z.2 q-(zs (φ k)).2 q‖^p)≤(1/2:ℝ)^k:=fun k=>by
    have hd:‖z.2-(zs (φ k)).2‖≤((1/2:ℝ)^k)^(1/p):=by
     rw[dB];exact(bQ _ _).trans (by have:=(kc k).le;rwa[eL,bA,bA] at this)
    have heq:(∫ q,‖(z.2-(zs (φ k)).2) q‖^p ∂μ)≤(1/2:ℝ)^k:=by
     rw[← h8 gV (Lp.memLp _),← b9]
     exact(an (l _) hd gV.le).trans (a6 (by
      rw[← af (by positivity),bE gV.ne',ay]))
    exact(a6 (aq ((bW z.2 (zs (φ k)).2).mono fun q hq=>by rw[hq,Pi.sub_apply]))).trans heq
   have nk:∀ k,Integrable (fun q=>‖z.2 q-(zs (φ k)).2 q‖^p)
     ((volume.restrict U).prod (volume.restrict (Ioo gw gx))):=fun k=>by
    rw[ag U _];exact int_rpow gV ((Lp.memLp z.2).sub (Lp.memLp _))
   have De:(∫⁻ t in Ioo gw gx,∑' k,ofReal (∫ x in U,‖z.2 (x,t)-(zs (φ k)).2 (x,t)‖^p))<⊤:=by
    rw[dM fun k=>(nk k).integral_prod_right.aemeasurable.ennreal_ofReal]
    refine bB (c4 fun k=>?_)
     (by
       rw[← cb (fun _=>by positivity)
        (cg (r:=(1/2:ℝ)) (by norm_num) (by norm_num))]
       exact bt)
    rw[← aA (nk k).integral_prod_right
     (ac _ fun _=>ao fun _=>o (l _) _),
     ← bj _ (nk k),ag U _,← bF]
    exact aL (qw k)
   have q4:AEMeasurable (fun t=>∑' k:ℕ,ofReal (∫ x in U,‖z.2 (x,t)-(zs (φ k)).2 (x,t)‖^p)) (volume.restrict (Ioo gw gx)):=AEMeasurable.tsum fun k=>(nk k).integral_prod_right.aemeasurable.ennreal_ofReal
   filter_upwards[eE q4 De.ne] with t ht
   have h0:=(cK c9).comp
    (bI ht.ne)
   have sH:Tendsto (fun k=>(ofReal (∫ x in U,‖z.2 (x,t)-(zs (φ k)).2 (x,t)‖^p)).toReal) atTop (nhds 0):=by simpa [dP] using h0
   exact sH.congr fun k=>ad (ao fun _=>o (l _) _)
  have CX:Integrable (fun q=>‖z.1 q‖^p)
    ((volume.restrict U).prod (volume.restrict (Ioo gw gx))):=by
   rw[ag U _];exact int_rpow gV (Lp.memLp z.1)
  have CV:Integrable (fun q=>‖z.2 q‖^p)
    ((volume.restrict U).prod (volume.restrict (Ioo gw gx))):=by
   rw[ag U _];exact int_rpow gV (Lp.memLp z.2)
  have CY:gl z.1
    ((volume.restrict U).prod (volume.restrict (Ioo gw gx))):=by
   rw[ag U _];exact(Lp.memLp z.1).aestronglyMeasurable
  have CW:gl z.2
    ((volume.restrict U).prod (volume.restrict (Ioo gw gx))):=by
   rw[ag U _];exact(Lp.memLp z.2).aestronglyMeasurable
  have w6:∀ {E:Type} [f5 E] (g:ℕ→f4 n→E),(∀ k,MemLp (g k) (ofReal p) (f3 U))→Tendsto (fun k=>∫ x in U,‖g k x‖^p) atTop (nhds 0)→Tendsto (fun k=>eLpNorm (g k) (ofReal p) (f3 U)) atTop (nhds 0):=by
   intro E _ g kU hgt
   have h1:Tendsto (fun k=>(ofReal (∫ x in U,‖g k x‖^p))^(1/p)) atTop
     (nhds 0):=by
    have sH:Tendsto (fun k=>ofReal (∫ x in U,‖g k x‖^p)) atTop (nhds 0):=by simpa using cq hgt
    have hc:=(d0 (y:=1/p).tendsto 0).comp sH;rw[ev (one_div_pos.mpr gV)] at hc;exact hc
   refine h1.congr fun k=>?_
   rw[← h8 gV (kU k)];refine(au (o ah p) (one_div_nonneg.mpr gV.le)).trans ?_
   rw[← af ah,aw gV.ne',ay,bo (kU k).eLpNorm_lt_top.ne]
  filter_upwards[ae_all_iff.mpr fun k=>hzs (φ k),yL,yK,CX.prod_left_ae,CV.prod_left_ae,CY.prodMk_right,CW.prodMk_right]
   with t hwk D1 hf2 rR sQ tY q4
  have hcp:Continuous (fun v:f4 1=>v.ofLp 0):=(ey 0).comp (bK 2 _)
  have AO:MemLp (fun x=>(z.1 (x,t)).ofLp 0) (ofReal p) (f3 U):=
   g5 gV (hcp.comp_aestronglyMeasurable tY) (rR.congr (ac _ fun x=>by
    simp[EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs]))
  have AN:MemLp (fun x=>z.2 (x,t)) (ofReal p) (f3 U):=g5 gV q4 sQ
  exact fc.w0_closed hp _ _ _ _ hwk AO AN
   (w6 _ (fun k=>AO.sub (hwk k).1) (by simpa [Y] using D1))
   (w6 _ (fun k=>AN.sub (hwk k).2.1) hf2)
 let z0:X:=((io hw).toLp (fun q=>jG (w q.1 q.2)),hdw.toLp (uncurry dw))
 let zk:ℕ→X:=fun k=>((io (hws k).1).toLp (fun q=>jG (ws k q.1 q.2)),(hws k).2.1.toLp (uncurry (jU k)))
 have hzk:∀ k,zk k∈(S:Set X):=fun k=>by
  filter_upwards[(hws k).2.2,hD ((io (hws k).1).coeFn_toLp),hD (hws k).2.1.coeFn_toLp] with t hwt h1 h2
  exact fc.w0_congr hwt (h1.mono fun x hx=>by have h0:=dJ (fun v:f4 1=>v.ofLp 0) hx;exact h0.symm) (h2.mono fun x hx=>hx.symm)
 have Ad:z0∈(S:Set X):=by
  by_contra jO
  obtain⟨f,u,hfu,huf⟩:=geometric_hahn_banach_point_closed S.convex BB jO
  have oi:Tendsto (fun k=>f (zk k)) atTop (nhds (f z0)):=by
   have vU:∀ y:X,f y=f.comp (ContinuousLinearMap.inl ℝ _ _) y.1+f.comp (ContinuousLinearMap.inr ℝ _ _) y.2:=fun y=>by
    change f y=f (y.1,0)+f (0,y.2);rw[← map_add];congr 1;exact Prod.ext (cv _).symm (eV _).symm
   simp_rw[vU];exact(Ah _).add (yN _)
  exact not_le_of_gt hfu (eg oi fun k=>(huf _ (hzk k)).le)
 refine⟨hw,hdw,?_⟩
 filter_upwards[Ad,hD (io hw).coeFn_toLp,hD hdw.coeFn_toLp] with t hwt h1 h2
 exact fc.w0_congr hwt (h1.mono fun x hx=>dJ (fun v:f4 1=>v.ofLp 0) hx) (h2.mono fun x hx=>by simpa [uncurry] using hx)
lemma ns {n:ℕ} (fc:kt n) {p:ℝ} (hp:1<p)
  {U:Set (f4 n)} (hUb:gi U) {gy gE ta tb:ℝ} (oE:ta<tb)
  {φ:f4 n × ℝ→ℝ} (it:ContDiff ℝ e φ) (hY:gj φ)
  (jA:tsupport φ⊆U×ˢIoo gy gE):
  InW01p p U (fun x=>(tb-ta)⁻¹*∫ t in Ioo ta tb,φ (x,t))
   (fun x=>(tb-ta)⁻¹•∫ t in Ioo ta tb,spatialGrad φ (x,t))∧
   MemLp (fun x=>(tb-ta)⁻¹*∫ t in Ioo ta tb,φ (x,t)) 2 (f3 U):=by
 have gV:0<p:=zero_lt_one.trans hp;have iU:0<tb-ta:=sub_pos.mpr oE
 have qc:Continuous (spatialGrad φ):=
  (bD 2 _).comp (cd fun i=>(it.continuous_fderiv (by simp)).clm_apply aS)
 have sr:gj (spatialGrad φ):=
  ax hY.isCompact fun q hq=>by
   by_contra jO
   have lV:φ =ᶠ[nhds q] 0:=by
    filter_upwards[isOpen_compl_iff.mpr (bq φ) |>.mem_nhds jO] with z hz
    exact ai hz
   exact hq (by ext i;simp[spatialGrad,lV.fderiv_eq])
 have C7:=Metric.uniformContinuous_iff.mp (hY.uniformContinuous_of_continuous it.continuous);have Db:=Metric.uniformContinuous_iff.mp (sr.uniformContinuous_of_continuous qc);let rs (L ℓ:ℕ):ℝ:=ta+((ℓ:ℝ)+1/2)*((tb-ta)/((L:ℝ)+1));let B2 (L:ℕ) (x:f4 n):ℝ:=((L:ℝ)+1)⁻¹*∑ ℓ∈Finset.range (L+1),φ (x,rs L ℓ);let zr (L:ℕ) (x:f4 n):f4 n:=((L:ℝ)+1)⁻¹•∑ ℓ∈Finset.range (L+1),spatialGrad φ (x,rs L ℓ)
 have so:∀ s:ℝ,InW01p p U (fun x=>φ (x,s)) (fun x=>spatialGrad φ (x,s)):=fun s=>by
  let fs:f4 n→ℝ:=fun x=>φ (x,s)
  have B9:ContDiff ℝ e fs:=it.comp (contDiff_id.prodMk contDiff_const)
  have wF:tsupport fs⊆Prod.fst '' tsupport φ:=by
   refine fE ?_ (hY.isCompact.image continuous_fst).isClosed
   intro x hx;exact⟨(x,s),dm φ hx,rfl⟩
  have AX:gj fs :=
   ax (hY.isCompact.image continuous_fst)
    ((dm fs).trans wF)
  have hU1:tsupport fs⊆U:=wF.trans (by rintro _ ⟨q,hq,rfl⟩;exact(jA hq).1)
  have t9:gradX fs=fun x=>spatialGrad φ (x,s):=by
   ext x i
   have D1:HasFDerivAt fs ((fderiv ℝ φ (x,s)).comp (ContinuousLinearMap.inl ℝ _ _)) x :=
    (it.differentiable (by simp) (x,s)).hasFDerivAt.comp x
     ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x))
   simp[gradX,spatialGrad,D1.fderiv]
  rw[← t9];exact fc.w0_test hp fs B9 AX hU1
 have o4:∀ L,InW01p p U (B2 L) (zr L):=fun L=>by
  have kL:∀ m:ℕ,InW01p p U (fun x=>∑ ℓ∈Finset.range m,φ (x,rs L ℓ))
    (fun x=>∑ ℓ∈Finset.range m,spatialGrad φ (x,rs L ℓ)):=fun m=>by
   induction m with
   | zero=>exact fc.w0_zero p U hp
   | succ m ih =>
    exact fc.w0_congr (fc.w0_add hp ih (so (rs L m))) (ac _ fun _=>by simp[sum_range_succ]) (ac _ fun _=>by simp[sum_range_succ])
  exact fc.w0_smul ((L:ℝ)+1)⁻¹ hp (kL (L+1))
 have wL:∀ {E:Type} [f5 E] [f6 ℝ E] [CompleteSpace E] (F:f4 n × ℝ→E),Continuous F→(∀ η:ℝ,0<η→∃ δ:ℝ,0<δ∧∀ q₁ q₂,dist q₁ q₂<δ→‖F q₁ - F q₂‖<η)→
   ∀ η:ℝ,0<η→∃ qu:ℕ,∀ L ≥ qu,∀ x:f4 n,
    ‖(tb-ta)⁻¹•(∫ t in Ioo ta tb,F (x,t)) -
     ((L:ℝ)+1)⁻¹•∑ ℓ∈Finset.range (L+1),F (x,rs L ℓ)‖≤η:=by
  intro E _ _ _ F v9 hFu η kK;obtain⟨δ,gG,hd⟩:=hFu η kK;obtain⟨qu,uC⟩:=c6 ((tb-ta)/δ);refine⟨qu,fun L hL x=>?_⟩
  set h:ℝ:=(tb-ta)/((L:ℝ)+1);have hh:0<h:=by positivity
  have hhδ:h<δ:=(a9 (by positivity)).mpr
   (((a9 gG).mp uC).trans (by
    have:(qu:ℝ)<(L:ℝ)+1:=by exact_mod_cast Nat.lt_succ_of_le hL
    nlinarith))
  let pt (ℓ:ℕ):ℝ:=ta+(ℓ:ℝ)*h
  have jB:(∫ t in Ioo ta tb,F (x,t))=∑ ℓ∈Finset.range (L+1),∫ t in Ioo (pt ℓ) (pt (ℓ+1)),F (x,t):=by
   have tT:∀ m≤L+1,(∫ t in Ioo ta (pt m),F (x,t))=∑ ℓ∈Finset.range m,∫ t in Ioo (pt ℓ) (pt (ℓ+1)),F (x,t):=fun m hm=>by
    induction m with
    | zero=>simp[pt]
    | succ m ih =>
     rw[cw,← ih (Nat.le_of_succ_le hm)];have h1:ta≤pt m:=eN (aF (b3 m) hh.le);have h2:pt m≤pt (m+1):=by change ta+(m:ℝ)*h≤ta+(((m+1:ℕ):ℝ))*h;push_cast;linarith[hh]
     have nk:IntervalIntegrable (fun t=>F (x,t)) volume ta (pt (m+1)):=(v9.comp (continuous_const.prodMk aZ)).intervalIntegrable _ _
     have A9:Continuous (fun t:ℝ=>F (x,t)):=v9.comp (continuous_const.prodMk aZ)
     have EG:=(cR
      (A9.intervalIntegrable (μ:=volume) ta (pt m))
      (A9.intervalIntegrable (μ:=volume) (pt m) (pt (m+1)))).symm
     simpa only [bY h1,bY h2,bY (h1.trans h2),fH] using EG
   have D2:pt (L+1)=tb:=by dsimp[pt,h];push_cast;field_simp;ring
   simpa [D2] using tT (L+1) le_rfl
  have qp:((L:ℝ)+1)⁻¹=(tb-ta)⁻¹*h:=by dsimp[h];field_simp[iU.ne']
  have lu:(tb-ta)⁻¹•(∫ t in Ioo ta tb,F (x,t)) -
    ((L:ℝ)+1)⁻¹•∑ ℓ∈Finset.range (L+1),F (x,rs L ℓ)=
    (tb-ta)⁻¹•∑ ℓ∈Finset.range (L+1),∫ t in Ioo (pt ℓ) (pt (ℓ+1)),(F (x,t)-F (x,rs L ℓ)):=by
   rw[jB,qp,mul_smul,← dX,Finset.smul_sum,← sum_sub_distrib];congr 1;refine d9 rfl fun ℓ _=>?_
   have h1:Integrable (fun t=>F (x,t)) (volume.restrict (Ioo (pt ℓ) (pt (ℓ+1)))):=
    (v9.comp (continuous_const.prodMk aZ)).continuousOn.integrableOn_compact
     bS |>.mono_set Ioo_subset_Icc_self
   have h2:Integrable (fun _:ℝ=>F (x,rs L ℓ))
     (volume.restrict (Ioo (pt ℓ) (pt (ℓ+1)))):=
    ck _
   rw[aJ h1 h2,cm,Measure.real,aM,show pt (ℓ+1)-pt ℓ=h by dsimp[pt];push_cast;ring,ad hh.le]
  rw[lu,a4,ak (inv_nonneg.mpr iU.le)]
  have tz:∀ ℓ∈Finset.range (L+1),‖∫ t in Ioo (pt ℓ) (pt (ℓ+1)),F (x,t)-F (x,rs L ℓ)‖≤η*h:=fun ℓ _=>by
   have hiℓ:IntegrableOn (fun t=>‖F (x,t)-F (x,rs L ℓ)‖) (Ioo (pt ℓ) (pt (ℓ+1))):=
    ((((v9.comp (continuous_const.prodMk aZ)).sub
     aS).continuousOn.integrableOn_compact bS).mono_set
      Ioo_subset_Icc_self).norm
   refine(b4 _).trans
    ((d2 hiℓ (eh (by simp)) ap fun t ht=>(hd _ _ ?_).le).trans (a6 ?_))
   ·rw[eL,dist_self,d7 fC,bp]
    have:|t-rs L ℓ|≤h/2:=abs_le.mpr
     ⟨by
      dsimp[rs,pt,h] at ht ⊢;linarith[ht.1],
      by dsimp[rs,pt,h] at ht ⊢;push_cast at ht;linarith[ht.2]⟩
    linarith
   ·rw[cm,bd,cj,Measure.real,aM,show pt (ℓ+1)-pt ℓ=h by dsimp[pt];push_cast;ring,ad hh.le]
  refine(O ((norm_sum_le _ _).trans (sum_le_sum tz))
   (inv_nonneg.mpr iU.le)).trans (a6 ?_)
  rw[Finset.sum_const,Finset.card_range,nsmul_eq_mul];dsimp[h]
  push_cast;field_simp[iU.ne']
 set ψ:f4 n→ℝ:=fun x=>(tb-ta)⁻¹*∫ t in Ioo ta tb,φ (x,t)
 set i9:f4 n→f4 n:=fun x=>(tb-ta)⁻¹•∫ t in Ioo ta tb,spatialGrad φ (x,t)
 have p6:∀ {E:Type} [f5 E] (g:f4 n→E) (gs:ℕ→f4 n→E),(∀ L,MemLp (gs L) (ofReal p) (f3 U))→(∀ η>0,∃ qu,∀ L ≥ qu,∀ x,‖g x-gs L x‖≤η)→
   MemLp g (ofReal p) (f3 U)∧
    Tendsto (fun L=>eLpNorm (g-gs L) (ofReal p) (f3 U))
     atTop (nhds 0):=by
  intro E _ g gs hgs zA
  have sF:∀ η>0,∀ L,(∀ x,‖g x-gs L x‖≤η)→
    eLpNorm (g-gs L) (ofReal p) (f3 U)≤ofReal η*volume U^(1/p):=fun η kK L hL=>by
   refine(eLpNorm_mono_enorm (g:=fun _:f4 n=>η) fun x=>?_).trans ?_
   ·rw[← bv,av (l _),av kK.le]
    exact aL (hL x)
   ·by_cases hU0:volume U=0
    ·simp[Measure.restrict_eq_zero.mpr hU0,hU0,gV]
    ·rw[eLpNorm_const η (ENNReal.ofReal_ne_zero_iff.mpr gV) (by simpa using hU0)]
     simp[ad gV.le,av kK.le]
  have j5:gl g (volume.restrict U):=
   aestronglyMeasurable_of_tendsto_ae atTop (fun L=>(hgs L).aestronglyMeasurable)
    (ac _ fun x=>Metric.tendsto_atTop.mpr fun η kK =>
     (zA (η/2) (b5 kK)).imp fun L hL m hm=>by
      rw[bA,dB];exact(hL m hm x).trans_lt (d8 kK))
  obtain⟨L1,EX⟩:=zA 1 aU
  have oy:MemLp (g-gs L1) (ofReal p) (f3 U):=
   ⟨j5.sub (hgs L1).aestronglyMeasurable,bB (sF 1 aU L1 (EX L1 le_rfl))
    (b0 bt
     (aX (by positivity) hUb.measure_lt_top.ne))⟩
  refine⟨(oy.add (hgs L1)).ae_eq (ac _ fun x=>by simp),ENNReal.tendsto_atTop_zero.mpr fun ε iH=>?_⟩
  set Mv:ℝ:=(volume U).toReal^(1/p)+1
  obtain⟨η,kK,z2⟩:∃ η>0,ofReal (η*Mv)≤ε:=by
   rcases eq_or_ne ε ⊤ with rfl | mE
   ·exact⟨1,aU,le_top⟩
   ·exact⟨ε.toReal/(2*Mv),c8 (fe iH.ne' mE) (by positivity),by
     rw[show ε.toReal/(2*Mv)*Mv=ε.toReal/2 by field_simp[show Mv≠0 by positivity]]
     exact(aL (half_le_self ah)).trans
      (by rw[bo mE])⟩
  obtain⟨qu,uC⟩:=zA η kK;refine⟨qu,fun L hL=>(sF η kK L (uC L hL)).trans (bV ?_ z2)⟩
  have hvU:volume U^(1/p)=ofReal ((volume U).toReal^(1/p)):=by
   have h1:=au (x:=(volume U).toReal) ah (one_div_nonneg.mpr gV.le);rw[bo hUb.measure_lt_top.ne] at h1;exact h1
  rw[hvU,← ci kK.le];exact aL (O (by dsimp[Mv];linarith) kK.le)
 have Dc:=p6 ψ B2 (fun L=>(o4 L).1)
  (by
   simpa [ψ,B2,bd] using (wL φ it.continuous
   (fun η kK=>by simpa [bA] using C7 η kK)))
 have FK:=p6 i9 zr (fun L=>(o4 L).2.1)
  (wL (spatialGrad φ) qc (fun η kK=>by simpa [bA] using Db η kK))
 have o5:MemLp ψ 2 (f3 U):=by
  obtain⟨B,hB⟩:=hY.isCompact.exists_bound_of_continuousOn it.continuous.continuousOn
  have qx:∀ q,‖φ q‖≤max B 0:=fun q=>by
   by_cases hq:q∈tsupport φ
   ·exact(hB q hq).trans (a3 _ _)
   ·simp[image_eq_zero_of_notMem_tsupport hq]
  have _:gb (volume.restrict U):=⟨by simpa using hUb.measure_lt_top⟩
  exact cD Dc.1.aestronglyMeasurable (max B 0) (ac _ fun x=>by
   rw[Y,bU,ba (inv_nonneg.mpr iU.le)]
   refine(O ((b4 _).trans
    ((aR ((it.continuous.comp (continuous_const.prodMk aZ))
      |>.continuousOn.integrableOn_compact bS |>.mono_set Ioo_subset_Icc_self).norm
     (ck (max B 0)) fun t=>qx (x,t)).trans ?_))
    (inv_nonneg.mpr iU.le)).trans (a6 (eO iU.ne' (max B 0)))
   rw[cm,Measure.real,aM,ad iU.le,bd])
 exact⟨fc.w0_closed hp B2 zr ψ i9 o4 Dc.1 FK.1 Dc.2 FK.2,o5⟩
lemma mQ {n:ℕ} (U:Set (f4 n)) {I J:Set ℝ}
  (h:(I:Set ℝ)=ᵐ[volume] J):(U×ˢI:Set (f4 n × ℝ))=ᵐ[volume] U×ˢJ:=by
 rw[ae_eq_set] at h ⊢
 have hd:∀ A B:Set ℝ,volume (A \ B)=0→volume ((U×ˢA:Set (f4 n × ℝ)) \ U×ˢB)=0:=fun A B h0=>by
  rw[show(U×ˢA:Set (f4 n × ℝ)) \ U×ˢB=U×ˢ(A \ B) by
   ext q;exact⟨fun⟨h1,h2⟩=>⟨h1.1,h1.2,fun hb=>h2 ⟨h1.1,hb⟩⟩,fun⟨h1,h2,h3⟩=>⟨⟨h1,h2⟩,fun hb=>h3 hb.2⟩⟩,
   bF,cF,h0,cB]
 exact⟨hd I J h.1,hd J I h.2⟩
lemma jH {n:ℕ} {U:Set (f4 n)} {gw τ:ℝ} (iU:0<τ) (N:ℕ):
  (U×ˢIoo gw (gw+(N:ℝ)*τ):Set (f4 n × ℝ))=ᵐ[volume]
   ⋃ j∈Finset.range N,U×ˢIoo (gw+(j:ℝ)*τ) (gw+((j+1:ℕ):ℝ)*τ):=by
 have hI:(Ioo gw (gw+(N:ℝ)*τ):Set ℝ)=ᵐ[volume]
   ⋃ j∈Finset.range N,Ioo (gw+(j:ℝ)*τ) (gw+((j+1:ℕ):ℝ)*τ):=by
  have ii:(⋃ j∈Finset.range N,Ioo (gw+(j:ℝ)*τ) (gw+((j+1:ℕ):ℝ)*τ))⊆Ioo gw (gw+(N:ℝ)*τ):=by
   intro t ht;simp only[fS,Finset.mem_range] at ht;rcases ht with⟨j,hj,h1,h2⟩;have hj1:((j+1:ℕ):ℝ)≤N:=by exact_mod_cast hj
   exact⟨bB (by linarith[aF (b3 (α:=ℝ) j) iU.le]) h1,aE h2 (by nlinarith)⟩
  have lu:Ioo gw (gw+(N:ℝ)*τ) \
    (⋃ j∈Finset.range N,Ioo (gw+(j:ℝ)*τ) (gw+((j+1:ℕ):ℝ)*τ))⊆
    ((Finset.range (N+1)).image fun j:ℕ=>gw+(j:ℝ)*τ):=by
   intro t ⟨ht,jO⟩;set j:=Nat.floor ((t-gw)/τ);have vT:0≤(t-gw)/τ:=dx (by linarith[ht.1]) iU.le
   have AY:gw+(j:ℝ)*τ≤t:=by
    have:=(c5 iU).mp (Nat.floor_le vT);linarith
   have AZ:t<gw+((j+1:ℕ):ℝ)*τ:=by
    have:=(a9 iU).mp (e4 ((t-gw)/τ));push_cast;linarith
   have A1:j<N:=by
    by_contra pz;push Not at pz
    have:(N:ℝ)≤j:=by exact_mod_cast pz
    linarith[ht.2,aa this iU.le]
   rcases lt_or_eq_of_le AY with j1 | heq
   ·exact False.elim (jO (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr A1,j1,AZ⟩))
   ·exact Finset.mem_coe.mpr (Finset.mem_image.mpr
     ⟨j,Finset.mem_range.mpr (ep A1),heq⟩)
  have AI:volume (Ioo gw (gw+(N:ℝ)*τ) \
    ⋃ j∈Finset.range N,Ioo (gw+(j:ℝ)*τ) (gw+((j+1:ℕ):ℝ)*τ))=0 :=
   dr lu (Finite.measure_zero (Finset.finite_toSet _) volume)
  exact ae_eq_set.mpr ⟨AI,by rw[sdiff_eq_empty.mpr ii,measure_empty]⟩
 have lp:(U×ˢIoo gw (gw+(N:ℝ)*τ):Set (f4 n × ℝ))=ᵐ[volume]
   U×ˢ(⋃ j∈Finset.range N,Ioo (gw+(j:ℝ)*τ) (gw+((j+1:ℕ):ℝ)*τ)):=by
  exact mQ U hI
 refine lp.trans (EventuallyEq.of_eq (Set.ext fun q=>⟨fun⟨h1,h2⟩=>?_,fun h=>?_⟩))
 ·rcases mem_iUnion₂.mp h2 with⟨j,hj,hqj⟩;exact mem_iUnion₂.mpr ⟨j,hj,h1,hqj⟩
 ·rcases mem_iUnion₂.mp h with⟨j,hj,h1,h2⟩;exact⟨h1,mem_iUnion₂.mpr ⟨j,hj,h2⟩⟩
lemma jL {gw τ t:ℝ} (iU:0<τ) {j:ℕ}
  (ht:t∈Ioo (gw+(j:ℝ)*τ) (gw+((j+1:ℕ):ℝ)*τ)):
  Nat.floor ((t-gw)/τ)=j :=
 fy (dx (by linarith[ht.1,aF (b3 (α:=ℝ) j) iU.le])
  iU.le) |>.mpr ⟨(c5 iU).mpr (by linarith[ht.1]),(a9 iU).mpr (by push_cast at ht;linarith[ht.2])⟩
lemma jc {n:ℕ} {E:Type*} [f5 E] [f6 ℝ E]
  {U:Set (f4 n)} (jY:gp U) {gw τ:ℝ} (iU:0<τ) (N:ℕ)
  {h:f4 n × ℝ→E}
  (hi:∀ j∈Finset.range N,IntegrableOn h (U×ˢIoo (gw+(j:ℝ)*τ) (gw+((j+1:ℕ):ℝ)*τ)) volume):
  IntegrableOn h (U×ˢIoo gw (gw+(N:ℝ)*τ)) volume ∧
   (∫ q in U×ˢIoo gw (gw+(N:ℝ)*τ),h q)=
    ∑ j∈Finset.range N,∫ q in U×ˢIoo (gw+(j:ℝ)*τ) (gw+((j+1:ℕ):ℝ)*τ),h q:=by
 let S (j:ℕ):Set (f4 n × ℝ):=U×ˢIoo (gw+(j:ℝ)*τ) (gw+((j+1:ℕ):ℝ)*τ);have Cn:∀ j,gp (S j):=fun j=>jY.prod ap
 have hdj:Pairwise (onFun Disjoint S):=fun i j wS=>Set.disjoint_left.mpr fun q h1 h2=>by
  rcases fU wS with j1 | hgt
  ·have:((i+1:ℕ):ℝ)≤j:=by exact_mod_cast j1
   linarith[h1.2.2,h2.2.1,aa this iU.le]
  ·have:((j+1:ℕ):ℝ) ≤ i:=by exact_mod_cast hgt
   linarith[h2.2.2,h1.2.1,aa this iU.le]
 have j5:=jH (U:=U) (gw:=gw) iU N;have vg:IntegrableOn h (⋃ j∈Finset.range N,S j) volume:=integrableOn_finset_iUnion.mpr hi;refine⟨vg.congr_set_ae j5,(setIntegral_congr_set j5).trans ?_⟩
 exact integral_biUnion_finset (Finset.range N) (fun j _=>Cn j) (hdj.set_pairwise _) hi
lemma je {n m:ℕ} {q:ℝ} (hq:1≤q) [Fact (1≤ofReal q)]
  {S:Set (f4 n × ℝ)} (Cn:gp S) (hSb:gi S):
  gh (Lp (f4 m) (ofReal q) (volume.restrict S)):=by
 have tM:0<q:=aE aU hq;let μ:Measure (f4 n × ℝ):=volume.restrict S;have vN:gb μ:=⟨by rw[aV];exact hSb.measure_lt_top⟩
 have FH:μ.WeaklyRegular:=inferInstance;obtain⟨R,hSR⟩:=hSb.subset_closedBall (0:f4 n × ℝ);let K:Type:=↥(Metric.closedBall (0:f4 n × ℝ) R);have:CompactSpace K:=isCompact_iff_compactSpace.mp (dY _ _);obtain⟨D,hDc,hDd⟩:=TopologicalSpace.exists_countable_dense (C(K,f4 m))
 have hm:∀ d:C(K,f4 m),MemLp (fun x:f4 n × ℝ=>if hx:x∈Metric.closedBall (0:f4 n × ℝ) R then d ⟨x,hx⟩ else 0)
   (ofReal q) μ:=fun d=>by
  have Bo:ContinuousOn (fun x:f4 n × ℝ=>if hx:x∈Metric.closedBall (0:f4 n × ℝ) R then d ⟨x,hx⟩ else 0)
    (Metric.closedBall (0:f4 n × ℝ) R):=
   continuousOn_iff_continuous_domRestrict.mpr
    (d.continuous.congr fun z=>by simp[Set.domRestrict,z.2])
  obtain⟨C,hC⟩:=(dY (0:f4 n × ℝ) R).exists_bound_of_continuousOn Bo;have j5:gl (fun x:f4 n × ℝ=>if hx:x∈Metric.closedBall (0:f4 n × ℝ) R then d ⟨x,hx⟩ else 0) μ:=(Bo.aestronglyMeasurable et).mono_set hSR
  exact cD j5 C (bk Cn fun x hx=>hC x (hSR hx))
 refine⟨⟨(fun d:C(K,f4 m)=>(hm d).toLp _) '' D,hDc.image _,fun g=>?_⟩⟩
 rw[Metric.mem_closure_iff];intro ε iH
 obtain⟨f,zF,Ck⟩:=Metric.mem_closure_iff.mp
  (BoundedContinuousFunction.toLp_denseRange (f4 m) μ ℝ ae g)
  (ε/2) (b5 iH)
 obtain⟨bf,rfl⟩:=Set.mem_range.mp zF;let cS:ℝ:=(volume S).toReal^(1/q)+1;have hcS:0<cS:=by positivity
 let Fr:C(K,f4 m):=⟨fun z=>bf z.1,bf.continuous.comp continuous_subtype_val⟩
 obtain⟨d,hdD,hdf⟩:=Metric.mem_closure_iff.mp (hDd Fr) (ε/(2*cS)) (by positivity)
 refine⟨(hm d).toLp _,⟨d,hdD,rfl⟩,?_⟩
 have xa:dist ((hm d).toLp _) (BoundedContinuousFunction.toLp (ofReal q) μ ℝ bf)<ε/2:=by
  rw[bA,b9]
  have j3:eLpNorm ((hm d).toLp _ - BoundedContinuousFunction.toLp (ofReal q) μ ℝ bf)
    (ofReal q) μ≤ofReal (ε/(2*cS))*volume S^(1/q):=by
   have j5:∀ᵐ x ∂μ,
     ‖((hm d).toLp _ - BoundedContinuousFunction.toLp (ofReal q) μ ℝ bf) x‖ₑ≤‖ε/(2*cS)‖ₑ:=by
    filter_upwards[bW ((hm d).toLp _)
     (BoundedContinuousFunction.toLp (ofReal q) μ ℝ bf),(hm d).coeFn_toLp,
     BoundedContinuousFunction.coeFn_toLp (ofReal q) μ ℝ bf,
     cX Cn] with x h1 h2 h3 hxS
    rw[h1,Pi.sub_apply,h2,h3,dif_pos (hSR hxS),← bv,av (l _),av (by positivity)]
    exact aL (((ContinuousMap.norm_coe_le_norm (Fr-d)
     ⟨x,hSR hxS⟩).trans (by rw[← bA];exact hdf.le)).trans_eq'
     (by simp[Fr,norm_sub_rev]))
   refine(eLpNorm_mono_enorm_ae j5).trans (a6 ?_)
   by_cases hS0:volume S=0
   ·simp[μ,Measure.restrict_eq_zero.mpr hS0,hS0,tM]
   ·rw[eLpNorm_const _ (ENNReal.ofReal_ne_zero_iff.mpr tM) (by simpa [μ] using hS0)]
    simp[μ,ENNReal.toReal_ofReal tM.le,Real.enorm_eq_ofReal (show 0≤ε/(2*cS) by positivity),one_div]
  refine(bz (dI ae
   (aX (by positivity) hSb.measure_lt_top.ne).ne) j3).trans_lt ?_
  rw[dF,ad (by positivity),← bN]
  calc
    (ε/(2*cS))*(volume S).toReal^(1/q)<(ε/(2*cS))*cS:=cn (lt_add_one _) (by positivity)
   _=ε/2:=by field_simp[hcS.ne']
 exact(dist_triangle g (BoundedContinuousFunction.toLp (ofReal q) μ ℝ bf) ((hm d).toLp _)).trans_lt (by rw[dist_comm] at xa;linarith)
lemma lS:Measurable (Nat.floor:ℝ→ℕ):=by
 refine measurable_to_countable' fun k=>?_
 by_cases hk:k=0
 ·subst hk
  have he:(Nat.floor:ℝ→ℕ) ⁻¹' {0}=Iio (1:ℝ):=by
   ext x;simp only[eI,mem_singleton_iff,mem_Iio,Nat.floor_eq_zero]
  rw[he];exact measurableSet_Iio
 ·have hkp:0<k:=Nat.pos_of_ne_zero hk
  have he:(Nat.floor:ℝ→ℕ) ⁻¹' {k}=Ico (k:ℝ) ((k:ℝ)+1):=by
   ext x;simp only[eI,mem_singleton_iff,mem_Ico]
   constructor
   ·intro h;have hx:0≤x:=by by_contra h0;exact hk (h▸Nat.floor_of_nonpos (le_of_not_ge h0))
    exact(fy hx).mp h
   ·intro h;exact(fy ((b3 k).trans h.1)).mpr h
  rw[he];exact measurableSet_Ico
lemma pL {gw τ gX t:ℝ} (iU:0<τ) {Rm j:ℕ}
  (h1:gw+(Rm:ℝ)*τ≤gX) (h2:gX<gw+((Rm+1:ℕ):ℝ)*τ)
  (wF:gw+(j:ℝ)*τ<t) (Au:t<gw+((j+1:ℕ):ℝ)*τ):
  |(if j<Rm then ((Rm-j:ℕ):ℝ)*τ else 0)-max 0 (gX-t)|≤τ:=by
 have ht2':t<gw+(j:ℝ)*τ+τ:=by push_cast at Au;linarith
 have kb:gX<gw+(Rm:ℝ)*τ+τ:=by push_cast at h2;linarith
 split_ifs with j1
 ·rw[Nat.cast_sub j1.le]
  have hjb:t<gX:=by
   have j3:((j+1:ℕ):ℝ)≤Rm:=by exact_mod_cast j1
   have:=aa j3 iU.le;push_cast at this;linarith
  rw[d7 (by linarith),abs_le]
  constructor <;> linarith
 ·push Not at j1
  have j3:gw+(Rm:ℝ)*τ≤t:=by
   have hr:(Rm:ℝ)≤j:=by exact_mod_cast j1
   linarith[aa hr iU.le]
  rw[zero_sub,ek,ba (a3 _ _)];exact fP iU.le (by linarith)
lemma ow {Rm:ℕ} {τ:ℝ} (aj:ℕ→ℝ):
  (∑ j∈Finset.range Rm,(if j<Rm then ((Rm-j:ℕ):ℝ)*τ else 0)*aj j)=τ*∑ r∈Finset.range Rm,∑ j∈Finset.range (r+1),aj j:=by
 induction Rm with
 | zero=>simp
 | succ K ih =>
  have zD:K+1-K=1:=by omega
  rw[cw (f:=fun r=>∑ j∈Finset.range (r+1),aj j),fK,← ih,cw,eU (fx K),zD,Nat.cast_one,c7,cw,fK,← e6,dO,← sum_add_distrib]
  congr 1;refine d9 rfl fun j hj=>?_
  have Ch:j<K:=Finset.mem_range.mp hj;rw[eU (ep Ch),eU Ch,show K+1-j=(K-j)+1 by omega,Nat.cast_add,Nat.cast_one];ring
lemma l4 {n:ℕ} {U:Set (f4 n)} (jY:gp U)
  {gw gx gX τ:ℝ} (iU:0<τ) (htb:gw<gX) (jF:gX<gx)
  {N:ℕ} (m5:gw+(N:ℝ)*τ=gx)
  {ws:f4 n→ℝ→ℝ} {pair:f4 n × ℝ→ℝ} {st1:ℕ→f4 n→ℝ}
  (kZ:Integrable pair (volume.restrict (U×ˢIoo gw gx)))
  (qm:∀ r≤N,(1/2:ℝ)*(∫ x in U,(st1 r x)^2)+
   (∑ j∈Finset.range r,∫ q in U×ˢIoo (gw+(j:ℝ)*τ) (gw+((j+1:ℕ):ℝ)*τ),pair q)≤0)
  (hws2:MemLp (uncurry ws) (ofReal 2) (volume.restrict (U×ˢIoo gw gx)))
  (hst2:∀ r,MemLp (st1 r) 2 (f3 U))
  (xN:∀ r<N,∀ q∈U×ˢIoo (gw+(r:ℝ)*τ) (gw+((r+1:ℕ):ℝ)*τ),ws q.1 q.2=st1 (r+1) q.1)
  {mM:ℝ} (FH:∀ r≤N,(∫ x in U,(st1 r x)^2)≤2*mM):
  ∃ nA:ℝ→ℝ,Measurable nA∧(∀ t,0≤nA t)∧(∀ᵐ q ∂(volume.restrict (U×ˢIoo gw gx)),|nA q.2-max 0 (gX-q.2)|≤τ)∧
   (1/2:ℝ)*(∫ q in U×ˢIoo gw gX,(ws q.1 q.2)^2)+(∫ q in U×ˢIoo gw gx,nA q.2*pair q)≤τ*mM:=by
 let tN (j:ℕ):ℝ:=gw+(j:ℝ)*τ;let Qj (j:ℕ):Set (f4 n × ℝ):=U×ˢIoo (tN j) (tN (j+1));let jI (t:ℝ):ℕ:=Nat.floor ((t-gw)/τ)
 have uB:∀ j<N,Qj j⊆U×ˢIoo gw gx:=fun j hj q hq =>
  ⟨hq.1,bB (by dsimp only[tN];linarith[aF (b3 j) iU.le])
   hq.2.1,aE hq.2.2 (by
    rw[← m5];dsimp only[tN];linarith[aa ((Nat.cast_le.mpr hj:((j+1:ℕ):ℝ)≤(N:ℝ))) iU.le])⟩
 have tT:U×ˢIoo gw gx=ᵐ[volume] ⋃ j∈Finset.range N,Qj j:=by
  have h0:=jH (U:=U) (gw:=gw) iU N;rwa[m5] at h0
 let Rm:ℕ:=Nat.floor ((gX-gw)/τ)
 have pF:tN Rm≤gX:=by
  have:=(c5 iU).mp (Nat.floor_le (dx (sub_pos.mpr htb).le iU.le));dsimp only[tN];linarith
 have uA:gX<gw+((Rm+1:ℕ):ℝ)*τ:=by
  have:=(a9 iU).mp (e4 ((gX-gw)/τ));push_cast;linarith
 have pG:Rm<N:=by
  by_contra pz;push Not at pz
  dsimp only[tN] at pF;linarith[pF,m5,jF,aa (Nat.cast_le.mpr pz:(N:ℝ)≤(Rm:ℝ)) iU.le]
 let nA (t:ℝ):ℝ:=if jI t<Rm then ((Rm-jI t:ℕ):ℝ)*τ else 0
 have wu:Measurable nA :=
  (measurable_of_countable (fun k:ℕ=>if k<Rm then ((Rm-k:ℕ):ℝ)*τ else 0)).comp
   (lS.comp ((measurable_id.sub_const gw).div_const τ))
 have s8:∀ t,0≤nA t:=fun t=>by dsimp only[nA];split_ifs <;> positivity
 have xJ:∀ t,nA t≤gX-gw:=fun t=>by
  dsimp only[nA];split_ifs
  ·exact(aa (Nat.cast_le.mpr (Nat.sub_le Rm (jI t)):((Rm-jI t:ℕ):ℝ)≤(Rm:ℝ)) iU.le).trans (by linarith[pF])
  ·linarith
 have u6:∀ᵐ q ∂(volume.restrict (U×ˢIoo gw gx)),|nA q.2-max 0 (gX-q.2)|≤τ:=by
  have hu:∀ᵐ q ∂(volume.restrict (U×ˢIoo gw gx)),q∈⋃ j∈Finset.range N,Qj j:=by
   rw[ez (jY.prod ap)]
   exact ae_iff.mpr (dr (fun q hq=>by
    change ¬(q∈U×ˢIoo gw gx→_) at hq;push Not at hq;exact hq) (ae_eq_set.mp tT).1)
  filter_upwards[hu] with q hq
  simp only[fS,Finset.mem_range] at hq;rcases hq with⟨j,_,hqj⟩;dsimp only[nA];rw[show jI q.2=j from jL iU hqj.2];exact pL iU pF uA hqj.2.1 hqj.2.2
 have u5:Integrable (fun q=>nA q.2*pair q) (volume.restrict (U×ˢIoo gw gx)):=
  (kZ.norm.const_mul (gX-gw)).mono'
   ((wu.comp bZ).aestronglyMeasurable.mul kZ.aestronglyMeasurable)
   (ac _ fun q=>by
    rw[Y,bU,ba (s8 q.2)];exact aa (xJ q.2) (aN _))
 have zy:Integrable (fun q=>(ws q.1 q.2)^2) (volume.restrict (U×ˢIoo gw gx)):=
  (int_rpow cu hws2).congr (ac _ fun q=>by
   dsimp only[uncurry];rw[aK,Y,cJ])
 have nU:∀ j<N,(∫ q in Qj j,(ws q.1 q.2)^2)=τ*∫ x in U,(st1 (j+1) x)^2 :=
  fun j hj=>by
   have ol:(∫ q in Qj j,(ws q.1 q.2)^2)=∫ q in Qj j,(st1 (j+1) q.1)^2:=bn (jY.prod ap) fun q hq=>by rw[xN j hj q hq]
   have nk:Integrable (fun x=>(st1 (j+1) x)^2) (volume.restrict U):=
    ((hst2 (j+1)).integrable_norm_pow en).congr
     (ac _ fun x=>by dsimp only;rw[Y,cJ])
   rw[ol,show volume.restrict (Qj j)=(volume.restrict U).prod
    (volume.restrict (Ioo (tN j) (tN (j+1)))) from(ag U _).symm,
    bj _ (nk.comp_fst _)];dsimp only;rw[eZ,bd,Measure.real,
    aV,aM]
   have hd:tN (j+1)-tN j=τ:=by dsimp only[tN];push_cast;ring
   rw[hd,ad iU.le]
 have tp:(∫ q in U×ˢIoo gw (tN Rm),(ws q.1 q.2)^2)=τ*∑ r∈Finset.range Rm,∫ x in U,(st1 (r+1) x)^2:=by
  rw[(jc (U:=U) (gw:=gw) (h:=fun q=>(ws q.1 q.2)^2) jY iU Rm
   fun r hr=>zy.mono_measure (ar
    (uB r ((Finset.mem_range.mp hr).trans pG)) le_rfl)).2,dO]
  exact d9 rfl fun r hr=>nU r ((Finset.mem_range.mp hr).trans pG)
 have yi:(∫ q in U×ˢIoo gw gx,nA q.2*pair q)=τ*∑ r∈Finset.range Rm,∑ j∈Finset.range (r+1),∫ q in Qj j,pair q:=by
  have vn:=(jc (U:=U) (gw:=gw) (h:=fun q=>nA q.2*pair q) jY iU N
   fun j hj=>u5.mono_measure (ar (uB j (Finset.mem_range.mp hj)) le_rfl)).2
  rw[m5] at vn;rw[vn]
  have ol:∀ j∈Finset.range N,(∫ q in Qj j,nA q.2*pair q)=(if j<Rm then ((Rm-j:ℕ):ℝ)*τ else 0)*∫ q in Qj j,pair q:=fun j _=>by
   rw[← al]
   exact bn (jY.prod ap) fun q hq=>by
    dsimp only[nA];rw[show jI q.2=j from jL iU hq.2]
  rw[d9 rfl ol,
   ← Finset.sum_subset (Finset.range_mono pG.le) fun j _ hnj=>by
    rw[if_neg (by simpa [Finset.mem_range] using hnj),fh]]
  exact ow fun j=>∫ q in Qj j,pair q
 have x0:(1/2:ℝ)*(∫ q in U×ˢIoo gw (tN Rm),(ws q.1 q.2)^2)+(∫ q in U×ˢIoo gw gx,nA q.2*pair q)≤0:=by
  rw[tp,yi,← cx,cj (1/2:ℝ) τ,cx,← fK,dO,← sum_add_distrib];exact mul_nonpos_of_nonneg_of_nonpos iU.le (Finset.sum_nonpos fun r hr=>qm (r+1) (Nat.succ_le_of_lt ((Finset.mem_range.mp hr).trans pG)))
 have p8:(∫ q in U×ˢIoo gw gX,(ws q.1 q.2)^2)≤(∫ q in U×ˢIoo gw (tN Rm),(ws q.1 q.2)^2)+τ*(2*mM):=by
  have h1u:(∫ q in U×ˢIoo gw (tN (Rm+1)),(ws q.1 q.2)^2)=(∫ q in U×ˢIoo gw (tN Rm),(ws q.1 q.2)^2)+τ*∫ x in U,(st1 (Rm+1) x)^2:=by
   rw[(jc (U:=U) (gw:=gw) (h:=fun q=>(ws q.1 q.2)^2) jY iU (Rm+1)
    fun r hr=>zy.mono_measure (ar
     (uB r (aE (Finset.mem_range.mp hr) pG)) le_rfl)).2,
    cw,nU Rm pG,tp,dO]
   congr 1;exact d9 rfl fun r hr=>nU r ((Finset.mem_range.mp hr).trans pG)
  have ii:U×ˢIoo gw gX⊆U×ˢIoo gw (tN (Rm+1)):=fun q hq=>⟨hq.1,hq.2.1,hq.2.2.trans uA⟩
  have Ax:U×ˢIoo gw (tN (Rm+1))⊆U×ˢIoo gw gx:=fun q hq =>
   ⟨hq.1,hq.2.1,aE hq.2.2 (by
    rw[← m5];dsimp only[tN];linarith[aa (show((Rm+1:ℕ):ℝ)≤N by exact_mod_cast pG) iU.le])⟩
  have hmo:(∫ q in U×ˢIoo gw gX,(ws q.1 q.2)^2)≤∫ q in U×ˢIoo gw (tN (Rm+1)),(ws q.1 q.2)^2:=bJ (zy.mono_measure (ar Ax le_rfl)) (ac _ fun _=>aG _) (ac _ ii)
  exact hmo.trans (by rw[h1u];exact cl (O (FH (Rm+1) (Nat.succ_le_of_lt pG)) iU.le) _)
 exact⟨nA,wu,s8,u6,by linarith[x0,p8]⟩
lemma sW {n:ℕ} {p c1 R:ℝ} (hp:1<p) (nw:0<c1) (hR:0≤R)
  {μ:Measure (f4 n × ℝ)} {Ξ v:f4 n × ℝ→f4 n}
  (z7:MemLp Ξ (ofReal (p/(p-1))) μ) (hv:MemLp v (ofReal p) μ)
  (t9:∀ q,‖Ξ q‖≤c1*‖v q‖^(p-1)) (hvb:(∫ q,‖v q‖^p ∂μ)≤R):
  (eLpNorm Ξ (ofReal (p/(p-1))) μ).toReal≤c1*R^(1/(p/(p-1))):=by
 have gV:0<p:=zero_lt_one.trans hp;have hE:0<p/(p-1):=c8 gV (sub_pos.mpr hp)
 have hi:(∫ q,‖Ξ q‖^(p/(p-1)) ∂μ)≤c1^(p/(p-1))*R :=
  (aR (int_rpow hE z7) ((int_rpow gV hv).const_mul _) fun q =>
   (an (l _) (t9 q) hE.le).trans_eq (by
    rw[aD nw.le (o (l _) _),← af (l _),bb p (sub_pos.mpr hp).ne'])).trans
   (by rw[al];exact O hvb (by positivity))
 have nD:(eLpNorm Ξ (ofReal (p/(p-1))) μ).toReal=((eLpNorm Ξ (ofReal (p/(p-1))) μ).toReal^(p/(p-1)))^(1/(p/(p-1))):=by
  rw[← af ah,aw hE.ne',ay]
 rw[nD,h8 hE z7]
 exact(an (ao fun _=>o (l _) _) hi
  (one_div_nonneg.mpr hE.le)).trans_eq (by
   rw[aD (o nw.le _) hR,← af nw.le,aw hE.ne',ay])
lemma nN {n:ℕ} {μ:Measure (f4 n × ℝ)} [gb μ] {w:f4 n × ℝ→ℝ}
  (hw:MemLp w (ofReal 2) μ) {φ:f4 n × ℝ→ℝ} (it:ContDiff ℝ e φ)
  (hY:gj φ) {τ:ℝ} (iU:0<τ):
  Integrable (fun q=>- w q*((φ (q.1,q.2+τ) - φ q)/τ)) μ:=by
 obtain⟨B,hB⟩:=hY.isCompact.exists_bound_of_continuousOn it.continuous.continuousOn
 have qx:∀ z,|φ z|≤max B 0:=fun z =>
  if hz:z∈tsupport φ then ((Y (φ z)).symm.trans_le (hB z hz)).trans
   (a3 _ _) else by rw[ai hz,fR];exact bQ _ _
 exact((hw.integrable (by norm_num)).norm.mul_const (2*max B 0/τ)).mono'
  (hw.aestronglyMeasurable.neg.mul (((it.continuous.comp (continuous_fst.prodMk
   (continuous_snd.add aS))).sub it.continuous).div_const τ).aestronglyMeasurable)
  (ac _ fun q=>by
   rw[Y,bU,ek,← Y]
   exact O (by
    rw[eB,bg iU]
    exact b2 ((eA _ _).trans
     (by linarith[qx (q.1,q.2+τ),qx q])) iU.le) (l _))
lemma mo {n:ℕ} (fc:kt n) (hn:1≤n)
  {p gA gz:ℝ} (hp:1<p) (h1:0<gA) (il:gA≤gz)
  {U:Set (f4 n)} (hUo:IsOpen U) (hUb:gi U)
  {gw gK gX gx Cp:ℝ} (mX:gw<gK) (mD:gK<gX) (jF:gX<gx) (hCp:0<Cp)
  (mY:∀ f df,InW01p p U f df →
   eLpNorm f (ofReal p) (f3 U)≤ofReal Cp*eLpNorm df (ofReal p) (f3 U))
  {M:f4 n × ℝ→f4 n →L[ℝ] f4 n} (mj:Continuous M)
  (hMs:∀ q,gF gA gz (M q))
  {du F:f4 n→ℝ→f4 n}
  (hdu:MemLp (uncurry du) (ofReal p) (volume.restrict (U×ˢIoo gw gx)))
  (hF:MemLp (uncurry F) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gw gx)))
 :
  ∀ m:ℕ,
  let N:ℕ:=m+1;let τ:ℝ:=(gx-gw)/(N:ℝ);let c0:ℝ:=gA^(p/2);let c1:ℝ:=gz^(p/2);let p':ℝ:=p/(p-1);let μ:Measure (f4 n × ℝ):=volume.restrict (U×ˢIoo gw gx)
  let Φ:f4 n × ℝ→ℝ:=fun q =>
   ((p*(c0/4))^(-(1/p))*‖F q.1 q.2‖)^p'/p'+((p'*(c0/(4*c1^p')))^(-(1/p'))*‖du q.1 q.2‖)^p/p+‖F q.1 q.2‖*‖du q.1 q.2‖
  let mM:ℝ:=∫ q,Φ q ∂μ
  ∃ (ws:f4 n→ℝ→ℝ) (jU:f4 n→ℝ→f4 n),InLpW01p p U gw gx ws jU∧MemLp (uncurry ws) (ofReal 2) μ∧(∫ q,(ws q.1 q.2)^2 ∂μ)≤2*mM*(gx-gw)∧(∫ q,‖du q.1 q.2+jU q.1 q.2‖^p ∂μ)≤(4/c0)*mM ∧
   (∫ q,‖jU q.1 q.2‖^p ∂μ)≤(2:ℝ)^(p-1)*((4/c0)*mM+∫ q,‖du q.1 q.2‖^p ∂μ)∧
   (∫ q,‖ws q.1 q.2‖^p ∂μ)≤Cp^p*((2:ℝ)^(p-1)*((4/c0)*mM+∫ q,‖du q.1 q.2‖^p ∂μ))∧
   (∀ φ:f4 n × ℝ→ℝ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U×ˢIoo (gw-1) gx→(∀ q,gx - τ≤q.2→φ q=0)→
    ∃ jR:f4 n × ℝ→f4 n,
     (∀ᵐ q ∂μ,∃ j<N,q.2∈Ioo (gw+(j:ℝ)*τ) (gw+((j+1:ℕ):ℝ)*τ)∧
      jR q=τ⁻¹•∫ s in Ioo (gw+(j:ℝ)*τ) (gw+((j+1:ℕ):ℝ)*τ),spatialGrad φ (q.1,s))∧
     MemLp jR (ofReal p) μ ∧
     (∫ q,(- ws q.1 q.2*((φ (q.1,q.2+τ) - φ q)/τ)+
      inner ℝ (gC p (M q) (du q.1 q.2+jU q.1 q.2)-F q.1 q.2)
       (jR q)) ∂μ)=0)∧
   (∃ nA:ℝ→ℝ,Measurable nA∧(∀ t,0≤nA t)∧(∀ᵐ q ∂μ,|nA q.2-max 0 (gX-q.2)|≤τ)∧
    (1/2:ℝ)*(∫ q in U×ˢIoo gw gX,(ws q.1 q.2)^2)+
     (∫ q,nA q.2*inner ℝ (gC p (M q) (du q.1 q.2+jU q.1 q.2)-F q.1 q.2)
      (jU q.1 q.2) ∂μ)≤τ*mM):=by
 have gV:0<p:=zero_lt_one.trans hp;have h2:0<gz:=h1.trans_le il;set p':ℝ:=p/(p-1);have iI:p.HolderConjugate p':=iN hp;have rN:1<p':=by simp only[p'];rw[one_lt_div (by linarith)];linarith
 have rN:1<p':=iI.symm.lt;have rN:1<p':=iI.symm.lt;have hE:0<p':=iI.symm.pos
 have nv:p'/(p' - 1)=p:=by
  have i8:p' - 1=1/(p-1):=by simp only[p'];field_simp[show p-1≠0 by linarith];ring
  rw[i8];simp only[p'];field_simp[show p-1≠0 by linarith]
 have _:Fact (1≤ofReal p):=⟨by simpa using hp.le⟩
 have _:Fact (1≤ofReal p'):=⟨by simpa using rN.le⟩
 have _:Fact (1≤ofReal (p'/(p' - 1))):=⟨by rw[nv];simpa using hp.le⟩
 have _:Fact (1≤ofReal (2:ℝ)):=⟨by norm_num⟩
 have _:Fact (1≤ofReal ((2:ℝ)/(2-1))):=⟨by norm_num⟩
 have jY:gp U:=hUo.measurableSet;have xY:gw<gx:=(mX.trans mD).trans jF;have rj:0<gx-gw:=sub_pos.mpr xY;let Q':Set (f4 n × ℝ):=U×ˢIoo gw gx;let Qb:Set (f4 n × ℝ):=U×ˢIoo gw gX;let Q:Set (f4 n × ℝ):=U×ˢIoo gw gK;let μ:Measure (f4 n × ℝ):=volume.restrict Q'
 have ri:volume Q'<⊤:=by
  rw[bF,cF];exact b0 hUb.measure_lt_top (by simp[Real.volume_Ioo])
 have _:gb μ:=⟨by simpa [μ] using ri⟩
 set c0:ℝ:=gA^(p/2);set c1:ℝ:=gz^(p/2);have ut:0<c0:=by positivity
 have nw:0<c1:=by positivity
 let Φ:f4 n × ℝ→ℝ:=fun q =>
  ((p*(c0/4))^(-(1/p))*‖F q.1 q.2‖)^p'/p'+((p'*(c0/(4*c1^p')))^(-(1/p'))*‖du q.1 q.2‖)^p/p+‖F q.1 q.2‖*‖du q.1 q.2‖
 have tc:Integrable Φ μ:=by
  set a1:ℝ:=(p*(c0/4))^(-(1/p));set a2:ℝ:=(p'*(c0/(4*c1^p')))^(-(1/p'))
  have i1:Integrable (fun q:f4 n × ℝ=>(a1*‖F q.1 q.2‖)^p'/p') μ :=
   (((int_rpow hE hF).const_mul (a1^p')).div_const p').congr (ac _ fun q=>by
    dsimp only[uncurry];rw[aD (by positivity) (l _)])
  have i2:Integrable (fun q:f4 n × ℝ=>(a2*‖du q.1 q.2‖)^p/p) μ :=
   (((int_rpow gV hdu).const_mul (a2^p)).div_const p).congr (ac _ fun q=>by
    dsimp only[uncurry];rw[aD (by positivity) (l _)])
  exact(i1.add i2).add ((iM hp hdu.norm hF.norm).congr (ac _ fun _=>cj _ _))
 set mM:ℝ:=∫ q,Φ q ∂μ;have E9:0≤mM:=ao fun q=>by dsimp only[Φ];positivity
 let sS:={wd:(f4 n→ℝ) × (f4 n→f4 n)//
  InW01p p U wd.1 wd.2∧MemLp wd.1 2 (f3 U)}
 have kF:∀ v:f4 n × ℝ→f4 n,MemLp v (ofReal p) μ→MemLp (fun q=>gC p (M q) (v q)) (ofReal p') μ:=fun v hv=>by
  have j5:=(fc.op_cont hp h1 il mj hMs).comp_aestronglyMeasurable
   (aestronglyMeasurable_id.prodMk hv.aestronglyMeasurable)
  refine g5 hE j5 (((int_rpow gV hv).const_mul (c1^p')).mono'
   (j5.norm.aemeasurable.pow_const p').aestronglyMeasurable (ac _ fun q=>?_))
  rw[ak (o (l _) _)]
  exact(an (l _) (fc.op_struct hp h1 il (hMs q) _).2 hE.le).trans
   (a6 (by
    rw[aD nw.le (by positivity),← af (l _),
    show(p-1)*p'=p from bb p (by linarith)]))
 intro m;set N:ℕ:=m+1;have EO:0<(N:ℝ):=by positivity
 set τ:ℝ:=(gx-gw)/(N:ℝ);have iU:0<τ:=c8 rj EO;have m5:gw+(N:ℝ)*τ=gx:=by dsimp[τ];field_simp[EO.ne'];ring
 let tN (j:ℕ):ℝ:=gw+(j:ℝ)*τ;let Qj (j:ℕ):Set (f4 n × ℝ):=U×ˢIoo (tN j) (tN (j+1));have qL:∀ j,tN j<tN (j+1):=fun j=>by dsimp[tN];push_cast;linarith
 have jP:∀ j<N,Qj j⊆Q':=fun j hj q hq =>
  ⟨hq.1,bB (by dsimp only[tN];linarith[aF (b3 j) iU.le]) hq.2.1,
   aE hq.2.2 (by
    rw[← m5];dsimp[tN]
    have:((j+1:ℕ):ℝ)≤N:=by exact_mod_cast hj
    nlinarith)⟩
 let a0:sS:=⟨(0,0),fc.w0_zero p U hp,MemLp.zero⟩
 let B3 (j:ℕ) (prev:sS):sS :=
  if hj:j<N then
   have w4:=fc.rothe hn hp h1 il hUo hUb (qL j) mj hMs prev.2.2
    (hdu.mono_measure (ar (jP j hj) le_rfl))
    (hF.mono_measure (ar (jP j hj) le_rfl))
   ⟨(w4.choose,w4.choose_spec.choose),w4.choose_spec.choose_spec.1,w4.choose_spec.choose_spec.2.1⟩
  else a0
 let st:ℕ→sS:=fun j=>Nat.rec a0 B3 j
 have Gf:∀ j (hj:j<N) ψ i9,InW01p p U ψ i9→MemLp ψ 2 (f3 U)→
   (∫ x in U,((st (j+1)).1.1 x-(st j).1.1 x)*ψ x)+
    (∫ q in Qj j,inner ℝ (gC p (M q) (du q.1 q.2+(st (j+1)).1.2 q.1)-F q.1 q.2)
     (i9 q.1))=0:=fun j hj ψ i9 i8 kb=>by
  change (∫ x in U,((B3 j (st j)).1.1 x-(st j).1.1 x)*ψ x)+
   (∫ q in Qj j,inner ℝ (gC p (M q) (du q.1 q.2+(B3 j (st j)).1.2 q.1)-F q.1 q.2)
    (i9 q.1))=0
  simp only[B3,dif_pos hj]
  exact(fc.rothe hn hp h1 il hUo hUb (qL j) mj hMs (st j).2.2
   (hdu.mono_measure (ar (jP j hj) le_rfl))
   (hF.mono_measure (ar (jP j hj) le_rfl))).choose_spec.choose_spec.2.2
   ψ i9 i8 kb
 let jI (t:ℝ):ℕ:=Nat.floor ((t-gw)/τ);let ws (x:f4 n) (t:ℝ):ℝ:=(st (jI t+1)).1.1 x;let jU (x:f4 n) (t:ℝ):f4 n:=(st (jI t+1)).1.2 x
 have qq:Q'=ᵐ[volume] ⋃ j∈Finset.range N,Qj j:=by
  have zB:=jH (U:=U) (gw:=gw) iU N;rw[m5] at zB;exact zB
 have qa:∀ {E:Type} [f5 E] [f6 ℝ E] (h:f4 n × ℝ→E),(∀ j∈Finset.range N,IntegrableOn h (Qj j) volume)→Integrable h μ∧(∫ q,h q ∂μ)=∑ j∈Finset.range N,∫ q in Qj j,h q:=by
  intro E _ _ h hi;simpa only [μ,Q',Qj,tN,m5,IntegrableOn] using jc jY iU N hi
 have jE:∀ {E:Type} [f5 E] {r:ℝ},0<r→∀ (j:ℕ) (f:f4 n→E),MemLp f (ofReal r) (f3 U)→
   MemLp (fun q:f4 n × ℝ=>f q.1) (ofReal r) (volume.restrict (Qj j))∧(∫ q in Qj j,‖f q.1‖^r)=τ*∫ x in U,‖f x‖^r:=by
  intro E _ r hr j f hf;have _:gb (volume.restrict (Ioo (tN j) (tN (j+1)))):=⟨by simp[Real.volume_Ioo]⟩
  have sx:(volume.restrict (Ioo (tN j) (tN (j+1)))).real univ=τ:=by
   have Eg:tN (j+1)-tN j=τ:=by dsimp[tN];push_cast;ring
   simp[Measure.real,Real.volume_Ioo,Eg,ENNReal.toReal_ofReal iU.le]
  have qW:Integrable (fun q:f4 n × ℝ=>‖f q.1‖^r)
    ((volume.restrict U).prod (volume.restrict (Ioo (tN j) (tN (j+1))))):=
   (int_rpow hr hf).comp_fst _
  have tY:gl (fun q:f4 n × ℝ=>f q.1) (volume.restrict (Qj j)):=by
   rw[show volume.restrict (Qj j)=_ from(ag U _).symm];exact hf.aestronglyMeasurable.comp_fst
  refine⟨g5 hr tY (by rwa[ag U _] at qW),?_⟩
  rw[show volume.restrict (Qj j)=_ from(ag U _).symm,bj _ qW];simp[sx]
 have nE:∀ {E:Type} [f5 E] {r:ℝ},0<r→∀ (g:ℕ→f4 n→E),(∀ j<N,MemLp (g j) (ofReal r) (f3 U))→
   MemLp (fun q:f4 n × ℝ=>g (jI q.2) q.1) (ofReal r) μ∧(∫ q,‖g (jI q.2) q.1‖^r ∂μ)=τ*∑ j∈Finset.range N,∫ x in U,‖g j x‖^r:=by
  intro E _ r hr g hg
  have Br:gl (fun q:f4 n × ℝ=>g (jI q.2) q.1) μ:=by
   rw[show μ=volume.restrict (⋃ j∈Finset.range N,Qj j) from Measure.restrict_congr_set qq]
   have:∀ s:Finset ℕ,(∀ j∈s,j<N)→
     gl (fun q:f4 n × ℝ=>g (jI q.2) q.1)
      (volume.restrict (⋃ j∈s,Qj j)):=fun s hs=>by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert a s _ ih =>
     simp only[Finset.set_biUnion_insert];refine aestronglyMeasurable_union_iff.mpr ⟨?_,ih fun j hj=>hs j (Finset.mem_insert_of_mem hj)⟩
     exact((jE hr a (g a) (hg a (hs a (Finset.mem_insert_self a s)))).1.aestronglyMeasurable).congr
      (bk (jY.prod ap) fun q hq=>by
       simp only[jI,jL iU hq.2])
   exact this (Finset.range N) fun j hj=>Finset.mem_range.mp hj
  have wS:∀ j∈Finset.range N,IntegrableOn (fun q:f4 n × ℝ=>‖g (jI q.2) q.1‖^r) (Qj j) volume:=fun j hj =>
   (int_rpow hr (jE hr j (g j) (hg j (Finset.mem_range.mp hj))).1).congr
    (bk (jY.prod ap) fun q hq=>by
     simp only[jI,jL iU hq.2])
  obtain⟨p7,nY⟩:=qa _ wS;refine⟨g5 hr Br p7,nY.trans ?_⟩
  rw[dO];refine d9 rfl fun j hj=>?_
  rw[← (jE hr j (g j) (hg j (Finset.mem_range.mp hj))).2]
  exact bn (jY.prod ap) fun q hq=>by
   simp only[jI,jL iU hq.2]
 obtain⟨Ae,ti⟩:=nE gV (fun j=>(st (j+1)).1.1) fun j _=>(st (j+1)).2.1.1
 obtain⟨m4,sB⟩:=nE gV (fun j=>(st (j+1)).1.2)
  fun j _=>(st (j+1)).2.1.2.1
 obtain⟨rB,tj⟩:=nE cu (fun j=>(st (j+1)).1.1)
  fun j _=>by simpa using (st (j+1)).2.2
 have xM:InLpW01p p U gw gx ws jU:=by
  refine⟨Ae,m4,?_⟩
  have hI:volume (Ioo gw gx \ ⋃ j∈Finset.range N,Ioo (tN j) (tN (j+1)))=0:=by
     have lu:Ioo gw gx \ (⋃ j∈Finset.range N,Ioo (tN j) (tN (j+1)))⊆((Finset.range (N+1)).image tN):=fun t ⟨ht,DD⟩=>by
      have hdn:0≤(t-gw)/τ:=dx (by linarith[ht.1]) iU.le
      have i8:tN (jI t)≤t:=by
       have:=(c5 iU).mp (Nat.floor_le hdn);dsimp[tN];linarith
      have kb:t<tN (jI t+1):=by
       have:=(a9 iU).mp (e4 ((t-gw)/τ));dsimp[tN];push_cast;linarith
      have A1:jI t<N:=by
       by_contra pz;push Not at pz
       have:(N:ℝ)≤jI t:=by exact_mod_cast pz
       linarith[ht.2,m5,aa this iU.le]
      rcases lt_or_eq_of_le i8 with j1 | heq
      ·exact False.elim (DD (mem_iUnion₂.mpr ⟨jI t,Finset.mem_range.mpr A1,j1,kb⟩))
      ·exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨jI t,Finset.mem_range.mpr (ep A1),heq⟩)
     exact dr lu (Finite.measure_zero (Finset.finite_toSet _) volume)
  have EB:∀ᵐ t ∂(volume.restrict (Ioo gw gx)),t∈⋃ j∈Finset.range N,Ioo (tN j) (tN (j+1)):=by
   rw[ez ap]
   exact dr (fun t ht=>by
    change ¬(t∈Ioo gw gx→t∈⋃ j∈Finset.range N,Ioo (tN j) (tN (j+1))) at ht
    push Not at ht;exact ht) hI
  filter_upwards[EB] with t ht
  simp only[fS,Finset.mem_range] at ht;rcases ht with⟨j,_,htj⟩;simpa only [ws,jU,jI,jL iU htj] using (st (j+1)).2.1
 let kP (q:f4 n × ℝ):f4 n:=gC p (M q) (du q.1 q.2+jU q.1 q.2);have k8:MemLp kP (ofReal p') μ:=kF _ (hdu.add m4);have kZ:=(gO hp (k8.sub hF) m4).1
 have Ay:∀ f:f4 n→ℝ,MemLp f 2 (f3 U)→Integrable (fun x=>(f x)^2) (volume.restrict U):=fun f hf=>by
  simpa using hf.integrable_norm_pow (by norm_num:(2:ℕ)≠0)
 have qm:∀ r≤N,(1/2:ℝ)*(∫ x in U,((st r).1.1 x)^2)+(∑ j∈Finset.range r,∫ q in Qj j,inner ℝ (kP q-F q.1 q.2) (jU q.1 q.2))≤0:=by
  intro r hr
  induction r with
  | zero=>simp[st,a0]
  | succ r ih =>
   have FP:r<N:=Nat.lt_of_succ_le hr;have F1:=Gf r FP (st (r+1)).1.1 (st (r+1)).1.2 (st (r+1)).2.1 (st (r+1)).2.2;have Gn:=Ay _ (st (r+1)).2.2;have Go:=Ay _ (st r).2.2
   have hpr:Integrable (fun x=>((st (r+1)).1.1 x-(st r).1.1 x)*(st (r+1)).1.1 x)
     (volume.restrict U):=by
    exact((st (r+1)).2.2.sub (st r).2.2).integrable_mul (st (r+1)).2.2
   have pz:(1/2:ℝ)*(∫ x in U,((st (r+1)).1.1 x)^2) -
     (1/2:ℝ)*(∫ x in U,((st r).1.1 x)^2)≤
     ∫ x in U,((st (r+1)).1.1 x-(st r).1.1 x)*(st (r+1)).1.1 x:=by
    rw[← al,← al,← aJ (Gn.const_mul _) (Go.const_mul _)]
    exact aR ((Gn.const_mul _).sub (Go.const_mul _)) hpr fun x=>by
     dsimp only;nlinarith[aG ((st (r+1)).1.1 x-(st r).1.1 x)]
   have Du:(∫ q in Qj r,inner ℝ (kP q-F q.1 q.2) (jU q.1 q.2))=
     ∫ q in Qj r,inner ℝ (gC p (M q) (du q.1 q.2+(st (r+1)).1.2 q.1)-F q.1 q.2)
      ((st (r+1)).1.2 q.1):=
    bn (jY.prod ap) fun q hq=>by
     simp only[kP,jU,jI,jL iU hq.2]
   rw[cw,Du];linarith[ih (Nat.le_of_lt FP)]
 have rY:∀ q,(c0/4)*‖du q.1 q.2+jU q.1 q.2‖^p - Φ q ≤ inner ℝ (kP q-F q.1 q.2) (jU q.1 q.2):=fun q =>
  l0 hp ut _ _ _ _ (fc.op_struct hp h1 il (hMs q) _).1
   (fc.op_struct hp h1 il (hMs q) _).2 nw
 have tk:∀ r≤N,(∫ x in U,((st r).1.1 x)^2)≤2*mM:=fun r hr=>by
  have i8:(∑ j∈Finset.range r,∫ q in Qj j,(- Φ q))≤∑ j∈Finset.range r,∫ q in Qj j,inner ℝ (kP q-F q.1 q.2) (jU q.1 q.2):=
   sum_le_sum fun j hj=>aR
    (tc.neg.mono_measure (ar (jP j (aE
     (Finset.mem_range.mp hj) hr)) le_rfl))
    (kZ.mono_measure (ar (jP j (aE
     (Finset.mem_range.mp hj) hr)) le_rfl))
    fun q=>by
     have ku:0≤(c0/4)*‖du q.1 q.2+jU q.1 q.2‖^p:=aF (by positivity) (o (l _) p)
     linarith[rY q,ku]
  have kb:(∑ j∈Finset.range r,∫ q in Qj j,Φ q)≤mM:=by
   have hCe:mM=∑ j∈Finset.range N,∫ q in Qj j,Φ q :=
    (qa Φ fun j hj=>tc.mono_measure (ar
     (jP j (Finset.mem_range.mp hj)) le_rfl)).2
   rw[hCe];exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) fun j _ _=>ao fun q=>by dsimp only[Φ];positivity
  simp_rw[eJ,Finset.sum_neg_distrib] at i8
  linarith[qm r hr]
 have ts:(∫ q,(ws q.1 q.2)^2 ∂μ)≤2*mM*(gx-gw):=by
  have he:(∫ q,(ws q.1 q.2)^2 ∂μ)=τ*∑ j∈Finset.range N,∫ x in U,((st (j+1)).1.1 x)^2:=by simpa [aK] using tj
  rw[he];refine(O (sum_le_sum fun j hj=>tk (j+1) (Finset.mem_range.mp hj)) iU.le).trans (a6 ?_)
  rw[Finset.sum_const,Finset.card_range,nsmul_eq_mul];dsimp[τ];field_simp[EO.ne']
 have mB:(∫ q,‖du q.1 q.2+jU q.1 q.2‖^p ∂μ)≤(4/c0)*mM:=by
  have hN:=qm N le_rfl;have hpe:=(qa (fun q=>inner ℝ (kP q-F q.1 q.2) (jU q.1 q.2)) fun j hj=>kZ.mono_measure (ar (jP j (Finset.mem_range.mp hj)) le_rfl)).2
  rw[← hpe] at hN;have tt:=int_rpow gV (hdu.add m4)
  have vB:=(aJ (tt.const_mul (c0/4)) tc).symm.trans_le
   (aR ((tt.const_mul (c0/4)).sub tc) kZ rY)
  rw[al] at vB;have ku:0≤∫ x in U,((st N).1.1 x)^2:=ao fun _=>aG _
  have i8:(c0/4)*(∫ q,‖du q.1 q.2+jU q.1 q.2‖^p ∂μ)≤mM:=by
   have yp:(c0/4)*(∫ q,‖du q.1 q.2+jU q.1 q.2‖^p ∂μ)-mM≤∫ q,inner ℝ (kP q-F q.1 q.2) (jU q.1 q.2) ∂μ:=vB;have hN0:(1/2)*(∫ x in U,((st N).1.1 x)^2)+(∫ q,inner ℝ (kP q-F q.1 q.2) (jU q.1 q.2) ∂μ)≤0:=hN;linarith[yp,hN0,ku]
  have kb:=O i8 (show 0≤4/c0 by positivity)
  rwa[← cx,show 4/c0*(c0/4)=1 by field_simp[ut.ne'],c7] at kb
 have rc:(∫ q,‖jU q.1 q.2‖^p ∂μ)≤(2:ℝ)^(p-1)*((4/c0)*mM+∫ q,‖du q.1 q.2‖^p ∂μ):=by
  have tt:=int_rpow gV (hdu.add m4);have vg:=int_rpow gV hdu;refine(aR (int_rpow gV m4) ((tt.add vg).const_mul ((2:ℝ)^(p-1))) fun q=>?_).trans ?_
  ·refine(an (l _)
    (show ‖jU q.1 q.2‖≤‖du q.1 q.2+jU q.1 q.2‖+‖du q.1 q.2‖ by
     simpa using bT (du q.1 q.2+jU q.1 q.2) (du q.1 q.2)) gV.le).trans
    (add_rpow_le hp.le (l _) (l _))
  ·have heq0:(∫ q,(2:ℝ)^(p-1)*(‖du q.1 q.2+jU q.1 q.2‖^p+‖du q.1 q.2‖^p) ∂μ)=(2:ℝ)^(p-1)*((∫ q,‖du q.1 q.2+jU q.1 q.2‖^p ∂μ)+∫ q,‖du q.1 q.2‖^p ∂μ):=by
    have C5:Integrable (fun q=>‖du q.1 q.2+jU q.1 q.2‖^p) μ:=tt
    have C9:Integrable (fun q=>‖du q.1 q.2‖^p) μ:=vg
    rw[al,aP C5 C9]
   exact heq0.trans_le (O (d1 mB _) (by positivity))
 have tq:(∫ q,‖ws q.1 q.2‖^p ∂μ)≤Cp^p*((2:ℝ)^(p-1)*((4/c0)*mM+∫ q,‖du q.1 q.2‖^p ∂μ)):=by
  have nX:∀ j<N,(∫ x in U,‖(st (j+1)).1.1 x‖^p)≤Cp^p*∫ x in U,‖(st (j+1)).1.2 x‖^p:=fun j _=>by
   have hpj:=mY _ _ (st (j+1)).2.1
   have mN:=bz (dI ae
    (st (j+1)).2.1.2.1.eLpNorm_lt_top.ne) hpj
   rw[dF,ad hCp.le] at mN;have hr:=an ah mN gV.le;rwa[aD hCp.le ah,h8 gV (st (j+1)).2.1.1,h8 gV (st (j+1)).2.1.2.1] at hr
  calc
    (∫ q,‖ws q.1 q.2‖^p ∂μ)≤τ*∑ j∈Finset.range N,Cp^p*∫ x in U,‖(st (j+1)).1.2 x‖^p:=by
     rw[ti];exact O
      (sum_le_sum fun j hj=>nX j (Finset.mem_range.mp hj)) iU.le
   _=Cp^p*∫ q,‖jU q.1 q.2‖^p ∂μ:=by
     rw[sB,← dO];ring
   _≤_:=O rc (by positivity)
 have Bf:∀ φ:f4 n × ℝ→ℝ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U×ˢIoo (gw-1) gx→(∀ q,gx - τ≤q.2→φ q=0)→
   ∃ jR:f4 n × ℝ→f4 n,
    (∀ᵐ q ∂μ,∃ j<N,q.2∈Ioo (tN j) (tN (j+1))∧jR q=τ⁻¹•∫ s in Ioo (tN j) (tN (j+1)),spatialGrad φ (q.1,s))∧
    MemLp jR (ofReal p) μ ∧
    (∫ q,(- ws q.1 q.2*((φ (q.1,q.2+τ) - φ q)/τ)+
     inner ℝ (gC p (M q) (du q.1 q.2+jU q.1 q.2)-F q.1 q.2)
      (jR q)) ∂μ)=0:=by
  intro φ it hY jA o8;let lO (j:ℕ) (x:f4 n):ℝ:=τ⁻¹*∫ s in Ioo (tN j) (tN (j+1)),φ (x,s);let rr (j:ℕ) (x:f4 n):f4 n:=τ⁻¹•∫ s in Ioo (tN j) (tN (j+1)),spatialGrad φ (x,s)
  have qC:∀ j,InW01p p U (lO j) (rr j)∧MemLp (lO j) 2 (f3 U):=fun j=>by
   have sx:tN (j+1)-tN j=τ:=by dsimp[tN];push_cast;ring
   simpa only [lO,rr,sx] using ns fc hp hUb (qL j) it hY jA
  let jR (q:f4 n × ℝ):f4 n:=rr (jI q.2) q.1;obtain⟨k0,_⟩:=nE gV rr fun j _=>(qC j).1.2.1
  have pX:∀ x,lO m x=0:=fun x=>by
   simp only[lO,mul_eq_zero];right
   refine dC fun s hs=>o8 (x,s) ?_
   have:tN m=gx - τ:=by
    rw[← m5];dsimp[tN,N];push_cast;ring
   linarith[hs.1]
  have At:(∑ j∈Finset.range N,∫ x in U,((st (j+1)).1.1 x-(st j).1.1 x)*lO j x)=∫ q,(- ws q.1 q.2*((φ (q.1,q.2+τ) - φ q)/τ)) ∂μ:=by
   have h1:∀ j,(∫ x in U,((st (j+1)).1.1 x-(st j).1.1 x)*lO j x)=(∫ x in U,(st (j+1)).1.1 x*lO j x) - ∫ x in U,(st j).1.1 x*lO j x:=fun j=>by
    simp_rw[sub_mul]
    exact aJ ((st (j+1)).2.2.integrable_mul (qC j).2)
     ((st j).2.2.integrable_mul (qC j).2)
   have Do:(∑ j∈Finset.range (m+1),((∫ x in U,(st (j+1)).1.1 x*lO j x) - ∫ x in U,(st j).1.1 x*lO j x))=
     ∑ j∈Finset.range m,∫ x in U,(st (j+1)).1.1 x*(lO j x-lO (j+1) x):=by
    have h0:(∫ x in U,(st 0).1.1 x*lO 0 x)=0:=by simp[st,a0]
    have AR:(∫ x in U,(st (m+1)).1.1 x*lO m x)=0:=by simp[pX]
    have hsh:∀ k:ℕ,(∑ j∈Finset.range (k+1),((∫ x in U,(st (j+1)).1.1 x*lO j x) - ∫ x in U,(st j).1.1 x*lO j x))=(∫ x in U,(st (k+1)).1.1 x*lO k x)-(∫ x in U,(st 0).1.1 x*lO 0 x)+
      ∑ j∈Finset.range k,
       ((∫ x in U,(st (j+1)).1.1 x*lO j x) -
        ∫ x in U,(st (j+1)).1.1 x*lO (j+1) x):=fun k=>by
     induction k with
     | zero=>simp
     | succ k ih=>rw[cw,ih,cw];ring
    rw[hsh m,h0,AR,dl,eV];refine d9 rfl fun j _=>?_
    simp_rw[mul_sub]
    exact(aJ ((st (j+1)).2.2.integrable_mul (qC j).2)
     ((st (j+1)).2.2.integrable_mul (qC (j+1)).2)).symm
   have rJ:∀ j<N,(∫ q in Qj j,(- ws q.1 q.2*((φ (q.1,q.2+τ) - φ q)/τ)))=∫ x in U,(st (j+1)).1.1 x*(lO j x-lO (j+1) x):=fun j hj=>by
    obtain⟨B,hB⟩:=hY.isCompact.exists_bound_of_continuousOn it.continuous.continuousOn
    have qx:∀ q,|φ q|≤max B 0:=fun q=>by
     by_cases hq:q∈tsupport φ
     ·exact(show |φ q|≤B by simpa only [Y] using hB q hq).trans (a3 _ _)
     ·simp[image_eq_zero_of_notMem_tsupport hq]
    let dq (q:f4 n × ℝ):ℝ:=(φ (q.1,q.2+τ) - φ q)/τ
    have yR:Continuous dq :=
     ((it.continuous.comp (continuous_fst.prodMk (continuous_snd.add aS))).sub
      it.continuous).div_const τ
    have pr:Integrable (fun q:f4 n × ℝ=>- (st (j+1)).1.1 q.1*dq q)
      ((volume.restrict U).prod (volume.restrict (Ioo (tN j) (tN (j+1))))):=by
     have _:gb (volume.restrict U):=⟨by simpa using hUb.measure_lt_top⟩
     have _:gb (volume.restrict (Ioo (tN j) (tN (j+1)))):=⟨by simp[Real.volume_Ioo]⟩
     have zy:Integrable (fun q:f4 n × ℝ=>(st (j+1)).1.1 q.1)
       ((volume.restrict U).prod (volume.restrict (Ioo (tN j) (tN (j+1))))):=
      ((st (j+1)).2.2.integrable b6).comp_fst _
     exact(zy.norm.mul_const (2*max B 0/τ)).mono'
      (zy.aestronglyMeasurable.neg.mul yR.aestronglyMeasurable)
      (ac _ fun q=>by
       rw[Y,bU,ek,← Y];refine O ?_ (l _)
       dsimp only[dq];rw[eB,bg iU]
       exact b2
        ((eA _ _).trans (by linarith[qx (q.1,q.2+τ),qx q])) iU.le)
    have ol:(∫ q in Qj j,(- ws q.1 q.2*dq q))=∫ q in Qj j,(- (st (j+1)).1.1 q.1*dq q):=
     bn (jY.prod ap) fun q hq=>by
      simp only[ws,jI,jL iU hq.2]
    rw[ol,show volume.restrict (Qj j)=_ from(ag U _).symm,cM _ pr];refine aq (ac _ fun x=>?_)
    have F3:(∫ s in Ioo (tN j) (tN (j+1)),(-(st (j+1)).1.1 x)*((φ (x,s+τ) - φ (x,s))/τ))=(-(st (j+1)).1.1 x)*∫ s in Ioo (tN j) (tN (j+1)),(φ (x,s+τ) - φ (x,s))/τ:=al _ _;have qP:(st (j+1)).1.1 x*(lO j x-lO (j+1) x)=(-(st (j+1)).1.1 x)*(lO (j+1) x-lO j x):=by ring
    refine F3.trans ((congrArg (fun v=>(-(st (j+1)).1.1 x)*v) ?_).trans qP.symm)
    have rR:Integrable (fun s=>φ (x,s+τ))
      (volume.restrict (Ioo (tN j) (tN (j+1)))):=
     (it.continuous.comp (continuous_const.prodMk (continuous_id.add aS)))
      |>.continuousOn.integrableOn_compact bS |>.mono_set Ioo_subset_Icc_self
    have sQ:Integrable (fun s=>φ (x,s))
      (volume.restrict (Ioo (tN j) (tN (j+1)))):=
     (it.continuous.comp (continuous_const.prodMk aZ))
      |>.continuousOn.integrableOn_compact bS |>.mono_set Ioo_subset_Icc_self
    have yc:(∫ s in Ioo (tN j) (tN (j+1)),φ (x,s+τ))=∫ s in Ioo (tN (j+1)) (tN (j+2)),φ (x,s):=by
     have:=integral_add_right_eq_self (μ:=volume)
      (fun s=>(Ioo (tN (j+1)) (tN (j+2))).indicator (fun u=>φ (x,u)) s) τ
     rw[aI ap] at this;rw[← this,← aI ap];congr 1;ext s
     have A2:s+τ∈Ioo (tN (j+1)) (tN (j+2))↔s∈Ioo (tN j) (tN (j+1)):=by
      simp only[mem_Ioo,tN];push_cast;constructor <;> intro⟨a,b⟩ <;>
       exact⟨by linarith,by linarith⟩
     by_cases hs:s∈Ioo (tN j) (tN (j+1)) <;> simp[hs,A2.mpr,A2]
    rw[integral_div,aJ rR sQ,yc];dsimp only[lO];ring
   have vD:(∫ x in U,(st (m+1)).1.1 x*(lO m x-lO (m+1) x))=0:=by
    have zV:∀ x,lO (m+1) x=0:=fun x=>by
     simp only[lO,mul_eq_zero];right
     refine dC fun s hs=>o8 (x,s) ?_
     have:tN (m+1)=gx:=m5;linarith[hs.1]
    simp[pX,zV]
   obtain⟨_,xZ⟩:=qa (fun q=>- ws q.1 q.2*((φ (q.1,q.2+τ) - φ q)/τ))
    fun j hj=>by
     obtain⟨B,hB⟩:=hY.isCompact.exists_bound_of_continuousOn
      it.continuous.continuousOn
     have qx:∀ q,|φ q|≤max B 0:=fun q =>
      if hq:q∈tsupport φ then (show |φ q|≤B by simpa only [Y] using hB q hq).trans
       (a3 _ _) else by simp[image_eq_zero_of_notMem_tsupport hq]
     have oD:=rB.mono_measure (ar
      (jP j (Finset.mem_range.mp hj)) le_rfl)
     have _:gb (volume.restrict (Qj j)):=⟨by rw[aV];exact bB (measure_mono (jP j (Finset.mem_range.mp hj))) ri⟩
     have yR:Continuous (fun q:f4 n × ℝ=>(φ (q.1,q.2+τ) - φ q)/τ):=
      ((it.continuous.comp (continuous_fst.prodMk
       (continuous_snd.add aS))).sub it.continuous).div_const τ
     exact((oD.integrable (by norm_num)).norm.mul_const (2*max B 0/τ)).mono'
      (oD.aestronglyMeasurable.neg.mul yR.aestronglyMeasurable)
      (ac _ fun q=>by
       rw[Y,bU,ek,← Y];refine O ?_ (l _)
       rw[eB,bg iU]
       exact b2 ((eA _ _).trans
        (by linarith[qx (q.1,q.2+τ),qx q])) iU.le)
   simp_rw[h1];rw[Do,xZ];change _=∑ j∈Finset.range (m+1),_;rw[cw,rJ m (fx m),vD,cv];exact d9 rfl fun j hj=>(rJ j (ep (Finset.mem_range.mp hj))).symm
  have x4:(∑ j∈Finset.range N,∫ q in Qj j,
    inner ℝ (gC p (M q) (du q.1 q.2+(st (j+1)).1.2 q.1)-F q.1 q.2)
     (rr j q.1))=∫ q,inner ℝ (kP q-F q.1 q.2) (jR q) ∂μ:=by
   have pr:=(gO hp (k8.sub hF) k0).1
   have Dx:(∫ q,inner ℝ (kP q-F q.1 q.2) (jR q) ∂μ)=∑ j∈Finset.range N,∫ q in Qj j,inner ℝ (kP q-F q.1 q.2) (jR q):=
    (qa (fun q=>inner ℝ (kP q-F q.1 q.2) (jR q)) fun j hj=>pr.mono_measure
     (ar (jP j (Finset.mem_range.mp hj)) le_rfl)).2
   exact(Dx.trans (d9 rfl fun j _ =>
    bn (jY.prod ap) fun q hq=>by
     simp only[kP,jU,jR,jI,jL iU hq.2])).symm
  have As:(∫ q,(- ws q.1 q.2*((φ (q.1,q.2+τ) - φ q)/τ)) ∂μ)+(∫ q,inner ℝ (kP q-F q.1 q.2) (jR q) ∂μ)=0:=by
   rw[← At,← x4,← sum_add_distrib];exact Finset.sum_eq_zero fun j hj=>Gf j (Finset.mem_range.mp hj) (lO j) (rr j) (qC j).1 (qC j).2
  clear mY ts mB rc tq;have Dg:Integrable (fun q=>- ws q.1 q.2*((φ (q.1,q.2+τ) - φ q)/τ)) μ:=nN rB it hY iU
  have v0:∀ᵐ q ∂μ,∃ j<N,q.2∈Ioo (tN j) (tN (j+1))∧jR q=rr j q.1:=by
   have hu:∀ᵐ q ∂μ,q∈⋃ j∈Finset.range N,Qj j:=by
    rw[ez (jY.prod ap)]
    exact mem_ae_iff.mpr (dr (fun q hq =>
     show q∈Q'∧q∉⋃ j∈Finset.range N,Qj j from
      ⟨by by_contra h;exact hq fun h'=>False.elim (h h'),fun h=>hq fun _=>h⟩)
     (ae_eq_set.mp qq).1)
   filter_upwards[hu] with q hq
   simp only[fS,Finset.mem_range] at hq;rcases hq with⟨j,hj,hqj⟩;exact⟨j,hj,hqj.2,by simp only[jR,jI,jL iU hqj.2]⟩
  exact⟨jR,v0,k0,(aP Dg (gO hp (k8.sub hF) k0).1).trans As⟩
 have tU:=l4 (ws:=ws) jY iU (mX.trans mD) jF m5 kZ qm
  rB (fun r=>(st r).2.2) (fun r _ q hq=>by dsimp only[ws,jI];rw[jL iU hq.2])
  tk
 exact⟨ws,jU,xM,rB,ts,mB,rc,tq,Bf,tU⟩
lemma oB {α:Type*} [f8 α] {μ:Measure α} {u v:α→ℝ}
  (hu:MemLp u (ofReal 2) μ) (hv:MemLp v 2 μ):
  (1/2:ℝ)*(∫ q,(v q)^2 ∂μ)+(∫ q,(u q-v q)*v q ∂μ)≤(1/2:ℝ)*(∫ q,(u q)^2 ∂μ):=by
 have hu':MemLp u 2 μ:=by simpa using hu
 have hv':MemLp v (ofReal 2) μ:=by simpa using hv
 have s1:Integrable (fun q=>(u q)^2) μ :=
  (int_rpow cu hu).congr (ac _ fun q=>by
   dsimp only;rw[Y,aK,cJ])
 have s0:Integrable (fun q=>(v q)^2) μ :=
  (int_rpow cu hv').congr (ac _ fun q=>by
   dsimp only;rw[Y,aK,cJ])
 have sp:Integrable (fun q=>(u q-v q)*v q) μ:=(hu'.sub hv).integrable_mul hv
 rw[← al,← al,← aP (s0.const_mul _) sp]
 exact aR ((s0.const_mul _).add sp) (s1.const_mul _) fun q=>by
  dsimp only;nlinarith[aG (u q-v q)]
lemma jS {n:ℕ} {p:ℝ} (hp:1<p) {μ:Measure (f4 n × ℝ)}
  {α:ℝ→ℝ} (oC:Measurable α) {B:ℝ} (sg:∀ᵐ q ∂μ,|α q.2|≤B)
  {u v:f4 n × ℝ→f4 n} (hu:MemLp u (ofReal (p/(p-1))) μ)
  (hv:MemLp v (ofReal p) μ):
  Integrable (fun q=>α q.2*inner ℝ (u q) (v q)) μ :=
 ((gO hp hu hv).1.norm.const_mul B).mono'
  ((oC.comp bZ).aestronglyMeasurable.mul
   (gO hp hu hv).1.aestronglyMeasurable)
  (sg.mono fun q hq=>by
   rw[Y,bU];exact aa hq (aN _))
lemma kH {n:ℕ} {p:ℝ} (hp:1<p) {μ:Measure (f4 n × ℝ)}
  {α:ℝ→ℝ} (oC:Measurable α) {B:ℝ} (sg:∀ᵐ q ∂μ,|α q.2|≤B)
  {Ξ F Ψ d V:f4 n × ℝ→f4 n}
  (z7:MemLp Ξ (ofReal (p/(p-1))) μ)
  (hF:MemLp F (ofReal (p/(p-1))) μ)
  (wv:MemLp Ψ (ofReal (p/(p-1))) μ)
  (hd:MemLp d (ofReal p) μ) (hV:MemLp V (ofReal p) μ):
  (∫ q,α q.2*inner ℝ (Ξ q - Ψ q) (d q-V q) ∂μ)=
   (∫ q,α q.2*inner ℝ (Ξ q-F q) (d q) ∂μ)+(∫ q,α q.2*inner ℝ (d q) (F q - Ψ q) ∂μ) -
    ((∫ q,α q.2*inner ℝ (Ξ q) (V q) ∂μ) -
     (∫ q,α q.2*inner ℝ (Ψ q) (V q) ∂μ)):=by
 have iA:=jS hp oC sg (z7.sub hF) hd
 have iB:Integrable (fun q=>α q.2*inner ℝ (d q) (F q - Ψ q)) μ :=
  (jS hp oC sg (hF.sub wv) hd).congr
   (ac _ fun q=>by dsimp only[Pi.sub_apply];rw[bH])
 have iC:=jS hp oC sg z7 hV;have iD:=jS hp oC sg wv hV
 refine(aq (ac _ fun q=>show
  α q.2*inner ℝ (Ξ q - Ψ q) (d q-V q)=
   ((α q.2*inner ℝ ((Ξ - F) q) (d q)+α q.2*inner ℝ (d q) (F q - Ψ q)) -
    (α q.2*inner ℝ (Ξ q) (V q) - α q.2*inner ℝ (Ψ q) (V q))) by
   dsimp only[Pi.sub_apply];rw[bH (F q - Ψ q)];simp only[bC,cV];ring)).trans ?_
 exact(aJ (iA.add iB) (iC.sub iD)).trans
  (congr_arg₂ (· - ·) (aP iA iB) (aJ iC iD))
lemma oA {n:ℕ} {p:ℝ} (hp:1<p) {U:Set (f4 n)} (jY:gp U)
  {gw gX gx:ℝ} (rj:0<gx-gw) (jF:gX<gx) {D:f4 n × ℝ→f4 n}
  (hDm:MemLp D (ofReal (p/(p-1))) (volume.restrict (U×ˢIoo gw gx)))
  (tZ:∀ Z:f4 n × ℝ→f4 n,MemLp Z (ofReal p) (volume.restrict (U×ˢIoo gw gx))→0≤∫ q in U×ˢIoo gw gx,max 0 (gX-q.2)*inner ℝ (D q) (Z q)):
  ∀ᵐ q ∂(volume.restrict (U×ˢIoo gw gX)),D q=0:=by
 have gV:0<p:=zero_lt_one.trans hp;set p':ℝ:=p/(p-1);have iI:p.HolderConjugate p':=iN hp;have rN:1<p':=iI.symm.lt;have hE:0<p':=iI.symm.pos
 have nv:p'/(p' - 1)=p:=by
  dsimp only[p'];field_simp[show p-1≠0 by linarith];ring
 set Q':Set (f4 n × ℝ):=U×ˢIoo gw gx;set Qb:Set (f4 n × ℝ):=U×ˢIoo gw gX;set μ:Measure (f4 n × ℝ):=volume.restrict Q';have jN:Qb⊆Q':=fun q hq=>⟨hq.1,hq.2.1,hq.2.2.trans jF⟩
 let ki (t:ℝ):ℝ:=max 0 (gX-t);have lY:Continuous ki:=continuous_const.max (continuous_const.sub aZ);have ng:∀ q∈Q',ki q.2≤gx-gw:=fun q hq=>fP rj.le (by linarith[hq.2.1,jF])
 have ng:∀ q∈Q',ki q.2≤gx-gw:=fun q hq=>fP rj.le (by linarith[hq.2.1,jF])
 let Z (q:f4 n × ℝ):f4 n:=- (‖D q‖^(p' - 2)•D q)
 have xd:∀ q,‖Z q‖^p=‖D q‖^p'∧inner ℝ (D q) (Z q)=- ‖D q‖^p':=fun q=>by
  by_cases h0:D q=0
  ·simp[Z,h0,Real.zero_rpow gV.ne',Real.zero_rpow hE.ne']
  ·have hn:0<‖D q‖:=norm_pos_iff.mpr h0
   have i8:‖Z q‖=‖D q‖^(p' - 1):=by
    rw[norm_neg,a4,ak (o hn.le _),← bc hn.ne',show p' - 2+1=p' - 1 by ring]
   refine⟨by
    rw[i8,← af hn.le,
    show(p' - 1)*p=p' by rw[← nv];field_simp[show p' - 1≠0 by linarith]],?_⟩
   simp only[Z,inner_neg_right,aB,aT,neg_inj];rw[← cE ‖D q‖ 2,← bP hn];congr 1;push_cast;ring
 have hZm:MemLp Z (ofReal p) μ:=by
  have j5:gl Z μ :=
   ((hDm.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable.smul
    hDm.aestronglyMeasurable).neg
  exact g5 gV j5 ((int_rpow hE hDm).congr (ac _ fun q=>(xd q).1.symm))
 have DM:(∫ q in Qb,(gX-q.2)*‖D q‖^p')≤0:=by
  have h0:=tZ Z hZm
  have i8:(∫ q,ki q.2*inner ℝ (D q) (Z q) ∂μ)=- ∫ q,ki q.2*‖D q‖^p' ∂μ:=by
   rw[← eJ];exact aq (ac _ fun q=>by
    dsimp only;rw[(xd q).2];ring)
  have kb:(∫ q in Qb,(gX-q.2)*‖D q‖^p')≤∫ q,ki q.2*‖D q‖^p' ∂μ:=by
   have hi:Integrable (fun q=>ki q.2*‖D q‖^p') μ :=
    ((int_rpow hE hDm).const_mul (gx-gw)).mono'
     ((lY.comp bh).aestronglyMeasurable.mul
      (int_rpow hE hDm).aestronglyMeasurable)
     (bk (jY.prod ap) fun q hq=>by
      rw[ak (aF (a3 _ _) (by positivity))]
      exact aa (ng q hq) (by positivity))
   have jN:Qb⊆Q':=dt fun t ht=>⟨ht.1,ht.2.trans jF⟩
   refine(a6 (bn (jY.prod ap) fun q hq=>by
    dsimp[ki];rw[d7 (sub_pos.mpr hq.2.2).le])).trans
    (de (s:=Qb) hi (ac _ fun q=>aF (a3 _ _) (by positivity)) |> fun _ =>
     bJ hi (ac _ fun _=>aF (a3 _ _) (by positivity)) (Eventually.of_forall jN))
  linarith
 have jN:Qb⊆Q':=dt fun t ht=>⟨ht.1,ht.2.trans jF⟩
 have Ex:Integrable (fun q=>(gX-q.2)*‖D q‖^p') (volume.restrict Qb):=
  (((int_rpow hE hDm).mono_measure (ar jN le_rfl)).const_mul
   (gX-gw)).mono'
   ((continuous_const.sub bh).aestronglyMeasurable.mul
    (int_rpow hE (hDm.mono_measure (ar jN le_rfl))).aestronglyMeasurable)
   (bk (jY.prod ap) fun q hq=>by
    rw[ak (aF (sub_pos.mpr hq.2.2).le (by positivity))]
    exact aa (by linarith[hq.2.1]) (by positivity))
 have ku:∀ᵐ q ∂(f3 Qb),0≤(gX-q.2)*‖D q‖^p' :=
  bk (jY.prod ap) fun q hq=>aF (sub_pos.mpr hq.2.2).le (by positivity)
 have Fo:(∫ q in Qb,(gX-q.2)*‖D q‖^p')=0:=eX DM (eT ku);filter_upwards[(integral_eq_zero_iff_of_nonneg_ae ku Ex).mp Fo,cX (jY.prod ap)] with q hq zC
 have Cc:‖D q‖^p'=0:=(mul_eq_zero.mp hq).resolve_left (sub_pos.mpr zC.2.2).ne'
 exact norm_eq_zero.mp (by
  by_contra mE;exact(be (norm_pos_iff.mpr mE) p').ne' (by simpa only [norm_norm] using Cc))
lemma ld {n:ℕ} {p:ℝ} (hp:1<p) {μ:Measure (f4 n × ℝ)}
  (L c1:ℝ) {kh W Z:f4 n × ℝ→f4 n}
  (k9:MemLp kh (ofReal (p/(p-1))) μ)
  (hW:MemLp W (ofReal p) μ) (hZ:MemLp Z (ofReal p) μ):
  Integrable (fun q=>L*(‖kh q‖+c1*(‖W q‖+‖Z q‖)^(p-1))*‖Z q‖) μ:=by
 have gV:0<p:=zero_lt_one.trans hp;have hE:0<p/(p-1):=c8 gV (by linarith)
 have _:Fact (1≤ofReal p):=⟨by simpa using hp.le⟩
 have x8:MemLp (fun q=>‖W q‖+‖Z q‖) (ofReal p) μ:=hW.norm.add hZ.norm
 have hpm:MemLp (fun q=>(‖W q‖+‖Z q‖)^(p-1)) (ofReal (p/(p-1))) μ :=
  g5 hE (x8.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
   ((int_rpow gV x8).congr (ac _ fun q=>by
    have hn:0≤‖W q‖+‖Z q‖:=cO (l _) (l _)
    dsimp only;rw[ak hn,ak (o hn _),← af hn,show(p-1)*(p/(p-1))=p from bb p (by linarith)]))
 exact((iM hp hZ.norm (k9.norm.add (hpm.const_mul c1))).const_mul L).congr
  (ac _ fun q=>by dsimp only[Pi.add_apply];ring)
lemma o2 {n:ℕ} {p c1 L α:ℝ} (hp:1<p) (nw:0≤c1) (hL:0≤L)
  (CS:0≤α) (sK:α≤L) (Ξ W Z opv:f4 n) (k:ℕ)
  (yj:‖opv‖≤c1*‖W-((k:ℝ)+1)⁻¹•Z‖^(p-1)):
  ‖α*inner ℝ (Ξ - opv) Z‖≤L*(‖Ξ‖+c1*(‖W‖+‖Z‖)^(p-1))*‖Z‖:=by
 rw[Y,bU,ba CS];have hi:((k:ℝ)+1)⁻¹≤1:=inv_le_one_of_one_le₀ (by linarith[b3 (α:=ℝ) k])
 have hk0:0≤((k:ℝ)+1)⁻¹:=inv_nonneg.mpr (cO (b3 k) fB)
 have hnw:‖W-((k:ℝ)+1)⁻¹•Z‖≤‖W‖+‖Z‖:=by
  refine(bT _ _).trans ?_;rw[a4,ak hk0];exact(cl (aa hi (l Z)) ‖W‖).trans_eq (by rw[c7])
 have i8:|inner ℝ (Ξ - opv) Z|≤(‖Ξ‖+c1*(‖W‖+‖Z‖)^(p-1))*‖Z‖:=
  (aO _ _).trans (aa
   ((bT _ _).trans (cl
    (yj.trans (O
     (an (l _) hnw (sub_nonneg.mpr hp.le)) nw)) ‖Ξ‖)) (l _))
 exact(bL sK i8 (aN _) hL).trans_eq (cx _ _ _).symm
lemma nP {n:ℕ} (fc:kt n) {p gA gz:ℝ}
  (hp:1<p) (h1:0<gA) (il:gA≤gz)
  {U:Set (f4 n)} (jY:gp U) {gw gX gx:ℝ}
  (rj:0<gx-gw) (jF:gX<gx)
  {M:f4 n × ℝ→f4 n →L[ℝ] f4 n} (mj:Continuous M)
  (hMs:∀ q,gF gA gz (M q))
  {du g:f4 n→ℝ→f4 n} {kh:f4 n × ℝ→f4 n}
  (hdu:MemLp (uncurry du) (ofReal p) (volume.restrict (U×ˢIoo gw gx)))
  (oS:MemLp (uncurry g) (ofReal p) (volume.restrict (U×ˢIoo gw gx)))
  (k9:MemLp kh (ofReal (p/(p-1))) (volume.restrict (U×ˢIoo gw gx)))
  (kF:∀ {v:f4 n × ℝ→f4 n},MemLp v (ofReal p) (volume.restrict (U×ˢIoo gw gx))→
   MemLp (fun q=>gC p (M q) (v q)) (ofReal (p/(p-1)))
    (volume.restrict (U×ˢIoo gw gx)))
  (pu:∀ V:f4 n × ℝ→f4 n,MemLp V (ofReal p) (volume.restrict (U×ˢIoo gw gx))→
   0≤∫ q in U×ˢIoo gw gx,max 0 (gX-q.2)*inner ℝ (kh q-gC p (M q) (du q.1 q.2+V q)) (g q.1 q.2-V q)):
  kh=ᵐ[volume.restrict (U×ˢIoo gw gX)]
   fun q=>gC p (M q) (du q.1 q.2+g q.1 q.2):=by
 have gV:0<p:=zero_lt_one.trans hp;have h2:0<gz:=h1.trans_le il;set p':ℝ:=p/(p-1);have iI:p.HolderConjugate p':=iN hp;have hE:0<p':=iI.symm.pos;have _:Fact (1≤ofReal p):=⟨by simpa using hp.le⟩
 set c1:ℝ:=gz^(p/2);have nw:0<c1:=be h2 _;set Q':Set (f4 n × ℝ):=U×ˢIoo gw gx;set Qb:Set (f4 n × ℝ):=U×ˢIoo gw gX;set μ:Measure (f4 n × ℝ):=volume.restrict Q';have jN:Qb⊆Q':=fun q hq=>⟨hq.1,hq.2.1,hq.2.2.trans jF⟩
 let ki (t:ℝ):ℝ:=max 0 (gX-t);have lY:Continuous ki:=continuous_const.max (continuous_const.sub aZ);have ng:∀ q∈Q',ki q.2≤gx-gw:=fun q hq=>fP rj.le (by linarith[hq.2.1,jF])
 have tZ:∀ Z:f4 n × ℝ→f4 n,MemLp Z (ofReal p) μ→0≤∫ q,ki q.2*inner ℝ (kh q-gC p (M q) (du q.1 q.2+g q.1 q.2)) (Z q) ∂μ:=fun Z hZ=>by
  let fk (k:ℕ) (q:f4 n × ℝ):ℝ:=ki q.2*inner ℝ (kh q-gC p (M q) (du q.1 q.2+g q.1 q.2-((k:ℝ)+1)⁻¹•Z q)) (Z q)
  have yJ:∀ k,0≤∫ q,fk k q ∂μ:=fun k=>by
   set ε:ℝ:=((k:ℝ)+1)⁻¹;have iH:0<ε:=inv_pos.mpr (cA (b3 k) aU);have hm:=pu (fun q=>g q.1 q.2 - ε•Z q) (oS.sub (hZ.const_smul ε))
   have heq:(∫ q,ki q.2*inner ℝ
     (kh q-gC p (M q) (du q.1 q.2+(g q.1 q.2 - ε•Z q)))
     (g q.1 q.2-(g q.1 q.2 - ε•Z q)) ∂μ)=ε*∫ q,fk k q ∂μ:=by
    rw[← al];refine aq (ac _ fun q=>?_)
    simp only[fk,ε,sub_sub_cancel,add_sub_assoc,aB];ring
   rw[heq] at hm;exact cP hm iH
  let Gs (q:f4 n × ℝ):ℝ:=(gx-gw)*(‖kh q‖+c1*(‖du q.1 q.2+g q.1 q.2‖+‖Z q‖)^(p-1))*‖Z q‖;have yZ:Integrable Gs μ:=ld hp (gx-gw) c1 k9 (hdu.add oS) hZ;clear pu
  have oi:Tendsto (fun k=>∫ q,fk k q ∂μ) atTop
    (nhds (∫ q,ki q.2*inner ℝ (kh q-gC p (M q) (du q.1 q.2+g q.1 q.2))
     (Z q) ∂μ)):=
   aY Gs
    (fun k=>by
     have hm:=kF ((hdu.add oS).sub (hZ.const_smul ((k:ℝ)+1)⁻¹));exact(lY.comp bh).aestronglyMeasurable.mul ((continuous_inner (𝕜:=ℝ)).comp_aestronglyMeasurable ((k9.sub hm).aestronglyMeasurable.prodMk hZ.aestronglyMeasurable)))
    yZ
    (fun k=>bk (jY.prod ap) fun q hq =>
     o2 hp nw.le rj.le (a3 _ _) (ng q hq) (kh q)
      (du q.1 q.2+g q.1 q.2) (Z q) _ k (fc.op_struct hp h1 il (hMs q) _).2)
    (ac _ fun q=>by
     have DV:Tendsto (fun k:ℕ=>((k:ℝ)+1)⁻¹) atTop (nhds 0):=by
      exact(bX (𝕜:=ℝ)).congr fun _=>dp _
     have Ez:Tendsto (fun k:ℕ=>(q,du q.1 q.2+g q.1 q.2-((k:ℝ)+1)⁻¹•Z q))
       atTop (nhds (q,du q.1 q.2+g q.1 q.2)):=
      tendsto_const_nhds.prodMk_nhds (by have h:=(bw (x:=du q.1 q.2+g q.1 q.2)).sub (DV.smul_const (Z q));rwa[dS,cY] at h)
     have yj:=((fc.op_cont hp h1 il mj hMs).tendsto _).comp Ez;exact tendsto_const_nhds.mul ((tendsto_const_nhds.sub yj).inner bw))
  exact eg oi yJ
 filter_upwards[oA hp jY rj jF (k9.sub (kF (hdu.add oS))) tZ] with q hq
 exact sub_eq_zero.mp hq
lemma nz {n:ℕ} {g:f4 n × ℝ→f4 n} (sA:Continuous g)
  {x:f4 n} {t a b M:ℝ} (oJ:0<b-a)
  (qw:∀ s∈Ioo a b,‖g (x,t)-g (x,s)‖≤M):
  ‖g (x,t)-(b-a)⁻¹•∫ s in Ioo a b,g (x,s)‖≤M:=by
 have hi:Integrable (fun s=>g (x,s)) (volume.restrict (Ioo a b)):=
  ((sA.comp (continuous_const.prodMk aZ)).continuousOn.integrableOn_compact
   bS).mono_set Ioo_subset_Icc_self
 have sx:volume.real (Ioo a b)=b-a:=by
  rw[fz,aM,ad oJ.le]
 have _:gb (volume.restrict (Ioo a b)):=⟨by rw[aV,aM];exact bt⟩
 have sl:g (x,t)-(b-a)⁻¹•∫ s in Ioo a b,g (x,s)=(b-a)⁻¹•∫ s in Ioo a b,(g (x,t)-g (x,s)):=by
  rw[aJ (ck _) hi,cm,sx,dX,inv_smul_smul₀ oJ.ne']
 rw[sl,a4,ak (inv_nonneg.mpr oJ.le)]
 have j3:(∫ s in Ioo a b,‖g (x,t)-g (x,s)‖)≤(b-a)*M :=
  (d2 ((ck _).sub hi).norm (ck M)
   ap qw).trans_eq (by rw[cm,sx,bd])
 exact(O ((b4 _).trans j3)
  (inv_nonneg.mpr oJ.le)).trans_eq (eO oJ.ne' M)
lemma nt {n:ℕ} {p:ℝ} (hp:1<p) {U:Set (f4 n)} (hUb:gi U)
  {gw gx:ℝ} (rj:0<gx-gw) {ws:ℕ→f4 n→ℝ→ℝ} {w0:f4 n→ℝ→ℝ}
  {kP:ℕ→f4 n × ℝ→f4 n} {kh:f4 n × ℝ→f4 n} {F:f4 n→ℝ→f4 n}
  {σ:ℕ→ℕ} {wm uR:ℝ} (r8:0≤wm) (uH:0≤uR)
  (lC:Tendsto (fun k=>(gx-gw)/(((σ k+1:ℕ):ℝ))) atTop (nhds 0))
  (lm:MemLp (uncurry w0) 2 (volume.restrict (U×ˢIoo gw gx)))
  (mW:∀ k,MemLp (uncurry (ws (σ k))) (ofReal 2)
   (volume.restrict (U×ˢIoo gw gx)))
  (sj:∀ k,MemLp (fun q:f4 n × ℝ=>jG (ws (σ k) q.1 q.2)) (ofReal 2)
   (volume.restrict (U×ˢIoo gw gx)))
  (mA:∀ k,(eLpNorm (fun q:f4 n × ℝ=>jG (ws (σ k) q.1 q.2)) (ofReal 2)
   (volume.restrict (U×ˢIoo gw gx))).toReal≤wm)
  (lF:∀ g:f4 n × ℝ→ℝ,MemLp g 2 (volume.restrict (U×ˢIoo gw gx))→
   Tendsto (fun k=>∫ q in U×ˢIoo gw gx,ws (σ k) q.1 q.2*g q) atTop
    (nhds (∫ q in U×ˢIoo gw gx,w0 q.1 q.2*g q)))
  (k9:MemLp kh (ofReal (p/(p-1))) (volume.restrict (U×ˢIoo gw gx)))
  (k8:∀ k,MemLp (kP (σ k)) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gw gx)))
  (nT:∀ k,(eLpNorm (kP (σ k)) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gw gx))).toReal≤uR)
  (lE:∀ g:f4 n × ℝ→f4 n,MemLp g (ofReal p)
   (volume.restrict (U×ˢIoo gw gx))→
   Tendsto (fun k=>∫ q in U×ˢIoo gw gx,inner ℝ (kP (σ k) q) (g q)) atTop
    (nhds (∫ q in U×ˢIoo gw gx,inner ℝ (kh q) (g q))))
  (hF:MemLp (uncurry F) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gw gx)))
  (sC:∀ k (φ:f4 n × ℝ→ℝ),ContDiff ℝ e φ→gj φ→tsupport φ⊆U×ˢIoo (gw-1) gx→(∀ q,gx-(gx-gw)/(((σ k+1:ℕ):ℝ))≤q.2→φ q=0)→
   ∃ jR:f4 n × ℝ→f4 n,
    (∀ᵐ q ∂(volume.restrict (U×ˢIoo gw gx)),∃ j<σ k+1,
     q.2∈Ioo (gw+(j:ℝ)*((gx-gw)/(((σ k+1:ℕ):ℝ))))
      (gw+((j+1:ℕ):ℝ)*((gx-gw)/(((σ k+1:ℕ):ℝ))))∧
     jR q=((gx-gw)/(((σ k+1:ℕ):ℝ)))⁻¹ •
      ∫ s in Ioo (gw+(j:ℝ)*((gx-gw)/(((σ k+1:ℕ):ℝ))))
       (gw+((j+1:ℕ):ℝ)*((gx-gw)/(((σ k+1:ℕ):ℝ)))),
       spatialGrad φ (q.1,s))∧
    MemLp jR (ofReal p) (volume.restrict (U×ˢIoo gw gx))∧
    (∫ q in U×ˢIoo gw gx,(- ws (σ k) q.1 q.2 *
     ((φ (q.1,q.2+(gx-gw)/(((σ k+1:ℕ):ℝ))) - φ q)/
      ((gx-gw)/(((σ k+1:ℕ):ℝ))))+
     inner ℝ (kP (σ k) q-F q.1 q.2) (jR q)))=0)
  (φ:f4 n × ℝ→ℝ) (it:ContDiff ℝ e φ) (hY:gj φ)
  (jA:tsupport φ⊆U×ˢIoo (gw-1) gx):
  ∫ q in U×ˢIoo gw gx,(- w0 q.1 q.2*partialT φ q+inner ℝ (kh q-F q.1 q.2) (spatialGrad φ q))=0:=by
 have gV:0<p:=zero_lt_one.trans hp;set p':ℝ:=p/(p-1);have rN:1<p':=(iN hp).symm.lt;set Q':Set (f4 n × ℝ):=U×ˢIoo gw gx;set μ:Measure (f4 n × ℝ):=volume.restrict Q'
 have ri:volume Q'<⊤:=by
  obtain⟨R,hR⟩:=hUb.subset_ball (0:f4 n)
  exact bB (measure_mono (el hR Subset.rfl))
   (by
     rw[bF,cF,aM]
     exact b0 (measure_ball_lt_top (x:=(0:f4 n)) (r:=R))
      bt)
 have _:gb μ:=⟨by rwa[aV]⟩
 have _:Fact (1≤ofReal p):=⟨by simpa using hp.le⟩
 have ln:∀ {E:Type} [f5 E] {r B:ℝ} (hr:0<r) (hB:0≤B)
   {f:f4 n × ℝ→E} (hf:MemLp f (ofReal r) μ),(∫ q,‖f q‖^r ∂μ)≤B →
   (eLpNorm f (ofReal r) μ).toReal≤B^(1/r):=fun{E} _ {r B} hr hB {f} hf hi=>by
  rw[← Real.rpow_le_rpow_iff ah (o hB _) hr,h8 hr hf];exact hi.trans (a6 (by rw[← af hB,bE hr.ne',ay]))
 obtain⟨η,kK,o8⟩:∃ η>0,∀ q,gx - η≤q.2→φ q=0:=by
  by_cases mE:(tsupport φ).Nonempty
  ·obtain⟨q0,tM,hmax⟩:=(hY.isCompact.image bh).exists_isMaxOn
    (mE.image _) continuousOn_id
   rcases tM with⟨z,hz,rfl⟩;refine⟨(gx-z.2)/2,by linarith[(jA hz).2.2],fun q hq=>ai fun hm=>?_⟩
   have:q.2≤z.2:=hmax ⟨q,hm,rfl⟩;linarith[(jA hz).2.2]
  ·exact⟨1,aU,fun q _=>ai fun hm=>mE ⟨q,hm⟩⟩
 have qT:Continuous (partialT φ):=(it.continuous_fderiv (by simp)).clm_apply aS
 have su:gj (partialT φ):=
  ax hY.isCompact fun q hq=>by
   by_contra jO;apply hq
   have lV:φ =ᶠ[nhds q] 0 :=
    Eventually.mono ((isOpen_compl_iff.mpr (bq φ)).mem_nhds jO)
     fun _ hz=>ai hz
   simp[partialT,lV.fderiv_eq]
 have qc:Continuous (spatialGrad φ):=
  (bD 2 _).comp (cd fun i=>(it.continuous_fderiv (by simp)).clm_apply aS)
 have sr:gj (spatialGrad φ):=
  ax hY.isCompact fun q hq=>by
   by_contra jO;apply hq
   have lV:φ =ᶠ[nhds q] 0 :=
    Eventually.mono ((isOpen_compl_iff.mpr (bq φ)).mem_nhds jO)
     fun _ hz=>ai hz
   ext i;simp[spatialGrad,lV.fderiv_eq]
 have An:=Metric.uniformContinuous_iff.mp (su.uniformContinuous_of_continuous qT);have C8:=Metric.uniformContinuous_iff.mp (sr.uniformContinuous_of_continuous qc);let j7 (k:ℕ):ℝ:=(gx-gw)/(((σ k+1:ℕ):ℝ));have se:∀ k,0<j7 k:=fun k=>c8 rj (by positivity)
 have tA:Tendsto (fun k=>∫ q,(- ws (σ k) q.1 q.2*((φ (q.1,q.2+j7 k) - φ q)/j7 k)) ∂μ) atTop
   (nhds (∫ q,(- w0 q.1 q.2*partialT φ q) ∂μ)):=by
  have i8:Tendsto (fun k=>∫ q,(- ws (σ k) q.1 q.2*partialT φ q) ∂μ) atTop
    (nhds (∫ q,(- w0 q.1 q.2*partialT φ q) ∂μ)):=by
   have hn:=(lF (partialT φ)
    ((qT.memLp_of_hasCompactSupport (p:=2) su).restrict Q')).neg
   simp_rw[← eJ,← fJ] at hn;exact hn
  have kb:Tendsto (fun k=>∫ q,(- ws (σ k) q.1 q.2*(((φ (q.1,q.2+j7 k) - φ q)/j7 k)-partialT φ q)) ∂μ) atTop (nhds 0):=by
   rw[d4];intro ε iH;have BR:0≤wm:=r8;set D:ℝ:=wm*(volume Q').toReal^(1/(2:ℝ))+1
   have Gh:0<D:=cA
    (aF BR (o ah _)) aU
   have Bb:0<ε/D:=c8 iH Gh;obtain⟨δ,gG,hd⟩:=An (ε/D) Bb;filter_upwards[(tendsto_order.mp lC).2 δ gG] with k hk
   have zA:∀ q,|((φ (q.1,q.2+j7 k) - φ q)/j7 k)-partialT φ q|≤ε/D:=fun q=>by
    have FS:∀ s,HasDerivAt (fun u=>φ (q.1,q.2+u)) (partialT φ (q.1,q.2+s)) s :=
     fun s=>ds s
      (it.differentiable (by simp) _).hasFDerivAt
      ((cN s q.1).prodMk
       (((ce s).const_add q.2).congr_deriv (by simp)))
    obtain⟨c,hc,hce⟩:=cQ (fun u=>φ (q.1,q.2+u)) _
     (se k) (fun s _=>(FS s).continuousAt.continuousWithinAt) fun s _=>FS s
    rw[cv,cY] at hce;rw[← hce]
    exact(hd (a:=(q.1,q.2+c)) (b:=q) (by
     rw[eL,dist_self,d7 fC,bp,cr,bg hc.1];exact hc.2.trans hk)).le
   let rk (q:f4 n × ℝ):ℝ:=((φ (q.1,q.2+j7 k) - φ q)/j7 k)-partialT φ q
   have Dq:Continuous rk :=
    (((it.continuous.comp (continuous_fst.prodMk
     (continuous_snd.add aS))).sub it.continuous).div_const (j7 k)).sub qT
   have yd:MemLp rk (ofReal 2) μ :=
    cD Dq.aestronglyMeasurable (ε/D) (ac _ fun q=>by
     rw[Y];exact zA q)
   have qw:=(gO fd (by simpa [show(2:ℝ)/(2-1)=2 by norm_num] using (sj k)) (io yd)).2
   rw[show(2:ℝ)/(2-1)=2 by norm_num] at qw
   rw[bp,cY]
   have heq_i:(∫ q,(- ws (σ k) q.1 q.2*rk q) ∂μ)=- ∫ q,inner ℝ (jG (ws (σ k) q.1 q.2)) (jG (rk q)) ∂μ:=by
    rw[← eJ];exact aq (ac _ fun q=>by
     simp only[inner_toS1];ring)
   rw[heq_i,ek];refine(abs_integral_le_integral_abs.trans qw).trans_lt ?_
   have zn:=mA k
   have zl:(eLpNorm (fun q=>jG (rk q)) (ofReal 2) μ).toReal≤(ε/D)*(volume Q').toReal^(1/(2:ℝ)):=by
    have hi:(∫ q,‖jG (rk q)‖^(2:ℝ) ∂μ)≤(ε/D)^(2:ℝ)*(volume Q').toReal :=
     (aR (int_rpow cu (io yd)) (ck _) fun q=>by
      rw[norm_toS1];exact an (aN _) (zA q) dh).trans
      (by
       rw[eZ,bd,fz,
       aV,cj])
    exact(ln cu (aF (o Bb.le _) ah)
     (io yd) hi).trans (a6 (by
      rw[aD (o Bb.le _) ah,← af Bb.le,aw en,ay]))
   have lp:=bL zn zl ah BR;refine lp.trans_lt ?_
   have DK:wm*((ε/D)*(volume Q').toReal^(1/(2:ℝ)))<(ε/D)*D:=by
    rw[show wm*((ε/D)*(volume Q').toReal^(1/(2:ℝ)))=(ε/D)*(D-1) by dsimp only[D];ring]
    exact cn (sub_one_lt D) Bb
   exact DK.trans_eq (c3 ε Gh.ne')
  have il:=i8.add kb;rw[cv] at il;refine il.congr fun k=>?_
  let dk (q:f4 n × ℝ):ℝ:=(φ (q.1,q.2+j7 k) - φ q)/j7 k
  have Ee:MemLp dk 2 μ:=by
   obtain⟨B,hB⟩:=hY.isCompact.exists_bound_of_continuousOn it.continuous.continuousOn
   exact cD
    (((it.continuous.comp (continuous_fst.prodMk
     (continuous_snd.add aS))).sub it.continuous).div_const
     (j7 k)).aestronglyMeasurable (2*max B 0/j7 k) (ac _ fun q=>by
     have qx:∀ z,|φ z|≤max B 0:=fun z =>
      if hz:z∈tsupport φ then ((Y (φ z)).symm.trans_le (hB z hz)).trans
       (a3 _ _) else by
       rw[ai hz,fR];exact bQ _ _
     rw[Y,eB,bg (se k)]
     exact b2 ((eA _ _).trans
      (by linarith[qx (q.1,q.2+j7 k),qx q])) (se k).le)
  have qS:MemLp (partialT φ) 2 μ:=(qT.memLp_of_hasCompactSupport (p:=2) su).restrict Q';have rA:MemLp (uncurry (ws (σ k))) 2 μ:=by simpa using (mW k)
  have i1:Integrable (fun q=>- ws (σ k) q.1 q.2*partialT φ q) μ:=((rA.integrable_mul qS).neg).congr (ac _ fun q=>(fJ _ _).symm)
  have i2:Integrable (fun q=>- ws (σ k) q.1 q.2*(dk q-partialT φ q)) μ :=
   ((rA.integrable_mul (Ee.sub qS)).neg).congr
    (ac _ fun q=>(fJ _ _).symm)
  rw[← aP i1 i2];exact aq (ac _ fun q=>by dsimp[dk];ring)
 have mb:MemLp (spatialGrad φ) (ofReal p) μ:=(qc.memLp_of_hasCompactSupport (p:=ofReal p) sr).restrict Q'
 have rL:Tendsto (fun k=>∫ q,inner ℝ (kP (σ k) q-F q.1 q.2) (spatialGrad φ q) ∂μ)
   atTop (nhds (∫ q,inner ℝ (kh q-F q.1 q.2) (spatialGrad φ q) ∂μ)):=by
  have i8:=(lE (spatialGrad φ) mb).sub
   (bw (x:=∫ q,inner ℝ (F q.1 q.2) (spatialGrad φ q) ∂μ))
  have he:(∫ q,inner ℝ (kh q) (spatialGrad φ q) ∂μ) -
    (∫ q,inner ℝ (F q.1 q.2) (spatialGrad φ q) ∂μ)=
    ∫ q,inner ℝ (kh q-F q.1 q.2) (spatialGrad φ q) ∂μ:=by
   exact(aJ (gO hp k9 mb).1 (gO hp hF mb).1).symm.trans
    (aq (ac _ fun q=>(bC _ _ _).symm))
  rw[he] at i8
  exact i8.congr fun k=>by
   exact(aJ (gO hp (k8 k) mb).1
    (gO hp hF mb).1).symm.trans
    (aq (ac _ fun q=>(bC _ _ _).symm))
 have sD:Tendsto (fun k =>
   (∫ q,(- ws (σ k) q.1 q.2*((φ (q.1,q.2+j7 k) - φ q)/j7 k)) ∂μ)+(∫ q,inner ℝ (kP (σ k) q-F q.1 q.2) (spatialGrad φ q) ∂μ)) atTop
   (nhds (∫ q in Q',(- w0 q.1 q.2*partialT φ q+inner ℝ (kh q-F q.1 q.2) (spatialGrad φ q)))):=by
  have rR:Integrable (fun q=>- w0 q.1 q.2*partialT φ q) μ :=
   ((lm.integrable_mul ((qT.memLp_of_hasCompactSupport (p:=2) su).restrict Q')).neg).congr
    (ac _ fun q=>(fJ _ _).symm)
  have EH:=tA.add rL
  have vi:(∫ q,(- w0 q.1 q.2*partialT φ q) ∂μ)+(∫ q,inner ℝ (kh q-F q.1 q.2) (spatialGrad φ q) ∂μ)=
    ∫ q in Q',(- w0 q.1 q.2*partialT φ q+inner ℝ (kh q-F q.1 q.2) (spatialGrad φ q)):=
   (aP rR (gO hp (k9.sub hF) mb).1).symm
  rwa[vi] at EH
 clear tA rL An lm sj mA lF k9 lE
 have vV:Tendsto (fun k =>
   (∫ q,(- ws (σ k) q.1 q.2*((φ (q.1,q.2+j7 k) - φ q)/j7 k)) ∂μ)+(∫ q,inner ℝ (kP (σ k) q-F q.1 q.2) (spatialGrad φ q) ∂μ)) atTop (nhds 0):=by
  rw[d4];intro ε iH;have Fb:0≤uR+(eLpNorm (uncurry F) (ofReal p') μ).toReal:=cO uH ah;set CF:ℝ:=(uR+(eLpNorm (uncurry F) (ofReal p') μ).toReal)*(volume Q').toReal^(1/p)+1
  have Fa:0<CF:=cA
   (aF Fb (o ah _)) aU
  obtain⟨δ,gG,hdg⟩:=C8 (ε/CF) (c8 iH Fa);filter_upwards[(tendsto_order.mp lC).2 (min η δ) (da kK gG)] with k hk
  obtain⟨jR,Bs,k0,tg⟩:=sC k φ it hY jA
   fun q hq=>o8 q (by linarith[(lt_min_iff.mp hk).1])
  have y1:∀ᵐ q ∂μ,‖spatialGrad φ q-jR q‖≤ε/CF:=by
   filter_upwards[Bs] with q ⟨j,_,hqj,hqe⟩
   have wJ:gw+((j+1:ℕ):ℝ)*j7 k-(gw+(j:ℝ)*j7 k)=j7 k:=by
    push_cast;ring
   have Dv:jR q=(gw+((j+1:ℕ):ℝ)*j7 k-(gw+(j:ℝ)*j7 k))⁻¹ •
     ∫ s in Ioo (gw+(j:ℝ)*j7 k) (gw+((j+1:ℕ):ℝ)*j7 k),spatialGrad φ (q.1,s):=by rw[wJ];exact hqe
   rw[Dv];refine nz qc (wJ.symm▸se k) fun s hs=>(hdg (a:=q) (b:=(q.1,s)) ?_).le
   rw[eL,dist_self,d7 fC,bp]
   have:|q.2-s| < j7 k:=abs_lt.mpr
    ⟨by
      have h2:s<gw+((j:ℝ)+1)*j7 k:=by push_cast at hs;exact hs.2
      have h1:gw+(j:ℝ)*j7 k<q.2:=hqj.1;linarith,
     by
      have h2:q.2<gw+((j:ℝ)+1)*j7 k:=by rw[← Nat.cast_add_one];exact hqj.2
      have h1:gw+(j:ℝ)*j7 k<s:=hs.1;linarith⟩
   exact this.trans (lt_min_iff.mp hk).2
  have Dg:Integrable (fun q=>- ws (σ k) q.1 q.2*((φ (q.1,q.2+j7 k) - φ q)/j7 k)) μ:=by
   obtain⟨B,hB⟩:=hY.isCompact.exists_bound_of_continuousOn it.continuous.continuousOn
   have qx:∀ z,|φ z|≤max B 0:=fun z =>
    if hz:z∈tsupport φ then ((Y (φ z)).symm.trans_le (hB z hz)).trans
     (a3 _ _) else by rw[ai hz,fR];exact bQ _ _
   exact(((mW k).integrable (by norm_num)).norm.mul_const
    (2*max B 0/j7 k)).mono'
    ((mW k).aestronglyMeasurable.neg.mul
     (((it.continuous.comp (continuous_fst.prodMk
      (continuous_snd.add aS))).sub it.continuous).div_const
      (j7 k)).aestronglyMeasurable)
    (ac _ fun q=>by
     rw[Y,bU,ek,← Y]
     exact O (by
      rw[eB,bg (se k)]
      exact b2 ((eA _ _).trans
       (by linarith[qx (q.1,q.2+j7 k),qx q])) (se k).le) (l _))
  have CU:(∫ q,(- ws (σ k) q.1 q.2*((φ (q.1,q.2+j7 k) - φ q)/j7 k)) ∂μ)+(∫ q,inner ℝ (kP (σ k) q-F q.1 q.2) (jR q) ∂μ)=0:=(aP Dg (gO hp ((k8 k).sub hF) k0).1).symm.trans tg
  have lu:(∫ q,(- ws (σ k) q.1 q.2*((φ (q.1,q.2+j7 k) - φ q)/j7 k)) ∂μ)+(∫ q,inner ℝ (kP (σ k) q-F q.1 q.2) (spatialGrad φ q) ∂μ)=∫ q,inner ℝ (kP (σ k) q-F q.1 q.2) (spatialGrad φ q-jR q) ∂μ:=by
   have sO:(∫ q,inner ℝ (kP (σ k) q-F q.1 q.2) (spatialGrad φ q-jR q) ∂μ)=
     (∫ q,inner ℝ (kP (σ k) q-F q.1 q.2) (spatialGrad φ q) ∂μ) -
      (∫ q,inner ℝ (kP (σ k) q-F q.1 q.2) (jR q) ∂μ):=by
    simp_rw[cV]
    exact aJ (gO hp ((k8 k).sub hF) mb).1
     (gO hp ((k8 k).sub hF) k0).1
   linarith
  rw[bp,cY,lu]
  have zn:(eLpNorm (kP (σ k)-uncurry F) (ofReal p') μ).toReal≤uR+(eLpNorm (uncurry F) (ofReal p') μ).toReal:=by
   have mN:=bz (ENNReal.add_ne_top.mpr
    ⟨(k8 k).eLpNorm_lt_top.ne,hF.eLpNorm_lt_top.ne⟩)
    (eLpNorm_sub_le (k8 k).aestronglyMeasurable hF.aestronglyMeasurable (by simpa using rN.le))
   rw[cz (k8 k).eLpNorm_lt_top.ne hF.eLpNorm_lt_top.ne] at mN;exact mN.trans (dD (nT k) le_rfl)
  have zl:(eLpNorm (spatialGrad φ - jR) (ofReal p) μ).toReal≤(ε/CF)*(volume Q').toReal^(1/p):=
   (ln (B:=(ε/CF)^p*(volume Q').toReal) gV (by positivity) (mb.sub k0)
    ((dc (int_rpow gV (mb.sub k0)) (ck ((ε/CF)^p))
     (y1.mono fun q hq=>an (l _) hq gV.le)).trans
     (a6 (by rw[eZ,bd,fz,aV,cj])))).trans (a6 (by
    rw[aD (by positivity) ah,← af (by positivity),aw gV.ne',ay]))
  refine(abs_integral_le_integral_abs.trans
   ((gO hp ((k8 k).sub hF) (mb.sub k0)).2.trans
    (bL zn zl ah (by positivity)))).trans_lt ?_
  calc
   _=(ε/CF)*((uR+(eLpNorm (uncurry F) (ofReal p') μ).toReal)*
      (volume Q').toReal^(1/p)):=by ring
   _<(ε/CF)*CF:=cn (by dsimp[CF];linarith)
     (c8 iH (by positivity))
   _=ε:=c3 ε (by positivity)
 exact b7 sD vV
lemma lW {n:ℕ} {p:ℝ} (hp:1<p) {U:Set (f4 n)} (jY:gp U)
  {gw gX gx:ℝ} (jF:gX<gx) {w0 wT:f4 n→ℝ→ℝ}
  {g F:f4 n→ℝ→f4 n} {kh:f4 n × ℝ→f4 n}
  (lm:MemLp (uncurry w0) 2 (volume.restrict (U×ˢIoo gw gx)))
  (nV:uncurry wT=ᵐ[volume.restrict (U×ˢIoo gw gX)] uncurry w0)
  (k9:MemLp kh (ofReal (p/(p-1))) (volume.restrict (U×ˢIoo gw gx)))
  (hF:MemLp (uncurry F) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gw gx)))
  (oS:MemLp (uncurry g) (ofReal p) (volume.restrict (U×ˢIoo gw gx)))
  (rD:∀ s∈Icc gw gX,(1/2:ℝ)*(∫ x in U,(wT x s)^2)+(∫ q in U×ˢIoo gw s,inner ℝ (kh q-F q.1 q.2) (g q.1 q.2))=0):
  (1/2:ℝ)*(∫ q in U×ˢIoo gw gX,(w0 q.1 q.2)^2)+(∫ q in U×ˢIoo gw gx,max 0 (gX-q.2)*inner ℝ (kh q-F q.1 q.2) (g q.1 q.2))=0:=by
 have _:gb (volume.restrict (Ioo gw gX)):=⟨by rw[aV,aM];exact bt⟩
 set p':ℝ:=p/(p-1);set Q':Set (f4 n × ℝ):=U×ˢIoo gw gx;set Qb:Set (f4 n × ℝ):=U×ˢIoo gw gX;set μ:Measure (f4 n × ℝ):=volume.restrict Q';have jN:Qb⊆Q':=fun q hq=>⟨hq.1,hq.2.1,hq.2.2.trans jF⟩
 let ki (t:ℝ):ℝ:=max 0 (gX-t)
 have xU:Integrable (fun q:f4 n × ℝ=>(w0 q.1 q.2)^2)
   ((volume.restrict U).prod (volume.restrict (Ioo gw gX))):=by
  rw[ag U _]
  have m0:MemLp (uncurry w0) (ofReal 2) (f3 Qb):=by
   simpa using lm.mono_measure (ar jN le_rfl)
  exact(int_rpow cu m0).congr (ac _ fun q=>by
   dsimp only[uncurry];rw[Y,aK,cJ])
 have tr:Integrable (fun q:f4 n × ℝ=>(wT q.1 q.2)^2)
   ((volume.restrict U).prod (volume.restrict (Ioo gw gX))):=
  xU.congr (by rw[ag U _];exact nV.symm.mono fun q hq=>dJ (fun s:ℝ=>s^2) hq)
 have i8:(∫ q in Qb,(w0 q.1 q.2)^2)=∫ s in Ioo gw gX,∫ x in U,(wT x s)^2:=by
  have he:(∫ q in Qb,(w0 q.1 q.2)^2)=∫ q in Qb,(wT q.1 q.2)^2:=aq (nV.symm.mono fun q hq=>by dsimp[uncurry] at hq ⊢;rw[hq])
  rw[he,show volume.restrict Qb=_ from(ag U _).symm,bj _ tr]
 have pr:Integrable (fun q=>inner ℝ (kh q-F q.1 q.2) (g q.1 q.2))
   (volume.restrict Qb):=
  (gO hp (k9.sub hF) oS).1.mono_measure (ar jN le_rfl)
 have kb:(∫ q,ki q.2*inner ℝ (kh q-F q.1 q.2) (g q.1 q.2) ∂μ)=∫ s in Ioo gw gX,∫ q in U×ˢIoo gw s,inner ℝ (kh q-F q.1 q.2) (g q.1 q.2):=by
  have _:gb (volume.restrict (Ioo gw gX)):=⟨by simp[Real.volume_Ioo]⟩
  let fn (p0:(f4 n × ℝ) × ℝ):ℝ:=if p0.1.2<p0.2 then inner ℝ (kh p0.1-F p0.1.1 p0.1.2) (g p0.1.1 p0.1.2) else 0;have DG:gp {p0:(f4 n × ℝ) × ℝ | p0.1.2<p0.2}:=isOpen_lt (continuous_snd.comp continuous_fst) bh |>.measurableSet
  have A8:Integrable fn ((volume.restrict Qb).prod (volume.restrict (Ioo gw gX))):=(pr.comp_fst _).indicator DG;have ha:=cM fn A8;have hb:=bj fn A8
  have EX:(∫ p0,fn p0 ∂((volume.restrict Qb).prod (volume.restrict (Ioo gw gX))))=∫ q in Qb,(gX-q.2)*inner ℝ (kh q-F q.1 q.2) (g q.1 q.2):=by
   rw[ha];refine bn (jY.prod ap) fun q hq=>?_
   have he:(∫ s in Ioo gw gX,fn (q,s))=∫ s in Ioo q.2 gX,inner ℝ (kh q-F q.1 q.2) (g q.1 q.2):=by
    rw[← aI ap,← aI ap];congr 1;ext s;by_cases hs:s∈Ioo gw gX
    ·rw[aH hs];by_cases j1:q.2<s
     ·rw[aH (show s∈Ioo q.2 gX from⟨j1,hs.2⟩)];dsimp only[fn];rw[eU j1]
     ·rw[aC fun h=>j1 h.1];dsimp only[fn];rw[if_neg j1]
    ·rw[aC hs,aC fun h=>hs ⟨hq.2.1.trans h.1,h.2⟩]
   rw[he,cm,Measure.real,aM,ad (sub_pos.mpr hq.2.2).le,bd]
  have hL2:(∫ q,ki q.2*inner ℝ (kh q-F q.1 q.2) (g q.1 q.2) ∂μ)=∫ q in Qb,(gX-q.2)*inner ℝ (kh q-F q.1 q.2) (g q.1 q.2):=by
   rw[← aI (jY.prod ap),← aI (jY.prod ap)];congr 1;ext q;by_cases hq:q∈Q'
   ·rw[aH hq];by_cases Bq:q.2<gX
    ·rw[aH (show q∈Qb from⟨hq.1,hq.2.1,Bq⟩)]
     simp only[ki,d7 (sub_pos.mpr Bq).le]
    ·rw[aC (show q∉Qb from fun h=>Bq h.2.2)]
     simp only[ki,max_eq_left (show gX-q.2≤0 by linarith),fh]
   ·rw[aC hq,aC (show q∉Qb from fun h=>hq (jN h))]
  have hR:(∫ p0,fn p0 ∂((volume.restrict Qb).prod (volume.restrict (Ioo gw gX))))=∫ s in Ioo gw gX,∫ q in U×ˢIoo gw s,inner ℝ (kh q-F q.1 q.2) (g q.1 q.2):=by
   rw[hb];refine bn ap fun s hs=>?_
   rw[← aI (jY.prod ap),← aI (jY.prod ap)];congr 1;ext q;by_cases hq:q∈Qb
   ·rw[aH hq];by_cases j1:q.2<s
    ·rw[aH (show q∈U×ˢIoo gw s from⟨hq.1,hq.2.1,j1⟩)]
     dsimp only[fn];rw[eU j1]
    ·rw[aC (show q∉U×ˢIoo gw s from fun h=>j1 h.2.2)]
     dsimp only[fn];rw[if_neg j1]
   ·rw[aC hq,aC
     (show q∉U×ˢIoo gw s from fun h=>hq ⟨h.1,h.2.1,h.2.2.trans hs.2⟩)]
  rw[hL2,← EX,hR]
 rw[i8,kb,← al,← aP (tr.integral_prod_right.const_mul _)
  (by
   have _:gb (volume.restrict (Ioo gw gX)):=⟨by simp[Real.volume_Ioo]⟩
   have DG:gp {p0:(f4 n × ℝ) × ℝ | p0.1.2<p0.2}:=isOpen_lt (continuous_snd.comp continuous_fst) bh |>.measurableSet
   exact(((pr.comp_fst _).indicator DG).integral_prod_right).congr
    (bk ap fun s hs=>by
     dsimp only
     rw[← aI (jY.prod ap),← aI (jY.prod ap)];congr 1;ext q;by_cases hq:q∈Qb
     ·rw[aH hq];by_cases j1:q.2<s
      ·rw[aH (show q∈U×ˢIoo gw s from⟨hq.1,hq.2.1,j1⟩)];rw[aH (show(q,s)∈{p0:(f4 n × ℝ) × ℝ | p0.1.2<p0.2} from j1)]
      ·rw[aC (show q∉U×ˢIoo gw s from fun h=>j1 h.2.2)];rw[aC (show(q,s)∉{p0:(f4 n × ℝ) × ℝ | p0.1.2<p0.2} from j1)]
     ·rw[aC hq,aC
       (show q∉U×ˢIoo gw s from fun h=>hq ⟨h.1,h.2.1,h.2.2.trans hs.2⟩)]))]
 exact dC fun s hs=>rD s ⟨hs.1.le,hs.2.le⟩
lemma kz {n:ℕ} (fc:kt n) (hn:1≤n)
  {p gA gz:ℝ} (hp:1<p) (h1:0<gA) (il:gA≤gz)
  {U:Set (f4 n)} (hUo:IsOpen U) (hUb:gi U)
  {gw gK gX gx:ℝ} (mX:gw<gK) (mD:gK<gX) (jF:gX<gx)
  {M:f4 n × ℝ→f4 n →L[ℝ] f4 n} (mj:Continuous M)
  (hMs:∀ q,gF gA gz (M q))
  {du F:f4 n→ℝ→f4 n}
  (hdu:MemLp (uncurry du) (ofReal p) (volume.restrict (U×ˢIoo gw gx)))
  (hF:MemLp (uncurry F) (ofReal (p/(p-1)))
   (volume.restrict (U×ˢIoo gw gx))):
  ∃ (w:f4 n→ℝ→ℝ) (g:f4 n→ℝ→f4 n),InC0L2 U (Icc gw gK) w∧((fun x=>w x gw)=ᵐ[f3 U] 0)∧InLpW01p p U gw gK w g ∧
   ∀ φ:f4 n × ℝ→ℝ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U×ˢIoo gw gK →
    ∫ q in U×ˢIoo gw gK,(- w q.1 q.2*partialT φ q +
     inner ℝ (gC p (M q) (du q.1 q.2+g q.1 q.2)-F q.1 q.2)
      (spatialGrad φ q))=0:=by
 have gV:0<p:=zero_lt_one.trans hp;have h2:0<gz:=h1.trans_le il;set p':ℝ:=p/(p-1);have iI:p.HolderConjugate p':=iN hp;have rN:1<p':=by simp only[p'];rw[one_lt_div (by linarith)];linarith
 have hE:0<p':=iI.symm.pos
 have nv:p'/(p' - 1)=p:=by
  have i8:p' - 1=1/(p-1):=by simp only[p'];field_simp[show p-1≠0 by linarith];ring
  rw[i8];simp only[p'];field_simp[show p-1≠0 by linarith]
 have _:Fact (1≤ofReal p):=⟨by simpa using hp.le⟩
 have _:Fact (1≤ofReal p'):=⟨by simpa using rN.le⟩
 have _:Fact (1≤ofReal (p'/(p' - 1))):=⟨by rw[nv];simpa using hp.le⟩
 have _:Fact (1≤ofReal (2:ℝ)):=⟨by norm_num⟩
 have _:Fact (1≤ofReal ((2:ℝ)/(2-1))):=⟨by norm_num⟩
 have jY:gp U:=hUo.measurableSet;have xY:gw<gx:=(mX.trans mD).trans jF;have rj:0<gx-gw:=sub_pos.mpr xY;let Q':Set (f4 n × ℝ):=U×ˢIoo gw gx;let Qb:Set (f4 n × ℝ):=U×ˢIoo gw gX;let Q:Set (f4 n × ℝ):=U×ˢIoo gw gK;let μ:Measure (f4 n × ℝ):=volume.restrict Q'
 have ri:volume Q'<⊤:=by
  rw[bF,cF];exact b0 hUb.measure_lt_top (by simp[Real.volume_Ioo])
 have _:gb μ:=⟨by simpa [μ] using ri⟩
 obtain⟨Cp,hCp,mY⟩:=fc.poincare (p:=p) (U:=U) hn hp hUb;set c0:ℝ:=gA^(p/2);set c1:ℝ:=gz^(p/2);have ut:0<c0:=by positivity
 have nw:0<c1:=by positivity
 let Φ:f4 n × ℝ→ℝ:=fun q =>
  ((p*(c0/4))^(-(1/p))*‖F q.1 q.2‖)^p'/p'+((p'*(c0/(4*c1^p')))^(-(1/p'))*‖du q.1 q.2‖)^p/p+‖F q.1 q.2‖*‖du q.1 q.2‖
 have tc:Integrable Φ μ:=by
  set a1:ℝ:=(p*(c0/4))^(-(1/p));set a2:ℝ:=(p'*(c0/(4*c1^p')))^(-(1/p'))
  have i1:Integrable (fun q:f4 n × ℝ=>(a1*‖F q.1 q.2‖)^p'/p') μ :=
   (((int_rpow hE hF).const_mul (a1^p')).div_const p').congr (ac _ fun q=>by
    dsimp only[uncurry];rw[aD (by positivity) (l _)])
  have i2:Integrable (fun q:f4 n × ℝ=>(a2*‖du q.1 q.2‖)^p/p) μ :=
   (((int_rpow gV hdu).const_mul (a2^p)).div_const p).congr (ac _ fun q=>by
    dsimp only[uncurry];rw[aD (by positivity) (l _)])
  exact(i1.add i2).add ((iM hp hdu.norm hF.norm).congr (ac _ fun _=>cj _ _))
 set mM:ℝ:=∫ q,Φ q ∂μ;have E9:0≤mM:=ao fun q=>by dsimp only[Φ];positivity
 let sS:={wd:(f4 n→ℝ) × (f4 n→f4 n)//
  InW01p p U wd.1 wd.2∧MemLp wd.1 2 (f3 U)}
 have kF:∀ v:f4 n × ℝ→f4 n,MemLp v (ofReal p) μ→MemLp (fun q=>gC p (M q) (v q)) (ofReal p') μ:=fun v hv=>by
  have j5:=(fc.op_cont hp h1 il mj hMs).comp_aestronglyMeasurable
   (aestronglyMeasurable_id.prodMk hv.aestronglyMeasurable)
  refine g5 hE j5 (((int_rpow gV hv).const_mul (c1^p')).mono'
   (j5.norm.aemeasurable.pow_const p').aestronglyMeasurable (ac _ fun q=>?_))
  rw[ak (o (l _) _)]
  exact(an (l _) (fc.op_struct hp h1 il (hMs q) _).2 hE.le).trans
   (a6 (by
    rw[aD nw.le (by positivity),← af (l _),
    show(p-1)*p'=p from bb p (by linarith)]))
 have qO:=mo fc hn hp h1 il hUo hUb mX mD jF hCp mY mj hMs hdu hF
 choose ws jU hro using qO
 set wm:ℝ:=(2*mM*(gx-gw))^(1/(2:ℝ));set B1:ℝ:=((2:ℝ)^(p-1)*((4/c0)*mM+∫ q,‖du q.1 q.2‖^p ∂μ))^(1/p);set Ft:ℝ:=Cp*B1;set uR:ℝ:=c1*((4/c0)*mM)^(1/p')
 have ln:∀ {E:Type} [f5 E] {r B:ℝ} (hr:0<r) (hB:0≤B)
   {f:f4 n × ℝ→E} (hf:MemLp f (ofReal r) μ),
   (∫ q,‖f q‖^r ∂μ)≤B→(eLpNorm f (ofReal r) μ).toReal≤B^(1/r):=
  fun{E} _ {r B} hr _ {f} hf j3=>by
   have uL:((eLpNorm f (ofReal r) μ).toReal^r)^(1/r)=(eLpNorm f (ofReal r) μ).toReal:=by
    rw[← af ah,aw hr.ne',ay]
   rw[← uL,h8 hr hf]
   exact an (ao fun _=>o (l _) _) j3
    (by positivity)
 have sj:∀ m,MemLp (fun q=>jG (ws m q.1 q.2)) (ofReal 2) μ:=fun m=>io (hro m).2.1
 have Af:∀ m,MemLp (fun q=>jG (ws m q.1 q.2)) (ofReal p) μ:=fun m=>io (hro m).1.1
 have rb:∀ m,MemLp (uncurry (jU m)) (ofReal p) μ:=fun m=>(hro m).1.2.1
 let kP (m:ℕ) (q:f4 n × ℝ):f4 n:=gC p (M q) (du q.1 q.2+jU m q.1 q.2);have k8:∀ m,MemLp (kP m) (ofReal p') μ:=fun m=>kF _ (hdu.add (rb m))
 have nT:∀ m,(eLpNorm (kP m) (ofReal p') μ).toReal≤uR:=fun m =>
  sW hp nw (aF (by positivity) (ao fun _=>by dsimp only[Φ];positivity))
   (k8 m) (hdu.add (rb m)) (fun q=>(fc.op_struct hp h1 il (hMs q) _).2) (hro m).2.2.2.1
 have v3:gp Q':=jY.prod ap;have v4:gi Q':=hUb.prod (Metric.isBounded_Ioo gw gx);have:gh (Lp (f4 1) (ofReal (2/(2-1))) μ):=je (by norm_num) v3 v4
 have:gh (Lp (f4 1) (ofReal (p/(p-1))) μ):=je rN.le v3 v4;have:gh (Lp (f4 n) (ofReal (p/(p-1))) μ):=je rN.le v3 v4;have:gh (Lp (f4 n) (ofReal (p'/(p' - 1))) μ):=je (by rw[nv];exact hp.le) v3 v4
 have r8:0≤wm:=o (by positivity) _
 have mA:∀ m,(eLpNorm (fun q:f4 n × ℝ=>jG (ws m q.1 q.2)) (ofReal 2) μ).toReal≤wm:=fun m=>ln cu (by positivity) (sj m) (by simpa only [norm_toS1,aK,Y,cJ] using (hro m).2.2.1)
 obtain⟨nK,w1,hw1,s4,_,qK,_⟩:=fc.wk_compact (m:=1) (μ:=μ) fd r8 sj mA
 have xO:∀ m,(eLpNorm (fun q:f4 n × ℝ=>jG (ws m q.1 q.2))
   (ofReal p) μ).toReal≤Ft:=fun m=>by
  have hbm:(∫ q,‖jG (ws m q.1 q.2)‖^p ∂μ)≤Cp^p*((2:ℝ)^(p-1)*((4/c0)*mM+∫ q,‖du q.1 q.2‖^p ∂μ)):=by
   simpa only [norm_toS1,Y] using (hro m).2.2.2.2.2.1
  refine(ln gV (by positivity) (Af m) hbm).trans (a6 ?_)
  dsimp only[Ft,B1];rw[aD (o hCp.le p) (by positivity),← af hCp.le,aw gV.ne',ay]
 have vQ:∀ m,(eLpNorm (uncurry (jU m)) (ofReal p) μ).toReal≤B1:=fun m=>ln gV (by positivity) (rb m) (hro m).2.2.2.2.1
 have xk:0≤B1:=o (by positivity) _
 have BQ:0≤Ft:=aF hCp.le xk;have uH:0≤uR:=aF nw.le (o (by positivity) _)
 obtain⟨pS,wp1,hwp1,o9,_,tl,rC⟩:=fc.wk_compact (m:=1) (μ:=μ) hp
  BQ (fun k=>Af (nK k)) (fun k=>xO (nK k))
 obtain⟨sT,g0,oS,mT,_,wY,ud⟩:=fc.wk_compact (m:=n) (μ:=μ) hp
  xk (fun k=>rb (nK (pS k))) (fun k=>vQ (nK (pS k)))
 obtain⟨zL,kh,k9,ll,_,td,_⟩:=fc.wk_compact (m:=n) (μ:=μ) rN
  uH (fun k=>k8 (nK (pS (sT k)))) (fun k=>nT (nK (pS (sT k))))
 let σ (k:ℕ):ℕ:=nK (pS (sT (zL k)));have zx:go σ:=s4.comp (o9.comp (mT.comp ll));let w0 (x:f4 n) (t:ℝ):ℝ:=(w1 (x,t)).ofLp 0;let g (x:f4 n) (t:ℝ):f4 n:=g0 (x,t);have Bn:Continuous (fun v:f4 1=>v.ofLp 0):=(ey 0).comp (bK 2 _)
 have lm:MemLp (uncurry w0) 2 μ:=by
  have h0:MemLp (uncurry w0) (ofReal 2) μ :=
   g5 cu (Bn.comp_aestronglyMeasurable hw1.aestronglyMeasurable)
    ((int_rpow cu hw1).congr (ac _ fun q=>by
     simp[w0,uncurry,EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs]))
  simpa using h0
 have lF:∀ f:f4 n × ℝ→ℝ,MemLp f 2 μ →
   Tendsto (fun k=>∫ q,ws (σ k) q.1 q.2*f q ∂μ) atTop
    (nhds (∫ q,w0 q.1 q.2*f q ∂μ)):=fun f hf=>by
  have md:MemLp (fun q=>jG (f q)) (ofReal (2/(2-1))) μ:=by
   simpa [show(2:ℝ)/(2-1)=2 by norm_num] using io hf
  have h0:=(qK _ md).comp (o9.comp (mT.comp ll)).tendsto_atTop
  have he:∀ q,inner ℝ (w1 q) (jG (f q))=w0 q.1 q.2*f q:=fun q=>by
   simp[w0,jG,PiLp.inner_apply,mul_comm]
  simpa [dP,he] using h0
 have ub:∀ f:f4 n × ℝ→f4 n,MemLp f (ofReal p') μ →
   Tendsto (fun k=>∫ q,inner ℝ (jU (σ k) q.1 q.2) (f q) ∂μ) atTop
    (nhds (∫ q,inner ℝ (g q.1 q.2) (f q) ∂μ)):=fun f hf=>by
  simpa [dP,uncurry,g] using (wY f hf).comp ll.tendsto_atTop
 have lE:∀ f:f4 n × ℝ→f4 n,MemLp f (ofReal p) μ →
   Tendsto (fun k=>∫ q,inner ℝ (kP (σ k) q) (f q) ∂μ) atTop
    (nhds (∫ q,inner ℝ (kh q) (f q) ∂μ)):=fun f hf=>by
  refine td f ?_;rwa[nv]
 have pf:w1=ᵐ[μ] wp1:=by
  let uS (q:f4 n × ℝ):f4 1:=(1+‖w1 q-wp1 q‖)⁻¹•(w1 q-wp1 q)
  have sc:gl uS μ :=
   ((aestronglyMeasurable_const.add (hw1.aestronglyMeasurable.sub
    hwp1.aestronglyMeasurable).norm).aemeasurable.inv.aestronglyMeasurable).smul
    (hw1.aestronglyMeasurable.sub hwp1.aestronglyMeasurable)
  have sd:∀ q,‖uS q‖≤1:=fun q=>by
   have hd:0<1+‖w1 q-wp1 q‖:=by positivity
   rw[a4,ak (inv_nonneg.mpr hd.le),inv_mul_le_iff₀ hd];linarith
  have l1:=(qK uS (cD sc 1 (ac _ sd))).comp
   (o9.comp (mT.comp ll)).tendsto_atTop
  have l2:=(tl uS (cD sc 1 (ac _ sd))).comp
   (mT.comp ll).tendsto_atTop
  have heq:(∫ q,inner ℝ (w1 q-wp1 q) (uS q) ∂μ)=0:=by
   simp_rw[bC]
   rw[aJ (gO fd (by simpa [show(2:ℝ)/(2-1)=2 by norm_num] using hw1) (cD sc 1 (ac _ sd))).1
     (gO rN (by rwa[nv]) (cD sc 1 (ac _ sd))).1,
    b7 l1 l2,dl]
  have ku:∀ q,0 ≤ inner ℝ (w1 q-wp1 q) (uS q):=fun q=>by
   simp only[uS,aB,aT];positivity
  have hi:Integrable (fun q=>inner ℝ (w1 q-wp1 q) (uS q)) μ:=by
   simp_rw[bC]
   exact(gO fd (by simpa [show(2:ℝ)/(2-1)=2 by norm_num] using hw1)
    (cD sc 1 (ac _ sd))).1.sub
    (gO rN (by rwa[nv]) (cD sc 1 (ac _ sd))).1
  filter_upwards[(dT (fun q=>ku q) hi).mp heq] with q hq
  have sP:(1+‖w1 q-wp1 q‖)⁻¹*‖w1 q-wp1 q‖^2=0:=by
   simpa [uS,aB,aT] using hq.symm
  rcases mul_eq_zero.mp sP with h | h
  ·exfalso;exact inv_ne_zero (by positivity) h
  ·exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
 have rF:MemLp (uncurry w0) (ofReal p) μ :=
  g5 gV (Bn.comp_aestronglyMeasurable (hwp1.ae_eq pf.symm).aestronglyMeasurable)
   ((int_rpow gV (hwp1.ae_eq pf.symm)).congr (ac _ fun q=>by
    simp[w0,uncurry,EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs]))
 have nW:InLpW01p p U gw gx w0 g :=
  kX fc hp (fun k=>(hro (σ k)).1) rF oS
   (fun T=>by
    have he0:(fun q:f4 n × ℝ=>jG (w0 q.1 q.2))=ᵐ[μ] wp1 :=
     pf.mono fun q hq=>by
      ext i;fin_cases i
      simpa [jG,w0] using dJ (fun v:f4 1=>v.ofLp 0) hq
    have he:(io rF).toLp (fun q=>jG (w0 q.1 q.2))=hwp1.toLp wp1:=Lp.ext_iff.mpr (((io rF).coeFn_toLp.trans he0).trans hwp1.coeFn_toLp.symm)
    rw[he];exact(rC T).comp (mT.comp ll).tendsto_atTop)
   (fun T=>(ud T).comp ll.tendsto_atTop)
 have lC:Tendsto (fun k=>(gx-gw)/(((σ k+1:ℕ):ℝ))) atTop (nhds 0):=by
  have i8:Tendsto (fun m:ℕ=>(gx-gw)*(1/((m:ℝ)+1))) atTop
    (nhds ((gx-gw)*0)):=
   tendsto_const_nhds.mul (bX (𝕜:=ℝ))
  rw[cB] at i8;exact(i8.comp zx.tendsto_atTop).congr fun k=>by dsimp;push_cast;ring
 have wN:∀ φ:f4 n × ℝ→ℝ,ContDiff ℝ e φ→gj φ→tsupport φ⊆U×ˢIoo (gw-1) gx →
   ∫ q in Q',(- w0 q.1 q.2*partialT φ q+inner ℝ (kh q-F q.1 q.2) (spatialGrad φ q))=0:=nt hp hUb rj r8 (by positivity) lC lm
  (fun k=>(hro (σ k)).2.1) (fun k=>sj (σ k)) (fun k=>mA (σ k)) lF
  k9 (fun k=>k8 (σ k)) (fun k=>nT (σ k)) lE hF
  (fun k=>(hro (σ k)).2.2.2.2.2.2.1)
 let H0 (x:f4 n) (t:ℝ):f4 n:=kh (x,t)-F x t;have Cq:MemLp (uncurry H0) (ofReal p') μ:=k9.sub hF;obtain⟨wT,Ai,C0,nV,rD⟩:=fc.c0_rep hp hUo hUb (mX.trans mD) jF lm nW Cq wN;let ki (t:ℝ):ℝ:=max 0 (gX-t);have lY:Continuous ki:=continuous_const.max (continuous_const.sub aZ);have ng:∀ q∈Q',ki q.2≤gx-gw:=fun q hq=>fP rj.le (by linarith[hq.2.1,jF])
 have p3:∀ {E:Type} [f5 E] [f6 ℝ E] {r:ℝ},0<r→∀ (f:f4 n × ℝ→E),MemLp f (ofReal r) μ→MemLp (fun q=>ki q.2•f q) (ofReal r) μ:=fun{E} _ _ {r} hr f hf =>
  g5 hr ((lY.comp bh).aestronglyMeasurable.smul hf.aestronglyMeasurable)
   (((int_rpow hr hf).const_mul ((gx-gw)^r)).mono'
    (((lY.comp bh).aestronglyMeasurable.smul
     hf.aestronglyMeasurable).norm.aemeasurable.pow_const r).aestronglyMeasurable
    (bk (jY.prod ap) fun q hq=>by
     rw[ak (o (l _) _),a4,ak (a3 _ _),aD (a3 _ _) (l _)]
     exact aa (an (a3 _ _) (ng q hq) hr.le)
      (o (l _) _)))
 have vG:(1/2:ℝ)*(∫ q in Qb,(w0 q.1 q.2)^2)+(∫ q,ki q.2*inner ℝ (kh q-F q.1 q.2) (g q.1 q.2) ∂μ)=0:=lW hp jY jF lm nV k9 hF (g:=g) oS rD;clear rD tl rC ud
 have pu:∀ V:f4 n × ℝ→f4 n,MemLp V (ofReal p) μ →
   0≤∫ q,ki q.2*inner ℝ (kh q-gC p (M q) (du q.1 q.2+V q))
    (g q.1 q.2-V q) ∂μ:=fun V hV=>by
  let Ψ (q:f4 n × ℝ):f4 n:=gC p (M q) (du q.1 q.2+V q);have wv:MemLp Ψ (ofReal p') μ:=kF _ (hdu.add hV);let j7 (k:ℕ):ℝ:=(gx-gw)/(((σ k+1:ℕ):ℝ));have jN:Qb⊆Q':=dt fun t ht=>⟨ht.1,ht.2.trans jF⟩
  have mx:∀ (a:ℕ→f4 n × ℝ→f4 n) (b:f4 n × ℝ→f4 n)
    (a0:f4 n × ℝ→f4 n) (r:ℝ) (hr:1<r) (Ca:ℝ),0≤Ca →
    (∀ k,MemLp (a k) (ofReal (r/(r-1))) μ)→
    (∀ k,(eLpNorm (a k) (ofReal (r/(r-1))) μ).toReal≤Ca)→
    MemLp a0 (ofReal (r/(r-1))) μ →
    MemLp b (ofReal r) μ →
    (∀ f,MemLp f (ofReal r) μ →
     Tendsto (fun k=>∫ q,inner ℝ (a k q) (f q) ∂μ) atTop
      (nhds (∫ q,inner ℝ (a0 q) (f q) ∂μ)))→
    ∀ (nc:ℕ→ℝ→ℝ),(∀ k,Measurable (nc k))→(∀ k,∀ᵐ q ∂μ,|nc k q.2-ki q.2|≤j7 k)→
    Tendsto (fun k=>∫ q,nc k q.2*inner ℝ (a k q) (b q) ∂μ) atTop
     (nhds (∫ q,ki q.2*inner ℝ (a0 q) (b q) ∂μ)):=by
   intro a b a0 r hr Ca hCa ham oJ y3 hb hwk nc oC xH;have iO:0<r:=zero_lt_one.trans hr
   have i8:Tendsto (fun k=>∫ q,ki q.2*inner ℝ (a k q) (b q) ∂μ) atTop
     (nhds (∫ q,ki q.2*inner ℝ (a0 q) (b q) ∂μ)):=by
    simpa [aB] using hwk _ (p3 iO b hb)
   have kb:Tendsto (fun k=>∫ q,(nc k q.2-ki q.2)*inner ℝ (a k q) (b q) ∂μ)
     atTop (nhds 0):=
    squeeze_zero_norm (a:=fun k=>Ca*(j7 k*(eLpNorm b (ofReal r) μ).toReal)) (fun k=>by
     have oy:MemLp (fun q=>(nc k q.2-ki q.2)•b q) (ofReal r) μ :=
      g5 iO
       ((((oC k).comp bZ).sub
        (lY.comp bh).measurable).aestronglyMeasurable.smul
        hb.aestronglyMeasurable)
       (((int_rpow iO hb).const_mul (j7 k^r)).mono'
        (((((oC k).comp bZ).sub
         (lY.comp bh).measurable).aestronglyMeasurable.smul
         hb.aestronglyMeasurable).norm.aemeasurable.pow_const r).aestronglyMeasurable
        ((xH k).mono fun q hq=>by
         rw[ak (o (l _) _),a4,Y,aD (aN _) (l _)]
         exact aa
          (an (aN _) hq iO.le) (by positivity)))
     have F1:(eLpNorm (fun q=>(nc k q.2-ki q.2)•b q) (ofReal r) μ).toReal≤j7 k*(eLpNorm b (ofReal r) μ).toReal:=by
      have wr:0≤j7 k:=dx rj.le (by positivity)
      exact(ln iO (by positivity) oy
       ((dc (int_rpow iO oy) ((int_rpow iO hb).const_mul (j7 k^r))
        ((xH k).mono fun q hq=>by
         dsimp only;rw[a4,Y,aD (aN _) (l _)]
         exact aa (an (aN _) hq iO.le)
          (by positivity))).trans (a6 (al _ _)))).trans
       (a6 (by
        rw[aD (o wr _)
          (ao fun _=>o (l _) _),
         ← h8 iO hb,← af wr,
         ← af ah,
         aw iO.ne',ay,ay]))
     rw[Y];have heq_a:(∫ q,(nc k q.2-ki q.2)*inner ℝ (a k q) (b q) ∂μ)=∫ q,inner ℝ (a k q) ((nc k q.2-ki q.2)•b q) ∂μ:=aq (ac _ fun q=>(aB _ _ _).symm)
     rw[heq_a]
     exact(abs_integral_le_integral_abs.trans (gO hr (ham k) oy).2).trans
      (bL (oJ k) F1 ah hCa))
     (by
       have sM:Tendsto (fun k=>Ca*(j7 k*(eLpNorm b (ofReal r) μ).toReal))
         atTop (nhds (Ca*(0*(eLpNorm b (ofReal r) μ).toReal))):=
        tendsto_const_nhds.mul (lC.mul bw)
       rw[fh,cB] at sM;exact sM)
   have uM:=i8.add kb;rw[cv] at uM;refine uM.congr fun k=>?_
   have i1:Integrable (fun q=>ki q.2*inner ℝ (a k q) (b q)) μ:=by
    exact(gO hr (ham k) (p3 iO b hb)).1.congr
     (ac _ fun q=>aB _ _ _)
   have i2:Integrable (fun q=>(nc k q.2-ki q.2)*inner ℝ (a k q) (b q)) μ :=
    ((gO hr (ham k) hb).1.norm.const_mul (j7 k)).mono'
     ((((oC k).comp bZ).sub (lY.comp bh).measurable).aestronglyMeasurable.mul
      (gO hr (ham k) hb).1.aestronglyMeasurable)
     ((xH k).mono fun q hq=>by
      rw[Y,bU];exact aa hq (aN _))
   rw[← aP i1 i2];exact aq (ac _ fun q=>by ring)
  choose nc ry s7 rz z5 using fun k=>(hro (σ k)).2.2.2.2.2.2.2
  have Fx:=mx (fun k=>uncurry (jU (σ k))) (uncurry F - Ψ)
   (uncurry g) p' rN B1 (by positivity)
   (fun k=>by rw[nv];exact rb (σ k))
   (fun k=>by rw[nv];exact ln gV (by positivity) (rb (σ k)) (hro (σ k)).2.2.2.2.1)
   (by rw[nv];exact oS) (hF.sub wv) (fun f hf=>ub f hf) nc ry rz
  have zP:=mx (fun k=>kP (σ k)) V kh p hp uR (by positivity)
   (fun k=>k8 (σ k)) (fun k=>nT (σ k)) k9 hV lE nc ry rz
  have zO:Tendsto (fun k=>∫ q,nc k q.2*inner ℝ (Ψ q) (V q) ∂μ) atTop
    (nhds (∫ q,ki q.2*inner ℝ (Ψ q) (V q) ∂μ)):=
   mx (fun _=>Ψ) V Ψ p hp (eLpNorm Ψ (ofReal p') μ).toReal
    ah (fun _=>wv) (fun _=>le_rfl) wv hV
    (fun _ _=>bw) nc ry rz
  have Fw:Tendsto (fun k=>∫ q in Qb,(ws (σ k) q.1 q.2-w0 q.1 q.2)*w0 q.1 q.2)
    atTop (nhds 0):=by
   let qz (q:f4 n × ℝ):ℝ:=Qb.indicator (uncurry w0) q;have yu:MemLp qz 2 μ:=lm.indicator (jY.prod ap);have h0:=(lF qz yu).sub (bw (x:=∫ q,w0 q.1 q.2*qz q ∂μ));rw[dl] at h0;refine h0.congr fun k=>?_
   have rA:MemLp (uncurry (ws (σ k))) 2 μ:=by simpa using (hro (σ k)).2.1
   refine(aJ (rA.integrable_mul yu) (lm.integrable_mul yu)).symm.trans ?_
   rw[show μ=volume.restrict Q' from rfl,← aI (jY.prod ap),← aI (jY.prod ap)];congr 1;ext q;by_cases hq:q∈Qb
   ·rw[aH (jN hq),aH hq]
    change ws (σ k) q.1 q.2*qz q-w0 q.1 q.2*qz q=(ws (σ k) q.1 q.2-w0 q.1 q.2)*w0 q.1 q.2;dsimp only[qz];rw[aH hq,sub_mul];rfl
   ·rw[aC hq];by_cases sP:q∈Q'
    ·rw[aH sP]
     dsimp only[qz,uncurry,Pi.sub_apply,Pi.mul_apply];rw[aC hq,cB,cB,cY]
    ·rw[aC sP]
  have pv:=(((bw (x:=-(1/2:ℝ)*∫ q in Qb,(w0 q.1 q.2)^2)).sub
   Fw).add (lC.mul_const mM)).add (Fx.sub (zP.sub zO))
  clear mx Fx zP zO Fw qK lF wY ub td lE
  have AK:∀ k,0≤(-(1/2:ℝ)*(∫ q in Qb,(w0 q.1 q.2)^2) -
    (∫ q in Qb,(ws (σ k) q.1 q.2-w0 q.1 q.2)*w0 q.1 q.2)+j7 k*mM)+
    ((∫ q,nc k q.2*inner ℝ (jU (σ k) q.1 q.2) (F q.1 q.2 - Ψ q) ∂μ) -
     ((∫ q,nc k q.2*inner ℝ (kP (σ k) q) (V q) ∂μ) -
      (∫ q,nc k q.2*inner ℝ (Ψ q) (V q) ∂μ))):=fun k=>by
   have wz:=oB
    ((hro (σ k)).2.1.mono_measure (ar jN le_rfl))
    (lm.mono_measure (ar jN le_rfl))
   have z6:∀ᵐ q ∂μ,|nc k q.2|≤gx-gw+j7 k :=
    ((eventually_and.mpr ⟨rz k,bk (jY.prod ap) fun q hq=>ng q hq⟩).mono
     fun q ⟨i8,kb⟩=>by
      rw[ba (s7 k q.2)];linarith[(abs_le.mp i8).2,kb])
   clear pf rF nW s4 o9 mT ll zx
   have DH:0≤∫ q,nc k q.2*inner ℝ (kP (σ k) q - Ψ q) (jU (σ k) q.1 q.2-V q) ∂μ :=
    ao fun q=>aF (s7 k q.2)
     (by
       have hm0:=fc.op_mono hp h1 il (hMs q) (du q.1 q.2+jU (σ k) q.1 q.2) (du q.1 q.2+V q)
       simpa only [kP,Ψ,add_sub_add_left_eq_sub] using hm0)
   have EA:(∫ q,nc k q.2*inner ℝ (kP (σ k) q - Ψ q) (jU (σ k) q.1 q.2-V q) ∂μ)=(∫ q,nc k q.2*inner ℝ (kP (σ k) q-F q.1 q.2) (jU (σ k) q.1 q.2) ∂μ)+(∫ q,nc k q.2*inner ℝ (jU (σ k) q.1 q.2) (F q.1 q.2 - Ψ q) ∂μ) -
     ((∫ q,nc k q.2*inner ℝ (kP (σ k) q) (V q) ∂μ) -
      (∫ q,nc k q.2*inner ℝ (Ψ q) (V q) ∂μ)):=
    kH hp (ry k) z6 (k8 (σ k)) hF wv (rb (σ k)) hV
   have hkd:(1/2:ℝ)*(∫ q in Qb,(ws (σ k) q.1 q.2)^2)+(∫ q,nc k q.2*inner ℝ (kP (σ k) q-F q.1 q.2) (jU (σ k) q.1 q.2) ∂μ)≤j7 k*mM:=z5 k;have DC:-(1/2:ℝ)*(∫ q in Qb,(w0 q.1 q.2)^2)=-((1/2:ℝ)*∫ q in Qb,(w0 q.1 q.2)^2):=fJ _ _;dsimp only[uncurry] at wz;rw[DC];linarith[hkd,EA,DH,wz]
  have pz:=eg pv AK;simp only[cY,fh,cv] at pz
  have u7:∀ᵐ q ∂μ,|ki q.2|≤gx-gw :=
   bk (jY.prod ap) fun q hq=>by
    rw[ba (a3 _ _)];exact ng q hq
  have AB:(∫ q,ki q.2*inner ℝ (kh q - Ψ q) (g q.1 q.2-V q) ∂μ)=(∫ q,ki q.2*inner ℝ (kh q-F q.1 q.2) (g q.1 q.2) ∂μ)+(∫ q,ki q.2*inner ℝ (g q.1 q.2) (F q.1 q.2 - Ψ q) ∂μ) -
    ((∫ q,ki q.2*inner ℝ (kh q) (V q) ∂μ)-(∫ q,ki q.2*inner ℝ (Ψ q) (V q) ∂μ)):=
   kH hp lY.measurable u7 k9 hF wv oS hV
  have A5:0≤-(1/2:ℝ)*(∫ q in Qb,(w0 q.1 q.2)^2)+
    ((∫ q,ki q.2*inner ℝ (g q.1 q.2) (F q.1 q.2 - Ψ q) ∂μ) -
     ((∫ q,ki q.2*inner ℝ (kh q) (V q) ∂μ) -
      (∫ q,ki q.2*inner ℝ (Ψ q) (V q) ∂μ))):=pz
  have DD:-(1/2:ℝ)*(∫ q in Qb,(w0 q.1 q.2)^2)=-((1/2:ℝ)*∫ q in Qb,(w0 q.1 q.2)^2):=fJ _ _;rw[DD] at A5;linarith[vG,AB,A5]
 have xK:kh=ᵐ[f3 Qb] fun q=>gC p (M q) (du q.1 q.2+g q.1 q.2):=nP fc hp h1 il jY rj jF mj hMs hdu oS k9 (fun hv=>kF _ hv) pu
 have Co:Q⊆Qb:=dt fun t ht=>⟨ht.1,ht.2.trans mD⟩
 have oK:Q⊆Q':=dt fun t ht=>⟨ht.1,ht.2.trans (mD.trans jF)⟩
 have ot:Icc gw gK⊆Icc gw gX:=fun t ht=>⟨ht.1,ht.2.trans mD.le⟩
 refine⟨wT,g,
  ⟨fun t ht=>Ai.1 t (ot ht),fun t ht ε iH =>
   let⟨δ,gG,hd⟩:=Ai.2 t (ot ht) ε iH
   ⟨δ,gG,fun s hs sl=>hd s (ot hs) sl⟩⟩,
  C0,
  ⟨(nW.1.mono_measure (ar oK le_rfl)).ae_eq
    ((nV.filter_mono (fL (ar Co le_rfl))).symm),
   nW.2.1.mono_measure (ar oK le_rfl),
   by
     filter_upwards[nW.2.2.filter_mono (fL (ar
      (show Ioo gw gK⊆Ioo gw gx from fun t ht=>⟨ht.1,ht.2.trans (mD.trans jF)⟩) le_rfl)),
      hD (nV.filter_mono (fL (ar Co le_rfl)))]
      with t i8 kb
     exact fc.w0_congr i8 (kb.mono fun x hx=>hx.symm) (EventuallyEq.refl _ _)⟩,
  fun φ it hY ma=>?_⟩
 have CG:tsupport φ⊆U×ˢIoo (gw-1) gx:=ma.trans fun q hq=>⟨hq.1,by linarith[hq.2.1],hq.2.2.trans (mD.trans jF)⟩
 have h0:=wN φ it hY CG
 have sk:∀ q∈Q',q∉Q→partialT φ q=0∧spatialGrad φ q=0:=fun q _ hnq=>by
  have qX:q∉tsupport φ:=fun hm=>hnq (ma hm)
  have lV:φ =ᶠ[nhds q] 0 :=
   Eventually.mono ((isOpen_compl_iff.mpr (bq φ)).mem_nhds qX)
    fun _ hz=>ai hz
  exact⟨by simp[partialT,lV.fderiv_eq],by ext i;simp[spatialGrad,lV.fderiv_eq]⟩
 have Dr:(∫ q in Q,(- w0 q.1 q.2*partialT φ q+inner ℝ (kh q-F q.1 q.2) (spatialGrad φ q)))=0:=by
  rw[← h0,← aI (jY.prod ap),← aI (jY.prod ap)];congr 1;ext q;by_cases hq:q∈Q
  ·rw[aH hq,aH (oK hq)]
  ·rw[aC hq];by_cases sP:q∈Q'
   ·rw[aH sP,(sk q sP hq).1,(sk q sP hq).2,cB,inner_zero_right,cv]
   ·rw[aC sP]
 rw[← Dr];refine aq ?_
 filter_upwards[nV.filter_mono (fL (ar Co le_rfl)),xK.filter_mono (fL (ar Co le_rfl))] with q hwq zZ
 dsimp only[uncurry] at hwq zZ ⊢;rw[hwq,zZ]
lemma ly {n:ℕ} {μ:Measure (f4 n × ℝ)}
  {F:(f4 n × ℝ) × f4 n→f4 n} (hF:Continuous F)
  {v:f4 n × ℝ→f4 n} (hv:gl v μ):
  gl (fun q=>F (q,v q)) μ :=
 hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hv)
lemma o0 {n:ℕ} {p:ℝ} (hp:1<p) {Q:Set (f4 n × ℝ)}
  {u w:f4 n→ℝ→ℝ} {F A0:f4 n × ℝ→f4 n} {φ:f4 n × ℝ→ℝ}
  (hu:MemLp (uncurry u) (ofReal p) (f3 Q))
  (hw:MemLp (uncurry w) (ofReal p) (f3 Q))
  (hF:MemLp F (ofReal (p/(p-1))) (f3 Q))
  (hA0:MemLp A0 (ofReal (p/(p-1))) (f3 Q))
  (oG:MemLp (partialT φ) (ofReal (p/(p-1))) (f3 Q))
  (hsg:MemLp (spatialGrad φ) (ofReal p) (f3 Q))
  (Dd:(∫ q in Q,-u q.1 q.2*partialT φ q+inner ℝ (F q) (spatialGrad φ q))=0)
  (hw0:(∫ q in Q,-w q.1 q.2*partialT φ q+inner ℝ (A0 q-F q) (spatialGrad φ q))=0):
  (∫ q in Q,-(u q.1 q.2+w q.1 q.2)*partialT φ q+inner ℝ (A0 q) (spatialGrad φ q))=0:=by
 have iu:Integrable (fun q=>-u q.1 q.2*partialT φ q+inner ℝ (F q) (spatialGrad φ q)) (volume.restrict Q):=
  ((iM hp hu oG).neg.congr (ac _ fun q=>by
   dsimp only[Pi.neg_apply,uncurry];ring)).add (gO hp hF hsg).1
 have iw:Integrable (fun q=>-w q.1 q.2*partialT φ q+inner ℝ (A0 q-F q) (spatialGrad φ q)) (volume.restrict Q):=
  ((iM hp hw oG).neg.congr (ac _ fun q=>by
   dsimp only[Pi.neg_apply,uncurry];ring)).add (gO hp (hA0.sub hF) hsg).1
 have h0:=(aP iu iw).trans (by rw[Dd,hw0,cv])
 rw[← h0];refine aq (ac _ fun q=>?_)
 simp only[bC];ring
lemma l6 {n:ℕ} {p C1:ℝ} (hp:1<p) (hC1:0≤C1)
  {S:Set (f4 n × ℝ)} {Ak:f4 n→ℝ→f4 n→f4 n}
  {Mk:f4 n × ℝ→f4 n →L[ℝ] f4 n}
  (oj:Continuous (fun q:(f4 n × ℝ) × f4 n=>gC p (Mk q.1) q.2))
  (heq:∀ x t ζ,Ak x t ζ=gC p (Mk (x,t)) ζ)
  (t9:∀ q:f4 n × ℝ,∀ ζ:f4 n,‖Ak q.1 q.2 ζ‖≤C1*‖ζ‖^(p-1))
  {v:f4 n × ℝ→f4 n} (hv:MemLp v (ofReal p) (f3 S)):
  MemLp (fun q=>Ak q.1 q.2 (v q)) (ofReal (p/(p-1))) (f3 S):=by
 have gV:0<p:=zero_lt_one.trans hp;have hE:0<p/(p-1):=c8 gV (sub_pos.mpr hp)
 have j5:gl (fun q:f4 n × ℝ=>Ak q.1 q.2 (v q))
   (volume.restrict S):=
  (ly oj hv.aestronglyMeasurable).congr
   (ac _ fun q=>(heq q.1 q.2 (v q)).symm)
 exact g5 hE j5 (((int_rpow gV hv).const_mul (C1^(p/(p-1)))).mono'
  (j5.norm.aemeasurable.pow_const _).aestronglyMeasurable (ac _ fun q=>by
   rw[ak (o (l _) _)]
   exact(an (l _) (t9 q (v q)) hE.le).trans
    (a6 (by
     rw[aD hC1 (by positivity),← af (l _),
     bb p (sub_pos.mpr hp).ne']))))
theorem main_proof (fc:∀ n,kt n):
  ∀ (n:ℕ),1≤n →
  ∀ (p gS gU:ℝ),1<p→0<gS→gS≤gU →
  ∃ uN xr:ℝ,0<uN∧uN≤xr ∧
  ∀ (Ω:Set (f4 n)),IsOpen Ω →
  ∀ (T:ℝ),0<T →
  ∀ (A:f4 n→ℝ→f4 n→f4 n),HasPStructure p gS gU Ω 0 T A →
  ∀ (u:f4 n→ℝ→ℝ) (du:f4 n→ℝ→f4 n),InC0L2 Ω (Ioo 0 T) u→InLpW1p p Ω 0 T u du→IsParabolicWeakSol Ω 0 T A u du →
  ∀ (U:Set (f4 n)),IsOpen U→U.Nonempty→gi U→closure U⊆Ω →
  ∀ (gw gK:ℝ),0<gw→gw<gK→gK<T →
  ∃ (g7:ℕ→f4 n→ℝ→f4 n→f4 n)
   (gH:ℕ→f4 n→ℝ→ℝ) (g4:ℕ→f4 n→ℝ→f4 n),
   (∀ k:ℕ,HasPStructure p uN xr Ω 0 T (g7 k)∧gv p (g7 k)∧gu p U gw gK (g7 k) u du (gH k) (g4 k)∧
    ∀ (v:f4 n→ℝ→ℝ) (dv:f4 n→ℝ→f4 n),gu p U gw gK (g7 k) u du v dv →
     (∀ t∈Icc gw gK,(fun x=>v x t)=ᵐ[f3 U] (fun x=>gH k x t))∧
      uncurry dv=ᵐ[volume.restrict (U×ˢIoo gw gK)]
       uncurry (g4 k))∧
   (∀ ε:ℝ,0<ε→∃ K:ℕ,∀ k:ℕ,K≤k→∀ t∈Icc gw gK,eLpNorm (fun x=>gH k x t-u x t) 2 (f3 U)<ofReal ε)∧
   Tendsto (fun k:ℕ =>
    eLpNorm (uncurry (fun x t=>gH k x t-u x t))
     (ofReal p) (volume.restrict (U×ˢIoo gw gK))) atTop (nhds 0)∧
   Tendsto (fun k:ℕ =>
    eLpNorm (uncurry (fun x t=>g4 k x t-du x t))
     (ofReal p) (volume.restrict (U×ˢIoo gw gK))) atTop (nhds 0):=by
 intro n hn p gS gU hp ip hC;let c:=fc n;obtain⟨h1,il,rn,hC'⟩:=c.c01 p gS gU hp ip hC;refine⟨c.c0P p gS gU,c.c1P p gS gU,rn,hC',?_⟩
 intro Ω p4 T _ A xn u du wC tv tw U hUo _ hUb EM gw gK tx mX ht2T;have gV:0<p:=zero_lt_one.trans hp;set p':ℝ:=p/(p-1);have iI:p.HolderConjugate p':=iN hp;have hE:0<p':=iI.symm.pos;set gA:ℝ:=c.lamLo p gS gU;set gz:ℝ:=c.lamHi p gS gU;have h2:0<gz:=h1.trans_le il;have sG:U⊆Ω:=subset_closure.trans EM;set gX:ℝ:=gK+(T-gK)/3;set gx:ℝ:=gK+2*(T-gK)/3;have mD:gK<gX:=by dsimp[gX];linarith
 have jF:gX<gx:=by dsimp[gX,gx];linarith
 have Di:gx<T:=by dsimp[gx];linarith
 let Q:Set (f4 n × ℝ):=U×ˢIoo gw gK;let Q':Set (f4 n × ℝ):=U×ˢIoo gw gx;have oK:Q⊆Q':=dt fun t ht=>⟨ht.1,ht.2.trans (mD.trans jF)⟩
 have oo:Q'⊆Ω×ˢIoo 0 T:=fun q hq=>⟨sG hq.1,tx.trans hq.2.1,hq.2.2.trans Di⟩
 have y5:Q⊆Ω×ˢIoo 0 T:=oK.trans oo;have BD:gp Q':=hUo.measurableSet.prod ap
 have ri:volume Q'<⊤:=by
  rw[bF,cF];exact b0 hUb.measure_lt_top (by simp[Real.volume_Ioo])
 let F (x:f4 n) (t:ℝ):f4 n:=A x t (du x t);have oV:MemLp (uncurry du) (ofReal p) (f3 Q'):=tv.2.1.mono_measure (ar oo le_rfl);have pI:gl (uncurry F) (volume.restrict Q'):=tw.1.mono_measure (ar oo le_rfl)
 have wc:MemLp (uncurry F) (ofReal p') (f3 Q'):=
  g5 hE pI (((int_rpow gV oV).const_mul (gU^p')).mono'
   (pI.norm.aemeasurable.pow_const p').aestronglyMeasurable
   (bk BD fun q hq=>by
    rw[ak (o (l _) _)]
    exact(an (l _)
     (xn q.1 (oo hq).1 q.2 (oo hq).2 _).2 hE.le).trans (a6 (by
     dsimp only[uncurry];rw[aD (ip.le.trans hC) (by positivity),← af (l _),show(p-1)*p'=p from bb p (by linarith)]))))
 obtain⟨g7,jf,hAM,zd⟩:=c.approx hp ip hC BD ri pI oV
  fun q hq=>xn q.1 (oo hq).1 q.2 (oo hq).2 (du q.1 q.2)
 choose wk gk hwk using fun k=>kz c hn hp h1 il hUo hUb mX mD jF
  (hAM k).1.continuous (hAM k).2.1 oV wc
 let gH (k:ℕ) (x:f4 n) (t:ℝ):ℝ:=u x t+wk k x t;let g4 (k:ℕ) (x:f4 n) (t:ℝ):f4 n:=du x t+gk k x t;have ot:Icc gw gK⊆Ioo 0 T:=fun t ht=>⟨tx.trans_le ht.1,ht.2.trans_lt ht2T⟩
 have pl:InC0L2 U (Icc gw gK) u :=
  ⟨fun t ht=>(wC.1 t (ot ht)).mono_measure (ar sG le_rfl),
   fun t ht ε iH=>let⟨δ,gG,hd⟩:=wC.2 t (ot ht) ε iH
    ⟨δ,gG,fun s hs sl=>(eLpNorm_mono_measure _
     (ar sG le_rfl)).trans_lt (hd s (ot hs) sl)⟩⟩
 have jk:∀ (k:ℕ) (v:f4 n × ℝ→f4 n),MemLp v (ofReal p) (f3 Q)→MemLp (fun q=>g7 k q.1 q.2 (v q)) (ofReal p') (f3 Q):=
  fun k v hv=>by
   have j5:gl (fun q:f4 n × ℝ=>g7 k q.1 q.2 (v q))
     (volume.restrict Q):=by
    have y3:gl (fun q:f4 n × ℝ=>gC p (jf k q) (v q)) (volume.restrict Q):=ly (c.op_cont hp h1 il (hAM k).1.continuous (hAM k).2.1) hv.aestronglyMeasurable
    exact y3.congr (ac _ fun q=>((hAM k).2.2.1 q.1 q.2 (v q)).symm)
   exact g5 hE j5 (((int_rpow gV hv).const_mul ((c.c1P p gS gU)^p')).mono'
    (j5.norm.aemeasurable.pow_const p').aestronglyMeasurable (ac _ fun q=>by
     rw[ak (o (l _) _)]
     exact(an (l _) ((hAM k).2.2.2.2 q.1 q.2 (v q)).2 hE.le).trans
      (a6 (by
       rw[aD (rn.le.trans hC') (by positivity),
       ← af (l _),
       show(p-1)*p'=p from bb p (by linarith)]))))
 have lo:∀ k,gu p U gw gK (g7 k) u du (gH k) (g4 k):=fun k=>by
  obtain⟨hwc,hw0,hww,hwpde⟩:=hwk k
  have Eu:InC0L2 U (Icc gw gK) (gH k):=
   ⟨fun t ht=>(pl.1 t ht).add (hwc.1 t ht),fun t ht ε iH=>by
    obtain⟨hO,gL,od⟩:=pl.2 t ht (ε/2) (b5 iH);obtain⟨hX,gN,oc⟩:=hwc.2 t ht (ε/2) (b5 iH);refine⟨min hO hX,da gL gN,fun s hs sl=>?_⟩
    have heq:(fun x=>gH k x s-gH k x t)=(fun x=>u x s-u x t)+fun x=>wk k x s-wk k x t:=by ext x;dsimp[gH];ring
    rw[heq]
    refine(bl ((pl.1 s hs).sub (pl.1 t ht)).aestronglyMeasurable
     ((hwc.1 s hs).sub (hwc.1 t ht)).aestronglyMeasurable b6).trans_lt ?_
    refine(bM (od s hs (sl.trans_le (a7 _ _))) (oc s hs (sl.trans_le (a5 _ _)))).trans_eq ?_
    rw[← bx (by positivity) (by positivity),add_halves]⟩
  have B8:MemLp (uncurry u) (ofReal p) (f3 Q):=tv.1.mono_measure (ar y5 le_rfl);have oI:MemLp (uncurry du) (ofReal p) (f3 Q):=oV.mono_measure (ar oK le_rfl)
  have xV:InLpW1p p U gw gK (gH k) (g4 k):=by
   refine⟨B8.add hww.1,oI.add hww.2.1,?_⟩
   have Ap:Integrable (fun q:f4 n × ℝ=>‖u q.1 q.2‖^p)
     ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=by
    rw[ag U _];exact int_rpow gV B8
   have yP:Integrable (fun q:f4 n × ℝ=>‖du q.1 q.2‖^p)
     ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=by
    rw[ag U _];exact int_rpow gV oI
   have Aq:gl (uncurry u)
     ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=by
    rw[ag U _];exact B8.aestronglyMeasurable
   have yQ:gl (uncurry du)
     ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=by
    rw[ag U _];exact oI.aestronglyMeasurable
   filter_upwards[tv.2.2.filter_mono (fL (ar
    (show Ioo gw gK⊆Ioo 0 T from fun t ht=>⟨tx.trans ht.1,ht.2.trans ht2T⟩) le_rfl)),hww.2.2,
    Ap.prod_left_ae,yP.prod_left_ae,Aq.prodMk_right,yQ.prodMk_right]
    with t hut hwt hupi hdupi humi hdumi
   intro φ it hY jA i;have CZ:=c.w0_weak hp hUo hwt φ it hY jA i
   have Db:(∫ x in U,u x t*(gradX φ x).ofLp i)=- ∫ x in U,(du x t).ofLp i*φ x:=by
    have h0:=hut φ it hY (jA.trans sG) i
    have uL:(∫ x in U,u x t*(gradX φ x).ofLp i)=∫ x in Ω,u x t*(gradX φ x).ofLp i:=by
     rw[← aI hUo.measurableSet,← aI p4.measurableSet];congr 1;ext x;by_cases hx:x∈U
     ·simp[hx,sG hx]
     ·have qX:x∉tsupport φ:=fun hm=>hx (jA hm)
      have lV:φ =ᶠ[nhds x] 0 :=
       Eventually.mono ((isOpen_compl_iff.mpr (bq φ)).mem_nhds qX)
        fun _ hz=>ai hz
      by_cases xL:x∈Ω <;> simp[hx,xL,gradX,lV.fderiv_eq]
    have uI:(∫ x in U,(du x t).ofLp i*φ x)=∫ x in Ω,(du x t).ofLp i*φ x:=by
     rw[← aI hUo.measurableSet,← aI p4.measurableSet];congr 1;ext x;by_cases hx:x∈U
     ·simp[hx,sG hx]
     ·by_cases xL:x∈Ω <;> simp[hx,xL,image_eq_zero_of_notMem_tsupport fun hm=>hx (jA hm)]
    rw[uL,uI,h0]
   have hci:Continuous fun x=>(gradX φ x).ofLp i :=
    (ey i).comp ((bD 2 _).comp (cd fun j=>(it.continuous_fderiv (by simp)).clm_apply aS) |>
     (bK 2 _).comp)
   have hki:gj fun x=>(gradX φ x).ofLp i :=
    ax hY.isCompact fun x hx=>by
     by_contra qX;exact hx (by
     have lV:φ =ᶠ[nhds x] 0 :=
      Eventually.mono ((isOpen_compl_iff.mpr (bq φ)).mem_nhds qX)
       fun _ hz=>ai hz
     simp[gradX,lV.fderiv_eq])
   have wX:MemLp (fun x=>(gradX φ x).ofLp i) (ofReal p') (f3 U):=(hci.memLp_of_hasCompactSupport hki).restrict U
   have wq:MemLp φ (ofReal p') (f3 U):=(it.continuous.memLp_of_hasCompactSupport hY).restrict U;have qe:∀ g:f4 n→ℝ,MemLp g (ofReal p) (f3 U)→∀ ψ:f4 n→ℝ,MemLp ψ (ofReal p') (f3 U)→Integrable (fun x=>g x*ψ x) (volume.restrict U):=fun g hg ψ lk=>iM hp hg lk
   have xb:Continuous fun v:f4 n=>v.ofLp i:=(ey i).comp (bK 2 _)
   have w9:∀ dg:f4 n→f4 n,MemLp dg (ofReal p) (f3 U)→MemLp (fun x=>(dg x).ofLp i) (ofReal p) (f3 U):=fun dg hdg =>
    g5 gV (xb.comp_aestronglyMeasurable hdg.aestronglyMeasurable)
     ((int_rpow gV hdg).mono'
      ((xb.comp_aestronglyMeasurable hdg.aestronglyMeasurable).norm.aemeasurable.pow_const
       p).aestronglyMeasurable
      (ac _ fun x=>by
       rw[ak (o (l _) _)];exact an (l _) (cy (dg x) i) gV.le))
   have Ao:=qe _ (g5 gV humi hupi) _ wX;have yO:=qe _ (w9 _ (g5 gV hdumi hdupi)) _ wq;simp_rw[gH,g4,add_mul,PiLp.add_apply,add_mul]
   have e1:=aP Ao (qe _ hwt.1 _ wX);have e2:=aP yO (qe _ (w9 _ hwt.2.1) _ wq);have Fq:(∫ x in U,u x t*(gradX φ x).ofLp i+wk k x t*(gradX φ x).ofLp i)=(∫ x in U,u x t*(gradX φ x).ofLp i)+∫ x in U,wk k x t*(gradX φ x).ofLp i:=e1;have Fp:(∫ x in U,(du x t).ofLp i*φ x+(gk k x t).ofLp i*φ x)=(∫ x in U,(du x t).ofLp i*φ x)+∫ x in U,(gk k x t).ofLp i*φ x:=e2;rw[Fq,Fp,Db,CZ];ring
  have AG:IsParabolicWeakSol U gw gK (g7 k) (gH k) (g4 k):=by
   refine⟨(jk k _ xV.2.1).aestronglyMeasurable,fun φ it hY ma=>?_⟩
   have Dd:(∫ q in Q,(- u q.1 q.2*partialT φ q+inner ℝ (F q.1 q.2) (spatialGrad φ q)))=0:=by
    rw[← tw.2 φ it hY (ma.trans y5),← aI (hUo.measurableSet.prod ap),← aI (p4.measurableSet.prod ap)];congr 1;ext q;by_cases hq:q∈Q
    ·rw[aH hq,aH (y5 hq)]
    ·rw[aC hq]
     by_cases sP:q∈Ω×ˢIoo 0 T
     ·have qX:q∉tsupport φ:=fun hm=>hq (ma hm)
      have lV:φ =ᶠ[nhds q] 0:=Eventually.mono ((isOpen_compl_iff.mpr (bq φ)).mem_nhds qX) fun _ hz=>ai hz
      have Dn:spatialGrad φ q=0:=by ext i;simp[spatialGrad,lV.fderiv_eq]
      have Dw:partialT φ q=0:=by simp[partialT,lV.fderiv_eq]
      rw[aH sP,Dn,Dw];simp
     ·rw[aC sP]
   have C3:=hwpde φ it hY ma;have qT:Continuous (partialT φ):=(it.continuous_fderiv (by simp)).clm_apply aS
   have su:gj (partialT φ):=
    ax hY.isCompact fun q hq=>by
     by_contra qX;exact hq (by
     have lV:φ =ᶠ[nhds q] 0 :=
      Eventually.mono ((isOpen_compl_iff.mpr (bq φ)).mem_nhds qX)
       fun _ hz=>ai hz
     simp[partialT,lV.fderiv_eq])
   have qc:Continuous (spatialGrad φ):=
    (bD 2 _).comp (cd fun i=>(it.continuous_fderiv (by simp)).clm_apply aS)
   have sr:gj (spatialGrad φ):=
    ax hY.isCompact fun q hq=>by
     by_contra qX;exact hq (by
     have lV:φ =ᶠ[nhds q] 0 :=
      Eventually.mono ((isOpen_compl_iff.mpr (bq φ)).mem_nhds qX)
       fun _ hz=>ai hz
     ext i;simp[spatialGrad,lV.fderiv_eq])
   have qS:MemLp (partialT φ) (ofReal p') (f3 Q):=(qT.memLp_of_hasCompactSupport (p:=ofReal p') su).restrict Q;have mb:MemLp (spatialGrad φ) (ofReal p) (f3 Q):=(qc.memLp_of_hasCompactSupport (p:=ofReal p) sr).restrict Q;have ze:MemLp (uncurry F) (ofReal p') (f3 Q):=wc.mono_measure (ar oK le_rfl);have Fe:=jk k (uncurry (g4 k)) xV.2.1
   have Fh:MemLp (fun q=>gC p (jf k q) (du q.1 q.2+gk k q.1 q.2))
     (ofReal p') (volume.restrict Q):=
    Fe.ae_eq (ac _ fun q=>(hAM k).2.2.1 q.1 q.2 _)
   have Ad:=o0 hp B8 hww.1 ze Fh qS mb Dd C3;rw[← Ad];refine aq (ac _ fun q=>?_)
   simp only[gH,g4,(hAM k).2.2.1]
  exact⟨Eu,xV,AG,hw0.mono fun x hx=>by
   dsimp only[gH];rw[show wk k x gw=0 from hx,cv],
   by simpa only [gH,g4,cr] using hww⟩
 have vf:∀ k v dv,gu p U gw gK (g7 k) u du v dv →
   (∀ t∈Icc gw gK,(fun x=>v x t)=ᵐ[f3 U] (fun x=>gH k x t))∧uncurry dv=ᵐ[f3 Q] uncurry (g4 k):=by
  intro k v dv hv;have hk:=lo k;let z (x:f4 n) (t:ℝ):ℝ:=v x t-gH k x t;let dz (x:f4 n) (t:ℝ):f4 n:=dv x t-g4 k x t;let H (x:f4 n) (t:ℝ):f4 n:=g7 k x t (dv x t)-g7 k x t (g4 k x t)
  have B6:InC0L2 U (Icc gw gK) z :=
   ⟨fun t ht=>(hv.1.1 t ht).sub (hk.1.1 t ht),fun t ht ε iH=>by
    obtain⟨hO,gL,od⟩:=hv.1.2 t ht (ε/2) (b5 iH);obtain⟨hX,gN,oc⟩:=hk.1.2 t ht (ε/2) (b5 iH);refine⟨min hO hX,da gL gN,fun s hs sl=>?_⟩
    rw[show(fun x=>z x s-z x t)=(fun x=>v x s-v x t) -
     fun x=>gH k x s-gH k x t by ext x;dsimp[z];ring]
    exact(eLpNorm_sub_le ((hv.1.1 s hs).sub (hv.1.1 t ht)).aestronglyMeasurable
     ((hk.1.1 s hs).sub (hk.1.1 t ht)).aestronglyMeasurable b6).trans_lt
     ((bM (od s hs (sl.trans_le (a7 _ _))) (oc s hs (sl.trans_le (a5 _ _)))).trans_eq
      (by rw[← bx (by positivity) (by positivity),add_halves]))⟩
  have sL:InLpW01p p U gw gK z dz :=
   ⟨hv.2.2.2.2.1.sub hk.2.2.2.2.1 |> fun hm=>hm.ae_eq (ac _ fun q=>by
     dsimp[uncurry,z];ring),
    (hv.2.2.2.2.2.1.sub hk.2.2.2.2.2.1).ae_eq (ac _ fun q=>by
     simp[uncurry,dz]),
    by
     filter_upwards[hv.2.2.2.2.2.2,hk.2.2.2.2.2.2] with t i8 kb
     exact c.w0_congr (c.w0_add hp i8 (c.w0_smul (-1) hp kb))
      (ac _ fun x=>by dsimp[z];ring)
      (ac _ fun x=>by simp[dz,sub_eq_add_neg])⟩
  have pQ:MemLp (uncurry H) (ofReal p') (f3 Q):=(jk k _ hv.2.1.2.1).sub (jk k _ hk.2.1.2.1)
  have Aa:∀ φ,ContDiff ℝ e φ→gj φ→tsupport φ⊆Q→∫ q in Q,(- z q.1 q.2*partialT φ q+inner ℝ (H q.1 q.2) (spatialGrad φ q))=0:=by
   intro φ it hY ma
   have qS:MemLp (partialT φ) (ofReal p') (f3 Q):=
    (((it.continuous_fderiv (by simp)).clm_apply aS).memLp_of_hasCompactSupport
     (ax hY.isCompact fun q hq=>by
      by_contra qX;exact hq (by
      have lV:φ =ᶠ[nhds q] 0:=Eventually.mono
       ((isOpen_compl_iff.mpr (bq φ)).mem_nhds qX)
       fun _ hz=>ai hz
      simp[lV.fderiv_eq]))).restrict Q
   have mb:MemLp (spatialGrad φ) (ofReal p) (f3 Q):=
    (((bD 2 _).comp (cd fun i=>(it.continuous_fderiv (by simp)).clm_apply aS)).memLp_of_hasCompactSupport
     (ax hY.isCompact fun q hq=>by
      by_contra qX;exact hq (by
      have lV:φ =ᶠ[nhds q] 0:=Eventually.mono
       ((isOpen_compl_iff.mpr (bq φ)).mem_nhds qX)
       fun _ hz=>ai hz
      ext i;simp[spatialGrad,lV.fderiv_eq]))).restrict Q
   have i1:Integrable (fun q=>- v q.1 q.2*partialT φ q+inner ℝ (g7 k q.1 q.2 (dv q.1 q.2)) (spatialGrad φ q)) (volume.restrict Q):=
    ((iM hp hv.2.1.1 qS).neg.congr (ac _ fun q=>by
     dsimp only[Pi.neg_apply,uncurry];ring)).add
     (gO hp (jk k _ hv.2.1.2.1) mb).1
   have i2:Integrable (fun q=>- gH k q.1 q.2*partialT φ q+inner ℝ (g7 k q.1 q.2 (g4 k q.1 q.2)) (spatialGrad φ q)) (volume.restrict Q):=
    ((iM hp hk.2.1.1 qS).neg.congr (ac _ fun q=>by
     dsimp only[Pi.neg_apply,uncurry];ring)).add
     (gO hp (jk k _ hk.2.1.2.1) mb).1
   have h1z:(∫ q in Q,- v q.1 q.2*partialT φ q+inner ℝ (g7 k q.1 q.2 (dv q.1 q.2)) (spatialGrad φ q))=0:=hv.2.2.1.2 φ it hY ma;have Fj:(∫ q in Q,- gH k q.1 q.2*partialT φ q+inner ℝ (g7 k q.1 q.2 (g4 k q.1 q.2)) (spatialGrad φ q))=0:=hk.2.2.1.2 φ it hY ma;have ii:(∫ q in Q,(- v q.1 q.2*partialT φ q+inner ℝ (g7 k q.1 q.2 (dv q.1 q.2)) (spatialGrad φ q))-(- gH k q.1 q.2*partialT φ q+inner ℝ (g7 k q.1 q.2 (g4 k q.1 q.2)) (spatialGrad φ q)))=0:=(aJ i1 i2).trans (by rw[h1z,Fj,dl])
   rw[← ii];refine aq (ac _ fun q=>?_)
   simp only[z,H,bC];ring
  have F0:=c.energy hp hUo hUb mX B6 sL pQ Aa
  have B7:(∫ x in U,(z x gw)^2)=0 :=
   co ((hv.2.2.2.1.trans hk.2.2.2.1.symm).mono fun x hx=>by
    have xL:v x gw=gH k x gw:=hx;change (v x gw-gH k x gw)^2=0;rw[xL,dl,zero_pow en])
  have lq:∀ q:f4 n × ℝ,0 ≤ inner ℝ (H q.1 q.2) (dz q.1 q.2):=fun q=>by
   simpa only [H,dz,(hAM k).2.2.1] using
    c.op_mono hp h1 il ((hAM k).2.1 q) (dv q.1 q.2) (g4 k q.1 q.2)
  refine⟨fun s hs=>?_,?_⟩
  ·have vn:=F0 s hs;rw[B7] at vn
   have ku:0≤∫ q in U×ˢIoo gw s,inner ℝ (H q.1 q.2) (dz q.1 q.2):=ao lq;have tF:(∫ x in U,(z x s)^2)=0:=eX (by linarith) (ao fun _=>aG _)
   have Dm:Integrable (fun x=>(z x s)^2) (volume.restrict U):=by
    simpa using (B6.1 s hs).integrable_norm_pow (by norm_num:(2:ℕ)≠0)
   filter_upwards[(dT (fun _=>aG _) Dm).mp tF]
    with x hx
   exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  ·have sM:=F0 gK (right_mem_Icc.mpr mX.le);rw[B7] at sM
   have ku:0≤∫ x in U,(z x gK)^2:=ao fun _=>aG _
   have DV:(∫ q in Q,inner ℝ (H q.1 q.2) (dz q.1 q.2))=0:=eX (by linarith) (ao lq)
   filter_upwards[(dT lq (gO hp pQ sL.2.1).1).mp DV]
    with q hq
   simp only[H,dz,(hAM k).2.2.1] at hq;exact c.op_strict hp h1 il ((hAM k).2.1 q) _ _ hq
 have ze:MemLp (uncurry F) (ofReal p') (f3 Q):=wc.mono_measure (ar oK le_rfl);have oI:MemLp (uncurry du) (ofReal p) (f3 Q):=oV.mono_measure (ar oK le_rfl)
 have ug:∀ k,∀ s∈Icc gw gK,
   (1/2:ℝ)*(∫ x in U,(wk k x s)^2)+
    (∫ q in U×ˢIoo gw s,inner ℝ (g7 k q.1 q.2 (g4 k q.1 q.2)-F q.1 q.2) (gk k q.1 q.2))=0:=by
  intro k s hs;obtain⟨hwc,hw0,hww,hwpde⟩:=hwk k;let Hk (x:f4 n) (t:ℝ):f4 n:=g7 k x t (g4 k x t)-F x t;have pQ:MemLp (uncurry Hk) (ofReal p') (f3 Q):=(jk k _ (lo k).2.1.2.1).sub ze
  have h0:=c.energy hp hUo hUb mX hwc hww pQ
   (fun φ it hY ma=>by simpa only [Hk,g4,(hAM k).2.2.1] using hwpde φ it hY ma)
   s hs
  have BY:(∫ x in U,(wk k x gw)^2)=0:=co (hw0.mono fun x hx=>by simp[hx])
  rw[BY] at h0;linarith
 set c0:ℝ:=gA^(p/2);set c1:ℝ:=gz^(p/2);have ut:0<c0:=by positivity
 have nw:0<c1:=by positivity
 let CA (q:f4 n × ℝ):ℝ :=
  ((p*(c0/4))^(-(1/p))*‖F q.1 q.2‖)^p'/p'+((p'*(c0/(4*c1^p')))^(-(1/p'))*‖du q.1 q.2‖)^p/p+‖F q.1 q.2‖*‖du q.1 q.2‖
 have ww:Integrable CA (volume.restrict Q):=by
  set a1:ℝ:=(p*(c0/4))^(-(1/p));set a2:ℝ:=(p'*(c0/(4*c1^p')))^(-(1/p'))
  have i1:Integrable (fun q:f4 n × ℝ=>(a1*‖F q.1 q.2‖)^p'/p')
    (volume.restrict Q):=
   (((int_rpow hE ze).const_mul (a1^p')).div_const p').congr (ac _ fun q=>by
    dsimp only[uncurry];rw[aD (by positivity) (l _)])
  have i2:Integrable (fun q:f4 n × ℝ=>(a2*‖du q.1 q.2‖)^p/p)
    (volume.restrict Q):=
   (((int_rpow gV oI).const_mul (a2^p)).div_const p).congr (ac _ fun q=>by
    dsimp only[uncurry];rw[aD (by positivity) (l _)])
  exact(i1.add i2).add ((iM hp oI.norm ze.norm).congr (ac _ fun _=>cj _ _))
 set wl:ℝ:=∫ q in Q,CA q;have Gi:0≤wl:=ao fun q=>by dsimp[CA];positivity
 set Rv:ℝ:=(4/c0)*wl
 have rG:∀ k,(∫ q in Q,‖g4 k q.1 q.2‖^p)≤Rv:=fun k=>by
  have h0:=ug k gK (right_mem_Icc.mpr mX.le);have tt:=int_rpow gV (lo k).2.1.2.1;have pr:=(gO hp ((jk k _ (lo k).2.1.2.1).sub ze) (hwk k).2.2.1.2.1).1
  have vB:=aR ((tt.const_mul (c0/4)).sub ww) pr fun q=>by
   have hs:=c.op_struct hp h1 il ((hAM k).2.1 q) (du q.1 q.2+gk k q.1 q.2);rw[← (hAM k).2.2.1] at hs;exact l0 hp ut _ _ _ _ hs.1 hs.2 nw
  have AP:=(aJ (tt.const_mul (c0/4)) ww).symm.trans_le vB;rw[al] at AP;replace vB:=AP
  have ku:0≤∫ x in U,(wk k x gK)^2:=ao fun _=>aG _
  have i8:(c0/4)*(∫ q in Q,‖g4 k q.1 q.2‖^p)≤wl:=by
   have yp:(c0/4)*(∫ q in Q,‖g4 k q.1 q.2‖^p)-wl≤∫ q in Q,inner ℝ (g7 k q.1 q.2 (g4 k q.1 q.2)-F q.1 q.2) (gk k q.1 q.2):=vB;have sH:(1/2)*(∫ x in U,(wk k x gK)^2)+(∫ q in Q,inner ℝ (g7 k q.1 q.2 (g4 k q.1 q.2)-F q.1 q.2) (gk k q.1 q.2))=0:=h0;linarith[sH,yp,ku]
  have kb:=O i8 (show 0≤4/c0 by positivity)
  rwa[← cx,show 4/c0*(c0/4)=1 by field_simp[ut.ne'],c7] at kb
 set Rg:ℝ:=((2:ℝ)^(p-1)*(Rv+∫ q in Q,‖du q.1 q.2‖^p))^(1/p)
 have vK:∀ k,(eLpNorm (uncurry (gk k)) (ofReal p)
   (volume.restrict Q)).toReal≤Rg:=fun k=>by
  have tt:=int_rpow gV (lo k).2.1.2.1;have vg:=int_rpow gV oI
  have j3:(∫ q in Q,‖gk k q.1 q.2‖^p)≤(2:ℝ)^(p-1)*(Rv+∫ q in Q,‖du q.1 q.2‖^p):=
   (aR (int_rpow gV (hwk k).2.2.1.2.1) ((tt.add vg).const_mul _) fun q =>
    (an (l _)
     (show ‖gk k q.1 q.2‖≤‖g4 k q.1 q.2‖+‖du q.1 q.2‖ by
      have he:gk k q.1 q.2=g4 k q.1 q.2-du q.1 q.2:=by simp[g4]
      rw[he];exact bT _ _) gV.le).trans
     (add_rpow_le hp.le (l _) (l _))).trans
    (by
      have C6:Integrable (fun q:f4 n × ℝ=>‖g4 k q.1 q.2‖^p) (volume.restrict Q):=tt
      have Da:Integrable (fun q:f4 n × ℝ=>‖du q.1 q.2‖^p) (volume.restrict Q):=vg
      have heq0:(∫ q in Q,(2:ℝ)^(p-1)*(‖g4 k q.1 q.2‖^p+‖du q.1 q.2‖^p))=(2:ℝ)^(p-1)*((∫ q in Q,‖g4 k q.1 q.2‖^p)+∫ q in Q,‖du q.1 q.2‖^p):=by
       rw[al,aP C6 Da]
      exact heq0.trans_le (O (d1 (rG k) _) (by positivity)))
  have nD:(eLpNorm (uncurry (gk k)) (ofReal p) (f3 Q)).toReal =
    ((eLpNorm (uncurry (gk k)) (ofReal p)
     (volume.restrict Q)).toReal^p)^(1/p):=by
   rw[← af ah,aw gV.ne',ay]
  rw[nD,h8 gV (hwk k).2.2.1.2.1]
  exact an (ao fun _=>o (l _) _) j3
   (by positivity)
 let Cy (k:ℕ):ℝ:=(∫ q in Q',‖g7 k q.1 q.2 (du q.1 q.2)-F q.1 q.2‖^p')^(1/p')*Rg
 have w5:Tendsto Cy atTop (nhds 0):=by
  have i8:Tendsto (fun k=>(∫ q in Q',‖g7 k q.1 q.2 (du q.1 q.2)-F q.1 q.2‖^p')^(1/p')) atTop (nhds 0):=by
   have hc:=((fZ (one_div_nonneg.mpr hE.le)).tendsto 0).comp zd;rwa[aQ (one_div_ne_zero hE.ne')] at hc
  simpa [Cy] using i8.mul_const Rg
 let Dk (k:ℕ) (q:f4 n × ℝ):ℝ:=inner ℝ (g7 k q.1 q.2 (g4 k q.1 q.2)-g7 k q.1 q.2 (du q.1 q.2)) (gk k q.1 q.2)
 have pJ:∀ k q,0≤Dk k q:=fun k q=>by
  simpa [Dk,g4,(hAM k).2.2.1] using
   c.op_mono hp h1 il ((hAM k).2.1 q) (g4 k q.1 q.2) (du q.1 q.2)
 have uF:∀ k,Integrable (Dk k) (volume.restrict Q):=fun k =>
  (gO hp ((jk k _ (lo k).2.1.2.1).sub (jk k _ oI))
   (hwk k).2.2.1.2.1).1
 have AT:∀ k,∀ s∈Icc gw gK,(1/2:ℝ)*(∫ x in U,(wk k x s)^2)+(∫ q in U×ˢIoo gw s,Dk k q)≤Cy k:=by
  intro k s hs;have qM:U×ˢIoo gw s⊆Q:=dt fun t ht=>⟨ht.1,ht.2.trans_le hs.2⟩
  let Ek (q:f4 n × ℝ):f4 n:=g7 k q.1 q.2 (du q.1 q.2)-F q.1 q.2;have Cu:MemLp Ek (ofReal p') (f3 Q):=(jk k _ oI).sub ze;have h0:=ug k s hs
  have zB:(∫ q in U×ˢIoo gw s,inner ℝ (g7 k q.1 q.2 (g4 k q.1 q.2)-F q.1 q.2) (gk k q.1 q.2))=
    (∫ q in U×ˢIoo gw s,Dk k q)+∫ q in U×ˢIoo gw s,inner ℝ (Ek q) (gk k q.1 q.2):=by
   have iE:Integrable (fun q:f4 n × ℝ=>inner ℝ (Ek q) (gk k q.1 q.2))
     (volume.restrict (U×ˢIoo gw s)):=
    (gO hp Cu (hwk k).2.2.1.2.1).1.mono_measure (ar qM le_rfl)
   rw[← aP ((uF k).mono_measure (ar qM le_rfl)) iE];refine aq (ac _ fun q=>?_)
   simp only[Dk,Ek,bC];ring
  have Ba:|∫ q in U×ˢIoo gw s,inner ℝ (Ek q) (gk k q.1 q.2)|≤Cy k:=by
   have hh:=(gO hp Cu (hwk k).2.2.1.2.1).2
   have i8:|∫ q in U×ˢIoo gw s,inner ℝ (Ek q) (gk k q.1 q.2)|≤∫ q in Q,|inner ℝ (Ek q) (gk k q.1 q.2)| :=
    abs_integral_le_integral_abs.trans (bJ
     (gO hp Cu (hwk k).2.2.1.2.1).1.abs (ac _ fun _=>aN _)
     (Eventually.of_forall qM))
   have BP:Integrable (fun q=>‖Ek q‖^p') (volume.restrict Q'):=
    int_rpow hE ((l6 hp (rn.le.trans hC')
     (c.op_cont hp h1 il (hAM k).1.continuous (hAM k).2.1) (hAM k).2.2.1
     (fun q ζ=>((hAM k).2.2.2.2 q.1 q.2 ζ).2) oV).sub wc)
   have kb:(eLpNorm Ek (ofReal p') (f3 Q)).toReal≤(∫ q in Q',‖Ek q‖^p')^(1/p'):=by
    have uL:((eLpNorm Ek (ofReal p') (f3 Q)).toReal^p')^(1/p')=(eLpNorm Ek (ofReal p') (f3 Q)).toReal:=by
     rw[← af ah,aw hE.ne',ay]
    rw[← uL,h8 hE Cu]
    exact an (ao fun _=>o (l _) _)
     (bJ BP (ac _ fun _=>o (l _) _)
      (Eventually.of_forall oK)) (by positivity)
   exact(i8.trans hh).trans (bL kb (vK k) ah (by positivity))
  linarith[(abs_le.mp Ba).1]
 have ur:∀ ε:ℝ,0<ε→∃ K:ℕ,∀ k,K≤k→∀ t∈Icc gw gK,eLpNorm (fun x=>gH k x t-u x t) 2 (f3 U)<ofReal ε:=by
  intro ε iH
  obtain⟨K,hK⟩:=eventually_atTop.mp
   ((tendsto_order.mp w5).2 (ε^2/2) (by positivity))
  refine⟨K,fun k hk t ht=>?_⟩
  have oF:(∫ x in U,(wk k x t)^2)<ε^2:=by
   have:=(AT k t ht).trans_lt (hK k hk);have ku:0≤∫ q in U×ˢIoo gw t,Dk k q:=ao (pJ k);linarith
  have q4:MemLp (fun x=>wk k x t) (ofReal 2) (f3 U):=by
   simpa using (hwk k).1.1 t ht
  have mN:(eLpNorm (fun x=>wk k x t) 2 (f3 U)).toReal<ε:=by
   have he:(eLpNorm (fun x=>wk k x t) 2 (f3 U)).toReal^2=∫ x in U,(wk k x t)^2:=by
    simpa [aK] using h8 cu q4
   nlinarith[ah (a:=eLpNorm (fun x=>wk k x t) 2 (f3 U))]
  simpa only [gH,cr] using
   (bo ((hwk k).1.1 t ht).eLpNorm_lt_top.ne).symm.trans_lt
    ((ch iH).mpr mN)
 have r7:Tendsto (fun k=>∫ q in Q,Dk k q) atTop (nhds 0):=
  fl (fun k=>ao (pJ k))
   (fun k=>by
    have:=AT k gK (right_mem_Icc.mpr mX.le);have ku:0≤∫ x in U,(wk k x gK)^2:=ao fun _=>aG _;linarith) w5
 have mG:Tendsto (fun k=>∫ q in Q,‖gk k q.1 q.2‖^p) atTop (nhds 0):=by
  by_cases hp2:2≤p
  ·set cs:ℝ:=(4:ℝ)^(1-p)*gA^(p/2)
   have rX:0<cs:=by positivity
   refine fl (fun k=>ao fun _=>o (l _) _)
    (fun k=>?_) (by simpa using r7.const_mul cs⁻¹)
   have j3:=aR ((int_rpow gV (hwk k).2.2.1.2.1).const_mul cs) (uF k) fun q=>by
    dsimp only[Dk,g4,uncurry,cs];rw[(hAM k).2.2.1,(hAM k).2.2.1];simpa only [cr] using c.simon_ge hp2 h1 il ((hAM k).2.1 q) (du q.1 q.2+gk k q.1 q.2) (du q.1 q.2)
   rw[al] at j3
   exact(a6 (eO rX.ne' _).symm).trans
    (O j3 (inv_nonneg.mpr rX.le))
  ·push Not at hp2
   set cs:ℝ:=(p-1)*gz^((p-2)/2)*gA;have rX:0<cs:=by positivity
   set Su:ℝ:=(2:ℝ)^(p-1)*(Rv+∫ q in Q,‖du q.1 q.2‖^p)
   have hSu:0≤Su:=by
    have:0≤∫ q in Q,‖du q.1 q.2‖^p:=ao fun _=>o (l _) _
    positivity
   refine fl (fun k=>ao fun _=>o (l _) _)
    (fun k=>?_)
    (by
     have i8:Tendsto (fun k=>(cs⁻¹*∫ q in Q,Dk k q)^(p/2)) atTop (nhds 0):=by
      simpa [dP,aQ (by positivity:p/2≠0)] using ((fZ (by positivity:0≤p/2)).tendsto 0).comp (by simpa using r7.const_mul cs⁻¹)
     simpa using i8.mul_const (Su^((2-p)/2)))
   have qQ:=c.rev_hold hp hp2 (lo k).2.1.2.1 oI rX (uF k) (ac _ fun q=>by
    by_cases h0:‖g4 k q.1 q.2‖+‖du q.1 q.2‖=0
    ·have BY:g4 k q.1 q.2=0:=norm_le_zero_iff.mp
      (by linarith[l (g4 k q.1 q.2),l (du q.1 q.2)])
     have Fm:du q.1 q.2=0:=norm_le_zero_iff.mp
      (by linarith[l (g4 k q.1 q.2),l (du q.1 q.2)])
     dsimp only[uncurry];rw[BY,Fm,dl,norm_zero,show(0:ℝ)^2=0 by norm_num,cB];exact pJ k q
    ·have x8:=c.simon_lt hp hp2 h1 il ((hAM k).2.1 q) (g4 k q.1 q.2) (du q.1 q.2) h0
     dsimp only[Dk,uncurry,cs];rw[(hAM k).2.2.1,(hAM k).2.2.1];simpa only [g4,cr] using x8)
   refine(a6 (aq (ac _ fun q=>by
    simp[uncurry,g4]))).trans (qQ.trans
    (O (an (by positivity)
     (O (d1 (rG k) _) (by positivity))
     (by linarith))
     (o (aF (inv_nonneg.mpr rX.le)
      (ao (pJ k))) _)))
 have q9:Tendsto (fun k =>
   eLpNorm (uncurry (fun x t=>g4 k x t-du x t))
    (ofReal p) (volume.restrict Q)) atTop (nhds 0):=by
  have i8:Tendsto (fun k=>(ofReal (∫ q in Q,‖gk k q.1 q.2‖^p))^(1/p))
    atTop (nhds 0):=by
   have sH:Tendsto (fun k=>ofReal (∫ q in Q,‖gk k q.1 q.2‖^p)) atTop (nhds 0):=by simpa using cq mG
   have hc:=(d0 (y:=1/p).tendsto 0).comp sH;rw[ev (one_div_pos.mpr gV)] at hc;exact hc
  refine i8.congr fun k=>?_
  simp only[g4,cr];have he:=h8 gV (hwk k).2.2.1.2.1;dsimp only[uncurry] at he;rw[← he,au (o ah p) (one_div_nonneg.mpr gV.le),← af ah,aw gV.ne',ay,bo (hwk k).2.2.1.2.1.eLpNorm_lt_top.ne]
 obtain⟨Cp,hCp,mY⟩:=c.poincare (p:=p) (U:=U) hn hp hUb
 have vh:Tendsto (fun k =>
   eLpNorm (uncurry (fun x t=>gH k x t-u x t))
    (ofReal p) (volume.restrict Q)) atTop (nhds 0):=by
  have va:Tendsto (fun k=>∫ q in Q,‖wk k q.1 q.2‖^p) atTop (nhds 0):=
   fl (fun k=>ao fun _=>o (l _) _)
    (fun k=>by
     have i1:Integrable (fun q:f4 n × ℝ=>‖wk k q.1 q.2‖^p)
       ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=by
      rw[ag U _];exact int_rpow gV (hwk k).2.2.1.1
     have i2:Integrable (fun q:f4 n × ℝ=>‖gk k q.1 q.2‖^p)
       ((volume.restrict U).prod (volume.restrict (Ioo gw gK))):=by
      rw[ag U _];exact int_rpow gV (hwk k).2.2.1.2.1
     have e1:=bj _ i1;have e2:=bj _ i2
     have Fq:(∫ q in Q,‖wk k q.1 q.2‖^p)=∫ t in Ioo gw gK,∫ x in U,‖wk k x t‖^p:=by
      rw[show volume.restrict Q=_ from(ag U _).symm];exact e1
     have Fp:Cp^p*(∫ q in Q,‖gk k q.1 q.2‖^p)=∫ t in Ioo gw gK,Cp^p*∫ x in U,‖gk k x t‖^p:=by
      rw[show volume.restrict Q=_ from(ag U _).symm];exact(congrArg (Cp^p*·) e2).trans (al _ _).symm
     change (∫ q in Q,‖wk k q.1 q.2‖^p)≤Cp^p*∫ q in Q,‖gk k q.1 q.2‖^p;rw[Fq,Fp]
     refine dc i1.integral_prod_right
      (i2.integral_prod_right.const_mul (Cp^p)) ((hwk k).2.2.1.2.2.mono fun t hwt=>?_)
     have mN:=bz (dI ae
      hwt.2.1.eLpNorm_lt_top.ne) (mY _ _ hwt)
     rw[dF,ad hCp.le] at mN;have hr:=an ah mN gV.le;rwa[aD hCp.le ah,h8 gV hwt.1,h8 gV hwt.2.1] at hr)
    (by simpa using mG.const_mul (Cp^p))
  have i8:Tendsto (fun k=>(ofReal (∫ q in Q,‖wk k q.1 q.2‖^p))^(1/p))
    atTop (nhds 0):=by
   have sH:Tendsto (fun k=>ofReal (∫ q in Q,‖wk k q.1 q.2‖^p)) atTop (nhds 0):=by simpa using cq va
   have hc:=(d0 (y:=1/p).tendsto 0).comp sH;rw[ev (one_div_pos.mpr gV)] at hc;exact hc
  refine i8.congr fun k=>?_
  simp only[gH,cr];have he:=h8 gV (hwk k).2.2.1.1;dsimp only[uncurry] at he;rw[← he,au (o ah p) (one_div_nonneg.mpr gV.le),← af ah,aw gV.ne',ay,bo (hwk k).2.2.1.1.eLpNorm_lt_top.ne]
 exact⟨g7,gH,g4,fun k=>⟨fun x _ t _ ζ=>(hAM k).2.2.2.2 x t ζ,(hAM k).2.2.2.1,lo k,vf k⟩,ur,vh,q9⟩
end P6
namespace Glue
open OMA.S_mo_355261 P12 P3 P4A P3B P3C P4B P5 P6
lemma nB {E:Type*} [f5 E] [f6 ℝ E] [f7 ℝ E]
  {r:ℝ} (hr:1≤r) (δ:ℝ) (gG:0<δ) (g:ℝ→E)
  (hg:MemLp g (ofReal r) volume):
  MemLp (fun t=>∫ y:ℝ,gQ gG y•g (t-y)) (ofReal r) volume∧(∫ t:ℝ,‖∫ y:ℝ,gQ gG y•g (t-y)‖^r)≤∫ t:ℝ,‖g t‖^r :=
 iZ (G:=ℝ) hr gG hg
lemma mr {E:Type*} [f5 E] [f6 ℝ E] [f7 ℝ E]
  {r:ℝ} (hr:1≤r) (g:ℝ→E) (hg:MemLp g (ofReal r) volume)
  (η:ℝ) (kK:0<η):
  ∃ h7>0,∀ (δ:ℝ) (gG:0<δ),δ≤h7 →
   eLpNorm (fun t=>(∫ y:ℝ,gQ gG y•g (t-y))-g t)
    (ofReal r) volume<ofReal η :=
 kk (G:=ℝ) hr hg kK
lemma pW {n:ℕ} {p:ℝ} (hp:1<p) {U:Set (f4 n)} (hUb:gi U):
  lN n p U where
 int_sq _ hf:=iJ hf
 holder:=@fun _ _ _ _ _ hf hg=>P3C.holder_int_inner hp hf hg
 c0_mem2 _ _ ht _ hz j5:=mu ht hz j5
 slice_lim _ _ _ hz mV s hs ε iH:=k6 hUb hz mV hs iH
 mol_lp_v _ _ _ hr _ hF:=jx hUb hr hF (nB hr) (mr hr)
 mol_lp_s _ _ _ hz :=
  jx hUb (by norm_num:(1:ℝ)≤2) hz
   (nB (by norm_num)) (mr (by norm_num))
 combo _ _ i7 _ _ _ mV sL pQ mc jn jm _ _ _ _ gL gN oJ ha hb :=
  mm hp hUb (fun _ _ hf hf2 ε iH=>j8 hp hUb hf hf2 iH)
   i7 mV sL pQ mc
   (jx hUb (h5 hp).symm.lt.le pQ
    (nB (h5 hp).symm.lt.le)
    (mr (h5 hp).symm.lt.le)).1
   (jx hUb hp.le sL.2.1 (nB hp.le) (mr hp.le)).1
   jn jm gL gN oJ ha hb
lemma qA (m:ℕ):gF 1 1 (ContinuousLinearMap.id ℝ (f4 m)):=
 ⟨fun _ _=>rfl,fun v=>⟨by
  simp only[ContinuousLinearMap.id_apply,aT,one_mul,le_refl],by
  simp only[ContinuousLinearMap.id_apply,aT,one_mul,le_refl]⟩⟩
lemma qB {m:ℕ} (r:ℝ) (v:f4 m):
  gB r (ContinuousLinearMap.id ℝ (f4 m)) v=(1/r)*‖v‖^r:=by
 dsimp only[gB,ContinuousLinearMap.id_apply];rw[aT,← cE ‖v‖ 2,← af (l v)];push_cast;congr 2;ring
lemma zT {m:ℕ} (r:ℝ) (v:f4 m):
  gC r (ContinuousLinearMap.id ℝ (f4 m)) v=‖v‖^(r-2)•v:=by
 dsimp only[gC,ContinuousLinearMap.id_apply];rw[aT,← cE ‖v‖ 2,← af (l v)];push_cast;congr 2;ring
lemma mq {n:ℕ} {p l1 l2:ℝ} (hp:1<p) (h1:0<l1) (il:l1≤l2)
  {M:f4 n →L[ℝ] f4 n} (hM:gF l1 l2 M) (a b:f4 n):
  HasDerivAt (fun t:ℝ=>gB p M (a+t•b)) (inner ℝ (gC p M a) b) 0:=by
 have hf:=j4 hp h1 il hM (a+(0:ℝ)•b)
 have hg:HasDerivAt (fun t:ℝ=>a+t•b) b 0:=by
  simpa using ((dU (0:ℝ)).smul_const b).const_add a
 have h0:=hf.comp_hasDerivAt (0:ℝ) hg;simp only[dS,cv,innerSL_apply_apply] at h0;exact h0
lemma oN {α:Type*} {m:ℕ} [f8 α] {μ:Measure α}
  {r:ℝ} (hr:1<r) [Fact (1≤ofReal r)]
  (Λ:Lp (f4 m) (ofReal r) μ →L[ℝ] ℝ):
  ∃ h:α→f4 m,MemLp h (ofReal (r/(r-1))) μ∧∀ u:Lp (f4 m) (ofReal r) μ,Λ u=∫ x,inner ℝ (h x) (u x) ∂μ :=
 o3 hr
  (fun tK a b=>by
   have h:=ju tK aU le_rfl (qA m) a b;simpa only [qB,Real.one_rpow,d6] using h)
  (fun tK a b=>by
   have h:=jt hr tK aU le_rfl (qA m) a b;simp only[qB,Real.one_rpow,d6] at h;refine bV (a6 ?_) h
   rw[aD dh (cO (l a) (l b))];ring)
  (fun a b=>by
   have h:=mq hr aU le_rfl (qA m) a b;simpa only [qB,zT] using h) Λ
def mkRothe {n:ℕ} (hn:1≤n) {p l1 l2:ℝ} (hp:1<p) (h1:0<l1) (il:l1≤l2)
  {U:Set (f4 n)} (hUb:gi U):ox n p l1 l2 U :=
 let hP:=k5 hn hp hUb
 {
  op_struct:=fun _ hM ζ=>iY hp h1 il hM ζ
  op_cont:=fun _ mj hMs=>iz hp h1 il mj hMs
  pot_deriv:=fun _ hM a b=>mq hp h1 il hM a b
  op_mono:=fun _ hM ζ η=>jJ hp h1 il hM ζ η
  mid_ge:=fun hp2 _ hM ζ η=>ju hp2 h1 il hM ζ η
  mid_lt:=fun hp2 _ hM ζ η=>jt hp hp2 h1 il hM ζ η
  rev_hold:=fun _ _ _ hp2 hf hg _ hc _ hDi oG=>jg hp hp2 hf hg hc hDi oG
  w0_zero:=li p U
  w0_test:=fun _ kc hY jA=>lj kc hY jA
  w0_congr:=fun _ _ _ _ hf i8 kb=>InW01p.congr hf i8 kb
  w0_add:=fun _ _ _ _ i8 kb=>InW01p.add hp i8 kb
  w0_smul:=fun c _ _ hf=>InW01p.smul c hf
  w0_closed:=fun _ _ _ _ hs hf hdf l1' l2'=>kC hp hs hf hdf l1' l2'
  Cp:=Classical.choose hP
  hCp:=(Classical.choose_spec hP).1
  poincare:=(Classical.choose_spec hP).2}
def mkFinal (n:ℕ):kt n where
 lamLo:=P12.lamLo
 lamHi:=P12.lamHi
 c0P:=mL
 c1P:=lM
 c01:=@fun _ _ _ hp ip hC=>⟨lA ip,kl hp ip hC,nq ip,kr hp ip hC⟩
 approx:=@fun _ _ _ hp ip hC _ hQm hQf _ _ pI hGm hs=>jQ hp ip hC hQm hQf pI hGm hs
 op_struct:=@fun _ _ _ hp h1 il _ hM ζ=>iY hp h1 il hM ζ
 op_cont:=@fun _ _ _ hp h1 il _ mj hMs=>iz hp h1 il mj hMs
 op_mono:=@fun _ _ _ hp h1 il _ hM ζ η=>jJ hp h1 il hM ζ η
 op_strict:=@fun _ _ _ hp h1 il _ hM ζ η h0=>by
  by_contra mE;exact(lP hp h1 il hM mE).ne' h0
 simon_ge:=@fun _ _ _ hp2 h1 il _ hM ζ η=>ji hp2 h1 il hM ζ η
 simon_lt:=@fun _ _ _ hp hp2 h1 il _ hM ζ η _=>jh hp hp2 h1 il hM ζ η
 rev_hold {p} hp hp2 {μ u v} hu hv {c} hc {D} hDi oG:=by
  have h0:=jg hp hp2 hu hv hc hDi oG;have gV:0<p:=zero_lt_one.trans hp;refine h0.trans ?_
  rw[e3]
  have j3:(∫ q,(‖u q‖+‖v q‖)^p ∂μ)≤(2:ℝ)^(p-1)*((∫ q,‖u q‖^p ∂μ)+∫ q,‖v q‖^p ∂μ):=by
   have iu:=P5.int_rpow gV hu;have iv:=P5.int_rpow gV hv;rw[← aP iu iv,← al]
   exact aR (P5.int_rpow gV (hu.norm.add hv.norm) |>.congr (ac _ fun q=>by
    dsimp only;rw[Pi.add_apply,ak (cO (l _) (l _))]))
    ((iu.add iv).const_mul _) fun q=>P5.add_rpow_le hp.le (l _) (l _)
  exact O (an
   (ao fun _=>o (cO (l _) (l _)) _)
   j3 (by
    linarith)) (o (aF (inv_nonneg.mpr hc.le)
    (eT (oG.mono fun q hq=>bV (aF
     (aF hc.le (o (cO (l _) (l _)) _))
     (aG _)) hq))) _)
 w0_zero:=@fun p U _=>li p U
 w0_test:=@fun _ _ _ _ kc hY jA=>lj kc hY jA
 w0_congr:=@fun _ _ _ _ _ _ hf i8 kb=>InW01p.congr hf i8 kb
 w0_add:=@fun _ _ _ _ _ _ hp i8 kb=>InW01p.add hp i8 kb
 w0_smul:=@fun _ _ c _ _ _ hf=>InW01p.smul c hf
 w0_closed:=@fun _ _ hp _ _ _ _ hs hf hdf l1' l2'=>kC hp hs hf hdf l1' l2'
 w0_weak:=@fun _ _ _ _ hp hU hf=>InW01p.isWeakGrad hp hU hf
 poincare:=@fun _ _ hn hp hUb=>k5 hn hp hUb
 wk_compact:=@fun _ _ r hr _ _ _ _ hC _ md hfb=>
  lT hr
   (fun Λ=>by
    have vq:1<r/(r-1):=(h5 hr).symm.lt
    have hd:(r/(r-1))/((r/(r-1))-1)=r:=by
     field_simp[show r-1≠0 by linarith];ring
    obtain⟨h,hm,he⟩:=oN vq Λ;rw[hd] at hm;exact⟨h,hm,he⟩)
   (fun Λ=>oN hr Λ) hC md hfb
 energy:=@fun _ _ hp _ hUb _ _ ht _ _ _ hz sL hH mc _ hs=>kw hp (pW hp hUb) ht hz sL hH mc hs
 c0_rep:=@fun _ _ hp hUo hUb _ _ _ htb hbt _ _ _ hw2 hww hH mc=>ko hp hUo.measurableSet hUb (pW hp hUb) htb hbt hw2 hww hH mc
 rothe:=@fun _ _ _ _ hn hp h1 il _ hUb _ _ oE _ mj hMs _ hwp _ _ hdu hF=>mn hp h1 il (mkRothe hn hp h1 il hUb) oE mj hMs hwp hdu hF
end Glue
end
theorem OMA.solution : type_of% @OMA.S_mo_355261.main := P6.main_proof Glue.mkFinal
