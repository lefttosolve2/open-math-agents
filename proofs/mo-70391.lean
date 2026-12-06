import OMAStatements.S_mo_70391
import Mathlib

/-!
# Disproof of Klee's 1969 Maximal Section Conjecture in Three Dimensions

-- Credit: @carterleffen

We construct a compact, convex, non-spherical body of revolution `K ⊆ ℝ³` with nonempty interior
whose maximal 2-dimensional hyperplane section area `maxSection K u` is constant over all unit
vectors `u ∈ ℝ³`. This refutes `OMA.S_mo_70391.main` following the `d = 3` (`q = 0`) specialization
of the Nazarov–Ryabogin–Zvavitch construction (*J. Amer. Math. Soc.* 2014):

1. Haar uniqueness identifies `μH[2] = C₂ • volume` on `ℝ²` (`0 < C₂ < ∞`), yielding an exact 1D
   integral formula for hyperplane sections of bodies of revolution without computing `C₂`.
2. A 1D quantile proof of Brunn's concavity theorem shows `h ↦ √(A(s, h))` is concave, so a
   vanishing `h`-derivative characterizes global maximality among parallel hyperplane sections.
3. For a two-parameter family of `C³` polynomial bumps `h` supported in `(1 - 2δ, 1 - δ)`, a
   Banach contraction solves the `q = 0` Abel–Volterra system on `[1 - 3δ, 1]`, giving a `C²`
   perturbation `(x_h, y_h)` matching the unit sphere on `[1 - δ, 1]`.
4. Exact 1D integration-by-parts identities convert the central section area and maximality
   equations into 1D Abel transforms. A piecewise nonsingular Abel extension, 1D Intermediate
   Value Theorem for the single polar cancellation `Θ_h(0) = 0`, and the explicit quadratic
   formula for `(R, r)` produce a strictly concave profile `f` whose body of revolution has
   constant maximal section area yet cannot be a Euclidean ball.
-/

namespace Klee3D
open MeasureTheory Set Filter Topology
open scoped Real NNReal ENNReal
noncomputable section
open Real
abbrev O:=ℝ
abbrev l {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] (f:α->β) (s:Set α):=ContinuousOn f s
abbrev DW (f:O->O) (f':O) (s:Set O) (x:O):=HasDerivWithinAt f f' s x
abbrev DA (f:O->O) (f' x:O):=HasDerivAt f f' x
abbrev kC:=@continuousOn_const
abbrev kI:=@continuousOn_id
abbrev kF:=@continuousOn_fst
abbrev kS:=@continuousOn_snd
abbrev e:=@Set.Ioo_subset_Icc_self
abbrev i0:=@Set.Ioc_subset_Icc_self
abbrev m0:=@measurableSet_Icc
abbrev Q0:=@measurableSet_Ioo
abbrev Q1:=@measurableSet_Ioc
abbrev m3:=@measurableSet_uIoc
abbrev c0:=@convex_Icc
abbrev Q2:=@isCompact_Icc
abbrev Q3:=@Icc_mem_nhds
abbrev u0:=@Set.uIcc_of_le
abbrev Q4:=@Set.uIoc_of_le
abbrev i1:=@intervalIntegral.integral_of_le
abbrev i2:=@intervalIntegral.integral_congr
abbrev i3:=@intervalIntegral.integral_const_mul
abbrev i4:=@intervalIntegral.norm_integral_le_of_norm_le_const
abbrev i5:=@intervalIntegral.integral_sub
abbrev i6:=@intervalIntegral.integral_add
abbrev i7:=@intervalIntegral.integral_add_adjacent_intervals
abbrev i8:=@intervalIntegral.integral_neg
abbrev i9:=@intervalIntegral.integral_zero
abbrev ia:=@MeasureTheory.integral_Ioc_eq_integral_Ioo
abbrev ib:=@MeasureTheory.ae_restrict_iff'
abbrev ic:=@Set.indicator_of_notMem
abbrev id0:=@Set.indicator_of_mem
abbrev d1:=@div_le_div_of_nonneg_right
abbrev d2:=@div_le_div_of_nonneg_left
abbrev d3:=@mul_le_mul_of_nonneg_left
abbrev d4:=@mul_le_mul_of_nonneg_right
abbrev s0:=@Real.sqrt_pos
abbrev s1:=@Real.sqrt_nonneg
abbrev s2:=@Real.sq_sqrt
abbrev s3:=@Real.sqrt_le_sqrt
abbrev o:=@abs_nonneg
abbrev Q5:=@abs_of_pos
abbrev Q6:=@abs_of_nonneg
abbrev q0:=@sq_nonneg
abbrev l1:=@lt_trans
abbrev l2:=@le_trans
abbrev l3:=@lt_of_lt_of_le
abbrev l4:=@lt_of_le_of_lt
abbrev j0:=@intervalIntegrable_iff_integrableOn_Ioo_of_le
abbrev j1:=@intervalIntegrable_const
abbrev n0:=@nhdsWithin_le_nhds
abbrev n1:=@self_mem_nhdsWithin
abbrev a3:=@abs_mul
abbrev a4:=@abs_add_le
abbrev cK:=@continuous_const
abbrev n2:=@Real.norm_eq_abs
abbrev n3:=@MeasureTheory.setIntegral_congr_fun
abbrev sP{x:O}(h:0<x):=s0.mpr h
abbrev sQ{a b:O}(h:a<b):=sub_pos.mpr h
abbrev sA{a b:O}(h:|a|<=b):=abs_le.mp h
abbrev sB{a b:O}(h:-b<=a/\a<=b):=abs_le.mpr h
abbrev C3{s:Set O}:l cos s:=continuous_cos.continuousOn
abbrev C4{s:Set O}:l sin s:=continuous_sin.continuousOn
abbrev C5{s:Set O}:l arccos s:=continuous_arccos.continuousOn
abbrev kM{α:Type*}[TopologicalSpace α]{s:Set α}{c:O}{f:α->O}(hf:l f s):=(kC (c:=c)).mul hf
abbrev kP{α β γ:Type*}[TopologicalSpace α][TopologicalSpace β][TopologicalSpace γ]{s:Set α}{c:γ}{f:α->β}(hf:l f s):=(kC (c:=c)).prodMk hf
abbrev Q7{α:Type*}[TopologicalSpace α]{c:O}{f:α->O}(hf:Continuous f):=(cK (y:=c)).sub hf
abbrev kU{α:Type*}[TopologicalSpace α]{c:O}{f:α->O}(hf:Continuous f):=(cK (y:=c)).mul hf
abbrev Ii{f:O->O}{a b:O}(h:l f (Icc a b))(hab:a<=b):=h.intervalIntegrable_of_Icc (μ:=volume) hab
abbrev Ec{α β:Type*}[TopologicalSpace α][SeminormedAddGroup β]{s:Set α}{f:α->β}(hs:IsCompact s)(hf:l f s):=hs.exists_bound_of_continuousOn hf
abbrev Cw{α β:Type*}[TopologicalSpace α][TopologicalSpace β]{f:α->β}{x:α}{s:Set α}(h:ContinuousAt f x):=h.continuousWithinAt (s:=s)
abbrev Cc{α β γ:Type*}[TopologicalSpace α][TopologicalSpace β][TopologicalSpace γ]{g:β->γ}{f:α->β}{s:Set α}(hg:Continuous g)(hf:l f s):=hg.comp_continuousOn hf
abbrev Dw{f:O->O}{f' x:O}{s:Set O}(h:DA f f' x):=h.hasDerivWithinAt (s:=s)
abbrev Co{α β:Type*}[TopologicalSpace α][TopologicalSpace β]{f:α->β}{s:Set α}(h:Continuous f):=h.continuousOn (s:=s)
abbrev SA{α β:Type*}[Preorder α][Preorder β](f:α->β)(s:Set α):=StrictAntiOn f s
abbrev Q8:=@add_le_add
abbrev Q9:=@mul_le_mul
abbrev Qa:=@min_le_left
abbrev Qb:=@min_le_right
abbrev Qc:=@le_max_left
abbrev Qd:=@le_max_right
abbrev Qe:=@le_rfl
abbrev Qf:=@sub_nonneg
abbrev Qg:=@div_pos
abbrev Qh:=@div_nonneg
abbrev Qi:=@mul_pos
abbrev Qj:=@mul_nonneg
abbrev Qk:=@pow_pos
abbrev Ql:=@pow_le_pow_left₀
abbrev Qm:=@abs_sub
abbrev Qn:=@abs_div
abbrev Qo:=@abs_neg
abbrev Qp:=@abs_le
abbrev Qq:=@abs_pow
abbrev Qr:=@norm_div
abbrev Qt:=@norm_of_nonneg
abbrev Qu:=@norm_nonneg
abbrev Qv:=@mem_of_superset
abbrev Qw:=@inter_mem
abbrev Qx:=@eventually_of_mem
abbrev Qy:=@Iio_mem_nhds
abbrev Qz:=@Ioi_mem_nhds
abbrev W0:=@Ioo_mem_nhds
abbrev W1:=@Icc_subset_Icc
abbrev W2:=@Icc_subset_Icc_left
abbrev W3:=@Icc_subset_Icc_right
abbrev W4:=@left_mem_Icc
abbrev W5:=@right_mem_Icc
abbrev W6:=@interior_Icc
abbrev W7:=@hasDerivAt_id
abbrev W8:=@hasDerivAt_cos
abbrev W9:=@hasDerivAt_sin
abbrev Wa:=@continuous_cos
abbrev Wb:=@continuous_sin
abbrev Wc:=@continuous_id
abbrev Wd:=@strictAntiOn_cos
abbrev We:=@strictAntiOn_of_deriv_neg
abbrev Wf:=@strictMonoOn_of_deriv_pos
abbrev Wg:=@intermediate_value_Icc
abbrev Wh:=@intermediate_value_Icc'
abbrev Wi:=@arccos_nonneg
abbrev Wj:=@arccos_le_arccos
abbrev Wk:=@arccos_zero
abbrev Wl:=@sin_pi_div_two
abbrev Wm:=@cos_zero
abbrev Wn:=@cos_arccos
abbrev Wo:=@arccos_cos
abbrev Wp:=@cos_nonneg_of_mem_Icc
abbrev Wq:=@sin_nonneg_of_nonneg_of_le_pi
abbrev Wr:=@cos_pos_of_mem_Ioo
abbrev Ws:=@sin_pos_of_pos_of_lt_pi
abbrev Wt:=@sin_sq_add_cos_sq
abbrev Wu:=@Real.cos_le_one
abbrev Wv:=@Real.sin_le_one
abbrev Ww:=@Real.abs_cos_le_one
abbrev Wx:=@Real.abs_sin_le_one
abbrev Wy:=@zero_le_one
abbrev Wz:=@zero_lt_one
abbrev J0:=@mul_ne_zero
abbrev J1:=@pow_ne_zero
abbrev J2:=@div_le_one
abbrev J3:=@div_le_iff₀
abbrev J4:=@div_lt_iff₀
abbrev J5:=@eq_div_iff
abbrev J6:=@mul_comm
abbrev J7:=@add_zero
abbrev J8:=@zero_add
abbrev J9:=@mul_zero
abbrev Ja:=@mul_one
abbrev Jb:=@one_mul
abbrev Jc:=@sub_zero
abbrev Jd:=@sub_self
abbrev Je:=@neg_zero
abbrev Jf:=@neg_neg
abbrev Jg:=@neg_sq
abbrev Jh:=@one_pow
abbrev Ji:=@div_pow
abbrev Jj:=@sq_abs
abbrev Jk:=@sq_pos_of_pos
abbrev Jl:=@not_le
abbrev Jm:=@not_lt
abbrev Jn:=@eq_or_lt_of_le
abbrev Jo:=@exists_hasDerivAt_eq_slope
abbrev Jp:=@intervalIntegral.integral_eq_sub_of_hasDerivAt
abbrev Jq:=@intervalIntegral.integral_hasDerivAt_right
abbrev Jr:=@continuousWithinAt_const
abbrev Jt:=@Eventually.of_forall
abbrev Ju:=@Metric.continuousWithinAt_iff
abbrev Jv:=@Metric.uniformContinuousOn_iff
abbrev Jw:=@abs_sub_comm
abbrev Jx:=@one_div_le_one_div_of_le
abbrev Jy:=@Prod.dist_eq
abbrev Jz:=@dist_self
abbrev Y0:=@max_eq_left
abbrev Y1:=@Real.arctan_mono
abbrev Y2:=@arctan_lt_pi_div_two
abbrev Y3:=@arctan_one
abbrev Y4:=@mul_one_div
abbrev Y5:=@mul_div_cancel_right₀
abbrev Y6:=@lt_min
abbrev Y7:=@le_min
abbrev Y8:=@lt_of_le_of_ne
abbrev Y9:=@abs_of_neg
abbrev Ya:=@mem_Iio
abbrev Yb:=@mem_Ioi
abbrev Yc:=@abs_two
abbrev Yd:=@abs_zero
abbrev Ye:=@hasDerivWithinAt_id
abbrev Yf:=@arctan_strictMono
abbrev Yg:=@arccos_lt_arccos
abbrev Yh:=@le_div_iff₀
abbrev Yi:=@continuous_iff_continuousAt
abbrev Yj:=@hasDerivWithinAt_const
abbrev Yk:=@MeasureTheory.integral_zero
abbrev Yl:=@integral_integral_swap
abbrev Ym:=@Function.invFunOn_mem
abbrev Yn:=@Function.invFunOn_eq
abbrev Yo:=@Function.invFunOn
abbrev Yp:=@lt_trichotomy
abbrev Yq:=@mul_eq_zero
abbrev Yr:=@one_div_one_div
abbrev Ys:=@tendsto_nhds_unique
abbrev Yt:=@isOpen_Ioo
abbrev Yu:=@dist_nonneg
abbrev Yv:=@abs_of_nonpos
abbrev Yw:=@mul_le_of_le_one_right
abbrev Yx:=@Real.sin_le_sin_of_le_of_le_pi_div_two
abbrev Yy:=@Real.strictMonoOn_tan
abbrev Yz:=@le_of_lt
abbrev Z0:=@ne_of_gt
abbrev Z1:=@ne_of_lt
abbrev Z2:=@pi_pos
abbrev Z3:=@continuous_fst
abbrev Z4:=@continuous_snd
abbrev Z5:=@two_ne_zero
abbrev Z6:=@add_nonneg
abbrev Z7:=@mul_lt_mul_of_pos_left
abbrev Z8:=@div_le_div_iff₀
abbrev Z9:=@max_lt_iff
abbrev Za:=@intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
abbrev Zb:=@ENNReal.ofReal
abbrev Zc:=@WithLp.toLp
abbrev Zd:=@ContinuousMap.dist_apply_le_dist
abbrev Zf:=@Or.inl
abbrev Zg:=@Or.inr
abbrev Zh:=@dist_le_pi_dist
abbrev Zi:=@uIcc_of_ge
abbrev Zj:=@div_eq_inv_mul
abbrev Zk:=@integral_indicator
abbrev Zl:=@sqrt_mul
abbrev Zm:=@setIntegral_congr_fun
abbrev Zn:=@intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
abbrev Zo:=@measurableSet_lt
abbrev Zp:=@EuclideanSpace.norm_eq
abbrev Zq:=@intervalIntegral.integral_comp_mul_deriv'
abbrev Zr:=@Measurable.aestronglyMeasurable
abbrev Zs:=@intervalIntegral.integral_same
abbrev Zt:=@ENNReal.ofReal_le_ofReal
abbrev Zu:=@intervalIntegral.integral_comp_mul_add
abbrev Zv:=@integral_Icc_eq_integral_Ioc
abbrev Zw:=@lintegral_indicator
abbrev Zx:=@ofReal_integral_eq_lintegral_ofReal
abbrev Zy:=@measurable_fst
abbrev Zz:=@integral_const_mul
abbrev V0:=@continuousWithinAt_of_dominated
abbrev V1:=@intervalIntegrable_iff_integrableOn_Ioc_of_le
abbrev V2:=@measurable_snd
abbrev V3:=@measurable_const
abbrev V4:=@Metric.tendsto_nhdsWithin_nhds
abbrev V5:=@ENNReal.ofReal_lt_top
abbrev V6:=@intervalIntegral.integral_comp_mul_left
abbrev V7:=@le_abs_self
abbrev V8:=@sub_add_cancel
abbrev V9:=@lt_irrefl
abbrev Va:=@zero_sub
abbrev Vb:=@sqrt_one
abbrev Vc:=@sqrt_sq_eq_abs
abbrev E3:=OMA.S_mo_70391.E
abbrev E2:=EuclideanSpace O (Fin 2)
lemma H4:LipschitzWith 1 (WithLp.ofLp:E2->(Fin 2->O)):=by
 refine LipschitzWith.of_dist_le_mul fun x y=>?_
 rw[NNReal.coe_one,Jb,dist_pi_le_iff Yu];intro i;rw[EuclideanSpace.dist_eq];have a:dist (x.ofLp i) (y.ofLp i)^2<=∑ j:Fin 2,dist (x.ofLp j) (y.ofLp j)^2:=Finset.single_le_sum (f:=fun j=>dist (x.ofLp j) (y.ofLp j)^2) (fun j _=>q0 _) (Finset.mem_univ i)
 calc
  dist (x.ofLp i) (y.ofLp i)
  =√(dist (x.ofLp i) (y.ofLp i)^2):=(sqrt_sq Yu).symm
  _<=√(∑ j:Fin 2,dist (x.ofLp j) (y.ofLp j)^2):=s3 a
lemma H5 : LipschitzWith ⟨√2,s1 2⟩ (Zc 2:(Fin 2->O)->E2):=by
 refine LipschitzWith.of_dist_le_mul fun x y=>?_
 rw[EuclideanSpace.dist_eq];have a:∑ i:Fin 2,dist (x i) (y i)^2<=2*dist x y^2:=by rw[Fin.sum_univ_two];have c:dist (x 0) (y 0)<=dist x y:=Zh x y 0;have b:dist (x 1) (y 1)<=dist x y:=Zh x y 1;nlinarith[q0 (dist x y-dist (x 0) (y 0)),q0 (dist x y-dist (x 1) (y 1)),Yu (x:=x 0) (y:=y 0),Yu (x:=x 1) (y:=y 1)]
 calc
  √(∑ i:Fin 2,dist (x i) (y i)^2)
  <=√(2*dist x y^2):=s3 a
  _=√2*√(dist x y^2):=Zl (by norm_num) _
  _=√2*dist x y:=by rw[sqrt_sq Yu]
lemma Ft (s:Set E2) : volume ((WithLp.ofLp:E2->(Fin 2->O)) '' s)=volume s:=by
 have b:MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2->O)) volume volume:=PiLp.volume_preserving_toLp (Fin 2)
 have a:(MeasurableEquiv.toLp 2 (Fin 2->O)) ⁻¹' s =(WithLp.ofLp:E2->(Fin 2->O)) '' s:=by
  ext x
  constructor
  . intro c;exact⟨Zc 2 x,c,rfl⟩
  . rintro ⟨y,hy,rfl⟩;simpa using hy
 rw[← a];exact b.measure_preimage_equiv s
lemma Gr (s:Set E2):volume s<=μH[2] s:=by have b:μH[2] ((WithLp.ofLp:E2->(Fin 2->O)) '' s)<=(1:NNReal)^(2:O)*μH[2] s:=H4.hausdorffMeasure_image_le (by norm_num) s;have a:(μH[2]:Measure (Fin 2->O))=volume:=(by simpa using (hausdorffMeasure_pi_real (ι:=Fin 2)));rw[← Ft s,← a];simpa using b
lemma Fm (s:Set E2):μH[2] s<=2*volume s:=by
 have f:=H5.hausdorffMeasure_image_le (d:=2) (by norm_num) ((WithLp.ofLp:E2->(Fin 2->O)) '' s);have a:(Zc 2:(Fin 2->O)->E2) '' ((WithLp.ofLp:E2->(Fin 2->O)) '' s)=s:=(by ext x;simp);rw[a] at f;have b:(μH[2]:Measure (Fin 2->O))=volume:=(by simpa using (hausdorffMeasure_pi_real (ι:=Fin 2)));rw[b,Ft s] at f;let k:NNReal:=⟨√2,s1 2⟩
 have g:((k:ENNReal)^(2:O))=2:=by
  have c:k^2=(2:NNReal):=NNReal.coe_injective (by
   rw[NNReal.coe_pow];exact s2 (by norm_num))
  rw[show (2:O)=((2:ℕ):O) by norm_num,ENNReal.rpow_natCast,← ENNReal.coe_pow,c];norm_num
 rwa[g] at f
lemma Fk : (μH[2]:Measure E2).IsAddLeftInvariant:=by
 refine⟨fun a=>?_⟩
 ext s hs;rw[Measure.map_apply (measurable_const_add a) hs]
 have b:(fun x:E2=>a+x) ⁻¹' s=(fun x:E2=>-a+x) '' s:=by
  ext x;constructor
  . intro c;exact⟨a+x,c,by abel_nf⟩
  . rintro ⟨y,hy,rfl⟩;simpa[add_neg_cancel_left] using hy
 rw[b];exact (isometry_add_left (-a)).hausdorffMeasure_image (Zf (by norm_num)) s
lemma Di : IsFiniteMeasureOnCompacts (μH[2]:Measure E2):=by
 refine⟨fun K a=>?_⟩
 exact (Fm K).trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top a.measure_lt_top)
lemma Fr : (μH[2]:Measure E2).IsOpenPosMeasure:=by
 refine⟨fun U b a=>?_⟩
 exact Z0 (l3 (b.measure_pos volume a) (Gr U))
theorem B5 : ∃ a:NNReal,0< a/\(μH[2]:Measure E2)=a • (volume:Measure E2):=by
 have:(μH[2]:Measure E2).IsAddLeftInvariant:=Fk
 have:IsFiniteMeasureOnCompacts (μH[2]:Measure E2):=Di
 have:(μH[2]:Measure E2).IsOpenPosMeasure:=Fr
 have:(μH[2]:Measure E2).IsAddHaarMeasure:=⟨⟩
 refine⟨(μH[2]:Measure E2).addHaarScalarFactor volume,Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,Measure.isAddLeftInvariant_eq_smul (μH[2]:Measure E2) volume⟩
def C2:NNReal:=B5.choose
lemma Me:0< C2:=B5.choose_spec.1
lemma Gn:(μH[2]:Measure E2)=C2 • (volume:Measure E2):=B5.choose_spec.2
def Ho:E2 ≃ᵐ O × O:=(MeasurableEquiv.toLp 2 (Fin 2->O)).symm.trans (MeasurableEquiv.finTwoArrow)
lemma Fx : MeasurePreserving Ho (volume:Measure E2) (volume:Measure (O × O)):=by have b:MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2->O)).symm (volume:Measure E2) (volume:Measure (Fin 2->O)):=PiLp.volume_preserving_ofLp (Fin 2);have a:MeasurePreserving (MeasurableEquiv.finTwoArrow (α:=O)) (volume:Measure (Fin 2->O)) (volume:Measure (O × O)):=volume_preserving_finTwoArrow O;exact a.comp b
lemma Dl {S:Set O} (s:MeasurableSet S) {g:O->O} (b:Measurable g) (k:∀ p∈S,0<=g p) (d:IntegrableOn g S volume) : volume {v:E2 | v 0∈S/\|v 1|<=g (v 0)} =Zb (2*∫ p in S,g p):=by
 let A:Set (O × O):={z | z.1∈S/\|z.2|<=g z.1};have n:Ho ⁻¹' A={v:E2 | v 0∈S/\|v 1|<=g (v 0)}:=(by ext v;rfl);rw[← n,Fx.measure_preimage_equiv A];have a:MeasurableSet A:=(s.preimage Zy).inter (measurableSet_le (measurable_abs.comp V2) (b.comp Zy));rw[← lintegral_indicator_one a];change ∫⁻ z:O × O,A.indicator (fun _=>(1:ENNReal)) z ∂(volume.prod volume)=_;rw[lintegral_prod (fun z:O × O=>A.indicator (fun _=>(1:ENNReal)) z) (V3.indicator a).aemeasurable]
 have f:∀ p:O,∫⁻ q:O,A.indicator (fun _=>(1:ENNReal)) (p,q) =S.indicator (fun p=>Zb (2*g p)) p:=by
  intro p
  by_cases m:p∈S
  .
   simp only[id0 m];have h:{q:O | (p,q)∈A}=Icc (-g p) (g p):=by ext q;simp[A,m,Qp]
   have r:(fun q:O=>A.indicator (fun _=>(1:ENNReal)) (p,q)) =(Icc (-g p) (g p)).indicator 1:=by
    ext q
    by_cases hq:(p,q)∈A
    . have j:q∈Icc (-g p) (g p):=(by simpa[← h] using hq);simp[hq,j]
    . have j:q ∉ Icc (-g p) (g p):=(by simpa[← h] using hq);simp[hq,j]
   rw[r,lintegral_indicator_one m0,Real.volume_Icc];congr 1;ring
  . simp only[ic m];have i:∀ q:O,A.indicator (fun _=>(1:ENNReal)) (p,q)=0:=fun q=>(by simp[A,m]);simp_rw[i];simp
 simp_rw[f];rw[Zw s];have c:IntegrableOn (fun p=>2*g p) S volume:=d.const_mul 2;rw[← Zx c (ae_restrict_of_forall_mem s fun p m=>Qj (by norm_num) (k p m))];rw[Zz]
lemma Bs : ∫ u in (-1:O)..1,√(1-u^2)=π/2:=by
 have c:=Zq (f:=sin) (f':=cos) (g:=fun u=>√(1-u^2)) (a:=-(π/2)) (b:=π/2) (fun x _=>W9 x)
  C3
  (by fun_prop)
 rw[Real.sin_neg,Wl] at c;simp only[Function.comp_apply] at c;rw[← c]
 have k:∫ x in -(π/2)..(π/2),√(1-sin x^2)*cos x =∫ x in -(π/2)..(π/2),(1+cos (2*x))/2:=by
  refine i2 fun x q=>?_
  rw[u0 (by linarith[Z2])] at q;have d:0<=cos x:=Wp q;have p:1-sin x^2=cos x^2:=(by linarith[Wt x]);rw[p,sqrt_sq d];have r:cos (2*x)=2*cos x^2-1:=Real.cos_two_mul x;linarith
 rw[k];have h:∀ x∈uIcc (-(π/2)) (π/2),DA (fun t=>t/2+sin (2*t)/4) ((1+cos (2*x))/2) x:=(by intro x _;have p:DA (fun t:O=>t/2) (1/2) x:=(W7 x).div_const 2;have r:DA (fun t:O=>sin (2*t)/4) (cos (2*x)*(2*1)/4) x:=((W9 (2*x)).comp x ((W7 x).const_mul 2)).div_const 4;have n:=p.add r;have m:(1/2:O)+cos (2*x)*(2*1)/4=(1+cos (2*x))/2:=(by ring);rwa[m] at n);rw[Jp h ((Continuous.intervalIntegrable (by fun_prop) _ _))];have j:sin (2*(π/2))=0:=by rw[mul_div_cancel₀ _ (by norm_num)];exact Real.sin_pi
 have i:sin (2*-(π/2))=0:=by
  have:2*-(π/2)=-π:=by ring
  rw[this,Real.sin_neg,Real.sin_pi,Je]
 rw[j,i];ring
def K6 (f:O->O) (a b:O):Set E3:={x:E3 | x 0∈Icc a b/\(x 1)^2+(x 2)^2<=(f (x 0))^2}
lemma Ha {f:O->O} {a b:O} (s:a<=b) (c:l f (Icc a b)) : IsCompact (K6 f a b):=by
 obtain⟨M,w⟩:=(Ec Q2) c;have t:0<=M:=l2 (Qu (f a)) (w a (W4.mpr s));let R:O:=max (max |a| |b|) M+1
 have j:0< R:=by
  have:0<=max (max |a| |b|) M:=l2 t (Qd _ _)
  linarith
 have p:K6 f a b⊆Metric.closedBall 0 (√3*R):=by
  intro x q;rw[Metric.mem_closedBall,dist_zero_right,Zp]
  have k:|x 0|<=R:=by
   have:|x 0|<=max |a| |b|:=sB ⟨by linarith[q.1.1,neg_abs_le a,Qc |a| |b|],by linarith[q.1.2,V7 b,Qd |a| |b|]⟩
   linarith[Qc (max |a| |b|) M]
  have A:|f (x 0)|<=M:=(by simpa[n2] using w (x 0) q.1);have E:(x 1)^2+(x 2)^2<=R^2:=(by have z:(f (x 0))^2<=M^2:=(by nlinarith[Jj (f (x 0)),o (f (x 0))]);have B:M<=R:=(by linarith[Qd (max |a| |b|) M]);have v:M^2<=R^2:=(by nlinarith);linarith[q.2]);have m:∑ i:Fin 3,‖x.ofLp i‖^2<=3*R^2:=by rw[Fin.sum_univ_three];simp only[n2,Jj];nlinarith[Jj (x 0),o (x 0)]
  calc
   √(∑ i:Fin 3,‖x.ofLp i‖^2)
   <=√(3*R^2):=s3 m
   _=√3*√(R^2):=Zl (by norm_num) _
   _=√3*R:=by rw[sqrt_sq j.le]
 have g:IsClosed (K6 f a b):=(by rw[← isSeqClosed_iff_isClosed];intro u x r d;have y:Tendsto (fun n=>(u n) 0) atTop (𝓝 (x 0)):=(EuclideanSpace.proj (0:Fin 3)).continuous.tendsto x |>.comp d;have F:Tendsto (fun n=>(u n) 1) atTop (𝓝 (x 1)):=(EuclideanSpace.proj (1:Fin 3)).continuous.tendsto x |>.comp d;have D:Tendsto (fun n=>(u n) 2) atTop (𝓝 (x 2)):=(EuclideanSpace.proj (2:Fin 3)).continuous.tendsto x |>.comp d;have k:x 0∈Icc a b:=isClosed_Icc.mem_of_tendsto y (Jt fun n=>(r n).1);have h:Tendsto (fun n=>f ((u n) 0)) atTop (𝓝 (f (x 0))):=(c (x 0) k).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ y (Jt fun n=>(r n).1));refine⟨k,le_of_tendsto_of_tendsto ((F.pow 2).add (D.pow 2)) (h.pow 2) (Jt fun n=>(r n).2)⟩);exact (isCompact_closedBall (0:E3) (√3*R)).of_isClosed_subset g p
lemma Hp {f:O->O} {a b:O} (g:∀ t∈Icc a b,0<=f t) (h:ConcaveOn O (Icc a b) f) : Convex O (K6 f a b):=by
 intro x s y r c d D B q
 have E:(c • x+d • y) 0∈Icc a b:=by
  have:(c • x+d • y) 0=c*x 0+d*y 0:=rfl
  rw[this];exact c0 a b s.1 r.1 D B q
 refine⟨E,?_⟩
 have G:√((x 1)^2+(x 2)^2)<=f (x 0):=(by rw[← sqrt_sq (g _ s.1)];exact s3 s.2);have F:√((y 1)^2+(y 2)^2)<=f (y 0):=by rw[← sqrt_sq (g _ r.1)];exact s3 r.2
 have m:√((c*x 1+d*y 1)^2+(c*x 2+d*y 2)^2) <=c*√((x 1)^2+(x 2)^2)+d*√((y 1)^2+(y 2)^2):=by
  have v:x 1*y 1+x 2*y 2 <=√((x 1)^2+(x 2)^2)*√((y 1)^2+(y 2)^2):=by
   have u:(x 1*y 1+x 2*y 2)^2<=((x 1)^2+(x 2)^2)*((y 1)^2+(y 2)^2):=by nlinarith[q0 (x 1*y 2-x 2*y 1)]
   calc
    x 1*y 1+x 2*y 2
    <=√((x 1*y 1+x 2*y 2)^2):=l2 (V7 _) (by rw[Vc])
    _<=√(((x 1)^2+(x 2)^2)*((y 1)^2+(y 2)^2)):=s3 u
    _=√((x 1)^2+(x 2)^2)*√((y 1)^2+(y 2)^2):=Zl (by positivity) _
  rw[Real.sqrt_le_left (by positivity)];have p:√((x 1)^2+(x 2)^2)^2=(x 1)^2+(x 2)^2:=s2 (by positivity);have n:√((y 1)^2+(y 2)^2)^2=(y 1)^2+(y 2)^2:=s2 (by positivity);have A:2*c*d*(x 1*y 1+x 2*y 2) <=2*c*d*(√((x 1)^2+(x 2)^2)*√((y 1)^2+(y 2)^2)):=d3 v (by positivity);have k:(c*x 1+d*y 1)^2+(c*x 2+d*y 2)^2 =c^2*((x 1)^2+(x 2)^2)+d^2*((y 1)^2+(y 2)^2) + 2*c*d*(x 1*y 1+x 2*y 2):=(by ring);have j:(c*√((x 1)^2+(x 2)^2)+d*√((y 1)^2+(y 2)^2))^2 =c^2*√((x 1)^2+(x 2)^2)^2+d^2*√((y 1)^2+(y 2)^2)^2 + 2*c*d*(√((x 1)^2+(x 2)^2)*√((y 1)^2+(y 2)^2)):=(by ring);rw[k,j,p,n];linarith
 have w:√((c*x 1+d*y 1)^2+(c*x 2+d*y 2)^2)<=f (c*x 0+d*y 0):=by
  calc
   √((c*x 1+d*y 1)^2+(c*x 2+d*y 2)^2)
   <=c*√((x 1)^2+(x 2)^2)+d*√((y 1)^2+(y 2)^2):=m
   _<=c*f (x 0)+d*f (y 0):=by nlinarith
   _<=f (c*x 0+d*y 0):=h.2 s.1 r.1 D B q
 have z:((c • x+d • y) 1)^2+((c • x+d • y) 2)^2 =(c*x 1+d*y 1)^2+(c*x 2+d*y 2)^2:=rfl;have i:(c • x+d • y) 0=c*x 0+d*y 0:=rfl;rw[z,i];have H:0<=f (c*x 0+d*y 0):=g _ (by simpa[i] using E);rw[← s2 (by positivity:(0:O)<=(c*x 1+d*y 1)^2+(c*x 2+d*y 2)^2)];nlinarith[s1 ((c*x 1+d*y 1)^2+(c*x 2+d*y 2)^2)]
lemma G1 {f:O->O} {a b:O} (m:a<=-1/2) (k:1/2<=b) (d:∀ t∈Icc (-1/2:O) (1/2),f t=√(1-t^2)) : (interior (K6 f a b)).Nonempty:=by
 refine⟨0,mem_interior.mpr ⟨Metric.ball 0 (1/2),?_,Metric.isOpen_ball,Metric.mem_ball_self (by norm_num)⟩⟩
 intro x j;rw[Metric.mem_ball,dist_zero_right,Zp] at j
 have h:(x 0)^2+(x 1)^2+(x 2)^2<1/4:=by
  have g:∑ i:Fin 3,‖x.ofLp i‖^2<(1/2:O)^2:=by
   have:=s2 (Finset.sum_nonneg fun i (_:i∈Finset.univ)=>q0 ‖x.ofLp i‖)
   nlinarith[s1 (∑ i:Fin 3,‖x.ofLp i‖^2)]
  rw[Fin.sum_univ_three] at g;simp only[n2,Jj] at g;linarith
 have c:x 0∈Icc (-1/2:O) (1/2):=(by constructor <;> nlinarith[q0 (x 1),q0 (x 2)]);refine⟨⟨by linarith[c.1],by linarith[c.2]⟩,?_⟩;rw[d (x 0) c,s2 (by nlinarith[c.1,c.2])];linarith
lemma Hu (K:Set E3) (u:E3) : OMA.S_mo_70391.maxSection K (-u)=OMA.S_mo_70391.maxSection K u:=by
 unfold OMA.S_mo_70391.maxSection;refine le_antisymm ?_ ?_
 .
  refine iSup_le fun t=>?_
  refine le_iSup_of_le (-t) ?_
  have a:K∩{x:E3 | inner O (-u) x=t}=K∩{x:E3 | inner O u x=-t}:=(by ext x;simp only[mem_inter_iff,mem_ofPred_eq,inner_neg_left];exact⟨fun ⟨b,c⟩=>⟨b,by linarith⟩,fun ⟨b,c⟩=>⟨b,by linarith⟩⟩);rw[a]
 .
  refine iSup_le fun t=>?_
  refine le_iSup_of_le (-t) ?_
  have a:K∩{x:E3 | inner O u x=t}=K∩{x:E3 | inner O (-u) x=-t}:=(by ext x;simp only[mem_inter_iff,mem_ofPred_eq,inner_neg_left];exact⟨fun ⟨b,c⟩=>⟨b,by linarith⟩,fun ⟨b,c⟩=>⟨b,by linarith⟩⟩);rw[a]
def Fe (c s:O) (x:E3):E3:=Zc 2 ![x 0,c*x 1+s*x 2,-s*x 1+c*x 2]
lemma Hv {c s:O} (a:c^2+s^2=1):Isometry (Fe c s):=by
 refine Isometry.of_dist_eq fun x y=>?_
 simp only[EuclideanSpace.dist_eq,Fin.sum_univ_three,Fe,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,dist_eq,Jj];congr 1;linear_combination ((x 1-y 1)^2+(x 2-y 2)^2)*a
lemma Fn {f:O->O} {a b c s:O} (k:c^2+s^2=1) : Fe c s '' K6 f a b=K6 f a b:=by
 have d:∀ x:E3,Fe c s (Fe c (-s) x)=x:=by
  intro x;ext i;fin_cases i
  . simp[Fe]
  . simp[Fe];linear_combination (x 1)*k
  . simp[Fe];linear_combination (x 2)*k
 have h:∀ {j g:O},j^2+g^2=1 ->∀ x∈K6 f a b,Fe j g x∈K6 f a b:=(by intro j g q x m;refine⟨m.1,?_⟩;change (j*x 1+g*x 2)^2+(-g*x 1+j*x 2)^2<=(f (x 0))^2;have n:(j*x 1+g*x 2)^2+(-g*x 1+j*x 2)^2 =(j^2+g^2)*((x 1)^2+(x 2)^2):=(by ring);rw[n,q,Jb];exact m.2);ext y;constructor
 . rintro ⟨x,m,rfl⟩;exact h k x m
 . intro p;refine⟨Fe c (-s) y,h (by linarith) y p,d y⟩
lemma G2 (f:O->O) (a b:O) (u:E3) (J:‖u‖=1) : OMA.S_mo_70391.maxSection (K6 f a b) u =OMA.S_mo_70391.maxSection (K6 f a b) (Zc 2 ![-|u 0|,√(1-(u 0)^2),0]):=by
 suffices h:∀ v:E3,‖v‖=1->v 0<=0 ->OMA.S_mo_70391.maxSection (K6 f a b) v =OMA.S_mo_70391.maxSection (K6 f a b) (Zc 2 ![v 0,√(1-(v 0)^2),0]) by
  by_cases h0:u 0<=0
  . rw[Yv h0,Jf];exact h u J h0
  .
   have B:(-u) 0<=0:=(by change -(u 0)<=0;linarith);rw[← Hu,h (-u) (by rw[norm_neg,J]) B]
   have z:(Zc 2 ![(-u) 0,√(1-((-u) 0)^2),0]:E3) =Zc 2 ![-|u 0|,√(1-(u 0)^2),0]:=by
    ext i;fin_cases i
    . change -(u 0)=-|u 0|;rw[Q5 (Jl.mp h0)]
    . change √(1-(-(u 0))^2)=√(1-(u 0)^2);ring_nf
    . rfl
   rw[z]
 intro v K _;have E:(v 0)^2+(v 1)^2+(v 2)^2=1:=(by have A:‖v‖^2=1:=(by rw[K,Jh]);rw[Zp,s2 (Finset.sum_nonneg fun _ _=>q0 _),Fin.sum_univ_three] at A;simpa[n2,Jj] using A);let k:O:=√((v 1)^2+(v 2)^2);have j:k=√(1-(v 0)^2):=by dsimp[k];congr 1;linarith
 by_cases hρ0:k=0
 .
  have H:(v 1)^2+(v 2)^2=0:=by
   have:=congrArg (·^2) hρ0
   rw[s2 (by positivity)] at this;linarith
  have G:v 1=0:=(by nlinarith[q0 (v 2)]);have F:v 2=0:=by nlinarith[q0 (v 1)]
  have r:v=Zc 2 ![v 0,√(1-(v 0)^2),0]:=by
   ext i;fin_cases i
   . rfl
   . simp[G,← j,hρ0]
   . simp[F]
  rw[← r]
 .
  have d:0< k:=Y8 (s1 _) (Ne.symm hρ0);have m:k^2=(v 1)^2+(v 2)^2:=s2 (by positivity);let c:O:=v 1/k;let s:O:=v 2/k;have p:c^2+s^2=1:=(by dsimp[c,s];rw[Ji,Ji,← add_div,← m,div_self (Z0 (Jk d))]);let w:E3:=Zc 2 ![v 0,√(1-(v 0)^2),0];have g:∀ x:E3,inner O w (Fe c s x)=inner O v x:=(by intro x;simp only[EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Fin.sum_univ_three,w,Fe,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,← j];dsimp[c,s];field_simp[Z0 d];ring);unfold OMA.S_mo_70391.maxSection;congr 1;ext t
  have D:Fe c s '' (K6 f a b∩{x:E3 | inner O v x=t}) =K6 f a b∩{y:E3 | inner O w y=t}:=by
   ext y;constructor
   .
    rintro ⟨x,⟨n,hxv⟩,rfl⟩
    exact⟨by rw[← Fn p];exact⟨x,n,rfl⟩,by change inner O w (Fe c s x)=t;rw[g];exact hxv⟩
   .
    rintro ⟨hyK,hyw⟩
    have q:y∈Fe c s '' K6 f a b:=by rwa[Fn p]
    rcases q with ⟨x,n,rfl⟩
    exact⟨x,⟨n,by change inner O v x=t;rw[← g];exact hyw⟩,rfl⟩
  rw[← D,(Hv p).hausdorffMeasure_image (Zf (by norm_num))]
lemma Dm {f:O->O} {a b s h:O} (h3:a<=b) (_hs:0<=s) (K:l f (Icc a b)) :
  let u:E3:=Zc 2 ![-s/√(1+s^2),1/√(1+s^2),0];μH[2] (K6 f a b∩{x:E3 | inner O u x=h/√(1+s^2)}) =(C2:ENNReal)*Zb (2*√(1+s^2)*∫ D in Icc a b,√(max 0 ((f D)^2-(s*D+h)^2))):=by
 intro u;set r:O:=√(1+s^2);have c:0< r:=sP (by positivity);have Q:r^2=1+s^2:=s2 (by positivity);let ι:E2->E3:=fun v=>Zc 2 ![v 0/r,s*v 0/r+h,v 1]
 have hι_iso:Isometry ι:=by
  refine Isometry.of_dist_eq fun x y=>?_
  simp only[EuclideanSpace.dist_eq,Fin.sum_univ_three,Fin.sum_univ_two,ι,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,dist_eq,Jj];congr 1;have P:(x 0/r-y 0/r)^2+(s*x 0/r+h-(s*y 0/r+h))^2 =((1+s^2)/r^2)*(x 0-y 0)^2:=(by ring);rw[P,Q,div_self (by positivity),Jb]
 have E:∀ x:E3,inner O u x=h/r↔x 1=s*x 0+h:=by
  intro x;simp only[EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Fin.sum_univ_three,u,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons];have H:r≠0:=c.ne';change x 0*(-s/r)+x 1*(1/r)+x 2*0=h/r↔x 1=s*x 0+h
  constructor
  . intro L;have z:=congrArg (·*r) L;field_simp[H] at z;linarith
  . intro L;rw[L];field_simp[H];ring
 let g:O->O:=fun p=>√(max 0 ((f (p/r))^2-(s*(p/r)+h)^2));let S:Set O:=Icc (r*a) (r*b);let T:Set O:={p∈S | (s*(p/r)+h)^2<=(f (p/r))^2};let A:Set E2:={v:E2 | v 0∈T/\|v 1|<=g (v 0)}
 have X:ι '' A=K6 f a b∩{x:E3 | inner O u x=h/r}:=by
  ext x;constructor
  .
   rintro ⟨v,⟨⟨hvS,hvle⟩,hv1⟩,rfl⟩
   refine⟨⟨?_,?_⟩,?_⟩
   . change v 0/r∈Icc a b;exact⟨(Yh c).mpr (by linarith[hvS.1]),(J3 c).mpr (by linarith[hvS.2])⟩
   .
    change (s*v 0/r+h)^2+(v 1)^2<=(f (v 0/r))^2;have N:0<=(f (v 0/r))^2-(s*(v 0/r)+h)^2:=Qf.mpr hvle
    have P:(v 1)^2<=(f (v 0/r))^2-(s*(v 0/r)+h)^2:=by
     have h1:(v 1)^2<=g (v 0)^2:=by
      have:=Jj (v 1)
      nlinarith[o (v 1),s1 (max 0 ((f (v 0/r))^2-(s*(v 0/r)+h)^2))]
     simpa[g,max_eq_right N,s2 N] using h1
    have z:s*(v 0/r)=s*v 0/r:=(by ring);rw[z] at P;linarith
   . change inner O u (ι v)=h/r;rw[E];change s*v 0/r+h=s*(v 0/r)+h;ring
  .
   rintro ⟨⟨hx0,hx12⟩,hxu⟩
   change inner O u x=h/r at hxu;rw[E] at hxu;refine⟨Zc 2 ![r*x 0,x 2],⟨⟨?_,?_⟩,?_⟩,?_⟩
   . change r*x 0∈Icc (r*a) (r*b);exact⟨d3 hx0.1 c.le,d3 hx0.2 c.le⟩
   . change (s*(r*x 0/r)+h)^2<=(f (r*x 0/r))^2;rw[mul_div_cancel_left₀ _ c.ne',← hxu];nlinarith[q0 (x 2)]
   . change |x 2|<=g (r*x 0);dsimp[g];rw[mul_div_cancel_left₀ _ c.ne',← hxu];have N:0<=(f (x 0))^2-(x 1)^2:=(by nlinarith[q0 (x 2)]);rw[max_eq_right N,← Vc];exact s3 (by linarith)
   .
    ext i;fin_cases i
    . simp[ι,mul_div_cancel_left₀ _ c.ne']
    . simp[ι,hxu];field_simp[c.ne']
    . simp[ι]
 rw[← X,hι_iso.hausdorffMeasure_image (Zf (by norm_num)),Gn];change (C2:ENNReal)*volume A=_;let j:O->O:=fun t=>f (max a (min b t))
 have U:Continuous j:=by
  refine K.comp_continuous (cK.max (cK.min Wc)) fun t=>?_
  exact⟨Qc _ _,max_le h3 (Qa _ _)⟩
 have k:∀ t∈Icc a b,j t=f t:=fun t ht=>(by simp[j,min_eq_right ht.2,max_eq_right ht.1]);let d:O->O:=fun p=>√(max 0 ((j (p/r))^2-(s*(p/r)+h)^2));have n:Continuous d:=(by fun_prop);have F:∀ p∈S,d p=g p:=fun p B=>by have w:p/r∈Icc a b:=⟨(Yh c).mpr (by linarith[B.1]),(J3 c).mpr (by linarith[B.2])⟩;simp[d,g,k _ w]
 have G:T={p∈S | (s*(p/r)+h)^2<=(j (p/r))^2}:=by
  ext p;constructor <;> rintro ⟨B,hle⟩
  . have w:p/r∈Icc a b:=⟨(Yh c).mpr (by linarith[B.1]),(J3 c).mpr (by linarith[B.2])⟩;exact⟨B,by rwa[k _ w]⟩
  . have w:p/r∈Icc a b:=⟨(Yh c).mpr (by linarith[B.1]),(J3 c).mpr (by linarith[B.2])⟩;exact⟨B,by rwa[← k _ w]⟩
 have q:MeasurableSet T:=by rw[G];exact m0.inter (measurableSet_le (f:=fun p=>(s*(p/r)+h)^2) (g:=fun p=>(j (p/r))^2) (by fun_prop) (by fun_prop))
 have R:A={v:E2 | v 0∈T/\|v 1|<=d (v 0)}:=by
  ext v;constructor <;> rintro ⟨hv,hle⟩
  . exact⟨hv,by rwa[F _ hv.1]⟩
  . exact⟨hv,by rwa[← F _ hv.1]⟩
 rw[R,Dl q n.measurable (fun p _=>s1 _) ((Co n).integrableOn_Icc.mono_set (fun _ B=>B.1))];congr 1;congr 1
 have J:∫ p in T,d p=∫ p in S,d p:=by
  rw[← Zk q,← Zk m0];congr 1;ext p
  by_cases hpS:p∈S
  .
   by_cases m:p∈T
   . rw[id0 m,id0 hpS]
   . rw[ic m,id0 hpS];rw[G] at m;have h4:(j (p/r))^2<(s*(p/r)+h)^2:=(by by_contra hge;exact m ⟨hpS,Jm.mp hge⟩);have W:(j (p/r))^2-(s*(p/r)+h)^2<=0:=(by linarith);simp[d,Y0 W]
  . have m:p ∉ T:=fun B=>hpS B.1;rw[ic m,ic hpS]
 rw[J]
 have Z:∫ p in S,d p =r*∫ D in Icc a b,√(max 0 ((f D)^2-(s*D+h)^2)):=by
  have z:(fun D=>r*D) '' Icc a b=S:=by
   ext p;constructor
   .
    rintro ⟨D,M,rfl⟩
    exact⟨d3 M.1 c.le,d3 M.2 c.le⟩
   . intro B;exact⟨p/r,⟨(Yh c).mpr (by linarith[B.1]),(J3 c).mpr (by linarith[B.2])⟩,mul_div_cancel₀ _ c.ne'⟩
  have Y:∀ D∈Icc a b,DW (fun y:O=>r*y) r (Icc a b) D:=(by intro D _;simpa using (Dw ((W7 D).const_mul r)));rw[← z,integral_image_eq_integral_abs_deriv_smul m0 Y (fun h2 _ h0 _ L=>mul_left_cancel₀ c.ne' L)];simp only[Q5 c,smul_eq_mul];rw[Zz];congr 1;refine Zm m0 fun D M=>?_;simp[d,mul_div_cancel_left₀ _ c.ne',k D M]
 rw[Z];ring
lemma Gv {f:O->O} {a b t:O} (q:∀ F∈Icc a b,0<=f F) :
  let u:E3:=Zc 2 ![-1,0,0];μH[2] (K6 f a b∩{x:E3 | inner O u x=-t}) =(C2:ENNReal)*Zb (if t∈Icc a b then π*(f t)^2 else 0):=by
 intro u
 have d:∀ x:E3,inner O u x=-t↔x 0=t:=by
  intro x;simp only[EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Fin.sum_univ_three,u,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  constructor <;> intro h <;> linarith
 by_cases ht:t∈Icc a b
 .
  simp only[if_pos ht];let c:O:=f t;have s:0<=c:=q t ht;let ι:E2->E3:=fun v=>Zc 2 ![t,v 0,v 1]
  have hι_iso:Isometry ι:=by
   refine Isometry.of_dist_eq fun x y=>?_
   simp only[EuclideanSpace.dist_eq,Fin.sum_univ_three,Fin.sum_univ_two,ι,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,dist_eq,Jj];congr 1;ring
  let A:Set E2:={v:E2 | v 0∈Icc (-c) c/\|v 1|<=√(max 0 (c^2-(v 0)^2))}
  have w:ι '' A=K6 f a b∩{x:E3 | inner O u x=-t}:=by
   ext x;constructor
   .
    rintro ⟨v,⟨hv0,hv1⟩,rfl⟩
    refine⟨⟨ht,?_⟩,?_⟩
    .
     change (v 0)^2+(v 1)^2<=c^2;have k:0<=c^2-(v 0)^2:=by nlinarith[hv0.1,hv0.2]
     have G:(v 1)^2<=c^2-(v 0)^2:=by
      have:=Jj (v 1)
      have H:(v 1)^2<=(√(max 0 (c^2-(v 0)^2)))^2:=(by nlinarith[o (v 1),s1 (max 0 (c^2-(v 0)^2))]);simpa[max_eq_right k,s2 k] using H
     linarith
    . change inner O u (ι v)=-t;rw[d];rfl
   .
    rintro ⟨⟨_,hx12⟩,hxu⟩
    change inner O u x=-t at hxu;rw[d] at hxu;rw[hxu] at hx12;refine⟨Zc 2 ![x 1,x 2],⟨?_,?_⟩,?_⟩
    .
     change x 1∈Icc (-c) c
     constructor <;> nlinarith[q0 (x 2)]
    . change |x 2|<=√(max 0 (c^2-(x 1)^2));have k:0<=c^2-(x 1)^2:=(by nlinarith[q0 (x 2)]);rw[max_eq_right k,← Vc];exact s3 (by linarith)
    . ext i;fin_cases i <;> simp[ι,hxu]
  rw[← w,hι_iso.hausdorffMeasure_image (Zf (by norm_num)),Gn];change (C2:ENNReal)*volume A=_;have j:Continuous (fun p:O=>√(max 0 (c^2-p^2))):=(by fun_prop);rw[Dl m0 j.measurable (fun _ _=>s1 _) (Co j).integrableOn_Icc];congr 1;congr 1
  by_cases hρ0:c=0
  . have z:f t=0:=hρ0;simp[hρ0,z]
  .
   have D:0< c:=Y8 s (Ne.symm hρ0);rw[Zv,← i1 (by linarith)]
   have m:=Zq (f:=fun u:O=>c*u) (f':=fun _=>c) (g:=fun p:O=>√(max 0 (c^2-p^2))) (a:=-1) (b:=1) (fun u _=>by simpa using (W7 u).const_mul c)
    kC (Co j)
   rw[mul_neg_one,Ja] at m;simp only[Function.comp_apply] at m;rw[← m];have r:∫ u in (-1:O)..1,√(max 0 (c^2-(c*u)^2))*c =c^2*∫ u in (-1:O)..1,√(1-u^2):=(by rw[← i3];refine i2 fun u E=>?_;rw[u0 (by norm_num)] at E;have k:0<=1-u^2:=(by nlinarith[E.1,E.2]);have B:c^2-(c*u)^2=c^2*(1-u^2):=(by ring);rw[B,max_eq_right (Qj (q0 c) k),Zl (q0 c),sqrt_sq s];ring);rw[r,Bs];ring
 . simp only[if_neg ht,ENNReal.ofReal_zero,J9];have n:K6 f a b∩{x:E3 | inner O u x=-t}=∅:=(by ext x;simp only[mem_inter_iff,mem_ofPred_eq,mem_empty_iff_false,iff_false];rintro ⟨⟨hx0,_⟩,hxu⟩;rw[d] at hxu;exact ht (hxu▸hx0));rw[n,measure_empty]
lemma Fl : Metric.closedBall (0:E3) 1=K6 (fun d=>√(1-d^2)) (-1) 1:=by
 ext x;rw[Metric.mem_closedBall,dist_zero_right,K6];simp only[mem_ofPred_eq,mem_Icc]
 have b:‖x‖<=1↔(x 0)^2+(x 1)^2+(x 2)^2<=1:=by
  rw[Zp,Fin.sum_univ_three];simp only[n2,Jj]
  constructor
  . intro h;have c:=s2 (by positivity:(0:O)<=(x 0)^2+(x 1)^2+(x 2)^2);nlinarith only[h,c,s1 ((x 0)^2+(x 1)^2+(x 2)^2)]
  .
   intro h
   calc
    √((x 0)^2+(x 1)^2+(x 2)^2)<=√1:=s3 h
    _=1:=Vb
 rw[b]
 constructor
 . intro h;have a:-1<=x 0/\x 0<=1:=⟨by nlinarith only[h,q0 (x 1),q0 (x 2)],by nlinarith only[h,q0 (x 1),q0 (x 2)]⟩;refine⟨a,?_⟩;rw[s2 (by nlinarith only[a.1,a.2])];linarith only[h]
 .
  rintro ⟨a,h12⟩
  rw[s2 (by nlinarith only[a.1,a.2])] at h12;linarith only[h12]
lemma G3 {s₀ j:O} (G:j≠0) : 2*√(1+s₀^2)*∫ i in Icc (-1:O) 1,√(max 0 ((√(1-i^2))^2-(s₀*i+j)^2))<π:=by
 set A:O:=1+s₀^2;have c:0< A:=(by positivity);set n:O:=1-j^2/A;have E:n<1:=(by dsimp[n];have:0< j^2/A:=Qg (sq_pos_of_ne_zero G) c;linarith);have v:∀ i∈Icc (-1:O) 1,(√(1-i^2))^2-(s₀*i+j)^2=n-A*(i+s₀*j/A)^2:=by intro i q;rw[s2 (by nlinarith only[q.1,q.2])];dsimp[n,A];field_simp[c.ne'];ring
 by_cases hR2_le:n<=0
 .
  have F:∫ i in Icc (-1:O) 1,√(max 0 ((√(1-i^2))^2-(s₀*i+j)^2))=0:=by
   rw[Zm m0 (g:=fun _=>(0:O))]
   . simp
   . intro i q;dsimp only;rw[v i q,Y0 (by nlinarith only[hR2_le,c,q0 (i+s₀*j/A)])];simp
  rw[F,J9];exact Z2
 .
  have k:0< n:=Jl.mp hR2_le;set P:O:=√n;have r:0< P:=sP k;have p:P^2=n:=s2 k.le;set m:O:=-s₀*j/A;set d:O:=P/√A;have D:0< d:=Qg r (sP c)
  have s:∫ i in Icc (-1:O) 1,√(max 0 ((√(1-i^2))^2-(s₀*i+j)^2)) <=∫ i in Icc (m-d) (m+d),√(max 0 (n-A*(i-m)^2)):=by
   have X:∫ i in Icc (-1:O) 1,√(max 0 ((√(1-i^2))^2-(s₀*i+j)^2)) =∫ i in Icc (-1:O) 1,√(max 0 (n-A*(i-m)^2)):=by
    refine Zm m0 fun i q=>?_
    rw[v i q];congr 3;dsimp[m];ring
   rw[X];have y:Continuous (fun i:O=>√(max 0 (n-A*(i-m)^2))):=by fun_prop
   have B:∫ i in Icc (-1:O) 1,√(max 0 (n-A*(i-m)^2)) =∫ i in Icc (-1:O) 1∩Icc (m-d) (m+d),√(max 0 (n-A*(i-m)^2)):=by
    rw[← Zk m0,← Zk (m0.inter m0)];congr 1;ext i
    by_cases h1':i∈Icc (-1:O) 1
    .
     by_cases h2':i∈Icc (m-d) (m+d)
     . rw[id0 h1',id0 (mem_inter h1' h2')]
     .
      rw[id0 h1',ic (fun h=>h2' h.2)]
      have T:d< |i-m|:=by
       by_contra hle
       exact h2' (by have:=sA (Jm.mp hle);exact⟨by linarith,by linarith⟩)
      have M:n-A*(i-m)^2<=0:=(by have U:d^2=n/A:=(by dsimp[d];rw[Ji,p,s2 c.le]);have z:d^2<(i-m)^2:=(by nlinarith only[T,D,Jj (i-m),o (i-m)]);have w:A*d^2< A*(i-m)^2:=Z7 z c;rw[U,mul_div_cancel₀ _ c.ne'] at w;linarith);simp[Y0 M]
    . rw[ic h1',ic (fun h=>h1' h.1)]
   rw[B];exact setIntegral_mono_set (Co y).integrableOn_Icc (Jt fun _=>s1 _) (Jt fun _ h=>h.2)
  have H:∫ i in Icc (m-d) (m+d),√(max 0 (n-A*(i-m)^2)) =(π/2)*(n/√A):=by
   rw[Zv,← i1 (by linarith)]
   have t:=Zq (f:=fun u:O=>m+d*u) (f':=fun _=>d) (g:=fun i:O=>√(max 0 (n-A*(i-m)^2))) (a:=-1) (b:=1) (fun u _=>by have W:DA (fun x:O=>m+d*x) (0+d*1) u:=(hasDerivAt_const u m).add ((W7 u).const_mul d);simpa using W)
    kC (by fun_prop)
   have L:m+d*(-1)=m-d:=(by ring);have K:m+d*1=m+d:=(by ring);rw[L,K] at t;simp only[Function.comp_apply] at t;rw[← t]
   have J:∫ u in (-1:O)..1,√(max 0 (n-A*(m+d*u-m)^2))*d =(n/√A)*∫ u in (-1:O)..1,√(1-u^2):=by
    rw[← i3];refine i2 fun u Q=>?_;rw[u0 (by norm_num)] at Q;have R:0<=1-u^2:=by nlinarith only[Q.1,Q.2]
    have N:n-A*(m+d*u-m)^2=n*(1-u^2):=by
     have:A*d^2=n:=by dsimp[d];rw[Ji,p,s2 c.le,mul_div_cancel₀ _ c.ne']
     linear_combination -u^2*this
    rw[N,max_eq_right (Qj k.le R),Zl k.le];have:√n*d=n/√A:=by dsimp[d,P];rw[← mul_div_assoc,mul_self_sqrt k.le]
    linear_combination √(1-u^2)*this
   rw[J,Bs];ring
  calc
   2*√(1+s₀^2)*∫ i in Icc (-1:O) 1,√(max 0 ((√(1-i^2))^2-(s₀*i+j)^2))
   <=2*√A*((π/2)*(n/√A)):=by rw[← H];exact d3 s (by positivity)
   _=π*n:=by have S:√A≠0:=Z0 (sP c);field_simp[S]
   _<π*1:=Z7 E Z2
   _=π:=Ja _
lemma Gs {f:O->O} {a b s₀ h₀:O} (ha:a<=-1/√2) (hb:1/√2<=b) (t:∀ k∈Icc (-1/√2:O) (1/√2),f k=√(1-k^2)) (H:l f (Icc a b)) (G:0< s₀) (Y:h₀≠0) (Z:2*√(1+s₀^2) * ∫ k in Icc a b,√(max 0 ((f k)^2-(s₀*k+h₀)^2))=π) : ¬ ∃ (c:E3) (r:O),K6 f a b=Metric.closedBall c r:=by
 rintro ⟨c,r,hEq⟩
 have m:∀ x:E3,x∈K6 f a b↔‖x-c‖<=r:=by intro x;rw[hEq,Metric.mem_closedBall,dist_eq_norm]
 have K:∀ x:E3,|x 0|<=1/2->(x 0)^2+(x 1)^2+(x 2)^2=1 ->‖x-c‖=r:=by
  intro x U p;have h7:(1/2:O)<1/√2:=(by rw[div_lt_div_iff₀ (by norm_num) (sP (by norm_num))];nlinarith[s2 (by norm_num:(0:O)<=2),s1 2]);have n:x 0∈Icc (-1/√2:O) (1/√2):=by have h1:=sA U;have R:(-1/√2:O)=-(1/√2):=neg_div √2 1;rw[R];exact⟨by linarith,by linarith⟩
  have hc:x∈K6 f a b:=by
   refine⟨⟨by linarith[n.1],by linarith[n.2]⟩,?_⟩
   have h8:(x 0)^2<=1/2:=(by have h1:|x 0|<=1/√2:=sB (by rw[← neg_div];exact n);have h2:(1/√2:O)^2=1/2:=(by rw[Ji,Jh,s2 (by norm_num)]);nlinarith[Jj (x 0),o (x 0),sP (by norm_num:(0:O)<2)]);rw[t (x 0) n,s2 (by linarith)];linarith
  have hj:‖x-c‖<=r:=(m x).mp hc;by_contra hne;have ho:‖x-c‖< r:=Y8 hj hne;have N:‖x‖=1:=(by rw[Zp,Fin.sum_univ_three];simp only[n2,Jj];rw[p,Vb]);let w:O:=min ((r - ‖x-c‖)/2) (1/4);have D:0< w:=Y6 (by linarith) (by norm_num);let y:E3:=(1+w) • x
  have E:‖y-c‖<=r:=by
   have M:y-c=(x-c)+w • x:=by dsimp[y];rw[add_smul,one_smul];abel_nf
   calc
    ‖y-c‖=‖(x-c)+w • x‖:=by rw[M]
    _<=‖x-c‖+‖w • x‖:=norm_add_le _ _
    _=‖x-c‖+w:=by rw[norm_smul,Qt D.le,N,Ja]
    _<=r:=by linarith[Qa ((r - ‖x-c‖)/2) (1/4)]
  have h9:y∈K6 f a b:=(m y).mpr E
  have F:|y 0|<=1/√2:=by
   have:|y 0|=(1+w)*|x 0|:=by change |(1+w)*x 0|=_;rw[a3,Q5 (by linarith)]
   rw[this];have hl:w<=1/4:=Qb _ _;have hp:(5/8:O)<1/√2:=(by rw[div_lt_div_iff₀ (by norm_num) (sP (by norm_num))];nlinarith[s2 (by norm_num:(0:O)<=2),s1 2]);nlinarith[o (x 0)]
  have T:y 0∈Icc (-1/√2:O) (1/√2):=(by rw[neg_div];exact sA F);have h0:(y 0)^2<=1/2:=(by have h2:(1/√2:O)^2=1/2:=(by rw[Ji,Jh,s2 (by norm_num)]);nlinarith[Jj (y 0),o (y 0)]);have S:=h9.2;rw[t (y 0) T,s2 (by linarith)] at S;have hm:(y 0)^2+(y 1)^2+(y 2)^2=(1+w)^2:=(by change ((1+w)*x 0)^2+((1+w)*x 1)^2+((1+w)*x 2)^2=_;linear_combination (1+w)^2*p);nlinarith
 have d:∀ (x0 x1 x2:O),|x0|<=1/2->x0^2+x1^2+x2^2=1 ->(x0-c 0)^2+(x1-c 1)^2+(x2-c 2)^2=r^2:=(by intro x0 x1 x2 U p;let x:E3:=Zc 2 ![x0,x1,x2];have h:=congrArg (·^2) (K x (by simpa[x] using U) (by simpa[x,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] using p));rw[Zp,s2 (Finset.sum_nonneg fun _ _=>q0 _),Fin.sum_univ_three] at h;simpa[x,n2,Jj,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] using h);have h3:=d 0 1 0 (by norm_num) (by norm_num);have hh:=d 0 (-1) 0 (by norm_num) (by norm_num);have hd:=d 0 0 1 (by norm_num) (by norm_num);have hg:=d 0 0 (-1) (by norm_num) (by norm_num);have he:=d (1/2) (√3/2) 0 (by norm_num) (by nlinarith[s2 (by norm_num:(0:O)<=3)]);have hi:=d (-1/2) (√3/2) 0 (by norm_num) (by nlinarith[s2 (by norm_num:(0:O)<=3)]);have h6:c 0=0:=(by linarith only[he,hi]);have h5:c 1=0:=(by linarith only[h3,hh]);have h4:c 2=0:=(by linarith only[hd,hg]);have W:r^2=1:=(by nlinarith only[h3,h6,h5,h4]);have X:0<=r:=(by have h1:=K (Zc 2 ![0,1,0]) (by norm_num) (by simp[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]);linarith only[h1,Qu ((Zc 2 ![0,1,0]:E3)-c)]);have P:r=1:=(by nlinarith only[W,X]);have J:c=0:=(by ext i;fin_cases i <;> simp[h6,h5,h4]);rw[J,P] at hEq;have z:K6 f a b=K6 (fun k=>√(1-k^2)) (-1) 1:=hEq.trans Fl;let u:E3:=Zc 2 ![-s₀/√(1+s₀^2),1/√(1+s₀^2),0];have hk:a<=b:=by have hn:(0:O)<1/√2:=(by positivity);have R:(-1/√2:O)=-(1/√2):=neg_div √2 1;linarith
 have j:=Dm (f:=f) (a:=a) (b:=b) (s:=s₀) (h:=h₀)
  hk G.le H
 have q:=Dm (f:=fun k=>√(1-k^2)) (a:=-1) (b:=1) (s:=s₀) (h:=h₀) (by norm_num) G.le (by fun_prop);dsimp only at j q;rw[z] at j;have A:(C2:ENNReal)*Zb (2*√(1+s₀^2)*∫ k in Icc a b,√(max 0 ((f k)^2-(s₀*k+h₀)^2))) =(C2:ENNReal)*Zb (2*√(1+s₀^2)*∫ k in Icc (-1:O) 1,√(max 0 ((√(1-k^2))^2-(s₀*k+h₀)^2))):=j.symm.trans q;have L:(C2:ENNReal)≠0:=ENNReal.coe_ne_zero.mpr Me.ne';have v:(C2:ENNReal)≠⊤:=ENNReal.coe_ne_top;have g:=(ENNReal.mul_right_inj L v).mp A;rw[Z] at g;have B:=G3 (s₀:=s₀) Y;have Q:π<=2*√(1+s₀^2)*∫ k in Icc (-1:O) 1,√(max 0 ((√(1-k^2))^2-(s₀*k+h₀)^2)):=(by have hf:0<=2*√(1+s₀^2)*∫ k in Icc (-1:O) 1,√(max 0 ((√(1-k^2))^2-(s₀*k+h₀)^2)):=Qj (by positivity) (setIntegral_nonneg m0 fun _ _=>s1 _);exact le_of_eq ((ENNReal.ofReal_eq_ofReal_iff Z2.le hf).mp g));linarith only[B,Q]
lemma Vs {a b:O} (f:a<=b) : IntervalIntegrable (fun x:O=>1/√(x-a)) volume a b:=by have h:IntervalIntegrable (fun u:O=>u^(-(1/2:O))) volume 0 (b-a):=intervalIntegral.intervalIntegrable_rpow' (by norm_num);have c:IntervalIntegrable (fun x:O=>(x-a)^(-(1/2:O))) volume a b:=(by simpa[Jd] using h.comp_sub_right a);refine c.congr_ae ?_;change ∀ᵐ x ∂volume.restrict (uIoc a b),(x-a)^(-(1/2:O))=1/√(x-a);rw[ib m3];refine Jt fun x g=>?_;rw[Q4 f] at g;have d:0< x-a:=sQ g.1;rw[Real.rpow_neg d.le,← Real.sqrt_eq_rpow,one_div]
lemma Ab {a b:O} (g:a<=b) : IntervalIntegrable (fun x:O=>1/√(b-x)) volume a b:=by have h:IntervalIntegrable (fun u:O=>u^(-(1/2:O))) volume 0 (b-a):=intervalIntegral.intervalIntegrable_rpow' (by norm_num);have c:IntervalIntegrable (fun x:O=>(b-x)^(-(1/2:O))) volume a b:=(by simpa[Jd] using (h.comp_sub_left b).symm);refine c.congr_ae ?_;have f:∀ᵐ x ∂volume,x≠b:=(by rw[ae_iff];simp);change ∀ᵐ x ∂volume.restrict (uIoc a b),(b-x)^(-(1/2:O))=1/√(b-x);rw[ib m3];filter_upwards [f] with x hne hx;rw[Q4 g] at hx;have d:0< b-x:=sQ (Y8 hx.2 hne);rw[Real.rpow_neg d.le,← Real.sqrt_eq_rpow,one_div]
lemma Dn {a b:O} (h:a<=b) : ∫ x in a..b,1/√(x-a)=2*√(b-a):=by
 rcases Jn h with rfl | hlt
 . simp
 .
  have g:∀ x∈Ioo a b,DA (fun t:O=>2*√(t-a)) (1/√(x-a)) x:=by
   intro x k;have d:0< x-a:=sQ k.1;have n:DA (fun t:O=>t-a) 1 x:=(W7 x).sub_const a;have m:=(n.sqrt d.ne').const_mul 2
   have f:2*(1/(2*√(x-a)))=1/√(x-a):=by
    have:√(x-a)≠0:=Z0 (sP d)
    field_simp[this]
   rwa[f] at m
  have j:Tendsto (fun t:O=>2*√(t-a)) (𝓝[>] a) (𝓝 0):=(by have c:Continuous (fun t:O=>2*√(t-a)):=(by fun_prop);simpa using (c.continuousAt (x:=a)).tendsto.mono_left n0);have i:Tendsto (fun t:O=>2*√(t-a)) (𝓝[<] b) (𝓝 (2*√(b-a))):=(by have c:Continuous (fun t:O=>2*√(t-a)):=(by fun_prop);exact (c.continuousAt (x:=b)).tendsto.mono_left n0);rw[Zn hlt g (Vs h) j i,Jc]
lemma Kx {a b:O} (d:a< b) : IntervalIntegrable (fun x:O=>1/√((x-a)*(b-x))) volume a b:=by
 have c:0< b-a:=sQ d;have j:IntervalIntegrable (fun x:O=>(√2/√(b-a))*(1/√(x-a)+1/√(b-x))) volume a b:=((Vs d.le).add (Ab d.le)).const_mul _;refine j.mono_fun' (Zr (by fun_prop)) ?_;have m:∀ᵐ x ∂volume,x≠b:=(by rw[ae_iff];simp);change ∀ᵐ x ∂volume.restrict (uIoc a b),‖1/√((x-a)*(b-x))‖<=(√2/√(b-a))*(1/√(x-a)+1/√(b-x));rw[ib m3];filter_upwards [m] with x hxb hx;rw[Q4 d.le] at hx;have f:0< x-a:=sQ hx.1;have h:0< b-x:=sQ (Y8 hx.2 hxb);rw[Qt (by positivity)]
 by_cases hmid:x-a<=(b-a)/2
 . have p:(b-a)/2<=b-x:=(by linarith);have g:√(x-a)*√((b-a)/2)<=√((x-a)*(b-x)):=(by rw[← Zl f.le];exact s3 (by nlinarith));have i:1/√((x-a)*(b-x))<=1/(√(x-a)*√((b-a)/2)):=Jx (Qi (sP f) (sP (by linarith))) g;have n:1/(√(x-a)*√((b-a)/2))=(√2/√(b-a))*(1/√(x-a)):=(by rw[sqrt_div c.le];field_simp[Z0 (sP f),Z0 (sP c),Z0 (sP (by norm_num:(0:O)<2))]);have k:0<=(√2/√(b-a))*(1/√(b-x)):=(by positivity);linarith
 . have q:(b-a)/2<=x-a:=(by linarith);have g:√((b-a)/2)*√(b-x)<=√((x-a)*(b-x)):=(by rw[← Zl (by linarith)];exact s3 (by nlinarith));have i:1/√((x-a)*(b-x))<=1/(√((b-a)/2)*√(b-x)):=Jx (Qi (sP (by linarith)) (sP h)) g;have n:1/(√((b-a)/2)*√(b-x))=(√2/√(b-a))*(1/√(b-x)):=(by rw[sqrt_div c.le];field_simp[Z0 (sP h),Z0 (sP c),Z0 (sP (by norm_num:(0:O)<2))]);have k:0<=(√2/√(b-a))*(1/√(x-a)):=(by positivity);linarith
lemma F9 {a b c d:O} {F:O->O->O} (i:a<=b) (w:l (fun p:O × O=>F p.1 p.2) (Icc c d×ˢIcc a b)) : l (fun x=>∫ y in a..b,F x y) (Icc c d):=fun f g=>by
 rcases Jn i with rfl | hlt
 . exact (Jr (b:=(0:O))).congr (fun _ _=>by simp) (by simp)
 .
  have s:=(Q2.prod Q2).uniformContinuousOn_of_continuous w;refine Ju.mpr fun q A=>?_;obtain⟨t,r,j⟩:=Jv.mp s (q/(2*(b-a))) (by positivity);refine⟨t,r,fun x u m=>?_⟩;rw[dist_eq] at m ⊢
  have v:∀ z∈Icc c d,IntervalIntegrable (F z) volume a b:=fun z B =>
   (Ii (w.comp (kP kI) fun y h=>⟨B,h⟩)) i
  rw[← i5 (v x u) (v f g)];have n:=i4 (a:=a) (b:=b) (C:=q/(2*(b-a))) fun y h=>(by rw[Q4 i] at h;have D:dist (x,y) (f,y)< t:=(by rw[Jy,dist_eq,Jz,Y0 (o _)];exact m);have:=j (x,y) ⟨u,⟨h.1.le,h.2⟩⟩ (f,y) ⟨g,⟨h.1.le,h.2⟩⟩ D;rw[dist_eq] at this;rw[n2];exact this.le);rw[n2,Q5 (sQ hlt)] at n;have k:q/(2*(b-a))*(b-a)=q/2:=(by field_simp[(sQ hlt).ne']);rw[k] at n;linarith
lemma Gw {a b:O} (d:a<=b) {g:O->O} (h:l g (Icc a b)) : IntervalIntegrable (fun t=>g t/√(t-a)) volume a b:=by obtain⟨B,i⟩:=(Ec Q2) h;have c:AEStronglyMeasurable (fun t=>g t/√(t-a)) (volume.restrict (uIoc a b)):=(by rw[Q4 d];exact ((h.mono i0).div ((kI.sub kC).sqrt) fun t f=>(sP (sQ f.1)).ne').aestronglyMeasurable Q1);refine ((Vs d).const_mul (max B 0)).mono_fun' c ?_;change ∀ᵐ t ∂volume.restrict (uIoc a b),‖g t/√(t-a)‖<=max B 0*(1/√(t-a));rw[ib m3];exact Jt fun t f=>by rw[Q4 d] at f;rw[n2,Qn,Q5 (sP (sQ f.1)),div_eq_mul_inv,J6,show max B 0*(1/√(t-a))=(√(t-a))⁻¹*max B 0 by ring];exact d3 ((i t ⟨f.1.le,f.2⟩).trans (Qc _ _)) (by positivity)
lemma Fa {a w:O} (p:0<=a) (d:a<=w) (j:0< w) {g:O->O} (n:l g (Icc a w)) : IntervalIntegrable (fun t=>g t/√(w^2-t^2)) volume a w:=by obtain⟨B,q⟩:=(Ec Q2) n;have m:0<=max B 0:=Qd _ _;have c:=(j0 d).mp (Ab (a:=a) (b:=w) d);rw[j0 d];refine (c.const_mul (max B 0/√w)).mono' ((((n.mono e).aestronglyMeasurable Q0).mul (Zr (f:=fun t:O=>1/√(w^2-t^2)) (by fun_prop))).congr (Jt fun t=>by change g t*(1/√(w^2-t^2))=_;ring)) ?_;change ∀ᵐ t ∂volume.restrict (Ioo a w),‖g t/√(w^2-t^2)‖<=(max B 0/√w)*(1/√(w-t));rw[ib Q0];exact Jt fun t i=>by have k:√w*√(w-t)<=√(w^2-t^2):=(by rw[← Zl j.le];exact s3 (by nlinarith only[p,i.1,i.2,j]));have h:0<√w*√(w-t):=Qi (sP j) (sP (sQ i.2));rw[Qr,Qt (s1 _),show (max B 0/√w)*(1/√(w-t))=max B 0/(√w*√(w-t)) by ring];exact l2 (d1 ((q t (e i)).trans (Qc _ _)) (s1 _)) (d2 m h k)
lemma Go {a b:O} {F:O->O} (d:a<=b) (g:∀ t∈Ioc a b,F t=0) : IntervalIntegrable F volume a b:=(j1 (c:=(0:O))).congr_ae ((ib m3).mpr (Jt fun t f=>by rw[Q4 d] at f;exact (g t f).symm))
lemma Ge {a b:O} {F:O->O} (c:a<=b) (f:∀ t∈Icc a b,F t=0) : ∫ t in a..b,F t=0:=by rw[i2 (g:=fun _=>(0:O)) fun t d=>f t (by rwa[u0 c] at d),i9]
lemma Hy {s q p:O} (w:0< s) (y:s< q) (n:q< p) {f j d g F r:O->O} (H:∀ a∈Icc 0 q,DW f (j a) (Icc 0 q) a/\DW j (d a) (Icc 0 q) a) (E:l d (Icc 0 q)) (G:∀ a∈Icc s p,DW g (F a) (Icc s p) a/\DW F (r a) (Icc s p) a) (D:l r (Icc s p)) (z:∀ a∈Icc s p,f a=g a) :
  let u:=fun a=>if a< q then j a else F a;let m:=fun a=>if a< q then d a else r a;(∀ a∈Icc 0 p,DW f (u a) (Icc 0 p) a/\DW u (m a) (Icc 0 p) a) /\
  l m (Icc 0 p):=by
 intro u m;have t:∀ a∈Ioo s q,j a=F a:=fun a b=>(by have B:DA f (j a) a:=(H a ⟨by linarith[w,b.1],b.2.le⟩).1.hasDerivAt (Q3 (by linarith[w,b.1]) b.2);have A:DA f (F a) a:=((G a ⟨b.1.le,by linarith[b.2,n]⟩).1.hasDerivAt (Q3 b.1 (by linarith[b.2,n]))).congr_of_eventuallyEq (Qx (W0 b.1 b.2) fun x i=>z x ⟨i.1.le,by linarith[i.2,n]⟩);exact B.unique A);have v:∀ a∈Ioo s q,d a=r a:=fun a b=>(by have B:DA j (d a) a:=(H a ⟨by linarith[w,b.1],b.2.le⟩).2.hasDerivAt (Q3 (by linarith[w,b.1]) b.2);have A:DA j (r a) a:=((G a ⟨b.1.le,by linarith[b.2,n]⟩).2.hasDerivAt (Q3 b.1 (by linarith[b.2,n]))).congr_of_eventuallyEq (Qx (W0 b.1 b.2) fun x i=>t x i);exact B.unique A);refine⟨fun a b=>?_,fun a b=>?_⟩
 .
  by_cases hlt:a< q
  . have c:Icc 0 q∈𝓝[Icc 0 p] a:=Qv (Qw n1 (n0 (Qy hlt))) fun x i=>⟨i.1.1,i.2.le⟩;have B:=(H a ⟨b.1,hlt.le⟩).1.mono_of_mem_nhdsWithin c;have A:DW u (d a) (Icc 0 p) a:=((H a ⟨b.1,hlt.le⟩).2.mono_of_mem_nhdsWithin c).congr_of_eventuallyEq (Qx (n0 (Qy hlt)) fun x i=>by dsimp[u];rw[if_pos (Ya.mp i)]) (by dsimp[u];rw[if_pos hlt]);simpa[u,m,hlt] using ⟨B,A⟩
  .
   push Not at hlt;have k:s< a:=l3 y hlt;have c:Icc s p∈𝓝[Icc 0 p] a:=Qv (Qw n1 (n0 (Qz k))) fun x i=>⟨i.2.le,i.1.2⟩;have B:=((G a ⟨k.le,b.2⟩).1.mono_of_mem_nhdsWithin c).congr_of_eventuallyEq (Qx c fun x i=>z x i) (z a ⟨k.le,b.2⟩)
   have A:DW u (r a) (Icc 0 p) a:=((G a ⟨k.le,b.2⟩).2.mono_of_mem_nhdsWithin c).congr_of_eventuallyEq
    (Qx (n0 (Qz k)) fun x i=>by
     dsimp[u];split_ifs with h
     . exact t x ⟨Yb.mp i,h⟩
     . rfl) (by dsimp[u];rw[if_neg (Jm.mpr hlt)])
   simpa[u,m,Jm.mpr hlt] using ⟨B,A⟩
 .
  by_cases hlt:a< q
  . have c:Icc 0 q∈𝓝[Icc 0 p] a:=Qv (Qw n1 (n0 (Qy hlt))) fun x i=>⟨i.1.1,i.2.le⟩;exact ((E a ⟨b.1,hlt.le⟩).mono_of_mem_nhdsWithin c).congr_of_eventuallyEq (Qx (n0 (Qy hlt)) fun x i=>by dsimp[m];rw[if_pos (Ya.mp i)]) (by dsimp[m];rw[if_pos hlt])
  .
   push Not at hlt;have k:s< a:=l3 y hlt;have c:Icc s p∈𝓝[Icc 0 p] a:=Qv (Qw n1 (n0 (Qz k))) fun x i=>⟨i.2.le,i.1.2⟩
   exact ((D a ⟨k.le,b.2⟩).mono_of_mem_nhdsWithin c).congr_of_eventuallyEq
    (Qx (n0 (Qz k)) fun x i=>by
     dsimp[m];split_ifs with h
     . exact v x ⟨Yb.mp i,h⟩
     . rfl) (by dsimp[m];rw[if_neg (Jm.mpr hlt)])
lemma Md {a b x y B:O} {f p:O->O} (s:x∈Icc a b) (r:y∈Icc a b) (w:∀ t∈Icc a b,DW f (p t) (Icc a b) t) (n:∀ t∈Icc a b,|p t|<=B) :
  |f x-f y|<=B*|x-y|:=by
 have g:∀ {u v:O},u∈Icc a b->v∈Icc a b->u< v->|f u-f v|<=B*|u-v|:=fun {u v} j i d=>by obtain⟨c,A,k⟩:=Jo f p d (fun t h=>((w t ⟨l2 j.1 h.1,l2 h.2 i.2⟩).continuousWithinAt).mono fun z q=>⟨l2 j.1 q.1,l2 q.2 i.2⟩) fun t h=>(w t ⟨l2 j.1 h.1.le,l2 h.2.le i.2⟩).hasDerivAt (Q3 (l4 j.1 h.1) (l3 h.2 i.2));have m:=n c ⟨l2 j.1 A.1.le,l2 A.2.le i.2⟩;rw[J5 (sQ d).ne'] at k;rw[Jw,← k,a3,Jw v u];nlinarith only[m,o (u-v)]
 rcases Yp x y with d | rfl | hgt
 . exact g s r d
 . simp
 . rw[Jw,Jw x y];exact g r s hgt
lemma M9 {a b x y c:O} {f q:O->O} (D:0< c) (w:x∈Icc a b) (s:y∈Icc a b) (B:∀ t∈Icc a b,DW f (q t) (Icc a b) t) (p:∀ t∈Icc a b,c<=q t) : c*|x-y|<=|f x-f y|:=by
 have g:∀ {u v:O},u∈Icc a b->v∈Icc a b->u< v->c*|u-v|<=|f u-f v|:=fun {u v} k j d=>by obtain⟨m,A,i⟩:=Jo f q d (fun t h=>((B t ⟨l2 k.1 h.1,l2 h.2 j.2⟩).continuousWithinAt).mono fun z r=>⟨l2 k.1 r.1,l2 r.2 j.2⟩) fun t h=>(B t ⟨l2 k.1 h.1.le,l2 h.2.le j.2⟩).hasDerivAt (Q3 (l4 k.1 h.1) (l3 h.2 j.2));have n:=p m ⟨l2 k.1 A.1.le,l2 A.2.le j.2⟩;rw[J5 (sQ d).ne'] at i;rw[Y9 (sub_neg.mpr d),Y9 (by nlinarith only[i,n,d,D]:f u-f v<0)];nlinarith only[i,n,d]
 rcases Yp x y with d | rfl | hgt
 . exact g w s d
 . simp
 . rw[Jw x y,Jw (f x) (f y)];exact g s w hgt
lemma K3 : IntervalIntegrable (fun c:O=>1/√(c*(1-c))) volume 0 1:=by simpa[Jc] using Kx (a:=0) (b:=1) (by norm_num)
lemma A4 : ∫ a in (0:O)..1,1/√(a*(1-a))=π:=by have k:∀ a∈Ioo (0:O) 1,DA (fun t:O=>Real.arcsin (2*t-1)) (1/√(a*(1-a))) a:=(by intro a d;have j:2*a-1≠-1:=(by linarith[d.1]);have i:2*a-1≠1:=(by linarith[d.2]);have q:DA (fun t:O=>2*t-1) 2 a:=(by simpa using ((W7 a).const_mul 2).sub_const 1);have f:=(Real.hasDerivAt_arcsin j i).comp a q;have p:1-(2*a-1)^2=4*(a*(1-a)):=(by ring);have b:1/√(1-(2*a-1)^2)*2=1/√(a*(1-a)):=(by rw[p,Zl (by norm_num),show √(4:O)=2 by norm_num];have g:√(a*(1-a))≠0:=Z0 (sP (Qi d.1 (sQ d.2)));field_simp[g]);rwa[b] at f);have c:Continuous (fun t:O=>Real.arcsin (2*t-1)):=(by fun_prop);have n:Tendsto (fun t:O=>Real.arcsin (2*t-1)) (𝓝[>] (0:O)) (𝓝 (-(π/2))):=(by have h:=(c.continuousAt (x:=(0:O))).tendsto.mono_left (n0 (s:=Ioi 0));simpa[Real.arcsin_neg_one] using h);have m:Tendsto (fun t:O=>Real.arcsin (2*t-1)) (𝓝[<] (1:O)) (𝓝 (π/2)):=(by have h:=(c.continuousAt (x:=(1:O))).tendsto.mono_left (n0 (s:=Iio 1));have b:Real.arcsin (2*(1:O)-1)=π/2:=(by norm_num [Real.arcsin_one]);rwa[b] at h);rw[Zn (by norm_num) k K3 n m];ring
lemma Fj {a b:O} (h:a< b) : ∫ t in a..b,1/√((t-a)*(b-t))=π:=by have f:0< b-a:=sQ h;have c:=Zu (fun t:O=>1/√((t-a)*(b-t))) f.ne' a (a:=0) (b:=1);simp only[J9,J8,Ja,V8,smul_eq_mul] at c;have d:∫ x in (0:O)..1,1/√(((b-a)*x+a-a)*(b-((b-a)*x+a))) =(b-a)⁻¹*∫ x in (0:O)..1,1/√(x*(1-x)):=(by rw[← i3];refine i2 fun x i=>?_;rw[u0 (by norm_num)] at i;have g:((b-a)*x+a-a)*(b-((b-a)*x+a))=(b-a)^2*(x*(1-x)):=(by ring);rw[g,Zl (q0 _),sqrt_sq f.le];rw[one_div,mul_inv,one_div]);rw[d,A4] at c;exact mul_left_cancel₀ (inv_ne_zero f.ne') c.symm
lemma Al {t u:O} (i:0<=t) (d:t< u) : IntervalIntegrable (fun w:O=>w/(√(u^2-w^2)*√(w^2-t^2))) volume t u:=by
 refine (Kx d).mono_fun' (Zr (by fun_prop)) ?_
 have h:∀ᵐ w ∂volume,w≠u:=(by rw[ae_iff];simp);change ∀ᵐ w ∂volume.restrict (uIoc t u),‖w/(√(u^2-w^2)*√(w^2-t^2))‖<=1/√((w-t)*(u-w));rw[ib m3];filter_upwards [h] with w hwu hw;rw[Q4 d.le] at hw;have f:0< w:=l4 i hw.1;have c:0< w-t:=sQ hw.1;have b:0< u-w:=sQ (Y8 hw.2 hwu);rw[Qt (by positivity)];have a:w^2*((w-t)*(u-w))<=(u^2-w^2)*(w^2-t^2):=by have k:(u^2-w^2)*(w^2-t^2)=((u+w)*(w+t))*((w-t)*(u-w)):=(by ring);rw[k];have j:w^2<=(u+w)*(w+t):=(by nlinarith);exact d4 j (Qj c.le b.le)
 have g:w*√((w-t)*(u-w))<=√(u^2-w^2)*√(w^2-t^2):=by
  calc
   w*√((w-t)*(u-w))
   =√(w^2)*√((w-t)*(u-w)):=by rw[sqrt_sq f.le]
   _=√(w^2*((w-t)*(u-w))):=(Zl (q0 w) _).symm
   _<=√((u^2-w^2)*(w^2-t^2)):=s3 a
   _=√(u^2-w^2)*√(w^2-t^2):=Zl (by nlinarith) _
 rw[Z8 (Qi (sP (by nlinarith)) (sP (by nlinarith))) (sP (Qi c b)),Jb];exact g
lemma Bt {t u:O} (s:0<=t) (h:t< u) : ∫ w in t..u,w/(√(u^2-w^2)*√(w^2-t^2))=π/2:=by have H:0< u:=l4 s h;have j:0< u^2-t^2:=(by nlinarith);let F:O->O:=fun w=>Real.arcsin ((2*w^2-u^2-t^2)/(u^2-t^2))/2;have p:∀ w∈Ioo t u,DA F (w/(√(u^2-w^2)*√(w^2-t^2))) w:=(by intro w q;have D:0< w:=l4 s q.1;have B:0< u^2-w^2:=(by nlinarith[q.2]);have G:0< w^2-t^2:=(by nlinarith[q.1]);have b:(2*w^2-u^2-t^2)/(u^2-t^2)≠-1:=(by intro i;have:=(div_eq_iff j.ne').mp i;linarith);have a:(2*w^2-u^2-t^2)/(u^2-t^2)≠1:=(by intro i;have:=(div_eq_iff j.ne').mp i;linarith);have g:DA (fun x:O=>(2*x^2-u^2-t^2)/(u^2-t^2)) (4*w/(u^2-t^2)) w:=(by have E:=((((hasDerivAt_pow 2 w).const_mul 2).sub_const (u^2)).sub_const (t^2)).div_const (u^2-t^2);have c:2*((2:ℕ)*w^(2-1))/(u^2-t^2)=4*w/(u^2-t^2):=(by norm_num;ring);rwa[c] at E);have k:=((Real.hasDerivAt_arcsin b a).comp w g).div_const 2;have n:1-((2*w^2-u^2-t^2)/(u^2-t^2))^2 =4*((u^2-w^2)*(w^2-t^2))/(u^2-t^2)^2:=(by field_simp[j.ne'];ring);have c:1/√(1-((2*w^2-u^2-t^2)/(u^2-t^2))^2) * (4*w/(u^2-t^2))/2=w/(√(u^2-w^2)*√(w^2-t^2)):=(by rw[n,sqrt_div (by positivity),Zl (by norm_num),show √(4:O)=2 by norm_num,Zl B.le,sqrt_sq j.le];have y:√(u^2-w^2)≠0:=Z0 (sP B);have v:√(w^2-t^2)≠0:=Z0 (sP G);field_simp[j.ne',y,v];ring);rwa[c] at k);have d:Continuous F:=(by fun_prop);have r:Tendsto F (𝓝[>] t) (𝓝 (-(π/4))):=(by have A:F t=-(π/4):=(by dsimp[F];have f:(2*t^2-u^2-t^2)/(u^2-t^2)=-1:=(by rw[div_eq_iff j.ne'];ring);rw[f,Real.arcsin_neg_one];ring);rw[← A];exact (d.continuousAt (x:=t)).tendsto.mono_left n0);have m:Tendsto F (𝓝[<] u) (𝓝 (π/4)):=(by have z:F u=π/4:=(by dsimp[F];have f:(2*u^2-u^2-t^2)/(u^2-t^2)=1:=(by rw[div_eq_iff j.ne'];ring);rw[f,Real.arcsin_one];ring);rw[← z];exact (d.continuousAt (x:=u)).tendsto.mono_left n0);rw[Zn h p (Al s h) r m];ring
lemma Dj {a b:O} (q:a< b) {U:O->O->O} (k:l (fun p:O × O=>U p.1 p.2) (Icc a b×ˢIcc a b)) : ∫ d in a..b,(1/√(d-a))*∫ c in d..b,U d c/√(c-d) =∫ c in a..b,∫ f in (0:O)..1,U (a+f*(c-a)) c/√(f*(1-f)):=by
 obtain⟨M,R⟩:=(Ec (Q2.prod Q2)) k;have S:0<=M:=l2 (Qu (U a a)) (R (a,a) ⟨W4.mpr q.le,W4.mpr q.le⟩);let T:Set (O × O):={p:O × O | a< p.1/\p.1< p.2/\p.2< b};have m:MeasurableSet T:=(Zo V3 Zy).inter ((Zo Zy V2).inter (Zo V2 V3));let F:O × O->O:=T.indicator (fun p=>U p.1 p.2/(√(p.1-a)*√(p.2-p.1)))
 have u:AEStronglyMeasurable F (volume.prod volume):=by
  let j:O × O->O:=fun p=>U (max a (min b p.1)) (max a (min b p.2))
  have r:Continuous j:=by
   refine k.comp_continuous ((cK.max (cK.min Z3)).prodMk (cK.max (cK.min Z4))) fun p=>?_
   exact⟨⟨Qc _ _,max_le q.le (Qa _ _)⟩,⟨Qc _ _,max_le q.le (Qa _ _)⟩⟩
  have J:F=T.indicator (fun p=>j p/(√(p.1-a)*√(p.2-p.1))):=by
   ext p;by_cases hp:p∈T
   . simp only[F,id0 hp,j];have x:p.1∈Icc a b:=⟨hp.1.le,Yz (hp.2.1.trans hp.2.2)⟩;have w:p.2∈Icc a b:=⟨Yz (hp.1.trans hp.2.1),Yz hp.2.2⟩;simp[min_eq_right x.2,max_eq_right x.1,min_eq_right w.2,max_eq_right w.1]
   . simp[F,hp]
  rw[J];exact ((r.measurable.div (by fun_prop)).indicator m).aestronglyMeasurable
 have n:Integrable F (volume.prod volume):=by
  refine⟨u,?_⟩
  rw[HasFiniteIntegral];simp_rw[← ofReal_norm]
  have L:∫⁻ p:O × O,Zb ‖F p‖ ∂(volume.prod volume) <=∫⁻ p:O × O,T.indicator (fun p=>Zb (M/(√(p.1-a)*√(p.2-p.1)))) p
     ∂(volume.prod volume):=by
   refine lintegral_mono fun p=>?_
   by_cases hp:p∈T
   . simp only[F,id0 hp];refine Zt ?_;rw[Qr,Qt (Qj (s1 _) (s1 _))];have x:p.1∈Icc a b:=⟨hp.1.le,Yz (hp.2.1.trans hp.2.2)⟩;have w:p.2∈Icc a b:=⟨Yz (hp.1.trans hp.2.1),Yz hp.2.2⟩;exact d1 (R p ⟨x,w⟩) (Qj (s1 _) (s1 _))
   . simp[F,hp]
  refine l4 L ?_
  rw[lintegral_prod_symm _ (Measurable.aemeasurable ((by fun_prop:Measurable fun p:O × O =>
   Zb (M/(√(p.1-a)*√(p.2-p.1)))).indicator m))]
  have y:∀ c:O,∫⁻ d:O,T.indicator (fun p=>Zb (M/(√(p.1-a)*√(p.2-p.1)))) (d,c) =(Ioo a b).indicator (fun _=>Zb (M*π)) c:=by
   intro c
   by_cases hσ:c∈Ioo a b
   .
    rw[id0 hσ]
    have N:(fun d:O =>
      T.indicator (fun p=>Zb (M/(√(p.1-a)*√(p.2-p.1)))) (d,c)) =
      (Ioo a c).indicator (fun d=>Zb (M*(1/√((d-a)*(c-d))))):=by
     ext d;by_cases hs':d∈Ioo a c
     . have t:(d,c)∈T:=⟨hs'.1,hs'.2,hσ.2⟩;rw[id0 t,id0 hs'];congr 1;rw[Zl (Yz (sQ hs'.1))];ring
     . have t:(d,c) ∉ T:=fun h=>hs' ⟨h.1,h.2.1⟩;rw[ic t,ic hs']
    rw[N,Zw Q0];have E:IntegrableOn (fun d=>M*(1/√((d-a)*(c-d)))) (Ioo a c) volume:=((j0 hσ.1.le).mp (Kx hσ.1)).const_mul M;rw[← Zx E (ae_restrict_of_forall_mem Q0 fun _ _=>by positivity),Zz,← ia,← i1 hσ.1.le,Fj hσ.1]
   . rw[ic hσ];have g:∀ d:O,T.indicator (fun p=>Zb (M/(√(p.1-a)*√(p.2-p.1)))) (d,c)=0:=(by intro d;rw[ic];intro h;exact hσ ⟨h.1.trans h.2.1,h.2.2⟩);simp_rw[g];simp
  simp_rw[y];rw[Zw Q0,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo];exact ENNReal.mul_lt_top V5 V5
 have X:∫ p:O × O,F p ∂(volume.prod volume) =∫ d in a..b,(1/√(d-a))*∫ c in d..b,U d c/√(c-d):=by
  rw[integral_prod F n,i1 q.le,ia,← Zk Q0];congr 1;ext d
  by_cases hs':d∈Ioo a b
  .
   rw[id0 hs',i1 hs'.2.le,ia,← Zz,← Zk Q0];congr 1;ext c;dsimp only[F]
   by_cases hσ:c∈Ioo d b
   . have t:(d,c)∈T:=⟨hs'.1,hσ.1,hσ.2⟩;rw[id0 t,id0 hσ];ring
   . have t:(d,c) ∉ T:=fun h=>hσ ⟨h.2.1,h.2.2⟩;rw[ic t,ic hσ]
  . rw[ic hs'];have g:∀ c:O,F (d,c)=0:=fun c=>(by dsimp only[F];rw[ic];intro h;exact hs' ⟨h.1,h.2.1.trans h.2.2⟩);simp_rw[g];simp
 have W:∫ p:O × O,F p ∂(volume.prod volume) =∫ c in a..b,∫ f in (0:O)..1,U (a+f*(c-a)) c/√(f*(1-f)):=by
  rw[integral_prod_symm F n,i1 q.le,ia,← Zk Q0];congr 1;ext c
  by_cases hσ:c∈Ioo a b
  .
   rw[id0 hσ]
   have G:∫ d:O,F (d,c) =∫ d in a..c,U d c/(√(d-a)*√(c-d)):=by
    rw[i1 hσ.1.le,ia,← Zk Q0];congr 1;ext d;dsimp only[F]
    by_cases hs':d∈Ioo a c
    . have t:(d,c)∈T:=⟨hs'.1,hs'.2,hσ.2⟩;rw[id0 t,id0 hs']
    . have t:(d,c) ∉ T:=fun h=>hs' ⟨h.1,h.2.1⟩;rw[ic t,ic hs']
   rw[G];have i:0< c-a:=sQ hσ.1;have z:=Zu (fun d:O=>U d c/(√(d-a)*√(c-d))) i.ne' a (a:=0) (b:=1);simp only[J9,J8,Ja,V8,smul_eq_mul] at z
   have s:∫ f in (0:O)..1,U (a+f*(c-a)) c/√(f*(1-f)) =(c-a)*∫ f in (0:O)..1,U ((c-a)*f+a) c/(√((c-a)*f+a-a)*√(c-((c-a)*f+a))):=by
    rw[← i3];refine i2 fun f v=>?_;rw[u0 (by norm_num)] at v;have H:(c-a)*f+a=a+f*(c-a):=(by ring);rw[H];have Q:a+f*(c-a)-a=(c-a)*f:=(by ring);have P:c-(a+f*(c-a))=(c-a)*(1-f):=(by ring);rw[Q,P,Zl i.le,Zl i.le,Zl v.1];have K:√(c-a)*√(c-a)=c-a:=mul_self_sqrt i.le
    by_cases hτ0:f=0
    . simp[hτ0]
    .
     by_cases hτ1:f=1
     . simp[hτ1]
     . have D:√f≠0:=Z0 (sP (Y8 v.1 (Ne.symm hτ0)));have B:√(1-f)≠0:=Z0 (sP (sQ (Y8 v.2 hτ1)));have A:√(c-a)≠0:=Z0 (sP i);field_simp[D,B,A];linear_combination U (a+f*(c-a)) c*K
   rw[s,z,mul_inv_cancel_left₀ i.ne']
  . rw[ic hσ];have g:∀ d:O,F (d,c)=0:=fun d=>(by dsimp only[F];rw[ic];intro h;exact hσ ⟨h.1.trans h.2.1,h.2.2⟩);simp_rw[g];simp
 exact X.symm.trans W
lemma Fu {a b:O} (E:a< b) {g:O->O} (c:l g (Icc a b)) (q:∀ s∈Ico a b,∫ d in s..b,g d/√(d-s)=0) : ∀ s∈Icc a b,g s=0:=by have f:∀ t∈Ico a b,∫ d in t..b,g d=0:=(by intro t h;have v:t< b:=h.2;have N:l (fun p:O × O=>(fun _ d=>g d) p.1 p.2) (Icc t b×ˢIcc t b):=c.comp kS fun p K=>⟨l2 h.1 K.2.1,K.2.2⟩;have n:=Dj (U:=fun _ d=>g d) v N;have A:∫ k in t..b,(1/√(k-t))*∫ d in k..b,g d/√(d-k)=0:=(by have u:∀ k∈Ioo t b,(1/√(k-t))*∫ d in k..b,g d/√(d-k)=0:=(by intro k w;rw[q k ⟨l2 h.1 w.1.le,w.2⟩,J9]);rw[i1 v.le,ia,Zm Q0 u];simp);have y:∫ d in t..b,∫ j in (0:O)..1,g d/√(j*(1-j)) =π*∫ d in t..b,g d:=(by rw[← i3];refine i2 fun d _=>?_;have B:(fun j:O=>g d/√(j*(1-j)))=fun j=>g d*(1/√(j*(1-j))):=(by ext j;ring);rw[B,i3,A4,J6]);rw[A,y] at n;exact (Yq.mp n.symm).resolve_left Z2.ne');have F:∀ s∈Ioo a b,g s=0:=(by intro s i;have m:∀ t∈Ioo a b,∫ d in a..t,g d=0:=(by intro t h;have H:IntervalIntegrable g volume a t:=(c.mono (by rw[u0 h.1.le];exact W3 h.2.le)).intervalIntegrable;have G:IntervalIntegrable g volume t b:=(c.mono (by rw[u0 h.2.le];exact W2 h.1.le)).intervalIntegrable;have P:(∫ d in a..t,g d)+∫ d in t..b,g d=∫ d in a..b,g d:=i7 H G;rw[f t ⟨h.1.le,h.2⟩,f a ⟨le_refl a,E⟩] at P;linarith);have r:IntervalIntegrable g volume a s:=(c.mono (by rw[u0 i.1.le];exact W3 i.2.le)).intervalIntegrable;have D:=Jq r ((c.mono e).stronglyMeasurableAtFilter Yt s i) (c.continuousAt (Q3 i.1 i.2));have J:(fun _:O=>(0:O)) =ᶠ[𝓝 s] fun t=>∫ d in a..t,g d:=(by filter_upwards [W0 i.1 i.2] with t h using (m t h).symm);exact ((D.congr_of_eventuallyEq J).unique (hasDerivAt_const s (0:O))));intro s i;have z:Tendsto g (𝓝[Ioo a b] s) (𝓝 (g s)):=(c s i).mono_left (nhdsWithin_mono s e);have M:(𝓝[Ioo a b] s).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (by rw[closure_Ioo E.ne];exact i);exact Ys z (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x L=>(F x L).symm))
lemma G4 {u:O} (z:0< u) {g:O->O} (d:l g (Icc 0 u)) : ∫ w in (0:O)..u,(w/√(u^2-w^2))*∫ t in (0:O)..w,g t/√(w^2-t^2) =(π/2)*∫ t in (0:O)..u,g t:=by
 obtain⟨M,D⟩:=(Ec Q2) d;have E:0<=M:=l2 (Qu (g 0)) (D 0 (W4.mpr z.le));let T:Set (O × O):={p:O × O | 0< p.2/\p.2< p.1/\p.1< u};have i:MeasurableSet T:=(Zo V3 V2).inter ((Zo V2 Zy).inter (Zo Zy V3));let F:O × O->O:=T.indicator (fun p=>g p.2*(p.1/(√(u^2-p.1^2)*√(p.1^2-p.2^2))))
 have q:AEStronglyMeasurable F (volume.prod volume):=by
  let c:O->O:=fun t=>g (max 0 (min u t))
  have k:Continuous c:=by
   refine d.comp_continuous (cK.max (cK.min Wc)) fun t=>?_
   exact⟨Qc _ _,max_le z.le (Qa _ _)⟩
  have y:F=T.indicator (fun p=>c p.2*(p.1/(√(u^2-p.1^2)*√(p.1^2-p.2^2)))):=by
   ext p;by_cases hp:p∈T
   . simp only[F,id0 hp,c];have r:p.2∈Icc 0 u:=⟨hp.1.le,Yz (hp.2.1.trans hp.2.2)⟩;simp[min_eq_right r.2,max_eq_right r.1]
   . simp[F,hp]
  rw[y];exact (((k.measurable.comp V2).mul (Zy.div (by fun_prop))).indicator i).aestronglyMeasurable
 have j:Integrable F (volume.prod volume):=by
  refine⟨q,?_⟩
  rw[HasFiniteIntegral];simp_rw[← ofReal_norm]
  have A:∫⁻ p:O × O,Zb ‖F p‖ ∂(volume.prod volume) <=∫⁻ p:O × O,T.indicator (fun p=>Zb (M*(p.1/(√(u^2-p.1^2)*√(p.1^2-p.2^2))))) p ∂(volume.prod volume):=by
   refine lintegral_mono fun p=>?_
   by_cases hp:p∈T
   . simp only[F,id0 hp];refine Zt ?_;have m:0< p.1:=l1 hp.1 hp.2.1;have f:0<=p.1/(√(u^2-p.1^2)*√(p.1^2-p.2^2)):=Qh m.le (Qj (s1 _) (s1 _));rw[norm_mul,Qt f];have r:p.2∈Icc 0 u:=⟨hp.1.le,Yz (hp.2.1.trans hp.2.2)⟩;exact d4 (D p.2 r) f
   . simp[F,hp]
  refine l4 A ?_
  rw[lintegral_prod_symm _ (Measurable.aemeasurable ((by fun_prop:Measurable fun p:O × O =>
   Zb (M*(p.1/(√(u^2-p.1^2)*√(p.1^2-p.2^2))))).indicator i))]
  have s:∀ t:O,∫⁻ w:O,T.indicator (fun p=>Zb (M*(p.1/(√(u^2-p.1^2)*√(p.1^2-p.2^2))))) (w,t) =(Ioo 0 u).indicator (fun _=>Zb (M*(π/2))) t:=by
   intro t
   by_cases ht:t∈Ioo 0 u
   .
    rw[id0 ht]
    have B:(fun w:O=>T.indicator (fun p=>Zb (M*(p.1/(√(u^2-p.1^2)*√(p.1^2-p.2^2))))) (w,t)) =(Ioo t u).indicator (fun w=>Zb (M*(w/(√(u^2-w^2)*√(w^2-t^2))))):=by
     ext w;by_cases b:w∈Ioo t u
     . have n:(w,t)∈T:=⟨ht.1,b.1,b.2⟩;rw[id0 n,id0 b]
     . have n:(w,t) ∉ T:=fun h=>b ⟨h.2.1,h.2.2⟩;rw[ic n,ic b]
    rw[B,Zw Q0];have v:IntegrableOn (fun w=>M*(w/(√(u^2-w^2)*√(w^2-t^2)))) (Ioo t u) volume:=((j0 ht.2.le).mp (Al ht.1.le ht.2)).const_mul M
    rw[← Zx v
     (ae_restrict_of_forall_mem Q0 fun w b=>by
      have:0< w:=l1 ht.1 b.1
      positivity),
     Zz,← ia,
     ← i1 ht.2.le,
     Bt ht.1.le ht.2]
   . rw[ic ht];have a:∀ w:O,T.indicator (fun p=>Zb (M*(p.1/(√(u^2-p.1^2)*√(p.1^2-p.2^2))))) (w,t)=0:=(by intro w;rw[ic];intro h;exact ht ⟨h.1,h.2.1.trans h.2.2⟩);simp_rw[a];simp
  simp_rw[s];rw[Zw Q0,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo];exact ENNReal.mul_lt_top V5 V5
 have H:∫ p:O × O,F p ∂(volume.prod volume) =∫ w in (0:O)..u,(w/√(u^2-w^2))*∫ t in (0:O)..w,g t/√(w^2-t^2):=by
  rw[integral_prod F j,i1 z.le,ia,← Zk Q0];congr 1;ext w
  by_cases b:w∈Ioo 0 u
  .
   rw[id0 b,i1 b.1.le,ia,← Zz,← Zk Q0];congr 1;ext t;dsimp only[F]
   by_cases ht:t∈Ioo 0 w
   . have n:(w,t)∈T:=⟨ht.1,ht.2,b.2⟩;rw[id0 n,id0 ht];ring
   . have n:(w,t) ∉ T:=fun h=>ht ⟨h.1,h.2.1⟩;rw[ic n,ic ht]
  . rw[ic b];have a:∀ t:O,F (w,t)=0:=fun t=>(by dsimp only[F];rw[ic];intro h;exact b ⟨h.1.trans h.2.1,h.2.2⟩);simp_rw[a];simp
 have G:∫ p:O × O,F p ∂(volume.prod volume)=(π/2)*∫ t in (0:O)..u,g t:=by
  rw[integral_prod_symm F j,i1 z.le,ia,← Zz,← Zk Q0];congr 1;ext t
  by_cases ht:t∈Ioo 0 u
  .
   rw[id0 ht]
   have x:∫ w:O,F (w,t) =∫ w in t..u,g t*(w/(√(u^2-w^2)*√(w^2-t^2))):=by
    rw[i1 ht.2.le,ia,← Zk Q0];congr 1;ext w;dsimp only[F]
    by_cases b:w∈Ioo t u
    . have n:(w,t)∈T:=⟨ht.1,b.1,b.2⟩;rw[id0 n,id0 b]
    . have n:(w,t) ∉ T:=fun h=>b ⟨h.2.1,h.2.2⟩;rw[ic n,ic b]
   rw[x,i3,Bt ht.1.le ht.2,J6]
  . rw[ic ht];have a:∀ w:O,F (w,t)=0:=fun w=>(by dsimp only[F];rw[ic];intro h;exact ht ⟨h.1,h.2.1.trans h.2.2⟩);simp_rw[a];simp
 exact H.symm.trans G
lemma Hk {b:O} (E:0< b) {B:O->O} (c:l B (Icc 0 b)) (j:∀ u∈Ioc 0 b,∫ w in (0:O)..u,w*B w/√(u^2-w^2)=0) : ∀ w∈Ioc 0 b,B w=0:=by
 have a:l (fun t:O=>t*B t) (Icc 0 b):=kI.mul c;have f:∀ z∈Ioc 0 b,∫ w in (0:O)..z,w*B w=0:=(by intro z k;have i:=G4 (g:=fun t=>t*B t) k.1 (a.mono (W3 k.2));have q:∫ u in (0:O)..z,(u/√(z^2-u^2)) * ∫ w in (0:O)..u,w*B w/√(u^2-w^2)=0:=(by have n:∀ u∈Ioo 0 z,(u/√(z^2-u^2))*∫ w in (0:O)..u,w*B w/√(u^2-w^2)=0:=(by intro u y;rw[j u ⟨y.1,l2 y.2.le k.2⟩,J9]);rw[i1 k.1.le,ia,Zm Q0 n];simp);rw[q] at i;exact (Yq.mp i.symm).resolve_left (by positivity));have s:∀ w∈Ioo 0 b,w*B w=0:=by intro w d;have m:IntervalIntegrable (fun t=>t*B t) volume 0 w:=(a.mono (by rw[u0 d.1.le];exact W3 d.2.le)).intervalIntegrable;have r:=Jq m ((a.mono e).stronglyMeasurableAtFilter Yt w d) (a.continuousAt (Q3 d.1 d.2));have v:(fun _:O=>(0:O)) =ᶠ[𝓝 w] fun z=>∫ t in (0:O)..z,t*B t:=(by filter_upwards [W0 d.1 d.2] with z k using (f z ⟨k.1,Yz k.2⟩).symm);exact (r.congr_of_eventuallyEq v).unique (hasDerivAt_const w (0:O))
 have h:∀ w∈Ioo 0 b,B w=0:=fun w d =>
  (Yq.mp (s w d)).resolve_left d.1.ne'
 intro w d;have p:Tendsto B (𝓝[Ioo 0 b] w) (𝓝 (B w)):=(c w ⟨d.1.le,d.2⟩).mono_left (nhdsWithin_mono w e);have D:(𝓝[Ioo 0 b] w).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (by rw[closure_Ioo E.ne];exact⟨d.1.le,d.2⟩);exact Ys p (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x A=>(h x A).symm))
lemma Da {d s c M:O} (jm:0< s) (hc:0< c) {a b a' b':O->O} {g gp gξ:O->O->O} (hx:∀ p∈Ioo (d-s) (d+s),DA a (a' p) p) (hw:∀ p∈Ioo (d-s) (d+s),DA b (b' p) p) (w:∀ p∈Ioo (d-s) (d+s),a p< b p) (hv:∀ p∈Ioo (d-s) (d+s),c<=b p-a p) (h4:∀ p∈Ioo (d-s) (d+s),b p-a p<=M) (B:∀ p∈Ioo (d-s) (d+s),|a' p|<=M) (h5:∀ p∈Ioo (d-s) (d+s),|b' p|<=M) (Y:∀ p∈Ioo (d-s) (d+s),g p (a p)=0) (X:∀ p∈Ioo (d-s) (d+s),g p (b p)=0) (n:∀ p∈Ioo (d-s) (d+s),l (g p) (Icc (a p) (b p))) (j4:∀ p∈Ioo (d-s) (d+s),∀ h∈Icc (a p) (b p),c*((h-a p)*(b p-h))<=g p h) (j3:∀ p∈Ioo (d-s) (d+s),∀ h∈Icc (a p) (b p),g p h<=M) (N:l (gp d) (Icc (a d) (b d))) (W:l (gξ d) (Icc (a d) (b d))) (h3:∀ p∈Ioo (d-s) (d+s),∀ h∈Icc (a p) (b p),|gp p h|<=M) (hf:∀ p∈Ioo (d-s) (d+s),∀ h∈Icc (a p) (b p),|gξ p h|<=M) (hb:∀ p∈Ioo (d-s) (d+s),∀ u∈Ioo (0:O) 1,DA (fun q=>g q (a q+(b q-a q)*u)) (gp p (a p+(b p-a p)*u) + gξ p (a p+(b p-a p)*u)*(a' p+(b' p-a' p)*u)) p) (Z:∀ h∈Ioo (a d) (b d),DA (g d) (gξ d h) h) : DA (fun p=>∫ h in a p..b p,√(g p h)) (∫ h in a d..b d,gp d h/(2*√(g d h))) d:=by
 let I:Set O:=Ioo (d-s) (d+s);have D:I∈𝓝 d:=W0 (by linarith) (by linarith);have f:d∈I:=⟨by linarith,by linarith⟩;have hy:0<=M:=l2 (o (a' d)) (B d f);let h:O->O->O:=fun p u=>a p+(b p-a p)*u;let r:O->O->O:=fun p u=>a' p+(b' p-a' p)*u;let F:O->O->O:=fun p u=>(b p-a p)*√(g p (h p u))
 let F':O->O->O:=fun p u =>
  (b' p-a' p)*√(g p (h p u)) + (b p-a p)*((gp p (h p u)+gξ p (h p u)*r p u)/(2*√(g p (h p u))))
 have h9:∀ p∈I,∫ t in a p..b p,√(g p t)=∫ u in Ioo (0:O) 1,F p u:=by intro p x;have E:=Zu (fun t:O=>√(g p t)) (Z0 (sQ (w p x))) (a p) (a:=0) (b:=1);simp only[J9,J8,Ja,V8,smul_eq_mul] at E;have jc:∫ t in a p..b p,√(g p t) =(b p-a p)*∫ u in (0:O)..1,√(g p ((b p-a p)*u+a p)):=(by rw[E,mul_inv_cancel_left₀ (Z0 (sQ (w p x)))]);rw[jc,← i3,i1 (by norm_num),ia];refine Zm Q0 fun u _=>?_;dsimp[F,h];ring_nf
 have j:∀ p∈I,∀ u∈Ioo (0:O) 1,c^3*(u*(1-u))<=g p (h p u):=by
  intro p x u i;have k:h p u∈Icc (a p) (b p):=(by have Q:0<=b p-a p:=Yz (sQ (w p x));exact⟨by dsimp[h];nlinarith[i.1],by dsimp[h];nlinarith[i.2]⟩);have jd:(h p u-a p)*(b p-h p u)=(b p-a p)^2*(u*(1-u)):=(by dsimp[h];ring);have h1:=j4 p x (h p u) k;rw[jd] at h1;have hg:c^2<=(b p-a p)^2:=(by nlinarith[hv p x]);have jg:0<=u*(1-u):=Qj i.1.le (Yz (sQ i.2))
  calc
   c^3*(u*(1-u))=c*(c^2*(u*(1-u))):=by ring
   _<=c*((b p-a p)^2*(u*(1-u))):=d3 (d4 hg jg) hc.le
   _<=g p (h p u):=h1
 let bound:O->O:=fun u =>
  (2*M*√M+M*(M+M*(3*M))/(2*√(c^3)))*(1/√(u*(1-u)))
 have A:Integrable bound (volume.restrict (Ioo (0:O) 1)):=by
  have hi:IntegrableOn (fun u:O=>1/√(u*(1-u))) (Ioo 0 1) volume:=
   (j0 (by norm_num)).mp
    K3
  exact hi.const_mul _
 have T:∀ᶠ p in 𝓝 d,AEStronglyMeasurable (F p) (volume.restrict (Ioo (0:O) 1)):=by
  filter_upwards [D] with p x
  have J:l (F p) (Icc 0 1):=by
   refine kM ((n p x).comp (by fun_prop) fun u i=>?_).sqrt
   have Q:0<=b p-a p:=Yz (sQ (w p x));exact⟨by dsimp[h];nlinarith[i.1],by dsimp[h];nlinarith[i.2]⟩
  exact (J.mono e).aestronglyMeasurable Q0
 have h7:Integrable (F d) (volume.restrict (Ioo (0:O) 1)):=by
  have J:l (F d) (Icc 0 1):=by
   refine kM ((n d f).comp (by fun_prop) fun u i=>?_).sqrt
   have Q:0<=b d-a d:=Yz (sQ (w d f));exact⟨by dsimp[h];nlinarith[i.1],by dsimp[h];nlinarith[i.2]⟩
  exact J.integrableOn_Icc.mono_set e
 have P:AEStronglyMeasurable (F' d) (volume.restrict (Ioo (0:O) 1)):=by
  have L:MapsTo (h d) (Ioo 0 1) (Icc (a d) (b d)):=fun u i=>(by have Q:0<=b d-a d:=Yz (sQ (w d f));exact⟨by dsimp[h];nlinarith[i.1],by dsimp[h];nlinarith[i.2]⟩);have hs:l (fun u=>g d (h d u)) (Ioo 0 1):=(n d f).comp (by fun_prop) L;have hg:l (fun u=>gp d (h d u)) (Ioo 0 1):=N.comp (by fun_prop) L;have jj:l (fun u=>gξ d (h d u)) (Ioo 0 1):=W.comp (by fun_prop) L
  have J:l (F' d) (Ioo 0 1):=by
   refine (kM hs.sqrt).add (kM ((hg.add (jj.mul (by fun_prop))).div (kM hs.sqrt) fun u i=>?_))
   have he:0< g d (h d u):=l3 (Qi (Qk hc 3) (Qi i.1 (sQ i.2))) (j d f u i);exact Z0 (Qi (by norm_num) (sP he))
  exact J.aestronglyMeasurable Q0
 have K:∀ᵐ u ∂(volume.restrict (Ioo (0:O) 1)),∀ p∈I,‖F' p u‖<=bound u:=by
  rw[ib Q0];refine Jt fun u i p x=>?_;have k:h p u∈Icc (a p) (b p):=(by have Q:0<=b p-a p:=Yz (sQ (w p x));exact⟨by dsimp[h];nlinarith[i.1],by dsimp[h];nlinarith[i.2]⟩);have y:=j p x u i;have m:0< g p (h p u):=l3 (Qi (Qk hc 3) (Qi i.1 (sQ i.2))) y;have hq:√(c^3)*√(u*(1-u))<=√(g p (h p u)):=by rw[← Zl (Yz (Qk hc 3))];exact s3 y
  have ja:√(u*(1-u))<=1:=by
   calc
    √(u*(1-u))<=√1:=s3 (by nlinarith[i.1,i.2])
    _=1:=Vb
  have ha:1<=1/√(u*(1-u)):=(Yh (sP (Qi i.1 (sQ i.2)))).mpr (by linarith)
  have ho:|(b' p-a' p)*√(g p (h p u))|<=2*M*√M:=by
   rw[a3,Q6 (s1 _)]
   have jf:|b' p-a' p|<=2*M:=by
    calc
     |b' p-a' p|<=|b' p|+|a' p|:=Qm _ _
     _<=M+M:=Q8 (h5 p x) (B p x)
     _=2*M:=by ring
   exact Q9 jf (s3 (j3 p x _ k)) (s1 _) (by positivity)
  have hd:|r p u|<=3*M:=by
   dsimp[r]
   calc
    |a' p+(b' p-a' p)*u|<=|a' p|+|b' p-a' p| *|u| :=(a4 _ _).trans (by rw[a3])
    _<=M+(|b' p|+|a' p|)*1:=by
      refine Q8 (B p x) ?_
      exact Q9 (Qm _ _) (by rw[Q5 i.1];exact i.2.le) (o _) (by positivity)
    _<=M+(M+M)*1:=by linarith[h5 p x,B p x]
    _=3*M:=by ring
  have hn:|(b p-a p)*((gp p (h p u)+gξ p (h p u)*r p u)/(2*√(g p (h p u))))| <=(M*(M+M*(3*M))/(2*√(c^3)))*(1/√(u*(1-u))):=by
   rw[a3,Qn,Q5 (sQ (w p x)),Q5 (Qi (by norm_num) (sP m))]
   have jb:|gp p (h p u)+gξ p (h p u)*r p u|<=M+M*(3*M):=by
    calc
     |gp p (h p u)+gξ p (h p u)*r p u|
     <=|gp p (h p u)|+|gξ p (h p u)| *|r p u| :=(a4 _ _).trans (by rw[a3])
     _<=M+M*(3*M):=Q8 (h3 p x _ k) (Q9 (hf p x _ k) hd (o _) hy)
   have z:0<2*(√(c^3)*√(u*(1-u))):=Qi (by norm_num) (Qi (sP (Qk hc 3)) (sP (Qi i.1 (sQ i.2))))
   calc
    (b p-a p)*(|gp p (h p u)+gξ p (h p u)*r p u|/(2*√(g p (h p u))))
    <=M*((M+M*(3*M))/(2*(√(c^3)*√(u*(1-u))))):=by
      refine Q9 (h4 p x) ?_ (by positivity) hy
      exact div_le_div₀ (by positivity) jb z (by linarith)
    _=(M*(M+M*(3*M))/(2*√(c^3)))*(1/√(u*(1-u))):=by ring
  rw[n2];dsimp[F',bound]
  calc
   |(b' p-a' p)*√(g p (h p u)) + (b p-a p)*((gp p (h p u)+gξ p (h p u)*r p u)/(2*√(g p (h p u))))|
   <=|(b' p-a' p)*√(g p (h p u))| +
      |(b p-a p)*((gp p (h p u)+gξ p (h p u)*r p u)/(2*√(g p (h p u))))| :=
     a4 _ _
   _<=2*M*√M*(1/√(u*(1-u))) + (M*(M+M*(3*M))/(2*√(c^3)))*(1/√(u*(1-u))):=by
     refine Q8 ?_ hn
     calc
      |(b' p-a' p)*√(g p (h p u))|<=2*M*√M:=ho
      _<=2*M*√M*(1/√(u*(1-u))):=le_mul_of_one_le_right (by positivity) ha
   _=(2*M*√M+M*(M+M*(3*M))/(2*√(c^3)))*(1/√(u*(1-u))):=by ring
 have h8:∀ᵐ u ∂(volume.restrict (Ioo (0:O) 1)),∀ p∈I,DA (fun q=>F q u) (F' p u) p:=(by rw[ib Q0];refine Jt fun u i p x=>?_;have m:0< g p (h p u):=l3 (Qi (Qk hc 3) (Qi i.1 (sQ i.2))) (j p x u i);have hh:DA (fun q=>b q-a q) (b' p-a' p) p:=(hw p x).sub (hx p x);have U:DA (fun q=>√(g q (h q u))) ((gp p (h p u)+gξ p (h p u)*r p u)/(2*√(g p (h p u)))) p:=(hb p x u i).sqrt m.ne';exact hh.mul U);have j7:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le D T h7 P K A h8).2
 have hr:=j7.congr_of_eventuallyEq (by
  filter_upwards [D] with p x using h9 p x)
 have hl:Integrable (F' d) (volume.restrict (Ioo (0:O) 1)):=(hasDerivAt_integral_of_dominated_loc_of_deriv_le D T h7 P K A h8).1;let H:O->O:=fun u=>r d u*√(g d (h d u))
 let H':O->O:=fun u =>
  (b' d-a' d)*√(g d (h d u)) + (b d-a d)*(gξ d (h d u)*r d u/(2*√(g d (h d u))))
 let G:O->O:=fun u=>(b d-a d)*(gp d (h d u)/(2*√(g d (h d u))))
 have h6:Integrable G (volume.restrict (Ioo (0:O) 1)):=by
  have hk:AEStronglyMeasurable G (volume.restrict (Ioo (0:O) 1)):=by
   have L:MapsTo (h d) (Ioo 0 1) (Icc (a d) (b d)):=fun u i=>(by have Q:0<=b d-a d:=Yz (sQ (w d f));exact⟨by dsimp[h];nlinarith[i.1],by dsimp[h];nlinarith[i.2]⟩);have hs:l (fun u=>g d (h d u)) (Ioo 0 1):=(n d f).comp (by fun_prop) L;have hg:l (fun u=>gp d (h d u)) (Ioo 0 1):=N.comp (by fun_prop) L
   refine (kM (hg.div (kM hs.sqrt) fun u i=>?_)).aestronglyMeasurable
    Q0
   have he:0< g d (h d u):=l3 (Qi (Qk hc 3) (Qi i.1 (sQ i.2))) (j d f u i);exact Z0 (Qi (by norm_num) (sP he))
  have j6:Integrable (fun u=>(M*M/(2*√(c^3)))*(1/√(u*(1-u)))) (volume.restrict (Ioo (0:O) 1)):=((j0 (by norm_num)).mp K3).const_mul _;refine j6.mono' hk ?_;rw[ib Q0];refine Jt fun u i=>?_;have k:h d u∈Icc (a d) (b d):=(by have Q:0<=b d-a d:=Yz (sQ (w d f));exact⟨by dsimp[h];nlinarith[i.1],by dsimp[h];nlinarith[i.2]⟩);have y:=j d f u i;have m:0< g d (h d u):=l3 (Qi (Qk hc 3) (Qi i.1 (sQ i.2))) y;have hq:√(c^3)*√(u*(1-u))<=√(g d (h d u)):=(by rw[← Zl (Yz (Qk hc 3))];exact s3 y);rw[n2];dsimp[G];rw[a3,Qn,Q5 (sQ (w d f)),Q5 (Qi (by norm_num) (sP m))];have z:0<2*(√(c^3)*√(u*(1-u))):=Qi (by norm_num) (Qi (sP (Qk hc 3)) (sP (Qi i.1 (sQ i.2))))
  calc
   (b d-a d)*(|gp d (h d u)|/(2*√(g d (h d u))))
   <=M*(M/(2*(√(c^3)*√(u*(1-u))))):=Q9 (h4 d f) (div_le_div₀ hy (h3 d f _ k) z (by linarith)) (by positivity) hy
   _=(M*M/(2*√(c^3)))*(1/√(u*(1-u))):=by ring
 have h2:∀ u:O,F' d u=H' u+G u:=fun u=>(by dsimp[F',H',G];ring);have S:IntervalIntegrable H' volume 0 1:=(by have E:H'=fun u=>F' d u-G u:=(by ext u;linarith[h2 u]);rw[E];exact (j0 (by norm_num)).mpr (hl.sub h6));have hz:∀ u∈Ioo (0:O) 1,DA H (H' u) u:=by intro u i;have hm:h d u∈Ioo (a d) (b d):=(by have Q:0< b d-a d:=sQ (w d f);exact⟨by dsimp[h];nlinarith[i.1],by dsimp[h];nlinarith[i.2]⟩);have m:0< g d (h d u):=l3 (Qi (Qk hc 3) (Qi i.1 (sQ i.2))) (j d f u i);have ji:DA (r d) (b' d-a' d) u:=(by have h1:DA (fun v:O=>a' d+(b' d-a' d)*v) (0+(b' d-a' d)*1) u:=(hasDerivAt_const u (a' d)).add ((W7 u).const_mul (b' d-a' d));simpa[r] using h1);have je:DA (h d) (b d-a d) u:=(by have h1:DA (fun v:O=>a d+(b d-a d)*v) (0+(b d-a d)*1) u:=(hasDerivAt_const u (a d)).add ((W7 u).const_mul (b d-a d));simpa[h] using h1);have jh:DA (fun v=>√(g d (h d v))) ((gξ d (h d u)*(b d-a d))/(2*√(g d (h d u)))) u:=((Z (h d u) hm).comp u je).sqrt m.ne';have j2:=ji.mul jh;have j9:(b' d-a' d)*√(g d (h d u)) + r d u*(gξ d (h d u)*(b d-a d)/(2*√(g d (h d u))))=H' u:=(by dsimp[H'];ring);rwa[j9] at j2
 have R:l H (Icc 0 1):=by
  refine Continuous.continuousOn (by fun_prop) |>.mul ?_
  refine ((n d f).comp (by fun_prop) fun u i=>?_).sqrt
  have Q:0<=b d-a d:=Yz (sQ (w d f));exact⟨by dsimp[h];nlinarith[i.1],by dsimp[h];nlinarith[i.2]⟩
 have jl:Tendsto H (𝓝[>] (0:O)) (𝓝 0):=(by have h0:H 0=0:=(by simp[H,h,Y d f]);have ht:Tendsto H (𝓝[Ioo 0 1] (0:O)) (𝓝 (H 0)):=(R 0 (W4.mpr (by norm_num))).mono_left (nhdsWithin_mono 0 e);rw[nhdsWithin_Ioo_eq_nhdsGT (by norm_num:(0:O)<1),h0] at ht;exact ht);have jk:Tendsto H (𝓝[<] (1:O)) (𝓝 0):=(by have h1:H 1=0:=(by simp[H,h,X d f]);have ht:Tendsto H (𝓝[Ioo 0 1] (1:O)) (𝓝 (H 1)):=(R 1 (W5.mpr (by norm_num))).mono_left (nhdsWithin_mono 1 e);rw[nhdsWithin_Ioo_eq_nhdsLT (by norm_num:(0:O)<1),h1] at ht;exact ht);have hj:∫ u in Ioo (0:O) 1,H' u=0:=(by rw[← ia,← i1 (by norm_num),Zn (by norm_num) hz S jl jk,Jc]);have j5:∫ u in Ioo (0:O) 1,F' d u =∫ t in a d..b d,gp d t/(2*√(g d t)):=(by have h1:∫ u in Ioo (0:O) 1,F' d u =(∫ u in Ioo (0:O) 1,H' u)+∫ u in Ioo (0:O) 1,G u:=(by simp_rw[h2];exact integral_add ((j0 (by norm_num)).mp S) h6);rw[h1,hj,J8];have E:=Zu (fun t:O=>gp d t/(2*√(g d t))) (Z0 (sQ (w d f))) (a d) (a:=0) (b:=1);simp only[J9,J8,Ja,V8,smul_eq_mul] at E;rw[← ia,← i1 (by norm_num)];have j8:∫ u in (0:O)..1,G u =(b d-a d)*∫ u in (0:O)..1,gp d ((b d-a d)*u+a d) / (2*√(g d ((b d-a d)*u+a d))):=(by rw[← i3];refine i2 fun u _=>?_;dsimp[G,h];ring_nf);rw[j8,E,mul_inv_cancel_left₀ (Z0 (sQ (w d f)))]);rwa[j5] at hr
lemma D4 {f:O->O} {Vo d s v u b a t:O} (c:∀ M∈Icc Vo d,0<=f M) (q:ConcaveOn O (Icc Vo d) f) (h:b∈Icc Vo d) (g:a∈Icc Vo d) (r:0<=t) (F:t<=1) (L:|s*b+v|<=f b) (K:|s*a+u|<=f a) : (1-t)*√(max 0 ((f b)^2-(s*b+v)^2)) + t*√(max 0 ((f a)^2-(s*a+u)^2)) <=√(max 0 ((f ((1-t)*b+t*a))^2 - (s*((1-t)*b+t*a)+((1-t)*v+t*u))^2)):=by have A:0<=(f b)^2-(s*b+v)^2:=(by nlinarith[Jj (s*b+v),o (s*b+v),c b h]);have z:0<=(f a)^2-(s*a+u)^2:=(by nlinarith[Jj (s*a+u),o (s*a+u),c a g]);set n:=s*b+v;set j:=√(max 0 ((f b)^2-n^2));set m:=s*a+u;set i:=√(max 0 ((f a)^2-m^2));have x:n^2+j^2=(f b)^2:=(by dsimp[j];rw[max_eq_right A,s2 A];ring);have w:m^2+i^2=(f a)^2:=(by dsimp[i];rw[max_eq_right z,s2 z];ring);have J:n*m+j*i<=f b*f a:=(by have H:(n*m+j*i)^2<=(n^2+j^2)*(m^2+i^2):=(by nlinarith[q0 (n*i-j*m)]);rw[x,w] at H;nlinarith[q0 (f b*f a-(n*m+j*i)),Qj (c b h) (c a g)]);have E:(1-t)*b+t*a∈Icc Vo d:=c0 Vo d h g (by linarith) r (by ring);have G:(1-t)*f b+t*f a<=f ((1-t)*b+t*a):=q.2 h g (by linarith) r (by ring);have y:(1-t)*n+t*m=s*((1-t)*b+t*a)+((1-t)*v+t*u):=(by dsimp[n,m];ring);have k:((1-t)*n+t*m)^2+((1-t)*j+t*i)^2 <=(f ((1-t)*b+t*a))^2:=(by have R:((1-t)*n+t*m)^2+((1-t)*j+t*i)^2 =(1-t)^2*(n^2+j^2)+t^2*(m^2+i^2) + 2*(1-t)*t*(n*m+j*i):=(by ring);rw[R,x,w];have Q:2*(1-t)*t*(n*m+j*i)<=2*(1-t)*t*(f b*f a):=d3 J (by nlinarith);have p:0<=(1-t)*f b+t*f a:=Z6 (Qj (Qf.mpr F) (c b h)) (Qj r (c a g));have P:((1-t)*f b+t*f a)^2<=(f ((1-t)*b+t*a))^2:=(by nlinarith only[G,p,c _ E]);have N:(1-t)^2*(f b)^2+t^2*(f a)^2+2*(1-t)*t*(f b*f a) =((1-t)*f b+t*f a)^2:=(by ring);linarith only[Q,P,N]);have D:0<=(f ((1-t)*b+t*a))^2 - (s*((1-t)*b+t*a)+((1-t)*v+t*u))^2:=(by rw[← y];linarith only[k,q0 ((1-t)*j+t*i)]);rw[max_eq_right D,← y];have B:0<=(1-t)*j+t*i:=Z6 (Qj (Qf.mpr F) (s1 _)) (Qj r (s1 _));rw[Real.le_sqrt B (by linarith only[k,q0 ((1-t)*j+t*i)])];linarith only[k]
lemma Fo {f:O->O} {Vo v s h:O} (hc:l f (Icc Vo v)) (Y:∀ p∈Icc Vo v,0<=f p) (he:ConcaveOn O (Icc Vo v) f) (hA:0<∫ p in Icc Vo v,√(max 0 ((f p)^2-(s*p+h)^2))) :
  let g:=fun p=>√(max 0 ((f p)^2-(s*p+h)^2));let A:=∫ p in Icc Vo v,g p;∃ X:O->O,l X (Icc 0 1) /\(∀ u∈Icc (0:O) 1,X u∈Icc Vo v) /\(∀ u∈Ioo (0:O) 1,0< g (X u)) /\(∀ u∈Ioo (0:O) 1,DA X (A/g (X u)) u):=by
 intro g A;have K:l g (Icc Vo v):=(by have h1:l (fun p=>(f p)^2-(s*p+h)^2) (Icc Vo v):=(hc.pow 2).sub ((kM kI).add kC |>.pow 2);exact ((Cc (cK.max Wc)) h1).sqrt);let S:Set O:={p∈Icc Vo v | 0< g p}
 have P:S.Nonempty:=by
  by_contra hemp
  rw[not_nonempty_iff_eq_empty] at hemp
  have hq:∫ p in Icc Vo v,g p=0:=by
   rw[Zm m0 (g:=fun _=>(0:O))]
   . simp
   . intro p i;have hv:g p<=0:=Jm.mp fun U=>(by have:p∈S:=⟨i,U⟩;rw[hemp] at this;exact this);exact le_antisymm hv (s1 _)
  exact hA.ne' hq
 have E:BddBelow S:=⟨Vo,fun _ i=>i.1.1⟩;have G:BddAbove S:=⟨v,fun _ i=>i.1.2⟩;let c:O:=sInf S;let d:O:=sSup S;have h3:Vo<=c:=le_csInf P fun _ i=>i.1.1;have Z:d<=v:=csSup_le P fun _ i=>i.1.2
 have B:∀ p∈Ioo c d,0< g p:=by
  intro p i;obtain⟨j,z,j6⟩:=exists_lt_of_csInf_lt P i.1;obtain⟨k,J,j5⟩:=exists_lt_of_lt_csSup P i.2
  have ja:|s*j+h|<=f j:=by
   have U:=z.2
   have jc:0<(f j)^2-(s*j+h)^2:=by
    by_contra hle0
    have:g j=0:=by dsimp[g];rw[Y0 (Jm.mp hle0),sqrt_zero]
    linarith
   nlinarith[Jj (s*j+h),o (s*j+h),Y j z.1]
  have j9:|s*k+h|<=f k:=by
   have U:=J.2
   have jc:0<(f k)^2-(s*k+h)^2:=by
    by_contra hle0
    have:g k=0:=by dsimp[g];rw[Y0 (Jm.mp hle0),sqrt_zero]
    linarith
   nlinarith[Jj (s*k+h),o (s*k+h),Y k J.1]
  let t:O:=(p-j)/(k-j);have j7:0<=t:=Qh (by linarith) (by linarith);have jf:t<=1:=(J2 (by linarith)).mpr (by linarith);have h8:(1-t)*j+t*k=p:=(by dsimp[t];field_simp[show k-j≠0 by linarith];ring);have hf:(1-t)*h+t*h=h:=(by ring);have hb:=D4 Y he z.1 J.1 j7 jf ja j9;rw[h8,hf] at hb
  have ht:0<(1-t)*g j+t*g k:=by
   by_cases ht0':t=0
   . rw[ht0'];linarith[z.2]
   .
    have:0< t*g k:=Qi (Y8 j7 (Ne.symm ht0')) J.2
    have:0<=(1-t)*g j:=Qj (by linarith) z.2.le
    linarith
  linarith
 have q:c<=d:=by
  rcases P with ⟨p,i⟩
  exact l2 (csInf_le E i) (le_csSup G i)
 have hh:A=∫ p in c..d,g p:=by
  dsimp[A];rw[i1 q,← Zv,← Zk m0,← Zk m0];congr 1;ext p
  by_cases h1:p∈Icc Vo v
  .
   by_cases h2:p∈Icc c d
   . rw[id0 h1,id0 h2]
   . rw[id0 h1,ic h2];by_contra hne;have U:0< g p:=Y8 (s1 _) (Ne.symm hne);have ho:p∈S:=⟨h1,U⟩;exact h2 ⟨csInf_le E ho,le_csSup G ho⟩
  . have h2:p ∉ Icc c d:=fun h'=>h1 ⟨l2 h3 h'.1,l2 h'.2 Z⟩;rw[ic h1,ic h2]
 have jj:c< d:=by
  by_contra hb
  have ji:c=d:=le_antisymm q (Jm.mp hb);rw[ji,Zs] at hh;linarith
 have D:Icc c d⊆Icc Vo v:=fun _ hx=>⟨l2 h3 hx.1,l2 hx.2 Z⟩;let F:O->O:=fun p=>(∫ t in c..p,g t)/A
 have Q:l F (Icc c d):=by
  refine ContinuousOn.div_const ?_ A
  have jb:IntegrableOn g (uIcc c d) volume:=(by rw[u0 q];exact (K.mono D).integrableOn_Icc);have h1:=intervalIntegral.continuousOn_primitive_interval (f:=g) (a:=c) (b:=d) jb;rwa[u0 q] at h1
 have h5:∀ p∈Ioo c d,DA F (g p/A) p:=by intro p i;have h7:uIcc c p⊆Icc Vo v:=(by rw[u0 i.1.le];exact fun x hx=>D ⟨hx.1,l2 hx.2 i.2.le⟩);have h1:=Jq (K.mono h7).intervalIntegrable ((K.mono (e.trans D)).stronglyMeasurableAtFilter Yt p i) (K.continuousAt (Q3 (l4 h3 i.1) (l3 i.2 Z)));exact h1.div_const A
 have m:StrictMonoOn F (Icc c d):=by
  refine Wf (c0 c d) Q fun p i=>?_
  rw[W6] at i;rw[(h5 p i).deriv];exact Qg (B p i) hA
 have j2:F c=0:=(by simp[F]);have hz:F d=1:=by dsimp[F];rw[← hh,div_self hA.ne']
 have hp:F '' Icc c d=Icc 0 1:=by
  refine Subset.antisymm ?_ ?_
  .
   rintro y ⟨p,i,rfl⟩
   exact⟨j2▸m.monotoneOn (W4.mpr q) i i.1,hz▸m.monotoneOn i (W5.mpr q) i.2⟩
  . simpa[j2,hz] using Wg q Q
 let X:O->O:=Yo F (Icc c d);have w:∀ u∈Icc (0:O) 1,X u∈Icc c d:=fun u L=>(by have hs:u∈F '' Icc c d:=hp.symm▸L;exact Ym hs);have h4:∀ u∈Icc (0:O) 1,F (X u)=u:=fun u L=>(by have hs:u∈F '' Icc c d:=hp.symm▸L;exact Yn hs);have M:StrictMonoOn X (Icc 0 1):=(by intro hm ha hl h9 j8;by_contra hb;have hv:=m.monotoneOn (w hl h9) (w hm ha) (Jm.mp hb);rw[h4 hl h9,h4 hm ha] at hv;linarith);have W:l X (Icc 0 1):=(by intro u L;rw[continuousWithinAt_iff_continuousAt_domRestrict _ L,Metric.continuousAt_iff];intro ε je;by_contra hno;push Not at hno;have jg:∀ n:ℕ,∃ y:Icc (0:O) 1,dist y ⟨u,L⟩<1/(n+1:O) /\ε<=dist (X y) (X u):=fun n=>hno (1/(n+1:O)) (by positivity);choose y hy_dist hy_eps using jg;have hj:Tendsto (fun n=>(y n:O)) atTop (𝓝 u):=(by rw[Metric.tendsto_atTop];intro r hr;obtain⟨N,hN⟩:=exists_nat_one_div_lt hr;refine⟨N,fun n hn=>l3 (hy_dist n) ?_⟩;exact l2 (Jx (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN.le);obtain⟨p,T,φ,h6,H⟩:=Q2.tendsto_subseq (fun n=>w (y n) (y n).2);have hk:Tendsto (fun n=>F (X (y (φ n)))) atTop (𝓝 (F p)):=(Q p T).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ H (Jt fun n=>w (y (φ n)) (y (φ n)).2));have hg:Tendsto (fun n=>F (X (y (φ n)))) atTop (𝓝 u):=(hj.comp h6.tendsto_atTop).congr fun n=>(h4 (y (φ n)) (y (φ n)).2).symm;have jd:F p=u:=Ys hk hg;have hi:p=X u:=m.injOn T (w u L) (jd.trans (h4 u L).symm);rw[hi] at H;rw[Metric.tendsto_atTop] at H;obtain⟨N,hN⟩:=H ε je;have j8:dist (X (y (φ N))) (X u)<ε:=hN N Qe;linarith[j8,hy_eps (φ N)]);have R:∀ u∈Ioo (0:O) 1,X u∈Ioo c d:=(by intro u L;have h0:X 0=c:=m.injOn (w 0 (W4.mpr (by norm_num))) (W4.mpr q) ((h4 0 (W4.mpr (by norm_num))).trans j2.symm);have h1:X 1=d:=m.injOn (w 1 (W5.mpr (by norm_num))) (W5.mpr q) ((h4 1 (W5.mpr (by norm_num))).trans hz.symm);exact⟨h0▸M (W4.mpr (by norm_num)) (e L) L.1,h1▸M (e L) (W5.mpr (by norm_num)) L.2⟩);refine⟨X,W,fun u L=>D (w u L),fun u L=>B (X u) (R u L),fun u L=>?_⟩;have hw:ContinuousAt X u:=W.continuousAt (Q3 L.1 L.2);have j4:=h5 (X u) (R u L);have j3:g (X u)/A≠0:=Z0 (Qg (B (X u) (R u L)) hA);have jh:∀ᶠ y in 𝓝 u,F (X y)=y:=(by filter_upwards [Q3 L.1 L.2] with y hy using h4 y hy);have hd:=j4.of_local_left_inverse hw j3 jh;simpa[inv_div] using hd
theorem Gl {f:O->O} {Vo m s k j a:O} (_hab:Vo<=m) (F:l f (Icc Vo m)) (E:∀ w∈Icc Vo m,0<=f w) (G:ConcaveOn O (Icc Vo m) f) (M:0<=a) (P:a<=1) (hk:0<∫ w in Icc Vo m,√(max 0 ((f w)^2-(s*w+k)^2))) (hj:0<∫ w in Icc Vo m,√(max 0 ((f w)^2-(s*w+j)^2))) : ((1-a)*√(∫ w in Icc Vo m,√(max 0 ((f w)^2-(s*w+k)^2))) + a*√(∫ w in Icc Vo m,√(max 0 ((f w)^2-(s*w+j)^2))))^2 <=∫ w in Icc Vo m,√(max 0 ((f w)^2-(s*w+((1-a)*k+a*j))^2)):=by
 let g:O->O->O:=fun h w=>√(max 0 ((f w)^2-(s*w+h)^2));set d:=∫ w in Icc Vo m,g k w;set c:=∫ w in Icc Vo m,g j w;obtain⟨v,r,A,z,S⟩:=Fo F E G hk;obtain⟨t,q,y,x,Q⟩:=Fo F E G hj;let X:O->O:=fun u=>(1-a)*v u+a*t u;let X':O->O:=fun u=>(1-a)*(d/g k (v u))+a*(c/g j (t u))
 have n:∀ h:O,l (g h) (Icc Vo m):=fun h =>
  ((Cc (cK.max Wc)) ((F.pow 2).sub (((kM kI).add kC).pow 2))).sqrt
 have h5:∀ p:O,0< p->p<1/4 ->(1-2*p)*((1-a)*√d+a*√c)^2 <=∫ w in Icc Vo m,g ((1-a)*k+a*j) w:=by
  intro p Y hl;have i:p<=1-p:=by linarith
  have b:Icc p (1-p)⊆Ioo (0:O) 1:=fun u B =>
   ⟨l3 Y B.1,l4 B.2 (by linarith)⟩
  have N:∀ u∈uIcc p (1-p),DA X (X' u) u:=(by intro u B;rw[u0 i] at B;exact ((S u (b B)).const_mul (1-a)).add ((Q u (b B)).const_mul a));have K:l X' (uIcc p (1-p)):=by rw[u0 i];refine (kM (kC.div ((n k).comp (r.mono (b.trans e)) fun u B=>A u (e (b B))) fun u B=>Z0 (z u (b B)))).add (kM (kC.div ((n j).comp (q.mono (b.trans e)) fun u B=>y u (e (b B))) fun u B=>Z0 (x u (b B))))
  have D:X '' uIcc p (1-p)⊆Icc Vo m:=by
   rintro _ ⟨u,B,rfl⟩
   rw[u0 i] at B;exact c0 Vo m (A u (e (b B))) (y u (e (b B))) (by linarith) M (by ring)
  have j4:=Zq N K ((n ((1-a)*k+a*j)).mono D)
  have j5:∀ u∈Icc p (1-p),((1-a)*√d+a*√c)^2<=g ((1-a)*k+a*j) (X u)*X' u:=by
   intro u B;have h9:=b B;have U:=z u h9;have T:=x u h9;have h8:=A u (e h9);have h7:=y u (e h9)
   have hy:|s*v u+k|<=f (v u):=by
    have h4:0<(f (v u))^2-(s*v u+k)^2:=by
     by_contra ha;have:g k (v u)=0:=by dsimp[g];rw[Y0 (Jm.mp ha),sqrt_zero]
     linarith
    nlinarith only[h4,Jj (s*v u+k),o (s*v u+k),E _ h8]
   have hx:|s*t u+j|<=f (t u):=by
    have h4:0<(f (t u))^2-(s*t u+j)^2:=by
     by_contra ha;have:g j (t u)=0:=by dsimp[g];rw[Y0 (Jm.mp ha),sqrt_zero]
     linarith
    nlinarith only[h4,Jj (s*t u+j),o (s*t u+j),E _ h7]
   have hp:=D4 E G h8 h7 M P hy hx;have hh:0<=X' u:=(by dsimp[X'];positivity);have j6:((1-a)*√d+a*√c)^2 <=((1-a)*g k (v u)+a*g j (t u))*X' u:=(by set J:=g k (v u);set H:=g j (t u);have ho:2*√d*√c<=(d/J)*H+(c/H)*J:=(by have hn:√(d/J)^2=d/J:=s2 (by positivity);have hm:√(c/H)^2=c/H:=s2 (by positivity);have j2:√J^2=J:=s2 U.le;have hz:√H^2=H:=s2 T.le;have hv:√J≠0:=Z0 (sP U);have ht:√H≠0:=Z0 (sP T);have hd:(√(d/J)*√H)*(√(c/H)*√J)=√d*√c:=(by rw[sqrt_div hk.le,sqrt_div hj.le];field_simp[hv,ht]);have hs:=q0 (√(d/J)*√H-√(c/H)*√J);have hq:(√(d/J)*√H-√(c/H)*√J)^2 =√(d/J)^2*√H^2+√(c/H)^2*√J^2 - 2*((√(d/J)*√H)*(√(c/H)*√J)):=(by ring);rw[hq,hn,hm,j2,hz,hd] at hs;linarith only[hs]);have hc:J≠0:=U.ne';have hb:H≠0:=T.ne';have j3:((1-a)*J+a*H)*((1-a)*(d/J)+a*(c/H)) =(1-a)^2*d+a^2*c + (1-a)*a*((d/J)*H+(c/H)*J):=(by field_simp[hc,hb];ring);have hw:((1-a)*√d+a*√c)^2 =(1-a)^2*d+a^2*c+(1-a)*a*(2*√d*√c):=(by have hn:√d^2=d:=s2 hk.le;have hm:√c^2=c:=s2 hj.le;linear_combination (1-a)^2*hn+a^2*hm);dsimp[X'];rw[j3,hw];have he:0<=(1-a)*a:=Qj (Qf.mpr P) M;nlinarith only[ho,he]);exact l2 j6 (d4 hp hh)
  have h6:X p<=X (1-p):=by have j7:l X (Icc p (1-p)):=(kM (r.mono (b.trans e))).add (kM (q.mono (b.trans e)));exact monotoneOn_of_deriv_nonneg (c0 p (1-p)) j7 (fun u B=>(N u (by rw[u0 i];rw[W6] at B;exact e B)).differentiableAt.differentiableWithinAt) (fun u B=>by rw[W6] at B;rw[(N u (by rw[u0 i];exact e B)).deriv];dsimp[X'];have:=z u (b (e B));have:=x u (b (e B));positivity) (W4.mpr i) (W5.mpr i) i
  have Z:(1-2*p)*((1-a)*√d+a*√c)^2 <=∫ u in p..(1-p),g ((1-a)*k+a*j) (X u)*X' u:=by
   have hf:∫ _ in p..(1-p),((1-a)*√d+a*√c)^2 =(1-2*p)*((1-a)*√d+a*√c)^2:=(by rw[intervalIntegral.integral_const,smul_eq_mul];ring);rw[← hf]
   have W:IntervalIntegrable (fun u=>g ((1-a)*k+a*j) (X u)*X' u) volume p (1-p):=by
    refine (ContinuousOn.mul ?_ K).intervalIntegrable
    exact ((n ((1-a)*k+a*j)).mono D).comp ((kM (r.mono (by rw[u0 i];exact b.trans e))).add (kM (q.mono (by rw[u0 i];exact b.trans e)))) (fun u B=>mem_image_of_mem X B)
   exact intervalIntegral.integral_mono_on i j1 W j5
  have hg:Ioc (X p) (X (1-p))⊆Icc Vo m:=fun w hr=>by have h1:X p∈Icc Vo m:=D (mem_image_of_mem X (by rw[u0 i];exact W4.mpr i));have h2:X (1-p)∈Icc Vo m:=D (mem_image_of_mem X (by rw[u0 i];exact W5.mpr i));exact⟨l2 h1.1 hr.1.le,l2 hr.2 h2.2⟩
  calc
   (1-2*p)*((1-a)*√d+a*√c)^2
   <=∫ u in p..(1-p),g ((1-a)*k+a*j) (X u)*X' u:=Z
   _=∫ w in X p..X (1-p),g ((1-a)*k+a*j) w:=j4
   _=∫ w in Ioc (X p) (X (1-p)),g ((1-a)*k+a*j) w:=i1 h6
   _<=∫ w in Icc Vo m,g ((1-a)*k+a*j) w:=setIntegral_mono_set (n ((1-a)*k+a*j)).integrableOn_Icc (Jt fun _=>s1 _) (Jt fun _ h=>hg h)
 by_contra hlt
 push Not at hlt;set L:=((1-a)*√d+a*√c)^2;set R:=∫ w in Icc Vo m,g ((1-a)*k+a*j) w
 have hi:0< L:=Jk (by
  by_cases h0:a=0
  . rw[h0];simpa using sP hk
  .
   have:0< a*√c:=Qi (Y8 M (Ne.symm h0)) (sP hj)
   have:0<=(1-a)*√d:=Qj (Qf.mpr P) (s1 _)
   linarith)
 let p:O:=min (1/8) ((L-R)/(4*L));have Y:0< p:=Y6 (by norm_num) (Qg (by linarith) (by positivity));have hl:p<1/4:=l4 (Qa _ _) (by norm_num);have ha:=h5 p Y hl;have j8:2*p*L<=(L-R)/2:=(by have h1:p<=(L-R)/(4*L):=Qb _ _;have h2:2*p*L<=2*((L-R)/(4*L))*L:=(by nlinarith);have h3:2*((L-R)/(4*L))*L=(L-R)/2:=(by field_simp[hi.ne'];ring);linarith);linarith
theorem Gt {f:O->O} {Vo c s a:O} (D:Vo<=c) (i:l f (Icc Vo c)) (p:∀ d∈Icc Vo c,0<=f d) (j:ConcaveOn O (Icc Vo c) f) (m:0<∫ d in Icc Vo c,√(max 0 ((f d)^2-(s*d+a)^2))) (x:DA (fun h=>∫ d in Icc Vo c,√(max 0 ((f d)^2-(s*d+h)^2))) 0 a) : ∀ h:O,∫ d in Icc Vo c,√(max 0 ((f d)^2-(s*d+h)^2)) <=∫ d in Icc Vo c,√(max 0 ((f d)^2-(s*d+a)^2)):=by
 intro b;by_contra hgt;push Not at hgt;let A:O->O:=fun h=>∫ d in Icc Vo c,√(max 0 ((f d)^2-(s*d+h)^2));have E:0< A b:=l1 m hgt;have g:√(A a)<√(A b):=sqrt_lt_sqrt m.le hgt
 have k:DA (fun t:O=>A ((1-t)*a+t*b)) (0*(b-a)) 0:=by
  have v:DA (fun t:O=>(1-t)*a+t*b) (b-a) 0:=by have K:DA (fun t:O=>a+(b-a)*t) (0+(b-a)*1) 0:=(hasDerivAt_const 0 a).add ((W7 0).const_mul (b-a));have z:(fun t:O=>(1-t)*a+t*b)=fun t=>a+(b-a)*t:=(by ext t;ring);rw[z];simpa using K
  have q:DA A 0 ((1-0)*a+0*b):=by
   have:(1-(0:O))*a+0*b=a:=by ring
   rw[this];exact x
  exact q.comp 0 v
 rw[zero_mul] at k;have n:Tendsto (fun t:O=>(A ((1-t)*a+t*b)-A a)/t) (𝓝[>] (0:O)) (𝓝 0):=by have G:=k.tendsto_slope_zero_right;simpa[smul_eq_mul,Zj] using G
 have y:∀ t∈Ioo (0:O) 1,2*√(A a)*(√(A b)-√(A a))<=(A ((1-t)*a+t*b)-A a)/t:=by
  intro t r;have J:=Gl D i p j r.1.le r.2.le m E;have u:√(A a)^2=A a:=s2 m.le;have B:((1-t)*√(A a)+t*√(A b))^2 =A a+2*t*√(A a)*(√(A b)-√(A a))+t^2*(√(A b)-√(A a))^2:=by linear_combination u
  have H:A a+2*t*√(A a)*(√(A b)-√(A a))<=A ((1-t)*a+t*b):=by
   have:0<=t^2*(√(A b)-√(A a))^2:=by positivity
   linarith
  rw[Yh r.1];linarith
 have w:2*√(A a)*(√(A b)-√(A a))<=0:=
  ge_of_tendsto n (by
   filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:O)<1)] with t r using y t r)
 have F:0<2*√(A a)*(√(A b)-√(A a)):=Qi (Qi (by norm_num) (sP m)) (sQ g);linarith
lemma Bu {a b:O} (E:a< b) {g g':O->O} (j:∀ t,DA g (g' t) t) (m:Continuous g') (K:g a=0) (J:g b=0) (D:g' a=0) (B:g' b=0) (t:O) : DA (fun x=>if a< x/\x< b then g x else 0) (if a< t/\t< b then g' t else 0) t:=by
 let f:O->O:=fun x=>if a< x/\x< b then g x else 0
 by_cases h1:a< t/\t< b
 . rw[if_pos h1];refine (j t).congr_of_eventuallyEq ?_;filter_upwards [W0 h1.1 h1.2] with x hx using if_pos hx
 .
  rw[if_neg h1]
  by_cases hlt:t< a
  .
   refine (hasDerivAt_const t (0:O)).congr_of_eventuallyEq ?_
   filter_upwards [Qy hlt] with x hx
   exact if_neg (fun h=>Jm.mpr hx.le h.1)
  .
   by_cases hgt:b< t
   .
    refine (hasDerivAt_const t (0:O)).congr_of_eventuallyEq ?_
    filter_upwards [Qz hgt] with x hx
    exact if_neg (fun h=>Jm.mpr hx.le h.2)
   .
    have q:t=a\/t=b:=by
     have P:a<=t:=Jm.mp hlt;have N:t<=b:=Jm.mp hgt
     rcases Jn P with rfl | h1'
     . exact Zf rfl
     .
      rcases Jn N with rfl | h2'
      . exact Zg rfl
      . exact (h1 ⟨h1',h2'⟩).elim
    dsimp[DA];rw[hasDerivAt_iff_tendsto_slope_zero];rw[V4];intro F w
    rcases q with hta | htb
    .
     subst hta;obtain⟨i,n,p⟩:=Metric.continuousAt_iff.mp (m.continuousAt (x:=t)) F w;refine⟨min i (b-t),Y6 n (sQ E),fun h H r=>?_⟩;have k:|h| < min i (b-t):=(by simpa[dist_eq] using r);have M:f t=0:=if_neg (fun s=>V9 t s.1);simp only[smul_eq_mul,dist_eq,Jc];change |h⁻¹*(f (t+h)-f t)| < F;rw[M,Jc]
     by_cases hpos:0< h
     .
      have y:t+h< b:=(by linarith[(lt_min_iff.mp k).2,Q5 hpos]);have v:f (t+h)=g (t+h):=if_pos ⟨by linarith,y⟩;rw[v];obtain⟨c,s,d⟩:=Jo g g' (by linarith:t< t+h) (fun x _=>(Cw (j x).continuousAt)) (fun x _=>j x)
      have G:h⁻¹*g (t+h)=g' c:=by
       rw[K,Jc] at d;have:t+h-t=h:=by ring
       rw[this] at d;rw[d,Zj]
      rw[G];have A:dist c t< i:=(by rw[dist_eq,Q5 (sQ s.1)];linarith[s.2,(lt_min_iff.mp k).1,Q5 hpos]);simpa[dist_eq,D] using p A
     . have v:f (t+h)=0:=if_neg (fun s=>by linarith[s.1]);rw[v];simpa using w
    .
     subst htb;obtain⟨i,n,p⟩:=Metric.continuousAt_iff.mp (m.continuousAt (x:=t)) F w;refine⟨min i (t-a),Y6 n (sQ E),fun h H r=>?_⟩;have k:|h| < min i (t-a):=(by simpa[dist_eq] using r);have L:f t=0:=if_neg (fun s=>V9 t s.2);simp only[smul_eq_mul,dist_eq,Jc];change |h⁻¹*(f (t+h)-f t)| < F;rw[L,Jc]
     by_cases hneg:h<0
     .
      have z:a< t+h:=by
       have:|h|=-h:=Y9 hneg
       linarith[(lt_min_iff.mp k).2]
      have u:f (t+h)=g (t+h):=if_pos ⟨z,by linarith⟩;rw[u];obtain⟨c,s,d⟩:=Jo g g' (by linarith:t+h< t) (fun x _=>(Cw (j x).continuousAt)) (fun x _=>j x)
      have G:h⁻¹*g (t+h)=g' c:=by
       rw[J,Va] at d;have:t-(t+h)=-h:=by ring
       rw[this,neg_div_neg_eq] at d;rw[d,Zj]
      rw[G];have A:dist c t< i:=(by rw[dist_eq,Y9 (sub_neg.mpr s.2)];have:|h|=-h:=Y9 hneg;linarith[s.1,(lt_min_iff.mp k).1]);simpa[dist_eq,B] using p A
     . have u:f (t+h)=0:=if_neg (fun s=>by linarith[s.2]);rw[u];simpa using w
def Dt (a b t:O):O:=if a< t/\t< b then ((t-a)*(b-t))^4 else 0
def Ff (a b t:O):O:=if a< t/\t< b then 4*((t-a)*(b-t))^3*(a+b-2*t) else 0
def Fg (a b t:O):O:=if a< t/\t< b then 12*((t-a)*(b-t))^2*(a+b-2*t)^2-8*((t-a)*(b-t))^3 else 0
def By (a b t:O):O:=if a< t/\t< b then 24*((t-a)*(b-t))*(a+b-2*t)^3-72*((t-a)*(b-t))^2*(a+b-2*t) else 0
lemma Bn {a b:O} (d:a< b) (t:O) : DA (Dt a b) (Ff a b t) t:=by
 refine Bu d (g:=fun x=>((x-a)*(b-x))^4) (g':=fun x=>4*((x-a)*(b-x))^3*(a+b-2*x)) (fun x=>?_) (by fun_prop) (by ring) (by ring) (by ring) (by ring) t
 have f:DA (fun x=>(x-a)*(b-x)) (a+b-2*x) x:=by
  have k:DA (fun x=>x-a) 1 x:=(W7 x).sub_const a
  have j:DA (fun x=>b-x) (-1) x:=by
   have:=(W7 x).const_sub b
   simpa using this
  have i:=k.mul j;have c:1*(b-x)+(x-a)*(-1)=a+b-2*x:=(by ring);rwa[c] at i
 have h:=f.pow 4;have c:(4:ℕ)*((x-a)*(b-x))^(4-1)*(a+b-2*x) =4*((x-a)*(b-x))^3*(a+b-2*x):=(by norm_num);rwa[c] at h
lemma Bo {a b:O} (h:a< b) (t:O) : DA (Ff a b) (Fg a b t) t:=by
 refine Bu h (g:=fun x=>4*((x-a)*(b-x))^3*(a+b-2*x)) (g':=fun x=>12*((x-a)*(b-x))^2*(a+b-2*x)^2-8*((x-a)*(b-x))^3) (fun x=>?_) (by fun_prop) (by ring) (by ring) (by ring) (by ring) t
 have j:DA (fun x=>(x-a)*(b-x)) (a+b-2*x) x:=(by have i:=((W7 x).sub_const a).mul ((W7 x).const_sub b);have c:1*(b-x)+(x-a)*(-1)=a+b-2*x:=(by ring);exact c▸i);have f:DA (fun x=>a+b-2*x) (-2) x:=(by have i:=((W7 x).const_mul 2).const_sub (a+b);have c:-(2*(1:O))=-2:=(by ring);exact c▸i);have d:=((j.pow 3).const_mul 4).mul f;have c:4*((3:ℕ)*((x-a)*(b-x))^(3-1)*(a+b-2*x))*(a+b-2*x) + 4*((x-a)*(b-x))^3*(-2) =12*((x-a)*(b-x))^2*(a+b-2*x)^2-8*((x-a)*(b-x))^3:=(by norm_num;ring);exact c▸d
lemma Bp {a b:O} (h:a< b) (t:O) : DA (Fg a b) (By a b t) t:=by
 refine Bu h (g:=fun x=>12*((x-a)*(b-x))^2*(a+b-2*x)^2-8*((x-a)*(b-x))^3) (g':=fun x=>24*((x-a)*(b-x))*(a+b-2*x)^3-72*((x-a)*(b-x))^2*(a+b-2*x)) (fun x=>?_) (by fun_prop) (by ring) (by ring) (by ring) (by ring) t
 have i:DA (fun x=>(x-a)*(b-x)) (a+b-2*x) x:=(by have d:=((W7 x).sub_const a).mul ((W7 x).const_sub b);have c:1*(b-x)+(x-a)*(-1)=a+b-2*x:=(by ring);exact c▸d);have f:DA (fun x=>a+b-2*x) (-2) x:=(by have d:=((W7 x).const_mul 2).const_sub (a+b);have c:-(2*(1:O))=-2:=(by ring);exact c▸d);have d:=(((i.pow 2).const_mul 12).mul (f.pow 2)).sub ((i.pow 3).const_mul 8);have c:12*((2:ℕ)*((x-a)*(b-x))^(2-1)*(a+b-2*x))*(a+b-2*x)^2 + 12*((x-a)*(b-x))^2*((2:ℕ)*(a+b-2*x)^(2-1)*(-2)) - 8*((3:ℕ)*((x-a)*(b-x))^(3-1)*(a+b-2*x)) =24*((x-a)*(b-x))*(a+b-2*x)^3-72*((x-a)*(b-x))^2*(a+b-2*x):=(by norm_num;ring);exact c▸d
lemma Bq {a b:O} (u:a< b):Continuous (By a b):=by
 rw[Yi];intro t
 let g:O->O:=fun x =>
  24*((x-a)*(b-x))*(a+b-2*x)^3-72*((x-a)*(b-x))^2*(a+b-2*x)
 have c:Continuous g:=by fun_prop
 by_cases h1:a< t/\t< b
 .
  exact (c.continuousAt (x:=t)).congr (by
   filter_upwards [W0 h1.1 h1.2] with x d using (if_pos d).symm)
 .
  by_cases hlt:t< a
  .
   exact continuousAt_const.congr (by
    filter_upwards [Qy hlt] with x d
    exact (if_neg (fun n=>Jm.mpr d.le n.1)).symm)
  .
   by_cases hgt:b< t
   .
    exact continuousAt_const.congr (by
     filter_upwards [Qz hgt] with x d
     exact (if_neg (fun n=>Jm.mpr d.le n.2)).symm)
   .
    have i:g t=0:=by
     have q:a<=t:=Jm.mp hlt;have p:t<=b:=Jm.mp hgt
     rcases Jn q with rfl | h1'
     . dsimp[g];ring
     .
      rcases Jn p with rfl | h2'
      . dsimp[g];ring
      . exact (h1 ⟨h1',h2'⟩).elim
    rw[Metric.continuousAt_iff];intro r f;obtain⟨s,h,m⟩:=Metric.continuousAt_iff.mp (c.continuousAt (x:=t)) r f;refine⟨s,h,fun x d=>?_⟩;have k:By a b t=0:=if_neg h1;rw[k,dist_eq,Jc]
    by_cases hxI:a< x/\x< b
    . have j:By a b x=g x:=if_pos hxI;rw[j];simpa[dist_eq,i] using m d
    . simp[By,hxI,f]
structure Vi (δ:O) where
 h0:O->O
 h1:O->O
 h2:O->O
 h3:O->O
 der0:∀ t,DA h0 (h1 t) t
 der1:∀ t,DA h1 (h2 t) t
 der2:∀ t,DA h2 (h3 t) t
 cont3:Continuous h3
 supp0:∀ t,t<=1-2*δ\/1-δ<=t->h0 t=0
 supp1:∀ t,t<=1-2*δ\/1-δ<=t->h1 t=0
 supp2:∀ t,t<=1-2*δ\/1-δ<=t->h2 t=0
 supp3:∀ t,t<=1-2*δ\/1-δ<=t->h3 t=0
lemma Vi.cont0 {a:O} (P:Vi a):Continuous P.h0:=Yi.mpr fun t=>(P.der0 t).continuousAt
lemma Vi.cont1 {a:O} (P:Vi a):Continuous P.h1:=Yi.mpr fun t=>(P.der1 t).continuousAt
lemma Vi.cont2 {a:O} (P:Vi a):Continuous P.h2:=Yi.mpr fun t=>(P.der2 t).continuousAt
def P0 (δ:O):Vi δ where
 h0:=fun _=>0
 h1:=fun _=>0
 h2:=fun _=>0
 h3:=fun _=>0
 der0:=fun t=>hasDerivAt_const t 0
 der1:=fun t=>hasDerivAt_const t 0
 der2:=fun t=>hasDerivAt_const t 0
 cont3:=cK
 supp0:=fun _ _=>rfl
 supp1:=fun _ _=>rfl
 supp2:=fun _ _=>rfl
 supp3:=fun _ _=>rfl
def Vi.neg {b:O} (P:Vi b):Vi b where
 h0:=fun t=>-P.h0 t
 h1:=fun t=>-P.h1 t
 h2:=fun t=>-P.h2 t
 h3:=fun t=>-P.h3 t
 der0:=fun t=>(P.der0 t).neg
 der1:=fun t=>(P.der1 t).neg
 der2:=fun t=>(P.der2 t).neg
 cont3:=P.cont3.neg
 supp0:=fun t a=>by simp[P.supp0 t a]
 supp1:=fun t a=>by simp[P.supp1 t a]
 supp2:=fun t a=>by simp[P.supp2 t a]
 supp3:=fun t a=>by simp[P.supp3 t a]
def Vi.Bounded {b:O} (P:Vi b) (a:O):Prop:=∀ t,|P.h0 t|<=a/\|P.h1 t|<=a/\|P.h2 t|<=a/\|P.h3 t|<=a
def Vi.Dist {c:O} (b a:Vi c) (d:O):Prop:=∀ t,|b.h0 t-a.h0 t|<=d/\|b.h1 t-a.h1 t|<=d /\
    |b.h2 t-a.h2 t|<=d/\|b.h3 t-a.h3 t|<=d
lemma Vi.bounded_zero (c:O) {b:O} (a:0<=b):(P0 c).Bounded b:=fun _=>⟨by simp[P0,a],by simp[P0,a],by simp[P0,a],by simp[P0,a]⟩
lemma Vi.bounded_neg {b:O} {P:Vi b} {a:O} (c:P.Bounded a) : P.neg.Bounded a:=fun t=>by have h:=c t;exact⟨by simpa[Vi.neg] using h.1,by simpa[Vi.neg] using h.2.1,by simpa[Vi.neg] using h.2.2.1,by simpa[Vi.neg] using h.2.2.2⟩
def Vi.family {k:O} (n:0< k) (f a:O):Vi k:=
 let d:=1-2*k;let m:=1-3*k/2;let c:=1-k;have h1:d< m:=(by dsimp[d,m];linarith);have h2:m< c:=by dsimp[m,c];linarith
 {
  h0:=fun t=>f*(cos a*Dt d m t+sin a*Dt m c t)
  h1:=fun t=>f*(cos a*Ff d m t+sin a*Ff m c t)
  h2:=fun t=>f*(cos a*Fg d m t+sin a*Fg m c t)
  h3:=fun t=>f*(cos a*By d m t+sin a*By m c t)
  der0:=fun t=>(((Bn h1 t).const_mul (cos a)).add ((Bn h2 t).const_mul (sin a))).const_mul f
  der1:=fun t=>(((Bo h1 t).const_mul (cos a)).add ((Bo h2 t).const_mul (sin a))).const_mul f
  der2:=fun t=>(((Bp h1 t).const_mul (cos a)).add ((Bp h2 t).const_mul (sin a))).const_mul f
  cont3:=kU ((kU (Bq h1)).add (kU (Bq h2)))
  supp0:=fun t b=>by have j:¬ (d< t/\t< m):=fun g=>b.elim (fun h=>by linarith) (fun h=>by linarith);have i:¬ (m< t/\t< c):=fun g=>b.elim (fun h=>by linarith) (fun h=>by linarith);simp[Dt,j,i]
  supp1:=fun t b=>by have j:¬ (d< t/\t< m):=fun g=>b.elim (fun h=>by linarith) (fun h=>by linarith);have i:¬ (m< t/\t< c):=fun g=>b.elim (fun h=>by linarith) (fun h=>by linarith);simp[Ff,j,i]
  supp2:=fun t b=>by have j:¬ (d< t/\t< m):=fun g=>b.elim (fun h=>by linarith) (fun h=>by linarith);have i:¬ (m< t/\t< c):=fun g=>b.elim (fun h=>by linarith) (fun h=>by linarith);simp[Fg,j,i]
  supp3:=fun t b=>by have j:¬ (d< t/\t< m):=fun g=>b.elim (fun h=>by linarith) (fun h=>by linarith);have i:¬ (m< t/\t< c):=fun g=>b.elim (fun h=>by linarith) (fun h=>by linarith);simp[By,j,i] }
lemma Vi.family_bounds {δ:O} (X:0<δ) : ∃ B:O,0< B /\(∀ k H,(Vi.family X k H).Bounded (|k| *B)) /\(∀ k b a,(Vi.family X k b).Dist (Vi.family X k a) (|k| *|b-a| *B)):=by
 let G:=1-2*δ;let m:=1-3*δ/2;let F:=1-δ;have h1:G< m:=(by dsimp[G,m];linarith);have h2:m< F:=by dsimp[m,F];linarith
 have w:∀ (f:O->O),Continuous f->(∀ t,t<=G\/F<=t->f t=0) ->∃ M:O,0<=M/\∀ t,|f t|<=M:=by
  intro f ha h9;obtain⟨M,hM⟩:=(Ec Q2) (ha.continuousOn (s:=Icc G F));refine⟨max M 0,Qd _ _,fun t=>?_⟩
  by_cases ht:t∈Icc G F
  . exact l2 (by simpa[n2] using hM t ht) (Qc _ _)
  . have h0:t<=G\/F<=t:=(by by_contra h;push Not at h;exact ht ⟨h.1.le,Yz h.2⟩);simp[h9 t h0]
 have r:∀ (g:O->O),(∀ t,¬(G< t/\t< m)->g t=0)->∀ t,t<=G\/F<=t->g t=0:=fun g hg t ht=>hg t fun hc=>ht.elim (fun h=>by linarith) (fun h=>by linarith);have q:∀ (g:O->O),(∀ t,¬(m< t/\t< F)->g t=0)->∀ t,t<=G\/F<=t->g t=0:=fun g hg t ht=>hg t fun hc=>ht.elim (fun h=>by linarith) (fun h=>by linarith);obtain⟨y,_,K⟩:=w (Dt G m) (Yi.mpr fun t=>(Bn h1 t).continuousAt) (r _ fun _ h=>if_neg h);obtain⟨x,_,J⟩:=w (Dt m F) (Yi.mpr fun t=>(Bn h2 t).continuousAt) (q _ fun _ h=>if_neg h);obtain⟨p,_,W⟩:=w (Ff G m) (Yi.mpr fun t=>(Bo h1 t).continuousAt) (r _ fun _ h=>if_neg h);obtain⟨n,_,U⟩:=w (Ff m F) (Yi.mpr fun t=>(Bo h2 t).continuousAt) (q _ fun _ h=>if_neg h);obtain⟨j,_,T⟩:=w (Fg G m) (Yi.mpr fun t=>(Bp h1 t).continuousAt) (r _ fun _ h=>if_neg h);obtain⟨i,_,S⟩:=w (Fg m F) (Yi.mpr fun t=>(Bp h2 t).continuousAt) (q _ fun _ h=>if_neg h);obtain⟨d,_,R⟩:=w (By G m) (Bq h1) (r _ fun _ h=>if_neg h);obtain⟨c,_,Q⟩:=w (By m F) (Bq h2) (q _ fun _ h=>if_neg h);let B:O:=max (y+x) (max (p+n) (max (j+i) (d+c)))+1
 have P:0< B:=by
  have:0<=y+x:=Z6 (l2 (o _) (K 0)) (l2 (o _) (J 0))
  linarith[Qc (y+x) (max (p+n) (max (j+i) (d+c)))]
 have E:∀ b a:O,|cos b-cos a|<=|b-a|:=fun b a=>(by simpa[dist_eq] using Real.lipschitzWith_cos.dist_le_mul b a);have D:∀ b a:O,|sin b-sin a|<=|b-a|:=fun b a=>by simpa[dist_eq] using Real.lipschitzWith_sin.dist_le_mul b a
 have v:∀ (k H A z N L:O),|A|<=N->|z|<=L->N+L<=B ->
   |k*(cos H*A+sin H*z)|<=|k| *B:=by
  intro k H A z N L Z Y h3;rw[a3];refine d3 ?_ (o k)
  calc
   |cos H*A+sin H*z|
   <=|cos H| *|A|+|sin H| *|z|:=(a4 _ _).trans (by rw[a3,a3])
   _<=1*N+1*L:=Q8 (Q9 (Ww H) Z (o _) Wy) (Q9 (Wx H) Y (o _) Wy)
   _<=B:=by linarith
 have u:∀ (k b a A z N L:O),|A|<=N->|z|<=L->N+L<=B ->
   |k*(cos b*A+sin b*z)-k*(cos a*A+sin a*z)| <=
    |k| *|b-a| *B:=by
  intro k b a A z N L Z Y h3;have h4:k*(cos b*A+sin b*z)-k*(cos a*A+sin a*z) =k*((cos b-cos a)*A+(sin b-sin a)*z):=(by ring);rw[h4,a3,mul_assoc];refine d3 ?_ (o k)
  calc
   |(cos b-cos a)*A+(sin b-sin a)*z|
   <=|cos b-cos a| *|A|+|sin b-sin a| *|z| :=(a4 _ _).trans (by rw[a3,a3])
   _<=|b-a| *N+|b-a| *L:=Q8 (Q9 (E b a) Z (o _) (o _)) (Q9 (D b a) Y (o _) (o _))
   _=|b-a| *(N+L):=by ring
   _<=|b-a| *B:=d3 h3 (o _)
 have h8:y+x<=B:=(by dsimp[B];linarith[Qc (y+x) (max (p+n) (max (j+i) (d+c)))]);have h7:p+n<=B:=(by dsimp[B];linarith[Qc (p+n) (max (j+i) (d+c)),Qd (y+x) (max (p+n) (max (j+i) (d+c)))]);have h6:j+i<=B:=(by dsimp[B];linarith[Qc (j+i) (d+c),Qd (p+n) (max (j+i) (d+c)),Qd (y+x) (max (p+n) (max (j+i) (d+c)))]);have h5:d+c<=B:=(by dsimp[B];linarith[Qd (j+i) (d+c),Qd (p+n) (max (j+i) (d+c)),Qd (y+x) (max (p+n) (max (j+i) (d+c)))]);refine⟨B,P,fun k H t=>?_,fun k b a t=>?_⟩
 . exact⟨v _ _ _ _ _ _ (K t) (J t) h8,v _ _ _ _ _ _ (W t) (U t) h7,v _ _ _ _ _ _ (T t) (S t) h6,v _ _ _ _ _ _ (R t) (Q t) h5⟩
 . exact⟨u _ _ _ _ _ _ _ (K t) (J t) h8,u _ _ _ _ _ _ _ (W t) (U t) h7,u _ _ _ _ _ _ _ (T t) (S t) h6,u _ _ _ _ _ _ _ (R t) (Q t) h5⟩
lemma Vi.family_add_pi {d:O} (a:0< d) (c b:O) : (Vi.family a c (b+π)).h0=(Vi.family a c b).neg.h0 /\(Vi.family a c (b+π)).h1=(Vi.family a c b).neg.h1 /\(Vi.family a c (b+π)).h2=(Vi.family a c b).neg.h2 /\(Vi.family a c (b+π)).h3=(Vi.family a c b).neg.h3:=by refine⟨?_,?_,?_,?_⟩ <;> (ext t;simp[Vi.family,Vi.neg,Real.cos_add_pi,Real.sin_add_pi];ring)
lemma Vi.family_ne_zero {a:O} (g:0< a) {p:O} (d:p≠0) (f:O) : ∃ c∈Ioo (1-2*a) (1-a),(Vi.family g p f).h0 c≠0:=by
 by_cases hc:cos f≠0
 .
  refine⟨1-7*a/4,⟨by linarith,by linarith⟩,?_⟩
  have n:1-2*a<1-7*a/4/\1-7*a/4<1-3*a/2:=⟨by linarith,by linarith⟩;have m:¬ (1-3*a/2<1-7*a/4/\1-7*a/4<1-a):=fun h=>(by linarith[h.1]);simp only[Vi.family,Dt,if_pos n,if_neg m,J9,J7];have b:0<((1-7*a/4-(1-2*a))*(1-3*a/2-(1-7*a/4)))^4:=(by have k:1-7*a/4-(1-2*a)=a/4:=(by ring);have j:1-3*a/2-(1-7*a/4)=a/4:=(by ring);rw[k,j];positivity);exact J0 d (J0 hc b.ne')
 . push Not at hc;have q:sin f≠0:=(by intro i;have:=Wt f;rw[i,hc] at this;norm_num at this);refine⟨1-5*a/4,⟨by linarith,by linarith⟩,?_⟩;have n:¬ (1-2*a<1-5*a/4/\1-5*a/4<1-3*a/2):=fun h=>(by linarith[h.2]);have m:1-3*a/2<1-5*a/4/\1-5*a/4<1-a:=⟨by linarith,by linarith⟩;simp only[Vi.family,Dt,if_neg n,if_pos m,J9,J8];have b:0<((1-5*a/4-(1-3*a/2))*(1-a-(1-5*a/4)))^4:=(by have k:1-5*a/4-(1-3*a/2)=a/4:=(by ring);have j:1-a-(1-5*a/4)=a/4:=(by ring);rw[k,j];positivity);exact J0 d (J0 q b.ne')
def xo (s:O):O:=1/√(1+s^2)
def Vr (s:O):O:=-s/((1+s^2)*√(1+s^2))
def Am (s:O):O:=(2*s^2-1)/((1+s^2)^2*√(1+s^2))
lemma Ke (s:O):DA xo (Vr s) s:=by have a:0<1+s^2:=(by positivity);have g:DA (fun t:O=>1+t^2) (2*s) s:=(by have h:=(hasDerivAt_pow 2 s).const_add (1:O);have b:(2:ℕ)*s^(2-1)=2*s:=(by norm_num);rwa[b] at h);have f:=g.sqrt a.ne';have d:DA (fun t:O=>1/√(1+t^2)) ((0*√(1+s^2)-1*(2*s/(2*√(1+s^2))))/√(1+s^2)^2) s:=(hasDerivAt_const s (1:O)).div f (Z0 (sP a));have b:(0*√(1+s^2)-1*(2*s/(2*√(1+s^2))))/√(1+s^2)^2=Vr s:=(by dsimp[Vr];rw[s2 a.le];have c:√(1+s^2)≠0:=Z0 (sP a);field_simp[c,a.ne'];ring);rwa[b] at d
lemma Ku (s:O):DA Vr (Am s) s:=by have b:0<1+s^2:=(by positivity);have a:0<√(1+s^2):=sP b;have n:DA (fun t:O=>1+t^2) (2*s) s:=(by have h:=(hasDerivAt_pow 2 s).const_add (1:O);have g:(2:ℕ)*s^(2-1)=2*s:=(by norm_num);rwa[g] at h);have r:=n.sqrt b.ne';have m:DA (fun t:O=>(1+t^2)*√(1+t^2)) (2*s*√(1+s^2)+(1+s^2)*(2*s/(2*√(1+s^2)))) s:=n.mul r;have j:DA (fun t:O=>-t) (-1) s:=(W7 s).neg;have p:DA (fun t:O=>-t/((1+t^2)*√(1+t^2))) ((-1*((1+s^2)*√(1+s^2))-(-s)*(2*s*√(1+s^2) + (1+s^2)*(2*s/(2*√(1+s^2)))))/((1+s^2)*√(1+s^2))^2) s:=j.div m (Z0 (Qi b a));have f:(-1*((1+s^2)*√(1+s^2))-(-s)*(2*s*√(1+s^2) + (1+s^2)*(2*s/(2*√(1+s^2)))))/((1+s^2)*√(1+s^2))^2=Am s:=(by dsimp[Am];have i:√(1+s^2)^2=1+s^2:=s2 b.le;have k:√(1+s^2)≠0:=a.ne';have c:-1*((1+s^2)*√(1+s^2))-(-s)*(2*s*√(1+s^2) + (1+s^2)*(2*s/(2*√(1+s^2))))=(2*s^2-1)*(1+s^2)/√(1+s^2):=(by have q:-1*((1+s^2)*√(1+s^2))-(-s)*(2*s*√(1+s^2) + (1+s^2)*(2*s/(2*√(1+s^2)))) =((s^2-1)*√(1+s^2)^2+s^2*(1+s^2))/√(1+s^2):=(by field_simp[k];ring);rw[q,i];ring);have d:((1+s^2)*√(1+s^2))^2=(1+s^2)^3:=(by rw[mul_pow,i];ring);rw[c,d];field_simp[k,b.ne']);rwa[f] at p
lemma Ks {s:O} (m:1/2<=s) (k:s<=1) : 7/10<=xo s/\xo s<=9/10/\-2/5<=Vr s/\Vr s<=-1/3:=by
 have j:5/4<=1+s^2:=(by nlinarith);have i:1+s^2<=2:=(by nlinarith);have b:0<1+s^2:=(by linarith);have f:√(5/4:O)<=√(1+s^2):=s3 j;have d:√(1+s^2)<=√2:=s3 i;have a:0<√(1+s^2):=sP b
 have p:(7/10:O)*√2<=1:=by
  have:((7/10:O)*√2)^2<=1^2:=by rw[mul_pow,s2 (by norm_num)];norm_num
  nlinarith[s1 2]
 have n:1<=(9/10:O)*√(5/4:O):=by
  have:(1:O)^2<=((9/10:O)*√(5/4:O))^2:=by rw[mul_pow,s2 (by norm_num)];norm_num
  nlinarith[s1 (5/4:O)]
 refine⟨?_,?_,?_,?_⟩
 . dsimp[xo];rw[Yh a];nlinarith
 . dsimp[xo];rw[J3 a];nlinarith
 .
  dsimp[Vr];rw[Yh (Qi b a)]
  have c:25*s^2<=4*(1+s^2)^3:=by
   have:4*(1+s^2)^3-25*s^2 =(2*s^2-1)^2*(s^2+4)+2*s^2:=by ring
   nlinarith[q0 (2*s^2-1),q0 s]
  have g:s^2<=((2/5:O)*((1+s^2)*√(1+s^2)))^2:=(by rw[mul_pow,mul_pow,s2 b.le];linarith);have h:s<=(2/5:O)*((1+s^2)*√(1+s^2)):=(by nlinarith[Qi b a]);linarith
 .
  dsimp[Vr];rw[J3 (Qi b a)]
  have c:(1+s^2)^3<=9*s^2:=by
   have:9*s^2-(1+s^2)^3 =(1-s^2)*(s^4+4*s^2-1)+s^2:=by ring
   have r:0<=1-s^2:=(by nlinarith);have q:0<=s^4+4*s^2-1:=(by nlinarith[q0 s]);nlinarith
  have g:((1+s^2)*√(1+s^2))^2<=(3*s)^2:=(by rw[mul_pow,s2 b.le];linarith);have h:(1+s^2)*√(1+s^2)<=3*s:=(by nlinarith[Qi b a]);linarith
lemma Vy {a b d:O} (F:a< b) (h:d∈Icc a b) {Φ Φs:O->O->O} (w:l (fun p:O × O=>Φ p.1 p.2) (Icc a b×ˢIcc a b)) (q:l (fun p:O × O=>Φs p.1 p.2) (Icc a b×ˢIcc a b)) (D:∀ s∈Icc a b,∀ g∈Icc a b,DA (fun t=>Φ t g) (Φs s g) s) : DW (fun s=>∫ g in s..b,Φ s g) (-Φ d d+∫ g in d..b,Φs d g) (Icc a b) d:=by
 dsimp[DW];rw[hasDerivWithinAt_iff_tendsto_slope];rw[V4];intro z hb;have H:IsCompact (Icc a b×ˢIcc a b):=Q2.prod Q2;have P:=H.uniformContinuousOn_of_continuous w;have N:=H.uniformContinuousOn_of_continuous q;rw[Jv] at P N;obtain⟨y,J,h0⟩:=P (z/3) (by linarith);have h9:0< b-a:=sQ F;obtain⟨x,B,Z⟩:=N (z/(3*(b-a))) (by positivity);refine⟨min y x,Y6 J B,fun s hs T=>?_⟩;have m:s∈Icc a b:=hs.1;have S:s≠d:=hs.2;have Y:|s-d| < min y x:=(by simpa[dist_eq] using T);have Q:|s-d| < y:=l3 Y (Qa _ _);have X:|s-d| < x:=l3 Y (Qb _ _)
 have k:∀ t∈Icc a b,∀ u v,u∈Icc a b->v∈Icc a b ->IntervalIntegrable (fun g=>Φ t g) volume u v:=fun t E u v hu hv=>by
  refine (w.comp (kP kI) fun g j=>?_).intervalIntegrable
  refine⟨E,?_⟩
  rcases le_total u v with hle | hle
  . rw[u0 hle] at j;exact⟨l2 hu.1 j.1,l2 j.2 hv.2⟩
  . rw[Zi hle] at j;exact⟨l2 hv.1 j.1,l2 j.2 hu.2⟩
 have ha:(∫ g in d..s,Φ s g)+∫ g in s..b,Φ s g=∫ g in d..b,Φ s g:=i7 (k s m d s h m) (k s m s b m (W5.mpr F.le))
 have K:(s-d)⁻¹*((∫ g in s..b,Φ s g) - ∫ g in d..b,Φ d g) - (-Φ d d+∫ g in d..b,Φs d g) =-((s-d)⁻¹*∫ g in d..s,(Φ s g-Φ d d)) + ∫ g in d..b,((s-d)⁻¹*(Φ s g-Φ d g)-Φs d g):=by
  have h1:∫ g in s..b,Φ s g=(∫ g in d..b,Φ s g) - ∫ g in d..s,Φ s g:=(by linarith);have h2:∫ g in d..s,(Φ s g-Φ d d)=(∫ g in d..s,Φ s g)-(s-d)*Φ d d:=by rw[i5 (k s m d s h m) j1,intervalIntegral.integral_const,smul_eq_mul]
  have L:IntervalIntegrable (fun g=>Φs d g) volume d b:=by
   refine (q.comp (kP kI) fun g j=>?_).intervalIntegrable
   rw[u0 h.2] at j;exact⟨h,⟨l2 h.1 j.1,j.2⟩⟩
  have h3:∫ g in d..b,((s-d)⁻¹*(Φ s g-Φ d g)-Φs d g) =(s-d)⁻¹*((∫ g in d..b,Φ s g) - ∫ g in d..b,Φ d g) - ∫ g in d..b,Φs d g:=(by rw[i5 (((k s m d b h (W5.mpr F.le)).sub (k d h d b h (W5.mpr F.le))).const_mul _) L,i3,i5 (k s m d b h (W5.mpr F.le)) (k d h d b h (W5.mpr F.le))]);rw[h1,h2,h3];field_simp[sub_ne_zero.mpr S];ring
 rw[slope_def_module,dist_eq,smul_eq_mul,K]
 have h5:|(s-d)⁻¹*∫ g in d..s,(Φ s g-Φ d d)|<=z/3:=by
  rw[a3,abs_inv]
  have M:|∫ g in d..s,(Φ s g-Φ d d)|<=(z/3)*|s-d|:=by
   have A:∀ g∈uIcc d s,|Φ s g-Φ d d|<=z/3:=by
    intro g j
    have n:g∈Icc a b:=by
     rcases le_total d s with hle | hle
     . rw[u0 hle] at j;exact⟨l2 h.1 j.1,l2 j.2 m.2⟩
     . rw[Zi hle] at j;exact⟨l2 m.1 j.1,l2 j.2 h.2⟩
    have W:|g-d|<=|s-d|:=by
     rcases le_total d s with hle | hle
     . rw[u0 hle] at j;rw[Q6 (by linarith[j.1]),Q6 (by linarith)];linarith[j.2]
     . rw[Zi hle] at j;rw[Yv (by linarith[j.2]),Yv (by linarith)];linarith[j.1]
    have r:dist (s,g) (d,d)< y:=(by rw[Jy,Z9];exact⟨by simpa[dist_eq] using Q,l4 (by simpa[dist_eq] using W) Q⟩);exact Yz (by simpa[dist_eq] using h0 (s,g) ⟨m,n⟩ (d,d) ⟨h,h⟩ r)
   simpa[n2] using i4 (f:=fun g=>Φ s g-Φ d d) (C:=z/3) (fun g j=>by simpa[n2] using A g (uIoc_subset_uIcc j))
  calc
   |s-d|⁻¹*|∫ g in d..s,(Φ s g-Φ d d)|
   <=|s-d|⁻¹*((z/3)*|s-d|):=d3 M (by positivity)
   _=z/3:=by field_simp[abs_ne_zero.mpr (sub_ne_zero.mpr S)]
 have h4:|∫ g in d..b,((s-d)⁻¹*(Φ s g-Φ d g)-Φs d g)|<=z/3:=by
  have h6:∀ g∈uIoc d b,‖(s-d)⁻¹*(Φ s g-Φ d g)-Φs d g‖<=z/(3*(b-a)):=by
   intro g j;rw[n2];rw[Q4 h.2] at j;have n:g∈Icc a b:=⟨l2 h.1 j.1.le,j.2⟩
   obtain⟨c,i,U⟩:∃ c∈uIcc d s,(s-d)⁻¹*(Φ s g-Φ d g)=Φs c g:=by
    rcases lt_or_gt_of_ne S with hlt | hgt
    . obtain⟨c,hc,R⟩:=Jo (fun t=>Φ t g) (fun t=>Φs t g) hlt (fun t E=>(Cw (D t ⟨l2 m.1 E.1,l2 E.2 h.2⟩ g n).continuousAt)) (fun t E=>D t ⟨l2 m.1 E.1.le,l2 E.2.le h.2⟩ g n);refine⟨c,by rw[Zi hlt.le];exact e hc,?_⟩;rw[R,Zj,← neg_sub s d,← neg_sub (Φ s g) (Φ d g),inv_neg,neg_mul_neg]
    . obtain⟨c,hc,R⟩:=Jo (fun t=>Φ t g) (fun t=>Φs t g) hgt (fun t E=>(Cw (D t ⟨l2 h.1 E.1,l2 E.2 m.2⟩ g n).continuousAt)) (fun t E=>D t ⟨l2 h.1 E.1.le,l2 E.2.le m.2⟩ g n);refine⟨c,by rw[u0 hgt.le];exact e hc,?_⟩;rw[R,Zj]
   have h8:c∈Icc a b:=by
    rcases le_total d s with hle | hle
    . rw[u0 hle] at i;exact⟨l2 h.1 i.1,l2 i.2 m.2⟩
    . rw[Zi hle] at i;exact⟨l2 m.1 i.1,l2 i.2 h.2⟩
   have h7:|c-d|<=|s-d|:=by
    rcases le_total d s with hle | hle
    . rw[u0 hle] at i;rw[Q6 (by linarith[i.1]),Q6 (by linarith)];linarith[i.2]
    . rw[Zi hle] at i;rw[Yv (by linarith[i.2]),Yv (by linarith)];linarith[i.1]
   have r:dist (c,g) (d,g)< x:=(by rw[Jy,Z9];exact⟨l4 (by simpa[dist_eq] using h7) X,by simpa using B⟩);rw[U];exact Yz (by simpa[dist_eq] using Z (c,g) ⟨h8,n⟩ (d,g) ⟨h,n⟩ r)
  have G:=i4 (C:=z/(3*(b-a))) h6;simp only[n2,Q6 (Qf.mpr h.2)] at G
  calc
   |∫ g in d..b,((s-d)⁻¹*(Φ s g-Φ d g)-Φs d g)|
   <=z/(3*(b-a))*(b-d):=G
   _<=z/(3*(b-a))*(b-a):=d3 (by linarith[h.1]) (by positivity)
   _=z/3:=by field_simp[h9.ne']
 calc
  |-( (s-d)⁻¹*∫ g in d..s,(Φ s g-Φ d d)) + ∫ g in d..b,((s-d)⁻¹*(Φ s g-Φ d g)-Φs d g)|
  <=|(s-d)⁻¹*∫ g in d..s,(Φ s g-Φ d d)| +
     |∫ g in d..b,((s-d)⁻¹*(Φ s g-Φ d g)-Φs d g)|:=by
    simpa[Qo] using a4 (-((s-d)⁻¹*∫ g in d..s,(Φ s g-Φ d d))) (∫ g in d..b,((s-d)⁻¹*(Φ s g-Φ d g)-Φs d g))
  _<=z/3+z/3:=Q8 h5 h4
  _< z:=by linarith
lemma Vw {a b s₀ δ:O} (x:a<=b) (E:0<δ) {w:O->O} {F Fs:O->O->O} {M:O} (f:∀ u∈Ioo a b,0<=w u) (m:IntervalIntegrable w volume a b) (d:∀ s∈Ioo (s₀-δ) (s₀+δ),l (F s) (Icc a b)) (i:l (Fs s₀) (Icc a b)) (q:∀ s∈Ioo (s₀-δ) (s₀+δ),∀ u∈Ioo a b,|Fs s u|<=M) (A:∀ s∈Ioo (s₀-δ) (s₀+δ),∀ u∈Ioo a b,DA (fun t=>F t u) (Fs s u) s) : DA (fun s=>∫ u in a..b,F s u*w u) (∫ u in a..b,Fs s₀ u*w u) s₀:=by
 have D:Ioo (s₀-δ) (s₀+δ)∈𝓝 s₀:=W0 (by linarith) (by linarith);have g:s₀∈Ioo (s₀-δ) (s₀+δ):=⟨by linarith,by linarith⟩;have c:Integrable w (volume.restrict (Ioo a b)):=(j0 x).mp m;have z:∀ s,∫ u in a..b,F s u*w u=∫ u in Ioo a b,F s u*w u:=fun s=>(by rw[i1 x,ia]);have v:∫ u in a..b,Fs s₀ u*w u=∫ u in Ioo a b,Fs s₀ u*w u:=(by rw[i1 x,ia]);simp_rw[z];rw[v]
 have k:∀ᶠ s in 𝓝 s₀,AEStronglyMeasurable (fun u=>F s u*w u) (volume.restrict (Ioo a b)):=by
  filter_upwards [D] with s y
  exact ((d s y).mono e).aestronglyMeasurable Q0 |>.mul
   c.aestronglyMeasurable
 have r:Integrable (fun u=>F s₀ u*w u) (volume.restrict (Ioo a b)):=by obtain⟨B,G⟩:=(Ec Q2) (d s₀ g);refine (c.const_mul B).mono' (((d s₀ g).mono e).aestronglyMeasurable Q0 |>.mul c.aestronglyMeasurable) ?_;change ∀ᵐ u ∂volume.restrict (Ioo a b),‖F s₀ u*w u‖<=B*w u;rw[ib Q0];refine Jt fun u n=>?_;rw[norm_mul,Qt (f u n)];exact d4 (G u (e n)) (f u n)
 have h:AEStronglyMeasurable (fun u=>Fs s₀ u*w u) (volume.restrict (Ioo a b)):=((i.mono e).aestronglyMeasurable Q0).mul
   c.aestronglyMeasurable
 have p:∀ᵐ u ∂volume.restrict (Ioo a b),∀ s∈Ioo (s₀-δ) (s₀+δ),‖Fs s u*w u‖<=M*w u:=(by rw[ib Q0];refine Jt fun u n s y=>?_;rw[norm_mul,n2,Qt (f u n)];exact d4 (q s y u n) (f u n));have j:∀ᵐ u ∂volume.restrict (Ioo a b),∀ s∈Ioo (s₀-δ) (s₀+δ),DA (fun t=>F t u*w u) (Fs s u*w u) s:=(by rw[ib Q0];refine Jt fun u n s y=>(A s y u n).mul_const (w u));exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le D k r h p (c.const_mul M) j).2
def Km {b:O} (P:Vi b) (s a:O):O:=∫ u in (0:O)..1,P.h1 (s+u*(a-s))
def Kv {b:O} (P:Vi b) (s a:O):O:=∫ u in (0:O)..1,(1-u)*P.h2 (s+u*(a-s))
def Ag {b:O} (P:Vi b) (s a:O):O:=∫ u in (0:O)..1,(1-u)^2*P.h3 (s+u*(a-s))
lemma M3 {g:O} (P:Vi g) (s a:O) : (a-s)*Km P s a=P.h0 a-P.h0 s:=by dsimp[Km];rw[← i3];have f:∀ u∈uIcc (0:O) 1,DA (fun t=>P.h0 (s+t*(a-s))) ((a-s)*P.h1 (s+u*(a-s))) u:=(by intro u _;have d:DA (fun t:O=>s+t*(a-s)) (a-s) u:=(by have h:=((W7 u).mul_const (a-s)).const_add s;have c:(1:O)*(a-s)=a-s:=Jb _;rwa[c] at h);have i:DA (fun t=>P.h0 (s+t*(a-s))) (P.h1 (s+u*(a-s))*(a-s)) u:=(P.der0 (s+u*(a-s))).comp u d;rwa[J6] at i);have b:Continuous (fun u:O=>(a-s)*P.h1 (s+u*(a-s))):=kU (P.cont1.comp (by fun_prop));rw[Jp f (b.intervalIntegrable _ _)];simp
lemma Gx {i:O} (P:Vi i) (s c:O) : DA (fun t=>Km P t c) (Kv P s c) s:=by have d:Continuous (fun p:O × O=>(1-p.2)*P.h2 (p.1+p.2*(c-p.1))):=(Q7 Z4).mul (P.cont2.comp (Z3.add (Z4.mul (Q7 Z3))));obtain⟨M,n⟩:=(Ec (Q2.prod Q2)) (d.continuousOn (s:=Icc (s-1) (s+1)×ˢIcc 0 1));have h:=Vw (a:=0) (b:=1) (s₀:=s) (δ:=1) (by norm_num) (by norm_num) (w:=fun _=>(1:O)) (F:=fun t u=>P.h1 (t+u*(c-t))) (Fs:=fun t u=>(1-u)*P.h2 (t+u*(c-t))) (M:=M) (fun _ _=>Wy) j1 (fun t _=>(Co (P.cont1.comp (by fun_prop)))) (Co ((Q7 Wc).mul (P.cont2.comp (by fun_prop)))) (fun t k u j=>by simpa[n2] using n (t,u) ⟨e k,e j⟩) (fun t _ u _=>by have g:DA (fun x:O=>x+u*(c-x)) (1-u) t:=(by have h:=(W7 t).add (((W7 t).const_sub c).const_mul u);have f:(1:O)+u*(-1)=1-u:=(by ring);rwa[f] at h);have m:DA (fun x=>P.h1 (x+u*(c-x))) (P.h2 (t+u*(c-t))*(1-u)) t:=(P.der1 (t+u*(c-t))).comp t g;rwa[J6] at m);simpa[Km,Kv] using h
lemma Hl {i:O} (P:Vi i) (s c:O) : DA (fun t=>Kv P t c) (Ag P s c) s:=by have f:Continuous (fun p:O × O=>(1-p.2)^2*P.h3 (p.1+p.2*(c-p.1))):=((Q7 Z4).pow 2).mul (P.cont3.comp (Z3.add (Z4.mul (Q7 Z3))));obtain⟨M,n⟩:=(Ec (Q2.prod Q2)) (f.continuousOn (s:=Icc (s-1) (s+1)×ˢIcc 0 1));have h:=Vw (a:=0) (b:=1) (s₀:=s) (δ:=1) (by norm_num) (by norm_num) (w:=fun _=>(1:O)) (F:=fun t u=>(1-u)*P.h2 (t+u*(c-t))) (Fs:=fun t u=>(1-u)^2*P.h3 (t+u*(c-t))) (M:=M) (fun _ _=>Wy) j1 (fun t _=>(Co ((Q7 Wc).mul (P.cont2.comp (by fun_prop))))) (Co (((Q7 Wc).pow 2).mul (P.cont3.comp (by fun_prop)))) (fun t k u j=>by simpa[n2] using n (t,u) ⟨e k,e j⟩) (fun t _ u _=>by have g:DA (fun x:O=>x+u*(c-x)) (1-u) t:=(by have h:=(W7 t).add (((W7 t).const_sub c).const_mul u);have d:(1:O)+u*(-1)=1-u:=(by ring);rwa[d] at h);have m:DA (fun x=>(1-u)*P.h2 (x+u*(c-x))) ((1-u)*(P.h3 (t+u*(c-t))*(1-u))) t:=((P.der2 (t+u*(c-t))).comp t g).const_mul (1-u);have d:(1-u)*(P.h3 (t+u*(c-t))*(1-u))=(1-u)^2*P.h3 (t+u*(c-t)):=(by ring);rwa[d] at m);simpa[Kv,Ag] using h
lemma Gf {k:O} {P:Vi k} {d:O} (j:P.Bounded d) (s c:O) :
  |Km P s c|<=d/\|Kv P s c|<=d/\|Ag P s c|<=d:=by
 refine⟨?_,?_,?_⟩
 . simpa[Km,n2] using i4 (a:=(0:O)) (b:=1) (f:=fun u=>P.h1 (s+u*(c-s))) (C:=d) (fun u _=>by simpa[n2] using (j (s+u*(c-s))).2.1)
 . simpa[Kv,n2] using i4 (a:=(0:O)) (b:=1) (f:=fun u=>(1-u)*P.h2 (s+u*(c-s))) (C:=d) (fun u g=>by rw[Q4 (by norm_num)] at g;rw[n2,a3,Q6 (Qf.mpr g.2)];have h1:1-u<=1:=(by linarith[g.1]);exact l2 (mul_le_of_le_one_left (o _) h1) (j _).2.2.1)
 . have h:=i4 (a:=(0:O)) (b:=1) (f:=fun u=>(1-u)^2*P.h3 (s+u*(c-s))) (C:=d) (fun u g=>by rw[Q4 (by norm_num)] at g;rw[n2,a3,Q6 (q0 _)];have i:(1-u)^2<=1:=(by nlinarith[g.1,g.2]);exact l2 (mul_le_of_le_one_left (o _) i) (j _).2.2.2);simpa[Ag,n2] using h
lemma M7 {t:O} {g c:Vi t} {d:O} (r:g.Dist c d) (s i:O) :
  |Km g s i-Km c s i|<=d /\
  |Kv g s i-Kv c s i|<=d /\
  |Ag g s i-Ag c s i|<=d:=by
 have j:Continuous (fun u:O=>s+u*(i-s)):=(by fun_prop);refine⟨?_,?_,?_⟩
 . dsimp[Km];have m:IntervalIntegrable (fun u=>g.h1 (s+u*(i-s))) volume 0 1:=(g.cont1.comp j).intervalIntegrable 0 1;have k:IntervalIntegrable (fun u=>c.h1 (s+u*(i-s))) volume 0 1:=(c.cont1.comp j).intervalIntegrable 0 1;rw[← i5 m k];have h:=i4 (a:=(0:O)) (b:=1) (f:=fun u=>g.h1 (s+u*(i-s))-c.h1 (s+u*(i-s))) (C:=d) (fun u _=>by simpa[n2] using (r (s+u*(i-s))).2.1);simpa[n2] using h
 . dsimp[Kv];have m:IntervalIntegrable (fun u=>(1-u)*g.h2 (s+u*(i-s))) volume 0 1:=((Q7 Wc).mul (g.cont2.comp j)).intervalIntegrable 0 1;have k:IntervalIntegrable (fun u=>(1-u)*c.h2 (s+u*(i-s))) volume 0 1:=((Q7 Wc).mul (c.cont2.comp j)).intervalIntegrable 0 1;rw[← i5 m k];have h:=i4 (a:=(0:O)) (b:=1) (f:=fun u=>(1-u)*g.h2 (s+u*(i-s))-(1-u)*c.h2 (s+u*(i-s))) (C:=d) (fun u p=>by rw[Q4 (by norm_num)] at p;have n:(1-u)*g.h2 (s+u*(i-s))-(1-u)*c.h2 (s+u*(i-s)) =(1-u)*(g.h2 (s+u*(i-s))-c.h2 (s+u*(i-s))):=(by ring);rw[n2,n,a3,Q6 (Qf.mpr p.2)];have h1:1-u<=1:=(by linarith[p.1]);exact l2 (mul_le_of_le_one_left (o _) h1) (r _).2.2.1);simpa[n2] using h
 . dsimp[Ag];have m:IntervalIntegrable (fun u=>(1-u)^2*g.h3 (s+u*(i-s))) volume 0 1:=(((Q7 Wc).pow 2).mul (g.cont3.comp j)).intervalIntegrable 0 1;have k:IntervalIntegrable (fun u=>(1-u)^2*c.h3 (s+u*(i-s))) volume 0 1:=(((Q7 Wc).pow 2).mul (c.cont3.comp j)).intervalIntegrable 0 1;rw[← i5 m k];have h:=i4 (a:=(0:O)) (b:=1) (f:=fun u=>(1-u)^2*g.h3 (s+u*(i-s))-(1-u)^2*c.h3 (s+u*(i-s))) (C:=d) (fun u p=>by rw[Q4 (by norm_num)] at p;have n:(1-u)^2*g.h3 (s+u*(i-s))-(1-u)^2*c.h3 (s+u*(i-s)) =(1-u)^2*(g.h3 (s+u*(i-s))-c.h3 (s+u*(i-s))):=(by ring);rw[n2,n,a3,Q6 (q0 _)];have q:(1-u)^2<=1:=(by nlinarith[p.1,p.2]);exact l2 (mul_le_of_le_one_left (o _) q) (r _).2.2.2);simpa[n2] using h
def Vl {δ:O} (P:Vi δ) (s a:O):O:=s*a+P.h0 s
def Vm {δ:O} (P:Vi δ) (s a:O):O:=a+P.h1 s
def Vq {a:O} (P:Vi a) (s σ ξ:O):O:=(ξ+Km P s σ)*(Vl P σ ξ+Vl P s ξ)
def A6 {c:O} (P:Vi c) (s b a:O):O:=Kv P s b*(Vl P b a+Vl P s a)+(a+Km P s b)*Vm P s a
def Ay {c:O} (P:Vi c) (s a b:O):O:=Ag P s a*(Vl P a b+Vl P s b)+2*Kv P s a*Vm P s b + (b+Km P s a)*P.h2 s
lemma D8 {c:O} (P:Vi c) (s a b:O) : Vl P a b^2-Vl P s b^2=(a-s)*Vq P s a b:=by dsimp[Vq,Vl];have d:(a*b+P.h0 a)-(s*b+P.h0 s)=(a-s)*(b+Km P s a):=(by linear_combination -M3 P s a);linear_combination (a*b+P.h0 a+(s*b+P.h0 s))*d
lemma Vp {j:O} {P:Vi j} {g s σ ξ:O} (f:P.Bounded g) (k:g<=1/20) (m:1/2<=s) (h:1/2<=σ) (d:3/5<=|ξ|) : 1/4<=Vq P s σ ξ:=by
 have i:=(Gf f s σ).1;have b:=(f s).1;have a:=(f σ).1;dsimp[Vq,Vl]
 rcases le_or_gt 0 ξ with hpos | hneg
 .
  have c:3/5<=ξ:=(by rwa[Q6 hpos] at d);have p:1/2<=ξ+Km P s σ:=by linarith[(sA i).1]
  have n:1/2<=σ*ξ+P.h0 σ+(s*ξ+P.h0 s):=by
   have:(1:O)*ξ<=(σ+s)*ξ:=by nlinarith
   linarith[(sA b).1,(sA a).1]
  nlinarith
 .
  have c:ξ<=-3/5:=(by linarith[Y9 hneg]);have p:ξ+Km P s σ<=-1/2:=by linarith[(sA i).2]
  have n:σ*ξ+P.h0 σ+(s*ξ+P.h0 s)<=-1/2:=by
   have:(σ+s)*ξ<=1*ξ:=by nlinarith
   linarith[(sA b).2,(sA a).2]
  nlinarith
def Kc {δ:O} (P:Vi δ) (s a:O):O:=-Vl P s a*Vm P s a
def K5 {b:O} (P:Vi b) (s a:O):O:=-(Vm P s a^2+Vl P s a*P.h2 s)
def Kw {b:O} (P:Vi b) (s a:O):O:=-(3*Vm P s a*P.h2 s+Vl P s a*P.h3 s)
def K1 {c:O} (P:Vi c) (s b a:O):O:=Kc P s a/√(Vq P s b a)
def K2 {c:O} (P:Vi c) (s b a:O):O:=Vl P s a/√(Vq P s b a)
def Do {c:O} (P:Vi c) (s b a:O):O:=(K5 P s a*Vq P s b a-(1/2)*Kc P s a*A6 P s b a) / (Vq P s b a*√(Vq P s b a))
def Dp {c:O} (P:Vi c) (s b a:O):O:=(Vm P s a*Vq P s b a-(1/2)*Vl P s a*A6 P s b a) / (Vq P s b a*√(Vq P s b a))
def Db {g:O} (P:Vi g) (s b a:O):O:=
 let Q:=Vq P s b a;let f:=A6 P s b a;let c:=Ay P s b a;let J:=Kc P s a;let h:=K5 P s a;let d:=Kw P s a;((d*Q-h*f-(1/2)*J*c)*Q+(3/4)*J*f^2)/(Q^2*√Q)
def Dc {g:O} (P:Vi g) (s b a:O):O:=
 let Q:=Vq P s b a;let f:=A6 P s b a;let c:=Ay P s b a;let J:=Vl P s a;let h:=Vm P s a;let d:=P.h2 s;((d*Q-h*f-(1/2)*J*c)*Q+(3/4)*J*f^2)/(Q^2*√Q)
lemma Bx {J Js Q Qs:O->O} {s:O} (i:DA J (Js s) s) (h:DA Q (Qs s) s) (a:0< Q s) : DA (fun t=>J t/√(Q t)) ((Js s*Q s-(1/2)*J s*Qs s)/(Q s*√(Q s))) s:=by have f:DA (fun t=>√(Q t)) (Qs s/(2*√(Q s))) s:=h.sqrt a.ne';have d:DA (fun t=>J t/√(Q t)) ((Js s*√(Q s)-J s*(Qs s/(2*√(Q s))))/√(Q s)^2) s:=i.div f (Z0 (sP a));have c:(Js s*√(Q s)-J s*(Qs s/(2*√(Q s))))/√(Q s)^2 =(Js s*Q s-(1/2)*J s*Qs s)/(Q s*√(Q s)):=(by have b:√(Q s)^2=Q s:=s2 a.le;have g:√(Q s)≠0:=Z0 (sP a);rw[b];field_simp[g,a.ne'];linear_combination 2*Js s*b);rwa[c] at d
lemma Az {J Js Jss Q Qs Qss:O->O} {s:O} (r:DA J (Js s) s) (n:DA Js (Jss s) s) (m:DA Q (Qs s) s) (k:DA Qs (Qss s) s) (a:0< Q s) : DA (fun t=>(Js t*Q t-(1/2)*J t*Qs t)/(Q t*√(Q t))) (((Jss s*Q s-Js s*Qs s-(1/2)*J s*Qss s)*Q s+(3/4)*J s*Qs s^2) / (Q s^2*√(Q s))) s:=by have f:DA (fun t=>Js t*Q t-(1/2)*J t*Qs t) ((Jss s*Q s+Js s*Qs s)-((1/2)*Js s*Qs s+(1/2)*J s*Qss s)) s:=(n.mul m).sub ((r.const_mul (1/2)).mul k);have i:DA (fun t=>Q t*√(Q t)) (Qs s*√(Q s)+Q s*(Qs s/(2*√(Q s)))) s:=m.mul (m.sqrt a.ne');have h:DA (fun t=>(Js t*Q t-(1/2)*J t*Qs t)/(Q t*√(Q t))) ((((Jss s*Q s+Js s*Qs s)-((1/2)*Js s*Qs s+(1/2)*J s*Qss s)) * (Q s*√(Q s))-(Js s*Q s-(1/2)*J s*Qs s) * (Qs s*√(Q s)+Q s*(Qs s/(2*√(Q s)))))/(Q s*√(Q s))^2) s:=f.div i (Z0 (Qi a (sP a)));have b:√(Q s)^2=Q s:=s2 a.le;have c:√(Q s)≠0:=Z0 (sP a);have d:(((Jss s*Q s+Js s*Qs s)-((1/2)*Js s*Qs s+(1/2)*J s*Qss s)) * (Q s*√(Q s))-(Js s*Q s-(1/2)*J s*Qs s) * (Qs s*√(Q s)+Q s*(Qs s/(2*√(Q s)))))/(Q s*√(Q s))^2 =((Jss s*Q s-Js s*Qs s-(1/2)*J s*Qss s)*Q s+(3/4)*J s*Qs s^2) / (Q s^2*√(Q s)):=(by have g:(Q s*√(Q s))^2=Q s^3:=(by rw[mul_pow,b];ring);have p:Qs s*√(Q s)+Q s*(Qs s/(2*√(Q s)))=(3/2)*Qs s*√(Q s):=(by have j:Qs s*√(Q s)+Q s*(Qs s/(2*√(Q s))) =Qs s*(2*√(Q s)^2+Q s)/(2*√(Q s)):=(by field_simp[c]);have q:(3/2)*Qs s*√(Q s)=(3*Qs s*√(Q s)^2)/(2*√(Q s)):=(by field_simp[c]);rw[j,q,b];ring);rw[g,p];have j:(((Jss s*Q s+Js s*Qs s)-((1/2)*Js s*Qs s+(1/2)*J s*Qss s)) * (Q s*√(Q s))-(Js s*Q s-(1/2)*J s*Qs s)*((3/2)*Qs s*√(Q s)))/Q s^3 =(((Jss s*Q s-Js s*Qs s-(1/2)*J s*Qss s)*Q s+(3/4)*J s*Qs s^2) * √(Q s)^2)/(Q s^3*√(Q s)):=(by field_simp[c,a.ne'];ring);rw[j,b];field_simp[c,a.ne']);rwa[d] at h
lemma A8 {b:O} (P:Vi b) (s a:O) : DA (fun t=>Vl P t a) (Vm P s a) s:=by have c:DA (fun t=>t*a) a s:=(by simpa using (W7 s).mul_const a);exact c.add (P.der0 s)
lemma B8 {b:O} (P:Vi b) (s a:O) : DA (fun t=>Vm P t a) (P.h2 s) s:=(P.der1 s).const_add a
lemma F3 {c:O} (P:Vi c) (s a:O) : DA (fun t=>Kc P t a) (K5 P s a) s:=by have d:DA (fun t=>-Vl P t a) (-Vm P s a) s:=(A8 P s a).neg;have h2:=d.mul (B8 P s a);have b:-Vm P s a*Vm P s a+-Vl P s a*P.h2 s=K5 P s a:=(by dsimp[K5];ring);exact b▸h2
lemma Gg {c:O} (P:Vi c) (s a:O) : DA (fun t=>K5 P t a) (Kw P s a) s:=by have d:DA (fun t=>Vm P t a^2+Vl P t a*P.h2 t) ((2:ℕ)*Vm P s a^(2-1)*P.h2 s+(Vm P s a*P.h2 s+Vl P s a*P.h3 s)) s:=((B8 P s a).pow 2).add ((A8 P s a).mul (P.der2 s));have h2:=d.neg;have b:-((2:ℕ)*Vm P s a^(2-1)*P.h2 s+(Vm P s a*P.h2 s+Vl P s a*P.h3 s)) =Kw P s a:=(by dsimp[Kw];norm_num;ring);exact b▸h2
lemma Fb {c:O} (P:Vi c) (s b a:O) : DA (fun t=>Vq P t b a) (A6 P s b a) s:=((Gx P s b).const_add a).mul ((A8 P s a).const_add (Vl P b a))
lemma Gp {f:O} (P:Vi f) (s b a:O) : DA (fun t=>A6 P t b a) (Ay P s b a) s:=by have g:DA (fun t=>a+Km P t b) (Kv P s b) s:=(Gx P s b).const_add a;have h2:DA (fun t=>Vl P b a+Vl P t a) (Vm P s a) s:=(A8 P s a).const_add (Vl P b a);have d:=((Hl P s b).mul h2).add (g.mul (B8 P s a));have c:Ag P s b*(Vl P b a+Vl P s a)+Kv P s b*Vm P s a + (Kv P s b*Vm P s a+(a+Km P s b)*P.h2 s)=Ay P s b a:=(by dsimp[Ay];ring);exact c▸d
lemma Hb {c:O} (P:Vi c) {s b a:O} (d:0< Vq P s b a) : DA (fun t=>K1 P t b a) (Do P s b a) s:=Bx (J:=fun t=>Kc P t a) (Js:=fun t=>K5 P t a) (Q:=fun t=>Vq P t b a) (Qs:=fun t=>A6 P t b a) (F3 P s a) (Fb P s b a) d
lemma Hc {c:O} (P:Vi c) {s b a:O} (d:0< Vq P s b a) : DA (fun t=>K2 P t b a) (Dp P s b a) s:=Bx (J:=fun t=>Vl P t a) (Js:=fun t=>Vm P t a) (Q:=fun t=>Vq P t b a) (Qs:=fun t=>A6 P t b a) (A8 P s a) (Fb P s b a) d
lemma Gy {c:O} (P:Vi c) {s b a:O} (d:0< Vq P s b a) : DA (fun t=>Do P t b a) (Db P s b a) s:=Az (J:=fun t=>Kc P t a) (Js:=fun t=>K5 P t a) (Jss:=fun t=>Kw P t a) (Q:=fun t=>Vq P t b a) (Qs:=fun t=>A6 P t b a) (Qss:=fun t=>Ay P t b a) (F3 P s a) (Gg P s a) (Fb P s b a) (Gp P s b a) d
lemma Gz {c:O} (P:Vi c) {s b a:O} (d:0< Vq P s b a) : DA (fun t=>Dp P t b a) (Dc P s b a) s:=Az (J:=fun t=>Vl P t a) (Js:=fun t=>Vm P t a) (Jss:=P.h2) (Q:=fun t=>Vq P t b a) (Qs:=fun t=>A6 P t b a) (Qss:=fun t=>Ay P t b a) (A8 P s a) (B8 P s a) (Fb P s b a) (Gp P s b a) d
lemma Aw {p:O} (P:Vi p) (s a b:O) : Km P.neg s a=-Km P s a /\Kv P.neg s a=-Kv P s a /\Ag P.neg s a=-Ag P s a /\Vl P.neg s (-b)=-Vl P s b /\Vm P.neg s (-b)=-Vm P s b /\Vq P.neg s a (-b)=Vq P s a b /\A6 P.neg s a (-b)=A6 P s a b /\K1 P.neg s a (-b)=K1 P s a b /\K2 P.neg s a (-b)=-K2 P s a b /\Do P.neg s a (-b)=Do P s a b /\Dp P.neg s a (-b)=-Dp P s a b:=by
 have n:Km P.neg s a=-Km P s a:=by dsimp[Km,Vi.neg];exact i8
 have m:Kv P.neg s a=-Kv P s a:=by
  dsimp[Kv,Vi.neg];have:(fun u=>(1-u)*-P.h2 (s+u*(a-s)))=fun u=>-((1-u)*P.h2 (s+u*(a-s))):=by ext u;ring
  rw[this,i8]
 have k:Ag P.neg s a=-Ag P s a:=by
  dsimp[Ag,Vi.neg];have:(fun u=>(1-u)^2*-P.h3 (s+u*(a-s)))=fun u=>-((1-u)^2*P.h3 (s+u*(a-s))):=by ext u;ring
  rw[this,i8]
 have g:Vl P.neg s (-b)=-Vl P s b:=(by dsimp[Vl,Vi.neg];ring);have d:Vl P.neg a (-b)=-Vl P a b:=(by dsimp[Vl,Vi.neg];ring);have c:Vm P.neg s (-b)=-Vm P s b:=(by dsimp[Vm,Vi.neg];ring);have h:Vq P.neg s a (-b)=Vq P s a b:=(by dsimp[Vq];rw[n,g,d];ring);have f:A6 P.neg s a (-b)=A6 P s a b:=(by dsimp[A6];rw[n,m,g,d,c];ring);have j:Kc P.neg s (-b)=Kc P s b:=(by dsimp[Kc];rw[g,c];ring);have i:K5 P.neg s (-b)=K5 P s b:=(by dsimp[K5];rw[g,c];change -((-Vm P s b)^2+-Vl P s b*-P.h2 s)=_;ring);refine⟨n,m,k,g,c,h,f,?_,?_,?_,?_⟩
 . dsimp[K1];rw[j,h]
 . dsimp[K2];rw[g,h];ring
 . dsimp[Do];rw[j,i,h,f]
 . dsimp[Dp];rw[g,c,h,f];ring
def K8 {a:O} (P:Vi a) (s x y:O):O:=K1 P s s (-x)*K2 P s s y-K1 P s s y*K2 P s s (-x)
lemma B0 {H:O} {P:Vi H} {q s x y:O} (m:P.Bounded q) (J:q<=1/40) (d:1/2<=s) (M:s<=1) (t:3/5<=x) (L:x<=1) (r:3/5<=y) (K:y<=1) : K8 P s x y<=-1/1000:=by
 have c:q<=1/20:=(by linarith);have p:1/4<=Vq P s s (-x):=Vp m c d d (by rw[Qo,Q5 (by linarith)];exact t);have n:1/4<=Vq P s s y:=Vp m c d d (by rw[Q5 (by linarith)];exact r);have G:=(Gf m s s).1;have f:=(m s).1;have k:=(m s).2.1;have h:Vq P s s (-x)<=9:=(by dsimp[Vq,Vl];have S:|-x+Km P s s|<=3:=(by have:=sA G;rw[Qp];constructor <;> linarith);have R:|s*(-x)+P.h0 s+(s*(-x)+P.h0 s)|<=3:=(by have:=sA f;rw[Qp];constructor <;> nlinarith);have u:=a3 (-x+Km P s s) (s*(-x)+P.h0 s+(s*(-x)+P.h0 s));have:|(-x+Km P s s)*(s*(-x)+P.h0 s+(s*(-x)+P.h0 s))|<=9:=(by rw[u];nlinarith[o (-x+Km P s s),o (s*(-x)+P.h0 s+(s*(-x)+P.h0 s))]);exact (V7 _).trans this);have g:Vq P s s y<=9:=(by dsimp[Vq,Vl];have S:|y+Km P s s|<=3:=(by have:=sA G;rw[Qp];constructor <;> linarith);have R:|s*y+P.h0 s+(s*y+P.h0 s)|<=3:=(by have:=sA f;rw[Qp];constructor <;> nlinarith);have u:=a3 (y+Km P s s) (s*y+P.h0 s+(s*y+P.h0 s));have:|(y+Km P s s)*(s*y+P.h0 s+(s*y+P.h0 s))|<=9:=(by rw[u];nlinarith[o (y+Km P s s),o (s*y+P.h0 s+(s*y+P.h0 s))]);exact (V7 _).trans this);have b:0<√(Vq P s s (-x)):=sP (by linarith);have a:0<√(Vq P s s y):=sP (by linarith)
 have j:√(Vq P s s (-x))<=3:=by
  calc
   √(Vq P s s (-x))<=√9:=s3 h
   _=3:=by norm_num
 have i:√(Vq P s s y)<=3:=by
  calc
   √(Vq P s s y)<=√9:=s3 g
   _=3:=by norm_num
 have Q:Vl P s (-x)<=-1/4:=(by dsimp[Vl];nlinarith[(sA f).2]);have w:Vm P s (-x)<=-1/2:=(by dsimp[Vm];linarith[(sA k).2]);have N:1/4<=Vl P s y:=(by dsimp[Vl];nlinarith[(sA f).1]);have v:1/2<=Vm P s y:=(by dsimp[Vm];linarith[(sA k).1]);have F:Kc P s (-x)<=-1/8:=(by dsimp[Kc];nlinarith);have E:Kc P s y<=-1/8:=(by dsimp[Kc];nlinarith);have D:K1 P s s (-x)<=-1/24:=(by dsimp[K1];rw[J3 b];nlinarith);have B:K1 P s s y<=-1/24:=(by dsimp[K1];rw[J3 a];nlinarith);have A:K2 P s s (-x)<=-1/12:=(by dsimp[K2];rw[J3 b];nlinarith);have z:1/12<=K2 P s s y:=(by dsimp[K2];rw[Yh a];nlinarith);dsimp[K8];nlinarith
def Df {d:O} (P:Vi d) (s a x y c b:O):O × O:=(-(K1 P s a (-x)*c+K1 P s a y*b),-(K2 P s a (-x)*c+K2 P s a y*b))
def Ah {d:O} (P:Vi d) (s a x y c b:O):O × O:=(-(Do P s a (-x)*c+Do P s a y*b),-(Dp P s a (-x)*c+Dp P s a y*b))
def Aj {d:O} (P:Vi d) (s a x y c b:O):O × O:=(-(Db P s a (-x)*c+Db P s a y*b),-(Dc P s a (-x)*c+Dc P s a y*b))
def Gh {c:O} (P:Vi c) (s b x y f d:O):O:=∫ a in (0:O)..1,(Df P (s+a*(b-s)) b x y f d).1/√(a*(1-a))
def H0 {c:O} (P:Vi c) (s b x y f d:O):O:=∫ a in (0:O)..1,(Df P (s+a*(b-s)) b x y f d).2/√(a*(1-a))
def Au {c:O} (P:Vi c) (s b x y f d:O):O:=∫ a in (0:O)..1,(1-a)*(Ah P (s+a*(b-s)) b x y f d).1/√(a*(1-a))
def Bv {c:O} (P:Vi c) (s b x y f d:O):O:=∫ a in (0:O)..1,(1-a)*(Ah P (s+a*(b-s)) b x y f d).2/√(a*(1-a))
def Fc {c:O} (P:Vi c) (s b x y f d:O):O:=∫ a in (0:O)..1,(1-a)^2*(Aj P (s+a*(b-s)) b x y f d).1/√(a*(1-a))
def H6 {c:O} (P:Vi c) (s b x y f d:O):O:=∫ a in (0:O)..1,(1-a)^2*(Aj P (s+a*(b-s)) b x y f d).2/√(a*(1-a))
lemma H1 {f:O} (P:Vi f) (s x y d c:O) : -Gh P s s x y d c=π*(K1 P s s (-x)*d+K1 P s s y*c) /\-H0 P s s x y d c=π*(K2 P s s (-x)*d+K2 P s s y*c):=by
 constructor
 . dsimp[Gh,Df];simp only[Jd,J9,J7];have b:(fun a:O=>-(K1 P s s (-x)*d+K1 P s s y*c)/√(a*(1-a))) =fun a=>-(K1 P s s (-x)*d+K1 P s s y*c)*(1/√(a*(1-a))):=(by ext a;ring);rw[b,i3,A4];ring
 . dsimp[H0,Df];simp only[Jd,J9,J7];have b:(fun a:O=>-(K2 P s s (-x)*d+K2 P s s y*c)/√(a*(1-a))) =fun a=>-(K2 P s s (-x)*d+K2 P s s y*c)*(1/√(a*(1-a))):=(by ext a;ring);rw[b,i3,A4];ring
def Ky {c:O} (P:Vi c) (s x y b a:O):O × O:=
 let d:=π*K8 P s x y;((K2 P s s y*b-K1 P s s y*a)/d,(-K2 P s s (-x)*b+K1 P s s (-x)*a)/d)
lemma M2 {d:O} (P:Vi d) {s x y r₁ r₂:O} (a:K8 P s x y≠0) :
  let v:=Ky P s x y r₁ r₂;π*(K1 P s s (-x)*v.1+K1 P s s y*v.2)=r₁ /\
  π*(K2 P s s (-x)*v.1+K2 P s s y*v.2)=r₂:=by
 have c:π≠0:=Z2.ne';have b:π*K8 P s x y≠0:=J0 c a
 constructor
 . dsimp[Ky];have g:π*(K1 P s s (-x)*((K2 P s s y*r₁-K1 P s s y*r₂)/(π*K8 P s x y)) + K1 P s s y*((-K2 P s s (-x)*r₁+K1 P s s (-x)*r₂)/(π*K8 P s x y))) =(π*(K1 P s s (-x)*K2 P s s y-K1 P s s y*K2 P s s (-x)))*r₁/(π*K8 P s x y):=(by field_simp[b];ring);rw[g];change (π*K8 P s x y)*r₁/(π*K8 P s x y)=r₁;exact mul_div_cancel_left₀ r₁ b
 . dsimp[Ky];have f:π*(K2 P s s (-x)*((K2 P s s y*r₁-K1 P s s y*r₂)/(π*K8 P s x y)) + K2 P s s y*((-K2 P s s (-x)*r₁+K1 P s s (-x)*r₂)/(π*K8 P s x y))) =(π*(K1 P s s (-x)*K2 P s s y-K1 P s s y*K2 P s s (-x)))*r₂/(π*K8 P s x y):=(by field_simp[b];ring);rw[f];change (π*K8 P s x y)*r₂/(π*K8 P s x y)=r₂;exact mul_div_cancel_left₀ r₂ b
lemma Hw {k:O} (P:Vi k) {s x y b a d c:O} (g:K8 P s x y≠0) (j:π*(K1 P s s (-x)*b+K1 P s s y*a)=d) (i:π*(K2 P s s (-x)*b+K2 P s s y*a)=c) : (b,a)=Ky P s x y d c:=by
 have h:π*K8 P s x y≠0:=J0 Z2.ne' g;ext
 . dsimp[Ky];rw[← j,← i];have f:(K2 P s s y*(π*(K1 P s s (-x)*b+K1 P s s y*a)) - K1 P s s y*(π*(K2 P s s (-x)*b+K2 P s s y*a))) =(π*K8 P s x y)*b:=(by dsimp[K8];ring);rw[f,mul_div_cancel_left₀ b h]
 . dsimp[Ky];rw[← j,← i];have f:(-K2 P s s (-x)*(π*(K1 P s s (-x)*b+K1 P s s y*a)) + K1 P s s (-x)*(π*(K2 P s s (-x)*b+K2 P s s y*a))) =(π*K8 P s x y)*a:=(by dsimp[K8];ring);rw[f,mul_div_cancel_left₀ a h]
def Vk:O:=1/√2
def Bj {δ:O} (P:Vi δ) (s:O):O:=∫ a in (-Vk)..Vk,Kc P s a/√(1-a^2-Vl P s a^2)
def D5 {δ:O} (P:Vi δ) (s:O):O:=∫ a in (-Vk)..Vk,Vl P s a/√(1-a^2-Vl P s a^2)
lemma Du {a:O} {P:Vi a} {r s b:O} (w:0< a) (t:a<=1/6) (z:P.Bounded r) (k:r<=a/16) (n:0<=s) (m:s<=1-a/2) (d:b∈Icc (-Vk) Vk) : a/4<=1-b^2-Vl P s b^2:=by
 have h:b^2<=1/2:=(by have v:Vk^2=1/2:=(by dsimp[Vk];rw[Ji,Jh,s2 (by norm_num)]);nlinarith[d.1,d.2]);have c:|b|<=Vk:=sB d;have p:|P.h0 s|<=a/16:=l2 (z s).1 k
 have j:|Vl P s b|<=(1-a/2)*Vk+a/16:=by
  dsimp[Vl]
  calc
   |s*b+P.h0 s|<=|s*b|+|P.h0 s|:=a4 _ _
   _=s*|b|+|P.h0 s|:=by rw[a3,Q6 n]
   _<=(1-a/2)*Vk+a/16:=Q8 (Q9 m c (o _) (by linarith)) p
 have g:|Vl P s b|<=(1-3*a/8)*Vk:=by
  have i:(1:O)<=√2:=by
   have:(1:O)^2<=√2^2:=by rw[s2 (by norm_num)];norm_num
   nlinarith[s1 2]
  have y:a/16<=(a/8)*Vk:=by
   dsimp[Vk];rw[Y4,Z8 (by norm_num) (sP (by norm_num))]
   have u:√2<=2:=by
    have:√2^2<=2^2:=by rw[s2 (by norm_num)];norm_num
    nlinarith[s1 2]
   nlinarith
  linarith
 have q:Vl P s b^2<=(1-3*a/8)^2*(1/2):=(by have v:Vk^2=1/2:=(by dsimp[Vk];rw[Ji,Jh,s2 (by norm_num)]);have x:0<=(1-3*a/8)*Vk:=Qj (by linarith) (by dsimp[Vk];positivity);have f:Vl P s b^2<=((1-3*a/8)*Vk)^2:=(by nlinarith[Jj (Vl P s b),o (Vl P s b)]);rw[mul_pow,v] at f;exact f);nlinarith
def G5 {a:O} (P:Vi a) (s:O):O:=if s<1-a/2 then -(Bj P s-Bj (P0 a) s) else 0
def G6 {a:O} (P:Vi a) (s:O):O:=if s<1-a/2 then -(D5 P s-D5 (P0 a) s) else 0
lemma Dv {δ:O} (P:Vi δ) {s:O} (h:s<=1-2*δ\/1-δ<=s) : G5 P s=0/\G6 P s=0:=by
 have h0:P.h0 s=0:=P.supp0 s h;have h1:P.h1 s=0:=P.supp1 s h;have f:∀ a,Vl P s a=Vl (P0 δ) s a:=fun a=>(by simp[Vl,P0,h0]);have d:∀ a,Vm P s a=Vm (P0 δ) s a:=fun a=>(by simp[Vm,P0,h1]);have g:∀ a,Kc P s a=Kc (P0 δ) s a:=fun a=>(by simp[Kc,f,d]);have c:Bj P s=Bj (P0 δ) s:=(by dsimp[Bj];congr 1;ext a;rw[g,f]);have b:D5 P s=D5 (P0 δ) s:=by dsimp[D5];congr 1;ext a;rw[f]
 constructor <;> (dsimp[G5,G6];split_ifs <;> simp[c,b])
def K0 {b:O} (P:Vi b) (s a:O):O:=1-a^2-Vl P s a^2
def K4 {b:O} (P:Vi b) (s a:O):O:=-2*Vl P s a*Vm P s a
def Ki {b:O} (P:Vi b) (s a:O):O:=-2*(Vm P s a^2+Vl P s a*P.h2 s)
def Fv {b:O} (P:Vi b) (s:O):O:=∫ a in (-Vk)..Vk,(K5 P s a*K0 P s a-(1/2)*Kc P s a*K4 P s a) / (K0 P s a*√(K0 P s a))
def Fw {b:O} (P:Vi b) (s:O):O:=∫ a in (-Vk)..Vk,(Vm P s a*K0 P s a-(1/2)*Vl P s a*K4 P s a) / (K0 P s a*√(K0 P s a))
def D6 {f:O} (P:Vi f) (s:O):O:=∫ a in (-Vk)..Vk,
  let D:=K0 P s a;let d:=K4 P s a;let c:=Ki P s a;let J:=Kc P s a;let g:=K5 P s a;let b:=Kw P s a;((b*D-g*d-(1/2)*J*c)*D+(3/4)*J*d^2)/(D^2*√D)
def D7 {f:O} (P:Vi f) (s:O):O:=∫ a in (-Vk)..Vk,
  let D:=K0 P s a;let d:=K4 P s a;let c:=Ki P s a;let J:=Vl P s a;let g:=Vm P s a;let b:=P.h2 s;((b*D-g*d-(1/2)*J*c)*D+(3/4)*J*d^2)/(D^2*√D)
def F5 {a:O} (P:Vi a) (s:O):O:=if s<1-a/2 then -(Fv P s-Fv (P0 a) s) else 0
def F6 {a:O} (P:Vi a) (s:O):O:=if s<1-a/2 then -(Fw P s-Fw (P0 a) s) else 0
def Dx {a:O} (P:Vi a) (s:O):O:=if s<1-a/2 then -(D6 P s-D6 (P0 a) s) else 0
def Dy {a:O} (P:Vi a) (s:O):O:=if s<1-a/2 then -(D7 P s-D7 (P0 a) s) else 0
lemma An {b:O} (P:Vi b) {s:O} (q:s<=1-2*b\/1-b<=s) : F5 P s=0/\F6 P s=0/\Dx P s=0/\Dy P s=0:=by have w:=P.supp0 s q;have v:=P.supp1 s q;have t:=P.supp2 s q;have u:=P.supp3 s q;have f:∀ a,Vl P s a=Vl (P0 b) s a:=fun a=>(by simp[Vl,P0,w]);have c:∀ a,Vm P s a=Vm (P0 b) s a:=fun a=>(by simp[Vm,P0,v]);have p:∀ a,Kc P s a=Kc (P0 b) s a:=fun a=>(by simp[Kc,f,c]);have g:∀ a,K5 P s a=K5 (P0 b) s a:=fun a=>(by simp[K5,P0,f,c,t]);have k:∀ a,Kw P s a=Kw (P0 b) s a:=fun a=>(by simp[Kw,P0,f,c,t,u]);have r:∀ a,K0 P s a=K0 (P0 b) s a:=fun a=>(by simp[K0,f]);have d:∀ a,K4 P s a=K4 (P0 b) s a:=fun a=>(by simp[K4,f,c]);have h:∀ a,Ki P s a=Ki (P0 b) s a:=fun a=>(by simp[Ki,P0,f,c,t]);have n:Fv P s=Fv (P0 b) s:=(by dsimp[Fv];congr 1;ext a;rw[p,g,r,d]);have m:Fw P s=Fw (P0 b) s:=(by dsimp[Fw];congr 1;ext a;rw[f,c,r,d]);have j:D6 P s=D6 (P0 b) s:=(by dsimp[D6];congr 1;ext a;rw[p,g,k,r,d,h]);have i:D7 P s=D7 (P0 b) s:=(by dsimp[D7];congr 1;ext a;simp only[f,c,t,P0,r,d,h]);refine⟨?_,?_,?_,?_⟩ <;> (dsimp[F5,F6,Dx,Dy];split_ifs <;> simp[n,m,j,i])
lemma Vh (b d c a:O) {Ma f:O} (i:|b|<=Ma) (g:|a|<=f) :
  |b*c-d*a|<=Ma*|c-a|+f*|b-d|:=by
 have h:b*c-d*a=b*(c-a)+(b-d)*a:=(by ring);rw[h]
 calc
  |b*(c-a)+(b-d)*a|
  <=|b| *|c-a|+|b-d| *|a|:=(a4 _ _).trans (by rw[a3,a3])
  _<=Ma*|c-a|+f*|b-d|:=by nlinarith only[i,g,o (c-a),o (b-d)]
lemma Aq (d c a b:O) {Ma m:O} (p:0< m) (s:|c|<=Ma) (f:m<=|a|) (j:m<=|b|) :
  |d/a-c/b|<=|d-c|/m+Ma*|a-b|/m^2:=by
 have n:a≠0:=abs_pos.mp (l3 p f);have k:b≠0:=abs_pos.mp (l3 p j);have h:d/a-c/b=(d-c)/a+c*(b-a)/(a*b):=(by field_simp[n,k];ring);rw[h];have r:|(d-c)/a|<=|d-c|/m:=(by rw[Qn];exact d2 (o _) p f);have q:|c*(b-a)/(a*b)|<=Ma*|a-b|/m^2:=(by rw[Qn,a3,a3,Jw b a];have g:|c| *|a-b|<=Ma*|a-b|:=d4 s (o _);have i:m^2<=|a| *|b|:=(by nlinarith only[p,f,j]);exact l2 (d1 g (by positivity)) (d2 (Qj (l2 (o _) s) (o _)) (by positivity) i));exact (a4 _ _).trans (Q8 r q)
lemma Bk {a₁ a₂ m:O} (g:0< m) (f:m<=a₁) (d:m<=a₂) :
  |√a₁-√a₂|<=|a₁-a₂|/(2*√m):=by
 have a:0<√a₁+√a₂:=add_pos (sP (by linarith)) (sP (by linarith));have b:|√a₁-√a₂| *(√a₁+√a₂)=|a₁-a₂|:=(by rw[← Q5 a,← a3];congr 1;nlinarith only[s2 (by linarith:0<=a₁),s2 (by linarith:0<=a₂)]);have c:2*√m<=√a₁+√a₂:=(by linarith[s3 f,s3 d]);rw[Yh (by positivity:0<2*√m)];exact (d3 c (o _)).trans (le_of_eq b)
lemma B3 {m k b a i c j f g d:O} (v:0< m) (u:m<=1) (K:0<=k) (J:m<=b) (G:m<=a) (H:|b|<=8) (q:|a|<=8) (p:|c|<=8) (F:|j|<=4) (E:|f|<=4) (y:|g|<=6) (x:|d|<=6) (B:|b-a|<=8*k) (X:|i-c|<=10*k) (Y:|j-f|<=4*k) (W:|g-d|<=10*k) :
  |(g*b-(1/2)*j*i)/(b*√b) - (d*a-(1/2)*f*c)/(a*√a)|<=4000*k/(m^3*√m):=by
 have n:0<√m:=sP v;have s:√m<=1:=(s3 u).trans (by norm_num);have r:∀ {D:O},m<=D->m*√m<=|D*√D|:=fun {D} h=>(by rw[Q5 (Qi (by linarith) (sP (by linarith)))];exact Q9 h (s3 h) (s1 m) (by linarith));have t:|√a|<=3:=by rw[Q6 (s1 _)];exact (s3 (by linarith[(sA q).2]:a<=9)).trans (by norm_num)
 have z:|√b-√a|<=4*k/√m:=by
  calc
   |√b-√a|<=|b-a|/(2*√m):=Bk v J G
   _<=(8*k)/(2*√m):=d1 B (by positivity)
   _=4*k/√m:=by ring
 have w:|b*√b-a*√a|<=56*k/√m:=(by have U:=Vh b a (√b) (√a) H t;have T:24*k<=24*k/√m:=(by rw[Yh n];nlinarith only[K,s]);have Z:8*(4*k/√m)+24*k/√m=56*k/√m:=(by ring);nlinarith only[U,z,B,T,Z]);have S:|d*a-(1/2)*f*c|<=64:=(by have U:|d*a|<=48:=(by rw[a3];nlinarith only[x,q,o d,o a]);have T:|(1/2)*f*c|<=16:=(by rw[a3,a3,Q5 (by norm_num:(0:O)<1/2)];nlinarith only[E,p,o f,o c]);exact (Qm _ _).trans (by linarith));have R:|(g*b-(1/2)*j*i)-(d*a-(1/2)*f*c)|<=200*k:=(by have Q:(g*b-(1/2)*j*i)-(d*a-(1/2)*f*c) =(g*b-d*a)-(1/2)*(j*i-f*c):=(by ring);rw[Q];have U:=Vh g d b a y q;have T:=Vh j f i c F p;have h0:|(1/2)*(j*i-f*c)|<=36*k:=(by rw[a3,Q5 (by norm_num:(0:O)<1/2)];linarith);exact (Qm _ _).trans (by linarith));have A:=Aq (g*b-(1/2)*j*i) (d*a-(1/2)*f*c) (b*√b) (a*√a) (Qi v n) S (r J) (r G);have P:m^2<=1:=(by nlinarith only[v,u]);have N:m^3*√m<=m*√m:=d4 (by nlinarith only[v,u,P]) n.le;have M:200*k/(m*√m)<=200*k/(m^3*√m):=d2 (by positivity) (by positivity) N;have L:64*(56*k/√m)/(m*√m)^2=3584*k/(m^3*√m):=by rw[mul_pow,s2 v.le];field_simp[v.ne',n.ne'];ring
 calc
  _<=200*k/(m*√m)+64*(56*k/√m)/(m*√m)^2:=A.trans (Q8 (d1 R (by positivity)) (d1 (d3 w (by norm_num)) (by positivity)))
  _<=200*k/(m^3*√m)+3584*k/(m^3*√m):=by rw[L];exact Q8 M Qe
  _<=4000*k/(m^3*√m):=by rw[← add_div,div_le_div_iff_of_pos_right (by positivity)];linarith
lemma Av {m q b a d c n k g f s r j i:O} (M:0< m) (X:m<=1) (h4:0<=q) (hd:m<=b) (h9:m<=a) (K:|b|<=8) (v:|a|<=8) (H:|d|<=8) (u:|c|<=8) (Q:|n|<=12) (y:|k|<=12) (G:|g|<=4) (S:|f|<=4) (F:|s|<=6) (h0:|r|<=6) (x:|j|<=8) (P:|i|<=8) (Z:|b-a|<=8*q) (hv:|d-c|<=10*q) (hk:|n-k|<=20*q) (hx:|g-f|<=4*q) (hu:|s-r|<=10*q) (hj:|j-i|<=20*q) :
  |(((j*b-s*d-(1/2)*g*n)*b+(3/4)*g*d^2)/(b^2*√b)) - (((i*a-r*c-(1/2)*f*k)*a+(3/4)*f*c^2)/(a^2*√a))| <=10^6*q/(m^5*√m):=by
 have w:0<√m:=sP M;have A:√m<=1:=(s3 X).trans (by norm_num);have T:∀ {D:O},m<=D->m^2*√m<=|D^2*√D|:=fun {D} h=>(by rw[Q5 (Qi (Jk (by linarith)) (sP (by linarith)))];exact Q9 (by nlinarith only[M,h]) (s3 h) (s1 m) (by positivity));have B:|√a|<=3:=by rw[Q6 (s1 _)];exact (s3 (by linarith[(sA v).2]:a<=9)).trans (by norm_num)
 have h5:|√b-√a|<=4*q/√m:=by
  calc
   |√b-√a|<=|b-a|/(2*√m):=Bk M hd h9
   _<=(8*q)/(2*√m):=d1 Z (by positivity)
   _=4*q/√m:=by ring
 have Y:|b*√b-a*√a|<=56*q/√m:=(by have h1:=Vh b a (√b) (√a) K B;have h2:24*q<=24*q/√m:=(by rw[Yh w];nlinarith only[h4,A]);have h3:8*(4*q/√m)+24*q/√m=56*q/√m:=(by ring);nlinarith only[h1,h5,Z,h2,h3]);have N:|b^2*√b-a^2*√a|<=640*q/√m:=(by have E:b^2*√b-a^2*√a=b*(b*√b)-a*(a*√a):=(by ring);rw[E];have hb:|a*√a|<=24:=(by rw[a3];nlinarith only[v,B,o a,o (√a)]);have h1:=Vh b a (b*√b) (a*√a) K hb;have h2:192*q<=192*q/√m:=(by rw[Yh w];nlinarith only[h4,A]);have h3:8*(56*q/√m)+192*q/√m=640*q/√m:=(by ring);nlinarith only[h1,Y,Z,h2,h3]);let t:=j*b-s*d-(1/2)*g*n;let p:=i*a-r*c-(1/2)*f*k
 have he:∀ {J Js z D Ds L:O},|J|<=4->|Js|<=6->|z|<=8->|D|<=8->|Ds|<=8->|L|<=12 ->
   |z*D-Js*Ds-(1/2)*J*L|<=140:=fun {J Js z D Ds L} hJ ho h7 hD hp h8=>by
  have ha:|z*D|<=64:=(by rw[a3];nlinarith only[h7,hD,o z,o D]);have hb:|Js*Ds|<=48:=(by rw[a3];nlinarith only[ho,hp,o Js,o Ds]);have hc:|(1/2)*J*L|<=24:=(by rw[a3,a3,Q5 (by norm_num:(0:O)<1/2)];nlinarith only[hJ,h8,o J,o L]);exact (Qm _ _).trans (by linarith[Qm (z*D) (Js*Ds)])
 have hr:|t|<=140:=he G F x K H Q;have hq:|p|<=140:=he S h0 P v u y;have hy:|t-p|<=500*q:=(by have E:t-p=(j*b-i*a)-(s*d-r*c)-(1/2)*(g*n-f*k):=(by dsimp[t,p];ring);rw[E];have W:=Vh j i b a x v;have U:=Vh s r d c F u;have hw:=Vh g f n k G y;have hs:|(1/2)*(g*n-f*k)|<=70*q:=(by rw[a3,Q5 (by norm_num:(0:O)<1/2)];linarith);exact (Qm _ _).trans (by linarith[Qm (j*b-i*a) (s*d-r*c)]));have hn:|p*a+(3/4)*f*c^2|<=1400:=by have h1:|p*a|<=1120:=(by rw[a3];nlinarith only[hq,v,o p,o a]);have h2:|(3/4)*f*c^2|<=192:=(by rw[a3,a3,Q5 (by norm_num:(0:O)<3/4),Qq];nlinarith only[S,u,o f,o c]);exact (a4 _ _).trans (by linarith)
 have hi:|(t*b+(3/4)*g*d^2)-(p*a+(3/4)*f*c^2)|<=6000*q:=by
  have E:(t*b+(3/4)*g*d^2)-(p*a+(3/4)*f*c^2) =(t*b-p*a)+(3/4)*(g*d^2-f*c^2):=(by ring);rw[E];have W:=Vh t p b a hr v;have R:|c^2|<=64:=by rw[Qq];nlinarith only[u,o c]
  have hl:|d^2-c^2|<=160*q:=by
   have:d^2-c^2=d*d-c*c:=by ring
   rw[this];exact (Vh d c d c H u).trans (by linarith)
  have U:=Vh g f (d^2) (c^2) G R;have ht:|(3/4)*(g*d^2-f*c^2)|<=700*q:=(by rw[a3,Q5 (by norm_num:(0:O)<3/4)];linarith);exact (a4 _ _).trans (by linarith)
 have h6:=Aq (t*b+(3/4)*g*d^2) (p*a+(3/4)*f*c^2) (b^2*√b) (a^2*√a) (Qi (Qk M 2) w) hn (T hd) (T h9);have hf:m^5*√m<=m^2*√m:=(by have hh:m^2<=1:=(by nlinarith only[M,X]);have hg:m^3<=1:=(by nlinarith only[M,X,hh]);have:m^5<=m^2:=(by nlinarith only[M,hg,Qk M 2]);exact d4 this w.le);have W:6000*q/(m^2*√m)<=6000*q/(m^5*√m):=d2 (by positivity) (by positivity) hf;have U:1400*(640*q/√m)/(m^2*√m)^2=896000*q/(m^5*√m):=by rw[mul_pow,s2 M.le];field_simp[M.ne',w.ne'];ring
 calc
  _<=6000*q/(m^2*√m)+1400*(640*q/√m)/(m^2*√m)^2:=h6.trans (Q8 (d1 hi (by positivity)) (d1 (d3 N (by norm_num)) (by positivity)))
  _<=6000*q/(m^5*√m)+896000*q/(m^5*√m):=by rw[U];exact Q8 W Qe
  _<=10^6*q/(m^5*√m):=by rw[← add_div,div_le_div_iff_of_pos_right (by positivity)];linarith
lemma B6 {a b:O} {f:O->O} (A:∀ s∈Icc a b,DW f 0 (Icc a b) s) {x y:O} (r:x∈Icc a b) (q:y∈Icc a b):f x=f y:=by
 have d:∀ u v,u∈Icc a b->v∈Icc a b->u< v->f u=f v:=by
  intro u v m k i
  have h:l f (Icc u v):=fun t g =>
   ((A t ⟨l2 m.1 g.1,l2 g.2 k.2⟩).continuousWithinAt).mono (fun z p=>⟨l2 m.1 p.1,l2 p.2 k.2⟩)
  have j:∀ t∈Ioo u v,DA f 0 t:=fun t g =>
   (A t ⟨l2 m.1 g.1.le,l2 g.2.le k.2⟩).hasDerivAt (Q3 (l4 m.1 g.1) (l3 g.2 k.2))
  obtain⟨c,_,n⟩:=Jo f (fun _=>(0:O)) i h j;have w:f v-f u=0:=(div_eq_zero_iff.mp n.symm).resolve_right (Z0 (sQ i));linarith
 rcases Yp x y with hlt | rfl | hgt
 . exact d x y r q hlt
 . rfl
 . exact (d y x q r hgt).symm
lemma A5 {a b:O} (f:a<=b) {φ φ' g:O->O} (i:l φ (Icc a b)) (m:∀ x∈Ioo a b,DA φ (φ' x) x) (k:∀ x∈Ioo a b,φ' x<0) : ∫ s in φ b..φ a,g s=∫ j in a..b,(-φ' j)*g (φ j):=by
 rcases Jn f with rfl | hlt
 . simp
 have d:SA φ (Icc a b):=We (c0 a b) i (fun x q=>by rw[W6] at q;rw[(m x q).deriv];exact k x q);have r:φ b<φ a:=d (W4.mpr f) (W5.mpr f) hlt
 have p:φ '' Ioo a b=Ioo (φ b) (φ a):=by
  ext s;constructor
  .
   rintro ⟨j,c,rfl⟩
   exact⟨d (e c) (W5.mpr f) c.2,d (W4.mpr f) (e c) c.1⟩
  . intro n;obtain⟨j,c,rfl⟩:=Wh f i (e n);exact⟨j,⟨Y8 c.1 (fun h=>by subst h;exact V9 _ n.2),Y8 c.2 (fun h=>by subst h;exact V9 _ n.1)⟩,rfl⟩
 rw[i1 r.le,i1 f,ia,ia,← p,integral_image_eq_integral_abs_deriv_smul Q0 (fun j c=>(Dw (m j c))) (d.injOn.mono e)];exact Zm Q0 fun j c=>by rw[smul_eq_mul,Y9 (k j c)]
lemma Ai {a b:O} (k:a<=b) {φ φ' g:O->O} (c:l φ (Icc a b)) (i:∀ x∈Ioo a b,DA φ (φ' x) x) (f:∀ x∈Ioo a b,0<φ' x) : ∫ d in φ a..φ b,g d=∫ m in a..b,φ' m*g (φ m):=by
 have h:=A5 (φ:=fun x=>-φ x) (φ':=fun x=>-φ' x) (g:=fun t=>g (-t))
  k c.neg (fun x j=>(i x j).neg) (fun x j=>by linarith[f x j])
 have n:∫ d in -φ b..-φ a,g (-d)=∫ d in φ a..φ b,g d:=(by rw[intervalIntegral.integral_comp_neg];simp);rw[n] at h;simpa using h
lemma As {f:O->O} (g:l f (Icc 0 1)) : IntervalIntegrable (fun a=>f a/√(a*(1-a))) volume 0 1:=by rw[j0 (by norm_num)];obtain⟨B,h⟩:=(Ec Q2) g;have d:Integrable (fun a:O=>1/√(a*(1-a))) (volume.restrict (Ioo 0 1)):=(j0 (by norm_num)).mp K3;refine (d.const_mul B).mono' ((((g.mono e).aestronglyMeasurable Q0).mul d.aestronglyMeasurable).congr (Jt fun a=>by change f a*(1/√(a*(1-a)))=f a/√(a*(1-a));ring)) ?_;change ∀ᵐ a ∂volume.restrict (Ioo (0:O) 1),‖f a/√(a*(1-a))‖<=B*(1/√(a*(1-a)));rw[ib Q0];refine Jt fun a c=>?_;have b:0<√(a*(1-a)):=sP (Qi c.1 (sQ c.2));rw[Qr,Qt b.le,Y4];exact d1 (h a (e c)) b.le
lemma Ak {f:O->O} {C:O} (b:l f (Icc 0 1)) (g:∀ a∈Ioo (0:O) 1,|f a|<=C) :
  |∫ a in (0:O)..1,f a/√(a*(1-a))|<=π*C:=by
 have i:=As b;have h:IntervalIntegrable (fun a:O=>C*(1/√(a*(1-a)))) volume 0 1:=K3.const_mul C
 calc
  |∫ a in (0:O)..1,f a/√(a*(1-a))|
  <=∫ a in (0:O)..1,|f a/√(a*(1-a))|:=intervalIntegral.abs_integral_le_integral_abs (by norm_num)
  _<=∫ a in (0:O)..1,C*(1/√(a*(1-a))):=by
    rw[i1 (by norm_num),i1 (by norm_num),ia,ia]
    refine setIntegral_mono_on ((j0 (by norm_num)).mp i.abs) ((j0 (by norm_num)).mp h)
     Q0 fun a d=>?_
    have c:0<√(a*(1-a)):=sP (Qi d.1 (sQ d.2));rw[Qn,Q5 c,Y4];exact d1 (g a d) c.le
  _=π*C:=by rw[i3,A4];ring
lemma Ar {n:O} {P:Vi n} {i s a:O} (f:P.Bounded i) (p:i<=1/40) (m:s∈Icc (1/2) 1) (j:|a|<=1) :
  |Vl P s a|<=2/\|Vm P s a|<=2/\|Kc P s a|<=4/\|K5 P s a|<=6/\|Kw P s a|<=8:=by
 have b:i<=1:=(by linarith);have c:|s|<=1:=(by rw[Q5 (by linarith[m.1])];exact m.2);have h:|Vl P s a|<=2:=(by dsimp[Vl];exact (a4 _ _).trans (by rw[a3];nlinarith only[c,j,(f s).1,b,o s,o a]));have d:|Vm P s a|<=2:=(by dsimp[Vm];exact (a4 _ _).trans (by linarith[(f s).2.1]));have t:|Kc P s a|<=4:=(by dsimp[Kc];rw[a3,Qo];nlinarith only[h,d,o (Vl P s a),o (Vm P s a)]);have k:|K5 P s a|<=6:=(by dsimp[K5];rw[Qo];exact (a4 _ _).trans (by rw[Qq,a3];nlinarith only[d,h,(f s).2.2.1,b,o (Vm P s a),o (Vl P s a),o (P.h2 s)]));have g:|Kw P s a|<=8:=(by dsimp[Kw];rw[Qo];have r:|3*Vm P s a*P.h2 s|<=6:=(by rw[a3,a3,Q5 (by norm_num:(0:O)<3)];nlinarith only[d,(f s).2.2.1,b,o (Vm P s a),o (P.h2 s)]);have q:|Vl P s a*P.h3 s|<=2:=(by rw[a3];nlinarith only[h,(f s).2.2.2,b,o (Vl P s a),o (P.h3 s)]);exact (a4 _ _).trans (by linarith));exact⟨h,d,t,k,g⟩
lemma Hq {A:O} {f c:Vi A} {d s b a:O} (n:f.Bounded (1/40)) (g:c.Bounded (1/40)) (p:f.Dist c d) (v:s∈Icc (1/2) 1) (j:|b|<=1) (i:|a|<=1) :
  let h:=|b-a|+d
  |Vl f s b-Vl c s a|<=h/\|Vm f s b-Vm c s a|<=h /\
  |Kc f s b-Kc c s a|<=4*h/\|K5 f s b-K5 c s a|<=10*h /\
  |Kw f s b-Kw c s a|<=20*h:=by
 intro h;have u:=Ar n Qe v j;have z:=Ar g Qe v i;have x:|Vl f s b-Vl c s a|<=h:=(by rw[show Vl f s b-Vl c s a=s*(b-a)+(f.h0 s-c.h0 s) by dsimp[Vl];ring];have w:|s|<=1:=(by rw[Q5 (by linarith[v.1])];exact v.2);exact (a4 _ _).trans (by rw[a3];nlinarith only[w,(p s).1,o s,o (b-a)]));have r:|Vm f s b-Vm c s a|<=h:=(by rw[show Vm f s b-Vm c s a=(b-a)+(f.h1 s-c.h1 s) by dsimp[Vm];ring];exact (a4 _ _).trans (Q8 Qe (p s).2.1));have y:|Kc f s b-Kc c s a|<=4*h:=(by rw[show Kc f s b-Kc c s a=-(Vl f s b*Vm f s b-Vl c s a*Vm c s a) by dsimp[Kc];ring,Qo];exact (Vh (Vl f s b) (Vl c s a) (Vm f s b) (Vm c s a) u.1 z.2.1).trans (by linarith));have k:d<=h:=(by dsimp[h];linarith[o (b-a)]);have q:0<=h:=(by dsimp[h];linarith[o (b-a),l2 (o _) (p s).1]);have t:|K5 f s b-K5 c s a|<=10*h:=(by rw[show K5 f s b-K5 c s a=-((Vm f s b*Vm f s b-Vm c s a*Vm c s a) + (Vl f s b*f.h2 s-Vl c s a*c.h2 s)) by dsimp[K5];ring,Qo];have h1:=Vh (Vm f s b) (Vm c s a) (Vm f s b) (Vm c s a) u.2.1 z.2.1;have h2:=Vh (Vl f s b) (Vl c s a) (f.h2 s) (c.h2 s) u.1 (l2 (g s).2.2.1 (by norm_num:(1/40:O)<=1));exact (a4 _ _).trans (by linarith[(p s).2.2.1,k,q]));have m:|Kw f s b-Kw c s a|<=20*h:=(by rw[show Kw f s b-Kw c s a=-(3*(Vm f s b*f.h2 s-Vm c s a*c.h2 s) + (Vl f s b*f.h3 s-Vl c s a*c.h3 s)) by dsimp[Kw];ring,Qo];have h1:=Vh (Vm f s b) (Vm c s a) (f.h2 s) (c.h2 s) u.2.1 (l2 (g s).2.2.1 (by norm_num:(1/40:O)<=1));have h2:=Vh (Vl f s b) (Vl c s a) (f.h3 s) (c.h3 s) u.1 (l2 (g s).2.2.2 (by norm_num:(1/40:O)<=1));have B:|3*(Vm f s b*f.h2 s-Vm c s a*c.h2 s)|<=3*(2*d+h):=(by rw[a3,Q5 (by norm_num:(0:O)<3)];linarith[(p s).2.2.1]);exact (a4 _ _).trans (by linarith[(p s).2.2.2,k,q]));exact⟨x,r,y,t,m⟩
lemma H2 {q:O} {P:Vi q} {i s b a:O} (g:P.Bounded i) (f:i<=1/40) (r:s∈Icc (1/2) 1) (j:b∈Icc (1/2) 1) (d:|a|<=1) :
  |Vq P s b a|<=8/\|A6 P s b a|<=8/\|Ay P s b a|<=12:=by
 have h:=Gf g s b;have p:=Ar g f r d;have n:=Ar g f j d;have m:|a+Km P s b|<=2:=(a4 _ _).trans (by linarith[h.1]);have k:|Vl P b a+Vl P s a|<=4:=(a4 _ _).trans (by linarith[n.1,p.1]);have c:i<=1:=(by linarith);refine⟨?_,?_,?_⟩
 . dsimp[Vq];rw[a3];nlinarith only[m,k,o (a+Km P s b),o (Vl P b a+Vl P s a)]
 . dsimp[A6];have t:|Kv P s b*(Vl P b a+Vl P s a)|<=4:=(by rw[a3];nlinarith only[h.2.1,c,k,o (Kv P s b),o (Vl P b a+Vl P s a)]);have h2:|(a+Km P s b)*Vm P s a|<=4:=(by rw[a3];nlinarith only[m,p.2.1,o (a+Km P s b),o (Vm P s a)]);exact (a4 _ _).trans (by linarith)
 . dsimp[Ay];have t:|Ag P s b*(Vl P b a+Vl P s a)|<=4:=(by rw[a3];nlinarith only[h.2.2,c,k,o (Ag P s b),o (Vl P b a+Vl P s a)]);have h2:|2*Kv P s b*Vm P s a|<=4:=(by rw[a3,a3,Yc];nlinarith only[h.2.1,c,p.2.1,o (Kv P s b),o (Vm P s a)]);have u:|(a+Km P s b)*P.h2 s|<=2:=(by rw[a3];nlinarith only[m,(g s).2.2.1,c,o (a+Km P s b),o (P.h2 s)]);exact (a4 _ _).trans (Q8 (a4 _ _) Qe) |>.trans (by linarith)
lemma Kr {B:O} {P:Vi B} {A s c b:O} (x:P.Bounded A) (u:A<=1/40) (y:s∈Icc (1/2) 1) (r:c∈Icc (1/2) 1) (t:3/5<=|b|) (n:|b|<=1) :
  |K1 P s c b|<=10/\|K2 P s c b|<=10 /\
  |Do P s c b|<=1000/\|Dp P s c b|<=1000 /\
  |Db P s c b|<=50000/\|Dc P s c b|<=50000:=by
 have j:=Ar x u y n;have p:=H2 x u y r n;have h:1/4<=Vq P s c b:=Vp x (by linarith) y.1 r.1 t;have k:1/2<=√(Vq P s c b):=(by rw[show (1/2:O)=√(1/4) by norm_num];exact s3 h);have d:0< Vq P s c b:=(by linarith);have a:0<√(Vq P s c b):=(by linarith);have z:1/8<=Vq P s c b*√(Vq P s c b):=(by nlinarith only[h,k]);have F:1/32<=Vq P s c b^2*√(Vq P s c b):=by nlinarith only[h,z]
 have w:∀ {J g:O},|J|<=4->|g|<=6 ->
   |(g*Vq P s c b-(1/2)*J*A6 P s c b)/(Vq P s c b*√(Vq P s c b))|<=1000:=by
  intro J g m i;rw[Qn,Q5 (Qi d a),J3 (Qi d a)];have E:|g*Vq P s c b|<=48:=(by rw[a3];nlinarith only[i,p.1,o g,o (Vq P s c b)]);have D:|(1/2)*J*A6 P s c b|<=16:=(by rw[a3,a3,Q5 (by norm_num:(0:O)<1/2)];nlinarith only[m,p.2.1,o J,o (A6 P s c b)]);exact (Qm _ _).trans (by linarith)
 have v:∀ {J g f:O},|J|<=4->|g|<=6->|f|<=8 ->
   |((f*Vq P s c b-g*A6 P s c b-(1/2)*J*Ay P s c b)*Vq P s c b + (3/4)*J*A6 P s c b^2)/(Vq P s c b^2*√(Vq P s c b))|<=50000:=by
  intro J g f m i q;rw[Qn,Q5 (Qi (Jk d) a),J3 (Qi (Jk d) a)];have E:|f*Vq P s c b|<=64:=(by rw[a3];nlinarith only[q,p.1,o f,o (Vq P s c b)]);have D:|g*A6 P s c b|<=48:=(by rw[a3];nlinarith only[i,p.2.1,o g,o (A6 P s c b)]);have H:|(1/2)*J*Ay P s c b|<=24:=(by rw[a3,a3,Q5 (by norm_num:(0:O)<1/2)];nlinarith only[m,p.2.2,o J,o (Ay P s c b)]);have G:|f*Vq P s c b-g*A6 P s c b-(1/2)*J*Ay P s c b|<=140:=(Qm _ _).trans (by linarith[Qm (f*Vq P s c b) (g*A6 P s c b)]);have L:|(f*Vq P s c b-g*A6 P s c b-(1/2)*J*Ay P s c b)*Vq P s c b|<=1120:=(by rw[a3];nlinarith only[G,p.1,o (Vq P s c b),o (f*Vq P s c b-g*A6 P s c b-(1/2)*J*Ay P s c b)]);have K:|(3/4)*J*A6 P s c b^2|<=192:=(by rw[a3,a3,Q5 (by norm_num:(0:O)<3/4),Qq];nlinarith only[m,p.2.1,o J,o (A6 P s c b)]);exact (a4 _ _).trans (by linarith)
 refine⟨?_,?_,w j.2.2.1 j.2.2.2.1,w (by linarith[j.1]) (by linarith[j.2.1]),v j.2.2.1 j.2.2.2.1 j.2.2.2.2,v (by linarith[j.1]) (by linarith[j.2.1]) (l2 (x s).2.2.1 (by linarith))⟩
 . dsimp[K1];rw[Qn,Q5 a,J3 a];linarith[j.2.2.1]
 . dsimp[K2];rw[Qn,Q5 a,J3 a];linarith[j.1]
lemma G7 {δ:O} {f c:Vi δ} {d s g b a:O} (k:f.Bounded (1/40)) (j:c.Bounded (1/40)) (R:f.Dist c d) (N:s∈Icc (1/2) 1) (y:g∈Icc (1/2) 1) (A:3/5<=|b|) (m:|b|<=1) (z:3/5<=|a|) (i:|a|<=1) :
  let q:=|b-a|+d
  |K1 f s g b-K1 c s g a|<=200*q/\|K2 f s g b-K2 c s g a|<=200*q /\
  |Do f s g b-Do c s g a|<=10^6*q/\|Dp f s g b-Dp c s g a|<=10^6*q /\
  |Db f s g b-Db c s g a|<=10^10*q/\|Dc f s g b-Dc c s g a|<=10^10*q:=by
 intro q;have t:0<=q:=Z6 (o _) (l2 (o _) (R s).1);have G:=Ar k Qe N m;have x:=Ar j Qe N i;have X:=Ar j Qe y i;have v:=Hq k j R N m i;have Y:=Hq k j R y m i;have u:=H2 k Qe N y m;have r:=H2 j Qe N y i;have p:1/4<=Vq f s g b:=Vp k (by norm_num) N.1 y.1 A;have n:1/4<=Vq c s g a:=Vp j (by norm_num) N.1 y.1 z;have F:=Gf k s g;have E:=M7 R s g;have Q:|b+Km f s g|<=2:=(a4 _ _).trans (by linarith[F.1]);have P:|Vl c g a+Vl c s a|<=4:=(a4 _ _).trans (by linarith[X.1,x.1]);have h3:|(b+Km f s g)-(a+Km c s g)|<=q:=(by rw[show (b+Km f s g)-(a+Km c s g)=(b-a)+(Km f s g-Km c s g) by ring];exact (a4 _ _).trans (Q8 Qe E.1));have h0:|(Vl f g b+Vl f s b)-(Vl c g a+Vl c s a)|<=2*q:=(by rw[show (Vl f g b+Vl f s b)-(Vl c g a+Vl c s a) =(Vl f g b-Vl c g a)+(Vl f s b-Vl c s a) by ring];exact (a4 _ _).trans (by linarith[Y.1,v.1]));have D:|Vq f s g b-Vq c s g a|<=8*q:=(Vh (b+Km f s g) (a+Km c s g) (Vl f g b+Vl f s b) (Vl c g a+Vl c s a) Q P).trans (by linarith);have T:d<=q:=(by dsimp[q];linarith[o (b-a)]);have w:|A6 f s g b-A6 c s g a|<=10*q:=by rw[show A6 f s g b-A6 c s g a =(Kv f s g*(Vl f g b+Vl f s b)-Kv c s g*(Vl c g a+Vl c s a)) + ((b+Km f s g)*Vm f s b-(a+Km c s g)*Vm c s a) by dsimp[A6];ring];have M:=Vh (Kv f s g) (Kv c s g) (Vl f g b+Vl f s b) (Vl c g a+Vl c s a) (l2 F.2.1 (by norm_num:(1/40:O)<=1)) P;have L:=Vh (b+Km f s g) (a+Km c s g) (Vm f s b) (Vm c s a) Q x.2.1;exact (a4 _ _).trans (by linarith[M,L,E.2.1,v.2.1])
 have B:|Ay f s g b-Ay c s g a|<=20*q:=by
  rw[show Ay f s g b-Ay c s g a =(Ag f s g*(Vl f g b+Vl f s b)-Ag c s g*(Vl c g a+Vl c s a)) + 2*(Kv f s g*Vm f s b-Kv c s g*Vm c s a) + ((b+Km f s g)*f.h2 s-(a+Km c s g)*c.h2 s) by dsimp[Ay];ring];have M:=Vh (Ag f s g) (Ag c s g) (Vl f g b+Vl f s b) (Vl c g a+Vl c s a) (l2 F.2.2 (by norm_num:(1/40:O)<=1)) P;have L:=Vh (Kv f s g) (Kv c s g) (Vm f s b) (Vm c s a) (l2 F.2.1 (by norm_num:(1/40:O)<=1)) x.2.1
  have Z:=Vh (b+Km f s g) (a+Km c s g) (f.h2 s) (c.h2 s)
   Q (l2 (j s).2.2.1 (by norm_num:(1/40:O)<=1))
  have S:|2*(Kv f s g*Vm f s b-Kv c s g*Vm c s a)|<=6*q:=(by rw[a3,Yc];linarith[L,E.2.1,v.2.1]);exact (a4 _ _).trans (Q8 (a4 _ _) Qe) |>.trans (by linarith[M,S,Z,E.2.2,(R s).2.2.1])
 have K:|√(Vq f s g b)-√(Vq c s g a)|<=8*q:=(by have h:=Bk (by norm_num:(0:O)<1/4) p n;rw[show 2*√(1/4:O)=1 by norm_num,div_one] at h;exact h.trans D);have J:1/2<=|√(Vq f s g b)|:=(by rw[Q6 (s1 _),show (1/2:O)=√(1/4) by norm_num];exact s3 p);have H:1/2<=|√(Vq c s g a)|:=(by rw[Q6 (s1 _),show (1/2:O)=√(1/4) by norm_num];exact s3 n);have W:4000*q/((1/4:O)^3*√(1/4))<=10^6*q:=(by rw[show √(1/4:O)=1/2 by norm_num,show 4000*q/((1/4:O)^3*(1/2))=512000*q by ring];linarith[t]);have U:10^6*q/((1/4:O)^5*√(1/4))<=10^10*q:=(by rw[show √(1/4:O)=1/2 by norm_num,show 10^6*q/((1/4:O)^5*(1/2))=2048*10^6*q by ring];linarith[t]);refine⟨?_,?_,?_,?_,?_,?_⟩
 . dsimp[K1];refine (Aq _ _ _ _ (by norm_num) x.2.2.1 J H).trans ?_;have h1:|Kc f s b-Kc c s a|/(1/2:O)=2*|Kc f s b-Kc c s a|:=(by ring);have h2:4*|√(Vq f s g b)-√(Vq c s g a)|/(1/2:O)^2=16*|√(Vq f s g b)-√(Vq c s g a)|:=(by ring);linarith[v.2.2.1,K,t]
 . dsimp[K2];refine (Aq _ _ _ _ (by norm_num) x.1 J H).trans ?_;have h1:|Vl f s b-Vl c s a|/(1/2:O)=2*|Vl f s b-Vl c s a|:=(by ring);have h2:2*|√(Vq f s g b)-√(Vq c s g a)|/(1/2:O)^2=8*|√(Vq f s g b)-√(Vq c s g a)|:=(by ring);linarith[v.1,K,t]
 . exact (B3 (by norm_num) (by norm_num) t p n u.1 r.1 r.2.1 G.2.2.1 x.2.2.1 G.2.2.2.1 x.2.2.2.1 D w v.2.2.1 v.2.2.2.1).trans W
 . exact (B3 (by norm_num) (by norm_num) t p n u.1 r.1 r.2.1 (by linarith[G.1]) (by linarith[x.1]) (by linarith[G.2.1]) (by linarith[x.2.1]) D w (by linarith[v.1]) (by linarith[v.2.1])).trans W
 . exact (Av (by norm_num) (by norm_num) t p n u.1 r.1 u.2.1 r.2.1 u.2.2 r.2.2 G.2.2.1 x.2.2.1 G.2.2.2.1 x.2.2.2.1 G.2.2.2.2 x.2.2.2.2 D w B v.2.2.1 v.2.2.2.1 v.2.2.2.2).trans U
 . exact (Av (by norm_num) (by norm_num) t p n u.1 r.1 u.2.1 r.2.1 u.2.2 r.2.2 (by linarith[G.1]) (by linarith[x.1]) (by linarith[G.2.1]) (by linarith[x.2.1]) (l2 (k s).2.2.1 (by norm_num)) (l2 (j s).2.2.1 (by norm_num)) D w B (by linarith[v.1]) (by linarith[v.2.1]) (by linarith[(R s).2.2.1,T])).trans U
lemma M4 {δ:O} {f c:Vi δ} {d s b a k j r₁ i r₂ g R:O} (u:f.Bounded (1/40)) (t:c.Bounded (1/40)) (hD:f.Dist c d) (z:s∈Icc (1/2) 1) (y:b∈Icc (3/5) 1) (x:a∈Icc (3/5) 1) (w:k∈Icc (3/5) 1) (v:j∈Icc (3/5) 1) (h3:0<=R) (B:|i|<=R) (A:|g|<=R) :
  let p:=|b-a|+|k-j|+d
  |(Ky f s b k r₁ r₂).1-(Ky c s a j i g).1| <=4000*(|r₁-i|+|r₂-g|)+10^12*R*p /\
  |(Ky f s b k r₁ r₂).2-(Ky c s a j i g).2| <=4000*(|r₁-i|+|r₂-g|)+10^12*R*p:=by
 intro p;have T:(3:O)<π:=pi_gt_three;have h0:π<4:=pi_lt_four;have Z:3/1000<=|π*K8 f s b k|:=(by have h:=B0 u Qe z.1 z.2 y.1 y.2 w.1 w.2;rw[a3,Q5 Z2,Y9 (by linarith)];nlinarith only[h,T]);have Y:3/1000<=|π*K8 c s a j|:=(by have h:=B0 t Qe z.1 z.2 x.1 x.2 v.1 v.2;rw[a3,Q5 Z2,Y9 (by linarith)];nlinarith only[h,T]);have G:3/5<=|-b|/\|-b|<=1:=(by rw[Qo,Q5 (by linarith[y.1])];exact y);have F:3/5<=|-a|/\|-a|<=1:=(by rw[Qo,Q5 (by linarith[x.1])];exact x);have E:3/5<=|k|/\|k|<=1:=(by rw[Q5 (by linarith[w.1])];exact w);have D:3/5<=|j|/\|j|<=1:=(by rw[Q5 (by linarith[v.1])];exact v);have Q:=Kr u Qe z z G.1 G.2;have N:=Kr u Qe z z E.1 E.2;have P:=Kr t Qe z z F.1 F.2;have M:=Kr t Qe z z D.1 D.2;have H:=G7 u t hD z z G.1 G.2 F.1 F.2;have K:=G7 u t hD z z E.1 E.2 D.1 D.2;have h4:|-b - -a|=|b-a|:=(by rw[show -b - -a=-(b-a) by ring,Qo]);rw[h4] at H;have S:|π*K8 f s b k-π*K8 c s a j|<=40000*p:=by rw[← mul_sub,a3,Q5 Z2];have hE:|K8 f s b k-K8 c s a j|<=10000*p:=(by rw[show K8 f s b k-K8 c s a j =(K1 f s s (-b)*K2 f s s k-K1 c s s (-a)*K2 c s s j) - (K1 f s s k*K2 f s s (-b)-K1 c s s j*K2 c s s (-a)) by dsimp[K8];ring];have X:=Vh (K1 f s s (-b)) (K1 c s s (-a)) (K2 f s s k) (K2 c s s j) Q.1 M.2.1;have W:=Vh (K1 f s s k) (K1 c s s j) (K2 f s s (-b)) (K2 c s s (-a)) N.1 P.2.1;dsimp only at H K;have J:0<=d:=l2 (o _) (hD s).1;exact (Qm _ _).trans (by dsimp[p];linarith[X,W,H.1,H.2.1,K.1,K.2.1,o (b-a),o (k-j),J]));nlinarith only[h0,hE,o (K8 f s b k-K8 c s a j)]
 have L:∀ {r n q m:O},|r|<=10->|n|<=10->|q|<=10->|m|<=10 ->
   |r-n|<=200*p->|q-m|<=200*p ->
   |(r*r₁+q*r₂)/(π*K8 f s b k) - (n*i+m*g)/(π*K8 c s a j)| <=4000*(|r₁-i|+|r₂-g|)+10^12*R*p:=by
  intro r n q m hb ha h9 h8 h6 h5;have hc:|n*i+m*g|<=20*R:=(a4 _ _).trans (by rw[a3,a3];nlinarith only[ha,h8,B,A,o n,o m,o i,o g]);have h7:|(r*r₁+q*r₂)-(n*i+m*g)|<=10*(|r₁-i|+|r₂-g|)+400*R*p:=(by rw[show (r*r₁+q*r₂)-(n*i+m*g)=(r*r₁-n*i)+(q*r₂-m*g) by ring];have X:=Vh r n r₁ i hb B;have W:=Vh q m r₂ g h9 A;exact (a4 _ _).trans (by nlinarith only[X,W,h6,h5,h3]));have U:=Aq (r*r₁+q*r₂) (n*i+m*g) (π*K8 f s b k) (π*K8 c s a j) (by norm_num:(0:O)<3/1000) hc Z Y;have J:0<=p:=Z6 (Z6 (o _) (o _)) (l2 (o _) (hD s).1);have h1:|r*r₁+q*r₂-(n*i+m*g)|/(3/1000:O) =(1000/3)*|r*r₁+q*r₂-(n*i+m*g)|:=(by ring);have h2:20*R*|π*K8 f s b k-π*K8 c s a j|/(3/1000:O)^2 =(20*10^6/9)*R*|π*K8 f s b k-π*K8 c s a j|:=(by ring);rw[h1,h2] at U;nlinarith only[U,h7,S,h3,J,o (r₁-i),o (r₂-g)]
 constructor
 . have h1:=L N.2.1 M.2.1 (by rw[Qo];exact N.1) (by rw[Qo];exact M.1) (by linarith[K.2.1,o (b-a)]) (by rw[show -K1 f s s k - -K1 c s s j=-(K1 f s s k-K1 c s s j) by ring,Qo];linarith[K.1,o (b-a)]);simpa[Ky,sub_eq_add_neg,neg_mul] using h1
 . have h2:=L (by rw[Qo];exact Q.2.1) (by rw[Qo];exact P.2.1) Q.1 P.1 (by rw[show -K2 f s s (-b) - -K2 c s s (-a)=-(K2 f s s (-b)-K2 c s s (-a)) by ring,Qo];linarith[H.2.1,o (k-j)]) (by linarith[H.1,o (k-j)]);simpa[Ky] using h2
lemma Ae {g:O} (P:Vi g) : Continuous (fun p:O × O=>Km P p.1 p.2) /\Continuous (fun p:O × O=>Kv P p.1 p.2) /\Continuous (fun p:O × O=>Ag P p.1 p.2):=by
 have c:∀ (F:O × O->O->O),Continuous (fun q:(O × O) × O=>F q.1 q.2) ->Continuous (fun p:O × O=>∫ u in (0:O)..1,F p u):=fun F f=>by
  refine Yi.mpr fun d=>?_
  obtain⟨B,i⟩:=(Ec ((isCompact_closedBall d 1).prod (Q2 (a:=(0:O)) (b:=1)))) (Co f);simp_rw[i1 (by norm_num:(0:O)<=1)]
  refine continuousAt_of_dominated (bound:=fun _=>B) (Jt fun p=>(f.comp (cK.prodMk Wc)).aestronglyMeasurable)
   ?_ (integrableOn_const (by simp))
   (Jt fun u=>(f.comp (Wc.prodMk cK)).continuousAt)
  filter_upwards [Metric.closedBall_mem_nhds d Wz] with p hp
  change ∀ᵐ u ∂volume.restrict (Ioc (0:O) 1),‖F p u‖<=B;rw[ib Q1];exact Jt fun u h=>i (p,u) ⟨hp,i0 h⟩
 refine⟨c _ ?_,c _ ?_,c _ ?_⟩
 . exact P.cont1.comp (Z3.fst.add (Z4.mul (Z3.snd.sub Z3.fst)))
 . exact (Q7 Z4).mul (P.cont2.comp (Z3.fst.add (Z4.mul (Z3.snd.sub Z3.fst))))
 . exact ((Q7 Z4).pow 2).mul (P.cont3.comp (Z3.fst.add (Z4.mul (Z3.snd.sub Z3.fst))))
lemma Vu {A:O} {w:Type*} [TopologicalSpace w] (P:Vi A) {S:Set w} {ft fσ fξ:w->O} (n:l ft S) (q:l fσ S) (h:l fξ S) (j:∀ a∈S,0< Vq P (ft a) (fσ a) (fξ a)) : l (fun a=>K1 P (ft a) (fσ a) (fξ a)) S /\l (fun a=>K2 P (ft a) (fσ a) (fξ a)) S /\l (fun a=>Do P (ft a) (fσ a) (fξ a)) S /\l (fun a=>Dp P (ft a) (fσ a) (fξ a)) S /\l (fun a=>Db P (ft a) (fσ a) (fξ a)) S /\l (fun a=>Dc P (ft a) (fσ a) (fξ a)) S:=by have y:=Ae P;have x:l (fun a=>(ft a,fσ a)) S:=n.prodMk q;have z:l (fun a=>Km P (ft a) (fσ a)) S:=(Cc y.1) x;have u:l (fun a=>Kv P (ft a) (fσ a)) S:=(Cc y.2.1) x;have t:l (fun a=>Ag P (ft a) (fσ a)) S:=(Cc y.2.2) x;have m:l (fun a=>Vl P (ft a) (fξ a)) S:=(n.mul h).add ((Cc P.cont0) n);have k:l (fun a=>Vl P (fσ a) (fξ a)) S:=(q.mul h).add ((Cc P.cont0) q);have f:l (fun a=>Vm P (ft a) (fξ a)) S:=h.add ((Cc P.cont1) n);have v:l (fun a=>Kc P (ft a) (fξ a)) S:=m.neg.mul f;have s:l (fun a=>K5 P (ft a) (fξ a)) S:=((f.pow 2).add (m.mul ((Cc P.cont2) n))).neg;have r:l (fun a=>Kw P (ft a) (fξ a)) S:=(((kM f).mul ((Cc P.cont2) n)).add (m.mul ((Cc P.cont3) n))).neg;have c:l (fun a=>Vq P (ft a) (fσ a) (fξ a)) S:=(h.add z).mul (k.add m);have i:l (fun a=>A6 P (ft a) (fσ a) (fξ a)) S:=(u.mul (k.add m)).add ((h.add z).mul f);have p:l (fun a=>Ay P (ft a) (fσ a) (fξ a)) S:=((t.mul (k.add m)).add ((kM u).mul f)).add ((h.add z).mul ((Cc P.cont2) n));have g:∀ a∈S,Vq P (ft a) (fσ a) (fξ a)≠0:=fun a d=>Z0 (j a d);have b:∀ a∈S,√(Vq P (ft a) (fσ a) (fξ a))≠0:=fun a d=>Z0 (sP (j a d));refine⟨v.div c.sqrt b,m.div c.sqrt b,((s.mul c).sub ((kM v).mul i)).div (c.mul c.sqrt) (fun a d=>J0 (g a d) (b a d)),((f.mul c).sub ((kM m).mul i)).div (c.mul c.sqrt) (fun a d=>J0 (g a d) (b a d)),((((r.mul c).sub (s.mul i)).sub ((kM v).mul p)).mul c |>.add ((kM v).mul (i.pow 2))).div ((c.pow 2).mul c.sqrt) (fun a d=>J0 (J1 2 (g a d)) (b a d)),((((((Cc P.cont2) n).mul c).sub (f.mul i)).sub ((kM m).mul p)).mul c |>.add ((kM m).mul (i.pow 2))).div ((c.pow 2).mul c.sqrt) (fun a d=>J0 (J1 2 (g a d)) (b a d))⟩
lemma At {W:O} {P:Vi W} {s d x y k j:O} (hP:P.Bounded (1/40)) (Z:s∈Icc (3/4) 1) (J:d∈Icc (3/4) 1) (Y:x∈Icc (3/5) 1) (X:y∈Icc (3/5) 1) : DA (fun t=>Gh P t d x y k j) (Au P s d x y k j) s /\DA (fun t=>H0 P t d x y k j) (Bv P s d x y k j) s /\DA (fun t=>Au P t d x y k j) (Fc P s d x y k j) s /\DA (fun t=>Bv P t d x y k j) (H6 P s d x y k j) s:=by
 let S:Set (O × O):=Icc (s-1/8) (s+1/8)×ˢIcc (0:O) 1;have f:∀ p∈S,∀ N:O,3/5<=|N|->0< Vq P (p.1+p.2*(d-p.1)) d N:=fun p E N Q=>(by have R:1/2<=p.1:=(by linarith[Z.1,E.1.1]);have T:1/2<=p.1+p.2*(d-p.1):=(by rw[show p.1+p.2*(d-p.1)=(1-p.2)*p.1+p.2*d by ring];nlinarith only[R,J.1,E.2.1,E.2.2]);linarith[Vp (s:=p.1+p.2*(d-p.1)) (σ:=d) hP (by norm_num) T (by linarith[J.1]) Q]);have z:3/5<=|-x|:=(by rw[Qo,Q5 (by linarith[Y.1])];exact Y.1);have v:3/5<=|y|:=(by rw[Q5 (by linarith[X.1])];exact X.1);have K:l (fun p:O × O=>p.1+p.2*(d-p.1)) S:=(Co (by fun_prop:Continuous _));have q:=Vu P K kC kC (fun p E=>f p E (-x) z);have n:=Vu P K kC kC (fun p E=>f p E y v);have g:∀ {F Fs:O->O->O},l (fun p:O × O=>F p.1 p.2) S ->l (fun p:O × O=>Fs p.1 p.2) S ->(∀ t∈Ioo (s-1/8) (s+1/8),∀ c∈Ioo (0:O) 1,DA (fun u=>F u c) (Fs t c) t) ->DA (fun t=>∫ c in (0:O)..1,F t c/√(c*(1-c))) (∫ c in (0:O)..1,Fs s c/√(c*(1-c))) s:=(by intro F Fs U A L;obtain⟨M,hM⟩:=(Ec (Q2.prod Q2)) A;have h:=Vw (a:=0) (b:=1) (s₀:=s) (δ:=1/8) (by norm_num) (by norm_num) (w:=fun c=>1/√(c*(1-c))) (F:=F) (Fs:=Fs) (M:=M) (fun c i=>by positivity) K3 (fun t r=>U.comp (kP kI) fun c i=>⟨e r,i⟩) (A.comp (kP kI) fun c i=>⟨⟨by linarith,by linarith⟩,i⟩) (fun t r c i=>by simpa[n2] using hM (t,c) ⟨e r,e i⟩) L;have D:(fun t=>∫ c in (0:O)..1,F t c*(1/√(c*(1-c)))) =fun t=>∫ c in (0:O)..1,F t c/√(c*(1-c)):=(by ext t;congr 1;ext c;ring);have B:(∫ c in (0:O)..1,Fs s c*(1/√(c*(1-c)))) =∫ c in (0:O)..1,Fs s c/√(c*(1-c)):=(by congr 1;ext c;ring);rwa[D,B] at h);have m:∀ t c:O,DA (fun u=>u+c*(d-u)) (1-c) t:=fun t c=>(by have h:=(W7 t).add (((W7 t).const_sub d).const_mul c);exact (show (1:O)+c*(-1)=1-c by ring)▸h);refine⟨?_,?_,?_,?_⟩
 . exact g (F:=fun t c=>(Df P (t+c*(d-t)) d x y k j).1) (Fs:=fun t c=>(1-c)*(Ah P (t+c*(d-t)) d x y k j).1) ((q.1.mul kC).add (n.1.mul kC)).neg ((Co (Q7 Z4)).mul ((q.2.2.1.mul kC).add (n.2.2.1.mul kC)).neg) fun t r c i=>by have H:=(Hb P (f (t,c) ⟨e r,e i⟩ (-x) z)).comp t (m t c);have G:=(Hb P (f (t,c) ⟨e r,e i⟩ y v)).comp t (m t c);exact (show -(Do P (t+c*(d-t)) d (-x)*(1-c)*k+Do P (t+c*(d-t)) d y*(1-c)*j) =(1-c)*(Ah P (t+c*(d-t)) d x y k j).1 by dsimp[Ah];ring)▸((H.mul_const k).add (G.mul_const j)).neg
 . exact g (F:=fun t c=>(Df P (t+c*(d-t)) d x y k j).2) (Fs:=fun t c=>(1-c)*(Ah P (t+c*(d-t)) d x y k j).2) ((q.2.1.mul kC).add (n.2.1.mul kC)).neg ((Co (Q7 Z4)).mul ((q.2.2.2.1.mul kC).add (n.2.2.2.1.mul kC)).neg) fun t r c i=>by have H:=(Hc P (f (t,c) ⟨e r,e i⟩ (-x) z)).comp t (m t c);have G:=(Hc P (f (t,c) ⟨e r,e i⟩ y v)).comp t (m t c);exact (show -(Dp P (t+c*(d-t)) d (-x)*(1-c)*k+Dp P (t+c*(d-t)) d y*(1-c)*j) =(1-c)*(Ah P (t+c*(d-t)) d x y k j).2 by dsimp[Ah];ring)▸((H.mul_const k).add (G.mul_const j)).neg
 . exact g (F:=fun t c=>(1-c)*(Ah P (t+c*(d-t)) d x y k j).1) (Fs:=fun t c=>(1-c)^2*(Aj P (t+c*(d-t)) d x y k j).1) ((Co (Q7 Z4)).mul ((q.2.2.1.mul kC).add (n.2.2.1.mul kC)).neg) ((Co ((Q7 Z4).pow 2)).mul ((q.2.2.2.2.1.mul kC).add (n.2.2.2.2.1.mul kC)).neg) fun t r c i=>by have H:=(Gy P (f (t,c) ⟨e r,e i⟩ (-x) z)).comp t (m t c);have G:=(Gy P (f (t,c) ⟨e r,e i⟩ y v)).comp t (m t c);exact (show (1-c)*-(Db P (t+c*(d-t)) d (-x)*(1-c)*k+Db P (t+c*(d-t)) d y*(1-c)*j) =(1-c)^2*(Aj P (t+c*(d-t)) d x y k j).1 by dsimp[Aj];ring)▸(((H.mul_const k).add (G.mul_const j)).neg).const_mul (1-c)
 . exact g (F:=fun t c=>(1-c)*(Ah P (t+c*(d-t)) d x y k j).2) (Fs:=fun t c=>(1-c)^2*(Aj P (t+c*(d-t)) d x y k j).2) ((Co (Q7 Z4)).mul ((q.2.2.2.1.mul kC).add (n.2.2.2.1.mul kC)).neg) ((Co ((Q7 Z4).pow 2)).mul ((q.2.2.2.2.2.mul kC).add (n.2.2.2.2.2.mul kC)).neg) fun t r c i=>by have H:=(Gz P (f (t,c) ⟨e r,e i⟩ (-x) z)).comp t (m t c);have G:=(Gz P (f (t,c) ⟨e r,e i⟩ y v)).comp t (m t c);exact (show (1-c)*-(Dc P (t+c*(d-t)) d (-x)*(1-c)*k+Dc P (t+c*(d-t)) d y*(1-c)*j) =(1-c)^2*(Aj P (t+c*(d-t)) d x y k j).2 by dsimp[Aj];ring)▸(((H.mul_const k).add (G.mul_const j)).neg).const_mul (1-c)
lemma B9 {δ:O} {k w:Vi δ} {d s q j t r x f n c m:O} (g:k.Bounded (1/40)) (A:w.Bounded (1/40)) (hD:k.Dist w d) (hs:s∈Icc (1/2) 1) (z:q∈Icc (1/2) 1) (h7:j∈Icc (3/5) 1) (h6:t∈Icc (3/5) 1) (h5:r∈Icc (3/5) 1) (h4:x∈Icc (3/5) 1) (hk:|f|<=1) (hj:|n|<=1) (hi:|c|<=1) (hh:|m|<=1) :
  let Δ:=|j-t|+|r-x|+|f-n|+|c-m|+d
  |Au k s q j r f c|<=8000/\|Bv k s q j r f c|<=8000 /\
  |Au k s q j r f c-Au w s q t x n m|<=10^7*Δ /\
  |Bv k s q j r f c-Bv w s q t x n m|<=10^7*Δ /\
  |Fc k s q j r f c-Fc w s q t x n m|<=10^11*Δ /\
  |H6 k s q j r f c-H6 w s q t x n m|<=10^11*Δ:=by
 intro Δ;have h8:π<4:=pi_lt_four;have hv:0<=Δ:=(by have:0<=d:=l2 (o _) (hD s).1;positivity);have y:∀ i∈Icc (0:O) 1,s+i*(q-s)∈Icc (1/2) 1:=fun i p=>(by rw[show s+i*(q-s)=(1-i)*s+i*q by ring];exact⟨by nlinarith only[hs.1,z.1,p.1,p.2],by nlinarith only[hs.2,z.2,p.1,p.2]⟩);have v:3/5<=|-j|/\|-j|<=1:=(by rw[Qo,Q5 (by linarith[h7.1])];exact h7);have F:3/5<=|-t|/\|-t|<=1:=(by rw[Qo,Q5 (by linarith[h6.1])];exact h6);have u:3/5<=|r|/\|r|<=1:=(by rw[Q5 (by linarith[h5.1])];exact h5);have E:3/5<=|x|/\|x|<=1:=(by rw[Q5 (by linarith[h4.1])];exact h4);have hf:|-j - -t|=|j-t|:=(by rw[show -j - -t=-(j-t) by ring,Qo]);have hg:l (fun i:O=>s+i*(q-s)) (Icc 0 1):=(Co (by fun_prop:Continuous _));have X:=Vu k hg kC kC (fun i p=>by linarith[Vp g (by norm_num) (y i p).1 z.1 v.1]);have W:=Vu k hg kC kC (fun i p=>by linarith[Vp g (by norm_num) (y i p).1 z.1 u.1]);have U:=Vu w hg kC kC (fun i p=>by linarith[Vp A (by norm_num) (y i p).1 z.1 F.1]);have T:=Vu w hg kC kC (fun i p=>by linarith[Vp A (by norm_num) (y i p).1 z.1 E.1])
 have D:∀ {h3 h0:O->O} {C:O},0<=C->l h3 (Icc 0 1)->l h0 (Icc 0 1) ->(∀ i∈Ioo (0:O) 1,|h3 i-h0 i|<=C) ->
   |(∫ i in (0:O)..1,h3 i/√(i*(1-i)))-(∫ i in (0:O)..1,h0 i/√(i*(1-i)))|<=4*C:=by
  intro h3 h0 C hC R h2 ho;rw[← i5 (As R) (As h2)];simp_rw[← sub_div];have h:=Ak (R.sub h2) ho;dsimp only[Pi.sub_apply] at h;nlinarith only[h,h8,hC]
 have N:∀ {a b:O},|a|<=1000->|b|<=1000->|-(a*f+b*c)|<=2000:=fun {a b} ha hb=>by rw[Qo];exact (a4 _ _).trans (by rw[a3,a3];nlinarith only[ha,hb,hk,hi,o a,o b,o f,o c])
 have B:∀ {M L K Q J P:O},0<=M->0<=L->|K|<=M->|J|<=M ->
   |K-Q|<=L*(|j-t|+d)->|J-P|<=L*(|r-x|+d) ->
   |-(K*f+J*c) - -(Q*n+P*m)|<=(M+2*L)*Δ:=by
  intro M L K Q J P hM hL hu hr hq hp;rw[show -(K*f+J*c) - -(Q*n+P*m)=-((K*f-Q*n)+(J*c-P*m)) by ring,Qo];have R:=Vh K Q f n hu hj;have h2:=Vh J P c m hr hh;have:0<=d:=l2 (o _) (hD s).1;exact (a4 _ _).trans (by nlinarith only[R,h2,hq,hp,hM,hL,this,o (j-t),o (r-x),o (f-n),o (c-m)])
 have Z:l (fun i=>(1-i)*(Ah k (s+i*(q-s)) q j r f c).1) (Icc 0 1):=(Co (Q7 Wc)).mul ((X.2.2.1.mul kC).add (W.2.2.1.mul kC)).neg;have Y:l (fun i=>(1-i)*(Ah k (s+i*(q-s)) q j r f c).2) (Icc 0 1):=(Co (Q7 Wc)).mul ((X.2.2.2.1.mul kC).add (W.2.2.2.1.mul kC)).neg;have hm:l (fun i=>(1-i)*(Ah w (s+i*(q-s)) q t x n m).1) (Icc 0 1):=(Co (Q7 Wc)).mul ((U.2.2.1.mul kC).add (T.2.2.1.mul kC)).neg;have hl:l (fun i=>(1-i)*(Ah w (s+i*(q-s)) q t x n m).2) (Icc 0 1):=(Co (Q7 Wc)).mul ((U.2.2.2.1.mul kC).add (T.2.2.2.1.mul kC)).neg;have he:l (fun i=>(1-i)^2*(Aj k (s+i*(q-s)) q j r f c).1) (Icc 0 1):=(Co ((Q7 Wc).pow 2)).mul ((X.2.2.2.2.1.mul kC).add (W.2.2.2.2.1.mul kC)).neg;have hd:l (fun i=>(1-i)^2*(Aj k (s+i*(q-s)) q j r f c).2) (Icc 0 1):=(Co ((Q7 Wc).pow 2)).mul ((X.2.2.2.2.2.mul kC).add (W.2.2.2.2.2.mul kC)).neg;have hc:l (fun i=>(1-i)^2*(Aj w (s+i*(q-s)) q t x n m).1) (Icc 0 1):=(Co ((Q7 Wc).pow 2)).mul ((U.2.2.2.2.1.mul kC).add (T.2.2.2.2.1.mul kC)).neg;have h9:l (fun i=>(1-i)^2*(Aj w (s+i*(q-s)) q t x n m).2) (Icc 0 1):=(Co ((Q7 Wc).pow 2)).mul ((U.2.2.2.2.2.mul kC).add (T.2.2.2.2.2.mul kC)).neg;refine⟨?_,?_,?_,?_,?_,?_⟩
 . dsimp[Au];have h:=Ak (C:=2000) Z fun i p=>(by have G:=y i (e p);rw[a3,Q5 (sQ p.2)];dsimp[Ah];have R:=N (Kr g Qe G z v.1 v.2).2.2.1 (Kr g Qe G z u.1 u.2).2.2.1;nlinarith only[p.1,R,o (-(Do k (s+i*(q-s)) q (-j)*f+Do k (s+i*(q-s)) q r*c))]);nlinarith only[h,h8]
 . dsimp[Bv];have h:=Ak (C:=2000) Y fun i p=>(by have G:=y i (e p);rw[a3,Q5 (sQ p.2)];dsimp[Ah];have R:=N (Kr g Qe G z v.1 v.2).2.2.2.1 (Kr g Qe G z u.1 u.2).2.2.2.1;nlinarith only[p.1,R,o (-(Dp k (s+i*(q-s)) q (-j)*f+Dp k (s+i*(q-s)) q r*c))]);nlinarith only[h,h8]
 . dsimp[Au];refine (D (C:=(1000+2*10^6)*Δ) (by positivity) Z hm fun i p=>?_).trans (by linarith);have G:=y i (e p);have H:=G7 g A hD G z v.1 v.2 F.1 F.2;rw[hf] at H;have S:=G7 g A hD G z u.1 u.2 E.1 E.2;rw[← mul_sub,a3,Q5 (sQ p.2)];dsimp[Ah];have R:=B (by norm_num) (by norm_num) (Kr g Qe G z v.1 v.2).2.2.1 (Kr g Qe G z u.1 u.2).2.2.1 H.2.2.1 S.2.2.1;nlinarith only[p.1,R,o (-(Do k (s+i*(q-s)) q (-j)*f+Do k (s+i*(q-s)) q r*c) - -(Do w (s+i*(q-s)) q (-t)*n+Do w (s+i*(q-s)) q x*m))]
 . dsimp[Bv];refine (D (C:=(1000+2*10^6)*Δ) (by positivity) Y hl fun i p=>?_).trans (by linarith);have G:=y i (e p);have H:=G7 g A hD G z v.1 v.2 F.1 F.2;rw[hf] at H;have S:=G7 g A hD G z u.1 u.2 E.1 E.2;rw[← mul_sub,a3,Q5 (sQ p.2)];dsimp[Ah];have R:=B (by norm_num) (by norm_num) (Kr g Qe G z v.1 v.2).2.2.2.1 (Kr g Qe G z u.1 u.2).2.2.2.1 H.2.2.2.1 S.2.2.2.1;nlinarith only[p.1,R,o (-(Dp k (s+i*(q-s)) q (-j)*f+Dp k (s+i*(q-s)) q r*c) - -(Dp w (s+i*(q-s)) q (-t)*n+Dp w (s+i*(q-s)) q x*m))]
 . dsimp[Fc];refine (D (C:=(50000+2*10^10)*Δ) (by positivity) he hc fun i p=>?_).trans (by linarith);have G:=y i (e p);have H:=G7 g A hD G z v.1 v.2 F.1 F.2;rw[hf] at H;have S:=G7 g A hD G z u.1 u.2 E.1 E.2;rw[← mul_sub,a3,Q6 (q0 _)];dsimp[Aj];have R:=B (by norm_num) (by norm_num) (Kr g Qe G z v.1 v.2).2.2.2.2.1 (Kr g Qe G z u.1 u.2).2.2.2.2.1 H.2.2.2.2.1 S.2.2.2.2.1;have hn:(1-i)^2<=1:=(by nlinarith only[p.1,p.2]);nlinarith only[hn,R,o (-(Db k (s+i*(q-s)) q (-j)*f+Db k (s+i*(q-s)) q r*c) - -(Db w (s+i*(q-s)) q (-t)*n+Db w (s+i*(q-s)) q x*m))]
 . dsimp[H6];refine (D (C:=(50000+2*10^10)*Δ) (by positivity) hd h9 fun i p=>?_).trans (by linarith);have G:=y i (e p);have H:=G7 g A hD G z v.1 v.2 F.1 F.2;rw[hf] at H;have S:=G7 g A hD G z u.1 u.2 E.1 E.2;rw[← mul_sub,a3,Q6 (q0 _)];dsimp[Aj];have R:=B (by norm_num) (by norm_num) (Kr g Qe G z v.1 v.2).2.2.2.2.2 (Kr g Qe G z u.1 u.2).2.2.2.2.2 H.2.2.2.2.2 S.2.2.2.2.2;have hn:(1-i)^2<=1:=(by nlinarith only[p.1,p.2]);nlinarith only[hn,R,o (-(Dc k (s+i*(q-s)) q (-j)*f+Dc k (s+i*(q-s)) q r*c) - -(Dc w (s+i*(q-s)) q (-t)*n+Dc w (s+i*(q-s)) q x*m))]
lemma Br {n:O} (P:Vi n) (s d x y j i c b:O) : Au P.neg s d y x i j=Au P s d x y j i /\Bv P.neg s d y x i j=-Bv P s d x y j i /\(Ky P.neg s y x c (-b)).1=(Ky P s x y c b).2 /\(Ky P.neg s y x c (-b)).2=(Ky P s x y c b).1:=by
 have a:=fun m=>Aw P s s m;have k:K8 P.neg s y x=K8 P s x y:=(by dsimp[K8];have h:=(a y).2.2.2.2.2.2.2.1;have f:=(a (-x)).2.2.2.2.2.2.2.1;rw[Jf] at f;have p:=(a y).2.2.2.2.2.2.2.2.1;have g:=(a (-x)).2.2.2.2.2.2.2.2.1;rw[Jf] at g;rw[h,f,p,g];ring);refine⟨?_,?_,?_,?_⟩
 . dsimp[Au,Ah];congr 1;ext τ;have h:=(Aw P (s+τ*(d-s)) d y).2.2.2.2.2.2.2.2.2.1;have f:=(Aw P (s+τ*(d-s)) d (-x)).2.2.2.2.2.2.2.2.2.1;rw[Jf] at f;rw[h,f];ring
 . dsimp[Bv,Ah];rw[← i8];congr 1;ext τ;have h:=(Aw P (s+τ*(d-s)) d y).2.2.2.2.2.2.2.2.2.2;have f:=(Aw P (s+τ*(d-s)) d (-x)).2.2.2.2.2.2.2.2.2.2;rw[Jf] at f;rw[h,f];ring
 . dsimp[Ky];rw[k];have f:=(a (-x)).2.2.2.2.2.2.2.1;rw[Jf] at f;have g:=(a (-x)).2.2.2.2.2.2.2.2.1;rw[Jf] at g;rw[f,g];ring
 . dsimp[Ky];rw[k];rw[(a y).2.2.2.2.2.2.2.1,(a y).2.2.2.2.2.2.2.2.1];ring
lemma Bc {y:O} {P:Vi y} {η:O} (hf:0< y) (h9:y<=1/6) (hP:P.Bounded η) (he:η<=y/16) : (∀ s:O,1/4<=s->DA (G5 P) (F5 P s) s/\DA (G6 P) (F6 P s) s /\DA (F5 P) (Dx P s) s/\DA (F6 P) (Dy P s) s) /\(∀ s:O,G5 P.neg s=G5 P s/\G6 P.neg s=-G6 P s /\F5 P.neg s=F5 P s/\F6 P.neg s=-F6 P s /\Dx P.neg s=Dx P s/\Dy P.neg s=-Dy P s):=by
 have hj:(P0 y).Bounded η:=fun t=>by have h8:0<=η:=l2 (o _) (hP 0).1;simp[P0,h8]
 have U:∀ (Q:Vi y),Q.Bounded η->∀ s:O,1/4<=s->s<1-y/2 ->DA (Bj Q) (Fv Q s) s/\DA (D5 Q) (Fw Q s) s /\DA (Fv Q) (D6 Q s) s/\DA (Fw Q) (D7 Q s) s:=by
  intro Q hQ s h6 G;let r:O:=min (1/8) ((1-y/2-s)/2);have hr:0< r:=Y6 (by norm_num) (by linarith);let K:Set (O × O):=Icc (s-r) (s+r)×ˢIcc (-Vk) Vk;have q:∀ p∈K,0< K0 Q p.1 p.2:=fun p z=>by have hh:0<=p.1:=(by linarith[z.1.1,Qa (1/8:O) ((1-y/2-s)/2)]);have hg:p.1<=1-y/2:=(by linarith[z.1.2,Qb (1/8:O) ((1-y/2-s)/2)]);dsimp[K0];linarith[Du hf h9 hQ he hh hg z.2]
  have A:∀ t c:O,DA (fun u=>K0 Q u c) (K4 Q t c) t:=fun t c =>
   (show -((2:ℕ)*Vl Q t c^(2-1)*Vm Q t c)=K4 Q t c by dsimp[K4];norm_num) ▸ (((A8 Q t c).pow 2).const_sub (1-c^2))
  have N:∀ t c:O,DA (fun u=>K4 Q u c) (Ki Q t c) t:=fun t c=>(by have h:=(((A8 Q t c).mul (B8 Q t c)).const_mul (-2));have h2:-2*(Vm Q t c*Vm Q t c+Vl Q t c*Q.h2 t)=Ki Q t c:=(by dsimp[Ki];ring);rw[h2] at h;exact h.congr_of_eventuallyEq (Jt fun u=>by dsimp[K4];ring));have k:Continuous (fun p:O × O=>Vl Q p.1 p.2):=(Z3.mul Z4).add (Q.cont0.comp Z3);have j:Continuous (fun p:O × O=>Vm Q p.1 p.2):=Z4.add (Q.cont1.comp Z3);have L:Continuous (fun p:O × O=>Kc Q p.1 p.2):=k.neg.mul j;have R:Continuous (fun p:O × O=>K5 Q p.1 p.2):=((j.pow 2).add (k.mul (Q.cont2.comp Z3))).neg;have Y:Continuous (fun p:O × O=>Kw Q p.1 p.2):=(((kU j).mul (Q.cont2.comp Z3)).add (k.mul (Q.cont3.comp Z3))).neg;have d:Continuous (fun p:O × O=>K0 Q p.1 p.2):=(Q7 (Z4.pow 2)).sub (k.pow 2);have m:Continuous (fun p:O × O=>K4 Q p.1 p.2):=(kU k).mul j;have T:Continuous (fun p:O × O=>Ki Q p.1 p.2):=kU ((j.pow 2).add (k.mul (Q.cont2.comp Z3)));have E:∀ p∈K,K0 Q p.1 p.2≠0:=fun p z=>Z0 (q p z);have i:∀ p∈K,√(K0 Q p.1 p.2)≠0:=fun p z=>Z0 (sP (q p z));have f:∀ {F Fs:O->O->O},l (fun p:O × O=>F p.1 p.2) K ->l (fun p:O × O=>Fs p.1 p.2) K ->(∀ t∈Ioo (s-r) (s+r),∀ c∈Ioo (-Vk) Vk,DA (fun u=>F u c) (Fs t c) t) ->DA (fun t=>∫ c in (-Vk)..Vk,F t c) (∫ c in (-Vk)..Vk,Fs s c) s:=(by intro F Fs hk h4 hb;obtain⟨M,hM⟩:=(Ec (Q2.prod Q2)) h4;have hi:-Vk<=Vk:=(by dsimp[Vk];linarith[show (0:O)<=1/√2 by positivity]);simpa using Vw (a:=-Vk) (b:=Vk) (s₀:=s) (δ:=r) hi hr (w:=fun _=>(1:O)) (F:=F) (Fs:=Fs) (M:=M) (fun _ _=>Wy) j1 (fun t x=>hk.comp (kP kI) fun c v=>⟨e x,v⟩) (h4.comp (kP kI) fun c v=>⟨⟨by linarith,by linarith⟩,v⟩) (fun t x c v=>by simpa[n2] using hM (t,c) ⟨e x,e v⟩) hb);refine⟨?_,?_,?_,?_⟩
  . exact f (F:=fun t c=>Kc Q t c/√(K0 Q t c)) ((Co L).div (Co d.sqrt) i) ((Co ((R.mul d).sub ((kU L).mul m))).div (Co (d.mul d.sqrt)) (fun p z=>J0 (E p z) (i p z))) (fun t x c v=>Bx (J:=fun u=>Kc Q u c) (Js:=fun u=>K5 Q u c) (Q:=fun u=>K0 Q u c) (Qs:=fun u=>K4 Q u c) (F3 Q t c) (A t c) (q (t,c) ⟨e x,e v⟩))
  . exact f (F:=fun t c=>Vl Q t c/√(K0 Q t c)) ((Co k).div (Co d.sqrt) i) ((Co ((j.mul d).sub ((kU k).mul m))).div (Co (d.mul d.sqrt)) (fun p z=>J0 (E p z) (i p z))) (fun t x c v=>Bx (J:=fun u=>Vl Q u c) (Js:=fun u=>Vm Q u c) (Q:=fun u=>K0 Q u c) (Qs:=fun u=>K4 Q u c) (A8 Q t c) (A t c) (q (t,c) ⟨e x,e v⟩))
  . exact f ((Co ((R.mul d).sub ((kU L).mul m))).div (Co (d.mul d.sqrt)) (fun p z=>J0 (E p z) (i p z))) ((Co ((((Y.mul d).sub (R.mul m)).sub ((kU L).mul T)).mul d |>.add ((kU L).mul (m.pow 2)))).div (Co ((d.pow 2).mul d.sqrt)) (fun p z=>J0 (J1 2 (E p z)) (i p z))) (fun t x c v=>Az (J:=fun u=>Kc Q u c) (Js:=fun u=>K5 Q u c) (Jss:=fun u=>Kw Q u c) (Q:=fun u=>K0 Q u c) (Qs:=fun u=>K4 Q u c) (Qss:=fun u=>Ki Q u c) (F3 Q t c) (Gg Q t c) (A t c) (N t c) (q (t,c) ⟨e x,e v⟩))
  . exact f ((Co ((j.mul d).sub ((kU k).mul m))).div (Co (d.mul d.sqrt)) (fun p z=>J0 (E p z) (i p z))) ((Co (((((Q.cont2.comp Z3).mul d).sub (j.mul m)).sub ((kU k).mul T)).mul d |>.add ((kU k).mul (m.pow 2)))).div (Co ((d.pow 2).mul d.sqrt)) (fun p z=>J0 (J1 2 (E p z)) (i p z))) (fun t x c v=>Az (J:=fun u=>Vl Q u c) (Js:=fun u=>Vm Q u c) (Jss:=Q.h2) (Q:=fun u=>K0 Q u c) (Qs:=fun u=>K4 Q u c) (Qss:=fun u=>Ki Q u c) (A8 Q t c) (B8 Q t c) (A t c) (N t c) (q (t,c) ⟨e x,e v⟩))
 constructor
 .
  intro s h6
  by_cases G:s<1-y/2
  .
   have H:Iio (1-y/2)∈𝓝 s:=Qy G;have h1:=U P hP s h6 G;have h0:=U (P0 y) hj s h6 G;refine⟨?_,?_,?_,?_⟩
   . rw[show F5 P s=-(Fv P s-Fv (P0 y) s) by simp[F5,G]];exact ((h1.1.sub h0.1).neg).congr_of_eventuallyEq (by filter_upwards [H] with t x;dsimp[G5];rw[if_pos (Ya.mp x)])
   . rw[show F6 P s=-(Fw P s-Fw (P0 y) s) by simp[F6,G]];exact ((h1.2.1.sub h0.2.1).neg).congr_of_eventuallyEq (by filter_upwards [H] with t x;dsimp[G6];rw[if_pos (Ya.mp x)])
   . rw[show Dx P s=-(D6 P s-D6 (P0 y) s) by simp[Dx,G]];exact ((h1.2.2.1.sub h0.2.2.1).neg).congr_of_eventuallyEq (by filter_upwards [H] with t x;dsimp[F5];rw[if_pos (Ya.mp x)])
   . rw[show Dy P s=-(D7 P s-D7 (P0 y) s) by simp[Dy,G]];exact ((h1.2.2.2.sub h0.2.2.2).neg).congr_of_eventuallyEq (by filter_upwards [H] with t x;dsimp[F6];rw[if_pos (Ya.mp x)])
  .
   push Not at G;have ha:1-y< s:=(by linarith);have H:Ioi (1-y)∈𝓝 s:=Qz ha;have hz:=An P (Zg ha.le);refine⟨?_,?_,?_,?_⟩
   . rw[hz.1];exact (hasDerivAt_const s (0:O)).congr_of_eventuallyEq (by filter_upwards [H] with t x;exact (Dv P (Zg x.le)).1)
   . rw[hz.2.1];exact (hasDerivAt_const s (0:O)).congr_of_eventuallyEq (by filter_upwards [H] with t x;exact (Dv P (Zg x.le)).2)
   . rw[hz.2.2.1];exact (hasDerivAt_const s (0:O)).congr_of_eventuallyEq (by filter_upwards [H] with t x;exact (An P (Zg x.le)).1)
   . rw[hz.2.2.2];exact (hasDerivAt_const s (0:O)).congr_of_eventuallyEq (by filter_upwards [H] with t x;exact (An P (Zg x.le)).2.1)
 .
  intro s;have D:∀ (g:O->O),∫ c in (-Vk)..Vk,g (-c)=∫ c in (-Vk)..Vk,g c:=fun g=>by simp[intervalIntegral.integral_comp_neg]
  have W:∀ (Q:Vi y),Bj Q.neg s=Bj Q s/\D5 Q.neg s=-D5 Q s /\Fv Q.neg s=Fv Q s/\Fw Q.neg s=-Fw Q s /\D6 Q.neg s=D6 Q s/\D7 Q.neg s=-D7 Q s:=fun Q=>by
   have X:∀ c,Vl Q.neg s (-c)=-Vl Q s c:=fun c=>(by dsimp[Vl,Vi.neg];ring);have S:∀ c,Vm Q.neg s (-c)=-Vm Q s c:=fun c=>(by dsimp[Vm,Vi.neg];ring);have hJ:∀ c,Kc Q.neg s (-c)=Kc Q s c:=fun c=>(by dsimp[Kc];rw[X,S];ring);have hd:∀ c,K5 Q.neg s (-c)=K5 Q s c:=fun c=>(by dsimp[K5];rw[X,S];change -((-Vm Q s c)^2+-Vl Q s c*-Q.h2 s)=_;ring);have hc:∀ c,Kw Q.neg s (-c)=Kw Q s c:=fun c=>(by dsimp[Kw];rw[X,S];change -(3*-Vm Q s c*-Q.h2 s+-Vl Q s c*-Q.h3 s)=_;ring);have hD:∀ c,K0 Q.neg s (-c)=K0 Q s c:=fun c=>(by dsimp[K0];rw[X];ring);have Z:∀ c,K4 Q.neg s (-c)=K4 Q s c:=fun c=>(by dsimp[K4];rw[X,S];ring);have h5:∀ c,Ki Q.neg s (-c)=Ki Q s c:=fun c=>(by dsimp[Ki];rw[X,S];change -2*((-Vm Q s c)^2+-Vl Q s c*-Q.h2 s)=_;ring);refine⟨?_,?_,?_,?_,?_,?_⟩
   . dsimp[Bj];rw[← D (fun c=>Kc Q.neg s c/√(1-c^2-Vl Q.neg s c^2))];congr 1;ext c;rw[hJ,X];ring_nf
   . dsimp[D5];rw[← D (fun c=>Vl Q.neg s c/√(1-c^2-Vl Q.neg s c^2)),← i8];congr 1;ext c;rw[X];ring_nf
   . dsimp[Fv];rw[← D (fun c=>(K5 Q.neg s c*K0 Q.neg s c-1/2*Kc Q.neg s c*K4 Q.neg s c)/(K0 Q.neg s c*√(K0 Q.neg s c)))];congr 1;ext c;rw[hJ,hd,hD,Z]
   . dsimp[Fw];rw[← D (fun c=>(Vm Q.neg s c*K0 Q.neg s c-1/2*Vl Q.neg s c*K4 Q.neg s c)/(K0 Q.neg s c*√(K0 Q.neg s c))),← i8];congr 1;ext c;rw[X,S,hD,Z];ring
   . dsimp[D6];rw[← D (fun c=>((Kw Q.neg s c*K0 Q.neg s c-K5 Q.neg s c*K4 Q.neg s c-1/2*Kc Q.neg s c*Ki Q.neg s c)*K0 Q.neg s c+3/4*Kc Q.neg s c*K4 Q.neg s c^2)/(K0 Q.neg s c^2*√(K0 Q.neg s c)))];congr 1;ext c;rw[hJ,hd,hc,hD,Z,h5]
   . dsimp[D7];rw[← D (fun c=>((Q.neg.h2 s*K0 Q.neg s c-Vm Q.neg s c*K4 Q.neg s c-1/2*Vl Q.neg s c*Ki Q.neg s c)*K0 Q.neg s c+3/4*Vl Q.neg s c*K4 Q.neg s c^2)/(K0 Q.neg s c^2*√(K0 Q.neg s c))),← i8];congr 1;ext c;rw[X,S,hD,Z,h5];dsimp[Vi.neg];ring
  have n:=W P;have B:=W (P0 y);have h7:(P0 y).neg=P0 y:=(by dsimp[P0,Vi.neg];congr 1 <;> (ext t;simp));rw[h7] at B
  refine⟨?_,?_,?_,?_,?_,?_⟩ <;> (dsimp[G5,G6,F5,F6,Dx,Dy];split_ifs <;>
    linarith[n.1,n.2.1,n.2.2.1,n.2.2.2.1,n.2.2.2.2.1,n.2.2.2.2.2,B.2.1,B.2.2.2.1,B.2.2.2.2.2])
lemma Mh {q:O} (hd:0< q) (H:q<=1/6) : ∃ w:O,0< w/\∀ (g c:Vi q) (d:O),g.Bounded (min (1/40) (q/16))->c.Bounded (min (1/40) (q/16))->g.Dist c d ->∀ s:O,|F5 g s-F5 c s|<=w*d/\|F6 g s-F6 c s|<=w*d /\
    |Dx g s-Dx c s|<=w*d/\|Dy g s-Dy c s|<=w*d:=by
 let m:O:=q/4;have hm:0< m:=(by dsimp[m];linarith);have S:m<=1:=(by dsimp[m];linarith);let w:O:=2*10^6/(m^5*√m);refine⟨w,by positivity,fun g c d v u z s=>?_⟩;have h6:0<=d:=l2 (o _) (z s).1
 by_cases hs:s<=1-2*q\/1-q<=s
 . have h1:=An g hs;have h2:=An c hs;simp only[h1.1,h1.2.1,h1.2.2.1,h1.2.2.2,h2.1,h2.2.1,h2.2.2.1,h2.2.2.2,Jd,Yd];exact⟨by positivity,by positivity,by positivity,by positivity⟩
 push Not at hs;have n:s<1-q/2:=(by linarith[hs.2]);have R:s∈Icc (1/2) 1:=⟨by linarith[hs.1,H],by linarith[hs.2]⟩
 have x:∀ {P:Vi q},P.Bounded (min (1/40) (q/16))->P.Bounded (1/40):=fun Y t =>
  ⟨(Y t).1.trans (Qa _ _),(Y t).2.1.trans (Qa _ _),(Y t).2.2.1.trans (Qa _ _),(Y t).2.2.2.trans (Qa _ _)⟩
 have K:∀ {P:Vi q},P.Bounded (min (1/40) (q/16))->P.Bounded (q/16):=fun Y t =>
  ⟨(Y t).1.trans (Qb _ _),(Y t).2.1.trans (Qb _ _),(Y t).2.2.1.trans (Qb _ _),(Y t).2.2.2.trans (Qb _ _)⟩
 have A:Vk<=1:=(by dsimp[Vk];rw[J2 (sP (by norm_num))];nlinarith[s2 (by norm_num:(0:O)<=2),s1 2]);have r:∀ (P:Vi q),P.Bounded (q/16) ->l (fun h=>(K5 P s h*K0 P s h-(1/2)*Kc P s h*K4 P s h)/(K0 P s h*√(K0 P s h))) (Icc (-Vk) Vk) /\l (fun h=>(Vm P s h*K0 P s h-(1/2)*Vl P s h*K4 P s h)/(K0 P s h*√(K0 P s h))) (Icc (-Vk) Vk) /\l (fun h=>((Kw P s h*K0 P s h-K5 P s h*K4 P s h-(1/2)*Kc P s h*Ki P s h)*K0 P s h+(3/4)*Kc P s h*K4 P s h^2)/(K0 P s h^2*√(K0 P s h))) (Icc (-Vk) Vk) /\l (fun h=>((P.h2 s*K0 P s h-Vm P s h*K4 P s h-(1/2)*Vl P s h*Ki P s h)*K0 P s h+(3/4)*Vl P s h*K4 P s h^2)/(K0 P s h^2*√(K0 P s h))) (Icc (-Vk) Vk):=fun P Y=>by have j:∀ h∈Icc (-Vk) Vk,0< K0 P s h:=fun h i=>(by dsimp[K0];linarith[Du hd H Y Qe (by linarith[R.1]) n.le i]);have hL:Continuous (fun h=>Vl P s h):=(by unfold Vl;fun_prop);have F:Continuous (fun h=>Vm P s h):=(by unfold Vm;fun_prop);have hJ:Continuous (fun h=>Kc P s h):=hL.neg.mul F;have hg:Continuous (fun h=>K5 P s h):=((F.pow 2).add (hL.mul cK)).neg;have hf:Continuous (fun h=>Kw P s h):=(((kU F).mul cK).add (hL.mul cK)).neg;have z:Continuous (fun h=>K0 P s h):=(Q7 (Wc.pow 2)).sub (hL.pow 2);have T:Continuous (fun h=>K4 P s h):=(kU hL).mul F;have hc:Continuous (fun h=>Ki P s h):=kU ((F.pow 2).add (hL.mul cK));refine⟨(Co ((hg.mul z).sub ((kU hJ).mul T))).div (Co (z.mul z.sqrt)) (fun h i=>J0 (Z0 (j h i)) (Z0 (sP (j h i)))),(Co ((F.mul z).sub ((kU hL).mul T))).div (Co (z.mul z.sqrt)) (fun h i=>J0 (Z0 (j h i)) (Z0 (sP (j h i)))),(Co ((((hf.mul z).sub (hg.mul T)).sub ((kU hJ).mul hc)).mul z |>.add ((kU hJ).mul (T.pow 2)))).div (Co ((z.pow 2).mul z.sqrt)) (fun h i=>J0 (J1 2 (Z0 (j h i))) (Z0 (sP (j h i)))),(Co ((((kU z).sub (F.mul T)).sub ((kU hL).mul hc)).mul z |>.add ((kU hL).mul (T.pow 2)))).div (Co ((z.pow 2).mul z.sqrt)) (fun h i=>J0 (J1 2 (Z0 (j h i))) (Z0 (sP (j h i))))⟩
 have h4:∀ h∈Icc (-Vk) Vk,
   |(K5 g s h*K0 g s h-(1/2)*Kc g s h*K4 g s h)/(K0 g s h*√(K0 g s h)) - (K5 c s h*K0 c s h-(1/2)*Kc c s h*K4 c s h)/(K0 c s h*√(K0 c s h))|<=(w/2)*d /\
   |(Vm g s h*K0 g s h-(1/2)*Vl g s h*K4 g s h)/(K0 g s h*√(K0 g s h)) - (Vm c s h*K0 c s h-(1/2)*Vl c s h*K4 c s h)/(K0 c s h*√(K0 c s h))|<=(w/2)*d /\
   |(((Kw g s h*K0 g s h-K5 g s h*K4 g s h-(1/2)*Kc g s h*Ki g s h)*K0 g s h+(3/4)*Kc g s h*K4 g s h^2)/(K0 g s h^2*√(K0 g s h))) - (((Kw c s h*K0 c s h-K5 c s h*K4 c s h-(1/2)*Kc c s h*Ki c s h)*K0 c s h+(3/4)*Kc c s h*K4 c s h^2)/(K0 c s h^2*√(K0 c s h)))|<=(w/2)*d /\
   |(((g.h2 s*K0 g s h-Vm g s h*K4 g s h-(1/2)*Vl g s h*Ki g s h)*K0 g s h+(3/4)*Vl g s h*K4 g s h^2)/(K0 g s h^2*√(K0 g s h))) - (((c.h2 s*K0 c s h-Vm c s h*K4 c s h-(1/2)*Vl c s h*Ki c s h)*K0 c s h+(3/4)*Vl c s h*K4 c s h^2)/(K0 c s h^2*√(K0 c s h)))|<=(w/2)*d:=by
  intro h i;have G:|h|<=1:=(sB i).trans A;have hb:m<=K0 g s h:=Du hd H (K v) Qe (by linarith[R.1]) n.le i;have ha:m<=K0 c s h:=Du hd H (K u) Qe (by linarith[R.1]) n.le i;have W:=Ar (x v) Qe R G;have U:=Ar (x u) Qe R G;have p:=Hq (x v) (x u) z R G G;simp only[Jd,Yd,J8] at p;have Q:|K0 g s h|<=8:=(by rw[Q5 (by linarith:0< K0 g s h)];dsimp[K0];nlinarith only[q0 h,q0 (Vl g s h)]);have N:|K0 c s h|<=8:=(by rw[Q5 (by linarith:0< K0 c s h)];dsimp[K0];nlinarith only[q0 h,q0 (Vl c s h)]);have Z:|K4 g s h|<=8:=(by dsimp[K4];rw[a3,a3,Qo,Yc];nlinarith only[W.1,W.2.1,o (Vl g s h),o (Vm g s h)]);have y:|K4 c s h|<=8:=by dsimp[K4];rw[a3,a3,Qo,Yc];nlinarith only[U.1,U.2.1,o (Vl c s h),o (Vm c s h)]
  have M:|Ki g s h|<=12:=by
   have:Ki g s h=2*K5 g s h:=by dsimp[Ki,K5];ring
   rw[this,a3,Yc];linarith[W.2.2.2.1]
  have L:|Ki c s h|<=12:=by
   have:Ki c s h=2*K5 c s h:=by dsimp[Ki,K5];ring
   rw[this,a3,Yc];linarith[U.2.2.2.1]
  have h5:|K0 g s h-K0 c s h|<=8*d:=(by rw[show K0 g s h-K0 c s h=-(Vl g s h*Vl g s h-Vl c s h*Vl c s h) by dsimp[K0];ring,Qo];exact (Vh _ _ _ _ W.1 U.1).trans (by linarith[p.1]));have J:|K4 g s h-K4 c s h|<=10*d:=(by rw[show K4 g s h-K4 c s h=2*(Kc g s h-Kc c s h) by dsimp[K4,Kc];ring,a3,Yc];linarith[p.2.2.1]);have X:|Ki g s h-Ki c s h|<=20*d:=by rw[show Ki g s h-Ki c s h=2*(K5 g s h-K5 c s h) by dsimp[Ki,K5];ring,a3,Yc];linarith[p.2.2.2.1]
  have h3:4000*d/(m^3*√m)<=(w/2)*d:=by
   have hi:m^2<=1:=(by nlinarith only[hm,S]);have hh:m^5*√m<=m^3*√m:=d4 (by nlinarith only[hm,S,hi,Qk hm 3]) (s1 m)
   calc
    4000*d/(m^3*√m)<=4000*d/(m^5*√m):=d2 (by positivity) (by positivity) hh
    _<=10^6*d/(m^5*√m):=d1 (by linarith) (by positivity)
    _=(w/2)*d:=by dsimp[w];ring
  have h0:10^6*d/(m^5*√m)=(w/2)*d:=(by dsimp[w];ring);exact⟨(B3 hm S h6 hb ha Q N y W.2.2.1 U.2.2.1 W.2.2.2.1 U.2.2.2.1 h5 J p.2.2.1 p.2.2.2.1).trans h3,(B3 hm S h6 hb ha Q N y (by linarith[W.1]) (by linarith[U.1]) (by linarith[W.2.1]) (by linarith[U.2.1]) h5 J (by linarith[p.1]) (by linarith[p.2.1])).trans h3,h0▸Av hm S h6 hb ha Q N Z y M L W.2.2.1 U.2.2.1 W.2.2.2.1 U.2.2.2.1 W.2.2.2.2 U.2.2.2.2 h5 J X p.2.2.1 p.2.2.2.1 p.2.2.2.2,h0▸Av hm S h6 hb ha Q N Z y M L (by linarith[W.1]) (by linarith[U.1]) (by linarith[W.2.1]) (by linarith[U.2.1]) (l2 (x v s).2.2.1 (by norm_num)) (l2 (x u s).2.2.1 (by norm_num)) h5 J X (by linarith[p.1]) (by linarith[p.2.1]) (by linarith[(z s).2.2.1])⟩
 have k:∀ {D B:O->O},l D (Icc (-Vk) Vk)->l B (Icc (-Vk) Vk) ->(∀ h∈Icc (-Vk) Vk,|D h-B h|<=(w/2)*d) ->
   |(∫ h in (-Vk)..Vk,D h)-(∫ h in (-Vk)..Vk,B h)|<=w*d:=by
  intro D B h1 h2 h9;have hj:0<=Vk:=(by dsimp[Vk];positivity);have he:-Vk<=Vk:=(by linarith);rw[← i5 ((Ii h1) he) ((Ii h2) he)];have E:=i4 (C:=(w/2)*d) (f:=fun h=>D h-B h) (a:=-Vk) (b:=Vk) (fun h i=>by rw[Q4 he] at i;simpa[n2] using h9 h (i0 i));simp only[n2] at E;rw[show Vk - -Vk=2*Vk by ring,Q6 (show 0<=2*Vk by linarith)] at E
  calc
   _<=(w/2)*d*(2*Vk):=E
   _<=(w/2)*d*2:=d3 (by linarith) (by positivity)
   _=w*d:=by ring
 have h8:=r g (K v);have h7:=r c (K u);refine⟨?_,?_,?_,?_⟩
 . dsimp[F5];simp only[if_pos n];rw[show -(Fv g s-Fv (P0 q) s) - -(Fv c s-Fv (P0 q) s)=-(Fv g s-Fv c s) by ring,Qo];exact k h8.1 h7.1 (fun h i=>(h4 h i).1)
 . dsimp[F6];simp only[if_pos n];rw[show -(Fw g s-Fw (P0 q) s) - -(Fw c s-Fw (P0 q) s)=-(Fw g s-Fw c s) by ring,Qo];exact k h8.2.1 h7.2.1 (fun h i=>(h4 h i).2.1)
 . dsimp[Dx];simp only[if_pos n];rw[show -(D6 g s-D6 (P0 q) s) - -(D6 c s-D6 (P0 q) s)=-(D6 g s-D6 c s) by ring,Qo];exact k h8.2.2.1 h7.2.2.1 (fun h i=>(h4 h i).2.2.1)
 . dsimp[Dy];simp only[if_pos n];rw[show -(D7 g s-D7 (P0 q) s) - -(D7 c s-D7 (P0 q) s)=-(D7 g s-D7 c s) by ring,Qo];exact k h8.2.2.2 h7.2.2.2 (fun h i=>(h4 h i).2.2.2)
lemma Hd {δ s:O} (L:1/2<=s) (j:s<1) : (∫ d in s..1,(Df (P0 δ) s d (xo d) (xo d) (Vr d) (Vr d)).1/√(d-s)) =(π/2)*Vr s-Bj (P0 δ) s /\(∫ d in s..1,(Df (P0 δ) s d (xo d) (xo d) (Vr d) (Vr d)).2/√(d-s)) =-D5 (P0 δ) s:=by
 have R:(P0 δ).neg=P0 δ:=by dsimp[P0,Vi.neg];congr 1 <;> (ext t;simp)
 constructor
 .
  have E:IntervalIntegrable (fun u:O=>1/√(1-u^2)) volume (-1) 1 /\∫ u in (-1:O)..1,1/√(1-u^2)=π:=(by have hq:(fun u:O=>1/√((u-(-1))*(1-u)))=fun u=>1/√(1-u^2):=(by ext u;congr 2;ring);exact⟨hq▸Kx (a:=-1) (b:=1) (by norm_num),hq▸Fj (a:=-1) (b:=1) (by norm_num)⟩);have K:∫ u in (-1:O)..1,u^2/√(1-u^2)=π/2:=(by have Q:IntervalIntegrable (fun u:O=>√(1-u^2)) volume (-1) 1:=((Q7 (Wc.pow 2)).sqrt).intervalIntegrable (-1) 1;have W:∫ u in (-1:O)..1,(1/√(1-u^2)-√(1-u^2))=π/2:=(by rw[i5 E.1 Q,E.2,Bs];ring);rw[← W,i1 (by norm_num),i1 (by norm_num),ia,ia];refine Zm Q0 fun u hu=>?_;have k:0<1-u^2:=(by nlinarith only[hu.1,hu.2]);have X:√(1-u^2)^2=1-u^2:=s2 k.le;have M:√(1-u^2)≠0:=Z0 (sP k);field_simp[M];linarith);have p:0< xo s:=(by linarith[(Ks L j.le).1]);have v:(1+s^2)*xo s^2=1:=by dsimp[xo];rw[Ji,Jh,s2 (by positivity)];field_simp[show (1+s^2:O)≠0 by positivity]
  have U:∫ f in (-xo s)..(xo s),(-s*f^2)/√(1-(1+s^2)*f^2)=(π/2)*Vr s:=by
   have n:=V6 (fun f:O=>(-s*f^2)/√(1-(1+s^2)*f^2)) (a:=-1) (b:=1) (c:=xo s) p.ne';simp only[mul_neg,Ja,smul_eq_mul] at n;have hg:∀ u:O,(-s*(xo s*u)^2)/√(1-(1+s^2)*(xo s*u)^2) =(-s*xo s^2)*(u^2/√(1-u^2)):=fun u=>(by rw[show (1+s^2)*(xo s*u)^2=((1+s^2)*xo s^2)*u^2 by ring,v,Jb];ring);simp_rw[hg] at n;rw[i3,K] at n;have h5:xo s*(-s*xo s^2)=Vr s:=by dsimp[xo,Vr];have k:0<1+s^2:=(by positivity);have X:√(1+s^2)^2=1+s^2:=s2 k.le;have M:√(1+s^2)≠0:=Z0 (sP k);have ha:(1/√(1+s^2))*(-s*(1/√(1+s^2))^2)=-s/(√(1+s^2)^2*√(1+s^2)):=(by field_simp[M]);rw[ha,X]
   have hh:∫ f in (-xo s)..(xo s),(-s*f^2)/√(1-(1+s^2)*f^2) =xo s*(-s*xo s^2*(π/2)):=by
    calc
     ∫ f in (-xo s)..(xo s),(-s*f^2)/√(1-(1+s^2)*f^2)
     =xo s*((xo s)⁻¹*∫ f in (-xo s)..(xo s),(-s*f^2)/√(1-(1+s^2)*f^2)):=by rw[mul_inv_cancel_left₀ p.ne']
     _=xo s*(-s*xo s^2*(π/2)):=by rw[← n]
   rw[hh];linear_combination (π/2)*h5
  have r:Vk=xo 1:=by dsimp[Vk,xo];norm_num
  have i:IntervalIntegrable (fun f:O=>(-s*f^2)/√(1-(1+s^2)*f^2)) volume (-xo s) (xo s):=by
   rw[j0 (by linarith)];have hw:Integrable (fun f:O=>1/√((f-(-xo s))*(xo s-f))) (volume.restrict (Ioo (-xo s) (xo s))):=(j0 (by linarith)).mp (Kx (by linarith));have Y:∀ f:O,1-(1+s^2)*f^2=(1+s^2)*((f-(-xo s))*(xo s-f)):=fun f=>(by linear_combination -v);refine (hw.const_mul (s*xo s^2)).mono' (Zr (by fun_prop)) ?_;change ∀ᵐ f ∂volume.restrict (Ioo (-xo s) (xo s)),‖(-s*f^2)/√(1-(1+s^2)*f^2)‖<=(s*xo s^2)*(1/√((f-(-xo s))*(xo s-f)));rw[ib Q0];refine Jt fun f x=>?_;have D:0<(f-(-xo s))*(xo s-f):=Qi (by linarith[x.1]) (by linarith[x.2])
   have hk:1<=√(1+s^2):=by
    have:(1:O)^2<=√(1+s^2)^2:=by rw[s2 (by positivity)];nlinarith[q0 s]
    nlinarith[s1 (1+s^2)]
   rw[Y f,Zl (by positivity),n2,Qn,Q5 (Qi (by linarith) (sP D)),Y4]
   have h3:|-s*f^2|<=s*xo s^2:=by
    rw[a3,Qo,Q5 (by linarith),Q6 (q0 _)];have:f^2<=xo s^2:=by nlinarith only[x.1,x.2]
    nlinarith only[L,this]
   have h6:√((f-(-xo s))*(xo s-f))<=√(1+s^2)*√((f-(-xo s))*(xo s-f)):=le_mul_of_one_le_left (s1 _) hk;exact l2 (d1 h3 (by positivity)) (d2 (by positivity) (sP D) h6)
  have y:SA xo (Icc s 1):=We (c0 s 1) (fun t _=>(Cw (Ke t).continuousAt)) (fun t F=>by rw[W6] at F;rw[(Ke t).deriv];linarith[(Ks (by linarith[F.1]) F.2.le).2.2.2]);have hi:Vk< xo s:=(by rw[r];exact y (W4.mpr j.le) (W5.mpr j.le) j);have hb:0< Vk:=(by dsimp[Vk];positivity);have N:-Vk∈uIcc (-xo s) (xo s):=mem_uIcc.mpr (Zf ⟨by linarith,by linarith⟩);have h0:Vk∈uIcc (-xo s) (xo s):=mem_uIcc.mpr (Zf ⟨by linarith,by linarith⟩);have A:=i7 (i.mono_set (uIcc_subset_uIcc left_mem_uIcc N)) (i.mono_set (uIcc_subset_uIcc N right_mem_uIcc));have z:=i7 (i.mono_set (uIcc_subset_uIcc N h0)) (i.mono_set (uIcc_subset_uIcc h0 right_mem_uIcc));have h4:(∫ f in (-Vk)..Vk,(-s*f^2)/√(1-(1+s^2)*f^2))=Bj (P0 δ) s:=(by dsimp[Bj,Kc,Vl,Vm,P0];congr 1;ext f;ring_nf);have q:∀ d∈Ioo s 1,∀ m:O,m^2=1 ->1-(1+s^2)*(m*xo d)^2=(d-s)*Vq (P0 δ) s d (m*xo d):=fun d _ m J=>(by have h1:1-(m*xo d)^2=d^2*(m*xo d)^2:=(by have hd:(1+d^2)*xo d^2=1:=(by dsimp[xo];rw[Ji,Jh,s2 (by positivity)];field_simp[show (1+d^2:O)≠0 by positivity]);rw[mul_pow,J,Jb];linarith);have hL:Vl (P0 δ) d (m*xo d)^2-Vl (P0 δ) s (m*xo d)^2 =(d-s)*Vq (P0 δ) s d (m*xo d):=D8 (P0 δ) s d (m*xo d);have h8:Vl (P0 δ) d (m*xo d)=d*(m*xo d)/\Vl (P0 δ) s (m*xo d)=s*(m*xo d):=(by simp[Vl,P0]);rw[h8.1,h8.2] at hL;linarith);have H:(∫ f in Vk..(xo s),(-s*f^2)/√(1-(1+s^2)*f^2)) =∫ d in s..1,(-K1 (P0 δ) s d (xo d)*Vr d)/√(d-s):=(by rw[r,A5 j.le (fun t _=>(Cw (Ke t).continuousAt)) (fun t _=>Ke t) (fun t F=>by linarith[(Ks (by linarith[F.1]) F.2.le).2.2.2]),i1 j.le,i1 j.le,ia,ia];refine Zm Q0 fun d g=>?_;have Z:=q d g 1 (by norm_num);simp only[Jb] at Z;rw[Z,Zl (Yz (sQ g.1))];dsimp[K1,Kc,Vl,Vm,P0];ring);have P:(∫ f in (-xo s)..(-Vk),(-s*f^2)/√(1-(1+s^2)*f^2)) =∫ d in s..1,(-K1 (P0 δ) s d (-xo d)*Vr d)/√(d-s):=(by rw[r,Ai (φ:=fun t=>-xo t) (φ':=fun t=>-Vr t) j.le (fun t _=>(Cw (Ke t).neg.continuousAt)) (fun t _=>(Ke t).neg) (fun t F=>by linarith[(Ks (by linarith[F.1]) F.2.le).2.2.2]),i1 j.le,i1 j.le,ia,ia];refine Zm Q0 fun d g=>?_;have Z:=q d g (-1) (by norm_num);simp only[neg_mul,Jb] at Z;rw[Z,Zl (Yz (sQ g.1))];dsimp[K1,Kc,Vl,Vm,P0];ring);have w:∀ m:O,m^2=1 ->IntervalIntegrable (fun d=>(-K1 (P0 δ) s d (m*xo d)*Vr d)/√(d-s)) volume s 1:=fun m J=>(by rw[j0 j.le];have hw:Integrable (fun d:O=>1/√(d-s)) (volume.restrict (Ioo s 1)):=(j0 j.le).mp (Vs (a:=s) (b:=1) j.le);have hc:l (fun d=>-K1 (P0 δ) s d (m*xo d)*Vr d) (Icc s 1):=(by have hK:=(Vu (P0 δ) (S:=Icc s 1) (ft:=fun _=>s) (fσ:=fun d=>d) (fξ:=fun d=>m*xo d) kC kI (kM (fun t _=>(Cw (Ke t).continuousAt))) fun d g=>by have hj:(P0 δ).Bounded (1/40):=fun t=>(by simp[P0]);have T:|m|=1:=(by rw[← Vc,J,Vb]);have x:3/5<=|m*xo d|:=(by rw[a3,T,Jb,Q5 (by linarith[(Ks (by linarith[g.1]) g.2).1])];linarith[(Ks (by linarith[g.1]) g.2).1]);linarith[Vp (s:=s) (σ:=d) (ξ:=m*xo d) hj (by norm_num) L (by linarith[g.1]) x]).1;exact hK.neg.mul (fun t _=>(Cw (Ku t).continuousAt)));obtain⟨B,hB⟩:=(Ec Q2) hc;refine (hw.const_mul B).mono' ((((hc.mono e).aestronglyMeasurable Q0).mul hw.aestronglyMeasurable).congr (Jt fun d=>by change (-K1 (P0 δ) s d (m*xo d)*Vr d)*(1/√(d-s))=_;ring)) ?_;change ∀ᵐ d ∂volume.restrict (Ioo s 1),‖(-K1 (P0 δ) s d (m*xo d)*Vr d)/√(d-s)‖<=B*(1/√(d-s));rw[ib Q0];refine Jt fun d g=>?_;have k:0<√(d-s):=sP (sQ g.1);rw[Qr,Qt k.le,Y4];exact d1 (hB d (e g)) k.le);have G:(∫ d in s..1,(-K1 (P0 δ) s d (-xo d)*Vr d)/√(d-s)) + (∫ d in s..1,(-K1 (P0 δ) s d (xo d)*Vr d)/√(d-s)) =∫ d in s..1,(Df (P0 δ) s d (xo d) (xo d) (Vr d) (Vr d)).1/√(d-s):=(by have hf:IntervalIntegrable (fun d=>(-K1 (P0 δ) s d (-xo d)*Vr d)/√(d-s)) volume s 1:=(by have h:=w (-1) (by norm_num);exact h.congr fun d _=>by simp only[neg_mul,Jb]);have he:IntervalIntegrable (fun d=>(-K1 (P0 δ) s d (xo d)*Vr d)/√(d-s)) volume s 1:=(by have h:=w 1 (by norm_num);exact h.congr fun d _=>by simp only[Jb]);rw[← i6 hf he];congr 1;ext d;dsimp[Df];ring);linarith[U,A,z,h4,H,P,G]
 . have h9:∀ d,(Df (P0 δ) s d (xo d) (xo d) (Vr d) (Vr d)).2=0:=fun d=>(by have h:=(Aw (P0 δ) s d (xo d)).2.2.2.2.2.2.2.2.1;rw[R] at h;dsimp[Df];rw[h];ring);have h7:D5 (P0 δ) s=0:=(by have h:=intervalIntegral.integral_comp_neg (fun f=>Vl (P0 δ) s f/√(1-f^2-Vl (P0 δ) s f^2)) (a:=-Vk) (b:=Vk);have h2:∀ f,Vl (P0 δ) s (-f)/√(1-(-f)^2-Vl (P0 δ) s (-f)^2) =-(Vl (P0 δ) s f/√(1-f^2-Vl (P0 δ) s f^2)):=fun f=>(by dsimp[Vl,P0];ring_nf);simp only[Jf] at h;simp_rw[h2] at h;rw[i8] at h;dsimp[D5];linarith);simp[h9,h7]
def H8 (b s:O):O:=-Gh (P0 b) s s (xo s) (xo s) (Vr s) (Vr s) + ∫ a in s..1,Au (P0 b) s a (xo a) (xo a) (Vr a) (Vr a)
def Mc (b s:O):O:=-H0 (P0 b) s s (xo s) (xo s) (Vr s) (Vr s) + ∫ a in s..1,Bv (P0 b) s a (xo a) (xo a) (Vr a) (Vr a)
lemma Hh (c s:O):Mc c s=0:=by have b:(P0 c).neg=P0 c:=(by dsimp[P0,Vi.neg];congr 1 <;> (ext t;simp));have g:H0 (P0 c) s s (xo s) (xo s) (Vr s) (Vr s)=0:=(by have h:=(H1 (P0 c) s (xo s) (xo s) (Vr s) (Vr s)).2;have d:=(Aw (P0 c) s s (xo s)).2.2.2.2.2.2.2.2.1;rw[b] at d;rw[d] at h;linarith);have f:∀ a,Bv (P0 c) s a (xo a) (xo a) (Vr a) (Vr a)=0:=fun a=>(by have h:=(Br (P0 c) s a (xo a) (xo a) (Vr a) (Vr a) 0 0).2.1;rw[b] at h;linarith);simp[Mc,g,f]
def Fh {b:O} (P:Vi b) (s:O):O:=∫ a in (0:O)..(3*b),F5 P (s+a)/√a
def Fi {b:O} (P:Vi b) (s:O):O:=∫ a in (0:O)..(3*b),F6 P (s+a)/√a
def Fy {b:O} (P:Vi b) (s:O):O:=∫ a in (0:O)..(3*b),Dx P (s+a)/√a
def Fz {b:O} (P:Vi b) (s:O):O:=∫ a in (0:O)..(3*b),Dy P (s+a)/√a
lemma Dd {c:O} (N:0< c) (H:c<=1/6) {P:Vi c} {G:O} (U:P.Bounded G) (M:G<=c/16) : l (Dx P) (Ici (1/4))/\l (Dy P) (Ici (1/4)):=by
 have R:(P0 c).Bounded G:=fun t=>by have:0<=G:=l2 (o _) (U 0).1;simp[P0,this]
 have i:∀ (Q:Vi c),Q.Bounded G->l (D6 Q) (Ico (1/4) (1-c/2)) /\l (D7 Q) (Ico (1/4) (1-c/2)):=fun Q W=>by
  have h:∀ (F:O->O->O),l (fun p:O × O=>F p.1 p.2) (Ico (1/4) (1-c/2)×ˢIcc (-Vk) Vk) ->l (fun s=>∫ x in (-Vk)..Vk,F s x) (Ico (1/4) (1-c/2)):=fun F S a m=>by
   let r:O:=min (1/8) ((1-c/2-a)/2);have Y:0< r:=Y6 (by norm_num) (by linarith[m.2]);have A:-Vk<=Vk:=by dsimp[Vk];linarith[show (0:O)<=1/√2 by positivity]
   have J:Icc (max (1/4) (a-r)) (a+r)×ˢIcc (-Vk) Vk ⊆
     Ico (1/4) (1-c/2)×ˢIcc (-Vk) Vk:=
    prod_mono (fun t n=>⟨l2 (Qc _ _) n.1,by linarith[m.2,n.2,Qb (1/8:O) ((1-c/2-a)/2)]⟩) Subset.rfl
   obtain⟨B,X⟩:=(Ec (Q2.prod Q2)) (S.mono J);simp_rw[i1 A];refine V0 (bound:=fun _=>B) ?_ ?_ (integrableOn_const (by simp)) ?_
   .
    filter_upwards [n1] with t n
    exact ((S.comp (kP kI) fun x u=>⟨n,u⟩).mono i0).aestronglyMeasurable Q1
   .
    filter_upwards [n0 (Q3 (by linarith:a-r< a) (by linarith:a< a+r)),n1] with t ht1 ht2
    change ∀ᵐ x ∂volume.restrict (Ioc (-Vk) Vk),‖F t x‖<=B;rw[ib Q1];exact Jt fun x u=>X (t,x) ⟨⟨max_le ht2.1 ht1.1,ht1.2⟩,i0 u⟩
   .
    rw[ib Q1]
    exact Jt fun x u =>
     (S (a,x) ⟨m,i0 u⟩).comp (f:=fun t=>(t,x)) (continuousWithinAt_id.prodMk Jr) (fun t n=>⟨n,i0 u⟩)
  have k:∀ p∈Ico (1/4) (1-c/2)×ˢIcc (-Vk) Vk,0< K0 Q p.1 p.2:=fun p y=>(by dsimp[K0];linarith[Du N H W M (by linarith[y.1.1]) y.1.2.le y.2]);have d:Continuous (fun p:O × O=>Vl Q p.1 p.2):=(Z3.mul Z4).add (Q.cont0.comp Z3);have b:Continuous (fun p:O × O=>Vm Q p.1 p.2):=Z4.add (Q.cont1.comp Z3);have D:Continuous (fun p:O × O=>Kc Q p.1 p.2):=d.neg.mul b;have E:Continuous (fun p:O × O=>K5 Q p.1 p.2):=((b.pow 2).add (d.mul (Q.cont2.comp Z3))).neg;have z:Continuous (fun p:O × O=>Kw Q p.1 p.2):=(((kU b).mul (Q.cont2.comp Z3)).add (d.mul (Q.cont3.comp Z3))).neg;have g:Continuous (fun p:O × O=>K0 Q p.1 p.2):=(Q7 (Z4.pow 2)).sub (d.pow 2);have j:Continuous (fun p:O × O=>K4 Q p.1 p.2):=(kU d).mul b;have q:Continuous (fun p:O × O=>Ki Q p.1 p.2):=kU ((b.pow 2).add (d.mul (Q.cont2.comp Z3)));refine⟨h _ ((Co ((((z.mul g).sub (E.mul j)).sub ((kU D).mul q)).mul g |>.add ((kU D).mul (j.pow 2)))).div (Co ((g.pow 2).mul g.sqrt)) (fun p y=>J0 (J1 2 (Z0 (k p y))) (Z0 (sP (k p y))))),h _ ((Co (((((Q.cont2.comp Z3).mul g).sub (b.mul j)).sub ((kU d).mul q)).mul g |>.add ((kU d).mul (j.pow 2)))).div (Co ((g.pow 2).mul g.sqrt)) (fun p y=>J0 (J1 2 (Z0 (k p y))) (Z0 (sP (k p y)))))⟩
 have K:=i P U;have A:=i (P0 c) R
 constructor <;> (intro s L;by_cases hs2:s<1-c/2)
 .
  have v:Ico (1/4) (1-c/2)∈𝓝[Ici (1/4)] s:=by
   have:Ico (1/4) (1-c/2)=Ici (1/4)∩Iio (1-c/2):=rfl
   rw[this];exact Qw n1 (n0 (Qy hs2))
  have T:ContinuousWithinAt (fun t=>-(D6 P t-D6 (P0 c) t)) (Ici (1/4)) s:=((K.1 s ⟨L,hs2⟩).sub (A.1 s ⟨L,hs2⟩)).neg.mono_of_mem_nhdsWithin v;refine T.congr_of_eventuallyEq ?_ (by simp[Dx,hs2]);filter_upwards [n0 (Qy hs2)] with t n;dsimp[Dx];rw[if_pos (Ya.mp n)]
 . push Not at hs2;have w:1-c< s:=(by linarith);refine Jr.congr_of_eventuallyEq ?_ (An P (Zg w.le)).2.2.1;filter_upwards [n0 (Qz w)] with t n;exact (An P (Zg (Yz (Yb.mp n)))).2.2.1
 .
  have v:Ico (1/4) (1-c/2)∈𝓝[Ici (1/4)] s:=by
   have:Ico (1/4) (1-c/2)=Ici (1/4)∩Iio (1-c/2):=rfl
   rw[this];exact Qw n1 (n0 (Qy hs2))
  have T:ContinuousWithinAt (fun t=>-(D7 P t-D7 (P0 c) t)) (Ici (1/4)) s:=((K.2 s ⟨L,hs2⟩).sub (A.2 s ⟨L,hs2⟩)).neg.mono_of_mem_nhdsWithin v;refine T.congr_of_eventuallyEq ?_ (by simp[Dy,hs2]);filter_upwards [n0 (Qy hs2)] with t n;dsimp[Dy];rw[if_pos (Ya.mp n)]
 . push Not at hs2;have w:1-c< s:=(by linarith);refine Jr.congr_of_eventuallyEq ?_ (An P (Zg w.le)).2.2.2;filter_upwards [n0 (Qz w)] with t n;exact (An P (Zg (Yz (Yb.mp n)))).2.2.2
lemma Hf {j:O} (G:0< j) (v:j<=1/6) {P:Vi j} {L:O} (R:P.Bounded L) (E:L<=j/16) : (∀ s:O,1/2<=s ->DA (fun t=>∫ c in (0:O)..(3*j),G5 P (t+c)/√c) (Fh P s) s /\DA (fun t=>∫ c in (0:O)..(3*j),G6 P (t+c)/√c) (Fi P s) s /\DA (Fh P) (Fy P s) s/\DA (Fi P) (Fz P s) s) /\(∀ s:O,1-j<=s->Fh P s=0/\Fi P s=0/\Fy P s=0/\Fz P s=0) /\(∀ s:O,Fh P.neg s=Fh P s/\Fi P.neg s=-Fi P s):=by
 have y:=Bc G v R E;have i:=Dd G v R E
 have m:∀ {f z:O->O},(∀ t,1/4<=t->DA f (z t) t)->l z (Ici (1/4)) ->∀ s,1/2<=s->DA (fun t=>∫ c in (0:O)..(3*j),f (t+c)/√c) (∫ c in (0:O)..(3*j),z (s+c)/√c) s:=by
  intro f z x J s D;have q:l f (Ici (1/4)):=fun t k=>(Cw (x t k).continuousAt);have n:l (fun p:O × O=>z (p.1+p.2)) (Icc (s-1/8) (s+1/8)×ˢIcc 0 (3*j)):=J.comp (Co (Z3.add Z4)) fun p N=>show 1/4<=p.1+p.2 by linarith[N.1.1,N.2.1]
  obtain⟨M,S⟩:=(Ec (Q2.prod Q2)) n;have r:IntervalIntegrable (fun c:O=>1/√c) volume 0 (3*j):=(by simpa using Vs (a:=(0:O)) (b:=3*j) (by linarith));have h:=Vw (a:=0) (b:=3*j) (s₀:=s) (δ:=1/8) (by linarith) (by norm_num) (w:=fun c=>1/√c) (F:=fun t c=>f (t+c)) (Fs:=fun t c=>z (t+c)) (M:=M) (fun c _=>by positivity) r (fun t k=>q.comp (kC.add kI) fun c d=>show 1/4<=t+c by linarith[k.1,d.1]) (J.comp (kC.add kI) fun c d=>show 1/4<=s+c by linarith[d.1]) (fun t k c d=>by simpa[n2] using S (t,c) ⟨e k,e d⟩) (fun t k c d=>by have H:DA (fun u:O=>u+c) 1 t:=(W7 t).add_const c;have Q:=(x (t+c) (by linarith[k.1,d.1])).comp t H;rw[Ja] at Q;exact Q);have B:(fun t=>∫ c in (0:O)..(3*j),f (t+c)*(1/√c))=fun t=>∫ c in (0:O)..(3*j),f (t+c)/√c:=(by ext t;congr 1;ext c;ring);have A:(∫ c in (0:O)..(3*j),z (s+c)*(1/√c))=∫ c in (0:O)..(3*j),z (s+c)/√c:=(by congr 1;ext c;ring);rwa[B,A] at h
 refine⟨fun s D=>⟨m (fun t k=>(y.1 t k).1) (fun t k=>(Cw (y.1 t k).2.2.1.continuousAt)) s D,m (fun t k=>(y.1 t k).2.1) (fun t k=>(Cw (y.1 t k).2.2.2.continuousAt)) s D,m (fun t k=>(y.1 t k).2.2.1) i.1 s D,m (fun t k=>(y.1 t k).2.2.2) i.2 s D⟩,fun s D=>?_,fun s=>?_⟩
 . have K:∀ c∈uIcc (0:O) (3*j),F5 P (s+c)=0/\F6 P (s+c)=0 /\Dx P (s+c)=0/\Dy P (s+c)=0:=fun c d=>(by rw[u0 (by linarith)] at d;exact An P (Zg (by linarith[d.1])));refine⟨?_,?_,?_,?_⟩ <;> (dsimp[Fh,Fi,Fy,Fz];rw[i2 (g:=fun _=>(0:O)) (fun c d=>by simp[(K c d).1,(K c d).2.1,(K c d).2.2.1,(K c d).2.2.2]),i9])
 .
  constructor
  . dsimp[Fh];congr 1;ext c;rw[(y.2 (s+c)).2.2.1]
  . dsimp[Fi];rw[← i8];congr 1;ext c;rw[(y.2 (s+c)).2.2.2.1];ring
lemma Mg {j:O} (y:0< j) (q:j<=1/6) : ∃ E:O,0< E/\∀ (g f:Vi j) (d:O),g.Bounded (min (1/40) (j/16))->f.Bounded (min (1/40) (j/16))->g.Dist f d ->∀ s:O,1/2<=s ->
    |Fh g s-Fh f s|<=E*d/\|Fi g s-Fi f s|<=E*d /\
    |Fy g s-Fy f s|<=E*d/\|Fz g s-Fz f s|<=E*d:=by
 obtain⟨N,U,p⟩:=Mh y q;refine⟨2*√(3*j)*N,by positivity,fun g f d i h R s X=>?_⟩
 have w:∀ {P:Vi j},P.Bounded (min (1/40) (j/16))->P.Bounded (j/16):=fun Q t =>
  ⟨(Q t).1.trans (Qb _ _),(Q t).2.1.trans (Qb _ _),(Q t).2.2.1.trans (Qb _ _),(Q t).2.2.2.trans (Qb _ _)⟩
 have r:IntervalIntegrable (fun c:O=>1/√c) volume 0 (3*j):=(by simpa using Vs (a:=(0:O)) (b:=3*j) (by linarith));have G:∫ c in (0:O)..(3*j),1/√c=2*√(3*j):=by simpa using Dn (a:=(0:O)) (b:=3*j) (by linarith)
 have n:∀ {m k:O->O},l m (Ici (1/4))->l k (Ici (1/4)) ->(∀ c,|m (s+c)-k (s+c)|<=N*d) ->
   |(∫ c in (0:O)..(3*j),m (s+c)/√c)-(∫ c in (0:O)..(3*j),k (s+c)/√c)| <=2*√(3*j)*N*d:=by
  intro m k L K S
  have z:∀ {F:O->O},l F (Ici (1/4))->IntervalIntegrable (fun c=>F (s+c)/√c) volume 0 (3*j):=by
   intro F T;rw[j0 (by linarith)];have M:l (fun c=>F (s+c)) (Icc 0 (3*j)):=T.comp (kC.add kI) fun c x=>show 1/4<=s+c by linarith[x.1]
   obtain⟨B,W⟩:=(Ec Q2) M;have J:Integrable (fun c:O=>1/√c) (volume.restrict (Ioo 0 (3*j))):=(j0 (by linarith)).mp r;refine (J.const_mul B).mono' ((((M.mono e).aestronglyMeasurable Q0).mul J.aestronglyMeasurable).congr (Jt fun c=>by change F (s+c)*(1/√c)=_;ring)) ?_;change ∀ᵐ c ∂volume.restrict (Ioo 0 (3*j)),‖F (s+c)/√c‖<=B*(1/√c);rw[ib Q0];refine Jt fun c x=>?_;rw[Qr,Qt (s1 _),Y4];exact d1 (W c (e x)) (s1 _)
  rw[← i5 (z L) (z K)];simp_rw[← sub_div]
  calc
   |∫ c in (0:O)..(3*j),(m (s+c)-k (s+c))/√c|
   <=∫ c in (0:O)..(3*j),|(m (s+c)-k (s+c))/√c| :=intervalIntegral.abs_integral_le_integral_abs (by linarith)
   _<=∫ c in (0:O)..(3*j),(N*d)*(1/√c):=by
     rw[i1 (by linarith),i1 (by linarith),ia,ia]
     refine setIntegral_mono_on ((j0 (by linarith)).mp (z (L.sub K)).abs) ((j0 (by linarith)).mp (r.const_mul _))
      Q0 fun c x=>?_
     rw[Qn,Q5 (sP x.1),Y4];exact d1 (S c) (s1 _)
   _=2*√(3*j)*N*d:=by rw[i3,G];ring
 have D:=(Bc y q (w i) Qe).1;have A:=(Bc y q (w h) Qe).1;have v:=Dd y q (w i) Qe;have u:=Dd y q (w h) Qe;exact⟨n (fun t H=>(Cw (D t H).2.2.1.continuousAt)) (fun t H=>(Cw (A t H).2.2.1.continuousAt)) (fun c=>(p g f d i h R (s+c)).1),n (fun t H=>(Cw (D t H).2.2.2.continuousAt)) (fun t H=>(Cw (A t H).2.2.2.continuousAt)) (fun c=>(p g f d i h R (s+c)).2.1),n v.1 u.1 (fun c=>(p g f d i h R (s+c)).2.2.1),n v.2 u.2 (fun c=>(p g f d i h R (s+c)).2.2.2)⟩
def Kg {c:O} (P:Vi c) (s b a:O):O:=2*((a+P.h2 s)*Vl P s b+Vm P s b*(b+s*a+P.h1 s))
def Kf {c:O} (P:Vi c) (s b a:O):O:=-Kg P s b a/(4*√(Vq P s s b))
def A9 {c:O} (P:Vi c) (s a b:O):O:=((a+s*b+P.h1 s)*Vq P s s a-(1/2)*Vl P s a*Kg P s a b) / (Vq P s s a*√(Vq P s s a))
lemma B4 {y:O} (P:Vi y) {S:Set O} {a:O->O} {s b:O} (r:DW a b S s) (q:0< Vq P s s (a s)) : DW (fun t=>K1 P t t (a t)) (Kf P s (a s) b) S s /\DW (fun t=>K2 P t t (a t)) (A9 P s (a s) b) S s:=by
 have m:∀ t,Vq P t t (a t)=2*Vm P t (a t)*Vl P t (a t):=fun t=>(by have D:Km P t t=P.h1 t:=(by dsimp[Km];simp);dsimp[Vq,Vl,Vm];rw[D];ring);have j:∀ t,0< Vq P t t (a t)->K1 P t t (a t)=-√(Vq P t t (a t))/2:=fun t w=>(by dsimp[K1,Kc];have n:√(Vq P t t (a t))^2=Vq P t t (a t):=s2 w.le;have p:√(Vq P t t (a t))≠0:=Z0 (sP w);have B:-Vl P t (a t)*Vm P t (a t)=-Vq P t t (a t)/2:=(by rw[m t];ring);rw[B];field_simp[p];linarith);have i:DW (fun t=>Vm P t (a t)) (b+P.h2 s) S s:=r.add (Dw (P.der1 s));have f:DW (fun t=>Vl P t (a t)) (a s+s*b+P.h1 s) S s:=(by have h:=((Ye s S).mul r).add (Dw (P.der0 s));exact (show (1:O)*a s+s*b+P.h1 s=a s+s*b+P.h1 s by ring)▸h);have d:DW (fun t=>Vq P t t (a t)) (Kg P s (a s) b) S s:=(by have h:=(i.mul f).const_mul (2:O);have x:(fun t=>Vq P t t (a t))=fun t=>2*(Vm P t (a t)*Vl P t (a t)):=(by ext t;rw[m t];ring);rw[x];exact h);have c:DW (fun t=>√(Vq P t t (a t))) (Kg P s (a s) b/(2*√(Vq P s s (a s)))) S s:=d.sqrt q.ne'
 constructor
 . have k:ContinuousWithinAt (fun t=>Vq P t t (a t)) S s:=d.continuousWithinAt;have g:∀ᶠ t in 𝓝[S] s,0< Vq P t t (a t):=k.eventually (Qz q);have h1:DW (fun t=>-√(Vq P t t (a t))/2) (Kf P s (a s) b) S s:=(by have h:=(c.neg).div_const (2:O);exact (show -(Kg P s (a s) b/(2*√(Vq P s s (a s))))/2=Kf P s (a s) b by dsimp[Kf];ring)▸h);exact h1.congr_of_eventuallyEq (g.mono fun t z=>j t z) (j s q)
 . have v:=f.div c (Z0 (sP q));have n:√(Vq P s s (a s))^2=Vq P s s (a s):=s2 q.le;have p:√(Vq P s s (a s))≠0:=Z0 (sP q);have u:((a s+s*b+P.h1 s)*√(Vq P s s (a s)) - Vl P s (a s)*(Kg P s (a s) b/(2*√(Vq P s s (a s)))))/√(Vq P s s (a s))^2 =A9 P s (a s) b:=(by dsimp[A9];rw[n];have A:((a s+s*b+P.h1 s)*√(Vq P s s (a s)) - Vl P s (a s)*(Kg P s (a s) b/(2*√(Vq P s s (a s)))))/Vq P s s (a s) =((a s+s*b+P.h1 s)*√(Vq P s s (a s))^2-(1/2)*Vl P s (a s)*Kg P s (a s) b) / (Vq P s s (a s)*√(Vq P s s (a s))):=(by field_simp[p,q.ne']);rw[A,n]);exact u▸v
def Ad {v:O} (P:Vi v) (s x y t r b a d c:O):O × O:=
 let n:=K1 P s s (-x);let m:=K1 P s s y;let k:=K2 P s s (-x);let j:=K2 P s s y;let i:=Kf P s (-x) (-t);let h:=Kf P s y r;let g:=A9 P s (-x) (-t);let f:=A9 P s y r;let D:=π*(n*j-m*k);let u:=π*(i*j+n*f-(h*k+m*g));let z:=j*b-m*a;let q:=f*b+j*d-(h*a+m*c);let w:=-k*b+n*a;let p:=-g*b-k*d+(i*a+n*c);((q*D-z*u)/D^2,(p*D-w*u)/D^2)
lemma Gm {w:O} (P:Vi w) {S:Set O} {x y b a:O->O} {s i p d c:O} (A:DW x i S s) (z:DW y p S s) (g:DW b d S s) (f:DW a c S s) (r:0< Vq P s s (-x s)) (q:0< Vq P s s (y s)) (n:K8 P s (x s) (y s)≠0) : DW (fun t=>(Ky P t (x t) (y t) (b t) (a t)).1) (Ad P s (x s) (y s) i p (b s) (a s) d c).1 S s /\DW (fun t=>(Ky P t (x t) (y t) (b t) (a t)).2) (Ad P s (x s) (y s) i p (b s) (a s) d c).2 S s:=by
 have k:=B4 P A.neg r;have j:=B4 P z q;have v:DW (fun t=>π*K8 P t (x t) (y t)) (π*(Kf P s (-x s) (-i)*K2 P s s (y s)+K1 P s s (-x s)*A9 P s (y s) p - (Kf P s (y s) p*K2 P s s (-x s)+K1 P s s (y s)*A9 P s (-x s) (-i)))) S s:=((k.1.mul j.2).sub (j.1.mul k.2)).const_mul π;have m:π*K8 P s (x s) (y s)≠0:=J0 Z2.ne' n
 constructor
 . exact ((j.2.mul g).sub (j.1.mul f)).div v m
 . have u:DW (fun t=>-K2 P t t (-x t)*b t+K1 P t t (-x t)*a t) (-A9 P s (-x s) (-i)*b s-K2 P s s (-x s)*d+(Kf P s (-x s) (-i)*a s+K1 P s s (-x s)*c)) S s:=(by have h:=(k.2.neg.mul g).add (k.1.mul f);exact (show -A9 P s (-x s) (-i)*b s+-K2 P s s (-x s)*d+(Kf P s (-x s) (-i)*a s+K1 P s s (-x s)*c) =-A9 P s (-x s) (-i)*b s-K2 P s s (-x s)*d+(Kf P s (-x s) (-i)*a s+K1 P s s (-x s)*c) by ring)▸h);exact u.div v m
lemma Fp {d:O} {P:Vi d} {Z s g a f c:O} (R:P.Bounded Z) (H:Z<=1/40) (w:s∈Icc (1/2) 1) (h0:3/5<=|g|) (y:|g|<=1) (A:3/5<=|a|) (j:|a|<=1) (h8:|f|<=1) (E:|c|<=1) :
  let i:=|g-a|+|f-c|+Z
  |Kf P s g f|<=100/\|Kf (P0 d) s a c|<=100 /\
  |A9 P s g f|<=500/\|A9 (P0 d) s a c|<=500 /\
  |Kf P s g f-Kf (P0 d) s a c|<=10^4*i /\
  |A9 P s g f-A9 (P0 d) s a c|<=10^6*i:=by
 intro i;have h3:0<=Z:=l2 (o _) (R 0).1;have m:0<=i:=(by positivity);have n:P.Bounded (1/40):=fun t=>⟨(R t).1.trans H,(R t).2.1.trans H,(R t).2.2.1.trans H,(R t).2.2.2.trans H⟩;have G:(P0 d).Bounded (1/40):=fun t=>(by simp[P0]);have Y:P.Dist (P0 d) Z:=fun t=>(by simpa[P0] using R t);have b1:=Ar n Qe w y;have b2:=Ar G Qe w j;have hg:=H2 n Qe w w y;have L:=H2 G Qe w w j;have q:1/4<=Vq P s s g:=Vp n (by norm_num) w.1 w.1 h0;have p:1/4<=Vq (P0 d) s s a:=Vp G (by norm_num) w.1 w.1 A;have v:=Hq n G Y w y j
 have F:∀ (Q:Vi d) (u k:O),Q.Bounded (1/40)->|u|<=1->|k|<=1 ->
   |u+s*k+Q.h1 s|<=3/\|Kg Q s u k|<=20:=fun Q u k hQ hu hi=>by
  have b:=Ar hQ Qe w hu;have x:|s|<=1:=(by rw[Q5 (by linarith[w.1])];exact w.2);have hy:|u+s*k|<=2:=(a4 _ _).trans (by rw[a3];nlinarith only[hu,x,hi,o s,o k]);have hz:|u+s*k+Q.h1 s|<=3:=(a4 _ _).trans (by linarith[(hQ s).2.1]);have h1:|(k+Q.h2 s)*Vl Q s u|<=4:=(by have hd:|k+Q.h2 s|<=2:=(a4 _ _).trans (by linarith[(hQ s).2.2.1]);rw[a3];nlinarith only[hd,b.1,o (k+Q.h2 s),o (Vl Q s u)]);have h2:|Vm Q s u*(u+s*k+Q.h1 s)|<=6:=(by rw[a3];nlinarith only[b.2.1,hz,o (Vm Q s u),o (u+s*k+Q.h1 s)]);refine⟨hz,?_⟩;dsimp[Kg];rw[a3,Yc];have hw:|(k+Q.h2 s)*Vl Q s u+Vm Q s u*(u+s*k+Q.h1 s)|<=10:=(a4 _ _).trans (by linarith);linarith
 have J:=F P g f n y h8;have r:=F (P0 d) a c G j E;have h9:|(g+s*f+P.h1 s)-(a+s*c+(P0 d).h1 s)|<=i:=by rw[show (g+s*f+P.h1 s)-(a+s*c+(P0 d).h1 s)=(g-a)+s*(f-c)+P.h1 s by dsimp[P0];ring];have x:|s|<=1:=(by rw[Q5 (by linarith[w.1])];exact w.2);have h1:|s*(f-c)|<=|f-c|:=(by rw[a3];nlinarith only[x,o s,o (f-c)]);exact (a4 _ _).trans (Q8 ((a4 _ _).trans (Q8 Qe h1)) (R s).2.1)
 have N:|Kg P s g f-Kg (P0 d) s a c|<=24*i:=by
  rw[show Kg P s g f-Kg (P0 d) s a c=2*(((f+P.h2 s)*Vl P s g-(c+(P0 d).h2 s)*Vl (P0 d) s a) + (Vm P s g*(g+s*f+P.h1 s)-Vm (P0 d) s a*(a+s*c+(P0 d).h1 s))) by dsimp[Kg];ring,a3,Yc];have hc:|f+P.h2 s|<=2:=(a4 _ _).trans (by linarith[(n s).2.2.1]);have D:=Vh (f+P.h2 s) (c+(P0 d).h2 s) (Vl P s g) (Vl (P0 d) s a) hc b2.1;have B:=Vh (Vm P s g) (Vm (P0 d) s a) (g+s*f+P.h1 s) (a+s*c+(P0 d).h1 s) b1.2.1 r.1;have hk:|(f+P.h2 s)-(c+(P0 d).h2 s)|<=i:=(by rw[show (f+P.h2 s)-(c+(P0 d).h2 s)=(f-c)+P.h2 s by dsimp[P0];ring];exact (a4 _ _).trans (by dsimp[i];linarith[(R s).2.2.1,o (g-a)]));dsimp only at v
  have hf:|(f+P.h2 s)*Vl P s g-(c+(P0 d).h2 s)*Vl (P0 d) s a| +
    |Vm P s g*(g+s*f+P.h1 s)-Vm (P0 d) s a*(a+s*c+(P0 d).h1 s)|<=12*i:=by
   dsimp[i] at *;linarith[D,B,hk,h9,v.1,v.2.1,o (f-c),o (g-a),h3]
  exact d3 ((a4 _ _).trans hf) (by norm_num) |>.trans (by linarith)
 have X:|Vq P s s g-Vq (P0 d) s s a|<=8*i:=(by have h1:Vq P s s g-Vq (P0 d) s s a=2*(Vm P s g*Vl P s g-Vm (P0 d) s a*Vl (P0 d) s a):=(by have hr:Km P s s=P.h1 s:=(by dsimp[Km];simp);have hq:Km (P0 d) s s=0:=(by dsimp[Km,P0];simp);dsimp[Vq,Vl,Vm];rw[hr,hq];dsimp[P0];ring);rw[h1,a3,Yc];dsimp only at v;have h7:=Vh (Vm P s g) (Vm (P0 d) s a) (Vl P s g) (Vl (P0 d) s a) b1.2.1 b2.1;have hx:|Vm P s g*Vl P s g-Vm (P0 d) s a*Vl (P0 d) s a|<=4*i:=(by dsimp[i];linarith[h7,v.1,v.2.1,o (f-c)]);linarith);have x:1/2<=√(Vq P s s g):=(by rw[show (1/2:O)=√(1/4) by norm_num];exact s3 q);have U:1/2<=√(Vq (P0 d) s s a):=(by rw[show (1/2:O)=√(1/4) by norm_num];exact s3 p);have M:|√(Vq P s s g)-√(Vq (P0 d) s s a)|<=8*i:=(by have h:=Bk (by norm_num:(0:O)<1/4) q p;rw[show 2*√(1/4:O)=1 by norm_num,div_one] at h;exact h.trans X);have T:∀ (Q:Vi d) (u k:O),1/2<=√(Vq Q s s u)->|Kg Q s u k|<=20->|Kf Q s u k|<=100:=fun Q u k h6 he=>by have hp:0<4*√(Vq Q s s u):=(by linarith);dsimp[Kf];rw[Qn,Qo,Q5 hp,J3 hp];linarith
 have S:∀ (Q:Vi d) (u k:O),1/4<=Vq Q s s u->1/2<=√(Vq Q s s u)->|Vq Q s s u|<=8 ->
   |Vl Q s u|<=2->|u+s*k+Q.h1 s|<=3->|Kg Q s u k|<=20->|A9 Q s u k|<=500:=fun Q u k hm h6 hl ho hh he=>by
  have hp:0< Vq Q s s u*√(Vq Q s s u):=Qi (by linarith) (by linarith);dsimp[A9];rw[Qn,Q5 hp,J3 hp];have D:|(u+s*k+Q.h1 s)*Vq Q s s u|<=24:=(by rw[a3];nlinarith only[hh,hl,o (u+s*k+Q.h1 s),o (Vq Q s s u)]);have B:|(1/2)*Vl Q s u*Kg Q s u k|<=20:=(by rw[a3,a3,Q5 (by norm_num:(0:O)<1/2)];nlinarith only[ho,he,o (Vl Q s u),o (Kg Q s u k)]);exact (Qm _ _).trans (by nlinarith only[D,B,hm,h6])
 refine⟨T P g f x J.2,T (P0 d) a c U r.2,S P g f q x hg.1 b1.1 J.1 J.2,S (P0 d) a c p U L.1 b2.1 r.1 r.2,?_,?_⟩
 . dsimp[Kf];have z:=Aq (-Kg P s g f) (-Kg (P0 d) s a c) (4*√(Vq P s s g)) (4*√(Vq (P0 d) s s a)) (Ma:=20) (by norm_num:(0:O)<2) (by rw[Qo];exact r.2) (by rw[Q5 (by linarith:0<4*√(Vq P s s g))];linarith) (by rw[Q5 (by linarith:0<4*√(Vq (P0 d) s s a))];linarith);rw[show -Kg P s g f - -Kg (P0 d) s a c=-(Kg P s g f-Kg (P0 d) s a c) by ring,Qo,show 4*√(Vq P s s g)-4*√(Vq (P0 d) s s a)=4*(√(Vq P s s g)-√(Vq (P0 d) s s a)) by ring,a3,Q5 (by norm_num:(0:O)<4)] at z;linarith[z,N,M,m]
 . have K:|Vq P s s g*√(Vq P s s g)-Vq (P0 d) s s a*√(Vq (P0 d) s s a)|<=100*i:=(by have h5:|√(Vq (P0 d) s s a)|<=3:=(by rw[Q6 (s1 _)];exact (s3 (by linarith[(sA L.1).2]:Vq (P0 d) s s a<=9)).trans (by norm_num));exact (Vh _ _ _ _ hg.1 h5).trans (by linarith[M,X,m]));have hn:|(a+s*c+(P0 d).h1 s)*Vq (P0 d) s s a-(1/2)*Vl (P0 d) s a*Kg (P0 d) s a c|<=44:=(by have ha:|(a+s*c+(P0 d).h1 s)*Vq (P0 d) s s a|<=24:=(by rw[a3];nlinarith only[r.1,L.1,o (a+s*c+(P0 d).h1 s),o (Vq (P0 d) s s a)]);have hb:|(1/2)*Vl (P0 d) s a*Kg (P0 d) s a c|<=20:=(by rw[a3,a3,Q5 (by norm_num:(0:O)<1/2)];nlinarith only[b2.1,r.2,o (Vl (P0 d) s a),o (Kg (P0 d) s a c)]);exact (Qm _ _).trans (by linarith));have hj:|((g+s*f+P.h1 s)*Vq P s s g-(1/2)*Vl P s g*Kg P s g f) - ((a+s*c+(P0 d).h1 s)*Vq (P0 d) s s a-(1/2)*Vl (P0 d) s a*Kg (P0 d) s a c)|<=100*i:=(by rw[show ((g+s*f+P.h1 s)*Vq P s s g-(1/2)*Vl P s g*Kg P s g f) - ((a+s*c+(P0 d).h1 s)*Vq (P0 d) s s a-(1/2)*Vl (P0 d) s a*Kg (P0 d) s a c) =((g+s*f+P.h1 s)*Vq P s s g-(a+s*c+(P0 d).h1 s)*Vq (P0 d) s s a) - (1/2)*(Vl P s g*Kg P s g f-Vl (P0 d) s a*Kg (P0 d) s a c) by ring];have D:=Vh (g+s*f+P.h1 s) (a+s*c+(P0 d).h1 s) (Vq P s s g) (Vq (P0 d) s s a) J.1 L.1;have B:=Vh (Vl P s g) (Vl (P0 d) s a) (Kg P s g f) (Kg (P0 d) s a c) b1.1 r.2;dsimp only at v;have h4:|(1/2)*(Vl P s g*Kg P s g f-Vl (P0 d) s a*Kg (P0 d) s a c)|<=34*i:=(by rw[a3,Q5 (by norm_num:(0:O)<1/2)];dsimp[i] at *;linarith[B,N,v.1,o (f-c),m]);exact (Qm _ _).trans (by linarith[D,h4,X,h9,m]));have z:=Aq ((g+s*f+P.h1 s)*Vq P s s g-(1/2)*Vl P s g*Kg P s g f) ((a+s*c+(P0 d).h1 s)*Vq (P0 d) s s a-(1/2)*Vl (P0 d) s a*Kg (P0 d) s a c) (Vq P s s g*√(Vq P s s g)) (Vq (P0 d) s s a*√(Vq (P0 d) s s a)) (Ma:=44) (by norm_num:(0:O)<1/8) hn (by rw[Q5 (Qi (by linarith) (by linarith))];nlinarith only[q,x]) (by rw[Q5 (Qi (by linarith) (by linarith))];nlinarith only[p,U]);dsimp[A9];have W:|((g+s*f+P.h1 s)*Vq P s s g-1/2*Vl P s g*Kg P s g f) - ((a+s*c+(P0 d).h1 s)*Vq (P0 d) s s a-1/2*Vl (P0 d) s a*Kg (P0 d) s a c)|/(1/8:O) + 44*|Vq P s s g*√(Vq P s s g)-Vq (P0 d) s s a*√(Vq (P0 d) s s a)|/(1/8:O)^2<=10^6*i:=(by have hv:∀ u:O,u/(1/8:O)=8*u:=fun u=>(by ring);have ht:∀ u:O,u/(1/8:O)^2=64*u:=fun u=>(by ring);rw[hv,ht];linarith[hj,K,m]);exact z.trans W
lemma Hz {δ:O} {P:Vi δ} {η s x n y v dx w dy J A b z a D d B c:O} (hP:P.Bounded η) (hj:η<=1/40) (hs:s∈Icc (1/2) 1) (hx:x∈Icc (3/5) 1) (h9:n∈Icc (3/5) 1) (hy:y∈Icc (3/5) 1) (h8:v∈Icc (3/5) 1) (jz:|dx|<=1) (j4:|w|<=1) (jy:|dy|<=1) (j3:|J|<=1) (hp:|A|<=20000) (L:|b|<=20000) (ho:|z|<=20000) (K:|a|<=20000) (j6:|D|<=10^6) (h0:|d|<=10^6) (j5:|B|<=10^6) (Z:|c|<=10^6) :
  let T:=|x-n|+|y-v|+|dx-w|+|dy-J|+|A-b|+|z-a|+|D-d|+|B-c|+η
  |(Ad P s x y dx dy A z D B).1-(Ad (P0 δ) s n v w J b a d c).1|<=10^32*T /\
  |(Ad P s x y dx dy A z D B).2-(Ad (P0 δ) s n v w J b a d c).2|<=10^32*T:=by
 intro T;have j9:0<=η:=l2 (o _) (hP 0).1;have h7:0<=T:=(by positivity);have hf:P.Bounded (1/40):=fun t=>⟨(hP t).1.trans hj,(hP t).2.1.trans hj,(hP t).2.2.1.trans hj,(hP t).2.2.2.trans hj⟩;have ht:(P0 δ).Bounded (1/40):=fun t=>(by simp[P0]);have hu:P.Dist (P0 δ) η:=fun t=>(by simpa[P0] using hP t);have hl:3/5<=|-x|/\|-x|<=1:=(by rw[Qo,Q5 (by linarith[hx.1])];exact hx);have N:3/5<=|-n|/\|-n|<=1:=(by rw[Qo,Q5 (by linarith[h9.1])];exact h9);have hk:3/5<=|y|/\|y|<=1:=(by rw[Q5 (by linarith[hy.1])];exact hy);have M:3/5<=|v|/\|v|<=1:=(by rw[Q5 (by linarith[h8.1])];exact h8);have hn:=Kr hf Qe hs hs hl.1 hl.2;have hm:=Kr hf Qe hs hs hk.1 hk.2;have G:=Kr ht Qe hs hs N.1 N.2;have F:=Kr ht Qe hs hs M.1 M.2;have hd:=G7 hf ht hu hs hs hl.1 hl.2 N.1 N.2;have hg:=G7 hf ht hu hs hs hk.1 hk.2 M.1 M.2;have E:=Fp hP hj hs hl.1 hl.2 N.1 N.2 (by rw[Qo];exact jz) (by rw[Qo];exact j4);have H:=Fp hP hj hs hk.1 hk.2 M.1 M.2 jy j3;have jl:|-x - -n|=|x-n|:=(by rw[show -x - -n=-(x-n) by ring,Qo]);have jm:|-dx - -w|=|dx-w|:=(by rw[show -dx - -w=-(dx-w) by ring,Qo]);dsimp only at hd hg E H;rw[jl] at hd;rw[jl,jm] at E;let W:=K1 P s s (-x);let R:=K2 P s s (-x);let S:=K1 P s s y;let U:=K2 P s s y;let j:=K1 (P0 δ) s s (-n);let f:=K2 (P0 δ) s s (-n);let g:=K1 (P0 δ) s s v;let i:=K2 (P0 δ) s s v;let hc:=Kf P s (-x) (-dx);let h3:=A9 P s (-x) (-dx);let h4:=Kf P s y dy;let hb:=A9 P s y dy;let q:=Kf (P0 δ) s (-n) (-w);let k:=A9 (P0 δ) s (-n) (-w);let m:=Kf (P0 δ) s v J;let p:=A9 (P0 δ) s v J;let D1:=π*K8 P s x y;let Y:=π*K8 (P0 δ) s n v;let h5:=π*(hc*U+W*hb-(h4*R+S*h3));let Q:=π*(q*i+j*p-(m*f+g*k));have r:|x-n|+|dx-w|+η<=T/\|y-v|+|dy-J|+η<=T/\|x-n|+η<=T/\|y-v|+η<=T:=(by dsimp only[T];refine⟨?_,?_,?_,?_⟩ <;> linarith only[o (x-n),o (y-v),o (dx-w),o (dy-J),o (A-b),o (z-a),o (D-d),o (B-c),j9]);have ja:(3:O)<π:=pi_gt_three;have hh:π<4:=pi_lt_four;have j8:3/1000<=|D1|:=(by have h:=B0 hf Qe hs.1 hs.2 hx.1 hx.2 hy.1 hy.2;dsimp[D1];rw[a3,Q5 Z2,Y9 (by linarith only[h])];nlinarith only[h,ja]);have j7:3/1000<=|Y|:=(by have h:=B0 ht Qe hs.1 hs.2 h9.1 h9.2 h8.1 h8.2;dsimp[Y];rw[a3,Q5 Z2,Y9 (by linarith only[h])];nlinarith only[h,ja]);have hv:∀ {a1 a2 b1 b2:O},|a1|<=10->|a2|<=10->|b1|<=10->|b2|<=10->|π*(a1*b2-a2*b1)|<=800:=fun {a1 a2 b1 b2} q5 q4 q3 q2=>(by rw[a3,Q5 Z2];have:|a1*b2-a2*b1|<=200:=(Qm _ _).trans (by rw[a3,a3];nlinarith only[q5,q4,q3,q2,o a1,o a2,o b1,o b2]);nlinarith only[hh,this,o (a1*b2-a2*b1)]);have jx:|D1|<=800:=hv hn.1 hm.1 hn.2.1 hm.2.1;have hw:|Y|<=800:=hv G.1 F.1 G.2.1 F.2.1;have hi:|D1-Y|<=40000*T:=(by dsimp[D1,Y];rw[← mul_sub,a3,Q5 Z2];have hE:|K8 P s x y-K8 (P0 δ) s n v|<=10000*T:=(by rw[show K8 P s x y-K8 (P0 δ) s n v=(W*U-j*i)-(S*R-g*f) by dsimp[K8,W,R,S,U,j,f,g,i];ring];exact (Qm _ _).trans (by linarith only[Vh W j U i hn.1 F.2.1,Vh S g R f hm.1 G.2.1,hd.1,hd.2.1,hg.1,hg.2.1,r.2.2.1,r.2.2.2,h7]));nlinarith only[hh,hE,o (K8 P s x y-K8 (P0 δ) s n v)]);have jw:|D1^2-Y^2|<=10^8*T:=by rw[show D1^2-Y^2=D1*D1-Y*Y by ring];exact (Vh D1 Y D1 Y jx hw).trans (by linarith only[hi,h7])
 have he:|Q|<=10^5:=by
  dsimp[Q];rw[a3,Q5 Z2]
  have jk:|q*i+j*p-(m*f+g*k)|<=12000:=
   (Qm _ _).trans (Q8 (a4 _ _) (a4 _ _)) |>.trans (by
    rw[a3,a3,a3,a3];nlinarith only[E.2.1,F.2.1,G.1,H.2.2.2.1,H.2.1,G.2.1,F.1,E.2.2.2.1,o q,o i,o j,o p,o m,o f,o g,o k])
  nlinarith only[hh,jk,o (q*i+j*p-(m*f+g*k))]
 have jt:|h5-Q|<=10^8*T:=by
  dsimp[h5,Q];rw[← mul_sub,a3,Q5 Z2]
  have jg:|(hc*U+W*hb-(h4*R+S*h3))-(q*i+j*p-(m*f+g*k))|<=25*10^6*T:=by
   rw[show (hc*U+W*hb-(h4*R+S*h3))-(q*i+j*p-(m*f+g*k)) =((hc*U-q*i)+(W*hb-j*p))-((h4*R-m*f)+(S*h3-g*k)) by ring]
   exact (Qm _ _).trans (Q8 (a4 _ _) (a4 _ _)) |>.trans (by
    linarith only[Vh hc q U i E.1 F.2.1,Vh W j hb p hn.1 H.2.2.2.1,Vh h4 m R f H.1 G.2.1,Vh S g h3 k hm.1 E.2.2.2.1,E.2.2.2.2.1,E.2.2.2.2.2,H.2.2.2.2.1,H.2.2.2.2.2,hd.1,hd.2.1,hg.1,hg.2.1,r.1,r.2.1,r.2.2.1,r.2.2.2,h7])
  nlinarith only[hh,jg,o ((hc*U+W*hb-(h4*R+S*h3))-(q*i+j*p-(m*f+g*k)))]
 have hr:∀ {u1 u2 v1 v2 du1 du2 dv1 dv2:O},
   |u1|<=10->|u2|<=10->|v1|<=10->|v2|<=10 ->
   |du1|<=500->|du2|<=500->|dv1|<=500->|dv2|<=500 ->
   |u1-u2|<=200*T->|v1-v2|<=200*T->|du1-du2|<=10^6*T->|dv1-dv2|<=10^6*T ->
   |((du1*A+u1*D+(dv1*z+v1*B))*D1-(u1*A+v1*z)*h5)/D1^2 - ((du2*b+u2*d+(dv2*a+v2*c))*Y-(u2*b+v2*a)*Q)/Y^2|<=10^32*T:=by
  intro u1 u2 v1 v2 du1 du2 dv1 dv2 j2 jj hz jh jc jo jb jn jp ji jr jq;let N1:=u1*A+v1*z;let N2:=u2*b+v2*a;let ha:=du1*A+u1*D+(dv1*z+v1*B);let X:=du2*b+u2*d+(dv2*a+v2*c);have h6:|A-b|<=T/\|z-a|<=T/\|D-d|<=T/\|B-c|<=T:=(by dsimp only[T];refine⟨?_,?_,?_,?_⟩ <;> linarith only[o (x-n),o (y-v),o (dx-w),o (dy-J),o (A-b),o (z-a),o (D-d),o (B-c),j9]);have q7:|N1|<=10^6:=(a4 _ _).trans (by rw[a3,a3];nlinarith only[j2,hz,hp,ho,o u1,o v1,o A,o z]);have q6:|N2|<=10^6:=(a4 _ _).trans (by rw[a3,a3];nlinarith only[jj,jh,L,K,o u2,o v2,o b,o a]);have jv:|ha|<=10^8:=(a4 _ _).trans (Q8 (a4 _ _) (a4 _ _)) |>.trans (by rw[a3,a3,a3,a3];nlinarith only[jc,j2,jb,hz,hp,j6,ho,j5,o du1,o u1,o dv1,o v1,o A,o D,o z,o B]);have ju:|X|<=10^8:=(a4 _ _).trans (Q8 (a4 _ _) (a4 _ _)) |>.trans (by rw[a3,a3,a3,a3];nlinarith only[jo,jj,jn,jh,L,h0,K,Z,o du2,o u2,o dv2,o v2,o b,o d,o a,o c]);have q1:|N1-N2|<=10^7*T:=(by rw[show N1-N2=(u1*A-u2*b)+(v1*z-v2*a) by dsimp[N1,N2];ring];exact (a4 _ _).trans (by linarith only[Vh u1 u2 A b j2 L,Vh v1 v2 z a hz K,jp,ji,h6.1,h6.2.1,h7]));have js:|ha-X|<=10^11*T:=(by rw[show ha-X=((du1*A-du2*b)+(u1*D-u2*d))+((dv1*z-dv2*a)+(v1*B-v2*c)) by dsimp[ha,X];ring];exact (a4 _ _).trans (Q8 (a4 _ _) (a4 _ _)) |>.trans (by linarith only[Vh du1 du2 A b jc L,Vh u1 u2 D d j2 h0,Vh dv1 dv2 z a jb K,Vh v1 v2 B c hz Z,jp,ji,jr,jq,h6.1,h6.2.1,h6.2.2.1,h6.2.2.2,h7]));have je:|X*Y-N2*Q|<=10^12:=(Qm _ _).trans (by rw[a3 X Y,a3 N2 Q];nlinarith only[ju,hw,q6,he,o X,o Y,o N2,o Q]);have jf:|(ha*D1-N1*h5)-(X*Y-N2*Q)|<=10^15*T:=(by rw[show (ha*D1-N1*h5)-(X*Y-N2*Q)=(ha*D1-X*Y)-(N1*h5-N2*Q) by ring];exact (Qm _ _).trans (by linarith only[Vh ha X D1 Y jv hw,Vh N1 N2 h5 Q q7 he,hi,js,jt,q1,h7]));have jd:=Aq (ha*D1-N1*h5) (X*Y-N2*Q) (D1^2) (Y^2) (Ma:=10^12) (by positivity:(0:O)<(3/1000)^2) je (by rw[Qq];nlinarith only[j8]) (by rw[Qq];nlinarith only[j7]);have h1:∀ u:O,u/(3/1000:O)^2=(10^6/9)*u:=fun u=>(by ring);have h2:∀ u:O,u/((3/1000:O)^2)^2=(10^12/81)*u:=fun u=>(by ring);rw[h1,h2] at jd;linarith only[jd,jf,jw,h7]
 constructor
 .
  have hq:=hr (u1:=U) (u2:=i) (v1:=-S) (v2:=-g) (du1:=hb) (du2:=p) (dv1:=-h4) (dv2:=-m)
   hm.2.1 F.2.1 (by rw[Qo];exact hm.1) (by rw[Qo];exact F.1)
   H.2.2.1 H.2.2.2.1 (by rw[Qo];linarith only[H.1]) (by rw[Qo];linarith only[H.2.1])
   (by linarith only[hg.2.1,r.2.2.2]) (by rw[show -S - -g=-(S-g) by ring,Qo];linarith only[hg.1,r.2.2.2])
   (by linarith only[H.2.2.2.2.2,r.2.1]) (by rw[show -h4 - -m=-(h4-m) by ring,Qo];linarith only[H.2.2.2.2.1,r.2.1,h7])
  convert hq using 2;dsimp only[Ad,D1,Y,h5,Q,K8,W,R,S,U,j,f,g,i,hc,h3,h4,hb,q,k,m,p];congr 1 <;> (congr 1;ring)
 . have hq:=hr (u1:=-R) (u2:=-f) (v1:=W) (v2:=j) (du1:=-h3) (du2:=-k) (dv1:=hc) (dv2:=q) (by rw[Qo];exact hn.2.1) (by rw[Qo];exact G.2.1) hn.1 G.1 (by rw[Qo];exact E.2.2.1) (by rw[Qo];exact E.2.2.2.1) (by linarith only[E.1]) (by linarith only[E.2.1]) (by rw[show -R - -f=-(R-f) by ring,Qo];linarith only[hd.2.1,r.2.2.1]) (by linarith only[hd.1,r.2.2.1]) (by rw[show -h3 - -k=-(h3-k) by ring,Qo];linarith only[E.2.2.2.2.2,r.1]) (by linarith only[E.2.2.2.2.1,r.1,h7]);convert hq using 2;dsimp only[Ad,D1,Y,h5,Q,K8,W,R,S,U,j,f,g,i,hc,h3,h4,hb,q,k,m,p];congr 1 <;> (congr 1;ring)
def V:O:=1/10^18
def Vo:O:=1-3*V
abbrev Ve:Set O:=Icc Vo 1
lemma Vf:(0:O)< V/\V<=1/6/\(3/4:O)<=Vo/\Vo<1:=by dsimp[V,Vo];norm_num
lemma Vt {s:O} (a:s∈Ve):s∈Icc (3/4) 1:=⟨l2 Vf.2.2.1 a.1,a.2⟩
lemma Vd {s:O} (a:s∈Ve):s∈Icc (1/2) 1:=⟨by linarith[Vf.2.2.1,a.1],a.2⟩
lemma Vi.Bounded.mono {f b a:O} {P:Vi f} (d:P.Bounded b) (c:b<=a) : P.Bounded a:=fun t =>
 ⟨(d t).1.trans c,(d t).2.1.trans c,(d t).2.2.1.trans c,(d t).2.2.2.trans c⟩
lemma Bz {c s d:O} (P:Vi c) (n:1-c<=s) (h:1-c<=d) : (∀ b,K1 P s d b=K1 (P0 c) s d b/\K2 P s d b=K2 (P0 c) s d b /\Do P s d b=Do (P0 c) s d b/\Dp P s d b=Dp (P0 c) s d b) /\(∀ x y B A,Au P s d x y B A=Au (P0 c) s d x y B A /\Bv P s d x y B A=Bv (P0 c) s d x y B A) /\(∀ x y m k,Ky P s x y m k=Ky (P0 c) s x y m k):=by
 have G:∀ t a,1-c<=t->1-c<=a ->Km P t a=Km (P0 c) t a/\Kv P t a=Kv (P0 c) t a:=by
  intro t a j i;have w:∀ u∈uIcc (0:O) 1,1-c<=t+u*(a-t):=fun u r=>by rw[u0 Wy] at r;rw[show t+u*(a-t)=(1-u)*t+u*a by ring];nlinarith only[j,i,r.1,r.2]
  constructor
  . dsimp[Km,P0];rw[i2 (g:=fun _=>(0:O)) (fun u r=>P.supp1 _ (Zg (w u r)))]
  . dsimp[Kv,P0];rw[i2 (g:=fun _=>(0:O)) (fun u r=>by rw[P.supp2 _ (Zg (w u r)),J9])];simp
 have q:∀ t a b,1-c<=t->1-c<=a ->K1 P t a b=K1 (P0 c) t a b/\K2 P t a b=K2 (P0 c) t a b /\Do P t a b=Do (P0 c) t a b/\Dp P t a b=Dp (P0 c) t a b:=(by intro t a b j i;have K:=P.supp0 t (Zg j);have D:=P.supp0 a (Zg i);have J:=P.supp1 t (Zg j);have H:=P.supp2 t (Zg j);have z:=G t a j i;have v:Vl P t b=Vl (P0 c) t b/\Vl P a b=Vl (P0 c) a b /\Vm P t b=Vm (P0 c) t b:=(by simp[Vl,Vm,P0,K,D,J]);have F:Kc P t b=Kc (P0 c) t b/\K5 P t b=K5 (P0 c) t b:=(by simp[Kc,K5,P0,v.1,v.2.2,H]);have E:Vq P t a b=Vq (P0 c) t a b/\A6 P t a b=A6 (P0 c) t a b:=(by simp[Vq,A6,v.1,v.2.1,v.2.2,z.1,z.2]);refine⟨?_,?_,?_,?_⟩ <;> simp[K1,K2,Do,Dp,v.1,v.2.2,F.1,F.2,E.1,E.2]);refine⟨fun b=>q s d b n h,fun x y B A=>⟨?_,?_⟩,fun x y m k=>?_⟩
 . dsimp[Au];refine i2 fun p f=>?_;rw[u0 Wy] at f;have j:1-c<=s+p*(d-s):=(by rw[show s+p*(d-s)=(1-p)*s+p*d by ring];nlinarith only[n,h,f.1,f.2]);dsimp[Ah];rw[(q _ d (-x) j h).2.2.1,(q _ d y j h).2.2.1]
 . dsimp[Bv];refine i2 fun p f=>?_;rw[u0 Wy] at f;have j:1-c<=s+p*(d-s):=(by rw[show s+p*(d-s)=(1-p)*s+p*d by ring];nlinarith only[n,h,f.1,f.2]);dsimp[Ah];rw[(q _ d (-x) j h).2.2.2,(q _ d y j h).2.2.2]
 . dsimp[Ky,K8];rw[(q s s (-x) n n).1,(q s s (-x) n n).2.1,(q s s y n n).1,(q s s y n n).2.1]
lemma Af {d:Type*} [TopologicalSpace d] [FirstCountableTopology d] {S:Set d} (m:IsCompact S) {F:d->O->O} (i:l (fun q:d × O=>F q.1 q.2) (S×ˢIcc (0:O) 1)) : l (fun p=>∫ a in (0:O)..1,F p a/√(a*(1-a))) S:=by
 obtain⟨B,n⟩:=(Ec (m.prod Q2)) i;have j:Integrable (fun a:O=>1/√(a*(1-a))) (volume.restrict (Ioc (0:O) 1)):=(V1 Wy).mp K3;intro g c;simp_rw[i1 Wy];refine V0 (bound:=fun a=>B*(1/√(a*(1-a)))) ?_ ?_ (j.const_mul B) ?_
 .
  filter_upwards [n1] with p h
  have k:l (fun a=>F p a) (Icc (0:O) 1):=i.comp (kP kI) fun a b=>⟨h,b⟩;exact (((k.mono i0).aestronglyMeasurable Q1).mul j.aestronglyMeasurable).congr (Jt fun a=>by change F p a*(1/√(a*(1-a)))=_;ring)
 .
  filter_upwards [n1] with p h
  change ∀ᵐ a ∂volume.restrict (Ioc (0:O) 1),‖F p a/√(a*(1-a))‖<=B*(1/√(a*(1-a)));rw[ib Q1];refine Jt fun a b=>?_;rw[Qr,Qt (s1 _),Y4];exact d1 (n (p,a) ⟨h,i0 b⟩) (s1 _)
 . rw[ib Q1];refine Jt fun a b=>?_;exact ((i (g,a) ⟨c,i0 b⟩).comp (f:=fun p=>(p,a)) (continuousWithinAt_id.prodMk Jr) fun p h=>⟨h,i0 b⟩).div_const _
lemma Ap {a b:O} (m:a<=b) {F:O->O->O} (K:l (fun p:O × O=>F p.1 p.2) (Icc a b×ˢIcc a b)) : l (fun s=>∫ g in s..b,F s g) (Icc a b):=by
 have R:IsCompact (Icc a b×ˢIcc a b):=Q2.prod Q2;obtain⟨B,W⟩:=(Ec R) K;have A:=Jv.mp (R.uniformContinuousOn_of_continuous K);intro c d;rw[Ju];intro n z;obtain⟨r,T,J⟩:=A (n/(2*(b-a+1))) (by have:0<=b-a:=Qf.mpr m;positivity);refine⟨min r (n/(2*(|B|+1))),Y6 T (by positivity),fun s k H=>?_⟩;have q:|s-c| < min r (n/(2*(|B|+1))):=by simpa[dist_eq] using H
 have j:∀ t∈Icc a b,∀ u v,u∈Icc a b->v∈Icc a b ->IntervalIntegrable (fun g=>F t g) volume u v:=fun t S u v N M =>
  (K.comp (kP kI) fun g f =>
   ⟨S,by rcases le_total u v with h | h <;> [rw[u0 h] at f;rw[Zi h] at f] <;>
    exact⟨l2 (by first | exact N.1 | exact M.1) f.1,l2 f.2 (by first | exact M.2 | exact N.2)⟩⟩).intervalIntegrable
 have Q:=i7 (j s k c s d k) (j s k s b k (W5.mpr m));have w:(∫ g in s..b,F s g)-(∫ g in c..b,F c g) =(∫ g in c..b,(F s g-F c g)) - ∫ g in c..s,F s g:=(by rw[i5 (j s k c b d (W5.mpr m)) (j c d c b d (W5.mpr m))];linarith);rw[dist_eq,w];have E:|∫ g in c..b,(F s g-F c g)|<=n/(2*(b-a+1))*(b-c):=by have L:=i4 (C:=n/(2*(b-a+1))) (a:=c) (b:=b) fun g f=>(by rw[Q4 d.2] at f;have i:g∈Icc a b:=⟨l2 d.1 f.1.le,f.2⟩;have U:dist (s,g) (c,g)< r:=(by rw[Jy,Jz,Y0 Yu,dist_eq];exact l3 q (Qa _ _));rw[n2];exact Yz (by simpa[dist_eq] using J (s,g) ⟨k,i⟩ (c,g) ⟨d,i⟩ U));rwa[n2,Q6 (Qf.mpr d.2)] at L
 have D:|∫ g in c..s,F s g|<=|B| *|s-c|:=by
  have X:=i4 (C:=|B|) (a:=c) (b:=s) fun g f=>by
   have i:g∈Icc a b:=by
    rcases le_total c s with h | h
    . rw[Q4 h] at f;exact⟨l2 d.1 f.1.le,l2 f.2 k.2⟩
    . rw[uIoc_of_ge h] at f;exact⟨l2 k.1 f.1.le,l2 f.2 d.2⟩
   exact (W (s,g) ⟨k,i⟩).trans (V7 B)
  rwa[n2] at X
 have y:n/(2*(b-a+1))*(b-c)< n/2:=(by have P:(0:O)< b-a+1:=(by linarith);have G:b-c< b-a+1:=(by linarith[d.1]);rw[div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) (by norm_num)];nlinarith only[z,G]);have x:|B| *|s-c| < n/2:=(by have L:=(lt_div_iff₀ (by positivity:(0:O)<2*(|B|+1))).mp (l3 q (Qb _ _));nlinarith only[L,o (s-c)]);exact (Qm _ _).trans_lt (by linarith only[E,D,y,x])
lemma Kz {P:Vi V} (J:P.Bounded (1/40)) {x y m k:O->O} (H:l x Ve) (G:l y Ve) (F:l m Ve) (E:l k Ve) (t:∀ σ∈Ve,x σ∈Icc (3/5) 1) (r:∀ σ∈Ve,y σ∈Icc (3/5) 1) : l (fun p:O × O=>Gh P p.1 p.2 (x p.2) (y p.2) (m p.2) (k p.2)) (Ve×ˢVe) /\l (fun p:O × O=>H0 P p.1 p.2 (x p.2) (y p.2) (m p.2) (k p.2)) (Ve×ˢVe) /\l (fun p:O × O=>Au P p.1 p.2 (x p.2) (y p.2) (m p.2) (k p.2)) (Ve×ˢVe) /\l (fun p:O × O=>Bv P p.1 p.2 (x p.2) (y p.2) (m p.2) (k p.2)) (Ve×ˢVe) /\l (fun p:O × O=>Fc P p.1 p.2 (x p.2) (y p.2) (m p.2) (k p.2)) (Ve×ˢVe) /\l (fun p:O × O=>H6 P p.1 p.2 (x p.2) (y p.2) (m p.2) (k p.2)) (Ve×ˢVe):=by let S:Set ((O × O) × O):=(Ve×ˢVe)×ˢIcc (0:O) 1;have u:l (fun q:(O × O) × O=>q.1.1+q.2*(q.1.2-q.1.1)) S:=(Co (by fun_prop:Continuous _));have b:l (fun q:(O × O) × O=>q.1.2) S:=(Co (by fun_prop:Continuous _));have D:l (fun q:(O × O) × O=>-x q.1.2) S:=(H.comp b fun q a=>a.1.2).neg;have B:l (fun q:(O × O) × O=>y q.1.2) S:=G.comp b fun q a=>a.1.2;have d:l (fun q:(O × O) × O=>m q.1.2) S:=F.comp b fun q a=>a.1.2;have c:l (fun q:(O × O) × O=>k q.1.2) S:=E.comp b fun q a=>a.1.2;have h:∀ q∈S,∀ v:O,3/5<=|v|->0< Vq P (q.1.1+q.2*(q.1.2-q.1.1)) q.1.2 v:=fun q a v w=>(by have z:=(Vd a.1.1).1;have j:=(Vd a.1.2).1;have A:1/2<=q.1.1+q.2*(q.1.2-q.1.1):=(by rw[show q.1.1+q.2*(q.1.2-q.1.1)=(1-q.2)*q.1.1+q.2*q.1.2 by ring];nlinarith only[z,j,a.2.1,a.2.2]);linarith[Vp (s:=q.1.1+q.2*(q.1.2-q.1.1)) (σ:=q.1.2) J (by norm_num) A j w]);have g:=Vu P u b D fun q a=>h q a (-x q.1.2) (by rw[Qo,Q5 (by linarith[(t q.1.2 a.1.2).1])];exact (t q.1.2 a.1.2).1);have f:=Vu P u b B fun q a=>h q a (y q.1.2) (by rw[Q5 (by linarith[(r q.1.2 a.1.2).1])];exact (r q.1.2 a.1.2).1);have n:IsCompact (Ve×ˢVe):=Q2.prod Q2;have i:l (fun q:(O × O) × O=>1-q.2) S:=(Co (by fun_prop:Continuous _));exact⟨Af n ((g.1.mul d).add (f.1.mul c)).neg,Af n ((g.2.1.mul d).add (f.2.1.mul c)).neg,Af n (i.mul ((g.2.2.1.mul d).add (f.2.2.1.mul c)).neg),Af n (i.mul ((g.2.2.2.1.mul d).add (f.2.2.2.1.mul c)).neg),Af n ((i.pow 2).mul ((g.2.2.2.2.1.mul d).add (f.2.2.2.2.1.mul c)).neg),Af n ((i.pow 2).mul ((g.2.2.2.2.2.mul d).add (f.2.2.2.2.2.mul c)).neg)⟩
lemma Ht {P:Vi V} {s c x y m k:O} (q:P.Bounded (1/40)) (H:s∈Icc (1/2) 1) (f:c∈Icc (1/2) 1) (G:x∈Icc (3/5) 1) (E:y∈Icc (3/5) 1) (v:|m|<=1) (u:|k|<=1) :
  |Fc P s c x y m k|<=4*10^5/\|H6 P s c x y m k|<=4*10^5:=by
 have j:3/5<=|-x|/\|-x|<=1:=(by rw[Qo,Q5 (by linarith[G.1])];exact G);have i:3/5<=|y|/\|y|<=1:=(by rw[Q5 (by linarith[E.1])];exact E);have d:∀ a∈Icc (0:O) 1,s+a*(c-s)∈Icc (1/2) 1:=fun a b=>(by rw[show s+a*(c-s)=(1-a)*s+a*c by ring];exact⟨by nlinarith only[H.1,f.1,b.1,b.2],by nlinarith only[H.2,f.2,b.1,b.2]⟩);have t:l (fun a:O=>s+a*(c-s)) (Icc 0 1):=(Co (by fun_prop:Continuous _));have z:=Vu P t kC kC fun a b=>(by linarith[Vp q (by norm_num) (d a b).1 f.1 j.1]);have w:=Vu P t kC kC fun a b=>by linarith[Vp q (by norm_num) (d a b).1 f.1 i.1]
 have h:∀ {F:O->O},l F (Icc (0:O) 1)->(∀ a∈Ioo (0:O) 1,|F a|<=10^5) ->
   |∫ a in (0:O)..1,F a/√(a*(1-a))|<=4*10^5:=fun {F} J B=>by
  have K:=Ak (C:=10^5) J B;nlinarith only[K,pi_lt_four]
 have A:l (fun a:O=>(1-a)^2) (Icc 0 1):=(Co (by fun_prop:Continuous _))
 constructor
 . exact h (A.mul ((z.2.2.2.2.1.mul kC).add (w.2.2.2.2.1.mul kC)).neg) fun a b=>by have r:=d a (e b);have D:=(Kr q Qe r f j.1 j.2).2.2.2.2.1;have p:=(Kr q Qe r f i.1 i.2).2.2.2.2.1;have n:(1-a)^2<=1:=(by nlinarith only[b.1,b.2]);dsimp[Aj];rw[a3,Q6 (q0 _),Qo];have g:|Db P (s+a*(c-s)) c (-x)*m+Db P (s+a*(c-s)) c y*k|<=10^5:=(a4 _ _).trans (by rw[a3,a3];nlinarith only[D,p,v,u,o m,o k,o (Db P (s+a*(c-s)) c (-x)),o (Db P (s+a*(c-s)) c y)]);nlinarith only[n,g,o (Db P (s+a*(c-s)) c (-x)*m+Db P (s+a*(c-s)) c y*k)]
 . exact h (A.mul ((z.2.2.2.2.2.mul kC).add (w.2.2.2.2.2.mul kC)).neg) fun a b=>by have r:=d a (e b);have D:=(Kr q Qe r f j.1 j.2).2.2.2.2.2;have p:=(Kr q Qe r f i.1 i.2).2.2.2.2.2;have n:(1-a)^2<=1:=(by nlinarith only[b.1,b.2]);dsimp[Aj];rw[a3,Q6 (q0 _),Qo];have g:|Dc P (s+a*(c-s)) c (-x)*m+Dc P (s+a*(c-s)) c y*k|<=10^5:=(a4 _ _).trans (by rw[a3,a3];nlinarith only[D,p,v,u,o m,o k,o (Dc P (s+a*(c-s)) c (-x)),o (Dc P (s+a*(c-s)) c y)]);nlinarith only[n,g,o (Dc P (s+a*(c-s)) c (-x)*m+Dc P (s+a*(c-s)) c y*k)]
def H7 (s:O):O:=π*((Kf (P0 V) s (-xo s) (-Vr s)*Vr s+K1 (P0 V) s s (-xo s)*Am s) + (Kf (P0 V) s (xo s) (Vr s)*Vr s+K1 (P0 V) s s (xo s)*Am s)) + (-Au (P0 V) s s (xo s) (xo s) (Vr s) (Vr s) + ∫ a in s..1,Fc (P0 V) s a (xo a) (xo a) (Vr a) (Vr a))
lemma D9 : (∀ s∈Ve,DW (H8 V) (H7 s) Ve s) /\l H7 Ve /\(∀ s∈Ve,|H8 V s|<=100/\|H7 s|<=10^4):=by
 have m:(P0 V).Bounded (1/40):=Vi.bounded_zero V (by norm_num);have h8:(P0 V).Dist (P0 V) 0:=fun _=>(by simp[P0]);have p:l xo Ve:=fun t _=>(Cw (Ke t).continuousAt);have k:l Vr Ve:=fun t _=>(Cw (Ku t).continuousAt)
 have w:l Am Ve:=by
  have hc:Continuous Am:=by
   unfold Am;refine Continuous.div (by fun_prop) (by fun_prop) fun t=>?_;have:0<1+t^2:=by positivity
   positivity
  exact (Co hc)
 have d:∀ c∈Ve,xo c∈Icc (3/5) 1:=fun c g=>(by have h:=Ks (Vd g).1 (Vd g).2;exact⟨by linarith[h.1],by linarith[h.2.1]⟩);have j:∀ c∈Ve,|Vr c|<=1:=fun c g=>by have h:=Ks (Vd g).1 (Vd g).2;rw[Qp];constructor <;> linarith[h.2.2.1,h.2.2.2]
 have G:∀ c∈Ve,|Am c|<=1:=fun c g=>by
  have h1:=(Vd g).1;have h2:=(Vd g).2;have X:0<1+c^2:=(by positivity);have r:0<(1+c^2)^2*√(1+c^2):=by positivity
  have h4:1<=(1+c^2)^2*√(1+c^2):=by
   have W:1<=√(1+c^2):=by
    have:(1:O)^2<=√(1+c^2)^2:=by rw[s2 X.le];nlinarith only[q0 c]
    nlinarith only[this,s1 (1+c^2)]
   nlinarith only[W,q0 c]
  dsimp[Am];rw[Qn,Q5 r];have Y:|2*c^2-1|<=1:=(by rw[Qp];constructor <;> nlinarith only[h1,h2]);exact (J2 r).mpr (l2 Y h4)
 have z:=Kz m p p k k d d;have y:∀ s∈Ve,0< Vq (P0 V) s s (-xo s):=fun s i=>(by have h:=d s i;have hq:=Vp (s:=s) (σ:=s) (ξ:=-xo s) m (by norm_num) (Vd i).1 (Vd i).1 (by rw[Qo,Q5 (by linarith[h.1])];exact h.1);linarith only[hq]);have x:∀ s∈Ve,0< Vq (P0 V) s s (xo s):=fun s i=>(by have h:=d s i;have hq:=Vp (s:=s) (σ:=s) (ξ:=xo s) m (by norm_num) (Vd i).1 (Vd i).1 (by rw[Q5 (by linarith[h.1])];exact h.1);linarith only[hq]);have h3:∀ s∈Ve,DW (H8 V) (H7 s) Ve s:=fun s i=>by have hh:=(B4 (P0 V) (S:=Ve) (Dw (Ke s).neg) (y s i)).1;have hg:=(B4 (P0 V) (S:=Ve) (Dw (Ke s)) (x s i)).1;have h1:DW (fun t=>-Gh (P0 V) t t (xo t) (xo t) (Vr t) (Vr t)) (π*((Kf (P0 V) s (-xo s) (-Vr s)*Vr s+K1 (P0 V) s s (-xo s)*Am s) + (Kf (P0 V) s (xo s) (Vr s)*Vr s+K1 (P0 V) s s (xo s)*Am s))) Ve s:=(by have he:(fun t=>-Gh (P0 V) t t (xo t) (xo t) (Vr t) (Vr t)) =fun t=>π*(K1 (P0 V) t t (-xo t)*Vr t+K1 (P0 V) t t (xo t)*Vr t):=(by ext t;exact (H1 (P0 V) t (xo t) (xo t) (Vr t) (Vr t)).1);rw[he];exact ((hh.mul (Dw (Ku s))).add (hg.mul (Dw (Ku s)))).const_mul π);have h2:DW (fun t=>∫ c in t..1,Au (P0 V) t c (xo c) (xo c) (Vr c) (Vr c)) (-Au (P0 V) s s (xo s) (xo s) (Vr s) (Vr s) + ∫ c in s..1,Fc (P0 V) s c (xo c) (xo c) (Vr c) (Vr c)) Ve s:=Vy Vf.2.2.2 i z.2.2.1 z.2.2.2.2.1 (fun t ht c g=>(At m (Vt ht) (Vt g) (d c g) (d c g)).2.2.1);exact h1.add h2
 have h5:l H7 Ve:=by
  have h7:=(Vu (P0 V) (ft:=fun s=>s) (fσ:=fun s=>s) (fξ:=fun s=>-xo s) kI kI p.neg y).1;have h6:=(Vu (P0 V) (ft:=fun s=>s) (fσ:=fun s=>s) (fξ:=xo) kI kI p x).1
  have L:∀ {ξ dξ:O->O},l ξ Ve->l dξ Ve->(∀ s∈Ve,3/5<=|ξ s|) ->l (fun s=>Kf (P0 V) s (ξ s) (dξ s)) Ve:=fun {ξ dξ} J M h9=>by
   have cL:l (fun s=>Vl (P0 V) s (ξ s)) Ve:=(kI.mul J).add kC;have hj:l (fun s=>Vm (P0 V) s (ξ s)) Ve:=J.add kC;have cQ:l (fun s=>Vq (P0 V) s s (ξ s)) Ve:=(J.add ((Cc (Ae (P0 V)).1) (kI.prodMk kI))).mul (cL.add cL);have hi:l (fun s=>Kg (P0 V) s (ξ s) (dξ s)) Ve:=kM (((M.add kC).mul cL).add (hj.mul ((J.add (kI.mul M)).add kC)))
   exact hi.neg.div (kM cQ.sqrt) fun s i =>
    J0 (by norm_num) (Z0 (sP (by linarith[Vp m (by norm_num) (Vd i).1 (Vd i).1 (h9 s i)])))
  have Q:=L (ξ:=fun s=>-xo s) (dξ:=fun s=>-Vr s) p.neg k.neg fun s i=>(by rw[Qo,Q5 (by linarith[(d s i).1])];exact (d s i).1);have P:=L (ξ:=xo) (dξ:=Vr) p k fun s i=>(by rw[Q5 (by linarith[(d s i).1])];exact (d s i).1);have D:l (fun s=>-Au (P0 V) s s (xo s) (xo s) (Vr s) (Vr s)) Ve:=(z.2.2.1.comp (kI.prodMk kI) fun s i=>⟨i,i⟩).neg;have H:l (fun s=>∫ c in s..1,Fc (P0 V) s c (xo c) (xo c) (Vr c) (Vr c)) Ve:=Ap (Yz Vf.2.2.2) z.2.2.2.2.1;exact (kM (((Q.mul k).add (h7.mul w)).add ((P.mul k).add (h6.mul w)))).add (D.add H)
 refine⟨h3,h5,fun s i=>⟨?_,?_⟩⟩
 . have n:=Vd i;have A:=d s i;have q:=j s i;have v:3/5<=|-xo s|/\|-xo s|<=1:=(by rw[Qo,Q5 (by linarith[A.1])];exact A);have u:3/5<=|xo s|/\|xo s|<=1:=(by rw[Q5 (by linarith[A.1])];exact A);have T:=(Kr m Qe n n v.1 v.2).1;have R:=(Kr m Qe n n u.1 u.2).1;have hG:|-Gh (P0 V) s s (xo s) (xo s) (Vr s) (Vr s)|<=80:=(by rw[(H1 (P0 V) s (xo s) (xo s) (Vr s) (Vr s)).1,a3,Q5 Z2];have U:|K1 (P0 V) s s (-xo s)*Vr s+K1 (P0 V) s s (xo s)*Vr s|<=20:=(a4 _ _).trans (by rw[a3,a3];nlinarith only[T,R,q,o (Vr s),o (K1 (P0 V) s s (-xo s)),o (K1 (P0 V) s s (xo s))]);nlinarith only[pi_lt_four,U,o (K1 (P0 V) s s (-xo s)*Vr s+K1 (P0 V) s s (xo s)*Vr s)]);have hI:|∫ c in s..1,Au (P0 V) s c (xo c) (xo c) (Vr c) (Vr c)|<=8000*(1-s):=(by have h:=i4 (C:=8000) (a:=s) (b:=1) fun c g=>(by rw[Q4 i.2] at g;have f:c∈Ve:=⟨l2 i.1 g.1.le,g.2⟩;rw[n2];exact (B9 m m h8 n (Vd f) (d c f) (d c f) (d c f) (d c f) (j c f) (j c f) (j c f) (j c f)).1);rwa[n2,Q6 (Qf.mpr i.2)] at h);have B:1-s<=3*V:=(by have:=i.1;dsimp[Vo] at this;linarith);have N:8000*(3*V)<=1:=(by dsimp[V];norm_num);dsimp[H8];exact (a4 _ _).trans (by linarith only[hG,hI,B,N])
 . have n:=Vd i;have A:=d s i;have q:=j s i;have K:=G s i;have v:3/5<=|-xo s|/\|-xo s|<=1:=(by rw[Qo,Q5 (by linarith[A.1])];exact A);have u:3/5<=|xo s|/\|xo s|<=1:=(by rw[Q5 (by linarith[A.1])];exact A);have T:=(Kr m Qe n n v.1 v.2).1;have R:=(Kr m Qe n n u.1 u.2).1;have h0:=(Fp m Qe n v.1 v.2 v.1 v.2 (by rw[Qo];exact q) (by rw[Qo];exact q)).1;have Z:=(Fp m Qe n u.1 u.2 u.1 u.2 q q).1;have F:|π*((Kf (P0 V) s (-xo s) (-Vr s)*Vr s+K1 (P0 V) s s (-xo s)*Am s) + (Kf (P0 V) s (xo s) (Vr s)*Vr s+K1 (P0 V) s s (xo s)*Am s))|<=1000:=(by rw[a3,Q5 Z2];have ha:|Kf (P0 V) s (-xo s) (-Vr s)*Vr s+K1 (P0 V) s s (-xo s)*Am s|<=110:=(a4 _ _).trans (by rw[a3,a3];nlinarith only[h0,q,T,K,o (Vr s),o (Am s),o (Kf (P0 V) s (-xo s) (-Vr s)),o (K1 (P0 V) s s (-xo s))]);have hb:|Kf (P0 V) s (xo s) (Vr s)*Vr s+K1 (P0 V) s s (xo s)*Am s|<=110:=(a4 _ _).trans (by rw[a3,a3];nlinarith only[Z,q,R,K,o (Vr s),o (Am s),o (Kf (P0 V) s (xo s) (Vr s)),o (K1 (P0 V) s s (xo s))]);have hd:=(a4 _ _).trans (Q8 ha hb);nlinarith only[pi_lt_four,hd,o ((Kf (P0 V) s (-xo s) (-Vr s)*Vr s+K1 (P0 V) s s (-xo s)*Am s)+(Kf (P0 V) s (xo s) (Vr s)*Vr s+K1 (P0 V) s s (xo s)*Am s))]);have hf:|-Au (P0 V) s s (xo s) (xo s) (Vr s) (Vr s)|<=8000:=(by rw[Qo];exact (B9 m m h8 n n A A A A q q q q).1);have hI:|∫ c in s..1,Fc (P0 V) s c (xo c) (xo c) (Vr c) (Vr c)|<=4*10^5*(1-s):=(by have h:=i4 (C:=4*10^5) (a:=s) (b:=1) fun c g=>(by rw[Q4 i.2] at g;have f:c∈Ve:=⟨l2 i.1 g.1.le,g.2⟩;rw[n2];exact (Ht m n (Vd f) (d c f) (d c f) (j c f) (j c f)).1);rwa[n2,Q6 (Qf.mpr i.2)] at h);have B:1-s<=3*V:=(by have:=i.1;dsimp[Vo] at this;linarith);have N:4*10^5*(3*V)<=1:=(by dsimp[V];norm_num);have E:|-Au (P0 V) s s (xo s) (xo s) (Vr s) (Vr s) + ∫ c in s..1,Fc (P0 V) s c (xo c) (xo c) (Vr c) (Vr c)|<=8001:=(a4 _ _).trans (by linarith only[hf,hI,B,N]);dsimp[H7];exact (a4 _ _).trans (by linarith only[F,E])
def Vj:C(Ve,Fin 4->O):=
 ⟨fun s=>![xo s.1,xo s.1,Vr s.1,Vr s.1],by
  refine continuous_pi fun i=>?_
  have b:Continuous (fun s:Ve=>xo s.1):=(Yi.mpr fun t=>(Ke t).continuousAt).comp continuous_subtype_val;have a:Continuous (fun s:Ve=>Vr s.1):=(Yi.mpr fun t=>(Ku t).continuousAt).comp continuous_subtype_val;fin_cases i
  . exact b
  . exact b
  . exact a
  . exact a⟩
def Bl:Set C(Ve,Fin 4->O):={Z | dist Z Vj<=1/20/\∀ s:Ve,1-V<=s.1->Z s=Vj s}
lemma Hx:IsClosed Bl:=by
 have g:IsClosed {Z:C(Ve,Fin 4->O) | dist Z Vj<=1/20}:=Metric.isClosed_closedBall
 have a:∀ s:Ve,Continuous (fun Z:C(Ve,Fin 4->O)=>Z s):=fun s =>
  Metric.continuous_iff.mpr fun Z c b=>⟨c,b,fun W d=>(Zd s).trans_lt d⟩
 have f:IsClosed {Z:C(Ve,Fin 4->O) | ∀ s:Ve,1-V<=s.1->Z s=Vj s}:=by
  have:{Z:C(Ve,Fin 4->O) | ∀ s:Ve,1-V<=s.1->Z s=Vj s} =⋂ s:{s:Ve // 1-V<=s.1},{Z:C(Ve,Fin 4->O) | Z s.1=Vj s.1}:=by ext Z;simp
  rw[this];exact isClosed_iInter fun s=>isClosed_eq (a s.1) cK
 exact g.inter f
def D0 (s:O):Ve:=⟨max Vo (min s 1),⟨Qc _ _,max_le (Yz Vf.2.2.2) (Qb _ _)⟩⟩
lemma Gu {s:O} (a:s∈Ve):(D0 s).1=s:=by dsimp[D0];rw[min_eq_left a.2,max_eq_right a.1]
lemma Dk:Continuous D0:=Continuous.subtype_mk (cK.max (Wc.min cK)) _
def Ze (Z:C(Ve,Fin 4->O)) (s:O):Fin 4->O:=Z (D0 s)
lemma Ax (Z:C(Ve,Fin 4->O)) {s:O} (a:s∈Ve):Ze Z s=Z ⟨s,a⟩:=by dsimp[Ze];congr 1;exact Subtype.ext (Gu a)
lemma Vg (Z:C(Ve,Fin 4->O)) (i:Fin 4):Continuous (fun s=>Ze Z s i):=(continuous_apply i).comp (Z.continuous.comp Dk)
lemma Vn {Z:C(Ve,Fin 4->O)} (m:Z∈Bl) {s:O} (a:s∈Ve) : Ze Z s 0∈Icc (3/5) 1/\Ze Z s 1∈Icc (3/5) 1 /\
  |Ze Z s 2|<=1/\|Ze Z s 3|<=1:=by
 have h:∀ i:Fin 4,|Ze Z s i-Vj ⟨s,a⟩ i|<=1/20:=fun i=>(by rw[Ax Z a];have d:=Zd (f:=Z) (g:=Vj) ⟨s,a⟩;have c:dist (Z ⟨s,a⟩ i) (Vj ⟨s,a⟩ i)<=dist (Z ⟨s,a⟩) (Vj ⟨s,a⟩):=Zh _ _ i;rw[dist_eq] at c;linarith only[d,c,m.1]);have b:=Ks (Vd a).1 (Vd a).2;have k:=sA (h 0);have d:=sA (h 1);have c:=sA (h 2);have j:=sA (h 3);simp only[Vj,ContinuousMap.coe_mk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at k d c j;exact⟨⟨by linarith only[b.1,k.1],by linarith only[b.2.1,k.2]⟩,⟨by linarith only[b.1,d.1],by linarith only[b.2.1,d.2]⟩,sB ⟨by linarith only[b.2.2.1,c.1],by linarith only[b.2.2.2,c.2]⟩,sB ⟨by linarith only[b.2.2.1,j.1],by linarith only[b.2.2.2,j.2]⟩⟩
def De (v:Fin 4->O):Fin 4->O:=![v 1,v 0,v 3,v 2]
def G8 (Z:C(Ve,Fin 4->O)):C(Ve,Fin 4->O):=
 ⟨fun s=>De (Z s),by
  refine continuous_pi fun i=>?_
  fin_cases i
  . exact (continuous_apply 1).comp Z.continuous
  . exact (continuous_apply 0).comp Z.continuous
  . exact (continuous_apply 3).comp Z.continuous
  . exact (continuous_apply 2).comp Z.continuous⟩
lemma M8 {Z:C(Ve,Fin 4->O)} (h:Z∈Bl):G8 Z∈Bl:=by
 have f:∀ v w:Fin 4->O,dist (De v) (De w)=dist v w:=fun v w=>(by have c:∀ a b:Fin 4->O,dist (De a) (De b)<=dist a b:=fun a b=>(by rw[dist_pi_le_iff Yu];intro i;fin_cases i <;> exact Zh a b _);have d:∀ a:Fin 4->O,De (De a)=a:=fun a=>(by ext i;fin_cases i <;> rfl);exact le_antisymm (c v w) (by simpa[d] using c (De v) (De w)));have g:G8 Vj=Vj:=(by ext s i;fin_cases i <;> rfl);refine⟨?_,fun s j=>?_⟩
 . rw[← g,ContinuousMap.dist_le (by norm_num)];intro s;change dist (De (Z s)) (De (Vj s))<=1/20;rw[f];exact (Zd s).trans h.1
 . ext i;change De (Z s) i=Vj s i;rw[h.2 s j];fin_cases i <;> rfl
def Bd (Z:C(Ve,Fin 4->O)) (s:O):O:=xo 1 - ∫ a in s..1,Ze Z a 2
def Be (Z:C(Ve,Fin 4->O)) (s:O):O:=xo 1 - ∫ a in s..1,Ze Z a 3
abbrev Bb (P:Vi V) (Z:C(Ve,Fin 4->O)) (s a:O):=Au P s a (Ze Z a 0) (Ze Z a 1) (Ze Z a 2) (Ze Z a 3)
abbrev B7 (P:Vi V) (Z:C(Ve,Fin 4->O)) (s a:O):=Bv P s a (Ze Z a 0) (Ze Z a 1) (Ze Z a 2) (Ze Z a 3)
abbrev Gi (P:Vi V) (Z:C(Ve,Fin 4->O)) (s a:O):=Fc P s a (Ze Z a 0) (Ze Z a 1) (Ze Z a 2) (Ze Z a 3)
abbrev Gj (P:Vi V) (Z:C(Ve,Fin 4->O)) (s a:O):=H6 P s a (Ze Z a 0) (Ze Z a 1) (Ze Z a 2) (Ze Z a 3)
def Kn (P:Vi V) (Z:C(Ve,Fin 4->O)) (s:O):O:=H8 V s+Fh P s - ∫ a in s..1,Bb P Z s a
def Ko (P:Vi V) (Z:C(Ve,Fin 4->O)) (s:O):O:=Fi P s - ∫ a in s..1,B7 P Z s a
def Ba (P:Vi V) (Z:C(Ve,Fin 4->O)) (s:O):Fin 4->O:=
 let b:=Bd Z s;let a:=Be Z s;let v:=Ky P s b a (Kn P Z s) (Ko P Z s);![b,a,v.1,v.2]
lemma A2 {Z:C(Ve,Fin 4->O)} (G:Z∈Bl) : (∀ s:O,DA (Bd Z) (Ze Z s 2) s/\DA (Be Z) (Ze Z s 3) s) /\(∀ s∈Ve,|Bd Z s-xo s|<=3*V*dist Z Vj/\|Be Z s-xo s|<=3*V*dist Z Vj /\Bd Z s∈Icc (3/5) 1/\Be Z s∈Icc (3/5) 1):=by
 have g:∀ s:O,xo s=xo 1 - ∫ c in s..1,Vr c:=fun s=>(by have r:=Jp (f:=xo) (f':=Vr) (a:=s) (b:=1) (fun t _=>Ke t) ((Yi.mpr fun t=>(Ku t).continuousAt).intervalIntegrable s 1);linarith only[r]);refine⟨fun s=>⟨?_,?_⟩,fun s m=>?_⟩
 . have h:=(intervalIntegral.integral_hasDerivAt_left (f:=fun c=>Ze Z c 2) (a:=s) (b:=1) ((Vg Z 2).intervalIntegrable s 1) ((Vg Z 2).stronglyMeasurableAtFilter _ _) (Vg Z 2).continuousAt).const_sub (xo 1);exact (show -(-Ze Z s 2)=Ze Z s 2 by ring)▸h
 . have h:=(intervalIntegral.integral_hasDerivAt_left (f:=fun c=>Ze Z c 3) (a:=s) (b:=1) ((Vg Z 3).intervalIntegrable s 1) ((Vg Z 3).stronglyMeasurableAtFilter _ _) (Vg Z 3).continuousAt).const_sub (xo 1);exact (show -(-Ze Z s 3)=Ze Z s 3 by ring)▸h
 .
  have j:∀ i:Fin 4,∀ F:O->O,(F=fun c=>Ze Z c i)->(i=2\/i=3) ->
    |(xo 1 - ∫ c in s..1,F c)-xo s|<=3*V*dist Z Vj:=fun i F H E=>by
   subst H;rw[g s];have n:(xo 1 - ∫ c in s..1,Ze Z c i)-(xo 1 - ∫ c in s..1,Vr c) =∫ c in s..1,(Vr c-Ze Z c i):=(by rw[i5 ((Yi.mpr fun t=>(Ku t).continuousAt).intervalIntegrable s 1) ((Vg Z i).intervalIntegrable s 1)];ring);rw[n]
   have u:=i4 (f:=fun c=>Vr c-Ze Z c i) (C:=dist Z Vj) (a:=s) (b:=1) fun c k=>by
    rw[Q4 m.2] at k;have d:c∈Ve:=⟨l2 m.1 k.1.le,k.2⟩;rw[Ax Z d,n2];have A:Vj ⟨c,d⟩ i=Vr c:=by rcases E with rfl | rfl <;> rfl
    rw[← A,← dist_eq,dist_comm];exact (Zh (Z ⟨c,d⟩) (Vj ⟨c,d⟩) i).trans (Zd (⟨c,d⟩:Ve))
   rw[n2,Q6 (Qf.mpr m.2)] at u;have q:1-s<=3*V:=(by have:=m.1;dsimp[Vo] at this;linarith);nlinarith only[u,q,Yu (x:=Z) (y:=Vj)]
  have D:|Bd Z s-xo s|<=3*V*dist Z Vj:=j 2 _ rfl (Zf rfl);have B:|Be Z s-xo s|<=3*V*dist Z Vj:=j 3 _ rfl (Zg rfl);have z:=Ks (Vd m).1 (Vd m).2
  have p:3*V*dist Z Vj<=1/20:=by
   have:3*V<=1:=by dsimp[V];norm_num
   nlinarith only[this,G.1,Yu (x:=Z) (y:=Vj)]
  have w:=sA (D.trans p);have v:=sA (B.trans p);exact⟨D,B,⟨by linarith only[z.1,w.1],by linarith only[z.2.1,w.2]⟩,⟨by linarith only[z.1,v.1],by linarith only[z.2.1,v.2]⟩⟩
lemma M0 {D:O} (hi:0< D) (h5:∀ (p n:Vi V) (d:O),p.Bounded (min (1/40) (V/16))->n.Bounded (min (1/40) (V/16)) ->p.Dist n d->∀ s:O,1/2<=s ->
    |Fh p s-Fh n s|<=D*d/\|Fi p s-Fi n s|<=D*d /\
    |Fy p s-Fy n s|<=D*d/\|Fz p s-Fz n s|<=D*d) :
  let r:=min (1/40) (min (V/16) (1/(D+1)));(∀ (P:Vi V) (Z:C(Ve,Fin 4->O)),P.Bounded r->Z∈Bl->l (Ba P Z) Ve) /\
  (∀ (s:O) (u:s∈Ve),Ba (P0 V) Vj s=Vj ⟨s,u⟩) /\
  (∀ (P:Vi V) (Z:C(Ve,Fin 4->O)),Z∈Bl->∀ (s:O) (u:s∈Ve),1-V<=s->Ba P Z s=Vj ⟨s,u⟩) /\
  (∀ (p n:Vi V) (d:O) (m j:C(Ve,Fin 4->O)),p.Bounded r->n.Bounded r->p.Dist n d ->m∈Bl->j∈Bl->∀ s∈Ve,dist (Ba p m s) (Ba n j s)<=(1/4)*dist m j+(10^15+8000*D)*d) /\
  (∀ (P:Vi V) (Z:C(Ve,Fin 4->O)),P.Bounded r->Z∈Bl->∀ s∈Ve,Ba P.neg (G8 Z) s=De (Ba P Z s)):=by
 intro r;have y:r<=min (1/40) (V/16):=Y7 (Qa _ _) ((Qb _ _).trans (Qa _ _));have q:r<=1/40:=Qa _ _;have X:r<=V/16:=(Qb _ _).trans (Qa _ _);have hj:r<=1/(D+1):=(Qb _ _).trans (Qb _ _);have jc:(P0 V).Bounded r:=Vi.bounded_zero V (by dsimp[r,V];positivity);have jb:Vj∈Bl:=⟨by simp,fun _ _=>rfl⟩;have Q:∀ (s:O) (u:s∈Ve),Ba (P0 V) Vj s=Vj ⟨s,u⟩:=fun s u=>(by have W:Bd Vj s=xo s:=(by have h:=(A2 jb).2 s u;rw[Jz,J9] at h;linarith only[(sA h.1).1,(sA h.1).2]);have U:Be Vj s=xo s:=(by have h:=(A2 jb).2 s u;rw[Jz,J9] at h;linarith only[(sA h.2.1).1,(sA h.2.1).2]);have hv:Fh (P0 V) s=0/\Fi (P0 V) s=0:=(by have h1:∀ t,F5 (P0 V) t=0/\F6 (P0 V) t=0:=fun t=>(by simp[F5,F6]);exact⟨by simp[Fh,h1],by simp[Fi,h1]⟩);have ha:Kn (P0 V) Vj s=-Gh (P0 V) s s (xo s) (xo s) (Vr s) (Vr s):=(by have j2:(∫ k in s..1,Bb (P0 V) Vj s k) =∫ k in s..1,Au (P0 V) s k (xo k) (xo k) (Vr k) (Vr k):=i2 fun k c=>(by rw[u0 u.2] at c;dsimp[Bb];rw[Ax Vj ⟨l2 u.1 c.1,c.2⟩];rfl);dsimp[Kn,H8];rw[hv.1,j2];ring);have h9:Ko (P0 V) Vj s=-H0 (P0 V) s s (xo s) (xo s) (Vr s) (Vr s):=(by have j2:(∫ k in s..1,B7 (P0 V) Vj s k) =∫ k in s..1,Bv (P0 V) s k (xo k) (xo k) (Vr k) (Vr k):=i2 fun k c=>(by rw[u0 u.2] at c;dsimp[B7];rw[Ax Vj ⟨l2 u.1 c.1,c.2⟩];rfl);have j3:=Hh V s;dsimp[Mc] at j3;dsimp[Ko];rw[hv.2,j2];linarith);have hk:=Ks (Vd u).1 (Vd u).2;have j9:K8 (P0 V) s (xo s) (xo s)≠0:=Z1 (l4 (B0 (jc.mono q) Qe (Vd u).1 (Vd u).2 (by linarith[hk.1]) (by linarith[hk.2.1]) (by linarith[hk.1]) (by linarith[hk.2.1])) (by norm_num));have hE:=Hw (P0 V) j9 (by rw[← (H1 (P0 V) s (xo s) (xo s) (Vr s) (Vr s)).1,← ha]) (by rw[← (H1 (P0 V) s (xo s) (xo s) (Vr s) (Vr s)).2,← h9]);ext i;dsimp[Ba];rw[W,U,← hE];fin_cases i <;> rfl);refine⟨?_,Q,?_,?_,?_⟩
 .
  intro P Z hP M;have hp:=Kz (hP.mono q) (Co (Vg Z 0)) (Co (Vg Z 1)) (Co (Vg Z 2)) (Co (Vg Z 3)) (fun k c=>(Vn M c).1) (fun k c=>(Vn M c).2.1);have hc:l (Bd Z) Ve:=fun s _=>(Cw ((A2 M).1 s).1.continuousAt);have hb:l (Be Z) Ve:=fun s _=>(Cw ((A2 M).1 s).2.continuousAt);have H:=(Hf Vf.1 Vf.2.1 (hP.mono X) Qe).1
  have hg:l (Kn P Z) Ve:=((show l (H8 V) Ve from fun s u=>(D9.1 s u).continuousWithinAt).add (show l (Fh P) Ve from fun s u=>(Cw (H s (Vd u).1).2.2.1.continuousAt))).sub (show l (fun s=>∫ k in s..1,Bb P Z s k) Ve from fun s u=>(Vy Vf.2.2.2 u hp.2.2.1 hp.2.2.2.2.1 fun t ht k c =>
      (At (hP.mono q) (Vt ht) (Vt c) (Vn M c).1 (Vn M c).2.1).2.2.1).continuousWithinAt)
  have hf:l (Ko P Z) Ve:=(show l (Fi P) Ve from fun s u=>(Cw (H s (Vd u).1).2.2.2.continuousAt)).sub (show l (fun s=>∫ k in s..1,B7 P Z s k) Ve from fun s u=>(Vy Vf.2.2.2 u hp.2.2.2.1 hp.2.2.2.2.2 fun t ht k c =>
      (At (hP.mono q) (Vt ht) (Vt c) (Vn M c).1 (Vn M c).2.1).2.2.2).continuousWithinAt)
  have ho:=Vu P (ft:=fun s=>s) (fσ:=fun s=>s) (fξ:=fun s=>-Bd Z s)
   kI kI hc.neg fun s u=>by
   have h:=((A2 M).2 s u).2.2.1;have hq:=Vp (s:=s) (σ:=s) (ξ:=-Bd Z s) (hP.mono q) (by norm_num) (Vd u).1 (Vd u).1 (by rw[Qo,Q5 (by linarith[h.1])];exact h.1);linarith only[hq]
  have hn:=Vu P (ft:=fun s=>s) (fσ:=fun s=>s) (fξ:=Be Z)
   kI kI hb fun s u=>by
   have h:=((A2 M).2 s u).2.2.2;have hq:=Vp (s:=s) (σ:=s) (ξ:=Be Z s) (hP.mono q) (by norm_num) (Vd u).1 (Vd u).1 (by rw[Q5 (by linarith[h.1])];exact h.1);linarith only[hq]
  have hx:l (fun s=>π*K8 P s (Bd Z s) (Be Z s)) Ve:=kM ((ho.1.mul hn.2.1).sub (hn.1.mul ho.2.1))
  have hw:∀ s∈Ve,π*K8 P s (Bd Z s) (Be Z s)≠0:=fun s u =>
   J0 Z2.ne' (Z1 (l4 (B0 (hP.mono q) Qe (Vd u).1 (Vd u).2 ((A2 M).2 s u).2.2.1.1 ((A2 M).2 s u).2.2.1.2 ((A2 M).2 s u).2.2.2.1 ((A2 M).2 s u).2.2.2.2) (by norm_num)))
  have jf:l (fun s=>(Ky P s (Bd Z s) (Be Z s) (Kn P Z s) (Ko P Z s)).1) Ve:=((hn.2.1.mul hg).sub (hn.1.mul hf)).div hx hw;have je:l (fun s=>(Ky P s (Bd Z s) (Be Z s) (Kn P Z s) (Ko P Z s)).2) Ve:=((ho.2.1.neg.mul hg).add (ho.1.mul hf)).div hx hw;refine continuousOn_pi.mpr fun i=>?_;fin_cases i
  . exact hc
  . exact hb
  . exact jf
  . exact je
 . intro P Z M s u v;rw[← Q s u];dsimp[Ba];have h4:∀ k∈uIcc s 1,Ze Z k=Ze Vj k:=fun k c=>(by rw[u0 u.2] at c;have E:k∈Ve:=⟨l2 u.1 c.1,c.2⟩;rw[Ax Z E,Ax Vj E,M.2 ⟨k,E⟩ (l2 v c.1)]);have W:Bd Z s=Bd Vj s:=(by dsimp[Bd];congr 1;exact i2 fun k c=>by rw[h4 k c]);have U:Be Z s=Be Vj s:=(by dsimp[Be];congr 1;exact i2 fun k c=>by rw[h4 k c]);have K:Fh P s=0/\Fi P s=0/\Fh (P0 V) s=0/\Fi (P0 V) s=0:=(by have h1:∀ τ∈uIcc (0:O) (3*V),F5 P (s+τ)=0/\F6 P (s+τ)=0:=fun τ T=>(by rw[u0 (by linarith[Vf.1])] at T;exact⟨(An P (Zg (by linarith[v,T.1]))).1,(An P (Zg (by linarith[v,T.1]))).2.1⟩);have h0:∀ τ,F5 (P0 V) τ=0/\F6 (P0 V) τ=0:=fun τ=>(by simp[F5,F6]);exact⟨by dsimp[Fh];rw[i2 (g:=fun _=>(0:O)) (fun τ T=>by simp[(h1 τ T).1]),i9],by dsimp[Fi];rw[i2 (g:=fun _=>(0:O)) (fun τ T=>by simp[(h1 τ T).2]),i9],by simp[Fh,h0],by simp[Fi,h0]⟩);have ha:Kn P Z s=Kn (P0 V) Vj s:=(by dsimp[Kn];rw[K.1,K.2.2.1];congr 1;refine i2 fun k c=>?_;dsimp[Bb];rw[h4 k c];rw[u0 u.2] at c;exact ((Bz P v (l2 v c.1)).2.1 _ _ _ _).1);have h9:Ko P Z s=Ko (P0 V) Vj s:=(by dsimp[Ko];rw[K.2.1,K.2.2.2];congr 1;refine i2 fun k c=>?_;dsimp[B7];rw[h4 k c];rw[u0 u.2] at c;exact ((Bz P v (l2 v c.1)).2.1 _ _ _ _).2);rw[W,U,ha,h9,(Bz P v v).2.2]
 .
  intro p n d m j L x hD G B s u;have hm:0<=d:=l2 (o _) (hD s).1;have hh:0<=dist m j:=Yu;have hu:1-s<=3*V:=by have:=u.1;dsimp[Vo] at this;linarith
  have A:|Bd m s-Bd j s|<=3*V*dist m j/\|Be m s-Be j s|<=3*V*dist m j:=by
   have j5:∀ i:Fin 4,|(xo 1 - ∫ k in s..1,Ze m k i)-(xo 1 - ∫ k in s..1,Ze j k i)|<=3*V*dist m j:=fun i=>by
    rw[show (xo 1 - ∫ k in s..1,Ze m k i)-(xo 1 - ∫ k in s..1,Ze j k i) =∫ k in s..1,(Ze j k i-Ze m k i) by
     rw[i5 ((Vg j i).intervalIntegrable s 1) ((Vg m i).intervalIntegrable s 1)];ring]
    have h:=i4 (f:=fun k=>Ze j k i-Ze m k i) (C:=dist m j) (a:=s) (b:=1) fun k c=>(by rw[Q4 u.2] at c;have E:k∈Ve:=⟨l2 u.1 c.1.le,c.2⟩;rw[Ax m E,Ax j E,n2,← dist_eq,dist_comm];exact (Zh _ _ i).trans (Zd (⟨k,E⟩:Ve)));rw[n2,Q6 (Qf.mpr u.2)] at h;nlinarith only[h,hu,hh]
   exact⟨j5 2,j5 3⟩
  have H:=h5 p n d (L.mono y) (x.mono y) hD s (Vd u).1;have N:|Fh n s|<=1/\|Fi n s|<=1:=(by have h0:=h5 n (P0 V) r (x.mono y) (jc.mono y) (fun t=>by simpa[P0] using x t) s (Vd u).1;have hz:Fh (P0 V) s=0/\Fi (P0 V) s=0:=⟨by simp[Fh,F5],by simp[Fi,F6]⟩;rw[hz.1,hz.2,Jc,Jc] at h0;have h1:D*r<=1:=(by have j7:(0:O)< D+1:=(by linarith);have hr:=d3 hj hi.le;rw[Y4] at hr;exact hr.trans ((J2 j7).mpr (by linarith)));exact⟨h0.1.trans h1,h0.2.1.trans h1⟩);have hl:∀ {F:O->O} {C:O},0<=C->(∀ k∈Ve,|F k|<=C)->|∫ k in s..1,F k|<=3*V*C:=fun {F C} hC hF=>(by have h:=i4 (f:=F) (C:=C) (a:=s) (b:=1) fun k c=>(by rw[Q4 u.2] at c;rw[n2];exact hF k ⟨l2 u.1 c.1.le,c.2⟩);rw[n2,Q6 (Qf.mpr u.2)] at h;nlinarith only[h,hu,hC]);have S:|∫ k in s..1,Bb n j s k|<=1/\|∫ k in s..1,B7 n j s k|<=1:=by have j4:3*V*8000<=1:=(by dsimp[V];norm_num);have jg:n.Dist n 0:=fun _=>(by simp);have ja:∀ k∈Ve,|Bb n j s k|<=8000/\|B7 n j s k|<=8000:=fun k c=>(by have b:=Vn B c;have h:=B9 (x.mono q) (x.mono q) jg (Vd u) (Vd c) b.1 b.1 b.2.1 b.2.1 b.2.2.1 b.2.2.1 b.2.2.2 b.2.2.2;exact⟨h.1,h.2.1⟩);exact⟨(hl (by norm_num) fun k c=>(ja k c).1).trans j4,(hl (by norm_num) fun k c=>(ja k c).2).trans j4⟩
  have h6:|Kn n j s|<=200/\|Ko n j s|<=200:=by
   refine⟨?_,?_⟩
   . dsimp[Kn];exact (Qm _ _).trans (Q8 ((a4 _ _).trans (Q8 (D9.2.2 s u).1 N.1)) S.1) |>.trans (by norm_num)
   . dsimp[Ko];exact (Qm _ _).trans (Q8 N.2 S.2) |>.trans (by norm_num)
  have h8:=Kz (L.mono q) (Co (Vg m 0)) (Co (Vg m 1)) (Co (Vg m 2)) (Co (Vg m 3)) (fun k c=>(Vn G c).1) (fun k c=>(Vn G c).2.1);have h7:=Kz (x.mono q) (Co (Vg j 0)) (Co (Vg j 1)) (Co (Vg j 2)) (Co (Vg j 3)) (fun k c=>(Vn B c).1) (fun k c=>(Vn B c).2.1)
  have J:|(∫ k in s..1,Bb p m s k)-(∫ k in s..1,Bb n j s k)|<=3*V*10^7*(4*dist m j+d) /\
    |(∫ k in s..1,B7 p m s k)-(∫ k in s..1,B7 n j s k)|<=3*V*10^7*(4*dist m j+d):=by
   have Y:∀ k∈uIcc s 1,(s,k)∈Ve×ˢVe:=fun k c=>⟨u,by rw[u0 u.2] at c;exact⟨l2 u.1 c.1,c.2⟩⟩
   have j6:∀ k∈Ve,|Bb p m s k-Bb n j s k|<=10^7*(4*dist m j+d) /\
     |B7 p m s k-B7 n j s k|<=10^7*(4*dist m j+d):=fun k c=>by
    have b1:=Vn G c;have b2:=Vn B c;have hd:=B9 (L.mono q) (x.mono q) hD (Vd u) (Vd c) b1.1 b2.1 b1.2.1 b2.2.1 b1.2.2.1 b2.2.2.1 b1.2.2.2 b2.2.2.2;dsimp only at hd;have w:∀ i:Fin 4,|Ze m k i-Ze j k i|<=dist m j:=fun i=>(by rw[Ax m c,Ax j c,← dist_eq];exact (Zh (m ⟨k,c⟩) (j ⟨k,c⟩) i).trans (Zd (⟨k,c⟩:Ve)));exact⟨hd.2.2.1.trans (by linarith only[w 0,w 1,w 2,w 3]),hd.2.2.2.1.trans (by linarith only[w 0,w 1,w 2,w 3])⟩
   have hK:0<=10^7*(4*dist m j+d):=(by positivity);exact⟨by rw[← i5 (f:=fun k=>Bb p m s k) (g:=fun k=>Bb n j s k) (h8.2.2.1.comp (kP kI) Y).intervalIntegrable (h7.2.2.1.comp (kP kI) Y).intervalIntegrable];linarith only[hl hK fun k c=>(j6 k c).1],by rw[← i5 (f:=fun k=>B7 p m s k) (g:=fun k=>B7 n j s k) (h8.2.2.2.1.comp (kP kI) Y).intervalIntegrable (h7.2.2.2.1.comp (kP kI) Y).intervalIntegrable];linarith only[hl hK fun k c=>(j6 k c).2]⟩
  have z:|Kn p m s-Kn n j s|<=D*d+3*V*10^7*(4*dist m j+d) /\
    |Ko p m s-Ko n j s|<=D*d+3*V*10^7*(4*dist m j+d):=by
   constructor
   . dsimp[Kn];rw[show (H8 V s+Fh p s - ∫ k in s..1,Bb p m s k) - (H8 V s+Fh n s - ∫ k in s..1,Bb n j s k) =(Fh p s-Fh n s)-((∫ k in s..1,Bb p m s k) - (∫ k in s..1,Bb n j s k)) by ring];exact (Qm _ _).trans (Q8 H.1 J.1)
   . dsimp[Ko];rw[show (Fi p s - ∫ k in s..1,B7 p m s k) - (Fi n s - ∫ k in s..1,B7 n j s k) =(Fi p s-Fi n s)-((∫ k in s..1,B7 p m s k) - (∫ k in s..1,B7 n j s k)) by ring];exact (Qm _ _).trans (Q8 H.2.1 J.2)
  have hE:=M4 (L.mono q) (x.mono q) hD (Vd u) ((A2 G).2 s u).2.2.1 ((A2 B).2 s u).2.2.1 ((A2 G).2 s u).2.2.2 ((A2 B).2 s u).2.2.2 (r₁:=Kn p m s) (r₂:=Ko p m s) (R:=200) (by norm_num) h6.1 h6.2;have h2:8000*(3*V*10^7*4)+10^12*200*(6*V)<=1/4:=(by dsimp[V];norm_num);have h3:8000*(3*V*10^7)+10^12*200<=10^15:=(by dsimp[V];norm_num);have hy:3*V<=1/4:=(by dsimp[V];norm_num);rw[dist_pi_le_iff (by positivity)];intro i;fin_cases i
  . dsimp[Ba];rw[dist_eq];nlinarith only[A.1,hy,hh,hm,hi]
  . dsimp[Ba];rw[dist_eq];nlinarith only[A.2,hy,hh,hm,hi]
  . dsimp[Ba];rw[dist_eq];nlinarith only[hE.1,z.1,z.2,A.1,A.2,h2,h3,hh,hm]
  . dsimp[Ba];rw[dist_eq];nlinarith only[hE.2,z.1,z.2,A.1,A.2,h2,h3,hh,hm]
 .
  intro P Z hP M s u;have jh:∀ k,Ze (G8 Z) k=De (Ze Z k):=fun k=>rfl;have W:Bd (G8 Z) s=Be Z s:=rfl;have U:Be (G8 Z) s=Bd Z s:=rfl;have he:=(Hf Vf.1 Vf.2.1 (hP.mono X) Qe).2.2 s;have ha:Kn P.neg (G8 Z) s=Kn P Z s:=(by dsimp[Kn];rw[he.1];congr 1;refine i2 fun k _=>?_;exact (Br P s k (Ze Z k 0) (Ze Z k 1) (Ze Z k 2) (Ze Z k 3) 0 0).1);have h9:Ko P.neg (G8 Z) s=-Ko P Z s:=(by dsimp[Ko];rw[he.2];have j8:(∫ k in s..1,B7 P.neg (G8 Z) s k) =-(∫ k in s..1,B7 P Z s k):=(by rw[← i8];refine i2 fun k _=>?_;exact (Br P s k (Ze Z k 0) (Ze Z k 1) (Ze Z k 2) (Ze Z k 3) 0 0).2.1);rw[j8];ring);have jd:=Br P s s (Bd Z s) (Be Z s) 0 0 (Kn P Z s) (Ko P Z s);ext i;fin_cases i
  . dsimp[Ba,De];exact W
  . dsimp[Ba,De];exact U
  . dsimp[Ba,De];rw[W,U,ha,h9];exact jd.2.2.1
  . dsimp[Ba,De];rw[W,U,ha,h9];exact jd.2.2.2
lemma Hm {P:Vi V} (u:P.Bounded (V/16)) : l (Fy P) Ve/\l (Fz P) Ve:=by
 have j:=Dd Vf.1 Vf.2.1 u Qe
 have i:∀ {F:O->O},l F (Ici (1/4)) ->l (fun s=>∫ c in (0:O)..(3*V),F (s+c)/√c) Ve:=fun {F} v=>by
  have d:l (fun p:O × O=>F (p.1+p.2)) (Ve×ˢIcc (0:O) (3*V)):=v.comp (Co (Z3.add Z4)) fun p r=>show 1/4<=p.1+p.2 by linarith[(Vd r.1).1,r.2.1]
  obtain⟨B,w⟩:=(Ec (Q2.prod Q2)) d;have q:Integrable (fun c:O=>1/√c) (volume.restrict (Ioc (0:O) (3*V))):=(by have h:IntervalIntegrable (fun c:O=>1/√c) volume 0 (3*V):=(by simpa only[Jc] using Vs (a:=(0:O)) (b:=3*V) (by linarith[Vf.1]));exact (V1 (by linarith[Vf.1])).mp h);intro m k;simp_rw[i1 (by linarith[Vf.1]:(0:O)<=3*V)];refine V0 (bound:=fun c=>B*(1/√c)) ?_ ?_ (q.const_mul B) ?_
  .
   filter_upwards [n1] with s n
   have t:l (fun c=>F (s+c)) (Icc 0 (3*V)):=d.comp (kP kI) fun c g=>⟨n,g⟩;exact (((t.mono i0).aestronglyMeasurable Q1).mul q.aestronglyMeasurable).congr (Jt fun c=>by change F (s+c)*(1/√c)=_;ring)
  .
   filter_upwards [n1] with s n
   change ∀ᵐ c ∂volume.restrict (Ioc 0 (3*V)),‖F (s+c)/√c‖<=B*(1/√c);rw[ib Q1];refine Jt fun c g=>?_;rw[Qr,Qt (s1 _),Y4];exact d1 (w (s,c) ⟨n,i0 g⟩) (s1 _)
  . rw[ib Q1];refine Jt fun c g=>?_;exact ((d (m,c) ⟨k,i0 g⟩).comp (f:=fun s=>(s,c)) (continuousWithinAt_id.prodMk Jr) fun s n=>⟨n,i0 g⟩).div_const _
 exact⟨i j.1,i j.2⟩
lemma A0 {a b:O} (E:a< b) {U:O->O->O} (H:l (fun p:O × O=>U p.1 p.2) (Icc a b×ˢIcc a b)) : l (fun t=>∫ j in t..b,U t j/√(j-t)) (Icc a b):=by
 have D:∀ t∈Icc a b,(∫ j in t..b,U t j/√(j-t)) =√(b-t)*∫ u in (0:O)..1,U t (t+u*(b-t))/√u:=fun t n=>by
  rcases Jn n.2 with rfl | htb
  . simp
  . have s:0< b-t:=sQ htb;have w:∀ u:O,DA (fun x=>t+x*(b-t)) (b-t) u:=fun u=>(by have h:=((W7 u).mul_const (b-t)).const_add t;rwa[Jb] at h);have d:=Ai (g:=fun j=>U t j/√(j-t)) (φ:=fun u=>t+u*(b-t)) (φ':=fun _=>b-t) (a:=0) (b:=1) Wy (fun u _=>(Cw (w u).continuousAt)) (fun u _=>w u) (fun _ _=>s);simp only[zero_mul,J7,Jb,add_sub_cancel] at d;rw[d,← i3,i1 Wy,i1 Wy,ia,ia];refine Zm Q0 fun u k=>?_;have y:0< u:=k.1;rw[show t+u*(b-t)-t=u*(b-t) by ring,Zl y.le];have z:√(b-t)^2=b-t:=s2 s.le;have A:√(b-t)≠0:=Z0 (sP s);field_simp[A,Z0 (sP y)];rw[z];ring
 have c:l (fun q:O × O=>U q.1 (q.1+q.2*(b-q.1))) (Icc a b×ˢIcc (0:O) 1):=
  H.comp (Co (Z3.prodMk (Z3.add (Z4.mul (Q7 Z3))))) fun q r=>by
   refine⟨r.1,?_⟩
   change q.1+q.2*(b-q.1)∈Icc a b;rw[show q.1+q.2*(b-q.1)=(1-q.2)*q.1+q.2*b by ring];exact⟨by nlinarith only[r.1.1,E,r.2.1,r.2.2],by nlinarith only[r.1.2,r.2.1,r.2.2]⟩
 obtain⟨B,J⟩:=(Ec (Q2.prod Q2)) c;have F:Integrable (fun u:O=>1/√u) (volume.restrict (Ioc (0:O) 1)):=by have h:IntervalIntegrable (fun u:O=>1/√u) volume 0 1:=(by simpa only[Jc] using Vs (a:=(0:O)) (b:=1) Wy);exact (V1 Wy).mp h
 have i:l (fun t=>∫ u in (0:O)..1,U t (t+u*(b-t))/√u) (Icc a b):=by
  intro v m;simp_rw[i1 Wy];refine V0 (bound:=fun u=>B*(1/√u)) ?_ ?_ (F.const_mul B) ?_
  .
   filter_upwards [n1] with t n
   have G:l (fun u=>U t (t+u*(b-t))) (Icc (0:O) 1):=c.comp (kP kI) fun u k=>⟨n,k⟩;exact (((G.mono i0).aestronglyMeasurable Q1).mul F.aestronglyMeasurable).congr (Jt fun u=>by change U t (t+u*(b-t))*(1/√u)=_;ring)
  .
   filter_upwards [n1] with t n
   change ∀ᵐ u ∂volume.restrict (Ioc (0:O) 1),‖U t (t+u*(b-t))/√u‖<=B*(1/√u);rw[ib Q1];refine Jt fun u k=>?_;rw[Qr,Qt (s1 _),Y4];exact d1 (J (t,u) ⟨n,i0 k⟩) (s1 _)
  . rw[ib Q1];refine Jt fun u k=>?_;exact ((c (v,u) ⟨m,i0 k⟩).comp (f:=fun t=>(t,u)) (continuousWithinAt_id.prodMk Jr) fun t n=>⟨n,i0 k⟩).div_const _
 exact (((Co (Q7 Wc).sqrt)).mul i).congr D
lemma He {P:Vi V} {Z:C(Ve,Fin 4->O)} (hP:P.Bounded (min (1/40) (V/16))) (M:Z∈Bl) (j5:∀ (s:O) (j:s∈Ve),Ba P Z s=Z ⟨s,j⟩) : ∀ s∈Ico Vo 1,Bj P s+∫ d in s..1,(Df P s d (Ze Z d 0) (Ze Z d 1) (Ze Z d 2) (Ze Z d 3)).1/√(d-s)=(π/2)*Vr s /\D5 P s+∫ d in s..1,(Df P s d (Ze Z d 0) (Ze Z d 1) (Ze Z d 2) (Ze Z d 3)).2/√(d-s)=0:=by
 have w:P.Bounded (1/40):=hP.mono (Qa _ _);have hb:P.Bounded (V/16):=hP.mono (Qb _ _);have Y:(P0 V).Bounded (1/40):=Vi.bounded_zero V (by norm_num);let x:=fun s=>Ze Z s 0;let y:=fun s=>Ze Z s 1;let A:=fun s=>Ze Z s 2;let z:=fun s=>Ze Z s 3;have F:=Kz w (Co (Vg Z 0)) (Co (Vg Z 1)) (Co (Vg Z 2)) (Co (Vg Z 3)) (fun d i=>(Vn M i).1) (fun d i=>(Vn M i).2.1);have u:∀ d∈Ve,xo d∈Icc (3/5) 1:=fun d i=>(by have h:=Ks (Vd i).1 (Vd i).2;exact⟨by linarith[h.1],by linarith[h.2.1]⟩);have G:=Kz Y (fun t _=>(Cw (Ke t).continuousAt)) (fun t _=>(Cw (Ke t).continuousAt)) (fun t _=>(Cw (Ku t).continuousAt)) (fun t _=>(Cw (Ku t).continuousAt)) u u;let B1:O->O:=fun s=>(∫ d in s..1,Gh P s d (x d) (y d) (A d) (z d)) - (∫ d in s..1,Gh (P0 V) s d (xo d) (xo d) (Vr d) (Vr d)) - ∫ k in (0:O)..(3*V),G5 P (s+k)/√k;let B2:O->O:=fun s=>(∫ d in s..1,H0 P s d (x d) (y d) (A d) (z d)) - (∫ d in s..1,H0 (P0 V) s d (xo d) (xo d) (Vr d) (Vr d)) - ∫ k in (0:O)..(3*V),G6 P (s+k)/√k;have H:∀ s∈Ve,DW B1 0 Ve s/\DW B2 0 Ve s:=fun s j=>(by have jr:=Vy (Φ:=fun t d=>Gh P t d (x d) (y d) (A d) (z d)) (Φs:=fun t d=>Au P t d (x d) (y d) (A d) (z d)) Vf.2.2.2 j F.1 F.2.2.1 fun t q d i=>(At w (Vt q) (Vt i) (Vn M i).1 (Vn M i).2.1).1;have jp:=Vy (Φ:=fun t d=>H0 P t d (x d) (y d) (A d) (z d)) (Φs:=fun t d=>Bv P t d (x d) (y d) (A d) (z d)) Vf.2.2.2 j F.2.1 F.2.2.2.1 fun t q d i=>(At w (Vt q) (Vt i) (Vn M i).1 (Vn M i).2.1).2.1;have js:=Vy (Φ:=fun t d=>Gh (P0 V) t d (xo d) (xo d) (Vr d) (Vr d)) (Φs:=fun t d=>Au (P0 V) t d (xo d) (xo d) (Vr d) (Vr d)) Vf.2.2.2 j G.1 G.2.2.1 fun t q d i=>(At Y (Vt q) (Vt i) (u d i) (u d i)).1;have jq:=Vy (Φ:=fun t d=>H0 (P0 V) t d (xo d) (xo d) (Vr d) (Vr d)) (Φs:=fun t d=>Bv (P0 V) t d (xo d) (xo d) (Vr d) (Vr d)) Vf.2.2.2 j G.2.1 G.2.2.2.1 fun t q d i=>(At Y (Vt q) (Vt i) (u d i) (u d i)).2.1;have hW:=(Hf Vf.1 Vf.2.1 hb Qe).1 s (Vd j).1;have h5:=j5 s j;have Q:Bd Z s=x s:=(by dsimp[x];rw[Ax Z j,← h5];rfl);have N:Be Z s=y s:=(by dsimp[y];rw[Ax Z j,← h5];rfl);have h7:(Ky P s (x s) (y s) (Kn P Z s) (Ko P Z s)).1=A s:=(by dsimp[A];rw[Ax Z j,← h5,← Q,← N];rfl);have h6:(Ky P s (x s) (y s) (Kn P Z s) (Ko P Z s)).2=z s:=(by dsimp[z];rw[Ax Z j,← h5,← Q,← N];rfl);have j9:K8 P s (x s) (y s)≠0:=Z1 (l4 (B0 w Qe (Vd j).1 (Vd j).2 (Vn M j).1.1 (Vn M j).1.2 (Vn M j).2.1.1 (Vn M j).2.1.2) (by norm_num));have h3:=M2 P (s:=s) (x:=x s) (y:=y s) (r₁:=Kn P Z s) (r₂:=Ko P Z s) j9;dsimp only at h3;rw[h7,h6] at h3;have hx:=H1 P s (x s) (y s) (A s) (z s);have jj:(-Gh P s s (x s) (y s) (A s) (z s)+∫ d in s..1,Au P s d (x d) (y d) (A d) (z d)) - (-Gh (P0 V) s s (xo s) (xo s) (Vr s) (Vr s)+∫ d in s..1,Au (P0 V) s d (xo d) (xo d) (Vr d) (Vr d))-Fh P s=0:=(by rw[hx.1,h3.1];dsimp[Kn,H8,x,y,A,z];ring);have ji:(-H0 P s s (x s) (y s) (A s) (z s)+∫ d in s..1,Bv P s d (x d) (y d) (A d) (z d)) - (-H0 (P0 V) s s (xo s) (xo s) (Vr s) (Vr s)+∫ d in s..1,Bv (P0 V) s d (xo d) (xo d) (Vr d) (Vr d))-Fi P s=0:=(by rw[hx.2,h3.2];have h0:=Hh V s;dsimp[Mc] at h0;dsimp[Ko,x,y,A,z];linarith);exact⟨jj▸((jr.sub js).sub (Dw hW.1)),ji▸((jp.sub jq).sub (Dw hW.2.1))⟩);have E:∀ s∈Ve,B1 s=0/\B2 s=0:=fun s j=>(by have J:(1:O)∈Ve:=W5.mpr (Yz Vf.2.2.2);have hl:B1 1=0:=(by dsimp[B1];rw[Zs,Zs,Jd,Va,neg_eq_zero];rw[i2 (g:=fun _=>(0:O)) fun k n=>by rw[u0 (by linarith[Vf.1])] at n;rw[(Dv P (Zg (by linarith[Vf.1,n.1]))).1,zero_div],i9]);have hk:B2 1=0:=(by dsimp[B2];rw[Zs,Zs,Jd,Va,neg_eq_zero];rw[i2 (g:=fun _=>(0:O)) fun k n=>by rw[u0 (by linarith[Vf.1])] at n;rw[(Dv P (Zg (by linarith[Vf.1,n.1]))).2,zero_div],i9]);exact⟨(B6 (fun t q=>(H t q).1) j J).trans hl,(B6 (fun t q=>(H t q).2) j J).trans hk⟩);let hn:O->O->O:=fun t d=>(Df P t d (x d) (y d) (A d) (z d)).1;let hm:O->O->O:=fun t d=>(Df P t d (x d) (y d) (A d) (z d)).2;let hq:O->O->O:=fun t d=>(Df (P0 V) t d (xo d) (xo d) (Vr d) (Vr d)).1;let ho:O->O->O:=fun t d=>(Df (P0 V) t d (xo d) (xo d) (Vr d) (Vr d)).2
 have D:l (fun p:O × O=>hn p.1 p.2) (Ve×ˢVe)/\l (fun p:O × O=>hm p.1 p.2) (Ve×ˢVe) /\l (fun p:O × O=>hq p.1 p.2) (Ve×ˢVe)/\l (fun p:O × O=>ho p.1 p.2) (Ve×ˢVe):=by
  have hf:=Vu P (S:=Ve×ˢVe) (ft:=Prod.fst) (fσ:=Prod.snd) (fξ:=fun p=>-x p.2)
   kF kS ((Co (Vg Z 0)).comp kS fun p r=>r.2).neg fun p r=>by have h:=(Vn M r.2).1;linarith[Vp (s:=p.1) (σ:=p.2) (ξ:=-x p.2) w (by norm_num) (Vd r.1).1 (Vd r.2).1 (by rw[Qo,Q5 (by linarith[h.1])];exact h.1)]
  have hd:=Vu P (S:=Ve×ˢVe) (ft:=Prod.fst) (fσ:=Prod.snd) (fξ:=fun p=>y p.2)
   kF kS ((Co (Vg Z 1)).comp kS fun p r=>r.2) fun p r=>by have h:=(Vn M r.2).2.1;linarith[Vp (s:=p.1) (σ:=p.2) (ξ:=y p.2) w (by norm_num) (Vd r.1).1 (Vd r.2).1 (by rw[Q5 (by linarith[h.1])];exact h.1)]
  have jg:l xo Ve:=fun t _=>(Cw (Ke t).continuousAt)
  have hg:=Vu (P0 V) (S:=Ve×ˢVe) (ft:=Prod.fst) (fσ:=Prod.snd) (fξ:=fun p=>-xo p.2)
   kF kS (jg.comp kS fun p r=>r.2).neg fun p r=>by have h:=u p.2 r.2;linarith[Vp (s:=p.1) (σ:=p.2) (ξ:=-xo p.2) Y (by norm_num) (Vd r.1).1 (Vd r.2).1 (by rw[Qo,Q5 (by linarith[h.1])];exact h.1)]
  have he:=Vu (P0 V) (S:=Ve×ˢVe) (ft:=Prod.fst) (fσ:=Prod.snd) (fξ:=fun p=>xo p.2)
   kF kS (jg.comp kS fun p r=>r.2) fun p r=>by have h:=u p.2 r.2;linarith[Vp (s:=p.1) (σ:=p.2) (ξ:=xo p.2) Y (by norm_num) (Vd r.1).1 (Vd r.2).1 (by rw[Q5 (by linarith[h.1])];exact h.1)]
  have hi:l (fun p:O × O=>A p.2) (Ve×ˢVe):=(Co (Vg Z 2)).comp kS fun p r=>r.2;have hh:l (fun p:O × O=>z p.2) (Ve×ˢVe):=(Co (Vg Z 3)).comp kS fun p r=>r.2;have K:l (fun p:O × O=>Vr p.2) (Ve×ˢVe):=(show l Vr Ve from fun t _=>(Cw (Ku t).continuousAt)).comp kS fun p r=>r.2;exact⟨((hf.1.mul hi).add (hd.1.mul hh)).neg,((hf.2.1.mul hi).add (hd.2.1.mul hh)).neg,((hg.1.mul K).add (he.1.mul K)).neg,((hg.2.1.mul K).add (he.2.1.mul K)).neg⟩
 let g1:O->O:=fun t=>(∫ d in t..1,hn t d/√(d-t))-(∫ d in t..1,hq t d/√(d-t))-G5 P t;let g2:O->O:=fun t=>(∫ d in t..1,hm t d/√(d-t))-(∫ d in t..1,ho t d/√(d-t))-G6 P t;have h9:=(Bc Vf.1 Vf.2.1 hb Qe).1;have j2:l g1 Ve:=((A0 Vf.2.2.2 D.1).sub (A0 Vf.2.2.2 D.2.2.1)).sub fun t q=>(Cw (h9 t (by linarith[(Vd q).1])).1.continuousAt);have hy:l g2 Ve:=((A0 Vf.2.2.2 D.2.1).sub (A0 Vf.2.2.2 D.2.2.2)).sub fun t q=>(Cw (h9 t (by linarith[(Vd q).1])).2.1.continuousAt);have m:∀ {a b:O} {f:O->O},a< b->l f (Icc a b) ->IntervalIntegrable (fun t=>f t/√(t-a)) volume a b:=fun {a b f} hj j6=>by obtain⟨B,hB⟩:=(Ec Q2) j6;have hw:=(j0 hj.le).mp (Vs hj.le);rw[j0 hj.le];refine (hw.const_mul B).mono' ((((j6.mono e).aestronglyMeasurable Q0).mul hw.aestronglyMeasurable).congr (Jt fun t=>by change f t*(1/√(t-a))=_;ring)) ?_;change ∀ᵐ t ∂volume.restrict (Ioo a b),‖f t/√(t-a)‖<=B*(1/√(t-a));rw[ib Q0];exact Jt fun t q=>by rw[Qr,Qt (s1 _),Y4];exact d1 (hB t (e q)) (s1 _)
 have X:∀ {s:O} {W:O->O},s∈Ico Vo 1->l W (Ici (1/4)) ->(∀ t,1-V<=t->W t=0)->(∫ t in s..1,W t/√(t-s))=∫ k in (0:O)..(3*V),W (s+k)/√k:=by
  intro s W j jd h8;have T:=intervalIntegral.integral_comp_add_left (fun t=>W t/√(t-s)) s (a:=0) (b:=1-s);simp only[J7,add_sub_cancel_left,add_sub_cancel] at T;rw[← T];have jf:1-s<=3*V:=by have:=j.1;dsimp[Vo] at this;linarith
  have jm:IntervalIntegrable (fun k=>W (s+k)/√k) volume 0 (1-s):=by
   have hc:l (fun k=>W (s+k)) (Icc 0 (1-s)):=jd.comp (kC.add kI) fun k n=>show 1/4<=s+k by linarith[(Vd ⟨j.1,Yz j.2⟩).1,n.1]
   simpa only[Jc] using m (a:=0) (b:=1-s) (by linarith[j.2]) hc
  have jl:IntervalIntegrable (fun k=>W (s+k)/√k) volume (1-s) (3*V):=(by have hz:∀ k∈uIcc (1-s) (3*V),W (s+k)/√k=0:=fun k n=>(by rw[u0 jf] at n;rw[h8 (s+k) (by linarith[Vf.1,n.1]),zero_div]);exact (j1 (c:=(0:O))).congr fun k n=>(hz k (uIoc_subset_uIcc n)).symm);have jt:=i7 jm jl;have jh:∫ k in (1-s)..(3*V),W (s+k)/√k=0:=(by rw[i2 (g:=fun _=>(0:O)) fun k n=>by rw[u0 jf] at n;rw[h8 (s+k) (by linarith[Vf.1,n.1]),zero_div],i9]);linarith
 have je:∀ s∈Ico Vo 1,(∫ t in s..1,g1 t/√(t-s))=0/\(∫ t in s..1,g2 t/√(t-s))=0:=fun s j=>(by have L:s∈Ve:=⟨j.1,Yz j.2⟩;have v:Icc s 1⊆Ve:=fun t q=>⟨l2 j.1 q.1,q.2⟩;have R:∀ {UP U0:O->O->O} {W:O->O},l (fun p:O × O=>UP p.1 p.2) (Ve×ˢVe) ->l (fun p:O × O=>U0 p.1 p.2) (Ve×ˢVe) ->l W (Ici (1/4))->(∀ t,1-V<=t->W t=0) ->(∫ t in s..1,((∫ d in t..1,UP t d/√(d-t))-(∫ d in t..1,U0 t d/√(d-t))-W t)/√(t-s)) =(∫ d in s..1,∫ k in (0:O)..1,UP (s+k*(d-s)) d/√(k*(1-k))) - (∫ d in s..1,∫ k in (0:O)..1,U0 (s+k*(d-s)) d/√(k*(1-k))) - ∫ k in (0:O)..(3*V),W (s+k)/√k:=fun {UP U0 W} jb jc ja h8=>(by have hu:=m j.2 ((A0 Vf.2.2.2 jb).mono v);have hv:=m j.2 ((A0 Vf.2.2.2 jc).mono v);have jk:=m j.2 (ja.mono fun t q=>show 1/4<=t by linarith[(Vd (v q)).1]);have hr:(fun t=>((∫ d in t..1,UP t d/√(d-t))-(∫ d in t..1,U0 t d/√(d-t))-W t)/√(t-s)) =fun t=>((∫ d in t..1,UP t d/√(d-t))/√(t-s)-(∫ d in t..1,U0 t d/√(d-t))/√(t-s))-W t/√(t-s):=(by ext t;ring);rw[hr,i5 (hu.sub hv) jk,i5 hu hv,X j ja h8];have j7:=Dj j.2 (jb.mono (prod_mono v v));have j8:=Dj j.2 (jc.mono (prod_mono v v));simp_rw[one_div_mul_eq_div] at j7 j8;rw[j7,j8]);exact⟨(R D.1 D.2.2.1 (fun t q=>(Cw (h9 t q).1.continuousAt)) (fun t q=>(Dv P (Zg q)).1)).trans (E s L).1,(R D.2.1 D.2.2.2 (fun t q=>(Cw (h9 t q).2.1.continuousAt)) (fun t q=>(Dv P (Zg q)).2)).trans (E s L).2⟩);have j4:=Fu Vf.2.2.2 j2 fun s j=>(je s j).1;have j3:=Fu Vf.2.2.2 hy fun s j=>(je s j).2;intro s j;have L:s∈Ve:=⟨j.1,Yz j.2⟩
 have U:G5 P s=-(Bj P s-Bj (P0 V) s)/\G6 P s=-(D5 P s-D5 (P0 V) s):=by
  by_cases hlt:s<1-V/2
  . simp[G5,G6,hlt]
  . push Not at hlt;have h4:1-V<=s:=(by linarith[Vf.1]);have h0:=P.supp0 s (Zg h4);have h1:=P.supp1 s (Zg h4);have jo:Bj P s=Bj (P0 V) s:=(by dsimp[Bj,Kc,Vl,Vm,P0];simp[h0,h1]);have jn:D5 P s=D5 (P0 V) s:=(by dsimp[D5,Vl,P0];simp[h0]);rw[(Dv P (Zg h4)).1,(Dv P (Zg h4)).2,jo,jn];simp
 have ha:=Hd (δ:=V) (Vd L).1 j.2;have h1:=j4 s L;have h2:=j3 s L;dsimp only[g1,g2,hn,hm,hq,ho] at h1 h2;exact⟨by linarith only[h1,U.1,ha.1],by linarith only[h2,U.2,ha.2]⟩
structure Dg (P:Vi V) where
 x:O->O
 y:O->O
 dx:O->O
 dy:O->O
 ddx:O->O
 ddy:O->O
 hx_der:∀ s∈Ve,DW x (dx s) Ve s
 hy_der:∀ s∈Ve,DW y (dy s) Ve s
 hdx_der:∀ s∈Ve,DW dx (ddx s) Ve s
 hdy_der:∀ s∈Ve,DW dy (ddy s) Ve s
 hddx_cont:l ddx Ve
 hddy_cont:l ddy Ve
 htail:∀ s∈Ve,1-V<=s->x s=xo s/\y s=xo s/\dx s=Vr s/\dy s=Vr s
 habel1:∀ s∈Ico Vo 1,Bj P s+∫ σ in s..1,(Df P s σ (x σ) (y σ) (dx σ) (dy σ)).1/√(σ-s)=(π/2)*Vr s
 habel2:∀ s∈Ico Vo 1,D5 P s+∫ σ in s..1,(Df P s σ (x σ) (y σ) (dx σ) (dy σ)).2/√(σ-s)=0
lemma M6 : ∃ (m C:O),0< m/\m<=min (1/40) (V/16)/\0< C /\∃ (T:∀ P:Vi V,P.Bounded m->Dg P),(∀ (P:Vi V) (X:O) (r:P.Bounded X) (jm:X<=m) (s:O),s∈Ve ->
     let S:=T P (r.mono jm)
     |S.x s-xo s|<=C*X/\|S.y s-xo s|<=C*X /\
     |S.dx s-Vr s|<=C*X/\|S.dy s-Vr s|<=C*X /\
     |S.ddx s-Am s|<=C*X/\|S.ddy s-Am s|<=C*X) /\
    (∀ (D B:Vi V) (d:O) (z:D.Bounded m) (w:B.Bounded m) (_:D.Dist B d) (s:O),s∈Ve ->
     let S₁:=T D z;let S₂:=T B w
     |S₁.x s-S₂.x s|<=C*d/\|S₁.y s-S₂.y s|<=C*d /\
     |S₁.dx s-S₂.dx s|<=C*d/\|S₁.dy s-S₂.dy s|<=C*d) /\
    (∀ (P:Vi V) (r:P.Bounded m) (s:O),s∈Ve ->
     let Sn:=T P.neg (Vi.bounded_neg r);let S:=T P r;Sn.x s=S.y s/\Sn.y s=S.x s/\Sn.dx s=S.dy s/\Sn.dy s=S.dx s):=by
 obtain⟨J,hg,jc⟩:=Mg Vf.1 Vf.2.1;have hT:=M0 hg jc;dsimp only at hT;let M:=min (1/40) (min (V/16) (1/(J+1)));let A:O:=10^15+8000*J;let m:O:=min M (1/(80*A));have jk:0< A:=(by dsimp[A];positivity);have h7:0< M:=(by dsimp[M,V];positivity);have hb:0< m:=Y6 h7 (by positivity);have n:m<=M:=Qa _ _;have p:m<=min (1/40) (V/16):=n.trans (Y7 (Qa _ _) ((Qb _ _).trans (Qa _ _)));have g:m<=1/40:=p.trans (Qa _ _);have hn:m<=V/16:=p.trans (Qb _ _);have je:A*m<=1/80:=(by have h1:=d3 (Qb M (1/(80*A))) jk.le;have qo:A*(1/(80*A))=1/80:=(by field_simp[jk.ne']);linarith only[h1,qo]);have js:(P0 V).Bounded M:=Vi.bounded_zero V (Yz h7);have u:(P0 V).Bounded m:=Vi.bounded_zero V (Yz hb);have hz:Vj∈Bl:=⟨by simp,fun _ _=>rfl⟩;have:CompleteSpace Bl:=Hx.completeSpace_coe;have:Nonempty Bl:=⟨⟨Vj,hz⟩⟩
 let ha:∀ (P:Vi V),P.Bounded m->Bl->Bl:=fun P r Z =>
  let v6:C(Ve,Fin 4->O):=⟨fun s=>Ba P Z.1 s.1,continuousOn_iff_continuous_domRestrict.mp (hT.1 P Z.1 (r.mono n) Z.2)⟩
  ⟨v6,⟨by
   rw[ContinuousMap.dist_le (by norm_num)];intro s;have h1:=hT.2.2.2.1 P (P0 V) m Z.1 Vj (r.mono n) js (fun t=>by simpa[P0] using r t) Z.2 hz s.1 s.2;rw[hT.2.1 s.1 s.2] at h1;change dist (Ba P Z.1 s.1) (Vj s)<=1/20;linarith only[h1,Z.2.1,je],
   fun s j=>hT.2.2.1 P Z.1 Z.2 s.1 s.2 j⟩⟩
 have hl:∀ (P:Vi V) (r:P.Bounded m),ContractingWith (1/4:NNReal) (ha P r):=fun P r=>by
  refine⟨by norm_num,LipschitzWith.of_dist_le_mul fun hp ho=>?_⟩
  change dist (ha P r hp).1 (ha P r ho).1<=(1/4:O)*dist hp.1 ho.1;rw[ContinuousMap.dist_le (by positivity)];intro s;change dist (Ba P hp.1 s.1) (Ba P ho.1 s.1)<=(1/4:O)*dist hp.1 ho.1;have h1:=hT.2.2.2.1 P P 0 hp.1 ho.1 (r.mono n) (r.mono n) (fun _=>by simp) hp.2 ho.2 s.1 s.2;simpa only[J9,J7] using h1
 let fp:∀ (P:Vi V),P.Bounded m->Bl:=fun P r=>(hl P r).fixedPoint (ha P r);have R:∀ (P:Vi V) (r:P.Bounded m) (s:O) (j:s∈Ve),Ba P (fp P r).1 s=(fp P r).1 ⟨s,j⟩:=(by intro P r s j;have qx:=(hl P r).fixedPoint_isFixedPt;have qu:=congrArg (fun W:Bl=>W.1 ⟨s,j⟩) qx;exact qu);have hx:∀ (D B:Vi V) (d:O) (z:D.Bounded m) (w:B.Bounded m),D.Dist B d->dist (fp D z).1 (fp B w).1<=(4/3)*A*d:=(by intro D B d z w hD;have v0:0<=d:=l2 (o _) (hD 0).1;have h1:dist (fp D z).1 (fp B w).1<=(1/4)*dist (fp D z).1 (fp B w).1+A*d:=(by rw[ContinuousMap.dist_le (by positivity)];intro s;rw[← R D z s.1 s.2,← R B w s.1 s.2];exact hT.2.2.2.1 D B d (fp D z).1 (fp B w).1 (z.mono n) (w.mono n) hD (fp D z).2 (fp B w).2 s.1 s.2);linarith only[h1]);have H:(fp (P0 V) u).1=Vj:=by have qn:Function.IsFixedPt (ha (P0 V) u) ⟨Vj,hz⟩:=(by apply Subtype.ext;ext s i;exact congrFun (hT.2.1 s.1 s.2) i);exact (congrArg Subtype.val ((hl (P0 V) u).fixedPoint_unique qn)).symm
 have jf:∀ (P:Vi V) (r:P.Bounded m),(fp P.neg (Vi.bounded_neg r)).1=G8 (fp P r).1:=by
  intro P r
  have qn:Function.IsFixedPt (ha P.neg (Vi.bounded_neg r)) ⟨G8 (fp P r).1,M8 (fp P r).2⟩:=by
   apply Subtype.ext;ext s i
   change Ba P.neg (G8 (fp P r).1) s.1 i=De ((fp P r).1 s) i;rw[hT.2.2.2.2 P (fp P r).1 (r.mono n) (fp P r).2 s.1 s.2,R P r s.1 s.2]
  exact (congrArg Subtype.val ((hl P.neg (Vi.bounded_neg r)).fixedPoint_unique qn)).symm
 let h5:Vi V->C(Ve,Fin 4->O)->O->O:=fun P Z s =>
  H7 s+Fy P s-(-Bb P Z s s + ∫ k in s..1,Gi P Z s k)
 let h4:Vi V->C(Ve,Fin 4->O)->O->O:=fun P Z s =>
  Fz P s-(-B7 P Z s s + ∫ k in s..1,Gj P Z s k)
 have q6:∀ (P:Vi V) (r:P.Bounded m) (Z:C(Ve,Fin 4->O)) (Y:Z∈Bl),(∀ s∈Ve,DW (Kn P Z) (h5 P Z s) Ve s/\DW (Ko P Z) (h4 P Z s) Ve s) /\l (h5 P Z) Ve/\l (h4 P Z) Ve:=by
  intro P r Z Y;have j5:=Kz (r.mono g) (Co (Vg Z 0)) (Co (Vg Z 1)) (Co (Vg Z 2)) (Co (Vg Z 3)) (fun k c=>(Vn Y c).1) (fun k c=>(Vn Y c).2.1);have v1:=(Hf Vf.1 Vf.2.1 (r.mono hn) Qe).1;have qj:=Hm (r.mono hn)
  refine⟨fun s j=>⟨((D9.1 s j).add (Dw (v1 s (Vd j).1).2.2.1)).sub (Vy Vf.2.2.2 j j5.2.2.1 j5.2.2.2.2.1 fun t ht k c =>
     (At (r.mono g) (Vt ht) (Vt c) (Vn Y c).1 (Vn Y c).2.1).2.2.1),
   (Dw (v1 s (Vd j).1).2.2.2).sub (Vy Vf.2.2.2 j j5.2.2.2.1 j5.2.2.2.2.2 fun t ht k c =>
     (At (r.mono g) (Vt ht) (Vt c) (Vn Y c).1 (Vn Y c).2.1).2.2.2)⟩,
   (D9.2.1.add qj.1).sub ((j5.2.2.1.comp (kI.prodMk kI) fun s j=>⟨j,j⟩).neg.add (Ap (Yz Vf.2.2.2) j5.2.2.2.2.1)),
   qj.2.sub ((j5.2.2.2.1.comp (kI.prodMk kI) fun s j=>⟨j,j⟩).neg.add (Ap (Yz Vf.2.2.2) j5.2.2.2.2.2))⟩
 let T:∀ P:Vi V,P.Bounded m->Dg P:=fun P r =>
  let Z:=(fp P r).1;have Y:Z∈Bl:=(fp P r).2;let x:=fun s=>Ze Z s 0;let y:=fun s=>Ze Z s 1;let dx:=fun s=>Ze Z s 2;let dy:=fun s=>Ze Z s 3;let ddx:=fun s=>(Ad P s (x s) (y s) (dx s) (dy s) (Kn P Z s) (Ko P Z s) (h5 P Z s) (h4 P Z s)).1;let ddy:=fun s=>(Ad P s (x s) (y s) (dx s) (dy s) (Kn P Z s) (Ko P Z s) (h5 P Z s) (h4 P Z s)).2;have G:∀ s∈Ve,Bd Z s=x s/\Be Z s=y s /\(Ky P s (x s) (y s) (Kn P Z s) (Ko P Z s)).1=dx s /\(Ky P s (x s) (y s) (Kn P Z s) (Ko P Z s)).2=dy s:=fun s j=>by have hf:=R P r s j;have h1:Bd Z s=x s:=(by dsimp[x];rw[Ax Z j,← hf];rfl);have h2:Be Z s=y s:=(by dsimp[y];rw[Ax Z j,← hf];rfl);exact⟨h1,h2,by dsimp[dx];rw[Ax Z j,← hf,← h1,← h2];rfl,by dsimp[dy];rw[Ax Z j,← hf,← h1,← h2];rfl⟩
  have qf:∀ s∈Ve,DW x (dx s) Ve s:=fun s j =>
   (Dw ((A2 Y).1 s).1).congr (fun t ht=>(G t ht).1.symm) (G s j).1.symm
  have qe:∀ s∈Ve,DW y (dy s) Ve s:=fun s j =>
   (Dw ((A2 Y).1 s).2).congr (fun t ht=>(G t ht).2.1.symm) (G s j).2.1.symm
  have j2:=q6 P r Z Y;have qk:∀ s∈Ve,DW dx (ddx s) Ve s/\DW dy (ddy s) Ve s:=fun s j=>by have b:=Vn Y j;have vf:0< Vq P s s (-x s):=(by linarith[Vp (s:=s) (σ:=s) (ξ:=-x s) (r.mono g) (by norm_num) (Vd j).1 (Vd j).1 (by rw[Qo,Q5 (by linarith[b.1.1])];exact b.1.1)]);have ve:0< Vq P s s (y s):=(by linarith[Vp (s:=s) (σ:=s) (ξ:=y s) (r.mono g) (by norm_num) (Vd j).1 (Vd j).1 (by rw[Q5 (by linarith[b.2.1.1])];exact b.2.1.1)]);have qz:K8 P s (x s) (y s)≠0:=Z1 (l4 (B0 (r.mono g) Qe (Vd j).1 (Vd j).2 b.1.1 b.1.2 b.2.1.1 b.2.1.2) (by norm_num));have h:=Gm P (qf s j) (qe s j) (j2.1 s j).1 (j2.1 s j).2 vf ve qz;exact⟨h.1.congr (fun t ht=>(G t ht).2.2.1.symm) (G s j).2.2.1.symm,h.2.congr (fun t ht=>(G t ht).2.2.2.symm) (G s j).2.2.2.symm⟩
  have jr:l ddx Ve/\l ddy Ve:=by
   have cx:l x Ve:=(Co (Vg Z 0));have cy:l y Ve:=(Co (Vg Z 1));have vl:l dx Ve:=(Co (Vg Z 2));have vk:l dy Ve:=(Co (Vg Z 3));have qa:l (Kn P Z) Ve:=fun s j=>(j2.1 s j).1.continuousWithinAt;have q9:l (Ko P Z) Ve:=fun s j=>(j2.1 s j).2.continuousWithinAt;have j4:=Vu P (ft:=fun s=>s) (fσ:=fun s=>s) (fξ:=fun s=>-x s) kI kI cx.neg fun s j=>(by have b:=(Vn Y j).1;linarith[Vp (s:=s) (σ:=s) (ξ:=-x s) (r.mono g) (by norm_num) (Vd j).1 (Vd j).1 (by rw[Qo,Q5 (by linarith[b.1])];exact b.1)]);have j3:=Vu P (ft:=fun s=>s) (fσ:=fun s=>s) (fξ:=y) kI kI cy fun s j=>(by have b:=(Vn Y j).2.1;linarith[Vp (s:=s) (σ:=s) (ξ:=y s) (r.mono g) (by norm_num) (Vd j).1 (Vd j).1 (by rw[Q5 (by linarith[b.1])];exact b.1)]);have qi:∀ {ξ dξ:O->O},l ξ Ve->l dξ Ve->(∀ s∈Ve,3/5<=|ξ s|) ->l (fun s=>Kf P s (ξ s) (dξ s)) Ve/\l (fun s=>A9 P s (ξ s) (dξ s)) Ve:=fun {ξ dξ} ju jv v7=>(by have cL:l (fun s=>Vl P s (ξ s)) Ve:=(kI.mul ju).add (Co P.cont0);have vo:l (fun s=>Vm P s (ξ s)) Ve:=ju.add (Co P.cont1);have cQ:l (fun s=>Vq P s s (ξ s)) Ve:=(ju.add ((Cc (Ae P).1) (kI.prodMk kI))).mul (cL.add cL);have v2:l (fun s=>Kg P s (ξ s) (dξ s)) Ve:=kM (((jv.add (Co P.cont2)).mul cL).add (vo.mul ((ju.add (kI.mul jv)).add (Co P.cont1))));have qs:∀ s∈Ve,0< Vq P s s (ξ s):=fun s j=>(by linarith[Vp (r.mono g) (by norm_num) (Vd j).1 (Vd j).1 (v7 s j)]);exact⟨v2.neg.div (kM cQ.sqrt) fun s j=>J0 (by norm_num) (Z0 (sP (qs s j))),((((ju.add (kI.mul jv)).add (Co P.cont1)).mul cQ).sub ((kM cL).mul v2)).div (cQ.mul cQ.sqrt) fun s j=>J0 (Z0 (qs s j)) (Z0 (sP (qs s j)))⟩);have jb:=qi (ξ:=fun s=>-x s) (dξ:=fun s=>-dx s) cx.neg vl.neg fun s j=>(by rw[Qo,Q5 (by linarith[(Vn Y j).1.1])];exact (Vn Y j).1.1);have ja:=qi (ξ:=y) (dξ:=dy) cy vk fun s j=>(by rw[Q5 (by linarith[(Vn Y j).2.1.1])];exact (Vn Y j).2.1.1);have cD:l (fun s=>π*(K1 P s s (-x s)*K2 P s s (y s)-K1 P s s (y s)*K2 P s s (-x s))) Ve:=kM ((j4.1.mul j3.2.1).sub (j3.1.mul j4.2.1));have v5:l (fun s=>π*(Kf P s (-x s) (-dx s)*K2 P s s (y s)+K1 P s s (-x s)*A9 P s (y s) (dy s) - (Kf P s (y s) (dy s)*K2 P s s (-x s)+K1 P s s (y s)*A9 P s (-x s) (-dx s)))) Ve:=kM (((jb.1.mul j3.2.1).add (j4.1.mul ja.2)).sub ((ja.1.mul j4.2.1).add (j3.1.mul jb.2)))
   have ql:∀ s∈Ve,(π*(K1 P s s (-x s)*K2 P s s (y s)-K1 P s s (y s)*K2 P s s (-x s)))^2≠0:=fun s j =>
    J1 2 (J0 Z2.ne' (Z1 (l4 (B0 (r.mono g) Qe (Vd j).1 (Vd j).2 (Vn Y j).1.1 (Vn Y j).1.2 (Vn Y j).2.1.1 (Vn Y j).2.1.2) (by norm_num))))
   have vn:=(j3.2.1.mul qa).sub (j3.1.mul q9);have v4:=((ja.2.mul qa).add (j3.2.1.mul j2.2.1)).sub ((ja.1.mul q9).add (j3.1.mul j2.2.2));have vm:=(j4.2.1.neg.mul qa).add (j4.1.mul q9);have v3:=((jb.2.neg.mul qa).sub (j4.2.1.mul j2.2.1)).add ((jb.1.mul q9).add (j4.1.mul j2.2.2));exact⟨((v4.mul cD).sub (vn.mul v5)).div (cD.pow 2) ql,((v3.mul cD).sub (vm.mul v5)).div (cD.pow 2) ql⟩
  {
   x:=x,y:=y,dx:=dx,dy:=dy,ddx:=ddx,ddy:=ddy,
   hx_der:=qf,hy_der:=qe,
   hdx_der:=fun s j=>(qk s j).1,hdy_der:=fun s j=>(qk s j).2,
   hddx_cont:=jr.1,hddy_cont:=jr.2,
   htail:=fun s j ht=>by have qo:=Y.2 ⟨s,j⟩ ht;refine⟨?_,?_,?_,?_⟩ <;> (dsimp[x,y,dx,dy];rw[Ax Z j,qo];rfl),
   habel1:=fun s j=>(He (r.mono p) Y (R P r) s j).1,
   habel2:=fun s j=>(He (r.mono p) Y (R P r) s j).2 }
 let C:O:=10^32*(20*(J+10^8+1)*(2*A+1));have q7:0< C:=(by dsimp[C];positivity);have h9:(4/3)*A<=C:=(by dsimp[C];nlinarith only[jk,hg]);refine⟨m,C,hb,p,q7,T,?_,?_,?_⟩
 .
  intro P X r jm s j;have hd:0<=X:=l2 (o _) (r 0).1;have E:P.Bounded m:=r.mono jm;have hy:dist (fp P E).1 Vj<=(4/3)*A*X:=(by rw[← H];exact hx P (P0 V) X E u (fun t=>by simpa[P0] using r t));have hr:∀ i:Fin 4,|Ze (fp P E).1 s i-Vj ⟨s,j⟩ i|<=(4/3)*A*X:=fun i=>(by rw[Ax _ j,← dist_eq];exact ((Zh _ _ i).trans (Zd ⟨s,j⟩)).trans hy);have h0:=hr 0;have h1:=hr 1;have h2:=hr 2;have h3:=hr 3;simp only[Vj,ContinuousMap.coe_mk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2 h3;have jd:(T (P0 V) u).ddx s=Am s/\(T (P0 V) u).ddy s=Am s:=(by have qv:UniqueDiffWithinAt O Ve s:=(uniqueDiffOn_Icc Vf.2.2.2) s j;have j9:∀ t∈Ve,(T (P0 V) u).dx t=Vr t:=fun t ht=>(by change Ze (fp (P0 V) u).1 t 2=Vr t;rw[H,Ax Vj ht];rfl);have j8:∀ t∈Ve,(T (P0 V) u).dy t=Vr t:=fun t ht=>(by change Ze (fp (P0 V) u).1 t 3=Vr t;rw[H,Ax Vj ht];rfl);have vd:=((T (P0 V) u).hdx_der s j).congr (fun t ht=>(j9 t ht).symm) (j9 s j).symm;have vc:=((T (P0 V) u).hdy_der s j).congr (fun t ht=>(j8 t ht).symm) (j8 s j).symm;exact⟨UniqueDiffWithinAt.eq_deriv Ve qv vd (Dw (Ku s)),UniqueDiffWithinAt.eq_deriv Ve qv vc (Dw (Ku s))⟩);let Z:=(fp P E).1;have Y:Z∈Bl:=(fp P E).2;have jt:P.Dist (P0 V) X:=fun t=>(by simpa[P0] using r t);have q:=jc P (P0 V) X (E.mono p) (u.mono p) jt s (Vd j).1;have v:Fh (P0 V) s=0/\Fi (P0 V) s=0/\Fy (P0 V) s=0/\Fz (P0 V) s=0:=⟨by simp[Fh,F5],by simp[Fi,F6],by simp[Fy,Dx],by simp[Fz,Dy]⟩;rw[v.1,v.2.1,v.2.2.1,v.2.2.2,Jc,Jc,Jc,Jc] at q;have hu:J*X<=1:=(by have q8:=d3 (jm.trans (n.trans ((Qb _ _).trans (Qb _ _)))) hg.le;rw[Y4] at q8;exact q8.trans ((J2 (by linarith)).mpr (by linarith)));have qh:1-s<=3*V:=(by have:=j.1;dsimp[Vo] at this;linarith);have j6:∀ (Q:Vi V),Q.Dist Q 0:=fun _ _=>by simp
  have he:∀ (Q:Vi V) (W:C(Ve,Fin 4->O)),Q.Bounded (1/40)->W∈Bl ->
    |Bb Q W s s|<=8000 /\
    |B7 Q W s s|<=8000 /\
    |∫ k in s..1,Bb Q W s k|<=1 /\
    |∫ k in s..1,B7 Q W s k|<=1 /\
    |∫ k in s..1,Gi Q W s k|<=1 /\
    |∫ k in s..1,Gj Q W s k|<=1:=fun Q W hQ hW=>by
   have bs:=Vn hW j;have qy:=B9 hQ hQ (j6 Q) (Vd j) (Vd j) bs.1 bs.1 bs.2.1 bs.2.1 bs.2.2.1 bs.2.2.1 bs.2.2.2 bs.2.2.2;have qd:8000*(3*V)<=1:=(by dsimp[V];norm_num);have qc:4*10^5*(3*V)<=1:=(by dsimp[V];norm_num);have jz:∀ {F:O->O} {C:O},0<=C->C*(3*V)<=1->(∀ k∈Ve,|F k|<=C)->|∫ k in s..1,F k|<=1:=fun {F C} vg hC hF=>(by have h:=i4 (f:=F) (C:=C) (a:=s) (b:=1) fun k c=>(by rw[Q4 j.2] at c;rw[n2];exact hF k ⟨l2 j.1 c.1.le,c.2⟩);rw[n2,Q6 (Qf.mpr j.2)] at h;nlinarith only[h,qh,hC,vg]);have h8:∀ k∈Ve,|Bb Q W s k|<=8000/\|B7 Q W s k|<=8000/\|Gi Q W s k|<=4*10^5/\|Gj Q W s k|<=4*10^5:=fun k c=>(by have b:=Vn hW c;have h1:=B9 hQ hQ (j6 Q) (Vd j) (Vd c) b.1 b.1 b.2.1 b.2.1 b.2.2.1 b.2.2.1 b.2.2.2 b.2.2.2;have h2:=Ht hQ (Vd j) (Vd c) b.1 b.2.1 b.2.2.1 b.2.2.2;exact⟨h1.1,h1.2.1,h2.1,h2.2⟩);exact⟨qy.1,qy.2.1,jz (by norm_num) qd fun k c=>(h8 k c).1,jz (by norm_num) qd fun k c=>(h8 k c).2.1,jz (by norm_num) qc fun k c=>(h8 k c).2.2.1,jz (by norm_num) qc fun k c=>(h8 k c).2.2.2⟩
  have ji:=he P Z (E.mono g) Y;have jj:=he (P0 V) Vj (u.mono g) hz;have jy:|Kn P Z s|<=20000:=(by dsimp[Kn];exact (Qm _ _).trans (Q8 ((a4 _ _).trans (Q8 (D9.2.2 s j).1 (q.1.trans hu))) ji.2.2.1) |>.trans (by norm_num));have jo:|Kn (P0 V) Vj s|<=20000:=(by dsimp[Kn];rw[v.1,J7];exact (Qm _ _).trans (Q8 (D9.2.2 s j).1 jj.2.2.1) |>.trans (by norm_num));have jx:|Ko P Z s|<=20000:=(by dsimp[Ko];exact (Qm _ _).trans (Q8 (q.2.1.trans hu) ji.2.2.2.1) |>.trans (by norm_num));have jn:|Ko (P0 V) Vj s|<=20000:=(by dsimp[Ko];rw[v.2.1,Va,Qo];exact jj.2.2.2.1.trans (by norm_num));have jq:|h5 P Z s|<=10^6:=(by have h2:|-Bb P Z s s + ∫ k in s..1,Gi P Z s k|<=8001:=(a4 _ _).trans (by rw[Qo];linarith only[ji.1,ji.2.2.2.2.1]);dsimp[h5];exact (Qm _ _).trans (Q8 ((a4 _ _).trans (Q8 (D9.2.2 s j).2 (q.2.2.1.trans hu))) h2) |>.trans (by norm_num));have jh:|h5 (P0 V) Vj s|<=10^6:=(by have h2:|-Bb (P0 V) Vj s s + ∫ k in s..1,Gi (P0 V) Vj s k|<=8001:=(a4 _ _).trans (by rw[Qo];linarith only[jj.1,jj.2.2.2.2.1]);dsimp[h5];rw[v.2.2.1,J7];exact (Qm _ _).trans (Q8 (D9.2.2 s j).2 h2) |>.trans (by norm_num));have jp:|h4 P Z s|<=10^6:=(by have h2:|-B7 P Z s s + ∫ k in s..1,Gj P Z s k|<=8001:=(a4 _ _).trans (by rw[Qo];linarith only[ji.2.1,ji.2.2.2.2.2]);dsimp[h4];exact (Qm _ _).trans (Q8 (q.2.2.2.trans hu) h2) |>.trans (by norm_num));have jg:|h4 (P0 V) Vj s|<=10^6:=(by have h2:|-B7 (P0 V) Vj s s + ∫ k in s..1,Gj (P0 V) Vj s k|<=8001:=(a4 _ _).trans (by rw[Qo];linarith only[jj.2.1,jj.2.2.2.2.2]);dsimp[h4];rw[v.2.2.2,Va,Qo];exact h2.trans (by norm_num));let U:O:=4*dist Z Vj+X;have hv:0<=U:=(by dsimp[U];linarith[Yu (x:=Z) (y:=Vj),hd]);have hj:=Kz (E.mono g) (Co (Vg Z 0)) (Co (Vg Z 1)) (Co (Vg Z 2)) (Co (Vg Z 3)) (fun k c=>(Vn Y c).1) (fun k c=>(Vn Y c).2.1);have hk:=Kz (u.mono g) (Co (Vg Vj 0)) (Co (Vg Vj 1)) (Co (Vg Vj 2)) (Co (Vg Vj 3)) (fun k c=>(Vn hz c).1) (fun k c=>(Vn hz c).2.1)
  have N:∀ k∈Ve,
    |Bb P Z s k-Bb (P0 V) Vj s k|<=10^7*U /\
    |B7 P Z s k-B7 (P0 V) Vj s k|<=10^7*U /\
    |Gi P Z s k-Gi (P0 V) Vj s k|<=10^11*U /\
    |Gj P Z s k-Gj (P0 V) Vj s k|<=10^11*U:=fun k c=>by
   have b1:=Vn Y c;have b2:=Vn hz c;have hw:=B9 (E.mono g) (u.mono g) jt (Vd j) (Vd c) b1.1 b2.1 b1.2.1 b2.2.1 b1.2.2.1 b2.2.2.1 b1.2.2.2 b2.2.2.2;dsimp only at hw;have hc:∀ i:Fin 4,|Ze Z k i-Ze Vj k i|<=dist Z Vj:=fun i=>(by rw[Ax Z c,Ax Vj c,← dist_eq];exact (Zh (Z ⟨k,c⟩) (Vj ⟨k,c⟩) i).trans (Zd (⟨k,c⟩:Ve)));exact⟨hw.2.2.1.trans (by dsimp[U];linarith only[hc 0,hc 1,hc 2,hc 3]),hw.2.2.2.1.trans (by dsimp[U];linarith only[hc 0,hc 1,hc 2,hc 3]),hw.2.2.2.2.1.trans (by dsimp[U];linarith only[hc 0,hc 1,hc 2,hc 3]),hw.2.2.2.2.2.trans (by dsimp[U];linarith only[hc 0,hc 1,hc 2,hc 3])⟩
  have L:∀ {F1 F2:O->O} {K:O},0<=K->l F1 Ve->l F2 Ve ->(∀ k∈Ve,|F1 k-F2 k|<=K)->|(∫ k in s..1,F1 k) - ∫ k in s..1,F2 k|<=3*V*K:=fun {F1 F2 K} hK c1 c2 v9=>(by have qg:uIcc s 1⊆Ve:=fun k c=>(by rw[u0 j.2] at c;exact⟨l2 j.1 c.1,c.2⟩);rw[← i5 (c1.mono qg).intervalIntegrable (c2.mono qg).intervalIntegrable];have h:=i4 (f:=fun k=>F1 k-F2 k) (C:=K) (a:=s) (b:=1) fun k c=>(by rw[Q4 j.2] at c;rw[n2];exact v9 k ⟨l2 j.1 c.1.le,c.2⟩);rw[n2,Q6 (Qf.mpr j.2)] at h;nlinarith only[h,qh,hK]);have qt:3*V*10^7<=1:=(by dsimp[V];norm_num);have qm:3*V*10^11<=1:=(by dsimp[V];norm_num);have qb:3*V*(10^7*U)<=U:=(by nlinarith only[qt,hv]);have jl:3*V*(10^11*U)<=U:=(by nlinarith only[qm,hv]);have hq:X<=U:=(by dsimp[U];linarith[Yu (x:=Z) (y:=Vj)]);have qr:|Kn P Z s-Kn (P0 V) Vj s|<=(J+1)*U:=(by have hi:=(L (K:=10^7*U) (by positivity) (hj.2.2.1.comp (kP kI) fun k c=>⟨j,c⟩) (hk.2.2.1.comp (kP kI) fun k c=>⟨j,c⟩) fun k c=>(N k c).1).trans qb;dsimp only[Function.comp_apply,id_eq] at hi;dsimp[Kn];rw[v.1,J7];rw[show (H8 V s+Fh P s - ∫ k in s..1,Bb P Z s k) - (H8 V s - ∫ k in s..1,Bb (P0 V) Vj s k) =Fh P s-((∫ k in s..1,Bb P Z s k) - ∫ k in s..1,Bb (P0 V) Vj s k) by ring];exact (Qm _ _).trans (by nlinarith only[q.1,hi,hq,hg]));have qq:|Ko P Z s-Ko (P0 V) Vj s|<=(J+1)*U:=(by have hi:=(L (K:=10^7*U) (by positivity) (hj.2.2.2.1.comp (kP kI) fun k c=>⟨j,c⟩) (hk.2.2.2.1.comp (kP kI) fun k c=>⟨j,c⟩) fun k c=>(N k c).2.1).trans qb;dsimp only[Function.comp_apply,id_eq] at hi;dsimp[Ko];rw[v.2.1,Va];rw[show (Fi P s - ∫ k in s..1,B7 P Z s k) - -(∫ k in s..1,B7 (P0 V) Vj s k) =Fi P s-((∫ k in s..1,B7 P Z s k) - ∫ k in s..1,B7 (P0 V) Vj s k) by ring];exact (Qm _ _).trans (by nlinarith only[q.2.1,hi,hq,hg]));have q4:|h5 P Z s-h5 (P0 V) Vj s|<=(J+10^8)*U:=(by have hi:=(L (K:=10^11*U) (by positivity) (hj.2.2.2.2.1.comp (kP kI) fun k c=>⟨j,c⟩) (hk.2.2.2.2.1.comp (kP kI) fun k c=>⟨j,c⟩) fun k c=>(N k c).2.2.1).trans jl;dsimp only[Function.comp_apply,id_eq] at hi;dsimp[h5];rw[v.2.2.1,J7];rw[show (H7 s+Fy P s-(-Bb P Z s s + ∫ k in s..1,Gi P Z s k)) - (H7 s-(-Bb (P0 V) Vj s s + ∫ k in s..1,Gi (P0 V) Vj s k)) =Fy P s+((Bb P Z s s - Bb (P0 V) Vj s s) - ((∫ k in s..1,Gi P Z s k) - ∫ k in s..1,Gi (P0 V) Vj s k)) by ring];exact (a4 _ _).trans (Q8 q.2.2.1 ((Qm _ _).trans (Q8 (N s j).1 hi))) |>.trans (by nlinarith only[hv,hq,hg]));have q3:|h4 P Z s-h4 (P0 V) Vj s|<=(J+10^8)*U:=(by have hi:=(L (K:=10^11*U) (by positivity) (hj.2.2.2.2.2.comp (kP kI) fun k c=>⟨j,c⟩) (hk.2.2.2.2.2.comp (kP kI) fun k c=>⟨j,c⟩) fun k c=>(N k c).2.2.2).trans jl;dsimp only[Function.comp_apply,id_eq] at hi;dsimp[h4];rw[v.2.2.2,Va];rw[show (Fz P s-(-B7 P Z s s + ∫ k in s..1,Gj P Z s k)) - -(-B7 (P0 V) Vj s s + ∫ k in s..1,Gj (P0 V) Vj s k) =Fz P s+((B7 P Z s s - B7 (P0 V) Vj s s) - ((∫ k in s..1,Gj P Z s k) - ∫ k in s..1,Gj (P0 V) Vj s k)) by ring];exact (a4 _ _).trans (Q8 q.2.2.2 ((Qm _ _).trans (Q8 (N s j).2.1 hi))) |>.trans (by nlinarith only[hv,hq,hg]));have bP:=Vn Y j;have b0:=Vn hz j
  have q5:=Hz r (jm.trans g) (Vd j) bP.1 b0.1 bP.2.1 b0.2.1 bP.2.2.1 b0.2.2.1 bP.2.2.2 b0.2.2.2
   jy jo jx jn jq jh jp jg
  dsimp only at q5;have hh:Ze Vj s 0=xo s/\Ze Vj s 1=xo s/\Ze Vj s 2=Vr s/\Ze Vj s 3=Vr s:=(by rw[Ax Vj j];exact⟨rfl,rfl,rfl,rfl⟩);have q2:(Ad (P0 V) s (Ze Vj s 0) (Ze Vj s 1) (Ze Vj s 2) (Ze Vj s 3) (Kn (P0 V) Vj s) (Ko (P0 V) Vj s) (h5 (P0 V) Vj s) (h4 (P0 V) Vj s)).1=Am s:=(by rw[← jd.1];dsimp[T];rw[H]);have q1:(Ad (P0 V) s (Ze Vj s 0) (Ze Vj s 1) (Ze Vj s 2) (Ze Vj s 3) (Kn (P0 V) Vj s) (Ko (P0 V) Vj s) (h5 (P0 V) Vj s) (h4 (P0 V) Vj s)).2=Am s:=(by rw[← jd.2];dsimp[T];rw[H]);rw[q2,q1,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2] at q5;have jw:U<=(6*A+1)*X:=by dsimp[U];nlinarith only[hy,hd,jk]
  have j7:|Ze Z s 0-xo s|+|Ze Z s 1-xo s|+|Ze Z s 2-Vr s|+|Ze Z s 3-Vr s| +
    |Kn P Z s-Kn (P0 V) Vj s|+|Ko P Z s-Ko (P0 V) Vj s| +
    |h5 P Z s-h5 (P0 V) Vj s|+|h4 P Z s-h4 (P0 V) Vj s|+X <=
    20*(J+10^8+1)*(2*A+1)*X:=by
   have q8:(J+1)*U+(J+1)*U+(J+10^8)*U+(J+10^8)*U<=4*(J+10^8+1)*U:=(by nlinarith only[hv]);have vi:4*(J+10^8+1)*U<=12*(J+10^8+1)*(2*A+1)*X:=(by have h6:(6*A+1)*X<=3*(2*A+1)*X:=(by nlinarith only[hd,jk]);have hm:=d3 (jw.trans h6) (by positivity:(0:O)<=4*(J+10^8+1));linarith only[hm]);have vh:4*((4/3)*A*X)+X<=8*(J+10^8+1)*(2*A+1)*X:=(by have qw:(1:O)<=J+10^8+1:=(by linarith only[hg]);have vj:(16/3)*A+1<=8*(2*A+1):=(by linarith only[jk]);have vb:((16/3)*A+1)*X<=8*(2*A+1)*X:=d4 vj hd;have va:8*(2*A+1)*X<=8*(J+10^8+1)*(2*A+1)*X:=(by have:=d4 qw (by positivity:(0:O)<=8*(2*A+1)*X);linarith only[this]);linarith only[vb,va]);linarith only[h0,h1,h2,h3,qr,qq,q4,q3,q8,vi,vh]
  exact⟨h0.trans (d4 h9 hd),h1.trans (d4 h9 hd),h2.trans (d4 h9 hd),h3.trans (d4 h9 hd),q5.1.trans (by dsimp[C];nlinarith only[j7]),q5.2.trans (by dsimp[C];nlinarith only[j7])⟩
 . intro D B d z w hD s j;have v0:0<=d:=l2 (o _) (hD 0).1;have qp:=hx D B d z w hD;have hc:∀ i:Fin 4,|Ze (fp D z).1 s i-Ze (fp B w).1 s i|<=C*d:=fun i=>(by rw[Ax _ j,Ax _ j,← dist_eq];exact (((Zh _ _ i).trans (Zd (⟨s,j⟩:Ve))).trans qp).trans (d4 h9 v0));exact⟨hc 0,hc 1,hc 2,hc 3⟩
 . intro P r s j;have v8:=jf P r;refine⟨?_,?_,?_,?_⟩ <;> (dsimp[T,Ze];rw[v8];rfl)
lemma Vi.neg_neg {a:O} (P:Vi a):P.neg.neg=P:=by cases P;simp[Vi.neg]
def Kh:O:=xo (1-V)
def Ka:O:=xo (1-2*V)
def Aa:O:=xo Vo
def F7:O:=(Ka+Aa)/2
def Vx:O:=arctan Vo
def Hi:O:=arctan (1-2*V)
def D3:O:=arctan (1-V)
def Kd:O:=arccos F7
lemma K9 {s:O} (f:0<=s) : cos (arctan s)=xo s/\sin (arctan s)=s*xo s /\arccos (xo s)=arctan s/\tan (arctan s)=s:=by have d:cos (arctan s)=xo s:=(by rw[cos_arctan];dsimp[xo]);have b:sin (arctan s)=s*xo s:=(by rw[sin_arctan];dsimp[xo];ring);have c:0<=arctan s:=(by rw[← arctan_zero];exact Y1 f);have a:arctan s<=π:=l2 (Yz (Y2 s)) (by linarith[Z2]);exact⟨d,b,by rw[← d,Wo c a],tan_arctan s⟩
lemma Kj : 0< Vk/\Vk< Kh/\Kh< Ka/\Ka< F7/\F7< Aa/\Aa<1 /\0< Vx/\Vx< Kd/\Kd< Hi/\Hi< D3/\D3<π/4/\π/4<π/2:=by have a:SA xo (Icc (1/2) 1):=We (c0 _ _) (fun t _=>(Cw (Ke t).continuousAt)) fun t j=>(by rw[W6] at j;rw[(Ke t).deriv];linarith[(Ks j.1.le j.2.le).2.2.2]);have k:Vk=xo 1:=(by dsimp[Vk,xo];norm_num);have v:Vo<1-2*V:=(by dsimp[Vo,V];norm_num);have u:1-2*V<1-V:=(by dsimp[V];norm_num);have g:1-V<1:=(by dsimp[V];norm_num);have f:1/2<=Vo:=(by dsimp[Vo,V];norm_num);have h:Vk< Kh:=(by rw[k];exact a ⟨by linarith,Yz g⟩ ⟨by norm_num,Qe⟩ g);have i:Kh< Ka:=a ⟨by linarith,by linarith⟩ ⟨by linarith,Yz g⟩ u;have w:Ka< Aa:=a ⟨f,by linarith⟩ ⟨by linarith,by linarith⟩ v;have c:Ka< F7:=(by dsimp[F7];linarith);have b:F7< Aa:=(by dsimp[F7];linarith);have d:Aa<1:=(by have:=(Ks f (by linarith)).2.1;dsimp[Aa];linarith);have m:0< Vk:=(by dsimp[Vk];positivity);have q:0< Vx:=(by dsimp[Vx];rw[← arctan_zero];exact Yf (by linarith));have x:Vx< Hi:=Yf v;have p:Hi< D3:=Yf u;have n:D3<π/4:=(by dsimp[D3];rw[← Y3];exact Yf g);have s:Vx< Kd:=(by dsimp[Vx,Kd];rw[← (K9 (by linarith:(0:O)<=Vo)).2.2.1];exact Yg (by linarith) b d.le);have r:Kd< Hi:=(by dsimp[Hi,Kd];rw[← (K9 (by linarith:(0:O)<=1-2*V)).2.2.1];exact Yg (show -1<=Ka by linarith) c (by linarith));exact⟨m,h,i,c,b,d,q,s,r,p,n,by linarith[Z2]⟩
lemma Bw {a b c d:O} {f t g:O->O} (u:∀ x∈Icc a b,DW f (t x) (Icc a b) x) (k:MapsTo g (Icc c d) (Icc a b)) (i:∀ y∈Icc c d,f (g y)=y) (m:l g (Icc c d)) {h:O} (j:h∈Icc c d) (s:t (g h)≠0) : DW g (t (g h))⁻¹ (Icc c d) h:=by
 dsimp[DW];rw[hasDerivWithinAt_iff_tendsto_slope];have r:=(hasDerivWithinAt_iff_tendsto_slope.mp (u (g h) (k j)))
 have q:Tendsto g (𝓝[Icc c d \ {h}] h) (𝓝[Icc a b \ {g h}] (g h)):=by
  refine tendsto_nhdsWithin_iff.mpr ⟨(m h j).mono sdiff_subset,?_⟩
  filter_upwards [n1] with y hy
  refine⟨k hy.1,fun p=>hy.2 ?_⟩
  rw[mem_singleton_iff] at p ⊢;rw[← i y hy.1,← i h j,p]
 have n:=(r.comp q).inv₀ s;refine n.congr' ?_;filter_upwards [n1] with y hy;simp only[Function.comp_apply,slope_def_field,i y hy.1,i h j,inv_div]
lemma Bh {a b:O} {φ φ' g:O->O} (j:a<=b) (c:l φ (Icc a b)) (h:∀ x∈Ioo a b,DA φ (φ' x) x) (d:∀ x∈Ioo a b,φ' x<0) : IntervalIntegrable g volume (φ b) (φ a)↔IntervalIntegrable (fun x=>(-φ' x)*g (φ x)) volume a b:=by
 rcases Jn j with rfl | hlt
 . simp
 .
  have f:SA φ (Icc a b):=We (c0 a b) c fun x i=>(by rw[W6] at i;rw[(h x i).deriv];exact d x i);have p:φ b<=φ a:=Yz (f (W4.mpr j) (W5.mpr j) hlt)
  have m:φ '' Ioo a b=Ioo (φ b) (φ a):=by
   ext y;constructor
   . rintro ⟨x,i,rfl⟩;exact⟨f (e i) (W5.mpr j) i.2,f (W4.mpr j) (e i) i.1⟩
   . intro n;obtain⟨x,i,q⟩:=Wh j c ⟨n.1.le,Yz n.2⟩;refine⟨x,⟨Y8 i.1 fun k=>by subst k;linarith[n.2],Y8 i.2 fun k=>by subst k;linarith[n.1]⟩,q⟩
  rw[j0 p,j0 j,← m,integrableOn_image_iff_integrableOn_abs_deriv_smul Q0 (fun x i=>(Dw (h x i))) (f.injOn.mono e)];exact integrableOn_congr_fun (fun x i=>by rw[smul_eq_mul,Y9 (d x i)]) Q0
lemma Bi {a b:O} {φ φ' g:O->O} (j:a<=b) (c:l φ (Icc a b)) (h:∀ x∈Ioo a b,DA φ (φ' x) x) (d:∀ x∈Ioo a b,0<φ' x) : IntervalIntegrable g volume (φ a) (φ b)↔IntervalIntegrable (fun x=>φ' x*g (φ x)) volume a b:=by
 rcases Jn j with rfl | hlt
 . simp
 .
  have f:StrictMonoOn φ (Icc a b):=Wf (c0 a b) c fun x i=>(by rw[W6] at i;rw[(h x i).deriv];exact d x i);have p:φ a<=φ b:=Yz (f (W4.mpr j) (W5.mpr j) hlt)
  have m:φ '' Ioo a b=Ioo (φ a) (φ b):=by
   ext y;constructor
   . rintro ⟨x,i,rfl⟩;exact⟨f (W4.mpr j) (e i) i.1,f (e i) (W5.mpr j) i.2⟩
   . intro n;obtain⟨x,i,q⟩:=Wg j c ⟨n.1.le,Yz n.2⟩;refine⟨x,⟨Y8 i.1 fun k=>by subst k;linarith[n.1],Y8 i.2 fun k=>by subst k;linarith[n.2]⟩,q⟩
  rw[j0 p,j0 j,← m,integrableOn_image_iff_integrableOn_abs_deriv_smul Q0 (fun x i=>(Dw (h x i))) (f.injOn.mono e)];exact integrableOn_congr_fun (fun x i=>by rw[smul_eq_mul,Q5 (d x i)]) Q0
lemma Dr {a:O} (q:0< a) (k:a<π/2) : IntervalIntegrable (fun f=>1/√(cos a^2-cos f^2)) volume a (π/2):=by
 have p:a<=π/2:=k.le;have b:0< sin a:=Ws q (by linarith[Z2]);have d:0< cos a:=Wr ⟨by linarith,k⟩;have w:=(j0 p).mp (Vs p);rw[j0 p];refine (w.const_mul (1/√(cos a*sin a))).mono' (Zr (by fun_prop)) ?_;change ∀ᵐ f ∂volume.restrict (Ioo a (π/2)),‖1/√(cos a^2-cos f^2)‖<=(1/√(cos a*sin a))*(1/√(f-a));rw[ib Q0];refine Jt fun f g=>?_;have j:0< cos f:=Wr ⟨by linarith[g.1],g.2⟩
 obtain⟨c,v,s⟩:=Jo cos (fun t=>-sin t) g.1
  C3 (fun t _=>W8 t)
 have i:sin a<=sin c:=Yx (by linarith) (Yz (l1 v.2 g.2)) v.1.le;have m:sin a*(f-a)<=cos a-cos f:=(by have x:cos f-cos a=-sin c*(f-a):=(by have:=(J5 (Z0 (sQ g.1))).mp s;linarith);nlinarith only[x,i,g.1]);have u:cos a*sin a*(f-a)<=cos a^2-cos f^2:=(by have h:0< cos a-cos f:=l3 (Qi b (sQ g.1)) m;rw[show cos a^2-cos f^2=(cos a+cos f)*(cos a-cos f) by ring];nlinarith only[m,d,j,h]);have r:√(cos a*sin a)*√(f-a)<=√(cos a^2-cos f^2):=(by rw[← Zl (by positivity)];exact s3 u);have n:0<√(cos a*sin a)*√(f-a):=Qi (sP (Qi d b)) (sP (sQ g.1));rw[n2,Q6 (by positivity),one_div_mul_one_div];exact Jx n r
lemma G0 {a c b:O} (d:cos a≠0) : (c*sin b)^2-tan a^2*(c*cos b)^2=(c/cos a)^2*(cos a^2-cos b^2):=by rw[Real.tan_eq_sin_div_cos];field_simp[d];rw[sin_sq b,sin_sq a];ring
lemma Ga {c a:O} (f:0<=c) (b:a∈Ioo c (π/2)) : 0< cos c^2-cos a^2 /\DA (fun x=>√(cos c^2-cos x^2)) (cos a*sin a/√(cos c^2-cos a^2)) a:=by have g:cos a< cos c:=Wd ⟨f,by linarith[b.1,b.2,Z2]⟩ ⟨by linarith[b.1],by linarith[b.2,Z2]⟩ b.1;have d:0< cos c^2-cos a^2:=(by nlinarith only[g,Wr ⟨by linarith[b.1,Z2],b.2⟩]);refine⟨d,(show (2*cos a*sin a)/(2*√(cos c^2-cos a^2))=cos a*sin a/√(cos c^2-cos a^2) by ring) ▸ ((show -((2:ℕ)*cos a^(2-1)*(-sin a))=2*cos a*sin a by norm_num) ▸ ((W8 a).pow 2).const_sub (cos c^2)).sqrt d.ne'⟩
lemma Dz {c:O} (f:0< c) (b:c<π/2) {G:O->O} (g:l G (Icc c (π/2))) : IntervalIntegrable (fun a=>G a/√(cos c^2-cos a^2)) volume c (π/2):=by obtain⟨B,i⟩:=(Ec Q2) g;have d:=(j0 b.le).mp (Dr f b);rw[j0 b.le];refine (d.const_mul B).mono' ((((g.mono e).aestronglyMeasurable Q0).mul d.aestronglyMeasurable).congr (Jt fun a=>by change G a*(1/√(cos c^2-cos a^2))=_;ring)) ?_;change ∀ᵐ a ∂volume.restrict (Ioo c (π/2)),‖G a/√(cos c^2-cos a^2)‖<=B*(1/√(cos c^2-cos a^2));rw[ib Q0];exact Jt fun a h=>by rw[Qr,Qt (s1 _),Y4];exact d1 (i a (e h)) (s1 _)
lemma Hr {c:O} (b:c<π/2) {R f g G:O->O} (r:∀ a∈Icc c (π/2),DW R (f a) (Icc c (π/2)) a) (k:l R (Icc c (π/2))) (p:∀ a∈Ioo c (π/2),f a*cos a-R a*sin a<0) (m:IntervalIntegrable G volume c (π/2)) (i:EqOn (fun a=>-(f a*cos a-R a*sin a)*g (R a*cos a)) G (Ioo c (π/2))) : IntervalIntegrable g volume 0 (R c*cos c)/\∫ q in (0:O)..(R c*cos c),g q=∫ a in c..(π/2),G a:=by
 have n:∀ a∈Ioo c (π/2),DA (fun x=>R x*cos x) (f a*cos a-R a*sin a) a:=fun a h =>
  (show f a*cos a+R a*(-sin a)=f a*cos a-R a*sin a by ring)▸(((r a (e h)).hasDerivAt (Q3 h.1 h.2)).mul (W8 a))
 have d:=Bh (g:=g) (φ:=fun a=>R a*cos a) (φ':=fun a=>f a*cos a-R a*sin a) b.le (k.mul C3) n p;have j:=A5 (g:=g) (φ:=fun a=>R a*cos a) (φ':=fun a=>f a*cos a-R a*sin a) b.le (k.mul C3) n p;rw[cos_pi_div_two,J9] at d j;exact⟨by rw[d,j0 b.le];exact ((j0 b.le).mp m).congr_fun i.symm Q0,by rw[j,i1 b.le,i1 b.le,ia,ia];exact n3 Q0 i⟩
lemma Hs {d:O} (b:d<π/2) {r f g G:O->O} (s:∀ a∈Icc d (π/2),DW r (f a) (Icc d (π/2)) a) (i:l r (Icc d (π/2))) (p:∀ a∈Ioo d (π/2),f a*cos a-r a*sin a<0) (m:IntervalIntegrable G volume d (π/2)) (j:EqOn (fun a=>-(f a*cos a-r a*sin a)*g (-r a*cos a)) G (Ioo d (π/2))) : IntervalIntegrable g volume (-r d*cos d) 0/\∫ q in (-r d*cos d)..(0:O),g q=∫ a in d..(π/2),G a:=by
 have n:∀ a∈Ioo d (π/2),DA (fun x=>-r x*cos x) (-(f a*cos a-r a*sin a)) a:=fun a c =>
  (show -f a*cos a+-r a*(-sin a)=-(f a*cos a-r a*sin a) by ring)▸(((s a (e c)).hasDerivAt (Q3 c.1 c.2)).neg.mul (W8 a))
 have h:=Bi (g:=g) (φ:=fun a=>-r a*cos a) (φ':=fun a=>-(f a*cos a-r a*sin a)) b.le (i.neg.mul C3) n (fun a c=>by linarith[p a c]);have k:=Ai (g:=g) (φ:=fun a=>-r a*cos a) (φ':=fun a=>-(f a*cos a-r a*sin a)) b.le (i.neg.mul C3) n (fun a c=>by linarith[p a c]);rw[cos_pi_div_two,J9] at h k;exact⟨by rw[h,j0 b.le];exact ((j0 b.le).mp m).congr_fun j.symm Q0,by rw[k,i1 b.le,i1 b.le,ia,ia];exact n3 Q0 j⟩
lemma Fd {d:O} (m:0<=d) (h:d<π/2) {R r R' r' f:O->O} (Z:∀ a∈Icc d (π/2),DW R (R' a) (Icc d (π/2)) a) (Y:∀ a∈Icc d (π/2),DW r (r' a) (Icc d (π/2)) a) (G:l R' (Icc d (π/2))) (B:l r' (Icc d (π/2))) (K:∀ a∈Icc d (π/2),0< R a) (J:∀ a∈Icc d (π/2),0< r a) (S:∀ a∈Ioo d (π/2),R' a*cos a-R a*sin a<0) (Q:∀ a∈Ioo d (π/2),r' a*cos a-r a*sin a<0) (hf:∀ a∈Icc d (π/2),f (R a*cos a)=R a*sin a/\f (-r a*cos a)=r a*sin a) :
  let w:=cos d;let s:=tan d;(2/w)*∫ z in (-r d*w)..(R d*w),√(f z^2-s^2*z^2) =∫ t in (0:O)..w,(R (arccos t)^2+r (arccos t)^2)/√(w^2-t^2):=by
 intro w s;have j:0< w:=Wr ⟨by linarith[Z2],h⟩;have y:l R (Icc d (π/2)):=fun a c=>(Z a c).continuousWithinAt;have v:l r (Icc d (π/2)):=fun a c=>(Y a c).continuousWithinAt
 have u:∀ {b i:O->O},(∀ a∈Icc d (π/2),DW b (i a) (Icc d (π/2)) a) ->l b (Icc d (π/2))->l i (Icc d (π/2)) ->(2/w)*∫ a in d..(π/2),(-(i a*cos a-b a*sin a))*((b a/w)*√(w^2-cos a^2)) =∫ t in (0:O)..w,b (arccos t)^2/√(w^2-t^2):=fun {b i} W k n=>by
  have U:l (fun a=>b a^2*cos a*√(w^2-cos a^2)) (Icc d (π/2)):=((k.pow 2).mul C3).mul ((kC.sub (C3.pow 2)).sqrt)
  have T:∀ a∈Ioo d (π/2),DA (fun x=>b x^2*cos x*√(w^2-cos x^2)) ((2*b a*i a*cos a-2*b a^2*sin a)*√(w^2-cos a^2) + w^2*b a^2*sin a/√(w^2-cos a^2)) a:=fun a c=>by
   have h1:DA (fun x=>b x^2*cos x) (2*b a*i a*cos a-b a^2*sin a) a:=(show ((2:ℕ)*b a^(2-1)*i a)*cos a+b a^2*(-sin a)=2*b a*i a*cos a-b a^2*sin a by norm_num;ring) ▸ (((W a (e c)).hasDerivAt (Q3 c.1 c.2)).pow 2).mul (W8 a);have h2:=Ga m c;have X:√(w^2-cos a^2)^2=w^2-cos a^2:=s2 h2.1.le
   exact (show (2*b a*i a*cos a-b a^2*sin a)*√(w^2-cos a^2)+b a^2*cos a*(cos a*sin a/√(w^2-cos a^2)) =(2*b a*i a*cos a-2*b a^2*sin a)*√(w^2-cos a^2)+w^2*b a^2*sin a/√(w^2-cos a^2) by
    field_simp[(sP h2.1).ne'];rw[X];ring)▸(h1.mul h2.2)
  have M:IntervalIntegrable (fun a=>b a^2*sin a/√(w^2-cos a^2)) volume d (π/2):=by
   rcases Jn m with rfl | hβp
   . rw[j0 h.le];refine ((j0 h.le).mp ((Ii (k.pow 2)) h.le)).congr_fun (fun a c=>?_) Q0
     have L:0< sin a:=Ws c.1 (by linarith[c.2,Z2]);exact (by rw[show w=1 from Wm,Jh,← sin_sq,sqrt_sq L.le,Y5 _ L.ne']:b a^2*sin a/√(w^2-cos a^2)=b a^2).symm
   . exact Dz hβp h ((k.pow 2).mul C4)
  have E:IntervalIntegrable (fun a=>(2*b a*i a*cos a-2*b a^2*sin a)*√(w^2-cos a^2)) volume d (π/2):=((((kM k).mul n).mul C3).sub ((kM (k.pow 2)).mul C4)).mul ((kC.sub (C3.pow 2)).sqrt) |>.intervalIntegrable_of_Icc h.le;have D:IntervalIntegrable (fun a=>w^2*b a^2*sin a/√(w^2-cos a^2)) volume d (π/2):=(M.const_mul (w^2)).congr fun a _=>(by ring);have N:=Za h.le U T (E.add D);rw[show b (π/2)^2*cos (π/2)*√(w^2-cos (π/2)^2)-b d^2*cos d*√(w^2-cos d^2)=0 by simp[w,cos_pi_div_two],i6 E D,show ∫ a in d..(π/2),w^2*b a^2*sin a/√(w^2-cos a^2) =w^2*∫ a in d..(π/2),b a^2*sin a/√(w^2-cos a^2) by rw[← i3];congr 1;ext a;ring] at N;have H:(2/w)*∫ a in d..(π/2),(-(i a*cos a-b a*sin a))*((b a/w)*√(w^2-cos a^2)) =∫ a in d..(π/2),b a^2*sin a/√(w^2-cos a^2):=(by rw[show (2/w)*∫ a in d..(π/2),(-(i a*cos a-b a*sin a))*((b a/w)*√(w^2-cos a^2)) =-(1/w^2)*∫ a in d..(π/2),(2*b a*i a*cos a-2*b a^2*sin a)*√(w^2-cos a^2) by rw[← i3,← i3];congr 1;ext a;ring,show ∫ a in d..(π/2),(2*b a*i a*cos a-2*b a^2*sin a)*√(w^2-cos a^2) =-(w^2*∫ a in d..(π/2),b a^2*sin a/√(w^2-cos a^2)) by linarith];field_simp[J1 2 j.ne']);rw[H]
  have P:=A5 (g:=fun t=>b (arccos t)^2/√(w^2-t^2)) (φ:=cos) (φ':=fun a=>-sin a) h.le
   C3 (fun a _=>W8 a) fun a c=>by linarith[Ws (l4 m c.1) (by linarith[c.2,Z2])]
  rw[cos_pi_div_two] at P;rw[P,i1 h.le,i1 h.le,ia,ia];exact n3 Q0 fun a c=>by rw[Wo (l4 m c.1).le (by linarith[c.2,Z2])];ring
 have q:∀ {b i:O->O},l b (Icc d (π/2))->l i (Icc d (π/2)) ->IntervalIntegrable (fun a=>(-(i a*cos a-b a*sin a))*((b a/w)*√(w^2-cos a^2))) volume d (π/2):=fun {b i} k n =>
  (Ii (((n.mul C3).sub (k.mul C4)).neg.mul ((k.div_const w).mul ((kC.sub (C3.pow 2)).sqrt)))) h.le
 have F:=Hr (g:=fun z=>√(f z^2-s^2*z^2)) h Z y S (q y G) fun a c=>(by dsimp only[w,s];rw[(hf a (e c)).1,G0 j.ne',Zl (q0 _),sqrt_sq (Qh (K a (e c)).le j.le)]);have A:=Hs (g:=fun z=>√(f z^2-s^2*z^2)) h Y v Q (q v B) fun a c=>by dsimp only[w,s];rw[(hf a (e c)).2,show (-r a*cos a)^2=(r a*cos a)^2 by ring,G0 j.ne',Zl (q0 _),sqrt_sq (Qh (J a (e c)).le j.le)]
 have p:∀ {b:O->O},l b (Icc d (π/2))->IntervalIntegrable (fun t=>b (arccos t)^2/√(w^2-t^2)) volume 0 w:=fun {b} k =>
  Fa Qe j.le j ((k.comp C5 fun t ht =>
   ⟨by rw[← Wo m (by linarith[Z2])];exact Wj ht.2,by rw[← Wk];exact Wj ht.1⟩).pow 2)
 rw[← i7 A.1 F.1,mul_add,A.2,F.2,u Y v B,u Z y G,add_comm,← i6 (p y) (p v)];congr 1;ext t;ring
lemma H3 {h:O} (j:0< h) (i:h<π/2) {R r N A f:O->O} (hR:∀ a∈Icc h (π/2),DW R (N a) (Icc h (π/2)) a) (hr:∀ a∈Icc h (π/2),DW r (A a) (Icc h (π/2)) a) (y:l N (Icc h (π/2))) (u:l A (Icc h (π/2))) (H:∀ a∈Icc h (π/2),0< R a) (B:∀ a∈Icc h (π/2),0< r a) (Z:∀ a∈Ioo h (π/2),N a*cos a-R a*sin a<0) (Y:∀ a∈Ioo h (π/2),A a*cos a-r a*sin a<0) (P:R (π/2)=r (π/2)) (hf:∀ a∈Icc h (π/2),f (R a*cos a)=R a*sin a/\f (-r a*cos a)=r a*sin a) :
  let w:=cos h;let s:=tan h;∫ m in (-r h*w)..(R h*w),m/√(f m^2-s^2*m^2) =-(w^3/(1-w^2))*∫ t in (0:O)..w,((N (arccos t)-A (arccos t))*sin (arccos t) + (R (arccos t)-r (arccos t))*t)/√(w^2-t^2):=by
 intro w s;have d:0< w:=Wr ⟨by linarith[Z2],i⟩;have p:w<1:=(by rw[← Wm];exact Wd ⟨Qe,by linarith[Z2]⟩ ⟨j.le,by linarith[Z2]⟩ j);have h5:0<1-w^2:=(by nlinarith only[d,p]);have J:l R (Icc h (π/2)):=fun a b=>(hR a b).continuousWithinAt;have E:l r (Icc h (π/2)):=fun a b=>(hr a b).continuousWithinAt;have U:IntervalIntegrable (fun a=>w*(R a*sin a-N a*cos a)*cos a/√(w^2-cos a^2)) volume h (π/2):=Dz j i (((kC (c:=w)).mul ((J.mul C4).sub (y.mul C3))).mul C3);have T:IntervalIntegrable (fun a=>-(w*(r a*sin a-A a*cos a)*cos a/√(w^2-cos a^2))) volume h (π/2):=(Dz j i (((kC (c:=w)).mul ((E.mul C4).sub (u.mul C3))).mul C3)).neg;have v:=Hr (g:=fun m=>m/√(f m^2-s^2*m^2)) i hR J Z U fun a b=>(by have h0:=H a (e b);dsimp only[w,s];rw[(hf a (e b)).1,G0 d.ne',Zl (q0 _),sqrt_sq (Qh h0.le d.le)];field_simp[h0.ne',d.ne'];ring);have q:=Hs (g:=fun m=>m/√(f m^2-s^2*m^2)) i hr E Y T fun a b=>(by have S:=B a (e b);dsimp only[w,s];rw[(hf a (e b)).2,show (-r a*cos a)^2=(r a*cos a)^2 by ring,G0 d.ne',Zl (q0 _),sqrt_sq (Qh S.le d.le)];field_simp[S.ne',d.ne'];ring);let D:O->O:=fun a=>R a-r a;let k:O->O:=fun a=>N a-A a;have M:l D (Icc h (π/2)):=J.sub E;have z:l k (Icc h (π/2)):=y.sub u;have Q:∫ m in (-r h*w)..(R h*w),m/√(f m^2-s^2*m^2) =w*∫ a in h..(π/2),(D a*sin a-k a*cos a)*cos a/√(w^2-cos a^2):=(by rw[← i7 q.1 v.1,q.2,v.2,← i6 T U,← i3];congr 1;ext a;dsimp[D,k];ring);have L:l (fun a=>D a*√(w^2-cos a^2)) (Icc h (π/2)):=M.mul ((kC.sub (C3.pow 2)).sqrt)
 have K:∀ a∈Ioo h (π/2),DA (fun x=>D x*√(w^2-cos x^2)) (w^2*((k a*sin a+D a*cos a)*sin a/√(w^2-cos a^2)) + (1-w^2)*((D a*sin a-k a*cos a)*cos a/√(w^2-cos a^2))) a:=fun a b=>by
  have h4:DA D (k a) a:=((hR a (e b)).sub (hr a (e b))).hasDerivAt (Q3 b.1 b.2);have n:=Ga j.le b;have h1:√(w^2-cos a^2)^2=w^2-cos a^2:=s2 n.1.le;have h2:√(w^2-cos a^2)≠0:=(sP n.1).ne'
  exact (show k a*√(w^2-cos a^2)+D a*(cos a*sin a/√(w^2-cos a^2)) =w^2*((k a*sin a+D a*cos a)*sin a/√(w^2-cos a^2)) + (1-w^2)*((D a*sin a-k a*cos a)*cos a/√(w^2-cos a^2)) by
   field_simp[h2];rw[h1];linear_combination -k a*w^2*Wt a)▸(h4.mul n.2)
 have G:=Dz j i (((z.mul C4).add (M.mul C3)).mul C4);have F:=Dz j i (((M.mul C4).sub (z.mul C3)).mul C3);dsimp only[Pi.mul_apply,Pi.add_apply,Pi.sub_apply] at G F;have W:=Za i.le L K ((G.const_mul (w^2)).add (F.const_mul (1-w^2)));rw[show D (π/2)*√(w^2-cos (π/2)^2)-D h*√(w^2-cos h^2)=0 by simp[D,w,P],i6 (G.const_mul (w^2)) (F.const_mul (1-w^2)),i3,i3] at W;have h3:∫ a in h..(π/2),(D a*sin a-k a*cos a)*cos a/√(w^2-cos a^2) =-(w^2/(1-w^2))*∫ a in h..(π/2),(k a*sin a+D a*cos a)*sin a/√(w^2-cos a^2):=(by rw[show -(w^2/(1-w^2))*∫ a in h..(π/2),(k a*sin a+D a*cos a)*sin a/√(w^2-cos a^2) =(-(w^2*∫ a in h..(π/2),(k a*sin a+D a*cos a)*sin a/√(w^2-cos a^2)))/(1-w^2) by ring,J5 h5.ne'];linarith);rw[Q,h3];have X:=A5 (g:=fun t=>((N (arccos t)-A (arccos t))*sin (arccos t)+(R (arccos t)-r (arccos t))*t)/√(w^2-t^2)) (φ:=cos) (φ':=fun a=>-sin a) i.le C3 (fun a _=>W8 a) fun a b=>(by linarith[Ws (l1 j b.1) (by linarith[b.2,Z2])]);rw[cos_pi_div_two] at X;rw[X,show w*(-(w^2/(1-w^2))*∫ a in h..(π/2),(k a*sin a+D a*cos a)*sin a/√(w^2-cos a^2)) =-(w^3/(1-w^2))*∫ a in h..(π/2),(k a*sin a+D a*cos a)*sin a/√(w^2-cos a^2) by ring];congr 1;rw[i1 i.le,i1 i.le,ia,ia];exact n3 Q0 fun a b=>by rw[Wo (l1 j b.1).le (by linarith[b.2,Z2])];dsimp[D,k];ring
lemma Gb {P:Vi V} (hP:P.Bounded (1/40)) {s b:O} (hs:Vo<=s) (n:s<=b) (J:b<=1) {i d:O->O} (m:l i Ve) (A:l d Ve) (h7:∀ a∈Ve,3/5<=|i a|/\|i a|<=1) : ∫ t in s..b,(∫ a in t..1,(-K1 P t a (i a)*d a)/√(a-t)) =(∫ a in b..1,(-d a)*√(a-b)*√(Vq P b a (i a))) - ∫ a in s..1,(-d a)*√(a-s)*√(Vq P s a (i a)):=by
 rcases Jn n with rfl | hlt
 . simp
 .
  have W:∀ p∈Ve×ˢVe,0< Vq P p.1 p.2 (i p.2):=fun p q=>(by linarith[Vp hP (by norm_num) (Vd q.1).1 (Vd q.2).1 (h7 p.2 q.2).1]);have h6:l (fun p:O × O=>-K1 P p.1 p.2 (i p.2)*d p.2) (Ve×ˢVe):=((Vu P (S:=Ve×ˢVe) kF kS (m.comp kS fun p q=>q.2) W).1.neg).mul (A.comp kS fun p q=>q.2);obtain⟨M,hM⟩:=(Ec (Q2.prod Q2)) h6;have hr:0<=M:=l2 (Qu _) (hM (s,s) ⟨⟨hs,l2 n J⟩,⟨hs,l2 n J⟩⟩);let T:Set (O × O):={p:O × O | s< p.1/\p.1< b/\p.1< p.2/\p.2<1};have x:MeasurableSet T:=(Zo V3 Zy).inter ((Zo Zy V3).inter ((Zo Zy V2).inter (Zo V2 V3)));let F:O × O->O:=T.indicator fun p=>(-K1 P p.1 p.2 (i p.2)*d p.2)/√(p.2-p.1);have v:T⊆Ve×ˢVe:=fun p q=>⟨⟨l2 hs q.1.le,l2 q.2.1.le J⟩,⟨l2 hs (Yz (l1 q.1 q.2.2.1)),Yz q.2.2.2⟩⟩
  have Z:AEStronglyMeasurable F (volume.prod volume):=by
   let w:O × O->O:=fun p=>-K1 P (D0 p.1).1 (D0 p.2).1 (i (D0 p.2).1)*d (D0 p.2).1;have K:Continuous w:=h6.comp_continuous ((continuous_subtype_val.comp (Dk.comp Z3)).prodMk (continuous_subtype_val.comp (Dk.comp Z4))) fun p=>⟨(D0 p.1).2,(D0 p.2).2⟩
   have hk:F=T.indicator (fun p=>w p/√(p.2-p.1)):=by
    ext p;by_cases q:p∈T
    . simp only[F,id0 q,w,Gu (v q).1,Gu (v q).2]
    . simp[F,ic q]
   rw[hk];exact (K.measurable.div (by fun_prop)).aestronglyMeasurable.indicator x
  have h4:Integrable F (volume.prod volume):=by
   refine⟨Z,?_⟩
   change (∫⁻ p,‖F p‖ₑ ∂volume.prod volume)<⊤
   have hh:∀ p:O × O,‖F p‖ₑ<=T.indicator (fun p=>Zb (M/√(p.2-p.1))) p:=fun p=>by
    by_cases q:p∈T
    . simp only[F,id0 q,Real.enorm_eq_ofReal_abs,Qn,Q5 (sP (sQ q.2.2.1))];exact Zt (d1 (by simpa[n2] using hM p (v q)) (s1 _))
    . simp[F,ic q]
   refine l4 (lintegral_mono hh) ?_
   rw[lintegral_prod _ (Measurable.aemeasurable (by
    refine Measurable.indicator (ENNReal.measurable_ofReal.comp ?_) x;fun_prop))]
   have h9:∀ t:O,(∫⁻ a,T.indicator (fun p=>Zb (M/√(p.2-p.1))) (t,a)) <=(Ioo s b).indicator (fun _=>Zb (2*M)) t:=fun t=>by
    by_cases j:t∈Ioo s b
    .
     rw[id0 j]
     have ho:(fun a=>T.indicator (fun p=>Zb (M/√(p.2-p.1))) (t,a)) =(Ioo t 1).indicator (fun a=>Zb (M/√(a-t))):=by
      ext a;by_cases c:a∈Ioo t 1
      . simp[T,j.1,j.2,c.1,c.2]
      . simp only[ic c];have:(t,a) ∉ T:=fun h=>c ⟨h.2.2.1,h.2.2.2⟩;simp[this]
     rw[ho,Zw Q0];have h0:t<=1:=l2 j.2.le J;have h5:IntegrableOn (fun a=>M/√(a-t)) (Ioo t 1) volume:=(by have h:=(j0 h0).mp ((Vs h0).const_mul M);exact h.congr_fun (fun a _=>by ring) Q0);rw[← Zx h5 (Jt fun a=>by positivity),← ia,← i1 h0];have Q:∫ a in t..1,M/√(a-t)=2*M*√(1-t):=(by rw[show (fun a=>M/√(a-t))=fun a=>M*(1/√(a-t)) by ext a;ring,i3,Dn h0];ring);rw[Q];apply Zt;have h8:√(1-t)<=1:=(by have hv:1-t<=1:=(by linarith[hs,Vf.2.2.1,j.1]);exact (s3 hv).trans (by simp));nlinarith only[hr,h8]
    .
     rw[ic j]
     have hz:∀ a,T.indicator (fun p=>Zb (M/√(p.2-p.1))) (t,a)=0:=fun a =>
      ic (fun h=>j ⟨h.1,h.2.1⟩) _
     simp[hz]
   calc
    (∫⁻ t,∫⁻ a,T.indicator (fun p=>Zb (M/√(p.2-p.1))) (t,a))
    <=∫⁻ t,(Ioo s b).indicator (fun _=>Zb (2*M)) t:=lintegral_mono h9
    _=Zb (2*M)*volume (Ioo s b):=by rw[Zw Q0,setLIntegral_const]
    _<⊤:=ENNReal.mul_lt_top V5 (by simp[Real.volume_Ioo])
  have hf:=Yl (f:=fun t a=>F (t,a)) h4
  have he:(∫ t,∫ a,F (t,a))=∫ t in s..b,∫ a in t..1,(-K1 P t a (i a)*d a)/√(a-t):=by
   rw[i1 n,ia,← Zk Q0];congr 1;ext t;by_cases j:t∈Ioo s b
   .
    rw[id0 j,i1 (l2 j.2.le J),ia,← Zk Q0];congr 1;ext a;by_cases c:a∈Ioo t 1
    . simp[F,T,j.1,j.2,c.1,c.2]
    . simp only[ic c];exact ic (fun h=>c ⟨h.2.2.1,h.2.2.2⟩) _
   . rw[ic j];have hz:∀ a,F (t,a)=0:=fun a=>ic (fun h=>j ⟨h.1,h.2.1⟩) _;simp[hz]
  have h2:∀ a∈Ioo s 1,(∫ t,F (t,a)) =(-d a)*(√(a-min a b)*√(Vq P (min a b) a (i a))-√(a-s)*√(Vq P s a (i a))):=fun a c=>by
   have r:s< min a b:=Y6 c.1 hlt;have z:min a b<=a:=Qa a b
   have hc:(∫ t,F (t,a))=∫ t in s..(min a b),(-K1 P t a (i a)*d a)/√(a-t):=by
    rw[i1 r.le,ia,← Zk Q0];congr 1;ext t;by_cases j:t∈Ioo s (min a b)
    . rw[id0 j];simp[F,T,j.1,l3 j.2 (Qb a b),l3 j.2 z,c.2]
    . rw[ic j];exact ic (fun h=>j ⟨h.1,Y6 h.2.2.1 h.2.1⟩) _
   rw[hc];have N:a∈Ve:=⟨l2 hs c.1.le,Yz c.2⟩;have y:Icc s (min a b)⊆Ve:=fun t j=>⟨l2 hs j.1,l2 j.2 (l2 (Qb a b) J)⟩;have X:l (fun t=>Vq P t a (i a)) (Icc s (min a b)):=(((kC.add ((Cc (Ae P).1) (kI.prodMk kC))).mul (kC.add ((kI.mul kC).add (Co P.cont0)))));have D:l (fun t=>(-d a)*√(a-t)*√(Vq P t a (i a))) (Icc s (min a b)):=(kM ((Co (Q7 Wc).sqrt))).mul X.sqrt
   have L:∀ t∈Ioo s (min a b),DA (fun u=>(-d a)*√(a-u)*√(Vq P u a (i a))) ((-K1 P t a (i a)*d a)/√(a-t)) t:=fun t j=>by
    have B:t< a:=l3 j.2 z;have hm:t∈Ve:=y (e j);have hi:0< Vq P t a (i a):=W (t,a) ⟨hm,N⟩
    have H:∀ᶠ u in 𝓝 t,(-d a)*√(a-u)*√(Vq P u a (i a))=(-d a)*√(Vl P a (i a)^2-Vl P u (i a)^2):=by
     filter_upwards [Qy B] with u hu
     rw[mul_assoc,← Zl (Yz (sQ hu)),← D8]
    have G:0< Vl P a (i a)^2-Vl P t (i a)^2:=(by rw[D8];exact Qi (sQ B) hi);have h3:DA (fun u=>Vl P a (i a)^2-Vl P u (i a)^2) (2*Kc P t (i a)) t:=(by have h:=((A8 P t (i a)).pow 2).const_sub (Vl P a (i a)^2);exact (show -((2:ℕ)*Vl P t (i a)^(2-1)*Vm P t (i a))=2*Kc P t (i a) by dsimp[Kc];norm_num;ring)▸h);have hd:=(h3.sqrt G.ne').const_mul (-d a);have Q:(-d a)*(2*Kc P t (i a)/(2*√(Vl P a (i a)^2-Vl P t (i a)^2))) =(-K1 P t a (i a)*d a)/√(a-t):=(by rw[D8,Zl (Yz (sQ B))];dsimp[K1];field_simp[Z0 (sP (sQ B)),Z0 (sP hi)]);exact (Q▸hd).congr_of_eventuallyEq H
   have U:IntervalIntegrable (fun t=>(-K1 P t a (i a)*d a)/√(a-t)) volume s (min a b):=(by have h1:IntervalIntegrable (fun t=>1/√(a-t)) volume s (min a b):=(Ab c.1.le).mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Zf ⟨r.le,z⟩)));have hw:=(j0 r.le).mp h1;rw[j0 r.le];have hq:=h6.comp (kI.prodMk kC) fun t j=>⟨y j,N⟩;refine (hw.const_mul M).mono' ((((hq.mono e).aestronglyMeasurable Q0).mul hw.aestronglyMeasurable).congr (Jt fun t=>by change (-K1 P t a (i a)*d a)*(1/√(a-t))=_;ring)) ?_;change ∀ᵐ t ∂volume.restrict (Ioo s (min a b)),‖(-K1 P t a (i a)*d a)/√(a-t)‖<=M*(1/√(a-t));rw[ib Q0];exact Jt fun t j=>by rw[Qr,Qt (s1 _),Y4];exact d1 (hM (t,a) ⟨y (e j),N⟩) (s1 _));have hg:=Za r.le D L U;rw[hg];ring
  rw[← he,hf]
  have ha:(∫ a,∫ t,F (t,a))=∫ a in s..1,(-d a)*(√(a-min a b)*√(Vq P (min a b) a (i a))-√(a-s)*√(Vq P s a (i a))):=by
   rw[i1 (l2 n J),ia,← Zk Q0];congr 1;ext a;by_cases c:a∈Ioo s 1
   . rw[id0 c,h2 a c]
   . rw[ic c];have hz:∀ t,F (t,a)=0:=fun t=>ic (fun h=>c ⟨l1 h.1 h.2.2.1,h.2.2.2⟩) _;simp[hz]
  rw[ha];have Y:l (fun a=>(-d a)*√(a-min a b)*√(Vq P (min a b) a (i a))) (Icc s 1):=(by have k:Icc s 1⊆Ve:=fun a c=>⟨l2 hs c.1,c.2⟩;have R:l (fun a=>min a b) (Icc s 1):=(Co (Wc.min cK));have hn:∀ a∈Icc s 1,min a b∈Ve:=fun a c=>⟨l2 hs (Y7 c.1 n),l2 (Qb a b) J⟩;have cH:l (fun a=>Km P (min a b) a) (Icc s 1):=(Cc (Ae P).1) (R.prodMk kI);have cQ:l (fun a=>Vq P (min a b) a (i a)) (Icc s 1):=((m.mono k).add cH).mul ((((kI.mul (m.mono k)).add (Co P.cont0)).add ((R.mul (m.mono k)).add ((Cc P.cont0) R))));exact (((A.mono k).neg).mul ((Co (Wc.sub (Wc.min cK)).sqrt))).mul cQ.sqrt);have hj:l (fun a=>(-d a)*√(a-s)*√(Vq P s a (i a))) (Icc s 1):=(by have k:Icc s 1⊆Ve:=fun a c=>⟨l2 hs c.1,c.2⟩;have cH:l (fun a=>Km P s a) (Icc s 1):=(Cc (Ae P).1) (kP kI);have cQ:l (fun a=>Vq P s a (i a)) (Icc s 1):=((m.mono k).add cH).mul ((((kI.mul (m.mono k)).add (Co P.cont0)).add ((kM (m.mono k)).add kC)));exact (((A.mono k).neg).mul ((Co (Wc.sub cK).sqrt))).mul cQ.sqrt);have E:(fun a=>(-d a)*(√(a-min a b)*√(Vq P (min a b) a (i a))-√(a-s)*√(Vq P s a (i a)))) =fun a=>(-d a)*√(a-min a b)*√(Vq P (min a b) a (i a))-(-d a)*√(a-s)*√(Vq P s a (i a)):=(by ext a;ring);rw[E,i5 ((Ii Y) (l2 n J)) ((Ii hj) (l2 n J))];congr 1;have hl:=i7 ((Y.mono fun a c=>⟨c.1,l2 c.2 J⟩).intervalIntegrable_of_Icc (μ:=volume) n) ((Y.mono fun a c=>⟨l2 n c.1,c.2⟩).intervalIntegrable_of_Icc (μ:=volume) J);have hy:∫ a in s..b,(-d a)*√(a-min a b)*√(Vq P (min a b) a (i a))=0:=(by rw[i2 (g:=fun _=>(0:O)) fun a c=>by rw[u0 n] at c;rw[min_eq_left c.2,Jd,sqrt_zero,J9,zero_mul],i9]);have hx:∫ a in b..1,(-d a)*√(a-min a b)*√(Vq P (min a b) a (i a)) =∫ a in b..1,(-d a)*√(a-b)*√(Vq P b a (i a)):=i2 fun a c=>(by rw[u0 J] at c;rw[min_eq_right c.1]);linarith
lemma Dq (s:O) : xo s^2*(1+s^2)=1 /\Vr s*(1+s^2)+s*xo s=0 /\(Vr s^2+xo s*Am s)*(1+s^2)+4*s*xo s*Vr s+xo s^2=0:=by
 have a:0<1+s^2:=(by positivity);have c:√(1+s^2)^2=1+s^2:=s2 a.le;have d:√(1+s^2)≠0:=Z0 (sP a);have b:1+s^2≠0:=a.ne';refine⟨?_,?_,?_⟩
 . dsimp[xo];rw[Ji,Jh,c];field_simp[b]
 . dsimp[xo,Vr];field_simp[d,b];ring
 . dsimp[xo,Vr,Am];field_simp[d,b];rw[c];ring
def Kk (P:Vi V) (y:O->O) (a:O):O:=a+P.h0 a/y a
def Bf (P:Vi V) (y b:O->O) (a:O):O:=1+(P.h1 a*y a-P.h0 a*b a)/y a^2
def F8 (P:Vi V) (y c b:O->O) (a:O):O:=((P.h2 a*y a-P.h0 a*b a)*y a-2*(P.h1 a*y a-P.h0 a*c a)*c a)/y a^3
def Ao (P:Vi V) (y:O->O) (a:O):O:=arctan (Kk P y a)
def A1 (P:Vi V) (y b:O->O) (a:O):O:=Bf P y b a/(1+Kk P y a^2)
def Dh (P:Vi V) (y c b:O->O) (a:O):O:=(F8 P y c b a*(1+Kk P y a^2)-2*Kk P y a*Bf P y c a^2)/(1+Kk P y a^2)^2
def Kt (P:Vi V) (y:O->O) (a:O):O:=y a^2*(1+a^2)+2*a*y a*P.h0 a+P.h0 a^2
def A3 (P:Vi V) (y b:O->O) (a:O):O:=2*y a*(b a*(1+a^2)+a*y a)+2*(y a*P.h0 a+a*b a*P.h0 a+a*y a*P.h1 a)+2*P.h0 a*P.h1 a
def Bm (P:Vi V) (y c b:O->O) (a:O):O:=2*((c a^2+y a*b a)*(1+a^2)+4*a*y a*c a+y a^2) + 2*(2*c a*P.h0 a+2*y a*P.h1 a+a*b a*P.h0 a+2*a*c a*P.h1 a+a*y a*P.h2 a) + 2*(P.h1 a^2+P.h0 a*P.h2 a)
def Vv (P:Vi V) (y:O->O) (a:O):O:=Yo (Ao P y) Ve a
def Kq (P:Vi V) (y:O->O) (a:O):O:=if a<=π/4 then √(Kt P y (Vv P y a)) else 1
def A7 (P:Vi V) (y b:O->O) (a:O):O:=if a<=π/4 then A3 P y b (Vv P y a)/(2*√(Kt P y (Vv P y a))*A1 P y b (Vv P y a)) else 0
def Kl (P:Vi V) (y b d:O->O) (h:O):O:=if h<=π/4 then
  let a:=Vv P y h;let q:=Kt P y a;let i:=A3 P y b a;let g:=Bm P y b d a;let f:=i/(2*√q);let c:=(2*g*q-i^2)/(4*q*√q);(c*A1 P y b a-f*Dh P y b d a)/A1 P y b a^3
 else 0
set_option maxHeartbeats 600000 in
lemma F4 {P:Vi V} {y c i:O->O} {M:O} (n:0<=M) (hM:M<=1/1000) (hP:P.Bounded M) (hy:∀ s∈Ve,DW y (c s) Ve s) (jl:∀ s∈Ve,DW c (i s) Ve s) (hh:l i Ve) (j3:∀ s∈Ve,|y s-xo s|<=M/\|c s-Vr s|<=M/\|i s-Am s|<=M) (hl:∀ s∈Ve,1-V<=s->y s=xo s/\c s=Vr s) : (∀ f∈Icc Vx (π/2),DW (Kq P y) (A7 P y c f) (Icc Vx (π/2)) f) /\(∀ f∈Icc Vx (π/2),DW (A7 P y c) (Kl P y c i f) (Icc Vx (π/2)) f) /\l (Kl P y c i) (Icc Vx (π/2)) /\(∀ f∈Icc D3 (π/2),Kq P y f=1/\A7 P y c f=0/\Kl P y c i f=0) /\(∀ f∈Icc Vx (π/2),|Kq P y f-1|<=500*M/\|A7 P y c f|<=2000*M/\|Kl P y c i f|<=2*10^5*M) /\(∀ f∈Icc Vx (π/4),Vv P y f∈Ve/\Ao P y (Vv P y f)=f /\Kq P y f*cos f=y (Vv P y f)/\Kq P y f*sin f=Vl P (Vv P y f) (y (Vv P y f))) /\(∀ s∈Icc Vo (1-2*V),Vv P y (arctan s)=s/\Kq P y (arctan s)*xo s=y s) /\(∀ a∈Ve,DW (Ao P y) (A1 P y c a) Ve a/\1/4<=A1 P y c a/\1/2<=Kt P y a):=by
 have z:l y Ve:=fun s r=>(hy s r).continuousWithinAt;have H:l c Ve:=fun s r=>(jl s r).continuousWithinAt;have hx:∀ a∈Ve,|Am a|<=1:=fun a g=>(by have r:=Vd g;have ql:0<1+a^2:=(by positivity);have W:0<(1+a^2)^2*√(1+a^2):=(by positivity);have qg:1<=√(1+a^2):=(by have ji:(1:O)^2<=√(1+a^2)^2:=(by rw[s2 ql.le];nlinarith only[q0 a]);nlinarith only[ji,s1 (1+a^2)]);dsimp[Am];rw[Qn,Q5 W];exact (J2 W).mpr (by rw[Qp];constructor <;> nlinarith only[r.1,r.2,qg,q0 a]));have A:∀ a∈Ve,3/5<=y a/\y a<=1/\|c a|<=1/\|i a|<=2:=fun a g=>(by have hb:=Ks (Vd g).1 (Vd g).2;have hc:=j3 a g;have h0:=sA hc.1;have h1:=sA hc.2.1;have h2:=sA hc.2.2;have qs:=sA (hx a g);exact⟨by linarith only[hb.1,h0.1,hM],by linarith only[hb.2.1,h0.2,hM],sB ⟨by linarith only[hb.2.2.1,h1.1,hM],by linarith only[hb.2.2.2,h1.2,hM]⟩,sB ⟨by linarith only[qs.1,h2.1,hM],by linarith only[qs.2,h2.2,hM]⟩⟩);have j5:∀ a∈Ve,1-V<=a->i a=Am a:=fun a g ht=>(by have hr:Icc (1-V) 1⊆Ve:=fun t jg=>⟨by dsimp[Vo];linarith[Vf.1,jg.1],jg.2⟩;have v1:=(uniqueDiffOn_Icc (by linarith[Vf.1]:(1-V:O)<1)) a ⟨ht,g.2⟩;have h1:=((jl a g).mono hr).congr (fun t jg=>(hl t (hr jg) jg.1).2.symm) (hl a g ht).2.symm;exact UniqueDiffWithinAt.eq_deriv (Icc (1-V) 1) v1 h1 (Dw (Ku a)));have jx:∀ a∈Ve,|Kk P y a-a|<=2*M/\|Bf P y c a-1|<=6*M/\|F8 P y c i a|<=40*M:=fun a g=>by have b:=A a g;have Y:=hP a;have v:0< y a:=(by linarith[b.1]);have h1:|P.h0 a/y a|<=2*M:=(by rw[Qn,Q5 v,J3 v];nlinarith only[Y.1,b.1,n]);have h2:|(P.h1 a*y a-P.h0 a*c a)/y a^2|<=6*M:=(by rw[Qn,Q5 (Jk v),J3 (Jk v)];have hn:|P.h1 a*y a-P.h0 a*c a|<=2*M:=(Qm _ _).trans (by rw[a3,a3,Q5 v];nlinarith only[Y.1,Y.2.1,b.2.1,b.2.2.1,o (P.h0 a),o (P.h1 a),o (c a),n]);have jw:(3/5:O)^2<=y a^2:=Ql (by norm_num) b.1 2;nlinarith only[hn,jw,n]);have h3:|F8 P y c i a|<=40*M:=(by dsimp[F8];rw[Qn,Q5 (Qk v 3),J3 (Qk v 3)];have ha:|(P.h2 a*y a-P.h0 a*i a)*y a|<=3*M:=(by rw[a3,Q5 v];have h':|P.h2 a*y a-P.h0 a*i a|<=3*M:=(Qm _ _).trans (by rw[a3,a3,Q5 v];nlinarith only[Y.1,Y.2.2.1,b.2.1,b.2.2.2,o (P.h0 a),o (P.h2 a),o (i a),n]);nlinarith only[h',b.2.1,v,n]);have hb:|2*(P.h1 a*y a-P.h0 a*c a)*c a|<=4*M:=(by rw[show 2*(P.h1 a*y a-P.h0 a*c a)*c a=2*((P.h1 a*y a-P.h0 a*c a)*c a) by ring,a3,Yc,a3];have h':|P.h1 a*y a-P.h0 a*c a|<=2*M:=(Qm _ _).trans (by rw[a3,a3,Q5 v];nlinarith only[Y.1,Y.2.1,b.2.1,b.2.2.1,o (P.h0 a),o (P.h1 a),o (c a),n]);nlinarith only[h',b.2.2.1,o (c a),n]);have hn:|(P.h2 a*y a-P.h0 a*i a)*y a-2*(P.h1 a*y a-P.h0 a*c a)*c a|<=7*M:=(Qm _ _).trans (by linarith only[ha,hb]);have v0:(3/5:O)^3<=y a^3:=Ql (by norm_num) b.1 3;nlinarith only[hn,v0,n]);exact⟨by dsimp[Kk];simpa using h1,by dsimp[Bf];simpa using h2,h3⟩
 have w:∀ a∈Ve,1/4<=A1 P y c a/\A1 P y c a<=2/\|Dh P y c i a|<=20:=fun a g=>by
  have hu:=jx a g;have r:=Vd g;have ho:|Kk P y a|<=11/10:=(by have:=sA hu.1;rw[Qp];constructor <;> linarith only[r.1,r.2,this.1,this.2,hM]);have Q:9/10<=Bf P y c a/\Bf P y c a<=3/2:=(by have:=sA hu.2.1;constructor <;> linarith only[this.1,this.2,hM]);have B:1<=1+Kk P y a^2/\1+Kk P y a^2<=3:=⟨by nlinarith[q0 (Kk P y a)],by have:=sA ho;nlinarith only[this.1,this.2]⟩;refine⟨?_,?_,?_⟩
  . dsimp[A1];rw[Yh (by linarith[B.1])];nlinarith only[Q.1,B.2]
  . dsimp[A1];rw[J3 (by linarith[B.1])];nlinarith only[Q.2,B.1]
  . dsimp[Dh];rw[Qn,Q5 (by positivity:0<(1+Kk P y a^2)^2),J3 (by positivity)];have h1:|F8 P y c i a*(1+Kk P y a^2)|<=1:=(by rw[a3,Q5 (show 0<1+Kk P y a^2 by linarith[B.1])];nlinarith only[hu.2.2,B.1,B.2,hM,n]);have h2:|2*Kk P y a*Bf P y c a^2|<=10:=(by have js:Bf P y c a^2<=9/4:=(by nlinarith only[Q.1,Q.2]);rw[a3,a3,Yc,Qq,Q5 (show 0< Bf P y c a by linarith[Q.1])];nlinarith only[ho,js,o (Kk P y a)]);have jk:=(Qm _ _).trans (Q8 h1 h2);nlinarith only[jk,B.1]
 have jj:∀ a∈Ve,|Kt P y a-1|<=20*M/\|A3 P y c a|<=40*M/\|Bm P y c i a|<=80*M:=fun a g=>by
  have b:=A a g;have hc:=j3 a g;have Y:=hP a;have r:=Vd g;have jq:=Ks r.1 r.2;have hm:=Dq a;have qa:1+a^2<=2:=(by nlinarith only[r.1,r.2]);have R:|a|<=1:=(by rw[Q5 (by linarith[r.1])];exact r.2);have h5:|y a|<=1:=(by rw[Q5 (by linarith[b.1])];exact b.2.1);have jc:|xo a|<=1:=(by rw[Q5 (by linarith[jq.1])];linarith[jq.2.1]);have hw:|Vr a|<=1:=sB ⟨by linarith[jq.2.2.1],by linarith[jq.2.2.2]⟩;refine⟨?_,?_,?_⟩
  .
   rw[show Kt P y a-1=(y a^2-xo a^2)*(1+a^2)+(2*a*y a*P.h0 a+P.h0 a^2) by dsimp[Kt];linear_combination hm.1];have h1:|(y a^2-xo a^2)*(1+a^2)|<=4*M:=by rw[a3,Q5 (by positivity:0<1+a^2),show y a^2-xo a^2=(y a+xo a)*(y a-xo a) by ring,a3];have qf:|y a+xo a|<=2:=(a4 _ _).trans (by linarith only[h5,jc]);have qm:|y a+xo a| *|y a-xo a|<=2*M:=(by nlinarith only[qf,hc.1,o (y a-xo a)]);nlinarith only[qm,qa,n,q0 a]
   have h2:|2*a*y a*P.h0 a+P.h0 a^2|<=3*M:=(a4 _ _).trans (by
    rw[a3,a3,a3,Yc,Qq];have jh:|a| *|y a|<=1:=(by nlinarith only[R,h5,o a,o (y a)]);nlinarith only[jh,Y.1,hM,n,o (P.h0 a)])
   exact (a4 _ _).trans (by linarith only[h1,h2,n])
  .
   rw[show A3 P y c a=2*y a*((c a-Vr a)*(1+a^2)+a*(y a-xo a)) + 2*(y a*P.h0 a+a*c a*P.h0 a+a*y a*P.h1 a)+2*P.h0 a*P.h1 a by
    dsimp[A3];linear_combination 2*y a*hm.2.1]
   have h1:|2*y a*((c a-Vr a)*(1+a^2)+a*(y a-xo a))|<=6*M:=by
    rw[a3,a3,Yc]
    have h':|(c a-Vr a)*(1+a^2)+a*(y a-xo a)|<=3*M:=(a4 _ _).trans (by
     rw[a3,a3,Q5 (by positivity:0<1+a^2)];nlinarith only[hc.1,hc.2.1,qa,R,o a,o (y a-xo a),n,q0 a])
    nlinarith only[h',h5,o (y a),n]
   have h2:|2*(y a*P.h0 a+a*c a*P.h0 a+a*y a*P.h1 a)|<=6*M:=(by rw[a3,Yc];have ha:|y a*P.h0 a|<=M:=(by rw[a3];nlinarith only[h5,Y.1,o (y a),o (P.h0 a)]);have hb:|a*c a*P.h0 a|<=M:=(by rw[a3,a3];have jy:|a| *|c a|<=1:=(by nlinarith only[R,b.2.2.1,o a,o (c a)]);nlinarith only[jy,Y.1,o (P.h0 a)]);have q7:|a*y a*P.h1 a|<=M:=(by rw[a3,a3];have jh:|a| *|y a|<=1:=(by nlinarith only[R,h5,o a,o (y a)]);nlinarith only[jh,Y.2.1,o (P.h1 a)]);have h':=(a4 _ _).trans (Q8 ((a4 _ _).trans (Q8 ha hb)) q7);linarith only[h']);have h3:|2*P.h0 a*P.h1 a|<=2*M:=(by rw[a3,a3,Yc];nlinarith only[Y.1,Y.2.1,hM,n,o (P.h0 a),o (P.h1 a)]);exact (a4 _ _).trans (Q8 ((a4 _ _).trans (Q8 h1 h2)) h3) |>.trans (by linarith only[n])
  .
   rw[show Bm P y c i a =2*(((c a*c a-Vr a*Vr a)+(y a*i a-xo a*Am a))*(1+a^2) + 4*a*(y a*c a-xo a*Vr a)+(y a*y a-xo a*xo a)) + 2*(2*c a*P.h0 a+2*y a*P.h1 a+a*i a*P.h0 a+2*a*c a*P.h1 a+a*y a*P.h2 a) + 2*(P.h1 a^2+P.h0 a*P.h2 a) by dsimp[Bm];linear_combination 2*hm.2.2];have q6:=Vh (c a) (Vr a) (c a) (Vr a) b.2.2.1 hw;have v9:=Vh (y a) (xo a) (i a) (Am a) h5 (hx a g);have v8:=Vh (y a) (xo a) (c a) (Vr a) h5 hw;have v7:=Vh (y a) (xo a) (y a) (xo a) h5 jc;have h1:|2*(((c a*c a-Vr a*Vr a)+(y a*i a-xo a*Am a))*(1+a^2) + 4*a*(y a*c a-xo a*Vr a)+(y a*y a-xo a*xo a))|<=40*M:=(by rw[a3,Yc];have ha:|((c a*c a-Vr a*Vr a)+(y a*i a-xo a*Am a))*(1+a^2)|<=8*M:=(by rw[a3,Q5 (by positivity:0<1+a^2)];have h':|(c a*c a-Vr a*Vr a)+(y a*i a-xo a*Am a)|<=4*M:=(a4 _ _).trans (by linarith only[q6,v9,hc.1,hc.2.1,hc.2.2]);nlinarith only[h',qa,n,q0 a]);have hb:|4*a*(y a*c a-xo a*Vr a)|<=8*M:=(by rw[a3,a3,Q5 (by norm_num:(0:O)<4)];have h':|y a*c a-xo a*Vr a|<=2*M:=(by linarith only[v8,hc.1,hc.2.1]);nlinarith only[h',R,o a,n]);have h':=(a4 _ _).trans (Q8 ((a4 _ _).trans (Q8 ha hb)) (by linarith only[v7,hc.1]:|y a*y a-xo a*xo a|<=2*M));linarith only[h',n]);have h2:|2*(2*c a*P.h0 a+2*y a*P.h1 a+a*i a*P.h0 a+2*a*c a*P.h1 a+a*y a*P.h2 a)|<=20*M:=by rw[a3,Yc];have ha:|2*c a*P.h0 a|<=2*M:=(by rw[a3,a3,Yc];nlinarith only[b.2.2.1,Y.1,o (c a),o (P.h0 a)]);have hb:|2*y a*P.h1 a|<=2*M:=(by rw[a3,a3,Yc];nlinarith only[h5,Y.2.1,o (y a),o (P.h1 a)]);have q7:|a*i a*P.h0 a|<=2*M:=(by rw[a3,a3];have qi:|a| *|i a|<=2:=(by nlinarith only[R,b.2.2.2,o a,o (i a)]);nlinarith only[qi,Y.1,o (P.h0 a)]);have va:|2*a*c a*P.h1 a|<=2*M:=(by rw[a3,a3,a3,Yc];have jy:|a| *|c a|<=1:=(by nlinarith only[R,b.2.2.1,o a,o (c a)]);nlinarith only[jy,Y.2.1,o (P.h1 a)]);have v6:|a*y a*P.h2 a|<=M:=(by rw[a3,a3];have jh:|a| *|y a|<=1:=(by nlinarith only[R,h5,o a,o (y a)]);nlinarith only[jh,Y.2.2.1,o (P.h2 a)]);have h':=(a4 _ _).trans (Q8 ((a4 _ _).trans (Q8 ((a4 _ _).trans (Q8 ((a4 _ _).trans (Q8 ha hb)) q7)) va)) v6);linarith only[h',n]
   have h3:|2*(P.h1 a^2+P.h0 a*P.h2 a)|<=4*M:=by
    rw[a3,Yc]
    have h':|P.h1 a^2+P.h0 a*P.h2 a|<=2*M:=(a4 (P.h1 a^2) (P.h0 a*P.h2 a)).trans (by
     rw[Qq,a3];nlinarith only[Y.1,Y.2.1,Y.2.2.1,hM,n,o (P.h0 a),o (P.h1 a),o (P.h2 a)])
    linarith only[h']
   exact (a4 _ _).trans (Q8 ((a4 _ _).trans (Q8 h1 h2)) h3) |>.trans (by linarith only[n])
 have u:∀ a∈Ve,DW (Ao P y) (A1 P y c a) Ve a /\DW (A1 P y c) (Dh P y c i a) Ve a:=fun a g=>by
  have v:y a≠0:=(by linarith[(A a g).1]);have qe:DW (Kk P y) (Bf P y c a) Ve a:=(by have h:=(Ye a Ve).add ((Dw (P.der0 a)).div (hy a g) v);exact h);have v2:DW (Bf P y c) (F8 P y c i a) Ve a:=(by have jk:DW (fun t=>P.h1 t*y t-P.h0 t*c t) (P.h2 a*y a-P.h0 a*i a) Ve a:=(by have h:=((Dw (P.der1 a)).mul (hy a g)).sub ((Dw (P.der0 a)).mul (jl a g));exact (show P.h2 a*y a+P.h1 a*c a-(P.h1 a*c a+P.h0 a*i a)=P.h2 a*y a-P.h0 a*i a by ring)▸h);have qq:DW (fun t=>y t^2) (2*y a*c a) Ve a:=(by have h:=(hy a g).pow 2;exact (show (2:ℕ)*y a^(2-1)*c a=2*y a*c a by norm_num)▸h);have hq:=(jk.div qq (J1 2 v)).const_add 1;have jd:((P.h2 a*y a-P.h0 a*i a)*y a^2-(P.h1 a*y a-P.h0 a*c a)*(2*y a*c a))/(y a^2)^2 =F8 P y c i a:=(by dsimp[F8];field_simp[v]);exact jd▸hq);have vc:1+Kk P y a^2≠0:=by positivity
  constructor
  . have h:=(hasDerivAt_arctan (Kk P y a)).comp_hasDerivWithinAt a qe;exact (show 1/(1+Kk P y a^2)*Bf P y c a=A1 P y c a by dsimp[A1];ring)▸h
  . have q6:DW (fun t=>1+Kk P y t^2) (2*Kk P y a*Bf P y c a) Ve a:=(by have h:=(qe.pow 2).const_add 1;exact (show (2:ℕ)*Kk P y a^(2-1)*Bf P y c a=2*Kk P y a*Bf P y c a by norm_num)▸h);exact (show (F8 P y c i a*(1+Kk P y a^2)-Bf P y c a*(2*Kk P y a*Bf P y c a))/(1+Kk P y a^2)^2 =Dh P y c i a by dsimp[Dh];ring)▸(v2.div q6 vc)
 have T:∀ a∈Ve,DW (Kt P y) (A3 P y c a) Ve a /\DW (A3 P y c) (Bm P y c i a) Ve a:=fun a g=>by
  have qj:DW (fun t=>1+t^2) (2*a) Ve a:=(by have h:=((Ye a Ve).pow 2).const_add 1;exact (show (2:ℕ)*a^(2-1)*1=2*a by norm_num)▸h);have jw:DW (fun t=>y t^2) (2*y a*c a) Ve a:=by have h:=(hy a g).pow 2;exact (show (2:ℕ)*y a^(2-1)*c a=2*y a*c a by norm_num)▸h
  constructor
  . have h1:=jw.mul qj;have h2:=((((Ye a Ve).const_mul 2).mul (hy a g)).mul ((P.der0 a).hasDerivWithinAt (s:=Ve)));have h3:=((P.der0 a).hasDerivWithinAt (s:=Ve)).pow 2;have h:=(h1.add h2).add h3;exact (show (2*y a*c a*(1+a^2)+y a^2*(2*a)) + ((2*1*y a+2*a*c a)*P.h0 a+2*a*y a*P.h1 a)+(2:ℕ)*P.h0 a^(2-1)*P.h1 a =A3 P y c a by dsimp[A3];norm_num;ring)▸h
  . have h1:=((hy a g).const_mul 2).mul ((((jl a g).mul qj).add ((Ye a Ve).mul (hy a g))));have h2:=(((((hy a g).mul ((P.der0 a).hasDerivWithinAt (s:=Ve))).add (((Ye a Ve).mul (jl a g)).mul ((P.der0 a).hasDerivWithinAt (s:=Ve)))).add (((Ye a Ve).mul (hy a g)).mul ((P.der1 a).hasDerivWithinAt (s:=Ve)))).const_mul 2);have h3:DW (fun t=>2*P.h0 t*P.h1 t) (2*P.h1 a*P.h1 a+2*P.h0 a*P.h2 a) Ve a:=(((P.der0 a).hasDerivWithinAt (s:=Ve)).const_mul 2).mul ((P.der1 a).hasDerivWithinAt (s:=Ve));have h:=(h1.add h2).add h3;have h':=h.congr (f₁:=A3 P y c) (fun t _=>by dsimp[A3,Pi.add_apply,Pi.mul_apply,id_eq]) (by dsimp[A3,Pi.add_apply,Pi.mul_apply,id_eq]);exact Eq.ndrec (motive:=fun d=>DW (A3 P y c) d Ve a) h' (by dsimp[Bm,Pi.add_apply,Pi.mul_apply,id_eq];ring)
 have D:StrictMonoOn (Ao P y) Ve:=Wf (c0 _ _) (fun s r=>(u s r).1.continuousWithinAt) fun s r=>(by rw[W6] at r;rw[((u s (e r)).1.hasDerivAt (Q3 r.1 r.2)).deriv];linarith[(w s (e r)).1]);have K:Ao P y Vo=Vx/\Ao P y 1=π/4:=by have vd:=P.supp0 Vo (Zf (by dsimp[Vo];linarith[Vf.1]));have ve:=P.supp0 1 (Zg (by linarith[Vf.1]));exact⟨by dsimp[Ao,Kk,Vx];rw[vd,zero_div,J7],by dsimp[Ao,Kk];rw[ve,zero_div,J7,Y3]⟩
 have U:BijOn (Ao P y) Ve (Icc Vx (π/4)):=by
  refine⟨fun a g=>⟨?_,?_⟩,D.injOn,fun f j=>?_⟩
  . rw[← K.1];exact D.monotoneOn (W4.mpr (Yz Vf.2.2.2)) g g.1
  . rw[← K.2];exact D.monotoneOn g (W5.mpr (Yz Vf.2.2.2)) g.2
  . rw[← K.1,← K.2] at j;exact Wg (Yz Vf.2.2.2) (fun s r=>(u s r).1.continuousWithinAt) j
 have k:∀ f∈Icc Vx (π/4),Vv P y f∈Ve/\Ao P y (Vv P y f)=f:=fun f j=>by have q2:Ve.Nonempty:=⟨1,W5.mpr (Yz Vf.2.2.2)⟩;have h8:f∈Ao P y '' Ve:=U.2.2 j;exact⟨Ym h8,Yn h8⟩
 have h6:∀ a∈Ve,Vv P y (Ao P y a)=a:=fun a g =>
  D.injOn (k _ (U.1 g)).1 g (k _ (U.1 g)).2
 have j6:∀ he∈Icc Vx (π/4),∀ h9∈Icc Vx (π/4),
   |Vv P y he-Vv P y h9|<=4*|he-h9|:=fun he jo h9 jn=>by
  have h1:=k he jo;have h2:=k h9 jn;have qn:=M9 (by norm_num:(0:O)<1/4) h1.1 h2.1 (fun s r=>(u s r).1) (fun s r=>(w s r).1);rw[h1.2,h2.2] at qn;linarith only[qn]
 have h7:l (Vv P y) (Icc Vx (π/4)):=fun jv jp =>
  Ju.mpr fun ε vg=>⟨ε/4,by linarith,fun f j hd=>by rw[dist_eq] at hd ⊢;linarith[j6 f j jv jp]⟩
 have hi:∀ f∈Icc Vx (π/4),DW (Vv P y) (A1 P y c (Vv P y f))⁻¹ (Icc Vx (π/4)) f:=fun f j =>
  Bw (fun s r=>(u s r).1) (fun t ht=>(k t ht).1) (fun t ht=>(k t ht).2)
   h7 j (Z0 (by linarith[(w (Vv P y f) (k f j).1).1]))
 have p:∀ f∈Icc D3 (π/2),Kq P y f=1/\A7 P y c f=0/\Kl P y c i f=0:=fun f j=>by
  by_cases N:f<=π/4
  . have J:tan f∈Ve/\1-V<=tan f:=(by have j9:0< D3:=(by linarith[Kj.2.2.2.2.2.2.1,Kj.2.2.2.2.2.2.2.1,Kj.2.2.2.2.2.2.2.2.1,Kj.2.2.2.2.2.2.2.2.2.1]);have h1:1-V<=tan f:=(by rw[← (K9 (by linarith[Vf.2.1]:(0:O)<=1-V)).2.2.2];change tan D3<=tan f;exact Yy.monotoneOn ⟨by linarith[j9,Z2],by linarith[Kj.2.2.2.2.2.2.2.2.2.2.1,Z2]⟩ ⟨by linarith[j9,j.1,Z2],by linarith[N,Z2]⟩ j.1);have h2:tan f<=1:=(by rw[← Real.tan_pi_div_four];exact Yy.monotoneOn ⟨by linarith[j.1,Z2],by linarith[N,Z2]⟩ ⟨by linarith[Z2],by linarith[Z2]⟩ N);exact⟨⟨by dsimp[Vo];linarith[Vf.1],h2⟩,h1⟩);have ja:Ao P y (tan f)=f:=(by dsimp[Ao,Kk];rw[P.supp0 _ (Zg J.2),zero_div,J7,Real.arctan_tan (by linarith[Kj.2.2.2.2.2.2.1,Kj.2.2.2.2.2.2.2.1,Kj.2.2.2.2.2.2.2.2.1,Kj.2.2.2.2.2.2.2.2.2.1,j.1,Z2]) (by linarith[N,Z2])]);have hf:Vv P y f=tan f:=(by conv_lhs=>rw[← ja];exact h6 (tan f) J.1);have jb:=hl (tan f) J.1 J.2;have qr:=j5 (tan f) J.1 J.2;have q8:=P.supp0 _ (Zg J.2);have qu:=P.supp1 _ (Zg J.2);have vb:=P.supp2 _ (Zg J.2);have hm:=Dq (tan f);have v3:Kt P y (Vv P y f)=1:=(by rw[hf];dsimp[Kt];rw[jb.1,q8];linarith[hm.1]);have qp:A3 P y c (Vv P y f)=0:=(by rw[hf];dsimp[A3];rw[jb.1,jb.2,q8,qu];linear_combination 2*xo (tan f)*hm.2.1);have q4:Bm P y c i (Vv P y f)=0:=(by rw[hf];dsimp[Bm];rw[jb.1,jb.2,qr,q8,qu,vb];linear_combination 2*hm.2.2);simp[Kq,A7,Kl,N,v3,qp,q4]
  . simp[Kq,A7,Kl,N]
 have x:∀ a∈Ve,1/2<=Kt P y a:=fun a g=>by have:=sA (jj a g).1;linarith only[this.1,hM]
 have X:(∀ f∈Icc Vx (π/4),DW (fun t=>√(Kt P y (Vv P y t))) (A3 P y c (Vv P y f)/(2*√(Kt P y (Vv P y f))*A1 P y c (Vv P y f))) (Icc Vx (π/4)) f) /\(∀ f∈Icc Vx (π/4),DW (fun t=>A3 P y c (Vv P y t)/(2*√(Kt P y (Vv P y t))*A1 P y c (Vv P y t))) (Kl P y c i f) (Icc Vx (π/4)) f) /\l (fun f=>Kl P y c i f) (Icc Vx (π/4)):=by
  have j8:∀ a∈Ve,DW (fun t=>√(Kt P y t)) (A3 P y c a/(2*√(Kt P y a))) Ve a:=fun a g =>
   (T a g).1.sqrt (by linarith[x a g])
  have jr:∀ a∈Ve,DW (fun t=>A3 P y c t/(2*√(Kt P y t))) ((2*Bm P y c i a*Kt P y a-A3 P y c a^2)/(4*Kt P y a*√(Kt P y a))) Ve a:=fun a g=>(by have Z:0< Kt P y a:=(by linarith[x a g]);have ji:√(Kt P y a)^2=Kt P y a:=s2 Z.le;have q2:√(Kt P y a)≠0:=Z0 (sP Z);have hd:=(T a g).2.div ((j8 a g).const_mul 2) (J0 (by norm_num) q2);have jd:(Bm P y c i a*(2*√(Kt P y a))-A3 P y c a*(2*(A3 P y c a/(2*√(Kt P y a)))))/(2*√(Kt P y a))^2 =(2*Bm P y c i a*Kt P y a-A3 P y c a^2)/(4*Kt P y a*√(Kt P y a)):=(by field_simp[q2,Z.ne'];rw[ji];ring);exact jd▸hd);have E:MapsTo (Vv P y) (Icc Vx (π/4)) Ve:=fun f j=>(k f j).1;refine⟨fun f j=>?_,fun f j=>?_,?_⟩
  . have h:=(j8 (Vv P y f) (E j)).comp f (hi f j) E;exact (show A3 P y c (Vv P y f)/(2*√(Kt P y (Vv P y f)))*(A1 P y c (Vv P y f))⁻¹ =A3 P y c (Vv P y f)/(2*√(Kt P y (Vv P y f))*A1 P y c (Vv P y f)) by ring)▸h
  . have h1:=(jr (Vv P y f) (E j)).div (u (Vv P y f) (E j)).2 (by linarith[(w _ (E j)).1]);refine Eq.ndrec (motive:=fun d=>DW (fun t=>A3 P y c (Vv P y t)/(2*√(Kt P y (Vv P y t))*A1 P y c (Vv P y t))) d (Icc Vx (π/4)) f) ((h1.comp f (hi f j) E).congr (fun t _=>by dsimp[Function.comp_apply,Pi.div_apply];ring) (by dsimp[Function.comp_apply,Pi.div_apply];ring)) (by dsimp[Kl];rw[if_pos j.2];ring)
  . have cq:l (Kt P y) Ve:=fun s r=>(T s r).1.continuousWithinAt;have qw:l (A3 P y c) Ve:=fun s r=>(T s r).2.continuousWithinAt;have qy:l (Bm P y c i) Ve:=(by unfold Bm;exact (kM ((((H.pow 2).add (z.mul hh)).mul (kC.add (kI.pow 2))).add (((kM kI).mul z).mul H) |>.add (z.pow 2))).add (kM (((((kM H).mul (Co P.cont0)).add ((kM z).mul (Co P.cont1))).add ((kI.mul hh).mul (Co P.cont0))).add (((kM kI).mul H).mul (Co P.cont1)) |>.add ((kI.mul z).mul (Co P.cont2)))) |>.add (kM (((Co P.cont1).pow 2).add ((Co P.cont0).mul (Co P.cont2)))));have ju:l (A1 P y c) Ve:=fun s r=>(u s r).2.continuousWithinAt;have qc:l (Dh P y c i) Ve:=(by have cu:l (Kk P y) Ve:=kI.add ((Co P.cont0).div z fun s r=>by linarith[(A s r).1]);have vf:l (Bf P y c) Ve:=kC.add ((((Co P.cont1).mul z).sub ((Co P.cont0).mul H)).div (z.pow 2) fun s r=>J1 2 (by linarith[(A s r).1]));have qx:l (F8 P y c i) Ve:=(((((Co P.cont2).mul z).sub ((Co P.cont0).mul hh)).mul z).sub (((kM (((Co P.cont1).mul z).sub ((Co P.cont0).mul H))).mul H))).div (z.pow 3) fun s r=>J1 3 (by linarith[(A s r).1]);exact ((qx.mul (kC.add (cu.pow 2))).sub (((kM cu).mul (vf.pow 2)))).div ((kC.add (cu.pow 2)).pow 2) fun s _=>J1 2 (by positivity));have qz:l (fun a=>(((2*Bm P y c i a*Kt P y a-A3 P y c a^2)/(4*Kt P y a*√(Kt P y a)))*A1 P y c a - (A3 P y c a/(2*√(Kt P y a)))*Dh P y c i a)/A1 P y c a^3) Ve:=((((((kM qy).mul cq).sub (qw.pow 2)).div ((kM cq).mul cq.sqrt) fun s r=>J0 (Z0 (show 0<4*Kt P y s by linarith[x s r])) (Z0 (sP (by linarith[x s r])))).mul ju).sub ((qw.div (kM cq.sqrt) fun s r=>J0 (by norm_num) (Z0 (sP (by linarith[x s r])))).mul qc)).div (ju.pow 3) fun s r=>J1 3 (Z0 (by linarith[(w s r).1]));exact (qz.comp h7 E).congr fun f j=>by dsimp[Kl];rw[if_pos j.2]
 have L:∀ {F F' G:O->O},(∀ f∈Icc Vx (π/4),DW G (F' f) (Icc Vx (π/4)) f) ->(∀ f∈Icc Vx (π/4),F f=G f) ->(∀ f∈Icc D3 (π/2),F f=F (π/2)/\F' f=0) ->∀ f∈Icc Vx (π/2),DW F (F' f) (Icc Vx (π/2)) f:=by
  intro F F' G hG qv q9 f j
  by_cases hlt:f<π/4
  . have h8:Icc Vx (π/4)∈𝓝[Icc Vx (π/2)] f:=(by have hr:Icc Vx (π/2)∩Iio (π/4)⊆Icc Vx (π/4):=fun t ht=>⟨ht.1.1,Yz ht.2⟩;exact Qv (Qw n1 (n0 (Qy hlt))) hr);exact ((hG f ⟨j.1,Yz hlt⟩).congr_of_eventuallyEq (Qx n1 fun t ht=>qv t ht) (qv f ⟨j.1,Yz hlt⟩)).mono_of_mem_nhdsWithin h8
  . push Not at hlt;have j4:D3< f:=l3 Kj.2.2.2.2.2.2.2.2.2.2.1 hlt;rw[(q9 f ⟨j4.le,j.2⟩).2];refine (Yj f (Icc Vx (π/2)) (F (π/2))).congr_of_eventuallyEq ?_ (q9 f ⟨j4.le,j.2⟩).1;filter_upwards [n0 (Qz j4),n1] with t jf je;exact (q9 t ⟨Yz (Yb.mp jf),je.2⟩).1
 refine⟨L (G:=fun t=>√(Kt P y (Vv P y t))) (fun f j=>(by dsimp[A7];rw[if_pos j.2]:A3 P y c (Vv P y f)/(2*√(Kt P y (Vv P y f))*A1 P y c (Vv P y f))=A7 P y c f)▸X.1 f j) (fun f j=>by dsimp[Kq];rw[if_pos j.2]) (fun f j=>⟨by rw[(p f j).1,(p _ (W5.mpr (by linarith[Kj.2.2.2.2.2.2.2.2.2.2.1,Kj.2.2.2.2.2.2.2.2.2.2.2]))).1],(p f j).2.1⟩),L (G:=fun t=>A3 P y c (Vv P y t)/(2*√(Kt P y (Vv P y t))*A1 P y c (Vv P y t))) X.2.1 (fun f j=>by dsimp[A7];rw[if_pos j.2]) (fun f j=>⟨by rw[(p f j).2.1,(p _ (W5.mpr (by linarith[Kj.2.2.2.2.2.2.2.2.2.2.1,Kj.2.2.2.2.2.2.2.2.2.2.2]))).2.1],(p f j).2.2⟩),
  fun f j=>by
   by_cases hlt:f<π/4
   . have h8:Icc Vx (π/4)∈𝓝[Icc Vx (π/2)] f:=Qv (Qw n1 (n0 (Qy hlt))) fun t ht=>⟨ht.1.1,Yz ht.2⟩;exact (X.2.2 f ⟨j.1,Yz hlt⟩).mono_of_mem_nhdsWithin h8
   . push Not at hlt;have j4:D3< f:=l3 Kj.2.2.2.2.2.2.2.2.2.2.1 hlt;refine Jr.congr_of_eventuallyEq ?_ (p f ⟨j4.le,j.2⟩).2.2;filter_upwards [n0 (Qz j4),n1] with t jf je;exact (p t ⟨Yz (Yb.mp jf),je.2⟩).2.2,
  p,?_,?_,?_,fun a g=>⟨(u a g).1,(w a g).1,x a g⟩⟩
 .
  intro f j
  by_cases N:f<=π/4
  . let a:=Vv P y f;let q:=Kt P y a;let dq:=A3 P y c a;let qb:=Bm P y c i a;let hk:=A1 P y c a;have j7:a∈Ve:=(k f ⟨j.1,N⟩).1;have hq:=jj a j7;have Z:1/2<=q:=x a j7;have hj:=w a j7;have hv:0<√q:=sP (by linarith only[Z]);have hg:1/2<=√q:=(by have ji:(1/2:O)^2<=√q^2:=(by rw[s2 (by linarith)];linarith);nlinarith only[ji,s1 q]);have h1:|√q-1|<=500*M:=(by have h:=Bk (a₁:=q) (a₂:=1) (m:=1/4) (by norm_num) (by linarith only[Z]) (by norm_num);have h4:(2:O)*√(1/4)=1:=(by rw[show (1/4:O)=(1/2)^2 by norm_num,sqrt_sq (by norm_num)];norm_num);rw[Vb,h4,div_one] at h;linarith only[h,hq.1,n]);have h2:|dq/(2*√q*hk)|<=2000*M:=(by have hz:0<2*√q*hk:=Qi (by linarith only[hv]) (by linarith only[hj.1]);rw[Qn,Q5 hz,J3 hz];nlinarith only[hq.2.1,show 1/4<=2*√q*hk by nlinarith only[hg,hj.1],n]);have h3:|Kl P y c i f|<=2*10^5*M:=(by dsimp[Kl];rw[if_pos N];have qo:|dq/(2*√q)|<=40*M:=(by rw[Qn,Q5 (by linarith only[hv]:0<2*√q),J3 (by linarith only[hv])];nlinarith only[hq.2.1,hg,n]);have q3:|(2*qb*q-dq^2)/(4*q*√q)|<=500*M:=(by have W:0<4*q*√q:=Qi (by linarith only[Z]) hv;have qk:q<=2:=(by have:=sA hq.1;linarith only[this.2,hM]);have v5:|2*qb*q|<=320*M:=(by rw[a3,a3,Yc,Q5 (by linarith only[Z]:0< q)];nlinarith only[hq.2.2,Z,qk,n]);have v4:|dq^2|<=40*M:=(by rw[Qq];nlinarith only[hq.2.1,hM,n,o dq]);rw[Qn,Q5 W,J3 W];exact (Qm _ _).trans (by nlinarith only[v5,v4,show 1<=4*q*√q by nlinarith only[Z,hg],n]));have j2:0< hk^3:=Qk (by linarith only[hj.1]) 3;have q5:(1/64:O)<=hk^3:=(by have:(1/4:O)^3<=hk^3:=Ql (by norm_num) hj.1 3;linarith only[this]);rw[Qn,Q5 j2,J3 j2];have jf:|((2*qb*q-dq^2)/(4*q*√q))*hk|<=1000*M:=(by rw[a3,Q5 (by linarith only[hj.1]:0< hk)];nlinarith only[q3,hj.1,hj.2.1,n]);have je:|(dq/(2*√q))*Dh P y c i a|<=800*M:=(by rw[a3];nlinarith only[qo,hj.2.2,o (Dh P y c i a),n]);exact (Qm _ _).trans (Q8 jf je) |>.trans (by nlinarith only[q5,n]));exact⟨by dsimp[Kq];rw[if_pos N];exact h1,by dsimp[A7];rw[if_pos N];exact h2,h3⟩
  . simp only[Kq,A7,Kl,if_neg N,Jd,Yd];exact⟨by positivity,by positivity,by positivity⟩
 .
  intro f j;have g:=k f j;have v:0< y (Vv P y f):=(by linarith[(A _ g.1).1]);have q1:Kt P y (Vv P y f)=y (Vv P y f)^2*(1+Kk P y (Vv P y f)^2):=(by dsimp[Kt,Kk];field_simp[v.ne'];ring);have jm:Kq P y f=y (Vv P y f)*√(1+Kk P y (Vv P y f)^2):=(by dsimp[Kq];rw[if_pos j.2,q1,Zl (q0 _),sqrt_sq v.le]);have qt:cos f=1/√(1+Kk P y (Vv P y f)^2):=(by rw[← cos_arctan];exact congrArg cos g.2.symm);have qh:sin f=Kk P y (Vv P y f)/√(1+Kk P y (Vv P y f)^2):=(by rw[← sin_arctan];exact congrArg sin g.2.symm);have S:√(1+Kk P y (Vv P y f)^2)≠0:=Z0 (sP (by positivity));refine⟨g.1,g.2,?_,?_⟩
  . rw[jm,qt];field_simp[S]
  . rw[jm,qh];dsimp[Kk,Vl];field_simp[S,v.ne']
 . intro s r;have jz:s∈Ve:=⟨r.1,l2 r.2 (by linarith[Vf.1])⟩;have h0:=P.supp0 s (Zf r.2);have qd:Ao P y s=arctan s:=(by dsimp[Ao,Kk];rw[h0,zero_div,J7]);have jt:Vv P y (arctan s)=s:=(by rw[← qd];exact h6 s jz);have N:arctan s<=π/4:=(by rw[← Y3];exact Y1 jz.2);have hq:Kt P y s=y s^2*(1+s^2):=(by dsimp[Kt];rw[h0];ring);have v:0< y s:=(by linarith[(A s jz).1]);have S:√(1+s^2)≠0:=Z0 (sP (by positivity));refine⟨jt,?_⟩;dsimp[Kq,xo];rw[if_pos N,jt,hq,Zl (q0 _),sqrt_sq v.le];field_simp[S]
lemma Ac {w:O} (a:0< w) : IntervalIntegrable (fun t=>1/√(w^2-t^2)) volume 0 w /\∫ t in (0:O)..w,1/√(w^2-t^2)=π/2:=by
 have c:EqOn (fun t=>1/√(w^2-t^2)) (fun t=>t/(√(w^2-t^2)*√(t^2-0^2))) (Ioc 0 w):=fun t b=>by
  dsimp only;rw[zero_pow Z5,Jc,sqrt_sq b.1.le];have d:t≠0:=b.1.ne'
  by_cases h0:√(w^2-t^2)=0
  . simp[h0]
  . field_simp[d,h0]
 have f:IntervalIntegrable (fun t=>1/√(w^2-t^2)) volume 0 w:=(Al Qe a).congr_ae ((ib m3).mpr (Jt fun t b=>by rw[Q4 a.le] at b;exact (c b).symm));refine⟨f,?_⟩;rw[i1 a.le,n3 Q1 c,← i1 a.le,Bt Qe a]
lemma Gk {s:O} (u:0<=s) : ∫ d in (-xo s)..(xo s),√(1-d^2-s^2*d^2)=(π/2)*xo s:=by
 have n:=K9 u;have b:0<=arctan s:=by rw[← arctan_zero];exact Y1 u
 have c:=Fd b (Y2 s) (R:=fun _=>1) (r:=fun _=>1) (R':=fun _=>0) (r':=fun _=>0) (f:=fun d=>√(1-d^2)) (fun g _=>Yj g _ 1) (fun g _=>Yj g _ 1)
  kC kC (fun _ _=>Wz) (fun _ _=>Wz)
  (fun g a=>by have:=Ws (l4 b a.1) (by linarith[a.2,Z2]);linarith)
  (fun g a=>by have:=Ws (l4 b a.1) (by linarith[a.2,Z2]);linarith)
  (fun g a=>by have k:0<=sin g:=Wq (l2 b a.1) (by linarith[a.2,Z2]);have w:1-cos g^2=sin g^2:=(by linarith[Wt g]);simp[w,sqrt_sq k])
 dsimp only at c;rw[n.1,n.2.2.2] at c;have h:0< xo s:=(by dsimp[xo];positivity);have v:(∫ t in (0:O)..(xo s),((1:O)^2+1^2)/√(xo s^2-t^2))=π:=by have m:(fun t=>((1:O)^2+1^2)/√(xo s^2-t^2))=fun t=>2*(1/√(xo s^2-t^2)):=(by ext t;ring);rw[m,i3,(Ac h).2];ring
 have p:∫ d in (-xo s)..(xo s),√(√(1-d^2)^2-s^2*d^2) =∫ d in (-xo s)..(xo s),√(1-d^2-s^2*d^2):=
  i2 fun d i=>by
   rw[u0 (by linarith[h])] at i
   have j:xo s<=1:=by
    dsimp[xo];rw[J2 (sP (by positivity))]
    calc
     (1:O)=√1:=Vb.symm
     _<=√(1+s^2):=s3 (by nlinarith[q0 s])
   rw[s2 (by nlinarith[i.1,i.2,j,h])]
 rw[v,show (-1:O)*xo s=-xo s by ring,Jb,p] at c;have q:xo s≠0:=h.ne';rw[div_mul_eq_mul_div,div_eq_iff q] at c;linarith
def Vz (P:Vi V) (S:Dg P) (a:O):O:=if a< -Vk then -Vl P (Yo (fun b=>-S.x b) Ve a) a else if a<=Vk then √(1-a^2) else Vl P (Yo S.y Ve a) a
set_option maxHeartbeats 800000 in
lemma Hg {P:Vi V} {S:Dg P} {n:Dg P.neg} {η M:O} (_hη0:0<=η) (z3:η<=min (1/10^4) (V/16)) (zm:0<=M) (hM:M<=1/10^4) (z2:η<=M) (hP:P.Bounded η) (hS:∀ s∈Ve,|S.x s-xo s|<=M/\|S.y s-xo s|<=M/\|S.dx s-Vr s|<=M/\|S.dy s-Vr s|<=M /\
   |S.ddx s-Am s|<=M/\|S.ddy s-Am s|<=M)
  (k1:∀ s∈Ve,|n.y s-xo s|<=M/\|n.dy s-Vr s|<=M/\|n.ddy s-Am s|<=M)
  (qf:∀ s∈Ve,n.y s=S.x s/\n.dy s=S.dx s) :
  let R:=Kq P S.y;let dR:=A7 P S.y S.dy;let r:=Kq P.neg n.y;let dr:=A7 P.neg n.y n.dy;(∀ k∈Icc Vx (π/2),Vz P S (R k*cos k)=R k*sin k /\Vz P S (-r k*cos k)=r k*sin k) /\
  (∀ s∈Ico Vo 1,(∫ i in (-S.x s)..(S.y s),√(Vz P S i^2-Vl P s i^2))=(π/2)*xo s /\(∫ i in (-S.x s)..(S.y s),Vl P s i/√(Vz P S i^2-Vl P s i^2))=0) /\
  (∀ w∈Icc 0 Kh∪Icc Ka Aa,(∫ t in (0:O)..w,(R (arccos t)^2+r (arccos t)^2-2)/√(w^2-t^2))=0 /\(∫ t in (0:O)..w,((dR (arccos t)-dr (arccos t))*sin (arccos t) + (R (arccos t)-r (arccos t))*t)/√(w^2-t^2))=0):=by
 intro R dR r dr;obtain⟨ji,jm,jn,vp,vq,qe,X,v0,v1,qz,j3,zn⟩:=Kj;have q4:M<=1/1000:=(by linarith);have zl:P.Bounded M:=hP.mono z2;have hm:P.Bounded (1/40):=hP.mono (l2 (l2 z3 (Qa _ _)) (by norm_num));have vo:P.Bounded (V/16):=hP.mono (l2 z3 (Qb _ _));have hf:=F4 zm q4 zl S.hy_der S.hdy_der S.hddy_cont (fun s J=>⟨(hS s J).2.1,(hS s J).2.2.2.1,(hS s J).2.2.2.2.2⟩) (fun s J D=>⟨(S.htail s J D).2.1,(S.htail s J D).2.2.2⟩);have he:=F4 zm q4 (Vi.bounded_neg zl) n.hy_der n.hdy_der n.hddy_cont k1 (fun s J D=>⟨(n.htail s J D).2.1,(n.htail s J D).2.2.2⟩);have A:∀ s∈Ve,3/5<=S.x s/\S.x s<=1/\3/5<=S.y s/\S.y s<=1/\S.dx s<=-1/4/\S.dy s<=-1/4:=fun s J=>(by have hb:=Ks (Vd J).1 (Vd J).2;have hc:=hS s J;have hx:=sA hc.1;have hy:=sA hc.2.1;have zz:=sA hc.2.2.1;have zy:=sA hc.2.2.2.1;exact⟨by linarith only[hb.1,hx.1,hM],by linarith only[hb.2.1,hx.2,hM],by linarith only[hb.1,hy.1,hM],by linarith only[hb.2.1,hy.2,hM],by linarith only[hb.2.2.2,zz.2,hM],by linarith only[hb.2.2.2,zy.2,hM]⟩);let W:O->O:=fun d=>-S.x d;have zq:l S.x Ve:=fun s J=>(S.hx_der s J).continuousWithinAt;have h9:l W Ve:=zq.neg;have jb:l S.y Ve:=fun s J=>(S.hy_der s J).continuousWithinAt;have jg:l S.dx Ve:=fun s J=>(S.hdx_der s J).continuousWithinAt;have jf:l S.dy Ve:=fun s J=>(S.hdy_der s J).continuousWithinAt;have jc:SA S.y Ve:=We (c0 _ _) jb fun s J=>(by rw[W6] at J;rw[((S.hy_der s (e J)).hasDerivAt (Q3 J.1 J.2)).deriv];linarith[(A s (e J)).2.2.2.2.2]);have hv:StrictMonoOn W Ve:=Wf (c0 _ _) h9 fun s J=>(by rw[W6] at J;have hd:DA W (-S.dx s) s:=(S.hx_der s (e J)).neg.hasDerivAt (Q3 J.1 J.2);rw[hd.deriv];linarith[(A s (e J)).2.2.2.2.1]);have vx:(1:O)∈Ve:=W5.mpr (Yz Vf.2.2.2);have qd:xo 1=Vk:=(by dsimp[xo,Vk];norm_num);have hq:S.x 1=Vk/\S.y 1=Vk:=by have h:=S.htail 1 vx (by linarith[Vf.1]);rw[qd] at h;exact⟨h.1,h.2.1⟩
 have jy:∀ d∈Ve,Vz P S (S.y d)=Vl P d (S.y d):=fun d j=>by
  rcases Jn j.2 with rfl | qm
  . have h0:=P.supp0 1 (Zg (by linarith[Vf.1]));dsimp[Vz,Vl];rw[hq.2,h0,Jb,J7];rw[if_neg (by linarith),if_pos Qe,show 1-Vk^2=Vk^2 by dsimp[Vk];rw[Ji,Jh,s2 (by norm_num)];norm_num,sqrt_sq ji.le]
  . have zx:Vk< S.y d:=(by rw[← hq.2];exact jc j vx qm);dsimp[Vz];rw[if_neg (by linarith),if_neg (Jl.mpr zx)];have qn:Yo S.y Ve (S.y d)=d:=jc.injOn (Ym ⟨d,j,rfl⟩) j (Yn ⟨d,j,rfl⟩);rw[qn]
 have jz:∀ d∈Ve,Vz P S (W d)=-Vl P d (W d):=fun d j=>by
  rcases Jn j.2 with rfl | qm
  . have h0:=P.supp0 1 (Zg (by linarith[Vf.1]));dsimp[Vz,Vl,W];rw[hq.1,h0,mul_neg,Jb,J7,Jf];rw[if_neg (Jm.mpr Qe),if_pos (by linarith),Jg,show 1-Vk^2=Vk^2 by dsimp[Vk];rw[Ji,Jh,s2 (by norm_num)];norm_num,sqrt_sq ji.le]
  . have zf:W d< -Vk:=(by change -S.x d< -Vk;rw[← hq.1];exact hv j vx qm);dsimp[Vz];rw[if_pos zf];have qn:Yo W Ve (W d)=d:=hv.injOn (Ym (f:=W) ⟨d,j,rfl⟩) j (Yn (f:=W) ⟨d,j,rfl⟩);exact congrArg (fun τ=>-Vl P τ (W d)) qn
 have j6:∀ k∈Icc Vx (π/2),Vz P S (R k*cos k)=R k*sin k /\Vz P S (-r k*cos k)=r k*sin k:=fun k m=>by
  by_cases hle:k<=π/4
  . have vr:=hf.2.2.2.2.2.1 k ⟨m.1,hle⟩;have v4:=he.2.2.2.2.2.1 k ⟨m.1,hle⟩;refine⟨by dsimp[R];rw[vr.2.2.1,jy _ vr.1,vr.2.2.2],?_⟩;have ve:=(qf _ v4.1).1;have hL:Vl P.neg (Vv P.neg n.y k) (S.x (Vv P.neg n.y k))=-Vl P (Vv P.neg n.y k) (W (Vv P.neg n.y k)):=(by dsimp[Vl,Vi.neg,W];ring);dsimp[r];rw[show -Kq P.neg n.y k*cos k=-(Kq P.neg n.y k*cos k) by ring,v4.2.2.1,ve,show -S.x (Vv P.neg n.y k)=W (Vv P.neg n.y k) from rfl,jz _ v4.1,← hL,← ve,v4.2.2.2]
  . push Not at hle;have vd:D3<=k:=l2 j3.le hle.le;have k3:=(hf.2.2.2.1 k ⟨vd,m.2⟩).1;have zt:=(he.2.2.2.1 k ⟨vd,m.2⟩).1;have qr:0<=cos k:=Wp ⟨by linarith[m.1,X,Z2],m.2⟩;have qs:cos k< Vk:=(by rw[show Vk=cos (π/4) by rw[Real.cos_pi_div_four];dsimp[Vk];field_simp[Z0 (sP (by norm_num:(0:O)<2))];rw[s2 (by norm_num)]];exact Wd ⟨by linarith[Z2],by linarith[Z2]⟩ ⟨by linarith[m.1,X],by linarith[m.2,Z2]⟩ hle);have h6:0<=sin k:=Wq (by linarith[m.1,X]) (by linarith[m.2,Z2]);have h1:1-cos k^2=sin k^2:=(by linarith[Wt k]);dsimp[R,r];simp only[k3,zt,Jb,neg_one_mul];refine⟨by dsimp[Vz];rw[if_neg (by linarith[qr,ji]),if_pos qs.le,h1,sqrt_sq h6],by dsimp[Vz];rw[if_neg (by linarith[qs]),if_pos (by linarith[qr,ji]),Jg,h1,sqrt_sq h6]⟩
 have je:∀ s∈Ico (1-V) 1,∀ i∈Icc (-xo s) (xo s),Vz P S i=√(1-i^2):=fun s J i z=>by
  have ha:s∈Ve:=⟨by dsimp[Vo];linarith[Vf.1,J.1],Yz J.2⟩;have qb:l xo (Icc s 1):=fun d _=>(Cw (Ke d).continuousAt)
  by_cases h1:i< -Vk
  . have ql:-i∈Icc (xo 1) (xo s):=⟨by rw[qd];linarith,by linarith[z.1]⟩;obtain⟨d,j,L⟩:=Wh J.2.le qb ql;have Q:d∈Ve:=⟨l2 ha.1 j.1,j.2⟩;have ja:1-V<=d:=l2 J.1 j.1;have z6:W d=i:=(by dsimp[W];rw[(S.htail d Q ja).1,L,Jf]);rw[← z6,jz d Q,z6];have jj:=P.supp0 d (Zg ja);have j4:=Dq d;have j2:0<=-i:=(by linarith[L,(Ks (Vd Q).1 (Vd Q).2).1]);have j5:1-i^2=(d*(-i))^2:=(by have k5:i^2=xo d^2:=(by rw[← Jg i,L]);nlinarith only[j4.1,k5]);dsimp[Vl];rw[jj,J7,show -(d*i)=d*(-i) by ring,j5,sqrt_sq (Qj (by linarith[(Vd Q).1]) j2)]
  .
   by_cases h2:i<=Vk
   . dsimp[Vz];rw[if_neg h1,if_pos h2]
   . push Not at h2;have ql:i∈Icc (xo 1) (xo s):=⟨by rw[qd];linarith,z.2⟩;obtain⟨d,j,L⟩:=Wh J.2.le qb ql;have Q:d∈Ve:=⟨l2 ha.1 j.1,j.2⟩;have ja:1-V<=d:=l2 J.1 j.1;have z4:S.y d=i:=(by rw[(S.htail d Q ja).2.1,L]);rw[← z4,jy d Q,z4];have jj:=P.supp0 d (Zg ja);have j4:=Dq d;have j2:0<=i:=(by linarith[L,(Ks (Vd Q).1 (Vd Q).2).1]);have j5:1-i^2=(d*i)^2:=(by rw[← L];nlinarith only[j4.1]);dsimp[Vl];rw[jj,J7,j5,sqrt_sq (Qj (by linarith[(Vd Q).1]) j2)]
 have jv:∀ s∈Ico Vo 1,(∫ i in (-S.x s)..(S.y s),√(Vz P S i^2-Vl P s i^2))=(π/2)*xo s /\(∫ i in (-S.x s)..(S.y s),Vl P s i/√(Vz P S i^2-Vl P s i^2))=0:=by
  let b:O:=1-V;have q6:b∈Ve:=⟨by dsimp[Vo,b];linarith[Vf.1],by dsimp[b];linarith[Vf.1]⟩;have j8:b<1:=by dsimp[b];linarith[Vf.1]
  have hj:∀ s∈Ico b 1,(∫ i in (-S.x s)..(S.y s),√(Vz P S i^2-Vl P s i^2))=(π/2)*xo s /\(∫ i in (-S.x s)..(S.y s),Vl P s i/√(Vz P S i^2-Vl P s i^2))=0:=fun s J=>by
   have ha:s∈Ve:=⟨l2 q6.1 J.1,Yz J.2⟩;have D:=S.htail s ha J.1;have jj:=P.supp0 s (Zg J.1);have jr:0< xo s:=by dsimp[xo];positivity
   have qc:xo s<=1:=by
    dsimp[xo];rw[J2 (sP (by positivity))]
    calc
     (1:O)=√1:=Vb.symm
     _<=√(1+s^2):=s3 (by nlinarith[q0 s])
   rw[D.1,D.2.1];refine⟨?_,?_⟩
   . have N:∫ i in (-xo s)..(xo s),√(Vz P S i^2-Vl P s i^2) =∫ i in (-xo s)..(xo s),√(1-i^2-s^2*i^2):=i2 fun i z=>(by rw[u0 (by linarith[jr])] at z;rw[je s J i z,s2 (by nlinarith[z.1,z.2,qc,jr])];dsimp[Vl];rw[jj,J7];ring_nf);rw[N,Gk (by linarith[(Vd ha).1])]
   . have N:∫ i in (-xo s)..(xo s),Vl P s i/√(Vz P S i^2-Vl P s i^2) =∫ i in (-xo s)..(xo s),(s*i)/√(1-i^2-s^2*i^2):=i2 fun i z=>(by rw[u0 (by linarith[jr])] at z;rw[je s J i z,s2 (by nlinarith[z.1,z.2,qc,jr])];dsimp[Vl];rw[jj,J7];ring_nf);rw[N];have zd:=intervalIntegral.integral_comp_neg (a:=-xo s) (b:=xo s) (f:=fun i=>(s*i)/√(1-i^2-s^2*i^2));rw[Jf] at zd;have k7:(∫ i in (-xo s)..(xo s),(s*(-i))/√(1-(-i)^2-s^2*(-i)^2)) =-(∫ i in (-xo s)..(xo s),(s*i)/√(1-i^2-s^2*i^2)):=(by rw[← i8];congr 1;ext i;ring_nf);linarith
  have hl:-Vk<=Vk:=(by linarith[ji]);have jk:∀ i∈Icc (-Vk) Vk,0<=1-i^2:=fun i z=>(by have v7:Vk^2=1/2:=(by dsimp[Vk];rw[Ji,Jh,s2 (by norm_num)]);have j5:i^2<=Vk^2:=(by nlinarith only[z.1,z.2,ji]);linarith only[v7,j5]);have ju:∀ {t:O} (D:t∈Ve) {g G:O->O},IntervalIntegrable G volume t 1 ->(∀ d∈Icc t 1,(-S.dx d)*g (W d)=G d) ->IntervalIntegrable g volume (-S.x t) (-Vk)/\∫ i in (-S.x t)..(-Vk),g i=∫ d in t..1,G d:=fun {t} D {g G} vv qq=>(by have q:Icc t 1⊆Ve:=fun d j=>⟨l2 D.1 j.1,j.2⟩;have h1:-S.x t=W t/\-Vk=W 1:=⟨rfl,by dsimp[W];rw[hq.1]⟩;have hd:∀ d∈Ioo t 1,DA W (-S.dx d) d:=fun d j=>(S.hx_der d (q (e j))).neg.hasDerivAt (Q3 (l4 D.1 j.1) j.2);have hp:∀ d∈Ioo t 1,0< -S.dx d:=fun d j=>(by linarith[(A d (q (e j))).2.2.2.2.1]);rw[h1.1,h1.2];exact⟨(Bi D.2 (h9.mono q) hd hp).mpr (vv.congr_ae ((ib m3).mpr (Jt fun d j=>by rw[Q4 D.2] at j;exact (qq d ⟨j.1.le,j.2⟩).symm))),by rw[Ai D.2 (h9.mono q) hd hp];exact i2 fun d j=>qq d (by rwa[u0 D.2] at j)⟩);have jt:∀ {t:O} (D:t∈Ve) {g G:O->O},IntervalIntegrable G volume t 1 ->(∀ d∈Icc t 1,(-S.dy d)*g (S.y d)=G d) ->IntervalIntegrable g volume Vk (S.y t)/\∫ i in Vk..(S.y t),g i=∫ d in t..1,G d:=fun {t} D {g G} vv qq=>by have q:Icc t 1⊆Ve:=fun d j=>⟨l2 D.1 j.1,j.2⟩;have hd:∀ d∈Ioo t 1,DA S.y (S.dy d) d:=fun d j=>(S.hy_der d (q (e j))).hasDerivAt (Q3 (l4 D.1 j.1) j.2);have hn:∀ d∈Ioo t 1,S.dy d<0:=fun d j=>(by linarith[(A d (q (e j))).2.2.2.2.2]);rw[← hq.2];exact⟨(Bh D.2 (jb.mono q) hd hn).mpr (vv.congr_ae ((ib m3).mpr (Jt fun d j=>by rw[Q4 D.2] at j;exact (qq d ⟨j.1.le,j.2⟩).symm))),by rw[A5 D.2 (jb.mono q) hd hn];exact i2 fun d j=>qq d (by rwa[u0 D.2] at j)⟩
  have qu:∀ {t:O} (D:t∈Ve) {i:O->O},l i Ve ->l (fun d=>Vq P t d (i d)) (Icc t 1):=fun {t} D {i} K =>
   let q:Icc t 1⊆Ve:=fun d j=>⟨l2 D.1 j.1,j.2⟩;((K.mono q).add ((Cc (Ae P).1) (kP kI))).mul ((((kI.mul (K.mono q)).add (Co P.cont0)).add ((kM (K.mono q)).add kC)))
  have T:∀ t∈Icc Vo b,(∫ i in (-S.x t)..(S.y t),√(Vz P S i^2-Vl P t i^2)) =(∫ i in (-Vk)..Vk,√(1-i^2-Vl P t i^2)) + (∫ d in t..1,(-S.dx d)*√(d-t)*√(Vq P t d (W d))) + ∫ d in t..1,(-S.dy d)*√(d-t)*√(Vq P t d (S.y d)):=fun t D=>(by have ho:t∈Ve:=⟨D.1,l2 D.2 q6.2⟩;have q:Icc t 1⊆Ve:=fun d j=>⟨l2 D.1 j.1,j.2⟩;have hL:=ju ho (g:=fun i=>√(Vz P S i^2-Vl P t i^2)) (G:=fun d=>(-S.dx d)*√(d-t)*√(Vq P t d (W d))) ((((jg.mono q).neg).mul ((Co (Wc.sub cK).sqrt))).mul (qu ho h9).sqrt |>.intervalIntegrable_of_Icc ho.2) fun d j=>(by rw[jz d (q j),Jg,D8,Zl (Qf.mpr j.1)];ring);have hR:=jt ho (g:=fun i=>√(Vz P S i^2-Vl P t i^2)) (G:=fun d=>(-S.dy d)*√(d-t)*√(Vq P t d (S.y d))) ((((jf.mono q).neg).mul ((Co (Wc.sub cK).sqrt))).mul (qu ho jb).sqrt |>.intervalIntegrable_of_Icc ho.2) fun d j=>(by rw[jy d (q j),D8,Zl (Qf.mpr j.1)];ring);have jd:EqOn (fun i=>√(Vz P S i^2-Vl P t i^2)) (fun i=>√(1-i^2-Vl P t i^2)) (Icc (-Vk) Vk):=fun i z=>(by dsimp[Vz];rw[if_neg (Jm.mpr z.1),if_pos z.2,s2 (jk i z)]);have vi:IntervalIntegrable (fun i=>√(Vz P S i^2-Vl P t i^2)) volume (-Vk) Vk:=(Ii ((((kC.sub (kI.pow 2)).sub (((kM kI).add kC).pow 2)).sqrt).congr jd)) hl;rw[← i7 (hL.1.trans vi) hR.1,← i7 hL.1 vi,hL.2,hR.2,i2 fun i z=>jd (by rwa[u0 hl] at z)];ring);intro s J
  by_cases hsb:b<=s
  . exact hj s ⟨hsb,J.2⟩
  .
   push Not at hsb;have ha:s∈Ve:=⟨J.1,Yz J.2⟩;have H:Icc s b⊆Ve:=fun t D=>⟨l2 J.1 D.1,l2 D.2 q6.2⟩;have j7:∀ d∈Ve,3/5<=|W d|:=fun d j=>(by dsimp[W];rw[Qo,Q5 (by linarith[(A d j).1])];exact (A d j).1);have jl:∀ d∈Ve,3/5<=|S.y d|:=fun d j=>by rw[Q5 (by linarith[(A d j).2.2.1])];exact (A d j).2.2.1
   have qx:∀ {i h8:O->O},l i Ve->l h8 Ve->(∀ d∈Ve,3/5<=|i d|) ->l (fun t=>∫ d in t..1,(-K1 P t d (i d)*h8 d)/√(d-t)) Ve:=fun {i h8} K hk hg=>by
    refine A0 (U:=fun t d=>-K1 P t d (i d)*h8 d) Vf.2.2.2 ?_
    have cH:l (fun p:O × O=>Km P p.1 p.2) (Ve×ˢVe):=(Co (Ae P).1);have qy:l (fun p:O × O=>Vl P p.1 (i p.2)) (Ve×ˢVe):=(kF.mul (K.comp kS fun _ hp=>hp.2)).add ((Cc P.cont0) kF);have vy:l (fun p:O × O=>Vl P p.2 (i p.2)) (Ve×ˢVe):=(kS.mul (K.comp kS fun _ hp=>hp.2)).add ((Cc P.cont0) kS);have k6:l (fun p:O × O=>Vm P p.1 (i p.2)) (Ve×ˢVe):=(K.comp kS fun _ hp=>hp.2).add ((Cc P.cont1) kF);have cQ:l (fun p:O × O=>Vq P p.1 p.2 (i p.2)) (Ve×ˢVe):=((K.comp kS fun _ hp=>hp.2).add cH).mul (vy.add qy)
    have cK:l (fun p:O × O=>-((-Vl P p.1 (i p.2)*Vm P p.1 (i p.2))/√(Vq P p.1 p.2 (i p.2)))*h8 p.2) (Ve×ˢVe):=
     (((qy.neg.mul k6).div cQ.sqrt fun p hp=>Z0 (sP (by
      linarith[Vp hm (by norm_num) (Vd hp.1).1 (Vd hp.2).1 (hg p.2 hp.2)]))).neg).mul
      (hk.comp kS fun _ hp=>hp.2)
    exact cK.congr fun p _=>by dsimp[K1,Kc]
   have jp:=qx h9 jg j7;have jo:=qx jb jf jl
   have hz:∀ t∈Icc s b,(∫ d in t..1,(Df P t d (S.x d) (S.y d) (S.dx d) (S.dy d)).1/√(d-t)) =(∫ d in t..1,(-K1 P t d (W d)*S.dx d)/√(d-t))+∫ d in t..1,(-K1 P t d (S.y d)*S.dy d)/√(d-t):=fun t D=>by
    have ho:=H D;have Z:Icc t 1⊆Ve:=fun d j=>⟨l2 ho.1 j.1,j.2⟩
    have ze:∀ {i h8:O->O},l i Ve->l h8 Ve->(∀ d∈Ve,3/5<=|i d|) ->IntervalIntegrable (fun d=>(-K1 P t d (i d)*h8 d)/√(d-t)) volume t 1:=fun {i h8} K hk hg=>by
     refine Gw ho.2 ?_
     have cH:l (fun d=>Km P t d) (Icc t 1):=(Cc (Ae P).1) (kP kI);have qy:l (fun d=>Vl P t (i d)) (Icc t 1):=(kM (K.mono Z)).add kC;have vy:l (fun d=>Vl P d (i d)) (Icc t 1):=(kI.mul (K.mono Z)).add (Co P.cont0);have cQ:l (fun d=>Vq P t d (i d)) (Icc t 1):=((K.mono Z).add cH).mul (vy.add qy)
     exact (((qy.neg.mul ((K.mono Z).add kC)).div cQ.sqrt fun d j=>(sP (by
      linarith[Vp hm (by norm_num) (Vd ho).1 (Vd (Z j)).1 (hg d (Z j))])).ne').neg).mul (hk.mono Z)
    have qi:(fun d=>(Df P t d (S.x d) (S.y d) (S.dx d) (S.dy d)).1/√(d-t)) =fun d=>(-K1 P t d (W d)*S.dx d)/√(d-t)+(-K1 P t d (S.y d)*S.dy d)/√(d-t):=(by ext d;dsimp[Df,W];ring);rw[qi,i6 (ze h9 jg j7) (ze jb jf jl)]
   refine⟨?_,?_⟩
   .
    have va:∀ t∈Icc s b,DA (fun u=>∫ i in (-Vk)..Vk,√(1-i^2-Vl P u i^2)) (Bj P t) t:=fun t D=>by
     have jq:0< V/4:=by linarith[Vf.1]
     have qj:∀ u∈Ioo (t-V/4) (t+V/4),∀ i∈Icc (-Vk) Vk,V/4<=1-i^2-Vl P u i^2:=fun u hu i z =>
      Du Vf.1 Vf.2.1 vo Qe (by linarith[hu.1,(Vd (H D)).1,Vf.2.1]) (by dsimp[b] at D;linarith[hu.2,D.2,Vf.1]) z
     have h:=Vw hl jq (w:=fun _=>(1:O)) (F:=fun u i=>√(1-i^2-Vl P u i^2)) (Fs:=fun u i=>Kc P u i/√(1-i^2-Vl P u i^2)) (M:=4/√(V/4)) (fun _ _=>Wy) j1 (fun u _=>((kC.sub (kI.pow 2)).sub (((kM kI).add kC).pow 2)).sqrt) (((((kM kI).add kC).neg).mul (kI.add kC)).div (((kC.sub (kI.pow 2)).sub (((kM kI).add kC).pow 2)).sqrt) fun i z=>Z0 (sP (l3 jq (qj t ⟨by linarith,by linarith⟩ i z)))) (fun u hu i z=>by have q8:=e z;have hr:=qj u hu i q8;have j5:√(V/4)<=√(1-i^2-Vl P u i^2):=s3 hr;have qg:0<√(V/4):=sP jq;have v7:Vk<=1:=(by linarith[jm,jn,vp,vq,qe]);have vc:|i|<=1:=sB ⟨by linarith[q8.1,v7],by linarith[q8.2,v7]⟩;have zs:|u|<=1:=sB ⟨by linarith[hu.1,(Vd (H D)).1,Vf.2.1],by dsimp[b] at D;linarith[hu.2,D.2,Vf.1]⟩;have hJ:|Kc P u i|<=4:=(by dsimp[Kc,Vl,Vm];rw[a3,Qo];have h1:|u*i+P.h0 u|<=2:=(a4 _ _).trans (by rw[a3];nlinarith only[zs,vc,(hm u).1,o u,o i]);have h2:|i+P.h1 u|<=2:=(a4 _ _).trans (by linarith only[vc,(hm u).2.1]);nlinarith only[h1,h2,o (u*i+P.h0 u),o (i+P.h1 u)]);rw[Qn,Q5 (l3 qg j5)];exact (d2 (by norm_num) qg j5).trans' (d1 hJ (Yz (l3 qg j5))))
      (fun u hu i z=>by
       have hL:DA (fun v=>Vl P v i) (Vm P u i) u:=by
        have:=((W7 u).mul_const i).add (P.der0 u)
        exact (show 1*i+P.h1 u=Vm P u i by dsimp[Vm];ring)▸this
       have h1:=((hL.pow 2).const_sub (1-i^2)).sqrt (Z0 (by dsimp only[Pi.pow_apply];linarith[qj u hu i (e z),jq]));have z7:-((2:ℕ)*Vl P u i^(2-1)*Vm P u i)/(2*√(1-i^2-Vl P u i^2)) =Kc P u i/√(1-i^2-Vl P u i^2):=(by dsimp[Kc];norm_num;ring);exact z7▸h1)
     simpa only[Ja,Bj] using h
    have q1:l Vr (Icc s b):=fun t _=>(Cw (Ku t).continuousAt);have qt:l (Bj P) (Icc s b):=(((kC (c:=π/2)).mul q1).sub ((jp.mono H).add (jo.mono H))).congr fun t D=>(by have h1:=S.habel1 t ⟨(H D).1,l4 D.2 j8⟩;rw[hz t D] at h1;dsimp only[Pi.sub_apply,Pi.add_apply,Pi.mul_apply];linarith);have v5:=Jp (fun t D=>va t (by rwa[u0 hsb.le] at D)) ((Ii qt) hsb.le);have qp:∫ t in s..b,(π/2)*Vr t=(π/2)*xo b-(π/2)*xo s:=(by rw[i3,Jp (fun t _=>Ke t) ((Ii q1) hsb.le)];ring);have q5:∫ t in s..b,Bj P t + ((∫ d in t..1,(-K1 P t d (W d)*S.dx d)/√(d-t))+∫ d in t..1,(-K1 P t d (S.y d)*S.dy d)/√(d-t)) =∫ t in s..b,(π/2)*Vr t:=i2 fun t D=>(by rw[u0 hsb.le] at D;rw[← hz t D,S.habel1 t ⟨(H D).1,l4 D.2 j8⟩]);have vb:IntervalIntegrable (fun t=>(∫ d in t..1,(-K1 P t d (W d)*S.dx d)/√(d-t)) + ∫ d in t..1,(-K1 P t d (S.y d)*S.dy d)/√(d-t)) volume s b:=(Ii ((jp.mono H).add (jo.mono H))) hsb.le;rw[i6 ((Ii qt) hsb.le) vb,i6 ((Ii (jp.mono H)) hsb.le) ((Ii (jo.mono H)) hsb.le),v5,qp,Gb hm J.1 hsb.le q6.2 h9 jg (fun d j=>by dsimp[W];rw[Qo,Q5 (by linarith[(A d j).1])];exact⟨(A d j).1,(A d j).2.1⟩),Gb hm J.1 hsb.le q6.2 jb jf (fun d j=>by rw[Q5 (by linarith[(A d j).2.2.1])];exact⟨(A d j).2.2.1,(A d j).2.2.2.1⟩)] at q5;have ka:=(hj b ⟨Qe,j8⟩).1;have k9:=T b ⟨q6.1,Qe⟩;have k8:=T s ⟨J.1,Yz hsb⟩;linarith
   .
    have q:Icc s 1⊆Ve:=fun d j=>⟨l2 J.1 j.1,j.2⟩
    have vg:∀ {i h8:O->O},l i Ve->l h8 Ve->(∀ d∈Ve,3/5<=|i d|) ->IntervalIntegrable (fun d=>(-K2 P s d (i d)*h8 d)/√(d-s)) volume s 1:=fun {i h8} K hk hg =>
     Gw ha.2 ((((kM (K.mono q)).add kC).div (qu ha K).sqrt fun d j =>
      (sP (by linarith[Vp hm (by norm_num) (Vd ha).1 (Vd (q j)).1 (hg d (q j))])).ne').neg.mul (hk.mono q))
    have jx:=vg h9 jg j7;have jw:=vg jb jf jl;have hL:=ju ha (g:=fun i=>Vl P s i/√(Vz P S i^2-Vl P s i^2)) jx fun d j=>(by rw[jz d (q j),Jg,D8,Zl (Qf.mpr j.1)];dsimp[K2];ring);have hR:=jt ha (g:=fun i=>Vl P s i/√(Vz P S i^2-Vl P s i^2)) jw fun d j=>(by rw[jy d (q j),D8,Zl (Qf.mpr j.1)];dsimp[K2];ring);have qk:EqOn (fun i=>Vl P s i/√(Vz P S i^2-Vl P s i^2)) (fun i=>Vl P s i/√(1-i^2-Vl P s i^2)) (Icc (-Vk) Vk):=fun i z=>by dsimp[Vz];rw[if_neg (Jm.mpr z.1),if_pos z.2,s2 (jk i z)]
    have qo:IntervalIntegrable (fun i=>Vl P s i/√(Vz P S i^2-Vl P s i^2)) volume (-Vk) Vk:=by
     have hc:l (fun i=>Vl P s i/√(1-i^2-Vl P s i^2)) (Icc (-Vk) Vk):=((kM kI).add kC).div (((kC.sub (kI.pow 2)).sub (((kM kI).add kC).pow 2)).sqrt) fun i z =>
       Z0 (sP (by linarith[Du (s:=s) Vf.1 Vf.2.1 vo Qe (by linarith[(Vd ha).1]) (by dsimp[b] at hsb;linarith[hsb,Vf.1]) z,Vf.1]))
     exact (Ii (hc.congr qk)) hl
    rw[← i7 (hL.1.trans qo) hR.1,← i7 hL.1 qo,hL.2,hR.2,show ∫ i in (-Vk)..Vk,Vl P s i/√(Vz P S i^2-Vl P s i^2)=D5 P s from i2 fun i z=>qk (by rwa[u0 hl] at z)];have qw:(∫ d in s..1,(-K2 P s d (W d)*S.dx d)/√(d-s))+∫ d in s..1,(-K2 P s d (S.y d)*S.dy d)/√(d-s) =∫ d in s..1,(Df P s d (S.x d) (S.y d) (S.dx d) (S.dy d)).2/√(d-s):=(by rw[← i6 jx jw];congr 1;ext d;dsimp[Df,W];ring);linarith[S.habel2 s J,qw]
 refine⟨j6,jv,fun w hw=>?_⟩
 rcases hw with hwa | hw10
 .
  rcases Jn hwa.1 with rfl | hw0
  . simp
  .
   have qa:∀ t∈Ioo 0 w,R (arccos t)=1/\dR (arccos t)=0/\r (arccos t)=1/\dr (arccos t)=0:=fun t D=>(by have v6:cos D3=Kh:=(K9 (by linarith[Vf.2.1]:(0:O)<=1-V)).1;have qm:t< cos D3:=(by rw[v6];exact l3 D.2 hwa.2);have v9:D3< arccos t:=(by rw[← Wo (x:=D3) (by linarith[X,v0,v1,qz]) (by linarith[j3,Z2])];exact Yg (by linarith[D.1]) qm (Wu _));have v8:arccos t<=π/2:=(by rw[← Wk];exact Wj D.1.le);exact⟨(hf.2.2.2.1 _ ⟨v9.le,v8⟩).1,(hf.2.2.2.1 _ ⟨v9.le,v8⟩).2.1,(he.2.2.2.1 _ ⟨v9.le,v8⟩).1,(he.2.2.2.1 _ ⟨v9.le,v8⟩).2.1⟩);refine⟨?_,?_⟩
   . rw[i1 hw0.le,ia,n3 Q0 (g:=fun _=>(0:O)) fun t D=>by obtain⟨h1,_,h3,_⟩:=qa t D;simp[h1,h3];left;norm_num,Yk]
   . rw[i1 hw0.le,ia,n3 Q0 (g:=fun _=>(0:O)) fun t D=>by obtain⟨h1,h2,h3,h4⟩:=qa t D;simp[h1,h2,h3,h4],Yk]
 .
  have E:0< w:=(by linarith[ji,jm,jn,hw10.1]);have js:w<1:=(by linarith[hw10.2,qe]);let s:O:=√(1-w^2)/w;have h6:0<=s:=(by dsimp[s];positivity);have vw:1+s^2=1/w^2:=(by dsimp[s];rw[Ji,s2 (by nlinarith only[E,js])];field_simp[E.ne'];ring);have hi:xo s=w:=(by dsimp[xo];rw[vw,sqrt_div Wy,Vb,sqrt_sq E.le,Yr]);have Y:s∈Icc Vo (1-2*V):=(by have q7:0<=Vo:=(by dsimp[Vo];linarith[Vf.2.1]);have k4:0<=1-2*V:=(by linarith[Vf.2.1]);have vf:Ka^2=1/(1+(1-2*V)^2):=(by dsimp[Ka,xo];rw[Ji,Jh,s2 (by positivity)]);have z8:Aa^2=1/(1+Vo^2):=(by dsimp[Aa,xo];rw[Ji,Jh,s2 (by positivity)]);have zu:Ka^2<=w^2:=Ql (by linarith[ji,jm,jn]) hw10.1 2;have zr:w^2<=Aa^2:=Ql E.le hw10.2 2;have vt:1+Vo^2<=1+s^2:=(by rw[vw,← Yr (1+Vo^2),← z8];exact Jx (Jk E) zr);have vs:1+s^2<=1+(1-2*V)^2:=(by rw[vw,← Yr (1+(1-2*V)^2),← vf];exact Jx (by rw[vf];positivity) zu);exact⟨by nlinarith only[vt,h6,q7],by nlinarith only[vs,h6,k4]⟩);have h7:s∈Ico Vo 1:=⟨Y.1,l4 Y.2 (by linarith[Vf.1])⟩;have vu:=K9 h6;let β:=arctan s;have hh:β∈Icc Vx (π/4):=⟨Y1 Y.1,by rw[← Y3];exact Y1 h7.2.le⟩;have h5:0<β:=l3 X hh.1;have B:Icc β (π/2)⊆Icc Vx (π/2):=fun k m=>⟨l2 hh.1 m.1,m.2⟩;have qh:1/3<=sin Vx:=(by have q7:1/2<=Vo/\Vo<=1:=⟨by dsimp[Vo];linarith[Vf.2.1],by dsimp[Vo];linarith[Vf.1]⟩;rw[show sin Vx=Vo*xo Vo from (K9 (by linarith[q7.1])).2.1];have z5:=(Ks q7.1 q7.2).1;nlinarith only[q7.1,z5]);have q2:∀ {ρ vz:O->O},(∀ k∈Icc Vx (π/2),|ρ k-1|<=500*M/\|vz k|<=2000*M) ->∀ k∈Ioo β (π/2),vz k*cos k-ρ k*sin k<0:=fun k0 k m=>(by have q9:k∈Icc Vx (π/2):=B (e m);have hb:=k0 k q9;have z9:1/3<=sin k:=qh.trans (Yx (by linarith[X,Z2]) q9.2 q9.1);have vn:0<=cos k/\cos k<=1:=⟨Wp ⟨by linarith[m.1,h5,Z2],Yz m.2⟩,Wu k⟩;have zp:=sA hb.1;have z0:=sA hb.2;nlinarith only[zp.1,z0.2,z9,vn.1,vn.2,hM]);have q3:=(hf.2.2.2.2.2.2.1 s Y).2;have v3:r β*w=S.x s:=(by have h1:=(he.2.2.2.2.2.2.1 s Y).2;rw[hi,(qf s ⟨h7.1,Yz h7.2⟩).1] at h1;exact h1);have jj:=P.supp0 s (Zf Y.2);have qv:∀ i:O,Vl P s i=s*i:=fun i=>(by dsimp[Vl];rw[jj,J7]);have zc:=jv s h7;have vl:l dR (Icc Vx (π/2)):=fun k m=>(hf.2.1 k m).continuousWithinAt;have vj:l dr (Icc Vx (π/2)):=fun k m=>(he.2.1 k m).continuousWithinAt;have zk:l R (Icc Vx (π/2)):=fun k m=>(hf.1 k m).continuousWithinAt;have zb:l r (Icc Vx (π/2)):=fun k m=>(he.1 k m).continuousWithinAt;have vm:∀ k∈Icc β (π/2),DW R (dR k) (Icc β (π/2)) k:=fun k m=>(hf.1 k (B m)).mono B;have vk:∀ k∈Icc β (π/2),DW r (dr k) (Icc β (π/2)) k:=fun k m=>(he.1 k (B m)).mono B;have zj:∀ k∈Icc β (π/2),0< R k:=fun k m=>(by have:=sA (hf.2.2.2.2.1 k (B m)).1;linarith only[this.1,hM]);have za:∀ k∈Icc β (π/2),0< r k:=fun k m=>(by have:=sA (he.2.2.2.2.1 k (B m)).1;linarith only[this.1,hM]);have zi:=q2 fun k m=>⟨(hf.2.2.2.2.1 k m).1,(hf.2.2.2.2.1 k m).2.1⟩;have zh:=q2 fun k m=>⟨(he.2.2.2.2.1 k m).1,(he.2.2.2.2.1 k m).2.1⟩;have j9:=Fd h5.le (Y2 s) vm vk (vl.mono B) (vj.mono B) zj za zi zh fun k m=>j6 k (B m);have jh:=H3 h5 (Y2 s) vm vk (vl.mono B) (vj.mono B) zj za zi zh (by have z1:=W5.mpr (by linarith[j3,zn]:D3<=π/2);dsimp[R,r];rw[(hf.2.2.2.1 _ z1).1,(he.2.2.2.1 _ z1).1]) fun k m=>j6 k (B m);dsimp only at j9 jh;rw[vu.1,vu.2.2.2,hi] at j9 jh;rw[hi] at q3;rw[show R β*w=S.y s from q3,show -r β*w=-(r β*w) by ring,v3] at j9 jh;refine⟨?_,?_⟩
  .
   have zo:∫ t in (0:O)..w,(R (arccos t)^2+r (arccos t)^2)/√(w^2-t^2)=π:=by rw[← j9];have N:∫ i in (-S.x s)..(S.y s),√(Vz P S i^2-s^2*i^2)=(π/2)*w:=(by rw[← hi,← zc.1];exact i2 fun i _=>by rw[qv];ring_nf);rw[N];field_simp[E.ne']
   have k2:l (fun t=>R (arccos t)^2+r (arccos t)^2) (Icc 0 w):=by
    have vh:MapsTo arccos (Icc 0 w) (Icc Vx (π/2)):=fun t D =>
     ⟨l2 hh.1 (by rw[← Wo (x:=β) h5.le (by linarith[Y2 s,Z2]),vu.1,hi];exact Wj D.2),by rw[← Wk];exact Wj D.1⟩
    exact ((zk.comp C5 vh).pow 2).add ((zb.comp C5 vh).pow 2)
   have zw:IntervalIntegrable (fun t=>(R (arccos t)^2+r (arccos t)^2)/√(w^2-t^2)) volume 0 w:=Fa Qe E.le E k2;have zv:IntervalIntegrable (fun t=>2/√(w^2-t^2)) volume 0 w:=(by simpa only[Y4] using (Ac E).1.const_mul 2);have qi:(fun t=>(R (arccos t)^2+r (arccos t)^2-2)/√(w^2-t^2)) =fun t=>(R (arccos t)^2+r (arccos t)^2)/√(w^2-t^2)-2/√(w^2-t^2):=by ext t;ring
   rw[qi,i5 zw zv,zo,
    show (∫ t in (0:O)..w,2/√(w^2-t^2))=2*∫ t in (0:O)..w,1/√(w^2-t^2) by
     rw[← i3];congr 1;ext t;ring,
    (Ac E).2];ring
  .
   have v2:0< s:=l3 (by norm_num:(0:O)<1/2) (Vd ⟨h7.1,Yz h7.2⟩).1;have h0:∫ i in (-S.x s)..(S.y s),i/√(Vz P S i^2-s^2*i^2)=0:=(by have h1:s*∫ i in (-S.x s)..(S.y s),i/√(Vz P S i^2-s^2*i^2)=0:=(by rw[← i3];have N:∫ i in (-S.x s)..(S.y s),s*(i/√(Vz P S i^2-s^2*i^2)) =∫ i in (-S.x s)..(S.y s),Vl P s i/√(Vz P S i^2-Vl P s i^2):=i2 fun i _=>(by rw[qv];ring_nf);rw[N,zc.2]);exact (Yq.mp h1).resolve_left v2.ne');rw[h0] at jh
   have zg:-(w^3/(1-w^2))≠0:=by
    have:0< w^3/(1-w^2):=Qg (Qk E 3) (by nlinarith only[E,js])
    linarith
   exact (Yq.mp jh.symm).resolve_left zg
lemma Vi.ext {c:O} {b a:Vi c} (h0:b.h0=a.h0) (h1:b.h1=a.h1) (h2:b.h2=a.h2) (h3:b.h3=a.h3):b=a:=by cases b;cases a;simp only at h0 h1 h2 h3;subst h0 h1 h2 h3;rfl
def K7 (g:O->O) (w:O):O:=∫ t in (0:O)..w,g t/√(w^2-t^2)
def Kb (g:O->O) (t:O):O:=if t<=Ka then g t else -(2/π)*∫ w in Kh..Ka,t*w*K7 g w/((t^2-w^2)*√(t^2-w^2))
lemma Bg {g:O->O} {w:O} (h:0< w) : K7 g w=∫ a in (0:O)..(π/2),g (w*sin a):=by dsimp[K7];have d:(0:O)<=π/2:=(by linarith[Z2]);have c:=Ai d (φ:=fun a=>w*sin a) (φ':=fun a=>w*cos a) (g:=fun t=>g t/√(w^2-t^2)) (Co (kU Wb)) (fun a _=>(W9 a).const_mul w) (fun a b=>Qi h (Wr ⟨by linarith[b.1,Z2],b.2⟩));rw[sin_zero,J9,Wl,Ja] at c;rw[c,i1 d,i1 d,ia,ia];refine n3 Q0 fun a b=>?_;have f:0< cos a:=Wr ⟨by linarith[b.1,Z2],b.2⟩;have j:0< w*cos a:=Qi h f;have i:w^2-(w*sin a)^2=(w*cos a)^2:=(by have:=Wt a;nlinarith only[this]);rw[i,sqrt_sq j.le];field_simp[j.ne',h.ne',f.ne']
lemma Gq {g:O->O} {b M:O} (G:l g (Icc 0 b)) (H:∀ t∈Icc 0 b,|g t|<=M) : l (K7 g) (Ioc 0 b)/\(∀ w∈Ioc 0 b,|K7 g w|<=(π/2)*M):=by
 have j:(0:O)<=π/2:=by linarith[Z2]
 have u:∀ w∈Icc 0 b,∀ d∈Icc 0 (π/2),w*sin d∈Icc 0 b:=fun w k d c =>
  ⟨Qj k.1 (Wq c.1 (by linarith[c.2,Z2])),(Yw k.1 (Wv d)).trans k.2⟩
 have h:l (fun p:O × O=>g (p.1*sin p.2)) (Icc 0 b×ˢIcc 0 (π/2)):=G.comp (kF.mul ((Cc Wb) kS)) fun p K=>u p.1 K.1 p.2 K.2;have n:l (fun w=>∫ d in (0:O)..(π/2),g (w*sin d)) (Icc 0 b):=(by have D:=(Q2.prod Q2).uniformContinuousOn_of_continuous h;intro i m;refine Ju.mpr fun z A=>?_;obtain⟨J,B,v⟩:=Jv.mp D (z/π) (Qg A Z2);refine⟨J,B,fun w k y=>?_⟩;rw[dist_eq] at y ⊢;have F:IntervalIntegrable (fun d=>g (w*sin d)) volume 0 (π/2):=(Ii (h.comp (kP kI) fun d c=>⟨k,c⟩)) j;have E:IntervalIntegrable (fun d=>g (i*sin d)) volume 0 (π/2):=(Ii (h.comp (kP kI) fun d c=>⟨m,c⟩)) j;rw[← i5 F E];have r:=i4 (a:=(0:O)) (b:=π/2) (f:=fun d=>g (w*sin d)-g (i*sin d)) (C:=z/π) fun d c=>(by rw[Q4 j] at c;have s:d∈Icc 0 (π/2):=⟨c.1.le,c.2⟩;have L:dist (w,d) (i,d)< J:=(by rw[Jy,dist_eq,Jz,Y0 (o _)];exact y);have:=v (w,d) ⟨k,s⟩ (i,d) ⟨m,s⟩ L;rw[dist_eq] at this;exact this.le);rw[n2,Jc,Q6 j] at r;have q:π≠0:=Z2.ne';have x:z/π*(π/2)=z/2:=(by field_simp[q]);rw[x] at r;linarith);refine⟨(n.mono i0).congr fun w k=>Bg k.1,fun w k=>?_⟩;rw[Bg k.1];have r:=i4 (a:=(0:O)) (b:=π/2) (f:=fun d=>g (w*sin d)) (C:=M) fun d c=>(by rw[Q4 j] at c;rw[n2];exact H _ (u w ⟨k.1.le,k.2⟩ d ⟨c.1.le,c.2⟩));rw[n2,Jc,Q6 j] at r;linarith
lemma Hj {b a:O->O} (c:O) (L:l b (Icc 0 Aa)) (K:l a (Icc 0 Aa)) : ∀ t:O,Kb (fun x=>b x+c*a x) t=Kb b t+c*Kb a t:=by
 obtain⟨y,g,d,i,j,J,_⟩:=Kj;have E:(0:O)<=π/2:=by linarith[Z2]
 have p:∀ w∈Icc Kh Ka,K7 (fun x=>b x+c*a x) w=K7 b w+c*K7 a w:=fun w m=>by
  have k:0< w:=(by linarith[y,g,m.1]);have D:w<=Aa:=(by linarith[m.2,i,j]);rw[Bg k,Bg k,Bg k]
  have r:MapsTo (fun s=>w*sin s) (Icc 0 (π/2)) (Icc 0 Aa):=fun s B =>
   ⟨Qj k.le (Wq B.1 (by linarith[B.2,Z2])),(Yw k.le (Wv s)).trans D⟩
  have v:IntervalIntegrable (fun s=>b (w*sin s)) volume 0 (π/2):=(Ii (L.comp (kM C4) r)) E;have u:IntervalIntegrable (fun s=>a (w*sin s)) volume 0 (π/2):=(Ii (K.comp (kM C4) r)) E;rw[i6 v (u.const_mul c),i3]
 intro t;dsimp[Kb]
 by_cases hle:t<=Ka
 . simp[hle]
 . simp only[if_neg hle];push Not at hle;have q:Icc Kh Ka⊆Ioc 0 Aa:=fun w m=>⟨by linarith[y,g,m.1],by linarith[m.2,i,j]⟩;obtain⟨P,A⟩:=(Ec Q2) L;obtain⟨N,z⟩:=(Ec Q2) K;have G:=(Gq L (fun x H=>by simpa[n2] using A x H)).1.mono q;have F:=(Gq K (fun x H=>by simpa[n2] using z x H)).1.mono q;have f:∀ w∈Icc Kh Ka,(t^2-w^2)*√(t^2-w^2)≠0:=fun w m=>(by have M:0< t^2-w^2:=(by nlinarith only[hle,m.1,m.2,y,g,d]);exact J0 M.ne' (Z0 (sP M)));have h:l (fun w=>(t^2-w^2)*√(t^2-w^2)) (Icc Kh Ka):=(kC.sub (kI.pow 2)).mul (kC.sub (kI.pow 2)).sqrt;have v:IntervalIntegrable (fun w=>t*w*K7 b w/((t^2-w^2)*√(t^2-w^2))) volume Kh Ka:=(Ii (((kM kI).mul G).div h f)) d.le;have u:IntervalIntegrable (fun w=>t*w*K7 a w/((t^2-w^2)*√(t^2-w^2))) volume Kh Ka:=(Ii (((kM kI).mul F).div h f)) d.le;have n:∫ w in Kh..Ka,t*w*K7 (fun x=>b x+c*a x) w/((t^2-w^2)*√(t^2-w^2)) =∫ w in Kh..Ka,(t*w*K7 b w/((t^2-w^2)*√(t^2-w^2)) + c*(t*w*K7 a w/((t^2-w^2)*√(t^2-w^2)))):=i2 fun w m=>(by rw[u0 d.le] at m;rw[p w m];ring);rw[n,i6 v (u.const_mul c),i3];ring
set_option maxHeartbeats 800000 in
lemma H9 : ∃ L:O,0< L /\∀ {g:O->O} {M:O},0<=M ->l g (Icc 0 Aa) ->(∀ t∈Icc 0 Aa,|g t|<=M) ->(∀ t∈Icc 0 Kh,g t=0) ->(∀ w∈Icc Ka Aa,K7 g w=0) ->(∀ t∈Icc 0 Aa,Kb g t=g t) /\l (Kb g) (Icc 0 1) /\(∀ t∈Icc 0 1,|Kb g t|<=L*M) /\(∀ u∈Icc Ka 1,K7 (Kb g) u=0) /\∃ dg he:O->O,(∀ i∈Icc 0 Kd,DW (fun x=>Kb g (cos x)) (dg i) (Icc 0 Kd) i) /\(∀ i∈Icc 0 Kd,DW dg (he i) (Icc 0 Kd) i) /\l he (Icc 0 Kd) /\dg 0=0 /\(∀ i∈Icc 0 Kd,|Kb g (cos i)|<=L*M/\|dg i|<=L*M/\|he i|<=L*M):=by
 obtain⟨H,n,m,q,v,h7,j4,j2,j3,h8,Y,hy⟩:=Kj;let J:O:=min ((Hi-Kd)/2) (Kd/2);have Q:0< J:=Y6 (by linarith) (by linarith);let A:O:=Kd+J;have hh:A< Hi:=(by dsimp[A,J];linarith[Qa ((Hi-Kd)/2) (Kd/2)]);have ju:0< A:=(by dsimp[A];linarith);have q1:cos Hi=Ka:=(K9 (by linarith[Vf.2.1]:(0:O)<=1-2*V)).1;have jz:cos Kd=F7:=Wn (by linarith) (by linarith);have jo:Ka< cos A:=(by rw[← q1];exact Wd ⟨by linarith,by linarith[Y,hy,Z2]⟩ ⟨by linarith[j4,j2,j3],by linarith[h8,Y,hy,Z2]⟩ hh);let j:O:=cos A^2-Ka^2;have h5:0< j:=(by dsimp[j];nlinarith only[jo,H,n,m]);have hr:∀ i∈Ioo (-J) A,∀ w∈Icc Kh Ka,j<=cos i^2-w^2:=fun i E w r=>(by have v5:cos A<=cos i:=(by have qu:|i|<=A:=sB ⟨by dsimp[A];linarith[E.1,j4,j2],Yz E.2⟩;rw[← Real.cos_abs i];exact Wd.antitoneOn ⟨o i,by linarith[qu,hh,h8,Y,hy,Z2]⟩ ⟨ju.le,by linarith[hh,h8,Y,hy,Z2]⟩ qu);have vp:0< cos A:=(by linarith[H,n,m,jo]);dsimp[j];nlinarith only[v5,vp,r.1,r.2,H,n]);let L:O:=100/(j^3*√j)+2;have qn:0< L:=(by dsimp[L];positivity);refine⟨L,qn,fun {g M} q3 jk vk z3 qd=>?_⟩;have h9:0< Aa:=(by linarith[H,n,m,q,v]);have qe:=Gq jk vk
 have jl:∀ w∈Icc 0 Kh,K7 g w=0:=fun w r=>by
  rcases Jn r.1 with rfl | hw0
  . dsimp[K7];simp
  . rw[Bg hw0,i2 (g:=fun _=>(0:O)) fun θ qv=>by rw[u0 (by linarith[Z2])] at qv;exact z3 _ ⟨Qj hw0.le (Wq qv.1 (by linarith[qv.2,Z2])),(Yw hw0.le (Wv θ)).trans r.2⟩,i9]
 have hf:Icc Kh Ka⊆Ioc 0 Aa:=fun w r=>⟨by linarith[H,n,r.1],by linarith[r.2,q,v]⟩;have N:l (K7 g) (Icc Kh Ka):=qe.1.mono hf
 have j5:∀ {z:O},Ka< z->IntervalIntegrable (fun w=>(w/√(z^2-w^2))*K7 g w) volume Kh Ka:=fun {z} hz =>
  (Ii ((kI.div ((kC.sub (kI.pow 2)).sqrt) fun w r =>
   (sP (by dsimp only[Pi.sub_apply,Pi.pow_apply,id_eq];nlinarith only[hz,r.1,r.2,H,n,m])).ne').mul N)) m.le
 have hm:∀ {s w:O},0< s^2-w^2 ->DA (fun t=>w/√(t^2-w^2)*K7 g w) (-(s*w*K7 g w)/((s^2-w^2)*√(s^2-w^2))) s:=fun {s w} P=>by have h1:DA (fun t=>t^2-w^2) (2*s) s:=(by simpa using ((W7 s).pow 2).sub_const (w^2));have qr:=(((h1.sqrt P.ne').inv (sP P).ne').const_mul w).mul_const (K7 g w);have ja:w*(-(2*s/(2*√(s^2-w^2)))/√(s^2-w^2)^2)*K7 g w =-(s*w*K7 g w)/((s^2-w^2)*√(s^2-w^2)):=(by rw[s2 P.le];field_simp[P.ne',(sP P).ne']);have z5:(fun y=>w*(fun t=>√(t^2-w^2))⁻¹ y*K7 g w)=fun t=>w/√(t^2-w^2)*K7 g w:=(by ext t;dsimp only[Pi.inv_apply];ring);rw[z5,ja] at qr;exact qr
 have hv:∀ u∈Ioo Ka Aa,(π/2)*∫ t in (0:O)..u,g t=∫ w in Kh..Ka,(w/√(u^2-w^2))*K7 g w:=fun u Z=>by
  have vx:0< u:=(by linarith[H,n,m,Z.1]);rw[← G4 vx (jk.mono (W3 Z.2.le))];change ∫ w in (0:O)..u,(w/√(u^2-w^2))*K7 g w=∫ w in Kh..Ka,(w/√(u^2-w^2))*K7 g w
  have jr:∀ w∈Icc 0 u,w<=Kh\/Ka<=w->(w/√(u^2-w^2))*K7 g w=0:=fun w r v4=>by
   rcases v4 with h1 | h2
   . rw[jl w ⟨r.1,h1⟩,J9]
   . rw[qd w ⟨h2,l2 r.2 Z.2.le⟩,J9]
  have jn:=j5 Z.1;have q8:=Go (by linarith[H,n]) fun w r=>jr w ⟨r.1.le,by linarith[r.2,m,Z.1]⟩ (Zf r.2);have j6:=Go Z.1.le fun w r=>jr w ⟨by linarith[H,n,m,r.1],r.2⟩ (Zg r.1.le);rw[← i7 (q8.trans jn) j6,← i7 q8 jn,Ge (by linarith[H,n]) fun w r=>jr w ⟨r.1,by linarith[r.2,m,Z.1]⟩ (Zf r.2),Ge Z.1.le fun w r=>jr w ⟨by linarith[H,n,m,r.1],r.2⟩ (Zg r.1),J8,J7]
 have h6:∀ t∈Icc 0 Aa,Kb g t=g t:=fun t W=>by
  by_cases T:t<=Ka
  . dsimp[Kb];rw[if_pos T]
  .
   push Not at T
   have jp:∀ u∈Ioo Ka Aa,Kb g u=g u:=fun u Z=>by
    let qf:O:=min ((u-Ka)/2) ((Aa-u)/2);have vb:0< qf:=Y6 (by linarith[Z.1]) (by linarith[Z.2]);have hg:∀ s∈Ioo (u-qf) (u+qf),∀ w∈Icc Kh Ka,((u+Ka)/2)^2-Ka^2<=s^2-w^2:=fun s S w r=>(by have jy:(u+Ka)/2<=s:=(by dsimp[qf] at S;linarith[S.1,Qa ((u-Ka)/2) ((Aa-u)/2)]);nlinarith only[jy,r.1,r.2,H,n,m,Z.1]);have h0:0<((u+Ka)/2)^2-Ka^2:=by nlinarith only[Z.1,H,n,m]
    have jq:=Vw m.le vb (w:=fun _=>(1:O)) (F:=fun s w=>(w/√(s^2-w^2))*K7 g w) (Fs:=fun s w=>-(s*w*K7 g w)/((s^2-w^2)*√(s^2-w^2))) (M:=(π/2)*M/((((u+Ka)/2)^2-Ka^2)*√(((u+Ka)/2)^2-Ka^2))) (fun _ _=>Wy) j1 (fun s S=>((kI.div ((kC.sub (kI.pow 2)).sqrt) fun w r =>
      Z0 (sP (by dsimp only[Pi.sub_apply,Pi.pow_apply,id_eq];exact l3 h0 (hg s S w r)))).mul N).congr fun _ _=>rfl)
     ((((((kM kI).mul N).neg).div ((kC.sub (kI.pow 2)).mul (kC.sub (kI.pow 2)).sqrt) fun w r=>by have P:0< u^2-w^2:=l3 h0 (hg u ⟨by linarith,by linarith⟩ w r);dsimp only[Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,id_eq];exact J0 P.ne' (Z0 (sP P)))).congr fun _ _=>rfl)
     (fun s S w r=>by
      have jw:=e r;have hd:=hg s S w jw;have P:0< s^2-w^2:=l3 h0 hd;have hA:=qe.2 w (hf jw);have ve:|s|<=1:=sB ⟨by linarith[S.1,Qa ((u-Ka)/2) ((Aa-u)/2),H,n,m,Z.1],by linarith[S.2,Qb ((u-Ka)/2) ((Aa-u)/2),Z.2,h7]⟩;have vd:|w|<=1:=sB ⟨by linarith[jw.1,H,n],by linarith[jw.2,q,v,h7]⟩
      have jc:|-(s*w*K7 g w)|<=(π/2)*M:=by
       rw[Qo,a3,a3];have:|s| *|w|<=1:=by nlinarith only[ve,vd,o s,o w]
       nlinarith only[this,hA,o (K7 g w),Z2,q3]
      have jd:(((u+Ka)/2)^2-Ka^2)*√(((u+Ka)/2)^2-Ka^2)<=(s^2-w^2)*√(s^2-w^2):=Q9 hd (s3 hd) (s1 _) P.le;rw[Qn,Q5 (Qi P (sP P))];exact (d1 jc (Yz (Qi P (sP P)))).trans (d2 (by positivity) (Qi h0 (sP h0)) jd))
     (fun s S w r=>hm (l3 h0 (hg s S w (e r))))
    simp only[Ja] at jq;have ql:DA (fun s=>(π/2)*∫ t in (0:O)..s,g t) ((π/2)*g u) u:=(by have hi:IntervalIntegrable g volume 0 u:=(Ii (jk.mono (W3 Z.2.le))) (by linarith[H,n,m,Z.1]);have z0:ContinuousAt g u:=jk.continuousAt (Q3 (by linarith[H,n,m,Z.1]) Z.2);exact (Jq hi ((jk.mono e).stronglyMeasurableAtFilter Yt u ⟨by linarith[H,n,m,Z.1],Z.2⟩) z0).const_mul (π/2));have j7:(fun s=>(π/2)*∫ t in (0:O)..s,g t) =ᶠ[𝓝 u] fun s=>∫ w in Kh..Ka,(w/√(s^2-w^2))*K7 g w:=Qx (W0 Z.1 Z.2) fun s S=>hv s S;have hk:=(ql.congr_of_eventuallyEq j7.symm).unique jq;dsimp[Kb];rw[if_neg (Jl.mpr Z.1)];have vg:(∫ w in Kh..Ka,-(u*w*K7 g w)/((u^2-w^2)*√(u^2-w^2))) =-(∫ w in Kh..Ka,u*w*K7 g w/((u^2-w^2)*√(u^2-w^2))):=(by rw[← i8];congr 1;ext w;ring);rw[vg] at hk;have qg:π≠0:=Z2.ne';rw[show g u=(2/π)*((π/2)*g u) by field_simp[qg],hk];ring
   rcases lt_or_eq_of_le W.2 with hlt | rfl
   . exact jp t ⟨T,hlt⟩
   . have qj:l (fun s=>-(2/π)*∫ w in Kh..Ka,s*w*K7 g w/((s^2-w^2)*√(s^2-w^2))) (Icc F7 1):=(by have z8:l (fun p:O × O=>p.1*p.2*K7 g p.2/((p.1^2-p.2^2)*√(p.1^2-p.2^2))) (Icc F7 1×ˢIcc Kh Ka):=(((kF.mul kS).mul (N.comp kS fun _ hp=>hp.2)).div (((kF.pow 2).sub (kS.pow 2)).mul ((kF.pow 2).sub (kS.pow 2)).sqrt) fun p hp=>by have P:0< p.1^2-p.2^2:=(by nlinarith only[hp.1.1,hp.2.1,hp.2.2,H,n,m,q]);exact J0 P.ne' (sP P).ne').congr fun _ _=>rfl;exact kM (F9 m.le z8));have h1:Tendsto (fun s=>Kb g s) (𝓝[Iio Aa] Aa) (𝓝 (Kb g Aa)):=(by have X:Icc F7 1∈𝓝[Iio Aa] Aa:=Qv (Qw n1 (n0 (Qz v))) fun s S=>⟨S.2.le,l2 S.1.le h7.le⟩;have q9:=(qj Aa ⟨v.le,Yz h7⟩).mono_of_mem_nhdsWithin X;have qz:(fun s=>Kb g s) =ᶠ[𝓝[Iio Aa] Aa] fun s=>-(2/π)*∫ w in Kh..Ka,s*w*K7 g w/((s^2-w^2)*√(s^2-w^2)):=Qx (n0 (Qz (l1 q v))) fun s S=>(by dsimp[Kb];rw[if_neg (Jl.mpr S)]);rw[show Kb g Aa=-(2/π)*∫ w in Kh..Ka,Aa*w*K7 g w/((Aa^2-w^2)*√(Aa^2-w^2)) by dsimp[Kb];rw[if_neg (Jl.mpr (l1 q v))]];exact q9.congr' qz.symm);have h2:Tendsto (fun s=>Kb g s) (𝓝[Iio Aa] Aa) (𝓝 (g Aa)):=(by have X:Icc 0 Aa∈𝓝[Iio Aa] Aa:=Qv (Qw n1 (n0 (Qz h9))) fun s S=>⟨S.2.le,Yz S.1⟩;have qz:(fun s=>Kb g s) =ᶠ[𝓝[Iio Aa] Aa] g:=Qx (Qw n1 (n0 (Qz (l1 q v)))) fun s S=>jp s ⟨S.2,S.1⟩;exact ((jk Aa (W5.mpr h9.le)).mono_of_mem_nhdsWithin X).congr' qz.symm);exact Ys h1 h2
 have qm:∃ dg he:O->O,(∀ i∈Icc 0 Kd,DW (fun x=>Kb g (cos x)) (dg i) (Icc 0 Kd) i) /\(∀ i∈Icc 0 Kd,DW dg (he i) (Icc 0 Kd) i) /\l he (Icc 0 Kd)/\dg 0=0 /\(∀ i∈Icc 0 Kd,|Kb g (cos i)|<=L*M/\|dg i|<=L*M/\|he i|<=L*M):=by
  let F0:O->O->O:=fun i w =>
   -(2/π)*(cos i*w*K7 g w/((cos i^2-w^2)*√(cos i^2-w^2)))
  let F1:O->O->O:=fun i w =>
   -(2/π)*(sin i*(2*cos i^2+w^2)*w*K7 g w/((cos i^2-w^2)^2*√(cos i^2-w^2)))
  let F2:O->O->O:=fun i w =>
   -(2/π)*(((cos i*(2*cos i^2+w^2)-4*sin i^2*cos i)*(cos i^2-w^2) + 5*cos i*sin i^2*(2*cos i^2+w^2))*w*K7 g w/((cos i^2-w^2)^3*√(cos i^2-w^2)))
  let dg:O->O:=fun i=>∫ w in Kh..Ka,F1 i w;let he:O->O:=fun i=>∫ w in Kh..Ka,F2 i w
  have G:∀ i∈Ioo (-J) A,∀ w∈Icc Kh Ka,0< cos i^2-w^2:=fun i E w r =>
   l3 h5 (hr i E w r)
  have hl:∀ i∈Ioo (-J) A,∀ w∈Icc Kh Ka,
    |F0 i w|<=(10/(j*√j))*M/\|F1 i w|<=(10/(j^2*√j))*M/\|F2 i w|<=(50/(j^3*√j))*M:=fun i E w r=>by
   let c:=cos i;let s:=sin i;let d:=c^2-w^2;let p:=-(2/π)*K7 g w;have hd:j<=d:=hr i E w r;have P:0< d:=G i E w r;have qk:|c|<=1:=Ww i;have jy:|s|<=1:=Wx i;have ji:|w|<=1:=sB ⟨by linarith[r.1,H,n],by linarith[r.2,q,v,h7]⟩;have va:|p|<=M:=(by dsimp[p];rw[a3,Qo,Q5 (Qg two_pos Z2)];have:=d3 (qe.2 w (hf r)) (Qg two_pos Z2).le;have h1:2/π*(π/2*M)=M:=(by field_simp[Z2.ne']);linarith only[this,h1]);have qt:c^2<=1:=(by have:=Wt i;nlinarith[q0 s]);have qp:s^2<=1:=(by have:=Wt i;nlinarith[q0 c]);have vc:w^2<=1:=(by have:=sA ji;nlinarith only[this.1,this.2]);have hc:0<=2*c^2+w^2/\2*c^2+w^2<=3:=⟨by positivity,by linarith only[qt,vc]⟩
   have vl:∀ k:ℕ,j^k*√j<=d^k*√d:=fun k =>
    Q9 (Ql h5.le hd k) (s3 hd) (s1 _) (Qk P k).le
   have jj:∀ {K x:O} (k:ℕ),0<=K->|x|<=K->|p*x/(d^k*√d)|<=(K/(j^k*√j))*M:=fun {K x} k hK hx=>(by have vf:=Qi (Qk P k) (sP P);rw[Qn,Q5 vf,a3];have hn:|p| *|x|<=K*M:=(by nlinarith only[va,hx,hK,q3,o p,o x]);have T:=(d1 hn vf.le).trans (d2 (by positivity) (Qi (Qk h5 k) (sP h5)) (vl k));rwa[show K*M/(j^k*√j)=K/(j^k*√j)*M by ring] at T);refine⟨?_,?_,?_⟩
   . rw[show F0 i w=p*(c*w)/(d^1*√d) by dsimp[F0,p,c,d];ring]
     simpa only[pow_one] using jj 1 (by norm_num:(0:O)<=10) (by rw[a3];nlinarith only[qk,ji,o c,o w])
   . rw[show F1 i w=p*(s*(2*c^2+w^2)*w)/(d^2*√d) by dsimp[F1,p,c,s,d];ring]
     exact jj 2 (by norm_num:(0:O)<=10) (by
      rw[a3,a3,Q6 hc.1];have:|s| *(2*c^2+w^2)<=3:=by nlinarith only[jy,hc.1,hc.2,o s]
      nlinarith only[this,ji,o w])
   . rw[show F2 i w=p*(((c*(2*c^2+w^2)-4*s^2*c)*d+5*c*s^2*(2*c^2+w^2))*w)/(d^3*√d) by dsimp[F2,p,c,s,d];ring]
     refine jj 3 (by norm_num:(0:O)<=50) ?_
     rw[a3];have qx:|d|<=1:=by rw[Q5 P];dsimp[d];linarith only[qt,q0 w]
     have vz:|(c*(2*c^2+w^2)-4*s^2*c)*d|<=10:=by
      rw[a3];have ha:|c*(2*c^2+w^2)-4*s^2*c|<=7:=(Qm _ _).trans (by
       rw[a3,Q6 hc.1,a3,a3,Q5 (by norm_num:(0:O)<4),Q6 (q0 s)];have h4:4*s^2*|c|<=4:=(by nlinarith only[qp,qk,o c,q0 s]);nlinarith only[qk,hc.1,hc.2,h4,o c])
      nlinarith only[ha,qx,o d]
     have vy:|5*c*s^2*(2*c^2+w^2)|<=15:=(by rw[a3,a3,a3,Q5 (by norm_num:(0:O)<5),Q6 (q0 s),Q6 hc.1];have h1:5*|c| *s^2<=5:=(by nlinarith only[qk,qp,o c,q0 s]);nlinarith only[h1,hc.1,hc.2]);have:=(a4 _ _).trans (Q8 vz vy);nlinarith only[this,ji,o w]
  have js:∀ i∈Ioo (-J) A,∀ w∈Ioo Kh Ka,DA (fun x=>F0 x w) (F1 i w) i/\DA (fun x=>F1 x w) (F2 i w) i:=fun i E w r=>by
   have jw:=e r;have P:=G i E w jw;have jm:0<√(cos i^2-w^2):=sP P;have qq:√(cos i^2-w^2)^2=cos i^2-w^2:=s2 P.le;have j8:DA (fun x=>cos x^2-w^2) (-2*cos i*sin i) i:=(by have h:=((W8 i).pow 2).sub_const (w^2);rw[show (↑(2:ℕ):O)*cos i^(2-1)*(-sin i)=-2*cos i*sin i by norm_num] at h;exact h);have jb:DA (fun x=>√(cos x^2-w^2)) (-cos i*sin i/√(cos i^2-w^2)) i:=(by have h:=j8.sqrt P.ne';exact (show (-2*cos i*sin i)/(2*√(cos i^2-w^2))=-cos i*sin i/√(cos i^2-w^2) by ring)▸h);refine⟨?_,?_⟩
   . have jc:=((W8 i).mul_const w).mul_const (K7 g w);have jd:=j8.mul jb;have hq:=(jc.div jd (J0 P.ne' jm.ne')).const_mul (-(2/π));have ja:-(2/π)*(((-sin i*w*K7 g w)*((cos i^2-w^2)*√(cos i^2-w^2)) - cos i*w*K7 g w*((-2*cos i*sin i)*√(cos i^2-w^2) + (cos i^2-w^2)*(-cos i*sin i/√(cos i^2-w^2)))) / ((cos i^2-w^2)*√(cos i^2-w^2))^2)=F1 i w:=(by dsimp[F1];field_simp[P.ne',jm.ne',Z2.ne'];rw[qq];ring);exact ja▸hq
   . have jc:DA (fun x=>sin x*(2*cos x^2+w^2)*w*K7 g w) ((cos i*(2*cos i^2+w^2)-4*sin i^2*cos i)*w*K7 g w) i:=(by have h1:DA (fun x=>2*cos x^2+w^2) (-4*cos i*sin i) i:=(by have h:=(((W8 i).pow 2).const_mul 2).add_const (w^2);rw[show 2*((↑(2:ℕ):O)*cos i^(2-1)*(-sin i))=-4*cos i*sin i by norm_num;ring] at h;exact h);have h2:=(((W9 i).mul h1).mul_const w).mul_const (K7 g w);rw[show (cos i*(2*cos i^2+w^2)+sin i*(-4*cos i*sin i))*w*K7 g w =(cos i*(2*cos i^2+w^2)-4*sin i^2*cos i)*w*K7 g w by ring] at h2;exact h2);have jd:=(j8.pow 2).mul jb;have hq:=(jc.div jd (J0 (Z0 (Qk P 2)) jm.ne')).const_mul (-(2/π));have ja:-(2/π)*(((cos i*(2*cos i^2+w^2)-4*sin i^2*cos i)*w*K7 g w * ((cos i^2-w^2)^2*√(cos i^2-w^2)) - sin i*(2*cos i^2+w^2)*w*K7 g w * ((2:ℕ)*(cos i^2-w^2)^(2-1)*(-2*cos i*sin i)*√(cos i^2-w^2) + (cos i^2-w^2)^2*(-cos i*sin i/√(cos i^2-w^2)))) / ((cos i^2-w^2)^2*√(cos i^2-w^2))^2)=F2 i w:=(by dsimp[F2];simp only[pow_one];field_simp[P.ne',jm.ne',Z2.ne'];rw[qq];ring);exact ja▸hq
  have hb:∀ i∈Ioo (-J) A,l (F0 i) (Icc Kh Ka)/\l (F1 i) (Icc Kh Ka)/\l (F2 i) (Icc Kh Ka):=fun i E=>(by have cD:l (fun w=>cos i^2-w^2) (Icc Kh Ka):=kC.sub (kI.pow 2);refine⟨kM ((((kM kI).mul N).div (cD.mul cD.sqrt) fun w r=>J0 (Z0 (G i E w r)) (Z0 (sP (G i E w r))))),kM (((((kM (kC.add (kI.pow 2))).mul kI).mul N).div ((cD.pow 2).mul cD.sqrt) fun w r=>J0 (Z0 (Qk (G i E w r) 2)) (Z0 (sP (G i E w r))))),kM (((((((kM (kC.add (kI.pow 2))).sub kC).mul cD).add (kM (kC.add (kI.pow 2)))).mul kI).mul N).div ((cD.pow 3).mul cD.sqrt) fun w r=>J0 (Z0 (Qk (G i E w r) 3)) (Z0 (sP (G i E w r))))⟩);have U:∀ i∈Icc 0 Kd,Kb g (cos i)=∫ w in Kh..Ka,F0 i w:=fun i E=>by have z4:Ka< cos i:=(by have h1:cos Kd<=cos i:=Wd.antitoneOn ⟨E.1,by linarith[E.2,j3,h8,Y,hy,Z2]⟩ ⟨by linarith[j4,j2],by linarith[j3,h8,Y,hy,Z2]⟩ E.2;linarith[jz,q]);dsimp[Kb,F0];rw[if_neg (Jl.mpr z4),← i3]
  have v1:∀ i∈Icc 0 Kd,DA (fun x=>∫ w in Kh..Ka,F0 x w) (dg i) i:=fun i E=>by
   let jh:=min (i+J) (A-i);have q6:0< jh:=Y6 (by linarith[E.1,Q]) (by dsimp[A];linarith[E.2,Q])
   have hj:Ioo (i-jh) (i+jh)⊆Ioo (-J) A:=fun x hx =>
    ⟨by linarith[hx.1,Qa (i+J) (A-i)],by linarith[hx.2,Qb (i+J) (A-i)]⟩
   have h:=Vw m.le q6 (w:=fun _=>(1:O)) (F:=F0) (Fs:=F1) (M:=(10/(j^2*√j))*M) (fun _ _=>Wy) j1 (fun x hx=>(hb x (hj hx)).1) (hb i ⟨by linarith[E.1,Q],by dsimp[A];linarith[E.2,Q]⟩).2.1 (fun x hx w r=>(hl x (hj hx) w (e r)).2.1) (fun x hx w r=>(js x (hj hx) w r).1);simpa only[Ja,dg] using h
  have v0:∀ i∈Icc 0 Kd,DA dg (he i) i:=fun i E=>by
   let jh:=min (i+J) (A-i);have q6:0< jh:=Y6 (by linarith[E.1,Q]) (by dsimp[A];linarith[E.2,Q])
   have hj:Ioo (i-jh) (i+jh)⊆Ioo (-J) A:=fun x hx =>
    ⟨by linarith[hx.1,Qa (i+J) (A-i)],by linarith[hx.2,Qb (i+J) (A-i)]⟩
   have h:=Vw m.le q6 (w:=fun _=>(1:O)) (F:=F1) (Fs:=F2) (M:=(50/(j^3*√j))*M) (fun _ _=>Wy) j1 (fun x hx=>(hb x (hj hx)).2.1) (hb i ⟨by linarith[E.1,Q],by dsimp[A];linarith[E.2,Q]⟩).2.2 (fun x hx w r=>(hl x (hj hx) w (e r)).2.2) (fun x hx w r=>(js x (hj hx) w r).2);simpa only[Ja,dg,he] using h
  have qi:l he (Icc 0 Kd):=by
   have v8:l (fun p:O × O=>F2 p.1 p.2) (Icc 0 Kd×ˢIcc Kh Ka):=by
    have cC:l (fun p:O × O=>cos p.1) (Icc 0 Kd×ˢIcc Kh Ka):=(Cc Wa) kF;have cS:l (fun p:O × O=>sin p.1) (Icc 0 Kd×ˢIcc Kh Ka):=(Cc Wb) kF;have cD:l (fun p:O × O=>cos p.1^2-p.2^2) (Icc 0 Kd×ˢIcc Kh Ka):=(cC.pow 2).sub (kS.pow 2);have cA:l (fun p:O × O=>K7 g p.2) (Icc 0 Kd×ˢIcc Kh Ka):=N.comp kS fun _ hp=>hp.2;have c2:=(kC (c:=(2:O)).mul (cC.pow 2)).add (kS.pow 2);have vt:=(((((cC.mul c2).sub ((kC (c:=(4:O)).mul (cS.pow 2)).mul cC)).mul cD).add (((kC (c:=(5:O)).mul cC).mul (cS.pow 2)).mul c2)).mul kS).mul cA
    have cQ:=vt.div ((cD.pow 3).mul cD.sqrt) fun p hp =>
     J0 (Qk (G p.1 ⟨by linarith[hp.1.1,Q],by dsimp[A];linarith[hp.1.2,Q]⟩ p.2 hp.2) 3).ne' (sP (G p.1 ⟨by linarith[hp.1.1,Q],by dsimp[A];linarith[hp.1.2,Q]⟩ p.2 hp.2)).ne'
    exact (kM cQ).congr fun _ _=>rfl
   exact F9 m.le v8
  have je:j<=1:=(by dsimp[j];nlinarith only[Wt A,q0 (sin A),q0 Ka]);have q5:Ka-Kh<=1:=(by linarith[H,n,m,q,v,h7]);refine⟨dg,he,fun i E=>(Dw (v1 i E)).congr (fun x hx=>U x hx) (U i E),fun i E=>(Dw (v0 i E)),qi,by dsimp[dg,F1];simp[sin_zero],fun i E=>?_⟩;have q4:i∈Ioo (-J) A:=⟨by linarith[E.1,Q],by dsimp[A];linarith[E.2,Q]⟩;have j9:∀ (F:O->O) (K:O),0<=K->(∀ w∈Icc Kh Ka,|F w|<=K)->|∫ w in Kh..Ka,F w|<=K:=fun F K hK hF=>(by have h:=i4 (a:=Kh) (b:=Ka) (f:=F) (C:=K) fun w r=>(by rw[Q4 m.le] at r;rw[n2];exact hF w ⟨r.1.le,r.2⟩);rw[n2,Q5 (sQ m)] at h;nlinarith only[h,hK,q5]);have q7:∀ {c:O} {k:ℕ},0<=c->c<=100->j^3<=j^k->c/(j^k*√j)<=L:=fun {c k} q9 v6 z6=>(by have h2:c/(j^k*√j)<=c/(j^3*√j):=d2 q9 (by positivity) (d4 z6 (s1 _));have h3:c/(j^3*√j)<=100/(j^3*√j):=d1 v6 (by positivity);dsimp[L];linarith only[h2,h3]);refine⟨by rw[U i E];exact (j9 (F0 i) ((10/(j*√j))*M) (by positivity) fun w r=>(hl i q4 w r).1).trans (d4 (by simpa only[pow_one] using q7 (k:=1) (by norm_num) (by norm_num) (by nlinarith only[h5,je,q0 j])) q3),(j9 (F1 i) ((10/(j^2*√j))*M) (by positivity) fun w r=>(hl i q4 w r).2.1).trans (d4 (q7 (k:=2) (by norm_num) (by norm_num) (by nlinarith only[h5,je,q0 j])) q3),(j9 (F2 i) ((50/(j^3*√j))*M) (by positivity) fun w r=>(hl i q4 w r).2.2).trans (d4 (q7 (k:=3) (by norm_num) (by norm_num) Qe) q3)⟩
 obtain⟨dg,he,vn,vo,v2,vm,jt⟩:=qm
 have R:l (Kb g) (Icc 0 1):=by
  have jx:l (Kb g) (Icc F7 1):=by
   have vh:MapsTo arccos (Icc F7 1) (Icc 0 Kd):=fun t W =>
    ⟨Wi t,by dsimp[Kd];exact Wj W.1⟩
   have v3:=(show l (fun x=>Kb g (cos x)) (Icc 0 Kd) from fun i E=>(vn i E).continuousWithinAt).comp C5 vh;exact v3.congr fun t W=>by dsimp only[Function.comp_apply];rw[Wn (by linarith[W.1,H,n,m,q]) W.2]
  intro t W
  by_cases hlt:t< Aa
  . have X:Icc 0 Aa∈𝓝[Icc 0 1] t:=Qv (Qw n1 (n0 (Qy hlt))) fun s S=>⟨S.1.1,Yz S.2⟩;exact ((jk t ⟨W.1,Yz hlt⟩).congr (fun s S=>h6 s S) (h6 t ⟨W.1,Yz hlt⟩)).mono_of_mem_nhdsWithin X
  . push Not at hlt;have X:Icc F7 1∈𝓝[Icc 0 1] t:=Qv (Qw n1 (n0 (Qz (l3 v hlt)))) fun s S=>⟨S.2.le,S.1.2⟩;exact (jx t ⟨l2 v.le hlt,W.2⟩).mono_of_mem_nhdsWithin X
 have ho:∀ t∈Icc 0 1,|Kb g t|<=L*M:=fun t W=>by
  by_cases T:t<=Aa
  . rw[h6 t ⟨W.1,T⟩];have h1:(1:O)<=L:=(by dsimp[L];linarith[show 0<100/(j^3*√j) by positivity]);exact (vk t ⟨W.1,T⟩).trans (by nlinarith only[h1,q3])
  . push Not at T;have E:arccos t∈Icc 0 Kd:=⟨Wi t,by dsimp[Kd];exact Wj (by linarith[v])⟩;have h:=(jt (arccos t) E).1;rwa[Wn (by linarith[W.1]) W.2] at h
 have jf:∀ u∈Icc Ka 1,K7 (Kb g) u=0:=by
  have D:∀ w∈Icc 0 Aa,K7 (Kb g) w=K7 g w:=fun w r=>(by dsimp[K7];exact i2 fun t W=>by rw[u0 r.1] at W;rw[h6 t ⟨W.1,l2 W.2 r.2⟩]);have jg:=Gq R ho
  have q2:∀ z∈Icc F7 1,(π/2)*∫ t in (0:O)..z,Kb g t=∫ w in Kh..Ka,(w/√(z^2-w^2))*K7 g w:=fun z hz=>by
   have z2:IntervalIntegrable (Kb g) volume 0 F7:=(Ii (R.mono (W3 (by linarith[v,h7])))) (by linarith[H,n,m,q]);have z1:IntervalIntegrable (Kb g) volume F7 z:=(Ii (R.mono fun t W=>⟨by linarith[W.1,H,n,m,q],l2 W.2 hz.2⟩)) hz.1;rw[← i7 z2 z1,mul_add];have vw:(π/2)*∫ t in (0:O)..F7,Kb g t=∫ w in Kh..Ka,(w/√(F7^2-w^2))*K7 g w:=by have z7:∫ t in (0:O)..F7,Kb g t=∫ t in (0:O)..F7,g t:=i2 fun t W=>(by rw[u0 (by linarith[H,n,m,q])] at W;exact h6 t ⟨W.1,by linarith[W.2,v]⟩);rw[z7,hv F7 ⟨q,v⟩]
   have vv:(π/2)*∫ t in F7..z,Kb g t =(∫ w in Kh..Ka,(w/√(z^2-w^2))*K7 g w) - ∫ w in Kh..Ka,(w/√(F7^2-w^2))*K7 g w:=by
    let K:O->O->O:=fun t w=>-(t*w*K7 g w)/((t^2-w^2)*√(t^2-w^2));have v7:∀ t∈Icc F7 z,(π/2)*Kb g t=∫ w in Kh..Ka,K t w:=fun t W=>(by dsimp[Kb,K];rw[if_neg (Jl.mpr (l3 q W.1)),← mul_assoc,← i3];refine i2 fun w _=>?_;field_simp[Z2.ne']);have vr:l (fun p:O × O=>K p.1 p.2) (Icc F7 z×ˢIcc Kh Ka):=(by have hd:∀ p∈Icc F7 z×ˢIcc Kh Ka,0< p.1^2-p.2^2:=fun p hp=>(by nlinarith only[hp.1.1,hp.2.1,hp.2.2,H,n,m,q]);exact (((kF.mul kS).mul (N.comp kS fun _ hp=>hp.2)).neg).div (((kF.pow 2).sub (kS.pow 2)).mul ((kF.pow 2).sub (kS.pow 2)).sqrt) fun p hp=>J0 (Z0 (hd p hp)) (Z0 (sP (hd p hp))));rw[← i3,i2 fun t W=>v7 t (by rwa[u0 hz.1] at W)];have qw:∫ t in F7..z,∫ w in Kh..Ka,K t w=∫ w in Kh..Ka,∫ t in F7..z,K t w:=(by have qy:Integrable (Function.uncurry K) ((volume.restrict (Ioc F7 z)).prod (volume.restrict (Ioc Kh Ka))):=(by rw[MeasureTheory.Measure.prod_restrict];exact (vr.integrableOn_compact (Q2.prod Q2)).mono_set (prod_mono i0 i0));simp_rw[i1 hz.1,i1 m.le];exact Yl (f:=K) qy);rw[qw]
    have qh:∀ w∈Icc Kh Ka,∫ t in F7..z,K t w=(w/√(z^2-w^2))*K7 g w-(w/√(F7^2-w^2))*K7 g w:=fun w r =>
     Jp (f:=fun t=>(w/√(t^2-w^2))*K7 g w) (fun t W=>hm (by rw[u0 hz.1] at W;nlinarith only[W.1,r.1,r.2,H,n,m,q])) ((Ii (vr.comp (kI.prodMk kC) fun t W=>⟨W,r⟩)) hz.1)
    rw[i2 fun w r=>qh w (by rwa[u0 m.le] at r),i5 (j5 (l3 q hz.1)) (j5 q)]
   linarith
  let B:O->O:=fun w=>if w<=Ka then 0 else K7 (Kb g) w
  have qb:l B (Icc 0 1):=fun w r=>by
   by_cases hlt:w< Aa
   .
    have X:Iio Aa∈𝓝[Icc 0 1] w:=n0 (Qy hlt)
    have jv:B =ᶠ[𝓝[Icc 0 1] w] fun _=>(0:O):=
     Qx (Qw n1 X) fun s S=>by
      dsimp[B];split_ifs with jy
      . rfl
      . push Not at jy;rw[D s ⟨S.1.1,Yz S.2⟩,qd s ⟨jy.le,Yz S.2⟩]
    have qa:B w=0:=by
     dsimp[B];split_ifs with ji
     . rfl
     . push Not at ji;rw[D w ⟨r.1,Yz hlt⟩,qd w ⟨ji.le,Yz hlt⟩]
    exact Jr.congr_of_eventuallyEq jv qa
   . push Not at hlt;have X:Ioc 0 1∈𝓝[Icc 0 1] w:=Qv (Qw n1 (n0 (Qz (by linarith[h9,hlt]:0< w)))) fun s S=>⟨S.2,S.1.2⟩;have j7:B =ᶠ[𝓝[Icc 0 1] w] K7 (Kb g):=Qx (n0 (Qz (by linarith[q,v,hlt]:Ka< w))) fun s S=>(by dsimp[B];rw[if_neg (Jl.mpr S)]);have qa:B w=K7 (Kb g) w:=(by dsimp[B];rw[if_neg (Jl.mpr (by linarith[q,v,hlt]))]);exact ((jg.1 w ⟨by linarith[h9,hlt],r.2⟩).mono_of_mem_nhdsWithin X).congr_of_eventuallyEq j7 qa
  have qc:∀ u∈Ioc 0 1,∫ w in (0:O)..u,w*B w/√(u^2-w^2)=0:=fun u Z=>by
   by_cases T:u<=F7
   .
    rw[i2 (g:=fun _=>(0:O)) fun w r=>by
     rw[u0 Z.1.le] at r
     have qa:B w=0:=by
      dsimp[B];split_ifs with h1
      . rfl
      . push Not at h1;rw[D w ⟨r.1,by linarith[r.2,T,v]⟩,qd w ⟨h1.le,by linarith[r.2,T,v]⟩]
     simp[qa],i9]
   .
    push Not at T;have qs:=G4 Z.1 (R.mono (W3 Z.2));rw[q2 u ⟨T.le,Z.2⟩] at qs
    have vu:(∫ w in (0:O)..u,(w/√(u^2-w^2))*K7 (Kb g) w) =(∫ w in Kh..Ka,(w/√(u^2-w^2))*K7 g w)+∫ w in (0:O)..u,w*B w/√(u^2-w^2):=by
     have vs:IntervalIntegrable (fun w=>(w/√(u^2-w^2))*K7 (Kb g) w) volume 0 Kh:=Go (by linarith[H,n]) fun w r=>by rw[D w ⟨r.1.le,by linarith[r.2,m,q,v]⟩,jl w ⟨r.1.le,r.2⟩,J9]
     have vq:IntervalIntegrable (fun w=>(w/√(u^2-w^2))*K7 (Kb g) w) volume Kh Ka:=(Ii (((kI.div ((kC (c:=u^2).sub (kI.pow 2)).sqrt) fun w r =>
       (sP (by dsimp only[Pi.sub_apply,Pi.pow_apply,id_eq];nlinarith only[T,r.1,r.2,H,n,m,q])).ne').mul N).congr
       fun w r=>by dsimp only[Pi.mul_apply,Pi.div_apply,Pi.sub_apply,Pi.pow_apply,id_eq];rw[D w ⟨by linarith[H,n,r.1],by linarith[r.2,q,v]⟩])) m.le
     have j6:IntervalIntegrable (fun w=>(w/√(u^2-w^2))*K7 (Kb g) w) volume Ka u:=(Fa (by linarith[H,n,m]) (by linarith[T,q]) Z.1 (kI.mul (jg.1.mono fun w r=>⟨by linarith[H,n,m,r.1],l2 r.2 Z.2⟩))).congr fun w _=>(by dsimp only[Pi.mul_apply,id_eq];ring);have vj:IntervalIntegrable (fun w=>w*B w/√(u^2-w^2)) volume 0 Ka:=Go (by linarith[H,n,m]) fun w r=>(by dsimp[B];rw[if_pos r.2];simp);have vi:IntervalIntegrable (fun w=>w*B w/√(u^2-w^2)) volume Ka u:=j6.congr_ae ((ib m3).mpr (Jt fun w r=>by rw[Q4 (by linarith[T,q])] at r;dsimp[B];rw[if_neg (Jl.mpr r.1)];ring));have v9:∫ w in (0:O)..u,w*B w/√(u^2-w^2)=∫ w in Ka..u,(w/√(u^2-w^2))*K7 (Kb g) w:=(by rw[← i7 vj vi,Ge (a:=0) (b:=Ka) (by linarith[H,n,m]) fun w r=>by dsimp[B];rw[if_pos r.2];simp,J8,i1 (by linarith[T,q]),i1 (by linarith[T,q])];exact n3 Q1 fun w r=>by dsimp[B];rw[if_neg (Jl.mpr r.1)];ring);have qo:∫ w in (0:O)..Ka,(w/√(u^2-w^2))*K7 (Kb g) w=∫ w in Kh..Ka,(w/√(u^2-w^2))*K7 g w:=(by rw[← i7 vs vq,Ge (a:=0) (b:=Kh) (by linarith[H,n]) fun w r=>by rw[D w ⟨r.1,by linarith[r.2,m,q,v]⟩,jl w r,J9],J8];exact i2 fun w r=>by rw[u0 m.le] at r;rw[D w ⟨by linarith[H,n,r.1],by linarith[r.2,q,v]⟩]);rw[← i7 (vs.trans vq) j6,qo,v9]
    change (∫ w in (0:O)..u,(w/√(u^2-w^2))*K7 (Kb g) w)=∫ w in Kh..Ka,(w/√(u^2-w^2))*K7 g w at qs;linarith
  have z9:=Hk Wz qb qc;intro u Z
  rcases Jn Z.1 with rfl | hlt
  . rw[D Ka ⟨by linarith[H,n,m],by linarith[q,v]⟩,qd Ka ⟨Qe,by linarith[q,v]⟩]
  . have:=z9 u ⟨by linarith[H,n,m,hlt],Z.2⟩;dsimp[B] at this;rwa[if_neg (Jl.mpr hlt)] at this
 exact⟨h6,R,ho,jf,dg,he,vn,vo,v2,vm,jt⟩
set_option maxHeartbeats 800000 in
lemma M5 : ∃ (P:Vi V) (S:Dg P) (Sn:Dg P.neg) (h9 h5 jz jk qp q7:O->O),(∃ zn∈Ioo (1-2*V) (1-V),P.h0 zn≠0) /\(∀ d∈Icc Vx (π/2),Vz P S (Kq P S.y d*cos d)=Kq P S.y d*sin d /\Vz P S (-Kq P.neg Sn.y d*cos d)=Kq P.neg Sn.y d*sin d) /\(∀ s∈Ico Vo 1,(∫ ξ in (-S.x s)..(S.y s),√(Vz P S ξ^2-Vl P s ξ^2))=(π/2)*xo s /\(∫ ξ in (-S.x s)..(S.y s),Vl P s ξ/√(Vz P S ξ^2-Vl P s ξ^2))=0) /\(∀ s∈Ve,|S.x s-xo s|<=1/10^5/\|S.y s-xo s|<=1/10^5 /\
    |S.dx s-Vr s|<=1/10^5/\|S.dy s-Vr s|<=1/10^5 /\
    Sn.y s=S.x s/\Sn.dy s=S.dx s) /\
   P.Bounded (min (1/10^5) (V/16)) /\
   (∀ d∈Icc Vx (π/2),DW (Kq P S.y) (A7 P S.y S.dy d) (Icc Vx (π/2)) d /\DW (A7 P S.y S.dy) (Kl P S.y S.dy S.ddy d) (Icc Vx (π/2)) d /\DW (Kq P.neg Sn.y) (A7 P.neg Sn.y Sn.dy d) (Icc Vx (π/2)) d /\DW (A7 P.neg Sn.y Sn.dy) (Kl P.neg Sn.y Sn.dy Sn.ddy d) (Icc Vx (π/2)) d /\
    |Kq P S.y d-1|<=1/10^6/\|A7 P S.y S.dy d|<=1/10^6/\|Kl P S.y S.dy S.ddy d|<=1/10^6 /\
    |Kq P.neg Sn.y d-1|<=1/10^6/\|A7 P.neg Sn.y Sn.dy d|<=1/10^6/\|Kl P.neg Sn.y Sn.dy Sn.ddy d|<=1/10^6) /\
   l (Kl P S.y S.dy S.ddy) (Icc Vx (π/2)) /\
   l (Kl P.neg Sn.y Sn.dy Sn.ddy) (Icc Vx (π/2)) /\
   (∀ d∈Icc D3 (π/2),Kq P S.y d=1/\A7 P S.y S.dy d=0/\Kq P.neg Sn.y d=1/\A7 P.neg Sn.y Sn.dy d=0) /\
   (∀ d∈Icc 0 (π/2),DW h9 (jz d) (Icc 0 (π/2)) d /\DW jz (jk d) (Icc 0 (π/2)) d /\
    |h9 d-2|<=1/10^5/\|jz d|<=1/10^5/\|jk d|<=1/10^5) /\
   l jk (Icc 0 (π/2))/\jz 0=0 /\
   (∀ d∈Icc Vx (π/2),h9 d=Kq P S.y d^2+Kq P.neg Sn.y d^2) /\
   (∀ u∈Icc Ka 1,∫ t in (0:O)..u,(h9 (arccos t)-2)/√(u^2-t^2)=0) /\
   (∀ d∈Icc 0 Kd,DW h5 (qp d) (Icc 0 Kd) d /\DW qp (q7 d) (Icc 0 Kd) d /\
    |h5 d|<=1/10^6/\|qp d|<=1/10^6/\|q7 d|<=1/10^6) /\
   l q7 (Icc 0 Kd)/\qp 0=0 /\
   l h5 (Icc 0 (π/2)) /\
   (∀ d∈Icc Vx (π/2),h5 d=(A7 P S.y S.dy d-A7 P.neg Sn.y Sn.dy d)*sin d + (Kq P S.y d-Kq P.neg Sn.y d)*cos d) /\
   (∀ u∈Icc Ka 1,∫ t in (0:O)..u,h5 (arccos t)/√(u^2-t^2)=0) /\
   (∫ d in (0:O)..(π/2),h5 d)=0 /\
   Kq P S.y Vx*cos Vx=S.y Vo/\Kq P.neg Sn.y Vx*cos Vx=S.x Vo:=by
 obtain⟨jj,qc,qd,k9,ka,qr,he,j3,jr,jq,jp,v0⟩:=Kj;obtain⟨ho,W,j9,vm,qg,q1,q3,hl,jh⟩:=M6;obtain⟨T,q5,q4⟩:=H9;obtain⟨h8,hj,qt,hx⟩:=Vi.family_bounds Vf.1;let ε:O:=min (ho/(2*h8)) (min (V/(32*h8)) (1/(10^13*(W+1)*(T+1)*h8)));have hi:0<ε:=Y6 (Qg j9 (by linarith)) (Y6 (Qg Vf.1 (by linarith)) (Qg Wz (by positivity)));let η:O:=ε*h8;have hk:0<η:=Qi hi hj;have A:η<=ho:=(by have h:=Qa (ho/(2*h8)) (min (V/(32*h8)) (1/(10^13*(W+1)*(T+1)*h8)));have h1:=d4 h hj.le;have ji:ho/(2*h8)*h8=ho/2:=(by field_simp[hj.ne']);dsimp[η,ε];linarith only[h1,ji,j9]);have jg:η<=V/16:=(by have h:ε<=V/(32*h8):=l2 (Qb _ _) (Qa _ _);have h1:=d4 h hj.le;have ji:V/(32*h8)*h8=V/32:=(by field_simp[hj.ne']);dsimp[η];linarith only[h1,ji,Vf.1]);have ql:η*(W+1)*(T+1)<=1/10^13:=(by have h:ε<=1/(10^13*(W+1)*(T+1)*h8):=l2 (Qb _ _) (Qb _ _);have h1:=d4 h (by positivity:0<=h8*(W+1)*(T+1));have ji:1/(10^13*(W+1)*(T+1)*h8)*(h8*(W+1)*(T+1))=1/10^13:=(by field_simp[hj.ne',Z0 (by linarith:0< W+1),Z0 (by linarith:0< T+1)]);have zr:η*(W+1)*(T+1)=ε*(h8*(W+1)*(T+1)):=(by dsimp[η];ring);rw[zr];linarith only[h1,ji]);let M:O:=(W+1)*η;have R:0< M:=Qi (by linarith) hk;have hg:M*(T+1)<=1/10^13:=(by rw[show M*(T+1)=η*(W+1)*(T+1) by dsimp[M];ring];exact ql);have G:M<=1/10^13:=(by nlinarith only[hg,R,q5]);have h6:η<=M:=(by dsimp[M];nlinarith only[qg,hk]);let z:O->Vi V:=fun g=>Vi.family Vf.1 ε g;have U:∀ g:O,(z g).Bounded η:=fun g=>(by have h:=qt ε g;rwa[Q5 hi] at h);let H:∀ g:O,Dg (z g):=fun g=>q1 (z g) ((U g).mono A);let E:∀ g:O,Dg (z g).neg:=fun g=>q1 (z g).neg (Vi.bounded_neg ((U g).mono A));let Rf:O->O->O:=fun g=>Kq (z g) (H g).y;let Z:O->O->O:=fun g=>A7 (z g) (H g).y (H g).dy;let rf:O->O->O:=fun g=>Kq (z g).neg (E g).y;let X:O->O->O:=fun g=>A7 (z g).neg (E g).y (E g).dy;let q6:O->O->O:=fun g t=>Rf g (arccos t)^2+rf g (arccos t)^2-2;let hf:O->O->O:=fun g t=>(Z g (arccos t)-X g (arccos t))*sin (arccos t)+(Rf g (arccos t)-rf g (arccos t))*t
 have hh:∀ g:O,∀ s∈Ve,|(H g).x s-xo s|<=M/\|(H g).y s-xo s|<=M /\
   |(H g).dx s-Vr s|<=M/\|(H g).dy s-Vr s|<=M /\
   |(H g).ddx s-Am s|<=M/\|(H g).ddy s-Am s|<=M:=fun g s hs=>by
  have h:=q3 (z g) η (U g) A s hs;have j5:W*η<=M:=(by dsimp[M];nlinarith only[hk]);exact⟨h.1.trans j5,h.2.1.trans j5,h.2.2.1.trans j5,h.2.2.2.1.trans j5,h.2.2.2.2.1.trans j5,h.2.2.2.2.2.trans j5⟩
 have je:∀ g:O,∀ s∈Ve,|(E g).y s-xo s|<=M/\|(E g).dy s-Vr s|<=M/\|(E g).ddy s-Am s|<=M:=fun g s hs=>by have h:=q3 (z g).neg η (Vi.bounded_neg (U g)) A s hs;have j5:W*η<=M:=(by dsimp[M];nlinarith only[hk]);exact⟨h.2.1.trans j5,h.2.2.2.1.trans j5,h.2.2.2.2.2.trans j5⟩
 have jd:∀ g:O,∀ s∈Ve,(E g).y s=(H g).x s/\(E g).dy s=(H g).dx s:=fun g s hs =>
  ⟨(jh (z g) ((U g).mono A) s hs).2.1,(jh (z g) ((U g).mono A) s hs).2.2.2⟩
 have N:∀ g:O,_:=fun g=>F4 R.le (by linarith[G]) ((U g).mono h6) (H g).hy_der (H g).hdy_der (H g).hddy_cont (fun s hs=>⟨(hh g s hs).2.1,(hh g s hs).2.2.2.1,(hh g s hs).2.2.2.2.2⟩) (fun s hs ht=>⟨((H g).htail s hs ht).2.1,((H g).htail s hs ht).2.2.2⟩);have J:∀ g:O,_:=fun g=>F4 R.le (by linarith[G]) (Vi.bounded_neg ((U g).mono h6)) (E g).hy_der (E g).hdy_der (E g).hddy_cont (je g) (fun s hs ht=>⟨((E g).htail s hs ht).2.1,((E g).htail s hs ht).2.2.2⟩)
 have qj:∀ g:O,_:=fun g=>Hg (Yz hk) (Y7 (by linarith[h6,G]) jg)
  R.le (by linarith[G]) h6 (U g) (hh g) (je g) (jd g)
 have h7:MapsTo arccos (Icc 0 Aa) (Icc Vx (π/2)):=fun t ht =>
  ⟨by dsimp[Vx];rw[← (K9 (by dsimp[Vo];linarith[Vf.2.1]:(0:O)<=Vo)).2.2.1];exact Wj ht.2,by rw[← Wk];exact Wj ht.1⟩
 have jo:MapsTo arccos (Icc 0 Kh) (Icc D3 (π/2)):=fun t ht =>
  ⟨by dsimp[D3];rw[← (K9 (by linarith[Vf.2.1]:(0:O)<=1-V)).2.2.1];exact Wj ht.2,by rw[← Wk];exact Wj ht.1⟩
 have n:∀ g:O,l (hf g) (Icc 0 Aa)/\(∀ t∈Icc 0 Aa,|hf g t|<=6000*M) /\(∀ t∈Icc 0 Kh,hf g t=0)/\(∀ w∈Icc Ka Aa,K7 (hf g) w=0):=fun g=>by
  have cR:l (Rf g) (Icc Vx (π/2)):=fun d i=>((N g).1 d i).continuousWithinAt;have cr:l (rf g) (Icc Vx (π/2)):=fun d i=>((J g).1 d i).continuousWithinAt;have zl:l (Z g) (Icc Vx (π/2)):=fun d i=>((N g).2.1 d i).continuousWithinAt;have zk:l (X g) (Icc Vx (π/2)):=fun d i=>((J g).2.1 d i).continuousWithinAt;refine⟨(((zl.sub zk).comp C5 h7).mul (Co (Wb.comp continuous_arccos))).add (((cR.sub cr).comp C5 h7).mul kI),fun t ht=>?_,fun t ht=>?_,fun w hw=>((qj g).2.2 w (Zg hw)).2⟩
  .
   have i:=h7 ht;have h1:=(N g).2.2.2.2.1 _ i;have h2:=(J g).2.2.2.2.1 _ i;have vy:|t|<=1:=sB ⟨by linarith[ht.1],by linarith[ht.2,qr]⟩;have vi:|Z g (arccos t)-X g (arccos t)|<=4000*M:=(Qm _ _).trans (by linarith only[h1.2.1,h2.2.1]);have zd:|Rf g (arccos t)-rf g (arccos t)|<=1000*M:=by rw[show Rf g (arccos t)-rf g (arccos t)=(Rf g (arccos t)-1)-(rf g (arccos t)-1) by ring];exact (Qm _ _).trans (by linarith only[h1.1,h2.1])
   dsimp[hf];exact (a4 _ _).trans (by
    rw[a3,a3];have vz:=Wx (arccos t);nlinarith only[vi,zd,vz,vy,o (sin (arccos t)),o t,R])
  . have i:=jo ht;have h1:=(N g).2.2.2.1 _ i;have h2:=(J g).2.2.2.1 _ i;dsimp[hf,Rf,rf,Z,X];rw[h1.1,h1.2.1,h2.1,h2.2.1];ring
 let jf:O->O:=fun g=>∫ d in (0:O)..(π/2),Kb (hf g) (cos d);have q2:jf π=-jf 0:=by have qz:z π=(z 0).neg:=(by have h:=Vi.family_add_pi Vf.1 ε 0;rw[J8] at h;exact Vi.ext h.1 h.2.1 h.2.2.1 h.2.2.2);have qf:(z π).neg=z 0:=(by rw[qz,Vi.neg_neg]);have zh:∀ d,Rf π d=rf 0 d/\Z π d=X 0 d/\rf π d=Rf 0 d/\X π d=Z 0 d:=(by have h1:∀ (jc jb:Vi V) (hQ:jc=jb) (h1:jc.Bounded ho) (h2:jb.Bounded ho) (d:O),Kq jc (q1 jc h1).y d=Kq jb (q1 jb h2).y d/\A7 jc (q1 jc h1).y (q1 jc h1).dy d=A7 jb (q1 jb h2).y (q1 jb h2).dy d:=(by intro jc jb hQ h1 h2 d;subst hQ;exact⟨rfl,rfl⟩);intro d;have ha:=h1 (z π) (z 0).neg qz ((U π).mono A) (Vi.bounded_neg ((U 0).mono A)) d;have hb:=h1 (z π).neg (z 0) qf (Vi.bounded_neg ((U π).mono A)) ((U 0).mono A) d;exact⟨ha.1,ha.2,hb.1,hb.2⟩);have qm:hf π=fun t=>hf 0 t+(-2)*hf 0 t:=(by ext t;dsimp[hf];obtain⟨h1,h2,h3,h4⟩:=zh (arccos t);rw[h1,h2,h3,h4];ring);dsimp[jf];rw[← i8];congr 1;ext d;rw[qm,Hj (-2) (n 0).1 (n 0).1];ring
 have jn:l jf (Icc 0 π):=by
  let jm:=(W+1)*ε*h8;have k3:0<=jm:=by dsimp[jm];positivity
  have vc:∀ (F:O->O->O) (S:Set O) (K:O),0<=K->(∀ g,l (F g) S) ->(∀ k j,∀ s∈S,|F k s-F j s|<=K*|k-j|) ->l (fun p:O × O=>F p.1 p.2) (Icc 0 π×ˢS):=fun F S K hK h1 h2 p hp=>by
   rw[Ju];intro r hr;obtain⟨δ,k6,hd⟩:=Ju.mp (h1 p.1 p.2 hp.2) (r/2) (by positivity);refine⟨min δ (r/(2*(K+1))),Y6 k6 (by positivity),fun q hq hz=>?_⟩;rw[Jy,Z9,dist_eq,dist_eq] at hz;rw[dist_eq]
   have ha:|F q.1 q.2-F p.1 q.2| < r/2:=(h2 q.1 p.1 q.2 hq.2).trans_lt (by
    have jv:=hz.1.trans_le (Qb _ _);have h3:(K+1)*(r/(2*(K+1)))=r/2:=(by field_simp[Z0 (by linarith:0< K+1)]);nlinarith only[jv,h3,o (q.1-p.1),hK])
   have hb:|F p.1 q.2-F p.1 p.2| < r/2:=(by simpa[dist_eq] using hd hq.2 (by rw[dist_eq];exact hz.2.trans_le (Qa _ _)));have hc:=a4 (F q.1 q.2-F p.1 q.2) (F p.1 q.2-F p.1 p.2);rw[sub_add_sub_cancel] at hc;linarith only[hc,ha,hb]
  let Kp:=Icc (0:O) π×ˢIcc Vx (π/4)
  have vp:∀ (Q:O->Vi V) (Y dY:O->O->O),(∀ k j,(Q k).Dist (Q j) (ε*|k-j| *h8)) ->(∀ k j,∀ s∈Ve,|Y k s-Y j s|<=W*(ε*|k-j| *h8)/\|dY k s-dY j s|<=W*(ε*|k-j| *h8)) ->(∀ g,l (Y g) Ve/\l (dY g) Ve)->(∀ g,∀ s∈Ve,3/5<=Y g s/\Y g s<=1/\|(Q g).h0 s|<=M) ->(∀ g,(∀ d∈Icc Vx (π/4),Vv (Q g) (Y g) d∈Ve/\Ao (Q g) (Y g) (Vv (Q g) (Y g) d)=d) /\(∀ σ∈Ve,DW (Ao (Q g) (Y g)) (A1 (Q g) (Y g) (dY g) σ) Ve σ/\1/4<=A1 (Q g) (Y g) (dY g) σ/\1/2<=Kt (Q g) (Y g) σ)) ->l (fun p:O × O=>Kq (Q p.1) (Y p.1) p.2) Kp/\l (fun p:O × O=>A7 (Q p.1) (Y p.1) (dY p.1) p.2) Kp:=by
   intro Q Y dY zi zg k1 vj hp;have jj:l (fun p:O × O=>(Q p.1).h0 p.2) (Icc 0 π×ˢVe):=vc (fun g s=>(Q g).h0 s) Ve (ε*h8) (by positivity) (fun g s _=>(Cw ((Q g).der0 s).continuousAt)) fun k j s _=>(by have:=(zi k j s).1;linarith only[this]);have zf:l (fun p:O × O=>(Q p.1).h1 p.2) (Icc 0 π×ˢVe):=vc (fun g s=>(Q g).h1 s) Ve (ε*h8) (by positivity) (fun g s _=>(Cw ((Q g).der1 s).continuousAt)) fun k j s _=>(by have:=(zi k j s).2.1;linarith only[this]);have jw:l (fun p:O × O=>Y p.1 p.2) (Icc 0 π×ˢVe):=vc Y Ve (W*ε*h8) (by positivity) (fun g=>(k1 g).1) fun k j s hs=>(by have:=(zg k j s hs).1;linarith only[this]);have qy:l (fun p:O × O=>dY p.1 p.2) (Icc 0 π×ˢVe):=vc dY Ve (W*ε*h8) (by positivity) (fun g=>(k1 g).2) fun k j s hs=>by have:=(zg k j s hs).2;linarith only[this]
   have vw:l (fun p:O × O=>Vv (Q p.1) (Y p.1) p.2) Kp:=fun v z0=>by
    rw[Ju];intro r hr;let L:O:=16*jm+4;have hL:0< L:=(by dsimp[L];positivity);refine⟨r/(2*L),by positivity,fun p j4 hz=>?_⟩;rw[Jy,Z9,dist_eq,dist_eq] at hz;rw[dist_eq];set σ:=Vv (Q p.1) (Y p.1) p.2;set vr:=Vv (Q v.1) (Y v.1) v.2;have qk:=(hp p.1).1 p.2 j4.2;have qh:=(hp v.1).1 v.2 z0.2;have z1:=M9 (by norm_num:(0:O)<1/4) qk.1 qh.1 (fun s hs=>((hp v.1).2 s hs).1) (fun s hs=>((hp v.1).2 s hs).2.1);have vq:|Ao (Q v.1) (Y v.1) σ-Ao (Q p.1) (Y p.1) σ|<=|Kk (Q v.1) (Y v.1) σ-Kk (Q p.1) (Y p.1) σ|:=by have h1:=Md (a:=min (Kk (Q v.1) (Y v.1) σ) (Kk (Q p.1) (Y p.1) σ)) (b:=max (Kk (Q v.1) (Y v.1) σ) (Kk (Q p.1) (Y p.1) σ)) (B:=1) ⟨Qa _ _,Qc _ _⟩ ⟨Qb _ _,Qd _ _⟩ (fun t _=>(Dw (hasDerivAt_arctan t))) (fun t _=>by rw[Qn,abs_one,Q5 (by positivity:0<1+t^2),J2 (by positivity)];linarith[q0 t]);simpa[Ao] using h1
    have zp:|Kk (Q v.1) (Y v.1) σ-Kk (Q p.1) (Y p.1) σ|<=4*jm*|p.1-v.1|:=by
     have b1:=vj v.1 σ qk.1;have b2:=vj p.1 σ qk.1;have zu:Y v.1 σ≠0:=(by linarith[b1.1]);have zt:Y p.1 σ≠0:=(by linarith[b2.1]);have kc:Kk (Q v.1) (Y v.1) σ-Kk (Q p.1) (Y p.1) σ =(((Q v.1).h0 σ-(Q p.1).h0 σ)*Y p.1 σ+(Q p.1).h0 σ*(Y p.1 σ-Y v.1 σ))/(Y v.1 σ*Y p.1 σ):=(by dsimp[Kk];field_simp[zu,zt];ring);rw[kc,Qn,Q5 (by nlinarith[b1.1,b2.1]:0< Y v.1 σ*Y p.1 σ),J3 (by nlinarith[b1.1,b2.1])];have vi:=(zi v.1 p.1 σ).1;rw[Jw v.1 p.1] at vi;have zd:=(zg p.1 v.1 σ qk.1).1
     have hn:|((Q v.1).h0 σ-(Q p.1).h0 σ)*Y p.1 σ+(Q p.1).h0 σ*(Y p.1 σ-Y v.1 σ)|<=jm*|p.1-v.1|:=by
      refine (a4 _ _).trans ?_;rw[a3,a3,Q5 (by linarith[b2.1]:0< Y p.1 σ)]
      have k4:jm*|p.1-v.1|=(W+1)*(ε*|p.1-v.1| *h8):=(by dsimp[jm];ring);nlinarith only[vi,zd,b2.2.1,b2.2.2,G,k4,o ((Q v.1).h0 σ-(Q p.1).h0 σ),o (Y p.1 σ-Y v.1 σ),o ((Q p.1).h0 σ)]
     have k8:(9/25:O)<=Y v.1 σ*Y p.1 σ:=(by nlinarith only[b1.1,b2.1]);nlinarith only[hn,k8,Qj k3 (o (p.1-v.1))]
    have vn:=a4 (Ao (Q v.1) (Y v.1) σ-Ao (Q p.1) (Y p.1) σ) (p.2-v.2);rw[qh.2] at z1;rw[qk.2,sub_add_sub_cancel] at vn;rw[qk.2] at vq;change (1/4:O)*|σ-vr|<=|Ao (Q v.1) (Y v.1) σ-v.2| at z1;have zw:(16*jm+4)*(r/(2*L))=r/2:=(by dsimp[L];field_simp[hL.ne']);have zv:16*jm*|p.1-v.1|+4*|p.2-v.2| < (16*jm+4)*(r/(2*L)):=(by nlinarith only[hz.1,hz.2,k3]);linarith only[z1,vn,vq,zp,zw,zv,hr]
   have ja:MapsTo (fun p:O × O=>(p.1,Vv (Q p.1) (Y p.1) p.2)) Kp (Icc 0 π×ˢVe):=fun p j4=>⟨j4.1,((hp p.1).1 p.2 j4.2).1⟩;have ju:=(Co Z3).prodMk vw;have cs:=Z4.continuousOn (s:=Icc (0:O) π×ˢVe);have vo:l (fun p:O × O=>Kt (Q p.1) (Y p.1) p.2) (Icc 0 π×ˢVe):=(((jw.pow 2).mul (kC.add (cs.pow 2))).add (((kM cs).mul jw).mul jj)).add (jj.pow 2);have zb:l (fun p:O × O=>A3 (Q p.1) (Y p.1) (dY p.1) p.2) (Icc 0 π×ˢVe):=(((kM jw).mul ((qy.mul (kC.add (cs.pow 2))).add (cs.mul jw))).add (kM (((jw.mul jj).add ((cs.mul qy).mul jj)).add ((cs.mul jw).mul zf)))).add ((kM jj).mul zf);have zq:l (fun p:O × O=>Kk (Q p.1) (Y p.1) p.2) (Icc 0 π×ˢVe):=cs.add (jj.div jw fun p j4=>by linarith[(vj p.1 p.2 j4.2).1]);have za:l (fun p:O × O=>Bf (Q p.1) (Y p.1) (dY p.1) p.2) (Icc 0 π×ˢVe):=kC.add (((zf.mul jw).sub (jj.mul qy)).div (jw.pow 2) fun p j4=>J1 2 (by linarith[(vj p.1 p.2 j4.2).1]));have vf:l (fun p:O × O=>A1 (Q p.1) (Y p.1) (dY p.1) p.2) (Icc 0 π×ˢVe):=za.div (kC.add (zq.pow 2)) fun p _=>by positivity
   refine⟨((vo.comp ju ja).sqrt).congr fun p j4=>by dsimp[Kq];rw[if_pos j4.2.2],
    ((zb.comp ju ja).div ((kM (vo.comp ju ja).sqrt).mul (vf.comp ju ja)) fun p j4=>by
     have h2:=(hp p.1).2 (Vv (Q p.1) (Y p.1) p.2) (ja j4).2;exact J0 (J0 Z5 (sP (by dsimp[Function.comp_apply];linarith[h2.2.2])).ne') (by dsimp[Function.comp_apply];linarith[h2.2.1])).congr
     fun p j4=>by dsimp[A7];rw[if_pos j4.2.2]⟩
  have jy:∀ k j,(z k).neg.Dist (z j).neg (ε*|k-j| *h8):=fun k j t=>(by have h:=hx ε k j;rw[Q5 hi] at h;have ht:=h t;dsimp[Vi.neg];refine⟨by rw[show -(z k).h0 t - -(z j).h0 t=-((z k).h0 t-(z j).h0 t) by ring,Qo];exact ht.1,by rw[show -(z k).h1 t - -(z j).h1 t=-((z k).h1 t-(z j).h1 t) by ring,Qo];exact ht.2.1,by rw[show -(z k).h2 t - -(z j).h2 t=-((z k).h2 t-(z j).h2 t) by ring,Qo];exact ht.2.2.1,by rw[show -(z k).h3 t - -(z j).h3 t=-((z k).h3 t-(z j).h3 t) by ring,Qo];exact ht.2.2.2⟩);have qi:∀ {y:O->O},(∀ s∈Ve,|y s-xo s|<=M)->∀ s∈Ve,3/5<=y s/\y s<=1:=fun hy s hs=>(by have hb:=Ks (Vd hs).1 (Vd hs).2;have h0:=sA (hy s hs);exact⟨by linarith only[hb.1,h0.1,G],by linarith only[hb.2.1,h0.2,G]⟩);have k0:=vp z (fun g=>(H g).y) (fun g=>(H g).dy) (fun k j=>by have h:=hx ε k j;rwa[Q5 hi] at h) (fun k j s hs=>by have hD:=hx ε k j;rw[Q5 hi] at hD;exact⟨(hl (z k) (z j) _ _ _ hD s hs).2.1,(hl (z k) (z j) _ _ _ hD s hs).2.2.2⟩) (fun g=>⟨fun s hs=>((H g).hy_der s hs).continuousWithinAt,fun s hs=>((H g).hdy_der s hs).continuousWithinAt⟩) (fun g s hs=>⟨(qi (fun t ht=>(hh g t ht).2.1) s hs).1,(qi (fun t ht=>(hh g t ht).2.1) s hs).2,((U g s).1).trans h6⟩) (fun g=>⟨fun d i=>⟨((N g).2.2.2.2.2.1 d i).1,((N g).2.2.2.2.2.1 d i).2.1⟩,(N g).2.2.2.2.2.2.2⟩);have zz:=vp (fun g=>(z g).neg) (fun g=>(E g).y) (fun g=>(E g).dy) jy (fun k j s hs=>⟨(hl (z k).neg (z j).neg _ _ _ (jy k j) s hs).2.1,(hl (z k).neg (z j).neg _ _ _ (jy k j) s hs).2.2.2⟩) (fun g=>⟨fun s hs=>((E g).hy_der s hs).continuousWithinAt,fun s hs=>((E g).hdy_der s hs).continuousWithinAt⟩) (fun g s hs=>⟨(qi (fun t ht=>(je g t ht).1) s hs).1,(qi (fun t ht=>(je g t ht).1) s hs).2,by simpa[Vi.neg] using ((U g s).1).trans h6⟩) (fun g=>⟨fun d i=>⟨((J g).2.2.2.2.2.1 d i).1,((J g).2.2.2.2.2.1 d i).2.1⟩,(J g).2.2.2.2.2.2.2⟩);have jx:IsCompact Kp:=Q2.prod Q2;intro D v1;rw[Ju];intro r hr;let m:O:=r/(4*((π/2)*T+1));have hm:0< m:=(by dsimp[m];positivity);obtain⟨vv,v5,z8⟩:=Jv.mp (jx.uniformContinuousOn_of_continuous k0.1) (m/4) (by positivity);obtain⟨vu,v4,z7⟩:=Jv.mp (jx.uniformContinuousOn_of_continuous k0.2) (m/4) (by positivity);obtain⟨vt,v3,z6⟩:=Jv.mp (jx.uniformContinuousOn_of_continuous zz.1) (m/4) (by positivity);obtain⟨vs,v2,z5⟩:=Jv.mp (jx.uniformContinuousOn_of_continuous zz.2) (m/4) (by positivity);refine⟨min (min vv vu) (min vt vs),Y6 (Y6 v5 v4) (Y6 v3 v2),fun g k5 qv=>?_⟩;rw[dist_eq] at qv ⊢;let j2:O->O:=fun t=>hf g t+(-1)*hf D t
  have vd:∀ t∈Icc 0 Aa,|j2 t|<=m:=fun t ht=>by
   have i:=h7 ht
   by_cases j5:arccos t<=π/4
   . have vb:(g,arccos t)∈Kp:=⟨k5,i.1,j5⟩;have va:(D,arccos t)∈Kp:=⟨v1,i.1,j5⟩;have vh:dist (g,arccos t) (D,arccos t)=|g-D|:=(by rw[Jy,dist_eq,Jz,Y0 (o _)]);have e1:|Rf g (arccos t)-Rf D (arccos t)| < m/4:=(by simpa[dist_eq] using z8 _ vb _ va (by rw[vh];exact qv.trans_le ((Qa _ _).trans (Qa _ _))));have e2:|Z g (arccos t)-Z D (arccos t)| < m/4:=(by simpa[dist_eq] using z7 _ vb _ va (by rw[vh];exact qv.trans_le ((Qa _ _).trans (Qb _ _))));have e3:|rf g (arccos t)-rf D (arccos t)| < m/4:=(by simpa[dist_eq] using z6 _ vb _ va (by rw[vh];exact qv.trans_le ((Qb _ _).trans (Qa _ _))));have e4:|X g (arccos t)-X D (arccos t)| < m/4:=(by simpa[dist_eq] using z5 _ vb _ va (by rw[vh];exact qv.trans_le ((Qb _ _).trans (Qb _ _))));have vz:=Wx (arccos t);have vy:|t|<=1:=sB ⟨by linarith[ht.1],by linarith[ht.2,qr]⟩;dsimp[j2,hf];rw[show ((Z g (arccos t)-X g (arccos t))*sin (arccos t)+(Rf g (arccos t)-rf g (arccos t))*t) + (-1)*((Z D (arccos t)-X D (arccos t))*sin (arccos t)+(Rf D (arccos t)-rf D (arccos t))*t) =((Z g (arccos t)-Z D (arccos t))-(X g (arccos t)-X D (arccos t)))*sin (arccos t) + ((Rf g (arccos t)-Rf D (arccos t))-(rf g (arccos t)-rf D (arccos t)))*t by ring];exact (a4 _ _).trans (by rw[a3,a3];have ha:=(Qm _ _).trans (Q8 e2.le e4.le);have hb:=(Qm _ _).trans (Q8 e1.le e3.le);nlinarith only[ha,hb,vz,vy,o (sin (arccos t)),o t,hm])
   . dsimp[j2,hf,Rf,Z,rf,X,Kq,A7];simp[j5];exact hm.le
  have vk:∀ w∈Icc Ka Aa,K7 j2 w=0:=fun w hw=>by
   have qs:0< w:=(by linarith[jj,qc,qd,hw.1]);have qe:(0:O)<=π/2:=by linarith[Z2]
   have ja:MapsTo (fun φ=>w*sin φ) (Icc 0 (π/2)) (Icc 0 Aa):=fun φ zo =>
    ⟨Qj qs.le (Wq zo.1 (by linarith[zo.2,Z2])),(Yw qs.le (Wv φ)).trans hw.2⟩
   have z3:IntervalIntegrable (fun φ=>hf g (w*sin φ)) volume 0 (π/2):=(Ii ((n g).1.comp (kM C4) ja)) qe;have z2:IntervalIntegrable (fun φ=>hf D (w*sin φ)) volume 0 (π/2):=(Ii ((n D).1.comp (kM C4) ja)) qe;rw[Bg qs];dsimp[j2];rw[i6 z3 (z2.const_mul (-1)),i3,← Bg qs,← Bg qs,(n g).2.2.2 w hw,(n D).2.2.2 w hw];ring
  have ve:=q4 hm.le ((n g).1.add (kM (n D).1)) vd (fun t ht=>by dsimp[j2];rw[(n g).2.2.1 t ht,(n D).2.2.1 t ht];ring) vk;have ke:=q4 (by positivity) (n g).1 (n g).2.1 (n g).2.2.1 (n g).2.2.2;have kd:=q4 (by positivity) (n D).1 (n D).2.1 (n D).2.2.1 (n D).2.2.2;have qe:(0:O)<=π/2:=(by linarith[Z2]);have j7:MapsTo cos (Icc 0 (π/2)) (Icc 0 1):=fun d i=>⟨Wp ⟨by linarith[i.1,Z2],i.2⟩,Wu d⟩;have z3:IntervalIntegrable (fun d=>Kb (hf g) (cos d)) volume 0 (π/2):=(Ii (ke.2.1.comp C3 j7)) qe;have z2:IntervalIntegrable (fun d=>Kb (hf D) (cos d)) volume 0 (π/2):=(Ii (kd.2.1.comp C3 j7)) qe;dsimp[jf];rw[← i5 z3 z2];have qo:=i4 (a:=(0:O)) (b:=π/2) (f:=fun d=>Kb (hf g) (cos d)-Kb (hf D) (cos d)) (C:=T*m) fun d i=>(by rw[Q4 qe] at i;have zx:=Hj (-1) (n g).1 (n D).1 (cos d);rw[n2,show Kb (hf g) (cos d)-Kb (hf D) (cos d)=Kb j2 (cos d) by linarith only[zx]];exact ve.2.2.1 (cos d) (j7 ⟨i.1.le,i.2⟩));rw[n2,Jc,Q6 qe] at qo;have h4:((π/2)*T+1)*m=r/4:=(by dsimp[m];field_simp[Z0 (by positivity:0<(π/2)*T+1)]);nlinarith only[qo,h4,hm,hr]
 obtain⟨c,zm,q8⟩:∃ g∈Icc 0 π,jf g=0:=by
  by_cases h0:jf 0<=0
  . exact Wg Z2.le jn ⟨h0,by linarith[q2]⟩
  . push Not at h0;exact Wh Z2.le jn ⟨by linarith[q2],Yz h0⟩
 have j6:l (q6 c) (Icc 0 Aa)/\(∀ t∈Icc 0 Aa,|q6 c t|<=3000*M) /\(∀ t∈Icc 0 Kh,q6 c t=0)/\(∀ w∈Icc Ka Aa,K7 (q6 c) w=0):=by
  have cR:l (Rf c) (Icc Vx (π/2)):=fun d i=>((N c).1 d i).continuousWithinAt;have cr:l (rf c) (Icc Vx (π/2)):=fun d i=>((J c).1 d i).continuousWithinAt;refine⟨(((cR.comp C5 h7).pow 2).add ((cr.comp C5 h7).pow 2)).sub kC,fun t ht=>?_,fun t ht=>?_,fun w hw=>((qj c).2.2 w (Zg hw)).1⟩
  . have i:=h7 ht;have h1:=(N c).2.2.2.2.1 _ i;have h2:=(J c).2.2.2.2.1 _ i;have kf:|Rf c (arccos t)+1|<=3:=(by have:=sA h1.1;rw[Qp];constructor <;> linarith only[this.1,this.2,G]);have kb:|rf c (arccos t)+1|<=3:=(by have:=sA h2.1;rw[Qp];constructor <;> linarith only[this.1,this.2,G]);dsimp[q6];rw[show Rf c (arccos t)^2+rf c (arccos t)^2-2 =(Rf c (arccos t)+1)*(Rf c (arccos t)-1)+(rf c (arccos t)+1)*(rf c (arccos t)-1) by ring];exact (a4 _ _).trans (by rw[a3,a3];nlinarith only[kf,kb,h1.1,h2.1,o (Rf c (arccos t)-1),o (rf c (arccos t)-1),R])
  . have i:=jo ht;have h1:=(N c).2.2.2.1 _ i;have h2:=(J c).2.2.2.1 _ i;dsimp[q6,Rf,rf];rw[h1.1,h2.1];ring
 obtain⟨v8,k7,_,v9,zj,vl,vg,qx,qn,qu,qq⟩:=q4 (by positivity) j6.1 j6.2.1 j6.2.2.1 j6.2.2.2;obtain⟨v6,vx,_,v7,qp,q7,zy,zc,qw,z9,js⟩:=q4 (by positivity) (n c).1 (n c).2.1 (n c).2.2.1 (n c).2.2.2;let h9:O->O:=fun d=>2+Kb (q6 c) (cos d);let h5:O->O:=fun d=>Kb (hf c) (cos d);let jz:O->O:=fun d=>if d< Kd then zj d else 2*Rf c d*Z c d+2*rf c d*X c d;let jk:O->O:=fun d=>if d< Kd then vl d else 2*(Z c d^2+Rf c d*Kl (z c) (H c).y (H c).dy (H c).ddy d) + 2*(X c d^2+rf c d*Kl (z c).neg (E c).y (E c).dy (E c).ddy d)
 have hv:∀ d∈Icc Vx (π/2),h9 d=Rf c d^2+rf c d^2:=fun d i=>by
  have j8:cos d∈Icc 0 Aa:=⟨Wp ⟨by linarith[i.1,he,Z2],i.2⟩,
    by
     dsimp[Aa];rw[← (K9 (by dsimp[Vo];linarith[Vf.2.1]:(0:O)<=Vo)).1];exact Wd.antitoneOn ⟨he.le,by linarith[j3,jr,jq,jp,v0,Z2]⟩ ⟨by linarith[i.1,he],by linarith[i.2,Z2]⟩ i.1⟩
  dsimp[h9];rw[v8 _ j8];dsimp[q6];rw[Wo (by linarith[i.1,he]) (by linarith[i.2,Z2])];ring
 have q9:∀ d∈Icc Vx (π/2),h5 d=(Z c d-X c d)*sin d+(Rf c d-rf c d)*cos d:=fun d i=>by
  have j8:cos d∈Icc 0 Aa:=⟨Wp ⟨by linarith[i.1,he,Z2],i.2⟩,
    by
     dsimp[Aa];rw[← (K9 (by dsimp[Vo];linarith[Vf.2.1]:(0:O)<=Vo)).1];exact Wd.antitoneOn ⟨he.le,by linarith[j3,jr,jq,jp,v0,Z2]⟩ ⟨by linarith[i.1,he],by linarith[i.2,Z2]⟩ i.1⟩
  dsimp[h5];rw[v6 _ j8];dsimp[hf];rw[Wo (by linarith[i.1,he]) (by linarith[i.2,Z2])]
 have qb:∀ d∈Icc Vx (π/2),DW (fun x=>Rf c x^2+rf c x^2) (2*Rf c d*Z c d+2*rf c d*X c d) (Icc Vx (π/2)) d:=fun d i=>(by have h1:=((N c).1 d i).pow 2;have h2:=((J c).1 d i).pow 2;exact (show (2:ℕ)*Rf c d^(2-1)*Z c d+(2:ℕ)*rf c d^(2-1)*X c d =2*Rf c d*Z c d+2*rf c d*X c d by norm_num)▸(h1.add h2));have qa:∀ d∈Icc Vx (π/2),DW (fun x=>2*Rf c x*Z c x+2*rf c x*X c x) (2*(Z c d^2+Rf c d*Kl (z c) (H c).y (H c).dy (H c).ddy d) + 2*(X c d^2+rf c d*Kl (z c).neg (E c).y (E c).dy (E c).ddy d)) (Icc Vx (π/2)) d:=fun d i=>(by have h1:=(((N c).1 d i).const_mul 2).mul ((N c).2.1 d i);have h2:=(((J c).1 d i).const_mul 2).mul ((J c).2.1 d i);exact (show (2*Z c d*Z c d+2*Rf c d*Kl (z c) (H c).y (H c).dy (H c).ddy d) + (2*X c d*X c d+2*rf c d*Kl (z c).neg (E c).y (E c).dy (E c).ddy d) =2*(Z c d^2+Rf c d*Kl (z c) (H c).y (H c).dy (H c).ddy d) + 2*(X c d^2+rf c d*Kl (z c).neg (E c).y (E c).dy (E c).ddy d) by ring)▸(h1.add h2));have jl:l (fun d=>2*(Z c d^2+Rf c d*Kl (z c) (H c).y (H c).dy (H c).ddy d) + 2*(X c d^2+rf c d*Kl (z c).neg (E c).y (E c).dy (E c).ddy d)) (Icc Vx (π/2)):=(by have cR:l (Rf c) (Icc Vx (π/2)):=fun d i=>((N c).1 d i).continuousWithinAt;have cr:l (rf c) (Icc Vx (π/2)):=fun d i=>((J c).1 d i).continuousWithinAt;have zl:l (Z c) (Icc Vx (π/2)):=fun d i=>((N c).2.1 d i).continuousWithinAt;have zk:l (X c) (Icc Vx (π/2)):=fun d i=>((J c).2.1 d i).continuousWithinAt;exact (kM ((zl.pow 2).add (cR.mul (N c).2.2.1))).add (kM ((zk.pow 2).add (cr.mul (J c).2.2.1))));have jt:=Hy he j3 (by linarith[jr,jq,jp,v0]) (fun d i=>⟨(vg d i).const_add 2,qx d i⟩) qn (fun d i=>⟨qb d i,qa d i⟩) jl hv
 refine⟨z c,H c,E c,h9,h5,jz,jk,qp,q7,Vi.family_ne_zero Vf.1 hi.ne' c,(qj c).1,(qj c).2.1,fun s hs=>⟨(hh c s hs).1.trans (by linarith[G]),(hh c s hs).2.1.trans (by linarith[G]),(hh c s hs).2.2.1.trans (by linarith[G]),(hh c s hs).2.2.2.1.trans (by linarith[G]),(jd c s hs).1,(jd c s hs).2⟩,(U c).mono (Y7 (by linarith[h6,G]) jg),fun d i=>⟨(N c).1 d i,(N c).2.1 d i,(J c).1 d i,(J c).2.1 d i,((N c).2.2.2.2.1 d i).1.trans (by linarith[G]),((N c).2.2.2.2.1 d i).2.1.trans (by linarith[G]),((N c).2.2.2.2.1 d i).2.2.trans (by linarith[G]),((J c).2.2.2.2.1 d i).1.trans (by linarith[G]),((J c).2.2.2.2.1 d i).2.1.trans (by linarith[G]),((J c).2.2.2.2.1 d i).2.2.trans (by linarith[G])⟩,(N c).2.2.1,(J c).2.2.1,fun d i=>⟨((N c).2.2.2.1 d i).1,((N c).2.2.2.1 d i).2.1,((J c).2.2.2.1 d i).1,((J c).2.2.2.1 d i).2.1⟩,?_,jt.2,by dsimp[jz];rw[if_pos (by linarith[he,j3])];exact qu,hv,fun u hu=>by have h:=v9 u hu;dsimp[K7] at h;exact (i2 fun t ht=>by rw[u0 (by linarith[jj,qc,qd,hu.1])] at ht;dsimp[h9];rw[Wn (by linarith[ht.1]) (l2 ht.2 hu.2)];ring).trans h,fun d i=>⟨zy d i,zc d i,(js d i).1.trans (by nlinarith only[hg,R]),(js d i).2.1.trans (by nlinarith only[hg,R]),(js d i).2.2.trans (by nlinarith only[hg,R])⟩,qw,z9,vx.comp C3 fun d i=>⟨Wp ⟨by linarith[i.1,Z2],i.2⟩,Wu d⟩,q9,fun u hu=>by have h:=v7 u hu;dsimp[K7] at h;exact (i2 fun t ht=>by rw[u0 (by linarith[jj,qc,qd,hu.1])] at ht;dsimp[h5];rw[Wn (by linarith[ht.1]) (l2 ht.2 hu.2)]).trans h,q8,
  by
   have ze:=(K9 (by dsimp[Vo];linarith[Vf.2.1]:(0:O)<=Vo)).1;dsimp[Vx];rw[ze];exact ((N c).2.2.2.2.2.2.1 Vo ⟨Qe,by dsimp[Vo,V];norm_num⟩).2,
  by
   have ze:=(K9 (by dsimp[Vo];linarith[Vf.2.1]:(0:O)<=Vo)).1;dsimp[Vx];rw[ze,((J c).2.2.2.2.2.2.1 Vo ⟨Qe,by dsimp[Vo,V];norm_num⟩).2];exact (jd c Vo (W4.mpr (Yz Vf.2.2.2))).1⟩
 intro d i;refine⟨(jt.1 d i).1,(jt.1 d i).2,?_⟩
 by_cases jv:d< Kd
 . have qo:=qq d ⟨i.1,jv.le⟩;refine⟨?_,by dsimp[jz];rw[if_pos jv];exact qo.2.1.trans (by nlinarith only[hg,R]),by dsimp[jk];rw[if_pos jv];exact qo.2.2.trans (by nlinarith only[hg,R])⟩;dsimp[h9];rw[add_sub_cancel_left];exact qo.1.trans (by nlinarith only[hg,R])
 .
  push Not at jv;have z4:Vx< d:=l3 j3 jv;have hR:=(N c).2.2.2.2.1 d ⟨z4.le,i.2⟩;have hr:=(J c).2.2.2.2.1 d ⟨z4.le,i.2⟩;have k2:|Rf c d|<=2:=(by have:=sA hR.1;rw[Qp];constructor <;> linarith only[this.1,this.2,G]);have zs:|rf c d|<=2:=(by have:=sA hr.1;rw[Qp];constructor <;> linarith only[this.1,this.2,G]);refine⟨?_,?_,?_⟩
  .
   rw[hv d ⟨z4.le,i.2⟩,show Rf c d^2+rf c d^2-2=(Rf c d+1)*(Rf c d-1)+(rf c d+1)*(rf c d-1) by ring]
   exact (a4 _ _).trans (by
    rw[a3,a3];have ha:|Rf c d+1|<=3:=(a4 _ _).trans (by rw[abs_one];linarith);have hb:|rf c d+1|<=3:=(a4 _ _).trans (by rw[abs_one];linarith);nlinarith only[ha,hb,hR.1,hr.1,o (Rf c d-1),o (rf c d-1),G])
  .
   dsimp[jz];rw[if_neg (Jm.mpr jv)]
   exact (a4 _ _).trans (by
    rw[a3,a3,a3,a3,Yc];have h1:|Rf c d| *|Z c d|<=4000*M:=(by nlinarith only[k2,hR.2.1,o (Rf c d),o (Z c d)]);have h2:|rf c d| *|X c d|<=4000*M:=(by nlinarith only[zs,hr.2.1,o (rf c d),o (X c d)]);linarith only[h1,h2,G])
  .
   dsimp[jk];rw[if_neg (Jm.mpr jv)]
   exact (a4 _ _).trans (by
    rw[a3,a3,Yc]
    have h1:|Z c d^2+Rf c d*Kl (z c) (H c).y (H c).dy (H c).ddy d|<=5*10^5*M:=(a4 _ _).trans (by
     rw[Qq,a3];nlinarith only[hR.2.1,hR.2.2,k2,G,R,o (Z c d),o (Rf c d),o (Kl (z c) (H c).y (H c).dy (H c).ddy d)])
    have h2:|X c d^2+rf c d*Kl (z c).neg (E c).y (E c).dy (E c).ddy d|<=5*10^5*M:=(a4 _ _).trans (by
     rw[Qq,a3];nlinarith only[hr.2.1,hr.2.2,zs,G,R,o (X c d),o (rf c d),o (Kl (z c).neg (E c).y (E c).dy (E c).ddy d)])
    linarith only[h1,h2,G])
set_option maxHeartbeats 600000 in
lemma M1 {W T X U h9 he R h8 hd:O->O} (j8:∀ d∈Icc 0 Kd,DW W (T d) (Icc 0 Kd) d) (j7:∀ d∈Icc 0 Kd,DW T (X d) (Icc 0 Kd) d) (jl:l X (Icc 0 Kd)) (hc:T 0=0) (jx:∀ d∈Icc 0 Kd,|W d|<=1/10^6/\|T d|<=1/10^6/\|X d|<=1/10^6) (hf:l W (Icc 0 (π/2))) (jg:(∫ d in (0:O)..(π/2),W d)=0) (qc:∀ d∈Icc Vx (π/2),DW U (h9 d) (Icc Vx (π/2)) d) (qr:∀ d∈Icc Vx (π/2),DW h9 (he d) (Icc Vx (π/2)) d) (q4:∀ d∈Icc Vx (π/2),DW R (h8 d) (Icc Vx (π/2)) d) (qh:∀ d∈Icc Vx (π/2),DW h8 (hd d) (Icc Vx (π/2)) d) (q2:l he (Icc Vx (π/2))) (q1:l hd (Icc Vx (π/2))) (jp:∀ d∈Icc Vx (π/2),
   |U d-1|<=1/10^6/\|h9 d|<=1/10^6/\|he d|<=1/10^6 /\
   |R d-1|<=1/10^6/\|h8 d|<=1/10^6/\|hd d|<=1/10^6)
  (hh:U (π/2)=1/\R (π/2)=1)
  (jr:∀ d∈Icc Vx (π/2),W d=(h9 d-h8 d)*sin d+(U d-R d)*cos d) :
  ∃ D dD h5:O->O,(∀ d∈Icc 0 (π/2),DW D (dD d) (Icc 0 (π/2)) d /\DW dD (h5 d) (Icc 0 (π/2)) d /\
    |D d|<=1/10^4/\|dD d|<=1/10^4/\|h5 d|<=1/10^4) /\
   l h5 (Icc 0 (π/2))/\dD 0=0 /\
   (∀ d∈Icc Vx (π/2),D d=U d-R d) /\
   (∀ d∈Icc 0 (π/2),dD d*sin d+D d*cos d=W d):=by
 obtain⟨_,_,_,_,_,_,hw,qf,hv,hs,hr,qv⟩:=Kj;have q:0< Kd:=(by linarith);have j6:Kd<π/2:=(by linarith);let j:O:=(Vx+Kd)/2;have ho:Vx< j:=(by dsimp[j];linarith);have r:j< Kd:=(by dsimp[j];linarith);have h6:0< j:=(by linarith);let D:O->O:=fun d=>if d=0 then W 0 else (∫ β in (0:O)..d,W β)/sin d;have A:∀ d∈Icc Vx (π/2),D d=U d-R d:=fun d g=>(by have G:0< d:=l3 hw g.1;have j2:0< sin d:=Ws G (by linarith[g.2,Z2]);have ql:IntervalIntegrable W volume 0 d:=(Ii (hf.mono (W3 g.2))) G.le;have q5:IntervalIntegrable W volume d (π/2):=(Ii (hf.mono (W2 G.le))) g.2;have qt:(∫ β in (0:O)..d,W β)+∫ β in d..(π/2),W β=0:=(by rw[i7 ql q5,jg]);have qu:∫ β in d..(π/2),W β=-(U d-R d)*sin d:=(by have jt:∀ x∈Icc d (π/2),DW (fun t=>(U t-R t)*sin t) (W x) (Icc d (π/2)) x:=fun x n=>(by have jy:x∈Icc Vx (π/2):=⟨l2 g.1 n.1,n.2⟩;have h:=(((qc x jy).sub (q4 x jy)).mul (Dw (W9 x))).mono (W2 g.1);rw[show (h9 x-h8 x)*sin x+(U-R) x*cos x=W x by dsimp only[Pi.sub_apply];exact (jr x jy).symm] at h;exact h);have j9:=Za g.2 (fun x n=>(jt x n).continuousWithinAt) (fun x n=>(jt x (e n)).hasDerivAt (Q3 n.1 n.2)) q5;rw[j9,hh.1,hh.2];ring);dsimp[D];rw[if_neg G.ne'];have qd:∫ β in (0:O)..d,W β=(U d-R d)*sin d:=(by linarith);rw[qd,Y5 _ j2.ne']);let s:O->O:=fun x=>W |x|
 let i:O->O:=fun x=>if 0<=x then T x else -T (-x);let k:O->O:=fun x=>X |x|
 have z:∀ x∈Ioo (-Kd) Kd,DA s (i x) x/\DA i (k x) x:=fun x n=>by
  rcases Yp x 0 with hx0 | rfl | hx0
  . have H:Ioo (-Kd) 0∈𝓝 x:=W0 n.1 hx0;have j3:-x∈Ioo 0 Kd:=⟨by linarith,by linarith[n.1]⟩;have h1:DA (fun t=>W (-t)) (-T (-x)) x:=(by have h:=((j8 (-x) (e j3)).hasDerivAt (Q3 j3.1 j3.2)).comp x (W7 x).neg;exact (show T (-x)*(-1)=-T (-x) by ring)▸h);have h2:DA (fun t=>-T (-t)) (X (-x)) x:=(by have h:=(((j7 (-x) (e j3)).hasDerivAt (Q3 j3.1 j3.2)).comp x (W7 x).neg).neg;exact (show -(X (-x)*(-1))=X (-x) by ring)▸h);refine⟨(h1.congr_of_eventuallyEq (Qx H fun t ht=>by dsimp[s];rw[Y9 ht.2])).congr_deriv (by dsimp[i];rw[if_neg (Jl.mpr hx0)]),(h2.congr_of_eventuallyEq (Qx H fun t ht=>by dsimp[i];rw[if_neg (Jl.mpr ht.2)])).congr_deriv (by dsimp[k];rw[Y9 hx0])⟩
  .
   refine⟨?_,?_⟩
   . dsimp[DA];rw[hasDerivAt_iff_tendsto_slope];have ht:=hasDerivWithinAt_iff_tendsto_slope.mp (j8 0 ⟨Qe,Yz q⟩);rw[V4] at ht ⊢;intro ε jv;obtain⟨δ,jw,hn⟩:=ht ε jv;refine⟨min δ Kd,Y6 jw q,fun t ja hj=>?_⟩;rw[dist_eq,Jc] at hj;have hy:|t| < δ:=l3 hj (Qa _ _);have js:|t| < Kd:=l3 hj (Qb _ _);have jj:t≠0:=(by simpa using ja);have hk:0< |t|:=abs_pos.mpr jj;have B:=hn (x:=|t|) ⟨⟨hk.le,Yz js⟩,Z0 hk⟩ (by rw[dist_eq,Jc,abs_abs];exact hy);simp only[slope_def_field,Jc,dist_eq,hc,s,i,Qe,↓reduceIte,Yd] at B ⊢;rw[Qn] at B ⊢;rwa[Q5 hk] at B
   .
    dsimp[DA];rw[hasDerivAt_iff_tendsto_slope];have ht:=hasDerivWithinAt_iff_tendsto_slope.mp (j7 0 ⟨Qe,Yz q⟩);rw[V4] at ht ⊢;intro ε jv;obtain⟨δ,jw,hn⟩:=ht ε jv;refine⟨min δ Kd,Y6 jw q,fun t ja hj=>?_⟩;rw[dist_eq,Jc] at hj;have hy:|t| < δ:=l3 hj (Qa _ _);have js:|t| < Kd:=l3 hj (Qb _ _);have jj:t≠0:=by simpa using ja
    rcases lt_or_gt_of_ne jj with htn | htp
    . have B:=hn (x:=-t) ⟨⟨by linarith,by linarith[Y9 htn]⟩,Z0 (by linarith:0< -t)⟩ (by rw[dist_eq,Jc,Qo];exact hy);simp only[slope_def_field,Jc,dist_eq,hc,i,k,Qe,↓reduceIte,Yd,Jl.mpr htn] at B ⊢;rwa[show -T (-t)/t=T (-t)/(-t) by field_simp[jj]]
    . have B:=hn (x:=t) ⟨⟨htp.le,by linarith[Q5 htp]⟩,Z0 htp⟩ (by rw[dist_eq,Jc];exact hy);simpa only[slope_def_field,Jc,dist_eq,hc,i,k,Qe,↓reduceIte,Yd,htp.le] using B
  . have H:Ioo 0 Kd∈𝓝 x:=W0 hx0 n.2;refine⟨(((j8 x ⟨hx0.le,Yz n.2⟩).hasDerivAt (Q3 hx0 n.2)).congr_of_eventuallyEq (Qx H fun t ht=>by dsimp[s];rw[Q5 ht.1])).congr_deriv (by dsimp[i];rw[if_pos hx0.le]),(((j7 x ⟨hx0.le,Yz n.2⟩).hasDerivAt (Q3 hx0 n.2)).congr_of_eventuallyEq (Qx H fun t ht=>by dsimp[i];rw[if_pos ht.1.le])).congr_deriv (by dsimp[k];rw[Q5 hx0])⟩
 have v:∀ x∈Ioo (-Kd) Kd,|s x|<=1/10^6/\|i x|<=1/10^6/\|k x|<=1/10^6:=fun x n=>by
  have qp:|x|∈Icc 0 Kd:=⟨o x,Yz (abs_lt.mpr n)⟩;have hb:=jx |x| qp;refine⟨hb.1,?_,hb.2.2⟩;dsimp[i];split_ifs with h0
  . rw[← Q6 h0];exact hb.2.1
  . push Not at h0;rw[Qo,← Y9 h0];exact hb.2.1
 have h7:l k (Ioo (-Kd) Kd):=jl.comp (Co continuous_abs) fun x n=>⟨o x,Yz (abs_lt.mpr n)⟩;let N:O->O:=fun d=>∫ u in (0:O)..1,s (d*u);let dN:O->O:=fun d=>∫ u in (0:O)..1,u*i (d*u);let K:O->O:=fun d=>∫ u in (0:O)..1,u^2*k (d*u);let S:O->O:=fun d=>∫ u in (0:O)..1,cos (d*u);let L:O->O:=fun d=>∫ u in (0:O)..1,-(u*sin (d*u));let J:O->O:=fun d=>∫ u in (0:O)..1,-(u^2*cos (d*u));let hz:O:=(Kd-j)/2;have jk:0< hz:=by dsimp[hz];linarith
 have y:∀ d∈Icc 0 j,DA N (dN d) d/\DA dN (K d) d/\DA S (L d) d/\DA L (J d) d:=fun d g=>by
  have Q:∀ x∈Ioo (d-hz) (d+hz),∀ u∈Icc (0:O) 1,x*u∈Ioo (-Kd) Kd:=fun x n u m=>(by have qg:|x| < Kd:=abs_lt.mpr ⟨by dsimp[hz] at n;linarith[g.1,n.1,r,h6],by dsimp[hz] at n;linarith[g.2,n.2,r]⟩;exact abs_lt.mp (by rw[a3,Q6 m.1];nlinarith[o x,m.1,m.2,qg]));have jh:l s (Ioo (-Kd) Kd):=fun x n=>(Cw (z x n).1.continuousAt);have hg:l i (Ioo (-Kd) Kd):=fun x n=>(Cw (z x n).2.continuousAt);refine⟨?_,?_,?_,?_⟩
  . simpa only[Ja,N,dN] using Vw Wy jk (w:=fun _=>(1:O)) (F:=fun x u=>s (x*u)) (Fs:=fun x u=>u*i (x*u)) (M:=1/10^6) (fun _ _=>Wy) j1 (fun x n=>jh.comp (kM kI) fun u m=>Q x n u m) (kI.mul (hg.comp (kM kI) fun u m=>Q d ⟨by linarith,by linarith⟩ u m)) (fun x n u m=>by rw[a3,Q6 m.1.le];nlinarith[(v _ (Q x n u (e m))).2.1,o (i (x*u)),m.1,m.2]) (fun x n u m=>by have h:=(z (x*u) (Q x n u (e m))).1.comp x ((W7 x).mul_const u);exact (show i (x*u)*(1*u)=u*i (x*u) by ring)▸h)
  . simpa only[Ja,dN,K] using Vw Wy jk (w:=fun _=>(1:O)) (F:=fun x u=>u*i (x*u)) (Fs:=fun x u=>u^2*k (x*u)) (M:=1/10^6) (fun _ _=>Wy) j1 (fun x n=>kI.mul (hg.comp (kM kI) fun u m=>Q x n u m)) ((kI.pow 2).mul (h7.comp (kM kI) fun u m=>Q d ⟨by linarith,by linarith⟩ u m)) (fun x n u m=>by rw[a3,Q6 (q0 u)];have hi:u^2<=1:=(by nlinarith[m.1,m.2]);nlinarith[(v _ (Q x n u (e m))).2.2,o (k (x*u)),q0 u,hi]) (fun x n u m=>by have h:=((z (x*u) (Q x n u (e m))).2.comp x ((W7 x).mul_const u)).const_mul u;exact (show u*(k (x*u)*(1*u))=u^2*k (x*u) by ring)▸h)
  . simpa only[Ja,S,L] using Vw Wy jk (w:=fun _=>(1:O)) (F:=fun x u=>cos (x*u)) (Fs:=fun x u=>-(u*sin (x*u))) (M:=1) (fun _ _=>Wy) j1 (fun x _=>(Cc Wa) (kM kI)) ((kI.mul ((Cc Wb) (kM kI))).neg) (fun x _ u m=>by rw[Qo,a3,Q6 m.1.le];nlinarith[Wx (x*u),o (sin (x*u)),m.1,m.2]) (fun x _ u _=>by have h:=(W8 (x*u)).comp x ((W7 x).mul_const u);exact (show -sin (x*u)*(1*u)=-(u*sin (x*u)) by ring)▸h)
  . simpa only[Ja,L,J] using Vw Wy jk (w:=fun _=>(1:O)) (F:=fun x u=>-(u*sin (x*u))) (Fs:=fun x u=>-(u^2*cos (x*u))) (M:=1) (fun _ _=>Wy) j1 (fun x _=>(kI.mul ((Cc Wb) (kM kI))).neg) (((kI.pow 2).mul ((Cc Wa) (kM kI))).neg) (fun x _ u m=>by rw[Qo,a3,Q6 (q0 u)];have hi:u^2<=1:=(by nlinarith[m.1,m.2]);nlinarith[Ww (x*u),o (cos (x*u)),q0 u,hi]) (fun x _ u _=>by have h:=(((W9 (x*u)).comp x ((W7 x).mul_const u)).const_mul u).neg;exact (show -(u*(cos (x*u)*(1*u)))=-(u^2*cos (x*u)) by ring)▸h)
 have P:∀ d∈Icc 0 j,D d=N d/S d:=fun d g=>by
  rcases Jn g.1 with rfl | hαp
  . dsimp[D,N,S,s];simp
  . have hN:d*N d=∫ β in (0:O)..d,W β:=(by have jd:=V6 s (a:=(0:O)) (b:=1) (c:=d) hαp.ne';simp only[J9,Ja,smul_eq_mul] at jd;have h1:d*N d=∫ x in (0:O)..d,s x:=(by dsimp[N];rw[jd,← mul_assoc,mul_inv_cancel₀ hαp.ne',Jb]);rw[h1];exact i2 fun x n=>by rw[u0 hαp.le] at n;dsimp[s];rw[Q6 n.1]);have hS:d*S d=sin d:=(by have jd:=V6 cos (a:=(0:O)) (b:=1) (c:=d) hαp.ne';simp only[J9,Ja,smul_eq_mul] at jd;dsimp[S];rw[jd,integral_cos,sin_zero,Jc,← mul_assoc,mul_inv_cancel₀ hαp.ne',Jb]);dsimp[D];rw[if_neg hαp.ne',← hN,← hS,mul_div_mul_left _ _ hαp.ne']
 have hl:∀ d∈Icc 0 j,(1/2:O)<=S d:=fun d g=>by have qo:IntervalIntegrable (fun u=>cos (d*u)) volume 0 1:=(Ii ((Cc Wa) (kM kI))) Wy;have qk:=intervalIntegral.integral_mono_on Wy (j1 (c:=(1/2:O))) qo fun u m=>(by have h1:cos (π/4)<=cos (d*u):=Wd.antitoneOn ⟨Qj g.1 m.1,by nlinarith[g.1,g.2,m.1,m.2,r,hv,hs,hr,Z2]⟩ ⟨by linarith[Z2],by linarith[Z2]⟩ (by nlinarith[g.1,g.2,m.1,m.2,r,hv,hs,hr]);have h2:(1/2:O)<=cos (π/4):=(by rw[Real.cos_pi_div_four];nlinarith[s2 (by norm_num:(0:O)<=2),s1 2]);exact h2.trans h1);simpa[S] using qk
 have jq:∀ d∈Icc 0 j,
   |N d|<=1/10^6/\|dN d|<=1/10^6/\|K d|<=1/10^6 /\
   |S d|<=1/\|L d|<=1/\|J d|<=1:=fun d g=>by
  have j5:∀ {F:O->O} {C:O},(∀ u∈Ioc (0:O) 1,|F u|<=C)->|∫ u in (0:O)..1,F u|<=C:=fun {F C} hF=>by have h:=i4 (a:=(0:O)) (b:=1) (f:=F) (C:=C) fun u m=>(by rw[Q4 Wy] at m;rw[n2];exact hF u m);simpa[n2] using h
  have H:∀ u∈Ioc (0:O) 1,d*u∈Ioo (-Kd) Kd:=fun u m =>
   ⟨by nlinarith[g.1,m.1,q],by nlinarith[g.1,g.2,m.1,m.2,r]⟩
  refine⟨j5 fun u m=>(v _ (H u m)).1,j5 fun u m=>by rw[a3,Q5 m.1];nlinarith[(v _ (H u m)).2.1,o (i (d*u)),m.1,m.2],j5 fun u m=>by rw[a3,Q6 (q0 u)];have hi:u^2<=1:=(by nlinarith[m.1,m.2]);nlinarith[(v _ (H u m)).2.2,o (k (d*u)),q0 u,hi],j5 fun u _=>Ww _,j5 fun u m=>by rw[Qo,a3,Q5 m.1];nlinarith[Wx (d*u),o (sin (d*u)),m.1,m.2],j5 fun u m=>by rw[Qo,a3,Q6 (q0 u)];have hi:u^2<=1:=(by nlinarith[m.1,m.2]);nlinarith[Ww (d*u),o (cos (d*u)),q0 u,hi]⟩
 have jn:l K (Icc 0 j):=F9 Wy ((kS.pow 2).mul (h7.comp (kF.mul kS) fun p hp =>
   ⟨by nlinarith[hp.1.1,hp.2.1,q],by nlinarith[hp.1.1,hp.1.2,hp.2.1,hp.2.2,r]⟩))
 have jm:l J (Icc 0 j):=F9 Wy (((kS.pow 2).mul ((Cc Wa) (kF.mul kS))).neg);let Y:O->O:=fun d=>(dN d*S d-N d*L d)/S d^2;let E:O->O:=fun d=>((K d*S d-N d*J d)*S d-2*(dN d*S d-N d*L d)*L d)/S d^3;have je:∀ d∈Icc 0 j,DW D (Y d) (Icc 0 j) d /\DW Y (E d) (Icc 0 j) d:=fun d g=>(by obtain⟨h1,h2,h3,h4⟩:=y d g;have Z:0< S d:=(by linarith[hl d g]);have qj:DA (fun x=>N x/S x) (Y d) d:=h1.div h3 Z.ne';have qi:DA Y (E d) d:=(by have jz:DA (fun x=>dN x*S x-N x*L x) (K d*S d-N d*J d) d:=(by have h:=(h2.mul h3).sub (h1.mul h4);exact (show (K d*S d+dN d*L d)-(dN d*L d+N d*J d)=K d*S d-N d*J d by ring)▸h);have q7:DA (fun x=>S x^2) (2*S d*L d) d:=(by have h:=h3.pow 2;exact (show (↑(2:ℕ):O)*S d^(2-1)*L d=2*S d*L d by norm_num)▸h);have hq:=jz.div q7 (Z0 (Qk Z 2));have j9:((K d*S d-N d*J d)*S d^2-(dN d*S d-N d*L d)*(2*S d*L d))/(S d^2)^2=E d:=(by dsimp[E];field_simp[Z.ne']);exact j9▸hq);exact⟨(Dw qj).congr (fun x n=>P x n) (P d g),(Dw qi)⟩);have jc:l E (Icc 0 j):=(by have cN:l N (Icc 0 j):=fun d g=>(Cw (y d g).1.continuousAt);have qs:l dN (Icc 0 j):=fun d g=>(Cw (y d g).2.1.continuousAt);have cS:l S (Icc 0 j):=fun d g=>(Cw (y d g).2.2.1.continuousAt);have qe:l L (Icc 0 j):=fun d g=>(Cw (y d g).2.2.2.continuousAt);exact ((((jn.mul cS).sub (cN.mul jm)).mul cS).sub ((kM ((qs.mul cS).sub (cN.mul qe))).mul qe)).div (cS.pow 3) fun d g=>Z0 (Qk (by linarith[hl d g]) 3));let dD:O->O:=fun d=>if d< j then Y d else h9 d-h8 d;let h5:O->O:=fun d=>if d< j then E d else he d-hd d;have hm:=Hy hw ho (by linarith[r,j6]) je jc (fun d g=>⟨(qc d g).sub (q4 d g),(qr d g).sub (qh d g)⟩) (q2.sub q1) A
 have jf:∀ d∈Icc 0 (π/2),DW D (dD d) (Icc 0 (π/2)) d /\DW dD (h5 d) (Icc 0 (π/2)) d /\
   |D d|<=1/10^4/\|dD d|<=1/10^4/\|h5 d|<=1/10^4:=fun d g=>by
  refine⟨(hm.1 d g).1,(hm.1 d g).2,?_⟩
  by_cases hlt:d< j
  .
   obtain⟨hN,qa,q9,hS,q3,q8⟩:=jq d ⟨g.1,hlt.le⟩;have qb:=hl d ⟨g.1,hlt.le⟩;have Z:0< S d:=(by linarith);refine⟨?_,?_,?_⟩
   . rw[P d ⟨g.1,hlt.le⟩,Qn,Q5 Z];exact (d1 hN Z.le).trans ((d2 (by norm_num) (by norm_num) qb).trans (by norm_num))
   .
    dsimp[dD,Y];rw[if_pos hlt,Qn,Q5 (Qk Z 2)]
    have jb:|dN d*S d-N d*L d|<=2/10^6:=(Qm _ _).trans (by
     rw[a3,a3];nlinarith[qa,hS,hN,q3,o (dN d),o (N d),o (S d),o (L d)])
    exact (d1 jb (Qk Z 2).le).trans ((d2 (by norm_num) (by norm_num) (by nlinarith:(1/4:O)<=S d^2)).trans (by norm_num))
   .
    dsimp[h5,E];rw[if_pos hlt,Qn,Q5 (Qk Z 3)]
    have h1:|K d*S d-N d*J d|<=2/10^6:=(Qm _ _).trans (by
     rw[a3,a3];nlinarith[q9,hS,hN,q8,o (K d),o (N d),o (S d),o (J d)])
    have h2:|dN d*S d-N d*L d|<=2/10^6:=(Qm _ _).trans (by
     rw[a3,a3];nlinarith[qa,hS,hN,q3,o (dN d),o (N d),o (S d),o (L d)])
    have jb:|(K d*S d-N d*J d)*S d-2*(dN d*S d-N d*L d)*L d|<=6/10^6:=(Qm _ _).trans (by
     rw[a3,a3,a3,Yc];have ha:|K d*S d-N d*J d| *|S d|<=2/10^6:=(by nlinarith[h1,hS,o (S d),o (K d*S d-N d*J d)]);have hb:2*|dN d*S d-N d*L d| *|L d|<=4/10^6:=(by nlinarith[h2,q3,o (L d),o (dN d*S d-N d*L d)]);linarith)
    have qq:(1/8:O)<=S d^3:=(by have:(1/4:O)<=S d^2:=(by nlinarith);nlinarith);exact (d1 jb (Qk Z 3).le).trans ((d2 (by norm_num) (by norm_num) qq).trans (by norm_num))
  . push Not at hlt;have q6:Vx< d:=l3 ho hlt;have j4:=jp d ⟨q6.le,g.2⟩;refine⟨?_,by dsimp[dD];rw[if_neg (Jm.mpr hlt)];exact (Qm _ _).trans (by linarith[j4.2.1,j4.2.2.2.2.1]),by dsimp[h5];rw[if_neg (Jm.mpr hlt)];exact (Qm _ _).trans (by linarith[j4.2.2.1,j4.2.2.2.2.2])⟩;rw[A d ⟨q6.le,g.2⟩,show U d-R d=(U d-1)-(R d-1) by ring];exact (Qm _ _).trans (by linarith[j4.1,j4.2.2.2.1])
 have jo:l h5 (Icc 0 (π/2)):=hm.2;have ju:dD 0=0:=by dsimp[dD,Y,dN,L,i];rw[if_pos h6];simp[hc]
 have ji:∀ d∈Icc 0 (π/2),dD d*sin d+D d*cos d=W d:=fun d g=>by
  rcases Jn g.1 with rfl | hαp
  . simp[ju,D]
  .
   rcases lt_or_eq_of_le g.2 with hα2 | rfl
   . have h1:DA (fun x=>D x*sin x) (dD d*sin d+D d*cos d) d:=((jf d g).1.hasDerivAt (Q3 hαp hα2)).mul (W9 d);have h2:DA (fun x=>∫ β in (0:O)..x,W β) (W d) d:=Jq ((Ii (hf.mono (W3 hα2.le))) hαp.le) ((hf.mono e).stronglyMeasurableAtFilter Yt d ⟨hαp,hα2⟩) (hf.continuousAt (Q3 hαp hα2));have qn:(fun x=>D x*sin x) =ᶠ[𝓝 d] fun x=>∫ β in (0:O)..x,W β:=Qx (W0 hαp hα2) fun x n=>(by dsimp[D];rw[if_neg n.1.ne',div_mul_cancel₀ _ (Z0 (Ws n.1 (by linarith[n.2,Z2])))]);exact (h1.congr_of_eventuallyEq qn.symm).unique h2
   . have qm:j<=π/2:=(by linarith);rw[A _ ⟨by linarith,Qe⟩,jr _ ⟨by linarith,Qe⟩];dsimp[dD];rw[if_neg (Jm.mpr qm)]
 exact⟨D,dD,h5,jf,jo,ju,A,ji⟩
set_option maxHeartbeats 500000 in
lemma Gc {r m n:O->O} (h1:∀ i∈Icc 0 (π/2),DW r (m i) (Icc 0 (π/2)) i) (h2:∀ i∈Icc 0 (π/2),DW m (n i) (Icc 0 (π/2)) i) (ja:∀ i∈Icc 0 (π/2),|r i-1|<=1/100/\|m i|<=1/100/\|n i|<=1/100) (jn:m 0=0) (R:∀ i∈Icc D3 (π/2),r i=1) :
  let X:O->O:=fun i=>r i*cos i;let Y:O->O:=fun i=>r i*sin i;(∀ i∈Ioc 0 (π/2),m i*cos i-r i*sin i<0) /\
  ∃ g dg:O->O,(∀ i∈Icc 0 (π/2),g (X i)=Y i) /\l g (Icc 0 (r 0))/\g (r 0)=0/\g 0=1 /\(∀ b∈Icc 0 (r 0),0<=g b/\g b<=1) /\(∀ b∈Ico 0 (r 0),0< g b) /\(∀ b∈Icc 0 Kh,g b=√(1-b^2)) /\(∀ b∈Ioo 0 (r 0),DA g (dg b) b/\dg b<0) /\l dg (Ioo 0 (r 0)) /\SA dg (Ioo 0 (r 0)):=by
 intro X Y;obtain⟨Z,B,h8,h7,h9,ha,hv,hs,hu,hr,jm,js⟩:=Kj;have z:(0:O)<π/2:=(by linarith[Z2]);have w:∀ i∈Icc 0 (π/2),99/100<=r i/\r i<=101/100:=fun i d=>(by have:=sA (ja i d).1;exact⟨by linarith,by linarith⟩);have jc:0< r 0:=(by linarith[(w 0 ⟨Qe,Yz z⟩).1]);have hf:∀ i∈Icc 0 (π/2),(1/2:O)*i<=sin i:=fun i d=>(by have h:=Real.mul_le_sin d.1 d.2;have jt:(1/2:O)<=2/π:=(by rw[Z8 (by norm_num) Z2];linarith[pi_lt_four]);nlinarith[d.1]);let T:O->O:=fun i=>m i*cos i-r i*sin i;let dY:O->O:=fun i=>m i*sin i+r i*cos i;have D:∀ i∈Ioc 0 (π/2),T i<0:=fun i d=>(by have F:i∈Icc 0 (π/2):=⟨d.1.le,d.2⟩;have ji:|m i|<=(1/100)*i:=(by have h:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=Icc 0 (π/2)) (f:=m) (f':=n) (C:=1/100) (fun x hx=>h2 x hx) (fun x hx=>by rw[n2];exact (ja x hx).2.2) (c0 _ _) ⟨Qe,Yz z⟩ F;simpa[n2,jn,Q5 d.1] using h);have jo:|m i*cos i|<=(1/100)*i:=(by rw[a3];nlinarith[ji,Ww i,o (m i),o (cos i)]);have h1:=(sA jo).2;have h2:=hf i F;have h3:=(w i F).1;dsimp[T];nlinarith[d.1]);have K:∀ i∈Icc 0 (π/2),DW X (T i) (Icc 0 (π/2)) i:=fun i d=>by have h:=(h1 i d).mul (Dw (W8 i));exact (show m i*cos i+r i*(-sin i)=T i by dsimp[T];ring)▸h
 have hc:∀ i∈Icc 0 (π/2),DW Y (dY i) (Icc 0 (π/2)) i:=fun i d =>
  (h1 i d).mul (Dw (W9 i))
 have k:SA X (Icc 0 (π/2)):=We (c0 _ _) (fun i d=>(K i d).continuousWithinAt) fun i d=>(by rw[W6] at d;rw[((K i (e d)).hasDerivAt (Q3 d.1 d.2)).deriv];exact D i ⟨d.1,Yz d.2⟩);have hn:X 0=r 0:=(by dsimp[X];simp);have h4:X (π/2)=0:=(by dsimp[X];simp);have hd:Icc 0 (r 0)⊆X '' Icc 0 (π/2):=(by have h:=Wh z.le (fun i d=>(K i d).continuousWithinAt);rwa[h4,hn] at h);let a:O->O:=Yo X (Icc 0 (π/2))
 have j:∀ b∈Icc 0 (r 0),a b∈Icc 0 (π/2):=fun b c =>
  Ym (hd c)
 have p:∀ b∈Icc 0 (r 0),X (a b)=b:=fun b c =>
  Yn (hd c)
 have E:∀ i∈Icc 0 (π/2),a (X i)=i:=fun i d =>
  k.injOn (j (X i) ⟨by rw[← h4];exact k.antitoneOn d ⟨z.le,Qe⟩ d.2,by rw[← hn];exact k.antitoneOn ⟨Qe,Yz z⟩ d d.1⟩) d (p (X i) ⟨by rw[← h4];exact k.antitoneOn d ⟨z.le,Qe⟩ d.2,by rw[← hn];exact k.antitoneOn ⟨Qe,Yz z⟩ d d.1⟩)
 have jd:SA a (Icc 0 (r 0)):=fun x hx y hy jw=>by
  by_contra hle;push Not at hle
  have:=k.antitoneOn (j x hx) (j y hy) hle
  rw[p x hx,p y hy] at this;linarith
 have N:l a (Icc 0 (r 0)):=fun A Q=>by
  refine Ju.mpr fun ε ju=>?_
  let u:=a A;have J:=j A Q;let h6:=max 0 (u-ε/2);let h5:=min (π/2) (u+ε/2);have hk:h6∈Icc 0 (π/2):=⟨Qc _ _,max_le z.le (by linarith[J.2])⟩;have hj:h5∈Icc 0 (π/2):=⟨Y7 z.le (by linarith[J.1]),Qa _ _⟩;let M:=if 0< u then X h6-A else 1;let L:=if u<π/2 then A-X h5 else 1
  have hp:0< M:=by
   dsimp[M];split_ifs with h0
   . have S:h6< u:=max_lt h0 (by linarith);rw[← p A Q];linarith[k hk J S]
   . exact Wz
  have ho:0< L:=by
   dsimp[L];split_ifs with h2
   . have S:u< h5:=Y6 h2 (by linarith);rw[← p A Q];linarith[k J hj S]
   . exact Wz
  refine⟨min M L,Y6 hp ho,fun b c hb=>?_⟩
  rw[dist_eq] at hb ⊢;have j9:|b-A| < M:=l3 hb (Qa _ _);have j8:|b-A| < L:=l3 hb (Qb _ _)
  have jy:u-ε/2<=a b:=by
   by_cases h0:0< u
   .
    dsimp[M] at j9;rw[if_pos h0] at j9;have S:b< X h6:=by linarith[(abs_lt.mp j9).2]
    have j4:h6<=a b:=by
     by_contra h;push Not at h
     have:=k (j b c) hk h;rw[p b c] at this;linarith
    exact l2 (Qd _ _) j4
   . push Not at h0;linarith[(j b c).1]
  have jz:a b<=u+ε/2:=by
   by_cases h2:u<π/2
   .
    dsimp[L] at j8;rw[if_pos h2] at j8;have S:X h5< b:=by linarith[(abs_lt.mp j8).1]
    have j4:a b<=h5:=by
     by_contra h;push Not at h
     have:=k hj (j b c) h;rw[p b c] at this;linarith
    exact l2 j4 (Qb _ _)
   . push Not at h2;linarith[(j b c).2]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩
 let g:O->O:=fun b=>Y (a b);let dg:O->O:=fun b=>dY (a b)/T (a b)
 have G:∀ b∈Ioo 0 (r 0),a b∈Ioo 0 (π/2):=fun b c=>by
  have hm:=j b (e c);refine⟨Y8 hm.1 fun j5=>?_,Y8 hm.2 fun j5=>?_⟩
  . have:=p b (e c);rw[← j5,hn] at this;linarith[c.2]
  . have:=p b (e c);rw[j5,h4] at this;linarith[c.1]
 have U:∀ b∈Ioo 0 (r 0),DA a (T (a b))⁻¹ b:=fun b c =>
  (Bw K j p N (e c) (Z1 (D _ ⟨(G b c).1,Yz (G b c).2⟩))).hasDerivAt (Q3 c.1 c.2)
 have v:∀ b∈Ioo 0 (r 0),DA g (dg b) b /\DA dg ((r (a b)^2+2*m (a b)^2-r (a b)*n (a b))/T (a b)^3) b:=fun b c=>(by have q:=G b c;have F:=e q;have j3:T (a b)≠0:=Z1 (D _ ⟨q.1,Yz q.2⟩);have j2:=(h1 (a b) F).hasDerivAt (Q3 q.1 q.2);have hz:=(h2 (a b) F).hasDerivAt (Q3 q.1 q.2);have jp:=(hc (a b) F).hasDerivAt (Q3 q.1 q.2);have jr:DA g (dg b) b:=(by have h:=jp.comp b (U b c);dsimp[g,dg];rwa[div_eq_mul_inv]);have j7:DA T ((n (a b)-r (a b))*cos (a b)-2*m (a b)*sin (a b)) (a b):=(by have h:=(hz.mul (W8 (a b))).sub (j2.mul (W9 (a b)));exact (show (n (a b)*cos (a b)+m (a b)*(-sin (a b))) - (m (a b)*sin (a b)+r (a b)*cos (a b)) =(n (a b)-r (a b))*cos (a b)-2*m (a b)*sin (a b) by ring)▸h);have j6:DA dY ((n (a b)-r (a b))*sin (a b)+2*m (a b)*cos (a b)) (a b):=(by have h:=(hz.mul (W9 (a b))).add (j2.mul (W8 (a b)));exact (show (n (a b)*sin (a b)+m (a b)*cos (a b)) + (m (a b)*cos (a b)+r (a b)*(-sin (a b))) =(n (a b)-r (a b))*sin (a b)+2*m (a b)*cos (a b) by ring)▸h);have hq:=(j6.div j7 j3).comp b (U b c);have jg:(((n (a b)-r (a b))*sin (a b)+2*m (a b)*cos (a b))*T (a b) - dY (a b)*((n (a b)-r (a b))*cos (a b)-2*m (a b)*sin (a b)))/T (a b)^2 * (T (a b))⁻¹=(r (a b)^2+2*m (a b)^2-r (a b)*n (a b))/T (a b)^3:=(by have hg:((n (a b)-r (a b))*sin (a b)+2*m (a b)*cos (a b))*T (a b) - dY (a b)*((n (a b)-r (a b))*cos (a b)-2*m (a b)*sin (a b)) =r (a b)^2+2*m (a b)^2-r (a b)*n (a b):=(by dsimp[T,dY];linear_combination (r (a b)^2+2*m (a b)^2-r (a b)*n (a b))*Wt (a b));rw[hg];field_simp[j3]);exact⟨jr,jg▸hq⟩);have P:SA dg (Ioo 0 (r 0)):=We (convex_Ioo _ _) (fun b c=>(Cw (v b c).2.continuousAt)) fun b c=>(by rw[interior_Ioo] at c;rw[(v b c).2.deriv];have q:=G b c;have F:=e q;have hg:0< r (a b)^2+2*m (a b)^2-r (a b)*n (a b):=(by have h1:=w _ F;have h2:=sA (ja _ F).2.2;nlinarith[q0 (m (a b))]);have jl:T (a b)^3<0:=(by have h1:=D _ ⟨q.1,Yz q.2⟩;have h2:0< T (a b)^2:=sq_pos_of_neg h1;nlinarith);exact div_neg_of_pos_of_neg hg jl);have H:∀ b∈Icc 0 Kh,g b=√(1-b^2):=fun b c=>by have d:arccos b∈Icc D3 (π/2):=⟨by dsimp[D3];rw[← (K9 (by linarith[Vf.2.1]:(0:O)<=1-V)).2.2.1];exact Wj c.2,by rw[← Wk];exact Wj c.1⟩;have je:arccos b∈Icc 0 (π/2):=⟨by linarith[d.1,hv,hs,hu,hr],d.2⟩;have jb:X (arccos b)=b:=(by dsimp[X];rw[R _ d,Jb,Wn (by linarith[c.1]) (by linarith[c.2,h8,h7,h9,ha])]);change Y (a b)=√(1-b^2);rw[show a b=arccos b by conv_lhs=>rw[← jb];exact E _ je];dsimp[Y];rw[R _ d,Jb,sin_arccos]
 have hw:Kh< r 0:=by
  have h1:Kh<99/100:=by
   have:Kh=cos D3:=(K9 (by linarith[Vf.2.1]:(0:O)<=1-V)).1.symm
   dsimp[Kh,xo];rw[J4 (sP (by positivity))];have jv:(1/2:O)<=1-V:=(by dsimp[V];norm_num);have jx:(100/99:O)^2<1+(1-V)^2:=(by nlinarith);nlinarith[s2 (by positivity:(0:O)<=1+(1-V)^2),s1 (1+(1-V)^2)]
  linarith[(w 0 ⟨Qe,Yz z⟩).1]
 have hh:∀ b∈Ioo 0 (r 0),dg b<0:=fun b c=>by
  by_cases S:b< Kh
  . have hl:g =ᶠ[𝓝 b] fun t=>√(1-t^2):=Qx (W0 c.1 S) fun t ht=>H t ⟨ht.1.le,Yz ht.2⟩;have W:0<1-b^2:=(by nlinarith[c.1,S,h8,h7,h9,ha]);have hi:DA (fun t=>√(1-t^2)) (-b/√(1-b^2)) b:=(by have h1:DA (fun t=>1-t^2) (-2*b) b:=(by have h:=((W7 b).pow 2).const_sub 1;exact (show -((↑(2:ℕ):O)*b^(2-1)*1)=-2*b by norm_num)▸h);exact (show (-2*b)/(2*√(1-b^2))=-b/√(1-b^2) by ring)▸(h1.sqrt W.ne'));rw[(v b c).1.unique (hi.congr_of_eventuallyEq hl)];exact div_neg_of_neg_of_pos (by linarith[c.1]) (sP W)
  . push Not at S;have jf:Kh/2∈Ioo 0 (r 0):=⟨by linarith[Z,B],by linarith[Z,B,hw]⟩;have jj:Kh/2< b:=(by linarith[Z,B]);have hl:g =ᶠ[𝓝 (Kh/2)] fun t=>√(1-t^2):=Qx (W0 (by linarith[Z,B]) (by linarith[Z,B])) fun t ht=>H t ⟨ht.1.le,Yz ht.2⟩;have W:0<1-(Kh/2)^2:=(by nlinarith[Z,B,h8,h7,h9,ha]);have hi:DA (fun t=>√(1-t^2)) (-(Kh/2)/√(1-(Kh/2)^2)) (Kh/2):=(by have h1:DA (fun t=>1-t^2) (-2*(Kh/2)) (Kh/2):=(by have h:=((W7 (Kh/2)).pow 2).const_sub 1;exact (show -((↑(2:ℕ):O)*(Kh/2)^(2-1)*1)=-2*(Kh/2) by norm_num)▸h);exact (show (-2*(Kh/2))/(2*√(1-(Kh/2)^2))=-(Kh/2)/√(1-(Kh/2)^2) by ring)▸(h1.sqrt W.ne'));have jk:dg (Kh/2)<0:=(by rw[(v (Kh/2) jf).1.unique (hi.congr_of_eventuallyEq hl)];exact div_neg_of_neg_of_pos (by linarith[Z,B]) (sP W));exact l1 (P jf c jj) jk
 refine⟨D,g,dg,fun i d=>by dsimp[g];rw[E i d],(show l Y (Icc 0 (π/2)) from fun i d=>(hc i d).continuousWithinAt).comp N j,by dsimp[g];rw[← hn,E 0 ⟨Qe,Yz z⟩];dsimp[Y];simp,by dsimp[g];rw[← h4,E (π/2) ⟨z.le,Qe⟩];dsimp[Y];rw[R _ ⟨by linarith,Qe⟩];simp,fun b c=>?_,fun b c=>?_,H,fun b c=>⟨(v b c).1,hh b c⟩,fun b c=>(Cw (v b c).2.continuousAt),P⟩
 .
  have d:=j b c;have jh:0<=sin (a b):=Wq d.1 (by linarith[d.2,Z2]);refine⟨Qj (by linarith[(w _ d).1]) jh,?_⟩
  by_cases hta:D3<=a b
  . dsimp[g,Y];rw[R _ ⟨hta,d.2⟩,Jb];exact Wv _
  . push Not at hta;have he:sin (a b)<=√2/2:=(by rw[← Real.sin_pi_div_four];exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith[d.1,Z2],d.2⟩ ⟨by linarith[Z2],by linarith[Z2]⟩ (by linarith));have jq:√2/2<=(3/4:O):=(by nlinarith[s2 (by norm_num:(0:O)<=2),s1 2]);dsimp[g,Y];nlinarith[(w _ d).2,jh,he,jq]
 .
  rcases Jn c.1 with rfl | hξp
  . rw[H 0 ⟨Qe,by linarith[Z,B]⟩];norm_num
  . have q:=G b ⟨hξp,c.2⟩;exact Qi (by linarith[(w _ (e q)).1]) (Ws q.1 (by linarith[q.2,Z2]))
lemma Gd {E k:O->O} {a b c d L i:O} (Q:0< L) (p:∀ x∈Icc a b,DW E (k x) (Icc a b) x) (D:∀ x∈Icc a b,L<=|k x|) (v:Icc c d⊆E '' Icc a b) (j:i∈Ioo c d) :
  let g:=Yo E (Icc a b);DA g (k (g i))⁻¹ i:=by
 intro g
 have n:∀ y∈Icc c d,g y∈Icc a b/\E (g y)=y:=fun y u =>
  ⟨Ym (v u),Yn (v u)⟩
 have J:∀ h∈Icc c d,∀ f∈Icc c d,L*|g h-g f|<=|h-f|:=fun h A f w=>by
  have s:=n h A;have q:=n f w
  rcases Yp (g h) (g f) with hlt | heq | hgt
  . obtain⟨F,t,H⟩:=Jo E k hlt (fun x m=>(p x ⟨l2 s.1.1 m.1,l2 m.2 q.1.2⟩).continuousWithinAt.mono fun z G=>⟨l2 s.1.1 G.1,l2 G.2 q.1.2⟩) (fun x m=>(p x ⟨l2 s.1.1 m.1.le,l2 m.2.le q.1.2⟩).hasDerivAt (Q3 (l4 s.1.1 m.1) (l3 m.2 q.1.2)));rw[s.2,q.2,J5 (Z0 (sQ hlt))] at H;have M:=D F ⟨l2 s.1.1 t.1.le,l2 t.2.le q.1.2⟩;have N:|f-h|=|k F| *|g f-g h|:=(by rw[← a3,H]);rw[Jw h f,Jw (g h) (g f),N];exact d4 M (o _)
  . rw[heq,Jd,Yd,J9];exact o _
  . obtain⟨F,t,H⟩:=Jo E k hgt (fun x m=>(p x ⟨l2 q.1.1 m.1,l2 m.2 s.1.2⟩).continuousWithinAt.mono fun z G=>⟨l2 q.1.1 G.1,l2 G.2 s.1.2⟩) (fun x m=>(p x ⟨l2 q.1.1 m.1.le,l2 m.2.le s.1.2⟩).hasDerivAt (Q3 (l4 q.1.1 m.1) (l3 m.2 s.1.2)));rw[s.2,q.2,J5 (Z0 (sQ hgt))] at H;have M:=D F ⟨l2 q.1.1 t.1.le,l2 t.2.le s.1.2⟩;have N:|h-f|=|k F| *|g h-g f|:=(by rw[← a3,H]);rw[N];exact d4 M (o _)
 have B:l g (Icc c d):=fun y u =>
  Ju.mpr fun r S=>⟨L*r,by positivity,fun x m P=>by rw[dist_eq] at P ⊢;have:=J x m y u;nlinarith only[Q,P,this]⟩
 have K:k (g i)≠0:=fun R=>(by have:=D (g i) (n i (e j)).1;rw[R,Yd] at this;linarith);exact (Bw p (fun y u=>(n y u).1) (fun y u=>(n y u).2) B (e j) K).hasDerivAt (Q3 j.1 j.2)
set_option maxHeartbeats 600000 in
lemma G9 {f df:O->O} {a b s c Vo j:O} (J:a<0) (H:0< b) (hs:0< s) (G:l f (Icc a b)) (jb:∀ d∈Icc a b,0<=f d) (hb:∀ d∈Ioo a b,0< f d) (j7:ConcaveOn O (Icc a b) f) (X:∀ d∈Ioo a b,DA f (df d) d) (hr:l df (Ioo a b)) (hc:∀ d∈Ioo a 0,0< df d) (he:∀ d∈Ioo 0 b,df d<0) (R:a< Vo/\Vo<0) (Q:0< j/\j< b) (jg:f Vo=-(s*Vo+c)) (jf:f j=s*j+c) (ji:∫ d in Vo..j,√(f d^2-(s*d+c)^2)=(π/2)*xo s) (jt:∫ d in Vo..j,(s*d+c)/√(f d^2-(s*d+c)^2)=0) : 2*√(1+s^2)*(∫ d in Icc a b,√(max 0 (f d^2-(s*d+c)^2)))=π /\∀ h:O,(∫ d in Icc a b,√(max 0 (f d^2-(s*d+h)^2))) <=∫ d in Icc a b,√(max 0 (f d^2-(s*d+c)^2)):=by
 have jm:∀ {h N P:O},a< N->N<0->0< P->P< b ->f N=-(s*N+h)->f P=s*P+h ->(∀ d∈Icc N P,(4*f N*f P/(P-N)^2)*((d-N)*(P-d))<=f d^2-(s*d+h)^2) /\(∀ d∈Icc a b,d ∉ Icc N P->f d^2-(s*d+h)^2<=0):=fun {h N P} ho h0 Z hl jr jq=>by
  have hv:N< P:=l1 h0 Z;have q9:0< f N:=hb N ⟨ho,l1 h0 H⟩;have q8:0< f P:=hb P ⟨l1 J Z,hl⟩;refine⟨fun d i=>?_,fun d i ql=>?_⟩
  . let t:=(d-N)/(P-N);have qs:0<=t:=Qh (by linarith[i.1]) (by linarith);have v1:t<=1:=(J2 (by linarith)).mpr (by linarith[i.2]);have jj:(1-t)*N+t*P=d:=(by dsimp[t];field_simp[Z0 (sQ hv)];ring);have jd:=j7.2 ⟨ho.le,Yz (l1 h0 H)⟩ ⟨Yz (l1 J Z),Yz hl⟩ (show 0<=1-t by linarith) qs (by ring);rw[smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,jj] at jd;have jo:s*d+h=(1-t)*(s*N+h)+t*(s*P+h):=(by rw[← jj];ring);have jn:s*d+h=-(1-t)*f N+t*f P:=(by rw[jo,show s*N+h=-f N by linarith only[jr],← jq];ring);have Y:2*f P*t<=f d+(s*d+h):=(by linarith only[jd,jn]);have h2:2*f N*(1-t)<=f d-(s*d+h):=(by linarith only[jd,jn]);have qz:=Q9 Y h2 (by positivity) (by linarith[show 0<=2*f P*t by positivity]);have v0:(2*f P*t)*(2*f N*(1-t))=(4*f N*f P/(P-N)^2)*((d-N)*(P-d)):=(by dsimp[t];field_simp[Z0 (sQ hv)];ring);linarith[show (f d+(s*d+h))*(f d-(s*d+h))=f d^2-(s*d+h)^2 by ring]
  .
   have jw:d< N\/P< d:=by by_contra h;push Not at h;exact ql ⟨h.1,h.2⟩
   rcases jw with hlt | hgt
   .
    have q6:StrictMonoOn (fun x=>f x+s*x) (Icc a N):=Wf (c0 _ _) ((G.mono (W3 (Yz (l1 h0 H)))).add (kM kI)) fun x hx=>(by rw[W6] at hx;have hd:DA (fun x=>f x+s*x) (df x+s) x:=(X x ⟨hx.1,l1 hx.2 (l1 h0 H)⟩).add (by simpa using (W7 x).const_mul s);rw[hd.deriv];linarith[hc x ⟨hx.1,l1 hx.2 h0⟩]);have Y:f d+s*d+h<0:=by have:=q6 ⟨i.1,Yz hlt⟩ ⟨ho.le,Qe⟩ hlt;linarith
    have h2:0< f d-(s*d+h):=by
     have:s*d+h< s*N+h:=by nlinarith
     linarith[jb d i]
    nlinarith[show f d^2-(s*d+h)^2=(f d+s*d+h)*(f d-(s*d+h)) by ring]
   .
    have qe:SA (fun x=>f x-s*x) (Icc P b):=We (c0 _ _) ((G.mono (W2 (Yz (l1 J Z)))).sub (kM kI)) fun x hx=>(by rw[W6] at hx;have hd:DA (fun x=>f x-s*x) (df x-s) x:=(X x ⟨l1 J (l1 Z hx.1),hx.2⟩).sub (by simpa using (W7 x).const_mul s);rw[hd.deriv];linarith[he x ⟨l1 Z hx.1,hx.2⟩]);have Y:f d-(s*d+h)<0:=by have:=qe ⟨Qe,Yz hl⟩ ⟨hgt.le,i.2⟩ hgt;linarith
    have h2:0< f d+(s*d+h):=by
     have:s*P+h< s*d+h:=by nlinarith
     linarith[jb d i]
    nlinarith[show f d^2-(s*d+h)^2=(f d+(s*d+h))*(f d-(s*d+h)) by ring]
 have j6:∀ {h N P:O},a< N->N<0->0< P->P< b ->f N=-(s*N+h)->f P=s*P+h ->(∫ d in Icc a b,√(max 0 (f d^2-(s*d+h)^2))) =∫ d in N..P,√(f d^2-(s*d+h)^2):=fun {h N P} ho h0 Z hl jr jq=>by
  obtain⟨q7,qj⟩:=jm ho h0 Z hl jr jq;have hv:N< P:=l1 h0 Z;have qh:Icc N P⊆Icc a b:=W1 ho.le hl.le
  have Y:(∫ d in Icc a b,√(max 0 (f d^2-(s*d+h)^2))) =∫ d in Icc N P,√(max 0 (f d^2-(s*d+h)^2)):=by
   rw[← Zk m0,← Zk m0];congr 1;ext d
   by_cases Y:d∈Icc a b <;> by_cases h2:d∈Icc N P <;> simp only[indicator,Y,h2,↓reduceIte]
   . rw[Y0 (qj d Y h2),sqrt_zero]
   . exact absurd (qh h2) Y
  rw[Y,i1 hv.le,← Zv];refine n3 m0 fun d i=>?_;have q9:0< f N:=hb N ⟨ho,l1 h0 H⟩;have q8:0< f P:=hb P ⟨l1 J Z,hl⟩;have qu:0<=f d^2-(s*d+h)^2:=l2 (Qj (by positivity) (Qj (by linarith[i.1]) (by linarith[i.2]))) (q7 d i);rw[max_eq_right qu]
 have ht:2*√(1+s^2)*(∫ d in Icc a b,√(max 0 (f d^2-(s*d+c)^2)))=π:=(by rw[j6 R.1 R.2 Q.1 Q.2 jg jf,ji];dsimp[xo];field_simp[Z0 (sP (by positivity:(0:O)<1+s^2))]);let B:O:=min (min ((Vo-a)/2) (-Vo/2)) (min (j/2) ((b-j)/2));have hf:0< B:=Y6 (Y6 (by linarith[R.1]) (by linarith[R.2])) (Y6 (by linarith[Q.1]) (by linarith[Q.2]));have jz:B<=min ((Vo-a)/2) (-Vo/2):=Qa _ _;have jy:B<=min (j/2) ((b-j)/2):=Qb _ _;have v:a< Vo-B:=(by linarith only[l2 jz (Qa _ _),R.1]);have r:Vo+B<0:=(by linarith only[l2 jz (Qb _ _),R.2]);have p:0< j-B:=(by linarith only[l2 jy (Qa _ _),Q.1]);have n:j+B< b:=(by linarith only[l2 jy (Qb _ _),Q.2]);let F:O->O:=fun d=>f d+s*d;let E:O->O:=fun d=>f d-s*d
 have W:∀ d∈Icc (Vo-B) (Vo+B),DW F (df d+s) (Icc (Vo-B) (Vo+B)) d:=fun d i =>
  (Dw ((X d ⟨by linarith only[i.1,v],by linarith only[i.2,r,H]⟩).add (by simpa using (W7 d).const_mul s)))
 have U:∀ d∈Icc (j-B) (j+B),DW E (df d-s) (Icc (j-B) (j+B)) d:=fun d i =>
  (Dw ((X d ⟨by linarith only[i.1,p,J],by linarith only[i.2,n]⟩).sub (by simpa using (W7 d).const_mul s)))
 have h6:StrictMonoOn F (Icc (Vo-B) (Vo+B)):=Wf (c0 _ _) (fun d i=>(W d i).continuousWithinAt) fun d i=>(by rw[W6] at i;rw[((W d (e i)).hasDerivAt (Q3 i.1 i.2)).deriv];linarith only[hs,hc d ⟨by linarith only[i.1,v],by linarith only[i.2,r]⟩]);have h5:SA E (Icc (j-B) (j+B)):=We (c0 _ _) (fun d i=>(U d i).continuousWithinAt) fun d i=>(by rw[W6] at i;rw[((U d (e i)).hasDerivAt (Q3 i.1 i.2)).deriv];linarith only[hs,he d ⟨by linarith only[i.1,p],by linarith only[i.2,n]⟩]);have ja:F Vo=-c:=(by dsimp[F];linarith only[jg]);have j9:E j=c:=(by dsimp[E];linarith only[jf]);let δ:O:=min (min (-c-F (Vo-B)) (F (Vo+B)-(-c))) (min (c-E (j+B)) (E (j-B)-c))/2;have h7:0<δ:=(by have Y:F (Vo-B)< -c:=(by rw[← ja];exact h6 ⟨Qe,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith));have h2:-c< F (Vo+B):=(by rw[← ja];exact h6 ⟨by linarith,by linarith⟩ ⟨by linarith,Qe⟩ (by linarith));have h3:E (j+B)< c:=(by rw[← j9];exact h5 ⟨by linarith,by linarith⟩ ⟨by linarith,Qe⟩ (by linarith));have h4:c< E (j-B):=(by rw[← j9];exact h5 ⟨Qe,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith));dsimp[δ];positivity);have h9:2*δ<=-c-F (Vo-B)/\2*δ<=F (Vo+B)-(-c) /\2*δ<=c-E (j+B)/\2*δ<=E (j-B)-c:=by dsimp[δ];have Y:=Qa (min (-c-F (Vo-B)) (F (Vo+B)-(-c))) (min (c-E (j+B)) (E (j-B)-c));have h2:=Qb (min (-c-F (Vo-B)) (F (Vo+B)-(-c))) (min (c-E (j+B)) (E (j-B)-c));exact⟨by linarith only[Y,Qa (-c-F (Vo-B)) (F (Vo+B)-(-c))],by linarith only[Y,Qb (-c-F (Vo-B)) (F (Vo+B)-(-c))],by linarith only[h2,Qa (c-E (j+B)) (E (j-B)-c)],by linarith only[h2,Qb (c-E (j+B)) (E (j-B)-c)]⟩
 have hz:Icc (-c-δ) (-c+δ)⊆F '' Icc (Vo-B) (Vo+B):=(show Icc (-c-δ) (-c+δ)⊆Icc (F (Vo-B)) (F (Vo+B)) from fun y hy =>
   ⟨by linarith only[hy.1,h9.1,h7],by linarith only[hy.2,h9.2.1,h7]⟩).trans
   (Wg (by linarith only[hf]) (fun d i=>(W d i).continuousWithinAt))
 have hw:Icc (c-δ) (c+δ)⊆E '' Icc (j-B) (j+B):=(show Icc (c-δ) (c+δ)⊆Icc (E (j+B)) (E (j-B)) from fun y hy =>
   ⟨by linarith only[hy.1,h9.2.2.1,h7],by linarith only[hy.2,h9.2.2.2,h7]⟩).trans
   (Wh (by linarith only[hf]) (fun d i=>(U d i).continuousWithinAt))
 let k:O->O:=fun h=>Yo F (Icc (Vo-B) (Vo+B)) (-h);let m:O->O:=fun h=>Yo E (Icc (j-B) (j+B)) h;let A:O->O:=fun h=>-(df (k h)+s)⁻¹;let S:O->O:=fun h=>(df (m h)-s)⁻¹
 have z:∀ h∈Icc (c-δ) (c+δ),k h∈Icc (Vo-B) (Vo+B)/\F (k h)=-h:=fun h D =>
  ⟨Ym (hz ⟨by linarith only[D.2],by linarith only[D.1]⟩),Yn (hz ⟨by linarith only[D.2],by linarith only[D.1]⟩)⟩
 have w:∀ h∈Icc (c-δ) (c+δ),m h∈Icc (j-B) (j+B)/\E (m h)=h:=fun h D =>
  ⟨Ym (hw D),Yn (hw D)⟩
 have hk:k c=Vo:=h6.injOn (z c ⟨by linarith only[h7],by linarith only[h7]⟩).1 ⟨by linarith only[hf],by linarith only[hf]⟩ (by rw[(z c ⟨by linarith only[h7],by linarith only[h7]⟩).2,ja]);have hj:m c=j:=h5.injOn (w c ⟨by linarith only[h7],by linarith only[h7]⟩).1 ⟨by linarith only[hf],by linarith only[hf]⟩ (by rw[(w c ⟨by linarith only[h7],by linarith only[h7]⟩).2,j9])
 have j2:∀ h∈Ioo (c-δ) (c+δ),DA k (A h) h:=fun h D=>by
  have hd:=Gd hs W (fun d i=>by
   have hp:=hc d ⟨by linarith only[i.1,v],by linarith only[i.2,r]⟩;rw[Q5 (by linarith only[hp,hs])];linarith only[hp]) hz
   (show -h∈Ioo (-c-δ) (-c+δ) from ⟨by linarith only[D.2],by linarith only[D.1]⟩)
  exact (show (df (k h)+s)⁻¹*(-1)=A h by dsimp[A];ring)▸(hd.comp h (W7 h).neg)
 have jh:∀ h∈Ioo (c-δ) (c+δ),DA m (S h) h:=fun h D =>
  Gd hs U (fun d i=>by have hn:=he d ⟨by linarith only[i.1,p],by linarith only[i.2,n]⟩;rw[Y9 (by linarith only[hn,hs])];linarith only[hn]) hw D
 obtain⟨T,h8,j3⟩:=Q2.exists_isMinOn ⟨Vo-B,W4.mpr (by linarith only[r,p,hf])⟩ (G.mono (W1 v.le n.le));have hg:0< f T:=hb T ⟨l3 v h8.1,l4 h8.2 n⟩;obtain⟨Mf,qf⟩:=(Ec Q2) (G.mono (W1 v.le n.le));obtain⟨jx,q2⟩:=(Ec Q2) (hr.mono (fun d i=>⟨l3 v i.1,l4 i.2 n⟩));have qq:0<=Mf:=l2 (Qu _) (qf Vo ⟨by linarith only[hf],by linarith only[r,p,hf]⟩);have qg:0<=jx:=l2 (Qu _) (q2 Vo ⟨by linarith only[hf],by linarith only[r,p,hf]⟩);let q3:O:=min (j-B-(Vo+B)) (4*f T^2/(b-a)^2);have qd:0< q3:=Y6 (by linarith only[r,p]) (Qg (Qi (by norm_num) (Qk hg 2)) (Qk (by linarith only[J,H]) 2));let hq:O:=s*(|a|+|b|)+|c|+δ;have ju:0<=hq:=(by dsimp[hq];positivity);let qr:O:=max (max (b-a) s⁻¹) (max (Mf^2+hq^2) (2*Mf*jx+2*(s+1)*hq+1))
 have j8:DA (fun h=>∫ d in k h..m h,√(f d^2-(s*d+h)^2)) 0 c:=by
  let g:O->O->O:=fun h d=>f d^2-(s*d+h)^2;let gp:O->O->O:=fun h d=>-2*(s*d+h);let je:O->O->O:=fun h d=>2*f d*df d-2*s*(s*d+h);have jv:∀ h∈Ioo (c-δ) (c+δ),∀ d∈Icc (k h) (m h),|s*d+h|<=hq:=fun h D d i=>by have L:=(z h (e D)).1;have K:=(w h (e D)).1;have q4:|d|<=|a|+|b|:=sB ⟨by linarith only[i.1,L.1,v,neg_abs_le a,o b],by linarith only[i.2,K.2,n,V7 b,o a]⟩;have qn:|h|<=|c|+δ:=sB ⟨by linarith only[D.1,neg_abs_le c],by linarith only[D.2,V7 c]⟩;exact (a4 _ _).trans (by rw[a3,Q5 hs];dsimp[hq];nlinarith only[hs,q4,qn])
  have qc:=Da h7 qd (a:=k) (b:=m) (a':=A) (b':=S) (g:=g) (gp:=gp) (gξ:=je) (M:=qr) j2 jh (fun h D=>by linarith only[(z h (e D)).1.2,(w h (e D)).1.1,r,p]) (fun h D=>l2 (Qa _ _) (by linarith only[(z h (e D)).1.2,(w h (e D)).1.1])) (fun h D=>l2 (by linarith only[(z h (e D)).1.1,(w h (e D)).1.2,v,n]) (l2 (Qc _ _) (Qc _ _))) (fun h D=>by have hm:=(z h (e D)).1;have j5:s<=df (k h)+s:=(by linarith only[hc (k h) ⟨by linarith only[hm.1,v],by linarith only[hm.2,r]⟩]);dsimp[A];rw[Qo,abs_inv,Q5 (l3 hs j5)];exact (inv_anti₀ hs j5).trans (l2 (Qd _ _) (Qc _ _))) (fun h D=>by have hm:=(w h (e D)).1;have j5:s<=-(df (m h)-s):=(by linarith only[he (m h) ⟨by linarith only[hm.1,p],by linarith only[hm.2,n]⟩]);dsimp[S];rw[abs_inv,← Qo,Q5 (l3 hs j5)];exact (inv_anti₀ hs j5).trans (l2 (Qd _ _) (Qc _ _))) (fun h D=>by have Y:=(z h (e D)).2;dsimp[g,F] at Y ⊢;rw[show f (k h)=-(s*k h+h) by linarith only[Y]];ring) (fun h D=>by have Y:=(w h (e D)).2;dsimp[g,E] at Y ⊢;rw[show f (m h)=s*m h+h by linarith only[Y]];ring) (fun h D=>((G.mono (W1 (by linarith only[(z h (e D)).1.1,v]) (by linarith only[(w h (e D)).1.2,n]))).pow 2).sub (((kM kI).add kC).pow 2))
   (fun h D d i=>by
    have L:=(z h (e D));have K:=(w h (e D));have qb:f (k h)=-(s*k h+h):=(by have Y:=L.2;dsimp[F] at Y;linarith only[Y]);have qa:f (m h)=s*m h+h:=(by have h2:=K.2;dsimp[E] at h2;linarith only[h2]);have q7:=(jm (by linarith only[L.1.1,v]) (by linarith only[L.1.2,r]) (by linarith only[K.1.1,p]) (by linarith only[K.1.2,n]) qb qa).1 d i;have qw:f T<=f (k h):=j3 ⟨L.1.1,by linarith only[L.1.2,r,p,hf]⟩;have qv:f T<=f (m h):=j3 ⟨by linarith only[K.1.1,r,p,hf],K.1.2⟩;have qm:m h-k h<=b-a:=(by linarith only[L.1.1,K.1.2,v,n]);have jp:0< m h-k h:=by linarith only[L.1.2,K.1.1,r,p]
    have qx:q3<=4*f (k h)*f (m h)/(m h-k h)^2:=by
     refine (Qb _ _).trans ?_
     have qk:4*f T^2<=4*f (k h)*f (m h):=(by nlinarith only[hg,qw,qv]);have qp:(m h-k h)^2<=(b-a)^2:=(by nlinarith only[jp,qm]);exact (d2 (by positivity) (Qk jp 2) qp).trans (d1 qk (by positivity))
    exact l2 (d4 qx (Qj (by linarith only[i.1]) (by linarith only[i.2]))) q7)
   (fun h D d i=>by have L:=(z h (e D)).1;have K:=(w h (e D)).1;have qo:|f d|<=Mf:=(by simpa[n2] using qf d ⟨l2 L.1 i.1,l2 i.2 K.2⟩);have qt:f d^2<=Mf^2:=(by nlinarith only[qo,Jj (f d),o (f d)]);dsimp[g];exact l2 (by nlinarith only[qt,q0 (s*d+h),q0 hq]) (l2 (Qc _ _) (Qd _ _)))
   (kM ((kM kI).add kC))
   (((kM (G.mono (W1 (by linarith only[hk,R.1]) (by linarith only[hj,Q.2])))).mul (hr.mono fun d i=>⟨by linarith only[hk,R.1,i.1],by linarith only[hj,Q.2,i.2]⟩)).sub (kM ((kM kI).add kC)))
   (fun h D d i=>by dsimp[gp];rw[a3,Qo,Yc];have Y:=jv h D d i;exact l2 (by nlinarith only[Y,qq,qg,hs,ju]) (l2 (Qd _ _) (Qd _ _)))
   (fun h D d i=>by have L:=(z h (e D)).1;have K:=(w h (e D)).1;have Y:|f d|<=Mf:=(by simpa[n2] using qf d ⟨l2 L.1 i.1,l2 i.2 K.2⟩);have h2:|df d|<=jx:=(by simpa[n2] using q2 d ⟨l2 L.1 i.1,l2 i.2 K.2⟩);have h3:=jv h D d i;dsimp[je];refine (Qm _ _).trans (l2 ?_ (l2 (Qd _ _) (Qd _ _)));rw[a3 (2*f d),a3 2,Yc,a3 (2*s),a3 2,Yc,Q5 hs];have ha:|f d| *|df d|<=Mf*jx:=(by nlinarith only[Y,h2,o (f d),o (df d)]);nlinarith only[ha,h3,hs,ju])
   (fun h D u hu=>by let hi:O->O:=fun q=>k q+(m q-k q)*u;have j4:DA hi (A h+(S h-A h)*u) h:=(j2 h D).add (((jh h D).sub (j2 h D)).mul_const u);have jk:hi h∈Ioo a b:=(by have L:=(z h (e D)).1;have K:=(w h (e D)).1;have q1:k h< m h:=(by linarith only[L.2,K.1,r,p]);dsimp[hi];exact⟨by nlinarith only[hu.1,hu.2,L.1,v,q1],by nlinarith only[hu.1,hu.2,K.2,n,q1]⟩);have js:DA (fun q=>f (hi q)) (df (hi h)*(A h+(S h-A h)*u)) h:=(X (hi h) jk).comp h j4;have jo:DA (fun q=>s*hi q+q) (s*(A h+(S h-A h)*u)+1) h:=(j4.const_mul s).add (W7 h);have hd:=(js.pow 2).sub (jo.pow 2);have jl:(↑(2:ℕ):O)*f (hi h)^(2-1)*(df (hi h)*(A h+(S h-A h)*u)) - (↑(2:ℕ):O)*(s*hi h+h)^(2-1)*(s*(A h+(S h-A h)*u)+1) =gp h (hi h)+je h (hi h)*(A h+(S h-A h)*u):=(by dsimp[gp,je];norm_num;ring);exact jl▸hd)
   (fun d i=>by have Y:DA f (df d) d:=X d ⟨by linarith only[hk,R.1,i.1],by linarith only[hj,Q.2,i.2]⟩;have h2:DA (fun x=>s*x+c) s d:=(by simpa using ((W7 d).const_mul s).add_const c);have hd:=(Y.pow 2).sub (h2.pow 2);have jl:(↑(2:ℕ):O)*f d^(2-1)*df d-(↑(2:ℕ):O)*(s*d+c)^(2-1)*s=je c d:=(by dsimp[je];norm_num;ring);exact jl▸hd)
  have q5:(∫ d in k c..m c,gp c d/(2*√(g c d)))=0:=(by rw[hk,hj];have qi:(fun d=>gp c d/(2*√(g c d)))=fun d=>-((s*d+c)/√(f d^2-(s*d+c)^2)):=(by ext d;dsimp[gp,g];ring);rw[qi,i8,jt,Je]);rwa[q5] at qc
 have jc:DA (fun h=>∫ d in Icc a b,√(max 0 (f d^2-(s*d+h)^2))) 0 c:=j8.congr_of_eventuallyEq (Qx (W0 (a:=c-δ) (b:=c+δ) (by linarith only[h7]) (by linarith only[h7])) fun h D=>by have L:=z h (e D);have K:=w h (e D);have qb:f (k h)=-(s*k h+h):=(by have Y:=L.2;dsimp[F] at Y;linarith only[Y]);have qa:f (m h)=s*m h+h:=(by have h2:=K.2;dsimp[E] at h2;linarith only[h2]);exact j6 (by linarith only[L.1.1,v]) (by linarith only[L.1.2,r]) (by linarith only[K.1.1,p]) (by linarith only[K.1.2,n]) qb qa);have qy:0<∫ d in Icc a b,√(max 0 (f d^2-(s*d+c)^2)):=(by have Y:0<2*√(1+s^2):=(by positivity);nlinarith only[Z2,ht,Y]);exact⟨ht,Gt (by linarith only[J,H]) G jb j7 qy jc⟩
lemma Fq {f m:O->O} {a b:O} (c:l f (Icc a b)) (h:∀ A∈Ioo a b,DA f (m A) A) (k:SA m (Ioo a b)) : ConcaveOn O (Icc a b) f:=by
 refine⟨c0 a b,fun x N y M u v S R H=>?_⟩
 rw[smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
 have r:∀ {p q t:O},p∈Icc a b->q∈Icc a b->p< q->0< t->t<1 ->(1-t)*f p+t*f q<=f ((1-t)*p+t*q):=fun {p q t} D B U K T=>by
  let z:=(1-t)*p+t*q;have w:p< z:=(by dsimp[z];nlinarith);have s:z< q:=(by dsimp[z];nlinarith);obtain⟨j,g,F⟩:=Jo f m w (c.mono (W1 D.1 (by linarith[B.2]))) (fun A n=>h A ⟨l4 D.1 n.1,l1 n.2 (l3 s B.2)⟩);obtain⟨i,d,E⟩:=Jo f m s (c.mono (W1 (by linarith[D.1]) B.2)) (fun A n=>h A ⟨l4 D.1 (l1 w n.1),l3 n.2 B.2⟩);rw[J5 (Z0 (sQ w))] at F;rw[J5 (Z0 (sQ s))] at E;have Q:m i< m j:=k ⟨l4 D.1 g.1,l1 g.2 (l3 s B.2)⟩ ⟨l4 D.1 (l1 w d.1),l3 d.2 B.2⟩ (l1 g.2 d.1);have X:f z-f p=m j*(t*(q-p)):=(by rw[← F];dsimp[z];ring);have W:f q-f z=m i*((1-t)*(q-p)):=by rw[← E];dsimp[z];ring
  have L:f z-((1-t)*f p+t*f q)=(1-t)*t*(q-p)*(m j-m i):=by
   have:f z-((1-t)*f p+t*f q)=(1-t)*(f z-f p)-t*(f q-f z):=by ring
   rw[this,X,W];ring
  have P:0<(1-t)*t*(q-p)*(m j-m i):=Qi (Qi (Qi (by linarith) K) (by linarith)) (by linarith);linarith
 rcases Jn S with rfl | hup
 . have G:v=1:=(by linarith);rw[G];simp
 .
  rcases Jn R with rfl | hvp
  . have J:u=1:=(by linarith);rw[J];simp
  .
   rcases Yp x y with hlt | rfl | hgt
   . rw[show u=1-v by linarith];exact r N M hlt hvp (by linarith)
   . rw[← add_mul,← add_mul,H,Jb,Jb]
   . rw[show v=1-u by linarith,add_comm (u*f x),add_comm (u*x)];exact r M N hgt hup (by linarith)
set_option maxHeartbeats 600000 in
lemma Hn : ∃ (P:Vi V) (S:Dg P) (R dR r dr f X:O->O),(∃ qz∈Ioo (1-2*V) (1-V),P.h0 qz≠0) /\(∀ s∈Ico Vo 1,(∫ i in (-S.x s)..(S.y s),√(Vz P S i^2-Vl P s i^2))=(π/2)*xo s /\(∫ i in (-S.x s)..(S.y s),Vl P s i/√(Vz P S i^2-Vl P s i^2))=0) /\(∀ s∈Ve,|S.x s-xo s|<=1/10^5/\|S.y s-xo s|<=1/10^5 /\
    |S.dx s-Vr s|<=1/10^5/\|S.dy s-Vr s|<=1/10^5) /\
   (∀ c∈Icc 0 (π/2),DW R (dR c) (Icc 0 (π/2)) c /\DW r (dr c) (Icc 0 (π/2)) c/\0< R c/\0< r c) /\
   (99/100<=R 0/\99/100<=r 0) /\
   l dR (Icc 0 (π/2))/\l dr (Icc 0 (π/2)) /\
   (∀ c∈Ioc 0 (π/2),dR c*cos c-R c*sin c<0/\dr c*cos c-r c*sin c<0) /\
   R (π/2)=r (π/2) /\
   (∀ c∈Icc 0 (π/2),f (R c*cos c)=R c*sin c/\f (-r c*cos c)=r c*sin c) /\
   l f (Icc (-r 0) (R 0)) /\
   (∀ i∈Icc (-r 0) (R 0),0<=f i/\f i<=1) /\
   (∀ i∈Ioo (-r 0) (R 0),0< f i)/\f 0=1 /\
   (∀ i∈Icc (-Kh) Kh,f i=√(1-i^2)) /\
   (∀ i∈Ioo (-r 0) (R 0),DA f (X i) i) /\
   l X (Ioo (-r 0) (R 0)) /\
   (∀ i∈Ioo (-r 0) 0,0< X i)/\(∀ i∈Ioo 0 (R 0),X i<0) /\
   ConcaveOn O (Icc (-r 0) (R 0)) f /\
   (∀ i∈Icc (-S.x Vo) (S.y Vo),f i=Vz P S i) /\
   (∀ w∈Icc Ka 1,∫ t in (0:O)..w,(R (arccos t)^2+r (arccos t)^2)/√(w^2-t^2)=π) /\
   (∀ w∈Icc Ka 1,∫ t in (0:O)..w,((dR (arccos t)-dr (arccos t))*sin (arccos t) + (R (arccos t)-r (arccos t))*t)/√(w^2-t^2)=0):=by
 obtain⟨hi,B,hr,qf,qg,qh,Y,H,J,G,A,h8⟩:=Kj;have q5:(0:O)<π/2:=(by linarith[Z2]);obtain⟨P,S,Sn,z,jp,vy,vl,z1,z0,qt,he,hn,K,_,N,qq,qp,L,j2,_,jk,qe,jr,hg,jl,qn,qd,qc,jq,je,jb,j6⟩:=M5;obtain⟨D,dD,hd,T,_,q8,vj,qv⟩:=M1 (fun c d=>(hg c d).1) (fun c d=>(hg c d).2.1) jl qn (fun c d=>(hg c d).2.2) qd je (fun c d=>(N c d).1) (fun c d=>(N c d).2.1) (fun c d=>(N c d).2.2.1) (fun c d=>(N c d).2.2.2.1) qq qp (fun c d=>(N c d).2.2.2.2) ⟨(L (π/2) ⟨by linarith,Qe⟩).1,(L (π/2) ⟨by linarith,Qe⟩).2.2.1⟩ qc;let Q:O->O:=fun c=>2*z c-D c^2;let dQ:O->O:=fun c=>2*vy c-2*D c*dD c;let hp:O->O:=fun c=>2*vl c-2*(dD c^2+D c*hd c);let g:O->O:=fun c=>√(Q c);let j:O->O:=fun c=>dQ c/(2*g c);let m:O->O:=fun c=>(2*hp c*Q c-dQ c^2)/(4*Q c*g c);let R:O->O:=fun c=>(g c+D c)/2;let dR:O->O:=fun c=>(j c+dD c)/2;let qy:O->O:=fun c=>(m c+hd c)/2;let r:O->O:=fun c=>(g c-D c)/2;let dr:O->O:=fun c=>(j c-dD c)/2;let qx:O->O:=fun c=>(m c-hd c)/2
 have hf:∀ c∈Icc 0 (π/2),DW Q (dQ c) (Icc 0 (π/2)) c /\DW dQ (hp c) (Icc 0 (π/2)) c /\39/10<=Q c/\Q c<=41/10/\|Q c-4|<=1/10^4/\|dQ c|<=1/10^4/\|hp c|<=1/10^4:=fun c d=>by
  obtain⟨v2,v1,v0,qo,jy⟩:=j2 c d;obtain⟨vk,vx,qu,q7,qs⟩:=T c d;have qw:DW (fun x=>D x^2) (2*D c*dD c) (Icc 0 (π/2)) c:=(by have h:=vk.pow 2;exact (show (↑(2:ℕ):O)*D c^(2-1)*dD c=2*D c*dD c by norm_num)▸h);have q4:DW (fun x=>2*D x*dD x) (2*(dD c^2+D c*hd c)) (Icc 0 (π/2)) c:=(by have h:=(vk.const_mul 2).mul vx;exact (show 2*dD c*dD c+2*D c*hd c=2*(dD c^2+D c*hd c) by ring)▸h);have q3:|Q c-4|<=1/10^4:=(by rw[show Q c-4=2*(z c-2)-D c^2 by dsimp[Q];ring];exact (Qm _ _).trans (by rw[a3,Yc,Qq];nlinarith only[v0,qu,o (D c)]));have vi:=sA q3;refine⟨(v2.const_mul 2).sub qw,(v1.const_mul 2).sub q4,by linarith only[vi.1],by linarith only[vi.2],q3,?_,?_⟩
  .
   dsimp[dQ];exact (Qm _ _).trans (by
    rw[a3 2,Yc,a3 (2*D c),a3 2,Yc];nlinarith only[qo,qu,q7,o (D c),o (dD c)])
  .
   dsimp[hp];exact (Qm _ _).trans (by
    rw[a3 2,Yc,a3 2,Yc]
    have h1:|dD c^2+D c*hd c|<=2/10^8:=(a4 _ _).trans (by
     rw[Qq,a3];nlinarith only[qu,q7,qs,o (D c),o (dD c),o (hd c)])
    linarith only[jy,h1])
 have u:∀ c∈Icc 0 (π/2),DW g (j c) (Icc 0 (π/2)) c /\DW j (m c) (Icc 0 (π/2)) c /\
   |g c-2|<=1/10^4/\|j c|<=1/10^4/\|m c|<=1/10^4:=fun c d=>by
  obtain⟨vw,vv,jn,vg,q3,q6,qr⟩:=hf c d;have jm:0< Q c:=(by linarith only[jn]);have ho:g c^2=Q c:=s2 jm.le;have j4:19/10<=g c:=(by nlinarith only[jn,ho,s1 (Q c)]);have hz:0< g c:=(by linarith only[j4]);have ve:DW g (j c) (Icc 0 (π/2)) c:=vw.sqrt jm.ne';have vs:DW j (m c) (Icc 0 (π/2)) c:=(by have hq:=vv.div (ve.const_mul 2) (J0 Z5 hz.ne');have v4:(hp c*(2*g c)-dQ c*(2*j c))/(2*g c)^2=m c:=(by dsimp[j,m];field_simp[jm.ne',hz.ne'];rw[ho];ring);exact v4▸hq);refine⟨ve,vs,?_,?_,?_⟩
  . have v8:(g c-2)*(g c+2)=Q c-4:=(by nlinarith only[ho]);rw[show g c-2=(Q c-4)/(g c+2) by field_simp[Z0 (by linarith only[hz]:0< g c+2)];linarith only[v8],Qn,Q5 (by linarith only[hz]:0< g c+2)];exact (d1 q3 (by linarith only[hz])).trans ((d2 (by norm_num) (by norm_num) (by linarith only[j4]:(3:O)<=g c+2)).trans (by norm_num))
  . dsimp[j];rw[Qn,Q5 (by linarith only[hz]:0<2*g c)];exact (d1 q6 (by linarith only[hz])).trans ((d2 (by norm_num) (by norm_num) (by linarith only[j4]:(3:O)<=2*g c)).trans (by norm_num))
  .
   dsimp[m];rw[Qn,Q5 (by positivity:0<4*Q c*g c)]
   have v7:|2*hp c*Q c-dQ c^2|<=10/10^4:=(Qm _ _).trans (by
    rw[a3 (2*hp c),a3 2,Yc,Q5 jm,Qq];nlinarith only[qr,q6,vg,jm,o (hp c),o (dQ c)])
   have va:(20:O)<=4*Q c*g c:=(by nlinarith only[jn,j4]);exact (d1 v7 (by positivity)).trans ((d2 (by norm_num) (by norm_num) va).trans (by norm_num))
 have n:∀ c∈Icc Vx (π/2),R c=Kq P S.y c/\r c=Kq P.neg Sn.y c:=fun c d=>by have h1:=qe c d;have h2:=vj c d;have vu:=sA (N c d).2.2.2.2.1;have vp:=sA (N c d).2.2.2.2.2.2.2.1;have jg:0<=Kq P S.y c+Kq P.neg Sn.y c:=(by linarith only[vu.1,vp.1]);have vh:Q c=(Kq P S.y c+Kq P.neg Sn.y c)^2:=(by dsimp[Q];rw[h1,h2];ring);have vd:g c=Kq P S.y c+Kq P.neg Sn.y c:=(by dsimp[g];rw[vh,sqrt_sq jg]);dsimp[R,r];rw[vd,h2];constructor <;> ring
 have p:(∀ c∈Icc 0 (π/2),DW R (dR c) (Icc 0 (π/2)) c) /\(∀ c∈Icc 0 (π/2),DW dR (qy c) (Icc 0 (π/2)) c) /\(∀ c∈Icc 0 (π/2),|R c-1|<=1/100/\|dR c|<=1/100/\|qy c|<=1/100) /\dR 0=0/\(∀ c∈Icc D3 (π/2),R c=1):=by
  refine⟨fun c d=>((u c d).1.add (T c d).1).div_const 2,fun c d=>((u c d).2.1.add (T c d).2.1).div_const 2,fun c d=>?_,?_,fun c d=>by rw[(n c ⟨by linarith only[d.1,H,J,G],d.2⟩).1,(L c d).1]⟩
  . have hS:=(u c d).2.2;have hD:=(T c d).2.2;refine⟨by rw[show R c-1=((g c-2)+D c)/2 by dsimp[R];ring,Qn,Yc];linarith only[hS.1,hD.1,a4 (g c-2) (D c)],by dsimp[dR];rw[Qn,Yc];linarith only[hS.2.1,hD.2.1,a4 (j c) (dD c)],by dsimp[qy];rw[Qn,Yc];linarith only[hS.2.2,hD.2.2,a4 (m c) (hd c)]⟩
  . dsimp[dR,j,dQ];rw[jk,q8];ring
 have q:(∀ c∈Icc 0 (π/2),DW r (dr c) (Icc 0 (π/2)) c) /\(∀ c∈Icc 0 (π/2),DW dr (qx c) (Icc 0 (π/2)) c) /\(∀ c∈Icc 0 (π/2),|r c-1|<=1/100/\|dr c|<=1/100/\|qx c|<=1/100) /\dr 0=0/\(∀ c∈Icc D3 (π/2),r c=1):=by
  refine⟨fun c d=>((u c d).1.sub (T c d).1).div_const 2,fun c d=>((u c d).2.1.sub (T c d).2.1).div_const 2,fun c d=>?_,?_,fun c d=>by rw[(n c ⟨by linarith only[d.1,H,J,G],d.2⟩).2,(L c d).2.2.1]⟩
  . have hS:=(u c d).2.2;have hD:=(T c d).2.2;refine⟨by rw[show r c-1=((g c-2)-D c)/2 by dsimp[r];ring,Qn,Yc];linarith only[hS.1,hD.1,Qm (g c-2) (D c)],by dsimp[dr];rw[Qn,Yc];linarith only[hS.2.1,hD.2.1,Qm (j c) (dD c)],by dsimp[qx];rw[Qn,Yc];linarith only[hS.2.2,hD.2.2,Qm (m c) (hd c)]⟩
  . dsimp[dr,j,dQ];rw[jk,q8];ring
 obtain⟨vc,gR,vz,ql,qm,_,_,jv,jj,j8,hl,jx,hv⟩:=Gc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2;obtain⟨vb,gr,jo,qj,qk,_,ji,ju,jh,j7,hk,jw,hu⟩:=Gc q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2;let a:O:=-r 0;let b:O:=R 0;have j5:99/100<=R 0:=(by linarith only[(sA (p.2.2.1 0 ⟨Qe,Yz q5⟩).1).1]);have j3:99/100<=r 0:=(by linarith only[(sA (q.2.2.1 0 ⟨Qe,Yz q5⟩).1).1]);have h4:Kh<99/100:=(by dsimp[Kh,xo];rw[J4 (sP (by positivity))];have vm:(1/2:O)<=1-V:=(by dsimp[V];norm_num);have qi:(100/99:O)^2<1+(1-V)^2:=(by nlinarith only[vm]);nlinarith only[qi,s2 (by positivity:(0:O)<=1+(1-V)^2),s1 (1+(1-V)^2)]);let f:O->O:=fun i=>if i<=0 then gr (-i) else gR i;let X:O->O:=fun i=>if i<0 then -jo (-i) else if i=0 then 0 else vz i
 have U:∀ i∈Icc (-Kh) Kh,f i=√(1-i^2):=fun i k=>by
  dsimp[f];split_ifs with h0
  . rw[j7 (-i) ⟨by linarith only[h0],by linarith only[k.1]⟩];ring_nf
  . rw[j8 i ⟨by linarith only[h0],k.2⟩]
 have W:∀ c∈Icc 0 (π/2),f (R c*cos c)=R c*sin c/\f (-r c*cos c)=r c*sin c:=fun c d=>by
  have q9:0<=cos c:=Wp ⟨by linarith only[d.1,Z2],d.2⟩;have vf:0< R c:=(by linarith only[(sA (p.2.2.1 c d).1).1]);have vn:0< r c:=(by linarith only[(sA (q.2.2.1 c d).1).1]);refine⟨?_,?_⟩
  .
   dsimp[f];split_ifs with h0
   .
    have jf:R c*cos c=0:=le_antisymm h0 (Qj vf.le q9);have vr:cos c=0:=(Yq.mp jf).resolve_left vf.ne'
    have qb:c=π/2:=by
     by_contra hne;have M:=Y8 d.2 hne
     linarith only[vr,Wr ⟨by linarith only[d.1,Z2],M⟩]
    rw[jf,Je,ji,qb,p.2.2.2.2 _ ⟨by linarith only[A,h8],Qe⟩,Wl,Ja]
   . exact ql c d
  . dsimp[f];rw[if_pos (by nlinarith only[vn,q9]:-r c*cos c<=0),show -(-r c*cos c)=r c*cos c by ring];exact qj c d
 have hm:l f (Icc a b):=fun i k=>by
  rcases Yp i 0 with M | rfl | hgt
  . have F:Icc a 0∈𝓝[Icc a b] i:=Qv (Qw n1 (n0 (Qy M))) fun x v=>⟨v.1.1,Yz v.2⟩;have hc:l (fun x=>gr (-x)) (Icc a 0):=qk.comp (continuousOn_neg:l Neg.neg (Icc a 0)) fun x v=>⟨by linarith only[v.2],by dsimp[a] at v;linarith only[v.1]⟩;exact ((hc i ⟨k.1,Yz M⟩).mono_of_mem_nhdsWithin F).congr_of_eventuallyEq (Qx (n0 (Qy M)) fun x v=>by dsimp[f];rw[if_pos (Yz (Ya.mp v))]) (by dsimp[f];rw[if_pos M.le])
  . have F:Icc (-Kh) Kh∈𝓝 (0:O):=Q3 (by linarith only[hi,B]) (by linarith only[hi,B]);have hc:ContinuousAt (fun x=>√(1-x^2)) 0:=((Q7 (Wc.pow 2)).sqrt).continuousAt;exact (hc.congr (Qx F fun x v=>(U x v).symm)).continuousWithinAt
  . have F:Icc 0 b∈𝓝[Icc a b] i:=Qv (Qw n1 (n0 (Qz hgt))) fun x v=>⟨v.2.le,v.1.2⟩;exact ((qm i ⟨hgt.le,k.2⟩).mono_of_mem_nhdsWithin F).congr_of_eventuallyEq (Qx (n0 (Qz hgt)) fun x v=>by dsimp[f];rw[if_neg (Jl.mpr (Yb.mp v))]) (by dsimp[f];rw[if_neg (Jl.mpr hgt)])
 have hh:∀ i∈Ioo a b,DA f (X i) i:=fun i k=>by
  rcases Yp i 0 with M | rfl | hgt
  . have h1:=(hk (-i) ⟨by linarith only[M],by dsimp[a] at k;linarith only[k.1]⟩).1.comp i (W7 i).neg;have h2:DA (fun x=>gr (-x)) (-jo (-i)) i:=(show jo (-i)*(-1)=-jo (-i) by ring)▸h1;exact (h2.congr_of_eventuallyEq (Qx (Qy M) fun x v=>by dsimp[f];rw[if_pos (Yz (Ya.mp v))])).congr_deriv (by dsimp[X];rw[if_pos M])
  . have qi:DA (fun x=>√(1-x^2)) 0 (0:O):=(by have h1:DA (fun x=>1-x^2) 0 (0:O):=(by simpa using ((W7 (0:O)).pow 2).const_sub 1);simpa using h1.sqrt (by norm_num));exact (qi.congr_of_eventuallyEq (Qx (Q3 (by linarith only[hi,B]) (by linarith only[hi,B])) fun x v=>U x v)).congr_deriv (by dsimp[X];simp)
  . exact ((hl i ⟨hgt,k.2⟩).1.congr_of_eventuallyEq (Qx (Qz hgt) fun x v=>by dsimp[f];rw[if_neg (Jl.mpr (Yb.mp v))])).congr_deriv (by dsimp[X];rw[if_neg (Jm.mpr hgt.le),if_neg hgt.ne'])
 have h6:∀ i∈Ioo a 0,0< X i:=fun i k=>(by dsimp[X];rw[if_pos k.2];linarith only[(hk (-i) ⟨by linarith only[k.2],by dsimp[a] at k;linarith only[k.1]⟩).2]);have h7:∀ i∈Ioo 0 b,X i<0:=fun i k=>by dsimp[X];rw[if_neg (Jm.mpr k.1.le),if_neg k.1.ne'];exact (hl i k).2
 have ja:SA X (Ioo a b):=fun x v y hy js=>by
  rcases Yp x 0 with hx0 | rfl | hx0
  .
   rcases Yp y 0 with ha | rfl | ha
   . dsimp[X];rw[if_pos hx0,if_pos ha];linarith only[hu ⟨by linarith only[ha],by dsimp[a] at hy;linarith only[hy.1]⟩ ⟨by linarith only[hx0],by dsimp[a] at v;linarith only[v.1]⟩ (by linarith only[js]:-y< -x)]
   . dsimp[X];rw[if_pos hx0,if_neg (V9 0),if_pos rfl];have:=h6 x ⟨v.1,hx0⟩;dsimp[X] at this;rw[if_pos hx0] at this;exact this
   . exact l1 (h7 y ⟨ha,hy.2⟩) (h6 x ⟨v.1,hx0⟩)
  . have ha:0< y:=js;dsimp[X];rw[if_neg (V9 0),if_pos rfl];have:=h7 y ⟨ha,hy.2⟩;dsimp[X] at this;exact this
  . have ha:0< y:=l1 hx0 js;dsimp[X];rw[if_neg (Jm.mpr hx0.le),if_neg hx0.ne',if_neg (Jm.mpr ha.le),if_neg ha.ne'];exact hv ⟨hx0,v.2⟩ ⟨ha,hy.2⟩ js
 have j9:l X (Ioo a b):=fun i k=>by
  rcases Yp i 0 with M | rfl | hgt
  . have F:Ioo a 0∈𝓝[Ioo a b] i:=n0 (W0 k.1 M);have hc:l (fun x=>-jo (-x)) (Ioo a 0):=(jw.comp (continuousOn_neg:l Neg.neg (Ioo a 0)) fun x v=>⟨by linarith only[v.2],by dsimp[a] at v;linarith only[v.1]⟩).neg;exact ((hc i ⟨k.1,M⟩).mono_of_mem_nhdsWithin F).congr_of_eventuallyEq (Qx (n0 (Qy M)) fun x v=>by dsimp[X];rw[if_pos (Ya.mp v)]) (by dsimp[X];rw[if_pos M])
  . have F:Ioo (-Kh) Kh∈𝓝 (0:O):=W0 (by linarith only[hi,B]) (by linarith only[hi,B]);have jz:X =ᶠ[𝓝 (0:O)] fun x=>-x/√(1-x^2):=Qx F fun x v=>(by have v6:0<1-x^2:=(by nlinarith only[v.1,v.2,hi,B,hr,qf,qg,qh]);have v9:DA (fun t=>√(1-t^2)) (-x/√(1-x^2)) x:=(by have h1:DA (fun t=>1-t^2) (-2*x) x:=(by have h:=((W7 x).pow 2).const_sub 1;exact (show -((↑(2:ℕ):O)*x^(2-1)*1)=-2*x by norm_num)▸h);exact (show (-2*x)/(2*√(1-x^2))=-x/√(1-x^2) by ring)▸(h1.sqrt v6.ne'));exact (hh x ⟨by dsimp[a];linarith only[v.1,h4,j3],by dsimp[b];linarith only[v.2,h4,j5]⟩).unique (v9.congr_of_eventuallyEq (Qx (W0 v.1 v.2) fun t ht=>U t ⟨ht.1.le,Yz ht.2⟩)));have hc:ContinuousAt (fun x=>-x/√(1-x^2)) 0:=continuousAt_id.neg.div ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt) (by norm_num);exact (hc.congr jz.symm).continuousWithinAt
  . have F:Ioo 0 b∈𝓝[Ioo a b] i:=n0 (W0 hgt k.2);exact ((jx i ⟨hgt,k.2⟩).mono_of_mem_nhdsWithin F).congr_of_eventuallyEq (Qx (n0 (Qz hgt)) fun x v=>by have v3:0< x:=Yb.mp v;dsimp[X];rw[if_neg (Jm.mpr v3.le),if_neg v3.ne']) (by dsimp[X];rw[if_neg (Jm.mpr hgt.le),if_neg hgt.ne'])
 have hb:∀ i∈Icc (-S.x Vo) (S.y Vo),f i=Vz P S i:=fun i k=>by
  have vt:l R (Icc Vx (π/2)):=(show l R (Icc 0 (π/2)) from fun c d=>(p.1 c d).continuousWithinAt).mono (W2 Y.le);have vo:l r (Icc Vx (π/2)):=(show l r (Icc 0 (π/2)) from fun c d=>(q.1 c d).continuousWithinAt).mono (W2 Y.le);have q2:R Vx*cos Vx=S.y Vo:=(by rw[(n Vx ⟨Qe,by linarith only[H,J,G,A,h8]⟩).1,jb]);have q1:r Vx*cos Vx=S.x Vo:=by rw[(n Vx ⟨Qe,by linarith only[H,J,G,A,h8]⟩).2,j6]
  by_cases h0:0<=i
  . have h5:=Wh (by linarith only[H,J,G,A,h8]:Vx<=π/2) (vt.mul C3);dsimp only[Pi.mul_apply] at h5;rw[cos_pi_div_two,J9,q2] at h5;obtain⟨c,d,Z⟩:=h5 ⟨h0,k.2⟩;dsimp only[Pi.mul_apply] at Z;have jd:c∈Icc 0 (π/2):=⟨by linarith only[d.1,Y],d.2⟩;rw[← Z,(W c jd).1,(n c d).1,(he c d).1]
  . push Not at h0;have h5:=Wh (by linarith only[H,J,G,A,h8]:Vx<=π/2) (vo.mul C3);dsimp only[Pi.mul_apply] at h5;rw[cos_pi_div_two,J9,q1] at h5;obtain⟨c,d,Z⟩:=h5 (show -i∈Icc 0 (S.x Vo) from ⟨by linarith only[h0],by linarith only[k.1]⟩);dsimp only[Pi.mul_apply] at Z;have jd:c∈Icc 0 (π/2):=⟨by linarith only[d.1,Y],d.2⟩;have qa:i=-r c*cos c:=(by linarith only[Z]);rw[qa,(W c jd).2,(n c d).2,(he c d).2]
 have hj:∀ w∈Icc Ka 1,∫ t in (0:O)..w,(R (arccos t)^2+r (arccos t)^2)/√(w^2-t^2)=π:=fun w hw=>(by have E:0< w:=(by linarith only[hi,B,hr,hw.1]);have jt:(∫ t in (0:O)..w,(R (arccos t)^2+r (arccos t)^2)/√(w^2-t^2)) =∫ t in (0:O)..w,((z (arccos t)-2)/√(w^2-t^2)+2*(1/√(w^2-t^2))):=i2 fun t ht=>(by rw[u0 E.le] at ht;have jc:arccos t∈Icc 0 (π/2):=⟨Wi t,by rw[← Wk];exact Wj ht.1⟩;have ho:g (arccos t)^2=Q (arccos t):=s2 (by linarith only[(hf _ jc).2.2.1]);have v5:R (arccos t)^2+r (arccos t)^2=z (arccos t):=(by dsimp[R,r];linarith only[ho,show Q (arccos t)=2*z (arccos t)-D (arccos t)^2 from rfl]);rw[v5];ring);have vq:IntervalIntegrable (fun t=>(z (arccos t)-2)/√(w^2-t^2)) volume 0 w:=Fa Qe E.le E (((show l z (Icc 0 (π/2)) from fun c d=>(j2 c d).1.continuousWithinAt).comp C5 fun t ht=>⟨Wi t,by rw[← Wk];exact Wj ht.1⟩).sub kC);rw[jt,i6 vq ((Ac E).1.const_mul 2),jr w hw,J8,i3,(Ac E).2];ring);have h9:∀ w∈Icc Ka 1,∫ t in (0:O)..w,((dR (arccos t)-dr (arccos t))*sin (arccos t) + (R (arccos t)-r (arccos t))*t)/√(w^2-t^2)=0:=fun w hw=>(by have E:0< w:=(by linarith only[hi,B,hr,hw.1]);exact (i2 fun t ht=>by rw[u0 E.le] at ht;have jc:arccos t∈Icc 0 (π/2):=⟨Wi t,by rw[← Wk];exact Wj ht.1⟩;have h1:dR (arccos t)-dr (arccos t)=dD (arccos t):=(by dsimp[dR,dr];ring);have h2:R (arccos t)-r (arccos t)=D (arccos t):=(by dsimp[R,r];ring);have h3:dD (arccos t)*sin (arccos t)+D (arccos t)*t=jp (arccos t):=(by rw[← qv _ jc,Wn (by linarith only[ht.1]) (l2 ht.2 hw.2)]);rw[h1,h2,h3]).trans (jq w hw));exact⟨P,S,R,dR,r,dr,f,X,qt,hn,fun s hs=>⟨(K s hs).1,(K s hs).2.1,(K s hs).2.2.1,(K s hs).2.2.2.1⟩,fun c d=>⟨p.1 c d,q.1 c d,by linarith only[(sA (p.2.2.1 c d).1).1],by linarith only[(sA (q.2.2.1 c d).1).1]⟩,⟨j5,j3⟩,fun c d=>(p.2.1 c d).continuousWithinAt,fun c d=>(q.2.1 c d).continuousWithinAt,fun c d=>⟨vc c d,vb c d⟩,by rw[p.2.2.2.2 _ ⟨by linarith only[A,h8],Qe⟩,q.2.2.2.2 _ ⟨by linarith only[A,h8],Qe⟩],W,hm,fun i k=>if h0:i<=0 then by dsimp[f];rw[if_pos h0];exact ju (-i) ⟨by linarith only[h0],by linarith only[k.1]⟩ else by dsimp[f];rw[if_neg h0];exact jv i ⟨by linarith only[h0],k.2⟩,fun i k=>if h0:i<=0 then by dsimp[f];rw[if_pos h0];exact jh (-i) ⟨by linarith only[h0],by linarith only[k.1]⟩ else by dsimp[f];rw[if_neg h0];exact jj i ⟨by linarith only[h0],k.2⟩,by dsimp[f];rw[if_pos Qe,Je,ji],U,hh,j9,h6,h7,Fq hm hh ja,hb,hj,h9⟩
set_option maxHeartbeats 600000 in
theorem disproof_aux:¬ (∀ K:Set OMA.S_mo_70391.E,IsCompact K->Convex O K->(interior K).Nonempty ->(∃ c:ENNReal,∀ u:OMA.S_mo_70391.E,‖u‖=1->OMA.S_mo_70391.maxSection K u=c) ->∃ (x:OMA.S_mo_70391.E) (r:O),K=Metric.closedBall x r):=by
 intro q4;obtain⟨h8,p,hn,hh,hi,ho,jt,j5,j6,j2,hz,q2⟩:=Kj;have ji:(0:O)<π/2:=(by linarith[Z2]);obtain⟨P,S,R,dR,r,dr,f,df,q6,h6,h4,m,⟨Z,Y⟩,hdRc,hdrc,hdX_neg,htop_eq,hf_polar,hf_cont,hf_bd,hf_pos,hf_0,hf_tail,hf_der,hdf_cont,hdf_pos,hdf_neg,hf_conc,hf_cap_agree,hΦ_int_pi,hΨ_int_zero⟩:=Hn;let a:O:=-r 0;let b:O:=R 0;have z:a<0:=(by dsimp[a];linarith only[Y]);have q:0< b:=(by dsimp[b];linarith only[Z]);have G:Kh<99/100:=by dsimp[Kh,xo];rw[J4 (sP (by positivity))];have qc:(1/2:O)<=1-V:=(by dsimp[V];norm_num);have hw:(100/99:O)^2<1+(1-V)^2:=(by nlinarith only[qc]);nlinarith only[hw,s2 (by positivity:(0:O)<=1+(1-V)^2),s1 (1+(1-V)^2)]
 have F:SA S.x Ve/\SA S.y Ve:=by
  have hk:∀ s∈Ve,S.dx s<0/\S.dy s<0:=fun s W=>by have h1:=h4 s W;have h2:=(Ks (Vd W).1 (Vd W).2).2.2.2;exact⟨by linarith only[(sA h1.2.2.1).2,h2],by linarith only[(sA h1.2.2.2).2,h2]⟩
  exact⟨We (c0 _ _) (fun s W=>(S.hx_der s W).continuousWithinAt) fun s W=>by
    rw[W6] at W;rw[((S.hx_der s (e W)).hasDerivAt (Q3 W.1 W.2)).deriv];exact (hk s (e W)).1,
   We (c0 _ _) (fun s W=>(S.hy_der s W).continuousWithinAt) fun s W=>by rw[W6] at W;rw[((S.hy_der s (e W)).hasDerivAt (Q3 W.1 W.2)).deriv];exact (hk s (e W)).2⟩
 have jh:∀ s∈Ico Vo 1,2*√(1+s^2)*(∫ j in Icc a b,√(max 0 (f j^2-(s*j+P.h0 s)^2)))=π /\∀ h:O,(∫ j in Icc a b,√(max 0 (f j^2-(s*j+h)^2))) <=∫ j in Icc a b,√(max 0 (f j^2-(s*j+P.h0 s)^2)):=fun s W=>by have Q:s∈Ve:=⟨W.1,Yz W.2⟩;have q1:Vo∈Ve:=W4.mpr (Yz Vf.2.2.2);have q7:(1:O)∈Ve:=W5.mpr (Yz Vf.2.2.2);have jw:0< s:=(by dsimp[Vo] at W;linarith only[Vf.2.1,W.1]);have hf:S.x s<=S.x Vo:=F.1.antitoneOn q1 Q W.1;have he:S.y s<=S.y Vo:=F.2.antitoneOn q1 Q W.1;have jz:S.x 1=Vk/\S.y 1=Vk:=(by have ht:=S.htail 1 q7 (by linarith only[Vf.1]);exact⟨by rw[ht.1];dsimp[xo,Vk];norm_num,by rw[ht.2.1];dsimp[xo,Vk];norm_num⟩);have h3:Vk< S.x s:=(by rw[← jz.1];exact F.1 Q q7 W.2);have U:Vk< S.y s:=(by rw[← jz.2];exact F.2 Q q7 W.2);have jp:a< -S.x s:=(by have h1:=(sA (h4 s Q).1).2;have h2:=(Ks (Vd Q).1 (Vd Q).2).2.1;dsimp[a];linarith only[h1,h2,Y]);have jc:S.y s< b:=(by have h1:=(sA (h4 s Q).2.1).2;have h2:=(Ks (Vd Q).1 (Vd Q).2).2.1;dsimp[b];linarith only[h1,h2,Z]);have jn:f (-S.x s)=-(s*(-S.x s)+P.h0 s):=(by rw[hf_cap_agree (-S.x s) ⟨by linarith only[hf],by linarith only[h8,h3,U,he]⟩];dsimp[Vz];rw[if_pos (by linarith only[h3]:-S.x s< -Vk)];have j9:StrictMonoOn (fun σ=>-S.x σ) Ve:=fun u hu v hv qd=>(by linarith only[F.1 hu hv qd]);have jl:Yo (fun σ=>-S.x σ) Ve (-S.x s)=s:=j9.injOn (Ym (f:=fun σ=>-S.x σ) ⟨s,Q,rfl⟩) Q (Yn (f:=fun σ=>-S.x σ) ⟨s,Q,rfl⟩);rw[jl];dsimp[Vl]);have jm:f (S.y s)=s*S.y s+P.h0 s:=(by rw[hf_cap_agree (S.y s) ⟨by linarith only[h8,h3,U,hf],he⟩];dsimp[Vz];rw[if_neg (by linarith only[h8,U]),if_neg (Jl.mpr U)];have jl:Yo S.y Ve (S.y s)=s:=F.2.injOn (Ym ⟨s,Q,rfl⟩) Q (Yn ⟨s,Q,rfl⟩);rw[jl];dsimp[Vl]);have h7:∫ j in (-S.x s)..(S.y s),√(f j^2-(s*j+P.h0 s)^2)=(π/2)*xo s:=(i2 fun j k=>by rw[u0 (by linarith only[h8,h3,U])] at k;rw[hf_cap_agree j ⟨by linarith only[k.1,hf],by linarith only[k.2,he]⟩];rfl).trans (h6 s W).1;have hl:∫ j in (-S.x s)..(S.y s),(s*j+P.h0 s)/√(f j^2-(s*j+P.h0 s)^2)=0:=(i2 fun j k=>by rw[u0 (by linarith only[h8,h3,U])] at k;rw[hf_cap_agree j ⟨by linarith only[k.1,hf],by linarith only[k.2,he]⟩];rfl).trans (h6 s W).2;exact G9 z q jw hf_cont (fun j k=>(hf_bd j k).1) hf_pos hf_conc hf_der hdf_cont hdf_pos hdf_neg ⟨jp,by linarith only[h8,h3]⟩ ⟨by linarith only[h8,U],jc⟩ jn jm h7 hl
 have jy:∀ u:E3,‖u‖=1->OMA.S_mo_70391.maxSection (K6 f a b) u=C2*Zb π:=by
  intro u hu;rw[G2 f a b u hu];let T:O:=|u 0|;let J:O:=√(1-(u 0)^2);have qe:|u 0|<=1:=(by have hw:‖u‖^2=1:=(by rw[hu,Jh]);rw[Zp,s2 (Finset.sum_nonneg fun _ _=>q0 _),Fin.sum_univ_three] at hw;simp only[n2,Jj] at hw;nlinarith only[hw,q0 (u 1),q0 (u 2),Jj (u 0),o (u 0)]);have ql:0<=1-(u 0)^2:=(by nlinarith only[qe,Jj (u 0),o (u 0)]);have j3:J^2=1-(u 0)^2:=s2 ql;have js:0<=J:=s1 _
  rcases Jn js with hβ0 | hβp
  .
   have q8:T=1:=by
    have:(u 0)^2=1:=by nlinarith only[j3,hβ0]
    dsimp[T];nlinarith only[this,Jj (u 0),o (u 0)]
   have jd:(Zc 2 ![-T,J,0]:E3)=Zc 2 ![-1,0,0]:=(by ext i;fin_cases i <;> simp[q8,← hβ0]);rw[jd];unfold OMA.S_mo_70391.maxSection;refine le_antisymm (iSup_le fun t=>?_) ?_
   .
    have X:=Gv (f:=f) (a:=a) (b:=b) (t:=-t) (fun j k=>(hf_bd j k).1);dsimp only at X;rw[Jf] at X;rw[X];refine mul_le_mul' Qe (Zt ?_)
    split_ifs with ht
    . have hb:=hf_bd (-t) ht;have qj:f (-t)^2<=1:=(by nlinarith only[hb.1,hb.2]);nlinarith only[qj,Z2]
    . exact Z2.le
   .
    refine le_iSup_of_le 0 ?_
    have X:=Gv (f:=f) (a:=a) (b:=b) (t:=0) (fun j k=>(hf_bd j k).1);dsimp only at X;rw[Je] at X;rw[X,if_pos ⟨z.le,Yz q⟩,hf_0,Jh,Ja]
  .
   let s:O:=T/J;have hx:0<=s:=Qh (o _) hβp.le;have hw:1+s^2=1/J^2:=(by dsimp[s,T];field_simp[hβp.ne'];rw[j3,Jj];ring);have q9:√(1+s^2)=1/J:=by rw[hw,sqrt_div Wy,Vb,sqrt_sq hβp.le]
   have jd:(Zc 2 ![-T,J,0]:E3)=Zc 2 ![-s/√(1+s^2),1/√(1+s^2),0]:=by
    ext i;fin_cases i
    . change -T=-s/√(1+s^2);rw[q9];dsimp[s];field_simp[hβp.ne']
    . change J=1/√(1+s^2);rw[q9,Yr]
    . rfl
   rw[jd]
   have jx:∃ ha:O,2*√(1+s^2)*(∫ j in Icc a b,√(max 0 (f j^2-(s*j+ha)^2)))=π /\∀ h:O,(∫ j in Icc a b,√(max 0 (f j^2-(s*j+h)^2))) <=∫ j in Icc a b,√(max 0 (f j^2-(s*j+ha)^2)):=by
    rcases Jn hx with hs0 | hsp
    .
     refine⟨0,?_,fun h=>?_⟩
     . rw[← hs0];have H:=Fd Qe ji (fun n g=>(m n g).1) (fun n g=>(m n g).2.1) hdRc hdrc (fun n g=>(m n g).2.2.1) (fun n g=>(m n g).2.2.2) (fun n g=>(hdX_neg n ⟨g.1,Yz g.2⟩).1) (fun n g=>(hdX_neg n ⟨g.1,Yz g.2⟩).2) hf_polar;dsimp only at H;rw[Wm,tan_zero,hΦ_int_pi 1 ⟨by linarith only[hh,hi,ho],Qe⟩] at H;have qb:(∫ j in Icc a b,√(max 0 (f j^2-(0*j+0)^2))) =∫ j in (-r 0*1)..(R 0*1),√(f j^2-0^2*j^2):=(by rw[Ja,Ja,i1 (by linarith only[z,q]),← Zv];exact n3 m0 fun j _=>by simp[max_eq_right (q0 (f j))]);rw[qb];simp only[sq,J9,J7,Vb,Ja] at H ⊢;linarith only[H,show 2/(1:O)=2 by norm_num]
     . rw[← hs0];have qi:IntegrableOn (fun j=>√(max 0 (f j^2-(0*j+h)^2))) (Icc a b) volume:=(((kC.sup ((hf_cont.pow 2).sub (((kM kI).add kC).pow 2))).sqrt)).integrableOn_compact Q2;have qh:IntegrableOn (fun j=>√(max 0 (f j^2-(0*j+0)^2))) (Icc a b) volume:=(((kC.sup ((hf_cont.pow 2).sub (((kM kI).add kC).pow 2))).sqrt)).integrableOn_compact Q2;exact setIntegral_mono_on qi qh m0 fun j _=>s3 (max_le_max_left 0 (by nlinarith only[q0 h]))
    .
     by_cases hs1:1<=s
     .
      have D:0< xo s:=(by dsimp[xo];positivity);have N:xo s<=Vk:=by dsimp[xo,Vk];rw[Z8 (sP (by positivity)) (sP (by norm_num))];nlinarith only[s3 (show (2:O)<=1+s^2 by nlinarith only[hs1])]
      have j8:∀ j∈Icc (-xo s) (xo s),f j=√(1-j^2):=fun j k =>
       hf_tail j ⟨by linarith only[k.1,N,p],by linarith only[k.2,N,p]⟩
      have ju:xo s^2=1/(1+s^2):=(by dsimp[xo];rw[Ji,Jh,s2 (by positivity)]);have jr:1-xo s^2=(s*xo s)^2:=(by rw[mul_pow,ju];field_simp[Z0 (by positivity:(0:O)<1+s^2)];ring);have jn:f (-xo s)=-(s*(-xo s)+0):=(by rw[j8 (-xo s) ⟨Qe,by linarith only[D]⟩,Jg,jr,sqrt_sq (by positivity)];ring);have jm:f (xo s)=s*xo s+0:=(by rw[j8 (xo s) ⟨by linarith only[D],Qe⟩,jr,sqrt_sq (by positivity)];ring);have h7:∫ j in (-xo s)..(xo s),√(f j^2-(s*j+0)^2)=(π/2)*xo s:=(i2 fun j k=>by rw[u0 (by linarith only[D])] at k;rw[j8 j k,s2 (by nlinarith only[k.1,k.2,N,h8,p,hn,hh,hi,ho])];ring_nf).trans (Gk hsp.le);have hl:∫ j in (-xo s)..(xo s),(s*j+0)/√(f j^2-(s*j+0)^2)=0:=(by let M:O->O:=fun j=>(s*j)/√(1-j^2-s^2*j^2);have h1:(∫ j in (-xo s)..(xo s),(s*j+0)/√(f j^2-(s*j+0)^2))=∫ j in (-xo s)..(xo s),M j:=i2 fun j k=>(by rw[u0 (by linarith only[D])] at k;rw[j8 j k,s2 (by nlinarith only[k.1,k.2,N,h8,p,hn,hh,hi,ho])];dsimp[M];ring_nf);have h2:∫ j in (-xo s)..(xo s),M j=-(∫ j in (-xo s)..(xo s),M j):=(by have jj:=intervalIntegral.integral_comp_neg (a:=-xo s) (b:=xo s) (f:=M);rw[Jf] at jj;have qa:∀ j,M (-j)=-M j:=fun j=>(by dsimp[M];ring_nf);simp_rw[qa,i8] at jj;linarith only[jj]);linarith only[h1,h2]);exact⟨0,G9 z q hsp hf_cont (fun j k=>(hf_bd j k).1) hf_pos hf_conc hf_der hdf_cont hdf_pos hdf_neg ⟨by dsimp[a];linarith only[N,p,G,Y],by linarith only[D]⟩ ⟨D,by dsimp[b];linarith only[N,p,G,Z]⟩ jn jm h7 hl⟩
     .
      push Not at hs1
      by_cases hsa:Vo<=s
      . exact⟨P.h0 s,jh s ⟨hsa,hs1⟩⟩
      .
       push Not at hsa;let A:O:=arctan s;let w:O:=cos A;have jo:=K9 hsp.le;have hm:w=xo s:=jo.1;have d:0< A:=(by dsimp[A];rw[← arctan_zero];exact Yf hsp);have j4:A< Vx:=Yf hsa;have L:A<π/2:=(by linarith only[j4,j5,j6,j2,hz,q2]);have B:A∈Icc 0 (π/2):=⟨d.le,Yz L⟩;have q3:Aa< w:=(by dsimp[w,Aa];rw[← (K9 (by dsimp[Vo];linarith only[Vf.2.1]:(0:O)<=Vo)).1];change cos Vx< cos A;exact Wd ⟨d.le,by linarith only[L,Z2]⟩ ⟨jt.le,by linarith only[j5,j6,j2,hz,q2,Z2]⟩ j4);have jv:w<1:=(by dsimp[w];rw[← Wm];exact Wd ⟨Qe,by linarith only[Z2]⟩ ⟨d.le,by linarith only[L,Z2]⟩ d);have hg:w∈Icc Ka 1:=⟨by linarith only[hh,hi,q3],Yz jv⟩;have j7:0< w:=(by linarith only[h8,p,hn,hg.1]);have qm:0< R A:=(m A B).2.2.1;have qf:0< r A:=(m A B).2.2.2;have qk:l R (Icc 0 (π/2)):=fun n g=>(m n g).1.continuousWithinAt;have qg:l r (Icc 0 (π/2)):=fun n g=>(m n g).2.1.continuousWithinAt;have jb:SA (fun n=>R n*cos n) (Icc 0 (π/2)):=We (c0 _ _) (qk.mul C3) fun n g=>(by rw[W6] at g;have h:DA (fun n=>R n*cos n) (dR n*cos n+R n*-sin n) n:=((m n (e g)).1.hasDerivAt (Q3 g.1 g.2)).mul (W8 n);rw[h.deriv];linarith only[(hdX_neg n ⟨g.1,Yz g.2⟩).1]);have ja:SA (fun n=>r n*cos n) (Icc 0 (π/2)):=We (c0 _ _) (qg.mul C3) fun n g=>by rw[W6] at g;have h:DA (fun n=>r n*cos n) (dr n*cos n+r n*-sin n) n:=((m n (e g)).2.1.hasDerivAt (Q3 g.1 g.2)).mul (W8 n);rw[h.deriv];linarith only[(hdX_neg n ⟨g.1,Yz g.2⟩).2]
       have jq:R A*w< b:=by
        have:=jb ⟨Qe,Yz ji⟩ B d
        dsimp only at this;rw[Wm,Ja] at this;exact this
       have je:a< -r A*w:=by
        have:=ja ⟨Qe,Yz ji⟩ B d
        dsimp only at this;rw[Wm,Ja] at this;dsimp[a];linarith only[this]
       have jn:f (-r A*w)=-(s*(-r A*w)+0):=(by rw[(hf_polar A B).2,jo.2.1,← hm];ring);have jm:f (R A*w)=s*(R A*w)+0:=(by rw[(hf_polar A B).1,jo.2.1,← hm];ring);have h7:∫ j in (-r A*w)..(R A*w),√(f j^2-(s*j+0)^2)=(π/2)*xo s:=by have H:=Fd d.le L (fun n g=>(m n ⟨by linarith only[d,g.1],g.2⟩).1.mono (W2 d.le)) (fun n g=>(m n ⟨by linarith only[d,g.1],g.2⟩).2.1.mono (W2 d.le)) (hdRc.mono (W2 d.le)) (hdrc.mono (W2 d.le)) (fun n g=>(m n ⟨by linarith only[d,g.1],g.2⟩).2.2.1) (fun n g=>(m n ⟨by linarith only[d,g.1],g.2⟩).2.2.2) (fun n g=>(hdX_neg n ⟨by linarith only[d,g.1],Yz g.2⟩).1) (fun n g=>(hdX_neg n ⟨by linarith only[d,g.1],Yz g.2⟩).2) (fun n g=>hf_polar n ⟨by linarith only[d,g.1],g.2⟩);dsimp only at H;rw[jo.2.2.2,hΦ_int_pi w hg] at H;have jg:(∫ j in (-r A*w)..(R A*w),√(f j^2-(s*j+0)^2)) =∫ j in (-r A*w)..(R A*w),√(f j^2-s^2*j^2):=i2 fun j _=>(by ring_nf);rw[jg,← hm];have hj:2/w*∫ j in (-r A*w)..(R A*w),√(f j^2-s^2*j^2)=π:=(by simpa only[show -(cos A*r A)=-r A*w by dsimp[w];ring,show cos A*R A=R A*w by dsimp[w];ring] using H);field_simp[j7.ne'] at hj ⊢;linarith only[hj]
       have hl:∫ j in (-r A*w)..(R A*w),(s*j+0)/√(f j^2-(s*j+0)^2)=0:=by
        have H:=H3 d L (fun n g=>(m n ⟨by linarith only[d,g.1],g.2⟩).1.mono (W2 d.le)) (fun n g=>(m n ⟨by linarith only[d,g.1],g.2⟩).2.1.mono (W2 d.le)) (hdRc.mono (W2 d.le)) (hdrc.mono (W2 d.le)) (fun n g=>(m n ⟨by linarith only[d,g.1],g.2⟩).2.2.1) (fun n g=>(m n ⟨by linarith only[d,g.1],g.2⟩).2.2.2) (fun n g=>(hdX_neg n ⟨by linarith only[d,g.1],Yz g.2⟩).1) (fun n g=>(hdX_neg n ⟨by linarith only[d,g.1],Yz g.2⟩).2)
         htop_eq (fun n g=>hf_polar n ⟨by linarith only[d,g.1],g.2⟩)
        dsimp only at H;rw[jo.2.2.2,hΨ_int_zero w hg,J9] at H;have hj:∫ j in (-r A*w)..(R A*w),j/√(f j^2-s^2*j^2)=0:=(by simpa only[show -(cos A*r A)=-r A*w by dsimp[w];ring,show cos A*R A=R A*w by dsimp[w];ring] using H);have jg:(fun j=>(s*j+0)/√(f j^2-(s*j+0)^2))=fun j=>s*(j/√(f j^2-s^2*j^2)):=(by ext j;ring_nf);rw[jg,i3,hj,J9]
       exact⟨0,G9 z q hsp hf_cont (fun j k=>(hf_bd j k).1) hf_pos hf_conc hf_der hdf_cont hdf_pos hdf_neg ⟨je,by nlinarith only[qf,j7]⟩ ⟨by positivity,jq⟩ jn jm h7 hl⟩
   obtain⟨ha,hd,jk⟩:=jx;unfold OMA.S_mo_70391.maxSection;have jf:0<√(1+s^2):=sP (by positivity);refine le_antisymm (iSup_le fun t=>?_) ?_
   . have X:=Dm (f:=f) (a:=a) (b:=b) (s:=s) (h:=t*√(1+s^2)) (by linarith only[z,q]) hx hf_cont;dsimp only at X;rw[Y5 _ jf.ne'] at X;rw[X];refine mul_le_mul' Qe (Zt ?_);rw[← hd];exact d3 (jk (t*√(1+s^2))) (by positivity)
   .
    refine le_iSup_of_le (ha/√(1+s^2)) ?_
    have X:=Dm (f:=f) (a:=a) (b:=b) (s:=s) (h:=ha) (by linarith only[z,q]) hx hf_cont;dsimp only at X;rw[X,hd]
 have hy:¬ ∃ (c:E3) (rad:O),K6 f a b=Metric.closedBall c rad:=by
  obtain⟨h9,hr,q5⟩:=q6;have hq:h9∈Ico Vo 1:=⟨by dsimp[Vo];linarith only[Vf.1,hr.1],by linarith only[Vf.1,hr.2]⟩;have hp:0< h9:=(by linarith only[Vf.2.1,hr.1]);have h5:(-1:O)/√2=-Vk:=by dsimp[Vk];ring
  exact Gs (s₀:=h9) (h₀:=P.h0 h9) (by dsimp[a];linarith only[p,G,Y,h5]) (by dsimp[b];linarith only[p,G,Z,show Vk=1/√2 from rfl]) (fun j k=>hf_tail j ⟨by linarith only[k.1,p,h5],by linarith only[k.2,p,show Vk=1/√2 from rfl]⟩)
   hf_cont hp q5 (jh h9 hq).1
 have hc:(1/2:O)< Vk:=(by dsimp[Vk];rw[div_lt_div_iff₀ (by norm_num) (sP (by norm_num))];nlinarith only[s2 (by norm_num:(0:O)<=2),s1 2]);exact hy (q4 (K6 f a b) (Ha (by linarith only[z,q]) hf_cont) (Hp (fun j k=>(hf_bd j k).1) hf_conc) (G1 (by dsimp[a];linarith only[Y]) (by dsimp[b];linarith only[Z]) (fun j k=>hf_tail j ⟨by linarith only[k.1,p,hc],by linarith only[k.2,p,hc]⟩)) ⟨C2*Zb π,jy⟩)

end
end Klee3D
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70391.main) :=
 Klee3D.disproof_aux
