import OMAReductions.R_erdos_689_R1_H3_R1
import Mathlib
/- Formalization: Linmiao Xu (linrock/math-proofs, Palomar PALOMAR-2026-09-20-000002, commit 54f2725,
Apache-2.0), following Przemek Chojecki's manuscript; ported by @FarzanAhmedHossain.
Mechanically compacted bundle: comments stripped, local and declaration names shortened, Mathlib aliases,
whitespace compacted. -/
noncomputable section
open ArithmeticFunction renaming vonMangoldt→ZA,moebius→ZF,isMultiplicative_moebius→Y5,vonMangoldt_ne_zero_iff→Y6,vonMangoldt_apply_prime→Y7,moebius_apply_prime→XE,vonMangoldt_nonneg→XH,vonMangoldt_le_log→XI,zeta→XR,moebius_eq_zero_of_not_squarefree→Xj,moebius_mul_coe_zeta→X9,coe_mul_zeta_apply→ WE,abs_moebius_le_one→ WH,moebius_eq_or→ WU,one_apply→ Wb,map_zero→ SH,mul_apply→ SK
open Finset renaming mem_filter→ZB,range→ZC,sum_congr→ZG,mem_product→ZH,mem_range→ZI,Ico→ZJ,mem_Icc→ZK,prod_pos→ZL,Icc→ZM,sum_le_sum→ZP,Ioc→ZS,mem_image→Ze,mul_sum→Zk,sum_filter→Zp,mem_Ico→Zv,sum_mul→Z1,card_erase_of_mem→Z4,dvd_prod_of_mem→Z6,mem_Ioc→Z9,sum_comm→YB,mem_coe→YD,univ→YJ,prod_congr→YM,sum_const→YQ,abs_sum_le_sum_abs→YU,card_le_card→YV,mem_univ→YY,sum_sub_distrib→Yl,not_nonempty_iff_eq_empty→Yn,sum_product→Yp,mem_of_mem_filter→Yr,sum_div→Yt,sum_eq_zero→Y1,mem_powerset→XD,mem_insert→XS,sum_nonneg→XU,disjoint_left→XX,sum_le_sum_of_subset_of_nonneg→Xc,prod_mul_distrib→Xi,sum_Ico_eq_sub→Xr,sum_eq_single→Xw,sum_union→ WT,mem_union→ WV,sum_add_distrib→ WX,sum_bij→ Wi,card_product→ Wq,sum_filter_add_sum_filter_not→ Wr,card_eq_zero→ Ws,prod_natCast→ Wt,prod_nonneg→ W3,card_range→VE,sum_insert→VF,prod_image→VG,sum_subset→VO,card_image_of_injective→VY,card_univ→VZ,mem_sdiff→Vc,card_le_card_of_injOn→Vm,card_bij→Vq,prod_div_distrib→UH,mem_union_right→UO,sum_const_zero→UU,mem_union_left→Uh,card_filter_le→Uj,prod_coe_sort→Uw,filter_subset→Uz,card_image_le→U3,prod_le_prod→U7,subset_sdiff→TB,prod_insert→TJ,prod_filter→TK,mem_biUnion→TN,prod_sdiff→TW,card_equiv→TY,sum_attach→Tm,sum_nbij'→Tw,mem_erase→Tx,sum_image→Ty,prod_add→ SD,sum_ite→ SG
open Nat renaming Coprime→ZD,gcd→ZQ,totient→ZT,floor→ZU,pos_of_dvd_of_pos→Za,mul_div_cancel'→Zb,mem_divisors→Zi,coprime_mul_iff_right→Zj,mod_eq_of_lt→Zo,le_div_iff_mul_le→Zt,prime_dvd_prime_iff_eq→Z5,Prime→Z7,primeFactors_prod→YF,prime_two→YG,mod_mod_of_dvd→YI,le_of_dvd→YS,mul_pos→YW,sqrt→YZ,cast_nonneg→Yc,ne_of_gt→Yf,mod_lt→Yh,mul_mod→Yj,log→Yo,dvd_div_iff_mul_dvd→Yw,ModEq→Yx,cast_sub→Y0,totient_pos→Y9,mem_primeFactors_of_ne_zero→XF,dvd_iff_mod_eq_zero→XJ,add_mod→XK,coprime_add_mul_left_left→XM,mul_comm→XN,mod_eq_zero_of_dvd→XO,div_le_self→XT,lcm→XZ,pow_le_pow_right→Xd,cast_ne_zero→Xg,div_pos→Xl,totient_prime→Xq,cast_add→Xt,modEq_zero_iff_dvd→Xv,primeFactors_mono→Xx,Primes→Xy,gcd_dvd_left→Xz,mul_le_mul_right→X4,mem_primeFactors→X5,add_le_add_right→X6,totient_mul→ WA,mod_add_div→ WB,gcd_eq_zero_iff→ WC,gcd_comm→ WG,cast_mul→ WI,dvd_of_mem_primeFactors→ WJ,eq_zero_or_pos→ WM,pos_of_ne_zero→ WO,modEq_iff_dvd→ WR,dvd_lcm_left→ Wa,div_lt_iff_lt_mul→ Wk,dvd_add_iff_right→ Wl,not_even_iff_odd→ Wz,lt_floor_add_one→ W0,floor_mono→ W2,pow_le_pow_left→ W5,mul_le_mul_left→ W9,mul_assoc→VJ,squarefree_iff_prime_squarefree→VK,prod_primeFactors_of_squarefree→VL,div_dvd_of_dvd→VQ,coprime_div_gcd_of_squarefree→Vd,add_comm→Vf,floor_le→Vg,le_of_lt→Vh,gcd_dvd_right→Vi,even_or_odd→V7,div_lt_div_of_lt_of_dvd→UA,totient_eq_card_coprime→UB,sub_le→UG,totient_two_mul_of_odd→UK,eq_of_mul_eq_mul_left→UQ,coprime_mul_iff_left→Ud,mul_div_cancel_left→Uq,gcd_pos_of_pos_left→U5,floor_lt→U9,le_mul_of_pos_left→TA,dvd_gcd→TP,lcm_dvd→TZ,gcdA→Tj,gcdB→Tk,div_le_div_right→Tn,dvd_lcm_right→ SM,gcd_eq_gcd_ab→ SN,le_floor_iff→ SP,gcd_eq_right→ SU,dvd_gcd_iff→ SY,div_add_mod→ SZ,le_self_pow→ Sa,le_add_left→ Se,div_lt_self→ Sh
open Real renaming log→ZE,exp→ZV,pi→ZW,log_natCast_nonneg→Zz,dist_eq→Z8,sin→YH,sqrt→YL,log_le_log→YP,norm_eq_abs→Yq,rpow_natCast→Yv,log_nonneg→XP,exp_pos→Xf,log_pos→ Wg,exp_le_exp→ Wh,pi_pos→ Wn,rpow_mul→ W6,sin_nonneg_of_nonneg_of_le_pi→VB,exp_add→VT,pi_ne_zero→V0,nat_sqrt_le_real_sqrt→UC,exp_zero→UN,sqrt_sq→Uk,tendsto_log_atTop→Uv,volume_closedBall→U4,cos→TE,add_one_le_exp→TQ,natLog_le_logb→TU,rpow_le_rpow→T8,sqrt_eq_rpow→T9,exp_nat_mul→ SJ
open Metric renaming closedBall→ZO,mem_closedBall→Zm,isClosed_closedBall→Ym,closedBall_subset_closedBall→Yz
open Set renaming Ioc→ZR,mem_iUnion→Zr,inter_subset_left→Zu,Icc→Zy,disjoint_left→Xb,mem_inter_iff→ WS,mem_preimage→Vw,mem_iUnion₂→V6,InjOn→Ur,inter_subset_right→TD,mem_Icc→Te,mem_Ioc→Tf
open ZMod renaming natCast_eq_zero_iff→Zd,coprime_mod_iff_coprime→Zn,natCast_eq_natCast_iff→Z3,natCast_zmod_val→YC,natCast_eq_natCast_iff'→Yy,prodEquivPi→Y3,val_natCast_of_lt→Xo
open Filter.Eventually renaming of_forall→Zl
open Int renaming cast_natCast→Zw,gcd→YK,cast_mul→Xh,natCast_dvd_natCast→Xm,cast_zero→X0,gcd_add_mul_left_left→ WQ,gcd_natCast_natCast→ WZ,emod_add_mul_ediv→ Wm,toNat_of_nonneg→VA,emod_lt_of_pos→VS,emod_nonneg→V9,cast_one→U6,ceil_lt_add_one→Tz,gcd_dvd_right→ SI,gcd_dvd_left→ SO
open MeasureTheory renaming integral_const_mul→Yd,norm_integral_le_integral_norm→Y8,setIntegral_mono_on→ Wf,integral_add→ W7,integral_sub→ W8
open Complex renaming norm_real→Yk,abs_re_le_norm→Xk,I→X8,sub_re→Vt,normSq_eq_norm_sq→Vz,exp_eq_one_iff→UE,ofReal_ne_zero→UF,norm_natCast→UZ,I_ne_zero→TI,mul_re→T7,re_sum→ SF
open Continuous renaming intervalIntegrable→XC
open Squarefree renaming squarefree_of_dvd→XG
open Filter renaming eventually_all_finset→XL,atTop→Xn
open Prod renaming ext→XQ,fst→ Sb
open Nat.Prime renaming pow_minFac→Xp,not_coprime_iff_dvd→VN
open Function renaming Periodic→ WK,Injective→Ut,comp_def→U8
open Filter.Tendsto renaming congr'→ WL
open Nat.Coprime renaming prod_right→ WP
open Set.Subset renaming antisymm→ Wd
open Nat.ModEq renaming cancel_right_of_coprime→ Wv
open ArithmeticFunction.IsMultiplicative renaming eulerProduct_hasProd→VR
open Circle renaming norm_coe→Vk
open Classical renaming byContradiction→Vr
open MeasurableSet renaming iUnion→Vv
open Summable renaming of_nonneg_of_le→V5
open Equiv renaming mulLeft₀→V8,addRight→ SX
open Fintype renaming card→UJ,mem_piFinset→Ue,piFinset→TV
open Dvd renaming intro→Um
open Subtype renaming ext→ Sd
alias Zq:=squeeze_zero'
alias YA:=tendsto_natCast_atTop_atTop
alias YN:=norm_mul
alias YO:=one_div_le_one_div_of_le
alias Yb:=sq_nonneg
alias Y4:=div_le_iff₀
alias XB:=nsmul_eq_mul
alias XV:=dvd_mul_of_dvd_left
alias X7:=mul_assoc
alias WD:=dvd_mul_left
alias Wj:=div_eq_div_iff
alias Ww:=div_le_div_of_nonneg_left
alias Ve:=div_lt_one
alias UL:=sq_pos_of_pos
alias UR:=div_le_one
alias Tu:=le_div_iff₀
alias Tv:=div_ne_zero
alias Sj:=mul_left_comm
section
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap
open scoped ContDiff
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n:ℕ}
structure CS (n:ℕ) (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
 toFun:ℝ→E
 h1:ContDiff ℝ n toFun
 h2:HasCompactSupport toFun
structure W1 (n:ℕ) (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
 toFun:ℝ→E
 smooth:ContDiff ℝ n toFun
 integrable:∀ ⦃k⦄,k≤n→Integrable (iteratedDeriv k toFun)
abbrev W21:=W1 2 ℂ
section lemmas
lemma acC:ContDiff ℝ ∞ ofReal:=by
 have key x:HasDerivAt ofReal 1 x:=hasDerivAt_id x |>.ofReal_comp
 have key':deriv ofReal= fun _=>1:=by ext x ; exact (key x).deriv
 refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt,?_⟩
 simpa[key'] using contDiff_const
end lemmas
namespace CS
variable {f:CS n E} {R x v:ℝ}
instance:CoeFun (CS n E) (fun _=>ℝ→E) where coe:=CS.toFun
instance:Coe (CS n ℝ) (CS n ℂ) where coe f:=⟨fun x =>f x,
 acC.of_le (mod_cast le_top) |>.comp f.h1,f.h2.comp_left (g:= ofReal) rfl⟩
def neg (f:CS n E):CS n E where
 toFun:= -f
 h1:= f.h1.neg
 h2:=by simpa[HasCompactSupport,tsupport] using f.h2
instance:Neg (CS n E) where neg:=neg
@[simp] lemma neg_apply {x:ℝ}:(-f) x = - (f x):=rfl
def smul (R:ℝ) (f:CS n E):CS n E:=⟨R•f,f.h1.const_smul R,f.h2.smul_left⟩
instance:HSMul ℝ (CS n E) (CS n E) where hSMul:=smul
@[simp] lemma smul_apply:(R•f) x =R•f x:=rfl
lemma continuous (f:CS n E):Continuous f:= f.h1.continuous
def deriv (f:CS (n+1) E):CS n E where
 toFun:=_root_.deriv f
 h1:=(contDiff_succ_iff_deriv.mp f.h1).2.2
 h2:= f.h2.deriv
lemma hasDerivAt (f:CS (n+1) E) (x:ℝ):HasDerivAt f (f.deriv x) x:=
 (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt
end CS
namespace trunc
end trunc
namespace W1
instance:CoeFun (W1 n E) (fun _=>ℝ→E) where coe:=W1.toFun
lemma continuous (f:W1 n E):Continuous f:= f.smooth.continuous
lemma differentiable (f:W1 (n+1) E):Differentiable ℝ f:=
 f.smooth.differentiable (by simp)
lemma iteratedDeriv_sub {f g:ℝ→E} (hf:ContDiff ℝ n f) (hg:ContDiff ℝ n g):
  iteratedDeriv n (f - g)=iteratedDeriv n f - iteratedDeriv n g:=by
 induction n generalizing f g with
 | zero=>rfl
 | succ n ih=>
   have hf':ContDiff ℝ n (deriv f):=hf.iterate_deriv' n 1
   have hg':ContDiff ℝ n (deriv g):=hg.iterate_deriv' n 1
   have hfg:deriv (f - g)=deriv f - deriv g:=by
    ext x ; apply deriv_sub
    · exact (hf.differentiable (by simp)).differentiableAt
    · exact (hg.differentiable (by simp)).differentiableAt
   simp_rw[iteratedDeriv_succ', ← ih hf' hg',hfg]
def deriv (f:W1 (n+1) E):W1 n E where
 toFun:=_root_.deriv f
 smooth:= contDiff_succ_iff_deriv.mp f.smooth |>.2.2
 integrable k hk:=by
  simpa[iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)
lemma hasDerivAt (f:W1 (n+1) E) (x:ℝ):HasDerivAt f (f.deriv x) x:=
 f.differentiable.differentiableAt.hasDerivAt
def sub (f g:W1 n E):W1 n E where
 toFun:= f - g
 smooth:= f.smooth.sub g.smooth
 integrable k hk:=by
  have hf:ContDiff ℝ k f:= f.smooth.of_le (by simp[hk])
  have hg:ContDiff ℝ k g:=g.smooth.of_le (by simp[hk])
  simpa[iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)
instance:Sub (W1 n E) where sub:=sub
lemma Pt {f:𝓢(ℝ,ℂ)}:Integrable (iteratedDeriv n f):=by
 induction n generalizing f with
 | zero=>exact f.integrable
 | succ n ih=>simpa[iteratedDeriv_succ'] using! ih (f:=SchwartzMap.derivCLM ℝ ℂ f)
def afH (f:𝓢(ℝ,ℂ)):W1 n ℂ where
 toFun:= f
 smooth:= f.smooth n
 integrable _ _:=Pt
end W1
namespace W21
variable {f:W21}
def norm (f:ℝ→ℂ):ℝ:=
 (∫ v, ‖f v‖)+(4*π^2)⁻¹*(∫ v, ‖deriv (deriv f) v‖)
instance:Norm W21 where norm:=norm∘W1.toFun
instance:Coe 𝓢(ℝ,ℂ) W21 where coe:=W1.afH
def al4 (f:CS 2 ℂ):W21:=by
 refine ⟨f,f.h1,fun k hk=>?_⟩ ; match k with
 | 0=>exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
 | 1=>simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
 | 2=>simpa[iteratedDeriv_succ] using
   (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv
instance:Coe (CS 2 ℂ) W21 where coe:=al4
instance:HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
 hMul g f:=⟨g*f,g.h1.mul f.smooth,g.h2.mul_right⟩
instance:HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f:=(g:CS 2 ℂ)*f
end W21
end
section
open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
 SchwartzMap VectorFourier BigOperators
local instance {E:Type*}:Coe (E→ℝ) (E→ℂ):=⟨fun f n=>f n⟩
section lemmas
@[simp] theorem afG (z:Circle): ‖z.val‖₊ =1:=NNReal.coe_eq_one.mp (Vk z)
@[simp] theorem ahL (z:Circle) (s:ℂ): ‖z•s‖₊ = ‖s‖₊ :=by
 simp[show z•s=z.val*s from rfl]
def e (u:ℝ):ℝ→ᵇ ℂ where
 toFun v:=𝐞 (-v*u)
 map_bounded':=
  ⟨2,fun x y=> ((dist_le_norm_add_norm _ _).trans (add_le_add (le_of_eq (Vk _)) (le_of_eq (Vk _)))).trans_eq one_add_one_eq_two⟩
@[simp] lemma aoc (u:ℝ) (v:ℝ):e u v=𝐞 (-v*u):=rfl
@[simp] lemma aoC {f:ℝ→ℂ} {u:ℝ}:𝓕 (fun x => -f x) u= - 𝓕 f u:=by
 simp[fourier_eq,integral_neg]
@[simp] lemma al5 {f g:ℝ→ℂ} (hf:Integrable f) (hg:Integrable g) (x:ℝ):
  𝓕 (fun x =>f x+g x) x =𝓕 f x+𝓕 g x:=by
 have:Continuous fun p:ℝ×ℝ↦((innerₗ ℝ) p.1) p.2:= continuous_inner
 have:= fourierIntegral_add continuous_fourierChar this hf hg
 exact congr_fun this x
@[simp] lemma aoD {f g:ℝ→ℂ} (hf:Integrable f) (hg:Integrable g) (x:ℝ):
  𝓕 (fun x =>f x - g x) x =𝓕 f x - 𝓕 g x:=by
 simpa[sub_eq_add_neg,Pi.neg_def] using al5 hf hg.neg x
@[simp] lemma aoE {f:ℝ→ℂ} {c:ℂ} {u:ℝ}:
  𝓕 (fun x =>c*f x) u= c*𝓕 f u:=by
 exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u
end lemmas
@[simp] lemma akU:deriv ofReal= fun _=>1:=by
 ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv
end
section
open Complex Set Topology
open scoped Interval
variable {z w:ℂ} {c:ℝ}
namespace Rectangle
lemma symm:Rectangle z w=Rectangle w z:=by
 simp[Rectangle,uIcc_comm]
end Rectangle
@[simp] theorem abY (s t:Set ℝ):
  equivRealProdCLM.symm ⁻¹' (s×ℂ t)=s×ˢ t:=
 rfl
@[simp] theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R:Type*} {S:Type*} [Semiring R]
  [Semiring S] {σ:R→+*S} {σ':S→+*R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  (M:Type*) [TopologicalSpace M]
  [AddCommMonoid M] {M₂:Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
  [Module S M₂] (e:M≃SL[σ] M₂):
  ⇑e.toLinearEquiv.symm=e.symm:=
 rfl
end
section
open Complex Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g:ℂ→E} {z w p c A:ℂ}
 {x x₁ x₂ y y₁ y₂ σ:ℝ}
def abi (f:ℂ→E) (x₁ x₂ y:ℝ):E:=
 ∫ x in x₁..x₂,f (x+y *I)
def abj (f:ℂ→E) (x y₁ y₂:ℝ):E:=
 I• ∫ y in y₁..y₂,f (x+y *I)
def LG (f:ℂ→E) (z w:ℂ):E:=
 abi f z.re w.re z.im - abi f z.re w.re w.im+
 abj f w.re z.im w.im - abj f z.re z.im w.im
def Gp (f:ℂ→E) (z w:ℂ):Prop:=
 IntervalIntegrable (fun x =>f (x+z.im*I)) volume z.re w.re∧
 IntervalIntegrable (fun x =>f (x+w.im*I)) volume z.re w.re∧
 IntervalIntegrable (fun y=>f (w.re+y *I)) volume z.im w.im∧
 IntervalIntegrable (fun y=>f (z.re+y *I)) volume z.im w.im
lemma Gp.add {f g:ℂ→E}
  (hf:Gp f z w) (hg:Gp g z w):
  LG (f+g) z w=LG f z w+LG g z w:=by
 dsimp[LG,abi,abj]
 have h₁:=intervalIntegral.integral_add hf.1 hg.1
 have h₂:=intervalIntegral.integral_add hf.2.1 hg.2.1
 have h₃:=intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
 have h₄:=intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
 rw[h₁,h₂,h₃,h₄]
 module
end
section
section SWShims
open ArithmeticFunction Complex
end SWShims
open DirichletCharacter Complex
section ConjSymmetry
open Finset Filter Metric Topology
end ConjSymmetry
section ZetaWindow
open Finset Filter Topology Metric
end ZetaWindow
section TrivCharHeight
open Metric
end TrivCharHeight
section Quad341
open Metric
end Quad341
open PowerSeries ArithmeticFunction Finset Filter
section LandauCount
open Metric
end LandauCount
open DirichletCharacter Complex Metric
section CrossFileInputs
open DirichletCharacter Complex Metric MeasureTheory
open DirichletCharacter Complex Metric MeasureTheory
namespace GoldbachChain
open Finset
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def e (x:ℝ):ℂ:=Complex.exp (2*ZW*X8*x)
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Nl (x:ℝ): ‖e x‖ =1:=by
 rw[e,Complex.norm_exp]
 have:(2*(ZW:ℂ)*X8*(x:ℂ)).re=0:=by
  simp[T7,Complex.mul_im]
 rw[this,UN]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma agy (α:ℝ) (n:ℕ):e (n*α)=(e α)^n:=by
 rw[e,e, ← Complex.exp_nat_mul]
 congr 1
 push_cast; ring
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma LH (x y:ℝ):e x*e y=e (x+y):=by
 rw[e,e,e, ← Complex.exp_add]; congr 1; push_cast; ring
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma akV (x:ℝ):(starRingEnd ℂ) (e x)=e (-x):=by
 rw[e,e, ← Complex.exp_conj]; congr 1
 simp only[map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat]
 push_cast; ring
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma adu (z:ℂ) (hz:z≠1) (hz1: ‖z‖ =1) (N:ℕ):
  ‖∑ n∈ZC N,z^n‖ ≤2/ ‖z - 1‖ :=by
 have aoF:(0:ℝ)< ‖z - 1‖ :=by
  rw[norm_pos_iff]; exact sub_ne_zero_of_ne hz
 rw[geom_sum_eq hz,norm_div]
 gcongr
 calc ‖z^N - 1‖ ≤ ‖z^N‖ + ‖(1:ℂ)‖ :=norm_sub_le _ _
  _=2:=by rw[norm_pow,hz1]; norm_num
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma QS (α:ℝ): ‖e α - 1‖ =2* |YH (ZW*α)| :=by
 have akW:e α=Complex.exp ((↑(2*ZW*α):ℂ)*X8):=by
  rw[e]; congr 1; push_cast; ring
 have hre:(e α).re=TE (2*ZW*α):=by
  rw[akW]; exact Complex.exp_ofReal_mul_I_re _
 have him:(e α).im=YH (2*ZW*α):=by
  rw[akW]; exact Complex.exp_ofReal_mul_I_im _
 have e1:TE (2*ZW*α)=2*TE (ZW*α)^2 - 1:=by
  rw[show 2*ZW*α=2*(ZW*α) by ring]; exact Real.cos_two_mul _
 have e2:YH (2*ZW*α)
   =2*YH (ZW*α)*TE (ZW*α):=by
  rw[show 2*ZW*α=2*(ZW*α) by ring]; exact Real.sin_two_mul _
 have hnn:(0:ℝ)≤2* |YH (ZW*α)| :=by positivity
 rw[← Uk (norm_nonneg (e α - 1)), ← Uk hnn]
 congr 1
 rw[← Vz,Complex.normSq_apply]
 simp only[Vt,Complex.sub_im,Complex.one_re,Complex.one_im,hre,him]
 rw[e1,e2,mul_pow,sq_abs]
 nlinarith[Real.sin_sq_add_cos_sq (ZW*α)]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma adv (α:ℝ) (oE:YH (ZW*α)≠0) (N:ℕ):
  ‖∑ n∈ZC N,e (n*α)‖ ≤1/ |YH (ZW*α)| :=by
 have LO:e α≠1:=by
  intro h
  have h0: ‖e α - 1‖ =2* |YH (ZW*α)| :=QS α
  rw[h,sub_self,norm_zero]at h0
  have: |YH (ZW*α)| =0:=by linarith[abs_nonneg (YH (ZW*α))]
  exact oE (abs_eq_zero.mp this)
 have vW:∑ n∈ZC N,e (n*α)=∑ n∈ZC N,(e α)^n:=
  ZG rfl (fun n _=>agy α n)
 have key: ‖∑ n∈ZC N,e (n*α)‖ ≤2/ ‖e α - 1‖ :=by
  rw[vW]; exact adu (e α) LO (Nl α) N
 rw[QS α]at key
 have aiE:(0:ℝ)< |YH (ZW*α)| :=abs_pos.mpr oE
 calc ‖∑ n∈ZC N,e (n*α)‖ ≤2/(2* |YH (ZW*α)|):=key
  _=1/ |YH (ZW*α)| :=by rw[div_mul_eq_div_div]; norm_num
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma abh (α:ℝ):2* |α - round α| ≤ |YH (ZW*α)| :=by
 set m:ℤ:=round α with hm
 set r :ℝ:=α - (m:ℝ) with hr
 have agz: |r| ≤1/2:=by rw[hr]; exact abs_sub_round α
 have aiF:ZW*α=ZW*r+(m:ℝ)*ZW:=by
  rw[hr]; ring
 have aeL:YH (ZW*α)=(-1)^m*YH (ZW*r):=by
  rw[aiF,Real.sin_add_int_mul_pi]
 have al6: |YH (ZW*α)| = |YH (ZW*r)| :=by
  rw[aeL,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
 have hpr : |YH (ZW*r)| =YH (ZW* |r|):=by
  by_cases aeG:0≤ r
  · rw [abs_of_nonneg aeG,
     abs_of_nonneg (VB (by positivity)
      (by nlinarith[Wn,(abs_le.mp agz).2]))]
  · replace aeG:r<0:=not_le.mp aeG
    have anj:YH (ZW*r)≤ 0:=by
     have h1:0≤YH (ZW*(-r)):=
      VB (by nlinarith[Wn])
       (by nlinarith[Wn,(abs_le.mp agz).1])
     rw[show ZW*(-r)= -(ZW*r) by ring,Real.sin_neg]at h1
     linarith
    rw [abs_of_neg aeG,abs_of_nonpos anj,
     show ZW* -r= -(ZW*r) by ring,Real.sin_neg]
 have ajM:2* |r| ≤YH (ZW* |r|):=by
  have hj:=Real.le_sin_mul (x:=2* |r|) (by positivity) (by nlinarith[agz])
  rwa[show ZW/2*(2* |r|)=ZW* |r| by ring]at hj
 calc 2* |α - round α| =2* |r| :=by rw[hr]
  _≤YH (ZW* |r|):=ajM
  _= |YH (ZW*r)| :=hpr.symm
  _= |YH (ZW*α)| :=al6.symm
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aeb (α:ℝ) (oE:YH (ZW*α)≠0) (N:ℕ):
  ‖∑ n∈ZC N,e (n*α)‖ ≤1/(2* |α - round α|):=by
 have h2:=abh α
 have hd:(0:ℝ)<2* |α - round α| :=by
  rcases (abs_nonneg (α - (round α:ℝ))).lt_or_eq with h | h
  · positivity
  · exfalso; apply oE
    have hz:α - (round α:ℝ)=0:=abs_eq_zero.mp h.symm
    have al7:α=(round α:ℝ):=by linarith
    rw [al7,show ZW*(round α:ℝ)=(round α:ℝ)*ZW by ring,
     Real.sin_int_mul_pi]
 exact le_trans (adv α oE N) (YO hd h2)
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aah (α:ℝ) (N:ℕ): ‖∑ n∈ZC N,e (n*α)‖ ≤N:=by
 calc ‖∑ n∈ZC N,e (n*α)‖
   ≤∑ n∈ZC N, ‖e (n*α)‖ :=norm_sum_le _ _
  _=N:=by simp[Nl]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma abZ (β:ℝ) (M:ℕ):
  ‖∑ n ∈ZC M,e (n*β)‖
   ≤(if β - round β=0 then (M:ℝ)
    else min (M:ℝ) (1/(2* |β - round β|))):=by
 split
 · exact aah β M
 · rename_i LO
   apply le_min (aah β M)
   have aeL:YH (ZW*β)≠0:=by
    intro h0
    apply LO
    rw[Real.sin_eq_zero_iff]at h0
    obtain ⟨n,hn⟩:=h0
    have h2:ZW*(n:ℝ)=ZW*β:=by linear_combination hn
    have hβ:β=(n:ℝ):=(mul_left_cancel₀ V0 h2).symm
    rw[hβ,round_intCast]
    ring
   exact aeb β aeL M
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma abk (α:ℝ):e α=1↔∃ k:ℤ,α=(k:ℝ):=by
 rw[e,UE]
 have al8:(2*(ZW:ℂ)*X8)≠0:=
  mul_ne_zero (mul_ne_zero (by norm_num) (UF.mpr V0))
   TI
 constructor
 · rintro ⟨k,hk⟩
   refine ⟨k,?_⟩
   rw[mul_comm ((k:ℤ):ℂ) (2*(ZW:ℂ)*X8)]at hk
   exact_mod_cast mul_left_cancel₀ al8 hk
 · rintro ⟨k,rfl⟩
   exact ⟨k,by push_cast; ring⟩
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def qP (P Q:ℕ):Set ℝ:=
 ⋃ q∈Zy 1 P, ⋃ a:ℤ,ZO ((a:ℝ)/q) (1/(q*(Q+1)))
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def nJ (P:ℕ):Finset (ℕ×ℤ):=
 (ZM 1 P×ˢ ZM (-(P:ℤ)) (2*P)).filter
   (fun pq=>YK pq.2 pq.1=1)
namespace MinSum
open Finset
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aaz (β:ℝ) (A B:ℕ):
  ‖∑ d ∈ZJ A B,e (d*β)‖
   ≤(if β - round β=0 then ((B - A:ℕ):ℝ)
    else min ((B - A:ℕ):ℝ) (1/(2* |β - round β|))):=by
 have pJ:∑ d∈ZJ A B,e (d*β)
   =e (A*β)*∑ k∈ZC (B - A),e (k*β):=by
  rw[Finset.sum_Ico_eq_sum_range,Zk]
  apply ZG rfl
  intro k _
  rw[LH]
  congr 1
  push_cast
  ring
 rw[pJ,YN,Nl,one_mul]
 exact abZ β (B - A)
section VaughanDecomposition
open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
end VaughanDecomposition
end MinSum
open MinSum
open Finset
namespace MinorArc
end MinorArc
namespace MinorArc
open Finset
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aaM (a:ℤ):e ((a:ℝ))=1:=(abk _).mpr ⟨a,rfl⟩
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma DX (a:ℤ) (q:ℕ) (hq:q≠0):
  ∑ n∈ZC q,e ((a:ℝ)*n/q)=if (q:ℤ)∣a then (q:ℂ) else 0:=by
 have hqR:(q:ℝ)≠0:=Xg.mpr hq
 have EU:∀ n:ℕ,e ((a:ℝ)*n/q)=(e ((a:ℝ)/q))^n:=by
  intro n
  rw[← agy,show (n:ℝ)*((a:ℝ)/q)=(a:ℝ)*n/q by ring]
 rw[ZG rfl (fun n _=>EU n)]
 have hzq:(e ((a:ℝ)/q))^q=1:=by
  rw[← agy,show (q:ℝ)*((a:ℝ)/q)=(a:ℝ) by field_simp]
  exact aaM a
 by_cases Ob:(q:ℤ)∣a
 · obtain ⟨k,hk⟩:= Ob
   have hz:e ((a:ℝ)/q)=1:=by
    rw[show ((a:ℝ)/q)=(k:ℝ) by rw[hk]; push_cast; field_simp]
    exact aaM k
   rw[if_pos ⟨k,hk⟩]
   simp[hz]
 · have ank:e ((a:ℝ)/q)≠1:=by
    intro hz
    rw[abk]at hz
    obtain ⟨k,hk⟩:=hz
    apply Ob
    refine ⟨k,?_⟩
    have h1:(a:ℝ)=(k:ℝ)*(q:ℝ):=by rw[← hk]; field_simp
    have h2:(a:ℝ)=(q:ℝ)*(k:ℝ):=by rw[h1]; ring
    exact_mod_cast h2
   rw[geom_sum_eq ank,hzq,sub_self,zero_div,if_neg Ob]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma agA (k:ℤ):
  ∫ α in (0:ℝ)..1,e ((k:ℝ)*α)=if k=0 then 1 else 0:=by
 by_cases hk:k=0
 · subst hk
   rw[if_pos rfl]
   have al9:∀ α∈Set.uIcc (0:ℝ) 1,e (((0:ℤ):ℝ)*α)=1:=by
    intro α _; simp only[X0,zero_mul]; simp[e]
   rw[intervalIntegral.integral_congr al9,intervalIntegral.integral_const]
   norm_num
 · rw [if_neg hk]
   set c:ℂ:=2*(ZW:ℂ)*X8*(k:ℂ) with hc
   have akX:c≠0:=by
    rw[hc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
     (UF.mpr V0)) TI)
     (by exact_mod_cast hk)
   have ama:Complex.exp c=1:=by
    rw[hc,UE]; exact ⟨k,by ring⟩
   have akY:∀ α∈Set.uIcc (0:ℝ) 1,
     HasDerivAt (fun α:ℝ=>Complex.exp (c*↑α)/c) (e ((k:ℝ)*α)) α:=by
    intro α _
    have h1:HasDerivAt (fun α:ℝ=>c*(↑α:ℂ)) c α:=by
     simpa using (Complex.ofRealCLM.hasDerivAt).const_mul c
    have h2:HasDerivAt (fun α:ℝ=>Complex.exp (c*↑α))
     (Complex.exp (c*↑α)*c) α:=h1.cexp
    have h3:=h2.div_const c
    rw[mul_div_assoc,div_self akX,mul_one]at h3
    have aaN:e ((k:ℝ)*α)=Complex.exp (c*↑α):=by
     rw[e,hc]; push_cast; ring_nf
    rw[aaN]; exact h3
   have amb:IntervalIntegrable (fun α:ℝ=>e ((k:ℝ)*α)) MeasureTheory.volume 0 1:=by
    apply XC; unfold e; fun_prop
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt akY amb]
   rw[Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero,ama]
   ring
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
open MeasureTheory in
lemma aai (f:ℝ→ℂ) (hf:Continuous f) (m:Set ℝ)
  (aaO:m⊆ZR (0:ℝ) 1):
  ∫ α in m, ‖f α‖ ^2≤ ∫ α in (0:ℝ)..1, ‖f α‖ ^2:=by
 rw[intervalIntegral.integral_of_le zero_le_one]
 apply setIntegral_mono_set ((hf.norm.pow 2).integrableOn_Ioc)
 · exact Zl (fun α=>Yb ‖f α‖)
 · exact HasSubset.Subset.eventuallyLE aaO
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma abl (a : ℕ →ℂ) (β:ℝ) (N:ℕ) (B:ℝ)
  (hB:∀ t≤N, ‖∑ n∈ZC t,a n‖ ≤B):
  ‖∑ n∈ZC N,a n*e ((n:ℝ)*β)‖
   ≤B*(1+2*ZW*N* |β|):=by
 have hB0:0≤B:=le_trans (norm_nonneg _) (hB 0 (Nat.zero_le N))
 have aoS:(0:ℝ)≤2*ZW*N* |β| :=by positivity
 rcases WM N with hN0 | aoG
 · subst hN0
   simp only[Finset.range_zero,Finset.sum_empty,norm_zero]
   exact mul_nonneg hB0 (by linarith)
 have RH:∀ i:ℕ, ‖e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β)‖
    ≤2*ZW* |β| :=by
   intro i
   have amc:e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β)
     =e ((i:ℝ)*β)*(e β - 1):=by
    rw[mul_sub,mul_one,LH]
    congr 1
    push_cast
    ring
   rw[amc,YN,Nl,one_mul,QS]
   have aeL:=Real.abs_sin_le_abs (x:=ZW*β)
   have hpi: |ZW*β| =ZW* |β| :=by
    rw[abs_mul,abs_of_pos Wn]
   linarith[aeL,hpi.le,hpi.ge]
 have agB : ∑ n∈ZC N,a n*e ((n:ℝ)*β)
    = e (((N - 1:ℕ):ℝ)*β)*(∑ n∈ZC N,a n)
     - ∑ i∈ZC (N - 1),
      (e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β))*∑ j∈ZC (i+1),a j:=by
  have h:=Finset.sum_range_by_parts (f:= fun m:ℕ=>e ((m:ℝ)*β)) (g:=a) (n:=N)
  simp only[smul_eq_mul]at h
  calc ∑ n∈ZC N,a n*e ((n:ℝ)*β)
     = ∑ n∈ZC N,e ((n:ℝ)*β)*a n:=by
        apply ZG rfl
        intro n _
        ring
    _=_:=h
 rw[agB]
 calc ‖e (((N - 1:ℕ):ℝ)*β)*(∑ n∈ZC N,a n)
       - ∑ i∈ZC (N - 1),
        (e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β))*∑ j∈ZC (i+1),a j‖
    ≤ ‖e (((N - 1:ℕ):ℝ)*β)*(∑ n∈ZC N,a n)‖
       + ‖∑ i∈ZC (N - 1),
        (e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β))*∑ j∈ZC (i+1),a j‖ :=
       norm_sub_le _ _
   _ ≤ B + ((N - 1:ℕ):ℝ)*(2*ZW* |β| *B):=by
       apply add_le_add
       · rw[YN,Nl,one_mul]
         exact hB N le_rfl
       · calc ‖∑ i∈ZC (N - 1),
           (e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β))*∑ j∈ZC (i+1),a j‖
           ≤ ∑ i∈ZC (N - 1),
               ‖(e (((i+1:ℕ):ℝ)*β) - e ((i:ℝ)*β))*∑ j∈ZC (i+1),a j‖ :=
               norm_sum_le _ _
          _ ≤ ∑ _i∈ZC (N - 1),2*ZW* |β| *B:=by
               apply ZP
               intro i hi
               rw[YN]
               apply mul_le_mul (RH i) (hB (i+1) ?_) (norm_nonneg _) (by positivity)
               rw[ZI]at hi
               omega
          _ = ((N - 1:ℕ):ℝ)*(2*ZW* |β| *B):=by
               rw[YQ,XB,VE]
   _ ≤ B *(1+2*ZW*N* |β|):=by
       have hle:((N - 1:ℕ):ℝ)≤(N:ℝ):=by
        exact_mod_cast UG N 1
       have hnn:(0:ℝ)≤2*ZW* |β| :=by positivity
       nlinarith[hB0,hnn,hle,mul_le_mul_of_nonneg_right hle hnn]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma acg (g :ℕ→ℂ) (κ:ℂ) (q r N:ℕ) (β:ℝ) (B:ℝ)
  (hB :∀ t≤N, ‖(∑ n∈(ZC t).filter (fun n=>n % q=r),g n)
   - (t:ℂ)*κ‖ ≤B):
  ‖(∑ n∈(ZC N).filter (fun n=>n % q=r),g n*e ((n:ℝ)*β))
   - κ*∑ n∈ZC N,e ((n:ℝ)*β)‖
   ≤B*(1+2*ZW*N* |β|):=by
 set a:ℕ→ℂ:= fun n=> (if n % q=r then g n else 0) - κ with ha
 have aiG:∀ t:ℕ,∑ n∈ZC t,a n
   =(∑ n∈(ZC t).filter (fun n=>n % q=r),g n) - (t:ℂ)*κ:=by
  intro t
  rw[ha]
  rw [Yl,SG,UU,add_zero,
   YQ,VE]
  simp[XB]
 have ahM : ∑ n∈ZC N,a n*e ((n:ℝ)*β)
   = (∑ n∈(ZC N).filter (fun n=>n % q=r),g n*e ((n:ℝ)*β))
    - κ*∑ n∈ZC N,e ((n:ℝ)*β):=by
  rw[ha]
  have EU:∀ n:ℕ,((if n % q=r then g n else 0) - κ)*e ((n:ℝ)*β)
    =(if n % q=r then g n*e ((n:ℝ)*β) else 0) - κ*e ((n:ℝ)*β):=by
   intro n
   by_cases h:n % q=r
   · rw[if_pos h,if_pos h]
     ring
   · rw[if_neg h,if_neg h]
     ring
  calc ∑ n ∈ZC N,((if n % q=r then g n else 0) - κ)*e ((n:ℝ)*β)
    = ∑ n∈ZC N,
         ((if n % q=r then g n*e ((n:ℝ)*β) else 0) - κ*e ((n:ℝ)*β)):=by
        apply ZG rfl
        intro n _
        exact EU n
   _ = (∑ n∈ZC N,if n % q=r then g n*e ((n:ℝ)*β) else 0)
        - ∑ n∈ZC N,κ*e ((n:ℝ)*β):=by
        rw[Yl]
   _ = (∑ n∈(ZC N).filter (fun n=>n % q=r),g n*e ((n:ℝ)*β))
        - κ*∑ n∈ZC N,e ((n:ℝ)*β):=by
        rw[SG,UU,add_zero,Zk]
 rw[← ahM]
 apply abl
 intro t ht
 rw[aiG t]
 exact hB t ht
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
open ArithmeticFunction in
lemma PO (a : ℤ) (q:ℕ) (hq:0<q) (ha:YK a q=1):
  ∑ r∈(ZC q).filter (fun r=>ZQ r q=1),e ((a:ℝ)*r/q)
   =(ZF q:ℂ):=by
 classical
 have Kk:q≠0:=hq.ne'
 have aiH:∀ n:ℕ,n≠0→
   (∑ d∈n.divisors,(ZF d:ℂ))=if n=1 then 1 else 0:=by
  intro n hn
  have h:((ZF*XR:
    ArithmeticFunction ℤ)) n=(1:ArithmeticFunction ℤ) n:=by
   rw[X9]
  rw[WE,Wb]at h
  by_cases h1:n=1
  · rw[if_pos h1,h1]
    simp
  · rw[if_neg h1]
    rw[if_neg h1]at h
    have:((∑ d∈n.divisors,ZF d:ℤ):ℂ)=0:=by
     rw[h]
     norm_num
    push_cast at this
    exact this
 have adw:∀ r :ℕ,(ZQ r q).divisors=q.divisors.filter (fun d=>d∣r):=by
  intro r
  ext d
  simp only[Zi,ZB]
  constructor
  · rintro ⟨Ob, -⟩
    rw[SY]at Ob
    exact ⟨⟨Ob.2,Kk⟩,Ob.1⟩
  · rintro ⟨⟨Q6, -⟩,hdr⟩
    exact ⟨TP hdr Q6,fun hc=>Kk (WC.mp hc).2⟩
 have RH : ∑ r∈(ZC q).filter (fun r=>ZQ r q=1),e ((a:ℝ)*r/q)
   = ∑ d∈q.divisors,(ZF d:ℂ)
    *∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q):=by
  rw[Zp]
  have hpt : ∀ r∈ZC q,
    (if ZQ r q=1 then e ((a:ℝ)*r/q) else 0)
    = ∑ d∈q.divisors,if d∣r then (ZF d:ℂ)
      *e ((a:ℝ)*r/q) else 0:=by
   intro r _
   have agC:ZQ r q≠0:= fun hc=>Kk (WC.mp hc).2
   calc (if ZQ r q=1 then e ((a:ℝ)*r/q) else 0)
     = (if ZQ r q=1 then (1:ℂ) else 0)*e ((a:ℝ)*r/q):=by
         by_cases h:ZQ r q=1
         · rw[if_pos h,if_pos h,one_mul]
         · rw[if_neg h,if_neg h,zero_mul]
    _ = (∑ d∈(ZQ r q).divisors,(ZF d:ℂ))
          *e ((a:ℝ)*r/q):=by rw[aiH _ agC]
    _ = ∑ d∈q.divisors.filter (fun d=>d∣r),
          (ZF d:ℂ)*e ((a:ℝ)*r/q):=by
         rw[adw r,Z1]
    _ = ∑ d∈q.divisors,if d∣r then (ZF d:ℂ)
          *e ((a:ℝ)*r/q) else 0:=by
         rw[Zp]
  rw[ZG rfl hpt,YB]
  apply ZG rfl
  intro d _
  rw[Zk,Zp]
 have LQ :∀ d∈q.divisors,
   (∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q))
   =if ((q/d:ℕ):ℤ)∣a then ((q/d:ℕ):ℂ) else 0:=by
  intro d hd
  rw[Zi]at hd
  obtain ⟨Q6, -⟩:=hd
  have hd0:0<d:=Za Q6 hq
  have hm0:q/d≠0:=(Xl (YS hq Q6) hd0).ne'
  have hqe:d*(q/d)=q:=Zb Q6
  have Ih:(∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q))
    =∑ s∈ZC (q/d),e ((a:ℝ)*s /(q/d:ℕ)):=by
   apply Tw (fun r=>r/d) (fun s=>d*s)
   · intro r hr
     simp only[ZB,ZI]at hr
     rw[ZI]
     exact UA Q6 hr.1
   · intro s hs
     rw[ZI]at hs
     simp only[ZB,ZI]
     refine ⟨?_,Um s rfl⟩
     have h1:d*s<d*(q/d):=mul_lt_mul_of_pos_left hs hd0
     rwa[hqe]at h1
   · intro r hr
     simp only[ZB]at hr
     exact Zb hr.2
   · intro s _
     exact Uq s hd0
   · intro r hr
     simp only[ZB,ZI]at hr
     congr 1
     have oZ:((q:ℝ))=(d:ℝ)*((q/d:ℕ):ℝ):=by
      exact_mod_cast hqe.symm
     have hrr :(r :ℝ)=(d:ℝ)*((r/d:ℕ):ℝ):=by
      exact_mod_cast (Zb hr.2).symm
     have anl:(d:ℝ)≠0:=Xg.mpr hd0.ne'
     have anm:((q/d:ℕ):ℝ)≠0:=Xg.mpr hm0
     rw[oZ,hrr]
     field_simp
  rw[Ih,DX a (q/d) hm0]
 rw[RH]
 have akZ:∑ d∈q.divisors,(ZF d:ℂ)
   *∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q)
   = ∑ d∈q.divisors,(ZF d:ℂ)
    *(if ((q/d:ℕ):ℤ)∣a then ((q/d:ℕ):ℂ) else 0):=
  ZG rfl (fun d hd=>by rw[LQ d hd])
 rw[akZ,Xw q]
 · rw[Nat.div_self hq]
   simp
 · intro d hd LO
   rw[Zi]at hd
   obtain ⟨Q6, -⟩:=hd
   have hd0:0<d:=Za Q6 hq
   rw[if_neg,mul_zero]
   intro Ob
   have hmq:(q/d:ℕ)∣q:=VQ Q6
   have aeM:(q/d)∣YK a q:=Int.dvd_gcd Ob (by exact_mod_cast hmq)
   rw[ha]at aeM
   have hm1:(q/d:ℕ)=1:=Nat.dvd_one.mp aeM
   apply LO
   have hqe:d*(q/d)=q:=Zb Q6
   rw[hm1,mul_one]at hqe
   omega
 · intro agD
   exact absurd (Nat.mem_divisors_self q Kk) agD
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma LV (a : ℤ) (q:ℕ) (hq:0<q):
  ∑ r ∈ (ZC q).filter (fun r=>ZQ r q=1),e ((a:ℝ)*r/q)
   = ∑ d∈q.divisors,(ZF d:ℂ)
    *(if ((q/d:ℕ):ℤ)∣a then ((q/d:ℕ):ℂ) else 0):=by
 classical
 have Kk:q≠0:=hq.ne'
 have aiH:∀ n:ℕ,n≠0→
   (∑ d∈n.divisors,(ZF d:ℂ))=if n=1 then 1 else 0:=by
  intro n hn
  have h:((ZF*XR:
    ArithmeticFunction ℤ)) n=(1:ArithmeticFunction ℤ) n:=by
   rw[X9]
  rw[WE,Wb]at h
  by_cases h1:n=1
  · rw[if_pos h1,h1]
    simp
  · rw[if_neg h1]
    rw[if_neg h1]at h
    have:((∑ d∈n.divisors,ZF d:ℤ):ℂ)=0:=by
     rw[h]
     norm_num
    push_cast at this
    exact this
 have adw:∀ r :ℕ,(ZQ r q).divisors=q.divisors.filter (fun d=>d∣r):=by
  intro r
  ext d
  simp only[Zi,ZB]
  constructor
  · rintro ⟨Ob, -⟩
    rw[SY]at Ob
    exact ⟨⟨Ob.2,Kk⟩,Ob.1⟩
  · rintro ⟨⟨Q6, -⟩,hdr⟩
    exact ⟨TP hdr Q6,fun hc=>Kk (WC.mp hc).2⟩
 have RH : ∑ r∈(ZC q).filter (fun r=>ZQ r q=1),e ((a:ℝ)*r/q)
   = ∑ d∈q.divisors,(ZF d:ℂ)
    *∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q):=by
  rw[Zp]
  have hpt : ∀ r∈ZC q,
    (if ZQ r q=1 then e ((a:ℝ)*r/q) else 0)
    = ∑ d∈q.divisors,if d∣r then (ZF d:ℂ)
      *e ((a:ℝ)*r/q) else 0:=by
   intro r _
   have agC:ZQ r q≠0:= fun hc=>Kk (WC.mp hc).2
   calc (if ZQ r q=1 then e ((a:ℝ)*r/q) else 0)
     = (if ZQ r q=1 then (1:ℂ) else 0)*e ((a:ℝ)*r/q):=by
         by_cases h:ZQ r q=1
         · rw[if_pos h,if_pos h,one_mul]
         · rw[if_neg h,if_neg h,zero_mul]
    _ = (∑ d∈(ZQ r q).divisors,(ZF d:ℂ))
          *e ((a:ℝ)*r/q):=by rw[aiH _ agC]
    _ = ∑ d∈q.divisors.filter (fun d=>d∣r),
          (ZF d:ℂ)*e ((a:ℝ)*r/q):=by
         rw[adw r,Z1]
    _ = ∑ d∈q.divisors,if d∣r then (ZF d:ℂ)
          *e ((a:ℝ)*r/q) else 0:=by
         rw[Zp]
  rw[ZG rfl hpt,YB]
  apply ZG rfl
  intro d _
  rw[Zk,Zp]
 have LQ :∀ d∈q.divisors,
   (∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q))
   =if ((q/d:ℕ):ℤ)∣a then ((q/d:ℕ):ℂ) else 0:=by
  intro d hd
  rw[Zi]at hd
  obtain ⟨Q6, -⟩:=hd
  have hd0:0<d:=Za Q6 hq
  have hm0:q/d≠0:=(Xl (YS hq Q6) hd0).ne'
  have hqe:d*(q/d)=q:=Zb Q6
  have Ih:(∑ r∈(ZC q).filter (fun r=>d∣r),e ((a:ℝ)*r/q))
    =∑ s∈ZC (q/d),e ((a:ℝ)*s /(q/d:ℕ)):=by
   apply Tw (fun r=>r/d) (fun s=>d*s)
   · intro r hr
     simp only[ZB,ZI]at hr
     rw[ZI]
     exact UA Q6 hr.1
   · intro s hs
     rw[ZI]at hs
     simp only[ZB,ZI]
     refine ⟨?_,Um s rfl⟩
     have h1:d*s<d*(q/d):=mul_lt_mul_of_pos_left hs hd0
     rwa[hqe]at h1
   · intro r hr
     simp only[ZB]at hr
     exact Zb hr.2
   · intro s _
     exact Uq s hd0
   · intro r hr
     simp only[ZB,ZI]at hr
     congr 1
     have oZ:((q:ℝ))=(d:ℝ)*((q/d:ℕ):ℝ):=by
      exact_mod_cast hqe.symm
     have hrr :(r :ℝ)=(d:ℝ)*((r/d:ℕ):ℝ):=by
      exact_mod_cast (Zb hr.2).symm
     have anl:(d:ℝ)≠0:=Xg.mpr hd0.ne'
     have anm:((q/d:ℕ):ℝ)≠0:=Xg.mpr hm0
     rw[oZ,hrr]
     field_simp
  rw[Ih,DX a (q/d) hm0]
 rw[RH]
 exact ZG rfl (fun d hd=>by rw[LQ d hd])
section VonMangoldtParseval
open ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aaA (N:ℕ):
  ∑ n∈ZS 0 N,Λ n^2≤(N:ℝ)*ZE N^2:=by
 calc ∑ n∈ZS 0 N,Λ n^2
   ≤ ∑ _n∈ZS 0 N,ZE N^2:=by
       apply ZP
       intro n hn
       simp only[Z9]at hn
       have h1:Λ n≤ZE n:=vonMangoldt_le_log
       have h2:ZE n≤ZE N:=by
        apply YP (by exact_mod_cast hn.1)
        exact_mod_cast hn.2
       have h3:Λ n≤ZE N:=le_trans h1 h2
       exact pow_le_pow_left₀ vonMangoldt_nonneg h3 2
  _ = (N:ℝ)*ZE N^2:=by
       rw[YQ,Nat.card_Ioc,Nat.sub_zero,XB]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aaq (n:ℕ):
  (((ZS 0 n).filter (fun m=> ¬ m.Prime∧Λ m≠0)).card:ℝ)
    ≤(YZ n:ℝ)*(Yo 2 n+1):=by
 set s:=(ZS 0 n).filter (fun m=> ¬ m.Prime∧Λ m≠0) with hs
 have u9 :s.card≤(Yo 2 n+1)*(ZS 0 (YZ n)).card:=by
  apply Finset.card_le_mul_card_image_of_maps_to (f:=Nat.minFac)
  · intro m hm
    rw[hs,ZB,Z9]at hm
    obtain ⟨⟨hm0,hmn⟩,hnp,hΛ⟩:=hm
    rw[Y6]at hΛ
    obtain ⟨p,k,hp,hk,rfl⟩:=hΛ
    have hp':=hp.nat_prime
    have hmf:(p^k).minFac=p:=Xp hp' hk.ne'
    rw[hmf,Z9]
    have hk2:2≤k:=by
     by_contra ano
     interval_cases k
     exact hnp (by simpa using hp')
    refine ⟨hp'.pos,?_⟩
    rw[Nat.le_sqrt]
    calc p*p=p^2:=by ring
     _≤p^k:=Xd hp'.pos hk2
     _≤n:=hmn
  · intro p _
    have ahN:(s.filter (fun m=>m.minFac=p)).card
      ≤(ZM 2 (Yo 2 n)).card:=by
     apply Vm (fun m=>Yo p m)
     · intro m hm
       simp only[YD,ZB]at hm
       obtain ⟨hms,hmf⟩:=hm
       rw[hs,ZB,Z9]at hms
       obtain ⟨⟨hm0,hmn⟩,hnp,hΛ⟩:=hms
       rw[Y6]at hΛ
       obtain ⟨q,k,hq,hk,rfl⟩:=hΛ
       have Kk:=hq.nat_prime
       have hqf:(q^k).minFac=q:=Xp Kk hk.ne'
       have hqp:q=p:=by rw[← hqf,hmf]
       subst hqp
       have hk2:2≤k:=by
        by_contra ano
        interval_cases k
        exact hnp (by simpa using Kk)
       simp only[YD,ZK,Nat.log_pow Kk.one_lt]
       refine ⟨hk2,?_⟩
       have h2k:2^k≤n:=le_trans (W5 Kk.two_le k) hmn
       exact Nat.le_log_of_pow_le (by norm_num) h2k
     · intro m1 hm1 m2 hm2 m9
       simp only[YD,ZB]at hm1 hm2
       obtain ⟨ak0,anp⟩:=hm1
       obtain ⟨ak1,anq⟩:=hm2
       rw[hs,ZB]at ak0 ak1
       obtain ⟨-, -,ak2⟩:=ak0
       obtain ⟨-, -,ak3⟩:=ak1
       rw[Y6]at ak2 ak3
       obtain ⟨q1,k1,hq1,hk1,rfl⟩:=ak2
       obtain ⟨q2,k2,hq2,hk2,rfl⟩:=ak3
       have ak4:=hq1.nat_prime
       have anr :=hq2.nat_prime
       have hf1:(q1^k1).minFac=q1:=Xp ak4 hk1.ne'
       have hf2:(q2^k2).minFac=q2:=Xp anr hk2.ne'
       have ant:q1=p:=by rw[← hf1,anp]
       have anu:q2=p:=by rw[← hf2,anq]
       subst ant
       subst anu
       simp only[Nat.log_pow ak4.one_lt]at m9
       rw[m9]
    calc (s.filter (fun m=>m.minFac=p)).card
      ≤(ZM 2 (Yo 2 n)).card:=ahN
     _≤Yo 2 n+1:=by rw[Nat.card_Icc]; omega
 have anv:(ZS 0 (YZ n)).card=YZ n:=by
  rw[Nat.card_Ioc,Nat.sub_zero]
 rw[anv]at u9
 calc (s.card:ℝ)≤((Yo 2 n+1)*YZ n:ℕ):=by exact_mod_cast u9
  _=(YZ n:ℝ)*(Yo 2 n+1):=by push_cast; ring
end VonMangoldtParseval
section ArcDecomposition
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aag (P Q:ℕ):MeasurableSet (qP P Q):=by
 apply MeasurableSet.biUnion (Set.to_countable _)
 intro q _
 apply Vv
 intro a
 exact measurableSet_closedBall
open ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Q7 (N:ℕ):
  ∑ n∈ZC N,Λ n^2≤(N:ℝ)*ZE N^2:=by
 calc ∑ n ∈ZC N,Λ n^2
   ≤ ∑ n∈ZC (N+1),Λ n^2:=by
       apply Xc
       · intro x hx; simp only[ZI]at hx⊢; omega
       · intro n _ _; exact Yb _
  _ = ∑ n∈ZS 0 N,Λ n^2:=by
       rw [show ZC (N+1)=insert 0 (ZS 0 N) from by
        ext k; simp only[ZI,XS,Z9]; omega,
        VF (by simp)]
       simp[SH]
  _≤(N:ℝ)*ZE N^2:=aaA N
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma RY (P Q:ℕ) (hP:0<P):
  qP P Q ∩ZR (0:ℝ) 1
   ⊆ ⋃ pq∈nJ P,
    ZO (((pq.2:ℤ):ℝ)/(pq.1:ℕ)) (1/(pq.1*(Q+1))):=by
 rintro x ⟨hx,ak5⟩
 rw[qP,V6]at hx
 obtain ⟨q,⟨hq1,hqP⟩,hxq⟩:=hx
 rw[Zr]at hxq
 obtain ⟨a,ha⟩:=hxq
 rw[Zm,Z8]at ha
 have hqR:(1:ℝ)≤(q:ℝ):=by exact_mod_cast hq1
 have hQR:(0:ℝ)≤(Q:ℝ):=Yc Q
 have aoT:1/((q:ℝ)*(Q+1))≤1:=by
  rw[UR (by nlinarith)]
  nlinarith
 have hx0:(0:ℝ)<x:=ak5.1
 have hx1:x≤1:=ak5.2
 have aiE:=abs_le.mp ha
 have aaj:(0:ℝ)< (q:ℝ):=by linarith
 have agE: -(q:ℝ)≤(a:ℝ):=by
  have h1: -1≤(a:ℝ)/q:=by
   have:(a:ℝ)/q≥x - 1/((q:ℝ)*(Q+1)):=by linarith[aiE.2]
   linarith
  have:=mul_le_mul_of_nonneg_right h1 aaj.le
  rw[div_mul_cancel₀ _ aaj.ne']at this
  linarith
 have aeH:(a:ℝ)≤2*q:=by
  have h1:(a:ℝ)/q≤2:=by
   have:(a:ℝ)/q≤x+1/((q:ℝ)*(Q+1)):=by linarith[aiE.1]
   linarith
  have:=mul_le_mul_of_nonneg_right h1 aaj.le
  rw[div_mul_cancel₀ _ aaj.ne']at this
  linarith
 set g:ℕ:=YK a q with hg
 have hg0:0<g:=by
  rw[hg]
  apply Int.gcd_pos_of_ne_zero_right
  exact_mod_cast hq1.trans_lt' Nat.zero_lt_one |>.ne'
 set a':ℤ:=a/g with ha'
 set q':ℕ:=q/g with Kk
 have ajN:(g:ℤ)∣a:=by
  rw[hg]
  exact SO a (q:ℤ)
 have agh:g∣q:=by
  have h:=SI a (q:ℤ)
  rw[← hg]at h
  exact_mod_cast h
 have ahO:0<q':=Xl (YS (by omega) agh) hg0
 have acD:q'≤q:=XT q g
 have ach:a=g*a':=(Int.mul_ediv_cancel' ajN).symm
 have abm:q=g*q':=(Zb agh).symm
 have amd:YK a' q'=1:=by
  rw[ha',Kk]
  have h:=Int.gcd_div_gcd_div_gcd (i:=a) (j:=(q:ℤ)) (by
   rw[← hg]
   exact_mod_cast hg0)
  rw[← hg]at h
  convert h using 2
  push_cast
  rfl
 have dK:((a:ℝ))/q=((a':ℝ))/q':=by
  rw[ach,abm]
  push_cast
  rw[mul_comm ((g:ℝ)) ((a':ℝ)),mul_comm ((g:ℝ)) ((q':ℝ))]
  rw[mul_div_mul_right _ _ (by exact_mod_cast hg0.ne':((g:ℝ))≠0)]
 have ak6:1/((q:ℝ)*(Q+1))≤1/((q':ℝ)*(Q+1)):=by
  apply YO
  · have:(0:ℝ)< (q':ℝ):=by exact_mod_cast ahO
    nlinarith
  · have h1:((q':ℕ):ℝ)≤((q:ℕ):ℝ):=by exact_mod_cast acD
    nlinarith
 have aoo:(0:ℝ)< (g:ℝ):=by exact_mod_cast hg0
 have ak7: -(q':ℤ)≤a':=by
  have hR: -((q':ℕ):ℝ)≤((a':ℤ):ℝ):=by
   have h1: -((q:ℝ))≤(((g:ℤ)*a':ℤ):ℝ):=by
    rw[← ach]
    exact agE
   push_cast at h1
   have h2:(q:ℝ)=(g:ℝ)*((q':ℕ):ℝ):=by exact_mod_cast abm
   nlinarith
  exact_mod_cast hR
 have ajO:a'≤2*q':=by
  have hR:((a':ℤ):ℝ)≤2*((q':ℕ):ℝ):=by
   have h1:(((g:ℤ)*a':ℤ):ℝ)≤2*(q:ℝ):=by
    rw[← ach]
    exact aeH
   push_cast at h1
   have h2:(q:ℝ)=(g:ℝ)*((q':ℕ):ℝ):=by exact_mod_cast abm
   nlinarith
  exact_mod_cast hR
 rw[V6]
 refine ⟨(q',a'),?_,?_⟩
 · rw [nJ, ZB,ZH,ZK,ZK]
   refine ⟨⟨⟨ahO,le_trans acD hqP⟩,?_,?_⟩,amd⟩
   · calc -(P:ℤ)≤ -(q':ℤ):=by
           have:(q':ℤ)≤P:=by exact_mod_cast le_trans acD hqP
           omega
      _≤a':=ak7
   · calc a'≤2*q':=ajO
      _ ≤ 2*P:=by
           have:(q':ℤ)≤P:=by exact_mod_cast le_trans acD hqP
           omega
 · rw [Zm,Z8]
   calc |x - ((a':ℤ):ℝ)/(q':ℕ)| = |x - (a:ℝ)/q| :=by rw[dK]
    _≤1/((q:ℝ)*(Q+1)):=ha
    _≤1/((q':ℝ)*(Q+1)):=ak6
end ArcDecomposition
end MinorArc
open MinorArc
open scoped ArithmeticFunction
section CrossFileInputs
end CrossFileInputs
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
abbrev _root_.vX:Prop:=
 ∀ (B :ℝ) (hB:1≤B),∃ c C:ℝ,0<c∧0<C∧∃ N₀:ℕ,∀ N:ℕ,N₀≤N→
  ∀ q:ℕ,0<q→(q:ℝ)≤ZE N^(B:ℝ)→
  ∀ r :ℕ,r<q→ZQ r q=1→
  ∀ t:ℕ,t≤N→
  ‖(∑ n∈(ZC t).filter (fun n=>n % q=r),((Λ n:ℝ):ℂ))
   - (t:ℂ)*(1/(q.totient:ℂ))‖
   ≤C*N*ZV (-c*ZE N^((1:ℝ)/10))
section CrossFileInputsD
end CrossFileInputsD
section CrossFileInputsE
end CrossFileInputsE
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Oc (P Q:ℕ):
  (⋃ pq∈nJ P,
     ZO ((pq.2:ℝ)/(pq.1:ℕ)) (1/(pq.1*(Q+1))))
    ⊆qP P Q:=by
 intro x hx
 simp only[Zr]at hx
 obtain ⟨pq,hpq,ame⟩:=hx
 simp only[nJ,ZB,ZH,ZK]at hpq
 obtain ⟨⟨⟨hq1,hqP⟩,_⟩,_⟩:=hpq
 rw[qP]
 refine V6.mpr ⟨pq.1,⟨hq1,hqP⟩,?_⟩
 exact Zr.mpr ⟨pq.2,ame⟩
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Ro (P Q:ℕ) (hP:0<P):
  qP P Q ∩ZR (0:ℝ) 1
   = (⋃ pq∈nJ P,
     ZO ((pq.2:ℝ)/(pq.1:ℕ)) (1/(pq.1*(Q+1))))
    ∩ZR (0:ℝ) 1:=by
 apply Wd
 · intro x hx
   exact ⟨RY P Q hP hx,hx.2⟩
 · intro x hx
   exact ⟨Oc P Q hx.1,hx.2⟩
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aaB (c:ℝ) (hc:0<c) (k:ℕ) (δ:ℝ) (hδ:0<δ):
  ∃ N₀:ℕ,∀ N:ℕ,N₀≤N→
   (ZE N)^k*ZV (-c*(ZE N)^((1:ℝ)/10))≤δ:=by
 set s:ℝ:= c /(20*k+20) with acE
 have hs:0<s:=by rw[acE]; positivity
 have hs2:0<s^2:=by positivity
 have akX:c≠0:=ne_of_gt hc
 have amf:(10*(k:ℝ))*s≤ c /2:=by
  have anw:(0:ℝ)<20*(k:ℝ)+20:=by positivity
  have key:(10*(k:ℝ))*s=(10*(k:ℝ)*c)/(20*(k:ℝ)+20):=by rw[acE]; ring
  rw[key,Y4 anw]
  have hk0:(0:ℝ)≤(k:ℝ):=by positivity
  nlinarith[hc,hk0,mul_nonneg hk0 hc.le]
 set D:ℝ:=4/s^2+(2/c)* |ZE δ| +1 with aaP
 have hD4:4/s^2≤D:=by
  rw[aaP]; linarith[mul_nonneg (show (0:ℝ)≤2/c by positivity) (abs_nonneg (ZE δ))]
 have amg:(2/c)* |ZE δ| ≤D:=by
  rw[aaP]; linarith[show (0:ℝ)≤4/s^2 by positivity]
 have hD0:0<D:=by rw[aaP]; positivity
 refine ⟨Nat.ceil (ZV (D^10))+1,fun N hN=>?_⟩
 have acF:ZV (D^10)≤(N:ℝ):=by
  have h1:(⌈ZV (D^10)⌉₊ :ℝ)≤(N:ℝ):=by
   have: ⌈ZV (D^10)⌉₊ ≤N:=by omega
   exact_mod_cast this
  linarith[Nat.le_ceil (ZV (D^10))]
 have agF:(1:ℝ)≤ZV (D^10):=by
  rw[← UN]; exact Wh.mpr (by positivity)
 have hN1:(1:ℝ)≤(N:ℝ):=le_trans agF acF
 have ak8:(0:ℝ)≤ZE N:=XP hN1
 have abn:D^10≤ZE N:=by
  calc D^10=ZE (ZV (D^10)):=(Real.log_exp _).symm
   _≤ZE N:=YP (Xf _) acF
 have aiI:(0:ℝ)<ZE N:=lt_of_lt_of_le (by positivity) abn
 set L:ℝ:=ZE N^((1:ℝ)/10) with agG
 have hL0:0<L:=by rw[agG]; exact Real.rpow_pos_of_pos aiI _
 have amh:L^(10*k)=(ZE N)^k:=by
  rw[agG, ← Yv (ZE N^((1:ℝ)/10)) (10*k),
   ← W6 ak8, ← Yv (ZE N) k]
  congr 1; push_cast; ring
 have hLD:D ≤L:=by
  rw[agG]
  have anx:D =(D^10:ℝ)^((1:ℝ)/10):=by
   rw[← Yv D 10, ← W6 hD0.le]; norm_num
  rw[anx]
  exact T8 (by positivity) abn (by norm_num)
 have agH:L≤ZV (s*L):=by
  have hq:=TQ (s*L/2)
  have hsq:ZV (s*L)=ZV (s*L/2)*ZV (s*L/2):=by
   rw[← VT]; congr 1; ring
  have adx:(0:ℝ)≤ s*L/2+1:=by positivity
  have agI:(s*L/2+1)^2≤ZV (s*L):=by
   rw[hsq]; nlinarith[mul_le_mul hq hq adx (Xf (s*L/2)).le]
  have hge:4/s^2≤L:=le_trans hD4 hLD
  have anz:(4:ℝ)≤L*s^2:=(Y4 hs2).mp hge
  have anA:L≤ s^2*L^2/4:=by nlinarith[anz,hL0]
  nlinarith[agI,anA,mul_nonneg hs.le hL0.le]
 have hLk:L^(10*k)≤ZV ((10*(k:ℝ))*s*L):=by
  calc L ^(10*k)≤(ZV (s*L))^(10*k):=pow_le_pow_left₀ hL0.le agH (10*k)
   _ = ZV ((10*(k:ℝ))*(s*L)):=by
        rw[← SJ]; congr 1; push_cast; ring
   _=ZV ((10*(k:ℝ))*s*L):=by congr 1; ring
 have aiJ:ZV ((10*(k:ℝ))*s*L)*ZV (-c*L)≤ZV (-(c/2)*L):=by
  rw[← VT]
  apply Wh.mpr
  nlinarith[amf,hL0.le]
 have anB:ZV (-(c/2)*L)≤δ:=by
  rw[← Real.le_log_iff_exp_le hδ]
  have h1: -(c/2)*L≤ -(c/2)*D:=by
   nlinarith[mul_nonneg (show (0:ℝ)≤ c/2 by positivity) (show (0:ℝ)≤L - D by linarith[hLD])]
  have PS: |ZE δ| ≤(c/2)*D:=by
   calc |ZE δ| =(c/2)*((2/c)* |ZE δ|):=by field_simp
    _≤(c/2)*D:=mul_le_mul_of_nonneg_left amg (by positivity)
  have h2: -(c/2)*D ≤ZE δ:=by
   have aeN: -|ZE δ| ≤ZE δ:=neg_abs_le _
   linarith[PS,aeN]
  linarith
 calc (ZE N)^k*ZV (-c*L)
   =L^(10*k)*ZV (-c*L):=by rw[amh]
  _ ≤ ZV ((10*(k:ℝ))*s*L)*ZV (-c*L):=
       mul_le_mul_of_nonneg_right hLk (Xf _).le
  _≤ZV (-(c/2)*L):=aiJ
  _≤δ:=anB
section CrossFileInputsMinor
end CrossFileInputsMinor
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma acG (k:ℕ) (K:ℝ) (hK:0<K):
  ∃ N₀:ℕ,∀ N:ℕ,N₀≤N→K*(ZE N)^k≤(N:ℝ):=by
 set s:ℝ:=1/(2*k+2) with acE
 have hs:0<s:=by rw[acE]; positivity
 have hs2:0<s^2:=by positivity
 have hks:(k:ℝ)*s≤1/2:=by
  rw[acE]
  rw[show (k:ℝ)*(1/(2*k+2))=(k:ℝ)/(2*k+2) from by ring,
   div_le_div_iff₀ (by positivity) (by norm_num)]
  have hk0:(0:ℝ)≤(k:ℝ):=by positivity
  nlinarith[hk0]
 set D:ℝ:=4/s^2+2* |ZE K| +1 with aaP
 have hD4:4/s^2≤D:=by
  rw[aaP]; linarith[abs_nonneg (ZE K)]
 have hDK:2* |ZE K| ≤D:=by
  rw[aaP]; linarith[show (0:ℝ)≤4/s^2 by positivity]
 have hD0:0<D:=by rw[aaP]; positivity
 refine ⟨Nat.ceil (ZV D)+1,fun N hN=>?_⟩
 have acF:ZV D ≤(N:ℝ):=by
  have h1:(⌈ZV D⌉₊ :ℝ)≤(N:ℝ):=by
   have: ⌈ZV D⌉₊ ≤N:=by omega
   exact_mod_cast this
  linarith[Nat.le_ceil (ZV D)]
 have agF:(1:ℝ)≤ZV D:=by
  rw[← UN]; exact Wh.mpr (by positivity)
 have hN1:(1:ℝ)≤(N:ℝ):=le_trans agF acF
 have abn:D ≤ZE N:=by
  calc D =ZE (ZV D):=(Real.log_exp _).symm
   _≤ZE N:=YP (Xf _) acF
 set u:ℝ:=ZE N with aoH
 have hu0:0<u:=lt_of_lt_of_le hD0 abn
 have huD:D ≤u:=abn
 have anC:(N:ℝ)=ZV u:=(Real.exp_log (by linarith)).symm
 have agH:u≤ZV (s*u):=by
  have hq:=TQ (s*u/2)
  have hsq:ZV (s*u)=ZV (s*u/2)*ZV (s*u/2):=by
   rw[← VT]; congr 1; ring
  have adx:(0:ℝ)≤ s*u/2+1:=by positivity
  have agI:(s*u/2+1)^2≤ZV (s*u):=by
   rw[hsq]; nlinarith[mul_le_mul hq hq adx (Xf (s*u/2)).le]
  have hge:4/s^2≤u:=le_trans hD4 huD
  have anD:(4:ℝ)≤u*s^2:=(Y4 hs2).mp hge
  have anE:u≤ s^2*u^2/4:=by nlinarith[anD,hu0]
  nlinarith[agI,anE,mul_nonneg hs.le hu0.le]
 have huk:u^k≤ZV (u/2):=by
  calc u ^k≤(ZV (s*u))^k:=pow_le_pow_left₀ hu0.le agH k
   _=ZV ((k:ℝ)*(s*u)):=by rw[← SJ]
   _ ≤ ZV (u/2):=by
        apply Wh.mpr; nlinarith[hks,hu0.le]
 have ami:K≤ZV (u/2):=by
  rw[← Real.log_le_iff_le_exp hK]
  have aeN:ZE K≤ |ZE K| :=le_abs_self _
  linarith[hDK,huD,aeN]
 calc K *u^k≤ZV (u/2)*ZV (u/2):=
       mul_le_mul ami huk (by positivity) (Xf _).le
  _=ZV u:=by rw[← VT]; congr 1; ring
  _=(N:ℝ):=anC.symm
open scoped ArithmeticFunction
open Finset
section CrossFileInputs
end CrossFileInputs
namespace MajorArcMainTerm
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def O3 (q n:ℕ):ℂ:=
 ∑ r∈(ZC q).filter (fun r=>ZQ r q=1),e ((n:ℝ)*r/q)
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def KX (q n:ℕ):ℤ:=
 ∑ d∈q.divisors,ZF d*(if q/d∣n then ((q/d:ℕ):ℤ) else 0)
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Ov (q n:ℕ) (hq:0<q):O3 q n=(KX q n:ℂ):=by
 have h:=LV (n:ℤ) q hq
 rw[O3]
 have anF:(∑ r∈(ZC q).filter (fun r=>ZQ r q=1),e ((n:ℝ)*r/q))
   =∑ r∈(ZC q).filter (fun r=>ZQ r q=1),e (((n:ℤ):ℝ)*r/q):=by
  apply ZG rfl; intro r _; rw[Zw]
 rw[anF,h,KX,Int.cast_sum]
 refine ZG rfl (fun d _=>?_)
 rw[Xh,Int.cast_ite,Zw,X0]
 congr 1
 exact if_congr Xm rfl rfl
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def acH (n:ℕ):ArithmeticFunction ℤ:=
 ⟨fun m=>if m∣n then (m:ℤ) else 0,by simp⟩
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma RZ (n m:ℕ):acH n m=if m∣n then (m:ℤ) else 0:=rfl
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma R4 (q n:ℕ):KX q n=(ZF*acH n) q:=by
 rw[SK,Nat.sum_divisorsAntidiagonal
  (f:= fun d e=> (ZF d)*acH n e)]
 rw[KX]
 apply ZG rfl
 intro d _
 rw[RZ]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aec (n:ℕ):(acH n).IsMultiplicative:=by
 refine ⟨by rw[RZ]; simp,?_⟩
 intro a b hab
 simp only[RZ]
 by_cases ha:a∣n<;>by_cases hb:b∣n
 · rw[if_pos ha,if_pos hb,if_pos (ZD.mul_dvd_of_dvd_of_dvd hab ha hb)]; push_cast; ring
 · rw[if_pos ha,if_neg hb,if_neg (fun h=>hb (dvd_trans (Dvd.intro_left a rfl) h))]; ring
 · rw[if_neg ha,if_pos hb,if_neg (fun h=>ha (dvd_trans (Um b rfl) h))]; ring
 · rw[if_neg ha,if_neg hb,if_neg (fun h=>ha (dvd_trans (Um b rfl) h))]; ring
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aiK (n q1 q2:ℕ) (h:ZD q1 q2):
  KX (q1*q2) n=KX q1 n*KX q2 n:=by
 rw[R4,R4,R4]
 exact (Y5.mul (aec n)).2 h
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aeO (p n:ℕ) (hp:p.Prime):
  O3 p n=if p∣n then (p - 1:ℂ) else -1:=by
 by_cases hd:p∣n
 · rw [if_pos hd]
   have hp0:(p:ℝ)≠0:=Xg.mpr hp.pos.ne'
   obtain ⟨k,hk⟩:=hd
   have aaN :O3 p n
     =∑ _r∈(ZC p).filter (fun r=>ZQ r p=1),(1:ℂ):=by
    rw[O3]
    apply ZG rfl
    intro r _
    have hpr :((n:ℝ)*(r :ℝ)/(p:ℝ))=((k*r :ℕ):ℝ):=by
     rw[hk]; push_cast; field_simp
    rw[hpr]
    simp only[e]
    rw[show (2*ZW*X8*(((k*r :ℕ):ℝ):ℂ))
          =((k*r :ℤ):ℂ)*(2*(ZW:ℂ)*X8) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
   rw[aaN,YQ,XB,mul_one]
   have u9:((ZC p).filter (fun r=>ZQ r p=1)).card=p - 1:=by
    rw[← Xq hp,UB]
    apply Vq (fun r _=>r)
    · intro r hr
      rw[ZB]at hr⊢
      exact ⟨hr.1,by rw[ZD,WG]; exact hr.2⟩
    · intro r _ r' _ h; exact h
    · intro r hr
      rw[ZB]at hr
      exact ⟨r,by rw[ZB]; exact ⟨hr.1,by rw[WG]; exact hr.2⟩,rfl⟩
   rw[u9]
   have hp1:1≤p:=hp.one_lt.le
   push_cast[Y0 hp1]
   ring
 · rw [if_neg hd]
   have aeP:YK (n:ℤ) p=1:=by
    have hc:ZD n p:=(hp.coprime_iff_not_dvd.mpr hd).symm
    rw[WZ]; exact hc
   have hr :=PO (n:ℤ) p hp.pos aeP
   have ady :O3 p n
     = ∑ r∈(ZC p).filter (fun r=>ZQ r p=1),
      e ((((n:ℤ):ℝ))*r/p):=by
    rw[O3]
    apply ZG rfl
    intro r _
    rw[Zw]
   rw[ady,hr]
   norm_num[XE hp]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma agJ (p n:ℕ) (hp:p.Prime):
  KX p n=if p∣n then ((p:ℤ) - 1) else -1:=by
 have h1:(KX p n:ℂ)=if p∣n then ((p:ℂ) - 1) else -1:=by
  rw[← Ov p n hp.pos,aeO p n hp]
 have h2:((if p∣n then ((p:ℤ) - 1) else -1:ℤ):ℂ)
   =if p∣n then ((p:ℂ) - 1) else -1:=by
  split<;>push_cast<;>ring
 exact_mod_cast h1.trans h2.symm
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
def aeQ (n:ℕ):ArithmeticFunction ℝ:=
 ⟨fun q=> (ZF q:ℝ)^2*(KX q n:ℝ)/(ZT q:ℝ)^2,
  by simp⟩
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma abo (n q:ℕ):
 aeQ n q=(ZF q:ℝ)^2*(KX q n:ℝ)
  /(ZT q:ℝ)^2:=rfl
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma ab0 (p:ℕ) (hp:3≤p):
  (p:ℝ)^((6:ℝ)/5)≤((p:ℝ) - 1)^2:=by
 have hpR:(3:ℝ)≤(p:ℝ):=by exact_mod_cast hp
 have aiL:(p:ℝ)^6≤((p:ℝ) - 1)^10:=by
  obtain ⟨k,rfl⟩:∃ k,p=k+3:=⟨p - 3,by omega⟩
  push_cast
  have hpm:((k:ℝ)+3 - 1)=(k:ℝ)+2:=by ring
  have h5:((k:ℝ)+3)^3≤((k:ℝ)+2)^5:=by
   nlinarith[pow_nonneg (show (0:ℝ)≤(k:ℝ) by positivity) 5,
    pow_nonneg (show (0:ℝ)≤(k:ℝ) by positivity) 4,
    pow_nonneg (show (0:ℝ)≤(k:ℝ) by positivity) 3,Yb (k:ℝ)]
  calc ((k:ℝ)+3)^6=(((k:ℝ)+3)^3)^2:=by ring
   _≤(((k:ℝ)+2)^5)^2:=by apply pow_le_pow_left₀ (by positivity) h5
   _=((k:ℝ)+2)^10:=by ring
   _=((k:ℝ)+3 - 1)^10:=by rw[hpm]
 have h15:=T8 (by positivity:(0:ℝ)≤(p:ℝ)^6) aiL
  (by norm_num:(0:ℝ)≤(1:ℝ)/5)
 rw [← Yv (p:ℝ) 6, ← Yv ((p:ℝ) - 1) 10,
  ← W6 (by positivity:(0:ℝ)≤(p:ℝ)),
  ← W6 (by linarith:(0:ℝ)≤(p:ℝ) - 1)]at h15
 norm_num at h15
 exact h15
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma Q8 (q :ℕ) (hq:Squarefree q) (vh:Odd q):
  (q:ℝ)^((6:ℝ)/5)≤(ZT q:ℝ)^2:=by
 induction q using Nat.strong_induction_on with
 | _ q IH =>
   rcases eq_or_ne q 1 with rfl | hq1
   · norm_num
   · have hq0:q≠0:=hq.ne_zero
     have hq2:2≤q:=by omega
     have hpp:(q.minFac).Prime:=Nat.minFac_prime hq1
     have ajB:q.minFac∣q:=Nat.minFac_dvd q
     set p:=q.minFac with hp
     set m:=q/p with hm
     have hpm:p*m=q:=Zb ajB
     have ajC:0< m:=by
      rcases WM m with h | h
      · rw[h,mul_zero]at hpm; omega
      · exact h
     have hp3:3≤p:=by
      have hp2:p≠2:=by
       intro h2
       have h2q:(2:ℕ)∣q:=h2▸ajB
       exact (Wz.mpr vh) (even_iff_two_dvd.mpr h2q)
      have:=hpp.two_le; omega
     have amj:m∣q:=⟨p,by rw[← hpm]; ring⟩
     have aeP:ZD p m:=by
      rw[hpp.coprime_iff_not_dvd]
      intro Ob
      have anG:p*p∣q:=by rw[← hpm]; exact mul_dvd_mul_left p Ob
      exact hpp.ne_one (Nat.isUnit_iff.mp (hq p anG))
     have aiM:Squarefree m:=XG amj hq
     have aeI:Odd m:=by
      rcases V7 m with he | ho
      · exfalso
        have hqe:Even q:=by rw[← hpm]; exact he.mul_left p
        exact (Wz.mpr vh) hqe
      · exact ho
     have anH:m<q:=by
      rw[← hpm]; exact (Nat.lt_mul_iff_one_lt_left ajC).mpr hpp.one_lt
     have hIH:=IH m anH aiM aeI
     rw[← hpm,WA aeP,Xq hpp]
     have hp1:1≤p:=hpp.one_le
     push_cast[Y0 hp1]
     rw[Real.mul_rpow (by positivity) (by positivity)]
     calc (p:ℝ)^((6:ℝ)/5)*(m:ℝ)^((6:ℝ)/5)
       ≤ ((p:ℝ) - 1)^2*(ZT m:ℝ)^2:=
           mul_le_mul (ab0 p hp3) hIH (by positivity) (by positivity)
      _=(((p:ℝ) - 1)*(ZT m:ℝ))^2:=by ring
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma aaC (q:ℕ) (hq:Squarefree q):
  (q:ℝ)^((6:ℝ)/5)≤4*(ZT q:ℝ)^2:=by
 rcases V7 q with he | ho
 · obtain ⟨m,hm⟩:=he
   have hm2:q=2*m:=by omega
   have ajC:0< m:=by
    rcases WM m with h | h
    · rw[h,mul_zero]at hm2; exact absurd hm2 hq.ne_zero
    · exact h
   have aeI:Odd m:=by
    rcases V7 m with hme | hmo
    · exfalso
      obtain ⟨k,hk⟩:=hme
      have:(2*2)∣q:=⟨k,by omega⟩
      exact (by decide:¬ IsUnit 2) (hq 2 this)
    · exact hmo
   have aiM:Squarefree m:=hq.squarefree_of_dvd ⟨2,by rw[hm2]; ring⟩
   have aeP:ZD 2 m:=by
    rw[Z7.coprime_iff_not_dvd YG]
    intro h
    exact (Wz.mpr aeI) (even_iff_two_dvd.mpr h)
   have hIH:=Q8 m aiM aeI
   rw[hm2,WA aeP,Xq YG]
   push_cast
   rw[Real.mul_rpow (by positivity) (by positivity)]
   have h2r :(2:ℝ)^((6:ℝ)/5)≤4:=by
    calc (2:ℝ)^((6:ℝ)/5)≤(2:ℝ)^(2:ℝ):=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
     _=4:=by norm_num
   have RH:(2:ℝ)^((6:ℝ)/5)*(m:ℝ)^((6:ℝ)/5)
     ≤4*(ZT m:ℝ)^2:=
    mul_le_mul h2r hIH (by positivity) (by norm_num)
   nlinarith[RH]
 · have h:=Q8 q hq ho
   nlinarith[h,Yb (ZT q:ℝ)]
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma afI (q n :ℕ) (hn:1≤n):
  |KX q n| ≤∑ d∈n.divisors,(d:ℤ):=by
 rw[KX]
 calc |∑ d ∈ q.divisors,ZF d
       *(if q/d∣n then ((q/d:ℕ):ℤ) else 0)|
   ≤ ∑ d∈q.divisors, |ZF d
       *(if q/d∣n then ((q/d:ℕ):ℤ) else 0)| :=YU _ _
  _ ≤ ∑ d ∈ q.divisors,(if q/d∣n then ((q/d:ℕ):ℤ) else 0):=by
       apply ZP
       intro d _
       rw[abs_mul]
       have hμ: |(ZF d:ℤ)| ≤1:=WH
       have hnn:(0:ℤ)≤(if q/d∣n then ((q/d:ℕ):ℤ) else 0):=by
        split<;>positivity
       calc |(ZF d:ℤ)| * |if q/d∣n then ((q/d:ℕ):ℤ) else 0|
         ≤ 1* |if q/d∣n then ((q/d:ℕ):ℤ) else 0| :=
             mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
        _=(if q/d∣n then ((q/d:ℕ):ℤ) else 0):=by rw[one_mul,abs_of_nonneg hnn]
  _ = ∑ d∈q.divisors,(if d∣n then ((d:ℕ):ℤ) else 0):=
       Nat.sum_div_divisors q (fun e=>if e∣n then ((e:ℕ):ℤ) else 0)
  _=∑ d∈q.divisors.filter (fun d=>d∣n),(d:ℤ):=(Zp _ _).symm
  _ ≤ ∑ d∈n.divisors,(d:ℤ):=by
       apply Xc
       · intro d hd
         rw[ZB]at hd
         rw[Zi]
         exact ⟨hd.2,by omega⟩
       · intro d _ _; positivity
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma acI (n:ℕ) (hn:1≤n):Summable (fun q=> ‖aeQ n q‖):=by
 have hσ:(0:ℝ)≤(∑ d∈n.divisors,(d:ℝ)):=by positivity
 apply V5 (fun q=>norm_nonneg _)
  (f:= fun q:ℕ=>4*(∑ d∈n.divisors,(d:ℝ))*(1/(q:ℝ)^((6:ℝ)/5)))
 · intro q
   rw[abo,norm_div,YN]
   have amk: ‖(ZF q:ℝ)^2‖ =(ZF q:ℝ)^2:=by
    rw[Yq,abs_of_nonneg (by positivity)]
   have aml: ‖(ZT q:ℝ)^2‖ =(ZT q:ℝ)^2:=by
    rw[Yq,abs_of_nonneg (by positivity)]
   rw[amk,aml]
   have hcR: ‖(KX q n:ℝ)‖ ≤(∑ d∈n.divisors,(d:ℝ)):=by
    have m9: ‖(KX q n:ℝ)‖ =((|KX q n| :ℤ):ℝ):=by
     rw[Yq,Int.cast_abs]
    rw[m9]
    calc ((|KX q n| :ℤ):ℝ)≤((∑ d∈n.divisors,(d:ℤ):ℤ):ℝ):=by
          exact_mod_cast afI q n hn
     _=∑ d∈n.divisors,(d:ℝ):=by push_cast; rfl
   have ajD:(0:ℝ)≤ ‖(KX q n:ℝ)‖ :=norm_nonneg _
   by_cases hsf:Squarefree q
   · have anI:(ZF q:ℝ)^2≤1:=by
      have h': |(ZF q:ℝ)| ≤1:=by
         exact_mod_cast WH (n:=q)
      nlinarith[sq_abs (ZF q:ℝ),
         abs_nonneg (ZF q:ℝ),h']
     have ak9:(0:ℝ)< (ZT q:ℝ)^2:=by
      have:0<ZT q:=Y9.mpr hsf.ne_zero.bot_lt
      positivity
     have aaj:(0:ℝ)< (q:ℝ)^((6:ℝ)/5):=by
      have hq0:0<q:=hsf.ne_zero.bot_lt
      have:(0:ℝ)< (q:ℝ):=by exact_mod_cast hq0
      positivity
     rw[mul_one_div,div_le_div_iff₀ ak9 aaj]
     nlinarith[anI,hcR,ajD,hσ,aaC q hsf,
      mul_le_mul hcR (aaC q hsf) aaj.le hσ,
      mul_nonneg ajD aaj.le]
   · rw[Xj hsf]
     simp
     positivity
 · apply Summable.mul_left
   exact (Real.summable_one_div_nat_rpow).mpr (by norm_num)
end MajorArcMainTerm
open MajorArcMainTerm
open Finset
section B1
open MeasureTheory
end B1
section B2
open MeasureTheory
end B2
section B3
end B3
section B4
open MeasureTheory
end B4
open MeasureTheory
section Inputs
end Inputs
open Finset
section Inputs
end Inputs
section TruncationMinkowski
end TruncationMinkowski
section EpsSmall
open Filter Topology
end EpsSmall
section TruncFinal
open Filter Topology
end TruncFinal
section SingSeriesBridge
end SingSeriesBridge
section HabB
open MeasureTheory Finset
end HabB
open Finset
namespace GoldbachReduction
variable (Bad:ℕ→Prop) [DecidablePred Bad]
open ArithmeticFunction
open scoped ArithmeticFunction
section PhaseF
open scoped ArithmeticFunction
open ArithmeticFunction
end PhaseF
end GoldbachReduction
namespace GoldbachReduction
end GoldbachReduction
end GoldbachChain
end CrossFileInputs
end
section
open Finset MeasureTheory
namespace Erdos689
def aO
  (iG:Finset ℕ) (c5:ℕ→ℂ) (b7:ℤ)
  (α:ℝ):ℂ:=
 ∑ n∈iG,
  c5 n*GoldbachChain.e (((b7:ℝ)*n)*α)
lemma Nm
  (bC n residue:ℕ) (f7:0<bC):
  (∑ j ∈ZC bC,
    GoldbachChain.e
     (((n:ℝ) - (residue:ℝ))*j/bC))=
    if n % bC=residue % bC
    then (bC:ℂ)
    else 0:=by
 have aed:
   ((bC:ℤ)∣(n:ℤ) - (residue:ℤ))↔
     n % bC=residue % bC:=by
  constructor
  · intro h
    exact (WR.mpr h).symm
  · intro h
    exact WR.mp h.symm
 have adz:=
  GoldbachChain.MinorArc.DX
   ((n:ℤ) - (residue:ℤ)) bC f7.ne'
 simpa only[Int.cast_sub,Zw,aed]
  using adz
lemma MQ
  (iG:Finset ℕ) (c5:ℕ→ℂ)
  (bC residue:ℕ) (f7:0<bC) (α:ℝ):
  aO
   (iG.filter fun n=>n % bC=residue % bC)
   c5 1 α =
     (bC : ℂ)⁻¹*
      ∑ j ∈ ZC bC,
       GoldbachChain.e
         (-((residue:ℝ)*j/bC))*
        aO iG c5 1
         (α+(j:ℝ)/bC):=by
 classical
 have acJ:(bC:ℂ)≠0:=by
  exact_mod_cast f7.ne'
 unfold aO
 simp only[U6,one_mul]
 rw[Zp,Zk]
 simp_rw[Zk]
 rw[YB]
 apply ZG rfl
 intro n _
 have Km:=
  Nm bC n residue f7
 have Ao : ∀ j:ℕ,
   GoldbachChain.e (-((residue:ℝ)*j/bC))*
        GoldbachChain.e ((n:ℝ)*(α+(j:ℝ)/bC))=
       GoldbachChain.e ((n:ℝ)*α)*
        GoldbachChain.e
         (((n:ℝ) - (residue:ℝ))*j/bC):=by
  intro j
  rw[GoldbachChain.LH,GoldbachChain.LH]
  congr 1
  ring
 calc
  (if n % bC=residue % bC
    then c5 n*GoldbachChain.e ((n:ℝ)*α)
    else 0)=
       c5 n *GoldbachChain.e ((n:ℝ)*α)*
        ((bC:ℂ)⁻¹*
          if n % bC=residue % bC
          then (bC:ℂ)
          else 0):=by
    split<;>simp[acJ]
  _ = c5 n * GoldbachChain.e ((n:ℝ)*α)*
        ((bC : ℂ)⁻¹*
          ∑ j ∈ZC bC,
           GoldbachChain.e
            (((n:ℝ) - (residue:ℝ))*j/bC)):=by
    rw[Km]
  _ = ∑ j ∈ Finset.range bC,
        (bC : ℂ)⁻¹*
         (GoldbachChain.e (-((residue:ℝ)*j/bC))*
           (c5 n*
             GoldbachChain.e
              ((n:ℝ)*(α+(j:ℝ)/bC)))):=by
    rw[Zk,Zk]
    apply ZG rfl
    intro j _
    calc
       c5 n * GoldbachChain.e ((n:ℝ)*α)*
          ((bC :ℂ)⁻¹*
            GoldbachChain.e
             (((n:ℝ) - (residue:ℝ))*j/bC))=
          ((bC : ℂ)⁻¹*c5 n)*
            (GoldbachChain.e ((n:ℝ)*α)*
              GoldbachChain.e
               (((n:ℝ) - (residue:ℝ))*j/bC)):=by
        ring
       _ = ((bC : ℂ)⁻¹*c5 n)*
           (GoldbachChain.e (-((residue:ℝ)*j/bC))*
             GoldbachChain.e
              ((n:ℝ)*(α+(j:ℝ)/bC))):=by
        rw[← Ao j]
       _ = (bC : ℂ)⁻¹*
           (GoldbachChain.e (-((residue:ℝ)*j/bC))*
             (c5 n*
               GoldbachChain.e
                ((n:ℝ)*(α+(j:ℝ)/bC)))):=by
        ring
lemma Ij
  (iG:Finset ℕ) (c5:ℕ→ℂ)
  (bC residue:ℕ) (f7:0<bC)
  (α bound:ℝ)
  (pJ :∀ j∈ZC bC,
   ‖aO iG c5 1
    (α+(j:ℝ)/bC)‖ ≤bound):
  ‖aO
   (iG.filter fun n=>n % bC=residue % bC)
   c5 1 α‖ ≤bound:=by
 have aeR:(0:ℝ)< (bC:ℝ):=by
  exact_mod_cast f7
 have oP:0≤bound:=by
  have iO:0∈ZC bC:=ZI.mpr f7
  exact (norm_nonneg _).trans (pJ 0 iO)
 rw [MQ
  iG c5 bC residue f7 α]
 calc
  ‖(bC : ℂ)⁻¹ *
    ∑ j ∈ ZC bC,
     GoldbachChain.e (-((residue:ℝ)*j/bC))*
      aO iG c5 1
       (α+(j:ℝ)/bC)‖ =
    (bC : ℝ)⁻¹*
     ‖∑ j ∈ ZC bC,
      GoldbachChain.e (-((residue:ℝ)*j/bC))*
       aO iG c5 1
        (α+(j:ℝ)/bC)‖ :=by
   rw[YN,norm_inv,UZ]
  _ ≤ (bC : ℝ)⁻¹*
    ∑ j ∈ ZC bC,
     ‖GoldbachChain.e (-((residue:ℝ)*j/bC))*
      aO iG c5 1
       (α+(j:ℝ)/bC)‖ :=by
   apply mul_le_mul_of_nonneg_left (norm_sum_le _ _)
   positivity
  _ ≤(bC :ℝ)⁻¹*
    ∑ _j∈ZC bC,bound:=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   apply ZP
   intro j hj
   rw[YN,GoldbachChain.Nl,one_mul]
   exact pJ j hj
  _ =bound:=by
   rw[YQ,VE,XB]
   field_simp
lemma JI
  (left center right:Finset ℕ)
  (wX r7 uW:ℕ→ℂ)
  (jg jz n7:ℤ):
  (∫ α in (0 :ℝ)..1,
    aO left wX jg α*
     aO center r7 jz α*
      aO right uW n7 α)=
    ∑ x∈left,∑ y∈center,∑ z∈right,
     if jg *(x:ℤ)+jz*(y:ℤ)+
            n7*(z:ℤ)=0
     then wX x*r7 y *uW z
     else 0:=by
 classical
 have EU : ∀ x y z:ℕ,
   IntervalIntegrable
    (fun α : ℝ=>
     (wX x *r7 y *uW z)*
       GoldbachChain.e
          (((jg*(x:ℤ)+jz*(y:ℤ)+
            n7*(z:ℤ):ℤ):ℝ)*α))
    volume 0 1:=by
  intro x y z
  apply XC
  unfold GoldbachChain.e
  fun_prop
 have LQ : ∀ x y :ℕ,
   IntervalIntegrable
    (fun α : ℝ =>
     ∑ z ∈ right,
      (wX x *r7 y *uW z)*
          GoldbachChain.e
           (((jg*(x:ℤ)+jz*(y:ℤ)+
             n7*(z:ℤ):ℤ):ℝ)*α))
    volume 0 1:=by
  intro x y
  apply XC
  unfold GoldbachChain.e
  fun_prop
 have abR : ∀ x : ℕ,
   IntervalIntegrable
    (fun α : ℝ =>
     ∑ y ∈ center,∑ z∈right,
      (wX x *r7 y *uW z)*
          GoldbachChain.e
           (((jg*(x:ℤ)+jz*(y:ℤ)+
             n7*(z:ℤ):ℤ):ℝ)*α))
    volume 0 1:=by
  intro x
  apply XC
  unfold GoldbachChain.e
  fun_prop
 have aaQ : ∀ α ∈Set.uIcc (0:ℝ) 1,
   aO left wX jg α*
    aO center r7 jz α*
     aO right uW n7 α=
    ∑ x ∈ left,∑ y∈center,∑ z∈right,
     (wX x *r7 y *uW z)*
       GoldbachChain.e
        (((jg*(x:ℤ)+jz*(y:ℤ)+
          n7*(z:ℤ):ℤ):ℝ)*α):=by
  intro α _
  unfold aO
  simp_rw[Z1,Zk]
  apply ZG rfl
  intro x _
  simp_rw[Z1]
  rw[YB]
  apply ZG rfl
  intro y _
  apply ZG rfl
  intro z _
  have Ao :
    (((jg *(x:ℤ)+jz*(y:ℤ)+
        n7*(z:ℤ):ℤ):ℝ)*α)=
        ((jg :ℝ)*x)*α+
          ((jz:ℝ)*y)*α+
            ((n7:ℝ)*z)*α:=by
   push_cast
   ring
  rw[Ao, ← GoldbachChain.LH, ← GoldbachChain.LH]
  ring
 rw[intervalIntegral.integral_congr aaQ]
 rw[intervalIntegral.integral_finsetSum (fun x _=>abR x)]
 apply ZG rfl
 intro x _
 rw[intervalIntegral.integral_finsetSum (fun y _=>LQ x y)]
 apply ZG rfl
 intro y _
 rw[intervalIntegral.integral_finsetSum (fun z _=>EU x y z)]
 apply ZG rfl
 intro z _
 rw [intervalIntegral.integral_const_mul,
  GoldbachChain.MinorArc.agA]
 split<;>simp_all
def dN
  (left center right:Finset ℕ) (n8 m7:ℕ):
  Finset (ℕ×(ℕ×ℕ)):=
 (left.product (center.product right)).filter fun bF=>
   n8 *bF.1+bF.2.2=
    m7*bF.2.1
lemma EW
  (left center right:Finset ℕ)
  (wX r7 uW:ℕ→ℂ)
  (n8 m7:ℕ):
  (∫ α in (0:ℝ)..1,
    aO left wX (n8:ℤ) α*
     aO center r7
      (-(m7:ℤ)) α*
      aO right uW 1 α)=
    ∑ bF ∈
      dN left center right
          n8 m7,
     wX bF.1*r7 bF.2.1*
      uW bF.2.2:=by
 classical
 rw[JI]
 unfold dN
 rw[Zp]
 change
  (∑ x ∈ left,∑ y∈center,∑ z∈right,
    if (n8 :ℤ)*(x:ℤ)+
     (-(m7:ℤ))*(y:ℤ)+
       (1:ℤ)*(z:ℤ)=0
    then wX x*r7 y *uW z
    else 0)=
    ∑ bF ∈ left×ˢ (center×ˢ right),
     if n8*bF.1+bF.2.2=
          m7*bF.2.1
     then wX bF.1*r7 bF.2.1*
      uW bF.2.2
     else 0
 rw[Yp]
 apply ZG rfl
 intro x _
 rw[Yp]
 apply ZG rfl
 intro y _
 apply ZG rfl
 intro z _
 have BK :
   (n8 : ℤ)*(x:ℤ)+
        (-(m7:ℤ))*(y:ℤ)+
          (1:ℤ)*(z:ℤ)=0↔
       n8*x+z=m7*y:=by
  constructor
  · intro h
    have oZ:
        ((n8*x+z:ℕ):ℤ)=
          ((m7*y:ℕ):ℤ):=by
     push_cast
     nlinarith[h]
    exact_mod_cast oZ
  · intro h
    have oZ:
        ((n8*x+z:ℕ):ℤ)=
          ((m7*y:ℕ):ℤ):=by
     exact_mod_cast h
    push_cast at oZ
    nlinarith[oZ]
 split<;>rename_i h
 · rw[if_pos (BK.mp h)]
 · rw[if_neg (fun h'=>h (BK.mpr h'))]
lemma N5
  (left center right:Finset ℕ)
  (n8 m7:ℕ):
  (∫ α in (0:ℝ)..1,
    aO left (fun _=>1) (n8:ℤ) α*
     aO center (fun _=>1)
      (-(m7:ℤ)) α*
      aO right (fun _=>1) 1 α)=
    ((dN left center right
      n8 m7).card:ℂ):=by
 rw[EW]
 simp
lemma Rq
  (iG:Finset ℕ) (c5:ℕ→ℂ)
  (b7:ℤ) (α:ℝ):
  (starRingEnd ℂ) (aO iG c5 b7 α)=
    aO iG
     (fun n=> (starRingEnd ℂ) (c5 n)) (-b7) α:=by
 unfold aO
 rw[map_sum]
 apply ZG rfl
 intro n _
 rw[map_mul,GoldbachChain.akV]
 congr 1
 push_cast
 ring
lemma Ow
  (iG:Finset ℕ) (c5:ℕ→ℂ)
  (b7:ℤ) (lW:b7≠0):
  (∫ α in (0:ℝ)..1,
    aO iG c5 b7 α*
     (starRingEnd ℂ)
       (aO iG c5 b7 α))=
    ∑ n∈iG,
     c5 n*(starRingEnd ℂ) (c5 n):=by
 classical
 have afJ:∀ α:ℝ,
   aO {0} (fun _=> (1:ℂ)) 0 α=1:=by
  intro α
  simp[aO,GoldbachChain.e]
 have acK:∀ x y:ℕ,
   b7*(x:ℤ)+(-b7)*(y:ℤ)=0↔x =y:=by
  intro x y
  have vk:
   b7 *(x:ℤ)+(-b7)*(y:ℤ)=
        b7*((x:ℤ) - (y:ℤ)):=by ring
  rw[vk]
  constructor
  · intro h
    have iO:(x:ℤ) - (y:ℤ)=0:=
     (mul_eq_zero.mp h).resolve_left lW
    exact_mod_cast sub_eq_zero.mp iO
  · intro h
    subst y
    simp
 have R5:=JI
  iG iG {0}
  c5
  (fun n=> (starRingEnd ℂ) (c5 n))
  (fun _=> (1:ℂ))
  b7 (-b7) 0
 simp only[Finset.sum_singleton,zero_mul,add_zero,mul_one]at R5
 simp_rw[afJ,mul_one, ← Rq]at R5
 rw[R5]
 apply ZG rfl
 intro x hx
 rw[Xw x]
 · rw[if_pos ((acK x x).mpr rfl)]
 · intro y _ hy
   rw[if_neg]
   exact fun h=>hy ((acK x y).mp h).symm
 · intro h
   exact (h hx).elim
lemma zE
  (iG:Finset ℕ) (c5:ℕ→ℂ)
  (b7:ℤ) (lW:b7≠0):
  (∫ α in (0:ℝ)..1,
    ‖aO iG c5 b7 α‖ ^2)=
    ∑ n∈iG, ‖c5 n‖ ^2:=by
 have E4:=
  Ow iG c5 b7 lW
 have ajE:∀ z:ℂ,
   z*(starRingEnd ℂ) z=((‖z‖ ^2:ℝ):ℂ):=by
  intro z
  rw[Complex.mul_conj,Vz]
 have PV :
   (∫ α in (0:ℝ)..1,
     aO iG c5 b7 α*
      (starRingEnd ℂ)
        (aO iG c5 b7 α))=
     ((∫ α in (0:ℝ)..1,
       ‖aO iG c5 b7 α‖ ^2:ℝ):ℂ):=by
  rw[← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro α _
  exact ajE _
 have vW:
   (∑ n∈iG,c5 n*(starRingEnd ℂ) (c5 n))=
     ((∑ n∈iG, ‖c5 n‖ ^2:ℝ):ℂ):=by
  rw[Complex.ofReal_sum]
  exact ZG rfl (fun n _=>ajE (c5 n))
 rw[PV,vW]at E4
 exact_mod_cast E4
lemma nL
  (iG:Finset ℕ) (N:ℕ)
  (wJ:iG⊆ZC N)
  (b7:ℤ) (lW:b7≠0):
  (∫ α in (0:ℝ)..1,
    ‖aO iG
     (fun n=> ((ZA n:ℝ):ℂ))
     b7 α‖ ^2)≤
    (N:ℝ)*ZE N^2:=by
 rw[zE iG _ b7 lW]
 calc
  (∑ n ∈iG,
     ‖((ZA n:ℝ):ℂ)‖ ^2)=
     ∑ n∈iG,ZA n^2:=by
    apply ZG rfl
    intro n _
    rw[Yk,Yq,sq_abs]
  _ ≤ ∑ n∈ZC N,
     ZA n^2:=by
    apply Xc wJ
    intro n _ _
    positivity
  _ ≤(N:ℝ)*ZE N^2:=
    GoldbachChain.MinorArc.Q7 N
lemma qX
  (first je jN:ℝ→ℂ)
  (ko:Continuous first)
  (kA:Continuous je)
  (LW:Continuous jN)
  (l5:Set ℝ)
  (F5:MeasurableSet l5)
  (qZ:l5⊆ZR (0:ℝ) 1)
  (bound:ℝ)
  (oP:0≤bound)
  (adA:∀ α∈l5, ‖first α‖ ≤bound):
  ‖∫ α in l5,first α*je α*jN α‖ ≤
   bound/2*
    ((∫ α in (0:ℝ)..1, ‖je α‖ ^2)+
      (∫ α in (0:ℝ)..1, ‖jN α‖ ^2)):=by
 have aci:
   IntegrableOn (fun α=> ‖first α*je α*jN α‖)
    l5 volume:=
  (((ko.mul kA).mul LW).norm.integrableOn_Ioc).mono_set qZ
 have RB:
   IntegrableOn (fun α=> ‖je α‖ ^2) l5 volume:=
  ((kA.norm.pow 2).integrableOn_Ioc).mono_set qZ
 have R6:
   IntegrableOn (fun α=> ‖jN α‖ ^2) l5 volume:=
  ((LW.norm.pow 2).integrableOn_Ioc).mono_set qZ
 have acj:
   IntegrableOn
    (fun α=>bound/2*(‖je α‖ ^2+ ‖jN α‖ ^2))
    l5 volume:=
  (RB.add R6).const_mul (bound/2)
 have aaQ:∀ α∈l5,
   ‖first α*je α*jN α‖ ≤
    bound/2*(‖je α‖ ^2+ ‖jN α‖ ^2):=by
  intro α oE
  have jV:
    ‖je α‖ * ‖jN α‖ ≤
        (‖je α‖ ^2+ ‖jN α‖ ^2)/2:=by
   nlinarith[Yb (‖je α‖ - ‖jN α‖)]
  calc
   ‖first α*je α*jN α‖ =
        ‖first α‖ *(‖je α‖ * ‖jN α‖):=by
    rw[YN,YN]
    ring
   _ ≤ bound*(‖je α‖ * ‖jN α‖):=
    mul_le_mul_of_nonneg_right (adA α oE)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
   _ ≤ bound*
        ((‖je α‖ ^2+ ‖jN α‖ ^2)/2):=
    mul_le_mul_of_nonneg_left jV oP
   _=bound/2*(‖je α‖ ^2+ ‖jN α‖ ^2):=by ring
 calc
  ‖∫ α in l5,first α*je α*jN α‖ ≤
    ∫ α in l5, ‖first α*je α*jN α‖ :=
   Y8 _
  _ ≤ ∫ α in l5,
    bound/2*(‖je α‖ ^2+ ‖jN α‖ ^2):=
   Wf aci
    acj F5 aaQ
  _ = bound/2*
    ((∫ α in l5, ‖je α‖ ^2)+
          (∫ α in l5, ‖jN α‖ ^2)):=by
   rw [Yd,
    W7 RB R6]
  _ ≤ bound/2*
    ((∫ α in (0:ℝ)..1, ‖je α‖ ^2)+
          (∫ α in (0:ℝ)..1, ‖jN α‖ ^2)):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   exact add_le_add
    (GoldbachChain.MinorArc.aai
      je kA l5 qZ)
    (GoldbachChain.MinorArc.aai
      jN LW l5 qZ)
abbrev _root_.Od:Prop:=
 ∀ (N P Q :ℕ)
  (hP:2≤P)
  (hPN:P^3≤N)
  (R7:P≤Q)
  (hPQ:P*Q≤N)
  (α:ℝ)
  (oE : α∈ZR (0:ℝ) 1 \ GoldbachChain.qP P Q), ‖∑ n∈ZS 0 N,
    ((ZA n:ℝ):ℂ)*
      GoldbachChain.e ((n:ℝ)*α)‖ ≤
   300*(N:ℝ)*(ZE N+2)^3/YL P
def q5 (P Q:ℕ):Set ℝ:=
 ⋃ k :ℤ,
  (fun α:ℝ=>α - (k:ℝ)) ⁻¹'
   (ZR (0:ℝ) 1 \ GoldbachChain.qP P Q)
def gR (bC P Q:ℕ):Set ℝ:=
 Set.Ioc (0:ℝ) 1∩
  ⋂ j :Fin bC,
   (fun α:ℝ=>α+(j.val:ℝ)/bC) ⁻¹'
    q5 P Q
def Aw (P Q:ℕ):Set ℝ:=
 (q5 P Q)ᶜ
lemma Ox (P Q:ℕ):
  MeasurableSet (q5 P Q):=by
 unfold q5
 apply Vv
 intro k
 exact
  (measurableSet_Ioc.diff
    (GoldbachChain.MinorArc.aag P Q)).preimage
    (continuous_id.sub continuous_const).measurable
lemma vY (bC P Q:ℕ):
  MeasurableSet (gR bC P Q):=by
 unfold gR
 apply measurableSet_Ioc.inter
 apply MeasurableSet.iInter
 intro j
 exact
  (Ox P Q).preimage
    (continuous_id.add continuous_const).measurable
lemma Qb
  (bC P Q:ℕ) (α:ℝ):
  α ∈ gR bC P Q↔
   α ∈ Set.Ioc (0:ℝ) 1∧
    ∀ j ∈ ZC bC,
     ∃ k :ℤ,
      α +(j:ℝ)/bC - (k:ℝ)∈
       ZR (0:ℝ) 1 \ GoldbachChain.qP P Q:=by
 simp only[gR,q5,
  WS,Set.mem_iInter,Vw,Zr]
 constructor
 · rintro ⟨oE,pJ⟩
   refine ⟨oE,?_⟩
   intro j hj
   exact pJ ⟨j,ZI.mp hj⟩
 · rintro ⟨oE,pJ⟩
   refine ⟨oE,?_⟩
   intro j
   exact pJ j.val (ZI.mpr j.isLt)
lemma Lq
  (iG:Finset ℕ)
  (c5:ℕ→ℂ)
  (b7:ℤ)
  (α:ℝ)
  (k:ℤ):
  aO iG c5 b7 (α+(k:ℝ))=
   aO iG c5 b7 α:=by
 unfold aO
 apply ZG rfl
 intro n hn
 have Ao :
   ((b7 :ℝ)*(n:ℝ))*(α+(k:ℝ))=
       ((b7:ℝ)*(n:ℝ))*α+
         (((b7*(n:ℤ)*k:ℤ):ℝ)):=by
  push_cast
  ring
 rw [Ao, ← GoldbachChain.LH,GoldbachChain.MinorArc.aaM,
  mul_one]
lemma N6
  (bC P Q:ℕ):
  Set.Ioc (0:ℝ) 1 \ gR bC P Q=
   Set.Ioc (0:ℝ) 1∩
    ⋃ j :Fin bC,
     (fun α:ℝ=>α+(j.val:ℝ)/bC) ⁻¹'
      Aw P Q:=by
 classical
 ext α
 simp[gR,Aw]
lemma NG
  (lower upper :ℕ)
  (jZ:lower≤upper)
  (c5:ℕ→ℂ)
  (b7:ℤ)
  (α:ℝ):
  aO (ZS lower upper) c5 b7 α=
   aO (ZS 0 upper) c5 b7 α -
    aO (ZS 0 lower) c5 b7 α:=by
 have BL:
   Disjoint (ZS 0 lower) (ZS lower upper):=
  Finset.Ioc_disjoint_Ioc_of_le (le_refl lower)
 have aeS:
   ZS 0 lower∪ZS lower upper=
    ZS 0 upper :=
  Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le lower) jZ
 have Io :
   aO (ZS 0 lower) c5 b7 α+
    aO (ZS lower upper) c5 b7 α=
     aO (ZS 0 upper) c5 b7 α:=by
  unfold aO
  rw[← WT BL,aeS]
 apply (eq_sub_iff_add_eq).2
 simpa[add_comm] using Io
lemma JJ
  (lower upper P:ℕ)
  (gT:1≤lower)
  (jZ:lower≤upper):
  300*(lower :ℝ)*(ZE lower+2)^3/YL P≤
   300*(upper :ℝ)*(ZE upper+2)^3/YL P:=by
 have agK:(lower :ℝ)≤(upper :ℝ):=by
  exact_mod_cast jZ
 have aee:(0:ℝ)<lower :=by
  exact_mod_cast gT
 have am6:0≤ZE lower :=
  XP (by exact_mod_cast gT)
 have aaR:ZE (lower :ℝ)≤ZE (upper :ℝ):=
  YP aee agK
 gcongr
lemma DY (hOMAStop2:_root_.Od)
  (lower N P Q bC residue:ℕ)
  (hP:2≤P)
  (abS:P^3≤lower)
  (R7:P≤Q)
  (aaS:P*Q≤lower)
  (jZ:lower≤N)
  (f7:0<bC)
  (α:ℝ)
  (oE:α∈gR bC P Q):
  ‖aO
   ((ZS lower N).filter
     fun n=>n % bC=residue % bC)
   (fun n=> ((ZA n:ℝ):ℂ))
   1 α‖ ≤
   600*(N:ℝ)*(ZE N+2)^3/YL P:=by
 have hPN:P^3≤N:=abS.trans jZ
 have hPQ:P*Q≤N:=aaS.trans jZ
 have gT:1≤lower :=by
  have agL:1≤P:=by omega
  have:1≤P^3:= one_le_pow₀ agL
  omega
 apply Ij
  (ZS lower N)
  (fun n=> ((ZA n:ℝ):ℂ))
  bC residue f7 α
  (600*(N:ℝ)*(ZE N+2)^3/YL P)
 intro j hj
 obtain ⟨k,hk⟩:=
  ((Qb bC P Q α).mp oE).2 j hj
 let β:ℝ:=α+(j:ℝ)/bC - (k:ℝ)
 have Oy :
   aO (ZS lower N)
        (fun n=> ((ZA n:ℝ):ℂ))
        1 (α+(j:ℝ)/bC)=
       aO (ZS lower N)
        (fun n=> ((ZA n:ℝ):ℂ))
        1 β:=by
  simpa[β] using
   Lq (ZS lower N)
       (fun n=> ((ZA n:ℝ):ℂ))
       1 β k
 have afK :
   ‖aO (ZS 0 N)
        (fun n=> ((ZA n:ℝ):ℂ))
        1 β‖ ≤
       300*(N:ℝ)*(ZE N+2)^3/YL P:=by
  simpa[aO] using
   hOMAStop2
       N P Q hP hPN R7 hPQ β hk
 have afL :
   ‖aO (ZS 0 lower)
        (fun n=> ((ZA n:ℝ):ℂ))
        1 β‖ ≤
       300*(N:ℝ)*(ZE N+2)^3/YL P:=by
  calc
   ‖aO (ZS 0 lower)
        (fun n=> ((ZA n:ℝ):ℂ))
        1 β‖ ≤
        300*(lower :ℝ)*(ZE lower+2)^3/YL P:=by
       simpa[aO] using
        hOMAStop2
         lower P Q hP abS R7 aaS β hk
   _ ≤300*(N:ℝ)*(ZE N+2)^3/YL P:=
       JJ lower N P gT jZ
 rw [Oy,
  NG lower N jZ]
 calc
  ‖aO (ZS 0 N)
        (fun n=> ((ZA n:ℝ):ℂ)) 1 β -
       aO (ZS 0 lower)
        (fun n=> ((ZA n:ℝ):ℂ)) 1 β‖ ≤
       ‖aO (ZS 0 N)
        (fun n=> ((ZA n:ℝ):ℂ)) 1 β‖ +
       ‖aO (ZS 0 lower)
        (fun n=> ((ZA n:ℝ):ℂ)) 1 β‖ :=
   norm_sub_le _ _
  _ ≤(300*(N:ℝ)*(ZE N+2)^3/YL P)+
        (300*(N:ℝ)*(ZE N+2)^3/YL P):=
   add_le_add afK afL
  _ =600*(N:ℝ)*(ZE N+2)^3/YL P:=by
   ring
lemma Qc
  (first je jN lX lD oF:ℂ)
  (RI GK Dx:ℝ)
  (ko: ‖first - lX‖ ≤RI)
  (kA: ‖je - lD‖ ≤GK)
  (LW: ‖jN - oF‖ ≤Dx):
  ‖first *je *jN - lX*lD * oF‖ ≤
   RI * (‖lD‖ +GK)*
     (‖oF‖ +Dx)+
    ‖lX‖ *GK*(‖oF‖ +Dx)+
    ‖lX‖ * ‖lD‖ *Dx:=by
 have alR:0≤RI:=(norm_nonneg _).trans ko
 have ak_:0≤GK:=(norm_nonneg _).trans kA
 have alS:0≤Dx:=(norm_nonneg _).trans LW
 have alT: ‖je‖ ≤ ‖lD‖ +GK:=by
  calc
   ‖je‖ = ‖lD +(je - lD)‖ :=by
    congr 1
    ring
   _ ≤ ‖lD‖ + ‖je - lD‖ :=
    norm_add_le _ _
   _≤ ‖lD‖ +GK:=by gcongr
 have amm: ‖jN‖ ≤ ‖oF‖ +Dx:=by
  calc
   ‖jN‖ = ‖oF+(jN - oF)‖ :=by
    congr 1
    ring
   _ ≤ ‖oF‖ + ‖jN - oF‖ :=
    norm_add_le _ _
   _≤ ‖oF‖ +Dx:=by gcongr
 have agM :
   first *je *jN - lX*lD * oF=
    (first - lX)*je *jN+
      lX*(je - lD)*jN+
      lX*lD *(jN - oF):=by
  ring
 rw[agM]
 calc
  ‖(first - lX)*je *jN+
    lX*(je - lD)*jN+
    lX*lD *(jN - oF)‖ ≤
    ‖(first - lX)*je *jN‖ +
     ‖lX*(je - lD)*jN‖ +
     ‖lX*lD *(jN - oF)‖ :=by
   calc
    ‖(first - lX)*je *jN+
          lX*(je - lD)*jN+
          lX*lD *(jN - oF)‖ ≤
          ‖(first - lX)*je *jN+
           lX*(je - lD)*jN‖ +
           ‖lX*lD *(jN - oF)‖ :=
     norm_add_le _ _
    _ ≤ ‖(first - lX)*je *jN‖ +
           ‖lX*(je - lD)*jN‖ +
           ‖lX*lD *(jN - oF)‖ :=by
     gcongr
     exact norm_add_le _ _
  _ ≤ RI * (‖lD‖ +GK)*
          (‖oF‖ +Dx)+
    ‖lX‖ *GK*(‖oF‖ +Dx)+
    ‖lX‖ * ‖lD‖ *Dx:=by
   simp only[YN]
   gcongr
lemma Oz
  (iG:Finset ℕ)
  (c5:ℕ→ℂ)
  (b7 aP:ℤ)
  (bC residue:ℕ)
  (f7:0<bC)
  (β:ℝ):
  aO
   (iG.filter fun n=>n % bC=residue)
   c5 b7 ((aP:ℝ)/bC+β)=
     GoldbachChain.e
      (((b7:ℝ)*residue)*aP/bC)*
      aO
        (iG.filter fun n=>n % bC=residue)
        c5 b7 β:=by
 unfold aO
 rw[Zk]
 apply ZG rfl
 intro n hn
 have jI:n % bC=residue:=
  (ZB.mp hn).2
 have ala:bC*(n/bC)+residue=n:=by
  rw[← jI]
  exact SZ n bC
 have ajP:
   (n :ℝ)=(bC:ℝ)*((n/bC:ℕ):ℝ)+
       (residue:ℝ):=by
  exact_mod_cast ala.symm
 have aeR:(bC:ℝ)≠0:=by
  exact_mod_cast f7.ne'
 have Ao :
   ((b7 : ℝ)*n)*((aP:ℝ)/bC+β)=
       (((b7*aP*(n/bC:ℕ):ℤ):ℝ))+
         (((b7:ℝ)*residue)*aP/bC+
           ((b7:ℝ)*n)*β):=by
  rw[Xh,Xh,Zw,ajP]
  field_simp
  ring
 rw [Ao, ← GoldbachChain.LH,GoldbachChain.MinorArc.aaM,
  one_mul, ← GoldbachChain.LH]
 ring
def e4
  (c C:ℝ) (N:ℕ) (b7:ℤ) (β:ℝ):ℝ:=
 C *N*ZV (-c*ZE N^((1:ℝ)/10))*
  (1+2*ZW*N* |(b7:ℝ)*β|)
lemma O4
  (lower upper :ℕ)
  (jZ:lower≤upper)
  (c5:ℕ→ℂ)
  (b7:ℤ)
  (α:ℝ):
  aO (ZJ lower upper) c5 b7 α=
   aO (ZC upper) c5 b7 α -
    aO (ZC lower) c5 b7 α:=by
 unfold aO
 exact Xr _ jZ
lemma LX
  (lower upper :ℕ)
  (jZ:lower≤upper)
  (bC residue:ℕ)
  (c5:ℕ→ℂ)
  (b7:ℤ)
  (α:ℝ):
  aO
   ((ZJ lower upper).filter
     fun n=>n % bC=residue)
   c5 b7 α=
   aO
      ((ZC upper).filter
        fun n=>n % bC=residue)
      c5 b7 α -
     aO
      ((ZC lower).filter
        fun n=>n % bC=residue)
      c5 b7 α:=by
 unfold aO
 simp_rw[Zp]
 exact Xr _ jZ
def e5
  (lower upper bC residue:ℕ)
  (b7 aP:ℤ)
  (β:ℝ):ℂ:=
 GoldbachChain.e
   (((b7:ℝ)*residue)*aP/bC)*
  ((1 /(bC.totient:ℂ))*
    aO
     (ZJ lower upper) (fun _=>1) b7 β)
lemma Gq (hOMAStop1 :_root_.vX)
  (B:ℝ) (hB:1≤B):
  ∃ c C : ℝ, 0 < c ∧ 0<C∧∃ N₀:ℕ,
   ∀ N : ℕ, N₀ ≤ N →
    ∀ lower upper :ℕ,lower≤upper→upper≤N→
      ∀ bC : ℕ, 0 <bC→
       (bC:ℝ)≤ZE N^B→
       ∀ residue :ℕ,residue<bC→
        ZQ residue bC=1→
        ∀ b7 aP :ℤ,∀ β:ℝ,
              ‖aO
                ((ZJ lower upper).filter
                  fun n=>n % bC=residue)
                (fun n=> ((ZA n:ℝ):ℂ))
                b7 ((aP:ℝ)/bC+β) -
               e5
                lower upper bC residue b7 aP β‖ ≤
               2*e4 c C N b7 β:=by
 obtain ⟨c,C,hc,hC,N₀,Qg⟩:=
  hOMAStop1 B hB
 refine ⟨c,C,hc,hC,N₀,?_⟩
 intro N hN lower upper jZ jO bC f7 RJ
  residue jI qA b7 aP β
 let phase:ℂ:=
  GoldbachChain.e
   (((b7:ℝ)*residue)*aP/bC)
 let κ:ℂ:=1/(bC.totient:ℂ)
 let error :ℝ:=
  C*N*ZV (-c*ZE N^((1:ℝ)/10))
 have Kp:0≤error :=by
  dsimp[error]
  positivity
 have agi : ∀ T:ℕ,T≤N→
   ‖aO
         ((ZC T).filter
           fun n=>n % bC=residue)
         (fun n=> ((ZA n:ℝ):ℂ))
         b7 β -
        κ *aO
         (ZC T) (fun _=>1) b7 β‖ ≤
       e4 c C N b7 β:=by
  intro T hT
  have agB:=GoldbachChain.MinorArc.acg
    (fun n=> ((ZA n:ℝ):ℂ))
    κ bC residue T ((b7:ℝ)*β) error
    (fun t ht=>
       Qg N hN bC f7 RJ residue jI qA
        t (ht.trans hT))
  have iE :
       aO
         ((ZC T).filter
           fun n=>n % bC=residue)
         (fun n=> ((ZA n:ℝ):ℂ))
         b7 β=
        ∑ n ∈(ZC T).filter
          (fun n=>n % bC=residue),
         ((ZA n:ℝ):ℂ)*
           GoldbachChain.e ((n:ℝ)*((b7:ℝ)*β)):=by
   unfold aO
   apply ZG rfl
   intro n hn
   congr 2
   ring
  have QV :
       aO (ZC T) (fun _=>1)
         b7 β=
        ∑ n∈ZC T,
         GoldbachChain.e ((n:ℝ)*((b7:ℝ)*β)):=by
   unfold aO
   simp only[one_mul]
   apply ZG rfl
   intro n hn
   congr 1
   ring
  rw[iE,QV]
  calc
   ‖(∑ n ∈(ZC T).filter
         (fun n=>n % bC=residue),
        ((ZA n:ℝ):ℂ)*
          GoldbachChain.e ((n:ℝ)*((b7:ℝ)*β))) -
        κ *∑ n∈ZC T,
          GoldbachChain.e ((n:ℝ)*((b7:ℝ)*β))‖ ≤
        error*(1+2*ZW*T* |(b7:ℝ)*β|):=
       agB
   _ ≤error*(1+2*ZW*N* |(b7:ℝ)*β|):=by
       gcongr
   _=e4 c C N b7 β:=rfl
 have Ao:= Oz
  (ZJ lower upper)
  (fun n=> ((ZA n:ℝ):ℂ))
  b7 aP bC residue f7 β
 rw[Ao]
 change
  ‖phase * aO
        ((ZJ lower upper).filter
           fun n=>n % bC=residue)
        (fun n=> ((ZA n:ℝ):ℂ))
        b7 β -
       phase *(κ*aO
        (ZJ lower upper) (fun _=>1) b7 β)‖ ≤
   2*e4 c C N b7 β
 rw [LX
  lower upper jZ bC residue,
  O4 lower upper jZ]
 have aeT:=agi upper jO
 have aeU:=agi lower (jZ.trans jO)
 calc
  ‖phase *
        (aO
           ((ZC upper).filter
             fun n=>n % bC=residue)
           (fun n=> ((ZA n:ℝ):ℂ))
           b7 β -
        aO
           ((ZC lower).filter
             fun n=>n % bC=residue)
           (fun n=> ((ZA n:ℝ):ℂ))
           b7 β) -
       phase *
        (κ * (aO (ZC upper)
            (fun _=>1) b7 β -
           aO (ZC lower)
            (fun _=>1) b7 β))‖ =
       ‖phase *
        ((aO
            ((ZC upper).filter
              fun n=>n % bC=residue)
            (fun n=> ((ZA n:ℝ):ℂ))
            b7 β -
           κ *aO (ZC upper)
            (fun _=>1) b7 β) -
        (aO
            ((ZC lower).filter
              fun n=>n % bC=residue)
            (fun n=> ((ZA n:ℝ):ℂ))
            b7 β -
           κ *aO (ZC lower)
            (fun _=>1) b7 β))‖ :=by
   congr 1
   ring
  _ = ‖(aO
            ((ZC upper).filter
              fun n=>n % bC=residue)
            (fun n=> ((ZA n:ℝ):ℂ))
            b7 β -
           κ *aO (ZC upper)
            (fun _=>1) b7 β) -
        (aO
            ((ZC lower).filter
              fun n=>n % bC=residue)
            (fun n=> ((ZA n:ℝ):ℂ))
            b7 β -
           κ *aO (ZC lower)
            (fun _=>1) b7 β)‖ :=by
   rw[YN]
   change ‖GoldbachChain.e _‖ *_=_
   rw[GoldbachChain.Nl,one_mul]
  _ ≤ ‖aO
            ((ZC upper).filter
              fun n=>n % bC=residue)
            (fun n=> ((ZA n:ℝ):ℂ))
            b7 β -
           κ *aO (ZC upper)
            (fun _=>1) b7 β‖ +
        ‖aO
            ((ZC lower).filter
              fun n=>n % bC=residue)
            (fun n=> ((ZA n:ℝ):ℂ))
            b7 β -
           κ *aO (ZC lower)
            (fun _=>1) b7 β‖ :=
   norm_sub_le _ _
  _ ≤ e4 c C N b7 β+
        e4 c C N b7 β:=
   add_le_add aeT aeU
  _=2*e4 c C N b7 β:=by ring
lemma Cu (hOMAStop1 :_root_.vX)
  (B:ℝ) (hB:1≤B):
  ∃ c C : ℝ, 0 < c ∧ 0<C∧∃ N₀:ℕ,
   ∀ N : ℕ, N₀ ≤ N →
    ∀ eD d9 g3 gC i6 g6:ℕ,
       eD ≤d9→d9≤N→
       g3≤gC→ gC≤N→
       i6≤g6→ g6≤N→
       ∀ bC : ℕ, 0 <bC→
        (bC:ℝ)≤ZE N^B→
        ∀ dS d8 dV :ℕ,
         dS<bC→
         d8<bC→
         dV<bC→
         ZQ dS bC=1→
         ZQ d8 bC=1→
         ZQ dV bC=1→
         ∀ a d : ℕ,∀ aP:ℤ,∀ β:ℝ,
              let jc:=aO
               ((ZJ eD d9).filter
                 fun n=>n % bC=dS)
               (fun n=> ((ZA n:ℝ):ℂ))
               1 ((aP:ℝ)/bC+β)
              let left:=aO
               ((ZJ g3 gC).filter
                 fun n=>n % bC=d8)
               (fun n=> ((ZA n:ℝ):ℂ))
               (a:ℤ) ((aP:ℝ)/bC+β)
              let right:=aO
               ((ZJ i6 g6).filter
                 fun n=>n % bC=dV)
               (fun n=> ((ZA n:ℝ):ℂ))
               (-2*(d:ℤ)) ((aP:ℝ)/bC+β)
              let OC:=e5
               eD d9 bC dS 1 aP β
              let PW:=e5
               g3 gC bC d8
               (a:ℤ) aP β
              let OD:=e5
               i6 g6 bC dV
               (-2*(d:ℤ)) aP β
              let aaT:=
               2*e4 c C N 1 β
              let Q9:=
               2*e4 c C N (a:ℤ) β
              let MS:=
               2 *e4
                 c C N (-2*(d:ℤ)) β
              ‖jc * left *right -
                 OC*PW*OD‖ ≤
               aaT *(‖PW‖ +Q9)*
                  (‖OD‖ +MS)+
                 ‖OC‖ *Q9*
                  (‖OD‖ +MS)+
                 ‖OC‖ * ‖PW‖ *MS:=by
 obtain ⟨c,C,hc,hC,N₀,yI⟩:=
  (Gq (hOMAStop1:=hOMAStop1)) B hB
 refine ⟨c,C,hc,hC,N₀,?_⟩
 intro N hN eD d9 g3 gC i6 g6
  KY rD aaU s8 aar rE
  bC f7 RJ dS d8 dV
  Ka LY Np
  oG mO lQ a d aP β
 apply Qc
 · exact yI N hN eD d9 KY rD
    bC f7 RJ dS Ka oG
    1 aP β
 · exact yI N hN g3 gC aaU s8
    bC f7 RJ d8 LY mO
    (a:ℤ) aP β
 · exact yI N hN i6 g6 aar rE
    bC f7 RJ dV Np lQ
    (-2*(d:ℤ)) aP β
lemma OX
  (arc:Set ℝ)
  (anJ:MeasurableSet arc)
  (t6 Kq:ℝ→ℂ)
  (error :ℝ→ℝ)
  (mD:IntegrableOn t6 arc volume)
  (yI:IntegrableOn Kq arc volume)
  (Kp:IntegrableOn error arc volume)
  (LZ:∀ α∈arc, ‖t6 α - Kq α‖ ≤error α):
  ‖(∫ α in arc,t6 α) - (∫ α in arc,Kq α)‖ ≤
   ∫ α in arc,error α:=by
 rw[← W8 mD yI]
 calc
  ‖∫ α in arc,t6 α - Kq α‖ ≤
       ∫ α in arc, ‖t6 α - Kq α‖ :=
   Y8 _
  _ ≤ ∫ α in arc,error α:=
   Wf
       (mD.sub yI).norm Kp anJ LZ
lemma JL
  (eD d9 g3 gC i6 g6:ℕ)
  (a d:ℕ):
  (∫ β in (0:ℝ)..1,
    aO (ZJ eD d9)
      (fun _=>1) 1 β *
     aO (ZJ g3 gC)
      (fun _=>1) (a:ℤ) β *
     aO (ZJ i6 g6)
      (fun _=>1) (-2*(d:ℤ)) β)=
    ((dN
      (ZJ g3 gC)
      (ZJ i6 g6)
      (ZJ eD d9)
      a (2*d)).card:ℂ):=by
 have lW:(-2*(d:ℤ))=(-(2*d:ℕ):ℤ):=by
  push_cast
  ring
 rw[lW]
 calc
  (∫ β in (0:ℝ)..1,
    aO (ZJ eD d9)
      (fun _=>1) 1 β *
     aO (ZJ g3 gC)
      (fun _=>1) (a:ℤ) β *
     aO (ZJ i6 g6)
      (fun _=>1) (-(2*d:ℕ):ℤ) β)=
    (∫ β in (0:ℝ)..1,
      aO (ZJ g3 gC)
          (fun _=>1) (a:ℤ) β *
       aO (ZJ i6 g6)
          (fun _=>1) (-(2*d:ℕ):ℤ) β *
       aO (ZJ eD d9)
          (fun _=>1) 1 β):=by
    apply intervalIntegral.integral_congr
    intro β hβ
    ring
  _ =_:=N5
    (ZJ g3 gC)
    (ZJ i6 g6)
    (ZJ eD d9)
    a (2*d)
end Erdos689
end
section
namespace Erdos689
abbrev OE:=ℕ×ℕ×ℕ
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
def e6 (S:Finset ℕ) (b:ℕ→ℕ) (m:ℕ):ℕ:=
 (S.filter fun s=>b s ≡ m [MOD s]).card
def L6 (S:Finset ℕ) (b:ℕ→ℕ)
  (n:ℕ) (τ ell:ℝ) (e:OE):Prop:=
 let W:=∏ s∈S,s
 e.2.2.Prime∧e.2.1=e.1+e.2.2∧
 2*e.1≤n∧2*e.2.1≤n∧
 e6 S b (2*e.1)=0∧e6 S b (2*e.2.1)=0∧
 τ*n< (e.2.2:ℝ)∧(e.2.2:ℝ)≤(τ+ell)*n∧
 (∃ d q:ℕ,d∣W∧q.Prime∧e.1=d*q)∧
 (∃ d q:ℕ,d∣W∧q.Prime∧e.2.1=2*d*q)
def qV (S:Finset ℕ) (b:ℕ→ℕ) (J r :ℕ):Prop:=
 ZD r (∏ s∈S,s)∧
  ∀ j∈ZM 1 J,2≤e6 S b (j*r)
def fo (S:Finset ℕ) (b:ℕ→ℕ) (J:ℕ):
  Finset ℕ:=by
 classical
 exact (ZC (∏ s∈S,s)).filter (qV S b J)
def yJ (S:Finset ℕ) (b:ℕ→ℕ)
  (n J:ℕ) (τ ell:ℝ):Finset OE:=by
 classical
 exact ((ZM 1 n).product
  ((ZM 1 n).product (ZM 1 n))).filter fun e=>
    L6 S b n τ ell e∧qV S b J e.2.2
def Dv : Prop :=
 ∃ c : ℝ, 0 < c∧
  ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
   (∀ s∈S,s.Prime∧3<s∧J<s∧b s % s≠0)→
   0 < τ → 0<ell→τ+ell<1/10→
     ∀ᶠ n : ℕ in Xn,
      c * (((fo S b J).card:ℝ)/
           (((∏ s∈S,s).totient:ℕ):ℝ))*ell*(n:ℝ)^2/
             (ZE n)^3≤
           ((yJ S b n J τ ell).card:ℝ)
end Erdos689
end
section
namespace Erdos689
lemma rW {S:Finset ℕ} {p:ℕ}
  (iE:p.Prime) (aR:∀ s∈S,s.Prime)
  (pC:p∣∏ s∈S,s):
  p∈S:=by
 obtain ⟨s,hs,hps⟩:=
  (iE.prime.dvd_finsetProd_iff (fun s:ℕ=>s)).mp pC
 have m9:=(Z5 iE (aR s hs)).mp hps
 simpa[m9] using hs
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
lemma NR
  {S:Finset ℕ} {d p:ℕ}
  (aR:∀ s∈S,s.Prime)
  (hd:d∣∏ s∈S,s)
  (hp:p.Prime) (f8:p∉S):
  ¬ p∣d:=by
 intro pC
 exact f8
  (rW hp aR (dvd_trans pC hd))
lemma Az
  {S:Finset ℕ} {a a' q q':ℕ}
  (aR:∀ s∈S,s.Prime)
  (ha':a'∣∏ s∈S,s)
  (hq:q.Prime) (Kk:q'.Prime)
  (f8:q∉S)
  (m9:a*q=a'*q'):
  a=a'∧q=q':=by
 have pC:q∣a'*q':=by
  rw[← m9]
  exact WD q a
 rcases hq.dvd_mul.mp pC with lO | iE
 · exact False.elim
    ((NR aR ha' hq f8)
      lO)
 · have abm:=(Z5 hq Kk).mp iE
   subst q'
   exact ⟨Nat.mul_right_cancel hq.pos m9,rfl⟩
lemma Ip
  {S:Finset ℕ} {d d' q q':ℕ}
  (aR:∀ s∈S,s.Prime)
  (hd':d'∣∏ s∈S,s)
  (hq:q.Prime) (Kk:q'.Prime)
  (f8:q∉S)
  (m9:2*d*q=2*d'*q'):
  d=d'∧q=q':=by
 have PS:2*(d*q)=2*(d'*q'):=by
  simpa[X7] using m9
 have jV:d*q=d'*q':=by omega
 exact Az
  aR hd' hq Kk f8 jV
def MU (a d q r :ℕ):OE:=
 (a*q,2*d*r,2*d*r - a*q)
lemma JM
  {S:Finset ℕ} {a a' d d' q q' r r':ℕ}
  (aR:∀ s∈S,s.Prime)
  (ha':a'∣∏ s∈S,s)
  (hd':d'∣∏ s∈S,s)
  (hq:q.Prime) (Kk:q'.Prime)
  (hr :r.Prime) (hr':r'.Prime)
  (Oe:q∉S) (abp:r∉S)
  (Kt:MU a d q r=MU a' d' q' r'):
  a=a'∧d=d'∧q=q'∧r=r':=by
 have iQ:a*q=a'*q':=by
  exact congrArg (fun e:OE=>e.1) Kt
 have jP:2*d*r=2*d'*r':=by
  exact congrArg (fun e:OE=>e.2.1) Kt
 obtain ⟨ach,abm⟩:=Az
  aR ha' hq Kk Oe iQ
 obtain ⟨aiN,aiO⟩:=Ip
  aR hd' hr hr' abp jP
 exact ⟨ach,aiN,abm,aiO⟩
abbrev jL:=(ℕ×ℕ)×(ℕ×ℕ)
def Jj (S:Finset ℕ) (v:jL):Prop:=
 v.1.1∣∏ s∈S,s∧
 v.1.2∣∏ s∈S,s∧
 v.2.1.Prime∧v.2.1∉S∧
 v.2.2.Prime∧v.2.2∉S
def gP (v:jL):OE:=
 MU v.1.1 v.1.2 v.2.1 v.2.2
lemma Rr
  {S:Finset ℕ} (E5:Finset jL)
  (aR:∀ s∈S,s.Prime)
  (z8:∀ v∈E5,Jj S v):
  Ur gP (↑E5:Set jL):=by
 intro v hv w hw Kt
 obtain ⟨_,_,hvq,agN,hvr,agO⟩:=
  z8 v (YD.mp hv)
 obtain ⟨hwa,hwd,hwq,_,hwr,_⟩:=
  z8 w (YD.mp hw)
 obtain ⟨ach,aiN,abm,aiO⟩:=
  JM
   aR hwa hwd hvq hwq hvr hwr agN agO Kt
 exact XQ (XQ ach aiN) (XQ abm aiO)
lemma Qd
  {S:Finset ℕ} (E5:Finset jL)
  (aR:∀ s∈S,s.Prime)
  (z8:∀ v∈E5,Jj S v):
  (E5.image gP).card=E5.card:=by
 exact Finset.card_image_iff.mpr
  (Rr E5 aR z8)
lemma KZ
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  (E5:Finset jL)
  (aR:∀ s∈S,s.Prime)
  (z8:∀ v∈E5,Jj S v)
  (ahP:∀ v∈E5,
    gP v∈yJ S b n J τ ell):
  E5.card≤(yJ S b n J τ ell).card:=by
 rw[← Qd E5 aR z8]
 apply YV
 intro e he
 obtain ⟨v,hv,rfl⟩:=Ze.mp he
 exact ahP v hv
def jW
  (S:Finset ℕ) (b:ℕ→ℕ) (n J:ℕ) (τ ell:ℝ):
  Finset jL:=by
 classical
 let W:=∏ s∈S,s
 exact ((W.divisors.product W.divisors).product
  ((ZM 1 n).product (ZM 1 n))).filter fun v=>
    v.2.1.Prime∧v.2.1∉S∧
    v.2.2.Prime∧v.2.2∉S∧
    L6 S b n τ ell (gP v)∧
    qV S b J (gP v).2.2
lemma vZ
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  {v:jL}
  (hv:v∈jW S b n J τ ell):
  Jj S v:=by
 classical
 obtain ⟨n9,hq,Oe,hr,abp,_⟩:=
  ZB.mp hv
 obtain ⟨wY,_⟩:=ZH.mp n9
 obtain ⟨ha,hd⟩:=ZH.mp wY
 exact ⟨(Zi.mp ha).1,
  (Zi.mp hd).1,hq,Oe,hr,abp⟩
lemma qg
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  {v:jL}
  (hv:v∈jW S b n J τ ell):
  gP v∈yJ S b n J τ ell:=by
 classical
 obtain ⟨n9,hq,_,hr,_,Kt,yP⟩:=
  ZB.mp hv
 obtain ⟨wY,_⟩:=ZH.mp n9
 obtain ⟨ha,hd⟩:=ZH.mp wY
 have hW:0< ∏ s∈S,s:=
  WO (Zi.mp ha).2
 have amn:0<v.1.1:=
  Za (Zi.mp ha).1 hW
 have amp:0<v.1.2:=
  Za (Zi.mp hd).1 hW
 have anK:0< (gP v).1:=by
  exact YW amn hq.pos
 have am7:0< (gP v).2.1:=by
  exact YW (YW (by norm_num) amp) hr.pos
 have am8:0< (gP v).2.2:=Kt.1.pos
 have acL:=Kt.2.2.1
 have alU:=Kt.2.2.2.1
 have am9:=Kt.2.1
 apply ZB.mpr
 refine ⟨ZH.mpr ⟨ZK.mpr ?_,
  ZH.mpr ⟨ZK.mpr ?_,
   ZK.mpr ?_⟩⟩,Kt,yP⟩
 · omega
 · omega
 · omega
lemma Ep
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  (aR:∀ s∈S,s.Prime):
  (jW S b n J τ ell).card≤
    (yJ S b n J τ ell).card:=by
 apply KZ
  (jW S b n J τ ell) aR
 · intro v hv
   exact vZ hv
 · intro v hv
   exact qg hv
def BT : Prop :=
 ∃ c : ℝ, 0 < c∧
  ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
   (∀ s∈S,s.Prime∧3<s∧J<s∧b s % s≠0)→
   0 < τ → 0<ell→τ+ell<1/10→
     ∀ᶠ n : ℕ in Xn,
      c * (((fo S b J).card:ℝ)/
           (((∏ s∈S,s).totient:ℕ):ℝ))*ell*(n:ℝ)^2/
             (ZE n)^3≤
           ((jW S b n J τ ell).card:ℝ)
lemma yQ
  (abq:BT):
  Dv:=by
 obtain ⟨c,hc,abq⟩:=abq
 refine ⟨c,hc,?_⟩
 intro S b J τ ell aR k_ j3 jG
 filter_upwards [abq S b J τ ell aR k_ j3 jG] with n hn
 refine hn.trans ?_
 exact_mod_cast Ep
  (S:=S) (b:=b) (n:=n) (J:=J) (τ:=τ) (ell:=ell)
  (fun s hs=> (aR s hs).1)
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
lemma L7
  {ι:Type*} (F:Finset ι) (u v w:ι→ℝ) (L:ℝ)
  (hL:0≤L)
  (aiP:∀ x∈F,
    (0≤u x∧u x≤L)∧
    (0≤v x∧v x≤L)∧
    (0≤w x∧w x≤L)):
  (∑ x∈F,u x*v x*w x)≤(F.card:ℝ)*L^3:=by
 calc
  (∑ x ∈F,u x*v x*w x)≤∑ _x∈F,L^3:=by
    apply ZP
    intro x hx
    obtain ⟨⟨hu0,hu⟩,⟨hv0,hv⟩,⟨hw0,hw⟩⟩:=aiP x hx
    calc
     u x*v x*w x≤L*L*L:=by gcongr
     _=L^3:=by ring
  _=(F.card:ℝ)*L^3:=by simp
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
lemma OH {S:Finset ℕ}
  {b:ℕ→ℕ} {J p:ℕ}
  (iE:p.Prime) (yP:qV S b J p):
  p∉S:=by
 intro hp
 have pC:p∣∏ s∈S,s:=
  Z6 (fun s:ℕ=>s) hp
 exact (iE.coprime_iff_not_dvd.mp yP.1) pC
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
lemma GO
  {S:Finset ℕ} {b:ℕ→ℕ} {m m':ℕ}
  (pD:m % (∏ s∈S,s)=m' % (∏ s∈S,s)):
  e6 S b m=e6 S b m':=by
 unfold e6
 congr 1
 ext s
 simp only[ZB]
 constructor
 · rintro ⟨hs,R8⟩
   refine ⟨hs,?_⟩
   have pC:s∣∏ t∈S,t:=
    Z6 (fun t:ℕ=>t) hs
   have jI:m % s=m' % s:=by
    calc
     m % s=(m % (∏ t∈S,t)) % s:=
      (YI m pC).symm
     _=(m' % (∏ t∈S,t)) % s:=by rw[pD]
     _=m' % s:=YI m' pC
   change b s % s=m % s at R8
   change b s % s=m' % s
   exact R8.trans jI
 · rintro ⟨hs,R8⟩
   refine ⟨hs,?_⟩
   have pC:s∣∏ t∈S,t:=
    Z6 (fun t:ℕ=>t) hs
   have jI:m % s=m' % s:=by
    calc
     m % s=(m % (∏ t∈S,t)) % s:=
      (YI m pC).symm
     _=(m' % (∏ t∈S,t)) % s:=by rw[pD]
     _=m' % s:=YI m' pC
   change b s % s=m' % s at R8
   change b s % s=m % s
   exact R8.trans jI.symm
lemma EY
  {S:Finset ℕ} {b:ℕ→ℕ} {J r r':ℕ}
  (pD:r % (∏ s∈S,s)=r' % (∏ s∈S,s)):
  qV S b J r↔qV S b J r':=by
 let W:=∏ s∈S,s
 have cI:ZD r W↔ZD r' W:=by
  change ZQ r W=1↔ZQ r' W=1
  have ko:ZQ r W=ZQ (r % W) W:=by
   rw[WG r W,Nat.gcd_rec]
  have kA:ZQ r' W=ZQ (r' % W) W:=by
   rw[WG r' W,Nat.gcd_rec]
  rw[ko,kA]
  change ZQ (r % (∏ s∈S,s)) W=1↔
   ZQ (r' % (∏ s∈S,s)) W=1
  rw[pD]
 constructor
 · rintro ⟨qA,agP⟩
   refine ⟨cI.mp qA,?_⟩
   intro j hj
   have jV : (j*r) % (∏ s∈S,s)=
     (j*r') % (∏ s∈S,s):=by
    calc
     (j * r) % (∏ s∈S,s)=
          (j % (∏ s∈S,s)*(r % (∏ s∈S,s))) %
            (∏ s∈S,s):=Yj j r _
     _ = (j % (∏ s∈S,s)*(r' % (∏ s∈S,s))) %
          (∏ s∈S,s):=by rw[pD]
     _=(j*r') % (∏ s∈S,s):=(Yj j r' _).symm
   rw[← GO jV]
   exact agP j hj
 · rintro ⟨qA,agP⟩
   refine ⟨cI.mpr qA,?_⟩
   intro j hj
   have jV : (j*r) % (∏ s∈S,s)=
     (j*r') % (∏ s∈S,s):=by
    calc
     (j * r) % (∏ s∈S,s)=
          (j % (∏ s∈S,s)*(r % (∏ s∈S,s))) %
            (∏ s∈S,s):=Yj j r _
     _ = (j % (∏ s∈S,s)*(r' % (∏ s∈S,s))) %
          (∏ s∈S,s):=by rw[pD]
     _=(j*r') % (∏ s∈S,s):=(Yj j r' _).symm
   rw[GO jV]
   exact agP j hj
lemma Ru {S:Finset ℕ}
  {b:ℕ→ℕ} {J p:ℕ}
  (aR:∀ s∈S,0<s):
  p % (∏ s∈S,s)∈fo S b J↔
    qV S b J p:=by
 classical
 have jV:0< ∏ s∈S,s:=
  ZL aR
 change p % (∏ s∈S,s)∈
  (ZC (∏ s∈S,s)).filter (qV S b J)↔_
 rw[ZB,ZI]
 have ahQ:=EY
  (S:=S) (b:=b) (J:=J) (r :=p) (r':=p % (∏ s∈S,s))
  (by simp)
 constructor
 · exact fun h=>ahQ.mpr h.2
 · exact fun h=> ⟨Yh p jV,ahQ.mp h⟩
end Erdos689
end
section
namespace Erdos689
lemma Qj (n:ℕ):
  (∏ i∈ZC n,(1 - 1/((i+2:ℕ):ℝ)^2))=
    ((n+2:ℕ):ℝ)/(2*((n+1:ℕ):ℝ)):=by
 induction n with
 | zero=>norm_num
 | succ n ih=>
   rw[Finset.prod_range_succ,ih]
   push_cast
   have h₁:(0:ℝ)< (n:ℝ)+1:=by positivity
   have h₂:(0:ℝ)< (n:ℝ)+2:=by positivity
   have h₃:(0:ℝ)< (n:ℝ)+3:=by positivity
   field_simp
   ring
lemma Oi (n:ℕ):
  (1 /2:ℝ)≤
   ∏ i∈ZC n,(1 - 1/((i+2:ℕ):ℝ)^2):=by
 rw[Qj]
 have gT:(0:ℝ)<2*((n+1:ℕ):ℝ):=by positivity
 apply (Tu gT).mpr
 push_cast
 linarith
lemma wM {j:ℕ} (hj:2≤j):
  (0:ℝ)≤1 - 1/(j:ℝ)^2:=by
 have qU:(2:ℝ)≤j:=by exact_mod_cast hj
 have gT:(0:ℝ)< (j:ℝ)^2:=by positivity
 apply sub_nonneg.mpr
 apply (Y4 gT).mpr
 nlinarith
lemma EZ (T:Finset ℕ)
  (qC:∀ j∈T,2≤j):
  (1/2:ℝ)≤∏ j∈T,(1 - 1/(j:ℝ)^2):=by
 let N:=T.sup id+1
 have qZ:T⊆ZJ 2 N:=by
  intro j hj
  apply Zv.mpr
  refine ⟨qC j hj,?_⟩
  have adA:j≤T.sup id:=Finset.le_sup (f:=id) hj
  dsimp[N]
  omega
 have MW:(1/2:ℝ)≤
   ∏ j∈ZJ 2 N,(1 - 1/(j:ℝ)^2):=by
  rw[Finset.prod_Ico_eq_prod_range]
  simpa[Vf] using Oi (N - 2)
 apply MW.trans
 apply Finset.prod_le_prod_of_subset_of_le_one qZ
 · intro j hj
   exact wM (Zv.mp hj).1
 · intro j _ _
   exact sub_le_self _ (by positivity)
lemma qB {p:ℕ}
  (iE:p.Prime) (qC:3<p):
  p=2*(p/2)+1∧2≤p/2:=by
 have vh:=iE.eq_two_or_odd.resolve_left (by omega)
 have GQ:=WB p 2
 omega
lemma yT {p:ℕ}
  (iE:p.Prime) (qC:3<p):
  1 - 1/((p/2:ℕ):ℝ)^2≤
   1 - 3/((p:ℝ) - 1)^2:=by
 obtain ⟨BU,aop⟩:=qB iE qC
 have qU:(p:ℝ) - 1=2*((p/2:ℕ):ℝ):=by
  have oZ:(p:ℝ)=2*((p/2:ℕ):ℝ)+1:=by
   exact_mod_cast BU
  linarith
 rw[qU]
 have gT:(0:ℝ)< ((p/2:ℕ):ℝ):=by
  exact_mod_cast (by omega:0<p/2)
 field_simp
 nlinarith
lemma OY (S:Finset ℕ)
  (aR:∀ s∈S,s.Prime∧3<s):
  (1 /2:ℝ)≤
   ∏ s∈S,(1 - 3/((s:ℝ) - 1)^2):=by
 classical
 let T:=S.image fun s=>s /2
 have aiQ:∀ j∈T,2≤j:=by
  intro j hj
  obtain ⟨s,hs,rfl⟩:=Ze.mp hj
  exact (qB (aR s hs).1 (aR s hs).2).2
 have Qk:Ur (fun s:ℕ=>s /2) ↑S:=by
  intro p hp q hq m9
  change p/2=q/2 at m9
  have aoq:=(qB
   (aR p hp).1 (aR p hp).2).1
  have aor :=(qB
   (aR q hq).1 (aR q hq).2).1
  omega
 have O5:
   (∏ s∈S,(1 - 1/((s /2:ℕ):ℝ)^2))≤
     ∏ s∈S,(1 - 3/((s:ℝ) - 1)^2):=by
  apply U7
  · intro s hs
    exact wM
     (qB (aR s hs).1 (aR s hs).2).2
  · intro s hs
    exact yT
     (aR s hs).1 (aR s hs).2
 calc
  (1 /2:ℝ)≤∏ j∈T,(1 - 1/(j:ℝ)^2):=
   EZ T aiQ
  _ =∏ s∈S,(1 - 1/((s /2:ℕ):ℝ)^2):=
   VG Qk
  _≤∏ s∈S,(1 - 3/((s:ℝ) - 1)^2):= O5
def jD (s:ℕ) (l7:Bool):ℝ:=
 if l7 then
  1 - 2/((s:ℝ) - 1)^2
 else
  1 - 3/((s:ℝ) - 1)^2
lemma Iq (s:ℕ) (l7:Bool):
  1 - 3/((s:ℝ) - 1)^2≤
   jD s l7:=by
 cases l7 with
 | false=>simp[jD]
 | true=>
   change 1 - 3/((s:ℝ) - 1)^2≤
    1 - 2/((s:ℝ) - 1)^2
   have r8:(0:ℝ)≤1/((s:ℝ) - 1)^2:=by positivity
   calc
    1 - 3/((s:ℝ) - 1)^2=
     1 - 3*(1/((s:ℝ) - 1)^2):=by ring
    _≤1 - 2*(1/((s:ℝ) - 1)^2):=by nlinarith
    _=1 - 2/((s:ℝ) - 1)^2:=by ring
lemma L8 (S:Finset ℕ)
  (aR:∀ s∈S,s.Prime∧3<s)
  (l7:ℕ→Bool):
  (1 /2:ℝ)≤
   ∏ s∈S,jD s (l7 s):=by
 apply (OY S aR).trans
 apply U7
 · intro s hs
   have O5:=yT
    (aR s hs).1 (aR s hs).2
   exact (wM
    (qB (aR s hs).1 (aR s hs).2).2).trans
    O5
 · intro s _
   exact Iq s (l7 s)
lemma Oj {ι:Type*}
  (R:Finset ι) (S:Finset ℕ)
  (aR:∀ s∈S,s.Prime∧3<s)
  (l7:ι→ℕ→Bool):
  (R.card:ℝ)/2≤
   ∑ r∈R,∏ s∈S,jD s (l7 r s):=by
 calc
  (R.card:ℝ)/2=∑ _r∈R,(1/2:ℝ):=by
   simp[div_eq_mul_inv]
  _ ≤∑ r∈R,∏ s∈S,jD s (l7 r s):=by
   apply ZP
   intro r _
   exact L8 S aR (l7 r)
lemma N7 {ι:Type*}
  (R:Finset ι) (S:Finset ℕ)
  (aR:∀ s∈S,s.Prime∧3<s)
  (l7:ι→ℕ→Bool):
  ((R.card:ℝ)/(∏ s∈S,((s:ℝ) - 1)))/2≤
    ∑ r∈R,∏ s∈S,
     jD s (l7 r s)/((s:ℝ) - 1):=by
 have bR:(0:ℝ)< ∏ s∈S,((s:ℝ) - 1):=by
  apply ZL
  intro s hs
  have qC:(3:ℝ)<s:=by exact_mod_cast (aR s hs).2
  linarith
 have vW:= Oj R S aR l7
 calc
  ((R.card:ℝ)/(∏ s∈S,((s:ℝ) - 1)))/2=
    ((R.card:ℝ)/2)/(∏ s∈S,((s:ℝ) - 1)):=by ring
  _ ≤ (∑ r∈R,∏ s∈S,jD s (l7 r s))/
     (∏ s∈S,((s:ℝ) - 1)):=
    (div_le_div_iff_of_pos_right bR).mpr vW
  _ = ∑ r∈R,∏ s∈S,
     jD s (l7 r s)/((s:ℝ) - 1):=by
    simp_rw[UH]
    rw[Yt]
lemma QJ (S:Finset ℕ)
  (aR:∀ s∈S,s.Prime):
  (∏ s∈S,s).totient=∏ s∈S,(s - 1):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert p T adB ih=>
   have hp:p.Prime:=aR p (by simp)
   have aeJ:∀ s∈T,s.Prime:=by
    intro s hs
    exact aR s (by simp[hs])
   have ajQ:¬ p∣∏ s∈T,s:=by
    intro pC
    obtain ⟨s,hs,Ob⟩:=
     (hp.prime.dvd_finsetProd_iff (fun s:ℕ=>s)).mp pC
    have m9:=(Z5 hp (aeJ s hs)).mp Ob
    exact adB (by simpa[m9] using hs)
   have cI:p.Coprime (∏ s∈T,s):=
    hp.coprime_iff_not_dvd.mpr ajQ
   rw [TJ adB,WA cI,
    Xq hp,TJ adB,ih aeJ]
lemma v5 (S:Finset ℕ)
  (aR:∀ s∈S,s.Prime):
  (((∏ s∈S,s).totient:ℕ):ℝ)=
    ∏ s∈S,((s:ℝ) - 1):=by
 rw[QJ S aR]
 push_cast
 apply YM rfl
 intro s hs
 simpa using Y0 (R:=ℝ) (aR s hs).one_le
lemma N8 {ι:Type*}
  (R:Finset ι) (S:Finset ℕ)
  (aR:∀ s∈S,s.Prime∧3<s)
  (l7:ι→ℕ→Bool):
  ((R.card:ℝ)/
    (((∏ s∈S,s).totient:ℕ):ℝ))/2≤
    ∑ r∈R,∏ s∈S,
      jD s (l7 r s)/((s:ℝ) - 1):=by
 rw[v5 S (fun s hs=> (aR s hs).1)]
 exact N7 R S aR l7
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
def gX
  (v:jL):ℝ:=
 ArithmeticFunction.vonMangoldt v.2.1*
  ZA v.2.2*
   ZA (gP v).2.2
def mJ
  (S:Finset ℕ) (b:ℕ→ℕ) (n J:ℕ) (τ ell:ℝ):ℝ:=
 ∑ v∈jW S b n J τ ell,
  gX v
lemma r9
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  {v:jL}
  (hv:v∈jW S b n J τ ell):
  v.2.1.Prime∧v.2.1≤n∧
    v.2.2.Prime∧v.2.2≤n∧
    (gP v).2.2.Prime∧
      (gP v).2.2≤n:=by
 classical
 have z8:=vZ hv
 obtain ⟨_,_,hq,_,hr,_⟩:=z8
 have n9:=(ZB.mp hv).1
 have Ql:=(ZH.mp n9).2
 obtain ⟨ajR,ajS⟩:=ZH.mp Ql
 have hqn:v.2.1≤n:=(ZK.mp ajR).2
 have hrn:v.2.2≤n:=(ZK.mp ajS).2
 have Kt:=qg hv
 obtain ⟨ab1,acn⟩:=ZB.mp Kt
 obtain ⟨_,o3⟩:=ZH.mp ab1
 obtain ⟨_,afM⟩:=ZH.mp o3
 have ajT:(gP v).2.2≤n:=
  (ZK.mp afM).2
 exact ⟨hq,hqn,hr,hrn,acn.1.1,ajT⟩
lemma Jm
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  {v:jL}
  (hv:v∈jW S b n J τ ell):
  gX v =
    ZE (v.2.1:ℝ)*ZE (v.2.2:ℝ)*
     ZE ((gP v).2.2:ℝ):=by
 obtain ⟨hq,_,hr,_,hp,_⟩:=r9 hv
 unfold gX
 rw [Y7 hq,
  Y7 hr,
  Y7 hp]
lemma MY
  {S:Finset ℕ} {b:ℕ→ℕ} {n J:ℕ} {τ ell:ℝ}
  {v:jL}
  (hv:v∈jW S b n J τ ell):
  (0 ≤ZE (v.2.1:ℝ)∧
    ZE (v.2.1:ℝ)≤ZE (n:ℝ))∧
  (0 ≤ZE (v.2.2:ℝ)∧
    ZE (v.2.2:ℝ)≤ZE (n:ℝ))∧
  (0 ≤ZE ((gP v).2.2:ℝ)∧
    ZE ((gP v).2.2:ℝ)≤ZE (n:ℝ)):=by
 obtain ⟨hq,hqn,hr,hrn,hp,hpn⟩:=
  r9 hv
 constructor
 · constructor
   · exact XP (by exact_mod_cast hq.one_le)
   · exact YP (by exact_mod_cast hq.pos)
      (by exact_mod_cast hqn)
 constructor
 · constructor
   · exact XP (by exact_mod_cast hr.one_le)
   · exact YP (by exact_mod_cast hr.pos)
      (by exact_mod_cast hrn)
 constructor
 · exact XP (by exact_mod_cast hp.one_le)
 · exact YP (by exact_mod_cast hp.pos)
    (by exact_mod_cast hpn)
lemma C7
  (S:Finset ℕ) (b:ℕ→ℕ) (n J:ℕ) (τ ell:ℝ)
  (hn:2≤n):
  mJ S b n J τ ell≤
   ((jW S b n J τ ell).card:ℝ)*
     (ZE (n:ℝ))^3:=by
 let F:=jW S b n J τ ell
 have JN:0≤ZE (n:ℝ):=
  XP (by exact_mod_cast (by omega:1≤n))
 have oP:=L7 F
  (fun v:jL=>ZE (v.2.1:ℝ))
  (fun v:jL=>ZE (v.2.2:ℝ))
  (fun v:jL=>
   ZE ((gP v).2.2:ℝ))
  (ZE (n:ℝ)) JN
  (fun v hv=>MY hv)
 unfold mJ
 change (∑ v∈F,gX v)≤_
 calc
  (∑ v ∈ F,gX v)=
     ∑ v ∈F,
      ZE (v.2.1:ℝ)*ZE (v.2.2:ℝ)*
       ZE ((gP v).2.2:ℝ):=by
    apply ZG rfl
    intro v hv
    exact Jm hv
  _≤_:= oP
def pG : Prop:=
 ∃ c : ℝ, 0 <c∧
  ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
   (∀ s∈S,s.Prime∧3<s∧J<s∧b s % s≠0)→
   0 < τ →0<ell→τ+ell<1/10→
     ∀ᶠ n :ℕ in atTop,
      c *(((fo S b J).card:ℝ)/
           (((∏ s∈S,s).totient:ℕ):ℝ))*ell*(n:ℝ)^2≤
           mJ S b n J τ ell
lemma F6
  (Ra:pG):
  BT:=by
 obtain ⟨c,hc,Ra⟩:=Ra
 refine ⟨c,hc,?_⟩
 intro S b J τ ell aR k_ j3 jG
 filter_upwards [Ra S b J τ ell aR k_ j3 jG,
  eventually_ge_atTop 2] with n hn qC
 have JN:0<ZE (n:ℝ):=
  Wg (by exact_mod_cast (by omega:1<n))
 apply (Y4 (pow_pos JN 3)).2
 exact hn.trans
  (C7
    S b n J τ ell qC)
lemma xB
  (Ra:pG):
  Dv:=
 yQ
  (F6 Ra)
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
def jQ
  (S:Finset ℕ) (b:ℕ→ℕ) (n J:ℕ) (τ ell:ℝ)
  (r :ℕ):ℝ:=
 ∑ v∈jW S b n J τ ell,
  if (gP v).2.2 % (∏ s∈S,s)=r
  then gX v
  else 0
lemma Ls
  (S:Finset ℕ) (b:ℕ→ℕ) (n J:ℕ) (τ ell:ℝ)
  (aR:∀ s∈S,s.Prime):
  (∑ r ∈fo S b J,
    jQ S b n J τ ell r)=
     mJ S b n J τ ell:=by
 classical
 unfold jQ mJ
 rw[YB]
 apply ZG rfl
 intro v hv
 have Kt:=qg hv
 have yP:=(ZB.mp Kt).2.2
 have nU:
   (gP v).2.2 % (∏ s∈S,s)∈
       fo S b J:=
  (Ru
    (fun s hs=> (aR s hs).pos)).mpr yP
 rw[Finset.sum_ite_eq]
 simp[nU]
def pL
  (b:ℕ→ℕ) (r s:ℕ):Bool:=
 decide ((2*r) % s=b s % s∨(2*r+b s) % s=0)
def d7
  (S:Finset ℕ) (b:ℕ→ℕ) (r :ℕ):ℝ:=
 ∏ s ∈S,
  jD s (pL b r s)/
   ((s:ℝ) - 1)
lemma N9
  {s:ℕ} (hs:3<s) (l7:Bool):
  0<jD s l7:=by
 have qC:(4:ℝ)≤ s:=by exact_mod_cast (by omega:4≤ s)
 have n9:0< (s:ℝ) - 1:=by linarith
 have bR:0< ((s:ℝ) - 1)^2:=by positivity
 have aeV:(3:ℝ)< ((s:ℝ) - 1)^2:=by nlinarith
 have aiR:(0:ℝ)<1 - 3/((s:ℝ) - 1)^2:=by
  exact sub_pos.mpr ((Ve bR).mpr aeV)
 exact aiR.trans_le (Iq s l7)
lemma wN
  (S:Finset ℕ) (b:ℕ→ℕ) (r :ℕ)
  (aR:∀ s∈S,3<s):
  0<d7 S b r :=by
 unfold d7
 apply ZL
 intro s hs
 have qC:(3:ℝ)<s:=by exact_mod_cast aR s hs
 exact div_pos
  (N9
    (aR s hs) (pL b r s))
  (by linarith)
lemma NU
  (S:Finset ℕ) (b:ℕ→ℕ) (J:ℕ)
  (aR:∀ s∈S,s.Prime∧3<s):
  (((fo S b J).card:ℝ)/
    (((∏ s∈S,s).totient:ℕ):ℝ))/2≤
      ∑ r∈fo S b J,
       d7 S b r :=by
 exact N8
  (fo S b J) S aR
    (fun r s=>pL b r s)
def qw : Prop :=
 ∃ c : ℝ, 0 < c∧
  ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
   (∀ s∈S,s.Prime∧3<s∧J<s∧b s % s≠0)→
   0 < τ → 0<ell→τ+ell<1/10→
     ∀ᶠ n : ℕ in Xn,
      ∀ r ∈fo S b J,
           c *d7 S b r*ell*(n:ℝ)^2≤
            jQ S b n J τ ell r
lemma zU
  (sw:qw):
  pG:=by
 obtain ⟨c,hc,sw⟩:=sw
 refine ⟨c /2,by positivity,?_⟩
 intro S b J τ ell aR k_ j3 jG
 have aaD:∀ s∈S,s.Prime:= fun s hs=> (aR s hs).1
 have qC:∀ s∈S,s.Prime∧3<s:=
  fun s hs=> ⟨(aR s hs).1,(aR s hs).2.1⟩
 filter_upwards [sw S b J τ ell aR k_ j3 jG] with n hn
 have Ol:=NU S b J qC
 have vW :
   (∑ r ∈ fo S b J,
       c * d7 S b r*ell*(n:ℝ)^2)≤
        ∑ r∈fo S b J,
         jQ S b n J τ ell r :=by
  apply ZP
  intro r hr
  exact hn r hr
 calc
  c / 2 *(((fo S b J).card:ℝ)/
       (((∏ s∈S,s).totient:ℕ):ℝ))*ell*(n:ℝ)^2=
   c * ((((fo S b J).card:ℝ)/
       (((∏ s∈S,s).totient:ℕ):ℝ))/2)*ell*
         (n:ℝ)^2:=by ring
  _ ≤ c *(∑ r∈fo S b J,
        d7 S b r)*ell*(n:ℝ)^2:=by
   gcongr
  _ = ∑ r∈fo S b J,
        c*d7 S b r*ell*(n:ℝ)^2:=by
   rw[Zk,Z1,Z1]
  _ ≤ ∑ r∈fo S b J,
        jQ S b n J τ ell r :=vW
  _ =mJ S b n J τ ell:=
   Ls S b n J τ ell aaD
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def Iw (n:ℕ):Finset ℕ:=
 (ZS 0 n).filter fun m=>
   ¬ m.Prime∧ZA m≠0
lemma Pv (n:ℕ):
  ((Iw n).card:ℝ)≤
    (YZ n:ℝ)*(Yo 2 n+1):=by
 exact GoldbachChain.MinorArc.aaq n
def s9
  (v:ℕ×(ℕ×ℕ)):ℝ:=
 ArithmeticFunction.vonMangoldt v.1*
  ZA v.2.1*
   ZA v.2.2
def dW (n:ℕ):ℝ:=
 3 *(n:ℝ)*(YZ n:ℝ)*
  ((Yo 2 n:ℝ)+1)*(ZE (n:ℝ))^3
lemma F7 :
  Tendsto (fun n:ℕ=>dW n/(n:ℝ)^2)
   atTop (nhds 0):=by
 have adC:(0:ℝ)<ZE 2:=Wg (by norm_num)
 have amq :
   Tendsto
    (fun n:ℕ=>
     ZE (n:ℝ)^4/(n:ℝ)^(1/2:ℝ))
    atTop (nhds 0):=by
  have qU:=
   (isLittleO_log_rpow_rpow_atTop 4
     (by norm_num:0< (1/2:ℝ))).tendsto_div_nhds_zero
  have anL:=qU.comp (YA (R:=ℝ))
  simpa[U8,Yv] using anL
 have jO :
   Tendsto
    (fun n:ℕ=>
     (6 /ZE 2)*
       (ZE (n:ℝ)^4/(n:ℝ)^(1/2:ℝ)))
    atTop (nhds 0):=by
  simpa using amq.const_mul (6/ZE 2)
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
  tendsto_const_nhds jO ?_ ?_
 · filter_upwards [eventually_ge_atTop 2] with n hn
   unfold dW
   positivity
 · filter_upwards [eventually_ge_atTop 2] with n hn
   have Qm:(0:ℝ)< (n:ℝ):=by
    exact_mod_cast (by omega:0<n)
   have amr :(1:ℝ)≤(n:ℝ):=by
    exact_mod_cast (by omega:1≤n)
   have JN:(0:ℝ)<ZE (n:ℝ):=
    Wg (by exact_mod_cast (by omega:1<n))
   have aaR:ZE (2:ℝ)≤ZE (n:ℝ):=
    YP (by norm_num) (by exact_mod_cast hn)
   have adD:=TU n 2
   simp only[Real.logb,Nat.cast_ofNat]at adD
   have ajU:(1:ℝ)≤ZE (n:ℝ)/ZE 2:=
    (Tu adC).mpr (by simpa using aaR)
   have ajV:
     (Yo 2 n:ℝ)+1≤
      2*(ZE (n:ℝ)/ZE 2):=by
    linarith
   have ams:(YZ n:ℝ)≤(n:ℝ)^(1/2:ℝ):=by
    rw[← T9]
    exact UC
   have aco:0< (n:ℝ)^(1/2:ℝ):=by positivity
   have aeW:
     (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ)=n:=by
    rw[← Real.rpow_add Qm]
    norm_num
   have Qn:
     (n :ℝ)^(1/2:ℝ)/(n:ℝ)=
      1/(n:ℝ)^(1/2:ℝ):=by
    apply (Wj Qm.ne' aco.ne').mpr
    simpa using aeW
   unfold dW
   calc
    (3 * (n:ℝ)*(YZ n:ℝ)*
       ((Yo 2 n:ℝ)+1)*(ZE (n:ℝ))^3)/
       (n:ℝ)^2≤
      (3 * (n:ℝ)*(n:ℝ)^(1/2:ℝ)*
        (2 *(ZE (n:ℝ)/ZE 2))*
          (ZE (n:ℝ))^3)/(n:ℝ)^2:=by
        gcongr
    _ = (6/ZE 2)*(ZE (n:ℝ))^4*
      ((n:ℝ)^(1/2:ℝ)/(n:ℝ)):=by
      field_simp; ring
    _ = (6/ZE 2)*
      (ZE (n:ℝ)^4/(n:ℝ)^(1/2:ℝ)):=by
      rw[Qn]
      ring
def AG
  (bC dS d8 dV a d:ℕ)
  (eD d9 g3 gC i6 g6:ℕ)
  (aP:ℤ) (β:ℝ):ℂ:=
 aO
   ((ZJ eD d9).filter
     fun n=>n % bC=dS)
   (fun n=> ((ZA n:ℝ):ℂ))
   1 ((aP:ℝ)/bC+β)*
  aO
   ((ZJ g3 gC).filter
     fun n=>n % bC=d8)
   (fun n=> ((ZA n:ℝ):ℂ))
   (a:ℤ) ((aP:ℝ)/bC+β)*
  aO
   ((ZJ i6 g6).filter
     fun n=>n % bC=dV)
   (fun n=> ((ZA n:ℝ):ℂ))
   (-2*(d:ℤ)) ((aP:ℝ)/bC+β)
def iW
  (c C:ℝ) (N bC dS d8 dV a d:ℕ)
  (eD d9 g3 gC i6 g6:ℕ)
  (aP:ℤ) (β:ℝ):ℝ:=
 let OC:=e5
  eD d9 bC dS 1 aP β
 let PW:=e5
  g3 gC bC d8 (a:ℤ) aP β
 let OD:=e5
  i6 g6 bC dV
   (-2*(d:ℤ)) aP β
 let aaT:=2*e4 c C N 1 β
 let Q9:=2*e4 c C N (a:ℤ) β
 let MS:=
  2*e4 c C N (-2*(d:ℤ)) β
 aaT *(‖PW‖ +Q9)*
   (‖OD‖ +MS)+
  ‖OC‖ *Q9*(‖OD‖ +MS)+
  ‖OC‖ * ‖PW‖ *MS
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma rH
  (lower upper bC residue:ℕ)
  (b7 aP:ℤ) (β:ℝ)
  (f7:0<bC):
  ‖e5
   lower upper bC residue b7 aP β‖ ≤
   ((ZJ lower upper).card:ℝ):=by
 have QW:0<bC.totient:=Y9.mpr f7
 have vk: ‖(1/(bC.totient:ℂ))‖ ≤(1:ℝ):=by
  rw[norm_div,norm_one,UZ]
  exact (UR (by exact_mod_cast QW)).mpr (by
   exact_mod_cast QW)
 unfold e5
 rw[YN,GoldbachChain.Nl,one_mul,YN]
 calc
  ‖(1 / (bC.totient:ℂ))‖ *
    ‖aO (ZJ lower upper)
     (fun _=>1) b7 β‖ ≤
   1 * ‖aO (ZJ lower upper)
    (fun _=>1) b7 β‖ :=by gcongr
  _= ‖aO (ZJ lower upper)
   (fun _=>1) b7 β‖ := one_mul _
  _ ≤∑ n∈ZJ lower upper,
   ‖(1:ℂ)*GoldbachChain.e ((b7:ℝ)*n*β)‖ :=
   norm_sum_le _ _
  _ =((ZJ lower upper).card:ℝ):=by
   simp[GoldbachChain.Nl]
lemma NV
  (c C:ℝ) (hC:0≤C)
  (n bC dS d8 dV a d:ℕ)
  (f7:0<bC)
  (eD d9 g3 gC i6 g6:ℕ)
  (rD:d9≤n)
  (s8:gC≤n)
  (rE:g6≤n)
  (aP:ℤ) (β E:ℝ)
  (hE:0≤E)
  (nO:2*e4 c C n 1 β≤E)
  (iQ:2*e4 c C n (a:ℤ) β≤E)
  (jP:
    2*e4 c C n (-2*(d:ℤ)) β≤E):
  iW
     c C n bC dS d8 dV a d
     eD d9 g3 gC
     i6 g6 aP β≤
    3*E*((n:ℝ)+E)^2:=by
 have alV:
   ‖e5
    eD d9 bC dS 1 aP β‖ ≤
    (n:ℝ):=by
  calc
   _ ≤ ((ZJ eD d9).card:ℝ):=
    rH
     eD d9 bC dS 1 aP β f7
   _ ≤ (n:ℝ):=by
    exact_mod_cast (show (ZJ eD d9).card≤n by
     simpa using (UG d9 eD).trans rD)
 have amt:
   ‖e5
    g3 gC bC d8 (a:ℤ) aP β‖ ≤
    (n:ℝ):=by
  calc
   _ ≤ ((ZJ g3 gC).card:ℝ):=
    rH
     g3 gC bC d8 (a:ℤ) aP β f7
   _ ≤ (n:ℝ):=by
    exact_mod_cast (show (ZJ g3 gC).card≤n by
     simpa using (UG gC g3).trans s8)
 have alW :
   ‖e5
    i6 g6 bC dV
     (-2*(d:ℤ)) aP β‖ ≤(n:ℝ):=by
  calc
   _ ≤ ((ZJ i6 g6).card:ℝ):=
    rH
     i6 g6 bC dV
     (-2*(d:ℤ)) aP β f7
   _ ≤ (n:ℝ):=by
    exact_mod_cast (show (ZJ i6 g6).card≤n by
     simpa using (UG g6 i6).trans rE)
 have adG (b7:ℤ):
   0≤2*e4 c C n b7 β:=by
  unfold e4
  positivity
 have alb:=adG 1
 have alX:=adG (a:ℤ)
 have ald:=adG (-2*(d:ℤ))
 have hnE:(n:ℝ)≤(n:ℝ)+E:=by linarith
 dsimp[iW]
 calc
  _ ≤ E*((n:ℝ)+E)*((n:ℝ)+E)+
    (n:ℝ)*E*((n:ℝ)+E)+
    (n:ℝ)*(n:ℝ)*E:=by
   gcongr
  _ ≤ E * ((n:ℝ)+E)*((n:ℝ)+E)+
    E*((n:ℝ)+E)*((n:ℝ)+E)+
    E*((n:ℝ)+E)*((n:ℝ)+E):=by
   have abR:
     (n :ℝ)*E*((n:ℝ)+E)≤
      E*((n:ℝ)+E)*((n:ℝ)+E):=by
    calc
     (n :ℝ)*E*((n:ℝ)+E)=
      E*(n:ℝ)*((n:ℝ)+E):=by ring
     _≤E*((n:ℝ)+E)*((n:ℝ)+E):=by gcongr
   have ajF:
     (n :ℝ)*(n:ℝ)*E≤
      E*((n:ℝ)+E)*((n:ℝ)+E):=by
    calc
     (n:ℝ)*(n:ℝ)*E=E*(n:ℝ)*(n:ℝ):=by ring
     _≤E*((n:ℝ)+E)*((n:ℝ)+E):=by gcongr
   linarith
  _=3*E*((n:ℝ)+E)^2:=by ring
end Erdos689
end
section
open Finset MeasureTheory
namespace Erdos689
def sD (x b:ℕ):ℕ:=
 (b - x % b) % b
lemma QK
  (x b:ℕ) (hb:0<b):
  sD x b<b:=by
 exact Yh _ hb
lemma Qo
  (x b:ℕ) (hb:0<b):
  b∣x+sD x b:=by
 have anM:x % b<b:=Yh x hb
 by_cases iO:x % b=0
 · rw[XJ,XK]
   simp[sD,iO]
 · have adx:0<x % b:=WO iO
   have aaO:b - x % b<b:=Nat.sub_lt hb adx
   have vW:x % b+(b - x % b)=b:=by omega
   rw[XJ,XK]
   simp[sD,Zo aaO,vW]
lemma MG
  (a b g3 gC eD d9
    z9 Aa:ℕ)
  (hb:0<b)
  (nO:eD ≤d9)
  (dK : ∀ q∈ZJ g3 gC,
    ∀ p ∈ZJ eD d9,
     b ∣a*q+p→
      (a*q+p)/b∈ZJ z9 Aa):
  (gC - g3)*((d9 - eD)/b)≤
    (dN
      (ZJ g3 gC)
      (ZJ z9 Aa)
      (ZJ eD d9) a b).card:=by
 classical
 let L:ℕ:=d9 - eD
 let aeX:ℕ→ℕ:= fun q=>
  sD (a*q+eD) b
 let jc:ℕ→ℕ→ℕ:= fun q k=>eD +aeX q+b*k
 let center :ℕ→ℕ→ℕ:= fun q k=> (a*q+jc q k)/b
 let acM:ℕ×ℕ→ℕ×(ℕ×ℕ):= fun v=>
  (v.1,(center v.1 v.2,jc v.1 v.2))
 let ahR:Finset (ℕ×ℕ):=
  (ZJ g3 gC).product (ZC (L/b))
 have Qk:Ut acM:=by
  rintro ⟨q,k⟩ ⟨q',k'⟩ m9
  have ko:q=q':=by
   simpa[acM] using
    congrArg (fun z:ℕ×(ℕ×ℕ)=>z.1) m9
  subst q'
  have ajF:jc q k=jc q k':=by
   simpa[acM] using
    congrArg (fun z:ℕ×(ℕ×ℕ)=>z.2.2) m9
  have ahS:b*k=b*k':=by
   dsimp[jc]at ajF
   omega
  have kA:k=k':=Nat.mul_left_cancel hb ahS
  exact XQ rfl kA
 have qZ:ahR.image acM⊆
   dN
    (ZJ g3 gC)
    (ZJ z9 Aa)
    (ZJ eD d9) a b:=by
  intro z hz
  obtain ⟨v,hv,rfl⟩:=Ze.mp hz
  have agj:=ZH.mp hv
  have iQ:v.1∈ZJ g3 gC:=agj.1
  have hk:v.2<L/b:=ZI.mp agj.2
  have aod:aeX v.1<b:=
   QK (a*v.1+eD) b hb
  have RH:(v.2+1)*b≤L:=
   (Zt hb).mp (Nat.succ_le_of_lt hk)
  have ab4:jc v.1 v.2∈
    ZJ eD d9:=by
   rw[Zv]
   constructor
   · dsimp[jc]
     omega
   · dsimp[jc,L]at RH⊢
     have aaE:eD +(d9 - eD)=d9:=by
      omega
     nlinarith
  have n9:b∣a*v.1+eD +aeX v.1:=
   Qo (a*v.1+eD) b hb
  have RK:b∣a*v.1+jc v.1 v.2:=by
   simpa[jc,Nat.add_assoc] using
    dvd_add n9 (dvd_mul_right b v.2)
  have R9:center v.1 v.2∈
    ZJ z9 Aa:=
   dK v.1 iQ (jc v.1 v.2) ab4 RK
  have BK:a*v.1+jc v.1 v.2=
    b*center v.1 v.2:=by
   dsimp[center]
   exact (Zb RK).symm
  change (v.1,(center v.1 v.2,jc v.1 v.2))∈
   dN
    (ZJ g3 gC)
    (ZJ z9 Aa)
    (ZJ eD d9) a b
  apply ZB.mpr
  refine ⟨?_,BK⟩
  exact ZH.mpr
   ⟨iQ,ZH.mpr ⟨R9,ab4⟩⟩
 have u9:=YV qZ
 rw[VY _ Qk]at u9
 simpa[ahR,L,Wq] using u9
lemma L9
  (L b:ℕ) (hb:0<b) (hL:2*b≤L):
  (L:ℝ)/(2*b:ℝ)≤(L/b:ℕ):=by
 have anM:L % b<b:=Yh L hb
 have aaF:b*(L/b)+L % b=L:=
  SZ L b
 have ale:L≤2*(b*(L/b)):=by
  omega
 have qU:(L:ℝ)≤2*((b:ℝ)*(L/b:ℕ)):=by
  exact_mod_cast ale
 have bR:(0:ℝ)<2*b:=by positivity
 apply (Y4 bR).mpr
 nlinarith
lemma JO
  (a b g3 gC eD d9
    z9 Aa:ℕ)
  (hb:0<b)
  (nO:eD ≤d9)
  (Rb:2*b≤d9 - eD)
  (dK : ∀ q∈ZJ g3 gC,
    ∀ p ∈ZJ eD d9,
     b ∣a*q+p→
      (a*q+p)/b∈ZJ z9 Aa):
  ((gC - g3:ℕ):ℝ)*
     (((d9 - eD:ℕ):ℝ)/(2*b:ℝ))≤
    ((dN
      (ZJ g3 gC)
      (ZJ z9 Aa)
      (ZJ eD d9) a b).card:ℝ):=by
 have Nq:=L9
  (d9 - eD) b hb Rb
 have u9:=MG
  a b g3 gC eD d9
  z9 Aa hb nO dK
 have Rd:
   ((gC - g3:ℕ):ℝ)*
     (((d9 - eD)/b:ℕ):ℝ)≤
   ((dN
     (ZJ g3 gC)
     (ZJ z9 Aa)
     (ZJ eD d9) a b).card:ℝ):=by
  exact_mod_cast u9
 exact le_trans (mul_le_mul_of_nonneg_left Nq (by positivity)) Rd
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma JP
  (bC P Q:ℕ) (f:ℝ→ℂ) (hf:Continuous f):
  (∫ α in ZR (0:ℝ) 1,f α)=
    (∫ α in ZR (0:ℝ) 1 \
      gR bC P Q,f α)+
    (∫ α in gR bC P Q,f α):=by
 have F5:MeasurableSet (gR bC P Q):=
  vY bC P Q
 have qZ:
   gR bC P Q⊆ZR (0:ℝ) 1:=
  Zu
 have O6:IntegrableOn f (ZR (0:ℝ) 1) volume:=
  hf.integrableOn_Ioc
 have acN:=setIntegral_sdiff F5 O6 qZ
 exact (eq_sub_iff_add_eq.mp acN).symm
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def c8 (n:ℕ):ℕ:=
 ZU (ZE (n:ℝ))
def aE (n:ℕ):ℕ:=
 c8 n^12
lemma jq:
  Tendsto c8 atTop atTop:=by
 unfold c8
 exact tendsto_nat_floor_atTop.comp
  (Uv.comp YA)
lemma g9:
  Tendsto aE atTop atTop:=by
 apply tendsto_atTop.2
 intro b
 filter_upwards [(tendsto_atTop.1 jq
  (max b 1))] with n hn
 have n9:b≤ c8 n:=le_trans (le_max_left _ _) hn
 have m_:1≤ c8 n:=le_trans (le_max_right _ _) hn
 unfold aE
 exact n9.trans (Sa (by norm_num) _)
lemma yW (n:ℕ):
  (aE n:ℝ)≤ZE (n:ℝ)^12:=by
 have JN:0≤ZE (n:ℝ):=Zz n
 have Nq:(c8 n:ℝ)≤ZE (n:ℝ):=
  Vg JN
 unfold aE
 push_cast
 exact pow_le_pow_left₀ (Yc _) Nq 12
lemma BX
  (M:ℕ):
  ∀ᶠ n :ℕ in atTop,
   (M :ℝ)*(aE n:ℝ)≤
    ZE (n:ℝ)^13:=by
 have ajW:=
  Uv.comp
   (YA (R:=ℝ))
 filter_upwards [(tendsto_atTop.1 ajW (M:ℝ))] with n hn
 calc
  (M : ℝ)*(aE n:ℝ)≤
   Real.log (n:ℝ)*ZE (n:ℝ)^12:=by
    exact mul_le_mul hn
     (yW n)
     (Yc _)
     (Zz n)
  _=ZE (n:ℝ)^13:=by ring
lemma OZ (n:ℕ):
  YL (aE n:ℝ)=
   (c8 n:ℝ)^6:=by
 unfold aE
 push_cast
 rw [show (c8 n:ℝ)^12=
  ((c8 n:ℝ)^6)^2 by ring]
 exact Uk (by positivity)
lemma E9 :
  Tendsto
   (fun n:ℕ=>
    600*(ZE (n:ℝ)+2)^3*ZE (n:ℝ)^2/
     YL (aE n:ℝ))
   atTop (nhds 0):=by
 let K:ℝ:=600*4^(3:ℕ)*2^(2:ℕ)
 have ad3:
   Tendsto (fun n:ℕ=> (c8 n:ℝ)) atTop atTop:=
  (YA (R:=ℝ)).comp
    jq
 have sw:
   Tendsto
    (fun n:ℕ=>K*(c8 n:ℝ)⁻¹)
    atTop (nhds 0):=by
  simpa using ad3.inv_tendsto_atTop.const_mul K
 apply Zq
  (Eventually.of_forall (fun n=>by positivity)) _ sw
 filter_upwards
  [(tendsto_atTop.1 jq 1)] with n hL
 let L:= c8 n
 have acO:0< (L:ℝ):=by exact_mod_cast hL
 have Nq:ZE (n:ℝ)< (L:ℝ)+1:=
  W0 (ZE (n:ℝ))
 have JN:0≤ZE (n:ℝ):=Zz n
 have am_:ZE (n:ℝ)≤2*(L:ℝ):=by
  have amu:(1:ℝ)≤L:=by exact_mod_cast hL
  linarith
 have amv:ZE (n:ℝ)+2≤4*(L:ℝ):=by
  have amu:(1:ℝ)≤L:=by exact_mod_cast hL
  linarith
 rw[OZ]
 change
  600 *(ZE (n:ℝ)+2)^3*ZE (n:ℝ)^2/
   (L:ℝ)^6≤K*(L:ℝ)⁻¹
 calc
  600 *(ZE (n:ℝ)+2)^3*ZE (n:ℝ)^2/
    (L:ℝ)^6≤
   600*(4*(L:ℝ))^3*(2*(L:ℝ))^2/
    (L:ℝ)^6:=by
   gcongr
  _ =K*(L:ℝ)⁻¹:=by
   dsimp[K]
   field_simp
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def bZ (lower :ℕ→ℕ) (n:ℕ):ℕ:=
 lower n/ aE n
lemma Dw
  (lower :ℕ→ℕ) (n:ℕ):
  aE n*bZ lower n≤
   lower n:=by
 unfold bZ
 exact Nat.mul_div_le _ _
lemma mC
  (lower :ℕ→ℕ) (κ:ℝ) (tj:0<κ)
  (Bn:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (K:ℕ) (hK:0<K):
  ∀ᶠ n:ℕ in atTop,
   K*aE n^3≤lower n:=by
 obtain ⟨N₀,amw⟩:=
  GoldbachChain.acG 36 ((K:ℝ)/κ) (by positivity)
 filter_upwards [eventually_ge_atTop N₀,Bn] with n hn nO
 let L:= c8 n
 have Nq:(L:ℝ)≤ZE (n:ℝ):=
  Vg (Zz n)
 have aeW:(L:ℝ)^36≤ZE (n:ℝ)^36:=
  pow_le_pow_left₀ (Yc _) Nq 36
 have alf:=amw n hn
 have Ku:
   (K:ℝ)*ZE (n:ℝ)^36≤κ*(n:ℝ):=by
  have h:=mul_le_mul_of_nonneg_left alf tj.le
  field_simp at h
  nlinarith
 have oP:(K:ℝ)*(L:ℝ)^36≤(lower n:ℝ):=by
  exact (mul_le_mul_of_nonneg_left aeW (Yc K)).trans
   (Ku.trans nO)
 have oZ:
   ((K*aE n^3:ℕ):ℝ)=
     (K:ℝ)*(L:ℝ)^36:=by
  dsimp[aE]
  push_cast
  ring
 exact_mod_cast oZ.symm▸oP
lemma r5
  (lower :ℕ→ℕ) (κ:ℝ) (tj:0<κ)
  (Bn:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (M:ℕ):
  ∀ᶠ n :ℕ in atTop,
   2 *(M*aE n)^2<
    bZ lower n+1:=by
 filter_upwards
  [(tendsto_atTop.1 g9 1),
   mC
    lower κ tj Bn (2*(M+1)^2) (by positivity)]
  with n hP acP
 let P:=aE n
 have acQ:0<P:=hP
 have hM:M^2≤(M+1)^2:=
  W5 (Nat.le_succ M) 2
 have eO:2*(M*P)^2*P≤lower n:=by
  have vk:2*(M*P)^2*P≤
    (2*(M+1)^2)*P^3:=by
   calc
    2*(M*P)^2*P=(2*M^2)*P^3:=by ring
    _ ≤(2*(M+1)^2)*P^3:=
     X4 (P^3) (W9 2 hM)
  exact vk.trans acP
 have pC:2*(M*P)^2≤lower n/P:=
  (Zt acQ).mpr eO
 change 2*(M*P)^2<lower n/P+1
 omega
lemma t7
  (lower :ℕ→ℕ) (κ:ℝ) (tj:0<κ)
  (Bn:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ)):
  ∀ᶠ n :ℕ in atTop,
   (n :ℝ)/(bZ lower n+1:ℕ)≤
    (aE n:ℝ)/κ:=by
 filter_upwards
  [(tendsto_atTop.1 g9 1),Bn]
  with n hP nO
 let P:=aE n
 let Q:=bZ lower n
 have acQ:0<P:=hP
 have jZ:lower n< (Q+1)*P:=by
  have h:=(Wk acQ).mp
   (Nat.lt_succ_self (lower n/P))
  simpa[Q,bZ,P] using h
 have amx:(lower n:ℝ)<
   ((Q+1:ℕ):ℝ)*(P:ℝ):=by
  exact_mod_cast jZ
 have hQ:0< ((Q+1:ℕ):ℝ):=by positivity
 apply (div_le_div_iff₀ hQ tj).mpr
 nlinarith
lemma Iz
  (lower :ℕ→ℕ) (κ:ℝ) (tj:0<κ)
  (Bn:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ)):
  ∀ᶠ n : ℕ in atTop,∀ q:ℕ,0<q→∀ β:ℝ,
   |β| ≤1/((q:ℝ)*
       (bZ lower n+1:ℕ))→
    (n :ℝ)* |β| ≤
       (aE n:ℝ)/(κ*(q:ℝ)):=by
 filter_upwards
  [t7
   lower κ tj Bn] with n Ku
 intro q hq β hβ
 have Om:(0:ℝ)<q:=by exact_mod_cast hq
 calc
  (n : ℝ)* |β| ≤
       (n :ℝ)*(1/
        ((q:ℝ)*(bZ lower n+1:ℕ))):=by
   gcongr
  _ =((n :ℝ)/
        (bZ lower n+1:ℕ))/(q:ℝ):=by
   ring
  _ ≤((aE n:ℝ)/κ)/(q:ℝ):=by
   exact div_le_div_of_nonneg_right Ku Om.le
  _ =(aE n:ℝ)/(κ*(q:ℝ)):=by
   ring
end Erdos689
end
section
open Filter
open scoped Topology
namespace Erdos689
def bY
  (M q:ℕ) (a j:ℤ):ℝ:=
 (a:ℝ)/q - (j:ℝ)/M
def dL
  (M Q q:ℕ) (a j:ℤ):Set ℝ:=
 ZO (bY M q a j)
  (1/((q:ℝ)*(Q+1)))
lemma Pw
  (a a':ℤ) (q q':ℕ) (hq:0<q) (Kk:0<q')
  (LO:(a:ℝ)/q≠(a':ℝ)/q'):
  1/((q:ℝ)*q')≤dist ((a:ℝ)/q) ((a':ℝ)/q'):=by
 have Om:(0:ℝ)<q:=by exact_mod_cast hq
 have agk:(0:ℝ)<q':=by exact_mod_cast Kk
 have anN:a*(q':ℤ)≠a'*(q:ℤ):=by
  intro h
  apply LO
  apply (Wj Om.ne' agk.ne').mpr
  exact_mod_cast h
 rw[Z8]
 have aaN:
   (a :ℝ)/q - (a':ℝ)/q'=
    ((a*q' - a'*q:ℤ):ℝ)/((q:ℝ)*q'):=by
  push_cast
  field_simp
 rw[aaN,abs_div,abs_of_pos (by positivity:0< (q:ℝ)*q')]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have h1:(1:ℤ)≤ |a*q' - a'*q| :=
  Int.one_le_abs (sub_ne_zero_of_ne anN)
 exact_mod_cast
  (by exact_mod_cast h1:(1:ℝ)≤ |((a*q' - a'*q:ℤ):ℝ)|)
lemma qL
  (M q:ℕ) (a j:ℤ) (hM:0<M) (hq:0<q):
  bY M q a j=
   ((a*(M:ℤ) - j*(q:ℤ):ℤ):ℝ)/(q*M:ℕ):=by
 unfold bY
 have acR:(0:ℝ)<M:=by exact_mod_cast hM
 have Om:(0:ℝ)<q:=by exact_mod_cast hq
 push_cast
 field_simp
lemma Gt
  (M P Q q q':ℕ) (a a' j j':ℤ)
  (hM:0<M) (hq:0<q) (Kk:0<q')
  (hqP:q≤P) (anO:q'≤P)
  (hPQ:2*(M*P)^2<Q+1)
  (LO:bY M q a j≠
   bY M q' a' j'):
  Disjoint (dL M Q q a j)
   (dL M Q q' a' j'):=by
 have hP:0<P:=hq.trans_le hqP
 have acR:(0:ℝ)<M:=by exact_mod_cast hM
 have aos:(0:ℝ)<P:=by exact_mod_cast hP
 have Om:(0:ℝ)<q:=by exact_mod_cast hq
 have agk:(0:ℝ)<q':=by exact_mod_cast Kk
 have aeY:(0:ℝ)< (Q:ℝ)+1:=by positivity
 let A:ℤ:=a*(M:ℤ) - j*(q:ℤ)
 let A':ℤ:=a'*(M:ℤ) - j'*(q':ℤ)
 have dK:=qL M q a j hM hq
 have Py:=
  qL M q' a' j' hM Kk
 have amy :
   1 / (((q*M:ℕ):ℝ)*(q'*M:ℕ))≤
    dist (bY M q a j)
     (bY M q' a' j'):=by
  rw[dK,Py]
  exact Pw A A'
   (q*M) (q'*M) (YW hq hM) (YW Kk hM)
   (by simpa[A,A',dK,Py] using LO)
 unfold dL
 apply Metric.closedBall_disjoint_closedBall
 calc
  1 / ((q:ℝ)*(Q+1))+1/((q':ℝ)*(Q+1))≤
    1/((Q:ℝ)+1)+1/((Q:ℝ)+1):=by
   have aoI:(1:ℝ)≤q:=by exact_mod_cast hq
   have aot:(1:ℝ)≤q':=by exact_mod_cast Kk
   apply add_le_add
   · apply YO aeY
     nlinarith
   · apply YO aeY
     nlinarith
  _=2/((Q:ℝ)+1):=by ring
  _ < 1/((M:ℝ)*P)^2:=by
   rw[div_lt_div_iff₀ aeY (by positivity)]
   have qU:(2*(M*P)^2:ℝ)< (Q:ℝ)+1:=by
    exact_mod_cast hPQ
   nlinarith
  _ ≤ 1 /(((q*M:ℕ):ℝ)*(q'*M:ℕ)):=by
   apply YO (by positivity)
   push_cast
   have agQ:(q:ℝ)≤P:=by exact_mod_cast hqP
   have acD:(q':ℝ)≤P:=by exact_mod_cast anO
   calc
    ((q:ℝ)*M)*((q':ℝ)*M)≤
      ((P:ℝ)*M)*((P:ℝ)*M):=by gcongr
    _=((M:ℝ)*P)^2:=by ring
  _ ≤dist (bY M q a j)
   (bY M q' a' j'):=amy
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma yZ (hOMAStop2:_root_.Od)
  (lower upper N P Q bC residue:ℕ)
  (hP:2≤P)
  (abS:P^3≤lower)
  (R7:P≤Q)
  (aaS:P*Q≤lower)
  (jZ:lower≤upper)
  (jO:upper≤N)
  (f7:0<bC)
  (left right:Finset ℕ)
  (iQ:left⊆ZC N)
  (jP:right⊆ZC N)
  (jg n7:ℤ)
  (C8:jg≠0)
  (Qr :n7≠0):
  ‖∫ α in gR bC P Q,
   aO
    ((ZS lower upper).filter
      fun n=>n % bC=residue % bC)
    (fun n=> ((ZA n:ℝ):ℂ))
    1 α*
   aO left
    (fun n=> ((ZA n:ℝ):ℂ))
    jg α*
   aO right
    (fun n=> ((ZA n:ℝ):ℂ))
    n7 α‖ ≤
   600*(N:ℝ)^2*(ZE N+2)^3*
    ZE N^2/YL P:=by
 let first:ℝ→ℂ:= fun α=>
  aO
   ((ZS lower upper).filter
     fun n=>n % bC=residue % bC)
   (fun n=> ((ZA n:ℝ):ℂ))
   1 α
 let je:ℝ→ℂ:= fun α=>
  aO left
   (fun n=> ((ZA n:ℝ):ℂ))
   jg α
 let jN:ℝ→ℂ:= fun α=>
  aO right
   (fun n=> ((ZA n:ℝ):ℂ))
   n7 α
 let l5:Set ℝ:=gR bC P Q
 let bound:ℝ:=
  600*(N:ℝ)*(ZE N+2)^3/YL P
 have agL:1≤P:=by omega
 have ad4:1≤upper :=by
  have:1≤P^3:= one_le_pow₀ agL
  omega
 have amz:1≤N:=ad4.trans jO
 have JN:0≤ZE N:=
  XP (by exact_mod_cast amz)
 have oP:0≤bound:=by
  dsimp[bound]
  positivity
 have ko:Continuous first:=by
  dsimp[first]
  unfold aO GoldbachChain.e
  fun_prop
 have kA:Continuous je:=by
  dsimp[je]
  unfold aO GoldbachChain.e
  fun_prop
 have LW:Continuous jN:=by
  dsimp[jN]
  unfold aO GoldbachChain.e
  fun_prop
 have F5:MeasurableSet l5:=
  vY bC P Q
 have qZ:l5⊆ZR (0:ℝ) 1:=Zu
 have adA :∀ α∈l5, ‖first α‖ ≤bound:=by
  intro α oE
  have alh:=(DY (hOMAStop2:=hOMAStop2))
   lower upper P Q bC residue hP abS R7 aaS
   jZ f7 α oE
  have aoJ:=JJ upper N P ad4 jO
  change ‖first α‖ ≤bound
  calc
   ‖first α‖ ≤
        600*(upper :ℝ)*(ZE upper+2)^3/
         YL P:=alh
   _ = 2*(300*(upper :ℝ)*(ZE upper+2)^3/
        YL P):=by ring
   _ ≤ 2*(300*(N:ℝ)*(ZE N+2)^3/
        YL P):=by gcongr
   _=bound:=by dsimp[bound]; ring
 have OI:=qX
  first je jN ko kA LW l5 F5 qZ
  bound oP adA
 have O7:
   (∫ α in (0:ℝ)..1, ‖je α‖ ^2)≤
     (N:ℝ)*ZE N^2:=
  nL
   left N iQ jg C8
 have Sl:
   (∫ α in (0:ℝ)..1, ‖jN α‖ ^2)≤
     (N:ℝ)*ZE N^2:=
  nL
   right N jP n7 Qr
 change
  ‖∫ α in l5,first α*je α*jN α‖ ≤
   600*(N:ℝ)^2*(ZE N+2)^3*
    ZE N^2/YL P
 calc
  ‖∫ α in l5,first α*je α*jN α‖ ≤
   bound/2*
    ((∫ α in (0:ℝ)..1, ‖je α‖ ^2)+
          (∫ α in (0:ℝ)..1, ‖jN α‖ ^2)):= OI
  _ ≤ bound/2*
    ((N:ℝ)*ZE N^2+
          (N:ℝ)*ZE N^2):=by
   apply mul_le_mul_of_nonneg_left
    (add_le_add O7 Sl)
   positivity
  _ =600 *(N:ℝ)^2*(ZE N+2)^3*
    ZE N^2/YL P:=by
   dsimp[bound]
   ring
lemma y3 (hOMAStop2:_root_.Od)
  (bC residue:ℕ) (f7:0<bC)
  (lower upper :ℕ→ℕ)
  (Qt:∀ n,lower n≤upper n)
  (jO:∀ n,upper n≤n)
  (κ:ℝ) (tj:0<κ)
  (jZ:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (left center :ℕ→Finset ℕ)
  (iQ:∀ n,left n⊆ZC n)
  (dK:∀ n,center n⊆ZC n)
  (a d:ℕ) (ha:0<a) (hd:0<d):
  Tendsto
   (fun n : ℕ=>
    ‖∫ α in gR bC
         (aE n)
         (bZ lower n),
     aO
         ((ZS (lower n) (upper n)).filter
           fun m=>m % bC=residue % bC)
         (fun m=> ((ZA m:ℝ):ℂ))
         1 α*
     aO (left n)
         (fun m=> ((ZA m:ℝ):ℂ))
         (a:ℤ) α*
     aO (center n)
         (fun m=> ((ZA m:ℝ):ℂ))
         (-2*(d:ℤ)) α‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 apply Zq
  (Eventually.of_forall (fun n=>by positivity))
  _ E9
 filter_upwards [eventually_ge_atTop 1,
  (tendsto_atTop.1 g9 2),
  mC
    lower κ tj jZ 1 (by norm_num)] with n hn hP acP
 let P:=aE n
 let Q:=bZ lower n
 have acQ:0<P:=by omega
 have ahT:P^3≤lower n:=by simpa[P] using acP
 have R7:P≤Q:=by
  apply (Zt acQ).mpr
  have ajX:P*P≤P^3:=by
   nlinarith[Yb (P:ℤ)]
  exact ajX.trans ahT
 have jV:P*Q≤lower n:=
  Dw lower n
 have F5:=
  (yZ (hOMAStop2:=hOMAStop2))
    (lower n) (upper n) n P Q bC residue
    hP ahT R7 jV (Qt n) (jO n) f7
    (left n) (center n) (iQ n) (dK n)
    (a:ℤ) (-2*(d:ℤ))
    (by exact_mod_cast ha.ne') (by
      have:(d:ℤ)≠0:=by exact_mod_cast hd.ne'
      exact mul_ne_zero (by norm_num) this)
 have Rg:(n:ℝ)≠0:=by
  exact_mod_cast (show n≠0 by omega)
 calc
  _ ≤(600*(n:ℝ)^2*(ZE n+2)^3*
    ZE n^2/YL (P:ℝ))/(n:ℝ)^2:=by
   exact div_le_div_of_nonneg_right F5 (Yb _)
  _ =600 *(ZE n+2)^3*ZE n^2/
    YL (P:ℝ):=by
   field_simp
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def dO (τ:ℝ) (n:ℕ):ℕ:=
 ZU (τ*(n:ℝ))+1
def c7 (τ ell:ℝ) (n:ℕ):ℕ:=
 ZU ((τ+ell)*(n:ℝ))+1
def l8 (a n:ℕ):ℕ:=n/(10*a)
lemma rF
  (τ ell:ℝ) (n p:ℕ) (k_:0≤τ) (j3:0≤ell):
  p ∈ ZJ (dO τ n)
    (c7 τ ell n)↔
   τ*(n:ℝ)< (p:ℝ)∧(p:ℝ)≤(τ+ell)*n:=by
 have agE:0≤τ*(n:ℝ):=by positivity
 have aeH:0≤(τ+ell)*(n:ℝ):=by positivity
 rw[Zv]
 constructor
 · intro h
   have iQ:ZU (τ*(n:ℝ))<p:=by
    dsimp[dO]at h
    omega
   have jP:p≤ZU ((τ+ell)*(n:ℝ)):=by
    dsimp[c7]at h
    omega
   exact ⟨(U9 agE).mp iQ,
    (SP aeH).mp jP⟩
 · rintro ⟨iQ,jP⟩
   have amA:ZU (τ*(n:ℝ))<p:=
    (U9 agE).mpr iQ
   have alY:p≤ZU ((τ+ell)*(n:ℝ)):=
    (SP aeH).mpr jP
   dsimp[dO,c7]
   omega
lemma JK
  (a n q:ℕ) (ha:0<a)
  (hq:q∈ZJ (l8 a n+1)
   (2*l8 a n+1)):
  (n :ℝ)/10< ((a*q:ℕ):ℝ)∧
   ((a*q:ℕ):ℝ)≤(n:ℝ)/5:=by
 let K:=l8 a n
 have nU:=Zv.mp hq
 have bR:0<10*a:=by omega
 have jZ:n<q*(10*a):=by
  apply (Wk bR).mp
  change l8 a n<q
  omega
 have IE:10*a*K≤n:=Nat.mul_div_le n (10*a)
 have jO:5*(a*q)≤n:=by
  have ajY:q≤2*K:=by omega
  have ajZ:=W9 (5*a) ajY
  nlinarith
 constructor
 · have qU:(n:ℝ)<10*((a*q:ℕ):ℝ):=by
    exact_mod_cast (by nlinarith:n<10*(a*q))
   linarith
 · have qU:5*((a*q:ℕ):ℝ)≤(n:ℝ):=by
    exact_mod_cast jO
   linarith
lemma Mb
  (τ ell:ℝ) (k_:0≤τ) (j3:0<ell):
  ∀ᶠ n : ℕ in atTop,
   ell *(n:ℝ)/2≤
    ((c7 τ ell n -
      dO τ n:ℕ):ℝ):=by
 have Ku:=(YA (R:=ℝ))
 filter_upwards [(tendsto_atTop.1 Ku (2/ell))] with n hn
 let RD:=dO τ n
 let O0:= c7 τ ell n
 have aj0:0≤τ*(n:ℝ):=by positivity
 have anP:0≤(τ+ell)*(n:ℝ):=by positivity
 have Qt:RD ≤O0:=by
  dsimp[RD,O0,dO,c7]
  have Nq:=W2
   (show τ*(n:ℝ)≤(τ+ell)*n by nlinarith)
  omega
 have ana:
  (ZU (τ*(n:ℝ)):ℝ)≤τ*n:=Vg aj0
 have amB:
   (τ +ell)*(n:ℝ)<
     (ZU ((τ+ell)*(n:ℝ)):ℝ)+1:=
  W0 _
 have Rb:((O0 - RD:ℕ):ℝ)=
   (ZU ((τ+ell)*(n:ℝ)):ℝ) -
     (ZU (τ*(n:ℝ)):ℝ):=by
  rw[Y0 Qt]
  dsimp[RD,O0,dO,c7]
  push_cast
  ring
 rw[Rb]
 have qC:2≤ell*(n:ℝ):=by
  have:=(Y4 j3).mp hn
  nlinarith
 nlinarith
lemma O1
  (a n:ℕ) (ha:0<a) (hn:20*a≤n):
  (n:ℝ)/(20*(a:ℝ))≤l8 a n:=by
 have bR:0<10*a:=by omega
 have Rb:2*(10*a)≤n:=by omega
 have h:=L9 n (10*a) bR Rb
 change (n:ℝ)/(20*(a:ℝ))≤((n/(10*a):ℕ):ℝ)
 convert h using 1
 · push_cast
   ring
lemma y4
  (a d:ℕ) (τ ell:ℝ)
  (ha:0<a) (hd:0<d)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  ∀ᶠ n : ℕ in atTop,
   ell * (n:ℝ)^2/(160*(a:ℝ)*d)≤
    ((dN
      (ZJ (l8 a n+1)
        (2*l8 a n+1))
      (ZJ 1 (n+1))
      (ZJ (dO τ n)
        (c7 τ ell n))
      a (2*d)).card:ℝ):=by
 have oZ:=YA (R:=ℝ)
 filter_upwards
  [eventually_ge_atTop (20*a),
   Mb τ ell k_.le j3,
   (tendsto_atTop.1 oZ ((8*(d:ℝ))/ell))]
  with n hn afN qC
 let K:=l8 a n
 let RD:=dO τ n
 let O0:= c7 τ ell n
 have hK:= O1 a n ha hn
 have Qt:RD ≤O0:=by
  dsimp[RD,O0,dO,c7]
  have Nq:=W2
   (show τ*(n:ℝ)≤(τ+ell)*n by nlinarith)
  omega
 have lO:0<2*d:=by omega
 have agR:(4*d:ℝ)≤((O0 - RD:ℕ):ℝ):=by
  have Bn:(8*(d:ℝ))≤ell*n:=by
   have:=(Y4 j3).mp qC
   nlinarith
  dsimp[RD,O0]
  nlinarith
 have Rb:2*(2*d)≤O0 - RD:=by
  have h:4*d≤O0 - RD:=by exact_mod_cast agR
  omega
 have dK :∀ q∈ZJ (K+1) (2*K+1),
   ∀ p ∈ZJ RD O0,
    2 *d∣a*q+p→
     (a*q+p)/(2*d)∈ZJ 1 (n+1):=by
  intro q hq p hp RK
  have aiS:=JK a n q ha hq
  have aeZ:=(rF
   τ ell n p k_.le j3.le).mp hp
  have gT:0<a*q+p:=by
   have ali:(0:ℝ)<p:=lt_of_le_of_lt
    (by positivity:(0:ℝ)≤τ*n) aeZ.1
   have aoK:0<p:=by exact_mod_cast ali
   omega
  have aiT:((a*q+p:ℕ):ℝ)< (n:ℝ):=by
   push_cast
   have nO:(p:ℝ)< (n:ℝ)/10:=
    aeZ.2.trans_lt (by
     nlinarith[show (0:ℝ)≤n by positivity])
   have Om:=aiS.2
   push_cast at Om
   nlinarith
  have vW:a*q+p≤n:=by
   have aoe:(a*q+p:ℕ)<n:=by exact_mod_cast aiT
   omega
  have alj:0< (a*q+p)/(2*d):=
   Xl (YS gT RK) lO
  have alZ:=XT (a*q+p) (2*d)
  rw[Zv]
  omega
 have acS:=JO
  a (2*d) (K+1) (2*K+1) RD O0 1 (n+1)
   lO Qt Rb dK
 have agS:(2*K+1) - (K+1)=K:=by omega
 rw[agS]at acS
 have bR:(0:ℝ)<4*d:=by positivity
 have amC:ell*(n:ℝ)/2≤((O0 - RD:ℕ):ℝ):=
  afN
 calc
  ell * (n:ℝ)^2/(160*(a:ℝ)*d)=
    ((n:ℝ)/(20*a))*
      ((ell*(n:ℝ)/2)/(4*d)):=by
   field_simp
   ring
  _ ≤(K:ℝ)*(((O0 - RD:ℕ):ℝ)/(4*d)):=by
   gcongr
  _ ≤((dN
    (ZJ (K+1) (2*K+1))
    (ZJ 1 (n+1))
    (ZJ RD O0) a (2*d)).card:ℝ):=by
   convert acS using 1
   push_cast
   ring
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def f6
  (S:Finset ℕ) (b:ℕ→ℕ) (n a:ℕ):Finset ℕ:=
 (Finset.Icc 1 n).filter fun q=>
   q.Prime∧q∉S∧2*(a*q)≤n∧
    e6 S b (2*(a*q))=0
def e9
  (S:Finset ℕ) (b:ℕ→ℕ) (n d:ℕ):Finset ℕ:=
 (Finset.Icc 1 n).filter fun q=>
   q.Prime∧q∉S∧2*(2*d*q)≤n∧
    e6 S b (2*(2*d*q))=0
def e7
  (S:Finset ℕ) (b:ℕ→ℕ) (n J residue:ℕ)
  (τ ell:ℝ):Finset ℕ:=by
 classical
 exact (ZJ (dO τ n)
  (c7 τ ell n)).filter fun p=>
    p.Prime∧qV S b J p∧
     p % (∏ s∈S,s)=residue
def oc
  (S:Finset ℕ) (b:ℕ→ℕ) (n J residue a d:ℕ)
  (τ ell:ℝ):Finset (ℕ×(ℕ×ℕ)):=
 dN
  (f6 S b n a)
  (e9 S b n d)
  (e7 S b n J residue τ ell)
  a (2*d)
def sI
  (S:Finset ℕ) (b:ℕ→ℕ) (n J residue a d:ℕ)
  (τ ell:ℝ):Finset jL:=
 (jW S b n J τ ell).filter fun v=>
   v.1=(a,d)∧
    (gP v).2.2 % (∏ s∈S,s)=residue
lemma rP
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ)
  (jI:residue∈fo S b J):
  e7 S b n J residue τ ell=
   ((ZJ (dO τ n)
     (c7 τ ell n)).filter fun p=>
       p % (∏ s∈S,s)=residue).filter Z7:=by
 classical
 have ad5:
   residue< (∏ s∈S,s)∧qV S b J residue:=by
  obtain ⟨O8,yP⟩:=ZB.mp jI
  exact ⟨ZI.mp O8,yP⟩
 ext p
 unfold e7
 simp only[ZB]
 constructor
 · rintro ⟨lN,iE,_,acT⟩
   exact ⟨⟨lN,acT⟩,iE⟩
 · rintro ⟨⟨lN,acT⟩,iE⟩
   refine ⟨lN,iE,?_,acT⟩
   have pD:p % (∏ s∈S,s)=residue % (∏ s∈S,s):=by
    rw[acT,Zo ad5.1]
   exact (EY
    (S :=S) (b:=b) (J:=J) (r :=p) (r':=residue) pD).mpr
      ad5.2
lemma C9
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ)
  (jI:residue∈fo S b J):
  e7 S b n J residue τ ell=
   ((ZS (ZU (τ*(n:ℝ)))
     (ZU ((τ+ell)*(n:ℝ)))).filter fun p=>
       p % (∏ s∈S,s)=residue).filter Z7:=by
 rw [rP
  S b n J residue τ ell jI]
 congr 2
 ext p
 simp only[Zv,Z9,
  dO,c7]
 omega
lemma vI
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue a d q t:ℕ) (τ ell:ℝ)
  (ha:a∈(∏ s∈S,s).divisors)
  (hd:d∈(∏ s∈S,s).divisors)
  (k_:0≤τ) (j3:0≤ell):
  ((a, d),(q,t))∈
     sI S b n J residue a d τ ell↔
    (q,t,2*d*t - a*q)∈
      oc S b n J residue a d τ ell:=by
 classical
 constructor
 · intro nU
   obtain ⟨acp,_,jI⟩:=ZB.mp nU
   obtain ⟨_,_,QX,Oe,vq,abr⟩:=
    vZ acp
   obtain ⟨_,hqn,_,htn,_,_⟩:=
    r9 acp
   obtain ⟨_,Kt,yP⟩:=
    ZB.mp (qg acp)
   change L6 S b n τ ell
    (a*q,2*d*t,2*d*t - a*q) at Kt
   obtain ⟨adH,BK,iQ,dK,
    Rw,Qu,aj1,aj2,_,_⟩:=Kt
   unfold oc dN
   apply ZB.mpr
   refine ⟨ZH.mpr ⟨?_,
    ZH.mpr ⟨?_,?_⟩⟩,?_⟩
   · unfold f6
     exact ZB.mpr
      ⟨ZK.mpr ⟨QX.one_le,hqn⟩,
         QX,Oe,iQ,Rw⟩
   · unfold e9
     exact ZB.mpr
      ⟨ZK.mpr ⟨vq.one_le,htn⟩,
         vq,abr,dK,Qu⟩
   · unfold e7
     apply ZB.mpr
     refine ⟨(rF
      τ ell n (2*d*t - a*q) k_ j3).mpr
         ⟨aj1,aj2⟩,adH,?_,?_⟩
     · exact yP
     · exact jI
   · simpa[VJ] using BK.symm
 · intro k5
   unfold oc dN at k5
   obtain ⟨jV,BK⟩:=ZB.mp k5
   obtain ⟨iQ,o3⟩:=ZH.mp jV
   obtain ⟨dK,nO⟩:=ZH.mp o3
   unfold f6 at iQ
   unfold e9 at dK
   unfold e7 at nO
   obtain ⟨agT,QX,Oe,acL,Rw⟩:=
    ZB.mp iQ
   obtain ⟨agU,vq,abr,R9,
    Qu⟩:=ZB.mp dK
   obtain ⟨agV,adH,yP,jI⟩:=
    ZB.mp nO
   have jG:=(rF
    τ ell n (2*d*t - a*q) k_ j3).mp agV
   unfold sI
   apply ZB.mpr
   refine ⟨?_,rfl,jI⟩
   unfold jW
   apply ZB.mpr
   refine ⟨ZH.mpr
    ⟨ZH.mpr ⟨ha,hd⟩,
     ZH.mpr ⟨agT,agU⟩⟩,
    QX,Oe,vq,abr,?_,yP⟩
   change L6 S b n τ ell
    (a*q,2*d*t,2*d*t - a*q)
   refine ⟨adH,?_,acL,R9,
    Rw,Qu,jG.1,jG.2,?_,?_⟩
   · simpa[VJ] using BK.symm
   · exact ⟨a,q,(Zi.mp ha).1,QX,rfl⟩
   · exact ⟨d,t,(Zi.mp hd).1,vq,rfl⟩
lemma Dz
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue a d:ℕ) (τ ell:ℝ)
  (ha:a∈(∏ s∈S,s).divisors)
  (hd:d∈(∏ s∈S,s).divisors)
  (k_:0≤τ) (j3:0≤ell):
  (∑ v ∈sI S b n J residue a d τ ell,
    gX v)=
    ∑ v∈oc S b n J residue a d τ ell,
     s9 v:=by
 classical
 apply Wi
  (fun v _=> (v.2.1,v.2.2,(gP v).2.2))
 · intro v hv
   obtain ⟨_,lO,_⟩:=ZB.mp hv
   have ko:v.1.1=a:= congrArg Sb lO
   have kA:v.1.2=d:= congrArg Prod.snd lO
   subst a
   subst d
   have h:=(vI
    S b n J residue v.1.1 v.1.2 v.2.1 v.2.2 τ ell
    ha hd k_ j3).mp (by simpa using hv)
   simpa[gP,MU] using h
 · intro v hv w hw m9
   have aef:=(ZB.mp hv).2.1
   have aeg:=(ZB.mp hw).2.1
   have hq:v.2.1=w.2.1:=
    congrArg (fun x:ℕ×(ℕ×ℕ)=>x.1) m9
   have ht:v.2.2=w.2.2:=
    congrArg (fun x:ℕ×(ℕ×ℕ)=>x.2.1) m9
   exact XQ (aef.trans aeg.symm)
    (XQ hq ht)
 · intro v hv
   have BK:a*v.1+v.2.2=(2*d)*v.2.1:=by
    exact (ZB.mp hv).2
   have nO:v.2.2=2*d*v.2.1 - a*v.1:=by omega
   refine ⟨((a,d),(v.1,v.2.1)),?_,?_⟩
   · apply (vI
      S b n J residue a d v.1 v.2.1 τ ell ha hd k_ j3).mpr
     simpa[← nO] using hv
   · change (v.1,v.2.1,2*d*v.2.1 - a*v.1)=v
     rw[← nO]
 · intro v hv
   rfl
lemma BZ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ):
  jQ S b n J τ ell residue=
   ∑ a ∈ (∏ s∈S,s).divisors,
    ∑ d ∈ (∏ s∈S,s).divisors,
     ∑ v ∈sI
      S b n J residue a d τ ell,
       gX v:=by
 classical
 let F:=jW S b n J τ ell
 let W:=∏ s∈S,s
 calc
  jQ S b n J τ ell residue=
    ∑ v ∈F,∑ a∈W.divisors,∑ d∈W.divisors,
     if v.1=(a,d)∧
      (gP v).2.2 % W=residue
     then gX v else 0:=by
   unfold jQ
   apply ZG rfl
   intro v hv
   obtain ⟨wY,_⟩:=
    ZH.mp (ZB.mp hv).1
   obtain ⟨ha,hd⟩:=ZH.mp wY
   change v.1.1∈W.divisors at ha
   change v.1.2∈W.divisors at hd
   have LQ :
     (∑ d ∈W.divisors,
         if v.1=(v.1.1,d)∧
          (gP v).2.2 % W=residue
         then gX v else 0)=
          if (gP v).2.2 % W=residue
          then gX v else 0:=by
    rw[Xw v.1.2]
    · simp
    · intro d hd' LO
      have LI:v.1≠(v.1.1,d):=by
       intro LI
       exact LO (congrArg Prod.snd LI).symm
      simp[LI]
    · intro hnot
      exact (hnot hd).elim
   have ae0 :
     (∑ a ∈ W.divisors,∑ d∈W.divisors,
         if v.1=(a,d)∧
          (gP v).2.2 % W=residue
         then gX v else 0)=
          ∑ d ∈W.divisors,
           if v.1=(v.1.1,d)∧
               (gP v).2.2 % W=residue
           then gX v else 0:=by
    apply Xw v.1.1
    · intro a ha' LO
      apply Y1
      intro d hd'
      have LI:v.1≠(a,d):=by
       intro LI
       exact LO (congrArg Sb LI).symm
      simp[LI]
    · intro hnot
      exact (hnot ha).elim
   exact (ae0.trans LQ).symm
  _ = ∑ a ∈ W.divisors,∑ d∈W.divisors,
    ∑ v ∈F,
     if v.1=(a,d)∧
      (gP v).2.2 % W=residue
     then gX v else 0:=by
   rw[YB]
   apply ZG rfl
   intro a ha
   rw[YB]
  _ =_:=by
   apply ZG rfl
   intro a ha
   apply ZG rfl
   intro d hd
   unfold sI
   rw[Zp]
lemma xG
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ)
  (k_:0≤τ) (j3:0≤ell):
  jQ S b n J τ ell residue=
   ∑ a ∈ (∏ s∈S,s).divisors,
    ∑ d ∈ (∏ s∈S,s).divisors,
     ∑ v ∈oc
      S b n J residue a d τ ell,
       s9 v:=by
 rw[BZ]
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 exact Dz
  S b n J residue a d τ ell ha hd k_ j3
def dQ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue a d:ℕ) (τ ell:ℝ) (α:ℝ):ℂ:=
 aO
  (e7 S b n J residue τ ell)
  (fun k=> ((ZA k:ℝ):ℂ)) 1 α*
 aO
  (f6 S b n a)
  (fun k=> ((ZA k:ℝ):ℂ))
  (a:ℤ) α*
 aO
  (e9 S b n d)
  (fun k=> ((ZA k:ℝ):ℂ))
  (-2*(d:ℤ)) α
lemma Fd
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue a d:ℕ) (τ ell:ℝ):
  (∑ v ∈ oc S b n J residue a d τ ell,
    s9 v)=
     (∫ α in (0:ℝ)..1,
       dQ S b n J residue a d τ ell α).re:=by
 let left:= f6 S b n a
 let center :=e9 S b n d
 let j8:=e7 S b n J residue τ ell
 let c5:ℕ→ℂ:=
  fun k=> ((ZA k:ℝ):ℂ)
 have lW:(-(2*d:ℕ):ℤ)= -2*(d:ℤ):=by
  push_cast
  ring
 have ae1:=EW
  left center j8 c5 c5 c5 a (2*d)
 rw[lW]at ae1
 have mD :
     (∫ α in (0:ℝ)..1,
       dQ S b n J residue a d τ ell α)=
        ∑ v ∈oc
             S b n J residue a d τ ell,
           c5 v.1*c5 v.2.1*c5 v.2.2:=by
  change
    (∫ α in (0:ℝ)..1,
      dQ S b n J residue a d τ ell α)=
       ∑ v∈dN left center j8 a (2*d),
           c5 v.1*c5 v.2.1*c5 v.2.2
  rw[← ae1]
  apply intervalIntegral.integral_congr
  intro α oE
  dsimp[dQ,left,center,j8,c5]
  ring
 rw[mD]
 simp[s9,c5,T7]
lemma AH
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ)
  (k_:0≤τ) (j3:0≤ell):
  jQ S b n J τ ell residue=
   ∑ a ∈ (∏ s∈S,s).divisors,
    ∑ d ∈ (∏ s∈S,s).divisors,
     (∫ α in (0:ℝ)..1,
       dQ
        S b n J residue a d τ ell α).re:=by
 rw [xG
  S b n J residue τ ell k_ j3]
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 exact Fd
  S b n J residue a d τ ell
lemma vw
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue a d:ℕ) (τ ell:ℝ):
  Continuous (dQ
   S b n J residue a d τ ell):=by
 unfold dQ aO GoldbachChain.e
 fun_prop
lemma xO
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue P Q:ℕ) (τ ell:ℝ)
  (k_:0≤τ) (j3:0≤ell):
  jQ S b n J τ ell residue=
   (∑ a ∈ (∏ s∈S,s).divisors,
     ∑ d ∈ (∏ s∈S,s).divisors,
      (∫ α in ZR (0:ℝ) 1 \
         gR (∏ s∈S,s) P Q,
        dQ
         S b n J residue a d τ ell α).re)+
   (∑ a ∈ (∏ s∈S,s).divisors,
     ∑ d ∈ (∏ s∈S,s).divisors,
      (∫ α in gR
         (∏ s∈S,s) P Q,
        dQ
         S b n J residue a d τ ell α).re):=by
 rw [AH
  S b n J residue τ ell k_ j3]
 simp_rw[intervalIntegral.integral_of_le
  (by norm_num:(0:ℝ)≤1)]
 calc
  (∑ a ∈ (∏ s∈S,s).divisors,
    ∑ d ∈ (∏ s∈S,s).divisors,
     (∫ α in ZR (0:ℝ) 1,
       dQ
        S b n J residue a d τ ell α).re)=
    ∑ a ∈ (∏ s∈S,s).divisors,
     ∑ d ∈ (∏ s∈S,s).divisors,
      ((∫ α in ZR (0:ℝ) 1 \
         gR (∏ s∈S,s) P Q,
        dQ
         S b n J residue a d τ ell α).re+
      (∫ α in gR
         (∏ s∈S,s) P Q,
        dQ
         S b n J residue a d τ ell α).re):=by
     apply ZG rfl
     intro a ha
     apply ZG rfl
     intro d hd
     rw [JP
      (∏ s∈S,s) P Q
      (dQ S b n J residue a d τ ell)
      (vw
        S b n J residue a d τ ell)]
     exact Complex.add_re _ _
  _ =_:=by
    simp_rw[WX]
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma jX
  (iG:Finset ℕ) (n:ℕ)
  (wJ:iG⊆ZS 0 n)
  (b7:ℤ) (α:ℝ):
  ‖aO iG
   (fun k=> ((ZA k:ℝ):ℂ))
   b7 α‖ ≤(n:ℝ)*ZE n:=by
 have JN:0≤ZE (n:ℝ):=Zz n
 unfold aO
 calc
  ‖∑ k ∈ iG,
    ((ZA k:ℝ):ℂ)*
      GoldbachChain.e ((b7:ℝ)*k*α)‖ ≤
    ∑ k ∈iG,
      ‖((ZA k:ℝ):ℂ)*
       GoldbachChain.e ((b7:ℝ)*k*α)‖ :=
   norm_sum_le _ _
  _ ≤ ∑ _k∈iG,ZE (n:ℝ):=by
   apply ZP
   intro k hk
   have hkn:=Z9.mp (wJ hk)
   rw [YN,GoldbachChain.Nl,mul_one,
    Yk,Yq,
    abs_of_nonneg XH]
   exact XI.trans
    (YP (by exact_mod_cast hkn.1)
      (by exact_mod_cast hkn.2))
  _ =(iG.card:ℝ)*ZE (n:ℝ):=by
   rw[YQ,XB]
  _ ≤(n:ℝ)*ZE (n:ℝ):=by
   apply mul_le_mul_of_nonneg_right _ JN
   have u9:=YV wJ
   have alk:iG.card≤n:=by simpa using u9
   exact_mod_cast alk
lemma lY
  (iG:Finset ℕ) (n:ℕ)
  (wJ:iG⊆ZS 0 n)
  (b7:ℤ) (α:ℝ):
  ‖aO iG
     (fun k=> ((ZA k:ℝ):ℂ))
     b7 α -
    aO (iG.filter Z7)
     (fun k=> ((ZA k:ℝ):ℂ))
     b7 α‖ ≤
   (YZ n:ℝ)*(Yo 2 n+1)*ZE n:=by
 let c5:ℕ→ℂ:= fun k=>
  ((ZA k:ℝ):ℂ)*
    GoldbachChain.e ((b7:ℝ)*k*α)
 let O9:Finset ℕ:=
  (iG.filter fun k=> ¬ k.Prime).filter
    fun k=>ZA k≠0
 have Io :
   aO iG
     (fun k=> ((ZA k:ℝ):ℂ))
     b7 α -
    aO (iG.filter Z7)
     (fun k=> ((ZA k:ℝ):ℂ))
     b7 α=
    ∑ k∈iG.filter (fun k=> ¬ k.Prime),c5 k:=by
  unfold aO
  dsimp[c5]
  rw[← Wr iG Z7]
  ring
 have aj3:
   (∑ k∈iG.filter (fun k=> ¬ k.Prime),c5 k)=
     ∑ k∈O9,c5 k:=by
  dsimp[O9]
  conv_rhs=>rw[Zp]
  apply ZG rfl
  intro k hk
  split<;>rename_i h
  · rfl
  · dsimp[c5]
    have iO:ZA k=0:=
     Vr h
    simp[iO]
 have alm:O9⊆Iw n:=by
  intro k hk
  obtain ⟨amD,aiU⟩:=ZB.mp hk
  obtain ⟨hkw,aj4⟩:=ZB.mp amD
  apply ZB.mpr
  exact ⟨wJ hkw,aj4,aiU⟩
 have JN:0≤ZE (n:ℝ):=Zz n
 rw[Io,aj3]
 calc
  ‖∑ k∈O9,c5 k‖ ≤∑ k∈O9, ‖c5 k‖ :=
   norm_sum_le _ _
  _ ≤ ∑ _k∈O9,ZE (n:ℝ):=by
   apply ZP
   intro k hk
   have hkn:=Z9.mp
    (ZB.mp (alm hk)).1
   dsimp[c5]
   rw [YN,GoldbachChain.Nl,mul_one,
    Yk,Yq,
    abs_of_nonneg XH]
   exact XI.trans
    (YP (by exact_mod_cast hkn.1)
      (by exact_mod_cast hkn.2))
  _ =(O9.card:ℝ)*ZE (n:ℝ):=by
   rw[YQ,XB]
  _ ≤((Iw n).card:ℝ)*
    ZE (n:ℝ):=by
   apply mul_le_mul_of_nonneg_right _ JN
   exact_mod_cast YV alm
  _ ≤ (YZ n:ℝ)*(Yo 2 n+1)*ZE n:=
   mul_le_mul_of_nonneg_right
    (Pv n) JN
lemma JQ
  (j8 left center :Finset ℕ) (n:ℕ)
  (NC:j8⊆ZS 0 n)
  (iQ:left⊆ZS 0 n)
  (dK:center⊆ZS 0 n)
  (GW jg jz:ℤ) (α:ℝ):
  ‖aO j8
     (fun k=> ((ZA k:ℝ):ℂ))
     GW α*
    aO left
     (fun k=> ((ZA k:ℝ):ℂ))
     jg α*
    aO center
     (fun k=> ((ZA k:ℝ):ℂ))
     jz α -
   aO (j8.filter Z7)
     (fun k=> ((ZA k:ℝ):ℂ))
     GW α*
    aO (left.filter Z7)
     (fun k=> ((ZA k:ℝ):ℂ))
     jg α*
    aO (center.filter Z7)
     (fun k=> ((ZA k:ℝ):ℂ))
     jz α‖ ≤
   3 *((n:ℝ)*ZE n)^2*
    ((YZ n:ℝ)*(Yo 2 n+1)*ZE n):=by
 let c5:ℕ→ℂ:=
  fun k=> ((ZA k:ℝ):ℂ)
 let X:=aO j8 c5 GW α
 let Y:=aO left c5 jg α
 let Z:=aO center c5 jz α
 let x:=aO (j8.filter Z7)
  c5 GW α
 let y:=aO (left.filter Z7)
  c5 jg α
 let z:=aO (center.filter Z7)
  c5 jz α
 let B:ℝ:=(n:ℝ)*ZE n
 let E:ℝ:=
  (YZ n:ℝ)*(Yo 2 n+1)*ZE n
 have hB:0≤B:=by
  dsimp[B]
  exact mul_nonneg (Yc _) (Zz n)
 have hE:0≤E:=by
  dsimp[E]
  positivity
 have hX: ‖X - x‖ ≤E:=
  lY
   j8 n NC GW α
 have hY: ‖Y - y‖ ≤E:=
  lY
   left n iQ jg α
 have hZ: ‖Z - z‖ ≤E:=
  lY
   center n dK jz α
 have aof: ‖Y‖ ≤B:=
  jX
   left n iQ jg α
 have aog: ‖Z‖ ≤B:=
  jX
   center n dK jz α
 have aoh: ‖x‖ ≤B:=
  jX
   (j8.filter Z7) n
   (fun k hk=>NC (Yr k hk))
   GW α
 have aoi: ‖y‖ ≤B:=
  jX
   (left.filter Z7) n
   (fun k hk=>iQ (Yr k hk))
   jg α
 change ‖X*Y*Z - x*y *z‖ ≤3*B^2*E
 have anQ:
   X *Y*Z - x*y *z=
    (X - x)*Y*Z+x*(Y - y)*Z+x*y *(Z - z):=by
  ring
 rw[anQ]
 calc
  ‖(X - x) * Y*Z+x*(Y - y)*Z+x*y *(Z - z)‖ ≤
    ‖(X - x)*Y*Z‖ + ‖x*(Y - y)*Z‖ +
     ‖x*y *(Z - z)‖ :=by
   calc
    _≤ ‖(X - x)*Y*Z+x*(Y - y)*Z‖ +
     ‖x*y *(Z - z)‖ :=norm_add_le _ _
    _ ≤(‖(X - x)*Y*Z‖ + ‖x*(Y - y)*Z‖)+
      ‖x*y *(Z - z)‖ :=by
     gcongr
     exact norm_add_le _ _
  _ ≤E*B*B+B*E*B+B*B*E:=by
   simp only[YN]
   gcongr
  _=3*B^2*E:=by ring
lemma oH
  (iG:Finset ℕ) (b7:ℤ) (α:ℝ):
  aO iG
    (fun k=> ((ZA k:ℝ):ℂ))
    b7 α=
   aO (iG.filter fun k=> 0<k)
    (fun k=> ((ZA k:ℝ):ℂ))
    b7 α:=by
 unfold aO
 conv_rhs=>rw[Zp]
 apply ZG rfl
 intro k hk
 split<;>rename_i h
 · rfl
 · have ahU:k=0:=by omega
   subst k
   simp
lemma t8
  (iG:Finset ℕ):
  (iG.filter fun k=> 0<k).filter Z7=
    iG.filter Z7:=by
 ext k
 simp only[ZB]
 constructor
 · rintro ⟨⟨hk,adx⟩,iE⟩
   exact ⟨hk,iE⟩
 · rintro ⟨hk,iE⟩
   exact ⟨⟨hk,iE.pos⟩,iE⟩
def nP
  (bC dS d8 dV a d:ℕ)
  (eD d9 g3 gC i6 g6:ℕ)
  (aP:ℤ) (β:ℝ):ℂ:=
 aO
   (((ZJ eD d9).filter
     fun n=>n % bC=dS).filter Z7)
   (fun n=> ((ZA n:ℝ):ℂ))
   1 ((aP:ℝ)/bC+β)*
  aO
   (((ZJ g3 gC).filter
     fun n=>n % bC=d8).filter Z7)
   (fun n=> ((ZA n:ℝ):ℂ))
   (a:ℤ) ((aP:ℝ)/bC+β)*
  aO
   (((ZJ i6 g6).filter
     fun n=>n % bC=dV).filter Z7)
   (fun n=> ((ZA n:ℝ):ℂ))
   (-2*(d:ℤ)) ((aP:ℝ)/bC+β)
lemma K3
  (bC dS d8 dV a d n:ℕ)
  (eD d9 g3 gC i6 g6:ℕ)
  (rD:d9≤n)
  (s8:gC≤n)
  (rE:g6≤n)
  (aP:ℤ) (β:ℝ):
  ‖AG
    bC dS d8 dV a d
    eD d9 g3 gC
    i6 g6 aP β -
   nP
    bC dS d8 dV a d
    eD d9 g3 gC
    i6 g6 aP β‖ ≤
   3 *((n:ℝ)*ZE n)^2*
    ((YZ n:ℝ)*(Yo 2 n+1)*ZE n):=by
 let j8:=(ZJ eD d9).filter
  fun k=>k % bC=dS
 let left:=(ZJ g3 gC).filter
  fun k=>k % bC=d8
 let center :=(ZJ i6 g6).filter
  fun k=>k % bC=dV
 let α:ℝ:=(aP:ℝ)/bC+β
 have NC:
   (j8.filter fun k=> 0<k)⊆ZS 0 n:=by
  intro k hk
  obtain ⟨aiV,Qv⟩:=ZB.mp hk
  obtain ⟨Qw,ad6⟩:=ZB.mp aiV
  exact Z9.mpr
   ⟨Qv,(Vh (Zv.mp Qw).2).trans
    rD⟩
 have iQ:
   (left.filter fun k=> 0<k)⊆ZS 0 n:=by
  intro k hk
  obtain ⟨aln,Qv⟩:=ZB.mp hk
  obtain ⟨Qw,ad6⟩:=ZB.mp aln
  exact Z9.mpr
   ⟨Qv,(Vh (Zv.mp Qw).2).trans
    s8⟩
 have dK:
   (center.filter fun k=> 0<k)⊆ZS 0 n:=by
  intro k hk
  obtain ⟨aiW,Qv⟩:=ZB.mp hk
  obtain ⟨Qw,ad6⟩:=ZB.mp aiW
  exact Z9.mpr
   ⟨Qv,(Vh (Zv.mp Qw).2).trans
    rE⟩
 have R5:=JQ
  (j8.filter fun k=> 0<k)
  (left.filter fun k=> 0<k)
  (center.filter fun k=> 0<k)
  n NC iQ dK 1 (a:ℤ) (-2*(d:ℤ)) α
 rw [t8,
  t8,
  t8]at R5
 rw [← oH j8 1 α,
  ← oH left (a:ℤ) α,
  ← oH
    center (-2*(d:ℤ)) α]at R5
 exact R5
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma Fe
  (j8 left center :Finset ℕ) (n:ℕ)
  (NC:j8⊆ZS 0 n)
  (iQ:left⊆ZC n)
  (dK:center⊆ZC n)
  (jg jz:ℤ)
  (C8:jg≠0)
  (Pz:jz≠0)
  (l5:Set ℝ)
  (F5:MeasurableSet l5)
  (qZ:l5⊆ZR (0:ℝ) 1):
  ‖(∫ α in l5,
    aO j8
     (fun k=> ((ZA k:ℝ):ℂ))
     1 α*
    aO left
     (fun k=> ((ZA k:ℝ):ℂ))
     jg α*
    aO center
     (fun k=> ((ZA k:ℝ):ℂ))
     jz α) -
   (∫ α in l5,
     aO (j8.filter Z7)
      (fun k=> ((ZA k:ℝ):ℂ))
      1 α*
     aO left
      (fun k=> ((ZA k:ℝ):ℂ))
      jg α*
     aO center
      (fun k=> ((ZA k:ℝ):ℂ))
      jz α)‖ ≤
   dW n:=by
 let c5:ℕ→ℂ:=
  fun k=> ((ZA k:ℝ):ℂ)
 let first:ℝ→ℂ:= fun α=>
  aO j8 c5 1 α -
   aO (j8.filter Z7) c5 1 α
 let je:ℝ→ℂ:= fun α=>
  aO left c5 jg α
 let jN:ℝ→ℂ:= fun α=>
  aO center c5 jz α
 let bound:ℝ:=
  (YZ n:ℝ)*(Yo 2 n+1)*ZE n
 have ko:Continuous first:=by
  dsimp[first,aO,c5]
  unfold GoldbachChain.e
  fun_prop
 have kA:Continuous je:=by
  dsimp[je,aO,c5]
  unfold GoldbachChain.e
  fun_prop
 have LW:Continuous jN:=by
  dsimp[jN,aO,c5]
  unfold GoldbachChain.e
  fun_prop
 have oP:0≤bound:=by
  dsimp[bound]
  exact mul_nonneg
   (mul_nonneg (by positivity) (by positivity))
   (Zz n)
 have adA:∀ α∈l5, ‖first α‖ ≤bound:=by
  intro α oE
  exact lY
   j8 n NC 1 α
 have OI:=qX
  first je jN ko kA LW l5 F5 qZ
  bound oP adA
 have O7:
   (∫ α in (0:ℝ)..1, ‖je α‖ ^2)≤
     (n:ℝ)*ZE n^2:=
  nL
   left n iQ jg C8
 have aeh:
   (∫ α in (0:ℝ)..1, ‖jN α‖ ^2)≤
     (n:ℝ)*ZE n^2:=
  nL
   center n dK jz Pz
 have MW:Continuous (fun α=>
   aO j8 c5 1 α*
    je α*jN α):=by
  dsimp[je,jN,aO,c5]
  unfold GoldbachChain.e
  fun_prop
 have iE:Continuous (fun α=>
   aO (j8.filter Z7) c5 1 α*
    je α*jN α):=by
  dsimp[je,jN,aO,c5]
  unfold GoldbachChain.e
  fun_prop
 have PV :
   (∫ α in l5,
     aO j8 c5 1 α*
      je α*jN α) -
   (∫ α in l5,
     aO (j8.filter Z7) c5 1 α*
      je α*jN α)=
     ∫ α in l5,first α*je α*jN α:=by
  rw [← W8
   (MW.integrableOn_Ioc.mono_set qZ)
   (iE.integrableOn_Ioc.mono_set qZ)]
  apply setIntegral_congr_fun F5
  intro α oE
  dsimp[first]
  ring
 change
  ‖(∫ α in l5,
    aO j8 c5 1 α*
     je α*jN α) -
   (∫ α in l5,
     aO (j8.filter Z7) c5 1 α*
      je α*jN α)‖ ≤_
 rw[PV]
 calc
  ‖∫ α in l5,first α*je α*jN α‖ ≤
   bound/2*
    ((∫ α in (0:ℝ)..1, ‖je α‖ ^2)+
          (∫ α in (0:ℝ)..1, ‖jN α‖ ^2)):= OI
  _ ≤ bound/2*
    ((n:ℝ)*ZE n^2+
          (n:ℝ)*ZE n^2):=by
   exact mul_le_mul_of_nonneg_left
    (add_le_add O7 aeh) (by positivity)
  _ ≤ dW n :=by
   dsimp[bound,dW]
   have JN:0≤ZE (n:ℝ):=Zz n
   nlinarith[mul_nonneg (show (0:ℝ)≤(n:ℝ) by positivity)
    (mul_nonneg (show (0:ℝ)≤(YZ n:ℝ) by positivity)
      (mul_nonneg (show (0:ℝ)≤(Yo 2 n:ℝ)+1 by positivity)
          (show (0:ℝ)≤ZE (n:ℝ)^3 by positivity)))]
lemma xP
  (j8 left center :ℕ→Finset ℕ)
  (NC:∀ n,j8 n⊆ZS 0 n)
  (iQ:∀ n,left n⊆ZC n)
  (dK:∀ n,center n⊆ZC n)
  (jg jz:ℤ)
  (C8:jg≠0)
  (Pz:jz≠0)
  (l5:ℕ→ Set ℝ)
  (F5:∀ n,MeasurableSet (l5 n))
  (qZ:∀ n,l5 n⊆ZR (0:ℝ) 1):
  Tendsto
   (fun n : ℕ=>
    ‖(∫ α in l5 n,
         aO (j8 n)
          (fun k=> ((ZA k:ℝ):ℂ))
          1 α*
         aO (left n)
          (fun k=> ((ZA k:ℝ):ℂ))
          jg α*
         aO (center n)
          (fun k=> ((ZA k:ℝ):ℂ))
          jz α) -
     (∫ α in l5 n,
         aO ((j8 n).filter Z7)
          (fun k=> ((ZA k:ℝ):ℂ))
          1 α*
         aO (left n)
          (fun k=> ((ZA k:ℝ):ℂ))
          jg α*
         aO (center n)
          (fun k=> ((ZA k:ℝ):ℂ))
          jz α)‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 apply Zq
  (Eventually.of_forall (fun n=>by positivity))
  _ F7
 exact Eventually.of_forall fun n=>
  div_le_div_of_nonneg_right
   (Fe
     (j8 n) (left n) (center n) n
     (NC n) (iQ n) (dK n)
     jg jz
     C8 Pz
     (l5 n) (F5 n) (qZ n))
   (Yb _)
lemma tD (hOMAStop2:_root_.Od)
  (bC residue:ℕ) (f7:0<bC)
  (lower upper :ℕ→ℕ)
  (Qt:∀ n,lower n≤upper n)
  (jO:∀ n,upper n≤n)
  (κ:ℝ) (tj:0<κ)
  (jZ:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (left center :ℕ→Finset ℕ)
  (iQ:∀ n,left n⊆ZC n)
  (dK:∀ n,center n⊆ZC n)
  (a d:ℕ) (ha:0<a) (hd:0<d):
  Tendsto
   (fun n : ℕ=>
    ‖∫ α in gR bC
         (aE n)
         (bZ lower n),
     aO
         (((ZS (lower n) (upper n)).filter
           fun m=>m % bC=residue % bC).filter Z7)
         (fun m=> ((ZA m:ℝ):ℂ))
         1 α*
     aO (left n)
         (fun m=> ((ZA m:ℝ):ℂ))
         (a:ℤ) α*
     aO (center n)
         (fun m=> ((ZA m:ℝ):ℂ))
         (-2*(d:ℤ)) α‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 let j8:ℕ→Finset ℕ:= fun n=>
  (ZS (lower n) (upper n)).filter
    fun m=>m % bC=residue % bC
 let l5:ℕ→ Set ℝ:= fun n=>
  gR bC
   (aE n)
   (bZ lower n)
 let c5:ℕ→ℂ:=
  fun m=> ((ZA m:ℝ):ℂ)
 have NC:∀ n,j8 n⊆ZS 0 n:=by
  intro n m hm
  obtain ⟨aj5,_⟩:=ZB.mp hm
  obtain ⟨aoj,aj6⟩:=Z9.mp aj5
  exact Z9.mpr ⟨by omega,aj6.trans (jO n)⟩
 have aj7:(a:ℤ)≠0:=by exact_mod_cast ha.ne'
 have aj8:(-2*(d:ℤ))≠0:=by
  have:(d:ℤ)≠0:=by exact_mod_cast hd.ne'
  exact mul_ne_zero (by norm_num) this
 have MW:=
  (y3 (hOMAStop2:=hOMAStop2))
    bC residue f7 lower upper Qt jO
    κ tj jZ left center iQ dK a d ha hd
 have Kp :=
  xP
   j8 left center NC iQ dK
   (a:ℤ) (-2*(d:ℤ)) aj7 aj8 l5
   (fun n=>vY
     bC (aE n)
      (bZ lower n))
   (fun n=>Zu)
 have vW : Tendsto
   (fun n : ℕ =>
    ‖∫ α in l5 n,
         aO (j8 n) c5 1 α*
          aO (left n) c5 (a:ℤ) α*
          aO (center n) c5
            (-2*(d:ℤ)) α‖ /(n:ℝ)^2+
    ‖(∫ α in l5 n,
         aO (j8 n) c5 1 α*
          aO (left n) c5 (a:ℤ) α*
          aO (center n) c5
            (-2*(d:ℤ)) α) -
     (∫ α in l5 n,
         aO ((j8 n).filter Z7)
          c5 1 α*
          aO (left n) c5 (a:ℤ) α*
          aO (center n) c5
            (-2*(d:ℤ)) α)‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
  simpa[j8,l5,c5] using MW.add Kp
 apply Zq
  (Eventually.of_forall (fun n=>by positivity)) _ vW
 exact Eventually.of_forall fun n=>by
  let full:ℂ:= ∫ α in l5 n,
   aO (j8 n) c5 1 α*
    aO (left n) c5 (a:ℤ) α*
    aO (center n) c5 (-2*(d:ℤ)) α
  let zD:ℂ:= ∫ α in l5 n,
   aO ((j8 n).filter Z7) c5 1 α*
    aO (left n) c5 (a:ℤ) α*
    aO (center n) c5 (-2*(d:ℤ)) α
  have abt: ‖zD‖ ≤ ‖full‖ + ‖full - zD‖ :=by
   calc
    ‖zD‖ = ‖full - (full - zD)‖ :=by ring_nf
    _≤ ‖full‖ + ‖full - zD‖ :=norm_sub_le _ _
  change ‖zD‖ /(n:ℝ)^2≤
   ‖full‖ /(n:ℝ)^2+ ‖full - zD‖ /(n:ℝ)^2
  rw[← add_div]
  exact div_le_div_of_nonneg_right abt (Yb _)
lemma Mc
  (S:Finset ℕ) (b:ℕ→ℕ) (n a:ℕ) (ha:0<a):
  f6 S b n a⊆ZC n:=by
 intro q hq
 obtain ⟨_,iE,_,oP,_⟩:=ZB.mp hq
 have agQ:q≤a*q:=TA q ha
 have jV:0<a*q:=YW ha iE.pos
 exact ZI.mpr (by omega)
lemma K4
  (S:Finset ℕ) (b:ℕ→ℕ) (n d:ℕ) (hd:0<d):
  e9 S b n d⊆ZC n:=by
 intro q hq
 obtain ⟨_,iE,_,oP,_⟩:=ZB.mp hq
 have lO:0<2*d:=YW (by norm_num) hd
 have agQ:q≤(2*d)*q:=
  TA q lO
 have jV:0< (2*d)*q:=
  YW lO iE.pos
 exact ZI.mpr (by omega)
lemma MZ
  (τ ell:ℝ) (n:ℕ)
  (k_:0≤τ) (j3:0≤ell)
  (jG:τ+ell< (1:ℝ)):
  ZU ((τ+ell)*(n:ℝ))≤n:=by
 have r8:0≤(τ+ell)*(n:ℝ):=by positivity
 have Nq:=Vg r8
 have jO:(τ+ell)*(n:ℝ)≤(n:ℝ):=by
  nlinarith[show (0:ℝ)≤(n:ℝ) by positivity]
 exact_mod_cast Nq.trans jO
lemma lA
  (τ:ℝ) (k_:0<τ):
  ∀ᶠ n:ℕ in atTop,
   (τ/2)*(n:ℝ)≤(ZU (τ*(n:ℝ)):ℝ):=by
 filter_upwards
  [(tendsto_atTop.1 (YA (R:=ℝ))
   (2/τ))] with n hn
 have qC:2≤τ*(n:ℝ):=by
  have h:=(Y4 k_).mp hn
  nlinarith
 have Nq:=W0 (τ*(n:ℝ))
 nlinarith
lemma zF (hOMAStop2:_root_.Od)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (J residue a d:ℕ) (τ ell:ℝ)
  (jI:residue∈fo S b J)
  (ha:0<a) (hd:0<d)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n : ℕ =>
    ‖∫ α in gR (∏ s∈S,s)
         (aE n)
         (bZ
            (fun m=>ZU (τ*(m:ℝ))) n),
     dQ
         S b n J residue a d τ ell α‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 classical
 let W:=∏ s∈S,s
 let lower :ℕ→ℕ:= fun n=>ZU (τ*(n:ℝ))
 let upper :ℕ→ℕ:= fun n=>ZU ((τ+ell)*(n:ℝ))
 let left:ℕ→Finset ℕ:= fun n=>
  f6 S b n a
 let center :ℕ→Finset ℕ:= fun n=>
  e9 S b n d
 have Ry:residue<W:=
  ZI.mp (ZB.mp jI).1
 have hW:0<W:=by omega
 have Qt:∀ n,lower n≤upper n:=by
  intro n
  apply W2
  nlinarith[show (0:ℝ)≤(n:ℝ) by positivity]
 have jO:∀ n,upper n≤n:=by
  intro n
  exact MZ
   τ ell n k_.le j3.le (by nlinarith)
 have iQ:∀ n,left n⊆ZC n:=
  fun n=>Mc S b n a ha
 have dK:∀ n,center n⊆ZC n:=
  fun n=>K4 S b n d hd
 have F5:=
  (tD (hOMAStop2:=hOMAStop2))
    W residue hW lower upper Qt jO
    (τ/2) (by positivity)
    (lA τ k_)
    left center iQ dK a d ha hd
 have wJ (n:ℕ):=
  C9
   S b n J residue τ ell jI
 simpa only[W,lower,upper,left,center,
  Zo Ry,
  dQ,wJ] using F5
def wZ
  (S:Finset ℕ) (τ:ℝ) (n:ℕ):Set ℝ:=
 gR (∏ s∈S,s)
  (aE n)
  (bZ
    (fun m=>ZU (τ*(m:ℝ))) n)
def nQ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ s∈S,s).divisors,
  ∑ d ∈(∏ s∈S,s).divisors,
   (∫ α in wZ S τ n,
     dQ S b n J residue a d τ ell α).re
lemma zG (hOMAStop2:_root_.Od)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (J residue:ℕ) (τ ell:ℝ)
  (jI:residue∈fo S b J)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n:ℕ=>
    |nQ
     S b n J residue τ ell| /(n:ℝ)^2)
   atTop (nhds 0):=by
 classical
 let W:=∏ s∈S,s
 have hW:0<W:=by
  have O8:=ZI.mp
   (ZB.mp jI).1
  omega
 have gT (a:ℕ) (ha:a∈W.divisors):0<a:=
  Za (Zi.mp ha).1 hW
 let I:ℕ→ℕ→ℕ→ℂ:= fun n a d=>
  ∫ α in wZ S τ n,
   dQ S b n J residue a d τ ell α
 have EU (a:ℕ) (ha:a∈W.divisors)
   (d:ℕ) (hd:d∈W.divisors):
   Tendsto (fun n:ℕ=> ‖I n a d‖ /(n:ℝ)^2)
    atTop (nhds 0):=by
  exact (zF (hOMAStop2:=hOMAStop2))
   S b J residue a d τ ell jI
   (gT a ha) (gT d hd) k_ j3 jG
 have LQ (a:ℕ) (ha:a∈W.divisors):
   Tendsto
    (fun n:ℕ=>
     ∑ d∈W.divisors, ‖I n a d‖ /(n:ℝ)^2)
    atTop (nhds 0):=by
  simpa using tendsto_finsetSum
   (f:= fun d n=> ‖I n a d‖ /(n:ℝ)^2)
   (a:= fun _=> (0:ℝ)) W.divisors (EU a ha)
 have vW :
   Tendsto
    (fun n:ℕ=>
     ∑ a∈W.divisors,∑ d∈W.divisors,
      ‖I n a d‖ /(n:ℝ)^2)
    atTop (nhds 0):=by
  simpa using tendsto_finsetSum
   (f := fun a n=>
     ∑ d∈W.divisors, ‖I n a d‖ /(n:ℝ)^2)
   (a:= fun _=> (0:ℝ)) W.divisors LQ
 apply Zq
  (Eventually.of_forall (fun n=>by positivity)) _ vW
 exact Eventually.of_forall fun n=>by
  have ko:
    |∑ a∈W.divisors,∑ d∈W.divisors,(I n a d).re| ≤
     ∑ a∈W.divisors, |∑ d∈W.divisors,(I n a d).re| :=
   YU
    (fun a=> ∑ d∈W.divisors,(I n a d).re) W.divisors
  have kA:
    (∑ a∈W.divisors, |∑ d∈W.divisors,(I n a d).re|)≤
      ∑ a∈W.divisors,∑ d∈W.divisors, |(I n a d).re| :=by
   apply ZP
   intro a ha
   exact YU
    (fun d=> (I n a d).re) W.divisors
  have LW:
    (∑ a∈W.divisors,∑ d∈W.divisors, |(I n a d).re|)≤
      ∑ a∈W.divisors,∑ d∈W.divisors, ‖I n a d‖ :=by
   apply ZP
   intro a ha
   apply ZP
   intro d hd
   exact Xk (I n a d)
  have aaE:=ko.trans (kA.trans LW)
  change
   |∑ a ∈W.divisors,∑ d∈W.divisors,(I n a d).re| /
     (n:ℝ)^2≤
    ∑ a∈W.divisors,∑ d∈W.divisors,
     ‖I n a d‖ /(n:ℝ)^2
  calc
   _ ≤ (∑ a∈W.divisors,∑ d∈W.divisors, ‖I n a d‖)/
     (n:ℝ)^2:=
    div_le_div_of_nonneg_right aaE (Yb _)
   _ =_:=by
    simp_rw[Yt]
def o4
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ s∈S,s).divisors,
  ∑ d ∈ (∏ s∈S,s).divisors,
   (∫ α in ZR (0:ℝ) 1 \
      wZ S τ n,
     dQ S b n J residue a d τ ell α).re
lemma xQ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue:ℕ) (τ ell:ℝ)
  (k_:0≤τ) (j3:0≤ell):
  jQ S b n J τ ell residue=
   o4
    S b n J residue τ ell+
   nQ
    S b n J residue τ ell:=by
 exact xO
  S b n J residue
  (aE n)
  (bZ
    (fun m=>ZU (τ*(m:ℝ))) n)
  τ ell k_ j3
def m4 : Prop :=
 ∃ c : ℝ, 0 < c ∧
  ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
   (∀ s∈S,s.Prime∧3<s∧J<s∧b s % s≠0)→
   0 < τ → 0 <ell→τ+ell<1/10→
     ∀ᶠ n : ℕ in Xn,
      ∀ residue∈fo S b J,
           c * d7 S b residue *
             ell*(n:ℝ)^2≤
            o4
             S b n J residue τ ell
lemma sK (hOMAStop2:_root_.Od)
  (sw:m4):
  qw:=by
 classical
 obtain ⟨c,hc,sw⟩:=sw
 refine ⟨c /2,by positivity,?_⟩
 intro S b J τ ell aR k_ j3 jG
 have F5 :
   ∀ᶠ n : ℕ in atTop,
       ∀ residue∈fo S b J,
        |nQ
         S b n J residue τ ell| /(n:ℝ)^2<
         (c /2)*d7 S b residue *ell:=by
  apply (XL
   (fo S b J)).mpr
  intro residue jI
  apply (tendsto_order.1
   ((zG (hOMAStop2:=hOMAStop2))
       S b J residue τ ell jI k_ j3 jG)).2
  have Ol:0<d7 S b residue:=
   wN S b residue
       (fun s hs=> (aR s hs).2.1)
  positivity
 filter_upwards
  [sw S b J τ ell aR k_ j3 jG,
   F5,eventually_ge_atTop 1] with n aj9 aj_ hn
 intro residue jI
 have Rg:0< (n:ℝ):=by exact_mod_cast hn
 have Kp:=aj_ residue jI
 have aok :
   |nQ
       S b n J residue τ ell| <
        ((c /2)*d7
          S b residue *ell)*(n:ℝ)^2:=
  (div_lt_iff₀ (UL Rg)).mp Kp
 rw [xQ
  S b n J residue τ ell k_.le j3.le]
 have aaV:=aj9 residue jI
 have Rh:=
  neg_abs_le (nQ
   S b n J residue τ ell)
 nlinarith
end Erdos689
end
section
open Finset
namespace Erdos689
def jT (p:ℕ):ℝ:=
 (p:ℝ)*((p:ℝ) - 2)/((p:ℝ) - 1)^2
lemma qE
  (p:ℕ) (hp:1<p):
  jT p=
   1 - 1/((p:ℝ) - 1)^2:=by
 have qU:(1:ℝ)<p:=by exact_mod_cast hp
 have bR:(p:ℝ) - 1≠0:=by linarith
 unfold jT
 field_simp
 ring
lemma IG
  (T:Finset ℕ) (qC:∀ p∈T,2<p):
  (1/2:ℝ)≤∏ p∈T,jT p:=by
 classical
 let abT:=T.image fun p=>p - 1
 have aiX:∀ j∈abT,2≤j:=by
  intro j hj
  obtain ⟨p,hp,rfl⟩:=Ze.mp hj
  have h:=qC p hp
  omega
 have O5:=EZ abT aiX
 have Qk:
   Ur (fun p:ℕ=>p - 1) (↑T:Set ℕ):=by
  intro p hp q hq m9
  change p - 1=q - 1 at m9
  have hp':=qC p (YD.mp hp)
  have Kk:=qC q (YD.mp hq)
  omega
 have jV:
   (∏ j∈abT,(1 - 1/(j:ℝ)^2))=
     ∏ p∈T,jT p:=by
  dsimp[abT]
  rw[VG Qk]
  apply YM rfl
  intro p hp
  rw [qE
   p (by have:=qC p hp; omega)]
  have oZ:((p - 1:ℕ):ℝ)=(p:ℝ) - 1:=by
   rw[Y0 (by have:=qC p hp; omega)]
   norm_num
  rw[oZ]
 exact jV▸O5
end Erdos689
end
section
open Finset
namespace Erdos689
def i7
  (bC:ℕ) (b7:ℤ):ℂ:=
 ∑ r ∈(ZC bC).filter
   (fun r=>ZQ r bC=1),
  GoldbachChain.e ((b7:ℝ)*r/bC)
lemma kB
  (bC:ℕ) (b7:ℤ)
  (f7:0<bC)
  (qA:YK b7 bC=1):
  i7 bC b7=
   (ZF bC:ℂ):=by
 exact GoldbachChain.MinorArc.PO
  b7 bC f7 qA
lemma l9
  (b7 bC:ℕ)
  (qA:ZD b7 bC):
  YK (b7:ℤ) bC=1:=by
 simpa[ZD] using qA
lemma M4
  (b7 bC:ℕ)
  (qA:ZD b7 bC):
  YK (-(b7:ℤ)) bC=1:=by
 simpa using l9
  b7 bC qA
def dY
  (p a d h:ℕ):ℂ:=
 i7 p (h:ℤ)*
  i7 p ((a*h:ℕ):ℤ)*
  i7 p (-(2*d*h:ℕ):ℤ)
end Erdos689
end
section
open Finset
namespace Erdos689
lemma wO
  (bC:ℕ):
  ((ZC bC).filter
    (fun h=>ZQ h bC=1)).card=
      ZT bC:=by
 rw[UB]
 congr 1
 ext h
 simp[ZD,WG]
lemma F8
  (bC a d h:ℕ)
  (f7:0<bC)
  (sL:ZD bC (2*a*d))
  (qA:ZD h bC):
  dY bC a d h=
   (ZF bC:ℂ)^3:=by
 have ae2:ZD a bC:=by
  apply sL.symm.coprime_dvd_left
  refine ⟨2*d,?_⟩
  ring
 have ae3:ZD (2*d) bC:=by
  apply sL.symm.coprime_dvd_left
  refine ⟨a,?_⟩
  ring
 have hah:ZD (a*h) bC:=ae2.mul_left qA
 have hdh:ZD (2*d*h) bC:=
  ae3.mul_left qA
 unfold dY
 rw [kB
   bC (h:ℤ) f7
    (l9 h bC qA),
  kB
   bC ((a*h:ℕ):ℤ) f7
    (l9 (a*h) bC hah),
  kB
   bC (-(2*d*h:ℕ):ℤ) f7
    (M4
      (2*d*h) bC hdh)]
 ring
lemma NW
  (bC a d:ℕ)
  (f7:0<bC)
  (sL:ZD bC (2*a*d)):
  (∑ h ∈ (ZC bC).filter
     (fun h=>ZQ h bC=1),
    dY bC a d h)=
     (ZT bC:ℂ)*
      (ZF bC:ℂ)^3:=by
 calc
  (∑ h ∈ (ZC bC).filter
     (fun h=>ZQ h bC=1),
    dY bC a d h)=
     ∑ _h ∈(ZC bC).filter
       (fun h=>ZQ h bC=1),
      (ZF bC:ℂ)^3:=by
    apply ZG rfl
    intro h hh
    exact F8
     bC a d h f7 sL (ZB.mp hh).2
  _ = (ZT bC:ℂ)*
     (ZF bC:ℂ)^3:=by
    rw [YQ,XB,
     wO bC]
lemma DZ
  (bC:ℕ):
  (ZF bC:ℂ)^3=
   (ZF bC:ℂ):=by
 obtain iO | m_ | Md:=
  WU bC
 · rw[iO]
   norm_num
 · rw[m_]
   norm_num
 · rw[Md]
   norm_num
lemma Jp
  (bC a d:ℕ)
  (f7:0<bC)
  (sL:ZD bC (2*a*d)):
  (∑ h ∈(ZC bC).filter
     (fun h=>ZQ h bC=1),
    dY bC a d h)/
     (ZT bC:ℂ)^3=
    (ZF bC:ℂ)/
     (ZT bC:ℂ)^2:=by
 rw [NW
  bC a d f7 sL,
  DZ bC]
 have QW:(ZT bC:ℂ)≠0:=by
  exact_mod_cast (Y9.mpr f7).ne'
 field_simp
def kW:
  ArithmeticFunction ℝ:=
 ⟨fun bC=>
  (ZF bC:ℝ)/
   (ZT bC:ℝ)^2,by simp⟩
lemma j4
 (bC:ℕ):
 kW bC=
  (ZF bC:ℝ)/
   (ZT bC:ℝ)^2:=rfl
lemma DA:
  kW.IsMultiplicative:=by
 refine ⟨?_,?_⟩
 · simp[j4]
 · intro left right cI
   simp only[j4]
   rw [Y5.2 cI,
    WA cI]
   push_cast
   rw[mul_pow,mul_div_mul_comm]
lemma K5
  (p:ℕ) (hp:p.Prime):
  kW p=
   -(1:ℝ)/((p:ℝ) - 1)^2:=by
 rw [j4,
  XE hp,
  Xq hp]
 push_cast[Y0 hp.one_le]
 ring
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
lemma K6
  (bC:ℕ):
  GoldbachChain.MajorArcMainTerm.KX bC 1=
   ZF bC:=by
 rcases WM bC with rfl | f7
 · simp[GoldbachChain.MajorArcMainTerm.KX]
 · have ady:
     i7 bC (1:ℤ)=
      GoldbachChain.MajorArcMainTerm.O3 bC 1:=by
    unfold i7
     GoldbachChain.MajorArcMainTerm.O3
    simp
   have Ao:=kB
    bC 1 f7 (by simp)
   rw [ady,
    GoldbachChain.MajorArcMainTerm.Ov
     bC 1 f7]at Ao
   exact_mod_cast Ao
lemma IL
  (bC:ℕ):
  kW bC=
   GoldbachChain.MajorArcMainTerm.aeQ 1 bC:=by
 rw [j4,
  GoldbachChain.MajorArcMainTerm.abo,
  K6 bC]
 obtain iO | m_ | Md:=
  WU bC
 · rw[iO]
   norm_num
 · rw[m_]
   norm_num
 · rw[Md]
   norm_num
lemma Da:
  Summable (fun bC:ℕ=>
   ‖kW bC‖):=by
 simpa only[IL] using
  GoldbachChain.MajorArcMainTerm.acI 1 (by norm_num)
def aW
  (b8:ℕ):ArithmeticFunction ℝ:=
 ⟨fun bC=>if ZD bC b8 then
  kW bC else 0,by
       simp⟩
lemma jv
 (b8 bC:ℕ):
 aW b8 bC=
  if ZD bC b8 then
   kW bC else 0:=rfl
lemma qG
  (b8:ℕ):
  (aW b8).IsMultiplicative:=by
 refine ⟨?_,?_⟩
 · simp[jv,
    j4]
 · intro left right cI
   simp only[jv,
    Ud]
   by_cases iQ:ZD left b8<;>
    by_cases jP:ZD right b8
   · rw [if_pos ⟨iQ,jP⟩,if_pos iQ,if_pos jP]
     exact DA.2
      cI
   · rw [if_neg (by tauto),if_pos iQ,if_neg jP,
      mul_zero]
   · rw [if_neg (by tauto),if_neg iQ,if_pos jP,
      zero_mul]
   · rw [if_neg (by tauto),if_neg iQ,if_neg jP,
      zero_mul]
lemma jR
  (b8:ℕ):
  Summable (fun bC:ℕ=>
   ‖aW b8 bC‖):=by
 apply V5
  (fun bC=>norm_nonneg
    (aW b8 bC))
  _ Da
 intro bC
 rw[jv]
 split<;>simp
lemma B5
  (b8 p exponent:ℕ)
  (hp:p.Prime) (anc:2≤exponent):
  aW b8
   (p^exponent)=0:=by
 rw[jv]
 split
 · rw [j4,
    Xj]
   · norm_num
   · rw[Nat.squarefree_pow_iff hp.ne_one (by omega)]
     rintro ⟨_,m_⟩
     omega
 · rfl
lemma Jq
  (b8 p:ℕ) (hp:p.Prime):
  (∑' exponent:ℕ,
   aW b8
    (p^exponent))=
   1+aW b8 p:=by
 have aR:∀ exponent∉({0,1}:Finset ℕ),
   aW b8
    (p^exponent)=0:=by
  intro exponent hnot
  simp only[XS,Finset.mem_singleton]at hnot
  push Not at hnot
  exact B5
   b8 p exponent hp (by omega)
 rw [tsum_eq_sum aR,Finset.sum_pair (by norm_num),
  pow_zero,pow_one,
  (qG b8).1]
lemma D3
  (b8 p:ℕ) (hp:p.Prime):
  1 + aW b8 p=
   if ZD p b8 then
    jT p else 1:=by
 rw[jv]
 split
 · rw [K5 p hp,
    qE
     p hp.one_lt]
   ring
 · ring
lemma w5
  (b8:ℕ) (Qy:2∣b8)
  (Sm:Finset Xy):
  (1 / 2 :ℝ)≤
   ∏ p ∈Sm,
    (1 +aW b8
      (p:ℕ)):=by
 classical
 let acU:Finset Xy:=
  Sm.filter fun p=>ZD (p:ℕ) b8
 let abe:Finset ℕ:=
  acU.image fun p:Xy=> (p:ℕ)
 have PI :
   (∏ p ∈Sm,
     (1 +aW b8
       (p:ℕ)))=
     ∏ p∈acU,jT (p:ℕ):=by
  calc
   (∏ p ∈ Sm,
     (1 + aW b8
       (p:ℕ)))=
       ∏ p∈Sm,if ZD (p:ℕ) b8 then
        jT (p:ℕ) else 1:=by
       apply YM rfl
       intro p hp
       exact D3
        b8 (p:ℕ) p.2
   _ = ∏ p ∈acU,
     jT (p:ℕ):=by
     exact (TK
      (fun p:Xy=>ZD (p:ℕ) b8)
      (fun p:Xy=>jT
       (p:ℕ))).symm
 have Db:
   (∏ p∈acU,jT (p:ℕ))=
     ∏ p∈abe,jT p:=by
  dsimp[abe]
  rw[VG]
  intro p hp q hq nW
  exact Sd nW
 rw[PI,Db]
 apply IG
 intro p hp
 obtain ⟨q,hq,nW⟩:=Ze.mp hp
 have QX:=q.2
 have ahV:ZD (q:ℕ) b8:=
  (ZB.mp hq).2
 have aoL:(q:ℕ)≠2:=by
  intro oI
  have akb:ZD 2 b8:=by
   simpa[oI] using ahV
  have m_:b8.gcd 2=1:=akb.symm
  have aol:b8.gcd 2=2:=SU Qy
  omega
 have aoM:=QX.two_le
 omega
lemma D4
  (b8:ℕ) (Qy:2∣b8):
  (1 / 2:ℝ)≤
   ∑' bC:ℕ,
    aW b8 bC:=by
 have jV :
   HasProd (fun p:Xy=>
     1 +aW b8
      (p:ℕ))
    (∑' bC:ℕ,
     aW b8 bC):=by
  have alo:=
   VR
    (qG b8)
    (jR b8)
  have Ol :
    (fun p :Xy=>
      ∑' exponent:ℕ,
       aW b8
          ((p:ℕ)^exponent))=
      (fun p:Xy=>
       1 +aW b8
          (p:ℕ)):=by
   funext p
   exact Jq
    b8 (p:ℕ) p.2
  rwa[Ol]at alo
 exact ge_of_tendsto jV
  (Filter.Eventually.of_forall fun Sm=>
    w5
     b8 Qy Sm)
lemma lT
  (b8:ℕ):
  Tendsto
   (fun bD:ℕ=>
    ∑ bC∈ZM 1 bD,
     aW b8 bC)
   atTop
   (nhds (∑' bC:ℕ,
     aW b8 bC)):=by
 have D5:
   Summable (fun bC:ℕ=>
    aW b8 bC):=
  summable_norm_iff.mp
   (jR b8)
 have O8:=
  D5.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
 change Tendsto
  (fun bD:ℕ=>
   ∑ bC∈ZC (bD +1),
    aW b8 bC)
  atTop
  (nhds (∑' bC:ℕ,
    aW b8 bC)) at O8
 have agW :
   (fun bD:ℕ=>
     ∑ bC∈ZC (bD +1),
      aW b8 bC)=
     (fun bD:ℕ=>
      ∑ bC∈ZM 1 bD,
         aW b8 bC):=by
  funext bD
  have akc:ZC (bD +1)=
    insert 0 (ZM 1 bD):=by
   ext bC
   simp only[ZI,XS,ZK]
   omega
  rw[akc,VF (by simp)]
  simp
 rw[agW]at O8
 exact O8
lemma vN
  (b8:ℕ) (Qy:2∣b8):
  ∀ᶠ bD :ℕ in atTop,
   (1 / 4:ℝ)≤
    ∑ bC∈ZM 1 bD,
     aW b8 bC:=by
 have alp:=
  lT
   b8
 have gT :
   (1 / 4:ℝ)<
    ∑' bC:ℕ,
     aW b8 bC:=
  lt_of_lt_of_le (by norm_num)
   (D4
     b8 Qy)
 filter_upwards [(tendsto_order.1 alp).1 _ gT]
  with bD dM
 exact dM.le
lemma vE
  (b8:ℕ) (Qy:2∣b8):
  ∀ᶠ n : ℕ in atTop,
   (1 / 4:ℝ)≤
    ∑ bC∈ZM 1 (aE n),
     aW b8 bC:=by
 exact g9.eventually
  (vN
    b8 Qy)
end Erdos689
end
section
open scoped Nat ArithmeticFunction Classical ArithmeticFunction.zeta
 ArithmeticFunction.omega
open BoundingSieve SelbergSieve
noncomputable section
namespace Sieve
lemma qH (s:Finset ℕ) (h:∀ p∈s,p.Prime):
  Squarefree (∏ p∈s,p):=by
 refine Iff.mpr VK ?_
 intro p hp; by_contra agX
 by_cases hps:p∈s
 · rw [←Finset.mul_prod_erase (a:=p) (h:=hps),mul_dvd_mul_iff_left (Z7.ne_zero hp)]
    at agX
   obtain ⟨q,hq⟩:=hp.prime.exists_mem_finset_dvd agX
   rw[Tx]at hq
   exact hq.1.1<| symm<| (Z5 hp (h q hq.1.2)).mp hq.2
 · have:p∣∏ p∈s,p:=Trans.trans (dvd_mul_right p p) agX
   obtain ⟨q,hq⟩:=hp.prime.exists_mem_finset_dvd this
   have m9:p=q:=by
    rw[←Z5 hp (h q hq.1)]
    exact hq.2
   rw[m9]at hps; exact hps hq.1
namespace CompletelyMultiplicative
open ArithmeticFunction
end CompletelyMultiplicative
open ArithmeticFunction
end Sieve
end
end
section
namespace Erdos689
lemma wP {s:ℝ}
  (m_:s≠1):
  s *(s - 3)/(s - 1)^2+1/(s - 1)=
   1 - 2/(s - 1)^2:=by
 have aaO:s - 1≠0:=sub_ne_zero.mpr m_
 field_simp
 ring
lemma og
  {K:Type*} [Field K] (y b:K) (oI:(2:K)≠0):
  (2:K)*y=b↔y=b/2:=by
 rw[mul_comm]
 exact (eq_div_iff oI).symm
def v9
  {ι:Type*} [Fintype ι] (a:ι→ℕ)
  (cI:Pairwise fun i j=> (a i).Coprime (a j))
  (T:∀ i,Finset (ZMod (a i))):
  Finset (ZMod (∏ i,a i)):=by
 classical
 exact (TV T).image (Y3 a cI).symm
lemma OJ
  {ι:Type*} [Fintype ι] (a:ι→ℕ)
  (cI:Pairwise fun i j=> (a i).Coprime (a j))
  (T:∀ i,Finset (ZMod (a i))) (y:ZMod (∏ i,a i)):
  y ∈v9 a cI T↔
    ∀ i,(Y3 a cI y i)∈T i:=by
 classical
 change y∈(TV T).image
  (Y3 a cI).symm↔_
 rw[Ze]
 constructor
 · rintro ⟨f,hf,rfl⟩
   intro i
   rw[(Y3 a cI).apply_symm_apply]
   exact Ue.mp hf i
 · intro hy
   refine ⟨Y3 a cI y,
    Ue.mpr hy,?_⟩
   exact (Y3 a cI).symm_apply_apply y
lemma PL
  {ι:Type*} [Fintype ι] (a:ι→ℕ)
  (cI:Pairwise fun i j=> (a i).Coprime (a j))
  (T:∀ i,Finset (ZMod (a i))):
  (v9 a cI T).card=
    ∏ i,(T i).card:=by
 classical
 unfold v9
 rw [VY _
  (Y3 a cI).symm.injective,
  Fintype.card_piFinset]
lemma K7
  (S:Finset ℕ) (iE:∀ p∈S,p.Prime):
  Pairwise fun (p q:S)=>
   (p:ℕ).Coprime (q:ℕ):=by
 intro p q LO
 have hp:(p:ℕ).Prime:=iE p p.property
 have hq:(q:ℕ).Prime:=iE q q.property
 apply hp.coprime_iff_not_dvd.mpr
 intro pC
 exact LO (Sd ((Z5 hp hq).mp pC))
lemma D6
  (S:Finset ℕ) (iE:∀ p∈S,p.Prime):
  (∏ p∈S,p).divisors=
    S.powerset.image fun T=> ∏ p∈T,p:=by
 classical
 have agY:Squarefree (∏ p∈S,p):=
  Sieve.qH S iE
 have alq:(∏ p∈S,p)≠0:=agY.ne_zero
 ext d
 rw[Zi,Ze]
 constructor
 · rintro ⟨hd,_⟩
   have anR:Squarefree d:=XG hd agY
   refine ⟨d.primeFactors,XD.mpr ?_,?_⟩
   · rw[← YF iE]
     exact Xx hd alq
   · exact VL anR
 · rintro ⟨T,hT,rfl⟩
   exact ⟨Finset.prod_dvd_prod_of_subset T S id
    (XD.mp hT),alq⟩
lemma Fh
  (S:Finset ℕ) (iE:∀ p∈S,p.Prime):
  Ur (fun T:Finset ℕ=> ∏ p∈T,p)
   (↑S.powerset:Set (Finset ℕ)):=by
 intro T hT U hU m9
 have amE:T⊆S:=XD.mp (YD.mp hT)
 have amF:U⊆S:=XD.mp (YD.mp hU)
 have akd:∀ p∈T,p.Prime:=
  fun p hp=>iE p (amE hp)
 have ake:∀ p∈U,p.Prime:=
  fun p hp=>iE p (amF hp)
 have vk:= congrArg Nat.primeFactors m9
 rwa[YF akd,
  YF ake]at vk
lemma BW
  (S:Finset ℕ) (iE:∀ p∈S,p.Prime) (f:ℕ→ℝ):
  (∑ d∈(∏ p∈S,p).divisors,f d)=
    ∑ T∈S.powerset,f (∏ p∈T,p):=by
 classical
 rw [D6 S iE,
  Ty]
 intro T hT U hU m9
 exact Fh S iE
  (YD.mpr hT) (YD.mpr hU) m9
end Erdos689
end
section
open Finset
open Filter
namespace Erdos689
lemma o5
  (S:Finset ℕ) (b:ℕ→ℕ) (c t r :ℕ)
  (jI:t % (∏ s∈S,s)=r):
  e6 S b (c*t)=e6 S b (c*r):=by
 unfold e6
 congr 1
 ext p
 simp only[ZB]
 constructor
 · rintro ⟨hp,R8⟩
   refine ⟨hp,?_⟩
   have pC:p∣∏ s∈S,s:=
    Z6 (fun s:ℕ=>s) hp
   have pD:t % p=r % p:=by
    calc
     t % p=(t % (∏ s∈S,s)) % p:=
      (YI t pC).symm
     _=r % p:=by rw[jI]
   have aaW:(c*t) % p=(c*r) % p:=by
    simp[Yj,pD]
   change b p % p=(c*t) % p at R8
   change b p % p=(c*r) % p
   exact R8.trans aaW
 · rintro ⟨hp,R8⟩
   refine ⟨hp,?_⟩
   have pC:p∣∏ s∈S,s:=
    Z6 (fun s:ℕ=>s) hp
   have pD:t % p=r % p:=by
    calc
     t % p=(t % (∏ s∈S,s)) % p:=
      (YI t pC).symm
     _=r % p:=by rw[jI]
   have aaW:(c*t) % p=(c*r) % p:=by
    simp[Yj,pD]
   change b p % p=(c*r) % p at R8
   change b p % p=(c*t) % p
   exact R8.trans aaW.symm
end Erdos689
end
section
open Finset
namespace Erdos689
lemma oA
  (a d z q₀ r₀ k:ℕ)
  (pO:2*d*r₀=a*q₀+z):
  a *(q₀+(2*d)*k)+z=
   (2*d)*(r₀+a*k):=by
 calc
  a * (q₀+(2*d)*k)+z=
   (a*q₀+z)+(2*d)*(a*k):=by ring
  _=(2*d)*r₀+(2*d)*(a*k):=by rw[← pO]
  _=(2*d)*(r₀+a*k):=by ring
def t9
  (S:Finset ℕ) (b:ℕ→ℕ) (z a d q₀ k:ℕ):Prop:=
 e6 S b (2*a*(q₀+2*d*k))=0∧
  e6 S b (2*(a*(q₀+2*d*k)+z))=0
def oQ
  (S:Finset ℕ) (b:ℕ→ℕ) (z a d q₀:ℕ):Finset ℕ:=by
 classical
 exact (ZC (∏ s∈S,s)).filter fun k=>
  t9 S b z a d q₀ k
lemma lC
  (S:Finset ℕ) (b:ℕ→ℕ) (x y:ℕ)
  (pD:x % (∏ s∈S,s)=y % (∏ s∈S,s)):
  e6 S b x =e6 S b y:=by
 have iQ:= o5
  S b 1 x (x % (∏ s∈S,s)) rfl
 have jP:= o5
  S b 1 y (y % (∏ s∈S,s)) rfl
 calc
  e6 S b x =e6 S b (x % (∏ s∈S,s)):=by
   simpa using iQ
  _=e6 S b (y % (∏ s∈S,s)):=by rw[pD]
  _=e6 S b y:=by simpa using jP.symm
end Erdos689
end
section
namespace Erdos689
def kR
  (K:Type*) [Field K] [Fintype K] (z b:K):Finset K:=by
 classical
 exact YJ.filter fun x =>
  x ≠0∧x+z≠0∧
   (2:K)*x≠b∧(2:K)*(x+z)≠b
lemma tJ
  {K:Type*} [Field K] [Fintype K] [DecidableEq K]
  (z b:K) (oI:(2:K)≠0):
  kR K z b=
    (((YJ.erase 0).erase (-z)).erase
      (b/2)).erase (b/2 - z):=by
 classical
 ext x
 simp only[kR,ZB,
  YY,true_and,Tx]
 have ko:(2:K)*x≠b↔x≠b/2:=
  not_congr (og x b oI)
 have kA:(2:K)*(x+z)≠b↔x≠b/2 - z:=by
  constructor
  · intro h m9
    apply h
    apply (og (x+z) b oI).mpr
    linear_combination m9
  · intro h m9
    apply h
    have Pa:=
     (og (x+z) b oI).mp m9
    linear_combination Pa
 have Sz:x+z≠0↔x≠ -z:=by
  constructor
  · intro h m9
    apply h
    rw[m9]
    simp
  · intro h m9
    apply h
    linear_combination m9
 rw[ko,kA,Sz]
 tauto
lemma Pd
  {K:Type*} [Field K] (x:K)
  (oI:(2:K)≠0) (hx:x≠0):
  -x≠x:=by
 intro m9
 have anS:x+x =0:=by
  linear_combination -m9
 have iO:(2:K)*x =0:=by
  simpa[two_mul] using anS
 exact (mul_ne_zero oI hx) iO
lemma K8
  {K:Type*} [Field K] [Fintype K]
  (b:K) (oI:(2:K)≠0) (hb:b≠0):
  (kR K (b/2) b).card=
    UJ K - 3:=by
 classical
 have hc:b/(2:K)≠0:=Tv hb oI
 have aeN: -(b/(2:K))≠b/2:=
  Pd (b/2) oI hc
 rw[tJ (b/2) b oI]
 rw[sub_self,Finset.erase_eq_of_notMem (by simp)]
 have acV:b/(2:K)∈
   (YJ.erase 0).erase (-(b/2)):=by
  simp[hc,Ne.symm aeN]
 have adI: -(b/(2:K))∈YJ.erase 0:=by
  simp[hc]
 rw [Z4 acV,
  Z4 adI,
  Z4 (YY (0:K)),
  VZ]
 omega
lemma IQ
  {K:Type*} [Field K] [Fintype K]
  (b:K) (oI:(2:K)≠0) (hb:b≠0):
  (kR K (-(b/2)) b).card=
    UJ K - 3:=by
 classical
 have hc:b/(2:K)≠0:=Tv hb oI
 have aaG:b/2 - -(b/2)≠0:=by
  intro h
  have aaW:(2:K)*(b/2)=0:=by
   linear_combination h
  exact (mul_ne_zero oI hc) aaW
 have anT:b/2 - -(b/2)≠b/2:=by
  intro h
  apply hc
  linear_combination h
 rw[tJ (-(b/2)) b oI]
 simp only[neg_neg,sub_neg_eq_add,Finset.erase_idem]
 have aiY:b/2+b/2≠(0:K):=by
  simpa[sub_neg_eq_add] using aaG
 have amG:b/2+b/2≠b/2:=by
  simpa[sub_neg_eq_add] using anT
 have agZ:b/2+b/2∈
   (YJ.erase 0).erase (b/2):=by
  simp[aiY,amG]
 have acV:b/(2:K)∈YJ.erase 0:=by
  simp[hc]
 rw [Z4 agZ,
  Z4 acV,
  Z4 (YY (0:K)),
  VZ]
 omega
lemma K9
  {K:Type*} [Field K] [Fintype K]
  (z b:K) (oI:(2:K)≠0) (hb:b≠0)
  (hz:z≠0) (RM:z≠b/2)
  (Md:z≠ -(b/2)):
  (kR K z b).card=
    UJ K - 4:=by
 classical
 have hc:b/(2:K)≠0:=Tv hb oI
 have aiZ: -z≠0:=neg_ne_zero.mpr hz
 have amH:b/(2:K)≠ -z:=by
  intro m9
  apply Md
  linear_combination m9
 have ag0:b/2 - z≠(0:K):=by
  intro m9
  apply RM
  exact (sub_eq_zero.mp m9).symm
 have ahW:b/2 - z≠ -z:=by
  intro m9
  apply hc
  linear_combination m9
 have akf:b/2 - z≠b/2:=by
  intro m9
  apply hz
  exact sub_eq_self.mp m9
 rw[tJ z b oI]
 have ahX:b/2 - z∈
   ((YJ.erase 0).erase (-z)).erase (b/2):=by
  simp[ag0,ahW,akf]
 have acV:b/(2:K)∈
   (YJ.erase 0).erase (-z):=by
  simp[hc,amH]
 have adI: -z∈YJ.erase (0:K):=by
  simp[aiZ]
 rw [Z4 ahX,
  Z4 acV,
  Z4 adI,
  Z4 (YY (0:K)),
  VZ]
 omega
lemma NX
  (p:ℕ) [Fact p.Prime] (hp:p.Prime) (aaX:p≠2)
  (z b:ZMod p) (hz:z≠0) (hb:b≠0):
  (kR (ZMod p) z b).card=
    if z=b/2∨z= -(b/2) then p - 3 else p - 4:=by
 have oI:(2:ZMod p)≠0:=by
  intro iO
  have pC:=(Zd 2 p).mp iO
  exact aaX ((Z5 hp YG).mp pC)
 split_ifs with S5
 · rcases S5 with RM | Md
   · subst z
     simpa using K8 b oI hb
   · subst z
     simpa using IQ b oI hb
 · have RM:z≠b/2:= fun h=>S5 (Or.inl h)
   have Md:z≠ -(b/2):= fun h=>S5 (Or.inr h)
   simpa using K9
    z b oI hb hz RM Md
def mK
  (p z b:ℕ):Finset (ZMod p):=
 if hp:p.Prime then
  letI:Fact p.Prime:=⟨hp⟩
  kR (ZMod p)
   (z:ZMod p) (b:ZMod p)
 else ∅
lemma M5
  (p z b:ℕ) (hp:p.Prime) (aaX:p≠2)
  (hz:(z:ZMod p)≠0) (hb:(b:ZMod p)≠0):
  (mK p z b).card=
    if (2:ZMod p)*(z:ZMod p)=(b:ZMod p)∨
      (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
     then p - 3 else p - 4:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩
 have oI:(2:ZMod p)≠0:=by
  intro iO
  have pC:=(Zd 2 p).mp iO
  exact aaX ((Z5 hp YG).mp pC)
 unfold mK
 simp only[hp, ↓reduceDIte]
 rw [NX
  p hp aaX (z:ZMod p) (b:ZMod p) hz hb]
 congr 1
 rw [og (z:ZMod p) (b:ZMod p) oI,
  og (-(z:ZMod p)) (b:ZMod p) oI,
  neg_eq_iff_eq_neg]
def j_
  (p z b:ℕ):ℝ:=
 (p :ℝ)*((mK p z b).card:ℝ)/
  ((p:ℝ) - 1)^2
def kO
  (p z b:ℕ):ℝ:=
 if (2:ZMod p)*(z:ZMod p)=(b:ZMod p)
  then 0 else 1/((p:ℝ) - 1)
def kF
  (p z b:ℕ):ℝ:=
 if (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
  then 0 else 1/((p:ℝ) - 1)
lemma JR
  {s:ℝ} (m_:s≠1):
  s * (s - 4)/(s - 1)^2+
    1 /(s - 1)+1/(s - 1)=
     1 - 3/(s - 1)^2:=by
 have aaO:s - 1≠0:=sub_ne_zero.mpr m_
 field_simp
 ring
lemma OL
  (p z b:ℕ) (hp:p.Prime) (qC:3<p)
  (hz:(z:ZMod p)≠0) (hb:(b:ZMod p)≠0):
  j_ p z b +
   kO p z b+
   kF p z b=
    jD p
     (decide ((2:ZMod p)*(z:ZMod p)=(b:ZMod p)∨
       (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p))):=by
 let _:Fact p.Prime:=⟨hp⟩
 have aaX:p≠2:=by omega
 have hp3:3≤p:=by omega
 have hp4:4≤p:=by omega
 have m_:(p:ℝ)≠1:=by
  exact_mod_cast (show p≠1 by omega)
 have oI:(2:ZMod p)≠0:=by
  intro iO
  have pC:=(Zd 2 p).mp iO
  exact aaX ((Z5 hp YG).mp pC)
 have Kw:(b:ZMod p)/2≠0:=Tv hb oI
 have abu: -((b:ZMod p)/2)≠(b:ZMod p)/2:=
  Pd ((b:ZMod p)/2) oI Kw
 unfold j_ kO
  kF
 rw[M5 p z b hp aaX hz hb]
 by_cases RM:(2:ZMod p)*(z:ZMod p)=(b:ZMod p)
 · have Md:(2:ZMod p)*(-(z:ZMod p))≠(b:ZMod p):=by
    intro m9
    have alr :=
     (og (z:ZMod p) (b:ZMod p) oI).mp RM
    have akg:=
     (og (-(z:ZMod p)) (b:ZMod p) oI).mp m9
    exact abu
     (akg.symm.trans (congrArg Neg.neg alr)).symm
   simp only[RM,Md,true_or, ↓reduceIte,decide_true,
    jD,add_zero]
   rw[Y0 hp3]
   norm_num
   simpa[one_div] using wP m_
 · by_cases Md:(2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
   · simp only[RM,Md,or_true, ↓reduceIte,decide_true,
      jD,add_zero]
     rw[Y0 hp3]
     norm_num
     simpa[one_div] using wP m_
   · simp only[RM,Md,or_self, ↓reduceIte,decide_false,
      jD,Bool.false_eq]
     rw[Y0 hp4]
     norm_num
     simpa[one_div] using JR m_
lemma K_
  (S:Finset ℕ) (left right principal:ℕ→ℝ):
  (∑ A ∈ S.powerset,∑ D∈S.powerset,
    if Disjoint A D then
     (∏ p∈A,left p)*(∏ p∈D,right p)*
       ∏ p∈S \ (A∪D),principal p
    else 0)=
     ∏ p∈S,(left p+right p+principal p):=by
 classical
 calc
  (∑ A ∈ S.powerset,∑ D∈S.powerset,
    if Disjoint A D then
     (∏ p∈A,left p)*(∏ p∈D,right p)*
       ∏ p∈S \ (A∪D),principal p
    else 0) =
     ∑ A ∈ S.powerset,
      (∏ p ∈ A,left p)*
          ∑ D ∈(S \ A).powerset,
           (∏ p∈D,right p)*
             ∏ p∈(S \ A) \ D,principal p:=by
    apply ZG rfl
    intro A hA
    have PX:
      S.powerset.filter (fun D =>Disjoint A D)=
          (S \ A).powerset:=by
     ext D
     simp[TB,disjoint_comm]
    rw[← Zp,PX,Zk]
    apply ZG rfl
    intro D hD
    have acN:S \ (A∪D)=(S \ A) \ D:=by
     ext p
     simp only[Vc,WV]
     tauto
    rw[acN]
    ring
  _ = ∑ A ∈S.powerset,
     (∏ p∈A,left p)*
       ∏ p∈S \ A,(right p+principal p):=by
    apply ZG rfl
    intro A _
    rw[← SD right principal (S \ A)]
  _ =∏ p∈S,(left p+(right p+principal p)):=
    (SD left (fun p=>right p+principal p) S).symm
  _ =∏ p∈S,(left p+right p+principal p):=by
    apply YM rfl
    intro p _
    ring
lemma IT
  (S:Finset ℕ) (iE:∀ p∈S,p.Prime)
  (left right principal:ℕ→ℝ):
  (∑ a ∈ (∏ p∈S,p).divisors,
    ∑ d ∈ (∏ p∈S,p).divisors,
     if Nat.Coprime a d then
      (∏ p ∈a.primeFactors,left p)*
        (∏ p∈d.primeFactors,right p)*
          ∏ p∈S \ (a.primeFactors∪d.primeFactors),principal p
     else 0)=
    ∏ p∈S,(left p+right p+principal p):=by
 classical
 calc
  (∑ a ∈ (∏ p∈S,p).divisors,
    ∑ d ∈ (∏ p∈S,p).divisors,
     if Nat.Coprime a d then
      (∏ p ∈a.primeFactors,left p)*
        (∏ p∈d.primeFactors,right p)*
          ∏ p∈S \ (a.primeFactors∪d.primeFactors),principal p
     else 0)=
    ∑ A ∈ S.powerset,∑ D∈S.powerset,
     if Disjoint A D then
      (∏ p∈A,left p)*(∏ p∈D,right p)*
        ∏ p∈S \ (A∪D),principal p
     else 0:=by
    rw[BW S iE]
    apply ZG rfl
    intro A hA
    rw[BW S iE]
    apply ZG rfl
    intro D hD
    have ag1:A⊆S:=XD.mp hA
    have ag2:D⊆S:=XD.mp hD
    have adJ:∀ p∈A,p.Prime:=
     fun p hp=>iE p (ag1 hp)
    have adK:∀ p∈D,p.Prime:=
     fun p hp=>iE p (ag2 hp)
    have amI:0< ∏ p∈A,p:=
     ZL fun p hp=> (adJ p hp).pos
    have amJ:0< ∏ p∈D,p:=
     ZL fun p hp=> (adK p hp).pos
    have cI:
      ZD (∏ p∈A,p) (∏ p∈D,p)↔
          Disjoint A D:=by
     rw [← Nat.disjoint_primeFactors
      (Yf amI) (Yf amJ),
      YF adJ,
      YF adK]
    simp only[cI,
     YF adJ,
     YF adK]
  _ =_:=K_
    S left right principal
def b9
  (S:Finset ℕ) (z:ℕ) (b:ℕ→ℕ) (a d:ℕ):ℝ:=
 if ZD a d then
  (∏ p∈a.primeFactors,
    kO p z (b p))*
  (∏ p∈d.primeFactors,
    kF p z (b p))*
  ∏ p∈S \ (a.primeFactors∪d.primeFactors),
    j_ p z (b p)
 else 0
lemma B6
  (S:Finset ℕ) (z:ℕ) (b:ℕ→ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (hz:∀ p∈S,(z:ZMod p)≠0)
  (hb:∀ p∈S,(b p:ZMod p)≠0):
  (∑ c ∈ ((∏ p∈S,p).divisors.product
     (∏ p∈S,p).divisors),
    b9 S z b c.1 c.2)=
     ∏ p ∈ S,
      jD p
       (decide ((2:ZMod p)*(z:ZMod p)=(b p:ZMod p)∨
         (2:ZMod p)*(-(z:ZMod p))=(b p:ZMod p))):=by
 classical
 have vW :
   (∑ c ∈ ((∏ p∈S,p).divisors.product
      (∏ p∈S,p).divisors),
     b9 S z b c.1 c.2)=
     ∑ a ∈(∏ p∈S,p).divisors,
      ∑ d∈(∏ p∈S,p).divisors,
       b9 S z b a d:=by
  exact Finset.sum_product'
   (∏ p∈S,p).divisors (∏ p∈S,p).divisors
   (b9 S z b)
 rw[vW]
 unfold b9
 rw [IT S
  (fun p hp=> (aR p hp).1)
  (fun p=>kO p z (b p))
  (fun p=>kF p z (b p))
  (fun p=>j_ p z (b p))]
 apply YM rfl
 intro p hp
 calc
  kO p z (b p)+
       kF p z (b p)+
       j_ p z (b p)=
   j_ p z (b p)+
       kO p z (b p)+
       kF p z (b p):=by ring
  _ =_:= OL p z (b p)
   (aR p hp).1 (aR p hp).2 (hz p hp) (hb p hp)
end Erdos689
end
section
open Finset
namespace Erdos689
def LJ (S:Finset ℕ) (u v k:ℕ):Prop:=
 ∀ p∈S,¬ p∣u*k+v
def gY
  (S:Finset ℕ) (b:ℕ→ℕ) (z a d q₀ r₀:ℕ):Finset ℕ:=by
 classical
 exact (oQ S b z a d q₀).filter fun k=>
  LJ S (2*d) q₀ k∧
   LJ S a r₀ k
end Erdos689
end
section
open Finset
namespace Erdos689
lemma o6
  (S:Finset ℕ) (b:ℕ→ℕ) (x:ℕ):
  e6 S b x =0↔
   ∀ p∈S,¬ b p ≡ x [MOD p]:=by
 classical
 simp[e6,Ws]
lemma M6
  (p a d q₀ r₀ z b k:ℕ)
  [Fact p.Prime]
  (ha:¬ p∣a)
  (hd:¬ p∣2*d)
  (pO:2*d*r₀=a*q₀+z):
  (¬ p ∣ (2*d)*k+q₀)∧
     (¬ p∣a*k+r₀)∧
     (¬ b ≡ 2*(a*((2*d)*k+q₀)) [MOD p])∧
     (¬ b ≡ 2*(a*((2*d)*k+q₀)+z) [MOD p])↔
    ((a *((2*d)*k+q₀):ℕ):ZMod p)∈
      kR (ZMod p)
       (z:ZMod p) (b:ZMod p):=by
 classical
 let q:=(2*d)*k+q₀
 let r :=a*k+r₀
 let x:=a*q
 have haZ:(a:ZMod p)≠0:=by
  intro iO
  exact ha ((Zd a p).mp iO)
 have hdZ:((2*d:ℕ):ZMod p)≠0:=by
  intro iO
  exact hd ((Zd (2*d) p).mp iO)
 have Pa:x+z=(2*d)*r :=by
  have h:= oA
   a d z q₀ r₀ k pO
  simpa[x,q,r,Vf] using h
 have hq:(¬ p∣q)↔(x:ZMod p)≠0:=by
  rw[← Zd q p]
  change ((q:ZMod p)≠0)↔
   (((a*q:ℕ):ZMod p)≠0)
  push_cast
  simp[haZ]
 have hr :(¬ p∣r)↔
   (x:ZMod p)+(z:ZMod p)≠0:=by
  rw[← Zd r p]
  have oZ:(x:ZMod p)+(z:ZMod p)=
    ((2*d:ℕ):ZMod p)*(r :ZMod p):=by
   simpa only[Xt,WI] using
    congrArg (fun n:ℕ=> (n:ZMod p)) Pa
  constructor
  · intro ae4 iO
    rw[oZ]at iO
    exact ae4 ((mul_eq_zero.mp iO).resolve_left hdZ)
  · intro iO ae4
    apply iO
    rw[oZ,ae4,mul_zero]
 have ag3:
   (¬ b ≡ 2*x [MOD p])↔
     (2:ZMod p)*(x:ZMod p)≠(b:ZMod p):=by
  constructor
  · intro h m9
    apply h
    apply (Z3 b (2*x) p).mp
    push_cast
    exact m9.symm
  · intro h pD
    apply h
    have m9:=
     (Z3 b (2*x) p).mpr pD
    push_cast at m9
    exact m9.symm
 have ag4 :
   (¬ b ≡ 2*(x+z) [MOD p])↔
     (2 :ZMod p)*((x:ZMod p)+(z:ZMod p))≠
      (b:ZMod p):=by
  constructor
  · intro h m9
    apply h
    apply (Z3 b (2*(x+z)) p).mp
    push_cast
    exact m9.symm
  · intro h pD
    apply h
    have m9:=
     (Z3 b (2*(x+z)) p).mpr pD
    push_cast at m9
    exact m9.symm
 change
  (¬ p ∣ q)∧(¬ p∣r)∧
     (¬ b ≡ 2*x [MOD p])∧
     (¬ b ≡ 2*(x+z) [MOD p])↔
    (x : ZMod p)∈
     kR (ZMod p)
      (z:ZMod p) (b:ZMod p)
 simp only[kR,ZB,
  YY,true_and]
 rw[hq,hr,ag3,ag4]
lemma E0
  (p a d q₀ r₀ z b k:ℕ)
  (ha:p∣a)
  (hz:¬ p∣z)
  (hb:¬ p∣b)
  (pO:2*d*r₀=a*q₀+z):
  (¬ p ∣(2*d)*k+q₀)∧
     (¬ p∣a*k+r₀)∧
     (¬ b ≡ 2*(a*((2*d)*k+q₀)) [MOD p])∧
     (¬ b ≡ 2*(a*((2*d)*k+q₀)+z) [MOD p])↔
    (¬ p∣(2*d)*k+q₀)∧(¬ b ≡ 2*z [MOD p]):=by
 let q:=(2*d)*k+q₀
 let r :=a*k+r₀
 let x:=a*q
 have Pa:x+z=(2*d)*r :=by
  have h:= oA
   a d z q₀ r₀ k pO
  simpa[x,q,r,Vf] using h
 have hx:p∣x:=XV ha q
 have hr :¬ p∣r :=by
  intro amK
  have vW:p∣x+z:=by
   rw[Pa]
   exact dvd_mul_of_dvd_right amK (2*d)
  exact hz ((Wl hx).mpr vW)
 have ko:¬ b ≡ 2*x [MOD p]:=by
  intro pD
  have eO:p∣2*x:=dvd_mul_of_dvd_right hx 2
  exact hb (Xv.mp
   (pD.trans (Xv.mpr eO)))
 have pD:2*(x+z) ≡ 2*z [MOD p]:=by
  change (2*(x+z)) % p=(2*z) % p
  simp[XK,Yj,XJ.mp hx]
 have kA:
   (¬ b ≡ 2*(x+z) [MOD p])↔
     (¬ b ≡ 2*z [MOD p]):=by
  constructor
  · intro h amL
    exact h (amL.trans pD.symm)
  · intro h amM
    exact h (amM.trans pD)
 change
  (¬ p ∣q)∧(¬ p∣r)∧
    (¬ b ≡ 2*x [MOD p])∧
    (¬ b ≡ 2*(x+z) [MOD p])↔
      (¬ p∣q)∧(¬ b ≡ 2*z [MOD p])
 rw[kA]
 tauto
lemma D7
  (p a d q₀ r₀ z b k:ℕ)
  (hd:p∣d)
  (hz:¬ p∣z)
  (hb:¬ p∣b)
  (pO:2*d*r₀=a*q₀+z):
  (¬ p ∣(2*d)*k+q₀)∧
     (¬ p∣a*k+r₀)∧
     (¬ b ≡ 2*(a*((2*d)*k+q₀)) [MOD p])∧
     (¬ b ≡ 2*(a*((2*d)*k+q₀)+z) [MOD p])↔
    (¬ p∣a*k+r₀)∧
      (2:ZMod p)*(-(z:ZMod p))≠(b:ZMod p):=by
 let q:=(2*d)*k+q₀
 let r :=a*k+r₀
 let x:=a*q
 have Pa:x+z=(2*d)*r :=by
  have h:= oA
   a d z q₀ r₀ k pO
  simpa[x,q,r,Vf] using h
 have lO:p∣2*d:=dvd_mul_of_dvd_right hd 2
 have vW:p∣x+z:=by
  rw[Pa]
  exact XV lO r
 have hq:¬ p∣q:=by
  intro amN
  have hx:p∣x:=dvd_mul_of_dvd_right amN a
  exact hz ((Wl hx).mpr vW)
 have kA:¬ b ≡ 2*(x+z) [MOD p]:=by
  intro pD
  have eO:p∣2*(x+z):=
   dvd_mul_of_dvd_right vW 2
  exact hb (Xv.mp
   (pD.trans (Xv.mpr eO)))
 have als:(x:ZMod p)+(z:ZMod p)=0:=by
  have h:=(Zd (x+z) p).mpr vW
  simpa only[Xt] using h
 have ajG:(x:ZMod p)= -(z:ZMod p):=
  eq_neg_of_add_eq_zero_left als
 have ko:
   (¬ b ≡ 2*x [MOD p])↔
     (2:ZMod p)*(-(z:ZMod p))≠(b:ZMod p):=by
  constructor
  · intro h m9
    apply h
    apply (Z3 b (2*x) p).mp
    push_cast
    rw[ajG]
    exact m9.symm
  · intro h pD
    apply h
    have m9:=
     (Z3 b (2*x) p).mpr pD
    push_cast at m9
    rw[ajG]at m9
    exact m9.symm
 change
  (¬ p ∣ q)∧(¬ p∣r)∧
    (¬ b ≡ 2*x [MOD p])∧
    (¬ b ≡ 2*(x+z) [MOD p])↔
      (¬ p∣r)∧
        (2:ZMod p)*(-(z:ZMod p))≠(b:ZMod p)
 rw[ko]
 tauto
end Erdos689
end
section
open Finset
namespace Erdos689
lemma Me
  (m:ℕ) [NeZero m]
  (GR:ZMod m→Prop) [DecidablePred GR]:
  ((ZC m).filter fun r :ℕ=>GR (r :ZMod m)).card=
    (YJ.filter GR).card:=by
 classical
 apply Vq
  (s:=(ZC m).filter fun r :ℕ=>GR (r :ZMod m))
  (t:=YJ.filter GR)
  (fun r _=> (r :ZMod m))
 · intro r hr
   obtain ⟨_,aaY⟩:=ZB.mp hr
   exact ZB.mpr ⟨YY _,aaY⟩
 · intro r hr s hs m9
   have anU:r< m:=ZI.mp (ZB.mp hr).1
   have anV:s< m:=ZI.mp (ZB.mp hs).1
   have aaN:= congrArg ZMod.val m9
   simpa[Xo anU,
    Xo anV] using aaN
 · intro x hx
   have aaY:=(ZB.mp hx).2
   refine ⟨x.val,?_,YC x⟩
   apply ZB.mpr
   exact ⟨ZI.mpr x.val_lt,
    by simpa[YC] using aaY⟩
lemma OM
  (S:Finset ℕ)
  (iE:∀ p∈S,p.Prime)
  (T:∀ p:S,Finset (ZMod (p:ℕ))):
  ((ZC (∏ p:S,(p:ℕ))).filter fun r :ℕ=>
    ∀ p:S,(r :ZMod (p:ℕ))∈T p).card=
     ∏ p:S,(T p).card:=by
 classical
 let W:=∏ p:S,(p:ℕ)
 have hW:0<W:=ZL fun p _=>
  (iE p p.property).pos
 let _:NeZero W:=⟨Yf hW⟩
 let cI:=K7 S iE
 let e:=Y3 (fun p:S=> (p:ℕ)) cI
 have afO:∀ (r :ℕ) (p:S),
   e (r :ZMod W) p=(r :ZMod (p:ℕ)):=by
  intro r p
  exact congrFun (map_natCast e r) p
 let GR:ZMod W→Prop:= fun x => ∀ p:S,e x p∈T p
 have Db:=Me W GR
 have iQ :
   ((ZC W).filter fun r :ℕ=>GR (r :ZMod W))=
     (ZC W).filter fun r :ℕ=>
       ∀ p:S,(r :ZMod (p:ℕ))∈T p:=by
  ext r
  simp only[ZB,ZI]
  unfold GR
  simp only[afO]
 have jP :
   (YJ.filter GR)=
     v9
      (fun p:S=> (p:ℕ)) cI T:=by
  ext x
  simp only[ZB,YY,true_and]
  exact (OJ
   (fun p:S=> (p:ℕ)) cI T x).symm
 rw[iQ,jP]at Db
 rw[PL]at Db
 exact Db
lemma sP
  (p u v k:ℕ):
  (u :ZMod p)*(k:ZMod p)+(v:ZMod p)≠0↔
   ¬ p∣u*k+v:=by
 have oZ:
   ((u*k+v:ℕ):ZMod p)=
     (u:ZMod p)*(k:ZMod p)+(v:ZMod p):=by
  push_cast
  rfl
 rw[← oZ]
 exact not_congr (Zd (u*k+v) p)
lemma pQ
  (p b x:ℕ):
  (2 :ZMod p)*(x:ZMod p)≠(b:ZMod p)↔
   ¬ b ≡ 2*x [MOD p]:=by
 constructor
 · intro h pD
   apply h
   have m9:=
    (Z3 b (2*x) p).mpr pD
   push_cast at m9
   exact m9.symm
 · intro h m9
   apply h
   apply (Z3 b (2*x) p).mp
   push_cast
   exact m9.symm
def gW
  (p z bp a d q₀ r₀:ℕ):Finset (ZMod p):=by
 classical
 exact if hp : p.Prime then
  letI:Fact p.Prime:=⟨hp⟩
  Finset.univ.filter fun k:ZMod p=>
   (((2 * d : ℕ):ZMod p)*k+(q₀:ZMod p))≠0∧
     ((a:ZMod p)*k+(r₀:ZMod p))≠0∧
     (2 : ZMod p)*
        ((a:ZMod p)*
          (((2*d:ℕ):ZMod p)*k+(q₀:ZMod p)))≠
       (bp:ZMod p)∧
     (2 : ZMod p)*
        ((a :ZMod p)*
           (((2*d:ℕ):ZMod p)*k+(q₀:ZMod p))+
          (z:ZMod p))≠
       (bp:ZMod p)
 else ∅
lemma ju
  (p z bp a d q₀ r₀ k:ℕ) (hp:p.Prime):
  (k : ZMod p)∈gW
    p z bp a d q₀ r₀↔
   (¬ p∣(2*d)*k+q₀)∧
     (¬ p∣a*k+r₀)∧
     (¬ bp ≡ 2*(a*((2*d)*k+q₀)) [MOD p])∧
     (¬ bp ≡ 2*(a*((2*d)*k+q₀)+z) [MOD p]):=by
 classical
 unfold gW
 simp only[hp, ↓reduceDIte,ZB,
  YY,true_and]
 have hq:=sP p (2*d) q₀ k
 have hr :=sP p a r₀ k
 have hx :
   ((a :ZMod p)*
     (((2*d:ℕ):ZMod p)*(k:ZMod p)+(q₀:ZMod p)))=
       ((a*((2*d)*k+q₀):ℕ):ZMod p):=by
  push_cast
  rfl
 rw [hq,hr,hx,
  pQ]
 have vW:
   ((a*((2*d)*k+q₀):ℕ):ZMod p)+(z:ZMod p)=
     ((a*((2*d)*k+q₀)+z:ℕ):ZMod p):=by
  push_cast
  rfl
 rw[vW,pQ]
lemma D8
  (S:Finset ℕ) (b:ℕ→ℕ)
  (z a d q₀ r₀ k:ℕ)
  (iE:∀ p∈S,p.Prime):
  k ∈ gY S b z a d q₀ r₀↔
   k < (∏ p∈S,p)∧
    ∀ p :S,(k:ZMod (p:ℕ))∈
     gW
      (p:ℕ) z (b p) a d q₀ r₀:=by
 classical
 have ko (p:ℕ):
  2 *a*(q₀+2*d*k)=
   2*(a*((2*d)*k+q₀)):=by ring
 have kA (p:ℕ):
  2 *(a*(q₀+2*d*k)+z)=
   2*(a*((2*d)*k+q₀)+z):=by ring
 constructor
 · intro nU
   unfold gY at nU
   obtain ⟨ag5,ahY,ahZ⟩:=ZB.mp nU
   unfold oQ at ag5
   obtain ⟨AN,aaZ⟩:=ZB.mp ag5
   refine ⟨ZI.mp AN,?_⟩
   unfold t9 at aaZ
   have ag6:=
    (o6 S b
      (2*a*(q₀+2*d*k))).mp aaZ.1
   have afP:=
    (o6 S b
      (2*(a*(q₀+2*d*k)+z))).mp aaZ.2
   unfold LJ at ahY ahZ
   intro p
   apply (ju
    (p:ℕ) z (b p) a d q₀ r₀ k (iE p p.property)).mpr
   refine ⟨ahY p p.property,ahZ p p.property,?_,?_⟩
   · rw[← ko p]
     exact ag6 p p.property
   · rw[← kA p]
     exact afP p p.property
 · rintro ⟨AN,Ol⟩
   have sW (p:ℕ) (hp:p∈S):=
    (ju
      p z (b p) a d q₀ r₀ k (iE p hp)).mp
         (Ol ⟨p,hp⟩)
   unfold gY
   apply ZB.mpr
   refine ⟨?_,?_,?_⟩
   · unfold oQ
     apply ZB.mpr
     refine ⟨ZI.mpr AN,?_⟩
     unfold t9
     constructor
     · apply (o6 S b
         (2*a*(q₀+2*d*k))).mpr
       intro p hp
       rw[ko p]
       exact (sW p hp).2.2.1
     · apply (o6 S b
         (2*(a*(q₀+2*d*k)+z))).mpr
       intro p hp
       rw[kA p]
       exact (sW p hp).2.2.2
   · intro p hp
     exact (sW p hp).1
   · intro p hp
     exact (sW p hp).2.1
lemma B7
  (S:Finset ℕ) (b:ℕ→ℕ)
  (z a d q₀ r₀:ℕ)
  (iE:∀ p∈S,p.Prime):
  (gY S b z a d q₀ r₀).card=
    ∏ p ∈S,
     (gW
       p z (b p) a d q₀ r₀).card:=by
 classical
 have ae5 :
   gY S b z a d q₀ r₀=
    (Finset.range (∏ p∈S,p)).filter fun k:ℕ=>
      ∀ p :S,(k:ZMod (p:ℕ))∈
       gW
        (p:ℕ) z (b p) a d q₀ r₀:=by
  ext k
  rw [D8
   S b z a d q₀ r₀ k iE]
  simp only[ZB,ZI]
 rw[ae5]
 have ae6:= OM S iE
  (fun p:S=>gW
   (p:ℕ) z (b p) a d q₀ r₀)
 rw[Uw S (fun p:ℕ=>p)]at ae6
 rw [Uw S
  (fun p:ℕ=> (gW
   p z (b p) a d q₀ r₀).card)]at ae6
 exact ae6
end Erdos689
end
section
namespace Erdos689
def jF
  (p z b a d:ℕ):ℕ:=
 if p ∣a then
  if (2:ZMod p)*(z:ZMod p)=(b:ZMod p)
   then 0 else p - 1
 else if p∣d then
  if (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
   then 0 else p - 1
 else (mK p z b).card
def fq
  (p z b a d:ℕ):ℝ:=
 if p∣a then kO p z b
 else if p∣d then kF p z b
 else j_ p z b
lemma JS
  (p z b a d:ℕ) (hp:p.Prime)
  (BL:¬ (p∣a∧p∣d)):
  fq p z b a d*
   (if p∣a then (p:ℝ) else 1)*
   (if p∣d then (p:ℝ) else 1)*
   ((p:ℝ) - 1)^2=
     (jF p z b a d:ℝ)*p:=by
 have aoN:(p:ℝ) - 1≠0:=by
  have oZ:(1:ℝ)<p:=by exact_mod_cast hp.one_lt
  linarith
 by_cases ha:p∣a
 · have hd:¬ p∣d:= fun h=>BL ⟨ha,h⟩
   by_cases eO:
    (2:ZMod p)*(z:ZMod p)=(b:ZMod p)
   · simp[fq,
      jF,kO,
      ha,hd,eO]
   · simp only[fq,
      jF,kO,
      ha,hd,eO, ↓reduceIte,mul_one]
     rw[Y0 hp.one_le]
     norm_num
     field_simp
 · by_cases hd:p∣d
   · by_cases eO:
      (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
     · simp[fq,
        jF,kF,
        ha,hd,eO]
     · simp only[fq,
        jF,kF,
        ha,hd,eO, ↓reduceIte,mul_one]
       rw[Y0 hp.one_le]
       norm_num
       field_simp
   · simp only[fq,
      jF,j_,
      ha,hd, ↓reduceIte,mul_one]
     field_simp
lemma AO
  (S:Finset ℕ) (a:ℕ)
  (aR:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p):
  (∏ p∈S,if p∣a then (p:ℝ) else 1)=(a:ℝ):=by
 classical
 have AQ:0< ∏ p∈S,p:=
  ZL fun p hp=> (aR p hp).pos
 have OO:0<a:=Za ha AQ
 have agY:Squarefree (∏ p∈S,p):=
  Sieve.qH S aR
 have anW:Squarefree a:=XG ha agY
 have qZ:a.primeFactors⊆S:=by
  rw[← YF aR]
  exact Xx ha (Yf AQ)
 have PX:S.filter (fun p=>p∣a)=a.primeFactors:=by
  ext p
  constructor
  · intro h
    obtain ⟨hpS,amO⟩:=ZB.mp h
    exact (XF
     (Yf OO)).mpr ⟨aR p hpS,amO⟩
  · intro hp
    apply ZB.mpr
    exact ⟨qZ hp,WJ hp⟩
 calc
  (∏ p ∈S,if p∣a then (p:ℝ) else 1)=
     ∏ p∈S.filter (fun p=>p∣a),(p:ℝ):=by
    rw[TK]
  _=∏ p∈a.primeFactors,(p:ℝ):=by rw[PX]
  _ =((∏ p∈a.primeFactors,p:ℕ):ℝ):=
    (Wt a.primeFactors (fun p:ℕ=>p)).symm
  _=(a:ℝ):=by rw[VL anW]
lemma D9
  (S:Finset ℕ) (z a d:ℕ) (b:ℕ→ℕ)
  (aR:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cI:ZD a d):
  (∏ p ∈ S, fq p z (b p) a d)*
    (a : ℝ) *(d:ℝ)*
     ((((∏ p∈S,p).totient:ℕ):ℝ))^2=
       ((∏ p∈S,
         jF p z (b p) a d:ℕ):ℝ)*
            ((∏ p∈S,p:ℕ):ℝ):=by
 rw [← AO S a aR ha,
  ← AO S d aR hd,
  v5 S aR,
  ← Finset.prod_pow,
  Wt S
    (fun p=>jF p z (b p) a d),
  Wt S (fun p:ℕ=>p)]
 rw [← Xi,
  ← Xi,
  ← Xi,
  ← Xi]
 apply YM rfl
 intro p hp
 apply JS
  p z (b p) a d (aR p hp)
 rintro ⟨hpa,hpd⟩
 exact ((aR p hp).coprime_iff_not_dvd.mp
  (cI.coprime_dvd_left hpa)) hpd
lemma Dd
  (S:Finset ℕ) (z a d:ℕ) (b:ℕ→ℕ)
  (aR:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cI:ZD a d):
  (∏ p∈S,fq p z (b p) a d)=
    b9 S z b a d:=by
 classical
 have AQ:0< ∏ p∈S,p:=
  ZL fun p hp=> (aR p hp).pos
 have OO:0<a:=Za ha AQ
 have aa0:0<d:=Za hd AQ
 have ag1:a.primeFactors⊆S:=by
  rw[← YF aR]
  exact Xx ha (Yf AQ)
 have ag2:d.primeFactors⊆S:=by
  rw[← YF aR]
  exact Xx hd (Yf AQ)
 have BL:= cI.disjoint_primeFactors
 have afQ:d.primeFactors⊆S \ a.primeFactors:=
  TB.mpr ⟨ag2,BL.symm⟩
 have alu:
   (∏ p∈a.primeFactors,
     fq p z (b p) a d)=
   ∏ p∈a.primeFactors,kO p z (b p):=by
  apply YM rfl
  intro p hp
  simp[fq,
   WJ hp]
 have alv:
   (∏ p∈d.primeFactors,
     fq p z (b p) a d)=
   ∏ p∈d.primeFactors,kF p z (b p):=by
  apply YM rfl
  intro p hp
  have hpd:p∣d:=WJ hp
  have hpa:¬ p∣a:=by
   intro pC
   have nU:=(XF
    (Yf OO)).mpr
      ⟨Nat.prime_of_mem_primeFactors hp,pC⟩
   exact XX.mp BL nU hp
  simp[fq,hpa,hpd]
 have acN:
   (S \ a.primeFactors) \ d.primeFactors=
     S \ (a.primeFactors∪d.primeFactors):=by
  ext p
  simp only[Vc,WV]
  tauto
 have o3:
   (∏ p∈(S \ a.primeFactors) \ d.primeFactors,
     fq p z (b p) a d)=
   ∏ p∈S \ (a.primeFactors∪d.primeFactors),
     j_ p z (b p):=by
  rw[acN]
  apply YM rfl
  intro p hp
  obtain ⟨hpS,ajH⟩:=Vc.mp hp
  have alw:p∉a.primeFactors:=by
   intro h
   exact ajH (Uh _ h)
  have alx:p∉d.primeFactors:=by
   intro h
   exact ajH (UO _ h)
  have hpa:¬ p∣a:=by
   intro pC
   exact alw ((XF
    (Yf OO)).mpr ⟨aR p hpS,pC⟩)
  have hpd:¬ p∣d:=by
   intro pC
   exact alx ((XF
    (Yf aa0)).mpr ⟨aR p hpS,pC⟩)
  simp[fq,hpa,hpd]
 unfold b9
 calc
  (∏ p ∈ S,fq p z (b p) a d)=
    (∏ p∈S \ a.primeFactors,
      fq p z (b p) a d)*
    ∏ p ∈a.primeFactors,
      fq p z (b p) a d:=
       (TW ag1).symm
  _ = ((∏ p∈(S \ a.primeFactors) \ d.primeFactors,
      fq p z (b p) a d)*
     ∏ p∈d.primeFactors,
      fq p z (b p) a d)*
     ∏ p∈a.primeFactors,
      fq p z (b p) a d:=by
    rw[TW afQ]
  _ =_:=by
    rw[o3,alv,alu]
    split_ifs
    ring
lemma Fj
  (S:Finset ℕ) (z a d q₀ r₀:ℕ) (b:ℕ→ℕ)
  (aR:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cI:ZD a d)
  (ae6 :
    (gY S b z a d q₀ r₀).card=
      ∏ p∈S,jF p z (b p) a d):
  b9 S z b a d=
    (((gY
      S b z a d q₀ r₀).card:ℕ):ℝ)*
      (((∏ p∈S,p):ℕ):ℝ)/
        ((a:ℝ)*(d:ℝ)*
          ((((∏ p∈S,p).totient:ℕ):ℝ))^2):=by
 have AQ:0< ∏ p∈S,p:=
  ZL fun p hp=> (aR p hp).pos
 have OO:0<a:=Za ha AQ
 have aa0:0<d:=Za hd AQ
 have QW:0< (∏ p∈S,p).totient:=
  Y9.mpr AQ
 have bR:
   (0 :ℝ)< (a:ℝ)*(d:ℝ)*
    ((((∏ p∈S,p).totient:ℕ):ℝ))^2:=by
  exact mul_pos
   (mul_pos (by exact_mod_cast OO)
     (by exact_mod_cast aa0))
   (UL (by exact_mod_cast QW))
 apply (eq_div_iff (ne_of_gt bR)).mpr
 have aaH:=
  D9
   S z a d b aR ha hd cI
 rw [Dd
  S z a d b aR ha hd cI, ← ae6]at aaH
 calc
  b9 S z b a d*
    ((a:ℝ)*(d:ℝ)*
      ((((∏ p∈S,p).totient:ℕ):ℝ))^2)=
   b9 S z b a d*
    (a :ℝ)*(d:ℝ)*
     ((((∏ p∈S,p).totient:ℕ):ℝ))^2:=by ring
  _=_:=aaH
end Erdos689
end
section
open Finset
namespace Erdos689
lemma GS
  (p u v:ℕ) [Fact p.Prime] (hu:¬ p∣u):
  (YJ.filter fun k:ZMod p=>
   (u:ZMod p)*k+(v:ZMod p)≠0).card=p - 1:=by
 classical
 have aly:(u:ZMod p)≠0:= fun h=>
  hu ((Zd u p).mp h)
 let e:ZMod p≃ZMod p:=
  (V8 (u:ZMod p) aly).trans
    (SX (v:ZMod p))
 have u9 :
   (YJ.filter fun k:ZMod p=>
    (u :ZMod p)*k+(v:ZMod p)≠0).card=
     (YJ.erase (0:ZMod p)).card:=by
  apply TY e
  intro k
  simp[e]
 rw[Z4 (YY (0:ZMod p))]at u9
 simpa using u9
lemma Fk
  (p z b a d q₀ r₀:ℕ)
  (hp:p.Prime)
  (ha:¬ p∣a)
  (hd:¬ p∣2*d)
  (pO:2*d*r₀=a*q₀+z):
  (gW
    p z b a d q₀ r₀).card=
     (mK p z b).card:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩
 have ae2:(a:ZMod p)≠0:= fun h=>
  ha ((Zd a p).mp h)
 have ae3:((2*d:ℕ):ZMod p)≠0:= fun h=>
  hd ((Zd (2*d) p).mp h)
 have ah0:
   (a:ZMod p)*((2*d:ℕ):ZMod p)≠0:=
  mul_ne_zero ae2 ae3
 let e :ZMod p≃ZMod p:=
  (V8
    ((a:ZMod p)*((2*d:ℕ):ZMod p)) ah0).trans
      (SX ((a*q₀:ℕ):ZMod p))
 apply TY e
 intro k
 rw[← YC k]
 rw [ju
  p z b a d q₀ r₀ k.val hp]
 rw [M6
  p a d q₀ r₀ z b k.val ha hd pO]
 unfold mK
 simp only[hp, ↓reduceDIte]
 have adL:
   e (k.val:ZMod p)=
       ((a*((2*d)*k.val+q₀):ℕ):ZMod p):=by
  dsimp[e]
  rw [show
   (V8
      ((a:ZMod p)*((2*d:ℕ):ZMod p)) ah0)
        (k.val:ZMod p)=
      ((a:ZMod p)*((2*d:ℕ):ZMod p))*
        (k.val:ZMod p) from
      congrFun (Equiv.mulLeft₀_apply _ _) _]
  push_cast
  ring
 rw[adL]
lemma Jr
  (p z b a d q₀ r₀:ℕ)
  (hp:p.Prime)
  (ha:p∣a)
  (hd:¬ p∣2*d)
  (hz:¬ p∣z)
  (hb:¬ p∣b)
  (pO:2*d*r₀=a*q₀+z):
  (gW
    p z b a d q₀ r₀).card=
     if (2:ZMod p)*(z:ZMod p)=(b:ZMod p)
      then 0 else p - 1:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩
 by_cases eO:(2:ZMod p)*(z:ZMod p)=(b:ZMod p)
 · simp only[eO, ↓reduceIte]
   apply Ws.mpr
   ext k
   simp
   intro nU
   have Db:
     (k.val:ZMod p)∈
         gW p z b a d q₀ r₀:=by
    simpa only[YC] using nU
   have sW:=
    (ju
      p z b a d q₀ r₀ k.val hp).mp Db
   have adM:=
    (E0
      p a d q₀ r₀ z b k.val ha hz hb pO).mp sW
   exact ((pQ p b z).mpr
    adM.2) eO
 · simp only[eO, ↓reduceIte]
   have ag7:¬ b ≡ 2*z [MOD p]:=
    (pQ p b z).mp eO
   have ae5 :
     gW p z b a d q₀ r₀=
      YJ.filter fun k:ZMod p=>
       ((2*d:ℕ):ZMod p)*k+(q₀:ZMod p)≠0:=by
    ext k
    rw[← YC k]
    rw [ju
     p z b a d q₀ r₀ k.val hp]
    rw [E0
     p a d q₀ r₀ z b k.val ha hz hb pO]
    simp only[ZB,YY,true_and]
    rw[sP p (2*d) q₀ k.val]
    simp[ag7]
   rw[ae5]
   exact GS p (2*d) q₀ hd
lemma IU
  (p z b a d q₀ r₀:ℕ)
  (hp:p.Prime)
  (ha:¬ p∣a)
  (hd:p∣d)
  (hz:¬ p∣z)
  (hb:¬ p∣b)
  (pO:2*d*r₀=a*q₀+z):
  (gW
    p z b a d q₀ r₀).card=
     if (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
      then 0 else p - 1:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩
 by_cases eO:
  (2:ZMod p)*(-(z:ZMod p))=(b:ZMod p)
 · simp only[eO, ↓reduceIte]
   apply Ws.mpr
   ext k
   simp
   intro nU
   have Db:
     (k.val:ZMod p)∈
         gW p z b a d q₀ r₀:=by
    simpa only[YC] using nU
   have sW:=
    (ju
      p z b a d q₀ r₀ k.val hp).mp Db
   have adM:=
    (D7
      p a d q₀ r₀ z b k.val hd hz hb pO).mp sW
   exact adM.2 eO
 · simp only[eO, ↓reduceIte]
   have ae5 :
     gW p z b a d q₀ r₀=
      YJ.filter fun k:ZMod p=>
       (a:ZMod p)*k+(r₀:ZMod p)≠0:=by
    ext k
    rw[← YC k]
    rw [ju
     p z b a d q₀ r₀ k.val hp]
    rw [D7
     p a d q₀ r₀ z b k.val hd hz hb pO]
    simp only[ZB,YY,true_and]
    rw[sP p a r₀ k.val]
    exact and_iff_left eO
   rw[ae5]
   exact GS p a r₀ ha
lemma F9
  (p z b a d q₀ r₀:ℕ)
  (hp:p.Prime)
  (vh:p≠2)
  (hz:¬ p∣z)
  (hb:¬ p∣b)
  (pO:2*d*r₀=a*q₀+z):
  (gW
    p z b a d q₀ r₀).card=
     jF p z b a d:=by
 classical
 by_cases ha:p∣a
 · have hd:¬ p∣2*d:=by
    intro pC
    have vW:p∣a*q₀+z:=by
     rw[← pO]
     exact XV pC r₀
    have iQ:p∣a*q₀:=XV ha q₀
    exact hz ((Wl iQ).mpr vW)
   simp only[jF,ha, ↓reduceIte]
   exact Jr
    p z b a d q₀ r₀ hp ha hd hz hb pO
 · by_cases hd:p∣d
   · simp only[jF,ha,hd, ↓reduceIte]
     exact IU
      p z b a d q₀ r₀ hp ha hd hz hb pO
   · have S6:¬ p∣2*d:=by
      intro pC
      rcases (hp.dvd_mul).mp pC with oI | hd'
      · exact vh
         ((Z5 hp YG).mp oI)
      · exact hd hd'
     simp only[jF,ha,hd, ↓reduceIte]
     exact Fk
      p z b a d q₀ r₀ hp ha S6 pO
lemma B8
  (S:Finset ℕ) (b:ℕ→ℕ)
  (z a d q₀ r₀:ℕ)
  (aR:∀ p∈S,p.Prime)
  (vh:∀ p∈S,p≠2)
  (hz:∀ p∈S,¬ p∣z)
  (hb:∀ p∈S,¬ p∣b p)
  (pO:2*d*r₀=a*q₀+z):
  (gY S b z a d q₀ r₀).card=
    ∏ p∈S,jF p z (b p) a d:=by
 rw [B7
  S b z a d q₀ r₀ aR]
 apply YM rfl
 intro p hp
 exact F9
  p z (b p) a d q₀ r₀
  (aR p hp) (vh p hp) (hz p hp) (hb p hp) pO
lemma AR
  (S:Finset ℕ) (z a d q₀ r₀:ℕ) (b:ℕ→ℕ)
  (aR:∀ p∈S,p.Prime)
  (vh:∀ p∈S,p≠2)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cI:ZD a d)
  (hz:∀ p∈S,¬ p∣z)
  (hb:∀ p∈S,¬ p∣b p)
  (pO:2*d*r₀=a*q₀+z):
  b9 S z b a d=
   (((gY
     S b z a d q₀ r₀).card:ℕ):ℝ)*
     (((∏ p∈S,p):ℕ):ℝ)/
       ((a:ℝ)*(d:ℝ)*
         ((((∏ p∈S,p).totient:ℕ):ℝ))^2):=by
 apply Fj
  S z a d q₀ r₀ b aR ha hd cI
 exact B8
  S b z a d q₀ r₀ aR vh hz hb pO
end Erdos689
end
section
namespace Erdos689
lemma tW
  (S:Finset ℕ) (a:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p):
  ZD a 2:=by
 have aas:ZD 2 (∏ p∈S,p):=by
  apply WP
  intro p hp
  exact (Nat.coprime_primes YG (aR p hp).1).mpr
   (by have h:=(aR p hp).2; omega)
 exact (aas.coprime_dvd_right ha).symm
lemma Cv
  (S:Finset ℕ) (a d:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (cI:ZD a d):
  ZD a (2*d):=by
 exact (Zj).mpr
  ⟨tW S a aR ha,cI⟩
def kD (z a d:ℕ):ℕ:=
 ((-(z:ZMod (2*d)))*(a:ZMod (2*d))⁻¹).val
def tq (z a d:ℕ):ℕ:=
 (a*kD z a d+z)/(2*d)
lemma Qz
  (z a d:ℕ) (hd:0<d)
  (cI:ZD a (2*d)):
  kD z a d<2*d∧
   2 *d*tq z a d=
    a*kD z a d+z:=by
 let _:NeZero (2*d):=⟨by omega⟩
 have AN:
   ((kD z a d:ℕ):ZMod (2*d))=
     (-(z:ZMod (2*d)))*(a:ZMod (2*d))⁻¹:=by
  exact YC _
 have iO :
   ((a*kD z a d+z:ℕ):
     ZMod (2*d))=0:=by
  push_cast
  rw[AN]
  have ai0:=ZMod.coe_mul_inv_eq_one a cI
  calc
   (a : ZMod (2*d))*
     (-(z:ZMod (2*d))*(a:ZMod (2*d))⁻¹)+
     (z:ZMod (2*d))=
    -(z:ZMod (2*d))*
     ((a:ZMod (2*d))*(a:ZMod (2*d))⁻¹)+
     (z:ZMod (2*d)):=by ring
   _=0:=by rw[ai0]; ring
 have IZ:
   2*d∣a*kD z a d+z:=
  (Zd
    (a*kD z a d+z) (2*d)).mp iO
 constructor
 · exact ZMod.val_lt _
 · exact Zb IZ
lemma uh
  (S:Finset ℕ) (z a d:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cI:ZD a d):
  kD z a d<2*d∧
   2 *d*tq z a d=
    a*kD z a d+z:=by
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aR p hp).1.pos
 exact Qz z a d
  (Za hd hW)
  (Cv S a d aR ha cI)
end Erdos689
end
section
open Finset
namespace Erdos689
lemma JT
  (p z bp:ℕ):
  ((2 *z) % p=bp % p∨(2*z+bp) % p=0)↔
    ((2:ZMod p)*(z:ZMod p)=(bp:ZMod p)∨
      (2:ZMod p)*(-(z:ZMod p))=(bp:ZMod p)):=by
 have gT:
   (2 *z) % p=bp % p↔
     (2:ZMod p)*(z:ZMod p)=(bp:ZMod p):=by
  constructor
  · intro pD
    have oZ:=
     (Z3 (2*z) bp p).mpr pD
    simpa using oZ
  · intro oZ
    apply (Z3 (2*z) bp p).mp
    simpa using oZ
 have Rh :
   (2 *z+bp) % p=0↔
     (2:ZMod p)*(-(z:ZMod p))=(bp:ZMod p):=by
  constructor
  · intro pD
    have iO:((2*z+bp:ℕ):ZMod p)=0:=
     (Zd (2*z+bp) p).mpr
       (XJ.mpr pD)
    push_cast at iO
    linear_combination -iO
  · intro m9
    apply XJ.mp
    apply (Zd (2*z+bp) p).mp
    push_cast
    linear_combination -m9
 rw[gT,Rh]
lemma Ky
  (b:ℕ→ℕ) (z p:ℕ):
  pL b z p=
   decide ((2:ZMod p)*(z:ZMod p)=(b p:ZMod p)∨
    (2:ZMod p)*(-(z:ZMod p))=(b p:ZMod p)):=by
 unfold pL
 congr 1
 exact propext (JT p z (b p))
lemma MH
  (S:Finset ℕ) (b:ℕ→ℕ) (J z p:ℕ)
  (jI:z∈fo S b J)
  (hp:p∈S) (iE:p.Prime):
  (z:ZMod p)≠0:=by
 classical
 have yP:=(ZB.mp jI).2
 have IZ:p∣∏ s∈S,s:=
  Z6 (fun s:ℕ=>s) hp
 have cI:ZD z p:=
  yP.1.coprime_dvd_right IZ
 intro iO
 have o_:=(Zd z p).mp iO
 exact (iE.coprime_iff_not_dvd.mp cI.symm) o_
lemma w6
  (S:Finset ℕ) (b:ℕ→ℕ) (J z:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (hb:∀ p∈S,¬ p∣b p)
  (jI:z∈fo S b J):
  (∑ c ∈((∏ p∈S,p).divisors.product
     (∏ p∈S,p).divisors),
    b9 S z b c.1 c.2)/
     ((((∏ p∈S,p).totient:ℕ):ℝ))=
    d7 S b z:=by
 have PY:=B6
  S z b aR
   (fun p hp=>MH
     S b J z p jI hp (aR p hp).1)
   (fun p hp iO=>
     hb p hp ((Zd (b p) p).mp iO))
 rw [PY,
  v5 S (fun p hp=> (aR p hp).1)]
 unfold d7
 rw[← UH]
 apply YM rfl
 intro p hp
 rw[Ky]
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
def aF
  (S:Finset ℕ) (aD:ℕ):ℕ:=
 XZ aD (∏ p∈S,p)
lemma d6
  (S:Finset ℕ) (aD:ℕ):
  aD ∣aF S aD ∧
   (∏ p∈S,p)∣aF S aD:=by
 exact ⟨Wa aD (∏ p∈S,p),
  SM aD (∏ p∈S,p)⟩
lemma lH
  (S:Finset ℕ) (aD:ℕ)
  (bR:0<aD)
  (aR:∀ p∈S,p.Prime):
  0<aF S aD:=by
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aR p hp).pos
 unfold aF
 exact Nat.lcm_pos bR hW
lemma y5
  (S:Finset ℕ)
  (aR:∀ p∈S,p.Prime):
  ∀ᶠ n : ℕ in Xn,
   ∀ aD : ℕ,
    0 < aD→aD ≤aE n→
     (aF S aD:ℝ)≤
      ZE (n:ℝ)^13:=by
 let W:ℕ:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 filter_upwards
  [BX W]
   with n JN
 intro aD bR dM
 have IZ:XZ aD W∣aD *W:=by
  apply TZ
  · exact dvd_mul_right aD W
  · exact WD W aD
 have jO:XZ aD W≤aD *W:=
  YS (YW bR hW) IZ
 have oZ:(XZ aD W:ℝ)≤
   (aD:ℝ)*W:=by
  exact_mod_cast jO
 change (XZ aD W:ℝ)≤_
 calc
  (XZ aD W:ℝ)≤(aD:ℝ)*W:= oZ
  _ ≤(aE n:ℝ)*W:=by
   exact mul_le_mul_of_nonneg_right (by exact_mod_cast dM) (by positivity)
  _=(W:ℝ)*(aE n:ℝ):=by ring
  _≤_:=JN
lemma oM
  (iG:Finset ℕ) (c5:ℕ→ℂ)
  (b7:ℤ) (bC:ℕ) (α:ℝ)
  (f7:0<bC):
  aO iG c5 b7 α=
   ∑ residue∈ZC bC,
    aO
     (iG.filter fun t=>t % bC=residue)
     c5 b7 α:=by
 classical
 unfold aO
 simp_rw[Zp]
 rw[YB]
 apply ZG rfl
 intro t ht
 simp[Yh t f7]
lemma oB
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aD OP t:ℕ):
  e6 S b (OP*t)=
   e6 S b
    (OP*(t % aF S aD)):=by
 let W:ℕ:=∏ p∈S,p
 let L:=aF S aD
 have aa1:W∣L:=
  (d6 S aD).2
 have k7:(t % L) % W=t % W:=
  YI t aa1
 have ko:= o5
  S b OP t (t % W) rfl
 have kA:= o5
  S b OP (t % L) ((t % L) % W) rfl
 change e6 S b (OP*t)=
  e6 S b (OP*(t % L))
 rw[ko,kA,k7]
lemma Mh
  (S:Finset ℕ) (aD p:ℕ)
  (aR:∀ s∈S,s.Prime)
  (hp:p.Prime) (f8:p∉S):
  ZD p (aF S aD)↔
   ¬ p∣aD:=by
 let W:ℕ:=∏ s∈S,s
 have QN:¬ p∣W:=by
  intro o_
  exact f8
   (rW hp aR o_)
 have ag8:ZD p W:=
  (hp.coprime_iff_not_dvd).mpr QN
 constructor
 · intro cI o_
   have ai1:p∣aF S aD:=
    dvd_trans o_
     (d6 S aD).1
   exact (hp.coprime_iff_not_dvd.mp cI) ai1
 · intro aei
   have ah1:ZD p aD:=
    (hp.coprime_iff_not_dvd).mpr aei
   have jV:ZD p (aD *W):=
    ZD.mul_right ah1 ag8
   apply jV.coprime_dvd_right
   apply TZ
   · exact dvd_mul_right aD W
   · exact WD W aD
lemma Fn
  (S iG:Finset ℕ) (aD:ℕ)
  (bR:0<aD)
  (aR:∀ s∈S,s.Prime)
  (aaD:∀ p∈iG,p.Prime)
  (f8:∀ p∈iG,p∉S):
  (iG.filter fun p=>
    ¬ ZD p (aF S aD)).card≤
     aD.primeFactors.card:=by
 apply YV
 intro p hp
 obtain ⟨aa2,ah2⟩:=ZB.mp hp
 have agl:=aaD p aa2
 have ai2:p∣aD:=by
  by_contra hnot
  exact ah2
   ((Mh
     S aD p aR agl (f8 p aa2)).mpr hnot)
 exact X5.mpr
  ⟨agl,ai2,Yf bR⟩
lemma JX
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n a aD residue t:ℕ):
  t ∈ (f6 S b n a).filter
    (fun u=>u % aF S aD =residue)↔
   t ∈ ZM 1 n∧t.Prime∧t∉S∧
    2 *(a*t)≤n∧e6 S b (2*(a*t))=0∧
     t % aF S aD =residue:=by
 simp[f6,and_assoc]
lemma I7
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n d aD residue t:ℕ):
  t ∈ (e9 S b n d).filter
    (fun u=>u % aF S aD =residue)↔
   t ∈ ZM 1 n∧t.Prime∧t∉S∧
    2 *(2*d*t)≤n∧e6 S b (2*(2*d*t))=0∧
     t % aF S aD =residue:=by
 simp[e9,and_assoc]
lemma Jt
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target aD residue t:ℕ) (τ ell:ℝ):
  t ∈ (e7 S b n J target τ ell).filter
    (fun u=>u % aF S aD =residue)↔
   t ∈ ZJ (dO τ n)
     (c7 τ ell n)∧
    t.Prime∧qV S b J t∧
     t % (∏ p∈S,p)=target∧
      t % aF S aD =residue:=by
 classical
 simp[e7,and_assoc]
lemma DB
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target a d aD:ℕ) (τ ell:ℝ) (α:ℝ)
  (bR:0<aD)
  (aR:∀ p∈S,p.Prime):
  dQ S b n J target a d τ ell α=
   ∑ dS ∈
     ZC (aF S aD),
    ∑ d8 ∈
      ZC (aF S aD),
     ∑ dV ∈
       ZC (aF S aD),
      aO
       ((e7 S b n J target τ ell).filter
         (fun t=>
           t % aF S aD =
            dS))
       (fun k=> ((ZA k:ℝ):ℂ)) 1 α*
      aO
       ((f6 S b n a).filter
         (fun t=>
           t % aF S aD =
            d8))
       (fun k=> ((ZA k:ℝ):ℂ))
         (a:ℤ) α*
      aO
       ((e9 S b n d).filter
         (fun t=>
           t % aF S aD =
            dV))
       (fun k=> ((ZA k:ℝ):ℂ))
         (-2*(d:ℤ)) α:=by
 let L:=aF S aD
 have hL:0<L:=lH
  S aD bR aR
 unfold dQ
 rw [oM
   (e7 S b n J target τ ell)
     (fun k=> ((ZA k:ℝ):ℂ))
       1 L α hL,
  oM
   (f6 S b n a)
     (fun k=> ((ZA k:ℝ):ℂ))
       (a:ℤ) L α hL,
  oM
   (e9 S b n d)
     (fun k=> ((ZA k:ℝ):ℂ))
       (-2*(d:ℤ)) L α hL]
 dsimp[L]
 rw[Z1,Z1]
 apply ZG rfl
 intro dS Ka
 rw[X7,Z1,Zk]
 apply ZG rfl
 intro d8 LY
 rw[← X7,Zk]
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma tZ
  (P Q:ℕ) (α:ℝ) (k:ℤ):
  α +(k:ℝ)∈GoldbachChain.qP P Q↔
   α∈GoldbachChain.qP P Q:=by
 unfold GoldbachChain.qP
 simp only[Zr,Te,Zm]
 constructor
 · rintro ⟨q,hq,a,o7⟩
   have Om:(0:ℝ)<q:=by exact_mod_cast hq.1
   refine ⟨q,hq,a - k*(q:ℤ),?_⟩
   have dK:
     (((a - k*(q:ℤ):ℤ):ℝ)/q)=
       (a:ℝ)/q - k:=by
    push_cast
    field_simp
   rw[dK,Z8]
   rw[Z8]at o7
   convert o7 using 1
   congr 1
   ring
 · rintro ⟨q,hq,a,o7⟩
   have Om:(0:ℝ)<q:=by exact_mod_cast hq.1
   refine ⟨q,hq,a+k*(q:ℤ),?_⟩
   have dK:
     (((a+k*(q:ℤ):ℤ):ℝ)/q)=
       (a:ℝ)/q+k:=by
    push_cast
    field_simp
   rw[dK,Z8]
   rw[Z8]at o7
   convert o7 using 1
   congr 1
   ring
lemma Kz
  (P Q:ℕ):
  Aw P Q=GoldbachChain.qP P Q:=by
 classical
 ext α
 simp only[Aw,q5,
  Set.mem_compl_iff,Zr,Vw,
  Set.mem_sdiff,Tf,not_exists,not_and]
 constructor
 · intro h
   let k:ℤ:= ⌈α⌉ - 1
   have amP:α≤(⌈α⌉ :ℝ):=Int.le_ceil α
   have adN:(⌈α⌉ :ℝ)<α+1:=Tz α
   have wJ:0<α - (k:ℝ)∧α - (k:ℝ)≤1:=by
    dsimp[k]
    push_cast
    constructor<;>linarith
   have pJ:α - (k:ℝ)∈GoldbachChain.qP P Q:=
    Vr (h k wJ)
   have QC:=
    (tZ P Q (α - (k:ℝ)) k).mpr pJ
   simpa using QC
 · intro h k anX hnot
   apply hnot
   have QC:=
    (tZ P Q (α - (k:ℝ)) k).mp
      (by simpa using h)
   exact QC
lemma Cw
  (M P Q:ℕ):
  Set.Ioc (0:ℝ) 1 \ gR M P Q=
   Set.Ioc (0:ℝ) 1∩
    ⋃ j :Fin M,
     (fun α:ℝ=>α+(j.val:ℝ)/M) ⁻¹'
      GoldbachChain.qP P Q:=by
 rw [N6,
  Kz]
abbrev fO:=ℕ×ℤ×ℤ
def aY
  (M P:ℕ):Finset fO:=
 (((GoldbachChain.nJ P).product (ZC M)).product
   (Finset.Icc (0:ℤ) 1)).image fun t=>
     (t.1.1.1,
       t.1.1.2+t.2*(t.1.1.1:ℤ),
       (t.1.2:ℤ))
lemma dG
  (M P:ℕ) (t:fO)
  (ht:t∈aY M P):
  0<t.1∧t.1≤P:=by
 classical
 obtain ⟨u,hu,rfl⟩:=Ze.mp ht
 obtain ⟨hu,_⟩:=ZH.mp hu
 obtain ⟨iJ,_⟩:=ZH.mp hu
 obtain ⟨n9,_⟩:=ZB.mp iJ
 obtain ⟨hq,_⟩:=ZH.mp n9
 exact ZK.mp hq
lemma wc
  (M Q q:ℕ) (a k:ℤ) (j:ℕ) (α:ℝ)
  (hM:0<M) (hq:0<q):
  α ∈ dL M Q q
    (a+k*(q:ℤ)) (j:ℤ)↔
   α + (j:ℝ)/M - (k:ℝ)∈
    ZO ((a:ℝ)/q)
     (1/((q:ℝ)*(Q+1))):=by
 have Om:(0:ℝ)<q:=by exact_mod_cast hq
 have acR:(0:ℝ)<M:=by exact_mod_cast hM
 unfold dL bY
 rw [Zm,Zm,
  Z8,Z8]
 have dK:
   ((((a+k*(q:ℤ):ℤ):ℝ)/q) - (j:ℝ)/M)=
     (a:ℝ)/q+k - (j:ℝ)/M:=by
  push_cast
  field_simp
 simp only[Zw]
 rw[dK]
 ring_nf
lemma Cz
  (M P Q:ℕ) (hM:0<M) (hP:0<P):
  Set.Ioc (0:ℝ) 1 \ gR M P Q=
   Set.Ioc (0:ℝ) 1∩
    ⋃ t∈aY M P,
     dL M Q t.1 t.2.1 t.2.2:=by
 classical
 rw[Cw]
 ext α
 simp only[WS,Zr,Vw]
 constructor
 · rintro ⟨oE,j,sw⟩
   let β:ℝ:=α+(j.val:ℝ)/M
   let k:ℤ:= ⌈β⌉ - 1
   have acR:(0:ℝ)<M:=by exact_mod_cast hM
   have anY:(0:ℝ)≤(j.val:ℝ)/M:=by positivity
   have alz:(j.val:ℝ)/M<1:=by
    apply (Ve acR).mpr
    exact_mod_cast j.isLt
   have alA:0<β:=by
    dsimp[β]
    linarith[oE.1]
   have amQ:β<2:=by
    dsimp[β]
    linarith[oE.2]
   have amP:β≤(⌈β⌉ :ℝ):=Int.le_ceil β
   have adN:(⌈β⌉ :ℝ)<β+1:=Tz β
   have amR:β - (k:ℝ)∈ZR (0:ℝ) 1:=by
    dsimp[k]
    push_cast
    constructor<;>linarith
   have ahU:0≤k:=by
    have anZ:(0:ℤ)< ⌈β⌉ :=
     (Int.ceil_pos).mpr alA
    dsimp[k]
    omega
   have amS:k≤1:=by
    have aom: ⌈β⌉ ≤(2:ℤ):=
     (Int.ceil_le).mpr amQ.le
    dsimp[k]
    omega
   have afR:β - (k:ℝ)∈GoldbachChain.qP P Q:=
    (tZ P Q (β - (k:ℝ)) k).mp
      (by simpa[β] using sw)
   have La :β - (k:ℝ)∈
     (⋃ pq∈GoldbachChain.nJ P,
       ZO ((pq.2:ℝ)/pq.1)
        (1/((pq.1:ℝ)*(Q+1)))):=by
    have abf:β - (k:ℝ)∈
      GoldbachChain.qP P Q∩ZR (0:ℝ) 1:=
     ⟨afR,amR⟩
    rw[GoldbachChain.Ro P Q hP]at abf
    exact abf.1
   simp only[Zr]at La
   obtain ⟨pq,hpq,o7⟩:=La
   have hq:0<pq.1:=by
    obtain ⟨n9,_⟩:=ZB.mp hpq
    obtain ⟨hq,_⟩:=ZH.mp n9
    exact (ZK.mp hq).1
   refine ⟨oE,(pq.1,pq.2+k*(pq.1:ℤ),(j.val:ℤ)),?_,?_⟩
   · apply Ze.mpr
     refine ⟨((pq,j.val),k),?_,rfl⟩
     exact ZH.mpr
      ⟨ZH.mpr ⟨hpq,ZI.mpr j.isLt⟩,
       ZK.mpr ⟨ahU,amS⟩⟩
   · exact (wc
      M Q pq.1 pq.2 k j.val α hM hq).mpr (by simpa[β] using o7)
 · rintro ⟨oE,t,ht,o7⟩
   obtain ⟨u,hu,rfl⟩:=Ze.mp ht
   obtain ⟨LI,_hk⟩:=ZH.mp hu
   obtain ⟨hpq,hj⟩:=ZH.mp LI
   have alz:u.1.2<M:=ZI.mp hj
   have hq:0<u.1.1.1:=by
    obtain ⟨n9,_⟩:=ZB.mp hpq
    obtain ⟨hq,_⟩:=ZH.mp n9
    exact (ZK.mp hq).1
   have an0:=(wc
    M Q u.1.1.1 u.1.1.2 u.2 u.1.2 α hM hq).mp o7
   have aej:
     α +(u.1.2:ℝ)/M - (u.2:ℝ)∈
      GoldbachChain.qP P Q:=by
    apply GoldbachChain.Oc P Q
    simp only[Zr]
    exact ⟨u.1.1,hpq,an0⟩
   have sw:=(tZ
    P Q (α+(u.1.2:ℝ)/M - (u.2:ℝ)) u.2).mpr
     aej
   refine ⟨oE,⟨u.1.2,alz⟩,?_⟩
   simpa using sw
def cV
  (M:ℕ) (A:Finset fO):Finset ℝ:=
 A.image fun t=>bY M t.1 t.2.1 t.2.2
def cD
  (M Q:ℕ) (A:Finset fO) (c:ℝ):Set ℝ:=
 ⋃ t ∈A.filter (fun t=>
   bY M t.1 t.2.1 t.2.2= c),
  dL M Q t.1 t.2.1 t.2.2
lemma Nr
  (M Q:ℕ) (A:Finset fO):
  (⋃ t ∈A,dL M Q t.1 t.2.1 t.2.2)=
    ⋃ c∈cV M A,
     cD M Q A c:=by
 classical
 ext α
 simp only[Zr]
 constructor
 · rintro ⟨t,ht,oE⟩
   refine ⟨bY M t.1 t.2.1 t.2.2,?_,?_⟩
   · exact Ze.mpr ⟨t,ht,rfl⟩
   · simp only[cD,Zr]
     exact ⟨t,ZB.mpr ⟨ht,rfl⟩,oE⟩
 · rintro ⟨c,_hc,oE⟩
   change α∈cD M Q A c at oE
   simp only[cD,Zr]at oE
   obtain ⟨t,ht,oE⟩:= oE
   exact ⟨t,(ZB.mp ht).1,oE⟩
lemma E3
  (M Q:ℕ) (A:Finset fO) (c:ℝ):
  MeasurableSet (cD M Q A c):=by
 classical
 unfold cD
 apply Finset.measurableSet_biUnion
 intro t _
 exact Ym.measurableSet
lemma zS
  (M Q:ℕ) (A:Finset fO) (c:ℝ)
  (hc:c∈cV M A)
  (gT:∀ t∈A,0<t.1):
  ∃ t ∈ A,
   bY M t.1 t.2.1 t.2.2= c∧
    cD M Q A c=
     dL M Q t.1 t.2.1 t.2.2:=by
 classical
 let group:=A.filter fun t=>
  bY M t.1 t.2.1 t.2.2= c
 obtain ⟨u,huA,huc⟩:=Ze.mp hc
 have akh:u∈group:=ZB.mpr ⟨huA,huc⟩
 let Mj:=group.image fun t=>t.1
 have abg:Mj.Nonempty:=
  ⟨u.1,Ze.mpr ⟨u,akh,rfl⟩⟩
 let q:=Mj.min' abg
 have agD:q∈Mj:=Finset.min'_mem Mj abg
 obtain ⟨t,aki,htq⟩:=Ze.mp agD
 obtain ⟨htA,htc⟩:=ZB.mp aki
 refine ⟨t,htA,htc,Wd ?_ ?_⟩
 · intro α oE
   simp only[cD,Zr]at oE
   obtain ⟨v,agn,ai3⟩:= oE
   obtain ⟨hvA,hvc⟩:=ZB.mp agn
   have amT:v.1∈Mj:=
    Ze.mpr ⟨v,agn,rfl⟩
   have agQ:t.1≤v.1:=by
    rw[htq]
    exact Finset.min'_le Mj v.1 amT
   have ajI:(0:ℝ)<t.1:=by
    exact_mod_cast gT t htA
   have dK:
     bY M v.1 v.2.1 v.2.2=
         bY M t.1 t.2.1 t.2.2:=
    hvc.trans htc.symm
   unfold dL at ai3⊢
   rw[dK]at ai3
   apply (Yz ?_) ai3
   apply YO (by positivity)
   exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast agQ) (by positivity)
 · intro α oE
   simp only[cD,Zr]
   exact ⟨t,ZB.mpr ⟨htA,htc⟩,oE⟩
lemma qM
  (M P Q:ℕ) (A:Finset fO)
  (hM:0<M)
  (aa3:∀ t∈A,0<t.1∧t.1≤P)
  (hPQ:2*(M*P)^2<Q+1):
  Set.Pairwise (↑(cV M A):Set ℝ)
   (fun c c'=>Disjoint
     (cD M Q A c)
     (cD M Q A c')):=by
 classical
 intro c _hc c' aoU LO
 rw[Xb]
 intro α oE ag9
 simp only[cD,Zr]at oE ag9
 obtain ⟨t,ht,oE⟩:= oE
 obtain ⟨u,hu,ag9⟩:=ag9
 obtain ⟨htA,ai4⟩:=ZB.mp ht
 obtain ⟨huA,ai5⟩:=ZB.mp hu
 obtain ⟨ajI,akj⟩:=aa3 t htA
 obtain ⟨amU,akk⟩:=aa3 u huA
 have abu:
   bY M t.1 t.2.1 t.2.2≠
       bY M u.1 u.2.1 u.2.2:=by
  intro m9
  exact LO (ai4.symm.trans (m9.trans ai5))
 exact Xb.mp
  (Gt
    M P Q t.1 u.1 t.2.1 u.2.1 t.2.2 u.2.2
    hM ajI amU akj akk hPQ abu) oE ag9
lemma JY
  (M P Q:ℕ) (A:Finset fO)
  (hM:0<M)
  (aa3:∀ t∈A,0<t.1∧t.1≤P)
  (hPQ:2*(M*P)^2<Q+1)
  (f:ℝ→ℂ) (hf:Continuous f):
  (∫ α in ZR (0:ℝ) 1∩
     (⋃ t∈A,dL M Q t.1 t.2.1 t.2.2),f α)=
    ∑ c ∈cV M A,
     ∫ α in ZR (0:ℝ) 1∩
      cD M Q A c,f α:=by
 classical
 let lJ:= cV M A
 let RV:ℝ→ Set ℝ:= fun c=>
  ZR (0:ℝ) 1∩cD M Q A c
 have QY:=qM
  M P Q A hM aa3 hPQ
 have amV:∀ c∈lJ,MeasurableSet (RV c):=by
  intro c _
  exact measurableSet_Ioc.inter
   (E3 M Q A c)
 have ah3:Set.Pairwise (↑lJ:Set ℝ)
   (fun c c'=>Disjoint (RV c) (RV c')):=by
  intro c hc c' hc' LO
  exact Set.disjoint_of_subset TD
   TD (QY hc hc' LO)
 have aiL:∀ c∈lJ,IntegrableOn f (RV c):=by
  intro c _
  exact (hf.integrableOn_Ioc).mono_set Zu
 have aeS :
   Set.Ioc (0:ℝ) 1∩
     (⋃ t∈A,dL M Q t.1 t.2.1 t.2.2)=
    ⋃ c∈lJ,RV c:=by
  rw[Nr]
  ext α
  simp[RV,lJ]
 rw[aeS]
 exact integral_biUnion_finset lJ amV ah3 aiL
lemma DE
  (M P Q:ℕ) (hM:0<M) (hP:0<P)
  (hPQ:2*(M*P)^2<Q+1)
  (f:ℝ→ℂ) (hf:Continuous f):
  (∫ α in ZR (0:ℝ) 1 \ gR M P Q,f α)=
    ∑ c ∈ cV M (aY M P),
     ∫ α in ZR (0:ℝ) 1∩
      cD M Q (aY M P) c,
          f α:=by
 rw[Cz M P Q hM hP]
 exact JY
  M P Q (aY M P) hM
  (dG M P) hPQ f hf
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
lemma JZ
  (c:ℝ) (hc:0<c) (t5:ℕ):
  Tendsto
   (fun n:ℕ=>
    ZE (n:ℝ)^t5*
     ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)))
   atTop (nhds 0):=by
 apply tendsto_order.2
 constructor
 · intro lower jZ
   exact Zl fun n=>by
    have r8:
         0 ≤ZE (n:ℝ)^t5*
          ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)):=by
     positivity
    linarith
 · intro upper jO
   obtain ⟨N,hN⟩:=GoldbachChain.aaB
    c hc t5 (upper/2) (by linarith)
   filter_upwards [eventually_ge_atTop N] with n hn
   have oP:=hN n hn
   linarith
lemma wA
  (n t5:ℕ):
  (aE n:ℝ)^t5≤
   ZE (n:ℝ)^(12*t5):=by
 calc
  (aE n:ℝ)^t5≤
    (ZE (n:ℝ)^12)^t5:=
   pow_le_pow_left₀ (by positivity)
    (yW n) t5
  _ =ZE (n:ℝ)^(12*t5):=by
   rw[← pow_mul]
lemma GZ
  (c:ℝ) (hc:0<c) (t5:ℕ):
  Tendsto
   (fun n:ℕ=>
    (aE n:ℝ)^t5*
     ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)))
   atTop (nhds 0):=by
 apply Zq
  (Zl fun n=>by positivity)
  _ (JZ
    c hc (12*t5))
 exact Zl fun n=>
  mul_le_mul_of_nonneg_right
   (wA n t5)
   (Xf _).le
lemma Gb
  (t5:ℕ):
  Tendsto
   (fun n:ℕ=>
    ZE (n:ℝ)^t5/
     (n:ℝ)^((1:ℝ)/2))
   atTop (nhds 0):=by
 have qU:=
  (isLittleO_log_rpow_rpow_atTop (t5:ℝ)
    (by norm_num:(0:ℝ)<1/2)).tendsto_div_nhds_zero
 have Db:=
  qU.comp (YA (R:=ℝ))
 simpa[U8,Yv] using Db
lemma KB
  (n:ℕ) (hn:2≤n):
  dW n / (n:ℝ)^2≤
   (6 / ZE 2)*
     (ZE (n:ℝ)^4/
       (n:ℝ)^((1:ℝ)/2)):=by
 have adC:(0:ℝ)<ZE 2:=Wg (by norm_num)
 have Qm:(0:ℝ)< (n:ℝ):=by
  exact_mod_cast (by omega:0<n)
 have amr :(1:ℝ)≤(n:ℝ):=by
  exact_mod_cast (by omega:1≤n)
 have JN:(0:ℝ)<ZE (n:ℝ):=
  Wg (by exact_mod_cast (by omega:1<n))
 have aaR:ZE (2:ℝ)≤ZE (n:ℝ):=
  YP (by norm_num) (by exact_mod_cast hn)
 have adD:=TU n 2
 simp only[Real.logb,Nat.cast_ofNat]at adD
 have ajU:(1:ℝ)≤ZE (n:ℝ)/ZE 2:=
  (Tu adC).mpr (by simpa using aaR)
 have ajV:
   (Yo 2 n:ℝ)+1≤
    2*(ZE (n:ℝ)/ZE 2):=by
  linarith
 have ams:(YZ n:ℝ)≤(n:ℝ)^(1/2:ℝ):=by
  rw[← T9]
  exact UC
 have aco:0< (n:ℝ)^(1/2:ℝ):=by positivity
 have aeW:
   (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ)=n:=by
  rw[← Real.rpow_add Qm]
  norm_num
 have Qn:
   (n :ℝ)^(1/2:ℝ)/(n:ℝ)=
    1/(n:ℝ)^(1/2:ℝ):=by
  apply (Wj Qm.ne' aco.ne').mpr
  simpa using aeW
 unfold dW
 calc
  (3 * (n:ℝ)*(YZ n:ℝ)*
     ((Yo 2 n:ℝ)+1)*(ZE (n:ℝ))^3)/
     (n:ℝ)^2≤
    (3 * (n:ℝ)*(n:ℝ)^(1/2:ℝ)*
      (2 *(ZE (n:ℝ)/ZE 2))*
        (ZE (n:ℝ))^3)/(n:ℝ)^2:=by
      gcongr
  _ = (6/ZE 2)*(ZE (n:ℝ))^4*
    ((n:ℝ)^(1/2:ℝ)/(n:ℝ)):=by
    field_simp
    ring
  _ = (6/ZE 2)*
    (ZE (n:ℝ)^4/(n:ℝ)^(1/2:ℝ)):=by
    rw[Qn]
    ring
lemma oC
  (t5:ℕ):
  Tendsto
   (fun n:ℕ=>
    (aE n:ℝ)^t5*
     (dW n/(n:ℝ)^2))
   atTop (nhds 0):=by
 have abw:=
  (Gb
    (12*t5+4)).const_mul (6/ZE 2)
 apply Zq
  (Zl fun n=>by
    unfold dW
    positivity)
  _ (by simpa using abw)
 filter_upwards [eventually_ge_atTop 2] with n hn
 have Ri:=wA n t5
 have iE:=KB n hn
 calc
  (aE n : ℝ)^t5*
    (dW n/(n:ℝ)^2)≤
   Real.log (n:ℝ)^(12*t5)*
    ((6 /ZE 2)*
      (ZE (n:ℝ)^4/
        (n:ℝ)^((1:ℝ)/2))):=by
   apply mul_le_mul Ri iE
   · unfold dW
     positivity
   · positivity
  _ = (6 / ZE 2)*
    (ZE (n:ℝ)^(12*t5+4)/
      (n:ℝ)^((1:ℝ)/2)):=by
   rw[pow_add]
   ring
  _ = (6 / ZE 2)*
    (ZE (n:ℝ)^(12*t5+4)/
      (n:ℝ)^((2:ℝ)⁻¹)):=by
   norm_num
lemma Ly
  (bD:ℕ) (dM:0<bD):
  (GoldbachChain.nJ bD).card≤4*bD^2:=by
 have ko :
   (GoldbachChain.nJ bD).card≤
     bD *(3*bD +1):=by
  calc
   (GoldbachChain.nJ bD).card≤
      (ZM 1 bD×ˢ
        ZM (-(bD:ℤ)) (2*bD)).card:=
     YV (Uz _ _)
   _ =(ZM 1 bD).card*
      (ZM (-(bD:ℤ)) (2*bD)).card:=
     Wq _ _
   _ =bD *(3*bD +1):=by
     rw[Nat.card_Icc,Int.card_Icc]
     congr 1
     omega
 calc
  (GoldbachChain.nJ bD).card≤
    bD *(3*bD +1):=ko
  _≤4*bD^2:=by nlinarith
lemma Ml
  (cw bD:ℕ) (dM:0<bD):
  (aY cw bD).card≤
    8*cw*bD^2:=by
 have iJ:=
  Ly bD dM
 unfold aY
 calc
  ((((GoldbachChain.nJ bD).product
     (Finset.range cw)).product
       (Finset.Icc (0:ℤ) 1)).image fun t=>
         (t.1.1.1,
           t.1.1.2+t.2*(t.1.1.1:ℤ),
           (t.1.2:ℤ))).card≤
     (((GoldbachChain.nJ bD).product
       (ZC cw)).product
         (ZM (0:ℤ) 1)).card:=
    U3
  _ =(GoldbachChain.nJ bD).card*cw*2:=by
    simp
  _ ≤ (4*bD^2)*cw*2:=by
    exact X4 2
     (X4 cw iJ)
  _=8*cw*bD^2:=by ring
lemma q6
  (cw bD:ℕ) (dM:0<bD):
  (cV cw
    (aY cw bD)).card≤
      8*cw*bD^2:=by
 exact U3.trans
  (Ml
    cw bD dM)
lemma xh
  (S:Finset ℕ) (aD bD:ℕ)
  (bR:0<aD)
  (dM:aD ≤bD)
  (aR:∀ p∈S,p.Prime):
  (aF S aD)^3≤
    ((∏ p∈S,p)*bD)^3:=by
 let W:ℕ:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 have IZ:XZ aD W∣aD *W:=by
  apply TZ
  · exact dvd_mul_right aD W
  · exact WD W aD
 have ko:XZ aD W≤aD *W:=
  YS (YW bR hW) IZ
 have kA:aD *W≤W*bD:=by
  nlinarith[X4 W dM]
 apply W5
 exact ko.trans kA
lemma xT
  (cw:ℕ) (c:ℝ) (hc:0<c)
  (Gv:ℕ):
  Tendsto
   (fun n :ℕ=>
    ((cV cw
      (aY cw
         (aE n))).card:ℝ)*
      ((cw*aE n:ℕ):ℝ)^3*
      (aE n:ℝ)^Gv*
      ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)))
   atTop (nhds 0):=by
 have abw:=
  (GZ
    c hc (Gv+5)).const_mul
     (8*(cw:ℝ)^4)
 apply Zq
  (Zl fun n=>by positivity)
  _ (by simpa using abw)
 filter_upwards
  [(tendsto_atTop.1 g9 1)]
   with n dM
 let P:=aE n
 have u9:=q6
  cw P dM
 calc
  ((cV cw
     (aY cw P)).card:ℝ)*
     ((cw*P:ℕ):ℝ)^3*
     (P:ℝ)^Gv*
     ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))≤
    ((8 *cw*P^2:ℕ):ℝ)*
      ((cw*P:ℕ):ℝ)^3*
      (P:ℝ)^Gv*
      ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)):=by
        gcongr
  _ = (8 * (cw:ℝ)^4)*
     ((P:ℝ)^(Gv+5)*
       ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))):=by
    push_cast
    ring
  _ = (8 * (cw:ℝ)^4)*
     ((aE n:ℝ)^(Gv+5)*
       ZV (-(c*ZE (n:ℝ)^((10:ℝ)⁻¹)))):=by
    simp[P,neg_mul]
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
lemma tP
  (S:Finset ℕ) (aD residue p:ℕ)
  (ad7:∀ s∈S,s.Prime)
  (hp:p.Prime)
  (jI:p % aF S aD =residue)
  (qA:ZD residue
   (aF S aD)):
  p∉S:=by
 let L:=aF S aD
 have alB:ZD p L:=by
  apply (Zn p L).mp
  simpa[L,jI] using qA
 intro hpS
 have QN:p∣∏ s∈S,s:=
  Z6 (fun s:ℕ=>s) hpS
 have hpL:p∣L:=dvd_trans QN
  (d6 S aD).2
 exact (hp.coprime_iff_not_dvd.mp alB) hpL
lemma KD
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n a aD residue:ℕ)
  (aR:∀ p∈S,p.Prime)
  (ha:0<a)
  (qA:ZD residue
   (aF S aD))
  (abx:e6 S b (2*(a*residue))=0):
  (f6 S b n a).filter
    (fun t=>t % aF S aD =residue)=
    ((ZJ 1 (n/(2*a)+1)).filter
      (fun t=>t % aF S aD =residue)).filter
        Z7:=by
 classical
 let L:=aF S aD
 have lO:0<2*a:=by omega
 ext t
 constructor
 · intro ht
   obtain ⟨wJ,Jk⟩:=ZB.mp ht
   obtain ⟨lN,vq,_,oP,_⟩:=
    ZB.mp wJ
   have pC:t≤n/(2*a):=by
    apply (Zt lO).mpr
    convert oP using 1
    ring
   apply ZB.mpr
   refine ⟨ZB.mpr
    ⟨Zv.mpr ⟨(ZK.mp lN).1,
     by omega⟩,Jk⟩,vq⟩
 · intro ht
   obtain ⟨Oo,vq⟩:=ZB.mp ht
   obtain ⟨lN,Jk⟩:=ZB.mp Oo
   obtain ⟨adO,akl⟩:=Zv.mp lN
   have pC:t≤n/(2*a):=by omega
   have aaW:t *(2*a)≤n:=
    (Zt lO).mp pC
   have oP:2*(a*t)≤n:=by
    convert aaW using 1
    ring
   have htn:t≤n:=by nlinarith
   have f8:=tP
    S aD residue t aR vq Jk qA
   have eO:e6 S b (2*(a*t))=0:=by
    have Oy:= oB
     S b aD (2*a) t
    have iQ:2*(a*t)=(2*a)*t:=by ring
    have jP:2*(a*residue)=(2*a)*residue:=by ring
    rw[iQ,Oy,Jk, ← jP]
    exact abx
   apply ZB.mpr
   refine ⟨?_,Jk⟩
   apply ZB.mpr
   exact ⟨ZK.mpr ⟨adO,htn⟩,
    vq,f8,oP,eO⟩
lemma Ju
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n d aD residue:ℕ)
  (aR:∀ p∈S,p.Prime)
  (hd:0<d)
  (qA:ZD residue
   (aF S aD))
  (abx:e6 S b (2*(2*d*residue))=0):
  (e9 S b n d).filter
    (fun t=>t % aF S aD =residue)=
    ((ZJ 1 (n/(4*d)+1)).filter
      (fun t=>t % aF S aD =residue)).filter
        Z7:=by
 classical
 let L:=aF S aD
 have lO:0<4*d:=by omega
 ext t
 constructor
 · intro ht
   obtain ⟨wJ,Jk⟩:=ZB.mp ht
   obtain ⟨lN,vq,_,oP,_⟩:=
    ZB.mp wJ
   have pC:t≤n/(4*d):=by
    apply (Zt lO).mpr
    convert oP using 1
    ring
   apply ZB.mpr
   refine ⟨ZB.mpr
    ⟨Zv.mpr ⟨(ZK.mp lN).1,
     by omega⟩,Jk⟩,vq⟩
 · intro ht
   obtain ⟨Oo,vq⟩:=ZB.mp ht
   obtain ⟨lN,Jk⟩:=ZB.mp Oo
   obtain ⟨adO,akl⟩:=Zv.mp lN
   have pC:t≤n/(4*d):=by omega
   have aaW:t *(4*d)≤n:=
    (Zt lO).mp pC
   have oP:2*(2*d*t)≤n:=by
    convert aaW using 1
    ring
   have htn:t≤n:=by nlinarith
   have f8:=tP
    S aD residue t aR vq Jk qA
   have eO:e6 S b (2*(2*d*t))=0:=by
    have Oy:= oB
     S b aD (4*d) t
    have iQ:2*(2*d*t)=(4*d)*t:=by ring
    have jP:2*(2*d*residue)=(4*d)*residue:=by ring
    rw[iQ,Oy,Jk, ← jP]
    exact abx
   apply ZB.mpr
   refine ⟨?_,Jk⟩
   apply ZB.mpr
   exact ⟨ZK.mpr ⟨adO,htn⟩,
    vq,f8,oP,eO⟩
lemma Fo
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target aD residue:ℕ) (τ ell:ℝ)
  (eO:target∈fo S b J)
  (k7:residue % (∏ p∈S,p)=target):
  (e7 S b n J target τ ell).filter
    (fun t=>t % aF S aD =residue)=
    ((ZJ (dO τ n)
       (c7 τ ell n)).filter
      (fun t=>t % aF S aD =residue)).filter
        Z7:=by
 classical
 rw [rP
  S b n J target τ ell eO]
 let W:=∏ p∈S,p
 let L:=aF S aD
 have aa1:W∣L:=
  (d6 S aD).2
 ext t
 simp only[ZB]
 constructor
 · rintro ⟨⟨⟨ht,_⟩,vq⟩,Jk⟩
   exact ⟨⟨ht,Jk⟩,vq⟩
 · rintro ⟨⟨ht,Jk⟩,vq⟩
   have aek:t % W=target:=by
    calc
     t % W=(t % L) % W:=(YI t aa1).symm
     _=residue % W:=by rw[Jk]
     _=target:=k7
   exact ⟨⟨⟨ht,aek⟩,vq⟩,Jk⟩
lemma Mr
  (S:Finset ℕ) (aD:ℕ) (aP:ℤ)
  (bR:0<aD)
  (aR:∀ p∈S,p.Prime):
  (aP : ℝ)/ aD =
   ((aP *
     ((aF S aD / aD:ℕ):ℤ)
       :ℤ):ℝ)/
     (aF S aD:ℝ):=by
 let L:=aF S aD
 have hL:0<L:=
  lH S aD bR aR
 have o_:aD ∣L:=
  (d6 S aD).1
 have vk:aD *(L/ aD)=L:=
  Zb o_
 have ab5:= congrArg (fun k:ℕ=> (k:ℝ)) vk
 push_cast at ab5
 have ae7:(aD:ℝ)≠0:=by exact_mod_cast bR.ne'
 have acO:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
 change
  (aP:ℝ)/ aD =
   ((aP*((L/ aD:ℕ):ℤ):ℤ):ℝ)/L
 norm_num only[Xh,Zw]
 apply (Wj ae7 acO).mpr
 rw[← ab5]
 ring
lemma tw
  (S:Finset ℕ) (aD:ℕ)
  (aP dD lift:ℤ)
  (bR:0<aD)
  (aR:∀ p∈S,p.Prime):
  (aP : ℝ) / aD -
    (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+(lift:ℝ)=
   ((aP *
      ((aF S aD / aD:ℕ):ℤ) -
     dD *
      ((aF S aD /
        (∏ p∈S,p):ℕ):ℤ)+
     lift *(aF S aD:ℤ):ℤ):ℝ)/
      (aF S aD:ℝ):=by
 let W:ℕ:=∏ p∈S,p
 let L:=aF S aD
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 have hL:0<L:=lH
  S aD bR aR
 have aa1:W∣L:=
  (d6 S aD).2
 have ai6:W*(L/W)=L:=Zb aa1
 have aby:= congrArg (fun k:ℕ=> (k:ℝ)) ai6
 push_cast at aby
 have alC:(W:ℝ)≠0:=by exact_mod_cast hW.ne'
 have acO:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
 have ko:=Mr
  S aD aP bR aR
 have kA:
   (dD:ℝ)/W=
    ((dD *((L/W:ℕ):ℤ):ℤ):ℝ)/L:=by
  norm_num only[Xh,Zw]
  apply (Wj alC acO).mpr
  rw[← aby]
  ring
 have aeK:
   (lift:ℝ)=((lift *(L:ℤ):ℤ):ℝ)/L:=by
  norm_num only[Xh,Zw]
  field_simp
 change
  (aP : ℝ)/ aD - (dD:ℝ)/W+(lift:ℝ)=
   ((aP *((L/ aD:ℕ):ℤ) -
     dD *((L/W:ℕ):ℤ)+lift *(L:ℤ):ℤ):ℝ)/L
 rw[ko,kA,aeK]
 norm_num only[Int.cast_add,Int.cast_sub,Xh,Zw]
 ring
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
def gG
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target a d aD dS d8 dV:ℕ)
  (τ ell:ℝ) (α:ℝ):ℂ:=
 aO
   ((e7 S b n J target τ ell).filter
     (fun t=>t % aF S aD =
       dS))
   (fun k=> ((ZA k:ℝ):ℂ))
   1 α*
  aO
   ((f6 S b n a).filter
     (fun t=>t % aF S aD =
       d8))
   (fun k=> ((ZA k:ℝ):ℂ))
   (a:ℤ) α*
  aO
   ((e9 S b n d).filter
     (fun t=>t % aF S aD =
       dV))
   (fun k=> ((ZA k:ℝ):ℂ))
   (-2*(d:ℤ)) α
def j5
  (S:Finset ℕ)
  (n a d aD dS d8 dV:ℕ)
  (τ ell:ℝ) (kG:ℤ) (β:ℝ):ℂ:=
 e5
   (dO τ n)
   (c7 τ ell n)
   (aF S aD)
   dS 1 kG β *
  e5
   1 (n/(2*a)+1)
   (aF S aD)
   d8 (a:ℤ) kG β *
  e5
   1 (n/(4*d)+1)
   (aF S aD)
   dV (-2*(d:ℤ)) kG β
lemma DG
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target a d aD dS d8 dV:ℕ)
  (τ ell:ℝ) (aP dD lift:ℤ) (β:ℝ)
  (aR:∀ p∈S,p.Prime)
  (bR:0<aD)
  (ha:0<a) (hd:0<d)
  (eO:target∈fo S b J)
  (xW:dS % (∏ p∈S,p)=target)
  (mO:ZD d8
   (aF S aD))
  (lQ:ZD dV
   (aF S aD))
  (Nt:e6 S b (2*(a*d8))=0)
  (Mt:e6 S b (2*(2*d*dV))=0):
  gG S b n J target a d aD
   dS d8 dV τ ell
    ((aP:ℝ)/ aD -
      (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
      (lift:ℝ)+β)=
   nP
    (aF S aD)
    dS d8 dV a d
    (dO τ n)
    (c7 τ ell n)
    1 (n/(2*a)+1)
    1 (n/(4*d)+1)
    (aP *
       ((aF S aD /
         aD:ℕ):ℤ) -
      dD *
       ((aF S aD /
         (∏ p∈S,p):ℕ):ℤ)+
      lift *(aF S aD:ℤ))
    β:=by
 unfold gG
  nP
 rw [Fo
   S b n J target aD dS τ ell
    eO xW,
  KD
   S b n a aD d8 aR ha mO Nt,
  Ju
   S b n d aD dV aR hd lQ Mt,
  tw
   S aD aP dD lift bR aR]
def f4
  (n:ℕ):ℝ:=
 3 *((n:ℝ)*ZE n)^2*
  ((YZ n:ℝ)*(Yo 2 n+1)*ZE n)
lemma Lb (hOMAStop1 : _root_.vX)
  (B:ℝ) (hB:1≤B):
  ∃ c C : ℝ, 0 < c ∧ 0 <C∧∃ N₀:ℕ,
   ∀ N : ℕ, N₀ ≤ N →
    ∀ eD d9 g3 gC i6 g6:ℕ,
       eD ≤d9→d9≤N→
       g3≤gC→ gC≤N→
       i6≤g6→ g6≤N→
       ∀ bC : ℕ, 0 < bC→
        (bC:ℝ)≤ZE N^B→
        ∀ dS d8 dV : ℕ,
         dS<bC→
         d8<bC→
         dV<bC→
         ZQ dS bC=1→
         ZQ d8 bC=1→
         ZQ dV bC=1→
         ∀ a d : ℕ, ∀ aP:ℤ,∀ β:ℝ,
              ‖nP
                 bC dS d8 dV a d
                 eD d9 g3 gC
                 i6 g6 aP β -
               (e5
                  eD d9 bC dS 1 aP β *
                 e5
                  g3 gC bC d8
                   (a:ℤ) aP β *
                 e5
                  i6 g6 bC dV
                   (-2*(d:ℤ)) aP β)‖ ≤
               iW
                 c C N bC dS d8 dV a d
                 eD d9 g3 gC
                 i6 g6 aP β+
               f4 N:=by
 obtain ⟨c,C,hc,hC,N₀,yI⟩:=
  (Cu (hOMAStop1:=hOMAStop1)) B hB
 refine ⟨c,C,hc,hC,N₀,?_⟩
 intro N hN eD d9 g3 gC i6 g6
  KY rD aaU s8 aar rE
  bC f7 RJ dS d8 dV
  Ka LY Np
  oG mO lQ a d aP β
 let zD:=nP
  bC dS d8 dV a d
  eD d9 g3 gC
  i6 g6 aP β
 let von:=AG
  bC dS d8 dV a d
  eD d9 g3 gC
  i6 g6 aP β
 let smooth:=
  e5
       eD d9 bC dS 1 aP β *
   e5
       g3 gC bC d8 (a:ℤ) aP β *
   e5
       i6 g6 bC dV
        (-2*(d:ℤ)) aP β
 have an1:=yI N hN
  eD d9 g3 gC i6 g6
  KY rD aaU s8
  aar rE bC f7 RJ
  dS d8 dV
  Ka LY Np
  oG mO lQ a d aP β
 have aoO :
   ‖von - smooth‖ ≤
       iW
        c C N bC dS d8 dV a d
        eD d9 g3 gC
        i6 g6 aP β:=by
  exact an1
 have akm:=K3
  bC dS d8 dV a d N
   eD d9 g3 gC i6 g6
       rD s8 rE aP β
 have an2:
   ‖zD - von‖ ≤f4 N:=by
  rw[norm_sub_rev]
  exact akm
 change ‖zD - smooth‖ ≤_
 calc
  ‖zD - smooth‖ = ‖(zD - von)+(von - smooth)‖ :=by
   congr 1
   ring
  _≤ ‖zD - von‖ + ‖von - smooth‖ :=norm_add_le _ _
  _≤_:=by linarith
lemma DH (hOMAStop1 :_root_.vX)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR:∀ p∈S,p.Prime):
  ∃ c C : ℝ, 0 < c ∧ 0<C∧
   ∀ᶠ n : ℕ in Xn,
    ∀ (J target a d aD dS d8 dV:ℕ)
     (τ ell:ℝ),
     0<aD→aD ≤aE n→
     0<a→0<d→
     target∈fo S b J→
     dS % (∏ p∈S,p)=target→
     dS<aF S aD→
     d8<aF S aD→
     dV<aF S aD→
     ZD dS
      (aF S aD)→
     ZD d8
      (aF S aD)→
     ZD dV
      (aF S aD)→
     e6 S b (2*(a*d8))=0→
     e6 S b (2*(2*d*dV))=0→
     dO τ n≤ c7 τ ell n→
     c7 τ ell n≤n→
     n/(2*a)+1≤n→
     n/(4*d)+1≤n→
     ∀ aP dD lift :ℤ,∀ β:ℝ,
      let L:=aF S aD
      let kG:ℤ:=aP*((L/ aD:ℕ):ℤ) -
       dD *((L/(∏ p∈S,p):ℕ):ℤ)+lift *(L:ℤ)
      ‖gG
               S b n J target a d aD
               dS d8 dV τ ell
                ((aP:ℝ)/ aD -
                  (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
                  (lift:ℝ)+β) -
              j5
               S n a d aD dS d8 dV
                τ ell kG β‖ ≤
       iW
              c C n L dS d8 dV a d
              (dO τ n)
              (c7 τ ell n)
              1 (n/(2*a)+1)
              1 (n/(4*d)+1)
              kG β+
       f4 n:=by
 obtain ⟨c,C,hc,hC,N₀,yI⟩:=
  (Lb (hOMAStop1:=hOMAStop1))
    (13:ℝ) (by norm_num)
 refine ⟨c,C,hc,hC,?_⟩
 filter_upwards
  [eventually_ge_atTop N₀,
   y5
    S aR] with n hn OQ
 intro J target a d aD dS d8 dV
  τ ell bR dM ha hd eO k7
  Ka LY Np
  oG mO lQ Nt Mt
  KY rD s8 rE
  aP dD lift β
 let L:=aF S aD
 let kG:ℤ:=aP*((L/ aD:ℕ):ℤ) -
  dD *((L/(∏ p∈S,p):ℕ):ℤ)+lift *(L:ℤ)
 have hL:0<L:=lH
  S aD bR aR
 have RJ:(L:ℝ)≤ZE (n:ℝ)^(13:ℝ):=by
  rw [show (13:ℝ)=((13:ℕ):ℝ) by norm_num,
   Yv]
  exact OQ aD bR dM
 have ag_:1≤n/(2*a)+1:=Se 1 _
 have afS:1≤n/(4*d)+1:=Se 1 _
 have mD:=DG
  S b n J target a d aD dS d8 dV
   τ ell aP dD lift β aR bR ha hd
   eO k7 mO lQ
       Nt Mt
 have LZ:=yI n hn
  (dO τ n)
  (c7 τ ell n)
  1 (n/(2*a)+1)
  1 (n/(4*d)+1)
  KY rD ag_ s8
    afS rE L hL RJ
  dS d8 dV
    Ka LY Np
    oG mO lQ a d kG β
 change
  ‖gG S b n J target a d aD
   dS d8 dV τ ell
       ((aP:ℝ)/ aD -
         (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
         (lift:ℝ)+β) -
   j5
       S n a d aD dS d8 dV
        τ ell kG β‖ ≤_
 rw[mD]
 exact LZ
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def cW (a n:ℕ):Finset ℕ:=
 ZJ 1 (n/(2*a)+1)
def cP (d n:ℕ):Finset ℕ:=
 ZJ 1 (n/(4*d)+1)
def c_
  (τ ell:ℝ) (n:ℕ):Finset ℕ:=
 ZJ (dO τ n)
  (c7 τ ell n)
lemma CH
  (a d n:ℕ) (τ ell:ℝ)
  (ha:0<a) (hd:0<d)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  dN
    (ZJ (l8 a n+1)
      (2*l8 a n+1))
    (ZJ 1 (n+1))
    (c_ τ ell n)
    a (2*d)⊆
   dN
    (cW a n)
    (cP d n)
    (c_ τ ell n)
    a (2*d):=by
 intro v hv
 obtain ⟨jV,BK⟩:=ZB.mp hv
 obtain ⟨iQ,o3⟩:=ZH.mp jV
 obtain ⟨dK,nO⟩:=ZH.mp o3
 have afT:=JK
  a n v.1 ha iQ
 have ae8:=
  (rF
    τ ell n v.2.2 k_.le j3.le).mp nO
 have ane:5*(a*v.1)≤n:=by
  have qU:(5:ℝ)*(a*v.1:ℕ)≤n:=by
   nlinarith[afT.2]
  exact_mod_cast qU
 have anf:10*v.2.2≤n:=by
  have qU:(10:ℝ)*v.2.2≤n:=by
   have ajZ:=
    mul_le_mul_of_nonneg_right jG.le
       (show (0:ℝ)≤n by positivity)
   nlinarith[ae8.2]
  exact_mod_cast qU
 have ah4:2*(a*v.1)≤n:=by omega
 have afU:4*d*v.2.1≤n:=by
  nlinarith[BK]
 have ael:0<v.1:=by
  have h:=(Zv.mp iQ).1
  omega
 have acW:0<v.2.1:=
  (Zv.mp dK).1
 unfold dN
 apply ZB.mpr
 refine ⟨ZH.mpr ⟨?_,
  ZH.mpr ⟨?_,nO⟩⟩,BK⟩
 · unfold cW
   apply Zv.mpr
   refine ⟨ael,?_⟩
   have pC:v.1≤n/(2*a):=by
    apply (Zt (by omega)).mpr
    nlinarith[ah4]
   omega
 · unfold cP
   apply Zv.mpr
   refine ⟨acW,?_⟩
   have pC:v.2.1≤n/(4*d):=by
    apply (Zt (by omega)).mpr
    nlinarith[afU]
   omega
lemma Bp
  (a d:ℕ) (τ ell:ℝ)
  (ha:0<a) (hd:0<d)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  ∀ᶠ n : ℕ in atTop,
   ell *(n:ℝ)^2/(160*(a:ℝ)*d)≤
    ((dN
      (cW a n)
      (cP d n)
      (c_ τ ell n)
      a (2*d)).card:ℝ):=by
 filter_upwards
  [y4
   a d τ ell ha hd k_ j3 jG] with n IE
 apply IE.trans
 exact_mod_cast YV
  (CH
    a d n τ ell ha hd k_ j3 jG)
def b6
  (a d n:ℕ) (τ ell β:ℝ):ℂ:=
 aO
   (c_ τ ell n)
   (fun _=>1) 1 β *
  aO
   (cW a n)
   (fun _=>1) (a:ℤ) β *
  aO
   (cP d n)
   (fun _=>1) (-2*(d:ℤ)) β
lemma Fp
  (a d n:ℕ) (τ ell:ℝ):
  (∫ β in (0:ℝ)..1,
    b6 a d n τ ell β)=
     ((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2*d)).card:ℂ):=by
 exact JL
  (dO τ n)
  (c7 τ ell n)
  1 (n/(2*a)+1)
  1 (n/(4*d)+1)
  a d
def jh
  (bC dS d8 dV a d:ℕ)
  (kG:ℤ):ℂ:=
 GoldbachChain.e
   ((dS:ℝ)*kG/bC)*
  GoldbachChain.e
   (((a:ℝ)*d8)*kG/bC)*
  GoldbachChain.e
   ((((-2*(d:ℤ):ℤ):ℝ)*dV)*
     kG/bC)
lemma Fv
  (S:Finset ℕ)
  (n a d aD dS d8 dV:ℕ)
  (τ ell:ℝ) (kG:ℤ) (β:ℝ):
  j5
    S n a d aD dS d8 dV
    τ ell kG β=
   jh
     (aF S aD)
     dS d8 dV a d kG*
    (1 /((aF S aD).totient:ℂ))^3*
      b6 a d n τ ell β:=by
 unfold j5
  e5
  jh
  b6
  c_
  cW
  cP
 simp only[U6,one_mul,Zw]
 ring
lemma Jv
  (cw bD aD:ℕ)
  (aP dD:ℤ):
  (volume (dL cw bD aD
    aP dD)).toReal=
     2/((aD:ℝ)*(bD +1)):=by
 unfold dL
 rw[U4,ENNReal.toReal_ofReal (by positivity)]
 ring
lemma CJ
  (cw bD aD:ℕ)
  (aP dD:ℤ):
  (volume (dL cw bD aD
    aP dD∩ZR (0:ℝ) 1)).toReal≤
     2/((aD:ℝ)*(bD +1)):=by
 have ai7 :
   volume (dL cw bD aD
    aP dD∩ZR (0:ℝ) 1)≤
    volume (dL cw bD aD
     aP dD):=
  measure_mono Zu
 calc
  (volume (dL cw bD aD
    aP dD∩ZR (0:ℝ) 1)).toReal≤
     (volume (dL cw bD aD
       aP dD)).toReal:=by
    apply ENNReal.toReal_mono _ ai7
    unfold dL
    rw[U4]
    exact ENNReal.ofReal_ne_top
  _ =_:=Jv
    cw bD aD aP dD
lemma oO
  (lower :ℕ→ℕ) (κ:ℝ) (tj:0<κ)
  (jZ:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (cw:ℕ):
  ∀ᶠ n : ℕ in atTop,
    ∀ aD : ℕ, 0<aD→
     ∀ aP dD :ℤ,
      (volume (dL cw
        (bZ lower n) aD
        aP dD∩ZR (0:ℝ) 1)).toReal*n≤
          2 *(aE n:ℝ)/
              (κ*aD):=by
 filter_upwards
  [t7
   lower κ tj jZ] with n Ku
 intro aD bR aP dD
 have Dh:(0:ℝ)<aD:=by
  exact_mod_cast bR
 have DJ:
   (0:ℝ)< (bZ lower n:ℝ)+1:=by
  positivity
 have aha:
   (n :ℝ)/((bZ lower n:ℝ)+1)≤
       (aE n:ℝ)/κ:=by
  exact_mod_cast Ku
 have aaI:=
  CJ
   cw (bZ lower n)
   aD aP dD
 calc
  (volume (dL cw
       (bZ lower n) aD
       aP dD∩ZR (0:ℝ) 1)).toReal*n≤
    (2 /((aD:ℝ)*
       (bZ lower n+1)))*n:=by
       exact mul_le_mul_of_nonneg_right aaI (by positivity)
  _ = (2 /(aD:ℝ))*
        ((n:ℝ)/(bZ lower n+1)):=by
    field_simp[ne_of_gt Dh,ne_of_gt DJ]
  _ ≤ (2 /(aD:ℝ))*
        ((aE n:ℝ)/κ):=by
    exact mul_le_mul_of_nonneg_left aha (by positivity)
  _ = 2 *(aE n:ℝ)/
        (κ*aD):=by ring
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def B9
  (length:ℕ) (b7:ℝ):ℝ:=
 if b7 - (round b7:ℝ)=0 then (length:ℝ)
 else min (length:ℝ)
  (1/(2* |b7 - (round b7:ℝ)|))
lemma Lz
  (lower upper :ℕ) (b7:ℤ) (β:ℝ):
  ‖aO (ZJ lower upper)
   (fun _=>1) b7 β‖ ≤
     B9 (upper - lower)
      ((b7:ℝ)*β):=by
 have ahb:=GoldbachChain.MinSum.aaz
  ((b7:ℝ)*β) lower upper
 unfold aO B9
 simpa only[one_mul,mul_one,X7,mul_comm,Sj] using ahb
lemma M7
  (δ β:ℝ) (hδ:0<δ)
  (jZ:δ≤β) (jO:β≤1 - δ):
  δ≤ |β - (round β:ℝ)| :=by
 by_cases alD:round β≤(0:ℤ)
 · have oZ:(round β:ℝ)≤ 0:=by exact_mod_cast alD
   rw[abs_of_nonneg (by linarith)]
   linarith
 · have akn:(1:ℤ)≤ round β:=by omega
   have oZ:(1:ℝ)≤(round β:ℝ):=by
    exact_mod_cast akn
   rw[abs_of_nonpos (by linarith)]
   linarith
lemma OT
  (n:ℕ) (τ ell δ β:ℝ) (hδ:0<δ)
  (hβ:β∈Zy δ (1 - δ)):
  ‖aO
   (c_ τ ell n)
   (fun _=>1) 1 β‖ ≤1/(2*δ):=by
 have ah5:=M7
  δ β hδ hβ.1 hβ.2
 have Sz:β - (round β:ℝ)≠0:=by
  intro iO
  rw[iO,abs_zero]at ah5
  linarith
 have ahb:=Lz
  (dO τ n)
  (c7 τ ell n) 1 β
 change
  ‖aO
   (ZJ (dO τ n)
     (c7 τ ell n))
   (fun _=>1) 1 β‖ ≤_
 rw [B9,U6,one_mul,
  if_neg Sz]at ahb
 calc
  _ ≤1/(2* |β - (round β:ℝ)|):=
   ahb.trans (min_le_right _ _)
  _ ≤1/(2*δ):=by
   gcongr
lemma Lc
  (a d n:ℕ) (τ ell δ:ℝ)
  (ha:0<a) (hd:0<d) (hδ:0<δ):
  ‖∫ β in Zy δ (1 - δ),
   b6 a d n τ ell β‖ ≤
    (1 / (2*δ))/2*
      (((cW a n).card:ℝ)+
          ((cP d n).card:ℝ)):=by
 let first:ℝ→ℂ:= fun β=>
  aO
   (c_ τ ell n)
   (fun _=>1) 1 β
 let je:ℝ→ℂ:= fun β=>
  aO
   (cW a n)
   (fun _=>1) (a:ℤ) β
 let jN:ℝ→ℂ:= fun β=>
  aO
   (cP d n)
   (fun _=>1) (-2*(d:ℤ)) β
 have ko:Continuous first:=by
  dsimp[first]
  unfold aO GoldbachChain.e
  fun_prop
 have kA:Continuous je:=by
  dsimp[je]
  unfold aO GoldbachChain.e
  fun_prop
 have LW:Continuous jN:=by
  dsimp[jN]
  unfold aO GoldbachChain.e
  fun_prop
 have qZ:Zy δ (1 - δ)⊆ZR (0:ℝ) 1:=by
  intro β hβ
  constructor<;>linarith[hβ.1,hβ.2]
 have OI:=qX
  first je jN ko kA LW
  (Zy δ (1 - δ)) measurableSet_Icc qZ
  (1/(2*δ)) (by positivity)
  (fun β hβ=>OT
    n τ ell δ β hδ hβ)
 have C8:(a:ℤ)≠0:=by
  exact_mod_cast (Yf ha)
 have Qr :(-2*(d:ℤ))≠0:=by
  exact mul_ne_zero (by norm_num) (by
   exact_mod_cast (Yf hd))
 have O7:
   (∫ β in (0:ℝ)..1, ‖je β‖ ^2)=
     ((cW a n).card:ℝ):=by
  dsimp[je]
  rw[zE _ _ _ C8]
  simp
 have Sl:
   (∫ β in (0:ℝ)..1, ‖jN β‖ ^2)=
     ((cP d n).card:ℝ):=by
  dsimp[jN]
  rw[zE _ _ _ Qr]
  simp
 rw[O7,Sl]at OI
 exact OI
lemma Gw
  (a d n:ℕ) (τ ell δ:ℝ)
  (ha:0<a) (hd:0<d) (hδ:0<δ):
  ‖∫ β in Zy δ (1 - δ),
   b6 a d n τ ell β‖ ≤
    (n:ℝ)/(2*δ):=by
 have OU:=Lc
  a d n τ ell δ ha hd hδ
 have iQ:(cW a n).card≤n:=by
  simpa[cW] using
   (XT n (2*a))
 have jP:
   (cP d n).card≤n:=by
  simpa[cP] using
   (XT n (4*d))
 have ang:
   ((cW a n).card:ℝ)≤n:=by
  exact_mod_cast iQ
 have amW:
   ((cP d n).card:ℝ)≤n:=by
  exact_mod_cast jP
 calc
  _ ≤ (1 /(2*δ))/2*
   (((cW a n).card:ℝ)+
     ((cP d n).card:ℝ)):= OU
  _≤(1/(2*δ))/2*((n:ℝ)+n):=by gcongr
  _=(n:ℝ)/(2*δ):=by ring
def cO
  (lower :ℕ→ℕ) (n aD:ℕ):ℝ:=
 1 /((aD:ℝ)*
  ((bZ lower n:ℝ)+1))
lemma Fw
  (lower :ℕ→ℕ) (n:ℕ)
  (kM:lower n≤n)
  (dM:aE n≤n):
  aE n *
   (bZ lower n+1)≤2*n:=by
 calc
  aE n *
    (bZ lower n+1)=
   aE n*bZ lower n+
    aE n:=by ring
  _ ≤ lower n+aE n:=
   X6
    (Dw lower n) _
  _≤n+n:=Nat.add_le_add kM dM
  _=2*n:=by ring
lemma qN
  (lower :ℕ→ℕ) (a d n aD:ℕ) (τ ell:ℝ)
  (ha:0<a) (hd:0<d)
  (hn:0<n) (bR:0<aD)
  (acX:0<aE n)
  (ae9:aE n≤n)
  (kM:lower n≤n):
  ‖∫ β in Zy
    (cO lower n aD)
    (1 - cO lower n aD),
   b6 a d n τ ell β‖ /
    (n:ℝ)^2≤
   (aD:ℝ)/(aE n:ℝ):=by
 let δ:= cO lower n aD
 have Rg:(0:ℝ)<n:=by exact_mod_cast hn
 have Dh:(0:ℝ)<aD:=by
  exact_mod_cast bR
 have DJ:(0:ℝ)<aE n:=by
  exact_mod_cast acX
 have acY:
   (0:ℝ)< (bZ lower n:ℝ)+1:=by
  positivity
 have hδ:0<δ:=by
  dsimp[δ,cO]
  positivity
 have OU:=Gw
  a d n τ ell δ ha hd hδ
 have ahc:=Fw
  lower n kM ae9
 have ae_ :
   (aE n:ℝ)*
         ((bZ lower n:ℝ)+1)≤
    2*(n:ℝ):=by
  exact_mod_cast ahc
 change
  ‖∫ β in Zy δ (1 - δ),
   b6 a d n τ ell β‖ /
    (n:ℝ)^2≤_
 calc
  _ ≤((n:ℝ)/(2*δ))/(n:ℝ)^2:=by
   exact div_le_div_of_nonneg_right OU (by positivity)
  _ = ((aD:ℝ)*
    ((bZ lower n:ℝ)+1))/
         (2*n):=by
   dsimp[δ,cO]
   field_simp
  _ ≤ (aD:ℝ)/(aE n:ℝ):=by
   apply (div_le_div_iff₀ (by positivity) DJ).mpr
   nlinarith[mul_le_mul_of_nonneg_left ae_
    (le_of_lt Dh)]
lemma oN:
  ∀ᶠ n:ℕ in atTop,aE n≤n:=by
 have Bn:
   ∀ᶠ n:ℕ in atTop,(1:ℝ)*n≤((fun m:ℕ=>m) n:ℝ):=
  Eventually.of_forall (fun _=>by simp)
 have acP:=
  mC
   (fun n:ℕ=>n) 1 (by norm_num) Bn 1 (by norm_num)
 filter_upwards [acP] with n hn
 have Ri:aE n≤
   aE n^3:=
  Sa (by norm_num) _
 exact Ri.trans (by simpa using hn)
lemma qI
  (lower :ℕ→ℕ)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   ∀ aD : ℕ,
    0 < aD →aD ≤ c8 n^6→
     ‖∫ β in Zy
       (cO lower n aD)
       (1 - cO lower n aD),
      b6 a d n τ ell β‖ /
       (n:ℝ)^2≤
      1/(c8 n:ℝ)^6:=by
 filter_upwards
  [eventually_gt_atTop (0:ℕ),
   (tendsto_atTop.1 jq 1),
   oN,
   kM] with n hn n9 Ku jO
 intro aD bR Mv
 have ad3:(0:ℝ)<c8 n:=by
  exact_mod_cast n9
 have dM:0<aE n:=by
  unfold aE
  positivity
 have aaV:=qN
  lower a d n aD τ ell ha hd hn bR
  dM Ku jO
 have ahd:(aD:ℝ)≤
   (c8 n:ℝ)^6:=by
  exact_mod_cast Mv
 calc
  _≤(aD:ℝ)/(aE n:ℝ):=aaV
  _ ≤ (c8 n:ℝ)^6/
       (aE n:ℝ):=by
   exact div_le_div_of_nonneg_right ahd (by positivity)
  _ =1/(c8 n:ℝ)^6:=by
   unfold aE
   push_cast
   field_simp
lemma rS:
  Tendsto (fun n:ℕ=>1/(c8 n:ℝ)^6)
   atTop (nhds 0):=by
 have n9:
   Tendsto (fun n:ℕ=> (c8 n:ℝ)) atTop atTop:=
  (YA (R:=ℝ)).comp
    jq
 simpa[one_div,inv_pow] using n9.inv_tendsto_atTop.pow 6
def lZ
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM 1 (c8 n^6),
  ((aW b8 aD:ℝ):ℂ)*
    ∫ β in Zy
      (cO lower n aD)
      (1 - cO lower n aD),
     b6 a d n τ ell β
lemma Er
  (b8:ℕ) (lower :ℕ→ℕ)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   ‖lZ
    b8 lower a d n τ ell‖ /(n:ℝ)^2≤
    (1 / (c8 n:ℝ)^6)*
      ∑' aD:ℕ,
       ‖aW
        b8 aD‖ :=by
 have D5:=
  jR b8
 filter_upwards
  [qI
   lower kM a d ha hd τ ell] with n Mv
 let F:=ZM 1 (c8 n^6)
 let Fy:ℝ:=1/(c8 n:ℝ)^6
 let term :ℕ→ℂ:= fun aD =>
  ((aW b8 aD:ℝ):ℂ)*
    ∫ β in Zy
      (cO lower n aD)
      (1 - cO lower n aD),
     b6 a d n τ ell β
 have EU : ∀ aD∈F,
   ‖term aD‖ /(n:ℝ)^2≤
    Fy * ‖aW
     b8 aD‖ :=by
  intro aD bR
  have an3:1≤aD ∧
    aD ≤ c8 n^6:=
   ZK.mp bR
  have OU:=Mv aD (by omega) an3.2
  dsimp[term,Fy]
  rw[YN,Yk]
  calc
   ‖aW
        b8 aD‖ *
        ‖∫ β in Zy
          (cO lower n aD)
          (1 - cO lower n aD),
         b6
          a d n τ ell β‖ /(n:ℝ)^2=
    ‖aW
        b8 aD‖ *
        (‖∫ β in Zy
           (cO lower n aD)
           (1 - cO lower n aD),
          b6
           a d n τ ell β‖ /(n:ℝ)^2):=by ring
   _ ≤ ‖aW
        b8 aD‖ *
         (1/(c8 n:ℝ)^6):=
    mul_le_mul_of_nonneg_left OU (norm_nonneg _)
   _ =_:=by
    rw[Yq]
    ring
 have RO :
   (∑ aD ∈F,
     ‖aW b8 aD‖)≤
     ∑' aD:ℕ,
      ‖aW
       b8 aD‖ :=
  D5.sum_le_tsum F (fun _ _=>norm_nonneg _)
 change ‖∑ aD∈F,term aD‖ /(n:ℝ)^2≤
  Fy *_
 calc
  _ ≤(∑ aD∈F, ‖term aD‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  _ = ∑ aD∈F,
    (‖term aD‖ /(n:ℝ)^2):=by
   rw[Yt]
  _ ≤ ∑ aD∈F,
   Fy * ‖aW
    b8 aD‖ :=ZP EU
  _ = Fy *∑ aD∈F,
    ‖aW
     b8 aD‖ :=by
   rw[Zk]
  _ ≤ Fy *∑' aD:ℕ,
    ‖aW
     b8 aD‖ :=
   mul_le_mul_of_nonneg_left RO (by dsimp[Fy]; positivity)
lemma DK
  (b8:ℕ) (lower :ℕ→ℕ)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖lZ
     b8 lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 have sw :
   Tendsto
    (fun n : ℕ=>
     (1 / (c8 n:ℝ)^6)*
       ∑' aD:ℕ,
          ‖aW
           b8 aD‖)
    atTop (nhds 0):=by
  simpa using
   rS.mul_const
    (∑' aD:ℕ,
     ‖aW
      b8 aD‖)
 exact Zq
  (Eventually.of_forall (fun n=>by positivity))
  (Er
    b8 lower kM a d ha hd τ ell)
  sw
end Erdos689
end
section
open Finset
namespace Erdos689
lemma Dj
  (bC:ℕ) (b7:ℤ)
  (f7:0<bC)
  (lW:¬ (bC:ℤ)∣b7):
  (∑ t∈ZC bC,
    GoldbachChain.e (((b7:ℝ)*t)/bC))=0:=by
 simpa[lW] using
  (GoldbachChain.MinorArc.DX
    b7 bC f7.ne')
lemma q7
  (aV aD:ℕ)
  (Ac:Squarefree aV)
  (bR:0<aD):
  ZD
   (XZ aD aV/ aD) aD:=by
 let G:=ZQ aV aD
 let L:=XZ aD aV
 have hG:0<G:=Nat.gcd_pos_of_pos_right aV bR
 have s7:aD ∣L:=
  Wa aD aV
 have ah6:G∣aV:=Xz aV aD
 have ai8:aD *(L/ aD)=L:=
  Zb s7
 have ai9:G*(aV/G)=aV:=
  Zb ah6
 have jV:G*L=aD *aV:=by
  simpa[G,L,WG] using
   (Nat.gcd_mul_lcm aD aV)
 have nW :
   (aD *G)*(L/ aD)=
     (aD *G)*(aV/G):=by
  calc
   (aD *G)*(L/ aD)=
     G*(aD *(L/ aD)):=by ring
   _=G*L:=by rw[ai8]
   _=aD *aV:=jV
   _=aD *(G*(aV/G)):=by rw[ai9]
   _=(aD *G)*(aV/G):=by ring
 have abz:L/ aD =aV/G:=
  UQ (YW bR hG) nW
 change ZD (L/ aD) aD
 rw[abz]
 exact Vd Ac bR.ne'
lemma po
  (aV aD p:ℕ)
  (hp:p.Prime)
  (Ac:Squarefree aV)
  (oz:p∣aV)
  (qy:p^2∣aD):
  p∣XZ aD aV/ aV:=by
 let L:=XZ aD aV
 have aak:aV∣L:=
  SM aD aV
 have aal:p^2∣L:=dvd_trans qy
  (Wa aD aV)
 have ahe:aV/p∣L:=
  dvd_trans (VQ oz) aak
 have cI:ZD (aV/p) p:=by
  have h:=Vd
   Ac hp.ne_zero
  simpa[SU oz] using h
 have aem:ZD (p^2) (aV/p):=
  (cI.pow_right 2).symm
 have jV:p^2*(aV/p)∣L:=
  aem.mul_dvd_of_dvd_of_dvd aal ahe
 have OV:p*(aV/p)=aV:=
  Zb oz
 have PI:p^2*(aV/p)=p*aV:=by
  rw[pow_two,X7,OV]
 apply (Yw aak).mpr
 simpa[PI,XN] using jV
lemma Ea
  (aV aD p aP:ℕ)
  (dD lift:ℤ)
  (hp:p.Prime)
  (Ac:Squarefree aV)
  (bR:0<aD)
  (oz:p∣aV)
  (qy:p^2∣aD)
  (fG:ZD aP aD):
  ¬ (p : ℤ)∣
   (aP :ℤ)*
     ((XZ aD aV/ aD:ℕ):ℤ) -
    dD *
     ((XZ aD aV/ aV:ℕ):ℤ)+
    lift *(XZ aD aV:ℤ):=by
 let L:=XZ aD aV
 have Nu:p∣aD:=
  dvd_trans (by simp:p∣p^2) qy
 have afV:¬ p∣aP:=by
  have cI:= fG.coprime_dvd_right Nu
  exact hp.coprime_iff_not_dvd.mp cI.symm
 have aen:ZD (L/ aD) aD:=
  q7
   aV aD Ac bR
 have ako:¬ p∣L/ aD:=by
  have cI:=aen.coprime_dvd_right Nu
  exact hp.coprime_iff_not_dvd.mp cI.symm
 have aeo:p∣L/ aV:=
  po
   aV aD p hp Ac oz qy
 have ai_:p∣L:=dvd_trans Nu
  (Wa aD aV)
 have acq:(p:ℤ)∣((L/ aV:ℕ):ℤ):=
  Xm.mpr aeo
 have afW:(p:ℤ)∣(L:ℤ):=
  Xm.mpr ai_
 have pJ:(p:ℤ)∣dD *((L/ aV:ℕ):ℤ):=
  dvd_mul_of_dvd_right acq dD
 have aeK:(p:ℤ)∣lift *(L:ℤ):=
  dvd_mul_of_dvd_right afW lift
 intro lW
 have ko : (p:ℤ)∣
   (aP:ℤ)*((L/ aD:ℕ):ℤ):=by
  have ah7 :
    (aP : ℤ)*((L/ aD:ℕ):ℤ)=
        ((aP :ℤ)*((L/ aD:ℕ):ℤ) -
           dD *((L/ aV:ℕ):ℤ)+
           lift *(L:ℤ))+
          dD *((L/ aV:ℕ):ℤ) - lift *(L:ℤ):=by
   ring
  rw[ah7]
  exact dvd_sub (dvd_add lW pJ) aeK
 have Db:p∣aP*(L/ aD):=by
  exact_mod_cast ko
 rcases hp.dvd_mul.mp Db with ko | kA
 · exact afV ko
 · exact ako kA
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
def iw
  (S:Finset ℕ) (aD:ℕ):Finset (ℕ×ℕ×ℕ):=
 (Finset.range (aF S aD)).product
   ((ZC (aF S aD)).product
     (ZC (aF S aD)))
def kd
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD:ℕ) (bF:ℕ×ℕ×ℕ):Prop:=
 bF.1 % (∏ p∈S,p)=target∧
  ZD bF.1 (aF S aD)∧
  ZD bF.2.1 (aF S aD)∧
  ZD bF.2.2 (aF S aD)∧
  e6 S b (2*(a*bF.2.1))=0∧
  e6 S b (2*(2*d*bF.2.2))=0
def cE
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD:ℕ):Finset (ℕ×ℕ×ℕ):=by
 classical
 exact (iw S aD).filter
  (kd S b target a d aD)
def jt
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD:ℕ):Finset (ℕ×ℕ×ℕ):=by
 classical
 exact (iw S aD).filter
  (fun bF=>
    ¬ kd S b target a d aD bF)
lemma Eb
  (S:Finset ℕ) (aD:ℕ):
  (iw S aD).card=
    (aF S aD)^3:=by
 simp[iw,pow_succ,X7]
lemma J4
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD bD:ℕ)
  (bR:0<aD)
  (dM:aD ≤bD)
  (aR:∀ p∈S,p.Prime):
  (cE
    S b target a d aD).card≤
     ((∏ p∈S,p)*bD)^3:=by
 have PX :
   (cE
     S b target a d aD).card≤
     (iw S aD).card:=by
  classical
  change
   ((iw S aD).filter
     (kd
       S b target a d aD)).card≤_
  exact Uj _ _
 rw[Eb]at PX
 exact PX.trans
  (xh
    S aD bD bR dM aR)
lemma AS
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target a d aD:ℕ) (τ ell:ℝ) (α:ℝ)
  (bR:0<aD)
  (aR:∀ p∈S,p.Prime):
  dQ S b n J target a d τ ell α=
   (∑ bF∈cE
      S b target a d aD,
     gG
      S b n J target a d aD
      bF.1 bF.2.1 bF.2.2 τ ell α)+
   ∑ bF ∈jt
      S b target a d aD,
     gG
      S b n J target a d aD
      bF.1 bF.2.1 bF.2.2 τ ell α:=by
 classical
 have MW:=DB
  S b n J target a d aD τ ell α bR aR
 have amX :
   dQ S b n J target a d τ ell α=
    ∑ bF ∈iw S aD,
     gG
      S b n J target a d aD
      bF.1 bF.2.1 bF.2.2 τ ell α:=by
  simpa[iw,
   gG,Yp] using MW
 rw[amX]
 simpa[cE,
  jt] using
  (Wr
  (iw S aD)
  (kd S b target a d aD)
  (fun bF=>gG
    S b n J target a d aD
    bF.1 bF.2.1 bF.2.2 τ ell α)).symm
lemma uZ
  (n:ℕ):
  f4 n=
   (n:ℝ)*dW n:=by
 unfold f4
  dW
 ring
lemma I8 (hOMAStop1 :_root_.vX)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR:∀ p∈S,p.Prime):
  ∃ c C : ℝ, 0 < c ∧ 0<C∧
   ∀ᶠ n : ℕ in Xn,
    ∀ (J target a d aD:ℕ) (τ ell:ℝ),
     0<aD→aD ≤aE n→
     0<a→0<d→
     target∈fo S b J→
     dO τ n≤ c7 τ ell n→
     c7 τ ell n≤n→
     n/(2*a)+1≤n→
     n/(4*d)+1≤n→
     ∀ aP dD lift :ℤ,∀ β:ℝ,
      let L:=aF S aD
      let kG:ℤ:=aP*((L/ aD:ℕ):ℤ) -
       dD *((L/(∏ p∈S,p):ℕ):ℤ)+lift *(L:ℤ)
      let α:ℝ:=(aP:ℝ)/ aD -
       (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
       (lift:ℝ)+β
      ‖dQ S b n J target a d τ ell α -
       ((∑ bF ∈ cE
               S b target a d aD,
              j5
               S n a d aD bF.1 bF.2.1 bF.2.2
                τ ell kG β)+
              ∑ bF ∈ jt
               S b target a d aD,
               gG
                S b n J target a d aD
                 bF.1 bF.2.1 bF.2.2 τ ell α)‖ ≤
       ∑ bF ∈ cE
              S b target a d aD,
               (iW
                 c C n L bF.1 bF.2.1 bF.2.2 a d
                 (dO τ n)
                 (c7 τ ell n)
                 1 (n/(2*a)+1)
                 1 (n/(4*d)+1)
                 kG β+
                 f4 n):=by
 classical
 obtain ⟨c,C,hc,hC,yI⟩:=
  (DH (hOMAStop1:=hOMAStop1))
    S b aR
 refine ⟨c,C,hc,hC,?_⟩
 filter_upwards [yI] with n hn
 intro J target a d aD τ ell bR dM
  ha hd eO KY rD s8 rE
  aP dD lift β
 let L:=aF S aD
 let kG:ℤ:=aP*((L/ aD:ℕ):ℤ) -
  dD *((L/(∏ p∈S,p):ℕ):ℤ)+lift *(L:ℤ)
 let α:ℝ:=(aP:ℝ)/ aD -
  (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
  (lift:ℝ)+β
 let Rz:= cE
  S b target a d aD
 let O9:=jt
  S b target a d aD
 let zD:ℕ×ℕ×ℕ→ℂ:= fun bF=>
  gG S b n J target a d aD
   bF.1 bF.2.1 bF.2.2 τ ell α
 let smooth:ℕ×ℕ×ℕ→ℂ:= fun bF=>
  j5 S n a d aD
   bF.1 bF.2.1 bF.2.2 τ ell kG β
 let error :ℕ×ℕ×ℕ→ℝ:= fun bF=>
  iW
   c C n L bF.1 bF.2.1 bF.2.2 a d
   (dO τ n)
   (c7 τ ell n)
   1 (n/(2*a)+1)
   1 (n/(4*d)+1)
   kG β+f4 n
 have Io:=AS
  S b n J target a d aD τ ell α bR aR
 change
  ‖dQ S b n J target a d τ ell α -
   ((∑ bF∈Rz,smooth bF)+
       ∑ bF∈O9,zD bF)‖ ≤
   ∑ bF∈Rz,error bF
 rw[Io]
 change
  ‖((∑ bF∈Rz,zD bF)+
       ∑ bF∈O9,zD bF) -
   ((∑ bF∈Rz,smooth bF)+
       ∑ bF∈O9,zD bF)‖ ≤
   ∑ bF∈Rz,error bF
 have PS:
   ((∑ bF∈Rz,zD bF)+
       ∑ bF∈O9,zD bF) -
   ((∑ bF∈Rz,smooth bF)+
       ∑ bF∈O9,zD bF)=
       ∑ bF∈Rz,(zD bF - smooth bF):=by
  rw[Yl]
  ring
 rw[PS]
 calc
  ‖∑ bF∈Rz,(zD bF - smooth bF)‖ ≤
       ∑ bF∈Rz, ‖zD bF - smooth bF‖ :=
   norm_sum_le _ _
  _ ≤ ∑ bF ∈ Rz,error bF:=by
     apply ZP
     intro bF k5
     have acr :
        bF ∈ (iw S aD).filter
           (kd
             S b target a d aD):=by
      simpa[Rz,cE] using k5
     have nU:=(ZB.mp acr)
     have Ql:=ZH.mp nU.1
     have LQ:=ZH.mp Ql.2
     have nO:bF.1<L:=ZI.mp Ql.1
     have iQ:bF.2.1<L:=ZI.mp LQ.1
     have jP:bF.2.2<L:=ZI.mp LQ.2
     have z8:
        bF.1 % (∏ p∈S,p)=target∧
           ZD bF.1 L∧
           ZD bF.2.1 L∧
           ZD bF.2.2 L∧
           e6 S b (2*(a*bF.2.1))=0∧
           e6 S b (2*(2*d*bF.2.2))=0:=by
      exact nU.2
     rcases z8 with
       ⟨k7,oG,mO,lQ,
        Nt,Mt⟩
     exact hn J target a d aD
       bF.1 bF.2.1 bF.2.2 τ ell
       bR dM ha hd eO k7
       nO iQ jP oG mO lQ
       Nt Mt KY rD
       s8 rE aP dD lift β
end Erdos689
end
section
open Finset Filter
open scoped Topology
namespace Erdos689
def g7
  (jc left right a d:ℕ):ℤ:=
 (jc:ℤ)+(a:ℤ)*left - 2*(d:ℤ)*right
def dH
  (jc left right a d:ℕ) (center :ℝ):ℂ:=
 GoldbachChain.e ((jc:ℝ)*center)*
  GoldbachChain.e (((a:ℝ)*left)*center)*
  GoldbachChain.e
   ((((-2*(d:ℤ):ℤ):ℝ)*right)*center)
lemma kT
  (jc left right a d:ℕ) (center :ℝ):
  dH jc left right a d center=
   GoldbachChain.e
    ((g7
      jc left right a d:ℝ)*center):=by
 unfold dH
  g7
 rw[GoldbachChain.LH,GoldbachChain.LH]
 congr 1
 push_cast
 ring
lemma wQ
  (bC jc left right a d:ℕ):
  (bC :ℤ)∣
    g7 jc left right a d↔
   (a*left+jc) % bC=(2*d*right) % bC:=by
 have akp :
   g7 jc left right a d=
    ((a*left+jc:ℕ):ℤ) -
      ((2*d*right:ℕ):ℤ):=by
  unfold g7
  push_cast
  ring
 rw[akp]
 constructor
 · intro o_
   exact (WR.mpr o_).symm
 · intro ND
   exact WR.mp ND.symm
lemma DM
  (aV aD jc left right a d:ℕ)
  (aP M8:ℤ)
  (aR:0<aV):
  (∑ dD ∈ ZC aV,
    dH jc left right a d
     ((aP:ℝ)/ aD -
       (dD:ℝ)/ aV+(M8:ℝ)))=
    GoldbachChain.e
     (((g7
       jc left right a d:ℝ)*aP)/ aD)*
     if (a*left+jc) % aV=
        (2*d*right) % aV
       then (aV:ℂ) else 0:=by
 let Ec:=g7
  jc left right a d
 have Ao (dD :ℕ):
   dH jc left right a d
    ((aP:ℝ)/ aD -
      (dD:ℝ)/ aV+(M8:ℝ))=
    GoldbachChain.e (((Ec:ℝ)*aP)/ aD)*
      GoldbachChain.e ((((-Ec:ℤ):ℝ)*dD)/ aV):=by
  rw[kT]
  have Io :
    (Ec : ℝ)*
      ((aP:ℝ)/ aD -
        (dD:ℝ)/ aV+(M8:ℝ))=
     (((Ec:ℝ)*aP)/ aD +
       (((-Ec:ℤ):ℝ)*dD)/ aV)+
         (((Ec*M8:ℤ):ℝ)):=by
   push_cast
   ring
  rw [Io, ← GoldbachChain.LH,
   GoldbachChain.MinorArc.aaM,mul_one,
   ← GoldbachChain.LH]
 calc
  (∑ dD ∈ ZC aV,
    dH jc left right a d
     ((aP:ℝ)/ aD -
       (dD:ℝ)/ aV+(M8:ℝ)))=
     ∑ dD ∈ ZC aV,
       GoldbachChain.e (((Ec:ℝ)*aP)/ aD)*
        GoldbachChain.e
         ((((-Ec:ℤ):ℝ)*dD)/ aV):=by
       apply ZG rfl
       intro dD pJ
       exact Ao dD
  _=GoldbachChain.e (((Ec:ℝ)*aP)/ aD)*
    ∑ dD ∈ZC aV,
     GoldbachChain.e
      ((((-Ec:ℤ):ℝ)*dD)/ aV):=by
    rw[Zk]
  _=GoldbachChain.e (((Ec:ℝ)*aP)/ aD)*
    (if (aV:ℤ)∣ -Ec then (aV:ℂ) else 0):=by
    rw [GoldbachChain.MinorArc.DX
      (-Ec) aV aR.ne']
  _ = _ := by
    by_cases ND:
     (a *left+jc) % aV=
       (2*d*right) % aV
    · have o_:(aV:ℤ)∣Ec:=
       (wQ
         aV jc left right a d).mpr ND
      simp[Ec,ND,o_]
    · have hnot:¬ (aV:ℤ)∣Ec:=by
       intro o_
       exact ND
        ((wQ
            aV jc left right a d).mp o_)
      simp[Ec,ND,hnot]
lemma qv
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD:ℕ)
  (aP M8:ℤ)
  (c5:(ℕ×ℕ×ℕ)→ℂ)
  (aR:∀ p∈S,p.Prime):
  (∑ dD ∈ Finset.range (∏ p∈S,p),
    ∑ bF ∈ cE
      S b target a d aD,
     c5 bF *
      dH
       bF.1 bF.2.1 bF.2.2 a d
       ((aP :ℝ)/ aD -
         (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
          (M8:ℝ)))=
    (((∏ p ∈ S, p) :ℕ):ℂ)*
      ∑ bF ∈
        (cE
            S b target a d aD).filter
            (fun bF=>
              (a *bF.2.1+bF.1) % (∏ p∈S,p)=
                (2*d*bF.2.2) % (∏ p∈S,p)),
       c5 bF*
        GoldbachChain.e
         (((g7
                bF.1 bF.2.1 bF.2.2 a d:ℝ)*
                 aP)/ aD):=by
 classical
 let W:=∏ p∈S,p
 let aam:= cE
  S b target a d aD
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 change
  (∑ dD ∈ Finset.range W,
    ∑ bF ∈ aam,
     c5 bF *
      dH
           bF.1 bF.2.1 bF.2.2 a d
           ((aP:ℝ)/ aD -
             (dD:ℝ)/W+(M8:ℝ)))=
    (W : ℂ) *
     ∑ bF ∈ aam.filter
         (fun bF=>
           (a *bF.2.1+bF.1) % W=
             (2*d*bF.2.2) % W),
         c5 bF *
           GoldbachChain.e
            (((g7
               bF.1 bF.2.1 bF.2.2 a d:ℝ)*
                aP)/ aD)
 rw[YB]
 simp_rw[← Zk]
 simp_rw[DM
  W aD _ _ _ a d aP M8 hW]
 rw[Zp,Zk]
 apply ZG rfl
 intro bF k5
 by_cases s4:
  (a *bF.2.1+bF.1) % W=
       (2*d*bF.2.2) % W
 · simp[s4]
   ring
 · simp[s4]
end Erdos689
end
section
open Finset
namespace Erdos689
lemma Oa
  (kq count:ℕ) (IE:0<kq) (f:ℕ→ℂ):
  (∑ t ∈ZC (kq*count),f t)=
    ∑ u∈ZC kq,∑ j∈ZC count,
     f (u+kq*j):=by
 classical
 have aja:
   (∑ u∈ZC kq,∑ j∈ZC count,
     f (u+kq*j))=
   ∑ pair∈(ZC kq).product (ZC count),
     f (pair.1+kq*pair.2):=by
  simp[Yp]
 rw[aja]
 symm
 apply Wi
  (fun pair _=>pair.1+kq*pair.2)
 · intro pair LI
   obtain ⟨hu,hj⟩:=ZH.mp LI
   have aou:=ZI.mp hu
   have ah8:=ZI.mp hj
   apply ZI.mpr
   calc
    pair.1+kq*pair.2<kq+kq*pair.2:=by omega
    _=kq*(pair.2+1):=by ring
    _≤kq*count:=W9 kq (by omega)
 · intro x hx y hy nW
   have akq:x.1<kq:=
    ZI.mp (ZH.mp hx).1
   have akr :y.1<kq:=
    ZI.mp (ZH.mp hy).1
   have pD:= congrArg (fun t:ℕ=>t % kq) nW
   have ko:x.1=y.1:=by
    simpa[XK,Zo akq,
     Zo akr] using pD
   have kA:x.2=y.2:=by
    apply UQ IE
    apply Nat.add_left_cancel (n:=x.1)
    simpa[ko] using nW
   exact XQ ko kA
 · intro t ht
   have alE:=ZI.mp ht
   have ko:t % kq<kq:=Yh t IE
   have kA:t/kq<count:=by
    apply (Wk IE).mpr
    simpa[XN] using alE
   refine ⟨(t % kq,t/kq),
    ZH.mpr
     ⟨ZI.mpr ko,
         ZI.mpr kA⟩,?_⟩
   exact WB t kq
 · intro pair LI
   rfl
lemma G7
  (aV kq u j:ℕ) (o_:aV∣kq):
  (u+kq*j) % aV=u % aV:=by
 simp[XK,Yj,XO o_]
lemma KE
  (p kq u j:ℕ) (o_:p∣kq):
  ZD (u+kq*j) (p*kq)↔
   ZD u (p*kq):=by
 obtain ⟨m,hm⟩:= o_
 rw[Zj,Zj]
 constructor
 · rintro ⟨hp,IE⟩
   refine ⟨?_,?_⟩
   · have Ih:u+kq*j=u+p*(m*j):=by
      rw[hm]
      ring
     rw[Ih]at hp
     exact (XM u p (m*j)).mp hp
   · exact (XM u kq j).mp IE
 · rintro ⟨hp,IE⟩
   refine ⟨?_,?_⟩
   · have Ih:u+kq*j=u+p*(m*j):=by
      rw[hm]
      ring
     rw[Ih]
     exact (XM u p (m*j)).mpr hp
   · exact (XM u kq j).mpr IE
lemma Nv
  (kq p u j:ℕ) (b7:ℤ)
  (IE:0<kq) (hp:0<p):
  GoldbachChain.e
    (((b7:ℝ)*(u+kq*j))/(kq*p))=
   GoldbachChain.e (((b7:ℝ)*u)/(kq*p))*
    GoldbachChain.e (((b7:ℝ)*j)/p):=by
 have aov:(kq:ℝ)≠0:=by exact_mod_cast IE.ne'
 have aow:(p:ℝ)≠0:=by exact_mod_cast hp.ne'
 rw[GoldbachChain.LH]
 congr 1
 field_simp
lemma qo
  (aV bC p residue:ℕ)
  (b7:ℤ) (c5:ℕ→ℂ)
  (hp:p.Prime) (f7:0<bC)
  (qy:p^2∣bC)
  (aR:aV∣bC/p)
  (lW:¬ (p:ℤ)∣b7)
  (PY :
    ∀ u<bC/p,∀ j<p,
     c5 (u+(bC/p)*j)= c5 u):
  (∑ t ∈(ZC bC).filter
     (fun t=>t % aV=residue∧ZD t bC),
    c5 t *
     GoldbachChain.e (((b7:ℝ)*t)/bC))=0:=by
 classical
 let kq:=bC/p
 have abA:p∣bC:=
  dvd_trans (by simp:p∣p^2) qy
 have vk:kq*p=bC:=by
  simpa[kq,XN] using
   (Zb abA)
 have IE:0<kq:=by
  apply Xl
  · exact YS f7 abA
  · exact hp.pos
 have aks:p∣kq:=by
  apply (Yw abA).mpr
  simpa[pow_two] using qy
 have Km:
   (∑ j∈ZC p,
     GoldbachChain.e (((b7:ℝ)*j)/p))=0:=
  Dj
   p b7 hp.pos lW
 rw[Zp]
 conv_lhs=>
  rw[← vk]
 rw[Oa kq p IE]
 apply Y1
 intro u hu
 have akt:u<kq:=ZI.mp hu
 have acZ (j:ℕ):
   (u+kq*j) % aV=u % aV:=
  G7
   aV kq u j aR
 have qA (j:ℕ):
   ZD (u+kq*j) (kq*p)↔
       ZD u (kq*p):=by
  simpa[XN] using
   (KE
     p kq u j aks)
 by_cases n9:u % aV=residue∧
  ZD u (kq*p)
 · have EU (j : ℕ) (hj:j∈ZC p):
       (if (u + kq*j) % aV=residue∧
          ZD (u+kq*j) (kq*p) then
         c5 (u +kq*j)*
          GoldbachChain.e
           (((b7:ℝ)*(u+kq*j))/
             (kq*p)) else 0)=
         (c5 u*
           GoldbachChain.e
            (((b7:ℝ)*u)/(kq*p)))*
           GoldbachChain.e (((b7:ℝ)*j)/p):=by
    have ah8:=ZI.mp hj
    rw[if_pos (by simpa[acZ j,qA j] using n9)]
    rw [PY u akt j ah8,
       Nv
        kq p u j b7 IE hp.pos]
    ring
   calc
    _ = ∑ j ∈ ZC p,
        (c5 u*
          GoldbachChain.e
           (((b7:ℝ)*u)/(kq*p)))*
          GoldbachChain.e (((b7:ℝ)*j)/p):=by
        apply ZG rfl
        intro j hj
        simpa[Xt,WI] using EU j hj
    _ = (c5 u*
        GoldbachChain.e
         (((b7:ℝ)*u)/(kq*p)))*
        ∑ j∈ZC p,
         GoldbachChain.e (((b7:ℝ)*j)/p):=by
        rw[Zk]
    _=0:=by rw[Km,mul_zero]
 · apply Y1
   intro j hj
   rw[if_neg]
   simpa[acZ j,qA j] using n9
lemma wD
  (S:Finset ℕ)
  (aD p aP target:ℕ)
  (dD lift:ℤ) (c5:ℕ→ℂ)
  (aR:∀ s∈S,s.Prime)
  (bR:0<aD)
  (oz:p∈S)
  (qy:p^2∣aD)
  (fG:ZD aP aD)
  (PY :
    ∀ u<aF S aD /p,
    ∀ j < p,
     c5
       (u+(aF S aD /p)*j)=
      c5 u):
  (∑ t ∈ (ZC
     (aF S aD)).filter
       (fun t=>t % (∏ s∈S,s)=target∧
         ZD t (aF S aD)),
    c5 t *
     GoldbachChain.e
      (((((aP : ℤ)*
          ((aF S aD /
            aD:ℕ):ℤ) -
         dD *
          ((aF S aD /
            (∏ s∈S,s):ℕ):ℤ)+
         lift *
          (aF S aD:ℤ):
           ℤ):ℝ)*t)/
        (aF S aD)))=0:=by
 let W:=∏ s∈S,s
 let L:=aF S aD
 have hp:p.Prime:=aR p oz
 have hL:0<L:=lH
  S aD bR aR
 have afa:Squarefree W:=
  Sieve.qH S aR
 have QN:p∣W:=
  Z6 (fun s:ℕ=>s) oz
 have s7:aD ∣L:=
  (d6 S aD).1
 have aa1:W∣L:=
  (d6 S aD).2
 have aal:p^2∣L:=dvd_trans qy s7
 have hpL:p∣L:=
  dvd_trans (by simp:p∣p^2) aal
 have alF:p∣L/W:=
  po
   W aD p hp afa QN qy
 have jV:W*p∣L:=
  (Yw aa1).mp alF
 have aku:W∣L/p:=by
  apply (Yw hpL).mpr
  simpa[XN] using jV
 have hnot:¬ (p:ℤ)∣
   (aP:ℤ)*((L/ aD:ℕ):ℤ) -
    dD *((L/W:ℕ):ℤ)+lift *(L:ℤ):=
  Ea
   W aD p aP dD lift hp afa
    bR QN qy fG
 exact qo
  W L p target
   ((aP:ℤ)*((L/ aD:ℕ):ℤ) -
     dD *((L/W:ℕ):ℤ)+lift *(L:ℤ))
   c5 hp hL aal aku hnot PY
lemma Cc
  (S:Finset ℕ)
  (aD p aP target:ℕ)
  (dD lift:ℤ)
  (aR:∀ s∈S,s.Prime)
  (bR:0<aD)
  (oz:p∈S)
  (qy:p^2∣aD)
  (fG:ZD aP aD):
  (∑ t ∈ (ZC
     (aF S aD)).filter
       (fun t=>t % (∏ s∈S,s)=target∧
         ZD t (aF S aD)),
    GoldbachChain.e
     (((((aP : ℤ)*
         ((aF S aD /
           aD:ℕ):ℤ) -
        dD *
         ((aF S aD /
           (∏ s∈S,s):ℕ):ℤ)+
        lift *
         (aF S aD:ℤ):
          ℤ):ℝ)*t)/
       (aF S aD)))=0:=by
 simpa using
  (wD
    S aD p aP target dD lift (fun _=> (1:ℂ))
    aR bR oz qy fG
    (by intros; rfl))
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma I9
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target aD residue:ℕ)
  (τ ell α:ℝ)
  (Nw:residue % (∏ p∈S,p)≠target):
  aO
   ((e7 S b n J target τ ell).filter
     (fun t=>t % aF S aD =
       residue))
   (fun k=> ((ZA k:ℝ):ℂ))
   1 α=0:=by
 classical
 have S7 :
   ((e7 S b n J target τ ell).filter
     (fun t=>t % aF S aD =
       residue))= ∅ :=by
  apply Yn.mp
  rintro ⟨t,ht⟩
  obtain ⟨_,_,_,eO,jI⟩:=
   (Jt
     S b n J target aD residue t τ ell).mp ht
  have k7:=YI t
   (d6 S aD).2
  exact Nw (by simpa[jI,eO] using k7)
 simp[S7,aO]
lemma KG
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n a aD residue:ℕ) (α:ℝ)
  (Nw:e6 S b (2*(a*residue))≠0):
  aO
   ((f6 S b n a).filter
     (fun t=>t % aF S aD =
       residue))
   (fun k=> ((ZA k:ℝ):ℂ))
   (a:ℤ) α=0:=by
 classical
 have S7 :
   ((f6 S b n a).filter
     (fun t=>t % aF S aD =
       residue))= ∅ :=by
  apply Yn.mp
  rintro ⟨t,ht⟩
  obtain ⟨_,_,_,_,ahf,jI⟩:=
   (JX
     S b n a aD residue t).mp ht
  have ahg:= oB
   S b aD (2*a) t
  have afb:
    e6 S b (2*(a*t))=
     e6 S b (2*(a*residue)):=by
   simpa[VJ,jI] using ahg
  exact Nw (afb▸ahf)
 simp[S7,aO]
lemma Jw
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n d aD residue:ℕ) (α:ℝ)
  (Nw:e6 S b (2*(2*d*residue))≠0):
  aO
   ((e9 S b n d).filter
     (fun t=>t % aF S aD =
       residue))
   (fun k=> ((ZA k:ℝ):ℂ))
   (-2*(d:ℤ)) α=0:=by
 classical
 have S7 :
   ((e9 S b n d).filter
     (fun t=>t % aF S aD =
       residue))= ∅ :=by
  apply Yn.mp
  rintro ⟨t,ht⟩
  obtain ⟨_,_,_,_,ahf,jI⟩:=
   (I7
     S b n d aD residue t).mp ht
  have ahg:= oB
   S b aD (2*(2*d)) t
  have afb:
    e6 S b (2*(2*d*t))=
     e6 S b (2*(2*d*residue)):=by
   simpa[VJ,jI] using ahg
  exact Nw (afb▸ahf)
 simp[S7,aO]
lemma nC
  (S iG:Finset ℕ) (aD residue n:ℕ)
  (b7:ℤ) (α:ℝ)
  (bR:0<aD)
  (aR:∀ p∈S,p.Prime)
  (wJ:iG⊆ZS 0 n)
  (aaD:∀ p∈iG,p.Prime)
  (f8:∀ p∈iG,p∉S)
  (acs:¬ ZD residue
   (aF S aD)):
  ‖aO
   (iG.filter fun t=>
     t % aF S aD =residue)
   (fun k=> ((ZA k:ℝ):ℂ))
   b7 α‖ ≤
     (aD.primeFactors.card:ℝ)*ZE n:=by
 classical
 let L:=aF S aD
 let cell:=iG.filter fun t=>t % L=residue
 have aaO:
   cell⊆iG.filter fun p=> ¬ ZD p L:=by
  intro p hp
  obtain ⟨aa2,ah9⟩:=ZB.mp hp
  apply ZB.mpr
  refine ⟨aa2,?_⟩
  intro qA
  have pD:=(Zn p L).mpr qA
  exact acs (by simpa[L,ah9] using pD)
 have u9:cell.card≤aD.primeFactors.card:=
  (Finset.card_le_card aaO).trans
    (Fn
      S iG aD bR aR aaD f8)
 have JN:0≤ZE (n:ℝ):=Zz n
 change ‖aO cell
  (fun k=> ((ZA k:ℝ):ℂ))
  b7 α‖ ≤_
 unfold aO
 calc
  ‖∑ k ∈ cell,
    ((ZA k:ℝ):ℂ)*
      GoldbachChain.e ((b7:ℝ)*k*α)‖ ≤
    ∑ k ∈cell,
      ‖((ZA k:ℝ):ℂ)*
       GoldbachChain.e ((b7:ℝ)*k*α)‖ :=
   norm_sum_le _ _
  _ ≤ ∑ _k∈cell,ZE (n:ℝ):=by
   apply ZP
   intro k hk
   have RW:=Z9.mp
    (wJ (Yr k hk))
   rw [YN,GoldbachChain.Nl,mul_one,
    Yk,Yq,
    abs_of_nonneg XH]
   exact XI.trans
    (YP (by exact_mod_cast RW.1)
      (by exact_mod_cast RW.2))
  _ =(cell.card:ℝ)*ZE (n:ℝ):=by
   rw[YQ,XB]
  _ ≤_:=by
   apply mul_le_mul_of_nonneg_right _ JN
   exact_mod_cast u9
lemma J5
  (aD:ℕ) (bR:0<aD):
  aD.primeFactors.card≤aD:=by
 have aaO:aD.primeFactors⊆ZM 1 aD:=by
  intro p hp
  obtain ⟨iE,IZ,_⟩:=X5.mp hp
  exact ZK.mpr
   ⟨iE.pos,YS bR IZ⟩
 simpa using YV aaO
lemma Fz
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target:ℕ) (τ ell:ℝ)
  (jO:c7 τ ell n≤n):
  (e7 S b n J target τ ell⊆
    ZS 0 n)∧
    (∀ p∈e7 S b n J target τ ell,
      p.Prime)∧
    (∀ p∈e7 S b n J target τ ell,
      p∉S):=by
 classical
 refine ⟨?_,?_,?_⟩
 · intro p hp
   obtain ⟨lN,iE,_,_⟩:=ZB.mp hp
   exact Z9.mpr
    ⟨iE.pos,(Vh (Zv.mp lN).2).trans
     jO⟩
 · intro p hp
   exact (ZB.mp hp).2.1
 · intro p hp
   obtain ⟨_,iE,yP,_⟩:=ZB.mp hp
   exact OH iE yP
lemma FH
  (S:Finset ℕ) (b:ℕ→ℕ) (n a d:ℕ):
  (f6 S b n a⊆ZS 0 n)∧
    (∀ p∈f6 S b n a,p.Prime)∧
    (∀ p∈f6 S b n a,p∉S)∧
    (e9 S b n d⊆ZS 0 n)∧
    (∀ p∈e9 S b n d,p.Prime)∧
    (∀ p∈e9 S b n d,p∉S):=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · intro p hp
   have lN:=(ZB.mp hp).1
   have hb:=ZK.mp lN
   exact Z9.mpr ⟨by omega,hb.2⟩
 · intro p hp
   exact (ZB.mp hp).2.1
 · intro p hp
   exact (ZB.mp hp).2.2.1
 · intro p hp
   have lN:=(ZB.mp hp).1
   have hb:=ZK.mp lN
   exact Z9.mpr ⟨by omega,hb.2⟩
 · intro p hp
   exact (ZB.mp hp).2.1
 · intro p hp
   exact (ZB.mp hp).2.2.1
lemma Mw
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target a d aD:ℕ)
  (τ ell α:ℝ) (bF:ℕ×ℕ×ℕ)
  (bR:0<aD)
  (aR:∀ p∈S,p.Prime)
  (jO:c7 τ ell n≤n)
  (k5:bF∈jt
   S b target a d aD):
  ‖gG
   S b n J target a d aD
    bF.1 bF.2.1 bF.2.2 τ ell α‖ ≤
   (aD.primeFactors.card:ℝ)*ZE n*
    ((n:ℝ)*ZE n)^2:=by
 classical
 let L:=aF S aD
 let jc:=aO
  ((e7 S b n J target τ ell).filter
    (fun t=>t % L=bF.1))
  (fun k=> ((ZA k:ℝ):ℂ)) 1 α
 let left:=aO
  ((f6 S b n a).filter
    (fun t=>t % L=bF.2.1))
  (fun k=> ((ZA k:ℝ):ℂ))
    (a:ℤ) α
 let right:=aO
  ((e9 S b n d).filter
    (fun t=>t % L=bF.2.2))
  (fun k=> ((ZA k:ℝ):ℂ))
    (-2*(d:ℤ)) α
 change ‖jc*left *right‖ ≤_
 by_cases iO:jc*left *right=0
 · rw[iO,norm_zero]
   positivity
 have ah_:=(mul_ne_zero_iff.mp iO)
 have ko:=(mul_ne_zero_iff.mp ah_.1)
 have ajb:jc≠0:=ko.1
 have akv:left≠0:=ko.2
 have ajc:right≠0:=ah_.2
 have k7:bF.1 % (∏ p∈S,p)=target:=by
  by_contra LO
  exact ajb
    (I9
      S b n J target aD bF.1 τ ell α LO)
 have aia:e6 S b (2*(a*bF.2.1))=0:=by
  by_contra LO
  exact akv
    (KG
      S b n a aD bF.2.1 α LO)
 have ahh:
    e6 S b (2*(2*d*bF.2.2))=0:=by
  by_contra LO
  exact ajc
    (Jw
      S b n d aD bF.2.2 α LO)
 have acr :
    bF ∈ (iw S aD).filter
     (fun t=>
       ¬ kd S b target a d aD t):=by
   simpa[jt] using k5
 have hnot:=(ZB.mp acr).2
 have acs:
    ¬ (ZD bF.1 L∧
     ZD bF.2.1 L∧ZD bF.2.2 L):=by
  intro afc
  apply hnot
  exact ⟨k7,afc.1,afc.2.1,afc.2.2,
    aia,ahh⟩
 obtain ⟨abB,afX,aep⟩:=
   Fz
    S b n J target τ ell jO
 obtain ⟨ab6,ahi,afd,
   abC, afY,aer⟩:=
    FH
     S b n a d
 have ab7: ‖jc‖ ≤(n:ℝ)*ZE n:=
   jX
    ((e7 S b n J target τ ell).filter
      (fun t=>t % L=bF.1)) n
      (fun t ht=>abB (Yr t ht)) 1 α
 have ac0 : ‖left‖ ≤(n:ℝ)*ZE n:=
   jX
    ((f6 S b n a).filter
      (fun t=>t % L=bF.2.1)) n
      (fun t ht=>ab6 (Yr t ht))
        (a:ℤ) α
 have ab8 : ‖right‖ ≤(n:ℝ)*ZE n:=
   jX
    ((e9 S b n d).filter
      (fun t=>t % L=bF.2.2)) n
      (fun t ht=>abC (Yr t ht))
        (-2*(d:ℤ)) α
 rcases not_and_or.mp acs with oG | o3
 · have KI :
     ‖jc‖ ≤(aD.primeFactors.card:ℝ)*ZE n:=
    nC
     S (e7 S b n J target τ ell)
      aD bF.1 n 1 α bR aR
      abB afX aep oG
   rw[YN,YN]
   calc
    ‖jc‖ * ‖left‖ * ‖right‖ ≤
      ((aD.primeFactors.card:ℝ)*ZE n)*
        ((n:ℝ)*ZE n)*((n:ℝ)*ZE n):=by
     gcongr
    _=_:=by ring
 · rcases not_and_or.mp o3 with mO | lQ
   · have KI :
       ‖left‖ ≤(aD.primeFactors.card:ℝ)*ZE n:=
      nC
       S (f6 S b n a)
        aD bF.2.1 n (a:ℤ) α bR aR
        ab6 ahi afd mO
     rw[YN,YN]
     calc
      ‖jc‖ * ‖left‖ * ‖right‖ ≤
        ((n:ℝ)*ZE n)*
          ((aD.primeFactors.card:ℝ)*ZE n)*
          ((n:ℝ)*ZE n):=by
       gcongr
      _=_:=by ring
   · have KI :
       ‖right‖ ≤(aD.primeFactors.card:ℝ)*ZE n:=
      nC
       S (e9 S b n d)
        aD bF.2.2 n (-2*(d:ℤ)) α
        bR aR abC afY
        aer lQ
     rw[YN,YN]
     calc
      ‖jc‖ * ‖left‖ * ‖right‖ ≤
        ((n:ℝ)*ZE n)*
          ((n:ℝ)*ZE n)*
          ((aD.primeFactors.card:ℝ)*ZE n):=by
       gcongr
      _=_:=by ring
lemma M9
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target a d aD:ℕ) (τ ell α:ℝ)
  (bR:0<aD)
  (aR:∀ p∈S,p.Prime)
  (jO:c7 τ ell n≤n):
  ‖∑ bF ∈jt
    S b target a d aD,
   gG
    S b n J target a d aD
     bF.1 bF.2.1 bF.2.2 τ ell α‖ ≤
   ((aF S aD)^3:ℕ)*
     ((aD.primeFactors.card:ℝ)*ZE n*
       ((n:ℝ)*ZE n)^2):=by
 classical
 let O9:=jt
  S b target a d aD
 let E:ℝ:=(aD.primeFactors.card:ℝ)*ZE n*
  ((n:ℝ)*ZE n)^2
 have hE:0≤E:=by
  dsimp[E]
  positivity
 have u9 :O9.card≤
   (aF S aD)^3:=by
  have PX :O9.card≤
    (iw S aD).card:=by
   change
    ((iw S aD).filter
      (fun t=> ¬ kd
        S b target a d aD t)).card≤_
   exact Uj _ _
  simpa[Eb] using PX
 change
  ‖∑ bF∈O9,gG
   S b n J target a d aD
   bF.1 bF.2.1 bF.2.2 τ ell α‖ ≤_
 calc
  ‖∑ bF ∈O9,gG
   S b n J target a d aD
   bF.1 bF.2.1 bF.2.2 τ ell α‖ ≤
    ∑ bF∈O9, ‖gG
     S b n J target a d aD
     bF.1 bF.2.1 bF.2.2 τ ell α‖ :=norm_sum_le _ _
  _ ≤ ∑ akw∈O9,E:=by
   apply ZP
   intro bF k5
   exact Mw
    S b n J target a d aD τ ell α bF
    bR aR jO k5
  _ =(O9.card:ℝ)*E:=by
   rw[YQ,XB]
  _ ≤_:=by
   apply mul_le_mul_of_nonneg_right _ hE
   exact_mod_cast u9
lemma Jx
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target a d aD bD:ℕ) (τ ell α:ℝ)
  (bR:0<aD)
  (dM:aD ≤bD)
  (aR:∀ p∈S,p.Prime)
  (jO:c7 τ ell n≤n):
  ‖∑ bF ∈jt
    S b target a d aD,
   gG
    S b n J target a d aD
     bF.1 bF.2.1 bF.2.2 τ ell α‖ ≤
   (((∏ p∈S,p)*bD)^3:ℕ)*
     ((bD:ℝ)*ZE n*
       ((n:ℝ)*ZE n)^2):=by
 have Jk:=M9
  S b n J target a d aD τ ell α
   bR aR jO
 have f7:=xh
  S aD bD bR dM aR
 have iE:=(J5
  aD bR).trans dM
 calc
  _ ≤ ((aF S aD)^3:ℕ)*
   ((aD.primeFactors.card:ℝ)*ZE n*
     ((n:ℝ)*ZE n)^2):=Jk
  _ ≤_:=by
   gcongr
lemma CQ
  (t5:ℕ):
  Tendsto
   (fun n:ℕ=>
    (aE n:ℝ)^t5*
     (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2))
   atTop (nhds 0):=by
 have n9:=
  oC
   t5
 apply Zq
  (Zl fun n=>by positivity) _ n9
 filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
 have ajd:1≤YZ n:=Nat.sqrt_pos.mpr (by omega)
 have aoP:(1:ℝ)≤(YZ n:ℝ):=by exact_mod_cast ajd
 have aox:(1:ℝ)≤(Yo 2 n:ℝ)+1:=by
  nlinarith[Yc (α:=ℝ) (Yo 2 n)]
 have JN:0≤ZE (n:ℝ):=Zz n
 have an4:
   (n :ℝ)*ZE (n:ℝ)^3≤
    dW n:=by
  unfold dW
  calc
   (n : ℝ)*ZE (n:ℝ)^3≤
     3*(n:ℝ)*1*1*ZE (n:ℝ)^3:=by
    nlinarith[mul_nonneg (Yc n)
     (pow_nonneg JN 3)]
   _ ≤ 3*(n:ℝ)*(YZ n:ℝ)*
     ((Yo 2 n:ℝ)+1)*ZE (n:ℝ)^3:=by
    gcongr
 exact mul_le_mul_of_nonneg_left
  (div_le_div_of_nonneg_right an4 (Yb (n:ℝ)))
    (by positivity)
lemma vO
  (S:Finset ℕ) (κ:ℝ) (tj:0<κ):
  Tendsto
   (fun n :ℕ=>
    ((cV (∏ p∈S,p)
      (aY (∏ p∈S,p)
         (aE n))).card:ℝ)*
      ((2/κ)*(((∏ p∈S,p):ℕ):ℝ)^3*
         (aE n:ℝ)^5*
         (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2)))
   atTop (nhds 0):=by
 let W:ℕ:=∏ p∈S,p
 have n9:=
  (CQ 7).const_mul
    (8*(W:ℝ)*((2/κ)*(W:ℝ)^3))
 apply Zq
  (Zl fun n=>by positivity) _
    (by simpa using n9)
 filter_upwards
  [g9.eventually
   (eventually_ge_atTop (1:ℕ))] with n hn
 let P:ℕ:=aE n
 have u9:=q6 W P hn
 have Rd:
   ((cV W
     (aY W P)).card:ℝ)≤
     8*(W:ℝ)*(P:ℝ)^2:=by
  exact_mod_cast u9
 calc
  ((cV W
    (aY W P)).card:ℝ)*
      ((2/κ)*(W:ℝ)^3*(P:ℝ)^5*
        (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2))≤
    (8 * (W:ℝ)*(P:ℝ)^2)*
      ((2/κ)*(W:ℝ)^3*(P:ℝ)^5*
        (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2)):=by
      gcongr
  _ = (8 *(W:ℝ)*((2/κ)*(W:ℝ)^3))*
    ((P:ℝ)^7*
      (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2)):=by ring
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def f9
  (S:Finset ℕ) (bT:fO):ℤ:=
 bT.2.1*
  ((aF S bT.1/bT.1:ℕ):ℤ) -
 bT.2.2*
  ((aF S bT.1/
    (∏ p∈S,p):ℕ):ℤ)
def cQ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d:ℕ) (τ ell:ℝ)
  (bT:fO) (α:ℝ):ℂ:=
 ∑ bF ∈ cE
   S b target a d bT.1,
  j5
   S n a d bT.1 bF.1 bF.2.1 bF.2.2 τ ell
   (f9 S bT)
   (α - bY (∏ p∈S,p)
     bT.1 bT.2.1 bT.2.2)
def eJ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target a d:ℕ) (τ ell:ℝ)
  (bT:fO) (α:ℝ):ℂ:=
 ∑ bF ∈ jt
   S b target a d bT.1,
  gG
   S b n J target a d bT.1
    bF.1 bF.2.1 bF.2.2 τ ell α
def jf
  (S:Finset ℕ) (b:ℕ→ℕ) (c C:ℝ)
  (n target a d:ℕ) (τ ell:ℝ)
  (bT:fO) (α:ℝ):ℝ:=
 ∑ bF ∈ cE
   S b target a d bT.1,
  (iW
    c C n (aF S bT.1)
    bF.1 bF.2.1 bF.2.2 a d
    (dO τ n)
    (c7 τ ell n)
    1 (n/(2*a)+1)
    1 (n/(4*d)+1)
    (f9 S bT)
    (α - bY (∏ p∈S,p)
      bT.1 bT.2.1 bT.2.2)+
    f4 n)
lemma u6
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d:ℕ) (τ ell:ℝ)
  (bT:fO):
  Continuous (cQ
   S b n target a d τ ell bT):=by
 unfold cQ
  j5 e5
  aO GoldbachChain.e
 fun_prop
lemma oq
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target a d:ℕ) (τ ell:ℝ)
  (bT:fO):
  Continuous (eJ
   S b n J target a d τ ell bT):=by
 unfold eJ
  gG aO GoldbachChain.e
 fun_prop
lemma vP
  (S:Finset ℕ) (b:ℕ→ℕ) (c C:ℝ)
  (n target a d:ℕ) (τ ell:ℝ)
  (bT:fO):
  Continuous (jf
   S b c C n target a d τ ell bT):=by
 unfold jf
  iW e4
  e5 aO GoldbachChain.e
 fun_prop
lemma Gd (hOMAStop1:_root_.vX)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR:∀ p∈S,p.Prime):
  ∃ c C : ℝ, 0 <c∧0<C∧
   ∀ᶠ n : ℕ in atTop,
    ∀ (J target a d:ℕ) (τ ell:ℝ)
     (bT:fO),
     0<bT.1→ bT.1≤aE n→
     0<a→0<d→
     target∈fo S b J→
     dO τ n≤ c7 τ ell n→
     c7 τ ell n≤n→
     n/(2*a)+1≤n→
     n/(4*d)+1≤n→
     ∀ α : ℝ,
      ‖dQ S b n J target a d τ ell α -
            (cQ
              S b n target a d τ ell bT α+
             eJ
              S b n J target a d τ ell bT α)‖ ≤
            jf
              S b c C n target a d τ ell bT α:=by
 obtain ⟨c,C,hc,hC,yI⟩:=
  (I8 (hOMAStop1:=hOMAStop1)) S b aR
 refine ⟨c,C,hc,hC,?_⟩
 filter_upwards [yI] with n hn
 intro J target a d τ ell bT iJ dM ha hd eO
  jZ jO iQ jP α
 have mD:=hn J target a d bT.1 τ ell iJ dM
  ha hd eO jZ jO iQ jP bT.2.1 bT.2.2 0
   (α - bY (∏ p∈S,p)
       bT.1 bT.2.1 bT.2.2)
 dsimp only at mD
 simp only[X0,zero_mul,add_zero]at mD
 have lW :
   (bT.2.1:ℝ)/bT.1 -
       (bT.2.2:ℝ)/(((∏ p∈S,p):ℕ):ℝ)+
       (α - bY (∏ p∈S,p)
         bT.1 bT.2.1 bT.2.2)=α:=by
  unfold bY
  ring
 rw[lW]at mD
 simpa[cQ,
  eJ,
  jf,
  f9] using mD
lemma wR
  (S:Finset ℕ) (κ:ℝ) (tj:0<κ):
  Tendsto
   (fun n : ℕ=>
    ((((∏ p∈S,p).divisors).card:ℝ)^2)*
      ((cV (∏ p∈S,p)
         (aY (∏ p∈S,p)
           (aE n))).card:ℝ)*
      (((∏ p∈S,p)*aE n:ℕ):ℝ)^3*
      ((2/κ)*(aE n:ℝ))*
      (dW n/(n:ℝ)^2))
   atTop (nhds 0):=by
 let W:ℕ:=∏ p∈S,p
 have n9:=
  (oC
    6).const_mul
     (((W.divisors.card:ℝ)^2)*(8*(W:ℝ)^4)*(2/κ))
 apply Zq
  (Zl fun n=>by
    unfold dW
    positivity)
  _ (by simpa using n9)
 filter_upwards
  [g9.eventually
   (eventually_ge_atTop (1:ℕ))] with n hn
 let P:ℕ:=aE n
 have u9:=q6 W P hn
 have Rd:
   ((cV W
     (aY W P)).card:ℝ)≤
     8*(W:ℝ)*(P:ℝ)^2:=by
  exact_mod_cast u9
 have iE:0≤dW n/(n:ℝ)^2:=by
  unfold dW
  positivity
 calc
  ((W.divisors.card:ℝ)^2)*
     ((cV W
       (aY W P)).card:ℝ)*
     ((W*P:ℕ):ℝ)^3*((2/κ)*(P:ℝ))*
     (dW n/(n:ℝ)^2)≤
    ((W.divisors.card:ℝ)^2)*
      (8*(W:ℝ)*(P:ℝ)^2)*
      ((W*P:ℕ):ℝ)^3*((2/κ)*(P:ℝ))*
      (dW n/(n:ℝ)^2):=by
        gcongr
  _=(((W.divisors.card:ℝ)^2)*
    (8*(W:ℝ)^4)*(2/κ))*
    ((P:ℝ)^6*
      (dW n/(n:ℝ)^2)):=by
    push_cast
    ring
lemma wS
  (S:Finset ℕ) (κ:ℝ) (tj:0<κ):
  Tendsto
   (fun n : ℕ=>
    ((((∏ p∈S,p).divisors).card:ℝ)^2)*
      (((cV (∏ p∈S,p)
         (aY (∏ p∈S,p)
           (aE n))).card:ℝ)*
         ((2/κ)*(((∏ p∈S,p):ℕ):ℝ)^3*
           (aE n:ℝ)^5*
           (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2))))
   atTop (nhds 0):=by
 simpa using
  (vO
    S κ tj).const_mul ((((∏ p∈S,p).divisors).card:ℝ)^2)
lemma wI
  (S:Finset ℕ) (c:ℝ) (hc:0<c)
  (Gv:ℕ):
  Tendsto
   (fun n : ℕ=>
    ((((∏ p∈S,p).divisors).card:ℝ)^2)*
      (((cV (∏ p∈S,p)
         (aY (∏ p∈S,p)
           (aE n))).card:ℝ)*
         (((∏ p∈S,p)*aE n:ℕ):ℝ)^3*
         (aE n:ℝ)^Gv*
         ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))))
   atTop (nhds 0):=by
 simpa using
  (xT
    (∏ p∈S,p) c hc Gv).const_mul
      ((((∏ p∈S,p).divisors).card:ℝ)^2)
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def gN
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J residue P Q:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ s ∈ S,s).divisors,
  ∑ d ∈ (∏ s ∈S,s).divisors,
   ∑ c ∈ cV (∏ s∈S,s)
     (aY (∏ s∈S,s) P),
    (∫ α in ZR (0:ℝ) 1∩
       cD (∏ s∈S,s) Q
        (aY (∏ s∈S,s) P) c,
      dQ
       S b n J residue a d τ ell α).re
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma oR
  (S:Finset ℕ) (b:ℕ→ℕ)
  (J:ℕ) (τ ell:ℝ)
  (aR:∀ s∈S,s.Prime)
  (k_:0<τ):
  ∀ᶠ n : ℕ in atTop,
   ∀ residue:ℕ,
    o4
     S b n J residue τ ell=
    gN S b n J residue
     (aE n)
     (bZ
       (fun m=>ZU (τ*(m:ℝ))) n)
     τ ell:=by
 have hW:0< ∏ s∈S,s:=
  ZL fun s hs=> (aR s hs).pos
 have Bn:=lA τ k_
 filter_upwards
  [r5
   (fun m=>ZU (τ*(m:ℝ)))
   (τ/2) (by positivity) Bn (∏ s∈S,s),
   (tendsto_atTop.1 g9 1)]
   with n k8 dM
 intro residue
 unfold o4
  gN wZ
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 rw [DE
  (∏ s∈S,s) (aE n)
  (bZ
    (fun m=>ZU (τ*(m:ℝ))) n)
  hW dM k8
  (dQ S b n J residue a d τ ell)
  (vw S b n J residue a d τ ell)]
 simp
def J6 : Prop :=
 ∃ c : ℝ, 0 < c ∧
  ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
   (∀ s∈S,s.Prime∧3<s∧J<s∧b s % s≠0)→
   0 < τ → 0 < ell→τ+ell<1/10→
     ∀ᶠ n : ℕ in atTop,
      ∀ residue∈fo S b J,
           c * d7 S b residue *
             ell*(n:ℝ)^2≤
            gN S b n J residue
             (aE n)
             (bZ
               (fun m=>ZU (τ*(m:ℝ))) n)
             τ ell
lemma Cd:
  m4 ↔
   J6:=by
 constructor
 · rintro ⟨c,hc,sw⟩
   refine ⟨c,hc,?_⟩
   intro S b J τ ell aR k_ j3 jG
   filter_upwards
    [sw S b J τ ell aR k_ j3 jG,
     oR
         S b J τ ell (fun s hs=> (aR s hs).1) k_]
     with n gT abD
   intro residue jI
   rw[← abD residue]
   exact gT residue jI
 · rintro ⟨c,hc,sw⟩
   refine ⟨c,hc,?_⟩
   intro S b J τ ell aR k_ j3 jG
   filter_upwards
    [sw S b J τ ell aR k_ j3 jG,
     oR
         S b J τ ell (fun s hs=> (aR s hs).1) k_]
     with n gT abD
   intro residue jI
   rw[abD residue]
   exact gT residue jI
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma ow
  (S:Finset ℕ) (target:ℕ) (b:ℕ→ℕ)
  (a d:ℕ):
  0 ≤b9
   S target b a d:=by
 unfold b9
 split
 · apply mul_nonneg
   · apply mul_nonneg
     · apply W3
       intro p hp
       have iE:p.Prime:=(X5.mp hp).1
       have qC:(1:ℝ)<p:=by
        exact_mod_cast iE.one_lt
       unfold kO
       split<;>positivity
     · apply W3
       intro p hp
       have iE:p.Prime:=(X5.mp hp).1
       have qC:(1:ℝ)<p:=by
        exact_mod_cast iE.one_lt
       unfold kF
       split<;>positivity
   · apply W3
     intro p hp
     unfold j_
     positivity
 · exact le_rfl
def fF
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ p ∈S,p).divisors,
  ∑ d ∈ (∏ p∈S,p).divisors,
   b9 S target b a d*
    (a : ℝ)*d*
     ((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2*d)).card:ℝ)
def m5
  (S:Finset ℕ) (n:ℕ):ℝ:=
 ∑ aD ∈ZM 1 (aE n),
  aW
   (2*(∏ p∈S,p)) aD
def jB
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target:ℕ) (τ ell:ℝ):ℝ:=
 2 * m5 S n*
  (fF
    S b n target τ ell/
    (((∏ p∈S,p).totient:ℕ):ℝ))
lemma KJ
  (a d:ℕ) (τ ell:ℝ)
  (ha:0<a) (hd:0<d)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  ∀ᶠ n : ℕ in atTop,
   ell * (n:ℝ)^2/160≤
    (a : ℝ)*d*
     ((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2*d)).card:ℝ):=by
 filter_upwards
  [Bp
   a d τ ell ha hd k_ j3 jG] with n hn
 have alG:(0:ℝ)<a:=by exact_mod_cast ha
 have alH:(0:ℝ)<d:=by exact_mod_cast hd
 calc
  ell * (n:ℝ)^2/160=
    ((a:ℝ)*d)*
      (ell*(n:ℝ)^2/(160*(a:ℝ)*d)):=by
   field_simp
  _ ≤ ((a :ℝ)*d)*
    ((dN
      (cW a n)
      (cP d n)
      (c_ τ ell n)
      a (2*d)).card:ℝ):=
   mul_le_mul_of_nonneg_left hn (by positivity)
  _=_:=by ring
lemma KM
  (S:Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ)
  (aR:
    ∀ p∈S,p.Prime∧3<p∧J<p∧b p % p≠0)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  ∀ᶠ n : ℕ in atTop,
    ∀ target ∈fo S b J,
     d7 S b target *
       ell*(n:ℝ)^2/160≤
      fF
        S b n target τ ell/
       (((∏ p∈S,p).totient:ℕ):ℝ):=by
 classical
 let W:=∏ p∈S,p
 have hW:0<W:=
  ZL fun p hp=> (aR p hp).1.pos
 have gT (a:ℕ) (ha:a∈W.divisors):0<a:=
  Za (Zi.mp ha).1 hW
 have ahj :
   ∀ᶠ n : ℕ in atTop,
    ∀ a ∈ W.divisors,∀ d∈W.divisors,
     ell * (n:ℝ)^2/160≤
      (a : ℝ)*d*
       ((dN
         (cW a n)
         (cP d n)
         (c_ τ ell n)
         a (2*d)).card:ℝ):=by
  apply (XL W.divisors).mpr
  intro a ha
  apply (XL W.divisors).mpr
  intro d hd
  exact KJ
   a d τ ell (gT a ha) (gT d hd) k_ j3 jG
 filter_upwards [ahj] with n hn
 intro target eO
 have PY (a d:ℕ):
   0 ≤b9
       S target b a d:=
  ow
   S target b a d
 have RO :
   (ell * (n:ℝ)^2/160)*
       (∑ a ∈W.divisors,∑ d∈W.divisors,
         b9
          S target b a d)≤
       fF
         S b n target τ ell:=by
  calc
   _ = ∑ a ∈ W.divisors,∑ d∈W.divisors,
         (ell *(n:ℝ)^2/160)*
           b9
            S target b a d:=by
        simp_rw[Zk]
   _ ≤ ∑ a ∈ W.divisors,∑ d∈W.divisors,
         b9
           S target b a d*(a:ℝ)*d*
          ((dN
            (cW a n)
            (cP d n)
            (c_ τ ell n)
            a (2*d)).card:ℝ):=by
        apply ZP
        intro a ha
        apply ZP
        intro d hd
        have EU:=mul_le_mul_of_nonneg_left
         (hn a ha d hd) (PY a d)
        nlinarith
   _=_:=rfl
 have hb:∀ p∈S,¬ p∣b p:=by
  intro p hp o_
  exact (aR p hp).2.2.2
   (XO o_)
 have Ol:=
  w6
   S b J target
   (fun p hp=> ⟨(aR p hp).1,(aR p hp).2.1⟩)
   hb eO
 have afe :
   (∑ a ∈W.divisors,∑ d∈W.divisors,
       b9 S target b a d)/
        (W.totient:ℝ)=
       d7 S b target:=by
  simpa[W,Yp] using Ol
 change
  d7 S b target *
   ell *(n:ℝ)^2/160≤
       fF
        S b n target τ ell/(W.totient:ℝ)
 calc
  _=(ell *(n:ℝ)^2/160)*
        d7 S b target:=by ring
  _ = (ell * (n:ℝ)^2/160)*
        ((∑ a∈W.divisors,∑ d∈W.divisors,
          b9
           S target b a d)/(W.totient:ℝ)):=by
        rw[afe]
  _ = ((ell *(n:ℝ)^2/160)*
        (∑ a ∈W.divisors,∑ d∈W.divisors,
          b9
           S target b a d))/(W.totient:ℝ):=by ring
  _≤_:=div_le_div_of_nonneg_right RO (by positivity)
lemma G8
  (S:Finset ℕ):
  ∀ᶠ n:ℕ in atTop,
   (1/4:ℝ)≤ m5 S n:=by
 simpa[m5] using
  (vE
    (2*(∏ p∈S,p)) (dvd_mul_right 2 _))
lemma Gz
  (S:Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ)
  (aR:
    ∀ p∈S,p.Prime∧3<p∧J<p∧b p % p≠0)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  ∀ᶠ n : ℕ in atTop,
    ∀ target∈fo S b J,
     d7 S b target *
       ell*(n:ℝ)^2/320≤
      jB
       S b n target τ ell:=by
 filter_upwards
  [KM
   S b J τ ell aR k_ j3 jG,
   G8 S]
  with n aje aon
 intro target eO
 have Ol:0<d7 S b target:=
  wN S b target
   (fun p hp=> (aR p hp).2.1)
 have aaV:=aje target eO
 have RO :
   0 ≤ fF
        S b n target τ ell/
       (((∏ p∈S,p).totient:ℕ):ℝ):=by
  exact (by positivity:
   0 ≤d7 S b target *
    ell*(n:ℝ)^2/160).trans aaV
 unfold jB
 calc
  d7 S b target *
       ell*(n:ℝ)^2/320=
   (1 / 2:ℝ)*
       (d7 S b target *
         ell*(n:ℝ)^2/160):=by ring
  _ ≤ (1 / 2:ℝ)*
        (fF
          S b n target τ ell/
          (((∏ p∈S,p).totient:ℕ):ℝ)):=
   mul_le_mul_of_nonneg_left aaV (by norm_num)
  _ ≤ (2 * m5 S n)*
        (fF
          S b n target τ ell/
          (((∏ p∈S,p).totient:ℕ):ℝ)):=by
   apply mul_le_mul_of_nonneg_right _ RO
   linarith
  _=_:=by ring
def pZ : Prop :=
 ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
  (∀ p∈S,p.Prime∧3<p∧J<p∧b p % p≠0)→
  0 < τ → 0 < ell→τ+ell< (1:ℝ)/10→
    ∀ target ∈ fo S b J,
     Tendsto
      (fun n : ℕ=>
       |gN S b n J target
            (aE n)
            (bZ
              (fun m=>ZU (τ*(m:ℝ))) n)
            τ ell -
        jB
            S b n target τ ell| /(n:ℝ)^2)
      atTop (nhds 0)
lemma tA
  (aib:pZ):
  m4:=by
 apply Cd.mpr
 refine ⟨(1/640:ℝ),by norm_num,?_⟩
 intro S b J τ ell aR k_ j3 jG
 have Kp :
   ∀ᶠ n : ℕ in atTop,
       ∀ target ∈fo S b J,
        |gN S b n J target
          (aE n)
          (bZ
            (fun m=>ZU (τ*(m:ℝ))) n)
          τ ell -
         jB
          S b n target τ ell| /(n:ℝ)^2<
         d7 S b target *ell/640:=by
  apply (XL
   (fo S b J)).mpr
  intro target eO
  apply (tendsto_order.1
   (aib S b J τ ell aR k_ j3 jG
       target eO)).2
  have Ol:0<d7 S b target:=
   wN S b target
       (fun p hp=> (aR p hp).2.1)
  positivity
 filter_upwards
  [Gz
   S b J τ ell aR k_ j3 jG,
   Kp,eventually_gt_atTop (0:ℕ)]
  with n aaV akx hn
 intro target eO
 have Rg:(0:ℝ)<n:=by exact_mod_cast hn
 have al0:=aaV target eO
 have afg:=akx target eO
 have akS :
   |gN S b n J target
        (aE n)
        (bZ
          (fun m=>ZU (τ*(m:ℝ))) n)
        τ ell -
       jB
        S b n target τ ell| <
       (d7 S b target *ell/640)*
         (n:ℝ)^2:=
  (div_lt_iff₀ (UL Rg)).mp afg
 have ajJ:=neg_abs_le
  (gN S b n J target
    (aE n)
    (bZ
       (fun m=>ZU (τ*(m:ℝ))) n)
    τ ell -
    jB
       S b n target τ ell)
 nlinarith
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma qO
  (iG:Finset ℕ) (c5:ℕ→ℂ) (b7:ℤ):
  WK (aO iG c5 b7) 1:=by
 intro α
 simpa using Lq iG c5 b7 α 1
lemma qz
  (a d n:ℕ) (τ ell:ℝ):
  WK
   (b6 a d n τ ell) 1:=by
 intro α
 unfold b6
 rw [(qO _ _ _) α,
  (qO _ _ _) α,
  (qO _ _ _) α]
lemma Ny
  (d5:ℝ) (wL:d5<1):
  ZR (0:ℝ) 1∩ZO (0:ℝ) d5=
   ZR (0:ℝ) d5:=by
 ext x
 simp only[WS,Tf,Zm,
  Z8,sub_zero]
 constructor
 · rintro ⟨⟨hx,_⟩,o7⟩
   exact ⟨hx,(abs_of_pos hx).symm▸o7⟩
 · rintro ⟨hx,jO⟩
   refine ⟨⟨hx,le_of_lt (jO.trans_lt wL)⟩,?_⟩
   simpa[abs_of_pos hx] using jO
lemma NY
  (d5:ℝ) (wL:d5<1):
  ZR (0:ℝ) 1∩ZO (1:ℝ) d5=
   Zy (1 - d5) 1:=by
 ext x
 simp only[WS,Tf,Zm,
  Z8,Te]
 constructor
 · rintro ⟨⟨_,hx⟩,o7⟩
   rw[abs_of_nonpos (sub_nonpos.mpr hx)]at o7
   constructor<;>linarith
 · rintro ⟨jZ,jO⟩
   have gT:0<x:=by linarith
   refine ⟨⟨gT,jO⟩,?_⟩
   rw[abs_of_nonpos (sub_nonpos.mpr jO)]
   linarith
lemma Ed
  (f:ℝ→ℂ) (hf:Continuous f)
  (Rj:WK f 1)
  (d5:ℝ) (iO:0≤d5) (m_:d5<1):
  (∫ α in ZR (0:ℝ) 1∩
    ZO (0:ℝ) d5,f α)+
  (∫ α in ZR (0:ℝ) 1∩
    ZO (1:ℝ) d5,f α)=
    ∫ α in Zy (-d5) d5,f α:=by
 rw [Ny d5 m_,
  NY d5 m_,
  integral_Icc_eq_integral_Ioc,
  integral_Icc_eq_integral_Ioc]
 rw [← intervalIntegral.integral_of_le iO,
  ← intervalIntegral.integral_of_le (by linarith:1 - d5≤1),
  ← intervalIntegral.integral_of_le (by linarith: -d5≤d5)]
 have QC :
   (∫ α in (1 - d5)..1,f α)=
       ∫ α in (-d5)..0,f α:=by
  calc
   (∫ α in (1 - d5)..1,f α)=
        ∫ α in (-d5+1)..(0+1),f α:=by
         congr 1<;>ring
   _ = ∫ α in (-d5)..0,f (α+1):=
       (intervalIntegral.integral_comp_add_right f 1).symm
   _ = ∫ α in (-d5)..0,f α:=by
       apply intervalIntegral.integral_congr
       intro α _
       exact Rj α
 rw[QC,add_comm]
 exact intervalIntegral.integral_add_adjacent_intervals
  (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
lemma Bq
  (a d n:ℕ) (τ ell d5:ℝ)
  (iO:0≤d5) (m_:d5<1):
  (∫ α in ZR (0:ℝ) 1∩
    ZO (0:ℝ) d5,
    b6 a d n τ ell α)+
  (∫ α in ZR (0:ℝ) 1∩
    ZO (1:ℝ) d5,
    b6 a d n τ ell α)=
  ∫ α in Zy (-d5) d5,
    b6 a d n τ ell α:=by
 apply Ed _
  ?_ (qz a d n τ ell)
  d5 iO m_
 unfold b6
  aO GoldbachChain.e
 fun_prop
lemma uj
  (bD:ℕ) (dM:0<bD):
  (1,(0:ℤ))∈GoldbachChain.nJ bD:=by
 unfold GoldbachChain.nJ
 apply ZB.mpr
 refine ⟨ZH.mpr ⟨?_,?_⟩,?_⟩
 · exact ZK.mpr ⟨by omega,by omega⟩
 · apply ZK.mpr
   constructor<;>omega
 · norm_num
lemma nS
  (cw bD:ℕ)
  (aR:0<cw) (dM:0<bD):
  (1,(0:ℤ),(0:ℤ))∈
    aY cw bD:=by
 unfold aY
 apply Ze.mpr
 refine ⟨(((1,(0:ℤ)),(0:ℕ)),(0:ℤ)),?_,?_⟩
 · apply ZH.mpr
   refine ⟨ZH.mpr ⟨?_,?_⟩,?_⟩
   · exact uj bD dM
   · exact ZI.mpr aR
   · exact ZK.mpr ⟨by omega,by omega⟩
 · norm_num
lemma tK
  (cw bD:ℕ)
  (aR:0<cw) (dM:0<bD):
  (1,(1:ℤ),(0:ℤ))∈
    aY cw bD:=by
 unfold aY
 apply Ze.mpr
 refine ⟨(((1,(0:ℤ)),(0:ℕ)),(1:ℤ)),?_,?_⟩
 · apply ZH.mpr
   refine ⟨ZH.mpr ⟨?_,?_⟩,?_⟩
   · exact uj bD dM
   · exact ZI.mpr aR
   · exact ZK.mpr ⟨by omega,by omega⟩
 · norm_num
lemma s6
  (cw aZ:ℕ)
  (nJ:Finset fO) (center :ℝ)
  (gT:∀ bT∈nJ,0<bT.1)
  (qA :∃ aP dD:ℤ,
   (1,aP,dD)∈nJ∧
     bY cw 1 aP dD = center):
  cD cw aZ nJ center=
   ZO center (1/((aZ:ℝ)+1)):=by
 obtain ⟨aP,dD,nU,dK⟩:=qA
 apply Wd
 · intro α oE
   simp only[cD,Zr]at oE
   obtain ⟨bT,alI,o7⟩:= oE
   obtain ⟨iJ,qW⟩:=ZB.mp alI
   have bR:(1:ℝ)≤(bT.1:ℝ):=by
    exact_mod_cast gT bT iJ
   have k6:(0:ℝ)< (aZ:ℝ)+1:=by positivity
   have wL:
     1 /((bT.1:ℝ)*(aZ+1))≤
         1/((aZ:ℝ)+1):=by
    apply YO k6
    nlinarith
   unfold dL at o7
   rw[qW]at o7
   exact (Yz wL) o7
 · intro α oE
   simp only[cD,Zr]
   refine ⟨(1,aP,dD),
    ZB.mpr ⟨nU,dK⟩,?_⟩
   unfold dL
   rw[dK]
   simpa using oE
lemma oT
  (cw bD aZ:ℕ)
  (aR:0<cw) (dM:0<bD):
  cD cw aZ
   (aY cw bD) 0=
     ZO (0:ℝ) (1/((aZ:ℝ)+1)):=by
 apply s6
 · intro bT iJ
   exact (dG
    cw bD bT iJ).1
 · refine ⟨0,0,
    nS
     cw bD aR dM,?_⟩
   simp[bY]
lemma pH
  (cw bD aZ:ℕ)
  (aR:0<cw) (dM:0<bD):
  cD cw aZ
   (aY cw bD) 1=
     ZO (1:ℝ) (1/((aZ:ℝ)+1)):=by
 apply s6
 · intro bT iJ
   exact (dG
    cw bD bT iJ).1
 · refine ⟨1,0,
    tK
     cw bD aR dM,?_⟩
   simp[bY]
lemma o8
  (cw bD:ℕ)
  (aR:0<cw) (dM:0<bD):
  (0 :ℝ)∈cV cw
   (aY cw bD):=by
 apply Ze.mpr
 refine ⟨(1,(0:ℤ),(0:ℤ)),
  nS
   cw bD aR dM,?_⟩
 simp[bY]
lemma pU
  (cw bD:ℕ)
  (aR:0<cw) (dM:0<bD):
  (1 :ℝ)∈cV cw
   (aY cw bD):=by
 apply Ze.mpr
 refine ⟨(1,(1:ℤ),(0:ℤ)),
  tK
   cw bD aR dM,?_⟩
 simp[bY]
lemma Et
  (center d5:ℝ) (dK:center<0):
  ZR (0:ℝ) 1∩ZO center d5⊆
   ZO (0:ℝ) d5:=by
 intro α oE
 obtain ⟨⟨gT,_⟩,o7⟩:= oE
 rw[Zm,Z8]at o7⊢
 rw[abs_of_pos (by linarith:0<α - center)]at o7
 rw[sub_zero,abs_of_pos gT]
 linarith
lemma Ew
  (center d5:ℝ) (dK:1<center):
  ZR (0:ℝ) 1∩ZO center d5⊆
   ZO (1:ℝ) d5:=by
 intro α oE
 obtain ⟨⟨_,jO⟩,o7⟩:= oE
 rw[Zm,Z8]at o7⊢
 rw[abs_of_neg (by linarith:α - center<0)]at o7
 rw[abs_of_nonpos (sub_nonpos.mpr jO)]
 linarith
lemma Gh
  (cw bD aZ:ℕ)
  (center :ℝ)
  (aR:0<cw)
  (dM:0<bD)
  (k8:
    2*(cw*bD)^2<aZ+1)
  (dK:center∈cV cw
    (aY cw bD))
  (Oq:center<0∨1<center):
  Set.Ioc (0:ℝ) 1∩
    cD cw aZ
     (aY cw bD) center= ∅ :=by
 let nJ:=aY cw bD
 have QY:=qM
  cw bD aZ nJ aR
   (dG cw bD)
   k8
 apply Set.eq_empty_iff_forall_notMem.mpr
 intro α oE
 obtain ⟨agp,Kd⟩:= oE
 have Pq:=Kd
 simp only[cD,Zr]at Pq
 obtain ⟨bT,Oo,o7⟩:=Pq
 obtain ⟨iJ,m9⟩:=ZB.mp Oo
 have bR:(1:ℝ)≤(bT.1:ℝ):=by
  exact_mod_cast (dG
   cw bD bT iJ).1
 have k6:(0:ℝ)< (aZ:ℝ)+1:=by positivity
 have wL:
   1 /((bT.1:ℝ)*(aZ+1))≤
       1/((aZ:ℝ)+1):=by
  apply YO k6
  nlinarith
 unfold dL at o7
 rw[m9]at o7
 rcases Oq with Rh | afh
 · have ahk:=Et
    center _ Rh ⟨agp,o7⟩
   have iO:α∈cD
       cw aZ nJ 0:=by
    rw [oT
     cw bD aZ aR dM]
    exact (Yz wL) ahk
   exact Xb.mp
    (QY dK
       (o8
         cw bD aR dM)
       (ne_of_lt Rh)) Kd iO
 · have ahk:=Ew
    center _ afh ⟨agp,o7⟩
   have m_:α∈cD
       cw aZ nJ 1:=by
    rw [pH
     cw bD aZ aR dM]
    exact (Yz wL) ahk
   exact Xb.mp
    (QY dK
       (pU
         cw bD aR dM)
       (ne_of_gt afh)) Kd m_
lemma nT
  (center d5:ℝ):
  ZO center d5=
   Zy (center - d5) (center+d5):=by
 ext α
 simp only[Zm,Z8,Te,abs_le]
 constructor
 · intro h
   constructor<;>linarith[h.1,h.2]
 · intro h
   constructor<;>linarith[h.1,h.2]
lemma u7
  (f:ℝ→ℂ) (center d5:ℝ)
  (wL:0≤d5):
  (∫ α in ZO center d5,f (α - center))=
    ∫ β in ZO (0:ℝ) d5,f β:=by
 rw [nT,
  nT,
  zero_sub,zero_add,integral_Icc_eq_integral_Ioc,
  integral_Icc_eq_integral_Ioc,
  ← intervalIntegral.integral_of_le (by linarith:center - d5≤ center+d5),
  ← intervalIntegral.integral_of_le (by linarith: -d5≤d5)]
 calc
  (∫ α in (center - d5)..(center+d5),f (α - center))=
    ∫ α in (-d5+ center)..(d5+ center),f (α - center):=by
     congr 1<;>ring
  _ = ∫ β in (-d5)..d5,f ((β+ center) - center):=
    (intervalIntegral.integral_comp_add_right
      (fun α=>f (α - center)) center).symm
  _=_:=by simp
lemma zV
  (f:ℝ→ℂ) (hf:Continuous f)
  (Rj:WK f 1)
  (d5:ℝ) (wL:0≤d5)
  (Kw:2*d5≤1):
  (∫ α in Zy (-d5) d5,f α)=
    (∫ α in (0:ℝ)..1,f α) -
      ∫ α in Zy d5 (1 - d5),f α:=by
 rw [integral_Icc_eq_integral_Ioc,
  integral_Icc_eq_integral_Ioc,
  ← intervalIntegral.integral_of_le
    (by linarith: -d5≤d5),
  ← intervalIntegral.integral_of_le
    (by linarith:d5≤1 - d5)]
 have afZ :
   (∫ α in (-d5)..0,f α)=
     ∫ α in (1 - d5)..1,f α:=by
  calc
   (∫ α in (-d5)..0,f α)=
     ∫ α in (-d5)..0,f (α+1):=by
      apply intervalIntegral.integral_congr
      intro α _
      exact (Rj α).symm
   _ = ∫ α in (-d5+1)..(0+1),f α:=
     intervalIntegral.integral_comp_add_right f 1
   _=_:=by congr 1<;>ring
 have ahl :
   (∫ α in (-d5)..d5,f α)=
     (∫ α in (-d5)..0,f α)+
       ∫ α in (0:ℝ)..d5,f α:=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
 have ko :
   (∫ α in (0:ℝ)..(1 - d5),f α)=
     (∫ α in (0:ℝ)..d5,f α)+
       ∫ α in d5..(1 - d5),f α:=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
 have MW :
   (∫ α in (0:ℝ)..1,f α)=
     ((∫ α in (0:ℝ)..d5,f α)+
       ∫ α in d5..(1 - d5),f α)+
        ∫ α in (1 - d5)..1,f α:=by
  rw[← ko]
  exact (intervalIntegral.integral_add_adjacent_intervals
   (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
 rw[ahl,afZ,MW]
 ring
lemma kV
  (a d n:ℕ) (τ ell d5:ℝ)
  (wL:0≤d5) (Kw:2*d5≤1):
  (∫ β in Zy (-d5) d5,
    b6 a d n τ ell β)=
     ((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2*d)).card:ℂ) -
     ∫ β in Zy d5 (1 - d5),
       b6 a d n τ ell β:=by
 have aat:
   Continuous (b6 a d n τ ell):=by
  unfold b6
   aO GoldbachChain.e
  fun_prop
 rw [zV
  _ aat
  (qz a d n τ ell)
  d5 wL Kw,
  Fp]
end Erdos689
end
section
open Finset
namespace Erdos689
def lK
  (S:Finset ℕ) (target aD:ℕ):Finset ℕ:=by
 classical
 exact (ZC (aF S aD)).filter
  fun residue=>residue % (∏ p∈S,p)=target∧
   ZD residue (aF S aD)
def v7
  (S:Finset ℕ) (b:ℕ→ℕ) (a aD:ℕ):Finset ℕ:=by
 classical
 exact (ZC (aF S aD)).filter
  fun residue=>
   ZD residue (aF S aD)∧
      e6 S b (2*(a*residue))=0
def vF
  (S:Finset ℕ) (b:ℕ→ℕ) (d aD:ℕ):Finset ℕ:=by
 classical
 exact (ZC (aF S aD)).filter
  fun residue=>
   ZD residue (aF S aD)∧
      e6 S b (2*(2*d*residue))=0
lemma zW
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD:ℕ):
  cE
    S b target a d aD =
   (lK S target aD).product
     ((v7 S b a aD).product
       (vF S b d aD)):=by
 classical
 ext bF
 rcases bF with ⟨jc,left,right⟩
 constructor
 · intro k5
   unfold cE at k5
   obtain ⟨ahj,sW⟩:=ZB.mp k5
   unfold iw at ahj
   obtain ⟨DN,o3⟩:=ZH.mp ahj
   obtain ⟨Nb,Ld⟩:=ZH.mp o3
   unfold kd at sW
   obtain ⟨Ja,oG,mO,
    lQ,abE,aa4⟩:=sW
   apply ZH.mpr
   refine ⟨?_,ZH.mpr ⟨?_,?_⟩⟩
   · exact ZB.mpr
      ⟨DN,Ja,oG⟩
   · exact ZB.mpr
      ⟨Nb,mO,abE⟩
   · exact ZB.mpr
      ⟨Ld,lQ,aa4⟩
 · intro k5
   obtain ⟨nO,o3⟩:=ZH.mp k5
   obtain ⟨iQ,jP⟩:=ZH.mp o3
   obtain ⟨DN,Ja,oG⟩:=
    ZB.mp nO
   obtain ⟨Nb,mO,abE⟩:=
    ZB.mp iQ
   obtain ⟨Ld,lQ,aa4⟩:=
    ZB.mp jP
   apply ZB.mpr
   refine ⟨ZH.mpr
    ⟨DN,ZH.mpr
     ⟨Nb,Ld⟩⟩,?_⟩
   exact ⟨Ja,oG,mO,
    lQ,abE,aa4⟩
lemma qJ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD:ℕ) (kG:ℤ):
  (∑ bF ∈ cE
     S b target a d aD,
    jh
     (aF S aD)
     bF.1 bF.2.1 bF.2.2 a d kG)=
    (∑ jc ∈lK
       S target aD,
      GoldbachChain.e
       (((jc:ℝ)*kG)/
         aF S aD))*
    (∑ left∈v7
       S b a aD,
      GoldbachChain.e
       ((((a:ℝ)*left)*kG)/
         aF S aD))*
    (∑ right∈vF
       S b d aD,
      GoldbachChain.e
       (((((-2*(d:ℤ):ℤ):ℝ)*right)*kG)/
         aF S aD)):=by
 classical
 rw[zW]
 let j8:=lK S target aD
 let QD:=v7 S b a aD
 let Os:=vF S b d aD
 let L:=aF S aD
 let F:ℕ→ℂ:= fun jc=>
  GoldbachChain.e (((jc:ℝ)*kG)/L)
 let G:ℕ→ℂ:= fun left=>
  GoldbachChain.e ((((a:ℝ)*left)*kG)/L)
 let H:ℕ→ℂ:= fun right=>
  GoldbachChain.e (((((-2*(d:ℤ):ℤ):ℝ)*right)*kG)/L)
 change
  (∑ bF∈j8.product (QD.product Os),
    F bF.1*G bF.2.1*H bF.2.2)=
    (∑ jc∈j8,F jc)*
      (∑ left∈QD,G left)*
      (∑ right∈Os,H right)
 simp[Yp,Zk,Z1]
 calc
  _ = ∑ jc∈j8,∑ right∈Os,∑ left∈QD,
    F jc*G left *H right:=by
   apply ZG rfl
   intro jc nO
   exact YB
  _ = ∑ right∈Os,∑ jc∈j8,∑ left∈QD,
    F jc*G left *H right:=by
   exact YB
  _ =_:=by
   apply ZG rfl
   intro right jP
   exact YB
def gO
  (S:Finset ℕ) (aD aP:ℕ)
  (dD lift:ℤ):ℤ:=
 (aP : ℤ)*
   ((aF S aD /
     aD:ℕ):ℤ) -
  dD *
   ((aF S aD /
     (∏ p∈S,p):ℕ):ℤ)+
  lift *(aF S aD:ℤ)
lemma w7
  (S:Finset ℕ)
  (aD p aP target:ℕ)
  (dD lift:ℤ)
  (aR:∀ s∈S,s.Prime)
  (bR:0<aD)
  (oz:p∈S)
  (qy:p^2∣aD)
  (fG:ZD aP aD):
  (∑ jc ∈ lK
     S target aD,
    GoldbachChain.e
     (((jc :ℝ)*
       gO
        S aD aP dD lift)/
         aF S aD))=0:=by
 simpa [lK,
  gO, mul_comm] using
   (Cc
      S aD p aP target dD lift
      aR bR oz qy fG)
lemma zH
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aD p aP target a d:ℕ)
  (dD lift:ℤ)
  (aR:∀ s∈S,s.Prime)
  (bR:0<aD)
  (oz:p∈S)
  (qy:p^2∣aD)
  (fG:ZD aP aD):
  (∑ bF ∈cE
     S b target a d aD,
    jh
     (aF S aD)
     bF.1 bF.2.1 bF.2.2 a d
     (gO
       S aD aP dD lift))=0:=by
 rw[qJ]
 rw [w7
  S aD p aP target dD lift
  aR bR oz qy fG]
 ring
lemma nY
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d aD:ℕ)
  (τ ell:ℝ) (kG:ℤ) (β:ℝ):
  (∑ bF ∈cE
     S b target a d aD,
    j5
     S n a d aD bF.1 bF.2.1 bF.2.2
     τ ell kG β)=
    (∑ bF∈cE
       S b target a d aD,
      jh
       (aF S aD)
       bF.1 bF.2.1 bF.2.2 a d kG)*
      (1 /((aF S aD).totient:ℂ))^3*
        b6 a d n τ ell β:=by
 classical
 calc
  _ = ∑ bF ∈ cE
     S b target a d aD,
    (jh
      (aF S aD)
      bF.1 bF.2.1 bF.2.2 a d kG*
        (1 /((aF
          S aD).totient:ℂ))^3)*
          b6 a d n τ ell β:=by
   apply ZG rfl
   intro bF k5
   exact Fv
    S n a d aD bF.1 bF.2.1 bF.2.2
     τ ell kG β
  _ =_:=by
   rw[Z1,Z1]
lemma y6
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n aD p aP target a d:ℕ)
  (dD lift:ℤ) (τ ell β:ℝ)
  (aR:∀ s∈S,s.Prime)
  (bR:0<aD)
  (oz:p∈S)
  (qy:p^2∣aD)
  (fG:ZD aP aD):
  (∑ bF ∈cE
     S b target a d aD,
    j5
     S n a d aD bF.1 bF.2.1 bF.2.2
     τ ell
     (gO
       S aD aP dD lift) β)=0:=by
 rw[nY]
 rw [zH
  S b aD p aP target a d dD lift
  aR bR oz qy fG]
 ring
lemma xZ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d q₀ r₀:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cI:ZD a d)
  (eO:∀ p∈S,¬ p∣target)
  (hb:∀ p∈S,¬ p∣b p)
  (pO:2*d*r₀=a*q₀+target):
  (((gY
    S b target a d q₀ r₀).card:ℕ):ℝ)*
    (((∏ p∈S,p):ℕ):ℝ)/
      ((((∏ p∈S,p).totient:ℕ):ℝ))^3=
    ((a :ℝ)*d*
      b9 S target b a d)/
       ((((∏ p∈S,p).totient:ℕ):ℝ)):=by
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aR p hp).1.pos
 have RP:0<a:=Za ha hW
 have RQ:0<d:=Za hd hW
 have an5:0< (∏ p∈S,p).totient:=Y9.mpr hW
 have alG:(a:ℝ)≠0:=by exact_mod_cast RP.ne'
 have alH:(d:ℝ)≠0:=by exact_mod_cast RQ.ne'
 have an6:((((∏ p∈S,p).totient:ℕ):ℝ))≠0:=by
  exact_mod_cast an5.ne'
 rw [AR
  S target a d q₀ r₀ b
  (fun p hp=> (aR p hp).1)
  (fun p hp=>by have h:=(aR p hp).2; omega)
  ha hd cI eO hb pO]
 field_simp
end Erdos689
end
section
open Finset
namespace Erdos689
def eW
  (S:Finset ℕ) (b:ℕ→ℕ) (target a d:ℕ):
  Finset (ℕ×ℕ×ℕ):=
 (cE S b target a d 1).filter
   fun bF=>
    (a *bF.2.1+bF.1) % (∏ p∈S,p)=
       (2*d*bF.2.2) % (∏ p∈S,p)
def mL
  (S:Finset ℕ) (target a d q₀ r₀ k:ℕ):ℕ×ℕ×ℕ:=
 (target,
   (((2*d)*k+q₀) % (∏ p∈S,p),
     (a*k+r₀) % (∏ p∈S,p)))
lemma jK
  (S:Finset ℕ) (b:ℕ→ℕ) (target a d:ℕ)
  (bF:ℕ×ℕ×ℕ):
  bF ∈ eW S b target a d↔
   bF.1 < (∏ p∈S,p)∧
    bF.2.1< (∏ p∈S,p)∧
    bF.2.2< (∏ p∈S,p)∧
    bF.1 % (∏ p∈S,p)=target∧
    ZD bF.1 (∏ p∈S,p)∧
    ZD bF.2.1 (∏ p∈S,p)∧
    ZD bF.2.2 (∏ p∈S,p)∧
    e6 S b (2*(a*bF.2.1))=0∧
    e6 S b (2*(2*d*bF.2.2))=0∧
    (a *bF.2.1+bF.1) % (∏ p∈S,p)=
      (2*d*bF.2.2) % (∏ p∈S,p):=by
 simp[eW,
  cE,
  iw,
  kd,
  aF,and_assoc]
lemma l6
  (S:Finset ℕ) (u v k:ℕ)
  (aR:∀ p∈S,p.Prime):
  LJ S u v k↔
   ZD (u*k+v) (∏ p∈S,p):=by
 constructor
 · intro qA
   apply WP
   intro p hp
   exact ((aR p hp).coprime_iff_not_dvd.mpr
    (qA p hp)).symm
 · intro cI p hp
   have QN:p∣∏ q∈S,q:=
    Z6 (fun q:ℕ=>q) hp
   have Ol:= cI.coprime_dvd_right QN
   exact (aR p hp).coprime_iff_not_dvd.mp Ol.symm
lemma GU
  (W a d:ℕ) (cI:ZD a (2*d)):
  (a : ZMod W)*(Tj a (2*d):ZMod W)+
   ((2*d:ℕ):ZMod W)*
     (Tk a (2*d):ZMod W)=1:=by
 have BU:=SN a (2*d)
 have oZ:= congrArg (fun x:ℤ=> (x:ZMod W)) BU
 simpa[cI] using oZ.symm
lemma FI
  (W target a d q₀ r₀:ℕ)
  (cI:ZD a (2*d))
  (pO:2*d*r₀=a*q₀+target)
  (left right:ZMod W)
  (s4 :
    (a :ZMod W)*left+(target:ZMod W)=
     ((2*d:ℕ):ZMod W)*right):
  ∃! k :ZMod W,
    left=((2*d:ℕ):ZMod W)*k+(q₀:ZMod W)∧
     right=(a:ZMod W)*k+(r₀:ZMod W):=by
 let A:ZMod W:=a
 let B:ZMod W:=(2*d:ℕ)
 let U:ZMod W:=Tj a (2*d)
 let V:ZMod W:=Tk a (2*d)
 have Mx:A*U+B*V=1:=
  GU W a d cI
 have ad8:
   B*(r₀:ZMod W)=A*(q₀:ZMod W)+(target:ZMod W):=by
  simpa[A,B] using
   congrArg (fun value:ℕ=> (value:ZMod W)) pO
 have aic:
   A *(left - (q₀:ZMod W))=
    B*(right - (r₀:ZMod W)):=by
  dsimp[A,B]at s4 ad8⊢
  linear_combination s4+ad8
 let k:ZMod W:=
  U*(right - (r₀:ZMod W))+V*(left - (q₀:ZMod W))
 have iQ :B*k=left - (q₀:ZMod W):=by
  dsimp[k]
  calc
   B * (U*(right - (r₀:ZMod W))+
     V*(left - (q₀:ZMod W)))=
    U *(B*(right - (r₀:ZMod W)))+
     B*V*(left - (q₀:ZMod W)):=by ring
   _ = U*(A*(left - (q₀:ZMod W)))+
    B*V*(left - (q₀:ZMod W)):=by rw[← aic]
   _=(A*U+B*V)*(left - (q₀:ZMod W)):=by ring
   _=_:=by rw[Mx,one_mul]
 have jP :A*k=right - (r₀:ZMod W):=by
  dsimp[k]
  calc
   A * (U*(right - (r₀:ZMod W))+
     V*(left - (q₀:ZMod W)))=
    A *U*(right - (r₀:ZMod W))+
     V*(A*(left - (q₀:ZMod W))):=by ring
   _ = A*U*(right - (r₀:ZMod W))+
    V*(B*(right - (r₀:ZMod W))):=by rw[aic]
   _=(A*U+B*V)*(right - (r₀:ZMod W)):=by ring
   _=_:=by rw[Mx,one_mul]
 refine ⟨k,⟨?_,?_⟩,?_⟩
 · change left=B*k+(q₀:ZMod W)
   calc
    left=(left - (q₀:ZMod W))+q₀:=by ring
    _=B*k+q₀:=by rw[← iQ]
 · change right=A*k+(r₀:ZMod W)
   calc
    right=(right - (r₀:ZMod W))+r₀:=by ring
    _=A*k+r₀:=by rw[← jP]
 · intro k' hk'
   have hB :B*k'=B*k:=by
    calc
     B * k'=left - (q₀:ZMod W):=by
      change ((2*d:ℕ):ZMod W)*k'=
          left - (q₀:ZMod W)
      rw[hk'.1]
      ring
     _=B*k:=iQ.symm
   have hA:A*k'=A*k:=by
    calc
     A *k'=right - (r₀:ZMod W):=by
      change (a:ZMod W)*k'=right - (r₀:ZMod W)
      rw[hk'.2]
      ring
     _=A*k:=jP.symm
   calc
    k'=(A*U+B*V)*k':=by rw[Mx,one_mul]
    _=U*(A*k')+V*(B*k'):=by ring
    _=U*(A*k)+V*(B*k):=by rw[hA,hB]
    _=(A*U+B*V)*k:=by ring
    _=k:=by rw[Mx,one_mul]
lemma n3
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d q₀ r₀ k:ℕ)
  (aR:∀ p∈S,p.Prime)
  (jM:target< ∏ p∈S,p)
  (uY:ZD target (∏ p∈S,p))
  (pO:2*d*r₀=a*q₀+target):
  k ∈ gY
    S b target a d q₀ r₀↔
   k < (∏ p∈S,p)∧
    mL
      S target a d q₀ r₀ k∈
     eW
      S b target a d:=by
 classical
 let W:ℕ:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 have Qg:= oA
  a d target q₀ r₀ k pO
 have ad9 :
   e6 S b
     (2*(a*(((2*d)*k+q₀) % W)))=
    e6 S b (2*a*(q₀+2*d*k)):=by
  apply lC
  simp[W,Yj,XK,add_comm,
   mul_comm,Sj,X7]
 have ac1 :
   e6 S b
     (2*(2*d*((a*k+r₀) % W)))=
    e6 S b
     (2*(a*(q₀+2*d*k)+target)):=by
  apply lC
  rw[Qg]
  have QE:
    Yx W ((a*k+r₀) % W) (r₀+a*k):=by
   simp[Yx,add_comm]
  change Yx W
   (2*(2*d*((a*k+r₀) % W)))
   (2*((2*d)*(r₀+a*k)))
  simpa[X7] using QE.mul_left (2*(2*d))
 have s4 :
   (a *(((2*d)*k+q₀) % W)+target) % W=
     (2*d*((a*k+r₀) % W)) % W:=by
  have adP:
    Yx W (((2*d)*k+q₀) % W)
     (q₀+2*d*k):=by
   simp[Yx,add_comm]
  have ac2:
    Yx W ((a*k+r₀) % W) (r₀+a*k):=by
   simp[Yx,add_comm]
  change Yx W
   (a*(((2*d)*k+q₀) % W)+target)
   (2*d*((a*k+r₀) % W))
  exact ((adP.mul_left a).add_right target).trans
   (Qg▸(ac2.mul_left (2*d)).symm)
 constructor
 · intro nU
   unfold gY at nU
   obtain ⟨ad_,mO,lQ⟩:=
    ZB.mp nU
   unfold oQ at ad_
   obtain ⟨O8,aea⟩:=ZB.mp ad_
   have hk:k<W:=ZI.mp O8
   refine ⟨hk,?_⟩
   rw[jK]
   dsimp[mL]
   refine ⟨jM,
    Yh _ hW,Yh _ hW,
    Zo jM,uY,?_,?_,?_,?_,
    s4⟩
   · apply (Zn _ W).mpr
     exact (l6
      S (2*d) q₀ k aR).mp mO
   · apply (Zn _ W).mpr
     exact (l6
      S a r₀ k aR).mp lQ
   · rw[ad9]
     exact aea.1
   · rw[ac1]
     exact aea.2
 · rintro ⟨hk,k5⟩
   rw[jK]at k5
   dsimp[mL]at k5
   obtain ⟨_,_,_,_,_,mO,lQ,
    aes,adQ,_⟩:=k5
   unfold gY
   apply ZB.mpr
   refine ⟨?_,?_,?_⟩
   · unfold oQ
     apply ZB.mpr
     refine ⟨ZI.mpr hk,?_⟩
     constructor
     · rw[← ad9]
       exact aes
     · rw[← ac1]
       exact adQ
   · apply (l6
      S (2*d) q₀ k aR).mpr
     exact (Zn _ W).mp mO
   · apply (l6
      S a r₀ k aR).mpr
     exact (Zn _ W).mp lQ
lemma Br
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d q₀ r₀:ℕ)
  (aR:∀ p∈S,p.Prime)
  (jM:target< ∏ p∈S,p)
  (uY:ZD target (∏ p∈S,p))
  (cI:ZD a (2*d))
  (pO:2*d*r₀=a*q₀+target):
  (eW
    S b target a d).card=
    (gY
      S b target a d q₀ r₀).card:=by
 classical
 let W:ℕ:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 let _:NeZero W:=⟨Yf hW⟩
 symm
 apply Vq
  (fun k _=>mL
    S target a d q₀ r₀ k)
 · intro k hk
   exact (n3
    S b target a d q₀ r₀ k aR
     jM uY pO).mp hk |>.2
 · intro k hk l hl nW
   have RW:=(n3
    S b target a d q₀ r₀ k aR
     jM uY pO).mp hk |>.1
   have aky:=(n3
    S b target a d q₀ r₀ l aR
     jM uY pO).mp hl |>.1
   have Ot:= congrArg
    (fun bF:ℕ×ℕ×ℕ=>bF.2.1) nW
   have Nz:= congrArg
    (fun bF:ℕ×ℕ×ℕ=>bF.2.2) nW
   change ((2*d)*k+q₀) % W=
    ((2*d)*l+q₀) % W at Ot
   change (a*k+r₀) % W=
    (a*l+r₀) % W at Nz
   have abF:
     (((2*d)*k+q₀:ℕ):ZMod W)=
         (((2*d)*l+q₀:ℕ):ZMod W):=
    (Yy
      ((2*d)*k+q₀) ((2*d)*l+q₀) W).mpr Ot
   have aa5:
     ((a*k+r₀:ℕ):ZMod W)=
         ((a*l+r₀:ℕ):ZMod W):=
    (Yy
      (a*k+r₀) (a*l+r₀) W).mpr Nz
   have hB :
     ((2*d:ℕ):ZMod W)*(k:ZMod W)=
         ((2*d:ℕ):ZMod W)*(l:ZMod W):=by
    have PS:
      (((2*d)*k:ℕ):ZMod W)=
          (((2*d)*l:ℕ):ZMod W):=by
     apply add_right_cancel (b:=(q₀:ZMod W))
     simpa only[Xt] using abF
    simpa only[WI] using PS
   have hA :
     (a :ZMod W)*(k:ZMod W)=
         (a:ZMod W)*(l:ZMod W):=by
    have PS:
      ((a*k:ℕ):ZMod W)=
          ((a*l:ℕ):ZMod W):=by
     apply add_right_cancel (b:=(r₀:ZMod W))
     simpa only[Xt] using aa5
    simpa only[WI] using PS
   let U:ZMod W:=Tj a (2*d)
   let V:ZMod W:=Tk a (2*d)
   have Mx:
     (a:ZMod W)*U+((2*d:ℕ):ZMod W)*V=1:=
    GU W a d cI
   have QE :(k:ZMod W)=(l:ZMod W):=by
    calc
     (k : ZMod W)=
      ((a:ZMod W)*U+((2*d:ℕ):ZMod W)*V)*
          (k:ZMod W):=by rw[Mx,one_mul]
     _ =U*((a:ZMod W)*(k:ZMod W))+
      V*(((2*d:ℕ):ZMod W)*(k:ZMod W)):=by ring
     _ = U*((a:ZMod W)*(l:ZMod W))+
      V *(((2*d:ℕ):ZMod W)*(l:ZMod W)):=by
          rw[hA,hB]
     _ =((a:ZMod W)*U+
      ((2*d:ℕ):ZMod W)*V)*(l:ZMod W):=by ring
     _=(l:ZMod W):=by rw[Mx,one_mul]
   have aaN:= congrArg ZMod.val QE
   simpa[Xo RW,
    Xo aky] using aaN
 · intro bF k5
   have sW:=
    (jK
      S b target a d bF).mp k5
   obtain ⟨DN,Nb,Ld,
    Ja,_,_,_,_,_,s4⟩:=sW
   have nO:bF.1=target:=by
    simpa[Zo DN] using Ja
   have ac3 :
     (a : ZMod W)*(bF.2.1:ZMod W)+
          (target:ZMod W)=
         ((2*d:ℕ):ZMod W)*(bF.2.2:ZMod W):=by
    have oZ:=
     (Yy
       (a*bF.2.1+bF.1)
       (2*d*bF.2.2) W).mpr s4
    simpa[nO] using oZ
   obtain ⟨k,hk,_⟩:=
    FI
     W target a d q₀ r₀ cI pO
         (bF.2.1:ZMod W) (bF.2.2:ZMod W)
          ac3
   have RW:k.val<W:=ZMod.val_lt k
   have abF:
     (bF.2.1:ZMod W)=
         (((2*d)*k.val+q₀:ℕ):ZMod W):=by
    simpa only[Xt,WI,
     YC] using hk.1
   have aa5:
     (bF.2.2:ZMod W)=
         ((a*k.val+r₀:ℕ):ZMod W):=by
    simpa only[Xt,WI,
     YC] using hk.2
   have Ot:=
    (Yy
      bF.2.1 ((2*d)*k.val+q₀) W).mp abF
   have Nz:=
    (Yy
      bF.2.2 (a*k.val+r₀) W).mp aa5
   rw[Zo Nb]at Ot
   rw[Zo Ld]at Nz
   have adL:
     mL
         S target a d q₀ r₀ k.val=bF:=by
    apply XQ
    · exact nO.symm
    · apply XQ
      · exact Ot.symm
      · exact Nz.symm
   have ahm :
     mL
         S target a d q₀ r₀ k.val∈
          eW
           S b target a d:=by
    rw[adL]
    exact k5
   refine ⟨k.val,?_,adL⟩
   exact (n3
    S b target a d q₀ r₀ k.val aR
     jM uY pO).mpr ⟨RW,ahm⟩
lemma vQ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cI:ZD a d)
  (jM:target< ∏ p∈S,p)
  (uY:ZD target (∏ p∈S,p)):
  (eW
    S b target a d).card=
    (gY
      S b target a d
      (kD target a d)
      (tq target a d)).card:=by
 apply Br
  S b target a d
  (kD target a d)
  (tq target a d)
  (fun p hp=> (aR p hp).1)
  jM uY
  (Cv
    S a d aR ha cI)
 exact (uh
  S target a d aR ha hd cI).2
lemma oD
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (cI:ZD a d)
  (jM:target< ∏ p∈S,p)
  (eO:∀ p∈S,¬ p∣target)
  (hb:∀ p∈S,¬ p∣b p):
  (((eW
    S b target a d).card:ℕ):ℝ)*
    (((∏ p∈S,p):ℕ):ℝ)/
      ((((∏ p∈S,p).totient:ℕ):ℝ))^3=
    ((a :ℝ)*d*
      b9 S target b a d)/
       ((((∏ p∈S,p).totient:ℕ):ℝ)):=by
 have uY:ZD target (∏ p∈S,p):=by
  apply WP
  intro p hp
  exact ((aR p hp).1.coprime_iff_not_dvd.mpr
   (eO p hp)).symm
 rw [vQ
  S b target a d aR ha hd cI jM uY]
 apply xZ
  S b target a d
  (kD target a d)
  (tq target a d)
  aR ha hd cI eO hb
 exact (uh
  S target a d aR ha hd cI).2
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def lU
  (C κ:ℝ) (cw:ℕ):ℝ:=
 2*C*(1+4*ZW*cw/κ)
def kH
  (C κ:ℝ) (cw:ℕ):ℝ:=
 3 *lU C κ cw*
  (1+lU C κ cw)^2
lemma tL
  (c C κ:ℝ) (hC:0≤C) (an7:0<κ)
  (n cw bD:ℕ)
  (b7:ℤ) (β:ℝ)
  (dM:1≤bD)
  (lW: |(b7:ℝ)| ≤2*(cw:ℝ))
  (ac4:(n:ℝ)* |β| ≤(bD:ℝ)/κ):
  2 * e4 c C n b7 β≤
   lU C κ cw*
    (n:ℝ)*bD *
    ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)):=by
 have DJ:(1:ℝ)≤(bD:ℝ):=by
  exact_mod_cast dM
 have ahM :
   (n :ℝ)* |(b7:ℝ)*β| ≤
    (2*(cw:ℝ))*((bD:ℝ)/κ):=by
  rw[abs_mul]
  calc
   (n : ℝ)*(|(b7:ℝ)| * |β|)=
    |(b7:ℝ)| *((n:ℝ)* |β|):=by ring
   _ ≤(2*(cw:ℝ))*((bD:ℝ)/κ):=by
    exact mul_le_mul lW ac4 (by positivity) (by positivity)
 have Ao :
   1 + 2*ZW*(n:ℝ)* |(b7:ℝ)*β| ≤
    (bD:ℝ)*
     (1+4*ZW*(cw:ℝ)/κ):=by
  have hpi:=Wn
  calc
   1 + 2 *ZW*(n:ℝ)* |(b7:ℝ)*β| ≤
     1 +2*ZW*
      ((2*(cw:ℝ))*((bD:ℝ)/κ)):=by
    nlinarith
   _ ≤ (bD:ℝ)+
     2 *ZW*
      ((2*(cw:ℝ))*((bD:ℝ)/κ)):=by
    linarith
   _=_:=by ring
 unfold e4
  lU
 calc
  2 * (C *n*ZV (-c*ZE n^((1:ℝ)/10))*
   (1+2*ZW*n* |(b7:ℝ)*β|))≤
   2 * (C*n*ZV (-c*ZE n^((1:ℝ)/10))*
     ((bD:ℝ)*
       (1+4*ZW*(cw:ℝ)/κ))):=by
     gcongr
  _=_:=by ring
lemma My
  (c C κ:ℝ) (hc:0<c) (hC:0≤C) (tj:0<κ)
  (n cw bD bC
    dS d8 dV a d:ℕ)
  (eD d9 g3 gC i6 g6:ℕ)
  (aP:ℤ) (β:ℝ)
  (ac5:0<cw)
  (dM:1≤bD)
  (f7:0<bC)
  (ha:a≤ cw)
  (hd:d≤ cw)
  (rD:d9≤n)
  (s8:gC≤n)
  (rE:g6≤n)
  (ac4:(n:ℝ)* |β| ≤(bD:ℝ)/κ):
  iW
    c C n bC dS d8 dV a d
    eD d9 g3 gC i6 g6
    aP β≤
    kH C κ cw*
     (n:ℝ)^3*(bD:ℝ)^3*
     ZV (-c*ZE (n:ℝ)^((1:ℝ)/10)):=by
 let A:=lU C κ cw
 let decay:=ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))
 let E:=A*(n:ℝ)*(bD:ℝ)*decay
 have hA:0≤A:=by
  dsimp[A,lU]
  positivity
 have aoy:0≤decay:=(Xf _).le
 have anh:decay≤1:=by
  apply Real.exp_le_one_iff.mpr
  have JN:0≤ZE (n:ℝ):=Zz n
  have Ri:0≤ZE (n:ℝ)^((1:ℝ)/10):=by
   positivity
  nlinarith
 have hE:0≤E:=by
  dsimp[E]
  positivity
 have hW:(1:ℝ)≤(cw:ℝ):=by
  exact_mod_cast ac5
 have ahn: |((1:ℤ):ℝ)| ≤
   2*(cw:ℝ):=by
  norm_num
  linarith
 have aie: |((a:ℤ):ℝ)| ≤
   2*(cw:ℝ):=by
  norm_num
  have ha':(a:ℝ)≤ cw:=by exact_mod_cast ha
  nlinarith
 have aho: |((-2*(d:ℤ):ℤ):ℝ)| ≤
   2*(cw:ℝ):=by
  push_cast
  have hd':(d:ℝ)≤ cw:=by exact_mod_cast hd
  rw [abs_of_nonpos (by
   nlinarith[Yc (α:=ℝ) d])]
  nlinarith
 have nO:=tL
  c C κ hC tj n cw bD 1 β
   dM ahn ac4
 have iQ:=tL
  c C κ hC tj n cw bD (a:ℤ) β
   dM aie ac4
 have jP:=tL
  c C κ hC tj n cw bD (-2*(d:ℤ)) β
   dM aho ac4
 have aeV:=NV
  c C hC n bC dS d8 dV a d
   f7 eD d9 g3 gC
   i6 g6 rD s8 rE
   aP β E hE nO iQ jP
 have aoQ:E≤A*(n:ℝ)*(bD:ℝ):=by
  dsimp[E]
  calc
   A *(n:ℝ)*(bD:ℝ)*decay≤
    A*(n:ℝ)*(bD:ℝ)*1:=by gcongr
   _=_:=by ring
 have DJ:(1:ℝ)≤(bD:ℝ):=by
  exact_mod_cast dM
 have an8:(n:ℝ)≤(n:ℝ)*bD:=by
  nlinarith[Yc (α:=ℝ) n]
 have vW:
   (n:ℝ)+E≤(1+A)*(n:ℝ)*bD:=by
  nlinarith
 calc
  _≤3*E*((n:ℝ)+E)^2:=aeV
  _ ≤3*E*((1+A)*(n:ℝ)*bD)^2:=by
   gcongr
  _ = kH C κ cw*
   (n :ℝ)^3*(bD:ℝ)^3*decay:=by
    dsimp[E,A,kH]
    ring
lemma Lg
  (lower :ℕ→ℕ) (κ:ℝ) (tj:0<κ)
  (jZ:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (cw:ℕ):
  ∀ᶠ n : ℕ in atTop,
   ∀ bT ∈ aY cw
     (aE n),
    ∀ α ∈ dL cw
      (bZ lower n)
      bT.1 bT.2.1 bT.2.2,
     (n : ℝ)*
      |α - bY cw
       bT.1 bT.2.1 bT.2.2| ≤
      (aE n:ℝ)/κ:=by
 filter_upwards
  [Iz
   lower κ tj jZ] with n hn
 intro bT iJ α oE
 have gT:=(dG
  cw (aE n) bT iJ).1
 have o7 :
   |α - bY cw
       bT.1 bT.2.1 bT.2.2| ≤
        1 /((bT.1:ℝ)*
         (bZ lower n+1:ℕ)):=by
  simpa[dL,Z8] using oE
 have ko:=hn bT.1 gT
  (α - bY cw
    bT.1 bT.2.1 bT.2.2) o7
 have hq:(1:ℝ)≤(bT.1:ℝ):=by
  exact_mod_cast gT
 have an9:κ≤κ*(bT.1:ℝ):=by nlinarith
 exact ko.trans
  (Ww (by positivity) tj an9)
lemma Gk
  (S:Finset ℕ) (aR:∀ p∈S,p.Prime)
  (lower :ℕ→ℕ) (κ:ℝ) (tj:0<κ)
  (jZ:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (c C:ℝ) (hc:0<c) (hC:0≤C):
  ∀ᶠ n : ℕ in atTop,
   ∀ a ∈ (∏ p ∈ S, p).divisors,
    ∀ d ∈ (∏ p ∈ S, p).divisors,
     ∀ bT ∈ aY (∏ p ∈S,p)
       (aE n),
      ∀ dS d8 dV
       eD d9 g3 gC
       i6 g6:ℕ,
       d9≤n→ gC≤n→ g6≤n→
       ∀ aP : ℤ,
              ∀ α ∈ dL (∏ p∈S,p)
                 (bZ lower n)
                 bT.1 bT.2.1 bT.2.2,
                iW
                 c C n (aF S bT.1)
                 dS d8 dV a d
                 eD d9 g3 gC
                 i6 g6 aP
                 (α - bY (∏ p∈S,p)
                   bT.1 bT.2.1 bT.2.2)≤
                 kH C κ (∏ p∈S,p)*
                   (n:ℝ)^3*
                   (aE n:ℝ)^3*
                   ZV (-c*ZE (n:ℝ)^
                    ((1:ℝ)/10)):=by
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aR p hp).pos
 filter_upwards
  [Lg
   lower κ tj jZ (∏ p∈S,p),
   g9.eventually
    (eventually_ge_atTop (1:ℕ))] with n hn hP
 intro a ha d hd bT iJ dS d8 dV
  eD d9 g3 gC i6 g6
  nO iQ jP aP α oE
 have amY:=(Zi.mp ha).1
 have amZ:=(Zi.mp hd).1
 have haW:a≤∏ p∈S,p:=YS hW amY
 have hdW:d≤∏ p∈S,p:=YS hW amZ
 have ahp:=(dG
  (∏ p∈S,p) (aE n) bT iJ).1
 have hL:=lH
  S bT.1 ahp aR
 exact My
  c C κ hc hC tj n (∏ p∈S,p)
   (aE n)
   (aF S bT.1)
   dS d8 dV a d
   eD d9 g3 gC
   i6 g6 aP
   (α - bY (∏ p∈S,p)
       bT.1 bT.2.1 bT.2.2)
   hW hP hL haW hdW nO iQ jP
   (hn bT iJ α oE)
lemma AY
  (S:Finset ℕ) (κ:ℝ) (an7:0<κ)
  (c C:ℝ) (hc:0<c) (_hC:0≤C):
  Tendsto
   (fun n : ℕ=>
    ((((∏ p∈S,p).divisors).card:ℝ)^2)*
      ((cV (∏ p∈S,p)
         (aY (∏ p∈S,p)
           (aE n))).card:ℝ)*
      (((∏ p∈S,p)*aE n:ℕ):ℝ)^3*
      ((2/κ)*
         kH C κ (∏ p∈S,p)*
         (aE n:ℝ)^4*
         ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))))
   atTop (nhds 0):=by
 have n9:=
  (wI
    S c hc 4).const_mul
     ((2/κ)*kH C κ (∏ p∈S,p))
 convert n9 using 1
 · ext n
   ring
 · norm_num
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
abbrev jd (W P:ℕ):=
 {center :ℝ//center∈cV W
   (aY W P)}
def bU
  (W P Q:ℕ) (center :jd W P):
  fO:=
 Classical.choose
  (zS
    W Q (aY W P) center.val center.property
    (fun bT iJ=>
      (dG
        W P bT iJ).1))
lemma f5
  (W P Q:ℕ) (center :jd W P):
  bU W P Q center∈
    aY W P∧
   bY W
    (bU W P Q center).1
    (bU W P Q center).2.1
    (bU W P Q center).2.2=
      center.val∧
   cD W Q
     (aY W P) center.val=
    dL W Q
     (bU W P Q center).1
     (bU W P Q center).2.1
     (bU W P Q center).2.2:=by
 exact Classical.choose_spec
  (zS
    W Q (aY W P) center.val center.property
    (fun bT iJ=>
      (dG
        W P bT iJ).1))
def tM
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target P Q:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ p ∈ S,p).divisors,
  ∑ d ∈ (∏ p ∈S,p).divisors,
   ∑ center ∈
    (cV (∏ p∈S,p)
      (aY (∏ p∈S,p) P)).attach,
    (∫ α in ZR (0:ℝ) 1∩
       cD (∏ p∈S,p) Q
        (aY (∏ p∈S,p) P) center.val,
      dQ
       S b n J target a d τ ell α).re
lemma G9
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target P Q:ℕ) (τ ell:ℝ):
  tM
   S b n J target P Q τ ell=
   gN
    S b n J target P Q τ ell:=by
 unfold tM
  gN
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 exact Tm
   (cV (∏ p∈S,p)
     (aY (∏ p∈S,p) P))
   (fun center :ℝ=>
     (∫ α in ZR (0:ℝ) 1∩
         cD (∏ p∈S,p) Q
          (aY (∏ p∈S,p) P) center,
       dQ S b n J target a d τ ell α).re)
def kZ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target P Q:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ p ∈ S,p).divisors,
  ∑ d ∈ (∏ p ∈S,p).divisors,
   ∑ center ∈
    (cV (∏ p∈S,p)
      (aY (∏ p∈S,p) P)).attach,
    (∫ α in ZR (0:ℝ) 1∩
       cD (∏ p∈S,p) Q
        (aY (∏ p∈S,p) P) center.val,
      cQ
       S b n target a d τ ell
       (bU
         (∏ p∈S,p) P Q center) α+
      eJ
       S b n J target a d τ ell
       (bU
         (∏ p∈S,p) P Q center) α).re
def i8
  (S:Finset ℕ) (b:ℕ→ℕ) (c C:ℝ)
  (n target P Q:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ p ∈ S,p).divisors,
  ∑ d ∈ (∏ p ∈S,p).divisors,
   ∑ center ∈
    (cV (∏ p∈S,p)
      (aY (∏ p∈S,p) P)).attach,
    ∫ α in ZR (0:ℝ) 1∩
       cD (∏ p∈S,p) Q
        (aY (∏ p∈S,p) P) center.val,
      jf
       S b c C n target a d τ ell
       (bU
         (∏ p∈S,p) P Q center) α
def qd
  (S:Finset ℕ) (κ c C:ℝ) (n:ℕ):ℝ:=
 (2 /κ)*kH C κ (∏ p∈S,p)*
   (aE n:ℝ)^4*
   ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))
def m8
  (κ:ℝ) (n:ℕ):ℝ:=
 ((2/κ)*(aE n:ℝ))*
   (dW n/(n:ℝ)^2)
def l_
  (S:Finset ℕ) (κ c C:ℝ) (n:ℕ):ℝ:=
 ((((∏ p∈S,p).divisors).card:ℝ)^2)*
   ((cV (∏ p∈S,p)
     (aY (∏ p∈S,p)
       (aE n))).card:ℝ)*
   (((∏ p∈S,p)*aE n:ℕ):ℝ)^3*
   (qd S κ c C n+
     m8 κ n)
lemma DQ
  (S:Finset ℕ) (κ c C:ℝ)
  (tj:0<κ) (hc:0<c) (hC:0≤C):
  Tendsto
   (fun n:ℕ=>l_
    S κ c C n)
   atTop (nhds 0):=by
 have hsw:=AY
  S κ tj c C hc hC
 have iE:=
  wR
   S κ tj
 convert hsw.add iE using 1
 · ext n
   unfold l_
    qd m8
   ring
 · norm_num
lemma Jy
  (S:Finset ℕ) (b:ℕ→ℕ)
  (c C:ℝ) (hC:0≤C)
  (n target P Q:ℕ) (τ ell:ℝ):
  0 ≤ i8
   S b c C n target P Q τ ell:=by
 unfold i8
 apply XU
 intro a ha
 apply XU
 intro d hd
 apply XU
 intro center dK
 apply integral_nonneg
 intro α
 unfold jf
 apply XU
 intro bF k5
 unfold iW
  e4
  f4
 positivity
lemma MJ (hOMAStop1:_root_.vX)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR:∀ p∈S,p.Prime):
  ∃ c C : ℝ, 0 < c ∧0<C∧
   ∀ᶠ n : ℕ in atTop,
    ∀ (J target a d Q:ℕ) (τ ell:ℝ),
     0<a→0<d→
     target∈fo S b J→
     dO τ n≤ c7 τ ell n→
     c7 τ ell n≤n→
     n/(2*a)+1≤n→
     n/(4*d)+1≤n→
     ∀ center : jd
          (∏ p∈S,p) (aE n),
         ‖(∫ α in ZR (0:ℝ) 1∩
              cD (∏ p∈S,p) Q
               (aY (∏ p∈S,p)
                 (aE n)) center.val,
              dQ
               S b n J target a d τ ell α) -
           (∫ α in ZR (0:ℝ) 1∩
              cD (∏ p∈S,p) Q
               (aY (∏ p∈S,p)
                 (aE n)) center.val,
              cQ
               S b n target a d τ ell
               (bU
                 (∏ p∈S,p) (aE n) Q center) α+
              eJ
               S b n J target a d τ ell
               (bU
                 (∏ p∈S,p) (aE n) Q center) α)‖ ≤
           ∫ α in ZR (0:ℝ) 1∩
              cD (∏ p∈S,p) Q
               (aY (∏ p∈S,p)
                 (aE n)) center.val,
              jf
               S b c C n target a d τ ell
               (bU
                 (∏ p∈S,p) (aE n) Q center) α:=by
 classical
 obtain ⟨c,C,hc,hC,LZ⟩:=
  (Gd (hOMAStop1:=hOMAStop1)) S b aR
 refine ⟨c,C,hc,hC,?_⟩
 filter_upwards [LZ] with n hn
 intro J target a d Q τ ell ha hd eO
  jZ jO iQ jP center
 let W:ℕ:=∏ p∈S,p
 let P:ℕ:=aE n
 let bT:=bU W P Q center
 let nF:=ZR (0:ℝ) 1∩
  cD W Q
   (aY W P) center.val
 have iJ:=
  (f5 W P Q center).1
 have Dk:=dG
  W P bT iJ
 have Kd:MeasurableSet nF:=
  measurableSet_Ioc.inter
   (E3 W Q
       (aY W P) center.val)
 have mD:IntegrableOn
   (dQ S b n J target a d τ ell)
   nF volume:=
  (vw
    S b n J target a d τ ell).integrableOn_Ioc.mono_set
       Zu
 have QV:=u6
  S b n target a d τ ell bT
 have KI:= oq
  S b n J target a d τ ell bT
 have yI :IntegrableOn
    (fun α=>cQ
       S b n target a d τ ell bT α+
       eJ
        S b n J target a d τ ell bT α)
    nF volume:=
  (QV.add KI).integrableOn_Ioc.mono_set
    Zu
 have Kp:IntegrableOn
   (jf
       S b c C n target a d τ ell bT)
   nF volume:=
  (vP
    S b c C n target a d τ ell bT).integrableOn_Ioc.mono_set
       Zu
 apply OX nF Kd
   (dQ S b n J target a d τ ell)
   (fun α=>cQ
     S b n target a d τ ell bT α+
     eJ
       S b n J target a d τ ell bT α)
   (jf
     S b c C n target a d τ ell bT)
   mD yI Kp
 intro α _
 exact hn J target a d τ ell bT Dk.1 Dk.2
  ha hd eO jZ jO iQ jP α
lemma q8
  {ι:Type*} (F:Finset ι)
  (t6 Kq error :ι→ℝ)
  (Kp:∀ i∈F, |t6 i - Kq i| ≤error i):
  |(∑ i∈F,t6 i) - (∑ i∈F,Kq i)| ≤
    ∑ i∈F,error i:=by
 calc
  |(∑ i ∈F,t6 i) - (∑ i∈F,Kq i)| =
   |∑ i∈F,(t6 i - Kq i)| :=by
    rw[Yl]
  _ ≤∑ i∈F, |t6 i - Kq i| :=
   YU _ _
  _≤∑ i∈F,error i:=ZP Kp
lemma NA (hOMAStop1:_root_.vX)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aR:∀ p∈S,p.Prime):
  ∃ c C : ℝ, 0<c∧0<C∧
   ∀ᶠ n : ℕ in atTop,
    ∀ (J target Q:ℕ) (τ ell:ℝ),
     target∈fo S b J→
     dO τ n≤ c7 τ ell n→
     c7 τ ell n≤n→
     (∀ a∈(∏ p∈S,p).divisors,
       n/(2*a)+1≤n)→
     (∀ d∈(∏ p∈S,p).divisors,
       n/(4*d)+1≤n)→
     |gN
        S b n J target (aE n) Q τ ell -
       kZ
        S b n J target (aE n) Q τ ell| ≤
       i8
        S b c C n target (aE n) Q τ ell:=by
 classical
 obtain ⟨c,C,hc,hC,ajf⟩:=
  (MJ (hOMAStop1:=hOMAStop1)) S b aR
 refine ⟨c,C,hc,hC,?_⟩
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aR p hp).pos
 filter_upwards [ajf] with n hn
 intro J target Q τ ell eO jZ jO iQ jP
 rw[← G9]
 unfold tM
  kZ
  i8
 apply q8
 intro a ha
 apply q8
 intro d hd
 apply q8
 intro center dK
 have RP:0<a:=
  Za (Zi.mp ha).1 hW
 have RQ:0<d:=
  Za (Zi.mp hd).1 hW
 have oP:=hn J target a d Q τ ell RP RQ
  eO jZ jO (iQ a ha) (jP d hd) center
 calc
  |(∫ α in ZR (0:ℝ) 1∩
       cD (∏ p∈S,p) Q
        (aY (∏ p∈S,p)
          (aE n)) center.val,
       dQ S b n J target a d τ ell α).re -
    (∫ α in ZR (0:ℝ) 1∩
       cD (∏ p∈S,p) Q
        (aY (∏ p∈S,p)
          (aE n)) center.val,
       cQ
        S b n target a d τ ell
        (bU
          (∏ p∈S,p) (aE n) Q center) α+
       eJ
        S b n J target a d τ ell
        (bU
          (∏ p∈S,p) (aE n) Q center) α).re| =
    |((∫ α in ZR (0:ℝ) 1∩
        cD (∏ p∈S,p) Q
         (aY (∏ p∈S,p)
            (aE n)) center.val,
        dQ S b n J target a d τ ell α) -
       (∫ α in ZR (0:ℝ) 1∩
         cD (∏ p∈S,p) Q
          (aY (∏ p∈S,p)
            (aE n)) center.val,
         cQ
          S b n target a d τ ell
          (bU
            (∏ p∈S,p) (aE n) Q center) α+
         eJ
          S b n J target a d τ ell
          (bU
            (∏ p∈S,p) (aE n) Q center) α)).re| :=by
       rw[Vt]
  _ ≤ ‖(∫ α in ZR (0:ℝ) 1∩
        cD (∏ p∈S,p) Q
         (aY (∏ p∈S,p)
            (aE n)) center.val,
        dQ S b n J target a d τ ell α) -
       (∫ α in ZR (0:ℝ) 1∩
         cD (∏ p∈S,p) Q
          (aY (∏ p∈S,p)
            (aE n)) center.val,
         cQ
          S b n target a d τ ell
          (bU
            (∏ p∈S,p) (aE n) Q center) α+
         eJ
          S b n J target a d τ ell
          (bU
            (∏ p∈S,p) (aE n) Q center) α)‖ :=
   Xk _
  _≤_:= oP
lemma oa
  (S:Finset ℕ) (τ ell:ℝ) (n:ℕ)
  (aR:∀ p∈S,p.Prime)
  (hn:0<n)
  (k_:0≤τ) (j3:0≤ell)
  (jG:τ+ell<1):
  dO τ n≤ c7 τ ell n∧
   c7 τ ell n≤n∧
   (∀ a∈(∏ p∈S,p).divisors,
     n/(2*a)+1≤n)∧
   (∀ d∈(∏ p∈S,p).divisors,
     n/(4*d)+1≤n):=by
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aR p hp).pos
 have aoz:(0:ℝ)<n:=by exact_mod_cast hn
 constructor
 · unfold dO c7
   apply X6
   apply W2
   nlinarith
 constructor
 · unfold c7
   have r8:0≤(τ+ell)*(n:ℝ):=by positivity
   have adN:(τ+ell)*(n:ℝ)<n:=by nlinarith
   have Nq:ZU ((τ+ell)*(n:ℝ))<n:=
    (U9 r8).mpr adN
   omega
 constructor
 · intro a ha
   have RP:=Za
    (Zi.mp ha).1 hW
   have bR:1<2*a:=by omega
   have GQ:=Sh hn bR
   omega
 · intro d hd
   have RQ:=Za
    (Zi.mp hd).1 hW
   have bR:1<4*d:=by omega
   have GQ:=Sh hn bR
   omega
lemma Jb (hOMAStop1:_root_.vX)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  ∃ c C : ℝ, 0 <c∧0<C∧
   ∀ᶠ n : ℕ in atTop,
    ∀ (J target:ℕ),target∈fo S b J→
     |gN
       S b n J target (aE n)
       (bZ
              (fun m=>ZU (τ*(m:ℝ))) n) τ ell -
      kZ
       S b n J target (aE n)
       (bZ
              (fun m=>ZU (τ*(m:ℝ))) n) τ ell| ≤
      i8
       S b c C n target (aE n)
       (bZ
              (fun m=>ZU (τ*(m:ℝ))) n) τ ell:=by
 obtain ⟨c,C,hc,hC,akz⟩:=
  (NA (hOMAStop1:=hOMAStop1)) S b aR
 refine ⟨c,C,hc,hC,?_⟩
 filter_upwards [akz,eventually_gt_atTop (0:ℕ)] with n hn gT
 intro J target eO
 obtain ⟨jZ,jO,iQ,jP⟩:=
  oa
   S τ ell n aR gT k_.le j3.le
   (by nlinarith)
 exact hn J target
  (bZ
    (fun m=>ZU (τ*(m:ℝ))) n)
  τ ell eO jZ jO iQ jP
lemma zK
  (S:Finset ℕ) (b:ℕ→ℕ)
  (lower :ℕ→ℕ) (κ c C:ℝ)
  (aR:∀ p∈S,p.Prime)
  (tj:0<κ)
  (jZ:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (hc:0<c) (hC:0≤C):
  ∀ᶠ n : ℕ in atTop,
   ∀ a ∈ (∏ p ∈ S,p).divisors,
    ∀ d ∈ (∏ p ∈ S,p).divisors,
     ∀ (target :ℕ) (τ ell:ℝ),
      c7 τ ell n≤n→
      n/(2*a)+1≤n→
      n/(4*d)+1≤n→
      ∀ center :jd
              (∏ p∈S,p) (aE n),
           (∫ α in ZR (0:ℝ) 1∩
              cD (∏ p∈S,p)
                (bZ lower n)
                (aY (∏ p∈S,p)
                  (aE n)) center.val,
              jf
                S b c C n target a d τ ell
                (bU
                  (∏ p∈S,p) (aE n)
                  (bZ lower n) center) α)/
                  (n:ℝ)^2≤
              (((∏ p∈S,p)*aE n:ℕ):ℝ)^3*
                (qd S κ c C n+
                  m8 κ n):=by
 classical
 filter_upwards
  [Gk
   S aR lower κ tj jZ c C hc hC,
   oO
    lower κ tj jZ (∏ p∈S,p),
   eventually_gt_atTop (0:ℕ)]
   with n hsw aaI hn
 intro a ha d hd target τ ell jO iQ jP center
 let W:ℕ:=∏ p∈S,p
 let P:ℕ:=aE n
 let Q:ℕ:=bZ lower n
 let bT:=bU W P Q center
 let aam:= cE
  S b target a d bT.1
 let B:=kH C κ W
 let decay:=ZV (-c*ZE (n:ℝ)^((1:ℝ)/10))
 let M:ℝ:=(((W*P:ℕ):ℝ))^3
 let bound:ℝ:=
  M *(B*(n:ℝ)^3*(P:ℝ)^3*decay+
   f4 n)
 have ac6:= f5
  W P Q center
 have iJ:=ac6.1
 have Dk:=dG
  W P bT iJ
 have u9:=J4
  S b target a d bT.1 P Dk.1 Dk.2 aR
 have Rd:(aam.card:ℝ)≤M:=by
  dsimp[aam,M,W]
  exact_mod_cast u9
 have hB:0≤B:=by
  dsimp[B,kH,
   lU]
  positivity
 have iE:0≤f4 n:=by
  rw[uZ]
  unfold dW
  positivity
 have EU:
   0 ≤B*(n:ℝ)^3*(P:ℝ)^3*decay+
       f4 n:=by
  dsimp[decay]
  positivity
 rw[ac6.2.2]
 let nF:=ZR (0:ℝ) 1∩
  dL W Q bT.1 bT.2.1 bT.2.2
 let error :ℝ→ℝ:=jf
  S b c C n target a d τ ell bT
 have LZ : ∀ α∈nF,error α≤bound:=by
  intro α oE
  dsimp[error]
  unfold jf
  change
   (∑ bF ∈aam,
     (iW
        c C n (aF S bT.1)
        bF.1 bF.2.1 bF.2.2 a d
        (dO τ n)
        (c7 τ ell n)
        1 (n/(2*a)+1)
        1 (n/(4*d)+1)
        (f9 S bT)
        (α - bY W
          bT.1 bT.2.1 bT.2.2)+
        f4 n))≤bound
  calc
   _ ≤ ∑ akw∈aam,
        (B *(n:ℝ)^3*(P:ℝ)^3*decay+
          f4 n):=by
    apply ZP
    intro bF k5
    exact add_le_add (hsw a ha d hd bT iJ
        bF.1 bF.2.1 bF.2.2
        (dO τ n)
        (c7 τ ell n)
        1 (n/(2*a)+1)
        1 (n/(4*d)+1)
        jO iQ jP
        (f9 S bT)
        α oE.2) (le_refl _)
   _ = (aam.card:ℝ)*
        (B *(n:ℝ)^3*(P:ℝ)^3*decay+
          f4 n):=by
    simp[mul_add]
   _ ≤ M *
        (B *(n:ℝ)^3*(P:ℝ)^3*decay+
          f4 n):=
    mul_le_mul_of_nonneg_right Rd EU
   _=bound:=rfl
 have aat:=vP
  S b c C n target a d τ ell bT
 have aau:MeasurableSet nF:=
  measurableSet_Ioc.inter Ym.measurableSet
 have adR:volume nF< ⊤:=
  (measure_mono Zu).trans_lt measure_Ioc_lt_top
 have O6:IntegrableOn error nF volume:=
  aat.integrableOn_Ioc.mono_set Zu
 have PV :(∫ α in nF,error α)≤
   (volume nF).toReal*bound:=by
  calc
   (∫ α in nF,error α)≤ ∫ _α in nF,bound:=by
       apply setIntegral_mono_on O6
        (integrableOn_const adR.ne) aau
       exact LZ
   _ =_:=by
       rw[setIntegral_const,smul_eq_mul]
       rfl
 have aoA:(1:ℝ)≤(bT.1:ℝ):=by
  exact_mod_cast Dk.1
 have bR:κ≤κ*(bT.1:ℝ):=by nlinarith
 have agq:=aaI bT.1 Dk.1
  bT.2.1 bT.2.2
 rw[Set.inter_comm]at agq
 have Ku:(volume nF).toReal*n≤
   2*(P:ℝ)/κ:=
  agq.trans
   (Ww (by positivity) tj bR)
 have Rg:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
 have ajg:
   0≤dW n/(n:ℝ)^2:=by
  unfold dW
  positivity
 have LQ:
   0 ≤B*(P:ℝ)^3*decay+
       dW n/(n:ℝ)^2:=by
  dsimp[decay]
  positivity
 change (∫ α in nF,error α)/(n:ℝ)^2≤_
 calc
   (∫ α in nF,error α)/(n:ℝ)^2≤
       ((volume nF).toReal*bound)/(n:ℝ)^2:=by
         gcongr
   _ = M * ((volume nF).toReal*n)*
        (B *(P:ℝ)^3*decay+
           dW n/(n:ℝ)^2):=by
        dsimp[bound]
        rw[uZ]
        field_simp
   _ ≤ M * (2*(P:ℝ)/κ)*
        (B *(P:ℝ)^3*decay+
           dW n/(n:ℝ)^2):=by
        gcongr
   _ = M *
        (qd S κ c C n+
           m8 κ n):=by
        dsimp[M,W,P,B,decay]
        unfold qd
           m8
        ring
lemma tO
  (S:Finset ℕ) (b:ℕ→ℕ)
  (lower :ℕ→ℕ) (κ c C:ℝ)
  (aR:∀ p∈S,p.Prime)
  (tj:0<κ)
  (jZ:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (hc:0<c) (hC:0≤C)
  (τ ell:ℝ)
  (k_:0≤τ) (j3:0≤ell)
  (jG:τ+ell<1):
  ∀ᶠ n : ℕ in atTop,∀ target:ℕ,
   i8
     S b c C n target (aE n)
     (bZ lower n) τ ell/
    (n :ℝ)^2≤
     l_ S κ c C n:=by
 classical
 filter_upwards
  [zK
   S b lower κ c C aR tj jZ hc hC,
   eventually_gt_atTop (0:ℕ)] with n iJ hn
 intro target
 obtain ⟨_,jO,iQ,jP⟩:=
  oa
   S τ ell n aR hn k_ j3 jG
 let W:ℕ:=∏ p∈S,p
 let P:ℕ:=aE n
 let lJ:= cV W
  (aY W P)
 let bound:ℝ:=(((W*P:ℕ):ℝ))^3*
  (qd S κ c C n+
    m8 κ n)
 have aaE :
   i8
        S b c C n target P
        (bZ lower n) τ ell/
       (n:ℝ)^2≤
       ∑ a ∈W.divisors,
        ∑ d∈W.divisors,
           ∑ PZ∈lJ.attach,bound:=by
  unfold i8
  simp_rw[Yt]
  apply ZP
  intro a ha
  apply ZP
  intro d hd
  apply ZP
  intro center dK
  exact iJ a ha d hd target τ ell jO
   (iQ a ha) (jP d hd) center
 calc
  i8
        S b c C n target P
        (bZ lower n) τ ell/
       (n:ℝ)^2≤
       ∑ a ∈W.divisors,
        ∑ d∈W.divisors,
           ∑ PZ∈lJ.attach,bound:=aaE
  _ =l_ S κ c C n:=by
   unfold l_
   dsimp[W,P,lJ,bound]
   simp
   ring
lemma x7
  (S:Finset ℕ) (b:ℕ→ℕ)
  (lower :ℕ→ℕ) (κ c C:ℝ)
  (aR:∀ p∈S,p.Prime)
  (tj:0<κ)
  (jZ:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (hc:0<c) (hC:0≤C)
  (target:ℕ) (τ ell:ℝ)
  (k_:0≤τ) (j3:0≤ell)
  (jG:τ+ell<1):
  Tendsto
   (fun n :ℕ=>
    i8
     S b c C n target (aE n)
     (bZ lower n) τ ell/
         (n:ℝ)^2)
   atTop (nhds 0):=by
 apply Zq
 · exact Eventually.of_forall fun n=>
    div_nonneg
     (Jy
       S b c C hC n target (aE n)
       (bZ lower n) τ ell)
     (Yb _)
 · filter_upwards
    [tO
     S b lower κ c C aR tj jZ hc hC
     τ ell k_ j3 jG] with n hn
   exact hn target
 · exact DQ
    S κ c C tj hc hC
lemma zL
  (S:Finset ℕ) (b:ℕ→ℕ)
  (c C:ℝ) (target:ℕ) (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime)
  (hc:0<c) (hC:0≤C)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n : ℕ=>
    i8
     S b c C n target (aE n)
     (bZ
         (fun m=>ZU (τ*(m:ℝ))) n) τ ell/
           (n:ℝ)^2)
   atTop (nhds 0):=by
 exact x7
  S b (fun m=>ZU (τ*(m:ℝ))) (τ/2) c C
  aR (by positivity)
  (lA τ k_)
  hc hC target τ ell k_.le j3.le (by nlinarith)
lemma y7 (hOMAStop1:_root_.vX)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (J target:ℕ) (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime)
  (eO:target∈fo S b J)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n : ℕ=>
    |gN
         S b n J target (aE n)
         (bZ
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell -
     kZ
         S b n J target (aE n)
         (bZ
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell| /
           (n:ℝ)^2)
   atTop (nhds 0):=by
 obtain ⟨c,C,hc,hC,Kp⟩:=
  (Jb (hOMAStop1:=hOMAStop1))
    S b τ ell aR k_ j3 jG
 apply Zq
 · exact Eventually.of_forall fun n=>
    div_nonneg (abs_nonneg _) (Yb _)
 · filter_upwards [Kp] with n hn
   exact div_le_div_of_nonneg_right
    (hn J target eO) (Yb _)
 · exact zL
    S b c C target τ ell aR hc hC.le k_ j3 jG
end Erdos689
end
section
open Finset
namespace Erdos689
lemma jY
  (aV bD:ℕ) (bT:fO)
  (iJ:bT∈aY aV bD):
  YK bT.2.1 bT.1=1:=by
 classical
 obtain ⟨u,hu,rfl⟩:=Ze.mp iJ
 obtain ⟨LI,aeK⟩:=ZH.mp hu
 obtain ⟨k6,pJ⟩:=ZH.mp LI
 have La:=(ZB.mp k6).2
 simpa[WQ,mul_comm] using La
lemma rT
  (aD:ℕ) (aP:ℤ)
  (bR:0<aD)
  (fG:YK aP aD =1):
  ∃ reduced:ℕ,∃ lift:ℤ,
   reduced<aD ∧ZD reduced aD ∧
    aP=(reduced:ℤ)+lift *(aD:ℤ):=by
 have agr :(0:ℤ)<aD:=by exact_mod_cast bR
 have r8:0≤aP % (aD:ℤ):=
  V9 aP agr.ne'
 have ac7:aP % (aD:ℤ)<aD:=
  VS aP agr
 let reduced:=(aP % (aD:ℤ)).toNat
 have oZ:(reduced:ℤ)=aP % (aD:ℤ):=by
  exact VA r8
 have La:reduced<aD:=by
  have aif:(reduced:ℤ)<aD:=by
   rwa[oZ]
  exact_mod_cast aif
 have cI:ZD reduced aD:=by
  change ZQ reduced aD =1
  have aeM:YK (aP % (aD:ℤ))
    (aD:ℤ)=1:=by
   rw[Int.gcd_emod]
   exact fG
  rw[← oZ,WZ]at aeM
  exact aeM
 refine ⟨reduced,aP/(aD:ℤ),
  La,cI,?_⟩
 rw[oZ]
 have GQ:=Wm aP (aD:ℤ)
 calc
  aP = aP % (aD:ℤ)+
   (aD:ℤ)*(aP/(aD:ℤ)):=GQ.symm
  _=_:=by ring
lemma FJ
  (S:Finset ℕ) (aD:ℕ)
  (aR:∀ p∈S,p.Prime):
  ZD
    (aD /ZQ aD (∏ p∈S,p))
    (∏ p∈S,p)↔
   ∀ p∈S,¬ p^2∣aD:=by
 let W:=∏ p∈S,p
 let G:=ZQ aD W
 have o_:G∣aD:=Xz aD W
 have vk:G*(aD /G)=aD:=
  Zb o_
 have Ac:Squarefree G:=
  XG
   (Vi aD W)
   (Sieve.qH S aR)
 constructor
 · intro cI p hp aa6
   have iE:=aR p hp
   have QN:p∣W:=
    Z6 (fun s:ℕ=>s) hp
   have abz:¬ p∣aD /G:=by
    have Mv:= cI.coprime_dvd_right QN
    exact iE.coprime_iff_not_dvd.mp Mv.symm
   have aeu:ZD p (aD /G):=
    iE.coprime_iff_not_dvd.mpr abz
   have aev:ZD (p^2) (aD /G):=
    aeu.pow_left 2
   have akA:p^2∣G:=by
    apply aev.dvd_of_dvd_mul_right
    simpa[vk] using aa6
   apply (VK.mp Ac) p iE
   simpa[pow_two] using akA
 · intro hno
   by_contra hnot
   obtain ⟨p,hp,aa7,QN⟩:=
    VN.mp hnot
   change p∣aD /G at aa7
   have oz:p∈S:=
    rW hp aR QN
   have Nu:p∣aD:=
    dvd_trans aa7 (VQ o_)
   have hpG:p∣G:=TP Nu QN
   apply hno p oz
   have jV:=mul_dvd_mul hpG aa7
   simpa[pow_two,vk] using jV
lemma x8
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD p:ℕ)
  (τ ell α:ℝ) (bT:fO)
  (aR:∀ s∈S,s.Prime)
  (iJ:bT∈aY
   (∏ s∈S,s) bD)
  (oz:p∈S)
  (qy:p^2∣bT.1):
  cQ
   S b n target a d τ ell bT α=0:=by
 have bR:=
  (dG
    (∏ s∈S,s) bD bT iJ).1
 have cI:=jY
  (∏ s∈S,s) bD bT iJ
 obtain ⟨reduced,lift,ac7,La,A3⟩:=
  rT
   bT.1 bT.2.1 bR cI
 let L:=aF S bT.1
 have o_:bT.1∣L:=
  (d6 S bT.1).1
 have vk:bT.1*(L/bT.1)=L:=
  Zb o_
 have ahq:
   (bT.1:ℤ)*((L/bT.1:ℕ):ℤ)=(L:ℤ):=by
  exact_mod_cast vk
 have lW :
   f9 S bT=
    gO
     S bT.1 reduced bT.2.2 lift:=by
  unfold f9
   gO
  rw[A3, ← ahq]
  ring
 unfold cQ
 rw[lW]
 exact y6
  S b n bT.1 p reduced target a d bT.2.2 lift
   τ ell
   (α - bY (∏ s∈S,s)
     bT.1 bT.2.1 bT.2.2)
   aR bR oz qy La
def jo
  (aV aD aP eo:ℕ):ℕ:=
 (aP*aV+eo*aD) %
   (aD *aV)
lemma J7
  (aV aD aP oK eo o9:ℕ)
  (cI:ZD aD aV)
  (fG:aP<aD)
  (Lh:oK<aD)
  (Km:eo<aV)
  (af0:o9<aV)
  (nW :
    jo
      aV aD aP eo=
     jo
      aV aD oK o9):
  aP= oK∧eo= o9:=by
 have abG:aD ∣aD *aV:=
  dvd_mul_right aD aV
 have adS:aV∣aD *aV:=by
  exact WD aV aD
 have aew:
   (aP*aV) % aD =
     (oK*aV) % aD:=by
  have h:= congrArg (fun k:ℕ=>k % aD) nW
  simpa[jo,
   YI _ abG,
   XK,Yj] using h
 have aex:
   (eo*aD) % aV=
     (o9*aD) % aV:=by
  have h:= congrArg (fun k:ℕ=>k % aV) nW
  simpa[jo,
   YI _ adS,
   XK,Yj] using h
 have afi:aP= oK:=by
  have afj:aP*aV ≡
   oK*aV [MOD aD]:=aew
  exact (Wv
   cI.gcd_eq_one afj).eq_of_lt_of_lt
    fG Lh
 have afk:eo= o9:=by
  have afj:eo*aD ≡
   o9*aD [MOD aV]:=aex
  exact (Wv
   cI.symm.gcd_eq_one afj).eq_of_lt_of_lt
    Km af0
 exact ⟨afi,afk⟩
lemma Lj
  (aV aD:ℕ) (aP eo:ℤ)
  (aR:0<aV) (bR:0<aD)
  (fG:YK aP aD =1)
  (cI:ZD
   (aD /ZQ aD aV) aV):
  ∃ nV Je :ℤ,
   Int.gcd nV
     (aD /ZQ aD aV)=1∧
    bY aV aD aP eo=
     bY aV
      (aD /ZQ aD aV)
      nV Je:=by
 let G:=ZQ aD aV
 let r :=aD /G
 let s:=aV/G
 have ac8:0<G:=U5 aV bR
 have am0:0< r :=
  Xl (YS bR
   (Xz aD aV)) ac8
 have am1:0<s:=
  Xl (YS aR
   (Vi aD aV)) ac8
 have ac9:G*r=aD:=
  Zb (Xz aD aV)
 have OV:G*s=aV:=
  Zb (Vi aD aV)
 let x:=Tj r aV
 let y:=Tk r aV
 have Mx:(r :ℤ)*x+(aV:ℤ)*y=1:=by
  have BU:=SN r aV
  rw[cI.gcd_eq_one]at BU
  simpa[x,y] using BU.symm
 let nV:ℤ:=aP*(s:ℤ)*y
 let Je:ℤ:=eo - aP*(s:ℤ)*x
 have Lk:(aV:ℤ)=(G:ℤ)*(s:ℤ):=by
  exact_mod_cast OV.symm
 have Bn:aP=
   (G :ℤ)*nV+
    (r :ℤ)*(aP*x):=by
  rw[Lk]at Mx
  calc
   aP=aP*1:=by ring
   _ =aP*
    ((r :ℤ)*x+(G:ℤ)*(s:ℤ)*y):=by rw[Mx]
   _=_:=by dsimp[nV]; ring
 have v8:YK aP (r :ℤ)=1:=by
  have MW:YK aP ((G*r :ℕ):ℤ)=1:=by
   rw[ac9]
   exact fG
  exact Int.gcd_eq_one_of_gcd_mul_right_eq_one_right MW
 have af2:YK nV (r :ℤ)=1:=by
  let K:=YK nV (r :ℤ)
  have akB:(K:ℤ)∣nV:=
   SO nV (r :ℤ)
  have afl:(K:ℤ)∣(r :ℤ):=
   SI nV (r :ℤ)
  have af3:(K:ℤ)∣aP:=by
   rw[Bn]
   exact dvd_add (dvd_mul_of_dvd_right akB (G:ℤ))
    (XV afl (aP*x))
  have am2:(K:ℤ)∣(1:ℤ):=by
   simpa[v8] using
    (Int.dvd_coe_gcd af3 afl)
  have ajh:K∣1:=by
   exact_mod_cast am2
  exact Nat.dvd_one.mp ajh
 refine ⟨nV,Je,af2,?_⟩
 have aji:(aD:ℝ)=(G:ℝ)*(r :ℝ):=by
  exact_mod_cast ac9.symm
 have Mz:(aV:ℝ)=(G:ℝ)*(s:ℝ):=by
  exact_mod_cast OV.symm
 have ab9:
   (r :ℝ)*(x:ℝ)+(aV:ℝ)*(y:ℝ)=1:=by
  exact_mod_cast Mx
 rw[Mz]at ab9
 change bY aV aD aP eo=
  bY aV r nV Je
 unfold bY
 dsimp[nV,Je]
 push_cast
 rw[aji,Mz]
 field_simp
 linear_combination -(aP:ℝ)*(s:ℝ)*ab9
lemma tB
  (aV aD:ℕ) (aP eo:ℤ)
  (aR:0<aV) (bR:0<aD)
  (fG:YK aP aD =1):
  ∃ lG : ℤ,∃ j9:ℕ,
   j9 < aV∧
    YK lG aD =1∧
    bY aV aD aP eo=
     bY aV aD
      lG (j9:ℤ):=by
 have Lk:(0:ℤ)<aV:=by exact_mod_cast aR
 let j9:=(eo % (aV:ℤ)).toNat
 let pN:=eo/(aV:ℤ)
 have r8:0≤eo % (aV:ℤ):=
  V9 eo Lk.ne'
 have MA:(j9:ℤ)=
   eo % (aV:ℤ):=
  VA r8
 have KO:j9<aV:=by
  have oP:(j9:ℤ)<aV:=by
   rw[MA]
   exact VS eo Lk
  exact_mod_cast oP
 have Jg:eo=
   (j9:ℤ)+(aV:ℤ)*pN:=by
  rw[MA]
  exact (Wm eo (aV:ℤ)).symm
 let lG:=aP - pN*(aD:ℤ)
 have Ee:
   YK lG aD =1:=by
  change YK (aP - pN*(aD:ℤ))
   (aD:ℤ)=1
  rw [show aP - pN*(aD:ℤ)=
   aP+(aD:ℤ)*(-pN) by ring,
   WQ]
  exact fG
 refine ⟨lG,j9,
  KO,Ee,?_⟩
 have QZ:(eo:ℝ)=
   (j9:ℝ)+
    (aV:ℝ)*(pN:ℝ):=by
  exact_mod_cast Jg
 unfold bY
 dsimp[lG]
 push_cast
 rw[QZ]
 field_simp
 ring
lemma tQ
  (aV bD aD:ℕ)
  (aP:ℤ) (eo:ℕ)
  (aR:0<aV) (bR:0<aD)
  (dM:aD ≤bD) (Km:eo<aV)
  (fG:YK aP aD =1)
  (s5:0≤bY
   aV aD aP (eo:ℤ))
  (vG:bY
   aV aD aP (eo:ℤ)≤1):
  (aD,aP,(eo:ℤ))∈
    aY aV bD:=by
 have Mz:(0:ℝ)<aV:=by exact_mod_cast aR
 have Dh:(0:ℝ)<aD:=by
  exact_mod_cast bR
 have QZ:(eo:ℝ)<aV:=by
  exact_mod_cast Km
 have P7:
   0≤(eo:ℝ)/ aV:=
  div_nonneg (Yc eo) Mz.le
 have akC:(eo:ℝ)/ aV<1:=
  (Ve Mz).mpr QZ
 change 0≤(aP:ℝ)/ aD -
  (eo:ℝ)/ aV at s5
 change (aP:ℝ)/ aD -
  (eo:ℝ)/ aV≤1 at vG
 have adt:
  0≤(aP:ℝ)/ aD:=by linarith
 have af4:
  (aP:ℝ)/ aD <2:=by linarith
 have aoB:((aP:ℝ)/ aD)*
   (aD:ℝ)=aP:=
  div_mul_cancel₀ (aP:ℝ) Dh.ne'
 have RU:(0:ℝ)≤aP:=by
  nlinarith
 have abH:
   (aP:ℝ)<2*(aD:ℝ):=by
  nlinarith
 have ags:(0:ℤ)≤aP:=by
  exact_mod_cast RU
 have akD:aP<2*(aD:ℤ):=by
  exact_mod_cast abH
 have k6:(aD,aP)∈
   GoldbachChain.nJ bD:=by
  unfold GoldbachChain.nJ
  apply ZB.mpr
  refine ⟨ZH.mpr ⟨?_,?_⟩,fG⟩
  · exact ZK.mpr ⟨bR,dM⟩
  · apply ZK.mpr
    constructor
    · omega
    · omega
 unfold aY
 apply Ze.mpr
 refine ⟨(((aD,aP),eo),(0:ℤ)),?_,?_⟩
 · apply ZH.mpr
   refine ⟨ZH.mpr
    ⟨k6,ZI.mpr Km⟩,?_⟩
   exact ZK.mpr ⟨by omega,by omega⟩
 · simp
lemma Dl
  (aV bD:ℕ) (bT:fO)
  (aR:0<aV)
  (iJ:bT∈aY aV bD)
  (cI:ZD
   (bT.1/ZQ bT.1 aV) aV)
  (s5:0≤bY
   aV bT.1 bT.2.1 bT.2.2)
  (vG:bY
   aV bT.1 bT.2.1 bT.2.2≤1):
  ∃ pI ∈ aY aV bD,
   pI.1 = bT.1/ZQ bT.1 aV∧
    ZD pI.1 aV∧
    bY aV
      pI.1 pI.2.1 pI.2.2=
     bY aV
      bT.1 bT.2.1 bT.2.2:=by
 obtain ⟨bR,dM⟩:=
  dG
   aV bD bT iJ
 have fG:=jY
  aV bD bT iJ
 let y8:=bT.1/ZQ bT.1 aV
 have S8:0<y8:=by
  apply Xl
  · exact YS bR
     (Xz bT.1 aV)
  · exact U5 aV bR
 have adT:y8≤bD:=
  le_trans (XT bT.1
   (ZQ bT.1 aV)) dM
 obtain ⟨aP,eo,Lh,Py⟩:=
  Lj
   aV bT.1 bT.2.1 bT.2.2
   aR bR fG cI
 obtain ⟨lG,j9,
   PN,Ee,O2⟩:=
  tB
   aV y8 aP eo
   aR S8 Lh
 have S9 :
   bY aV y8
    lG (j9:ℤ)=
    bY aV
     bT.1 bT.2.1 bT.2.2:=by
  exact (Py.trans O2).symm
 refine ⟨(y8,lG,
  (j9:ℤ)),?_,rfl,cI,S9⟩
 apply tQ
  aV bD y8 lG
  j9 aR S8 adT
  PN Ee
 · rw[S9]
   exact s5
 · rw[S9]
   exact vG
end Erdos689
end
section
open Finset
namespace Erdos689
lemma CR
  (aV aD kP:ℕ)
  (aP eo oK o9:ℤ)
  (aR:0<aV)
  (bR:0<aD)
  (Kh:0<kP)
  (fG:YK aP aD =1)
  (dK : bY aV
   aD aP eo=
    bY aV
     kP oK o9):
  aD ∣aV*kP:=by
 have Mz:(0:ℝ)<aV:=by exact_mod_cast aR
 have Dh:(0:ℝ)<aD:=by
  exact_mod_cast bR
 have aiD:(0:ℝ)<kP:=by
  exact_mod_cast Kh
 have aey:
   (aP:ℝ)*aV*kP -
    (oK:ℝ)*aV*aD =
   ((eo - o9:ℤ):ℝ)*
     aD *kP:=by
  unfold bY at dK
  push_cast
  field_simp at dK
  linear_combination dK
 have BU:
   aP *(aV:ℤ)*(kP:ℤ) -
    oK*(aV:ℤ)*(aD:ℤ)=
   (eo - o9)*
     (aD:ℤ)*(kP:ℤ):=by
  exact_mod_cast aey
 have ac_:
   (aD:ℤ)∣
    aP*(aV:ℤ)*(kP:ℤ):=by
  refine ⟨oK*(aV:ℤ)+
   (eo - o9)*(kP:ℤ),?_⟩
  linear_combination BU
 have LL:
   YK (aD:ℤ) aP=1:=by
  rw[Int.gcd_comm]
  exact fG
 have ada:
   (aD:ℤ)∣
    (aV:ℤ)*(kP:ℤ):=by
  apply Int.dvd_of_dvd_mul_left_of_gcd_one
   (a:=(aD:ℤ))
   (b:=(aV:ℤ)*(kP:ℤ))
   (c:=aP) ?_ LL
  simpa[mul_comm,Sj,X7] using ac_
 exact Xm.mp (by simpa using ada)
lemma nI
  (aV aD kP:ℕ)
  (aP eo oK o9:ℤ)
  (aR:0<aV)
  (bR:0<aD)
  (Kh:0<kP)
  (fG:YK aP aD =1)
  (cI:ZD aD aV)
  (dK : bY aV
   aD aP eo=
    bY aV
     kP oK o9):
  aD ∣kP:=by
 exact cI.dvd_of_dvd_mul_left
  (CR
    aV aD kP
    aP eo oK o9
    aR bR Kh fG dK)
lemma zX
  (aV aD kP:ℕ)
  (aP eo oK o9:ℤ)
  (aR:0<aV)
  (bR:0<aD)
  (Kh:0<kP)
  (fG:YK aP aD =1)
  (Lh:YK oK kP=1)
  (cI:ZD aD aV)
  (abI:ZD kP aV)
  (dK : bY aV
   aD aP eo=
    bY aV
     kP oK o9):
  aD =kP:=by
 apply Nat.dvd_antisymm
 · exact nI
    aV aD kP
    aP eo oK o9
    aR bR Kh fG cI dK
 · exact nI
    aV kP aD
    oK o9 aP eo
    aR Kh bR Lh abI
    dK.symm
lemma Ez
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD:ℕ) (τ ell:ℝ)
  (bT:fO)
  (aR:∀ p∈S,p.Prime)
  (iJ:bT∈aY
   (∏ p∈S,p) bD)
  (s5:0≤bY
   (∏ p∈S,p) bT.1 bT.2.1 bT.2.2)
  (vG:bY
   (∏ p∈S,p) bT.1 bT.2.1 bT.2.2≤1):
  (∃ p ∈ S,p^2∣bT.1∧
    ∀ α:ℝ,cQ
     S b n target a d τ ell bT α=0)∨
    (∃ pI ∈aY
       (∏ p∈S,p) bD,
      pI.1=
       bT.1/ZQ bT.1 (∏ p∈S,p)∧
      ZD pI.1 (∏ p∈S,p)∧
      bY (∏ p∈S,p)
        pI.1 pI.2.1 pI.2.2=
       bY (∏ p∈S,p)
        bT.1 bT.2.1 bT.2.2):=by
 classical
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 by_cases cI:ZD
  (bT.1/ZQ bT.1 W) W
 · exact Or.inr
    (Dl
      W bD bT hW iJ cI s5 vG)
 · have hnot:¬ ∀ p∈S,¬ p^2∣bT.1:=by
    intro ahr
    exact cI
     ((FJ
       S bT.1 aR).mpr ahr)
   push Not at hnot
   obtain ⟨p,hp,aa6⟩:=hnot
   refine Or.inl ⟨p,hp,aa6,?_⟩
   intro α
   exact x8
    S b n target a d bD p τ ell α bT
    aR iJ hp aa6
end Erdos689
end
section
open Filter Finset
open scoped Topology
namespace Erdos689
def g5
  (b8 bD:ℕ):ℝ:=
 ∑ aD∈ZM 1 bD,
  aW b8 aD
def j6
  (b8 bD:ℕ):ℝ:=
 g5 b8 bD +
  g5 b8 (bD /2)
lemma p7:
  Tendsto (fun bD:ℕ=>bD /2) atTop atTop:=by
 apply tendsto_atTop.2
 intro bound
 filter_upwards [eventually_ge_atTop (2*bound)] with bD dM
 exact (Zt (by norm_num:0< (2:ℕ))).mpr
  (by omega)
lemma Nc
  (b8:ℕ):
  Tendsto
   (fun bD:ℕ=>
    g5 b8 (bD /2))
   atTop
   (nhds (∑' aD:ℕ,
     aW b8 aD)):=by
 exact
  (lT
    b8).comp p7
lemma CX
  (b8:ℕ):
  Tendsto
   (fun bD:ℕ=>
    j6 b8 bD -
     2*g5 b8 bD)
   atTop (nhds 0):=by
 have MW:=
  lT
   b8
 have Kw:=Nc b8
 have Pe:=Kw.sub MW
 convert Pe using 1
 · ext bD
   unfold j6
    g5
   ring
 · simp
lemma y9
  (b8:ℕ):
  Tendsto
   (fun n :ℕ=>
    j6 b8
         (aE n) -
     2 *g5 b8
         (aE n))
   atTop (nhds 0):=by
 exact
  (CX b8).comp
    g9
lemma ME
  (aD b7:ℕ)
  (bR:0<aD):
  i7 aD (-(b7:ℤ))=
   i7 aD (b7:ℤ):=by
 unfold i7
 rw [GoldbachChain.MinorArc.LV
  (-(b7:ℤ)) aD bR,
  GoldbachChain.MinorArc.LV
    (b7:ℤ) aD bR]
 simp
lemma Nd
  (outside d aP:ℕ)
  (f8:0<outside)
  (vh:ZD 2 outside)
  (sL:ZD outside (2*d))
  (fG:ZD aP (2* outside)):
  i7
    (2* outside) (-(2*d*aP:ℕ):ℤ)=
   (ZF outside:ℂ):=by
 let b7:=2*d*aP
 have f7:0<2* outside:=by omega
 have adb:outside∣2* outside:=by
  exact WD outside 2
 have ab2:ZD aP outside:=
  fG.coprime_dvd_right adb
 have ab3:ZD b7 outside:=by
  dsimp[b7]
  exact sL.symm.mul_left ab2
 have aez:2∣b7:=by
  dsimp[b7]
  exact XV (dvd_mul_right 2 d) aP
 rw [ME
  (2* outside) b7 f7]
 have an_ :
   i7 (2* outside) (b7:ℤ)=
    GoldbachChain.MajorArcMainTerm.O3
     (2* outside) b7:=by
  rfl
 rw [an_,
  GoldbachChain.MajorArcMainTerm.Ov
   (2* outside) b7 f7,
  GoldbachChain.MajorArcMainTerm.aiK
   b7 2 outside vh,
  GoldbachChain.MajorArcMainTerm.agJ
   2 b7 YG,
  if_pos aez]
 norm_num
 have Ao :
   (GoldbachChain.MajorArcMainTerm.KX
     outside b7:ℂ)=
      (ZF outside:ℂ):=by
  rw [← GoldbachChain.MajorArcMainTerm.Ov
   outside b7 f8]
  change
   i7 outside (b7:ℤ)=
    (ZF outside:ℂ)
  exact kB
   outside (b7:ℤ) f8
    (l9
        b7 outside ab3)
 exact_mod_cast Ao
lemma ML
  (outside a d aP:ℕ)
  (f8:0<outside)
  (vh:ZD 2 outside)
  (aa8:ZD a 2)
  (sL:ZD outside (2*a*d))
  (fG:ZD aP (2* outside)):
  dY
    (2* outside) a d aP=
   (ZF outside:ℂ)^3:=by
 have f7:0<2* outside:=by omega
 have aii:ZD a outside:=by
  apply sL.symm.coprime_dvd_left
  refine ⟨2*d,?_⟩
  ring
 have bR:ZD a (2* outside):=
  (Zj).mpr ⟨aa8,aii⟩
 have iQ:ZD (a*aP) (2* outside):=
  bR.mul_left fG
 have S6:ZD outside (2*d):=by
  apply sL.coprime_dvd_right
  refine ⟨a,?_⟩
  ring
 unfold dY
 rw [kB
   (2 * outside) (aP:ℤ) f7
     (l9
       aP (2* outside) fG),
  kB
   (2 * outside) ((a*aP:ℕ):ℤ) f7
     (l9
       (a*aP) (2* outside) iQ),
  Nd
   outside d aP f8 vh S6 fG,
  Y5.2 vh,
  XE YG]
 push_cast
 ring
lemma KQ
  (outside a d:ℕ)
  (f8:0<outside)
  (vh:ZD 2 outside)
  (aa8:ZD a 2)
  (sL:ZD outside (2*a*d)):
  (∑ aP∈(ZC (2* outside)).filter
     (fun aP=>ZQ aP (2* outside)=1),
    dY
     (2* outside) a d aP)=
    (ZT outside:ℂ)*
     (ZF outside:ℂ)^3:=by
 calc
  (∑ aP ∈ (ZC (2* outside)).filter
     (fun aP=>ZQ aP (2* outside)=1),
    dY
     (2* outside) a d aP)=
    ∑ am3 ∈ (ZC (2* outside)).filter
      (fun aP=>ZQ aP (2* outside)=1),
     (ArithmeticFunction.moebius outside:ℂ)^3:=by
      apply ZG rfl
      intro aP fG
      exact ML
       outside a d aP f8 vh aa8 sL
        (ZB.mp fG).2
  _=(Nat.totient (2* outside):ℂ)*
    (ZF outside:ℂ)^3:=by
    rw [YQ,XB,
     wO]
  _= (ZT outside:ℂ)*
    (ZF outside:ℂ)^3:=by
    rw[UK vh.odd_of_left]
lemma ED
  (outside a d:ℕ)
  (f8:0<outside)
  (vh:ZD 2 outside)
  (aa8:ZD a 2)
  (sL:ZD outside (2*a*d)):
  (∑ aP ∈(ZC (2* outside)).filter
     (fun aP=>ZQ aP (2* outside)=1),
    dY
     (2 * outside) a d aP)/
       (ZT (2* outside):ℂ)^3=
     (ZF outside:ℂ)/
       (ZT outside:ℂ)^2:=by
 rw [KQ
  outside a d f8 vh aa8 sL,
  DZ outside,
  UK vh.odd_of_left]
 have QW:(ZT outside:ℂ)≠0:=by
  exact_mod_cast (Y9.mpr f8).ne'
 field_simp
lemma Ph
  (outside value:ℕ) (b7:ℤ)
  (f8:0<outside):
  GoldbachChain.e (((b7:ℝ)*value)/outside)=
   GoldbachChain.e
    (((b7:ℝ)*((value % outside:ℕ):ℝ))/outside):=by
 have alJ:(outside:ℝ)≠0:=by
  exact_mod_cast f8.ne'
 have GQ:
   (value:ℝ)=((value % outside:ℕ):ℝ)+
    (outside:ℝ)*((value/outside:ℕ):ℝ):=by
  exact_mod_cast (WB value outside).symm
 have aaF :
   (((b7:ℝ)*value)/outside)=
     (((b7:ℝ)*((value % outside:ℕ):ℝ))/outside)+
       ((b7*((value/outside:ℕ):ℤ):ℤ):ℝ):=by
  rw[GQ]
  simp only[Xh,Zw]
  field_simp
 rw [aaF, ← GoldbachChain.LH,
  GoldbachChain.MinorArc.aaM,mul_one]
lemma FK
  (aV outside Dm:ℕ)
  (b7:ℤ)
  (aR:0<aV)
  (f8:0<outside)
  (cI:ZD aV outside)
  (jI:Dm<aV)
  (qA:ZD Dm aV):
  (∑ value ∈(ZC (aV* outside)).filter
     (fun value=>
       value % aV=Dm∧
        ZD value (aV* outside)),
    GoldbachChain.e (((b7:ℝ)*value)/outside))=
    i7 outside b7:=by
 classical
 unfold i7
 apply Wi (fun value _=>value % outside)
 · intro value Pa
   obtain ⟨_,_,ahs⟩:=ZB.mp Pa
   apply ZB.mpr
   refine ⟨ZI.mpr (Yh value f8),?_⟩
   have ade:ZD value outside:=
    (Zj.mp ahs).2
   have pD:ZD (value % outside) outside:=
    (Zn value outside).mpr ade
   exact pD
 · intro x hx y hy nW
   obtain ⟨akE,aij,_⟩:=ZB.mp hx
   obtain ⟨akF,aik,_⟩:=ZB.mp hy
   have aht:Yx aV x y:=by
    change x % aV=y % aV
    exact aij.trans aik.symm
   have ahu:Yx outside x y:=by
    exact nW
   have jV:=
    (Nat.modEq_and_modEq_iff_modEq_mul cI).mp
      ⟨aht,ahu⟩
   have alK:=ZI.mp akE
   have alL:=ZI.mp akF
   change x % (aV* outside)=y % (aV* outside) at jV
   simpa[Zo alK,Zo alL] using jV
 · intro residue adf
   obtain ⟨Ry,afm⟩:=
    ZB.mp adf
   let lift:=Nat.chineseRemainder cI Dm residue
   have ail:(lift:ℕ)<aV* outside:=
    Nat.chineseRemainder_lt_mul cI Dm residue
     aR.ne' f8.ne'
   have abJ:(lift:ℕ) % aV=Dm:=by
    have h:=lift.property.1
    change (lift:ℕ) % aV=Dm % aV at h
    simpa[Zo jI] using h
   have afn:residue<outside:=
    ZI.mp Ry
   have abK:(lift:ℕ) % outside=residue:=by
    have h:=lift.property.2
    change (lift:ℕ) % outside=residue % outside at h
    simpa[Zo afn] using h
   have acu:ZD (lift:ℕ) aV:=by
    apply (Zn (lift:ℕ) aV).mp
    simpa[abJ] using qA
   have acv:ZD (lift:ℕ) outside:=by
    apply (Zn (lift:ℕ) outside).mp
    rw[abK]
    exact afm
   refine ⟨lift,ZB.mpr
    ⟨ZI.mpr ail,abJ,
     (Zj).mpr
         ⟨acu,acv⟩⟩,?_⟩
   exact abK
 · intro value Pa
   exact Ph
    outside value b7 f8
def jS
  (aV outside residue:ℕ):Finset ℕ:=
 (ZC (aV* outside)).filter fun value=>
   value % aV=residue∧ZD value (aV* outside)
lemma rJ
  (aV outside residue:ℕ) (b7:ℤ)
  (aR:0<aV) (f8:0<outside)
  (cI:ZD aV outside)
  (jI:residue<aV)
  (qA:ZD residue aV):
  (∑ value∈jS
     aV outside residue,
    GoldbachChain.e (((b7:ℝ)*value)/outside))=
    i7 outside b7:=by
 exact FK
  aV outside residue b7 aR f8
   cI jI qA
def g8
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD:ℕ):Finset (ℕ×ℕ×ℕ):=
 (cE
   S b target a d aD).filter fun bF=>
    (a *bF.2.1+bF.1) % (∏ p∈S,p)=
      (2*d*bF.2.2) % (∏ p∈S,p)
lemma n5
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD:ℕ)
  (bF:ℕ×ℕ×ℕ):
  bF ∈ g8
    S b target a d aD↔
   bF.1 <aF S aD ∧
    bF.2.1<aF S aD ∧
    bF.2.2<aF S aD ∧
    bF.1 % (∏ p∈S,p)=target∧
    ZD bF.1
     (aF S aD)∧
    ZD bF.2.1
     (aF S aD)∧
    ZD bF.2.2
     (aF S aD)∧
    e6 S b (2*(a*bF.2.1))=0∧
    e6 S b (2*(2*d*bF.2.2))=0∧
    (a *bF.2.1+bF.1) % (∏ p∈S,p)=
      (2*d*bF.2.2) % (∏ p∈S,p):=by
 simp[g8,
  cE,
  iw,
  kd,and_assoc]
lemma rV
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD:ℕ)
  (bF:ℕ×ℕ×ℕ)
  (aR:∀ p∈S,p.Prime)
  (k5:bF∈g8
   S b target a d aD):
  (bF.1 % (∏ p∈S,p),
    bF.2.1 % (∏ p∈S,p),
    bF.2.2 % (∏ p∈S,p))∈
     eW S b target a d:=by
 let W:=∏ p∈S,p
 let L:=aF S aD
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 have acw:W∣L:=
  (d6 S aD).2
 obtain ⟨nO,iQ,jP,eO,
  oG,mO,lQ,
  af5, afo,s4⟩:=
   (n5
     S b target a d aD bF).mp k5
 apply (jK
  S b target a d _).mpr
 refine ⟨Yh _ hW,Yh _ hW,Yh _ hW,
  ?_,?_,?_,?_,?_,?_,?_⟩
 · simpa using eO
 · exact (Zn bF.1 W).mpr
    (oG.coprime_dvd_right acw)
 · exact (Zn bF.2.1 W).mpr
    (mO.coprime_dvd_right acw)
 · exact (Zn bF.2.2 W).mpr
    (lQ.coprime_dvd_right acw)
 · rw[lC
   S b (2*(a*(bF.2.1 % W)))
    (2*(a*bF.2.1)) (by simp[W,Yj])]
   exact af5
 · rw[lC
   S b (2*(2*d*(bF.2.2 % W)))
    (2*(2*d*bF.2.2)) (by simp[W,Yj])]
   exact afo
 · simpa[XK,Yj] using s4
lemma FL
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d outside:ℕ)
  (g4:ℕ×ℕ×ℕ)
  (ad7:∀ p∈S,p.Prime)
  (cI:ZD (∏ p∈S,p) outside)
  (k5:g4∈
   eW S b target a d):
  (g8
     S b target a d outside).filter
    (fun bF=>
      (bF.1 % (∏ p∈S,p),
        bF.2.1 % (∏ p∈S,p),
        bF.2.2 % (∏ p∈S,p))=g4)=
    (jS
      (∏ p∈S,p) outside g4.1).product
      ((jS
        (∏ p∈S,p) outside g4.2.1).product
        (jS
          (∏ p∈S,p) outside g4.2.2)):=by
 classical
 let W:=∏ p∈S,p
 have f7:aF S outside=
   W* outside:=by
  unfold aF
  rw[cI.symm.lcm_eq_mul]
  exact XN outside W
 obtain ⟨QF,aav,U_,
  ajj,ab_,adg,acd,
  afq, aeA,afr⟩:=
   (jK
     S b target a d g4).mp k5
 ext bF
 rcases bF with ⟨jc,left,right⟩
 constructor
 · intro nU
   obtain ⟨MW,k7⟩:=ZB.mp nU
   obtain ⟨ab7,ac0,ab8,_,
     oG, mO,lQ,_⟩:=
      (n5
         S b target a d outside (jc,left,right)).mp MW
   have xW:jc % W=g4.1:=
    congrArg Sb k7
   have NZ:left % W=g4.2.1:=
    congrArg (fun bF:ℕ×ℕ×ℕ=>bF.2.1) k7
   have Nh:right % W=g4.2.2:=
    congrArg (fun bF:ℕ×ℕ×ℕ=>bF.2.2) k7
   apply ZH.mpr
   refine ⟨?_,ZH.mpr ⟨?_,?_⟩⟩
   · apply ZB.mpr
     exact ⟨ZI.mpr (by simpa[f7] using ab7),
      xW,by simpa[f7] using oG⟩
   · apply ZB.mpr
     exact ⟨ZI.mpr (by simpa[f7] using ac0),
      NZ,by simpa[f7] using mO⟩
   · apply ZB.mpr
     exact ⟨ZI.mpr (by simpa[f7] using ab8),
      Nh,by simpa[f7] using lQ⟩
 · intro nU
   obtain ⟨ahv,o3⟩:=ZH.mp nU
   obtain ⟨aio,ahw⟩:=ZH.mp o3
   obtain ⟨DN,xW,oG⟩:=
    ZB.mp ahv
   obtain ⟨Nb,NZ,mO⟩:=
    ZB.mp aio
   obtain ⟨Ld,Nh,lQ⟩:=
    ZB.mp ahw
   have ajl:Yx W jc g4.1:=by
    change jc % W=g4.1 % W
    rw[Zo (show g4.1<W from QF)]
    exact xW
   have agt:Yx W left g4.2.1:=by
    change left % W=g4.2.1 % W
    rw[Zo (show g4.2.1<W from aav)]
    exact NZ
   have afs:Yx W right g4.2.2:=by
    change right % W=g4.2.2 % W
    rw[Zo (show g4.2.2<W from U_)]
    exact Nh
   apply ZB.mpr
   refine ⟨?_,XQ xW
    (XQ NZ Nh)⟩
   apply (n5
    S b target a d outside (jc,left,right)).mpr
   refine ⟨by simpa[f7] using ZI.mp DN,
    by simpa[f7] using ZI.mp Nb,
    by simpa[f7] using ZI.mp Ld,
    ?_,by simpa[f7] using oG,
    by simpa[f7] using mO,
    by simpa[f7] using lQ,
    ?_,?_,?_⟩
   · have aip:g4.1=target:=by
      simpa[Zo QF] using ajj
     exact xW.trans aip
   · rw [lC
      S b (2*(a*left))
         (2 *(a*g4.2.1))
           ((agt.mul_left a).mul_left 2)]
     exact afq
   · rw [lC
      S b (2*(2*d*right))
         (2 *(2*d*g4.2.2))
           ((afs.mul_left (2*d)).mul_left 2)]
     exact aeA
   · have abR :
         Nat.ModEq W
          (a *g4.2.1+g4.1)
            (2*d*g4.2.2):=afr
     exact ((agt.mul_left a).add ajl).trans
      (abR.trans (afs.mul_left (2*d)).symm)
lemma Lm
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d outside aP:ℕ)
  (g4:ℕ×ℕ×ℕ)
  (aR:∀ p∈S,p.Prime)
  (f8:0<outside)
  (cI:ZD (∏ p∈S,p) outside)
  (k5:g4∈
   eW S b target a d):
  (∑ bF ∈ (g8
     S b target a d outside).filter
     (fun bF=>
       (bF.1 % (∏ p∈S,p),
         bF.2.1 % (∏ p∈S,p),
         bF.2.2 % (∏ p∈S,p))=g4),
    dH
     bF.1 bF.2.1 bF.2.2 a d
      ((aP:ℝ)/outside))=
    dY outside a d aP:=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 obtain ⟨QF,aav,U_,
  _, ab_,adg,acd,_⟩:=
   (jK
      S b target a d g4).mp k5
 let j8:=jS
  W outside g4.1
 let QD:=jS
  W outside g4.2.1
 let Os:=jS
  W outside g4.2.2
 let F:ℕ→ℂ:= fun jc=>
  GoldbachChain.e (((aP:ℝ)*jc)/outside)
 let G:ℕ→ℂ:= fun left=>
  GoldbachChain.e
   (((((a*aP:ℕ):ℤ):ℝ)*left)/outside)
 let H:ℕ→ℂ:= fun right=>
  GoldbachChain.e
   ((((-(2*d*aP:ℕ):ℤ):ℝ)*right)/outside)
 have Ao (jc left right:ℕ):
   dH jc left right a d
     ((aP:ℝ)/outside)=
    F jc*G left *H right:=by
  unfold dH
  dsimp[F,G,H]
  congr 1<;>push_cast<;>ring
 rw [FL
  S b target a d outside g4 aR cI k5]
 change
  (∑ bF ∈j8.product (QD.product Os),
    dH
     bF.1 bF.2.1 bF.2.2 a d
      ((aP:ℝ)/outside))=
    dY outside a d aP
 simp_rw[Ao]
 have vk :
   (∑ bF∈j8.product (QD.product Os),
     F bF.1*G bF.2.1*H bF.2.2)=
     (∑ jc∈j8,F jc)*
       (∑ left∈QD,G left)*
       (∑ right∈Os,H right):=by
  simp[Yp,Zk,Z1]
  calc
   _ = ∑ jc∈j8,∑ right∈Os,∑ left∈QD,
     F jc*G left *H right:=by
    apply ZG rfl
    intro jc nO
    exact YB
   _ = ∑ right∈Os,∑ jc∈j8,∑ left∈QD,
     F jc*G left *H right:=by
    exact YB
   _ =_:=by
    apply ZG rfl
    intro right jP
    exact YB
 rw[vk]
 have nO:=rJ
  W outside g4.1 (aP:ℤ)
   hW f8 cI QF ab_
 simp only[Zw]at nO
 have iQ:=rJ
  W outside g4.2.1 ((a*aP:ℕ):ℤ)
   hW f8 cI aav adg
 have jP:=rJ
  W outside g4.2.2 (-(2*d*aP:ℕ):ℤ)
   hW f8 cI U_ acd
 change
  (∑ jc∈j8,F jc)*
    (∑ left∈QD,G left)*
    (∑ right∈Os,H right)=
      dY outside a d aP
 change
  (∑ jc ∈jS
     W outside g4.1,
    GoldbachChain.e (((aP:ℝ)*jc)/outside))*
    (∑ left∈jS
       W outside g4.2.1,
      GoldbachChain.e
       (((((a*aP:ℕ):ℤ):ℝ)*left)/outside))*
    (∑ right∈jS
       W outside g4.2.2,
      GoldbachChain.e
       ((((-(2*d*aP:ℕ):ℤ):ℝ)*right)/outside))=
      dY outside a d aP
 rw[nO,iQ,jP]
 rfl
lemma J8
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d outside aP:ℕ)
  (aR:∀ p∈S,p.Prime)
  (f8:0<outside)
  (cI:ZD (∏ p∈S,p) outside):
  (∑ bF ∈ g8
     S b target a d outside,
    dH
     bF.1 bF.2.1 bF.2.2 a d
      ((aP:ℝ)/outside))=
    (((eW
      S b target a d).card:ℕ):ℂ)*
       dY
        outside a d aP:=by
 let W:=∏ p∈S,p
 let full:=g8
  S b target a d outside
 let aV:=eW
  S b target a d
 let adh:(ℕ×ℕ×ℕ)→(ℕ×ℕ×ℕ):=
  fun bF=>
   (bF.1 % W,bF.2.1 % W,bF.2.2 % W)
 let phase:(ℕ×ℕ×ℕ)→ℂ:= fun bF=>
  dH
   bF.1 bF.2.1 bF.2.2 a d
    ((aP:ℝ)/outside)
 have adL:∀ bF∈full,adh bF∈aV:=by
  intro bF k5
  exact rV
   S b target a d outside bF aR k5
 change
  (∑ bF∈full,phase bF)=
    (aV.card:ℂ)*
     dY outside a d aP
 calc
  (∑ bF ∈ full,phase bF)=
     ∑ g4 ∈aV,
      ∑ bF∈full with adh bF=g4,
       phase bF:=
    (Finset.sum_fiberwise_of_maps_to adL phase).symm
  _ = ∑ akG∈aV,
     dY
      outside a d aP:=by
    apply ZG rfl
    intro g4 k5
    exact Lm
     S b target a d outside aP g4
      aR f8 cI k5
  _ =(aV.card:ℂ)*
     dY
      outside a d aP:=by
    simp
lemma Eh
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d outside aP:ℕ)
  (aR:∀ p∈S,p.Prime)
  (f8:0<outside)
  (cI:ZD (∏ p∈S,p) outside):
  (∑ dD ∈ ZC (∏ p∈S,p),
    ∑ bF ∈ cE
      S b target a d outside,
     dH
      bF.1 bF.2.1 bF.2.2 a d
      ((aP:ℝ)/outside -
        (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)))=
    (((∏ p∈S,p):ℕ):ℂ)*
      (((eW
        S b target a d).card:ℕ):ℂ)*
      dY
        outside a d aP:=by
 have k7:=
  qv
   S b target a d outside (aP:ℤ) 0
   (fun _=> (1:ℂ)) aR
 have adi (bF:ℕ×ℕ×ℕ):
   GoldbachChain.e
    (((g7
      bF.1 bF.2.1 bF.2.2 a d:ℝ)*
       (aP:ℤ))/outside)=
    dH
      bF.1 bF.2.1 bF.2.2 a d
       ((aP:ℝ)/outside):=by
  rw[kT]
  congr 1
  push_cast
  ring
 simp only[Zw,X0,add_zero,
  one_mul]at k7
 simp only[Zw]at adi
 rw[show
  (cE
    S b target a d outside).filter
    (fun bF=>
      (a *bF.2.1+bF.1) % (∏ p∈S,p)=
        (2*d*bF.2.2) % (∏ p∈S,p))=
    g8
      S b target a d outside by rfl]at k7
 simp_rw[adi]at k7
 rw [J8
  S b target a d outside aP
   aR f8 cI]at k7
 simpa[X7] using k7
lemma EH
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d outside:ℕ)
  (aR:∀ p∈S,p.Prime)
  (f8:0<outside)
  (cI:ZD (∏ p∈S,p) outside):
  (∑ aP ∈ (ZC outside).filter
     (fun aP=>ZQ aP outside=1),
    ∑ dD ∈ ZC (∏ p∈S,p),
     ∑ bF ∈ cE
       S b target a d outside,
      dH
       bF.1 bF.2.1 bF.2.2 a d
       ((aP:ℝ)/outside -
         (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)))=
    (((∏ p ∈S,p):ℕ):ℂ)*
      (((eW
        S b target a d).card:ℕ):ℂ)*
      (∑ aP∈(ZC outside).filter
         (fun aP=>ZQ aP outside=1),
        dY
         outside a d aP):=by
 simp_rw[Eh
  S b target a d outside _ aR f8 cI]
 rw[Zk]
lemma uq
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d outside:ℕ)
  (aR:∀ p∈S,p.Prime)
  (f8:0<outside)
  (cI:ZD (∏ p∈S,p) outside):
  (∑ aP ∈ (ZC outside).filter
     (fun aP=>ZQ aP outside=1),
    ∑ dD ∈ ZC (∏ p∈S,p),
     ∑ bF ∈ cE
       S b target a d outside,
      dH
       bF.1 bF.2.1 bF.2.2 a d
       ((aP:ℝ)/outside -
         (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)))/
     (ZT
       (aF S outside):ℂ)^3=
    ((((eW
       S b target a d).card:ℕ):ℂ)*
      (((∏ p∈S,p):ℕ):ℂ)/
        (ZT (∏ p∈S,p):ℂ)^3)*
      ((∑ aP ∈(ZC outside).filter
         (fun aP=>ZQ aP outside=1),
        dY
         outside a d aP)/
          (ZT outside:ℂ)^3):=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 have f7:aF S outside=
   W* outside:=by
  unfold aF
  rw[cI.symm.lcm_eq_mul]
  exact XN outside W
 have aoR:(ZT W:ℂ)≠0:=by
  exact_mod_cast (Y9.mpr hW).ne'
 have al3:(ZT outside:ℂ)≠0:=by
  exact_mod_cast (Y9.mpr f8).ne'
 rw [EH
  S b target a d outside aR f8 cI,
  f7,WA cI]
 push_cast
 field_simp
lemma Dp
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d outside:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (lO:ZD a d)
  (jM:target< ∏ p∈S,p)
  (eO:∀ p∈S,¬ p∣target)
  (hb:∀ p∈S,¬ p∣b p)
  (f8:0<outside)
  (cI:ZD (∏ p∈S,p) outside)
  (Ni:ZD outside (2*a*d)):
  (∑ aP ∈ (ZC outside).filter
     (fun aP=>ZQ aP outside=1),
    ∑ dD ∈ ZC (∏ p∈S,p),
     ∑ bF ∈ cE
       S b target a d outside,
      dH
       bF.1 bF.2.1 bF.2.2 a d
       ((aP:ℝ)/outside -
         (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)))/
     (ZT
       (aF S outside):ℂ)^3=
    (((a :ℂ)*d*
      (b9 S target b a d:ℂ))/
       (ZT (∏ p∈S,p):ℂ))*
      ((ZF outside:ℂ)/
        (ZT outside:ℂ)^2):=by
 rw [uq
  S b target a d outside (fun p hp=> (aR p hp).1)
   f8 cI,
  Jp
   outside a d f8 Ni]
 congr 1
 have qU:=
  oD
   S b target a d aR ha hd lO jM eO hb
 have E4:= congrArg (fun value:ℝ=> (value:ℂ)) qU
 push_cast at E4
 simpa only[Nat.cast_prod] using E4
lemma A4
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d outside:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (lO:ZD a d)
  (jM:target< ∏ p∈S,p)
  (eO:∀ p∈S,¬ p∣target)
  (hb:∀ p∈S,¬ p∣b p)
  (f8:0<outside)
  (vh:ZD 2 outside)
  (cI:ZD (∏ p∈S,p) outside)
  (Ni:ZD outside (2*a*d)):
  (∑ aP ∈ (ZC (2* outside)).filter
     (fun aP=>ZQ aP (2* outside)=1),
    ∑ dD ∈ ZC (∏ p∈S,p),
     ∑ bF ∈ cE
       S b target a d (2* outside),
      dH
       bF.1 bF.2.1 bF.2.2 a d
       ((aP:ℝ)/(((2* outside:ℕ):ℝ)) -
         (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)))/
     (ZT
       (aF S (2* outside)):ℂ)^3=
    (((a :ℂ)*d*
      (b9 S target b a d:ℂ))/
       (ZT (∏ p∈S,p):ℂ))*
      ((ZF outside:ℂ)/
        (ZT outside:ℂ)^2):=by
 have am4:ZD (∏ p∈S,p) 2:=
  tW
   S (∏ p∈S,p) aR (dvd_refl _)
 have aiq:ZD (∏ p∈S,p) (2* outside):=
  (Zj).mpr ⟨am4,cI⟩
 have aa8:ZD a 2:=
  tW S a aR ha
 rw [uq
  S b target a d (2* outside) (fun p hp=> (aR p hp).1)
   (by omega) aiq,
  ED
   outside a d f8 vh aa8 Ni]
 congr 1
 have qU:=
  oD
   S b target a d aR ha hd lO jM eO hb
 have E4:= congrArg (fun value:ℝ=> (value:ℂ)) qU
 push_cast at E4
 simpa only[Nat.cast_prod] using E4
lemma r3
  (S:Finset ℕ)
  (aR:∀ p∈S,p.Prime∧3<p):
  ZD (∏ p∈S,p) 2:=by
 exact tW
  S (∏ p∈S,p) aR (dvd_refl _)
lemma Ln
  (S:Finset ℕ) (aD:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (w8:4∣aD):
  (∏ p∈S,p)∣
    aF S aD /2:=by
 let W:=∏ p∈S,p
 let L:=aF S aD
 have bR:aD ∣L:=
  (d6 S aD).1
 have hW:W∣L:=
  (d6 S aD).2
 have oI:2∣L:=
  dvd_trans (dvd_trans (by norm_num:2∣4) w8) bR
 have cI:ZD W 2:=
  r3 S aR
 have jV:W*2∣L:=
  cI.mul_dvd_of_dvd_of_dvd hW oI
 exact (Yw oI).mpr
  (by simpa[W,XN] using jV)
lemma KR
  (S:Finset ℕ) (aD:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (w8:4∣aD):
  4 ∣aF S aD /
   (∏ p∈S,p):=by
 let W:=∏ p∈S,p
 let L:=aF S aD
 have bR:aD ∣L:=
  (d6 S aD).1
 have hW:W∣L:=
  (d6 S aD).2
 have afu:4∣L:=dvd_trans w8 bR
 have oI:ZD 2 W:=
  (r3 S aR).symm
 have afv:ZD 4 W:=by
  simpa using oI.pow_left 2
 have jV:4*W∣L:=
  afv.mul_dvd_of_dvd_of_dvd afu hW
 exact (Yw hW).mpr
  (by simpa[XN] using jV)
lemma KS
  (S:Finset ℕ) (aD:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (bR:0<aD)
  (w8:4∣aD):
  ¬ 2∣aF S aD / aD:=by
 let W:=∏ p∈S,p
 have Ac:Squarefree W:=
  Sieve.qH S
   (fun p hp=> (aR p hp).1)
 have cI:=
  q7
   W aD Ac bR
 have oI:2∣aD:=
  dvd_trans (by norm_num:2∣4) w8
 have ajm:
   ZD
    (aF S aD / aD) 2:=
  cI.coprime_dvd_right oI
 exact (YG.coprime_iff_not_dvd).mp ajm.symm
lemma JE
  (S:Finset ℕ) (aD aP:ℕ)
  (dD lift:ℤ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (bR:0<aD)
  (w8:4∣aD)
  (fG:ZD aP aD):
  ¬ (2 :ℤ)∣
   gO
    S aD aP dD lift:=by
 let W:=∏ p∈S,p
 let L:=aF S aD
 have s7:aD ∣L:=
  (d6 S aD).1
 have aan:2∣aD:=
  dvd_trans (by norm_num:2∣4) w8
 have am5:2∣L:=dvd_trans aan s7
 have adk:2∣L/W:=
  dvd_trans (by norm_num:2∣4)
   (KR
     S aD aR w8)
 have aeB:ZD aP 2:=
  fG.coprime_dvd_right aan
 have aeC:¬ 2∣aP:=
  (YG.coprime_iff_not_dvd).mp aeB.symm
 have ajn:¬ 2∣L/ aD:=
  KS
   S aD aR bR w8
 have af6:¬ 2∣aP*(L/ aD):=by
  intro jV
  rcases (YG.dvd_mul).mp jV with ko | kA
  · exact aeC ko
  · exact ajn kA
 have adl:(2:ℤ)∣((L/W:ℕ):ℤ):=by
  exact_mod_cast adk
 have af7:(2:ℤ)∣(L:ℤ):=by
  exact_mod_cast am5
 have pJ:(2:ℤ)∣dD *((L/W:ℕ):ℤ):=
  dvd_mul_of_dvd_right adl dD
 have Rj:(2:ℤ)∣lift *(L:ℤ):=
  dvd_mul_of_dvd_right af7 lift
 intro lW
 have BU :
   gO
        S aD aP dD lift -
       lift *(L:ℤ)+dD *((L/W:ℕ):ℤ)=
        (aP:ℤ)*((L/ aD:ℕ):ℤ):=by
  simp[gO,L,W]
 have af8:
   (2:ℤ)∣(aP:ℤ)*((L/ aD:ℕ):ℤ):=by
  rw[← BU]
  exact dvd_add (dvd_sub lW Rj) pJ
 have af9:2∣aP*(L/ aD):=by
  exact_mod_cast af8
 exact af6 af9
lemma zO
  (S:Finset ℕ)
  (aD aP target:ℕ)
  (dD lift:ℤ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (bR:0<aD)
  (w8:4∣aD)
  (fG:ZD aP aD):
  (∑ jc ∈ lK
     S target aD,
    GoldbachChain.e
     (((jc :ℝ)*
       gO
        S aD aP dD lift)/
         aF S aD))=0:=by
 let W:=∏ p∈S,p
 let L:=aF S aD
 have hL:0<L:=
  lH
   S aD bR (fun p hp=> (aR p hp).1)
 have s7:aD ∣L:=
  (d6 S aD).1
 have afu:2^2∣L:=by
  have h:=dvd_trans w8 s7
  simpa using h
 have aeD:W∣L/2:=
  Ln
   S aD aR w8
 have lW :
   ¬ (2 :ℤ)∣
    gO
     S aD aP dD lift:=
  JE
   S aD aP dD lift aR
    bR w8 fG
 have iO:=
  qo
   W L 2 target
   (gO
     S aD aP dD lift)
   (fun _=> (1:ℂ)) YG hL afu aeD
     lW (by intros; rfl)
 simpa[lK,
  L,W,mul_comm] using iO
lemma Ej
  (S:Finset ℕ) (b:ℕ→ℕ)
  (aD aP target a d:ℕ)
  (dD lift:ℤ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (bR:0<aD)
  (w8:4∣aD)
  (fG:ZD aP aD):
  (∑ bF ∈cE
     S b target a d aD,
    jh
     (aF S aD)
     bF.1 bF.2.1 bF.2.2 a d
     (gO
       S aD aP dD lift))=0:=by
 rw[qJ]
 rw [zO
  S aD aP target dD lift
   aR bR w8 fG]
 ring
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def cZ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d:ℕ) (bT:fO):ℂ:=
 (∑ bF∈cE
    S b target a d bT.1,
   jh
    (aF S bT.1)
    bF.1 bF.2.1 bF.2.2 a d
    (f9 S bT))*
   (1/((aF S bT.1).totient:ℂ))^3
lemma n6
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d:ℕ) (τ ell:ℝ)
  (bT:fO) (α:ℝ):
  cQ
    S b n target a d τ ell bT α=
   cZ S b target a d bT*
    b6 a d n τ ell
     (α - bY
       (∏ p∈S,p) bT.1 bT.2.1 bT.2.2):=by
 unfold cQ
  cZ
 rw[nY]
def lB
  (aZ:ℕ) (bT:fO):ℝ:=
 1/((bT.1:ℝ)*((aZ:ℝ)+1))
lemma MO
  (aZ:ℕ) (bT:fO)
  (iJ:0<bT.1)
  (k6:0<aZ):
  0 <lB aZ bT∧
   2*lB aZ bT≤1:=by
 have af_:(1:ℝ)≤(bT.1:ℝ):=by
  exact_mod_cast iJ
 have acY:(1:ℝ)≤(aZ:ℝ):=by
  exact_mod_cast k6
 have bR:
   0< (bT.1:ℝ)*((aZ:ℝ)+1):=by
  positivity
 have oI:
   (2:ℝ)≤(bT.1:ℝ)*((aZ:ℝ)+1):=by
  nlinarith[mul_nonneg (sub_nonneg.mpr af_)
   (show 0≤(aZ:ℝ)+1 by positivity)]
 constructor
 · unfold lB
   positivity
 · unfold lB
   calc
    2 * (1/((bT.1:ℝ)*((aZ:ℝ)+1)))=
     2/((bT.1:ℝ)*((aZ:ℝ)+1)):=by ring
    _≤1:=(UR bR).mpr oI
lemma zj
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d aZ:ℕ)
  (τ ell:ℝ) (bT:fO)
  (iJ:0<bT.1)
  (k6:0<aZ):
  (∫ α in dL
      (∏ p∈S,p) aZ
      bT.1 bT.2.1 bT.2.2,
     cQ
      S b n target a d τ ell bT α)=
    cZ S b target a d bT*
     (((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2*d)).card:ℂ) -
     ∫ β in Zy
          (lB aZ bT)
          (1 - lB aZ bT),
       b6 a d n τ ell β):=by
 let center :ℝ:=bY
  (∏ p∈S,p) bT.1 bT.2.1 bT.2.2
 let d5:ℝ:=lB aZ bT
 have wL:=MO
  aZ bT iJ k6
 change
  (∫ α in ZO center d5,
    cQ
     S b n target a d τ ell bT α)=
    cZ S b target a d bT*
     (((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2*d)).card:ℂ) -
     ∫ β in Zy d5 (1 - d5),
       b6 a d n τ ell β)
 calc
  (∫ α in ZO center d5,
    cQ
     S b n target a d τ ell bT α)=
    ∫ α in ZO center d5,
     cZ S b target a d bT*
      b6 a d n τ ell
          (α - center):=by
    apply setIntegral_congr_fun
     Ym.measurableSet
    intro α oE
    exact n6
     S b n target a d τ ell bT α
  _ = cZ S b target a d bT*
     (∫ α in ZO center d5,
          b6 a d n τ ell
           (α - center)):=by
    rw[Yd]
  _ = cZ S b target a d bT*
     (∫ β in ZO (0:ℝ) d5,
          b6 a d n τ ell β):=by
    rw [u7
     (b6 a d n τ ell)
     center d5 wL.1.le]
  _ = cZ S b target a d bT*
     (∫ β in Zy (-d5) d5,
          b6 a d n τ ell β):=by
    rw[nT]
    simp
  _ = _:=by
    rw [kV
     a d n τ ell d5 wL.1.le wL.2]
end Erdos689
end
section
open Finset MeasureTheory
namespace Erdos689
lemma FN
  (aV bD aZ:ℕ) (center :ℝ)
  (aR:0<aV) (dM:0<bD)
  (k8:2*(aV*bD)^2<aZ+1)
  (dK:center∈cV aV
   (aY aV bD))
  (s5:0<center) (vG:center<1):
  cD aV aZ
    (aY aV bD) center⊆
   ZR (0:ℝ) 1:=by
 let nJ:=aY aV bD
 have QY:=qM
  aV bD aZ nJ aR
   (dG aV bD)
   k8
 have aaw:= o8
  aV bD aR dM
 have aa9:=pU
  aV bD aR dM
 have aga:(0:ℝ)∈
   cD aV aZ nJ 0:=by
  rw [oT
   aV bD aZ aR dM]
  simp
  positivity
 have ahx:(1:ℝ)∈
   cD aV aZ nJ 1:=by
  rw [pH
   aV bD aZ aR dM]
  simp
  positivity
 intro α oE
 have adn:= oE
 simp only[cD,Zr]at adn
 obtain ⟨bT,Oo,o7⟩:=adn
 obtain ⟨iJ,qW⟩:=ZB.mp Oo
 constructor
 · by_contra hnot
   have alM:α≤ 0:=le_of_not_gt hnot
   have air :(0:ℝ)∈
       dL aV aZ
        bT.1 bT.2.1 bT.2.2:=by
    unfold dL at o7⊢
    rw[qW]at o7⊢
    rw [Zm,Z8,
     abs_of_neg (by linarith:(0:ℝ) - center<0)]
    rw [Zm,Z8,
     abs_of_neg (by linarith:α - center<0)]at o7
    linarith
   have ais:(0:ℝ)∈
       cD aV aZ nJ center :=by
    simp only[cD,Zr]
    exact ⟨bT,ZB.mpr
     ⟨iJ,qW⟩,air⟩
   exact Xb.mp
    (QY dK aaw (ne_of_gt s5))
    ais aga
 · by_contra hnot
   have afh:1<α:=lt_of_not_ge hnot
   have ajo:(1:ℝ)∈
       dL aV aZ
        bT.1 bT.2.1 bT.2.2:=by
    unfold dL at o7⊢
    rw[qW]at o7⊢
    rw [Zm,Z8,
     abs_of_pos (by linarith:(0:ℝ)<1 - center)]
    rw [Zm,Z8,
     abs_of_pos (by linarith:(0:ℝ)<α - center)]at o7
    linarith
   have ajp:(1:ℝ)∈
       cD aV aZ nJ center :=by
    simp only[cD,Zr]
    exact ⟨bT,ZB.mpr
     ⟨iJ,qW⟩,ajo⟩
   exact Xb.mp
    (QY dK aa9 (ne_of_lt vG))
    ajp ahx
lemma GA
  (aV bD aZ:ℕ) (center :ℝ)
  (aR:0<aV) (dM:0<bD)
  (k8:2*(aV*bD)^2<aZ+1)
  (dK:center∈cV aV
   (aY aV bD))
  (s5:0<center) (vG:center<1):
  Set.Ioc (0:ℝ) 1∩
    cD aV aZ
     (aY aV bD) center=
   cD aV aZ
    (aY aV bD) center :=by
 exact Set.inter_eq_right.mpr
  (FN
    aV bD aZ center aR dM k8
    dK s5 vG)
def wT
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d:ℕ) (bT:fO):ℂ:=
 (∑ bF∈cE
    S b target a d bT.1,
   jh
    (aF S bT.1)
    bF.1 bF.2.1 bF.2.2 a d
    (f9 S bT))*
   (1 /((aF
     S bT.1).totient:ℂ))^3
lemma FO
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d:ℕ) (τ ell:ℝ)
  (bT:fO) (α:ℝ):
  cQ
    S b n target a d τ ell bT α=
   wT S b target a d bT*
    b6 a d n τ ell
     (α - bY (∏ p∈S,p)
       bT.1 bT.2.1 bT.2.2):=by
 unfold cQ
  wT
 exact nY
  S b n target a d bT.1 τ ell
  (f9 S bT)
  (α - bY (∏ p∈S,p)
    bT.1 bT.2.1 bT.2.2)
lemma A5
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ:ℕ)
  (τ ell center :ℝ) (bT:fO)
  (aR:∀ p∈S,p.Prime)
  (dM:0<bD)
  (k8:
    2*((∏ p∈S,p)*bD)^2<aZ+1)
  (dK:center∈cV
    (∏ p∈S,p)
    (aY (∏ p∈S,p) bD))
  (s5:0<center) (vG:center<1)
  (iJ:bT∈aY
    (∏ p∈S,p) bD)
  (akH:bY
    (∏ p∈S,p) bT.1 bT.2.1 bT.2.2= center)
  (Kd :cD
    (∏ p∈S,p) aZ
      (aY (∏ p∈S,p) bD) center=
    dL (∏ p∈S,p) aZ
      bT.1 bT.2.1 bT.2.2):
  (∫ α in ZR (0:ℝ) 1∩
    cD (∏ p∈S,p) aZ
     (aY (∏ p∈S,p) bD) center,
    cQ
     S b n target a d τ ell bT α)=
    wT S b target a d bT*
     (∫ β in Zy
       (-(1/((bT.1:ℝ)*(aZ+1))))
       (1/((bT.1:ℝ)*(aZ+1))),
       b6
          a d n τ ell β):=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 have bR:=
  (dG
    W bD bT iJ).1
 have ait:=GA
  W bD aZ center hW dM k8
   dK s5 vG
 rw[ait,Kd]
 simp_rw[FO]
 rw[Yd]
 unfold dL
 rw [u7
  (b6 a d n τ ell)
  (bY W bT.1 bT.2.1 bT.2.2)
  (1/((bT.1:ℝ)*(aZ+1))) (by positivity)]
 rw[nT]
 simp
end Erdos689
end
section
open Finset MeasureTheory
namespace Erdos689
def c9
  (aV aD aP eo:ℕ):ℝ:=
 (jo
   aV aD aP eo:ℝ)/
    (aD *aV:ℕ)
lemma JG
  (aV aD:ℕ)
  (aR:0<aV) (bR:0<aD):
  Ut
   (fun aoa:ℕ=> (aoa:ℝ)/
    (aD *aV:ℕ)):=by
 intro left right nW
 have OQ:(0:ℝ)< (aD *aV:ℕ):=by
  exact_mod_cast YW bR aR
 have qU:(left:ℝ)=(right:ℝ):=
  (div_left_inj' OQ.ne').mp nW
 exact_mod_cast qU
lemma sO
  (aV aD aP eo:ℕ)
  (aR:0<aV) (bR:0<aD):
  0 ≤ c9
   aV aD aP eo∧
   c9
    aV aD aP eo<1:=by
 have OQ:0<aD *aV:=
  YW bR aR
 have Q0:(0:ℝ)< (aD *aV:ℕ):=by
  exact_mod_cast OQ
 have ahy:=Yh
  (aP*aV+eo*aD) OQ
 have abL:
   (jo
     aV aD aP eo:ℝ)<
     (aD *aV:ℕ):=by
  exact_mod_cast ahy
 unfold c9
 exact ⟨by positivity,(Ve Q0).mpr abL⟩
lemma nD
  (aV bD aD aP eo:ℕ)
  (aR:0<aV) (bR:0<aD)
  (dM:aD ≤bD)
  (fG:ZD aP aD):
  ∃ bT ∈ aY aV bD,
   bT.1 = aD ∧
    bY aV
     bT.1 bT.2.1 bT.2.2=
      c9
       aV aD aP eo:=by
 let total:=aP*aV+eo*aD
 let oW:=aD *aV
 let pN:=total/oW
 let N4:ℤ:=
  (aP:ℤ) - (pN:ℤ)*(aD:ℤ)
 let QG:ℤ:= -(eo:ℤ)
 have OQ:0<oW:=YW bR aR
 have GQ:total % oW+ oW*pN=total:=
  WB total oW
 have FQ:
   ((total % oW:ℕ):ℝ)+
     (oW:ℝ)*(pN:ℝ)=(total:ℝ):=by
  exact_mod_cast GQ
 have adU:YK N4 aD =1:=by
  change YK
   ((aP:ℤ) - (pN:ℤ)*(aD:ℤ))
     (aD:ℤ)=1
  rw [show (aP:ℤ) - (pN:ℤ)*(aD:ℤ)=
   (aP:ℤ)+(aD:ℤ)*(-(pN:ℤ)) by ring,
   WQ,WZ]
  exact fG.gcd_eq_one
 have aeE :
   bY aV aD
     N4 QG=
    c9
     aV aD aP eo:=by
  unfold bY
   c9
   jo
  dsimp[N4,QG]
  push_cast
  dsimp[total,oW,pN]at FQ
  push_cast at FQ
  dsimp[pN,total,oW]
  field_simp
  linear_combination -FQ
 obtain ⟨lG,j9,
   PN,Ee,O2⟩:=
  tB
   aV aD N4 QG
   aR bR adU
 have dK:bY aV aD
    lG (j9:ℤ)=
   c9
    aV aD aP eo:=
  O2.symm.trans aeE
 obtain ⟨iO,m_⟩:=
  sO
   aV aD aP eo aR bR
 refine ⟨(aD,lG,
  (j9:ℤ)),?_,rfl,dK⟩
 apply tQ
  aV bD aD lG j9
  aR bR dM PN Ee
 · rw[dK]
   exact iO
 · rw[dK]
   exact m_.le
lemma oX
  (aV bD aD aP eo:ℕ)
  (aR:0<aV) (bR:0<aD)
  (dM:aD ≤bD)
  (fG:ZD aP aD):
  c9
    aV aD aP eo∈
   cV aV
    (aY aV bD):=by
 obtain ⟨bT,iJ,_,dK⟩:=
  nD
   aV bD aD aP eo
    aR bR dM fG
 unfold cV
 exact Ze.mpr ⟨bT,iJ,dK⟩
lemma FU
  (aV bD:ℕ) (bT:fO)
  (aR:0<aV)
  (iJ:bT∈aY aV bD)
  (iO:0≤bY aV
   bT.1 bT.2.1 bT.2.2)
  (m_:bY aV
   bT.1 bT.2.1 bT.2.2<1):
  ∃ aP eo : ℕ,
   aP < bT.1∧ZD aP bT.1∧
    eo<aV∧
    bY aV
     bT.1 bT.2.1 bT.2.2=
      c9
       aV bT.1 aP eo:=by
 have bR:=
  (dG
    aV bD bT iJ).1
 have fG:=jY
  aV bD bT iJ
 obtain ⟨aP,lift,QH,
   v8,Z_⟩:=
  rT
   bT.1 bT.2.1 bR fG
 let eo:=((-bT.2.2) % (aV:ℤ)).toNat
 let pN:=(-bT.2.2)/(aV:ℤ)
 have Lk:(0:ℤ)<aV:=by exact_mod_cast aR
 have P7:
   0≤(-bT.2.2) % (aV:ℤ):=
  V9 (-bT.2.2) Lk.ne'
 have MA:(eo:ℤ)=
   (-bT.2.2) % (aV:ℤ):=
  VA P7
 have KO:eo<aV:=by
  have oP:(eo:ℤ)<aV:=by
   rw[MA]
   exact VS (-bT.2.2) Lk
  exact_mod_cast oP
 have Jg: -bT.2.2=
   (eo:ℤ)+(aV:ℤ)*pN:=by
  rw[MA]
  exact (Wm
   (-bT.2.2) (aV:ℤ)).symm
 let rG:ℤ:=
  bT.2.1*(aV:ℤ) -
   bT.2.2*(bT.1:ℤ)
 let oW:ℕ:=bT.1*aV
 have OQ:0<oW:=YW bR aR
 have Q0:(0:ℝ)<oW:=by exact_mod_cast OQ
 have RA :
   bY aV
     bT.1 bT.2.1 bT.2.2=
    (rG:ℝ)/(oW:ℝ):=
  qL
   aV bT.1 bT.2.1 bT.2.2
   aR bR
 have Qe:(0:ℝ)≤ rG:=by
  have Qn:(0:ℝ)≤(rG:ℝ)/oW:=by
   rw[← RA]
   exact iO
  simpa using (Tu Q0).mp Qn
 have aac:(rG:ℝ)<oW:=by
  apply (Ve Q0).mp
  rw[← RA]
  exact m_
 have Rk:(0:ℤ)≤ rG:=by
  exact_mod_cast Qe
 have aa_:rG< (oW:ℤ):=by
  exact_mod_cast aac
 have A3 :rG=
   ((aP*aV+eo*bT.1:ℕ):ℤ)+
     (lift+pN)*(oW:ℤ):=by
  dsimp[rG,oW]
  rw[Z_]
  calc
   ((aP :ℤ)+lift *(bT.1:ℤ))*
      (aV:ℤ) - bT.2.2*(bT.1:ℤ)=
     (aP:ℤ)*aV+
      (-bT.2.2)*(bT.1:ℤ)+
      lift *((bT.1:ℤ)*aV):=by ring
   _ =_:=by
     rw[Jg]
     ring
 have ahy:
   (jo
     aV bT.1 aP eo:ℤ)=
     rG:=by
  unfold jo
  rw[Int.natCast_mod]
  have pD:= congrArg (fun value:ℤ=>
   value % (oW:ℤ)) A3
  rw [Int.emod_eq_of_lt Rk
   aa_]at pD
  dsimp[oW]at pD⊢
  simpa[Int.add_emod,Int.mul_emod] using pD.symm
 refine ⟨aP,eo,QH,
  v8,KO,?_⟩
 rw[RA]
 unfold c9
 have abL:(rG:ℝ)=
   (jo
     aV bT.1 aP eo:ℝ):=by
  exact_mod_cast ahy.symm
 rw[abL]
def gQ
  (aV bD aD:ℕ):Finset ℝ:=by
 classical
 exact (cV aV
  (aY aV bD)).filter fun center=>
    0 ≤ center∧center<1∧
     ∃ bT ∈ aY aV bD,
      bT.1 =aD ∧
       bY aV
        bT.1 bT.2.1 bT.2.2= center
def cT
  (aV dD:ℕ):ℕ:=
 (aV - dD) % aV
lemma oY
  (aV dD:ℕ)
  (ad7:0<aV) (pJ:dD <aV):
  cT aV
   (cT aV dD)=dD:=by
 unfold cT
 by_cases iO:dD =0
 · simp[iO]
 · have gT:0<dD:=WO iO
   have ko:aV - dD <aV:=by omega
   rw[Zo ko]
   have kA:aV - (aV - dD)=dD:=by omega
   rw[kA,Zo pJ]
lemma JH
  (aV left right:ℕ)
  (aR:0<aV)
  (iQ:left<aV) (jP:right<aV)
  (nW:cT aV left=
   cT aV right):
  left=right:=by
 calc
  left = cT aV
    (cT aV left):=
   (oY
     aV left aR iQ).symm
  _ = cT aV
    (cT aV right):=by
   rw[nW]
  _ =right:= oY
   aV right aR jP
lemma p8
  {A:Type*} [AddCommMonoid A]
  (aV bD aD:ℕ) (c5:ℝ→ A)
  (aR:0<aV) (bR:0<aD)
  (dM:aD ≤bD)
  (cI:ZD aD aV):
  (∑ center ∈gQ
     aV bD aD,c5 center)=
    ∑ aP ∈ (ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dD ∈ ZC aV,
      c5 (c9
       aV aD aP
        (cT aV dD)):=by
 classical
 let ado:=
  ((ZC aD).filter
    (fun aP=>ZQ aP aD =1)).product
      (ZC aV)
 have PI :
   (∑ aP ∈ (ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dD ∈ ZC aV,
      c5 (c9
       aV aD aP
        (cT aV dD)))=
     ∑ uL ∈ ado,
      c5 (c9
       aV aD uL.1
        (cT
          aV uL.2)):=by
  simp[ado,Yp]
 rw[PI]
 symm
 apply Wi
  (fun uL _=>c9
    aV aD uL.1
     (cT aV uL.2))
 · intro uL QE
   obtain ⟨fG,pJ⟩:=ZH.mp QE
   obtain ⟨ajK,v8⟩:=
    ZB.mp fG
   have LL:ZD uL.1 aD:=
    v8
   have ani:
     cT
         aV uL.2<aV:=
    Yh _ aR
   obtain ⟨iO,m_⟩:=
    sO
     aV aD uL.1
     (cT aV uL.2)
     aR bR
   obtain ⟨bT,iJ,Ho,dK⟩:=
    nD
     aV bD aD uL.1
     (cT aV uL.2)
     aR bR dM LL
   unfold gQ
   apply ZB.mpr
   refine ⟨oX
    aV bD aD uL.1
    (cT aV uL.2)
    aR bR dM LL,
    iO,m_,bT,iJ,Ho,dK⟩
 · intro left iQ right jP nW
   obtain ⟨adV,ahz⟩:=
    ZH.mp iQ
   obtain ⟨adp,agb⟩:=
    ZH.mp jP
   have ajq:=ZI.mp
    (ZB.mp adV).1
   have aiu:=ZI.mp
    (ZB.mp adp).1
   have agc:=ZI.mp ahz
   have afw:=ZI.mp agb
   have alN:
     jo aV aD
         left.1 (cT aV left.2)=
     jo aV aD
         right.1 (cT aV right.2):=by
    exact JG
     aV aD aR bR nW
   obtain ⟨ko,kA⟩:=
    J7
     aV aD left.1 right.1
     (cT aV left.2)
     (cT aV right.2)
     cI ajq aiu
     (Yh _ aR) (Yh _ aR) alN
   exact XQ ko
    (JH
      aV left.2 right.2 aR
         agc afw kA)
 · intro center dK
   unfold gQ at dK
   obtain ⟨_,iO,m_,bT,iJ,
    Rm,qW⟩:=
    ZB.mp dK
   obtain ⟨aP,eo,QH,
    v8,KO,aax⟩:=
    FU
     aV bD bT aR iJ
         (qW.symm▸iO)
         (qW.symm▸m_)
   subst aD
   let dD:= cT aV eo
   have pJ:dD <aV:=Yh _ aR
   refine ⟨(aP,dD),ZH.mpr
    ⟨ZB.mpr
     ⟨ZI.mpr QH,
         v8.gcd_eq_one⟩,
     ZI.mpr pJ⟩,?_⟩
   have agd:
     cT aV dD =eo:=
    oY
     aV eo aR KO
   change c9
    aV bT.1 aP
     (cT aV dD)= center
   rw[agd]
   exact aax.symm.trans qW
 · intro uL _
   rfl
end Erdos689
end
section
open Finset
namespace Erdos689
lemma KT
  (aV bD aZ:ℕ)
  (center :jd aV bD)
  (other :fO)
  (Pk:other∈aY aV bD)
  (dK:bY
   aV other.1 other.2.1 other.2.2= center.val):
  (bU
    aV bD aZ center).1≤other.1:=by
 let wB:=bU
  aV bD aZ center
 obtain ⟨AN,x9,acy⟩:=
  f5
   aV bD aZ center
 have Ou:0<wB.1:=
  (dG
    aV bD wB AN).1
 have aaJ:0<other.1:=
  (dG
    aV bD other Pk).1
 let d5:ℝ:=1/((other.1:ℝ)*(aZ+1))
 have wL:0≤d5:=by
  dsimp[d5]
  positivity
 have LZ:center.val+d5∈
   dL aV aZ
    other.1 other.2.1 other.2.2:=by
  unfold dL
  rw[dK,Zm,Z8]
  change |center.val+d5 - center.val| ≤d5
  simp[abs_of_nonneg wL]
 have Kd:center.val+d5∈
   cD aV aZ
    (aY aV bD) center.val:=by
  simp only[cD,Zr]
  exact ⟨other,ZB.mpr
   ⟨Pk,dK⟩,LZ⟩
 rw[acy]at Kd
 unfold dL at Kd
 rw[x9,Zm,Z8]at Kd
 have agu:d5≤
   1/((wB.1:ℝ)*(aZ+1)):=by
  simpa[abs_of_nonneg wL] using Kd
 have aiv:(0:ℝ)<
  (other.1:ℝ)*(aZ+1):=by positivity
 have aeF:(0:ℝ)<
  (wB.1:ℝ)*(aZ+1):=by positivity
 dsimp[d5]at agu
 have ajr :=(div_le_div_iff₀ aiv aeF).mp agu
 norm_num at ajr
 have hQ:(0:ℝ)< (aZ:ℝ)+1:=by positivity
 have qU:(wB.1:ℝ)≤other.1:=by
  nlinarith
 exact_mod_cast qU
lemma jE
  (aV bD aZ:ℕ)
  (center :jd aV bD)
  (other :fO)
  (aR:0<aV)
  (Pk:other∈aY aV bD)
  (dK:bY
   aV other.1 other.2.1 other.2.2= center.val)
  (cI:ZD other.1 aV):
  (bU
    aV bD aZ center).1= other.1:=by
 let wB:=bU
  aV bD aZ center
 obtain ⟨AN,x9,_⟩:=
  f5
   aV bD aZ center
 have Ou:0<wB.1:=
  (dG
    aV bD wB AN).1
 have aaJ:0<other.1:=
  (dG
    aV bD other Pk).1
 have La:=jY
  aV bD other Pk
 have ajs:other.1∣wB.1:=
  nI
   aV other.1 wB.1
   other.2.1 other.2.2 wB.2.1 wB.2.2
   aR aaJ Ou La cI
    (dK.trans x9.symm)
 exact Nat.le_antisymm
  (KT
    aV bD aZ center other Pk dK)
  (YS Ou ajs)
lemma Dq
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ:ℕ) (τ ell:ℝ)
  (center :jd (∏ p∈S,p) bD)
  (aR:∀ p∈S,p.Prime)
  (s5:0≤ center.val)
  (vG:center.val≤1):
  (∃ p ∈ S,
    p ^ 2∣
     (bU
       (∏ p∈S,p) bD aZ center).1∧
    ∀ α : ℝ,
     cQ
      S b n target a d τ ell
      (bU
        (∏ p∈S,p) bD aZ center) α=0)∨
    ZD
     (bU
       (∏ p∈S,p) bD aZ center).1
     (∏ p∈S,p):=by
 let W:=∏ p∈S,p
 let wB:=bU
  W bD aZ center
 obtain ⟨AN,x9,_⟩:=
  f5
   W bD aZ center
 have hW:0<W:=
  ZL fun p hp=> (aR p hp).pos
 obtain iO | aiw:=
  Ez
   S b n target a d bD τ ell wB aR
   AN (x9.symm▸s5)
    (x9.symm▸vG)
 · exact Or.inl iO
 · obtain ⟨pI,afx,_,cI,
    abM⟩:=aiw
   right
   have abN:bY
     W pI.1 pI.2.1 pI.2.2= center.val:=
    abM.trans x9
   have bR:=
    jE
     W bD aZ center pI hW
     afx abN cI
   rw[bR]
   exact cI
lemma CY
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d:ℕ)
  (aR:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p)
  (_hd:d∣∏ p∈S,p)
  (eO:∀ p∈S,¬ p∣target)
  (cI:¬ ZD a d):
  eW
   S b target a d= ∅ :=by
 classical
 apply Yn.mp
 rintro ⟨bF,k5⟩
 obtain ⟨p,hp,hpa,hpd⟩:=
  VN.mp cI
 have QN:p∣∏ q∈S,q:=dvd_trans hpa ha
 have oz:p∈S:=
  rW hp aR QN
 obtain ⟨DN,_,_,Ja,_,_,_,_,_,s4⟩:=
  (jK
    S b target a d bF).mp k5
 have nO:bF.1=target:=by
  simpa[Zo DN] using Ja
 have pD:
   Yx p (a*bF.2.1+bF.1)
    (2*d*bF.2.2):=
  (show Yx (∏ q∈S,q)
    (a *bF.2.1+bF.1)
      (2*d*bF.2.2) from s4).of_dvd QN
 change (a*bF.2.1+bF.1) % p=
  (2*d*bF.2.2) % p at pD
 have ahA:target % p=0:=by
  rw[← nO]
  simpa[XK,Yj,
   XO hpa,
   XO hpd] using pD
 exact eO p oz (Nat.dvd_of_mod_eq_zero ahA)
lemma Ek
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD:ℕ)
  (aR:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (eO:∀ p∈S,¬ p∣target)
  (cI:¬ ZD a d):
  g8
   S b target a d aD = ∅ :=by
 classical
 apply Yn.mp
 rintro ⟨bF,k5⟩
 have aaK:=
  rV
   S b target a d aD bF aR k5
 rw [CY
  S b target a d aR ha hd eO cI]at aaK
 simp at aaK
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def k9
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM 1 (aE n),
  ((aW
    b8 aD:ℝ):ℂ)*
    ∫ β in Zy
      (cO lower n aD)
      (1 - cO lower n aD),
     b6 a d n τ ell β
def lP
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM
   (c8 n^6+1) (aE n),
  ((aW
    b8 aD:ℝ):ℂ)*
    ∫ β in Zy
      (cO lower n aD)
      (1 - cO lower n aD),
     b6 a d n τ ell β
lemma yA
  (b8:ℕ):
  Tendsto
   (fun n : ℕ=>
    ∑ aD ∈ ZM
     (c8 n^6+1)
     (aE n),
         ‖aW
          b8 aD‖)
   atTop (nhds 0):=by
 have D5:=
  jR b8
 have abO:
   Tendsto (fun n:ℕ=>c8 n^6+1)
    atTop atTop:=
  (tendsto_add_atTop_nat 1).comp
    ((tendsto_pow_atTop (by norm_num:(6:ℕ)≠0)).comp
      jq)
 have abP:
   Tendsto (fun n:ℕ=>aE n+1)
    atTop atTop:=
  (tendsto_add_atTop_nat 1).comp g9
 have jO:=D5.hasSum.tendsto_sum_nat.comp abP
 have jZ:=D5.hasSum.tendsto_sum_nat.comp abO
 have Pe :
   Tendsto
    (fun n : ℕ=>
     (∑ aD ∈ZC
       (aE n+1),
          ‖aW
           b8 aD‖) -
     (∑ aD ∈ZC
       (c8 n^6+1),
          ‖aW
           b8 aD‖))
    atTop (nhds 0):=by
  simpa using jO.sub jZ
 refine WL ?_ Pe
 filter_upwards
  [(tendsto_atTop.1 jq 1)] with n n9
 have dM:c8 n^6+1≤
   aE n+1:=by
  apply X6
  unfold aE
  exact Xd n9 (by norm_num)
 have abb :
   Finset.Icc (c8 n^6+1)
     (aE n)=
    ZJ (c8 n^6+1)
     (aE n+1):=by
  ext aD
  simp only[ZK,Zv]
  omega
 rw[abb]
 exact (Xr
  (fun aD:ℕ=>
   ‖aW
    b8 aD‖) dM).symm
lemma CZ
  (b8:ℕ) (lower :ℕ→ℕ)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   ‖lP
    b8 lower a d n τ ell‖ /(n:ℝ)^2≤
    ∑ aD ∈ ZM
     (c8 n^6+1)
     (aE n),
       ‖aW
        b8 aD‖ :=by
 filter_upwards
  [eventually_gt_atTop (0:ℕ),
   (tendsto_atTop.1 jq 1),
   oN,
   kM] with n hn n9 Ku jO
 let F:=ZM
  (c8 n^6+1) (aE n)
 let term :ℕ→ℂ:= fun aD =>
  ((aW
    b8 aD:ℝ):ℂ)*
    ∫ β in Zy
      (cO lower n aD)
      (1 - cO lower n aD),
     b6 a d n τ ell β
 have dM:0<aE n:=by
  unfold aE
  positivity
 have DJ:(0:ℝ)<aE n:=by
  exact_mod_cast dM
 have EU : ∀ aD∈F,
   ‖term aD‖ /(n:ℝ)^2≤
    ‖aW
     b8 aD‖ :=by
  intro aD bR
  obtain ⟨akI,ajt⟩:=ZK.mp bR
  have gT:0<aD:=by omega
  have OU:=qN
   lower a d n aD τ ell ha hd hn gT
    dM Ku jO
  have Qn:
    (aD:ℝ)/
        (aE n:ℝ)≤1:=by
   apply (Y4 DJ).mpr
   norm_num
   exact_mod_cast ajt
  dsimp[term]
  rw[YN,Yk]
  calc
   ‖aW
        b8 aD‖ *
        ‖∫ β in Zy
          (cO lower n aD)
          (1 - cO lower n aD),
         b6
          a d n τ ell β‖ /(n:ℝ)^2=
    ‖aW
        b8 aD‖ *
        (‖∫ β in Zy
           (cO lower n aD)
           (1 - cO lower n aD),
          b6
           a d n τ ell β‖ /(n:ℝ)^2):=by ring
   _ ≤ ‖aW
        b8 aD‖ *1:=
    mul_le_mul_of_nonneg_left (OU.trans Qn) (norm_nonneg _)
   _=_:=by simp
 change ‖∑ aD∈F,term aD‖ /(n:ℝ)^2≤_
 calc
  _ ≤(∑ aD∈F, ‖term aD‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  _ = ∑ aD∈F,
    (‖term aD‖ /(n:ℝ)^2):=by
   rw[Yt]
  _ ≤ ∑ aD∈F,
   ‖aW
    b8 aD‖ :=ZP EU
lemma Bv
  (b8:ℕ) (lower :ℕ→ℕ)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖lP
     b8 lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 exact Zq
  (Eventually.of_forall fun n=>by positivity)
  (CZ
    b8 lower kM a d ha hd τ ell)
  (yA
    b8)
lemma zo
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d:ℕ) (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   k9
     b8 lower a d n τ ell=
    lZ
      b8 lower a d n τ ell+
     lP
      b8 lower a d n τ ell:=by
 filter_upwards
  [(tendsto_atTop.1 jq 1)] with n n9
 have Mv:c8 n^6≤
   aE n:=by
  unfold aE
  exact Xd n9 (by norm_num)
 have abb :
   Finset.Icc 1 (aE n)=
    (Finset.Icc 1 (c8 n^6))∪
      (ZM (c8 n^6+1)
        (aE n)):=by
  ext aD
  simp only[ZK,WV]
  omega
 have BL :
   Disjoint
    (ZM 1 (c8 n^6))
    (ZM (c8 n^6+1)
      (aE n)):=by
  apply XX.mpr
  intro aD iQ jP
  have alO:=(ZK.mp iQ).2
  have akJ:=(ZK.mp jP).1
  omega
 unfold k9
  lZ lP
 rw[abb,WT BL]
lemma C4
  (b8:ℕ) (lower :ℕ→ℕ)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖k9
     b8 lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 have Mv:=DK
  b8 lower kM a d ha hd τ ell
 have qC:=Bv
  b8 lower kM a d ha hd τ ell
 have vW :
   Tendsto
    (fun n :ℕ=>
     ‖lZ
          b8 lower a d n τ ell‖ /(n:ℝ)^2+
      ‖lP
          b8 lower a d n τ ell‖ /(n:ℝ)^2)
    atTop (nhds 0):=by
  simpa using Mv.add qC
 refine Zq
  (Eventually.of_forall fun n=>by positivity) ?_ vW
 filter_upwards
  [zo
   b8 lower a d τ ell] with n Io
 rw[Io]
 calc
  ‖lZ
    b8 lower a d n τ ell+
   lP
    b8 lower a d n τ ell‖ /(n:ℝ)^2≤
   (‖lZ
      b8 lower a d n τ ell‖ +
     ‖lP
      b8 lower a d n τ ell‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
  _=_:=by ring
def kN
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM 1 (aE n/2),
  ((aW
    b8 aD:ℝ):ℂ)*
    ∫ β in Zy
      (cO lower n (2*aD))
      (1 - cO lower n (2*aD)),
     b6 a d n τ ell β
def kJ
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM 1 (c8 n^6/2),
  ((aW
    b8 aD:ℝ):ℂ)*
    ∫ β in Zy
      (cO lower n (2*aD))
      (1 - cO lower n (2*aD)),
     b6 a d n τ ell β
def kL
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM
   (c8 n^6/2+1)
   (aE n/2),
  ((aW
    b8 aD:ℝ):ℂ)*
    ∫ β in Zy
      (cO lower n (2*aD))
      (1 - cO lower n (2*aD)),
     b6 a d n τ ell β
lemma A6
  (b8:ℕ):
  Tendsto
   (fun n : ℕ=>
    ∑ aD ∈ ZM
     (c8 n^6/2+1)
     (aE n/2),
         ‖aW
          b8 aD‖)
   atTop (nhds 0):=by
 have D5:=
  jR b8
 have aju:Tendsto (fun n:ℕ=>c8 n^6)
   atTop atTop:=
  (tendsto_pow_atTop (by norm_num:(6:ℕ)≠0)).comp
    jq
 have abO:
   Tendsto (fun n:ℕ=>c8 n^6/2+1)
    atTop atTop:=
  (tendsto_add_atTop_nat 1).comp
    (p7.comp aju)
 have abP:
   Tendsto (fun n:ℕ=>aE n/2+1)
    atTop atTop:=
  (tendsto_add_atTop_nat 1).comp
    (p7.comp
      g9)
 have jO:=D5.hasSum.tendsto_sum_nat.comp abP
 have jZ:=D5.hasSum.tendsto_sum_nat.comp abO
 have Pe :
   Tendsto
    (fun n : ℕ=>
     (∑ aD ∈ZC
       (aE n/2+1),
          ‖aW
           b8 aD‖) -
     (∑ aD ∈ZC
       (c8 n^6/2+1),
          ‖aW
           b8 aD‖))
    atTop (nhds 0):=by
  simpa using jO.sub jZ
 refine WL ?_ Pe
 filter_upwards
  [(tendsto_atTop.1 jq 1)] with n n9
 have Ri:c8 n^6≤
   aE n:=by
  unfold aE
  exact Xd n9 (by norm_num)
 have dM:c8 n^6/2+1≤
   aE n/2+1:=by
  exact X6 (Tn Ri) 1
 have abb :
   Finset.Icc (c8 n^6/2+1)
     (aE n/2)=
    ZJ (c8 n^6/2+1)
     (aE n/2+1):=by
  ext aD
  simp only[ZK,Zv]
  omega
 rw[abb]
 exact (Xr
  (fun aD:ℕ=>
   ‖aW
    b8 aD‖) dM).symm
lemma Bw
  (b8:ℕ) (lower :ℕ→ℕ)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   ‖kJ
    b8 lower a d n τ ell‖ /(n:ℝ)^2≤
    (1 / (c8 n:ℝ)^6)*
      ∑' aD:ℕ,
       ‖aW
        b8 aD‖ :=by
 have D5:=
  jR b8
 filter_upwards
  [qI
   lower kM a d ha hd τ ell] with n Mv
 let F:=ZM 1 (c8 n^6/2)
 let Fy:ℝ:=1/(c8 n:ℝ)^6
 let term :ℕ→ℂ:= fun aD =>
  ((aW
    b8 aD:ℝ):ℂ)*
    ∫ β in Zy
      (cO lower n (2*aD))
      (1 - cO lower n (2*aD)),
     b6 a d n τ ell β
 have EU : ∀ aD∈F,
   ‖term aD‖ /(n:ℝ)^2≤
    Fy * ‖aW
     b8 aD‖ :=by
  intro aD bR
  obtain ⟨gT,Kw⟩:=ZK.mp bR
  have aaG:2*aD ≤ c8 n^6:=by
   have h:=
    (Zt (by norm_num:0< (2:ℕ))).mp Kw
   omega
  have OU:=Mv (2*aD) (by omega) aaG
  dsimp[term,Fy]
  rw[YN,Yk]
  calc
   ‖aW
        b8 aD‖ *
        ‖∫ β in Zy
          (cO
            lower n (2*aD))
          (1 - cO
            lower n (2*aD)),
         b6
          a d n τ ell β‖ /(n:ℝ)^2=
    ‖aW
        b8 aD‖ *
        (‖∫ β in Zy
           (cO
             lower n (2*aD))
           (1 - cO
             lower n (2*aD)),
          b6
           a d n τ ell β‖ /(n:ℝ)^2):=by ring
   _ ≤ ‖aW
        b8 aD‖ *
         (1/(c8 n:ℝ)^6):=
    mul_le_mul_of_nonneg_left OU (norm_nonneg _)
   _ =_:=by
    rw[Yq]
    ring
 have RO :
   (∑ aD ∈F,
     ‖aW
      b8 aD‖)≤
     ∑' aD:ℕ,
      ‖aW
       b8 aD‖ :=
  D5.sum_le_tsum F (fun _ _=>norm_nonneg _)
 change ‖∑ aD∈F,term aD‖ /(n:ℝ)^2≤
  Fy *_
 calc
  _ ≤(∑ aD∈F, ‖term aD‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  _ = ∑ aD∈F,
    (‖term aD‖ /(n:ℝ)^2):=by
   rw[Yt]
  _ ≤ ∑ aD∈F,
   Fy * ‖aW
    b8 aD‖ :=ZP EU
  _ = Fy *∑ aD∈F,
    ‖aW
     b8 aD‖ :=by
   rw[Zk]
  _ ≤ Fy *∑' aD:ℕ,
    ‖aW
     b8 aD‖ :=
   mul_le_mul_of_nonneg_left RO (by dsimp[Fy]; positivity)
lemma zY
  (b8:ℕ) (lower :ℕ→ℕ)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖kJ
     b8 lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 have sw :
   Tendsto
    (fun n : ℕ=>
     (1 / (c8 n:ℝ)^6)*
       ∑' aD:ℕ,
          ‖aW
           b8 aD‖)
    atTop (nhds 0):=by
  simpa using
   rS.mul_const
    (∑' aD:ℕ,
     ‖aW
      b8 aD‖)
 exact Zq
  (Eventually.of_forall fun n=>by positivity)
  (Bw
    b8 lower kM a d ha hd τ ell)
  sw
lemma Bz
  (b8:ℕ) (lower :ℕ→ℕ)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   ‖kL
    b8 lower a d n τ ell‖ /(n:ℝ)^2≤
    ∑ aD ∈ ZM
     (c8 n^6/2+1)
     (aE n/2),
       ‖aW
        b8 aD‖ :=by
 filter_upwards
  [eventually_gt_atTop (0:ℕ),
   (tendsto_atTop.1 jq 1),
   oN,
   kM] with n hn n9 Ku jO
 let F:=ZM
  (c8 n^6/2+1)
  (aE n/2)
 let term :ℕ→ℂ:= fun aD =>
  ((aW
    b8 aD:ℝ):ℂ)*
    ∫ β in Zy
      (cO lower n (2*aD))
      (1 - cO lower n (2*aD)),
     b6 a d n τ ell β
 have dM:0<aE n:=by
  unfold aE
  positivity
 have DJ:(0:ℝ)<aE n:=by
  exact_mod_cast dM
 have EU : ∀ aD∈F,
   ‖term aD‖ /(n:ℝ)^2≤
    ‖aW
     b8 aD‖ :=by
  intro aD bR
  obtain ⟨akI,ajt⟩:=ZK.mp bR
  have gT:0<aD:=by omega
  have aaG:2*aD ≤aE n:=by
   have h:=
    (Zt (by norm_num:0< (2:ℕ))).mp ajt
   omega
  have OU:=qN
   lower a d n (2*aD) τ ell ha hd hn (by omega)
    dM Ku jO
  have Qn:
    ((2*aD:ℕ):ℝ)/
        (aE n:ℝ)≤1:=by
   apply (Y4 DJ).mpr
   norm_num
   exact_mod_cast aaG
  dsimp[term]
  rw[YN,Yk]
  calc
   ‖aW
        b8 aD‖ *
        ‖∫ β in Zy
          (cO
            lower n (2*aD))
          (1 - cO
            lower n (2*aD)),
         b6
          a d n τ ell β‖ /(n:ℝ)^2=
    ‖aW
        b8 aD‖ *
        (‖∫ β in Zy
           (cO
             lower n (2*aD))
           (1 - cO
             lower n (2*aD)),
          b6
           a d n τ ell β‖ /(n:ℝ)^2):=by ring
   _ ≤ ‖aW
        b8 aD‖ *1:=
    mul_le_mul_of_nonneg_left (OU.trans Qn) (norm_nonneg _)
   _=_:=by simp
 change ‖∑ aD∈F,term aD‖ /(n:ℝ)^2≤_
 calc
  _ ≤(∑ aD∈F, ‖term aD‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  _ = ∑ aD∈F,
    (‖term aD‖ /(n:ℝ)^2):=by
   rw[Yt]
  _ ≤ ∑ aD∈F,
   ‖aW
    b8 aD‖ :=ZP EU
lemma z4
  (b8:ℕ) (lower :ℕ→ℕ)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖kL
     b8 lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 exact Zq
  (Eventually.of_forall fun n=>by positivity)
  (Bz
    b8 lower kM a d ha hd τ ell)
  (A6
    b8)
lemma w9
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d:ℕ) (τ ell:ℝ):
  ∀ᶠ n : ℕ in atTop,
   kN
     b8 lower a d n τ ell=
    kJ
      b8 lower a d n τ ell+
     kL
      b8 lower a d n τ ell:=by
 filter_upwards
  [(tendsto_atTop.1 jq 1)] with n n9
 have Ri:c8 n^6≤
   aE n:=by
  unfold aE
  exact Xd n9 (by norm_num)
 have Mv:c8 n^6/2≤
  aE n/2:=Tn Ri
 have abb :
   Finset.Icc 1 (aE n/2)=
    (Finset.Icc 1 (c8 n^6/2))∪
      (ZM (c8 n^6/2+1)
        (aE n/2)):=by
  ext aD
  simp only[ZK,WV]
  omega
 have BL :
   Disjoint
    (ZM 1 (c8 n^6/2))
    (ZM (c8 n^6/2+1)
      (aE n/2)):=by
  apply XX.mpr
  intro aD iQ jP
  have alO:=(ZK.mp iQ).2
  have akJ:=(ZK.mp jP).1
  omega
 unfold kN
  kJ
  kL
 rw[abb,WT BL]
lemma BG
  (b8:ℕ) (lower :ℕ→ℕ)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖kN
     b8 lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 have Mv:=
  zY
   b8 lower kM a d ha hd τ ell
 have qC:=
  z4
   b8 lower kM a d ha hd τ ell
 have vW :
   Tendsto
    (fun n :ℕ=>
     ‖kJ
          b8 lower a d n τ ell‖ /(n:ℝ)^2+
      ‖kL
          b8 lower a d n τ ell‖ /(n:ℝ)^2)
    atTop (nhds 0):=by
  simpa using Mv.add qC
 refine Zq
  (Eventually.of_forall fun n=>by positivity) ?_ vW
 filter_upwards
  [w9
   b8 lower a d τ ell] with n Io
 rw[Io]
 calc
  ‖kJ
    b8 lower a d n τ ell+
   kL
    b8 lower a d n τ ell‖ /(n:ℝ)^2≤
   (‖kJ
      b8 lower a d n τ ell‖ +
     ‖kL
      b8 lower a d n τ ell‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
  _=_:=by ring
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma mo
  (S:Finset ℕ)
  (aD jc left right a d:ℕ)
  (aP dD:ℤ)
  (bR:0<aD)
  (aR:∀ p∈S,p.Prime):
  jh
    (aF S aD)
    jc left right a d
    (f9 S
      (aD,aP,dD))=
   dH jc left right a d
    ((aP:ℝ)/ aD -
      (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)):=by
 have dK:=tw
  S aD aP dD 0 bR aR
 simp only[X0,add_zero,zero_mul]at dK
 unfold jh
  dH
 rw[dK]
 unfold f9
 dsimp
 congr 2<;>congr 1<;>ring
lemma FZ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD:ℕ)
  (aP:ℕ)
  (bR:0<aD)
  (aR:∀ p∈S,p.Prime):
  (∑ dD ∈ ZC (∏ p∈S,p),
    cZ S b target a d
     (aD,(aP:ℤ),(dD:ℤ)))=
    (((∏ p ∈ S,p):ℕ):ℂ)*
      (∑ bF ∈ g8
        S b target a d aD,
         dH
          bF.1 bF.2.1 bF.2.2 a d
           ((aP:ℝ)/ aD))*
        (1 /((aF
          S aD).totient:ℂ))^3:=by
 classical
 have k7:=
  qv
   S b target a d aD (aP:ℤ) 0
   (fun _=> (1:ℂ)) aR
 simp only[Zw,X0,add_zero,
  one_mul]at k7
 change
  (∑ dD ∈ ZC (∏ p∈S,p),
    (∑ bF ∈ cE
      S b target a d aD,
       jh
        (aF S aD)
        bF.1 bF.2.1 bF.2.2 a d
        (f9 S
          (aD,(aP:ℤ),(dD:ℤ))))*
       (1 /((aF
         S aD).totient:ℂ))^3)=_
 simp_rw[mo
  S aD _ _ _ a d _ _ bR aR]
 simp only[Zw]
 rw[← Z1]
 rw[show
  (cE
       S b target a d aD).filter
       (fun bF=>
         (a *bF.2.1+bF.1) % (∏ p∈S,p)=
           (2*d*bF.2.2) % (∏ p∈S,p))=
       g8
         S b target a d aD by rfl]at k7
 have adi (bF:ℕ×ℕ×ℕ):
   GoldbachChain.e
       (((g7
         bF.1 bF.2.1 bF.2.2 a d:ℝ)*
          aP)/ aD)=
       dH
         bF.1 bF.2.1 bF.2.2 a d
          ((aP:ℝ)/ aD):=by
  rw[kT]
  congr 1
  ring
 simp_rw[adi]at k7
 rw[k7]
lemma Nj
  (jc left right a d:ℕ) (center :ℝ) (pN:ℤ):
  dH
    jc left right a d (center+(pN:ℝ))=
   dH
    jc left right a d center :=by
 rw [kT,
  kT]
 have aix :
   (g7
      jc left right a d:ℝ)*(center+(pN:ℝ))=
     (g7
       jc left right a d:ℝ)*center+
       ((g7
         jc left right a d*pN:ℤ):ℝ):=by
  push_cast
  ring
 rw [aix, ← GoldbachChain.LH,
  GoldbachChain.MinorArc.aaM,mul_one]
lemma qQ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d:ℕ)
  (bT other :fO)
  (pN:ℤ)
  (bR:bT.1= other.1)
  (gT:0<bT.1)
  (aR:∀ p∈S,p.Prime)
  (dK :bY (∏ p∈S,p)
    bT.1 bT.2.1 bT.2.2=
   bY (∏ p∈S,p)
    other.1 other.2.1 other.2.2+(pN:ℝ)):
  cZ S b target a d bT=
   cZ S b target a d other :=by
 rcases bT with ⟨aD,aP,dD⟩
 rcases other with ⟨acz,aaL,adq⟩
 dsimp at bR gT dK⊢
 subst acz
 unfold cZ
 dsimp
 apply congrArg
  (fun value:ℂ=>value *
   (1 /((aF
     S aD).totient:ℂ))^3)
 apply ZG rfl
 intro bF k5
 rw [mo
  S aD bF.1 bF.2.1 bF.2.2 a d
   aP dD gT aR,
  mo
   S aD bF.1 bF.2.1 bF.2.2 a d
       aaL adq gT aR]
 have qU :
   (aP : ℝ)/ aD -
        (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)=
       ((aaL:ℝ)/ aD -
         (adq:ℝ)/(((∏ p∈S,p):ℕ):ℝ))+
           (pN:ℝ):=by
  simpa[bY] using dK
 rw[qU,Nj]
lemma GC
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d bD aZ:ℕ)
  (r4 wC:jd
   (∏ p∈S,p) bD)
  (aR:∀ p∈S,p.Prime)
  (dM:0<bD)
  (iO:r4.val=0)
  (m_:wC.val=1):
  cZ S b target a d
    (bU
      (∏ p∈S,p) bD aZ r4)=
   cZ S b target a d
    (bU
      (∏ p∈S,p) bD aZ wC):=by
 let W:ℕ:=∏ p∈S,p
 have hW:0<W:=
  ZL fun p hp=> (aR p hp).pos
 let KV:=bU
  W bD aZ r4
 let P8:=bU
  W bD aZ wC
 have acA:KV.1=1:=by
  apply jE
   W bD aZ r4 (1,(0:ℤ),(0:ℤ)) hW
  · exact nS W bD hW dM
  · simp[bY,iO]
  · simp
 have QI:P8.1=1:=by
  apply jE
   W bD aZ wC (1,(1:ℤ),(0:ℤ)) hW
  · exact tK W bD hW dM
  · simp[bY,m_]
  · simp
 apply qQ
  S b target a d KV P8 (-1)
 · exact acA.trans QI.symm
 · omega
 · exact aR
 · rw [(f5
    W bD aZ r4).2.1,
    (f5
      W bD aZ wC).2.1,
    iO,m_]
   norm_num
lemma qK
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD:ℕ)
  (bR:0<aD)
  (aR:∀ p∈S,p.Prime):
  (∑ aP ∈ (ZC aD).filter
     (fun aP=>ZQ aP aD =1),
    ∑ dD ∈ZC (∏ p∈S,p),
     cZ S b target a d
      (aD,(aP:ℤ),(dD:ℤ)))=
    (∑ aP ∈ (ZC aD).filter
       (fun aP=>ZQ aP aD =1),
      ∑ dD ∈ ZC (∏ p∈S,p),
       ∑ bF ∈ cE
         S b target a d aD,
        dH
         bF.1 bF.2.1 bF.2.2 a d
          ((aP:ℝ)/ aD -
            (dD:ℝ)/(((∏ p∈S,p):ℕ):ℝ)))/
      (ZT (aF
        S aD):ℂ)^3:=by
 unfold cZ
 simp_rw[mo
  S aD _ _ _ a d _ _ bR aR]
 simp only[Zw]
 simp_rw[← Z1]
 simp[div_eq_mul_inv]
lemma HW
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d outside:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (had:ZD a d)
  (jM:target< ∏ p∈S,p)
  (eO:∀ p∈S,¬ p∣target)
  (hb:∀ p∈S,¬ p∣b p)
  (f8:0<outside)
  (cI:ZD (∏ p∈S,p) outside)
  (sL:ZD outside (2*a*d)):
  (∑ aP ∈(ZC outside).filter
     (fun aP=>ZQ aP outside=1),
    ∑ dD ∈ZC (∏ p∈S,p),
     cZ S b target a d
      (outside,(aP:ℤ),(dD:ℤ)))=
    (((a :ℂ)*d*
      (b9 S target b a d:ℂ))/
       (ZT (∏ p∈S,p):ℂ))*
      ((ZF outside:ℂ)/
        (ZT outside:ℂ)^2):=by
 rw [qK
  S b target a d outside f8 (fun p hp=> (aR p hp).1)]
 exact Dp
  S b target a d outside aR ha hd had
   jM eO hb f8 cI sL
lemma EI
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d outside:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (had:ZD a d)
  (jM:target< ∏ p∈S,p)
  (eO:∀ p∈S,¬ p∣target)
  (hb:∀ p∈S,¬ p∣b p)
  (f8:0<outside)
  (vh:ZD 2 outside)
  (cI:ZD (∏ p∈S,p) outside)
  (sL:ZD outside (2*a*d)):
  (∑ aP ∈(ZC (2* outside)).filter
     (fun aP=>ZQ aP (2* outside)=1),
    ∑ dD ∈ZC (∏ p∈S,p),
     cZ S b target a d
      (2* outside,(aP:ℤ),(dD:ℤ)))=
    (((a :ℂ)*d*
      (b9 S target b a d:ℂ))/
       (ZT (∏ p∈S,p):ℂ))*
      ((ZF outside:ℂ)/
        (ZT outside:ℂ)^2):=by
 rw [qK
  S b target a d (2* outside) (by omega)
   (fun p hp=> (aR p hp).1)]
 exact A4
  S b target a d outside aR ha hd had
   jM eO hb f8 vh cI sL
def fD
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d aD aZ:ℕ)
  (τ ell:ℝ):ℂ:=
 ∑ aP ∈ (ZC aD).filter
   (fun aP=>ZQ aP aD =1),
  ∑ dD ∈ ZC (∏ p∈S,p),
   ∫ α in dL
     (∏ p∈S,p) aZ aD aP dD,
    cQ
     S b n target a d τ ell
      (aD,(aP:ℤ),(dD:ℤ)) α
def gd
  (a d n aD aZ:ℕ)
  (τ ell:ℝ):ℂ:=
 ∫ β in Zy
   (1/((aD:ℝ)*((aZ:ℝ)+1)))
   (1 - 1/((aD:ℝ)*((aZ:ℝ)+1))),
  b6 a d n τ ell β
lemma jC
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d aD aZ:ℕ)
  (τ ell:ℝ)
  (bR:0<aD)
  (k6:0<aZ):
  fD
    S b n target a d aD aZ τ ell=
   (∑ aP ∈ (ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dD ∈ZC (∏ p∈S,p),
      cZ S b target a d
       (aD,(aP:ℤ),(dD:ℤ)))*
     (((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2 *d)).card:ℂ) -
         gd
          a d n aD aZ τ ell):=by
 unfold fD
 calc
  (∑ aP ∈ (ZC aD).filter
     (fun aP=>ZQ aP aD =1),
    ∑ dD ∈ ZC (∏ p∈S,p),
     ∫ α in dL
       (∏ p∈S,p) aZ aD aP dD,
      cQ
       S b n target a d τ ell
        (aD,(aP:ℤ),(dD:ℤ)) α)=
    ∑ aP ∈ (ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dD ∈ ZC (∏ p∈S,p),
      cZ S b target a d
       (aD,(aP:ℤ),(dD:ℤ))*
       (((dN
         (cW a n)
         (cP d n)
         (c_ τ ell n)
         a (2*d)).card:ℂ) -
         gd
           a d n aD aZ τ ell):=by
    apply ZG rfl
    intro aP fG
    apply ZG rfl
    intro dD pJ
    simpa [lB,
     gd] using
      zj
          S b n target a d aZ τ ell
           (aD,(aP:ℤ),(dD:ℤ))
             bR k6
  _ =_:=by
    simp_rw[← Z1]
lemma vT
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ:ℕ)
  (τ ell:ℝ)
  (r4 wC:jd
   (∏ p∈S,p) bD)
  (aR:∀ p∈S,p.Prime)
  (dM:0<bD)
  (k6:0<aZ)
  (iO:r4.val=0)
  (m_:wC.val=1):
  (∫ α in ZR (0:ℝ) 1∩
     cD (∏ p∈S,p) aZ
      (aY (∏ p∈S,p) bD)
          r4.val,
    cQ
     S b n target a d τ ell
      (bU
          (∏ p∈S,p) bD aZ r4) α)+
  (∫ α in ZR (0:ℝ) 1∩
     cD (∏ p∈S,p) aZ
      (aY (∏ p∈S,p) bD)
          wC.val,
    cQ
     S b n target a d τ ell
      (bU
          (∏ p∈S,p) bD aZ wC) α)=
    cZ S b target a d
     (bU
       (∏ p∈S,p) bD aZ r4)*
     (((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2*d)).card:ℂ) -
       gd
          a d n 1 aZ τ ell):=by
 let W:ℕ:=∏ p∈S,p
 let KV:=bU
  W bD aZ r4
 let P8:=bU
  W bD aZ wC
 let Ak:= cZ
  S b target a d KV
 let d5:ℝ:=1/((aZ:ℝ)+1)
 let smooth:=b6 a d n τ ell
 have hW:0<W:=
  ZL fun p hp=> (aR p hp).pos
 have sL:cZ
   S b target a d KV=
   cZ
    S b target a d P8:=
  GC
   S b target a d bD aZ r4 wC
    aR dM iO m_
 have ahB (α:ℝ):
   cQ
    S b n target a d τ ell KV α=
    Ak*smooth α:=by
  rw [n6,
   (f5
     W bD aZ r4).2.1,
   iO]
  simp[Ak,smooth]
 have aiy (α:ℝ):
   cQ
    S b n target a d τ ell P8 α=
    Ak*smooth α:=by
  rw [n6,
   (f5
     W bD aZ wC).2.1,
   m_, ← sL]
  have Oy:=
   qz a d n τ ell
    (α - 1)
  have pJ:smooth (α - 1)=smooth α:=by
   simpa[smooth] using Oy.symm
  change Ak*smooth (α - 1)=Ak*smooth α
  rw[pJ]
 have r8:0≤d5:=by
  dsimp[d5]
  positivity
 have ac7:d5<1:=by
  dsimp[d5]
  apply (Ve (by positivity:
   (0:ℝ)< (aZ:ℝ)+1)).mpr
  have gT:(0:ℝ)<aZ:=by
   exact_mod_cast k6
  linarith
 have oI:2*d5≤1:=by
  calc
   2 *d5=2/((aZ:ℝ)+1):=by
    dsimp[d5]
    ring
   _ ≤ 1:=by
    apply (UR (by positivity)).mpr
    have gT:(1:ℝ)≤aZ:=by
     exact_mod_cast k6
    linarith
 rw [iO,m_,
  oT
   W bD aZ hW dM,
  pH
   W bD aZ hW dM]
 change
  (∫ α in ZR (0:ℝ) 1∩
    Metric.closedBall (0:ℝ) d5,
     cQ
      S b n target a d τ ell KV α)+
  (∫ α in ZR (0:ℝ) 1∩
    Metric.closedBall (1:ℝ) d5,
     cQ
      S b n target a d τ ell P8 α)=_
 calc
  _ =
   (∫ α in ZR (0:ℝ) 1∩
     ZO (0:ℝ) d5,
      Ak*smooth α)+
   (∫ α in ZR (0:ℝ) 1∩
     ZO (1:ℝ) d5,
      Ak*smooth α):=by
   congr 1
   · apply setIntegral_congr_fun
      (measurableSet_Ioc.inter Ym.measurableSet)
     intro α oE
     exact ahB α
   · apply setIntegral_congr_fun
      (measurableSet_Ioc.inter Ym.measurableSet)
     intro α oE
     exact aiy α
  _ = Ak *
    ((∫ α in ZR (0:ℝ) 1∩
           ZO (0:ℝ) d5,smooth α)+
      (∫ α in ZR (0:ℝ) 1∩
           ZO (1:ℝ) d5,smooth α)):=by
   rw [Yd,
    Yd]
   ring
  _ = Ak*
    (∫ α in Zy (-d5) d5,smooth α):=by
   rw [Bq
    a d n τ ell d5 r8 ac7]
  _ = _:=by
   rw [kV
    a d n τ ell d5 r8 oI]
   simp[Ak,KV,W,d5,
    gd]
lemma BH
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d outside aZ:ℕ)
  (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (had:ZD a d)
  (jM:target< ∏ p∈S,p)
  (eO:∀ p∈S,¬ p∣target)
  (hb:∀ p∈S,¬ p∣b p)
  (f8:0<outside)
  (cI:ZD (∏ p∈S,p) outside)
  (sL:ZD outside (2*a*d))
  (k6:0<aZ):
  fD
    S b n target a d outside aZ τ ell=
   ((((a : ℂ)*d*
     (b9 S target b a d:ℂ))/
      (ZT (∏ p∈S,p):ℂ))*
     ((ZF outside:ℂ)/
       (ZT outside:ℂ)^2))*
     (((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2 *d)).card:ℂ) -
         gd
          a d n outside aZ τ ell):=by
 rw [jC
  S b n target a d outside aZ τ ell f8 k6,
  HW
   S b target a d outside aR ha hd had
    jM eO hb f8 cI sL]
lemma zv
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d outside aZ:ℕ)
  (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p)
  (hd:d∣∏ p∈S,p)
  (had:ZD a d)
  (jM:target< ∏ p∈S,p)
  (eO:∀ p∈S,¬ p∣target)
  (hb:∀ p∈S,¬ p∣b p)
  (f8:0<outside)
  (vh:ZD 2 outside)
  (cI:ZD (∏ p∈S,p) outside)
  (sL:ZD outside (2*a*d))
  (k6:0<aZ):
  fD
    S b n target a d (2* outside) aZ τ ell=
   ((((a : ℂ)*d*
     (b9 S target b a d:ℂ))/
      (ZT (∏ p∈S,p):ℂ))*
     ((ZF outside:ℂ)/
       (ZT outside:ℂ)^2))*
     (((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2 *d)).card:ℂ) -
         gd
          a d n (2* outside) aZ τ ell):=by
 rw [jC
  S b n target a d (2* outside) aZ τ ell (by omega) k6,
  EI
   S b target a d outside aR ha hd had
    jM eO hb f8 vh cI sL]
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
lemma J9
  (left center j8:Finset ℕ) (a c:ℕ):
  (dN left center j8 a c).card≤
    left.card*center.card:=by
 classical
 calc
  (dN left center j8 a c).card≤
     (left.product center).card:=by
    apply Vm
     (fun bF:ℕ×(ℕ×ℕ)=> (bF.1,bF.2.1))
    · intro bF k5
      obtain ⟨jV,_⟩:=
       ZB.mp (YD.mp k5)
      obtain ⟨iQ,aeJ⟩:=ZH.mp jV
      exact YD.mpr
       (ZH.mpr
         ⟨iQ,(ZH.mp aeJ).1⟩)
    · intro first ko je kA nW
      obtain ⟨_,adW⟩:=
       ZB.mp (YD.mp ko)
      obtain ⟨_,ajL⟩:=
       ZB.mp (YD.mp kA)
      have iQ:first.1=je.1:=
       congrArg (fun pair :ℕ×ℕ=>pair.1) nW
      have dK:first.2.1=je.2.1:=
       congrArg (fun pair :ℕ×ℕ=>pair.2) nW
      rw[iQ,dK]at adW
      have nO:first.2.2=je.2.2:=by omega
      exact XQ iQ (XQ dK nO)
  _=_:=Wq _ _
lemma Gm
  (a d n:ℕ) (τ ell:ℝ):
  (dN
    (cW a n)
    (cP d n)
    (c_ τ ell n)
    a (2*d)).card≤n^2:=by
 have iQ:
   (cW a n).card≤n:=by
  simpa[cW] using
   XT n (2*a)
 have jP:
   (cP d n).card≤n:=by
  simpa[cP] using
   XT n (4*d)
 calc
  _ ≤ (cW a n).card*
    (cP d n).card:=
   J9 _ _ _ _ _
  _≤n*n:=Nat.mul_le_mul iQ jP
  _=n^2:=(pow_two n).symm
def lV
  (S:Finset ℕ) (b:ℕ→ℕ) (target:ℕ):ℝ:=
 ∑ a ∈ (∏ p∈S,p).divisors,
  ∑ d ∈(∏ p∈S,p).divisors,
   b9 S target b a d*
    (a:ℝ)*d
lemma EK
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target:ℕ) (τ ell:ℝ):
  fF S b n target τ ell≤
   lV S b target *
    (n:ℝ)^2:=by
 unfold fF
  lV
 simp_rw[Z1]
 apply ZP
 intro a ha
 apply ZP
 intro d hd
 have u9:
   ((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2*d)).card:ℝ)≤(n:ℝ)^2:=by
  exact_mod_cast Gm
   a d n τ ell
 have vk:
   0 ≤b9 S target b a d*
       (a:ℝ)*d:=by
  exact mul_nonneg
   (mul_nonneg
     (ow S target b a d)
     (by positivity)) (by positivity)
 exact mul_le_mul_of_nonneg_left u9 vk
lemma GD
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target:ℕ) (τ ell:ℝ):
  0 ≤fF
   S b n target τ ell:=by
 unfold fF
 apply XU
 intro a ha
 apply XU
 intro d hd
 have PY:= ow
  S target b a d
 positivity
def gJ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target:ℕ) (τ ell:ℝ):ℝ:=
 j6
   (2*(∏ p∈S,p)) (aE n)*
  (fF
    S b n target τ ell/
    (((∏ p∈S,p).totient:ℕ):ℝ))
lemma Ci
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target:ℕ) (τ ell:ℝ):
  gJ S b n target τ ell -
    jB S b n target τ ell=
   (j6
      (2*(∏ p∈S,p)) (aE n) -
     2 *g5
      (2*(∏ p∈S,p)) (aE n))*
     (fF
       S b n target τ ell/
       (((∏ p∈S,p).totient:ℕ):ℝ)):=by
 unfold gJ
  jB
  m5
  g5
 ring
lemma El
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target:ℕ) (τ ell:ℝ)
  (hn:0<n):
  |gJ S b n target τ ell -
    jB S b n target τ ell| /
    (n:ℝ)^2≤
   |j6
     (2*(∏ p∈S,p)) (aE n) -
    2 *g5
     (2*(∏ p∈S,p)) (aE n)| *
    (lV S b target/
      (((∏ p∈S,p).totient:ℕ):ℝ)):=by
 let mass:= fF
  S b n target τ ell
 let bound:=lV S b target
 let phi:ℝ:=(((∏ p∈S,p).totient:ℕ):ℝ)
 let Q5 :=j6
  (2 * (∏ p∈S,p)) (aE n) -
    2 *g5
     (2*(∏ p∈S,p)) (aE n)
 have Rg:(0:ℝ)<n:=by exact_mod_cast hn
 have RO:0≤ mass:=
  GD
   S b n target τ ell
 have oP:mass /(n:ℝ)^2≤bound:=
  (div_le_iff₀ (UL Rg)).mpr
    (EK
      S b n target τ ell)
 have aax:mass /(n:ℝ)^2/phi≤bound/phi:=
  div_le_div_of_nonneg_right oP (by dsimp[phi]; positivity)
 rw[Ci]
 change |Q5*(mass /phi)| /(n:ℝ)^2≤
  |Q5| *(bound/phi)
 rw[abs_mul,abs_of_nonneg (div_nonneg RO (by dsimp[phi]; positivity))]
 calc
  |Q5| *(mass /phi)/(n:ℝ)^2=
   |Q5| *(mass /(n:ℝ)^2/phi):=by ring
  _≤_:=mul_le_mul_of_nonneg_left aax (abs_nonneg _)
lemma r6
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target:ℕ) (τ ell:ℝ):
  Tendsto
   (fun n :ℕ=>
    |gJ S b n target τ ell -
     jB S b n target τ ell| /
         (n:ℝ)^2)
   atTop (nhds 0):=by
 have afy:=
  y9
   (2*(∏ p∈S,p))
 have aiz :
   Tendsto
    (fun n : ℕ=>
     |j6
      (2 * (∏ p∈S,p)) (aE n) -
          2 *g5
           (2*(∏ p∈S,p)) (aE n)|)
    atTop (nhds 0):=by
  simpa using afy.abs
 have sw:=aiz.mul_const
  (lV S b target/
    (((∏ p∈S,p).totient:ℕ):ℝ))
 apply Zq
  (Zl fun n=>by positivity)
  _ (by simpa using sw)
 filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
 exact El
  S b n target τ ell hn
def nZ : Prop :=
 ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J:ℕ) (τ ell:ℝ),
  (∀ p∈S,p.Prime∧3<p∧J<p∧b p % p≠0)→
  0 < τ → 0 < ell→τ+ell< (1:ℝ)/10→
    ∀ target ∈ fo S b J,
     Tendsto
      (fun n : ℕ=>
       |gN S b n J target
            (aE n)
            (bZ
              (fun m=>ZU (τ*(m:ℝ))) n)
            τ ell -
        gJ
            S b n target τ ell| /(n:ℝ)^2)
      atTop (nhds 0)
lemma oL
  (t6 old abQ:ℕ→ℝ)
  (mD :
    Tendsto
     (fun n:ℕ=> |t6 n - abQ n| /(n:ℝ)^2)
     atTop (nhds 0))
  (akK :
    Tendsto
     (fun n:ℕ=> |abQ n - old n| /(n:ℝ)^2)
     atTop (nhds 0)):
  Tendsto
    (fun n:ℕ=> |t6 n - old n| /(n:ℝ)^2)
    atTop (nhds 0):=by
 apply Zq
  (Zl fun n=>by positivity)
  (Zl fun n=>?_)
  (by simpa using mD.add akK)
 have abt:=abs_sub_le (t6 n) (abQ n) (old n)
 simpa[add_div] using
  (div_le_div_of_nonneg_right abt (by positivity:
    0≤(n:ℝ)^2))
lemma KW :
  nZ ↔
   pZ:=by
 constructor
 · intro ahC S b J τ ell aR k_ j3 jG target eO
   exact oL
     (fun n =>gN
       S b n J target (aE n)
         (bZ
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell)
     (fun n=>jB S b n target τ ell)
     (fun n=>gJ S b n target τ ell)
     (ahC S b J τ ell aR k_ j3 jG target eO)
     (r6
       S b target τ ell)
 · intro ag5 S b J τ ell aR k_ j3 jG target eO
   apply oL
     (fun n =>gN
       S b n J target (aE n)
         (bZ
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell)
     (fun n=>gJ S b n target τ ell)
     (fun n=>jB S b n target τ ell)
     (ag5 S b J τ ell aR k_ j3 jG target eO)
   simpa only[abs_sub_comm] using
    r6
     S b target τ ell
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def jA
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target P Q:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ p ∈ S,p).divisors,
  ∑ d ∈ (∏ p ∈S,p).divisors,
   ∑ center ∈
    (cV (∏ p∈S,p)
      (aY (∏ p∈S,p) P)).attach,
    (∫ α in ZR (0:ℝ) 1∩
       cD (∏ p∈S,p) Q
        (aY (∏ p∈S,p) P) center.val,
      cQ
       S b n target a d τ ell
       (bU
         (∏ p∈S,p) P Q center) α).re
def jw
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target P Q:ℕ) (τ ell:ℝ):ℝ:=
 ∑ a ∈ (∏ p ∈ S,p).divisors,
  ∑ d ∈ (∏ p ∈S,p).divisors,
   ∑ center ∈
    (cV (∏ p∈S,p)
      (aY (∏ p∈S,p) P)).attach,
    (∫ α in ZR (0:ℝ) 1∩
       cD (∏ p∈S,p) Q
        (aY (∏ p∈S,p) P) center.val,
      eJ
       S b n J target a d τ ell
       (bU
         (∏ p∈S,p) P Q center) α).re
lemma zA
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n J target P Q:ℕ) (τ ell:ℝ):
  kZ
    S b n J target P Q τ ell=
   jA
     S b n target P Q τ ell+
    jw
     S b n J target P Q τ ell:=by
 classical
 unfold kZ
  jA
  jw
 simp_rw[← WX]
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 apply ZG rfl
 intro center dK
 let W:ℕ:=∏ p∈S,p
 let nF:Set ℝ:=ZR (0:ℝ) 1∩
  cD W Q
   (aY W P) center.val
 let bT:=bU
  W P Q center
 have QV:IntegrableOn
   (cQ
       S b n target a d τ ell bT)
   nF volume:=
  (u6
    S b n target a d τ ell bT).integrableOn_Ioc.mono_set
       Zu
 have KI:IntegrableOn
   (eJ
       S b n J target a d τ ell bT)
   nF volume:=
  (oq
    S b n J target a d τ ell bT).integrableOn_Ioc.mono_set
       Zu
 rw[W7 QV KI]
 rfl
lemma A7
  (S:Finset ℕ) (b:ℕ→ℕ)
  (lower :ℕ→ℕ) (κ:ℝ)
  (aR:∀ p∈S,p.Prime)
  (tj:0<κ)
  (jZ:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ)):
  ∀ᶠ n : ℕ in atTop,
   ∀ (J target a d:ℕ) (τ ell:ℝ),
    c7 τ ell n≤n→
    ∀ center : jd
         (∏ p∈S,p) (aE n),
        |(∫ α in ZR (0:ℝ) 1∩
          cD (∏ p∈S,p)
              (bZ lower n)
              (aY (∏ p∈S,p)
                (aE n)) center.val,
          eJ
              S b n J target a d τ ell
              (bU
                (∏ p∈S,p) (aE n)
                (bZ lower n) center) α).re| /
              (n:ℝ)^2≤
         (2 /κ)*(((∏ p∈S,p):ℕ):ℝ)^3*
           (aE n:ℝ)^5*
           (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2):=by
 classical
 filter_upwards
  [oO
   lower κ tj jZ (∏ p∈S,p)] with n aaI
 intro J target a d τ ell jO center
 let W:ℕ:=∏ p∈S,p
 let P:ℕ:=aE n
 let Q:ℕ:=bZ lower n
 let bT:=bU
  W P Q center
 have ac6:= f5
  W P Q center
 have Dk:=dG
  W P bT ac6.1
 rw[ac6.2.2]
 let nF:Set ℝ:=ZR (0:ℝ) 1∩
  dL W Q bT.1 bT.2.1 bT.2.2
 let uO:ℝ→ℂ:=eJ
  S b n J target a d τ ell bT
 let E:ℝ:=(((W*P)^3:ℕ):ℝ)*
  ((P:ℝ)*ZE n*((n:ℝ)*ZE n)^2)
 have LZ:∀ α∈nF, ‖uO α‖ ≤E:=by
  intro α oE
  dsimp[uO,E,W,P]
  unfold eJ
  exact Jx
   S b n J target a d bT.1 (aE n)
   τ ell α Dk.1 Dk.2 aR jO
 have aau:MeasurableSet nF:=
  measurableSet_Ioc.inter Ym.measurableSet
 have adR:volume nF< ⊤:=
  (measure_mono Zu).trans_lt measure_Ioc_lt_top
 have O6:IntegrableOn (fun α=> ‖uO α‖)
   nF volume:=
  (oq
    S b n J target a d τ ell bT).norm.integrableOn_Ioc.mono_set
       Zu
 have PV : ‖∫ α in nF,uO α‖ ≤
   (volume nF).toReal*E:=by
  calc
   ‖∫ α in nF,uO α‖ ≤
        ∫ α in nF, ‖uO α‖ :=
       Y8 _
   _ ≤ ∫ _α in nF,E:=by
       apply setIntegral_mono_on O6
        (integrableOn_const adR.ne) aau
       exact LZ
   _ =_:=by
       rw[setIntegral_const,smul_eq_mul]
       rfl
 have bR:(1:ℝ)≤(bT.1:ℝ):=by
  exact_mod_cast Dk.1
 have adX:κ≤κ*(bT.1:ℝ):=by nlinarith
 have agv:=aaI bT.1 Dk.1
  bT.2.1 bT.2.2
 rw[Set.inter_comm]at agv
 have Rb:(volume nF).toReal*n≤
   2*(P:ℝ)/κ:=
  agv.trans
   (Ww (by positivity) tj adX)
 change |(∫ α in nF,uO α).re| /
  (n:ℝ)^2≤_
 calc
   |(∫ α in nF,uO α).re| /(n:ℝ)^2≤
       ‖∫ α in nF,uO α‖ /(n:ℝ)^2:=
    div_le_div_of_nonneg_right
       (Xk _) (Yb _)
   _ ≤((volume nF).toReal*E)/(n:ℝ)^2:=
    div_le_div_of_nonneg_right PV (Yb _)
   _ = ((volume nF).toReal*n)*
       ((W :ℝ)^3*(P:ℝ)^4)*
         (((n:ℝ)*ZE (n:ℝ)^3)/
           (n:ℝ)^2):=by
    dsimp[E]
    push_cast
    ring
   _ ≤ (2 * (P:ℝ)/κ)*
       ((W :ℝ)^3*(P:ℝ)^4)*
         (((n:ℝ)*ZE (n:ℝ)^3)/
           (n:ℝ)^2):=by
    gcongr
   _ =_:=by
    dsimp[W,P]
    ring
def pW
  (S:Finset ℕ) (κ:ℝ) (n:ℕ):ℝ:=
 ((((∏ p∈S,p).divisors).card:ℝ)^2)*
   (((cV (∏ p∈S,p)
     (aY (∏ p∈S,p)
       (aE n))).card:ℝ)*
     ((2/κ)*(((∏ p∈S,p):ℕ):ℝ)^3*
       (aE n:ℝ)^5*
       (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2)))
lemma GF
  (S:Finset ℕ) (κ:ℝ) (tj:0<κ):
  Tendsto
   (fun n:ℕ=>pW S κ n)
   atTop (nhds 0):=by
 exact wS
  S κ tj
lemma vH
  (S:Finset ℕ) (b:ℕ→ℕ)
  (lower :ℕ→ℕ) (κ:ℝ)
  (aR:∀ p∈S,p.Prime)
  (tj:0<κ)
  (jZ:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (τ ell:ℝ) (k_:0≤τ) (j3:0≤ell)
  (jG:τ+ell<1):
  ∀ᶠ n : ℕ in atTop,∀ J target:ℕ,
   |jw
     S b n J target (aE n)
     (bZ lower n) τ ell| /
    (n :ℝ)^2≤
     pW S κ n:=by
 classical
 filter_upwards
  [A7
   S b lower κ aR tj jZ,
   eventually_gt_atTop (0:ℕ)] with n iJ hn
 intro J target
 obtain ⟨_,jO,_,_⟩:=
  oa
   S τ ell n aR hn k_ j3 jG
 let W:ℕ:=∏ p∈S,p
 let P:ℕ:=aE n
 let Q:ℕ:=bZ lower n
 let lJ:= cV W
  (aY W P)
 let Fy:ℝ:=(2/κ)*(W:ℝ)^3*(P:ℝ)^5*
  (((n:ℝ)*ZE (n:ℝ)^3)/(n:ℝ)^2)
 let qu : ℕ →ℕ→jd W P→ℝ:=
   fun a d center=>
    (∫ α in ZR (0:ℝ) 1∩
       cD W Q
        (aY W P) center.val,
       eJ
        S b n J target a d τ ell
        (bU
           W P Q center) α).re
 have abV (a d:ℕ) (center :jd W P):
   |qu a d center/(n:ℝ)^2| ≤Fy:=by
  rw[abs_div,abs_of_nonneg (Yb (n:ℝ))]
  exact iJ J target a d τ ell jO center
 have dK (a d :ℕ):
   |∑ center∈lJ.attach,
       qu a d center/(n:ℝ)^2| ≤
       ∑ PZ∈lJ.attach,Fy:=by
  calc
   |∑ center∈lJ.attach,
       qu a d center/(n:ℝ)^2| ≤
        ∑ center∈lJ.attach,
           |qu a d center/(n:ℝ)^2| :=
            YU _ _
   _ ≤∑ PZ∈lJ.attach,Fy:=by
       apply ZP
       intro center dK
       exact abV a d center
 have IZ (a :ℕ):
   |∑ d ∈W.divisors,
       ∑ center∈lJ.attach,
        qu a d center/(n:ℝ)^2| ≤
       ∑ d∈W.divisors,
        ∑ PZ∈lJ.attach,Fy:=by
  calc
   |∑ d ∈ W.divisors,
       ∑ center∈lJ.attach,
        qu a d center/(n:ℝ)^2| ≤
       ∑ d ∈W.divisors,
        |∑ center∈lJ.attach,
           qu a d center/(n:ℝ)^2| :=
        YU _ _
   _ ≤ ∑ d∈W.divisors,
        ∑ PZ∈lJ.attach,Fy:=by
       apply ZP
       intro d hd
       exact dK a d
 have aaE :
   |∑ a ∈ W.divisors,
       ∑ d ∈W.divisors,
        ∑ center∈lJ.attach,
           qu a d center/(n:ℝ)^2| ≤
       ∑ a ∈W.divisors,
        ∑ d∈W.divisors,
           ∑ PZ∈lJ.attach,Fy:=by
  calc
   |∑ a ∈ W.divisors,
       ∑ d ∈W.divisors,
        ∑ center∈lJ.attach,
           qu a d center/(n:ℝ)^2| ≤
       ∑ a ∈ W.divisors,
        |∑ d ∈W.divisors,
           ∑ center∈lJ.attach,
            qu a d center/(n:ℝ)^2| :=
        YU _ _
   _ ≤ ∑ a∈W.divisors,
        ∑ d∈W.divisors,
           ∑ PZ∈lJ.attach,Fy:=by
       apply ZP
       intro a ha
       exact IZ a
 calc
  |jw
       S b n J target P Q τ ell| /(n:ℝ)^2=
   |∑ a ∈ W.divisors,
       ∑ d ∈W.divisors,
        ∑ center∈lJ.attach,
           qu a d center/(n:ℝ)^2| :=by
   unfold jw
   change
       |∑ a ∈ W.divisors,
        ∑ d ∈W.divisors,
           ∑ center∈lJ.attach,
            qu a d center| /(n:ℝ)^2=_
   calc
       |∑ a ∈ W.divisors,
        ∑ d ∈W.divisors,
           ∑ center∈lJ.attach,
            qu a d center| /(n:ℝ)^2=
        |(∑ a ∈W.divisors,
           ∑ d ∈W.divisors,
            ∑ center∈lJ.attach,
             qu a d center)/(n:ℝ)^2| :=by
           rw[abs_div,abs_of_nonneg (Yb (n:ℝ))]
       _ =_:=by
        congr 1
        simp_rw[Yt]
  _ ≤ ∑ a ∈W.divisors,
        ∑ d∈W.divisors,
           ∑ PZ∈lJ.attach,Fy:=aaE
  _ =pW S κ n:=by
   unfold pW
   dsimp[W,P,lJ,Fy]
   simp
   ring
lemma A8
  (S:Finset ℕ) (b:ℕ→ℕ)
  (lower :ℕ→ℕ) (κ:ℝ)
  (aR:∀ p∈S,p.Prime)
  (tj:0<κ)
  (jZ:∀ᶠ n:ℕ in atTop,
   κ*(n:ℝ)≤(lower n:ℝ))
  (J target:ℕ) (τ ell:ℝ)
  (k_:0≤τ) (j3:0≤ell)
  (jG:τ+ell<1):
  Tendsto
   (fun n :ℕ=>
    |jw
         S b n J target (aE n)
         (bZ lower n) τ ell| /
     (n:ℝ)^2)
   atTop (nhds 0):=by
 apply Zq
 · exact Eventually.of_forall fun n=>
    div_nonneg (abs_nonneg _) (Yb _)
 · filter_upwards
    [vH
     S b lower κ aR tj jZ τ ell k_ j3 jG]
     with n hn
   exact hn J target
 · exact GF S κ tj
lemma Cj
  (S:Finset ℕ) (b:ℕ→ℕ)
  (J target:ℕ) (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n : ℕ=>
    |jw
         S b n J target (aE n)
         (bZ
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell| /
     (n:ℝ)^2)
   atTop (nhds 0):=by
 exact A8
  S b (fun m=>ZU (τ*(m:ℝ))) (τ/2)
  aR (by positivity)
  (lA τ k_)
  J target τ ell k_.le j3.le (by nlinarith)
lemma A9 (hOMAStop1:_root_.vX)
  (S:Finset ℕ) (b:ℕ→ℕ)
  (J target:ℕ) (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime)
  (eO:target∈fo S b J)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n : ℕ=>
    |gN
         S b n J target (aE n)
         (bZ
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell -
     jA
         S b n target (aE n)
         (bZ
           (fun m=>ZU (τ*(m:ℝ))) n) τ ell| /
           (n:ℝ)^2)
   atTop (nhds 0):=by
 have yI:=(y7 (hOMAStop1:=hOMAStop1))
  S b J target τ ell aR eO k_ j3 jG
 have KI:=Cj
  S b J target τ ell aR k_ j3 jG
 apply Zq
 · exact Eventually.of_forall fun n=>
    div_nonneg (abs_nonneg _) (Yb _)
 · exact Eventually.of_forall fun n=>by
    let P:=aE n
    let Q:=bZ
     (fun m=>ZU (τ*(m:ℝ))) n
    let t6:=gN
     S b n J target P Q τ ell
    let smooth:=jA
     S b n target P Q τ ell
    let Kq:=kZ
     S b n J target P Q τ ell
    let uO:=jw
     S b n J target P Q τ ell
    have Io:Kq=smooth+uO:=
     zA
      S b n J target P Q τ ell
    have BU:t6 - smooth=
      (t6 - Kq)+uO:=by
     rw[Io]
     ring
    change |t6 - smooth| /(n:ℝ)^2≤
     |t6 - Kq| /(n:ℝ)^2+
      |uO| /(n:ℝ)^2
    calc
     |t6 - smooth| /(n:ℝ)^2=
      |(t6 - Kq)+uO| /(n:ℝ)^2:=by
       rw[BU]
     _ ≤ (|t6 - Kq| + |uO|)/(n:ℝ)^2:=
      div_le_div_of_nonneg_right
       (abs_add_le _ _) (Yb _)
     _=_:=by ring
 · simpa using yI.add KI
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def jU
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 k9 b8 lower a d n τ ell+
  kN b8 lower a d n τ ell
lemma yD
  (b8:ℕ) (lower :ℕ→ℕ)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (a d:ℕ) (ha:0<a) (hd:0<d)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖jU
     b8 lower a d n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 have vh:=C4
  b8 lower kM a d ha hd τ ell
 have Qy:=BG
  b8 lower kM a d ha hd τ ell
 have vW :
   Tendsto
    (fun n :ℕ=>
     ‖k9
          b8 lower a d n τ ell‖ /(n:ℝ)^2+
      ‖kN
          b8 lower a d n τ ell‖ /(n:ℝ)^2)
    atTop (nhds 0):=by
  simpa using vh.add Qy
 apply Zq
  (Eventually.of_forall fun n=>by positivity)
  (Eventually.of_forall fun n=>?_) vW
 unfold jU
 calc
  _ ≤(‖k9
     b8 lower a d n τ ell‖ +
    ‖kN
     b8 lower a d n τ ell‖)/(n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
  _=_:=by ring
def k3
  (S:Finset ℕ) (b:ℕ→ℕ) (target:ℕ)
  (lower :ℕ→ℕ) (n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ a ∈ (∏ p∈S,p).divisors,
  ∑ d ∈ (∏ p∈S,p).divisors,
   (((b9 S target b a d*
     (a:ℝ)*d/(((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
     jU
      (2*(∏ p∈S,p)) lower a d n τ ell
lemma GI
  (S:Finset ℕ) (b:ℕ→ℕ) (target:ℕ)
  (lower :ℕ→ℕ) (n:ℕ) (τ ell:ℝ):
  ‖k3
   S b target lower n τ ell‖ /(n:ℝ)^2≤
   ∑ a ∈ (∏ p ∈S,p).divisors,
    ∑ d ∈ (∏ p∈S,p).divisors,
     ‖b9 S target b a d*
      (a :ℝ)*d/
       (((∏ p∈S,p).totient:ℕ):ℝ)‖ *
      (‖jU
        (2 *(∏ p∈S,p)) lower a d n τ ell‖ /
          (n:ℝ)^2):=by
 unfold k3
 calc
  _ ≤
    (∑ a ∈ (∏ p∈S,p).divisors,
      ‖∑ d ∈ (∏ p∈S,p).divisors,
       (((b9 S target b a d*
         (a :ℝ)*d/
          (((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
         jU
          (2*(∏ p∈S,p)) lower a d n τ ell‖)/
         (n:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  _ ≤
    (∑ a ∈ (∏ p∈S,p).divisors,
      ∑ d ∈ (∏ p∈S,p).divisors,
       ‖(((b9 S target b a d*
        (a :ℝ)*d/
         (((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
        jU
         (2*(∏ p∈S,p)) lower a d n τ ell‖)/
        (n:ℝ)^2:=by
   apply div_le_div_of_nonneg_right _ (by positivity)
   apply ZP
   intro a ha
   exact norm_sum_le _ _
  _ =_:=by
   simp_rw[YN,Yk,Yt]
   congr 1
   funext a
   congr 1
   funext d
   ring
lemma Bb
  (S:Finset ℕ) (b:ℕ→ℕ) (target:ℕ)
  (lower :ℕ→ℕ)
  (aR:∀ p∈S,p.Prime)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (τ ell:ℝ):
  Tendsto
   (fun n:ℕ=>
    ‖k3
     S b target lower n τ ell‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 have gT (a:ℕ) (ha:a∈W.divisors):0<a:=
  Za (Zi.mp ha).1 hW
 have sw :
   Tendsto
    (fun n : ℕ =>
     ∑ a ∈ W.divisors,
      ∑ d ∈ W.divisors,
          ‖b9 S target b a d*
           (a:ℝ)*d/(W.totient:ℝ)‖ *
           (‖jU
             (2*W) lower a d n τ ell‖ /(n:ℝ)^2))
    atTop (nhds 0):=by
  have ae0 := tendsto_finsetSum W.divisors
   (fun a ha =>tendsto_finsetSum W.divisors
     (fun d hd=>
       (yD
         (2*W) lower kM a d
         (gT a ha) (gT d hd) τ ell).const_mul
           ‖b9 S target b a d*
              (a:ℝ)*d/(W.totient:ℝ)‖))
  simpa using ae0
 apply Zq
  (Eventually.of_forall fun n=>by positivity)
  (Eventually.of_forall fun n=>?_) sw
 exact GI
  S b target lower n τ ell
def k4
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM 1 (aE n),
  ((aW
    b8 aD:ℝ):ℂ)*
    (((dN
      (cW a n)
      (cP d n)
      (c_ τ ell n)
      a (2*d)).card:ℕ) -
      ∫ β in Zy
        (cO lower n aD)
        (1 - cO lower n aD),
        b6 a d n τ ell β)
def kQ
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ aD ∈ ZM 1 (aE n/2),
  ((aW
    b8 aD:ℝ):ℂ)*
    (((dN
      (cW a n)
      (cP d n)
      (c_ τ ell n)
      a (2*d)).card:ℕ) -
      ∫ β in Zy
        (cO lower n (2*aD))
        (1 - cO lower n (2*aD)),
        b6 a d n τ ell β)
lemma zB
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):
  k4
    b8 lower a d n τ ell=
   ((g5 b8
      (aE n):ℝ):ℂ)*
     ((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2*d)).card:ℂ) -
     k9
       b8 lower a d n τ ell:=by
 unfold k4
  k9 g5
 simp_rw[mul_sub]
 rw[Yl]
 congr 1
 rw[← Z1]
 norm_cast
lemma yF
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):
  kQ
    b8 lower a d n τ ell=
   ((g5 b8
      (aE n/2):ℝ):ℂ)*
     ((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2*d)).card:ℂ) -
     kN
       b8 lower a d n τ ell:=by
 unfold kQ
  kN g5
 simp_rw[mul_sub]
 rw[Yl]
 congr 1
 rw[← Z1]
 norm_cast
lemma wW
  (b8:ℕ) (lower :ℕ→ℕ)
  (a d n:ℕ) (τ ell:ℝ):
  k4
    b8 lower a d n τ ell+
   kQ
    b8 lower a d n τ ell=
   ((j6 b8
      (aE n):ℝ):ℂ)*
     ((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2*d)).card:ℂ) -
     jU
       b8 lower a d n τ ell:=by
 rw [zB,
  yF]
 unfold j6
  jU
 push_cast
 ring
def j7
  (S:Finset ℕ) (b:ℕ→ℕ) (target:ℕ)
  (lower :ℕ→ℕ) (n:ℕ) (τ ell:ℝ):ℂ:=
 ∑ a ∈ (∏ p ∈S,p).divisors,
  ∑ d ∈ (∏ p∈S,p).divisors,
   (((b9 S target b a d*
     (a:ℝ)*d/(((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
     (k4
       (2*(∏ p∈S,p)) lower a d n τ ell+
       kQ
         (2*(∏ p∈S,p)) lower a d n τ ell)
lemma Ck
  (S:Finset ℕ) (b:ℕ→ℕ) (target:ℕ)
  (lower :ℕ→ℕ) (n:ℕ) (τ ell:ℝ):
  j7
    S b target lower n τ ell=
   ((gJ
     S b n target τ ell:ℝ):ℂ) -
     k3
      S b target lower n τ ell:=by
 unfold j7
  k3
 simp_rw[wW,
  mul_sub,Yl]
 congr 1
 unfold gJ
  fF
 push_cast
 simp_rw[Yt,Zk]
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 ring
lemma w_
  (S:Finset ℕ) (b:ℕ→ℕ) (target:ℕ)
  (lower :ℕ→ℕ)
  (aR:∀ p∈S,p.Prime)
  (kM:∀ᶠ n:ℕ in atTop,lower n≤n)
  (τ ell:ℝ):
  Tendsto
   (fun n :ℕ=>
    ‖j7
         S b target lower n τ ell -
     ((gJ
         S b n target τ ell:ℝ):ℂ)‖ /(n:ℝ)^2)
   atTop (nhds 0):=by
 have OU:=Bb
  S b target lower aR kM τ ell
 convert OU using 1
 ext n
 rw[Ck]
 have nW :
  ((gJ
     S b n target τ ell:ℝ):ℂ) -
    k3
     S b target lower n τ ell -
    ((gJ
      S b n target τ ell:ℝ):ℂ)=
  -k3
    S b target lower n τ ell:=by ring
 rw[nW,norm_neg]
end Erdos689
end
section
open Finset Filter MeasureTheory
open scoped Topology
namespace Erdos689
def e8
  (aV bD:ℕ):Finset ℕ:=
 (ZM 1 bD).filter fun aD =>
   ZD aD aV
def kS
  (aV bD:ℕ):Finset ℝ:=
 (e8 aV bD).biUnion
   (gQ aV bD)
lemma C5
  (aV bD:ℕ) (aR:0<aV):
  ((e8 aV bD):Set ℕ).PairwiseDisjoint
    (gQ aV bD):=by
 intro aD bR other Pk LO
 apply XX.mpr
 intro center dK Py
 obtain ⟨lN,cI⟩:=
  ZB.mp bR
 obtain ⟨ahD,abI⟩:=
  ZB.mp Pk
 obtain ⟨gT,_⟩:=ZK.mp lN
 obtain ⟨ahE,_⟩:=ZK.mp ahD
 unfold gQ at dK Py
 obtain ⟨_,_,_,bT,iJ,Ho,qU⟩:=
  ZB.mp dK
 obtain ⟨_,_,_,abW,ajv,afz,alP⟩:=
  ZB.mp Py
 have fG:YK bT.2.1 aD =1:=by
  simpa[Ho] using
   jY
    aV bD bT iJ
 have Lh:YK abW.2.1 other=1:=by
  simpa[afz] using
   jY
    aV bD abW ajv
 apply LO
 apply zX
  aV aD other bT.2.1 bT.2.2
   abW.2.1 abW.2.2
   aR gT ahE fG Lh
       cI abI
 simpa[Ho,afz] using qU.trans alP.symm
lemma u8
  (aV bD:ℕ) (center :ℝ):
  center ∈ kS
    aV bD↔
   center ∈ cV aV
     (aY aV bD)∧
    0≤ center∧center<1∧
    ∃ bT ∈ aY aV bD,
     Nat.Coprime bT.1 aV∧
      bY aV
       bT.1 bT.2.1 bT.2.2= center :=by
 classical
 constructor
 · intro nU
   obtain ⟨aD,bR,aad⟩:=
    TN.mp nU
   obtain ⟨_,cI⟩:=ZB.mp bR
   unfold gQ at aad
   obtain ⟨mD,iO,m_,bT,iJ,
    Ho,dK⟩:=ZB.mp aad
   refine ⟨mD,iO,m_,bT,iJ,?_,dK⟩
   simpa[Ho] using cI
 · rintro ⟨mD,iO,m_,bT,
    iJ,cI,dK⟩
   have Dk:=dG
    aV bD bT iJ
   unfold kS
   apply TN.mpr
   refine ⟨bT.1,?_,?_⟩
   · unfold e8
     exact ZB.mpr
      ⟨ZK.mpr ⟨Dk.1,Dk.2⟩,cI⟩
   · unfold gQ
     exact ZB.mpr
      ⟨mD,iO,m_,bT,iJ,rfl,dK⟩
lemma LD
  {A:Type*} [AddCommMonoid A]
  (aV bD:ℕ) (c5:ℝ→ A)
  (aR:0<aV):
  (∑ center ∈ kS
    aV bD,c5 center)=
    ∑ aD ∈ e8
      aV bD,
     ∑ aP ∈ (ZC aD).filter
       (fun aP=>ZQ aP aD =1),
      ∑ dD ∈ ZC aV,
       c5 (c9
        aV aD aP
         (cT aV dD)):=by
 classical
 unfold kS
 rw [Finset.sum_biUnion
  (C5
    aV bD aR)]
 apply ZG rfl
 intro aD bR
 obtain ⟨lN,cI⟩:=
  ZB.mp bR
 obtain ⟨gT,dM⟩:=ZK.mp lN
 exact p8
  aV bD aD c5
   aR gT dM cI
def kC
  (aV bD:ℕ):Finset ℝ:=
 (cV aV
   (aY aV bD)).filter
     fun center=> 0≤ center∧center<1
lemma Dr
  (aV bD:ℕ):
  kS aV bD⊆
   kC aV bD:=by
 intro center dK
 obtain ⟨mD,iO,m_,_⟩:=
  (u8
    aV bD center).mp dK
 exact ZB.mpr ⟨mD,iO,m_⟩
lemma H7
  {A:Type*} [AddCommMonoid A]
  (aV bD:ℕ) (c5:ℝ→ A)
  (aR:0<aV)
  (adY : ∀ center∈kC
    aV bD,
    (¬ ∃ bT∈aY aV bD,
      Nat.Coprime bT.1 aV∧
       bY aV
        bT.1 bT.2.1 bT.2.2= center)→
      c5 center=0):
  (∑ center ∈ kC
    aV bD,c5 center)=
    ∑ aD ∈ e8
      aV bD,
     ∑ aP ∈ (ZC aD).filter
       (fun aP=>ZQ aP aD =1),
      ∑ dD ∈ ZC aV,
       c5 (c9
        aV aD aP
         (cT aV dD)):=by
 calc
  (∑ center∈kC
    aV bD,c5 center)=
     ∑ center∈kS
      aV bD,c5 center :=by
    symm
    apply VO
     (Dr
       aV bD)
    intro center Kw hnot
    apply adY center Kw
    intro akL
    apply hnot
    apply (u8
     aV bD center).mpr
    obtain ⟨mD,iO,m_⟩:=ZB.mp Kw
    exact ⟨mD,iO,m_,akL⟩
  _ =_:=LD
    aV bD c5 aR
lemma J_
  {A:Type*} [AddCommMonoid A]
  (aV bD:ℕ) (c5:ℝ→ A)
  (aR:0<aV) (dM:0<bD)
  (Oq:∀ center∈cV aV
    (aY aV bD),
    (center<0∨1<center)→ c5 center=0):
  (∑ center∈cV aV
    (aY aV bD),c5 center)=
    ∑ center∈kC
      aV bD,
      if center=0 then c5 0+ c5 1 else c5 center :=by
 classical
 let lJ:= cV aV
  (aY aV bD)
 let aae:=kC aV bD
 let afA:=lJ.filter fun center=> 0≤ center∧center≤1
 have aaw:(0:ℝ)∈lJ:=
  o8
   aV bD aR dM
 have aa9:(1:ℝ)∈lJ:=
  pU
   aV bD aR dM
 have aiA:(0:ℝ)∈aae:=by
  exact ZB.mpr ⟨aaw,by norm_num,by norm_num⟩
 have ajw:(1:ℝ)∉aae:=by
  intro m_
  have hlt:=(ZB.mp m_).2.2
  linarith
 have akM:afA=insert (1:ℝ) aae:=by
  ext center
  constructor
  · intro nU
    obtain ⟨mD,iO,m_⟩:=
     ZB.mp nU
    by_cases nW:center=1
    · exact XS.mpr (Or.inl nW)
    · apply XS.mpr
      right
      exact ZB.mpr
       ⟨mD,iO,lt_of_le_of_ne m_ nW⟩
  · intro nU
    obtain nW | Kw:=XS.mp nU
    · subst center
      exact ZB.mpr
       ⟨aa9,by norm_num,le_rfl⟩
    · obtain ⟨mD,iO,m_⟩:=
       ZB.mp Kw
      exact ZB.mpr
       ⟨mD,iO,m_.le⟩
 have aiB:
   (∑ center∈lJ,c5 center)=
     ∑ center∈afA,c5 center :=by
  symm
  apply VO (Uz _ _)
  intro center mD hnot
  apply Oq center mD
  by_cases iO:0≤ center
  · right
    apply lt_of_not_ge
    intro m_
    apply hnot
    exact ZB.mpr ⟨mD,iO,m_⟩
  · left
    exact lt_of_not_ge iO
 change (∑ center∈lJ,c5 center)=
  ∑ center∈aae,
   if center=0 then c5 0+ c5 1 else c5 center
 calc
  (∑ center∈lJ,c5 center)=
    ∑ center∈afA,c5 center :=aiB
  _ = c5 1+∑ center∈aae,c5 center :=by
    rw[akM,VF ajw]
  _ = ∑ center∈aae,
     (c5 center+if center=0 then c5 1 else 0):=by
    rw[WX]
    simp[aiA,add_comm]
  _ = ∑ center∈aae,
     if center=0 then c5 0+ c5 1 else c5 center :=by
    apply ZG rfl
    intro center dK
    split_ifs with nW
    · subst center
      rfl
    · simp
def gI
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ:ℕ)
  (τ ell:ℝ) (center :ℝ):ℝ:=
 if dK : center∈cV (∏ p∈S,p)
   (aY (∏ p∈S,p) bD) then
  (∫ α in ZR (0:ℝ) 1∩
    cD (∏ p∈S,p) aZ
     (aY (∏ p∈S,p) bD) center,
    cQ
     S b n target a d τ ell
     (bU
       (∏ p∈S,p) bD aZ
          ⟨center,dK⟩) α).re
 else 0
lemma H_
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ:ℕ)
  (τ ell:ℝ):
  (∑ center∈
    (cV (∏ p∈S,p)
      (aY (∏ p∈S,p) bD)).attach,
    (∫ α in ZR (0:ℝ) 1∩
      cD (∏ p∈S,p) aZ
       (aY (∏ p∈S,p) bD) center.val,
      cQ
       S b n target a d τ ell
       (bU
         (∏ p∈S,p) bD aZ center) α).re)=
    ∑ center∈cV (∏ p∈S,p)
      (aY (∏ p∈S,p) bD),
      gI
        S b n target a d bD aZ τ ell center :=by
 classical
 rw [← Tm
  (cV (∏ p∈S,p)
    (aY (∏ p∈S,p) bD))
  (gI
    S b n target a d bD aZ τ ell)]
 apply ZG rfl
 intro center dK
 unfold gI
 simp[center.property]
lemma GJ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ:ℕ)
  (τ ell center :ℝ)
  (aR:∀ p∈S,p.Prime)
  (dM:0<bD)
  (k8:
    2*((∏ p∈S,p)*bD)^2<aZ+1)
  (dK:center∈cV
    (∏ p∈S,p)
    (aY (∏ p∈S,p) bD))
  (Oq:center<0∨1<center):
  gI
    S b n target a d bD aZ τ ell center=0:=by
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (aR p hp).pos
 have S7:=Gh
  (∏ p∈S,p) bD aZ center
    hW dM k8 dK Oq
 unfold gI
 simp[dK,S7]
lemma Bc
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ:ℕ)
  (τ ell center :ℝ)
  (aR:∀ p∈S,p.Prime)
  (dK:center∈cV
   (∏ p∈S,p)
   (aY (∏ p∈S,p) bD))
  (iO:0≤ center) (m_:center≤1)
  (hno : ¬ ∃ bT∈aY
   (∏ p∈S,p) bD,
   Nat.Coprime bT.1 (∏ p∈S,p)∧
     bY (∏ p∈S,p)
      bT.1 bT.2.1 bT.2.2= center):
  gI
   S b n target a d bD aZ τ ell center=0:=by
 let Bd:jd
  (∏ p∈S,p) bD:=⟨center,dK⟩
 obtain adY | cI:=
  Dq
   S b n target a d bD aZ τ ell Bd
    aR iO m_
 · obtain ⟨_, _,_,ahF⟩:=adY
   unfold gI
   simp only[dif_pos dK]
   have LZ : ∀ α:ℝ,
    cQ
     S b n target a d τ ell
     (bU
       (∏ p∈S,p) bD aZ
         ⟨center,dK⟩) α=0:=ahF
   simp_rw[LZ]
   simp
 · exfalso
   apply hno
   let bT:=bU
    (∏ p∈S,p) bD aZ Bd
   obtain ⟨iJ,qU,_⟩:=
    f5
     (∏ p∈S,p) bD aZ Bd
   exact ⟨bT,iJ,cI,qU⟩
def iz
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ:ℕ)
  (τ ell:ℝ) (center :ℝ):ℝ:=
 if center=0 then
  gI
   S b n target a d bD aZ τ ell 0+
  gI
   S b n target a d bD aZ τ ell 1
 else
  gI
   S b n target a d bD aZ τ ell center
lemma En
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ:ℕ)
  (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime)
  (dM:0<bD)
  (k8:
    2*((∏ p∈S,p)*bD)^2<aZ+1):
  (∑ center ∈
    (cV (∏ p∈S,p)
      (aY (∏ p∈S,p) bD)).attach,
    (∫ α in ZR (0:ℝ) 1∩
      cD (∏ p∈S,p) aZ
       (aY (∏ p∈S,p) bD) center.val,
      cQ
       S b n target a d τ ell
       (bU
         (∏ p∈S,p) bD aZ center) α).re)=
    ∑ aD ∈ e8
       (∏ p∈S,p) bD,
      ∑ aP ∈ (ZC aD).filter
        (fun aP=>ZQ aP aD =1),
       ∑ dD ∈ ZC (∏ p∈S,p),
        iz
            S b n target a d bD aZ τ ell
            (c9
              (∏ p ∈S,p) aD aP
                (cT
                  (∏ p∈S,p) dD)):=by
 let W:=∏ p∈S,p
 have hW:0<W:=
  ZL fun p hp=> (aR p hp).pos
 let c5:=gI
  S b n target a d bD aZ τ ell
 let afB:=iz
  S b n target a d bD aZ τ ell
 rw[H_]
 rw [J_
  W bD c5 hW dM (fun center dK Oq=>
   GJ
    S b n target a d bD aZ τ ell center
     aR dM k8 dK Oq)]
 change
  (∑ center∈kC W bD,
    afB center)=_
 apply H7
  W bD afB hW
 intro center dK hno
 obtain ⟨mD,iO,m_⟩:=ZB.mp dK
 have Sz:center≠0:=by
  intro nW
  subst center
  apply hno
  refine ⟨(1,(0:ℤ),(0:ℤ)),
   nS
    W bD hW dM,?_,?_⟩
  · exact Nat.coprime_one_left W
  · simp[bY]
 dsimp only[afB]
 unfold iz
 simp only[if_neg Sz]
 exact Bc
  S b n target a d bD aZ τ ell center
   aR mD iO m_.le hno
lemma Ie
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target bD aZ:ℕ)
  (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime)
  (dM:0<bD)
  (k8:
    2*((∏ p∈S,p)*bD)^2<aZ+1):
  jA
     S b n target bD aZ τ ell=
    ∑ a ∈ (∏ p ∈ S, p).divisors,
      ∑ d ∈ (∏ p ∈ S, p).divisors,
       ∑ aD ∈ e8
         (∏ p∈S,p) bD,
        ∑ aP ∈ (ZC aD).filter
          (fun aP=>ZQ aP aD =1),
         ∑ dD ∈ ZC (∏ p∈S,p),
          iz
           S b n target a d bD aZ τ ell
           (c9
             (∏ p ∈S,p) aD aP
                    (cT
                      (∏ p∈S,p) dD)):=by
 unfold jA
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 exact En
  S b n target a d bD aZ τ ell
   aR dM k8
end Erdos689
end
section
open Finset MeasureTheory
namespace Erdos689
lemma z5
  (aV aD aP dD:ℕ)
  (aR:0<aV)
  (bR:0<aD)
  (pJ:dD <aV):
  ∃ pN : ℤ,
   c9
     aV aD aP
      (cT aV dD)=
    ((aP:ℝ)/ aD -
      (dD:ℝ)/ aV)+(pN:ℝ):=by
 let aaf:= cT aV dD
 let OW:ℕ:=if dD =0 then 0 else 1
 let total:=aP*aV+aaf*aD
 let oW:=aD *aV
 let abd:=total/oW
 have ajJ:aaf+dD = OW*aV:=by
  by_cases iO:dD =0
  · simp[aaf,OW,
     cT,iO]
  · have gT:0<dD:=WO iO
    have ac7:aV - dD <aV:=by omega
    simp[aaf,OW,
     cT,iO,
     Zo ac7]
    omega
 have GQ:total % oW+ oW*abd=total:=
  WB total oW
 have aiC:(aaf:ℝ)+dD =
  (OW:ℝ)*aV:=by exact_mod_cast ajJ
 have FQ:
   ((total % oW:ℕ):ℝ)+
     (oW:ℝ)*(abd:ℝ)=(total:ℝ):=by
  exact_mod_cast GQ
 refine ⟨(OW:ℤ) - (abd:ℤ),?_⟩
 change (((total % oW:ℕ):ℝ)/(oW:ℝ))=
  ((aP:ℝ)/ aD - (dD:ℝ)/ aV)+
    (((OW:ℤ) - (abd:ℤ):ℤ):ℝ)
 push_cast
 dsimp[total,oW]at FQ
 push_cast at FQ
 dsimp[total,oW]
 push_cast
 field_simp
 linear_combination FQ+(aD:ℝ)*aiC
def iF
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d bD aZ:ℕ) (center :ℝ):ℂ:=
 if dK :center∈cV
   (∏ p∈S,p)
   (aY (∏ p∈S,p) bD) then
  cZ S b target a d
   (bU
     (∏ p∈S,p) bD aZ ⟨center,dK⟩)
 else 0
lemma Bh
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d bD aZ aD aP dD:ℕ)
  (aR:∀ p∈S,p.Prime)
  (bR:0<aD)
  (dM:aD ≤bD)
  (cI:ZD aD (∏ p∈S,p))
  (fG:ZD aP aD)
  (pJ:dD < ∏ p∈S,p):
  iF
    S b target a d bD aZ
    (c9
      (∏ p ∈S,p) aD aP
        (cT
          (∏ p∈S,p) dD))=
   cZ S b target a d
    (aD,(aP:ℤ),(dD:ℤ)):=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 let center := c9
  W aD aP
   (cT W dD)
 have Nk:=
  oX
   W bD aD aP
    (cT W dD)
    hW bR dM fG
 let Bd:jd W bD:=
  ⟨center,Nk⟩
 obtain ⟨other,Pk,RG,afC⟩:=
  nD
   W bD aD aP
    (cT W dD)
    hW bR dM fG
 have P9:
   (bU
     W bD aZ Bd).1=aD:=by
  rw[← RG]
  apply jE
   W bD aZ Bd other hW Pk
  · exact afC
  · rw[RG]
    exact cI
 obtain ⟨pN,Oy⟩:=
  z5
   W aD aP dD hW bR pJ
 unfold iF
 rw[dif_pos Nk]
 apply qQ
  S b target a d
   (bU
     W bD aZ Bd)
   (aD,(aP:ℤ),(dD:ℤ)) pN
 · exact P9
 · rw[P9]
   exact bR
 · exact aR
 · rw [(f5
    W bD aZ Bd).2.1]
   change center=
    ((aP:ℝ)/ aD - (dD:ℝ)/W)+
      (pN:ℝ)
   exact Oy
lemma zP
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d bD aZ aD:ℕ)
  (aR:∀ p∈S,p.Prime)
  (bR:0<aD)
  (dM:aD ≤bD)
  (cI:ZD aD (∏ p∈S,p)):
  (∑ center∈gQ
     (∏ p∈S,p) bD aD,
    iF
     S b target a d bD aZ center)=
    ∑ aP ∈ (ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dD ∈ZC (∏ p∈S,p),
      cZ S b target a d
       (aD,(aP:ℤ),(dD:ℤ)):=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 rw [p8
  W bD aD
   (iF
     S b target a d bD aZ)
   hW bR dM cI]
 apply ZG rfl
 intro aP fG
 apply ZG rfl
 intro dD pJ
 exact Bh
  S b target a d bD aZ aD aP dD
  aR bR dM cI
   (ZB.mp fG).2
   (ZI.mp pJ)
def jr
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ:ℕ)
  (τ ell:ℝ) (center :ℝ):ℂ:=
 if dK : center∈cV
   (∏ p∈S,p)
   (aY (∏ p∈S,p) bD) then
  ∫ α in ZR (0:ℝ) 1∩
   cD (∏ p∈S,p) aZ
    (aY (∏ p∈S,p) bD) center,
   cQ
    S b n target a d τ ell
    (bU
      (∏ p∈S,p) bD aZ ⟨center,dK⟩) α
 else 0
def i9
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ:ℕ)
  (τ ell:ℝ) (center :ℝ):ℂ:=
 if center=0 then
  jr
   S b n target a d bD aZ τ ell 0+
  jr
   S b n target a d bD aZ τ ell 1
 else jr
  S b n target a d bD aZ τ ell center
lemma EO
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ:ℕ)
  (τ ell center :ℝ):
  (i9
    S b n target a d bD aZ τ ell center).re=
    iz
     S b n target a d bD aZ τ ell center :=by
 classical
 have abV (value:ℝ):
   (jr
     S b n target a d bD aZ τ ell value).re=
     gI
      S b n target a d bD aZ τ ell value:=by
  by_cases dK:value∈cV
   (∏ p∈S,p)
   (aY (∏ p∈S,p) bD)
  · simp[jr,
     gI,dK]
  · simp[jr,
     gI,dK]
 unfold i9
  iz
 split
 · simp[abV]
 · exact abV center
lemma xd
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ:ℕ)
  (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime)
  (dM:0<bD) (k6:0<aZ):
  i9
    S b n target a d bD aZ τ ell 0=
   iF
    S b target a d bD aZ 0*
    (∫ β in Zy
      (-(1/((aZ:ℝ)+1)))
      (1/((aZ:ℝ)+1)),
      b6
        a d n τ ell β):=by
 classical
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 have acB:= o8
  W bD hW dM
 have agw:=pU
  W bD hW dM
 let r4:jd W bD:=
  ⟨0,acB⟩
 let wC:jd W bD:=
  ⟨1,agw⟩
 unfold i9
 rw[if_pos rfl]
 unfold jr
  iF
 rw[dif_pos acB,dif_pos agw,dif_pos acB]
 have LI:=
  vT
   S b n target a d bD aZ τ ell
   r4 wC aR dM k6 rfl rfl
 rw[LI]
 congr 1
 have acY:(1:ℝ)≤aZ:=by
  exact_mod_cast k6
 have Kw :2*(1/((aZ:ℝ)+1))≤1:=by
  calc
   2 * (1/((aZ:ℝ)+1))=
    2/((aZ:ℝ)+1):=by ring
   _≤1:=(UR (by positivity)).mpr (by linarith)
 have alQ:=kV
  a d n τ ell (1/((aZ:ℝ)+1)) (by positivity) Kw
 simpa[gd] using alQ.symm
lemma xg
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ aD:ℕ)
  (τ ell center :ℝ)
  (aR:∀ p∈S,p.Prime)
  (dM:0<bD) (k6:0<aZ)
  (k8:
    2*((∏ p∈S,p)*bD)^2<aZ+1)
  (akT:0<aD)
  (ahK:aD ≤bD)
  (cI:ZD aD (∏ p∈S,p))
  (aad:center∈gQ
    (∏ p∈S,p) bD aD):
  i9
     S b n target a d bD aZ τ ell center=
    iF
     S b target a d bD aZ center*
     (∫ β in Zy
       (-(1/((aD:ℝ)*(aZ+1))))
       (1/((aD:ℝ)*(aZ+1))),
       b6
         a d n τ ell β):=by
 classical
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 unfold gQ at aad
 obtain ⟨Nk,iO,m_,
  akN,ajx,QO,
  adZ⟩:=ZB.mp aad
 let Bd:jd W bD:=
  ⟨center,Nk⟩
 let bT:=bU
  W bD aZ Bd
 obtain ⟨iJ,qW,Pq⟩:=
  f5
   W bD aZ Bd
 have Rm:bT.1=aD:=by
  rw[← QO]
  apply jE
   W bD aZ Bd akN hW ajx
  · exact adZ
  · rw[QO]
    exact cI
 by_cases aao:center=0
 · have ahG:=nS
    W bD hW dM
   have agx:bT.1=1:=by
    apply jE
     W bD aZ Bd
      (1,(0:ℤ),(0:ℤ)) hW ahG
    · simpa[bY,Bd] using aao.symm
    · simp
   have QI:aD =1:=by
    omega
   rw[aao,QI]
   simpa using
    xd
     S b n target a d bD aZ τ ell
     aR dM k6
 · have gT : 0<center :=
    lt_of_le_of_ne iO (Ne.symm aao)
   unfold i9
   rw[if_neg aao]
   unfold jr
    iF
   rw[dif_pos Nk,dif_pos Nk]
   have yI:=A5
    S b n target a d bD aZ τ ell center bT
    aR dM k8 Nk gT m_
    iJ qW Pq
   change
    (∫ α in ZR (0:ℝ) 1∩
      cD W aZ
       (aY W bD) center,
      cQ
       S b n target a d τ ell bT α)=
      cZ
       S b target a d bT*
       (∫ β in Zy
         (-(1/((aD:ℝ)*(aZ+1))))
         (1/((aD:ℝ)*(aZ+1))),
         b6
            a d n τ ell β)
   rw[yI]
   change cZ
    S b target a d bT*_=_
   rw[Rm]
lemma DS
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ aD:ℕ)
  (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime)
  (dM:0<bD) (k6:0<aZ)
  (k8:
    2*((∏ p∈S,p)*bD)^2<aZ+1)
  (bR:0<aD)
  (Eo:aD ≤bD)
  (cI:ZD aD (∏ p∈S,p)):
  (∑ center∈gQ
     (∏ p∈S,p) bD aD,
    i9
     S b n target a d bD aZ τ ell center)=
    (∑ aP ∈(ZC aD).filter
       (fun aP=>ZQ aP aD =1),
      ∑ dD ∈ZC (∏ p∈S,p),
       cZ S b target a d
        (aD,(aP:ℤ),(dD:ℤ)))*
      (∫ β in Zy
        (-(1/((aD:ℝ)*(aZ+1))))
        (1/((aD:ℝ)*(aZ+1))),
        b6
          a d n τ ell β):=by
 calc
  _ = ∑ center∈gQ
    (∏ p∈S,p) bD aD,
   iF
    S b target a d bD aZ center*
    (∫ β in Zy
      (-(1/((aD:ℝ)*(aZ+1))))
      (1/((aD:ℝ)*(aZ+1))),
      b6
        a d n τ ell β):=by
   apply ZG rfl
   intro center dK
   exact xg
    S b n target a d bD aZ aD
    τ ell center aR dM k6 k8
    bR Eo cI dK
  _ = _ :=by
   rw [← Z1,
    zP
     S b target a d bD aZ aD
     aR bR Eo cI]
lemma zC
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d bD aZ aD:ℕ)
  (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime)
  (dM:0<bD) (k6:0<aZ)
  (k8:
    2*((∏ p∈S,p)*bD)^2<aZ+1)
  (bR:0<aD)
  (Eo:aD ≤bD)
  (cI:ZD aD (∏ p∈S,p)):
  (∑ aP ∈ (ZC aD).filter
     (fun aP=>ZQ aP aD =1),
    ∑ dD ∈ ZC (∏ p∈S,p),
     iz
      S b n target a d bD aZ τ ell
      (c9
        (∏ p ∈S,p) aD aP
          (cT
            (∏ p∈S,p) dD)))=
    (fD
      S b n target a d aD aZ τ ell).re:=by
 let W:=∏ p∈S,p
 have hW:0<W:=ZL fun p hp=> (aR p hp).pos
 rw [← p8
  W bD aD
   (iz
       S b n target a d bD aZ τ ell)
   hW bR Eo cI]
 have E4:=DS
  S b n target a d bD aZ aD τ ell
  aR dM k6 k8 bR
   Eo cI
 have acZ:=jC
  S b n target a d aD aZ τ ell
   bR k6
 have alQ := kV
  a d n τ ell
     (1/((aD:ℝ)*(aZ+1)))
     (by positivity) (by
       have ae7:(1:ℝ)≤aD:=by
        exact_mod_cast bR
       have Om:(1:ℝ)≤aZ:=by
        exact_mod_cast k6
       have jV :(2:ℝ)≤
          (aD:ℝ)*(aZ+1):=by
        calc
          (2:ℝ)=1*(1+1):=by ring
          _ ≤ (aD:ℝ)*(aZ+1):=
           mul_le_mul ae7 (by linarith)
              (by positivity) (by positivity)
       calc
         2 * (1/((aD:ℝ)*(aZ+1)))=
             2/((aD:ℝ)*(aZ+1)):=by ring
         _ ≤ 1:=(Y4 (by positivity:
          (0 :ℝ)< (aD:ℝ)*(aZ+1))).mpr
             (by simpa using jV))
 have PI :
   (∑ center∈gQ
        W bD aD,
       i9
        S b n target a d bD aZ τ ell center)=
       fD
        S b n target a d aD aZ τ ell:=by
  rw[E4,acZ]
  congr 1
 have qU:= congrArg Complex.re PI
 simpa[map_sum,
  EO] using qU
end Erdos689
end
section
open Finset
namespace Erdos689
lemma F3
  {A:Type*} [AddCommMonoid A]
  (aV bD:ℕ) (c5:ℕ→ A)
  (aas:ZD aV 2)
  (w8 :∀ aD,
    aD ∈e8
     aV bD→
     4∣aD→ c5 aD =0):
  (∑ aD ∈e8
    aV bD,c5 aD)=
    (∑ outside∈(ZM 1 bD).filter
       (fun outside=>ZD outside (2*aV)),
      c5 outside)+
    ∑ outside∈(ZM 1 (bD /2)).filter
       (fun outside=>ZD outside (2*aV)),
      c5 (2* outside):=by
 classical
 let all:=e8 aV bD
 let odd:=(ZM 1 bD).filter
  (fun outside=>ZD outside (2*aV))
 let aae:=(ZM 1 (bD /2)).filter
  (fun outside=>ZD outside (2*aV))
 let Qa:=aae.image (fun outside:ℕ=>2* outside)
 have aay (outside:ℕ)
   (h:ZD outside (2*aV)):
   ZD outside 2∧ZD outside aV:=
  (Zj).mp h
 have ahH (outside:ℕ)
   (h:ZD outside (2*aV)):¬ 2∣outside:=by
  exact YG.coprime_iff_not_dvd.mp
   (aay outside h).1.symm
 have ahI:odd⊆all:=by
  intro outside f8
  obtain ⟨lN,cI⟩:=ZB.mp f8
  exact ZB.mpr
   ⟨lN,(aay outside cI).2⟩
 have ad0:Qa⊆all:=by
  intro aD bR
  obtain ⟨outside,f8,rfl⟩:=Ze.mp bR
  obtain ⟨lN,cI⟩:=ZB.mp f8
  obtain ⟨gT,Kw⟩:=ZK.mp lN
  have dM:=
   (Zt (by norm_num:0< (2:ℕ))).mp Kw
  apply ZB.mpr
  constructor
  · exact ZK.mpr ⟨by omega,by omega⟩
  · apply (Ud).mpr
    exact ⟨aas.symm,(aay outside cI).2⟩
 have BL:Disjoint odd Qa:=by
  apply XX.mpr
  intro aD vh S6
  obtain ⟨_,cI⟩:=ZB.mp vh
  obtain ⟨outside,_,nW⟩:=Ze.mp S6
  apply ahH aD cI
  rw[← nW]
  exact dvd_mul_right 2 outside
 have afD:odd∪Qa⊆all:=
  Finset.union_subset ahI ad0
 have ad1 :
   ∀ aD∈all,aD∉odd∪Qa→
    c5 aD =0:=by
  intro aD bR o3
  obtain ⟨lN,aap⟩:=
   ZB.mp bR
  obtain ⟨gT,dM⟩:=ZK.mp lN
  have akO:aD∉odd:=by
   intro vh
   exact o3 (Uh Qa vh)
  have oI :2∣aD:=by
   by_contra akP
   have agf:ZD aD 2:=
    (YG.coprime_iff_not_dvd.mpr akP).symm
   apply akO
   exact ZB.mpr
    ⟨lN,
     (Zj).mpr
         ⟨agf,aap⟩⟩
  let outside:=aD /2
  have A3:aD =2* outside:=
   (Zb oI).symm
  have Jh:0<outside:=by omega
  have ad2:outside≤bD /2:=by
   apply (Zt (by norm_num:0< (2:ℕ))).mpr
   omega
  have adr :ZD outside aV:=by
   apply aap.coprime_dvd_left
   rw[A3]
   exact WD outside 2
  have afE :2∣outside:=by
   by_contra ajy
   have agg:ZD outside 2:=
    (YG.coprime_iff_not_dvd.mpr ajy).symm
   have afF:outside∈aae:=by
    exact ZB.mpr
     ⟨ZK.mpr ⟨Jh,ad2⟩,
        (Zj).mpr
          ⟨agg,adr⟩⟩
   apply o3
   apply UO odd
   exact Ze.mpr
    ⟨outside,afF,A3.symm⟩
  apply w8 aD bR
  obtain ⟨k,hk⟩:=afE
  rw[A3,hk]
  exact ⟨k,by ring⟩
 change (∑ aD∈all,c5 aD)=
  (∑ outside∈odd,c5 outside)+
    ∑ outside∈aae,c5 (2* outside)
 calc
  (∑ aD∈all,c5 aD)=
     ∑ aD∈odd∪Qa,c5 aD:=by
    symm
    apply VO afD
    exact ad1
  _ = (∑ outside∈odd,c5 outside)+
     ∑ aD∈Qa,c5 aD:=
    WT BL
  _ =_:=by
    congr 1
    unfold Qa
    rw[Ty]
    intro left _ right _ nW
    change 2*left=2*right at nW
    omega
end Erdos689
end
section
open Finset
namespace Erdos689
lemma Bk
  (S:Finset ℕ) (b:ℕ→ℕ)
  (target a d aD aP dD:ℕ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (bR:0<aD)
  (w8:4∣aD)
  (fG:ZD aP aD):
  cZ S b target a d
   (aD,(aP:ℤ),(dD:ℤ))=0:=by
 unfold cZ
 have ahJ:
   f9 S
    (aD,(aP:ℤ),(dD:ℤ))=
   gO
    S aD aP (dD:ℤ) 0:=by
  simp[f9,
   gO]
 rw [ahJ,
  Ej
   S b aD aP target a d (dD:ℤ) 0
   aR bR w8 fG]
 simp
lemma BJ
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d aD aZ:ℕ)
  (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (bR:0<aD)
  (k6:0<aZ)
  (w8:4∣aD):
  fD
   S b n target a d aD aZ τ ell=0:=by
 rw [jC
  S b n target a d aD aZ τ ell
   bR k6]
 have wY :
   (∑ aP ∈ (ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dD ∈ ZC (∏ p∈S,p),
      cZ
       S b target a d
        (aD,(aP:ℤ),(dD:ℤ)))=0:=by
  apply Y1
  intro aP fG
  apply Y1
  intro dD pJ
  exact Bk
   S b target a d aD aP dD
   aR bR w8 (ZB.mp fG).2
 rw[wY]
 ring
end Erdos689
end
section
open Filter Finset MeasureTheory
open scoped Topology
namespace Erdos689
def rO : Prop :=
 ∀ (S : Finset ℕ) (b:ℕ→ℕ) (J target:ℕ) (τ ell:ℝ),
  (∀ p∈S,p.Prime∧3<p∧J<p∧b p % p≠0)→
  target∈fo S b J→
  0 < τ → 0 <ell→τ+ell< (1:ℝ)/10→
    ∀ n : ℕ,
     0<aE n→
     0 <bZ
      (fun m=>ZU (τ*(m:ℝ))) n→
     2 * ((∏ p∈S,p)*aE n)^2<
      bZ
       (fun m=>ZU (τ*(m:ℝ))) n+1→
     jA
       S b n target (aE n)
       (bZ
         (fun m=>ZU (τ*(m:ℝ))) n) τ ell=
      (j7
        S b target
        (fun m=>ZU (τ*(m:ℝ))) n τ ell).re
lemma q9
  (aV a d outside:ℕ)
  (ha:a∣aV) (hd:d∣aV)
  (f8:ZD outside (2*aV)):
  ZD outside (2*a*d):=by
 obtain ⟨oI,aR⟩:=
  (Zj).mp f8
 exact (Zj).mpr
  ⟨(Zj).mpr
   ⟨oI,aR.coprime_dvd_right ha⟩,
   aR.coprime_dvd_right hd⟩
lemma p9
  (b8 outside:ℕ)
  (f8:ZD outside b8):
  ((aW
    b8 outside:ℝ):ℂ)=
    (ZF outside:ℂ)/
     (ZT outside:ℂ)^2:=by
 rw [jv,
  if_pos f8,j4]
 push_cast
 rfl
lemma Cm
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d aD aZ:ℕ) (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime)
  (ha:a∣∏ p∈S,p) (hd:d∣∏ p∈S,p)
  (eO:∀ p∈S,¬ p∣target)
  (cI:¬ ZD a d)
  (bR:0<aD)
  (k6:0<aZ):
  fD
   S b n target a d aD aZ τ ell=0:=by
 rw [jC
  S b n target a d aD aZ τ ell
   bR k6]
 have wY :
   (∑ aP ∈(ZC aD).filter
      (fun aP=>ZQ aP aD =1),
     ∑ dD ∈ZC (∏ p∈S,p),
      cZ S b target a d
       (aD,(aP:ℤ),(dD:ℤ)))=0:=by
  apply Y1
  intro aP fG
  rw [FZ
   S b target a d aD aP bR aR,
   Ek
    S b target a d aD aR ha hd eO cI]
  simp
 rw[wY,zero_mul]
lemma Bl
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d outside aZ:ℕ) (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p) (hd:d∣∏ p∈S,p)
  (had:ZD a d)
  (jM:target< ∏ p∈S,p)
  (eO:∀ p∈S,¬ p∣target)
  (hb:∀ p∈S,¬ p∣b p)
  (f8:0<outside)
  (m6:ZD outside (2*(∏ p∈S,p)))
  (k6:0<aZ):
  fD
    S b n target a d outside aZ τ ell=
   (((b9 S target b a d*
      (a :ℝ)*d/
       (((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
     ((aW
       (2*(∏ p∈S,p)) outside:ℝ):ℂ)*
     (((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2 *d)).card:ℂ) -
         gd
          a d n outside aZ τ ell):=by
 have ads:
   ZD (∏ p∈S,p) outside:=
  ((Zj.mp m6).2).symm
 rw [BH
  S b n target a d outside aZ τ ell aR
  ha hd had jM eO hb f8 ads
  (q9
    (∏ p∈S,p) a d outside ha hd m6)
  k6,
  p9
    (2*(∏ p∈S,p)) outside m6]
 push_cast
 ring
lemma z6
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d outside aZ:ℕ) (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p) (hd:d∣∏ p∈S,p)
  (had:ZD a d)
  (jM:target< ∏ p∈S,p)
  (eO:∀ p∈S,¬ p∣target)
  (hb:∀ p∈S,¬ p∣b p)
  (f8:0<outside)
  (m6:ZD outside (2*(∏ p∈S,p)))
  (k6:0<aZ):
  fD
    S b n target a d (2* outside) aZ τ ell=
   (((b9 S target b a d*
      (a :ℝ)*d/
       (((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
     ((aW
       (2*(∏ p∈S,p)) outside:ℝ):ℂ)*
     (((dN
       (cW a n)
       (cP d n)
       (c_ τ ell n)
       a (2 *d)).card:ℂ) -
         gd
          a d n (2* outside) aZ τ ell):=by
 have ace:=
  Zj.mp m6
 rw [zv
  S b n target a d outside aZ τ ell aR
  ha hd had jM eO hb f8 ace.1.symm
  ace.2.symm
  (q9
    (∏ p∈S,p) a d outside ha hd m6)
  k6,
  p9
    (2*(∏ p∈S,p)) outside m6]
 push_cast
 ring
lemma Ds
  (S:Finset ℕ) (b:ℕ→ℕ)
  (n target a d:ℕ) (lower :ℕ→ℕ) (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime∧3<p)
  (ha:a∣∏ p∈S,p) (hd:d∣∏ p∈S,p)
  (jM:target< ∏ p∈S,p)
  (eO:∀ p∈S,¬ p∣target)
  (hb:∀ p∈S,¬ p∣b p)
  (k6:0<bZ lower n)
  (w8 : ∀ aD,
   aD ∈e8
    (∏ p∈S,p) (aE n)→
   4 ∣ aD →
    fD
     S b n target a d aD
      (bZ lower n) τ ell=0):
  (∑ aD ∈ e8
     (∏ p∈S,p) (aE n),
    fD
     S b n target a d aD
      (bZ lower n) τ ell)=
    (((b9 S target b a d*
       (a :ℝ)*d/
        (((∏ p∈S,p).totient:ℕ):ℝ)):ℝ):ℂ)*
      (k4
         (2*(∏ p∈S,p)) lower a d n τ ell+
        kQ
         (2*(∏ p∈S,p)) lower a d n τ ell):=by
 classical
 let W:=∏ p∈S,p
 let P:=aE n
 let Q:=bZ lower n
 let abX:ℂ:=
  (((b9 S target b a d*
    (a:ℝ)*d/(W.totient:ℝ)):ℝ):ℂ)
 let orbit:ℕ→ℂ:= fun aD =>
  fD
   S b n target a d aD Q τ ell
 by_cases cI:ZD a d
 · have Io :=F3
    W P orbit (r3 S aR)
     w8
   change (∑ aD∈
    e8 W P,orbit aD)=_
   rw[Io]
   have vh :
     (∑ outside∈(ZM 1 P).filter
        (fun outside=>ZD outside (2*W)),
       orbit outside)=
       abX*k4
        (2*W) lower a d n τ ell:=by
    unfold k4
    rw[Zp,Zk]
    apply ZG rfl
    intro outside f8
    by_cases m6:ZD outside (2*W)
    · simp only[if_pos m6]
      have Jh:0<outside:=
       (ZK.mp f8).1
      dsimp[orbit,abX,Q,W]
      rw [Bl
       S b n target a d outside (bZ lower n)
       τ ell aR ha hd cI jM eO hb
       Jh m6 k6]
      unfold gd
       cO
      ring
    · simp[jv,
       m6]
   have Qy :
     (∑ outside∈(ZM 1 (P/2)).filter
        (fun outside=>ZD outside (2*W)),
       orbit (2* outside))=
       abX*kQ
        (2*W) lower a d n τ ell:=by
    unfold kQ
    rw[Zp,Zk]
    apply ZG rfl
    intro outside f8
    by_cases m6:ZD outside (2*W)
    · simp only[if_pos m6]
      have Jh:0<outside:=
       (ZK.mp f8).1
      dsimp[orbit,abX,Q,W]
      rw [z6
       S b n target a d outside (bZ lower n)
       τ ell aR ha hd cI jM eO hb
       Jh m6 k6]
      unfold gd
       cO
      ring
    · simp[jv,
       m6]
   rw[vh,Qy]
   ring
 · have iO:b9
     S target b a d=0:=by
    simp[b9,cI]
   change (∑ aD∈
    e8 W P,orbit aD)=_
   simp[iO]
   apply Y1
   intro aD bR
   have gT:0<aD:=
    (ZK.mp (ZB.mp bR).1).1
   exact Cm
    S b n target a d aD Q τ ell
    (fun p hp=> (aR p hp).1) ha hd eO cI
    gT k6
lemma Dt
  (S:Finset ℕ) (b:ℕ→ℕ) (J target:ℕ)
  (aR:∀ p∈S,p.Prime)
  (eO:target∈fo S b J):
  target< ∏ p∈S,p∧
   ∀ p∈S,¬ p∣target:=by
 classical
 unfold fo at eO
 obtain ⟨O8,yP⟩:=ZB.mp eO
 refine ⟨ZI.mp O8,?_⟩
 intro p hp
 have QN:p∣∏ q∈S,q:=
  Z6 (fun q:ℕ=>q) hp
 have cI:=yP.1.coprime_dvd_right QN
 exact (aR p hp).coprime_iff_not_dvd.mp cI.symm
lemma DU :
  rO:=by
 classical
 intro S b J target τ ell aR eO k_ j3 jG
  n dM k6 k8
 let W:=∏ p∈S,p
 let P:=aE n
 let lower :ℕ→ℕ:= fun m=>ZU (τ*(m:ℝ))
 let Q:=bZ lower n
 have iE:∀ p∈S,p.Prime:= fun p hp=> (aR p hp).1
 have acf:∀ p∈S,p.Prime∧3<p:=
  fun p hp=> ⟨(aR p hp).1,(aR p hp).2.1⟩
 obtain ⟨jM,uY⟩:=
  Dt
   S b J target iE eO
 have hb:∀ p∈S,¬ p∣b p:=by
  intro p hp o_
  exact (aR p hp).2.2.2
   (XO o_)
 rw [Ie
  S b n target P Q τ ell iE dM k8]
 unfold j7
 simp_rw[SF]
 apply ZG rfl
 intro a ha
 apply ZG rfl
 intro d hd
 have ajz:a∣W:=(Zi.mp ha).1
 have ajA:d∣W:=(Zi.mp hd).1
 let orbit:ℕ→ℂ:= fun aD =>
  fD
   S b n target a d aD Q τ ell
 have akQ :
   (∑ aD ∈ e8 W P,
       ∑ aP ∈ (ZC aD).filter
         (fun aP=>ZQ aP aD =1),
        ∑ dD ∈ ZC W,
         iz
          S b n target a d P Q τ ell
          (c9
            W aD aP
            (cT W dD)))=
       (∑ aD∈e8 W P,
         orbit aD).re:=by
  rw[SF]
  apply ZG rfl
  intro aD bR
  obtain ⟨lN,cI⟩:=
   ZB.mp bR
  obtain ⟨gT,oP⟩:=ZK.mp lN
  exact zC
   S b n target a d P Q aD τ ell iE
       dM k6 k8 gT oP cI
 have akR :=Ds
  S b n target a d lower τ ell acf ajz ajA
    jM uY hb k6
    (fun aD bR w8=>
       BJ
        S b n target a d aD Q τ ell acf
        (ZK.mp
          (ZB.mp bR).1).1 k6 w8)
 change
  (∑ aD ∈ e8 W P,
    ∑ aP ∈ (ZC aD).filter
        (fun aP=>ZQ aP aD =1),
       ∑ dD ∈ ZC W,
        iz
         S b n target a d P Q τ ell
         (c9
           W aD aP
           (cT W dD)))=_
 rw[akQ]
 exact congrArg Complex.re akR
lemma Cn
  (S:Finset ℕ) (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  ∀ᶠ n:ℕ in atTop,ZU (τ*(n:ℝ))≤n:=by
 filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
 have wJ:= oa
  S τ ell n aR hn k_.le j3.le (by linarith)
 unfold dO at wJ
 omega
lemma zQ
  (S:Finset ℕ) (b:ℕ→ℕ) (target:ℕ)
  (τ ell:ℝ)
  (aR:∀ p∈S,p.Prime)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  Tendsto
   (fun n :ℕ=>
    |(j7
         S b target (fun m=>ZU (τ*(m:ℝ)))
         n τ ell).re -
     gJ S b n target τ ell| /
         (n:ℝ)^2)
   atTop (nhds 0):=by
 have E4:=
  w_
   S b target (fun m=>ZU (τ*(m:ℝ))) aR
   (Cn
     S τ ell aR k_ j3 jG) τ ell
 apply Zq
  (Eventually.of_forall fun n=>by positivity)
  (Eventually.of_forall fun n=>?_) E4
 apply div_le_div_of_nonneg_right _ (by positivity)
 have qU :=Xk
  (j7
    S b target (fun m=>ZU (τ*(m:ℝ))) n τ ell -
     ((gJ
       S b n target τ ell:ℝ):ℂ))
 simpa only[Vt,Complex.ofReal_re] using qU
lemma C6
  (Ih:rO)
  (S:Finset ℕ) (b:ℕ→ℕ) (J target:ℕ) (τ ell:ℝ)
  (aR:
    ∀ p∈S,p.Prime∧3<p∧J<p∧b p % p≠0)
  (eO:target∈fo S b J)
  (k_:0<τ) (j3:0<ell)
  (jG:τ+ell< (1:ℝ)/10):
  Tendsto
    (fun n : ℕ=>
     |jA
          S b n target (aE n)
          (bZ
            (fun m=>ZU (τ*(m:ℝ))) n) τ ell -
      gJ S b n target τ ell| /
          (n:ℝ)^2)
    atTop (nhds 0):=by
 have iE:∀ p∈S,p.Prime:= fun p hp=> (aR p hp).1
 have Bn:=lA τ k_
 have k8:=r5
  (fun m=>ZU (τ*(m:ℝ))) (τ/2) (by positivity)
    Bn (∏ p∈S,p)
 have jP:=
  zQ
   S b target τ ell iE k_ j3 jG
 apply WL _ jP
 filter_upwards
  [g9.eventually
   (eventually_gt_atTop (0:ℕ)),k8] with n dM aob
 have hW:0< ∏ p∈S,p:=
  ZL fun p hp=> (iE p hp).pos
 have k6:0<bZ
   (fun m=>ZU (τ*(m:ℝ))) n:=by
  have jV:0< (∏ p∈S,p)*aE n:=
   YW hW dM
  nlinarith
 rw [Ih S b J target τ ell aR eO k_ j3 jG
  n dM k6 aob]
lemma z7 (hOMAStop1:_root_.vX)
  (Ih:rO):
  nZ:=by
 intro S b J τ ell aR k_ j3 jG target eO
 have iE:∀ p∈S,p.Prime:= fun p hp=> (aR p hp).1
 have mD:=
  (A9 (hOMAStop1:=hOMAStop1))
    S b J target τ ell iE eO k_ j3 jG
 have QV:=C6
  Ih S b J target τ ell aR eO k_ j3 jG
 exact oL
   (fun n =>gN
     S b n J target (aE n)
       (bZ
         (fun m=>ZU (τ*(m:ℝ))) n) τ ell)
   (fun n=>gJ
     S b n target τ ell)
   (fun n =>jA
     S b n target (aE n)
       (bZ
         (fun m=>ZU (τ*(m:ℝ))) n) τ ell)
   mD QV
lemma vV (hOMAStop1:_root_.vX):
  nZ:=by
 exact (z7 (hOMAStop1:=hOMAStop1))
  DU
lemma Bm (hOMAStop1:_root_.vX):
  pZ:=by
 exact KW.mp
  (vV (hOMAStop1:=hOMAStop1))
lemma zR (hOMAStop1:_root_.vX):
  m4:=by
 exact tA
  (Bm (hOMAStop1:=hOMAStop1))
lemma Cr (hOMAStop1:_root_.vX) (hOMAStop2:_root_.Od):
  qw:=by
 exact (sK (hOMAStop2:=hOMAStop2))
  (zR (hOMAStop1:=hOMAStop1))
end Erdos689
end
theorem OMA.solution:OMA.R_erdos_689_R1_H3_R1.H1:=by
 intro h1 h2 M R hM hR
 obtain rfl:M=Erdos689.L6:=
  funext fun S=>funext fun b=>funext fun n=>funext fun τ=>funext fun l=>funext fun e=>
   propext (hM S b n τ l e)
 obtain rfl:R=Erdos689.qV:=
  funext fun S=>funext fun b=>funext fun J=>funext fun r=>propext (hR S b J r)
 exact Erdos689.xB
  (Erdos689.zU
    (Erdos689.Cr (hOMAStop1:=h1) (hOMAStop2:=h2)))
