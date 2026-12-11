import OMAStatements.S_mo_412382
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
open scoped ContDiff
noncomputable section
open Complex renaming I_pow_four→Qn,I_ne_zero→Qo,slitPlane→Qp,exp→XL,log→XM,exp_nat_mul→ZF,ofReal_ne_zero→ZG
open Equiv renaming Perm→ZI
open Filter renaming Tendsto→vR,eventually_all→X8,inter_mem→X9
open Filter.Eventually renaming of_forall→ZH
open Fin renaming isValue→Xg,sum_univ_four→Xh,prod_univ_four→Xi,val_zero→J8
open Finset renaming sum_subset→vZ,subset_univ→Q1,prod_nonneg→Q2,prod_congr→Xj,sum_congr→Xk,mem_univ→Xl,mem_filter→Xm,sum_apply→Xn,univ→Zs,prod_const→Zt,prod_mul_distrib→Zu,prod_le_prod→Zv,induction_on→Zw
open Finsupp renaming mapDomain→Zy,single→Zz
open Fintype renaming linearIndependent_iff→XJ,card_fin→Zx
open Function renaming Injective→QO,update_of_ne→QP,update_self→QQ,comp_apply→QR,iterate_succ_apply'→QS
open Matrix renaming cons_val_zero→Xd,cons_val_one→Xe,cons_val→Xf
open Metric renaming ball→vM,ball_subset_ball→Qd,mem_ball_self→Qe,ball_mem_nhds→Qf,isOpen_ball→Qg,mem_ball→Qh,closedBall→Qi,mem_closedBall→Qj,mem_nhds_iff→Ql
open Module renaming finrank→XI
open Or renaming inl→ZC,inr→ZD
open Pi renaming smul_apply→vU,zero_apply→vV
open Quotient renaming out→XG,sound→XH
open Real renaming sqrt→vW,sqrt_pos→vX,dist_eq→vY,norm_of_nonneg→ZE
open Set renaming range→XK,Icc→ZA,mem_inter_iff→ZB
open _root_ renaming deriv→vN,mfderiv→vO,nhds→vP,nhdsWithin→vQ,ZMod→vS,MvPolynomial→vT,add_sub_cancel→Q3,div_mul_cancel₀→Q4,nsmul_eq_mul→Q5,div_eq_zero_iff→Q6,div_lt_iff₀→Q7,neg_ne_zero→Q8,two_ne_zero→Q9,le_max_left→Qa,le_max_right→Qc,isCompact_closedBall→Qm,DifferentiableAt→Qq,DifferentiableOn→Qr,Differentiable→Qs,ContinuousOn→Qt,ContinuousAt→Qu,Continuous→Qv,ContDiffOn→Qw,ContDiffAt→Qx,HasFDerivAt→Qy,HasDerivAt→Qz,MDifferentiableAt→QA,AnalyticOnNhd→QB,AnalyticAt→QC,TopologicalSpace→QD,OpenPartialHomeomorph→QE,modelWithCornersSelf→QF,TangentSpace→QG,Projectivization→QH,MultilinearMap→QI,LinearIndependent→QJ,FiniteDimensional→QK,connectedComponent→QL,IsClosed→QM,IsOpen→QN,iteratedDeriv→QT,pow_ne_zero→QU,mul_ne_zero→QV,div_ne_zero→QW,one_ne_zero→QX,sub_ne_zero→QY,sub_eq_zero→QZ,mul_eq_zero→X0,eq_zero_of_pow_eq_zero→X1,norm_pos_iff→X2,norm_nonneg→X3,norm_sub_rev→X4,norm_sub_le→X5,dist_eq_norm→X6,eventually_ne_nhds→X7,congr_arg→Xa
open _root_ renaming congr_fun→Xb,smul_eq_mul→Xc,hasDerivAt_id→Xo,contDiffOn_id→Xp,contDiffOn_const→Xq,contDiffOn_fun_id→Xr,continuousAt_id→Xs,continuousAt_const→Xt,continuous_const→Xu,continuous_apply→Xv,continuousOn_pi→Xw,differentiableAt_id→Xx,differentiableAt_const→Xy,differentiableOn_id→Xz,mul_div_cancel₀→XA,mul_div_cancel_left₀→XB,mul_div_cancel_right₀→XC,div_mul_eq_mul_div→XD,min_le_left→XE,min_le_right→XF,circleMap→XN,div_le_div_of_nonneg_left→XO,mul_comm→XP,mul_assoc→XQ,sub_self→XR,half_pos→XS,not_not→XT,eq_neg_of_add_eq_zero_left→XU,mul_pow→XV,one_mul→XW,mul_one→XX,pow_mul→XY,one_pow→XZ,pow_one→Z0,pow_succ→Z1,lt_of_lt_of_le→Z2,lt_of_le_of_lt→Z3,ContinuousLinearMap→Z4,continuousOn_const→Z5,dist_zero_right→Z6,right_ne_zero_of_mul→Z7,left_ne_zero_of_mul→Z8,if_pos→Z9,if_neg→Za,dif_pos→Zb,dif_neg→Zc,nhdsWithin_le_nhds→Zd,self_mem_nhdsWithin→Ze,mul_left_cancel₀→Zf,mul_right_cancel₀→Zg,pow_le_pow_left₀→Zh,mul_le_mul_of_nonneg_left→Zi
open _root_ renaming mul_le_mul_of_nonneg_right→Zj,inv_ne_zero→Zk,norm_mul→Zl,norm_div→Zm,norm_pow→Zn,norm_neg→Zo,norm_one→Zp,norm_zero→Zq,norm_sub_norm_le→Zr,add_comm→ZJ,sub_zero→ZK,zero_sub→ZL,add_zero→ZM,zero_add→ZN,mul_zero→ZO,zero_mul→ZP,div_pos→ZQ,mul_pos→ZR,lt_min→ZS,half_lt_self→ZT,le_trans→ZU,le_of_lt→ZV,ne_of_gt→ZW,zero_lt_one→ZX,zero_le_one→ZY,sq_nonneg→ZZ,pow_nonneg→J0,eq_div_iff→J1,div_eq_iff→J2,div_le_iff₀→J3,div_pow→J4,div_self→J5,div_one→J6,zero_div→J7,analyticAt_id→J9,analyticAt_const→Ja,isClosed_eq→Jb
private lemma vL{α}[PseudoMetricSpace α]{x z:α}{r:ℝ}(h:z∈Metric.ball x r):Metric.ball x r∈nhds z:=Metric.isOpen_ball.mem_nhds h
private abbrev Jc:=OMA.S_mo_412382.pluricanonicalSpace
open Complex Metric Function Filter
open Finset (sum_const prod_const prod_mul_distrib prod_le_prod sum_le_sum single_le_sum mem_singleton sum_eq_single prod_eq_single sum_eq_zero prod_ne_zero_iff card_univ card_fin sum_add_distrib mul_sum sum_mul sum_const_zero card_le_card eq_of_subset_of_card_le card_image_of_injective mem_image sum_boole univ_nonempty nonempty_of_ne_empty card_pos card_eq_zero insert_eq mem_insert mem_erase card_erase_of_mem sum_erase_add prod_insert sum_insert disjoint_left card_union_of_disjoint sdiff_subset)
private def qB (n:ℕ) (w₀ a:ℂ):ℂ :=
 w₀*XL (XM (a/w₀^n)/(n:ℂ))
private lemma zU {c a:ℂ}(hc:c≠0) (ha:a∈vM c ‖c‖) :
  a/c∈Qp:=by
 rw[mem_slitPlane_iff];left
 have h1:‖a/c-1‖<1:=by
  have h2:a/c-1=(a-c)/c:=by field_simp
  rw[h2,Zm];rw[Qh,X6] at ha;exact(div_lt_one (X2.mpr hc)).mpr ha
 have hre:-(a/c-1).re≤‖a/c-1‖:=by
  calc
   -(a/c-1).re≤|(a/c-1).re|:=neg_le_abs _
   _≤‖a/c-1‖:=Complex.abs_re_le_norm _
 have:(a/c-1).re=(a/c).re-1:=by simp
 linarith
private lemma xT {n:ℕ}{w₀:ℂ}(hw:w₀≠0) :
  qB n w₀ (w₀^n)=w₀:=by
 have hwn:w₀^n≠0:=QU n hw;simp[qB,J5 hwn]
private lemma z4 {n:ℕ}(hn:n≠0) {w₀ a:ℂ}(hw:w₀≠0) (ha:a∈vM (w₀^n) ‖w₀^n‖) :
  (qB n w₀ a)^n=a:=by
 have hwn:w₀^n≠0:=QU n hw;have o:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn;have ha0:a/w₀^n≠0:=Complex.slitPlane_ne_zero (zU hwn ha)
 unfold qB
 rw[XV,←ZF,XA _ o,exp_log ha0];exact XA a hwn
private lemma xf {n:ℕ}{w₀:ℂ}(hw:w₀≠0) :
  Qw ℂ ∞ (qB n w₀) (vM (w₀^n) ‖w₀^n‖):=by
 have hwn:w₀^n≠0:=QU n hw;intro a ha;have hslit:a/w₀^n∈Qp:=zU hwn ha
 have hdiv:Qx ℂ ∞ (fun z:ℂ=>z/w₀^n) a :=
  contDiffAt_id.div_const (w₀^n)
 have hlog:Qx ℂ ∞ (fun z:ℂ=>XM (z/w₀^n)) a :=
  Qx.comp (g:=XM) a (contDiffAt_log hslit) hdiv
 have hexp:Qx ℂ ∞
   (fun z:ℂ=>w₀*XL (XM (z/w₀^n)/(n:ℂ))) a :=
  contDiffAt_const.mul
   (Qx.comp (g:=XL) a contDiff_exp.contDiffAt
    (hlog.div_const (n:ℂ)))
 exact hexp.contDiffWithinAt
private lemma zd {z:ℂ}(hz:z^8=1) (hne:z≠1) :
  (1/2:ℝ)≤‖z-1‖:=by
 by_contra hlt;push Not at hlt
 have hfac:(z-1)*(z+1)*(z^2+1)*(z^4+1)=0:=by
  linear_combination hz
 rcases X0.mp hfac with h123|h4
 ·
  rcases X0.mp h123 with h12|h3
  ·
   rcases X0.mp h12 with h1|h2
   · exact hne (QZ.mp h1)
   ·
    have hz1:z=-1:=XU h2
    rw[hz1] at hlt;norm_num at hlt
  ·
   have hre:z.re^2-z.im^2=-1:=by
    have:=Xa Complex.re h3
    simp[sq] at this;linarith
   have hre1:|z.re-1| < 1/2 :=
    Z3 (Complex.abs_re_le_norm (z-1)) hlt
   have him1:|z.im| < 1/2:=by
    have:=Z3 (Complex.abs_im_le_norm (z-1)) hlt
    simpa using this
   rw[abs_lt] at hre1 him1;nlinarith
 ·
  have o:‖z‖=1:=by
   have Y:‖z‖^8=(1:ℝ)^8:=by rw[←Zn,hz,Zp,XZ]
   exact(pow_left_inj₀ (X3 z) ZY (by norm_num:8≠0)).mp Y
  have hre1:1/2<z.re:=by
   have:=Z3 (Complex.abs_re_le_norm (z-1)) hlt
   simp only[sub_re,one_re,abs_lt] at this;linarith
  have hsq:z.re^2+z.im^2=1:=by
   have:=Complex.normSq_eq_norm_sq z
   rw[o,XZ,Complex.normSq_apply] at this;linarith
  have a1:(z^4).re=8*z.re^4-8*z.re^2+1:=by
   have:(z^4).re=z.re^4-6*z.re^2*z.im^2+z.im^4:=by
    simp[Z1,XQ];ring
   have him2:z.im^2=1-z.re^2:=by linarith
   have J:z.im^4=(1-z.re^2)^2:=by
    calc
     z.im^4=(z.im^2)^2:=by ring
     _=(1-z.re^2)^2:=by rw[him2]
   rw[this,him2,J];ring
  have a0:(z^4).re=-1:=by
   have:=Xa Complex.re h4
   simp at this;linarith
  have hge:z.re^2>1/4:=by nlinarith
  have hle:z.re^2≤1:=by nlinarith[ZZ z.im]
  have hsub:8*z.re^4-8*z.re^2+2=0:=by linarith
  have:(2*z.re^2-1)^2=0:=by linarith
  have a2:z.re^2=1/2:=by nlinarith
  have D:z.re>3/4→False:=by
   intro h;nlinarith
  have hlt2:(z.re-1)^2+z.im^2<1/4:=by
   have hns:Complex.normSq (z-1)=‖z-1‖^2:=Complex.normSq_eq_norm_sq (z-1)
   have:Complex.normSq (z-1)=(z.re-1)^2+z.im^2:=by
    simp[Complex.normSq_apply,sq]
   nlinarith[X3 (z-1)]
  have O:z.re>7/8:=by nlinarith
  exact D (by linarith)
private lemma jO {n:ℕ}(hn:n ∣ 8) {w₀ w₁ w₂:ℂ}(hw₀:w₀≠0) (hp:w₁^n=w₂^n) (h₁:w₁∈vM w₀ (‖w₀‖/6))
  (h₂:w₂∈vM w₀ (‖w₀‖/6)):w₁=w₂:=by
 have hw₀p:0<‖w₀‖:=X2.mpr hw₀;rw[Qh,X6] at h₁ h₂
 have J:5*‖w₀‖/6<‖w₂‖:=by
  have:=Zr w₀ w₂
  rw[X4] at this;linarith
 have o:w₂≠0:=X2.mp (by linarith)
 have D:(w₁/w₂)^8=1:=by
  rcases hn with⟨k,hk⟩;rw[hk,J4,XY,XY,hp,J5 (QU k (QU n o))]
 by_contra hne;have hqne:w₁/w₂≠1:=fun h=>hne ((div_eq_one_iff_eq o).mp h);have hge:=zd D hqne
 have hdiff:‖w₁-w₂‖<‖w₀‖/3:=by
  calc
   ‖w₁-w₂‖=‖(w₁-w₀)-(w₂-w₀)‖:=by ring_nf
   _≤‖w₁-w₀‖+‖w₂-w₀‖:=X5 _ _
   _<‖w₀‖/6+‖w₀‖/6:=add_lt_add h₁ h₂
   _=‖w₀‖/3:=by ring
 have O:‖w₁/w₂-1‖<1/2:=by
  have:w₁/w₂-1=(w₁-w₂)/w₂:=by field_simp
  rw[this,Zm,Q7 (by linarith)];linarith
 linarith
private lemma kd {n:ℕ}(hn0:n≠0) (O:n ∣ 8) {w₀:ℂ}(hw₀:w₀≠0) :∃ δ:ℝ,0<δ∧δ≤‖w₀^n‖ ∧∀{a w:ℂ},a∈vM (w₀^n) δ→w∈vM w₀ (‖w₀‖/6) →
    w^n=a→w=qB n w₀ a:=by
 have hwnp:0<‖w₀^n‖:=X2.mpr (QU n hw₀)
 have hcont:Qu (qB n w₀) (w₀^n) :=
  ((xf (n:=n) hw₀).continuousOn.continuousAt
   (vL (Qe hwnp)))
 rw[continuousAt_iff] at hcont;rcases hcont (‖w₀‖/6) (ZQ (X2.mpr hw₀) (by norm_num)) with⟨δ₁,o,hδ₁⟩
 refine⟨min δ₁ ‖w₀^n‖,ZS o hwnp,XF _ _,?_⟩
 intro a w ha hw hwa;have ha1:a∈vM (w₀^n) δ₁:=Qd (XE _ _) ha;have D:a∈vM (w₀^n) ‖w₀^n‖:=Qd (XF _ _) ha
 have J:qB n w₀ a∈vM w₀ (‖w₀‖/6):=by
  have:=hδ₁ ha1
  rwa[xT hw₀] at this
 exact jO O hw₀ (hwa.trans (z4 hn0 hw₀ D).symm) hw J
private structure qi (C:Type) [QD C] where
 qQ:C→ℝ
 qn:∀ p,0<qQ p
 q3:C→QE C ℂ
 qd:∀ p,(q3 p).target=vM 0 (qQ p)
 qp:∀ p,p∈(q3 p).source
 qv:∀ p,q3 p p=0
 zA:∀ p q,Qw ℂ ∞ ((q3 q)∘(q3 p).symm) ((q3 p).target∩(q3 p).symm ⁻¹' (q3 q).source)
 qE:C→C
 zO:∀ p,(qE^[4]) p=p
 jb:Qv qE
 je:∀ p q,Qw ℂ ∞ ((q3 q)∘qE∘(q3 p).symm) ((q3 p).target∩(q3 p).symm ⁻¹' (qE ⁻¹' (q3 q).source))
private lemma q9 {C:Type} [QD C] (A:qi C) (k:ℕ) (p q:C) :
  QN ((A.q3 p).target∩(A.q3 p).symm ⁻¹' ((A.qE^[k]) ⁻¹' (A.q3 q).source)) :=
 (A.q3 p).continuousOn_invFun.isOpen_inter_preimage (A.q3 p).open_target ((A.jb.iterate k).isOpen_preimage _ (A.q3 q).open_source)
private lemma qh {C:Type} [QD C] (A:qi C) :∀(k:ℕ) (p q:C),Qw ℂ ∞ ((A.q3 q)∘(A.qE^[k])∘(A.q3 p).symm)
    ((A.q3 p).target∩(A.q3 p).symm ⁻¹' ((A.qE^[k]) ⁻¹' (A.q3 q).source))
 | 0,p,q=>A.zA p q
 | k+1,p,q=>by
  intro z hz;have hz_t:z∈(A.q3 p).target:=hz.1;set x:C:=(A.q3 p).symm z;set y:C:=(A.qE^[k]) x;have hy_src:y∈(A.q3 y).source:=A.qp y;have o:z∈(A.q3 p).target ∩(A.q3 p).symm ⁻¹' ((A.qE^[k]) ⁻¹' (A.q3 y).source):=⟨hz_t,hy_src⟩;have h1:=(qh A k p y z o).contDiffAt ((q9 A k p y).mem_nhds o);set w:ℂ:=A.q3 y y
  have D:w∈(A.q3 y).target ∩
    (A.q3 y).symm ⁻¹' (A.qE ⁻¹' (A.q3 q).source):=by
   refine⟨(A.q3 y).map_source hy_src,?_⟩
   change A.qE ((A.q3 y).symm (A.q3 y y))∈(A.q3 q).source;rw[(A.q3 y).left_inv hy_src]
   have J:A.qE ((A.qE^[k]) x)∈(A.q3 q).source:=by
    simpa only[Set.mem_preimage,QS] using hz.2
   exact J
  have h2:=(A.je y q w D).contDiffAt ((q9 A 1 y q).mem_nhds D);have hcomp:Qx ℂ ∞ (((A.q3 q)∘A.qE∘(A.q3 y).symm) ∘((A.q3 y)∘(A.qE^[k])∘(A.q3 p).symm)) z:=h2.comp z h1
  have heq:((A.q3 q)∘(A.qE^[k+1])∘(A.q3 p).symm)=ᶠ[vP z] (((A.q3 q)∘A.qE∘(A.q3 y).symm) ∘
     ((A.q3 y)∘(A.qE^[k])∘(A.q3 p).symm)):=by
   filter_upwards[(q9 A k p y).mem_nhds o] with u hu;simp only[QR,QS];rw[(A.q3 y).left_inv hu.2]
  exact(hcomp.congr_of_eventuallyEq heq).contDiffWithinAt
private structure qm {C:Type} [QD C] (A:qi C) (j:ℕ) where
 coeff:C→ℂ→ℂ
 zo:∀ p,Qr ℂ (coeff p) (vM 0 (A.qQ p))
 xM:∀(p q:C) (z:ℂ),z∈vM 0 (A.qQ p) →(A.q3 p).symm z∈(A.q3 q).source →coeff p z=coeff q (A.q3 q ((A.q3 p).symm z)) *(vN ((A.q3 q)∘(A.q3 p).symm) z)^j
private def qs {C:Type} [QD C]{A:qi C}{j:ℕ}
  (σ:qm A j) (χ:ℕ):Prop :=
 ∀(p q:C) (z:ℂ),z∈vM 0 (A.qQ p) →A.qE ((A.q3 p).symm z)∈(A.q3 q).source →σ.coeff q (A.q3 q (A.qE ((A.q3 p).symm z))) *
   (vN ((A.q3 q)∘A.qE∘(A.q3 p).symm) z)^j =
  I^(χ % 4)*σ.coeff p z
private def qm.one {C:Type} [QD C] (A:qi C):qm A 0 where
 coeff _ _:=1
 zo _:=differentiableOn_const 1
 xM _ _ _ _ _:=by simp
private lemma zw {C:Type} [QD C] (A:qi C) :
  qs (qm.one A) 0:=by
 intro _ _ _ _ _;simp[qm.one]
private def qm.mul {C:Type} [QD C]{A:qi C}
  {j₁ j₂:ℕ}(σ₁:qm A j₁) (σ₂:qm A j₂):qm A (j₁+j₂) where
 coeff p z:=σ₁.coeff p z*σ₂.coeff p z
 zo p:=(σ₁.zo p).mul (σ₂.zo p)
 xM p q z hz hq:=by
  rw[σ₁.xM p q z hz hq,σ₂.xM p q z hz hq,pow_add];ring
private lemma qN (n:ℕ):I^(n % 4)=I^n:=by
 conv_rhs=>rw[←Nat.div_add_mod n 4]
 rw[pow_add,XY,Qn,XZ,XW]
private lemma xr {C:Type} [QD C]{A:qi C}
  {j₁ j₂ χ₁ χ₂:ℕ}{σ₁:qm A j₁}{σ₂:qm A j₂}
  (h₁:qs σ₁ χ₁) (h₂:qs σ₂ χ₂) :
  qs (σ₁.mul σ₂) (χ₁+χ₂):=by
 intro p q z hz hq;have e₁:=h₁ p q z hz hq;have e₂:=h₂ p q z hz hq;simp only[qm.mul,pow_add,qN] at e₁ e₂ ⊢
 linear_combination (σ₂.coeff q (A.q3 q (A.qE ((A.q3 p).symm z))) *
   vN (A.q3 q∘A.qE∘(A.q3 p).symm) z^j₂)*e₁ +
  (I^χ₁*σ₁.coeff p z)*e₂
private lemma xW {C:Type} [QD C]{A:qi C}
  {j χ:ℕ}{σ:qm A j}(hσ:qs σ χ) :
  ∀(k:ℕ) (p q:C) (z:ℂ),z∈vM 0 (A.qQ p) →(A.qE^[k]) ((A.q3 p).symm z)∈(A.q3 q).source →σ.coeff q (A.q3 q ((A.qE^[k]) ((A.q3 p).symm z))) *
    (vN ((A.q3 q)∘(A.qE^[k])∘(A.q3 p).symm) z)^j =
   I^(k*χ)*σ.coeff p z
 | 0,p,q,z,hz,hq=>by
  have hc:=σ.xM p q z hz hq;simp only[Function.iterate_zero,id_eq,ZP,pow_zero,XW];exact hc.symm
 | k+1,p,q,z,hz,hq=>by
  set y:C:=(A.qE^[k]) ((A.q3 p).symm z);have hy_src:y∈(A.q3 y).source:=A.qp y;have h1:=xW hσ k p y z hz hy_src;set w:ℂ:=A.q3 y y
  have o:w∈vM 0 (A.qQ y):=by
   rw[←A.qd y];exact(A.q3 y).map_source hy_src
  have hwy:A.qE ((A.q3 y).symm w)∈(A.q3 q).source:=by
   rw[(A.q3 y).left_inv hy_src];simpa[y,QS] using hq
  have h2:=hσ y q w o hwy;rw[qN] at h2;have hz_t:z∈(A.q3 p).target:=by rwa[A.qd p]
  have J:w∈(A.q3 y).target:=by rwa[A.qd y]
  have hd1:Qq ℂ ((A.q3 y)∘(A.qE^[k])∘(A.q3 p).symm) z :=
   ((qh A k p y z ⟨hz_t,hy_src⟩).contDiffAt
    ((q9 A k p y).mem_nhds ⟨hz_t,hy_src⟩)).differentiableAt (by simp)
  have hd2:Qq ℂ ((A.q3 q)∘A.qE∘(A.q3 y).symm) w :=
   ((A.je y q w ⟨J,hwy⟩).contDiffAt
    ((q9 A 1 y q).mem_nhds ⟨J,hwy⟩)).differentiableAt (by simp)
  have D:vN ((A.q3 q)∘(A.qE^[k+1])∘(A.q3 p).symm) z =vN ((A.q3 q)∘A.qE∘(A.q3 y).symm) w *
     vN ((A.q3 y)∘(A.qE^[k])∘(A.q3 p).symm) z:=by
   have heq:(((A.q3 q)∘A.qE∘(A.q3 y).symm) ∘((A.q3 y)∘(A.qE^[k])∘(A.q3 p).symm))=ᶠ[vP z]
     ((A.q3 q)∘(A.qE^[k+1])∘(A.q3 p).symm):=by
    filter_upwards[(q9 A k p y).mem_nhds ⟨hz_t,hy_src⟩] with u hu;simp only[QR,QS];rw[(A.q3 y).left_inv hu.2]
   rw[←heq.deriv_eq,deriv_comp z hd2 hd1]
   rfl
  have hpt:A.q3 q (A.qE ((A.q3 y).symm w)) =
    A.q3 q ((A.qE^[k+1]) ((A.q3 p).symm z)):=by
   rw[(A.q3 y).left_inv hy_src];simp[y,QS]
  rw[D,XV,←hpt]
  calc
   σ.coeff q (A.q3 q (A.qE ((A.q3 y).symm w))) *
     (vN (A.q3 q∘A.qE∘(A.q3 y).symm) w^j *vN (A.q3 y∘(A.qE^[k])∘(A.q3 p).symm) z^j)
    = (σ.coeff q (A.q3 q (A.qE ((A.q3 y).symm w))) *
      vN (A.q3 q∘A.qE∘(A.q3 y).symm) w^j) *
     vN (A.q3 y∘(A.qE^[k])∘(A.q3 p).symm) z^j:=by ring
   _=I^χ*(σ.coeff y w *
      vN (A.q3 y∘(A.qE^[k])∘(A.q3 p).symm) z^j):=by rw[h2];ring
   _=I^χ*(I^(k*χ)*σ.coeff p z):=by rw[h1]
   _=I^((k+1)*χ)*σ.coeff p z:=by
     rw[add_mul,XW,pow_add];ring
private lemma x1 {f:ℂ→ℂ}{z:ℂ}
  (hf:Qx ℂ ∞ f z):Qq ℂ (vN f) z:=by
 have h1:Qx ℂ ∞ (fun u=>fderiv ℂ f u 1) z :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
 have heq:vN f=ᶠ[vP z] fun u=>fderiv ℂ f u 1 :=
  ZH fun u=>rfl
 exact(h1.differentiableAt (by simp)).congr_of_eventuallyEq heq.symm
private abbrev kY (n:ℕ):Type:=Fin n→ℂ
private abbrev vy (n:ℕ):ModelWithCorners ℂ (kY n) (kY n) :=
 QF ℂ (kY n)
private abbrev qj:Type:=kY 2
private abbrev q8:ModelWithCorners ℂ qj qj:=vy 2
private def ze {C₁ C₂:Type} [QD C₁] [QD C₂]
  (A₁:qi C₁) (A₂:qi C₂) (k:ℕ) (x:C₁ × C₂):C₁ × C₂ :=
 ((A₁.qE^[k]) x.1,(A₂.qE^[k]) x.2)
private lemma jV {C₁ C₂:Type} [QD C₁] [QD C₂] (A₁:qi C₁) (A₂:qi C₂) (j k:ℕ) (x:C₁ × C₂) :
  ze A₁ A₂ (j+k) x=ze A₁ A₂ j (ze A₁ A₂ k x):=by
 simp[ze,iterate_add_apply]
private lemma xt {C₁ C₂:Type} [QD C₁] [QD C₂] (A₁:qi C₁) (A₂:qi C₂) (k:ℕ) (x:C₁ × C₂) :
  ze A₁ A₂ (k % 4) x=ze A₁ A₂ k x:=by
 have o:∀{T:Type}(f:T→T),(∀ t,(f^[4]) t=t) →
   ∀ m t,(f^[4*m]) t=t:=by
  intro T f hf m
  induction m with
  | zero=>intro t;rfl
  | succ m ih =>
   intro t;rw[Nat.mul_succ,iterate_add_apply,hf,ih]
 conv_rhs=>rw[←Nat.div_add_mod k 4]
 simp only[ze,iterate_add_apply,o A₁.qE A₁.zO (k/4),o A₂.qE A₂.zO (k/4)]
private lemma ki {C₁ C₂:Type} [QD C₁] [QD C₂] (A₁:qi C₁) (A₂:qi C₂) (k:ℕ) :
  Qv (ze A₁ A₂ k) :=
 ((A₁.jb.iterate k).comp continuous_fst).prodMk ((A₂.jb.iterate k).comp continuous_snd)
private def zY {C₁ C₂:Type} [QD C₁] [QD C₂]
  (A₁:qi C₁) (A₂:qi C₂):Setoid (C₁ × C₂) where
 r x y:=∃ k:Fin 4,ze A₁ A₂ k.val x=y
 iseqv:={
  refl:=fun x=>⟨0,rfl⟩
  symm:=by
   rintro x y ⟨k,rfl⟩
   refine⟨⟨(4-k.val) % 4,Nat.mod_lt _ (by norm_num)⟩,?_⟩
   rw[xt,←jV,Nat.sub_add_cancel (ZV k.isLt),← xt]
   rfl
  trans:=by
   rintro x y z ⟨j,rfl⟩ ⟨k,rfl⟩
   refine⟨⟨(k.val+j.val) % 4,Nat.mod_lt _ (by norm_num)⟩,?_⟩
   rw[xt,jV]
 }
private def qy {C₁ C₂:Type} [QD C₁] [QD C₂]
  (A₁:qi C₁) (A₂:qi C₂):Type :=
 Quotient (zY A₁ A₂)
private instance vo {C₁ C₂:Type} [QD C₁] [QD C₂] (A₁:qi C₁) (A₂:qi C₂) :
  QD (qy A₁ A₂) :=
 inferInstanceAs (QD (Quotient (zY A₁ A₂)))
private def j3 {C₁ C₂:Type} [QD C₁] [QD C₂]
  (A₁:qi C₁) (A₂:qi C₂):C₁ × C₂→qy A₁ A₂ :=
 Quotient.mk (zY A₁ A₂)
private lemma jt {C₁ C₂:Type} [QD C₁] [QD C₂]
  (A₁:qi C₁) (A₂:qi C₂):IsOpenMap (j3 A₁ A₂):=by
 intro U o;change QN (j3 A₁ A₂ ⁻¹' (j3 A₁ A₂ '' U))
 have hpre:j3 A₁ A₂ ⁻¹' (j3 A₁ A₂ '' U)=⋃ k:Fin 4,ze A₁ A₂ k.val ⁻¹' U:=by
  ext x;simp only[Set.mem_preimage,Set.mem_image,Set.mem_iUnion]
  constructor
  ·
   rintro ⟨y,hy,hxy⟩
   rcases Quotient.exact hxy with⟨k,rfl⟩
   refine⟨⟨(4-k.val) % 4,Nat.mod_lt _ (by norm_num)⟩,?_⟩
   rwa[xt,←jV,Nat.sub_add_cancel (ZV k.isLt),← xt]
  ·
   rintro ⟨k,hk⟩
   exact⟨ze A₁ A₂ k.val x,hk,(XH (s:=zY A₁ A₂) ⟨k,rfl⟩).symm⟩
 rw[hpre];exact isOpen_iUnion fun k=>(ki A₁ A₂ k.val).isOpen_preimage U o
private lemma jP {C₁ C₂:Type} [QD C₁] [QD C₂] [CompactSpace C₁] [CompactSpace C₂] (A₁:qi C₁) (A₂:qi C₂) :
  CompactSpace (qy A₁ A₂) :=
 Quotient.compactSpace
private lemma jz {C₁ C₂:Type} [QD C₁] [QD C₂] [ConnectedSpace C₁] [ConnectedSpace C₂] (A₁:qi C₁) (A₂:qi C₂) :
  ConnectedSpace (qy A₁ A₂):=by
 have o:Surjective (j3 A₁ A₂):=Quotient.mk_surjective
 have hpre:IsPreconnected (Set.univ:Set (qy A₁ A₂)):=by
  rw[←Set.image_univ_of_surjective o];exact isPreconnected_univ.image (j3 A₁ A₂) continuous_quot_mk.continuousOn
 have hp:PreconnectedSpace (qy A₁ A₂):=preconnectedSpace_iff_univ.mpr hpre;have hne:Nonempty (qy A₁ A₂):=Nonempty.map (j3 A₁ A₂) inferInstance;exact @ConnectedSpace.mk _ _ hp hne
private lemma kA {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁] [T2Space C₂] (A₁:qi C₁) (A₂:qi C₂) :
  T2Space (qy A₁ A₂):=by
 refine⟨fun a b hab=>?_⟩
 rcases Quotient.exists_rep a with⟨x,rfl⟩;rcases Quotient.exists_rep b with⟨y,rfl⟩;have hne:∀ k:Fin 4,ze A₁ A₂ k.val x≠y:=fun k hk =>hab (XH ⟨k,hk⟩)
 choose Uk Vk o D hxk Y hdisj using fun k:Fin 4=>t2_separation (hne k)
 let U:Set (C₁ × C₂):=⋂ k:Fin 4,ze A₁ A₂ k.val ⁻¹' Uk k;let V:Set (C₁ × C₂):=⋂ k:Fin 4,Vk k;have hUo:QN U:=isOpen_iInter_of_finite fun k =>(ki A₁ A₂ k.val).isOpen_preimage _ (o k);have hVo:QN V:=isOpen_iInter_of_finite fun k=>D k;have J:x∈U:=Set.mem_iInter.mpr fun k=>hxk k;have O:y∈V:=Set.mem_iInter.mpr fun k=>Y k
 refine⟨j3 A₁ A₂ '' U,j3 A₁ A₂ '' V,jt A₁ A₂ U hUo,jt A₁ A₂ V hVo,⟨x,J,rfl⟩,⟨y,O,rfl⟩,Set.disjoint_left.mpr ?_⟩
 rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,huv⟩
 rcases Quotient.exact huv.symm with⟨k,rfl⟩;exact Set.disjoint_left.mp (hdisj k) (Set.mem_iInter.mp hu k) (Set.mem_iInter.mp hv k)
private lemma zM {C₁:Type} [QD C₁] [T2Space C₁] (A₁:qi C₁) (qf:∀ p (k:Fin 4),(A₁.qE^[k.val]) p=p→k=0) (p:C₁) :∃ r:ℝ,0<r∧r≤A₁.qQ p ∧∀(k:Fin 4) {z w:ℂ},z∈vM 0 r→w∈vM 0 r →
    (A₁.qE^[k.val]) ((A₁.q3 p).symm z)=(A₁.q3 p).symm w→k=0∧z=w:=by
 have o:∀ k:Fin 4,k≠0→∃ r:ℝ,0<r∧r≤A₁.qQ p ∧∀{z w:ℂ},z∈vM 0 r→w∈vM 0 r →
    (A₁.qE^[k.val]) ((A₁.q3 p).symm z)≠(A₁.q3 p).symm w:=by
  intro k hk
  have hp0:(A₁.q3 p).symm 0=p:=by
   rw[←A₁.qv p,(A₁.q3 p).left_inv (A₁.qp p)]
  have hne:(A₁.qE^[k.val]) p≠p:=fun h=>hk (qf p k h);rcases t2_separation hne with⟨U,V,hUo,hVo,a0,hpV,Y⟩
  have h0t:(0:ℂ)∈(A₁.q3 p).target:=by
   rw[A₁.qd p];exact Qe (A₁.qn p)
  have hc1:Qu ((A₁.qE^[k.val])∘(A₁.q3 p).symm) 0 :=
   (A₁.jb.iterate k.val).continuousAt.comp ((A₁.q3 p).continuousOn_invFun.continuousAt ((A₁.q3 p).open_target.mem_nhds h0t))
  have hc2:Qu (A₁.q3 p).symm 0 :=
   (A₁.q3 p).continuousOn_invFun.continuousAt ((A₁.q3 p).open_target.mem_nhds h0t)
  have D:((A₁.qE^[k.val])∘(A₁.q3 p).symm) ⁻¹' U∈vP (0:ℂ) :=
   hc1.preimage_mem_nhds (by simpa[hp0] using hUo.mem_nhds a0)
  have J:(A₁.q3 p).symm ⁻¹' V∈vP (0:ℂ) :=
   hc2.preimage_mem_nhds (by simpa[hp0] using hVo.mem_nhds hpV)
  rcases Ql.mp (X9 D J) with⟨δ,hδp,hδ⟩
  refine⟨min δ (A₁.qQ p),ZS hδp (A₁.qn p),XF _ _,?_⟩
  intro z w hz hw heq
  have O:(A₁.qE^[k.val]) ((A₁.q3 p).symm z)∈U :=
   (hδ (Qd (XE _ _) hz)).1
  have a1:(A₁.q3 p).symm w∈V :=
   (hδ (Qd (XE _ _) hw)).2
  rw[heq] at O;exact Set.disjoint_left.mp Y O a1
 rcases o 1 (fun h=>by have:=Xa Fin.val h;norm_num at this) with
  ⟨r₁,hr₁p,hr₁le,hr₁⟩
 rcases o 2 (fun h=>by have:=Xa Fin.val h;norm_num at this) with
  ⟨r₂,hr₂p,hr₂le,hr₂⟩
 rcases o 3 (fun h=>by have:=Xa Fin.val h;norm_num at this) with
  ⟨r₃,hr₃p,hr₃le,hr₃⟩
 refine⟨min r₁ (min r₂ r₃),ZS hr₁p (ZS hr₂p hr₃p),ZU (XE _ _) hr₁le,?_⟩
 intro k z w hz hw heq;have hsub1:min r₁ (min r₂ r₃)≤r₁:=XE _ _;have hsub2:min r₁ (min r₂ r₃)≤r₂:=ZU (XF _ _) (XE _ _);have hsub3:min r₁ (min r₂ r₃)≤r₃:=ZU (XF _ _) (XF _ _)
 fin_cases k
 ·
  refine⟨rfl,?_⟩
  have hzt:z∈(A₁.q3 p).target:=by
   rw[A₁.qd p];exact Qd (ZU hsub1 hr₁le) hz
  have hwt:w∈(A₁.q3 p).target:=by
   rw[A₁.qd p];exact Qd (ZU hsub1 hr₁le) hw
  exact(A₁.q3 p).symm.injOn hzt hwt heq
 · exact absurd heq (hr₁ (Qd hsub1 hz) (Qd hsub1 hw))
 · exact absurd heq (hr₂ (Qd hsub2 hz) (Qd hsub2 hw))
 · exact absurd heq (hr₃ (Qd hsub3 hz) (Qd hsub3 hw))
private def x2 {C:Type} [QD C] (A:qi C):Prop :=
 ∀ p (k:Fin 4),(A.qE^[k.val]) p=p→k=0
private def xe {C₁:Type} [QD C₁] [T2Space C₁]
  (A₁:qi C₁) (qf:x2 A₁) (p:C₁):ℝ :=
 (zM A₁ qf p).choose
private lemma qX {C₁:Type} [QD C₁] [T2Space C₁]
  (A₁:qi C₁) (qf:x2 A₁) (p:C₁):0<xe A₁ qf p :=
 (zM A₁ qf p).choose_spec.1
private lemma xu {C₁:Type} [QD C₁] [T2Space C₁]
  (A₁:qi C₁) (qf:x2 A₁) (p:C₁):xe A₁ qf p≤A₁.qQ p :=
 (zM A₁ qf p).choose_spec.2.1
private lemma va {C₁:Type} [QD C₁] [T2Space C₁] (A₁:qi C₁) (qf:x2 A₁) (p:C₁) (k:Fin 4) {z w:ℂ} (hz:z∈vM 0 (xe A₁ qf p)) (hw:w∈vM 0 (xe A₁ qf p)) (heq:(A₁.qE^[k.val]) ((A₁.q3 p).symm z)=(A₁.q3 p).symm w) :
  k=0∧z=w :=
 (zM A₁ qf p).choose_spec.2.2 k hz hw heq
private def jS (r₁ r₂:ℝ):Set qj :=
 {z|z 0∈vM (0:ℂ) r₁∧z 1∈vM (0:ℂ) r₂}
private lemma zv (r₁ r₂:ℝ):QN (jS r₁ r₂):=by
 have h0:QN {z:qj|‖z 0‖<r₁} :=
  isOpen_lt (continuous_norm.comp (Xv (0:Fin 2))) Xu
 have h1:QN {z:qj|‖z 1‖<r₂} :=
  isOpen_lt (continuous_norm.comp (Xv (1:Fin 2))) Xu
 convert h0.inter h1 using 1
 ext z;simp[jS,Qh]
private def kn {C₁ C₂:Type} [QD C₁] [QD C₂] (A₁:qi C₁) (A₂:qi C₂) (x:C₁ × C₂) (z:qj) :
  qy A₁ A₂ :=
 j3 A₁ A₂ ((A₁.q3 x.1).symm (z 0),(A₂.q3 x.2).symm (z 1))
private lemma kP {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁] (A₁:qi C₁) (qf:x2 A₁) (A₂:qi C₂) (x:C₁ × C₂) :
  Set.InjOn (kn A₁ A₂ x) (jS (xe A₁ qf x.1) (A₂.qQ x.2)):=by
 intro z hz w hw heq;rcases Quotient.exact heq with⟨k,hk⟩
 have hk1:(A₁.qE^[k.val]) ((A₁.q3 x.1).symm (z 0))=(A₁.q3 x.1).symm (w 0) :=
  Xa Prod.fst hk
 have ⟨hk0,hz0⟩:=va A₁ qf x.1 k hz.1 hw.1 hk1
 have hk2:(A₂.q3 x.2).symm (z 1)=(A₂.q3 x.2).symm (w 1):=by
  have:=Xa Prod.snd hk
  simpa[ze,hk0] using this
 have hz1t:z 1∈(A₂.q3 x.2).target:=by rw[A₂.qd];exact hz.2
 have hw1t:w 1∈(A₂.q3 x.2).target:=by rw[A₂.qd];exact hw.2
 have hz1:z 1=w 1:=(A₂.q3 x.2).symm.injOn hz1t hw1t hk2;ext i
 fin_cases i
 · exact hz0
 · exact hz1
private lemma zN {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁] (A₁:qi C₁) (qf:x2 A₁) (A₂:qi C₂) (x:C₁ × C₂) (W:Set qj) (J:W⊆jS (xe A₁ qf x.1) (A₂.qQ x.2)) (hWo:QN W) :
  QN (kn A₁ A₂ x '' W):=by
 set U₁:Set C₁:=(A₁.q3 x.1).source ∩(A₁.q3 x.1) ⁻¹' vM 0 (xe A₁ qf x.1);set U₂:Set C₂:=(A₂.q3 x.2).source;have hU₁o:QN U₁:=(A₁.q3 x.1).continuousOn_toFun.isOpen_inter_preimage (A₁.q3 x.1).open_source Qg;have D:QN U₂:=(A₂.q3 x.2).open_source
 let Φ:C₁ × C₂→qj:=fun y i =>
  if i=0 then A₁.q3 x.1 y.1 else A₂.q3 x.2 y.2
 have o:Qt Φ (U₁ ×ˢ U₂):=by
  rw[Xw];intro i
  fin_cases i
  ·
   change Qt (fun y:C₁ × C₂=>Φ y 0) (U₁ ×ˢ U₂)
   simp only[Φ,↓reduceIte];exact(A₁.q3 x.1).continuousOn.comp continuousOn_fst (fun _ hy=>hy.1.1)
  ·
   change Qt (fun y:C₁ × C₂=>Φ y 1) (U₁ ×ˢ U₂)
   have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
   simp only[Φ,h10,↓reduceIte];exact(A₂.q3 x.2).continuousOn.comp continuousOn_snd (fun _ hy=>hy.2)
 have Y:QN ((U₁ ×ˢ U₂)∩Φ ⁻¹' W) :=
  o.isOpen_inter_preimage (hU₁o.prod D) hWo
 have himg:kn A₁ A₂ x '' W=j3 A₁ A₂ '' ((U₁ ×ˢ U₂)∩Φ ⁻¹' W):=by
  ext a;simp only[Set.mem_image]
  constructor
  ·
   rintro ⟨z,hzW,rfl⟩
   have hzp:=J hzW
   have hz0t:z 0∈(A₁.q3 x.1).target:=by
    rw[A₁.qd];exact Qd (xu A₁ qf x.1) hzp.1
   have hz1t:z 1∈(A₂.q3 x.2).target:=by rw[A₂.qd];exact hzp.2
   refine⟨((A₁.q3 x.1).symm (z 0),(A₂.q3 x.2).symm (z 1)),⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,rfl⟩
   · exact(A₁.q3 x.1).map_target hz0t
   · simp[(A₁.q3 x.1).right_inv hz0t,hzp.1]
   · exact(A₂.q3 x.2).map_target hz1t
   ·
    have O:Φ ((A₁.q3 x.1).symm (z 0),(A₂.q3 x.2).symm (z 1))=z:=by
     ext i;fin_cases i
     · simp[Φ,(A₁.q3 x.1).right_inv hz0t]
     · simp[Φ,(A₂.q3 x.2).right_inv hz1t]
    simpa[O] using hzW
  ·
   rintro ⟨⟨y₁,y₂⟩,⟨⟨⟨hy₁s,hy₁b⟩,hy₂s⟩,hΦW⟩,rfl⟩
   refine⟨Φ (y₁,y₂),hΦW,?_⟩
   simp only[kn,Φ]
   congr 1
   ext<;>simp[(A₁.q3 x.1).left_inv hy₁s,(A₂.q3 x.2).left_inv hy₂s]
 rw[himg];exact jt A₁ A₂ _ Y
private def qb {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁] (A₁:qi C₁) (qf:x2 A₁) (A₂:qi C₂)
  (x:C₁ × C₂):QE (qy A₁ A₂) qj:=by
 classical
 let T:Set qj:=jS (xe A₁ qf x.1) (A₂.qQ x.2);let g:qj→qy A₁ A₂:=kn A₁ A₂ x;let S:Set (qy A₁ A₂):=g '' T
 let f:qy A₁ A₂→qj:=fun a =>
  if ha:a∈S then (Set.mem_image _ _ _ |>.mp ha).choose else 0
 have o:∀{a}(ha:a∈S),f a∈T∧g (f a)=a:=fun ha=>by
  simpa[f,ha] using(Set.mem_image _ _ _ |>.mp ha).choose_spec
 have D:Set.LeftInvOn f g T:=fun z hz =>kP A₁ qf A₂ x (o ⟨z,hz,rfl⟩).1 hz (o ⟨z,hz,rfl⟩).2
 refine
  {
   toFun:=f
   invFun:=g
   source:=S
   target:=T
   map_source':=fun a ha=>(o ha).1
   map_target':=fun z hz=>⟨z,hz,rfl⟩
   left_inv':=fun a ha=>(o ha).2
   right_inv':=D
   open_source:=zN A₁ qf A₂ x T Set.Subset.rfl (zv _ _)
   open_target:=zv _ _
   continuousOn_toFun:=?_
   continuousOn_invFun:=?_}
 ·
  rw[continuousOn_open_iff (zN A₁ qf A₂ x T Set.Subset.rfl
   (zv _ _))]
  intro W hWo
  have heq:S∩f ⁻¹' W=g '' (T∩W):=by
   ext a
   constructor
   ·
    rintro ⟨haS,hfaW⟩
    exact⟨f a,⟨(o haS).1,hfaW⟩,(o haS).2⟩
   ·
    rintro ⟨z,⟨hzT,hzW⟩,rfl⟩
    exact⟨⟨z,hzT,rfl⟩,by simpa[D hzT] using hzW⟩
  rw[heq];exact zN A₁ qf A₂ x (T∩W) Set.inter_subset_left ((zv _ _).inter hWo)
 ·
  intro z hz
  have hz0t:z 0∈(A₁.q3 x.1).target:=by
   rw[A₁.qd];exact Qd (xu A₁ qf x.1) hz.1
  have hz1t:z 1∈(A₂.q3 x.2).target:=by rw[A₂.qd];exact hz.2
  have hc0:Qu (fun u:qj=>(A₁.q3 x.1).symm (u 0)) z :=
   Qu.comp (g:=(A₁.q3 x.1).symm)
    ((A₁.q3 x.1).continuousOn_invFun.continuousAt ((A₁.q3 x.1).open_target.mem_nhds hz0t))
    (Xv (0:Fin 2)).continuousAt
  have hc1:Qu (fun u:qj=>(A₂.q3 x.2).symm (u 1)) z :=
   Qu.comp (g:=(A₂.q3 x.2).symm)
    ((A₂.q3 x.2).continuousOn_invFun.continuousAt ((A₂.q3 x.2).open_target.mem_nhds hz1t))
    (Xv (1:Fin 2)).continuousAt
  exact(continuous_quot_mk.continuousAt.comp (hc0.prodMk hc1)).continuousWithinAt
private lemma xQ {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁] (A₁:qi C₁) (qf:x2 A₁) (A₂:qi C₂) (x:C₁ × C₂) (z:qj) :(qb A₁ qf A₂ x).symm z =j3 A₁ A₂ ((A₁.q3 x.1).symm (z 0),(A₂.q3 x.2).symm (z 1)):=rfl
private lemma zL {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁] (A₁:qi C₁) (qf:x2 A₁) (A₂:qi C₂) (x:C₁ × C₂) :
  (qb A₁ qf A₂ x).symm 0=j3 A₁ A₂ x:=by
 simp only[xQ,vV]
 have h1:(A₁.q3 x.1).symm 0=x.1:=by
  rw[←A₁.qv x.1,(A₁.q3 x.1).left_inv (A₁.qp x.1)]
 have h2:(A₂.q3 x.2).symm 0=x.2:=by
  rw[←A₂.qv x.2,(A₂.q3 x.2).left_inv (A₂.qp x.2)]
 rw[h1,h2]
private lemma zp {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁] (A₁:qi C₁) (qf:x2 A₁) (A₂:qi C₂) (x:C₁ × C₂) :
  (0:qj)∈(qb A₁ qf A₂ x).target :=
 ⟨Qe (qX A₁ qf x.1),Qe (A₂.qn x.2)⟩
private lemma xa {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁] (A₁:qi C₁) (qf:x2 A₁) (A₂:qi C₂) (x:C₁ × C₂) :
  j3 A₁ A₂ x∈(qb A₁ qf A₂ x).source:=by
 rw[←zL A₁ qf A₂ x];exact(qb A₁ qf A₂ x).map_target (zp A₁ qf A₂ x)
private lemma zH {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁] (A₁:qi C₁) (qf:x2 A₁) (A₂:qi C₂) (x:C₁ × C₂) :
  qb A₁ qf A₂ x (j3 A₁ A₂ x)=0:=by
 rw[←zL A₁ qf A₂ x,(qb A₁ qf A₂ x).right_inv (zp A₁ qf A₂ x)]
private lemma zf {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁] (A₁:qi C₁) (qf:x2 A₁) (A₂:qi C₂) (x y:C₁ × C₂) {z:qj} (hz:z∈(qb A₁ qf A₂ x).target) (a1:(qb A₁ qf A₂ x).symm z∈(qb A₁ qf A₂ y).source) :∃ k:Fin 4,(∀ᶠ u in vP z,u∈(qb A₁ qf A₂ x).target ∧(A₁.qE^[k.val]) ((A₁.q3 x.1).symm (u 0))∈(A₁.q3 y.1).source ∧(A₂.qE^[k.val]) ((A₂.q3 x.2).symm (u 1))∈(A₂.q3 y.2).source ∧qb A₁ qf A₂ y ((qb A₁ qf A₂ x).symm u) =fun i:Fin 2 =>
      if i=0 then A₁.q3 y.1 ((A₁.qE^[k.val]) ((A₁.q3 x.1).symm (u 0)))
      else A₂.q3 y.2 ((A₂.qE^[k.val]) ((A₂.q3 x.2).symm (u 1)))):=by
 set w:qj:=qb A₁ qf A₂ y ((qb A₁ qf A₂ x).symm z);have hwt:w∈(qb A₁ qf A₂ y).target:=(qb A₁ qf A₂ y).map_source a1
 have a0:(qb A₁ qf A₂ x).symm z=(qb A₁ qf A₂ y).symm w :=
  ((qb A₁ qf A₂ y).left_inv a1).symm
 rcases Quotient.exact a0 with⟨k,hk⟩
 refine⟨k,?_⟩
 have hk1:(A₁.qE^[k.val]) ((A₁.q3 x.1).symm (z 0))=(A₁.q3 y.1).symm (w 0) :=
  Xa Prod.fst hk
 have hk2:(A₂.qE^[k.val]) ((A₂.q3 x.2).symm (z 1))=(A₂.q3 y.2).symm (w 1) :=
  Xa Prod.snd hk
 have hw0t:w 0∈(A₁.q3 y.1).target:=by
  rw[A₁.qd];exact Qd (xu A₁ qf y.1) hwt.1
 have hw1t:w 1∈(A₂.q3 y.2).target:=by rw[A₂.qd];exact hwt.2
 have hz0t:z 0∈(A₁.q3 x.1).target:=by
  rw[A₁.qd];exact Qd (xu A₁ qf x.1) hz.1
 have hz1t:z 1∈(A₂.q3 x.2).target:=by rw[A₂.qd];exact hz.2
 let U₁:Set C₁:=(A₁.q3 y.1).source ∩(A₁.q3 y.1) ⁻¹' vM 0 (xe A₁ qf y.1);have hU₁o:QN U₁:=(A₁.q3 y.1).continuousOn_toFun.isOpen_inter_preimage (A₁.q3 y.1).open_source Qg
 have o:(A₁.qE^[k.val]) ((A₁.q3 x.1).symm (z 0))∈U₁:=by
  rw[hk1]
  exact⟨(A₁.q3 y.1).map_target hw0t,
   by simp[(A₁.q3 y.1).right_inv hw0t,hwt.1]⟩
 let U₂:Set C₂:=(A₂.q3 y.2).source
 have D:(A₂.qE^[k.val]) ((A₂.q3 x.2).symm (z 1))∈U₂:=by
  rw[hk2];exact(A₂.q3 y.2).map_target hw1t
 have J:QN ((A₁.q3 x.1).target ∩
   (A₁.q3 x.1).symm ⁻¹' ((A₁.qE^[k.val]) ⁻¹' U₁)) :=
  (A₁.q3 x.1).continuousOn_invFun.isOpen_inter_preimage (A₁.q3 x.1).open_target ((A₁.jb.iterate k.val).isOpen_preimage _ hU₁o)
 have O:=q9 A₂ k.val x.2 y.2
 have hev0:∀ᶠ u:qj in vP z,
   u 0∈(A₁.q3 x.1).target∩(A₁.q3 x.1).symm ⁻¹' ((A₁.qE^[k.val]) ⁻¹' U₁) :=
  (Xv 0).continuousAt.preimage_mem_nhds (J.mem_nhds ⟨hz0t,o⟩)
 have hev1:∀ᶠ u:qj in vP z,u 1∈(A₂.q3 x.2).target ∩
    (A₂.q3 x.2).symm ⁻¹' ((A₂.qE^[k.val]) ⁻¹' (A₂.q3 y.2).source) :=
  (Xv 1).continuousAt.preimage_mem_nhds (O.mem_nhds ⟨hz1t,D⟩)
 have Y:∀ᶠ u:qj in vP z,u∈(qb A₁ qf A₂ x).target :=
  (qb A₁ qf A₂ x).open_target.mem_nhds hz
 filter_upwards[Y,hev0,hev1] with u hut hu0 hu1
 refine⟨hut,hu0.2.1,hu1.2,?_⟩
 set ψ:qj:=fun i =>
  if i=0 then A₁.q3 y.1 ((A₁.qE^[k.val]) ((A₁.q3 x.1).symm (u 0)))
  else A₂.q3 y.2 ((A₂.qE^[k.val]) ((A₂.q3 x.2).symm (u 1)))
 have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 have a2:ψ∈(qb A₁ qf A₂ y).target:=by
  refine⟨by simpa[ψ] using hu0.2.2,?_⟩
  simp only[ψ,h10,↓reduceIte];rw[←A₂.qd];exact(A₂.q3 y.2).map_source hu1.2
 have hsymm:(qb A₁ qf A₂ y).symm ψ=(qb A₁ qf A₂ x).symm u:=by
  simp only[xQ,ψ,↓reduceIte,h10];rw[(A₁.q3 y.1).left_inv hu0.2.1,(A₂.q3 y.2).left_inv hu1.2]
  symm;exact XH (s:=zY A₁ A₂) ⟨k,rfl⟩
 rw[←hsymm,(qb A₁ qf A₂ y).right_inv a2]
private instance v6 {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁] (A₁:qi C₁) (A₂:qi C₂) [qf:Fact (x2 A₁)] :
  ChartedSpace qj (qy A₁ A₂) where
 atlas:=XK (qb A₁ qf.out A₂)
 chartAt a:=qb A₁ qf.out A₂ a.out
 mem_chart_source a:=by
  have hm:=xa A₁ qf.out A₂ (XG a);have heq:j3 A₁ A₂ (XG a)=a:=Quotient.out_eq a;rwa[heq] at hm
 chart_mem_atlas a:=⟨a.out,rfl⟩
private lemma k3 {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁] (A₁:qi C₁) (A₂:qi C₂) [qf:Fact (x2 A₁)] :
  IsManifold q8 ∞ (qy A₁ A₂):=by
 refine{toHasGroupoid:={compatible:=?_}}
 intro e e' he he';rcases he with⟨x,rfl⟩;rcases he' with⟨y,rfl⟩;rw[contDiffGroupoid,mem_groupoid_of_pregroupoid];have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 have o:∀ a b:C₁ × C₂,Qw ℂ ∞ ((qb A₁ qf.out A₂ b)∘(qb A₁ qf.out A₂ a).symm)
    ((qb A₁ qf.out A₂ a).symm.trans (qb A₁ qf.out A₂ b)).source:=by
  intro a b z hz;rcases zf A₁ qf.out A₂ a b hz.1 hz.2 with⟨k,hev⟩;rcases(Eventually.self_of_nhds hev) with⟨hzt,h1s,h2s,_⟩
  have hz0t:z 0∈(A₁.q3 a.1).target:=by
   rw[A₁.qd];exact Qd (xu A₁ qf.out a.1) hzt.1
  have hz1t:z 1∈(A₂.q3 a.2).target:=by rw[A₂.qd];exact hzt.2
  have hc0:Qx ℂ ∞
    (fun u:qj=>A₁.q3 b.1 ((A₁.qE^[k.val]) ((A₁.q3 a.1).symm (u 0)))) z :=
   Qx.comp (g:=A₁.q3 b.1∘(A₁.qE^[k.val])∘(A₁.q3 a.1).symm) z
    ((qh A₁ k.val a.1 b.1 (z 0) ⟨hz0t,h1s⟩).contDiffAt ((q9 A₁ k.val a.1 b.1).mem_nhds ⟨hz0t,h1s⟩))
    ((Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) (0:Fin 2)).contDiff.contDiffAt)
  have hc1:Qx ℂ ∞
    (fun u:qj=>A₂.q3 b.2 ((A₂.qE^[k.val]) ((A₂.q3 a.2).symm (u 1)))) z :=
   Qx.comp (g:=A₂.q3 b.2∘(A₂.qE^[k.val])∘(A₂.q3 a.2).symm) z
    ((qh A₂ k.val a.2 b.2 (z 1) ⟨hz1t,h2s⟩).contDiffAt ((q9 A₂ k.val a.2 b.2).mem_nhds ⟨hz1t,h2s⟩))
    ((Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) (1:Fin 2)).contDiff.contDiffAt)
  have hpi:Qx ℂ ∞ (fun u:qj=>fun i:Fin 2 =>
    if i=0 then A₁.q3 b.1 ((A₁.qE^[k.val]) ((A₁.q3 a.1).symm (u 0)))
    else A₂.q3 b.2 ((A₂.qE^[k.val]) ((A₂.q3 a.2).symm (u 1)))) z:=by
   rw[contDiffAt_pi];intro i;fin_cases i
   ·
    change Qx ℂ ∞ (fun u:qj=>if (0:Fin 2)=0 then _ else _) z
    simpa only[↓reduceIte] using hc0
   ·
    change Qx ℂ ∞ (fun u:qj=>if (1:Fin 2)=0 then _ else _) z
    simpa only[h10,↓reduceIte] using hc1
  have heq:((qb A₁ qf.out A₂ b)∘(qb A₁ qf.out A₂ a).symm)=ᶠ[vP z] (fun u:qj=>fun i:Fin 2 =>
     if i=0 then A₁.q3 b.1 ((A₁.qE^[k.val]) ((A₁.q3 a.1).symm (u 0)))
     else A₂.q3 b.2 ((A₂.qE^[k.val]) ((A₂.q3 a.2).symm (u 1)))):=by
   filter_upwards[hev] with u hu;exact hu.2.2.2
  exact(hpi.congr_of_eventuallyEq heq).contDiffWithinAt
 exact⟨by
  simpa[contDiffPregroupoid] using o x y,
  by simpa[contDiffPregroupoid] using o y x⟩
section QuotForms
variable {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁]
variable (A₁:qi C₁) (A₂:qi C₂) [qf:Fact (x2 A₁)]
private instance kU:IsManifold q8 ∞ (qy A₁ A₂) :=
 k3 A₁ A₂
private lemma xn (a b:C₁ × C₂) {z:qj} (hz:z∈(qb A₁ qf.out A₂ a).target) (hzb:(qb A₁ qf.out A₂ a).symm z∈(qb A₁ qf.out A₂ b).source) :∃ k:Fin 4,(A₁.qE^[k.val]) ((A₁.q3 a.1).symm (z 0))∈(A₁.q3 b.1).source ∧(A₂.qE^[k.val]) ((A₂.q3 a.2).symm (z 1))∈(A₂.q3 b.2).source ∧qb A₁ qf.out A₂ b ((qb A₁ qf.out A₂ a).symm z) =(fun i:Fin 2 =>
     if i=0 then A₁.q3 b.1 ((A₁.qE^[k.val]) ((A₁.q3 a.1).symm (z 0)))
     else A₂.q3 b.2 ((A₂.qE^[k.val]) ((A₂.q3 a.2).symm (z 1)))) ∧
   ∀ v:qj,(vO q8 q8 (qb A₁ qf.out A₂ b) ((qb A₁ qf.out A₂ a).symm z))
     ((vO q8 q8 (qb A₁ qf.out A₂ a).symm z) v) =
    fun i:Fin 2 =>
     if i=0 then
      vN ((A₁.q3 b.1)∘(A₁.qE^[k.val])∘(A₁.q3 a.1).symm) (z 0)*v 0
     else
      vN ((A₂.q3 b.2)∘(A₂.qE^[k.val])∘(A₂.q3 a.2).symm) (z 1)*v 1:=by
 have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 rcases zf A₁ qf.out A₂ a b hz hzb with⟨k,hev⟩;rcases Eventually.self_of_nhds hev with⟨_,h1s,h2s,hpt⟩
 refine⟨k,h1s,h2s,hpt,fun v=>?_⟩
 have hmd1:QA q8 q8 (qb A₁ qf.out A₂ a).symm z :=
  mdifferentiableAt_atlas_symm (I:=q8) (⟨a,rfl⟩:qb A₁ qf.out A₂ a∈atlas qj _) hz
 have hmd2:QA q8 q8 (qb A₁ qf.out A₂ b)
   ((qb A₁ qf.out A₂ a).symm z) :=
  mdifferentiableAt_atlas (I:=q8) (⟨b,rfl⟩:qb A₁ qf.out A₂ b∈atlas qj _) hzb
 have hcomp :(vO q8 q8 (qb A₁ qf.out A₂ b) ((qb A₁ qf.out A₂ a).symm z))
    ((vO q8 q8 (qb A₁ qf.out A₂ a).symm z) v) =
   fderiv ℂ ((qb A₁ qf.out A₂ b)∘(qb A₁ qf.out A₂ a).symm) z v:=by
  have hc:=Xa (fun L=>L v) (mfderiv_comp z hmd2 hmd1);rw[mfderiv_eq_fderiv] at hc;exact hc.symm
 rw[hcomp]
 have hz0t:z 0∈(A₁.q3 a.1).target:=by
  rw[A₁.qd];exact Qd (xu A₁ qf.out a.1) hz.1
 have hz1t:z 1∈(A₂.q3 a.2).target:=by rw[A₂.qd];exact hz.2
 let o:ℂ→ℂ:=(A₁.q3 b.1)∘(A₁.qE^[k.val])∘(A₁.q3 a.1).symm;let g₁:ℂ→ℂ:=(A₂.q3 b.2)∘(A₂.qE^[k.val])∘(A₂.q3 a.2).symm
 have hd0:Qy (fun u:qj=>o (u 0))
   ((vN o (z 0))•Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) 0) z:=by
  have hg0:Qq ℂ o (z 0) :=
   ((qh A₁ k.val a.1 b.1 (z 0) ⟨hz0t,h1s⟩).contDiffAt ((q9 A₁ k.val a.1 b.1).mem_nhds ⟨hz0t,h1s⟩)).differentiableAt
    (by simp)
  exact hg0.hasDerivAt.comp_hasFDerivAt z
   ((Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) (0:Fin 2)).hasFDerivAt)
 have hd1:Qy (fun u:qj=>g₁ (u 1))
   ((vN g₁ (z 1))•Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) 1) z:=by
  have J:Qq ℂ g₁ (z 1) :=
   ((qh A₂ k.val a.2 b.2 (z 1) ⟨hz1t,h2s⟩).contDiffAt ((q9 A₂ k.val a.2 b.2).mem_nhds ⟨hz1t,h2s⟩)).differentiableAt
    (by simp)
  exact J.hasDerivAt.comp_hasFDerivAt z
   ((Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) (1:Fin 2)).hasFDerivAt)
 have D:Qy (fun u:qj=>fun i:Fin 2=>if i=0 then o (u 0) else g₁ (u 1)) (Z4.pi fun i:Fin 2 =>
    if i=0 then
     (vN o (z 0))•Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) 0
    else
     (vN g₁ (z 1))•Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) 1) z:=by
  rw[hasFDerivAt_pi];intro i;fin_cases i
  ·
   change Qy (fun u:qj=>if (0:Fin 2)=0 then o (u 0) else g₁ (u 1))
    (if (0:Fin 2)=0 then _ else _) z
   simp only[↓reduceIte];exact hd0
  ·
   change Qy (fun u:qj=>if (1:Fin 2)=0 then o (u 0) else g₁ (u 1))
    (if (1:Fin 2)=0 then _ else _) z
   simp only[h10,↓reduceIte];exact hd1
 have heq:((qb A₁ qf.out A₂ b)∘(qb A₁ qf.out A₂ a).symm)=ᶠ[vP z]
   (fun u:qj=>fun i:Fin 2=>if i=0 then o (u 0) else g₁ (u 1)):=by
  filter_upwards[hev] with u hu;exact hu.2.2.2
 rw[(D.congr_of_eventuallyEq heq).fderiv]
 refine funext fun i=>?_;fin_cases i
 · simp[o,XP]
 · simp[g₁,h10,XP]
private lemma qY (a:C₁ × C₂) {q:qy A₁ A₂} (hq:q∈(qb A₁ qf.out A₂ a).source) (v:QG q8 q) :(vO q8 q8 (qb A₁ qf.out A₂ a).symm (qb A₁ qf.out A₂ a q))
   ((vO q8 q8 (qb A₁ qf.out A₂ a) q) v)=v:=by
 have o:qb A₁ qf.out A₂ a q∈(qb A₁ qf.out A₂ a).target :=
  (qb A₁ qf.out A₂ a).map_source hq
 have hmd1:QA q8 q8 (qb A₁ qf.out A₂ a) q :=
  mdifferentiableAt_atlas (I:=q8) (⟨a,rfl⟩:qb A₁ qf.out A₂ a∈atlas qj _) hq
 have hmd2:QA q8 q8 (qb A₁ qf.out A₂ a).symm
   (qb A₁ qf.out A₂ a q) :=
  mdifferentiableAt_atlas_symm (I:=q8) (⟨a,rfl⟩:qb A₁ qf.out A₂ a∈atlas qj _) o
 have hc:=Xa (fun L=>L v) (mfderiv_comp q hmd2 hmd1);simp only[Z4.comp_apply] at hc;rw[←hc]
 have heq:((qb A₁ qf.out A₂ a).symm∘(qb A₁ qf.out A₂ a))=ᶠ[vP q]
   id:=by
  filter_upwards[(qb A₁ qf.out A₂ a).open_source.mem_nhds hq] with u hu;exact(qb A₁ qf.out A₂ a).left_inv hu
 rw[EventuallyEq.mfderiv_eq heq,mfderiv_id]
 rfl
private def qJ (m j:ℕ) :
  QI ℂ (fun _:Fin m=>qj) ℂ where
 toFun v :=
  ∑ S∈Zs.filter (fun S:Finset (Fin m)=>S.card=j),(∏ i:Fin m,if i∈S then v i 0 else v i 1)
 map_update_add':=by
  intro inst v idx x y;simp only[←sum_add_distrib]
  refine Xk rfl fun S _=>?_
  have hsplit (z:qj) :(∏ i:Fin m,@ite ℂ (i∈S) (@Finset.decidableMem _ (instDecidableEqFin m) i S)
     (@update _ _ inst v idx z i 0) (@update _ _ inst v idx z i 1)) =
    (∏ i∈@Finset.erase _ inst Zs idx,if i∈S then v i 0 else v i 1) *
     (if idx∈S then z 0 else z 1):=by
   rw[←@Finset.prod_erase_mul _ _ _ inst Zs _ idx (Xl idx)]
   congr 1
   ·
    refine Xj rfl fun i hi=>?_
    rw[QP (@Finset.ne_of_mem_erase _ inst _ _ _ hi)]
    by_cases h:i∈S<;>simp[h]
   · rw[QQ];by_cases h:idx∈S<;>simp[h]
  refine(hsplit (x+y)).trans (Eq.symm ((congr_arg₂ (· + ·) (hsplit x) (hsplit y)).trans ?_))
  by_cases hS:idx∈S<;>simp[hS,mul_add]
 map_update_smul':=by
  intro inst v idx c x;simp only[Xc,mul_sum]
  refine Xk rfl fun S _=>?_
  have hsplit (z:qj) :(∏ i:Fin m,@ite ℂ (i∈S) (@Finset.decidableMem _ (instDecidableEqFin m) i S)
     (@update _ _ inst v idx z i 0) (@update _ _ inst v idx z i 1)) =
    (∏ i∈@Finset.erase _ inst Zs idx,if i∈S then v i 0 else v i 1) *
     (if idx∈S then z 0 else z 1):=by
   rw[←@Finset.prod_erase_mul _ _ _ inst Zs _ idx (Xl idx)]
   congr 1
   ·
    refine Xj rfl fun i hi=>?_
    rw[QP (@Finset.ne_of_mem_erase _ inst _ _ _ hi)]
    by_cases h:i∈S<;>simp[h]
   · rw[QQ];by_cases h:idx∈S<;>simp[h]
  refine(hsplit (c•x)).trans (Eq.symm ((Xa (c * ·) (hsplit x)).trans ?_))
  by_cases hS:idx∈S<;>simp[hS]<;>ring
private lemma kq (m j:ℕ) (σ:ZI (Fin m)) (v:Fin m→qj) :
  qJ m j (v∘σ)=qJ m j v:=by
 simp only[qJ,QI.coe_mk,QR]
 refine Finset.sum_bij (fun S _=>S.map σ.toEmbedding) ?_ ?_ ?_ ?_
 ·
  intro S hS
  simp only[Xm,Xl,true_and,Finset.card_map] at hS ⊢;exact hS
 ·
  intro S₁ _ S₂ _ h
  ext i;have:=Finset.ext_iff.mp h (σ i);simpa using this
 ·
  intro T o
  refine⟨T.map σ.symm.toEmbedding,?_,?_⟩
  ·
   simp only[Xm,Xl,true_and,Finset.card_map] at o ⊢
   exact o
  · ext i;simp
 ·
  intro S _
  have h1:(∏ i:Fin m,if i∈S.map σ.toEmbedding then v i 0 else v i 1) =
    ∏ i:Fin m,if σ i∈S.map σ.toEmbedding then v (σ i) 0 else v (σ i) 1 :=
   (Equiv.prod_comp σ (fun i=>if i∈S.map σ.toEmbedding then v i 0 else v i 1)).symm
  rw[h1];exact Xj rfl fun i _=>by simp
private lemma kc {m j:ℕ}(_hj:j≤m) (d₀ d₁:ℂ) (v:Fin m→qj) :qJ m j (fun i k=>if k=0 then d₀*v i 0 else d₁*v i 1) =
   d₀^j*d₁^(m-j)*qJ m j v:=by
 have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 simp only[qJ,QI.coe_mk,mul_sum,↓reduceIte,h10]
 refine Xk rfl fun S hS=>?_
 have hcard:S.card=j:=(Xm.mp hS).2
 have o:(Zs \ S).card=m-j:=by
  rw[Finset.card_sdiff_of_subset (Q1 S),card_univ,Zx,hcard]
 have hfac:∀ i:Fin m,(if i∈S then d₀*v i 0 else d₁*v i 1) =
    (if i∈S then d₀ else d₁)*(if i∈S then v i 0 else v i 1):=fun i=>by
  by_cases hi:i∈S<;>simp[hi]
 simp_rw [hfac,Zu]
 congr 1
 rw[←Finset.prod_sdiff (Q1 S)]
 have hp1:∏ i∈S,(if i∈S then d₀ else d₁)=d₀^j:=by
  rw[Xj rfl (fun i hi=>Z9 hi),Zt,hcard]
 have D:∏ i∈Zs \ S,(if i∈S then d₀ else d₁)=d₁^(m-j):=by
  rw[Xj rfl (fun i hi=>Za (Finset.mem_sdiff.mp hi).2),Zt,o]
 rw[hp1,D,XP]
private lemma j9 (m:ℕ) (α:QI ℂ (fun _:Fin m=>qj) ℂ) (hα:∀(σ:ZI (Fin m)) (v:Fin m→qj),α (v∘σ)=α v) :
  ∃ c:Fin (m+1)→ℂ,α=∑ j:Fin (m+1),c j•qJ m j.val:=by
 let e:Fin 2→qj:=fun k i=>if i=k then 1 else 0
 let o:Fin (m+1)→Fin m→qj:=fun j i=>if i.val<j.val then e 0 else e 1
 refine⟨fun j=>α (o j),?_⟩
 ext v
 have hv:v=fun i=>∑ k:Fin 2,v i k•e k:=by
  ext i l;simp only[Xn,vU,Xc,Fin.sum_univ_two,e]
  fin_cases l<;>simp
 have hexp:α v=∑ f:Fin m→Fin 2,(∏ i:Fin m,v i (f i))*α (fun i=>e (f i)):=by
  conv_lhs=>rw[hv]
  rw[α.map_sum_finset]
  refine Xk rfl fun f _=>?_
  rw[α.map_smul_univ];simp[Xc]
 have a4:∀ f:Fin m→Fin 2,
   let j:ℕ:=(Zs.filter fun i:Fin m=>f i=0).card
   ∃ hj:j<m+1,α (fun i=>e (f i))=α (o ⟨j,hj⟩):=by
  intro f j
  have hjle:j≤m:=by
   simpa using Finset.card_le_univ (Zs.filter fun i:Fin m=>f i=0)
  have hj:j<m+1:=Nat.lt_succ_of_le hjle
  refine⟨hj,?_⟩
  let S:Finset (Fin m):=Zs.filter fun i:Fin m=>f i=0;let T:Finset (Fin m):=Zs.filter fun i:Fin m=>i.val<j;have J:S.card=j:=rfl
  have O:T.card=j:=by
   have:T=Zs.filter (fun i:Fin m=>i.val<j):=rfl
   have a8:T.card=(Finset.range j).card:=by
    refine Finset.card_bij (fun i _=>i.val) (fun i hi=>?_) (fun _ _ _ _ h=>Fin.ext h) (fun a ha=>?_)
    · exact Finset.mem_range.mpr (Xm.mp hi).2
    ·
     have hal:a<j:=Finset.mem_range.mp ha
     exact⟨⟨a,Z2 hal hjle⟩,Xm.mpr ⟨Xl _,hal⟩,rfl⟩
   rw[a8,Finset.card_range]
  have a0:(Sᶜ:Finset (Fin m)).card=(Tᶜ:Finset (Fin m)).card:=by
   rw[Finset.card_compl,Finset.card_compl,J,O]
  let Y:S ≃ T:=Fintype.equivOfCardEq (by rw[Fintype.card_coe,Fintype.card_coe,J,O])
  let D:(↥(Sᶜ:Finset (Fin m))) ≃ (↥(Tᶜ:Finset (Fin m))) :=
   Fintype.equivOfCardEq (by rw[Fintype.card_coe,Fintype.card_coe,a0])
  let σ:ZI (Fin m) :=
   {
    toFun:=fun i=>if hi:i∈T then (Y.symm ⟨i,hi⟩).1
     else (D.symm ⟨i,Finset.mem_compl.mpr hi⟩).1
    invFun:=fun i=>if hi:i∈S then (Y ⟨i,hi⟩).1
     else (D ⟨i,Finset.mem_compl.mpr hi⟩).1
    left_inv:=fun i=>by
     by_cases hi:i∈T
     ·
      have hs:(Y.symm ⟨i,hi⟩).1∈S:=(Y.symm ⟨i,hi⟩).2
      simp[hi,hs]
     ·
      have hsc:(D.symm ⟨i,Finset.mem_compl.mpr hi⟩).1∉S :=
       Finset.mem_compl.mp (D.symm ⟨i,Finset.mem_compl.mpr hi⟩).2
      simp[hi,hsc]
    right_inv:=fun i=>by
     by_cases hi:i∈S
     ·
      have ht:(Y ⟨i,hi⟩).1∈T:=(Y ⟨i,hi⟩).2
      simp[hi,ht]
     ·
      have htc:(D ⟨i,Finset.mem_compl.mpr hi⟩).1∉T :=
       Finset.mem_compl.mp (D ⟨i,Finset.mem_compl.mpr hi⟩).2
      simp[hi,htc]}
  have hcomp:((fun i=>e (f i))∘σ)=o ⟨j,hj⟩:=by
   ext i l;simp only[QR,o]
   by_cases hi:i.val<j
   ·
    have a2:i∈T:=Xm.mpr ⟨Xl _,hi⟩
    have a5:σ i∈S:=by simp[σ,a2]
    have hf0:f (σ i)=0:=(Xm.mp a5).2;simp[hi,hf0]
   ·
    have a2:i∉T:=fun h=>hi (Xm.mp h).2
    have a5:σ i∉S:=by
     simp only[σ,Equiv.coe_fn_mk,Zc a2];exact Finset.mem_compl.mp (D.symm ⟨i,Finset.mem_compl.mpr a2⟩).2
    have hf0:f (σ i)≠0:=fun h=>a5 (Xm.mpr ⟨Xl _,h⟩)
    have hf1:f (σ i)=1:=by
     rcases Fin.eq_zero_or_eq_succ (f (σ i)) with h0|⟨j0,hj0⟩
     · exact absurd h0 hf0
     · rw[Fin.eq_zero j0] at hj0;exact hj0
    simp[hi,hf1]
  rw[←hcomp,hα σ]
 rw[hexp];simp only[FunLike.coe_sum,Xn,smul_apply,Xc,qJ,QI.coe_mk,mul_sum]
 symm
 rw[Finset.sum_sigma']
 refine Finset.sum_bij (fun (p:Σ j:Fin (m+1),Finset (Fin m)) _=>fun i:Fin m=>if i∈p.2 then 0 else 1) (fun _ _=>Xl _) ?_ ?_ ?_
 ·
  rintro ⟨j₁,S₁⟩ h₁ ⟨j₂,S₂⟩ h₂ hfeq
  have a6:S₁=S₂:=by
   ext i;have hi:=Xb hfeq i
   by_cases h1:i∈S₁<;>by_cases h2:i∈S₂<;>simp[h1,h2] at hi ⊢
  subst a6;have hc1:S₁.card=j₁.val:=(Xm.mp (Finset.mem_sigma.mp h₁).2).2;have hc2:S₁.card=j₂.val:=(Xm.mp (Finset.mem_sigma.mp h₂).2).2;exact Sigma.ext (Fin.ext (hc1.symm.trans hc2)) (heq_of_eq rfl)
 ·
  intro f _
  let S:Finset (Fin m):=Zs.filter fun i=>f i=0;have a7:S.card≤m:=by simpa using Finset.card_le_univ S
  refine⟨⟨⟨S.card,Nat.lt_succ_of_le a7⟩,S⟩,Finset.mem_sigma.mpr ⟨Xl _,Xm.mpr ⟨Xl _,rfl⟩⟩,?_⟩
  ext i;simp only[S,Xm,Xl,true_and];rcases Fin.eq_zero_or_eq_succ (f i) with h0|⟨j0,hj0⟩
  · simp[h0]
  · rw[Fin.eq_zero j0] at hj0;simp[hj0]
 ·
  rintro ⟨j,S⟩ hS
  have hcard:S.card=j.val:=(Xm.mp (Finset.mem_sigma.mp hS).2).2;set f:Fin m→Fin 2:=fun i=>if i∈S then 0 else 1
  rcases a4 f with⟨hj,hfeq⟩
  have a1:(Zs.filter fun i:Fin m=>f i=0)=S:=by
   ext i;by_cases hi:i∈S<;>simp[f,hi]
  have a9:(⟨(Zs.filter fun i:Fin m=>f i=0).card,hj⟩:Fin (m+1))=j :=
   Fin.ext (by dsimp only;rw[a1,hcard])
  have a3:α (fun i=>e (f i))=α (o j):=hfeq.trans (Xa (fun t=>α (o t)) a9);rw[a3,XP]
  congr 1
  refine Xj rfl fun i _=>?_
  by_cases hi:i∈S<;>simp[f,hi]
private def j8 {m j:ℕ} (σ₁:qm A₁ j) (σ₂:qm A₂ (m-j)) :
  ∀ x:qy A₁ A₂,QI ℂ (fun _:Fin m=>QG q8 x) ℂ :=
 fun x =>
  let e:=qb A₁ qf.out A₂ (XG x);let w:=e x
  (σ₁.coeff (XG x).1 (w 0)*σ₂.coeff (XG x).2 (w 1)) •((qJ m j).compLinearMap fun _ =>(vO q8 q8 e x:QG q8 x →L[ℂ] qj).toLinearMap)
private lemma zT {m j χ₁ χ₂:ℕ}(hj:j≤m) (hχ:(χ₁+χ₂) % 4=0) (σ₁:qm A₁ j) (hσ₁:qs σ₁ χ₁) (σ₂:qm A₂ (m-j)) (hσ₂:qs σ₂ χ₂) (a:C₁ × C₂) {z:qj}(hz:z∈(qb A₁ qf.out A₂ a).target) (v:Fin m→qj) :j8 A₁ A₂ σ₁ σ₂ ((qb A₁ qf.out A₂ a).symm z)
   (fun i=>vO q8 q8 (qb A₁ qf.out A₂ a).symm z (v i)) =
  σ₁.coeff a.1 (z 0)*σ₂.coeff a.2 (z 1)*qJ m j v:=by
 set x:qy A₁ A₂:=(qb A₁ qf.out A₂ a).symm z
 have hxb:x∈(qb A₁ qf.out A₂ (XG x)).source:=by
  have hm:=xa A₁ qf.out A₂ (XG x);have heq:j3 A₁ A₂ (XG x)=x:=Quotient.out_eq x;rwa[heq] at hm
 rcases xn A₁ A₂ a (XG x) hz hxb with⟨k,h1s,h2s,hpt,hmf⟩
 change(σ₁.coeff (XG x).1 _*σ₂.coeff (XG x).2 _) *qJ m j (fun i=>(vO q8 q8 (qb A₁ qf.out A₂ (XG x)) x) ((vO q8 q8 (qb A₁ qf.out A₂ a).symm z) (v i)))=_
 have hfun:(fun i:Fin m =>(vO q8 q8 (qb A₁ qf.out A₂ (XG x)) x)
    ((vO q8 q8 (qb A₁ qf.out A₂ a).symm z) (v i))) =
   fun i l =>
    if l=0 then
     vN ((A₁.q3 (XG x).1)∘(A₁.qE^[k.val])∘(A₁.q3 a.1).symm) (z 0)*v i 0
    else
     vN ((A₂.q3 (XG x).2)∘(A₂.qE^[k.val])∘(A₂.q3 a.2).symm) (z 1)*v i 1:=by
  refine funext fun i=>funext fun l=>Xb (hmf (v i)) l
 rw[hfun,kc hj];have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 have hw0:qb A₁ qf.out A₂ (XG x) x 0 =
   A₁.q3 (XG x).1 ((A₁.qE^[k.val]) ((A₁.q3 a.1).symm (z 0))):=by
  simpa using Xb hpt 0
 have hw1:qb A₁ qf.out A₂ (XG x) x 1 =
   A₂.q3 (XG x).2 ((A₂.qE^[k.val]) ((A₂.q3 a.2).symm (z 1))):=by
  simpa[h10] using Xb hpt 1
 rw[hw0,hw1]
 have hz0b:z 0∈vM 0 (A₁.qQ a.1) :=
  Qd (xu A₁ qf.out a.1) hz.1
 have o:z 1∈vM 0 (A₂.qQ a.2):=hz.2;have e₁:=xW hσ₁ k.val a.1 (XG x).1 (z 0) hz0b h1s;have e₂:=xW hσ₂ k.val a.2 (XG x).2 (z 1) o h2s
 have D:I^(k.val*χ₁)*I^(k.val*χ₂)=1:=by
  rw[←pow_add,←mul_add,←qN,Nat.mul_mod,hχ,ZO,Nat.zero_mod,pow_zero]
 set d₀:=vN (A₁.q3 (XG x).1∘(A₁.qE^[k.val])∘(A₁.q3 a.1).symm) (z 0);set d₁:=vN (A₂.q3 (XG x).2∘(A₂.qE^[k.val])∘(A₂.q3 a.2).symm) (z 1)
 calc
  σ₁.coeff (XG x).1 (A₁.q3 (XG x).1 ((A₁.qE^[k.val]) ((A₁.q3 a.1).symm (z 0)))) *
    σ₂.coeff (XG x).2 (A₂.q3 (XG x).2 ((A₂.qE^[k.val]) ((A₂.q3 a.2).symm (z 1)))) *
    (d₀^j*d₁^(m-j)*qJ m j v)
   = (σ₁.coeff (XG x).1 (A₁.q3 (XG x).1 ((A₁.qE^[k.val]) ((A₁.q3 a.1).symm (z 0)))) *
     d₀^j) *
    (σ₂.coeff (XG x).2 (A₂.q3 (XG x).2 ((A₂.qE^[k.val]) ((A₂.q3 a.2).symm (z 1)))) *
     d₁^(m-j))*qJ m j v:=by ring
  _=(I^(k.val*χ₁)*I^(k.val*χ₂)) *
     (σ₁.coeff a.1 (z 0)*σ₂.coeff a.2 (z 1)*qJ m j v):=by
    rw[e₁,e₂];ring
  _=σ₁.coeff a.1 (z 0)*σ₂.coeff a.2 (z 1)*qJ m j v:=by
    rw[D,XW]
private lemma kj {m j χ₁ χ₂:ℕ}(hj:j≤m) (hχ:(χ₁+χ₂) % 4=0) (σ₁:qm A₁ j) (hσ₁:qs σ₁ χ₁) (σ₂:qm A₂ (m-j)) (hσ₂:qs σ₂ χ₂) (e:QE (qy A₁ A₂) qj) (he:e∈atlas qj (qy A₁ A₂)) (x:qy A₁ A₂) (hx:x∈e.source) (v:Fin m→qj) :Qq ℂ (fun z=>j8 A₁ A₂ σ₁ σ₂ (e.symm z)
    (fun i=>vO q8 q8 e.symm z (v i)))
   (e x):=by
 rcases he with⟨a,rfl⟩
 have hzt:qb A₁ qf.out A₂ a x∈(qb A₁ qf.out A₂ a).target :=
  (qb A₁ qf.out A₂ a).map_source hx
 have heq:(fun z=>j8 A₁ A₂ σ₁ σ₂ ((qb A₁ qf.out A₂ a).symm z) (fun i=>vO q8 q8 (qb A₁ qf.out A₂ a).symm z (v i)))=ᶠ[vP
    (qb A₁ qf.out A₂ a x)]
   (fun z:qj=>σ₁.coeff a.1 (z 0)*σ₂.coeff a.2 (z 1)*qJ m j v):=by
  filter_upwards[(qb A₁ qf.out A₂ a).open_target.mem_nhds hzt] with u hu;exact zT A₁ A₂ hj hχ σ₁ hσ₁ σ₂ hσ₂ a hu v
 have hz0b:qb A₁ qf.out A₂ a x 0∈vM 0 (A₁.qQ a.1) :=
  Qd (xu A₁ qf.out a.1) hzt.1
 have hd1:Qq ℂ (fun u:qj=>σ₁.coeff a.1 (u 0))
   (qb A₁ qf.out A₂ a x) :=
  Qq.comp (g:=σ₁.coeff a.1) _
   ((σ₁.zo a.1).differentiableAt (vL hz0b))
   (differentiableAt_pi.mp Xx 0)
 have hd2:Qq ℂ (fun u:qj=>σ₂.coeff a.2 (u 1))
   (qb A₁ qf.out A₂ a x) :=
  Qq.comp (g:=σ₂.coeff a.2) _
   ((σ₂.zo a.2).differentiableAt (vL hzt.2))
   (differentiableAt_pi.mp Xx 1)
 exact((hd1.mul hd2).mul_const (qJ m j v)).congr_of_eventuallyEq heq
private lemma zR (m:ℕ) (hgen:∀(j:ℕ),j≤m→∀(p:C₁) (q:C₂),∃(χ₁ χ₂:ℕ) (σ₁:qm A₁ j) (σ₂:qm A₂ (m-j)),(χ₁+χ₂) % 4=0∧qs σ₁ χ₁∧qs σ₂ χ₂ ∧
    σ₁.coeff p 0≠0∧σ₂.coeff q 0≠0)
  (x:qy A₁ A₂)
  (α:QI ℂ (fun _:Fin m=>QG q8 x) ℂ)
  (hα:∀(σ:ZI (Fin m)) (v:Fin m→QG q8 x),α (v∘σ)=α v) :
  ∃ s:∀ y:qy A₁ A₂,QI ℂ (fun _:Fin m=>QG q8 y) ℂ,(∀(y:qy A₁ A₂) (σ:ZI (Fin m))
    (v:Fin m→QG q8 y),s y (v∘σ)=s y v) ∧
   (∀ e∈atlas qj (qy A₁ A₂),∀ y∈e.source,∀ v:Fin m→qj,Qq ℂ (fun z=>s (e.symm z) (fun i=>vO q8 q8 e.symm z (v i))) (e y)) ∧
   s x=α:=by
 let a:C₁ × C₂:=XG x;have a5:j3 A₁ A₂ a=x:=Quotient.out_eq x;set e:=qb A₁ qf.out A₂ a;have hxs:x∈e.source:=a5▸xa A₁ qf.out A₂ a;have hex0:e x=0:=by rw[←a5];exact zH A₁ qf.out A₂ a
 have hsymm0:e.symm (e x)=x:=e.left_inv hxs
 let Lsymm:qj →ₗ[ℂ] QG q8 x :=
  {
   toFun:=fun u=>hsymm0▸(vO q8 q8 e.symm (e x) u)
   map_add':=fun u₁ u₂=>by
    have hm:=(vO q8 q8 e.symm (e x)).map_add u₁ u₂
    revert hm
    generalize e.symm (e x)=y at hsymm0 ⊢;subst hsymm0;exact id
   map_smul':=fun r u=>by
    have hm:=(vO q8 q8 e.symm (e x)).map_smul r u;dsimp only[RingHom.id_apply];revert hm
    generalize e.symm (e x)=y at hsymm0 ⊢;subst hsymm0;exact id}
 let Le:QG q8 x →ₗ[ℂ] qj :=
  (vO q8 q8 e x:QG q8 x →L[ℂ] qj).toLinearMap
 have J:∀ w:QG q8 x,Lsymm (Le w)=w:=by
  intro w;have hinv:=qY A₁ A₂ a hxs w;dsimp only[Lsymm,Le,LinearMap.coe_mk,AddHom.coe_mk,Z4.coe_coe]
  revert hinv
  generalize e.symm (e x)=y at hsymm0 ⊢;subst hsymm0;exact id
 let o:QI ℂ (fun _:Fin m=>qj) ℂ:=α.compLinearMap fun _=>Lsymm
 have a4:∀(σ:ZI (Fin m)) (v:Fin m→qj),o (v∘σ)=o v :=
  fun σ v=>hα σ (fun i=>Lsymm (v i))
 rcases j9 m o a4 with⟨c,hc⟩
 have a1:∀ j:Fin (m+1),∃ s:∀ y:qy A₁ A₂,QI ℂ (fun _:Fin m=>QG q8 y) ℂ,(∀(y:qy A₁ A₂) (σ:ZI (Fin m))
     (v:Fin m→QG q8 y),s y (v∘σ)=s y v) ∧
    (∀ e'∈atlas qj (qy A₁ A₂),∀ y∈e'.source,∀ v:Fin m→qj,Qq ℂ (fun z=>s (e'.symm z) (fun i=>vO q8 q8 e'.symm z (v i))) (e' y)) ∧
    ∀ v:Fin m→QG q8 x,
     s x v=qJ m j.val (fun i=>Le (v i)):=by
  intro j;have hjle:j.val≤m:=Nat.le_of_lt_succ j.isLt;rcases hgen j.val hjle a.1 a.2 with⟨χ₁,χ₂,σ₁,σ₂,hχ,hσ₁,hσ₂,a2,a3⟩;set μ:ℂ:=(σ₁.coeff a.1 0*σ₂.coeff a.2 0)⁻¹;let s₀:=j8 A₁ A₂ σ₁ σ₂
  refine⟨fun y=>μ•s₀ y,?_,?_,?_⟩
  ·
   intro y σ v
   change μ*((σ₁.coeff _ _*σ₂.coeff _ _)*qJ m j.val _) =μ*((σ₁.coeff _ _*σ₂.coeff _ _)*qJ m j.val _)
   congr 2;exact kq m j.val σ (fun i=>vO q8 q8 (qb A₁ qf.out A₂ (XG y)) y (v i))
  ·
   intro e' he' y hy v
   exact(kj A₁ A₂ hjle hχ σ₁ hσ₁ σ₂ hσ₂ e' he' y hy v).const_mul μ
  ·
   intro v
   have hval:=zT A₁ A₂ hjle hχ σ₁ hσ₁ σ₂ hσ₂ a (e.map_source hxs) (fun i=>Le (v i))
   have hlhs:s₀ (e.symm (e x))
     (fun i=>vO q8 q8 e.symm (e x) (Le (v i)))=s₀ x v:=by
    have hinv:∀ i,hsymm0▸vO q8 q8 e.symm (e x) (Le (v i))=v i :=
     fun i=>J (v i)
    revert hinv
    generalize e.symm (e x)=y at hsymm0 ⊢;subst hsymm0;intro hinv
    congr 1;exact funext hinv
   have h00:e x 0=0:=Xb hex0 0;have a6:e x 1=0:=Xb hex0 1;rw[hlhs,h00,a6] at hval;change μ*s₀ x v=_;rw[hval,←XQ,inv_mul_cancel₀ (QV a2 a3),XW]
 choose sj Y O a0 using a1
 refine⟨fun y=>∑ j:Fin (m+1),c j•sj j y,?_,?_,?_⟩
 ·
  intro y σ v
  have D:∀ w,(∑ j:Fin (m+1),c j•sj j y) w =
    ∑ j:Fin (m+1),c j*sj j y w:=fun w=>by
   simp
  rw[D,D];exact Xk rfl fun j _=>by rw[Y j y σ v]
 ·
  intro e' he' y hy v
  have hfn:(fun z=>(∑ j:Fin (m+1),c j•sj j (e'.symm z)) (fun i=>vO q8 q8 e'.symm z (v i))) =(fun z=>∑ j:Fin (m+1),c j*sj j (e'.symm z)
     (fun i=>vO q8 q8 e'.symm z (v i))):=by
   ext z;simp
  rw[hfn];exact Qq.fun_sum fun j _=>(O j e' he' y hy v).const_mul (c j)
 ·
  ext v
  have hl:(∑ j:Fin (m+1),c j•sj j x) v =
    ∑ j:Fin (m+1),c j*qJ m j.val (fun i=>Le (v i)):=by
   simp[a0]
  have hr:α v=∑ j:Fin (m+1),c j*qJ m j.val (fun i=>Le (v i)):=by
   have h1:α v=o (fun i=>Le (v i)):=by
    change α v=α (fun i=>Lsymm (Le (v i)))
    congr 1;ext i;exact(J (v i)).symm
   rw[h1,hc];simp
  exact hl.trans hr.symm
end QuotForms
section CanonicalAndPluri
variable {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁]
variable (A₁:qi C₁) (A₂:qi C₂) [qf:Fact (x2 A₁)]
private def qt (i:Fin 2):qj:=fun k=>if k=i then 1 else 0
private def xA (η:∀ x:qy A₁ A₂,(QG q8 x) [⋀^Fin 2]→ₗ[ℂ] ℂ)
  (p:C₁) (q:C₂) (z₀ z₁:ℂ):ℂ :=
 let e:=qb A₁ qf.out A₂ (p,q);let z:qj:=fun i=>if i=0 then z₀ else z₁
 η (e.symm z) (fun i=>vO q8 q8 e.symm z (qt i))
private lemma ko (η:∀ x:qy A₁ A₂,(QG q8 x) [⋀^Fin 2]→ₗ[ℂ] ℂ) (hη:∀ e∈atlas qj (qy A₁ A₂),∀ x∈e.source,∀ v:Fin 2→qj,Qq ℂ
    (fun z=>η (e.symm z) (fun i=>vO q8 q8 e.symm z (v i))) (e x))
  (p:C₁) (q:C₂) {z₀ z₁:ℂ}
  (hz₀:z₀∈vM 0 (xe A₁ qf.out p))
  (hz₁:z₁∈vM 0 (A₂.qQ q)) :
  Qq ℂ (fun u:qj=>xA A₁ A₂ η p q (u 0) (u 1))
   (fun i=>if i=0 then z₀ else z₁):=by
 have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 set e:=qb A₁ qf.out A₂ (p,q);set z:qj:=fun i=>if i=0 then z₀ else z₁
 have hzt:z∈e.target:=⟨by simpa[z] using hz₀,by simpa[z,h10] using hz₁⟩;have hxs:e.symm z∈e.source:=e.map_target hzt;have hd:=hη e ⟨(p,q),rfl⟩ (e.symm z) hxs qt;rw[e.right_inv hzt] at hd
 have hfun:(fun u:qj=>xA A₁ A₂ η p q (u 0) (u 1)) =
   (fun u:qj=>η (e.symm u) (fun i=>vO q8 q8 e.symm u (qt i))):=by
  ext u
  have hu:(fun i:Fin 2=>if i=0 then u 0 else u 1)=u:=by
   ext i;fin_cases i
   · rfl
   · exact Za h10
  dsimp only[xA];rw[hu]
 rwa[hfun]
private def qG (η:∀ x:qy A₁ A₂,(QG q8 x) [⋀^Fin 2]→ₗ[ℂ] ℂ)
  (p:C₁) (q:C₂) (z₀ z₁:ℂ):ℂ :=
 let p':C₁:=(A₁.q3 p).symm z₀
 xA A₁ A₂ η p' q 0 z₁*vN ((A₁.q3 p')∘(A₁.q3 p).symm) z₀
private lemma jQ
  {V:Type} [AddCommGroup V] [Module ℂ V]
  (D:V [⋀^Fin 2]→ₗ[ℂ] ℂ) (o e₁:V) (d₀ d₁:ℂ) :
  D (fun i:Fin 2=>if i=0 then d₀•o else d₁•e₁)=(d₀*d₁)*D ![o,e₁]:=by
 have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 have hfn:(fun i:Fin 2=>if i=0 then d₀•o else d₁•e₁)=![d₀•o,d₁•e₁]:=by
  ext i;fin_cases i<;>simp[h10]
 rw[hfn]
 have h0:D ![d₀•o,d₁•e₁]=d₀*D ![o,d₁•e₁]:=by
  have hupd:update (![o,d₁•e₁]:Fin 2→V) 0 (d₀•o)=![d₀•o,d₁•e₁] :=
   by ext i;fin_cases i<;>simp
  have J:update (![o,d₁•e₁]:Fin 2→V) 0 o=![o,d₁•e₁] :=
   by ext i;fin_cases i<;>simp
  have:=D.map_update_smul ![o,d₁•e₁] 0 d₀ o
  simpa[hupd,J] using this
 have h1:D ![o,d₁•e₁]=d₁*D ![o,e₁]:=by
  have hupd:update (![o,e₁]:Fin 2→V) 1 (d₁•e₁)=![o,d₁•e₁]:=by
   ext i;fin_cases i<;>simp
  have J:update (![o,e₁]:Fin 2→V) 1 e₁=![o,e₁]:=by
   ext i;fin_cases i<;>simp
  have:=D.map_update_smul ![o,e₁] 1 d₁ e₁
  simpa[hupd,J] using this
 rw[h0,h1,XQ]
private lemma jl (η:∀ x:qy A₁ A₂,(QG q8 x) [⋀^Fin 2]→ₗ[ℂ] ℂ) (p p':C₁) (q q':C₂) (k:Fin 4) {z₀ z₁ w₀ w₁:ℂ} (hz₀:z₀∈vM 0 (xe A₁ qf.out p)) (hz₁:z₁∈vM 0 (A₂.qQ q)) (hw₀:w₀∈vM 0 (xe A₁ qf.out p')) (hw₁:w₁∈vM 0 (A₂.qQ q')) (heq₁:(A₁.qE^[k.val]) ((A₁.q3 p).symm z₀)=(A₁.q3 p').symm w₀) (heq₂:(A₂.qE^[k.val]) ((A₂.q3 q).symm z₁)=(A₂.q3 q').symm w₁) :xA A₁ A₂ η p q z₀ z₁ =xA A₁ A₂ η p' q' w₀ w₁ *vN ((A₁.q3 p')∘(A₁.qE^[k.val])∘(A₁.q3 p).symm) z₀ *
    vN ((A₂.q3 q')∘(A₂.qE^[k.val])∘(A₂.q3 q).symm) z₁:=by
 have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 set e:=qb A₁ qf.out A₂ (p,q);set e':=qb A₁ qf.out A₂ (p',q');set z:qj:=fun i=>if i=0 then z₀ else z₁
 set w:qj:=fun i=>if i=0 then w₀ else w₁
 have hzt:z∈e.target:=⟨by simpa[z] using hz₀,by simpa[z,h10] using hz₁⟩;have hwt:w∈e'.target:=⟨by simpa[w] using hw₀,by simpa[w,h10] using hw₁⟩
 have hpteq:e.symm z=e'.symm w:=by
  simp only[e,e',xQ,z,w,↓reduceIte,h10];exact XH (s:=zY A₁ A₂) ⟨k,Prod.ext heq₁ heq₂⟩
 have hze':e.symm z∈e'.source:=by rw[hpteq];exact e'.map_target hwt
 rcases xn A₁ A₂ (p,q) (p',q') hzt hze' with
  ⟨k',h1s,h2s,hpt',hmf⟩
 have hweq:e' (e.symm z)=w:=by rw[hpteq,e'.right_inv hwt]
 have hw0t:w₀∈(A₁.q3 p').target:=by
  rw[A₁.qd];exact Qd (xu A₁ qf.out p') hw₀
 have J:k'=k:=by
  have hc0:A₁.q3 p' ((A₁.qE^[k'.val]) ((A₁.q3 p).symm z₀))=w₀:=by
   have:=Xb (hpt'.symm.trans hweq) 0
   simpa[z,w] using this
  have h1eq:(A₁.qE^[k'.val]) ((A₁.q3 p).symm z₀)=(A₁.q3 p').symm w₀:=by
   have:=Xa (A₁.q3 p').symm hc0
   have h1s':(A₁.qE^[k'.val]) ((A₁.q3 p).symm z₀)∈(A₁.q3 p').source:=h1s;rwa[(A₁.q3 p').left_inv h1s'] at this
  have hsame:(A₁.qE^[k'.val]) ((A₁.q3 p).symm z₀) =(A₁.qE^[k.val]) ((A₁.q3 p).symm z₀):=h1eq.trans heq₁.symm;set u:=(A₁.q3 p).symm z₀;let d:Fin 4:=⟨(k'.val+(4-k.val)) % 4,Nat.mod_lt _ (by norm_num)⟩
  have D:(A₁.qE^[d.val]) ((A₁.qE^[k.val]) u)=(A₁.qE^[k.val]) u:=by
   have hmod:∀ m (t:C₁),(A₁.qE^[m % 4]) t=(A₁.qE^[m]) t:=fun m t =>Xa Prod.fst (xt A₁ A₁ m (t,t))
   calc
    (A₁.qE^[d.val]) ((A₁.qE^[k.val]) u)
     = (A₁.qE^[k'.val+(4-k.val)]) ((A₁.qE^[k.val]) u):=hmod _ _
    _=(A₁.qE^[k'.val]) ((A₁.qE^[4-k.val]) ((A₁.qE^[k.val]) u)):=by
      rw[iterate_add_apply]
    _=(A₁.qE^[k'.val]) ((A₁.qE^[(4-k.val)+k.val]) u):=by
      rw[iterate_add_apply]
    _=(A₁.qE^[k'.val]) u:=by
      rw[Nat.sub_add_cancel (ZV k.isLt),A₁.zO]
    _=(A₁.qE^[k.val]) u:=hsame
  have hd0:d=0:=qf.out _ d D;have hdv:(k'.val+(4-k.val)) % 4=0:=Xa Fin.val hd0;exact Fin.ext (by have:=k'.isLt;have:=k.isLt;omega)
 rw[J] at h1s h2s hpt' hmf;set d₀:=vN ((A₁.q3 p')∘(A₁.qE^[k.val])∘(A₁.q3 p).symm) z₀;set d₁:=vN ((A₂.q3 q')∘(A₂.qE^[k.val])∘(A₂.q3 q).symm) z₁
 have O:xA A₁ A₂ η p q z₀ z₁ =η (e'.symm w) (fun i =>
    if i=0 then d₀•vO q8 q8 e'.symm w (qt 0)
    else d₁•vO q8 q8 e'.symm w (qt 1)):=by
  change η (e.symm z) (fun i=>vO q8 q8 e.symm z (qt i))=_
  have o:∀ i,hpteq▸vO q8 q8 e.symm z (qt i) =
    if i=0 then d₀•vO q8 q8 e'.symm w (qt 0)
    else d₁•vO q8 q8 e'.symm w (qt 1):=by
   intro i;have hinv:=qY A₁ A₂ (p',q') hze' (vO q8 q8 e.symm z (qt i));rw[hmf (qt i)] at hinv;change vO q8 q8 e'.symm (e' (e.symm z)) _=_ at hinv
   have hstep:vO q8 q8 e'.symm w (fun l:Fin 2=>if l=0 then d₀*qt i 0 else d₁*qt i 1) =
     if i=0 then d₀•vO q8 q8 e'.symm w (qt 0)
     else d₁•vO q8 q8 e'.symm w (qt 1):=by
    let L:=vO q8 q8 e'.symm w;rcases(show i=0∨i=1 by fin_cases i<;>simp) with rfl|rfl
    ·
     have hf:(fun l:Fin 2=>if l=0 then d₀*qt 0 0 else d₁*qt 0 1) =
       d₀•qt 0:=by ext l;fin_cases l<;>simp[qt,h10]
     rw[Z9 rfl];exact(Xa L hf).trans (L.map_smul d₀ (qt 0))
    ·
     have hf:(fun l:Fin 2=>if l=0 then d₀*qt 1 0 else d₁*qt 1 1) =
       d₁•qt 1:=by ext l;fin_cases l<;>simp[qt,h10]
     rw[Za h10];exact(Xa L hf).trans (L.map_smul d₁ (qt 1))
   rw[←hstep];clear hstep;have hz0:z 0=z₀:=rfl;have hz1:z 1=z₁:=Za h10;simp only[hz0,hz1] at hinv;rw[←hinv];revert hweq
   generalize e.symm z=y at hpteq ⊢;subst hpteq;intro hweq;rw[hweq]
  revert o
  generalize e.symm z=y at hpteq ⊢;subst hpteq;intro o;congr 1;exact funext o
 rw[O,jQ]
 have Y:(![vO q8 q8 e'.symm w (qt 0),vO q8 q8 e'.symm w (qt 1)]:Fin 2→_) =
   (fun i=>vO q8 q8 e'.symm w (qt i)):=by
  ext i;fin_cases i<;>rfl
 rw[Y]
 change(d₀*d₁)*xA A₁ A₂ η p' q' w₀ w₁=_
 ring
private lemma zQ (η:∀ x:qy A₁ A₂,(QG q8 x) [⋀^Fin 2]→ₗ[ℂ] ℂ) (p:C₁) (q:C₂) {z₀ z₁:ℂ} (hz₀:z₀∈vM 0 (xe A₁ qf.out p)) (hz₁:z₁∈vM 0 (A₂.qQ q)) :
  qG A₁ A₂ η p q z₀ z₁=xA A₁ A₂ η p q z₀ z₁:=by
 set p':C₁:=(A₁.q3 p).symm z₀
 have heq₁:(A₁.qE^[0]) ((A₁.q3 p).symm z₀)=(A₁.q3 p').symm 0:=by
  simp only[Function.iterate_zero,id_eq,p'];rw[←A₁.qv p',(A₁.q3 p').left_inv (A₁.qp p')]
 have htr:=jl A₁ A₂ η p p' q q 0 hz₀ hz₁ (Qe (qX A₁ qf.out p')) hz₁ heq₁ rfl
 have hd2:vN ((A₂.q3 q)∘(A₂.qE^[(0:Fin 4).val])∘(A₂.q3 q).symm) z₁=1:=by
  have hz₁t:z₁∈(A₂.q3 q).target:=by rw[A₂.qd];exact hz₁
  have hev:((A₂.q3 q)∘(A₂.qE^[(0:Fin 4).val])∘(A₂.q3 q).symm)=ᶠ[vP z₁] id:=by
   filter_upwards[(A₂.q3 q).open_target.mem_nhds hz₁t] with u hu;exact(A₂.q3 q).right_inv hu
  rw[hev.deriv_eq];simp
 rw[htr,hd2,XX]
 rfl
private lemma xL (η:∀ x:qy A₁ A₂,(QG q8 x) [⋀^Fin 2]→ₗ[ℂ] ℂ) (p p':C₁) (q q':C₂) (k:Fin 4) {z₀ z₁ w₀ w₁:ℂ} (hz₀:z₀∈vM 0 (A₁.qQ p)) (hz₁:z₁∈vM 0 (A₂.qQ q)) (hw₀:w₀∈vM 0 (A₁.qQ p')) (hw₁:w₁∈vM 0 (A₂.qQ q')) (heq₁:(A₁.qE^[k.val]) ((A₁.q3 p).symm z₀)=(A₁.q3 p').symm w₀) (heq₂:(A₂.qE^[k.val]) ((A₂.q3 q).symm z₁)=(A₂.q3 q').symm w₁) :qG A₁ A₂ η p q z₀ z₁ =qG A₁ A₂ η p' q' w₀ w₁ *vN ((A₁.q3 p')∘(A₁.qE^[k.val])∘(A₁.q3 p).symm) z₀ *
    vN ((A₂.q3 q')∘(A₂.qE^[k.val])∘(A₂.q3 q).symm) z₁:=by
 set a:C₁:=(A₁.q3 p).symm z₀;set b:C₁:=(A₁.q3 p').symm w₀
 have ha0:(A₁.q3 a).symm 0=a:=by
  rw[←A₁.qv a,(A₁.q3 a).left_inv (A₁.qp a)]
 have hb0:(A₁.q3 b).symm 0=b:=by
  rw[←A₁.qv b,(A₁.q3 b).left_inv (A₁.qp b)]
 have hab:(A₁.qE^[k.val]) ((A₁.q3 a).symm 0)=(A₁.q3 b).symm 0:=by
  rw[ha0,hb0];exact heq₁
 have htr:=jl A₁ A₂ η a b q q' k (Qe (qX A₁ qf.out a)) hz₁ (Qe (qX A₁ qf.out b)) hw₁ hab heq₂;have hz₀t:z₀∈(A₁.q3 p).target:=by rw[A₁.qd];exact hz₀
 have hw₀t:w₀∈(A₁.q3 p').target:=by rw[A₁.qd];exact hw₀
 have D:(0:ℂ)∈(A₁.q3 a).target:=by
  rw[A₁.qd];exact Qe (A₁.qn a)
 have a6:(0:ℂ)∈(A₁.q3 b).target:=by
  rw[A₁.qd];exact Qe (A₁.qn b)
 have has:a∈(A₁.q3 a).source:=A₁.qp a;have hbs:b∈(A₁.q3 b).source:=A₁.qp b;have a3:b∈(A₁.q3 p').source:=(A₁.q3 p').map_target hw₀t
 have J:(A₁.qE^[k.val]) ((A₁.q3 a).symm 0)∈(A₁.q3 b).source:=by
  rw[hab,hb0];exact hbs
 have a0:Qq ℂ ((A₁.q3 a)∘(A₁.q3 p).symm) z₀ :=
  ((qh A₁ 0 p a z₀ ⟨hz₀t,has⟩).contDiffAt
   ((q9 A₁ 0 p a).mem_nhds ⟨hz₀t,has⟩)).differentiableAt (by simp)
 have a4:Qq ℂ ((A₁.q3 b)∘(A₁.qE^[k.val])∘(A₁.q3 a).symm) 0 :=
  ((qh A₁ k.val a b 0 ⟨D,J⟩).contDiffAt
   ((q9 A₁ k.val a b).mem_nhds ⟨D,J⟩)).differentiableAt (by simp)
 have a5:Qq ℂ ((A₁.q3 b)∘(A₁.q3 p').symm) w₀ :=
  ((qh A₁ 0 p' b w₀ ⟨hw₀t,hbs⟩).contDiffAt
   ((q9 A₁ 0 p' b).mem_nhds ⟨hw₀t,hbs⟩)).differentiableAt (by simp)
 have o:vN ((A₁.q3 b)∘(A₁.qE^[k.val])∘(A₁.q3 a).symm) 0 *vN ((A₁.q3 a)∘(A₁.q3 p).symm) z₀ =vN ((A₁.q3 b)∘(A₁.q3 p').symm) w₀ *
    vN ((A₁.q3 p')∘(A₁.qE^[k.val])∘(A₁.q3 p).symm) z₀:=by
  have a2:(A₁.qE^[k.val]) ((A₁.q3 p).symm z₀)∈(A₁.q3 p').source:=by
   rw[heq₁];exact a3
  have a1:Qq ℂ ((A₁.q3 p')∘(A₁.qE^[k.val])∘(A₁.q3 p).symm) z₀ :=
   ((qh A₁ k.val p p' z₀ ⟨hz₀t,a2⟩).contDiffAt ((q9 A₁ k.val p p').mem_nhds ⟨hz₀t,a2⟩)).differentiableAt
    (by simp)
  have hev1:(((A₁.q3 b)∘(A₁.qE^[k.val])∘(A₁.q3 a).symm) ∘((A₁.q3 a)∘(A₁.q3 p).symm))=ᶠ[vP z₀]
    ((A₁.q3 b)∘(A₁.qE^[k.val])∘(A₁.q3 p).symm):=by
   filter_upwards[(q9 A₁ 0 p a).mem_nhds ⟨hz₀t,has⟩] with u hu;simp only[QR];rw[(A₁.q3 a).left_inv (by simpa using hu.2)]
  have hev2:(((A₁.q3 b)∘(A₁.q3 p').symm) ∘((A₁.q3 p')∘(A₁.qE^[k.val])∘(A₁.q3 p).symm))=ᶠ[vP z₀]
    ((A₁.q3 b)∘(A₁.qE^[k.val])∘(A₁.q3 p).symm):=by
   filter_upwards[(q9 A₁ k.val p p').mem_nhds ⟨hz₀t,a2⟩] with u hu;simp only[QR];rw[(A₁.q3 p').left_inv (by simpa using hu.2)]
  have O:((A₁.q3 a)∘(A₁.q3 p).symm) z₀=0:=A₁.qv a
  have Y:((A₁.q3 p')∘(A₁.qE^[k.val])∘(A₁.q3 p).symm) z₀=w₀:=by
   change A₁.q3 p' ((A₁.qE^[k.val]) ((A₁.q3 p).symm z₀))=w₀;rw[heq₁,(A₁.q3 p').right_inv hw₀t]
  have hc1:=deriv_comp z₀ (h₂:=(A₁.q3 b)∘(A₁.qE^[k.val])∘(A₁.q3 a).symm)
   (by rwa[O]) a0
  have hc2:=deriv_comp z₀ (h₂:=(A₁.q3 b)∘(A₁.q3 p').symm)
   (by rwa[Y]) a1
  rw[hev1.deriv_eq,O] at hc1;rw[hev2.deriv_eq,Y] at hc2;exact hc1.symm.trans hc2
 dsimp only[qG];rw[htr]
 calc
  xA A₁ A₂ η b q' 0 w₁ *
    vN (A₁.q3 b∘(A₁.qE^[k.val])∘(A₁.q3 a).symm) 0 *
    vN (A₂.q3 q'∘(A₂.qE^[k.val])∘(A₂.q3 q).symm) z₁ *
    vN (A₁.q3 a∘(A₁.q3 p).symm) z₀
   = xA A₁ A₂ η b q' 0 w₁ *(vN (A₁.q3 b∘(A₁.qE^[k.val])∘(A₁.q3 a).symm) 0 *
     vN (A₁.q3 a∘(A₁.q3 p).symm) z₀) *
    vN (A₂.q3 q'∘(A₂.qE^[k.val])∘(A₂.q3 q).symm) z₁:=by ring
  _=xA A₁ A₂ η b q' 0 w₁ *
    vN (A₁.q3 b∘(A₁.q3 p').symm) w₀ *
    vN (A₁.q3 p'∘(A₁.qE^[k.val])∘(A₁.q3 p).symm) z₀ *
    vN (A₂.q3 q'∘(A₂.qE^[k.val])∘(A₂.q3 q).symm) z₁:=by
    rw[o];ring
private lemma pullCanFull_holo₁ (η:∀ x:qy A₁ A₂,(QG q8 x) [⋀^Fin 2]→ₗ[ℂ] ℂ) (hη:∀ e∈atlas qj (qy A₁ A₂),∀ x∈e.source,∀ v:Fin 2→qj,Qq ℂ
    (fun z=>η (e.symm z) (fun i=>vO q8 q8 e.symm z (v i))) (e x))
  (p:C₁) (q:C₂) {z₁:ℂ}(hz₁:z₁∈vM 0 (A₂.qQ q)) :
  Qr ℂ (fun z₀=>qG A₁ A₂ η p q z₀ z₁) (vM 0 (A₁.qQ p)):=by
 intro z₀ hz₀;set a:C₁:=(A₁.q3 p).symm z₀;have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 have hz₀t:z₀∈(A₁.q3 p).target:=by rw[A₁.qd];exact hz₀
 let U:Set C₁:=(A₁.q3 a).source∩(A₁.q3 a) ⁻¹' vM 0 (xe A₁ qf.out a);have hUo:QN U:=(A₁.q3 a).continuousOn_toFun.isOpen_inter_preimage (A₁.q3 a).open_source Qg
 have haU:a∈U:=⟨A₁.qp a,
  by simp[A₁.qv a,Qe (qX A₁ qf.out a)]⟩
 have hdom:QN ((A₁.q3 p).target∩(A₁.q3 p).symm ⁻¹' U) :=
  (A₁.q3 p).continuousOn_invFun.isOpen_inter_preimage (A₁.q3 p).open_target hUo
 let ψ:ℂ→ℂ:=(A₁.q3 a)∘(A₁.q3 p).symm
 have hψc:Qx ℂ ∞ ψ z₀ :=
  (qh A₁ 0 p a z₀ ⟨hz₀t,A₁.qp a⟩).contDiffAt ((q9 A₁ 0 p a).mem_nhds ⟨hz₀t,A₁.qp a⟩)
 have hev:(fun u=>qG A₁ A₂ η p q u z₁)=ᶠ[vP z₀]
   (fun u=>xA A₁ A₂ η a q (ψ u) z₁*vN ψ u):=by
  filter_upwards[hdom.mem_nhds ⟨hz₀t,haU⟩] with u hu;have hub:u∈vM 0 (A₁.qQ p):=by rw[←A₁.qd];exact hu.1
  have o:ψ u∈vM 0 (xe A₁ qf.out a):=hu.2.2
  have D:ψ u∈vM 0 (A₁.qQ a) :=
   Qd (xu A₁ qf.out a) o
  have heq₁:(A₁.qE^[0]) ((A₁.q3 p).symm u)=(A₁.q3 a).symm (ψ u):=by
   simp[ψ,(A₁.q3 a).left_inv hu.2.1]
  have htr:=xL A₁ A₂ η p a q q 0 hub hz₁ D hz₁ heq₁ rfl
  have hd2:vN ((A₂.q3 q)∘(A₂.qE^[(0:Fin 4).val])∘(A₂.q3 q).symm) z₁=1:=by
   have hz₁t:z₁∈(A₂.q3 q).target:=by rw[A₂.qd];exact hz₁
   have he2:((A₂.q3 q)∘(A₂.qE^[(0:Fin 4).val])∘(A₂.q3 q).symm)=ᶠ[vP z₁]
     (id:ℂ→ℂ):=by
    filter_upwards[(A₂.q3 q).open_target.mem_nhds hz₁t] with v hv;exact(A₂.q3 q).right_inv hv
   rw[he2.deriv_eq];simp
  rw[htr,hd2,XX,zQ A₁ A₂ η a q o hz₁];rfl
 have hψ0:ψ z₀=0:=A₁.qv a
 have hdp:Qq ℂ (fun u=>xA A₁ A₂ η a q (ψ u) z₁) z₀:=by
  let emb:ℂ→qj:=fun w i=>if i=0 then w else z₁
  have hemb:Qq ℂ emb (ψ z₀):=by
   rw[differentiableAt_pi];intro i;fin_cases i
   ·
    change Qq ℂ (fun w:ℂ=>if (0:Fin 2)=0 then _ else _) _
    simp only[↓reduceIte];exact Xx
   ·
    change Qq ℂ (fun w:ℂ=>if (1:Fin 2)=0 then _ else _) _
    simp only[h10,↓reduceIte];exact Xy _
  have hψm:ψ z₀∈vM (0:ℂ) (xe A₁ qf.out a):=by
   rw[hψ0];exact Qe (qX A₁ qf.out a)
  have hpc:=ko A₁ A₂ η hη a q hψm hz₁
  have hcomp:=Qq.comp (g:=fun u:qj=>xA A₁ A₂ η a q (u 0) (u 1))
   z₀ (by simpa[emb] using hpc) (hemb.comp z₀ (hψc.differentiableAt (by simp)))
  simpa[Function.comp_def,emb,h10] using hcomp
 have hdd:Qq ℂ (vN ψ) z₀ :=
  x1 hψc
 exact((hdp.mul hdd).congr_of_eventuallyEq hev).differentiableWithinAt
private lemma pullCanFull_holo₂ (η:∀ x:qy A₁ A₂,(QG q8 x) [⋀^Fin 2]→ₗ[ℂ] ℂ) (hη:∀ e∈atlas qj (qy A₁ A₂),∀ x∈e.source,∀ v:Fin 2→qj,Qq ℂ
    (fun z=>η (e.symm z) (fun i=>vO q8 q8 e.symm z (v i))) (e x))
  (p:C₁) (q:C₂) :
  Qr ℂ (fun z₁=>xA A₁ A₂ η p q 0 z₁) (vM 0 (A₂.qQ q)):=by
 intro z₁ hz₁;have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 let emb:ℂ→qj:=fun w i=>if i=0 then 0 else w
 have hemb:Qq ℂ emb z₁:=by
  rw[differentiableAt_pi];intro i;fin_cases i
  ·
   change Qq ℂ (fun w:ℂ=>if (0:Fin 2)=0 then _ else _) _
   simp only[↓reduceIte];exact Xy _
  ·
   change Qq ℂ (fun w:ℂ=>if (1:Fin 2)=0 then _ else _) _
   simp only[h10,↓reduceIte];exact Xx
 have hpc:=ko A₁ A₂ η hη p q (Qe (qX A₁ qf.out p)) hz₁;have hcomp:=Qq.comp (g:=fun u:qj=>xA A₁ A₂ η p q (u 0) (u 1)) z₁ hpc hemb
 exact(by simpa[Function.comp_def,emb,h10] using hcomp:Qq ℂ _ z₁)
  |>.differentiableWithinAt
private lemma zS (p₁:C₁) (q₀:C₂) (ai:∀ σ:qm A₁ 1,qs σ 1→σ.coeff p₁ 0=0) (a3:∀ χ:ℕ,χ∈({0,1,2}:Finset ℕ) →
   ∀ σ:qm A₂ 1,qs σ χ→σ.coeff q₀ 0=0)
  (η:∀ x:qy A₁ A₂,(QG q8 x) [⋀^Fin 2]→ₗ[ℂ] ℂ)
  (hη:∀ e∈atlas qj (qy A₁ A₂),∀ x∈e.source,∀ v:Fin 2→qj,Qq ℂ (fun z=>η (e.symm z) (fun i=>vO q8 q8 e.symm z (v i))) (e x)) :
  η (j3 A₁ A₂ (p₁,q₀))=0:=by
 let term (r:ℕ) (p:C₁) (q:C₂) (z₀ z₁:ℂ):ℂ :=
  let pr:C₁:=(A₁.qE^[r]) ((A₁.q3 p).symm z₀)
  qG A₁ A₂ η pr q 0 z₁*vN ((A₁.q3 pr)∘(A₁.qE^[r])∘(A₁.q3 p).symm) z₀
 have ac:∀(r:ℕ) (p p':C₁) (q:C₂) {z₀ z₁:ℂ},z₀∈vM 0 (A₁.qQ p)→z₁∈vM 0 (A₂.qQ q) →(A₁.qE^[r]) ((A₁.q3 p).symm z₀)∈(A₁.q3 p').source →term r p q z₀ z₁ =qG A₁ A₂ η p' q (A₁.q3 p' ((A₁.qE^[r]) ((A₁.q3 p).symm z₀))) z₁ *
     vN ((A₁.q3 p')∘(A₁.qE^[r])∘(A₁.q3 p).symm) z₀:=by
  intro r p p' q z₀ z₁ hz₀ hz₁ hps;set pr:C₁:=(A₁.qE^[r]) ((A₁.q3 p).symm z₀);set w₀:ℂ:=A₁.q3 p' pr
  have ab:w₀∈vM 0 (A₁.qQ p'):=by
   rw[←A₁.qd];exact(A₁.q3 p').map_source hps
  have heq₁:(A₁.qE^[0]) ((A₁.q3 pr).symm 0)=(A₁.q3 p').symm w₀:=by
   simp only[Function.iterate_zero,id_eq,w₀];rw[←A₁.qv pr,(A₁.q3 pr).left_inv (A₁.qp pr),(A₁.q3 p').left_inv hps]
  have htr:=xL A₁ A₂ η pr p' q q 0 (Qe (A₁.qn pr)) hz₁ ab hz₁ heq₁ rfl
  have hd2:vN ((A₂.q3 q)∘(A₂.qE^[(0:Fin 4).val])∘(A₂.q3 q).symm) z₁=1:=by
   have hz₁t:z₁∈(A₂.q3 q).target:=by rw[A₂.qd];exact hz₁
   have he2:((A₂.q3 q)∘(A₂.qE^[(0:Fin 4).val])∘(A₂.q3 q).symm)=ᶠ[vP z₁]
     (id:ℂ→ℂ):=by
    filter_upwards[(A₂.q3 q).open_target.mem_nhds hz₁t] with v hv;exact(A₂.q3 q).right_inv hv
   rw[he2.deriv_eq];simp
  have a8:qG A₁ A₂ η pr q 0 z₁ =qG A₁ A₂ η p' q w₀ z₁ *
     vN ((A₁.q3 p')∘(A₁.q3 pr).symm) 0:=by
   rw[htr,hd2,XX];rfl
  have hz₀t:z₀∈(A₁.q3 p).target:=by rw[A₁.qd];exact hz₀
  have h0t:(0:ℂ)∈(A₁.q3 pr).target:=by
   rw[A₁.qd];exact Qe (A₁.qn pr)
  have a4:pr∈(A₁.q3 pr).source:=A₁.qp pr
  have hd1:Qq ℂ ((A₁.q3 pr)∘(A₁.qE^[r])∘(A₁.q3 p).symm) z₀ :=
   ((qh A₁ r p pr z₀ ⟨hz₀t,a4⟩).contDiffAt
    ((q9 A₁ r p pr).mem_nhds ⟨hz₀t,a4⟩)).differentiableAt (by simp)
  have ap:(A₁.q3 pr).symm 0∈(A₁.q3 p').source:=by
   rw[←A₁.qv pr,(A₁.q3 pr).left_inv a4];exact hps
  have b1:Qq ℂ ((A₁.q3 p')∘(A₁.q3 pr).symm) 0 :=
   ((qh A₁ 0 pr p' 0 ⟨h0t,ap⟩).contDiffAt
    ((q9 A₁ 0 pr p').mem_nhds ⟨h0t,ap⟩)).differentiableAt (by simp)
  have hev:(((A₁.q3 p')∘(A₁.q3 pr).symm) ∘((A₁.q3 pr)∘(A₁.qE^[r])∘(A₁.q3 p).symm))=ᶠ[vP z₀]
    ((A₁.q3 p')∘(A₁.qE^[r])∘(A₁.q3 p).symm):=by
   filter_upwards[(q9 A₁ r p pr).mem_nhds ⟨hz₀t,a4⟩] with u hu;simp only[QR];rw[(A₁.q3 pr).left_inv (by simpa using hu.2)]
  have a6:((A₁.q3 pr)∘(A₁.qE^[r])∘(A₁.q3 p).symm) z₀=0:=A₁.qv pr
  have hch:=deriv_comp z₀ (h₂:=(A₁.q3 p')∘(A₁.q3 pr).symm)
   (by rwa[a6]) hd1
  rw[hev.deriv_eq,a6] at hch;change qG A₁ A₂ η pr q 0 z₁ *vN ((A₁.q3 pr)∘(A₁.qE^[r])∘(A₁.q3 p).symm) z₀=_;rw[a8,XQ,←hch]
 have a2:∀(r:ℕ) (p:C₁) (q:C₂) {z₀ z₁:ℂ},z₀∈vM 0 (A₁.qQ p)→z₁∈vM 0 (A₂.qQ q) →
   term (r % 4) p q z₀ z₁=term r p q z₀ z₁:=by
  intro r p q z₀ z₁ hz₀ hz₁;have hmod:(A₁.qE^[r % 4])=(A₁.qE^[r]):=funext fun t =>Xa Prod.fst (xt A₁ A₁ r (t,t));simp only[term,hmod]
 have a7:∀(p:C₁) (q:C₂) {z₀ z₁:ℂ},z₀∈vM 0 (A₁.qQ p)→z₁∈vM 0 (A₂.qQ q) →
   term 0 p q z₀ z₁=qG A₁ A₂ η p q z₀ z₁:=fun p q z₀ z₁ _ _=>by
  dsimp only[term,qG,Function.iterate_zero,id_eq];set a:=(A₁.q3 p).symm z₀
  have hd:vN ((A₁.q3 a)∘(A₁.q3 a).symm) 0=1:=by
   have h0t:(0:ℂ)∈(A₁.q3 a).target:=by
    rw[A₁.qd];exact Qe (A₁.qn a)
   have he:((A₁.q3 a)∘(A₁.q3 a).symm)=ᶠ[vP (0:ℂ)] id:=by
    filter_upwards[(A₁.q3 a).open_target.mem_nhds h0t] with v hv;exact(A₁.q3 a).right_inv hv
   rw[he.deriv_eq];simp
  have ha0:(A₁.q3 a).symm 0=a:=by
   rw[←A₁.qv a,(A₁.q3 a).left_inv (A₁.qp a)]
  simp only[ha0,hd,XX];rfl
 let O (χ:ℕ):qm A₁ 1 :=
  {
   coeff:=fun p z₀ =>
    (1/4:ℂ)*∑ r:Fin 4,I^(3*r.val*χ)*term r.val p q₀ z₀ 0
   zo:=fun p=>by
    refine Qr.const_mul (Qr.fun_sum fun r _=>?_) _
    refine Qr.const_mul (fun z₀ hz₀=>?_) _
    set pr:C₁:=(A₁.qE^[r.val]) ((A₁.q3 p).symm z₀);have hz₀t:z₀∈(A₁.q3 p).target:=by rw[A₁.qd];exact hz₀
    have h0q:(0:ℂ)∈vM 0 (A₂.qQ q₀):=Qe (A₂.qn q₀);let ψ:=(A₁.q3 pr)∘(A₁.qE^[r.val])∘(A₁.q3 p).symm
    have hψc:Qx ℂ ∞ ψ z₀ :=
     (qh A₁ r.val p pr z₀ ⟨hz₀t,A₁.qp pr⟩).contDiffAt ((q9 A₁ r.val p pr).mem_nhds ⟨hz₀t,A₁.qp pr⟩)
    have hev:(fun u=>term r.val p q₀ u 0)=ᶠ[vP z₀]
      (fun u=>qG A₁ A₂ η pr q₀ (ψ u) 0*vN ψ u):=by
     filter_upwards[(q9 A₁ r.val p pr).mem_nhds ⟨hz₀t,A₁.qp pr⟩] with u hu;have hub:u∈vM 0 (A₁.qQ p):=by rw[←A₁.qd];exact hu.1
     exact ac r.val p pr q₀ hub h0q hu.2
    have hψ0:ψ z₀=0:=A₁.qv pr
    have hd1:Qq ℂ (fun u=>qG A₁ A₂ η pr q₀ (ψ u) 0) z₀ :=
     Qq.comp (g:=fun w=>qG A₁ A₂ η pr q₀ w 0) z₀
      ((pullCanFull_holo₁ A₁ A₂ η hη pr q₀ h0q).differentiableAt
       (vL (by rw[hψ0];exact Qe (A₁.qn pr))))
      (hψc.differentiableAt (by simp))
    have hd2:Qq ℂ (vN ψ) z₀ :=
     x1 hψc
    exact((hd1.mul hd2).congr_of_eventuallyEq hev).differentiableWithinAt
   xM:=fun p p' z₀ hz₀ hps=>by
    have h0q:(0:ℂ)∈vM 0 (A₂.qQ q₀):=Qe (A₂.qn q₀);simp only[sum_mul,XQ]
    congr 1
    refine Xk rfl fun r _=>?_
    congr 1
    set w₀:=A₁.q3 p' ((A₁.q3 p).symm z₀);set pr:=(A₁.qE^[r.val]) ((A₁.q3 p).symm z₀)
    have hsame:(A₁.qE^[r.val]) ((A₁.q3 p').symm w₀)=pr:=by
     simp[w₀,pr,(A₁.q3 p').left_inv hps]
    have hz₀t:z₀∈(A₁.q3 p).target:=by rw[A₁.qd];exact hz₀
    have hw₀t:w₀∈(A₁.q3 p').target:=(A₁.q3 p').map_source hps
    have hd1:Qq ℂ ((A₁.q3 p')∘(A₁.q3 p).symm) z₀ :=
     ((qh A₁ 0 p p' z₀ ⟨hz₀t,hps⟩).contDiffAt ((q9 A₁ 0 p p').mem_nhds ⟨hz₀t,hps⟩)).differentiableAt
      (by simp)
    have a5:(A₁.qE^[r.val]) ((A₁.q3 p').symm w₀)∈(A₁.q3 pr).source:=by
     rw[hsame];exact A₁.qp pr
    have hd2:Qq ℂ ((A₁.q3 pr)∘(A₁.qE^[r.val])∘(A₁.q3 p').symm) w₀ :=
     ((qh A₁ r.val p' pr w₀ ⟨hw₀t,a5⟩).contDiffAt ((q9 A₁ r.val p' pr).mem_nhds ⟨hw₀t,a5⟩)).differentiableAt
      (by simp)
    have hev:(((A₁.q3 pr)∘(A₁.qE^[r.val])∘(A₁.q3 p').symm) ∘((A₁.q3 p')∘(A₁.q3 p).symm))=ᶠ[vP z₀]
      ((A₁.q3 pr)∘(A₁.qE^[r.val])∘(A₁.q3 p).symm):=by
     filter_upwards[(q9 A₁ 0 p p').mem_nhds ⟨hz₀t,hps⟩] with u hu;simp only[QR];rw[(A₁.q3 p').left_inv (by simpa using hu.2)]
    have hch:=deriv_comp z₀ hd2 hd1;rw[hev.deriv_eq] at hch;dsimp only[term];simp only[hsame,Z0];have hch':vN (A₁.q3 pr∘(A₁.qE^[r.val])∘(A₁.q3 p).symm) z₀ =vN (A₁.q3 pr∘(A₁.qE^[r.val])∘(A₁.q3 p').symm) w₀ *vN (A₁.q3 p'∘(A₁.q3 p).symm) z₀:=hch
    change qG A₁ A₂ η pr q₀ 0 0 *
      vN (A₁.q3 pr∘(A₁.qE^[r.val])∘(A₁.q3 p).symm) z₀ =
     (qG A₁ A₂ η pr q₀ 0 0 *vN (A₁.q3 pr∘(A₁.qE^[r.val])∘(A₁.q3 p').symm) w₀) *vN (A₁.q3 p'∘(A₁.q3 p).symm) z₀
    rw[hch',XQ]}
 have a0:∀ χ:ℕ,qs (O χ) χ:=by
  intro χ p p' z₀ hz₀ hps;have h0q:(0:ℂ)∈vM 0 (A₂.qQ q₀):=Qe (A₂.qn q₀);simp only[O,Z0,qN];rw[XQ,sum_mul,mul_left_comm (I^χ) (1/4:ℂ),mul_sum (s:=Zs) (a:=I^χ)]
  congr 1
  set w₀:=A₁.q3 p' (A₁.qE ((A₁.q3 p).symm z₀))
  have ab:w₀∈vM 0 (A₁.qQ p'):=by
   rw[←A₁.qd];exact(A₁.q3 p').map_source hps
  have hstep:∀ r:Fin 4,term r.val p' q₀ w₀ 0*vN ((A₁.q3 p')∘A₁.qE∘(A₁.q3 p).symm) z₀ =
     term ((r.val+1) % 4) p q₀ z₀ 0:=by
   intro r;rw[a2 (r.val+1) p q₀ hz₀ h0q];set pr:=(A₁.qE^[r.val+1]) ((A₁.q3 p).symm z₀)
   have hsame:(A₁.qE^[r.val]) ((A₁.q3 p').symm w₀)=pr:=by
    simp only[w₀,pr,(A₁.q3 p').left_inv hps,iterate_succ_apply]
   have hz₀t:z₀∈(A₁.q3 p).target:=by rw[A₁.qd];exact hz₀
   have hw₀t:w₀∈(A₁.q3 p').target:=(A₁.q3 p').map_source hps
   have hd1:Qq ℂ ((A₁.q3 p')∘A₁.qE∘(A₁.q3 p).symm) z₀ :=
    ((qh A₁ 1 p p' z₀ ⟨hz₀t,hps⟩).contDiffAt
     ((q9 A₁ 1 p p').mem_nhds ⟨hz₀t,hps⟩)).differentiableAt (by simp)
   have a5:(A₁.qE^[r.val]) ((A₁.q3 p').symm w₀)∈(A₁.q3 pr).source:=by
    rw[hsame];exact A₁.qp pr
   have hd2:Qq ℂ ((A₁.q3 pr)∘(A₁.qE^[r.val])∘(A₁.q3 p').symm) w₀ :=
    ((qh A₁ r.val p' pr w₀ ⟨hw₀t,a5⟩).contDiffAt ((q9 A₁ r.val p' pr).mem_nhds ⟨hw₀t,a5⟩)).differentiableAt
     (by simp)
   have hev:(((A₁.q3 pr)∘(A₁.qE^[r.val])∘(A₁.q3 p').symm) ∘((A₁.q3 p')∘A₁.qE∘(A₁.q3 p).symm))=ᶠ[vP z₀]
     ((A₁.q3 pr)∘(A₁.qE^[r.val+1])∘(A₁.q3 p).symm):=by
    filter_upwards[(q9 A₁ 1 p p').mem_nhds ⟨hz₀t,hps⟩] with u hu;simp only[QR,iterate_succ_apply];rw[(A₁.q3 p').left_inv (by simpa using hu.2)]
   have hch:=deriv_comp z₀ hd2 hd1;rw[hev.deriv_eq] at hch;have hch':vN (A₁.q3 pr∘(A₁.qE^[r.val+1])∘(A₁.q3 p).symm) z₀ =vN (A₁.q3 pr∘(A₁.qE^[r.val])∘(A₁.q3 p').symm) w₀ *vN (A₁.q3 p'∘A₁.qE∘(A₁.q3 p).symm) z₀:=hch;dsimp only[term];simp only[hsame]
   change(qG A₁ A₂ η pr q₀ 0 0 *vN (A₁.q3 pr∘(A₁.qE^[r.val])∘(A₁.q3 p').symm) w₀) *vN (A₁.q3 p'∘A₁.qE∘(A₁.q3 p).symm) z₀ =qG A₁ A₂ η pr q₀ 0 0 *vN (A₁.q3 pr∘(A₁.qE^[r.val+1])∘(A₁.q3 p).symm) z₀
   rw[hch',XQ]
  refine Finset.sum_bij (fun (r:Fin 4) _ =>
    (⟨(r.val+1) % 4,Nat.mod_lt _ (by norm_num)⟩:Fin 4))
   (fun _ _=>Xl _) ?_ ?_ ?_
  ·
   intro r₁ _ r₂ _ h
   have hv:(r₁.val+1) % 4=(r₂.val+1) % 4:=Xa Fin.val h;exact Fin.ext (by have:=r₁.isLt;have:=r₂.isLt;omega)
  ·
   intro s _
   refine⟨⟨(s.val+3) % 4,Nat.mod_lt _ (by norm_num)⟩,Xl _,
    Fin.ext (by change((s.val+3) % 4+1) % 4=s.val;have:=s.isLt;omega)⟩
  ·
   intro r _
   dsimp only;rw[XQ,hstep r,←XQ (I^χ),←pow_add,←qN (3*r.val*χ),← qN (χ+3*((r.val+1) % 4)*χ)]
   congr 2;have:=r.isLt
   rcases(show r.val=0∨r.val=1∨r.val=2∨r.val=3 by omega) with
    hr|hr|hr|hr<;>rw[hr]<;>omega
 let Y (χ:ℕ):qm A₂ 1 :=
  {
   coeff:=fun q z₁ =>
    (1/4:ℂ)*∑ r:Fin 4,I^(3*r.val*χ)*term r.val p₁ q 0 z₁
   zo:=fun q=>by
    refine Qr.const_mul (Qr.fun_sum fun r _=>?_) _
    refine Qr.const_mul ?_ _
    simp only[term,qG];exact(pullCanFull_holo₂ A₁ A₂ η hη _ q).mul_const _ |>.mul_const _
   xM:=fun q q' z₁ hz₁ hqs=>by
    simp only[sum_mul,XQ,Z0]
    congr 1
    refine Xk rfl fun r _=>?_
    congr 1
    simp only[term];set pr:=(A₁.qE^[r.val]) ((A₁.q3 p₁).symm 0);set w₁:=A₂.q3 q' ((A₂.q3 q).symm z₁)
    have hw₁b:w₁∈vM 0 (A₂.qQ q'):=by
     rw[←A₂.qd];exact(A₂.q3 q').map_source hqs
    have heq₂:(A₂.qE^[0]) ((A₂.q3 q).symm z₁)=(A₂.q3 q').symm w₁:=by
     simp[w₁,(A₂.q3 q').left_inv hqs]
    have htr:=xL A₁ A₂ η pr pr q q' 0 (Qe (A₁.qn pr)) hz₁ (Qe (A₁.qn pr)) hw₁b rfl heq₂
    have hd1:vN ((A₁.q3 pr)∘(A₁.qE^[(0:Fin 4).val])∘(A₁.q3 pr).symm) 0=1:=by
     have h0t:(0:ℂ)∈(A₁.q3 pr).target:=by
      rw[A₁.qd];exact Qe (A₁.qn pr)
     have he1:((A₁.q3 pr)∘(A₁.qE^[(0:Fin 4).val])∘(A₁.q3 pr).symm)=ᶠ[vP (0:ℂ)] id:=by
      filter_upwards[(A₁.q3 pr).open_target.mem_nhds h0t] with v hv;exact(A₁.q3 pr).right_inv hv
     rw[he1.deriv_eq];simp
    have a8:qG A₁ A₂ η pr q 0 z₁ =qG A₁ A₂ η pr q' 0 w₁ *
       vN ((A₂.q3 q')∘(A₂.q3 q).symm) z₁:=by
     rw[htr,hd1,XX];rfl
    rw[a8];ring}
 have D:∀ χ:Fin 4,qs (Y χ.val) (4-χ.val):=by
  intro χ q q' z₁ hz₁ hqs;simp only[Y,Z0,qN];rw[XQ,sum_mul,mul_left_comm (I^(4-χ.val)) (1/4:ℂ),mul_sum (s:=Zs) (a:=I^(4-χ.val))]
  congr 1
  set w₁:=A₂.q3 q' (A₂.qE ((A₂.q3 q).symm z₁))
  have hw₁b:w₁∈vM 0 (A₂.qQ q'):=by
   rw[←A₂.qd];exact(A₂.q3 q').map_source hqs
  have ar:∀ r:Fin 4,term ((r.val+1) % 4) p₁ q' 0 w₁ *
     vN ((A₂.q3 q')∘A₂.qE∘(A₂.q3 q).symm) z₁ =
    term r.val p₁ q 0 z₁:=by
   intro r;rw[a2 (r.val+1) p₁ q' (Qe (A₁.qn p₁)) hw₁b];set pr:=(A₁.qE^[r.val]) ((A₁.q3 p₁).symm 0);set J:=(A₁.qE^[r.val+1]) ((A₁.q3 p₁).symm 0)
   have hpr0:(A₁.q3 pr).symm 0=pr:=by
    rw[←A₁.qv pr,(A₁.q3 pr).left_inv (A₁.qp pr)]
   have ag:(A₁.q3 J).symm 0=J:=by
    rw[←A₁.qv J,(A₁.q3 J).left_inv (A₁.qp J)]
   have heq₁:(A₁.qE^[(1:Fin 4).val]) ((A₁.q3 pr).symm 0)=(A₁.q3 J).symm 0:=by
    rw[hpr0,ag];simp[pr,J,QS]
   have heq₂:(A₂.qE^[(1:Fin 4).val]) ((A₂.q3 q).symm z₁)=(A₂.q3 q').symm w₁:=by
    simp[w₁,(A₂.q3 q').left_inv hqs]
   have htr:=xL A₁ A₂ η pr J q q' 1 (Qe (A₁.qn pr)) hz₁ (Qe (A₁.qn J)) hw₁b heq₁ heq₂
   have ae:(0:ℂ)∈(A₁.q3 p₁).target:=by
    rw[A₁.qd];exact Qe (A₁.qn p₁)
   have hd1:Qq ℂ ((A₁.q3 pr)∘(A₁.qE^[r.val])∘(A₁.q3 p₁).symm) 0 :=
    ((qh A₁ r.val p₁ pr 0 ⟨ae,A₁.qp pr⟩).contDiffAt ((q9 A₁ r.val p₁ pr).mem_nhds
      ⟨ae,A₁.qp pr⟩)).differentiableAt (by simp)
   have ao:(0:ℂ)∈(A₁.q3 pr).target:=by
    rw[A₁.qd];exact Qe (A₁.qn pr)
   have ah:A₁.qE ((A₁.q3 pr).symm 0)∈(A₁.q3 J).source:=by
    have h1:A₁.qE ((A₁.q3 pr).symm 0)=(A₁.q3 J).symm 0:=heq₁;rw[h1,ag];exact A₁.qp J
   have hd2:Qq ℂ ((A₁.q3 J)∘A₁.qE∘(A₁.q3 pr).symm) 0 :=
    ((qh A₁ 1 pr J 0 ⟨ao,ah⟩).contDiffAt ((q9 A₁ 1 pr J).mem_nhds ⟨ao,ah⟩)).differentiableAt
     (by simp)
   have hev:(((A₁.q3 J)∘A₁.qE∘(A₁.q3 pr).symm) ∘((A₁.q3 pr)∘(A₁.qE^[r.val])∘(A₁.q3 p₁).symm))=ᶠ[vP (0:ℂ)]
     ((A₁.q3 J)∘(A₁.qE^[r.val+1])∘(A₁.q3 p₁).symm):=by
    filter_upwards[(q9 A₁ r.val p₁ pr).mem_nhds ⟨ae,A₁.qp pr⟩] with u hu;simp only[QR,QS];rw[(A₁.q3 pr).left_inv (by simpa using hu.2)]
   have a6:((A₁.q3 pr)∘(A₁.qE^[r.val])∘(A₁.q3 p₁).symm) 0=0 :=
    A₁.qv pr
   have hch':vN ((A₁.q3 J)∘(A₁.qE^[r.val+1])∘(A₁.q3 p₁).symm) 0 =vN ((A₁.q3 J)∘A₁.qE∘(A₁.q3 pr).symm) 0 *
      vN ((A₁.q3 pr)∘(A₁.qE^[r.val])∘(A₁.q3 p₁).symm) 0:=by
    have h0:=deriv_comp (0:ℂ) (h₂:=(A₁.q3 J)∘A₁.qE∘(A₁.q3 pr).symm)
     (by rwa[a6]) hd1
    rwa[hev.deriv_eq,a6] at h0
   dsimp only[term];have a8:qG A₁ A₂ η pr q 0 z₁ =qG A₁ A₂ η J q' 0 w₁ *vN ((A₁.q3 J)∘A₁.qE∘(A₁.q3 pr).symm) 0 *vN ((A₂.q3 q')∘A₂.qE∘(A₂.q3 q).symm) z₁:=htr
   change qG A₁ A₂ η J q' 0 w₁ *vN ((A₁.q3 J)∘(A₁.qE^[r.val+1])∘(A₁.q3 p₁).symm) 0 *
     vN ((A₂.q3 q')∘A₂.qE∘(A₂.q3 q).symm) z₁ =
    qG A₁ A₂ η pr q 0 z₁ *vN ((A₁.q3 pr)∘(A₁.qE^[r.val])∘(A₁.q3 p₁).symm) 0
   rw[a8,hch'];ring
  refine Finset.sum_bij (fun (r:Fin 4) _ =>
    (⟨(r.val+3) % 4,Nat.mod_lt _ (by norm_num)⟩:Fin 4))
   (fun _ _=>Xl _) ?_ ?_ ?_
  ·
   intro r₁ _ r₂ _ h
   have hv:(r₁.val+3) % 4=(r₂.val+3) % 4:=Xa Fin.val h;exact Fin.ext (by have:=r₁.isLt;have:=r₂.isLt;omega)
  ·
   intro s _
   refine⟨⟨(s.val+1) % 4,Nat.mod_lt _ (by norm_num)⟩,Xl _,
    Fin.ext (by change((s.val+1) % 4+3) % 4=s.val;have:=s.isLt;omega)⟩
  ·
   intro r _
   dsimp only;set s:Fin 4:=⟨(r.val+3) % 4,Nat.mod_lt _ (by norm_num)⟩
   have ax:(s.val+1) % 4=r.val:=by
    change((r.val+3) % 4+1) % 4=r.val;have:=r.isLt;omega
   have hd:=ar s;rw[ax] at hd;rw[XQ,hd,←XQ (I^(4-χ.val)),←pow_add,←qN (3*r.val*χ.val),←qN (4-χ.val+3*s.val*χ.val)]
   congr 1
   have h1:=r.isLt;have h2:=χ.isLt;dsimp only[s]
   rcases(show r.val=0∨r.val=1∨r.val=2∨r.val=3 by omega) with
    hr|hr|hr|hr <;>
    rcases(show χ.val=0∨χ.val=1∨χ.val=2∨χ.val=3 by omega) with
     hc|hc|hc|hc<;>rw[hr,hc]
 have hsum:∑ χ:Fin 4,(O χ.val).coeff p₁ 0=xA A₁ A₂ η p₁ q₀ 0 0:=by
  have aw:∀ r:Fin 4,
    ∑ χ:Fin 4,I^(3*r.val*χ.val)=if r=0 then 4 else 0:=by
   have hI2:I^2=-1:=I_sq;have hI3:I^3=-I:=by rw[Z1,hI2];ring
   intro r;rw[Xh]
   rcases(show r=0∨r=1∨r=2∨r=3 by fin_cases r<;>simp) with
    rfl|rfl|rfl|rfl
   · simp;norm_num
   ·
    have hne:(1:Fin 4)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
    rw[Za hne];change I^(3*1*0)+I^(3*1*1) +I^(3*1*2)+I^(3*1*3)=0;rw[←qN (3*1*2),←qN (3*1*3)];norm_num[hI2,hI3]
   ·
    have hne:(2:Fin 4)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
    rw[Za hne];change I^(3*2*0)+I^(3*2*1) +I^(3*2*2)+I^(3*2*3)=0;rw[←qN (3*2*1),←qN (3*2*2),← qN (3*2*3)];norm_num[hI2]
   ·
    have hne:(3:Fin 4)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
    rw[Za hne];change I^(3*3*0)+I^(3*3*1) +I^(3*3*2)+I^(3*3*3)=0;rw[←qN (3*3*1),←qN (3*3*2),← qN (3*3*3)];norm_num[hI2,hI3]
  simp only[O,←mul_sum];rw[Finset.sum_comm]
  have al:∑ r:Fin 4,∑ χ:Fin 4,I^(3*r.val*χ.val)*term r.val p₁ q₀ 0 0 =
    4*term 0 p₁ q₀ 0 0:=by
   have:∀ r:Fin 4,∑ χ:Fin 4,I^(3*r.val*χ.val)*term r.val p₁ q₀ 0 0 =
     (if r=0 then (4:ℂ) else 0)*term r.val p₁ q₀ 0 0:=fun r=>by
    rw[←sum_mul,aw r]
   simp[this]
  rw[al,←XQ];have h4:(1/4:ℂ)*4=1:=by norm_num
  rw[h4,XW,a7 p₁ q₀ (Qe (A₁.qn p₁)) (Qe (A₂.qn q₀)),zQ A₁ A₂ η p₁ q₀ (Qe (qX A₁ qf.out p₁)) (Qe (A₂.qn q₀))]
 have aq:∀ χ:Fin 4,(O χ.val).coeff p₁ 0=0:=by
  intro χ;have hsame:(O χ.val).coeff p₁ 0=(Y χ.val).coeff q₀ 0:=rfl
  fin_cases χ
  ·
   rw[hsame]
   have he:qs (Y 0) 0:=by
    intro a b z hz hq;simpa using D 0 a b z hz hq
   exact a3 0 (by simp) (Y 0) he
  · exact ai (O 1) (a0 1)
  · rw[hsame];exact a3 2 (by simp) (Y 2) (D 2)
  · rw[hsame];exact a3 1 (by simp) (Y 3) (D 3)
 have b0:xA A₁ A₂ η p₁ q₀ 0 0=0:=by
  rw[←hsum];simp[aq]
 set e:=qb A₁ qf.out A₂ (p₁,q₀);set x₀:=j3 A₁ A₂ (p₁,q₀);ext v;have an:x₀∈e.source:=xa A₁ qf.out A₂ (p₁,q₀);have ak:e x₀=0:=zH A₁ qf.out A₂ (p₁,q₀);have hsymm0:e.symm 0=x₀:=zL A₁ qf.out A₂ (p₁,q₀);let u:Fin 2→qj:=fun i=>vO q8 q8 e x₀ (v i);let o:Fin 2→QG q8 x₀:=fun k =>hsymm0▸vO q8 q8 e.symm 0 (qt k)
 have aj:η x₀ o=0:=by
  have:xA A₁ A₂ η p₁ q₀ 0 0=0:=b0
  have hz0:(fun i:Fin 2=>if i=0 then (0:ℂ) else 0)=(0:qj):=by
   ext i;simp
  change η (e.symm (fun i=>if i=0 then 0 else 0)) _=0 at this
  rw[hz0] at this
  revert this
  generalize e.symm 0=y at hsymm0 ⊢
  subst hsymm0;exact id
 have am:∀ i:Fin 2,v i=u i 0•o 0+u i 1•o 1:=by
  intro i;have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
  have hu_eq:u i=u i 0•qt 0+u i 1•qt 1:=by
   ext l;fin_cases l<;>simp[qt,h10]
  have hinv:=qY A₁ A₂ (p₁,q₀) an (v i)
  change(vO q8 q8 e.symm (e x₀)) (u i)=v i at hinv
  have hlin:(vO q8 q8 e.symm 0) (u i) =u i 0•(vO q8 q8 e.symm 0) (qt 0) +
    u i 1•(vO q8 q8 e.symm 0) (qt 1):=by
   let L:=vO q8 q8 e.symm 0;exact(Xa L hu_eq).trans ((L.map_add _ _).trans (congr_arg₂ (· + ·) (L.map_smul (u i 0) (qt 0)) (L.map_smul (u i 1) (qt 1))))
  rw[←hinv];revert hlin
  rw[ak];clear hinv aj
  generalize e.symm 0=y at hsymm0 ⊢
  subst hsymm0;intro hlin;exact hlin
 have hfn:v=![u 0 0•o 0+u 0 1•o 1,u 1 0•o 0+u 1 1•o 1]:=by
  ext i;fin_cases i<;>simp[←am]
 have az:(![o 0,o 1]:Fin 2→_)=o:=by ext i;fin_cases i<;>rfl
 have ad:(0:Fin 2)≠1:=fun h=>by have:=Xa Fin.val h;norm_num at this
 have ay:η x₀ ![o 1,o 0]=-η x₀ o:=by
  have:=(η x₀).map_swap o ad
  have hsw:o∘Equiv.swap (0:Fin 2) 1=![o 1,o 0]:=by
   ext i;fin_cases i<;>rfl
  rwa[hsw] at this
 have af:=(η x₀).map_update_add ![0,u 1 0•o 0+u 1 1•o 1] 0 (u 0 0•o 0) (u 0 1•o 1);have a9:=(η x₀).map_update_add ![u 0 0•o 0,0] 1 (u 1 0•o 0) (u 1 1•o 1);have aa:=(η x₀).map_update_add ![u 0 1•o 1,0] 1 (u 1 0•o 0) (u 1 1•o 1)
 have hupd:∀(a b c:QG q8 x₀),update (![a,b]:Fin 2→_) 0 c=![c,b] ∧
   update (![a,b]:Fin 2→_) 1 c=![a,c]:=fun a b c =>
  ⟨by ext i;fin_cases i<;>simp,by ext i;fin_cases i<;>simp⟩
 simp only[hupd] at af a9 aa
 have a1:∀(c₁ c₂:ℂ) (w:QG q8 x₀),η x₀ ![c₁•w,c₂•w]=0:=by
  intro c₁ c₂ w;have hs1:=(η x₀).map_update_smul ![w,c₂•w] 0 c₁ w;have hs2:=(η x₀).map_update_smul ![w,w] 1 c₂ w;simp only[hupd,Xc] at hs1 hs2;rw[hs1,hs2,(η x₀).map_eq_zero_of_eq ![w,w] (i:=0) (j:=1) rfl ad]
  simp
 have au:η x₀ ![u 0 0•o 0,u 1 1•o 1]=0:=by
  have hs1:=(η x₀).map_update_smul ![o 0,u 1 1•o 1] 0 (u 0 0) (o 0);have hs2:=(η x₀).map_update_smul ![o 0,o 1] 1 (u 1 1) (o 1);simp only[hupd,Xc] at hs1 hs2;rw[hs1,hs2,az,aj,ZO,ZO]
 have av:η x₀ ![u 0 1•o 1,u 1 0•o 0]=0:=by
  have hs1:=(η x₀).map_update_smul ![o 1,u 1 0•o 0] 0 (u 0 1) (o 1);have hs2:=(η x₀).map_update_smul ![o 1,o 0] 1 (u 1 0) (o 0);simp only[hupd,Xc] at hs1 hs2;rw[hs1,hs2,ay,aj,neg_zero,ZO,ZO]
 simp only[AlternatingMap.zero_apply];rw[hfn,af,a9,aa,a1,a1,au,av]
 simp
end CanonicalAndPluri
section Pluricanonical
variable {C₁ C₂:Type} [QD C₁] [QD C₂] [T2Space C₁]
variable (A₁:qi C₁) (A₂:qi C₂) [qf:Fact (x2 A₁)]
private def qP (d:ℕ) :
  QI ℂ (fun _:Fin d × Fin 2=>qj) ℂ where
 toFun v:=∏ j:Fin d,(v (j,0) 0*v (j,1) 1-v (j,0) 1*v (j,1) 0)
 map_update_add':=by
  intro inst v idx x y;have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
  have hsplit (u:qj) :(∏ j:Fin d,(@update _ _ inst v idx u (j,0) 0 *
      @update _ _ inst v idx u (j,1) 1 -
     @update _ _ inst v idx u (j,0) 1 *@update _ _ inst v idx u (j,1) 0)) =
    (∏ j∈Zs.erase idx.1,(v (j,0) 0*v (j,1) 1-v (j,0) 1*v (j,1) 0)) *(if idx.2=0 then u 0*v (idx.1,1) 1-u 1*v (idx.1,1) 0
      else v (idx.1,0) 0*u 1-v (idx.1,0) 1*u 0):=by
   rw[←Finset.prod_erase_mul _ _ (Xl idx.1)]
   congr 1
   ·
    refine Xj rfl fun j hj=>?_
    have hne:∀ b:Fin 2,(j,b)≠idx:=fun b h =>Finset.ne_of_mem_erase hj (Xa Prod.fst h);rw[QP (hne 0),QP (hne 1)]
   ·
    rcases idx with⟨j₀,b₀⟩
    rcases(show b₀=0∨b₀=1 by fin_cases b₀<;>simp) with rfl|rfl
    ·
     have hne:(j₀,(1:Fin 2))≠(j₀,0):=fun h=>h10 (Xa Prod.snd h)
     dsimp only;rw[Z9 rfl,QQ,QP hne]
    ·
     have hne:(j₀,(0:Fin 2))≠(j₀,1):=fun h=>h10 (Xa Prod.snd h).symm
     dsimp only;rw[Za h10,QQ,QP hne]
  rw[hsplit (x+y),hsplit x,hsplit y,←mul_add]
  congr 1
  by_cases hb:idx.2=0<;>simp[hb]<;>ring
 map_update_smul':=by
  intro inst v idx c x;have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
  simp only[Xc]
  have hsplit (u:qj) :(∏ j:Fin d,(@update _ _ inst v idx u (j,0) 0 *
      @update _ _ inst v idx u (j,1) 1 -
     @update _ _ inst v idx u (j,0) 1 *@update _ _ inst v idx u (j,1) 0)) =
    (∏ j∈Zs.erase idx.1,(v (j,0) 0*v (j,1) 1-v (j,0) 1*v (j,1) 0)) *(if idx.2=0 then u 0*v (idx.1,1) 1-u 1*v (idx.1,1) 0
      else v (idx.1,0) 0*u 1-v (idx.1,0) 1*u 0):=by
   rw[←Finset.prod_erase_mul _ _ (Xl idx.1)]
   congr 1
   ·
    refine Xj rfl fun j hj=>?_
    have hne:∀ b:Fin 2,(j,b)≠idx:=fun b h =>Finset.ne_of_mem_erase hj (Xa Prod.fst h);rw[QP (hne 0),QP (hne 1)]
   ·
    rcases idx with⟨j₀,b₀⟩
    rcases(show b₀=0∨b₀=1 by fin_cases b₀<;>simp) with rfl|rfl
    ·
     have hne:(j₀,(1:Fin 2))≠(j₀,0):=fun h=>h10 (Xa Prod.snd h)
     dsimp only;rw[Z9 rfl,QQ,QP hne]
    ·
     have hne:(j₀,(0:Fin 2))≠(j₀,1):=fun h=>h10 (Xa Prod.snd h).symm
     dsimp only;rw[Za h10,QQ,QP hne]
  rw[hsplit (c•x),hsplit x]
  by_cases hb:idx.2=0<;>simp[hb]<;>ring
private lemma k7 (d:ℕ) (j:Fin d) (v:Fin d × Fin 2→qj)
  (hv:v (j,0)=v (j,1)):qP d v=0 :=
 Finset.prod_eq_zero (Xl j) (by rw[hv];ring)
private lemma jg (d:ℕ) :
  qP d (fun p=>qt p.2)=1:=by
 have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 simp only[qP,QI.coe_mk]
 refine Finset.prod_eq_one fun j _=>?_
 simp[qt,h10,h10.symm]
private lemma j1 (d:ℕ) (d₀ d₁:ℂ) (v:Fin d × Fin 2→qj) :qP d (fun p l=>if l=0 then d₀*v p 0 else d₁*v p 1) =
   d₀^d*d₁^d*qP d v:=by
 have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 simp only[qP,QI.coe_mk,↓reduceIte,h10]
 have hfac:∀ j:Fin d,d₀*v (j,0) 0*(d₁*v (j,1) 1)-d₁*v (j,0) 1*(d₀*v (j,1) 0) =
    (d₀*d₁)*(v (j,0) 0*v (j,1) 1-v (j,0) 1*v (j,1) 0):=fun _=>by ring
 simp_rw [hfac,Zu,Zt,card_univ,Zx]
private lemma zq (d:ℕ) (M:QI ℂ (fun _:Fin d × Fin 2=>qj) ℂ) (a0:∀(j:Fin d) (v:Fin d × Fin 2→qj),v (j,0)=v (j,1)→M v=0) (v:Fin d × Fin 2→qj) :
  M v=M (fun p=>qt p.2)*qP d v:=by
 have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 have hv:v=fun p=>∑ k:Fin 2,v p k•qt k:=by
  ext p l;simp only[Xn,vU,Xc,Fin.sum_univ_two,qt]
  fin_cases l<;>simp[h10,h10.symm]
 conv_lhs=>rw[hv]
 rw[M.map_sum_finset]
 have ab:∀ f:Fin d × Fin 2→Fin 2,M (fun p=>v p (f p)•qt (f p)) =
    if ∀ j:Fin d,f (j,0)≠f (j,1) then
     (∏ j:Fin d,if f (j,0)=0 then v (j,0) 0*v (j,1) 1
      else -(v (j,0) 1*v (j,1) 0))*M (fun p=>qt p.2)
    else 0:=by
  intro f;rw[M.map_smul_univ];simp only[Xc]
  by_cases hall:∀ j:Fin d,f (j,0)≠f (j,1)
  ·
   rw[Z9 hall]
   have hsign:∀ S:Finset (Fin d),M (fun p=>if p.1∈S then qt (f p) else qt p.2) =
      (∏ j∈S,if f (j,0)=0 then (1:ℂ) else -1)*M (fun p=>qt p.2):=by
    intro S
    induction S using Zw with
    | empty=>simp
    | insert j S a3 ih =>
     rw[prod_insert a3,XQ,←ih]
     set g:Fin d × Fin 2→qj :=
      fun p=>if p.1∈S then qt (f p) else qt p.2
     have a4:=hall j
     have a6:(f (j,0)=0∧f (j,1)=1)∨(f (j,0)=1∧f (j,1)=0):=by
      rcases Fin.eq_zero_or_eq_succ (f (j,0)) with h0|⟨u,hu⟩ <;>rcases Fin.eq_zero_or_eq_succ (f (j,1)) with h1|⟨w,hw⟩
      · exact absurd (h0.trans h1.symm) a4
      · rw[Fin.eq_zero w] at hw;exact ZC ⟨h0,hw⟩
      · rw[Fin.eq_zero u] at hu;exact ZD ⟨hu,h1⟩
      ·
       rw[Fin.eq_zero u] at hu;rw[Fin.eq_zero w] at hw
       exact absurd (hu.trans hw.symm) a4
     rcases a6 with⟨ha0,hb1⟩|⟨ha1,hb0⟩
     ·
      rw[ha0];simp only[↓reduceIte,XW]
      congr 1;funext ⟨j',i'⟩
      by_cases J:j'=j
      ·
       rw[J]
       rcases(show i'=0∨i'=1 by fin_cases i'<;>simp) with rfl|rfl
       · simp[g,a3,ha0]
       · simp[g,a3,hb1]
      · simp[g,mem_insert,J]
     ·
      rw[ha1];simp only[h10,↓reduceIte,neg_one_mul]
      let o:(j,(0:Fin 2))≠(j,1):=fun h=>h10 (Xa Prod.snd h).symm;let a1:=update (update g (j,0) (qt 1)) (j,1) (qt 0)
      have hlhs:(fun p:Fin d × Fin 2 =>
        if p.1∈insert j S then qt (f p) else qt p.2)=a1:=by
       funext ⟨j',i'⟩
       by_cases J:j'=j
       ·
        rw[J]
        rcases(show i'=0∨i'=1 by fin_cases i'<;>simp) with rfl|rfl
        ·
         dsimp only[a1]
         rw[Z9 (Finset.mem_insert_self j S),ha1,QP o,QQ]
        ·
         dsimp only[a1]
         rw[Z9 (Finset.mem_insert_self j S),hb0,QQ]
       ·
        have hne0:(j',i')≠(j,0):=fun h=>J (Xa Prod.fst h)
        have a5:(j',i')≠(j,1):=fun h=>J (Xa Prod.fst h);dsimp only[a1,g];rw[QP a5,QP hne0]
        by_cases hS:j'∈S<;>simp[J,hS]
      rw[hlhs];let Y:=update (update g (j,0) (qt 0+qt 1)) (j,1) (qt 0+qt 1)
      have h0:M Y=0:=a0 j Y (by
       simp only[Y,QP o,QQ])
      have h00:M (update (update g (j,0) (qt 0))
        (j,1) (qt 0))=0 :=
       a0 j _ (by simp only[QP o,QQ])
      have ad:M (update (update g (j,0) (qt 1))
        (j,1) (qt 1))=0 :=
       a0 j _ (by simp only[QP o,QQ])
      have ac:update (update g (j,0) (qt 0))
        (j,1) (qt 1)=g:=by
       funext ⟨j',i'⟩
       by_cases J:j'=j
       ·
        rw[J]
        rcases(show i'=0∨i'=1 by fin_cases i'<;>simp) with rfl|rfl
        · rw[QP o,QQ];simp[g,a3]
        · rw[QQ];simp[g,a3]
       ·
        have hne0:(j',i')≠(j,0):=fun h=>J (Xa Prod.fst h)
        have a5:(j',i')≠(j,1):=fun h=>J (Xa Prod.fst h);rw[QP a5,QP hne0]
      have a7:M Y =M (update (update g (j,0) (qt 0+qt 1))
         (j,1) (qt 0)) +
        M (update (update g (j,0) (qt 0+qt 1))
         (j,1) (qt 1)) :=
       M.map_update_add _ (j,1) (qt 0) (qt 1)
      have D:∀ x y:qj,update (update g (j,0) x) (j,1) y =
        update (update g (j,1) y) (j,0) x :=
       fun x y=>Function.update_comm o x y g
      have a9:M (update (update g (j,0) (qt 0+qt 1))
         (j,1) (qt 0))=0+M a1:=by
       rw[D,M.map_update_add,←D,←D,h00]
      have aa:M (update (update g (j,0) (qt 0+qt 1))
         (j,1) (qt 1))=M g+0:=by
       rw[D,M.map_update_add,←D,←D,ac,ad]
      rw[h0,a9,aa,ZN,ZM] at a7;exact XU a7.symm
   have a2:=hsign Zs;simp only[Xl,↓reduceIte] at a2;rw[a2,←XQ]
   congr 1
   have O:(∏ i:Fin d × Fin 2,v i (f i)) =
     ∏ j:Fin d,v (j,0) (f (j,0))*v (j,1) (f (j,1)):=by
    rw[Fintype.prod_prod_type];exact Xj rfl fun j _=>Fin.prod_univ_two _
   rw[O,←Zu]
   refine Xj rfl fun j _=>?_
   have a8:=hall j;rcases Fin.eq_zero_or_eq_succ (f (j,0)) with h0|⟨u,hu⟩ <;>rcases Fin.eq_zero_or_eq_succ (f (j,1)) with h1|⟨w,hw⟩
   · exact absurd (h0.trans h1.symm) a8
   · rw[Fin.eq_zero w] at hw;simp[h0,hw]
   · rw[Fin.eq_zero u] at hu;simp[hu,h1,h10]
   ·
    rw[Fin.eq_zero u] at hu;rw[Fin.eq_zero w] at hw
    exact absurd (hu.trans hw.symm) a8
  ·
   rw[Za hall]
   push Not at hall;rcases hall with⟨j,hj⟩;rw[a0 j _ (by rw[hj]),ZO]
 simp_rw [ab,←Finset.sum_filter]
 rw[←sum_mul,XP _ (M _)]
 congr 1
 simp only[qP,QI.coe_mk]
 have hsub:∀ j:Fin d,v (j,0) 0*v (j,1) 1-v (j,0) 1*v (j,1) 0 =
    ∑ b:Fin 2,if b=0 then v (j,0) 0*v (j,1) 1 else -(v (j,0) 1*v (j,1) 0) :=
  fun j=>by simp[Fin.sum_univ_two,h10];ring
 simp_rw [hsub]
 rw[Fintype.prod_sum]
 refine Finset.sum_bij (fun (f:Fin d × Fin 2→Fin 2) _ (j:Fin d)=>f (j,0)) (fun _ _=>Xl _) ?_ ?_ (fun _ _=>rfl)
 ·
  intro f₁ h₁ f₂ h₂ heq
  have hf1:=(Xm.mp h₁).2;have hf2:=(Xm.mp h₂).2
  refine funext fun ⟨j,i⟩=>?_
  have hj0:f₁ (j,0)=f₂ (j,0):=Xb heq j;rcases(show i=0∨i=1 by fin_cases i<;>simp) with rfl|rfl
  · exact hj0
  ·
   have n1:=hf1 j;have n2:=hf2 j
   rw[hj0] at n1
   have h2eq:∀ x y z:Fin 2,x≠y→x≠z→y=z:=by
    intro x y z hxy ae;fin_cases x<;>fin_cases y<;>fin_cases z <;>first|rfl|exact absurd rfl hxy|exact absurd rfl ae
   exact h2eq _ _ _ n1 n2
 ·
  intro g _
  refine⟨fun p=>if p.2=0 then g p.1 else 1-g p.1,Xm.mpr ⟨Xl _,fun j=>?_⟩,
   by ext j;simp⟩
  simp only[↓reduceIte,h10];rcases Fin.eq_zero_or_eq_succ (g j) with h0|⟨j0,hj0⟩
  · rw[h0];exact h10.symm
  · rw[Fin.eq_zero j0] at hj0;rw[hj0];exact h10
private def xy {d:ℕ}(σ₁:qm A₁ d) (σ₂:qm A₂ d) :∀ x:qy A₁ A₂,
   QI ℂ (fun _:Fin d × Fin 2=>QG q8 x) ℂ :=
 fun x =>
  let e:=qb A₁ qf.out A₂ (XG x);let w:=e x
  (σ₁.coeff (XG x).1 (w 0)*σ₂.coeff (XG x).2 (w 1)) •((qP d).compLinearMap fun _ =>(vO q8 q8 e x:QG q8 x →L[ℂ] qj).toLinearMap)
private lemma zF {d:ℕ} (σ₁:qm A₁ d) (hσ₁:qs σ₁ 0) (σ₂:qm A₂ d) (hσ₂:qs σ₂ 0) (a:C₁ × C₂) {z:qj}(hz:z∈(qb A₁ qf.out A₂ a).target) (v:Fin d × Fin 2→qj) :xy A₁ A₂ σ₁ σ₂ ((qb A₁ qf.out A₂ a).symm z)
   (fun p=>vO q8 q8 (qb A₁ qf.out A₂ a).symm z (v p)) =
  σ₁.coeff a.1 (z 0)*σ₂.coeff a.2 (z 1)*qP d v:=by
 have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 set x:qy A₁ A₂:=(qb A₁ qf.out A₂ a).symm z
 have hxb:x∈(qb A₁ qf.out A₂ (XG x)).source :=
  by
    have hm:=xa A₁ qf.out A₂ (XG x)
    have heq:j3 A₁ A₂ (XG x)=x:=Quotient.out_eq x;rwa[heq] at hm
 rcases xn A₁ A₂ a (XG x) hz hxb with⟨k,h1s,h2s,hpt,hmf⟩
 change(σ₁.coeff (XG x).1 _*σ₂.coeff (XG x).2 _) *qP d (fun p=>(vO q8 q8 (qb A₁ qf.out A₂ (XG x)) x) ((vO q8 q8 (qb A₁ qf.out A₂ a).symm z) (v p)))=_
 have hfun:(fun p:Fin d × Fin 2 =>(vO q8 q8 (qb A₁ qf.out A₂ (XG x)) x)
    ((vO q8 q8 (qb A₁ qf.out A₂ a).symm z) (v p))) =
   fun p l =>
    if l=0 then
     vN ((A₁.q3 (XG x).1)∘(A₁.qE^[k.val])∘(A₁.q3 a.1).symm) (z 0)*v p 0
    else
     vN ((A₂.q3 (XG x).2)∘(A₂.qE^[k.val])∘(A₂.q3 a.2).symm)
      (z 1)*v p 1 :=
  funext fun p=>funext fun l=>Xb (hmf (v p)) l
 rw[hfun,j1]
 have hw0:qb A₁ qf.out A₂ (XG x) x 0 =
   A₁.q3 (XG x).1 ((A₁.qE^[k.val]) ((A₁.q3 a.1).symm (z 0))):=by
  simpa using Xb hpt 0
 have hw1:qb A₁ qf.out A₂ (XG x) x 1 =
   A₂.q3 (XG x).2 ((A₂.qE^[k.val]) ((A₂.q3 a.2).symm (z 1))):=by
  simpa[h10] using Xb hpt 1
 rw[hw0,hw1]
 have hz0b:z 0∈vM 0 (A₁.qQ a.1) :=
  Qd (xu A₁ qf.out a.1) hz.1
 have e₁:=xW hσ₁ k.val a.1 (XG x).1 (z 0) hz0b h1s;have e₂:=xW hσ₂ k.val a.2 (XG x).2 (z 1) hz.2 h2s;simp only[ZO,pow_zero,XW] at e₁ e₂
 linear_combination (σ₂.coeff (XG x).2 (A₂.q3 (XG x).2 ((A₂.qE^[k.val]) ((A₂.q3 a.2).symm (z 1)))) *vN (A₂.q3 (XG x).2∘(A₂.qE^[k.val])∘(A₂.q3 a.2).symm) (z 1)^d *
   qP d v)*e₁ +
  (σ₁.coeff a.1 (z 0)*qP d v)*e₂
private lemma jv {d:ℕ} (σ₁:qm A₁ d) (hσ₁:qs σ₁ 0) (σ₂:qm A₂ d) (hσ₂:qs σ₂ 0) :(∀(x:qy A₁ A₂) (j:Fin d) (v:Fin d × Fin 2→QG q8 x),
   v (j,0)=v (j,1)→xy A₁ A₂ σ₁ σ₂ x v=0) ∧
  (∀ e∈atlas qj (qy A₁ A₂),∀ x∈e.source,∀ v:Fin d × Fin 2→qj,Qq ℂ (fun z=>xy A₁ A₂ σ₁ σ₂ (e.symm z)
      (fun p=>vO q8 q8 e.symm z (v p))) (e x)):=by
 refine⟨fun x j v hv=>?_,fun e he x hx v=>?_⟩
 ·
  dsimp only[xy]
  let o:Fin d × Fin 2→qj :=
   fun p=>vO q8 q8 (qb A₁ qf.out A₂ (XG x)) x (v p)
  have D:qP d o=0 :=
   k7 d j o (by dsimp only[o];rw[hv])
  change(_*_)*qP d o=0
  rw[D,ZO]
 ·
  rcases he with⟨a,rfl⟩
  have hzt:=(qb A₁ qf.out A₂ a).map_source hx
  have heq:(fun z=>xy A₁ A₂ σ₁ σ₂ ((qb A₁ qf.out A₂ a).symm z) (fun p=>vO q8 q8 (qb A₁ qf.out A₂ a).symm z (v p)))=ᶠ[vP
     (qb A₁ qf.out A₂ a x)]
    (fun z:qj=>σ₁.coeff a.1 (z 0)*σ₂.coeff a.2 (z 1)*qP d v):=by
   filter_upwards[(qb A₁ qf.out A₂ a).open_target.mem_nhds hzt] with u hu;exact zF A₁ A₂ σ₁ hσ₁ σ₂ hσ₂ a hu v
  have hz0b:qb A₁ qf.out A₂ a x 0∈vM 0 (A₁.qQ a.1) :=
   Qd (xu A₁ qf.out a.1) hzt.1
  have hd1:Qq ℂ (fun u:qj=>σ₁.coeff a.1 (u 0)) _ :=
   Qq.comp (g:=σ₁.coeff a.1) _
    ((σ₁.zo a.1).differentiableAt (vL hz0b))
    (differentiableAt_pi.mp Xx 0)
  have hd2:Qq ℂ (fun u:qj=>σ₂.coeff a.2 (u 1)) _ :=
   Qq.comp (g:=σ₂.coeff a.2) _
    ((σ₂.zo a.2).differentiableAt (vL hzt.2))
    (differentiableAt_pi.mp Xx 1)
  exact((hd1.mul hd2).mul_const _).congr_of_eventuallyEq heq
private lemma jx (d M₁ M₂:ℕ) (D:C₁) (o:C₂) (af:∀ σ:qm A₁ d,
   (∀ a<M₁,QT a (σ.coeff D) 0=0)→∀ p,σ.coeff p 0=0)
  (b2:∀ σ:qm A₂ d,(∀ b<M₂,QT b (σ.coeff o) 0=0)→∀ q,σ.coeff q 0=0)
  (W:Submodule ℂ (∀ x:qy A₁ A₂,QI ℂ (fun _:Fin d × Fin 2=>QG q8 x) ℂ))
  (hW:∀ s∈W,(∀(x:qy A₁ A₂) (j:Fin d)
    (v:Fin d × Fin 2→QG q8 x),v (j,0)=v (j,1)→s x v=0) ∧
   (∀ e∈atlas qj (qy A₁ A₂),∀ x∈e.source,∀ v:Fin d × Fin 2→qj,Qq ℂ (fun z=>s (e.symm z) (fun p=>vO q8 q8 e.symm z (v p))) (e x))) :
  QK ℂ W:=by
 let J (s:∀ x:qy A₁ A₂,QI ℂ (fun _:Fin d × Fin 2=>QG q8 x) ℂ)
   (p:C₁) (q:C₂) (z₀ z₁:ℂ):ℂ :=
  let e:=qb A₁ qf.out A₂ (p,q);let z:qj:=fun i=>if i=0 then z₀ else z₁
  s (e.symm z) (fun bi=>vO q8 q8 e.symm z (qt bi.2))
 let a6 (s:∀ x:qy A₁ A₂,QI ℂ (fun _:Fin d × Fin 2=>QG q8 x) ℂ)
   (p:C₁) (q:C₂) (z₀ z₁:ℂ):ℂ :=
  let a:C₁:=(A₁.q3 p).symm z₀
  J s a q 0 z₁*(vN ((A₁.q3 a)∘(A₁.q3 p).symm) z₀)^d
 have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
 have a1:∀ s∈W,∀(p:C₁) (q:C₂) {z₀ z₁:ℂ},z₀∈vM 0 (xe A₁ qf.out p)→z₁∈vM 0 (A₂.qQ q) →Qq ℂ (fun u:qj=>J s p q (u 0) (u 1))
    (fun i=>if i=0 then z₀ else z₁):=by
  intro s hs p q z₀ z₁ hz₀ hz₁;set e:=qb A₁ qf.out A₂ (p,q);set z:qj:=fun i=>if i=0 then z₀ else z₁
  have hzt:z∈e.target:=⟨by simpa[z] using hz₀,by simpa[z,h10] using hz₁⟩;have hd:=(hW s hs).2 e ⟨(p,q),rfl⟩ (e.symm z) (e.map_target hzt) (fun pr=>qt pr.2);rw[e.right_inv hzt] at hd
  have hfn:(fun u:qj=>J s p q (u 0) (u 1)) =(fun u:qj=>s (e.symm u)
     (fun pr=>vO q8 q8 e.symm u (qt pr.2))):=by
   ext u
   have hu:(fun i:Fin 2=>if i=0 then u 0 else u 1)=u:=by
    ext i;fin_cases i<;>simp[h10]
   dsimp only[J];change s (e.symm (fun i=>if i=0 then u 0 else u 1)) _=_
   rw[hu]
  rwa[hfn]
 have ab:∀ s∈W,∀(p p':C₁) (q q':C₂) {z₀ z₁ w₀ w₁:ℂ},z₀∈vM 0 (xe A₁ qf.out p)→z₁∈vM 0 (A₂.qQ q) →w₀∈vM 0 (xe A₁ qf.out p')→w₁∈vM 0 (A₂.qQ q') →(A₁.q3 p).symm z₀=(A₁.q3 p').symm w₀ →(A₂.q3 q).symm z₁=(A₂.q3 q').symm w₁ →J s p q z₀ z₁=J s p' q' w₀ w₁ *(vN ((A₁.q3 p')∘(A₁.q3 p).symm) z₀)^d *
    (vN ((A₂.q3 q')∘(A₂.q3 q).symm) z₁)^d:=by
  intro s hs p p' q q' z₀ z₁ w₀ w₁ hz₀ hz₁ hw₀ hw₁ heq₁ heq₂;set e:=qb A₁ qf.out A₂ (p,q);set e':=qb A₁ qf.out A₂ (p',q');set z:qj:=fun i=>if i=0 then z₀ else z₁
  set w:qj:=fun i=>if i=0 then w₀ else w₁
  have hzt:z∈e.target:=⟨by simpa[z] using hz₀,by simpa[z,h10] using hz₁⟩;have hwt:w∈e'.target:=⟨by simpa[w] using hw₀,by simpa[w,h10] using hw₁⟩
  have hpteq:e.symm z=e'.symm w:=by
   simp only[e,e',xQ,z,w,↓reduceIte,h10,heq₁,heq₂]
  have hze':e.symm z∈e'.source:=by rw[hpteq];exact e'.map_target hwt
  rcases xn A₁ A₂ (p,q) (p',q') hzt hze' with
   ⟨k',h1s,_,hpt',hmf⟩
  have hweq:e' (e.symm z)=w:=by rw[hpteq,e'.right_inv hwt]
  have hk0:k'=0:=by
   have hc0:A₁.q3 p' ((A₁.qE^[k'.val]) ((A₁.q3 p).symm z₀))=w₀:=by
    simpa[z,w] using Xb (hpt'.symm.trans hweq) 0
   have h1eq:(A₁.qE^[k'.val]) ((A₁.q3 p).symm z₀)=(A₁.q3 p).symm z₀:=by
    have b7:=Xa (A₁.q3 p').symm hc0;have h1s':(A₁.qE^[k'.val]) ((A₁.q3 p).symm z₀)∈(A₁.q3 p').source:=h1s;rw[(A₁.q3 p').left_inv h1s'] at b7;exact b7.trans heq₁.symm
   exact qf.out _ k' h1eq
  rw[hk0] at h1s hpt' hmf
  let M:QI ℂ (fun _:Fin d × Fin 2=>qj) ℂ :=
   (s (e'.symm w)).compLinearMap fun _ =>
    (vO q8 q8 e'.symm w:qj →L[ℂ] QG q8 (e'.symm w))
     |>.toLinearMap
  have ak:∀(j:Fin d) (v:Fin d × Fin 2→qj),v (j,0)=v (j,1)→M v=0 :=
   fun j v hv=>(hW s hs).1 (e'.symm w) j _ (by simp[hv])
  set d₀:=vN ((A₁.q3 p')∘(A₁.q3 p).symm) z₀;set d₁:=vN ((A₂.q3 q')∘(A₂.q3 q).symm) z₁
  have hlhs:J s p q z₀ z₁ =
    M (fun pr l=>if l=0 then d₀*qt pr.2 0 else d₁*qt pr.2 1):=by
   have b3:∀ pr:Fin d × Fin 2,hpteq▸vO q8 q8 e.symm z (qt pr.2) =vO q8 q8 e'.symm w
      (fun l=>if l=0 then d₀*qt pr.2 0 else d₁*qt pr.2 1):=by
    intro pr;have hinv:=qY A₁ A₂ (p',q') hze' (vO q8 q8 e.symm z (qt pr.2))
    have bp:(vO q8 q8 (qb A₁ qf.out A₂ (p',q')) (e.symm z)) ((vO q8 q8 e.symm z) (qt pr.2)) =
      (fun l=>if l=0 then d₀*qt pr.2 0 else d₁*qt pr.2 1):=by
     have h0:=hmf (qt pr.2);have hz0:z 0=z₀:=rfl;have hz1:z 1=z₁:=Za h10
     refine funext fun l=>?_;have hl:=Xb h0 l
     fin_cases l
     · simpa[hz0,d₀] using hl
     · simpa[h10,hz1,d₁] using hl
    rw[bp] at hinv;change vO q8 q8 e'.symm (e' (e.symm z)) _=_ at hinv;rw[←hinv]
    revert hweq
    generalize e.symm z=y at hpteq ⊢;subst hpteq;intro hweq;rw[hweq]
   change s (e.symm z) _=s (e'.symm w) _
   revert b3
   generalize e.symm z=y at hpteq ⊢;subst hpteq;intro b3;congr 1;exact funext b3
  rw[hlhs,zq d M ak,j1,jg,XX];change J s p' q' w₀ w₁*(d₀^d*d₁^d)=_;ring
 have a5:∀ s∈W,∀(p:C₁) (q:C₂) {z₀ z₁:ℂ},z₀∈vM 0 (xe A₁ qf.out p)→z₁∈vM 0 (A₂.qQ q) →
   a6 s p q z₀ z₁=J s p q z₀ z₁:=by
  intro s hs p q z₀ z₁ hz₀ hz₁;set a:=(A₁.q3 p).symm z₀
  have ha:(A₁.q3 p).symm z₀=(A₁.q3 a).symm 0:=by
   rw[←A₁.qv a,(A₁.q3 a).left_inv (A₁.qp a)]
  have htr:=ab s hs p a q q hz₀ hz₁ (Qe (qX A₁ qf.out a)) hz₁ ha rfl
  have hd2:vN ((A₂.q3 q)∘(A₂.q3 q).symm) z₁=1:=by
   have hz₁t:z₁∈(A₂.q3 q).target:=by rw[A₂.qd];exact hz₁
   have hev:((A₂.q3 q)∘(A₂.q3 q).symm)=ᶠ[vP z₁] id:=by
    filter_upwards[(A₂.q3 q).open_target.mem_nhds hz₁t] with u hu;exact(A₂.q3 q).right_inv hu
   rw[hev.deriv_eq];simp
  rw[htr,hd2,XZ,XX]
 have a3:∀ s∈W,∀(p:C₁) (z₀:ℂ),z₀∈vM 0 (xe A₁ qf.out p) →
   ∃ σ:qm A₂ d,∀ q z₁,σ.coeff q z₁=J s p q z₀ z₁:=by
  intro s hs p z₀ hz₀
  refine⟨{
   coeff:=fun q z₁=>J s p q z₀ z₁
   zo:=fun q z₁ hz₁=>by
    let emb:ℂ→qj:=fun w i=>if i=0 then z₀ else w
    have hemb:Qq ℂ emb z₁:=by
     rw[differentiableAt_pi];intro i;fin_cases i
     ·
      change Qq ℂ (fun w:ℂ=>if (0:Fin 2)=0 then _ else _) _
      simp only[↓reduceIte];exact Xy _
     ·
      change Qq ℂ (fun w:ℂ=>if (1:Fin 2)=0 then _ else _) _
      simp only[h10,↓reduceIte];exact Xx
    have hcomp:=Qq.comp (g:=fun u:qj=>J s p q (u 0) (u 1)) z₁ (a1 s hs p q hz₀ hz₁) hemb
    exact(by simpa[Function.comp_def,emb,h10] using hcomp:Qq ℂ _ z₁)
     |>.differentiableWithinAt
   xM:=fun q q' z₁ hz₁ hqs=>by
    set w₁:=A₂.q3 q' ((A₂.q3 q).symm z₁)
    have hw₁b:w₁∈vM 0 (A₂.qQ q'):=by
     rw[←A₂.qd];exact(A₂.q3 q').map_source hqs
    have htr:=ab s hs p p q q' hz₀ hz₁ hz₀ hw₁b rfl ((A₂.q3 q').left_inv hqs).symm
    have hd1:vN ((A₁.q3 p)∘(A₁.q3 p).symm) z₀=1:=by
     have hz₀t:z₀∈(A₁.q3 p).target:=by
      rw[A₁.qd];exact Qd (xu A₁ qf.out p) hz₀
     have hev:((A₁.q3 p)∘(A₁.q3 p).symm)=ᶠ[vP z₀] id:=by
      filter_upwards[(A₁.q3 p).open_target.mem_nhds hz₀t] with u hu;exact(A₁.q3 p).right_inv hu
     rw[hev.deriv_eq];simp
    rw[htr,hd1,XZ,XX]},fun _ _=>rfl⟩
 have al:∀ s∈W,∀(q:C₂),
   ∃ σ:qm A₁ d,∀ p z₀,σ.coeff p z₀=a6 s p q z₀ 0:=by
  intro s hs q;have h0q:(0:ℂ)∈vM 0 (A₂.qQ q):=Qe (A₂.qn q)
  have ap:∀(p p':C₁) {z₀:ℂ},z₀∈vM 0 (A₁.qQ p) →(A₁.q3 p).symm z₀∈(A₁.q3 p').source →a6 s p q z₀ 0=a6 s p' q (A₁.q3 p' ((A₁.q3 p).symm z₀)) 0 *
     (vN ((A₁.q3 p')∘(A₁.q3 p).symm) z₀)^d:=by
   intro p p' z₀ hz₀ hps;set a:=(A₁.q3 p).symm z₀;set w₀:=A₁.q3 p' a;have hsame:(A₁.q3 p').symm w₀=a:=(A₁.q3 p').left_inv hps;have hz₀t:z₀∈(A₁.q3 p).target:=by rw[A₁.qd];exact hz₀
   have hw₀t:w₀∈(A₁.q3 p').target:=(A₁.q3 p').map_source hps
   have hd1:Qq ℂ ((A₁.q3 p')∘(A₁.q3 p).symm) z₀ :=
    ((qh A₁ 0 p p' z₀ ⟨hz₀t,hps⟩).contDiffAt
     ((q9 A₁ 0 p p').mem_nhds ⟨hz₀t,hps⟩)).differentiableAt (by simp)
   have ae:(A₁.q3 p').symm w₀∈(A₁.q3 a).source:=by
    rw[hsame];exact A₁.qp a
   have hd2:Qq ℂ ((A₁.q3 a)∘(A₁.q3 p').symm) w₀ :=
    ((qh A₁ 0 p' a w₀ ⟨hw₀t,ae⟩).contDiffAt
     ((q9 A₁ 0 p' a).mem_nhds ⟨hw₀t,ae⟩)).differentiableAt (by simp)
   have hev:(((A₁.q3 a)∘(A₁.q3 p').symm)∘((A₁.q3 p')∘(A₁.q3 p).symm))
     =ᶠ[vP z₀] ((A₁.q3 a)∘(A₁.q3 p).symm):=by
    filter_upwards[(q9 A₁ 0 p p').mem_nhds ⟨hz₀t,hps⟩] with u hu;simp only[QR];rw[(A₁.q3 p').left_inv (by simpa using hu.2)]
   have hch:=deriv_comp z₀ hd2 hd1;rw[hev.deriv_eq] at hch;have hch':vN (A₁.q3 a∘(A₁.q3 p).symm) z₀ =vN (A₁.q3 a∘(A₁.q3 p').symm) w₀ *vN (A₁.q3 p'∘(A₁.q3 p).symm) z₀:=hch;dsimp only[a6];simp only[hsame];change J s a q 0 0*vN (A₁.q3 a∘(A₁.q3 p).symm) z₀^d =(J s a q 0 0*vN (A₁.q3 a∘(A₁.q3 p').symm) w₀^d) *vN (A₁.q3 p'∘(A₁.q3 p).symm) z₀^d;rw[hch',XV,XQ]
  refine⟨{
   coeff:=fun p z₀=>a6 s p q z₀ 0
   zo:=fun p z₀ hz₀=>by
    set a:=(A₁.q3 p).symm z₀;have hz₀t:z₀∈(A₁.q3 p).target:=by rw[A₁.qd];exact hz₀
    let U:Set C₁:=(A₁.q3 a).source ∩(A₁.q3 a) ⁻¹' vM 0 (xe A₁ qf.out a);have hUo:QN U:=(A₁.q3 a).continuousOn_toFun.isOpen_inter_preimage (A₁.q3 a).open_source Qg
    have haU:a∈U:=⟨A₁.qp a,
     by simp[A₁.qv a,Qe (qX A₁ qf.out a)]⟩
    have hdom:QN ((A₁.q3 p).target∩(A₁.q3 p).symm ⁻¹' U) :=
     (A₁.q3 p).continuousOn_invFun.isOpen_inter_preimage (A₁.q3 p).open_target hUo
    let ψ:=(A₁.q3 a)∘(A₁.q3 p).symm
    have hψc:Qx ℂ ∞ ψ z₀ :=
     (qh A₁ 0 p a z₀ ⟨hz₀t,A₁.qp a⟩).contDiffAt ((q9 A₁ 0 p a).mem_nhds ⟨hz₀t,A₁.qp a⟩)
    have hev:(fun u=>a6 s p q u 0)=ᶠ[vP z₀]
      (fun u=>J s a q (ψ u) 0*(vN ψ u)^d):=by
     filter_upwards[hdom.mem_nhds ⟨hz₀t,haU⟩] with u hu;have hub:u∈vM 0 (A₁.qQ p):=by rw[←A₁.qd];exact hu.1
     rw[ap p a hub hu.2.1,a5 s hs a q hu.2.2 h0q];rfl
    have hψ0:ψ z₀=0:=A₁.qv a;let emb:ℂ→qj:=fun w i=>if i=0 then w else 0
    have hemb:Qq ℂ emb (ψ z₀):=by
     rw[differentiableAt_pi];intro i;fin_cases i
     ·
      change Qq ℂ (fun w:ℂ=>if (0:Fin 2)=0 then _ else _) _
      simp only[↓reduceIte];exact Xx
     ·
      change Qq ℂ (fun w:ℂ=>if (1:Fin 2)=0 then _ else _) _
      simp only[h10,↓reduceIte];exact Xy _
    have hψm:ψ z₀∈vM (0:ℂ) (xe A₁ qf.out a):=by
     rw[hψ0];exact Qe (qX A₁ qf.out a)
    have hpc:=a1 s hs a q hψm h0q
    have hd1:=Qq.comp (g:=fun u:qj=>J s a q (u 0) (u 1)) z₀
     (by simpa[emb] using hpc) (hemb.comp z₀ (hψc.differentiableAt (by simp)))
    have bf:Qq ℂ (fun u=>J s a q (ψ u) 0) z₀:=by
     simpa[Function.comp_def,emb,h10] using hd1
    have hd2:Qq ℂ (fun u=>(vN ψ u)^d) z₀ :=
     (x1 hψc).pow d
    exact((bf.mul hd2).congr_of_eventuallyEq hev).differentiableWithinAt
   xM:=fun p p' z₀ hz₀ hps=>ap p p' hz₀ hps},fun _ _=>rfl⟩
 have a2:∀(n:ℕ) {r:ℝ},0<r→∀{f g:ℂ→ℂ}(c:ℂ),Qr ℂ f (vM 0 r)→Qr ℂ g (vM 0 r) →QT n (fun z=>f z+g z) 0=QT n f 0+QT n g 0 ∧
   QT n (fun z=>c*f z) 0=c*QT n f 0:=by
  intro n r hr f g c hf hg
  have hfc:Qx ℂ ∞ f 0 :=
   (hf.contDiffOn (Qg)).contDiffAt (vL (Qe hr))
  have hgc:Qx ℂ ∞ g 0 :=
   (hg.contDiffOn (Qg)).contDiffAt (vL (Qe hr))
  refine⟨iteratedDeriv_add (hfc.of_le (by exact_mod_cast le_top))
    (hgc.of_le (by exact_mod_cast le_top)),
   iteratedDeriv_const_mul c (hfc.of_le (by exact_mod_cast le_top))⟩
 have Y:∀ s∈W,∀(p₀:C₁) (b:ℕ),Qr ℂ (fun z₀=>QT b (J s p₀ o z₀) 0)
    (vM 0 (xe A₁ qf.out p₀)):=by
  intro s hs p₀ b;set r₁:ℝ:=xe A₁ qf.out p₀;set r₂:ℝ:=A₂.qQ o;have hr₂:0<r₂:=A₂.qn o;let f:ℂ→ℂ→ℂ:=J s p₀ o
  have hcont:Qt (fun p:ℂ × ℂ=>f p.1 p.2)
    (vM 0 r₁ ×ˢ vM 0 r₂):=by
   intro pr hpr;let ax:ℂ × ℂ→qj:=fun q i=>if i=0 then q.1 else q.2
   have bh:Qv ax:=continuous_pi fun i=>by
    fin_cases i
    · simpa[ax] using continuous_fst
    · simpa[ax,h10] using continuous_snd
   have hfd:Qu (fun u:qj=>f (u 0) (u 1)) (ax pr):=by
    have h1:=(a1 s hs p₀ o hpr.1 hpr.2).continuousAt;simpa[ax,f,h10] using h1
   exact(by
    simpa[Function.comp_def,ax,h10] using hfd.comp bh.continuousAt :
    Qu (fun p:ℂ × ℂ=>f p.1 p.2) pr).continuousWithinAt
  have hf₁:∀ z₁∈vM (0:ℂ) r₂,
    Qr ℂ (fun z₀=>f z₀ z₁) (vM 0 r₁):=by
   intro z₁ hz₁ z₀ hz₀;let emb:ℂ→qj:=fun w i=>if i=0 then w else z₁
   have hemb:Qq ℂ emb z₀:=differentiableAt_pi.mpr fun i=>by
    fin_cases i
    · simp[emb]
    · simp[emb,h10]
   have hd:=(a1 s hs p₀ o hz₀ hz₁).comp z₀ hemb
   exact(by
    simpa[Function.comp_def,emb,f,h10] using hd :
    Qq ℂ (fun u=>f u z₁) z₀).differentiableWithinAt
  have hf₂:∀ z₀∈vM (0:ℂ) r₁,
    Qr ℂ (fun z₁=>f z₀ z₁) (vM 0 r₂):=by
   intro z₀ hz₀ z₁ hz₁;let emb:ℂ→qj:=fun w i=>if i=0 then z₀ else w
   have hemb:Qq ℂ emb z₁:=differentiableAt_pi.mpr fun i=>by
    fin_cases i
    · simp[emb]
    · simp[emb,h10]
   have hd:=(a1 s hs p₀ o hz₀ hz₁).comp z₁ hemb
   exact(by
    simpa[Function.comp_def,emb,f,h10] using hd :
    Qq ℂ (f z₀) z₁).differentiableWithinAt
  set R:ℝ:=r₂/2;have hR:0<R:=XS hr₂;have ay:R<r₂:=ZT hr₂;let Rnn:NNReal:=⟨R,hR.le⟩;have be:(0:NNReal)<Rnn:=hR
  have b1:∀ z₀∈vM (0:ℂ) r₁,QT b (f z₀) 0 =(b.factorial:ℂ)*(2*↑Real.pi*I)⁻¹ *∫ O in(0:ℝ)..(2*Real.pi),vN (XN 0 R) O *
        ((1/XN 0 R O)^b*(XN 0 R O)⁻¹*f z₀ (XN 0 R O)):=by
   intro z₀ hz₀;have hp:=((hf₂ z₀ hz₀).mono (closedBall_subset_ball ay)).hasFPowerSeriesOnBall be
   have h1:QT b (f z₀) 0 =
     (b.factorial:ℂ)*cauchyPowerSeries (f z₀) 0 R b (fun _=>1) :=
    ((hp.factorial_smul (1:ℂ) b).symm).trans (Q5 _ _)
   rw[h1,cauchyPowerSeries_apply];simp only[circleIntegral,ZK,Xc,XQ]
  intro z₀ hz₀;have bd:‖z₀‖<r₁:=by simpa using hz₀
  set δ:ℝ:=(r₁-‖z₀‖)/4 with hδ_def;have hδ:0<δ:=by linarith
  have an:Qi z₀ (3*δ)⊆vM 0 r₁:=by
   intro u hu;rw[Qh,Z6];have hdu:‖u-z₀‖≤3*δ:=by simpa[X6] using hu
   calc
    ‖u‖=‖(u-z₀)+z₀‖:=by ring_nf
    _≤‖u-z₀‖+‖z₀‖:=norm_add_le _ _
    _<r₁:=by linarith
  have b4:IsCompact (Qi z₀ (3*δ) ×ˢ sphere (0:ℂ) R) :=
   (Qm z₀ (3*δ)).prod (isCompact_sphere 0 R)
  have b8:Qi z₀ (3*δ) ×ˢ sphere (0:ℂ) R ⊆
    vM 0 r₁ ×ˢ vM 0 r₂ :=
   Set.prod_mono an (Metric.sphere_subset_closedBall.trans (closedBall_subset_ball ay))
  have hKne:(Qi z₀ (3*δ) ×ˢ sphere (0:ℂ) R).Nonempty :=
   ⟨(z₀,XN 0 R 0),mem_closedBall_self (by positivity),
    circleMap_mem_sphere 0 hR.le 0⟩
  rcases b4.exists_isMaxOn hKne (continuous_norm.comp_continuousOn (hcont.mono b8)) with
   ⟨pmax,_,hmax⟩
  set M:ℝ:=‖f pmax.1 pmax.2‖
  have hM:∀ u∈Qi z₀ (3*δ),∀ w∈sphere (0:ℂ) R,‖f u w‖≤M :=
   fun u hu w hw=>isMaxOn_iff.mp hmax (u,w) ⟨hu,hw⟩
  let K:ℂ→ℝ→ℂ:=fun z O =>vN (XN 0 R) O *((1/XN 0 R O)^b*(XN 0 R O)⁻¹*f z (XN 0 R O));let K':ℂ→ℝ→ℂ:=fun z O =>vN (XN 0 R) O *((1/XN 0 R O)^b*(XN 0 R O)⁻¹ *vN (fun u=>f u (XN 0 R O)) z)
  have ad:∀ O:ℝ,XN 0 R O∈sphere (0:ℂ) R :=
   fun O=>circleMap_mem_sphere 0 hR.le O
  have a9:∀ O:ℝ,XN 0 R O∈vM (0:ℂ) r₂:=fun O =>(Metric.sphere_subset_closedBall.trans (closedBall_subset_ball ay)) (ad O);have aa:∀ O:ℝ,‖XN 0 R O‖=R:=fun O=>by simpa using ad O
  have a7:∀ z∈vM (0:ℂ) r₁,Qv (K z):=fun z hz=>by
   have hd:Qv (vN (XN 0 R)):=by
    have:vN (XN 0 R)=fun O=>XN 0 R O*I :=
     funext fun O=>deriv_circleMap 0 R O
    rw[this];exact(continuous_circleMap 0 R).mul Xu
   have hne:∀ O:ℝ,XN 0 R O≠0:=fun O h0=>by
    have:=aa O;rw[h0,Zq] at this;linarith
   have bo:Qv (fun O:ℝ=>f z (XN 0 R O)) :=
    hcont.comp_continuous (Xu.prodMk (continuous_circleMap 0 R)) fun O=>⟨hz,a9 O⟩
   exact hd.mul (((Xu.div (continuous_circleMap 0 R) hne).pow b).mul (Qv.inv₀ (continuous_circleMap 0 R) hne) |>.mul bo)
  have am:∀ O:ℝ,∀ z∈vM z₀ δ,Qz (fun u=>K u O) (K' z O) z:=by
   intro O z hz
   have hzb:z∈vM (0:ℂ) r₁ :=
    an (ball_subset_closedBall (Qd (by linarith) hz))
   have bm:Qq ℂ (fun u=>f u (XN 0 R O)) z :=
    (hf₁ _ (a9 O)).differentiableAt (vL hzb)
   simpa only[K,K',XQ] using (((bm.hasDerivAt.const_mul (XN 0 R O)⁻¹).const_mul ((1/XN 0 R O)^b)).const_mul (vN (XN 0 R) O))
  set B:ℝ:=R*((1/R)^b*R⁻¹*(M/δ))
  have aj:∀ O:ℝ,∀ z∈vM z₀ δ,‖K' z O‖≤B:=by
   intro O z hz;have hdz:‖z-z₀‖<δ:=by simpa[X6] using hz
   have ao:Qi z δ⊆Qi z₀ (3*δ):=by
    intro u hu;rw[Qj,X6] at hu ⊢
    calc
     ‖u-z₀‖=‖(u-z)+(z-z₀)‖:=by ring_nf
     _≤‖u-z‖+‖z-z₀‖:=norm_add_le _ _
     _≤3*δ:=by linarith
   have bk:‖vN (fun u=>f u (XN 0 R O)) z‖≤M/δ :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ ((hf₁ _ (a9 O)).diffContOnCl_ball (ao.trans an)) fun u hu=>hM u (ao (Metric.sphere_subset_closedBall hu)) _ (ad O)
   have bn:‖vN (XN 0 R) O‖=R:=by
    rw[deriv_circleMap,Zl,norm_I,XX,aa]
   simp only[K',Zl,bn,Zn,Zm,Zp,norm_inv,aa,B];gcongr
  let μ:=MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) (2*Real.pi))
  have ar:MeasureTheory.AEStronglyMeasurable (K' z₀) μ:=by
   let a8:ℕ→ℂ:=fun n=>(((δ/2)/((n:ℝ)+1):ℝ):ℂ)
   have hseq:∀ n:ℕ,Qv (fun O=>(a8 n)⁻¹*(K (z₀+a8 n) O-K z₀ O)):=by
    intro n
    have hlt:(δ/2)/((n:ℝ)+1)<δ:=by
     have h1:(1:ℝ)≤(n:ℝ)+1:=by linarith[Nat.cast_nonneg (α:=ℝ) n]
     calc
      (δ/2)/((n:ℝ)+1)
       ≤ (δ/2)/1:=XO (by positivity) ZX h1
      _<δ:=by linarith
    have hmem:z₀+a8 n∈vM 0 r₁:=an (Qj.mpr (by
     rw[X6,add_sub_cancel_left]
     simp only[a8,norm_real,ZE (by
      positivity :
      0≤(δ/2)/((n:ℝ)+1))]
     linarith))
    exact Xu.mul ((a7 _ hmem).sub (a7 z₀ hz₀))
   have bb:∀ O:ℝ,vR (fun n:ℕ=>(a8 n)⁻¹*(K (z₀+a8 n) O-K z₀ O))
     atTop (vP (K' z₀ O)):=by
    intro O;have h0:=(am O z₀ (Qe hδ)).tendsto_slope_zero
    have hstep:vR a8 atTop (vQ 0 {(0:ℂ)}ᶜ):=by
     rw[tendsto_nhdsWithin_iff]
     refine⟨?_,ZH fun n=>?_⟩
     ·
      have hr:vR (fun n:ℕ=>(δ/2)/((n:ℝ)+1))
        atTop (vP 0) :=
       tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa[Function.comp_def,a8] using (continuous_ofReal.tendsto 0).comp hr
     ·
      simp only[a8,Set.mem_compl_iff,Set.mem_singleton_iff,Complex.ofReal_eq_zero]
      exact ZW (by positivity)
    simpa only[Function.comp_def,Xc] using h0.comp hstep
   exact aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(hseq n).aestronglyMeasurable) (ZH bb)
  have bg:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (vL (Qe hδ))
   (by
     filter_upwards[vL hz₀] with z hz
     exact(a7 z hz).aestronglyMeasurable)
   (((a7 z₀ hz₀).intervalIntegrable 0 (2*Real.pi)).1)
   ar
   (ZH fun O z hz=>aj O z hz)
   (MeasureTheory.integrableOn_const (hs:=measure_Ioc_lt_top.ne))
   (ZH fun O z hz=>am O z hz)).2
  have hev:(fun z=>QT b (f z) 0)=ᶠ[vP z₀] fun z=>((b.factorial:ℂ)*(2*↑Real.pi*I)⁻¹) *
     ∫ O,K z O ∂μ:=by
   filter_upwards[vL hz₀] with z hz;rw[b1 z hz,intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*Real.pi)]
  exact((bg.const_mul _).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
 let aq:W →ₗ[ℂ] (Fin M₁ × Fin M₂→ℂ) :=
  {
   toFun:=fun s idx =>QT idx.1
     (fun z₀=>QT idx.2 (J s.1 D o z₀) 0) 0
   map_add':=fun s₁ s₂=>by
    ext⟨a,b⟩;have hr1:=qX A₁ qf.out D;have ba:=A₂.qn o
    have b5:∀ z₀∈vM (0:ℂ) (xe A₁ qf.out D),QT b (J (s₁.1+s₂.1) D o z₀) 0 =QT b (J s₁.1 D o z₀) 0 +
       QT b (J s₂.1 D o z₀) 0:=fun z₀ hz₀=>by
     rcases a3 s₁.1 s₁.2 D z₀ hz₀ with⟨σ₁,hσ₁⟩;rcases a3 s₂.1 s₂.2 D z₀ hz₀ with⟨σ₂,hσ₂⟩
     have hf1:Qr ℂ (J s₁.1 D o z₀) (vM 0 (A₂.qQ o)) :=
      (funext (hσ₁ o))▸σ₁.zo o
     have hf2:Qr ℂ (J s₂.1 D o z₀) (vM 0 (A₂.qQ o)) :=
      (funext (hσ₂ o))▸σ₂.zo o
     exact(a2 b ba 1 hf1 hf2).1
    have hev:(fun z₀=>QT b (J (s₁.1+s₂.1) D o z₀) 0)=ᶠ[vP 0] (fun z₀=>QT b (J s₁.1 D o z₀) 0 +
       QT b (J s₂.1 D o z₀) 0):=by
     filter_upwards[vL (Qe hr1)] with z₀ hz₀;exact b5 z₀ hz₀
    change QT a.val (fun z₀=>QT b.val (J (s₁.1+s₂.1) D o z₀) 0) 0=_
    rw[hev.iteratedDeriv_eq,(a2 a hr1 1 (Y s₁.1 s₁.2 D b) (Y s₂.1 s₂.2 D b)).1];rfl
   map_smul':=fun c s=>by
    ext⟨a,b⟩;have hr1:=qX A₁ qf.out D;have ba:=A₂.qn o
    have hev:(fun z₀=>QT b (J (c•s.1) D o z₀) 0)=ᶠ[vP 0]
      (fun z₀=>c*QT b (J s.1 D o z₀) 0):=by
     filter_upwards[vL (Qe hr1)] with z₀ hz₀;rcases a3 s.1 s.2 D z₀ hz₀ with⟨σ,hσ⟩
     have hf:Qr ℂ (J s.1 D o z₀) (vM 0 (A₂.qQ o)) :=
      (funext (hσ o))▸σ.zo o
     exact(a2 b ba c hf hf).2
    simp only[RingHom.id_apply,vU,Xc];change QT a.val (fun z₀=>QT b.val (J (c•s.1) D o z₀) 0) 0=_
    rw[hev.iteratedDeriv_eq,(a2 a hr1 c (Y s.1 s.2 D b) (Y s.1 s.2 D b)).2]}
 refine QK.of_injective aq ((injective_iff_map_eq_zero aq).mpr fun s hs=>Subtype.ext ?_)
 have au:∀ b<M₂,∀ z₀∈vM (0:ℂ) (xe A₁ qf.out D),
   QT b (J s.1 D o z₀) 0=0:=by
  intro b hb z₀ hz₀
  let a0 (p:C₁) (u:ℂ):ℂ :=
   let a:C₁:=(A₁.q3 p).symm u
   QT b (J s.1 a o 0) 0*(vN ((A₁.q3 a)∘(A₁.q3 p).symm) u)^d
  have a4:∀(p:C₁) {u:ℂ},u∈vM 0 (xe A₁ qf.out p) →
    a0 p u=QT b (J s.1 p o u) 0:=by
   intro p u hu;set a:C₁:=(A₁.q3 p).symm u
   have ha:(A₁.q3 p).symm u=(A₁.q3 a).symm 0:=by
    rw[←A₁.qv a,(A₁.q3 a).left_inv (A₁.qp a)]
   set c₀:=(vN ((A₁.q3 a)∘(A₁.q3 p).symm) u)^d
   have hev:J s.1 p o u=ᶠ[vP 0] fun z₁=>c₀*J s.1 a o 0 z₁:=by
    filter_upwards[vL (Qe (A₂.qn o))] with z₁ hz₁;have htr:=ab s.1 s.2 p a o o hu hz₁ (Qe (qX A₁ qf.out a)) hz₁ ha rfl
    have hd2:vN ((A₂.q3 o)∘(A₂.q3 o).symm) z₁=1:=by
     have hz₁t:z₁∈(A₂.q3 o).target:=by rw[A₂.qd];exact hz₁
     have he2:((A₂.q3 o)∘(A₂.q3 o).symm)=ᶠ[vP z₁] id:=by
      filter_upwards[(A₂.q3 o).open_target.mem_nhds hz₁t] with v hv;exact(A₂.q3 o).right_inv hv
     rw[he2.deriv_eq];simp
    rw[htr,hd2,XZ,XX,XP]
   rcases a3 s.1 s.2 a 0 (Qe (qX A₁ qf.out a)) with⟨σ,hσ⟩
   have hf:Qr ℂ (J s.1 a o 0) (vM 0 (A₂.qQ o)) :=
    (funext (hσ o))▸σ.zo o
   rw[hev.iteratedDeriv_eq,(a2 b (A₂.qn o) c₀ hf hf).2];simp only[a0,a,c₀,XP]
  have ac:∀(p p':C₁) {u:ℂ},u∈vM 0 (A₁.qQ p) →(A₁.q3 p).symm u∈(A₁.q3 p').source →a0 p u=a0 p' (A₁.q3 p' ((A₁.q3 p).symm u)) *
     (vN ((A₁.q3 p')∘(A₁.q3 p).symm) u)^d:=by
   intro p p' u hu hps;set a:=(A₁.q3 p).symm u;set w:=A₁.q3 p' a;have hsame:(A₁.q3 p').symm w=a:=(A₁.q3 p').left_inv hps;have hut:u∈(A₁.q3 p).target:=by rw[A₁.qd];exact hu
   have hwt:w∈(A₁.q3 p').target:=(A₁.q3 p').map_source hps
   have hd1:Qq ℂ ((A₁.q3 p')∘(A₁.q3 p).symm) u :=
    ((qh A₁ 0 p p' u ⟨hut,hps⟩).contDiffAt
     ((q9 A₁ 0 p p').mem_nhds ⟨hut,hps⟩)).differentiableAt (by simp)
   have ae:(A₁.q3 p').symm w∈(A₁.q3 a).source:=by
    rw[hsame];exact A₁.qp a
   have hd2:Qq ℂ ((A₁.q3 a)∘(A₁.q3 p').symm) w :=
    ((qh A₁ 0 p' a w ⟨hwt,ae⟩).contDiffAt
     ((q9 A₁ 0 p' a).mem_nhds ⟨hwt,ae⟩)).differentiableAt (by simp)
   have hev:(((A₁.q3 a)∘(A₁.q3 p').symm)∘((A₁.q3 p')∘(A₁.q3 p).symm))
     =ᶠ[vP u] ((A₁.q3 a)∘(A₁.q3 p).symm):=by
    filter_upwards[(q9 A₁ 0 p p').mem_nhds ⟨hut,hps⟩] with v hv;simp only[QR];rw[(A₁.q3 p').left_inv (by simpa using hv.2)]
   have hch:vN (A₁.q3 a∘(A₁.q3 p).symm) u =vN (A₁.q3 a∘(A₁.q3 p').symm) w *
      vN (A₁.q3 p'∘(A₁.q3 p).symm) u:=by
    have h0:=deriv_comp u hd2 hd1;rwa[hev.deriv_eq] at h0
   dsimp only[a0];simp only[hsame]
   change QT b (J s.1 a o 0) 0 *
     vN (A₁.q3 a∘(A₁.q3 p).symm) u^d =
    (QT b (J s.1 a o 0) 0 *vN (A₁.q3 a∘(A₁.q3 p').symm) w^d) *vN (A₁.q3 p'∘(A₁.q3 p).symm) u^d
   rw[hch,XV,XQ]
  let bc:qm A₁ d :=
   {
    coeff:=a0
    zo:=fun p u hu=>by
     set a:=(A₁.q3 p).symm u;have hut:u∈(A₁.q3 p).target:=by rw[A₁.qd];exact hu
     let U:Set C₁:=(A₁.q3 a).source ∩(A₁.q3 a) ⁻¹' vM 0 (xe A₁ qf.out a);have hUo:QN U:=(A₁.q3 a).continuousOn_toFun.isOpen_inter_preimage (A₁.q3 a).open_source Qg
     have haU:a∈U:=⟨A₁.qp a,
      by simp[A₁.qv a,Qe (qX A₁ qf.out a)]⟩
     have hdom:QN ((A₁.q3 p).target∩(A₁.q3 p).symm ⁻¹' U) :=
      (A₁.q3 p).continuousOn_invFun.isOpen_inter_preimage (A₁.q3 p).open_target hUo
     let ψ:=(A₁.q3 a)∘(A₁.q3 p).symm
     have hψc:Qx ℂ ∞ ψ u :=
      (qh A₁ 0 p a u ⟨hut,A₁.qp a⟩).contDiffAt ((q9 A₁ 0 p a).mem_nhds ⟨hut,A₁.qp a⟩)
     have hev:a0 p=ᶠ[vP u]
       fun v=>QT b (J s.1 a o (ψ v)) 0*(vN ψ v)^d:=by
      filter_upwards[hdom.mem_nhds ⟨hut,haU⟩] with v hv;have hvb:v∈vM 0 (A₁.qQ p):=by rw[←A₁.qd];exact hv.1
      rw[ac p a hvb hv.2.1,a4 a hv.2.2];rfl
     have hψ0:ψ u=0:=A₁.qv a
     have hd1:Qq ℂ
       (fun v=>QT b (J s.1 a o (ψ v)) 0) u :=
      Qq.comp (g:=fun w=>QT b (J s.1 a o w) 0) u
       ((Y s.1 s.2 a b).differentiableAt (vL
        (by rw[hψ0];exact Qe (qX A₁ qf.out a))))
       (hψc.differentiableAt (by simp))
     have hd2:Qq ℂ (fun v=>(vN ψ v)^d) u :=
      (x1 hψc).pow d
     exact((hd1.mul hd2).congr_of_eventuallyEq hev).differentiableWithinAt
    xM:=fun p p' u hu hps=>ac p p' hu hps}
  have aw:∀ a<M₁,QT a (bc.coeff D) 0=0:=by
   intro a ha
   have hev:bc.coeff D=ᶠ[vP 0]
     fun u=>QT b (J s.1 D o u) 0:=by
    filter_upwards[vL (Qe (qX A₁ qf.out D))] with u hu;exact a4 D hu
   rw[hev.iteratedDeriv_eq];exact Xb hs (⟨a,ha⟩,⟨b,hb⟩)
  have av:=af bc aw;set a:=(A₁.q3 D).symm z₀;have ha0:=av a
  have hda:vN ((A₁.q3 a)∘(A₁.q3 a).symm) 0=1:=by
   have h0t:(0:ℂ)∈(A₁.q3 a).target:=by
    rw[A₁.qd];exact Qe (A₁.qn a)
   have hev:((A₁.q3 a)∘(A₁.q3 a).symm)=ᶠ[vP (0:ℂ)] id:=by
    filter_upwards[(A₁.q3 a).open_target.mem_nhds h0t] with v hv;exact(A₁.q3 a).right_inv hv
   rw[hev.deriv_eq];simp
  have az:(A₁.q3 a).symm 0=a:=by
   rw[←A₁.qv a,(A₁.q3 a).left_inv (A₁.qp a)]
  change a0 a 0=0 at ha0;simp only[a0,az,hda,XZ,XX] at ha0;rw[←a4 D hz₀];simp only[a0,a,ha0,ZP]
 have b0:∀(p:C₁) (q:C₂),J s.1 p q 0 0=0:=by
  intro p q;rcases al s.1 s.2 q with⟨σ₁,hσ₁⟩
  have ah:∀ z₀∈vM (0:ℂ) (xe A₁ qf.out D),
    σ₁.coeff D z₀=0:=by
   intro z₀ hz₀;rw[hσ₁,a5 s.1 s.2 D q hz₀ (Qe (A₂.qn q))];rcases a3 s.1 s.2 D z₀ hz₀ with⟨σ₂,hσ₂⟩
   have ai:∀ b<M₂,QT b (σ₂.coeff o) 0=0:=fun b hb=>by
    rw[funext (hσ₂ o)];exact au b hb z₀ hz₀
   simpa[hσ₂ q] using b2 σ₂ ai q
  have ag:∀ a<M₁,QT a (σ₁.coeff D) 0=0:=fun a _=>by
   have hev:σ₁.coeff D=ᶠ[vP 0] fun _=>(0:ℂ):=by
    filter_upwards[vL (Qe (qX A₁ qf.out D))] with u hu;exact ah u hu
   rw[hev.iteratedDeriv_eq,iteratedDeriv_const]
   split_ifs<;>rfl
  have hp0:=af σ₁ ag p;rw[hσ₁,a5 s.1 s.2 p q (Qe (qX A₁ qf.out p)) (Qe (A₂.qn q))] at hp0;exact hp0
 ext x v;rcases Quotient.exists_rep x with⟨⟨p,q⟩,rfl⟩;set x₀:qy A₁ A₂:=j3 A₁ A₂ (p,q);change s.1 x₀ v=0;set e:=qb A₁ qf.out A₂ (p,q);have hxs:x₀∈e.source:=xa A₁ qf.out A₂ (p,q);have hsymm0:e.symm 0=x₀:=zL A₁ qf.out A₂ (p,q);have hex0:e x₀=0:=zH A₁ qf.out A₂ (p,q)
 let M:QI ℂ (fun _:Fin d × Fin 2=>qj) ℂ :=
  (s.1 (e.symm 0)).compLinearMap fun _ =>(vO q8 q8 e.symm 0:qj →L[ℂ] QG q8 (e.symm 0)).toLinearMap
 have ak:∀(j:Fin d) (u:Fin d × Fin 2→qj),u (j,0)=u (j,1)→M u=0 :=
  fun j u hu=>(hW s.1 s.2).1 (e.symm 0) j _ (by simp[hu])
 have b9:M (fun pr=>qt pr.2)=0:=by
  have hz0:(fun i:Fin 2=>if i=0 then (0:ℂ) else 0)=(0:qj):=by ext i;simp
  have h0:s.1 (e.symm (fun i=>if i=0 then 0 else 0)) (fun pr=>vO q8 q8 e.symm (fun i=>if i=0 then 0 else 0)
     (qt pr.2))=0:=b0 p q
  rw[hz0] at h0;exact h0
 let u:Fin d × Fin 2→qj:=fun pr=>vO q8 q8 e x₀ (v pr);have bj:M u=0:=by rw[zq d M ak u,b9,ZP]
 have b6:M u=s.1 x₀ v:=by
  have hinv:∀ pr,vO q8 q8 e.symm (e x₀) (u pr)=v pr :=
   fun pr=>qY A₁ A₂ (p,q) hxs (v pr)
  change s.1 (e.symm 0) (fun pr=>vO q8 q8 e.symm 0 (u pr))=s.1 x₀ v
  revert hinv;rw[hex0]
  generalize e.symm 0=y at hsymm0 ⊢;subst hsymm0;intro hinv;congr 1;exact funext hinv
 exact b6.symm.trans bj
private lemma jU
  {d m₁ m₂:ℕ}(p₀:C₁) (q₀:C₂)
  (σ₁:Fin m₁→qm A₁ d) (hσ₁:∀ i,qs (σ₁ i) 0)
  (σ₂:Fin m₂→qm A₂ d) (hσ₂:∀ j,qs (σ₂ j) 0)
  (J:QJ ℂ (fun i:Fin m₁ =>fun z:vM (0:ℂ) (xe A₁ qf.out p₀)=>(σ₁ i).coeff p₀ z.1))
  (O:QJ ℂ (fun j:Fin m₂ =>fun w:vM (0:ℂ) (A₂.qQ q₀)=>(σ₂ j).coeff q₀ w.1))
  (W:Submodule ℂ (∀ x:qy A₁ A₂,QI ℂ (fun _:Fin d × Fin 2=>QG q8 x) ℂ))
  [hfd:QK ℂ W]
  (hmem:∀(i:Fin m₁) (j:Fin m₂),xy A₁ A₂ (σ₁ i) (σ₂ j)∈W) :
  m₁*m₂≤XI ℂ W:=by
 let a0:Fin m₁ × Fin m₂→W:=fun o =>⟨xy A₁ A₂ (σ₁ o.1) (σ₂ o.2),hmem o.1 o.2⟩
 have a1:QJ ℂ a0:=by
  rw[XJ];intro c hc;have h10:(1:Fin 2)≠0:=fun h=>by have:=Xa Fin.val h;norm_num at this
  have hpt:∀(z:vM (0:ℂ) (xe A₁ qf.out p₀)) (w:vM (0:ℂ) (A₂.qQ q₀)),∑ i:Fin m₁,∑ j:Fin m₂,
     c (i,j)*(σ₁ i).coeff p₀ z.1*(σ₂ j).coeff q₀ w.1=0:=by
   intro z w;let u:qj:=fun l=>if l=0 then z.1 else w.1
   have hu1:u 1=w.1:=Za h10
   have hut:u∈(qb A₁ qf.out A₂ (p₀,q₀)).target :=
    ⟨z.2,by change u 1∈vM 0 (A₂.qQ q₀);rw[hu1];exact w.2⟩
   set e:=qb A₁ qf.out A₂ (p₀,q₀);have h0:=Xa (fun s:W =>s.1 (e.symm u) (fun pr=>vO q8 q8 e.symm u (qt pr.2))) hc;simp only[Submodule.coe_sum,Submodule.coe_smul_of_tower,Xn,vU,FunLike.coe_sum,smul_apply,Xc,Submodule.coe_zero,vV,zero_apply,a0] at h0
   have hval:∀ o:Fin m₁ × Fin m₂,xy A₁ A₂ (σ₁ o.1) (σ₂ o.2) (e.symm u)
      (fun pr=>vO q8 q8 e.symm u (qt pr.2)) =
     (σ₁ o.1).coeff p₀ z.1*(σ₂ o.2).coeff q₀ w.1:=fun o=>by
    have hv:=zF A₁ A₂ (σ₁ o.1) (hσ₁ o.1) (σ₂ o.2) (hσ₂ o.2) (p₀,q₀) hut (fun pr=>qt pr.2);rw[jg,XX] at hv;exact hv.trans (congr_arg₂ (· * ·) rfl (Xa ((σ₂ o.2).coeff q₀) hu1))
   rw[Fintype.sum_prod_type] at h0
   refine Eq.trans ?_ h0
   exact Xk rfl fun i _=>Xk rfl fun j _=>by
    rw[hval (i,j),XQ]
  intro⟨i₀,j₀⟩
  have D:∀ w:vM (0:ℂ) (A₂.qQ q₀),
    ∑ j:Fin m₂,c (i₀,j)*(σ₂ j).coeff q₀ w.1=0:=by
   intro w
   have hfun:∑ i:Fin m₁,(∑ j:Fin m₂,c (i,j)*(σ₂ j).coeff q₀ w.1) •
     (fun z:vM (0:ℂ) (xe A₁ qf.out p₀)=>(σ₁ i).coeff p₀ z.1)=0:=by
    ext z;simp only[Xn,vU,Xc,sum_mul,vV]
    exact(Xk rfl fun i _ =>
     Xk rfl fun j _=>by ring).trans (hpt z w)
   exact XJ.mp J _ hfun i₀
  have Y:∑ j:Fin m₂,c (i₀,j) •
    (fun w:vM (0:ℂ) (A₂.qQ q₀)=>(σ₂ j).coeff q₀ w.1)=0:=by
   ext w;simpa only[Xn,vU,Xc,vV] using D w
  exact XJ.mp O _ Y j₀
 simpa[Fintype.card_prod,Zx] using a1.fintype_card_le_finrank
end Pluricanonical
private def qz {n:ℕ}(v:Fin n→ℂ):ℝ :=
 ∑ k:Fin n,‖v k‖^2
private lemma xX {n:ℕ}{v:Fin n→ℂ}(hv:v≠0) :
  0<qz v:=by
 rcases Function.ne_iff.mp hv with⟨k,hk⟩;exact Finset.sum_pos' (fun i _=>ZZ ‖v i‖) ⟨k,Xl k,sq_pos_of_pos (X2.mpr hk)⟩
private def xj {n:ℕ}(v:Fin n→ℂ) (i j:Fin n):ℂ :=
 (v i*starRingEnd ℂ (v j))/(qz v:ℂ)
private lemma zk {n:ℕ}{c:ℂ}(hc:c≠0) (v:Fin n→ℂ) :
  xj (c•v)=xj v:=by
 ext i j
 have hns:qz (c•v)=‖c‖^2*qz v:=by
  simp only[qz,vU,norm_smul,XV,mul_sum]
 have o:c*starRingEnd ℂ c=((‖c‖^2:ℝ):ℂ):=by
  rw[Complex.mul_conj,Complex.normSq_eq_norm_sq]
 have hc2:((‖c‖^2:ℝ):ℂ)≠0:=by
  exact_mod_cast QU 2 (norm_ne_zero_iff.mpr hc)
 simp only[xj,vU,Xc,map_mul,hns,ofReal_mul]
 calc
  c*v i*(starRingEnd ℂ c*starRingEnd ℂ (v j))/(↑(‖c‖^2)*↑(qz v))
   = ((c*starRingEnd ℂ c)*(v i*starRingEnd ℂ (v j))) /
     (↑(‖c‖^2)*↑(qz v)):=by ring
  _=v i*starRingEnd ℂ (v j)/↑(qz v):=by
    rw[o,mul_div_mul_left _ _ hc2]
private lemma xm {n:ℕ}{v:Fin n→ℂ}(hv:v≠0) (k:Fin n) :
  xj v k k≠0↔v k≠0:=by
 have hden:((qz v:ℝ):ℂ)≠0:=by
  exact_mod_cast ZW (xX hv)
 simp[xj,hden]
private lemma zZ {n:ℕ}{v:Fin n→ℂ}(hv:v≠0) {k:Fin n}(hk:v k≠0) (i:Fin n) :
  xj v i k/xj v k k=v i/v k:=by
 have hden:((qz v:ℝ):ℂ)≠0:=by
  exact_mod_cast ZW (xX hv)
 have o:starRingEnd ℂ (v k)≠0:=star_ne_zero.mpr hk;simp only[xj,div_div_div_cancel_right₀ hden];exact mul_div_mul_right (v i) (v k) o
private lemma jT {n:ℕ}{v w:Fin n→ℂ}(hv:v≠0) (hw:w≠0) :
  xj v=xj w↔∃ c:ℂ,c≠0∧v=c•w:=by
 constructor
 ·
  intro heq
  rcases Function.ne_iff.mp hw with⟨k,hwk⟩
  have o:v k≠0:=(xm hv k).mp (by
   rw[Xb (Xb heq k) k];exact(xm hw k).mpr hwk)
  refine⟨v k/w k,QW o hwk,funext fun i=>?_⟩
  have hr:v i/v k=w i/w k:=by
   rw[←zZ hv o i,←zZ hw hwk i,heq]
  simp only[vU,Xc];rw[(J2 o).mp hr];ring
 ·
  rintro ⟨c,hc,rfl⟩
  exact zk hc w
private lemma zg {n:ℕ} :
  Qt (xj (n:=n)) {v|v≠0}:=by
 have hns:Qv (fun v:Fin n→ℂ=>((qz v:ℝ):ℂ)) :=
  continuous_ofReal.comp (continuous_finsetSum _ fun k _=>(continuous_norm.comp (Xv k)).pow 2)
 rw[Xw];intro i;rw[Xw];intro j
 refine Qt.div ?_ hns.continuousOn fun v hv =>
  by exact_mod_cast ZW (xX hv)
 exact((Xv i).mul (Complex.continuous_conj.comp (Xv j))).continuousOn
private lemma j7 {n:ℕ}{P:(Fin n→ℂ)→Prop} (D:QM {v:Fin n→ℂ|P v}) (a0:∀(c:ℂ),c≠0→∀ v,P v→P (c•v)) :
  IsCompact (xj '' {v:Fin n→ℂ|v≠0∧P v}):=by
 let S:Set (Fin n→ℂ):={v|qz v=1}∩{v|P v}
 have o:QM S :=
  (Jb (continuous_finsetSum _ fun k _ =>(continuous_norm.comp (Xv k)).pow 2) Xu).inter D
 have Y:Bornology.IsBounded S:=by
  rw[isBounded_iff_subset_closedBall 0]
  refine⟨1,fun v hv=>?_⟩
  rw[Qj,Z6,pi_norm_le_iff_of_nonneg (by norm_num)];intro k
  have hle:‖v k‖^2≤1:=by
   rw[←hv.1];exact single_le_sum (fun i _=>ZZ ‖v i‖) (Xl k)
  nlinarith[X3 (v k)]
 have J:IsCompact S:=Metric.isCompact_of_isClosed_isBounded o Y
 have O:S⊆{v|v≠0}:=fun v hv h0=>by
  have h1:qz v=1:=hv.1;have h2:qz v=0:=by simp[qz,h0]
  linarith
 have himg:xj '' {v:Fin n→ℂ|v≠0∧P v}=xj '' S:=by
  ext M;constructor
  ·
   rintro ⟨v,⟨hv,hPv⟩,rfl⟩
   have hpos:0<qz v:=xX hv;let r:ℝ:=(vW (qz v))⁻¹
   have hr0:(r:ℂ)≠0:=by
    exact_mod_cast Zk (ZW (vX.mpr hpos))
   refine⟨(r:ℂ)•v,⟨?_,a0 (r:ℂ) hr0 v hPv⟩,zk hr0 v⟩
   change qz ((r:ℂ)•v)=1;have a1:‖r‖=r:=ZE (inv_nonneg.mpr (Real.sqrt_nonneg _))
   have hns:qz ((r:ℂ)•v)=r^2*qz v:=by
    simp only[qz,vU,norm_smul,norm_real,a1,XV,mul_sum]
   rw[hns];simp only[r,inv_pow,Real.sq_sqrt (ZV hpos),inv_mul_cancel₀ (ZW hpos)]
  ·
   rintro ⟨v,hv,rfl⟩
   exact⟨v,⟨O hv,hv.2⟩,rfl⟩
 rw[himg];exact J.image_of_continuousOn (zg.mono O)
private lemma zh (a:vS 4):a=0∨a=1∨a=2∨a=3:=by
 have hv:a.val<4:=vS.val_lt a;rcases(show a.val=0∨a.val=1∨a.val=2∨a.val=3 by omega) with h|h|h|h
 · exact ZC (by rw[←vS.natCast_zmod_val a,h];rfl)
 · exact ZD (ZC (by rw[←vS.natCast_zmod_val a,h];rfl))
 · exact ZD (ZD (ZC (by rw[←vS.natCast_zmod_val a,h];rfl)))
 · exact ZD (ZD (ZD (by rw[←vS.natCast_zmod_val a,h];rfl)))
private lemma ku {G:Type} [AddCommGroup G] [Fintype G] (h4:∀ g:G,(4:ℕ)•g=0) (H:AddSubgroup G) (ψ:H →+ vS 4) :
  ∃ Ψ:G →+ vS 4,∀ x:H,Ψ x.1=ψ x:=by
 classical
 have a4:∀ k:ℕ,∀(H:AddSubgroup G) (ψ:H →+ vS 4),Fintype.card G-Fintype.card H≤k →
   ∃ Ψ:G →+ vS 4,∀ x:H,Ψ x.1=ψ x:=by
  intro k;induction k with
  | zero =>
   intro H ψ hk
   have hcard:Fintype.card H=Fintype.card G :=
    le_antisymm (Fintype.card_subtype_le _) (by omega)
   have a0:∀ g:G,g∈H:=by
    have hsub:(Zs.filter fun g:G=>g∈H)=Zs :=
     eq_of_subset_of_card_le (Q1 _) (by
      rw[card_univ,←hcard,Fintype.card_subtype])
    intro g;have:=Finset.ext_iff.mp hsub g;simpa using this
   exact⟨{
        toFun:=fun g=>ψ ⟨g,a0 g⟩
        map_zero':=ψ.map_zero
        map_add':=fun a b=>ψ.map_add ⟨a,a0 a⟩ ⟨b,a0 b⟩},
    fun x=>rfl⟩
  | succ k ih =>
   intro H ψ hk
   by_cases hall:∀ g:G,g∈H
   ·
    exact⟨{
         toFun:=fun g=>ψ ⟨g,hall g⟩
         map_zero':=ψ.map_zero
         map_add':=fun a b=>ψ.map_add ⟨a,hall a⟩ ⟨b,hall b⟩},
     fun x=>rfl⟩
   ·
    push Not at hall
    rcases hall with⟨g,hg⟩
    have o:∀ n:ℕ,(n % 4)•g=n•g:=fun n=>by
     conv_rhs=>rw[←Nat.div_add_mod n 4]
     rw[add_nsmul,mul_nsmul,h4 g,smul_zero,ZN]
    let H':AddSubgroup G :=
     {
      carrier:={y|∃ h∈H,∃ r:vS 4,y=h+r.val•g}
      zero_mem':=⟨0,H.zero_mem,0,by simp⟩
      add_mem':=by
       rintro _ _ ⟨h₁,D,r₁,rfl⟩ ⟨h₂,J,r₂,rfl⟩
       refine⟨h₁+h₂,H.add_mem D J,r₁+r₂,?_⟩
       rw[vS.val_add,o,add_nsmul];abel
      neg_mem':=by
       rintro _ ⟨h,hh,r,rfl⟩
       refine⟨-h,H.neg_mem hh,-r,?_⟩
       have hsum:((-r).val+r.val) % 4=0:=by
        rw[←vS.val_add,neg_add_cancel];rfl
       have h0:(-r).val•g+r.val•g=0:=by
        rw[←add_nsmul,←o,hsum,zero_nsmul]
       have hneg:-(r.val•g)=(-r).val•g :=
        XU h0 |>.symm
       rw[neg_add,hneg]}
    have hle:H≤H':=fun h hh=>⟨h,hh,0,by simp⟩;have hv1:(1:vS 4).val=1:=rfl;have hv2:(2:vS 4).val=2:=rfl;have hv3:(3:vS 4).val=3:=rfl;have a6:g∈H':=⟨0,H.zero_mem,1,by rw[hv1,one_nsmul,ZN]⟩
    have hc:∃ c:vS 4,∀(r:vS 4) (hr:r.val•g∈H),
      ψ ⟨r.val•g,hr⟩=r*c:=by
     have O:¬ ((1:vS 4).val•g∈H):=by rw[hv1,one_nsmul];exact hg
     have Y:¬ ((3:vS 4).val•g∈H):=fun h3=>by
      rw[hv3] at h3
      have hge:g=-((3:ℕ)•g):=eq_neg_of_add_eq_zero_right (by
       have:(3:ℕ)•g+(1:ℕ)•g=(4:ℕ)•g:=(add_nsmul g 3 1).symm
       rw[one_nsmul,h4 g] at this;exact this)
      exact hg (hge▸H.neg_mem h3)
     by_cases h2:(2:ℕ)•g∈H
     ·
      have a1:ψ ⟨(2:ℕ)•g,h2⟩+ψ ⟨(2:ℕ)•g,h2⟩=0:=by
       rw[←ψ.map_add]
       have h0:(⟨(2:ℕ)•g,h2⟩+⟨(2:ℕ)•g,h2⟩:H)=0 :=
        Subtype.ext (by change(2:ℕ)•g+(2:ℕ)•g=0;rw[←add_nsmul,h4 g])
       rw[h0,ψ.map_zero]
      have hc2:∃ c:vS 4,2*c=ψ ⟨(2:ℕ)•g,h2⟩:=by
       set a:=ψ ⟨(2:ℕ)•g,h2⟩;rcases zh a with ha|ha|ha|ha
       · exact⟨0,by simp[ha]⟩
       ·
        exfalso;rw[ha] at a1
        have hv:=Xa vS.val a1;change 2=0 at hv;omega
       · exact⟨1,by rw[ha];norm_num⟩
       ·
        exfalso;rw[ha] at a1
        have hv:=Xa vS.val a1;change 2=0 at hv;omega
      rcases hc2 with⟨c,hc2⟩
      refine⟨c,fun r hr=>?_⟩
      rcases zh r with rfl|rfl|rfl|rfl
      · simp only[vS.val_zero,zero_nsmul,ZP];exact ψ.map_zero
      · exact absurd hr O
      · exact hc2.symm
      · exact absurd hr Y
     ·
      refine⟨0,fun r hr=>?_⟩
      rcases zh r with rfl|rfl|rfl|rfl
      · simp only[vS.val_zero,zero_nsmul,ZP];exact ψ.map_zero
      · exact absurd hr O
      · exact absurd hr h2
      · exact absurd hr Y
    rcases hc with⟨c,hc⟩
    have a3:∀(h₁ h₂:G) (D:h₁∈H) (J:h₂∈H) (r₁ r₂:vS 4),h₁+r₁.val•g=h₂+r₂.val•g →
      ψ ⟨h₁,D⟩+r₁*c=ψ ⟨h₂,J⟩+r₂*c:=by
     intro h₁ h₂ D J r₁ r₂ heq
     have a5:(r₁-r₂).val•g=h₂-h₁:=by
      have h1:((r₁-r₂).val+r₂.val)•g=r₁.val•g:=by
       rw[←o,←vS.val_add,sub_add_cancel]
      rw[add_nsmul] at h1
      exact eq_sub_of_add_eq (by
       calc
        (r₁-r₂).val•g+h₁
         = h₁+((r₁-r₂).val•g+r₂.val•g)-r₂.val•g:=by abel
        _=h₁+r₁.val•g-r₂.val•g:=by rw[h1]
        _=h₂:=by rw[heq];abel)
     have hmem:(r₁-r₂).val•g∈H:=a5▸H.sub_mem J D;have a7:=hc (r₁-r₂) hmem
     have hsub:ψ ⟨(r₁-r₂).val•g,hmem⟩=ψ ⟨h₂,J⟩-ψ ⟨h₁,D⟩:=by
      rw[←ψ.map_sub];congr 1;exact Subtype.ext a5
     rw[hsub] at a7;linear_combination -a7
    let a8:H' →+ vS 4 :=
     {
      toFun:=fun y =>
       ψ ⟨y.2.choose,y.2.choose_spec.1⟩+y.2.choose_spec.2.choose*c
      map_zero':=by
       have h0:=(0:H').2.choose_spec.2.choose_spec
       have hw:=a3 _ 0 (0:H').2.choose_spec.1 H.zero_mem
        (0:H').2.choose_spec.2.choose 0 (by simpa using h0.symm)
       simpa[show ψ ⟨0,H.zero_mem⟩=0 from ψ.map_zero] using hw
      map_add':=fun x y=>by
       have hx:=x.2.choose_spec.2.choose_spec;have hy:=y.2.choose_spec.2.choose_spec;have hxy:=(x+y).2.choose_spec.2.choose_spec;set h₁:=x.2.choose;set r₁:=x.2.choose_spec.2.choose;set h₂:=y.2.choose;set r₂:=y.2.choose_spec.2.choose;set a2:=(x+y).2.choose;set r₃:=(x+y).2.choose_spec.2.choose
       have heq:a2+r₃.val•g=(h₁+h₂)+(r₁+r₂).val•g:=by
        rw[vS.val_add,o,add_nsmul];have hval:(x+y:H').1=x.1+y.1:=rfl;rw[hxy,hx,hy] at hval;exact hval.trans (by abel)
       have hw:=a3 a2 (h₁+h₂) (x+y).2.choose_spec.1 (H.add_mem x.2.choose_spec.1 y.2.choose_spec.1) r₃ (r₁+r₂) heq
       have hadd:ψ ⟨h₁+h₂,H.add_mem x.2.choose_spec.1 y.2.choose_spec.1⟩ =
         ψ ⟨h₁,x.2.choose_spec.1⟩+ψ ⟨h₂,y.2.choose_spec.1⟩ :=
        ψ.map_add ⟨h₁,x.2.choose_spec.1⟩ ⟨h₂,y.2.choose_spec.1⟩
       rw[hadd] at hw;linear_combination hw}
    have hlt:Fintype.card H<Fintype.card H':=by
     have hss:(Zs.filter fun x:G=>x∈H) ⊂
       (Zs.filter fun x:G=>x∈H'):=by
      rw[Finset.ssubset_iff_of_subset (fun x hx =>Xm.mpr ⟨Xl _,hle (Xm.mp hx).2⟩)];exact⟨g,Xm.mpr ⟨Xl _,a6⟩,fun hm=>hg (Xm.mp hm).2⟩
     simpa[Fintype.card_subtype] using Finset.card_lt_card hss
    have a9:Fintype.card H'≤Fintype.card G:=Fintype.card_subtype_le _;rcases ih H' a8 (by omega) with⟨Ψ,hΨ⟩
    refine⟨Ψ,fun x=>(hΨ ⟨x.1,hle x.2⟩).trans ?_⟩
    let y:H':=⟨x.1,hle x.2⟩;have hy:=y.2.choose_spec.2.choose_spec
    have hw:=a3 y.2.choose x.1 y.2.choose_spec.1 x.2 y.2.choose_spec.2.choose 0
     (by simpa using hy.symm)
    change ψ ⟨y.2.choose,y.2.choose_spec.1⟩+y.2.choose_spec.2.choose*c=ψ x;simpa using hw
 exact a4 (Fintype.card G-Fintype.card H) H ψ le_rfl
private lemma j4 {ι:Type} [DecidableEq ι] (s:Finset ι) (hs:3≤s.card) (f:ι→vS 4) :
  ∃ p⊆s,p.card=2∧(∑ i∈p,f i=0∨∑ i∈p,f i=2):=by
 rcases Finset.one_lt_card.mp (by omega:1<s.card) with⟨a,ha,b,hb,hab⟩
 have hsc:1≤((s.erase a).erase b).card:=by
  rw[card_erase_of_mem (mem_erase.mpr ⟨hab.symm,hb⟩),card_erase_of_mem ha];omega
 rcases card_pos.mp (show 0<((s.erase a).erase b).card by omega) with⟨c,hc⟩;have hcb:c≠b:=(mem_erase.mp hc).1;have hca:c≠a:=(mem_erase.mp (mem_erase.mp hc).2).1;have D:c∈s:=(mem_erase.mp (mem_erase.mp hc).2).2
 have o:∀ x y:vS 4,x.val % 2=y.val % 2→x+y=0∨x+y=2:=by
  have hv0:(0:vS 4).val=0:=rfl;have hv1:(1:vS 4).val=1:=rfl;have hv2:(2:vS 4).val=2:=rfl;have hv3:(3:vS 4).val=3:=rfl;intro x y h;rcases zh x with rfl|rfl|rfl|rfl <;>rcases zh y with rfl|rfl|rfl|rfl <;>first|(left;rfl)|(right;rfl) | (exfalso;simp only[hv0,hv1,hv2,hv3] at h;omega)
 have hmk:∀ x y:ι,x∈s→y∈s→x≠y→(f x).val % 2=(f y).val % 2 →
   ∃ p⊆s,p.card=2∧(∑ i∈p,f i=0∨∑ i∈p,f i=2):=by
  intro x y hx hy hxy hmod
  refine⟨{x,y},fun z hz=>by
   simp at hz;rcases hz with rfl|rfl<;>assumption,
   Finset.card_pair hxy,?_⟩
  rw[Finset.sum_pair hxy];exact o (f x) (f y) hmod
 by_cases h1:(f a).val % 2=(f b).val % 2
 · exact hmk a b ha hb hab h1
 ·
  by_cases h2:(f a).val % 2=(f c).val % 2
  · exact hmk a c ha D hca.symm h2
  · exact hmk b c hb D hcb.symm (by omega)
private lemma vh {ι:Type} [DecidableEq ι] (s:Finset ι) (hs:7≤s.card) (f:ι→vS 4) :
  ∃ q⊆s,q.card=4∧∑ i∈q,f i=0:=by
 rcases j4 s (by omega) f with⟨p₁,D,hc₁,a5⟩;have ac:5≤(s \ p₁).card:=by rw[Finset.card_sdiff_of_subset D];omega
 rcases j4 (s \ p₁) (by omega) f with⟨p₂,a0,hc₂,a6⟩;have ab:3≤((s \ p₁) \ p₂).card:=by rw[Finset.card_sdiff_of_subset a0];omega
 rcases j4 ((s \ p₁) \ p₂) ab f with⟨O,a1,Y,a7⟩;have o:p₂⊆s:=a0.trans sdiff_subset;have J:O⊆s:=a1.trans (sdiff_subset.trans sdiff_subset);have a2:Disjoint p₁ p₂:=disjoint_left.mpr fun x a8 a9 =>(Finset.mem_sdiff.mp (a0 a9)).2 a8;have a3:Disjoint p₁ O:=disjoint_left.mpr fun x a8 aa =>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (a1 aa)).1).2 a8;have a4:Disjoint p₂ O:=disjoint_left.mpr fun x a9 aa =>(Finset.mem_sdiff.mp (a1 aa)).2 a9
 have hjoin:∀ a b:Finset ι,a⊆s→b⊆s→Disjoint a b→a.card=2→b.card=2 →∑ i∈a,f i=∑ i∈b,f i→(∑ i∈a,f i=0∨∑ i∈a,f i=2) →
   ∃ q⊆s,q.card=4∧∑ i∈q,f i=0:=by
  intro a b has hbs hd hca hcb hseq hev
  refine⟨a∪b,Finset.union_subset has hbs,
   by rw[card_union_of_disjoint hd,hca,hcb],?_⟩
  rw[Finset.sum_union hd,←hseq];rcases hev with h0|h2
  · rw[h0];rfl
  · rw[h2];rfl
 rcases a5 with h1|h1<;>rcases a6 with h2|h2<;>rcases a7 with h3|h3
 · exact hjoin p₁ p₂ D o a2 hc₁ hc₂ (h1.trans h2.symm) (ZC h1)
 · exact hjoin p₁ p₂ D o a2 hc₁ hc₂ (h1.trans h2.symm) (ZC h1)
 · exact hjoin p₁ O D J a3 hc₁ Y (h1.trans h3.symm) (ZC h1)
 · exact hjoin p₂ O o J a4 hc₂ Y (h2.trans h3.symm) (ZD h2)
 · exact hjoin p₂ O o J a4 hc₂ Y (h2.trans h3.symm) (ZC h2)
 · exact hjoin p₁ O D J a3 hc₁ Y (h1.trans h3.symm) (ZD h1)
 · exact hjoin p₁ p₂ D o a2 hc₁ hc₂ (h1.trans h2.symm) (ZD h1)
 · exact hjoin p₁ p₂ D o a2 hc₁ hc₂ (h1.trans h2.symm) (ZD h1)
private lemma jX {M:Type} [DecidableEq M] (wt:M→vS 4) :∀(d:ℕ) {ι:Type} [DecidableEq ι] (s:Finset ι) (g:ι→M),s.card=4*d→∑ i∈s,wt (g i)=0 →∃ t:Fin d→{q:Fin 4→M // ∑ r:Fin 4,wt (q r)=0},∀ m:M,(s.filter fun i=>g i=m).card =
     ∑ a:Fin d,(Zs.filter fun r:Fin 4=>(t a).1 r=m).card:=by
 intro d;induction d with
 | zero =>
  intro ι _ s g hs _;have a0:s=∅:=card_eq_zero.mp hs;exact⟨Fin.elim0,fun m=>by simp[a0]⟩
 | succ d ih =>
  intro ι _ s g hs hsum
  by_cases hd0:d=0
  ·
   subst hd0
   have e:Fin 4 ≃ s:=(Fintype.equivFinOfCardEq (by simp[Fintype.card_coe,hs])).symm
   refine⟨fun _=>⟨fun r=>g (e r).1,?_⟩,fun m=>?_⟩
   ·
    have h1:∑ r:Fin 4,wt (g (e r).1)=∑ x:s,wt (g x.1) :=
     Equiv.sum_comp e (fun x:s=>wt (g x.1))
    rw[h1,Finset.sum_coe_sort s (fun x=>wt (g x))];exact hsum
   ·
    rw[Fin.sum_univ_one]
    refine Finset.card_bij (fun i hi=>e.symm ⟨i,(Xm.mp hi).1⟩)
     (fun i hi=>Xm.mpr ⟨Xl _,by
      dsimp only;rw[e.apply_symm_apply];exact(Xm.mp hi).2⟩)
     (fun i₁ _ i₂ _ he=>Xa Subtype.val (e.symm.injective he))
     (fun r hr=>⟨(e r).1,Xm.mpr ⟨(e r).2,(Xm.mp hr).2⟩,e.symm_apply_apply r⟩)
  ·
   have h7:7≤s.card:=by omega
   rcases vh s h7 (fun i=>wt (g i)) with⟨q,hqs,a1,D⟩
   have hsc:(s \ q).card=4*d:=by rw[Finset.card_sdiff_of_subset hqs];omega
   have Y:∑ i∈s \ q,wt (g i)=0:=by
    have hsplit:=Finset.sum_sdiff hqs (f:=fun i=>wt (g i));rw[D,ZM] at hsplit;exact hsplit.trans hsum
   rcases ih (s \ q) g hsc Y with⟨t',ht'⟩;have o:Fin 4 ≃ q:=(Fintype.equivFinOfCardEq (by simp[Fintype.card_coe,a1])).symm
   let q0:{u:Fin 4→M // ∑ r:Fin 4,wt (u r)=0} :=
    ⟨fun r=>g (o r).1,by
     have h1:∑ r:Fin 4,wt (g (o r).1)=∑ x:q,wt (g x.1) :=
      Equiv.sum_comp o (fun x:q=>wt (g x.1))
     rw[h1,Finset.sum_coe_sort q (fun x=>wt (g x))];exact D⟩
   refine⟨Fin.cons q0 t',fun m=>?_⟩
   rw[Fin.sum_univ_succ,Fin.cons_zero];simp only[Fin.cons_succ,←ht' m]
   have J:(q.filter fun i=>g i=m).card =
     (Zs.filter fun r:Fin 4=>q0.1 r=m).card:=by
    refine Finset.card_bij (fun i hi=>o.symm ⟨i,(Xm.mp hi).1⟩)
     (fun i hi=>by simp[q0,(Xm.mp hi).2])
     (fun i₁ _ i₂ _ he=>by have:=Xa o he;simpa using this)
     (fun r hr=>⟨(o r).1,Xm.mpr ⟨(o r).2,
      (Xm.mp hr).2⟩,by simp⟩)
   rw[←J,ZJ]
   have O:(s \ q).filter (fun i=>g i=m)∪q.filter (fun i=>g i=m) =
     s.filter (fun i=>g i=m):=by
    rw[←Finset.filter_union,Finset.sdiff_union_of_subset hqs]
   have hdisj:Disjoint ((s \ q).filter fun i=>g i=m) (q.filter fun i=>g i=m) :=
    disjoint_left.mpr fun i h1 h2 =>(Finset.mem_sdiff.mp (Xm.mp h1).1).2 (Xm.mp h2).1
   rw[←O,card_union_of_disjoint hdisj]
private lemma jJ {M:Type} [Fintype M] [DecidableEq M] (wt:M→vS 4)
  {deg:ℕ}(w:vS 4) (F:vT M ℂ) (hdeg:F.IsHomogeneous deg)
  (hwt:∀ μ∈F.support,∑ m:M,(μ m:vS 4)*wt m=w) :
  ∃ Q:vT {q:Fin 4→M // ∑ r:Fin 4,wt (q r)=0} ℂ,Q.IsHomogeneous deg ∧(∀ y:M→ℂ,
    vT.eval (fun q=>∏ r:Fin 4,y (q.1 r)) Q=(vT.eval y F)^4):=by
 let Idx:={q:Fin 4→M // ∑ r:Fin 4,wt (q r)=0}
 have o:(F^4).IsHomogeneous (4*deg):=by
  simpa[XP] using hdeg.pow 4
 have D:∀(k:ℕ) (μ:M →₀ ℕ),μ∈(F^k).support →
   ∑ m:M,(μ m:vS 4)*wt m=(k:vS 4)*w:=by
  intro k;induction k with
  | zero =>
   intro μ hμ;rw[pow_zero] at hμ
   have h0:μ=0:=by
    by_contra hne;rw[vT.mem_support_iff,vT.coeff_one,Za (Ne.symm hne)] at hμ;exact hμ rfl
   subst h0;simp
  | succ k ih =>
   intro μ hμ;rw[Z1,vT.mem_support_iff,vT.coeff_mul] at hμ;rcases Finset.exists_ne_zero_of_sum_ne_zero hμ with⟨⟨μ₁,μ₂⟩,hmem,hne⟩;have heq:μ₁+μ₂=μ:=Finset.mem_antidiagonal.mp hmem
   have h1:μ₁∈(F^k).support :=
    vT.mem_support_iff.mpr (Z8 hne)
   have h2:μ₂∈F.support :=
    vT.mem_support_iff.mpr (Z7 hne)
   rw[←heq];simp only[Finsupp.add_apply,Nat.cast_add,add_mul,sum_add_distrib,ih μ₁ h1,hwt μ₂ h2,Nat.cast_succ];ring
 have Y:∀ μ∈(F^4).support,∃ t:Fin deg→Idx,
    ∀ y:M→ℂ,(∏ a:Fin deg,∏ r:Fin 4,y ((t a).1 r))=∏ m:M,y m^(μ m):=by
  intro μ hμ
  have a1:∑ m:M,μ m=4*deg:=by
   have hd:=o (vT.mem_support_iff.mp hμ);rw[Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _=>by simp)] at hd;simpa using hd
  let s:Finset (Σ m:M,Fin (μ m)):=Zs
  have hsc:s.card=4*deg:=by
   simp only[s,card_univ,Fintype.card_sigma,Zx,a1]
  have hsw:∑ i∈s,wt i.1=0:=by
   have hw4:=D 4 μ hμ;have h4z:((4:ℕ):vS 4)=0:=rfl;rw[h4z,ZP] at hw4
   have a0:∑ i∈s,wt i.1=∑ m:M,(μ m:vS 4)*wt m:=by
    have h1:s=Zs.sigma (fun m:M=>(Zs:Finset (Fin (μ m)))):=by
     ext⟨m,k⟩;simp[s]
    rw[h1,Finset.sum_sigma]
    refine Xk rfl fun m _=>?_
    simp
   exact a0.trans hw4
  rcases jX wt deg s Sigma.fst hsc hsw with⟨t,ht⟩
  refine⟨t,fun y=>?_⟩
  have hcnt:∀ m:M,∑ a:Fin deg,(Zs.filter fun r:Fin 4=>(t a).1 r=m).card =
    μ m:=fun m=>by
   rw[←ht m]
   have:(s.filter fun i:Σ m:M,Fin (μ m)=>i.1=m).card=(Zs:Finset (Fin (μ m))).card:=by
    refine Finset.card_bij (fun i hi=>(Xm.mp hi).2▸i.2) (fun _ _=>Xl _)
     (fun i₁ h₁ i₂ h₂ he=>by
      rcases i₁ with⟨m₁,a3⟩;rcases i₂ with⟨m₂,a4⟩;have a2:m₁=m:=(Xm.mp h₁).2;have hm2:m₂=m:=(Xm.mp h₂).2;subst a2;subst hm2;simpa using he)
     (fun k _=>⟨⟨m,k⟩,Xm.mpr ⟨Xl _,rfl⟩,rfl⟩)
   simpa using this
  calc
   ∏ a:Fin deg,∏ r:Fin 4,y ((t a).1 r)
    = ∏ a:Fin deg,∏ m:M,y m^(Zs.filter fun r:Fin 4=>(t a).1 r=m).card:=by
     refine Xj rfl fun a _=>?_
     rw[←Finset.prod_fiberwise_of_maps_to (g:=(t a).1) (t:=Zs)
      (fun _ _=>Xl _)]
     refine Xj rfl fun m _=>?_
     rw[Xj rfl (fun r hr=>Xa y (Xm.mp hr).2),Zt]
   _=∏ m:M,∏ a:Fin deg,y m^(Zs.filter fun r:Fin 4=>(t a).1 r=m).card :=
     Finset.prod_comm
   _=∏ m:M,y m^(μ m) :=
     Xj rfl fun m _=>by rw[Finset.prod_pow_eq_pow_sum,hcnt m]
 let G:=F^4
 choose J O using fun (μ:G.support)=>Y μ.1 μ.2
 refine⟨∑ μ∈G.support.attach,
   vT.C (vT.coeff μ.1 G)*∏ a:Fin deg,vT.X (J μ a),
  ?_,?_⟩
 ·
  refine vT.IsHomogeneous.sum _ _ _ fun μ _=>?_
  have hprod:∀(S:Finset (Fin deg)),
    (∏ a∈S,vT.X (R:=ℂ) (J μ a)).IsHomogeneous S.card:=by
   intro S;induction S using Zw with
   | empty=>simpa using vT.isHomogeneous_one (σ:=Idx) ℂ
   | insert a S ha ih =>
    rw[prod_insert ha,Finset.card_insert_of_notMem ha,ZJ];exact(vT.isHomogeneous_X ℂ (J μ a)).mul ih
  simpa using(vT.isHomogeneous_C (σ:=Idx) (vT.coeff μ.1 G)).mul
   (hprod Zs)
 ·
  intro y
  simp only[map_sum,map_mul,vT.eval_C,map_prod,vT.eval_X,O];rw[←map_pow,vT.eval_eq'];exact Finset.sum_attach G.support fun μ=>G.coeff μ*∏ m:M,y m^μ m
private lemma jR {M:Type} [Fintype M] [DecidableEq M] (wt:M→vS 4) (T:{q:Fin 4→M // ∑ r:Fin 4,wt (q r)=0}→ℂ) (ay:∀(u v:List {q:Fin 4→M // ∑ r:Fin 4,wt (q r)=0}),u.length=v.length →(∀ m:M,(u.map fun q=>(Zs.filter fun r:Fin 4=>q.1 r=m).card).sum =
    (v.map fun q=>(Zs.filter fun r:Fin 4=>q.1 r=m).card).sum) →
   (u.map T).prod=(v.map T).prod) :
  ∃ y:M→ℂ,∀ q:{q:Fin 4→M // ∑ r:Fin 4,wt (q r)=0},
   T q=∏ r:Fin 4,y (q.1 r):=by
 let Idx:={q:Fin 4→M // ∑ r:Fin 4,wt (q r)=0}
 let D (m:M):Idx:=⟨fun _=>m,by
  simp only[sum_const,card_univ,Zx,Q5];have h4z:((4:ℕ):vS 4)=0:=rfl;rw[h4z,ZP]⟩
 let o (q:Idx) (m:M):ℕ:=(Zs.filter fun r:Fin 4=>q.1 r=m).card
 have a3:∀ m m':M,o (D m) m'=if m=m' then 4 else 0:=fun m m'=>by
  by_cases h:m=m'<;>simp[o,D,h]
 have ai:∀ q:Idx,∑ m:M,o q m=4:=fun q=>by
  have:∑ m:M,(Zs.filter fun r:Fin 4=>q.1 r=m).card =
    (Zs:Finset (Fin 4)).card :=
   (Finset.card_eq_sum_card_fiberwise (f:=q.1) (t:=Zs)
    (fun _ _=>Xl _)).symm
  simpa[o] using this
 have a5:∀ u:List Idx,∑ m:M,(u.map fun q=>o q m).sum=4*u.length:=by
  intro u;induction u with
  | nil=>simp
  | cons q u ih=>simp[sum_add_distrib,ai,ih];ring
 have ak:∀ u v:List Idx,(∀ m:M,(u.map fun q=>o q m).sum=(v.map fun q=>o q m).sum) →
   (u.map T).prod=(v.map T).prod:=fun u v h =>
  ay u v (by have h1:=a5 u;have h2:=a5 v;simp_rw [h] at h1;omega) h
 have an:∀ q:Idx,T q^4=∏ r:Fin 4,T (D (q.1 r)):=by
  intro q;let u:List Idx:=List.replicate 4 q;let v:List Idx:=(List.finRange 4).map fun r=>D (q.1 r)
  have heq:=ak u v fun m=>by
   have ar:(u.map fun x=>o x m).sum=4*o q m:=by simp[u];ring
   have au:(v.map fun x=>o x m).sum=4*o q m:=by
    have h1:v.map (fun x=>o x m) =
      (List.finRange 4).map (fun r:Fin 4=>if q.1 r=m then 4 else 0):=by
     simp only[v,List.map_map];exact List.map_congr_left fun r _=>a3 (q.1 r) m
    rw[h1,←Fin.sum_univ_def];simp[o,Finset.sum_ite,XP]
   exact ar.trans au.symm
  have hu:(u.map T).prod=T q^4:=by simp[u];ring
  have hv:(v.map T).prod=∏ r:Fin 4,T (D (q.1 r)):=by
   have h1:v.map T=(List.finRange 4).map (fun r:Fin 4=>T (D (q.1 r))):=by
    simp[v,List.map_map,Function.comp_def]
   rw[h1,←Fin.prod_univ_def]
  exact hu.symm.trans (heq.trans hv)
 let r₀ (m:M):ℂ :=
  if T (D m)=0 then 0 else XL (XM (T (D m))/4)
 have a0:∀ m:M,r₀ m^4=T (D m):=fun m=>by
  by_cases h:T (D m)=0
  · simp[r₀,h]
  ·
   simp only[r₀,Za h,←ZF]
   have h4:((4:ℕ):ℂ)*(XM (T (D m))/4)=XM (T (D m)):=by
    push_cast;ring
   rw[h4,exp_log h]
 have aa:∀ m:M,r₀ m=0↔T (D m)=0:=fun m=>by
  constructor
  · intro h;rw[←a0 m,h];simp
  · intro h;simp[r₀,h]
 let Good:={q:Idx // ∀ r:Fin 4,r₀ (q.1 r)≠0}
 have am:∀ g:Good,∃ s:vS 4,
   T g.1=I^s.val*∏ r:Fin 4,r₀ (g.1.1 r):=by
  intro g;set P:=∏ r:Fin 4,r₀ (g.1.1 r);have ag:P≠0:=prod_ne_zero_iff.mpr fun r _=>g.2 r
  have h4:(T g.1/P)^4=1:=by
   rw[J4,an g.1]
   have ax:P^4=∏ r:Fin 4,T (D (g.1.1 r)):=by
    simp only[P,←Finset.prod_pow,a0]
   rw[ax,J5 (ax▸QU 4 ag)]
  set z:=T g.1/P
  have hfac:(z-1)*(z-I)*(z+1)*(z+I)=0:=by
   have hI2:I^2=-1:=I_sq
   have hcalc:(z-1)*(z-I)*(z+1)*(z+I)=z^4-1:=by
    calc
     (z-1)*(z-I)*(z+1)*(z+I)
      = (z^2-1)*(z^2-I^2):=by ring
     _=z^4-1:=by rw[hI2];ring
   rw[hcalc,h4,XR]
  have hz:∃ s:vS 4,z=I^s.val:=by
   rcases X0.mp hfac with h123|h3
   ·
    rcases X0.mp h123 with h12|h2
    ·
     rcases X0.mp h12 with h0|h1
     · exact⟨0,by rw[QZ.mp h0];rfl⟩
     · exact⟨1,by rw[QZ.mp h1];exact(Z0 _).symm⟩
    ·
     exact⟨2,by
      change z=I^2;rw[I_sq];exact XU h2⟩
   ·
    refine⟨3,?_⟩
    change z=I^3;rw[show I^3=-I from by rw[Z1,I_sq];ring];exact XU h3
  rcases hz with⟨s,hs⟩;exact⟨s,by rw[←hs,Q4 _ ag]⟩
 choose φ av using am
 have af:∀ a b:vS 4,I^a.val=I^b.val→a=b:=by
  have hI2:I^2=-1:=I_sq;have hI3:I^3=-I:=by rw[Z1,hI2];ring
  intro a b h;have hre:=Xa Complex.re h;have him:=Xa Complex.im h;have hv0:(0:vS 4).val=0:=rfl;have hv1:(1:vS 4).val=1:=rfl;have hv2:(2:vS 4).val=2:=rfl;have hv3:(3:vS 4).val=3:=rfl;rcases zh a with rfl|rfl|rfl|rfl <;>rcases zh b with rfl|rfl|rfl|rfl <;>first|rfl | (exfalso;simp only[hv0,hv1,hv2,hv3,pow_zero,Z0,hI2,hI3,one_re,one_im,I_re,I_im,neg_re,neg_im] at hre him;linarith)
 have a9:∀ s:vS 4,∀ n:ℕ,(n:vS 4)=s→I^n=I^s.val:=by
  intro s n hn
  have hmod:n % 4=s.val:=by
   have:=Xa vS.val hn;rwa[vS.val_natCast] at this
  calc
   I^n=I^(4*(n/4)+n % 4):=by rw[Nat.div_add_mod]
   _=I^(n % 4):=by rw[pow_add,XY,Qn,XZ,XW]
   _=I^s.val:=by rw[hmod]
 let J (g:Good):M→vS 4:=fun m=>(o g.1 m:vS 4)
 have a1:∀ u:List Good,((u.map Subtype.val).map T).prod =I^((u.map φ).sum).val *
     ∏ m:M,r₀ m^((u.map fun g=>o g.1 m).sum):=by
  intro u;induction u with
  | nil=>simp
  | cons g u ih =>
   simp only[List.map_cons,List.prod_cons,List.sum_cons,ih,av g]
   have ap:(∏ r:Fin 4,r₀ (g.1.1 r))=∏ m:M,r₀ m^o g.1 m:=by
    rw[←Finset.prod_fiberwise_of_maps_to (g:=g.1.1) (t:=Zs)
     (fun _ _=>Xl _)]
    refine Xj rfl fun m _=>?_
    rw[Xj rfl (fun r hr=>Xa r₀ (Xm.mp hr).2),Zt]
   have b4:I^(φ g).val*I^((u.map φ).sum).val =
     I^(φ g+(u.map φ).sum).val:=by
    rw[←pow_add];exact a9 _ _ (by simp)
   have hpr:(∏ m:M,r₀ m^o g.1 m)*(∏ m:M,r₀ m^(u.map fun x=>o x.1 m).sum) =
     ∏ m:M,r₀ m^(o g.1 m+(u.map fun x=>o x.1 m).sum):=by
    rw[←Zu];exact Xj rfl fun m _=>(pow_add _ _ _).symm
   calc
    I^(φ g).val*(∏ r,r₀ (g.1.1 r)) *
      (I^(u.map φ).sum.val*∏ m,r₀ m^(u.map fun x=>o x.1 m).sum)
     = (I^(φ g).val*I^(u.map φ).sum.val) *
       ((∏ m,r₀ m^o g.1 m)*∏ m,r₀ m^(u.map fun x=>o x.1 m).sum):=by
       rw[ap];ring
    _=_:=by rw[b4,hpr]
 have O:∀(u:List Good) (m:M),
   0<(u.map fun g=>o g.1 m).sum → r₀ m≠0:=by
  intro u m hpos
  induction u with
  | nil=>simp at hpos
  | cons g u ih =>
   simp only[List.map_cons,List.sum_cons] at hpos
   by_cases hc:0<o g.1 m
   ·
    rcases card_pos.mp hc with⟨r,hr⟩
    rw[←(Xm.mp hr).2];exact g.2 r
   · exact ih (by omega)
 have ad:∀(m:M) (hm:r₀ m≠0),
   φ ⟨D m,fun _=>hm⟩=0:=fun m hm=>by
  let dg:Good:=⟨D m,fun _=>hm⟩;have h1:=av dg
  have h2:T (D m)=I^(0:vS 4).val*∏ r:Fin 4,r₀ m:=by
   simp[←a0 m]
  have hP:(∏ _:Fin 4,r₀ m)≠0:=prod_ne_zero_iff.mpr fun _ _=>hm;exact af _ _ (Zg hP (h1.symm.trans h2))
 have hrel:∀ u v:List Good,
   (u.map J).sum=(v.map J).sum→(u.map φ).sum=(v.map φ).sum:=by
  intro u v hsum;let cu (m:M):=(u.map fun g=>o g.1 m).sum;let cv (m:M):=(v.map fun g=>o g.1 m).sum
  have hmod:∀ m:M,cu m % 4=cv m % 4:=fun m=>by
   have hm:=Xb hsum m
   have hcast:∀ w:List Good,(w.map J).sum m =
     ((w.map fun g=>o g.1 m).sum:vS 4):=by
    intro w;induction w with
    | nil=>simp
    | cons g w ih=>simp[J,ih]
   rw[hcast u,hcast v] at hm;have hv:=Xa vS.val hm;simpa only[vS.val_natCast] using hv
  have b0:∀(S:Finset M) (u' v':List Good),(∀ m:M,(u'.map fun g=>o g.1 m).sum % 4 =
     (v'.map fun g=>o g.1 m).sum % 4) →
    (∀ m∉S,(u'.map fun g=>o g.1 m).sum=(v'.map fun g=>o g.1 m).sum) →
    ∃ a8 a2:List Good,(a8.map φ).sum=(u'.map φ).sum∧(a2.map φ).sum=(v'.map φ).sum ∧
     ∀ m:M,(a8.map fun g=>o g.1 m).sum=(a2.map fun g=>o g.1 m).sum:=by
   intro S;induction S using Zw with
   | empty =>
    intro u' v' _ hall;exact⟨u',v',rfl,rfl,fun m=>hall m (Finset.notMem_empty m)⟩
   | insert m₀ S hm₀ ih =>
    intro u' v' a7 hall;set a:=(u'.map fun g=>o g.1 m₀).sum;set b:=(v'.map fun g=>o g.1 m₀).sum
    by_cases hab:a=b
    ·
     exact ih u' v' a7 fun m hm=>by
      by_cases az:m=m₀
      · subst az;exact hab
      · exact hall m (by simp[hm,az])
    ·
     have ah:r₀ m₀≠0:=by
      by_cases ha:0<a
      · exact O u' m₀ ha
      · exact O v' m₀ (by omega)
     let dg:Good:=⟨D m₀,fun _=>ah⟩;have a4:φ dg=0:=ad m₀ ah
     have Y:∀ k m,((List.replicate k dg).map fun g=>o g.1 m).sum =
       if m₀=m then 4*k else 0:=fun k m=>by
      simp[dg,a3];split_ifs<;>ring
     have aw:∀ k,((List.replicate k dg).map φ).sum=0:=fun k=>by
      simp[a4]
     have hhm:=a7 m₀
     by_cases hlt:a<b
     ·
      let k:=(b-a)/4
      have hk:a+4*k=b:=by omega
      rcases ih (u' ++ List.replicate k dg) v'
       (fun m=>by
        simp only[List.map_append,List.sum_append,Y]
        by_cases h:m₀=m
        · subst h;rw[Z9 rfl];change(a+4*k) % 4=b % 4;rw[hk]
        · rw[Za h,ZM];exact a7 m)
       (fun m hm=>by
        simp only[List.map_append,List.sum_append,Y]
        by_cases h:m₀=m
        · subst h;rw[Z9 rfl];exact hk
        ·
         rw[Za h,ZM]
         exact hall m (fun hmem=>(mem_insert.mp hmem).elim (fun e=>h e.symm) hm)) with⟨a8,a2,ab,ac,heq⟩
      exact⟨a8,a2,ab.trans (by simp[a4]),ac,heq⟩
     ·
      let k:=(a-b)/4
      have hk:b+4*k=a:=by omega
      rcases ih u' (v' ++ List.replicate k dg)
       (fun m=>by
        simp only[List.map_append,List.sum_append,Y]
        by_cases h:m₀=m
        · subst h;rw[Z9 rfl];change a % 4=(b+4*k) % 4;rw[hk]
        · rw[Za h,ZM];exact a7 m)
       (fun m hm=>by
        simp only[List.map_append,List.sum_append,Y]
        by_cases h:m₀=m
        · subst h;rw[Z9 rfl];exact hk.symm
        ·
         rw[Za h,ZM]
         exact hall m (fun hmem=>(mem_insert.mp hmem).elim (fun e=>h e.symm) hm)) with⟨a8,a2,ab,ac,heq⟩
      exact⟨a8,a2,ab,ac.trans (by simp[a4]),heq⟩
  rcases b0 Zs u v hmod (fun m hm=>absurd (Xl m) hm) with
   ⟨a8,a2,ab,ac,hcnt_eq⟩
  have hpeq:=ak (a8.map Subtype.val) (a2.map Subtype.val) (fun m=>by
   simp only[List.map_map];exact hcnt_eq m)
  rw[a1 a8,a1 a2] at hpeq
  simp_rw [hcnt_eq] at hpeq
  have ag:(∏ m:M,r₀ m^(a2.map fun g=>o g.1 m).sum)≠0 :=
   prod_ne_zero_iff.mpr fun m _=>by
    by_cases h0:(a2.map fun g=>o g.1 m).sum=0
    · simp[h0]
    · exact QU _ (O a2 m (Nat.pos_of_ne_zero h0))
  have aj:=Zg ag hpeq;rw[←ab,←ac];exact af _ _ aj
 have b2:∀ x:M→vS 4,(4:ℕ)•x=0:=fun x=>by
  ext m;simp only[vU,vV,Q5];have h4z:((4:ℕ):vS 4)=0:=rfl;rw[h4z,ZP]
 let H:AddSubgroup (M→vS 4) :=
  {
   carrier:={x|∃ u:List Good,(u.map J).sum=x}
   zero_mem':=⟨[],by simp⟩
   add_mem':=by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact⟨u ++ v,by simp⟩
   neg_mem':=by
    rintro _ ⟨u,rfl⟩
    refine⟨u ++ u ++ u,?_⟩
    set x:=(u.map J).sum
    have b3:(x+x+x)+x=0:=by
     ext m;simp only[Pi.add_apply,vV];ring_nf;have h4z:(4:vS 4)=0:=rfl;simp[h4z]
    simp only[List.map_append,List.sum_append];exact XU b3}
 let ψ:H →+ vS 4 :=
  {
   toFun:=fun x=>(x.2.choose.map φ).sum
   map_zero':=by
    simpa using hrel (0:H).2.choose [] (by simpa using(0:H).2.choose_spec)
   map_add':=fun x y=>by
    have h:=hrel (x+y).2.choose (x.2.choose ++ y.2.choose) (by
     simp only[List.map_append,List.sum_append,x.2.choose_spec,y.2.choose_spec];exact(x+y).2.choose_spec)
    simpa using h}
 rcases ku b2 H ψ with⟨Ψ,hΨ⟩
 refine⟨fun m=>I^(Ψ (Pi.single m 1)).val*r₀ m,fun q=>?_⟩
 by_cases ae:∀ r:Fin 4,r₀ (q.1 r)≠0
 ·
  let g:Good:=⟨q,ae⟩
  have b1:Ψ (J g)=φ g:=by
   have al:J g∈H:=⟨[g],by simp⟩
   have h1:ψ ⟨J g,al⟩=φ g:=by
    change((⟨J g,al⟩:H).2.choose.map φ).sum=φ g
    simpa using hrel (⟨J g,al⟩:H).2.choose [g]
     (by simpa using(⟨J g,al⟩:H).2.choose_spec)
   exact(hΨ ⟨J g,al⟩).trans h1
  have ao:J g=∑ r:Fin 4,Pi.single (q.1 r) (1:vS 4):=by
   ext m;simp only[J,o,Xn,Pi.single_apply,sum_boole]
   congr 2;ext r;simp[g,eq_comm]
  have aq:∑ r:Fin 4,Ψ (Pi.single (q.1 r) 1)=φ g:=by
   rw[←map_sum,←ao,b1]
  rw[Zu,Finset.prod_pow_eq_pow_sum]
  have aj:I^(∑ r:Fin 4,(Ψ (Pi.single (q.1 r) 1)).val) =
    I^(φ g).val :=
   a9 (φ g) _ (by simpa using aq)
  rw[aj];exact av g
 ·
  push Not at ae
  rcases ae with⟨a6,hr0⟩
  have hrhs:(∏ r:Fin 4,I^(Ψ (Pi.single (q.1 r) 1)).val*r₀ (q.1 r))=0 :=
   Finset.prod_eq_zero (Xl a6) (by simp[hr0])
  have hlhs:T q=0:=by
   have h4:=an q;rw[Finset.prod_eq_zero (Xl a6) ((aa _).mp hr0)] at h4;exact X1 h4
  rw[hlhs,hrhs]
private structure z2 {C:Type} [QD C]
  (qQ:C→ℝ) (q3:C→QE C ℂ) (qE:C→C) (n:ℕ) where
 wt:Fin n→vS 4
 qH:C→Fin n→ℂ
 kg:∀ p,qH p≠0
 inj:∀{p q},(∃ c:ℂ,c≠0∧qH p=c•qH q)→p=q
 kw:∀ p i,qH (qE p) i=I^(wt i).val*qH p i
 has_wt0:∀ p,∃ i,wt i=0∧qH p i≠0
 holo_imm:∀ p,∃ F:ℂ→Fin n→ℂ,(∀ i,Qw ℂ ∞ (fun z=>F z i) (vM 0 (qQ p))) ∧(∀ z∈vM 0 (qQ p),∃ c:ℂ,c≠0∧qH ((q3 p).symm z)=c•F z) ∧(∃ i₀ i₁:Fin n,(∀ z∈vM 0 (qQ p),F z i₀=1) ∧vN (fun z=>F z i₁) 0≠0)
 eqs:Set (vT (Fin n) ℂ)
 kI:∀ P∈eqs,∃(deg:ℕ) (w:vS 4),P.IsHomogeneous deg ∧∀ μ∈P.support,∑ i:Fin n,(μ i:vS 4)*wt i=w
 eqs_zero:∀ p,∀ P∈eqs,vT.eval (qH p) P=0
 eqs_complete:∀ v:Fin n→ℂ,v≠0→(∀ P∈eqs,vT.eval v P=0) →∃(p:C) (c:ℂ),c≠0∧v=c•qH p
private lemma j2 (a b:vS 4) :
  I^(a+b).val=I^a.val*I^b.val:=by
 rw[←pow_add,vS.val_add]
 conv_rhs=>rw[←Nat.div_add_mod (a.val+b.val) 4]
 rw[pow_add,XY,Qn,XZ,XW]
private lemma kH {ι:Type}(s:Finset ι) (f:ι→vS 4) :
  I^(∑ i∈s,f i).val=∏ i∈s,I^(f i).val:=by
 classical
 induction s using Zw with
 | empty=>simp
 | @insert a s ha ih =>
  rw[sum_insert ha,prod_insert ha,j2,ih]
private lemma z3 {C:Type} [QD C]
  {qQ:C→ℝ}{q3:C→QE C ℂ}{qE:C→C}{n:ℕ}
  (E:z2 qQ q3 qE n) (k:ℕ) (p:C) (i:Fin n) :
  E.qH ((qE^[k]) p) i=I^((k:vS 4)*E.wt i).val*E.qH p i:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw[QS,E.kw,ih,←XQ]
  congr 1
  rw[Nat.cast_succ,add_mul,XW,j2,XP]
private lemma zu {C:Type} [QD C]
  {qQ:C→ℝ}(hrad:∀ p,0<qQ p) {q3:C→QE C ℂ}
  (hsymm0:∀ p,(q3 p).symm 0=p) {qE:C→C}{n:ℕ}
  (E:z2 qQ q3 qE n) (p:C) :
  ∃(r:ℝ) (a₀ a₁:Fin n) (f:ℂ→Fin n→ℂ),0<r∧r≤qQ p∧E.wt a₀=0 ∧(∀ i,Qx ℂ ∞ (fun z=>f z i) 0) ∧(∀ z∈vM 0 r,f z a₀=1) ∧(∀ z∈vM 0 r,∃ c:ℂ,c≠0∧E.qH ((q3 p).symm z)=c•f z) ∧
   vN (fun z=>f z a₁) 0≠0:=by
 rcases E.holo_imm p with⟨F,hFcd,hFlift,i₀,i₁,O,a5⟩;rcases E.has_wt0 p with⟨a₀,ha₀_wt,ha₀_ne⟩;have h0b:(0:ℂ)∈vM 0 (qQ p):=Qe (hrad p)
 have o:F 0 a₀≠0:=by
  rcases hFlift 0 h0b with⟨c,_,hce⟩;rw[hsymm0 p] at hce;exact Z7 (by rwa[hce] at ha₀_ne)
 have J:∀ i,Qx ℂ ∞ (fun z=>F z i) 0 :=
  fun i=>(hFcd i).contDiffAt (vL h0b)
 have a7:∀ᶠ z in vP (0:ℂ),F z a₀≠0:=(J a₀).continuousAt.eventually_ne o;rcases Ql.mp a7 with⟨δ,hδp,hδ⟩;set r:=min δ (qQ p);have hrp:0<r:=ZS hδp (hrad p);have a1:r≤qQ p:=XF _ _
 have D:∀ z∈vM (0:ℂ) r,F z a₀≠0 :=
  fun z hz=>hδ (Qd (XE _ _) hz)
 let f (z:ℂ) (i:Fin n):ℂ:=F z i/F z a₀
 have a3:∀ i,Qx ℂ ∞ (fun z=>f z i) 0 :=
  fun i=>(J i).div (J a₀) o
 have Y:∀ z∈vM (0:ℂ) r,f z a₀=1 :=
  fun z hz=>J5 (D z hz)
 have a0:∀ z∈vM (0:ℂ) r,
   ∃ c:ℂ,c≠0∧E.qH ((q3 p).symm z)=c•f z:=fun z hz=>by
  rcases hFlift z (Qd a1 hz) with⟨c,hc,hce⟩
  refine⟨c*F z a₀,QV hc (D z hz),funext fun i=>?_⟩
  rw[hce];simp only[vU,Xc,f,XQ,XA _ (D z hz)]
 have hda:vN (fun z=>f z i₀) 0≠0∨vN (fun z=>f z i₁) 0≠0:=by
  by_contra a2;push Not at a2;rcases a2 with⟨hd0,hd1⟩
  have hFd:∀ i,Qq ℂ (fun z=>F z i) 0 :=
   fun i=>(J i).differentiableAt (by simp)
  have hfd:∀ i,Qq ℂ (fun z=>f z i) 0 :=
   fun i=>(a3 i).differentiableAt (by simp)
  have a6:vN (fun z=>F z a₀) 0=0:=by
   have hev1:((fun z=>f z i₀)*fun z=>F z a₀)=ᶠ[vP 0] fun _=>(1:ℂ):=by
    filter_upwards[Qf (0:ℂ) hrp] with z hz;simp only[Pi.mul_apply,f,O z (Qd a1 hz),Q4 _ (D z hz)]
   have hm:=(Qz.mul (hfd i₀).hasDerivAt (hFd a₀).hasDerivAt).deriv;rw[hev1.deriv_eq,deriv_const,hd0,ZP,ZN] at hm;have a4:f 0 i₀≠0:=QW (by rw[O 0 h0b];exact QX) o;exact(X0.mp hm.symm).resolve_left a4
  have hev2:((fun z=>f z i₁)*fun z=>F z a₀)=ᶠ[vP 0] fun z=>F z i₁:=by
   filter_upwards[Qf (0:ℂ) hrp] with z hz;exact Q4 _ (D z hz)
  have hm2:=(Qz.mul (hfd i₁).hasDerivAt (hFd a₀).hasDerivAt).deriv;rw[hev2.deriv_eq,hd1,a6,ZP,ZO,ZM] at hm2;exact a5 hm2
 rcases hda with h0|h1
 · exact⟨r,a₀,i₀,f,hrp,a1,ha₀_wt,a3,Y,a0,h0⟩
 · exact⟨r,a₀,i₁,f,hrp,a1,ha₀_wt,a3,Y,a0,h1⟩
private lemma zj {σ:Type}{deg:ℕ}{P:vT σ ℂ} (hP:P.IsHomogeneous deg) (c:ℂ) (v:σ→ℂ) :
  vT.eval (c•v) P=c^deg*vT.eval v P:=by
 classical
 rw[vT.eval_eq,vT.eval_eq,mul_sum]
 refine Xk rfl fun μ hμ=>?_
 have hdeg:∑ i∈μ.support,μ i=deg:=by
  simpa[Finsupp.weight_apply,Finsupp.sum] using hP (vT.mem_support_iff.mp hμ)
 simp only[vU,Xc,XV,Zu,Finset.prod_pow_eq_pow_sum,hdeg];ring
private lemma jy {N:ℕ}{v:Fin (N+1)→ℂ}(hv:v≠0) :
  ∃ c:ℂ,c≠0∧(QH.mk ℂ v hv).rep=c•v:=by
 set p:=QH.mk ℂ v hv
 have hmk:QH.mk ℂ p.rep p.rep_nonzero=QH.mk ℂ v hv :=
  p.mk_rep
 rcases(QH.mk_eq_mk_iff ℂ p.rep v p.rep_nonzero hv).mp hmk with⟨a,ha⟩;exact⟨(a:ℂ),a.ne_zero,by simpa[Units.smul_def] using ha.symm⟩
private lemma js
  {C₁ C₂ X:Type} [QD C₁] [QD C₂] [QD X]
  [ChartedSpace (Fin 2→ℂ) X]
  [IsManifold (QF ℂ (Fin 2→ℂ)) ∞ X]
  {be:C₁→ℝ}(ct:∀ p,0<be p) {af:C₁→QE C₁ ℂ}
  (b8:∀ p,(af p).symm 0=p) {aj:C₁→C₁}
  {bf:C₂→ℝ}(cu:∀ q,0<bf q) {ag:C₂→QE C₂ ℂ}
  (cg:∀ q,(ag q).symm 0=q) {ak:C₂→C₂}
  (j3:C₁ × C₂→X) (a3:Surjective j3)
  (bj:∀ a b:C₁ × C₂,j3 a=j3 b ↔∃ k:Fin 4,((aj^[k.val]) a.1,(ak^[k.val]) a.2)=b)
  (d8:∀ a:C₁ × C₂,∃ e∈atlas (Fin 2→ℂ) X,∃ r₁ r₂:ℝ,0<r₁∧0<r₂∧r₁≤be a.1∧r₂≤bf a.2 ∧e.target={z:Fin 2→ℂ|z 0∈vM 0 r₁∧z 1∈vM 0 r₂} ∧j3 a∈e.source∧e (j3 a)=0 ∧(∀ z:Fin 2→ℂ,e.symm z=j3 ((af a.1).symm (z 0),(ag a.2).symm (z 1))))
  {a8 a9:ℕ}(hn₁:0<a8) (hn₂:0<a9)
  (E₁:z2 be af aj a8)
  (E₂:z2 bf ag ak a9)
  (bh:∀ p:C₁,∃ i:Fin a8,(E₁.wt i=1∨E₁.wt i=3)∧E₁.qH p i≠0) :
  ∃(N:ℕ) (ι:X→QH ℂ (Fin (N+1)→ℂ)) (S:Set (vT (Fin (N+1)) ℂ)),QO ι ∧(∀(x:X) (k:Fin (N+1)),(ι x).rep k≠0 →(∀ᶠ y in vP x,(ι y).rep k≠0) ∧QA (QF ℂ (Fin 2→ℂ)) (QF ℂ (Fin N→ℂ)) ((fun (p:QH ℂ (Fin (N+1)→ℂ)) (j:Fin N) =>
      p.rep (k.succAbove j)/p.rep k)∘ι) x ∧
    QO (vO (QF ℂ (Fin 2→ℂ)) (QF ℂ (Fin N→ℂ)) ((fun (p:QH ℂ (Fin (N+1)→ℂ)) (j:Fin N) =>p.rep (k.succAbove j)/p.rep k)∘ι) x)) ∧
   (∀ P∈S,∃ deg:ℕ,P.IsHomogeneous deg) ∧
   XK ι={p|∀ P∈S,vT.eval p.rep P=0}:=by
 classical
 let M:=Fin a8 × Fin a9;let D:M→vS 4:=fun m=>E₁.wt m.1+E₂.wt m.2;let Idx:={q:Fin 4→M // ∑ r:Fin 4,D (q r)=0};have h4z:((4:ℕ):vS 4)=0:=rfl
 let a2 (m:M):Idx:=⟨fun _=>m,by
  simp only[sum_const,card_univ,Zx,Q5,h4z,ZP]⟩
 have dw:Nonempty Idx:=⟨a2 (⟨0,hn₁⟩,⟨0,hn₂⟩)⟩;have br:0<Fintype.card Idx:=Fintype.card_pos;let N:ℕ:=Fintype.card Idx-1;have ej:Fintype.card Idx=N+1:=(Nat.sub_add_cancel br).symm;let o:Idx ≃ Fin (N+1):=(Fintype.equivFin Idx).trans (finCongr ej);let J (v₁:Fin a8→ℂ) (v₂:Fin a9→ℂ):M→ℂ:=fun m=>v₁ m.1*v₂ m.2
 let a0 (y:M→ℂ):Fin (N+1)→ℂ :=
  fun k=>∏ r:Fin 4,y ((o.symm k).1 r)
 have O:∀(y:M→ℂ) (q:Idx),
   a0 y (o q)=∏ r:Fin 4,y (q.1 r):=fun y q=>by
  simp only[a0,Equiv.symm_apply_apply]
 have bm:∀{y:M→ℂ},y≠0→a0 y≠0:=fun {y} hy h0=>by
  have:∃ m:M,y m≠0:=Function.ne_iff.mp hy
  rcases this with⟨m,hm⟩;have hq:=Xb h0 (o (a2 m));rw[O] at hq;simp only[a2,Zt,card_univ,Zx] at hq;exact hm (X1 hq)
 have bw:∀{v₁:Fin a8→ℂ}{v₂:Fin a9→ℂ},
   v₁≠0→v₂≠0→J v₁ v₂≠0:=fun dr ds h0=>by
  rcases Function.ne_iff.mp dr with⟨a,ha⟩;rcases Function.ne_iff.mp ds with⟨b,hb⟩;exact QV ha hb (Xb h0 (a,b))
 have am:∀ a:C₁ × C₂,a0 (J (E₁.qH a.1) (E₂.qH a.2))≠0 :=
  fun a=>bm (bw (E₁.kg a.1) (E₂.kg a.2))
 have bv:∀(a:C₁ × C₂) (k:Fin 4),a0 (J (E₁.qH ((aj^[k.val]) a.1)) (E₂.qH ((ak^[k.val]) a.2))) =
    a0 (J (E₁.qH a.1) (E₂.qH a.2)):=by
  intro a k;ext l;set q:=o.symm l
  have hpt:∀ r:Fin 4,J (E₁.qH ((aj^[k.val]) a.1)) (E₂.qH ((ak^[k.val]) a.2)) (q.1 r) =I^((k.val:vS 4)*D (q.1 r)).val *
      J (E₁.qH a.1) (E₂.qH a.2) (q.1 r):=fun r=>by
   simp only[J,z3,D,mul_add,j2];ring
  simp only[a0,show o.symm l=q from rfl,hpt,Zu,← kH,←mul_sum,q.2,ZO];have hv0:(0:vS 4).val=0:=rfl;rw[hv0,pow_zero,XW]
 have b1:∀{u:vS 4},(u=1∨u=3)→u*u=1:=by
  rintro u (rfl|rfl)<;>rfl
 have cs:∀(m₀ m₁ m:M),D m₀=0→(D m₁=1∨D m₁=3) →
   let e:vS 4:=-(D m)*D m₁
   ∃ q:Idx,(∀ y:M→ℂ,
    (∏ r:Fin 4,y (q.1 r))=y m*y m₁^e.val*y m₀^(3-e.val)):=by
  intro m₀ m₁ m hm₀ dm e
  have ar:D m+(e.val:vS 4)*D m₁=0:=by
   simp only[vS.natCast_val,vS.cast_id',id_eq,e,XQ,b1 dm,XX,add_neg_cancel]
  have hlt:e.val<4:=e.val_lt
  let fn:Fin 4→M:=fun r =>
   if r.val=0 then m else if r.val≤e.val then m₁ else m₀
  have de:∑ r:Fin 4,D (fn r)=0:=by
   rw[Xh];simp only[fn,J8,Fin.val_one,Fin.val_two];have hv3:(3:Fin 4).val=3:=rfl;rw[hv3]
   interval_cases h:e.val
   ·
    simp only[↓reduceIte,show(1:ℕ)≠0 by omega,show(2:ℕ)≠0 by
     omega,
     show(3:ℕ)≠0 by omega,show ¬(1≤0) by omega,show ¬(2≤0) by omega,
     show ¬(3≤0) by omega,hm₀,ZM]
    simpa using ar
   ·
    simp only[↓reduceIte,show(1:ℕ)≠0 by omega,show(2:ℕ)≠0 by
     omega,
     show(3:ℕ)≠0 by omega,le_refl,show ¬(2≤1) by omega,
     show ¬(3≤1) by omega,hm₀,ZM]
    simpa using ar
   ·
    simp only[↓reduceIte,show(1:ℕ)≠0 by omega,show(2:ℕ)≠0 by
     omega,
     show(3:ℕ)≠0 by omega,show 1≤2 by omega,le_refl,
     show ¬(3≤2) by omega,hm₀,ZM]
    rw[←ar];push_cast;ring
   ·
    simp only[↓reduceIte,show(1:ℕ)≠0 by omega,show(2:ℕ)≠0 by
     omega,
     show(3:ℕ)≠0 by omega,show 1≤3 by omega,show 2≤3 by omega,le_refl]
    rw[←ar];push_cast;ring
  refine⟨⟨fn,de⟩,fun y=>?_⟩
  rw[Xi];simp only[fn,J8,Fin.val_one,Fin.val_two,show(3:Fin 4).val=3 from rfl];have h10:(1:ℕ)≠0:=by omega
  have d2:(2:ℕ)≠0:=by omega
  have d3:(3:ℕ)≠0:=by omega
  interval_cases h:e.val
  · simp only[↓reduceIte,h10,d2,d3,show ¬(1≤0) by omega,show ¬(2≤0) by omega,show ¬(3≤0) by omega];ring
  · simp only[↓reduceIte,h10,d2,d3,le_refl,show ¬(2≤1) by omega,show ¬(3≤1) by omega];ring
  · simp only[↓reduceIte,h10,d2,d3,show 1≤2 by omega,le_refl,show ¬(3≤2) by omega];ring
  · simp only[↓reduceIte,h10,d2,d3,show 1≤3 by omega,show 2≤3 by omega,le_refl];ring
 have aa:∀{z:ℂ},z^4=1→∃ s:vS 4,z=I^s.val:=by
  intro z hz
  have hfac:(z-1)*(z-I)*(z+1)*(z+I)=0:=by
   calc
    (z-1)*(z-I)*(z+1)*(z+I)
     = (z^2-1)*(z^2-I^2):=by ring
    _=z^4-1:=by rw[I_sq];ring
    _=0:=QZ.mpr hz
  rcases X0.mp hfac with h123|h4
  ·
   rcases X0.mp h123 with h12|h3
   ·
    rcases X0.mp h12 with h1|h2
    · exact⟨0,by rw[QZ.mp h1];rfl⟩
    · exact⟨1,by rw[QZ.mp h2];exact(Z0 _).symm⟩
   · exact⟨2,by rw[XU h3];change -1=I^2;simp⟩
  ·
   refine⟨3,?_⟩
   rw[XU h4];change -I=I^3;rw[Z1,I_sq];ring
 let ai (a:C₁ × C₂):QH ℂ (Fin (N+1)→ℂ) :=
  QH.mk ℂ (a0 (J (E₁.qH a.1) (E₂.qH a.2))) (am a)
 have ce:∀ a b:C₁ × C₂,j3 a=j3 b→ai a=ai b:=by
  intro a b hab;rcases(bj a b).mp hab with⟨k,rfl⟩
  apply(QH.mk_eq_mk_iff ℂ _ _ _ _).mpr
  exact⟨1,by simp[bv a k]⟩
 let ι:X→QH ℂ (Fin (N+1)→ℂ) :=
  fun x=>ai (a3 x).choose
 have ac:∀ a:C₁ × C₂,ι (j3 a)=ai a :=
  fun a=>ce _ a (a3 (j3 a)).choose_spec
 have cz:QO ι:=by
  intro eh ei hx;rcases a3 eh with⟨⟨p₁,ad⟩,rfl⟩;rcases a3 ei with⟨⟨p₂,ae⟩,rfl⟩;rw[ac,ac] at hx;rcases(QH.mk_eq_mk_iff ℂ _ _ _ _).mp hx with⟨u,hu⟩;set c:ℂ:=(u:ℂ);have hc:c≠0:=u.ne_zero;let d:ℂ:=XL (XM c/4)
  have dz:d^4=c:=by
   simp only[d,←ZF,
    show((4:ℕ):ℂ)*(XM c/4)=XM c by push_cast;ring,
    exp_log hc]
  have dj:d≠0:=fun h0=>hc (by rw[←dz,h0,zero_pow (by norm_num)]);let y₁:M→ℂ:=J (E₁.qH p₁) (E₂.qH ad);let y₂:M→ℂ:=fun m=>d*J (E₁.qH p₂) (E₂.qH ae) m
  have cw:∀ q:Idx,(∏ r:Fin 4,y₁ (q.1 r))=∏ r:Fin 4,y₂ (q.1 r):=by
   intro q;have hq:=(Xb hu (o q)).symm;simp only[O,vU,Units.smul_def,Xc,y₁,y₂,Zu,Zt,card_univ,Zx,dz] at hq ⊢;exact hq
  have an:∀ m:M,y₁ m=0↔y₂ m=0:=fun m=>by
   have h:=cw (a2 m);simp only[a2,Zt,card_univ,Zx] at h
   exact⟨fun h1=>X1 (by rw[←h,h1,zero_pow (by norm_num)]),
    fun h2=>X1 (by rw[h,h2,zero_pow (by norm_num)])⟩
  rcases E₁.has_wt0 p₁ with⟨a₀,ha₀_wt,ha₀_ne⟩;rcases E₂.has_wt0 ad with⟨b₀,a4,a7⟩;rcases bh p₁ with⟨a₁,c8,c7⟩;let m₀:M:=(a₀,b₀);let m₁:M:=(a₁,b₀);have ah:D m₀=0:=by simp[D,m₀,ha₀_wt,a4]
  have a5:D m₁=1∨D m₁=3:=by simpa[D,m₁,a4] using c8
  have aq:y₁ m₀≠0:=QV ha₀_ne a7;have a6:y₂ m₀≠0:=fun h=>aq ((an m₀).mpr h)
  have hrat0:(y₁ m₀/y₂ m₀)^4=1:=by
   rw[J4,div_eq_one_iff_eq (QU 4 a6)];simpa[a2] using cw (a2 m₀)
  rcases aa hrat0 with⟨s₀,hs₀⟩;let a1:M→ℂ:=fun m=>I^s₀.val*y₂ m
  have cx:∀ q:Idx,(∏ r:Fin 4,y₁ (q.1 r))=∏ r:Fin 4,a1 (q.1 r):=fun q=>by
   have hI4:(I^s₀.val)^4=1:=by
    rw[←XY,XP,XY,Qn,XZ]
   simp only[a1,Zu,Zt,card_univ,Zx,hI4,XW,cw q]
  have bp:a1 m₀=y₁ m₀:=by
   simp only[a1,←hs₀,Q4 _ a6]
  have bo:y₁ m₁≠0:=QV c7 a7
  have ab:a1 m₁≠0 :=
   QV (QU _ Qo) (fun h=>bo ((an m₁).mpr h))
  have dq:(y₁ m₁/a1 m₁)^4=1:=by
   rw[J4,div_eq_one_iff_eq (QU 4 ab)];simpa[a2] using cx (a2 m₁)
  rcases aa dq with⟨s₁,hs₁⟩
  have b3:y₁ m₁=I^s₁.val*a1 m₁ :=
   (J2 ab).mp hs₁
  let kz:vS 4:=s₁*D m₁
  have ca:kz*D m₁=s₁:=by
   simp only[kz,XQ,b1 a5,XX]
  have c4:∀ m:M,a1 m=I^((-kz)*D m).val*y₁ m:=by
   intro m;rcases cs m₀ m₁ m ah a5 with⟨q,hq⟩;set e:vS 4:=-(D m)*D m₁;have heq:=(hq y₁).symm.trans ((cx q).trans (hq a1));rw[bp] at heq
   have b6:y₁ m*y₁ m₁^e.val=a1 m*a1 m₁^e.val :=
    Zg (QU _ aq) heq
   rw[b3,XV] at b6
   have c9:(I^s₁.val)^e.val*y₁ m=a1 m :=
    Zg (QU e.val ab) (by
     calc
      (I^s₁.val)^e.val*y₁ m*a1 m₁^e.val
       = y₁ m*((I^s₁.val)^e.val*a1 m₁^e.val):=by ring
      _=a1 m*a1 m₁^e.val:=b6)
   rw[←c9];congr 1
   have ef:(-kz)*D m=(e.val:vS 4)*s₁:=by
    have cn:(e.val:vS 4)=-D m*D m₁:=vS.natCast_zmod_val e
    calc
     (-kz)*D m=(-D m*D m₁)*(kz*D m₁):=by rw[XQ (-D m),mul_left_comm (D m₁),b1 a5];ring
     _=(e.val:vS 4)*s₁:=by rw[cn,ca]
   rw[ef,←XY,XP s₁.val e.val]
   have hval:(e.val*s₁.val) % 4=((e.val:vS 4)*s₁).val:=by
    simp[vS.val_mul]
   conv_lhs=>rw[←Nat.div_add_mod (e.val*s₁.val) 4]
   rw[pow_add,XY,Qn,XZ,XW,hval]
  let kf:Fin 4:=⟨(-kz).val,(-kz).val_lt⟩;have b7:(kf.val:vS 4)=-kz:=by simp[kf]
  have c3:I^s₀.val*d≠0 :=
   QV (QU _ Qo) dj
  have cf:E₂.qH ae b₀≠0 :=
   Z7 (Z7 a6)
  have cd:E₁.qH p₂ a₀≠0 :=
   Z8 (Z7 a6)
  have dn:(aj^[kf.val]) p₁=p₂:=by
   refine E₁.inj ⟨I^s₀.val*d*(E₂.qH ae b₀/E₂.qH ad b₀),QV c3 (QW cf a7),funext fun a=>?_⟩
   have h:=c4 (a,b₀);simp only[a1,y₂,y₁,J,D,a4,ZM] at h;simp only[z3,b7,vU,Xc]
   have h1:I^(-kz*E₁.wt a).val*E₁.qH p₁ a*E₂.qH ad b₀ =
     I^s₀.val*d*E₂.qH ae b₀*E₁.qH p₂ a:=by
    linear_combination -h
   apply Zg a7
   calc
    I^(-kz*E₁.wt a).val*E₁.qH p₁ a*E₂.qH ad b₀
     = I^s₀.val*d*E₂.qH ae b₀*E₁.qH p₂ a:=h1
    _=I^s₀.val*d*(E₂.qH ae b₀/E₂.qH ad b₀) *
       E₁.qH p₂ a*E₂.qH ad b₀:=by field_simp[a7]
  have dp:(ak^[kf.val]) ad=ae:=by
   refine E₂.inj ⟨I^s₀.val*d*(E₁.qH p₂ a₀/E₁.qH p₁ a₀),QV c3 (QW cd ha₀_ne),funext fun b=>?_⟩
   have h:=c4 (a₀,b);simp only[a1,y₂,y₁,J,D,ha₀_wt,ZN] at h;simp only[z3,b7,vU,Xc]
   have h1:I^(-kz*E₂.wt b).val*E₂.qH ad b*E₁.qH p₁ a₀ =
     I^s₀.val*d*E₁.qH p₂ a₀*E₂.qH ae b:=by
    linear_combination -h
   apply Zg ha₀_ne
   calc
    I^(-kz*E₂.wt b).val*E₂.qH ad b*E₁.qH p₁ a₀
     = I^s₀.val*d*E₁.qH p₂ a₀*E₂.qH ae b:=h1
    _=I^s₀.val*d*(E₁.qH p₂ a₀/E₁.qH p₁ a₀) *
       E₂.qH ae b*E₁.qH p₁ a₀:=by field_simp[ha₀_ne]
  exact(bj (p₁,ad) (p₂,ae)).mpr ⟨kf,Prod.ext dn dp⟩
 have cy:∀(x:X) (k:Fin (N+1)),(ι x).rep k≠0 →(∀ᶠ y in vP x,(ι y).rep k≠0) ∧QA (QF ℂ (Fin 2→ℂ)) (QF ℂ (Fin N→ℂ)) ((fun (p:QH ℂ (Fin (N+1)→ℂ)) (j:Fin N) =>
     p.rep (k.succAbove j)/p.rep k)∘ι) x ∧
   QO (vO (QF ℂ (Fin 2→ℂ)) (QF ℂ (Fin N→ℂ)) ((fun (p:QH ℂ (Fin (N+1)→ℂ)) (j:Fin N) =>
      p.rep (k.succAbove j)/p.rep k)∘ι) x):=by
  intro x k hxk;rcases a3 x with⟨⟨p,q⟩,rfl⟩
  rcases d8 (p,q) with
   ⟨e,he_atlas,r₁,r₂,hr₁p,hr₂p,hr₁le,hr₂le,he_tgt,hmem_src,he0,he_symm⟩
  rcases zu ct b8 E₁ p with
   ⟨ρ₁,a₀,a₁,f₁,hρ₁p,_,ha₀_wt,hf₁ca,hf₁_one,hf₁_lift,hf₁_d⟩
  rcases zu cu cg E₂ q with
   ⟨ρ₂,b₀,b₁,f₂,hρ₂p,_,a4,hf₂ca,hf₂_one,hf₂_lift,hf₂_d⟩
  let s₁:=min r₁ ρ₁;let s₂:=min r₂ ρ₂;have dc:0<s₁:=ZS hr₁p hρ₁p;have dd:0<s₂:=ZS hr₂p hρ₂p
  let W:Set (Fin 2→ℂ) :=
   {z|z 0∈vM 0 s₁∧z 1∈vM 0 s₂}
  have hWo:QN W:=by
   have h0:QN {z:Fin 2→ℂ|z 0∈vM 0 s₁} :=
    Qg.preimage (Xv (0:Fin 2))
   have h1:QN {z:Fin 2→ℂ|z 1∈vM 0 s₂} :=
    Qg.preimage (Xv (1:Fin 2))
   exact h0.inter h1
  have c6:(0:Fin 2→ℂ)∈W :=
   ⟨Qe dc,Qe dd⟩
  let G (l:Fin (N+1)) (z:Fin 2→ℂ):ℂ :=
   a0 (J (f₁ (z 0)) (f₂ (z 1))) l
  have ba:∀ z∈W,∃ c:ℂ,c≠0∧(ι (e.symm z)).rep=c•(fun l=>G l z):=by
   intro z hz;rcases hf₁_lift (z 0) (Qd (XF _ _) hz.1) with⟨c₁,hc₁,bb⟩;rcases hf₂_lift (z 1) (Qd (XF _ _) hz.2) with⟨c₂,hc₂,bc⟩;rw[he_symm z,ac]
   rcases jy (am ((af p).symm (z 0),(ag q).symm (z 1))) with
    ⟨c₀,hc₀,hce₀⟩
   refine⟨c₀*(c₁*c₂)^4,QV hc₀ (QU 4 (QV hc₁ hc₂)),funext fun l=>?_⟩
   rw[hce₀];simp only[vU,Xc,G,a0,J,bb,bc]
   have:(∏ r:Fin 4,c₁*f₁ (z 0) ((o.symm l).1 r).1 *(c₂*f₂ (z 1) ((o.symm l).1 r).2)) =(c₁*c₂)^4*∏ r:Fin 4,f₁ (z 0) ((o.symm l).1 r).1 *
      f₂ (z 1) ((o.symm l).1 r).2:=by
    rw[show(fun r:Fin 4=>c₁*f₁ (z 0) ((o.symm l).1 r).1 *
      (c₂*f₂ (z 1) ((o.symm l).1 r).2)) =
     (fun r:Fin 4=>(c₁*c₂)*(f₁ (z 0) ((o.symm l).1 r).1 *
      f₂ (z 1) ((o.symm l).1 r).2)) by ext r;ring,
     Zu,Zt,card_univ,Zx]
   rw[this,XQ]
  have hpr0:Qx ℂ ∞ (fun z:Fin 2→ℂ=>z 0) 0 :=
   (Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) (0:Fin 2)).contDiff.contDiffAt
  have ed:Qx ℂ ∞ (fun z:Fin 2→ℂ=>z 1) 0 :=
   (Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) (1:Fin 2)).contDiff.contDiffAt
  have ax:∀ l:Fin (N+1),Qq ℂ (G l) 0:=fun l=>by
   have hfac:∀ r:Fin 4,Qq ℂ (fun z:Fin 2→ℂ=>f₁ (z 0) ((o.symm l).1 r).1 *
      f₂ (z 1) ((o.symm l).1 r).2) 0:=fun r=>by
    have hd1:Qq ℂ ((fun t=>f₁ t ((o.symm l).1 r).1)∘fun z:Fin 2→ℂ=>z 0) 0 :=
     Qq.comp (0:Fin 2→ℂ) ((hf₁ca _).differentiableAt (by simp)) (hpr0.differentiableAt (by simp))
    have hd2:Qq ℂ ((fun t=>f₂ t ((o.symm l).1 r).2)∘fun z:Fin 2→ℂ=>z 1) 0 :=
     Qq.comp (0:Fin 2→ℂ) ((hf₂ca _).differentiableAt (by simp)) (ed.differentiableAt (by simp))
    exact hd1.mul hd2
   have hprod:∀ s:Finset (Fin 4),Qq ℂ (fun z:Fin 2→ℂ=>∏ r∈s,f₁ (z 0) ((o.symm l).1 r).1 *
      f₂ (z 1) ((o.symm l).1 r).2) 0:=fun s=>by
    induction s using Zw with
    | empty=>simp
    | @insert r s hr ih =>
     have h1:=Qq.mul (hfac r) ih;exact h1.congr_of_eventuallyEq (ZH fun z=>prod_insert hr)
   exact hprod Zs
  have az:e.symm 0=j3 (p,q):=by rw[←he0,e.left_inv hmem_src]
  have c0:G k 0≠0:=by
   rcases ba 0 c6 with⟨c,_,hce⟩;rw[az] at hce;exact Z7 (by rwa[hce] at hxk)
  have d4:∀ᶠ z in vP (0:Fin 2→ℂ),z∈W∧G k z≠0 :=
   X9 (hWo.mem_nhds c6) ((ax k).continuousAt.eventually_ne c0)
  have co:Qu e (j3 (p,q)):=e.continuousOn.continuousAt (e.open_source.mem_nhds hmem_src)
  have cc:∀ᶠ y in vP (j3 (p,q)),(ι y).rep k≠0:=by
   have dk:∀ᶠ y in vP (j3 (p,q)),e y∈W∧G k (e y)≠0 :=
    co.eventually (by rwa[he0])
   filter_upwards[e.open_source.mem_nhds hmem_src,dk] with y hy ⟨hyW,hyG⟩;rcases ba (e y) hyW with⟨c,hc,hce⟩;rw[e.left_inv hy] at hce;rw[hce];exact QV hc hyG
  let φ:X→Fin N→ℂ :=
   (fun (pt:QH ℂ (Fin (N+1)→ℂ)) (j:Fin N) =>pt.rep (k.succAbove j)/pt.rep k)∘ι
  have c5:(φ∘e.symm)=ᶠ[vP (0:Fin 2→ℂ)]
    fun z j=>G (k.succAbove j) z/G k z:=by
   filter_upwards[d4] with z ⟨hzW,_⟩;rcases ba z hzW with⟨c,hc,hce⟩;ext j;simp only[QR,φ,hce,vU,Xc,mul_div_mul_left _ _ hc]
  have b9:∀ l:Fin (N+1),Qy (fun z=>G l z/G k z) ((G k 0)⁻¹•fderiv ℂ (G l) 0 -
     (G l 0*(G k 0^2)⁻¹)•fderiv ℂ (G k) 0) 0:=fun l=>by
   have hinv:Qy (fun z=>(G k z)⁻¹) (-(G k 0^2)⁻¹•fderiv ℂ (G k) 0) 0 :=
    (hasDerivAt_inv c0).comp_hasFDerivAt (0:Fin 2→ℂ) (ax k).hasFDerivAt
   have hm:=(ax l).hasFDerivAt.mul hinv
   simp_rw [div_eq_mul_inv]
   refine hm.congr_fderiv (Z4.ext fun v=>?_)
   simp only[sub_apply,add_apply,smul_apply,Xc];ring
  have cj:Qq ℂ (φ∘e.symm) 0 :=
   (differentiableAt_pi.mpr fun j=>(b9 (k.succAbove j)).differentiableAt).congr_of_eventuallyEq c5
  have h0t:(0:Fin 2→ℂ)∈e.target:=by
   rw[he_tgt];exact⟨Qe hr₁p,Qe hr₂p⟩
  have cr:QA (QF ℂ (Fin 2→ℂ))
    (QF ℂ (Fin 2→ℂ)) e (j3 (p,q)) :=
   mdifferentiableAt_atlas he_atlas hmem_src
  have cb:QA (QF ℂ (Fin 2→ℂ))
    (QF ℂ (Fin 2→ℂ)) e.symm 0 :=
   mdifferentiableAt_atlas_symm he_atlas h0t
  have du:QA (QF ℂ (Fin 2→ℂ))
    (QF ℂ (Fin N→ℂ)) (φ∘e.symm) 0 :=
   cj.mdifferentiableAt
  have db:QA (QF ℂ (Fin 2→ℂ))
    (QF ℂ (Fin N→ℂ)) φ (j3 (p,q)):=by
   have h1:QA (QF ℂ (Fin 2→ℂ))
     (QF ℂ (Fin N→ℂ)) ((φ∘e.symm)∘e) (j3 (p,q)) :=
    QA.comp (j3 (p,q)) (by rwa[he0]) cr
   refine h1.congr_of_eventuallyEq ?_
   filter_upwards[e.open_source.mem_nhds hmem_src] with y hy;simp only[QR,e.left_inv hy]
  have cp:∀ w:Fin 2→ℂ,fderiv ℂ (φ∘e.symm) 0 w=0→w=0:=by
   intro w hw;set μ:ℂ:=fderiv ℂ (G k) 0 w/G k 0
   have dv:∀ l:Fin (N+1),fderiv ℂ (G l) 0 w=μ*G l 0:=by
    intro l
    by_cases ec:l=k
    · subst ec;exact(Q4 _ c0).symm
    ·
     rcases Fin.exists_succAbove_eq ec with⟨j,rfl⟩
     have hj:fderiv ℂ (fun z=>G (k.succAbove j) z/G k z) 0 w=0:=by
      have h1:=Xb hw j;rw[c5.fderiv_eq] at h1
      have hpi:Qy (fun z (j':Fin N)=>G (k.succAbove j') z/G k z) (Z4.pi fun j' =>
         fderiv ℂ (fun z=>G (k.succAbove j') z/G k z) 0) 0 :=
       hasFDerivAt_pi.mpr fun j' =>(b9 (k.succAbove j')).differentiableAt.hasFDerivAt
      rwa[hpi.fderiv,Z4.pi_apply] at h1
     have au:=Xa (fun L=>L w) (b9 (k.succAbove j)).fderiv;rw[hj] at au;simp only[sub_apply,smul_apply,Xc] at au;simp only[μ];field_simp[c0] at au ⊢;linear_combination -au
   have eg:μ=0:=by
    let d1:=o (a2 (a₀,b₀))
    have hev0:G d1=ᶠ[vP 0] fun _=>(1:ℂ):=by
     filter_upwards[hWo.mem_nhds c6] with z hz;simp only[G,d1,O,a2,J,hf₁_one (z 0) (Qd (XF _ _) hz.1),hf₂_one (z 1) (Qd (XF _ _) hz.2),XX,Finset.prod_const_one]
    have h0:=dv d1;rw[hev0.self_of_nhds,XX,hev0.fderiv_eq,fderiv_const_apply] at h0;exact h0.symm
   have cl:∀ l:Fin (N+1),fderiv ℂ (G l) 0 w=0:=fun l=>by
    rw[dv l,eg,ZP]
   rcases bh p with⟨ao,d7,d6⟩
   have bt:f₁ 0 ao≠0:=by
    rcases hf₁_lift 0 (Qe hρ₁p) with⟨c,_,hce⟩;rw[b8 p] at hce;exact Z7 (by rwa[hce] at d6)
   have al:∀ i:Fin a8,Qy (fun z:Fin 2→ℂ=>f₁ (z 0) i) (vN (fun t=>f₁ t i) 0 •
      Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) 0) 0:=fun i=>by
    exact((hf₁ca i).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt (0:Fin 2→ℂ)
     ((Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) (0:Fin 2)).hasFDerivAt)
   have d9:∀ j:Fin a9,Qy (fun z:Fin 2→ℂ=>f₂ (z 1) j) (vN (fun t=>f₂ t j) 0 •
      Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) 1) 0:=fun j=>by
    exact((hf₂ca j).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt (0:Fin 2→ℂ)
     ((Z4.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) (1:Fin 2)).hasFDerivAt)
   have cm:vN (fun t=>f₁ t ao) 0*w 0=0:=by
    let lo:=o (a2 (ao,b₀))
    have e8:G lo=ᶠ[vP 0] fun z=>(f₁ (z 0) ao)^4:=by
     filter_upwards[hWo.mem_nhds c6] with z hz;simp only[G,lo,O,a2,J,hf₂_one (z 1) (Qd (XF _ _) hz.2),XX,Zt,card_univ,Zx]
    have h0:=cl lo;rw[e8.fderiv_eq,((al ao).pow 4).fderiv] at h0;simp only[smul_apply,Z4.proj_apply,Q5,Xc,Nat.cast_ofNat] at h0
    have h4ne:(4:ℂ)*f₁ 0 ao^3≠0 :=
     QV (by norm_num) (QU 3 bt)
    exact(X0.mp (by linear_combination h0)).resolve_left h4ne
   have bi:∀ m:ℕ,
     fderiv ℂ (fun z:Fin 2→ℂ=>(f₁ (z 0) ao)^m) 0 w=0:=fun m=>by
    rcases m with _|m
    · simp
    ·
     rw[((al ao).pow (m+1)).fderiv]
     simp only[smul_apply,Z4.proj_apply,Q5,Xc];simp only[cm,ZO]
   have ah:D (a₀,b₀)=0:=by simp[D,ha₀_wt,a4]
   have a5:D (ao,b₀)=1∨D (ao,b₀)=3:=by simpa[D,a4] using d7
   have hw0:w 0=0:=by
    rcases cs (a₀,b₀) (ao,b₀) (a₁,b₀) ah a5 with⟨q1,hq1⟩;set e1:ℕ:=(-(D (a₁,b₀))*D (ao,b₀)).val
    have hev1:G (o q1)=ᶠ[vP 0] fun z=>f₁ (z 0) a₁*(f₁ (z 0) ao)^e1:=by
     filter_upwards[hWo.mem_nhds c6] with z hz;dsimp only[G];rw[O,hq1];simp only[J,hf₁_one (z 0) (Qd (XF _ _) hz.1),hf₂_one (z 1) (Qd (XF _ _) hz.2),XX,XZ]
    have h0:=cl (o q1);have ay:=((al ao).pow e1)
    have bs:Qy (fun z:Fin 2→ℂ=>f₁ (z 0) a₁*f₁ (z 0) ao^e1) _ 0 :=
     (al a₁).mul ay
    rw[hev1.fderiv_eq,bs.fderiv] at h0;simp only[add_apply,smul_apply,Z4.proj_apply,Xc,←ay.fderiv,bi e1,ZO] at h0
    have hne:f₁ 0 ao^e1*vN (fun t=>f₁ t a₁) 0≠0 :=
     QV (QU e1 bt) hf₁_d
    exact(X0.mp (by linear_combination h0)).resolve_left hne
   have hw1:w 1=0:=by
    rcases cs (a₀,b₀) (ao,b₀) (a₀,b₁) ah a5 with⟨q2,hq2⟩;set e2:ℕ:=(-(D (a₀,b₁))*D (ao,b₀)).val
    have hev2:G (o q2)=ᶠ[vP 0] fun z=>f₂ (z 1) b₁*(f₁ (z 0) ao)^e2:=by
     filter_upwards[hWo.mem_nhds c6] with z hz;dsimp only[G];rw[O,hq2];simp only[J,hf₁_one (z 0) (Qd (XF _ _) hz.1),hf₂_one (z 1) (Qd (XF _ _) hz.2),XW,XX,XZ]
    have h0:=cl (o q2);have ay:=((al ao).pow e2)
    have bs:Qy (fun z:Fin 2→ℂ=>f₂ (z 1) b₁*f₁ (z 0) ao^e2) _ 0 :=
     (d9 b₁).mul ay
    rw[hev2.fderiv_eq,bs.fderiv] at h0;simp only[add_apply,smul_apply,Z4.proj_apply,Xc,←ay.fderiv,bi e2,ZO] at h0
    have hne:f₁ 0 ao^e2*vN (fun t=>f₂ t b₁) 0≠0 :=
     QV (QU e2 bt) hf₂_d
    exact(X0.mp (by linear_combination h0)).resolve_left hne
   ext i;fin_cases i
   · exact hw0
   · exact hw1
  have cq:QO (vO (QF ℂ (Fin 2→ℂ))
     (QF ℂ (Fin N→ℂ)) φ (j3 (p,q))):=by
   set L:=vO (QF ℂ (Fin 2→ℂ)) (QF ℂ (Fin N→ℂ)) φ (j3 (p,q))
   have e9:∀ v,L v=0→v=0:=by
    intro v hv;set Le:=vO (QF ℂ (Fin 2→ℂ)) (QF ℂ (Fin 2→ℂ)) e (j3 (p,q))
    have c2:(vO (QF ℂ (Fin 2→ℂ))
      (QF ℂ (Fin 2→ℂ)) e.symm (e (j3 (p,q)))) (Le v)=v:=by
     have hc:=Xa (fun T=>T v)
      (mfderiv_comp (j3 (p,q)) (by rwa[he0]:QA _ _ e.symm (e _)) cr)
     have hid:(e.symm∘e)=ᶠ[vP (j3 (p,q))] id:=by
      filter_upwards[e.open_source.mem_nhds hmem_src] with y hy;exact e.left_inv hy
     rw[hid.mfderiv_eq,mfderiv_id] at hc;exact hc.symm
    have ea:Le v=0:=by
     apply cp (show Fin 2→ℂ from Le v)
     rw[←mfderiv_eq_fderiv]
     have hc:=Xa (fun T=>T (Le v))
      (mfderiv_comp (0:Fin 2→ℂ) (by rwa[az]:QA _ _ φ (e.symm 0))
       cb)
     have da:(vO (QF ℂ (Fin 2→ℂ))
       (QF ℂ (Fin 2→ℂ)) e.symm 0) (Le v)=v:=by
      have h:=c2;rw[he0] at h;exact h
     have dy:(vO (QF ℂ (Fin 2→ℂ)) (QF ℂ (Fin N→ℂ)) φ (e.symm 0)) ((vO (QF ℂ (Fin 2→ℂ))
        (QF ℂ (Fin 2→ℂ)) e.symm 0) (Le v)) =
       (vO (QF ℂ (Fin 2→ℂ))
        (QF ℂ (Fin N→ℂ)) (φ∘e.symm) 0) (Le v):=hc.symm
     rw[da] at dy
     have el:(vO (QF ℂ (Fin 2→ℂ))
       (QF ℂ (Fin N→ℂ)) φ (e.symm 0)) v=0:=by
      rw[az];exact hv
     exact dy.symm.trans el
    exact c2.symm.trans (by rw[ea,map_zero];rfl)
   intro v₁ v₂ h12;exact QZ.mp (e9 (v₁-v₂) (by rw[L.map_sub,h12,XR]))
  exact⟨cc,db,cq⟩
 let S:Set (vT (Fin (N+1)) ℂ) :=
  {P|(∃ deg:ℕ,P.IsHomogeneous deg) ∧∀ a:C₁ × C₂,vT.eval (a0 (J (E₁.qH a.1) (E₂.qH a.2))) P=0}
 refine⟨N,ι,S,cz,cy,fun _ hP=>hP.1,Set.ext fun pt=>⟨?_,?_⟩⟩
 ·
  rintro ⟨x,rfl⟩
  rcases a3 x with⟨a,rfl⟩;intro P ⟨⟨deg,hdeg⟩,hzero⟩;rw[ac a];rcases jy (am a) with⟨c,_,hce⟩;rw[hce,zj hdeg,hzero a,ZO]
 ·
  intro hpt
  have b0:∀ u:List Idx,vT.IsHomogeneous
     ((u.map fun q=>(vT.X (o q):vT (Fin (N+1)) ℂ)).prod) u.length:=by
   intro u;induction u with
   | nil =>
    intro μ hμ;dsimp at hμ
    have h0:μ=0:=by
     by_contra h;rw[List.map_nil,List.prod_nil,vT.coeff_one,Za (Ne.symm h)] at hμ;exact hμ rfl
    subst h0;simp
   | cons q u ih =>
    simpa[List.map_cons,List.prod_cons,List.length_cons,ZJ 1 u.length] using (vT.isHomogeneous_X ℂ (o q)).mul ih
  have ap:∀(v:Fin (N+1)→ℂ) (u:List Idx),vT.eval v ((u.map fun q=>(vT.X (o q):vT (Fin (N+1)) ℂ)).prod) =
     (u.map fun q=>v (o q)).prod:=by
   intro v u;induction u with
   | nil=>simp
   | cons q u ih=>simp[ih]
  have bu:∀(y:M→ℂ) (u:List Idx),(u.map fun q=>a0 y (o q)).prod =∏ m:M,y m^(u.map fun q =>
      (Zs.filter fun r:Fin 4=>q.1 r=m).card).sum:=by
   intro y u;induction u with
   | nil=>simp
   | cons q u ih =>
    rw[List.map_cons,List.prod_cons,ih,O]
    have hq:(∏ r:Fin 4,y (q.1 r)) =
      ∏ m:M,y m^(Zs.filter fun r:Fin 4=>q.1 r=m).card:=by
     simp_rw [←Zt]
     have hfw:=(Finset.prod_fiberwise_of_maps_to (s:=Zs) (t:=Zs) (g:=q.1) (fun _ _=>Xl _) (fun r=>y (q.1 r))).symm
     refine hfw.trans (Xj rfl fun m _=>?_)
     exact Xj rfl fun r hr=>by rw[(Xm.mp hr).2]
    rw[hq,←Zu]
    refine Xj rfl fun m _=>?_
    simp[pow_add]
  rcases jR D (fun q=>pt.rep (o q)) (fun u v eb hcnt=>by
   let P:vT (Fin (N+1)) ℂ :=
    (u.map fun q=>vT.X (o q)).prod -
    (v.map fun q=>vT.X (o q)).prod
   have dh:P.IsHomogeneous u.length :=
    (b0 u).sub (eb▸b0 v)
   have ek:P∈S:=⟨⟨u.length,dh⟩,fun a=>by
    simp only[P,map_sub,ap,bu];rw[Xj rfl fun m _=>by rw[hcnt m],XR]⟩
   have h0:=hpt P ek;simp only[P,map_sub,ap] at h0;exact QZ.mp h0) with⟨y,hy⟩
  have aw:∀{deg:ℕ}(w:vS 4) (F:vT M ℂ),F.IsHomogeneous deg →(∀ μ∈F.support,∑ m:M,(μ m:vS 4)*D m=w) →(∀ a:C₁ × C₂,vT.eval (J (E₁.qH a.1) (E₂.qH a.2)) F=0) →
    vT.eval y F=0:=by
   intro deg w F hdeg hwt ee;rcases jJ D w F hdeg hwt with⟨Q,di,c1⟩;let Q':vT (Fin (N+1)) ℂ:=vT.rename o Q
   have d5:Q'.IsHomogeneous deg:=by
    intro ν b4;have an:ν∈(vT.rename o Q).support:=vT.mem_support_iff.mpr b4
    have himg:ν∈Q.support.image (Zy o):=by
     rwa[←vT.support_rename_of_injective o.injective]
    rcases mem_image.mp himg with⟨μ,hμ,rfl⟩;simpa[Finsupp.weight_apply,Finsupp.sum_mapDomain_index_inj o.injective] using di (vT.mem_support_iff.mp hμ)
   have b5:∀ v:Fin (N+1)→ℂ,
     vT.eval v Q'=vT.eval (fun q=>v (o q)) Q :=
    fun v=>vT.eval_rename o v Q
   have dx:Q'∈S:=⟨⟨deg,d5⟩,fun a=>by
    rw[b5]
    have:(fun q=>a0 (J (E₁.qH a.1) (E₂.qH a.2)) (o q)) =
      fun q=>∏ r:Fin 4,J (E₁.qH a.1) (E₂.qH a.2) (q.1 r) :=
     funext fun q=>O _ q
    rw[this,c1,ee a,zero_pow (by norm_num)]⟩
   have h0:=hpt Q' dx;rw[b5,show(fun q=>pt.rep (o q))=fun q=>∏ r:Fin 4,y (q.1 r) from funext hy,c1] at h0;exact X1 h0
  have dt:∃ mStar:M,y mStar≠0:=by
   by_contra hall;push Not at hall
   apply pt.rep_nonzero;ext k;have hk:=hy (o.symm k);rw[Equiv.apply_symm_apply] at hk;simp[hk,hall]
  rcases dt with⟨⟨aS,bS⟩,hyS⟩
  have bk:∀(a₁ av:Fin a8) (b₁ b₂:Fin a9),
    y (a₁,b₁)*y (av,b₂)=y (a₁,b₂)*y (av,b₁):=by
   intro a₁ av b₁ b₂
   let F:vT M ℂ :=
    vT.X (a₁,b₁)*vT.X (av,b₂) -
    vT.X (a₁,b₂)*vT.X (av,b₁)
   have hdeg:F.IsHomogeneous 2 :=
    ((vT.isHomogeneous_X ℂ _).mul (vT.isHomogeneous_X ℂ _)).sub
    ((vT.isHomogeneous_X ℂ _).mul (vT.isHomogeneous_X ℂ _))
   have bg:∀ m₁ m₂:M,∀ μ ∈((vT.X m₁*vT.X m₂:vT M ℂ)).support,
     ∑ m:M,(μ m:vS 4)*D m=D m₁+D m₂:=by
    intro m₁ m₂ μ hμ
    have em:(vT.X m₁*vT.X m₂:vT M ℂ) =
      vT.monomial (Zz m₁ 1+Zz m₂ 1) 1:=by
     simp[vT.X,vT.monomial_mul]
    rw[em] at hμ
    have hμeq:μ=Zz m₁ 1+Zz m₂ 1:=by
     by_contra hne;rw[vT.mem_support_iff,vT.coeff_monomial,Za (Ne.symm hne)] at hμ;exact hμ rfl
    subst hμeq
    have cv:∀ m₀:M,∑ m:M,((Zz m₀ (1:ℕ) m:ℕ):vS 4)*D m=D m₀:=fun m₀ =>
     sum_eq_single m₀ (fun m _ hm=>by simp[hm.symm]) (fun h=>absurd (Xl m₀) h) |>.trans (by simp)
    simp only[Finsupp.add_apply,Nat.cast_add,add_mul,sum_add_distrib,cv]
   have hwt:∀ μ∈F.support,∑ m:M,(μ m:vS 4)*D m =
     E₁.wt a₁+E₁.wt av+E₂.wt b₁+E₂.wt b₂:=by
    intro μ hμ;rcases Finset.mem_union.mp (vT.support_sub (σ:=M) _ _ hμ) with h1|h2
    · rw[bg _ _ μ h1];simp only[D];ring
    · rw[bg _ _ μ h2];simp only[D];ring
   have h0:=aw (E₁.wt a₁+E₁.wt av+E₂.wt b₁+E₂.wt b₂) F hdeg hwt fun a=>by
    simp only[F,map_sub,map_mul,vT.eval_X,J];ring
   simp only[F,map_sub,map_mul,vT.eval_X] at h0;exact QZ.mp h0
  let v₁:Fin a8→ℂ:=fun a=>y (a,bS);let v₂:Fin a9→ℂ:=fun b=>y (aS,b)/y (aS,bS)
  have df:y=J v₁ v₂:=funext fun ⟨a,b⟩=>by
   simp only[J,v₁,v₂,mul_div_assoc',bk a aS bS b,XC _ hyS]
  have ch:v₁≠0:=fun h=>hyS (Xb h aS)
  have ci:v₂≠0:=fun h =>
   (QX:(1:ℂ)≠0) (by simpa[v₂,J5 hyS] using(Xb h bS).symm)
  have bx:∀ P∈E₁.eqs,vT.eval v₁ P=0:=by
   intro P hP;rcases E₁.kI P hP with⟨deg,w,hdeg,hwt⟩;let emb:Fin a8→M:=fun a=>(a,bS);have Y:QO emb:=fun _ _ h=>Xa Prod.fst h;let F:vT M ℂ:=vT.rename emb P
   have bq:F.IsHomogeneous deg:=by
    intro ν b4;have an:ν∈(vT.rename emb P).support:=vT.mem_support_iff.mpr b4
    have himg:ν∈P.support.image (Zy emb):=by
     rwa[←vT.support_rename_of_injective Y]
    rcases mem_image.mp himg with⟨μ,hμ,rfl⟩;simpa[Finsupp.weight_apply,Finsupp.sum_mapDomain_index_inj Y] using hdeg (vT.mem_support_iff.mp hμ)
   have ck:∀ μ∈F.support,∑ m:M,(μ m:vS 4)*D m =
     w+(deg:vS 4)*E₂.wt bS:=by
    intro μ hμ
    have himg:μ∈P.support.image (Zy emb):=by
     rwa[←vT.support_rename_of_injective Y]
    rcases mem_image.mp himg with⟨ν,b4,rfl⟩;have d0:vT.coeff ν P≠0:=vT.mem_support_iff.mp b4
    have bd:∑ i:Fin a8,ν i=deg:=by
     have h1:∑ i∈ν.support,ν i=deg:=by
      simpa[Finsupp.weight_apply,Finsupp.sum] using hdeg d0
     rw[←h1];exact(vZ (Q1 _) fun i _ hi =>Finsupp.notMem_support_iff.mp hi).symm
    have b2:∑ m:M,((Zy emb ν) m:vS 4)*D m =
      ∑ i:Fin a8,(ν i:vS 4)*D (emb i):=by
     calc
      ∑ m:M,((Zy emb ν) m:vS 4)*D m
       = ∑ m∈Zs.image emb,
         ((Zy emb ν) m:vS 4)*D m:=by
        refine(vZ (Q1 _) fun m _ hm=>?_).symm
        have:m∉(Zy emb ν).support:=fun dl =>
         hm (by
          rcases mem_image.mp (Finsupp.mapDomain_support dl) with⟨i,_,rfl⟩;exact Finset.mem_image_of_mem emb (Xl i))
        simp[Finsupp.notMem_support_iff.mp this]
      _=∑ i:Fin a8,(ν i:vS 4)*D (emb i):=by
        rw[Finset.sum_image fun i _ j _ h=>Y h]
        refine Xk rfl fun i _=>?_
        rw[Finsupp.mapDomain_apply Y]
    rw[b2];simp only[emb,D,mul_add,sum_add_distrib,hwt ν b4,←sum_mul,← Nat.cast_sum,bd]
   have h0:=aw _ F bq ck fun a=>by
    rw[vT.eval_rename]
    have:(J (E₁.qH a.1) (E₂.qH a.2)∘emb)=E₂.qH a.2 bS•E₁.qH a.1 :=
     funext fun i=>by simp[J,emb,XP]
    rw[this,zj hdeg,E₁.eqs_zero a.1 P hP,ZO]
   rwa[vT.eval_rename] at h0
  have bz:∀ Q∈E₂.eqs,vT.eval v₂ Q=0:=by
   intro Q hQ;rcases E₂.kI Q hQ with⟨deg,w,hdeg,hwt⟩;let emb:Fin a9→M:=fun b=>(aS,b);have Y:QO emb:=fun _ _ h=>Xa Prod.snd h;let F:vT M ℂ:=vT.rename emb Q
   have bq:F.IsHomogeneous deg:=by
    intro ν b4;have an:ν∈(vT.rename emb Q).support:=vT.mem_support_iff.mpr b4
    have himg:ν∈Q.support.image (Zy emb):=by
     rwa[←vT.support_rename_of_injective Y]
    rcases mem_image.mp himg with⟨μ,hμ,rfl⟩;simpa[Finsupp.weight_apply,Finsupp.sum_mapDomain_index_inj Y] using hdeg (vT.mem_support_iff.mp hμ)
   have ck:∀ μ∈F.support,∑ m:M,(μ m:vS 4)*D m =
     (deg:vS 4)*E₁.wt aS+w:=by
    intro μ hμ;rw[vT.mem_support_iff] at hμ;have an:μ∈(vT.rename emb Q).support:=vT.mem_support_iff.mpr hμ
    have himg:μ∈Q.support.image (Zy emb):=by
     rwa[←vT.support_rename_of_injective Y]
    rcases mem_image.mp himg with⟨ν,b4,rfl⟩;have d0:vT.coeff ν Q≠0:=vT.mem_support_iff.mp b4
    have bd:∑ j:Fin a9,ν j=deg:=by
     have h1:∑ j∈ν.support,ν j=deg:=by
      simpa[Finsupp.weight_apply,Finsupp.sum] using hdeg d0
     rw[←h1];exact(vZ (Q1 _) fun j _ hj =>Finsupp.notMem_support_iff.mp hj).symm
    have b2:∑ m:M,((Zy emb ν) m:vS 4)*D m =
      ∑ j:Fin a9,(ν j:vS 4)*D (emb j):=by
     calc
      ∑ m:M,((Zy emb ν) m:vS 4)*D m
       = ∑ m∈Zs.image emb,
         ((Zy emb ν) m:vS 4)*D m:=by
        refine(vZ (Q1 _) fun m _ hm=>?_).symm
        have hnot:m∉(Zy emb ν).support:=fun dl =>
         hm (by
          rcases mem_image.mp (Finsupp.mapDomain_support dl) with⟨j,_,rfl⟩;exact Finset.mem_image_of_mem emb (Xl j))
        simp[Finsupp.notMem_support_iff.mp hnot]
      _=∑ j:Fin a9,(ν j:vS 4)*D (emb j):=by
        rw[Finset.sum_image fun i _ j _ h=>Y h]
        refine Xk rfl fun j _=>?_
        rw[Finsupp.mapDomain_apply Y]
    rw[b2];simp only[emb,D,mul_add,sum_add_distrib,hwt ν b4,←sum_mul,← Nat.cast_sum,bd]
   have h0:=aw _ F bq ck fun a=>by
    rw[vT.eval_rename]
    have:(J (E₁.qH a.1) (E₂.qH a.2)∘emb)=E₁.qH a.1 aS•E₂.qH a.2 :=
     funext fun j=>by simp[J,emb]
    rw[this,zj hdeg,E₂.eqs_zero a.2 Q hQ,ZO]
   rw[vT.eval_rename] at h0
   have bn:v₂=(y (aS,bS))⁻¹•(y∘emb) :=
    funext fun b=>by simp[v₂,emb,div_eq_inv_mul]
   rw[bn,zj hdeg,h0,ZO]
  rcases E₁.eqs_complete v₁ ch bx with⟨p₀,c₁,hc₁,bb⟩;rcases E₂.eqs_complete v₂ ci bz with⟨q₀,c₂,hc₂,bc⟩
  refine⟨j3 (p₀,q₀),?_⟩
  rw[ac (p₀,q₀),←pt.mk_rep]
  refine(QH.mk_eq_mk_iff ℂ _ _ _ _).mpr ?_
  have dg:(c₁*c₂)^4≠0:=QU 4 (QV hc₁ hc₂)
  refine⟨Units.mk0 ((c₁*c₂)^4)⁻¹ (Zk dg),funext fun k=>?_⟩
  have hk:=hy (o.symm k);rw[Equiv.apply_symm_apply,df] at hk;simp only[hk,vU,Units.smul_def,Units.val_mk0,Xc,a0,J,bb,bc]
  rw[show(fun r:Fin 4=>c₁*E₁.qH p₀ ((o.symm k).1 r).1 *
    (c₂*E₂.qH q₀ ((o.symm k).1 r).2)) =
   (fun r:Fin 4=>(c₁*c₂)*(E₁.qH p₀ ((o.symm k).1 r).1 *
    E₂.qH q₀ ((o.symm k).1 r).2)) by ext r;ring,
   Zu,Zt,card_univ,Zx,
   inv_mul_cancel_left₀ dg]
private lemma zP {w₀:ℂ}(hw₀:w₀≠0) :∃ δ:ℝ,0<δ∧δ≤‖w₀^2‖∧∀{a w:ℂ},a∈vM (w₀^2) δ→w∈vM w₀ (‖w₀‖/6) →
   w^2=a→w=qB 2 w₀ a:=by
 have hwnp:0<‖w₀^2‖:=X2.mpr (QU 2 hw₀)
 have hc:=continuousAt_iff.mp ((xf (n:=2) hw₀).continuousOn.continuousAt (vL (Qe hwnp)))
  (‖w₀‖/6) (ZQ (X2.mpr hw₀) (by norm_num))
 rcases hc with⟨δ₁,hδ₁,h⟩
 refine⟨min δ₁ ‖w₀^2‖,ZS hδ₁ hwnp,XF _ _,fun {a w} ha hw hwa=>?_⟩
 set u:=qB 2 w₀ a
 have hu:u∈vM w₀ (‖w₀‖/6):=by
  simpa[u,xT hw₀] using h (Qd (XE _ _) ha)
 have heq:(w-u)*(w+u)=0:=by
  have hu2:=z4 (by norm_num:2≠0) hw₀
   (Qd (XF _ _) ha)
  linear_combination hwa-hu2
 rcases X0.mp heq with h1|h2
 · exact QZ.mp h1
 ·
  exfalso
  have hlt1:‖w-w₀‖<‖w₀‖/6:=by simpa[Qh,X6] using hw
  have hlt2:‖u-w₀‖<‖w₀‖/6:=by simpa[Qh,X6] using hu
  have o:2*w₀=-((w-w₀)+(u-w₀)):=by
   have:(w-w₀)+(u-w₀)=(w+u)-2*w₀:=by ring
   rw[this,h2];ring
  have hn:=Xa norm o;rw[Zl,Complex.norm_ofNat,Zo] at hn;linarith[norm_add_le (w-w₀) (u-w₀),X2.mpr hw₀]
private lemma jq {w₀:ℂ}(hw₀:w₀≠0) :∃ δ:ℝ,0<δ∧δ≤‖w₀^8‖∧∀{a w:ℂ},a∈vM (w₀^8) δ→w∈vM w₀ (‖w₀‖/6) →
   w^8=a→w=qB 8 w₀ a:=by
 have hwnp:0<‖w₀^8‖:=X2.mpr (QU 8 hw₀)
 rcases continuousAt_iff.mp ((xf (n:=8) hw₀).continuousOn.continuousAt
  (vL (Qe hwnp)))
  (‖w₀‖/6) (ZQ (X2.mpr hw₀) (by norm_num)) with⟨δ₁,hδ₁,h⟩
 refine⟨min δ₁ ‖w₀^8‖,ZS hδ₁ hwnp,XF _ _,fun {a w} ha hw hwa=>?_⟩
 set u:=qB 8 w₀ a
 have hu:u∈vM w₀ (‖w₀‖/6):=by
  simpa[u,xT hw₀] using h (Qd (XE _ _) ha)
 have hu0:u≠0:=by dsimp[u,qB];exact QV hw₀ (exp_ne_zero _)
 have hlt1:‖w-w₀‖<‖w₀‖/6:=by simpa[Qh,X6] using hw
 have hlt2:‖u-w₀‖<‖w₀‖/6:=by simpa[Qh,X6] using hu
 have Y:5/6*‖w₀‖<‖u‖:=by
  have:=X5 w₀ (w₀-u);rw[sub_sub_cancel,X4] at this;have h2:=norm_add_le u (w₀-u);rw[Q3,X4] at h2;linarith[X2.mpr hw₀]
 have o:‖w/u-1‖<1/2:=by
  have hsub:w/u-1=((w-w₀)-(u-w₀))/u:=by field_simp[hu0];ring
  rw[hsub,Zm,Q7 (X2.mpr hu0)];linarith[X5 (w-w₀) (u-w₀),X2.mpr hw₀]
 have O:u^8=a :=
  z4 (by norm_num:8≠0) hw₀ (Qd (XF _ _) ha)
 have D:(w/u)^8=1:=by
  rw[J4,hwa,←O,J5 (QU 8 hu0)]
 by_contra hne;have hq1:w/u≠1:=fun h1=>hne ((div_eq_one_iff_eq hu0).mp h1);set z:=w/u;have hfac:(z-1)*(z+1)*(z^2+1)*(z^4+1)=0:=by linear_combination D
 have hre1:1/2<z.re:=by
  have:=(Complex.abs_re_le_norm (z-1)).trans_lt o
  simp only[sub_re,one_re,abs_lt] at this;linarith
 have him1:|z.im| < 1/2:=by
  have:=(Complex.abs_im_le_norm (z-1)).trans_lt o
  simpa only[sub_im,one_im,ZK] using this
 rcases X0.mp hfac with h123|h4
 ·
  rcases X0.mp h123 with h12|h3
  ·
   rcases X0.mp h12 with h1|h2
   · exact hq1 (QZ.mp h1)
   ·
    have:z.re=-1:=by simpa using Xa Complex.re (XU h2)
    linarith
  ·
   have:z.re^2-z.im^2=-1:=by
    have:=Xa Complex.re h3;simp[sq] at this;linarith
   nlinarith[ZZ z.re,abs_lt.mp him1]
 ·
  have a0:(z.re^2-z.im^2)^2-4*z.re^2*z.im^2=-1:=by
   have:=Xa Complex.re h4
   rw[show z^4=(z^2)^2 by ring] at this;simp[sq] at this;linarith
  have him2:z.im^2<1/4:=by nlinarith[abs_lt.mp him1]
  have hnorm:z.re^2+z.im^2=1:=by
   have hn:‖z‖^8=1:=by rw[←Zn,D,Zp]
   have J:‖z‖=1:=by
    by_contra h1;rcases lt_or_gt_of_ne h1 with hlt|hgt
    · have:‖z‖^8<1^8:=pow_lt_pow_left₀ hlt (X3 z) (by norm_num);linarith
    · have:(1:ℝ)^8<‖z‖^8:=pow_lt_pow_left₀ hgt ZY (by norm_num);linarith
   have hns:Complex.normSq z=1:=by rw[Complex.normSq_eq_norm_sq,J,XZ]
   simpa[Complex.normSq_apply,sq] using hns
  nlinarith[ZZ (z.re^2-1/2)]
private lemma xc {f:ℂ→ℂ}(hf:Qs ℂ f) (J:∀ ε:ℝ,0<ε→∃ R:ℝ,0<R∧∀ z:ℂ,R≤‖z‖→‖f z‖≤ε) :
  ∀ z:ℂ,f z=0:=by
 rcases J 1 ZX with⟨R,O,hR⟩;rcases(Qm (0:ℂ) R).exists_bound_of_continuousOn hf.continuous.continuousOn with⟨M,hM⟩
 have hbdd:∀ z:ℂ,‖f z‖≤max M 1:=fun z=>by
  by_cases hz:‖z‖≤R
  ·
   exact(hM z (by simpa[Qj,Z6] using hz)).trans
    (Qa _ _)
  · exact(hR z (le_of_not_ge hz)).trans (Qc _ _)
 have o:∀ z:ℂ,f z=f 0:=fun z =>hf.apply_eq_apply_of_bounded (isBounded_iff_subset_closedBall 0 |>.mpr
   ⟨max M 1,Set.forall_mem_range.mpr fun w=>by
    simpa[Qj,Z6] using hbdd w⟩) z 0
 intro z;rw[o z];by_contra hne;rcases J (‖f 0‖/2) (XS (X2.mpr hne)) with⟨R₂,D,hR₂⟩
 have:=hR₂ (R₂:ℂ) (by simp[abs_of_pos D])
 rw[o] at this;linarith[X2.mpr hne]
private lemma qW (S:Finset ℂ) :∀{f:ℂ→ℂ},Qr ℂ f ((S:Set ℂ)ᶜ) →(∀ s∈S,vR (fun z:ℂ=>(z-s)*f z) (vQ s {s}ᶜ) (vP 0)) →
  ∃ F:ℂ→ℂ,Qs ℂ F∧∀ z:ℂ,z∉S→F z=f z:=by
 induction S using Zw with
 | empty =>
  intro f J _;exact⟨f,differentiableOn_univ.mp (by simpa using J),fun _ _=>rfl⟩
 | insert s₀ S hs₀ ih =>
  intro f J a0;let g:ℂ→ℂ:=update f s₀ (Filter.limUnder (vQ s₀ {s₀}ᶜ) f);have a1:QN ((S:Set ℂ)ᶜ):=S.finite_toSet.isClosed.isOpen_compl;have O:((S:Set ℂ)ᶜ)∈vP s₀:=a1.mem_nhds (by simpa using hs₀)
  have D:Qr ℂ f (((S:Set ℂ)ᶜ) \ {s₀}):=fun z hz =>
   J.mono (fun w hw=>by
    simp only[Finset.coe_insert,Set.mem_compl_iff,Set.mem_insert_iff,not_or];exact⟨hw.2,hw.1⟩) z hz
  have ho:(fun z=>f z-f s₀) =o[vQ s₀ {s₀}ᶜ] (fun z=>(z-s₀)⁻¹):=by
   rw[Asymptotics.isLittleO_iff_tendsto']
   ·
    have h0b:vR (fun z:ℂ=>(z-s₀)*f s₀)
      (vQ s₀ {s₀}ᶜ) (vP 0):=by
     have hc:Qv (fun z:ℂ=>(z-s₀)*f s₀) :=
      (continuous_id.sub Xu).mul Xu
     simpa using(hc.tendsto s₀).mono_left Zd
    have hsub:=(a0 s₀ (Finset.mem_insert_self s₀ S)).sub h0b;rw[XR] at hsub
    refine hsub.congr' ?_
    filter_upwards[Ze] with z _;rw[div_inv_eq_mul];ring
   ·
    filter_upwards[Ze] with z hz hinv
    exact absurd (inv_eq_zero.mp hinv) (QY.mpr hz)
  have Y:Qr ℂ g ((S:Set ℂ)ᶜ) :=
   Complex.differentiableOn_update_limUnder_of_isLittleO O (fun z hz=>D z ⟨hz.1,hz.2⟩) ho
  have hg_rem:∀ s∈S,vR (fun z:ℂ=>(z-s)*g z)
    (vQ s {s}ᶜ) (vP 0):=by
   intro s hs;have hne:s≠s₀:=fun h=>hs₀ (h▸hs)
   refine(a0 s (Finset.mem_insert_of_mem hs)).congr' ?_
   filter_upwards[Zd (isOpen_ne.mem_nhds hne)] with z hz;simp[g,QP hz]
  rcases ih Y hg_rem with⟨F,hF,hFeq⟩
  refine⟨F,hF,fun z hz=>?_⟩
  have h1:z≠s₀:=fun h=>hz (h▸Finset.mem_insert_self s₀ S);have h2:z∉S:=fun h=>hz (Finset.mem_insert_of_mem h);rw[hFeq z h2];exact QP h1 _ _
private lemma j5 {f:ℂ→ℂ}{N:ℕ}{z₀:ℂ} (hf:Qs ℂ f) (hgrow:∃ R C:ℝ,1≤R∧0≤C∧∀ z:ℂ,R≤‖z‖→‖f z‖≤C*‖z‖^N) (hjet:∀ k<N+1,QT k f z₀=0) :
  ∀ z:ℂ,f z=0:=by
 have J:∀(m:ℕ) (g:ℂ→ℂ),Qs ℂ g →(∀ k<m,QT k g z₀=0) →
   ∃ h:ℂ→ℂ,Qs ℂ h∧∀ z:ℂ,g z=(z-z₀)^m*h z:=by
  intro m;induction m with
  | zero=>intro g hg _;exact⟨g,hg,fun z=>by simp⟩
  | succ m ih =>
   intro g hg a5;have hg0:g z₀=0:=by simpa using a5 0 (Nat.zero_lt_succ m)
   let g₁:ℂ→ℂ:=dslope g z₀;have o:Qs ℂ g₁:=differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr (differentiableOn_univ.mpr hg))
   have O:∀ z:ℂ,g z=(z-z₀)*g₁ z:=fun z=>by
    simpa[g₁,hg0,Xc] using(sub_smul_dslope g z₀ z).symm
   have a0:∀ k<m,QT k g₁ z₀=0:=by
    intro k hk
    have hgc:Qx ℂ (k+1) g₁ z₀ :=
     o.contDiff.contDiffAt.of_le (by exact_mod_cast le_top)
    have hlc:Qx ℂ (k+1) (fun z:ℂ=>z-z₀) z₀ :=
     contDiffAt_id.sub contDiffAt_const
    have hfn:g=(fun z=>z-z₀)*g₁:=funext O;have h0:QT (k+1) g z₀=0:=a5 (k+1) (Nat.succ_lt_succ hk);rw[hfn,iteratedDeriv_mul hlc hgc] at h0
    have hlin:∀ i:ℕ,QT i (fun z:ℂ=>z-z₀) z₀ =
      if i=1 then 1 else 0:=by
     intro i;rcases i with _|_|i
     · simp
     · simp[iteratedDeriv_succ]
     ·
      rw[iteratedDeriv_succ',iteratedDeriv_succ']
      have hd1:vN (fun z:ℂ=>z-z₀)=fun _=>(1:ℂ) :=
       funext fun z=>by simp
      have hd2:vN (fun _:ℂ=>(1:ℂ))=fun _=>(0:ℂ) :=
       funext fun _=>deriv_const _ _
      rw[hd1,hd2,iteratedDeriv_const];simp
    simp_rw [hlin] at h0
    have h1mem:1∈Finset.range ((k+1)+1) :=
     Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.succ_pos k))
    rw[sum_eq_single 1
     (fun i _ hi=>by simp[hi]) (fun h=>absurd h1mem h)] at h0
    simp only[↓reduceIte,Nat.choose_one_right,XX,Nat.add_sub_cancel] at h0;exact(X0.mp h0).resolve_left (by exact_mod_cast Nat.succ_ne_zero k)
   rcases ih g₁ o a0 with⟨h,a3,D⟩;exact⟨h,a3,fun z=>by rw[O z,D z,pow_succ'];ring⟩
 rcases J (N+1) f hf hjet with⟨h,a3,D⟩;rcases hgrow with⟨R,C,a6,hC0,hR⟩
 have hh0:∀ z:ℂ,h z=0:=by
  refine xc a3 fun ε hε=>?_
  let R':ℝ:=max (max R (2*‖z₀‖+1)) (2^(N+1)*(C+1)/ε);have a1:0<R':=Z2 (Z2 ZX (a6.trans (Qa _ _))) (Qa _ _)
  refine⟨R',a1,fun z hz=>?_⟩
  have a8:R≤‖z‖:=((Qa _ _).trans (Qa _ _)).trans hz
  have a2:‖z‖/2≤‖z-z₀‖:=by
   have h1:2*‖z₀‖+1≤‖z‖:=((Qc _ _).trans (Qa _ _)).trans hz;have htri:=norm_add_le (z-z₀) z₀;rw[sub_add_cancel] at htri;linarith
  have hzp:0<‖z‖:=Z2 a1 hz;have a4:0<‖z-z₀‖:=Z2 (XS hzp) a2
  have hfb:‖z-z₀‖^(N+1)*‖h z‖≤C*‖z‖^N:=by
   rw[←Zn,←Zl,←D z];exact hR z a8
  have a7:(‖z‖/2)^(N+1)*‖h z‖≤C*‖z‖^N :=
   ZU (Zj (Zh (by positivity) a2 _)
    (X3 _)) hfb
  rw[J4,XD,J3 (by positivity),Z1] at a7;have Y:0<‖z‖^N:=pow_pos hzp N
  have h1:‖z‖*‖h z‖≤2^(N+1)*C :=
   le_of_mul_le_mul_left (by linarith:‖z‖^N*(‖z‖*‖h z‖)≤‖z‖^N*(2^(N+1)*C))
    Y
  have h2:2^(N+1)*(C+1)/ε≤‖z‖:=(Qc _ _).trans hz;rw[J3 hε] at h2
  have h3:‖z‖*‖h z‖≤‖z‖*ε:=by
   calc
    ‖z‖*‖h z‖≤2^(N+1)*C:=h1
    _≤2^(N+1)*(C+1):=by gcongr;linarith
    _≤‖z‖*ε:=h2
  exact le_of_mul_le_mul_left h3 hzp
 intro z;rw[D z,hh0 z,ZO]
private lemma xC {C:Type} [QD C] [ConnectedSpace C]{A:qi C}{j:ℕ}(σ:qm A j) (p₀:C) (h0:∀ᶠ z in vP (0:ℂ),σ.coeff p₀ z=0) :
  ∀ p:C,σ.coeff p 0=0:=by
 have o:∀ q:C,(∀ᶠ z in vP (0:ℂ),σ.coeff q z=0) →
   ∀ z∈vM (0:ℂ) (A.qQ q),σ.coeff q z=0:=fun q hq z hz=>by
  have han:QB ℂ (σ.coeff q) (vM 0 (A.qQ q)) :=
   (σ.zo q).analyticOnNhd Qg
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 (A.qQ q)).isPreconnected (Qe (A.qn q)) hq hz
 let Z:Set C:={q|∀ᶠ z in vP (0:ℂ),σ.coeff q z=0}
 have J:QN Z:=by
  rw[isOpen_iff_mem_nhds];intro q hq;have a2:=o q hq;filter_upwards[(A.q3 q).open_source.mem_nhds (A.qp q)] with q' Y
  have hdom:QN ((A.q3 q').target∩(A.q3 q').symm ⁻¹' (A.q3 q).source) :=
   (A.q3 q').continuousOn_invFun.isOpen_inter_preimage (A.q3 q').open_target (A.q3 q).open_source
  have h0m:(0:ℂ)∈(A.q3 q').target∩(A.q3 q').symm ⁻¹' (A.q3 q).source:=by
   refine⟨by rw[A.qd];exact Qe (A.qn q'),?_⟩
   change(A.q3 q').symm 0∈(A.q3 q).source
   rwa[←A.qv q',(A.q3 q').left_inv (A.qp q')]
  filter_upwards[hdom.mem_nhds h0m] with u hu;have hub:u∈vM 0 (A.qQ q'):=by rw[←A.qd];exact hu.1
  have hwb:A.q3 q ((A.q3 q').symm u)∈vM 0 (A.qQ q):=by
   rw[←A.qd];exact(A.q3 q).map_source hu.2
  rw[σ.xM q' q u hub hu.2,a2 _ hwb,ZP]
 have D:QM Z:=by
  rw[←isOpen_compl_iff,isOpen_iff_mem_nhds];intro q hq;filter_upwards[(A.q3 q).open_source.mem_nhds (A.qp q)] with q' Y a3
  apply hq
  have a0:=o q' a3;set w:=A.q3 q q'
  have hwb:w∈vM 0 (A.qQ q):=by
   rw[←A.qd];exact(A.q3 q).map_source Y
  have hdom:QN ((A.q3 q).target∩(A.q3 q).symm ⁻¹' (A.q3 q').source) :=
   (A.q3 q).continuousOn_invFun.isOpen_inter_preimage (A.q3 q).open_target (A.q3 q').open_source
  have a4:w∈(A.q3 q).target∩(A.q3 q).symm ⁻¹' (A.q3 q').source :=
   ⟨(A.q3 q).map_source Y,by
    show(A.q3 q).symm (A.q3 q q')∈(A.q3 q').source
    rw[(A.q3 q).left_inv Y];exact A.qp q'⟩
  have a1:∀ᶠ u in vP w,σ.coeff q u=0:=by
   filter_upwards[hdom.mem_nhds a4] with u hu;have hub:u∈vM 0 (A.qQ q):=by rw[←A.qd];exact hu.1
   have hvb:A.q3 q' ((A.q3 q).symm u)∈vM 0 (A.qQ q'):=by
    rw[←A.qd];exact(A.q3 q').map_source hu.2
   rw[σ.xM q q' u hub hu.2,a0 _ hvb,ZP]
  have han:QB ℂ (σ.coeff q) (vM 0 (A.qQ q)) :=
   (σ.zo q).analyticOnNhd Qg
  have hall:=han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0:ℂ) (A.qQ q)).isPreconnected hwb a1;filter_upwards[vL (Qe (A.qn q))] with u hu;exact hall hu
 have O:Z=Set.univ:=IsClopen.eq_univ ⟨D,J⟩ ⟨p₀,h0⟩;intro p;have hp:p∈Z:=O▸Set.mem_univ p;exact hp.self_of_nhds
private lemma jk {m:ℕ}{r:ℝ}(hr:0<r)
  {g:ℂ→ℂ}(hg:g 0≠0) (hgd:Qr ℂ g (vM 0 r))
  (e:Fin m→ℕ) (he:QO e) :
  QJ ℂ (fun i:Fin m=>fun z:vM (0:ℂ) r=>g z.1*z.1^e i):=by
 rw[XJ];intro c hc
 have hzero:∀ z∈vM (0:ℂ) r,∑ i:Fin m,c i*z^e i=0:=by
  have hgc:Qu g 0 :=
   (hgd.continuousOn).continuousAt (vL (Qe hr))
  have hev:∀ᶠ z in vP (0:ℂ),∑ i:Fin m,c i*z^e i=0:=by
   filter_upwards[vL (Qe hr),hgc.eventually_ne hg] with z hz J;have h0:=Xb hc ⟨z,hz⟩;simp only[Xn,vU,Xc,vV] at h0
   have h1:g z*∑ i:Fin m,c i*z^e i=0:=by
    rw[mul_sum];exact(Xk rfl fun i _=>by ring).trans h0
   exact(X0.mp h1).resolve_left J
  have han:QB ℂ (fun z:ℂ=>∑ i:Fin m,c i*z^e i) (vM 0 r) :=
   (Qr.fun_sum fun i _ =>(Xz.pow (e i)).const_mul (c i)).analyticOnNhd Qg
  exact fun z hz=>han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 r).isPreconnected (Qe hr) hev hz
 have o:∀ n d:ℕ,QT n (fun z:ℂ=>z^d) 0 =
   if n=d then (Nat.factorial d:ℂ) else 0:=by
  intro n d;rw[iteratedDeriv_pow]
  by_cases hlt:d<n
  · rw[Za (by omega),Nat.descFactorial_eq_zero_iff_lt.mpr hlt];simp
  ·
   push Not at hlt
   by_cases heq:n=d
   · subst heq;simp[Nat.descFactorial_self]
   · rw[Za heq,zero_pow (by omega),ZO]
 have D:∀(S:Finset (Fin m)) (n:ℕ),QT n (fun z:ℂ=>∑ i∈S,c i*z^e i) 0 =
    ∑ i∈S,c i*QT n (fun z:ℂ=>z^e i) 0:=by
  intro S n;induction S using Zw with
  | empty=>simp only[Finset.sum_empty,iteratedDeriv_const];split_ifs<;>rfl
  | insert a S ha ih =>
   have hfn:(fun z:ℂ=>∑ i∈insert a S,c i*z^e i) =
     (fun z:ℂ=>c a*z^e a)+(fun z:ℂ=>∑ i∈S,c i*z^e i) :=
    funext fun z=>sum_insert ha
   have hc1:Qx ℂ n (fun z:ℂ=>c a*z^e a) 0 :=
    (contDiff_const.mul (contDiff_id.pow _)).contDiffAt
   have hc2:Qx ℂ n (fun z:ℂ=>∑ i∈S,c i*z^e i) 0 :=
    (ContDiff.sum fun i _=>contDiff_const.mul (contDiff_id.pow _)).contDiffAt
   rw[hfn,iteratedDeriv_add hc1 hc2,iteratedDeriv_const_mul _ (contDiff_id.pow _).contDiffAt,ih,sum_insert ha]
 intro i₀
 have hev0:(fun z:ℂ=>∑ i:Fin m,c i*z^e i)=ᶠ[vP 0] fun _=>(0:ℂ):=by
  filter_upwards[vL (Qe hr)] with z hz;exact hzero z hz
 have hd0:QT (e i₀) (fun z:ℂ=>∑ i:Fin m,c i*z^e i) 0=0:=by
  rw[hev0.iteratedDeriv_eq,iteratedDeriv_const];split_ifs<;>rfl
 rw[D,sum_eq_single i₀
  (fun i _ hi=>by rw[o,Za (fun h=>hi (he h.symm)),ZO])
  (fun h=>absurd (Xl i₀) h),o,Z9 rfl] at hd0
 exact(X0.mp hd0).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
private inductive C2:Type
 | aff (w v:ℂ) (h:v^2=w^8-1):C2
 | inf (b:Bool):C2
private def qS (b:Bool):ℂ:=if b then 1 else -1
private lemma kt (b:Bool):qS b^2=1:=by cases b<;>simp[qS]
private lemma vi (b:Bool):qS b≠0:=by cases b<;>norm_num[qS]
private lemma vb (b:Bool):qS (!b)=-qS b:=by cases b<;>simp[qS]
private def zi:Fin 6→vS 4:=![0,1,2,3,0,2]
private def qa:C2→Fin 6→ℂ
 | .aff w v _=>![1,w,w^2,w^3,w^4,v]
 | .inf b=>![0,0,0,0,1,qS b]
private lemma zB (p:C2):qa p≠0:=by
 intro h;cases p with
 | aff w v hv=>have:=Xb h 0;norm_num[qa] at this
 | inf b=>have:=Xb h 4;simp[qa] at this
private lemma xO (p q:C2) (h:∃ c:ℂ,c≠0∧qa p=c•qa q) :
  p=q:=by
 rcases h with⟨c,hc,heq⟩
 cases p with
 | aff w₁ v₁ h₁ =>
  cases q with
  | aff w₂ v₂ h₂ =>
   have hc1:c=1:=by simpa[qa] using(Xb heq 0).symm
   have hw:w₁=w₂:=by simpa[qa,hc1] using Xb heq 1
   have hv:v₁=v₂:=by simpa[qa,hc1] using Xb heq 5
   subst hw;subst hv;rfl
  | inf b=>have:=Xb heq 0;simp[qa] at this
 | inf b₁ =>
  cases q with
  | aff w₂ v₂ h₂ =>
   have:=Xb heq 0;simp[qa] at this;exact absurd this.symm hc
  | inf b₂ =>
   have hc1:c=1:=by simpa[qa] using(Xb heq 4).symm
   have hs:qS b₁=qS b₂:=by simpa[qa,hc1] using Xb heq 5
   cases b₁<;>cases b₂<;>first|rfl|(exfalso;norm_num[qS] at hs)
private def jp (Z:Fin 6→ℂ):Prop :=
 Z 0*Z 2=Z 1^2∧Z 0*Z 3=Z 1*Z 2∧Z 0*Z 4=Z 2^2 ∧
 Z 1*Z 3=Z 2^2∧Z 1*Z 4=Z 2*Z 3∧Z 2*Z 4=Z 3^2 ∧
 Z 5^2-Z 4^2+Z 0^2=0
private lemma zt (p:C2):jp (qa p):=by
 cases p with
 | aff w v hv =>
  refine⟨?_,?_,?_,?_,?_,?_,?_⟩<;>simp only[qa,Xf,Xg]
  any_goals (ring;done)
  linear_combination hv
 | inf b =>
  refine⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>simp[qa,kt]
private lemma jw (Z:Fin 6→ℂ) (hZ:Z≠0) (h:jp Z) :
  ∃ p:C2,∃ c:ℂ,c≠0∧Z=c•qa p:=by
 rcases h with⟨e0,e1,e2,_,_,e5,e6⟩
 by_cases h0:Z 0≠0
 ·
  set c:=Z 0
  set w:=Z 1/c;set v:=Z 5/c;have hz1:Z 1=c*w:=(XA _ h0).symm;have hz5:Z 5=c*v:=(XA _ h0).symm;have hz2:Z 2=c*w^2:=Zf h0 (by rw[e0,hz1];ring);have hz3:Z 3=c*w^3:=Zf h0 (by rw[e1,hz1,hz2];ring);have hz4:Z 4=c*w^4:=Zf h0 (by rw[e2,hz2];ring)
  have hvw:v^2=w^8-1:=by
   have hc2:c^2≠0:=QU 2 h0
   apply Zf hc2
   have hcalc:c^2*(v^2-(w^8-1))=0:=by
    calc
     c^2*(v^2-(w^8-1))=Z 5^2-Z 4^2+Z 0^2:=by rw[hz5,hz4];ring
     _=0:=e6
   linear_combination hcalc
  refine⟨.aff w v hvw,c,h0,funext fun i=>?_⟩
  fin_cases i<;>simp[qa,c,hz1,hz2,hz3,hz4,hz5]
 ·
  push Not at h0
  have hz1:Z 1=0:=X1 (by rw[←e0,h0,ZP]);have hz2:Z 2=0:=X1 (by rw[←e2,h0,ZP]);have hz3:Z 3=0:=X1 (by rw[←e5,hz2,ZP]);have h54:(Z 5-Z 4)*(Z 5+Z 4)=0:=by rw[h0] at e6;linear_combination e6
  have hz4:Z 4≠0:=fun h4=>hZ (funext fun i=>by
   have hz5:Z 5=0:=X1 (n:=2) (by rw[h0,h4] at e6;linear_combination e6)
   fin_cases i<;>assumption)
  rcases X0.mp h54 with hp|hm
  ·
   refine⟨.inf true,Z 4,hz4,funext fun i=>?_⟩
   fin_cases i<;>simp[qa,qS,h0,hz1,hz2,hz3,QZ.mp hp]
  ·
   refine⟨.inf false,Z 4,hz4,funext fun i=>?_⟩
   fin_cases i<;>simp[qa,qS,h0,hz1,hz2,hz3,XU hm]
private def jN:Fin 7→vT (Fin 6) ℂ :=
 ![vT.X 0*vT.X 2-vT.X 1^2,vT.X 0*vT.X 3-vT.X 1*vT.X 2,vT.X 0*vT.X 4-vT.X 2^2,vT.X 1*vT.X 3-vT.X 2^2,vT.X 1*vT.X 4-vT.X 2*vT.X 3,vT.X 2*vT.X 4-vT.X 3^2,vT.X 5^2-vT.X 4^2+vT.X 0^2]
private lemma kS (Z:Fin 6→ℂ) :
  (∀ k:Fin 7,vT.eval Z (jN k)=0)↔jp Z:=by
 constructor
 ·
  intro h
  exact⟨QZ.mp (by simpa[jN] using h 0),
   QZ.mp (by simpa[jN] using h 1),
   QZ.mp (by simpa[jN] using h 2),
   QZ.mp (by simpa[jN] using h 3),
   QZ.mp (by simpa[jN] using h 4),
   QZ.mp (by simpa[jN] using h 5),
   by simpa[jN] using h 6⟩
 ·
  rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩ k
  fin_cases k<;>simp[jN,h0,h1,h2,h3,h4,h5,h6]
private lemma v7 {n:ℕ}(wt:Fin n→vS 4) (i:Fin n) :
  (vT.X (R:=ℂ) i).IsHomogeneous 1 ∧
   ∀ μ∈(vT.X (R:=ℂ) i).support,∑ k:Fin n,(μ k:vS 4)*wt k=wt i:=by
 refine⟨vT.isHomogeneous_X ℂ i,fun μ hμ=>?_⟩
 rw[vT.mem_support_iff,vT.coeff_X] at hμ;have h:Zz i 1=μ:=by by_contra hne;simp[hne] at hμ
 subst h;simp[Finsupp.single_apply]
private lemma kr {n:ℕ}{wt:Fin n→vS 4}{d₁ d₂:ℕ}{w₁ w₂:vS 4}
  {P Q:vT (Fin n) ℂ}
  (hP:P.IsHomogeneous d₁∧∀ μ∈P.support,∑ k,(μ k:vS 4)*wt k=w₁)
  (hQ:Q.IsHomogeneous d₂∧∀ μ∈Q.support,∑ k,(μ k:vS 4)*wt k=w₂) :
  (P*Q).IsHomogeneous (d₁+d₂) ∧
   ∀ μ∈(P*Q).support,∑ k,(μ k:vS 4)*wt k=w₁+w₂:=by
 refine⟨hP.1.mul hQ.1,fun μ hμ=>?_⟩
 rw[vT.mem_support_iff,vT.coeff_mul] at hμ;rcases Finset.exists_ne_zero_of_sum_ne_zero hμ with⟨⟨μ₁,μ₂⟩,hm,hne⟩;rw[←Finset.mem_antidiagonal.mp hm];simp only[Finsupp.add_apply,Nat.cast_add,add_mul,sum_add_distrib,hP.2 μ₁ (vT.mem_support_iff.mpr (Z8 hne)),hQ.2 μ₂ (vT.mem_support_iff.mpr (Z7 hne))]
private lemma z9 {n:ℕ}{wt:Fin n→vS 4}{d:ℕ}{w:vS 4}
  {P Q:vT (Fin n) ℂ}
  (hP:P.IsHomogeneous d∧∀ μ∈P.support,∑ k,(μ k:vS 4)*wt k=w)
  (hQ:Q.IsHomogeneous d∧∀ μ∈Q.support,∑ k,(μ k:vS 4)*wt k=w) :
  (P-Q).IsHomogeneous d∧∀ μ∈(P-Q).support,∑ k,(μ k:vS 4)*wt k=w :=
 ⟨hP.1.sub hQ.1,fun μ hμ=>by
  rcases Finset.mem_union.mp (vT.support_sub _ _ _ hμ) with h|h
  · exact hP.2 μ h
  · exact hQ.2 μ h⟩
private lemma v0 {n:ℕ}{wt:Fin n→vS 4}{d:ℕ}{w:vS 4}
  {P Q:vT (Fin n) ℂ}
  (hP:P.IsHomogeneous d∧∀ μ∈P.support,∑ k,(μ k:vS 4)*wt k=w)
  (hQ:Q.IsHomogeneous d∧∀ μ∈Q.support,∑ k,(μ k:vS 4)*wt k=w) :
  (P+Q).IsHomogeneous d∧∀ μ∈(P+Q).support,∑ k,(μ k:vS 4)*wt k=w :=
 ⟨hP.1.add hQ.1,fun μ hμ=>by
  rcases Finset.mem_union.mp (vT.support_add hμ) with h|h
  · exact hP.2 μ h
  · exact hQ.2 μ h⟩
private lemma vl (k:Fin 7) :∃ w:vS 4,(jN k).IsHomogeneous 2 ∧
   ∀ μ∈(jN k).support,∑ i:Fin 6,(μ i:vS 4)*zi i=w:=by
 have hx:=v7 zi
 have hsq:∀ i:Fin 6,(vT.X (R:=ℂ) i^2).IsHomogeneous 2 ∧
   ∀ μ∈(vT.X (R:=ℂ) i^2).support,∑ j,(μ j:vS 4)*zi j=zi i+zi i :=
  fun i=>by simpa only[sq] using kr (hx i) (hx i)
 have hmul:∀ i j:Fin 6,(vT.X (R:=ℂ) i*vT.X j).IsHomogeneous 2 ∧∀ μ∈(vT.X (R:=ℂ) i*vT.X j).support,
    ∑ l,(μ l:vS 4)*zi l=zi i+zi j :=
  fun i j=>kr (hx i) (hx j)
 fin_cases k
 ·
  exact⟨2,z9 (by simpa[zi] using hmul 0 2)
   (by convert hsq 1;change(2:vS 4)=1+1;rfl)⟩
 ·
  exact⟨3,z9 (by simpa[zi] using hmul 0 3)
   (by convert hmul 1 2;change(3:vS 4)=1+2;rfl)⟩
 ·
  exact⟨0,z9 (by simpa[zi] using hmul 0 4)
   (by convert hsq 2;change(0:vS 4)=2+2;rfl)⟩
 ·
  exact⟨0,z9 (by convert hmul 1 3;change(0:vS 4)=1+3;rfl)
   (by convert hsq 2;change(0:vS 4)=2+2;rfl)⟩
 ·
  exact⟨1,z9 (by simpa[zi] using hmul 1 4)
   (by convert hmul 2 3;change(1:vS 4)=2+3;rfl)⟩
 ·
  exact⟨2,z9 (by simpa[zi] using hmul 2 4)
   (by convert hsq 3;change(2:vS 4)=3+3;rfl)⟩
 ·
  exact⟨0,v0
   (z9 (by convert hsq 5;change(0:vS 4)=2+2;rfl)
    (by simpa[zi] using hsq 4))
   (by simpa[zi] using hsq 0)⟩
private def jj (p:C2):Fin 6→Fin 6→ℂ:=xj (qa p)
private lemma ks:QO jj:=fun p q h =>xO p q ((jT (zB p) (zB q)).mp h)
private instance vC:QD C2 :=
 QD.induced jj inferInstance
private lemma xk:Topology.IsEmbedding jj :=
 ⟨⟨rfl⟩,ks⟩
private instance vE:T2Space C2:=xk.t2Space
private lemma x9 {X:Type} [QD X]{s:Set X}
  {f:X→C2}{F:X→Fin 6→ℂ}(hFc:Qt F s) (hFne:∀ x∈s,F x≠0)
  (hFeq:∀ x∈s,∃ c:ℂ,c≠0∧F x=c•qa (f x)) :
  Qt f s:=by
 rw[xk.continuousOn_iff]
 refine(zg.comp hFc fun x hx=>hFne x hx).congr fun x hx=>?_
 rcases hFeq x hx with⟨c,hc,h⟩;simp only[QR,jj,←zk hc (qa (f x)),←h]
private instance vx:CompactSpace C2:=by
 rw[←isCompact_univ_iff,xk.isCompact_iff,Set.image_univ]
 have o:XK jj=xj '' {Z:Fin 6→ℂ|Z≠0∧jp Z}:=by
  ext M;constructor
  · rintro ⟨p,rfl⟩;exact⟨qa p,⟨zB p,zt p⟩,rfl⟩
  ·
   rintro ⟨Z,⟨hZ,hE⟩,rfl⟩
   rcases jw Z hZ hE with⟨p,c,hc,rfl⟩;exact⟨p,(zk hc _).symm⟩
 rw[o]
 have D:QM {Z:Fin 6→ℂ|jp Z}:=by
  have hc:∀ i:Fin 6,Qv (fun Z:Fin 6→ℂ=>Z i):=Xv;exact(Jb ((hc 0).mul (hc 2)) ((hc 1).pow 2)).inter ((Jb ((hc 0).mul (hc 3)) ((hc 1).mul (hc 2))).inter ((Jb ((hc 0).mul (hc 4)) ((hc 2).pow 2)).inter ((Jb ((hc 1).mul (hc 3)) ((hc 2).pow 2)).inter ((Jb ((hc 1).mul (hc 4)) ((hc 2).mul (hc 3))).inter ((Jb ((hc 2).mul (hc 4)) ((hc 3).pow 2)).inter (Jb (((hc 5).pow 2).sub ((hc 4).pow 2) |>.add ((hc 0).pow 2)) Xu))))))
 refine j7 D fun c _ Z hZ=>?_
 rcases hZ with⟨e0,e1,e2,e3,e4,e5,e6⟩
 refine⟨?_,?_,?_,?_,?_,?_,?_⟩<;>simp only[vU,Xc]
 · linear_combination c^2*e0
 · linear_combination c^2*e1
 · linear_combination c^2*e2
 · linear_combination c^2*e3
 · linear_combination c^2*e4
 · linear_combination c^2*e5
 · linear_combination c^2*e6
private def qF:C2:=.aff 0 I (by simp)
private instance vp:ConnectedSpace C2:=by
 refine @ConnectedSpace.mk C2 _ ⟨?_⟩ ⟨qF⟩
 suffices hall:∀ p:C2,p∈QL qF by
  exact isPreconnected_of_forall_pair fun x _ y _ =>⟨QL qF,Set.subset_univ _,hall x,hall y,isPreconnected_connectedComponent⟩
 have hjoin:∀{p q:C2}(γ:ℝ→C2),Qt γ (ZA 0 1) →
   γ 0=p→γ 1=q→(p∈QL qF↔q∈QL qF):=by
  intro p q γ hγ hp hq;have hpc:IsPreconnected (γ '' ZA 0 1):=isPreconnected_Icc.image γ hγ;have a9:p∈γ '' ZA 0 1:=⟨0,Set.left_mem_Icc.mpr ZY,hp⟩;have aa:q∈γ '' ZA 0 1:=⟨1,Set.right_mem_Icc.mpr ZY,hq⟩
  have heq:QL p=QL q :=
   connectedComponent_eq (hpc.subset_connectedComponent a9 aa)
  constructor<;>intro h
  · have:=connectedComponent_eq h;exact this▸heq▸mem_connectedComponent
  · have:=connectedComponent_eq h;exact this▸heq.symm▸mem_connectedComponent
 have o:∀(w ε:ℂ) (hw:w^8=1) (hε:ε^2=1),
   C2.aff w 0 (by simp[hw])∈QL qF ∧
   C2.aff 0 (ε*I) (by rw[XV,hε];simp) ∈
    QL qF:=by
  have a1:∀(w ε:ℂ) (hw:w^8=1) (hε:ε^2=1),
    C2.aff w 0 (by simp[hw])∈QL qF ↔
    C2.aff 0 (ε*I) (by rw[XV,hε];simp)∈QL qF:=by
   intro w ε hw hε;let f (t:ℝ):ℝ:=max 0 (1-(1-t)^8)
   have a8:∀ t∈ZA (0:ℝ) 1,f t=1-(1-t)^8:=fun t ht =>
    max_eq_right (by
     have:(1-t)^8≤1^8:=Zh (by linarith[ht.2]) (by linarith[ht.1]) 8
     linarith)
   let γ (t:ℝ):C2 :=
    if ht:t∈ZA (0:ℝ) 1 then
     C2.aff (((1-t:ℝ):ℂ)*w) (ε*I*(vW (f t):ℂ)) (by
      have hsq:((vW (f t):ℝ):ℂ)^2=((1-(1-t)^8:ℝ):ℂ):=by
       rw[←ofReal_pow,Real.sq_sqrt (Qa _ _)];exact Xa _ (a8 t ht)
      rw[XV,XV,hε,I_sq,hsq,XV,hw,←ofReal_pow];push_cast;ring)
    else qF
   refine hjoin γ ?_ (by
    simp only[γ,Set.left_mem_Icc.mpr ZY,↓reduceDIte,f];congr 1
    · simp
    · norm_num) (by
    simp only[γ,Set.right_mem_Icc.mpr ZY,↓reduceDIte,f];congr 1
    · simp
    · norm_num)
   let F (t:ℝ):Fin 6→ℂ :=
    let wt:ℂ:=((1-t:ℝ):ℂ)*w
    ![1,wt,wt^2,wt^3,wt^4,ε*I*(vW (f t):ℂ)]
   refine x9 (F:=F) (Xw.mpr fun i=>?_)
    (fun t _ h=>by have:=Xb h 0;norm_num[F] at this)
    (fun t ht=>⟨1,QX,by simp only[γ,Zb ht,F,qa,one_smul]⟩)
   have hwt:Qv (fun t:ℝ=>((1-t:ℝ):ℂ)*w) :=
    (continuous_ofReal.comp (Xu.sub continuous_id)).mul Xu
   have hvt:Qv (fun t:ℝ=>ε*I*(vW (f t):ℂ)) :=
    Xu.mul (continuous_ofReal.comp (Real.continuous_sqrt.comp (Xu.max (Xu.sub ((Xu.sub continuous_id).pow 8)))))
   fin_cases i<;>exact(by
    dsimp only[F,Xf,Xg];continuity :
    Qv _).continuousOn
  intro w ε hw hε
  have a2:C2.aff 0 (1*I) (by simp)∈QL qF:=by
   convert mem_connectedComponent using 1;simp[qF]
  have a0:C2.aff w 0 (by simp[hw])∈QL qF :=
   (a1 w 1 hw (XZ 2)).mpr a2
  exact⟨a0,(a1 w ε hw hε).mp a0⟩
 have a3:C2.aff 0 (-I) (by simp)∈QL qF:=by
  simpa using(o 1 (-1) (XZ 8) (by norm_num)).2
 have D:∀(w v:ℂ) (h:v^2=w^8-1),
   ¬ ((w^8).im=0∧1≤(w^8).re)→C2.aff w v h∈QL qF:=by
  intro w v h hnot
  have hslit:∀ t∈ZA (0:ℝ) 1,1-(((1-t:ℝ):ℂ)*w)^8∈Qp:=by
   intro t ht;rw[mem_slitPlane_iff]
   by_cases him:(w^8).im=0
   ·
    left
    have hre:(w^8).re<1:=by push Not at hnot;exact hnot him
    have h0t:0≤1-t:=sub_nonneg.mpr ht.2;have ht1:1-t≤1:=sub_le_self 1 ht.1;have hs8:(1-t)^8≤1:=by simpa using Zh h0t ht1 8
    have hcalc:(1-(((1-t:ℝ):ℂ)*w)^8).re=1-(1-t)^8*(w^8).re:=by
     rw[XV,←ofReal_pow,sub_re,one_re,mul_re,ofReal_re,ofReal_im,ZP,ZK]
    rw[hcalc]
    by_cases hp:0≤(w^8).re
    · nlinarith[J0 h0t 8]
    · nlinarith[J0 h0t 8]
   ·
    by_cases ht1:t=1
    · left;subst ht1;simp
    ·
     right
     have hlt:t<1:=lt_of_le_of_ne ht.2 ht1;have hsp:0<(1-t)^8:=pow_pos (sub_pos.mpr hlt) 8;rw[XV,←ofReal_pow,sub_im,one_im,ZL,Q8,mul_im,ofReal_re,ofReal_im,ZP,ZM];exact QV (ZW hsp) him
  let u (t:ℝ):ℂ :=
   I*XL (XM (1-(((1-t:ℝ):ℂ)*w)^8)/2)
  have a5:∀ t∈ZA (0:ℝ) 1,u t^2=(((1-t:ℝ):ℂ)*w)^8-1:=fun t ht=>by
   dsimp only[u];rw[XV,I_sq,←ZF,show((2:ℕ):ℂ)*(XM (1-(((1-t:ℝ):ℂ)*w)^8)/2) =
     XM (1-(((1-t:ℝ):ℂ)*w)^8) by push_cast;ring,
    exp_log (Complex.slitPlane_ne_zero (hslit t ht))];ring
  have hsign:∃ ε:ℂ,(ε=1∨ε=-1)∧v=ε*u 0:=by
   have h0:(v-u 0)*(v+u 0)=0:=by
    have:=a5 0 (Set.left_mem_Icc.mpr ZY);simp at this;linear_combination h-this
   rcases X0.mp h0 with h1|h2
   · exact⟨1,ZC rfl,by simp[QZ.mp h1]⟩
   · exact⟨-1,ZD rfl,by simp[XU h2]⟩
  rcases hsign with⟨ε,hε,a6⟩;have hε2:ε^2=1:=by rcases hε with rfl|rfl<;>norm_num
  let γ (t:ℝ):C2 :=
   if ht:t∈ZA (0:ℝ) 1 then
    C2.aff (((1-t:ℝ):ℂ)*w) (ε*u t) (by rw[XV,hε2,XW,a5 t ht])
   else qF
  have huc:Qt u (ZA 0 1):=fun t ht=>by
   have hg:Qv (fun s:ℝ=>1-(((1-s:ℝ):ℂ)*w)^8) :=
    Xu.sub (((continuous_ofReal.comp (Xu.sub continuous_id)).mul Xu).pow 8)
   exact(Xt.mul ((hg.continuousAt.clog (hslit t ht)).div_const 2).cexp).continuousWithinAt
  have hγc:Qt γ (ZA 0 1):=by
   let F (t:ℝ):Fin 6→ℂ :=
    let wt:ℂ:=((1-t:ℝ):ℂ)*w
    ![1,wt,wt^2,wt^3,wt^4,ε*u t]
   refine x9 (F:=F) (Xw.mpr fun i=>?_)
    (fun t _ h=>by have:=Xb h 0;norm_num[F] at this)
    (fun t ht=>⟨1,QX,by simp only[γ,Zb ht,F,qa,one_smul]⟩)
   have hwt:Qt (fun t:ℝ=>((1-t:ℝ):ℂ)*w) (ZA 0 1) :=
    ((continuous_ofReal.comp (Xu.sub continuous_id)).mul Xu).continuousOn
   fin_cases i<;>dsimp only[F,Xf,Xg]
   · exact Z5
   · exact hwt
   · exact hwt.pow 2
   · exact hwt.pow 3
   · exact hwt.pow 4
   · exact Z5.mul huc
  have hγ0:γ 0=C2.aff w v h:=by
   simp only[γ,Set.left_mem_Icc.mpr ZY,↓reduceDIte];congr 1
   · simp
   · exact a6.symm
  have hγ1:γ 1=C2.aff 0 (ε*I) (by rw[XV,hε2];simp):=by
   simp only[γ,Set.right_mem_Icc.mpr ZY,↓reduceDIte];congr 1<;>simp[u]
  rw[hjoin γ hγc hγ0 hγ1];rcases hε with rfl|rfl
  · convert (mem_connectedComponent (x:=qF)) using 1;simp[qF]
  · simpa using a3
 have a7:∀(w v:ℂ) (h:v^2=w^8-1),C2.aff w v h∈QL qF:=by
  intro w v h
  by_cases J:(w^8).im=0∧1≤(w^8).re
  ·
   rcases eq_or_lt_of_le J.2 with h1|hgt
   ·
    have hw8:w^8=1:=Complex.ext h1.symm J.1
    have hv0:v=0:=X1 (by rw[h,hw8,XR]);subst hv0;exact(o w 1 hw8 (XZ 2)).1
   ·
    have hslit:∀ t∈ZA (0:ℝ) 1,(w*XL (I*((t*(Real.pi/16):ℝ):ℂ)))^8-1 ∈
       Qp:=by
     intro t ht;rw[XV,←ZF]
     have ab:((8:ℕ):ℂ)*(I*((t*(Real.pi/16):ℝ):ℂ)) =
       ((t*(Real.pi/2):ℝ):ℂ)*I:=by push_cast;ring
     have ae:w^8=((w^8).re:ℂ):=Complex.ext rfl (by simp[J.1]);rw[ab,ae,mem_slitPlane_iff]
     by_cases ht0:t=0
     · left;subst ht0;simp;linarith
     ·
      right
      simp only[sub_im,mul_im,ofReal_re,ofReal_im,Complex.exp_ofReal_mul_I_im,ZP,ZM,one_im,ZK]
      have ac:0<Real.sin (t*(Real.pi/2)) :=
       Real.sin_pos_of_pos_of_lt_pi (ZR (lt_of_le_of_ne ht.1 (Ne.symm ht0))
        (by positivity)) (by nlinarith[ht.2,Real.pi_pos])
      exact ZW (ZR (by linarith) ac)
    let wt (t:ℝ):ℂ:=w*XL (I*((t*(Real.pi/16):ℝ):ℂ));let ut (t:ℝ):ℂ:=XL (XM (wt t^8-1)/2)
    have Y:∀ t∈ZA (0:ℝ) 1,ut t^2=wt t^8-1:=fun t ht=>by
     simp only[ut,←ZF]
     rw[show((2:ℕ):ℂ)*(XM (wt t^8-1)/2) =
       XM (wt t^8-1) by push_cast;ring,
      exp_log (Complex.slitPlane_ne_zero (hslit t ht))]
    have hsign:∃ ε:ℂ,ε^2=1∧v=ε*ut 0:=by
     have h0:(v-ut 0)*(v+ut 0)=0:=by
      have:=Y 0 (Set.left_mem_Icc.mpr ZY);simp[wt] at this;linear_combination h-this
     rcases X0.mp h0 with h1|h2
     · exact⟨1,(XZ 2),by simp[QZ.mp h1]⟩
     · exact⟨-1,by norm_num,by simp[XU h2]⟩
    rcases hsign with⟨ε,hε2,a6⟩
    let γ (t:ℝ):C2 :=
     if ht:t∈ZA (0:ℝ) 1 then
      C2.aff (wt t) (ε*ut t) (by rw[XV,hε2,XW,Y t ht])
     else qF
    have O:Qv wt:=Xu.mul (continuous_exp.comp (Xu.mul (continuous_ofReal.comp (continuous_id.mul Xu))));have ad:Qt ut (ZA 0 1):=fun t ht =>(((((O.pow 8).sub Xu).continuousAt.clog (hslit t ht)).div_const 2).cexp).continuousWithinAt
    have hγc:Qt γ (ZA 0 1) :=
     x9
      (F:=fun t=>![1,wt t,wt t^2,wt t^3,wt t^4,ε*ut t])
      (Xw.mpr fun i=>by
       fin_cases i<;>dsimp only[Xf,Xg]
       · exact Z5
       · exact O.continuousOn
       · exact(O.pow 2).continuousOn
       · exact(O.pow 3).continuousOn
       · exact(O.pow 4).continuousOn
       · exact Z5.mul ad)
      (fun t _ h=>by have:=Xb h 0;norm_num at this)
      (fun t ht=>⟨1,QX,by simp only[γ,Zb ht,qa,one_smul]⟩)
    have hγ0:γ 0=C2.aff w v h:=by
     simp only[γ,Set.left_mem_Icc.mpr ZY,↓reduceDIte];congr 1
     · simp[wt]
     · exact a6.symm
    have h1mem:(1:ℝ)∈ZA (0:ℝ) 1:=Set.right_mem_Icc.mpr ZY;rw[hjoin γ hγc hγ0 rfl];simp only[γ,h1mem,↓reduceDIte]
    refine D _ _ _ fun ⟨him,_⟩=>?_
    have:(wt 1^8).im=(w^8).re:=by
     simp only[wt,XV,←ZF,XW]
     rw[show((8:ℕ):ℂ)*(I*((Real.pi/16:ℝ):ℂ)) =
       ((Real.pi/2:ℝ):ℂ)*I by push_cast;ring]
     simp[J.1]
    linarith
  · exact D w v h J
 intro p;cases p with
 | aff w v h=>exact a7 w v h
 | inf b =>
  let f (t:ℝ):ℝ:=max 0 (1-(t/2)^8)
  have hfeq:∀ t∈ZA (0:ℝ) 1,f t=1-(t/2)^8:=fun t ht =>
   max_eq_right (by
    have:(t/2)^8≤1^8:=Zh (by linarith[ht.1]) (by linarith[ht.2]) 8
    linarith)
  let γ (t:ℝ):C2 :=
   if ht:t∈ZA (0:ℝ) 1 then
    if ht0:t=0 then C2.inf b
    else
     let s:ℂ:=((t/2:ℝ):ℂ)
     C2.aff s⁻¹ (qS b*(vW (f t):ℂ)*s⁻¹^4) (by
      have hs0:s≠0:=by simp[s,ht0]
      have hsq:((vW (f t):ℝ):ℂ)^2=1-s^8:=by
       rw[←ofReal_pow,Real.sq_sqrt (Qa _ _)]
       have:=Xa ofReal (hfeq t ht)
       simpa[s,f] using this
      rw[XV,XV,kt,XW,hsq];field_simp)
   else qF
  let F (t:ℝ):Fin 6→ℂ :=
   let s:ℂ:=((t/2:ℝ):ℂ)
   ![s^4,s^3,s^2,s,1,qS b*(vW (f t):ℂ)]
  have hγc:Qt γ (ZA 0 1):=by
   refine x9 (F:=F) (Xw.mpr fun i=>?_)
    (fun t _ h=>by have:=Xb h 4;simp[F] at this) (fun t ht=>?_)
   ·
    have hs:Qv (fun t:ℝ=>((t/2:ℝ):ℂ)) :=
     continuous_ofReal.comp (continuous_id.div_const 2)
    have hvf:Qv (fun t:ℝ=>qS b*(vW (f t):ℂ)) :=
     Xu.mul (continuous_ofReal.comp (Real.continuous_sqrt.comp (Xu.max (Xu.sub ((continuous_id.div_const 2).pow 8)))))
    fin_cases i<;>exact(by
     dsimp only[F,Xf,Xg];continuity :
     Qv _).continuousOn
   ·
    by_cases ht0:t=0
    ·
     refine⟨1,QX,?_⟩
     subst ht0;ext i;fin_cases i<;>simp[F,γ,qa,f]
    ·
     set s:ℂ:=((t/2:ℝ):ℂ)
     have hs0:s≠0:=by simp[s,ht0]
     refine⟨s^4,QU 4 hs0,funext fun i=>?_⟩
     change F t i=((t/2:ℝ):ℂ)^4*qa (γ t) i;simp only[γ,Zb ht,Zc ht0,F,qa];have a4:((t/2:ℝ):ℂ)≠0:=hs0
     fin_cases i
     · change((t/2:ℝ):ℂ)^4=((t/2:ℝ):ℂ)^4*1;ring
     · change((t/2:ℝ):ℂ)^3=((t/2:ℝ):ℂ)^4*((t/2:ℝ):ℂ)⁻¹;field_simp[a4]
     · change((t/2:ℝ):ℂ)^2=((t/2:ℝ):ℂ)^4*(((t/2:ℝ):ℂ)⁻¹)^2;field_simp[a4]
     · change((t/2:ℝ):ℂ)=((t/2:ℝ):ℂ)^4*(((t/2:ℝ):ℂ)⁻¹)^3;field_simp[a4]
     · change(1:ℂ)=((t/2:ℝ):ℂ)^4*(((t/2:ℝ):ℂ)⁻¹)^4;field_simp[a4]
     · change qS b*(√(f t):ℂ)=((t/2:ℝ):ℂ)^4*(qS b*(√(f t):ℂ)*(((t/2:ℝ):ℂ)⁻¹)^4);field_simp[a4]
  have hγ0:γ 0=C2.inf b:=by simp[γ]
  have h1m:(1:ℝ)∈ZA (0:ℝ) 1:=Set.right_mem_Icc.mpr ZY;rw[hjoin γ hγc hγ0 rfl];simp only[γ,h1m,QX,↓reduceDIte];exact a7 _ _ _
private def xG:C2→C2
 | .aff w v h =>
   .aff (I*w) (-v) (by
   rw[neg_sq,h,XV]
   have o:I^8=1:=by
    rw[show(8:ℕ)=4*2 from rfl,XY,Qn,XZ]
   rw[o,XW])
 | .inf b=>.inf (!b)
private lemma xF (p:C2) (i:Fin 6) :
  qa (xG p) i=I^(zi i).val*qa p i:=by
 have hI2:I^2=-1:=I_sq;have hI3:I^3=-I:=by rw[Z1,hI2];ring
 have hv0:(0:vS 4).val=0:=rfl;have hv1:(1:vS 4).val=1:=rfl;have hv2:(2:vS 4).val=2:=rfl;have hv3:(3:vS 4).val=3:=rfl
 cases p with
 | aff w v h =>
  fin_cases i<;>dsimp only[xG,qa,zi,Xf,Xg]
  · simp[hv0]
  · simp[hv1]
  · simp[hv2,XV,hI2]
  · simp[hv3,XV,hI3]
  · simp[hv0,XV]
  · simp[hv2,hI2]
 | inf b =>
  fin_cases i<;>dsimp only[xG,qa,zi,Xf,Xg] <;>simp[hv0,hv2,hI2,vb]
private lemma kJ (p:C2):(xG^[4]) p=p:=by
 cases p with
 | aff w v h =>
  simp only[QS,iterate_zero_apply,xG,neg_neg]
  congr 1;rw[←XQ,←XQ,←XQ]
  have:I*I*I*I=I^4:=by ring
  rw[this,Qn,XW]
 | inf b=>cases b<;>rfl
private lemma kM:Qv xG:=by
 rw[xk.continuous_iff];have o:∀ i j:Fin 6,Qv (fun p:C2=>jj p i j):=fun i j =>(Xv j).comp ((Xv i).comp xk.continuous)
 refine continuous_pi fun i=>continuous_pi fun j=>?_
 have heq:∀ p:C2,jj (xG p) i j =
   I^(zi i).val*starRingEnd ℂ (I^(zi j).val)*jj p i j:=by
  intro p
  have hns:qz (qa (xG p))=qz (qa p):=by
   simp[qz,xF]
  simp only[jj,xj,xF,hns,map_mul];ring
 exact(Xu.mul (o i j)).congr fun p=>(heq p).symm
private lemma xs (k:Fin 6):QN {p:C2|qa p k≠0}:=by
 have heq:{p:C2|qa p k≠0}={p:C2|jj p k k≠0} :=
  Set.ext fun p=>(xm (zB p) k).symm
 rw[heq];exact isOpen_ne.preimage (((Xv k).comp (Xv k)).comp xk.continuous)
private lemma qV (i k:Fin 6) :
  Qt (fun p:C2=>qa p i/qa p k) {p:C2|qa p k≠0}:=by
 have hc:∀ a b:Fin 6,Qv (fun p:C2=>jj p a b):=fun a b =>(Xv b).comp ((Xv a).comp xk.continuous)
 refine((hc i k).continuousOn.div (hc k k).continuousOn fun p hp =>(xm (zB p) k).mpr hp).congr fun p hp =>(zZ (zB p) hp i).symm
private def qC (p:C2) (e:QE C2 ℂ) (F:ℂ→Fin 6→ℂ)
  (z:ℂ):Prop :=
 match p with
 | .aff w₀ v₀ _ =>
  if v₀≠0 then
   F z 0=1∧F z 1=w₀+z∧F z 5^2=(w₀+z)^8-1∧F z 5≠0 ∧qa (e.symm z)=F z
  else
   F z 0=1∧F z 5=z∧F z 1^8=1+z^2∧F z 1≠0 ∧qa (e.symm z)=F z ∧(∀(w:ℂ) (hw:z^2=w^8-1),w∈vM w₀ (‖w₀‖/6) →e.symm z=C2.aff w z hw)
 | .inf bl =>
  F z 4=1∧F z 3=z∧F z 5^2=1-z^8∧F z 5≠0∧F z 0=z^4 ∧F z 1=z^3∧(z=0→qa (e.symm z) 0=0) ∧(z≠0→qa (e.symm z)=(z⁻¹^4)•F z) ∧(∀(w v:ℂ) (hw:v^2=w^8-1),w≠0→z=w⁻¹ →v/w^4∈vM (qS bl) (1/6)→e.symm z=C2.aff w v hw)
private def qg (p:C2) :
  {d:ℝ × QE C2 ℂ //0<d.1∧d.2.target=vM 0 d.1∧p∈d.2.source∧d.2 p=0 ∧(∃ F:ℂ→Fin 6→ℂ,(∀ i,Qw ℂ ∞ (fun z=>F z i) (vM 0 d.1)) ∧(∀ z∈vM 0 d.1,∃ c:ℂ,c≠0∧qa (d.2.symm z)=c•F z) ∧(∃ i₀ i₁:Fin 6,F 0 i₀=1∧(∀ z∈vM 0 d.1,F z i₀=1) ∧
     vN (fun z=>F z i₁) 0≠0) ∧
    (∀ z∈vM 0 d.1,qC p d.2 F z)) ∧
   (∃(i k:Fin 6) (c:ℂ),∀ x∈d.2.source,
    qa x k≠0∧d.2 x=qa x i/qa x k-c)}:=by
 classical
 cases p with
 | aff w₀ v₀ h₀ =>
  by_cases hv₀:v₀≠0
  ·
   have hδ:=zP hv₀;let δ:ℝ:=hδ.choose;have hδp:0<δ:=hδ.choose_spec.1;have hδle:δ≤‖v₀^2‖:=hδ.choose_spec.2.1
   have hδeq:∀{a w:ℂ},a∈vM (v₀^2) δ →
     w∈vM v₀ (‖v₀‖/6)→w^2=a→w=qB 2 v₀ a :=
    fun ha hw hwa=>hδ.choose_spec.2.2 ha hw hwa
   have hpoly:Qu (fun z:ℂ=>(w₀+z)^8-1) 0 :=
    (((Xu.add continuous_id).pow 8).sub Xu).continuousAt
   have J:∃ r:ℝ,0<r∧∀ z∈vM (0:ℂ) r,
     (w₀+z)^8-1∈vM (v₀^2) δ:=by
    rcases continuousAt_iff.mp hpoly δ hδp with⟨r,hrp,hr⟩;exact⟨r,hrp,fun z hz=>by simpa[h₀] using hr (by simpa using hz)⟩
   let r:ℝ:=J.choose;have hrp:0<r:=J.choose_spec.1
   have a1:∀ z∈vM (0:ℂ) r,(w₀+z)^8-1∈vM (v₀^2) δ :=
    J.choose_spec.2
   let vz (z:ℂ):ℂ:=qB 2 v₀ ((w₀+z)^8-1)
   have a6:Qw ℂ ∞ vz (vM 0 r) :=
    (xf (n:=2) hv₀).comp
     (((Xq.add Xp).pow 8).sub Xq)
     fun z hz=>Qd hδle (a1 z hz)
   have a7:∀ z∈vM (0:ℂ) r,vz z^2=(w₀+z)^8-1:=fun z hz =>
    z4 (by norm_num) hv₀ (Qd hδle (a1 z hz))
   have ak:vz 0=v₀:=by simp[vz,←h₀,xT hv₀]
   have o:∃ O:ℝ,0<O∧O≤r∧∀ z∈vM (0:ℂ) O,
     vz z∈vM v₀ (‖v₀‖/6):=by
    have ao:Qu vz 0 :=
     a6.continuousOn.continuousAt (vL (Qe hrp))
    rcases continuousAt_iff.mp ao (‖v₀‖/6)
     (ZQ (X2.mpr hv₀) (by norm_num)) with⟨r₁,hr₁p,hr₁⟩
    exact⟨min r₁ r,ZS hr₁p hrp,XF _ _,fun z hz=>by
     simpa[ak] using hr₁ (Qd (XE _ _) hz)⟩
   let O:ℝ:=o.choose;have Y:0<O:=o.choose_spec.1;have D:O≤r:=o.choose_spec.2.1;have ac:=o.choose_spec.2.2
   let U:Set C2:={q|qa q 0≠0} ∩
    {q|qa q 1/qa q 0-w₀∈vM 0 O ∧qa q 5/qa q 0∈vM v₀ (‖v₀‖/6)}
   have hUo:QN U:=by
    have aa:Qt (fun q:C2=>qa q 1/qa q 0-w₀)
      {q|qa q 0≠0}:=(qV 1 0).sub Z5
    have h1:=aa.isOpen_inter_preimage
     (xs 0) (Qg (x:=(0:ℂ)) (ε:=O))
    have h2:=(qV 5 0).isOpen_inter_preimage
     (xs 0) (Qg (x:=v₀) (ε:=‖v₀‖/6))
    convert h1.inter h2 using 1
    ext q;simp only[U,ZB,Set.mem_preimage];exact ⟨fun ⟨h0,h1,h2⟩=>⟨⟨h0,h1⟩,⟨h0,h2⟩⟩,fun ⟨⟨h0,h1⟩,⟨_,h2⟩⟩=>⟨h0,h1,h2⟩⟩
   let toF (q:C2):ℂ:=qa q 1/qa q 0-w₀
   let invF (z:ℂ):C2 :=
    if hz:z∈vM (0:ℂ) O then
     C2.aff (w₀+z) (vz z) (a7 z (Qd D hz))
    else qF
   let F (z:ℂ):Fin 6→ℂ :=
    ![1,w₀+z,(w₀+z)^2,(w₀+z)^3,(w₀+z)^4,vz z]
   have hFcd:∀ i,Qw ℂ ∞ (fun z=>F z i) (vM 0 O):=fun i=>by
    have hw:Qw ℂ ∞ (fun z:ℂ=>w₀+z) (vM 0 O) :=
     Xq.add Xp
    fin_cases i<;>dsimp only[F,Xf,Xg]
    · exact Xq
    · exact hw
    · exact hw.pow 2
    · exact hw.pow 3
    · exact hw.pow 4
    · exact a6.mono (Qd D)
   let e:QE C2 ℂ :=
    {
     toFun:=toF
     invFun:=invF
     source:=U
     target:=vM 0 O
     map_source':=fun q hq=>hq.2.1
     map_target':=fun z hz=>by
      simp only[invF,Zb hz];exact⟨by
       simp[qa],
       by simpa[qa] using hz,by simpa[qa] using ac z hz⟩
     left_inv':=fun q hq=>by
      cases q with
      | inf b=>exfalso;exact hq.1 (by simp[qa])
      | aff w v hv =>
       have hz:w-w₀∈vM (0:ℂ) O:=by simpa[qa] using hq.2.1
       have hvb:v∈vM v₀ (‖v₀‖/6):=by simpa[qa] using hq.2.2
       simp only[toF,invF,qa,Xf,Xg,J6,hz,↓reduceDIte]
       congr 1
       · ring
       ·
        exact(hδeq (by simpa using a1 (w-w₀) (Qd D hz))
         hvb (by simpa using hv)).symm
     right_inv':=fun z hz=>by simp only[toF,invF,Zb hz,qa];simp
     open_source:=hUo
     open_target:=Qg
     continuousOn_toFun :=
      ((qV 1 0).sub Z5).mono Set.inter_subset_left
     continuousOn_invFun:=x9 (F:=F)
      (Xw.mpr fun i=>(hFcd i).continuousOn)
      (fun z _ h=>by have:=Xb h 0;norm_num[F] at this)
      (fun z hz=>⟨1,QX,by simp only[F,invF,Zb hz,qa,one_smul]⟩)}
   have ai:∀ z∈vM (0:ℂ) O,vz z≠0:=fun z hz h0'=>by
    have hb:=ac z hz;rw[h0',Qh,dist_zero_left] at hb;linarith[X2.mpr hv₀]
   refine⟨(O,e),Y,rfl,?_,by
    simp[e,toF,qa],
    ⟨F,hFcd,fun z hz=>⟨1,QX,
      by change qa (invF z)=(1:ℂ)•F z;simp only[invF,Zb hz,F,qa,one_smul]⟩,
     ⟨0,1,rfl,fun _ _=>rfl,?_⟩,
     fun z hz=>by
      dsimp only[qC];rw[Z9 hv₀]
      exact⟨rfl,rfl,a7 z (Qd D hz),ai z hz,
       by change qa (invF z)=F z;simp only[invF,Zb hz,F,qa]⟩⟩,
    ⟨1,0,w₀,fun _ hq=>⟨hq.1,rfl⟩⟩⟩
   ·
    exact⟨by simp[qa],by
     simp[qa,Y],
     by simp only[qa,Xf,Xg,J6,Qh,dist_self];exact ZQ (X2.mpr hv₀) (by norm_num)⟩
   ·
    have hd:Qz (fun z:ℂ=>w₀+z) 1 0:=by
     simpa using(Xo (0:ℂ)).const_add w₀
    change vN (fun z:ℂ=>w₀+z) 0≠0;rw[hd.deriv];exact QX
  ·
   push Not at hv₀;subst hv₀;have a2:w₀^8=1:=by linear_combination -h₀
   have hw₀:w₀≠0:=fun h=>by simp[h] at a2
   have hδ:=jq hw₀;let δ:ℝ:=hδ.choose;have hδp:0<δ:=hδ.choose_spec.1;have hδle:δ≤‖w₀^8‖:=hδ.choose_spec.2.1
   have hδeq:∀{a w:ℂ},a∈vM (w₀^8) δ →
     w∈vM w₀ (‖w₀‖/6)→w^8=a→w=qB 8 w₀ a :=
    fun ha hw hwa=>hδ.choose_spec.2.2 ha hw hwa
   let wz (z:ℂ):ℂ:=qB 8 w₀ (1+z^2)
   have J:∃ r:ℝ,0<r∧∀ z∈vM (0:ℂ) r,
     1+z^2∈vM (w₀^8) δ:=by
    have hc:Qu (fun z:ℂ=>1+z^2) 0 :=
     (Xu.add (continuous_id.pow 2)).continuousAt
    rcases continuousAt_iff.mp hc δ hδp with⟨r,hrp,hr⟩;exact⟨r,hrp,fun z hz=>by simpa[a2] using hr (by simpa using hz)⟩
   let r:=J.choose;have hrp:=J.choose_spec.1;have a1:=J.choose_spec.2
   have a8:Qw ℂ ∞ wz (vM 0 r) :=
    (xf (n:=8) hw₀).comp (Xq.add (Xp.pow 2))
     fun z hz=>Qd hδle (a1 z hz)
   have a3:∀ z∈vM (0:ℂ) r,wz z^8=1+z^2:=fun z hz =>
    z4 (by norm_num) hw₀ (Qd hδle (a1 z hz))
   have al:wz 0=w₀:=by simp[wz,←a2,xT hw₀]
   have o:∃ O:ℝ,0<O∧O≤r∧∀ z∈vM (0:ℂ) O,
     wz z∈vM w₀ (‖w₀‖/6):=by
    rcases continuousAt_iff.mp (a8.continuousOn.continuousAt (vL (Qe hrp)))
     (‖w₀‖/6) (ZQ (X2.mpr hw₀) (by norm_num)) with⟨r₁,hr₁p,hr₁⟩
    exact⟨min r₁ r,ZS hr₁p hrp,XF _ _,fun z hz=>by
     simpa[al] using hr₁ (Qd (XE _ _) hz)⟩
   let O:=o.choose;have Y:=o.choose_spec.1;have D:=o.choose_spec.2.1;have ad:=o.choose_spec.2.2
   let U:Set C2:=({q|qa q 0≠0} ∩
     (fun q=>qa q 5/qa q 0) ⁻¹' vM 0 O) ∩
    ({q|qa q 0≠0} ∩(fun q=>qa q 1/qa q 0) ⁻¹' vM w₀ (‖w₀‖/6))
   have hUo:QN U :=
    ((qV 5 0).isOpen_inter_preimage (xs 0) Qg).inter
    ((qV 1 0).isOpen_inter_preimage (xs 0) Qg)
   let toF (q:C2):ℂ:=qa q 5/qa q 0
   let invF (z:ℂ):C2 :=
    if hz:z∈vM (0:ℂ) O then
     C2.aff (wz z) z (by rw[a3 z (Qd D hz)];ring)
    else qF
   let F (z:ℂ):Fin 6→ℂ:=![1,wz z,wz z^2,wz z^3,wz z^4,z]
   have hFcd:∀ i,Qw ℂ ∞ (fun z=>F z i) (vM 0 O):=fun i=>by
    have hw:=a8.mono (Qd D)
    fin_cases i<;>dsimp only[F,Xf,Xg]
    · exact Xq
    · exact hw
    · exact hw.pow 2
    · exact hw.pow 3
    · exact hw.pow 4
    · exact Xp
   let e:QE C2 ℂ :=
    {
     toFun:=toF,invFun:=invF,source:=U,target:=vM 0 O
     map_source':=fun _ hq=>hq.1.2
     map_target':=fun z hz=>by
      simp only[invF,Zb hz]
      exact⟨⟨by simp[qa],by simpa[qa] using hz⟩,
       ⟨by simp[qa],by simpa[qa] using ad z hz⟩⟩
     left_inv':=fun q hq=>by
      cases q with
      | inf b=>exfalso;exact hq.1.1 (by simp[qa])
      | aff w v hv =>
       have hz:v∈vM (0:ℂ) O:=by simpa[qa] using hq.1.2
       have hwb:w∈vM w₀ (‖w₀‖/6):=by simpa[qa] using hq.2.2
       simp only[toF,invF,qa,Xf,Xg,J6,hz,↓reduceDIte]
       congr 1
       exact(hδeq (a1 v (Qd D hz)) hwb
        (by linear_combination -hv)).symm
     right_inv':=fun z hz=>by simp only[toF,invF,Zb hz,qa];simp
     open_source:=hUo,open_target:=Qg
     continuousOn_toFun:=(qV 5 0).mono fun _ hq=>hq.1.1
     continuousOn_invFun:=x9 (F:=F)
      (Xw.mpr fun i=>(hFcd i).continuousOn)
      (fun z _ h=>by have:=Xb h 0;norm_num[F] at this)
      (fun z hz=>⟨1,QX,by simp only[F,invF,Zb hz,qa,one_smul]⟩)}
   have aj:∀ z∈vM (0:ℂ) O,wz z≠0:=fun z hz h0'=>by
    have hb:=ad z hz;rw[h0',Qh,dist_zero_left] at hb;linarith[X2.mpr hw₀]
   refine⟨(O,e),Y,rfl,?_,by
    simp[e,toF,qa],
    ⟨F,hFcd,fun z hz=>⟨1,QX,
      by change qa (invF z)=(1:ℂ)•F z;simp only[invF,Zb hz,F,qa,one_smul]⟩,
     ⟨0,5,rfl,fun _ _=>rfl,by exact(deriv_id (0:ℂ)).symm▸QX⟩,
     fun z hz=>by
      dsimp only[qC];rw[Za (XT.mpr rfl)]
      exact⟨rfl,rfl,a3 z (Qd D hz),aj z hz,
       by change qa (invF z)=F z;simp only[invF,Zb hz,F,qa],
       fun w hw hwb=>by
        have a9:C2.aff w z hw∈U :=
         ⟨⟨by simp[qa],by simpa[qa] using hz⟩,
          ⟨by simp[qa],by simpa[qa] using hwb⟩⟩
        have ag:e (.aff w z hw)=z:=by change z/1=z;exact J6 z
        exact(Xa e.symm ag.symm).trans (e.left_inv a9)⟩⟩,
    ⟨5,0,0,fun _ hq=>⟨hq.1.1,(ZK _).symm⟩⟩⟩
   refine⟨⟨by simp[qa],?_⟩,⟨by simp[qa],?_⟩⟩
   · show(0:ℂ)/1∈vM 0 O;rw[J7];exact Qe Y
   · show w₀/1∈vM w₀ (‖w₀‖/6);rw[J6];exact Qe (ZQ (X2.mpr hw₀) (by norm_num))
 | inf b =>
  have hε:qS b≠0:=vi b;have hε2:qS b^2=1:=kt b;have af:‖qS b‖=1:=by cases b<;>simp[qS]
  have hδ:=zP hε;let δ:=hδ.choose;have hδp:=hδ.choose_spec.1;have hδle:=hδ.choose_spec.2.1
  have hδeq:∀{a w:ℂ},a∈vM (qS b^2) δ →
    w∈vM (qS b) (‖qS b‖/6)→w^2=a→w=qB 2 (qS b) a :=
   fun ha hw hwa=>hδ.choose_spec.2.2 ha hw hwa
  let uz (z:ℂ):ℂ:=qB 2 (qS b) (1-z^8)
  have J:∃ r:ℝ,0<r∧r≤1/2∧∀ z∈vM (0:ℂ) r,
    1-z^8∈vM (qS b^2) δ:=by
   rcases continuousAt_iff.mp ((Xu.sub (continuous_id.pow 8):Qv fun z:ℂ=>1-z^8).continuousAt) δ hδp with⟨r₁,hr₁p,hr₁⟩
   refine⟨min r₁ (1/2),ZS hr₁p (by norm_num),XF _ _,fun z hz=>?_⟩
   have hz1:dist z 0<r₁:=Z2 hz (XE _ _);simpa[hε2] using hr₁ hz1
  let r:=J.choose;have hrp:=J.choose_spec.1;have hr_half:=J.choose_spec.2.1;have a1:=J.choose_spec.2.2
  have a5:Qw ℂ ∞ uz (vM 0 r) :=
   (xf (n:=2) hε).comp (Xq.sub (Xp.pow 8))
    fun z hz=>Qd hδle (a1 z hz)
  have a0:∀ z∈vM (0:ℂ) r,uz z^2=1-z^8:=fun z hz =>
   z4 (by norm_num) hε (Qd hδle (a1 z hz))
  have ae:uz 0=qS b:=by simp[uz,←hε2,xT hε]
  have o:∃ O:ℝ,0<O∧O≤r∧∀ z∈vM (0:ℂ) O,
    uz z∈vM (qS b) (‖qS b‖/6):=by
   rcases continuousAt_iff.mp (a5.continuousOn.continuousAt (vL (Qe hrp)))
    (‖qS b‖/6) (ZQ (X2.mpr hε) (by norm_num)) with⟨r₁,hr₁p,hr₁⟩
   exact⟨min r₁ r,ZS hr₁p hrp,XF _ _,fun z hz=>by
    simpa[ae] using hr₁ (Qd (XE _ _) hz)⟩
  let O:=o.choose;have Y:=o.choose_spec.1;have D:=o.choose_spec.2.1;have ab:=o.choose_spec.2.2
  let U:Set C2:=({q|qa q 4≠0} ∩
    (fun q=>qa q 3/qa q 4) ⁻¹' vM 0 O) ∩
   ({q|qa q 4≠0} ∩(fun q=>qa q 5/qa q 4) ⁻¹' vM (qS b) (‖qS b‖/6))
  have hUo:QN U :=
   ((qV 3 4).isOpen_inter_preimage (xs 4) Qg).inter
   ((qV 5 4).isOpen_inter_preimage (xs 4) Qg)
  let toF (q:C2):ℂ:=qa q 3/qa q 4
  let invF (z:ℂ):C2 :=
   if hz:z∈vM (0:ℂ) O then
    if hz0:z=0 then C2.inf b
    else C2.aff z⁻¹ (uz z*z⁻¹^4) (by
     rw[XV,a0 z (Qd D hz)];field_simp)
   else qF
  let F (z:ℂ):Fin 6→ℂ:=![z^4,z^3,z^2,z,1,uz z]
  have hFcd:∀ i,Qw ℂ ∞ (fun z=>F z i) (vM 0 O):=fun i=>by
   fin_cases i<;>dsimp only[F,Xf,Xg]
   · exact Xp.pow 4
   · exact Xp.pow 3
   · exact Xp.pow 2
   · exact Xp
   · exact Xq
   · exact a5.mono (Qd D)
  have hFlift:∀ z∈vM (0:ℂ) O,
    ∃ c:ℂ,c≠0∧qa (invF z)=c•F z:=fun z hz=>by
   by_cases hz0:z=0
   ·
    subst hz0;refine⟨1,QX,funext fun i=>?_⟩
    have hi:invF 0=C2.inf b:=by dsimp only[invF];rw[Zb hz,Zb rfl]
    change qa (invF 0) i=1*F 0 i;rw[hi,XW]
    fin_cases i
    · change(0:ℂ)=0^4;norm_num
    · change(0:ℂ)=0^3;norm_num
    · change(0:ℂ)=0^2;norm_num
    · rfl
    · rfl
    · exact ae.symm
   ·
    refine⟨z⁻¹^4,QU 4 (Zk hz0),funext fun i=>?_⟩
    have hi:invF z=C2.aff z⁻¹ (uz z*z⁻¹^4) (by rw[XV,a0 z (Qd D hz)];field_simp):=by dsimp only[invF];rw[Zb hz,Zc hz0]
    change qa (invF z) i=z⁻¹^4*F z i;rw[hi]
    fin_cases i
    · change(1:ℂ)=z⁻¹^4*z^4;field_simp
    · change z⁻¹=z⁻¹^4*z^3;field_simp
    · change(z⁻¹)^2=z⁻¹^4*z^2;field_simp
    · change(z⁻¹)^3=z⁻¹^4*z;field_simp
    · change(z⁻¹)^4=z⁻¹^4*1;ring
    · change uz z*z⁻¹^4=z⁻¹^4*uz z;ring
  let e:QE C2 ℂ :=
   {
    toFun:=toF,invFun:=invF,source:=U,target:=vM 0 O
    map_source':=fun _ hq=>hq.1.2
    map_target':=fun z hz=>by
     rcases hFlift z hz with⟨c,hc,hce⟩;have h4:qa (invF z) 4≠0:=by simp[hce,F,hc]
     have a4:qa (invF z) 3/qa (invF z) 4=z:=by
      simp[hce,F,XB _ hc]
     have h54:qa (invF z) 5/qa (invF z) 4=uz z:=by
      simp[hce,F,XB _ hc]
     exact⟨⟨h4,by simpa[a4] using hz⟩,⟨h4,by simpa[h54] using ab z hz⟩⟩
    left_inv':=fun q hq=>by
     cases q with
     | inf b' =>
      have hb:b'=b:=by
       have h5:qS b'∈vM (qS b) (‖qS b‖/6):=by
        simpa[qa] using hq.2.2
       rw[Qh,X6,af] at h5
       cases b<;>cases b'<;>first|rfl|(exfalso;norm_num[qS] at h5)
      subst hb;have h0:(0:ℂ)∈vM 0 O:=Qe Y;simp only[toF,invF,qa,Xf,Xg,J7,Zb h0,↓reduceDIte]
     | aff w v hv =>
      have hw0:w≠0:=fun h=>hq.1.1 (by simp[qa,h]);have a4:w^3/w^4=w⁻¹:=by field_simp
      have hz:w⁻¹∈vM (0:ℂ) O:=by simpa[qa,a4] using hq.1.2
      have hub:v/w^4∈vM (qS b) (‖qS b‖/6):=by
       simpa[qa] using hq.2.2
      have husq:(v/w^4)^2=1-w⁻¹^8:=by
       rw[J4,hv];field_simp
      have hueq:v/w^4=uz w⁻¹ :=
       hδeq (a1 w⁻¹ (Qd D hz)) hub husq
      have an:toF (.aff w v hv)=w⁻¹:=by simpa[toF,qa] using a4
      change invF (toF (.aff w v hv))=_;rw[an];simp only[invF,Zb hz,Zc (Zk hw0),inv_inv]
      congr 1;rw[←hueq,Q4 _ (QU 4 hw0)]
    right_inv':=fun z hz=>by
     rcases hFlift z hz with⟨c,hc,hce⟩;simp[toF,hce,F,XB _ hc]
    open_source:=hUo,open_target:=Qg
    continuousOn_toFun:=(qV 3 4).mono fun _ hq=>hq.1.1
    continuousOn_invFun:=x9 (F:=F)
     (Xw.mpr fun i=>(hFcd i).continuousOn)
     (fun z _ h=>by have:=Xb h 4;simp[F] at this)
     (fun z hz=>by rcases hFlift z hz with⟨c,hc,hce⟩;exact⟨c⁻¹,Zk hc,by rw[hce,inv_smul_smul₀ hc]⟩)}
  have ah:∀ z∈vM (0:ℂ) O,uz z≠0:=fun z hz h0'=>by
   have hb:=ab z hz;rw[h0',Qh,dist_zero_left] at hb;linarith[X2.mpr hε]
  refine⟨(O,e),Y,rfl,?_,by
   simp[e,toF,qa],
   ⟨F,hFcd,hFlift,⟨4,3,rfl,fun _ _=>rfl,by exact(deriv_id (0:ℂ)).symm▸QX⟩,
    fun z hz=>⟨rfl,rfl,a0 z (Qd D hz),ah z hz,
     rfl,rfl,(fun hz0=>by
      subst hz0;have am:invF 0=C2.inf b:=by dsimp only[invF];rw[Zb hz,Zb rfl]
      change qa (invF 0) 0=0;rw[am];rfl),
     fun hz0=>(hFlift z hz |> fun _=>funext fun i=>by
      have hi:invF z=C2.aff z⁻¹ (uz z*z⁻¹^4) (by rw[XV,a0 z (Qd D hz)];field_simp):=by dsimp only[invF];rw[Zb hz,Zc hz0]
      change qa (invF z) i=z⁻¹^4*F z i;rw[hi]
      fin_cases i
      · change(1:ℂ)=z⁻¹^4*z^4;field_simp
      · change z⁻¹=z⁻¹^4*z^3;field_simp
      · change(z⁻¹)^2=z⁻¹^4*z^2;field_simp
      · change(z⁻¹)^3=z⁻¹^4*z;field_simp
      · change(z⁻¹)^4=z⁻¹^4*1;ring
      · change uz z*z⁻¹^4=z⁻¹^4*uz z;ring),
     fun w v hw hw0 ap hvb=>by
      subst ap;have a4:w^3/w^4=w⁻¹:=by field_simp
      have a9:C2.aff w v hw∈U :=
       ⟨⟨by simp[qa,hw0],by simpa[qa,a4] using hz⟩,
        ⟨by simp[qa,hw0],by simpa[qa,af] using hvb⟩⟩
      have ag:e (.aff w v hw)=w⁻¹:=a4;exact(Xa e.symm ag.symm).trans (e.left_inv a9)⟩⟩,
   ⟨3,4,0,fun _ hq=>⟨hq.1.1,(ZK _).symm⟩⟩⟩
  refine⟨⟨by simp[qa],?_⟩,⟨by simp[qa],?_⟩⟩
  · show(0:ℂ)/1∈vM 0 O;rw[J7];exact Qe Y
  · show qS b/1∈vM (qS b) (‖qS b‖/6);rw[J6];exact Qe (ZQ (X2.mpr hε) (by norm_num))
private def q6:qi C2 where
 qQ p:=(qg p).1.1
 qn p:=(qg p).2.1
 q3 p:=(qg p).1.2
 qd p:=(qg p).2.2.1
 qp p:=(qg p).2.2.2.1
 qv p:=(qg p).2.2.2.2.1
 zA p q:=by
  rcases(qg p).2.2.2.2.2.1 with⟨F,hFcd,hFlift,_,_⟩;rcases(qg q).2.2.2.2.2.2 with⟨i,k,c₀,hq⟩
  have ht:(qg p).1.2.target=vM 0 (qg p).1.1 :=
   (qg p).2.2.1
  let S:=(qg p).1.2.target ∩(qg p).1.2.symm ⁻¹' (qg q).1.2.source;have hsub:S⊆vM 0 (qg p).1.1:=fun z hz=>ht▸hz.1
  have o:∀ z∈S,F z k≠0:=by
   intro z hz;rcases hFlift z (hsub hz) with⟨_,_,hce⟩;have hk:=(hq _ hz.2).1;rw[hce] at hk;exact Z7 hk
  have hqcd:Qw ℂ ∞ (fun z=>F z i/F z k-c₀) S :=
   (((hFcd i).mono hsub).div ((hFcd k).mono hsub) o).sub Xq
  refine hqcd.congr fun z hz=>?_
  rcases hFlift z (hsub hz) with⟨c,hc,hce⟩;simp only[QR,(hq _ hz.2).2,hce,vU,Xc,mul_div_mul_left _ _ hc]
 qE:=xG
 zO:=kJ
 jb:=kM
 je p q:=by
  rcases(qg p).2.2.2.2.2.1 with⟨F,hFcd,hFlift,_,_⟩;rcases(qg q).2.2.2.2.2.2 with⟨i,k,c₀,hq⟩
  have ht:(qg p).1.2.target=vM 0 (qg p).1.1 :=
   (qg p).2.2.1
  let S:=(qg p).1.2.target ∩(qg p).1.2.symm ⁻¹' (xG ⁻¹' (qg q).1.2.source);have hsub:S⊆vM 0 (qg p).1.1:=fun z hz=>ht▸hz.1;let G (z:ℂ) (l:Fin 6):ℂ:=I^(zi l).val*F z l
  have D:∀ l,Qw ℂ ∞ (fun z=>G z l) S :=
   fun l=>(Xq.mul (hFcd l)).mono hsub
  have o:∀ z∈S,G z k≠0:=by
   intro z hz;rcases hFlift z (hsub hz) with⟨c,_,hce⟩;have hk:=(hq _ hz.2).1;rw[xF,hce,vU,Xc] at hk;intro h0;apply hk;dsimp only[G] at h0
   calc
    I^(zi k).val*(c*F z k)=c*(I^(zi k).val*F z k):=by ring
    _=0:=by rw[h0,ZO]
  have hqcd:Qw ℂ ∞ (fun z=>G z i/G z k-c₀) S :=
   ((D i).div (D k) o).sub Xq
  refine hqcd.congr fun z hz=>?_
  rcases hFlift z (hsub hz) with⟨c,hc,hce⟩;simp only[QR,(hq _ hz.2).2,xF,hce,vU,Xc,G]
  rw[show I^(zi i).val*(c*F z i)=c*(I^(zi i).val*F z i) by
   ring,
   show I^(zi k).val*(c*F z k)=c*(I^(zi k).val*F z k) by ring,
   mul_div_mul_left _ _ hc]
private lemma xg (p:C2) {z:ℂ}(hz:z∈vM 0 (q6.qQ p)) :
  qC p (q6.q3 p) ((qg p).2.2.2.2.2.1.choose) z :=
 (qg p).2.2.2.2.2.1.choose_spec.2.2.2 z hz
private def qo (k a b:ℕ) (p:C2) (z:ℂ):ℂ :=
 let F (l:Fin 6):ℂ:=(qg p).2.2.2.2.2.1.choose z l
 match p with
 | .aff _ v₀ _ =>
  if v₀≠0 then (F 1)^a*(F 5)^b*(F 5)⁻¹^k
  else (F 1)^a*z^b*(4*(F 1)^7)⁻¹^k
 | .inf _ =>
  (-1:ℂ)^k*z^(2*k-(a+4*b))*(F 5)^b*(F 5)⁻¹^k
private lemma xU {k a b:ℕ}(hab:a+4*b≤2*k) (p:C2) {z:ℂ} (hz:z∈vM 0 (q6.qQ p)) (h0:qa ((q6.q3 p).symm z) 0≠0) (h5:qa ((q6.q3 p).symm z) 5≠0) :
  let wp:ℂ→ℂ:=fun u =>qa ((q6.q3 p).symm u) 1/qa ((q6.q3 p).symm u) 0;let w:=wp z;let v:=qa ((q6.q3 p).symm z) 5/qa ((q6.q3 p).symm z) 0
  qo k a b p z=w^a*v^b*(vN wp z/v)^k:=by
 intro wp w v;have hFp:=xg p hz;set Fp:=(qg p).2.2.2.2.2.1.choose;have hFcd:=(qg p).2.2.2.2.2.1.choose_spec.1;rcases p with⟨w₀,v₀,h₀⟩|bl
 ·
  by_cases hv₀:v₀≠0
  ·
   dsimp only[qC] at hFp;rw[Z9 hv₀] at hFp
   rcases hFp with⟨hF0,hF1,_,_,hch⟩
   have hev:wp=ᶠ[vP z] fun u=>w₀+u:=by
    filter_upwards[vL hz] with u hu;have hFu:=xg (.aff w₀ v₀ h₀) hu;dsimp only[qC] at hFu;rw[Z9 hv₀] at hFu;simp[wp,hFu.2.2.2.2,hFu.1,hFu.2.1]
   have hdw:vN wp z=1:=by
    rw[hev.deriv_eq];have hd:Qz (fun u:ℂ=>w₀+u) 1 z:=by simpa using(Xo z).const_add w₀
    exact hd.deriv
   have hw:w=Fp z 1:=by simp[w,wp,hch,hF0]
   have hv:v=Fp z 5:=by simp[v,hch,hF0]
   dsimp only[qo];rw[Z9 hv₀,show(qg (.aff w₀ v₀ h₀)).2.2.2.2.2.1.choose z 1=w from hw.symm,show(qg (.aff w₀ v₀ h₀)).2.2.2.2.2.1.choose z 5=v from hv.symm,hdw,one_div]
  ·
   dsimp only[qC] at hFp;rw[Za hv₀] at hFp
   rcases hFp with⟨hF0,Y,a2,J,hch,_⟩;have hz0:z≠0:=by rwa[hch,Y] at h5
   have hev:wp=ᶠ[vP z] fun u=>Fp u 1:=by
    filter_upwards[vL hz] with u hu;have hFu:=xg (.aff w₀ v₀ h₀) hu;dsimp only[qC] at hFu;rw[Za hv₀] at hFu;simp[wp,hFu.2.2.2.2.1,hFu.1];rfl
   have hd1:Qq ℂ (fun u=>Fp u 1) z :=
    ((hFcd 1 z hz).contDiffAt (vL hz)).differentiableAt (by simp)
   have D:(fun u=>Fp u 1^8)=ᶠ[vP z] fun u=>1+u^2:=by
    filter_upwards[vL hz] with u hu;have hFu:=xg (.aff w₀ v₀ h₀) hu;dsimp only[qC] at hFu;rw[Za hv₀] at hFu;exact hFu.2.2.1
   have o:8*Fp z 1^7*vN (fun u=>Fp u 1) z=2*z:=by
    have hl:=(hd1.hasDerivAt.pow 8).deriv;have hr:=(((Xo z).pow 2).const_add (1:ℂ)).deriv;have heq:=hl.symm.trans (D.deriv_eq.trans hr);simpa only[show(8:ℕ)-1=7 from rfl,show(2:ℕ)-1=1 from rfl,id_eq,Z0,XX,Nat.cast_ofNat,XQ] using heq
   have O:vN wp z/z=(4*Fp z 1^7)⁻¹:=by
    rw[hev.deriv_eq];have h4ne:4*Fp z 1^7≠0:=QV (by norm_num) (QU 7 J);rw[J2 hz0];apply Zf (QV (two_ne_zero' ℂ) h4ne)
    calc
     2*(4*Fp z 1^7)*vN (fun u=>Fp u 1) z=2*z:=by linear_combination o
     _=2*(4*Fp z 1^7)*((4*Fp z 1^7)⁻¹*z):=by field_simp[h4ne]
   have hw:w=Fp z 1:=by simp[w,wp,hch,hF0]
   have hv:v=z:=by simp[v,hch,hF0,Y]
   dsimp only[qo];rw[Za hv₀,show(qg (.aff w₀ v₀ h₀)).2.2.2.2.2.1.choose z 1=w from hw.symm,hv,O,←hw]
 ·
  rcases hFp with⟨_,_,_,hF5ne,hF0,_,a1,hl,_⟩
  have hz0:z≠0:=fun h=>h0 (a1 h)
  have h0eq:∀{u:ℂ},u∈vM 0 (q6.qQ (.inf bl))→u≠0 →
    qa ((q6.q3 (.inf bl)).symm u) 0=1:=fun {u} hu hu0=>by
   rcases xg (.inf bl) hu with⟨_,_,_,_,huF0,_,_,hul,_⟩;rw[hul hu0,vU,Xc,huF0];field_simp
  have hev:wp=ᶠ[vP z] fun u=>u⁻¹:=by
   filter_upwards[vL hz,isOpen_ne.mem_nhds hz0] with u hu hu0;rcases xg (.inf bl) hu with⟨_,_,_,_,_,a0,_,hul,_⟩;simp only[wp,h0eq hu hu0,J6,hul hu0,vU,Xc,a0];field_simp
  have hdw:vN wp z=-(z^2)⁻¹:=by rw[hev.deriv_eq,deriv_inv]
  have hw:w=z⁻¹:=hev.self_of_nhds
  have hv:v=Fp z 5*z⁻¹^4:=by
   simp only[v,h0eq hz hz0,J6,hl hz0,vU,Xc,Fp];ring
  simp only[qo,Fp,hw,hv,hdw]
  have h1:-(z^2)⁻¹/(Fp z 5*z⁻¹^4)=(-1:ℂ)*z^2*(Fp z 5)⁻¹:=by
   field_simp
  have hpow:z^(2*k)*(z^a)⁻¹*(z^(4*b))⁻¹=z^(2*k-(a+4*b)):=by
   have hexp:2*k=(2*k-(a+4*b))+a+4*b:=by omega
   conv_lhs=>rw[hexp,pow_add,pow_add]
   field_simp
  rw[h1,XV (Fp z 5),XV ((-1:ℂ)*z^2),XV (-1:ℂ),inv_pow,inv_pow,←XY,←XY,←hpow];simp only[inv_pow];ring
private lemma jB (p:C2) {z:ℂ}(hz:z∈vM 0 (q6.qQ p))
  {s:Set ℂ}(hs:s∈vP z) :
  ∃ u∈s,u∈vM 0 (q6.qQ p) ∧qa ((q6.q3 p).symm u) 0≠0 ∧
   qa ((q6.q3 p).symm u) 5≠0:=by
 rcases Ql.mp (X9 hs (vL hz)) with
  ⟨ε,hε,hεs⟩
 by_cases D:qa ((q6.q3 p).symm z) 0≠0 ∧qa ((q6.q3 p).symm z) 5≠0
 · exact⟨z,(hεs (Qe hε)).1,hz,D.1,D.2⟩
 ·
  let u:ℂ:=z+((ε/2:ℝ):ℂ)
  have J:u∈vM z ε:=by
   rw[Qh,X6,add_sub_cancel_left,norm_real,
    ZE (by positivity)];linarith
  have hu0:u≠z:=fun h=>by
   have:((ε/2:ℝ):ℂ)=0:=add_left_cancel (h.trans (ZM z).symm)
   linarith[Complex.ofReal_eq_zero.mp this]
  have hub:u∈vM 0 (q6.qQ p):=(hεs J).2
  refine⟨u,(hεs J).1,hub,?_⟩
  have hFu:=xg p hub;have hFz:=xg p hz;rcases p with⟨w₀,v₀,h₀⟩|bl
  ·
   by_cases hv₀:v₀≠0
   ·
    dsimp only[qC] at hFu;rw[Z9 hv₀] at hFu
    rw[hFu.2.2.2.2];exact⟨hFu.1.symm▸QX,hFu.2.2.2.1⟩
   ·
    dsimp only[qC] at hFu hFz;rw[Za hv₀] at hFu hFz
    have hz0:z=0:=by
     by_contra hne;exact D ⟨hFz.2.2.2.2.1.symm▸hFz.1.symm▸QX,hFz.2.2.2.2.1.symm▸hFz.2.1.symm▸hne⟩
    rw[hFu.2.2.2.2.1,hFu.1,hFu.2.1];exact⟨QX,hz0▸hu0⟩
  ·
   rcases hFz with⟨_,_,_,hz5,O,_,_,hzl,_⟩
   rcases hFu with⟨_,_,_,Y,huF0,_,_,hul,_⟩
   have hz0:z=0:=by
    by_contra hne
    refine D ⟨?_,?_⟩
    ·
     rw[hzl hne,vU,Xc,O]
     exact QV (QU 4 (Zk hne)) (QU 4 hne)
    · rw[hzl hne];exact QV (QU 4 (Zk hne)) hz5
   have o:u≠0:=hz0▸hu0
   refine⟨?_,?_⟩
   ·
    rw[hul o,vU,Xc,huF0]
    exact QV (QU 4 (Zk o)) (QU 4 o)
   · rw[hul o];exact QV (QU 4 (Zk o)) Y
private lemma xY {k a b:ℕ}(p:C2) :
  Qw ℂ ∞ (qo k a b p) (vM 0 (q6.qQ p)):=by
 have hFcd:=(qg p).2.2.2.2.2.1.choose_spec.1;intro z hz;rcases p with⟨w₀,v₀,h₀⟩|bl
 ·
  by_cases hv₀:v₀≠0
  ·
   have heq:qo k a b (.aff w₀ v₀ h₀)=fun u =>
     let F:=(qg (.aff w₀ v₀ h₀)).2.2.2.2.2.1.choose u
     (F 1)^a*(F 5)^b*(F 5)⁻¹^k:=funext fun u=>by simp[qo,hv₀]
   rw[heq];exact(((hFcd 1).pow a).mul ((hFcd 5).pow b)).mul (((hFcd 5).inv fun u hu=>by
    have h:=xg (.aff w₀ v₀ h₀) hu;dsimp only[qC] at h;rw[Z9 hv₀] at h;exact h.2.2.2.1).pow k) z hz
  ·
   have heq:qo k a b (.aff w₀ v₀ h₀)=fun u =>
     let F:=(qg (.aff w₀ v₀ h₀)).2.2.2.2.2.1.choose u
     (F 1)^a*u^b*(4*(F 1)^7)⁻¹^k:=funext fun u=>by simp[qo,hv₀]
   rw[heq];exact(((hFcd 1).pow a).mul (Xp.pow b)).mul
    (((Xq.mul ((hFcd 1).pow 7)).inv fun u hu=>by
     have h:=xg (.aff w₀ v₀ h₀) hu;dsimp only[qC] at h;rw[Za hv₀] at h;exact QV (by norm_num) (QU 7 h.2.2.2.1)).pow k) z hz
 · exact(((Xq.mul (Xp.pow _)).mul ((hFcd 5).pow b)).mul (((hFcd 5).inv fun u hu=>(xg (.inf bl) hu).2.2.2.1).pow k)) z hz
private def xB (k a b:ℕ) (hab:a+4*b≤2*k) :
  qm q6 k where
 coeff:=qo k a b
 zo p:=(xY p).differentiableOn (by simp)
 xM p q z hz hqs:=by
  let dom:Set ℂ:=(q6.q3 p).target∩(q6.q3 p).symm ⁻¹' (q6.q3 q).source;have hdom:QN dom:=(q6.q3 p).continuousOn_invFun.isOpen_inter_preimage (q6.q3 p).open_target (q6.q3 q).open_source;have hzm:z∈dom:=⟨by rwa[q6.qd],hqs⟩;let ψ:ℂ→ℂ:=(q6.q3 q)∘(q6.q3 p).symm;have hψc:Qw ℂ ∞ ψ dom:=q6.zA p q
  have hgen:∀ u∈dom,qa ((q6.q3 p).symm u) 0≠0 →qa ((q6.q3 p).symm u) 5≠0 →
    qo k a b p u=qo k a b q (ψ u)*(vN ψ u)^k:=by
   intro u hu h0 h5;have hub:u∈vM 0 (q6.qQ p):=by rw[←q6.qd];exact hu.1
   have hwb:ψ u∈vM 0 (q6.qQ q):=by
    rw[←q6.qd];exact(q6.q3 q).map_source hu.2
   have hinv:(q6.q3 q).symm (ψ u)=(q6.q3 p).symm u :=
    (q6.q3 q).left_inv hu.2
   rw[xU hab p hub h0 h5,xU hab q hwb (hinv.symm▸h0) (hinv.symm▸h5)];let wq:ℂ→ℂ:=fun t =>qa ((q6.q3 q).symm t) 1/qa ((q6.q3 q).symm t) 0;let wp:ℂ→ℂ:=fun t =>qa ((q6.q3 p).symm t) 1/qa ((q6.q3 p).symm t) 0
   have hev:wp=ᶠ[vP u] wq∘ψ:=by
    filter_upwards[hdom.mem_nhds hu] with t ht;simp[wp,wq,ψ,(q6.q3 q).left_inv ht.2]
   have hwqd:Qq ℂ wq (ψ u):=by
    rcases(qg q).2.2.2.2.2.1 with⟨Fq,hFq,hFql,_⟩
    have hwq_ev:wq=ᶠ[vP (ψ u)] fun t=>Fq t 1/Fq t 0:=by
     filter_upwards[vL hwb] with t ht;rcases hFql t ht with⟨c,hc,hce⟩;simp only[wq,show q6.q3 q=(qg q).1.2 from rfl,hce,vU,Xc,mul_div_mul_left _ _ hc]
    have hF0ne:Fq (ψ u) 0≠0:=by
     rcases hFql (ψ u) hwb with⟨c,_,hce⟩;exact Z7 (by have:qa ((qg q).1.2.symm (ψ u)) 0≠0:=hinv.symm▸h0;rwa[hce] at this)
    exact((((hFq 1 _ hwb).contDiffAt (vL hwb)).differentiableAt
     (by simp)).div (((hFq 0 _ hwb).contDiffAt
     (vL hwb)).differentiableAt (by simp)) hF0ne)
     |>.congr_of_eventuallyEq hwq_ev
   have hψd:Qq ℂ ψ u :=
    ((hψc u hu).contDiffAt (hdom.mem_nhds hu)).differentiableAt (by simp)
   have hch:vN wp u=vN wq (ψ u)*vN ψ u:=by
    rw[hev.deriv_eq];exact deriv_comp u hwqd hψd
   change wp u^a*_^b*(vN wp u/_)^k =wq (ψ u)^a*_^b*(vN wq (ψ u)/_)^k*vN ψ u^k;simp only[wq,wp,hinv,hch,mul_div_right_comm,XV];ring
  have hlhs:Qu (qo k a b p) z :=
   (xY p).continuousOn.continuousAt (vL hz)
  have hwb:ψ z∈vM 0 (q6.qQ q):=by
   rw[←q6.qd];exact(q6.q3 q).map_source hqs
  have hψca:Qx ℂ ∞ ψ z:=(hψc z hzm).contDiffAt (hdom.mem_nhds hzm)
  have hrhs:Qu (fun u=>qo k a b q (ψ u)*(vN ψ u)^k) z :=
   (((xY q).continuousOn.continuousAt (vL hwb)).comp
    hψca.continuousAt).mul (((((hψc.differentiableOn (by simp)).deriv hdom).continuousOn.continuousAt (hdom.mem_nhds hzm))).pow k)
  by_contra hne;let d:ℝ:=dist (qo k a b p z) (qo k a b q (ψ z)*(vN ψ z)^k);have hdp:0<d:=dist_pos.mpr hne
  have h1:∀ᶠ u in vP z,dist (qo k a b p u) (qo k a b p z)<d/2 :=
   hlhs (Qf _ (XS hdp))
  have h2:∀ᶠ u in vP z,dist (qo k a b q (ψ u)*(vN ψ u)^k)
    (qo k a b q (ψ z)*(vN ψ z)^k)<d/2 :=
   hrhs (Qf _ (XS hdp))
  rcases jB p hz (X9 (hdom.mem_nhds hzm) (X9 h1 h2)) with⟨u,⟨hud,hu1,hu2⟩,_,h0,h5⟩;have heq:=hgen u hud h0 h5;have htri:=dist_triangle_left (qo k a b p z) (qo k a b q (ψ z)*(vN ψ z)^k) (qo k a b p u);rw[dist_comm (qo k a b p u)] at htri;have htri2:=dist_triangle (qo k a b p z) (qo k a b p u) (qo k a b q (ψ z)*vN ψ z^k);rw[dist_comm (qo k a b p z) (qo k a b p u)] at htri2;have o:dist (qo k a b p u) (qo k a b p z)<d/2:=hu1;have D:dist (qo k a b p u) (qo k a b q (ψ z)*vN ψ z^k)<d/2:=heq.symm▸hu2;change d≤_ at htri2;linarith
private lemma x0 (k a b:ℕ) (hab:a+4*b≤2*k) :
  qs (xB k a b hab) (a+2*b+3*k):=by
 intro p q z hz hqs;let dom:Set ℂ:=(q6.q3 p).target ∩(q6.q3 p).symm ⁻¹' (xG ⁻¹' (q6.q3 q).source);have hdom:QN dom:=(q6.q3 p).continuousOn_invFun.isOpen_inter_preimage (q6.q3 p).open_target (kM.isOpen_preimage _ (q6.q3 q).open_source);have hzm:z∈dom:=⟨by rwa[q6.qd],hqs⟩;let ψ:ℂ→ℂ:=(q6.q3 q)∘xG∘(q6.q3 p).symm;have hψc:Qw ℂ ∞ ψ dom:=q6.je p q
 have hgen:∀ u∈dom,qa ((q6.q3 p).symm u) 0≠0 →qa ((q6.q3 p).symm u) 5≠0 →qo k a b q (ψ u)*(vN ψ u)^k =
    I^((a+2*b+3*k) % 4)*qo k a b p u:=by
  intro u hu h0 h5;have hub:u∈vM 0 (q6.qQ p):=by rw[←q6.qd];exact hu.1
  have hwb:ψ u∈vM 0 (q6.qQ q):=by
   rw[←q6.qd];exact(q6.q3 q).map_source hu.2
  have hinv:(q6.q3 q).symm (ψ u)=xG ((q6.q3 p).symm u) :=
   (q6.q3 q).left_inv hu.2
  have h0':qa ((q6.q3 q).symm (ψ u)) 0≠0:=by
   rw[hinv,xF];simpa[zi] using h0
  have a1:qa ((q6.q3 q).symm (ψ u)) 5≠0:=by
   rw[hinv,xF]
   have:(zi 5).val=2:=rfl
   rw[this,I_sq];simpa using h5
  rw[xU hab p hub h0 h5,xU hab q hwb h0' a1];let wq:ℂ→ℂ:=fun t =>qa ((q6.q3 q).symm t) 1/qa ((q6.q3 q).symm t) 0;let wp:ℂ→ℂ:=fun t =>qa ((q6.q3 p).symm t) 1/qa ((q6.q3 p).symm t) 0
  have hev:(wq∘ψ)=ᶠ[vP u] fun t=>I*wp t:=by
   filter_upwards[hdom.mem_nhds hu] with t ht;simp only[QR,wq,wp,ψ,(q6.q3 q).left_inv ht.2,xF];have h1:(zi 1).val=1:=rfl;have o:(zi 0).val=0:=rfl;rw[h1,o,Z0,pow_zero,XW,mul_div_assoc]
  have hwqd:Qq ℂ wq (ψ u):=by
   rcases(qg q).2.2.2.2.2.1 with⟨Fq,hFq,hFql,_⟩
   have hwq_ev:wq=ᶠ[vP (ψ u)] fun t=>Fq t 1/Fq t 0:=by
    filter_upwards[vL hwb] with t ht;rcases hFql t ht with⟨c,hc,hce⟩;simp only[wq,show q6.q3 q=(qg q).1.2 from rfl,hce,vU,Xc,mul_div_mul_left _ _ hc]
   have hF0ne:Fq (ψ u) 0≠0:=by
    rcases hFql (ψ u) hwb with⟨c,_,hce⟩;exact Z7 (by change qa ((qg q).1.2.symm (ψ u)) 0≠0 at h0';rwa[hce] at h0')
   exact((((hFq 1 _ hwb).contDiffAt (vL hwb)).differentiableAt
    (by simp)).div (((hFq 0 _ hwb).contDiffAt
    (vL hwb)).differentiableAt (by simp)) hF0ne)
    |>.congr_of_eventuallyEq hwq_ev
  have hψd:Qq ℂ ψ u :=
   ((hψc u hu).contDiffAt (hdom.mem_nhds hu)).differentiableAt (by simp)
  have hch:vN wq (ψ u)*vN ψ u=I*vN wp u:=by
   have a2:Qq ℂ (fun t=>I*wp t) u:=(hwqd.comp u hψd).congr_of_eventuallyEq hev.symm;have Y:(fun t=>-I*(I*wp t))=wp:=funext fun t=>by rw[←XQ];simp
   have a0:Qq ℂ wp u:=Y▸a2.const_mul (-I);rw[←deriv_comp u hwqd hψd,hev.deriv_eq,deriv_const_mul _ a0]
  have O:wq (ψ u)=I*wp u:=hev.self_of_nhds
  have J:qa ((q6.q3 q).symm (ψ u)) 5 /qa ((q6.q3 q).symm (ψ u)) 0 =I^2*(qa ((q6.q3 p).symm u) 5 /
     qa ((q6.q3 p).symm u) 0):=by
   rw[hinv,xF,xF];have h2:(zi 5).val=2:=rfl;have o:(zi 0).val=0:=rfl;rw[h2,o,pow_zero,XW,mul_div_assoc]
  have D:I^((a+2*b+3*k) % 4)=I^(a+2*b+3*k):=by
   conv_rhs=>rw[←Nat.div_add_mod (a+2*b+3*k) 4]
   rw[pow_add,XY,Qn,XZ,XW]
  have hIdiv:I/I^2=I^3:=by
   rw[I_sq,show I^3=-I by rw[Z1,I_sq];ring];ring
  set v:=qa ((q6.q3 p).symm u) 5/qa ((q6.q3 p).symm u) 0;change wq (ψ u)^a*_^b*(vN wq (ψ u)/_)^k*vN ψ u^k =I^((a+2*b+3*k) % 4)*(wp u^a*v^b*(vN wp u/v)^k)
  rw[J,O,D,XQ ((I*wp u)^a*(I^2*v)^b),←XV,XD,hch,show I*vN wp u/(I^2*v) =
    (I/I^2)*(vN wp u/v) by rw[mul_div_mul_comm],
   hIdiv,XV,XV,XV,←XY,←XY,pow_add,pow_add]
  ring
 have hwb:ψ z∈vM 0 (q6.qQ q):=by
  rw[←q6.qd];exact(q6.q3 q).map_source hqs
 have hψca:Qx ℂ ∞ ψ z:=(hψc z hzm).contDiffAt (hdom.mem_nhds hzm)
 have hlhs:Qu (fun u=>qo k a b q (ψ u)*(vN ψ u)^k) z :=
  (((xY q).continuousOn.continuousAt (vL hwb)).comp
   hψca.continuousAt).mul (((((hψc.differentiableOn (by simp)).deriv hdom).continuousOn.continuousAt (hdom.mem_nhds hzm))).pow k)
 have hrhs:Qu (fun u =>
   I^((a+2*b+3*k) % 4)*qo k a b p u) z :=
  Xt.mul ((xY p).continuousOn.continuousAt (vL hz))
 by_contra hne;let d:=dist (qo k a b q (ψ z)*(vN ψ z)^k) (I^((a+2*b+3*k) % 4)*qo k a b p z);have hdp:0<d:=dist_pos.mpr hne;rcases jB p hz (X9 (hdom.mem_nhds hzm) (X9 (hlhs (Qf _ (XS hdp))) (hrhs (Qf _ (XS hdp))))) with⟨u,⟨hud,h1,h2⟩,_,h0,h5⟩;have htri:=dist_triangle_left (qo k a b q (ψ z)*(vN ψ z)^k) (I^((a+2*b+3*k) % 4)*qo k a b p z) (qo k a b q (ψ u)*(vN ψ u)^k);rw[dist_comm (qo k a b q (ψ u)*(vN ψ u)^k)] at htri;have htri2:=dist_triangle (qo k a b q (ψ z)*vN ψ z^k) (qo k a b q (ψ u)*vN ψ u^k) (I^((a+2*b+3*k) % 4)*qo k a b p z);rw[dist_comm (qo k a b q (ψ z)*vN ψ z^k) (qo k a b q (ψ u)*vN ψ u^k)] at htri2;have h1':dist (qo k a b q (ψ u)*vN ψ u^k) (qo k a b q (ψ z)*vN ψ z^k)<d/2:=h1;have h2':dist (qo k a b q (ψ u)*vN ψ u^k) (I^((a+2*b+3*k) % 4)*qo k a b p z)<d/2:=(hgen u hud h0 h5).symm▸h2;change d≤_ at htri2;linarith
private lemma x7 {k a b:ℕ}(hab:a+4*b≤2*k) {w v:ℂ} (h:v^2=w^8-1) (ha:a=0∨w≠0) (hb:b=0∨v≠0) :
  (xB k a b hab).coeff (.aff w v h) 0≠0:=by
 have h0b:(0:ℂ)∈vM 0 (q6.qQ (.aff w v h)) :=
  Qe (q6.qn _)
 have hFp:=xg (.aff w v h) h0b
 by_cases hv:v≠0
 ·
  dsimp only[qC] at hFp;rw[Z9 hv] at hFp
  change(if v≠0 then _ else _)≠0;rw[Z9 hv];dsimp only
  have h1:(qg (.aff w v h)).2.2.2.2.2.1.choose 0 1=w:=(hFp.2.1).trans (ZM w);rw[h1];refine QV (QV ?_ (QU b hFp.2.2.2.1)) (QU k (Zk hFp.2.2.2.1))
  rcases ha with rfl|hw
  · simp
  · exact QU a hw
 ·
  dsimp only[qC] at hFp;rw[Za hv] at hFp;push Not at hv
  have hb0:b=0:=hb.resolve_right (XT.mpr hv);subst hb0
  change(if v≠0 then _ else _)≠0;rw[Za (XT.mpr hv)];dsimp only;rw[pow_zero,XX]
  exact QV (QU a hFp.2.2.2.1)
   (QU k (Zk (QV (by norm_num) (QU 7 hFp.2.2.2.1))))
private lemma xv {k a b:ℕ}(hab:a+4*b=2*k) (bl:Bool) :
  (xB k a b (le_of_eq hab)).coeff (.inf bl) 0≠0:=by
 have hFp:=xg (.inf bl) (Qe (q6.qn _));simp only[xB,qo,hab,Nat.sub_self,pow_zero,XX]
 exact QV (QV (QU k (by norm_num)) (QU b hFp.2.2.2.1))
  (QU k (Zk hFp.2.2.2.1))
private def qR:qm q6 1:=xB 1 0 0 (by omega)
private def qK {d:ℕ}(σ:qm q6 d) (p:C2):ℂ :=
 σ.coeff p 0/(qR.coeff p 0)^d
private lemma xZ {d:ℕ}(σ:qm q6 d) (p:C2) {z:ℂ} (hz:z∈vM 0 (q6.qQ p)) (hω:qR.coeff p z≠0) :
  qK σ ((q6.q3 p).symm z)=σ.coeff p z/(qR.coeff p z)^d:=by
 set q:=(q6.q3 p).symm z;have hqs:q∈(q6.q3 q).source:=q6.qp q;have hq0:q6.q3 q q=0:=q6.qv q;have hc1:=σ.xM p q z hz hqs;have hc2:=qR.xM p q z hz hqs;rw[hq0] at hc1;rw[hq0,Z0] at hc2
 have hdne:vN (q6.q3 q∘(q6.q3 p).symm) z≠0 :=
  Z7 (hc2▸hω)
 have h1:σ.coeff p z=σ.coeff q 0*vN (q6.q3 q∘(q6.q3 p).symm) z^d:=hc1
 have h2:qR.coeff p z^d=qR.coeff q 0^d*vN (q6.q3 q∘(q6.q3 p).symm) z^d:=by
  exact(Xa (·^d) hc2).trans (XV _ _ _)
 exact((congr_arg₂ (· / ·) h1 h2).trans (mul_div_mul_right _ _ (QU d hdne))).symm
private lemma jY {d:ℕ}(σ:qm q6 d) :∃ R C:ℝ,2≤R∧0≤C ∧∀(w v:ℂ) (h:v^2=w^8-1),R≤‖w‖ →
    ‖qK σ (.aff w v h)‖≤C*‖w‖^(2*d):=by
 have Y:∀ bl:Bool,∃ R C:ℝ,2≤R∧0≤C ∧∀(w v:ℂ) (h:v^2=w^8-1),R≤‖w‖ →v/w^4∈vM (qS bl) (1/6) →
    ‖qK σ (.aff w v h)‖≤C*‖w‖^(2*d):=by
  intro bl;let r₀:=q6.qQ (.inf bl)/2;have hr₀p:0<r₀:=XS (q6.qn _);have O:r₀<q6.qQ (.inf bl):=ZT (q6.qn _)
  have hsub:Qi (0:ℂ) r₀⊆vM 0 (q6.qQ (.inf bl)) :=
   closedBall_subset_ball O
  let F5 (z:ℂ):ℂ:=(qg (.inf bl)).2.2.2.2.2.1.choose z 5
  have hcont:Qt (fun z:ℂ=>σ.coeff (.inf bl) z*F5 z^d)
    (Qi 0 r₀) :=
   ((σ.zo (.inf bl)).continuousOn.mono hsub).mul ((((qg (.inf bl)).2.2.2.2.2.1.choose_spec.1 5).continuousOn.mono hsub).pow d)
  rcases(Qm (0:ℂ) r₀).exists_bound_of_continuousOn hcont with⟨M,hM⟩
  refine⟨max 2 (r₀⁻¹+1),max M 0,Qa _ _,Qc _ _,fun w v h hw hvb=>?_⟩
  have hwp:0<‖w‖:=Z2 (by norm_num) hw;have hw0:w≠0:=X2.mp hwp
  have hzr:‖w⁻¹‖≤r₀:=by
   rw[norm_inv]
   have:r₀⁻¹<‖w‖:=Z2 (by linarith) ((Qc _ _).trans hw)
   exact ZV ((inv_lt_comm₀ hwp hr₀p).mpr this)
  have hzb:w⁻¹∈vM (0:ℂ) (q6.qQ (.inf bl)) :=
   hsub (by simpa[Qj,Z6] using hzr)
  have hsymm:(q6.q3 (.inf bl)).symm w⁻¹=C2.aff w v h :=
   (xg (.inf bl) hzb).2.2.2.2.2.2.2.2 w v h hw0 rfl hvb
  have o:qR.coeff (.inf bl) w⁻¹=-(w⁻¹^2)*(F5 w⁻¹)⁻¹:=by
   simp[qR,xB,qo,F5]
  have hF5ne:F5 w⁻¹≠0:=(xg (.inf bl) hzb).2.2.2.1
  have hω_ne:qR.coeff (.inf bl) w⁻¹≠0:=by
   rw[o];exact QV (Q8.mpr (QU 2 (Zk hw0))) (Zk hF5ne)
  have hrat:=xZ σ (.inf bl) hzb hω_ne;rw[hsymm,o] at hrat
  have a3:σ.coeff (.inf bl) w⁻¹/(-(w⁻¹^2)*(F5 w⁻¹)⁻¹)^d =
    (-1:ℂ)^d*(σ.coeff (.inf bl) w⁻¹*F5 w⁻¹^d)*w^(2*d):=by
   have h1:(-1:ℂ)^d*(-1:ℂ)^d=1:=by rw[←XV];norm_num
   have a4:(-1:ℂ)^d≠0:=fun h0=>by simp[h0] at h1
   have a1:(w^(2*d)*F5 w⁻¹^d)≠0:=QV (QU _ hw0) (QU _ hF5ne)
   have heq:(-(w⁻¹^2)*(F5 w⁻¹)⁻¹)^d=(-1:ℂ)^d*(w^(2*d)*F5 w⁻¹^d)⁻¹:=by
    rw[show -(w⁻¹^2)*(F5 w⁻¹)⁻¹=(-1:ℂ)*(w^2*F5 w⁻¹)⁻¹ by
     field_simp,
     XV,inv_pow,XV,←XY]
   rw[heq,J2 (QV a4 (Zk a1))]
   symm
   calc
    (-1:ℂ)^d*(σ.coeff (.inf bl) w⁻¹*F5 w⁻¹^d)*w^(2*d) *
       ((-1:ℂ)^d*(w^(2*d)*F5 w⁻¹^d)⁻¹)
     = ((-1:ℂ)^d*(-1:ℂ)^d)*σ.coeff (.inf bl) w⁻¹ *
       ((w^(2*d)*F5 w⁻¹^d)*(w^(2*d)*F5 w⁻¹^d)⁻¹):=by ring
    _=σ.coeff (.inf bl) w⁻¹:=by rw[h1,mul_inv_cancel₀ a1];ring
  rw[hrat,a3,Zl,Zl,Zn,Zo,Zp,XZ,XW,Zn]
  exact Zj
   ((hM w⁻¹ (by simpa[Qj,Z6] using hzr)).trans
    (Qa _ _)) (by positivity)
 rcases Y true with⟨R₁,C₁,D,a2,h₁⟩;rcases Y false with⟨R₂,C₂,hR₂,a5,h₂⟩
 refine⟨max R₁ R₂,max C₁ C₂,D.trans (Qa _ _),a2.trans (Qa _ _),fun w v h hw=>?_⟩
 have hw2:(2:ℝ)≤‖w‖:=(D.trans (Qa _ _)).trans hw;have hw0:w≠0:=X2.mp (by linarith);set u:=v/w^4
 have husq:‖u-1‖*‖u+1‖≤1/256:=by
  rw[←Zl,show(u-1)*(u+1)=-(w^8)⁻¹ by
   simp only[u];field_simp;linear_combination h,Zo,norm_inv,Zn]
  rw[inv_le_comm₀ (pow_pos (by linarith) 8) (by norm_num)]
  calc
   (1/256:ℝ)⁻¹=2^8:=by norm_num
   _≤‖w‖^8:=Zh (by norm_num) hw2 8
 by_cases a0:‖u-1‖<1/6
 ·
  exact(h₁ w v h ((Qa _ _).trans hw)
   (by simpa[Qh,X6,qS,u] using a0)).trans
   (Zj (Qa _ _) (by positivity))
 ·
  have J:‖u-(-1)‖<1/6:=by
   rw[sub_neg_eq_add];nlinarith[X3 (u+1)]
  exact(h₂ w v h ((Qc _ _).trans hw)
   (by simpa[Qh,X6,qS,u] using J)).trans
   (Zj (Qc _ _) (by positivity))
private def qM (w:ℂ):{v:ℂ // v^2=w^8-1}:=by
 classical
 exact if h:w^8-1=0 then ⟨0,by simp[h]⟩
  else ⟨XL (XM (w^8-1)/2),by
   rw[←ZF,show((2:ℕ):ℂ)*(XM (w^8-1)/2) =
    XM (w^8-1) by push_cast;ring,exp_log h]⟩
private lemma jr {d:ℕ}(σ:qm q6 d) {w₀:ℂ}(hw₀:w₀^8≠1) :∃(r:ℝ) (v:ℂ→ℂ),0<r∧Qr ℂ v (vM w₀ r) ∧(∀ w∈vM w₀ r,v w≠0) ∧∃(a4 a3:ℂ→ℂ),Qr ℂ a4 (vM w₀ r) ∧Qr ℂ a3 (vM w₀ r) ∧(∀ w∈vM w₀ r,∀(vw:ℂ) (h:vw^2=w^8-1),(vw=v w→qK σ (.aff w vw h)=a4 w) ∧
     (vw=-v w→qK σ (.aff w vw h)=a3 w)) ∧
    (∀ w∈vM w₀ r,
     (qM w).1=v w∨(qM w).1=-v w):=by
 set v₀:=(qM w₀).1;have D:v₀^2=w₀^8-1:=(qM w₀).2;have hv₀:v₀≠0:=fun h=>hw₀ (QZ.mp (by rw[←D,h];simp))
 have o:∀(u₀:ℂ) (hu₀2:u₀^2=w₀^8-1) (hu₀:u₀≠0),∃(r:ℝ) (vu f:ℂ→ℂ),0<r ∧Qr ℂ vu (vM w₀ r) ∧Qr ℂ f (vM w₀ r) ∧vu w₀=u₀ ∧∀ w∈vM w₀ r,vu w^2=w^8-1∧vu w≠0 ∧
     ∀(vw:ℂ) (h:vw^2=w^8-1),vw=vu w→qK σ (.aff w vw h)=f w:=by
  intro u₀ hu₀2 hu₀;let p₀:C2:=.aff w₀ u₀ hu₀2;let r:=q6.qQ p₀;have hrp:0<r:=q6.qn p₀;let F5 (z:ℂ):ℂ:=(qg p₀).2.2.2.2.2.1.choose z 5
  have hF5d:Qr ℂ F5 (vM 0 r) :=
   ((qg p₀).2.2.2.2.2.1.choose_spec.1 5).differentiableOn (by simp)
  have hsub:∀ w∈vM w₀ r,w-w₀∈vM (0:ℂ) r:=fun w hw=>by
   simpa[Qh,X6] using hw
  refine⟨r,fun w=>F5 (w-w₀),fun w=>σ.coeff p₀ (w-w₀)/(F5 (w-w₀))⁻¹^d,hrp,hF5d.comp (Xz.sub (differentiableOn_const w₀)) hsub,
   ((σ.zo p₀).div ((hF5d.inv fun z hz=>by
    have hF:=xg p₀ hz;dsimp only[p₀,qC] at hF;rw[Z9 hu₀] at hF
    exact hF.2.2.2.1).pow d) (fun z hz=>QU d (Zk (by
     have hF:=xg p₀ hz;dsimp only[p₀,qC] at hF;rw[Z9 hu₀] at hF;exact hF.2.2.2.1)))).comp
    (Xz.sub (differentiableOn_const w₀)) hsub,
   ?_,fun w hw=>?_⟩
  ·
   have h0:=xg p₀ (Qe hrp)
   dsimp only[p₀,qC] at h0;rw[Z9 hu₀] at h0
   have hsymm0:(q6.q3 p₀).symm 0=p₀:=by
    rw[←q6.qv p₀,(q6.q3 p₀).left_inv (q6.qp p₀)]
   have h5:qa ((q6.q3 p₀).symm 0) 5=F5 0:=Xb h0.2.2.2.2 5;have a6:qa p₀ 5=u₀:=rfl;dsimp only;rw[XR];exact(h5.symm.trans (Xa (fun x=>qa x 5) hsymm0)).trans a6
  ·
   have hz:=hsub w hw
   have hF:=xg p₀ hz;dsimp only[p₀,qC] at hF;rw[Z9 hu₀] at hF;have J:w₀+(w-w₀)=w:=Q3 w₀ w;have hsq:F5 (w-w₀)^2=w^8-1:=(hF.2.2.1).trans (by rw[J])
   refine⟨hsq,hF.2.2.2.1,fun vw h hvw=>?_⟩
   have hpeq:(q6.q3 p₀).symm (w-w₀)=C2.aff w vw h:=by
    apply xO;refine⟨1,QX,?_⟩
    rw[one_smul,hF.2.2.2.2];ext i;have hce:=hF.2.2.2.2;have h1:(qg p₀).2.2.2.2.2.1.choose (w-w₀) 1=w:=(hF.2.1).trans J;have hceq:=zt ((q6.q3 p₀).symm (w-w₀));have a5:qa ((q6.q3 p₀).symm (w-w₀))=(qg p₀).2.2.2.2.2.1.choose (w-w₀):=hce;have h0':(qg p₀).2.2.2.2.2.1.choose (w-w₀) 0=1:=hF.1;rw[a5] at hceq;dsimp only[jp] at hceq;rw[h0',h1] at hceq
    have h2:(qg p₀).2.2.2.2.2.1.choose (w-w₀) 2=w^2:=by
     linear_combination hceq.1
    have h3:(qg p₀).2.2.2.2.2.1.choose (w-w₀) 3=w^3:=by
     linear_combination hceq.2.1+w*h2
    have h4:(qg p₀).2.2.2.2.2.1.choose (w-w₀) 4=w^4:=by
     linear_combination hceq.2.2.1+((qg p₀).2.2.2.2.2.1.choose (w-w₀) 2+w^2)*h2
    fin_cases i
    · exact h0'
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact hvw.symm
   have hω:qR.coeff p₀ (w-w₀)=(F5 (w-w₀))⁻¹:=by
    simp[qR,xB,qo,p₀,hu₀,F5]
   rw[←hpeq,xZ σ p₀ hz (hω▸Zk hF.2.2.2.1),hω]
 rcases o v₀ D hv₀ with⟨r₁,v₁,f₁,hr₁,hv₁d,a0,a2,h₁⟩
 rcases o (-v₀) (by rwa[neg_sq]) (Q8.mpr hv₀) with
  ⟨r₂,v₂,f₂,hr₂,hv₂d,hf₂d,hv₂0,h₂⟩
 have O:Qu (fun w=>v₁ w-v₂ w) w₀ :=
  (hv₁d.continuousOn.continuousAt (vL (Qe hr₁))).sub (hv₂d.continuousOn.continuousAt (vL (Qe hr₂)))
 have hne0:v₁ w₀-v₂ w₀≠0:=by
  rw[a2,hv₂0,sub_neg_eq_add,←two_mul];exact QV Q9 hv₀
 rcases Ql.mp (O.eventually_ne hne0) with⟨r₃,hr₃,Y⟩;let r:=min (min r₁ r₂) r₃;have hrp:0<r:=ZS (ZS hr₁ hr₂) hr₃
 have hsub1:vM w₀ r⊆vM w₀ r₁ :=
  Qd ((XE _ _).trans (XE _ _))
 have hsub2:vM w₀ r⊆vM w₀ r₂ :=
  Qd ((XE _ _).trans (XF _ _))
 have hsub3:vM w₀ r⊆vM w₀ r₃:=Qd (XF _ _)
 have a1:∀ w∈vM w₀ r,v₂ w=-v₁ w:=fun w hw=>by
  have hfac:(v₁ w-v₂ w)*(v₂ w+v₁ w)=0:=by
   linear_combination (h₁ w (hsub1 hw)).1-(h₂ w (hsub2 hw)).1
  exact XU ((X0.mp hfac).resolve_left (Y (hsub3 hw)))
 refine⟨r,v₁,hrp,hv₁d.mono hsub1,fun w hw=>(h₁ w (hsub1 hw)).2.1,f₁,f₂,a0.mono hsub1,hf₂d.mono hsub2,fun w hw vw h =>⟨(h₁ w (hsub1 hw)).2.2 vw h,fun hneg =>
    (h₂ w (hsub2 hw)).2.2 vw h (hneg.trans (a1 w hw).symm)⟩,
  fun w hw=>?_⟩
 have hfac:((qM w).1-v₁ w)*((qM w).1+v₁ w)=0:=by
  linear_combination (qM w).2-(h₁ w (hsub1 hw)).1
 exact(X0.mp hfac).imp QZ.mp XU
private lemma zG {d:ℕ}(σ:qm q6 d)
  {w₀:ℂ}(hw₀:w₀^8=1) :
  ∃ δ M:ℝ,0<δ∧0≤M ∧∀(w v:ℂ) (h:v^2=w^8-1),w∈vM w₀ δ →
    ‖qK σ (.aff w v h)‖≤M:=by
 let p₀:C2:=.aff w₀ 0 (by simp[hw₀]);let r₀:=q6.qQ p₀/2;have hr₀p:0<r₀:=XS (q6.qn p₀)
 have hsub:Qi (0:ℂ) r₀⊆vM 0 (q6.qQ p₀) :=
  closedBall_subset_ball (ZT (q6.qn p₀))
 have hω_ne:∀ z∈vM (0:ℂ) (q6.qQ p₀),qR.coeff p₀ z≠0:=fun z hz=>by
  have hF:=xg p₀ hz;dsimp only[p₀,qC] at hF;rw[Za (XT.mpr rfl)] at hF;simp only[qR,xB,qo,p₀,ne_eq,not_true_eq_false,↓reduceIte,pow_zero,XX,Z0,XW];exact Zk (QV (by norm_num) (QU 7 hF.2.2.2.1))
 have hcont:Qt (fun z=>σ.coeff p₀ z/(qR.coeff p₀ z)^d)
   (Qi 0 r₀) :=
  ((σ.zo p₀).continuousOn.mono hsub).div (((qR.zo p₀).continuousOn.mono hsub).pow d) (fun z hz=>QU d (hω_ne z (hsub hz)))
 rcases(Qm (0:ℂ) r₀).exists_bound_of_continuousOn hcont with⟨M,hM⟩
 have D:‖w₀‖=1:=by
  have h8:‖w₀‖^8=1:=by rw[←Zn,hw₀,Zp]
  by_contra hne;rcases lt_or_gt_of_ne hne with hlt|hgt
  · linarith[pow_lt_one₀ (X3 w₀) hlt (by norm_num:8≠0)]
  · linarith[one_lt_pow₀ hgt (by norm_num:8≠0)]
 have O:Qu (fun w:ℂ=>w^8-1) w₀ :=
  ((continuous_id.pow 8).sub Xu).continuousAt
 rcases continuousAt_iff.mp O (r₀^2) (sq_pos_of_pos hr₀p) with⟨δ₁,hδ₁,o⟩
 refine⟨min δ₁ (1/6),max M 0,ZS hδ₁ (by norm_num),Qc _ _,
  fun w v h hw=>?_⟩
 have hv2:‖v‖^2<r₀^2:=by
  rw[←Zn,h];simpa[hw₀] using o (Qd (XE _ _) hw)
 have J:‖v‖≤r₀:=by nlinarith[X3 v]
 have hvb:v∈vM (0:ℂ) (q6.qQ p₀) :=
  hsub (by simpa[Qj,Z6] using J)
 have hwb:w∈vM w₀ (‖w₀‖/6):=by
  rw[D];simpa using Qd (XF _ _) hw
 have hsymm:(q6.q3 p₀).symm v=C2.aff w v h:=by
  have hF:=xg p₀ hvb;dsimp only[p₀,qC] at hF;rw[Za (XT.mpr rfl)] at hF;exact hF.2.2.2.2.2 w h hwb
 rw[←hsymm,xZ σ p₀ hvb (hω_ne v hvb)];exact(hM v (by simpa[Qj,Z6] using J)).trans (Qa _ _)
private def xS:Finset ℂ :=
 (Finset.range 8).image fun k:ℕ=>XL (2*Real.pi*I*(k:ℂ)/8)
private lemma xd (w:ℂ):w∈xS↔w^8=1:=by
 constructor
 ·
  intro hw
  rcases mem_image.mp hw with⟨k,_,rfl⟩
  rw[←ZF,show((8:ℕ):ℂ)*(2*↑Real.pi*I*↑k/8)=↑k*(2*↑Real.pi*I)
    by push_cast;ring,Complex.exp_nat_mul_two_pi_mul_I]
 ·
  intro hw
  have h0:w≠0:=fun h=>by simp[h] at hw
  have hexp:XL (8*XM w)=1:=by
   rw[show(8:ℂ)=((8:ℕ):ℂ) by norm_num,ZF,exp_log h0,hw]
  rcases Complex.exp_eq_one_iff.mp hexp with⟨n,hn⟩;let k:ℕ:=(n % 8).toNat
  have D:k<8:=by
   have h1:=Int.emod_lt_of_pos n (by norm_num:(0:ℤ)<8);have h2:=Int.emod_nonneg n (by norm_num:(8:ℤ)≠0);omega
  have o:(n:ℤ)=8*(n/8)+(k:ℤ):=by
   have h2:=Int.emod_nonneg n (by norm_num:(8:ℤ)≠0)
   have:=(Int.mul_ediv_add_emod n 8).symm;omega
  refine mem_image.mpr ⟨k,Finset.mem_range.mpr D,?_⟩
  have hlog:XM w =
    (n/8:ℤ)*(2*↑Real.pi*I)+2*↑Real.pi*I*↑k/8:=by
   have:(n:ℂ)=8*((n/8:ℤ):ℂ)+(k:ℂ):=by exact_mod_cast o
   rw[this] at hn
   apply Zf (show(8:ℂ)≠0 by norm_num)
   linear_combination hn
  rw[←exp_log h0,hlog,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,XW]
private lemma v1 (χ:ℕ) (hχ:χ∈({0,1,2}:Finset ℕ)) (σ:qm q6 1) (hσ:qs σ χ) :
  σ.coeff qF 0=0:=by
 have hI2:I^2=-1:=I_sq;have hI3:I^3=-I:=by rw[Z1,hI2];ring
 have h0b:(0:ℂ)∈vM 0 (q6.qQ qF) :=
  Qe (q6.qn qF)
 have hsymm0:(q6.q3 qF).symm 0=qF:=by
  rw[←q6.qv qF,(q6.q3 qF).left_inv (q6.qp qF)]
 have D:∀(p:C2),qK σ (xG p) =
   if qR.coeff p 0=0 then qK σ (xG p)
   else I^((χ+1) % 4)*qK σ p:=fun p=>by
  by_cases a0:qR.coeff p 0=0
  · simp[a0]
  ·
   rw[Za a0]
   set q:=xG p
   have hp0:(0:ℂ)∈vM 0 (q6.qQ p) :=
    Qe (q6.qn p)
   have hps:(q6.q3 p).symm 0=p:=by
    rw[←q6.qv p,(q6.q3 p).left_inv (q6.qp p)]
   have hqs:q6.qE ((q6.q3 p).symm 0)∈(q6.q3 q).source:=by
    change xG _∈_;rw[hps];exact q6.qp q
   have he1:=hσ p q 0 hp0 hqs;have he2:=x0 1 0 0 (by omega) p q 0 hp0 hqs;change qR.coeff q _*_=_ at he2
   have aw:q6.q3 q (q6.qE ((q6.q3 p).symm 0))=0:=by
    change q6.q3 q (xG _)=0;rw[hps];exact q6.qv q
   rw[aw,Z0] at he1 he2
   have a2:I^((0+2*0+3*1) % 4)≠0 :=
    QU _ Qo
   have hdne:vN (q6.q3 q∘q6.qE∘(q6.q3 p).symm) 0≠0:=by
    intro h0;rw[h0,ZO] at he2;exact QV a2 a0 he2.symm
   have az:qR.coeff q 0≠0:=by
    intro h0;rw[h0,ZP] at he2;exact QV a2 a0 he2.symm
   simp only[qK,Z0]
   have hdiv:σ.coeff q 0/qR.coeff q 0 =
     (I^(χ % 4)/I^3)*(σ.coeff p 0/qR.coeff p 0):=by
    have h1:σ.coeff q 0*vN (q6.q3 q∘q6.qE∘(q6.q3 p).symm) 0 =I^(χ % 4)*σ.coeff p 0:=he1;have h2:qR.coeff q 0 *vN (q6.q3 q∘q6.qE∘(q6.q3 p).symm) 0 =I^3*qR.coeff p 0:=he2;rw[←mul_div_mul_right (σ.coeff q 0) (qR.coeff q 0) hdne,h1,h2,mul_div_mul_comm]
   rw[hdiv];congr 1
   have hIdiv:I^(χ % 4)/I^3=I^(χ % 4+1):=by
    have ag:I^3≠0:=QU 3 Qo;rw[J2 ag,Z1,XQ,show I*I^3=I^4 by ring,Qn,XX]
   rw[hIdiv]
   have hmod:∀ n:ℕ,I^(n % 4)=I^n:=fun n=>by
    conv_rhs=>rw[←Nat.div_add_mod n 4]
    rw[pow_add,XY,Qn,XZ,XW]
   rw[←hmod (χ % 4+1),Nat.mod_add_mod]
 have o:∀(w v:ℂ) (h:v^2=w^8-1),qR.coeff (.aff w v h) 0≠0 :=
  fun w v h=>x7 (by omega) h (ZC rfl) (ZC rfl)
 have aq:χ=0∨χ=1∨χ=2:=by simpa using hχ
 rcases aq with rfl|rfl|rfl
 ·
  have hq1:=D qF;rw[Za (show qR.coeff qF 0≠0 from o _ _ _)] at hq1;have hq2:=D (xG qF)
  have h2eq:xG (xG qF)=qF:=by
   simp[qF,xG]
  have a6:qR.coeff (xG qF) 0≠0:=by show qR.coeff (.aff _ _ _) 0≠0;exact o _ _ _
  rw[Za a6,h2eq,hq1] at hq2
  have h0:qK σ qF=0:=by
   have:qK σ qF=-qK σ qF:=by
    simpa[←XQ,←sq,hI2] using hq2
   linear_combination this/2
  exact(Q6.mp h0).resolve_right (QU 1 (show qR.coeff qF 0≠0 from o _ _ _))
 ·
  have ae:∀(w v:ℂ) (h:v^2=w^8-1),
    qK σ (xG (.aff w v h))=-qK σ (.aff w v h):=fun w v h=>by
   have:=D (.aff w v h);rw[Za (o w v h)] at this;simpa[hI2] using this
  let J:C2:=.aff 0 (-I) (by simp)
  have a7:qK σ qF+qK σ J=0:=by
   have h:=ae 0 I (by simp);have heq:xG qF=J:=by simp[qF,J,xG]
   change qK σ (xG qF)=-qK σ qF at h;rw[heq] at h;linear_combination h
  let hm (w:ℂ):ℂ :=
   let pv:=qM w
   (qK σ (.aff w pv.1 pv.2)-qK σ (.aff w (-pv.1) (by rw[neg_sq];exact pv.2))) /
    (2*pv.1)
  have a1:Qr ℂ hm ((xS:Set ℂ)ᶜ):=by
   intro w₀ hw₀;have hw8:w₀^8≠1:=fun h=>hw₀ ((xd w₀).mpr h);rcases jr σ hw8 with⟨r,v,hrp,ax,ab,fP,fN,hfP,hfN,hfval,hpick⟩
   have hev:hm=ᶠ[vP w₀] fun w=>(fP w-fN w)/(2*v w):=by
    filter_upwards[vL (Qe hrp)] with w hw;dsimp only[hm];rcases hpick w hw with hp|hn
    · rw[(hfval w hw _ _).1 hp,(hfval w hw _ _).2 (by rw[hp]),hp]
    ·
     rw[(hfval w hw _ _).2 hn,(hfval w hw _ _).1 (by rw[hn,neg_neg]),hn]
     have hv0:v w≠0:=ab w hw;rw[div_eq_div_iff (QV Q9 (Q8.mpr hv0)) (QV Q9 hv0)];ring
   have h0:w₀∈vM w₀ r:=Qe hrp;exact((((hfP.sub hfN).div (ax.const_mul 2) (fun w hw=>QV Q9 (ab w hw))).differentiableAt (vL h0)).congr_of_eventuallyEq hev).differentiableWithinAt
  have a3:∀ s∈xS,
    vR (fun w:ℂ=>(w-s)*hm w) (vQ s {s}ᶜ) (vP 0):=by
   intro s hs;have hs8:s^8=1:=(xd s).mp hs;have hs0:s≠0:=fun h=>by simp[h] at hs8
   rcases zG σ hs8 with⟨δ,M,hδp,hM0,hM⟩;let Q (w:ℂ):ℂ:=∑ j∈Finset.range 8,w^j*s^(7-j)
   have ad:∀ w:ℂ,w^8-1=(w-s)*Q w:=fun w=>by
    simp only[Q,Finset.sum_range_succ,Finset.sum_range_zero,←hs8];ring
   have ai:Q s≠0:=by
    have:Q s=8*s^7:=by
     simp only[Q,Finset.sum_range_succ,Finset.sum_range_zero];ring
    rw[this];exact QV (by norm_num) (QU 7 hs0)
   have au:Qu Q s :=
    (continuous_finsetSum (Finset.range 8) fun j _ =>(continuous_id.pow j).mul Xu).continuousAt
   have hQlb:∀ᶠ w in vP s,‖Q s‖/2≤‖Q w‖:=by
    have hpos:0<‖Q s‖/2:=XS (X2.mpr ai);rcases continuousAt_iff.mp au (‖Q s‖/2) hpos with⟨δq,af,ap⟩;filter_upwards[Qf s af] with w hw;have hw:=ap hw
    have htri:‖Q s‖≤‖Q w-Q s‖+‖Q w‖:=by
     calc
      ‖Q s‖=‖Q s-Q w+Q w‖:=by rw[sub_add_cancel]
      _≤‖Q s-Q w‖+‖Q w‖:=norm_add_le _ _
      _=‖Q w-Q s‖+‖Q w‖:=by rw[X4]
    have hw':‖Q w-Q s‖<‖Q s‖/2:=by simpa[X6] using hw
    linarith
   rw[Metric.tendsto_nhds];intro ε hε;have ah:0<‖Q s‖/2:=XS (X2.mpr ai);let η:ℝ:=min δ ((ε*vW (‖Q s‖/2)/(M+1))^2);have hηp:0<η:=ZS hδp (by positivity);filter_upwards[Zd (Qf s hηp),Zd hQlb,Ze] with w hw av ay;rw[Z6];have hwδ:w∈vM s δ:=Qd (XE _ _) hw;set pv:=qM w
   have hnum:‖qK σ (.aff w pv.1 pv.2) -
     qK σ (.aff w (-pv.1) (by rw[neg_sq];exact pv.2))‖≤2*M:=by
    have h1:=hM w pv.1 pv.2 hwδ;have h2:=hM w (-pv.1) (by rw[neg_sq];exact pv.2) hwδ
    linarith[X5 (qK σ (.aff w pv.1 pv.2))
     (qK σ (.aff w (-pv.1) (by rw[neg_sq];exact pv.2)))]
   have an:‖w-s‖*(‖Q s‖/2)≤‖pv.1‖^2:=by
    rw[←Zn,pv.2,ad,Zl];exact Zi av (X3 _)
   have Y:0<‖w-s‖:=X2.mpr (QY.mpr ay)
   have am:vW ‖w-s‖*vW (‖Q s‖/2)≤‖pv.1‖:=by
    rw[←Real.sqrt_mul (ZV Y)];exact(Real.sqrt_le_sqrt an).trans_eq (Real.sqrt_sq (X3 _))
   have a5:0<‖pv.1‖:=Z2 (by positivity) am
   have a9:‖w-s‖=vW ‖w-s‖*vW ‖w-s‖ :=
    (Real.mul_self_sqrt (ZV Y)).symm
   have hcalc:‖(w-s)*hm w‖≤M*vW ‖w-s‖/vW (‖Q s‖/2):=by
    simp only[hm,Zl,Zm,Complex.norm_ofNat];rw[mul_div_assoc',div_le_div_iff₀ (ZR zero_lt_two a5) (vX.mpr ah)]
    calc
     ‖w-s‖*‖qK σ (.aff w pv.1 pv.2) -
        qK σ (.aff w (-pv.1) (by rw[neg_sq];exact pv.2))‖*√(‖Q s‖/2)
      ≤ (√‖w-s‖*√‖w-s‖)*(2*M)*√(‖Q s‖/2):=by
        rw[←a9];gcongr
     _=M*√‖w-s‖*(2*(√‖w-s‖*√(‖Q s‖/2))):=by ring
     _≤M*√‖w-s‖*(2*‖pv.1‖):=by gcongr
   have ar:√‖w-s‖<ε*√(‖Q s‖/2)/(M+1):=by
    have hlt:‖w-s‖<(ε*√(‖Q s‖/2)/(M+1))^2:=by
     simpa[Qh,X6] using Qd (XF _ _) hw
    exact(Real.sqrt_lt_sqrt (ZV Y) hlt).trans_eq (Real.sqrt_sq (by positivity))
   refine Z3 hcalc ?_
   rw[Q7 (vX.mpr ah)]
   calc
    M*√‖w-s‖≤(M+1)*√‖w-s‖:=by gcongr;linarith
    _<(M+1)*(ε*√(‖Q s‖/2)/(M+1)):=by gcongr
    _=ε*√(‖Q s‖/2):=XA _ (by positivity)
  rcases qW xS a1 a3 with⟨F,hFd,hFeq⟩;rcases jY σ with⟨R,C,hR2,hC0,hgrow⟩
  have hF0:∀ w:ℂ,F w=0:=by
   refine xc hFd fun ε hε=>?_
   let R':ℝ:=max R ((2*C+1)/ε+1);have aj:2≤R':=hR2.trans (Qa _ _)
   refine⟨R',by linarith,fun w hw=>?_⟩
   have ao:R≤‖w‖:=(Qa _ _).trans hw;have hw2:2≤‖w‖:=aj.trans hw
   have hnot:w∉xS:=fun hm=>by
    have h8:‖w‖^8=1:=by rw[←Zn,(xd w).mp hm,Zp]
    have:(2:ℝ)^8≤‖w‖^8:=Zh (by norm_num) hw2 8
    linarith
   rw[hFeq w hnot];set pv:=qM w
   have hnum:‖qK σ (.aff w pv.1 pv.2) -
     qK σ (.aff w (-pv.1) (by rw[neg_sq];exact pv.2))‖≤2*C*‖w‖^2:=by
    have h1:=hgrow w pv.1 pv.2 ao;have h2:=hgrow w (-pv.1) (by rw[neg_sq];exact pv.2) ao;simpa[two_mul,add_mul] using(X5 _ _).trans (add_le_add h1 h2)
   have al:‖w‖^4/2≤‖pv.1‖:=by
    have hv2:‖pv.1‖^2≥‖w‖^8-1:=by
     have:=X5 (w^8) (w^8-1)
     have h1:‖w^8‖≤‖w^8-1‖+‖(1:ℂ)‖:=(Xa norm (sub_add_cancel (w^8) 1)).symm.trans_le (norm_add_le _ _);rw[←pv.2,Zn,Zn,Zp] at h1;linarith
    have h8:(2:ℝ)^8≤‖w‖^8:=Zh (by norm_num) hw2 8;have hsq:(‖w‖^4/2)^2≤‖pv.1‖^2:=by nlinarith
    nlinarith[X3 pv.1,show(0:ℝ)≤‖w‖^4/2 by positivity]
   have am:0<‖pv.1‖:=Z2 (by positivity) al;simp only[hm,Zm,Zl,Complex.norm_ofNat]
   have h1:‖qK σ (.aff w pv.1 pv.2) -
     qK σ (.aff w (-pv.1) (by rw[neg_sq];exact pv.2))‖/(2*‖pv.1‖) ≤
     2*C/‖w‖^2:=by
    rw[div_le_div_iff₀ (by positivity) (by positivity)]
    calc
     _≤(2*C*‖w‖^2)*‖w‖^2:=by gcongr
     _=2*C*(2*(‖w‖^4/2)):=by ring
     _≤2*C*(2*‖pv.1‖):=by gcongr
   refine h1.trans ?_
   rw[J3 (by positivity)]
   have hwb:(2*C+1)/ε≤‖w‖:=by
    have:=(Qc _ _).trans hw;linarith
   rw[J3 hε] at hwb
   calc
    2*C≤2*C+1:=by linarith
    _≤‖w‖*ε:=hwb
    _≤ε*‖w‖^2:=by nlinarith[hε,hw2]
  have ac:(0:ℂ)∉xS:=fun hm=>by
   have:=(xd 0).mp hm;norm_num at this
  have ak:hm 0=0:=by rw[←hFeq 0 ac,hF0 0]
  have aa:(qM 0).1=I∨(qM 0).1=-I:=by
   have hfac:((qM 0).1-I)*((qM 0).1+I)=0:=by
    have h2:=(qM 0).2;simp at h2
    calc
     ((qM 0).1-I)*((qM 0).1+I)
      = (qM 0).1^2-I^2:=by ring
     _=0:=by rw[h2,hI2];ring
   exact(X0.mp hfac).imp QZ.mp XU
  have a4:qK σ qF-qK σ J=0:=by
   have a8:2*(qM 0).1≠0:=QV Q9
    (by rcases aa with h|h<;>simp[h,Qo])
   have O:=(Q6.mp ak).resolve_right a8;rcases aa with hp|hn
   ·
    have e1:C2.aff 0 (qM 0).1 (qM 0).2=qF:=by
     apply xO;exact⟨1,QX,by simp[qa,qF,hp]⟩
    have e2:C2.aff 0 (-(qM 0).1) (by rw[neg_sq];exact(qM 0).2)=J:=by
     apply xO;exact⟨1,QX,by simp[qa,J,hp]⟩
    rwa[e1,e2] at O
   ·
    have e1:C2.aff 0 (qM 0).1 (qM 0).2=J:=by
     apply xO;exact⟨1,QX,by simp[qa,J,hn]⟩
    have e2:C2.aff 0 (-(qM 0).1) (by rw[neg_sq];exact(qM 0).2)=qF:=by
     apply xO;exact⟨1,QX,by simp[qa,qF,hn]⟩
    rw[e1,e2] at O;linear_combination -O
  have hr0:qK σ qF=0:=by linear_combination (a7+a4)/2
  exact(Q6.mp hr0).resolve_right (QU 1 (show qR.coeff qF 0≠0 from o _ _ _))
 ·
  have hq1:=D qF;rw[Za (show qR.coeff qF 0≠0 from o _ _ _)] at hq1;have hq2:=D (xG qF);have h2eq:xG (xG qF)=qF:=by simp[qF,xG]
  have a6:qR.coeff (xG qF) 0≠0:=by show qR.coeff (.aff _ _ _) 0≠0;exact o _ _ _
  rw[Za a6,h2eq,hq1] at hq2
  have h0:qK σ qF=0:=by
   have:qK σ qF=-qK σ qF:=by
    simpa[hI3,←XQ,←sq,hI2] using hq2
   linear_combination this/2
  exact(Q6.mp h0).resolve_right (QU 1 (show qR.coeff qF 0≠0 from o _ _ _))
private lemma v3 (d:ℕ) (σ:qm q6 d) (hjet:∀ k<4*d+1,QT k (σ.coeff qF) 0=0) :
  ∀ p:C2,σ.coeff p 0=0:=by
 let P (w:ℂ):ℂ :=
  let pv:=qM w
  qK σ (.aff w pv.1 pv.2)*qK σ (.aff w (-pv.1) (by rw[neg_sq];exact pv.2))
 have hP_holo:Qr ℂ P ((xS:Set ℂ)ᶜ):=by
  intro w₀ hw₀;have hw8:w₀^8≠1:=fun h=>hw₀ ((xd w₀).mpr h);rcases jr σ hw8 with⟨r,v,hrp,_,_,fP,fN,hfP,hfN,hfval,hpick⟩
  have hev:P=ᶠ[vP w₀] fun w=>fP w*fN w:=by
   filter_upwards[vL (Qe hrp)] with w hw;dsimp only[P];rcases hpick w hw with hp|hn
   · rw[(hfval w hw _ _).1 hp,(hfval w hw _ _).2 (by rw[hp])]
   · rw[(hfval w hw _ _).2 hn,(hfval w hw _ _).1 (by rw[hn,neg_neg]),XP]
  exact(((hfP.mul hfN).differentiableAt (vL (Qe hrp))).congr_of_eventuallyEq hev).differentiableWithinAt
 have hP_rem:∀ s∈xS,
   vR (fun w:ℂ=>(w-s)*P w) (vQ s {s}ᶜ) (vP 0):=by
  intro s hs;rcases zG σ ((xd s).mp hs) with⟨δ,M,hδp,hM0,hM⟩;rw[Metric.tendsto_nhds];intro ε hε;let η:ℝ:=min δ (ε/(M^2+1));have hηp:0<η:=ZS hδp (ZQ hε (by positivity));filter_upwards[Zd (Qf s hηp)] with w hw;have hwδ:=Qd (XE _ _) hw
  have aq:‖w-s‖<ε/(M^2+1):=by
   have h1:dist w s<min δ (ε/(M^2+1)):=by simpa only[Qh] using hw
   rw[X6] at h1;exact Z2 h1 (XF _ _)
  rw[Z6,Zl]
  have hPb:‖P w‖≤M^2:=by
   calc
    ‖P w‖=‖qK σ (.aff w (qM w).1 (qM w).2)‖*‖qK σ (.aff w (-(qM w).1) (by rw[neg_sq];exact(qM w).2))‖:=Zl _ _
    _≤M*M:=mul_le_mul (hM _ _ _ hwδ) (hM _ _ _ hwδ) (X3 _) hM0
    _=M^2:=(sq M).symm
  calc
   ‖w-s‖*‖P w‖≤‖w-s‖*(M^2+1):=by
     gcongr;linarith
   _<(ε/(M^2+1))*(M^2+1):=by gcongr
   _=ε:=Q4 _ (by positivity)
 rcases qW xS hP_holo hP_rem with⟨F,hFd,hFeq⟩;rcases jY σ with⟨R,C,hR2,hC0,hgrow⟩
 have a9:∃ R' C':ℝ,1≤R'∧0≤C' ∧
   ∀ w:ℂ,R'≤‖w‖→‖F w‖≤C'*‖w‖^(4*d):=by
  refine⟨R,C^2,by linarith,ZZ C,fun w hw=>?_⟩
  have hnot:w∉xS:=fun hm=>by
   have h8:‖w‖^8=1:=by rw[←Zn,(xd w).mp hm,Zp]
   have:(2:ℝ)^8≤‖w‖^8:=Zh (by norm_num) (hR2.trans hw) 8
   linarith
  rw[hFeq w hnot];dsimp only[P];rw[Zl]
  calc
   _≤(C*‖w‖^(2*d))*(C*‖w‖^(2*d)) :=
     mul_le_mul (hgrow _ _ _ hw) (hgrow _ _ _ hw) (X3 _) (by positivity)
   _=C^2*‖w‖^(4*d):=by rw[sq,show 4*d=2*d+2*d by omega,pow_add];ring
 have an:(0:ℂ)^8≠1:=by norm_num
 rcases jr σ an with⟨r₁,v₁,hr₁,hv₁d,a7,fP,fN,hfP,hfN,hfval,hpick⟩;let r₀:=min r₁ (q6.qQ qF);have a1:0<r₀:=ZS hr₁ (q6.qn qF);let F5 (z:ℂ):ℂ:=(qg qF).2.2.2.2.2.1.choose z 5
 have hF_fac:∃ g:ℂ→ℂ,Qr ℂ g (vM 0 r₀) ∧
   F=ᶠ[vP 0] fun z=>σ.coeff qF z*g z:=by
  have D:(0:ℂ)∈vM (0:ℂ) r₁:=Qe hr₁
  have a2:I=v₁ 0∨I=-v₁ 0:=by
   have:(I-v₁ 0)*(I+v₁ 0)=0:=by
    have h1:=(hfval 0 D);clear h1;have hp:=hpick 0 D
    have hv2:v₁ 0^2=-1:=by
     rcases hp with h|h
     · have:=(qM 0).2;rw[h] at this;simpa using this
     · have:=(qM 0).2;rw[h,neg_sq] at this;simpa using this
    rw[show(I-v₁ 0)*(I+v₁ 0)=I^2-v₁ 0^2 by
     ring,
     I_sq,hv2,XR]
   exact(X0.mp this).imp QZ.mp XU
  have hF5d:Qr ℂ F5 (vM 0 (q6.qQ qF)) :=
   ((qg qF).2.2.2.2.2.1.choose_spec.1 5).differentiableOn (by simp)
  have J:∀ z∈vM (0:ℂ) (q6.qQ qF),qK σ ((q6.q3 qF).symm z)=σ.coeff qF z*F5 z^d ∧
    ∃ h:F5 z^2=z^8-1,(q6.q3 qF).symm z=.aff z (F5 z) h:=fun z hz=>by
   have hF:=xg qF hz;dsimp only[qF,qC] at hF;rw[Z9 Qo] at hF;simp only[ZN] at hF
   have hω:qR.coeff qF z=(F5 z)⁻¹:=by
    simp[qR,xB,qo,qF,Qo,F5]
   have hr:=xZ σ qF hz (hω▸Zk hF.2.2.2.1);rw[hω,inv_pow,div_inv_eq_mul] at hr;have hF1:(qg qF).2.2.2.2.2.1.choose z 1=z:=hF.2.1;have ad:F5 z^2=z^8-1:=hF.2.2.1
   refine⟨hr,ad,xO (p:=(q6.q3 qF).symm z) (q:=.aff z (F5 z) ad) ⟨1,QX,?_⟩⟩
   rw[one_smul];have hce:qa ((q6.q3 qF).symm z)=(qg qF).2.2.2.2.2.1.choose z:=hF.2.2.2.2;have hF0:(qg qF).2.2.2.2.2.1.choose z 0=1:=hF.1;have hceq:=zt ((q6.q3 qF).symm z);rw[hce] at hceq ⊢;dsimp only[jp] at hceq;rw[hF0,hF1] at hceq;set G:=(qg qF).2.2.2.2.2.1.choose z;have h2:G 2=z^2:=by linear_combination hceq.1
   have h3:G 3=z^3:=by linear_combination hceq.2.1+z*h2
   have h4:G 4=z^4:=by linear_combination hceq.2.2.1+(G 2+z^2)*h2
   ext i;fin_cases i
   · exact hF0
   · exact hF1
   · exact h2
   · exact h3
   · exact h4
   · rfl
  have ac:F5 0=I:=by
   rcases(J 0 (Qe (q6.qn qF))).2 with⟨_,heq⟩
   have hs:(q6.q3 qF).symm 0=qF:=by
    rw[←q6.qv qF,(q6.q3 qF).left_inv (q6.qp qF)]
   rw[hs] at heq;simpa[qF,qa] using(Xa (fun p=>qa p 5) heq).symm
  have O:F=ᶠ[vP 0] fun z=>fP z*fN z:=by
   have h0c:((xS:Set ℂ)ᶜ)∈vP (0:ℂ) :=
    xS.finite_toSet.isClosed.isOpen_compl.mem_nhds
     (fun h=>by have:=(xd 0).mp h;norm_num at this)
   filter_upwards[h0c,vL D] with z hz1 hz2;rw[hFeq z hz1];dsimp only[P];rcases hpick z hz2 with hp|hn
   · rw[(hfval z hz2 _ _).1 hp,(hfval z hz2 _ _).2 (by rw[hp])]
   · rw[(hfval z hz2 _ _).2 hn,(hfval z hz2 _ _).1 (by rw[hn,neg_neg]),XP]
  rcases a2 with hIp|hIn
  ·
   have hca:Qu (fun z=>F5 z+v₁ z) 0 :=
    (hF5d.continuousOn.continuousAt (vL (Qe (q6.qn qF)))).add
    (hv₁d.continuousOn.continuousAt (vL D))
   have hne:F5 0+v₁ 0≠0:=by
    rw[ac,←hIp,←two_mul];exact QV Q9 Qo
   refine⟨fun z=>F5 z^d*fN z,((hF5d.mono (Qd (XF _ _))).pow d).mul (hfN.mono (Qd (XE _ _))),?_⟩
   filter_upwards[O,vL (Qe a1),hca.eventually_ne hne] with z hFz hz hsum;have hz1:z∈vM 0 r₁:=Qd (XE _ _) hz
   have hz2:z∈vM 0 (q6.qQ qF) :=
    Qd (XF _ _) hz
   rcases J z hz2 with⟨hr,hsq,heq⟩
   have Y:v₁ z^2=z^8-1:=by
    rcases hpick z hz1 with h|h
    · have:=(qM z).2;rwa[h] at this
    · have:=(qM z).2;rwa[h,neg_sq] at this
   have a3:F5 z=v₁ z:=QZ.mp
    ((X0.mp (show(F5 z-v₁ z)*(F5 z+v₁ z)=0 by
     linear_combination hsq-Y)).resolve_right hsum)
   rw[hFz,←(hfval z hz1 (F5 z) hsq).1 a3,←heq,hr,XQ]
  ·
   have hca:Qu (fun z=>F5 z-v₁ z) 0 :=
    (hF5d.continuousOn.continuousAt (vL (Qe (q6.qn qF)))).sub
    (hv₁d.continuousOn.continuousAt (vL D))
   have hne:F5 0-v₁ 0≠0:=by
    rw[ac,show v₁ 0=-I by linear_combination hIn,sub_neg_eq_add,←two_mul];exact QV Q9 Qo
   refine⟨fun z=>F5 z^d*fP z,((hF5d.mono (Qd (XF _ _))).pow d).mul (hfP.mono (Qd (XE _ _))),?_⟩
   filter_upwards[O,vL (Qe a1),hca.eventually_ne hne] with z hFz hz hdiff;have hz1:z∈vM 0 r₁:=Qd (XE _ _) hz
   have hz2:z∈vM 0 (q6.qQ qF) :=
    Qd (XF _ _) hz
   rcases J z hz2 with⟨hr,hsq,heq⟩
   have Y:v₁ z^2=z^8-1:=by
    rcases hpick z hz1 with h|h
    · have:=(qM z).2;rwa[h] at this
    · have:=(qM z).2;rwa[h,neg_sq] at this
   have a3:F5 z=-v₁ z:=XU
    ((X0.mp (show(F5 z-v₁ z)*(F5 z+v₁ z)=0 by
     linear_combination hsq-Y)).resolve_left hdiff)
   rw[hFz,←(hfval z hz1 (F5 z) hsq).2 a3,←heq,hr];ring
 rcases hF_fac with⟨g,hgd,ah⟩
 have af:∀ k<4*d+1,QT k F 0=0:=by
  intro k hk;rw[ah.iteratedDeriv_eq]
  have hsc:Qx ℂ k (σ.coeff qF) 0 :=
   (((σ.zo qF).contDiffOn (n:=∞) Qg).contDiffAt
    (vL (Qe (q6.qn qF)))).of_le
    (by exact_mod_cast le_top)
  have hgc:Qx ℂ k g 0 :=
   (((hgd.contDiffOn (n:=∞) Qg).contDiffAt
    (vL (Qe a1))).of_le (by exact_mod_cast le_top))
  rw[show(fun z=>σ.coeff qF z*g z)=σ.coeff qF*g from rfl,iteratedDeriv_mul hsc hgc]
  refine sum_eq_zero fun i hi=>?_
  rw[hjet i (Z3 (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hk)];simp
 have hF0:∀ w:ℂ,F w=0:=j5 hFd a9 af
 have hprod0:∀ᶠ z in vP (0:ℂ),fP z*fN z=0:=by
  have h0c:((xS:Set ℂ)ᶜ)∈vP (0:ℂ) :=
   xS.finite_toSet.isClosed.isOpen_compl.mem_nhds
    (fun h=>by have:=(xd 0).mp h;norm_num at this)
  filter_upwards[h0c,vL (Qe hr₁)] with z hz1 hz2;have h0:=hF0 z;rw[hFeq z hz1] at h0;dsimp only[P] at h0;rcases hpick z hz2 with hp|hn
  · rwa[(hfval z hz2 _ _).1 hp,(hfval z hz2 _ _).2 (by rw[hp])] at h0
  · rwa[(hfval z hz2 _ _).2 hn,(hfval z hz2 _ _).1 (by rw[hn,neg_neg]),XP] at h0
 have ab:QC ℂ fP 0 :=
  (hfP.analyticOnNhd Qg) 0 (Qe hr₁)
 have aa:QC ℂ fN 0 :=
  (hfN.analyticOnNhd Qg) 0 (Qe hr₁)
 have ap:(∀ᶠ z in vP (0:ℂ),fP z=0)∨(∀ᶠ z in vP (0:ℂ),fN z=0):=by
  by_cases hP:∀ᶠ z in vP (0:ℂ),fP z=0
  · exact ZC hP
  ·
   right
   rcases ab.eventually_eq_zero_or_eventually_ne_zero with h|hne
   · exact absurd h hP
   ·
    have ag:∀ᶠ z in vQ (0:ℂ) {(0:ℂ)}ᶜ,fN z=0:=by
     filter_upwards[hne,Zd hprod0] with z h1 h2;exact(X0.mp h2).resolve_left h1
    exact aa.eventually_eq_zero_or_eventually_ne_zero.resolve_right fun al=>by
     rcases(al.and ag).exists with⟨_,h1,h2⟩;exact h1 h2
 have o:∀(u₀:ℂ) (hu₀2:u₀^2=(0:ℂ)^8-1),(∀ᶠ z in vP (0:ℂ),∀(vw:ℂ) (h:vw^2=z^8-1),vw=(if u₀=v₁ 0 then v₁ z else -v₁ z) →
     qK σ (.aff z vw h)=0) →
   ∀ p:C2,σ.coeff p 0=0:=by
  intro u₀ hu₀2 hev;have hu₀:u₀≠0:=fun h=>by simp[h] at hu₀2
  let p₀:C2:=.aff 0 u₀ hu₀2
  refine xC σ p₀ ?_
  let G5 (z:ℂ):ℂ:=(qg p₀).2.2.2.2.2.1.choose z 5
  have ak:Qu G5 0 :=
   ((qg p₀).2.2.2.2.2.1.choose_spec.1 5).continuousOn.continuousAt (vL (Qe (q6.qn p₀)))
  have aj:G5 0=u₀:=by
   have hF:=xg p₀ (Qe (q6.qn p₀));dsimp only[p₀,qC] at hF;rw[Z9 hu₀] at hF
   have hs:(q6.q3 p₀).symm 0=p₀:=by
    rw[←q6.qv p₀,(q6.q3 p₀).left_inv (q6.qp p₀)]
   have h5:=Xb hF.2.2.2.2 5;rw[hs] at h5;exact h5.symm
  let target (z:ℂ):ℂ:=if u₀=v₁ 0 then v₁ z else -v₁ z
  have htc:Qu target 0:=by
   have ae:=hv₁d.continuousOn.continuousAt (vL (Qe hr₁))
   by_cases h:u₀=v₁ 0<;>simp only[target,h,↓reduceIte]
   · exact ae
   · exact ae.neg
  have a5:G5 0+target 0≠0:=by
   have hu_eq:target 0=u₀:=by
    by_cases h:u₀=v₁ 0
    · simp[target,h]
    ·
     simp only[target,h,↓reduceIte]
     have hv2:v₁ 0^2=(0:ℂ)^8-1:=by
      rcases hpick 0 (Qe hr₁) with hp|hn
      · have:=(qM 0).2;rwa[hp] at this
      · have:=(qM 0).2;rwa[hn,neg_sq] at this
     exact(XU ((X0.mp
      (show(u₀-v₁ 0)*(u₀+v₁ 0)=0 by linear_combination hu₀2-hv2)).resolve_left (QY.mpr h))).symm
   rw[aj,hu_eq,←two_mul];exact QV Q9 hu₀
  filter_upwards[hev,vL (Qe (q6.qn p₀)),vL (Qe hr₁),(ak.add htc).eventually_ne a5] with z hz hzp hz1 hne;have hF:=xg p₀ hzp;dsimp only[p₀,qC] at hF;rw[Z9 hu₀] at hF;have a0:G5 z^2=z^8-1:=(hF.2.2.1).trans (by rw[ZN]);have ai:(qg p₀).2.2.2.2.2.1.choose z 1=z:=(hF.2.1).trans (ZN z)
  have am:target z^2=z^8-1:=by
   have hv2:v₁ z^2=z^8-1:=by
    rcases hpick z hz1 with hp|hn
    · have:=(qM z).2;rwa[hp] at this
    · have:=(qM z).2;rwa[hn,neg_sq] at this
   by_cases h:u₀=v₁ 0<;>simp[target,h,hv2]
  have ao:G5 z=target z:=QZ.mp ((X0.mp
   (show(G5 z-target z)*(G5 z+target z)=0 by linear_combination a0-am)).resolve_right hne)
  have hpeq:(q6.q3 p₀).symm z=C2.aff z (G5 z) a0:=by
   apply xO;refine⟨1,QX,?_⟩
   rw[one_smul];set G:=(qg p₀).2.2.2.2.2.1.choose z;have hce:qa ((q6.q3 p₀).symm z)=G:=hF.2.2.2.2;have hG0:G 0=1:=hF.1;have hceq:=zt ((q6.q3 p₀).symm z);rw[hce] at hceq ⊢;dsimp only[jp] at hceq;rw[hG0,ai] at hceq;have h2:G 2=z^2:=by linear_combination hceq.1
   have h3:G 3=z^3:=by linear_combination hceq.2.1+z*h2
   have h4:G 4=z^4:=by linear_combination hceq.2.2.1+(G 2+z^2)*h2
   ext i;fin_cases i
   · exact hG0
   · exact ai
   · exact h2
   · exact h3
   · exact h4
   · rfl
  have hrat0:qK σ ((q6.q3 p₀).symm z)=0:=by
   rw[hpeq];exact hz (G5 z) a0 ao
  have hω:qR.coeff p₀ z=(G5 z)⁻¹:=by
   simp[qR,xB,qo,p₀,hu₀,G5]
  have a8:qR.coeff p₀ z≠0:=hω▸Zk hF.2.2.2.1;rw[xZ σ p₀ hzp a8] at hrat0;exact(Q6.mp hrat0).resolve_right (QU d a8)
 have a6:v₁ 0^2=(0:ℂ)^8-1:=by
  rcases hpick 0 (Qe hr₁) with hp|hn
  · have:=(qM 0).2;rwa[hp] at this
  · have:=(qM 0).2;rwa[hn,neg_sq] at this
 rcases ap with hP0|ag
 ·
  refine o (v₁ 0) a6 ?_
  filter_upwards[hP0,vL (Qe hr₁)] with z hz0 hz1 vw h hvw;rw[Z9 rfl] at hvw;rw[(hfval z hz1 vw h).1 hvw,hz0]
 ·
  have a4:-v₁ 0≠v₁ 0:=fun h =>
   a7 0 (Qe hr₁) (by linear_combination -h/2)
  refine o (-v₁ 0) (by rwa[neg_sq]) ?_
  filter_upwards[ag,vL (Qe hr₁)] with z hz0 hz1 vw h hvw;rw[Za a4] at hvw;rw[(hfval z hz1 vw h).2 hvw,hz0]
private def jd (r:ℕ) (b:Fin (2*r+1)) :
  qm q6 (4*r) :=
 xB (4*r) (4*b.val) 0 (by have:=b.isLt;omega)
private lemma jF (r:ℕ) (b:Fin (2*r+1)) :
  qs (jd r b) 0:=by
 intro p q z hz hqs;have h:=x0 (4*r) (4*b.val) 0 (by have:=b.isLt;omega) p q z hz hqs;have hmod:(4*b.val+2*0+3*(4*r)) % 4=0 % 4:=by omega
 rw[hmod] at h;exact h
private lemma k2 (r:ℕ) :QJ ℂ (fun b:Fin (2*r+1) =>
   fun w:vM (0:ℂ) (q6.qQ qF)=>(jd r b).coeff qF w.1):=by
 let F5 (z:ℂ):ℂ:=(qg qF).2.2.2.2.2.1.choose z 5;let g (z:ℂ):ℂ:=(F5 z)⁻¹^(4*r)
 have hF5ne:∀ z∈vM (0:ℂ) (q6.qQ qF),F5 z≠0:=fun z hz=>by
  have hF:=xg qF hz;dsimp only[qF,qC] at hF;rw[Z9 Qo] at hF;exact hF.2.2.2.1
 have hrp:0<q6.qQ qF:=q6.qn qF;have hg0:g 0≠0:=QU _ (Zk (hF5ne 0 (Qe hrp)))
 have hgd:Qr ℂ g (vM 0 (q6.qQ qF)) :=
  ((((qg qF).2.2.2.2.2.1.choose_spec.1 5).differentiableOn (by simp)).inv hF5ne).pow _
 have hfn:(fun b:Fin (2*r+1) =>fun w:vM (0:ℂ) (q6.qQ qF)=>(jd r b).coeff qF w.1) =(fun b:Fin (2*r+1) =>
   fun w:vM (0:ℂ) (q6.qQ qF)=>g w.1*w.1^(4*b.val)):=by
  ext b w;have hF:=xg qF w.2;dsimp only[qF,qC] at hF;rw[Z9 Qo] at hF;have h1:(qg qF).2.2.2.2.2.1.choose w.1 1=w.1:=(hF.2.1).trans (ZN w.1)
  change(if I≠0 then _ else _)=_;rw[Z9 Qo];dsimp only;rw[h1,pow_zero,XX,XP]
 rw[hfn]
 exact jk hrp hg0 hgd (fun b=>4*b.val)
  (fun b₁ b₂ h=>Fin.ext (Nat.eq_of_mul_eq_mul_left (by norm_num) h))
private def ji:ℂ:=(1+I)/(vW 2:ℂ)
private lemma vs:ji^2=I:=by
 have h2:((vW 2:ℝ):ℂ)^2=2:=by
  rw[←ofReal_pow,Real.sq_sqrt (by norm_num)];norm_num
 have hne:((vW 2:ℝ):ℂ)≠0 :=
  ZG.mpr (ZW (vX.mpr two_pos))
 rw[ji,J4,h2,J2 (two_ne_zero' ℂ)]
 calc
  (1+I)^2=1+2*I+I^2:=by ring
  _=I*2:=by rw[I_sq];ring
private lemma zK:ji^4=-1:=by
 rw[show(4:ℕ)=2*2 from rfl,XY,vs,I_sq]
private lemma vr:ji≠0:=fun h=>by
 have:=zK;rw[h] at this;norm_num at this
private lemma ke:‖ji‖=1:=by
 have h4:‖ji‖^4=1:=by rw[←Zn,zK,Zo,Zp]
 by_contra hne;rcases lt_or_gt_of_ne hne with hlt|hgt
 · linarith[pow_lt_one₀ (X3 ji) hlt (by norm_num:4≠0)]
 · linarith[one_lt_pow₀ hgt (by norm_num:4≠0)]
private def qc (k:Fin 4):ℂ:=I^k.val*ji
private lemma qA (k:Fin 4):qc k^4=-1:=by
 rw[qc,XV,←XY,XP k.val 4,XY,Qn,XZ,XW,zK]
private lemma x4 (k:Fin 4):‖qc k‖=1:=by
 simp[qc,ke]
private lemma x6 (k:Fin 4):qc k≠0 :=
 QV (QU _ Qo) vr
private lemma qO {j k:Fin 4}(hjk:j≠k) :
  (1:ℝ)≤‖qc j-qc k‖:=by
 have hsub:‖qc j-qc k‖=‖I^j.val-I^k.val‖:=by
  rw[qc,qc,←sub_mul,Zl,ke,XX]
 rw[hsub];have hI3:I^3=-I:=by rw[Z1,I_sq];ring
 have D:(1:ℝ)≤‖(1:ℂ)-I‖:=by
  have:1≤((1:ℂ)-I).re:=by simp
  exact this.trans (Complex.re_le_norm _)
 have o:(1:ℝ)≤‖(1:ℂ)+I‖:=by
  have:1≤((1:ℂ)+I).re:=by simp
  exact this.trans (Complex.re_le_norm _)
 fin_cases j<;>fin_cases k
 any_goals exact absurd rfl hjk
 all_goals dsimp only[J8,Fin.val_one,Fin.val_two,show(3:Fin 4).val=3 from rfl]
 all_goals simp only[pow_zero,Z0,I_sq,hI3]
 · exact D
 · norm_num
 · simpa[sub_neg_eq_add] using o
 · rwa[X4]
 · simpa[show I - -1=1+I by ring] using o
 · rw[show I - -I=(2:ℂ)*I by ring,Zl];norm_num
 · norm_num
 · rw[X4];simpa[show I - -1=1+I by ring] using o
 · rw[show(-1:ℂ) - -I=-(1-I) by ring,Zo];exact D
 · rw[X4];simpa[sub_neg_eq_add] using o
 · rw[show -I-I=-(2:ℂ)*I by ring,Zl];norm_num
 · rw[show -I - -1=1-I by ring];exact D
private lemma zX {j k:Fin 4}(h:qc j=qc k):j=k:=by
 by_contra hne
 have:=qO hne;rw[h,XR,Zq] at this;linarith
private def qe (k:Fin 4) (v w:ℂ):ℂ:=w-qc k*v
private lemma zC (v w:ℂ):(∏ k:Fin 4,qe k v w)=v^4+w^4:=by
 have hI3:I^3=-I:=by rw[Z1,I_sq];ring
 rw[Xi];simp only[qe,qc,J8,Fin.val_one,Fin.val_two,show(3:Fin 4).val=3 from rfl,pow_zero,Z0,I_sq,hI3]
 calc
  (w-1*ji*v)*(w-I*ji*v) *
     (w - -1*ji*v)*(w - -I*ji*v)
   = (w^2-ji^2*v^2)*(w^2-I^2*ji^2*v^2):=by ring
  _=w^4-ji^4*v^4:=by rw[I_sq];ring
  _=v^4+w^4:=by rw[zK];ring
private lemma zn {j k:Fin 4}(hjk:j≠k):qe j 1 (qc k)≠0:=by
 simp only[qe,XX,QY];exact fun h=>hjk (zX h.symm)
private lemma xH (k:Fin 4) (w:ℂ):qe k 1 w=0↔w=qc k:=by
 simp[qe,QZ]
private def kN:ℂ :=
 -(qe 1 1 (qc 0)^2*qe 2 1 (qc 0)*qe 3 1 (qc 0))
private def kx:ℂ :=
 -(qe 0 1 (qc 1)^2*qe 2 1 (qc 1)*qe 3 1 (qc 1))
private lemma kh:kN≠0:=Q8.mpr <|
 QV (QV (QU 2 (zn (by omega)))
  (zn (by omega))) (zn (by omega))
private lemma jZ:kx≠0:=Q8.mpr <|
 QV (QV (QU 2 (zn (by omega)))
  (zn (by omega))) (zn (by omega))
private inductive C1:Type
 | gen (u v w s:ℂ) (hnorm:v=1∨(v=0∧w=1))
   (hf:u^4+v^4+w^4=0)
   (hl0:qe 0 v w≠0) (hl1:qe 1 v w≠0)
   (hs:s^4=qe 1 v w/qe 0 v w)
 | z7 (s₀:ℂ) (hs₀:s₀^4=kN)
 | z8 (t₁:ℂ) (ht₁:t₁^4=kx)
private def jW:ℂ:=XL (XM kx/4)
private lemma kk:jW^4=kx:=by
 rw[jW,←ZF,
  show((4:ℕ):ℂ)*(XM kx/4)=XM kx by push_cast;ring,
  exp_log jZ]
private def jE:C1:=.z8 jW kk
private lemma qZ {v w s:ℂ}(hl0:qe 0 v w≠0) (hl1:qe 1 v w≠0)
  (hs:s^4=qe 1 v w/qe 0 v w):s≠0:=fun h0 =>
 QW hl1 hl0 (by rw[←hs,h0];norm_num)
private def zr:Fin 10→vS 4:=![0,0,0,0,0,0,1,1,1,3]
private def q4:C1→Fin 10→ℂ
 | .gen u v w s _ _ _ _ _ =>
  ![u^2,v^2,w^2,u*v,u*w,v*w,u*v*s,v*qe 0 v w*s,w*qe 0 v w*s,u*v*s⁻¹]
 | .z7 s₀ _=>![0,1,qc 0^2,0,0,qc 0,s₀,0,0,0]
 | .z8 t₁ _=>![0,1,qc 1^2,0,0,qc 1,0,0,0,t₁]
private lemma kL (p:C1):∃ i:Fin 10,zr i=0∧q4 p i≠0:=by
 cases p with
 | gen u v w s hnorm _ _ _ _ =>
  rcases hnorm with rfl|⟨rfl,rfl⟩
  · exact⟨1,rfl,by simp[q4]⟩
  · exact⟨2,rfl,by simp[q4]⟩
 | z7 _ _=>exact⟨1,rfl,by simp[q4]⟩
 | z8 _ _=>exact⟨1,rfl,by simp[q4]⟩
private lemma kK (p:C1) :
  ∃ i:Fin 10,(zr i=1∨zr i=3)∧q4 p i≠0:=by
 cases p with
 | gen u v w s hnorm _ hl0 hl1 hs =>
  have hsne:=qZ hl0 hl1 hs;rcases hnorm with rfl|⟨rfl,rfl⟩
  · exact⟨7,ZC rfl,by simp[q4,hl0,hsne]⟩
  · exact⟨8,ZC rfl,by simp[q4,qe,hsne]⟩
 | z7 s₀ hs₀ =>
  exact⟨6,ZC rfl,fun h=>kh (by rw[←hs₀,show s₀=0 from h];norm_num)⟩
 | z8 t₁ ht₁ =>
  exact⟨9,ZD rfl,fun h=>jZ (by rw[←ht₁,show t₁=0 from h];norm_num)⟩
private lemma za (p:C1):q4 p≠0:=fun h=>by
 rcases kL p with⟨i,_,hi⟩;exact hi (Xb h i)
private lemma kD {p q:C1}(h:∃ c:ℂ,c≠0∧q4 p=c•q4 q) :
  p=q:=by
 rcases h with⟨c,hc,heq⟩;have h1:=Xb heq 1;have h7:=Xb heq 7;have h6:=Xb heq 6;have D:=Xb heq 9
 cases p with
 | gen u₁ v₁ w₁ s₁ hn₁ hf₁ hl0₁ hl1₁ hs₁ =>
  have hs1:=qZ hl0₁ hl1₁ hs₁
  cases q with
  | gen u₂ v₂ w₂ s₂ hn₂ hf₂ hl0₂ hl1₂ hs₂ =>
   rcases hn₁ with rfl|⟨rfl,rfl⟩<;>rcases hn₂ with rfl|⟨rfl,rfl⟩
   ·
    have hc1:c=1:=by simpa[q4] using h1.symm
    have hu:u₁=u₂:=by simpa[q4,hc1] using Xb heq 3
    have hw:w₁=w₂:=by simpa[q4,hc1] using Xb heq 5
    subst hu;subst hw;have hs:s₁=s₂:=Zf hl0₁ (by simpa[q4,hc1] using h7);subst hs;rfl
   · simp[q4] at h1
   · simp[q4,hc.symm] at h1
   ·
    have hc1:c=1:=by simpa[q4] using(Xb heq 2).symm
    have hu:u₁=u₂:=by simpa[q4,hc1] using Xb heq 4
    have hs:s₁=s₂:=by simpa[q4,hc1,qe] using Xb heq 8
    subst hu;subst hs;rfl
  | z7 _ _ =>
   rcases hn₁ with rfl|⟨rfl,rfl⟩
   · simp[q4,hl0₁,hs1] at h7
   · simp[q4,hc.symm] at h1
  | z8 _ _ =>
   rcases hn₁ with rfl|⟨rfl,rfl⟩
   · simp[q4,hl0₁,hs1] at h7
   · simp[q4,hc.symm] at h1
 | z7 s₁ hs₁ =>
  have hs1:s₁≠0:=fun h=>kh (by rw[←hs₁,h];norm_num)
  cases q with
  | gen u₂ v₂ w₂ s₂ hn₂ _ hl0₂ hl1₂ hs₂ =>
   have hs2:=qZ hl0₂ hl1₂ hs₂;rcases hn₂ with rfl|⟨rfl,rfl⟩
   · simp[q4,hc,hl0₂,hs2] at h7
   · simp[q4] at h1
  | z7 s₂ _ =>
   have hc1:c=1:=by simpa[q4] using h1.symm
   have hs:s₁=s₂:=by simpa[q4,hc1] using h6
   subst hs;rfl
  | z8 _ _=>simp[q4,hs1] at h6
 | z8 t₁ ht₁ =>
  have ht1:t₁≠0:=fun h=>jZ (by rw[←ht₁,h];norm_num)
  cases q with
  | gen u₂ v₂ w₂ s₂ hn₂ _ hl0₂ hl1₂ hs₂ =>
   have hs2:=qZ hl0₂ hl1₂ hs₂;rcases hn₂ with rfl|⟨rfl,rfl⟩
   · simp[q4,hc,hl0₂,hs2] at h7
   · simp[q4] at h1
  | z7 _ _=>simp[q4,ht1] at D
  | z8 o _ =>
   have hc1:c=1:=by simpa[q4] using h1.symm
   have ht:t₁=o:=by simpa[q4,hc1] using D
   subst ht;rfl
private def xq (k:Fin 4) (Z:Fin 10→ℂ):ℂ:=Z 5-qc k*Z 1
private def jD (k:Fin 4) (Z:Fin 10→ℂ):ℂ:=Z 2-qc k*Z 5
private def jn (Z:Fin 10→ℂ):Prop :=
 (Z 0*Z 1=Z 3^2∧Z 0*Z 2=Z 4^2∧Z 1*Z 2=Z 5^2 ∧Z 0*Z 5=Z 3*Z 4∧Z 1*Z 4=Z 3*Z 5∧Z 2*Z 3=Z 4*Z 5 ∧Z 0^2+Z 1^2+Z 2^2=0) ∧
 (Z 6*xq 0 Z=Z 3*Z 7∧Z 6*jD 0 Z=Z 3*Z 8 ∧Z 7*Z 2=Z 8*Z 5∧Z 7*Z 5=Z 8*Z 1 ∧Z 6*Z 9=Z 3^2∧Z 7*Z 9=Z 3*xq 0 Z∧Z 8*Z 9=Z 3*jD 0 Z) ∧
 (Z 7^4=xq 0 Z^3*xq 1 Z∧Z 8^4=jD 0 Z^3*jD 1 Z ∧Z 6^4+xq 1 Z^2*xq 2 Z*xq 3 Z=0 ∧Z 9^4+xq 0 Z^2*xq 2 Z*xq 3 Z=0)
private lemma ju (p:C1):jn (q4 p):=by
 cases p with
 | gen u v w s _ hf hl0 hl1 hs =>
  have hsne:=qZ hl0 hl1 hs
  have hal:∀ k,xq k (q4 (.gen u v w s ‹_› hf hl0 hl1 hs))=v*qe k v w :=
   fun k=>by simp only[xq,q4,qe,Xf,Xg];ring
  have hbl:∀ k,jD k (q4 (.gen u v w s ‹_› hf hl0 hl1 hs))=w*qe k v w :=
   fun k=>by simp only[jD,q4,qe,Xf,Xg];ring
  have hprod:qe 0 v w*qe 1 v w*qe 2 v w*qe 3 v w=v^4+w^4:=by
   simpa only[Xi,XQ] using zC v w
  have hu4:u^4=-(qe 0 v w*qe 1 v w*qe 2 v w*qe 3 v w):=by
   linear_combination hf+hprod
  have o:s^4*qe 0 v w=qe 1 v w:=(J1 hl0).mp hs
  have D:s⁻¹^4*qe 1 v w=qe 0 v w:=by
   rw[inv_pow,inv_mul_eq_iff_eq_mul₀ (QU 4 hsne)];exact o.symm
  refine⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals try simp only[hal,hbl]
  all_goals dsimp only[q4,Xf,Xg]
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · linear_combination hf
  · ring
  · ring
  · ring
  · ring
  · field_simp[hsne]
  · field_simp[hsne]
  · field_simp[hsne]
  · linear_combination v^4*qe 0 v w^3*o
  · linear_combination w^4*qe 0 v w^3*o
  ·
   apply Zg hl0
   linear_combination v^4*(u^4*o+qe 1 v w*hu4)
  ·
   apply Zg hl1
   linear_combination v^4*(u^4*D+qe 0 v w*hu4)
 | z7 s₀ hs₀ =>
  have hal:∀ k,xq k (q4 (.z7 s₀ hs₀))=qe k 1 (qc 0) :=
   fun k=>by simp[xq,q4,qe]
  have hbl:∀ k,jD k (q4 (.z7 s₀ hs₀))=qc 0*qe k 1 (qc 0) :=
   fun k=>by simp only[jD,q4,qe,Xf,Xg];ring
  have hl0:qe 0 1 (qc 0)=0:=by simp[qe]
  refine⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals try simp only[hal,hbl,hl0]
  all_goals dsimp only[q4,Xf,Xg]
  any_goals (ring;done)
  · linear_combination qA 0
  · rw[hs₀,kN];ring
 | z8 t₁ ht₁ =>
  have hal:∀ k,xq k (q4 (.z8 t₁ ht₁))=qe k 1 (qc 1) :=
   fun k=>by simp[xq,q4,qe]
  have hbl:∀ k,jD k (q4 (.z8 t₁ ht₁))=qc 1*qe k 1 (qc 1) :=
   fun k=>by simp only[jD,q4,qe,Xf,Xg];ring
  have hl1:qe 1 1 (qc 1)=0:=by simp[qe]
  refine⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals try simp only[hal,hbl,hl1]
  all_goals dsimp only[q4,Xf,Xg]
  any_goals (ring;done)
  · linear_combination qA 1
  · rw[ht₁,kx];ring
private lemma jA (Z:Fin 10→ℂ) (hZ:Z≠0) (h:jn Z) :
  ∃(p:C1) (c:ℂ),c≠0∧Z=c•q4 p:=by
 rcases h with⟨⟨e0,e1,e2,_,e4,_,e6⟩,⟨e7,_,_,e10,_,e12,_⟩,⟨e14,e15,e16,e17⟩⟩
 by_cases h1:Z 1≠0
 ·
  set c:=Z 1
  have a1:c^4≠0:=QU 4 h1;set u:=Z 3/c;set w:=Z 5/c;have hz3:Z 3=c*u:=(XA _ h1).symm;have hz5:Z 5=c*w:=(XA _ h1).symm;have hz0:Z 0=c*u^2:=Zg h1 (by rw[e0,hz3];ring);have hz2:Z 2=c*w^2:=Zf h1 (by rw[e2,hz5];ring);have hz4:Z 4=c*(u*w):=Zf h1 (by rw[e4,hz3,hz5];ring);have hal:∀ k,xq k Z=c*qe k 1 w:=fun k=>by simp only[xq,qe,hz5];ring
  have hbl:∀ k,jD k Z=c*(w*qe k 1 w) :=
   fun k=>by simp only[jD,qe,hz2,hz5];ring
  have hf:u^4+1^4+w^4=0:=Zf (QU 2 h1) (by
   have:=e6;rw[hz0,hz2] at this;linear_combination this)
  by_cases hl0:qe 0 1 w=0
  ·
   have hw:w=qc 0:=(xH 0 w).mp hl0
   have hu:u=0:=X1 (n:=4) (by
    rw[hw,qA] at hf;linear_combination hf)
   have o:Z 7=0:=X1 (by rw[e14,hal 0,hl0];ring);have D:Z 8=0:=X1 (by rw[e15,hbl 0,hl0];ring)
   have O:Z 9=0:=X1 (n:=4) (by
    rw[hal 0,hl0] at e17;linear_combination e17)
   set s₀:=Z 6/c;have J:Z 6=c*s₀:=(XA _ h1).symm
   have hs₀:s₀^4=kN:=Zf a1 (by
    rw[J,hal 1,hal 2,hal 3,hw] at e16;simp only[kN];linear_combination e16)
   refine⟨.z7 s₀ hs₀,c,h1,funext fun i=>?_⟩
   fin_cases i<;>simp[q4,c,hz0,hz2,hz3,hz4,hz5,J,o,D,O,hu,hw]
  ·
   by_cases hl1:qe 1 1 w=0
   ·
    have hw:w=qc 1:=(xH 1 w).mp hl1
    have hu:u=0:=X1 (n:=4) (by
     rw[hw,qA] at hf;linear_combination hf)
    have o:Z 7=0:=X1 (by rw[e14,hal 1,hl1];ring);have D:Z 8=0:=X1 (by rw[e15,hbl 1,hl1];ring)
    have J:Z 6=0:=X1 (n:=4) (by
     rw[hal 1,hl1] at e16;linear_combination e16)
    set t₁:=Z 9/c;have O:Z 9=c*t₁:=(XA _ h1).symm
    have ht₁:t₁^4=kx:=Zf a1 (by
     rw[O,hal 0,hal 2,hal 3,hw] at e17;simp only[kx];linear_combination e17)
    refine⟨.z8 t₁ ht₁,c,h1,funext fun i=>?_⟩
    fin_cases i<;>simp[q4,c,hz0,hz2,hz3,hz4,hz5,J,o,D,O,hu,hw]
   ·
    have a0:c*qe 0 1 w≠0:=QV h1 hl0
    set s:=Z 7/(c*qe 0 1 w);have o:Z 7=c*qe 0 1 w*s:=(XA _ a0).symm
    have hs:s^4=qe 1 1 w/qe 0 1 w:=by
     rw[J1 hl0];apply Zf (QV a1 (QU 3 hl0))
     rw[o,hal 0,hal 1] at e14;linear_combination e14
    have hsne:=qZ hl0 hl1 hs
    have D:Z 8=c*(w*qe 0 1 w*s):=Zg h1 (by
     rw[←e10,o,hz5];ring)
    have J:Z 6=c*(u*s):=Zg a0 (by
     calc
      Z 6*(c*qe 0 1 w)=Z 6*xq 0 Z:=by rw[hal 0]
      _=Z 3*Z 7:=e7
      _=c*(u*s)*(c*qe 0 1 w):=by rw[hz3,o];ring)
    have O:Z 9=c*(u*s⁻¹):=Zf (QV a0 hsne) (by
     calc
      c*qe 0 1 w*s*Z 9=Z 7*Z 9:=by rw[o]
      _=Z 3*xq 0 Z:=e12
      _=c*qe 0 1 w*s*(c*(u*s⁻¹)):=by rw[hz3,hal 0];field_simp[hsne])
    refine⟨.gen u 1 w s (ZC rfl) hf hl0 hl1 hs,c,h1,funext fun i=>?_⟩
    fin_cases i<;>simp[q4,c,hz0,hz2,hz3,hz4,hz5,J,o,D,O,XQ]
 ·
  push Not at h1
  have hz3:Z 3=0:=X1 (by rw[←e0,h1,ZO]);have hz5:Z 5=0:=X1 (by rw[←e2,h1,ZP]);have Y:∀ k,xq k Z=0:=fun k=>by simp[xq,h1,hz5]
  have o:Z 7=0:=X1 (by rw[e14,Y 0];ring)
  have J:Z 6=0:=X1 (n:=4) (by
   rw[Y 1] at e16;linear_combination e16)
  have O:Z 9=0:=X1 (n:=4) (by
   rw[Y 0] at e17;linear_combination e17)
  have hz2:Z 2≠0:=fun h2=>hZ (funext fun i=>by
   have hz4:Z 4=0:=X1 (by rw[←e1,h2,ZO])
   have hz0:Z 0=0:=X1 (n:=2) (by
    rw[h1,h2] at e6;linear_combination e6)
   have D:Z 8=0:=X1 (by rw[e15,jD,h2,hz5];ring)
   fin_cases i<;>assumption)
  set c:=Z 2;set u:=Z 4/c;set s:=Z 8/c;have hz4:Z 4=c*u:=(XA _ hz2).symm;have D:Z 8=c*s:=(XA _ hz2).symm;have hz0:Z 0=c*u^2:=Zg hz2 (by rw[e1,hz4];ring)
  have hf:u^4+0^4+1^4=0:=Zf (QU 2 hz2) (by
   rw[h1,hz0] at e6;linear_combination e6)
  have hbl:∀ k,jD k Z=c:=fun k=>by simp[jD,hz5,c]
  have hs:s^4=qe 1 0 1/qe 0 0 1:=by
   simp only[qe,ZO,ZK,J6]
   exact Zf (QU 4 hz2) (by
    rw[D,hbl 0,hbl 1] at e15;linear_combination e15)
  refine⟨.gen u 0 1 s (ZD ⟨rfl,rfl⟩) hf (by simp[qe]) (by simp[qe]) hs,
   c,hz2,funext fun i=>?_⟩
  fin_cases i<;>simp[q4,qe,c,h1,hz0,hz3,hz4,hz5,J,o,D,O]
private lemma kV (c:ℂ) {Z:Fin 10→ℂ}(h:jn Z):jn (c•Z):=by
 rcases h with⟨⟨e0,e1,e2,e3,e4,e5,e6⟩,⟨e7,e8,e9,e10,e11,e12,e13⟩,⟨e14,e15,e16,e17⟩⟩;have hal:∀ k,xq k (c•Z)=c*xq k Z:=fun k=>by simp only[xq,vU,Xc];ring
 have hbl:∀ k,jD k (c•Z)=c*jD k Z:=fun k=>by simp only[jD,vU,Xc];ring
 refine⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
 all_goals simp only[hal,hbl,vU,Xc]
 · linear_combination c^2*e0
 · linear_combination c^2*e1
 · linear_combination c^2*e2
 · linear_combination c^2*e3
 · linear_combination c^2*e4
 · linear_combination c^2*e5
 · linear_combination c^2*e6
 · linear_combination c^2*e7
 · linear_combination c^2*e8
 · linear_combination c^2*e9
 · linear_combination c^2*e10
 · linear_combination c^2*e11
 · linear_combination c^2*e12
 · linear_combination c^2*e13
 · linear_combination c^4*e14
 · linear_combination c^4*e15
 · linear_combination c^4*e16
 · linear_combination c^4*e17
private lemma kv:QM {Z:Fin 10→ℂ|jn Z}:=by
 have hc:∀ i:Fin 10,Qv (fun Z:Fin 10→ℂ=>Z i):=Xv;have ha:∀ k,Qv (xq k):=fun k=>(hc 5).sub (Xu.mul (hc 1));have hb:∀ k,Qv (jD k):=fun k=>(hc 2).sub (Xu.mul (hc 5));have o:∀{f g:(Fin 10→ℂ)→ℂ},Qv f→Qv g →QM {Z|f Z=g Z}:=fun hf hg=>Jb hf hg
 refine((o ((hc 0).mul (hc 1)) ((hc 3).pow 2)).inter <| (o ((hc 0).mul (hc 2)) ((hc 4).pow 2)).inter <| (o ((hc 1).mul (hc 2)) ((hc 5).pow 2)).inter <| (o ((hc 0).mul (hc 5)) ((hc 3).mul (hc 4))).inter <| (o ((hc 1).mul (hc 4)) ((hc 3).mul (hc 5))).inter <| (o ((hc 2).mul (hc 3)) ((hc 4).mul (hc 5))).inter <| o ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)) Xu).inter <| ((o ((hc 6).mul (ha 0)) ((hc 3).mul (hc 7))).inter <| (o ((hc 6).mul (hb 0)) ((hc 3).mul (hc 8))).inter <| (o ((hc 7).mul (hc 2)) ((hc 8).mul (hc 5))).inter <| (o ((hc 7).mul (hc 5)) ((hc 8).mul (hc 1))).inter <| (o ((hc 6).mul (hc 9)) ((hc 3).pow 2)).inter <| (o ((hc 7).mul (hc 9)) ((hc 3).mul (ha 0))).inter <| o ((hc 8).mul (hc 9)) ((hc 3).mul (hb 0))).inter <| (o ((hc 7).pow 4) (((ha 0).pow 3).mul (ha 1))).inter <| (o ((hc 8).pow 4) (((hb 0).pow 3).mul (hb 1))).inter <|
  (o (((hc 6).pow 4).add ((((ha 1).pow 2).mul (ha 2)).mul (ha 3))) Xu).inter <|
  o (((hc 9).pow 4).add ((((ha 0).pow 2).mul (ha 2)).mul (ha 3))) Xu
private def z0 (k:Fin 4):vT (Fin 10) ℂ :=
 vT.X 5-vT.C (qc k)*vT.X 1
private def jc (k:Fin 4):vT (Fin 10) ℂ :=
 vT.X 2-vT.C (qc k)*vT.X 5
private def kR:Fin 18→vT (Fin 10) ℂ :=
 ![vT.X 0*vT.X 1-vT.X 3^2,vT.X 0*vT.X 2-vT.X 4^2,vT.X 1*vT.X 2-vT.X 5^2,vT.X 0*vT.X 5-vT.X 3*vT.X 4,vT.X 1*vT.X 4-vT.X 3*vT.X 5,vT.X 2*vT.X 3-vT.X 4*vT.X 5,vT.X 0^2+vT.X 1^2+vT.X 2^2,vT.X 6*z0 0-vT.X 3*vT.X 7,vT.X 6*jc 0-vT.X 3*vT.X 8,vT.X 7*vT.X 2-vT.X 8*vT.X 5,vT.X 7*vT.X 5-vT.X 8*vT.X 1,vT.X 6*vT.X 9-vT.X 3^2,vT.X 7*vT.X 9-vT.X 3*z0 0,vT.X 8*vT.X 9-vT.X 3*jc 0,vT.X 7^4-z0 0^3*z0 1,vT.X 8^4-jc 0^3*jc 1,vT.X 6^4+z0 1^2*z0 2*z0 3,vT.X 9^4+z0 0^2*z0 2*z0 3]
private lemma kT (Z:Fin 10→ℂ) :
  (∀ k:Fin 18,vT.eval Z (kR k)=0)↔jn Z:=by
 simp only[Fin.forall_fin_succ,IsEmpty.forall_iff,and_true,kR,z0,jc,jn,xq,jD,Xd,Matrix.cons_val_succ,Xg,map_sub,map_add,map_mul,map_pow,vT.eval_X,vT.eval_C,QZ]
 tauto
private lemma vm {n:ℕ}(wt:Fin n→vS 4) (i:Fin n) :(vT.X i:vT (Fin n) ℂ).IsHomogeneous 1 ∧∀ μ∈(vT.X i:vT (Fin n) ℂ).support,
    ∑ j:Fin n,(μ j:vS 4)*wt j=wt i:=by
 refine⟨vT.isHomogeneous_X ℂ i,fun μ hμ=>?_⟩
 have hμeq:μ=Zz i 1:=by
  by_contra hne;rw[vT.mem_support_iff,vT.coeff_X,Za (Ne.symm hne)] at hμ;exact hμ rfl
 subst hμeq
 exact(sum_eq_single i (fun j _ hj=>by simp[hj.symm])
  (fun h=>absurd (Xl i) h)).trans (by simp)
private lemma jo {n d:ℕ}{wt:Fin n→vS 4}{w:vS 4}
  {P Q:vT (Fin n) ℂ}
  (hP:P.IsHomogeneous d∧∀ μ∈P.support,∑ j,(μ j:vS 4)*wt j=w)
  (hQ:Q.IsHomogeneous d∧∀ μ∈Q.support,∑ j,(μ j:vS 4)*wt j=w) :
  (P+Q).IsHomogeneous d∧∀ μ∈(P+Q).support,∑ j,(μ j:vS 4)*wt j=w :=
 ⟨hP.1.add hQ.1,fun μ hμ=>by
  rcases Finset.mem_union.mp (vT.support_add hμ) with h|h
  · exact hP.2 μ h
  · exact hQ.2 μ h⟩
private lemma x5 {n d:ℕ}{wt:Fin n→vS 4}{w:vS 4}
  {P Q:vT (Fin n) ℂ}
  (hP:P.IsHomogeneous d∧∀ μ∈P.support,∑ j,(μ j:vS 4)*wt j=w)
  (hQ:Q.IsHomogeneous d∧∀ μ∈Q.support,∑ j,(μ j:vS 4)*wt j=w) :
  (P-Q).IsHomogeneous d∧∀ μ∈(P-Q).support,∑ j,(μ j:vS 4)*wt j=w :=
 ⟨hP.1.sub hQ.1,fun μ hμ=>by
  rcases Finset.mem_union.mp (vT.support_sub (σ:=Fin n) P Q hμ) with h|h
  · exact hP.2 μ h
  · exact hQ.2 μ h⟩
private lemma k6 {n d:ℕ}{wt:Fin n→vS 4}{w:vS 4}(c:ℂ)
  {P:vT (Fin n) ℂ}
  (hP:P.IsHomogeneous d∧∀ μ∈P.support,∑ j,(μ j:vS 4)*wt j=w) :
  (vT.C c*P).IsHomogeneous d ∧∀ μ∈(vT.C c*P).support,∑ j,(μ j:vS 4)*wt j=w :=
 ⟨by
  simpa using(vT.isHomogeneous_C (Fin n) c).mul hP.1,fun μ hμ=>by
  rw[vT.mem_support_iff,vT.coeff_C_mul] at hμ;exact hP.2 μ (vT.mem_support_iff.mpr (Z7 hμ))⟩
private lemma kC {n d₁ d₂:ℕ}{wt:Fin n→vS 4}{w₁ w₂:vS 4}
  {P Q:vT (Fin n) ℂ}
  (hP:P.IsHomogeneous d₁∧∀ μ∈P.support,∑ j,(μ j:vS 4)*wt j=w₁)
  (hQ:Q.IsHomogeneous d₂∧∀ μ∈Q.support,∑ j,(μ j:vS 4)*wt j=w₂) :
  (P*Q).IsHomogeneous (d₁+d₂) ∧∀ μ∈(P*Q).support,∑ j,(μ j:vS 4)*wt j=w₁+w₂ :=
 ⟨hP.1.mul hQ.1,fun μ hμ=>by
  rw[vT.mem_support_iff,vT.coeff_mul] at hμ;rcases Finset.exists_ne_zero_of_sum_ne_zero hμ with⟨⟨μ₁,μ₂⟩,hmem,hne⟩;rw[←Finset.mem_antidiagonal.mp hmem];simp only[Finsupp.add_apply,Nat.cast_add,add_mul,sum_add_distrib];rw[hP.2 μ₁ (vT.mem_support_iff.mpr (Z8 hne)),hQ.2 μ₂ (vT.mem_support_iff.mpr (Z7 hne))]⟩
private lemma v4 {n d:ℕ}{wt:Fin n→vS 4}{w:vS 4}
  {P:vT (Fin n) ℂ}
  (hP:P.IsHomogeneous d∧∀ μ∈P.support,∑ j,(μ j:vS 4)*wt j=w) (k:ℕ) :
  (P^k).IsHomogeneous (k*d) ∧
   ∀ μ∈(P^k).support,∑ j,(μ j:vS 4)*wt j=(k:vS 4)*w:=by
 induction k with
 | zero =>
  refine⟨by simpa using vT.isHomogeneous_C (Fin n) (1:ℂ),fun μ hμ=>?_⟩
  rw[pow_zero] at hμ
  have h0:μ=0:=by
   by_contra h;rw[vT.mem_support_iff,vT.coeff_one,Za (Ne.symm h)] at hμ;exact hμ rfl
  subst h0;simp
 | succ k ih =>
  have hm:=kC ih hP
  refine⟨by simpa[Z1,Nat.succ_mul] using hm.1,fun μ hμ=>?_⟩
  rw[Z1] at hμ;rw[hm.2 μ hμ,Nat.cast_succ,add_mul,XW]
private lemma ve (k:Fin 18) :∃(deg:ℕ) (w:vS 4),(kR k).IsHomogeneous deg ∧
   ∀ μ∈(kR k).support,∑ i:Fin 10,(μ i:vS 4)*zr i=w:=by
 have hx:=vm zr;have J:∀ i:Fin 10,zr i=0 →(vT.X i:vT (Fin 10) ℂ).IsHomogeneous 1 ∧∀ μ∈(vT.X i:vT (Fin 10) ℂ).support,∑ j:Fin 10,(μ j:vS 4)*zr j=0:=fun i hi=>hi▸hx i
 have hal:∀ j,(z0 j).IsHomogeneous 1 ∧
   ∀ μ∈(z0 j).support,∑ i,(μ i:vS 4)*zr i=0 :=
  fun j=>x5 (J 5 rfl) (k6 _ (J 1 rfl))
 have hbl:∀ j,(jc j).IsHomogeneous 1 ∧
   ∀ μ∈(jc j).support,∑ i,(μ i:vS 4)*zr i=0 :=
  fun j=>x5 (J 2 rfl) (k6 _ (J 5 rfl))
 have o:∀{P Q:vT (Fin 10) ℂ}{d₁ d₂:ℕ}{w₁ w₂ w:vS 4} (h1:P.IsHomogeneous d₁∧∀ μ∈P.support,∑ i,(μ i:vS 4)*zr i=w₁) (h2:Q.IsHomogeneous d₂∧∀ μ∈Q.support,∑ i,(μ i:vS 4)*zr i=w₂) (_:w₁+w₂=w),
   (P*Q).IsHomogeneous (d₁+d₂)∧∀ μ∈(P*Q).support,∑ i,(μ i:vS 4)*zr i=w :=
  fun h1 h2 hw=>hw▸kC h1 h2
 have D:∀{P:vT (Fin 10) ℂ}{d m:ℕ}{w₁ w:vS 4} (h1:P.IsHomogeneous d∧∀ μ∈P.support,∑ i,(μ i:vS 4)*zr i=w₁) (_:(m:vS 4)*w₁=w),
   (P^m).IsHomogeneous (m*d)∧∀ μ∈(P^m).support,∑ i,(μ i:vS 4)*zr i=w :=
  fun h1 hw=>hw▸v4 h1 _
 fin_cases k<;>dsimp only[kR,Xf,Xg]
 · exact⟨2,0,x5 (o (hx 0) (hx 1) rfl) (D (hx 3) rfl)⟩
 · exact⟨2,0,x5 (o (hx 0) (hx 2) rfl) (D (hx 4) rfl)⟩
 · exact⟨2,0,x5 (o (hx 1) (hx 2) rfl) (D (hx 5) rfl)⟩
 · exact⟨2,0,x5 (o (hx 0) (hx 5) rfl) (o (hx 3) (hx 4) rfl)⟩
 · exact⟨2,0,x5 (o (hx 1) (hx 4) rfl) (o (hx 3) (hx 5) rfl)⟩
 · exact⟨2,0,x5 (o (hx 2) (hx 3) rfl) (o (hx 4) (hx 5) rfl)⟩
 · exact⟨2,0,jo (jo (D (hx 0) rfl) (D (hx 1) rfl)) (D (hx 2) rfl)⟩
 · exact⟨2,1,x5 (o (hx 6) (hal 0) rfl) (o (hx 3) (hx 7) rfl)⟩
 · exact⟨2,1,x5 (o (hx 6) (hbl 0) rfl) (o (hx 3) (hx 8) rfl)⟩
 · exact⟨2,1,x5 (o (hx 7) (hx 2) rfl) (o (hx 8) (hx 5) rfl)⟩
 · exact⟨2,1,x5 (o (hx 7) (hx 5) rfl) (o (hx 8) (hx 1) rfl)⟩
 · exact⟨2,0,x5 (o (hx 6) (hx 9) rfl) (D (hx 3) rfl)⟩
 · exact⟨2,0,x5 (o (hx 7) (hx 9) rfl) (o (hx 3) (hal 0) rfl)⟩
 · exact⟨2,0,x5 (o (hx 8) (hx 9) rfl) (o (hx 3) (hbl 0) rfl)⟩
 · exact⟨4,0,x5 (D (hx 7) rfl) (o (D (hal 0) rfl) (hal 1) rfl)⟩
 · exact⟨4,0,x5 (D (hx 8) rfl) (o (D (hbl 0) rfl) (hbl 1) rfl)⟩
 · exact⟨4,0,jo (D (hx 6) rfl) (o (o (D (hal 1) rfl) (hal 2) rfl) (hal 3) rfl)⟩
 · exact⟨4,0,jo (D (hx 9) rfl) (o (o (D (hal 0) rfl) (hal 2) rfl) (hal 3) rfl)⟩
private def xN (p:C1):Fin 10→Fin 10→ℂ:=xj (q4 p)
private lemma v9:QO xN:=fun _ _ h =>kD ((jT (za _) (za _)).mp h)
private instance vD:QD C1 :=
 QD.induced xN inferInstance
private lemma qT:Topology.IsEmbedding xN :=
 {eq_induced:=rfl,injective:=v9}
private instance vF:T2Space C1:=qT.t2Space
private instance vv:CompactSpace C1:=by
 rw[←isCompact_univ_iff,qT.isCompact_iff,Set.image_univ]
 have himg:XK xN=xj '' {Z:Fin 10→ℂ|Z≠0∧jn Z}:=by
  ext M;constructor
  · rintro ⟨p,rfl⟩;exact⟨q4 p,⟨za p,ju p⟩,rfl⟩
  ·
   rintro ⟨Z,⟨hZ,heq⟩,rfl⟩
   rcases jA Z hZ heq with⟨p,c,hc,rfl⟩;exact⟨p,(zk hc (q4 p)).symm⟩
 rw[himg];exact j7 kv fun c _ _ h=>kV c h
private lemma xh {α:Type} [QD α]{s:Set α}
  {f:α→C1}{F:α→Fin 10→ℂ}(hFc:Qt F s)
  (hFne:∀ a∈s,F a≠0)
  (o:∀ a∈s,∃ c:ℂ,c≠0∧q4 (f a)=c•F a) :
  Qt f s:=by
 rw[qT.continuousOn_iff]
 refine(zg.comp hFc hFne).congr fun a ha=>?_
 rcases o a ha with⟨c,hc,hce⟩
 show xj (q4 (f a))=xj (F a);rw[hce,zk hc]
private lemma zz (k:Fin 10):QN {p:C1|q4 p k≠0}:=by
 have heq:{p:C1|q4 p k≠0}={p:C1|xN p k k≠0} :=
  Set.ext fun p=>(xm (za p) k).symm
 rw[heq];exact isOpen_ne.preimage ((Xv k).comp ((Xv k).comp qT.continuous))
private lemma qL (i k:Fin 10) :
  Qt (fun p:C1=>q4 p i/q4 p k) {p:C1|q4 p k≠0}:=by
 have hc:∀ a b:Fin 10,Qv (fun p:C1=>xN p a b):=fun a b =>(Xv b).comp ((Xv a).comp qT.continuous);exact((hc i k).continuousOn.div (hc k k).continuousOn fun p hp =>(xm (za p) k).mpr hp).congr fun p hp =>(zZ (za p) hp i).symm
private def qu:C1→C1
 | .gen u v w s hn hf hl0 hl1 hs =>
  .gen u v w (I*s) hn hf hl0 hl1 (by
   rw[XV,Qn,XW,hs])
 | .z7 s₀ hs₀=>.z7 (I*s₀) (by rw[XV,Qn,XW,hs₀])
 | .z8 t₁ ht₁ =>
   .z8 (-I*t₁) (by
   rw[XV,show(-I)^4=I^4 by ring,Qn,XW,ht₁])
private lemma xl (p:C1) (i:Fin 10) :
  q4 (qu p) i=I^(zr i).val*q4 p i:=by
 have hI3:I^3=-I:=by rw[Z1,I_sq];ring
 have o:I⁻¹=-I:=Complex.inv_I;have h0:(0:vS 4).val=0:=rfl;have h1:(1:vS 4).val=1:=rfl;have h3:(3:vS 4).val=3:=rfl
 cases p<;>(fin_cases i<;>dsimp[qu,q4,zr] <;>(try rw[h0])<;>(try rw[h1])<;>(try rw[h3]) <;>(try rw[mul_inv])<;>(try rw[o])<;>(try rw[hI3])<;>ring)
private lemma jf (p:C1):(qu^[4]) p=p:=by
 have hI4:∀ x:ℂ,I*(I*(I*(I*x)))=x:=fun x=>by
  rw[show I*(I*(I*(I*x)))=I^4*x by
   ring,
   Qn,XW]
 have o:∀ x:ℂ,-I*(-I*(-I*(-I*x)))=x :=
  fun x=>by
   rw[show -I*(-I*(-I*(-I*x))) =
     I^4*x by ring,Qn,XW]
 cases p<;>simp only[QS,iterate_zero_apply,qu]
 · simp only[hI4]
 · simp only[hI4]
 · simp only[o]
private lemma jL:Qv qu:=by
 rw[qT.continuous_iff];have hc:∀ i j:Fin 10,Qv (fun p:C1=>xN p i j):=fun i j =>(Xv j).comp ((Xv i).comp qT.continuous)
 refine continuous_pi fun i=>continuous_pi fun j=>?_
 let c:ℂ:=I^(zr i).val*starRingEnd ℂ (I^(zr j).val)
 refine((Xu:Qv fun _:C1=>c).mul (hc i j)).congr fun p=>?_
 have hns:qz (q4 (qu p))=qz (q4 p):=by
  simp[qz,xl]
 change c*xN p i j=xN (qu p) i j;simp only[xN,xj,xl,hns,map_mul,c];ring
private lemma ky (k:ℕ) (p:C1) (i:Fin 10) :
  q4 ((qu^[k]) p) i=(I^(zr i).val)^k*q4 p i:=by
 induction k with
 | zero=>simp
 | succ k ih=>rw[QS,xl,ih,pow_succ'];ring
private lemma v8 (k:Fin 4) (hk:k≠0) (p:C1):(qu^[k.val]) p≠p:=by
 intro heq;rcases kK p with⟨i₁,Y,O⟩;have h1:=Xa (fun q=>q4 q i₁) heq;rw[ky] at h1
 have hpow:(I^(zr i₁).val)^k.val=1 :=
  Zg O (h1.trans (XW _).symm)
 have hI3:I^3=-I:=by rw[Z1,I_sq];ring
 have J:I≠1:=fun h=>by have:=Xa Complex.im h;simp at this
 have D:-I≠1:=fun h=>by have:=Xa Complex.im h;simp at this
 have o:(-1:ℂ)≠1:=by norm_num
 rcases Y with hw1|hw3
 ·
  rw[hw1,show(1:vS 4).val=1 from rfl,Z0] at hpow
  fin_cases k
  · exact hk rfl
  · exact J (by simpa using hpow)
  · exact o (by simpa[I_sq] using hpow)
  · exact D (by simpa[hI3] using hpow)
 ·
  rw[hw3,show(3:vS 4).val=3 from rfl,hI3] at hpow
  fin_cases k
  · exact hk rfl
  · exact D (by simpa using hpow)
  · exact o (by simpa[I_sq] using hpow)
  ·
   have:(-I)^3=I:=by
    rw[show(-I)^3=-(I^3) by ring,hI3,neg_neg]
   exact J (by simpa[this] using hpow)
private def xb {w₀:ℂ}(hw₀:w₀≠0) {g:ℂ→ℂ} (hgc:Qw ℂ ∞ g (vM 0 1)) (hg0:g 0=w₀^4) :Σ' r:ℝ,0<r∧r≤1/2 ∧Qw ℂ ∞ (fun z=>qB 4 w₀ (g z)) (vM 0 r) ∧(∀ z∈vM 0 r,(qB 4 w₀ (g z))^4=g z ∧qB 4 w₀ (g z)∈vM w₀ (‖w₀‖/6) ∧
    qB 4 w₀ (g z)≠0) ∧
   qB 4 w₀ (g 0)=w₀ ∧
   (∀ z∈vM 0 r,∀ w∈vM w₀ (‖w₀‖/6),w^4=g z→w=qB 4 w₀ (g z)) :=
 let h:∃ r:ℝ,0<r∧r≤1/2 ∧Qw ℂ ∞ (fun z=>qB 4 w₀ (g z)) (vM 0 r) ∧(∀ z∈vM 0 r,(qB 4 w₀ (g z))^4=g z ∧qB 4 w₀ (g z)∈vM w₀ (‖w₀‖/6) ∧
    qB 4 w₀ (g z)≠0) ∧
   qB 4 w₀ (g 0)=w₀ ∧
   (∀ z∈vM 0 r,∀ w∈vM w₀ (‖w₀‖/6),
    w^4=g z→w=qB 4 w₀ (g z)):=by
  rcases kd (by norm_num:4≠0) (by norm_num:4 ∣ 8) hw₀ with
   ⟨δ,hδp,hδle,hδeq⟩
  have hga:Qu g 0 :=
   hgc.continuousOn.continuousAt (vL (Qe ZX))
  rcases(@continuousAt_iff ℂ ℂ _ _ g 0).mp hga δ hδp with⟨r₁,hr₁p,hr₁⟩;set r₂:ℝ:=min r₁ (1/2);have hr₂p:0<r₂:=ZS hr₁p (by norm_num)
  have D:∀ z∈vM (0:ℂ) r₂,g z∈vM (w₀^4) δ:=fun z hz=>by
   have:dist z 0<r₁:=Z2 (Qh.mp hz) (XE _ _)
   simpa only[Qh,hg0] using hr₁ this
  have hcd:Qw ℂ ∞ (fun z=>qB 4 w₀ (g z)) (vM 0 r₂) :=
   (xf (n:=4) hw₀).comp
    (hgc.mono (Qd ((XF _ _).trans (by norm_num))))
    (fun z hz=>Qd hδle (D z hz))
  have h0:qB 4 w₀ (g 0)=w₀:=by rw[hg0,xT hw₀]
  have hca:Qu (fun z=>qB 4 w₀ (g z)) 0 :=
   hcd.continuousOn.continuousAt (vL (Qe hr₂p))
  rcases(@continuousAt_iff ℂ ℂ _ _ (fun z=>qB 4 w₀ (g z)) 0).mp hca
   (‖w₀‖/6) (ZQ (X2.mpr hw₀) (by norm_num)) with⟨r₃,hr₃p,hr₃⟩
  set r:ℝ:=min r₂ r₃;have hrp:0<r:=ZS hr₂p hr₃p
  refine⟨r,hrp,(XE _ _).trans (XF _ _),hcd.mono (Qd (XE _ _)),fun z hz=>?_,h0,fun z hz w hw J=>hδeq (D z (Qd (XE _ _) hz)) hw J⟩
  have hz2:=Qd (XE _ _) hz
  have o:qB 4 w₀ (g z)∈vM w₀ (‖w₀‖/6):=by
   have:dist z 0<r₃:=Z2 (Qh.mp hz) (XF _ _)
   simpa only[Qh,h0] using hr₃ this
  refine⟨z4 (by norm_num) hw₀ (Qd hδle (D z hz2)),o,
   fun h0'=>?_⟩
  rw[h0',Qh,dist_zero_left] at o;linarith[X2.mpr hw₀]
 ⟨h.choose,h.choose_spec⟩
private lemma qI (i k:Fin 10) (c:ℂ) (r:ℝ) :
  QN {q:C1|q4 q k≠0∧q4 q i/q4 q k∈vM c r} :=
 (qL i k).isOpen_inter_preimage (zz k) Qg
private lemma j6 (c:ℂ) (r:ℝ) :QN {q:C1|xq 0 (q4 q)≠0 ∧
   q4 q 7/xq 0 (q4 q)∈vM c r}:=by
 have hc:∀ i:Fin 10,Qv (fun q:C1=>q4 q i/q4 q 1)→True :=
  fun _ _=>trivial
 clear hc
 have h1:∀ q:C1,xq 0 (q4 q)≠0→q4 q 1≠0:=by
  intro q hal h10;have he2:=(ju q).1.2.2.1;have o:q4 q 5=0:=X1 (by rw[←he2,h10,ZP]);exact hal (by simp[xq,h10,o])
 let S:Set C1:={q|q4 q 1≠0 ∧q4 q 5/q4 q 1-qc 0≠0}
 have hSo:QN S :=
  ((qL 5 1).sub Z5 :Qt (fun q=>q4 q 5/q4 q 1-qc 0) _).isOpen_inter_preimage (zz 1) isOpen_ne
 have hrc:Qt (fun q:C1 =>
   (q4 q 7/q4 q 1)/(q4 q 5/q4 q 1-qc 0)) S :=
  ((qL 7 1).mono fun _ hq=>hq.1).div (((qL 5 1).sub Z5 :
    Qt (fun q=>q4 q 5/q4 q 1-qc 0) _).mono fun _ hq=>hq.1)
   (fun _ hq=>hq.2)
 convert hrc.isOpen_inter_preimage hSo (Qg (x:=c) (ε:=r)) using 1
 ext q;constructor
 ·
  rintro ⟨hal,hb⟩
  have hq1:=h1 q hal
  have hne:q4 q 5/q4 q 1-qc 0≠0:=by
   intro h0;apply hal;simp only[xq];field_simp[hq1] at h0;linear_combination h0
  refine⟨⟨hq1,hne⟩,?_⟩
  have heq:(q4 q 7/q4 q 1)/(q4 q 5/q4 q 1-qc 0) =
    q4 q 7/xq 0 (q4 q):=by
   simp only[xq];field_simp[hq1,hal]
  show(q4 q 7/q4 q 1)/(q4 q 5/q4 q 1-qc 0)∈vM c r
  rwa[heq]
 ·
  rintro ⟨⟨hq1,hne⟩,hb⟩
  have hal:xq 0 (q4 q)≠0:=fun h0=>hne (by
   simp only[xq] at h0;rw[QZ.mp h0,XC _ hq1,XR])
  have heq:(q4 q 7/q4 q 1)/(q4 q 5/q4 q 1-qc 0) =
    q4 q 7/xq 0 (q4 q):=by
   simp only[xq];field_simp[hq1,hal]
  have hb':(q4 q 7/q4 q 1)/(q4 q 5/q4 q 1-qc 0) ∈vM c r:=hb;exact⟨hal,heq▸hb'⟩
private structure zD (p:C1) where
 qQ:ℝ
 qn:0<qQ
 e:QE C1 ℂ
 target:e.target=vM 0 qQ
 xP:p∈e.source
 xR:e p=0
 F:ℂ→Fin 10→ℂ
 kF:∀ i,Qw ℂ ∞ (fun z=>F z i) (vM 0 qQ)
 F1:∀ z∈vM 0 qQ,q4 p 1=1→F z 1=1
 xz:∀ z∈vM 0 qQ,∃ c:ℂ,c≠0∧q4 (e.symm z)=c•F z
 kQ:∃ i₀ i₁:Fin 10,(∀ z∈vM 0 qQ,F z i₀=1) ∧vN (fun z=>F z i₁) 0≠0
 zV:∃(a b:Fin 10→ℂ) (c₀:ℂ),∀ q∈e.source,(∑ i,b i*q4 q i)≠0 ∧e q=(∑ i,a i*q4 q i)/(∑ i,b i*q4 q i)-c₀
 f1:ℂ→ℂ
 f2:ℂ→ℂ
 zb:Qw ℂ ∞ f1 (vM 0 qQ)
 jM:Qw ℂ ∞ f2 (vM 0 qQ)
 xD:∀ z∈vM 0 qQ,f1 z≠0
 jC:∀ z∈vM 0 qQ,f2 z≠0
 xI:match p with
  | .gen u₀ v₀ w₀ s₀ _ _ _ _ _ =>
   if v₀=1 then
    if w₀≠0 then
     f1 0=w₀∧f2 0=s₀ ∧
     ∀ z∈vM 0 qQ,∃ hf hl0 hl1 hs,e.symm z=C1.gen (u₀+z) 1 (f1 z) (f2 z) (ZC rfl) hf hl0 hl1 hs
    else
     f1 0=u₀∧f2 0=s₀ ∧
     (∀ z∈vM 0 qQ,∃ hf hl0 hl1 hs,e.symm z=C1.gen (f1 z) 1 z (f2 z) (ZC rfl) hf hl0 hl1 hs) ∧
     (∀(u w s:ℂ) hf hl0 hl1 hs,w∈vM 0 qQ →u∈vM u₀ (‖u₀‖/6)→s∈vM s₀ (‖s₀‖/6) →e.symm w=C1.gen u 1 w s (ZC rfl) hf hl0 hl1 hs)
   else
    f1 0=u₀∧f2 0=s₀ ∧
    (∀ z∈vM 0 qQ,qe 0 z 1≠0∧qe 1 z 1≠0 ∧f1 z^4+z^4+1=0∧f2 z^4=qe 1 z 1/qe 0 z 1 ∧(z≠0→∃ hf hl0 hl1 hs,e.symm z=C1.gen (f1 z/z) 1 z⁻¹ (f2 z) (ZC rfl) hf hl0 hl1 hs)) ∧
    (∀(u w s:ℂ) hf hl0 hl1 hs,w≠0→w⁻¹∈vM 0 qQ →u/w∈vM u₀ (‖u₀‖/6)→s∈vM s₀ (‖s₀‖/6) →e.symm w⁻¹=C1.gen u 1 w s (ZC rfl) hf hl0 hl1 hs)
  | .z7 s₀ _ =>
   f1 0=qc 0∧f2 0=s₀ ∧
   (∀ z∈vM 0 qQ,qe 1 1 (f1 z)≠0∧f1 z^4+z^4+1=0 ∧(z≠0→∃ hf hl0 hl1 hs,e.symm z=C1.gen z 1 (f1 z) (f2 z/z) (ZC rfl) hf hl0 hl1 hs)) ∧
   (∀(u w s:ℂ) hf hl0 hl1 hs,u≠0→u∈vM 0 qQ →w∈vM (qc 0) (1/6)→u*s∈vM s₀ (‖s₀‖/6) →e.symm u=C1.gen u 1 w s (ZC rfl) hf hl0 hl1 hs)
  | .z8 t₁ _ =>
   f1 0=qc 1∧f2 0=t₁ ∧
   (∀ z∈vM 0 qQ,qe 0 1 (f1 z)≠0∧f1 z^4+z^4+1=0 ∧(z≠0→∃ hf hl0 hl1 hs,e.symm z=C1.gen z 1 (f1 z) (z/f2 z) (ZC rfl) hf hl0 hl1 hs)) ∧
   (∀(u w s:ℂ) hf hl0 hl1 hs,u≠0→u∈vM 0 qQ →w∈vM (qc 1) (1/6)→u*s⁻¹∈vM t₁ (‖t₁‖/6) →e.symm u=C1.gen u 1 w s (ZC rfl) hf hl0 hl1 hs)
private lemma z1 (k:Fin 10) (Z:Fin 10→ℂ) :
  (∑ i:Fin 10,(if i=k then (1:ℂ) else 0)*Z i)=Z k:=by simp
private lemma xJ {u₁ v₁ w₁ s₁ u₂ v₂ w₂ s₂:ℂ}{hn₁ hf₁ hl0₁ hl1₁ hs₁ hn₂ hf₂ hl0₂ hl1₂ hs₂} (hu:u₁=u₂) (hv:v₁=v₂) (hw:w₁=w₂) (hs:s₁=s₂) :
  C1.gen u₁ v₁ w₁ s₁ hn₁ hf₁ hl0₁ hl1₁ hs₁=C1.gen u₂ v₂ w₂ s₂ hn₂ hf₂ hl0₂ hl1₂ hs₂:=by
 subst hu;subst hv;subst hw;subst hs;rfl
private def vg (u₀ w₀ s₀:ℂ) (hnorm:(1:ℂ)=1∨(1:ℂ)=0∧w₀=1) (hf₀:u₀^4+(1:ℂ)^4+w₀^4=0) (hl0₀:qe 0 1 w₀≠0) (hl1₀:qe 1 1 w₀≠0) (hs₀:s₀^4=qe 1 1 w₀/qe 0 1 w₀) (hw₀:w₀≠0) :
  zD (C1.gen u₀ 1 w₀ s₀ hnorm hf₀ hl0₀ hl1₀ hs₀):=by
 classical
 have hdid:vN (fun z:ℂ=>z) 0≠0:=(deriv_id (0:ℂ)).symm▸QX;have hs₀_ne:=qZ hl0₀ hl1₀ hs₀
 rcases xb (g:=fun z:ℂ=>-(1+(u₀+z)^4)) hw₀
  (((Xq (c:=(1:ℂ))).add (((Xq (c:=u₀)).add Xp).pow 4)).neg)
  (by linear_combination -hf₀) with
  ⟨r₁,hr₁p,hr₁h,hwcd,hwsp,hw0,hwuniq⟩
 set wz:ℂ→ℂ:=fun z=>qB 4 w₀ (-(1+(u₀+z)^4));change wz 0=w₀ at hw0
 have Y:∃ r₂:ℝ,0<r₂∧r₂≤r₁∧∀ z∈vM (0:ℂ) r₂,
   qe 0 1 (wz z)≠0∧qe 1 1 (wz z)≠0:=by
  have hwc:Qu wz 0 :=
   hwcd.continuousOn.continuousAt (vL (Qe hr₁p))
  have h0:∀ᶠ z in vP (0:ℂ),qe 0 1 (wz z)≠0 :=
   (hwc.sub Xt).eventually_ne (by simpa[qe,hw0] using hl0₀)
  have h1:∀ᶠ z in vP (0:ℂ),qe 1 1 (wz z)≠0 :=
   (hwc.sub Xt).eventually_ne (by simpa[qe,hw0] using hl1₀)
  rcases Ql.mp (X9 h0 h1) with⟨δ,hδp,hδ⟩;exact⟨min r₁ δ,ZS hr₁p hδp,XE _ _,fun z hz =>hδ (Qd (XF _ _) hz)⟩
 set r₂:ℝ:=Y.choose;rcases Y.choose_spec with⟨hr₂p,hr₂le,O⟩;let rat (z:ℂ):ℂ:=qe 1 1 (wz z)/qe 0 1 (wz z)
 have hrat_cd:Qw ℂ ∞ rat (vM 0 r₂) :=
  ((hwcd.mono (Qd hr₂le)).sub Xq).div ((hwcd.mono (Qd hr₂le)).sub Xq) (fun z hz=>(O z hz).1)
 rcases xb (g:=fun z=>rat (r₂*z)) hs₀_ne
  (hrat_cd.comp (Xq.mul Xp) fun z hz=>by
   rw[Qh,Z6,Zl,norm_real,ZE hr₂p.le];have hzn:‖z‖<1:=by simpa using hz
   nlinarith)
  (by simp[rat,hw0,hs₀]) with⟨ρ,hρp,hρh,hscd0,hssp0,hs00,hsuniq0⟩
 set r:ℝ:=r₂*ρ;have hrp:0<r:=ZR hr₂p hρp;have o:r≤r₂:=mul_le_of_le_one_right hr₂p.le (hρh.trans (by norm_num));have hr_r₁:r≤r₁:=o.trans hr₂le
 have J:∀ z∈vM (0:ℂ) r,z/(r₂:ℂ)∈vM (0:ℂ) ρ:=by
  intro z hz;rw[Qh,Z6,Zm,norm_real,ZE hr₂p.le,Q7 hr₂p]
  have:‖z‖<r₂*ρ:=by simpa[r] using hz
  linarith
 have D:∀ z:ℂ,(r₂:ℂ)*(z/(r₂:ℂ))=z :=
  fun z=>XA z (ZG.mpr (ZW hr₂p))
 let sz (z:ℂ):ℂ:=qB 4 s₀ (rat z)
 have hscd:Qw ℂ ∞ sz (vM 0 r) :=
  (hscd0.comp (Xp.div_const (r₂:ℂ)) J).congr
   fun z _=>by dsimp[sz];rw[D]
 have hssp:∀ z∈vM (0:ℂ) r,sz z^4=rat z ∧
   sz z∈vM s₀ (‖s₀‖/6)∧sz z≠0:=fun z hz=>by
  simpa only[sz,D] using hssp0 (z/r₂) (J z hz)
 have hsuniq:∀ z∈vM (0:ℂ) r,∀ s∈vM s₀ (‖s₀‖/6),
   s^4=rat z→s=sz z:=fun z hz s hs h4=>by
  simpa only[sz,D] using hsuniq0 (z/r₂) (J z hz) s hs (by rwa[D])
 have hhf:∀ z∈vM (0:ℂ) r,(u₀+z)^4+1^4+wz z^4=0 :=
  fun z hz=>by rw[(hwsp z (Qd hr_r₁ hz)).1];ring
 let U:Set C1 :=
  {q|q4 q 1≠0∧q4 q 3/q4 q 1∈vM u₀ r} ∩
  {q|q4 q 1≠0∧q4 q 5/q4 q 1∈vM w₀ (‖w₀‖/6)} ∩
  {q|xq 0 (q4 q)≠0∧q4 q 7/xq 0 (q4 q)∈vM s₀ (‖s₀‖/6)}
 have hUo:QN U :=
  ((qI 3 1 u₀ r).inter (qI 5 1 w₀ _)).inter (j6 s₀ _)
 let toF (q:C1):ℂ:=q4 q 3/q4 q 1-u₀
 let invF (z:ℂ):C1 :=
  if hz:z∈vM (0:ℂ) r then
   .gen (u₀+z) 1 (wz z) (sz z) (ZC rfl) (hhf z hz) (O z (Qd o hz)).1 (O z (Qd o hz)).2 (hssp z hz).1
  else jE
 let F (z:ℂ):Fin 10→ℂ :=
  ![(u₀+z)^2,1,wz z^2,u₀+z,(u₀+z)*wz z,wz z,(u₀+z)*sz z,qe 0 1 (wz z)*sz z,wz z*qe 0 1 (wz z)*sz z,(u₀+z)*(sz z)⁻¹]
 have hFcd:∀ i,Qw ℂ ∞ (fun z=>F z i) (vM 0 r):=fun i=>by
  have hu:Qw ℂ ∞ (fun z=>u₀+z) (vM 0 r) :=
   Xq.add Xp
  have hw:=hwcd.mono (Qd hr_r₁)
  have hl:Qw ℂ ∞ (fun z=>qe 0 1 (wz z)) (vM 0 r) :=
   hw.sub Xq
  have hsi:Qw ℂ ∞ (fun z=>(sz z)⁻¹) (vM 0 r) :=
   hscd.inv fun z hz=>(hssp z hz).2.2
  fin_cases i<;>dsimp[F]
  · exact hu.pow 2
  · exact Xq (c:=(1:ℂ))
  · exact hw.pow 2
  · exact hu
  · exact hu.mul hw
  · exact hw
  · exact hu.mul hscd
  · exact hl.mul hscd
  · exact(hw.mul hl).mul hscd
  · exact hu.mul hsi
 have hFeq:∀ z∈vM (0:ℂ) r,q4 (invF z)=F z:=fun z hz=>by
  ext i;simp only[invF,Zb hz,q4,F]
  fin_cases i<;>dsimp[F]<;>first|rfl|ring
 let e:QE C1 ℂ :=
  {
   toFun:=toF,invFun:=invF,source:=U,target:=vM 0 r
   map_source':=fun q hq=>by
    have hb:=hq.1.1.2;rw[Qh,X6] at hb ⊢;simpa[toF] using hb
   map_target':=fun z hz=>by
    have hl0z:=(O z (Qd o hz)).1
    have hal:xq 0 (q4 (invF z))=qe 0 1 (wz z):=by
     rw[hFeq z hz];simp[xq,F,qe]
    refine⟨⟨⟨by rw[hFeq z hz];simp[F],?_⟩,
     ⟨by rw[hFeq z hz];simp[F],?_⟩⟩,
     ⟨hal.symm▸hl0z,?_⟩⟩
    · rw[hFeq z hz];simpa[F,Qh,X6] using hz
    · rw[hFeq z hz];dsimp only[F,Xf,Xg];rw[J6];exact(hwsp z (Qd hr_r₁ hz)).2.1
    ·
     rw[hal,hFeq z hz]
     change qe 0 1 (wz z)*sz z/qe 0 1 (wz z)∈_;rw[XB _ hl0z];exact(hssp z hz).2.1
   left_inv':=fun q hq=>by
    cases q with
    | z7 _ _=>exfalso;exact hq.2.1 (by simp[xq,q4])
    | z8 _ _ =>
     exfalso
     have:(0:ℂ)∈vM s₀ (‖s₀‖/6):=by simpa[q4,xq] using hq.2.2
     rw[Qh,dist_zero_left] at this;linarith[X2.mpr hs₀_ne]
    | gen u v w s hn hf hl0 hl1 hs =>
     rcases hn with rfl|⟨rfl,rfl⟩
     ·
      have hz:u-u₀∈vM (0:ℂ) r:=by
       simpa[q4,Qh,X6] using hq.1.1.2
      have hwb:w∈vM w₀ (‖w₀‖/6):=by simpa[q4] using hq.1.2.2
      have hal:xq 0 (q4 (.gen u 1 w s (ZC rfl) hf hl0 hl1 hs)) =
        qe 0 1 w:=by simp[xq,q4,qe]
      have hsb:s∈vM s₀ (‖s₀‖/6):=by
       have:=hq.2.2;rw[hal] at this;simpa[q4,XB _ hl0] using this
      have hweq:w=wz (u-u₀):=hwuniq (u-u₀) (Qd hr_r₁ hz) w hwb
       (by rw[Q3];linear_combination hf)
      have hseq:s=sz (u-u₀):=hsuniq (u-u₀) hz s hsb
       (by simp only[rat,←hweq,hs])
      have htf:toF (.gen u 1 w s (ZC rfl) hf hl0 hl1 hs)=u-u₀:=by
       simp[toF,q4]
      change invF (toF _)=_;rw[htf];simp only[invF,Zb hz];exact xJ (Q3 u₀ u) rfl hweq.symm hseq.symm
     · exfalso;exact hq.1.1.1 (by simp[q4])
   right_inv':=fun z hz=>by simp[toF,hFeq z hz,F]
   open_source:=hUo,open_target:=Qg
   continuousOn_toFun:=((qL 3 1).sub Z5).mono
    fun _ hq=>hq.1.1.1
   continuousOn_invFun:=xh (F:=F)
    (Xw.mpr fun i=>(hFcd i).continuousOn)
    (fun z _ h=>(QX:(1:ℂ)≠0) (by simpa[F] using(Xb h 1).symm))
    (fun z hz=>⟨1,QX,by rw[one_smul];exact hFeq z hz⟩)}
 exact
  {
   qQ:=r,qn:=hrp,e:=e,target:=rfl
   xP:=by
    have hal:xq 0 (q4 (.gen u₀ 1 w₀ s₀ (ZC rfl) hf₀ hl0₀ hl1₀ hs₀)) =
      qe 0 1 w₀:=by simp[xq,q4,qe]
    have a0:w₀∈vM w₀ (‖w₀‖/6) :=
     Qe (ZQ (X2.mpr hw₀) (by norm_num))
    refine⟨⟨⟨by simp[q4],by simpa[q4] using(Qe (x:=u₀) hrp)⟩,
     ⟨by simp[q4],by simpa[q4] using a0⟩⟩,
     ⟨hal.symm▸hl0₀,?_⟩⟩
    rw[hal];change 1*qe 0 1 w₀*s₀/qe 0 1 w₀∈_;rw[XW,XB _ hl0₀];exact Qe (ZQ (X2.mpr hs₀_ne) (by norm_num:(0:ℝ)<6))
   xR:=by simp[e,toF,q4]
   F:=F,kF:=hFcd,F1:=fun _ _ _=>rfl
   xz:=fun z hz=>⟨1,QX,by rw[one_smul];exact hFeq z hz⟩
   kQ:=⟨1,3,fun _ _=>rfl,by
    have hd:Qz (fun z:ℂ=>u₀+z) 1 0:=by
     simpa using(Xo (0:ℂ)).const_add u₀
    change vN (fun z:ℂ=>u₀+z) 0≠0;rw[hd.deriv];exact QX⟩
   zV:=⟨fun i=>if i=3 then 1 else 0,fun i=>if i=1 then 1 else 0,u₀,
    fun q hq=>by simp only[z1];exact⟨hq.1.1.1,rfl⟩⟩
   f1:=wz,f2:=sz
   zb:=hwcd.mono (Qd hr_r₁),jM:=hscd
   xD:=fun z hz=>(hwsp z (Qd hr_r₁ hz)).2.2
   jC:=fun z hz=>(hssp z hz).2.2
   xI:=by
    dsimp only;rw[Z9 rfl,Z9 hw₀]
    exact⟨hw0,by
     simpa[sz,rat,hw0] using hs00,fun z hz =>
     ⟨hhf z hz,(O z (Qd o hz)).1,(O z (Qd o hz)).2,(hssp z hz).1,
      by change invF z=_;dsimp only[invF];rw[Zb hz]⟩⟩}
private def vj (u₀ s₀:ℂ) (hnorm:(1:ℂ)=1∨(1:ℂ)=0∧(0:ℂ)=1) (hf₀:u₀^4+(1:ℂ)^4+(0:ℂ)^4=0) (hl0₀:qe 0 1 0≠0) (hl1₀:qe 1 1 0≠0) (hs₀:s₀^4=qe 1 1 0/qe 0 1 0) :
  zD (C1.gen u₀ 1 0 s₀ hnorm hf₀ hl0₀ hl1₀ hs₀):=by
 classical
 have hdid:vN (fun z:ℂ=>z) 0≠0:=(deriv_id (0:ℂ)).symm▸QX;have hs₀_ne:=qZ hl0₀ hl1₀ hs₀;have hu₀:u₀≠0:=fun h=>by simp[h] at hf₀
 rcases xb (g:=fun z:ℂ=>-(1+z^4)) hu₀
  (((Xq (c:=(1:ℂ))).add (Xp.pow 4)).neg)
  (by linear_combination -hf₀) with
  ⟨r₁,hr₁p,_,hucd,husp,hu0,huuniq⟩
 set uz:ℂ→ℂ:=fun z=>qB 4 u₀ (-(1+z^4));change uz 0=u₀ at hu0
 have o:∀ z∈vM (0:ℂ) (1/2),
   qe 0 1 z≠0∧qe 1 1 z≠0:=fun z hz=>by
  have hzn:‖z‖<1/2:=by simpa using hz
  refine⟨fun h=>?_,fun h=>?_⟩
  · have:=x4 0;rw[←(xH 0 z).mp h] at this;linarith
  · have:=x4 1;rw[←(xH 1 z).mp h] at this;linarith
 let rat (z:ℂ):ℂ:=qe 1 1 z/qe 0 1 z
 have hrat_cd:Qw ℂ ∞ (fun z=>rat ((1/2:ℂ)*z)) (vM 0 1) :=
  ((Xq.mul Xp).sub Xq).div ((Xq.mul Xp).sub Xq) fun z hz =>
   (o _ (by
    rw[Qh,Z6,Zl];norm_num;have hzl:‖z‖<1:=by simpa using hz
    linarith)).1
 rcases xb hs₀_ne hrat_cd (by simp[rat,hs₀]) with
  ⟨ρ,hρp,hρh,hscd0,hssp0,hs00,hsuniq0⟩
 set r:ℝ:=min r₁ (ρ/2);have hrp:0<r:=ZS hr₁p (XS hρp);have hr_half:r≤1/2:=(XF _ _).trans (by linarith)
 have h2z:∀ z∈vM (0:ℂ) r,(2:ℂ)*z∈vM (0:ℂ) ρ:=by
  intro z hz;have hzr:‖z‖<r:=by simpa[Qh] using hz
  have:‖z‖<ρ/2:=Z2 hzr (XF _ _)
  rw[Qh,Z6,Zl,Complex.norm_ofNat];linarith
 let sz (z:ℂ):ℂ:=qB 4 s₀ (rat z);have hhalf2:∀ z:ℂ,(1/2:ℂ)*((2:ℂ)*z)=z:=fun z=>by ring
 have hscd:Qw ℂ ∞ sz (vM 0 r) :=
  (hscd0.comp (Xq.mul Xp) h2z).congr
   fun z _=>by dsimp[sz];rw[hhalf2]
 have hssp:∀ z∈vM (0:ℂ) r,sz z^4=rat z ∧
   sz z∈vM s₀ (‖s₀‖/6)∧sz z≠0:=fun z hz=>by
  simpa only[sz,hhalf2] using hssp0 ((2:ℂ)*z) (h2z z hz)
 have hsuniq:∀ z∈vM (0:ℂ) r,∀ s∈vM s₀ (‖s₀‖/6),
   s^4=rat z→s=sz z:=fun z hz s hs h4=>by
  simpa only[sz,hhalf2] using hsuniq0 ((2:ℂ)*z) (h2z z hz) s hs (by rwa[hhalf2])
 have hhf:∀ z∈vM (0:ℂ) r,uz z^4+1^4+z^4=0:=fun z hz=>by
  rw[(husp z (Qd (XE _ _) hz)).1];ring
 let U:Set C1 :=
  {q|q4 q 1≠0∧q4 q 5/q4 q 1∈vM 0 r} ∩
  {q|q4 q 1≠0∧q4 q 3/q4 q 1∈vM u₀ (‖u₀‖/6)} ∩
  {q|xq 0 (q4 q)≠0∧q4 q 7/xq 0 (q4 q)∈vM s₀ (‖s₀‖/6)}
 let toF (q:C1):ℂ:=q4 q 5/q4 q 1
 let invF (z:ℂ):C1 :=
  if hz:z∈vM (0:ℂ) r then
   .gen (uz z) 1 z (sz z) (ZC rfl) (hhf z hz) (o z (Qd hr_half hz)).1 (o z (Qd hr_half hz)).2 (hssp z hz).1
  else jE
 let F (z:ℂ):Fin 10→ℂ :=
  ![uz z^2,1,z^2,uz z,uz z*z,z,uz z*sz z,qe 0 1 z*sz z,z*qe 0 1 z*sz z,uz z*(sz z)⁻¹]
 have hFcd:∀ i,Qw ℂ ∞ (fun z=>F z i) (vM 0 r):=fun i=>by
  have hu:Qw ℂ ∞ uz (vM 0 r):=hucd.mono (Qd (XE _ _))
  have hl:Qw ℂ ∞ (fun z=>qe 0 1 z) (vM 0 r) :=
   Xp.sub Xq
  have hsi:=hscd.inv fun z hz=>(hssp z hz).2.2
  fin_cases i<;>dsimp[F]
  · exact hu.pow 2
  · exact Xq (c:=(1:ℂ))
  · exact Xr.pow 2
  · exact hu
  · exact hu.mul Xr
  · exact Xr
  · exact hu.mul hscd
  · exact hl.mul hscd
  · exact(Xp.mul hl).mul hscd
  · exact hu.mul hsi
 have hFeq:∀ z∈vM (0:ℂ) r,q4 (invF z)=F z:=fun z hz=>by
  ext i;simp only[invF,Zb hz,q4,F]
  fin_cases i<;>dsimp[F]<;>first|rfl|ring
 have hsymm_gen:∀(u w s:ℂ) hf hl0 hl1 hs,w∈vM (0:ℂ) r →u∈vM u₀ (‖u₀‖/6)→s∈vM s₀ (‖s₀‖/6) →
   invF w=C1.gen u 1 w s (ZC rfl) hf hl0 hl1 hs:=by
  intro u w s hf hl0 hl1 hs hwb hub hsb;simp only[invF,Zb hwb]
  have hueq:=huuniq w (Qd (XE _ _) hwb) u hub
   (by linear_combination hf)
  have hseq:=hsuniq w hwb s hsb hs;exact xJ hueq.symm rfl rfl hseq.symm
 let e:QE C1 ℂ :=
  {
   toFun:=toF,invFun:=invF,source:=U,target:=vM 0 r
   map_source':=fun _ hq=>hq.1.1.2
   map_target':=fun z hz=>by
    have hl0z:=(o z (Qd hr_half hz)).1
    have hal:xq 0 (q4 (invF z))=qe 0 1 z:=by
     rw[hFeq z hz];simp[xq,F,qe]
    refine⟨⟨⟨by rw[hFeq z hz];simp[F],by rw[hFeq z hz];simpa[F] using hz⟩,
     ⟨by
      rw[hFeq z hz];simp[F],by
      rw[hFeq z hz];dsimp[F];rw[J6];exact(husp z (Qd (XE _ _) hz)).2.1⟩⟩,
     ⟨hal.symm▸hl0z,?_⟩⟩
    rw[hal,hFeq z hz];change qe 0 1 z*sz z/qe 0 1 z∈_;rw[XB _ hl0z];exact(hssp z hz).2.1
   left_inv':=fun q hq=>by
    cases q with
    | z7 _ _=>exfalso;exact hq.2.1 (by simp[xq,q4])
    | z8 _ _ =>
     exfalso
     have:(0:ℂ)∈vM s₀ (‖s₀‖/6):=by simpa[q4,xq] using hq.2.2
     rw[Qh,dist_zero_left] at this;linarith[X2.mpr hs₀_ne]
    | gen u v w s hn hf hl0 hl1 hs =>
     rcases hn with rfl|⟨rfl,rfl⟩
     ·
      have hwb:w∈vM (0:ℂ) r:=by simpa[q4] using hq.1.1.2
      have hub:u∈vM u₀ (‖u₀‖/6):=by simpa[q4] using hq.1.2.2
      have hal:xq 0 (q4 (.gen u 1 w s (ZC rfl) hf hl0 hl1 hs)) =
        qe 0 1 w:=by simp[xq,q4,qe]
      have hsb:s∈vM s₀ (‖s₀‖/6):=by
       have:=hq.2.2;rw[hal] at this;simpa[q4,XB _ hl0] using this
      have htf:toF (.gen u 1 w s (ZC rfl) hf hl0 hl1 hs)=w:=by
       simp[toF,q4]
      change invF (toF _)=_;rw[htf];exact hsymm_gen u w s hf hl0 hl1 hs hwb hub hsb
     · exfalso;exact hq.1.1.1 (by simp[q4])
   right_inv':=fun z hz=>by simp[toF,hFeq z hz,F]
   open_source:=((qI 5 1 0 r).inter
    (qI 3 1 u₀ _)).inter (j6 s₀ _)
   open_target:=Qg
   continuousOn_toFun:=(qL 5 1).mono fun _ hq=>hq.1.1.1
   continuousOn_invFun:=xh (F:=F)
    (Xw.mpr fun i=>(hFcd i).continuousOn)
    (fun z _ h=>(QX:(1:ℂ)≠0) (by simpa[F] using(Xb h 1).symm))
    (fun z hz=>⟨1,QX,by rw[one_smul];exact hFeq z hz⟩)}
 exact
  {
   qQ:=r,qn:=hrp,e:=e,target:=rfl
   xP:=by
    have hal:xq 0 (q4 (.gen u₀ 1 0 s₀ (ZC rfl) hf₀ hl0₀ hl1₀ hs₀)) =
      qe 0 1 0:=by simp[xq,q4,qe]
    refine⟨⟨⟨by simp[q4],by simpa[q4] using(Qe (x:=u₀) hrp)⟩,
     ⟨by simp[q4],by simp[q4,hu₀]⟩⟩,
     ⟨hal.symm▸hl0₀,?_⟩⟩
    rw[hal];change 1*qe 0 1 0*s₀/qe 0 1 0∈_;rw[XW,XB _ hl0₀];exact Qe (ZQ (X2.mpr hs₀_ne) (by norm_num:(0:ℝ)<6))
   xR:=by simp[e,toF,q4]
   F:=F,kF:=hFcd,F1:=fun _ _ _=>rfl
   xz:=fun z hz=>⟨1,QX,by rw[one_smul];exact hFeq z hz⟩
   kQ:=⟨1,5,fun _ _=>rfl,hdid⟩
   zV:=⟨fun i=>if i=5 then 1 else 0,fun i=>if i=1 then 1 else 0,0,
    fun q hq=>by simp only[z1,ZK];exact⟨hq.1.1.1,rfl⟩⟩
   f1:=uz,f2:=sz
   zb:=hucd.mono (Qd (XE _ _)),jM:=hscd
   xD:=fun z hz=>(husp z (Qd (XE _ _) hz)).2.2
   jC:=fun z hz=>(hssp z hz).2.2
   xI:=by
    simp only[↓reduceIte,ne_eq,not_true_eq_false]
    exact⟨hu0,by
     simpa[sz,rat] using hs00,fun z hz =>
     ⟨hhf z hz,(o z (Qd hr_half hz)).1,(o z (Qd hr_half hz)).2,(hssp z hz).1,
      by change invF z=_;dsimp only[invF];rw[Zb hz]⟩,hsymm_gen⟩}
private def vf (u₀ s₀:ℂ) (hnorm:(0:ℂ)=1∨(0:ℂ)=0∧(1:ℂ)=1) (hf₀:u₀^4+(0:ℂ)^4+(1:ℂ)^4=0) (hl0₀:qe 0 0 1≠0) (hl1₀:qe 1 0 1≠0) (hs₀:s₀^4=qe 1 0 1/qe 0 0 1) :
  zD (C1.gen u₀ 0 1 s₀ hnorm hf₀ hl0₀ hl1₀ hs₀):=by
 classical
 have hdid:vN (fun z:ℂ=>z) 0≠0:=(deriv_id (0:ℂ)).symm▸QX;have hs₀_ne:=qZ hl0₀ hl1₀ hs₀;have hu₀:u₀≠0:=fun h=>by simp[h] at hf₀
 rcases xb (g:=fun z:ℂ=>-(1+z^4)) hu₀
  (((Xq (c:=(1:ℂ))).add (Xp.pow 4)).neg)
  (by linear_combination -hf₀) with
  ⟨r₁,hr₁p,_,hucd,husp,hu0,huuniq⟩
 set uz:ℂ→ℂ:=fun z=>qB 4 u₀ (-(1+z^4));change uz 0=u₀ at hu0
 have o:∀ z∈vM (0:ℂ) (1/2),
   qe 0 z 1≠0∧qe 1 z 1≠0:=fun z hz=>by
  have hzn:‖z‖<1/2:=by simpa using hz
  have hk:∀ k:Fin 4,qe k z 1≠0:=fun k h0=>by
   have:(1:ℂ)=qc k*z:=QZ.mp h0
   have hn:=Xa norm this;rw[Zp,Zl,x4,XW] at hn;linarith
  exact⟨hk 0,hk 1⟩
 let rat (z:ℂ):ℂ:=qe 1 z 1/qe 0 z 1
 have hrat_cd:Qw ℂ ∞ (fun z=>rat ((1/2:ℂ)*z)) (vM 0 1) :=
  (Xq.sub (Xq.mul (Xq.mul Xp))).div (Xq.sub (Xq.mul (Xq.mul Xp)))
   fun z hz=>(o _ (by
    rw[Qh,Z6,Zl];norm_num;have hzl:‖z‖<1:=by simpa using hz
    linarith)).1
 rcases xb hs₀_ne hrat_cd (by simp[rat,hs₀]) with
  ⟨ρ,hρp,hρh,hscd0,hssp0,hs00,hsuniq0⟩
 set r:ℝ:=min r₁ (ρ/2);have hrp:0<r:=ZS hr₁p (XS hρp);have hr_half:r≤1/2:=(XF _ _).trans (by linarith)
 have h2z:∀ z∈vM (0:ℂ) r,(2:ℂ)*z∈vM (0:ℂ) ρ:=fun z hz=>by
  have hzr:‖z‖<r:=by simpa[Qh] using hz
  have:‖z‖<ρ/2:=Z2 hzr (XF _ _)
  rw[Qh,Z6,Zl,Complex.norm_ofNat];linarith
 have hhalf2:∀ z:ℂ,(1/2:ℂ)*((2:ℂ)*z)=z:=fun z=>by ring
 let sz (z:ℂ):ℂ:=qB 4 s₀ (rat z)
 have hscd:Qw ℂ ∞ sz (vM 0 r) :=
  (hscd0.comp (Xq.mul Xp) h2z).congr
   fun z _=>by dsimp[sz];rw[hhalf2]
 have hssp:∀ z∈vM (0:ℂ) r,sz z^4=rat z ∧
   sz z∈vM s₀ (‖s₀‖/6)∧sz z≠0:=fun z hz=>by
  simpa only[sz,hhalf2] using hssp0 ((2:ℂ)*z) (h2z z hz)
 have hsuniq:∀ z∈vM (0:ℂ) r,∀ s∈vM s₀ (‖s₀‖/6),
   s^4=rat z→s=sz z:=fun z hz s hs h4=>by
  simpa only[sz,hhalf2] using hsuniq0 ((2:ℂ)*z) (h2z z hz) s hs (by rwa[hhalf2])
 have D:∀{z:ℂ}(hz0:z≠0) (k:Fin 4),qe k 1 z⁻¹=qe k z 1/z :=
  fun hz0 k=>by simp only[qe];field_simp[hz0]
 have hgen_pf:∀ z∈vM (0:ℂ) r,z≠0 →(uz z/z)^4+1^4+(z⁻¹)^4=0 ∧qe 0 1 z⁻¹≠0∧qe 1 1 z⁻¹≠0 ∧
   sz z^4=qe 1 1 z⁻¹/qe 0 1 z⁻¹:=fun z hz hz0=>by
  have hu4:=(husp z (Qd (XE _ _) hz)).1;have hl:=o z (Qd hr_half hz)
  refine⟨by
   rw[J4,inv_pow,hu4];field_simp[hz0];ring,
   by rw[D hz0];exact QW hl.1 hz0,
   by rw[D hz0];exact QW hl.2 hz0,
   by rw[D hz0,D hz0,div_div_div_cancel_right₀ hz0];exact(hssp z hz).1⟩
 let S2:Set C1:={q|q4 q 2≠0∧q4 q 5/q4 q 2∈vM 0 r};have a5:QN S2:=qI 5 2 0 r;have a2:∀ q∈S2,1-qc 0*(q4 q 5/q4 q 2)≠0:=fun q hq =>(o _ (Qd hr_half hq.2)).1
 let J (q:C1):ℂ :=
  (q4 q 8/q4 q 2)/(1-qc 0*(q4 q 5/q4 q 2))
 have a1:Qt J S2 :=
  ((qL 8 2).mono fun _ hq=>hq.1).div (Z5.sub (Z5.mul ((qL 5 2).mono fun _ hq=>hq.1))) a2
 let U:Set C1:=(S2∩J ⁻¹' vM s₀ (‖s₀‖/6)) ∩
  {q|q4 q 2≠0∧q4 q 4/q4 q 2∈vM u₀ (‖u₀‖/6)}
 have hUo:QN U:=(a1.isOpen_inter_preimage a5 Qg).inter (qI 4 2 u₀ _);let toF (q:C1):ℂ:=q4 q 5/q4 q 2
 let invF (z:ℂ):C1 :=
  if hz:z∈vM (0:ℂ) r then
   if hz0:z=0 then .gen u₀ 0 1 s₀ (ZD ⟨rfl,rfl⟩) hf₀ hl0₀ hl1₀ hs₀
   else .gen (uz z/z) 1 z⁻¹ (sz z) (ZC rfl) (hgen_pf z hz hz0).1 (hgen_pf z hz hz0).2.1 (hgen_pf z hz hz0).2.2.1 (hgen_pf z hz hz0).2.2.2
  else jE
 let F (z:ℂ):Fin 10→ℂ :=
  ![uz z^2,z^2,1,uz z*z,uz z,z,uz z*z*sz z,z*qe 0 z 1*sz z,qe 0 z 1*sz z,uz z*z*(sz z)⁻¹]
 have hFcd:∀ i,Qw ℂ ∞ (fun z=>F z i) (vM 0 r):=fun i=>by
  have hu:Qw ℂ ∞ uz (vM 0 r):=hucd.mono (Qd (XE _ _))
  have hl:Qw ℂ ∞ (fun z=>qe 0 z 1) (vM 0 r) :=
   Xq.sub (Xq.mul Xp)
  have hsi:=hscd.inv fun z hz=>(hssp z hz).2.2
  fin_cases i<;>dsimp[F]
  · exact hu.pow 2
  · exact Xr.pow 2
  · exact Xq (c:=(1:ℂ))
  · exact hu.mul Xr
  · exact hu
  · exact Xr
  · exact(hu.mul Xp).mul hscd
  · exact(Xp.mul hl).mul hscd
  · exact hl.mul hscd
  · exact(hu.mul Xp).mul hsi
 have O:sz 0=s₀:=by simpa[sz,rat] using hs00
 have hFlift:∀ z∈vM (0:ℂ) r,
   ∃ c:ℂ,c≠0∧q4 (invF z)=c•F z:=fun z hz=>by
  by_cases hz0:z=0
  ·
   subst hz0;refine⟨1,QX,funext fun i=>?_⟩
   have hi:invF 0=.gen u₀ 0 1 s₀ (ZD ⟨rfl,rfl⟩) hf₀ hl0₀ hl1₀ hs₀:=by
    dsimp only[invF];rw[Zb hz,Zb rfl]
   rw[hi,one_smul];fin_cases i<;>simp[q4,F,hu0,O,qe]
  ·
   refine⟨z⁻¹^2,QU 2 (Zk hz0),funext fun i=>?_⟩
   have hi:invF z=.gen (uz z/z) 1 z⁻¹ (sz z) (ZC rfl) (hgen_pf z hz hz0).1
     (hgen_pf z hz hz0).2.1 (hgen_pf z hz hz0).2.2.1 (hgen_pf z hz hz0).2.2.2:=by
    dsimp only[invF];rw[Zb hz,Zc hz0]
   change q4 (invF z) i=z⁻¹^2*F z i;rw[hi]
   fin_cases i<;>dsimp[q4,F,qe]<;>field_simp[hz0]
 have hsymm_gen:∀(u w s:ℂ) hf hl0 hl1 hs,w≠0→w⁻¹∈vM (0:ℂ) r →u/w∈vM u₀ (‖u₀‖/6)→s∈vM s₀ (‖s₀‖/6) →
   invF w⁻¹=C1.gen u 1 w s (ZC rfl) hf hl0 hl1 hs:=by
  intro u w s hf hl0 hl1 hs hw0 hwb hub hsb
  have hueq:u/w=uz w⁻¹:=huuniq w⁻¹ (Qd (XE _ _) hwb)
   (u/w) hub (by rw[J4,inv_pow];field_simp[hw0];linear_combination hf)
  have hseq:s=sz w⁻¹:=hsuniq w⁻¹ hwb s hsb (by
   rw[hs];simp only[rat,qe];field_simp[hw0])
  dsimp only[invF];rw[Zb hwb,Zc (Zk hw0)];exact xJ (by rw[←hueq,div_inv_eq_mul,Q4 _ hw0]) rfl (inv_inv w) hseq.symm
 let e:QE C1 ℂ :=
  {
   toFun:=toF,invFun:=invF,source:=U,target:=vM 0 r
   map_source':=fun _ hq=>hq.1.1.2
   map_target':=fun z hz=>by
    rcases hFlift z hz with⟨c,hc,hce⟩;have h2:q4 (invF z) 2≠0:=by rw[hce];simp[F,hc]
    have a0:q4 (invF z) 5/q4 (invF z) 2=z:=by
     rw[hce];simp[F,XB _ hc]
    have a3:q4 (invF z) 4/q4 (invF z) 2=uz z:=by
     rw[hce];simp[F,XB _ hc]
    have a4:q4 (invF z) 8/q4 (invF z) 2=qe 0 z 1*sz z:=by
     rw[hce];simp[F,XB _ hc]
    have hl0z:=(o z (Qd hr_half hz)).1
    refine⟨⟨⟨h2,by rwa[a0]⟩,?_⟩,
     ⟨h2,by rw[a3];exact(husp z (Qd (XE _ _) hz)).2.1⟩⟩
    show J (invF z)∈vM s₀ (‖s₀‖/6);simp only[J,a4,a0];change qe 0 z 1*sz z/qe 0 z 1∈_;rw[XB _ hl0z];exact(hssp z hz).2.1
   left_inv':=fun q hq=>by
    have Y:‖q4 q 5/q4 q 2‖<1/2 :=
     Z2 (by simpa using hq.1.1.2) hr_half
    cases q with
    | z7 _ _ =>
     exfalso;have:‖(qc 0)⁻¹‖<1/2:=by
      have h1:qc 0/qc 0^2=(qc 0)⁻¹:=by field_simp[x6 0]
      simpa[q4,h1] using Y
     rw[norm_inv,x4,inv_one] at this;linarith
    | z8 _ _ =>
     exfalso;have:‖(qc 1)⁻¹‖<1/2:=by
      have h1:qc 1/qc 1^2=(qc 1)⁻¹:=by field_simp[x6 1]
      simpa[q4,h1] using Y
     rw[norm_inv,x4,inv_one] at this;linarith
    | gen u v w s hn hf hl0 hl1 hs =>
     rcases hn with rfl|⟨rfl,rfl⟩
     ·
      have hw0:w≠0:=fun h=>hq.1.1.1 (by simp[q4,h])
      have a0:w/w^2=w⁻¹:=by field_simp[hw0]
      have hwb:w⁻¹∈vM (0:ℂ) r:=by simpa[q4,a0] using hq.1.1.2
      have a3:u*w/w^2=u/w:=by field_simp[hw0]
      have hub:u/w∈vM u₀ (‖u₀‖/6):=by
       simpa[q4,a3] using hq.2.2
      have a7:J (.gen u 1 w s (ZC rfl) hf hl0 hl1 hs)=s:=by
       have a4:w*qe 0 1 w*s/w^2=qe 0 w⁻¹ 1*s:=by
        simp only[qe];field_simp[hw0]
       have a6:=(o w⁻¹ (Qd hr_half hwb)).1;simp only[J,q4,Xf,Xg,XW,a4,a0];exact XB s a6
      have hsb:s∈vM s₀ (‖s₀‖/6):=a7▸hq.1.2;change invF (toF _)=_
      have htf:toF (.gen u 1 w s (ZC rfl) hf hl0 hl1 hs)=w⁻¹:=by
       simpa[toF,q4] using a0
      rw[htf];exact hsymm_gen u w s hf hl0 hl1 hs hw0 hwb hub hsb
     ·
      have h0b:(0:ℂ)∈vM 0 r:=Qe hrp
      have hub:u∈vM u₀ (‖u₀‖/6):=by simpa[q4] using hq.2.2
      have hsb:s∈vM s₀ (‖s₀‖/6):=by
       simpa[J,q4,qe] using hq.1.2
      have hueq:=huuniq 0 (Qd (XE _ _) h0b) u hub
       (by simp;linear_combination hf)
      have hseq:=hsuniq 0 h0b s hsb (by simpa[rat,qe] using hs);change invF (toF _)=_
      have htf:toF (.gen u 0 1 s (ZD ⟨rfl,rfl⟩) hf hl0 hl1 hs)=0:=by
       simp[toF,q4]
      rw[htf];dsimp only[invF];rw[Zb h0b,Zb rfl];exact xJ (hueq.trans hu0).symm rfl rfl (hseq.trans O).symm
   right_inv':=fun z hz=>by
    rcases hFlift z hz with⟨c,hc,hce⟩;simp[toF,hce,F,XB _ hc]
   open_source:=hUo,open_target:=Qg
   continuousOn_toFun:=(qL 5 2).mono fun _ hq=>hq.1.1.1
   continuousOn_invFun:=xh (F:=F)
    (Xw.mpr fun i=>(hFcd i).continuousOn)
    (fun z _ h=>(QX:(1:ℂ)≠0) (by simpa[F] using(Xb h 2).symm)) hFlift}
 exact
  {
   qQ:=r,qn:=hrp,e:=e,target:=rfl
   xP:=⟨⟨⟨by simp[q4],by simp[q4,hrp]⟩,
    by simp[J,q4,qe,hs₀_ne]⟩,
    ⟨by simp[q4],by simp[q4,hu₀]⟩⟩
   xR:=by simp[e,toF,q4]
   F:=F,kF:=hFcd,F1:=fun _ _ h=>absurd h (by simp[q4]),xz:=hFlift
   kQ:=⟨2,5,fun _ _=>rfl,hdid⟩
   zV:=⟨fun i=>if i=5 then 1 else 0,fun i=>if i=2 then 1 else 0,0,
    fun q hq=>by simp only[z1,ZK];exact⟨hq.1.1.1,rfl⟩⟩
   f1:=uz,f2:=sz
   zb:=hucd.mono (Qd (XE _ _)),jM:=hscd
   xD:=fun z hz=>(husp z (Qd (XE _ _) hz)).2.2
   jC:=fun z hz=>(hssp z hz).2.2
   xI:=by
    simp only[zero_ne_one,↓reduceIte]
    refine⟨hu0,O,fun z hz=>?_,hsymm_gen⟩
    have hl:=o z (Qd hr_half hz);have hu4:=(husp z (Qd (XE _ _) hz)).1
    exact⟨hl.1,hl.2,by
     rw[hu4];ring,(hssp z hz).1,fun hz0 =>
     ⟨(hgen_pf z hz hz0).1,(hgen_pf z hz hz0).2.1,(hgen_pf z hz hz0).2.2.1,
      (hgen_pf z hz hz0).2.2.2,by dsimp[e,invF];rw[Zb hz,Zc hz0]⟩⟩}
private def vn (s₀:ℂ) (hs₀:s₀^4=kN) :
  zD (C1.z7 s₀ hs₀):=by
 classical
 have hdid:vN (fun z:ℂ=>z) 0≠0:=(deriv_id (0:ℂ)).symm▸QX;have hs₀_ne:s₀≠0:=fun h=>kh (by rw[←hs₀,h];norm_num)
 rcases xb (g:=fun z:ℂ=>-(1+z^4)) (x6 0)
  (((Xq (c:=(1:ℂ))).add (Xp.pow 4)).neg)
  (by simp[qA]) with⟨r₁,hr₁p,hr₁h,hwcd,hwsp,hw0,hwuniq⟩
 set wz:ℂ→ℂ:=fun z=>qB 4 (qc 0) (-(1+z^4));change wz 0=qc 0 at hw0
 have hlj_ne:∀{w:ℂ},w∈vM (qc 0) (1/6) →
   ∀ j:Fin 4,j≠0→qe j 1 w≠0:=fun {w} hwb j hj h0=>by
  have hw:w=qc j:=(xH j w).mp h0;rw[hw,Qh,X6] at hwb;linarith[qO hj]
 let o (z:ℂ):ℂ:=-(qe 1 1 (wz z)^2*qe 2 1 (wz z)*qe 3 1 (wz z))
 have a1:Qw ℂ ∞ (fun z=>o ((r₁:ℂ)*z)) (vM 0 1):=by
  have hwc:Qw ℂ ∞ (fun z=>wz ((r₁:ℂ)*z)) (vM 0 1) :=
   hwcd.comp (Xq.mul Xp) fun z hz=>by
    rw[Qh,Z6,Zl,norm_real,ZE hr₁p.le];have hzl:‖z‖<1:=by simpa using hz
    nlinarith
  have hlc:∀ j:Fin 4,Qw ℂ ∞ (fun z=>qe j 1 (wz ((r₁:ℂ)*z)))
    (vM 0 1):=fun j=>hwc.sub Xq
  exact(((((hlc 1).pow 2).mul (hlc 2)).mul (hlc 3)).neg)
 rcases xb hs₀_ne a1 (by simp[o,hw0,hs₀,kN]) with
  ⟨ρ,hρp,hρh,hgcd0,hgsp0,hg00,hguniq0⟩
 set r:ℝ:=r₁*ρ;have hrp:0<r:=ZR hr₁p hρp;have hr_r₁:r≤r₁:=mul_le_of_le_one_right hr₁p.le (hρh.trans (by norm_num))
 have hdiv:∀ z∈vM (0:ℂ) r,z/(r₁:ℂ)∈vM (0:ℂ) ρ:=fun z hz=>by
  rw[Qh,Z6,Zm,norm_real,ZE hr₁p.le,Q7 hr₁p];have hzl:‖z‖<r₁*ρ:=by simpa[r] using hz
  linarith
 have hmd:∀ z:ℂ,(r₁:ℂ)*(z/(r₁:ℂ))=z :=
  fun z=>XA z (ZG.mpr (ZW hr₁p))
 let D (z:ℂ):ℂ:=qB 4 s₀ (o z)
 have Y:Qw ℂ ∞ D (vM 0 r) :=
  (hgcd0.comp (Xp.div_const (r₁:ℂ)) hdiv).congr
   fun z _=>by dsimp[D];rw[hmd]
 have O:∀ z∈vM (0:ℂ) r,D z^4=o z ∧
   D z∈vM s₀ (‖s₀‖/6)∧D z≠0:=fun z hz=>by
  simpa only[D,hmd] using hgsp0 (z/r₁) (hdiv z hz)
 have a0:∀ z∈vM (0:ℂ) r,∀ g∈vM s₀ (‖s₀‖/6),
   g^4=o z→g=D z:=fun z hz g hg h4=>by
  simpa only[D,hmd] using hguniq0 (z/r₁) (hdiv z hz) g hg (by rwa[hmd])
 have hwball:∀ z∈vM (0:ℂ) r,wz z∈vM (qc 0) (1/6) :=
  fun z hz=>by
   have h:=(hwsp z (Qd hr_r₁ hz)).2.1;rwa[x4] at h
 have hgen_pf:∀ z∈vM (0:ℂ) r,z≠0 →z^4+1^4+wz z^4=0∧qe 0 1 (wz z)≠0∧qe 1 1 (wz z)≠0 ∧
   (D z/z)^4=qe 1 1 (wz z)/qe 0 1 (wz z):=fun z hz hz0=>by
  have hw4:=(hwsp z (Qd hr_r₁ hz)).1
  have hprod:qe 0 1 (wz z)*qe 1 1 (wz z)*qe 2 1 (wz z)*qe 3 1 (wz z) =
    -z^4:=by
   have hp:=zC 1 (wz z);rw[Xi,hw4] at hp;linear_combination hp
  have hl0:qe 0 1 (wz z)≠0:=fun h0 =>
   QU 4 hz0 (neg_eq_zero.mp (by rw[←hprod,h0];ring))
  have hl1:=hlj_ne (hwball z hz) 1 (by omega)
  refine⟨by rw[hw4];ring,hl0,hl1,?_⟩
  rw[J4,(O z hz).1,div_eq_div_iff (QU 4 hz0) hl0]
  have hz4:z^4=-(qe 0 1 (wz z)*qe 1 1 (wz z)*qe 2 1 (wz z)*qe 3 1 (wz z)) :=
   by linear_combination hprod
  rw[hz4];dsimp only[o];ring
 let U:Set C1 :=
  {q|q4 q 1≠0∧q4 q 3/q4 q 1∈vM 0 r} ∩
  {q|q4 q 1≠0∧q4 q 5/q4 q 1∈vM (qc 0) (1/6)} ∩
  {q|q4 q 1≠0∧q4 q 6/q4 q 1∈vM s₀ (‖s₀‖/6)}
 let toF (q:C1):ℂ:=q4 q 3/q4 q 1
 let invF (z:ℂ):C1 :=
  if hz:z∈vM (0:ℂ) r then
   if hz0:z=0 then .z7 s₀ hs₀
   else .gen z 1 (wz z) (D z/z) (ZC rfl) (hgen_pf z hz hz0).1 (hgen_pf z hz hz0).2.1 (hgen_pf z hz hz0).2.2.1 (hgen_pf z hz hz0).2.2.2
  else jE
 let q7 (z:ℂ):ℂ :=
  -(z^3*D z)/(qe 1 1 (wz z)*qe 2 1 (wz z)*qe 3 1 (wz z))
 let F (z:ℂ):Fin 10→ℂ :=
  ![z^2,1,wz z^2,z,z*wz z,wz z,D z,q7 z,wz z*q7 z,z^2*(D z)⁻¹]
 have hFcd:∀ i,Qw ℂ ∞ (fun z=>F z i) (vM 0 r):=fun i=>by
  have hw:=hwcd.mono (Qd hr_r₁);have a7:=Y.inv fun z hz=>(O z hz).2.2
  have a5:Qw ℂ ∞ q7 (vM 0 r) :=
   (((Xp.pow 3).mul Y).neg).div (((hw.sub Xq).mul (hw.sub Xq)).mul
     (hw.sub Xq)) fun z hz =>
    QV (QV (hlj_ne (hwball z hz) 1 (by omega))
     (hlj_ne (hwball z hz) 2 (by omega))) (hlj_ne (hwball z hz) 3 (by omega))
  fin_cases i<;>dsimp[F]
  · exact Xr.pow 2
  · exact Xq (c:=(1:ℂ))
  · exact hw.pow 2
  · exact Xr
  · exact Xp.mul hw
  · exact hw
  · exact Y
  · exact a5
  · exact hw.mul a5
  · exact(Xp.pow 2).mul a7
 have J:D 0=s₀:=by simpa[D,o,hw0,kN] using hg00
 have hFeq:∀ z∈vM (0:ℂ) r,q4 (invF z)=F z:=fun z hz=>by
  by_cases hz0:z=0
  ·
   subst hz0;ext i
   have hi:invF 0=.z7 s₀ hs₀:=by dsimp[invF];rw[Zb hz,Zb rfl]
   rw[hi];fin_cases i<;>simp[q4,F,q7,hw0,J]
  ·
   have hi:invF z=.gen z 1 (wz z) (D z/z) (ZC rfl) (hgen_pf z hz hz0).1
     (hgen_pf z hz hz0).2.1 (hgen_pf z hz hz0).2.2.1 (hgen_pf z hz hz0).2.2.2:=by
    dsimp[invF];rw[Zb hz,Zc hz0]
   have hdne:qe 1 1 (wz z)*qe 2 1 (wz z)*qe 3 1 (wz z)≠0 :=
    QV (QV (hlj_ne (hwball z hz) 1 (by omega))
     (hlj_ne (hwball z hz) 2 (by omega))) (hlj_ne (hwball z hz) 3 (by omega))
   have a3:qe 0 1 (wz z)*(D z/z)=q7 z:=by
    have hp:=zC 1 (wz z);rw[Xi] at hp;have hw4:=(hwsp z (Qd hr_r₁ hz)).1
    have hpr:qe 0 1 (wz z)*(qe 1 1 (wz z)*qe 2 1 (wz z)*qe 3 1 (wz z)) =
      -z^4:=by
     rw[hw4] at hp;linear_combination hp
    dsimp only[q7];rw[J1 hdne]
    calc
     qe 0 1 (wz z)*(D z/z)*(qe 1 1 (wz z)*qe 2 1 (wz z)*qe 3 1 (wz z))=(D z/z)*(qe 0 1 (wz z)*(qe 1 1 (wz z)*qe 2 1 (wz z)*qe 3 1 (wz z))):=by ring
     _=(D z/z)*(-z^4):=by rw[hpr]
     _=-(z^3*D z):=by field_simp[hz0]
   rw[hi];ext i;fin_cases i<;>dsimp[q4,F]<;>(try rw[←a3])<;>field_simp[hz0,(O z hz).2.2]
 have hsymm_gen:∀(u w s:ℂ) hf hl0 hl1 hs,u≠0→u∈vM (0:ℂ) r →w∈vM (qc 0) (1/6)→u*s∈vM s₀ (‖s₀‖/6) →
   invF u=C1.gen u 1 w s (ZC rfl) hf hl0 hl1 hs:=by
  intro u w s hf hl0 hl1 hs hu0 hub hwb a2
  have hweq:w=wz u:=hwuniq u (Qd hr_r₁ hub) w
   (by rwa[x4]) (by linear_combination hf)
  have a6:(u*s)^4=o u:=by
   dsimp only[o];rw[XV,hs,show wz u=w from hweq.symm];have hp:=zC 1 w;rw[Xi] at hp
   have hu4:u^4=-(qe 0 1 w*qe 1 1 w*qe 2 1 w*qe 3 1 w):=by
    linear_combination hf+hp
   rw[hu4];field_simp[hl0]
  have a4:u*s=D u:=a0 u hub (u*s) a2 a6;dsimp only[invF];rw[Zb hub,Zc hu0];exact xJ rfl rfl hweq.symm (by rw[←a4,XB _ hu0])
 let e:QE C1 ℂ :=
  {
   toFun:=toF,invFun:=invF,source:=U,target:=vM 0 r
   map_source':=fun _ hq=>hq.1.1.2
   map_target':=fun z hz=>by
    show invF z∈U;dsimp only[U];simp only[ZB];change((_∧_)∧(_∧_))∧(_∧_);simp only[hFeq z hz]
    exact⟨⟨⟨by simp[F],by simpa[F] using hz⟩,
     ⟨by simp[F],by simpa[F] using hwball z hz⟩⟩,
     ⟨by simp[F],by simpa[F] using(O z hz).2.1⟩⟩
   left_inv':=fun q hq=>by
    cases q with
    | z8 _ _ =>
     exfalso;have:qc 1∈vM (qc 0) (1/6):=by
      simpa[q4] using hq.1.2.2
     rw[Qh,X6] at this;linarith[qO (by omega:(1:Fin 4)≠0)]
    | z7 s' hs' =>
     have h0b:(0:ℂ)∈vM 0 r:=Qe hrp;have hsb:s'∈vM s₀ (‖s₀‖/6):=by simpa[q4] using hq.2.2
     have hseq:s'=s₀:=(a0 0 h0b s' hsb (by simp[o,hw0,hs',kN])).trans J;subst hseq;change invF (toF _)=_;have htf:toF (.z7 s' hs')=0:=by simp[toF,q4]
     rw[htf];dsimp[invF];rw[Zb h0b,Zb rfl]
    | gen u v w s hn hf hl0 hl1 hs =>
     rcases hn with rfl|⟨rfl,rfl⟩
     ·
      have hub:u∈vM (0:ℂ) r:=by simpa[q4] using hq.1.1.2
      have hwb:w∈vM (qc 0) (1/6):=by simpa[q4] using hq.1.2.2
      have a2:u*s∈vM s₀ (‖s₀‖/6):=by simpa[q4] using hq.2.2
      have hu0:u≠0:=fun h0=>by
       rw[h0,ZP,Qh,dist_zero_left] at a2;linarith[X2.mpr hs₀_ne]
      change invF (toF _)=_
      have htf:toF (.gen u 1 w s (ZC rfl) hf hl0 hl1 hs)=u:=by
       simp[toF,q4]
      rw[htf];exact hsymm_gen u w s hf hl0 hl1 hs hu0 hub hwb a2
     · exfalso;exact hq.1.1.1 (by simp[q4])
   right_inv':=fun z hz=>by simp[toF,hFeq z hz,F]
   open_source:=((qI 3 1 0 r).inter
    (qI 5 1 (qc 0) _)).inter (qI 6 1 s₀ _)
   open_target:=Qg
   continuousOn_toFun:=(qL 3 1).mono fun _ hq=>hq.1.1.1
   continuousOn_invFun:=xh (F:=F)
    (Xw.mpr fun i=>(hFcd i).continuousOn)
    (fun z _ h=>(QX:(1:ℂ)≠0) (by simpa[F] using(Xb h 1).symm))
    (fun z hz=>⟨1,QX,by rw[one_smul];exact hFeq z hz⟩)}
 exact
  {
   qQ:=r,qn:=hrp,e:=e,target:=rfl
   xP:=⟨⟨⟨by simp[q4],by simp[q4,hrp]⟩,
    ⟨by simp[q4],by simp[q4]⟩⟩,
    ⟨by simp[q4],by simp[q4,hs₀_ne]⟩⟩
   xR:=by simp[e,toF,q4]
   F:=F,kF:=hFcd,F1:=fun _ _ _=>rfl
   xz:=fun z hz=>⟨1,QX,by rw[one_smul];exact hFeq z hz⟩
   kQ:=⟨1,3,fun _ _=>rfl,hdid⟩
   zV:=⟨fun i=>if i=3 then 1 else 0,fun i=>if i=1 then 1 else 0,0,
    fun q hq=>by simp only[z1,ZK];exact⟨hq.1.1.1,rfl⟩⟩
   f1:=wz,f2:=D
   zb:=hwcd.mono (Qd hr_r₁),jM:=Y
   xD:=fun z hz=>(hwsp z (Qd hr_r₁ hz)).2.2
   jC:=fun z hz=>(O z hz).2.2
   xI:=⟨hw0,J,fun z hz =>
    ⟨hlj_ne (hwball z hz) 1 (by omega),
     by rw[(hwsp z (Qd hr_r₁ hz)).1];ring,
     fun hz0=>⟨(hgen_pf z hz hz0).1,(hgen_pf z hz hz0).2.1,(hgen_pf z hz hz0).2.2.1,
      (hgen_pf z hz hz0).2.2.2,by dsimp[e,invF];rw[Zb hz,Zc hz0]⟩⟩,
    hsymm_gen⟩}
private def vk (t₁:ℂ) (ht₁:t₁^4=kx) :
  zD (C1.z8 t₁ ht₁):=by
 classical
 have hdid:vN (fun z:ℂ=>z) 0≠0:=(deriv_id (0:ℂ)).symm▸QX;have D:t₁≠0:=fun h=>jZ (by rw[←ht₁,h];norm_num)
 rcases xb (g:=fun z:ℂ=>-(1+z^4)) (x6 1)
  (((Xq (c:=(1:ℂ))).add (Xp.pow 4)).neg)
  (by simp[qA]) with⟨r₁,hr₁p,_,hwcd,hwsp,hw0,hwuniq⟩
 set wz:ℂ→ℂ:=fun z=>qB 4 (qc 1) (-(1+z^4));change wz 0=qc 1 at hw0
 have hlj_ne:∀{w:ℂ},w∈vM (qc 1) (1/6) →
   ∀ j:Fin 4,j≠1→qe j 1 w≠0:=fun {w} hwb j hj h0=>by
  have hw:w=qc j:=(xH j w).mp h0;rw[hw,Qh,X6] at hwb;linarith[qO hj]
 let o (z:ℂ):ℂ:=-(qe 0 1 (wz z)^2*qe 2 1 (wz z)*qe 3 1 (wz z))
 have a1:Qw ℂ ∞ (fun z=>o ((r₁:ℂ)*z)) (vM 0 1):=by
  have hwc:Qw ℂ ∞ (fun z=>wz ((r₁:ℂ)*z)) (vM 0 1) :=
   hwcd.comp (Xq.mul Xp) fun z hz=>by
    rw[Qh,Z6,Zl,norm_real,ZE hr₁p.le];have hzl:‖z‖<1:=by simpa using hz
    nlinarith
  have hlc:∀ j:Fin 4,Qw ℂ ∞ (fun z=>qe j 1 (wz ((r₁:ℂ)*z)))
    (vM 0 1):=fun j=>hwc.sub Xq
  exact((((hlc 0).pow 2).mul (hlc 2)).mul (hlc 3)).neg
 rcases xb D a1 (by simp[o,hw0,ht₁,kx]) with
  ⟨ρ,hρp,hρh,hhcd0,hhsp0,hh00,hhuniq0⟩
 set r:ℝ:=r₁*ρ;have hrp:0<r:=ZR hr₁p hρp;have hr_r₁:r≤r₁:=mul_le_of_le_one_right hr₁p.le (hρh.trans (by norm_num))
 have hdiv:∀ z∈vM (0:ℂ) r,z/(r₁:ℂ)∈vM (0:ℂ) ρ:=fun z hz=>by
  rw[Qh,Z6,Zm,norm_real,ZE hr₁p.le,Q7 hr₁p];have hzl:‖z‖<r₁*ρ:=by simpa[r] using hz
  linarith
 have hmd:∀ z:ℂ,(r₁:ℂ)*(z/(r₁:ℂ))=z :=
  fun z=>XA z (ZG.mpr (ZW hr₁p))
 let Y (z:ℂ):ℂ:=qB 4 t₁ (o z)
 have a2:Qw ℂ ∞ Y (vM 0 r) :=
  (hhcd0.comp (Xp.div_const (r₁:ℂ)) hdiv).congr
   fun z _=>by dsimp[Y];rw[hmd]
 have J:∀ z∈vM (0:ℂ) r,Y z^4=o z ∧
   Y z∈vM t₁ (‖t₁‖/6)∧Y z≠0:=fun z hz=>by
  simpa only[Y,hmd] using hhsp0 (z/r₁) (hdiv z hz)
 have a0:∀ z∈vM (0:ℂ) r,∀ t∈vM t₁ (‖t₁‖/6),
   t^4=o z→t=Y z:=fun z hz t ht h4=>by
  simpa only[Y,hmd] using hhuniq0 (z/r₁) (hdiv z hz) t ht (by rwa[hmd])
 have hwball:∀ z∈vM (0:ℂ) r,wz z∈vM (qc 1) (1/6) :=
  fun z hz=>by have h:=(hwsp z (Qd hr_r₁ hz)).2.1;rwa[x4] at h
 have hgen_pf:∀ z∈vM (0:ℂ) r,z≠0 →z^4+1^4+wz z^4=0∧qe 0 1 (wz z)≠0∧qe 1 1 (wz z)≠0 ∧
   (z/Y z)^4=qe 1 1 (wz z)/qe 0 1 (wz z):=fun z hz hz0=>by
  have hw4:=(hwsp z (Qd hr_r₁ hz)).1
  have hprod:qe 0 1 (wz z)*qe 1 1 (wz z)*qe 2 1 (wz z)*qe 3 1 (wz z) =
    -z^4:=by
   have hp:=zC 1 (wz z);rw[Xi,hw4] at hp;linear_combination hp
  have hl0:=hlj_ne (hwball z hz) 0 (by omega)
  have hl1:qe 1 1 (wz z)≠0:=fun h0 =>
   QU 4 hz0 (neg_eq_zero.mp (by rw[←hprod,h0];ring))
  refine⟨by rw[hw4];ring,hl0,hl1,?_⟩
  rw[J4,(J z hz).1,
   div_eq_div_iff (by rw[←(J z hz).1];exact QU 4 (J z hz).2.2) hl0]
  have hz4:z^4=-(qe 0 1 (wz z)*qe 1 1 (wz z)*qe 2 1 (wz z)*qe 3 1 (wz z)) :=
   by linear_combination hprod
  rw[hz4];dsimp only[o];ring
 let U:Set C1 :=
  {q|q4 q 1≠0∧q4 q 3/q4 q 1∈vM 0 r} ∩
  {q|q4 q 1≠0∧q4 q 5/q4 q 1∈vM (qc 1) (1/6)} ∩
  {q|q4 q 1≠0∧q4 q 9/q4 q 1∈vM t₁ (‖t₁‖/6)}
 let toF (q:C1):ℂ:=q4 q 3/q4 q 1
 let invF (z:ℂ):C1 :=
  if hz:z∈vM (0:ℂ) r then
   if hz0:z=0 then .z8 t₁ ht₁
   else .gen z 1 (wz z) (z/Y z) (ZC rfl) (hgen_pf z hz hz0).1 (hgen_pf z hz hz0).2.1 (hgen_pf z hz hz0).2.2.1 (hgen_pf z hz hz0).2.2.2
  else jE
 let F (z:ℂ):Fin 10→ℂ :=
  ![z^2,1,wz z^2,z,z*wz z,wz z,z^2*(Y z)⁻¹,qe 0 1 (wz z)*z*(Y z)⁻¹,wz z*qe 0 1 (wz z)*z*(Y z)⁻¹,Y z]
 have hFcd:∀ i,Qw ℂ ∞ (fun z=>F z i) (vM 0 r):=fun i=>by
  have hw:=hwcd.mono (Qd hr_r₁)
  have hl:Qw ℂ ∞ (fun z=>qe 0 1 (wz z)) (vM 0 r) :=
   hw.sub Xq
  have a4:=a2.inv fun z hz=>(J z hz).2.2
  fin_cases i<;>dsimp[F]
  · exact Xr.pow 2
  · exact Xq (c:=(1:ℂ))
  · exact hw.pow 2
  · exact Xr
  · exact Xp.mul hw
  · exact hw
  · exact(Xp.pow 2).mul a4
  · exact(hl.mul Xp).mul a4
  · exact((hw.mul hl).mul Xp).mul a4
  · exact a2
 have O:Y 0=t₁:=by simpa[Y,o,hw0,kx] using hh00
 have hFeq:∀ z∈vM (0:ℂ) r,q4 (invF z)=F z:=fun z hz=>by
  by_cases hz0:z=0
  ·
   subst hz0;ext i
   have hi:invF 0=.z8 t₁ ht₁:=by dsimp[invF];rw[Zb hz,Zb rfl]
   rw[hi];fin_cases i<;>simp[q4,F,hw0,O]
  ·
   have hi:invF z=.gen z 1 (wz z) (z/Y z) (ZC rfl) (hgen_pf z hz hz0).1
     (hgen_pf z hz hz0).2.1 (hgen_pf z hz hz0).2.2.1 (hgen_pf z hz hz0).2.2.2:=by
    dsimp[invF];rw[Zb hz,Zc hz0]
   have htne:=(J z hz).2.2;rw[hi];ext i;fin_cases i <;>dsimp only[q4,F,Xf,Xg]<;>field_simp[hz0,htne]
 have hsymm_gen:∀(u w s:ℂ) hf hl0 hl1 hs,u≠0→u∈vM (0:ℂ) r →w∈vM (qc 1) (1/6)→u*s⁻¹∈vM t₁ (‖t₁‖/6) →
   invF u=C1.gen u 1 w s (ZC rfl) hf hl0 hl1 hs:=by
  intro u w s hf hl0 hl1 hs hu0 hub hwb htb;have hsne:=qZ hl0 hl1 hs
  have hweq:w=wz u:=hwuniq u (Qd hr_r₁ hub) w
   (by rwa[x4]) (by linear_combination hf)
  have a6:(u*s⁻¹)^4=o u:=by
   have a5:wz u=w:=hweq.symm;rw[XV,inv_pow,hs];dsimp only[o];rw[a5];have hp:=zC 1 w;rw[Xi] at hp
   have hu4:u^4=-(qe 0 1 w*qe 1 1 w*qe 2 1 w*qe 3 1 w):=by
    linear_combination hf+hp
   rw[hu4];field_simp[hl0,hl1]
  have a3:u*s⁻¹=Y u:=a0 u hub (u*s⁻¹) htb a6;dsimp only[invF];rw[Zb hub,Zc hu0];exact xJ rfl rfl hweq.symm (by rw[←a3];field_simp[hu0,hsne])
 let e:QE C1 ℂ :=
  {
   toFun:=toF,invFun:=invF,source:=U,target:=vM 0 r
   map_source':=fun _ hq=>hq.1.1.2
   map_target':=fun z hz=>by
    show invF z∈U;dsimp only[U];simp only[ZB];change((_∧_)∧(_∧_))∧(_∧_);simp only[hFeq z hz]
    exact⟨⟨⟨by simp[F],by simpa[F] using hz⟩,
     ⟨by simp[F],by simpa[F] using hwball z hz⟩⟩,
     ⟨by simp[F],by simpa[F] using(J z hz).2.1⟩⟩
   left_inv':=fun q hq=>by
    cases q with
    | z7 _ _ =>
     exfalso;have:qc 0∈vM (qc 1) (1/6):=by
      simpa[q4] using hq.1.2.2
     rw[Qh,X6] at this;linarith[qO (by omega:(0:Fin 4)≠1)]
    | z8 t' ht' =>
     have h0b:(0:ℂ)∈vM 0 r:=Qe hrp;have htb:t'∈vM t₁ (‖t₁‖/6):=by simpa[q4] using hq.2.2
     have a3:t'=t₁ :=
      (a0 0 h0b t' htb (by simp[o,hw0,ht',kx])).trans O
     subst a3;change invF (toF _)=_;have htf:toF (.z8 t' ht')=0:=by simp[toF,q4]
     rw[htf];dsimp[invF];rw[Zb h0b,Zb rfl]
    | gen u v w s hn hf hl0 hl1 hs =>
     rcases hn with rfl|⟨rfl,rfl⟩
     ·
      have hub:u∈vM (0:ℂ) r:=by simpa[q4] using hq.1.1.2
      have hwb:w∈vM (qc 1) (1/6):=by simpa[q4] using hq.1.2.2
      have htb:u*s⁻¹∈vM t₁ (‖t₁‖/6):=by simpa[q4] using hq.2.2
      have hu0:u≠0:=fun h0=>by
       rw[h0,ZP,Qh,dist_zero_left] at htb;linarith[X2.mpr D]
      change invF (toF _)=_
      have htf:toF (.gen u 1 w s (ZC rfl) hf hl0 hl1 hs)=u:=by
       simp[toF,q4]
      rw[htf];exact hsymm_gen u w s hf hl0 hl1 hs hu0 hub hwb htb
     · exfalso;exact hq.1.1.1 (by simp[q4])
   right_inv':=fun z hz=>by simp[toF,hFeq z hz,F]
   open_source:=((qI 3 1 0 r).inter
    (qI 5 1 (qc 1) _)).inter (qI 9 1 t₁ _)
   open_target:=Qg
   continuousOn_toFun:=(qL 3 1).mono fun _ hq=>hq.1.1.1
   continuousOn_invFun:=xh (F:=F)
    (Xw.mpr fun i=>(hFcd i).continuousOn)
    (fun z _ h=>(QX:(1:ℂ)≠0) (by simpa[F] using(Xb h 1).symm))
    (fun z hz=>⟨1,QX,by rw[one_smul];exact hFeq z hz⟩)}
 exact
  {
   qQ:=r,qn:=hrp,e:=e,target:=rfl
   xP:=⟨⟨⟨by simp[q4],by simp[q4,hrp]⟩,
    ⟨by simp[q4],by simp[q4]⟩⟩,
    ⟨by simp[q4],by simp[q4,D]⟩⟩
   xR:=by simp[e,toF,q4]
   F:=F,kF:=hFcd,F1:=fun _ _ _=>rfl
   xz:=fun z hz=>⟨1,QX,by rw[one_smul];exact hFeq z hz⟩
   kQ:=⟨1,3,fun _ _=>rfl,hdid⟩
   zV:=⟨fun i=>if i=3 then 1 else 0,fun i=>if i=1 then 1 else 0,0,
    fun q hq=>by simp only[z1,ZK];exact⟨hq.1.1.1,rfl⟩⟩
   f1:=wz,f2:=Y
   zb:=hwcd.mono (Qd hr_r₁),jM:=a2
   xD:=fun z hz=>(hwsp z (Qd hr_r₁ hz)).2.2
   jC:=fun z hz=>(J z hz).2.2
   xI:=⟨hw0,O,fun z hz =>
    ⟨hlj_ne (hwball z hz) 0 (by omega),
     by rw[(hwsp z (Qd hr_r₁ hz)).1];ring,
     fun hz0=>⟨(hgen_pf z hz hz0).1,(hgen_pf z hz hz0).2.1,(hgen_pf z hz hz0).2.2.1,
      (hgen_pf z hz hz0).2.2.2,by dsimp[e,invF];rw[Zb hz,Zc hz0]⟩⟩,
    hsymm_gen⟩}
private def qr (p:C1):zD p:=by
 classical
 cases p with
 | gen u₀ v₀ w₀ s₀ hnorm hf₀ hl0₀ hl1₀ hs₀ =>
  by_cases hv1:v₀=1
  ·
   subst hv1
   by_cases hw₀:w₀≠0
   · exact vg u₀ w₀ s₀ hnorm hf₀ hl0₀ hl1₀ hs₀ hw₀
   ·
    push Not at hw₀;subst hw₀
    exact vj u₀ s₀ hnorm hf₀ hl0₀ hl1₀ hs₀
  ·
   rcases hnorm.resolve_left hv1 with⟨hv0,hw1⟩
   subst hv0;subst hw1;exact vf u₀ s₀ hnorm hf₀ hl0₀ hl1₀ hs₀
 | z7 s₀ hs₀=>exact vn s₀ hs₀
 | z8 t₁ ht₁=>exact vk t₁ ht₁
private def q5:qi C1 where
 qQ p:=(qr p).qQ
 qn p:=(qr p).qn
 q3 p:=(qr p).e
 qd p:=(qr p).target
 qp p:=(qr p).xP
 qv p:=(qr p).xR
 zA p q:=by
  let P:=qr p;let Q:=qr q;rcases Q.zV with⟨a,b,c₀,hQ⟩;let S:=P.e.target∩P.e.symm ⁻¹' Q.e.source;have hsub:S⊆vM 0 P.qQ:=fun z hz=>P.target▸hz.1
  have o:∀ coeff:Fin 10→ℂ,
    Qw ℂ ∞ (fun z=>∑ i:Fin 10,coeff i*P.F z i) S:=fun coeff =>
   (Qw.sum fun i _=>Xq.mul (P.kF i)).mono hsub
  have hne:∀ z∈S,(∑ i,b i*P.F z i)≠0:=fun z hz=>by
   rcases P.xz z (hsub hz) with⟨c,_,hce⟩;have hb:=(hQ _ hz.2).1;rw[hce] at hb
   have:(∑ i,b i*(c*P.F z i))=c*∑ i,b i*P.F z i:=by
    rw[mul_sum];exact Xk rfl fun i _=>by ring
   exact Z7 (this▸hb)
  have hqcd:Qw ℂ ∞
    (fun z=>(∑ i,a i*P.F z i)/(∑ i,b i*P.F z i)-c₀) S :=
   ((o a).div (o b) hne).sub Xq
  refine hqcd.congr fun z hz=>?_
  rcases P.xz z (hsub hz) with⟨c,hc,hce⟩;change Q.e (P.e.symm z)=_;rw[(hQ _ hz.2).2,hce];simp only[vU,Xc]
  have hfac:∀ d:Fin 10→ℂ,(∑ i,d i*(c*P.F z i))=c*∑ i,d i*P.F z i :=
   fun d=>by rw[mul_sum];exact Xk rfl fun i _=>by ring
  rw[hfac a,hfac b,mul_div_mul_left _ _ hc]
 qE:=qu
 zO:=jf
 jb:=jL
 je p q:=by
  let P:=qr p;let Q:=qr q;rcases Q.zV with⟨a,b,c₀,hQ⟩;let S:=P.e.target∩P.e.symm ⁻¹' (qu ⁻¹' Q.e.source);have hsub:S⊆vM 0 P.qQ:=fun z hz=>P.target▸hz.1;let a' (i:Fin 10):ℂ:=a i*I^(zr i).val;let b' (i:Fin 10):ℂ:=b i*I^(zr i).val
  have o:∀ coeff:Fin 10→ℂ,
    Qw ℂ ∞ (fun z=>∑ i:Fin 10,coeff i*P.F z i) S:=fun coeff =>
   (Qw.sum fun i _=>Xq.mul (P.kF i)).mono hsub
  have hfac:∀(d:Fin 10→ℂ) (c:ℂ) (z:ℂ),(∑ i,d i*(I^(zr i).val*(c*P.F z i))) =
     c*∑ i,(d i*I^(zr i).val)*P.F z i:=fun d c z=>by
   rw[mul_sum];exact Xk rfl fun i _=>by ring
  have hne:∀ z∈S,(∑ i,b' i*P.F z i)≠0:=fun z hz=>by
   rcases P.xz z (hsub hz) with⟨c,_,hce⟩;have hb:=(hQ _ hz.2).1;simp only[xl,hce,vU,Xc,hfac b c z] at hb;exact Z7 hb
  have hqcd:Qw ℂ ∞
    (fun z=>(∑ i,a' i*P.F z i)/(∑ i,b' i*P.F z i)-c₀) S :=
   ((o a').div (o b') hne).sub Xq
  refine hqcd.congr fun z hz=>?_
  rcases P.xz z (hsub hz) with⟨c,hc,hce⟩;change Q.e (qu (P.e.symm z))=_;rw[(hQ _ hz.2).2];simp only[xl,hce,vU,Xc,hfac a c z,hfac b c z,mul_div_mul_left _ _ hc,a',b']
private lemma km {f g:ℂ→ℂ}{a:ℂ}(hf:Qu f a) (hg:Qu g a)
  (hne:f a≠g a):∀ᶠ z in vP a,f z≠g z :=
 (Qu.eventually_ne (show Qu (fun z=>f z-g z) a from hf.sub hg) (QY.mpr hne)).mono fun _=>QY.mp
private lemma zE {f:ℂ→ℂ}{a:ℂ}(hf:Qu f 0) :
  Qu (fun ξ=>f (ξ-a)) a :=
 Qu.comp (f:=fun ξ=>ξ-a) (by rw[XR];exact hf)
  (Xs.sub Xt)
private lemma k1 {pr:ℂ→Prop}{a:ℂ}(h:∀ᶠ z in vP (0:ℂ),pr z) :
  ∀ᶠ ξ in vP a,pr (ξ-a) :=
 (Xs.sub (Xt (y:=a))).tendsto.eventually
  (show ∀ᶠ z in vP (a-a),pr z by rwa[XR])
private lemma k0 {f:ℂ→ℂ}{a:ℂ}(hf:Qq ℂ f 0) :
  Qq ℂ (fun ξ=>f (ξ-a)) a :=
 Qq.comp a (f:=fun ξ=>ξ-a) (by rw[XR];exact hf)
  (Xx.sub (Xy a))
private def qU (a:ℂ):ℂ:=XL (XM a/4)
private lemma qx {a:ℂ}(ha:a≠0):qU a^4=a:=by
 rw[qU,←ZF,show(4:ℕ)*(XM a/4)=XM a by
  ring,
  exp_log ha]
private lemma x3 {w:ℂ}(hw:w^4=-1):∃ k:Fin 4,w=qc k:=by
 have h0:∏ k:Fin 4,qe k 1 w=0:=by rw[zC];linear_combination hw
 rcases Finset.prod_eq_zero_iff.mp h0 with⟨k,_,hk⟩;exact⟨k,by have:=QZ.mp hk;simpa using this⟩
private def qw (u w s:ℂ) (hu:u^4=-(1+w^4))
  (h0:qe 0 1 w≠0) (h1:qe 1 1 w≠0) (hs:s^4=qe 1 1 w/qe 0 1 w):C1 :=
 .gen u 1 w s (ZC rfl) (by linear_combination hu) h0 h1 hs
private lemma z5 {u₁ w₁ s₁ u₂ w₂ s₂:ℂ}{hu₁ h0₁ h1₁ hs₁ hu₂ h0₂ h1₂ hs₂} (hu:u₁=u₂) (hw:w₁=w₂) (hs:s₁=s₂) :QL (qw u₁ w₁ s₁ hu₁ h0₁ h1₁ hs₁) =
   QL (qw u₂ w₂ s₂ hu₂ h0₂ h1₂ hs₂) :=
 Xa QL (xJ hu rfl hw hs)
private lemma jh {p q:C1}{γ:ℝ→C1} (hc:Qt γ (ZA 0 1)) (h0:γ 0=p) (h1:γ 1=q) :
  QL p=QL q :=
 connectedComponent_eq ((isPreconnected_Icc.image γ hc).subset_connectedComponent ⟨0,Set.left_mem_Icc.mpr ZY,h0⟩ ⟨1,Set.right_mem_Icc.mpr ZY,h1⟩)
private lemma jH {u w s:ℝ→ℂ} (huc:Qt u (ZA 0 1)) (hwc:Qt w (ZA 0 1)) (hsc:Qt s (ZA 0 1)) (hu:∀ t∈ZA (0:ℝ) 1,u t^4=-(1+w t^4)) (h0:∀ t∈ZA (0:ℝ) 1,qe 0 1 (w t)≠0) (h1:∀ t∈ZA (0:ℝ) 1,qe 1 1 (w t)≠0) (hs:∀ t∈ZA (0:ℝ) 1,s t^4=qe 1 1 (w t)/qe 0 1 (w t)) :
  let m0:(0:ℝ)∈ZA 0 1:=Set.left_mem_Icc.mpr ZY;let m1:(1:ℝ)∈ZA 0 1:=Set.right_mem_Icc.mpr ZY
  QL (qw (u 0) (w 0) (s 0) (hu 0 m0) (h0 0 m0) (h1 0 m0) (hs 0 m0)) =
   QL (qw (u 1) (w 1) (s 1) (hu 1 m1) (h0 1 m1) (h1 1 m1) (hs 1 m1)):=by
 classical
 let m0:(0:ℝ)∈ZA 0 1:=Set.left_mem_Icc.mpr ZY;let m1:(1:ℝ)∈ZA 0 1:=Set.right_mem_Icc.mpr ZY
 let F (t:ℝ):Fin 10→ℂ :=
  ![u t^2,1,w t^2,u t,u t*w t,w t,u t*s t,qe 0 1 (w t)*s t,w t*qe 0 1 (w t)*s t,u t*(s t)⁻¹]
 let γ (t:ℝ):C1:=if ht:t∈ZA (0:ℝ) 1 then
  qw (u t) (w t) (s t) (hu t ht) (h0 t ht) (h1 t ht) (hs t ht) else jE
 have hsne:∀ t∈ZA (0:ℝ) 1,s t≠0 :=
  fun t ht=>qZ (h0 t ht) (h1 t ht) (hs t ht)
 have hlc:Qt (fun t=>qe 0 1 (w t)) (ZA 0 1) :=
  hwc.sub Z5
 have hFc:Qt F (ZA 0 1):=by
  refine Xw.mpr fun i=>?_
  fin_cases i<;>dsimp only[F,Xf,Xg]
  · exact huc.pow 2
  · exact Z5
  · exact hwc.pow 2
  · exact huc
  · exact huc.mul hwc
  · exact hwc
  · exact huc.mul hsc
  · exact hlc.mul hsc
  · exact(hwc.mul hlc).mul hsc
  · exact huc.mul (hsc.inv₀ hsne)
 have hγc:Qt γ (ZA 0 1) :=
  xh hFc (fun t _ h=>(QX:(1:ℂ)≠0) (by simpa[F] using(Xb h 1).symm)) fun t ht =>
   ⟨1,QX,funext fun i=>by
    simp only[γ,Zb ht,qw,q4,F,vU,one_smul]
    fin_cases i<;>simp⟩
 exact jh hγc (Zb m0) (Zb m1)
private lemma vc {f:ℝ→ℂ}(hfc:Qt f (ZA 0 1)) (D:∀ t∈ZA (0:ℝ) 1,f t≠0) {a3:ℂ}(ab:a3^4=f 0) :∃ y:ℝ→ℂ,Qt y (ZA 0 1)∧y 0=a3 ∧
   ∀ t∈ZA (0:ℝ) 1,y t^4=f t:=by
 let A:Set ℝ:={b∈ZA (0:ℝ) 1|∃ y:ℝ→ℂ,Qt y (ZA 0 b)∧y 0=a3∧∀ t∈ZA 0 b,y t^4=f t}
 have aa:(0:ℝ)∈A:=⟨⟨le_rfl,ZY⟩,fun _=>a3,Z5,rfl,
  fun t ht=>by rw[le_antisymm ht.2 ht.1];exact ab⟩
 have a0:BddAbove A:=⟨1,fun _ hb=>hb.1.2⟩;set s:ℝ:=sSup A;have hs0:0≤s:=le_csSup a0 aa;have hs1:s≤1:=csSup_le ⟨0,aa⟩ fun _ hb=>hb.1.2;have a4:s∈ZA (0:ℝ) 1:=⟨hs0,hs1⟩
 have hrat:ContinuousWithinAt (fun t=>f t/f s) (ZA 0 1) s :=
  (hfc s a4).div_const (f s)
 have a5:f s/f s∈Qp:=by
  rw[J5 (D s a4)];exact Complex.one_mem_slitPlane
 rcases Metric.mem_nhdsWithin_iff.mp (hrat.preimage_mem_nhdsWithin (Complex.isOpen_slitPlane.mem_nhds a5)) with⟨δ,hδp,hδ⟩;rcases exists_lt_of_lt_csSup ⟨0,aa⟩ (sub_lt_self s hδp) with⟨b,ad,hbs⟩;have ae:b≤s:=le_csSup a0 ad;rcases ad with⟨Y,yb,a8,ag,a9⟩;set b':ℝ:=min 1 (s+δ/2);have o:b'≤1:=XE _ _;have af:s≤b':=le_min hs1 (by linarith);have a7:b≤b':=ae.trans af
 have hslit:∀ t∈ZA b b',f t/f s∈Qp:=fun t ht =>
  hδ ⟨by
      rw[Qh,vY,abs_lt]
      exact⟨by linarith[ht.1],by linarith[ht.2,XF 1 (s+δ/2)]⟩,
   ⟨Y.1.trans ht.1,ht.2.trans o⟩⟩
 let z (t:ℝ):ℂ :=
  yb b*XL ((XM (f t/f s)-XM (f b/f s))/4)
 have hzb:z b=yb b:=by simp[z]
 have ah:Qt z (ZA b b'):=by
  have hlog:Qt (fun t=>XM (f t/f s)) (ZA b b'):=fun t ht =>(((hfc.mono fun u hu=>⟨Y.1.trans hu.1,hu.2.trans o⟩) t ht).div_const _).clog (hslit t ht);exact Z5.mul (continuous_exp.comp_continuousOn ((hlog.sub Z5).div_const 4))
 let y (t:ℝ):ℂ:=if t≤b then yb t else z t
 have ai:Qt y (ZA 0 b'):=fun t ht=>by
  rw[Metric.continuousWithinAt_iff];intro ε hε
  by_cases hlt:t<b
  ·
   rcases Metric.continuousWithinAt_iff.mp (a8 t ⟨ht.1,hlt.le⟩) ε hε with⟨d₁,J,a1⟩
   refine⟨min d₁ (b-t),ZS J (sub_pos.mpr hlt),fun u hu hud=>?_⟩
   have hub:u≤b:=by
    linarith[(abs_lt.mp (Z2 (by simpa[vY] using hud) (XF _ _))).2]
   simpa only[y,Z9 hub,Z9 hlt.le] using a1 ⟨hu.1,hub⟩ (Z2 hud (XE _ _))
  ·
   by_cases hgt:b<t
   ·
    rcases Metric.continuousWithinAt_iff.mp (ah t ⟨hgt.le,ht.2⟩) ε hε with⟨d₂,O,a2⟩
    refine⟨min d₂ (t-b),ZS O (sub_pos.mpr hgt),fun u hu hud=>?_⟩
    have hub:b<u:=by
     linarith[(abs_lt.mp (Z2 (by simpa[vY] using hud) (XF _ _))).1]
    simpa only[y,Za (not_le.mpr hub),Za (not_le.mpr hgt)] using a2 ⟨hub.le,hu.2⟩ (Z2 hud (XE _ _))
   ·
    have htb:t=b:=le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
    subst htb;rcases Metric.continuousWithinAt_iff.mp (a8 t ⟨Y.1,le_rfl⟩) ε hε with⟨d₁,J,a1⟩;rcases Metric.continuousWithinAt_iff.mp (ah t ⟨le_rfl,a7⟩) ε hε with⟨d₂,O,a2⟩
    refine⟨min d₁ d₂,ZS J O,fun u hu hud=>?_⟩
    by_cases hub:u≤t
    · simpa only[y,Z9 hub,Z9 le_rfl] using a1 ⟨hu.1,hub⟩ (Z2 hud (XE _ _))
    · simpa only[y,Za hub,Z9 le_rfl,hzb] using a2 ⟨le_of_not_ge hub,hu.2⟩ (Z2 hud (XF _ _))
 have a6:b'∈A:=⟨⟨Y.1.trans a7,o⟩,y,ai,
  by
   simp[y,Y.1,ag],fun t ht=>by
   dsimp only[y];split_ifs with htb
   · exact a9 t ⟨ht.1,htb⟩
   ·
    have hbt:t∈ZA b b':=⟨le_of_not_ge htb,ht.2⟩
    have hfb:f b/f s≠0:=QW (D b Y) (D s a4);have hft:f t/f s≠0:=QW (D t ⟨ht.1,ht.2.trans o⟩) (D s a4)
    dsimp only[z];rw[XV,a9 b ⟨Y.1,le_rfl⟩,←ZF,show(4:ℕ)*((XM (f t/f s)-XM (f b/f s))/4) =
      XM (f t/f s)-XM (f b/f s) by ring,
     Complex.exp_sub,exp_log hft,exp_log hfb]
    field_simp[D b Y,D s a4]⟩
 have aj:b'≤s:=le_csSup a0 a6
 have ac:b'=1:=by
  by_contra hne
  have:b'=s+δ/2:=min_eq_right (le_of_not_ge fun h=>hne (min_eq_left h))
  linarith
 exact(ac▸a6).2
private lemma vd {γ:ℝ→ℂ}(hγ:Qt γ (ZA 0 1)) (hav:∀ t∈ZA (0:ℝ) 1,∀ k:Fin 4,γ t≠qc k)
  {u₀ s₀:ℂ}(hu₀:u₀^4=-(1+γ 0^4))
  (hs₀:s₀^4=qe 1 1 (γ 0)/qe 0 1 (γ 0)) :
  let m0:(0:ℝ)∈ZA 0 1:=Set.left_mem_Icc.mpr ZY;let m1:(1:ℝ)∈ZA 0 1:=Set.right_mem_Icc.mpr ZY
  ∃ u₁ s₁:ℂ,∃(hu₁:u₁^4=-(1+γ 1^4)) (hs₁:s₁^4=qe 1 1 (γ 1)/qe 0 1 (γ 1)),∀ a b:Fin 4,QL (qw (I^a.val*u₀) (γ 0) (I^b.val*s₀)
     (by
        rw[XV,←XY,XP _ 4,XY,Qn,XZ,
        XW,hu₀])
     (QY.mpr (by simpa using hav 0 m0 0))
     (QY.mpr (by simpa using hav 0 m0 1))
     (by
        rw[XV,←XY,XP _ 4,XY,Qn,XZ,
        XW,hs₀])) =
    QL (qw (I^a.val*u₁) (γ 1) (I^b.val*s₁)
     (by
        rw[XV,←XY,XP _ 4,XY,Qn,XZ,
        XW,hu₁])
     (QY.mpr (by simpa using hav 1 m1 0))
     (QY.mpr (by simpa using hav 1 m1 1))
     (by
        rw[XV,←XY,XP _ 4,XY,Qn,XZ,
        XW,hs₁])):=by
 have hl:∀ k:Fin 4,∀ t∈ZA (0:ℝ) 1,qe k 1 (γ t)≠0 :=
  fun k t ht=>QY.mpr (by simpa using hav t ht k)
 have o:∀ t∈ZA (0:ℝ) 1,-(1+γ t^4)≠0:=fun t ht h=>by
  rcases x3 (by linear_combination -h:γ t^4=-1) with⟨k,hk⟩;exact hav t ht k hk
 rcases vc (f:=fun t=>-(1+γ t^4)) ((Z5 (c:=(1:ℂ))).add (hγ.pow 4)).neg o hu₀ with⟨u,huc,hu0,hup⟩
 rcases vc (f:=fun t=>qe 1 1 (γ t)/qe 0 1 (γ t)) ((hγ.sub Z5).div (hγ.sub Z5) (hl 0))
  (fun t ht=>QW (hl 1 t ht) (hl 0 t ht)) hs₀ with⟨s,hsc,hs0,hsp⟩
 have hIp:∀ c:Fin 4,(I^c.val)^4=1:=fun c=>by
  rw[←XY,XP _ 4,XY,Qn,XZ]
 have m1:(1:ℝ)∈ZA 0 1:=Set.right_mem_Icc.mpr ZY
 refine⟨u 1,s 1,hup 1 m1,hsp 1 m1,fun a b=>?_⟩
 have hc:=jH (u:=fun t=>I^a.val*u t) (w:=γ)
  (s:=fun t=>I^b.val*s t) (Z5.mul huc) hγ
  (Z5.mul hsc)
  (fun t ht=>by rw[XV,hIp,XW,hup t ht]) (hl 0) (hl 1)
  (fun t ht=>by rw[XV,hIp,XW,hsp t ht])
 simpa only[hu0,hs0] using hc
private lemma kE {w₁ w₂:ℂ}(h1:∀ k:Fin 4,w₁≠qc k) (h2:∀ k:Fin 4,w₂≠qc k) :∃ γ:ℝ→ℂ,Qt γ (ZA 0 1)∧γ 0=w₁∧γ 1=w₂ ∧
   ∀ t∈ZA (0:ℝ) 1,∀ k:Fin 4,γ t≠qc k:=by
 classical
 let y:ℝ:=max |w₁.im| |w₂.im|+2
 have a1:∀ b:Bool,(if b then w₁ else w₂).im<y:=fun b=>by
  cases b<;>simp only[y]
  · dsimp;linarith[le_abs_self w₂.im,Qc |w₁.im| |w₂.im|]
  · dsimp;linarith[le_abs_self w₁.im,Qa |w₁.im| |w₂.im|]
 let o (p:Bool × Fin 4):ℝ :=
  let w:=if p.1 then w₁ else w₂
  let τ:=((qc p.2).im-w.im)/(y-w.im)
  ((qc p.2).re-(1-τ)*w.re)/τ
 let B:Finset ℝ:=Zs.image o
 have hB:B.card<((Finset.range 9).image (fun m:ℕ=>(m:ℝ))).card:=by
  rw[card_image_of_injective _ Nat.cast_injective,Finset.card_range];exact Z3 Finset.card_image_le (by simp)
 rcases Finset.exists_mem_notMem_of_card_lt_card hB with⟨x,hx,a0⟩;let P:ℂ:=(x:ℂ)+(y:ℂ)*I
 have D:∀(b:Bool) (s:ℝ),s∈ZA (0:ℝ) 1→∀ k:Fin 4,
   ((1-s:ℝ):ℂ)*(if b then w₁ else w₂)+(s:ℝ)*P≠qc k:=by
  intro b s _ k heq;set w:=if b then w₁ else w₂
  have J:w≠qc k:=by cases b;exact h2 k;exact h1 k
  have hs0:s≠0:=fun h0=>J (by simpa[h0,w] using heq)
  have him:(1-s)*w.im+s*y=(qc k).im:=by
   have:=Xa Complex.im heq;simpa[P] using this
  have Y:s=((qc k).im-w.im)/(y-w.im):=by
   rw[J1 (QY.mpr (ZW (a1 b)))];linarith
  have hre:(1-s)*w.re+s*x=(qc k).re:=by
   have:=Xa Complex.re heq;simpa[P] using this
  have O:x=o (b,k):=by
   simp only[o,w,←Y];rw[J1 hs0];linarith
  exact a0 (O▸Finset.mem_image_of_mem o (Xl (b,k)))
 let γ (t:ℝ):ℂ:=if t≤1/2 then ((1-2*t:ℝ):ℂ)*w₁+((2*t:ℝ):ℂ)*P
  else ((2-2*t:ℝ):ℂ)*P+((2*t-1:ℝ):ℂ)*w₂
 have hc1:Qv (fun t:ℝ=>((1-2*t:ℝ):ℂ)*w₁+((2*t:ℝ):ℂ)*P):=by
  fun_prop
 have hc2:Qv (fun t:ℝ=>((2-2*t:ℝ):ℂ)*P+((2*t-1:ℝ):ℂ)*w₂):=by
  fun_prop
 have hγc:Qv γ:=Qv.if_le hc1 hc2 continuous_id Xu
  (fun t ht=>by subst ht;norm_num)
 refine⟨γ,hγc.continuousOn,by norm_num[γ],by norm_num[γ],fun t ht k=>?_⟩
 dsimp only[γ];split_ifs with hth
 · simpa using D true (2*t) ⟨by linarith[ht.1],by linarith⟩ k
 ·
  have:=D false (2-2*t) ⟨by linarith[ht.2],by linarith⟩ k
  intro heq;apply this;simp only[Bool.false_eq_true,↓reduceIte];rw[show((1-(2-2*t):ℝ):ℂ)=((2*t-1:ℝ):ℂ) by push_cast;ring];linear_combination heq
private lemma kZ (k₀:Fin 4) (hk₀:k₀=1∨k₀=2) :
  let w₀:ℂ:=qc k₀+1/4
  have hl0:∀ k:Fin 4,w₀≠qc k:=fun k h=>by
   by_cases hkk:k=k₀
   · subst hkk;exfalso;exact(by norm_num:(1/4:ℂ)≠0) (add_left_cancel (h.trans (ZM _).symm))
   ·
    have hge:=qO hkk
    rw[show qc k-qc k₀=1/4 by dsimp[w₀] at h;linear_combination -h] at hge;norm_num at hge
  ∃ u₀ s₀:ℂ,∃(hu₀:u₀^4=-(1+w₀^4)) (hs₀:s₀^4=qe 1 1 w₀/qe 0 1 w₀),
   let eI:ℂ:=if k₀=1 then I else 1
   QL (qw u₀ w₀ s₀ hu₀
    (QY.mpr (by simpa using hl0 0)) (QY.mpr (by simpa using hl0 1)) hs₀) =
   QL (qw (I*u₀) w₀ (eI*s₀)
    (by rw[XV,Qn,XW,hu₀])
    (QY.mpr (by simpa using hl0 0)) (QY.mpr (by simpa using hl0 1))
    (by rw[XV,show eI^4=1 by
       rcases hk₀ with rfl|rfl<;>simp[eI],
       XW,hs₀])):=by
 let γ (t:ℝ):ℂ:=qc k₀+(1/4:ℂ)*XL (2*Real.pi*I*t);have hγc:Qv γ:=by fun_prop
 have o:∀ t:ℝ,‖(1/4:ℂ)*XL (2*Real.pi*I*t)‖=1/4:=by
  intro t;rw[Zl,show(2:ℂ)*Real.pi*I*t =
   ((2*Real.pi*t:ℝ):ℂ)*I by push_cast;ring,
   Complex.norm_exp_ofReal_mul_I];norm_num
 have hγ0:γ 0=qc k₀+1/4:=by dsimp[γ];simp
 have hγ1:γ 1=γ 0:=by
  dsimp only[γ];rw[ofReal_one,XX,ofReal_zero,ZO,Complex.exp_zero,show(2:ℂ)*Real.pi*I=2*Real.pi*I from rfl,Complex.exp_two_pi_mul_I]
 have hslit:∀{j:Fin 4},j≠k₀→∀ t:ℝ,
   qe j 1 (γ t)/(qc k₀-qc j)∈Qp:=fun {j} hj t=>by
  have hge:(1:ℝ)≤‖qc k₀-qc j‖:=qO (Ne.symm hj);have hne:qc k₀-qc j≠0:=fun h=>by rw[h,Zq] at hge;linarith
  have hq:qe j 1 (γ t)/(qc k₀-qc j)=1 +
    ((1/4:ℂ)*XL (2*Real.pi*I*t))/(qc k₀-qc j):=by
   simp only[qe,γ];field_simp[hne];ring
  have hlt:‖((1/4:ℂ)*XL (2*Real.pi*I*t)) /
    (qc k₀-qc j)‖<1:=by
   rw[Zm,o,div_lt_one (Z2 ZX hge)];linarith
  refine mem_slitPlane_iff.mpr (ZC ?_)
  rw[hq,add_re,one_re];linarith[neg_abs_le (((1/4:ℂ)*XL (2*Real.pi*I*t)) /(qc k₀-qc j)).re,Complex.abs_re_le_norm (((1/4:ℂ) *XL (2*Real.pi*I*t))/(qc k₀-qc j))]
 let r (j:Fin 4) (t:ℝ):ℂ :=
  if j=k₀ then ((vW 2:ℝ):ℂ)⁻¹*XL (Real.pi*I*t/2)
  else qU (qc k₀-qc j) *qU (qe j 1 (γ t)/(qc k₀-qc j))
 have hrc:∀ j:Fin 4,Qt (r j) (ZA 0 1):=fun j=>by
  by_cases hj:j=k₀
  · simp only[r,Z9 hj];exact(by fun_prop:Qv _).continuousOn
  ·
   simp only[r,Za hj,qU]
   have O:Qt (fun t=>XM (qe j 1 (γ t)/(qc k₀-qc j))) (ZA 0 1):=fun t _ =>(((hγc.sub Xu).div_const _).continuousWithinAt).clog (hslit hj t);exact Z5.mul (continuous_exp.comp_continuousOn (O.div_const 4))
 have hrp:∀ j:Fin 4,∀ t:ℝ,r j t^4=qe j 1 (γ t):=fun j t=>by
  by_cases hj:j=k₀
  · subst hj;dsimp only[r,qe,γ];rw[Z9 rfl,XV,inv_pow,←ofReal_pow,show(vW 2)^4=((vW 2)^2)^2 by ring,Real.sq_sqrt (by norm_num:(0:ℝ)≤2),←ZF,show(4:ℕ)*(Real.pi*I*t/2)=2*Real.pi*I*t by ring];push_cast;ring
  ·
   have hge:=qO (Ne.symm hj)
   have hne:qc k₀-qc j≠0:=fun h=>by rw[h,Zq] at hge;linarith
   have hqne:=Complex.slitPlane_ne_zero (hslit hj t);simp only[r,Za hj,XV,qx hne,qx hqne,XA _ hne]
 have hr1:∀ j:Fin 4,r j 1=(if j=k₀ then I else 1)*r j 0:=fun j=>by
  by_cases hj:j=k₀
  ·
   simp only[r,Z9 hj,ofReal_one,ofReal_zero,XX,ZO,J7,Complex.exp_zero,
    show Real.pi*I/2=(Real.pi/2:ℂ)*I by ring,
    Complex.exp_pi_div_two_mul_I];ring
  · simp only[r,Za hj,hγ1,XW]
 have D:∀ t:ℝ,r 0 t≠0:=fun t h=>by
  have J:(0:Fin 4)≠k₀:=by rcases hk₀ with rfl|rfl<;>omega
  exact Complex.slitPlane_ne_zero (hslit J t) (by rw[←hrp 0 t,h];simp)
 let u (t:ℝ):ℂ:=qU (-1)*∏ j:Fin 4,r j t;let s (t:ℝ):ℂ:=r 1 t/r 0 t
 have hup:∀ t:ℝ,u t^4=-(1+γ t^4):=fun t=>by
  simp only[u,XV,qx (by norm_num:(-1:ℂ)≠0),←Finset.prod_pow,
   hrp,zC];ring
 have hsp:∀ t:ℝ,s t^4=qe 1 1 (γ t)/qe 0 1 (γ t):=fun t=>by
  dsimp only[s];rw[J4,hrp,hrp]
 have hl:∀ k:Fin 4,∀ t:ℝ,qe k 1 (γ t)≠0:=fun k t h=>by
  by_cases hk:k=k₀
  ·
   subst hk;simp only[qe,γ,XX,add_sub_cancel_left] at h
   have:=o t;rw[h,Zq] at this;norm_num at this
  · exact Complex.slitPlane_ne_zero (hslit hk t) (by simp[h])
 have hu1:u 1=I*u 0:=by
  simp only[u,hr1,Zu,Finset.prod_ite_eq',Xl,↓reduceIte];ring
 have J:(0:Fin 4)≠k₀:=by rcases hk₀ with rfl|rfl<;>omega
 have hs1:s 1=(if k₀=1 then I else 1)*s 0:=by
  simp only[s,hr1,Za J,XW,eq_comm (a:=(1:Fin 4))];ring
 have hc:=jH (Z5.mul
   (continuousOn_finsetProd Zs fun j _=>hrc j)) hγc.continuousOn
  ((hrc 1).div (hrc 0) fun t _=>D t) (fun t _=>hup t) (fun t _=>hl 0 t)
  (fun t _=>hl 1 t) (fun t _=>hsp t)
 refine⟨u 0,s 0,by simpa only[hγ0] using hup 0,by simpa only[hγ0] using hsp 0,?_⟩
 exact(z5 rfl hγ0.symm rfl).trans (hc.trans (z5 hu1 (hγ1.trans hγ0) hs1))
private lemma kW (a b:Fin 4) :∀{p q:C1},QL p=QL q →∀(u w s:ℂ) (hu:u^4=-(1+w^4)) (h0:qe 0 1 w≠0) (h1:qe 1 1 w≠0) (hs:s^4=qe 1 1 w/qe 0 1 w) (u' o s':ℂ) (hu':u'^4=-(1+o^4)) (h0':qe 0 1 o≠0) (h1':qe 1 1 o≠0) (hs':s'^4=qe 1 1 o/qe 0 1 o),p=qw u w s hu h0 h1 hs→q=qw u' o s' hu' h0' h1' hs' →QL (qw (I^a.val*u) w (I^b.val*s)
     (by
        rw[XV,←XY,XP _ 4,XY,Qn,XZ,
        XW,hu]) h0 h1
     (by
        rw[XV,←XY,XP _ 4,XY,Qn,XZ,
        XW,hs])) =
    QL (qw (I^a.val*u') o (I^b.val*s')
     (by
        rw[XV,←XY,XP _ 4,XY,Qn,XZ,
        XW,hu']) h0' h1'
     (by
        rw[XV,←XY,XP _ 4,XY,Qn,XZ,
        XW,hs'])):=by
 let g:C1→C1
  | .gen u v w s hn hf hl0 hl1 hs =>
   .gen (I^a.val*u) v w (I^b.val*s) hn
    (by
       rw[XV,←XY,XP _ 4,XY,Qn,XZ,
       XW];exact hf) hl0 hl1
    (by
       rw[XV,←XY,XP _ 4,XY,Qn,XZ,
       XW];exact hs)
  | .z7 s₀ hs₀ =>
    .z7 (I^(a.val+b.val)*s₀)
    (by
       rw[XV,←XY,XP _ 4,XY,Qn,XZ,
       XW,hs₀])
  | .z8 t₁ ht₁ =>
    .z8 (I^(a.val+3*b.val)*t₁)
    (by
       rw[XV,←XY,XP _ 4,XY,Qn,XZ,
       XW,ht₁])
 let μ:Fin 10→ℂ:=![I^(2*a.val),1,1,I^a.val,I^a.val,1,I^(a.val+b.val),I^b.val,I^b.val,I^(a.val+3*b.val)]
 have D:∀ n:ℕ,(I^n)⁻¹=I^(3*n):=fun n=>by
  rw[←inv_pow,Complex.inv_I,XY]
  have:I^3=-I:=by rw[Z1,I_sq];ring
  rw[this]
 have hgc:∀ r:C1,∀ i:Fin 10,q4 (g r) i=μ i*q4 r i:=fun r i=>by
  cases r<;>(fin_cases i<;>dsimp[g,q4,μ]<;>(try rw[mul_inv])<;>(try rw[D])<;>(try simp only[pow_add,XY])<;>ring)
 have hcont:Qv g:=by
  rw[qT.continuous_iff]
  refine continuous_pi fun i=>continuous_pi fun j=>?_
  let c:ℂ:=μ i*starRingEnd ℂ (μ j)
  refine((Xu:Qv fun _:C1=>c).mul ((Xv j).comp ((Xv i).comp qT.continuous))).congr fun r=>?_
  have J:∀ k:Fin 10,‖μ k‖=1:=fun k=>by fin_cases k<;>simp[μ]
  have hns:qz (q4 (g r))=qz (q4 r):=by
   simp[qz,hgc,J]
  change c*xN r i j=xN (g r) i j;simp only[xN,xj,hgc,hns,map_mul,c];ring
 intro p q O u w s hu h0 h1 hs u' o s' hu' h0' h1' hs' hp hq;have hg:QL (g p)=QL (g q):=connectedComponent_eq ((isPreconnected_connectedComponent.image g hcont.continuousOn).subset_connectedComponent ⟨p,mem_connectedComponent,rfl⟩ ⟨q,O▸mem_connectedComponent,rfl⟩);simpa only[hp,hq,g,qw] using hg
private lemma k5 :
  let uB:=qc 0;let sB:=qU (qe 1 1 0/qe 0 1 0);have h00:qe 0 1 0≠0:=by simp[qe,x6]
  have h10:qe 1 1 0≠0:=by simp[qe,x6]
  have a0:uB^4=-(1+0^4):=by simp[uB,qA]
  have J:sB^4=qe 1 1 0/qe 0 1 0:=qx (QW h10 h00)
  ∀(u s:ℂ) (hu:u^4=-(1+0^4)) (hs:s^4=qe 1 1 0/qe 0 1 0),QL (qw u 0 s hu h00 h10 hs) =
    QL (qw uB 0 sB a0 h00 h10 J):=by
 have h4:∀{x y:ℂ},y≠0→x^4=y^4→∃ a:Fin 4,x=I^a.val*y:=by
  intro x y hy hxy
  have hfac:(x/y-1)*(x/y-I)*(x/y+1)*(x/y+I)=0:=by
   calc
    _=((x/y)^2-1)*((x/y)^2-I^2):=by ring
    _=(x/y)^4-1:=by rw[I_sq];ring
    _=0:=by rw[J4,hxy,J5 (QU 4 hy),XR]
  have hI3:I^3=-I:=by rw[Z1,I_sq];ring
  rcases X0.mp hfac with h123|h4'
  ·
   rcases X0.mp h123 with h12|h3'
   ·
    rcases X0.mp h12 with h1'|h2'
    · exact⟨0,by simp[(J2 hy).mp (QZ.mp h1')]⟩
    · exact⟨1,by simp[(J2 hy).mp (QZ.mp h2')]⟩
   · exact⟨2,by simp[I_sq,(J2 hy).mp (XU h3')]⟩
  · exact⟨3,by simp[hI3,(J2 hy).mp (XU h4')]⟩
 have h00:qe 0 1 0≠0:=by simp[qe,x6]
 have h10:qe 1 1 0≠0:=by simp[qe,x6]
 have hstep:∀(k₀:Fin 4) (hk₀:k₀=1∨k₀=2) (u s:ℂ) (hu:u^4=-(1+0^4)) (hs:s^4=qe 1 1 0/qe 0 1 0),
   let eI:ℂ:=if k₀=1 then I else 1
   QL (qw u 0 s hu h00 h10 hs) =QL (qw (I*u) 0 (eI*s)
     (by rw[XV,Qn,XW,hu]) h00 h10
     (by rw[XV,show eI^4=1 by
        rcases hk₀ with rfl|rfl<;>simp[eI],
        XW,hs])):=by
  intro k₀ hk₀ u s hu hs
  have hl0:∀ k:Fin 4,qc k₀+1/4≠qc k:=fun k h=>by
   by_cases hkk:k=k₀
   · subst hkk;exfalso;exact(by norm_num:(1/4:ℂ)≠0) (add_left_cancel (h.trans (ZM _).symm))
   ·
    have hge:=qO hkk
    rw[show qc k-qc k₀=1/4 by linear_combination -h] at hge;norm_num at hge
  rcases kZ k₀ hk₀ with⟨uM,sM,a5,a4,a2⟩;rcases kE hl0 (fun k=>(x6 k).symm) with⟨γ,hγc,hγ0,hγ1,hav⟩
  rcases vd hγc hav (by rwa[hγ0]) (by rwa[hγ0]) with⟨u₁,s₁,hu₁,hs₁,hlift⟩;have D:u₁^4=-(1+0^4):=by simpa[hγ1] using hu₁
  have o:s₁^4=qe 1 1 0/qe 0 1 0:=by simpa[hγ1] using hs₁
  rcases h4 (fun h=>by simp[h] at D) (hu.trans D.symm) with⟨a,rfl⟩
  rcases h4 (qZ h00 h10 o) (hs.trans o.symm) with⟨b,rfl⟩;let a':Fin 4:=⟨(a.val+1) % 4,Nat.mod_lt _ (by omega)⟩;let b':Fin 4:=if k₀=1 then ⟨(b.val+1) % 4,Nat.mod_lt _ (by omega)⟩ else b
  have a3:I^a'.val=I^a.val*I:=by
   fin_cases a<;>simp[a',Z1]
  have hb':I^b'.val=I^b.val*(if k₀=1 then I else 1):=by
   rcases hk₀ with rfl|rfl
   · fin_cases b<;>simp[b',Z1]
   · simp[b',show(2:Fin 4)≠1 by omega]
  have hm:=kW a b a2 uM _ sM a5 _ _ a4 (I*uM) _ ((if k₀=1 then I else 1)*sM) _ _ _ _ rfl rfl
  exact(z5 rfl hγ1.symm rfl).trans ((hlift a b).symm.trans ((z5 rfl hγ0 rfl).trans (hm.trans ((z5 (by rw[a3];ring) hγ0.symm (by rw[hb'];ring)).trans ((hlift a' b').trans (z5 (by rw[a3];ring) hγ1 (by rw[hb'];ring)))))))
 have Y:∀(m:ℕ) (u s:ℂ) (hu:u^4=-(1+0^4)) (hs:s^4=qe 1 1 0/qe 0 1 0),QL (qw (I^m*u) 0 s
    (by
       rw[XV,←XY,XP _ 4,XY,Qn,XZ,
       XW,hu]) h00 h10 hs) =
    QL (qw u 0 s hu h00 h10 hs):=by
  intro m;induction m with
  | zero=>intros;simp[qw]
  | succ m ih =>
   intro u s hu hs
   have h2:=(hstep 2 (ZD rfl) (I^m*u) s
    (by
       rw[XV,←XY,XP _ 4,XY,Qn,XZ,
       XW,hu]) hs).symm
   exact(z5 (by rw[pow_succ'];ring) rfl (by simp[show(2:Fin 4)≠1 by omega])).trans (h2.trans (ih u s hu hs))
 have O:∀(m:ℕ) (u s:ℂ) (hu:u^4=-(1+0^4)) (hs:s^4=qe 1 1 0/qe 0 1 0),QL (qw (I^m*u) 0 (I^m*s)
    (by
       rw[XV,←XY,XP _ 4,XY,Qn,XZ,
       XW,hu]) h00 h10
    (by
       rw[XV,←XY,XP _ 4,XY,Qn,XZ,
       XW,hs])) =
    QL (qw u 0 s hu h00 h10 hs):=by
  intro m;induction m with
  | zero=>intros;simp[qw]
  | succ m ih =>
   intro u s hu hs
   have h1:=(hstep 1 (ZC rfl) (I^m*u) (I^m*s)
    (by
       rw[XV,←XY,XP _ 4,XY,Qn,XZ,
       XW,hu])
    (by
       rw[XV,←XY,XP _ 4,XY,Qn,XZ,
       XW,hs])).symm
   exact(z5 (by rw[pow_succ'];ring) rfl (by dsimp;rw[pow_succ'];ring)).trans (h1.trans (ih u s hu hs))
 dsimp only;intro u s hu hs;set uB:=qc 0;set sB:=qU (qe 1 1 0/qe 0 1 0);have a0:uB^4=-(1+0^4):=by simp[uB,qA]
 have J:sB^4=qe 1 1 0/qe 0 1 0:=qx (QW h10 h00);have hss:s^4=sB^4:=Eq.trans hs J.symm;rcases h4 (qZ h00 h10 J) hss with⟨b,rfl⟩
 have a1:(I^b.val*uB)^4=-(1+0^4):=by
  rw[XV,←XY,XP _ 4,XY,Qn,XZ,XW,a0]
 rcases h4 (QV (QU _ Qo) (x6 0)) (hu.trans a1.symm) with⟨a,ha⟩;subst ha;exact(Y a.val _ _ a1 hs).trans (O b.val uB sB a0 J)
private instance vq:ConnectedSpace C1:=by
 have h00:qe 0 1 0≠0:=by simp[qe,x6]
 have h10:qe 1 1 0≠0:=by simp[qe,x6]
 let O:C1:=qw (qc 0) 0 (qU (qe 1 1 0/qe 0 1 0))
  (by simp[qA]) h00 h10 (qx (QW h10 h00))
 have hgen:∀(u w s:ℂ) (hf:u^4+1^4+w^4=0) (hl0:qe 0 1 w≠0) (hl1:qe 1 1 w≠0) (hs:s^4=qe 1 1 w/qe 0 1 w),u≠0 →
   QL (C1.gen u 1 w s (ZC rfl) hf hl0 hl1 hs)=QL O:=by
  intro u w s hf hl0 hl1 hs D
  have hav:∀ k:Fin 4,w≠qc k:=fun k hk=>D (X1 (n:=4)
   (by rw[hk,qA] at hf;linear_combination hf))
  rcases kE hav (fun k=>(x6 k).symm) with⟨γ,hγc,hγ0,hγ1,o⟩
  rcases vd hγc o (u₀:=u) (s₀:=s) (by rw[hγ0];linear_combination hf)
   (by rwa[hγ0]) with⟨u₁,s₁,hu₁,hs₁,hlift⟩
  have h0:=hlift 0 0;have J:=k5 u₁ s₁ (by simpa[hγ1] using hu₁) (by simpa[hγ1] using hs₁);exact(Xa QL (xJ (by simp) rfl hγ0.symm (by simp))).trans (h0.trans ((z5 (by simp) hγ1 (by simp)).trans J))
 refine connectedSpace_iff_connectedComponent.mpr ⟨O,Set.eq_univ_of_forall fun p=>?_⟩
 show p∈QL O
 rw[←connectedComponent_eq_iff_mem];let P:=qr p;set z:ℂ:=((P.qQ/2:ℝ):ℂ)
 have hzb:z∈vM (0:ℂ) P.qQ:=by
  rw[Qh,Z6,norm_real,ZE (XS P.qn).le];linarith[P.qn]
 have hz0:z≠0:=ZG.mpr (ZW (XS P.qn))
 have hpz:QL p=QL (P.e.symm z):=by
  refine jh (γ:=fun t:ℝ=>P.e.symm ((t:ℂ)*z))
   (P.e.continuousOn_invFun.comp (by fun_prop) fun t ht=>?_) ?_ (by simp)
  ·
   rw[P.target,Qh,Z6,Zl,norm_real,ZE ht.1,norm_real,
    ZE (XS P.qn).le]
   nlinarith[ht.1,ht.2,P.qn]
  ·
   simp only[ofReal_zero,ZP]
   rw[←P.xR,P.e.left_inv P.xP]
 have hsp:=P.xI
 cases p with
 | gen u₀ v₀ w₀ s₀ hn hf₀ hl0₀ hl1₀ hs₀ =>
  rcases hn with rfl|⟨rfl,rfl⟩
  ·
   by_cases hu₀:u₀≠0
   · exact hgen u₀ w₀ s₀ hf₀ hl0₀ hl1₀ hs₀ hu₀
   ·
    push Not at hu₀;subst hu₀
    have hw₀:w₀≠0:=fun h=>by simp[h] at hf₀
    dsimp only at hsp;rw[Z9 rfl,Z9 hw₀] at hsp;rcases hsp.2.2 z hzb with⟨hf,hl0,hl1,hs,heq⟩;exact hpz.trans (heq▸hgen _ _ _ hf hl0 hl1 hs (by simpa using hz0))
  ·
   dsimp only at hsp;rw[Za zero_ne_one] at hsp
   rcases(hsp.2.2.1 z hzb).2.2.2.2 hz0 with⟨hf,hl0,hl1,hs,heq⟩;exact hpz.trans (heq▸hgen _ _ _ hf hl0 hl1 hs (QW (P.xD z hzb) hz0))
 | z7 s₀ hs₀ =>
  rcases(hsp.2.2.1 z hzb).2.2 hz0 with⟨hf,hl0,hl1,hs,heq⟩;exact hpz.trans (heq▸hgen _ _ _ hf hl0 hl1 hs hz0)
 | z8 t₁ ht₁ =>
  rcases(hsp.2.2.1 z hzb).2.2 hz0 with⟨hf,hl0,hl1,hs,heq⟩;exact hpz.trans (heq▸hgen _ _ _ hf hl0 hl1 hs hz0)
private def zs:Fin 5→ℕ:=![0,0,1,1,3]
private def qD:Fin 5→Fin 10:=![3,1,6,7,9]
private def ql (t:Fin 5) (p:C1) (z:ℂ):ℂ :=
 let P:=qr p
 match p with
 | .gen _ v₀ w₀ _ _ _ _ _ _ =>
  if v₀=1 then
   (if w₀≠0 then (1:ℂ) else -1)*P.F z (qD t)/P.f1 z^3
  else
   (match t with
    | 0=>P.f1 z
    | 1=>z
    | 2=>P.f1 z*P.f2 z
    | 3=>qe 0 z 1*P.f2 z
    | 4=>P.f1 z*(P.f2 z)⁻¹)/P.f1 z^3
 | .z7 _ _=>P.F z (qD t)/P.f1 z^3
 | .z8 _ _=>P.F z (qD t)/P.f1 z^3
private lemma xV (t:Fin 5) (p:C1) :
  Qw ℂ ∞ (ql t p) (vM 0 (q5.qQ p)):=by
 let P:=qr p;have hd:∀ z∈vM 0 P.qQ,P.f1 z^3≠0:=fun z hz=>QU 3 (P.xD z hz)
 cases p with
 | gen u₀ v₀ w₀ s₀ _ _ _ _ _ =>
  by_cases hv:v₀=1
  ·
   have hfn:ql t (.gen u₀ v₀ w₀ s₀ ‹_› ‹_› ‹_› ‹_› ‹_›)=fun z=>(if w₀≠0 then (1:ℂ) else -1)*P.F z (qD t)/P.f1 z^3:=funext fun z=>by dsimp only[ql];rw[Z9 hv]
   rw[hfn];exact(Xq.mul (P.kF (qD t))).div (P.zb.pow 3) hd
  ·
   have hfn:ql t (.gen u₀ v₀ w₀ s₀ ‹_› ‹_› ‹_› ‹_› ‹_›)=fun z=>(match t with|0=>P.f1 z|1=>z|2=>P.f1 z*P.f2 z|3=>qe 0 z 1*P.f2 z|4=>P.f1 z*(P.f2 z)⁻¹)/P.f1 z^3:=funext fun z=>by dsimp only[ql];rw[Za hv]
   rw[hfn]
   refine Qw.div ?_ (P.zb.pow 3) hd
   fin_cases t<;>dsimp only
   · exact P.zb
   · exact Xp
   · exact P.zb.mul P.jM
   · exact(Xq.sub (Xq.mul Xp)).mul P.jM
   · exact P.zb.mul (P.jM.inv P.jC)
 | z7 _ _=>exact(P.kF (qD t)).div (P.zb.pow 3) hd
 | z8 _ _=>exact(P.kF (qD t)).div (P.zb.pow 3) hd
private def zl (q:C1):Prop :=
 q4 q 1≠0∧q4 q 3≠0∧q4 q 5≠0
private lemma zJ (t:Fin 5) (p:C1) {z:ℂ} (hz:z∈vM 0 (q5.qQ p)) (hg:zl ((q5.q3 p).symm z)) :
  let q:=(q5.q3 p).symm z;let a3:ℂ→ℂ:=fun ζ=>q4 ((q5.q3 p).symm ζ) 3 /q4 ((q5.q3 p).symm ζ) 1
  ql t p z=(q4 q (qD t)/q4 q 1) *
   (vN a3 z/(q4 q 5/q4 q 1)^3):=by
 let P:=qr p
 have o:∀(g:ℂ→ℂ),(∀ᶠ ζ in vP z,q4 (P.e.symm ζ) 3/q4 (P.e.symm ζ) 1=g ζ) →vN (fun ζ=>q4 ((q5.q3 p).symm ζ) 3 /
    q4 ((q5.q3 p).symm ζ) 1) z=vN g z :=
  fun _ hev=>EventuallyEq.deriv_eq hev
 have hsp:=P.xI
 cases p with
 | gen u₀ v₀ w₀ s₀ hn hf₀ hl0₀ hl1₀ hs₀ =>
  rcases hn with rfl|⟨rfl,rfl⟩
  ·
   by_cases hw₀:w₀≠0
   ·
    dsimp only at hsp;rw[Z9 rfl,Z9 hw₀] at hsp
    rcases hsp.2.2 z hz with⟨hf,hl0,hl1,hs,heq⟩
    have hev:∀ᶠ ζ in vP z,q4 (P.e.symm ζ) 3/q4 (P.e.symm ζ) 1=u₀+ζ:=by
     filter_upwards[vL hz] with ζ hζ;rcases hsp.2.2 ζ hζ with⟨_,_,_,_,h'⟩;simp[h',q4]
    have hd1:vN (fun ζ=>u₀+ζ) z=1:=by simpa only[id_eq] using((Xo z).const_add u₀).deriv
    have hrat:P.F z (qD t) =
      q4 (P.e.symm z) (qD t)/q4 (P.e.symm z) 1:=by
     rcases P.xz z hz with⟨c,hc,hce⟩;have h1:P.F z 1=1:=P.F1 z hz (by simp[q4]);simp only[hce,vU,Xc,h1,XX,XB _ hc]
    have hw:q4 (P.e.symm z) 5/q4 (P.e.symm z) 1 =
      P.f1 z:=by simp[heq,q4]
    dsimp only[ql];rw[Z9 rfl,Z9 hw₀,XW,o _ hev,hd1];change P.F z (qD t)/P.f1 z^3=q4 (P.e.symm z) (qD t)/q4 (P.e.symm z) 1*(1/(q4 (P.e.symm z) 5/q4 (P.e.symm z) 1)^3);rw[hw,hrat];ring
   ·
    push Not at hw₀;subst hw₀
    dsimp only at hsp;rw[Z9 rfl,Za (XT.mpr rfl)] at hsp;rcases hsp.2.2.1 z hz with⟨hf,hl0,hl1,hs,heq⟩
    have hz0:z≠0:=by
     have h5:=hg.2.2;change q4 (P.e.symm z) 5≠0 at h5;simpa[heq,q4] using h5
    have hev:∀ᶠ ζ in vP z,q4 (P.e.symm ζ) 3/q4 (P.e.symm ζ) 1=P.f1 ζ:=by
     filter_upwards[vL hz] with ζ hζ;rcases hsp.2.2.1 ζ hζ with⟨_,_,_,_,h'⟩;simp[h',q4]
    have O:(fun ζ=>P.f1 ζ^4+ζ^4)=ᶠ[vP z] fun _=>(-1:ℂ):=by
     filter_upwards[vL hz] with ζ hζ;rcases hsp.2.2.1 ζ hζ with⟨a2,_,_,_,_⟩;linear_combination a2
    have J:Qz P.f1 (vN P.f1 z) z :=
     ((P.zb.differentiableOn (by simp)).differentiableAt
      (vL hz)).hasDerivAt
    have hrel:4*P.f1 z^3*vN P.f1 z+4*z^3=0:=by
     have hd:Qz (fun ζ=>P.f1 ζ^4+ζ^4) _ z:=(J.pow 4).add ((Xo z).pow 4);have h0:=hd.deriv.symm.trans (O.deriv_eq.trans (deriv_const z (-1:ℂ)));simpa[show(4:ℕ)-1=3 from rfl,XQ] using h0
    have hdw:vN P.f1 z/z^3=-(1/P.f1 z^3):=by
     have hf3:P.f1 z^3≠0:=QU 3 (P.xD z hz);have hz3:z^3≠0:=QU 3 hz0;have Y:P.f1 z≠0:=P.xD z hz;field_simp[hz0,Y];linear_combination (1/4:ℂ)*hrel
    have hw:q4 (P.e.symm z) 5/q4 (P.e.symm z) 1=z:=by simp[heq,q4]
    have hrat:P.F z (qD t) =
      q4 (P.e.symm z) (qD t)/q4 (P.e.symm z) 1:=by
     rcases P.xz z hz with⟨c,hc,hce⟩;have h1:P.F z 1=1:=P.F1 z hz (by simp[q4]);simp only[hce,vU,Xc,h1,XX,XB _ hc]
    dsimp only[ql];rw[Z9 rfl,Za (XT.mpr rfl),o _ hev];change -1*P.F z (qD t)/P.f1 z^3 =q4 (P.e.symm z) (qD t)/q4 (P.e.symm z) 1 *(vN P.f1 z/(q4 (P.e.symm z) 5/q4 (P.e.symm z) 1)^3);rw[hw,hdw,hrat];ring
  ·
   dsimp only at hsp;rw[Za zero_ne_one] at hsp
   have hz0:z≠0:=fun h0=>hg.1 (by
    have a0:q4 (P.e.symm z) 1=q4 (P.e.symm 0) 1:=by rw[h0]
    have h0p:P.e.symm 0=.gen u₀ 0 1 s₀ (ZD ⟨rfl,rfl⟩) hf₀ hl0₀ hl1₀ hs₀:=(Xa P.e.symm P.xR.symm).trans (P.e.left_inv P.xP);change q4 (P.e.symm z) 1=0;rw[a0,h0p];simp[q4])
   rcases(hsp.2.2.1 z hz).2.2.2.2 hz0 with⟨hf,hl0,hl1,hs,heq⟩
   have hev:∀ᶠ ζ in vP z,
     q4 (P.e.symm ζ) 3/q4 (P.e.symm ζ) 1=P.f1 ζ/ζ:=by
    filter_upwards[vL hz,X7 hz0] with ζ hζ D;rcases(hsp.2.2.1 ζ hζ).2.2.2.2 D with⟨_,_,_,_,h'⟩;simp[h',q4]
   have O:(fun ζ=>P.f1 ζ^4+ζ^4)=ᶠ[vP z] fun _=>(-1:ℂ):=by
    filter_upwards[vL hz] with ζ hζ;linear_combination (hsp.2.2.1 ζ hζ).2.2.1
   have J:Qz P.f1 (vN P.f1 z) z :=
    ((P.zb.differentiableOn (by simp)).differentiableAt
     (vL hz)).hasDerivAt
   have hrel:4*P.f1 z^3*vN P.f1 z+4*z^3=0:=by
    have hd:Qz (fun ζ=>P.f1 ζ^4+ζ^4) _ z:=(J.pow 4).add ((Xo z).pow 4);have h0:=hd.deriv.symm.trans (O.deriv_eq.trans (deriv_const z (-1:ℂ)));simpa[show(4:ℕ)-1=3 from rfl,XQ] using h0
   have a1:vN (fun ζ=>P.f1 ζ/ζ) z =
     (vN P.f1 z*z-P.f1 z)/z^2:=by
    have hd:Qz (fun ζ=>P.f1 ζ/ζ) ((vN P.f1 z*z-P.f1 z*1)/z^2) z:=J.div (Xo z) hz0;simpa only[XX] using hd.deriv
   have hf3:P.f1 z^3≠0:=QU 3 (P.xD z hz)
   have hnum:P.f1 z^3*(vN P.f1 z*z-P.f1 z)=1:=by
    linear_combination (1/4:ℂ)*z*hrel-(hsp.2.2.1 z hz).2.2.1
   have hdw:vN (fun ζ=>P.f1 ζ/ζ) z/(z⁻¹)^3=z/P.f1 z^3:=by
    rw[a1,inv_pow,div_inv_eq_mul,XD,div_eq_div_iff (QU 2 hz0) hf3];linear_combination z^3*hnum
   have hw:q4 (P.e.symm z) 5/q4 (P.e.symm z) 1=z⁻¹:=by simp[heq,q4]
   dsimp only[ql];rw[Za zero_ne_one,o _ hev];change _/P.f1 z^3=q4 (P.e.symm z) (qD t)/q4 (P.e.symm z) 1 *(vN (fun ζ=>P.f1 ζ/ζ) z/(q4 (P.e.symm z) 5/q4 (P.e.symm z) 1)^3)
   rw[hw,hdw,heq]
   fin_cases t<;>dsimp[qD,q4,qe]<;>field_simp[hz0,hf3,P.xD z hz]<;>ring
 | z7 s₀ hs₀ =>
  have hz0:z≠0:=fun h0=>hg.2.1 (by
   have h0p:=(Xa P.e.symm P.xR.symm).trans (P.e.left_inv P.xP);change q4 (P.e.symm z) 3=0;rw[h0,h0p];simp[q4])
  rcases(hsp.2.2.1 z hz).2.2 hz0 with⟨hf,hl0,hl1,hs,heq⟩
  have hev:∀ᶠ ζ in vP z,q4 (P.e.symm ζ) 3/q4 (P.e.symm ζ) 1=ζ:=by
   filter_upwards[vL hz,X7 hz0] with ζ hζ D;rcases(hsp.2.2.1 ζ hζ).2.2 D with⟨_,_,_,_,h'⟩;simp[h',q4]
  have hrat:P.F z (qD t) =
    q4 (P.e.symm z) (qD t)/q4 (P.e.symm z) 1:=by
   rcases P.xz z hz with⟨c,hc,hce⟩;simp only[hce,vU,Xc,P.F1 z hz (by simp[q4]),XX,XB _ hc]
  have hw:q4 (P.e.symm z) 5/q4 (P.e.symm z) 1=P.f1 z:=by simp[heq,q4]
  have hd1:vN (fun ζ:ℂ=>ζ) z=1:=(Xo z).deriv;dsimp only[ql];rw[o _ hev,hd1];change P.F z (qD t)/P.f1 z^3 =q4 (P.e.symm z) (qD t)/q4 (P.e.symm z) 1 *(1/(q4 (P.e.symm z) 5/q4 (P.e.symm z) 1)^3);rw[hw,hrat];ring
 | z8 t₁ ht₁ =>
  have hz0:z≠0:=fun h0=>hg.2.1 (by
   have h0p:=(Xa P.e.symm P.xR.symm).trans (P.e.left_inv P.xP);change q4 (P.e.symm z) 3=0;rw[h0,h0p];simp[q4])
  rcases(hsp.2.2.1 z hz).2.2 hz0 with⟨hf,hl0,hl1,hs,heq⟩
  have hev:∀ᶠ ζ in vP z,q4 (P.e.symm ζ) 3/q4 (P.e.symm ζ) 1=ζ:=by
   filter_upwards[vL hz,X7 hz0] with ζ hζ D;rcases(hsp.2.2.1 ζ hζ).2.2 D with⟨_,_,_,_,h'⟩;simp[h',q4]
  have hrat:P.F z (qD t) =
    q4 (P.e.symm z) (qD t)/q4 (P.e.symm z) 1:=by
   rcases P.xz z hz with⟨c,hc,hce⟩;simp only[hce,vU,Xc,P.F1 z hz (by simp[q4]),XX,XB _ hc]
  have hw:q4 (P.e.symm z) 5/q4 (P.e.symm z) 1=P.f1 z:=by simp[heq,q4]
  have hd1:vN (fun ζ:ℂ=>ζ) z=1:=(Xo z).deriv;dsimp only[ql];rw[o _ hev,hd1];change P.F z (qD t)/P.f1 z^3 =q4 (P.e.symm z) (qD t)/q4 (P.e.symm z) 1 *(1/(q4 (P.e.symm z) 5/q4 (P.e.symm z) 1)^3);rw[hw,hrat];ring
private lemma kl (p:C1) {z:ℂ}(hz:z∈vM 0 (q5.qQ p)) :∀ ε>(0:ℝ),∃ ζ∈vM (0:ℂ) (q5.qQ p),
   dist ζ z<ε∧zl ((q5.q3 p).symm ζ):=by
 intro ε hε;rcases isOpen_iff.mp Qg z hz with⟨δ,hδp,hδ⟩;set ρ:ℝ:=min ε δ/2;have hρp:0<ρ:=XS (ZS hε hδp)
 by_cases hg:zl ((q5.q3 p).symm z)
 · exact⟨z,hz,by simpa using hε,hg⟩
 ·
  let P:=qr p;have hsp:=P.xI
  have hmk:∀ J:ℂ,dist J z<min ε δ→J≠0 →zl ((q5.q3 p).symm J) →∃ ζ∈vM (0:ℂ) (q5.qQ p),
     dist ζ z<ε∧zl ((q5.q3 p).symm ζ):=fun J hd _ a0 =>
   ⟨J,hδ (Z2 hd (XF _ _)),Z2 hd (XE _ _),a0⟩
  let o:ℂ:=if z+(ρ:ℂ)=0 then z+((ρ/2:ℝ):ℂ) else z+(ρ:ℂ)
  have hcd:dist o z<min ε δ:=by
   have hlt1:ρ<min ε δ:=ZT (ZS hε hδp);have hlt2:ρ/2<ρ:=ZT hρp;dsimp only[o];split_ifs <;>simp only[dist_self_add_left,norm_real,ZE hρp.le,ZE (XS hρp).le]<;>linarith
  have hcb:o∈vM (0:ℂ) P.qQ:=hδ (Z2 hcd (XF _ _))
  have hc0:o≠0:=by
   dsimp only[o];split_ifs with h
   ·
    intro h2
    have:((ρ/2:ℝ):ℂ)=(ρ:ℂ):=by linear_combination h2-h
    have:=Xa Complex.re this;simp at this;linarith
   · exact h
  cases p with
  | gen u₀ v₀ w₀ s₀ hn _ _ _ _ =>
   rcases hn with rfl|⟨rfl,rfl⟩
   ·
    by_cases hw₀:w₀≠0
    ·
     dsimp only at hsp;rw[Z9 rfl,Z9 hw₀] at hsp
     let c':ℂ:=if u₀+(z+(ρ:ℂ))=0 then z+((ρ/2:ℝ):ℂ) else z+(ρ:ℂ)
     have O:dist c' z<min ε δ:=by
      have hlt1:ρ<min ε δ:=ZT (ZS hε hδp);have hlt2:ρ/2<ρ:=ZT hρp;dsimp only[c'];split_ifs <;>simp only[dist_self_add_left,norm_real,ZE hρp.le,ZE (XS hρp).le]<;>linarith
     have D:c'∈vM (0:ℂ) P.qQ :=
      hδ (Z2 O (XF _ _))
     have Y:u₀+c'≠0:=by
      dsimp only[c'];split_ifs with h
      ·
       intro h2
       have:=Xa Complex.re (show((ρ/2:ℝ):ℂ)=(ρ:ℂ) by
        linear_combination h2-h)
       simp at this;linarith
      · exact h
     rcases hsp.2.2 c' D with⟨_,_,_,_,heq⟩
     exact⟨c',D,Z2 O (XE _ _),by
      change zl (P.e.symm c');rw[heq]
      exact⟨by simp[q4],by
       simpa[q4] using Y,
       by simpa[q4] using P.xD c' D⟩⟩
    ·
     push Not at hw₀;subst hw₀
     dsimp only at hsp;rw[Z9 rfl,Za (XT.mpr rfl)] at hsp;rcases hsp.2.2.1 o hcb with⟨_,_,_,_,heq⟩
     exact hmk o hcd hc0 (by
      change zl (P.e.symm o);rw[heq]
      exact⟨by simp[q4],by
       simpa[q4] using P.xD o hcb,
       by simpa[q4] using hc0⟩)
   ·
    dsimp only at hsp;rw[Za zero_ne_one] at hsp
    rcases(hsp.2.2.1 o hcb).2.2.2.2 hc0 with⟨_,_,_,_,heq⟩
    exact hmk o hcd hc0 (by
     change zl (P.e.symm o);rw[heq]
     exact⟨by
      simp[q4],
      by simpa[q4] using QW (P.xD o hcb) hc0,
      by simpa[q4] using Zk hc0⟩)
  | z7 _ _ =>
   rcases(hsp.2.2.1 o hcb).2.2 hc0 with⟨_,_,_,_,heq⟩
   exact hmk o hcd hc0 (by
    change zl (P.e.symm o);rw[heq]
    exact⟨by simp[q4],by
     simpa[q4] using hc0,
     by simpa[q4] using P.xD o hcb⟩)
  | z8 _ _ =>
   rcases(hsp.2.2.1 o hcb).2.2 hc0 with⟨_,_,_,_,heq⟩
   exact hmk o hcd hc0 (by
    change zl (P.e.symm o);rw[heq]
    exact⟨by simp[q4],by
     simpa[q4] using hc0,
     by simpa[q4] using P.xD o hcb⟩)
private lemma kB (q:C1) {w:ℂ}(hw:w∈vM 0 (q5.qQ q)) (h1:q4 ((q5.q3 q).symm w) 1≠0) :Qq ℂ (fun ζ=>q4 ((q5.q3 q).symm ζ) 3 /
   q4 ((q5.q3 q).symm ζ) 1) w:=by
 let Q:=qr q
 have o:Q.F w 1≠0:=by
  rcases Q.xz w hw with⟨c,_,hce⟩;intro h0;apply h1;change q4 (Q.e.symm w) 1=0;rw[hce];simp[h0]
 have hcd:∀ i,Qq ℂ (fun ζ=>Q.F ζ i) w:=fun i =>
  ((Q.kF i).differentiableOn (by simp)).differentiableAt (vL hw)
 have hdv:Qq ℂ (fun ζ=>Q.F ζ 3/Q.F ζ 1) w:=((hcd 3).hasDerivAt.div (hcd 1).hasDerivAt o).differentiableAt
 exact hdv.congr_of_eventuallyEq (by
 filter_upwards[vL hw] with ζ hζ;rcases Q.xz ζ hζ with⟨c,hc,hce⟩
 show q4 (Q.e.symm ζ) 3/q4 (Q.e.symm ζ) 1=Q.F ζ 3/Q.F ζ 1
 simp only[hce,vU,Xc,mul_div_mul_left _ _ hc])
private def x8 (t:Fin 5):qm q5 1 where
 coeff:=ql t
 zo p:=(xV t p).differentiableOn (by simp)
 xM p q z hz hzq:=by
  let S:=(q5.q3 p).target∩(q5.q3 p).symm ⁻¹' (q5.q3 q).source;have hSo:QN S:=(q5.q3 p).continuousOn_invFun.isOpen_inter_preimage (q5.q3 p).open_target (q5.q3 q).open_source;have hzS:z∈S:=⟨(q5.qd p).symm▸hz,hzq⟩;let φ:=q5.q3 q∘(q5.q3 p).symm;have o:Qw ℂ ∞ φ S:=q5.zA p q
  have hgen_eq:∀ ζ∈S,zl ((q5.q3 p).symm ζ) →
    ql t p ζ=ql t q (φ ζ)*vN φ ζ^1:=fun ζ hζ hg=>by
   have hζb:ζ∈vM 0 (q5.qQ p):=q5.qd p▸hζ.1
   have hwb:φ ζ∈vM 0 (q5.qQ q) :=
    q5.qd q▸(q5.q3 q).map_source hζ.2
   have hsym:(q5.q3 q).symm (φ ζ)=(q5.q3 p).symm ζ :=
    (q5.q3 q).left_inv hζ.2
   rw[zJ t p hζb hg,zJ t q hwb (hsym▸hg),hsym,Z0];let uQ:=fun w=>q4 ((q5.q3 q).symm w) 3 /q4 ((q5.q3 q).symm w) 1
   have hev:(fun ξ=>q4 ((q5.q3 p).symm ξ) 3 /
     q4 ((q5.q3 p).symm ξ) 1)=ᶠ[vP ζ] (uQ∘φ):=by
    filter_upwards[hSo.mem_nhds hζ] with ξ hξ;simp only[uQ,φ,QR,(q5.q3 q).left_inv hξ.2]
   have hdφ:Qq ℂ φ ζ :=
    (o.differentiableOn (by simp)).differentiableAt (hSo.mem_nhds hζ)
   rw[hev.deriv_eq,deriv_comp ζ (kB q hwb (hsym▸hg.1)) hdφ];ring
  have hlhs:Qu (ql t p) z :=
   (xV t p).continuousOn.continuousAt (vL hz)
  have hrhs:Qu (fun ζ=>ql t q (φ ζ)*vN φ ζ^1) z:=by
   have D:Qu φ z:=o.continuousOn.continuousAt (hSo.mem_nhds hzS)
   have hzb:φ z∈vM 0 (q5.qQ q) :=
    q5.qd q▸(q5.q3 q).map_source hzq
   have h1:Qu (fun ζ=>ql t q (φ ζ)) z :=
    ((xV t q).continuousOn.continuousAt (vL hzb)).comp D
   have h2:Qu (vN φ) z :=
    (((o.differentiableOn (by simp)).analyticOnNhd hSo) z hzS).deriv.continuousAt
   exact h1.mul (h2.pow 1)
  by_contra hne
  have hd:0<‖ql t p z-ql t q (φ z)*vN φ z^1‖ :=
   X2.mpr (QY.mpr hne)
  rcases Ql.mp (X9 (hSo.mem_nhds hzS) ((hlhs.sub hrhs).tendsto.eventually (Qf _ (XS hd)))) with
   ⟨ε,hεp,hε⟩
  rcases kl p hz ε hεp with⟨ζ,_,hζd,hζg⟩;rcases hε hζd with⟨hζS,hζb⟩
  have hlt:‖(ql t p ζ-ql t q (φ ζ)*vN φ ζ^1) - (ql t p z-ql t q (φ z)*vN φ z^1)‖ <
    ‖ql t p z-ql t q (φ z)*vN φ z^1‖/2:=by
   change dist _ _<_ at hζb;rwa[X6] at hζb
  rw[hgen_eq ζ hζS hζg,XR,ZL,Zo] at hlt;linarith
private lemma xE (t:Fin 5):qs (x8 t) (zs t):=by
 intro p q z hz hzq;let S:=(q5.q3 p).target ∩(q5.q3 p).symm ⁻¹' (qu ⁻¹' (q5.q3 q).source);have hSo:QN S:=(q5.q3 p).continuousOn_invFun.isOpen_inter_preimage (q5.q3 p).open_target ((q5.q3 q).open_source.preimage jL);have hzS:z∈S:=⟨(q5.qd p).symm▸hz,hzq⟩;let ψ:=q5.q3 q∘qu∘(q5.q3 p).symm;have hψc:Qw ℂ ∞ ψ S:=q5.je p q
 have hwt:I^(zr (qD t)).val=I^(zs t % 4):=by
  fin_cases t<;>rfl
 have hgen_eq:∀ ζ∈S,zl ((q5.q3 p).symm ζ) →ql t q (ψ ζ)*vN ψ ζ^1 =
    I^(zs t % 4)*ql t p ζ:=fun ζ hζ hg=>by
  have hζb:ζ∈vM 0 (q5.qQ p):=q5.qd p▸hζ.1
  have hwb:ψ ζ∈vM 0 (q5.qQ q) :=
   q5.qd q▸(q5.q3 q).map_source hζ.2
  have hsym:(q5.q3 q).symm (ψ ζ)=qu ((q5.q3 p).symm ζ) :=
   (q5.q3 q).left_inv hζ.2
  have hga:zl (qu ((q5.q3 p).symm ζ)) :=
   ⟨by
    rw[xl];simpa[zr] using hg.1,
    by rw[xl];simpa[zr] using hg.2.1,
    by rw[xl];simpa[zr] using hg.2.2⟩
  rw[zJ t q hwb (hsym▸hga),zJ t p hζb hg,hsym,Z0];let uQ:=fun w=>q4 ((q5.q3 q).symm w) 3/q4 ((q5.q3 q).symm w) 1
  have hev:(fun ξ=>q4 ((q5.q3 p).symm ξ) 3 /
    q4 ((q5.q3 p).symm ξ) 1)=ᶠ[vP ζ] (uQ∘ψ):=by
   filter_upwards[hSo.mem_nhds hζ] with ξ hξ;simp only[uQ,ψ,QR,(q5.q3 q).left_inv hξ.2,xl,show(zr 3).val=0 from rfl,show(zr 1).val=0 from rfl,pow_zero,XW]
  have hdψ:Qq ℂ ψ ζ :=
   (hψc.differentiableOn (by simp)).differentiableAt (hSo.mem_nhds hζ)
  rw[hev.deriv_eq,deriv_comp ζ (kB q hwb (hsym▸hga.1)) hdψ,xl,xl,xl,hwt,show(zr 1).val=0 from rfl,show(zr 5).val=0 from rfl,pow_zero,XW];ring
 have hzb:ψ z∈vM 0 (q5.qQ q) :=
  q5.qd q▸(q5.q3 q).map_source hzq
 have hlhs:Qu (fun ζ=>ql t q (ψ ζ)*vN ψ ζ^1) z :=
  (((xV t q).continuousOn.continuousAt (vL hzb)).comp (hψc.continuousOn.continuousAt (hSo.mem_nhds hzS))).mul
   (((((hψc.differentiableOn (by simp)).analyticOnNhd hSo) z hzS).deriv.continuousAt).pow 1)
 have hrhs:Qu (fun ζ=>I^(zs t % 4)*ql t p ζ) z :=
  Xt.mul ((xV t p).continuousOn.continuousAt (vL hz))
 by_contra hne;have hd:=X2.mpr (QY.mpr hne)
 rcases Ql.mp (X9 (hSo.mem_nhds hzS) ((hlhs.sub hrhs).tendsto.eventually (Qf _ (XS hd)))) with
  ⟨ε,hεp,hε⟩
 rcases kl p hz ε hεp with⟨ζ,_,hζd,hζg⟩;rcases hε hζd with⟨hζS,hζb⟩
 have hlt:‖(ql t q (ψ ζ)*vN ψ ζ^1 - I^(zs t % 4)*ql t p ζ) - (ql t q (ψ z)*vN ψ z^1 - I^(zs t % 4)*ql t p z)‖ < ‖ql t q (ψ z)*vN ψ z^1 -
   I^(zs t % 4)*ql t p z‖/2:=by
  change dist _ _<_ at hζb;rwa[X6] at hζb
 rw[hgen_eq ζ hζS hζg,XR,ZL,Zo] at hlt;change 0<‖ql t q (ψ z)*vN ψ z^1-I^(zs t % 4)*ql t p z‖ at hd;linarith
private lemma k8 (p:C1) :
  ∃ om:qm q5 1,qs om 0∧om.coeff p 0≠0:=by
 let P:=qr p;have h0b:(0:ℂ)∈vM 0 P.qQ:=Qe P.qn;have hf3:P.f1 0^3≠0:=QU 3 (P.xD 0 h0b);have h0p:P.e.symm 0=p:=by rw[←P.xR,P.e.left_inv P.xP]
 have hF1:q4 p 1=1→P.F 0 1≠0:=fun h1=>by rw[P.F1 0 h0b h1];exact QX
 cases p with
 | gen u₀ v₀ w₀ s₀ hn _ _ _ _ =>
  rcases hn with rfl|⟨rfl,rfl⟩
  ·
   refine⟨x8 1,xE 1,?_⟩
   dsimp only[x8,ql,qD];rw[Z9 rfl]
   refine QW (QV (by split_ifs<;>norm_num) (hF1 (by simp[q4]))) hf3
  ·
   refine⟨x8 0,xE 0,?_⟩
   dsimp only[x8,ql];rw[Za zero_ne_one];exact QW (P.xD 0 h0b) hf3
 | z7 _ _ =>
  exact⟨x8 1,xE 1,QW (hF1 (by simp[q4])) hf3⟩
 | z8 _ _ =>
  exact⟨x8 1,xE 1,QW (hF1 (by simp[q4])) hf3⟩
private lemma z6 (p:C1) :(∃ om:qm q5 1,qs om 1∧om.coeff p 0≠0) ∨
  (∃ om:qm q5 1,qs om 3∧om.coeff p 0≠0):=by
 let P:=qr p;have h0b:(0:ℂ)∈vM 0 P.qQ:=Qe P.qn;have hf3:P.f1 0^3≠0:=QU 3 (P.xD 0 h0b);have h0p:P.e.symm 0=p:=by rw[←P.xR,P.e.left_inv P.xP]
 have o:∀ i,q4 p i≠0→P.F 0 i≠0:=fun i hi h0=>by
  rcases P.xz 0 h0b with⟨c,_,hce⟩;rw[h0p] at hce;exact hi (by simpa[h0] using Xb hce i)
 cases p with
 | gen u₀ v₀ w₀ s₀ hn _ hl0₀ hl1₀ hs₀ =>
  have hsne:=qZ hl0₀ hl1₀ hs₀;left;refine⟨x8 3,xE 3,?_⟩
  rcases hn with rfl|⟨rfl,rfl⟩
  ·
   dsimp only[x8,ql,qD];rw[Z9 rfl]
   exact QW (QV (by split_ifs<;>norm_num)
    (o 7 (by simpa[q4] using QV hl0₀ hsne))) hf3
  ·
   dsimp only[x8,ql];rw[Za zero_ne_one]
   exact QW (QV (by simp[qe]) (P.jC 0 h0b)) hf3
 | z7 s₀ hs₀ =>
  have hsne:s₀≠0:=fun h=>kh (by rw[←hs₀,h];norm_num);left;exact⟨x8 2,xE 2,QW (o 6 (by simpa[q4] using hsne)) hf3⟩
 | z8 t₁ ht₁ =>
  have htne:t₁≠0:=fun h=>jZ (by rw[←ht₁,h];norm_num);right;exact⟨x8 4,xE 4,QW (o 9 (by simpa[q4] using htne)) hf3⟩
private lemma xw {d:ℕ}(om:qm q5 1) {χ:ℕ} (D:qs om χ) {p:C1}(hp:om.coeff p 0≠0) :
  ∃ σ:qm q5 d,qs σ ((d*χ) % 4)∧σ.coeff p 0≠0:=by
 induction d with
 | zero=>exact⟨qm.one q5,by simpa using zw q5,QX⟩
 | succ d ih =>
  rcases ih with⟨σ,hσ,o⟩;let τ:qm q5 (d+1):=σ.mul om
  have O:qs τ ((d*χ+χ) % 4):=by
   intro q1 q2 z hz hzq;simpa only[Nat.mod_add_mod,Nat.mod_mod] using xr hσ D q1 q2 z hz hzq
  have J:(d+1)*χ=d*χ+χ:=Nat.succ_mul d χ;exact⟨τ,J.symm▸O,QV o hp⟩
private lemma kp (p q:C1) {z:ℂ}(hz:z∈vM 0 (q5.qQ p)) (hzq:(q5.q3 p).symm z∈(q5.q3 q).source) :
  vN (q5.q3 q∘(q5.q3 p).symm) z≠0:=by
 set φ:=q5.q3 q∘(q5.q3 p).symm;set ψ:=q5.q3 p∘(q5.q3 q).symm
 have hSo:QN ((q5.q3 p).target∩(q5.q3 p).symm ⁻¹' (q5.q3 q).source) :=
  (q5.q3 p).continuousOn_invFun.isOpen_inter_preimage (q5.q3 p).open_target (q5.q3 q).open_source
 have hzS:z∈(q5.q3 p).target∩(q5.q3 p).symm ⁻¹' (q5.q3 q).source :=
  ⟨(q5.qd p).symm▸hz,hzq⟩
 have o:QN ((q5.q3 q).target∩(q5.q3 q).symm ⁻¹' (q5.q3 p).source) :=
  (q5.q3 q).continuousOn_invFun.isOpen_inter_preimage (q5.q3 q).open_target (q5.q3 p).open_source
 have D:φ z∈(q5.q3 q).target∩(q5.q3 q).symm ⁻¹' (q5.q3 p).source :=
  ⟨(q5.q3 q).map_source hzq,by
   show(q5.q3 q).symm (q5.q3 q ((q5.q3 p).symm z))∈(q5.q3 p).source
   rw[(q5.q3 q).left_inv hzq];exact(q5.q3 p).map_target ((q5.qd p).symm▸hz)⟩
 have hdφ:Qq ℂ φ z :=
  ((q5.zA p q).differentiableOn (by simp)).differentiableAt (hSo.mem_nhds hzS)
 have hdψ:Qq ℂ ψ (φ z) :=
  ((q5.zA q p).differentiableOn (by simp)).differentiableAt (o.mem_nhds D)
 have hid:ψ∘φ=ᶠ[vP z] id:=by
  filter_upwards[hSo.mem_nhds hzS] with ζ hζ;simp only[ψ,φ,QR,(q5.q3 q).left_inv hζ.2,(q5.q3 p).right_inv hζ.1,id_eq]
 have h1:=(deriv_comp z hdψ hdφ).symm.trans (hid.deriv_eq.trans (deriv_id z));exact Z7 (h1▸QX)
private lemma xp {d:ℕ}(σ τ:qm q5 d) (p:C1) {z:ℂ} (hz:z∈vM 0 (q5.qQ p)) :
  let q:=(q5.q3 p).symm z
  σ.coeff q 0/τ.coeff q 0=σ.coeff p z/τ.coeff p z:=by
 set q:=(q5.q3 p).symm z;have hzq:q∈(q5.q3 q).source:=q5.qp q;have h0:q5.q3 q q=0:=q5.qv q
 have hd:vN (q5.q3 q∘(q5.q3 p).symm) z^d≠0 :=
  QU d (kp p q hz hzq)
 rw[σ.xM p q z hz hzq,τ.xM p q z hz hzq,h0,mul_div_mul_right _ _ hd]
private lemma jm {d:ℕ}(σ τ:qm q5 d) {K:Set C1} (o:QM K) (hne:∀ p∈K,τ.coeff p 0≠0) :
  ∃ M:ℝ,0≤M∧∀ p∈K,‖σ.coeff p 0/τ.coeff p 0‖≤M:=by
 have hcont:Qt (fun p:C1=>‖σ.coeff p 0/τ.coeff p 0‖) K:=fun p hp=>by
  have h0b:(0:ℂ)∈vM 0 (q5.qQ p):=Qe (q5.qn p)
  have hca:Qu (q5.q3 p) p :=
   (q5.q3 p).continuousOn_toFun.continuousAt ((q5.q3 p).open_source.mem_nhds (q5.qp p))
  have hsc:Qu (fun q=>σ.coeff p (q5.q3 p q)) p :=
   ((σ.zo p).continuousOn.continuousAt
    (vL (by rw[q5.qv p];exact h0b))).comp hca
  have htc:Qu (fun q=>τ.coeff p (q5.q3 p q)) p :=
   ((τ.zo p).continuousOn.continuousAt
    (vL (by rw[q5.qv p];exact h0b))).comp hca
  have hdiv:Qu (fun q=>σ.coeff q 0/τ.coeff q 0) p :=
   (Qu.div hsc htc (by rw[q5.qv p];exact hne p hp)).congr (by
    filter_upwards[(q5.q3 p).open_source.mem_nhds (q5.qp p)] with q hq
    have J:q5.q3 p q∈vM 0 (q5.qQ p) :=
     q5.qd p▸(q5.q3 p).map_source hq
    show σ.coeff p (q5.q3 p q)/τ.coeff p (q5.q3 p q)=σ.coeff q 0/τ.coeff q 0
    simpa only[(q5.q3 p).left_inv hq] using(xp σ τ p J).symm)
  exact hdiv.norm.continuousWithinAt
 rcases K.eq_empty_or_nonempty with rfl|hKne
 · exact⟨0,le_rfl,fun _ h=>absurd h (Set.notMem_empty _)⟩
 ·
  rcases o.isCompact.exists_isMaxOn hKne hcont with⟨p₀,D,hmax⟩
  exact⟨‖σ.coeff p₀ 0/τ.coeff p₀ 0‖,X3 _,fun p hp=>hmax hp⟩
private lemma ka {p:C1}(hu:q4 p 0≠0):(x8 2).coeff p 0≠0:=by
 let P:=qr p;have h0b:(0:ℂ)∈vM 0 P.qQ:=Qe P.qn;have hf3:P.f1 0^3≠0:=QU 3 (P.xD 0 h0b);have h0p:P.e.symm 0=p:=by rw[←P.xR,P.e.left_inv P.xP]
 cases p with
 | gen u₀ v₀ w₀ s₀ hn _ hl0₀ hl1₀ hs₀ =>
  have hsne:=qZ hl0₀ hl1₀ hs₀;have hu₀:u₀≠0:=fun h=>hu (by simp[q4,h]);rcases hn with rfl|⟨rfl,rfl⟩
  ·
   have hF6:P.F 0 6≠0:=fun h0=>by
    rcases P.xz 0 h0b with⟨c,_,hce⟩;rw[h0p] at hce;exact QV hu₀ hsne (by simpa[q4,h0] using Xb hce 6)
   dsimp only[x8,ql,qD];rw[Z9 rfl];exact QW (QV (by split_ifs<;>norm_num) hF6) hf3
  ·
   dsimp only[x8,ql];rw[Za zero_ne_one]
   exact QW (QV (P.xD 0 h0b) (P.jC 0 h0b)) hf3
 | z7 _ _=>exact absurd (by simp[q4]) hu
 | z8 _ _=>exact absurd (by simp[q4]) hu
private lemma k9 {p:C1}(hu:q4 p 0≠0):(x8 0).coeff p 0≠0:=by
 let P:=qr p;have h0b:(0:ℂ)∈vM 0 P.qQ:=Qe P.qn;have hf3:P.f1 0^3≠0:=QU 3 (P.xD 0 h0b);have h0p:P.e.symm 0=p:=by rw[←P.xR,P.e.left_inv P.xP]
 cases p with
 | gen u₀ v₀ w₀ s₀ hn _ _ _ _ =>
  have hu₀:u₀≠0:=fun h=>hu (by simp[q4,h]);rcases hn with rfl|⟨rfl,rfl⟩
  ·
   have hF3:P.F 0 3≠0:=fun h0=>by
    rcases P.xz 0 h0b with⟨c,_,hce⟩;rw[h0p] at hce;exact hu₀ (by simpa[q4,h0] using Xb hce 3)
   dsimp only[x8,ql,qD];rw[Z9 rfl];exact QW (QV (by split_ifs<;>norm_num) hF3) hf3
  ·
   dsimp only[x8,ql];rw[Za zero_ne_one]
   exact QW (P.xD 0 h0b) hf3
 | z7 _ _=>exact absurd (by simp[q4]) hu
 | z8 _ _=>exact absurd (by simp[q4]) hu
private lemma zI (c:ℝ) (hc:0<c) :QM {p:C1|c*‖q4 p 1‖≤‖q4 p 0‖} ∧
  (∀ p:C1,c*‖q4 p 1‖≤‖q4 p 0‖→q4 p 0≠0):=by
 have heq:{p:C1|c*‖q4 p 1‖≤‖q4 p 0‖} =
   {p:C1|c^2*‖xN p 1 1‖≤‖xN p 0 0‖}:=by
  ext p;have hns:0<qz (q4 p):=xX (za p)
  have hn:∀ i,‖xN p i i‖=‖q4 p i‖^2/qz (q4 p):=fun i=>by
   simp[xN,xj,sq,abs_of_pos hns]
  change c*‖q4 p 1‖≤‖q4 p 0‖↔c^2*‖xN p 1 1‖≤‖xN p 0 0‖;rw[hn 1,hn 0,←mul_div_assoc,div_le_div_iff_of_pos_right hns,←XV]
  exact⟨fun h=>Zh (by positivity) h 2,fun h=>by
   nlinarith[X3 (q4 p 0),mul_nonneg hc.le (X3 (q4 p 1))]⟩
 have o:∀ i,Qv (fun p:C1=>‖xN p i i‖):=fun i =>((Xv i).comp ((Xv i).comp qT.continuous)).norm
 refine⟨heq▸isClosed_le (Xu.mul (o 1)) (o 0),fun p hp h0=>?_⟩
 have D:c*‖q4 p 1‖≤‖q4 p 0‖:=hp;rw[h0,Zq] at D;have h1:q4 p 1=0:=norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right D hc) (X3 _))
 cases p with
 | gen u v w _ hn hf _ _ _ =>
  rcases hn with rfl|⟨rfl,rfl⟩
  · simp[q4] at h1
  ·
   have hu:u=0:=X1 (show u^2=0 by simpa[q4] using h0)
   simp[hu] at hf
 | z7 _ _=>simp[q4] at h1
 | z8 _ _=>simp[q4] at h1
private def xo:Finset ℂ:=insert 0 (Zs.image qc)
private lemma xi (ξ:ℂ):ξ∈xo↔ξ=0∨ξ^4=-1:=by
 simp only[xo,mem_insert,mem_image,Xl,true_and]
 refine⟨?_,?_⟩
 · rintro (rfl|⟨k,rfl⟩);exact ZC rfl;exact ZD (qA k)
 ·
  rintro (rfl|h4);exact ZC rfl
  rcases x3 h4 with⟨k,rfl⟩;exact ZD ⟨k,rfl⟩
private lemma qq {ξ:ℂ}(hξ:ξ∉xo) :ξ≠0∧-(1+ξ^4)≠0 ∧
   ∀ w:ℂ,w^4=-(1+ξ^4)→w≠0∧qe 0 1 w≠0∧qe 1 1 w≠0:=by
 rw[xi,not_or] at hξ
 refine⟨hξ.1,fun h=>hξ.2 (by linear_combination -h),fun w hw=>⟨fun h=>?_,?_,?_⟩⟩
 · apply hξ.2;rw[h] at hw;linear_combination hw
 ·
  intro h0;have:w=qc 0:=by simpa[qe] using QZ.mp h0
  rw[this,qA] at hw;exact hξ.1 (X1 (n:=4) (by linear_combination hw))
 ·
  intro h1;have:w=qc 1:=by simpa[qe] using QZ.mp h1
  rw[this,qA] at hw;exact hξ.1 (X1 (n:=4) (by linear_combination hw))
private lemma xK {x y:ℂ}(hy:y≠0) (h:x^4=y^4) :
  ∃ a:Fin 4,x=I^a.val*y:=by
 have hfac:(x/y-1)*(x/y-I)*(x/y+1)*(x/y+I)=0:=by
  calc
   _=((x/y)^2-1)*((x/y)^2-I^2):=by ring
   _=(x/y)^4-1:=by rw[I_sq];ring
   _=0:=by rw[J4,h,J5 (QU 4 hy),XR]
 have hI3:I^3=-I:=by rw[Z1,I_sq];ring
 rcases X0.mp hfac with h123|h4
 ·
  rcases X0.mp h123 with h12|h3
  ·
   rcases X0.mp h12 with h1|h2
   · exact⟨0,by simp[(J2 hy).mp (QZ.mp h1)]⟩
   · exact⟨1,by simp[(J2 hy).mp (QZ.mp h2)]⟩
  · exact⟨2,by simp[I_sq,(J2 hy).mp (XU h3)]⟩
 · exact⟨3,by simp[hI3,(J2 hy).mp (XU h4)]⟩
private lemma jK {a b:Fin 4}{y:ℂ}(hy:y≠0)
  (h:I^a.val*y=I^b.val*y):a=b:=by
 have he:I^a.val=I^b.val:=Zg hy h;have hI3:I^3=-I:=by rw[Z1,I_sq];ring
 fin_cases a<;>fin_cases b<;>try rfl
 all_goals dsimp only[J8,Fin.val_one,Fin.val_two,show(3:Fin 4).val=3 from rfl] at he
 all_goals simp only[pow_zero,Z0,I_sq,hI3] at he
 all_goals exfalso
 any_goals (have:=Xa Complex.im he;norm_num at this)
 any_goals (have:=Xa Complex.re he;norm_num at this)
private lemma kG (p:C1) :
  vN (q5.q3 (qu p)∘qu∘(q5.q3 p).symm) 0≠0:=by
 have hstep:∀ q:C1,Qq ℂ (q5.q3 (qu q)∘qu∘(q5.q3 q).symm) 0 ∧
   (q5.q3 (qu q)∘qu∘(q5.q3 q).symm) 0=0:=fun q=>by
  have hSo:QN ((q5.q3 q).target ∩
    (q5.q3 q).symm ⁻¹' (qu ⁻¹' (q5.q3 (qu q)).source)) :=
   (q5.q3 q).continuousOn_invFun.isOpen_inter_preimage (q5.q3 q).open_target ((q5.q3 (qu q)).open_source.preimage jL)
  have h0q:(q5.q3 q).symm 0=q:=by
   rw[←q5.qv q,(q5.q3 q).left_inv (q5.qp q)]
  have a3:(0:ℂ)∈(q5.q3 q).target∩(q5.q3 q).symm ⁻¹' (qu ⁻¹' (q5.q3 (qu q)).source):=⟨(q5.qd q).symm ▸Qe (q5.qn q),
   by show qu ((q5.q3 q).symm 0)∈(q5.q3 (qu q)).source;rw[h0q];exact q5.qp _⟩
  exact⟨((q5.je q (qu q)).differentiableOn (by simp)).differentiableAt
   (hSo.mem_nhds a3),by simp[QR,h0q,q5.qv]⟩
 set o:=q5.q3 (qu p)∘qu∘(q5.q3 p).symm;set f1:=q5.q3 (qu (qu p))∘qu∘(q5.q3 (qu p)).symm;set f2:=q5.q3 (qu (qu (qu p)))∘qu ∘(q5.q3 (qu (qu p))).symm;set f3:=q5.q3 (qu (qu (qu (qu p))))∘qu ∘(q5.q3 (qu (qu (qu p)))).symm;have a5:qu (qu (qu (qu p)))=p:=jf p
 have hev:(f3∘f2∘f1∘o)=ᶠ[vP (0:ℂ)] id:=by
  have hca:∀ q,Qu (q5.q3 (qu q)∘qu∘(q5.q3 q).symm) 0 :=
   fun q=>(hstep q).1.continuousAt
  have hm:∀ q,∀ᶠ z in vP (0:ℂ),
    qu ((q5.q3 q).symm z)∈(q5.q3 (qu q)).source:=fun q=>by
   have h0q:(q5.q3 q).symm 0=q:=by
    rw[←q5.qv q,(q5.q3 q).left_inv (q5.qp q)]
   have hc:Qu (qu∘(q5.q3 q).symm) 0 :=
    jL.continuousAt.comp ((q5.q3 q).continuousOn_invFun.continuousAt ((q5.q3 q).open_target.mem_nhds ((q5.qd q).symm ▸Qe (q5.qn q))))
   exact hc.preimage_mem_nhds ((q5.q3 (qu q)).open_source.mem_nhds
    (by simp[QR,h0q,q5.qp]))
  have h0t:∀ᶠ z in vP (0:ℂ),z∈(q5.q3 p).target :=
   (q5.q3 p).open_target.mem_nhds ((q5.qd p).symm▸Qe (q5.qn p))
  have D:o 0=0:=(hstep p).2;have a1:f1 0=0:=(hstep (qu p)).2;have h1m:∀ᶠ z in vP (0:ℂ),qu ((q5.q3 (qu p)).symm (o z))∈(q5.q3 (qu (qu p))).source:=(hca p).tendsto.eventually (D.symm▸hm (qu p));have J:Qu (f1∘o) 0:=Qu.comp (g:=f1) (f:=o) (D.symm▸hca (qu p)) (hca p);have O:(f1∘o) 0=0:=by dsimp[QR];rw[D,a1]
  have a4:∀ᶠ z in vP (0:ℂ),qu ((q5.q3 (qu (qu p))).symm (f1 (o z)))∈(q5.q3 (qu (qu (qu p)))).source:=J.tendsto.eventually (O.symm▸hm (qu (qu p)));filter_upwards[h0t,hm p,h1m,a4] with z hzt hz0 hz1 hz2
  have e0:(q5.q3 (qu p)).symm (o z)=qu ((q5.q3 p).symm z) :=
   (q5.q3 _).left_inv hz0
  have e1:(q5.q3 (qu (qu p))).symm (f1 (o z)) =
    qu (qu ((q5.q3 p).symm z)):=by
   simpa only[f1,QR,e0] using(q5.q3 _).left_inv hz1
  have e2:(q5.q3 (qu (qu (qu p)))).symm (f2 (f1 (o z))) =
    qu (qu (qu ((q5.q3 p).symm z))):=by
   simpa only[f2,QR,e1] using(q5.q3 _).left_inv hz2
  change q5.q3 (qu (qu (qu (qu p)))) (qu ((q5.q3 _).symm (f2 (f1 (o z)))))=z;rw[e2,show qu (qu (qu (qu ((q5.q3 p).symm z))))=(q5.q3 p).symm z from jf _,show qu (qu (qu (qu p)))=p from a5,(q5.q3 p).right_inv hzt]
 have Y:Qq ℂ (f3∘f2∘f1) (o 0):=by
  have e0:o 0=0:=(hstep p).2;have e1:f1 0=0:=(hstep (qu p)).2;have e2:f2 0=0:=(hstep (qu (qu p))).2;rw[e0];have a0:Qq ℂ (f2∘f1) 0:=Qq.comp 0 (g:=f2) (f:=f1) (e1.symm▸(hstep _).1) (hstep (qu p)).1;have a2:(f2∘f1) 0=0:=by change f2 (f1 0)=0;rw[e1,e2]
  exact Qq.comp 0 (g:=f3) (f:=f2∘f1) (a2.symm▸(hstep _).1) a0
 have hmul:vN (f3∘f2∘f1) (o 0)*vN o 0=1 :=
  (deriv_comp (0:ℂ) Y (hstep p).1).symm.trans (hev.deriv_eq.trans (deriv_id 0))
 exact Z7 (hmul▸QX)
private lemma kX (σ:qm q5 1) (hσ:qs σ 1) :
  σ.coeff jE 0=0:=by
 classical
 let R1 (p:C1):ℂ:=σ.coeff p 0/(x8 2).coeff p 0
 have a9:∀(m:ℕ) (p:C1),R1 ((qu^[m]) p)=R1 p:=by
  have h1:∀ p:C1,R1 (qu p)=R1 p:=fun p=>by
   have hd:vN (q5.q3 (qu p)∘qu∘(q5.q3 p).symm) 0≠0 :=
    kG p
   have h0p:(q5.q3 p).symm 0=p:=by rw[←q5.qv p,(q5.q3 p).left_inv (q5.qp p)]
   have h0m:q5.qE ((q5.q3 p).symm 0)∈(q5.q3 (qu p)).source:=by change qu _∈_;rw[h0p];exact q5.qp _
   have h0c:q5.q3 (qu p) (q5.qE ((q5.q3 p).symm 0))=0:=by change q5.q3 (qu p) (qu _)=0;rw[h0p];exact q5.qv _
   have hs:σ.coeff (qu p) 0*vN (q5.q3 (qu p)∘q5.qE∘(q5.q3 p).symm) 0=I*σ.coeff p 0:=by simpa only[h0c,Z0,show 1 % 4=1 from rfl] using hσ p (qu p) 0 (Qe (q5.qn p)) h0m
   have hf:(x8 2).coeff (qu p) 0*vN (q5.q3 (qu p)∘q5.qE∘(q5.q3 p).symm) 0=I*(x8 2).coeff p 0:=by simpa only[h0c,Z0,show zs 2 % 4=1 from rfl] using xE 2 p (qu p) 0 (Qe (q5.qn p)) h0m
   dsimp only[R1];rw[←mul_div_mul_right _ _ (show vN (q5.q3 (qu p)∘q5.qE∘(q5.q3 p).symm) 0≠0 from hd),hs,hf,mul_div_mul_left _ _ Qo]
  intro m;induction m with
  | zero=>intro;rfl
  | succ m ih=>intro p;rw[QS,h1,ih]
 have a3:∀{ξ w s₁ s₂:ℂ}{hu h0 h1} (hs₁:s₁^4=qe 1 1 w/qe 0 1 w) (hs₂:s₂^4=qe 1 1 w/qe 0 1 w),
   R1 (qw ξ w s₁ hu h0 h1 hs₁)=R1 (qw ξ w s₂ hu h0 h1 hs₂):=by
  intro ξ w s₁ s₂ hu h0 h1 hs₁ hs₂;rcases xK (qZ h0 h1 hs₂) (hs₁.trans hs₂.symm) with⟨a,rfl⟩
  have ba:∀ m:ℕ,(qu^[m]) (qw ξ w s₂ hu h0 h1 hs₂) =qw ξ w (I^m*s₂) hu h0 h1
     (by
        rw[XV,←XY,XP _ 4,XY,Qn,XZ,
        XW,hs₂]):=fun m=>by
   induction m with
   | zero=>simp[qw]
   | succ m ih=>rw[QS,ih];exact xJ rfl rfl rfl (by rw[pow_succ'];ring)
  rw[←ba a.val,a9]
 let term (ξ w:ℂ) (hξ:ξ∉xo) (hw:w^4=-(1+ξ^4)):ℂ :=
  let hp:=(qq hξ).2.2 w hw
  (ξ/w^3)*R1 (qw ξ w (qU (qe 1 1 w/qe 0 1 w))
   (by linear_combination hw) hp.2.1 hp.2.2 (qx (QW hp.2.2 hp.2.1)))
 have hIp:∀ k:Fin 4,(I^k.val)^4=1:=fun k=>by
  rw[←XY,XP _ 4,XY,Qn,XZ]
 let T (ξ:ℂ):ℂ:=if hξ:ξ∉xo then
  ∑ k:Fin 4,term ξ (I^k.val*qU (-(1+ξ^4))) hξ
   (by rw[XV,hIp,XW,qx (qq hξ).2.1]) else 0
 have aa:∀{ξ:ℂ}(hξ:ξ∉xo) (W:Fin 4→ℂ) (hW:∀ k,W k^4=-(1+ξ^4)) (a2:QO W),
   T ξ=∑ k:Fin 4,term ξ (W k) hξ (hW k):=by
  intro ξ hξ W hW a2;set w₀:=qU (-(1+ξ^4));have hw₀p:w₀^4=-(1+ξ^4):=qx (qq hξ).2.1;have hw₀:w₀≠0:=((qq hξ).2.2 w₀ hw₀p).1
  have au:∀ k,∃ a:Fin 4,W k=I^a.val*w₀ :=
   fun k=>xK hw₀ ((hW k).trans hw₀p.symm)
  let eF:Fin 4→Fin 4:=fun k=>(au k).choose;have ai:∀ k,W k=I^(eF k).val*w₀:=fun k=>(au k).choose_spec
  have aj:QO eF:=fun i j hij =>
   a2 (by rw[ai i,ai j,hij])
  let az:Fin 4 ≃ Fin 4:=Equiv.ofBijective eF (Finite.injective_iff_bijective.mp aj);simp only[T,Zb hξ]
  refine(Equiv.sum_comp az fun a=>term ξ (I^a.val*w₀) hξ
   (by rw[XV,hIp,XW,hw₀p])).symm.trans (Xk rfl fun k _=>?_)
  have ae:∀(w₁ w₂:ℂ) (h1:w₁^4=-(1+ξ^4)) (h2:w₂^4=-(1+ξ^4)),w₁=w₂→term ξ w₁ hξ h1=term ξ w₂ hξ h2:=by rintro w _ h1 _ rfl;rfl
  exact ae _ _ (by rw[XV,hIp,XW,hw₀p]) (hW k) (ai k).symm
 have o:∀(u₀ w₀ s₀:ℂ) (hf₀:u₀^4+1^4+w₀^4=0) (hl0₀:qe 0 1 w₀≠0) (hl1₀:qe 1 1 w₀≠0) (hs₀:s₀^4=qe 1 1 w₀/qe 0 1 w₀) (hw₀:w₀≠0),
   let p:=C1.gen u₀ 1 w₀ s₀ (ZC rfl) hf₀ hl0₀ hl1₀ hs₀;let P:=qr p
   ∀ z∈vM (0:ℂ) P.qQ,∀(hξ:u₀+z∉xo),∃ hw:P.f1 z^4=-(1+(u₀+z)^4),
     term (u₀+z) (P.f1 z) hξ hw=σ.coeff p z/P.f2 z:=by
  intro u₀ w₀ s₀ hf₀ hl0₀ hl1₀ hs₀ hw₀ p P z hz hξ;have hsp:=P.xI;dsimp only[p] at hsp;rw[Z9 rfl,Z9 hw₀] at hsp;rcases hsp.2.2 z hz with⟨hf,hl0,hl1,hs,heq⟩
  refine⟨by linear_combination hf,?_⟩
  have hu:u₀+z≠0:=(qq hξ).1;have hf3:P.f1 z^3≠0:=QU 3 (P.xD z hz);have hf2:P.f2 z≠0:=P.jC z hz
  have hF6:P.F z 6=(u₀+z)*P.f2 z:=by
   rcases P.xz z hz with⟨c,_,hce⟩
   have hc1:c=1:=by
    have:=Xb hce 1;rw[heq] at this;have hf1:P.F z 1=1:=P.F1 z hz (by simp[p,q4]);simp only[q4,Xe,Xd,XZ,vU,Xc,hf1,XX] at this;exact this.symm
   have:=Xb hce 6;rw[heq,hc1,one_smul] at this;simpa[q4] using this.symm
  dsimp only[term];rw[a3 (qx (QW hl1 hl0)) hs];have hch:=xp σ (x8 2) p hz
  have hpeq:(q5.q3 p).symm z=qw (u₀+z) (P.f1 z) (P.f2 z)
    (by linear_combination hf) hl0 hl1 hs:=heq
  dsimp only[R1];have hch':σ.coeff (qw (u₀+z) (P.f1 z) (P.f2 z) (by linear_combination hf) hl0 hl1 hs) 0/(x8 2).coeff (qw (u₀+z) (P.f1 z) (P.f2 z) (by linear_combination hf) hl0 hl1 hs) 0=σ.coeff p z/(x8 2).coeff p z:=(Xa (fun q=>σ.coeff q 0/(x8 2).coeff q 0) heq.symm).trans hch;rw[hch']
  change(u₀+z)/P.f1 z^3*(σ.coeff p z/ql 2 p z)=_
  dsimp only[ql,p,qD];rw[Z9 rfl,Z9 hw₀,XW];change(u₀+z)/P.f1 z^3*(σ.coeff p z/(P.F z 6/P.f1 z^3))=_;rw[hF6];field_simp[hu,P.xD z hz,hf2];rfl
 set c:ℂ:=σ.coeff jE 0*jW;let g (ξ:ℂ):ℂ:=T ξ-c/ξ
 have ac:Qr ℂ g ((xo:Set ℂ)ᶜ):=by
  intro ξ₀ hξ₀;have hnb:ξ₀∉xo:=hξ₀;set w₀:=qU (-(1+ξ₀^4));have hw₀p:w₀^4=-(1+ξ₀^4):=qx (qq hnb).2.1
  have hwk:∀ k:Fin 4,(I^k.val*w₀)^4=-(1+ξ₀^4) :=
   fun k=>by rw[XV,hIp,XW,hw₀p]
  let pk (k:Fin 4):C1 :=
   let hp:=(qq hnb).2.2 _ (hwk k)
   qw ξ₀ (I^k.val*w₀) (qU (qe 1 1 (I^k.val*w₀)/qe 0 1 (I^k.val*w₀)))
    (by linear_combination hwk k) hp.2.1 hp.2.2 (qx (QW hp.2.2 hp.2.1))
  let Pk (k:Fin 4):=qr (pk k)
  have aw:∀ k:Fin 4,(Pk k).f1 0=I^k.val*w₀:=fun k=>by
   have hsp:=(Pk k).xI;dsimp only[pk,qw] at hsp;rw[Z9 rfl,Z9 ((qq hnb).2.2 _ (hwk k)).1] at hsp;exact hsp.1
  have a7:∀ j k:Fin 4,j≠k→∀ᶠ ξ in vP ξ₀,
    (Pk j).f1 (ξ-ξ₀)≠(Pk k).f1 (ξ-ξ₀):=fun j k hjk=>by
   have hca:∀ i,Qu (fun ξ=>(Pk i).f1 (ξ-ξ₀)) ξ₀:=fun i =>zE ((Pk i).zb.continuousOn.continuousAt (vL (Qe (Pk i).qn)));exact km (hca j) (hca k) fun h=>hjk (jK ((qq hnb).2.2 w₀ hw₀p).1 (by simpa only[XR,aw] using h))
  have hmem:∀ᶠ ξ in vP ξ₀,ξ∉xo ∧(∀ k:Fin 4,ξ-ξ₀∈vM (0:ℂ) (Pk k).qQ) ∧
    QO (fun k:Fin 4=>(Pk k).f1 (ξ-ξ₀)):=by
   have h1:∀ᶠ ξ in vP ξ₀,ξ∉xo:=(xo.finite_toSet.isClosed.isOpen_compl).mem_nhds hξ₀
   have h2:∀ᶠ ξ in vP ξ₀,∀ k:Fin 4,ξ-ξ₀∈vM (0:ℂ) (Pk k).qQ :=
    X8.mpr fun k=>k1 (Qf (0:ℂ) (Pk k).qn)
   have h3:∀ᶠ ξ in vP ξ₀,∀ j:Fin 4,∀ k:Fin 4,j≠k →
     (Pk j).f1 (ξ-ξ₀)≠(Pk k).f1 (ξ-ξ₀) :=
    X8.mpr fun j=>X8.mpr fun k =>
     if hjk:j=k then ZH fun _ h=>absurd hjk h
     else (a7 j k hjk).mono fun _ h _=>h
   filter_upwards[h1,h2,h3] with ξ ha hb hc;exact⟨ha,hb,fun j k h=>by_contra fun hne=>hc j k hne h⟩
  have hev:T=ᶠ[vP ξ₀] fun ξ=>∑ k:Fin 4,
    σ.coeff (pk k) (ξ-ξ₀)/(Pk k).f2 (ξ-ξ₀):=by
   filter_upwards[hmem] with ξ ⟨hξb,hzb,a2⟩;have hadd:ξ₀+(ξ-ξ₀)=ξ:=Q3 ξ₀ ξ
   have ht:=fun k=>let hp:=(qq hnb).2.2 _ (hwk k); o ξ₀ (I^k.val*w₀) _
     (by linear_combination hwk k) hp.2.1 hp.2.2
     (qx (QW hp.2.2 hp.2.1)) hp.1
     (ξ-ξ₀) (hzb k) (by rwa[hadd])
   have hw':∀ k,(Pk k).f1 (ξ-ξ₀)^4=-(1+ξ^4):=fun k=>by
    have h:=(ht k).choose;rwa[hadd] at h
   have b9:∀(u₁ u₂ w:ℂ) (b1:u₁∉xo) (b2:u₂∉xo) (e1:w^4=-(1+u₁^4)) (e2:w^4=-(1+u₂^4)),
     u₁=u₂→term u₁ w b1 e1=term u₂ w b2 e2:=by rintro u _ w _ _ _ _ rfl;rfl
   rw[aa hξb (fun k=>(Pk k).f1 (ξ-ξ₀)) hw' a2]
   exact Xk rfl fun k _ =>
    (b9 _ _ _ hξb (by rwa[hadd]) (hw' k) (ht k).choose hadd.symm).trans (ht k).choose_spec
  have b5:Qq ℂ T ξ₀:=by
   refine(Qq.fun_sum fun k _=>?_).congr_of_eventuallyEq hev
   have h0b:=Qe (x:=(0:ℂ)) (Pk k).qn;exact(k0 ((σ.zo (pk k)).differentiableAt (vL h0b))).div (k0 (((Pk k).jM.differentiableOn (by simp)).differentiableAt (vL h0b))) (by rw[XR];exact(Pk k).jC 0 h0b)
  exact(b5.sub ((Xy c).div Xx (qq hnb).1)).differentiableWithinAt
 rcases jm σ (x8 2) (zI (1/4) (by norm_num)).1
  (fun p hp=>ka ((zI (1/4) (by norm_num)).2 p hp))
  with⟨M,hM0,hMbdd⟩
 have a4:∀{ξ w s:ℂ}{hu h0 h1 hs},(1/2:ℝ)≤‖ξ‖ →
   ‖R1 (qw ξ w s hu h0 h1 hs)‖≤M:=fun {ξ} _ _ _ _ _ _ hξ =>
  hMbdd _ (by change(1/4:ℝ)*‖(1:ℂ)^2‖≤‖ξ^2‖;simp only[XZ,Zp,Zn];nlinarith)
 have hg_rem:∀ b∈xo,
   vR (fun ξ:ℂ=>(ξ-b)*g ξ) (vQ b {b}ᶜ) (vP 0):=by
  intro b hb;rcases(xi b).mp hb with rfl|hb4
  ·
   let s0:=qU kN
   have D:qe 0 1 (qc 2)≠0∧qe 1 1 (qc 2)≠0 :=
    ⟨QY.mpr fun h=>absurd (zX (by simpa using h.symm)) (by omega),
     QY.mpr fun h=>absurd (zX (by simpa using h.symm)) (by omega)⟩
   have J:qe 0 1 (qc 3)≠0∧qe 1 1 (qc 3)≠0 :=
    ⟨QY.mpr fun h=>absurd (zX (by simpa using h.symm)) (by omega),
     QY.mpr fun h=>absurd (zX (by simpa using h.symm)) (by omega)⟩
   let qk:Fin 4→C1
    | 0=>.z7 s0 (qx kh)
    | 1=>jE
    | 2 =>
      qw 0 (qc 2) (qU (qe 1 1 (qc 2)/qe 0 1 (qc 2)))
      (by simp[qA]) D.1 D.2 (qx (QW D.2 D.1))
    | 3 =>
      qw 0 (qc 3) (qU (qe 1 1 (qc 3)/qe 0 1 (qc 3)))
      (by simp[qA]) J.1 J.2 (qx (QW J.2 J.1))
   let Qk (k:Fin 4):=qr (qk k)
   have an:∀ k:Fin 4,(Qk k).f1 0=qc k:=fun k=>by
    fin_cases k
    · exact(Qk 0).xI.1
    · exact(Qk 1).xI.1
    ·
     have h:=(Qk 2).xI;dsimp only[qk,qw] at h
     rw[Z9 rfl,Z9 (x6 2)] at h;exact h.1
    ·
     have h:=(Qk 3).xI;dsimp only[qk,qw] at h
     rw[Z9 rfl,Z9 (x6 3)] at h;exact h.1
   have ak:∀ j k:Fin 4,j≠k→∀ᶠ ξ in vP (0:ℂ),(Qk j).f1 ξ≠(Qk k).f1 ξ :=
    fun j k hjk =>
     km ((Qk j).zb.continuousOn.continuousAt (vL (Qe (Qk j).qn))) ((Qk k).zb.continuousOn.continuousAt (vL (Qe (Qk k).qn))) fun h=>hjk (zX (by rwa[an,an] at h))
   let O (ξ:ℂ):ℂ :=
    (σ.coeff jE ξ*(Qk 1).f2 ξ-c) +ξ*(ξ*σ.coeff (qk 0) ξ/(Qk 0).f2 ξ +σ.coeff (qk 2) ξ/(Qk 2).f2 ξ+σ.coeff (qk 3) ξ/(Qk 3).f2 ξ)
   have hev:(fun ξ:ℂ=>(ξ-0)*g ξ)=ᶠ[vQ 0 {(0:ℂ)}ᶜ] O:=by
    have h1:∀ᶠ ξ in vP (0:ℂ),‖ξ‖<1/2 ∧(∀ k:Fin 4,ξ∈vM 0 (Qk k).qQ) ∧
      QO (fun k:Fin 4=>(Qk k).f1 ξ):=by
     have hb1:∀ᶠ ξ in vP (0:ℂ),‖ξ‖<1/2:=Eventually.mono (Qf (0:ℂ) (by norm_num:(0:ℝ)<1/2)) fun ξ h=>by simpa using h
     have b6:∀ᶠ ξ in vP (0:ℂ),∀ k,ξ∈vM 0 (Qk k).qQ :=
      X8.mpr fun k=>Qf 0 (Qk k).qn
     have b7:∀ᶠ ξ in vP (0:ℂ),∀ j k:Fin 4,j≠k→(Qk j).f1 ξ≠(Qk k).f1 ξ :=
      X8.mpr fun j=>X8.mpr fun k =>
       if h:j=k then ZH fun _ h'=>absurd h h'
       else (ak j k h).mono fun _ h _=>h
     filter_upwards[hb1,b6,b7] with ξ a b d;exact⟨a,b,fun j k h=>by_contra fun hne=>d j k hne h⟩
    filter_upwards[Ze,Zd h1] with ξ hξ0 ⟨a6,hzb,a2⟩;have Y:ξ≠0:=hξ0
    have hnb:ξ∉xo:=by
     rw[xi,not_or];refine⟨Y,fun h4=>?_⟩
     rcases x3 h4 with⟨k,rfl⟩;rw[x4] at a6;linarith
    have hW:∀ k:Fin 4,(Qk k).f1 ξ^4=-(1+ξ^4):=fun k=>by
     fin_cases k
     · linear_combination ((Qk 0).xI.2.2.1 ξ (hzb 0)).2.1
     · linear_combination ((Qk 1).xI.2.2.1 ξ (hzb 1)).2.1
     ·
      have hA:(Qk 2).f1 ξ^4=-(1+(0+ξ)^4):=(o 0 (qc 2) _ (by simp[qA]) D.1 D.2 (qx (QW D.2 D.1)) (x6 2) ξ (hzb 2) (by rwa[ZN])).choose
      rwa[ZN] at hA
     ·
      have hA:(Qk 3).f1 ξ^4=-(1+(0+ξ)^4):=(o 0 (qc 3) _ (by simp[qA]) J.1 J.2 (qx (QW J.2 J.1)) (x6 3) ξ (hzb 3) (by rwa[ZN])).choose
      rwa[ZN] at hA
    have ht0:term ξ ((Qk 0).f1 ξ) hnb (hW 0)=ξ*σ.coeff (qk 0) ξ/(Qk 0).f2 ξ:=by
     rcases((Qk 0).xI.2.2.1 ξ (hzb 0)).2.2 Y with⟨hf,hl0,hl1,hs,heq⟩
     have hF6:(Qk 0).F ξ 6=(Qk 0).f2 ξ:=by
      rcases(Qk 0).xz ξ (hzb 0) with⟨c',_,hce⟩
      have hc1:c'=1:=by
       have:=Xb hce 1;rw[heq] at this;have hf1:(Qk 0).F ξ 1=1:=(Qk 0).F1 ξ (hzb 0) (by simp[qk,q4]);simp only[q4,Xe,Xd,XZ,vU,Xc,hf1,XX] at this;exact this.symm
      have:=Xb hce 6;rw[heq,hc1,one_smul] at this;simpa[q4,XA _ Y] using this.symm
     dsimp only[term];rw[a3 (qx (QW hl1 hl0)) hs];have ap:R1 (qw ξ ((Qk 0).f1 ξ) ((Qk 0).f2 ξ/ξ) (by linear_combination hf) hl0 hl1 hs)=σ.coeff (qk 0) ξ/(x8 2).coeff (qk 0) ξ:=(Xa R1 (show qw ξ ((Qk 0).f1 ξ) ((Qk 0).f2 ξ/ξ) (by linear_combination hf) hl0 hl1 hs=(q5.q3 (qk 0)).symm ξ from heq.symm)).trans (xp σ (x8 2) (qk 0) (hzb 0));rw[ap];change ξ/(Qk 0).f1 ξ^3*(σ.coeff (qk 0) ξ/ql 2 (qk 0) ξ)=_;change ξ/(Qk 0).f1 ξ^3*(σ.coeff (qk 0) ξ/((Qk 0).F ξ 6/(Qk 0).f1 ξ^3))=_;rw[hF6];field_simp[(Qk 0).xD ξ (hzb 0),(Qk 0).jC ξ (hzb 0)]
    have ht1:term ξ ((Qk 1).f1 ξ) hnb (hW 1) =
      (σ.coeff jE ξ*(Qk 1).f2 ξ)/ξ:=by
     rcases((Qk 1).xI.2.2.1 ξ (hzb 1)).2.2 Y with⟨hf,hl0,hl1,hs,heq⟩
     have hF6:(Qk 1).F ξ 6=ξ^2/(Qk 1).f2 ξ:=by
      rcases(Qk 1).xz ξ (hzb 1) with⟨c',_,hce⟩
      have hc1:c'=1:=by
       have:=Xb hce 1;rw[heq] at this;have hf1:(Qk 1).F ξ 1=1:=(Qk 1).F1 ξ (hzb 1) (by simp[qk,jE,q4]);simp only[q4,Xe,Xd,XZ,vU,Xc,hf1,XX] at this;exact this.symm
      have:=Xb hce 6;rw[heq,hc1,one_smul] at this;simpa[q4,sq,mul_div_assoc] using this.symm
     dsimp only[term];rw[a3 (qx (QW hl1 hl0)) hs];have aq:R1 (qw ξ ((Qk 1).f1 ξ) (ξ/(Qk 1).f2 ξ) (by linear_combination hf) hl0 hl1 hs)=σ.coeff (qk 1) ξ/(x8 2).coeff (qk 1) ξ:=(Xa R1 (show qw ξ ((Qk 1).f1 ξ) (ξ/(Qk 1).f2 ξ) (by linear_combination hf) hl0 hl1 hs=(q5.q3 (qk 1)).symm ξ from heq.symm)).trans (xp σ (x8 2) (qk 1) (hzb 1));rw[aq];change ξ/(Qk 1).f1 ξ^3*(σ.coeff jE ξ/ql 2 jE ξ)=_;simp only[ql,jE,qD,Xf];change ξ/(Qk 1).f1 ξ^3*(σ.coeff jE ξ/((Qk 1).F ξ 6/(Qk 1).f1 ξ^3))=_;rw[hF6];field_simp[Y,(Qk 1).xD ξ (hzb 1),(Qk 1).jC ξ (hzb 1)];first|rfl|ring
    have bc:term ξ ((Qk 2).f1 ξ) hnb (hW 2)=σ.coeff (qk 2) ξ/(Qk 2).f2 ξ:=by
     have hA:=o 0 (qc 2) _ (by simp[qA]) D.1 D.2 (qx (QW D.2 D.1)) (x6 2) ξ (hzb 2) (by rwa[ZN]);have hc:∀(x y:ℂ) (hx:x∉xo) (hy:y∉xo) (w:ℂ) (am:w^4=-(1+x^4)) (hwy:w^4=-(1+y^4)),x=y→term x w hx am=term y w hy hwy:=by rintro x _ _ _ _ _ _ rfl;rfl
     exact(hc ξ (0+ξ) hnb (by rwa[ZN]) _ (hW 2) hA.choose (ZN ξ).symm).trans hA.choose_spec
    have bd:term ξ ((Qk 3).f1 ξ) hnb (hW 3)=σ.coeff (qk 3) ξ/(Qk 3).f2 ξ:=by
     have hA:=o 0 (qc 3) _ (by simp[qA]) J.1 J.2 (qx (QW J.2 J.1)) (x6 3) ξ (hzb 3) (by rwa[ZN]);have hc:∀(x y:ℂ) (hx:x∉xo) (hy:y∉xo) (w:ℂ) (am:w^4=-(1+x^4)) (hwy:w^4=-(1+y^4)),x=y→term x w hx am=term y w hy hwy:=by rintro x _ _ _ _ _ _ rfl;rfl
     exact(hc ξ (0+ξ) hnb (by rwa[ZN]) _ (hW 3) hA.choose (ZN ξ).symm).trans hA.choose_spec
    simp only[ZK,g,aa hnb _ hW a2,Xh,ht0,ht1,bc,bd,O];field_simp[Y];ring
   have hrem_ca:Qu O 0:=by
    have hsc:∀ k,Qu (σ.coeff (qk k)) 0:=fun k =>(σ.zo (qk k)).continuousOn.continuousAt (vL (Qe (Qk k).qn));have hfc:∀ k,Qu (Qk k).f2 0:=fun k =>(Qk k).jM.continuousOn.continuousAt (vL (Qe (Qk k).qn));have hfn:∀ k,(Qk k).f2 0≠0:=fun k =>(Qk k).jC 0 (Qe (Qk k).qn);exact(((hsc 1).mul (hfc 1)).sub Xt).add (Xs.mul ((((Xs.mul (hsc 0)).div (hfc 0) (hfn 0)).add ((hsc 2).div (hfc 2) (hfn 2))).add ((hsc 3).div (hfc 3) (hfn 3))))
   have al:O 0=0:=by
    have av:(Qk 1).f2 0=jW:=(Qk 1).xI.2.1;simp[O,av,c]
   have ht:vR O (vQ 0 {(0:ℂ)}ᶜ) (vP (O 0)):=hrem_ca.continuousWithinAt;rw[al] at ht;exact ht.congr' hev.symm
  ·
   rcases x3 hb4 with⟨kb,rfl⟩;let Qb (ξ:ℂ):ℂ:=(ξ+qc kb)*(ξ^2+qc kb^2)
   have hfac:∀ ξ:ℂ,1+ξ^4=(ξ-qc kb)*Qb ξ:=fun ξ=>by
    dsimp only[Qb];linear_combination qA kb
   have ag:Qb (qc kb)≠0:=by
    dsimp only[Qb];rw[←two_mul,←two_mul];exact QV (QV Q9 (x6 kb)) (QV Q9 (QU 2 (x6 kb)))
   have ao:Qv Qb:=by fun_prop
   have hQlb:∀ᶠ ξ in vP (qc kb),‖Qb (qc kb)‖/2≤‖Qb ξ‖:=by
    rcases continuousAt_iff.mp ao.continuousAt _ (XS (X2.mpr ag)) with⟨d,hdp,hd⟩;filter_upwards[Qf _ hdp] with ξ hξ;have hlt:‖Qb ξ-Qb (qc kb)‖<‖Qb (qc kb)‖/2:=by simpa[X6] using hd hξ
    linarith[Zr (Qb (qc kb)) (Qb ξ),X4 (Qb ξ) (Qb (qc kb))]
   set κ:ℝ:=‖Qb (qc kb)‖/2;have ah:0<κ:=XS (X2.mpr ag)
   have ad:∀ᶠ ξ in vQ (qc kb) {qc kb}ᶜ,(‖(ξ-qc kb)*T ξ‖)^4 ≤
      (4*(2*M))^4*κ⁻¹^3*‖ξ-qc kb‖:=by
    have hnb:∀ᶠ ξ in vQ (qc kb) {qc kb}ᶜ,ξ∉xo:=by
     have:∀ᶠ ξ in vP (qc kb),‖ξ-qc kb‖<1/2:=Eventually.mono (Qf (qc kb) (by norm_num:(0:ℝ)<1/2)) fun ξ h=>by simpa[X6] using h
     filter_upwards[Ze,Zd this] with ξ hne hlt hb';rcases(xi ξ).mp hb' with rfl|h4
     · rw[ZL,Zo,x4] at hlt;linarith
     ·
      rcases x3 h4 with⟨j,rfl⟩
      have hj:j≠kb:=fun h=>hne (show qc j=qc kb by rw[h]);have hge:=qO hj;linarith
    have ax:∀ᶠ ξ in vP (qc kb),1/2≤‖ξ‖∧‖ξ‖≤2:=by
     filter_upwards[Qf (qc kb) (by norm_num:(0:ℝ)<1/2)] with ξ hξ;have h:‖ξ-qc kb‖<1/2:=by simpa[X6] using hξ
     have h1:=Zr ξ (qc kb);have h2:=Zr (qc kb) ξ;rw[X4] at h2;rw[x4] at h1 h2;constructor<;>linarith
    filter_upwards[Ze,hnb,Zd hQlb,Zd ax] with ξ hne hξb bb ⟨hge,hle⟩;set w:=qU (-(1+ξ^4))
    have hw4:‖w‖^4=‖ξ-qc kb‖*‖Qb ξ‖:=by
     rw[←Zn,qx (qq hξb).2.1,Zo,hfac,Zl]
    have a0:0<‖ξ-qc kb‖:=X2.mpr (QY.mpr hne)
    have a5:κ*‖ξ-qc kb‖≤‖w‖^4:=by
     rw[hw4,XP];exact Zi bb a0.le
    have hwp:0<‖w‖:=by
     by_contra h;push Not at h
     have:‖w‖=0:=le_antisymm h (X3 _)
     rw[this] at a5;nlinarith[ZR ah a0]
    have ab:‖(ξ-qc kb)*T ξ‖≤4*(2*M)*‖ξ-qc kb‖/‖w‖^3:=by
     rw[Zl,XP _ ‖ξ-qc kb‖,mul_div_assoc]
     refine Zi ?_ a0.le
     simp only[T,Zb hξb]
     refine(norm_sum_le _ _).trans ?_
     have a8:∀ k:Fin 4,‖term ξ (I^k.val*w) hξb
        (by rw[XV,hIp,XW,qx (qq hξb).2.1])‖ ≤
        2*M/‖w‖^3:=fun k=>by
      dsimp only[term];rw[Zl,Zm,Zn,Zl,Zn,norm_I,XZ,XW,XD]
      exact div_le_div_of_nonneg_right
       (mul_le_mul hle (a4 hge) (X3 _) (by positivity)) (by positivity)
     calc
      ∑ k:Fin 4,‖term ξ (I^k.val*w) hξb (by rw[XV,hIp,XW,qx (qq hξb).2.1])‖≤(Zs:Finset (Fin 4)).card•(2*M/‖w‖^3):=Finset.sum_le_card_nsmul Zs _ _ fun k _=>a8 k
      _=4*(2*M)/‖w‖^3:=by simp[Q5];ring
    calc
     ‖(ξ-qc kb)*T ξ‖^4
      ≤ (4*(2*M)*‖ξ-qc kb‖/‖w‖^3)^4 :=
       Zh (X3 _) ab 4
     _=(4*(2*M))^4*‖ξ-qc kb‖^4/(‖w‖^4)^3:=by rw[J4];ring
     _≤(4*(2*M))^4*‖ξ-qc kb‖^4/(κ*‖ξ-qc kb‖)^3 :=
       XO (by positivity) (by positivity)
        (Zh (by positivity) a5 3)
     _=(4*(2*M))^4*κ⁻¹^3*‖ξ-qc kb‖:=by
       field_simp[ah.ne',a0.ne']
   have b4:vR (fun ξ=>(ξ-qc kb)*T ξ)
     (vQ (qc kb) {qc kb}ᶜ) (vP 0):=by
    rw[Metric.tendsto_nhds];intro ε hε
    have b0:vR (fun ξ:ℂ=>(4*(2*M))^4*κ⁻¹^3*‖ξ-qc kb‖)
      (vQ (qc kb) {qc kb}ᶜ) (vP 0):=by
     have hc:Qv (fun ξ:ℂ=>(4*(2*M))^4*κ⁻¹^3*‖ξ-qc kb‖):=by fun_prop
     simpa using(hc.tendsto (qc kb)).mono_left Zd
    filter_upwards[ad,b0.eventually (gt_mem_nhds (pow_pos hε 4))] with ξ hb' hlt;rw[Z6];by_contra hge;push Not at hge;linarith[Zh hε.le hge 4]
   have hc0:vR (fun ξ:ℂ=>(ξ-qc kb)*(c/ξ))
     (vQ (qc kb) {qc kb}ᶜ) (vP 0):=by
    have hca:Qu (fun ξ:ℂ=>(ξ-qc kb)*(c/ξ)) (qc kb) :=
     (Xs.sub Xt).mul (Xt.div Xs (x6 kb))
    have h0:(qc kb-qc kb)*(c/qc kb)=0:=by simp
    exact h0▸hca.continuousWithinAt
   simpa only[g,mul_sub,ZK] using b4.sub hc0
 rcases qW xo ac hg_rem with⟨G,b3,af⟩
 have a1:∀ ξ:ℂ,2≤‖ξ‖→ξ∉xo∧‖T ξ‖≤8*M/‖ξ‖^2:=by
  intro ξ hξ
  have hnb:ξ∉xo:=by
   rw[xi,not_or];refine⟨fun h=>by simp[h] at hξ;linarith,fun h4=>?_⟩
   rcases x3 h4 with⟨k,rfl⟩;rw[x4] at hξ;linarith
  refine⟨hnb,?_⟩
  set w:=qU (-(1+ξ^4))
  have hw4:(1/2:ℝ)*‖ξ‖^4≤‖w‖^4:=by
   have h1:‖ξ‖^4-1≤‖1+ξ^4‖:=by
    have:=Zr (ξ^4) (-1:ℂ)
    rw[sub_neg_eq_add,ZJ,Zn,Zo,Zp] at this;linarith
   have ay:‖w‖^4=‖1+ξ^4‖:=by rw[←Zn,qx (qq hnb).2.1,Zo]
   rw[ay]
   have:(16:ℝ)≤‖ξ‖^4:=by
    calc
     (16:ℝ)=2^4:=by norm_num
     _≤‖ξ‖^4:=Zh (by norm_num) hξ 4
   linarith
  have hw3:(1/2:ℝ)*‖ξ‖^3≤‖w‖^3:=by
   by_contra hlt;push Not at hlt;have h4:=pow_lt_pow_left₀ hlt (J0 (X3 w) 3) (by norm_num:4≠0)
   have:((1/2:ℝ)*‖ξ‖^3)^4=(1/16:ℝ)*(‖ξ‖^4)^3:=by ring
   have h4':(1/8:ℝ)*(‖ξ‖^4)^3≤(‖w‖^4)^3:=by
    calc
     (1/8:ℝ)*(‖ξ‖^4)^3=((1/2:ℝ)*‖ξ‖^4)^3:=by ring
     _≤(‖w‖^4)^3:=Zh (by positivity) hw4 3
   have hpos:0<(‖ξ‖^4)^3:=by positivity
   rw[show(‖w‖^3)^4=(‖w‖^4)^3 by ring,this] at h4;nlinarith
  have hwp:0<‖w‖^3:=Z2 (by positivity) hw3;simp only[T,Zb hnb]
  refine(norm_sum_le _ _).trans ?_
  have be:∀ k:Fin 4,‖term ξ (I^k.val*w) hnb
     (by rw[XV,hIp,XW,qx (qq hnb).2.1])‖ ≤
     2*M/‖ξ‖^2:=fun k=>by
   dsimp only[term];rw[Zl,Zm,Zn,Zl,Zn,norm_I,XZ,XW]
   calc
    ‖ξ‖/‖w‖^3*‖R1 _‖
     ≤ ‖ξ‖/((1/2)*‖ξ‖^3)*M:=mul_le_mul
       (XO (by positivity) (by positivity) hw3)
       (a4 (by linarith)) (X3 _) (by positivity)
    _=2*M/‖ξ‖^2:=by
      have bf:‖ξ‖≠0:=by linarith
      field_simp[bf]
  exact(sum_le_sum fun k _=>be k).trans (le_of_eq (by simp[sum_const];ring))
 have hG0:=xc b3 fun ε hε=>by
  refine⟨max 2 ((8*M+‖c‖+1)/ε),by positivity,fun ξ hξ=>?_⟩
  have h2:2≤‖ξ‖:=(Qa _ _).trans hξ;rcases a1 ξ h2 with⟨hnb,ab⟩;rw[af ξ hnb];exact ZV (
  calc
   ‖T ξ-c/ξ‖≤‖T ξ‖+‖c/ξ‖:=X5 _ _
   _≤8*M/‖ξ‖^2+‖c‖/‖ξ‖:=by gcongr;rw[Zm]
   _≤8*M/‖ξ‖+‖c‖/‖ξ‖ :=
     add_le_add_left (XO (by positivity) (by linarith)
      (by nlinarith:‖ξ‖≤‖ξ‖^2)) _
   _=(8*M+‖c‖)/‖ξ‖:=by ring
   _<(8*M+‖c‖+1)/‖ξ‖ :=
     div_lt_div_of_pos_right (by linarith) (by linarith)
   _≤ε:=by
     rw[J3 (by linarith)]
     have:=(J3 hε).mp ((Qc _ _).trans hξ);linarith)
 have hc0:c=0:=by
  by_contra ar;have b8:0<‖c‖:=X2.mpr ar;set R:ℝ:=max 2 ((8*M+1)/‖c‖);have hR2:2≤R:=Qa _ _;have a6:‖(R:ℂ)‖=R:=by rw[norm_real,ZE (by linarith)]
  rcases a1 (R:ℂ) (by linarith) with⟨hnb,ab⟩;have heq:T (R:ℂ)=c/(R:ℂ):=QZ.mp ((af _ hnb).symm.trans (hG0 _))
  have hceq:‖c‖=R*‖T (R:ℂ)‖:=by
   have:c=(R:ℂ)*T (R:ℂ):=by
    rw[heq,XA _ (ZG.mpr (by linarith))]
   rw[this,Zl,a6]
  have hle:R*‖T (R:ℂ)‖≤8*M/R:=by
   rw[a6] at ab
   calc
    R*‖T (R:ℂ)‖≤R*(8*M/R^2):=Zi ab (by linarith)
    _=8*M/R:=by field_simp[show R≠0 by linarith]
  have hlt:8*M<R*‖c‖:=by
   have:=(J3 b8).mp (Qc 2 ((8*M+1)/‖c‖));linarith
  have h1:‖c‖≤8*M/R:=hceq.le.trans hle
  have:‖c‖*R≤8*M:=(le_div_iff₀ (by linarith:0<R)).mp h1
  linarith
 exact(X0.mp hc0).resolve_right (fun h=>jZ (by rw[←kk,h];norm_num))
private def xx (t:Fin 5):(d:ℕ)→qm q5 d
 | 0=>qm.one q5
 | d+1=>(xx t d).mul (x8 t)
private lemma zc (t:Fin 5) (d:ℕ) (p:C1) (z:ℂ) :
  (xx t d).coeff p z=(x8 t).coeff p z^d:=by
 induction d with
 | zero=>rfl
 | succ d ih=>change(xx t d).coeff p z*(x8 t).coeff p z=_;rw[ih,Z1]
private lemma jG {t:Fin 5}(ht:zs t=0) (d:ℕ) :
  qs (xx t d) 0:=by
 induction d with
 | zero=>exact zw q5
 | succ d ih=>exact xr ih (ht▸xE t)
private def zx:C1 :=
 have hw:qU (-2)^4=-(1+1^4):=by
  rw[qx (by norm_num:(-2:ℂ)≠0)];norm_num
 have hnb:(1:ℂ)∉xo:=by rw[xi];norm_num
 have hp:=(qq hnb).2.2 _ hw
 qw 1 (qU (-2)) (qU (qe 1 1 (qU (-2))/qe 0 1 (qU (-2))))
  (by linear_combination hw) hp.2.1 hp.2.2 (qx (QW hp.2.2 hp.2.1))
private lemma v5 (d:ℕ) (σ:qm q5 d) (hjet:∀ m<16*d+1,QT m (σ.coeff zx) 0=0) :
  ∀ p:C1,σ.coeff p 0=0:=by
 classical
 let R0 (p:C1):ℂ:=σ.coeff p 0/(xx 0 d).coeff p 0
 have hIp:∀ k:Fin 4,(I^k.val)^4=1:=fun k=>by
  rw[←XY,XP _ 4,XY,Qn,XZ]
 let Y (ξ w s:ℂ) (hu:ξ^4=-(1+w^4))
   (h0:qe 0 1 w≠0) (h1:qe 1 1 w≠0) (hs:s^4=qe 1 1 w/qe 0 1 w):ℂ :=
  ξ^d*R0 (qw ξ w s hu h0 h1 hs)
 let P (ξ:ℂ):ℂ:=if hξ:ξ∉xo then
  ∏ k:Fin 4,∏ l:Fin 4,
   let wk:=I^k.val*qU (-(1+ξ^4))
   have hwk:wk^4=-(1+ξ^4):=by
    rw[XV,hIp,XW,qx (qq hξ).2.1]
   let hp:=(qq hξ).2.2 wk hwk;let sk:=I^l.val*qU (qe 1 1 wk/qe 0 1 wk)
   Y ξ wk sk (by linear_combination hwk) hp.2.1 hp.2.2
    (by rw[XV,hIp,XW,qx (QW hp.2.2 hp.2.1)])
  else 0
 have az:∀{ξ:ℂ}(hξ:ξ∉xo) (W:Fin 4→ℂ) (S:Fin 4→Fin 4→ℂ) (hW:∀ k,W k^4=-(1+ξ^4)) (ag:QO W) (hS:∀ k l,S k l^4=qe 1 1 (W k)/qe 0 1 (W k)) (af:∀ k,QO (S k)),P ξ=∏ k:Fin 4,∏ l:Fin 4,
    let hp:=(qq hξ).2.2 (W k) (hW k)
    Y ξ (W k) (S k l) (by linear_combination hW k) hp.2.1 hp.2.2 (hS k l):=by
  intro ξ hξ W S hW ag hS af;set w₀:=qU (-(1+ξ^4));have hw₀p:w₀^4=-(1+ξ^4):=qx (qq hξ).2.1;have hw₀:w₀≠0:=((qq hξ).2.2 w₀ hw₀p).1
  have a7:∀ k,∃ a:Fin 4,W k=I^a.val*w₀ :=
   fun k=>xK hw₀ ((hW k).trans hw₀p.symm)
  let eW:Fin 4 ≃ Fin 4:=Equiv.ofBijective (fun k=>(a7 k).choose) (Finite.injective_iff_bijective.mp fun i j h=>ag
    (by rw[(a7 i).choose_spec,(a7 j).choose_spec,h]))
  simp only[P,Zb hξ]
  refine(Equiv.prod_comp eW _).symm.trans (Xj rfl fun k _=>?_)
  have a9:I^(eW k).val*w₀=W k:=((a7 k).choose_spec).symm;have ac:=(qq hξ).2.2 (W k) (hW k);set a2:=qU (qe 1 1 (W k)/qe 0 1 (W k))
  have a3:a2^4=qe 1 1 (W k)/qe 0 1 (W k) :=
   qx (QW ac.2.2 ac.2.1)
  have ao:a2≠0:=qZ ac.2.1 ac.2.2 a3
  have a6:∀ l,∃ b:Fin 4,S k l=I^b.val*a2 :=
   fun l=>xK ao ((hS k l).trans a3.symm)
  let eS:Fin 4 ≃ Fin 4:=Equiv.ofBijective (fun l=>(a6 l).choose) (Finite.injective_iff_bijective.mp fun i j h=>af k
    (by rw[(a6 i).choose_spec,(a6 j).choose_spec,h]))
  refine(Equiv.prod_comp eS _).symm.trans (Xj rfl fun l _=>?_)
  have ap:I^(eS l).val*a2=S k l:=((a6 l).choose_spec).symm;exact Xa (fun q=>ξ^d*R0 q) (xJ rfl rfl a9 (by rw[a9];exact ap))
 have ah:∀(u₀ w₀ s₀:ℂ) (hf₀:u₀^4+1^4+w₀^4=0) (hl0₀:qe 0 1 w₀≠0) (hl1₀:qe 1 1 w₀≠0) (hs₀:s₀^4=qe 1 1 w₀/qe 0 1 w₀) (hw₀:w₀≠0),
   let p:=C1.gen u₀ 1 w₀ s₀ (ZC rfl) hf₀ hl0₀ hl1₀ hs₀;let P':=qr p
   ∀ z∈vM (0:ℂ) P'.qQ,u₀+z≠0 →∃(hu:(u₀+z)^4=-(1+P'.f1 z^4)) (h0:qe 0 1 (P'.f1 z)≠0) (h1:qe 1 1 (P'.f1 z)≠0) (hs:P'.f2 z^4=qe 1 1 (P'.f1 z)/qe 0 1 (P'.f1 z)),Y (u₀+z) (P'.f1 z) (P'.f2 z) hu h0 h1 hs =
      σ.coeff p z*(P'.f1 z^3)^d:=by
  intro u₀ w₀ s₀ hf₀ hl0₀ hl1₀ hs₀ hw₀ p P' z hz c9;have hsp:=P'.xI;dsimp only[p] at hsp;rw[Z9 rfl,Z9 hw₀] at hsp;rcases hsp.2.2 z hz with⟨hf,hl0,hl1,hs,heq⟩
  refine⟨by linear_combination hf,hl0,hl1,hs,?_⟩
  have hF3:P'.F z 3=u₀+z:=by
   rcases P'.xz z hz with⟨c,_,hce⟩
   have hc1:c=1:=by
    have:=Xb hce 1;rw[heq] at this;have hf1:P'.F z 1=1:=P'.F1 z hz (by simp[p,q4]);simp only[q4,Xe,Xd,XZ,vU,Xc,hf1,XX] at this;exact this.symm
   have:=Xb hce 3;rw[heq,hc1,one_smul] at this;simpa[q4] using this.symm
  dsimp only[Y,R0];have c5:qw (u₀+z) (P'.f1 z) (P'.f2 z) (by linear_combination hf) hl0 hl1 hs=(q5.q3 p).symm z:=heq.symm;rw[c5,xp σ (xx 0 d) p hz,zc]
  change(u₀+z)^d*(σ.coeff p z/ql 0 p z^d)=_
  dsimp only[ql,p,qD];rw[Z9 rfl,Z9 hw₀,XW];change(u₀+z)^d*(σ.coeff p z/(P'.F z 3/P'.f1 z^3)^d)=_;rw[hF3,J4,div_div_eq_mul_div,XA _ (QU d c9)]
 have au:∀{ξ₀:ℂ}(hnb:ξ₀∉xo) (w₀:ℂ) (hw₀p:w₀^4=-(1+ξ₀^4)),
   let O (k:Fin 4):=qU (qe 1 1 (I^k.val*w₀) /qe 0 1 (I^k.val*w₀))
   let o (k l:Fin 4):C1 :=
    have hwk:(I^k.val*w₀)^4=-(1+ξ₀^4):=by
     rw[XV,hIp,XW,hw₀p]
    let hp:=(qq hnb).2.2 _ hwk
    qw ξ₀ (I^k.val*w₀) (I^l.val*O k)
     (by linear_combination hwk) hp.2.1 hp.2.2
     (by rw[XV,hIp,XW,qx (QW hp.2.2 hp.2.1)])
   P=ᶠ[vP ξ₀] fun ξ=>∏ k:Fin 4,∏ l:Fin 4,
    σ.coeff (o k l) (ξ-ξ₀)*((qr (o k l)).f1 (ξ-ξ₀)^3)^d:=by
  intro ξ₀ hnb w₀ hw₀p O o;have hw₀:w₀≠0:=((qq hnb).2.2 w₀ hw₀p).1
  have hwk:∀ k:Fin 4,(I^k.val*w₀)^4=-(1+ξ₀^4) :=
   fun k=>by rw[XV,hIp,XW,hw₀p]
  let Pkl (k l:Fin 4):=qr (o k l)
  have hf0:∀ k l,(Pkl k l).f1 0=I^k.val*w₀ ∧
    (Pkl k l).f2 0=I^l.val*O k:=fun k l=>by
   have h:=(Pkl k l).xI;dsimp only[o,qw] at h;rw[Z9 rfl,Z9 ((qq hnb).2.2 _ (hwk k)).1] at h;exact⟨h.1,h.2.1⟩
  have am:∀ k l,∀ᶠ ξ in vP ξ₀,(Pkl k l).f1 (ξ-ξ₀)=(Pkl k 0).f1 (ξ-ξ₀):=by
   intro k l;have hca:∀ m,Qu (fun ξ=>(Pkl k m).f1 (ξ-ξ₀)) ξ₀:=fun m =>zE ((Pkl k m).zb.continuousOn.continuousAt (vL (Qe (Pkl k m).qn)));have hrad:∀ m,∀ᶠ ξ in vP ξ₀,ξ-ξ₀∈vM 0 (Pkl k m).qQ:=fun m =>k1 (Qf (0:ℂ) (Pkl k m).qn);have h0eq:(Pkl k l).f1 0=(Pkl k 0).f1 0:=(hf0 k l).1.trans (hf0 k 0).1.symm
   have b2:∀ᶠ ξ in vP ξ₀,
     ‖(Pkl k l).f1 (ξ-ξ₀)-(Pkl k 0).f1 (ξ-ξ₀)‖<‖w₀‖/2:=by
    have h00:(Pkl k l).f1 (ξ₀-ξ₀)-(Pkl k 0).f1 (ξ₀-ξ₀)=0:=by simp[h0eq]
    have b5:‖(Pkl k l).f1 (ξ₀-ξ₀)-(Pkl k 0).f1 (ξ₀-ξ₀)‖<‖w₀‖/2:=by rw[h00,Zq];exact XS (X2.mpr hw₀)
    exact((hca l).sub (hca 0)).norm.tendsto.eventually (gt_mem_nhds b5)
   have hn0:∀ᶠ ξ in vP ξ₀,‖w₀‖/2<‖(Pkl k 0).f1 (ξ-ξ₀)‖:=by
    have bn:‖(Pkl k 0).f1 (ξ₀-ξ₀)‖=‖w₀‖:=by simp[(hf0 k 0).1]
    have bh:‖w₀‖/2<‖(Pkl k 0).f1 (ξ₀-ξ₀)‖:=by rw[bn];exact ZT (X2.mpr hw₀)
    exact(hca 0).norm.tendsto.eventually (lt_mem_nhds bh)
   filter_upwards[hrad l,hrad 0,b2,hn0] with ξ c8 hr0 c4 hgt
   have bj:∀ m (hm:ξ-ξ₀∈vM 0 (Pkl k m).qQ),
     (Pkl k m).f1 (ξ-ξ₀)^4=-(1+ξ^4):=fun m hm=>by
    have h:=(Pkl k m).xI;dsimp only[o,qw] at h;rw[Z9 rfl,Z9 ((qq hnb).2.2 _ (hwk k)).1] at h;rcases h.2.2 _ hm with⟨hf,_,_,_,_⟩;rw[Q3] at hf;linear_combination hf
   rcases xK ((Pkl k 0).xD _ hr0) ((bj l c8).trans (bj 0 hr0).symm) with⟨a,ha⟩
   by_cases ha0:a=0
   · subst ha0;simpa using ha
   ·
    exfalso;rw[ha,show I^a.val*(Pkl k 0).f1 (ξ-ξ₀)-(Pkl k 0).f1 (ξ-ξ₀) =
     (I^a.val-1)*(Pkl k 0).f1 (ξ-ξ₀) by ring,Zl] at c4
    have hge:(1:ℝ)≤‖I^a.val-1‖:=by
     have:=qO (j:=a) (k:=0) ha0
     rwa[qc,qc,J8,pow_zero,XW,←sub_one_mul,Zl,ke,XX] at this
    nlinarith[X3 ((Pkl k 0).f1 (ξ-ξ₀))]
  have ab:∀ᶠ ξ in vP ξ₀,QO (fun k=>(Pkl k 0).f1 (ξ-ξ₀)):=by
   have hp:∀ j k:Fin 4,j≠k→∀ᶠ ξ in vP ξ₀,
     (Pkl j 0).f1 (ξ-ξ₀)≠(Pkl k 0).f1 (ξ-ξ₀):=fun j k hjk =>
    km (zE ((Pkl j 0).zb.continuousOn.continuousAt (vL (Qe (Pkl j 0).qn)))) (zE ((Pkl k 0).zb.continuousOn.continuousAt (vL (Qe (Pkl k 0).qn)))) fun h=>hjk (jK hw₀ (by simpa only[XR,(hf0 j 0).1,(hf0 k 0).1] using h))
   filter_upwards[X8.mpr fun j=>X8.mpr fun k =>
    if h:j=k then ZH fun _ h'=>absurd h h'
    else (hp j k h).mono fun _ h _=>h] with ξ h j k heq
   by_contra hne;exact h j k hne heq
  have aa:∀ k,∀ᶠ ξ in vP ξ₀,
    QO (fun l=>(Pkl k l).f2 (ξ-ξ₀)):=fun k=>by
   have hp0:=(qq hnb).2.2 _ (hwk k);have hsne:O k≠0:=qZ hp0.2.1 hp0.2.2 (qx (QW hp0.2.2 hp0.2.1))
   have hp:∀ i j:Fin 4,i≠j→∀ᶠ ξ in vP ξ₀,
     (Pkl k i).f2 (ξ-ξ₀)≠(Pkl k j).f2 (ξ-ξ₀):=fun i j hij =>
    km (zE ((Pkl k i).jM.continuousOn.continuousAt (vL (Qe (Pkl k i).qn)))) (zE ((Pkl k j).jM.continuousOn.continuousAt (vL (Qe (Pkl k j).qn)))) fun h=>hij (jK hsne (by simpa only[XR,(hf0 k i).2,(hf0 k j).2] using h))
   filter_upwards[X8.mpr fun i=>X8.mpr fun j =>
    if h:i=j then ZH fun _ h'=>absurd h h'
    else (hp i j h).mono fun _ h _=>h] with ξ h i j heq
   by_contra hne;exact h i j hne heq
  filter_upwards[(xo.finite_toSet.isClosed.isOpen_compl).mem_nhds hnb,X8.mpr fun k=>X8.mpr fun l =>
    k1 (Qf (0:ℂ) (Pkl k l).qn),
   X8.mpr fun k=>X8.mpr fun l=>am k l,
   ab,X8.mpr aa] with ξ hξb hzb hfeq ca hsi
  have hadd:ξ₀+(ξ-ξ₀)=ξ:=Q3 ξ₀ ξ
  have hft:∀ k l:Fin 4,∃(hu':(ξ₀+(ξ-ξ₀))^4=-(1+((Pkl k l).f1 (ξ-ξ₀))^4)) (bf:qe 0 1 ((Pkl k l).f1 (ξ-ξ₀))≠0) (bg:qe 1 1 ((Pkl k l).f1 (ξ-ξ₀))≠0) (hs':((Pkl k l).f2 (ξ-ξ₀))^4=qe 1 1 ((Pkl k l).f1 (ξ-ξ₀))/qe 0 1 ((Pkl k l).f1 (ξ-ξ₀))),Y (ξ₀+(ξ-ξ₀)) ((Pkl k l).f1 (ξ-ξ₀)) ((Pkl k l).f2 (ξ-ξ₀)) hu' bf bg hs' =
     σ.coeff (o k l) (ξ-ξ₀)*((Pkl k l).f1 (ξ-ξ₀)^3)^d:=fun k l=>by
   have hp0:=(qq hnb).2.2 _ (hwk k)
   exact ah ξ₀ (I^k.val*w₀) (I^l.val*O k)
    (by linear_combination hwk k) hp0.2.1 hp0.2.2
    (by rw[XV,hIp,XW,qx (QW hp0.2.2 hp0.2.1)]) hp0.1
    (ξ-ξ₀) (hzb k l) (by rw[hadd];exact(qq hξb).1)
  have hW:∀ k,(Pkl k 0).f1 (ξ-ξ₀)^4=-(1+ξ^4):=fun k=>by
   have:=(hft k 0).choose;rw[hadd] at this;linear_combination this
  have hS:∀ k l,(Pkl k l).f2 (ξ-ξ₀)^4 =
    qe 1 1 ((Pkl k 0).f1 (ξ-ξ₀))/qe 0 1 ((Pkl k 0).f1 (ξ-ξ₀)):=fun k l=>by
   rw[←hfeq k l];exact(hft k l).choose_spec.choose_spec.choose_spec.choose
  rw[az hξb (fun k=>(Pkl k 0).f1 (ξ-ξ₀)) (fun k l=>(Pkl k l).f2 (ξ-ξ₀)) hW ca hS hsi]
  refine Xj rfl fun k _=>Xj rfl fun l _=>?_
  have hsp:=(hft k l).choose_spec.choose_spec.choose_spec.choose_spec;rw[←hsp];dsimp only[Y];congr 1
  · rw[hadd]
  · congr 1;exact xJ hadd.symm rfl (hfeq k l).symm rfl
 have hP_holo:Qr ℂ P ((xo:Set ℂ)ᶜ):=fun ξ₀ hξ₀=>by
  have hnb:ξ₀∉xo:=hξ₀;have hev:=au hnb (qU (-(1+ξ₀^4))) (qx (qq hnb).2.1);dsimp only at hev
  exact((Qq.fun_finsetProd fun k _=>Qq.fun_finsetProd fun l _ =>(k0 ((σ.zo _).differentiableAt (vL (Qe (q5.qn _))))).mul
    (((k0 (((qr _).zb.differentiableOn (by simp)).differentiableAt
     (vL (Qe (qr _).qn)))).pow 3).pow d)
   ).congr_of_eventuallyEq hev).differentiableWithinAt
 have hne0:∀ q∈{q:C1|(1/4:ℝ)*‖q4 q 1‖≤‖q4 q 0‖},(xx 0 d).coeff q 0≠0:=by
  intro q hq;rw[zc 0 d q 0];exact QU d (k9 ((zI (1/4) (by norm_num)).2 q hq))
 rcases jm σ (xx 0 d) (zI (1/4) (by norm_num)).1 hne0
  with⟨M,hM0,hMbdd⟩
 have a5:∀{ξ w s:ℂ}{hu h0 h1 hs},(1/2:ℝ)≤‖ξ‖ →
   ‖R0 (qw ξ w s hu h0 h1 hs)‖≤M:=fun {ξ} _ _ _ _ _ _ hξ =>
  hMbdd _ (by change(1/4:ℝ)*‖(1:ℂ)^2‖≤‖ξ^2‖;simp only[XZ,Zp,Zn];nlinarith)
 have al:∃ D B:ℝ,0<D∧0≤B∧∀(ξ w s:ℂ) (hξ:ξ∉xo) (hu:ξ^4=-(1+w^4)) (h0:qe 0 1 w≠0) (h1:qe 1 1 w≠0) (hs:s^4=qe 1 1 w/qe 0 1 w),‖ξ‖<D →
   ‖Y ξ w s hu h0 h1 hs‖≤B:=by
  have hpt:∀ p:C1,q4 p 0=0→∃ V:Set C1,QN V∧p∈V ∧∃ Bp:ℝ,0≤Bp∧∀(ξ w s:ℂ) (hu:ξ^4=-(1+w^4)) (h0:qe 0 1 w≠0) (h1:qe 1 1 w≠0) (hs:s^4=qe 1 1 w/qe 0 1 w),
     ξ≠0→qw ξ w s hu h0 h1 hs∈V→‖Y ξ w s hu h0 h1 hs‖≤Bp:=by
   intro p an;let Q:=qr p;set ρ:=Q.qQ/2;have hρp:0<ρ:=XS Q.qn
   have hsub:Qi (0:ℂ) ρ⊆vM 0 Q.qQ :=
    closedBall_subset_ball (ZT Q.qn)
   have hcb:Qt (fun z=>‖σ.coeff p z*(Q.f1 z^3)^d‖)
     (Qi 0 ρ) :=
    (((σ.zo p).continuousOn.mono hsub).mul (((Q.zb.continuousOn.mono hsub).pow 3).pow d)).norm
   rcases(Qm (0:ℂ) ρ).exists_isMaxOn ⟨0,mem_closedBall_self hρp.le⟩ hcb with⟨zm,_,hzm⟩;let V:=Q.e.source∩Q.e ⁻¹' vM 0 ρ;have hVo:QN V:=Q.e.continuousOn_toFun.isOpen_inter_preimage Q.e.open_source Qg;have hpV:p∈V:=⟨Q.xP,by simp[Q.xR,hρp]⟩
   refine⟨V,hVo,hpV,‖σ.coeff p zm*(Q.f1 zm^3)^d‖,X3 _,fun ξ w s hu h0 h1 hs hξ0 b4=>?_⟩
   set z:=Q.e (qw ξ w s hu h0 h1 hs)
   have hzb:z∈vM (0:ℂ) Q.qQ :=
    Qd (half_le_self Q.qn.le) b4.2
   have hsym:Q.e.symm z=qw ξ w s hu h0 h1 hs:=Q.e.left_inv b4.1
   have hval:Y ξ w s hu h0 h1 hs=σ.coeff p z*(Q.f1 z^3)^d:=by
    have hF3:Q.F z 3=ξ∧Q.f1 z=w:=by
     have hsp:=Q.xI
     cases p with
     | gen u₀ v₀ w₀ s₀ hn hf₀ _ _ _ =>
      rcases hn with rfl|⟨rfl,rfl⟩
      ·
       have hu₀:u₀=0:=by simpa[q4] using an
       subst hu₀;have hw₀:w₀≠0:=fun h=>by simp[h] at hf₀
       dsimp only at hsp;rw[Z9 rfl,Z9 hw₀] at hsp;rcases hsp.2.2 z hzb with⟨_,_,_,_,h'⟩;have heq:=h'.symm.trans hsym;simp only[qw,ZN] at heq
       injection heq with hzu _ hfw _
       rcases Q.xz z hzb with⟨c,_,hce⟩
       have hc1:c=1:=by
        have:=Xb hce 1;rw[hsym] at this;have hf1:Q.F z 1=1:=Q.F1 z hzb (by simp[q4]);simp only[qw,q4,Xe,Xd,XZ,vU,Xc,hf1,XX] at this;exact this.symm
       have h3:=Xb hce 3;rw[hsym,hc1,one_smul] at h3;exact⟨by simpa[qw,q4] using h3.symm,hfw⟩
      ·
       have hu₀:u₀=0:=by simpa[q4] using an
       simp[hu₀] at hf₀
     | z7 _ _ =>
      have hz0:z≠0:=fun h=>by
       have h0:=(Xa Q.e.symm h).trans ((Xa Q.e.symm Q.xR.symm).trans (Q.e.left_inv Q.xP));exact nomatch hsym.symm.trans h0
      rcases(hsp.2.2.1 z hzb).2.2 hz0 with⟨_,_,_,_,h'⟩;have heq:=h'.symm.trans hsym;injection heq with hzu _ hfw _
      rcases Q.xz z hzb with⟨c,_,hce⟩
      have hc1:c=1:=by
       have:=Xb hce 1;rw[hsym] at this;have hf1:Q.F z 1=1:=Q.F1 z hzb (by simp[q4]);simp only[qw,q4,Xe,Xd,XZ,vU,Xc,hf1,XX] at this;exact this.symm
      have h3:=Xb hce 3;rw[hsym,hc1,one_smul] at h3;exact⟨by simpa[qw,q4] using h3.symm,hfw⟩
     | z8 _ _ =>
      have hz0:z≠0:=fun h=>by
       have h0:=(Xa Q.e.symm h).trans ((Xa Q.e.symm Q.xR.symm).trans (Q.e.left_inv Q.xP));exact nomatch hsym.symm.trans h0
      rcases(hsp.2.2.1 z hzb).2.2 hz0 with⟨_,_,_,_,h'⟩;have heq:=h'.symm.trans hsym;injection heq with hzu _ hfw _
      rcases Q.xz z hzb with⟨c,_,hce⟩
      have hc1:c=1:=by
       have:=Xb hce 1;rw[hsym] at this;have hf1:Q.F z 1=1:=Q.F1 z hzb (by simp[q4]);simp only[qw,q4,Xe,Xd,XZ,vU,Xc,hf1,XX] at this;exact this.symm
      have h3:=Xb hce 3;rw[hsym,hc1,one_smul] at h3;exact⟨by simpa[qw,q4] using h3.symm,hfw⟩
    dsimp only[Y,R0];rw[show qw ξ w s hu h0 h1 hs=(q5.q3 p).symm z from hsym.symm,xp σ (xx 0 d) p hzb,zc]
    have hc0:ql 0 p z=ξ/Q.f1 z^3:=by
     have h3e:=hF3.1
     cases p with
     | gen u₀ v₀ w₀ s₀ hn hf₀ _ _ _ =>
      rcases hn with rfl|⟨rfl,rfl⟩
      ·
       have hu₀:u₀=0:=by simpa[q4] using an
       have hw₀:w₀≠0:=fun h=>by simp[hu₀,h] at hf₀
       dsimp only[ql,qD,Xd];rw[Z9 rfl,Z9 hw₀,XW];change Q.F z 3/Q.f1 z^3=_;rw[h3e]
      ·
       have hu₀:u₀=0:=by simpa[q4] using an
       simp[hu₀] at hf₀
     | z7 _ _=>dsimp only[ql,qD,Xd];change Q.F z 3/Q.f1 z^3=_;rw[h3e]
     | z8 _ _=>dsimp only[ql,qD,Xd];change Q.F z 3/Q.f1 z^3=_;rw[h3e]
    change ξ^d*(σ.coeff p z/ql 0 p z^d)=_;rw[hc0,J4,div_div_eq_mul_div,XA _ (QU d hξ0)]
   rw[hval];exact hzm (ball_subset_closedBall b4.2)
  let K0:Set C1:={p|q4 p 0=0}
  have b7:QM K0:=by
   have he:K0={p|q4 p 0≠0}ᶜ:=by ext p;simp[K0]
   rw[he];exact(zz 0).isClosed_compl
  choose V hVo hpV Bp b6 bp using fun p:K0=>hpt p.1 p.2
  rcases b7.isCompact.elim_finite_subcover (fun p:K0=>V p) (fun p=>hVo p) (fun p hp=>Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hpV ⟨p,hp⟩⟩) with⟨F,ae⟩
  let U:Set C1:=⋃ p∈F,V p;have hUo:QN U:=isOpen_biUnion fun p _=>hVo p
  have hFne:F.Nonempty:=by
   have hp1:jE∈K0:=by simp[K0,jE,q4]
   rcases Set.mem_iUnion₂.mp (ae hp1) with⟨i,hi,_⟩;exact⟨i,hi⟩
  let B:ℝ:=F.sup' hFne Bp;rcases hFne with⟨i0,c2⟩;have aw:0≤B:=(b6 i0).trans (Finset.le_sup' Bp c2)
  have hδ:∃ D:ℝ,0<D∧∀(ξ w s:ℂ) (hu:ξ^4=-(1+w^4)) (h0:qe 0 1 w≠0) (h1:qe 1 1 w≠0) (hs:s^4=qe 1 1 w/qe 0 1 w),
    ‖ξ‖<D→qw ξ w s hu h0 h1 hs∈U:=by
   let fn (p:C1):ℝ:=‖xN p 0 0‖
   have bc:Qv fn :=
    ((Xv 0).comp ((Xv 0).comp qT.continuous)).norm
   have ai:∀ p∈Uᶜ,0<fn p:=fun p hp=>by
    have h0c:q4 p 0≠0:=fun h=>hp (ae h);exact X2.mpr (QW (QV h0c (star_ne_zero.mpr h0c)) (ZG.mpr (ZW (xX (za p)))))
   rcases Uᶜ.eq_empty_or_nonempty with he|hne
   ·
    exact⟨1,ZX,fun _ _ _ _ _ _ _ _=>by
     by_contra h;rw[←Set.mem_compl_iff,he] at h;exact h⟩
   ·
    rcases hUo.isClosed_compl.isCompact.exists_isMinOn hne bc.continuousOn with⟨pm,c6,hm⟩
    have c3:0<fn pm:=ai pm c6;set r1:ℝ:=min 1 (fn pm);set r0:ℝ:=min (1/2) r1;have ba:0<r0:=ZS (by norm_num) (ZS ZX c3)
    refine⟨r0,ba,fun ξ w s hu h0 h1 hs hlt=>?_⟩
    by_contra hnot;have hge:fn pm≤fn (qw ξ w s hu h0 h1 hs):=hm hnot;set q:=qw ξ w s hu h0 h1 hs
    have hns:(1:ℝ)≤qz (q4 q):=by
     have:‖q4 q 1‖^2≤∑ i:Fin 10,‖q4 q i‖^2 :=
      single_le_sum (f:=fun i:Fin 10=>‖q4 q i‖^2)
       (fun _ _=>ZZ _) (Xl (1:Fin 10))
     simpa[qz,q,qw,q4] using this
    have h1:‖ξ‖<1:=Z2 hlt ((XF (1/2) r1).trans (XE 1 (fn pm)));have hlt2:‖ξ‖<fn pm:=Z2 hlt ((XF (1/2) r1).trans (XF 1 (fn pm)))
    have hle:fn q≤‖ξ‖:=by
     have bx:fn q=‖ξ‖^4/qz (q4 q):=by
      dsimp only[fn,xN,xj];rw[Zm,Zl,RCLike.norm_conj,norm_real,Real.norm_eq_abs,abs_of_nonneg (ZY.trans hns)];have hq0:q4 q 0=ξ^2:=rfl;rw[hq0,Zn];ring
     rw[bx]
     have bo:‖ξ‖^4≤‖ξ‖:=by
      have hn:=X3 ξ;have hs1:‖ξ‖^2≤1:=by nlinarith
      have hs2:‖ξ‖^2≤‖ξ‖:=by nlinarith
      nlinarith
     exact(div_le_self (by positivity) hns).trans bo
    linarith
  rcases hδ with⟨D,a1,aq⟩
  refine⟨D,B,a1,aw,fun ξ w s hξ hu h0 h1 hs hlt=>?_⟩
  rcases Set.mem_iUnion₂.mp (aq ξ w s hu h0 h1 hs hlt) with⟨i,hi,bu⟩;exact(bp i ξ w s hu h0 h1 hs (qq hξ).1 bu).trans (Finset.le_sup' Bp hi)
 rcases al with⟨D,B,a1,aw,ax⟩
 have hP_rem:∀ b∈xo,
   vR (fun ξ:ℂ=>(ξ-b)*P ξ) (vQ b {b}ᶜ) (vP 0):=by
  intro b hb
  have hbdd:∃ K:ℝ,0≤K∧∀ᶠ ξ in vQ b {b}ᶜ,‖P ξ‖≤K:=by
   rcases(xi b).mp hb with rfl|hb4
   ·
    refine⟨B^16,J0 aw 16,?_⟩
    filter_upwards[Ze,
     Zd (Qf (0:ℂ) (ZS a1 (by norm_num:(0:ℝ)<1/2)))]
     with ξ hne hlt
    have av:‖ξ‖<min D (1/2):=by simpa only[Qh,Z6] using hlt
    have hnb:ξ∉xo:=by
     rw[xi,not_or];refine⟨hne,fun h4=>?_⟩
     rcases x3 h4 with⟨k,rfl⟩;rw[x4] at av;linarith[XF D (1/2)]
    simp only[P,Zb hnb,norm_prod]
    calc
     ∏ k:Fin 4,∏ l:Fin 4,‖Y ξ _ _ _ _ _ _‖
      ≤ ∏ _k:Fin 4,∏ _l:Fin 4,B:=Zv (fun _ _ =>Q2 fun _ _=>X3 _) fun k _ =>Zv (fun _ _=>X3 _) fun l _ =>ax _ _ _ hnb _ _ _ _ (Z2 av (XE _ _))
     _=B^16:=by simp[←XY]
   ·
    refine⟨(2^d*M)^16,by positivity,?_⟩
    rcases x3 hb4 with⟨kb,rfl⟩
    filter_upwards[Ze,
     Zd (Qf (qc kb) (by norm_num:(0:ℝ)<1/2))]
     with ξ hne hlt
    have b0:‖ξ-qc kb‖<1/2:=by simpa[X6] using hlt
    have h1:=Zr ξ (qc kb);have h2:=Zr (qc kb) ξ;rw[X4] at h2;rw[x4] at h1 h2
    have hnb:ξ∉xo:=by
     rw[xi,not_or];refine⟨fun h=>by rw[h,ZL,Zo,x4] at b0;linarith,fun h4=>?_⟩
     rcases x3 h4 with⟨j,rfl⟩;have hj:j≠kb:=fun h=>hne (show qc j=qc kb by rw[h]);have hge:=qO hj;linarith
    simp only[P,Zb hnb,norm_prod]
    calc
     ∏ k:Fin 4,∏ l:Fin 4,‖Y ξ _ _ _ _ _ _‖
      ≤ ∏ _k:Fin 4,∏ _l:Fin 4,(2^d*M):=Zv
        (fun _ _=>Q2 fun _ _=>X3 _) fun k _ =>
        Zv (fun _ _=>X3 _) fun l _=>by
         dsimp only[Y];rw[Zl,Zn]
         exact mul_le_mul (Zh (X3 _) (by linarith) d)
          (a5 (by linarith)) (X3 _) (by positivity)
     _=(2^d*M)^16:=by simp[←XY]
  rcases hbdd with⟨K,_,hK⟩;rw[Metric.tendsto_nhds];intro ε hε
  filter_upwards[hK,Zd
   (Qf b (ZQ hε (by positivity:0<max K 0+1)))]
   with ξ hle hlt
  rw[Z6,Zl];have b0:‖ξ-b‖<ε/(max K 0+1):=by simpa[X6] using hlt
  have bt:‖P ξ‖≤max K 0+1:=by linarith[Qa K 0]
  calc
   ‖ξ-b‖*‖P ξ‖≤‖ξ-b‖*(max K 0+1) :=
     Zi bt (X3 _)
   _<ε:=(lt_div_iff₀ (by positivity)).mp b0
 rcases qW xo hP_holo hP_rem with⟨F,hFd,hFeq⟩
 have ay:∀ ξ:ℂ,2≤‖ξ‖→‖F ξ‖≤M^16*‖ξ‖^(16*d):=fun ξ hξ=>by
  have hnb:ξ∉xo:=by
   rw[xi,not_or];refine⟨fun h=>by simp[h] at hξ;linarith,fun h4=>?_⟩
   rcases x3 h4 with⟨k,rfl⟩;rw[x4] at hξ;linarith
  rw[hFeq ξ hnb];simp only[P,Zb hnb,norm_prod]
  calc
   ∏ k:Fin 4,∏ l:Fin 4,‖Y ξ _ _ _ _ _ _‖
    ≤ ∏ _k:Fin 4,∏ _l:Fin 4,(‖ξ‖^d*M):=Zv
      (fun _ _=>Q2 fun _ _=>X3 _) fun k _ =>
      Zv (fun _ _=>X3 _) fun l _=>by
       dsimp only[Y];rw[Zl,Zn];exact Zi (a5 (by linarith)) (by positivity)
   _=M^16*‖ξ‖^(16*d):=by
     simp only[Zt,card_univ,Zx,←XY,XV];ring
 have ad:(1:ℂ)∉xo:=by rw[xi];norm_num
 have hw1:qU (-2)^4=-(1+(1:ℂ)^4):=by
  rw[qx (by norm_num:(-2:ℂ)≠0)];norm_num
 let O (k:Fin 4):=qU (qe 1 1 (I^k.val*qU (-2)) /qe 0 1 (I^k.val*qU (-2)))
 let o (k l:Fin 4):C1 :=
  have hwk:(I^k.val*qU (-2))^4=-(1+(1:ℂ)^4):=by
   rw[XV,hIp,XW,hw1]
  let hp:=(qq ad).2.2 _ hwk
  qw 1 (I^k.val*qU (-2)) (I^l.val*O k)
   (by linear_combination hwk) hp.2.1 hp.2.2
   (by rw[XV,hIp,XW,qx (QW hp.2.2 hp.2.1)])
 have bi:o 0 0=zx:=by simp[o,O,zx,qw]
 let J (k l:Fin 4) (ξ:ℂ):ℂ :=
  σ.coeff (o k l) (ξ-1)*((qr (o k l)).f1 (ξ-1)^3)^d
 have a4:F=ᶠ[vP (1:ℂ)] fun ξ=>∏ k:Fin 4,∏ l:Fin 4,J k l ξ:=by
  have bs:F=ᶠ[vP (1:ℂ)] P:=by
   filter_upwards[(xo.finite_toSet.isClosed.isOpen_compl).mem_nhds ad] with ξ hξ;exact hFeq ξ hξ
  exact bs.trans (au ad (qU (-2)) hw1)
 have a0:∀ k l,QC ℂ (J k l) 1:=fun k l=>by
  have h0b:(1:ℂ)-1∈vM 0 (qr (o k l)).qQ :=
   by simpa using Qe (x:=(0:ℂ)) (qr (o k l)).qn
  have hs:QC ℂ (fun ξ=>σ.coeff (o k l) (ξ-1)) 1 :=
   QC.comp (((σ.zo (o k l)).analyticOnNhd Qg) _ h0b) (J9.sub Ja)
  have hf:QC ℂ (fun ξ=>(qr (o k l)).f1 (ξ-1)) 1 :=
   QC.comp ((((qr (o k l)).zb.differentiableOn (by simp)).analyticOnNhd Qg) _ h0b)
    (J9.sub Ja)
  exact hs.mul ((hf.pow 3).pow d)
 have hF0:∀ ξ:ℂ,F ξ=0:=by
  have ak:QC ℂ (σ.coeff zx) 0 :=
   ((σ.zo zx).analyticOnNhd Qg) 0 (Qe (q5.qn zx))
  have hdiv:∃ h:ℂ→ℂ,QC ℂ h 0 ∧
    ∀ᶠ z in vP (0:ℂ),σ.coeff zx z=z^(16*d+1)*h z:=by
   have:∀ n:ℕ,(∀ m<n,QT m (σ.coeff zx) 0=0) →∃ h:ℂ→ℂ,QC ℂ h 0 ∧
      ∀ᶠ z in vP (0:ℂ),σ.coeff zx z=z^n*h z:=fun n=>by
    induction n with
    | zero=>intro _;exact⟨σ.coeff zx,ak,by simp⟩
    | succ n ih =>
     intro hj;rcases ih (fun m hm=>hj m (Nat.lt_succ_of_lt hm)) with⟨h,han,hev⟩
     have a8:∀{f₁ f₂:ℂ→ℂ}(m:ℕ),f₁=ᶠ[vP (0:ℂ)] f₂→QT m f₁ 0=QT m f₂ 0:=by
      intro f₁ f₂ m;induction m generalizing f₁ f₂ with
      | zero=>intro he;simpa using he.self_of_nhds
      | succ m cc=>intro he;rw[iteratedDeriv_succ',iteratedDeriv_succ'];exact cc he.deriv
     have hh0:h 0=0:=by
      have hd:=hj n (Nat.lt_succ_self n);rw[a8 n hev] at hd
      have hmul:∀ k:ℕ,∀(q:ℂ→ℂ),QC ℂ q 0 →
        QT k (fun z:ℂ=>z^k*q z) 0=(Nat.factorial k:ℂ)*q 0:=by
       intro k;induction k with
       | zero=>intro q _;simp
       | succ k cb =>
        intro q hq
        have:(fun z:ℂ=>z^(k+1)*q z)=fun z=>z*(z^k*q z):=by
         ext z;ring
        rw[this,iteratedDeriv_succ']
        have bv:vN (fun z=>z*(z^k*q z))=ᶠ[vP 0]
          fun z=>z^k*(((k:ℂ)+1)*q z+z*vN q z):=by
         filter_upwards[hq.eventually_analyticAt] with z hz;have ac:Qz (fun w:ℂ=>w^k) ((k:ℂ)*z^(k-1)) z:=hasDerivAt_pow k z
         have hd1:Qz (fun w:ℂ=>w*(w^k*q w))
           (1*(z^k*q z)+z*((k:ℂ)*z^(k-1)*q z+z^k*vN q z)) z :=
          (Xo z).mul (ac.mul hz.differentiableAt.hasDerivAt)
         rw[hd1.deriv];cases k with|zero=>simp|succ k=>simp[Z1];ring
        have hkk:=a8 k bv
        have c7:QC ℂ (fun z=>((k:ℂ)+1)*q z+z*vN q z) 0 :=
         (Ja.mul hq).add (J9.mul hq.deriv)
        exact(hkk.trans (cb _ c7)).trans (by simp[Nat.factorial_succ];ring)
      exact(X0.mp ((hmul n h han).symm.trans hd)).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
     have bb:QC ℂ (dslope h 0) 0:=by
      rcases Ql.mp han.eventually_analyticAt with⟨r,hrp,hr⟩;have bw:Qr ℂ h (vM 0 r):=fun z hz=>(hr hz).differentiableAt.differentiableWithinAt
      have hdd:Qr ℂ (dslope h 0) (vM 0 r) :=
       (Complex.differentiableOn_dslope (vL (Qe hrp))).mpr bw
      exact(hdd.analyticOnNhd Qg) 0 (Qe hrp)
     refine⟨dslope h 0,bb,hev.mono fun z hz=>?_⟩
     by_cases hz0:z=0
     · subst hz0;simp[hz,hh0]
     ·
      rw[hz,Z1,XQ];congr 1
      rw[dslope_of_ne _ hz0,slope_def_field,ZK,hh0,ZK,XA _ hz0]
   exact this (16*d+1) hjet
  rcases hdiv with⟨h,bd,be⟩;let aj (ξ:ℂ):ℂ:=h (ξ-1)*((qr (o 0 0)).f1 (ξ-1)^3)^d *∏ p∈(Zs:Finset (Fin 4 × Fin 4)).erase (0,0),J p.1 p.2 ξ
  have hrem_ca:Qu aj 1:=by
   have b1:Qu (fun ξ=>h (ξ-1)) 1:=zE bd.continuousAt
   have hf1:Qu (fun ξ=>((qr (o 0 0)).f1 (ξ-1)^3)^d) 1 :=
    ((zE ((qr (o 0 0)).zb.continuousOn.continuousAt (vL (Qe (qr (o 0 0)).qn)))).pow 3).pow d
   exact(b1.mul hf1).mul (show Qu (fun ξ=>∏ p∈(Zs:Finset (Fin 4 × Fin 4)).erase (0,0),J p.1 p.2 ξ) 1 from tendsto_finsetProd _ fun p _=>(a0 p.1 p.2).continuousAt)
  have hF_fac:F=ᶠ[vP (1:ℂ)] fun ξ=>(ξ-1)^(16*d+1)*aj ξ:=by
   have b1:∀ᶠ ξ in vP (1:ℂ),
     σ.coeff zx (ξ-1)=(ξ-1)^(16*d+1)*h (ξ-1) :=
    k1 be
   filter_upwards[a4,b1] with ξ c0 c1;rw[c0,←Finset.prod_product',Finset.univ_product_univ,← Finset.mul_prod_erase Zs (fun p:Fin 4 × Fin 4=>J p.1 p.2 ξ) (Xl (0,0))];dsimp only[J,aj];rw[bi,c1];ring
  let Q0 (ξ:ℂ):ℂ:=F ξ/(ξ-1)^(16*d+1);have b8:Qr ℂ Q0 ({(1:ℂ)}ᶜ):=fun ξ hξ =>(hFd.differentiableAt.div ((Xx.sub (Xy (1:ℂ))).pow _) (QU _ (QY.mpr hξ))).differentiableWithinAt
  have b9:∀ b∈({(1:ℂ)}:Finset ℂ),vR (fun ξ=>(ξ-b)*Q0 ξ) (vQ b {b}ᶜ) (vP 0):=by
   intro b hb;rw[mem_singleton.mp hb]
   have ht:vR (fun ξ:ℂ=>(ξ-1)*aj ξ) (vQ 1 {(1:ℂ)}ᶜ) (vP ((1-1)*aj 1)) :=
    ((Xs.sub (Xt (y:=(1:ℂ)))).mul hrem_ca).continuousWithinAt
   rw[XR,ZP] at ht
   refine ht.congr' ?_
   filter_upwards[Ze,Zd hF_fac] with ξ hne bz;dsimp only[Q0];rw[bz,XB _ (QU _ (QY.mpr hne))]
  rcases qW ({(1:ℂ)}:Finset ℂ) (by simpa using b8) b9 with⟨E,br,ar⟩
  have bq:=xc br fun ε hε=>by
   refine⟨max 2 (2^(16*d+1)*M^16/ε+1),by positivity,fun ξ hξ=>?_⟩
   have h2:(2:ℝ)≤‖ξ‖:=(Qa _ _).trans hξ;have hne:ξ≠1:=fun h=>by rw[h,Zp] at h2;linarith
   have hsub1:‖ξ‖/2≤‖ξ-1‖:=by
    have:=Zr ξ 1;rw[Zp] at this;linarith
   rw[ar ξ (by simpa using hne)];dsimp only[Q0];rw[Zm,Zn]
   calc
    ‖F ξ‖/‖ξ-1‖^(16*d+1)
     ≤ (M^16*‖ξ‖^(16*d))/(‖ξ‖/2)^(16*d+1) :=
      div_le_div₀ (by positivity) (ay ξ h2) (by positivity)
       (Zh (by positivity) hsub1 _)
    _=(2^(16*d+1)*M^16)/‖ξ‖:=by
      rw[J4,Z1];field_simp[show ‖ξ‖≠0 by linarith];ring
    _≤ε:=by
      rw[J3 (by linarith)]
      have hle:2^(16*d+1)*M^16/ε≤‖ξ‖:=by
       linarith[(Qc (2:ℝ) (2^(16*d+1)*M^16/ε+1)).trans hξ]
      linarith[(J3 hε).mp hle]
  intro ξ;by_cases h1:ξ=1
  · subst h1;have h0:=hF_fac.self_of_nhds;dsimp only at h0;rw[h0,XR,zero_pow (by omega),ZP]
  ·
   have:=ar ξ (by simpa using h1);rw[bq ξ] at this
   exact(Q6.mp this.symm).resolve_right (QU _ (QY.mpr h1))
 have hprod0:∀ᶠ ξ in vP (1:ℂ),
   ∏ p:Fin 4 × Fin 4,J p.1 p.2 ξ=0:=by
  filter_upwards[a4] with ξ hξ;rw[hF0 ξ] at hξ;rw[Fintype.prod_prod_type];exact hξ.symm
 have hex0:∀ S:Finset (Fin 4 × Fin 4),(∀ᶠ ξ in vP (1:ℂ),∏ p∈S,J p.1 p.2 ξ=0) →
   ∃ p∈S,∀ᶠ ξ in vP (1:ℂ),J p.1 p.2 ξ=0:=fun S=>by
  induction S using Zw with
  | empty=>intro h;exfalso;exact(QX (α:=ℂ)) (by simpa using h.self_of_nhds)
  | insert a S ha ih =>
   intro h
   have h':∀ᶠ ξ in vP (1:ℂ),J a.1 a.2 ξ*∏ p∈S,J p.1 p.2 ξ=0 :=
    h.mono fun ξ hξ=>by rwa[prod_insert ha] at hξ
   rcases(a0 a.1 a.2).eventually_eq_zero_or_eventually_ne_zero with hz|hnz
   · exact⟨a,Finset.mem_insert_self a S,hz⟩
   ·
    have b3:QC ℂ (fun ξ=>∏ p∈S,J p.1 p.2 ξ) 1:=by
     clear ih h' h ha
     induction S using Zw with
     | empty=>simpa using(Ja:QC ℂ (fun _:ℂ=>(1:ℂ)) 1)
     | insert b T hb iht =>
      have:(fun ξ=>∏ p∈insert b T,J p.1 p.2 ξ)=fun ξ=>J b.1 b.2 ξ*∏ p∈T,J p.1 p.2 ξ:=by ext ξ;exact prod_insert hb
      rw[this];exact(a0 b.1 b.2).mul iht
    have hp0:∀ᶠ ξ in vP (1:ℂ),∏ p∈S,J p.1 p.2 ξ=0:=by
     rcases b3.eventually_eq_zero_or_eventually_ne_zero with h0|hn0
     · exact h0
     ·
      exfalso
      have hf:∀ᶠ ξ in vQ (1:ℂ) {1}ᶜ,False:=by
       filter_upwards[Zd h',hnz,hn0] with ξ hm h1 h2;exact(X0.mp hm).elim h1 h2
      rcases Metric.mem_nhdsWithin_iff.mp hf with⟨ε,hε,bk⟩;exact @bk (1+((ε/2:ℝ):ℂ)) ⟨by simp[Qh,X6,abs_of_pos hε,ZT hε],by simp[ZW hε]⟩
    rcases ih hp0 with⟨p,hp,hpz⟩;exact⟨p,Finset.mem_insert_of_mem hp,hpz⟩
 rcases hex0 Zs hprod0 with⟨⟨k,l⟩,_,hkl0⟩
 have bm:∀ᶠ z in vP (0:ℂ),σ.coeff (o k l) z=0:=by
  have h1:∀ᶠ z in vP (0:ℂ),J k l (1+z)=0 :=
   (((Xt (y:=(1:ℂ))).add Xs:Qu (fun z:ℂ=>1+z) 0).tendsto.eventually (show ∀ᶠ ξ in vP ((1:ℂ)+0),J k l ξ=0 by simpa only[ZM] using hkl0))
  filter_upwards[h1,Qf (0:ℂ) (qr (o k l)).qn] with z hz hzb;dsimp only[J] at hz;rw[add_sub_cancel_left] at hz;exact(X0.mp hz).resolve_right (QU d (QU 3 ((qr (o k l)).xD z hzb)))
 exact xC σ (o k l) bm
private def zW (r:ℕ) (a:Fin (4*r+1)) :
  qm q5 (4*r) :=
 have heq:(4*r-a.val)+a.val=4*r:=Nat.sub_add_cancel (Nat.lt_succ_iff.mp a.2)
 heq▸(xx 0 (4*r-a.val)).mul (xx 1 a.val)
private lemma jI (r:ℕ) (a:Fin (4*r+1)) :
  qs (zW r a) 0:=by
 have heq:(4*r-a.val)+a.val=4*r:=Nat.sub_add_cancel (Nat.lt_succ_iff.mp a.2)
 have hm:qs ((xx 0 (4*r-a.val)).mul (xx 1 a.val)) 0:=by
  simpa using xr (jG rfl (4*r-a.val)) (jG rfl a.val)
 have hc:∀(n:ℕ) (h:n=4*r) (τ:qm q5 n),qs τ 0→qs (h▸τ) 0:=by rintro _ rfl _ h;exact h
 exact hc _ heq _ hm
private def zy:C1:=.gen (qc 0) 0 1 1 (ZD ⟨rfl,rfl⟩)
 (by simp[qA]) (by simp[qe]) (by simp[qe]) (by simp[qe])
private lemma k4 (r:ℕ) {ρ:ℝ}(hρp:0<ρ) (o:ρ≤q5.qQ zy) :QJ ℂ (fun a:Fin (4*r+1) =>
   fun z:vM (0:ℂ) ρ=>(zW r a).coeff zy z.1):=by
 let Q:=qr zy
 have D:∀(a:Fin (4*r+1)) (z:ℂ),z∈vM 0 Q.qQ →(zW r a).coeff zy z =
    ((Q.f1 z^2)⁻¹^(4*r)*(Q.f1 z)⁻¹^a.val)*z^a.val:=fun a z hz=>by
  have heq:(4*r-a.val)+a.val=4*r:=Nat.sub_add_cancel (Nat.lt_succ_iff.mp a.2)
  have hcast:∀(n:ℕ) (h:n=4*r) (τ:qm q5 n),
    (h▸τ:qm q5 (4*r)).coeff zy z=τ.coeff zy z:=by
   rintro _ rfl _;rfl
  have hf1:Q.f1 z≠0:=Q.xD z hz
  have h0:(x8 0).coeff zy z=(Q.f1 z^2)⁻¹:=by
   have he:(x8 0).coeff zy z=Q.f1 z/Q.f1 z^3:=by
    dsimp only[x8,ql,zy];rw[Za (by norm_num:(0:ℂ)≠1)];rfl
   rw[he];have:Q.f1 z^3=Q.f1 z*Q.f1 z^2:=by ring
   rw[this,div_mul_eq_div_div,J5 hf1,one_div]
  have h1:(x8 1).coeff zy z=(Q.f1 z^2)⁻¹*((Q.f1 z)⁻¹*z):=by
   have he:(x8 1).coeff zy z=z/Q.f1 z^3:=by
    dsimp only[x8,ql,zy];rw[Za (by norm_num:(0:ℂ)≠1)];rfl
   rw[he];field_simp[hf1]
  rw[zW,hcast];change(xx 0 _).coeff _ _*(xx 1 _).coeff _ _=_
  rw[zc,zc,h0,h1,XV,XV,←XQ,←pow_add,heq,XQ]
 rw[XJ];intro c hc
 have hpoly:∀ z∈vM (0:ℂ) ρ,
   ∑ a:Fin (4*r+1),c a*(z/Q.f1 z)^a.val=0:=fun z hz=>by
  have hzr:z∈vM 0 Q.qQ:=Qd o hz;have h0:=Xb hc ⟨z,hz⟩;simp only[Xn,vU,Xc,vV,D _ z hzr] at h0
  have O:(∑ a:Fin (4*r+1),c a*(((Q.f1 z^2)⁻¹^(4*r)*(Q.f1 z)⁻¹^a.val)*z^a.val)) =
    (Q.f1 z^2)⁻¹^(4*r)*∑ a:Fin (4*r+1),c a*(z/Q.f1 z)^a.val:=by
   rw[mul_sum];refine Xk rfl fun a _=>?_
   rw[div_eq_mul_inv,XV];ring
  rw[O] at h0;exact(X0.mp h0).resolve_left (QU _ (Zk (QU 2 (Q.xD z hzr))))
 have hk0:∀ k (hk:k<4*r+1),c ⟨k,hk⟩=0:=fun k=>by
  induction k using Nat.strong_induction_on with
  | h k ih =>
   intro hk;let S:Finset (Fin (4*r+1)):=Zs.filter fun a=>k<a.val;let fn (z:ℂ):ℂ:=c ⟨k,hk⟩+(z/Q.f1 z)*∑ a∈S,c a*(z/Q.f1 z)^(a.val-k-1)
   have heq:∀ z∈vM (0:ℂ) ρ,z≠0→fn z=0:=fun z hz hz0=>by
    have hq:z/Q.f1 z≠0:=QW hz0 (Q.xD z (Qd o hz))
    apply Zf (QU k hq)
    dsimp only[fn];rw[ZO,mul_add,←XQ,←Z1,mul_sum,←hpoly z hz];let S0:Finset (Fin (4*r+1)):=Zs.filter fun a=>k≤a.val
    have hsub:∑ a:Fin (4*r+1),c a*(z/Q.f1 z)^a.val =
      ∑ a∈S0,c a*(z/Q.f1 z)^a.val :=
     (vZ (Q1 _) fun a _ ha=>by
      simp only[S0,Xm,Xl,true_and,not_le] at ha;rw[ih a.val ha a.2,ZP]).symm
    have hmem:(⟨k,hk⟩:Fin (4*r+1))∈S0:=by simp[S0]
    have Y:S0.erase ⟨k,hk⟩=S:=by
     ext a;simp only[S0,S,mem_erase,Xm,Xl,true_and];exact⟨fun ⟨hne,hle⟩=>lt_of_le_of_ne hle fun h=>hne (Fin.ext h.symm),fun hlt=>⟨fun h=>(ZW hlt) (Xa Fin.val h),hlt.le⟩⟩
    rw[hsub,←Finset.add_sum_erase S0 _ hmem,Y,XP ((z/Q.f1 z)^k)];congr 1
    refine Xk rfl fun a ha=>?_
    have hlt:k<a.val:=(Xm.mp ha).2
    rw[←XQ,XP ((z/Q.f1 z)^(k+1)) (c a),XQ,←pow_add,
     show k+1+(a.val-k-1)=a.val by omega]
   have h0b:(0:ℂ)∈vM 0 Q.qQ:=Qe Q.qn
   have hq:Qu (fun z=>z/Q.f1 z) 0 :=
    Xs.div (Q.zb.continuousOn.continuousAt (vL h0b)) (Q.xD 0 h0b)
   have hca:Qu fn 0:=Xt.add (hq.mul
    (by
     have:∀ T:Finset (Fin (4*r+1)),Qu (fun z=>∑ a∈T,c a*(z/Q.f1 z)^(a.val-k-1)) 0:=fun T=>by
      classical
      induction T using Zw with
      | empty=>simpa using(Xt:Qu (fun _:ℂ=>(0:ℂ)) 0)
      | insert b T hb iht =>
       have h1:=((Xt (y:=c b)).mul (hq.pow (b.val-k-1))).add iht;exact h1.congr (ZH fun z=>(by dsimp;exact(sum_insert (f:=fun a:Fin (4*r+1)=>c a*(z/Q.f1 z)^(a.val-k-1)) hb).symm))
     exact this S))
   have J:fn 0=c ⟨k,hk⟩:=by simp[fn]
   have ht:vR (fun _:ℂ=>(0:ℂ)) (vQ 0 {(0:ℂ)}ᶜ) (vP (c ⟨k,hk⟩)) :=
    (show vR fn (vQ 0 {0}ᶜ) (vP (c ⟨k,hk⟩)) by rw[←J];exact hca.continuousWithinAt).congr'
     (by
        filter_upwards[Ze,Zd (Qf 0 hρp)]
        with z hz0 hzb;exact heq z hzb hz0)
   exact tendsto_nhds_unique ht tendsto_const_nhds
 intro a;exact hk0 a.val a.2
private def vB :
  z2 q5.qQ q5.q3 q5.qE 10 where
 wt:=zr
 qH:=q4
 kg:=za
 inj h:=kD h
 kw:=xl
 has_wt0:=kL
 holo_imm p:=⟨(qr p).F,(qr p).kF,(qr p).xz,(qr p).kQ⟩
 eqs:=XK kR
 kI:=by rintro _ ⟨k,rfl⟩;exact ve k
 eqs_zero:=by rintro p _ ⟨k,rfl⟩;exact(kT (q4 p)).mpr (ju p) k
 eqs_complete v hv h:=jA v hv ((kT v).mp fun k=>h _ ⟨k,rfl⟩)
private def vA :
  z2 q6.qQ q6.q3 q6.qE 6 where
 wt:=zi
 qH:=qa
 kg:=zB
 inj h:=xO _ _ h
 kw:=xF
 has_wt0 p:=by
  cases p with
  | aff _ _ _=>exact⟨0,rfl,by simp[qa]⟩
  | inf _=>exact⟨4,rfl,by simp[qa]⟩
 holo_imm p:=by
  rcases(qg p).2.2.2.2.2.1 with⟨F,hcd,hl,⟨i₀,i₁,_,h1,hd⟩,_⟩;exact⟨F,hcd,hl,i₀,i₁,h1,hd⟩
 eqs:=XK jN
 kI:=by rintro _ ⟨k,rfl⟩;rcases vl k with⟨w,h1,h2⟩;exact⟨2,w,h1,h2⟩
 eqs_zero:=by rintro p _ ⟨k,rfl⟩;exact(kS (qa p)).mpr (zt p) k
 eqs_complete v hv h:=jw v hv ((kS v).mp fun k=>h _ ⟨k,rfl⟩)
private lemma v2 (q:C2) :
  ∃ σ₂:qm q6 4,qs σ₂ 0∧σ₂.coeff q 0≠0:=by
 have hpow:∀(om:qm q6 1) (χ:ℕ),qs om χ → om.coeff q 0≠0 →
   ∃ σ₂:qm q6 4,qs σ₂ 0∧σ₂.coeff q 0≠0:=by
  intro om χ he hne;let o:=om.mul om;let D:=o.mul o
  have h4:qs D (4*χ):=by
   simpa[show χ+χ+(χ+χ)=4*χ by ring] using
    xr (xr he he) (xr he he)
  refine⟨D,fun r1 J z hz hzr=>?_,QV (QV hne hne) (QV hne hne)⟩
  simpa[Nat.mul_mod_right] using h4 r1 J z hz hzr
 cases q with
 | aff w v h =>
  exact hpow (xB 1 0 0 (by omega)) 3 (x0 1 0 0 _)
   (x7 _ h (ZC rfl) (ZC rfl))
 | inf bl =>
  exact hpow (xB 1 2 0 (by omega)) 5 (x0 1 2 0 _)
   (xv (by omega) bl)
private lemma kO (j:ℕ) (hj:j≤4) (p:C1) (q:C2) :∃(χ₁ χ₂:ℕ) (σ₁:qm q5 j) (σ₂:qm q6 (4-j)),(χ₁+χ₂) % 4=0∧qs σ₁ χ₁∧qs σ₂ χ₂ ∧
   σ₁.coeff p 0≠0∧σ₂.coeff q 0≠0:=by
 rcases k8 p with⟨a0,Y,h0p⟩
 have O:∀{χ:ℕ}(om:qm q5 1),qs om χ → om.coeff p 0≠0 →
   ∃ σ₁:qm q5 3,qs σ₁ χ∧σ₁.coeff p 0≠0:=fun om he hp =>
  ⟨(om.mul a0).mul a0,by
   simpa using xr (xr he Y) Y,
   QV (QV hp h0p) h0p⟩
 interval_cases j
 ·
  rcases v2 q with⟨σ₂,a1,a2⟩
  exact⟨0,0,qm.one q5,σ₂,rfl,zw q5,a1,QX,a2⟩
 ·
  rcases z6 p with⟨J,o,D⟩|⟨om3,h3e,h3p⟩
  ·
   cases q with
   | aff w v h =>
    by_cases hv:v≠0
    ·
     exact⟨1,11,J,xB 3 0 1 (by omega),rfl,o,x0 3 0 1 _,D,
      x7 _ h (ZC rfl) (ZD hv)⟩
    ·
     push Not at hv
     have hw:w≠0:=fun hw0=>by simp[hv,hw0] at h
     exact⟨1,11,J,xB 3 2 0 (by omega),rfl,o,x0 3 2 0 _,D,
      x7 _ h (ZD hw) (ZC rfl)⟩
   | inf bl =>
    exact⟨1,15,J,xB 3 6 0 (by omega),rfl,o,x0 3 6 0 _,D,
     xv (by omega) bl⟩
  ·
   cases q with
   | aff w v h =>
    exact⟨3,9,om3,xB 3 0 0 (by omega),rfl,h3e,x0 3 0 0 _,h3p,
     x7 _ h (ZC rfl) (ZC rfl)⟩
   | inf bl =>
    exact⟨3,13,om3,xB 3 2 1 (by omega),rfl,h3e,x0 3 2 1 _,h3p,
     xv (by omega) bl⟩
 ·
  cases q with
  | aff w v h =>
   rcases z6 p with⟨om,he,hp⟩|⟨om,he,hp⟩
   ·
    rcases xw (d:=2) om he hp with⟨σ₁,o,D⟩
    exact⟨2,6,σ₁,xB 2 0 0 (by omega),rfl,o,x0 2 0 0 _,D,
     x7 _ h (ZC rfl) (ZC rfl)⟩
   ·
    rcases xw (d:=2) om he hp with⟨σ₁,o,D⟩
    exact⟨2,6,σ₁,xB 2 0 0 (by omega),rfl,o,x0 2 0 0 _,D,
     x7 _ h (ZC rfl) (ZC rfl)⟩
  | inf bl =>
   rcases xw (d:=2) a0 Y h0p with⟨σ₁,o,D⟩
   exact⟨0,8,σ₁,xB 2 0 1 (by omega),rfl,o,x0 2 0 1 _,D,
    xv (by omega) bl⟩
 ·
  cases q with
  | aff w v h =>
   rcases z6 p with⟨J,o,D⟩|⟨om3,h3e,h3p⟩
   ·
    rcases O J o D with⟨σ₁,hs1,hsp⟩
    exact⟨1,3,σ₁,xB 1 0 0 (by omega),rfl,hs1,x0 1 0 0 _,hsp,
     x7 _ h (ZC rfl) (ZC rfl)⟩
   ·
    rcases xw (d:=3) om3 h3e h3p with⟨σ₁,hs1,hsp⟩
    exact⟨1,3,σ₁,xB 1 0 0 (by omega),rfl,hs1,x0 1 0 0 _,hsp,
     x7 _ h (ZC rfl) (ZC rfl)⟩
  | inf bl =>
   rcases z6 p with⟨J,o,D⟩|⟨om3,h3e,h3p⟩
   ·
    rcases xw (d:=3) J o D with⟨σ₁,hs1,hsp⟩
    exact⟨3,5,σ₁,xB 1 2 0 (by omega),rfl,hs1,x0 1 2 0 _,hsp,
     xv (by omega) bl⟩
   ·
    rcases O om3 h3e h3p with⟨σ₁,hs1,hsp⟩
    exact⟨3,5,σ₁,xB 1 2 0 (by omega),rfl,hs1,x0 1 2 0 _,hsp,
     xv (by omega) bl⟩
 ·
  rcases xw (d:=4) a0 Y h0p with⟨σ₁,o,D⟩
  exact⟨0,0,σ₁,qm.one q6,rfl,o,zw q6,D,QX⟩
private lemma ja:x2 q5:=fun p k h=>by by_contra hk;exact v8 k hk p h
private instance vt:Fact (x2 q5):=⟨ja⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412382.main) := by
 intro hmain;let X:=qy q5 q6
 have hsymm:∀{C:Type} [QD C] (A:qi C) (p:C),
   (A.q3 p).symm 0=p:=fun A p=>by
  rw[←A.qv p,(A.q3 p).left_inv (A.qp p)]
 have hproj:=js q5.qn (hsymm q5) q6.qn (hsymm q6) (j3 q5 q6) Quotient.mk''_surjective (fun a b=>Quotient.eq'') (fun a=>⟨qb q5 ja q6 a,show qb q5 ja q6 a∈XK (qb q5 ja q6) from⟨a,rfl⟩,xe q5 ja a.1,q6.qQ a.2,qX q5 ja a.1,q6.qn a.2,xu q5 ja a.1,le_rfl,rfl,xa q5 ja q6 a,
    zH q5 ja q6 a,fun _=>rfl⟩)
   (by omega) (by omega) vB vA kK
 have hsmooth:OMA.S_mo_412382.IsSmoothProjectiveSurface X :=
  ⟨kA q5 q6,jP q5 q6,jz q5 q6,inferInstance,hproj⟩
 have hgt:OMA.S_mo_412382.IsGeneralType X:=by
  refine⟨1/4,by norm_num,fun d₀=>?_⟩
  set r:ℕ:=d₀+1
  refine⟨4*r,by omega,by omega,?_⟩
  have hfd:QK ℂ (Jc X (4*r)) :=
   jx q5 q6 (4*r) (16*(4*r)+1) (4*(4*r)+1) zx qF (v5 (4*r)) (v3 (4*r)) (Jc X (4*r)) fun _ hs=>hs
  have hge:(4*r+1)*(2*r+1)≤XI ℂ (Jc X (4*r)) :=
   jU q5 q6
   zy qF (zW r) (jI r) (jd r) (jF r)
   (k4 r (qX q5 ja zy) (xu q5 ja zy))
   (k2 r) (Jc X (4*r)) (hfd:=hfd)
   (fun i j=>jv q5 q6 (zW r i) (jI r i) (jd r j) (jF r j))
  have hnat:(4*r+1)*(2*r+1) ≤XI ℂ (Jc X (4*r)):=hge
  have hreal:(((4*r+1)*(2*r+1):ℕ):ℝ) ≤
    (XI ℂ (Jc X (4*r)):ℝ):=by
   exact_mod_cast hnat
  push_cast at hreal ⊢;nlinarith
 have hsym4:OMA.S_mo_412382.IsSymCotangentGloballyGenerated X 4:=fun x α hα=>by
  rcases zR q5 q6 4 kO x α hα with
   ⟨s,hsym,hhol,hsx⟩
  exact⟨⟨s,hsym,hhol⟩,hsx⟩
 have hbpf:=hmain X hsmooth hgt ⟨4,by omega,hsym4⟩;rcases hbpf (j3 q5 q6 (jE,qF)) with⟨η,hηne⟩;exact hηne (zS q5 q6 jE qF kX v1 η.toFun η.holomorphic')
end
