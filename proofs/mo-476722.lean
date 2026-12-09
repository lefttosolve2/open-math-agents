import OMAStatements.S_mo_476722
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Contracting
noncomputable section
open OMA.S_mo_476722 (SphereSewingData PuncturedSphere SewRel SewnSurface sewnProj inftyPt)
open OMA.S_mo_476722 (sewnAt sewnInfty chartEval inftyChartEval IsHolomorphicOnSurface)
open OMA.S_mo_476722 (InParabolic ParabolicLieSet PrincipalBundle HolomorphicLineBundle)
open OMA.S_mo_476722 (planarLaplacian IsStablePrincipalBundle IsSewnBundle PrincipalBundleFamily)
open OMA.S_mo_476722 (IsHolomorphicOnFamily IsSewnCentralFiber)
open Complex (I normSq normSq_nonneg normSq_pos normSq_eq_norm_sq normSq_eq_zero normSq_apply)
open Complex (norm_real ofReal_ne_zero ofReal_re ofReal_im ofReal_pow ofReal_add ofReal_mul)
open Complex (ofReal_sub ofReal_div ofReal_one ofReal_zero ofReal_intCast ofReal_exp ofRealCLM)
open Complex (reCLM imCLM continuous_normSq continuous_re continuous_im I_ne_zero I_mul_I I_sq)
open Complex (norm_I norm_exp exp_ne_zero exp_log exp_add exp_nat_mul re_add_im add_re add_im)
open Complex (sub_re sub_im mul_re mul_im neg_re neg_im eta real_smul exp_two_pi_mul_I)
open Complex (abs_re_le_norm abs_im_le_norm norm_le_abs_re_add_abs_im hasDerivAt_exp)
open Complex (equivRealProdCLM equivRealProd volume_preserving_equiv_real_prod I_re I_im)
open Complex (star_def conj_tsum differentiable_exp exp_pi_mul_I)
open Real (pi pi_pos pi_ne_zero two_pi_pos cos sin log sqrt cos_sq_add_sin_sq sin_sq_add_cos_sq)
open Real (cos_neg sin_neg cos_pi_sub sin_pi_sub abs_cos_le_one abs_sin_le_one log_pos log_mul)
open Real (log_div log_inv log_pow log_one exp_pos exp_neg log_exp sqrt_sq sq_sqrt sqrt_pos)
open Real (sqrt_le_sqrt le_sqrt_of_sq_le smoothTransition dist_eq hasDerivAt_sin hasDerivAt_cos)
open Real (continuous_cos continuous_sin norm_eq_abs pi_le_four norm_of_nonneg continuous_sqrt)
open Metric (ball closedBall sphere mem_ball mem_closedBall mem_sphere mem_ball_self)
open Metric (ball_mem_nhds isOpen_ball isClosed_closedBall ball_subset_ball)
open Metric (ball_subset_closedBall closedBall_subset_ball continuousAt_iff)
open Metric (continuousWithinAt_iff isClosed_sphere nonempty_closedBall mem_nhdsWithin_iff)
open MeasureTheory (volume Integrable IntegrableOn integral_zero integral_add integral_neg)
open MeasureTheory (integral_const_mul setIntegral_congr_fun setIntegral_congr_set)
open MeasureTheory (setIntegral_mono_on setIntegral_nonneg setIntegral_union)
open MeasureTheory (setIntegral_indicator integral_Ioc_eq_integral_Ioo ae_restrict_iff')
open MeasureTheory (ae_restrict_mem integral_prod Measure measure_mono_null measure_union_null)
open MeasureTheory (integral_congr_ae integral_indicator integral_prod_symm compl_mem_ae_iff)
open MeasureTheory (setIntegral_le_integral ae_restrict_of_ae integral_mono_ae)
open Set (Icc Ioo Ioc Ico Ici Ioi uIcc uIoc univ indicator MapsTo EqOn InjOn mem_Icc mem_Ioo)
open Set (mem_Ioc mem_singleton mem_union_left mem_inter_iff mem_compl_iff inter_subset_left)
open Set (inter_subset_right union_subset inter_comm inter_eq_right disjoint_left mem_iUnion)
open Set (indicator_of_mem indicator_of_notMem uIcc_of_le Ioo_subset_Icc_self)
open Set (Ioc_subset_Icc_self)
open Matrix (GeneralLinearGroup mul_apply one_apply transpose_apply of_apply det_fin_two det_mul)
open Matrix (det_one det_transpose det_conjTranspose cons_val' cons_val_zero cons_val_one)
open Matrix (cons_val_fin_one mulVec vecMul mulVec_mulVec mulVec_smul mulVec_zero one_mulVec)
open Matrix (toLin' vecCons transpose_mul diag_apply trace trace_smul trace_add trace_mul_comm)
open Matrix (of)
open Finset (sum_congr sum_add_distrib sum_sub_distrib sum_eq_zero sum_eq_single sum_nonneg)
open Finset (sum_le_sum mul_sum sum_mul prod_eq_zero prod_eq_single mem_range mem_filter)
open Finset (sum_range_succ range sum_comm mem_erase mem_antidiagonal smul_sum sum_smul)
open Finset (prod_insert sum_bij card_univ)
open Filter (Tendsto EventuallyEq atTop mem_of_superset inter_mem eventuallyEq_iff_exists_mem)
open Filter (Ici_mem_atTop)
open OnePoint (infty coe_ne_infty infty_ne_coe coe_injective continuous_coe isOpen_iff_of_mem)
open intervalIntegral (integral_of_le integral_symm integral_congr integral_eq_sub_of_hasDerivAt)
open intervalIntegral (norm_integral_le_of_norm_le_const integral_same integral_nonneg)
open intervalIntegral (integral_comp_sub_left integral_comp_neg integral_smul integral_mono_on)
open intervalIntegral (integral_add_adjacent_intervals)
open Fin (sum_univ_two zero_eta mk_one isValue)
open Classical (propDecidable choose choose_spec byContradiction)
open WithTop (coe_le_coe)
open Function (Injective Bijective Involutive)
open Units (val_mul val_one val_inv_eq_inv_val mk0 val_pow_eq_pow_val val_zpow_eq_zpow_val)
open Units (val_mk0 continuous_iff)
open LinearMap (toContinuousLinearMap)
open NormedSpace (exp sphere_nonempty)
open Filter.Eventually (of_forall)
open Summable (of_nonneg_of_le tsum_le_tsum of_norm tsum_comm')
open Nat (cast_nonneg cast_ne_zero add_one_mul_choose_eq choose_succ_succ choose_succ_self_right)
open Nat (strong_induction_on add_sub_cancel)
open Or (inl inr)
open False (elim)
open ENNReal (ofReal)
open Subtype (val)
open ContinuousLinearMap (apply)
open Fintype (sum_prod_type equivFin sum_bool)
open Quot (exists_rep sound)
open circleIntegral (integral_sub_inv_of_mem_ball)
open MeasureTheory.Measure (addHaar_sphere_of_ne_zero)
open Polynomial (eval_pow eval_X eval_C eval_mul eval_add)
open Equiv (summable_iff)
open Bool (false_eq_true true_eq_false)
open Asymptotics (isLittleO_iff)
private abbrev Z:=ℂ
private abbrev O:=ℝ
private abbrev zA{E F:Type*} [NormedAddCommGroup E] [NormedSpace Z E] [NormedAddCommGroup F]
 [NormedSpace Z F](f:E→ F):=DifferentiableOn Z f
private abbrev zB{E F:Type*} [NormedAddCommGroup E] [NormedSpace Z E] [NormedAddCommGroup F]
 [NormedSpace Z F](f:E→ F):=DifferentiableAt Z f
private abbrev zD{E F:Type*} [NormedAddCommGroup E] [NormedSpace O E] [NormedAddCommGroup F]
 [NormedSpace O F](n:WithTop ℕ∞)(f:E→ F):=ContDiffOn O n f
private abbrev zE{E F:Type*} [NormedAddCommGroup E] [NormedSpace O E] [NormedAddCommGroup F]
 [NormedSpace O F](n:WithTop ℕ∞)(f:E→ F):=ContDiffAt O n f
private abbrev zI:=Real.exp
private abbrev tL{E F:Type*} [NormedAddCommGroup E] [NormedSpace O E] [NormedAddCommGroup F]
 [NormedSpace O F](f:E→ F):=DifferentiableAt O f
private abbrev tM{g n:ℕ}{S:SphereSewingData g}:= @chartEval g n S
private abbrev xX{g:ℕ}:= @PuncturedSphere g
private abbrev xY{g:ℕ}:= @SewnSurface g
private abbrev wF:=normSq
private abbrev wG:=OnePoint Z
private abbrev xS:=circleMap
private abbrev xT{E:Type*} [NormedAddCommGroup E]:= @CircleIntegrable E _
private abbrev wV{E:Type*} [NormedAddCommGroup E]:= @IntervalIntegrable E _
private abbrev wI{A:Type*} [MeasureTheory.MeasureSpace A]:= @volume A _
private abbrev sA(K:Type*) [NontriviallyNormedField K]{E F:Type*} [NormedAddCommGroup E]
 [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F](f:E→ F):=fderiv K f
private abbrev sB{A:Type*} [TopologicalSpace A]:= @IsOpen A _
private abbrev sD{A:Type*} [PseudoMetricSpace A]{x:A}{p:A→Prop}:= @Metric.eventually_nhds_iff A _ x
 p
private abbrev sN{A:Type*} [PseudoMetricSpace A]{s:Set A}:= @Metric.isOpen_iff A _ s
private abbrev dD{A:Type*} [Fintype A]:= @Finset.mem_univ A _
private abbrev dE{A B:Type*} [AddCommMonoid B] [TopologicalSpace B]:= @tsum_congr B A _ _
private lemma dF{A B:Type*} [AddCommMonoid B]{s:Finset A}{f g:A→B}(h:∀x∈s,f x=g x):s.sum f=s.sum
 g:=sum_congr rfl h
private abbrev dG{A B:Type*}{a c:A}{b d:B}:= @Prod.mk.inj A B a b c d
private abbrev dH:=Icc (-5:O) (-3)
private abbrev dJ{A:Type*} [Monoid A]:= @Units.ext A _
private abbrev dT{K:Type*} [NontriviallyNormedField K]:= @hasDerivAt_id K _
private abbrev dU{K F:Type*} [NontriviallyNormedField K] [NormedAddCommGroup F] [NormedSpace K F]:=
 @hasDerivAt_const K _ F _ _
private abbrev dY{A B:Type*} [TopologicalSpace A] [TopologicalSpace B]{x:A}{y:B}:=
 @continuousAt_const A B _ _ x y
private abbrev aB:=Set Z
private abbrev aC:=Set O
private abbrev aD:ℕ∞ :=⊤
private abbrev aE{A:Type*} [PseudoMetricSpace A]:= @closedBall A _
private abbrev aF{A:Type*} [PseudoMetricSpace A]:= @sphere A _
private abbrev aI:=ofRealCLM
private lemma aK{a b:O}:MeasurableSet (Ioo a b):=measurableSet_Ioo
private lemma aN{a b:O}:IsCompact (Icc a b):= isCompact_Icc
private abbrev aO{A B:Type*} [TopologicalSpace A] [TopologicalSpace B]:= @continuous_fst A B _ _
private abbrev aP{A B:Type*} [TopologicalSpace A] [TopologicalSpace B]:= @continuous_snd A B _ _
private lemma aQ{A:Type*} [SeminormedAddCommGroup A]:Continuous (norm:A→O):=continuous_norm
private lemma aR:Continuous (abs:O→O):=continuous_abs
private abbrev aS:=continuous_circleMap
private lemma aT(c:Z){r:O}(h:0≤r)(t:O):circleMap c r t∈sphere c r:=circleMap_mem_sphere c h t
private abbrev aW{A:Type*} [TopologicalSpace A]{s:Set A}:= @continuousOn_id A _ s
private lemma aX{r:O}(h1:0≤r)(h2:r<1):Summable (fun n:ℕ=>r^n):=summable_geometric_of_lt_one h1 h2
private lemma aY{A B:Type*} [NormedAddCommGroup B] [CompleteSpace B]{f:A→B}(h:Summable fun i=>‖f
 i‖):‖∑' i,f i‖≤∑' i,‖f i‖:=norm_tsum_le_tsum_norm h
private lemma aZ{a b:O}:0≤a→b≤1→a*b≤a:=mul_le_of_le_one_right
private lemma zM{A B:Type*} [TopologicalSpace A] [TopologicalSpace B]{b:B}:Continuous fun
 _:A=>b:=continuous_const
private lemma zN{A:Type*} [TopologicalSpace A]:Continuous fun x:A=>x:=continuous_id
private lemma zO{A:Type*} [SeminormedAddCommGroup A](x:A):0≤‖x‖:=norm_nonneg x
private lemma zP{A:Type*} [PseudoMetricSpace A]{x:A}{a b:O}(h:a≤b):ball x a⊆ball x
 b:=ball_subset_ball h
private lemma zQ{A:Type*} [SeminormedAddCommGroup A](a b
 c:A):‖a-c‖≤‖a-b‖+‖b-c‖:=norm_sub_le_norm_sub_add_norm_sub a b c
private lemma zR{A:Type*} [Preorder A]{a b c:A}:a<b→b≤c→a<c:=lt_of_lt_of_le
private lemma zS{A:Type*} [Preorder A]{a b c:A}:a≤b→b<c→a<c:=lt_of_le_of_lt
private lemma yP{A:Type*} [Preorder A]{a b c:A}:a≤b→b≤c→a≤c:=le_trans
private lemma yQ{A:Type*} [Preorder A]{a b c:A}:a<b→b<c→a<c:=lt_trans
private lemma yL{A:Type*} [LinearOrder A](a b:A):min a b≤a:=min_le_left a b
private lemma yM{A:Type*} [LinearOrder A](a b:A):min a b≤b:=min_le_right a b
private lemma yN{A:Type*} [LinearOrder A](a b:A):a≤max a b:=le_max_left a b
private lemma yO{A:Type*} [LinearOrder A](a b:A):b≤max a b:=le_max_right a b
private lemma zT{a b c:O}:a≤b→0≤c→c*a≤c*b:=mul_le_mul_of_nonneg_left
private lemma zG{a b c:O}:a≤b→0≤c→a*c≤b*c:=mul_le_mul_of_nonneg_right
private lemma zV{A:Type*} [AddCommGroup A](a b:A):a+b-a=b:=add_sub_cancel_left a b
private lemma yV{A:Type*} [SeminormedAddCommGroup A](a b:A):‖a+b‖≤‖a‖+‖b‖:=norm_add_le a b
private lemma yF{A:Type*} [PseudoMetricSpace A](x:A){r:O}:0<r→ball x r∈nhds x:=ball_mem_nhds x
private lemma yG{A:Type*} [PseudoMetricSpace A]{x:A}{r:O}:0<r→x∈ball x r:=mem_ball_self
private lemma yH{A:Type*} [PseudoMetricSpace A]{x:A}{r:O}:IsOpen (ball x r):= isOpen_ball
private lemma yJ{A B:Type*} [TopologicalSpace A] [TopologicalSpace B] [LinearOrder B] [OrderTopology
 B]{f g:A→B}:Continuous f→Continuous g→IsOpen {x|f x<g x}:= isOpen_lt
private lemma yK{A:Type*} [SeminormedAddCommGroup A](a b:A):dist a b=‖a-b‖:=dist_eq_norm a b
private lemma yE:Injective ((↑):Z→OnePoint Z):=coe_injective
private lemma xA(z:Z):0≤normSq z:=normSq_nonneg z
private lemma xB{z:Z}:0<normSq z↔z≠0:=normSq_pos
private lemma xC(z:Z):normSq z=‖z‖^2:=normSq_eq_norm_sq z
private lemma xD{r:O}:(r:Z)≠0↔r≠0:=ofReal_ne_zero
private lemma xE:Continuous normSq:=continuous_normSq
private lemma xG{A:Type*} [DivisionMonoid A](a b:A):a/b=a*b⁻¹:=div_eq_mul_inv a b
private lemma xH{A:Type*} [GroupWithZero A]{a:A}:a≠0→a*a⁻¹=1:=mul_inv_cancel₀
private lemma xI{A:Type*} [GroupWithZero A]{a:A}:a≠0→a⁻¹*a=1:= inv_mul_cancel₀
private lemma xQ{A B:Type*} [MeasurableSpace A] [NormedAddCommGroup B] [NormedSpace O B]{μ:Measure
 A}{f g:A→B}{s:Set A}:MeasurableSet s→EqOn f g s→∫ x in s,f x ∂μ=∫ x in s,g x
 ∂μ:=setIntegral_congr_fun
private lemma xU{A:Type*} [AddGroup A]{a b:A}:a-b≠0↔a≠b:=sub_ne_zero
private lemma xW{z w:Z}:z.re=w.re→z.im=w.im→z=w:=Complex.ext
private lemma yZ{a:ℕ∞}:(a:WithTop ℕ∞)≤(⊤:ℕ∞):=coe_le_coe.mpr le_top
private def yY(p:Prop):Decidable p:=propDecidable p
private lemma yU(r:O):0≤r^2:=sq_nonneg r
private lemma yT{r:O}:0<r→0<r/2:=half_pos
private lemma zL{A:Type*} [SeminormedAddCommGroup A] [ProperSpace A](x:A)(r:O):IsCompact (closedBall
 x r):= isCompact_closedBall x r
private lemma wJ(r:O):‖(r:Z)‖=‖r‖:=norm_real r
private lemma wK{r:O}:0<r→ |r| =r:=abs_of_pos
private lemma wL{r:O}:0≤r→ |r| =r:=abs_of_nonneg
private lemma wM{A:Type*} [NormedAddCommGroup A](a:A):dist a 0=‖a‖:=dist_zero_right a
private lemma yX{A:Type*} [AddCommMonoid A](f:Fin 2→ A):∑ i,f i=f 0+f 1:=sum_univ_two f
private lemma yA{A B:Type*} [TopologicalSpace A] [TopologicalSpace B]{s:Set A}{c:B}:ContinuousOn
 (fun _=>c) s:=continuousOn_const
private lemma zW{K F E:Type*} [NontriviallyNormedField K] [NormedAddCommGroup F] [NormedSpace K F]
 [NormedAddCommGroup E] [NormedSpace K E]{x:F}(c:E):DifferentiableAt K (fun _:F=>c)
 x:=differentiableAt_const c
private lemma zY{K F E:Type*} [NontriviallyNormedField K] [NormedAddCommGroup F] [NormedSpace K F]
 [NormedAddCommGroup E] [NormedSpace K E]{s:Set F}(c:E):DifferentiableOn K (fun _:F=>c)
 s:=differentiableOn_const c
private lemma wA{m n p:Type*} [Fintype n](A:Matrix m n Z)(B:Matrix n p Z)(i:m)(j:p):(A*B) i j=∑ k,A
 i k*B k j:=mul_apply
private lemma wC(A:Matrix (Fin 2) (Fin 2) Z):A.det=A 0 0*A 1 1-A 0 1*A 1 0:=det_fin_two A
private lemma wH{a b c:O}:0<b→(a/b<c↔a<c*b):=div_lt_iff₀
private lemma wN{a b c:O}:0<c→(a<b/c↔a*c<b):=lt_div_iff₀
private lemma wO{a b:O}:0<a→a≤b→b⁻¹≤a⁻¹:= inv_anti₀
private lemma wP{r:O}:0<r→0<r^2:=sq_pos_of_pos
private lemma wS{A:Type*} [Preorder A]{a b:A}:a<b→b≠a:=ne_of_gt
private abbrev tA{A B:Type*} [TopologicalSpace A] [TopologicalSpace B](f:A→B)(s:Set A):=ContinuousOn
 f s
private abbrev tB{A B:Type*} [MeasurableSpace A] [TopologicalSpace B] [ENormedAddMonoid
 B](f:A→B)(s:Set A)(μ:Measure A:=by volume_tac):=IntegrableOn f s μ
private abbrev tC{A:Type*} [MeasurableSpace A](s:Set A):=MeasurableSet s
private abbrev tD{A B:Type*} [AddCommMonoid B] [TopologicalSpace B](f:A→B):=Summable f
private lemma tG{A B:Type*}{a b:A}(f:A→B):a=b→f a=f b:=congrArg f
private lemma tH{A:Type*}{B:A→Type*}{f g:(x:A)→B x}(h:f=g)(a:A):f a=g a:=congrFun h a
private lemma tI{A:Type*}{p:A→Prop}{a b:Subtype p}:a.1=b.1→a=b:=Subtype.ext
private lemma tJ{n:ℕ}{a b:Fin n}:a.1=b.1→a=b:=Fin.ext
private lemma tK{A:Type*}{f:Filter A}{p:A→Prop}:(∀y,p y)→∀ᶠ y in f,p y:=of_forall
private lemma sE{A:Type*} [NormedDivisionRing A](a b:A):‖a*b‖=‖a‖*‖b‖:=norm_mul a b
private lemma sQ{A:Type*} [NormedDivisionRing A](a b:A):‖a/b‖=‖a‖/‖b‖:=norm_div a b
private lemma sR{A:Type*} [NormedDivisionRing A](a:A)(n:ℕ):‖a^n‖=‖a‖^n:=norm_pow a n
private lemma sS{A:Type*} [NormedDivisionRing A](a:A):‖a⁻¹‖=‖a‖⁻¹:=norm_inv a
private lemma sF{a b:O}:0≤a→0≤b→0≤a*b:=mul_nonneg
private lemma sG{a b:O}:0≤a→0≤b→0≤a/b:=div_nonneg
private lemma sM{a b:O}:0≤a→0<b→0<a+b:=add_pos_of_nonneg_of_pos
private lemma sO{a b c d:O}:a≤b→c≤d→0≤c→0≤b→a*c≤b*d:=mul_le_mul
private lemma sP{A:Type*} [LinearOrder A]{a b c:A}:a<b→a<c→a<min b c:=lt_min
private lemma rD{A:Type*} [NormedAddCommGroup A]{a:A}:0<‖a‖↔a≠0:=norm_pos_iff
private lemma rQ{a:O}:0<a⁻¹↔0<a:= inv_pos
private lemma rZ{A:Type*} [PseudoMetricSpace A]{x y:A}{r:O}:y∈ball x r↔dist y x<r:=mem_ball
private lemma eA{A:Type*} [PseudoMetricSpace A]{x y:A}{r:O}:y∈closedBall x r↔dist y
 x≤r:=mem_closedBall
private lemma eB{A:Type*} [PseudoMetricSpace A]{x y:A}{r:O}:y∈sphere x r↔dist y x=r:=mem_sphere
private lemma eC{A:Type*} [PseudoMetricSpace A]{x:A}{a b:O}:a<b→closedBall x a⊆ball x
 b:=closedBall_subset_ball
private lemma eF:(0:O)<pi:=pi_pos
private lemma eK(x:O):cos x^2+sin x^2=1:=cos_sq_add_sin_sq x
private lemma eM{x:O}:0≤x→sqrt (x^2)=x:=sqrt_sq
private lemma eO{A:Type*}{s t:Set A}:Disjoint s t↔∀⦃a⦄,a∈s→a∉t:=disjoint_left
private lemma eR{A:Type*} [MeasurableSpace A]{μ:Measure A}{s:Set A}{f:A→O}:MeasurableSet s→(∀x∈s,0≤f
 x)→0≤∫ x in s,f x ∂μ:=setIntegral_nonneg
private lemma eY{a b:O}:a≤b→uIcc a b=Icc a b:=uIcc_of_le
private lemma eZ{A:Type*} [Preorder A]{a b:A}:Ioo a b⊆Icc a b:=Ioo_subset_Icc_self
private lemma cA{A:Type*} [MulOneClass A](a:A):1*a=a:=one_mul a
private lemma cB{A:Type*} [MulOneClass A](a:A):a*1=a:=mul_one a
private lemma cC{A:Type*} [Semigroup A](a b c:A):a*b*c=a*(b*c):=mul_assoc a b c
private lemma cD{A:Type*} [CommMagma A](a b:A):a*b=b*a:=mul_comm a b
private lemma cE{A:Type*} [AddCommMagma A](a b:A):a+b=b+a:=add_comm a b
private lemma cF{A:Type*} [AddZeroClass A](a:A):0+a=a:=zero_add a
private lemma cG{A:Type*} [AddZeroClass A](a:A):a+0=a:=add_zero a
private lemma cH{A:Type*} [AddGroup A](a:A):a-a=0:=sub_self a
private lemma cO{A:Type*}{p:A→Prop}(h:∃x,p x):p (choose h):=choose_spec h
private lemma cT{A:Type*} [DivisionMonoid A](u:Aˣ):((u⁻¹:Aˣ):A)=(u:A)⁻¹:=val_inv_eq_inv_val u
private lemma cU{r:O}:0≤r→‖r‖=r:=norm_of_nonneg
private lemma cV(r:O):‖r‖= |r| :=norm_eq_abs r
private lemma cX(a b:O):dist a b= |a-b| :=dist_eq a b
private lemma bC{m n A:Type*}(f:m→n→ A)(i:m)(j:n):of f i j=f i j:=of_apply f i j
private lemma bF{A B:Type*} [AddCommMonoid B] [PartialOrder B] [IsOrderedAddMonoid B]{s:Finset A}{f
 g:A→B}:(∀i∈s,f i≤g i)→s.sum f≤s.sum g:=sum_le_sum
private lemma bI{A:Type*} [NormedAddCommGroup A] [NormedSpace O A]{a b C0:O}{f:O→ A}:(∀x∈uIoc a b,‖f
 x‖≤C0)→‖∫ x in a..b,f x‖≤C0* |b-a| :=norm_integral_le_of_norm_le_const
private lemma bP{A:Type*} [Monoid A](a:A)(m n:ℕ):a^(m+n)=a^m*a^n:=pow_add a m n
private lemma bT{A:Type*} [CommMonoid A](a b:A)(n:ℕ):(a*b)^n=a^n*b^n:=mul_pow a b n
private lemma bY{A:Type*} [MonoidWithZero A] [Nontrivial A]:(1:A)≠0:=one_ne_zero
private lemma bZ{A:Type*} [Zero A] [One A] [PartialOrder A] [ZeroLEOneClass A] [NeZero
 (1:A)]:(0:A)<1:=one_pos
private lemma gA{E:Type*} [NormedAddCommGroup E] [NormedSpace O E]{a b:O}{f:O→E}:∫ x in Ioc a b,f
 x=∫ x in Ioo a b,f x:= integral_Ioc_eq_integral_Ioo
private lemma gB{E:Type*} [NormedAddCommGroup E] [NormedSpace O E]{a b:O}{f:O→E}:a≤b→∫ x in a..b,f
 x=∫ x in Ioc a b,f x:= integral_of_le
private lemma gC{A:Type*} [SeminormedAddCommGroup A]:‖(0:A)‖=0:=norm_zero
private lemma gD{A:Type*} [Mul A](a b:A):a•b=a*b:=smul_eq_mul a b
private lemma gE(z:Z):normSq z=z.re*z.re+z.im*z.im:=normSq_apply z
private lemma gF{A:Type*} [AddGroup A](a:A):a-0=a:=sub_zero a
private lemma gG{a:O}(h:0≤a)(n:ℕ):0≤a^n:=pow_nonneg h n
private lemma gH(z:Z): |z.im| ≤‖z‖:=abs_im_le_norm z
private lemma gI(z:Z): |z.re| ≤‖z‖:=abs_re_le_norm z
private lemma gJ(n:ℕ):(0:O)≤n:=cast_nonneg n
private lemma gK(r:O):0≤ |r| :=abs_nonneg r
private lemma gL{r:O}:0≤r⁻¹↔0≤r:= inv_nonneg
private lemma gM{a b c d:O}:a≤b→c≤d→a+c≤b+d:=add_le_add
private lemma gO(z:Z):(infty:wG)≠z:= infty_ne_coe z
private lemma gP{a b:O}(h:0≤a)(h2:a≤b)(n:ℕ):a^n≤b^n:=pow_le_pow_left₀ h h2 n
private lemma gQ{A:Type*}{s:Set A}{B:Type*} [Zero B]{x:A}(h:x∈s)(f:A→B):indicator s f x=f x:=
 indicator_of_mem h f
private lemma gR{A:Type*}{s:Set A}{B:Type*} [Zero B]{x:A}(h:x∉s)(f:A→B):indicator s f x=0:=
 indicator_of_notMem h f
private lemma gS{A:Type*}{f g:A→O}:(∀i,0≤g i)→(∀i,g i≤f i)→ Summable f→ Summable g:=fun h1 h2
 hf=>of_nonneg_of_le h1 h2 hf
private lemma gX{A:Type*} [Preorder A](a:A):a≤a:=le_refl a
private lemma fH(a:O): |-a| = |a| :=abs_neg a
private lemma fL(x:O): |sin x| ≤1:=abs_sin_le_one x
private lemma fM{r:O}(h:0<r):r/2<r:=half_lt_self h
private lemma fP{A:Type*} [LinearOrder A]{a b:A}(h:a≠b):a<b∨b<a:=lt_or_gt_of_ne h
private abbrev oi:=GeneralLinearGroup (Fin 2) Z
private abbrev qK:=Matrix (Fin 2) (Fin 2) Z
private def oF:Subgroup oi where
 carrier:={g|g.1.det=1}
 mul_mem' {a b} ha hb:=by change(a.1*b.1).det=1;rw[det_mul,ha,hb,cB]
 one_mem':=by change(1:qK).det=1;exact det_one
 inv_mem' {a} ha:=by
  change a⁻¹.1.det=1;have d:a.1*a⁻¹.1=1:=tG (fun x:oi=>x.1) (mul_inv_cancel a)
  have h:(a.1*a⁻¹.1).det=1:=(by rw[d,det_one]);rw[det_mul,ha,cA]at h;exact h
private def uP(A:qK)(d:A.det=1):oi:=GeneralLinearGroup.mkOfDetNeZero A (by rw[d];exact bY)
private lemma kR(A:qK)(d:A.det=1):uP A d∈oF:=d
private lemma kA(A:qK)(d:A.det=1):(uP A d)⁻¹.1= !![A 1 1, -A 0 1; -A 1 0,A 0 0]:=by
 have e:A* !![A 1 1, -A 0 1; -A 1 0,A 0 0]=1:=by
  have h:A 0 0*A 1 1-A 0 1*A 1 0=1:=by simpa[det_fin_two]using d
  ext i j;fin_cases i<;>fin_cases j<;>simp[mul_apply,sum_univ_two]
  · exact h
  · ring
  · ring
  · linear_combination h
 have o:(uP A d).1*(uP A d)⁻¹.1=1:=tG (fun g:oi=>g.1) (mul_inv_cancel (uP A d))
 calc
  (uP A d)⁻¹.1=(uP A d)⁻¹.1*(A* !![A 1 1, -A 0 1; -A 1 0,A 0 0]):=by rw[e,cB]
  _=((uP A d)⁻¹.1*(uP A d).1)* !![A 1 1, -A 0 1; -A 1 0,A 0 0]:=by rw[cC];rfl
  _= !![A 1 1, -A 0 1; -A 1 0,A 0 0]:=by
   have l:(uP A d)⁻¹.1*(uP A d).1=1:=tG (fun g:oi=>g.1) (inv_mul_cancel (uP A d));rw[l,cA]
private def ki(z:Z):oi:=uP !![1,z;0,1] (by simp[det_fin_two])
private def pM(z:Z):oi:=uP !![1,0;z,1] (by simp[det_fin_two])
private lemma oQ{X:Type*} [TopologicalSpace X](f:X→qK)(h:Continuous f) (e:∀x,(f x).det=1):
 Continuous (fun x=>uP (f x) (e x)):=by
 rw[continuous_iff];refine⟨h,?_⟩
 have d:(fun x=>((uP (f x) (e x))⁻¹:oi).1)=fun x=> !![f x 1 1, -f x 0 1; -f x 1 0,f x 0 0]:=by
  funext x;exact kA (f x) (e x)
 rw[d];refine continuous_matrix fun i j=> ?_
 fin_cases i<;>fin_cases j<;>simp<;>fun_prop
private lemma ok(z:Z):JoinedIn (oF:Set oi) 1 (ki z):=by
 have d:Continuous (fun t:unitInterval=>ki ((t:O)•z)):=by
  refine oQ _ (continuous_matrix fun i j=> ?_) _;fin_cases i<;>fin_cases j<;>simp<;>fun_prop
 refine⟨{
  toFun:=fun t=>ki ((t:O)•z)
  continuous_toFun:=d
  source':=dJ (by ext i j;fin_cases i<;>fin_cases j<;>simp[ki,uP])
  target':=dJ (by ext i j;fin_cases i<;>fin_cases j<;>simp[ki,uP])
 },fun _=>by change(!![_,_;_,_]:qK).det=1;simp[det_fin_two]⟩
private lemma ol(z:Z):JoinedIn (oF:Set oi) 1 (pM z):=by
 have d:Continuous (fun t:unitInterval=>pM ((t:O)•z)):=by
  refine oQ _ (continuous_matrix fun i j=> ?_) _;fin_cases i<;>fin_cases j<;>simp<;>fun_prop
 refine⟨{
  toFun:=fun t=>pM ((t:O)•z)
  continuous_toFun:=d
  source':=dJ (by ext i j;fin_cases i<;>fin_cases j<;>simp[pM,uP])
  target':=dJ (by ext i j;fin_cases i<;>fin_cases j<;>simp[pM,uP])
 },fun _=>by change(!![_,_;_,_]:qK).det=1;simp[det_fin_two]⟩
private lemma o7{d e:oi}(o:JoinedIn (oF:Set oi) 1 d) (r:JoinedIn (oF:Set oi) 1 e):
 JoinedIn (oF:Set oi) 1 (d*e):=by
 obtain⟨j,h⟩:=o;obtain⟨l,i⟩:=r
 refine⟨{
  toFun:=fun t=>j t*l t
  continuous_toFun:=j.continuous.mul l.continuous
  source':=by simp
  target':=by simp
 },fun t=>oF.mul_mem (h t) (i t)⟩
private lemma k4:IsConnected (oF:Set oi):=by
 refine IsPathConnected.isConnected ⟨1,oF.one_mem,fun g o=> ?_⟩
 have d:∀h:oi,h∈oF→h.1 1 0≠0→JoinedIn (oF:Set oi) 1 h:=by
  intro h Q e;have r:h.1.det=1:=Q;have w:h.1 0 0*h.1 1 1-h.1 0 1*h.1 1 0=1:=by rwa[wC]at r
  have l:h=ki ((h.1 0 0-1)/h.1 1 0)*pM (h.1 1 0)*ki ((h.1 1 1-1)/h.1 1 0):=by
   apply dJ;ext i j;fin_cases i<;>fin_cases j<;>simp[ki,pM,uP,mul_apply,sum_univ_two]
   · field_simp[e];ring
   · field_simp[e];linear_combination -w
   · field_simp[e];ring
  rw[l];exact o7 (o7 (ok _) (ol _)) (ok _)
 by_cases e:g.1 1 0≠0
 · exact d g o e
 · rw[not_not]at e
   have w:g.1 0 0*g.1 1 1=1:=by
    have y:g.1.det=1:=o;have J:g.1 0 0*g.1 1 1-g.1 0 1*g.1 1 0=1:=by rwa[wC]at y
    rw[e,mul_zero,gF]at J;exact J
   have Y:g.1 0 0≠0:=left_ne_zero_of_mul_eq_one w;have h':pM 1*g∈oF:=oF.mul_mem (kR _ _) o
   have D:(pM 1*g).1 1 0≠0:=by simp[pM,uP,mul_apply,sum_univ_two,e,Y]
   have H:g=pM (-1)*(pM 1*g):=by
    rw[←cC]
    have h1:pM (-1)*pM 1=1:=by
     apply dJ;ext i j;fin_cases i<;>fin_cases j<;>simp[pM,uP,mul_apply,sum_univ_two]
    rw[h1,cA]
   rw[H];exact o7 (ol (-1)) (d _ h' D)
private lemma jc:(∃(k:ℕ) (P:Fin k→MvPolynomial (Fin 2×Fin 2) Z),
  ∀g:oi,g∈oF↔∀j:Fin k,MvPolynomial.eval (fun p=>g.1 p.1 p.2) (P j)=0)∧
 IsConnected (oF:Set oi)∧
 ∀g h:oi,g∈oF→h.1=g.1.conjTranspose→h∈oF:=by
 refine⟨⟨1,fun _=>MvPolynomial.X (0,0)*MvPolynomial.X (1,1) -
  MvPolynomial.X (0,1)*MvPolynomial.X (1,0)-1,fun g=> ?_⟩,
  k4,fun g h e i=> ?_⟩
 · change g.1.det=1↔_;simp[det_fin_two,sub_eq_zero]
 · change h.1.det=1;have d:g.1.det=1:=e;rw[i,det_conjTranspose,d,star_one]
private lemma kj(o:Zˣ→* Zˣ)(h1:∃(N:ℕ) (p:Polynomial Z),∀t:Zˣ,(o t:Z)=((t:Z)⁻¹)^N*p.eval (t:Z))
 (h2:∃(M:ℕ) (q:Polynomial Z),∀t:Zˣ,((o t)⁻¹:Z)=((t:Z)⁻¹)^M*q.eval (t:Z)):
 ∃m:ℤ,∀t:Zˣ,o t=t^m:=by
 obtain⟨N,p,hp⟩:=h1;obtain⟨M,q,hq⟩:=h2
 have D:p*q=Polynomial.X^(N+M):=by
  apply Polynomial.eq_of_infinite_eval_eq
  refine(Set.infinite_univ.sdiff (Set.finite_singleton (0:Z))).mono fun z w=> ?_
  have i:z≠0:=w.2;let u:Zˣ:=mk0 z i
  have y:(o u:Z)*(((o u)⁻¹:Zˣ):Z)=1:=tG (fun x:Zˣ=>(x:Z)) (mul_inv_cancel (o u))
  have af:(((o u)⁻¹:Zˣ):Z)=(z⁻¹)^M*q.eval z:=by rw[cT];exact hq u
  have ag:(o u:Z)=(z⁻¹)^N*p.eval z:=hp u;rw[ag,af]at y;simp only[eval_mul,eval_pow,eval_X]
  have H:z^(N+M)*((z⁻¹)^N*p.eval z*((z⁻¹)^M*q.eval z))=z^(N+M):=by rw[y,cB]
  have j:z^(N+M)*((z⁻¹)^N*p.eval z*((z⁻¹)^M*q.eval z))=p.eval z*q.eval z:=by
   rw[bP];have hN:z^N*(z⁻¹)^N=1:=by rw[←bT,mul_inv_cancel₀ i,one_pow]
   have hM:z^M*(z⁻¹)^M=1:=by rw[←bT,mul_inv_cancel₀ i,one_pow]
   calc
    z^N*z^M*((z⁻¹)^N*p.eval z*((z⁻¹)^M*q.eval z))
     =(z^N*(z⁻¹)^N)*(z^M*(z⁻¹)^M)*(p.eval z*q.eval z):=by ring
    _=p.eval z*q.eval z:=by rw[hN,hM,cA,cA]
  change p.eval z*q.eval z=z^(N+M);rw[←j,H]
 have ah:p≠0:=left_ne_zero_of_mul (by rw[D];exact pow_ne_zero _ Polynomial.X_ne_zero)
 have l:∀z:Z,z≠0→p.eval z≠0:=by
  intro z w he;have:=tG (Polynomial.eval z) D;simp[he]at this;exact pow_ne_zero (N+M) w this.symm
 have e:p=Polynomial.C p.leadingCoeff*Polynomial.X^p.natDegree:=by
  suffices ∀r:Polynomial Z,r≠0→(∀z:Z,z≠0→ r.eval z≠0)→
   r=Polynomial.C r.leadingCoeff*Polynomial.X^r.natDegree from this p ah l
  intro r
  induction hd:r.natDegree using strong_induction_on generalizing r with
  | h d ih=>
   intro hr J;by_cases Q:d=0
   · subst Q;rw[Polynomial.eq_C_of_natDegree_eq_zero hd];simp
   · have Y:0<r.degree:=by
      rw[Polynomial.degree_eq_natDegree hr,hd];exact WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero Q)
     obtain⟨z,w⟩:=IsAlgClosed.exists_root r (wS Y);have i:z=0:=byContradiction fun h=>J z h w
     have aj:Polynomial.IsRoot r 0:= i▸w
     have aa:Polynomial.X ∣ r:=Polynomial.X_dvd_iff.mpr (Polynomial.coeff_zero_eq_eval_zero r▸aj)
     rcases aa with⟨s,rfl⟩
     have ab:s≠0:=right_ne_zero_of_mul hr
     have ac:s.natDegree=d-1:=by
      have:(Polynomial.X*s).natDegree=s.natDegree+1:=(by rw[cD,Polynomial.natDegree_mul_X ab]);omega
     have ak:∀z:Z,z≠0→s.eval z≠0:=fun z w he=>J z w (by simp[he])
     have ad:= ih (d-1) (by omega) s ac ab ak;rw[←ac]at ad
     have al:(Polynomial.X*s).leadingCoeff=s.leadingCoeff:=by
      rw[Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_X,cA]
     have am:Polynomial.X*(Polynomial.C s.leadingCoeff*Polynomial.X^s.natDegree)=
      Polynomial.C s.leadingCoeff*Polynomial.X^(s.natDegree+1):=by
      rw[←cC,cD Polynomial.X (Polynomial.C s.leadingCoeff),cC,←pow_succ']
     have an:s.natDegree+1=d:=(by omega);exact(tG (Polynomial.X* ·) ad).trans (by rw[am,al,an])
 have ao:p.leadingCoeff=1:=by have h:=hp 1;rw[map_one,val_one,e]at h;simpa using h.symm
 rw[ao,map_one,cA]at e;refine⟨(p.natDegree:ℤ)-(N:ℤ),fun t=>dJ ?_⟩
 have ap:(o t:Z)=((t:Z)⁻¹)^N*(t:Z)^p.natDegree:=by
  rw[hp t];conv_lhs=>rw[e]
  rw[eval_pow,eval_X]
 rw[ap,val_zpow_eq_zpow_val,zpow_sub₀ t.ne_zero,zpow_natCast,zpow_natCast,xG,cD,inv_pow]
private lemma oO(y:Zˣ→* oi)(bl:∀t:Zˣ,y t∈oF)(ac:∀a b:Fin 2,∃(N:ℕ) (p:Polynomial Z),
  ∀t:Zˣ,(y t).1 a b=((t:Z)⁻¹)^N*p.eval (t:Z))
 (cl:∃t:Zˣ,∃g∈oF,y t*g≠g*y t):
 ∃h∈oF,∃k:ℕ,1≤k∧∀t:Zˣ,(y t).1=h.1* !![(t:Z)^k,0;0,((t:Z)⁻¹)^k]*h⁻¹.1:=by
 have az:∃u:Zˣ,∃m:ℕ,3≤m∧Odd m∧u^m=1∧(y u).1≠1∧(y u).1≠ -1:=by
  let ζ:ℕ→Zˣ:=fun n=>mk0 (Complex.exp (2*pi*I/(2*(n:Z)+3))) (exp_ne_zero _)
  have aA:∀n:ℕ,ζ n^(2*n+3)=1:=by
   intro n;apply dJ;simp only[ζ,val_pow_eq_pow_val,val_mk0,val_one,←exp_nat_mul]
   have aj:(2*(n:Z)+3)≠0:=by exact_mod_cast (show 2*n+3≠0 by omega)
   have ak:((2*n+3:ℕ):Z)*(2*pi*I/(2*(n:Z)+3))=2*pi*I:=by push_cast;field_simp[aj]
   rw[ak,exp_two_pi_mul_I]
  have aH:Injective ζ:=by
   intro H J ak
   have h1:Complex.exp (2*pi*I/(2*(H:Z)+3))=Complex.exp (2*pi*I/(2*(J:Z)+3)):=
    tG (fun u:Zˣ=>(u:Z)) ak
   rw[Complex.exp_eq_exp_iff_exists_int]at h1;obtain⟨k,hk⟩:=h1
   have cm:(2*pi*I)≠0:=mul_ne_zero (mul_ne_zero two_ne_zero (xD.mpr pi_ne_zero)) I_ne_zero
   have al:(1:O)/(2*(H:O)+3)=1/(2*(J:O)+3)+(k:O):=by
    have hc:(1:Z)/(2*(H:Z)+3)=1/(2*(J:Z)+3)+(k:Z):=by
     apply mul_left_cancel₀ cm
     calc
      (2*pi*I)*(1/(2*(H:Z)+3))
       =2*pi*I/(2*(H:Z)+3):=mul_one_div _ _
      _=2*pi*I/(2*(J:Z)+3)+k*(2*pi*I):=hk
      _=(2*pi*I)*(1/(2*(J:Z)+3)+k):=by ring
    have:=tG Complex.re hc;have cn:(2*(H:Z)+3)=((2*(H:O)+3:O):Z):=by push_cast;ring
    have co:(2*(J:Z)+3)=((2*(J:O)+3:O):Z):=by push_cast;ring
    rw[cn,co,←ofReal_one,←ofReal_div,←ofReal_div,←ofReal_intCast,←ofReal_add,ofReal_re,ofReal_re]
     at this
    exact this
   have df:0<(1:O)/(2*(H:O)+3)∧(1:O)/(2*(H:O)+3)<1:=by
    constructor
    · positivity
    · rw[div_lt_one (by positivity)];linarith
   have dg:0<(1:O)/(2*(J:O)+3)∧(1:O)/(2*(J:O)+3)<1:=by
    constructor
    · positivity
    · rw[div_lt_one (by positivity)];linarith
   have cp:k=0:=by
    have b4:(-1:O)<(k:O)∧(k:O)<1:=by constructor<;>linarith
    have:(-1:ℤ)<k∧k<1:=⟨by exact_mod_cast b4.1,by exact_mod_cast b4.2⟩;omega
   rw[cp,Int.cast_zero,cG,one_div,one_div,inv_inj]at al;have:(H:O)=(J:O):=by linarith
   exact_mod_cast this
  by_contra bm;push Not at bm
  have cq:∀n:ℕ,(y (ζ n)).1=1∨(y (ζ n)).1= -1:=fun n=>by
   by_cases h1:(y (ζ n)).1=1
   · exact inl h1
   · exact inr (bm (ζ n) (2*n+3) (by omega) ⟨n+1,by omega⟩ (aA n) h1)
  have aq:∀c:qK,Set.Infinite {n:ℕ| (y (ζ n)).1=c}→∀t:Zˣ,(y t).1=c:=by
   intro c b5 t;ext a b;obtain⟨N,p,hp⟩:=ac a b
   have bt:p=Polynomial.C (c a b)*Polynomial.X^N:=by
    apply Polynomial.eq_of_infinite_eval_eq
    have cr:InjOn (fun n:ℕ=>((ζ n:Zˣ):Z)) {n:ℕ| (y (ζ n)).1=c}:=fun _ _ _ _ h=>aH (dJ h)
    refine(b5.image cr).mono ?_;rintro z ⟨n,hn,rfl⟩;have bn:(y (ζ n)).1 a b=c a b:=by rw[hn]
    rw[hp (ζ n)]at bn;simp only[eval_mul,eval_C,eval_pow,eval_X]
    have cs:((ζ n:Zˣ):Z)≠0:=(ζ n).ne_zero
    calc
     p.eval ((ζ n:Zˣ):Z)
      =((ζ n:Zˣ):Z)^N*((((ζ n:Zˣ):Z)⁻¹)^N*p.eval ((ζ n:Zˣ):Z)):=by
       rw[←cC,←bT,mul_inv_cancel₀ cs,one_pow,cA]
     _=c a b*((ζ n:Zˣ):Z)^N:=by rw[bn,cD]
   rw[hp t,bt,eval_mul,eval_C,eval_pow,eval_X]
   calc
    ((t:Z)⁻¹)^N*(c a b*(t:Z)^N)
     =c a b*(((t:Z)⁻¹*(t:Z))^N):=by rw[bT];ring
    _=c a b:=by rw[inv_mul_cancel₀ t.ne_zero,one_pow,cB]
  have bu:Set.Infinite ({n:ℕ| (y (ζ n)).1=1}∪{n:ℕ| (y (ζ n)).1= -1}):=by
   have ak:{n:ℕ| (y (ζ n)).1=1}∪{n:ℕ| (y (ζ n)).1= -1}=univ:=Set.eq_univ_of_forall fun n=>cq n
   rw[ak];exact Set.infinite_univ
  obtain⟨ah,ar,_,aj⟩:=cl;refine aj (dJ ?_);rcases Set.infinite_union.mp bu with h1 | h2
  · change(y ah).1*ar.1=ar.1*(y ah).1;rw[aq 1 h1 ah,cA,cB]
  · change(y ah).1*ar.1=ar.1*(y ah).1;rw[aq (-1) h2 ah];simp
 obtain⟨u,m,di,bv,cu,bo,_⟩:=az;let A:qK:=(y u).1;have aJ:A.det=1:=bl u
 have bw:A^m=1:=by
  have:=tG (fun g:oi=>g.1) (show y u^m=1 by rw[←map_pow,cu,map_one]);simpa[A]using this
 obtain⟨e,hμ₁⟩:∃e:Z,e^2-(A 0 0+A 1 1)*e+1=0:=by
  let q:Polynomial Z:=
   Polynomial.X^2-Polynomial.C (A 0 0+A 1 1)*Polynomial.X+1
  have cv:q.degree≠0:=by have cw:q.degree=2:=(by dsimp[q];compute_degree!);rw[cw];norm_num
  obtain⟨e,hr⟩:=IsAlgClosed.exists_root q cv;exact⟨e,by simpa[q]using hr⟩
 let l:Z:=A 0 0+A 1 1-e;have Y:e*l=1:=by dsimp[l];linear_combination -hμ₁
 have Q:e+l=A 0 0+A 1 1:=by dsimp[l];ring
 have bx:(A-e•(1:qK))*(A-l•(1:qK))=0:=by
  have hd:A 0 0*A 1 1-A 0 1*A 1 0=1:=by simpa[det_fin_two]using aJ
  ext i j;fin_cases i<;>fin_cases j<;>simp[mul_apply,sum_univ_two]
  · linear_combination -hd+Y-A 0 0*Q
  · linear_combination -A 0 1*Q
  · linear_combination -A 1 0*Q
  · linear_combination -hd+Y-A 1 1*Q
 have ab:e≠l:=by
  intro ak;let N:qK:=A-e•(1:qK);have b7:N*N=0:=by rw[←ak]at bx;exact bx
  have ax:∀k:ℕ,1≤k→ A^k=(e^k)•(1:qK)+((k:Z)*e^(k-1))•N:=by
   intro k hk
   induction k with
   | zero=>omega
   | succ k ih=>
    have b8:A=e•(1:qK)+N:=(by simp[N]);rcases k with _ | k
    · simp[b8]
    · rw[pow_succ,ih (by omega),b8];have cx:N*N=0:=b7
      have aU:((e^(k+1))•(1:qK)+(((k+1:ℕ):Z)*e^k)•N)*(e•(1:qK)+N)=(e^(k+1+1))•(1:qK)+
        (((k+1+1:ℕ):Z)*e^(k+1))•N:=by
       ext i j
       simp only[mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,
        one_mul,mul_one,cx,smul_zero,add_zero,
        Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,pow_succ,Nat.cast_succ]
       ring
      simpa only[add_sub_cancel]using aU
  have aa:=ax m (by omega);rw[bw]at aa;have bd:e^2=1:=by rw[←ak]at Y;simpa[sq]using Y
  have am:e=1:=by
   obtain⟨r,hr⟩:=bv;have bp:e^m=e:=(by rw[hr,bP,pow_one,pow_mul,bd,one_pow,cA]);by_cases be:N=0
   · rw[be,smul_zero,cG,bp]at aa;simpa using(tH (tH aa 0) 0).symm
   ·
    have aV:=tG (· *N) aa;simp[add_mul,b7,bp]at aV;obtain⟨i,hi⟩:=Function.ne_iff.mp be
    obtain⟨j,cy⟩:=Function.ne_iff.mp hi;have b9:N i j=e*N i j:=by simpa using tH (tH aV i) j
    exact mul_right_cancel₀ cy (by rw[cA];exact b9.symm)
  rw[am,one_pow,one_pow,cB,one_smul]at aa
  have be:((m:Z))•N=0:=by have:=tG (fun M=>M-(1:qK)) aa;simpa using this.symm
  have cz:(m:Z)≠0:=cast_ne_zero.mpr (by omega);have:N=0:=(smul_eq_zero.mp be).resolve_left cz
  have cP:A=1:=(by simpa[N,am,sub_eq_zero]using this);exact bo cP
 have cQ:A-l•(1:qK)≠0:=by
  intro D;have a0:A=l•(1:qK):=sub_eq_zero.mp D;have bz:A 0 0+A 1 1=l+l:=by simp[a0]
  exact ab (add_right_cancel (Q.trans bz))
 have cR:A-e•(1:qK)≠0:=by
  intro D;have a0:A=e•(1:qK):=sub_eq_zero.mp D;have bz:A 0 0+A 1 1=e+e:=by simp[a0]
  exact ab (add_left_cancel (Q.trans bz)).symm
 have ca:(A-l•(1:qK))*(A-e•(1:qK))=0:=by
  have hd:A 0 0*A 1 1-A 0 1*A 1 0=1:=by simpa[det_fin_two]using aJ
  ext i j;fin_cases i<;>fin_cases j<;>simp[mul_apply,sum_univ_two]
  · linear_combination -hd+Y-A 0 0*Q
  · linear_combination -A 0 1*Q
  · linear_combination -A 1 0*Q
  · linear_combination -hd+Y-A 1 1*Q
 have get_eig:∀μ ay:Z,(A - μ•(1:qK))*(A-ay•(1:qK))=0→
  A-ay•(1:qK)≠0→∃v:Fin 2→Z,v≠0∧A.mulVec v=μ•v:=by
  intro μ ay cb aj
  have cc:∃j:Fin 2,(fun i=>(A-ay•(1:qK)) i j)≠0:=by
   by_contra hc;push Not at hc;apply aj;ext i j;exact tH (hc j) i
  obtain⟨j,hj⟩:=cc;refine⟨fun i=>(A-ay•(1:qK)) i j,hj,?_⟩
  have hz:(A - μ•(1:qK)).mulVec (fun i=>(A-ay•(1:qK)) i j)=0:=by
   ext i;simpa[mulVec,dotProduct,mul_apply]using tH (tH cb i) j
  rw[Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,sub_eq_zero]at hz;exact hz
 obtain⟨v₁,cd,bf⟩:=get_eig e l bx cQ;obtain⟨o,cS,bg⟩:=get_eig l e ca cR;let d:Z:=v₁ 0*o 1-o 0*v₁ 1
 have bA:d≠0:=by
  intro a1
  have al:o 1•(A.mulVec v₁)-v₁ 1•(A.mulVec o)=(e*o 1)•v₁ - (l*v₁ 1)•o:=by
   rw[bf,bg,smul_smul,smul_smul,cD (o 1),cD (v₁ 1)]
  have ce:o 1•v₁ - v₁ 1•o=0:=by ext i;fin_cases i<;>simp<;>[linear_combination a1;ring]
  have cf:o 1•(A.mulVec v₁)-v₁ 1•(A.mulVec o)=0:=by
   rw[←mulVec_smul,←mulVec_smul,←Matrix.mulVec_sub,ce,mulVec_zero]
  rw[cf]at al
  have h1:(e-l)*(v₁ 1*o 1)=0:=by
   have cZ:0=e*o 1*v₁ 1-l*v₁ 1*o 1:=(by simpa using tH al 1);linear_combination -cZ
  have D:(e-l)*(v₁ 0*o 1)=0:=by
   have bh:0=e*o 1*v₁ 0-l*v₁ 1*o 0:=(by simpa using tH al 0);linear_combination -bh-l*a1
  have an:e-l≠0:=xU.mpr ab
  have a2:o 1=0:=by
   by_contra a3
   have c0:v₁ 1=0:=(mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left an)).resolve_right a3
   have c1:v₁ 0=0:=(mul_eq_zero.mp ((mul_eq_zero.mp D).resolve_left an)).resolve_right a3
   exact cd (by ext i;fin_cases i<;>simp[c1,c0])
  have bq:o 0≠0:=fun bi=>cS (by ext i;fin_cases i<;>simp[bi,a2])
  have br:v₁ 1=0:=by
   have:o 0*v₁ 1=0:=by dsimp[d]at a1;rw[a2]at a1;linear_combination -a1
   exact(mul_eq_zero.mp this).resolve_left bq
  have a4:o 0•(A.mulVec v₁)-v₁ 0•(A.mulVec o)=0:=by
   rw[←mulVec_smul,←mulVec_smul,←Matrix.mulVec_sub]
   have:o 0•v₁ - v₁ 0•o=0:=by ext i;fin_cases i<;>simp[br,a2,mul_comm (v₁ 0)]
   rw[this,mulVec_zero]
  rw[bf,bg]at a4;have bh:=tH a4 0;simp at bh
  have:(e-l)*(v₁ 0*o 0)=0:=by have cg:o 0*(e*v₁ 0)-v₁ 0*(l*o 0)=0:=bh;linear_combination cg
  have ch:v₁ 0=0:=(mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left an)).resolve_right bq
  exact cd (by ext i;fin_cases i<;>simp[ch,br])
 let P:qK:= !![v₁ 0,d⁻¹*o 0;v₁ 1,d⁻¹*o 1]
 have ae:P.det=1:=by
  simp[P,det_fin_two]
  calc
   v₁ 0*(d⁻¹*o 1)-d⁻¹*o 0*v₁ 1=d⁻¹*d:=by dsimp[d];ring
   _=1:=xI bA
 let D:oi:=uP P ae
 have c2:A*P=P* !![e,0;0,l]:=by
  have a5:=tH bf 0;have bj:=tH bf 1;have bi:=tH bg 0;have a3:=tH bg 1
  simp[mulVec,dotProduct,sum_univ_two]at a5 bj bi a3
  ext i j;fin_cases i<;>fin_cases j<;>simp[P,mul_apply,sum_univ_two]
  · linear_combination a5
  · linear_combination d⁻¹*bi
  · linear_combination bj
  · linear_combination d⁻¹*a3
 have ao:(D⁻¹*y u*D).1= !![e,0;0,l]:=by
  change D⁻¹.1*A*P=_;rw[cC,c2,←cC];have:D⁻¹.1*P=1:=tG (fun g:oi=>g.1) (inv_mul_cancel D);rw[this,cA]
 let w:Zˣ→* oi:=
  {toFun:=fun t=>D⁻¹*y t*D
   map_one':=by simp
   map_mul':=fun s t=>by simp[mul_assoc]}
 have af:∀t:Zˣ,(w t).1 0 1=0∧(w t).1 1 0=0:=by
  intro t
  have a6:(w t).1* !![e,0;0,l]= !![e,0;0,l]*(w t).1:=by
   rw[←ao];change(w t*w u).1=(w u*w t).1;rw[←map_mul,←map_mul,cD]
  have ci:=tH (tH a6 0) 1;have a5:=tH (tH a6 1) 0;simp[mul_apply,sum_univ_two]at ci a5
  have aj:e-l≠0:=xU.mpr ab;refine⟨?_,?_⟩
  · exact(mul_eq_zero.mp (show(e-l)*(w t).1 0 1=0 by linear_combination -ci)).resolve_left aj
  · exact(mul_eq_zero.mp (show(e-l)*(w t).1 1 0=0 by linear_combination a5)).resolve_left aj
 have a7:∀t:Zˣ,(w t).1 0 0*(w t).1 1 1=1:=by
  intro t;have c3:(w t).1.det=1:=oF.mul_mem (oF.mul_mem (oF.inv_mem ae) (bl t)) ae
  have bs:(w t).1.det=1:=c3;rw[wC,(af t).1,(af t).2,mul_zero,gF]at bs;exact bs
 let χ:Zˣ→* Zˣ:=
  {toFun:=fun t=>⟨(w t).1 0 0,(w t).1 1 1,a7 t,by rw[cD];exact a7 t⟩
   map_one':=dJ (by simp[w])
   map_mul':=fun s t=>dJ (by
    change(w (s*t)).1 0 0=(w s).1 0 0*(w t).1 0 0
    have:(w (s*t)).1 0 0=((w s).1*(w t).1) 0 0:=(by rw[map_mul];rfl);rw[this,wA,yX]
    have cj:(w s).1 0 1=0:=(af s).1
    rw[cj,zero_mul,cG])}
 have au:∀a b:Fin 2,∃(N:ℕ) (p:Polynomial Z),∀t:Zˣ,(w t).1 a b=((t:Z)⁻¹)^N*p.eval (t:Z):=by
  have a8:∀a9 ba:Zˣ→Z,(∃(N:ℕ) (p:Polynomial Z),∀t:Zˣ,a9 t=((t:Z)⁻¹)^N*p.eval (t:Z))→
   (∃(N:ℕ) (p:Polynomial Z),∀t:Zˣ,ba t=((t:Z)⁻¹)^N*p.eval (t:Z))→
   ∃(N:ℕ) (p:Polynomial Z),∀t:Zˣ,a9 t+ba t=((t:Z)⁻¹)^N*p.eval (t:Z):=by
   rintro a9 ba ⟨N₁,av,h1⟩ ⟨N₂,aw,h2⟩;refine⟨N₁+N₂,Polynomial.X^N₂*av+Polynomial.X^N₁*aw,fun t=> ?_⟩
   have ht:(t:Z)≠0:=t.ne_zero;have c4:((t:Z)⁻¹)^N₂*(t:Z)^N₂=1:=by rw[←bT,inv_mul_cancel₀ ht,one_pow]
   have c5:((t:Z)⁻¹)^N₁*(t:Z)^N₁=1:=(by rw[←bT,inv_mul_cancel₀ ht,one_pow]);rw[h1 t,h2 t,bP]
   simp only[eval_add,eval_mul,eval_pow,eval_X]
   calc
    ((t:Z)⁻¹)^N₁*av.eval (t:Z)+((t:Z)⁻¹)^N₂*aw.eval (t:Z)
     =((t:Z)⁻¹)^N₁*(((t:Z)⁻¹)^N₂*(t:Z)^N₂)*av.eval (t:Z)+
      ((t:Z)⁻¹)^N₂*(((t:Z)⁻¹)^N₁*(t:Z)^N₁)*aw.eval (t:Z):=by
      rw[c4,c5,cB,cB]
    _=((t:Z)⁻¹)^N₁*((t:Z)⁻¹)^N₂*((t:Z)^N₂*av.eval (t:Z)+(t:Z)^N₁*aw.eval (t:Z)):=by ring
  have ai:∀(c:Z) (f:Zˣ→Z),(∃(N:ℕ) (p:Polynomial Z),∀t:Zˣ,f t=((t:Z)⁻¹)^N*p.eval (t:Z))→
   ∃(N:ℕ) (p:Polynomial Z),∀t:Zˣ,c*f t=((t:Z)⁻¹)^N*p.eval (t:Z):=by
   rintro c f ⟨N,p,hp⟩;exact⟨N,Polynomial.C c*p,fun t=>by simp[hp t,mul_left_comm]⟩
  intro a b
  have aU:∀t:Zˣ,(w t).1 a b=(D⁻¹.1 a 0*D.1 0 b)*(y t).1 0 0+(D⁻¹.1 a 0*D.1 1 b)*(y t).1 0 1+
   (D⁻¹.1 a 1*D.1 0 b)*(y t).1 1 0+
   (D⁻¹.1 a 1*D.1 1 b)*(y t).1 1 1:=by
   intro t;change(D⁻¹.1*(y t).1*D.1) a b=_;simp[mul_apply,sum_univ_two];ring
  rcases a8 _ _ (a8 _ _ (a8 _ _ (ai _ _ (ac 0 0)) (ai _ _ (ac 0 1)))
   (ai _ _ (ac 1 0))) (ai _ _ (ac 1 1))with⟨N,p,hp⟩
  exact⟨N,p,fun t=>(aU t).trans (hp t)⟩
 rcases kj χ (au 0 0) (by
  obtain⟨M,q,hq⟩:=au 1 1;refine⟨M,q,fun t=> ?_⟩;rw[←cT]
  exact hq t)with⟨r,hr⟩
 have bB:∀t:Zˣ,(w t).1= !![(t:Z)^r,0;0,(t:Z)^(-r)]:=by
  intro t
  have c6:(w t).1 0 0=(t:Z)^r:=by
   exact(tG (fun x:Zˣ=>(x:Z)) (hr t)).trans (val_zpow_eq_zpow_val t r)
  have bj:(w t).1 1 1=(t:Z)^(-r):=by
   have h1:(((χ t)⁻¹:Zˣ):Z)=(((t^r)⁻¹:Zˣ):Z):=tG (fun x:Zˣ=>((x⁻¹:Zˣ):Z)) (hr t)
   rw[←zpow_neg,val_zpow_eq_zpow_val]at h1;exact h1
  ext i j;fin_cases i<;>fin_cases j<;>simp[c6,bj,(af t).1,(af t).2]
 have ag:∀t:Zˣ,(y t).1=D.1* !![(t:Z)^r,0;0,(t:Z)^(-r)]*D⁻¹.1:=by
  intro t;rw[←bB t];change(y t).1=(D*(D⁻¹*y t*D)*D⁻¹).1;simp[mul_assoc]
 have c7:r≠0:=by
  intro D;subst D;apply bo;have bM:=ag u;simp only[zpow_zero,neg_zero]at bM
  have c8:(!![(1:Z),0;0,1]:qK)=1:=by ext i j;fin_cases i<;>fin_cases j<;>rfl
  rw[c8,cB]at bM;exact bM.trans (tG (fun x:oi=>x.1) (mul_inv_cancel D))
 rcases lt_or_gt_of_ne c7 with c9 | da
 · let k:ℕ:=(-r).toNat;have bN:1≤k:=(by omega);have b0:r= -(k:ℤ):=by omega
   let sw:oi:=uP !![0, -1;1,0] (by simp[det_fin_two])
   refine⟨D*sw,oF.mul_mem ae (kR _ _),k,bN,fun t=> ?_⟩
   rw[ag t,b0,neg_neg,zpow_natCast,zpow_neg,zpow_natCast,inv_pow,mul_inv_rev]
   have bb:sw⁻¹.1= !![0,1; -1,0]:=by
    have hs:=kA !![(0:Z), -1;1,0] (by simp[det_fin_two]);change(uP _ _)⁻¹.1=_;rw[hs]
    ext i j;fin_cases i<;>fin_cases j<;>simp
   have b1: !![((t:Z)⁻¹)^k,0;0,(t:Z)^k]=sw.1* !![(t:Z)^k,0;0,((t:Z)⁻¹)^k]*sw⁻¹.1:=by
    rw[bb];ext i j;fin_cases i<;>fin_cases j<;>simp[sw,uP]
   have bc:(!![((t:Z)^k)⁻¹,0;0,(t:Z)^k]:qK)=sw.1* !![(t:Z)^k,0;0,((t:Z)⁻¹)^k]*sw⁻¹.1:=by
    simpa only[inv_pow]using b1
   rw[bc];change _=(D.1*sw.1)*_*(sw⁻¹.1*D⁻¹.1);simp only[mul_assoc,inv_pow]
 · let k:ℕ:=r.toNat;have bN:1≤k:=(by omega);have b0:r=(k:ℤ):=(by omega);refine⟨D,ae,k,bN,fun t=> ?_⟩
   rw[ag t,b0,zpow_natCast,zpow_neg,zpow_natCast,inv_pow]
private lemma od(A B D:qK)(d:∀a b,‖D a b‖≤1):‖(A*D*B) 1 0‖≤(‖A 1 0‖+‖A 1 1‖)*(‖B 0 0‖+‖B 1 0‖):=by
 calc
  ‖(A*D*B) 1 0‖
   =‖∑ a:Fin 2,∑ b:Fin 2,A 1 a*B b 0*D a b‖:=tG norm (by simp[mul_apply,sum_univ_two];ring)
  _≤∑ a:Fin 2,‖∑ b:Fin 2,A 1 a*B b 0*D a b‖:=norm_sum_le _ _
  _≤∑ a:Fin 2,∑ b:Fin 2,‖A 1 a‖*‖B b 0‖:=
   sum_le_sum fun a _=>yP (norm_sum_le _ _) (sum_le_sum fun b _=>by
    rw[sE,sE];exact aZ (by positivity) (d a b))
  _=(‖A 1 0‖+‖A 1 1‖)*(‖B 0 0‖+‖B 1 0‖):=by simp[sum_univ_two];ring
private lemma kt{h:oi}(hh:h∈oF){k:ℕ}(hk:1≤k)(d:Zˣ→* oi)
 (Q:∀t:Zˣ,(d t).1=h.1* !![(t:Z)^k,0;0,((t:Z)⁻¹)^k]*h⁻¹.1)
 (M:qK)
 (hP:(∃g:oi,g∈oF∧g.1=M)∧∃l:oi,l∈oF∧∀ε:O,0<ε→∃Y:O,0<Y∧
   ∀t:Zˣ,‖(t:Z)‖<Y→∀a b:Fin 2,‖((d t).1*M*(d t⁻¹).1-l.1) a b‖<ε):
 ∃(u:Zˣ) (b:Z),M=h.1* !![(u:Z),b;0,((u⁻¹:Zˣ):Z)]*h⁻¹.1:=by
 rcases hP with⟨⟨g,hg,rfl⟩,⟨l,_,hl⟩⟩
 let B:qK:=h⁻¹.1*g.1*h.1;let L:qK:=h⁻¹.1*l.1*h.1
 have aa:∀t:Zˣ,h⁻¹.1*((d t).1*g.1*(d t⁻¹).1-l.1)*h.1= !![(t:Z)^k,0;0,((t:Z)⁻¹)^k]*B*
    !![((t:Z)⁻¹)^k,0;0,(t:Z)^k]-L:=by
  intro t;have am:h⁻¹.1*h.1=1:=tG (fun x:oi=>x.1) (inv_mul_cancel h)
  rw[Matrix.mul_sub,Matrix.sub_mul,Q t,Q t⁻¹];simp only[val_inv_eq_inv_val,inv_inv,B,L]
  have ab:h⁻¹.1*(h.1* !![(t:Z)^k,0;0,((t:Z)⁻¹)^k]*h⁻¹.1*g.1*
   (h.1* !![((t:Z)⁻¹)^k,0;0,(t:Z)^k]*h⁻¹.1))*h.1=
   !![(t:Z)^k,0;0,((t:Z)⁻¹)^k]*(h⁻¹.1*g.1*h.1)*
   !![((t:Z)⁻¹)^k,0;0,(t:Z)^k]:=by
   simp only[mul_assoc];simp only[←mul_assoc h⁻¹.1 h.1,am,one_mul,mul_one]
  exact tG (· - L) ab
 have ag:B 1 0=0:=by
  by_contra an;let C:O:=(‖h⁻¹.1 1 0‖+‖h⁻¹.1 1 1‖)*(‖h.1 0 0‖+‖h.1 1 0‖);obtain⟨Y,ah,ao⟩:=hl 1 bZ
  have y:∀r:O,0<r→ r<Y→(r⁻¹)^(2*k)*‖B 1 0‖≤C+‖L 1 0‖:=by
   intro r hr av;let t:Zˣ:=mk0 (r:Z) (xD.mpr (wS hr))
   have ht:‖(t:Z)‖<Y:=(by change‖(r:Z)‖<Y;rwa[wJ,cU hr.le]);let D:qK:=(d t).1*g.1*(d t⁻¹).1-l.1
   have hD:∀a b:Fin 2,‖D a b‖≤1:=fun a b=>le_of_lt (ao t ht a b)
   have H:(h⁻¹.1*D*h.1) 1 0=(((t:Z)⁻¹)^k)*B 1 0*(((t:Z)⁻¹)^k)-L 1 0:=by
    have hc:=tH (tH (aa t) 1) 0
    simp only[D,Matrix.sub_apply,mul_apply,sum_univ_two,of_apply,
     cons_val_zero,cons_val_one,zero_mul,mul_zero,add_zero,zero_add,
     inv_pow]at hc ⊢
    exact hc
   have al:‖(h⁻¹.1*D*h.1) 1 0‖≤C:=od h⁻¹.1 h.1 D hD
   have J:(r⁻¹)^(2*k)*‖B 1 0‖=‖(((t:Z)⁻¹)^k)*B 1 0*(((t:Z)⁻¹)^k)‖:=by
    simp only[norm_mul,norm_pow,norm_inv,t,val_mk0,norm_real,
     norm_of_nonneg (le_of_lt hr),two_mul,pow_add]
    ring
   rw[J]
   have ax:‖(((t:Z)⁻¹)^k)*B 1 0*(((t:Z)⁻¹)^k)‖≤‖(h⁻¹.1*D*h.1) 1 0‖+‖L 1 0‖:=by
    rw[H];simpa using yV (((t:Z)⁻¹)^k*B 1 0*((t:Z)⁻¹)^k-L 1 0) (L 1 0)
   linarith
  have ac:0<‖B 1 0‖:=rD.mpr an;let w:O:=max 1 ((C+‖L 1 0‖+1)/‖B 1 0‖);let r:O:=min (Y/2) (1/(w+1))
  have e:0<r:=sP (yT ah) (by positivity);have ad:r<Y:=zS (yL _ _) (fM ah)
  have ae:w+1≤r⁻¹:=by
   have:r≤1/(w+1):=yM _ _;rw[one_div]at this
   have aV:0<w+1:=zR zero_lt_one (by linarith[yN 1 ((C+‖L 1 0‖+1)/‖B 1 0‖)])
   calc
    w+1=((w+1)⁻¹)⁻¹:=(inv_inv _).symm
    _≤r⁻¹:=wO e this
  have ai:w+1≤(r⁻¹)^(2*k):=by
   have h1:1≤r⁻¹:=by linarith[yN 1 ((C+‖L 1 0‖+1)/‖B 1 0‖)]
   calc
    w+1≤(r⁻¹)^1:=by simpa using ae
    _≤(r⁻¹)^(2*k):=pow_le_pow_right₀ h1 (by omega)
  have ay:C+‖L 1 0‖+1≤(r⁻¹)^(2*k)*‖B 1 0‖:=by
   have hM:(C+‖L 1 0‖+1)/‖B 1 0‖≤w:=yO _ _;have:C+‖L 1 0‖+1≤w*‖B 1 0‖:=(div_le_iff₀ ac).mp hM
   nlinarith
  linarith[y r e ad]
 have o:B 0 0*B 1 1=1:=by
  have aq:B.det=1:=by
   dsimp[B];rw[det_mul,det_mul];have h1:h⁻¹.1.det=1:=oF.inv_mem hh;have h2:g.1.det=1:=hg
   have h3:h.1.det=1:=hh;rw[h1,h2,h3,cA,cA]
  rwa[wC,ag,mul_zero,gF]at aq
 let u:Zˣ:=⟨B 0 0,B 1 1,o,by rw[cD];exact o⟩;refine⟨u,B 0 1,?_⟩
 have ak:B= !![(u:Z),B 0 1;0,((u⁻¹:Zˣ):Z)]:=by ext i j;fin_cases i<;>fin_cases j<;>simp[u,ag]
 rw[←ak];have h1:h.1*h⁻¹.1=1:=tG (fun x:oi=>x.1) (mul_inv_cancel h)
 have af:h.1*(h⁻¹.1*g.1*h.1)*h⁻¹.1=g.1:=by
  calc
   h.1*(h⁻¹.1*g.1*h.1)*h⁻¹.1
    =(h.1*h⁻¹.1)*g.1*(h.1*h⁻¹.1):=by simp only[mul_assoc]
   _=g.1:=by rw[h1,cA,cB]
 exact af.symm
private lemma ua(X:qK):(∀t:Z,∃g:oi,g∈oF∧toContinuousLinearMap (toLin' g.1)=
   exp (t•toContinuousLinearMap (toLin' X)))↔
 X 0 0+X 1 1=0:=by
 let d:qK→((Fin 2→Z)→L[Z] (Fin 2→Z)):=
  fun M=>toContinuousLinearMap (toLin' M)
 let e:((Fin 2→Z)→L[Z] (Fin 2→Z))→qK:=
  fun L=>LinearMap.toMatrix' L.toLinearMap
 have r:∀M:qK,e (d M)=M:=fun M=>LinearMap.toMatrix'_toLin' M
 have Y:∀ab ac:(Fin 2→Z)→L[Z] (Fin 2→Z),e (ab*ac)=e ab*e ac:=fun ab ac=>
  LinearMap.toMatrix'_comp ab.toLinearMap ac.toLinearMap
 have aa:e 1=1:=LinearMap.toMatrix'_id
 have J:∀M:qK,(e (exp (d M))).det=Complex.exp (M 0 0+M 1 1):=by
  intro M;let E:Z→qK:=fun s=>e (exp (s•d M))
  have aw:E 0=1:=by
   have hz:(0:Z)•d M=0:=zero_smul Z (d M);dsimp only[E];rw[hz,NormedSpace.exp_zero];exact aa
  have ap:∀j l:Z,E (j+l)=E j*E l:=fun j l=>by
   have ha:(j+l)•d M=j•d M+l•d M:=add_smul j l (d M)
   have aq:Commute (j•d M) (l•d M):=by
    ext v i;change(j•d M) ((l•d M) v) i=(l•d M) ((j•d M) v) i
    simp only[smul_apply,map_smul,smul_smul,mul_comm j l]
   have af:exp (j•d M+l•d M)=exp (j•d M)*exp (l•d M):=by
    set ad:=j•d M;set ae:=l•d M
    have D:∀B:(Fin 2→Z)→L[Z] (Fin 2→Z),tD (fun n:ℕ=>‖((n.factorial:Z)⁻¹)•B^n‖):=fun B=>by
     have ax:tD (fun n:ℕ=>(n.factorial:O)⁻¹*‖B‖^n):=by
      simpa only[div_eq_inv_mul]using Real.summable_pow_div_factorial ‖B‖
     refine gS (fun _=>zO _) (fun n=> ?_) ax;rw[norm_smul,sS,Complex.norm_natCast]
     exact zT (norm_pow_le B n) (gL.mpr (gJ _))
    simp only[NormedSpace.exp_eq_tsum Z]
    rw[tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (D ad) (D ae)];refine dE fun n=> ?_
    rw[aq.add_pow',smul_sum];refine dF fun y a3=> ?_
    have ay:y.1+y.2=n:=mem_antidiagonal.mp a3
    have a4:(y.1.factorial:Z)≠0:=cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have a5:(y.2.factorial:Z)≠0:=cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have ar:(n.factorial:Z)≠0:=cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have a6:(n.choose y.1:Z)*(y.1.factorial:Z)*(y.2.factorial:Z)=(n.factorial:Z):=by
     have hn:=Nat.choose_mul_factorial_mul_factorial (n:=n) (k:=y.1) (by omega)
     rw[show n-y.1=y.2 by omega]at hn
     exact_mod_cast hn
    have a7:(n.factorial:Z)⁻¹*(n.choose y.1:Z)=(y.1.factorial:Z)⁻¹*(y.2.factorial:Z)⁻¹:=by
     field_simp[a4,a5,ar];linear_combination a6
    rw[←Nat.cast_smul_eq_nsmul Z,smul_smul,a7];ext v i
    change((y.1.factorial:Z)⁻¹*(y.2.factorial:Z)⁻¹)*((ad^y.1*ae^y.2) v i)=
     (y.1.factorial:Z)⁻¹*((ad^y.1) ((y.2.factorial:Z)⁻¹•(ae^y.2) v) i)
    rw[map_smul];change _=(y.1.factorial:Z)⁻¹*((y.2.factorial:Z)⁻¹*((ad^y.1*ae^y.2) v i));ring
   dsimp only[E];rw[ha,af];exact Y _ _
  have o:∀a b:Fin 2,HasDerivAt (fun s:Z=>E s a b) (M a b) 0:=by
   have am:HasDerivAt (fun s:Z=>exp (s•d M)) (d M) 0:=by
    have h1:HasDerivAt (fun s:Z=>s•d M) (d M) 0:=by simpa using(dT (0:Z)).smul_const (d M)
    have h2:HasFDerivAt (exp:((Fin 2→Z)→L[Z] (Fin 2→Z))→_)
     (ContinuousLinearMap.id Z _) 0:=hasFDerivAt_exp_zero
    have hz:(0:Z)•d M=0:=zero_smul Z (d M)
    have a8:HasFDerivAt (exp:((Fin 2→Z)→L[Z] (Fin 2→Z))→_)
     (ContinuousLinearMap.id Z _) ((0:Z)•d M):=by rw[hz];exact h2
    exact(a8.comp_hasDerivAt (0:Z) h1).congr_deriv rfl
   intro a b
   let ev:((Fin 2→Z)→L[Z] (Fin 2→Z))→L[Z] Z:=
    (ContinuousLinearMap.proj a).comp (apply Z (Fin 2→Z) (Pi.single b 1))
   have aH:∀L,ev L=e L a b:=fun L=>by simp[ev,e,LinearMap.toMatrix'_apply]
   have hd:=ev.hasFDerivAt.comp_hasDerivAt 0 am
   have ah:(fun s:Z=>E s a b)=ev ∘ (fun s:Z=>exp (s•d M)):=by funext s;exact(aH _).symm
   rw[ah,show M a b=ev (d M)by rw[aH,r]];exact hd
  have ai:HasDerivAt (fun s:Z=>(E s).det) (M 0 0+M 1 1) 0:=by
   have ar:(fun s:Z=>(E s).det)=fun s=>E s 0 0*E s 1 1-E s 0 1*E s 1 0:=by funext s;exact wC (E s)
   rw[ar];have h:=((o 0 0).mul (o 1 1)).sub ((o 0 1).mul (o 1 0))
   have aJ:M 0 0*E 0 1 1+E 0 0 0*M 1 1-(M 0 1*E 0 1 0+E 0 0 1*M 1 0)=M 0 0+M 1 1:=by simp[aw]
   rwa[aJ]at h
  have an:∀s:Z,HasDerivAt (fun u:Z=>(E u).det) ((E s).det*(M 0 0+M 1 1)) s:=by
   intro s
   have aj:HasDerivAt (fun w:Z=>(E (s+w)).det) ((E s).det*(M 0 0+M 1 1)) 0:=by
    have ah:(fun w:Z=>(E (s+w)).det)=fun w=>(E s).det*(E w).det:=by funext w;rw[ap,det_mul]
    rw[ah];exact ai.const_mul (E s).det
   let Q:Z→Z:=(fun u=>u-s);have aU:HasDerivAt Q 1 s:=by simpa[Q]using(dT s).sub_const s
   have aV:HasDerivAt (fun w:Z=>(E (s+w)).det)
    ((E s).det*(M 0 0+M 1 1)) (Q s):=by dsimp[Q];rw[cH];exact aj
   have au:=(HasDerivAt.comp s aV aU).congr_deriv (cB _)
   have a0:(fun w:Z=>(E (s+w)).det) ∘ Q=fun u:Z=>(E u).det:=by funext u;simp[Q]
   rwa[a0]at au
  let φ:Z→Z:=fun s=>(E s).det*Complex.exp (-(s*(M 0 0+M 1 1)))
  have ak:∀s:Z,HasDerivAt φ 0 s:=by
   intro s
   have he:HasDerivAt (fun u:Z=>Complex.exp (-(u*(M 0 0+M 1 1))))
    (Complex.exp (-(s*(M 0 0+M 1 1)))*(-(M 0 0+M 1 1))) s:=by
    have a1:HasDerivAt (fun u:Z=> -(u*(M 0 0+M 1 1))) (-(M 0 0+M 1 1)) s:=by
     have:=((dT s).mul_const (M 0 0+M 1 1)).neg;rwa[cA]at this
    exact HasDerivAt.comp s (hasDerivAt_exp (-(s*(M 0 0+M 1 1)))) a1
   have hp:=(an s).mul he
   have ba:(E s).det*(M 0 0+M 1 1)*Complex.exp (-(s*(M 0 0+M 1 1)))+
    (E s).det*(Complex.exp (-(s*(M 0 0+M 1 1)))* -(M 0 0+M 1 1))=0:=by ring
   rwa[ba]at hp
  have H:φ 1=φ 0:=by
   apply is_const_of_deriv_eq_zero (fun s=>(ak s).differentiableAt);intro s;exact(ak s).deriv
  have h0:φ 0=1:=(by simp[φ,aw,det_one]);rw[h0]at H
  have h1:(E 1).det=Complex.exp (M 0 0+M 1 1):=by
   calc
    (E 1).det
     =(E 1).det*Complex.exp (-(1*(M 0 0+M 1 1)))*Complex.exp (M 0 0+M 1 1):=by rw[cC,←exp_add];simp
    _=Complex.exp (M 0 0+M 1 1):=by change φ 1*_=_;rw[H,cA]
  simpa[E]using h1
 constructor
 · intro h;by_contra bb;let t:Z:=(X 0 0+X 1 1)⁻¹;obtain⟨g,hg,bc⟩:=h t
   have h1:(e (d g.1)).det=1:=(by rw[r];exact hg);have av:t•d X=d (t•X):=by ext v i;simp[d]
   have ao:(e (exp (d (t•X)))).det=1:=(by rw[←av,←bc];exact h1);rw[J]at ao
   have aj:(t•X) 0 0+(t•X) 1 1=1:=by
    simp only[Matrix.smul_apply,smul_eq_mul,←mul_add,t,inv_mul_cancel₀ bb]
   rw[aj]at ao
   have bk:zI 1=1:=by
    have he:Complex.exp (1:Z)=((zI 1:O):Z):=(by rw[←ofReal_one,ofReal_exp]);rw[he]at ao
    exact Complex.ofReal_injective (ao.trans ofReal_one.symm)
   linarith[Real.one_lt_exp_iff.mpr (bZ:(0:O)<1)]
 · intro aj t;let M:qK:=e (exp (d (t•X)))
   have al:M.det=1:=by
    rw[J]
    have:(t•X) 0 0+(t•X) 1 1=0:=by simp only[Matrix.smul_apply,smul_eq_mul,←mul_add,aj,mul_zero]
    rw[this,Complex.exp_zero]
   refine⟨uP M al,kR M al,?_⟩
   have ag:∀L,d (e L)=L:=fun L=>by
    apply ContinuousLinearMap.coe_injective;exact LinearMap.toMatrix'.injective (r (e L))
   have av:t•d X=d (t•X):=(by ext v i;simp[d]);change d M=_;rw[ag,av]
private lemma kH{h:oi}(_:h∈oF){k:ℕ}(hk:1≤k)(H:Zˣ→* oi)
 (J:∀t:Zˣ,(H t).1=h.1* !![(t:Z)^k,0;0,((t:Z)⁻¹)^k]*h⁻¹.1)
 (u:Zˣ) (b:Z)
 (W:Submodule Z qK)
 (hW:(W:Set qK)={X:qK|X 0 0+X 1 1=0∧∃Y:qK,Y 0 0+Y 1 1=0∧∀ε:O,0<ε→∃δ:O,0<δ∧∀t:Zˣ,‖(t:Z)‖<δ→
    ∀a c:Fin 2,‖((H t).1*X*(H t⁻¹).1-Y) a c‖<ε})
 (T:W→ₗ[Z] W)
 (hT:∀ξ:W,(T ξ:qK)=(h.1* !![(u:Z),b;0,((u⁻¹:Zˣ):Z)]*h⁻¹.1)*ξ.1*
  (h.1* !![((u⁻¹:Zˣ):Z), -b;0,(u:Z)]*h⁻¹.1)):
 LinearMap.det T=(u:Z)^2:=by
 have Q:h⁻¹.1*h.1=1:=tG (fun x:oi=>x.1) (inv_mul_cancel h)
 have aU:h.1*h⁻¹.1=1:=tG (fun x:oi=>x.1) (mul_inv_cancel h)
 have d:∀B:qK,(h.1*B*h⁻¹.1) 0 0+(h.1*B*h⁻¹.1) 1 1=B 0 0+B 1 1:=by
  intro B;have:(h.1*B*h⁻¹.1).trace=B.trace:=by rw[trace_mul_comm,←cC,Q,cA]
  simpa[trace,sum_univ_two]using this
 have aa:∀X:qK,X∈W↔∃x y:Z,X=h.1* !![x,y;0, -x]*h⁻¹.1:=by
  intro X;change X∈(W:Set qK)↔_;rw[hW];constructor
  · rintro⟨ap,Y,_,hY⟩;let B:qK:=h⁻¹.1*X*h.1;let L:qK:=h⁻¹.1*Y*h.1
    have aq:X=h.1*B*h⁻¹.1:=by
     dsimp[B]
     calc
      X=(h.1*h⁻¹.1)*X*(h.1*h⁻¹.1):=by rw[aU,cA,cB]
      _=h.1*(h⁻¹.1*X*h.1)*h⁻¹.1:=by simp only[mul_assoc]
    have af:∀t:Zˣ,h⁻¹.1*((H t).1*X*(H t⁻¹).1-Y)*h.1= !![(t:Z)^k,0;0,((t:Z)⁻¹)^k]*B*
      !![((t:Z)⁻¹)^k,0;0,(t:Z)^k]-L:=by
     intro t;rw[Matrix.mul_sub,Matrix.sub_mul,J t,J t⁻¹];simp only[val_inv_eq_inv_val,inv_inv,B,L]
     have o:h⁻¹.1*(h.1* !![(t:Z)^k,0;0,((t:Z)⁻¹)^k]*h⁻¹.1*X*
      (h.1* !![((t:Z)⁻¹)^k,0;0,(t:Z)^k]*h⁻¹.1))*h.1=
      !![(t:Z)^k,0;0,((t:Z)⁻¹)^k]*(h⁻¹.1*X*h.1)*
      !![((t:Z)⁻¹)^k,0;0,(t:Z)^k]:=by
      simp only[mul_assoc];simp only[←mul_assoc h⁻¹.1 h.1,Q,one_mul,mul_one]
     exact tG (· - L) o
    have aV:B 1 0=0:=by
     by_contra a0;let C:O:=(‖h⁻¹.1 1 0‖+‖h⁻¹.1 1 1‖)*(‖h.1 0 0‖+‖h.1 1 0‖);obtain⟨δ,ar,a1⟩:=hY 1 bZ
     have ag:0<‖B 1 0‖:=rD.mpr a0;let M0:O:=max 1 ((C+‖L 1 0‖+1)/‖B 1 0‖)
     let r:O:=min (δ/2) (1/(M0+1));have l:0<r:=sP (yT ar) (by positivity)
     have ai:r<δ:=zS (yL _ _) (fM ar);let t:Zˣ:=mk0 (r:Z) (xD.mpr (wS l))
     have ht:‖(t:Z)‖<δ:=(by simpa[t,abs_of_pos l]using ai);let D:qK:=(H t).1*X*(H t⁻¹).1-Y
     have hD:∀a c:Fin 2,‖D a c‖≤1:=fun a c=>le_of_lt (a1 t ht a c)
     have ad:(h⁻¹.1*D*h.1) 1 0=(((t:Z)⁻¹)^k)*B 1 0*(((t:Z)⁻¹)^k)-L 1 0:=by
      have hc:=tH (tH (af t) 1) 0
      simp only[D,Matrix.sub_apply,mul_apply,sum_univ_two,of_apply,
       cons_val_zero,cons_val_one,zero_mul,mul_zero,add_zero,zero_add,
       inv_pow]at hc ⊢
      exact hc
     have aH:‖(h⁻¹.1*D*h.1) 1 0‖≤C:=od h⁻¹.1 h.1 D hD
     have aJ:(r⁻¹)^(2*k)*‖B 1 0‖=‖(((t:Z)⁻¹)^k)*B 1 0*(((t:Z)⁻¹)^k)‖:=by
      simp only[norm_mul,norm_pow,norm_inv,t,val_mk0,norm_real,
       norm_of_nonneg (le_of_lt l),two_mul,pow_add];ring
     have bb:(r⁻¹)^(2*k)*‖B 1 0‖≤C+‖L 1 0‖:=by
      have h0:=yV (((t:Z)⁻¹)^k*B 1 0*((t:Z)⁻¹)^k-L 1 0) (L 1 0);rw[sub_add_cancel,←ad]at h0;linarith
     have aj:M0+1≤r⁻¹:=by
      have a2:r≤(M0+1)⁻¹:=by dsimp only[r];simp only[one_div];exact yM _ _
      calc
       M0+1=((M0+1)⁻¹)⁻¹:=(inv_inv _).symm
       _≤r⁻¹:=wO l a2
     have h1:1≤r⁻¹:=by linarith[yN 1 ((C+‖L 1 0‖+1)/‖B 1 0‖)]
     have bj:M0+1≤(r⁻¹)^(2*k):=yP aj (by
      calc
       r⁻¹=(r⁻¹)^1:=(pow_one _).symm
       _≤(r⁻¹)^(2*k):=pow_le_pow_right₀ h1 (by omega))
     have hM:C+‖L 1 0‖+1≤M0*‖B 1 0‖:=(div_le_iff₀ ag).mp (yO _ _);nlinarith
    have av:B 1 1= -B 0 0:=(by rw[aq,d]at ap;linear_combination ap);refine⟨B 0 0,B 0 1,aq.trans ?_⟩
    congr 2;ext i j;fin_cases i<;>fin_cases j<;>simp[aV,av]
  · rintro⟨x,y,rfl⟩
    refine⟨by
     rw[d];simp,h.1* !![x,0;0, -x]*h⁻¹.1,
     by rw[d];simp,fun ε a3=> ?_⟩
    let K:O:=(‖h.1 0 0‖+‖h.1 0 1‖+‖h.1 1 0‖+‖h.1 1 1‖)*
     (‖h⁻¹.1 0 0‖+‖h⁻¹.1 0 1‖+‖h⁻¹.1 1 0‖+‖h⁻¹.1 1 1‖)*‖y‖
    let δ:O:=min 1 (ε/(K+1));refine⟨δ,sP bZ (div_pos a3 (by positivity)),fun t ht a c=> ?_⟩
    have ak:(H t).1*(h.1* !![x,y;0, -x]*h⁻¹.1)*(H t⁻¹).1 - h.1* !![x,0;0, -x]*h⁻¹.1=
     ((t:Z)^(2*k)*y)•(h.1* !![0,1;0,0]*h⁻¹.1):=by
     rw[J t,J t⁻¹];simp only[val_inv_eq_inv_val,inv_inv]
     have aw: !![(t:Z)^k,0;0,((t:Z)⁻¹)^k]* !![x,y;0, -x]*
      !![((t:Z)⁻¹)^k,0;0,(t:Z)^k] - !![x,0;0, -x]=
      ((t:Z)^(2*k)*y)• !![(0:Z),1;0,0]:=by
      have hc:(t:Z)^k*((t:Z)⁻¹)^k=1:=by rw[←bT,mul_inv_cancel₀ t.ne_zero,one_pow]
      ext i j;fin_cases i<;>fin_cases j<;>simp[two_mul,pow_add]
      · linear_combination x*hc
      · ring
      · linear_combination -x*hc
     have o:h.1* !![(t:Z)^k,0;0,((t:Z)⁻¹)^k]*h⁻¹.1*(h.1* !![x,y;0, -x]*h⁻¹.1)*
      (h.1* !![((t:Z)⁻¹)^k,0;0,(t:Z)^k]*h⁻¹.1)=
      h.1*(!![(t:Z)^k,0;0,((t:Z)⁻¹)^k]* !![x,y;0, -x]* !![((t:Z)⁻¹)^k,0;0,(t:Z)^k])*h⁻¹.1:=by
      simp only[mul_assoc];simp only[←mul_assoc h⁻¹.1 h.1,Q,one_mul]
     rw[o,←Matrix.sub_mul,←Matrix.mul_sub,aw,Matrix.mul_smul,Matrix.smul_mul]
    rw[ak,Matrix.smul_apply,gD,sE,sE,sR]
    have ax:‖(h.1* !![(0:Z),1;0,0]*h⁻¹.1) a c‖≤(‖h.1 0 0‖+‖h.1 0 1‖+‖h.1 1 0‖+‖h.1 1 1‖)*
     (‖h⁻¹.1 0 0‖+‖h⁻¹.1 0 1‖+‖h⁻¹.1 1 0‖+‖h⁻¹.1 1 1‖):=by
     have hv:(h.1* !![(0:Z),1;0,0]*h⁻¹.1) a c=h.1 a 0*h⁻¹.1 1 c:=by simp[mul_apply,sum_univ_two]
     rw[hv,sE];refine sO ?_ ?_ (zO _) (by positivity)
     · fin_cases a<;>dsimp<;>linarith[zO (h.1 0 0),zO (h.1 0 1),zO (h.1 1 0),zO (h.1 1 1)]
     · fin_cases c<;>dsimp<;>linarith[zO (h⁻¹.1 0 0),zO (h⁻¹.1 0 1),zO (h⁻¹.1 1 0),zO (h⁻¹.1 1 1)]
    have a4:‖(t:Z)‖≤1:=le_of_lt (zR ht (yL _ _))
    have al:‖(t:Z)‖^(2*k)≤‖(t:Z)‖:=by
     calc
      ‖(t:Z)‖^(2*k)≤‖(t:Z)‖^1:=pow_le_pow_of_le_one (zO _) a4 (by omega)
      _=‖(t:Z)‖:=pow_one _
    have bl:‖(t:Z)‖*(K+1)<ε:=(wN (by positivity)).mp (zR ht (yM _ _))
    have an:‖(t:Z)‖^(2*k)*‖y‖*‖(h.1* !![(0:Z),1;0,0]*h⁻¹.1) a c‖≤‖(t:Z)‖*K:=by
     dsimp[K]
     calc
      ‖(t:Z)‖^(2*k)*‖y‖*‖(h.1* !![(0:Z),1;0,0]*h⁻¹.1) a c‖
       ≤‖(t:Z)‖*‖y‖*((‖h.1 0 0‖+‖h.1 0 1‖+‖h.1 1 0‖+‖h.1 1 1‖)*
        (‖h⁻¹.1 0 0‖+‖h⁻¹.1 0 1‖+‖h⁻¹.1 1 0‖+‖h⁻¹.1 1 1‖)):=by
        refine sO (zG al (zO _)) ax (zO _) (by positivity)
      _=_:=by ring
    linarith[zO (t:Z)]
 let φ:(Fin 2→Z)→ₗ[Z] W:=
  {toFun:=fun v=>⟨h.1* !![v 0,v 1;0, -v 0]*h⁻¹.1,(aa _).mpr ⟨v 0,v 1,rfl⟩⟩
   map_add':=fun v w=>tI (by
    change h.1*_*h⁻¹.1=h.1*_*h⁻¹.1+h.1*_*h⁻¹.1;rw[←add_mul,←mul_add];congr 2
    ext i j;fin_cases i<;>fin_cases j<;>simp[add_comm])
   map_smul':=fun c v=>tI (by
    change h.1*_*h⁻¹.1=c•(h.1*_*h⁻¹.1);rw[←Matrix.smul_mul,←Matrix.mul_smul];congr 2
    ext i j;fin_cases i<;>fin_cases j<;>simp[mul_neg])}
 have ab:Bijective φ:=by
  refine⟨fun v w a5=> ?_,fun⟨X,hX⟩=> ?_⟩
  · have hm:h.1* !![v 0,v 1;0, -v 0]*h⁻¹.1=h.1* !![w 0,w 1;0, -w 0]*h⁻¹.1:=tG val a5
    have ay: !![v 0,v 1;0, -v 0]= !![w 0,w 1;0, -w 0]:=by
     have:=tG (fun M=>h⁻¹.1*M*h.1) hm
     have hL:∀M:qK,h⁻¹.1*(h.1*M*h⁻¹.1)*h.1=M:=fun M=>by
      calc
       h⁻¹.1*(h.1*M*h⁻¹.1)*h.1
        =(h⁻¹.1*h.1)*M*(h⁻¹.1*h.1):=by simp only[mul_assoc]
       _=M:=by rw[Q,cA,cB]
     rwa[hL,hL]at this
    ext i;fin_cases i
    · exact tH (tH ay 0) 0
    · exact tH (tH ay 0) 1
  · rcases (aa X).mp hX with⟨x,y,rfl⟩
    exact⟨![x,y],tI (by simp[φ])⟩
 let e:(Fin 2→Z) ≃ₗ[Z] W:=LinearEquiv.ofBijective φ ab
 let S:(Fin 2→Z)→ₗ[Z] (Fin 2→Z):=e.symm.toLinearMap.comp (T.comp e.toLinearMap)
 have ac:LinearMap.det T=LinearMap.det S:=(LinearMap.det_conj T e.symm).symm;rw[ac]
 have hS:∀v:Fin 2→Z,S v= ![v 0,(u:Z)^2*v 1-2*(u:Z)*b*v 0]:=by
  intro v;apply e.injective;have a6:e (S v)=T (e v):=e.apply_symm_apply (T (e v));rw[a6];apply tI
  rw[hT (e v)]
  change(h.1* !![(u:Z),b;0,((u⁻¹:Zˣ):Z)]*h⁻¹.1)*(h.1* !![v 0,v 1;0, -v 0]*h⁻¹.1)*
   (h.1* !![((u⁻¹:Zˣ):Z), -b;0,(u:Z)]*h⁻¹.1)=
   h.1* !![v 0,(u:Z)^2*v 1-2*(u:Z)*b*v 0;0, -v 0]*h⁻¹.1
  have o:(h.1* !![(u:Z),b;0,((u⁻¹:Zˣ):Z)]*h⁻¹.1)*(h.1* !![v 0,v 1;0, -v 0]*h⁻¹.1)*
   (h.1* !![((u⁻¹:Zˣ):Z), -b;0,(u:Z)]*h⁻¹.1)=
   h.1*(!![(u:Z),b;0,((u⁻¹:Zˣ):Z)]* !![v 0,v 1;0, -v 0]* !![((u⁻¹:Zˣ):Z), -b;0,(u:Z)])*h⁻¹.1:=by
   simp only[mul_assoc];simp only[←mul_assoc h⁻¹.1 h.1,Q,one_mul]
  rw[o];congr 2;have a7:(u:Z)*(u:Z)⁻¹=1:=xH u.ne_zero;have az:(u:Z)⁻¹*(u:Z)=1:=xI u.ne_zero
  have a8:(!![(u:Z),b;0,((u⁻¹:Zˣ):Z)]* !![v 0,v 1;0, -v 0]* !![((u⁻¹:Zˣ):Z), -b;0,(u:Z)])=
   !![v 0,(u:Z)^2*v 1-2*(u:Z)*b*v 0;0, -v 0]:=by
   have a9: !![(u:Z),b;0,((u⁻¹:Zˣ):Z)]* !![v 0,v 1;0, -v 0]=
    !![(u:Z)*v 0,(u:Z)*v 1-b*v 0;0, -((u:Z)⁻¹*v 0)]:=by
    ext i j;fin_cases i<;>fin_cases j<;>
     (simp[val_inv_eq_inv_val,mul_apply,sum_univ_two];try linear_combination)
   rw[a9];ext i j;fin_cases i<;>fin_cases j<;>simp[val_inv_eq_inv_val,mul_apply,sum_univ_two]
   · linear_combination v 0*a7
   · ring
   · linear_combination v 0*az
  exact a8
 have am:S=toLin' !![(1:Z),0; -2*(u:Z)*b,(u:Z)^2]:=by
  ext j i;fin_cases j<;>fin_cases i<;>simp[hS,Matrix.toLin'_apply,mulVec,dotProduct,sum_univ_two]
 rw[am,LinearMap.det_toLin',wC];simp
private def ud:ℕ:=2500
private def qD:ℕ:=1+4*ud
private def qs:O:=(10:O)^(-12:ℤ)
private def uk:O:=(10:O)^(-6:ℤ)
private def u3:O:=1/16
private def jo:O:=1/4
private lemma qP:0<qs:=by unfold qs;positivity
private lemma u9:0<uk:=by unfold uk;positivity
private lemma oH:uk^2=qs:=by unfold uk qs;norm_num
private lemma pU:0<u3:=by unfold u3;norm_num
private lemma k5:jo^2=u3:=by unfold jo u3;norm_num
private def qt(k:Fin qD):O:= if k.1=0 then 0 else
  let n:=k.1-1;let m:=n/4;let r:=n % 4;let d:O:=1000*((m:O)+1)
  if r=0 then d
  else if r=1 then d+2
  else if r=2 then -d
  else -(d+2)
private def ub(m:Fin ud)(r:Fin 4):Fin qD:=
 ⟨1+(4*m.1+r.1),by have:=m.2;have:=r.2;unfold qD ud at*;omega⟩
private lemma uT(m:Fin ud)(r:Fin 4):(ub m r).1≠0:=by simp[ub]
private lemma ob(m:Fin ud)(r:Fin 4):qt (ub m r)=let d:O:=1000*((m.1:O)+1)
  if r.1=0 then d
  else if r.1=1 then d+2
  else if r.1=2 then -d
  else -(d+2):=by
 have e:(4*m.1+r.1)/4=m.1:=(by have:=r.2;omega);have h:(4*m.1+r.1) % 4=r.1:=by have:=r.2;omega
 simp[qt,ub,e,h]
private lemma pO{i j:Fin qD}(H:i≠j):2≤ |qt i-qt j| :=by
 have af:i.1≠j.1:=fun h=>H (tJ h)
 have d:∀k:Fin qD,k.1≠0→ let m:O:=(((k.1-1)/4:ℕ):O)
  let r:=(k.1-1) % 4
  (r=0∧qt k=1000*(m+1))∨
  (r=1∧qt k=1000*(m+1)+2)∨
  (r=2∧qt k= -(1000*(m+1)))∨
  (r=3∧qt k= -(1000*(m+1)+2)):=by
  intro k hk;have hr:(k.1-1) % 4<4:=Nat.mod_lt _ (by omega)
  rcases (show(k.1-1) % 4=0∨(k.1-1) % 4=1∨(k.1-1) % 4=2∨(k.1-1) % 4=3 by omega)with h | h | h | h<;>
   simp[qt,hk,h]
 by_cases l:i.1=0
 · have e:j.1≠0:=(by omega);have J:(0:O)≤(((j.1-1)/4:ℕ):O):=gJ _;have Q:qt i=0:=by simp[qt,l]
   rw[Q,zero_sub,fH];rcases d j e with⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩<;>rw[h]
   · rw[wL (by linarith)];linarith
   · rw[wL (by linarith)];linarith
   · rw[fH,wL (by linarith)];linarith
   · rw[fH,wL (by linarith)];linarith
 · by_cases e:j.1=0
   · have J:(0:O)≤(((i.1-1)/4:ℕ):O):=gJ _;have Y:qt j=0:=(by simp[qt,e]);rw[Y,gF]
     rcases d i l with⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩<;>rw[h]
     · rw[wL (by linarith)];linarith
     · rw[wL (by linarith)];linarith
     · rw[fH,wL (by linarith)];linarith
     · rw[fH,wL (by linarith)];linarith
   · set y:=(i.1-1)/4;set D:=(j.1-1)/4;have ag:(0:O)≤(y:O):=gJ _;have ah:(0:O)≤(D:O):=gJ _
     by_cases hm:y=D
     · have aa:(i.1-1) % 4≠(j.1-1) % 4:=by omega
       rcases d i l with⟨ri,hi⟩ | ⟨ri,hi⟩ | ⟨ri,hi⟩ | ⟨ri,hi⟩<;>
        rcases d j e with⟨rj,o⟩ | ⟨rj,o⟩ | ⟨rj,o⟩ | ⟨rj,o⟩<;>
        (first | omega | (rw[hi,o];change _≤ |_-_|;rw[show(((i.1-1)/4:ℕ):O)=
         (y:O)from rfl,show(((j.1-1)/4:ℕ):O)=(D:O)from rfl,hm]))<;>
       all_goals
        rw[le_abs]
        first | (left;linarith) | (right;linarith)
     · have w:(1:O)≤ |(y:O)-(D:O)| :=by
        rcases lt_or_gt_of_ne hm with ad | ae
        · have:(y:O)+1≤(D:O):=(by exact_mod_cast ad);rw[le_abs];right;linarith
        · have:(D:O)+1≤(y:O):=(by exact_mod_cast ae);rw[le_abs];left;linarith
       rcases d i l with⟨_,hi⟩ | ⟨_,hi⟩ | ⟨_,hi⟩ | ⟨_,hi⟩<;>
        rcases d j e with⟨_,o⟩ | ⟨_,o⟩ | ⟨_,o⟩ | ⟨_,o⟩<;>
        rw[hi,o]
       all_goals
        change 2≤ |_-_|
        rcases le_abs.mp w with h1 | h1<;>rw[le_abs]<;>(first | (left;linarith) | (right;linarith))
private def qJ(k:Fin qD):Fin qD:= if hk:k.1=0 then⟨0,by unfold qD;omega⟩
 else
  let n:=k.1-1
  ⟨1+(4*(n/4)+(n % 4+2) % 4),by have:=k.2;unfold qD at*;omega⟩
private lemma uL(k:Fin qD):qJ (qJ k)=k:=by
 by_cases h:k.1=0
 · apply tJ;simp[qJ,h]
 · apply tJ;set d:=qJ k with hk'_def
   have i:d.1=1+(4*((k.1-1)/4)+((k.1-1) % 4+2) % 4):=(by simp[hk'_def,qJ,h]);have e:d.1≠0:=by omega
   have j:(qJ d).1=1+(4*((d.1-1)/4)+((d.1-1) % 4+2) % 4):=(by simp[qJ,e]);rw[j,i];omega
private lemma kI(k:Fin qD):qt (qJ k)= -qt k:=by
 by_cases h:k.1=0
 · simp[qJ,qt,h]
 · have j:(qJ k).1=1+(4*((k.1-1)/4)+((k.1-1) % 4+2) % 4):=by simp[qJ,h]
   have i:(qJ k).1≠0:=(by omega);have d:((qJ k).1-1)/4=(k.1-1)/4:=by omega
   have e:((qJ k).1-1) % 4=((k.1-1) % 4+2) % 4:=by omega
   rcases (show(k.1-1) % 4=0∨(k.1-1) % 4=1∨
    (k.1-1) % 4=2∨(k.1-1) % 4=3 by omega)with hr | hr | hr | hr<;>
    simp[qt,h,i,d,e,hr]
private def qf(k:Fin qD):Z:= -1+I*(qt k:Z)
private def qc(k:Fin qD):Z:=1+I*(qt k:Z)
private def q3(k:Fin qD):O:= if k.1=0 then 2*qs else 1/8
private def qv(k:Fin qD):O:= if k.1=0 then uk else jo
private def pn(_:Fin qD):O:=1/2
private def uD(k:Fin qD):Z:= if k.1=0 then(qs:Z)else -(u3:Z)
private lemma ue(k:Fin qD):‖uD k‖=qv k^2:=by
 by_cases d:k.1=0
 · simp[uD,qv,d,oH,abs_of_pos qP]
 · simp only[uD,qv,d,↓reduceIte,norm_neg,k5,u3];norm_num
private lemma oR(k:Fin qD):q3 k*pn k=qv k^2:=by
 by_cases d:k.1=0
 · simp[q3,pn,qv,d,oH];ring
 · simp[q3,pn,qv,d,k5,u3];norm_num
private lemma qn(k:Fin qD):0<q3 k∧q3 k<qv k∧qv k<pn k:=by
 by_cases d:k.1=0
 · simp only[q3,qv,pn,d,↓reduceIte,qs,uk];norm_num
 · simp only[q3,qv,pn,d,↓reduceIte,jo];norm_num
private lemma k6{i j:Fin qD}(d:i≠j):2≤‖qf i-qf j‖:=by
 calc
  (2:O)≤ |qt i-qt j| :=pO d
  _= |(qf i-qf j).im| :=by simp[qf]
  _≤‖qf i-qf j‖:=gH _
private lemma k7{i j:Fin qD}(d:i≠j):2≤‖qc i-qc j‖:=by
 calc
  (2:O)≤ |qt i-qt j| :=pO d
  _= |(qc i-qc j).im| :=by simp[qc]
  _≤‖qc i-qc j‖:=gH _
private lemma kd(i j:Fin qD):2≤‖qf i-qc j‖:=by
 calc
  (2:O)= |(qf i-qc j).re| :=by simp[qf,qc];norm_num
  _≤‖qf i-qc j‖:=gI _
private lemma ui(x y:O):HasDerivAt (fun d:O=>(⟨d,y⟩:Z)) 1 x:=by
 have h:(fun d:O=>(⟨d,y⟩:Z))=fun d:O=>(d:Z)+I*(y:Z):=by funext d;apply xW<;>simp
 rw[h];simpa using aI.hasDerivAt.add_const (I*(y:Z))
private lemma uj(x y:O):HasDerivAt (fun d:O=>(⟨x,d⟩:Z)) I y:=by
 have h:(fun d:O=>(⟨x,d⟩:Z))=fun d:O=>(x:Z)+(d:Z)*I:=by funext d;apply xW<;>simp
 rw[h];simpa using(aI.hasDerivAt.mul_const I).const_add (x:Z)
private def um(u:Z→O)(z:Z):O:=deriv (fun x:O=>deriv (fun d:O=>u ⟨d,z.im⟩) x) z.re+
 deriv (fun y:O=>deriv (fun e:O=>u ⟨z.re,e⟩) y) z.im
private lemma uZ{d e:Z→O}{z:Z}(h:d=ᶠ[nhds z] e):um d z=um e z:=by
 obtain⟨o,r,i⟩:=sD.mp h
 have w:(fun x:O=>deriv (fun j:O=>d ⟨j,z.im⟩) x)=ᶠ[nhds z.re]
  (fun x:O=>deriv (fun j:O=>e ⟨j,z.im⟩) x):=by
  refine sD.mpr ⟨o/2,yT r,fun x w=> ?_⟩;apply EventuallyEq.deriv_eq
  refine sD.mpr ⟨o/2,yT r,fun j D=> i ?_⟩
  have H:‖(⟨j,z.im⟩:Z)-z‖= |j-z.re| :=by
   have:(⟨j,z.im⟩:Z)-z=((j-z.re:O):Z):=by apply xW<;>simp
   rw[this,wJ,cV]
  change dist (⟨j,z.im⟩:Z) z<o;rw[yK,H];have Y: |x-z.re| <o/2:=by simpa[dist_eq]using w
  have h2: |j-x| <o/2:=by simpa[dist_eq]using D
  linarith[abs_sub_le j x z.re]
 have J:(fun y:O=>deriv (fun l:O=>d ⟨z.re,l⟩) y)=ᶠ[nhds z.im]
  (fun y:O=>deriv (fun l:O=>e ⟨z.re,l⟩) y):=by
  refine sD.mpr ⟨o/2,yT r,fun y J=> ?_⟩;apply EventuallyEq.deriv_eq
  refine sD.mpr ⟨o/2,yT r,fun l Q=> i ?_⟩
  have H:‖(⟨z.re,l⟩:Z)-z‖= |l-z.im| :=by
   have:(⟨z.re,l⟩:Z)-z=I*((l-z.im:O):Z):=by apply xW<;>simp
   rw[this,sE,norm_I,cA,wJ,cV]
  change dist (⟨z.re,l⟩:Z) z<o;rw[yK,H];have Y: |y-z.im| <o/2:=by simpa[dist_eq]using J
  have h2: |l-y| <o/2:=by simpa[dist_eq]using Q
  linarith[abs_sub_le l y z.im]
 simp only[um,w.deriv_eq,J.deriv_eq]
private lemma oS{u:Z→O}{n:WithTop ℕ∞}{z:Z}(h:zE n u z):zE n (fun x:O=>u ⟨x,z.im⟩) z.re:=by
 have d:ContDiff O n (fun x:O=>(⟨x,z.im⟩:Z)):=by
  have e:(fun x:O=>(⟨x,z.im⟩:Z))=fun x:O=>(x:Z)+I*(z.im:Z):=by funext x;apply xW<;>simp
  rw[e];exact aI.contDiff.add contDiff_const
 exact h.comp z.re d.contDiffAt
private lemma oT{u:Z→O}{n:WithTop ℕ∞}{z:Z}(h:zE n u z):zE n (fun y:O=>u ⟨z.re,y⟩) z.im:=by
 have d:ContDiff O n (fun y:O=>(⟨z.re,y⟩:Z)):=by
  have e:(fun y:O=>(⟨z.re,y⟩:Z))=fun y:O=>(z.re:Z)+I*(y:Z):=by funext y;apply xW<;>simp
  rw[e];exact contDiff_const.add (contDiff_const.mul aI.contDiff)
 exact h.comp z.im d.contDiffAt
private lemma oU{d e:Z→O}{z:Z}(h1:zE 2 d z) (h2:zE 2 e z):um (fun w=>d w+e w) z=um d z+um e z:=by
 have l:zE 2 (fun x:O=>d ⟨x,z.im⟩) z.re:=oS h1;have o:zE 2 (fun x:O=>e ⟨x,z.im⟩) z.re:=oS h2
 have r:zE 2 (fun y:O=>d ⟨z.re,y⟩) z.im:=oT h1;have D:zE 2 (fun y:O=>e ⟨z.re,y⟩) z.im:=oT h2
 have aa:(fun x:O=>deriv (fun i:O=>d ⟨i,z.im⟩+e ⟨i,z.im⟩) x)=ᶠ[nhds z.re]
  fun x:O=>deriv (fun i:O=>d ⟨i,z.im⟩) x+deriv (fun i:O=>e ⟨i,z.im⟩) x:=by
  filter_upwards[l.eventually (by simp),o.eventually (by simp)]with x ab ac
  exact deriv_add (ab.differentiableAt (by norm_num)) (ac.differentiableAt (by norm_num))
 have ad:(fun y:O=>deriv (fun j:O=>d ⟨z.re,j⟩+e ⟨z.re,j⟩) y)=ᶠ[nhds z.im]
  fun y:O=>deriv (fun j:O=>d ⟨z.re,j⟩) y+deriv (fun j:O=>e ⟨z.re,j⟩) y:=by
  filter_upwards[r.eventually (by simp),D.eventually (by simp)]with y ae af
  exact deriv_add (ae.differentiableAt (by norm_num)) (af.differentiableAt (by norm_num))
 have h:∀g:O→O,∀t:O,zE 2 g t→tL (deriv g) t:=by
  intro g t hg;have ag:tL (sA O g) t:=(hg.fderiv_right (m:=1) (by norm_num)).differentiableAt bY
  have ah:deriv g=fun s=>sA O g s 1:=by funext s;simp only[fderiv_eq_smul_deriv,one_smul]
  rw[ah];exact((apply O O (1:O)).differentiableAt.comp t ag)
 have H:tL (deriv (fun i:O=>d ⟨i,z.im⟩)) z.re:=h _ _ l
 have J:tL (deriv (fun i:O=>e ⟨i,z.im⟩)) z.re:=h _ _ o
 have Q:tL (deriv (fun j:O=>d ⟨z.re,j⟩)) z.im:=h _ _ r
 have Y:tL (deriv (fun j:O=>e ⟨z.re,j⟩)) z.im:=h _ _ D;simp only[um,aa.deriv_eq,ad.deriv_eq]
 change deriv (deriv (fun i:O=>d ⟨i,z.im⟩)+deriv (fun i:O=>e ⟨i,z.im⟩)) z.re+
  deriv (deriv (fun j:O=>d ⟨z.re,j⟩)+deriv (fun j:O=>e ⟨z.re,j⟩)) z.im=_
 rw[deriv_add H J,deriv_add Q Y];ring
private lemma po(c:O)(u:Z→O)(z:Z):um (fun w=>c*u w) z=c*um u z:=by
 simp only[um,deriv_const_mul_field];ring
private def uW(v₀ v₁:Z→Z)(z:Z):O:=wF (v₀ z*deriv v₁ z-v₁ z*deriv v₀ z)/(wF (v₀ z)+wF (v₁ z))^2
private lemma q4{f:Z→Z}{z:Z}(i:zB f z):HasDerivAt (fun x:O=>f ⟨x,z.im⟩) (deriv f z) z.re:=by
 have j:HasDerivAt (fun x:O=>(x:Z)+I*(z.im:Z)) 1 z.re:=by
  simpa using aI.hasDerivAt.add_const (I*(z.im:Z))
 have o:(⟨z.re,z.im⟩:Z)=z:=eta z;have l:(z.re:Z)+I*(z.im:Z)=z:=by rw[cD,re_add_im]
 have e:HasDerivAt f (deriv f z) ((z.re:Z)+I*(z.im:Z)):=by rw[l];exact i.hasDerivAt
 have h:=e.scomp z.re j;rw[one_smul]at h
 have d:f ∘ (fun x:O=>(x:Z)+I*(z.im:Z))=fun x:O=>f ⟨x,z.im⟩:=by
  funext x;dsimp;congr 1;apply xW<;>simp
 rwa[d]at h
private lemma q5{f:Z→Z}{z:Z}(i:zB f z):HasDerivAt (fun y:O=>f ⟨z.re,y⟩) (I*deriv f z) z.im:=by
 have j:HasDerivAt (fun y:O=>(z.re:Z)+(y:Z)*I) I z.im:=by
  simpa using(aI.hasDerivAt.mul_const I).const_add (z.re:Z)
 have l:(z.re:Z)+(z.im:Z)*I=z:=re_add_im z
 have e:HasDerivAt f (deriv f z) ((z.re:Z)+(z.im:Z)*I):=by rw[l];exact i.hasDerivAt
 have h:=e.scomp z.im j;rw[gD]at h
 have d:f ∘ (fun y:O=>(z.re:Z)+(y:Z)*I)=fun y:O=>f ⟨z.re,y⟩:=by
  funext y;dsimp;congr 1;apply xW<;>simp
 rwa[d]at h
private lemma uA{v₀ v₁:Z→Z}{U:aB}{z:Z}(j:sB U) (l:z∈U)(d:zA v₀ U) (e:zA v₁ U)
 (ab:0<wF (v₀ z)+wF (v₁ z)):
 um (fun w=>log (wF (v₀ w)+wF (v₁ w))) z=4*uW v₀ v₁ z:=by
 let N:Z→O:=fun w=>wF (v₀ w)+wF (v₁ w)
 let A:Z→O:=fun w=>
  (v₀ w).re*(deriv v₀ w).re+(v₀ w).im*(deriv v₀ w).im+
  (v₁ w).re*(deriv v₁ w).re+(v₁ w).im*(deriv v₁ w).im
 let B:Z→O:=fun w=>
  -(v₀ w).re*(deriv v₀ w).im+(v₀ w).im*(deriv v₀ w).re -
  (v₁ w).re*(deriv v₁ w).im+(v₁ w).im*(deriv v₁ w).re
 have ak:zA (deriv v₀) U:=d.deriv j;have al:zA (deriv v₁) U:=e.deriv j
 have o:∀w∈U,HasDerivAt (fun x:O=>N ⟨x,w.im⟩) (2*A w) w.re:=by
  intro w hw;have f0:=q4 (d.differentiableAt (j.mem_nhds hw))
  have f1:=q4 (e.differentiableAt (j.mem_nhds hw));have r:=reCLM.hasFDerivAt.comp_hasDerivAt w.re f0
  have D:= imCLM.hasFDerivAt.comp_hasDerivAt w.re f0
  have H:=reCLM.hasFDerivAt.comp_hasDerivAt w.re f1
  have J:= imCLM.hasFDerivAt.comp_hasDerivAt w.re f1
  have ad:(fun x:O=>N ⟨x,w.im⟩)=fun x:O=>
   (v₀ ⟨x,w.im⟩).re*(v₀ ⟨x,w.im⟩).re+(v₀ ⟨x,w.im⟩).im*(v₀ ⟨x,w.im⟩).im+
   ((v₁ ⟨x,w.im⟩).re*(v₁ ⟨x,w.im⟩).re+(v₁ ⟨x,w.im⟩).im*(v₁ ⟨x,w.im⟩).im):=by
   funext x;simp[N,normSq_apply]
  rw[ad];have h:=((r.mul r).add (D.mul D)).add ((H.mul H).add (J.mul J))
  exact h.congr_deriv (by
   have h0:v₀ ⟨w.re,w.im⟩=v₀ w:=(by rw[eta]);have h1:v₁ ⟨w.re,w.im⟩=v₁ w:=by rw[eta]
   dsimp only[Complex.reCLM_apply,Complex.imCLM_apply,Function.comp_def,A]
   rw[h0,h1];ring)
 have Y:∀w∈U,HasDerivAt (fun y:O=>N ⟨w.re,y⟩) (2*B w) w.im:=by
  intro w hw;have f0:=q5 (d.differentiableAt (j.mem_nhds hw))
  have f1:=q5 (e.differentiableAt (j.mem_nhds hw));have r:=reCLM.hasFDerivAt.comp_hasDerivAt w.im f0
  have D:= imCLM.hasFDerivAt.comp_hasDerivAt w.im f0
  have H:=reCLM.hasFDerivAt.comp_hasDerivAt w.im f1
  have J:= imCLM.hasFDerivAt.comp_hasDerivAt w.im f1
  have ad:(fun y:O=>N ⟨w.re,y⟩)=fun y:O=>
   (v₀ ⟨w.re,y⟩).re*(v₀ ⟨w.re,y⟩).re+(v₀ ⟨w.re,y⟩).im*(v₀ ⟨w.re,y⟩).im+
   ((v₁ ⟨w.re,y⟩).re*(v₁ ⟨w.re,y⟩).re+(v₁ ⟨w.re,y⟩).im*(v₁ ⟨w.re,y⟩).im):=by
   funext y;simp[N,normSq_apply]
  rw[ad];have h:=((r.mul r).add (D.mul D)).add ((H.mul H).add (J.mul J))
  exact h.congr_deriv (by
   have h0:v₀ ⟨w.re,w.im⟩=v₀ w:=(by rw[eta]);have h1:v₁ ⟨w.re,w.im⟩=v₁ w:=by rw[eta]
   dsimp only[Complex.reCLM_apply,Complex.imCLM_apply,Function.comp_def,B];rw[h0,h1]
   simp only[mul_re,mul_im,I_re,I_im];ring)
 have aa:ContinuousAt N z:=by
  have c0:=(d.differentiableAt (j.mem_nhds l)).continuousAt
  have c1:=(e.differentiableAt (j.mem_nhds l)).continuousAt
  exact(xE.continuousAt.comp c0).add (xE.continuousAt.comp c1)
 have i:∀ᶠ w in nhds z,w∈U∧0<N w:= inter_mem (j.mem_nhds l) (aa.eventually (lt_mem_nhds ab))
 have aH:(fun x:O=>deriv (fun x':O=>log (N ⟨x',z.im⟩)) x)=ᶠ[nhds z.re]
  fun x:O=>(2*A ⟨x,z.im⟩)/N ⟨x,z.im⟩:=by
  obtain⟨δ,ag,hb⟩:=sD.mp i;refine sD.mpr ⟨δ,ag,fun x hx=> ?_⟩
  have hw:(⟨x,z.im⟩:Z)∈ball z δ:=by
   rw[rZ,yK];have:(⟨x,z.im⟩:Z)-z=((x-z.re:O):Z):=by apply xW<;>simp
   rw[this,wJ];simpa[dist_eq]using hx
  obtain⟨ah,ai⟩:=hb hw;exact((o ⟨x,z.im⟩ ah).log (wS ai)).deriv
 have aV:(fun y:O=>deriv (fun y':O=>log (N ⟨z.re,y'⟩)) y)=ᶠ[nhds z.im]
  fun y:O=>(2*B ⟨z.re,y⟩)/N ⟨z.re,y⟩:=by
  obtain⟨δ,ag,hb⟩:=sD.mp i;refine sD.mpr ⟨δ,ag,fun y hy=> ?_⟩
  have hw:(⟨z.re,y⟩:Z)∈ball z δ:=by
   rw[rZ,yK];have:(⟨z.re,y⟩:Z)-z=I*((y-z.im:O):Z):=by apply xW<;>simp
   rw[this,sE,norm_I,cA,wJ];simpa[dist_eq]using hy
  obtain⟨ah,ai⟩:=hb hw;exact((Y ⟨z.re,y⟩ ah).log (wS ai)).deriv
 have ap:=q4 (d.differentiableAt (j.mem_nhds l));have aq:=q4 (e.differentiableAt (j.mem_nhds l))
 have ar:=q4 (ak.differentiableAt (j.mem_nhds l));have au:=q4 (al.differentiableAt (j.mem_nhds l))
 have av:=q5 (d.differentiableAt (j.mem_nhds l));have aw:=q5 (e.differentiableAt (j.mem_nhds l))
 have ax:=q5 (ak.differentiableAt (j.mem_nhds l));have ay:=q5 (al.differentiableAt (j.mem_nhds l))
 let D2:O:=
  (v₀ z).re*(deriv (deriv v₀) z).re+(v₀ z).im*(deriv (deriv v₀) z).im+
  (v₁ z).re*(deriv (deriv v₁) z).re+(v₁ z).im*(deriv (deriv v₁) z).im
 let Q:O:=wF (deriv v₀ z)+wF (deriv v₁ z)
 have a1:HasDerivAt (fun x:O=>A ⟨x,z.im⟩) (Q+D2) z.re:=by
  have p1:=(reCLM.hasFDerivAt.comp_hasDerivAt z.re ap).mul
   (reCLM.hasFDerivAt.comp_hasDerivAt z.re ar)
  have p2:=(imCLM.hasFDerivAt.comp_hasDerivAt z.re ap).mul
   (imCLM.hasFDerivAt.comp_hasDerivAt z.re ar)
  have p3:=(reCLM.hasFDerivAt.comp_hasDerivAt z.re aq).mul
   (reCLM.hasFDerivAt.comp_hasDerivAt z.re au)
  have p4:=(imCLM.hasFDerivAt.comp_hasDerivAt z.re aq).mul
   (imCLM.hasFDerivAt.comp_hasDerivAt z.re au)
  have h:=((p1.add p2).add p3).add p4
  exact h.congr_deriv (by
   have h0:v₀ ⟨z.re,z.im⟩=v₀ z:=(by rw[eta]);have h1:v₁ ⟨z.re,z.im⟩=v₁ z:=by rw[eta]
   have k0:deriv v₀ ⟨z.re,z.im⟩=deriv v₀ z:=by rw[eta]
   have k1:deriv v₁ ⟨z.re,z.im⟩=deriv v₁ z:=by rw[eta]
   dsimp only[Complex.reCLM_apply,Complex.imCLM_apply,Function.comp_def,Q,D2]
   rw[h0,h1,k0,k1];simp only[normSq_apply];ring)
 have a8:HasDerivAt (fun y:O=>B ⟨z.re,y⟩) (Q-D2) z.im:=by
  have p1:=(reCLM.hasFDerivAt.comp_hasDerivAt z.im av).neg.mul
   (imCLM.hasFDerivAt.comp_hasDerivAt z.im ax)
  have p2:=(imCLM.hasFDerivAt.comp_hasDerivAt z.im av).mul
   (reCLM.hasFDerivAt.comp_hasDerivAt z.im ax)
  have p3:=(reCLM.hasFDerivAt.comp_hasDerivAt z.im aw).neg.mul
   (imCLM.hasFDerivAt.comp_hasDerivAt z.im ay)
  have p4:=(imCLM.hasFDerivAt.comp_hasDerivAt z.im aw).mul
   (reCLM.hasFDerivAt.comp_hasDerivAt z.im ay)
  have h:=((p1.add p2).add p3).add p4
  exact(h.congr_deriv (by
   have h0:v₀ ⟨z.re,z.im⟩=v₀ z:=(by rw[eta]);have h1:v₁ ⟨z.re,z.im⟩=v₁ z:=by rw[eta]
   have k0:deriv v₀ ⟨z.re,z.im⟩=deriv v₀ z:=by rw[eta]
   have k1:deriv v₁ ⟨z.re,z.im⟩=deriv v₁ z:=by rw[eta]
   dsimp only[Pi.neg_apply,Complex.reCLM_apply,Complex.imCLM_apply,Function.comp_def,Q,D2]
   rw[h0,h1,k0,k1]
   simp only[normSq_apply,mul_re,mul_im,I_re,I_im];ring)).congr_of_eventuallyEq
   (tK fun y=>by dsimp[B];ring)
 have a9:HasDerivAt (fun x:O=>(2*A ⟨x,z.im⟩)/N ⟨x,z.im⟩)
  ((2*(Q+D2)*N z-2*A z*(2*A z))/N z^2) z.re:=by
  have hq:=(a1.const_mul 2).div (o z l) (wS (by rw[eta];exact ab));rw[eta]at hq;exact hq
 have ba:HasDerivAt (fun y:O=>(2*B ⟨z.re,y⟩)/N ⟨z.re,y⟩)
  ((2*(Q-D2)*N z-2*B z*(2*B z))/N z^2) z.im:=by
  have hq:=(a8.const_mul 2).div (Y z l) (wS (by rw[eta];exact ab));rw[eta]at hq;exact hq
 change deriv (fun x:O=>deriv (fun x':O=>log (N ⟨x',z.im⟩)) x) z.re+
  deriv (fun y:O=>deriv (fun y':O=>log (N ⟨z.re,y'⟩)) y) z.im=_
 rw[aH.deriv_eq,aV.deriv_eq,a9.deriv,ba.deriv];have aA:N z^2≠0:=pow_ne_zero 2 (wS ab);unfold uW
 change _=4*(wF (v₀ z*deriv v₁ z-v₁ z*deriv v₀ z)/N z^2)
 rw[←add_div,mul_div_assoc',div_left_inj' aA]
 simp only[N,Q,A,B,normSq_apply,sub_re,sub_im,mul_re,mul_im];ring
private lemma p6{g:Z→Z}{U:aB}{z:Z}(h:sB U) (i:z∈U) (j:zA g U) (d:g z≠0):
 um (fun w=>log (‖g w‖^2)) z=0:=by
 have e:(fun w:Z=>log (‖g w‖^2))=fun w:Z=>log (wF (g w)+wF ((0:Z→Z) w)):=by
  funext w;simp[normSq_eq_norm_sq]
 have l:=uA (v₀:=g) (v₁:=fun _=>0) h i j (zY 0) (by simp[normSq_pos.mpr d])
 change um (fun w:Z=>log (‖g w‖^2)) z=0;rw[e];exact l.trans (by simp[uW])
private lemma pV{u:Z→O}{g:Z→Z}{U:aB}{z:Z}(hU:sB U) (hz:z∈U) (hg:zA g U)(hu:zE 2 u (g z)):
 um (fun w=>u (g w)) z=‖deriv g z‖^2*um u (g z):=by
 let D:Z→(Z→L[O] O):=sA O u;let H:Z→L[O] (Z→L[O] O):=sA O D (g z)
 have e:tL D (g z):=(hu.fderiv_right (m:=1) (by norm_num)).differentiableAt bY
 have j:∀ᶠ w in nhds (g z),tL u w:=
  (hu.eventually (by simp)).mono fun w hw=>hw.differentiableAt (by norm_num)
 have r:ContinuousAt g z:=(hg.differentiableAt (hU.mem_nhds hz)).continuousAt
 have J:∀ᶠ w in nhds z,w∈U∧tL u (g w):= inter_mem (hU.mem_nhds hz) (r.eventually j)
 have Q:H I 1=H 1 I:=(ContDiffAt.isSymmSndFDerivAt (n:=2) hu (by simp)).eq I 1
 have i:um u (g z)=H 1 1+H I I:=by
  have ay:(fun x:O=>deriv (fun x':O=>u ⟨x',(g z).im⟩) x)=ᶠ[nhds (g z).re]
   fun x:O=>D ⟨x,(g z).im⟩ 1:=by
   obtain⟨δ,l,hb⟩:=sD.mp j;refine sD.mpr ⟨δ,l,fun x hx=> ?_⟩
   have hw:tL u ⟨x,(g z).im⟩:=hb (by
    rw[yK];have:(⟨x,(g z).im⟩:Z)-g z=((x-(g z).re:O):Z):=by apply xW<;>simp
    rw[this,wJ];simpa[dist_eq]using hx)
   exact(hw.hasFDerivAt.comp_hasDerivAt x (ui x (g z).im)).deriv
  have aH:(fun y:O=>deriv (fun y':O=>u ⟨(g z).re,y'⟩) y)=ᶠ[nhds (g z).im]
   fun y:O=>D ⟨(g z).re,y⟩ I:=by
   obtain⟨δ,l,hb⟩:=sD.mp j;refine sD.mpr ⟨δ,l,fun y hy=> ?_⟩
   have hw:tL u ⟨(g z).re,y⟩:=hb (by
    rw[yK];have:(⟨(g z).re,y⟩:Z)-g z=I*((y-(g z).im:O):Z):=by apply xW<;>simp
    rw[this,sE,norm_I,cA,wJ]
    simpa[dist_eq]using hy)
   exact(hw.hasFDerivAt.comp_hasDerivAt y (uj (g z).re y)).deriv
  have aV:HasDerivAt (fun x:O=>D ⟨x,(g z).im⟩ 1) (H 1 1) (g z).re:=by
   have hc:=(by
    rw[eta];exact e.hasFDerivAt:
    HasFDerivAt D H ⟨(g z).re,(g z).im⟩).comp_hasDerivAt (g z).re (ui (g z).re (g z).im)
   exact((apply O O (1:Z)).hasFDerivAt.comp_hasDerivAt _ hc)
  have a1:HasDerivAt (fun y:O=>D ⟨(g z).re,y⟩ I) (H I I) (g z).im:=by
   have hc:=(by
    rw[eta];exact e.hasFDerivAt:
    HasFDerivAt D H ⟨(g z).re,(g z).im⟩).comp_hasDerivAt (g z).im (uj (g z).re (g z).im)
   exact((apply O O I).hasFDerivAt.comp_hasDerivAt _ hc)
  simp only[um,ay.deriv_eq,aH.deriv_eq,aV.deriv,a1.deriv]
 have a2:zA (deriv g) U:=hg.deriv hU
 have a3:(fun x:O=>deriv (fun x':O=>u (g ⟨x',z.im⟩)) x)=ᶠ[nhds z.re]
  fun x:O=>D (g ⟨x,z.im⟩) (deriv g ⟨x,z.im⟩):=by
  obtain⟨δ,l,hb⟩:=sD.mp J;refine sD.mpr ⟨δ,l,fun x hx=> ?_⟩
  have ac:dist (⟨x,z.im⟩:Z) z<δ:=by
   rw[yK];have:(⟨x,z.im⟩:Z)-z=((x-z.re:O):Z):=by apply xW<;>simp
   rw[this,wJ];simpa[dist_eq]using hx
  obtain⟨al,am⟩:=hb ac;have a4:=q4 (hg.differentiableAt (hU.mem_nhds al))
  exact(am.hasFDerivAt.comp_hasDerivAt x a4).deriv
 have a5:(fun y:O=>deriv (fun y':O=>u (g ⟨z.re,y'⟩)) y)=ᶠ[nhds z.im]
  fun y:O=>D (g ⟨z.re,y⟩) (I*deriv g ⟨z.re,y⟩):=by
  obtain⟨δ,l,hb⟩:=sD.mp J;refine sD.mpr ⟨δ,l,fun y hy=> ?_⟩
  have ad:dist (⟨z.re,y⟩:Z) z<δ:=by
   rw[yK];have:(⟨z.re,y⟩:Z)-z=I*((y-z.im:O):Z):=by apply xW<;>simp
   rw[this,sE,norm_I,cA,wJ];simpa[dist_eq]using hy
  obtain⟨al,am⟩:=hb ad;have a6:=q5 (hg.differentiableAt (hU.mem_nhds al))
  exact(am.hasFDerivAt.comp_hasDerivAt y a6).deriv
 have af:∀(K:O→Z→L[O] O) (V:O→Z) {d:O} {K':Z→L[O] O} {V':Z},HasDerivAt K K' d→HasDerivAt V V' d→
  HasDerivAt (fun t=>K t (V t)) (K' (V d)+K d V') d:=by
  intro K V d K' V' hK hV
  have h1:=(isBoundedBilinearMap_apply.hasFDerivAt (K d,V d)).comp_hasDerivAt d (hK.prodMk hV)
  exact h1.congr_deriv (add_comm _ _)
 have ar:=hg.differentiableAt (hU.mem_nhds hz);have ag:=a2.differentiableAt (hU.mem_nhds hz)
 have au:HasDerivAt (fun x:O=>g ⟨x,z.im⟩) (deriv g z) z.re:=q4 ar
 have av:HasDerivAt (fun y:O=>g ⟨z.re,y⟩) (I*deriv g z) z.im:=q5 ar
 have h:HasFDerivAt D H (g ⟨z.re,z.im⟩):=by rw[show(⟨z.re,z.im⟩:Z)=z from eta z];exact e.hasFDerivAt
 have a9:=af (fun x=>D (g ⟨x,z.im⟩)) (fun x=>deriv g ⟨x,z.im⟩) (h.comp_hasDerivAt z.re au) (q4 ag)
 have ba:=af (fun y=>D (g ⟨z.re,y⟩)) (fun y=>I*deriv g ⟨z.re,y⟩)
  (h.comp_hasDerivAt z.im av) ((q5 ag).const_mul I)
 have o:(⟨z.re,z.im⟩:Z)=z:=eta z;have ah:=a9.deriv;rw[o]at ah;have ai:=ba.deriv;rw[o]at ai
 simp only[um,a3.deriv_eq,a5.deriv_eq,ah,ai]
 have Y:D (g z) (deriv (deriv g) z)+D (g z) (I*(I*deriv (deriv g) z))=0:=by
  rw[←cC,I_mul_I,neg_one_mul,map_neg,add_neg_cancel]
 set w:Z:=deriv g z;have ae:w=w.re•(1:Z)+w.im•I:=by apply xW<;>simp[real_smul]
 have aa:I*w=(-w.im)•(1:Z)+w.re•I:=by apply xW<;>simp[real_smul]
 have an:H w w+H (I*w) (I*w)=(w.re^2+w.im^2)*(H 1 1+H I I):=by
  have be:H w w=w.re^2*H 1 1+2*w.re*w.im*H 1 I+w.im^2*H I I:=by
   conv_lhs=>rw[ae]
   simp only[map_add,map_smul,add_apply,smul_apply,smul_eq_mul,Q];ring
  have bf:H (I*w) (I*w)=w.im^2*H 1 1 - 2*w.re*w.im*H 1 I+w.re^2*H I I:=by
   conv_lhs=>rw[aa]
   simp only[map_add,map_smul,add_apply,smul_apply,smul_eq_mul,Q];ring
  linarith
 have ao:‖w‖^2=w.re^2+w.im^2:=(by rw[←xC,gE];ring);unfold um at i;rw[i,ao];linarith[Y,an]
private abbrev pg:=Fin 2→Z
private def qS(u:pg):O:=wF (u 0)+wF (u 1)
private def uH(u:pg):O:=sqrt (qS u)
private lemma k8(u:pg):0≤qS u:=add_nonneg (xA _) (xA _)
private lemma pP{u:pg}(d:u≠0):0<qS u:=by
 by_contra h;have e:wF (u 0)+wF (u 1)≤0:=le_of_not_gt h
 have j:wF (u 0)=0:=le_antisymm (by linarith[xA (u 1)]) (xA _)
 have l:wF (u 1)=0:=le_antisymm (by linarith[xA (u 0)]) (xA _)
 exact d (by
  ext i;fin_cases i<;>
  simpa using normSq_eq_zero.mp (by assumption))
private lemma oV{u:pg}(d:u≠0):0<uH u:=sqrt_pos.mpr (pP d)
private lemma jg(u:pg):uH u^2=qS u:=sq_sqrt (k8 u)
private def uo(u v:pg):O:=‖u 0*v 1-u 1*v 0‖/(uH u*uH v)
private lemma jp(u:pg):uo u u=0:=by simp[uo,mul_comm]
private lemma pp(u v:pg):uo u v=uo v u:=by
 unfold uo
 rw[show v 0*u 1-v 1*u 0= -(u 0*v 1-u 1*v 0)by
  ring,norm_neg,
  cD (uH v)]
private lemma k9(c:Z)(u:pg):uH (c•u)=‖c‖*uH u:=by
 unfold uH qS;simp only[Pi.smul_apply,smul_eq_mul,map_mul,←mul_add]
 rw[Real.sqrt_mul (normSq_nonneg c),xC,eM (norm_nonneg c)]
private lemma uE{c:Z}(d:c≠0)(u v:pg):uo (c•u) v=uo u v:=by
 unfold uo;rw[k9];simp only[Pi.smul_apply,smul_eq_mul]
 rw[show c*u 0*v 1-c*u 1*v 0=c*(u 0*v 1-u 1*v 0)by
  ring,
  sE,cC,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr d)]
private lemma uM(u:pg){c:Z}(d:c≠0)(v:pg):uo u (c•v)=uo u v:=by rw[pp,uE d,pp]
private def jh(g:qK):Prop:=g.det=1∧g.conjTranspose*g=1
private lemma uJ{g:qK}(r:jh g)(u:pg):qS (g.mulVec u)=qS u:=by
 have e:=tH (tH r.2 0) 0;have d:=tH (tH r.2 0) 1;have h:=tH (tH r.2 1) 1
 simp[mul_apply,sum_univ_two]at e d h;have i:=tG Complex.re e;have j:=tG Complex.re h
 have l:=tG Complex.re d;have o:=tG Complex.im d;simp at i j l o
 simp only[qS,mulVec,dotProduct,sum_univ_two,normSq_apply,add_re,add_im,mul_re,mul_im]
 linear_combination ((u 0).re^2+(u 0).im^2)*i+((u 1).re^2+(u 1).im^2)*j+
  2*((u 0).re*(u 1).re+(u 0).im*(u 1).im)*l+
  2*((u 0).im*(u 1).re-(u 0).re*(u 1).im)*o
private lemma kq{g:qK}(e:jh g)(u v:pg):uo (g.mulVec u) (g.mulVec v)=uo u v:=by
 unfold uo uH;rw[uJ e u,uJ e v];have h:g 0 0*g 1 1-g 0 1*g 1 0=1:=by simpa[det_fin_two]using e.1
 have d:g.mulVec u 0*g.mulVec v 1-g.mulVec u 1*g.mulVec v 0=u 0*v 1-u 1*v 0:=by
  simp only[mulVec,dotProduct,sum_univ_two];linear_combination (u 0*v 1-u 1*v 0)*h
 rw[d]
private lemma oy{u v w:pg}(hu:u≠0)(hv:v≠0)(hw:w≠0):uo u w≤uo u v+uo v w:=by
 have h:0<uH v:=oV hv;let c:Z:=((uH v)⁻¹:O);have Q:c≠0:=xD.mpr (inv_ne_zero (wS h));let d:pg:=c•v
 have l:qS d=1:=by
  have:uH d=1:=by rw[k9,wJ,cU (gL.mpr (le_of_lt h)),inv_mul_cancel₀ (ne_of_gt h)]
  rw[←jg,this,one_pow]
 let g:qK:= !![star (d 0),star (d 1); -d 1,d 0]
 have o:star (d 0)*d 0+star (d 1)*d 1=1:=by
  change(starRingEnd Z) (d 0)*d 0+(starRingEnd Z) (d 1)*d 1=1
  rw[cD _ (d 0),cD _ (d 1),Complex.mul_conj,Complex.mul_conj,←ofReal_add];change((qS d:O):Z)=1
  rw[l,ofReal_one]
 have e:(starRingEnd Z) (d 0)*d 0+(starRingEnd Z) (d 1)*d 1=1:=o
 have r:jh g:=by
  refine⟨?_,?_⟩
  · simp[g,det_fin_two];linear_combination e
  · ext i j;fin_cases i<;>fin_cases j<;>simp[g,mul_apply,sum_univ_two]
    · linear_combination e
    · ring
    · ring
    · linear_combination e
 have y:g.mulVec d= ![1,0]:=by
  ext i;fin_cases i<;>simp[g,mulVec,dotProduct,sum_univ_two]
  · exact o
  · ring
 rw[←uM u Q v,←uE Q v w,←kq r u w,←kq r u d,←kq r d w,y];set p:=g.mulVec u;set q:=g.mulVec w
 have Y:0<uH p:=by unfold uH;rw[uJ r];exact oV hu
 have hq:0<uH q:=by unfold uH;rw[uJ r];exact oV hw
 have D:‖p 0‖≤uH p:=by
  rw[←eM (norm_nonneg (p 0))];exact sqrt_le_sqrt (by unfold qS;rw[←xC];linarith[xA (p 1)])
 have H:‖q 0‖≤uH q:=by
  rw[←eM (norm_nonneg (q 0))];exact sqrt_le_sqrt (by unfold qS;rw[←xC];linarith[xA (q 1)])
 have J:uH ![1,0]=1:=by simp[uH,qS]
 simp only[uo,J,mul_one,one_mul,cons_val_zero,cons_val_one,
  mul_zero,zero_mul,sub_zero,zero_sub,norm_neg]
 rw[div_add_div _ _ (ne_of_gt Y) (ne_of_gt hq),div_le_div_iff_of_pos_right (mul_pos Y hq)]
 calc
  ‖p 0*q 1-p 1*q 0‖
   ≤‖p 0*q 1‖+‖p 1*q 0‖:=norm_sub_le _ _
  _=‖p 0‖*‖q 1‖+‖p 1‖*‖q 0‖:=by rw[sE,sE]
  _≤uH p*‖q 1‖+‖p 1‖*uH q:=gM (zG D (zO _)) (zT H (zO _))
  _=‖p 1‖*uH q+uH p*‖q 1‖:=add_comm _ _
private def u1:qK:= !![0, -1;1,0]
private def uB:qK:= !![I,0;0, -I]
private lemma kX:jh u1:=by
 refine⟨by simp[u1,det_fin_two],?_⟩
 ext i j;fin_cases i<;>fin_cases j<;>simp[u1,mul_apply,sum_univ_two]
private lemma oI:jh uB:=by
 refine⟨by simp[uB,det_fin_two],?_⟩
 ext i j;fin_cases i<;>fin_cases j<;>simp[uB,mul_apply,sum_univ_two]
private lemma oz{u v:pg}(r:u≠0)(w:v≠0):1≤uo u ((-u1).mulVec u)+uo v ((-uB).mulVec v)+2*uo u v:=by
 have d:(-u1).mulVec u=(-1:Z)•u1.mulVec u:=by rw[Matrix.neg_mulVec,neg_one_smul]
 have e:(-uB).mulVec v=(-1:Z)•uB.mulVec v:=by rw[Matrix.neg_mulVec,neg_one_smul]
 have j:(-1:Z)≠0:=neg_ne_zero.mpr bY;rw[d,e,uM u j (u1.mulVec u),uM v j (uB.mulVec v)]
 have H:u1.mulVec u≠0:=fun h=>by
  have:=uJ kX u;rw[h]at this;simp[qS]at this;exact wS (pP r) this.symm
 have l:uB.mulVec u≠0:=fun h=>by
  have:=uJ oI u;rw[h]at this;simp[qS]at this;exact wS (pP r) this.symm
 have y:uB.mulVec v≠0:=fun h=>by
  have:=uJ oI v;rw[h]at this;simp[qS]at this;exact wS (pP w) this.symm
 have D:uo u (uB.mulVec u)≤uo v (uB.mulVec v)+2*uo u v:=by
  have t1:=oy r w l;have J:=oy w y l;have hi:uo (uB.mulVec v) (uB.mulVec u)=uo v u:=kq oI v u
  rw[hi,pp v u]at J;linarith
 suffices h1:1≤uo u (u1.mulVec u)+uo u (uB.mulVec u)by linarith
 have i:0<qS u:=pP r
 have Q:uo u (u1.mulVec u)=‖u 0^2+u 1^2‖/qS u:=by
  unfold uo uH;rw[uJ kX,←sq,sq_sqrt (le_of_lt i)];congr 1
  simp[u1,mulVec,dotProduct,sum_univ_two];ring
 have Y:uo u (uB.mulVec u)=(2*‖u 0‖*‖u 1‖)/qS u:=by
  unfold uo uH;rw[uJ oI,←sq,sq_sqrt (le_of_lt i)];congr 1
  have:u 0*(uB.mulVec u 1)-u 1*(uB.mulVec u 0)=(-2*I)*u 0*u 1:=by
   simp[uB,mulVec,dotProduct,sum_univ_two];ring
  rw[this,sE,sE,sE,norm_neg,Complex.norm_ofNat,norm_I,cB]
 rw[Q,Y,←add_div,one_le_div i]
 have aa:qS u^2≤‖u 0^2+u 1^2‖^2+(2*‖u 0‖*‖u 1‖)^2:=by
  rw[←xC,bT,bT,←xC,←xC];simp only[qS,normSq_apply,add_re,add_im,sq,mul_re,mul_im]
  nlinarith[yU ((u 0).re*(u 1).re+(u 0).im*(u 1).im)]
 have o:qS u^2≤(‖u 0^2+u 1^2‖+2*‖u 0‖*‖u 1‖)^2:=by
  nlinarith[zO (u 0^2+u 1^2),sF (zO (u 0)) (zO (u 1))]
 nlinarith[zO (u 0^2+u 1^2),sF (zO (u 0)) (zO (u 1))]
private structure ut (U:aB)where
 li:Z→pg
 ey:Z→O
 ln:∀z∈U,li z≠0
 en:∀z∈U,0≤ey z
 ec:tA ey U
 lf:∀z∈U,∃(δ:O) (v₀ v₁:Z→Z),0<δ∧zA v₀ (ball z δ)∧zA v₁ (ball z δ)∧(∀w∈ball z δ,(![v₀ w,v₁ w]:pg)≠0)∧
  (∀w∈ball z δ∩U,∃c:Z,c≠0∧li w=c•(![v₀ w,v₁ w]:pg))∧
  (∀w∈ball z δ∩U,ey w=‖v₀ w*deriv v₁ w-v₁ w*deriv v₀ w‖^2/(wF (v₀ w)+wF (v₁ w))^2)
private lemma uU{U:aB}(F:ut U){a b:O} (ap:a≤b) (d:O→Z) (ab:Z)(aq:∀t:O,HasDerivAt d ab t)
 (j:∀t∈Icc a b,d t∈U):
 uo (F.li (d a)) (F.li (d b))≤∫ t in a..b,sqrt (F.ey (d t))*‖ab‖:=by
 have ac:Continuous d:=continuous_iff_continuousAt.mpr fun t=>(aq t).continuousAt
 let φ:O→O:=(fun t=>uo (F.li (d a)) (F.li (d t)));let g:O→O:=fun t=>sqrt (F.ey (d t))*‖ab‖
 have l:tA g (Icc a b):=((F.ec.comp ac.continuousOn j).sqrt).mul yA
 have al:tA φ (Icc a b):=by
  intro t y;obtain⟨δ,v₀,v₁,J,ag,ah,be,ar,_⟩:=F.lf (d t) (j t y)
  have cm:∀ᶠ s in nhdsWithin t (Icc a b),φ s=uo (F.li (d a)) ![v₀ (d s),v₁ (d s)]:=by
   filter_upwards[self_mem_nhdsWithin,
    (ac.continuousAt.eventually (yF (d t) J)).filter_mono nhdsWithin_le_nhds]
    with s hs bf
   obtain⟨c,hc,bg⟩:=ar (d s) ⟨bf,j s hs⟩;simp only[φ,bg,uM _ hc]
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (cm.mono fun _ h=>h) (by
   obtain⟨c,hc,bg⟩:=ar (d t) ⟨yG J,j t y⟩
   simp only[φ,bg,uM _ hc])
  have bt:ContinuousAt (fun s=>v₀ (d s)) t:=
   (ag.differentiableAt (yF _ J)).continuousAt.comp ac.continuousAt
  have bu:ContinuousAt (fun s=>v₁ (d s)) t:=
   (ah.differentiableAt (yF _ J)).continuousAt.comp ac.continuousAt
  have bv:ContinuousAt (fun s=>‖F.li (d a) 0*v₁ (d s)-F.li (d a) 1*v₀ (d s)‖) t:=
   ((dY.mul bu).sub (dY.mul bt)).norm
  have bw:ContinuousAt (fun s=>uH (F.li (d a))*sqrt (wF (v₀ (d s))+wF (v₁ (d s)))) t:=
   dY.mul (((xE.continuousAt.comp bt).add (xE.continuousAt.comp bu)).sqrt)
  have au:uH (F.li (d a))*uH ![v₀ (d t),v₁ (d t)]≠0:=wS (mul_pos (oV (F.ln _ (j a ⟨gX a,ap⟩)))
    (oV (be _ (yG J))))
  exact(bv.div bw au).continuousWithinAt
 suffices bx:∀Q:O,0<Q→φ b≤(∫ t in a..b,g t)+Q*(b-a)by
  by_contra cn;have hd:0<φ b - ∫ t in a..b,g t:=sub_pos.mpr (not_le.mp cn)
  let Q:O:=(φ b - ∫ t in a..b,g t)/(2*(b-a+1));have bz:0<Q:=div_pos hd (by linarith)
  have h1:=bx Q bz
  have h2:Q*(b-a)<φ b - ∫ t in a..b,g t:=by
   dsimp[Q];rw[div_mul_eq_mul_div,div_lt_iff₀ (by linarith)];nlinarith
  linarith
 intro Q bx;let H:O→O:=fun t=>(∫ s in a..t,g s)+Q*(t-a)
 have hΦ_cont:tA H (Icc a b):=by
  have bA:tA (fun t=>∫ s in a..t,g s) (Icc a b):=by
   have h0:= intervalIntegral.continuousOn_primitive_interval' (μ:=wI)
    (l.intervalIntegrable_of_Icc ap) (Set.left_mem_uIcc (a:=a) (b:=b))
   rwa[eY ap]at h0
  exact bA.add (yA.mul (aW.sub yA))
 have hΦ_deriv:∀t∈Ico a b,HasDerivWithinAt H (g t+Q) (Ici t) t:=by
  intro t y
  have h1:HasDerivWithinAt (fun u=>∫ s in a..u,g s) (g t) (Ici t) t:=by
   rw[hasDerivWithinAt_iff_tendsto_slope];refine Metric.tendsto_nhdsWithin_nhds.mpr fun η bN=> ?_
   rcases continuousWithinAt_iff.mp (l t ⟨y.1,y.2.le⟩) (η/2) (yT bN)with⟨δ,J,hb⟩
   refine⟨min δ (b-t),sP J (sub_pos.mpr y.2),fun u hu b0=> ?_⟩
   have Y:t<u:=lt_of_le_of_ne hu.1 (Ne.symm hu.2)
   have b1:u≤b:=by
    have:u-t<b-t:=(by simpa[dist_eq,abs_of_pos (sub_pos.mpr Y)]using zR b0 (yM _ _));linarith
   have c1:u-t<δ:=by simpa[dist_eq,abs_of_pos (sub_pos.mpr Y)]using zR b0 (yL _ _)
   have bh:wV g wI a t:=(l.mono (Set.Icc_subset_Icc_right y.2.le)).intervalIntegrable_of_Icc y.1
   have av:wV g wI t u:=(l.mono (Set.Icc_subset_Icc y.1 b1)).intervalIntegrable_of_Icc Y.le
   have aJ:(∫ s in a..u,g s)-(∫ s in a..t,g s)=∫ s in t..u,g s:=by
    rw[←integral_add_adjacent_intervals bh av];ring
   have aU:wV (fun _:O=>g t) wI t u:= intervalIntegrable_const
   have aw:slope (fun v=>∫ s in a..v,g s) t u-g t=(u-t)⁻¹*∫ s in t..u,(g s-g t):=by
    rw[slope_def_field,aJ,intervalIntegral.integral_sub av aU,
     intervalIntegral.integral_const,gD,div_eq_inv_mul]
    field_simp[ne_of_gt (sub_pos.mpr Y)]
   rw[cX,aw,abs_mul,wK (rQ.mpr (sub_pos.mpr Y))]
   have b2:=norm_integral_le_of_norm_le_const (C:=η/2)
    (a:=t) (b:=u) (f:=fun s=>g s-g t) fun s hs=>by
     rw[Set.uIoc_of_le Y.le]at hs;rw[cV,←cX]
     exact le_of_lt (hb ⟨yP y.1 hs.1.le,yP hs.2 b1⟩
      (by rw[cX,wK (sub_pos.mpr hs.1)];linarith[hs.2]))
   rw[cV,wK (sub_pos.mpr Y)]at b2
   calc
    (u-t)⁻¹* |∫ s in t..u,(g s-g t)|
     ≤(u-t)⁻¹*(η/2*(u-t)):=zT b2 (gL.mpr (sub_pos.mpr Y).le)
    _=η/2:=by field_simp[ne_of_gt (sub_pos.mpr Y)]
    _<η:=fM bN
  have h2:HasDerivWithinAt (fun u=>Q*(u-a)) Q (Ici t) t:=by
   simpa using((hasDerivWithinAt_id t (Ici t)).sub_const a).const_mul Q
  exact h1.add h2
 have aV:∀t∈Ico a b,∃δ>0,∀s,t<s→s<t+δ→s≤b→(s-t)⁻¹*(φ s - φ t)≤g t+Q/2:=by
  intro t y;rcases F.lf (d t) (j t ⟨y.1,y.2.le⟩)with⟨r,v₀,v₁,hr,ag,ah,be,ar,cp⟩
  let e:O→Z:=(fun s=>v₀ (d s));let i:O→Z:=fun s=>v₁ (d s)
  have ax:HasDerivAt e (deriv v₀ (d t)*ab) t:=by
   have h:=(ag.differentiableAt (yF _ hr)).hasDerivAt.scomp t (aq t)
   exact h.congr_deriv (by rw[gD,cD])
  have ay:HasDerivAt i (deriv v₁ (d t)*ab) t:=by
   have h:=(ah.differentiableAt (yF _ hr)).hasDerivAt.scomp t (aq t)
   exact h.congr_deriv (by rw[gD,cD])
  let ψ:O→Z:=(fun s=>e t*i s-i t*e s);have b3:ψ t=0:=by simp[ψ,mul_comm]
  have b4:HasDerivAt ψ ((v₀ (d t)*deriv v₁ (d t)-v₁ (d t)*deriv v₀ (d t))*ab) t:=
   ((ay.const_mul (v₀ (d t))).sub (ax.const_mul (v₁ (d t)))).congr_deriv (by ring)
  let D:O→O:=fun s=>uH ![e t,i t]*uH ![e s,i s]
  have bi:D t=wF (v₀ (d t))+wF (v₁ (d t)):=by
   change uH ![v₀ (d t),v₁ (d t)]*uH ![v₀ (d t),v₁ (d t)]=_;rw[←sq,jg];rfl
  have ad:0<D t:=by rw[bi];exact pP (be _ (yG hr))
  have az:ContinuousAt D t:=dY.mul (((xE.continuousAt.comp ax.continuousAt).add
    (xE.continuousAt.comp ay.continuousAt)).sqrt)
  have b5:Tendsto (fun s:O=>‖(s-t)⁻¹•(ψ s - ψ t)‖/D s) (nhdsWithin t (Ioi t)) (nhds (g t)):=by
   have h1:Tendsto (fun s:O=>‖(s-t)⁻¹•(ψ s - ψ t)‖) (nhdsWithin t (Ioi t))
    (nhds ‖(v₀ (d t)*deriv v₁ (d t)-v₁ (d t)*deriv v₀ (d t))*ab‖):=
    (hasDerivAt_iff_tendsto_slope.mp b4).mono_left
     (nhdsWithin_mono t (fun s (hs:t<s)=>wS hs)) |>.norm
   have h2:=h1.div az.continuousWithinAt (wS ad)
   have bj:‖(v₀ (d t)*deriv v₁ (d t)-v₁ (d t)*deriv v₀ (d t))*ab‖/D t=g t:=by
    dsimp[g]
    rw[cp (d t) ⟨mem_ball_self hr,j t ⟨y.1,y.2.le⟩⟩,Real.sqrt_div (sq_nonneg _),eM (norm_nonneg _),
     eM (le_of_lt (by rw[←bi];exact ad)),←bi,
     sE,mul_div_right_comm]
   rwa[bj]at h2
  have b6:=b5.eventually (gt_mem_nhds (show g t<g t+Q/2 by linarith))
  have b7:∀ᶠ s in nhdsWithin t (Ioi t),d s∈ball (d t) r:=
   (ac.continuousAt.eventually (yF _ hr)).filter_mono nhdsWithin_le_nhds
  obtain⟨δ,J,bk⟩:=mem_nhdsWithin_iff.mp (inter_mem b6 b7);refine⟨δ,J,fun s a0 c2 bf=> ?_⟩
  have b8:dist s t<δ:=(by rw[cX,wK (sub_pos.mpr a0)];linarith);obtain⟨a1,b9⟩:=bk ⟨b8,a0⟩
  have ca:d s∈U:=j s ⟨yP y.1 a0.le,bf⟩;have cb:d t∈U:=j t ⟨y.1,y.2.le⟩
  have cc:φ s - φ t≤uo ![e t,i t] ![e s,i s]:=by
   have:=oy (F.ln _ (j a ⟨gX a,ap⟩)) (F.ln _ cb) (F.ln _ ca);obtain⟨ct,a2,cq⟩:=ar (d t) ⟨yG hr,cb⟩
   obtain⟨cs,cr,cu⟩:=ar (d s) ⟨b9,ca⟩
   have cv:uo (F.li (d t)) (F.li (d s))=uo ![e t,i t] ![e s,i s]:=by rw[cq,cu,uE a2,uM _ cr]
   rw[cv]at this;dsimp[φ];linarith
  have aj:0<(s-t)⁻¹:=rQ.mpr (sub_pos.mpr a0)
  calc
   (s-t)⁻¹*(φ s - φ t)
    ≤(s-t)⁻¹*uo ![e t,i t] ![e s,i s]:=zT cc aj.le
   _=‖(s-t)⁻¹•(ψ s - ψ t)‖/D s:=by rw[b3,gF,norm_smul,cU aj.le];dsimp[uo,ψ,D];rw[mul_div_assoc]
   _≤g t+Q/2:=a1.le
 have cw:∀t∈Icc a b,φ t≤H t:=by
  have h0:φ a≤H a:=(by simp[φ,H,jp]);intro t y;let S:Set O:={c∈Icc a t| ∀u∈Icc a c,φ u≤H u}
  have aA:S.Nonempty:=⟨a,⟨gX a,y.1⟩,fun u hu=>by
   have:u=a:=le_antisymm hu.2 hu.1;subst this;exact h0⟩
  have ai:BddAbove S:=⟨t,fun c hc=>hc.1.2⟩;let c:O:=sSup S
  have ae:a≤c:=le_csSup ai ⟨⟨gX a,y.1⟩,fun u hu=>by
   have:u=a:=le_antisymm hu.2 hu.1;subst this;exact h0⟩
  have a2:c≤t:=csSup_le aA fun x hx=>hx.1.2
  have bl:c≤b:=yP a2 y.2
  have aa:∀u∈Icc a c,φ u≤H u:=by
   intro u hu;rcases eq_or_lt_of_le hu.2 with a3 | a4
   · rw[a3];rcases eq_or_lt_of_le ae with a5 | cx
     · rw[←a5];exact h0
     · by_contra bj;have bm:0<φ c-H c:=sub_pos.mpr (not_le.mp bj)
       have cd:ContinuousWithinAt (fun x=>φ x-H x) (Icc a b) c:=
        (al c ⟨ae,bl⟩).sub (hΦ_cont c ⟨ae,bl⟩)
       obtain⟨δ,J,hb⟩:=continuousWithinAt_iff.mp cd (φ c-H c) bm;let r0:O:=max a (c - δ/2)
       have a6:r0<c:=max_lt cx (by linarith);obtain⟨x,am,cy⟩:=exists_lt_of_lt_csSup aA a6
       have ce:x≤c:=le_csSup ai am
       have bn:dist x c<δ:=by
        rw[cX,abs_of_nonpos (sub_nonpos.mpr ce)];have:c - δ/2<x:=zS (yO _ _) cy;linarith
       have cf:x∈Icc a b:=⟨am.1.1,yP ce bl⟩;have a7:=hb cf bn;rw[cX]at a7
       have cz:φ x≤H x:=am.2 x ⟨am.1.1,gX x⟩
       have:φ c-H c≤ |(φ x-H x)-(φ c-H c)| :=by rw[abs_of_nonpos (by linarith)];linarith
       linarith
   · obtain⟨x,am,cP⟩:=exists_lt_of_lt_csSup aA a4;exact am.2 u ⟨hu.1,cP.le⟩
  rcases eq_or_lt_of_le a2 with a8 | bc
  · rw[←a8];exact aa c ⟨ae,gX c⟩
  · exfalso;have ak:c<b:=zR bc y.2;obtain⟨o,a9,bo⟩:=aV c ⟨ae,ak⟩
    have cg:=hasDerivWithinAt_iff_tendsto_slope.mp (hΦ_deriv c ⟨ae,ak⟩)
    have bp:=(cg.mono_left (nhdsWithin_mono c
     (fun s (hs:c<s)=>(⟨hs.le,wS hs⟩:s∈Ici c \ {c})))).eventually
     (Ioi_mem_nhds (show g c+Q/2<g c+Q by linarith))
    obtain⟨w,ba,bq⟩:=mem_nhdsWithin_iff.mp bp;let c':O:=min t (c+min o w/2)
    have bd:c<c':=sP bc (by linarith[sP a9 ba])
    have ch:c'∈S:=by
     refine⟨⟨yP ae bd.le,yL _ _⟩,fun u hu=> ?_⟩;by_cases a4:u≤c
     · exact aa u ⟨hu.1,a4⟩
     · have bb:c<u:=not_le.mp a4
       have ci:u<c+o:=by have:u≤c+min o w/2:=yP hu.2 (yM _ _);linarith[yL o w]
       have cj:dist u c<w:=by
        rw[cX,wK (sub_pos.mpr bb)];have:u≤c+min o w/2:=yP hu.2 (yM _ _);linarith[yM o w]
       have cQ:=bo u bb ci (yP (yP hu.2 (yL _ _)) y.2)
       have cR:g c+Q/2<(u-c)⁻¹*(H u-H c):=by
        have c5:g c+Q/2<slope H c u:=bq ⟨cj,bb⟩
        have c6:slope H c u=(u-c)⁻¹*(H u-H c):=(by rw[slope_def_field,div_eq_inv_mul]);linarith
       have aj:0<u-c:=sub_pos.mpr bb
       have cS:φ u - φ c≤H u-H c:=by
        have:(u-c)⁻¹*(φ u - φ c)≤(u-c)⁻¹*(H u-H c):=yP cQ cR.le
        exact(mul_le_mul_iff_right₀ (rQ.mpr aj)).mp this
       linarith[aa c ⟨ae,gX c⟩]
    exact not_lt.mpr (le_csSup ai ch) bd
 exact cw b ⟨ap,gX b⟩
private lemma uf{a b:O}(d:a≤b){f:O→O}(y:tA f (Icc a b)):
 (∫ x in a..b,f x)^2≤(b-a)*∫ x in a..b,f x^2:=by
 rcases eq_or_lt_of_le d with rfl | l
 · simp
 · let c:O:=(∫ x in a..b,f x)/(b-a);have D:0≤∫ x in a..b,(f x-c)^2:= integral_nonneg d fun x _=>yU _
   have e:(fun x=>(f x-c)^2)=fun x=>f x^2+(-(2*c)*f x+c^2):=by funext x;ring
   have h:wV f wI a b:=y.intervalIntegrable_of_Icc d
   have o:wV (fun x=>f x^2) wI a b:=(y.pow 2).intervalIntegrable_of_Icc d
   rw[e,intervalIntegral.integral_add o ((h.const_mul (-(2*c))).add intervalIntegrable_const),
    intervalIntegral.integral_add (h.const_mul (-(2*c))) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,gD]at D
   have i:0<b-a:=sub_pos.mpr l
   have j:0≤(b-a)*((∫ x in a..b,f x^2)+(-(2*c)*(∫ x in a..b,f x)+(b-a)*c^2)):=sF i.le D
   have r:c*(b-a)=∫ x in a..b,f x:=div_mul_cancel₀ _ (wS i)
   have w:(b-a)*(-(2*c)*(∫ x in a..b,f x)+(b-a)*c^2)= -(∫ x in a..b,f x)^2:=by
    calc
     (b-a)*(-(2*c)*(∫ x in a..b,f x)+(b-a)*c^2)
      = -2*(c*(b-a))*(∫ x in a..b,f x)+(c*(b-a))^2:=by ring
     _= -(∫ x in a..b,f x)^2:=by rw[r];ring
   rw[mul_add,w]at j;linarith
private def qR(Y:O):aB:={z:Z| |z.re| <2∧Y<z.im∧z.im<Y+2∧(1/4:O)<‖z-(-1+I*(Y:Z))‖∧
  (1/4:O)<‖z-(1+I*(Y:Z))‖∧
  (1/4:O)<‖z-(-1+I*((Y+2:O):Z))‖∧
  (1/4:O)<‖z-(1+I*((Y+2:O):Z))‖}
private def uV(Y:O):aB:={z:Z| |z.re| <2∧Y<z.im∧z.im<Y+2∧(1/8:O)<‖z-(-1+I*(Y:Z))‖∧
  (1/8:O)<‖z-(1+I*(Y:Z))‖∧
  (1/8:O)<‖z-(-1+I*((Y+2:O):Z))‖∧
  (1/8:O)<‖z-(1+I*((Y+2:O):Z))‖}
private def qI(s:O):O:=sqrt (1/16-s^2)
private lemma qW{s:O}(e:s∈Icc (3/20:O) (4/20)):3/20≤qI s∧qI s≤4/20∧qI s^2+s^2=1/16:=by
 obtain⟨h,i⟩:=e;have d:0≤1/16-s^2:=(by nlinarith);refine⟨?_,?_,by unfold qI;rw[sq_sqrt d];ring⟩
 · rw[show(3/20:O)=sqrt ((3/20)^2)by
    rw[sqrt_sq (by norm_num)]]
   exact sqrt_le_sqrt (by nlinarith)
 · rw[show(4/20:O)=sqrt ((4/20)^2)by
    rw[sqrt_sq (by norm_num)]]
   exact sqrt_le_sqrt (by nlinarith)
private lemma pt(Y:O):sB (qR Y):=(yJ (aR.comp continuous_re) zM).inter ((yJ zM continuous_im).inter
   ((yJ continuous_im zM).inter ((yJ zM (zN.sub zM).norm).inter ((yJ zM (zN.sub zM).norm).inter
      ((yJ zM (zN.sub zM).norm).inter (yJ zM (zN.sub zM).norm))))))
private lemma pQ(Y d y₂:O)(hy:d≤y₂)(a b:O→O) (Q:∀y∈Ioo d y₂,∀x∈Ioo (a y) (b y),(⟨x,y⟩:Z)∈qR Y)
 {E:Z→O} (H:∀z∈qR Y,0≤E z)
 (o:tB E (qR Y))
 (ac:∀y∈Ioo d y₂,a y≤b y):
 ∫ y in d..y₂,(∫ x in a y..b y,E ⟨x,y⟩)≤∫ z in qR Y,E z:=by
 let E0:Z→O:= indicator (qR Y) E
 have e:∀z:Z,0≤E0 z:=(fun z=>Set.indicator_apply_nonneg fun hz=>H z hz);have i:sB (qR Y):=pt Y
 have l:Integrable E0 wI:=o.integrable_indicator i.measurableSet
 have h:Integrable (fun p:O×O=>E0 ⟨p.1,p.2⟩) (wI.prod wI):=by
  have J:=volume_preserving_equiv_real_prod.symm
  exact(J.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr l
 have aa:∫ z in qR Y,E z=∫ y:O,∫ x:O,E0 ⟨x,y⟩:=by
  rw[←integral_indicator i.measurableSet];have J:=volume_preserving_equiv_real_prod.symm
  rw[←J.integral_comp' (g:=E0)];exact integral_prod_symm (fun p:O×O=>E0 ⟨p.1,p.2⟩) h
 rw[aa,gB hy]
 calc
  ∫ y in Ioc d y₂,∫ x in a y..b y,E ⟨x,y⟩
   =∫ y in Ioo d y₂,∫ x in a y..b y,E ⟨x,y⟩:=gA
  _≤∫ y in Ioo d y₂,∫ x:O,E0 ⟨x,y⟩:=by
   have r:=h.prod_left_ae
   have w:∀ᵐ y ∂(wI.restrict (Ioo d y₂)),∫ x in a y..b y,E ⟨x,y⟩≤∫ x:O,E0 ⟨x,y⟩:=by
    filter_upwards[ae_restrict_of_ae r,ae_restrict_mem aK]with y ad ab;rw[gB (ac y ab)]
    have D:∫ x in Ioo (a y) (b y),E ⟨x,y⟩=∫ x in Ioo (a y) (b y),E0 ⟨x,y⟩:=xQ aK fun x hx=>
      (gQ (Q y ab x hx) _).symm
    rw[gA,D];exact setIntegral_le_integral ad (tK fun x=>e ⟨x,y⟩)
   by_cases j:tB (fun y=>∫ x in a y..b y,E ⟨x,y⟩) (Ioo d y₂)
   · exact integral_mono_ae j h.integral_prod_right.integrableOn w
   · rw[MeasureTheory.integral_undef j]
     exact MeasureTheory.integral_nonneg fun y=>MeasureTheory.integral_nonneg fun x=>e ⟨x,y⟩
  _≤∫ y:O,∫ x:O,E0 ⟨x,y⟩:=setIntegral_le_integral h.integral_prod_right (tK fun y=>
     MeasureTheory.integral_nonneg fun x=>e ⟨x,y⟩)
private lemma o8(Y d x₂:O)(hx:d≤x₂)(a b:O→O) (w:∀x∈Ioo d x₂,∀y∈Ioo (a x) (b x),(⟨x,y⟩:Z)∈qR Y)
 {E:Z→O} (r:∀z∈qR Y,0≤E z)
 (o:tB E (qR Y))
 (J:∀x∈Ioo d x₂,a x≤b x):
 ∫ x in d..x₂,(∫ y in a x..b x,E ⟨x,y⟩)≤∫ z in qR Y,E z:=by
 have j:sB (qR Y):=pt Y;let E0:Z→O:= indicator (qR Y) E
 have e:∀z:Z,0≤E0 z:=fun z=>Set.indicator_apply_nonneg fun hz=>r z hz
 have l:Integrable E0 wI:=o.integrable_indicator j.measurableSet
 have h:Integrable (fun p:O×O=>E0 ⟨p.1,p.2⟩) (wI.prod wI):=
  (volume_preserving_equiv_real_prod.symm.integrable_comp_emb
   (MeasurableEquiv.measurableEmbedding _)).mpr l
 have D:∫ z in qR Y,E z=∫ x:O,∫ y:O,E0 ⟨x,y⟩:=by
  rw[←integral_indicator j.measurableSet,
   ←volume_preserving_equiv_real_prod.symm.integral_comp' (g:=E0)]
  exact integral_prod (fun p:O×O=>E0 ⟨p.1,p.2⟩) h
 rw[D,gB hx,gA]
 calc
  ∫ x in Ioo d x₂,∫ y in a x..b x,E ⟨x,y⟩
   ≤∫ x in Ioo d x₂,∫ y:O,E0 ⟨x,y⟩:=by
    by_cases i:tB (fun x=>∫ y in a x..b x,E ⟨x,y⟩) (Ioo d x₂)
    · refine integral_mono_ae i h.integral_prod_left.integrableOn ?_
      filter_upwards[ae_restrict_of_ae h.prod_right_ae,ae_restrict_mem aK]with x Q H
      rw[gB (J x H),gA,setIntegral_congr_fun aK fun y hy=>(gQ (w x H y hy) _).symm]
      exact setIntegral_le_integral Q (tK fun y=>e ⟨x,y⟩)
    · rw[MeasureTheory.integral_undef i]
      exact MeasureTheory.integral_nonneg fun x=>MeasureTheory.integral_nonneg fun y=>e ⟨x,y⟩
  _≤∫ x:O,∫ y:O,E0 ⟨x,y⟩:=setIntegral_le_integral h.integral_prod_left (tK fun x=>
     MeasureTheory.integral_nonneg fun y=>e ⟨x,y⟩)
private lemma oW(Y:O)(E:Z→O)(i:∀z∈qR Y,0≤E z)(h:tB E (qR Y)):
 (∫ s in (3/20:O)..(4/20),∫ x in (-1+qI s)..(1-qI s),E ⟨x,Y+s⟩)≤(∫ z in qR Y,E z)∧
 (∫ s in (3/20:O)..(4/20),∫ x in (-1+qI s)..(1-qI s),E ⟨x,Y+2-s⟩)≤(∫ z in qR Y,E z):=by
 have d:∀(x y w D r:O),0≤r→ r^2<(x-w)^2+(y-D)^2→
  r<‖(⟨x,y⟩:Z)-((w:Z)+I*(D:Z))‖:=fun x y w D r _ aj=>by
  have ak:(x-w)^2+(y-D)^2=‖(⟨x,y⟩:Z)-((w:Z)+I*(D:Z))‖^2:=by rw[←xC,gE];simp;ring
  exact lt_of_pow_lt_pow_left₀ 2 (zO _) (by linarith)
 have H:((-1:O):Z)= -1:=(by norm_num);have J:((1:O):Z)=1:=(by norm_num);refine⟨?_,?_⟩
 · have j:= intervalIntegral.integral_comp_add_left
    (fun y=>∫ x in (-1+qI (y-Y))..(1-qI (y-Y)),E ⟨x,y⟩) Y
    (a:=3/20) (b:=4/20)
   simp only[add_sub_cancel_left]at j;rw[j]
   refine pQ Y (Y+3/20) (Y+4/20) (by linarith)
    (fun y=> -1+qI (y-Y)) (fun y=>1-qI (y-Y)) ?_ i h
    (fun y e=>by
     have o:y-Y∈Icc (3/20:O) (4/20):=⟨by linarith[e.1],by linarith[e.2]⟩
     linarith[(qW o).2.1])
   intro y e x l;have o:y-Y∈Icc (3/20:O) (4/20):=⟨by linarith[e.1],by linarith[e.2]⟩
   obtain⟨ae,af,ag⟩:=qW o;have h4:(1/4:O)^2=1/16:=by norm_num
   have Q:(1/16:O)<(y-(Y+2))^2:=by
    rw[show(y-(Y+2))^2=(Y+2-y)^2 by ring]
    exact yQ (by norm_num:(1/16:O)<1^2)
     (pow_lt_pow_left₀ (by linarith[e.2]) (by norm_num) (by omega))
   have ah:qI (y-Y)^2<(x - -1)^2:=pow_lt_pow_left₀ (by linarith[l.1]) (by linarith) (by omega)
   have ai:qI (y-Y)^2<(x-1)^2:=by
    rw[show(x-1)^2=(1-x)^2 by ring]
    exact pow_lt_pow_left₀ (by linarith[l.2]) (by linarith) (by omega)
   have d1:=d x y (-1) Y (1/4) (by norm_num) (by linarith)
   have d2:=d x y 1 Y (1/4) (by norm_num) (by linarith)
   have d3:=d x y (-1) (Y+2) (1/4) (by norm_num) (by linarith[yU (x - -1)])
   have d4:=d x y 1 (Y+2) (1/4) (by norm_num) (by linarith[yU (x-1)]);rw[H]at d1 d3;rw[J]at d2 d4
   exact⟨by
    rw[abs_lt];constructor<;>linarith[l.1,l.2],
    by linarith[e.1],by linarith[e.2],d1,d2,d3,d4⟩
 · have j:= integral_comp_sub_left (fun y=>∫ x in (-1+qI (Y+2-y))..(1-qI (Y+2-y)),E ⟨x,y⟩) (Y+2)
    (a:=3/20) (b:=4/20)
   simp only[sub_sub_cancel]at j;rw[j]
   refine pQ Y (Y+2-4/20) (Y+2-3/20) (by linarith)
    (fun y=> -1+qI (Y+2-y)) (fun y=>1-qI (Y+2-y)) ?_ i h
    (fun y e=>by
     have o:Y+2-y∈Icc (3/20:O) (4/20):=⟨by linarith[e.2],by linarith[e.1]⟩
     linarith[(qW o).2.1])
   intro y e x l;have o:Y+2-y∈Icc (3/20:O) (4/20):=⟨by linarith[e.2],by linarith[e.1]⟩
   obtain⟨ae,af,ag⟩:=qW o;have h4:(1/4:O)^2=1/16:=by norm_num
   have Q:(1/16:O)<(y-Y)^2:=yQ (by norm_num:(1/16:O)<1^2)
     (pow_lt_pow_left₀ (by linarith[e.1]) (by norm_num) (by omega))
   have ah:qI (Y+2-y)^2<(x - -1)^2:=pow_lt_pow_left₀ (by linarith[l.1]) (by linarith) (by omega)
   have ai:qI (Y+2-y)^2<(x-1)^2:=by
    rw[show(x-1)^2=(1-x)^2 by ring]
    exact pow_lt_pow_left₀ (by linarith[l.2]) (by linarith) (by omega)
   have am:(y-(Y+2))^2=(Y+2-y)^2:=by ring
   have d1:=d x y (-1) Y (1/4) (by norm_num) (by linarith[yU (x - -1)])
   have d2:=d x y 1 Y (1/4) (by norm_num) (by linarith[yU (x-1)])
   have d3:=d x y (-1) (Y+2) (1/4) (by norm_num) (by linarith)
   have d4:=d x y 1 (Y+2) (1/4) (by norm_num) (by linarith);rw[H]at d1 d3;rw[J]at d2 d4
   exact⟨by
    rw[abs_lt];constructor<;>linarith[l.1,l.2],
    by linarith[e.1],by linarith[e.2],d1,d2,d3,d4⟩
private lemma kk(Y:O)(E:Z→O)(D:∀z∈uV Y,0≤E z)(aa:tB E (qR Y))
 (h:tA (fun s=>∫ y in (Y+s)..(Y+2-s),E ⟨1-qI s,y⟩) (Icc (3/20:O) (4/20)))
 (ae:∀s∈Icc (3/20:O) (4/20),∀y∈Icc (Y+s) (Y+2-s),(⟨1-qI s,y⟩:Z)∈uV Y)
 (o:qR Y⊆uV Y):
 (∫ s in (3/20:O)..(4/20),∫ y in (Y+s)..(Y+2-s),E ⟨1-qI s,y⟩)≤(4/3)*∫ z in qR Y,E z:=by
 let EC:O→O:=(fun s=>∫ y in (Y+s)..(Y+2-s),E ⟨1-qI s,y⟩);let J:O:=∫ z in qR Y,E z
 have d:Continuous qI:=continuous_sqrt.comp (zM.sub (continuous_pow 2))
 have e:∀(x y px py r:O),0≤r→ r^2<(x-px)^2+(y-py)^2→
  r<‖(⟨x,y⟩:Z)-((px:Z)+I*(py:Z))‖:=fun x y px py r hr aU=>by
  have aV:(x-px)^2+(y-py)^2=‖(⟨x,y⟩:Z)-((px:Z)+I*(py:Z))‖^2:=by rw[←xC,gE];simp;ring
  exact lt_of_pow_lt_pow_left₀ 2 (zO _) (by linarith)
 have aq:((-1:O):Z)= -1:=(by norm_num);have ar:((1:O):Z)=1:=(by norm_num);let φ:O→O:=fun s=>1-qI s
 have w:∀s∈Icc (3/20:O) (4/20),HasDerivAt φ (s/qI s) s:=by
  intro s i;have aj:0<1/16-s^2:=by rcases i with⟨h1,h2⟩;nlinarith
  have h1:HasDerivAt (fun u:O=>1/16-u^2) (-(2*s)) s:=by
   simpa using((hasDerivAt_pow 2 s).const_sub (1/16:O))
  have h2:=(h1.sqrt (wS aj)).const_sub 1;refine h2.congr_deriv ?_;unfold qI;ring
 have al:∫ s in (3/20:O)..(4/20),EC s≤(4/3)*∫ s in (3/20:O)..(4/20),(s/qI s)*EC s:=by
  rw[←intervalIntegral.integral_const_mul]
  refine integral_mono_on (by norm_num)
   (h.intervalIntegrable_of_Icc (by norm_num))
   (((aW.div d.continuousOn fun s i=>wS (by linarith[(qW i).1])).mul h).const_mul _
    |>.intervalIntegrable_of_Icc (by norm_num)) fun s i=> ?_
  obtain⟨au,_,_⟩:=qW i
  have ab:0≤EC s:= integral_nonneg (by linarith[i.2]) fun y hy=>D _ (ae s i y hy)
  have am:1≤(4/3:O)*(s/qI s):=by rw[←mul_div_assoc,one_le_div (by linarith)];linarith[i.1]
  simpa[←mul_assoc]using zG am ab
 let G:O→O:=fun x=>∫ y in (Y+qI (1-x))..(Y+2-qI (1-x)),E ⟨x,y⟩
 have H:∀s∈Icc (3/20:O) (4/20),G (φ s)=EC s:=fun s i=>by
  obtain⟨_,_,an⟩:=qW i
  have ao:qI (1 - φ s)=s:=by
   dsimp[φ,qI];change sqrt (1/16-(1-(1-qI s))^2)=s
   rw[show 1/16-(1-(1-qI s))^2=s^2 by
    linarith,
    eM (by linarith[i.1])]
  simp only[G,ao];rfl
 have j:φ (3/20)=4/5∧φ (4/20)=17/20:=by
  have c1:qI (3/20)=4/20:=by
   unfold qI
   rw[show(1/16:O)-(3/20)^2=(4/20)^2 by
    norm_num,
    eM (by norm_num)]
  have c2:qI (4/20)=3/20:=by
   unfold qI
   rw[show(1/16:O)-(4/20)^2=(3/20)^2 by
    norm_num,
    eM (by norm_num)]
  exact⟨by dsimp[φ];linarith,by dsimp[φ];linarith⟩
 have Q:tA G (Icc (4/5:O) (17/20)):=by
  have ap:∀x∈Icc (4/5:O) (17/20),qI (1-x)∈Icc (3/20:O) (4/20):=fun x l=>by
   have hc:1-x∈Icc (3/20:O) (4/20):=⟨by linarith[l.2],by linarith[l.1]⟩;exact⟨(qW hc).1,(qW hc).2.1⟩
  refine(h.comp (d.comp (zM.sub zN)).continuousOn ap).congr fun x l=> ?_
  have hc:1-x∈Icc (3/20:O) (4/20):=⟨by linarith[l.2],by linarith[l.1]⟩;obtain⟨_,_,an⟩:=qW hc
  have ag:1-qI (qI (1-x))=x:=by
   change 1-sqrt (1/16-qI (1-x)^2)=x
   rw[show 1/16-qI (1-x)^2=(1-x)^2 by
    linarith,
    eM (by linarith[l.2])];ring
  change G x=EC (qI (1-x));dsimp[G,EC];rw[ag]
 have ac:∫ s in (3/20:O)..(4/20),(s/qI s)*EC s=∫ x in (4/5:O)..(17/20),G x:=by
  have h1:= intervalIntegral.integral_deriv_smul_comp'
   (a:=(3/20:O)) (b:=4/20) (f:=φ) (f':=fun s=>s/qI s) (g:=G)
   (fun s i=>by rw[eY (by norm_num)]at i;exact w s i)
   (aW.div d.continuousOn fun s i=>by
    rw[eY (by norm_num)]at i
    exact wS (by linarith[(qW i).1]))
   (Q.mono fun x l=>by
    rcases l with⟨s,i,rfl⟩
    rw[eY (by norm_num)]at i;obtain⟨au,a0,_⟩:=qW i
    exact⟨by dsimp[φ];linarith,by dsimp[φ];linarith⟩)
  rw[j.1,j.2]at h1;rw[←h1];refine integral_congr fun s i=> ?_
  rw[eY (by norm_num)]at i;simp[smul_eq_mul,H s i]
 have a1:∫ x in (4/5:O)..(17/20),G x≤J:=by
  refine o8 Y (4/5) (17/20) (by norm_num)
   (fun x=>Y+qI (1-x)) (fun x=>Y+2-qI (1-x)) ?_
   (fun z hz=>D z (o hz)) aa
   (fun x l=>by
    have hc:1-x∈Icc (3/20:O) (4/20):=⟨by linarith[l.2],by linarith[l.1]⟩
    have hb:=(qW hc).2.1;linarith)
  intro x l y hy;have hc:1-x∈Icc (3/20:O) (4/20):=⟨by linarith[l.2],by linarith[l.1]⟩
  obtain⟨a3,a4,an⟩:=qW hc;obtain⟨a5,a6⟩:=hy;have h4:(1/4:O)^2=1/16:=by norm_num
  have a7:(1/16:O)<(x - -1)^2:=by have:1<x - -1:=(by linarith[l.1]);nlinarith
  have ax:qI (1-x)^2<(y-Y)^2:=by have:qI (1-x)<y-Y:=(by linarith);nlinarith[yU (y-Y-qI (1-x))]
  have ay:qI (1-x)^2<(y-(Y+2))^2:=by
   have:qI (1-x)<Y+2-y:=(by linarith);have i:(y-(Y+2))^2=(Y+2-y)^2:=by ring
   nlinarith[yU (Y+2-y-qI (1-x))]
  have a8:(x-1)^2=(1-x)^2:=by ring
  have d1:=e x y (-1) Y (1/4) (by norm_num) (by linarith[yU (y-Y)])
  have d2:=e x y 1 Y (1/4) (by norm_num) (by linarith)
  have d3:=e x y (-1) (Y+2) (1/4) (by norm_num) (by linarith[yU (y-(Y+2))])
  have d4:=e x y 1 (Y+2) (1/4) (by norm_num) (by linarith);rw[aq]at d1 d3;rw[ar]at d2 d4
  exact⟨by
   rw[abs_lt];constructor<;>linarith[l.1,l.2],by linarith,by linarith,
   d1,d2,d3,d4⟩
 linarith[ac]
private lemma uN(Y:O)(Φ:O×O→Z)(a b:O→O)(φ:Z→O)(a8:tA φ (uV Y))
 (a9:Continuous Φ) (ha:tA a (Icc (3/20:O) (4/20)))
 (hb:tA b (Icc (3/20:O) (4/20)))
 (i:∀s∈Icc (3/20:O) (4/20),a s≤b s∧∀t∈Icc (a s) (b s),Φ (s,t)∈uV Y):
 tA (fun s=>∫ t in a s..b s,φ (Φ (s,t))) (Icc (3/20:O) (4/20)):=by
 obtain⟨A0,az⟩:=(aN.image_of_continuousOn ha).exists_isLeast
  ((Set.nonempty_Icc.mpr (by norm_num:(3/20:O)≤4/20)).image a)
 obtain⟨B0,aA⟩:=(aN.image_of_continuousOn hb).exists_isGreatest
  ((Set.nonempty_Icc.mpr (by norm_num:(3/20:O)≤4/20)).image b)
 let K:Set (O×O):=
  {p|p.1∈Icc (3/20:O) (4/20)∧p.2∈Icc (a p.1) (b p.1)}
 have Q:IsCompact K:=by
  refine((aN (a:=(3/20:O)) (b:=4/20)).prod (aN (a:=A0) (b:=B0))).of_isClosed_subset ?_ ?_
  · have h1:IsClosed {p:O×O|p.1∈Icc (3/20:O) (4/20)}:= isClosed_Icc.preimage aO
    refine isClosed_iff_clusterPt.mpr fun p hp=> ?_
    have D:p.1∈Icc (3/20:O) (4/20):=
     h1.closure_subset (closure_mono (fun _ hq=>hq.1) (mem_closure_iff_clusterPt.mpr hp))
    obtain⟨u,ak,aH⟩:=mem_closure_iff_seq_limit.mp (mem_closure_iff_clusterPt.mpr hp)
    have ae:Tendsto (fun n=>(u n).1) atTop (nhds p.1):=aO.continuousAt.tendsto.comp aH
    have af:Tendsto (fun n=>(u n).2) atTop (nhds p.2):=aP.continuousAt.tendsto.comp aH
    have an:=(ha p.1 D).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ae
      (tK fun n=>(ak n).1))
    have ao:=(hb p.1 D).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ae
      (tK fun n=>(ak n).1))
    exact⟨D,le_of_tendsto_of_tendsto an af (tK fun n=>(ak n).2.1),
     le_of_tendsto_of_tendsto af ao (tK fun n=>(ak n).2.2)⟩
  · intro p ⟨D,hp2⟩;exact⟨D,yP (az.2 ⟨p.1,D,rfl⟩) hp2.1,yP hp2.2 (aA.2 ⟨p.1,D,rfl⟩)⟩
 let h:O×O→O:=fun p=>φ (Φ p)
 have j:tA h K:=a8.comp a9.continuousOn fun p ⟨D,hp2⟩=>(i p.1 D).2 p.2 hp2
 have al:UniformContinuousOn h K:=Q.uniformContinuousOn_of_continuous j
 obtain⟨o,hM0⟩:∃o:O,0≤o∧∀p∈K,|h p| ≤o:=by
  have bc:K.Nonempty:=⟨(3/20,a (3/20)),⟨gX _,by norm_num⟩,
   gX _,(i _ ⟨gX _,by norm_num⟩).1⟩
  obtain⟨q,_,aJ⟩:=Q.exists_isMaxOn bc j.norm;exact⟨‖h q‖,zO _,fun p hp=>aJ hp⟩
 intro d e;rw[continuousWithinAt_iff];intro ε ap;let L:O:=max 1 (B0-A0);have bd:0<L:=zR bZ (yN _ _)
 have am:0<o+1:=by linarith[hM0.1]
 rcases Metric.uniformContinuousOn_iff.mp al (ε/(3*L)) (div_pos ap (by positivity))
  with⟨δ₀,hδ₀,huc⟩
 rcases continuousWithinAt_iff.mp (ha d e)
  (min (δ₀/2) (ε/(3*(o+1)))) (sP (yT hδ₀) (div_pos ap (by positivity)))
  with⟨δ₁,hδ₁,ha₁⟩
 rcases continuousWithinAt_iff.mp (hb d e)
  (min (δ₀/2) (ε/(3*(o+1)))) (sP (yT hδ₀) (div_pos ap (by positivity)))
  with⟨δ₂,hδ₂,hb₂⟩
 refine⟨min (δ₀/2) (min δ₁ δ₂),sP (yT hδ₀) (sP hδ₁ hδ₂),fun s hs aq=> ?_⟩
 have bk:dist s d<δ₀/2:=zR aq (yL _ _);have be:=ha₁ hs (zR (zR aq (yM _ _)) (yL _ _))
 have bf:=hb₂ hs (zR (zR aq (yM _ _)) (yM _ _));let lo:O:=max (a s) (a d);let hi:O:=min (b s) (b d)
 have ar:tA (fun t=>h (s,t)) (Icc (a s) (b s)):=
  j.comp (Continuous.prodMk_right s).continuousOn fun t l=>⟨hs,l⟩
 have ag:tA (fun t=>h (d,t)) (Icc (a d) (b d)):=
  j.comp (Continuous.prodMk_right d).continuousOn fun t l=>⟨e,l⟩
 rw[cX];have au: |a s-a d| <ε/(3*(o+1)):=by simpa[dist_eq]using zR be (yM _ _)
 have av: |b s-b d| <ε/(3*(o+1)):=by simpa[dist_eq]using zR bf (yM _ _)
 have bo:o* |a s-a d| <ε/3:=by
  calc
   o* |a s-a d| ≤o*(ε/(3*(o+1))):=zT au.le hM0.1
   _<(o+1)*(ε/(3*(o+1))):=mul_lt_mul_of_pos_right (by linarith) (by positivity)
   _=ε/3:=by field_simp[ne_of_gt am]
 have bp:o* |b s-b d| <ε/3:=by
  calc
   o* |b s-b d| ≤o*(ε/(3*(o+1))):=zT av.le hM0.1
   _<(o+1)*(ε/(3*(o+1))):=mul_lt_mul_of_pos_right (by linarith) (by positivity)
   _=ε/3:=by field_simp[ne_of_gt am]
 by_cases ab:lo≤hi
 · have w:lo∈Icc (a s) (b s):=⟨yN _ _,yP ab (yL _ _)⟩
   have y:hi∈Icc (a s) (b s):=⟨yP (yN _ _) ab,yL _ _⟩
   have H:lo∈Icc (a d) (b d):=⟨yO _ _,yP ab (yM _ _)⟩
   have J:hi∈Icc (a d) (b d):=⟨yP (yO _ _) ab,yM _ _⟩
   have aU:wV (fun t=>h (s,t)) wI (a s) lo:=
    (ar.mono (Set.uIcc_subset_Icc ⟨gX _,(i s hs).1⟩ w)).intervalIntegrable
   have aw:wV (fun t=>h (s,t)) wI lo hi:=(ar.mono (Set.uIcc_subset_Icc w y)).intervalIntegrable
   have bg:wV (fun t=>h (s,t)) wI hi (b s):=
    (ar.mono (Set.uIcc_subset_Icc y ⟨(i s hs).1,gX _⟩)).intervalIntegrable
   have aV:wV (fun t=>h (d,t)) wI (a d) lo:=
    (ag.mono (Set.uIcc_subset_Icc ⟨gX _,(i d e).1⟩ H)).intervalIntegrable
   have ax:wV (fun t=>h (d,t)) wI lo hi:=(ag.mono (Set.uIcc_subset_Icc H J)).intervalIntegrable
   have bh:wV (fun t=>h (d,t)) wI hi (b d):=
    (ag.mono (Set.uIcc_subset_Icc J ⟨(i d e).1,gX _⟩)).intervalIntegrable
   have ds:∫ t in a s..b s,h (s,t)=(∫ t in a s..lo,h (s,t))+
    (∫ t in lo..hi,h (s,t))+(∫ t in hi..b s,h (s,t)):=by
    rw[←integral_add_adjacent_intervals (aU.trans aw) bg,←integral_add_adjacent_intervals aU aw]
   have d0:∫ t in a d..b d,h (d,t)=(∫ t in a d..lo,h (d,t))+
    (∫ t in lo..hi,h (d,t))+(∫ t in hi..b d,h (d,t)):=by
    rw[←integral_add_adjacent_intervals (aV.trans ax) bh,←integral_add_adjacent_intervals aV ax]
   rw[ds,d0]
   have b1: |(∫ t in a s..lo,h (s,t))-(∫ t in a d..lo,h (d,t))| ≤o* |a s-a d| :=by
    rcases le_total (a s) (a d)with r | r
    · have ah:lo=a d:=max_eq_right r;rw[ah,integral_same,gF]
      have h0:=norm_integral_le_of_norm_le_const (C:=o)
       (a:=a s) (b:=a d) (f:=fun t=>h (s,t)) fun t l=>by
        rw[Set.uIoc_of_le r]at l;rw[cV];exact hM0.2 (s,t) ⟨hs,l.1.le,yP l.2 (ah▸w.2)⟩
      simpa[abs_sub_comm (a s) (a d),abs_of_nonneg (sub_nonneg.mpr r)]using h0
    · have ah:lo=a s:=max_eq_left r;rw[ah,integral_same,zero_sub,fH]
      have h0:=norm_integral_le_of_norm_le_const (C:=o)
       (a:=a d) (b:=a s) (f:=fun t=>h (d,t)) fun t l=>by
        rw[Set.uIoc_of_le r]at l;rw[cV];exact hM0.2 (d,t) ⟨e,l.1.le,yP l.2 (ah▸H.2)⟩
      simpa[abs_of_nonneg (sub_nonneg.mpr r)]using h0
   have b3: |(∫ t in hi..b s,h (s,t))-(∫ t in hi..b d,h (d,t))| ≤o* |b s-b d| :=by
    rcases le_total (b s) (b d)with r | r
    · have aj:hi=b s:=min_eq_left r;rw[aj,integral_same,zero_sub,fH]
      have h0:=norm_integral_le_of_norm_le_const (C:=o)
       (a:=b s) (b:=b d) (f:=fun t=>h (d,t)) fun t l=>by
        rw[Set.uIoc_of_le r]at l;rw[cV];exact hM0.2 (d,t) ⟨e,yP (aj▸J.1) l.1.le,l.2⟩
      simpa[abs_sub_comm (b s) (b d),abs_of_nonneg (sub_nonneg.mpr r)]using h0
    · have aj:hi=b d:=min_eq_right r;rw[aj,integral_same,gF]
      have h0:=norm_integral_le_of_norm_le_const (C:=o)
       (a:=b d) (b:=b s) (f:=fun t=>h (s,t)) fun t l=>by
        rw[Set.uIoc_of_le r]at l;rw[cV];exact hM0.2 (s,t) ⟨hs,yP (aj▸y.1) l.1.le,l.2⟩
      simpa[abs_of_nonneg (sub_nonneg.mpr r)]using h0
   have b2: |(∫ t in lo..hi,h (s,t))-(∫ t in lo..hi,h (d,t))| ≤(ε/(3*L))*L:=by
    rw[←intervalIntegral.integral_sub aw ax]
    have hm:=norm_integral_le_of_norm_le_const (C:=ε/(3*L))
     (a:=lo) (b:=hi) (f:=fun t=>h (s,t)-h (d,t)) fun t l=>by
      rw[Set.uIoc_of_le ab]at l;have a0:(s,t)∈K:=⟨hs,yP w.1 l.1.le,yP l.2 y.2⟩
      have a1:(d,t)∈K:=⟨e,yP H.1 l.1.le,yP l.2 J.2⟩
      have hd:dist (s,t) (d,t)<δ₀:=by rw[Prod.dist_eq,dist_self,max_eq_left dist_nonneg];linarith
      rw[cV,←cX];exact le_of_lt (huc (s,t) a0 (d,t) a1 hd)
    have a2: |hi-lo| ≤L:=by
     rw[wL (sub_nonneg.mpr ab)]
     exact yP (sub_le_sub (yP y.2 (aA.2 ⟨s,hs,rfl⟩)) (yP (az.2 ⟨s,hs,rfl⟩) w.1)) (yO _ _)
    exact yP hm (zT a2 (by positivity))
   have ad:(∫ t in a s..lo,h (s,t))+(∫ t in lo..hi,h (s,t))+(∫ t in hi..b s,h (s,t)) -
    ((∫ t in a d..lo,h (d,t))+(∫ t in lo..hi,h (d,t))+(∫ t in hi..b d,h (d,t)))=
    ((∫ t in a s..lo,h (s,t))-(∫ t in a d..lo,h (d,t)))+
    ((∫ t in lo..hi,h (s,t))-(∫ t in lo..hi,h (d,t)))+
    ((∫ t in hi..b s,h (s,t))-(∫ t in hi..b d,h (d,t))):=by ring
   rw[ad];have a3:=yP (abs_add_le _ _) (gM (yP (abs_add_le _ _) (gM b1 b2)) b3)
   have bl:(ε/(3*L))*L=ε/3:=(by field_simp[ne_of_gt bd]);linarith
 · have a4:hi<lo:=not_le.mp ab
   have ay:(b s-a s)+(b d-a d)≤ |a s-a d| + |b s-b d| :=by
    dsimp[lo,hi]at a4
    rcases max_cases (a s) (a d)with⟨h1,h2⟩ | ⟨h1,h2⟩<;>
     rcases min_cases (b s) (b d)with⟨h3,h4⟩ | ⟨h3,h4⟩<;>
     rw[h1,h3]at a4
    · linarith[(i s hs).1]
    · rw[wL (sub_nonneg.mpr h2),wL (sub_nonneg.mpr h4.le)];linarith
    · rw[abs_of_nonpos (sub_nonpos.mpr h2.le),abs_of_nonpos (sub_nonpos.mpr h4)];linarith
    · linarith[(i d e).1]
   have ns: |∫ t in a s..b s,h (s,t)| ≤o*(b s-a s):=by
    have h0:=norm_integral_le_of_norm_le_const (C:=o)
     (a:=a s) (b:=b s) (f:=fun t=>h (s,t)) fun t l=>by
      rw[Set.uIoc_of_le (i s hs).1]at l;rw[cV];exact hM0.2 (s,t) ⟨hs,l.1.le,l.2⟩
    simpa[abs_of_nonneg (sub_nonneg.mpr (i s hs).1)]using h0
   have n0: |∫ t in a d..b d,h (d,t)| ≤o*(b d-a d):=by
    have h0:=norm_integral_le_of_norm_le_const (C:=o)
     (a:=a d) (b:=b d) (f:=fun t=>h (d,t)) fun t l=>by
      rw[Set.uIoc_of_le (i d e).1]at l;rw[cV];exact hM0.2 (d,t) ⟨e,l.1.le,l.2⟩
    simpa[abs_of_nonneg (sub_nonneg.mpr (i d e).1)]using h0
   have a3: |(∫ t in a s..b s,h (s,t))-(∫ t in a d..b d,h (d,t))| ≤o*(|a s-a d| + |b s-b d|):=
    yP (abs_sub _ _) (by nlinarith[hM0.1])
   linarith
private lemma ku(Y:O)(F:ut (uV Y))(af:tB F.ey (qR Y))(a0:((∀s∈Icc (3/20:O) (4/20),
   ∃c:Z,c≠0∧F.li ⟨-1+qI s,Y+s⟩=c•(-u1).mulVec (F.li ⟨1-qI s,Y+s⟩))∧
   (∀s∈Icc (3/20:O) (4/20),∃c:Z,c≠0∧F.li ⟨-1+qI s,Y+2-s⟩=c•(-uB).mulVec (F.li ⟨1-qI s,Y+2-s⟩)))∨
  ((∀s∈Icc (3/20:O) (4/20),∃c:Z,c≠0∧F.li ⟨-1+qI s,Y+s⟩=c•(-uB).mulVec (F.li ⟨1-qI s,Y+s⟩))∧
   (∀s∈Icc (3/20:O) (4/20),∃c:Z,c≠0∧F.li ⟨-1+qI s,Y+2-s⟩=c•(-u1).mulVec (F.li ⟨1-qI s,Y+2-s⟩)))):
 (1/1000:O)≤∫ z in qR Y,F.ey z:=by
 have ah:∀(x y px py:O),(x-px)^2+(y-py)^2=‖(⟨x,y⟩:Z)-((px:Z)+I*(py:Z))‖^2:=by
  intro x y px py;rw[←xC,gE];simp;ring
 have d:∀(x y px py r:O),0≤r→ r^2<(x-px)^2+(y-py)^2→ r<‖(⟨x,y⟩:Z)-((px:Z)+I*(py:Z))‖:=by
  intro x y px py r hr bo;rw[ah]at bo;nlinarith[zO ((⟨x,y⟩:Z)-((px:Z)+I*(py:Z)))]
 have h:∀s∈Icc (3/20:O) (4/20),∀x∈Icc (-1+qI s) (1-qI s),(⟨x,Y+s⟩:Z)∈uV Y:=by
  intro s l x hx;obtain⟨ak,al,_⟩:=qW l;rcases l with⟨a9,ba⟩;rcases hx with⟨bp,bq⟩
  have h8:(1/8:O)^2=1/64:=(by norm_num);have a1:(1/64:O)<s^2:=by nlinarith
  have ap:(1/64:O)<(2-s)^2:=by nlinarith
  refine⟨by
   rw[abs_lt];constructor<;>linarith,by linarith,by linarith,
   by
    simpa using d x (Y+s) (-1) Y (1/8) (by norm_num)
     (by rw[h8,show Y+s-Y=s by ring];linarith[yU (x - -1)]),
   by
    simpa using d x (Y+s) 1 Y (1/8) (by norm_num)
     (by rw[h8,show Y+s-Y=s by ring];linarith[yU (x-1)]),
   by
    simpa using d x (Y+s) (-1) (Y+2) (1/8) (by norm_num)
     (by
      rw[h8,show(Y+s-(Y+2))^2=(2-s)^2 by ring]
      linarith[yU (x - -1)]),
   by
    simpa using d x (Y+s) 1 (Y+2) (1/8) (by norm_num)
     (by
      rw[h8,show(Y+s-(Y+2))^2=(2-s)^2 by ring]
      linarith[yU (x-1)])⟩
 have i:∀s∈Icc (3/20:O) (4/20),∀x∈Icc (-1+qI s) (1-qI s),(⟨x,Y+2-s⟩:Z)∈uV Y:=by
  intro s l x hx;obtain⟨ak,al,_⟩:=qW l;rcases l with⟨a9,ba⟩;rcases hx with⟨bp,bq⟩
  have h8:(1/8:O)^2=1/64:=(by norm_num);have a1:(1/64:O)<s^2:=by nlinarith
  have ap:(1/64:O)<(2-s)^2:=by nlinarith
  refine⟨by
   rw[abs_lt];constructor<;>linarith,by linarith,by linarith,
   by
    simpa using d x (Y+2-s) (-1) Y (1/8) (by norm_num)
     (by rw[h8,show Y+2-s-Y=2-s by ring];linarith[yU (x - -1)]),
   by
    simpa using d x (Y+2-s) 1 Y (1/8) (by norm_num)
     (by rw[h8,show Y+2-s-Y=2-s by ring];linarith[yU (x-1)]),
   by
    simpa using d x (Y+2-s) (-1) (Y+2) (1/8) (by norm_num)
     (by
      rw[h8,show(Y+2-s-(Y+2))^2=s^2 by ring]
      linarith[yU (x - -1)]),
   by
    simpa using d x (Y+2-s) 1 (Y+2) (1/8) (by norm_num)
     (by
      rw[h8,show(Y+2-s-(Y+2))^2=s^2 by ring]
      linarith[yU (x-1)])⟩
 have j:∀s∈Icc (3/20:O) (4/20),∀y∈Icc (Y+s) (Y+2-s),(⟨1-qI s,y⟩:Z)∈uV Y:=by
  intro s l y hy;obtain⟨ak,al,_⟩:=qW l;rcases l with⟨a9,ba⟩;rcases hy with⟨b3,b4⟩
  have h8:(1/8:O)^2=1/64:=(by norm_num);have br:(1/64:O)<qI s^2:=by nlinarith
  have bh:(1/64:O)<(2-qI s)^2:=by nlinarith
  refine⟨by
   rw[abs_lt];constructor<;>linarith,by linarith,by linarith,
   by
    simpa using d (1-qI s) y (-1) Y (1/8) (by norm_num)
     (by rw[h8,show 1-qI s - -1=2-qI s by ring];linarith[yU (y-Y)]),
   by
    simpa using d (1-qI s) y 1 Y (1/8) (by norm_num)
     (by
      rw[h8,show(1-qI s-1)^2=qI s^2 by ring]
      linarith[yU (y-Y)]),
   by
    simpa using d (1-qI s) y (-1) (Y+2) (1/8) (by norm_num)
     (by
      rw[h8,show 1-qI s - -1=2-qI s by ring]
      linarith[yU (y-(Y+2))]),
   by
    simpa using d (1-qI s) y 1 (Y+2) (1/8) (by norm_num)
     (by
      rw[h8,show(1-qI s-1)^2=qI s^2 by ring]
      linarith[yU (y-(Y+2))])⟩
 have o:qR Y⊆uV Y:=fun z ⟨h1,h2,h3,h4,h5,h6,h7⟩=>
  ⟨h1,h2,h3,by linarith,by linarith,by linarith,by linarith⟩
 let J:O:=∫ z in qR Y,F.ey z
 have bs:0≤J:=setIntegral_nonneg (pt Y).measurableSet fun z hz=>F.en z (o hz)
 let IA:O→O:=fun s=>∫ x in (-1+qI s)..(1-qI s),sqrt (F.ey ⟨x,Y+s⟩)
 let IB:O→O:=fun s=>∫ x in (-1+qI s)..(1-qI s),sqrt (F.ey ⟨x,Y+2-s⟩)
 let IC:O→O:=fun s=>∫ y in (Y+s)..(Y+2-s),sqrt (F.ey ⟨1-qI s,y⟩)
 have bu:∀s∈Icc (3/20:O) (4/20),1≤IA s+IB s+2*IC s:=by
  intro s l;obtain⟨ak,al,_⟩:=qW l
  have am:uo (F.li ⟨-1+qI s,Y+s⟩) (F.li ⟨1-qI s,Y+s⟩)≤IA s:=by
   have:=uU F (show -1+qI s≤1-qI s by linarith)
    (fun x=>⟨x,Y+s⟩) 1
    (fun x=>by
     have ab:(fun x':O=>(⟨x',Y+s⟩:Z))=fun x':O=>(x':Z)+I*((Y+s:O):Z):=by funext x';apply xW<;>simp
     rw[ab]
     simpa using aI.hasDerivAt.add_const (I*((Y+s:O):Z)))
    (fun x hx=>h s l x hx)
   simpa[IA]using this
  have an:uo (F.li ⟨-1+qI s,Y+2-s⟩) (F.li ⟨1-qI s,Y+2-s⟩)≤IB s:=by
   have:=uU F (show -1+qI s≤1-qI s by linarith)
    (fun x=>⟨x,Y+2-s⟩) 1
    (fun x=>by
     have ab:(fun x':O=>(⟨x',Y+2-s⟩:Z))=fun x':O=>(x':Z)+I*((Y+2-s:O):Z):=by
      funext x';apply xW<;>simp
     rw[ab]
     simpa using aI.hasDerivAt.add_const (I*((Y+2-s:O):Z)))
    (fun x hx=> i s l x hx)
   simpa[IB]using this
  have bv:uo (F.li ⟨1-qI s,Y+s⟩) (F.li ⟨1-qI s,Y+2-s⟩)≤IC s:=by
   have:=uU F (show Y+s≤Y+2-s by linarith[l.2])
    (fun y=>⟨1-qI s,y⟩) I
    (fun y=>by
     have ab:(fun y':O=>(⟨1-qI s,y'⟩:Z))=fun y':O=>((1-qI s:O):Z)+(y':Z)*I:=by
      funext y';apply xW<;>simp
     rw[ab]
     simpa using(aI.hasDerivAt.mul_const I).const_add ((1-qI s:O):Z))
    (fun y hy=>j s l y hy)
   simpa[IC]using this
  set u:=F.li ⟨1-qI s,Y+s⟩;set v:=F.li ⟨1-qI s,Y+2-s⟩
  have hu:u≠0:=F.ln _ (h s l (1-qI s) ⟨by linarith,gX _⟩)
  have hv:v≠0:=F.ln _ (i s l (1-qI s) ⟨by linarith,gX _⟩);rcases a0 with⟨hA,hB⟩ | ⟨hB,hA⟩
  · rcases hA s l with⟨ca,a2,a3⟩
    obtain⟨cb,a4,a5⟩:=hB s l;rw[a3,uE a2,pp]at am;rw[a5,uE a4,pp]at an;linarith[oz hu hv]
  · rcases hA s l with⟨ca,a2,a3⟩
    obtain⟨cb,a4,a5⟩:=hB s l;rw[a3,uE a2,pp]at an;rw[a5,uE a4,pp]at am;have:=oz hv hu
    rw[pp v u]at this;linarith
 let EA:O→O:=fun s=>∫ x in (-1+qI s)..(1-qI s),F.ey ⟨x,Y+s⟩
 let EB:O→O:=fun s=>∫ x in (-1+qI s)..(1-qI s),F.ey ⟨x,Y+2-s⟩
 let EC:O→O:=fun s=>∫ y in (Y+s)..(Y+2-s),F.ey ⟨1-qI s,y⟩
 have aw:∀s∈Icc (3/20:O) (4/20),IA s^2≤2*EA s:=by
  intro s l;obtain⟨ak,al,_⟩:=qW l
  have ae:tA (fun x:O=>sqrt (F.ey ⟨x,Y+s⟩)) (Icc (-1+qI s) (1-qI s)):=(F.ec.comp (by
    have:Continuous (fun x:O=>(⟨x,Y+s⟩:Z)):=by
     have ab:(fun x:O=>(⟨x,Y+s⟩:Z))=fun x:O=>(x:Z)+I*((Y+s:O):Z):=by funext x;apply xW<;>simp
     rw[ab];fun_prop
    exact this.continuousOn) (h s l)).sqrt
  have ao:=uf (show -1+qI s≤1-qI s by linarith) ae
  have w:∫ x in (-1+qI s)..(1-qI s),(sqrt (F.ey ⟨x,Y+s⟩))^2=EA s:= integral_congr fun x hx=>by
   rw[eY (by linarith)]at hx;exact sq_sqrt (F.en _ (h s l x hx))
  rw[w]at ao;have bl:0≤EA s:= integral_nonneg (by linarith) fun x hx=>F.en _ (h s l x hx)
  nlinarith
 have ax:∀s∈Icc (3/20:O) (4/20),IB s^2≤2*EB s:=by
  intro s l;obtain⟨ak,al,_⟩:=qW l
  have ae:tA (fun x:O=>sqrt (F.ey ⟨x,Y+2-s⟩)) (Icc (-1+qI s) (1-qI s)):=(F.ec.comp (by
    have:Continuous (fun x:O=>(⟨x,Y+2-s⟩:Z)):=by
     have ab:(fun x:O=>(⟨x,Y+2-s⟩:Z))=fun x:O=>(x:Z)+I*((Y+2-s:O):Z):=by funext x;apply xW<;>simp
     rw[ab];fun_prop
    exact this.continuousOn) (i s l)).sqrt
  have ao:=uf (show -1+qI s≤1-qI s by linarith) ae
  have w:∫ x in (-1+qI s)..(1-qI s),(sqrt (F.ey ⟨x,Y+2-s⟩))^2=EB s:= integral_congr fun x hx=>by
    rw[eY (by linarith)]at hx;exact sq_sqrt (F.en _ (i s l x hx))
  rw[w]at ao;have bm:0≤EB s:= integral_nonneg (by linarith) fun x hx=>F.en _ (i s l x hx)
  nlinarith
 have ay:∀s∈Icc (3/20:O) (4/20),IC s^2≤2*EC s:=by
  intro s l
  have ae:tA (fun y:O=>sqrt (F.ey ⟨1-qI s,y⟩)) (Icc (Y+s) (Y+2-s)):=(F.ec.comp (by
    have:Continuous (fun y:O=>(⟨1-qI s,y⟩:Z)):=by
     have ab:(fun y:O=>(⟨1-qI s,y⟩:Z))=fun y:O=>((1-qI s:O):Z)+(y:Z)*I:=by funext y;apply xW<;>simp
     rw[ab];fun_prop
    exact this.continuousOn) (j s l)).sqrt
  have ao:=uf (show Y+s≤Y+2-s by linarith[l.2]) ae
  have w:∫ y in (Y+s)..(Y+2-s),(sqrt (F.ey ⟨1-qI s,y⟩))^2=EC s:= integral_congr fun y hy=>by
   rw[eY (by linarith[l.2])]at hy;exact sq_sqrt (F.en _ (j s l y hy))
  rw[w]at ao;have bn:0≤EC s:= integral_nonneg (by linarith[l.2]) fun y hy=>F.en _ (j s l y hy)
  nlinarith[l.1]
 have e:Continuous qI:=continuous_sqrt.comp (zM.sub (continuous_pow 2))
 have D:Continuous (fun p:O×O=>(⟨p.1,p.2⟩:Z)):=equivRealProdCLM.symm.continuous
 have aJ:Continuous (fun p:O×O=>(⟨p.2,Y+p.1⟩:Z)):=D.comp (aP.prodMk (zM.add aO))
 have aU:Continuous (fun p:O×O=>(⟨p.2,Y+2-p.1⟩:Z)):=D.comp (aP.prodMk (zM.sub aO))
 have aV:Continuous (fun p:O×O=>(⟨1-qI p.1,p.2⟩:Z)):=D.comp ((zM.sub (e.comp aO)).prodMk aP)
 have H:tA IA (Icc (3/20:O) (4/20)):=uN Y (fun p=>⟨p.2,Y+p.1⟩) (fun s=> -1+qI s) (fun s=>1-qI s)
   (fun z=>sqrt (F.ey z)) F.ec.sqrt aJ
   (zM.add e).continuousOn (zM.sub e).continuousOn
   fun s l=>⟨by linarith[(qW l).2.1],h s l⟩
 have Q:tA IB (Icc (3/20:O) (4/20)):=uN Y (fun p=>⟨p.2,Y+2-p.1⟩) (fun s=> -1+qI s) (fun s=>1-qI s)
   (fun z=>sqrt (F.ey z)) F.ec.sqrt aU
   (zM.add e).continuousOn (zM.sub e).continuousOn
   fun s l=>⟨by linarith[(qW l).2.1],i s l⟩
 have aa:tA IC (Icc (3/20:O) (4/20)):=uN Y (fun p=>⟨1-qI p.1,p.2⟩) (fun s=>Y+s) (fun s=>Y+2-s)
   (fun z=>sqrt (F.ey z)) F.ec.sqrt aV
   (zM.add zN).continuousOn
   (zM.sub zN).continuousOn
   fun s l=>⟨by linarith[l.2],j s l⟩
 have ai:tA EA (Icc (3/20:O) (4/20)):=uN Y (fun p=>⟨p.2,Y+p.1⟩) (fun s=> -1+qI s) (fun s=>1-qI s)
   F.ey F.ec aJ
   (zM.add e).continuousOn (zM.sub e).continuousOn
   fun s l=>⟨by linarith[(qW l).2.1],h s l⟩
 have aj:tA EB (Icc (3/20:O) (4/20)):=uN Y (fun p=>⟨p.2,Y+2-p.1⟩) (fun s=> -1+qI s) (fun s=>1-qI s)
   F.ey F.ec aU
   (zM.add e).continuousOn (zM.sub e).continuousOn
   fun s l=>⟨by linarith[(qW l).2.1],i s l⟩
 have ac:tA EC (Icc (3/20:O) (4/20)):=uN Y (fun p=>⟨1-qI p.1,p.2⟩) (fun s=>Y+s) (fun s=>Y+2-s)
   F.ey F.ec aV
   (zM.add zN).continuousOn
   (zM.sub zN).continuousOn
   fun s l=>⟨by linarith[l.2],j s l⟩
 have ⟨bb,bc⟩:=oW Y F.ey (fun z hz=>F.en z (o hz)) af
 have bd:∫ s in (3/20:O)..(4/20),EC s≤(4/3)*J:=kk Y F.ey F.en af ac j o
 have be:∫ s in (3/20:O)..(4/20),IA s≤sqrt (J/10):=by
  have h1:=uf (by norm_num:(3/20:O)≤4/20) H
  have h2:∫ s in (3/20:O)..(4/20),IA s^2≤2*J:=by
   calc
    ∫ s in (3/20:O)..(4/20),IA s^2
     ≤∫ s in (3/20:O)..(4/20),2*EA s:= integral_mono_on (by norm_num)
       ((H.pow 2).intervalIntegrable_of_Icc (by norm_num))
       ((ai.const_mul 2).intervalIntegrable_of_Icc (by norm_num)) aw
    _=2*∫ s in (3/20:O)..(4/20),EA s:= intervalIntegral.integral_const_mul 2 _
    _≤2*J:=by linarith
  exact le_sqrt_of_sq_le (by linarith)
 have bf:∫ s in (3/20:O)..(4/20),IB s≤sqrt (J/10):=by
  have h1:=uf (by norm_num:(3/20:O)≤4/20) Q
  have h2:∫ s in (3/20:O)..(4/20),IB s^2≤2*J:=by
   calc
    ∫ s in (3/20:O)..(4/20),IB s^2
     ≤∫ s in (3/20:O)..(4/20),2*EB s:= integral_mono_on (by norm_num)
       ((Q.pow 2).intervalIntegrable_of_Icc (by norm_num))
       ((aj.const_mul 2).intervalIntegrable_of_Icc (by norm_num)) ax
    _=2*∫ s in (3/20:O)..(4/20),EB s:= intervalIntegral.integral_const_mul 2 _
    _≤2*J:=by linarith
  exact le_sqrt_of_sq_le (by linarith)
 have bg:∫ s in (3/20:O)..(4/20),IC s≤sqrt (4*J/30):=by
  have h1:=uf (by norm_num:(3/20:O)≤4/20) aa
  have h2:∫ s in (3/20:O)..(4/20),IC s^2≤(8/3)*J:=by
   calc
    ∫ s in (3/20:O)..(4/20),IC s^2
     ≤∫ s in (3/20:O)..(4/20),2*EC s:= integral_mono_on (by norm_num)
       ((aa.pow 2).intervalIntegrable_of_Icc (by norm_num))
       ((ac.const_mul 2).intervalIntegrable_of_Icc (by norm_num)) ay
    _=2*∫ s in (3/20:O)..(4/20),EC s:= intervalIntegral.integral_const_mul 2 _
    _≤(8/3)*J:=by linarith
  exact le_sqrt_of_sq_le (by linarith)
 have b0:(1/20:O)≤(∫ s in (3/20:O)..(4/20),IA s)+(∫ s in (3/20:O)..(4/20),IB s)+
  2*(∫ s in (3/20:O)..(4/20),IC s):=by
  have iA:=H.intervalIntegrable_of_Icc (μ:=wI) (by norm_num)
  have iB:=Q.intervalIntegrable_of_Icc (μ:=wI) (by norm_num)
  have iC:=aa.intervalIntegrable_of_Icc (μ:=wI) (by norm_num)
  have hm:= integral_mono_on (by norm_num:(3/20:O)≤4/20)
   intervalIntegrable_const ((iA.add iB).add (iC.const_mul 2)) bu
  rw[intervalIntegral.integral_const,gD,intervalIntegral.integral_add (iA.add iB) (iC.const_mul 2),
   intervalIntegral.integral_add iA iB,intervalIntegral.integral_const_mul]at hm
  linarith
 have b8:sqrt (4*J/30)≤(4/3)*sqrt (J/10):=by
  rw[show(4/3:O)=sqrt (16/9)by
   rw[show(16/9:O)=(4/3)^2 by norm_num,sqrt_sq (by norm_num)],
   ←Real.sqrt_mul (by norm_num)]
  exact sqrt_le_sqrt (by linarith)
 have b2:(1/20:O)≤(14/3)*sqrt (J/10):=(by linarith);have bB:(3/280:O)≤sqrt (J/10):=by linarith
 have b9:(3/280:O)^2≤J/10:=by
  have:=mul_self_le_mul_self (by norm_num:(0:O)≤3/280) bB;rw[←sq,←sq,sq_sqrt (by positivity)]at this
  exact this
 linarith
private def uX(d e:Z→O)(z:Z):O:=deriv (fun x:O=>d ⟨x,z.im⟩) z.re+deriv (fun y:O=>e ⟨z.re,y⟩) z.im
private def jr(u:Z→O)(z:Z):O:=deriv (fun x:O=>u ⟨x,z.im⟩) z.re
private def js(u:Z→O)(z:Z):O:=deriv (fun y:O=>u ⟨z.re,y⟩) z.im
private lemma uu(c:Z){e i:O}(ao:0<e) (hr:e< i) {u:Z→O} {U:aB}(hU:sB U) (am:{w:Z|e≤‖w-c‖∧‖w-c‖≤ i}⊆U)
 (hu:zD 2 u U) {o:O→O} (ay:ContDiff O 1 o):
 let j:Z→O:=(fun w=>o ‖w-c‖*jr u w);let l:Z→O:=fun w=>o ‖w-c‖*js u w
 let aa:O→O→O:=fun r d=>deriv (fun s:O=>u (c+⟨s*cos d,s*sin d⟩)) r
 tB (uX j l) {w:Z|e<‖w-c‖∧‖w-c‖< i}∧
 (∫ w in {w:Z|e<‖w-c‖∧‖w-c‖< i},uX j l w)= i*o i*(∫ d in (-pi)..Real.pi,aa i d) -
  e*o e*(∫ d in (-pi)..Real.pi,aa e d):=by
 intro j l aa;let P:O→O→Z:=fun r d=>c+⟨r*cos d,r*sin d⟩
 have ab:∀{r:O} (d:O),0<r→‖P r d-c‖=r:=by
  intro r d ba;have h1:P r d-c=⟨r*cos d,r*sin d⟩:=zV _ _
  have az:‖P r d-c‖^2=r^2:=by rw[h1,←xC,gE];dsimp;linear_combination r^2*eK d
  rw[←eM (norm_nonneg (P r d-c)),az,eM ba.le]
 have Y:∀r∈Icc e i,∀d:O,P r d∈U:=fun r J d=>
  am (by change e≤‖P r d-c‖∧‖P r d-c‖≤ i;rw[ab d (lt_of_lt_of_le ao J.1)];exact J)
 let D:Z→(Z→L[O] O):=sA O u;have ah:tA D U:=(hu.continuousOn_fderiv_of_isOpen hU (by norm_num))
 have ac:∀w∈U,tL D w:=fun w hw=>
  (((hu.contDiffAt (hU.mem_nhds hw)).fderiv_right (m:=1) (by norm_num)).differentiableAt
   bY)
 have ai:∀w∈U,tL u w:=fun w hw=>(hu.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)
 have b4:∀w∈U,sA O D w I 1=sA O D w 1 I:=fun w hw=>
  (ContDiffAt.isSymmSndFDerivAt (n:=2) (hu.contDiffAt (hU.mem_nhds hw)) (by simp)).eq
   I 1
 have bb:=ui;have bc:=uj
 have cn:∀w∈U,jr u w=D w 1:=fun w hw=>by
  have b5:HasFDerivAt u (D w) ⟨w.re,w.im⟩:=by rw[eta];exact(ai w hw).hasFDerivAt
  exact(b5.comp_hasDerivAt w.re (bb w.re w.im)).deriv
 have co:∀w∈U,js u w=D w I:=fun w hw=>by
  have b5:HasFDerivAt u (D w) ⟨w.re,w.im⟩:=by rw[eta];exact(ai w hw).hasFDerivAt
  exact(b5.comp_hasDerivAt w.im (bc w.re w.im)).deriv
 have bd:∀w:Z,w≠c→HasDerivAt (fun x:O=>‖(⟨x,w.im⟩:Z)-c‖) ((w.re-c.re)/‖w-c‖) w.re:=by
  intro w aq;have ar:0<‖w-c‖:=rD.mpr (xU.mpr aq)
  have b6:(fun x:O=>‖(⟨x,w.im⟩:Z)-c‖)=fun x:O=>sqrt ((x-c.re)^2+(w.im-c.im)^2):=by
   funext x;have:‖(⟨x,w.im⟩:Z)-c‖^2=(x-c.re)^2+(w.im-c.im)^2:=by rw[←xC,gE];simp;ring
   rw[←this,eM (norm_nonneg _)]
  have az:(w.re-c.re)^2+(w.im-c.im)^2=‖w-c‖^2:=(by rw[←xC,gE];simp;ring);rw[b6]
  have h1:HasDerivAt (fun x:O=>(x-c.re)^2+(w.im-c.im)^2) (2*(w.re-c.re)) w.re:=by
   simpa using((dT w.re).sub_const c.re).pow 2 |>.add_const ((w.im-c.im)^2)
  have h2:=h1.sqrt (by rw[az];exact wS (wP ar));exact h2.congr_deriv (by rw[az,eM ar.le];ring)
 have be:∀w:Z,w≠c→HasDerivAt (fun y:O=>‖(⟨w.re,y⟩:Z)-c‖) ((w.im-c.im)/‖w-c‖) w.im:=by
  intro w aq;have ar:0<‖w-c‖:=rD.mpr (xU.mpr aq)
  have b6:(fun y:O=>‖(⟨w.re,y⟩:Z)-c‖)=fun y:O=>sqrt ((w.re-c.re)^2+(y-c.im)^2):=by
   funext y;have:‖(⟨w.re,y⟩:Z)-c‖^2=(w.re-c.re)^2+(y-c.im)^2:=by rw[←xC,gE];simp;ring
   rw[←this,eM (norm_nonneg _)]
  have az:(w.re-c.re)^2+(w.im-c.im)^2=‖w-c‖^2:=(by rw[←xC,gE];simp;ring);rw[b6]
  have h1:HasDerivAt (fun y:O=>(w.re-c.re)^2+(y-c.im)^2) (2*(w.im-c.im)) w.im:=by
   simpa using((dT w.im).sub_const c.im).pow 2 |>.const_add ((w.re-c.re)^2)
  have h2:=h1.sqrt (by rw[az];exact wS (wP ar));exact h2.congr_deriv (by rw[az,eM ar.le];ring)
 have an:∀w∈U,w≠c→uX j l w=deriv o ‖w-c‖*(((w.re-c.re)*D w 1+(w.im-c.im)*D w I)/‖w-c‖)+
   o ‖w-c‖*(sA O D w 1 1+sA O D w I I):=by
  intro w hw aq;have b0:HasDerivAt o (deriv o ‖w-c‖) ‖w-c‖:=(ay.differentiable bY ‖w-c‖).hasDerivAt
  have cS:HasDerivAt (fun x:O=>j ⟨x,w.im⟩) (deriv o ‖w-c‖*((w.re-c.re)/‖w-c‖)*D w 1+
    o ‖w-c‖*sA O D w 1 1) w.re:=by
   have b8:(fun x:O=>j ⟨x,w.im⟩)=ᶠ[nhds w.re] fun x:O=>o ‖(⟨x,w.im⟩:Z)-c‖*D ⟨x,w.im⟩ 1:=by
    obtain⟨δ,b9,hb⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds hw);refine sD.mpr ⟨δ,b9,fun x hx=> ?_⟩
    have hm:(⟨x,w.im⟩:Z)∈U:=hb (by
     rw[rZ,yK];have:(⟨x,w.im⟩:Z)-w=((x-w.re:O):Z):=by apply xW<;>simp
     rw[this,wJ];simpa[dist_eq]using hx)
    dsimp[j];rw[cn _ hm]
   have ca:HasFDerivAt D (sA O D w) ⟨w.re,w.im⟩:=by rw[eta];exact(ac w hw).hasFDerivAt
   have c1:HasDerivAt (fun x:O=>D ⟨x,w.im⟩ 1) (sA O D w 1 1) w.re:=
    (apply O O (1:Z)).hasFDerivAt.comp_hasDerivAt w.re (ca.comp_hasDerivAt w.re (bb w.re w.im))
   have hηd':HasDerivAt o (deriv o ‖w-c‖) ‖(⟨w.re,w.im⟩:Z)-c‖:=by rw[eta];exact b0
   have cp:HasDerivAt (fun x:O=>o ‖(⟨x,w.im⟩:Z)-c‖) (deriv o ‖w-c‖*((w.re-c.re)/‖w-c‖)) w.re:=
    hηd'.comp w.re (bd w aq)
   exact((cp.mul c1).congr_of_eventuallyEq b8).congr_deriv (by rw[eta])
  have c2:HasDerivAt (fun y:O=>l ⟨w.re,y⟩) (deriv o ‖w-c‖*((w.im-c.im)/‖w-c‖)*D w I+
    o ‖w-c‖*sA O D w I I) w.im:=by
   have b8:(fun y:O=>l ⟨w.re,y⟩)=ᶠ[nhds w.im] fun y:O=>o ‖(⟨w.re,y⟩:Z)-c‖*D ⟨w.re,y⟩ I:=by
    obtain⟨δ,b9,hb⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds hw);refine sD.mpr ⟨δ,b9,fun y hy=> ?_⟩
    have hm:(⟨w.re,y⟩:Z)∈U:=hb (by
     rw[rZ,yK];have:(⟨w.re,y⟩:Z)-w=I*((y-w.im:O):Z):=by apply xW<;>simp
     rw[this,sE,norm_I,cA,wJ]
     simpa[dist_eq]using hy)
    dsimp[l];rw[co _ hm]
   have ca:HasFDerivAt D (sA O D w) ⟨w.re,w.im⟩:=by rw[eta];exact(ac w hw).hasFDerivAt
   have c3:HasDerivAt (fun y:O=>D ⟨w.re,y⟩ I) (sA O D w I I) w.im:=
    (apply O O I).hasFDerivAt.comp_hasDerivAt w.im (ca.comp_hasDerivAt w.im (bc w.re w.im))
   have hηd':HasDerivAt o (deriv o ‖w-c‖) ‖(⟨w.re,w.im⟩:Z)-c‖:=by rw[eta];exact b0
   have cq:HasDerivAt (fun y:O=>o ‖(⟨w.re,y⟩:Z)-c‖) (deriv o ‖w-c‖*((w.im-c.im)/‖w-c‖)) w.im:=
    hηd'.comp w.im (be w aq)
   exact((cq.mul c3).congr_of_eventuallyEq b8).congr_deriv (by rw[eta])
  unfold uX;rw[cS.deriv,c2.deriv];ring
 let K:aB:={w:Z|e≤‖w-c‖∧‖w-c‖≤ i};let A:aB:={w:Z|e<‖w-c‖∧‖w-c‖< i}
 have bf:IsCompact K:=(zL c i).of_isClosed_subset ((isClosed_le zM (aQ.comp (zN.sub zM))).inter
    (isClosed_le (aQ.comp (zN.sub zM)) zM))
   fun w hw=>by rw[eA,yK];exact hw.2
 have ad:tA (sA O D) U:=
  (hu.fderiv_of_isOpen hU (m:=1) (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
 have a0:Continuous (deriv o):=ay.continuous_deriv le_rfl
 have au:tA (uX j l) K:=by
  have aA:tA (fun w:Z=>deriv o ‖w-c‖*(((w.re-c.re)*D w 1+(w.im-c.im)*D w I)/‖w-c‖)+
   o ‖w-c‖*(sA O D w 1 1+sA O D w I I)) K:=by
   have aj:tA (fun w:Z=>‖w-c‖) K:=(zN.sub zM).norm.continuousOn
   have cb:∀w∈K,‖w-c‖≠0:=fun w hw=>wS (zR ao hw.1)
   have c4:tA (fun w=>D w 1) K:=((apply O O (1:Z)).continuous.comp_continuousOn (ah.mono am))
   have c5:tA (fun w=>D w I) K:=((apply O O I).continuous.comp_continuousOn (ah.mono am))
   have c6:tA (fun w=>sA O D w 1 1) K:=(apply O O (1:Z)).continuous.comp_continuousOn
     ((apply O (Z→L[O] O) (1:Z)).continuous.comp_continuousOn (ad.mono am))
   have c7:tA (fun w=>sA O D w I I) K:=(apply O O I).continuous.comp_continuousOn
     ((apply O (Z→L[O] O) I).continuous.comp_continuousOn (ad.mono am))
   exact((a0.comp_continuousOn aj).mul (((((continuous_re.continuousOn.sub yA).mul c4).add
     ((continuous_im.continuousOn.sub yA).mul c5)).div
     aj cb))).add ((ay.continuous.comp_continuousOn aj).mul (c6.add c7))
  refine aA.congr fun w hw=>an w (am hw) fun he=> ?_
  have h1:e≤‖w-c‖:=hw.1;rw[he,cH,gC]at h1;linarith
 have bu:tB (uX j l) A:=(au.integrableOn_compact bf).mono_set fun w hw=>⟨hw.1.le,hw.2.le⟩
 refine⟨bu,?_⟩;let eR:O→Z:=(fun d=>⟨cos d,sin d⟩);let eT:O→Z:=fun d=>⟨-sin d,cos d⟩
 have bg:∀r d:O,HasDerivAt (fun s:O=>P s d) (eR d) r:=fun r d=>by
  have bh:(fun s:O=>P s d)=fun s:O=>c+(s:Z)*eR d:=by funext s;apply xW<;>simp[P,eR]
  rw[bh];simpa using(aI.hasDerivAt.mul_const (eR d)).const_add c
 have cc:∀r d:O,HasDerivAt (fun φ=>P r φ) ((r:O)•eT d) d:=fun r d=>by
  have hc:HasDerivAt (fun φ:O=>((r*cos φ:O):Z)) ((-(r*sin d):O):Z) d:=by
   have hd:=(hasDerivAt_cos d).const_mul r;rw[mul_neg]at hd
   exact aI.hasFDerivAt.comp_hasDerivAt d hd
  have hs:HasDerivAt (fun φ:O=>((r*sin φ:O):Z)*I) (((r*cos d:O):Z)*I) d:=by
   have hd:=(hasDerivAt_sin d).const_mul r;exact(aI.hasFDerivAt.comp_hasDerivAt d hd).mul_const I
  have bh:(fun φ:O=>P r φ)=fun φ=>c+(((r*cos φ:O):Z)+((r*sin φ:O):Z)*I):=by
   funext φ;dsimp only[P];congr 1;exact(re_add_im _).symm
  rw[bh]
  exact((hc.add hs).const_add c).congr_deriv (by
   rw[real_smul];apply xW<;>simp only[eT,add_re,add_im,mul_re,mul_im,
     ofReal_re,ofReal_im,I_re,I_im]<;>ring)
 have af:∀r∈Icc e i,∀d:O,aa r d=D (P r d) (eR d):=fun r J d=>
  ((ai _ (Y r J d)).hasFDerivAt.comp_hasDerivAt r (bg r d)).deriv
 let Fr:O→O→O:=fun r d=>
  (r*deriv o r+o r)*D (P r d) (eR d)+
  r*o r*sA O D (P r d) (eR d) (eR d)
 let Ft:O→O→O:=fun r d=>o r*(-D (P r d) (eR d)+r*sA O D (P r d) (eT d) (eT d))
 have aH:∀r∈Icc e i,∀d:O,HasDerivAt (fun s=>s*o s*D (P s d) (eR d)) (Fr r d) r:=by
  intro r J d
  have h1:HasDerivAt (fun s:O=>s*o s) (1*o r+r*deriv o r) r:=
   (dT r).mul (ay.differentiable bY r).hasDerivAt
  have h2:HasDerivAt (fun s:O=>D (P s d) (eR d)) (sA O D (P r d) (eR d) (eR d)) r:=
   (apply O O (eR d)).hasFDerivAt.comp_hasDerivAt r
    ((ac _ (Y r J d)).hasFDerivAt.comp_hasDerivAt r (bg r d))
  exact(h1.mul h2).congr_deriv (by dsimp only[Fr];ring)
 have aJ:∀r∈Icc e i,∀d:O,HasDerivAt (fun φ=>o r*D (P r φ) (eT φ)) (Ft r d) d:=by
  intro r J d
  have ce:HasDerivAt eT (-eR d) d:=by
   have hc:HasDerivAt (fun φ:O=>((-sin φ:O):Z)) ((-cos d:O):Z) d:=
    aI.hasFDerivAt.comp_hasDerivAt d (hasDerivAt_sin d).neg
   have hs:HasDerivAt (fun φ:O=>((cos φ:O):Z)*I) (((-sin d:O):Z)*I) d:=
    (aI.hasFDerivAt.comp_hasDerivAt d (hasDerivAt_cos d)).mul_const I
   have bh:eT=fun φ=>((-sin φ:O):Z)+((cos φ:O):Z)*I:=by funext φ;exact(re_add_im (eT φ)).symm
   rw[bh];exact(hc.add hs).congr_deriv (by
    apply xW<;>simp only[eR,add_re,add_im,mul_re,mul_im,neg_re,neg_im,ofReal_re,ofReal_im,
      I_re,I_im]<;>ring)
  have cf:HasDerivAt (fun φ=>D (P r φ)) (sA O D (P r d) (r•eT d)) d:=
   (ac _ (Y r J d)).hasFDerivAt.comp_hasDerivAt d (cc r d)
  have cr:=(isBoundedBilinearMap_apply.hasFDerivAt (D (P r d),eT d)).comp_hasDerivAt d
   (cf.prodMk ce)
  exact(cr.const_mul (o r)).congr_deriv (by
   change o r*(D (P r d) (-eR d)+sA O D (P r d) (r•eT d) (eT d))=
    o r*(-D (P r d) (eR d)+r*sA O D (P r d) (eT d) (eT d))
   rw[map_neg,map_smul];rfl)
 have aU:∀r∈Icc e i,∀d:O,r*uX j l (P r d)=Fr r d+Ft r d:=by
  intro r J d;have ba:0<r:=zR ao J.1
  have aq:P r d≠c:=fun h=>by have:=ab d ba;rw[h,cH,gC]at this;linarith
  rw[an _ (Y r J d) aq,ab d ba];have c8:(P r d).re-c.re=r*cos d:=by simp[P]
  have c9:(P r d).im-c.im=r*sin d:=by simp[P]
  have cs:eR d=(cos d)•(1:Z)+(sin d)•I:=by simp only[real_smul,mul_one];exact(re_add_im (eR d)).symm
  have da:eT d=(-sin d)•(1:Z)+(cos d)•I:=by
   simp only[real_smul,mul_one];exact(re_add_im (eT d)).symm
  set H:=sA O D (P r d);have hs:=b4 _ (Y r J d)
  have cg:H (eR d) (eR d)+H (eT d) (eT d)=H 1 1+H I I:=by
   have h1:H (eR d) (eR d)=cos d^2*H 1 1+2*cos d*sin d*H 1 I+sin d^2*H I I:=by
    rw[cs];simp only[map_add,map_smul,add_apply,smul_apply,smul_eq_mul];rw[hs];ring
   have h2:H (eT d) (eT d)=sin d^2*H 1 1 - 2*cos d*sin d*H 1 I+cos d^2*H I I:=by
    rw[da];have a1:=map_add H ((-sin d)•(1:Z)) (cos d•I);rw[map_smul,map_smul]at a1
    rw[a1,add_apply,smul_apply,smul_apply,map_add,map_add,map_smul,map_smul,map_smul,map_smul,hs]
    set ct:O:=H 1 1;set ch:O:=H 1 I;set cu:O:=H I I
    change(-sin d)*((-sin d)*ct+cos d*ch)+cos d*((-sin d)*ch+cos d*cu)=
     sin d^2*ct-2*cos d*sin d*ch+cos d^2*cu
    ring
   rw[h1,h2];linear_combination (H 1 1+H I I)*eK d
  have cv:D (P r d) (eR d)=cos d*D (P r d) 1+sin d*D (P r d) I:=by
   rw[cs];simp only[map_add,map_smul,smul_eq_mul]
  dsimp[Fr,Ft];rw[c8,c9]
  have cw:(r*cos d*D (P r d) 1+r*sin d*D (P r d) I)/r=D (P r d) (eR d):=by
   rw[cv];field_simp[ne_of_gt ba]
  rw[cw];linear_combination r*o r*cg.symm
 have bv:∫ w in A,uX j l w=∫ z in {z:Z|e<‖z‖∧‖z‖< i},uX j l (c+z):=by
  let S0:aB:={z:Z|e<‖z‖∧‖z‖< i};have dj:(fun z:Z=>c+z) ⁻¹' A=S0:=by ext z;simp[A,S0]
  have h1:=MeasureTheory.integral_add_left_eq_self (fun w:Z=> indicator A (uX j l) w) (μ:=wI) c
  have bj:tC A:=((yJ zM (aQ.comp (zN.sub zM))).inter (yJ (aQ.comp (zN.sub zM)) zM)).measurableSet
  have bk:tC S0:=((yJ zM aQ).inter (yJ aQ zM)).measurableSet
  rw[←integral_indicator bj,←h1,←integral_indicator bk];congr 1;funext z;by_cases hz:z∈S0
  · have hc:c+z∈A:=(by simpa[A,S0]using hz);rw[gQ hc,gQ hz]
  · have hc:c+z∉A:=(by simpa[A,S0]using hz);rw[gR hc,gR hz]
 have cx:∫ z in {z:Z|e<‖z‖∧‖z‖< i},uX j l (c+z)=
  ∫ p in Ioo e i×ˢ Ioo (-pi) pi,p.1*uX j l (P p.1 p.2):=by
  let S0:aB:={z:Z|e<‖z‖∧‖z‖< i}
  let S1:Set (O×O):={q:O×O|e<sqrt (q.1^2+q.2^2)∧
   sqrt (q.1^2+q.2^2)< i}
  have db:tC S0:=((yJ zM aQ).inter (yJ aQ zM)).measurableSet
  have dp:tC S1:=((yJ zM (continuous_sqrt.comp ((aO.pow 2).add (aP.pow 2)))).inter
    (yJ (continuous_sqrt.comp ((aO.pow 2).add (aP.pow 2))) zM)).measurableSet
  have cl:∀q:O×O,‖(⟨q.1,q.2⟩:Z)‖=sqrt (q.1^2+q.2^2):=fun q=>by
   rw[←eM (norm_nonneg (⟨q.1,q.2⟩:Z)),←xC,gE];ring_nf
  have dc:=volume_preserving_equiv_real_prod.symm
  let G0:O×O→O:=fun q=> indicator S0 (fun z=>uX j l (c+z))
   (equivRealProd.symm q)
  have dd:= integral_comp_polarCoord_symm G0
  rw[←integral_indicator db,←dc.integral_comp' (indicator S0 fun z=>uX j l (c+z))]
  change ∫ q:O×O,G0 q=_;rw[←dd];have ci:tC (Ioo e i×ˢ Ioo (-pi) pi):=aK.prod aK
  have bw:Ioo e i×ˢ Ioo (-pi) pi⊆polarCoord.target:=fun p hp=>⟨yQ ao hp.1.1,hp.2⟩
  have a5:(∫ p in Ioo e i×ˢ Ioo (-pi) pi,p.1*uX j l (P p.1 p.2))=∫ p in polarCoord.target,
    indicator (Ioo e i×ˢ Ioo (-pi) pi) (fun p:O×O=>p.1*uX j l (P p.1 p.2)) p:=by
   rw[setIntegral_indicator ci,inter_eq_right.mpr bw]
  rw[a5];refine xQ polarCoord.open_target.measurableSet fun p hp=> ?_
  have de:0<p.1:=hp.1;have b2:‖(⟨p.1*cos p.2,p.1*sin p.2⟩:Z)‖=p.1:=by simpa[P]using ab p.2 de
  have bx:equivRealProd.symm (polarCoord.symm p)=(⟨p.1*cos p.2,p.1*sin p.2⟩:Z):=rfl
  change p.1•G0 (polarCoord.symm p)=_;simp only[G0,bx,smul_eq_mul]
  by_cases a2:p∈Ioo e i×ˢ Ioo (-pi) pi
  · have hz:(⟨p.1*cos p.2,p.1*sin p.2⟩:Z)∈S0:=(by change e<_∧_< i;rw[b2];exact a2.1);rw[gQ hz,gQ a2]
  · have hz:(⟨p.1*cos p.2,p.1*sin p.2⟩:Z)∉S0:=by
     change ¬(e<_∧_< i);rw[b2];intro h1;exact a2 ⟨h1,hp.2⟩
    rw[gR hz,gR a2,mul_zero]
 rw[bv,cx];let Q:Set (O×O):=Icc e i×ˢ Icc (-pi) pi;let Qo:Set (O×O):=Ioo e i×ˢ Ioo (-pi) pi
 have av:IsCompact Q:=aN.prod aN
 have aw:Continuous (fun p:O×O=>P p.1 p.2):=zM.add (equivRealProdCLM.symm.continuous.comp
   ((aO.mul (continuous_cos.comp aP)).prodMk (aO.mul (continuous_sin.comp aP))))
 have ak:Continuous eR:=equivRealProdCLM.symm.continuous.comp (continuous_cos.prodMk continuous_sin)
 have bm:Continuous eT:=equivRealProdCLM.symm.continuous.comp
   (continuous_sin.neg.prodMk continuous_cos)
 have aV:tA (fun p:O×O=>D (P p.1 p.2)) Q:=ah.comp aw.continuousOn fun p hp=>Y p.1 hp.1 p.2
 have bn:tA (fun p:O×O=>sA O D (P p.1 p.2)) Q:=ad.comp aw.continuousOn fun p hp=>Y p.1 hp.1 p.2
 have al:= isBoundedBilinearMap_apply (𝕜:=O) (E:=Z) (F:=O)
 have bo:= isBoundedBilinearMap_apply (𝕜:=O) (E:=Z) (F:=Z→L[O] O)
 have bp:tA (fun p:O×O=>Fr p.1 p.2) Q:=by
  have t1:tA (fun p:O×O=>(p.1*deriv o p.1+o p.1)*D (P p.1 p.2) (eR p.2)) Q:=
   (((aO.mul (a0.comp aO)).add (ay.continuous.comp aO)).continuousOn).mul
    (al.continuous.comp_continuousOn (aV.prodMk (ak.comp aP).continuousOn))
  have t2:tA (fun p:O×O=>p.1*o p.1*sA O D (P p.1 p.2) (eR p.2) (eR p.2)) Q:=
   ((aO.mul (ay.continuous.comp aO)).continuousOn).mul (al.continuous.comp_continuousOn
     ((bo.continuous.comp_continuousOn (bn.prodMk (ak.comp aP).continuousOn)).prodMk
      (ak.comp aP).continuousOn))
  exact t1.add t2
 have bq:tA (fun p:O×O=>Ft p.1 p.2) Q:=by
  have t1:tA (fun p:O×O=> -D (P p.1 p.2) (eR p.2)) Q:=(al.continuous.comp_continuousOn
    (aV.prodMk (ak.comp aP).continuousOn)).neg
  have t2:tA (fun p:O×O=>p.1*sA O D (P p.1 p.2) (eT p.2) (eT p.2)) Q:=aO.continuousOn.mul
    (al.continuous.comp_continuousOn ((bo.continuous.comp_continuousOn
      (bn.prodMk (bm.comp aP).continuousOn)).prodMk
      (bm.comp aP).continuousOn))
  exact((ay.continuous.comp aO).continuousOn).mul (t1.add t2)
 have ax:Qo⊆Q:=Set.prod_mono eZ eZ
 have cj:tB (fun p:O×O=>Fr p.1 p.2) Qo:=(bp.integrableOn_compact av).mono_set ax
 have ck:tB (fun p:O×O=>Ft p.1 p.2) Qo:=(bq.integrableOn_compact av).mono_set ax
 have bz:∫ p in Qo,p.1*uX j l (P p.1 p.2)=∫ p in Qo,(Fr p.1 p.2+Ft p.1 p.2):=
  xQ (aK.prod aK) fun p hp=>aU p.1 ⟨hp.1.1.le,hp.1.2.le⟩ p.2
 rw[bz,integral_add cj ck]
 have a6:∫ p in Qo,Ft p.1 p.2=0:=by
  have bA:∫ p in Qo,Ft p.1 p.2=∫ r in Ioo e i,∫ d in Ioo (-pi) pi,Ft r d:=by
   have hm:(wI:Measure (O×O)).restrict Qo=(wI.restrict (Ioo e i)).prod
     (wI.restrict (Ioo (-pi) pi)):=
    (Measure.prod_restrict _ _).symm
   rw[hm];exact integral_prod (fun p:O×O=>Ft p.1 p.2) (by rwa[←hm])
  rw[bA];refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r J=> ?_
  rw[←gA,←gB (by linarith[pi_pos])]
  have br:= integral_eq_sub_of_hasDerivAt (f:=fun φ=>o r*D (P r φ) (eT φ)) (f':=fun φ=>Ft r φ)
   (a:= -pi) (b:=pi)
   (fun φ _=>aJ r ⟨J.1.le,J.2.le⟩ φ)
   ((bq.comp (Continuous.prodMk_right r).continuousOn fun φ cy=>by
    rw[eY (by linarith[pi_pos])]at cy
    exact⟨⟨J.1.le,J.2.le⟩,cy⟩).intervalIntegrable)
  rw[br];have dh:P r pi=P r (-pi):=(by simp[P]);have cz:eT pi=eT (-pi):=(by simp[eT]);rw[dh,cz,cH]
 have bs:∫ p in Qo,Fr p.1 p.2= i*o i*(∫ d in (-pi)..Real.pi,aa i d) -
  e*o e*(∫ d in (-pi)..Real.pi,aa e d):=by
  have bB:∫ p in Qo,Fr p.1 p.2=∫ d in Ioo (-pi) pi,∫ r in Ioo e i,Fr r d:=by
   have hm:(wI:Measure (O×O)).restrict Qo=(wI.restrict (Ioo e i)).prod
     (wI.restrict (Ioo (-pi) pi)):=
    (Measure.prod_restrict _ _).symm
   rw[hm];exact integral_prod_symm (fun p:O×O=>Fr p.1 p.2) (by rwa[←hm])
  rw[bB]
  have h1:∀d∈Ioo (-pi) pi,∫ r in Ioo e i,Fr r d= i*o i*aa i d-e*o e*aa e d:=by
   intro d bM;rw[←gA,←gB hr.le]
   have br:= integral_eq_sub_of_hasDerivAt (f:=fun s=>s*o s*D (P s d) (eR d)) (f':=fun s=>Fr s d)
    (a:=e) (b:= i)
    (fun s hs=>by rw[eY hr.le]at hs;exact aH s hs d)
    ((bp.comp (Continuous.prodMk_left d).continuousOn fun s hs=>by
     rw[eY hr.le]at hs
     exact⟨hs,bM.1.le,bM.2.le⟩).intervalIntegrable)
   rw[br,af i ⟨hr.le,le_refl i⟩ d,af e ⟨le_refl e,hr.le⟩ d]
  rw[setIntegral_congr_fun aK h1,←gA,←gB (by linarith[pi_pos])]
  have a3:∀r∈Icc e i,wV (fun d=>r*o r*aa r d) wI (-pi) pi:=fun r J=>by
   have cP:tA (fun d=>D (P r d) (eR d)) (Icc (-pi) pi):=al.continuous.comp_continuousOn
     ((aV.comp (Continuous.prodMk_right r).continuousOn fun d bM=>⟨J,bM⟩).prodMk ak.continuousOn)
   exact((cP.congr fun d _=>af r J d).const_mul (r*o r)).intervalIntegrable_of_Icc (by linarith[eF])
  rw[intervalIntegral.integral_sub (a3 i ⟨hr.le,le_refl i⟩) (a3 e ⟨le_refl e,hr.le⟩),
   intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
 rw[a6,bs,cG]
private lemma kv{R:O}(hR:0<R){d e:Z→O}(D:ContDiff O 1 d) (H:ContDiff O 1 e):
 (∫ z in {z:Z| |z.re| <R∧ |z.im| <R},uX d e z)=(∫ y in (-R)..R,(d ⟨R,y⟩-d ⟨-R,y⟩))+
  (∫ x in (-R)..R,(e ⟨x,R⟩-e ⟨x, -R⟩)):=by
 let S:aB:={z:Z| |z.re| <R∧ |z.im| <R};let i:Z→O:=fun z=>deriv (fun x:O=>d ⟨x,z.im⟩) z.re
 let j:Z→O:=(fun z=>deriv (fun y:O=>e ⟨z.re,y⟩) z.im);have J:=ui;have Q:=uj
 have ah:∀x y:O,HasDerivAt (fun x':O=>d ⟨x',y⟩) (i ⟨x,y⟩) x:=fun x y=>by
  have h:=(D.differentiable bY ⟨x,y⟩).hasFDerivAt.comp_hasDerivAt x (J x y)
  have aa:i ⟨x,y⟩=sA O d ⟨x,y⟩ 1:=h.deriv;rw[aa];exact h
 have ai:∀x y:O,HasDerivAt (fun y':O=>e ⟨x,y'⟩) (j ⟨x,y⟩) y:=fun x y=>by
  have h:=(H.differentiable bY ⟨x,y⟩).hasFDerivAt.comp_hasDerivAt y (Q x y)
  have aa:j ⟨x,y⟩=sA O e ⟨x,y⟩ I:=h.deriv;rw[aa];exact h
 have l:Continuous i:=by
  have ab:i=fun z=>sA O d z 1:=by
   funext z
   have hf:HasFDerivAt d (sA O d z) ⟨z.re,z.im⟩:=by rw[eta];exact(D.differentiable bY z).hasFDerivAt
   exact(hf.comp_hasDerivAt z.re (J z.re z.im)).deriv
  rw[ab];exact(apply O O (1:Z)).continuous.comp (D.continuous_fderiv (by simp))
 have o:Continuous j:=by
  have ab:j=fun z=>sA O e z I:=by
   funext z
   have hf:HasFDerivAt e (sA O e z) ⟨z.re,z.im⟩:=by rw[eta];exact(H.differentiable bY z).hasFDerivAt
   exact(hf.comp_hasDerivAt z.im (Q z.re z.im)).deriv
  rw[ab];exact(apply O O I).continuous.comp (H.continuous_fderiv (by simp))
 have hK:IsCompact {z:Z| |z.re| ≤R∧ |z.im| ≤R}:=(zL (0:Z) (2*R)).of_isClosed_subset
   ((isClosed_le (aR.comp continuous_re) zM).inter (isClosed_le (aR.comp continuous_im) zM))
   fun z ⟨h1,h2⟩=>by rw[eA,wM];have:=norm_le_abs_re_add_abs_im z;linarith
 have ak:tB i S:=(l.continuousOn.integrableOn_compact hK).mono_set fun z hz=>⟨hz.1.le,hz.2.le⟩
 have al:tB j S:=(o.continuousOn.integrableOn_compact hK).mono_set fun z hz=>⟨hz.1.le,hz.2.le⟩
 have r:∀g:Z→O,Continuous g→∫ z in S,g z=∫ p in Ioo (-R) R×ˢ Ioo (-R) R,g ⟨p.1,p.2⟩:=fun g hg=>by
  have hS:tC S:=((yJ (aR.comp continuous_re) zM).inter
    (yJ (aR.comp continuous_im) zM)).measurableSet
  have am:=volume_preserving_equiv_real_prod.symm
  rw[←integral_indicator hS,←am.integral_comp' (indicator S g),←integral_indicator (aK.prod aK)]
  congr 1;funext p;have:(⟨p.1,p.2⟩:Z)∈S↔p∈Ioo (-R) R×ˢ Ioo (-R) R:=by simp[S,abs_lt]
  by_cases hp:p∈Ioo (-R) R×ˢ Ioo (-R) R
  · have ad:(⟨p.1,p.2⟩:Z)∈S:=this.mpr hp;change indicator S g ⟨p.1,p.2⟩=_;rw[gQ ad,gQ hp]
  · have an:(⟨p.1,p.2⟩:Z)∉S:=(fun h=>hp (this.mp h));change indicator S g ⟨p.1,p.2⟩=_
    rw[gR an,gR hp]
 change ∫ z in S,(i z+j z)=_;rw[integral_add ak al,r i l,r j o]
 have w:Continuous (fun p:O×O=>(⟨p.1,p.2⟩:Z)):=equivRealProdCLM.symm.continuous
 have aq:tB (fun p:O×O=> i ⟨p.1,p.2⟩) (Ioo (-R) R×ˢ Ioo (-R) R):=
  ((l.comp w).continuousOn.integrableOn_compact (aN.prod aN)).mono_set (Set.prod_mono eZ eZ)
 have ar:tB (fun p:O×O=>j ⟨p.1,p.2⟩) (Ioo (-R) R×ˢ Ioo (-R) R):=
  ((o.comp w).continuousOn.integrableOn_compact (aN.prod aN)).mono_set (Set.prod_mono eZ eZ)
 have Y:∫ p in Ioo (-R) R×ˢ Ioo (-R) R,i ⟨p.1,p.2⟩=∫ y in Ioo (-R) R,∫ x in Ioo (-R) R,i ⟨x,y⟩:=by
  have hm:(wI:Measure (O×O)).restrict (Ioo (-R) R×ˢ Ioo (-R) R)=(wI.restrict (Ioo (-R) R)).prod
    (wI.restrict (Ioo (-R) R)):=
   (Measure.prod_restrict _ _).symm
  rw[hm];exact integral_prod_symm (fun p:O×O=> i ⟨p.1,p.2⟩) (by rwa[←hm])
 have af:∫ p in Ioo (-R) R×ˢ Ioo (-R) R,j ⟨p.1,p.2⟩=∫ x in Ioo (-R) R,∫ y in Ioo (-R) R,j ⟨x,y⟩:=by
  have hm:(wI:Measure (O×O)).restrict (Ioo (-R) R×ˢ Ioo (-R) R)=(wI.restrict (Ioo (-R) R)).prod
    (wI.restrict (Ioo (-R) R)):=
   (Measure.prod_restrict _ _).symm
  rw[hm];exact integral_prod (fun p:O×O=>j ⟨p.1,p.2⟩) (by rwa[←hm])
 rw[Y,af];congr 1
 · have hc:∀y∈Ioo (-R) R,∫ x in Ioo (-R) R,i ⟨x,y⟩=d ⟨R,y⟩-d ⟨-R,y⟩:=fun y _=>by
    rw[←gA,←gB (by linarith)]
    exact integral_eq_sub_of_hasDerivAt (fun x _=>ah x y)
     ((l.comp (w.comp (Continuous.prodMk_left y))).intervalIntegrable _ _)
   rw[setIntegral_congr_fun aK hc,←gA,←gB (by linarith)]
 · have hc:∀x∈Ioo (-R) R,∫ y in Ioo (-R) R,j ⟨x,y⟩=e ⟨x,R⟩-e ⟨x, -R⟩:=fun x _=>by
    rw[←gA,←gB (by linarith)]
    exact integral_eq_sub_of_hasDerivAt (fun y _=>ai x y)
     ((o.comp (w.comp (Continuous.prodMk_right x))).intervalIntegrable _ _)
   rw[setIntegral_congr_fun aK hc,←gA,←gB (by linarith)]
private lemma uF{c:Z}{d e:O}(h:0<d)(hr:d≤e){f:Z→Z} {U:aB} (hU:sB U)
 (H:{w:Z|d≤‖w-c‖∧‖w-c‖≤e}⊆U) (hf:zA f U):
 (∮ w in C(c,d),f w)=∮ w in C(c,e),f w:=by
 let g:Z→Z:=(fun u=>f (c+Complex.exp u)*Complex.exp u);have i:∀u:Z,‖Complex.exp u‖=zI u.re:=norm_exp
 have l:zA g (uIcc (log d) (log e) ×ℂ uIcc 0 (2*pi)):=by
  have ab:log d≤log e:=Real.log_le_log h hr;intro u hu
  rw[Complex.mem_reProdIm,eY ab,eY two_pi_pos.le]at hu
  have J:c+Complex.exp u∈U:=H (by
   change d≤‖c+Complex.exp u-c‖∧‖c+Complex.exp u-c‖≤e;rw[zV,i]
   exact⟨by
    rw[←Real.exp_log h];exact Real.exp_le_exp.mpr hu.1.1,
    by rw[←Real.exp_log (lt_of_lt_of_le h hr)];exact Real.exp_le_exp.mpr hu.1.2⟩)
  exact((hf.differentiableAt (hU.mem_nhds J)).comp u
   (differentiable_exp.differentiableAt.const_add c)).mul
   differentiable_exp.differentiableAt |>.differentiableWithinAt
 have j:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn g ⟨log d,0⟩ ⟨log e,2*pi⟩ l
 have Q:∀x:O,g (x+(2*pi:O)*I)=g (x+(0:O)*I):=by
  intro x
  have D:Complex.exp ((x:Z)+(2*pi:O)*I)=Complex.exp (x:Z):=by
   rw[exp_add,show((2*pi:O):Z)*I=2*pi*I by push_cast;ring,exp_two_pi_mul_I,cB]
  dsimp only[g];rw[D,ofReal_zero,zero_mul,cG]
 have y:(∫ x in log d..Real.log e,g (x+(0:O)*I)) - (∫ x in log d..Real.log e,g (x+(2*pi:O)*I))=0:=by
  rw[integral_congr fun x _=>Q x,cH]
 have o:∀r:O,0<r→I•(∫ Y in (0:O)..(2*pi),g ((log r:O)+(Y:Z)*I))=∮ w in C(c,r),f w:=by
  intro r ad;unfold circleIntegral;rw[←integral_smul];refine integral_congr fun Y _=> ?_
  have D:Complex.exp ((log r:Z)+(Y:Z)*I)=(r:Z)*Complex.exp ((Y:Z)*I):=by
   rw[exp_add,←ofReal_exp,Real.exp_log ad]
  simp only[g,circleMap,deriv_circleMap,D,smul_eq_mul];ring
 simp only[y,zero_add]at j;rw[o e (lt_of_lt_of_le h hr),o d h,sub_eq_zero]at j;exact j.symm
private lemma o9{c z:Z}{d e:O}(i:0<d)(o:d<‖z-c‖) (y:‖z-c‖<e) {f:Z→Z} {U:aB}
 (hU:sB U) (D:{w:Z|d≤‖w-c‖∧‖w-c‖≤e}⊆U)
 (hf:zA f U):
 (2*pi*I)*f z=(∮ w in C(c,e),(w-z)⁻¹*f w)-(∮ w in C(c,d),(w-z)⁻¹*f w):=by
 have aj:z∈U:=D ⟨o.le,y.le⟩
 have hq:zA (dslope f z) U:=(Complex.differentiableOn_dslope (hU.mem_nhds aj)).mpr hf
 have Q:=uF i (yQ o y).le hU D hq
 have J:∀r:O,0<r→ r≠‖z-c‖→ r∈Icc d e→(∮ w in C(c,r),dslope f z w)=
   (∮ w in C(c,r),(w-z)⁻¹*f w)-f z*(∮ w in C(c,r),(w-z)⁻¹):=by
  intro r Y ac ad;have ae:∀w∈aF c r,w≠z:=fun w j h=>by rw[h,eB,yK]at j;exact ac j.symm
  have H:(∮ w in C(c,r),dslope f z w)=∮ w in C(c,r),((w-z)⁻¹*f w-f z*(w-z)⁻¹):=
   circleIntegral.integral_congr Y.le fun w j=>by rw[dslope_of_ne f (ae w j),slope_def_field];ring
  have l:tA (fun w:Z=>(w-z)⁻¹) (aF c r):=(aW.sub yA).inv₀ fun w j=>xU.mpr (ae w j)
  have af:tA f (aF c r):=hf.continuousOn.mono fun w j=>D (by
    rw[eB,yK]at j;exact⟨j.symm▸ad.1,j.symm▸ad.2⟩)
  have ag:xT (fun w:Z=>(w-z)⁻¹*f w) c r:=(l.mul af).circleIntegrable Y.le
  have ah:xT (fun w:Z=>f z*(w-z)⁻¹) c r:=(yA.mul l).circleIntegrable Y.le
  rw[H,circleIntegral.integral_sub ag ah,circleIntegral.integral_const_mul]
 rw[J d i (ne_of_lt o) ⟨le_rfl,(lt_trans o y).le⟩,J e (lt_trans i (lt_trans o y)) (ne_of_gt y)
   ⟨(lt_trans o y).le,le_rfl⟩]at Q
 have ak:(∮ w in C(c,e),(w-z)⁻¹)=2*pi*I:= integral_sub_inv_of_mem_ball (by rwa[rZ,yK])
 have ai:(∮ w in C(c,d),(w-z)⁻¹)=0:=
  Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable i.le Set.countable_empty
   ((aW.sub yA).inv₀ fun w j=>xU.mpr fun h=>by
     have aa:w=z:=h;have ab:‖w-c‖≤d:=by simpa[dist_eq_norm]using j
     rw[aa]at ab;linarith)
   fun w j=>((differentiableAt_id.sub (zW z)).inv (xU.mpr fun h=>by
     have aa:w=z:=h;have ab:‖w-c‖<d:=by simpa[dist_eq_norm]using j.1
     rw[aa]at ab;linarith))
 rw[ai,ak,mul_zero,gF]at Q;linear_combination Q
private lemma u4{c:Z}{r:O}(Q:0<r){f:Z→Z}(hf:tA f (aF c r)):zA (fun z:Z=>∮ w in C(c,r),(w-z)⁻¹*f w)
  (aF c r)ᶜ:=by
 intro e H;have ak:0< |‖e-c‖-r| :=abs_pos.mpr fun h=>H (by rw[eB,yK];linarith)
 let d:O:= |‖e-c‖-r| /3
 have o:0<d:=by dsimp[d];positivity
 have j:∀w∈aF c r,∀z∈ball e d,d≤‖w-z‖:=by
  intro w l z hz;rw[eB,yK]at l;rw[rZ,yK]at hz;rcases le_or_gt ‖e-c‖ r with av | aw
  · have:r-‖e-c‖=3*d:=(by dsimp[d];rw[abs_of_nonpos (by linarith)];ring);have t1:=zQ w z c
    have t2:=zQ z e c;linarith
  · have:‖e-c‖-r=3*d:=(by dsimp[d];rw[wK (by linarith)];ring);have t1:=zQ e z c;have t2:=zQ z w c
    rw[norm_sub_rev z w]at t2;rw[norm_sub_rev e z]at t1;linarith
 obtain⟨M,hM0,hMb⟩:∃M:O,0≤M∧∀w∈aF c r,‖f w‖≤M:=by
  obtain⟨Y,am,aa⟩:=(isCompact_sphere c r).exists_isMaxOn (sphere_nonempty.mpr Q.le) hf.norm
  exact⟨‖f Y‖,zO _,fun w l=>aa l⟩
 suffices HasDerivAt (fun z:Z=>∮ w in C(c,r),(w-z)⁻¹*f w) (∮ w in C(c,r),((w-e)⁻¹)^2*f w) e from
  this.differentiableAt.differentiableWithinAt
 rw[hasDerivAt_iff_tendsto];refine Metric.tendsto_nhds.mpr fun ε ac=> ?_
 let K:O:=2*pi*r*(M+1)/d^3;have an:0<K:=by positivity
 refine sD.mpr ⟨min d (ε/(K+1)),sP o (div_pos ac (by positivity)),fun z hz=> ?_⟩;rw[wM]
 by_cases ad:z=e
 · subst ad;simp[ac]
 · have ae:z∈ball e d:=zR hz (yL _ _)
   have ao:‖z-e‖<ε/(K+1):=by simpa[dist_eq_norm]using zR hz (yM _ _)
   have y:∀w∈aF c r,w-e≠0:=fun w l h=>by have:=j w l e (yG o);rw[h,gC]at this;linarith
   have D:∀w∈aF c r,w-z≠0:=fun w l h=>by have:=j w l z ae;rw[h,gC]at this;linarith
   have af:xT (fun w=>(w-z)⁻¹*f w) c r:=(((aW.sub yA).inv₀ D).mul hf).circleIntegrable Q.le
   have ag:xT (fun w=>(w-e)⁻¹*f w) c r:=(((aW.sub yA).inv₀ y).mul hf).circleIntegrable Q.le
   have ap:xT (fun w=>((w-e)⁻¹)^2*f w) c r:=
    ((((aW.sub yA).inv₀ y).pow 2).mul hf).circleIntegrable Q.le
   have ah:xT (fun w=>(z-e)*(((w-e)⁻¹)^2*f w)) c r:=ap.const_mul (z-e)
   have ai:xT (fun w=>(w-z)⁻¹*f w-(w-e)⁻¹*f w) c r:=af.sub ag
   have J:(∮ w in C(c,r),(w-z)⁻¹*f w)-(∮ w in C(c,r),(w-e)⁻¹*f w) -
    (z-e)*(∮ w in C(c,r),((w-e)⁻¹)^2*f w)=
    ∮ w in C(c,r),((z-e)^2*((w-z)⁻¹*((w-e)⁻¹)^2)*f w):=by
    rw[←circleIntegral.integral_const_mul,←circleIntegral.integral_sub af ag,
     ←circleIntegral.integral_sub ai ah]
    refine circleIntegral.integral_congr Q.le fun w l=> ?_
    have a1:=D w l;have a0:=y w l;field_simp[a1,a0];ring
   have aq:=circleIntegral.norm_integral_le_of_norm_le_const Q.le (C:=‖z-e‖^2*(M/d^3))
    (f:=fun w=>(z-e)^2*((w-z)⁻¹*((w-e)⁻¹)^2)*f w) fun w l=>by
     rw[sE,sE,sR,sE,sR,sS,sS];have s1:=j w l z ae;have s0:=j w l e (yG o)
     have i1:‖w-z‖⁻¹≤d⁻¹:=wO o s1;have i0:(‖w-e‖⁻¹)^2≤(d⁻¹)^2:=gP (gL.mpr (zO _)) (wO o s0) 2
     calc
      ‖z-e‖^2*(‖w-z‖⁻¹*(‖w-e‖⁻¹)^2)*‖f w‖
       ≤‖z-e‖^2*(d⁻¹*(d⁻¹)^2)*M:=by
        refine sO (zT (sO i1 i0 (by positivity) (by positivity)) (yU _))
         (hMb w l) (zO _) (by positivity)
      _=‖z-e‖^2*(M/d^3):=by rw[xG];ring
   have i:0<‖z-e‖:=rD.mpr (xU.mpr ad);rw[cU (mul_nonneg (gL.mpr i.le) (norm_nonneg _)),gD,J]
   calc
    ‖z-e‖⁻¹*‖∮ w in C(c,r),(z-e)^2*((w-z)⁻¹*(w-e)⁻¹^2)*f w‖
     ≤‖z-e‖⁻¹*(2*pi*r*(‖z-e‖^2*(M/d^3))):=zT aq (gL.mpr i.le)
    _=‖z-e‖*(2*pi*r*M/d^3):=by field_simp[ne_of_gt i]
    _≤‖z-e‖*K:=zT (div_le_div_of_nonneg_right (by nlinarith[eF]) (by positivity)) i.le
    _<(ε/(K+1))*(K+1):=mul_lt_mul'' ao (by linarith) i.le an.le
    _=ε:=div_mul_cancel₀ ε (by positivity)
private lemma oq{d e:Z}{r R:O}(hr:0<r)(hR:0<R)(aj:‖d-e‖+r<R) {f:Z→Z} (hf:tA f (aF d r)):
 (∮ z in C(e,R),(∮ w in C(d,r),(w-z)⁻¹*f w))= -(2*pi*I)*(∮ w in C(d,r),f w):=by
 let F:O×O→Z:=fun p=>
  deriv (xS e R) p.1*(deriv (xS d r) p.2*((xS d r p.2-xS e R p.1)⁻¹*f (xS d r p.2)))
 have ad:∀p:O×O,xS d r p.2-xS e R p.1≠0:=fun p h=>by
  have H:xS d r p.2=xS e R p.1:=sub_eq_zero.mp h
  have h1:‖xS d r p.2-d‖=r:=by simpa[dist_eq_norm]using aT d hr.le p.2
  have h2:‖xS e R p.1-e‖=R:=(by simpa[dist_eq_norm]using aT e hR.le p.1);have J:=zQ (xS d r p.2) d e
  rw[H,h2]at J;rw[H]at h1;linarith
 have l:∀c:Z,∀D:O,Continuous (deriv (xS c D)):=fun c D=>by
  have:deriv (xS c D)=fun θ=>xS 0 D θ*I:=by funext θ;exact deriv_circleMap c D θ
  rw[this];exact(aS 0 D).mul zM
 have i:Continuous F:=((l e R).comp aO).mul (((l d r).comp aP).mul (((((aS d r).comp aP).sub
    ((aS e R).comp aO)).inv₀ ad).mul
    (hf.comp_continuous ((aS d r).comp aP) fun p=>aT d hr.le p.2)))
 have ab:tB F (Ioc 0 (2*pi) ×ˢ Ioc 0 (2*pi)):=
  (i.continuousOn.integrableOn_compact (aN.prod aN)).mono_set
   (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
 have Q:(∮ z in C(e,R),(∮ w in C(d,r),(w-z)⁻¹*f w))=∫ p in Ioc 0 (2*pi) ×ˢ Ioc 0 (2*pi),F p:=by
  have af:(∫ p in Ioc 0 (2*pi) ×ˢ Ioc 0 (2*pi),F p)=
   ∫ t in Ioc 0 (2*pi),∫ s in Ioc 0 (2*pi),F (t,s):=by
   have Y:(wI:Measure (O×O)).restrict (Ioc 0 (2*pi) ×ˢ Ioc 0 (2*pi))=
    (wI.restrict (Ioc 0 (2*pi))).prod (wI.restrict (Ioc 0 (2*pi))):=
    (Measure.prod_restrict _ _).symm
   rw[Y];exact integral_prod F (by rwa[←Y])
  rw[af];unfold circleIntegral;simp only[smul_eq_mul,integral_of_le two_pi_pos.le]
  refine xQ measurableSet_Ioc fun t _=> ?_
  exact(integral_const_mul (deriv (xS e R) t) _).symm
 have o:(∫ p in Ioc 0 (2*pi) ×ˢ Ioc 0 (2*pi),F p)=
  ∫ s in Ioc 0 (2*pi),∫ t in Ioc 0 (2*pi),F (t,s):=by
  have Y:(wI:Measure (O×O)).restrict (Ioc 0 (2*pi) ×ˢ Ioc 0 (2*pi))=
   (wI.restrict (Ioc 0 (2*pi))).prod (wI.restrict (Ioc 0 (2*pi))):=
   (Measure.prod_restrict _ _).symm
  rw[Y];exact integral_prod_symm F (by rwa[←Y])
 rw[Q,o]
 have j:∀s∈Ioc 0 (2*pi),(∫ t in Ioc 0 (2*pi),F (t,s))= -(2*pi*I)*(deriv (xS d r) s*f (xS d r s)):=by
  intro s _
  have y:∀t:O,F (t,s)=(-(deriv (xS d r) s*f (xS d r s)))*
    (deriv (xS e R) t*(xS e R t-xS d r s)⁻¹):=fun t=>by
   dsimp[F]
   rw[show circleMap d r s-circleMap e R t= -(circleMap e R t-circleMap d r s)by ring,inv_neg];ring
  simp_rw[y];rw[integral_const_mul,←gB two_pi_pos.le]
  have ag:(∫ t in (0:O)..(2*pi),deriv (xS e R) t*(xS e R t-xS d r s)⁻¹)=
   ∮ z in C(e,R),(z-xS d r s)⁻¹:=rfl
  have aa:xS d r s∈ball e R:=by
   rw[rZ,yK];have h1:‖xS d r s-d‖=r:=by simpa[dist_eq_norm]using aT d hr.le s
   linarith[zQ (circleMap d r s) d e]
  rw[ag,integral_sub_inv_of_mem_ball aa];ring
 rw[setIntegral_congr_fun measurableSet_Ioc j,integral_const_mul,←gB two_pi_pos.le];rfl
private lemma pG{K:ℕ}(d:Fin K→Z)(av:∀i j:Fin K,i≠j→2≤‖d i-d j‖) {g:Z→Z}
 (hg:zA g {z:Z| ∀i:Fin K,(3/10:O)<‖z-d i‖})
 {R₀ C₀:O} (bk:1≤R₀) (ak:0≤C₀)
 (a0:∀z:Z,R₀≤‖z‖→‖g z‖≤C₀/‖z‖^2):
 (∑ i:Fin K,∮ z in C(d i,1/3),g z)=0:=by
 let U:aB:={z:Z| ∀i:Fin K,(3/10:O)<‖z-d i‖}
 have hU:sB U:=by
  have:U=⋂ i:Fin K,{z:Z| (3/10:O)<‖z-d i‖}:=(by ext z;simp[U]);rw[this]
  exact isOpen_iInter_of_finite fun i=>yJ zM (zN.sub zM).norm
 let l:O:=5/16;have Q:0<l:=by norm_num
 have y:∀i:Fin K,∀ρ∈Icc (5/16:O) (1/2),aF (d i) ρ⊆U:=by
  intro i ρ bg w hw j;rw[eB,yK]at hw;by_cases bh:j= i
  · subst bh;linarith[bg.1]
  · have hs:=av i j (Ne.symm bh);have ah:=zQ (d i) w (d j)
    rw[norm_sub_rev (d i) w,hw]at ah;linarith[bg.2]
 have ae:∀i:Fin K,tA g (aF (d i) l):=fun i=>hg.continuousOn.mono (y i l ⟨le_rfl,by norm_num⟩)
 let c:Z:= -(2*pi*I)⁻¹
 have Y:(2*pi*I)≠0:=mul_ne_zero (mul_ne_zero two_ne_zero (xD.mpr pi_ne_zero)) I_ne_zero
 let P:Fin K→Z→Z:=fun i z=>c*∮ w in C(d i,l),(w-z)⁻¹*g w
 have aa:∀i:Fin K,zA (P i) (aF (d i) l)ᶜ:=fun i=>(u4 Q (ae i)).const_mul c
 let H:Z→Z:=fun z=>
  if h:∃i:Fin K,‖z-d i‖<1/2 then
   let i:=choose h
   (2*pi*I)⁻¹*(∮ w in C(d i,1/2),(w-z)⁻¹*g w) - ∑ j∈Finset.univ.erase i,P j z
  else g z - ∑ j:Fin K,P j z
 have al:∀z:Z,(∀i:Fin K,l<‖z-d i‖)→H z=g z - ∑ j:Fin K,P j z:=by
  intro z hz;by_cases am:∃i:Fin K,‖z-d i‖<1/2
  · simp only[H,am,↓reduceDIte];set i:=choose am;have hi:‖z-d i‖<1/2:=cO am
    have bm:=o9 Q (hz i) hi hU (fun w hw=>y i ‖w-d i‖ hw (by rw[eB,yK])) hg
    have bn:g z=(2*pi*I)⁻¹*(∮ w in C(d i,1/2),(w-z)⁻¹*g w)+P i z:=by
     dsimp[P,c];apply mul_left_cancel₀ Y;rw[bm,mul_add,←cC,←cC,mul_neg,mul_inv_cancel₀ Y];ring
    rw[bn,←Finset.add_sum_erase _ _ (dD i)];ring
  · simp only[H,am,↓reduceDIte]
 have ab:Differentiable Z H:=by
  intro r;by_cases am:∃i:Fin K,‖r-d i‖<1/2
  · rcases am with⟨o,bo⟩
    let G:Z→Z:=fun z=>(2*pi*I)⁻¹*(∮ w in C(d o,1/2),(w-z)⁻¹*g w) - ∑ j∈Finset.univ.erase o,P j z
    have a4:H=ᶠ[nhds r] G:=by
     filter_upwards[yH.mem_nhds (show r∈ball (d o) (1/2)by rwa[mem_ball,dist_eq_norm])]
      with z hz
     rw[rZ,yK]at hz;have ai:∃i:Fin K,‖z-d i‖<1/2:=⟨o,hz⟩
     have a5:choose ai=o:=by
      by_contra an;have h1:=cO ai;have hs:=av (choose ai) o an;have ah:=zQ (d (choose ai)) z (d o)
      rw[norm_sub_rev (d _) z]at ah;linarith
     simp only[H,ai,↓reduceDIte,a5,G]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ a4
    have h1:zB (fun z=>(2*pi*I)⁻¹*∮ w in C(d o,1/2),(w-z)⁻¹*g w) r:=((u4 (by norm_num)
      (hg.continuousOn.mono (y o (1/2) ⟨by norm_num,le_rfl⟩))).const_mul
      _).differentiableAt (isClosed_sphere.isOpen_compl.mem_nhds fun hm=>by rw[eB,yK]at hm;linarith)
    have h2:zB (fun z=>∑ j∈Finset.univ.erase o,P j z) r:=DifferentiableAt.fun_sum fun j hj=>
      (aa j).differentiableAt (isClosed_sphere.isOpen_compl.mem_nhds fun hm=>by
       have an:j≠o:=Finset.ne_of_mem_erase hj;rw[eB,yK]at hm;have hs:=av o j an.symm
       have ah:=zQ (d o) r (d j);rw[norm_sub_rev (d o) r]at ah;have aw:l=5/16:=rfl
       rw[aw]at hm;linarith)
    exact h1.sub h2
  · have ac:∀i:Fin K,(1/3:O)<‖r-d i‖:=fun i=>by have:¬‖r-d i‖<1/2:=(fun h=>am ⟨i,h⟩);linarith
    have hV:sB {z:Z| ∀i:Fin K,(1/3:O)<‖z-d i‖}:=by
     have:{z:Z| ∀i:Fin K,(1/3:O)<‖z-d i‖}=⋂ i:Fin K,{z:Z| (1/3:O)<‖z-d i‖}:=(by ext z;simp);rw[this]
     exact isOpen_iInter_of_finite fun i=>yJ zM (zN.sub zM).norm
    have a4:H=ᶠ[nhds r] fun z=>g z - ∑ j:Fin K,P j z:=by
     filter_upwards[hV.mem_nhds ac]with z hz;exact al z fun i=>yQ (by norm_num:l<1/3) (hz i)
    refine DifferentiableAt.congr_of_eventuallyEq ?_ a4
    have h1:zB g r:=hg.differentiableAt (hU.mem_nhds fun i=>yQ (by norm_num) (ac i))
    have h2:zB (fun z=>∑ j:Fin K,P j z) r:=DifferentiableAt.fun_sum fun j _=>
      (aa j).differentiableAt (isClosed_sphere.isOpen_compl.mem_nhds fun hm=>by
       rw[eB,yK]at hm;have aw:l=5/16:=rfl
       have hj:=ac j;rw[aw]at hm;linarith)
    exact h1.sub h2
 let e:O:=∑ i:Fin K,‖d i‖
 have J:∀i:Fin K,‖d i‖≤e:=fun i=>Finset.single_le_sum (fun j _=>zO (d j)) (dD i)
 have au:∀i:Fin K,∃Mi:O,0≤Mi∧∀z:Z,e+2≤‖z‖→‖P i z‖≤Mi/(‖z‖-e-1):=by
  intro i
  obtain⟨aj,_,ax⟩:=(isCompact_sphere (d i) l).exists_isMaxOn (sphere_nonempty.mpr Q.le) (ae i).norm
  refine⟨‖c‖*(2*pi*l*‖g aj‖),by positivity,fun z hz=> ?_⟩;have aq:0<‖z‖-e-1:=(by linarith);dsimp[P]
  rw[sE,mul_div_assoc];refine zT ?_ (zO c)
  have a6:=circleIntegral.norm_integral_le_of_norm_le_const Q.le
   (C:=‖g aj‖/(‖z‖-e-1)) (f:=fun w=>(w-z)⁻¹*g w) fun w hw=>by
    rw[sE,sS,xG,cD ‖g aj‖];have bp:‖w-d i‖=l:=by rwa[eB,yK]at hw
    have a7:‖z‖-e-1≤‖w-z‖:=by
     have t1:=zQ z w 0;simp only[sub_zero]at t1;have t2:=yV (w-d i) (d i);rw[sub_add_cancel]at t2
     rw[norm_sub_rev z w]at t1;have:=J i;dsimp[l]at bp;linarith
    exact sO (wO aq a7) (ax hw) (zO _) (gL.mpr aq.le)
  calc
   ‖∮ w in C(d i,l),(w-z)⁻¹*g w‖
    ≤2*pi*l*(‖g aj‖/(‖z‖-e-1)):=a6
   _=2*pi*l*‖g aj‖/(‖z‖-e-1):=(mul_div_assoc _ _ _).symm
 choose Mv a2 bq using au
 let D:O:=C₀+∑ i:Fin K,Mv i
 have ay:∀z:Z,H z=0:=by
  have ar:∀z:Z,max R₀ (e+2)≤‖z‖→‖H z‖≤D/(‖z‖-e-1):=by
   intro z hz;have h1:R₀≤‖z‖:=yP (yN _ _) hz;have h2:e+2≤‖z‖:=yP (yO _ _) hz
   have ac:∀i:Fin K,l<‖z-d i‖:=fun i=>by
    have t1:=zQ z (d i) 0;simp only[sub_zero]at t1;have:=J i;dsimp[l];linarith
   rw[al z ac];have bj:1≤‖z‖-e-1:=(by linarith);have b2:0≤e:=sum_nonneg fun i _=>zO _
   have a8:‖g z‖≤C₀/(‖z‖-e-1):=by
    refine yP (a0 z h1) (div_le_div_of_nonneg_left ak (by linarith) ?_)
    have:‖z‖-e-1≤‖z‖:=(by linarith);nlinarith
   calc
    ‖g z - ∑ j:Fin K,P j z‖
     ≤‖g z‖+‖∑ j:Fin K,P j z‖:=norm_sub_le _ _
    _≤C₀/(‖z‖-e-1)+∑ j:Fin K,‖P j z‖:=gM a8 (norm_sum_le _ _)
    _≤C₀/(‖z‖-e-1)+∑ j:Fin K,Mv j/(‖z‖-e-1):=gM le_rfl (sum_le_sum fun j _=>bq j z h2)
    _=D/(‖z‖-e-1):=by rw[←Finset.sum_div,←add_div]
  let R1:O:=max R₀ (e+2)
  obtain⟨z_m,_,ax⟩:=(zL (0:Z) R1).exists_isMaxOn
   (nonempty_closedBall.mpr (by positivity)) ab.continuous.continuousOn.norm
  have ad:∀z:Z,H z=H 0:=fun z=>
   ab.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr ⟨max ‖H z_m‖ D,by
     rintro _ ⟨w,rfl⟩;by_cases hw:‖w‖≤R1
     · exact yP (ax (by simpa[dist_zero_right]using hw)) (yN _ _)
     · have aV:=ar w (not_le.mp hw).le
       have bj:1≤‖w‖-e-1:=by have:e+2≤‖w‖:=yP (yO _ _) (not_le.mp hw).le;linarith
       have az:0≤D:=add_nonneg ak (sum_nonneg fun i _=>a2 i)
       exact yP aV (yP (div_le_self az bj) (yO _ _))⟩) z 0
  intro z;rw[ad z];by_contra an;have hp:0<‖H 0‖:=rD.mpr an
  have az:0≤D:=add_nonneg ak (sum_nonneg fun i _=>a2 i);let R2:O:=max R1 (e+2+D/‖H 0‖)
  have a3:0≤R2:=yP (by linarith[yN R₀ (e+2)]) (yN _ _)
  have aV:=ar (R2:Z) (by rw[wJ,cU a3];exact yN _ _);rw[ad (R2:Z),wJ,cU a3]at aV
  have ba:D/‖H 0‖<R2-e-1:=by have:e+2+D/‖H 0‖≤R2:=yO _ _;linarith
  have bM:‖H 0‖*(R2-e-1)≤D:=(le_div_iff₀ (by linarith[sG az hp.le])).mp aV
  have bb:D<‖H 0‖*(R2-e-1):=(by have:=(wH hp).mp ba;rwa[cD]at this);linarith
 have aA:∀R:O,max R₀ (e+2)≤R→(∑ i:Fin K,∮ z in C(d i,1/3),g z)=∮ z in C(0,R),g z:=by
  intro R hR;have ao:0<R:=zR (by linarith) (yP (yN _ _) hR);have b3:e+2≤R:=yP (yO _ _) hR
  have bc:∀z∈aF (0:Z) R,g z=∑ i:Fin K,P i z:=by
   intro z hz;rw[eB,wM]at hz
   have ac:∀i:Fin K,l<‖z-d i‖:=fun i=>by
    have t1:=zQ z (d i) 0;simp only[sub_zero]at t1;have:=J i;dsimp[l];linarith
   have:=al z ac;rw[ay z]at this;exact sub_eq_zero.mp this.symm
  have af:∀i:Fin K,tA (P i) (aF (0:Z) R):=fun i=>
   (aa i).continuousOn.mono fun z hz hm=>by
    rw[eB,wM]at hz;rw[eB,yK]at hm;have t1:=zQ z (d i) 0;simp only[sub_zero]at t1
    have:=J i;dsimp[l]at hm;linarith
  have aH:(∮ z in C(0,R),∑ i:Fin K,P i z)=∑ i:Fin K,∮ z in C(0,R),P i z:=by
   unfold circleIntegral
   have bs:(fun θ:O=>deriv (xS 0 R) θ•∑ i:Fin K,P i (xS 0 R θ))=
    fun θ:O=>∑ i:Fin K,deriv (xS 0 R) θ•P i (xS 0 R θ):=by
    funext θ;exact smul_sum
   rw[bs,intervalIntegral.integral_finsetSum fun i _=>by
    have hd:Continuous (deriv (circleMap 0 R)):=by
     have:deriv (circleMap 0 R)=fun θ=>circleMap 0 R θ*I:=funext (deriv_circleMap 0 R)
     rw[this];exact(aS 0 R).mul continuous_const
    exact(hd.smul ((af i).comp_continuous (aS 0 R) fun θ=>aT 0 ao.le θ)).intervalIntegrable _ _]
  rw[circleIntegral.integral_congr ao.le bc,aH];refine dF fun i _=> ?_
  dsimp[P,c]
  rw[circleIntegral.integral_const_mul,oq Q ao (by rw[sub_zero];have:=J i;dsimp[l];linarith) (ae i),
   ←cC,neg_mul_neg,inv_mul_cancel₀ Y,cA]
  exact(uF Q (by norm_num) hU
   (fun w hw=>y i ‖w-d i‖ ⟨hw.1,by linarith[hw.2]⟩
    (by rw[eB,yK])) hg).symm
 set S:=∑ i:Fin K,∮ z in C(d i,1/3),g z;by_contra an;have bt:0<‖S‖:=rD.mpr an
 let R:O:=max (max R₀ (e+2)) (2*pi*C₀/‖S‖+1);have bd:max R₀ (e+2)≤R:=yN _ _
 have ao:0<R:=zR (by linarith) (yP (yN _ _) bd)
 have a6:‖S‖≤2*pi*C₀/R:=by
  rw[aA R bd]
  have h:=circleIntegral.norm_integral_le_of_norm_le_const ao.le (C:=C₀/R^2) (f:=g) fun z hz=>by
    rw[eB,wM]at hz;simpa[hz]using a0 z (by rw[hz];exact yP (yN _ _) bd)
  calc
   ‖∮ z in C(0,R),g z‖≤2*pi*R*(C₀/R^2):=h
   _=2*pi*C₀/R:=by field_simp[ne_of_gt ao]
 have bu:‖S‖*R≤2*pi*C₀:=(le_div_iff₀ ao).mp a6
 have ba:2*pi*C₀/‖S‖<R:=by have:2*pi*C₀/‖S‖+1≤R:=yO _ _;linarith
 have bb:2*pi*C₀<‖S‖*R:=(by have h0:2*pi*C₀<R*‖S‖:=(wH bt).mp ba;linarith);linarith
private def qb:Fin qD:=⟨0,by unfold qD;omega⟩
private lemma pI:qJ qb=qb:=by apply tJ;simp[qJ,qb]
private lemma ug(k:Fin qD):(qJ k).1=0↔k.1=0:=by by_cases d:k.1=0<;>simp[qJ,d]
private def ql(k:Fin qD)(w:Z):Z:=qf k+uD k/(w-qc k)
private def kS:qK:= !![0,1;0,0]
private def ph:qK:= !![0,0;1,0]
private def ul(c:Fin 2):qK:= if c=0 then kS else ph
private def p9(t:O):Z:=I*((sqrt (-t/qs):O):Z)
private lemma os{t:O}(d:t∈dH):p9 t≠0:=by
 have e:0< -t/qs:=div_pos (by linarith[d.2]) qP
 exact mul_ne_zero I_ne_zero (xD.mpr (wS (sqrt_pos.mpr e)))
private lemma jv{t:O}(e:t∈dH):p9 t^2=(t:Z)/(qs:Z):=by
 have d:0≤ -t/qs:=sG (by linarith[e.2]) qP.le;unfold p9;rw[bT,I_sq,←ofReal_pow,sq_sqrt d]
 push_cast;ring
private def qj(t:O)(k:Fin qD):qK:= if k.1=0 then !![(p9 t)⁻¹,0;0,p9 t]else if (k.1-1) % 2=0 then u1
 else uB
private def qd(t:O)(k:Fin qD):qK:= if k.1=0 then !![p9 t,0;0,(p9 t)⁻¹]else if (k.1-1) % 2=0 then -u1
 else -uB
private abbrev qU:=Fin qD×Bool
private abbrev qC:=qU×ℕ×Fin 2
private def q8(p:qU):qU:=(p.1,!p.2)
private lemma ji(p:qU):q8 (q8 p)=p:=by rcases p with⟨k,b⟩;cases b<;>rfl
private def qO(p:qU):Z:= if p.2 then qc p.1 else qf p.1
private lemma pJ{p q:qU}(h:p≠q):2≤‖qO p-qO q‖:=by
 rcases p with⟨i,l⟩;rcases q with⟨j,o⟩
 cases l<;>cases o<;>dsimp[qO]
 · have d:i≠j:=fun e=>h (by rw[e])
   calc
    (2:O)≤ |qt i-qt j| :=pO d
    _= |(qf i-qf j).im| :=by simp[qf]
    _≤‖qf i-qf j‖:=gH _
 · calc
    (2:O)= |(qf i-qc j).re| :=by simp[qf,qc];norm_num
    _≤‖qf i-qc j‖:=gI _
 · calc
    (2:O)= |(qc i-qf j).re| :=by simp[qf,qc];norm_num
    _≤‖qc i-qf j‖:=gI _
 · have d:i≠j:=fun e=>h (by rw[e])
   calc
    (2:O)≤ |qt i-qt j| :=pO d
    _= |(qc i-qc j).im| :=by simp[qc]
    _≤‖qc i-qc j‖:=gH _
private lemma kJ(p:qU):qO (qJ p.1,!p.2)= -qO p:=by
 rcases p with⟨k,b⟩;cases b<;>simp[qO,qf,qc,kI]<;>first | rfl | linear_combination
private lemma kB(p:qU):qO (qJ p.1,p.2)=star (qO p):=by
 rcases p with⟨k,b⟩;cases b<;>simp[qO,qf,qc,kI]
private def pa(c:Fin 2):Fin 2:= if c=0 then 1 else 0
private lemma pW(c:Fin 2):pa (pa c)=c:=by fin_cases c<;>rfl
private def qZ(k:Fin qD)(c:Fin 2):Fin 2:= if k.1=0 then c else if (k.1-1) % 2=0 then pa c else c
private lemma ot(k:Fin qD)(c:Fin 2):qZ k (qZ k c)=c:=by
 by_cases d:k.1=0
 · simp[qZ,d]
 · by_cases e:(k.1-1) % 2=0<;>simp[qZ,d,e,pW]
private lemma kY(k:Fin qD)(c:Fin 2):qZ (qJ k) c=qZ k c:=by
 by_cases d:k.1=0
 · simp[qZ,(ug k).mpr d,d]
 · have h:(qJ k).1≠0:=mt (ug k).mp d
   have e:((qJ k).1-1) % 2=(k.1-1) % 2:=by
    have i:(qJ k).1=1+(4*((k.1-1)/4)+((k.1-1) % 4+2) % 4):=(by simp[qJ,d]);omega
   simp[qZ,d,h,e]
private lemma jj(k:Fin qD)(c:Fin 2):qZ k (pa c)=pa (qZ k c):=by
 by_cases d:k.1=0
 · simp[qZ,d]
 · by_cases e:(k.1-1) % 2=0<;>simp[qZ,d,e]
private lemma ka{t:O}(h:t∈dH)(c:Fin 2):qd t qb*ul c*qj t qb=
  (if c=0 then(t:Z)/(qs:Z)else(qs:Z)/(t:Z))•ul c:=by
 have d:=jv h;have e:((p9 t)⁻¹)^2=(qs:Z)/(t:Z):=(by rw[inv_pow,d,inv_div]);have l:qb.1=0:=rfl
 simp only[qj,qd,l,↓reduceIte];fin_cases c
 · ext i j;fin_cases i<;>fin_cases j<;>simp[ul,kS,mul_apply,sum_univ_two,←sq,d]
 · ext i j;fin_cases i<;>fin_cases j<;>simp[ul,ph,mul_apply,sum_univ_two,←sq,e]
private lemma ke(t:O){k:Fin qD}(d:k.1≠0)(c:Fin 2):qd t k*ul (qZ k c)*qj t k=(-1:Z)•ul c:=by
 by_cases e:(k.1-1) % 2=0
 · simp only[qj,qd,qZ,d,e,↓reduceIte]
   fin_cases c<;>(ext i j;fin_cases i<;>fin_cases j<;>simp[pa,ul,kS,ph,u1,mul_apply,sum_univ_two])
 · simp only[qj,qd,qZ,d,e,↓reduceIte]
   fin_cases c<;>(ext i j;fin_cases i<;>fin_cases j<;>simp[ul,kS,ph,uB,mul_apply,sum_univ_two])
private def qu:qC:=((qb,false),0,0)
private def uh:qC:=((qb,true),0,1)
private def qX(p:qU)(t:O)(d:ℕ)(c:Fin 2):O:= if p.1.1=0 then
  if (p.2=false∧c=0)∨(p.2=true∧c=1)then -t*qs^d
  else -(qs^(d+2)/t)
 else(-u3)^(d+1)
private lemma jl(p:qU)(t:O)(d:ℕ)(c:Fin 2):qX (qJ p.1,!p.2) t d (pa c)=qX p t d c:=by
 obtain⟨k,b⟩:=p;by_cases h:k.1=0
 · have e:(qJ k).1=0:=(ug k).mpr h;cases b<;>fin_cases c<;>simp[qX,h,e,pa]
 · have e:(qJ k).1≠0:=mt (ug k).mp h;simp[qX,h,e]
private lemma jd(p:qU)(t:O)(d:ℕ)(c:Fin 2):qX (qJ p.1,p.2) t d c=qX p t d c:=by
 obtain⟨k,b⟩:=p;by_cases e:k.1=0
 · simp[qX,e,(ug k).mpr e]
 · simp[qX,e,mt (ug k).mp e]
private def pu(a b:Z)(e d:ℕ):Z:=(-1:Z)^d*(Nat.choose (e+1+d) d:Z)*((a-b)⁻¹)^(e+2+d)
private lemma ju(a b:Z)(e d:ℕ):pu (-a) (-b) e d=(-1:Z)^e*(-1:Z)^d*pu a b e d:=by
 have i:(-a - -b)⁻¹=(-1:Z)*(a-b)⁻¹:=by rw[show -a - -b= -(a-b)by ring,inv_neg,neg_one_mul]
 unfold pu;rw[i,bT]
 have h:(-1:Z)^(e+2+d)=(-1:Z)^e*(-1:Z)^d:=by
  rw[show e+2+d=e+d+2 by
   omega,bP,show(-1:Z)^2=1 by norm_num,
   cB,bP]
 rw[h];ring
private lemma jt(a b:Z)(e d:ℕ):pu (star a) (star b) e d=star (pu a b e d):=by
 unfold pu;change _=(starRingEnd Z) _
 simp only[star_def,map_mul,map_pow,map_neg,map_one,map_natCast,map_inv₀,map_sub]
private def qy(t:O)(i j:qC):Z:= if q8 i.1≠j.1∧qZ i.1.1 i.2.2=j.2.2 then
  (qX i.1 t i.2.1 i.2.2:Z)*pu (qO (q8 i.1)) (qO j.1) j.2.1 i.2.1
 else 0
private def qw(t:O)(i j:qC):Z:= if i=qu∨i=uh then 0 else qy t i j
private lemma oX(m:ℕ){u:Z}(J:‖u‖<1):
 HasSum (fun k:ℕ=>(Nat.choose (m+k) k:Z)*u^k) (((1-u)⁻¹)^(m+1)):=by
 induction m with
 | zero=>simpa[pow_one]using hasSum_geometric_of_norm_lt_one J
 | succ m ih=>
  have r:HasSum (fun k:ℕ=>u^k) (1-u)⁻¹:=hasSum_geometric_of_norm_lt_one J;by_cases y:u=0
  · subst y;rw[gF,inv_one,one_pow]
    exact(hasSum_ite_eq (0:ℕ) (1:Z)).congr_fun fun k=>by
     by_cases Q:k=0
     · subst Q;simp
     · simp[Q,zero_pow Q]
  · have D:0<‖u‖:=rD.mpr y
    have l:tD (fun k:ℕ=>‖(Nat.choose (m+k) k:Z)*u^k‖):=by
     apply summable_of_ratio_test_tendsto_lt_one J
     · refine tK fun k=>wS ?_
       rw[sE,sR,Complex.norm_natCast]
       exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left k m))) (pow_pos D k)
     · have Y:(fun k:ℕ=>‖(Nat.choose (m+(k+1)) (k+1):Z)*u^(k+1)‖/‖(Nat.choose (m+k) k:Z)*u^k‖)=
        fun k:ℕ=>(1+(m:O)/((k:O)+1))*‖u‖:=by
        funext k;simp only[norm_mul,norm_pow,Complex.norm_natCast,pow_succ]
        have aa:(k+1)*Nat.choose (m+(k+1)) (k+1)=(m+k+1)*Nat.choose (m+k) k:=by
         have h:=add_one_mul_choose_eq (m+k) k;rw[show m+(k+1)=m+k+1 by omega];linarith
        have ab:((k:O)+1)*(Nat.choose (m+(k+1)) (k+1):O)=
         ((m:O)+(k:O)+1)*(Nat.choose (m+k) k:O):=by exact_mod_cast aa
        have i:(0:O)<(Nat.choose (m+k) k:O):=by exact_mod_cast Nat.choose_pos (Nat.le_add_left k m)
        have j:(0:O)<(k:O)+1:=by positivity
        field_simp[ne_of_gt i,ne_of_gt j,pow_ne_zero k (ne_of_gt D)];linarith
       simp only[norm_of_nonneg (norm_nonneg _),Y]
       have H:Tendsto (fun k:ℕ=>(1+(m:O)/((k:O)+1))*‖u‖) atTop (nhds ((1+0)*‖u‖)):=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
         (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))).mul
         tendsto_const_nhds
       simpa using H
    have o:tD (fun k:ℕ=>‖u^k‖):=by simpa only[norm_pow]using aX (zO u) J
    have e:=tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm l o
    rw[ih.tsum_eq,r.tsum_eq,←pow_succ]at e
    have w:∀n:ℕ,(∑ d∈Finset.antidiagonal n,((Nat.choose (m+d.1) d.1:Z)*u^d.1)*u^d.2)=
     (Nat.choose (m+1+n) n:Z)*u^n:=fun n=>by
     have h1:∀d∈Finset.antidiagonal n,((Nat.choose (m+d.1) d.1:Z)*u^d.1)*u^d.2=
      (Nat.choose (m+d.1) d.1:Z)*u^n:=fun d ac=>by
      rw[cC,←bP,mem_antidiagonal.mp ac]
     rw[dF h1,←sum_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk];congr 1
     have ad:∀q:ℕ,(∑ k∈range (q+1),Nat.choose (m+k) k)=Nat.choose (m+1+q) q:=fun q=>by
      induction q with
      | zero=>simp
      | succ q ihq=>
       rw[sum_range_succ,ihq,show m+1+(q+1)=(m+q+1)+1 by
        omega,
        show m+1+q=m+q+1 by omega,show m+(q+1)=m+q+1 by omega,
        choose_succ_succ (m+q+1) q,add_comm]
     exact_mod_cast ad n
    have hh:=(summable_norm_sum_mul_antidiagonal_of_summable_norm l o).of_norm.hasSum
    rw[←e]at hh;exact hh.congr_fun fun n=>(w n).symm
private lemma p7(m:ℕ){r:O}(i:0≤r)(j:r<1):
 HasSum (fun k:ℕ=>(Nat.choose (m+k) k:O)*r^k) (((1-r)⁻¹)^(m+1)):=by
 have l:=oX m (u:=(r:Z)) (by simpa[abs_of_nonneg i]using j);have d:=reCLM.hasSum l
 have e:(((1-(r:Z))⁻¹)^(m+1)).re=((1-r)⁻¹)^(m+1):=by
  rw[show((1-(r:Z))⁻¹)^(m+1)=((((1-r)⁻¹)^(m+1):O):Z)by
   push_cast;rfl,
   ofReal_re]
 have h:(fun k:ℕ=>((Nat.choose (m+k) k:Z)*(r:Z)^k).re)=
  fun k:ℕ=>(Nat.choose (m+k) k:O)*r^k:=funext fun k=>by
  rw[show(Nat.choose (m+k) k:Z)*(r:Z)^k=
   (((Nat.choose (m+k) k:O)*r^k:O):Z)by push_cast;rfl,ofReal_re]
 change HasSum (fun k:ℕ=>((Nat.choose (m+k) k:Z)*(r:Z)^k).re) (((1-(r:Z))⁻¹)^(m+1)).re at d
 rwa[h,e]at d
private lemma kD{p q w:Z}(d:ℕ)(h:‖w-p‖<‖p-q‖):
 HasSum (fun k:ℕ=>pu p q d k*(w-p)^k) (((w-q)⁻¹)^(d+2)):=by
 have e:p-q≠0:=(fun l=>by rw[l,gC]at h;linarith[zO (w-p)]);let u:Z:= -((w-p)/(p-q))
 have o:‖u‖<1:=by dsimp[u];rw[norm_neg,sQ,div_lt_one (rD.mpr e)];exact h
 have j:=(oX (d+1) o).mul_left (((p-q)⁻¹)^(d+2))
 have i:((p-q)⁻¹)^(d+2)*((1-u)⁻¹)^(d+2)=((w-q)⁻¹)^(d+2):=by
  rw[←bT];congr 1;rw[←mul_inv,show(p-q)*(1-u)=w-q by dsimp[u];field_simp[e];ring]
 rw[i]at j;refine j.congr_fun fun k=> ?_
 dsimp[u,pu]
 rw[show -((w-p)/(p-q))=(-1:Z)*(p-q)⁻¹*(w-p)by
  ring,
  bT,bT,show d+2+k=(d+2)+k by omega,bP];ring
private lemma uO{p q:Z}(h:2≤‖p-q‖)(d k:ℕ):‖pu p q d k‖≤1:=by
 unfold pu
 simp only[norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast,
  norm_inv,inv_pow]
 rw[←xG,div_le_one (pow_pos (by linarith) _)]
 calc
  (Nat.choose (d+1+k) k:O)
   ≤((2^(d+1+k):ℕ):O):=by exact_mod_cast Nat.choose_le_two_pow (d+1+k) k
  _=(2:O)^(d+1+k):=by push_cast;rfl
  _≤(2:O)^(d+2+k):=pow_le_pow_right₀ (by norm_num) (by omega)
  _≤‖p-q‖^(d+2+k):=gP (by norm_num) h _
private lemma pE{p q:Z}(h:2≤‖p-q‖)(d:ℕ):‖pu p q d 0‖≤1/4:=by
 unfold pu
 simp only[pow_zero,Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,one_mul,
  norm_pow,norm_inv]
 have hi:‖p-q‖⁻¹≤1/2:=by rw[one_div];exact wO (by norm_num) h
 calc
  (‖p-q‖⁻¹)^(d+2)≤(1/2:O)^(d+2):=gP (gL.mpr (zO _)) hi _
  _≤(1/2:O)^2:=pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  _=1/4:=by norm_num
private lemma kb{p q:Z}{e:O}(h:0<e)(w:1+e≤‖p-q‖) (d:ℕ):tD (fun k:ℕ=>e^(k+1)*‖pu p q d k‖)∧
 (∑' k:ℕ,e^(k+1)*‖pu p q d k‖)≤e/(‖p-q‖-e)^2:=by
 set D:=‖p-q‖;have l:0<D:=by linarith
 have r:=(p7 (d+1) (sG h.le l.le) ((div_lt_one l).mpr (by linarith))).mul_left (e*(D⁻¹)^(d+2))
 have o:∀k:ℕ,e*(D⁻¹)^(d+2)*((Nat.choose (d+1+k) k:O)*(e/D)^k)=e^(k+1)*‖pu p q d k‖:=fun k=>by
  unfold pu
  simp only[norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast,
   norm_inv,div_eq_mul_inv,mul_pow,pow_succ,pow_add,D];ring
 have i:HasSum (fun k:ℕ=>e^(k+1)*‖pu p q d k‖) (e*((D-e)⁻¹)^(d+2)):=by
  have j:e*(D⁻¹)^(d+2)*((1-e/D)⁻¹)^(d+2)=e*((D-e)⁻¹)^(d+2):=by
   rw[cC,←bT];congr 2;rw[←mul_inv];congr 1;field_simp[ne_of_gt l]
  rw[←j];exact r.congr_fun fun k=>(o k).symm
 refine⟨i.summable,?_⟩;rw[i.tsum_eq,xG,←inv_pow]
 exact zT (pow_le_pow_of_le_one (gL.mpr (by linarith))
   (inv_le_one_of_one_le₀ (by linarith)) (by omega)) h.le
private lemma pv{h:Type*}(K:h→h→Z){C:O}(J:0≤C)(D:∀j:h,tD (fun i=>‖K i j‖)∧(∑' i,‖K i j‖)≤C)
 (u:lp (fun _:h=>Z) 1):
 (∀i:h,tD (fun j=>‖K i j*u j‖))∧
 Memℓp (fun i=>∑' j,K i j*u j) 1∧
 (∑' i,‖∑' j,K i j*u j‖)≤C*‖u‖:=by
 have w:∀x:Z,ofReal ‖x‖=(‖x‖₊:ENNReal):=fun x=>by rw[←coe_nnnorm,ENNReal.ofReal_coe_nnreal]
 have Q:tD (fun j=>‖u j‖):=by simpa using(lp.memℓp u).summable bZ
 have o:‖u‖=∑' j,‖u j‖:=by simpa using lp.norm_eq_tsum_rpow bZ u
 have l:(∑' i:h,∑' j:h,(‖K i j*u j‖₊:ENNReal))≤ofReal (C*‖u‖):=by
  rw[ENNReal.tsum_comm]
  have y:∀j:h,(∑' i:h,(‖K i j*u j‖₊:ENNReal))≤ofReal (C*‖u j‖):=fun j=>by
   have Y:(∑' i:h,(‖K i j*u j‖₊:ENNReal))=(∑' i:h,ofReal ‖K i j‖)*ofReal ‖u j‖:=by
    rw[←ENNReal.tsum_mul_right];refine dE fun i=> ?_
    rw[←ENNReal.ofReal_mul (norm_nonneg _),←sE,w]
   rw[Y,←ENNReal.ofReal_tsum_of_nonneg (fun _=>norm_nonneg _) (D j).1,
    ←ENNReal.ofReal_mul (tsum_nonneg fun _=>norm_nonneg _)]
   exact ENNReal.ofReal_le_ofReal (zG (D j).2 (zO _))
  calc
   (∑' j:h,∑' i:h,(‖K i j*u j‖₊:ENNReal))
    ≤∑' j:h,ofReal (C*‖u j‖):=ENNReal.tsum_le_tsum y
   _=ofReal (∑' j:h,C*‖u j‖):=(ENNReal.ofReal_tsum_of_nonneg (fun _=>sF J (zO _))
     (Q.mul_left C)).symm
   _=ofReal (C*‖u‖):=by rw[tsum_mul_left,o]
 have H:(∑' i:h,∑' j:h,(‖K i j*u j‖₊:ENNReal))≠⊤:=ne_of_lt (zS l ENNReal.ofReal_lt_top)
 have r:∀i:h,tD (fun j=>‖K i j*u j‖):=fun i=>
  NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp
   (ne_of_lt (zS (ENNReal.le_tsum i) (lt_top_iff_ne_top.mpr H))))
 have d:(∑' i:h,(‖∑' j,K i j*u j‖₊:ENNReal))≤ofReal (C*‖u‖):=by
  refine yP (ENNReal.tsum_le_tsum fun i=> ?_) l
  calc
   (‖∑' j,K i j*u j‖₊:ENNReal)
    =ofReal ‖∑' j,K i j*u j‖:=(w _).symm
   _≤ofReal (∑' j,‖K i j*u j‖):=ENNReal.ofReal_le_ofReal (aY (r i))
   _=∑' j,ofReal ‖K i j*u j‖:=ENNReal.ofReal_tsum_of_nonneg (fun _=>zO _) (r i)
   _=∑' j,(‖K i j*u j‖₊:ENNReal):=dE fun _=>w _
 have e:tD (fun i=>‖∑' j,K i j*u j‖):=
  NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp
   (ne_of_lt (zS d ENNReal.ofReal_lt_top)))
 refine⟨r,memℓp_gen (by simpa using e),
  (ENNReal.ofReal_le_ofReal_iff (sF J (zO u))).mp ?_⟩
 rw[ENNReal.ofReal_tsum_of_nonneg (fun _=>norm_nonneg _) e];simpa only[w]using d
private def uq{d:Type*}(K:d→d→Z){C:O}(h:0≤C)(e:∀j:d,tD (fun i=>‖K i j‖)∧(∑' i,‖K i j‖)≤C)
 (u:lp (fun _:d=>Z) 1):lp (fun _:d=>Z) 1:=
 ⟨fun i=>∑' j,K i j*u j,(pv K h e u).2.1⟩
private lemma pA{e:Type*}(K:e→e→Z){C:O}(h:0≤C)(d:∀j:e,tD (fun i=>‖K i j‖)∧(∑' i,‖K i j‖)≤C)
 (u:lp (fun _:e=>Z) 1):‖uq K h d u‖≤C*‖u‖:=by
 have l:‖uq K h d u‖=∑' i,‖∑' j,K i j*u j‖:=by simpa[uq]using lp.norm_eq_tsum_rpow bZ (uq K h d u)
 rw[l];exact(pv K h d u).2.2
private lemma kK{h:Type*}(K:h→h→Z){C:O}(e:0≤C)(d:∀j:h,tD (fun i=>‖K i j‖)∧(∑' i,‖K i j‖)≤C)
 (u v:lp (fun _:h=>Z) 1):
 uq K e d u-uq K e d v=uq K e d (u-v):=by
 apply lp.ext;funext i;change(∑' j,K i j*u j)-(∑' j,K i j*v j)=∑' j,K i j*(u j-v j)
 rw[←(((pv K e d u).1 i).of_norm).tsum_sub (((pv K e d v).1 i).of_norm)]
 exact dE fun j=>(mul_sub (K i j) (u j) (v j)).symm
private lemma pK{h:Type*}(K:h→h→Z){C:NNReal}(l:C<1)(e:∀j:h,tD (fun i=>‖K i j‖)∧(∑' i,‖K i j‖)≤(C:O))
 (d:lp (fun _:h=>Z) 1):
 ContractingWith C (fun u=>uq K C.coe_nonneg e (d+u)):=by
 refine⟨l,lipschitzWith_iff_dist_le_mul.mpr fun u v=> ?_⟩;rw[yK,yK,kK,show d+u-(d+v)=u-v by abel]
 exact pA K C.coe_nonneg e (u-v)
private lemma oJ(N:ℕ):(∑ n∈range N,(1:O)/((n:O)+1)^2)≤2:=by
 suffices h:∀M:ℕ,(∑ n∈range (M+1),(1:O)/((n:O)+1)^2)≤2-1/((M:O)+1)by
  rcases N with _ | M
  · simp
  · have j:(0:O)≤1/((M:O)+1):=(by positivity);linarith[h M]
 intro M;induction M with
 | zero=>norm_num
 | succ M ih=>
  rw[sum_range_succ];have i:(0:O)<(M:O)+1:=(by positivity);have d:(0:O)<(M:O)+2:=by positivity
  have e:(1:O)/((M:O)+2)^2≤1/((M:O)+1)-1/((M:O)+2):=by
   rw[div_sub_div _ _ (ne_of_gt i) (ne_of_gt d),div_le_div_iff₀ (sq_pos_of_pos d) (mul_pos i d)]
   nlinarith
  push_cast at ih ⊢;rw[show(M:O)+1+1=(M:O)+2 by ring];linarith
private lemma kn{M:ℕ}(f:Fin (1+4*M)→O):(∑ k:Fin (1+4*M),f k)=f ⟨0,by omega⟩+
  ∑ s:Bool,∑ m:Fin M,∑ u:Fin 2,f ⟨1+(4*m.1+(if s then 2 else 0)+u.1),
    by have:=m.2;have:=u.2;cases s<;>simp<;>omega⟩:=by
 let Q:Fin (1+4*M):=⟨0,by omega⟩
 let g:Fin M→Bool→ Fin 2→ Fin (1+4*M):=fun m s u=>
  ⟨1+(4*m.1+(if s then 2 else 0)+u.1),by have:=m.2;have:=u.2;cases s<;>simp<;>omega⟩
 rw[←Finset.add_sum_erase _ _ (dD Q),add_right_inj,sum_comm (s:=(Finset.univ:Finset Bool))]
 have o:(∑ m:Fin M,∑ s:Bool,∑ u:Fin 2,f (g m s u))=∑ x:(Fin M×Bool) ×Fin 2,f (g x.1.1 x.1.2 x.2):=by
  rw[sum_prod_type,sum_prod_type]
 rw[o];symm
 refine sum_bij (fun x _=>g x.1.1 x.1.2 x.2) (fun x _=>mem_erase.mpr ⟨fun h=>by
   have:=tG Fin.val h;dsimp[g,Q]at this;omega,dD _⟩)
  (fun w _ x₂ _ Y=>by
   have J:=tG Fin.val Y;dsimp[g]at J;rcases w with⟨⟨y,d⟩,j⟩;rcases x₂ with⟨⟨D,e⟩,l⟩
   have:=j.2;have:=l.2;have hm:y=D:=tJ (by cases d<;>cases e<;>simp at J<;>omega);subst hm
   have hs:d=e:=by cases d<;>cases e<;>simp at J<;>first | rfl | omega
   subst hs;have hu:j=l:=tJ (by cases d<;>simp at J<;>omega)
   rw[hu])
  (fun k hk=>by
   have ae:k.1≠0:=(fun h=>(mem_erase.mp hk).1 (tJ h));have i:(k.1-1)/4<M:=by have:=k.2;omega
   let m:Fin M:=⟨(k.1-1)/4,i⟩;let r:=(k.1-1) % 4;let u:Fin 2:=⟨r % 2,by omega⟩
   have H:1+(4*m.1+(if (if 2≤r then true else false)=true then 2 else 0)+u.1)=k.1:=by
    have:r<4:=Nat.mod_lt _ (by omega);have:4*m.1+r=k.1-1:=Nat.div_add_mod (k.1-1) 4
    have:u.1=r % 2:=rfl;by_cases h2:2≤r<;>simp[h2]<;>omega
   exact⟨((m,if 2≤r then true else false),u),dD _,tJ H⟩)
  (fun _ _=>rfl)
private lemma kw{M:ℕ}(d:Fin M):(∑ m∈Finset.univ.erase d,(1:O)/((m.1-d.1+(d.1-m.1):ℕ):O)^2)≤
  2*∑ n∈range M,(1:O)/((n:O)+1)^2:=by
 let l:ℕ→ℕ→ℕ:=(fun a b=>a-b+(b-a));let Q:=(Finset.univ.erase d).filter fun m:Fin M=>m.1<d.1
 let Y:=(Finset.univ.erase d).filter fun m:Fin M=>¬m.1<d.1
 rw[←Finset.sum_filter_add_sum_filter_not (Finset.univ.erase d) (fun m:Fin M=>m.1<d.1)]
 have aa:(∑ m∈Q,(1:O)/((l m.1 d.1:ℕ):O)^2)≤∑ n∈range M,(1:O)/((n:O)+1)^2:=by
  have w:(∑ m∈Q,(1:O)/((l m.1 d.1:ℕ):O)^2)=∑ n∈range d.1,(1:O)/((n:O)+1)^2:=
   sum_bij (fun m _=>d.1-1-m.1) (fun m j=>mem_range.mpr (by have:=(mem_filter.mp j).2;omega))
    (fun o e r i he=>tJ (by have:=(mem_filter.mp e).2;have:=(mem_filter.mp i).2;omega))
    (fun n D=>by
     have H:n<d.1:=mem_range.mp D;let m:Fin M:=⟨d.1-1-n,by have:=d.2;omega⟩
     have y:m≠d:=fun h=>by have:=tG Fin.val h;dsimp[m]at this;omega
     exact⟨m,mem_filter.mpr ⟨mem_erase.mpr ⟨y,dD _⟩,by dsimp[m];omega⟩,by dsimp[m];omega⟩)
    (fun m j=>by
     have:=(mem_filter.mp j).2;have J:l m.1 d.1=(d.1-1-m.1)+1:=by dsimp[l];omega
     rw[J];push_cast;rfl)
  rw[w]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono d.2.le) (fun _ _ _=>by positivity)
 have ac:(∑ m∈Y,(1:O)/((l m.1 d.1:ℕ):O)^2)≤∑ n∈range M,(1:O)/((n:O)+1)^2:=by
  have w:(∑ m∈Y,(1:O)/((l m.1 d.1:ℕ):O)^2)=∑ n∈range (M-1-d.1),(1:O)/((n:O)+1)^2:=
   sum_bij (fun m _=>m.1-d.1-1) (fun m j=>mem_range.mpr (by
     have:=m.2;have:m.1≠d.1:=fun h=>(mem_erase.mp (mem_filter.mp j).1).1 (tJ h)
     have:=(mem_filter.mp j).2;omega))
    (fun o e r i he=>tJ (by
     have:o.1≠d.1:=fun h=>(mem_erase.mp (mem_filter.mp e).1).1 (tJ h)
     have:r.1≠d.1:=fun h=>(mem_erase.mp (mem_filter.mp i).1).1 (tJ h)
     have:=(mem_filter.mp e).2;have:=(mem_filter.mp i).2;omega))
    (fun n D=>by
     have H:n<M-1-d.1:=mem_range.mp D;let m:Fin M:=⟨d.1+1+n,by have:=d.2;omega⟩
     have y:m≠d:=fun h=>by have:=tG Fin.val h;dsimp[m]at this;omega
     exact⟨m,mem_filter.mpr ⟨mem_erase.mpr ⟨y,dD _⟩,by dsimp[m];omega⟩,by dsimp[m];omega⟩)
    (fun m j=>by
     have:m.1≠d.1:=(fun h=>(mem_erase.mp (mem_filter.mp j).1).1 (tJ h));have:=(mem_filter.mp j).2
     have J:l m.1 d.1=(m.1-d.1-1)+1:=by dsimp[l];omega
     rw[J];push_cast;rfl)
  rw[w]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
   (fun _ _ _=>by positivity)
 linarith
private lemma ko{α:Type*} [Fintype α] [DecidableEq α](a:α)(f:α→Z):
 (∑ b:α,f b)=f a+∑ b:α,if b=a then 0 else f b:=by
 calc
  (∑ b:α,f b)
   =∑ b:α,((if b=a then f a else 0)+(if b=a then 0 else f b)):=
    dF fun b _=>by by_cases d:b=a<;>simp[d]
  _=(∑ b:α,if b=a then f a else 0)+∑ b:α,if b=a then 0 else f b:=sum_add_distrib
  _=f a+∑ b:α,if b=a then 0 else f b:=by rw[Finset.sum_ite_eq',if_pos (dD a)]
private lemma qT{t:O}(ht:t∈dH)(j:qC):tD (fun i:qC=>‖qw t i j‖)∧(∑' i:qC,‖qw t i j‖)≤(3/50:O):=by
 have ap: |t| ≤5∧3≤ |t| :=by
  rw[abs_of_neg (by linarith[ht.2])];exact⟨by linarith[ht.1],by linarith[ht.2]⟩
 let r:qU→ Fin 2→O:=fun p c=>
  if q8 p=j.1∨qZ p.1 c≠j.2.2 then 0
  else if p.1.1=0 then 15*qs
  else u3/(‖qO (q8 p)-qO j.1‖-u3)^2
 have aq:∀(p:qU) (c:Fin 2),tD (fun d:ℕ=>‖qw t (p,d,c) j‖)∧(∑' d:ℕ,‖qw t (p,d,c) j‖)≤r p c:=by
  intro p c;by_cases D:q8 p=j.1∨qZ p.1 c≠j.2.2
  · have hz:∀d:ℕ,‖qw t (p,d,c) j‖=0:=fun d=>by
     rcases D with h1 | h2
     · simp[qw,qy,h1]
     · simp[qw,qy,h2]
    simp only[r,D,↓reduceIte,hz];exact⟨summable_zero,by simp⟩
  · simp only[r,D,↓reduceIte];push Not at D;have bd:2≤‖qO (q8 p)-qO j.1‖:=pJ D.1;by_cases ak:p.1.1=0
    · simp only[ak,↓reduceIte];have ax:p.1=qb:=tJ ak
      have af:∀d:ℕ,‖qw t (p,d,c) j‖≤5*qs^(max d 1):=by
       intro d;have br:‖pu (qO (q8 p)) (qO j.1) j.2.1 d‖≤1:=uO bd j.2.1 d;have Q:0<qs:=qP
       have a9:qs≤1:=(by unfold qs;norm_num);obtain⟨pk,pb⟩:=p;dsimp at ak ax;subst ax
       by_cases al:((qb,pb),d,c)=qu∨((qb,pb),d,c)=uh
       · simp only[qw,al,↓reduceIte,norm_zero];exact sF (by norm_num) (gG Q.le _)
       · simp only[qw,al,↓reduceIte,qy];split_ifs with hmc
         · rw[sE,wJ,cV];refine yP (aZ (gK _) br) ?_;simp only[qX,show qb.1=0 from rfl,↓reduceIte]
           split_ifs with hsc
           · have au:1≤d:=by
              rcases d with _ | d
              · exfalso;apply al;rcases hsc with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
                · exact inl rfl
                · exact inr rfl
              · omega
             rw[Nat.max_eq_left au,abs_mul,fH,wK (pow_pos Q d)];exact zG ap.1 (gG Q.le d)
           · rw[fH,abs_div,wK (pow_pos Q _)]
             have cb:qs^(d+2)≤qs^(max d 1):=pow_le_pow_of_le_one Q.le a9 (by omega)
             exact yP (div_le_self (gG Q.le _) (by linarith[ap.2]))
              (by linarith[gG Q.le (max d 1)])
         · exact elim (hmc D)
      have ay:HasSum (fun d:ℕ=>5*qs^(max d 1)) (5*qs+5*qs*(1-qs)⁻¹):=by
       have bs:=(hasSum_geometric_of_lt_one qP.le (by unfold qs;norm_num)).mul_left (5*qs)
       have hg:HasSum (fun d:ℕ=>5*qs^(max (d+1) 1)) (5*qs*(1-qs)⁻¹):=bs.congr_fun fun d=>by
        change 5*qs^(max (d+1) 1)=5*qs*qs^d;rw[Nat.max_eq_left (by omega),pow_succ];ring
       exact(hasSum_nat_add_iff' (f:=fun d:ℕ=>5*qs^(max d 1)) 1).mp (by
        rw[Finset.sum_range_one,Nat.max_eq_right (Nat.zero_le 1),pow_one,zV]
        exact hg)
      have az:=gS (fun _=>zO _) af ay.summable;refine⟨az,?_⟩
      calc
       (∑' d:ℕ,‖qw t (p,d,c) j‖)
        ≤5*qs+5*qs*(1-qs)⁻¹:=by have h:=tsum_le_tsum af az ay.summable;rwa[ay.tsum_eq]at h
       _≤15*qs:=by
        have be:(1-qs)⁻¹≤2:= inv_le_of_inv_le₀ (by norm_num) (by unfold qs;norm_num)
        nlinarith[zT be qP.le]
    · simp only[ak,↓reduceIte];have am:=kb pU (by unfold u3;linarith:1+u3≤‖qO (q8 p)-qO j.1‖) j.2.1
      have av:∀d:ℕ,‖qw t (p,d,c) j‖≤u3^(d+1)*‖pu (qO (q8 p)) (qO j.1) j.2.1 d‖:=fun d=>by
       simp only[qw,qy,qX,ak,↓reduceIte];split_ifs
       · rw[gC];exact sF (gG pU.le _) (zO _)
       · simp only[norm_mul,norm_real,norm_eq_abs,abs_pow,abs_neg,abs_of_pos pU,le_refl]
      have a6:=gS (fun _=>zO _) av am.1;exact⟨a6,yP (tsum_le_tsum av a6 am.1) am.2⟩
 let aA:(qU×Fin 2) ×ℕ ≃ qC:=
  {
   toFun:=fun x=>(x.1.1,x.2,x.1.2)
   invFun:=fun i=>((i.1,i.2.2),i.2.1)
   left_inv:=fun⟨⟨_,_⟩,_⟩=>rfl
   right_inv:=fun⟨_,_,_⟩=>rfl }
 have ac:tD (fun x:(qU×Fin 2) ×ℕ=>‖qw t (aA x) j‖):=(summable_prod_of_nonneg fun _=>zO _).mpr
   ⟨fun pc=>(aq pc.1 pc.2).1,summable_of_hasFiniteSupport (Set.toFinite _)⟩
 refine⟨(summable_iff aA).mp ac,?_⟩;rw[←aA.tsum_eq,ac.tsum_prod,tsum_fintype,sum_prod_type]
 have a2:(∑ p:qU,∑ c:Fin 2,∑' d:ℕ,‖qw t (p,d,c) j‖)≤∑ p:qU,(if p.1.1=0 then 15*qs
   else if q8 p=j.1 then 0
   else u3/(‖qO (q8 p)-qO j.1‖-u3)^2):=by
  refine sum_le_sum fun p _=> ?_
  refine yP (sum_le_sum fun c _=>(aq p c).2) ?_
  have ba:∀c:Fin 2,c≠qZ p.1 j.2.2→ r p c=0:=fun c hc=>by
   have aH:qZ p.1 c≠j.2.2:=(fun h=>hc (by rw[←h,ot]));simp[r,aH]
  rw[sum_eq_single (qZ p.1 j.2.2) (fun c _ hc=>ba c hc) (fun h=>elim (h (dD _)))]
  simp only[r,ot,ne_eq,not_true_eq_false,or_false]
  by_cases ak:p.1.1=0<;>by_cases hm:q8 p=j.1<;>simp[ak,hm,qP.le]
 refine yP a2 ?_
 let o:qU→O:=fun q=>
  if q.1.1=0 then 15*qs
  else if q=j.1 then 0
  else u3/(‖qO q-qO j.1‖-u3)^2
 have a3:(∑ p:qU,o (q8 p))=∑ q:qU,o q:=
  Fintype.sum_bijective q8 (Involutive.bijective ji) _ _ fun _=>rfl
 change(∑ p:qU,o (q8 p))≤_;rw[a3,sum_prod_type]
 have ah:(∑ b:Bool,o (qb,b))=30*qs:=by simp[o,show qb.1=0 from rfl];ring
 let mkH:Fin ud→Bool→ Fin 2→ Fin qD:=fun m s u=>
  ⟨1+(4*m.1+(if s then 2 else 0)+u.1),by have:=m.2;have:=u.2;unfold qD;cases s<;>simp<;>omega⟩
 have a4:(∑ k:Fin qD,∑ b:Bool,o (k,b))=
  30*qs+∑ s:Bool,∑ m:Fin ud,∑ u:Fin 2,∑ b:Bool,o (mkH m s u,b):=by
  rw[←ah];exact kn (M:=ud) (fun k:Fin (1+4*ud)=>∑ b:Bool,o (k,b))
 refine yP (le_of_eq a4) ?_
 have y:∀(m:Fin ud) (s:Bool) (u:Fin 2),qt (mkH m s u)=(if s then(-1:O)else 1)*
   (1000*((m.1:O)+1)+if u.1=0 then 0 else 2):=by
  intro m s u;have aH:(mkH m s u).1≠0:=by dsimp[mkH];omega
  have bf:((mkH m s u).1-1)/4=m.1:=by have:=u.2;dsimp[mkH];cases s<;>simp<;>omega
  have bg:((mkH m s u).1-1) % 4=(if s then 2 else 0)+u.1:=by
   have:=u.2;dsimp[mkH];cases s<;>simp<;>omega
  unfold qt;dsimp only;rw[if_neg aH,bf,bg];have hu:u.1=0∨u.1=1:=by have:=u.2;omega
  cases s<;>rcases hu with hu | hu<;>(simp[hu];try linear_combination)
 have ab:∀q:qU,q.1.1≠0→ o q≤(16/961:O):=fun q bv=>by
  simp only[o,bv,↓reduceIte];split_ifs with he
  · norm_num
  · have hs:2≤‖qO q-qO j.1‖:=pJ he;have hd:(31/16:O)≤‖qO q-qO j.1‖-u3:=by unfold u3;linarith
    calc
     u3/(‖qO q-qO j.1‖-u3)^2
      ≤(1/16:O)/(31/16:O)^2:=by
       unfold u3
       exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (gP (by norm_num) hd 2)
     _=16/961:=by norm_num
 have Y:∀(m:Fin ud) (s:Bool) (d:ℕ),1≤d→(∀u:Fin 2,500*(d:O)+1≤ |qt (mkH m s u)-qt j.1.1|)→
  (∑ u:Fin 2,∑ b:Bool,o (mkH m s u,b))≤(10:O)^(-6:ℤ)*(1/(d:O)^2):=by
  intro m s d au bb;have ar:(0:O)<500*(d:O):=by have:(1:O)≤(d:O):=(by exact_mod_cast au);linarith
  have af:∀(u:Fin 2) (b:Bool),o (mkH m s u,b)≤(1/4:O)*((10:O)^(-6:ℤ)*(1/(d:O)^2)):=by
   intro u b;have aJ:(mkH m s u).1≠0:=(by dsimp[mkH];omega);simp only[o,aJ,↓reduceIte];split_ifs
   · positivity
   · have bw:500*(d:O)≤‖qO (mkH m s u,b)-qO j.1‖-u3:=by
      have bx: |(qO (mkH m s u,b)-qO j.1).im| = |qt (mkH m s u)-qt j.1.1| :=by
       rcases j with⟨⟨jk,jb⟩,_,_⟩
       cases b<;>cases jb<;>simp[qO,qf,qc]
      have h1:=gH (qO (mkH m s u,b)-qO j.1);rw[bx]at h1;have:=bb u;unfold u3;linarith
     calc
      u3/(‖qO (mkH m s u,b)-qO j.1‖-u3)^2
       ≤(1/16:O)/(500*(d:O))^2:=by
        unfold u3
        exact div_le_div_of_nonneg_left (by norm_num) (wP ar)
         (gP ar.le bw 2)
      _=(1/4:O)*((10:O)^(-6:ℤ)*(1/(d:O)^2)):=by
       have bz:(d:O)≠0:=(by positivity);have bA:(10:O)^(-6:ℤ)=1/1000000:=by norm_num
       rw[bA,bT];field_simp[bz];norm_num
  calc
   (∑ u:Fin 2,∑ b:Bool,o (mkH m s u,b))
    ≤∑ _u:Fin 2,∑ _b:Bool,(1/4:O)*((10:O)^(-6:ℤ)*(1/(d:O)^2)):=
     sum_le_sum fun u _=>sum_le_sum fun b _=>af u b
   _=(10:O)^(-6:ℤ)*(1/(d:O)^2):=by simp;ring
 have ad:∀s:Bool,(∀m:Fin ud,∀u:Fin 2,500*((m.1:O)+1)+1≤ |qt (mkH m s u)-qt j.1.1|)→
  (∑ m:Fin ud,∑ u:Fin 2,∑ b:Bool,o (mkH m s u,b))≤2*(10:O)^(-6:ℤ):=by
  intro s bh
  calc
   (∑ m:Fin ud,∑ u:Fin 2,∑ b:Bool,o (mkH m s u,b))
    ≤∑ m:Fin ud,(10:O)^(-6:ℤ)*(1/((m.1:O)+1)^2):=sum_le_sum fun m _=>by
      simpa[Nat.cast_add,Nat.cast_one]using
       Y m s (m.1+1) (by omega) (fun u=>by push_cast;exact bh m u)
   _=(10:O)^(-6:ℤ)*∑ n∈range ud,(1:O)/((n:O)+1)^2:=by
    rw[←mul_sum,Fin.sum_univ_eq_sum_range (fun n=>(1:O)/((n:O)+1)^2) ud]
   _≤(10:O)^(-6:ℤ)*2:=zT (oJ ud) (by norm_num)
   _=2*(10:O)^(-6:ℤ):=cD _ _
 have aa:(10:O)^(-6:ℤ)=1/1000000:=(by norm_num);have ai:qs=1/1000000000000:=by unfold qs;norm_num
 by_cases bB:j.1.1.1=0
 · have bM:qt j.1.1=0:=by simp[qt,bB]
   have aU:∀s:Bool,(∑ m:Fin ud,∑ u:Fin 2,∑ b:Bool,o (mkH m s u,b))≤2*(10:O)^(-6:ℤ):=fun s=>
    ad s fun m u=>by
     rw[bM,gF,y];have bN:(0:O)≤(m.1:O):=gJ _
     have bi:(500:O)*((m.1:O)+1)+1≤1000*((m.1:O)+1)+if u.1=0 then 0 else 2:=by split_ifs<;>linarith
     cases s<;>simp only[↓reduceIte,false_eq_true,one_mul,neg_one_mul,abs_neg]<;>
      exact yP bi (le_abs_self _)
   have bj:=aU false;have bk:=aU true;rw[sum_bool];rw[aa]at bj bk;rw[ai];linarith[gM bk bj]
 · let H:ℕ→ℕ→ℕ:=fun a b=>a-b+(b-a)
   let e:Fin ud:=⟨(j.1.1.1-1)/4,by have:=j.1.1.2;unfold qD at this;omega⟩;let ae:=(j.1.1.1-1) % 4
   let l:Bool:= if 2≤ae then true else false;let w:Fin 2:=⟨ae % 2,by omega⟩
   have an:j.1.1=mkH e l w:=tJ (by
    have cf:ae<4:=Nat.mod_lt _ (by omega)
    have a5:4*((j.1.1.1-1)/4)+ae=j.1.1.1-1:=Nat.div_add_mod _ 4
    change j.1.1.1=1+(4*((j.1.1.1-1)/4)+(if l=true then 2 else 0)+ae % 2)
    dsimp[l];by_cases h2:2≤ae<;>simp[h2]<;>omega)
   have a7:(∑ m:Fin ud,∑ u:Fin 2,∑ b:Bool,o (mkH m (!l) u,b))≤2*(10:O)^(-6:ℤ):=ad (!l) fun m u=>by
     rw[an,y,y];have bN:(0:O)≤(m.1:O):=gJ _;have b6:(0:O)≤(e.1:O):=gJ _
     have cg:(0:O)≤ if u.1=0 then 0 else 2:=by split_ifs<;>norm_num
     have ch:(0:O)≤ if w.1=0 then 0 else 2:=by split_ifs<;>norm_num
     cases l<;>simp only[Bool.not_true,Bool.not_false,↓reduceIte,
      false_eq_true,one_mul,neg_one_mul]<;>rw[le_abs]<;>
      [exact inr (by linarith);exact inl (by linarith)]
   have aj:(∑ u:Fin 2,∑ b:Bool,o (mkH e l u,b))≤48/961:=by
    have J:o (mkH e l w,j.1.2)=0:=by
     have aJ:(mkH e l w).1≠0:=by dsimp[mkH];omega
     have b0:(mkH e l w,j.1.2)=j.1:=Prod.ext an.symm rfl;dsimp[o];rw[if_neg aJ,if_pos b0]
    have hn:∀(u:Fin 2) (b:Bool),o (mkH e l u,b)≤16/961:=fun u b=>ab _ (by dsimp[mkH];omega)
    have ci:=hn 0 false;have cj:=hn 0 true;have ck:=hn 1 false;have cl:=hn 1 true
    have ao:w=0∨w=1:=by
     have:=w.2;have h:w.1=0∨w.1=1:=by omega
     rcases h with h | h<;>[exact inl (Fin.ext h);exact inr (Fin.ext h)]
    simp only[sum_univ_two,sum_bool];rcases ao with bc | bc
    · rw[bc]at J;cases hjb:j.1.2<;>(rw[hjb]at J;linarith)
    · rw[bc]at J;cases hjb:j.1.2<;>(rw[hjb]at J;linarith)
   have ag:(∑ m∈Finset.univ.erase e,∑ u:Fin 2,∑ b:Bool,o (mkH m l u,b))≤4*(10:O)^(-6:ℤ):=by
    have b1:∀m∈Finset.univ.erase e,(∑ u:Fin 2,∑ b:Bool,o (mkH m l u,b))≤
      (10:O)^(-6:ℤ)*(1/((H m.1 e.1:ℕ):O)^2):=by
     intro m hm;have aH:m.1≠e.1:=fun h=>(mem_erase.mp hm).1 (tJ h)
     have au:1≤H m.1 e.1:=(by dsimp[H];omega);refine Y m l (H m.1 e.1) au fun u=> ?_
     have aV:((H m.1 e.1:ℕ):O)= |(m.1:O)-(e.1:O)| :=by
      dsimp[H];rcases lt_or_gt_of_ne aH with h1 | h1
      · have av:(m.1:O)≤(e.1:O):=by exact_mod_cast h1.le
        simp[Nat.sub_eq_zero_of_le h1.le,Nat.cast_sub h1.le,abs_of_nonpos (sub_nonpos.mpr av)]
      · have av:(e.1:O)≤(m.1:O):=by exact_mod_cast h1.le
        simp[Nat.sub_eq_zero_of_le h1.le,Nat.cast_sub h1.le,abs_of_nonneg (sub_nonneg.mpr av)]
     have a8:(1:O)≤ |(m.1:O)-(e.1:O)| :=by rw[←aV];exact_mod_cast au
     have a0: |(if u.1=0 then(0:O)else 2) - (if w.1=0 then(0:O)else 2)| ≤2:=by split_ifs<;>norm_num
     rw[aV,an,y,y,←mul_sub,abs_mul];have b2: |(if l then(-1:O)else 1)| =1:=by cases l<;>norm_num
     rw[b2,cA];set dm:O:=(m.1:O)-(e.1:O)
     set de:O:=(if u.1=0 then(0:O)else 2)-(if w.1=0 then(0:O)else 2)
     have bl:(1000*((m.1:O)+1)+if u.1=0 then 0 else 2) -
      (1000*((e.1:O)+1)+if w.1=0 then 0 else 2)=1000*dm+de:=by
      dsimp[dm,de];ring
     rw[bl];have cm:=abs_le.mp a0;rcases le_or_gt 0 dm with a5 | a5
     · rw[wL a5]at a8 ⊢;rw[le_abs];left;linarith
     · rw[abs_of_neg a5]at a8 ⊢;rw[le_abs];right;linarith
    refine yP (sum_le_sum b1) ?_;rw[←mul_sum];have b8:=kw e;have b9:=oJ ud;rw[aa];nlinarith
   have a1:(∑ m:Fin ud,∑ u:Fin 2,∑ b:Bool,o (mkH m l u,b))≤48/961+4*(10:O)^(-6:ℤ):=by
    rw[←Finset.add_sum_erase _ _ (dD e)];exact gM aj ag
   have bm:(∑ s:Bool,∑ m:Fin ud,∑ u:Fin 2,∑ b:Bool,o (mkH m s u,b))=
    (∑ m:Fin ud,∑ u:Fin 2,∑ b:Bool,o (mkH m l u,b))+
    (∑ m:Fin ud,∑ u:Fin 2,∑ b:Bool,o (mkH m (!l) u,b)):=by
    cases l
    · rw[sum_bool,add_comm];rfl
    · rw[sum_bool];rfl
   rw[bm];rw[aa]at a1 a7;rw[ai];linarith[gM a1 a7]
private lemma pF{e l:O}(h1:e∈dH) (h2:l∈dH) (j:qC):tD (fun i:qC=>‖qw e i j-qw l i j‖)∧
 (∑' i:qC,‖qw e i j-qw l i j‖)≤ |e-l| :=by
 have ao:3≤ |e| :=by rw[abs_of_neg (by linarith[h1.2])];linarith[h1.2]
 have ap:3≤ |l| :=by rw[abs_of_neg (by linarith[h2.2])];linarith[h2.2]
 have Q:e≠0:=(by linarith[h1.2]);have Y:l≠0:=by linarith[h2.2]
 have r:∀(p:qU) (c:Fin 2),tD (fun d:ℕ=>‖qw e (p,d,c) j-qw l (p,d,c) j‖)∧
  (∑' d:ℕ,‖qw e (p,d,c) j-qw l (p,d,c) j‖)≤ if p.1.1=0 then 3*qs* |e-l| else 0:=by
  intro p c;by_cases y:p.1.1=0
  · simp only[y,↓reduceIte]
    have D:∀d:ℕ,‖qw e (p,d,c) j-qw l (p,d,c) j‖≤ |e-l| *qs^(max d 1):=by
     intro d;by_cases o:(p,d,c)=qu∨(p,d,c)=uh
     · simp only[qw,o,↓reduceIte,sub_self,norm_zero];exact sF (gK _) (gG qP.le _)
     · simp only[qw,o,↓reduceIte,qy];split_ifs with hmc
       · rw[←sub_mul,sE,←ofReal_sub,wJ,cV];have ag:=uO (pJ hmc.1) j.2.1 d
         refine yP (aZ (gK _) ag) ?_;simp only[qX,y,↓reduceIte];split_ifs with hsc
         · have ah:1≤d:=by
            obtain⟨pk,pb⟩:=p;have ai:pk=qb:=tJ y;subst ai;rcases d with _ | d
            · exfalso;apply o;rcases hsc with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact inl rfl
              · exact inr rfl
            · omega
           rw[Nat.max_eq_left ah,show -e*qs^d - -l*qs^d= -(e-l)*qs^d by ring,
            abs_mul,fH,wK (pow_pos qP d)]
         · have ab: -(qs^(d+2)/e) - -(qs^(d+2)/l)=(e-l)*qs^(d+2)/(e*l):=by field_simp[Q,Y];ring
           rw[ab,abs_div,abs_mul,abs_mul,wK (pow_pos qP _)];have ac:1≤ |e| * |l| :=by nlinarith
           refine yP (div_le_self (sF (gK _) (gG qP.le _)) ac) (zT
             (pow_le_pow_of_le_one qP.le (by unfold qs;norm_num) (by omega))
             (gK _))
       · simp only[sub_self,norm_zero];exact sF (gK _) (gG qP.le _)
    have H:HasSum (fun d:ℕ=> |e-l| *qs^(max d 1)) (|e-l| *qs+ |e-l| *qs*(1-qs)⁻¹):=by
     have aj:=(hasSum_geometric_of_lt_one qP.le (by unfold qs;norm_num)).mul_left (|e-l| *qs)
     have hg:HasSum (fun d:ℕ=> |e-l| *qs^(max (d+1) 1)) (|e-l| *qs*(1-qs)⁻¹):=aj.congr_fun fun d=>by
      change |e-l| *qs^(max (d+1) 1)= |e-l| *qs*qs^d
      rw[Nat.max_eq_left (by omega),pow_succ];ring
     refine(hasSum_nat_add_iff' (f:=fun d:ℕ=> |e-l| *qs^(max d 1)) 1).mp ?_
     rw[Finset.sum_range_one,Nat.max_eq_right (Nat.zero_le 1),pow_one,zV];exact hg
    have J:=gS (fun _=>zO _) D H.summable;refine⟨J,?_⟩;have ak:=tsum_le_tsum D J H.summable
    rw[H.tsum_eq]at ak
    have al:qs+qs*(1-qs)⁻¹≤3*qs:=by
     have ad:(1-qs)⁻¹≤2:= inv_le_of_inv_le₀ (by norm_num) (by unfold qs;norm_num)
     nlinarith[zT ad qP.le]
    nlinarith[gK (e-l)]
  · simp only[y,↓reduceIte]
    have hz:∀d:ℕ,‖qw e (p,d,c) j-qw l (p,d,c) j‖=0:=fun d=>by simp[qw,qy,qX,y]
    simp only[hz];exact⟨summable_zero,by simp⟩
 let w:(qU×Fin 2) ×ℕ ≃ qC:=
  {
   toFun:=fun x=>(x.1.1,x.2,x.1.2)
   invFun:=fun i=>((i.1,i.2.2),i.2.1)
   left_inv:=fun⟨⟨_,_⟩,_⟩=>rfl
   right_inv:=fun⟨_,_,_⟩=>rfl }
 have aa:tD (fun x:(qU×Fin 2) ×ℕ=>‖qw e (w x) j-qw l (w x) j‖):=
  (summable_prod_of_nonneg fun _=>zO _).mpr
   ⟨fun pc=>(r pc.1 pc.2).1,summable_of_hasFiniteSupport (Set.toFinite _)⟩
 refine⟨(summable_iff w).mp aa,?_⟩;rw[←w.tsum_eq,aa.tsum_prod,tsum_fintype,sum_prod_type]
 calc
  (∑ p:qU,∑ c:Fin 2,∑' d:ℕ,‖qw e (p,d,c) j-qw l (p,d,c) j‖)
   ≤∑ p:qU,∑ _c:Fin 2,(if p.1.1=0 then 3*qs* |e-l| else 0):=
    sum_le_sum fun p _=>sum_le_sum fun c _=>(r p c).2
  _=12*qs* |e-l| :=by
   rw[sum_prod_type,sum_eq_single qb (fun k _ hk=>by
     have am:k.1≠0:=fun h=>hk (Fin.ext h)
     simp[am])
    (fun h=>elim (h (dD _)))]
   simp[show qb.1=0 from rfl];ring
  _≤ |e-l| :=by have:12*qs≤1:=(by unfold qs;norm_num);nlinarith[gK (e-l)]
private lemma pX:qu≠uh:=by intro h;have:=tG (fun i:qC=> i.1.2) h;simp[qu,uh]at this
private def qH:lp (fun _:qC=>Z) 1:=⟨fun i=> if i=qu∨i=uh then 1 else 0,memℓp_gen (by
   refine summable_of_ne_finset_zero (s:={qu,uh}) fun i hi=> ?_
   simp only[Finset.mem_insert,Finset.mem_singleton]at hi
   simp[hi])⟩
private lemma oK:‖qH‖=2:=by
 have d:‖qH‖=∑' i:qC,‖qH i‖:=by simpa using lp.norm_eq_tsum_rpow bZ qH
 rw[d,tsum_eq_sum (s:={qu,uh}) fun i hi=>by
  simp only[Finset.mem_insert,Finset.mem_singleton]at hi;simp[qH,hi]]
 rw[Finset.sum_pair pX];simp[qH];norm_num
private def om:NNReal:=⟨3/50,by norm_num⟩
private lemma ou:om<1:=by
 exact_mod_cast (show(3/50:O)<1 by norm_num)
private def qV(t:O)(d:t∈dH):lp (fun _:qC=>Z) 1:=ContractingWith.fixedPoint
  (fun u=>uq (qw t) om.coe_nonneg (qT d) (qH+u))
  (pK (qw t) ou (qT d) qH)
private lemma oL(t:O)(d:t∈dH):qV t d=uq (qw t) om.coe_nonneg (qT d) (qH+qV t d):=
 (ContractingWith.fixedPoint_isFixedPt (pK (qw t) ou (qT d) qH)).symm
private lemma ja(t:O)(d:t∈dH):qV t d qu=0:=by rw[oL];change ∑' j,qw t qu j*_=0;simp[qw]
private lemma jq(t:O)(d:t∈dH):qV t d uh=0:=by rw[oL];change ∑' j,qw t uh j*_=0;simp[qw]
private lemma ov(t:O)(d:t∈dH):‖qV t d‖≤1/7:=by
 have e:‖qV t d‖≤(3/50:O)*‖qH+qV t d‖:=by
  conv_lhs=>rw[oL t d]
  exact pA (qw t) om.coe_nonneg (qT d) _
 have h:‖qH+qV t d‖≤2+‖qV t d‖:=(by simpa[oK]using yV qH (qV t d));linarith
private lemma kT{e d:O}(l:e∈dH) (h:d∈dH):‖qV e l-qV d h‖≤3* |e-d| :=by
 let v₁:=qH+qV e l;let o:=qH+qV d h
 have y:‖v₁‖≤15/7:=by
  calc
   ‖v₁‖≤‖qH‖+‖qV e l‖:=yV _ _
   _≤2+1/7:=by rw[oK];linarith[ov e l]
   _=15/7:=by norm_num
 let H:qC→qC→Z:=fun i j=>qw e i j-qw d i j
 have r:qV e l-qV d h=uq H (gK (e-d)) (pF l h) v₁+uq (qw d) om.coe_nonneg (qT h) (qV e l-qV d h):=by
  have J:=oL e l;have Q:=oL d h
  conv_lhs=>rw[J,Q]
  have w:uq (qw e) om.coe_nonneg (qT l) v₁ - uq (qw d) om.coe_nonneg (qT h) v₁=
   uq H (gK (e-d)) (pF l h) v₁:=by
   apply lp.ext;funext i
   change(∑' j,qw e i j*v₁ j)-(∑' j,qw d i j*v₁ j)=∑' j,(qw e i j-qw d i j)*v₁ j
   rw[←(((pv (qw e) om.coe_nonneg (qT l) v₁).1 i).of_norm).tsum_sub
    (((pv (qw d) om.coe_nonneg (qT h) v₁).1 i).of_norm)]
   exact dE fun j=>(sub_mul _ _ _).symm
  have D:uq (qw d) om.coe_nonneg (qT h) v₁ - uq (qw d) om.coe_nonneg (qT h) o=
   uq (qw d) om.coe_nonneg (qT h) (qV e l-qV d h):=by
   rw[kK (qw d) om.coe_nonneg (qT h) v₁ o,show v₁ - o=qV e l-qV d h by dsimp[v₁,o];abel]
  rw[←w,←D];abel
 have Y:‖qV e l-qV d h‖≤ |e-d| *‖v₁‖+(3/50:O)*‖qV e l-qV d h‖:=by
  conv_lhs=>rw[r]
  refine yP (yV _ _) (gM (pA H (gK _) (pF l h) v₁) (pA (qw d) om.coe_nonneg (qT h) _))
 have hm: |e-d| *‖v₁‖≤(15/7:O)* |e-d| :=by have:=zT y (gK (e-d));linarith
 linarith[gK (e-d)]
private def qL(i:qC):qC:=((qJ i.1.1,!i.1.2),i.2.1,pa i.2.2)
private lemma uv:Involutive qL:=fun⟨⟨k,b⟩,d,c⟩=>by simp[qL,uL,pW]
private def oA:qC ≃ qC:=uv.toPerm
private def qG(i:qC):qC:=((qJ i.1.1,i.1.2),i.2.1,i.2.2)
private lemma us:Involutive qG:=fun⟨⟨k,b⟩,d,c⟩=>by simp[qG,uL]
private def oY:qC ≃ qC:=us.toPerm
private lemma kZ(t:O)(i j:qC):qy t (qL i) (qL j)=(-1:Z)^i.2.1*(-1:Z)^j.2.1*qy t i j:=by
 have hm:(q8 (qL i).1≠(qL j).1)↔(q8 i.1≠j.1):=by
  refine not_congr ⟨fun h=> ?_,fun h=> ?_⟩
  · rcases i with⟨⟨l,o⟩,_,_⟩;rcases j with⟨⟨y,r⟩,_,_⟩
    have D:qJ l=qJ y:=tG Prod.fst h;have H:o=(!r):=by simpa[qL,q8]using tG Prod.snd h
    have J:l=y:=(by rw[←uL l,D,uL]);have d:(!o)=r:=(by rw[H,Bool.not_not]);exact Prod.ext J d
  · rcases i with⟨⟨l,o⟩,_,_⟩;rcases j with⟨⟨y,r⟩,_,_⟩
    have D:l=y:=tG Prod.fst h;have H:(!o)=r:=tG Prod.snd h;have d:o=(!r):=by rw[←H,Bool.not_not]
    exact Prod.ext (tG qJ D) (by simpa[qL,q8]using d)
 have ha:(qZ (qL i).1.1 (qL i).2.2=(qL j).2.2)↔(qZ i.1.1 i.2.2=j.2.2):=by
  dsimp[qL];rw[kY,jj]
  exact⟨fun h=>by
   rw[←pW (qZ _ _),h,pW],
   tG pa⟩
 unfold qy;by_cases w:q8 i.1≠j.1∧qZ i.1.1 i.2.2=j.2.2
 · have e:q8 (qL i).1≠(qL j).1∧qZ (qL i).1.1 (qL i).2.2=(qL j).2.2:=⟨hm.mpr w.1,ha.mpr w.2⟩
   rw[if_pos e,if_pos w]
   have hs:qX (qL i).1 t (qL i).2.1 (qL i).2.2=qX i.1 t i.2.1 i.2.2:=jl i.1 t i.2.1 i.2.2
   have Q:qO (q8 (qL i).1)= -qO (q8 i.1):=by simpa[qL,q8]using kJ (q8 i.1)
   have Y:qO (qL j).1= -qO j.1:=kJ j.1;rw[hs,Q,Y];dsimp[qL];rw[ju];ring
 · have e:¬(q8 (qL i).1≠(qL j).1∧
    qZ (qL i).1.1 (qL i).2.2=(qL j).2.2):=fun h=>w ⟨hm.mp h.1,ha.mp h.2⟩
   rw[if_neg e,if_neg w,mul_zero]
private lemma kL(t:O)(i j:qC):qy t (qG i) (qG j)=star (qy t i j):=by
 have r:(q8 (qG i).1≠(qG j).1)↔(q8 i.1≠j.1):=by
  refine not_congr ⟨fun h=> ?_,fun h=> ?_⟩
  · rcases i with⟨⟨w,D⟩,_,_⟩;rcases j with⟨⟨H,J⟩,_,_⟩
    simp only[qG,q8,Prod.mk.injEq]at h ⊢;exact⟨by rw[←uL w,h.1,uL],h.2⟩
  · rcases i with⟨⟨w,D⟩,_,_⟩;rcases j with⟨⟨H,J⟩,_,_⟩
    simp only[qG,q8,Prod.mk.injEq]at h ⊢;exact⟨tG qJ h.1,h.2⟩
 have y:(qZ (qG i).1.1 (qG i).2.2=(qG j).2.2)↔(qZ i.1.1 i.2.2=j.2.2):=by dsimp[qG];rw[kY]
 unfold qy;by_cases e:q8 i.1≠j.1∧qZ i.1.1 i.2.2=j.2.2
 · have d:q8 (qG i).1≠(qG j).1∧qZ (qG i).1.1 (qG i).2.2=(qG j).2.2:=⟨r.mpr e.1,y.mpr e.2⟩
   rw[if_pos d,if_pos e]
   have Q:qX (qG i).1 t (qG i).2.1 (qG i).2.2=qX i.1 t i.2.1 i.2.2:=jd i.1 t i.2.1 i.2.2
   have l:qO (q8 (qG i).1)=star (qO (q8 i.1)):=kB (q8 i.1);have o:qO (qG j).1=star (qO j.1):=kB j.1
   rw[Q,l,o]
   change(qX i.1 t i.2.1 i.2.2:Z)*pu (star (qO (q8 i.1))) (star (qO j.1)) j.2.1 i.2.1=
    star ((qX i.1 t i.2.1 i.2.2:Z)*pu (qO (q8 i.1)) (qO j.1) j.2.1 i.2.1)
   rw[star_mul',jt];congr 1;exact(Complex.conj_ofReal _).symm
 · have d:¬(q8 (qG i).1≠(qG j).1∧qZ (qG i).1.1 (qG i).2.2=(qG j).2.2):=fun h=>e ⟨r.mp h.1,y.mp h.2⟩
   rw[if_neg d,if_neg e,star_zero]
private def kU(u:lp (fun _:qC=>Z) 1):lp (fun _:qC=>Z) 1:=⟨fun i=>(-1:Z)^i.2.1*u (qL i),memℓp_gen (by
  have d:tD (fun j=>‖u j‖):=by simpa using(lp.memℓp u).summable bZ
  have e:tD (fun i=>‖u (oA i)‖):=(summable_iff oA).mpr d
  simpa[oA]using e)⟩
private def ks(u:lp (fun _:qC=>Z) 1):lp (fun _:qC=>Z) 1:=⟨fun i=>star (u (qG i)),memℓp_gen (by
  have d:tD (fun j=>‖u j‖):=by simpa using(lp.memℓp u).summable bZ
  have e:tD (fun i=>‖u (oY i)‖):=(summable_iff oY).mpr d
  simpa[oY]using e)⟩
private lemma u7:qL qu=uh:=by simp[qL,qu,uh,pI,pa]
private lemma pB:qL uh=qu:=by simp[qL,qu,uh,pI,pa]
private lemma u0:qG qu=qu:=by simp[qG,qu,pI]
private lemma pe:qG uh=uh:=by simp[qG,uh,pI]
private lemma jm(t:O)(d:t∈dH):kU (qV t d)=qV t d:=by
 have l:kU qH=qH:=by
  apply lp.ext;funext i;change(-1:Z)^i.2.1*qH (qL i)=qH i
  have o:(qL i=qu∨qL i=uh)↔(i=qu∨i=uh):=by
   constructor<;>rintro(h | h)
   · right;rw[←uv i,h,u7]
   · left;rw[←uv i,h,pB]
   · right;rw[h,u7]
   · left;rw[h,pB]
  by_cases e:i=qu∨i=uh
  · have y:i.2.1=0:=by rcases e with rfl | rfl<;>rfl
    simp[qH,e,o.mpr e,y]
  · simp[qH,e,mt o.mp e]
 apply (pK (qw t) ou (qT d) qH).fixedPoint_unique
 change uq (qw t) om.coe_nonneg (qT d) (qH+kU (qV t d))=kU (qV t d)
 have r:qH+kU (qV t d)=kU (qH+qV t d):=by
  apply lp.ext;funext i
  conv_lhs=>rw[←l]
  change(-1:Z)^i.2.1*qH (qL i)+(-1:Z)^i.2.1*qV t d (qL i)=(-1:Z)^i.2.1*(qH (qL i)+qV t d (qL i))
  ring
 rw[r];set v:=qH+qV t d
 conv_rhs=>rw[oL t d]
 apply lp.ext;funext i
 change(∑' j,qw t i j*((-1:Z)^j.2.1*v (qL j)))=(-1:Z)^i.2.1*(∑' j,qw t (qL i) j*v j)
 rw[←oA.tsum_eq,←tsum_mul_left];refine dE fun j=> ?_
 change qw t i (qL j)*((-1:Z)^(qL j).2.1*v (qL (qL j)))=(-1:Z)^i.2.1*(qw t (qL i) j*v j);rw[uv]
 have w:(qL j).2.1=j.2.1:=rfl;rw[w]
 have D:qw t (qL i) j=(-1:Z)^i.2.1*(-1:Z)^j.2.1*qw t i (qL j):=by
  conv_lhs=>rw[←uv j]
  have o:(qL i=qu∨qL i=uh)↔(i=qu∨i=uh):=by
   constructor<;>rintro(h | h)
   · right;rw[←uv i,h,u7]
   · left;rw[←uv i,h,pB]
   · right;rw[h,u7]
   · left;rw[h,pB]
  by_cases e:i=qu∨i=uh
  · simp[qw,e,o.mpr e]
  · have H:¬(qL i=qu∨qL i=uh):=mt o.mp e;simp only[qw,e,H,↓reduceIte];have J:=kZ t i (qL j)
    rw[uv,w]at J;rwa[uv]
 rw[D];set Q:Z:=(-1:Z)^i.2.1;set p2:Z:=(-1:Z)^j.2.1;have Y:Q*Q=1:=by dsimp[Q];rw[←bT];norm_num
 linear_combination -(p2*qw t i (qL j)*v j)*Y
private lemma je(t:O)(d:t∈dH):ks (qV t d)=qV t d:=by
 have e:ks qH=qH:=by
  apply lp.ext;funext i;change star (qH (qG i))=qH i
  have r:(qG i=qu∨qG i=uh)↔(i=qu∨i=uh):=by
   constructor<;>rintro(h | h)
   · left;rw[←us i,h,u0]
   · right;rw[←us i,h,pe]
   · left;rw[h,u0]
   · right;rw[h,pe]
  by_cases l:i=qu∨i=uh<;>simp[qH,l,r]
 apply (pK (qw t) ou (qT d) qH).fixedPoint_unique
 change uq (qw t) om.coe_nonneg (qT d) (qH+ks (qV t d))=ks (qV t d)
 have o:qH+ks (qV t d)=ks (qH+qV t d):=by
  apply lp.ext;funext i;conv_lhs=>rw[←e]
  exact(map_add (starRingEnd Z) (qH (qG i)) (qV t d (qG i))).symm
 rw[o];set v:=qH+qV t d
 conv_rhs=>rw[oL t d]
 apply lp.ext;funext i;change(∑' j,qw t i j*star (v (qG j)))=star (∑' j,qw t (qG i) j*v j)
 rw[star_def,conj_tsum,←oY.tsum_eq];refine dE fun j=> ?_
 rw[←star_def];change qw t i (qG j)*star (v (qG (qG j)))=star (qw t (qG i) j*v j);rw[us]
 have w:qw t (qG i) j=star (qw t i (qG j)):=by
  conv_lhs=>rw[←us j]
  have r:(qG i=qu∨qG i=uh)↔(i=qu∨i=uh):=by
   constructor<;>rintro(h | h)
   · left;rw[←us i,h,u0]
   · right;rw[←us i,h,pe]
   · left;rw[h,u0]
   · right;rw[h,pe]
  by_cases l:i=qu∨i=uh
  · simp[qw,l,r.mpr l]
  · have y:¬(qG i=qu∨qG i=uh):=mt r.mp l;simp only[qw,l,y,↓reduceIte];simpa[us]using kL t i (qG j)
 rw[star_mul',w,star_star]
private lemma p8(t:O)(j:qC):‖qy t qu j‖≤ |t| /4:=by
 unfold qy;split_ifs with hc
 · rw[sE,wJ,cV];have e: |qX qu.1 t qu.2.1 qu.2.2| = |t| :=by simp[qu,qX,show qb.1=0 from rfl]
   have d:‖pu (qO (q8 qu.1)) (qO j.1) j.2.1 qu.2.1‖≤1/4:=pE (pJ hc.1) j.2.1
   rw[e];have:=zT d (gK t);linarith
 · rw[gC];positivity
private lemma q0(t:O)(i:qC)(u:lp (fun _:qC=>Z) 1):tD (fun j:qC=>‖qy t i j*u j‖):=by
 have d:tD (fun j=>‖u j‖):=by simpa using(lp.memℓp u).summable bZ
 refine gS (fun _=>zO _) (fun j=> ?_) (d.mul_left |qX i.1 t i.2.1 i.2.2|);rw[sE];refine zG ?_ (zO _)
 unfold qy;split_ifs with hc
 · rw[sE,wJ,cV];exact aZ (gK _) (uO (pJ hc.1) j.2.1 i.2.1)
 · rw[gC];exact gK _
private lemma jf:∃(e:O) (r:lp (fun _:qC=>Z) 1),e∈dH∧r qu=1∧‖r‖≤3∧
  (∀i:qC,(∑' j:qC,qy e i j*r j)=r i):=by
 let J:O→Z:=fun t=>
  if H:t∈dH then ∑' j:qC,qy t qu j*(qH+qV t H) j
  else 0
 have ad:∀t:O,(∑' j:qC,qy t qu j*qH j)= -(t:Z)/4:=by
  intro t
  rw[tsum_eq_sum (s:={qu,uh}) fun j hj=>by
   simp only[Finset.mem_insert,Finset.mem_singleton]at hj;simp[qH,hj]]
  rw[Finset.sum_pair pX];have w:qy t qu uh=0:=by simp[qy,qu,uh,qZ,show qb.1=0 from rfl]
  have h0:qy t qu qu= -(t:Z)/4:=by
   have hm:q8 qu.1≠qu.1:=by simp[qu,q8]
   have ha:qZ qu.1.1 qu.2.2=qu.2.2:=(by simp[qu,qZ,show qb.1=0 from rfl]);unfold qy
   rw[if_pos ⟨hm,ha⟩];have hs:qX qu.1 t qu.2.1 qu.2.2= -t:=by simp[qu,qX,show qb.1=0 from rfl]
   have bb:pu (qO (q8 qu.1)) (qO qu.1) 0 0=1/4:=by
    simp[qu,q8,qO,qf,qc,qt,show qb.1=0 from rfl,pu];norm_num
   rw[hs,show qu.2.1=0 from rfl,bb];push_cast;ring
  simp[qH,pX,pX.symm,h0,w]
 have D:∀(t:O) (H:t∈dH),‖J t-(-(t:Z)/4)‖≤ |t| /28:=by
  intro t H;have a2:tD (fun j=>‖qV t H j‖):=by simpa using(lp.memℓp (qV t H)).summable bZ
  have bc:‖qV t H‖=∑' j,‖qV t H j‖:=by simpa using lp.norm_eq_tsum_rpow bZ (qV t H)
  simp only[J,H,↓reduceDIte]
  have an:(∑' j,qy t qu j*(qH j+qV t H j))=(∑' j,qy t qu j*qH j)+(∑' j,qy t qu j*qV t H j):=by
   simp_rw[mul_add];exact(q0 t qu qH).of_norm.tsum_add (q0 t qu (qV t H)).of_norm
  change‖(∑' j,qy t qu j*(qH j+qV t H j))-_‖≤_;rw[an,ad t,zV]
  calc
   ‖∑' j,qy t qu j*qV t H j‖
    ≤∑' j,‖qy t qu j*qV t H j‖:=aY (q0 t qu (qV t H))
   _≤∑' j,(|t| /4)*‖qV t H j‖:=tsum_le_tsum (fun j=>by
     rw[sE]
     exact zG (p8 t j) (zO _))
     (q0 t qu (qV t H)) (a2.mul_left _)
   _=(|t| /4)*‖qV t H‖:=by rw[tsum_mul_left,bc]
   _≤(|t| /4)*(1/7):=zT (ov t H) (by positivity)
   _= |t| /28:=by ring
 have af:∀l∈dH,∀d∈dH,‖J l-J d‖≤5* |l-d| :=by
  intro l w d y;simp only[J,w,y,↓reduceDIte];set v₁:=qH+qV l w;set ab:=qH+qV d y
  have bd:=(q0 l qu v₁).of_norm;have aw:=(q0 d qu v₁).of_norm;have be:=(q0 d qu ab).of_norm
  have a3:(∑' j,qy l qu j*v₁ j)-(∑' j,qy d qu j*ab j)=(∑' j,(qy l qu j-qy d qu j)*v₁ j)+
   (∑' j,qy d qu j*(qV l w-qV d y) j):=by
   have p1:(∑' j,qy l qu j*v₁ j)-(∑' j,qy d qu j*v₁ j)=∑' j,(qy l qu j-qy d qu j)*v₁ j:=by
    rw[←bd.tsum_sub aw];exact dE fun j=>(sub_mul _ _ _).symm
   have p2:(∑' j,qy d qu j*v₁ j)-(∑' j,qy d qu j*ab j)=∑' j,qy d qu j*(qV l w-qV d y) j:=by
    rw[←aw.tsum_sub be];refine dE fun j=> ?_
    have:v₁ j-ab j=(qV l w-qV d y) j:=by
     change(qH j+qV l w j)-(qH j+qV d y j)=qV l w j-qV d y j;ring
    rw[←mul_sub,this]
   rw[←p1,←p2];ring
  rw[a3];have Q:tD (fun j=>‖v₁ j‖):=by simpa using(lp.memℓp v₁).summable bZ
  have aA:‖v₁‖=∑' j,‖v₁ j‖:=by simpa using lp.norm_eq_tsum_rpow bZ v₁
  have ag:tD (fun j=>‖(qV l w-qV d y) j‖):=by simpa using(lp.memℓp (qV l w-qV d y)).summable bZ
  have aH:‖qV l w-qV d y‖=∑' j,‖(qV l w-qV d y) j‖:=by
   simpa using lp.norm_eq_tsum_rpow bZ (qV l w-qV d y)
  have a4:∀j,‖qy l qu j-qy d qu j‖≤ |l-d| /4:=fun j=>by
   unfold qy;split_ifs with hc
   · rw[←sub_mul,sE,←ofReal_sub,wJ,cV]
     have hs: |qX qu.1 l qu.2.1 qu.2.2 - qX qu.1 d qu.2.1 qu.2.2| = |l-d| :=by
      have:qX qu.1 l qu.2.1 qu.2.2 - qX qu.1 d qu.2.1 qu.2.2= -(l-d):=by
       simp[qu,qX,show qb.1=0 from rfl];ring
      rw[this,fH]
     have bf:‖pu (qO (q8 qu.1)) (qO j.1) j.2.1 qu.2.1‖≤1/4:=pE (pJ hc.1) j.2.1
     rw[hs];have:=zT bf (gK (l-d));linarith
   · rw[cH,gC];positivity
  have b1:‖∑' j,(qy l qu j-qy d qu j)*v₁ j‖≤(|l-d| /4)*‖v₁‖:=by
   have ah:tD (fun j=>‖(qy l qu j-qy d qu j)*v₁ j‖):=gS (fun _=>zO _)
     (fun j=>by rw[sE];exact zG (a4 j) (zO _))
     (Q.mul_left _)
   calc
    _≤∑' j,‖(qy l qu j-qy d qu j)*v₁ j‖:=aY ah
    _≤∑' j,(|l-d| /4)*‖v₁ j‖:=tsum_le_tsum (fun j=>by rw[sE];exact zG (a4 j) (zO _))
     ah (Q.mul_left _)
    _=(|l-d| /4)*‖v₁‖:=by rw[tsum_mul_left,aA]
  have b2:‖∑' j,qy d qu j*(qV l w-qV d y) j‖≤(|d| /4)*‖qV l w-qV d y‖:=by
   have ah:=q0 d qu (qV l w-qV d y)
   calc
    _≤∑' j,‖qy d qu j*(qV l w-qV d y) j‖:=aY ah
    _≤∑' j,(|d| /4)*‖(qV l w-qV d y) j‖:=tsum_le_tsum (fun j=>by
      rw[sE]
      exact zG (p8 d j) (zO _))
      ah (ag.mul_left _)
    _=(|d| /4)*‖qV l w-qV d y‖:=by rw[tsum_mul_left,aH]
  have ap:‖v₁‖≤15/7:=yP (yV _ _) (by rw[oK];linarith[ov l w])
  have ba: |d| ≤5:=by rw[abs_of_neg (by linarith[y.2])];linarith[y.1]
  have aq:=kT w y;have bj:=yP (yV _ _) (gM b1 b2)
  have m1:(|l-d| /4)*‖v₁‖≤(15/28:O)* |l-d| :=by
   have:=zT ap (show 0≤ |l-d| /4 by positivity);linarith
  have m2:(|d| /4)*‖qV l w-qV d y‖≤(15/4:O)* |l-d| :=by
   calc
    (|d| /4)*‖qV l w-qV d y‖
     ≤(5/4)*(3* |l-d|):=sO (by linarith) aq (zO _) (by norm_num)
    _=(15/4)* |l-d| :=by ring
  linarith[gK (l-d)]
 let Y:O→O:=fun t=>1-(J t).re
 have aa:tA Y (dH):=by
  refine yA.sub (continuous_re.comp_continuousOn ?_)
  intro ax aJ;rw[continuousWithinAt_iff];intro ε bq;refine⟨ε/6,by positivity,fun t H hd=> ?_⟩;rw[yK]
  have bs: |t-ax| <ε/6:=by simpa[dist_eq]using hd
  linarith[af t H ax aJ]
 have ai:Y (-5)≤0:=by
  have hm:(-5:O)∈dH:=(by norm_num);have ha:=D (-5) hm;have aj:=yP (gI _) ha
  have ak:(J (-5)-(-((-5:O):Z)/4)).re=(J (-5)).re-5/4:=by
   have h5:(-((-5:O):Z)/4).re=5/4:=(by norm_num);rw[sub_re,h5]
  rw[ak,show |(-5:O)| =5 by norm_num]at aj;have:=(abs_le.mp aj).1;dsimp[Y];linarith
 have al:0≤Y (-3):=by
  have hm:(-3:O)∈dH:=(by norm_num);have ha:=D (-3) hm;have aj:=yP (gI _) ha
  have ak:(J (-3)-(-((-3:O):Z)/4)).re=(J (-3)).re-3/4:=by
   have h3:(-((-3:O):Z)/4).re=3/4:=(by norm_num);rw[sub_re,h3]
  rw[ak,show |(-3:O)| =3 by norm_num]at aj;have:=(abs_le.mp aj).2;dsimp[Y];linarith
 have ar:(0:O)∈Icc (Y (-5)) (Y (-3)):=⟨ai,al⟩
 obtain⟨e,o,aU⟩:= intermediate_value_Icc (by norm_num:(-5:O)≤ -3) aa ar
 let r:lp (fun _:qC=>Z) 1:=qH+qV e o;refine⟨e,r,o,?_,?_,?_⟩
 · change qH qu+qV e o qu=1;rw[ja];simp[qH]
 · calc
    ‖r‖≤‖qH‖+‖qV e o‖:=yV _ _
    _≤2+1/7:=by rw[oK];linarith[ov e o]
    _≤3:=by norm_num
 ·
  have a5:(J e).re=1:=by dsimp[Y]at aU;linarith
  have am:∀j,star (r (qG j))=r j:=fun j=>by
   have hw:=tG (fun u:lp (fun _:qC=>Z) 1=>u j) (je e o);change star (qV e o (qG j))=qV e o j at hw
   have hs:star (qH (qG j))=qH j:=by
    have ac:(qG j=qu∨qG j=uh)↔(j=qu∨j=uh):=by
     constructor<;>rintro(h | h)
     · left;rw[←us j,h,u0]
     · right;rw[←us j,h,pe]
     · left;rw[h,u0]
     · right;rw[h,pe]
    by_cases hc:j=qu∨j=uh<;>simp[qH,hc,ac]
   change star (qH (qG j)+qV e o (qG j))=qH j+qV e o j;rw[star_add,hs,hw]
  have ae:star (J e)=J e:=by
   simp only[J,o,↓reduceDIte];change star (∑' j,qy e qu j*r j)=∑' j,qy e qu j*r j
   rw[star_def,conj_tsum,←oY.tsum_eq];refine dE fun j=> ?_
   rw[←star_def];change star (qy e qu (qG j)*r (qG j))=_
   have hf:qy e qu (qG j)=star (qy e qu j):=by
    conv_lhs=>rw[←u0]
    exact kL e qu j
   rw[star_mul',hf,star_star,am]
  have ay:J e=1:=by
   apply xW
   · simpa using a5
   · have:=tG Complex.im ae;simp only[star_def,Complex.conj_im]at this;simp;linarith
  have au:∀j,(-1:Z)^j.2.1*r (qL j)=r j:=fun j=>by
   have hw:=tG (fun u:lp (fun _:qC=>Z) 1=>u j) (jm e o)
   change(-1:Z)^j.2.1*qV e o (qL j)=qV e o j at hw
   have hs:(-1:Z)^j.2.1*qH (qL j)=qH j:=by
    have ac:(qL j=qu∨qL j=uh)↔(j=qu∨j=uh):=by
     constructor<;>rintro(h | h)
     · right;rw[←uv j,h,u7]
     · left;rw[←uv j,h,pB]
     · right;rw[h,u7]
     · left;rw[h,pB]
    by_cases hc:j=qu∨j=uh
    · have bg:j.2.1=0:=by rcases hc with rfl | rfl<;>rfl
      simp[qH,hc,ac.mpr hc,bg]
    · simp[qH,hc,mt ac.mp hc]
   change(-1:Z)^j.2.1*(qH (qL j)+qV e o (qL j))=qH j+qV e o j;rw[mul_add,hs,hw]
  intro i;by_cases a7:i=qu
  · subst a7;have w:(∑' j,qy e qu j*r j)=1:=by have:=ay;simp only[J,o,↓reduceDIte]at this;exact this
    have y:r qu=1:=(by change qH qu+qV e o qu=1;rw[ja];simp[qH]);rw[w,y]
  · by_cases a8:i=uh
    · subst a8
      have w:(∑' j,qy e qu j*r j)=1:=by have:=ay;simp only[J,o,↓reduceDIte]at this;exact this
      have y:r uh=1:=(by change qH uh+qV e o uh=1;rw[jq];simp[qH]);rw[y,←u7,←oA.tsum_eq]
      have av:(∑' j,qy e (qL qu) (oA j)*r (oA j))=∑' j,qy e qu j*r j:=dE fun j=>by
       change qy e (qL qu) (qL j)*r (qL j)=_
       rw[kZ,show qu.2.1=0 from rfl,pow_zero,cA,cD _ (qy _ _ _),cC,au]
      rw[av,w]
    · have a9:¬(i=qu∨i=uh):=(by push Not;exact⟨a7,a8⟩);have bh:qH i=0:=by simp[qH,a9]
      have aV:r i=qV e o i:=(by change qH i+qV e o i=_;rw[bh,zero_add]);rw[aV,oL e o]
      change(∑' j,qy e i j*r j)=∑' j,qw e i j*r j;exact dE fun j=>by simp[qw,a9]
private lemma oe{z:Z}{R:O}(hR:0<R)(f f':ℕ→Z→Z) (u:ℕ→O) (Q:∀d,0≤u d) (hu:tD u)
 (hf:∀d,∀w∈ball z R,HasDerivAt (f d) (f' d w) w)
 (j:∀d,∀w∈ball z R,‖f' d w‖≤u d)
 (Y:tD (fun d=>f d z)):
 HasDerivAt (fun w=>∑' d,f d w) (∑' d,f' d z) z:=by
 have hz:z∈ball z R:=yG hR
 have ac:tD (fun d=>f' d z):=(gS (fun _=>zO _) (fun d=>j d z hz) hu).of_norm
 have e:∀d,∀w∈ball z R,‖f d w-f d z‖≤u d*‖w-z‖:=fun d w H=>
  (convex_ball z R).norm_image_sub_le_of_norm_deriv_le (fun x hx=>(hf d x hx).differentiableAt)
   (fun x hx=>by rw[(hf d x hx).deriv];exact j d x hx) hz H
 have ad:∀w∈ball z R,tD (fun d=>f d w):=fun w H=>by
  have ak:tD (fun d=>f d w-f d z):=(gS (fun _=>zO _) (fun d=>e d w H) (hu.mul_right ‖w-z‖)).of_norm
  exact(ak.add Y).congr fun d=>sub_add_cancel _ _
 rw[hasDerivAt_iff_isLittleO,isLittleO_iff];intro l au;have J:0<l/3:=by linarith
 have i:Tendsto (fun N:ℕ=>(∑' d,u d) - ∑ d∈range N,u d) atTop (nhds 0):=by
  have h0:=(tendsto_const_nhds (x:=∑' d,u d)).sub hu.hasSum.tendsto_sum_nat;rwa[cH]at h0
 obtain⟨N,hN⟩:=(Metric.tendsto_atTop.mp i (l/3) J)
 have h:(∑' d,u (d+N))≤l/3:=by
  have ax:=(hu.sum_add_tsum_nat_add N).symm;have al:0≤∑' d,u (d+N):=tsum_nonneg fun d=>Q (d+N)
  have hd:=hN N (gX N);rw[cX,gF,show(∑' d,u d) - ∑ d∈range N,u d=∑' d,u (d+N)by linarith,wL al]at hd
  exact hd.le
 have ae:HasDerivAt (fun w=>∑ d∈range N,f d w)
  (∑ d∈range N,f' d z) z:=HasDerivAt.fun_sum fun d _=>hf d z hz
 have o:=(hasDerivAt_iff_isLittleO.mp ae).bound J;filter_upwards[yF z hR,o]with w H am
 have r:(∑' d,f d w)-(∑' d,f d z)=(∑ d∈range N,(f d w-f d z))+∑' d,(f (d+N) w-f (d+N) z):=by
  rw[←(ad w H).tsum_sub Y,←(((ad w H).sub Y).sum_add_tsum_nat_add N)]
 have y:(∑' d,f' d z)=(∑ d∈range N,f' d z)+∑' d,f' (d+N) z:=(ac.sum_add_tsum_nat_add N).symm
 have af:(∑' d,f d w)-(∑' d,f d z)-(w-z)•(∑' d,f' d z)=((∑ d∈range N,f d w)-(∑ d∈range N,f d z) -
   (w-z)•(∑ d∈range N,f' d z))+
  (∑' d,(f (d+N) w-f (d+N) z))-(w-z)•(∑' d,f' (d+N) z):=by
  rw[r,y,sum_sub_distrib,smul_add];abel
 rw[af];have D:tD (fun d=>u (d+N)):=(summable_nat_add_iff N).mpr hu
 have an:‖∑' d,(f (d+N) w-f (d+N) z)‖≤(l/3)*‖w-z‖:=by
  have ag:tD (fun d=>‖f (d+N) w-f (d+N) z‖):=gS (fun _=>zO _)
    (fun d=>e (d+N) w H) (D.mul_right ‖w-z‖)
  calc
   ‖∑' d,(f (d+N) w-f (d+N) z)‖
    ≤∑' d,u (d+N)*‖w-z‖:=yP (aY ag) (tsum_le_tsum (fun d=>e (d+N) w H) ag (D.mul_right _))
   _=(∑' d,u (d+N))*‖w-z‖:=tsum_mul_right
   _≤(l/3)*‖w-z‖:=zG h (zO _)
 have ao:‖(w-z)•(∑' d,f' (d+N) z)‖≤(l/3)*‖w-z‖:=by
  have ah:tD (fun d=>‖f' (d+N) z‖):=gS (fun _=>zO _) (fun d=>j (d+N) z hz) D;rw[gD,sE,cD]
  refine zG ?_ (zO _);exact yP (aY ah) (yP (tsum_le_tsum (fun d=>j (d+N) z hz) ah D) h)
 have ar:‖((∑ d∈range N,f d w)-(∑ d∈range N,f d z) - (w-z)•(∑ d∈range N,f' d z))+
  (∑' d,(f (d+N) w-f (d+N) z))-(w-z)•(∑' d,f' (d+N) z)‖≤
  (l/3)*‖w-z‖+(l/3)*‖w-z‖+(l/3)*‖w-z‖:=
  yP (norm_sub_le _ _) (gM (yP (yV _ _) (gM am an)) ao)
 linarith
private lemma ur{p z:Z}{ε:O}(an:0<ε)(hz:2*ε<‖z-p‖)(c:ℕ→Z) {A:O} (hA:0≤A) (hc:∀d:ℕ,‖c d‖≤A*ε^d):
 HasDerivAt (fun w:Z=>∑' d:ℕ,(-(c d/((d+1:ℕ):Z)))*((w-p)⁻¹)^(d+1)) (∑' d:ℕ,c d*((z-p)⁻¹)^(d+2)) z∧
 zB (fun w:Z=>∑' d:ℕ,c d*((w-p)⁻¹)^(d+2)) z:=by
 let r:O:=(2*ε+‖z-p‖)/2;have ao:2*ε<r:=(by dsimp[r];linarith);have y:r<‖z-p‖:=by dsimp[r];linarith
 have e:0<r:=(by linarith);let H:O:=ε/r;have i:0≤H:=sG an.le e.le
 have J:H<1:=(div_lt_one e).mpr (by linarith)
 have j:∀w∈ball z (‖z-p‖-r),r<‖w-p‖∧w-p≠0:=fun w Y=>by
  rw[rZ,yK]at Y;have ht:=zQ z w p;rw[norm_sub_rev z w]at ht;have ad:r<‖w-p‖:=by linarith
  exact⟨ad,xU.mpr fun h=>by rw[h,cH,gC]at ad;linarith⟩
 have Q:∀w:Z,w-p≠0→HasDerivAt (fun u:Z=>(u-p)⁻¹) (-((w-p)^2)⁻¹) w:=fun w D=>by
   have h0:HasDerivAt (fun u:Z=>(u-p)⁻¹) (-(1:Z)/(w-p)^2) w:=((dT w).sub_const p).inv D
   exact h0.congr_deriv (by ring)
 have aa:∀d:ℕ,∀w∈ball z (‖z-p‖-r),HasDerivAt (fun u:Z=>(-(c d/((d+1:ℕ):Z)))*((u-p)⁻¹)^(d+1))
   (c d*((w-p)⁻¹)^(d+2)) w:=fun d w Y=>by
  have D:=(j w Y).2;have h2:=((Q w D).pow (d+1)).const_mul (-(c d/((d+1:ℕ):Z)))
  refine h2.congr_deriv ?_;have ah:((d+1:ℕ):Z)≠0:=cast_ne_zero.mpr (by omega)
  simp only[add_sub_cancel,inv_pow];rw[show(w-p)^(d+2)=(w-p)^d*(w-p)^2 by rw[←pow_add]]
  field_simp[D,ah]
 have ab:∀d:ℕ,∀w∈ball z (‖z-p‖-r),HasDerivAt (fun u:Z=>c d*((u-p)⁻¹)^(d+2))
   ((-c d*((d+2:ℕ):Z))*((w-p)⁻¹)^(d+3)) w:=fun d w Y=>by
  have D:=(j w Y).2;refine(((Q w D).pow (d+2)).const_mul (c d)).congr_deriv ?_
  simp only[show d+2-1=d+1 by omega,inv_pow];rw[show(w-p)^(d+3)=(w-p)^(d+1)*(w-p)^2 by rw[←pow_add]]
  field_simp[D]
 have l:∀d:ℕ,∀w∈ball z (‖z-p‖-r),‖c d‖*(‖w-p‖⁻¹)^(d+1)≤(A/r)*H^d:=fun d w Y=>by
  have ad:=(j w Y).1;have hi:‖w-p‖⁻¹≤r⁻¹:=wO e ad.le
  calc
   ‖c d‖*(‖w-p‖⁻¹)^(d+1)
    ≤(A*ε^d)*(r⁻¹)^(d+1):=sO (hc d) (gP (gL.mpr (zO _)) hi _) (by positivity) (by positivity)
   _=(A/r)*H^d:=by dsimp[H];rw[pow_succ,xG,xG,bT];ring
 have ak:tD (fun d:ℕ=>(A/r^2)*H^d):=(aX i J).mul_left _
 have aq:tD (fun d:ℕ=>(A/r^3)*(((d+2:ℕ):O)*H^d)):=by
  have h1:=(p7 1 i J).summable;have h2:=aX i J;refine((h1.add h2).mul_left (A/r^3)).congr fun d=> ?_
  congr 1
  have ar:(Nat.choose (1+d) d:O)=(d:O)+1:=by rw[add_comm,choose_succ_self_right];push_cast;ring
  rw[ar];push_cast;ring
 have o:z∈ball z (‖z-p‖-r):=yG (sub_pos.mpr y);refine⟨?_,?_⟩
 · have ac:0≤A/r^2:=sG hA (yU r)
   have al:tD (fun d=>(-(c d/((d+1:ℕ):Z)))*((z-p)⁻¹)^(d+1)):=
    Summable.of_norm_bounded ((aX i J).mul_left (A/r)) fun d=>by
     rw[sE,norm_neg,sQ,Complex.norm_natCast,sR,sS]
     have ah:(1:O)≤((d+1:ℕ):O):=by exact_mod_cast (show 1≤d+1 by omega)
     exact yP (zG (div_le_self (zO _) ah) (gG (gL.mpr (zO _)) _)) (l d z o)
   exact oe (sub_pos.mpr y) (fun d w=>(-(c d/((d+1:ℕ):Z)))*((w-p)⁻¹)^(d+1))
    (fun d w=>c d*((w-p)⁻¹)^(d+2))
    (fun d=>(A/r^2)*H^d)
    (fun d=>sF ac (gG i d)) ak aa
    (fun d w Y=>by
     rw[sE,sR,sS,pow_succ];have hi:‖w-p‖⁻¹≤r⁻¹:=wO e (j w Y).1.le
     calc
      ‖c d‖*((‖w-p‖⁻¹)^(d+1)*‖w-p‖⁻¹)
       =(‖c d‖*(‖w-p‖⁻¹)^(d+1))*‖w-p‖⁻¹:=by ring
      _≤((A/r)*H^d)*r⁻¹:=sO (l d w Y) hi (gL.mpr (zO _)) (sF (sG hA e.le) (gG i d))
      _=(A/r^2)*H^d:=by rw[sq,xG,xG];ring)
    al
 · have ae:0≤A/r^3:=sG hA (gG e.le 3)
   have am:tD (fun d=>c d*((z-p)⁻¹)^(d+2)):=Summable.of_norm_bounded ak fun d=>by
     rw[sE,sR,sS,pow_succ,←cC]
     exact yP (sO (l d z o) (wO e (j z o).1.le) (gL.mpr (zO _)) (sF (sG hA e.le) (gG i d)))
      (by rw[sq,xG,xG];exact le_of_eq (by ring))
   exact(oe (sub_pos.mpr y) (fun d w=>c d*((w-p)⁻¹)^(d+2))
    (fun d w=>(-c d*((d+2:ℕ):Z))*((w-p)⁻¹)^(d+3))
    (fun d=>(A/r^3)*(((d+2:ℕ):O)*H^d))
    (fun d=>sF ae (sF (gJ _) (gG i d)))
    aq ab
    (fun d w Y=>by
     rw[sE,sE,norm_neg,Complex.norm_natCast,sR,sS];have hi:‖w-p‖⁻¹≤r⁻¹:=wO e (j w Y).1.le
     have ai:0≤‖w-p‖⁻¹:=gL.mpr (zO _);have af:0≤(A/r)*H^d:=sF (sG hA e.le) (gG i d)
     calc
      ‖c d‖*((d+2:ℕ):O)*(‖w-p‖⁻¹)^(d+3)
       =((d+2:ℕ):O)*(‖c d‖*(‖w-p‖⁻¹)^(d+1))*(‖w-p‖⁻¹)^2:=by rw[show d+3=(d+1)+2 by omega,bP];ring
      _≤((d+2:ℕ):O)*((A/r)*H^d)*(r⁻¹)^2:=sO (zT (l d w Y) (gJ _)) (gP ai hi 2) (yU _) (sF (gJ _) af)
      _=(A/r^3)*(((d+2:ℕ):O)*H^d):=by rw[xG,xG];ring)
    am).differentiableAt
private lemma kM{a b u:Z}(j:2≤‖a-b‖)(r:‖u-a‖<1/2)(v:ℕ→Z) (o:tD (fun e=>‖v e‖)):
 tD (fun d:ℕ=>(∑' e:ℕ,pu a b e d*v e)*(u-a)^d):=by
 have h:tD (fun d:ℕ=>‖u-a‖^d):=aX (zO _) (by linarith)
 refine of_norm (gS (fun _=>zO _) (fun d=> ?_) (h.mul_left (∑' e,‖v e‖)));rw[sE,sR]
 refine zG ?_ (gG (zO _) _)
 have i:∀e:ℕ,‖pu a b e d*v e‖≤‖v e‖:=fun e=>by rw[sE];exact mul_le_of_le_one_left (zO _) (uO j e d)
 have l:tD (fun e=>‖pu a b e d*v e‖):=gS (fun _=>zO _) i o;exact yP (aY l) (tsum_le_tsum i l o)
private lemma kE{a b u:Z}(j:2≤‖a-b‖)(J:‖u-a‖<1/2)(v:ℕ→Z) (y:tD (fun e=>‖v e‖)):
 tD (fun d:ℕ=>(∑' e:ℕ,pu a b e d*v e)*(u-a)^d)∧
 (∑' e:ℕ,v e*((u-b)⁻¹)^(e+2))=∑' d:ℕ,(∑' e:ℕ,pu a b e d*v e)*(u-a)^d:=by
 have h:tD (fun d:ℕ=>‖u-a‖^d):=aX (zO _) (by linarith)
 let F:ℕ→ℕ→Z:=fun e d=>v e*(pu a b e d*(u-a)^d)
 have l:∀e d:ℕ,‖F e d‖≤‖v e‖*‖u-a‖^d:=fun e d=>by
  dsimp only[F];rw[sE,sE,sR];exact zT (mul_le_of_le_one_left (gG (zO _) _) (uO j e d)) (zO _)
 have i:∀e:ℕ,tD (fun d:ℕ=>‖F e d‖):=fun e=>gS (fun _=>zO _) (l e) (h.mul_left _)
 have w:∀d:ℕ,tD (fun e:ℕ=>‖F e d‖):=fun d=>gS (fun _=>zO _) (fun e=>l e d) (y.mul_right _)
 have o:tD (fun p:ℕ×ℕ=>‖F p.1 p.2‖):=(summable_prod_of_nonneg fun _=>zO _).mpr ⟨i,
   gS (fun _=>tsum_nonneg fun _=>zO _) (fun e=>yP (tsum_le_tsum (l e) (i e) (h.mul_left _))
     (le_of_eq tsum_mul_left)) (y.mul_right _)⟩
 have r:(∑' e,∑' d,F e d)=∑' d,∑' e,F e d:=(tsum_comm' (f:=fun e d=>F e d) (of_norm o)
   (fun e=>of_norm (i e)) (fun d=>of_norm (w d))).symm
 refine⟨kM j J v y,?_⟩
 have D:(∑' e,v e*((u-b)⁻¹)^(e+2))=∑' e,∑' d,F e d:=dE fun e=>by
   dsimp only[F];rw[tsum_mul_left,(kD e (by linarith)).tsum_eq]
 have H:(∑' d,∑' e,F e d)=∑' d,(∑' e,pu a b e d*v e)*(u-a)^d:=dE fun d=>by
   rw[←tsum_mul_right];exact dE fun e=>by dsimp only[F];ring
 exact(D.trans r).trans H
private lemma oZ{α:Type*} [Fintype α] [DecidableEq α]
 (K:(α×ℕ×Fin 2)→(α×ℕ×Fin 2)→Z) (u:lp (fun _:α×ℕ×Fin 2=>Z) 1)
 (Y:∀i,tD (fun j=>‖K i j*u j‖))
 (aa:∀i,(∑' j,K i j*u j)=u i)
 (sc:α→ℕ→ Fin 2→O) (o:α→α) (w:α→ Fin 2→ Fin 2)
 (tK:α→α→ℕ→ℕ→Z)
 (ac:∀p d c r D,K (p,d,c) (o p,r,D)=0)
 (ad:∀p d c q r D,D≠w p c→K (p,d,c) (q,r,D)=0)
 (ae:∀p d c q r,o p≠q→K (p,d,c) (q,r,w p c)=(sc p d c:Z)*tK (o p) q r d)
 (fP:α→ Fin 2→Z→Z) (Q:α→Z)
 (ab:∀l y z,‖z-Q l‖<1/2→∀q,q≠l→tD (fun d:ℕ=>(∑' r:ℕ,tK l q r d*u (q,r,y))*(z-Q l)^d)∧
  fP q y z=∑' d:ℕ,(∑' r:ℕ,tK l q r d*u (q,r,y))*(z-Q l)^d):
 ∃S:α→ℕ→ Fin 2→Z,(∀p d c,u (p,d,c)=(sc p d c:Z)*S (o p) d (w p c))∧(∀l y z,‖z-Q l‖<1/2→
   (∑ q:α,if q=l then 0 else fP q y z)=∑' d:ℕ,S l d y*(z-Q l)^d):=by
 refine⟨fun l d y=>∑ q:α,if q=l then 0 else ∑' r:ℕ,tK l q r d*u (q,r,y),
  fun p d c=> ?_,fun l y z hz=> ?_⟩
 · let e:(α×Fin 2) ×ℕ ≃ α×ℕ×Fin 2:=
    {
     toFun:=fun x=>(x.1.1,x.2,x.1.2)
     invFun:=fun i=>((i.1,i.2.2),i.2.1)
     left_inv:=fun⟨⟨_,_⟩,_⟩=>rfl
     right_inv:=fun⟨_,_,_⟩=>rfl }
   have J:tD (fun x=>K (p,d,c) (e x)*u (e x)):=((summable_iff e).mpr (Y (p,d,c))).of_norm
   rw[←aa (p,d,c),←e.tsum_eq,J.tsum_prod,tsum_fintype (L:= .unconditional _),sum_prod_type,mul_sum]
   refine dF fun q _=> ?_
   by_cases H:q=o p
   · rw[if_pos H,mul_zero,H];refine sum_eq_zero fun y _=> ?_
     change(∑' r,K (p,d,c) (o p,r,y)*u (o p,r,y))=0;simp_rw[ac,zero_mul,tsum_zero]
   · rw[if_neg H,sum_eq_single (w p c) (fun y _ af=>by
      change(∑' r,K (p,d,c) (q,r,y)*u (q,r,y))=0
      simp_rw[ad p d c q _ y af,zero_mul,tsum_zero])
      (fun h=>elim (h (dD _))),←tsum_mul_left]
     refine dE fun r=> ?_
     change K (p,d,c) (q,r,w p c)*u (q,r,w p c)=_;rw[ae p d c q r (Ne.symm H),cC]
 · let g:α→ℕ→Z:=fun q d=>(if q=l then 0 else ∑' r:ℕ,tK l q r d*u (q,r,y))*(z-Q l)^d
   have J:∀q∈(Finset.univ:Finset α),tD (g q):=fun q _=>by
    by_cases H:q=l
    · exact summable_zero.congr fun d=>by dsimp only[g];rw[if_pos H,zero_mul]
    · exact(ab l y z hz q H).1.congr fun d=>by dsimp only[g];rw[if_neg H]
   calc
    (∑ q:α,if q=l then 0 else fP q y z)
     =∑ q:α,∑' d:ℕ,g q d:=dF fun q _=>by
      by_cases H:q=l
      · have h0:∀d,g q d=0:=fun d=>by dsimp only[g];rw[if_pos H,zero_mul]
        simp_rw[if_pos H,h0,tsum_zero]
      · rw[if_neg H,(ab l y z hz q H).2];exact dE fun d=>by dsimp only[g];rw[if_neg H]
    _=∑' d:ℕ,∑ q:α,g q d:=(Summable.tsum_finsetSum J).symm
    _=_:=dE fun d=>(sum_mul _ _ _).symm
private lemma kx(l:O)(e:lp (fun _:qC=>Z) 1) (w:tD (fun j:qC=>‖e j‖))
 (y:∀i:qC,(∑' j:qC,qy l i j*e j)=e i):
 let H:qU→ Fin 2→Z→Z:=fun p c z=>∑' d:ℕ,e (p,d,c)*((z-qO p)⁻¹)^(d+2)
 ∃J:qU→ℕ→ Fin 2→Z,(∀(p:qU) (d:ℕ) (c:Fin 2),e (p,d,c)=(qX p l d c:Z)*J (q8 p) d (qZ p.1 c))∧
  (∀(o:qU) (Q:Fin 2) (u:Z),‖u-qO o‖<1/2→(∑ q:qU,if q=o then 0 else H q Q u)=
    ∑' d:ℕ,J o d Q*(u-qO o)^d):=
 oZ (qy l) e (fun i=>q0 l i e) y (fun p d c=>qX p l d c) q8 (fun p=>qZ p.1)
  (fun p q r d=>pu (qO p) (qO q) r d)
  (fun p d c r D=>by simp[qy])
  (fun p d c q r D hD=>by simp[qy,Ne.symm hD])
  (fun p d c q r Y=>by simp[qy,Y])
  (fun p c z=>∑' d:ℕ,e (p,d,c)*((z-qO p)⁻¹)^(d+2)) qO
  (fun o Q z hz q Y=>kE (pJ Y.symm) hz (fun r=>e (q,r,Q))
   (w.comp_injective fun a b h=>(dG (dG h).2).1))
private lemma kN(l:O)(ak:l∈dH)(ac:lp (fun _:qC=>Z) 1) (ao:tD (fun j:qC=>‖ac j‖))
 (ap:∀i:qC,(∑' j:qC,qy l i j*ac j)=ac i):
 let o:qU→ Fin 2→Z→Z:=fun p c z=>∑' d:ℕ,ac (p,d,c)*((z-qO p)⁻¹)^(d+2)
 let y:Z→qK:=fun z=>∑ p:qU,∑ c:Fin 2,o p c z•ul c
 ∀(k:Fin qD) (w:Z),q3 k<‖w-qc k‖→‖w-qc k‖<1/2→deriv (ql k) w•y (ql k w)=qd l k*y w*qj l k:=by
 have ax:l≠0:=(by linarith[ak.2]);let Q:qU→O:=fun p=> if p.1.1=0 then qs else u3
 have D:∀p:qU,0<Q p:=fun p=>by dsimp[Q];split_ifs;exact qP;exact pU
 have H:∀p:qU,q3 p.1=2*Q p:=fun p=>by dsimp[q3,Q,u3];split_ifs<;>norm_num
 intro o y k w aJ aV;set z:=ql k w
 have ad:0<‖w-qc k‖:=yQ (by rw[H (k,true)];linarith[D (k,true)]) aJ
 have am:w-qc k≠0:=xU.mpr fun h=>by rw[h,cH,gC]at ad;linarith
 have J:‖uD k‖=Q (k,false):=by
  dsimp[uD,Q];split_ifs
  · rw[wJ,cU qP.le]
  · rw[norm_neg,wJ,cU pU.le]
 have aU:uD k≠0:=fun h=>by have:=J;rw[h,gC]at this;linarith[D (k,false)]
 have Y:z-qf k=uD k*(w-qc k)⁻¹:=by dsimp[z,ql];rw[zV,xG]
 have a3:q3 k<‖z-qf k‖:=by rw[Y,sE,sS,J,H (k,false),←xG,lt_div_iff₀ ad];nlinarith[D (k,false)]
 have a0:‖z-qf k‖<1/2:=by
  rw[Y,sE,sS,J,←xG,div_lt_iff₀ ad];rw[H (k,true)]at aJ;have:Q (k,false)=Q (k,true):=rfl;linarith
 have al:deriv (ql k) w= -uD k*((w-qc k)⁻¹)^2:=by
  have h1:HasDerivAt (ql k) (uD k*(-(1:Z)/(w-qc k)^2)) w:=by
   have a1:ql k=fun u=>qf k+uD k*(u-qc k)⁻¹:=by funext u;simp[ql,div_eq_mul_inv]
   rw[a1];have h0:=(((dT w).sub_const (qc k)).inv am).const_mul (uD k)
   simpa using h0.const_add (qf k)
  rw[h1.deriv,inv_pow];ring
 obtain⟨Ssum,ag,r⟩:=kx l ac ao ap
 let e:Fin qD→ Fin 2→Z:=fun k' c=>
  if k'.1=0 then(if c=0 then(l:Z)/(qs:Z)else(qs:Z)/(l:Z))
  else -1
 have ah:∀c:Fin 2,qd l k*ul (qZ k c)*qj l k=e k c•ul c:=fun c=>by
  by_cases ae:k.1=0
  · have a2:k=qb:=tJ ae;subst a2;simpa[e,qZ,show qb.1=0 from rfl]using ka ak c
  · simpa[e,ae]using ke l ae c
 have ai:deriv (ql k) w•y z=∑ c:Fin 2,(deriv (ql k) w*
   (o (k,false) c z+∑ q:qU,if q=(k,false)then 0 else o q c z))•
   ul c:=by
  dsimp[y];rw[sum_comm,smul_sum];refine dF fun c _=> ?_
  rw[←sum_smul,smul_smul,ko (k,false)]
 have aj:qd l k*y w*qj l k=∑ c:Fin 2,(e k c*(o (k,true) (qZ k c) w+
    ∑ q:qU,if q=(k,true)then 0 else o q (qZ k c) w))•ul c:=by
  dsimp[y];rw[sum_comm]
  simp only[Matrix.mul_sum,Matrix.sum_mul,←sum_smul,Matrix.mul_smul,Matrix.smul_mul]
  refine(Fintype.sum_bijective (qZ k) (Involutive.bijective (ot k)) _ _ fun c=> ?_).symm
  rw[ah c,smul_smul,cD _ (e k c),ko (k,true) (fun q=>o q (qZ k c) w)]
 rw[ai,aj];refine dF fun c _=>tG (· •ul c) ?_
 rw[mul_add,mul_add,r (k,false) c z a0,r (k,true) (qZ k c) w aV];have aq:qO (k,false)=qf k:=rfl
 have ar:qO (k,true)=qc k:=rfl;rw[aq,ar];have aa:(qs:Z)≠0:=xD.mpr (wS qP)
 have au:(u3:Z)≠0:=xD.mpr (wS pU);have ab:(l:Z)≠0:=xD.mpr ax
 have ay:deriv (ql k) w*o (k,false) c z=e k c*∑' d:ℕ,Ssum (k,true) d (qZ k c)*(w-qc k)^d:=by
  dsimp[o,qO];rw[←tsum_mul_left,←tsum_mul_left];refine dE fun d=> ?_
  rw[al,Y,ag (k,false) d c];simp only[q8,Bool.not_false]
  have af:(-uD k)*((uD k)⁻¹)^(d+2)*(qX (k,false) l d c:Z)=e k c:=by
   by_cases ae:k.1=0
   · have an:c=0∨c=1:=by fin_cases c<;>[exact inl rfl;exact inr rfl]
     rcases an with rfl | rfl
     · simp only[uD,qX,e,ae,↓reduceIte,true_and,false_eq_true,false_and,or_false]
       push_cast;rw[inv_pow,bP];field_simp[aa,ab]
     · have av:(1:Fin 2)≠0:=by omega
       simp only[uD,qX,e,ae,↓reduceIte,av,and_false,false_and,false_eq_true,or_false]
       push_cast;rw[inv_pow,bP];field_simp[aa,ab]
   · simp only[uD,qX,e,ae,↓reduceIte];have aw: -(u3:Z)≠0:=neg_ne_zero.mpr au
     have az:(-(u3:Z))^d≠0:=pow_ne_zero d aw;push_cast;rw[inv_pow,bP,pow_succ (-(u3:Z)) d]
     field_simp[aw,az]
  have aA:((w-qc k)⁻¹)^2*((uD k*(w-qc k)⁻¹)⁻¹)^(d+2)=((uD k)⁻¹)^(d+2)*(w-qc k)^d:=by
   rw[mul_inv,inv_inv,bT,bP (w-qc k) d 2];field_simp[am]
  calc
   -uD k*((w-qc k)⁻¹)^2*(((qX (k,false) l d c:Z)*Ssum (k,true) d (qZ k c))*
     ((uD k*(w-qc k)⁻¹)⁻¹)^(d+2))
    =(-uD k*(qX (k,false) l d c:Z)*Ssum (k,true) d (qZ k c))*
     (((w-qc k)⁻¹)^2*((uD k*(w-qc k)⁻¹)⁻¹)^(d+2)):=by ring
   _=((-uD k)*((uD k)⁻¹)^(d+2)*(qX (k,false) l d c:Z))*
    (Ssum (k,true) d (qZ k c)*(w-qc k)^d):=by rw[aA];ring
   _=e k c*(Ssum (k,true) d (qZ k c)*(w-qc k)^d):=by rw[af]
 have aH:deriv (ql k) w*(∑' d:ℕ,Ssum (k,false) d c*(z-qf k)^d)=e k c*o (k,true) (qZ k c) w:=by
  dsimp[o,qO];rw[←tsum_mul_left,←tsum_mul_left];refine dE fun d=> ?_
  rw[al,Y,ag (k,true) d (qZ k c),ot];simp only[q8,Bool.not_true]
  have af: -uD k*(uD k)^d=e k c*(qX (k,true) l d (qZ k c):Z):=by
   by_cases ae:k.1=0
   · have an:c=0∨c=1:=by fin_cases c<;>[exact inl rfl;exact inr rfl]
     have av:(1:Fin 2)≠0:=(by omega);rcases an with rfl | rfl
     · simp only[uD,qX,e,qZ,ae,↓reduceIte,true_eq_false,false_and,false_or,true_and,av.symm]
       push_cast;rw[bP];field_simp[aa,ab]
     · simp only[uD,qX,e,qZ,ae,↓reduceIte,true_eq_false,false_and,false_or,true_and,av]
       push_cast;field_simp[aa,ab]
   · simp only[uD,qX,e,ae,↓reduceIte];push_cast;rw[pow_succ];ring
  rw[bT,bP _ d 2];linear_combination (Ssum (k,false) d c*((w-qc k)⁻¹)^d*((w-qc k)⁻¹)^2)*af
 rw[ay,aH,add_comm]
private lemma ky:∃(H:O) (Y D:Z→qK),H∈dH∧(∀z:Z,(∀k:Fin qD,q3 k<‖z-qf k‖∧q3 k<‖z-qc k‖)→
   ∀a b:Fin 2,HasDerivAt (fun w:Z=>Y w a b) (D z a b) z)∧
  (∀z:Z,(∀k:Fin qD,q3 k<‖z-qf k‖∧q3 k<‖z-qc k‖)→∀a b:Fin 2,zB (fun w:Z=>D w a b) z)∧
  (∃R₀ C₀:O,1≤R₀∧0≤C₀∧∀z:Z,R₀≤‖z‖→∀a b:Fin 2,‖D z a b‖≤C₀/‖z‖^2)∧
  (∮ z in C(qf qb,1/3),(z-qf qb)*(ph*D z).trace)=2*pi*I∧
  (∀(k:Fin qD) (w:Z),q3 k<‖w-qc k‖→‖w-qc k‖<1/2→deriv (ql k) w•D (ql k w)=qd H k*D w*qj H k):=by
 obtain⟨H,i,aa,aq,aw,ak⟩:=jf;have bl:H≠0:=by linarith[aa.2]
 have al: |H| ≤5∧3≤ |H| :=by
  rw[abs_of_neg (by linarith[aa.2])];exact⟨by linarith[aa.1],by linarith[aa.2]⟩
 have am:tD (fun j:qC=>‖i j‖):=by simpa using(lp.memℓp i).summable bZ
 have ax:(∑' j:qC,‖i j‖)=‖i‖:=by simpa using(lp.norm_eq_tsum_rpow bZ i).symm
 let o:qU→O:=fun p=> if p.1.1=0 then qs else u3
 have r:∀p:qU,0<o p:=fun p=>by dsimp[o];split_ifs<;>[exact qP;exact pU]
 have ai:∀p:qU,q3 p.1=2*o p:=fun p=>by dsimp[q3,o,u3];split_ifs<;>norm_num
 have J:∀(p:qU) (d:ℕ) (c:Fin 2),‖i (p,d,c)‖≤15*(o p)^d:=by
  intro p d c;rw[←ak (p,d,c)]
  have bm: |qX p H d c| ≤5*(o p)^d:=by
   dsimp[qX,o];by_cases a9:p.1.1=0
   · simp only[a9,↓reduceIte];split_ifs
     · rw[abs_mul,fH,wK (pow_pos qP d)];exact zG al.1 (gG qP.le d)
     · rw[fH,abs_div,wK (pow_pos qP _)];refine yP (div_le_self (gG qP.le _) (by linarith[al.2])) ?_
       have:qs^(d+2)≤qs^d:=pow_le_pow_of_le_one qP.le (by unfold qs;norm_num) (by omega)
       linarith[gG qP.le d]
   · simp only[a9,↓reduceIte,abs_pow,abs_mul,abs_neg,abs_of_pos pU,pow_succ]
     have:u3≤5:=(by unfold u3;norm_num);nlinarith[gG pU.le d]
  calc
   ‖∑' j,qy H (p,d,c) j*i j‖
    ≤∑' j,‖qy H (p,d,c) j*i j‖:=aY (q0 H (p,d,c) i)
   _≤∑' j,(5*(o p)^d)*‖i j‖:=tsum_le_tsum (fun j=>by
     rw[sE];refine zG ?_ (zO _);unfold qy;split_ifs with hc
     · rw[sE,wJ,cV];exact yP (aZ (gK _) (uO (pJ hc.1) j.2.1 d)) bm
     · rw[gC];exact sF (by norm_num) (gG (r p).le d))
     (q0 H (p,d,c) i) (am.mul_left _)
   _=(5*(o p)^d)*‖i‖:=by rw[tsum_mul_left,ax]
   _≤(5*(o p)^d)*3:=zT aw (sF (by norm_num) (gG (r p).le d))
   _=15*(o p)^d:=by ring
 let l:qU→ Fin 2→Z→Z:=fun p c z=>∑' d:ℕ,i (p,d,c)*((z-qO p)⁻¹)^(d+2)
 let an:qU→ Fin 2→Z→Z:=fun p c z=>∑' d:ℕ,(-(i (p,d,c)/((d+1:ℕ):Z)))*((z-qO p)⁻¹)^(d+1)
 let D:Z→qK:=fun z=>∑ p:qU,∑ c:Fin 2,l p c z•ul c
 let Y:Z→qK:=fun z=>∑ p:qU,∑ c:Fin 2,an p c z•ul c
 have af:∀(z:Z),(∀k:Fin qD,q3 k<‖z-qf k‖∧q3 k<‖z-qc k‖)→∀p:qU,2*o p<‖z-qO p‖:=fun z hz p=>by
  rw[←ai p];rcases p with⟨k,b⟩;cases b<;>[exact(hz k).1;exact(hz k).2]
 have y:∀(g:qU→ Fin 2→Z) (a b:Fin 2),(∑ p:qU,∑ c:Fin 2,g p c•ul c) a b=
   ∑ p:qU,∑ c:Fin 2,g p c*ul c a b:=fun g a b=>by
  simp[Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
 refine⟨H,Y,D,aa,?_,?_,?_,?_,?_⟩
 · intro z hz a b
   have ay:(fun w=>Y w a b)=fun w=>∑ p:qU,∑ c:Fin 2,an p c w*ul c a b:=funext fun w=>y _ a b
   have a4:D z a b=∑ p:qU,∑ c:Fin 2,l p c z*ul c a b:=y _ a b;rw[ay,a4]
   exact HasDerivAt.fun_sum fun p _=>HasDerivAt.fun_sum fun c _=>
    ((ur (r p) (af z hz p) (fun d=> i (p,d,c)) (by norm_num) (fun d=>J p d c)).1).mul_const _
 · intro z hz a b
   have ay:(fun w=>D w a b)=fun w=>∑ p:qU,∑ c:Fin 2,l p c w*ul c a b:=funext fun w=>y _ a b
   rw[ay]
   exact DifferentiableAt.fun_sum fun p _=>DifferentiableAt.fun_sum fun c _=>
    ((ur (r p) (af z hz p) (fun d=> i (p,d,c)) (by norm_num) (fun d=>J p d c)).2).mul_const _
 · let Bpt:O:=1000*((ud:O)+2);have bn:0≤Bpt:=(by unfold Bpt ud;norm_num);let R₀:O:=2*Bpt+2
   let C₀:O:=((qD*2:ℕ):O)*240
   have a5:(Fintype.card qU:O)=((qD*2:ℕ):O):=by
    rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
   have ao:1≤R₀:=(by dsimp[R₀];linarith[bn]);have a2:0≤C₀:=sF (gJ _) (by norm_num)
   refine⟨R₀,C₀,ao,a2,fun z hz a b=> ?_⟩;have bo:0<‖z‖:=zR bZ (yP ao hz)
   have ap:∀(p:qU) (c:Fin 2),‖l p c z‖≤120/‖z‖^2:=fun p c=>by
    have bp:‖qO p‖≤Bpt:=by
     have bq: |qt p.1| ≤1000*((ud:O)+1):=by
      unfold qt;dsimp only;by_cases ba:p.1.1=0
      · rw[if_pos ba,abs_zero];exact sF (by norm_num) (add_nonneg (gJ _) zero_le_one)
      · rw[if_neg ba];have br:(p.1.1-1)/4<ud:=by have:=p.1.2;unfold qD at this;omega
        have bs:(((p.1.1-1)/4:ℕ):O)+1≤(ud:O):=by exact_mod_cast br
        split_ifs<;>rw[abs_le]<;>constructor<;>linarith
     have bA:‖qO p‖≤1+ |qt p.1| :=by
      rcases p with⟨k,b⟩;cases b<;>dsimp[qO,qf,qc]
      · exact yP (yV _ _) (by simp[norm_real])
      · exact yP (yV _ _) (by simp[norm_real])
     dsimp[Bpt];linarith
    have a6:‖z‖/2≤‖z-qO p‖:=by have ht:=zQ z (qO p) 0;simp only[sub_zero]at ht;linarith
    have h1:1≤‖z-qO p‖:=by linarith
    have aj:o p≤1/2:=by dsimp[o];split_ifs<;>[unfold qs;unfold u3]<;>norm_num
    have az:HasSum (fun d:ℕ=>(15*(‖z-qO p‖⁻¹)^2)*(1/2:O)^d) ((15*(‖z-qO p‖⁻¹)^2)*2):=by
     have h0:=(hasSum_geometric_of_lt_one (by norm_num:(0:O)≤1/2)
      (by norm_num:(1/2:O)<1)).mul_left (15*(‖z-qO p‖⁻¹)^2)
     rwa[show((1-(1/2:O))⁻¹)=2 by norm_num]at h0
    have bd:∀d:ℕ,‖i (p,d,c)*((z-qO p)⁻¹)^(d+2)‖≤(15*(‖z-qO p‖⁻¹)^2)*(1/2:O)^d:=fun d=>by
     rw[sE,sR,sS,bP,←cC]
     calc
      ‖i (p,d,c)‖*(‖z-qO p‖⁻¹)^d*(‖z-qO p‖⁻¹)^2
       ≤(15*(o p)^d)*(1:O)^d*(‖z-qO p‖⁻¹)^2:=zG (sO (J p d c)
         (gP (gL.mpr (zO _)) (inv_le_one_of_one_le₀ h1) d)
         (gG (gL.mpr (zO _)) d)
         (sF (by norm_num) (gG (r p).le d)))
         (yU _)
      _≤(15*(1/2:O)^d)*(1:O)^d*(‖z-qO p‖⁻¹)^2:=zG (zG (zT (gP (r p).le aj d) (by norm_num))
        (by positivity)) (yU _)
      _=(15*(‖z-qO p‖⁻¹)^2)*(1/2:O)^d:=by rw[one_pow];ring
    have a3:=gS (fun _=>zO _) bd az.summable
    have bB:(‖z-qO p‖⁻¹)^2≤((‖z‖/2)⁻¹)^2:=gP (by positivity) (wO (by linarith) a6) 2
    calc
     ‖l p c z‖≤∑' d,‖i (p,d,c)*((z-qO p)⁻¹)^(d+2)‖:=aY a3
     _≤(15*(‖z-qO p‖⁻¹)^2)*2:=by have:=tsum_le_tsum bd a3 az.summable;rwa[az.tsum_eq]at this
     _≤(15*((‖z‖/2)⁻¹)^2)*2:=by nlinarith
     _=120/‖z‖^2:=by field_simp[ne_of_gt bo];ring
   have be:∀(c:Fin 2),‖ul c a b‖≤1:=fun c=>by
    fin_cases c<;>fin_cases a<;>fin_cases b<;>simp[ul,kS,ph]
   have a4:D z a b=∑ p:qU,∑ c:Fin 2,l p c z*ul c a b:=y _ a b;rw[a4]
   calc
    ‖∑ p:qU,∑ c:Fin 2,l p c z*ul c a b‖
     ≤∑ p:qU,‖∑ c:Fin 2,l p c z*ul c a b‖:=norm_sum_le _ _
    _≤∑ _p:qU,(240/‖z‖^2):=sum_le_sum fun p _=>by
     refine yP (norm_sum_le _ _) ?_;simp only[sum_univ_two,norm_mul]
     have a0:=aZ (zO (l p 0 z)) (be 0);have a1:=aZ (zO (l p 1 z)) (be 1)
     have b0:=ap p 0;have b1:=ap p 1
     have c0:‖l p 0 z‖*‖ul 0 a b‖+‖l p 1 z‖*‖ul 1 a b‖≤120/‖z‖^2+120/‖z‖^2:=gM (yP a0 b0) (yP a1 b1)
     rwa[←add_div,show(120:O)+120=240 by norm_num]at c0
    _=C₀/‖z‖^2:=by rw[Finset.sum_const,card_univ,nsmul_eq_mul,a5,mul_div_assoc]
 · set e:=qf qb
   have bt:∀z:Z,(ph*D z).trace=∑ p:qU,l p 0 z:=fun z=>by
    have h0:(ph*ul 0).trace=1:=by simp[ul,kS,ph,trace,sum_univ_two]
    have h1:(ph*ul 1).trace=0:=(by simp[ul,ph,trace,sum_univ_two]);dsimp[D]
    rw[Matrix.mul_sum,Matrix.trace_sum];refine dF fun p _=> ?_
    rw[yX,mul_add,trace_add,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,h0,h1,gD,gD,
     cB,mul_zero,cG]
   have ar:∀p:qU,tA (fun z=>(z-e)*l p 0 z) (aF e (1/3)):=fun p=>by
    refine(aW.sub yA).mul (fun z hz=> ?_);rw[eB,yK]at hz
    have a8:2*o p<‖z-qO p‖:=by
     by_cases hp:p=(qb,false)
     · subst hp;simp[o,qO,show qb.1=0 from rfl,hz,e];unfold qs;norm_num
     · have hs:2≤‖e-qO p‖:=pJ (p:=(qb,false)) (Ne.symm hp);have ht:=zQ e z (qO p)
       rw[norm_sub_rev e z,hz]at ht
       have aj:o p≤1/16:=by dsimp[o];split_ifs<;>[unfold qs;unfold u3]<;>norm_num
       linarith
    exact(ur (r p) a8 (fun d=> i (p,d,0))
     (by norm_num) (fun d=>J p d 0)).2.continuousAt.continuousWithinAt
   have aA:(∮ z in C(e,1/3),(z-e)*(ph*D z).trace)=∑ p:qU,∮ z in C(e,1/3),(z-e)*l p 0 z:=by
    have bu:(∮ z in C(e,1/3),(z-e)*(ph*D z).trace)=∮ z in C(e,1/3),∑ p:qU,(z-e)*l p 0 z:=
     circleIntegral.integral_congr (by norm_num) fun z _=>by rw[bt,mul_sum]
    rw[bu];unfold circleIntegral
    have ay:(fun θ:O=>deriv (xS e (1/3)) θ•∑ p:qU,(xS e (1/3) θ - e)*l p 0 (xS e (1/3) θ))=
     fun θ:O=>∑ p:qU,deriv (xS e (1/3)) θ•((xS e (1/3) θ - e)*l p 0 (xS e (1/3) θ)):=
     funext fun _=>smul_sum
    rw[ay,intervalIntegral.integral_finsetSum fun p _=>by
     have hd:Continuous (deriv (circleMap e (1/3))):=by
      rw[show deriv (circleMap e (1/3))=fun θ=>circleMap 0 (1/3) θ*I from
       funext (deriv_circleMap e (1/3))]
      exact(aS 0 (1/3)).mul continuous_const
     exact(hd.smul ((ar p).comp_continuous (aS e (1/3))
      fun θ=>aT e (by norm_num) θ)).intervalIntegrable _ _]
   rw[aA,sum_eq_single (qb,false) (fun p _ hp=>by
     have ad:∀z∈aE e (1/3),zB (fun w=>(w-e)*l p 0 w) z:=fun z hz=>by
      rw[mem_closedBall,dist_eq_norm]at hz;have hs:2≤‖e-qO p‖:=pJ (p:=(qb,false)) (Ne.symm hp)
      have ht:=norm_sub_le_norm_sub_add_norm_sub e z (qO p);rw[norm_sub_rev e z]at ht
      have aj:o p≤1/16:=by dsimp[o];split_ifs<;>[unfold qs;unfold u3]<;>norm_num
      exact((differentiableAt_id.sub (differentiableAt_const e)).mul
       (ur (r p) (by linarith) (fun d=> i (p,d,0))
        (by norm_num) (fun d=>J p d 0)).2)
     exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (by norm_num)
      Set.countable_empty (fun z hz=>(ad z hz).continuousAt.continuousWithinAt)
      (fun z hz=>ad z (ball_subset_closedBall hz.1)))
    (fun h=>elim (h (dD _)))]
   let Q:Z→Z:=fun z=>∑' d:ℕ,i ((qb,false),d+1,0)*((z-e)⁻¹)^(d+2)
   let aH:Z→Z:=fun z=>∑' d:ℕ,(-(i ((qb,false),d+1,0)/((d+1:ℕ):Z)))*((z-e)⁻¹)^(d+1)
   have au:∀d:ℕ,‖i ((qb,false),d+1,0)‖≤(15*qs)*qs^d:=fun d=>by
     have hg:=J (qb,false) (d+1) 0;have aj:o (qb,false)=qs:= if_pos rfl
     rw[aj,pow_succ,←cC,cD (15*qs^d) qs]at hg;rwa[show qs*(15*qs^d)=15*qs*qs^d by ring]at hg
   have ae:∀z:Z,2*qs<‖z-e‖→HasDerivAt aH (Q z) z∧zB Q z:=fun z hz=>
    ur qP hz (fun d=> i ((qb,false),d+1,0)) (A:=15*qs) (sF (by norm_num) qP.le) au
   have ag:∀z∈aF e (1/3),(z-e)*l (qb,false) 0 z=(z-e)⁻¹+Q z:=fun z hz=>by
    rw[eB,yK]at hz;have bh:z-e≠0:=fun h=>by rw[h,gC]at hz;norm_num at hz
    have a3:tD (fun d:ℕ=> i ((qb,false),d,0)*((z-e)⁻¹)^(d+2)):=by
     have bw:0≤3*qs:=sF (by norm_num) qP.le;have bi:3*qs<1:=by unfold qs;norm_num
     refine Summable.of_norm_bounded ((aX bw bi).mul_left 135) fun d=> ?_
     rw[sE,sR,sS,hz,show((1/3:O)⁻¹)=3 by norm_num];have hg:=J (qb,false) d 0
     have aj:o (qb,false)=qs:= if_pos rfl;rw[aj]at hg
     calc
      ‖i ((qb,false),d,0)‖*(3:O)^(d+2)
       ≤(15*qs^d)*((3:O)^d*9):=sO hg (by rw[bP];norm_num) (gG (by norm_num) _)
        (sF (by norm_num) (gG qP.le d))
      _=135*(3*qs)^d:=by rw[bT];ring
    change(z-e)*(∑' d:ℕ,i ((qb,false),d,0)*((z-e)⁻¹)^(d+2))=_;rw[a3.tsum_eq_zero_add,mul_add]
    have h0:(z-e)*(i qu*((z-e)⁻¹)^2)=(z-e)⁻¹:=by rw[aq,cA,sq,←cC,mul_inv_cancel₀ bh,cA]
    have h1:(z-e)*(∑' d:ℕ,i ((qb,false),d+1,0)*((z-e)⁻¹)^(d+1+2))=Q z:=by
     rw[←tsum_mul_left];refine dE fun d=> ?_
     rw[show d+1+2=(d+2)+1 by omega,pow_succ];field_simp[bh]
    exact congrArg₂ (· + ·) h0 h1
   have ah:(∮ z in C(e,1/3),Q z)=0:=by
    unfold circleIntegral
    have hd:∀θ:O,HasDerivAt (fun t=>aH (xS e (1/3) t))
     (deriv (xS e (1/3)) θ•Q (xS e (1/3) θ)) θ:=fun θ=>by
     have bx:2*qs<‖xS e (1/3) θ - e‖:=by
      have hs:‖xS e (1/3) θ - e‖=1/3:=(by simp[circleMap]);rw[hs];unfold qs;norm_num
     exact(((ae _ bx).1).scomp θ (hasDerivAt_circleMap e (1/3) θ)).congr_deriv
      (by simp[smul_eq_mul,mul_comm])
    have aJ:∀θ:O,2*qs<‖xS e (1/3) θ - e‖:=fun θ=>by
     have hs:‖xS e (1/3) θ - e‖=1/3:=(by simp[circleMap]);rw[hs];unfold qs;norm_num
    have aU:Continuous (deriv (xS e (1/3))):=by
     rw[show deriv (circleMap e (1/3))=fun θ=>circleMap 0 (1/3) θ*I from
      funext (deriv_circleMap e (1/3))]
     exact(aS 0 (1/3)).mul zM
    have bz:Continuous (fun θ:O=>deriv (xS e (1/3)) θ•Q (xS e (1/3) θ)):=
     aU.smul (continuous_iff_continuousAt.mpr fun θ=>((ae _ (aJ θ)).2.continuousAt.comp
       (aS e (1/3)).continuousAt))
    have bj:xS e (1/3) (2*pi)=xS e (1/3) 0:=by simp[circleMap,exp_two_pi_mul_I]
    rw[integral_eq_sub_of_hasDerivAt (fun θ _=>hd θ) (bz.intervalIntegrable _ _),bj,cH]
   have aV:xT (fun z=>(z-e)⁻¹) e (1/3):=((aW.sub yA).inv₀ fun z hz=>by
     rw[eB,yK]at hz;intro h;have h0:z-e=0:=h
     rw[h0,gC]at hz;norm_num at hz).circleIntegrable (by norm_num)
   have av:xT Q e (1/3):=(ContinuousOn.circleIntegrable (by norm_num)) fun z hz=>by
     rw[eB,yK]at hz;exact(ae z (by rw[hz];unfold qs;norm_num)).2.continuousAt.continuousWithinAt
   rw[circleIntegral.integral_congr (by norm_num) ag,
    circleIntegral.integral_add aV av,ah,cG]
   exact integral_sub_inv_of_mem_ball (yG (by norm_num))
 · exact kN H aa i am ak
private lemma uQ{f:Z→O}{z:Z}(d:tL f z):HasDerivAt (fun x:O=>f ⟨x,z.im⟩) (sA O f z 1) z.re:=
 d.hasFDerivAt.comp_hasDerivAt z.re (ui z.re z.im)
private lemma uR{f:Z→O}{z:Z}(d:tL f z):HasDerivAt (fun y:O=>f ⟨z.re,y⟩) (sA O f z I) z.im:=
 d.hasFDerivAt.comp_hasDerivAt z.im (uj z.re z.im)
private lemma pR{f:Z→O}{U:aB}(e:sB U)(Q:zD 2 f U):tA (um f) U:=by
 have d:zD 1 (sA O f) U:=Q.fderiv_of_isOpen e (m:=1) (by norm_num)
 have h:∀v:Z,tA (fun w=>sA O (fun u=>sA O f u v) w v) U:=
  fun v=>(((d.clm_apply contDiffOn_const).fderiv_of_isOpen e (m:=0)
   (by norm_num)).clm_apply contDiffOn_const).continuousOn
 refine((h 1).add (h I)).congr fun w j=> ?_
 have i:∀ᶠ u in nhds w,tL f u:=mem_of_superset (e.mem_nhds j) fun u Y=>
   (Q.contDiffAt (e.mem_nhds Y)).differentiableAt (by norm_num)
 have l:(fun x:O=>deriv (fun o:O=>f ⟨o,w.im⟩) x)=ᶠ[nhds w.re] fun x=>sA O f ⟨x,w.im⟩ 1:=
  mem_of_superset ((ui w.re w.im).continuousAt.eventually i) fun x hx=>(uQ (z:=⟨x,w.im⟩) hx).deriv
 have r:(fun y:O=>deriv (fun D:O=>f ⟨w.re,D⟩) y)=ᶠ[nhds w.im] fun y=>sA O f ⟨w.re,y⟩ I:=
  mem_of_superset ((uj w.re w.im).continuousAt.eventually i) fun y hy=>(uR (z:=⟨w.re,y⟩) hy).deriv
 have H:tL (fun u=>sA O f u 1) w:=
  ((d.clm_apply contDiffOn_const).contDiffAt (e.mem_nhds j)).differentiableAt bY
 have J:tL (fun u=>sA O f u I) w:=
  ((d.clm_apply contDiffOn_const).contDiffAt (e.mem_nhds j)).differentiableAt bY
 change deriv (fun x=>deriv (fun o=>f ⟨o,w.im⟩) x) w.re+
  deriv (fun y=>deriv (fun D=>f ⟨w.re,D⟩) y) w.im=_
 rw[l.deriv_eq,r.deriv_eq,(uQ H).deriv,(uR J).deriv];rfl
private lemma uw{n:WithTop ℕ∞}{c z:Z}(h:z-c≠0):zE n (fun w:Z=>‖w-c‖) z:=by
 have d:zE n (fun w:Z=>(w-c).re) z:=
  reCLM.contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)
 have e:zE n (fun w:Z=>(w-c).im) z:=
  imCLM.contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)
 have i:(z-c).re*(z-c).re+(z-c).im*(z-c).im≠0:=(xB.mpr h).ne'
 refine(((d.mul d).add (e.mul e)).sqrt i).congr_of_eventuallyEq (tK fun w=> ?_)
 change‖w-c‖=sqrt ((w-c).re*(w-c).re+(w-c).im*(w-c).im);rw[←gE,xC,eM (norm_nonneg _)]
private lemma oM{d:Type*} [Fintype d]{f:d→O}(i:d)(h:f i=0):(∏ j:d,f j)=0:=by
 classical exact prod_eq_zero (dD i) h
private lemma kz{d:Type*} [Fintype d]{f:d→O}(i:d)(h:∀j,j≠i→f j=1):(∏ j:d,f j)=f i:=by
 classical
 exact prod_eq_single i (fun j _ e=>h j e) (fun hi=>elim (hi (dD i)))
private lemma kF{d:Type*} [Fintype d]{n:WithTop ℕ∞}{f:d→Z→O}
 (h:∀i,ContDiff O n (f i)):ContDiff O n (fun z=>∏ i:d,f i z):=by
 classical
 refine(Finset.univ:Finset d).induction_on ?_ ?_
 · simpa using(contDiff_const:ContDiff O n fun _:Z=>(1:O))
 · intro a s e j
   have l:(fun z=>∏ i∈insert a s,f i z)=fun z=>f a z*∏ i∈s,f i z:=by funext z;exact prod_insert e
   rw[l];exact(h a).mul j
private def qq(k:Fin qD)(z:Z):Z:=qc k+uD k/(z-qf k)
private lemma pC(k:Fin qD):uD k≠0:=by
 intro h;have d:=ue k;rw[h,gC]at d;have e:=(qn k).1.trans (qn k).2.1;nlinarith
private lemma uy(k:Fin qD)(w:Z):ql k w-qf k=uD k/(w-qc k):=zV _ _
private lemma oc(k:Fin qD)(z:Z):qq k z-qc k=uD k/(z-qf k):=zV _ _
private def qx:SphereSewingData qD where
 centerPos:=qf
 centerNeg:=qc
 innerPos:=q3
 midPos:=qv
 outerPos:=pn
 innerNeg:=q3
 midNeg:=qv
 outerNeg:=pn
 sew:=ql
 sewInv:=qq
 radii_pos:=qn
 radii_neg:=qn
 disj_pos_pos:=fun i j o=>eO.mpr fun z J Q=>by
  rw[eA,yK]at J Q;have e:=norm_sub_le (z-qf j) (z-qf i);rw[sub_sub_sub_cancel_left]at e
  have:=k6 o;dsimp[pn]at*;linarith
 disj_neg_neg:=fun i j o=>eO.mpr fun z J Q=>by
  rw[eA,yK]at J Q;have e:=norm_sub_le (z-qc j) (z-qc i);rw[sub_sub_sub_cancel_left]at e
  have:=k7 o;dsimp[pn]at*;linarith
 disj_pos_neg:=fun i j=>eO.mpr fun z J Q=>by
  rw[eA,yK]at J Q;have e:=norm_sub_le (z-qc j) (z-qf i);rw[sub_sub_sub_cancel_left]at e
  have:=kd i j;dsimp[pn]at*;linarith
 sew_holo:=fun k w hw=>((zW (qf k)).add ((zW (uD k)).div (differentiableAt_id.sub (zW (qc k)))
   (xU.mpr fun h=>by
    have h0:=hw.1;change w=qc k at h;rw[h,cH,gC]at h0
    linarith[(qn k).1]))).differentiableWithinAt
 sewInv_holo:=fun k z hz=>((zW (qc k)).add ((zW (uD k)).div (differentiableAt_id.sub (zW (qf k)))
   (xU.mpr fun h=>by
    have h0:=hz.1;change z=qf k at h;rw[h,cH,gC]at h0
    linarith[(qn k).1]))).differentiableWithinAt
 sew_maps:=fun k w l ac=>by
  have d:0<‖w-qc k‖:=yQ (qn k).1 l;have r:w-qc k≠0:=xU.mpr fun h=>by rw[h,cH,gC]at d;linarith
  have Y:‖ql k w-qf k‖=qv k^2/‖w-qc k‖:=(by rw[uy,sQ,ue]);have ad:=oR k;refine⟨?_,?_,?_⟩
  · rw[Y,lt_div_iff₀ d];nlinarith[(qn k).1]
  · rw[Y,div_lt_iff₀ d];nlinarith[show(0:O)<pn k by dsimp[pn];norm_num]
  · dsimp[ql,qq];rw[zV];have y:=pC k;field_simp[r,y];ring
 sewInv_maps:=fun k z ae ag=>by
  have D:0<‖z-qf k‖:=yQ (qn k).1 ae;have r:z-qf k≠0:=xU.mpr fun h=>by rw[h,cH,gC]at D;linarith
  have Y:‖qq k z-qc k‖=qv k^2/‖z-qf k‖:=(by rw[oc,sQ,ue]);have ad:=oR k;refine⟨?_,?_,?_⟩
  · rw[Y,lt_div_iff₀ D];nlinarith[(qn k).1]
  · rw[Y,div_lt_iff₀ D];nlinarith[show(0:O)<pn k by dsimp[pn];norm_num]
  · dsimp[ql,qq];rw[zV];have y:=pC k;field_simp[r,y];ring
 sew_inner:=fun k w l ac=>by have d:0<‖w-qc k‖:=yQ (qn k).1 l;rw[uy,sQ,ue,lt_div_iff₀ d];nlinarith
 sew_circle:=fun k w hw=>by
  have H:0<qv k:=yQ (qn k).1 (qn k).2.1;rw[uy,sQ,ue,hw,sq,mul_div_cancel_right₀ _ (ne_of_gt H)]
 sew_outer:=fun k w l _=>by
  have H:0<qv k:=yQ (qn k).1 (qn k).2.1;have d:0<‖w-qc k‖:=yQ H l
  rw[uy,sQ,ue,div_lt_iff₀ d];nlinarith
private abbrev vC:=qx.annNeg
private abbrev vD:=qx.annPos
private abbrev vE:=qx.fundDomain
private abbrev vF:=sewnAt qx
private abbrev vG:= inftyPt qx
private abbrev vH:=xX qx
private abbrev vI:=xY qx
private def qg:aB:={z:Z| ∀k:Fin qD,q3 k<‖z-qf k‖∧q3 k<‖z-qc k‖}
private lemma q9(k:Fin qD):‖qf k‖≤1000*((ud:O)+1)+1∧‖qc k‖≤1000*((ud:O)+1)+1:=by
 have j: |qt k| ≤1000*((ud:O)+1):=by
  unfold qt;dsimp only;by_cases d:k.1=0
  · rw[if_pos d,abs_zero];positivity
  · rw[if_neg d];have e:(k.1-1)/4<ud:=by have:=k.2;unfold qD at this;omega
    have:(((k.1-1)/4:ℕ):O)+1≤(ud:O):=by exact_mod_cast e
    split_ifs<;>(rw[abs_le];constructor<;>linarith[cast_nonneg (α:=O) ((k.1-1)/4)])
 have h:‖qf k‖≤1+ |qt k| :=yP (yV (-1:Z) (I*(qt k:Z))) (by simp)
 have i:‖qc k‖≤1+ |qt k| :=yP (yV (1:Z) (I*(qt k:Z))) (by simp)
 exact⟨by linarith,by linarith⟩
private lemma pl:tC vE:=by
 have:vE=⋂ k:Fin qD,({z:Z|qv k≤‖z-qf k‖}∩{z:Z|qv k<‖z-qc k‖}):=by
  ext z;simp[SphereSewingData.fundDomain,qx]
 rw[this];exact MeasurableSet.iInter fun k=>
  (isClosed_le zM (zN.sub zM).norm).measurableSet.inter (yJ zM (zN.sub zM).norm).measurableSet
private lemma qr:sB qg:=by
 have d:qg=⋂ k:Fin qD,({z:Z|q3 k<‖z-qf k‖}∩{z:Z|q3 k<‖z-qc k‖}):=(by ext z;simp[qg]);rw[d]
 exact isOpen_iInter_of_finite fun k=>(yJ zM (zN.sub zM).norm).inter (yJ zM (zN.sub zM).norm)
private lemma qF(k:Fin qD):q3 k≤1/8:=by dsimp[q3];split_ifs<;>[unfold qs;skip]<;>norm_num
private lemma pY{z:Z}(h:1000*((ud:O)+2)+2<‖z‖):z∈qg:=fun k=>by
 have ⟨i,j⟩:=q9 k;have d:=zQ z (qf k) 0;have e:=zQ z (qc k) 0;simp only[sub_zero]at d e;have:=qF k
 exact⟨by linarith,by linarith⟩
private lemma q6(k:Fin qD):qv k≤1/4:=by dsimp[qv,jo];split_ifs<;>[unfold uk;skip]<;>norm_num
private lemma qh(z:Z):((z:wG)∈vH)↔z∈qg:=by
 constructor
 · intro h k;exact h k z rfl
 · intro h k w d;cases yE d;exact h k
private def qp(z:Z)(d:z∈qg):
 vH:=
 ⟨(z:wG),(qh z).mpr d⟩
private lemma qa{z:Z}(d:z∈qg):vF z=sewnProj qx (qp z d):=by
 have e:(z:wG)∈vH:=(qh z).mpr d;simp[sewnAt,e,qp]
private lemma qi{p q:qU}(d:p≠q){z:Z}(h:‖z-qO p‖<1/2):(3/2:O)<‖z-qO q‖:=by
 have i:=pJ d;have e:=zQ (qO p) z (qO q);rw[norm_sub_rev (qO p) z]at e;linarith
private lemma qe(k:Fin qD):vC k⊆qg:=by
 intro w ⟨hw1,hw2⟩ j;have d:‖w-qO (k,true)‖<1/2:=hw2
 have e:(3/2:O)<‖w-qO (j,false)‖:=qi (by intro h;cases h) d
 refine⟨yQ (zS (qF j) (by norm_num)) e,?_⟩;by_cases i:j=k
 · subst i;exact hw1
 · have l:(3/2:O)<‖w-qO (j,true)‖:=qi (fun h=> i (tG Prod.fst h).symm) d
   exact yQ (zS (qF j) (by norm_num)) l
private lemma qm(k:Fin qD):vD k⊆qg:=by
 intro z ⟨hz1,hz2⟩ j;have d:‖z-qO (k,false)‖<1/2:=hz2
 have e:(3/2:O)<‖z-qO (j,true)‖:=qi (by intro h;cases h) d;refine⟨?_,yQ (zS (qF j) (by norm_num)) e⟩
 by_cases i:j=k
 · subst i;exact hz1
 · have l:(3/2:O)<‖z-qO (j,false)‖:=qi (fun h=> i (tG Prod.fst h).symm) d
   exact yQ (zS (qF j) (by norm_num)) l
private lemma qk(k:Fin qD){w:Z}(d:w∈vC k):ql k w∈vD k:=
 ⟨(qx.sew_maps k w d.1 d.2).1,(qx.sew_maps k w d.1 d.2).2.1⟩
private lemma q1(k:Fin qD){z:Z}(d:z∈vD k):qq k z∈vC k:=
 ⟨(qx.sewInv_maps k z d.1 d.2).1,(qx.sewInv_maps k z d.1 d.2).2.1⟩
private lemma ow:Equivalence (SewRel qx)where
 refl _:= inl rfl
 symm h:=by
  rcases h with rfl | h1 | H
  · exact inl rfl
  · exact inr (inr h1)
  · exact inr (inl H)
 trans h1 H:=by
  rcases h1 with rfl | ⟨i,d,l,y,r⟩ | ⟨i,d,l,r,y⟩
  · exact H
  · rcases H with rfl | ⟨j,e,o,w,_⟩ | ⟨j,e,o,J,w⟩
    · exact inr (inl ⟨i,d,l,y,r⟩)
    · exfalso;have D:ql i d=e:=yE (r.symm.trans w);have ha:e∈vD i:=D▸qk i l
      have:=qi (p:=(i,false)) (q:=(j,true)) (by intro h;cases h) ha.2;have:‖e-qc j‖<1/2:=o.2
      dsimp[qO]at*;linarith
    · have D:ql i d=ql j e:=yE (r.symm.trans w);have ad:ql i d∈vD i:=qk i l
      have ae:ql i d∈vD j:=D▸qk j o
      have Q:i=j:=by
       by_contra Y;have:=qi (p:=(i,false)) (q:=(j,false)) (fun h=>Y (tG Prod.fst h)) ad.2
       have:‖ql i d-qf j‖<1/2:=ae.2;dsimp[qO]at*;linarith
      subst Q
      have aa:d=e:=by
       have:=tG (qq i) D;have h1:qq i (ql i d)=d:=(qx.sew_maps i d l.1 l.2).2.2
       have H:qq i (ql i e)=e:=(qx.sew_maps i e o.1 o.2).2.2;rwa[h1,H]at this
      subst aa;exact inl (tI (y.trans J.symm))
  · rcases H with rfl | ⟨j,e,o,w,J⟩ | ⟨j,e,o,_,w⟩
    · exact inr (inr ⟨i,d,l,r,y⟩)
    · have D:d=e:=yE (r.symm.trans w);subst D
      have Q:i=j:=by
       by_contra Y;have:=qi (p:=(i,true)) (q:=(j,true)) (fun h=>Y (tG Prod.fst h)) l.2
       have:‖d-qc j‖<1/2:=o.2;dsimp[qO]at*;linarith
      subst Q;exact inl (tI (y.trans J.symm))
    · exfalso;have D:d=ql j e:=yE (r.symm.trans w);have ha:d∈vD j:=D.symm▸qk j o
      have:=qi (p:=(j,false)) (q:=(i,true)) (by intro h;cases h) ha.2;have:‖d-qc i‖<1/2:=l.2
      dsimp[qO]at*;linarith
private lemma qM(p q:vH):sewnProj qx p=sewnProj qx q↔SewRel qx p q:=by
 refine⟨fun h=> ?_,sound⟩
 let P:vI→Prop:=
  Quot.lift (fun r=>SewRel qx p r) fun a b d=>
   propext ⟨fun e=>ow.trans e d,fun i=>ow.trans i (ow.symm d)⟩
 exact(tG P h).mp (ow.refl p)
private lemma up(k:Fin qD){w:Z}(d:w∈vC k):vF (ql k w)=vF w:=by
 rw[qa (qm k (qk k d)),qa (qe k d)];exact sound (inr (inr ⟨k,w,d,rfl,rfl⟩))
private lemma pf(k:Fin qD){z:Z}(d:z∈vD k):vF (qq k z)=vF z:=by
 have i:=q1 k d;have h:=up k i;have e:ql k (qq k z)=z:=(qx.sewInv_maps k z d.1 d.2).2.2
 rw[e]at h;exact h.symm
private lemma u5{U:aB}(d:sB U):sB (((↑):Z→wG) '' U):=OnePoint.isOpenEmbedding_coe.isOpenMap U d
private lemma kf:IsCompact (univ:Set (vI)):=by
 let H:Set (wG):=⋃ p:qU,
  ((↑):Z→wG) '' ball (qO p) (qv p.1)
 have h:sB H:= isOpen_iUnion fun p=>u5 yH
 have Q:Hᶜ⊆vH:=fun x hx k z o=>by
  subst o;have l:∀b:Bool,z∉ball (qO (k,b)) (qv k):=fun b hb=>hx (mem_iUnion.mpr ⟨(k,b),z,hb,rfl⟩)
  have h1:qv k≤‖z-qf k‖:=by simpa[qO,mem_ball,dist_eq_norm]using l false
  have h2:qv k≤‖z-qc k‖:=by simpa[qO,mem_ball,dist_eq_norm]using l true
  exact⟨zR (qn k).2.1 h1,zR (qn k).2.1 h2⟩
 let φ:(Hᶜ:Set (wG))→vI:=
  fun y=>sewnProj qx ⟨y.1,Q y.2⟩
 have e:Continuous φ:=continuous_quot_mk.comp (continuous_subtype_val.subtype_mk _)
 have hK:IsCompact (univ:Set (Hᶜ:Set (wG))):=
  isCompact_iff_isCompact_univ.mp h.isClosed_compl.isCompact
 have r:φ '' univ=univ:=by
  ext x;refine⟨fun _=>trivial,fun _=> ?_⟩;obtain⟨q,rfl⟩:=exists_rep x;by_cases hq:q.1∈Hᶜ
  · exact⟨⟨q.1,hq⟩,trivial,rfl⟩
  · rw[Set.notMem_compl_iff]at hq;rcases mem_iUnion.mp hq with⟨⟨k,b⟩,z,o,D⟩
    rw[rZ,yK]at o;have Y:z∈qg:=(qh z).mp (D▸q.2);cases b
    · have d:z∈vD k:=⟨(Y k).1,yQ o (qn k).2.2⟩;let w:=qq k z;have j:w∈vC k:=q1 k d
      have af:qv k<‖w-qc k‖:=by
       have aa:0<‖z-qf k‖:=yQ (qn k).1 d.1;have ai:0<qv k:=yQ (qn k).1 (qn k).2.1;dsimp[qO]at o
       rw[oc,sQ,ue,lt_div_iff₀ aa];nlinarith
      have i:(w:wG)∈Hᶜ:=by
       intro hH;rcases mem_iUnion.mp hH with⟨p',u,hu,J⟩
       cases yE J;rw[rZ,yK]at hu;by_cases hp:p'=(k,true)
       · subst hp;dsimp[qO]at hu;linarith
       · have:=qi (Ne.symm hp) (show‖w-qO (k,true)‖<1/2 from j.2);have:=q6 p'.1;linarith
      refine⟨⟨(w:wG),i⟩,trivial,?_⟩
      exact sound (inr (inl ⟨k,w,j,rfl,by
        have ah:ql k w=z:=(qx.sewInv_maps k z d.1 d.2).2.2
        change q.1=(ql k w:wG);rw[ah,D]⟩))
    · have d:z∈vC k:=⟨(Y k).2,yQ o (qn k).2.2⟩;let w:=ql k z;have j:w∈vD k:=qk k d
      have af:qv k<‖w-qf k‖:=qx.sew_inner k z d.1 o
      have i:(w:wG)∈Hᶜ:=by
       intro hH;rcases mem_iUnion.mp hH with⟨p',u,hu,J⟩
       cases yE J;rw[rZ,yK]at hu;by_cases hp:p'=(k,false)
       · subst hp;dsimp[qO]at hu;linarith
       · have:=qi (Ne.symm hp) (show‖w-qO (k,false)‖<1/2 from j.2);have:=q6 p'.1;linarith
      refine⟨⟨(w:wG),i⟩,trivial,?_⟩;exact sound (inr (inr ⟨k,z,d,D.symm,rfl⟩))
 rw[←r];exact hK.image e
private lemma pj:IsConnected qg:=by
 have h3:(3:Z)∈qg:=fun k=>by
  have h1:(1/8:O)<‖(3:Z)-qf k‖:=zR (by norm_num)
    (yP (by simp[qf];norm_num:(4:O)≤ |((3:Z)-qf k).re|)
     (gI _))
  have h2:(1/8:O)<‖(3:Z)-qc k‖:=zR (by norm_num)
    (yP (by simp[qc];norm_num:(2:O)≤ |((3:Z)-qc k).re|)
     (gI _))
  exact⟨zS (qF k) h1,zS (qF k) h2⟩
 have r:∀a b:Z,(∀t∈Icc (0:O) 1,(1-t)•a+t•b∈qg)→JoinedIn qg a b:=fun a b ad=>
  ⟨{
   toFun:=fun t=>(1-(t:O))•a+(t:O)•b
   continuous_toFun:=by fun_prop
   source':=by simp
   target':=by simp },fun t=>ad t.1 ⟨t.2.1,t.2.2⟩⟩
 have e:∀z:Z,(∀k:Fin qD,(1/8:O)< |z.im-qt k|)→JoinedIn qg z 3:=fun z j=>by
  let d:Z:=⟨3,z.im⟩
  have j1:JoinedIn qg z d:=r z d fun t _ k=>by
   have hi:((1-t)•z+t•d).im=z.im:=by simp[d];ring
   have hp:(1/8:O)<‖(1-t)•z+t•d-qf k‖:=zR (j k) (by
     have:=gH ((1-t)•z+t•d-qf k)
     rwa[sub_im,hi,show(qf k).im=qt k by simp[qf]]at this)
   have hn:(1/8:O)<‖(1-t)•z+t•d-qc k‖:=zR (j k) (by
     have:=gH ((1-t)•z+t•d-qc k)
     rwa[sub_im,hi,show(qc k).im=qt k by simp[qc]]at this)
   exact⟨zS (qF k) hp,zS (qF k) hn⟩
  have j2:JoinedIn qg d 3:=r d 3 fun t _ k=>by
   have hr:((1-t)•d+t•(3:Z)).re=3:=by simp[d];ring
   have hp:(1/8:O)<‖(1-t)•d+t•(3:Z)-qf k‖:=zR (by norm_num:(1/8:O)<4) (by
     have:=gI ((1-t)•d+t•(3:Z)-qf k);rw[sub_re,hr,show(qf k).re= -1 by simp[qf]]at this
     exact yP (by norm_num) this)
   have hn:(1/8:O)<‖(1-t)•d+t•(3:Z)-qc k‖:=zR (by norm_num:(1/8:O)<2) (by
     have:=gI ((1-t)•d+t•(3:Z)-qc k);rw[sub_re,hr,show(qc k).re=1 by simp[qc]]at this
     exact yP (by norm_num) this)
   exact⟨zS (qF k) hp,zS (qF k) hn⟩
  exact j1.trans j2
 refine(IsPathConnected.isConnected ⟨3,h3,fun z hz=> ?_⟩);symm
 by_cases w:∀k:Fin qD,(1/8:O)< |z.im-qt k|
 · exact e z w
 · push Not at w;obtain⟨i,y⟩:=w;let h:O:= if qt i≤z.im then 1 else -1;let l:Z:=⟨z.re,z.im+h*(1/2)⟩
   have D:∀t∈Icc (0:O) 1,(z.im-qt i)^2≤(z.im+t*(h*(1/2))-qt i)^2:=fun t ht=>by
    dsimp[h];split_ifs with hge
    · nlinarith[ht.1]
    · nlinarith[ht.1]
   have j0:JoinedIn qg z l:=r z l fun t ht k=>by
    have ae:((1-t)•z+t•l).re=z.re:=by simp[l];ring
    have j:((1-t)•z+t•l).im=z.im+t*(h*(1/2)):=(by simp[l];ring);by_cases H:k= i
    · subst H
      have J:‖z-qf k‖≤‖(1-t)•z+t•l-qf k‖:=by
       have ab:‖z-qf k‖^2≤‖(1-t)•z+t•l-qf k‖^2:=by
        simp only[←normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,ae,j,qf,add_re,add_im,neg_re,
         neg_im,Complex.one_re,Complex.one_im,mul_re,mul_im,
         I_re,I_im,ofReal_re,ofReal_im]
        linarith[D t ht]
       exact le_of_pow_le_pow_left₀ (by omega) (zO _) ab
      have Q:‖z-qc k‖≤‖(1-t)•z+t•l-qc k‖:=by
       have ab:‖z-qc k‖^2≤‖(1-t)•z+t•l-qc k‖^2:=by
        simp only[←normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,ae,j,qc,add_re,add_im,
         Complex.one_re,Complex.one_im,mul_re,mul_im,
         I_re,I_im,ofReal_re,ofReal_im]
        linarith[D t ht]
       exact le_of_pow_le_pow_left₀ (by omega) (zO _) ab
      exact⟨zR (hz k).1 J,zR (hz k).2 Q⟩
    · have hs:=pO H
      have ak: |t*(h*(1/2))| ≤1/2:=by
       rw[abs_mul,abs_mul,wL ht.1];have: |h| =1:=by dsimp[h];split_ifs<;>norm_num
       rw[this];norm_num;linarith[ht.2]
      have o:(1/8:O)< |z.im+t*(h*(1/2))-qt k| :=by
       have h1:=abs_le.mp y;have h2:=abs_le.mp ak
       rcases le_abs.mp hs with h3 | h3<;>rw[lt_abs]<;>
        [exact inr (by linarith);exact inl (by linarith)]
      exact⟨zS (qF k) (zR o (by
       have:=gH ((1-t)•z+t•l-qf k)
       rwa[sub_im,j,show(qf k).im=qt k by simp[qf]]at this)),
       zS (qF k) (zR o (by
        have:=gH ((1-t)•z+t•l-qc k)
        rwa[sub_im,j,show(qc k).im=qt k by simp[qc]]at this))⟩
   have Y:∀k:Fin qD,(1/8:O)< |l.im-qt k| :=fun k=>by
    dsimp[l];by_cases H:k= i
    · subst H;dsimp[h];split_ifs with hge<;>rw[lt_abs]
      · left;linarith
      · right;linarith
    · have hs:=pO H;have h1:=abs_le.mp y;have h2: |h*(1/2)| ≤1/2:=by dsimp[h];split_ifs<;>norm_num
      have aq:=abs_le.mp h2
      rcases le_abs.mp hs with h3 | h3<;>rw[lt_abs]<;>
       [exact inr (by linarith);exact inl (by linarith)]
   exact j0.trans (e l Y)
private lemma kG(f:vI→Z)(hf:IsHolomorphicOnSurface qx univ f):∀x:vI,f x=f (sewnInfty qx):=by
 let F:Z→Z:=fun z=>f (vF z)
 have y:∀z∈qg,zB F z:=fun z hz=>by
  obtain⟨δ,J,hd⟩:=hf.2.1 z ((qh z).mpr hz) trivial;exact hd.differentiableAt (yF z J)
 obtain⟨ae,j,a0⟩:=hf.2.2 trivial;let d:Z→Z:=fun ζ=> @ite _ (ζ=0) (yY _) (f (sewnInfty qx)) (F ζ⁻¹)
 have e:∀ζ∈ball (0:Z) ae,zB d ζ:=fun ζ a1=>a0.differentiableAt (yH.mem_nhds a1)
 have af:Continuous f:=by
  refine continuous_coinduced_dom.mpr ?_;refine continuous_iff_continuousAt.mpr fun p=> ?_
  cases hp:p.1 using OnePoint.rec with
  | infty=>
   have ag:p=vG:=tI hp;subst ag;rw[ContinuousAt,Metric.tendsto_nhds];intro ε ar
   have au:=(e 0 (yG j)).continuousAt;obtain⟨Y,H,hb⟩:=continuousAt_iff.mp au ε ar
   let a2:=min Y (ae/2);have aH:0<a2:=sP H (yT j);let K:aB:=aE 0 (a2⁻¹)
   have ah:sB (({infty}:Set (wG))∪((↑):Z→wG) '' Kᶜ):=by
    have ac:infty∈(({infty}:Set (wG))∪((↑):Z→wG) '' Kᶜ):=mem_union_left _ (mem_singleton _)
    refine(isOpen_iff_of_mem ac).mpr ?_
    have aJ:(((↑):Z→wG) ⁻¹' (({infty}:Set (wG))∪((↑):Z→wG) '' Kᶜ)ᶜ)=K:=by
     ext z;constructor
     · intro hz;by_contra bi;exact hz (inr ⟨z,bi,rfl⟩)
     · rintro ai (h1 | ⟨w,bj,bk⟩)
       · exact coe_ne_infty z h1
       · exact bj (yE bk▸ai)
    rw[←Set.preimage_compl,aJ];exact⟨isClosed_closedBall,zL (0:Z) (a2⁻¹)⟩
   refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
     (ah.mem_nhds (mem_union_left _ rfl))) fun q hq=> ?_
   rcases hq with bl | ⟨z,ai,bc⟩
   · have bm:q=vG:=tI bl;subst bm;simp[ar]
   · simp only[K,mem_compl_iff,mem_closedBall,dist_zero_right,not_le]at ai
     have bn:0<‖z‖:=yQ (rQ.mpr aH) ai;have bo:z≠0:=fun h=>by rw[h,gC]at bn;linarith
     have bN:‖z⁻¹‖<Y:=zR
      (by rw[sS];simpa only[inv_inv]using inv_strictAnti₀ (rQ.mpr aH) ai) (yL _ _)
     have hd:=hb (show dist z⁻¹ 0<Y by rwa[wM]);have bp:d 0=f (sewnInfty qx):= if_pos rfl
     have aw:d z⁻¹=f (sewnProj qx q):=by
      change(if z⁻¹=0 then _ else _)=_;rw[if_neg (inv_ne_zero bo),inv_inv]
      have i:z∈qg:=(qh z).mp (bc▸q.2);dsimp[F];rw[qa i];exact tG (fun r=>f (sewnProj qx r)) (tI bc)
     rwa[bp,aw]at hd
  | coe z=>
   have i:z∈qg:=(qh z).mp (hp▸p.2);obtain⟨δ,J,o⟩:=sN.mp qr z i;have hc:=(y z i).continuousAt
   rw[ContinuousAt]
   have aJ:(val ⁻¹' (((↑):Z→wG) '' ball z δ):Set (vH))∈nhds p:=
    continuous_subtype_val.continuousAt.preimage_mem_nhds ((u5 yH).mem_nhds ⟨z,yG J,hp.symm⟩)
   rw[Metric.tendsto_nhds];intro ε ar;obtain⟨Y,H,hb⟩:=continuousAt_iff.mp hc ε ar
   have a3:(val ⁻¹' (((↑):Z→wG) '' ball z (min δ Y)):Set (vH))∈nhds p:=
    continuous_subtype_val.continuousAt.preimage_mem_nhds ((u5 yH).mem_nhds ⟨z,yG (sP J H),hp.symm⟩)
   filter_upwards[a3]with q ⟨w,hw,hqw⟩;have bq:w∈qg:=o (zP (yL _ _) hw)
   have h1:f (sewnProj qx q)=F w:=by
    dsimp[F];rw[qa bq];exact tG (fun r=>f (sewnProj qx r)) (tI hqw.symm)
   have h2:f (sewnProj qx p)=F z:=by dsimp[F];rw[qa i];congr 2;exact tI hp
   change dist (f (sewnProj qx q)) (f (sewnProj qx p))<ε;rw[h1,h2];exact hb (zR hw (yM _ _))
 obtain⟨l,_,aU⟩:=kf.exists_isMaxOn ⟨sewnInfty qx,trivial⟩ af.norm.continuousOn
 have a4:∃D∈qg,F D=f l:=by
  obtain⟨aj,rfl⟩:=exists_rep l;cases hp:aj.1 using OnePoint.rec with
  | coe D=>
   have i:D∈qg:=(qh D).mp (hp▸aj.2);refine⟨D,i,?_⟩;dsimp[F];rw[qa i]
   exact tG (fun q=>f (sewnProj qx q)) (tI hp.symm)
  | infty=>
   have ag:aj=vG:=tI hp;subst ag
   have aa:IsLocalMax (norm ∘ d) 0:=by
    filter_upwards[yF (0:Z) j]with ζ _;change‖d ζ‖≤‖d 0‖;have h0:d 0=f (sewnInfty qx):= if_pos rfl
    rw[h0];dsimp[d];split_ifs<;>exact aU trivial
   obtain⟨r,hr,ax⟩:=sD.mp (Complex.eventually_eq_of_isLocalMax_norm
     (mem_of_superset (yF 0 j) fun ζ a1=>e ζ a1)
     aa)
   let B:O:=1000*((ud:O)+2);let R:O:=max (2/r+1) (B+2);have Q:0<R:=zR (by positivity) (yN _ _)
   have a5:(R:Z)∈qg:=fun k=>by
    have ⟨br,bs⟩:=q9 k;have ak:B+2≤R:=yO _ _;have a6:‖(R:Z)‖=R:=by rw[wJ,cU Q.le]
    have tp:=zQ (R:Z) (qf k) 0;have tn:=zQ (R:Z) (qc k) 0;simp only[sub_zero,a6]at tp tn;have:=qF k
    exact⟨by dsimp[B]at ak;linarith,by dsimp[B]at ak;linarith⟩
   have a7:((R:Z)⁻¹)∈ball (0:Z) r:=by
    rw[rZ,wM,sS,wJ,cU Q.le];have:2/r<R:=(by linarith[yN (2/r+1) (B+2)]);rw[inv_lt_comm₀ Q hr]
    have bv:1/r<2/r:=div_lt_div_of_pos_right (by norm_num) hr
    rw[one_div]at bv;linarith[yN (2/r+1) (B+2)]
   have bw:=ax (show dist (R:Z)⁻¹ 0<r by simpa[dist_zero_right]using a7)
   have al:((R:Z)⁻¹)≠0:= inv_ne_zero (xD.mpr (wS Q))
   have h1:d (R:Z)⁻¹=F (R:Z):=by change(if _ then _ else _)=_;rw[if_neg al,inv_inv]
   have h0:d 0=f (sewnInfty qx):= if_pos rfl;exact⟨(R:Z),a5,h1.symm.trans (bw.trans h0)⟩
 obtain⟨D,am,ay⟩:=a4
 have ab:∀z∈qg,F z=f l:=by
  let A:aB:={z∈qg|F z=f l};let B:aB:={z∈qg|F z≠f l}
  have an:sB A:=sN.mpr fun z ⟨i,aw⟩=>by
   obtain⟨δ,J,o⟩:=sN.mp qr z i
   have aa:IsLocalMax (norm ∘ F) z:=tK fun w=>by change‖F w‖≤‖F z‖;rw[aw];exact aU trivial
   have bx:=Complex.eventually_eq_of_isLocalMax_norm
    (mem_of_superset (yF z J) fun w hw=>y w (o hw)) aa
   obtain⟨Y,H,hc⟩:=sD.mp bx
   exact⟨min δ Y,sP J H,fun w hw=>⟨o (zP (yL _ _) hw),(hc (zP (yM _ _) hw)).trans aw⟩⟩
  have ao:sB B:=sN.mpr fun z ⟨i,ap⟩=>by
   obtain⟨δ,J,o⟩:=sN.mp qr z i;have az:=(y z i).continuousAt.eventually_ne ap
   obtain⟨Y,H,hc⟩:=sD.mp az;exact⟨min δ Y,sP J H,fun w hw=>⟨o (zP (yL _ _) hw),hc (zP (yM _ _) hw)⟩⟩
  intro z hz;by_contra ap;have o:qg⊆A∪B:=fun w hw=> if h:F w=f l then inl ⟨hw,h⟩else inr ⟨hw,h⟩
  have a8:Disjoint (qg∩A) (qg∩B):=eO.mpr fun w aA bz=>bz.2.2 aA.2.2
  rcases pj.isPreconnected A B an ao o ⟨D,am,am,ay⟩ ⟨z,hz,hz,ap⟩with⟨w,aA,hwA,hwB⟩
  exact eO.mp a8 ⟨aA,hwA⟩ ⟨aA,hwB⟩
 have bf:f (sewnInfty qx)=f l:=by
  let B:O:=1000*((ud:O)+2);have au:=(e 0 (yG j)).continuousAt;rw[continuousAt_iff]at au;by_contra ap
  have bg:0<dist (f (sewnInfty qx)) (f l):=dist_pos.mpr ap;obtain⟨Y,H,hb⟩:=au _ bg
  let R:O:=max (2/Y+1) (B+2);have Q:0<R:=zR (by positivity) (yN _ _)
  have a5:(R:Z)∈qg:=fun k=>by
   have ⟨br,bs⟩:=q9 k;have ak:B+2≤R:=yO _ _;have a6:‖(R:Z)‖=R:=by rw[wJ,cU Q.le]
   have tp:=zQ (R:Z) (qf k) 0;have tn:=zQ (R:Z) (qc k) 0;simp only[sub_zero,a6]at tp tn;have:=qF k
   exact⟨by dsimp[B]at ak;linarith,by dsimp[B]at ak;linarith⟩
  have a7:dist ((R:Z)⁻¹) 0<Y:=by
   rw[wM,sS,wJ,cU Q.le,inv_lt_comm₀ Q H];have:1/Y<2/Y:=div_lt_div_of_pos_right (by norm_num) H
   rw[one_div]at this;linarith[yN (2/Y+1) (B+2)]
  have hd:=hb a7;have al:((R:Z)⁻¹)≠0:= inv_ne_zero (xD.mpr (wS Q))
  have h1:d (R:Z)⁻¹=f l:=by change(if _ then _ else _)=_;rw[if_neg al,inv_inv];exact ab _ a5
  have h0:d 0=f (sewnInfty qx):= if_pos rfl;rw[h1,h0,dist_comm]at hd;exact lt_irrefl _ hd
 intro x;obtain⟨p,rfl⟩:=exists_rep x;cases hp:p.1 using OnePoint.rec with
 | infty=>
  have ag:p=vG:=tI hp;subst ag;rfl
 | coe z=>
  have i:z∈qg:=(qh z).mp (hp▸p.2)
  have h1:f (sewnProj qx p)=F z:=by dsimp[F];rw[qa i];exact tG (fun q=>f (sewnProj qx q)) (tI hp)
  change f (sewnProj qx p)=_;rw[h1,ab z i,bf]
private lemma oo{b c:Z→Z}(H:zA b qg) (J:zA c qg)(y:∀z∈qg,b z*c z=0):(∀z∈qg,b z=0)∨(∀z∈qg,c z=0):=by
 by_cases h:∀z∈qg,b z=0
 · exact inl h
 · right;push Not at h;rcases h with⟨i,d,j⟩
   have o:=J.analyticOnNhd qr
   have l:=(H.differentiableAt (qr.mem_nhds d)).continuousAt.eventually_ne j
   have e:c=ᶠ[nhds i] 0:=by
    filter_upwards[qr.mem_nhds d,l]with w Q D;exact(mul_eq_zero.mp (y w Q)).resolve_left D
   have r:∃ᶠ w in nhdsWithin i ({i}ᶜ),c w=0:=(e.filter_mono nhdsWithin_le_nhds).frequently
   exact o.eqOn_zero_of_preconnected_of_frequently_eq_zero pj.isPreconnected d r
private lemma og(u:vI→O)(dw:∀z∈qg,∃δ:O,0<δ∧zD 2 (fun w:Z=>u (vF w)) (ball z δ))(cj:∃δ:O,0<δ∧zD 2
  (fun Q:Z=> @ite _ (Q=0) (yY _) (u (sewnInfty qx)) (u (vF Q⁻¹)))
  (ball 0 δ)):
 tB (um (fun w:Z=>u (vF w))) vE wI∧
 (∫ z in vE,um (fun w:Z=>u (vF w)) z)=0:=by
 let U:Z→O:=fun w=>u (vF w)
 have aq:zD 2 U qg:=fun z hz=>by
  obtain⟨δ,ek,hd⟩:=dw z hz;exact(hd.contDiffAt (yF z ek)).contDiffWithinAt
 have ck:∀(k:Fin qD),∀w∈vC k,U (ql k w)=U w:=(fun k w hw=>tG u (up k hw));obtain⟨aU,bx,ag⟩:=cj
 let d:Z→O:=fun Q=> @ite _ (Q=0) (yY _) (u (sewnInfty qx)) (U Q⁻¹)
 let ak:O:=aU/2;have aV:0<ak:=yT bx;have ai:aE (0:Z) ak⊆ball 0 aU:=closedBall_subset_ball (fM bx)
 have bi:tA (fun Q=>‖sA O d Q‖) (aE 0 ak):=
  ((ag.continuousOn_fderiv_of_isOpen yH (by norm_num)).mono ai).norm
 have bj:tA (fun Q=> |um d Q|) (aE 0 ak):=by
  have b5:=(ag.fderiv_of_isOpen isOpen_ball (m:=1) (by norm_num))
   |>.continuousOn_fderiv_of_isOpen yH (by norm_num)
  have c0:∀Q∈ball (0:Z) aU,um d Q=sA O (sA O d) Q 1 1+sA O (sA O d) Q I I:=fun Q c3=>by
   have hc:zE 2 d Q:=ag.contDiffAt (yH.mem_nhds c3)
   have a0:∀ᶠ w in nhds Q,tL d w:=
    (hc.eventually (by simp)).mono fun w hw=>hw.differentiableAt (by norm_num)
   have hD:tL (sA O d) Q:=(hc.fderiv_right (m:=1) (by norm_num)).differentiableAt bY
   have cP:∀t:O,HasDerivAt (fun s:O=>(s:Z)) (1:Z) t:=fun t=>by simpa using(dT t).ofReal_comp
   have bq:∀x y:O,HasDerivAt (fun x':O=>(⟨x',y⟩:Z)) (1:Z) x:=fun x y=>by
    have he:(fun x':O=>(⟨x',y⟩:Z))=fun x':O=>(x':Z)+(y:Z)*I:=by funext x';apply xW<;>simp
    rw[he];simpa using(cP x).add_const ((y:Z)*I)
   have br:∀x y:O,HasDerivAt (fun y':O=>(⟨x,y'⟩:Z)) I y:=fun x y=>by
    have he:(fun y':O=>(⟨x,y'⟩:Z))=fun y':O=>(x:Z)+(y':Z)*I:=by funext y';apply xW<;>simp
    rw[he];simpa using((cP y).mul_const I).const_add (x:Z)
   have c4:(fun x:O=>deriv (fun x':O=>d ⟨x',Q.im⟩) x)=ᶠ[nhds Q.re] fun x:O=>sA O d ⟨x,Q.im⟩ 1:=by
    obtain⟨η,af,hb⟩:=sD.mp a0
    refine sD.mpr ⟨η,af,fun x hx=>((hb (by
      rw[yK,show(⟨x,Q.im⟩:Z)-Q=((x-Q.re:O):Z)by apply Complex.ext<;>simp,wJ]
      simpa[dist_eq]using hx)).hasFDerivAt.comp_hasDerivAt x (bq x Q.im)).deriv⟩
   have c5:(fun y:O=>deriv (fun y':O=>d ⟨Q.re,y'⟩) y)=ᶠ[nhds Q.im] fun y:O=>sA O d ⟨Q.re,y⟩ I:=by
    obtain⟨η,af,hb⟩:=sD.mp a0
    refine sD.mpr ⟨η,af,fun y hy=>((hb (by
      rw[yK,show(⟨Q.re,y⟩:Z)-Q=I*((y-Q.im:O):Z)by apply Complex.ext<;>simp,sE,norm_I,cA,wJ]
      simpa[dist_eq]using hy)).hasFDerivAt.comp_hasDerivAt y (br Q.re y)).deriv⟩
   have b6:HasFDerivAt (sA O d) (sA O (sA O d) Q) ⟨Q.re,Q.im⟩:=by rw[eta];exact hD.hasFDerivAt
   have c6:HasDerivAt (fun x:O=>sA O d ⟨x,Q.im⟩ 1) (sA O (sA O d) Q 1 1) Q.re:=
    ((apply O O (1:Z)).hasFDerivAt.comp_hasDerivAt Q.re (b6.comp_hasDerivAt Q.re (bq Q.re Q.im)))
   have c7:HasDerivAt (fun y:O=>sA O d ⟨Q.re,y⟩ I) (sA O (sA O d) Q I I) Q.im:=
    ((apply O O I).hasFDerivAt.comp_hasDerivAt Q.im (b6.comp_hasDerivAt Q.im (br Q.re Q.im)))
   unfold um;rw[c4.deriv_eq,c5.deriv_eq,c6.deriv,c7.deriv]
  have a1:= isBoundedBilinearMap_apply (𝕜:=O) (E:=Z) (F:=O)
  have a2:= isBoundedBilinearMap_apply (𝕜:=O) (E:=Z) (F:=Z→L[O] O)
  have cm:tA (fun Q=>sA O (sA O d) Q 1 1) (ball 0 aU):=a1.continuous.comp_continuousOn
    ((a2.continuous.comp_continuousOn (b5.prodMk yA)).prodMk yA)
  have el:tA (fun Q=>sA O (sA O d) Q I I) (ball 0 aU):=a1.continuous.comp_continuousOn
    ((a2.continuous.comp_continuousOn (b5.prodMk yA)).prodMk yA)
  exact(((cm.add el).congr fun Q c3=>c0 Q c3).mono ai).abs
 obtain⟨c8,_,b7⟩:=(zL (0:Z) ak).exists_isMaxOn (nonempty_closedBall.mpr aV.le) bi
 obtain⟨c9,_,da⟩:=(zL (0:Z) ak).exists_isMaxOn (nonempty_closedBall.mpr aV.le) bj
 set D:O:=‖sA O d c8‖;set b8:O:= |um d c9|
 have bB:0≤D:=zO _;have bM:0≤b8:=gK _;let bN:O:=1000*((ud:O)+2)
 have b9:∀p:qU,‖qO p‖≤bN:=fun p=>by
  have hy: |qt p.1| ≤1000*((ud:O)+1):=by
   unfold qt;dsimp only;by_cases bb:p.1.1=0
   · rw[if_pos bb,abs_zero];positivity
   · rw[if_neg bb];have bf:(p.1.1-1)/4<ud:=by have:=p.1.2;unfold qD at this;omega
     have:(((p.1.1-1)/4:ℕ):O)+1≤(ud:O):=by exact_mod_cast bf
     have e7:(0:O)≤(((p.1.1-1)/4:ℕ):O):=gJ _;split_ifs<;>(rw[abs_le];constructor<;>linarith)
  rcases p with⟨k,b⟩;cases b<;>dsimp[qO,qf,qc,bN]<;>
   (have c1:‖qf k‖≤1+ |qt k| :=yP (yV (-1:Z) (I*(qt k:Z))) (by simp)
    have c2:‖qc k‖≤1+ |qt k| :=yP (yV (1:Z) (I*(qt k:Z))) (by simp)
    dsimp[qf,qc]at c1 c2;linarith)
 let ad:O:=max (ak⁻¹+2) (bN+2)
 have aj:1≤ad:=yP (by linarith[rQ.mpr aV]:(1:O)≤ak⁻¹+2)
  (yN _ _)
 have a3:∀z:Z,ad≤‖z‖→ |jr U z| ≤D/‖z‖^2∧ |js U z| ≤D/‖z‖^2∧ |um U z| ≤b8/‖z‖^4:=fun z hz=>by
  have db:1<‖z‖:=zR (by norm_num)
   (yP (show(2:O)≤ad by linarith[yN (ak⁻¹+2) (bN+2),rQ.mpr aV]) hz)
  have dc:z≠0:=fun h=>by rw[h,gC]at db;linarith
  have al:z⁻¹∈aE (0:Z) ak:=by
   rw[eA,wM,sS];exact inv_le_of_inv_le₀ aV (by linarith[yN (ak⁻¹+2) (bN+2)])
  have a0:U=ᶠ[nhds z] fun w:Z=>d w⁻¹:=by
   filter_upwards[isOpen_compl_singleton.mem_nhds dc]with w hw
   change U w= if w⁻¹=0 then _ else U (w⁻¹)⁻¹;rw[if_neg (inv_ne_zero hw),inv_inv]
  have bk:tL d z⁻¹:=(ag.contDiffAt (yH.mem_nhds (ai al))).differentiableAt (by norm_num)
  have au:HasDerivAt (fun w:Z=>w⁻¹) (-(z^2)⁻¹) z:=(hasDerivAt_inv dc).congr_deriv (by ring)
  have dy:HasDerivAt (fun x:O=>U ⟨x,z.im⟩) (sA O d z⁻¹ (-(z^2)⁻¹)) z.re:=by
   have h1:HasDerivAt (fun x:O=>d (⟨x,z.im⟩:Z)⁻¹) (sA O d z⁻¹ (-(z^2)⁻¹)) z.re:=by
    have dz:=q4 au.differentiableAt;rw[au.deriv]at dz
    have h0:HasFDerivAt d (sA O d z⁻¹) (⟨z.re,z.im⟩:Z)⁻¹:=by rw[eta];exact bk.hasFDerivAt
    exact h0.comp_hasDerivAt z.re dz
   refine h1.congr_of_eventuallyEq ?_;obtain⟨η,af,hb⟩:=sD.mp a0
   exact sD.mpr ⟨η,af,fun x hx=>hb (by
    rw[yK,show(⟨x,z.im⟩:Z)-z=((x-z.re:O):Z)by apply Complex.ext<;>simp,wJ]
    simpa[dist_eq]using hx)⟩
  have dA:HasDerivAt (fun y:O=>U ⟨z.re,y⟩) (sA O d z⁻¹ (I*(-(z^2)⁻¹))) z.im:=by
   have h1:HasDerivAt (fun y:O=>d (⟨z.re,y⟩:Z)⁻¹) (sA O d z⁻¹ (I*(-(z^2)⁻¹))) z.im:=by
    have dB:=q5 au.differentiableAt;rw[au.deriv]at dB
    have h0:HasFDerivAt d (sA O d z⁻¹) (⟨z.re,z.im⟩:Z)⁻¹:=by rw[eta];exact bk.hasFDerivAt
    exact h0.comp_hasDerivAt z.im dB
   refine h1.congr_of_eventuallyEq ?_;obtain⟨η,af,hb⟩:=sD.mp a0
   exact sD.mpr ⟨η,af,fun y hy=>hb (by
    rw[yK,show(⟨z.re,y⟩:Z)-z=I*((y-z.im:O):Z)by apply Complex.ext<;>simp,sE,norm_I,cA,wJ]
    simpa[dist_eq]using hy)⟩
  have cn: |jr U z| ≤D/‖z‖^2:=by
   change |deriv (fun x=>U ⟨x,z.im⟩) z.re| ≤_;rw[dy.deriv,←cV]
   calc
    ‖sA O d z⁻¹ (-(z^2)⁻¹)‖
     ≤‖sA O d z⁻¹‖*‖-(z^2)⁻¹‖:=ContinuousLinearMap.le_opNorm _ _
    _≤D*(‖z‖^2)⁻¹:=by rw[norm_neg,sS,sR];exact zG (b7 al) (by positivity)
    _=D/‖z‖^2:=xG _ _
  have co: |js U z| ≤D/‖z‖^2:=by
   change |deriv (fun y=>U ⟨z.re,y⟩) z.im| ≤_;rw[dA.deriv,←cV]
   calc
    ‖sA O d z⁻¹ (I*(-(z^2)⁻¹))‖
     ≤‖sA O d z⁻¹‖*‖I*(-(z^2)⁻¹)‖:=ContinuousLinearMap.le_opNorm _ _
    _≤D*(‖z‖^2)⁻¹:=by rw[sE,norm_I,cA,norm_neg,sS,sR];exact zG (b7 al) (by positivity)
    _=D/‖z‖^2:=xG _ _
  have ca:um U z=‖-(z^2)⁻¹‖^2*um d z⁻¹:=by
   rw[uZ a0,pV (U:={(0:Z)}ᶜ) isOpen_compl_singleton dc (differentiableOn_inv)
    (ag.contDiffAt (isOpen_ball.mem_nhds (ai al))),au.deriv]
  refine⟨cn,co,?_⟩;rw[ca,abs_mul,wL (sq_nonneg _),norm_neg,sS,sR,inv_pow,←pow_mul,cD,xG]
  exact zG (da al) (by positivity)
 have aA:tA (um U) qg:=by
  have b5:=(aq.fderiv_of_isOpen qr (m:=1) (by norm_num))
   |>.continuousOn_fderiv_of_isOpen qr (by norm_num)
  have a1:= isBoundedBilinearMap_apply (𝕜:=O) (E:=Z) (F:=O)
  have a2:= isBoundedBilinearMap_apply (𝕜:=O) (E:=Z) (F:=Z→L[O] O)
  have cm:tA (fun _:Z=>(1:Z)) qg:=yA;have dC:tA (fun _:Z=>I) qg:=yA
  refine((a1.continuous.comp_continuousOn
   ((a2.continuous.comp_continuousOn (b5.prodMk cm)).prodMk cm)).add
   (a1.continuous.comp_continuousOn
    ((a2.continuous.comp_continuousOn (b5.prodMk dC)).prodMk dC))).congr fun z hz=> ?_
  have hc:zE 2 U z:=aq.contDiffAt (qr.mem_nhds hz)
  have a0:∀ᶠ w in nhds z,tL U w:=
   (hc.eventually (by simp)).mono fun w hw=>hw.differentiableAt (by norm_num)
  have hD:tL (sA O U) z:=(hc.fderiv_right (m:=1) (by norm_num)).differentiableAt bY;have bq:=ui
  have br:=uj
  have c4:(fun x:O=>deriv (fun x':O=>U ⟨x',z.im⟩) x)=ᶠ[nhds z.re] fun x:O=>sA O U ⟨x,z.im⟩ 1:=by
   obtain⟨η,af,hb⟩:=sD.mp a0
   exact sD.mpr ⟨η,af,fun x hx=>((hb (by
     rw[yK,show(⟨x,z.im⟩:Z)-z=((x-z.re:O):Z)by apply Complex.ext<;>simp,wJ]
     simpa[dist_eq]using hx)).hasFDerivAt.comp_hasDerivAt x (bq x z.im)).deriv⟩
  have c5:(fun y:O=>deriv (fun y':O=>U ⟨z.re,y'⟩) y)=ᶠ[nhds z.im] fun y:O=>sA O U ⟨z.re,y⟩ I:=by
   obtain⟨η,af,hb⟩:=sD.mp a0
   exact sD.mpr ⟨η,af,fun y hy=>((hb (by
     rw[yK,show(⟨z.re,y⟩:Z)-z=I*((y-z.im:O):Z)by apply Complex.ext<;>simp,sE,norm_I,cA,wJ]
     simpa[dist_eq]using hy)).hasFDerivAt.comp_hasDerivAt y (br z.re y)).deriv⟩
  have b6:HasFDerivAt (sA O U) (sA O (sA O U) z) ⟨z.re,z.im⟩:=by rw[eta];exact hD.hasFDerivAt
  have c6:deriv (fun x:O=>sA O U ⟨x,z.im⟩ 1) z.re=sA O (sA O U) z 1 1:=
   ((apply O O (1:Z)).hasFDerivAt.comp_hasDerivAt z.re
    (b6.comp_hasDerivAt z.re (bq z.re z.im))).deriv
  have c7:deriv (fun y:O=>sA O U ⟨z.re,y⟩ I) z.im=sA O (sA O U) z I I:=
   ((apply O O I).hasFDerivAt.comp_hasDerivAt z.im (b6.comp_hasDerivAt z.im (br z.re z.im))).deriv
  unfold um;rw[c4.deriv_eq,c5.deriv_eq,c6,c7];rfl
 let cb:aB:={z:Z| ∀k:Fin qD,
  qv k≤‖z-qf k‖∧qv k≤‖z-qc k‖}
 have bg:IsClosed cb:=by
  have:cb=⋂ k:Fin qD,({z:Z|qv k≤‖z-qf k‖}∩{z:Z|qv k≤‖z-qc k‖}):=by ext z;simp[cb]
  rw[this];exact isClosed_iInter fun k=>
   (isClosed_le zM (zN.sub zM).norm).inter (isClosed_le zM (zN.sub zM).norm)
 have ao:cb⊆qg:=fun z hz k=>⟨zR (qn k).2.1 (hz k).1,zR (qn k).2.1 (hz k).2⟩
 have av:vE⊆cb:=(fun z hz k=>⟨(hz k).1,(hz k).2.le⟩);have ax:tC vE:=by exact pl
 have cc:tB (um U) (vE∩aE 0 ad):=((aA.mono (inter_subset_left.trans ao)).integrableOn_compact
   ((zL (0:Z) ad).inter_left bg)).mono_set
   (Set.inter_subset_inter_left _ av)
 have b0:tB (um U) (vE∩(aE 0 ad)ᶜ) wI:=by
  have bt:Integrable (fun q:O×O=>(1+q.1^2)⁻¹*(1+q.2^2)⁻¹) wI:=
   integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  have dI:Integrable (fun z:Z=>(4*b8)*((1+z.re^2)⁻¹*(1+z.im^2)⁻¹)) wI:=
   ((volume_preserving_equiv_real_prod.integrable_comp_emb
    equivRealProdCLM.toHomeomorph.measurableEmbedding).mpr bt).const_mul _
  refine dI.integrableOn.mono' (((aA.mono (av.trans ao)).aestronglyMeasurable ax).mono_set
    inter_subset_left)
   (MeasureTheory.ae_restrict_of_forall_mem
    (ax.inter isClosed_closedBall.isOpen_compl.measurableSet) fun z ⟨_,hz⟩=> ?_)
  simp only[mem_compl_iff,mem_closedBall,dist_zero_right,not_le]at hz
  rw[cV];refine yP (a3 z hz.le).2.2 ?_;have h1:1≤‖z‖^2:=by nlinarith[aj]
  have em:z.re^2+z.im^2=‖z‖^2:=by rw[←xC,gE];ring
  have e3:(1+z.re^2)*(1+z.im^2)≤4*‖z‖^4:=by nlinarith[yU z.re,yU z.im]
  have dK:0<‖z‖:=zR (by positivity) hz.le
  rw[←mul_inv,←xG,div_le_div_iff₀ (by positivity) (by positivity)];nlinarith[bM]
 have a4:tB (um U) vE:=by
  have dd:vE=(vE∩aE 0 ad)∪(vE∩(aE 0 ad)ᶜ):=by
   ext z;constructor
   · intro hz;by_cases h:z∈aE (0:Z) ad
     · exact inl ⟨hz,h⟩
     · exact inr ⟨hz,h⟩
   · rintro(⟨hz,_⟩ | ⟨hz,_⟩)<;>exact hz
  rw[dd];exact cc.union b0
 refine⟨a4,?_⟩;let bc:qU→O:=fun p=>(1/2-qv p.1)/4
 have j:∀p:qU,0<bc p:=fun p=>by dsimp[bc];linarith[q6 p.1]
 have ac:∀p:qU,0<qv p.1:=fun p=>yQ (qn p.1).1 (qn p.1).2.1
 let am:qU→O→O:=fun p r=>1-smoothTransition ((r-(qv p.1+bc p))/bc p)
 have ab:∀p:qU,ContDiff O aD (am p):=fun p=>
  contDiff_const.sub (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
 have ap:∀(p:qU) {r:O},r≤qv p.1+bc p→am p r=1:=fun p {r} hr=>by
  dsimp only[am];rw[smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
   (by linarith) (j p).le),gF]
 have ar:∀(p:qU) {r:O},qv p.1+2*bc p≤r→am p r=0:=fun p {r} hr=>by
  dsimp only[am];rw[smoothTransition.one_of_one_le ((one_le_div (j p)).mpr (by linarith)),cH]
 let J:qU→Z→O:=fun p z=>1-am p ‖z-qO p‖
 have cp:∀p:qU,ContDiff O 1 (J p):=fun p=>by
  rw[contDiff_iff_contDiffAt];intro z;by_cases bf:‖z-qO p‖<qv p.1+bc p
  · refine(contDiffAt_const (c:=(0:O))).congr_of_eventuallyEq ?_
    filter_upwards[(yJ (zN.sub zM).norm zM).mem_nhds bf]with w hw;change 1-am p ‖w-qO p‖=0
    rw[ap p (show‖w-qO p‖≤_ from le_of_lt hw),cH]
  · have dO:z-qO p≠0:=fun h=>by rw[sub_eq_zero.mp h,cH,gC]at bf;linarith[ac p,j p]
    have hc:zE 1 (fun u:Z=>am p ‖u-qO p‖) z:=(((ab p).of_le (yZ)).contDiffAt.comp z (uw (n:=1) dO))
    exact(contDiffAt_const (c:=(1:O))).sub hc
 let ψ:Z→O:=(fun z=>∏ p:qU,J p z);have cr:ContDiff O 1 ψ:=kF cp
 let l:Z→O:=fun z=> @ite _ (z∈qg) (yY _) (ψ z*jr U z) 0
 let o:Z→O:=fun z=> @ite _ (z∈qg) (yY _) (ψ z*js U z) 0
 have aJ:zD 1 (jr U) qg∧zD 1 (js U) qg:=by
  have hD:zD 1 (sA O U) qg:=aq.fderiv_of_isOpen qr (m:=1) (by norm_num);have bq:=ui;have br:=uj
  refine⟨(((apply O O (1:Z)).contDiff).comp_contDiffOn hD).congr fun z hz=> ?_,
   (((apply O O I).contDiff).comp_contDiffOn hD).congr
   fun z hz=> ?_⟩
  · have hd:HasFDerivAt U (sA O U z) ⟨z.re,z.im⟩:=by
     rw[eta];exact((aq.contDiffAt (qr.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    exact(hd.comp_hasDerivAt z.re (bq z.re z.im)).deriv
  · have hd:HasFDerivAt U (sA O U z) ⟨z.re,z.im⟩:=by
     rw[eta];exact((aq.contDiffAt (qr.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    exact(hd.comp_hasDerivAt z.im (br z.re z.im)).deriv
 have an:ContDiff O 1 l∧ContDiff O 1 o:=by
  have mkV:∀(g:Z→O),zD 1 g qg→ContDiff O 1 (fun z=> @ite _ (z∈qg) (yY _) (ψ z*g z) 0):=
   fun g hg=>contDiff_iff_contDiffAt.mpr fun z=>by
    by_cases cs:∃p:qU,‖z-qO p‖<qv p.1+bc p
    · rcases cs with⟨p,hp⟩
      refine(contDiffAt_const (c:=(0:O))).congr_of_eventuallyEq ?_
      filter_upwards[(yJ (zN.sub zM).norm zM).mem_nhds hp]with w hw
      have h0:ψ w=0:=oM p
       (by change 1-am p ‖w-qO p‖=0;rw[ap p (show‖w-qO p‖≤_ from le_of_lt hw),cH])
      split_ifs<;>simp[h0]
    · push Not at cs
      have dQ:z∈qg:=fun k=>
       ⟨zR (by linarith[(qn k).2.1,j (k,false)])
        (cs (k,false)),
        zR (by linarith[(qn k).2.1,j (k,true)])
         (cs (k,true))⟩
      refine(cr.contDiffAt.mul (hg.contDiffAt (qr.mem_nhds dQ))).congr_of_eventuallyEq ?_
      filter_upwards[qr.mem_nhds dQ]with w hw;exact if_pos hw
  exact⟨mkV _ aJ.1,mkV _ aJ.2⟩
 let ae:qU→O:=fun p=>qv p.1+3*bc p
 have e:∀p:qU,qv p.1<ae p∧ae p<1/2:=fun p=>by dsimp[ae,bc];have:=q6 p.1;constructor<;>linarith
 let Ap:qU→aB:=fun p=>{z:Z|qv p.1<‖z-qO p‖∧‖z-qO p‖<ae p}
 let Y:qU→Z→O:=(fun p z=>am p ‖z-qO p‖*jr U z);let aa:qU→Z→O:=fun p z=>am p ‖z-qO p‖*js U z
 have ay:∀p:qU,sB (Ap p):=fun p=>(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
 have b1:∀{p q:qU},p≠q→Disjoint (Ap p) (Ap q):=fun eo=>
  eO.mpr fun z db ep=>by have:=qi eo (yQ db.2 (e _).2);have:=yQ ep.2 (e _).2;linarith
 have bm:∀p:qU,Ap p⊆vE:=fun p z hz k=>by
  have bf:‖z-qO p‖<1/2:=yQ hz.2 (e p).2
  have cQ:∀b:Bool,qv k<‖z-qO (k,b)‖:=fun b=>by
   by_cases he:p=(k,b)
   · subst he;exact hz.1
   · exact yQ (zS (q6 k) (by norm_num)) (qi he bf)
  exact⟨(cQ false).le,cQ true⟩
 have bn:∀p:qU,{z:Z|qv p.1≤‖z-qO p‖∧‖z-qO p‖≤ae p}⊆qg:=fun p z hz=>by
  have bf:‖z-qO p‖<1/2:=zS hz.2 (e p).2;rcases p with⟨k,b⟩;cases b
  · exact qm k ⟨zR (qn k).2.1 hz.1,bf⟩
  · exact qe k ⟨zR (qn k).2.1 hz.1,bf⟩
 let aw:qU→O→O:=fun p i=>deriv (fun s:O=>U (qO p+⟨s*cos i,s*sin i⟩)) (qv p.1)
 have a5:∀p:qU,tB (uX (Y p) (aa p)) (Ap p) wI∧(∫ z in Ap p,uX (Y p) (aa p) z)=
   -qv p.1*∫ i in (-pi)..Real.pi,aw p i:=fun p=>by
  have h:=uu (qO p) (ac p) (e p).1 qr (bn p) aq ((ab p).of_le (by simp));refine⟨h.1,h.2.trans ?_⟩
  have h0:am p (ae p)=0:=ar p (by dsimp[ae];linarith[j p])
  have h1:am p (qv p.1)=1:=ap p (by linarith[j p]);rw[h0,h1];ring
 have aH:∀k:Fin qD,(∫ z in Ap (k,false),uX (Y (k,false)) (aa (k,false)) z)+
  (∫ z in Ap (k,true),uX (Y (k,true)) (aa (k,true)) z)=0:=fun k=>by
  rw[(a5 (k,false)).2,(a5 (k,true)).2];set m:O:=qv k;have ct:0<m:=ac (k,false)
  let φ:O→O:= if k.1=0 then fun i=> -i else fun i=>pi-i
  have b2:∀i:O,∀ᶠ s in nhds m,U (qc k+⟨s*cos i,s*sin i⟩)=
   U (qf k+⟨(m^2/s)*cos (φ i),(m^2/s)*sin (φ i)⟩):=fun i=>by
   have er:q3 k<m:=(qn k).2.1;have es:m<1/2:=(qn k).2.2;filter_upwards[Ioo_mem_nhds er es]with s hs
   have dR:0<s:=yQ (qn k).1 hs.1;let w:Z:=qc k+⟨s*cos i,s*sin i⟩
   have dZ:‖w-qc k‖=s:=by
    rw[show w-qc k=⟨s*cos i,s*sin i⟩from zV _ _,←eM (norm_nonneg _),←xC,gE];dsimp
    rw[show(s*cos i)*(s*cos i)+(s*sin i)*(s*sin i)=s^2 by linear_combination s^2*eK i,eM dR.le]
   have eu:w∈vC k:=⟨by
    change q3 k<‖w-qc k‖;rw[dZ];exact hs.1,
    by change‖w-qc k‖<1/2;rw[dZ];exact hs.2⟩
   rw[←ck k w eu];congr 1;have ev:=eK i
   have dO:(⟨s*cos i,s*sin i⟩:Z)≠0:=fun h=>by
    have:‖w-qc k‖=0:=(by rw[show w-qc k=_ from zV _ _,h,gC]);linarith
   have d0:(⟨s*cos i,s*sin i⟩:Z)⁻¹=⟨cos i/s, -(sin i/s)⟩:=by
    apply inv_eq_of_mul_eq_one_right;have ew:s≠0:=wS dR;apply xW
    · change s*cos i*(cos i/s)-s*sin i* -(sin i/s)=1
      have h1:s*cos i*(cos i/s)-s*sin i* -(sin i/s)=
       cos i^2+sin i^2:=by field_simp[ew];first | rfl | linear_combination
      rw[h1,ev]
    · change s*cos i* -(sin i/s)+s*sin i*(cos i/s)=0;ring
   dsimp[ql,w];rw[zV,xG,d0];congr 1;by_cases bb:k.1=0
   · have hC:uD k=((m^2:O):Z):=by simp[uD,bb,m,qv,oH]
     simp only[φ,bb,↓reduceIte,cos_neg,sin_neg,hC];apply xW<;>(simp[pow_two];try linear_combination)
   · have hC:uD k= -((m^2:O):Z):=by simp[uD,bb,m,qv,k5]
     simp only[φ,bb,↓reduceIte,cos_pi_sub,sin_pi_sub,hC]
     apply xW<;>(simp[pow_two];try linear_combination)
  have bv:∀i:O,aw (k,true) i= -aw (k,false) (φ i):=fun i=>by
   dsimp[aw,qO];rw[EventuallyEq.deriv_eq (b2 i)]
   let g:O→O:=fun s=>U (qf k+⟨s*cos (φ i),s*sin (φ i)⟩)
   have ez:qf k+⟨m*cos (φ i),m*sin (φ i)⟩∈qg:=qm k (by
     have hn:‖(⟨m*cos (φ i),m*sin (φ i)⟩:Z)‖=m:=by
      rw[←eM (norm_nonneg _),←xC,gE];dsimp
      rw[show m*cos (φ i)*(m*cos (φ i))+m*sin (φ i)*(m*sin (φ i))=m^2 by
       linear_combination m^2*eK (φ i),eM ct.le]
     change q3 k<‖_-qf k‖∧‖_-qf k‖<1/2;rw[zV,hn]
     exact⟨(qn k).2.1,(qn k).2.2⟩)
   have cu:∀s:O,HasDerivAt (fun t:O=>qf k+⟨t*cos (φ i),t*sin (φ i)⟩)
    ⟨cos (φ i),sin (φ i)⟩ s:=fun s=>by
    have c0:(fun t:O=>qf k+⟨t*cos (φ i),t*sin (φ i)⟩)=fun t:O=>qf k+(t:Z)*⟨cos (φ i),sin (φ i)⟩:=by
     funext t;apply xW<;>simp
    rw[c0];have h1:HasDerivAt (fun t:O=>(t:Z)) (1:Z) s:=by simpa using(dT s).ofReal_comp
    simpa using(h1.mul_const (⟨cos (φ i),sin (φ i)⟩:Z)).const_add (qf k)
   have d1:tL g m:=by
    have eE:tL U (qf k+⟨m*cos (φ i),m*sin (φ i)⟩):=
     (aq.contDiffAt (qr.mem_nhds ez)).differentiableAt (by norm_num)
    exact(eE.hasFDerivAt.comp_hasDerivAt m (cu m)).differentiableAt
   have cv:HasDerivAt (fun s:O=>m^2/s) (-1) m:=by
    have h0:=(hasDerivAt_inv (wS ct)).const_mul (m^2)
    refine(h0.congr_of_eventuallyEq (tK fun s=>(xG (m^2) s).symm)).congr_deriv ?_
    field_simp[ne_of_gt ct]
   have de:m^2/m=m:=by field_simp[ne_of_gt ct]
   have df:=HasDerivAt.comp m (by rw[de];exact d1.hasDerivAt) cv
   change deriv (g ∘ fun s=>m^2/s) m= -deriv g m;rw[df.deriv];ring
  have d2:Function.Periodic (aw (k,false)) (2*pi):=fun i=>by
   simp[aw,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have a6:(∫ i in (-pi)..Real.pi,aw (k,true) i)= -(∫ i in (-pi)..Real.pi,aw (k,false) i):=by
   simp_rw[bv,intervalIntegral.integral_neg,neg_inj];by_cases bb:k.1=0
   · simp only[φ,bb,↓reduceIte];simp[integral_comp_neg]
   · simp only[φ,bb,↓reduceIte];rw[integral_comp_sub_left (aw (k,false)) pi]
     have hp:=d2.intervalIntegral_add_eq 0 (-pi);have e1:pi - -pi=0+2*pi:=by ring
     have e2: -pi+2*pi=pi:=(by ring);rw[cH,e1,zero_add];rw[zero_add,e2]at hp;exact hp
  rw[a6];ring
 let H:O→aB:=fun R=>{z:Z| |z.re| <R∧ |z.im| <R}
 have az:∀R:O,sB (H R):=fun R=>(yJ (aR.comp continuous_re) zM).inter (yJ (aR.comp continuous_im) zM)
 have cd:∀R:O,ad≤R→ |(∫ z in vE∩H R,um U z)| ≤8*D/R:=fun R hR=>by
  have a7:0<R:=zR bZ (yP aj hR)
  have cw:∀p:qU,Ap p⊆H R:=fun p z hz=>by
   have hn:‖z‖<R:=by
    have ht:=yV (z-qO p) (qO p);rw[sub_add_cancel]at ht;have h1:=b9 p;have h2:=(e p).2
    have h3:bN+2≤R:=yP (yO _ _) hR;have ff:‖z-qO p‖<ae p:=hz.2;linarith
   exact⟨zS (gI z) hn,zS (gH z) hn⟩
  let d3:aB:=⋃ p:qU,
   (aF (qO p) (qv p.1)∪aF (qO p) (ae p))
  have bw:wI d3=0:=MeasureTheory.measure_iUnion_null fun p=>measure_union_null
    (addHaar_sphere_of_ne_zero wI (qO p) (wS (ac p)))
    (addHaar_sphere_of_ne_zero wI (qO p) (wS (yQ (ac p) (e p).1)))
  have cx:∀z∈H R,z∉d3→indicator vE (um U) z=uX l o z+∑ p:qU,indicator (Ap p) (uX (Y p) (aa p)) z:=by
   intro z _ cy
   have bo:∀p:qU,‖z-qO p‖≠qv p.1∧‖z-qO p‖≠ae p:=fun p=>
    ⟨fun h=>cy (mem_iUnion.mpr ⟨p,inl (by simpa[dist_eq_norm]using h)⟩),
     fun h=>cy (mem_iUnion.mpr ⟨p,inr (by simpa[dist_eq_norm]using h)⟩)⟩
   by_cases dg:∃p:qU,‖z-qO p‖<qv p.1
   · rcases dg with⟨p,hp⟩
     have d4:z∉vE:=fun h=>by
      obtain⟨k,b⟩:=p;have hk:qv k≤‖z-qf k‖∧qv k<‖z-qc k‖:=h k
      cases b<;>dsimp[qO]at hp<;>linarith[hk.1,hk.2]
     have d5:∀q:qU,z∉Ap q:=fun q hq=>by
      by_cases b3:q=p
      · subst b3;linarith[hq.1]
      · have:=qi (Ne.symm b3) (yQ hp (qn p.1).2.2);linarith[yQ hq.2 (e q).2]
     have d6:l=ᶠ[nhds z] 0∧o=ᶠ[nhds z] 0:=by
      have ho:=(yJ (zN.sub zM).norm zM).mem_nhds hp
      have d7:∀w:Z,‖w-qO p‖<qv p.1→ψ w=0:=fun w fg=>
       oM p (by
        change 1-am p ‖w-qO p‖=0
        rw[ap p (by linarith[j p]),cH])
      exact⟨mem_of_superset ho fun w hw=>by
       dsimp[l];split_ifs<;>simp[d7 w hw],
       mem_of_superset ho fun w hw=>by dsimp[o];split_ifs<;>simp[d7 w hw]⟩
     have d8:uX l o z=0:=by
      unfold uX
      have hx:(fun x:O=>l ⟨x,z.im⟩)=ᶠ[nhds z.re] 0:=by
       obtain⟨η,af,hb⟩:=sD.mp d6.1
       exact sD.mpr ⟨η,af,fun x hx=>hb (by
        rw[yK,show(⟨x,z.im⟩:Z)-z=((x-z.re:O):Z)by apply Complex.ext<;>simp,wJ]
        simpa[dist_eq]using hx)⟩
      have hy:(fun y:O=>o ⟨z.re,y⟩)=ᶠ[nhds z.im] 0:=by
       obtain⟨η,af,hb⟩:=sD.mp d6.2
       exact sD.mpr ⟨η,af,fun y hy=>hb (by
        rw[yK,show(⟨z.re,y⟩:Z)-z=I*((y-z.im:O):Z)by apply Complex.ext<;>simp,sE,norm_I,cA,wJ]
        simpa[dist_eq]using hy)⟩
      rw[hx.deriv_eq,hy.deriv_eq];simp
     rw[gR d4,d8,sum_eq_zero fun q _=>gR (d5 q) (uX (Y q) (aa q)),cG]
   · push Not at dg;have ce:∀p:qU,qv p.1<‖z-qO p‖:=fun p=>lt_of_le_of_ne (dg p) (bo p).1.symm
     have cR:z∈vE:=(fun k=>⟨(ce (k,false)).le,ce (k,true)⟩);have dh:z∈qg:=ao (av cR);rw[gQ cR]
     by_cases hA:∃p:qU,z∈Ap p
     · rcases hA with⟨p,hp⟩
       rw[sum_eq_single p (fun q _ b3=>gR (fun hq=>eO.mp (b1 b3) hq hp) (uX (Y q) (aa q)))
        (fun h=>elim (h (dD p))),gQ hp]
       have di:∀ᶠ w in nhds z,l w+Y p w=jr U w∧o w+aa p w=js U w:=by
        filter_upwards[(ay p).mem_nhds hp]with w hw;have cf:w∈qg:=ao (av (bm p hw))
        have cS:ψ w=1-am p ‖w-qO p‖:=kz p fun q b3=>by
          have e6:=qi b3.symm (yQ hw.2 (e p).2);change 1-am q ‖w-qO q‖=1
          rw[ar q (by
           have h1:=(e q).2;have h2:=j q;have h3:‖w-qO p‖<1/2:=lt_trans hw.2 (e p).2
           have h4:=(qn q.1).2.2
           dsimp[ae]at h1 ⊢;linarith),
           gF]
        refine⟨?_,?_⟩
        · dsimp[l,Y];rw[if_pos cf,cS];ring
        · dsimp[o,aa];rw[if_pos cf,cS];ring
       have d9:=(uQ (an.1.differentiable bY z)).differentiableAt.hasDerivAt
       have ea:=(uR (an.2.differentiable bY z)).differentiableAt.hasDerivAt
       have cg:z-qO p≠0:=fun h=>by have:=hp.1;rw[h,gC]at this;linarith[ac p]
       have dj:tL (Y p) z:=((((ab p).contDiffAt.of_le (yZ)).comp z
         (uw (n:=1) cg)).differentiableAt bY).mul
         ((aJ.1.contDiffAt (qr.mem_nhds dh)).differentiableAt bY)
       have dk:tL (aa p) z:=((((ab p).contDiffAt.of_le (yZ)).comp z
         (uw (n:=1) cg)).differentiableAt bY).mul
         ((aJ.2.contDiffAt (qr.mem_nhds dh)).differentiableAt bY)
       have eb:=(uQ dj).differentiableAt.hasDerivAt;have ed:=(uR dk).differentiableAt.hasDerivAt
       obtain⟨η,af,hb⟩:=sD.mp di
       have hx:=((d9.add eb).congr_of_eventuallyEq (sD.mpr ⟨η,af,fun x hx=>(hb (by
         rw[yK,show(⟨x,z.im⟩:Z)-z=((x-z.re:O):Z)by apply Complex.ext<;>simp,wJ]
         simpa[dist_eq]using hx)).1.symm⟩)).deriv
       have hy:=((ea.add ed).congr_of_eventuallyEq (sD.mpr ⟨η,af,fun y hy=>(hb (by
         rw[yK,show(⟨z.re,y⟩:Z)-z=I*((y-z.im:O):Z)by apply Complex.ext<;>simp,sE,norm_I,cA,wJ]
         simpa[dist_eq]using hy)).2.symm⟩)).deriv
       dsimp only[um,uX,jr,js]at hx hy ⊢;linarith
     · push Not at hA;rw[sum_eq_zero fun p _=>gR (hA p) (uX (Y p) (aa p)),cG]
       have b4:∀p:qU,ae p<‖z-qO p‖:=fun p=>
        lt_of_le_of_ne (not_lt.mp fun h=>hA p ⟨ce p,h⟩) (bo p).2.symm
       have hO:sB (⋂ p:qU,{w:Z|ae p<‖w-qO p‖}):= isOpen_iInter_of_finite fun p=>
         yJ zM (zN.sub zM).norm
       have a0:∀ᶠ w in nhds z,l w=jr U w∧o w=js U w:=by
        filter_upwards[qr.mem_nhds dh,hO.mem_nhds (Set.mem_iInter.mpr b4)]with w cf eS
        have cZ:ψ w=1:=Finset.prod_eq_one fun p _=>by
         have hp:=Set.mem_iInter.mp eS p;dsimp[J];rw[ar p (by dsimp[ae]at hp;linarith[j p]),gF]
        exact⟨by
         dsimp[l];rw[if_pos cf,cZ,cA],
         by dsimp[o];rw[if_pos cf,cZ,cA]⟩
       obtain⟨η,af,hb⟩:=sD.mp a0
       have hx:(fun x:O=>l ⟨x,z.im⟩)=ᶠ[nhds z.re] fun x=>jr U ⟨x,z.im⟩:=
        sD.mpr ⟨η,af,fun x hx=>(hb (by
         rw[yK,show(⟨x,z.im⟩:Z)-z=((x-z.re:O):Z)by apply Complex.ext<;>simp,wJ]
         simpa[dist_eq]using hx)).1⟩
       have hy:(fun y:O=>o ⟨z.re,y⟩)=ᶠ[nhds z.im] fun y=>js U ⟨z.re,y⟩:=
        sD.mpr ⟨η,af,fun y hy=>(hb (by
         rw[yK,show(⟨z.re,y⟩:Z)-z=I*((y-z.im:O):Z)by apply Complex.ext<;>simp,sE,norm_I,cA,wJ]
         simpa[dist_eq]using hy)).2⟩
       change deriv (fun x=>jr U ⟨x,z.im⟩) z.re+deriv (fun y=>js U ⟨z.re,y⟩) z.im=uX l o z
       dsimp only[uX];rw[←hx.deriv_eq,←hy.deriv_eq]
  have cz:tB (uX l o) (H R):=by
   have hc:Continuous (uX l o):=by
    have h1:=(apply O O (1:Z)).continuous.comp (an.1.continuous_fderiv bY)
    have h2:=(apply O O I).continuous.comp (an.2.continuous_fderiv bY)
    refine(h1.add h2).congr fun z=> ?_
    have hx:=(uQ (an.1.differentiable bY z)).deriv;have hy:=(uR (an.2.differentiable bY z)).deriv
    dsimp only[uX];rw[hx,hy];rfl
   exact(hc.continuousOn.integrableOn_compact (zL (0:Z) (2*R))).mono_set fun z hz=>by
     rw[eA,wM];have em:‖z‖^2=z.re^2+z.im^2:=by rw[←xC,gE];ring
     have h1:z.re^2<R^2:=sq_lt_sq.mpr (by rw[wK a7];exact hz.1)
     have h2:z.im^2<R^2:=sq_lt_sq.mpr (by rw[wK a7];exact hz.2);nlinarith[zO z]
  have bz:∀p:qU,tB (indicator (Ap p) (uX (Y p) (aa p))) (H R) wI:=fun p=>
   (MeasureTheory.integrable_indicator_iff (ay p).measurableSet).mpr (a5 p).1 |>.integrableOn
  have eT:indicator vE (um U)=ᵐ[volume.restrict (H R)]
   fun z=>uX l o z+∑ p:qU,indicator (Ap p) (uX (Y p) (aa p)) z:=by
   refine(ae_restrict_iff' (az R).measurableSet).mpr ?_
   filter_upwards[compl_mem_ae_iff.mpr bw]with z cy eU;exact cx z eU cy
  have a6:(∫ z in vE∩H R,um U z)=∫ z in H R,uX l o z:=by
   rw[inter_comm,←setIntegral_indicator ax,integral_congr_ae eT,
    integral_add cz (MeasureTheory.integrable_finsetSum _ fun p _=>bz p),
    MeasureTheory.integral_finsetSum _ fun p _=>bz p]
   have dl:(∑ p:qU,∫ z in H R,indicator (Ap p) (uX (Y p) (aa p)) z)=0:=by
    have dm:∀p:qU,(∫ z in H R,indicator (Ap p) (uX (Y p) (aa p)) z)=
     ∫ z in Ap p,uX (Y p) (aa p) z:=fun p=>by
     rw[setIntegral_indicator (ay p).measurableSet,inter_eq_right.mpr (cw p)]
    simp_rw[dm];rw[sum_prod_type];exact sum_eq_zero fun k _=>by rw[sum_bool,add_comm];exact aH k
   rw[dl,cG]
  rw[a6,kv a7 an.1 an.2]
  have bh:∀z:Z,R≤‖z‖→ |l z| ≤D/R^2∧ |o z| ≤D/R^2:=fun z hz=>by
   have bA: |ψ z| ≤1:=by
    have dn:∀p:qU,0≤J p z∧J p z≤1:=fun p=>by
     dsimp[J,am];ring_nf;exact⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
    rw[wL (Finset.prod_nonneg fun p _=>(dn p).1)]
    exact Finset.prod_le_one (fun p _=>(dn p).1) fun p _=>(dn p).2
   have ee:=a3 z (yP hR hz)
   have ef:D/‖z‖^2≤D/R^2:=div_le_div_of_nonneg_left bB (wP a7) (gP a7.le hz 2);refine⟨?_,?_⟩
   · dsimp[l];split_ifs
     · rw[abs_mul];exact yP (mul_le_of_le_one_left (gK _) bA) (yP ee.1 ef)
     · rw[abs_zero];positivity
   · dsimp[o];split_ifs
     · rw[abs_mul];exact yP (mul_le_of_le_one_left (gK _) bA) (yP ee.2.1 ef)
     · rw[abs_zero];positivity
  have fi: |∫ y in (-R)..R,(l ⟨R,y⟩-l ⟨-R,y⟩)| ≤4*D/R:=by
   have h0:=norm_integral_le_of_norm_le_const (a:= -R) (b:=R)
    (C:=2*(D/R^2)) (f:=fun y=>l ⟨R,y⟩-l ⟨-R,y⟩) fun y _=>by
     rw[cV];have n1:R≤‖(⟨R,y⟩:Z)‖:=by simpa[abs_of_pos a7]using gI (⟨R,y⟩:Z)
     have n2:R≤‖(⟨-R,y⟩:Z)‖:=by simpa[abs_of_pos a7]using gI (⟨-R,y⟩:Z)
     exact yP (abs_sub _ _) (by linarith[(bh _ n1).1,(bh _ n2).1])
   rw[cV,show R - -R=2*R by ring,wK (show(0:O)<2*R by linarith)]at h0
   exact yP h0 (le_of_eq (by have dp:R≠0:=wS a7;field_simp[dp];first | rfl | linear_combination))
  have fj: |∫ x in (-R)..R,(o ⟨x,R⟩-o ⟨x, -R⟩)| ≤4*D/R:=by
   have h0:=norm_integral_le_of_norm_le_const (a:= -R) (b:=R)
    (C:=2*(D/R^2)) (f:=fun x=>o ⟨x,R⟩-o ⟨x, -R⟩) fun x _=>by
     rw[cV];have n1:R≤‖(⟨x,R⟩:Z)‖:=by simpa[abs_of_pos a7]using gH (⟨x,R⟩:Z)
     have n2:R≤‖(⟨x, -R⟩:Z)‖:=by simpa[abs_of_pos a7]using gH (⟨x, -R⟩:Z)
     exact yP (abs_sub _ _) (by linarith[(bh _ n1).2,(bh _ n2).2])
   rw[cV,show R - -R=2*R by ring,wK (show(0:O)<2*R by linarith)]at h0
   exact yP h0 (le_of_eq (by have dp:R≠0:=wS a7;field_simp[dp];first | rfl | linear_combination))
  exact yP (abs_add_le _ _) (by linarith[show 4*D/R+4*D/R=8*D/R by ring])
 have dq:Tendsto (fun n:ℕ=>∫ z in vE,indicator (H (ad+(n:O))) (um U) z)
  atTop (nhds (∫ z in vE,um U z)):=
  MeasureTheory.tendsto_integral_of_dominated_convergence (fun z=>‖um U z‖)
   (fun n=>(a4.aestronglyMeasurable.indicator (az _).measurableSet))
   a4.norm
   (fun n=>tK fun z=>norm_indicator_le_norm_self _ _)
   (tK fun z=>tendsto_const_nhds.congr' (by
    obtain⟨N,hN⟩:=exists_nat_gt (max |z.re| |z.im|);filter_upwards[Ici_mem_atTop N]with n hn
    have fk:(N:O)≤(n:O):=by exact_mod_cast hn
    have eg:z∈H (ad+(n:O)):=⟨by
      linarith[yN |z.re| |z.im|,aj],
      by linarith[yO |z.re| |z.im|,aj]⟩
    exact(gQ eg _).symm))
 have dr:Tendsto (fun n:ℕ=>∫ z in vE,indicator (H (ad+(n:O))) (um U) z) atTop (nhds 0):=
  squeeze_zero_norm (fun n=>by
   rw[cV,setIntegral_indicator (az _).measurableSet]
   exact cd (ad+(n:O)) (by linarith[cast_nonneg (α:=O) n]))
   (tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_left _ ad tendsto_natCast_atTop_atTop))
 exact tendsto_nhds_unique dq dr
private def uS(r:O):O:=1-smoothTransition ((r-5*qs)/(1/5-5*qs))
private lemma pZ:ContDiff O aD uS:=contDiff_const.sub (smoothTransition.contDiff.comp
  ((contDiff_id.sub contDiff_const).div_const _))
private lemma o0{r:O}(e:r≤5*qs):uS r=1:=by
 have d:0<1/5-5*qs:=(by unfold qs;norm_num);unfold uS
 rw[smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) d.le),
  gF]
private lemma o1{r:O}(e:(1/5:O)≤r):uS r=0:=by
 have d:0<1/5-5*qs:=(by unfold qs;norm_num);unfold uS
 rw[smoothTransition.one_of_one_le ((one_le_div d).mpr (by linarith)),cH]
private lemma kO{E0 ρ0:Z→O}{M:O}(_hM:1≤M)(ai:tA E0 (vC qb))(ar:∀w∈vC qb,0≤E0 w)(Y:zD 2 ρ0 (vC qb))
 (ah:∀w∈vC qb,|ρ0 w| ≤log M)
 (ap:∀w∈vC qb, -E0 w≤um ρ0 w):
 let e:=qc qb;let f0:Z→O:=(fun w=>uS ‖w-e‖*ρ0 w);let A:aB:={w:Z|4*qs<‖w-e‖∧‖w-e‖<1/4}
 tB (fun w=>E0 w+um f0 w) A∧
 -4*pi*log M/log (1/(16*qs))≤∫ w in A,(E0 w+um f0 w):=by
 intro e f0 A;have j:sB (vC qb):=(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
 have i:{w:Z|4*qs≤‖w-e‖∧‖w-e‖≤1/4}⊆vC qb:=fun w hw=>by
   exact⟨by
    simp only[qx,q3,show qb.1=0 from rfl,↓reduceIte];linarith[qP,hw.1],
    by simp only[qx,pn];linarith[hw.2]⟩
 have au:zD 2 f0 (vC qb):=fun w hw=>by
  have a7:w-e≠0:=fun h=>by have h0:q3 qb<‖w-e‖:=hw.1;rw[h,gC]at h0;linarith[(qn qb).1]
  have a8:zE 2 (fun u:Z=>uS ‖u-e‖) w:=((pZ.of_le (yZ)).contDiffAt.comp w (uw (n:=2) a7))
  exact(a8.mul (Y.contDiffAt (j.mem_nhds hw))).contDiffWithinAt
 have ae:0<4*qs:=(by linarith[qP]);have ag:4*qs<1/4:=by unfold qs;norm_num
 have o:tB E0 A:=by
  have hK:IsCompact {w:Z|4*qs≤‖w-e‖∧‖w-e‖≤1/4}:=(zL e (1/4)).of_isClosed_subset
    ((isClosed_le zM (zN.sub zM).norm).inter (isClosed_le (zN.sub zM).norm zM))
    fun w hw=>by rw[eA,yK];exact hw.2
  exact((ai.mono i).integrableOn_compact hK).mono_set fun w hw=>⟨hw.1.le,hw.2.le⟩
 have aa:∀g:Z→O,uX (fun w=>(1:O)*jr g w) (fun w=>(1:O)*js g w)=um g:=by
  intro g;funext w;simp[uX,jr,js,um]
 have y:=uu e ae ag j i au (contDiff_const (c:=(1:O)));simp only[aa,mul_one]at y
 refine⟨o.add y.1,?_⟩;rw[integral_add o y.1,y.2];let P:O→O→Z:=fun r d=>e+⟨r*cos d,r*sin d⟩
 have aj:∀{r:O} (d:O),0<r→‖P r d-e‖=r:=fun{r} d hrp=>by
  rw[show P r d-e=⟨r*cos d,r*sin d⟩from zV _ _,←eM (norm_nonneg _),←xC,gE];dsimp
  rw[show r*cos d*(r*cos d)+r*sin d*(r*sin d)=r^2 by linear_combination r^2*eK d,eM hrp.le]
 have aA:∀d:O,deriv (fun s=>f0 (P s d)) (1/4)=0:=fun d=>by
  have aw:(fun s=>f0 (P s d))=ᶠ[nhds (1/4)] fun _=>(0:O):=by
   filter_upwards[Ioi_mem_nhds (by norm_num:(1/5:O)<1/4)]with s hs;have a9:(1/5:O)<s:=hs
   dsimp[f0];rw[aj d (by linarith),o1 a9.le,zero_mul]
  rw[aw.deriv_eq,deriv_const]
 have av:∀d:O,deriv (fun s=>f0 (P s d)) (4*qs)=deriv (fun s=>ρ0 (P s d)) (4*qs):=fun d=>by
  have aw:(fun s=>f0 (P s d))=ᶠ[nhds (4*qs)] fun s=>ρ0 (P s d):=by
   filter_upwards[Ioo_mem_nhds (by linarith[qP]:3*qs<4*qs)
    (by linarith[qP]:4*qs<5*qs)]with s hs
   dsimp[f0];rw[aj d (by linarith[qP,hs.1]),o0 hs.2.le,cA]
  exact aw.deriv_eq
 have ba:(∫ d in (-pi)..Real.pi,deriv (fun s=>f0 (P s d)) (1/4))=0:=by
  simp_rw[aA];exact intervalIntegral.integral_zero
 have bb:(∫ d in (-pi)..Real.pi,deriv (fun s=>f0 (P s d)) (4*qs))=
  ∫ d in (-pi)..Real.pi,deriv (fun s=>ρ0 (P s d)) (4*qs):=
  integral_congr fun d _=>av d
 rw[ba,bb,mul_zero,zero_sub]
 set J:O:=(∫ w in A,E0 w)+ -(4*qs*∫ d in (-pi)..Real.pi,deriv (fun s=>ρ0 (P s d)) (4*qs))
 let l:O→O→O:=fun s d=>deriv (fun t=>ρ0 (P t d)) s
 have ax:∀s∈Ioo (4*qs) (1/4), -(∫ d in (-pi)..Real.pi,l s d)≤J*s⁻¹:=fun s hs=>by
  have bc:0<s:=yQ ae hs.1;let As:aB:={w:Z|4*qs<‖w-e‖∧‖w-e‖<s}
  have af:As⊆A:=fun w hw=>⟨hw.1,yQ hw.2 hs.2⟩
  have ak:tC As:=((yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)).measurableSet
  have ab:=uu e ae hs.1 j (fun w hw=> i ⟨hw.1,yP hw.2 hs.2.le⟩) Y (contDiff_const (c:=(1:O)))
  simp only[aa,mul_one]at ab
  have bh: -(∫ w in As,E0 w)≤∫ w in As,um ρ0 w:=by
   rw[←integral_neg]
   exact setIntegral_mono_on (o.mono_set af).neg ab.1 ak
    fun w hw=>ap w (i ⟨hw.1.le,(yQ hw.2 hs.2).le⟩)
  have bi:(∫ w in As,E0 w)≤∫ w in A,E0 w:=MeasureTheory.setIntegral_mono_set o
    (MeasureTheory.ae_restrict_of_forall_mem (((yJ zM (zN.sub zM).norm).inter
      (yJ (zN.sub zM).norm zM)).measurableSet)
     fun w hw=>ar w (i ⟨hw.1.le,hw.2.le⟩))
    (tK af)
  have bd: -(s*∫ d in (-pi)..Real.pi,l s d)≤J:=by dsimp[J,l];linarith[ab.2]
  rw[←xG,le_div_iff₀ bc];linarith
 let Q:Set (O×O):=Icc (4*qs) (1/4) ×ˢ Icc (-pi) pi
 have aJ:Continuous (fun q:O×O=>P q.1 q.2):=zM.add (equivRealProdCLM.symm.continuous.comp
   ((aO.mul (continuous_cos.comp aP)).prodMk (aO.mul (continuous_sin.comp aP))))
 have D:∀s∈Icc (4*qs) (1/4),∀d:O,HasDerivAt (fun t=>ρ0 (P t d))
   (sA O ρ0 (P s d) ⟨cos d,sin d⟩) s:=fun s hs d=>by
  have aU:P s d∈vC qb:= i (by
   change 4*qs≤‖P s d-e‖∧‖P s d-e‖≤1/4
   rw[aj d (lt_of_lt_of_le ae hs.1)];exact hs)
  have hd:=((Y.contDiffAt (j.mem_nhds aU)).differentiableAt (by norm_num)).hasFDerivAt
  have aV:HasDerivAt (fun t=>P t d) ⟨cos d,sin d⟩ s:=by
   have:(fun t=>P t d)=fun t:O=>e+(t:Z)*⟨cos d,sin d⟩:=by funext t;apply xW<;>simp[P]
   rw[this];simpa using(aI.hasDerivAt.mul_const _).const_add e
  exact hd.comp_hasDerivAt s aV
 have H:tA (fun q:O×O=>l q.1 q.2) Q:=by
  have hD:=Y.continuousOn_fderiv_of_isOpen j (by norm_num)
  have a0:= isBoundedBilinearMap_apply (𝕜:=O) (E:=Z) (F:=O)
  have be:Continuous (fun d:O=>(⟨cos d,sin d⟩:Z)):=equivRealProdCLM.symm.continuous.comp
    (continuous_cos.prodMk continuous_sin)
  refine(a0.continuous.comp_continuousOn ((hD.comp aJ.continuousOn fun q hq=> i (by
    change 4*qs≤_∧_≤_
    rw[aj q.2 (lt_of_lt_of_le ae hq.1.1)];exact hq.1)).prodMk
    (be.comp aP).continuousOn)).congr fun q hq=>
   (D q.1 hq.1 q.2).deriv
 let Qo:Set (O×O):=Ioo (4*qs) (1/4) ×ˢ Ioo (-pi) pi
 have aq:tB (fun q:O×O=>l q.1 q.2) Qo:=(H.integrableOn_compact (aN.prod aN)).mono_set
   (Set.prod_mono eZ eZ)
 have hm:(wI:Measure (O×O)).restrict Qo=(wI.restrict (Ioo (4*qs) (1/4))).prod
   (wI.restrict (Ioo (-pi) pi)):=
  (Measure.prod_restrict _ _).symm
 have a2:(∫ s in Ioo (4*qs) (1/4),∫ d in (-pi)..Real.pi,l s d)=
  ∫ d in Ioo (-pi) pi,(ρ0 (P (1/4) d) - ρ0 (P (4*qs) d)):=by
  have hl:(∫ s in Ioo (4*qs) (1/4),∫ d in (-pi)..Real.pi,l s d)=∫ q in Qo,l q.1 q.2:=by
   rw[hm,integral_prod _ (by rwa[←hm])];refine xQ aK fun s _=> ?_
   rw[gB (by linarith[pi_pos]),
    gA]
  rw[hl,hm,integral_prod_symm _ (by rwa[←hm])];refine xQ aK fun d a3=> ?_
  rw[←gA,←gB ag.le]
  exact integral_eq_sub_of_hasDerivAt (fun s hs=>by
    rw[eY ag.le]at hs
    exact(D s hs d).congr_deriv (D s hs d).deriv.symm)
   ((H.comp (Continuous.prodMk_left d).continuousOn fun s hs=>by
    rw[eY ag.le]at hs;exact⟨hs,a3.1.le,a3.2.le⟩).intervalIntegrable)
 have al:tB (fun s:O=>J*s⁻¹) (Ioo (4*qs) (1/4)) wI:=((yA.mul (continuousOn_inv₀.mono fun s hs=>
   wS (zR ae hs.1))).integrableOn_compact aN).mono_set
   eZ
 have am:tB (fun s:O=> -(∫ d in (-pi)..Real.pi,l s d)) (Ioo (4*qs) (1/4)) wI:=by
  have h0:Integrable (fun q:O×O=>l q.1 q.2) ((wI.restrict (Ioo (4*qs) (1/4))).prod
    (wI.restrict (Ioo (-pi) pi))):=hm▸aq
  refine(h0.integral_prod_left.congr (tK fun s=> ?_)).neg
  rw[gB (by linarith[pi_pos]),
   gA]
 have bg: -(∫ d in Ioo (-pi) pi,(ρ0 (P (1/4) d) - ρ0 (P (4*qs) d)))≤J*log (1/(16*qs)):=by
  have a4:=setIntegral_mono_on am al aK ax;rw[integral_neg,a2]at a4
  have a5:(∫ s in Ioo (4*qs) (1/4),J*s⁻¹)=J*log (1/(16*qs)):=by
   rw[integral_const_mul,←gA,←gB ag.le,integral_inv_of_pos ae (by norm_num)]
   congr 2;field_simp[ne_of_gt qP];ring
  rwa[a5]at a4
 have az: -4*pi*log M≤ -(∫ d in Ioo (-pi) pi,(ρ0 (P (1/4) d) - ρ0 (P (4*qs) d))):=by
  rw[←gA,←gB (by linarith[pi_pos])]
  have h0:=norm_integral_le_of_norm_le_const (a:= -pi) (b:=pi)
   (C:=2*log M) (f:=fun d=>ρ0 (P (1/4) d) - ρ0 (P (4*qs) d)) fun d _=>by
    rw[cV]
    have m1:P (1/4) d∈vC qb:= i (by
     change _≤_∧_≤_;rw[aj d (by norm_num)];exact⟨ag.le,gX _⟩)
    have m2:P (4*qs) d∈vC qb:= i (by change _≤_∧_≤_;rw[aj d ae];exact⟨gX _,ag.le⟩)
    exact yP (abs_sub _ _) (by linarith[ah _ m1,ah _ m2])
  rw[cV,show pi - -pi=2*pi by
   ring,
   wK (show(0:O)<2*pi by linarith[pi_pos])]at h0
  have h1:(∫ d in (-pi)..Real.pi,(ρ0 (P (1/4) d) - ρ0 (P (4*qs) d)))≤
   2*log M*(2*pi):=yP (le_abs_self _) h0
  linarith
 have an:0<log (1/(16*qs)):=log_pos (by unfold qs;norm_num);rw[div_le_iff₀ an];linarith
private lemma oB{H:Z→O}(hH:tA H {w:Z|4*qs≤‖w-qc qb‖∧‖w-qc qb‖≤uk}):
 (∫ z in {z:Z|uk<‖z-qf qb‖∧‖z-qf qb‖<1/4},(qs^2/‖z-qf qb‖^4)*H (qq qb z))=
 ∫ w in {w:Z|4*qs<‖w-qc qb‖∧‖w-qc qb‖<uk},H w:=by
 have polar_ann:∀(c:Z) {a b:O},0<a→a<b→∀(g:Z→O),(∫ u in {u:Z|a<‖u-c‖∧‖u-c‖<b},g u)=
  ∫ q in Ioo a b×ˢ Ioo (-pi) pi,q.1*g (c+⟨q.1*cos q.2,q.1*sin q.2⟩):=by
  intro c a b ha _ g;let o:aB:={u:Z|a<‖u‖∧‖u‖<b}
  have aj:tC {u:Z|a<‖u-c‖∧‖u-c‖<b}:=((yJ zM (zN.sub zM).norm).inter
    (yJ (zN.sub zM).norm zM)).measurableSet
  have ae:tC o:=((yJ zM aQ).inter (yJ aQ zM)).measurableSet
  have aw:(∫ u in {u:Z|a<‖u-c‖∧‖u-c‖<b},g u)=∫ u in o,g (c+u):=by
   rw[←integral_indicator aj,←MeasureTheory.integral_add_left_eq_self
     (indicator {u:Z|a<‖u-c‖∧‖u-c‖<b} g) c,
    ←integral_indicator ae]
   congr 1;funext u;by_cases hu:u∈o
   · have hc:c+u∈{w:Z|a<‖w-c‖∧‖w-c‖<b}:=(by simpa[o]using hu);rw[gQ hc,gQ hu]
   · have hc:c+u∉{w:Z|a<‖w-c‖∧‖w-c‖<b}:=(by simpa[o]using hu);rw[gR hc,gR hu]
  rw[aw,←integral_indicator ae,←volume_preserving_equiv_real_prod.symm.integral_comp'
    (indicator o fun u=>g (c+u))]
  let G0:O×O→O:=fun q=> indicator o (fun u=>g (c+u)) (equivRealProd.symm q)
  change ∫ q:O×O,G0 q=_;rw[←integral_comp_polarCoord_symm G0]
  have D:tC (Ioo a b×ˢ Ioo (-pi) pi):=aK.prod aK
  have ad:Ioo a b×ˢ Ioo (-pi) pi⊆polarCoord.target:=fun q i=>⟨yQ ha i.1.1,i.2⟩
  have J:(∫ q in Ioo a b×ˢ Ioo (-pi) pi,q.1*G0 ⟨q.1*cos q.2,q.1*sin q.2⟩)=
   ∫ q in polarCoord.target,indicator (Ioo a b×ˢ Ioo (-pi) pi)
    (fun q=>q.1*G0 ⟨q.1*cos q.2,q.1*sin q.2⟩) q:=by
   rw[setIntegral_indicator D,inter_eq_right.mpr ad]
  have ag:(∫ q in Ioo a b×ˢ Ioo (-pi) pi,q.1*G0 ⟨q.1*cos q.2,q.1*sin q.2⟩)=
   ∫ q in Ioo a b×ˢ Ioo (-pi) pi,q.1*g (c+⟨q.1*cos q.2,q.1*sin q.2⟩):=
   xQ D fun q i=>by
    have ay:0<q.1:=yQ ha i.1.1
    have j:‖(⟨q.1*cos q.2,q.1*sin q.2⟩:Z)‖=q.1:=by
     rw[←eM (norm_nonneg _),←xC,gE];dsimp
     rw[show q.1*cos q.2*(q.1*cos q.2)+q.1*sin q.2*(q.1*sin q.2)=q.1^2 by
      linear_combination q.1^2*eK q.2,eM ay.le]
    have az:(⟨q.1*cos q.2,q.1*sin q.2⟩:Z)∈o:=by dsimp[o];rw[j];exact i.1
    change q.1*indicator o (fun u=>g (c+u)) ⟨q.1*cos q.2,q.1*sin q.2⟩=_;rw[gQ az]
  refine Eq.trans (Eq.trans ?_ J.symm) ag
  refine xQ polarCoord.open_target.measurableSet fun q i=>by
   symm
   change indicator (Ioo a b×ˢ Ioo (-pi) pi) (fun q=>q.1*G0 ⟨q.1*cos q.2,q.1*sin q.2⟩) q=
    q.1*G0 (polarCoord.symm q)
   have j:‖(⟨q.1*cos q.2,q.1*sin q.2⟩:Z)‖=q.1:=by
    rw[←eM (norm_nonneg _),←xC,gE];dsimp
    rw[show q.1*cos q.2*(q.1*cos q.2)+q.1*sin q.2*(q.1*sin q.2)=q.1^2 by
     linear_combination q.1^2*eK q.2,eM i.1.le]
   by_cases hm:q∈Ioo a b×ˢ Ioo (-pi) pi
   · rw[gQ hm];dsimp[G0,o]
     have ah:equivRealProd.symm (polarCoord.symm q)=(⟨q.1*cos q.2,q.1*sin q.2⟩:Z):=by
      apply xW<;>simp[polarCoord,equivRealProd]
     change q.1*indicator {u:Z|a<‖u‖∧‖u‖<b} (fun u=>g (c+u)) (equivRealProd.symm (polarCoord.symm
      q))=_
     rw[ah,gQ (by change a<_∧_<b;rw[j];exact hm.1)]
   · rw[gR hm];dsimp[G0,o]
     have ah:equivRealProd.symm (polarCoord.symm q)=(⟨q.1*cos q.2,q.1*sin q.2⟩:Z):=by
      apply xW<;>simp[polarCoord,equivRealProd]
     change 0=q.1*indicator {u:Z|a<‖u‖∧‖u‖<b} (fun u=>g (c+u)) (equivRealProd.symm (polarCoord.symm
      q))
     rw[ah,gR (fun hs=>hm ⟨by change a<_∧_<b at hs;rwa[j]at hs,i.2⟩),mul_zero]
 let d:O→O→Z:=fun s e=>qc qb+⟨s*cos e,s*sin e⟩
 have aA:∀{s:O} (e:O),0<s→‖d s e-qc qb‖=s:=fun{s} e hsp=>by
  rw[show d s e-qc qb=_ from zV _ _,←eM (norm_nonneg _),←xC,gE];dsimp
  rw[show s*cos e*(s*cos e)+s*sin e*(s*sin e)=s^2 by linear_combination s^2*eK e,eM hsp.le]
 have Q:∀{r:O} (e:O),0<r→qq qb (qf qb+⟨r*cos e,r*sin e⟩)=d (qs/r) (-e):=fun{r} e h=>by
  have ak:(⟨r*cos e,r*sin e⟩:Z)⁻¹=⟨cos e/r, -(sin e/r)⟩:=by
   apply inv_eq_of_mul_eq_one_right
   apply xW<;>simp only[mul_re,mul_im,Complex.one_re,Complex.one_im]
   · field_simp[ne_of_gt h];linear_combination eK e
   · field_simp[ne_of_gt h];ring
  dsimp[qq,d];rw[zV,xG,ak];simp only[uD,show qb.1=0 from rfl,↓reduceIte,cos_neg,sin_neg]
  congr 1;apply xW<;>simp<;>first | rfl | linear_combination
 have al:Continuous (fun q:O×O=>d q.1 q.2):=zM.add (equivRealProdCLM.symm.continuous.comp
   ((aO.mul (continuous_cos.comp aP)).prodMk (aO.mul (continuous_sin.comp aP))))
 have Y:tA (fun q:O×O=>q.1*H (d q.1 q.2)) (Icc (4*qs) uk×ˢ Icc (-pi) pi):=
  aO.continuousOn.mul (hH.comp al.continuousOn fun q i=>by
   have am:0<4*qs:=by linarith[qP]
   change 4*qs≤_∧_≤_;rw[aA q.2 (lt_of_lt_of_le am i.1.1)];exact i.1)
 have a0:tB (fun q:O×O=>q.1*H (d q.1 q.2)) (Ioo (4*qs) uk×ˢ Ioo (-pi) pi):=
  (Y.integrableOn_compact (aN.prod aN)).mono_set (Set.prod_mono eZ eZ)
 let fL:O×O→O:=fun q=>(qs/q.1^2)*((qs/q.1)*H (d (qs/q.1) (-q.2)))
 have l:∀r∈Icc uk (1/4),qs/r∈Icc (4*qs) uk:=fun r y=>by
  have h:0<r:=zR u9 y.1
  refine⟨(le_div_iff₀ h).mpr (by nlinarith[qP,y.2]),
   (div_le_iff₀ h).mpr (by rw[←oH];nlinarith[u9,y.1])⟩
 have ai:tA fL (Icc uk (1/4) ×ˢ Icc (-pi) pi):=(yA.div (aO.pow 2).continuousOn fun q i=>
   pow_ne_zero 2 (wS (zR u9 i.1.1))).mul
   (Y.comp ((yA.div aO.continuousOn fun q i=>wS (zR u9 i.1.1)).prodMk aP.neg.continuousOn)
    fun q i=>⟨l q.1 i.1,neg_le_neg i.2.2,neg_le.mp (by simpa using i.2.1)⟩)
 have a1:tB fL (Ioo uk (1/4) ×ˢ Ioo (-pi) pi):=(ai.integrableOn_compact (aN.prod aN)).mono_set
   (Set.prod_mono eZ eZ)
 have aa:(∫ q in Ioo uk (1/4) ×ˢ Ioo (-pi) pi,q.1*((qs^2/‖qf qb+⟨q.1*cos q.2,q.1*sin q.2⟩-qf qb‖^4)*
   H (qq qb (qf qb+⟨q.1*cos q.2,q.1*sin q.2⟩))))=
  ∫ q in Ioo uk (1/4) ×ˢ Ioo (-pi) pi,fL q:=
  xQ (aK.prod aK) fun q i=>by
   have h:0<q.1:=yQ u9 i.1.1
   have j:‖(⟨q.1*cos q.2,q.1*sin q.2⟩:Z)‖=q.1:=by
    rw[←eM (norm_nonneg _),←xC,gE];dsimp
    rw[show q.1*cos q.2*(q.1*cos q.2)+q.1*sin q.2*(q.1*sin q.2)=q.1^2 by
     linear_combination q.1^2*eK q.2,eM h.le]
   rw[zV,j,Q q.2 h];dsimp[fL];field_simp[ne_of_gt h]
 rw[polar_ann (qf qb) u9 (by unfold uk;norm_num:uk<1/4),aa]
 have an:(wI:Measure (O×O)).restrict (Ioo uk (1/4) ×ˢ Ioo (-pi) pi)=
  (wI.restrict (Ioo uk (1/4))).prod (wI.restrict (Ioo (-pi) pi)):=
  (Measure.prod_restrict _ _).symm
 have ao:(wI:Measure (O×O)).restrict (Ioo (4*qs) uk×ˢ Ioo (-pi) pi)=
  (wI.restrict (Ioo (4*qs) uk)).prod (wI.restrict (Ioo (-pi) pi)):=
  (Measure.prod_restrict _ _).symm
 rw[an,integral_prod_symm _ (by rwa[←an]),
  polar_ann (qc qb) (by linarith[qP]:0<4*qs)
   (by unfold uk qs;norm_num:4*qs<uk),
  ao,integral_prod_symm _ (by rwa[←ao])]
 have aH:∀e∈Ioo (-pi) pi,(∫ r in Ioo uk (1/4),fL (r,e))=
  ∫ s in Ioo (4*qs) uk,s*H (d s (-e)):=fun e ap=>by
  rw[←gA,←gB (by unfold uk;norm_num:uk≤1/4),
   ←gA,←gB (by unfold uk qs;norm_num:4*qs≤uk)]
  let aq:O→O:=fun s=>s*H (d s (-e))
  have af:= intervalIntegral.integral_deriv_smul_comp' (a:=uk) (b:=1/4)
   (f:=fun r=>qs/r) (f':=fun r=> -(qs/r^2)) (g:=aq)
   (fun r y=>by
    rw[eY (by unfold uk;norm_num:uk≤1/4)]at y;have h:r≠0:=wS (zR u9 y.1)
    exact(((hasDerivAt_inv h).const_mul qs).congr_of_eventuallyEq
     (tK fun t=>(xG qs t).symm)).congr_deriv
     (by field_simp[h]))
   ((yA.div (aW.pow 2) fun r y=>by
    rw[eY (by unfold uk;norm_num:uk≤1/4)]at y
    exact pow_ne_zero 2 (wS (zR u9 y.1))).neg)
   ((Y.comp (Continuous.prodMk_left (-e)).continuousOn fun s hs=>
    ⟨hs,by linarith[ap.2],by linarith[ap.1]⟩).mono fun s ⟨r,y,hsr⟩=>by
     rw[eY (by unfold uk;norm_num:uk≤1/4)]at y;exact hsr▸l r y)
  have aJ:qs/uk=uk:=by rw[←oH,sq,mul_div_cancel_right₀ _ (ne_of_gt u9)]
  have aU:qs/(1/4)=4*qs:=(by ring);rw[aJ,aU]at af
  have ab: -(∫ r in uk..(1/4),fL (r,e))= -(∫ s in (4*qs)..uk,s*H (d s (-e))):=by
   rw[←integral_symm (4*qs) uk];simpa[smul_eq_mul,neg_mul,fL,aq]using af
  exact neg_inj.mp ab
 rw[setIntegral_congr_fun aK aH,←gA,←gB (by linarith[pi_pos]),
  ←gA,
  ←gB (by linarith[pi_pos])]
 simpa using integral_comp_neg (fun e=>∫ s in Ioo (4*qs) uk,s*H (d s e)) (a:= -pi) (b:=pi)
private def pq:O:=5*(10:O)^(12:ℕ)
private lemma pD:1≤pq:=by unfold pq;norm_num
private lemma kV:0<pq:=zR bZ pD
private lemma kc:log pq/log (1/(16*qs))<5/4:=by
 have e:1<1/(16*qs):=(by unfold qs;norm_num);have d:0<log (1/(16*qs)):=log_pos e;rw[div_lt_iff₀ d]
 have h:pq^4<(1/(16*qs))^5:=(by unfold pq qs;norm_num);have i:=Real.log_lt_log (pow_pos kV 4) h
 simp only[log_pow,Nat.cast_ofNat]at i;linarith
private lemma jn{t:O}(e:t∈dH):wF (p9 t)= -t/qs:=by
 have d:0≤ -t/qs:=sG (by linarith[e.2]) qP.le;unfold p9
 rw[map_mul,Complex.normSq_I,cA,Complex.normSq_ofReal,←sq,sq_sqrt d]
private lemma oC{t:O}(d:t∈dH):1≤wF (p9 t)∧wF (p9 t)≤pq:=by
 rw[jn d]
 refine⟨(one_le_div qP).mpr (by unfold qs;norm_num;linarith[d.2]),
  (div_le_iff₀ qP).mpr (by unfold pq qs;norm_num;linarith[d.1])⟩
private lemma uc{t:O}(e:t∈dH)(k:Fin qD):(qj t k).det=1:=by
 unfold qj;by_cases d:k.1=0
 · simp[d,det_fin_two,inv_mul_cancel₀ (os e)]
 · simp only[d,↓reduceIte];split_ifs<;>simp[u1,uB,det_fin_two]
private lemma qY{t:O}(h:t∈dH)(k:Fin qD):qj t k*qd t k=1∧qd t k*qj t k=1:=by
 have e:=os h;unfold qj qd;by_cases d:k.1=0
 · simp only[d,↓reduceIte]
   constructor<;>(ext a b;fin_cases a<;>fin_cases b<;>simp[mul_apply,sum_univ_two,e])
 · simp only[d,↓reduceIte];split_ifs<;>(constructor<;>(ext a b;fin_cases a<;>fin_cases b<;>
     simp[u1,uB,mul_apply,sum_univ_two]))
private def pd(t:O)(d:t∈dH)(k:Fin qD):
 oi:=
 uP (qj t k) (uc d k)
private lemma kP(t:O)(d:t∈dH)(k:Fin qD):pd t d k∈oF:=uc d k
private lemma kp(t:O){k:Fin qD}(d:k.1≠0)(v:pg):qS ((qd t k).mulVec v)=qS v:=by
 apply uJ;unfold qd;rw[if_neg d];split_ifs
 · refine⟨by
    simp[u1],by
    ext a b;fin_cases a<;>fin_cases b<;>simp[u1,mul_apply,sum_univ_two]⟩
 · refine⟨by
    simp[uB],by
    ext a b;fin_cases a<;>fin_cases b<;>simp[uB,mul_apply,sum_univ_two]⟩
private lemma oG{t:O}(ht:t∈dH){v:pg} (hv:v≠0): |log (qS ((qd t qb).mulVec v)/qS v)| ≤log pq:=by
 have e:0<qS v:=by
  unfold qS;by_cases h0:v 0=0
  · have h1:v 1≠0:=(fun h=>hv (by ext i;fin_cases i<;>assumption));linarith[xA (v 0),xB.mpr h1]
  · linarith[xB.mpr h0,xA (v 1)]
 obtain⟨l,w⟩:=oC ht;have J:0<wF (p9 t):=zR bZ l
 have j:qS ((qd t qb).mulVec v)=wF (p9 t)*wF (v 0)+(wF (p9 t))⁻¹*wF (v 1):=by
  simp[qd,show qb.1=0 from rfl,qS,mulVec,dotProduct,sum_univ_two]
 have y:=xA (v 0);have D:=xA (v 1);have o:(wF (p9 t))⁻¹≤1:= inv_le_one_of_one_le₀ l
 have r:pq⁻¹≤(wF (p9 t))⁻¹:=wO J w
 have Q:qS ((qd t qb).mulVec v)≤pq*qS v:=by rw[j];unfold qS;nlinarith[pD,zG w y,zG o D]
 have H:pq⁻¹*qS v≤qS ((qd t qb).mulVec v):=by
  rw[j];unfold qS;have Y:pq⁻¹≤1:= inv_le_one_of_one_le₀ pD;nlinarith[zG (yP Y l) y,zG r D]
 have d:0<qS ((qd t qb).mulVec v):=zR (mul_pos (rQ.mpr kV) e) H;rw[abs_le];refine⟨?_,?_⟩
 · rw[←log_inv];exact Real.log_le_log (rQ.mpr kV) ((le_div_iff₀ e).mpr H)
 · exact Real.log_le_log (div_pos d e) ((div_le_iff₀ e).mpr Q)
private def qA:aB:={z∈vE| (1/4:O)≤‖z-qf qb‖∧(1/4:O)≤‖z-qc qb‖}
private lemma un:tC qA:=pl.inter ((isClosed_le zM (zN.sub zM).norm).measurableSet.inter
   (isClosed_le zM (zN.sub zM).norm).measurableSet)
private lemma pT{g:Z→O}(hg:tB g vE):(∫ z in vE,g z)=(∫ z in qA,g z)+
  (∫ z in {z:Z|uk<‖z-qf qb‖∧‖z-qf qb‖<1/4},g z)+
  (∫ w in {w:Z|uk<‖w-qc qb‖∧‖w-qc qb‖<1/4},g w):=by
 let d:aB:={z:Z|uk<‖z-qf qb‖∧‖z-qf qb‖<1/4};let e:aB:={w:Z|uk<‖w-qc qb‖∧‖w-qc qb‖<1/4}
 have J:tC d:=((yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)).measurableSet
 have Q:tC e:=((yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)).measurableSet
 have i:d⊆vE:=fun z hz k=>by
  have l:‖z-qO (qb,false)‖<1/2:=yQ hz.2 (by norm_num);by_cases hk:k=qb
  · subst hk;have y:=qi (q:=(qb,true)) (by intro h;cases h) l
    simp only[qx,qv,show qb.1=0 from rfl,↓reduceIte];exact⟨hz.1.le,yQ (by unfold uk;norm_num) y⟩
  · have D:=qi (q:=(k,false)) (fun h=>hk (tG Prod.fst h).symm) l
    have y:=qi (q:=(k,true)) (by intro h;cases h) l;have hm:=q6 k;dsimp[qO]at D y
    exact⟨yP hm (yQ (by norm_num) D).le,zS hm (yQ (by norm_num) y)⟩
 have j:e⊆vE:=fun w hw k=>by
  have l:‖w-qO (qb,true)‖<1/2:=yQ hw.2 (by norm_num);by_cases hk:k=qb
  · subst hk;have D:=qi (q:=(qb,false)) (by intro h;cases h) l
    simp only[qx,qv,show qb.1=0 from rfl,↓reduceIte];exact⟨(yQ (by unfold uk;norm_num) D).le,hw.1⟩
  · have D:=qi (q:=(k,false)) (by intro h;cases h) l
    have y:=qi (q:=(k,true)) (fun h=>hk (tG Prod.fst h).symm) l;have hm:=q6 k;dsimp[qO]at D y
    exact⟨yP hm (yQ (by norm_num) D).le,zS hm (yQ (by norm_num) y)⟩
 have af:Disjoint qA d:=eO.mpr fun z h1 h2=>by linarith[h1.2.1,h2.2]
 have ag:Disjoint qA e:=eO.mpr fun z h1 h2=>by linarith[h1.2.2,h2.2]
 have ah:Disjoint d e:=eO.mpr fun z h1 h2=>by
  have:=qi (p:=(qb,false)) (q:=(qb,true)) (by intro h;cases h)
   (show‖z-qO (qb,false)‖<1/2 by dsimp[qO];linarith[h1.2])
  dsimp[qO]at this;linarith[h2.2]
 have H:qA∪d∪e⊆vE:=union_subset (union_subset (fun _ h=>h.1) i) j
 have o:vE \ (qA∪d∪e)⊆aF (qf qb) uk:=fun z ⟨hzFD,hnot⟩=>by
  rw[eB,yK];have h0:=hzFD qb;simp only[qx,qv,show qb.1=0 from rfl,↓reduceIte]at h0
  by_cases D:‖z-qf qb‖<1/4
  · exact le_antisymm (not_lt.mp fun aj=>hnot (inl (inr ⟨aj,D⟩))) h0.1
  · by_cases y:‖z-qc qb‖<1/4
    · exfalso;exact hnot (inr ⟨h0.2,y⟩)
    · exfalso;exact hnot (inl (inl ⟨hzFD,not_lt.mp D,not_lt.mp y⟩))
 have r:(qA∪d∪e:aB)=ᵐ[volume]
  vE:=by
  have Y:wI (vE \ (qA∪d∪e))=0:=measure_mono_null o (addHaar_sphere_of_ne_zero _ _ (wS u9))
  exact(MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null
   (by rw[Set.sdiff_eq_empty.mpr H]) MeasureTheory.measure_empty,
   Y⟩)
 rw[←setIntegral_congr_set r,setIntegral_union (ag.union_left ah) Q
   (hg.mono_set (union_subset (fun _ h=>h.1) i)) (hg.mono_set j),
  setIntegral_union af J (hg.mono_set fun _ h=>h.1) (hg.mono_set i)]
private lemma kg(t:O)(F:ut qg)(Q:tB F.ey qA)(Y:∀(k:Fin qD),k.1≠0→∀w∈vC k,
  ∃c:Z,c≠0∧F.li (ql k w)=c•(qd t k).mulVec (F.li w)):
 (5:O)≤∫ z in qA,F.ey z:=by
 let d:Fin ud×Bool→O:=fun b=> if b.2 then -(1000*((b.1.1:O)+1)+2)else 1000*((b.1.1:O)+1)
 have aa:∀(b:Fin ud×Bool) (k:Fin qD),qt k=d b∨qt k=d b+2∨∀y:O,d b-1≤y→y≤d b+3→(10:O)< |y-qt k| :=by
  intro⟨m,s⟩ k;by_cases aq:k.1=0
  · right;right;intro y o D;have h0:qt k=0:=(by simp[qt,aq]);rw[h0,gF];have ar:(0:O)≤(m.1:O):=gJ _
    dsimp[d]at o D
    cases s<;>simp only[↓reduceIte,false_eq_true]at o D<;>rw[lt_abs]<;>
     [exact inl (by linarith);exact inr (by linarith)]
  · let km:=(k.1-1)/4;let kr:=(k.1-1) % 4
    have ag:qt k= if kr=0 then 1000*((km:O)+1)else if kr=1 then 1000*((km:O)+1)+2
     else if kr=2 then -(1000*((km:O)+1))
     else -(1000*((km:O)+1)+2):=by
     unfold qt;dsimp only;rw[if_neg aq]
    have bN:(0:O)≤(km:O):=gJ _;have ar:(0:O)≤(m.1:O):=gJ _;by_cases au:km=m.1
    · cases s
      · by_cases a7:kr=0
        · left;simp[ag,a7,au,d]
        · by_cases a8:kr=1
          · right;left;simp[ag,a8,au,d]
          · right;right;intro y o _;simp only[d,false_eq_true,↓reduceIte]at o
            rw[ag,if_neg a7,if_neg a8];split_ifs<;>rw[lt_abs]<;>exact inl (by linarith)
      · by_cases a9:kr=2
        · right;left;have:kr≠0∧kr≠1:=(by omega);simp[ag,a9,au,d]
        · by_cases b2:kr=3
          · left;simp[ag,show kr≠0 by omega,show kr≠1 by omega,a9,au,d]
          · right;right;intro y _ D;have:kr=0∨kr=1:=(by omega);simp only[d,↓reduceIte]at D
            rcases this with hr | hr<;>simp[ag,hr]<;>rw[lt_abs]<;>exact inr (by linarith)
    · right;right;intro y o D
      have bn:(1:O)≤ |(km:O)-(m.1:O)| :=by
       rcases lt_or_gt_of_ne au with h | h
       · have:(km:O)+1≤(m.1:O):=(by exact_mod_cast h);rw[le_abs];right;linarith
       · have:(m.1:O)+1≤(km:O):=(by exact_mod_cast h);rw[le_abs];left;linarith
      dsimp[d]at o D;rw[ag]
      cases s<;>simp only[↓reduceIte,false_eq_true]at o D<;>split_ifs<;>(
        rcases le_abs.mp bn with hd | hd<;>rw[lt_abs]<;>
        (first | (left;linarith) | (right;linarith)))
 have e:∀b:Fin ud×Bool,uV (d b)⊆qg:=fun b z ⟨_,o,D,d1,d2,d3,d4⟩ k=>by
   have hi:=qF k;rcases aa b k with he | he | aw
   · exact⟨by simp only[qf,he];linarith,by simp only[qc,he];linarith⟩
   · exact⟨by simp only[qf,he];linarith,by simp only[qc,he];linarith⟩
   · have hf:=aw z.im (by linarith) (by linarith);have h1:(1/8:O)< |z.im-qt k| :=by linarith
     exact⟨zS hi (zR h1 (by simpa[qf]using gH (z-qf k))),
      zS hi (zR h1 (by simpa[qc]using gH (z-qc k)))⟩
 have i:∀b:Fin ud×Bool,qR (d b)⊆qA:=fun b z ⟨_,o,D,d1,d2,d3,d4⟩=>by
   have bo:z∈vE:=fun k=>by
    have hm:=q6 k;rcases aa b k with he | he | aw
    · exact⟨by
       simp only[qx,qf,he];linarith,
       by simp only[qx,qc,he];linarith⟩
    · exact⟨by
       simp only[qx,qf,he];linarith,
       by simp only[qx,qc,he];linarith⟩
    · have hf:=aw z.im (by linarith) (by linarith);have hm:=q6 k
      have h1:(1/4:O)< |z.im-qt k| :=by linarith
      exact⟨le_of_lt (zS hm (zR h1 (by simpa[qx,qf]using gH (z-qf k)))),
       zS hm (zR h1 (by simpa[qx,qc]using gH (z-qc k)))⟩
   have h0:=(aa b qb).resolve_left (by
    rw[show qt qb=0 by simp[qt,show qb.1=0 from rfl]];have ar:(0:O)≤(b.1.1:O):=gJ _
    dsimp[d];cases b.2<;>simp<;>linarith) |>.resolve_left (by
    rw[show qt qb=0 by simp[qt,show qb.1=0 from rfl]];have ar:(0:O)≤(b.1.1:O):=gJ _
    dsimp[d];cases b.2<;>simp<;>linarith) z.im (by linarith) (by linarith)
   exact⟨bo,yP (by norm_num) (yP h0.le
     (by
      simpa[qf,qt,show qb.1=0 from rfl]using
      gH (z-qf qb))),
    yP (by norm_num) (yP h0.le
     (by
      simpa[qc,qt,show qb.1=0 from rfl]using
      gH (z-qc qb)))⟩
 have ah:∀b:Fin ud×Bool,sB (qR (d b)):=fun b=>pt (d b)
 have ai:∀am an:Fin ud×Bool,am≠an→Disjoint (qR (d am)) (qR (d an)):=by
  rintro⟨H,ba⟩ ⟨J,bb⟩ ap;refine eO.mpr fun z bc bd=> ?_
  have be:=bc.2.1;have bf:=bc.2.2.1;have bg:=bd.2.1;have bh:=bd.2.2.1;dsimp[d]at be bf bg bh
  have bi:(0:O)≤(H.1:O):=gJ _;have bj:(0:O)≤(J.1:O):=gJ _
  cases ba<;>cases bb<;>simp only[↓reduceIte,false_eq_true]at be bf bg bh
  · have a2:H.1≠J.1:=(fun h=>ap (Prod.ext (tJ h) rfl));rcases lt_or_gt_of_ne a2 with h | h
    · have:(H.1:O)+1≤(J.1:O):=(by exact_mod_cast h);linarith
    · have:(J.1:O)+1≤(H.1:O):=(by exact_mod_cast h);linarith
  · linarith
  · linarith
  · have a2:H.1≠J.1:=(fun h=>ap (Prod.ext (tJ h) rfl));rcases lt_or_gt_of_ne a2 with h | h
    · have:(H.1:O)+1≤(J.1:O):=(by exact_mod_cast h);linarith
    · have:(J.1:O)+1≤(H.1:O):=(by exact_mod_cast h);linarith
 have l:∀(k:Fin qD),k.1≠0→∀(s:O),s∈Icc (3/20:O) (4/20)→∀(ab:O),(ab=1∨ab= -1)→
  let w:Z:=⟨1-qI s,qt k+ab*s⟩;let z:Z:=⟨-1+qI s,qt k+ab*s⟩
  w∈vC k∧ql k w=z:=by
  intro k aq s hs ab bk w z
  have b5:qI s^2+s^2=1/16:=by unfold qI;rw[sq_sqrt (by nlinarith[hs.1,hs.2])];ring
  have bq:ab^2=1:=by rcases bk with rfl | rfl<;>norm_num
  have aU:w-qc k=⟨-qI s,ab*s⟩:=by apply xW<;>simp[w,qc]
  have br:wF (w-qc k)=1/16:=by rw[aU,gE];dsimp;nlinarith
  have hn:‖w-qc k‖=1/4:=by
   rw[←eM (norm_nonneg _),←xC,br,show(1/16:O)=(1/4:O)^2 by norm_num,eM (by norm_num)]
  refine⟨⟨by
   simp only[qx,q3,aq,↓reduceIte,hn];norm_num,
   by simp only[qx,pn,hn];norm_num⟩,?_⟩
  have bl:(⟨-qI s,ab*s⟩:Z)⁻¹=⟨-16*qI s, -16*(ab*s)⟩:=by
   apply inv_eq_of_mul_eq_one_right
   apply xW<;>simp only[mul_re,mul_im,Complex.one_re,Complex.one_im]<;>nlinarith
  dsimp[ql];rw[aU,xG,bl];simp only[uD,aq,↓reduceIte,u3,qf];apply xW<;>simp<;>ring
 have a3:∀b:Fin ud×Bool,(1/1000:O)≤∫ z in qR (d b),F.ey z:=by
  rintro⟨m,s⟩
  let Fb:ut (uV (d (m,s))):=
   {li:=F.li
    ey:=F.ey
    ln:=fun z hz=>F.ln z (e (m,s) hz)
    en:=fun z hz=>F.en z (e (m,s) hz)
    ec:=F.ec.mono (e (m,s))
    lf:=fun z hz=>by
     obtain⟨δ,v₀,v₁,bs,h0,h1,ap,bt,bu⟩:=F.lf z (e (m,s) hz)
     exact⟨δ,v₀,v₁,bs,h0,h1,ap,fun w hw=>bt w ⟨hw.1,e (m,s) hw.2⟩,
      fun w hw=>bu w ⟨hw.1,e (m,s) hw.2⟩⟩}
  refine ku (d (m,s)) Fb (Q.mono_set (i (m,s))) ?_;cases s
  · left;let k0:=ub m 0;let k1:=ub m 1;have ac:k0.1≠0:=uT m 0;have ad:k1.1≠0:=uT m 1
    have bv:qt k0=d (m,false):=by simpa[k0,d]using ob m 0
    have o:qt k1=d (m,false)+2:=by simpa[k1,d]using ob m 1
    have bw:qd t k0= -u1:=by have ar:(k0.1-1) % 2=0:=(by dsimp[k0,ub];omega);simp[qd,ac,ar]
    have bx:qd t k1= -uB:=by have bi:(k1.1-1) % 2=1:=(by dsimp[k1,ub];omega);simp[qd,ad,bi]
    refine⟨fun r hr=> ?_,fun r hr=> ?_⟩
    · obtain⟨aj,ak⟩:=l k0 ac r hr 1 (inl rfl);obtain⟨c,hc,j⟩:=Y k0 ac _ aj
      rw[ak,bw]at j;simp only[bv,one_mul]at j;exact⟨c,hc,j⟩
    · obtain⟨aj,ak⟩:=l k1 ad r hr (-1) (inr rfl);obtain⟨c,hc,j⟩:=Y k1 ad _ aj;rw[ak,bx]at j
      have:qt k1+ -1*r=d (m,false)+2-r:=(by rw[o];ring);simp only[this]at j;exact⟨c,hc,j⟩
  · right;let k3:=ub m 3;let k2:=ub m 2;have ae:k3.1≠0:=uT m 3;have af:k2.1≠0:=uT m 2
    have bz:qt k3=d (m,true):=by simpa[k3,d]using ob m 3
    have D:qt k2=d (m,true)+2:=by simpa[k2,d]using ob m 2
    have bA:qd t k3= -uB:=by have bB:(k3.1-1) % 2=1:=(by dsimp[k3,ub];omega);simp[qd,ae,bB]
    have bM:qd t k2= -u1:=by have bj:(k2.1-1) % 2=0:=(by dsimp[k2,ub];omega);simp[qd,af,bj]
    refine⟨fun r hr=> ?_,fun r hr=> ?_⟩
    · obtain⟨aj,ak⟩:=l k3 ae r hr 1 (inl rfl);obtain⟨c,hc,j⟩:=Y k3 ae _ aj
      rw[ak,bA]at j;simp only[bz,one_mul]at j;exact⟨c,hc,j⟩
    · obtain⟨aj,ak⟩:=l k2 af r hr (-1) (inr rfl);obtain⟨c,hc,j⟩:=Y k2 af _ aj;rw[ak,bM]at j
      have:qt k2+ -1*r=d (m,true)+2-r:=(by rw[D];ring);simp only[this]at j;exact⟨c,hc,j⟩
 let S:Finset (Fin ud×Bool):=Finset.univ
 have a5:(S.card:O)=5000:=by
  change(Fintype.card (Fin ud×Bool):O)=5000
  rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];unfold ud;norm_num
 have aJ:(⋃ b∈S,qR (d b))⊆qA:=Set.iUnion₂_subset fun b _=> i b
 have al:qA⊆qg:=fun z hz k=>⟨zR (qn k).2.1 (hz.1 k).1,yQ (qn k).2.1 (hz.1 k).2⟩
 calc
  (5:O)=∑ _b∈S,(1/1000:O):=by rw[Finset.sum_const,nsmul_eq_mul,a5];norm_num
  _≤∑ b∈S,∫ z in qR (d b),F.ey z:=sum_le_sum fun b _=>a3 b
  _=∫ z in (⋃ b∈S,qR (d b)),F.ey z:=
   (MeasureTheory.integral_biUnion_finset S (fun b _=>(ah b).measurableSet)
    (fun am _ an _ ap=>ai am an ap)
    (fun b _=>Q.mono_set (i b))).symm
  _≤∫ z in qA,F.ey z:=MeasureTheory.setIntegral_mono_set Q
    (MeasureTheory.ae_restrict_of_forall_mem un fun z hz=>F.en z (al hz))
    (tK aJ)
private def q7:O:=3/10
private lemma qE(k:Fin qD):qv k<q7∧q7<1/2∧q3 k<qv k^2/q7∧qv k^2/q7<qv k:=by
 dsimp[qv,q3,q7,jo];split_ifs<;>[unfold uk qs;skip]<;>norm_num
private def kW(p:vH):Prop:=∀(k:Fin qD) (z:Z),p.1=(z:wG)→q7<‖z-qf k‖∧q7<‖z-qc k‖
private def qB:Option (Fin qD)→ Set (vI)
 | none=>{x| ∃p:vH,sewnProj qx p=x∧kW p}
 | some k=>{x| ∃w∈vC k,vF w=x}
private lemma uG(i:Option (Fin qD)):sB (qB i):=by
 cases i with
 | some k=>
  let W:Set (wG):=((↑):Z→wG) '' (vD k∪vC k)
  have hW:sB W:=u5 (((yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)).union
    ((yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)))
  have y:sewnProj qx ⁻¹' qB (some k)=val ⁻¹' W:=by
   ext p;constructor
   · rintro⟨w,H,ae⟩;rw[qa (qe k H),eq_comm,qM]at ae
     rcases ae with rfl | ⟨j,u,r,h1,h2⟩ | ⟨j,u,r,h1,h2⟩
     · exact⟨w,inr H,rfl⟩
     · exfalso;have Y:ql j u=w:=(yE h2).symm
       have ha:w∈vD j:=(Eq.subst (motive:=(· ∈vD j)) Y (qk j r))
       have:=qi (p:=(j,false)) (q:=(k,true)) (by intro h;cases h) ha.2
       have:‖w-qc k‖<1/2:=H.2;dsimp[qO]at*;linarith
     · have Y:u=w:=(yE h1).symm;subst Y
       have d:j=k:=by
        by_contra an;have:=qi (p:=(j,true)) (q:=(k,true)) (fun h=>an (tG Prod.fst h)) r.2
        have:‖u-qc k‖<1/2:=H.2;dsimp[qO]at*;linarith
       subst d;exact⟨ql j u,inl (qk j H),h2.symm⟩
   · rintro⟨u,r | r,af⟩
     · refine⟨qq k u,q1 k r,?_⟩;rw[pf k r,qa (qm k r)];congr 1;exact tI af
     · refine⟨u,r,?_⟩;rw[qa (qe k r)];congr 1;exact tI af
  change sB (sewnProj qx ⁻¹' qB (some k));rw[y];exact hW.preimage continuous_subtype_val
 | none=>
  let K:Set (wG):=⋃ p:qU,
   ((↑):Z→wG) '' aE (qO p) q7
  have ao:sB Kᶜ:=(isClosed_iUnion_of_finite fun p=>
   ((zL (qO p) q7).image continuous_coe).isClosed).isOpen_compl
  let R_in:aB:=⋃ p:qU,
   {z:Z|q3 p.1<‖z-qO p‖∧‖z-qO p‖<qv p.1^2/q7}
  have ag:sB (((↑):Z→wG) '' R_in):=u5 (isOpen_iUnion fun p=>(yJ zM (zN.sub zM).norm).inter
     (yJ (zN.sub zM).norm zM))
  have y:sewnProj qx ⁻¹' qB none=val ⁻¹' (Kᶜ∪((↑):Z→wG) '' R_in):=by
   ext q;constructor
   · rintro⟨p,ah,D⟩;rw[qM]at ah;rcases ah with rfl | ⟨k,w,H,hp,hq⟩ | ⟨k,w,H,hq,hp⟩
     · left;intro hK;rcases mem_iUnion.mp hK with⟨⟨k,b⟩,z,hz,aq⟩
       rw[eA,yK]at hz;have ho:=D k z aq.symm
       cases b<;>dsimp[qO]at hz<;>[linarith[ho.1];linarith[ho.2]]
     · right;refine⟨ql k w,mem_iUnion.mpr ⟨(k,false),?_⟩,hq.symm⟩;have ar:q7<‖w-qc k‖:=(D k w hp).2
       have e:0<q7:=by unfold q7;norm_num
       exact⟨(qk k H).1,by
        dsimp[qO];rw[uy,sQ,ue]
        exact div_lt_div_of_pos_left (wP (yQ (qn k).1 (qn k).2.1)) e ar⟩
     · right;refine⟨w,mem_iUnion.mpr ⟨(k,true),?_⟩,hq.symm⟩
       have au:q7<‖ql k w-qf k‖:=(D k (ql k w) hp).1;have e:0<q7:=by unfold q7;norm_num
       have av:0<‖w-qc k‖:=yQ (qn k).1 H.1;rw[uy,sQ,ue,lt_div_iff₀ av]at au
       exact⟨H.1,by dsimp[qO];rw[lt_div_iff₀ e];linarith⟩
   · rintro(ab | ⟨u,r,ai⟩)
     · refine⟨q,rfl,fun k z aw=> ?_⟩
       have Q:∀b:Bool,z∉aE (qO (k,b)) q7:=fun b hb=>ab (mem_iUnion.mpr ⟨(k,b),z,hb,aw.symm⟩)
       exact⟨by
        simpa[qO,mem_closedBall,dist_eq_norm]using Q false,
        by simpa[qO,mem_closedBall,dist_eq_norm]using Q true⟩
     · rcases mem_iUnion.mp r with⟨⟨k,b⟩,l,J⟩
       have e:0<q7:=(by unfold q7;norm_num);have a4:=qE k;cases b
       · dsimp[qO]at l J;have o:u∈vD k:=⟨l,show‖u-qf k‖<1/2 by linarith⟩;let w:=qq k u
         have ac:w∈vC k:=q1 k o
         have ax:q7<‖w-qc k‖:=by
          have ad:0<‖u-qf k‖:=yQ (qn k).1 l;rw[oc,sQ,ue,lt_div_iff₀ ad]
          rw[lt_div_iff₀ e]at J;linarith
         refine⟨qp w (qe k ac),sound (inr (inl ⟨k,w,ac,rfl,by
            have hs:ql k w=u:=(qx.sewInv_maps k u o.1 o.2).2.2
            change q.1=(ql k w:wG);rw[hs,ai]⟩)),
          fun j z ay=> ?_⟩
         cases yE ay;have aj:‖w-qO (k,true)‖<1/2:=ac.2
         have hp:(3/2:O)<‖w-qO (j,false)‖:=qi (by intro h;cases h) aj
         refine⟨by dsimp[qO,q7]at hp ⊢;linarith,?_⟩;by_cases d:j=k
         · subst d;exact ax
         · have hn:=qi (q:=(j,true)) (fun h=>d (tG Prod.fst h).symm) aj;dsimp[qO,q7]at hn ⊢;linarith
       · dsimp[qO]at l J;have o:u∈vC k:=⟨l,show‖u-qc k‖<1/2 by linarith⟩;let z:=ql k u
         have ak:z∈vD k:=qk k o
         have aA:q7<‖z-qf k‖:=by
          have ad:0<‖u-qc k‖:=yQ (qn k).1 l;rw[uy,sQ,ue,lt_div_iff₀ ad]
          rw[lt_div_iff₀ e]at J;linarith
         refine⟨qp z (qm k ak),sound (inr (inr ⟨k,u,o,ai.symm,rfl⟩)),fun j v aH=> ?_⟩;cases yE aH
         have al:‖z-qO (k,false)‖<1/2:=ak.2
         have hn:(3/2:O)<‖z-qO (j,true)‖:=qi (by intro h;cases h) al
         refine⟨?_,by dsimp[qO,q7]at hn ⊢;linarith⟩;by_cases d:j=k
         · subst d;exact aA
         · have hp:=qi (q:=(j,false)) (fun h=>d (tG Prod.fst h).symm) al
           dsimp[qO,q7]at hp ⊢;linarith
  change sB (sewnProj qx ⁻¹' qB none);rw[y];exact(ao.union ag).preimage continuous_subtype_val
private lemma pL(x:vI):∃i:Option (Fin qD),x∈qB i:=by
 obtain⟨p,rfl⟩:=exists_rep x;by_cases l:kW p
 · exact⟨none,p,rfl,l⟩
 · unfold kW at l;push Not at l;obtain⟨k,z,e,o⟩:=l;have h:z∈qg:=(qh z).mp (e▸p.2);have j:=qE k
   by_cases r:q7<‖z-qf k‖
   · have w:‖z-qc k‖≤q7:=o r;have d:z∈vC k:=⟨(h k).2,zS w j.2.1⟩;refine⟨some k,z,d,?_⟩
     rw[qa (qe k d)];congr 1;exact tI e.symm
   · have d:z∈vD k:=⟨(h k).1,zS (not_lt.mp r) j.2.1⟩;refine⟨some k,qq k z,q1 k d,?_⟩
     rw[pf k d,qa (qm k d)];congr 1;exact tI e.symm
private lemma uC{e d:Fin qD}(D:e≠d):qB (some e)∩qB (some d)=∅:=by
 ext x;simp only[mem_inter_iff,Set.mem_empty_iff_false,iff_false,not_and];rintro⟨r,l,rfl⟩ ⟨i,o,w⟩
 rw[qa (qe d o),qa (qe e l),qM]at w;rcases w with h | ⟨j,u,H,Y,J⟩ | ⟨j,u,H,Y,J⟩
 · have y:i=r:=yE (tG val h);subst y
   have:=qi (p:=(e,true)) (q:=(d,true)) (fun h=>D (tG Prod.fst h)) l.2
   have:‖i-qc d‖<1/2:=o.2;dsimp[qO]at*;linarith
 · have y:ql j u=r:=(yE J).symm;have Q:r∈vD j:=(Eq.subst (motive:=(· ∈vD j)) y (qk j H))
   have:=qi (p:=(j,false)) (q:=(e,true)) (by intro h;cases h) Q.2
   have:‖r-qc e‖<1/2:=l.2;dsimp[qO]at*;linarith
 · have y:ql j u= i:=(yE J).symm;have Q:i∈vD j:=(Eq.subst (motive:=(· ∈vD j)) y (qk j H))
   have:=qi (p:=(j,false)) (q:=(d,true)) (by intro h;cases h) Q.2
   have:‖i-qc d‖<1/2:=o.2;dsimp[qO]at*;linarith
private def ux(k:Fin qD)(z:Z):Prop:=q7<‖z-qf k‖∧‖z-qf k‖<1/2
private lemma o2(k:Fin qD){d e:Z}(w:ux k d) (y:ux k e)(i:vF d=vF e):d=e:=by
 have l:d∈vD k:=⟨yQ (yQ (qn k).2.1 (qE k).1) w.1,w.2⟩
 have o:e∈vD k:=⟨yQ (yQ (qn k).2.1 (qE k).1) y.1,y.2⟩;rw[qa (qm k l),qa (qm k o),qM]at i
 rcases i with h | ⟨j,u,r,D,_⟩ | ⟨j,u,r,H,_⟩
 · exact yE (tG val h)
 · exfalso;have:d=u:=yE D;subst this;have:=qi (p:=(k,false)) (q:=(j,true)) (by intro h;cases h) l.2
   have:‖d-qc j‖<1/2:=r.2;dsimp[qO]at*;linarith
 · exfalso;have:e=u:=yE H;subst this;have:=qi (p:=(k,false)) (q:=(j,true)) (by intro h;cases h) o.2
   have:‖e-qc j‖<1/2:=r.2;dsimp[qO]at*;linarith
private lemma u8(k:Fin qD){x:vI}(H:x∈qB none∩qB (some k)):(∃z:Z,ux k z∧vF z=x)∨
 (∃w:Z,q7<‖w-qc k‖∧‖w-qc k‖<1/2∧vF w=x):=by
 rcases H with⟨⟨p,J,d⟩,⟨w,e,i⟩⟩
 have l:sewnProj qx p=sewnProj qx (qp w (qe k e)):=(by rw[J,←i,qa (qe k e)]);rw[qM]at l
 rcases l with rfl | ⟨j,u,o,_,r⟩ | ⟨j,u,o,Q,r⟩
 · right;exact⟨w,(d k w rfl).2,e.2,i⟩
 · exfalso;have:ql j u=w:=(yE r).symm;have Y:w∈vD j:=(Eq.subst (motive:=(· ∈vD j)) this (qk j o))
   have:=qi (p:=(j,false)) (q:=(k,true)) (by intro h;cases h) Y.2
   have:‖w-qc k‖<1/2:=e.2;dsimp[qO]at*;linarith
 · have:u=w:=(yE Q).symm;subst this
   have y:j=k:=by
    by_contra D;have:=qi (p:=(j,true)) (q:=(k,true)) (fun h=>D (tG Prod.fst h)) o.2
    have:‖u-qc k‖<1/2:=e.2;dsimp[qO]at*;linarith
   subst y;left;exact⟨ql j u,⟨(d j (ql j u) r).1,(qk j e).2⟩,by rw[up j e,i]⟩
private lemma uz(k:Fin qD){w:Z}(e:q7<‖w-qc k‖) (i:‖w-qc k‖<1/2):¬ ∃z:Z,ux k z∧vF z=vF w:=by
 rintro⟨z,o,l⟩;have r:w∈vC k:=⟨yQ (yQ (qn k).2.1 (qE k).1) e,i⟩
 have d:z∈vD k:=⟨yQ (yQ (qn k).2.1 (qE k).1) o.1,o.2⟩;rw[qa (qm k d),qa (qe k r),qM]at l
 rcases l with h | ⟨j,u,y,D,_⟩ | ⟨j,u,y,D,e2⟩
 · have:z=w:=yE (tG val h);subst this;have:=qi (p:=(k,false)) (q:=(k,true)) (by intro h;cases h) d.2
   dsimp[qO]at this;linarith
 · have:z=u:=yE D;subst this;have:=qi (p:=(k,false)) (q:=(j,true)) (by intro h;cases h) d.2
   have:‖z-qc j‖<1/2:=y.2;dsimp[qO]at*;linarith
 · have:w=u:=yE D;subst this
   have H:j=k:=by
    by_contra J;have:=qi (p:=(j,true)) (q:=(k,true)) (fun h=>J (tG Prod.fst h)) y.2
    dsimp[qO]at this;linarith
   subst H;have Q:z=ql j w:=yE e2;subst Q;have Y:=qE j
   have ab:‖ql j w-qf j‖<qv j:=qx.sew_outer j w (yQ Y.1 e) i;linarith[o.1]
private def uY(t:O)(s:Fin 1→Z)(k:Fin qD)(z:Z):qK:= if k.1=0 then !![1,0;s 0*(z-qf qb),1]*qd t k
 else qd t k
private def uK(t:O)(s:Fin 1→Z)(k:Fin qD)(z:Z):qK:= if k.1=0 then qj t k* !![1,0; -(s 0*(z-qf qb)),1]
 else qj t k
private lemma p0{t:O}(r:t∈dH)(s:Fin 1→Z) (k:Fin qD) (z:Z):(uY t s k z).det=1∧(uK t s k z).det=1∧
 uY t s k z*uK t s k z=1∧
 uK t s k z*uY t s k z=1:=by
 obtain⟨d,h⟩:=qY r k;have e:=uc r k
 have i:(qd t k).det=1:=by have:=tG Matrix.det d;rw[det_mul,e,cA,det_one]at this;exact this
 have l:(!![(1:Z),0;s 0*(z-qf qb),1]:qK)* !![1,0; -(s 0*(z-qf qb)),1]=1:=by
  ext a b;fin_cases a<;>fin_cases b<;>simp[mul_apply,sum_univ_two]
 have o:(!![(1:Z),0; -(s 0*(z-qf qb)),1]:qK)* !![1,0;s 0*(z-qf qb),1]=1:=by
  ext a b;fin_cases a<;>fin_cases b<;>simp[mul_apply,sum_univ_two]
 unfold uY uK;by_cases j:k.1=0
 · simp only[j,↓reduceIte,det_mul,e,i,mul_one,one_mul]
   refine⟨by simp[det_fin_two],by simp[det_fin_two],?_,?_⟩
   · calc
      !![1,0;s 0*(z-qf qb),1]*qd t k*(qj t k* !![1,0; -(s 0*(z-qf qb)),1])
       = !![1,0;s 0*(z-qf qb),1]*(qd t k*qj t k)*
        !![1,0; -(s 0*(z-qf qb)),1]:=by simp only[mul_assoc]
      _=1:=by rw[h,cB,l]
   · calc
      qj t k* !![1,0; -(s 0*(z-qf qb)),1]*(!![1,0;s 0*(z-qf qb),1]*qd t k)
       =qj t k*(!![1,0; -(s 0*(z-qf qb)),1]* !![1,0;s 0*(z-qf qb),1])*
        qd t k:=by simp only[mul_assoc]
      _=1:=by rw[o,cB,d]
 · simp[j,e,i,d,h]
private def qN(t:O)(i j:Option (Fin qD))(s:Fin 1→Z) (x:vI):qK:=match i,j with
 | none,some k=> @dite _ (∃z:Z,ux k z∧vF z=x) (yY _) (fun h=>uY t s k (choose h)) (fun _=>1)
 | some k,none=> @dite _ (∃z:Z,ux k z∧vF z=x) (yY _) (fun h=>uK t s k (choose h)) (fun _=>1)
 | _,_=>1
private lemma u2(t:O)(k:Fin qD)(s:Fin 1→Z){z:Z}(h:ux k z):qN t none (some k) s (vF z)=uY t s k z∧
 qN t (some k) none s (vF z)=uK t s k z:=by
 have d:∃u:Z,ux k u∧vF u=vF z:=⟨z,h,rfl⟩;have e:choose d=z:=o2 k (cO d).1 h (cO d).2
 exact⟨by simp[qN,d,e],by simp[qN,d,e]⟩
private lemma o3(t:O)(i j:Option (Fin qD))(a b:Fin 2):IsHolomorphicOnFamily qx 1
  ((univ×ˢ qB i)∩(univ×ˢ qB j))
  (fun s x=>qN t i j s x a b):=by
 refine⟨(isOpen_univ.prod (uG i)).inter (isOpen_univ.prod (uG j)),?_,?_⟩
 · intro s z _ a5 e;have ac:∀c:Z,zA (fun _:(Fin 1→Z) ×Z=>c) (ball (s,z) 1):=fun c=>zY c
   have o:∀k:Fin qD,Differentiable Z (fun q:(Fin 1→Z) ×Z=>uY t q.1 k q.2 a b)∧
    Differentiable Z (fun q:(Fin 1→Z) ×Z=>uK t q.1 k q.2 a b):=fun k=>by
    have a6:Differentiable Z (fun q:(Fin 1→Z) ×Z=>q.1 0):=
     (ContinuousLinearMap.proj (R:=Z) (φ:=fun _:Fin 1=>Z) (0:Fin 1)).differentiable.comp
      differentiable_fst
    have l:Differentiable Z (fun q:(Fin 1→Z) ×Z=>q.2-qf qb):=
     differentiable_snd.sub (differentiable_const _)
    by_cases ao:k.1=0
    · have af:Differentiable Z (fun q:(Fin 1→Z) ×Z=>q.1 0*(q.2-qf qb)):=a6.mul l
      have az:∀i j:Fin 2,Differentiable Z (fun q:(Fin 1→Z) ×Z=>
        (!![(1:Z),0;q.1 0*(q.2-qf qb),1]:qK) i j):=by
       intro i j;fin_cases i<;>fin_cases j<;>dsimp
       · exact differentiable_const _
       · exact differentiable_const _
       · exact af
       · exact differentiable_const _
      have aA:∀i j:Fin 2,Differentiable Z (fun q:(Fin 1→Z) ×Z=>
        (!![(1:Z),0; -(q.1 0*(q.2-qf qb)),1]:qK) i j):=by
       intro i j;fin_cases i<;>fin_cases j<;>dsimp
       · exact differentiable_const _
       · exact differentiable_const _
       · exact af.neg
       · exact differentiable_const _
      have a7:(fun q:(Fin 1→Z) ×Z=>uY t q.1 k q.2 a b)=
       fun q=>(!![(1:Z),0;q.1 0*(q.2-qf qb),1]:qK) a 0*qd t k 0 b+
        (!![(1:Z),0;q.1 0*(q.2-qf qb),1]:qK) a 1*qd t k 1 b:=by
       funext q;simp[uY,ao,mul_apply,sum_univ_two]
      have a8:(fun q:(Fin 1→Z) ×Z=>uK t q.1 k q.2 a b)=fun q=>qj t k a 0*
        (!![(1:Z),0; -(q.1 0*(q.2-qf qb)),1]:qK) 0 b+
        qj t k a 1*(!![(1:Z),0; -(q.1 0*(q.2-qf qb)),1]:qK) 1 b:=by
       funext q;simp[uK,ao,mul_apply,sum_univ_two]
      exact⟨a7▸((az a 0).mul_const _).add ((az a 1).mul_const _),
       a8▸((aA 0 b).const_mul _).add ((aA 1 b).const_mul _)⟩
    · simp only[uY,uK,ao,↓reduceIte];exact⟨differentiable_const _,differentiable_const _⟩
   have r:∀(k:Fin qD),vF z∈qB none∩qB (some k)→∃(J:O) (g:Z→Z),0<J∧zA g (ball z J)∧
     ((∀w∈ball z J,ux k (g w)∧vF (g w)=vF w)∨(∀w∈ball z J,¬ ∃u:Z,ux k u∧vF u=vF w)):=by
    intro k hx;have aH:z∈qg:=(qh z).mp a5
    have ag:sB {v:Z|ux k v}:=(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
    rcases u8 k hx with⟨u,hu,aJ⟩ | ⟨w,ap,aq,aU⟩
    · have ar:u∈vD k:=⟨yQ (yQ (qn k).2.1 (qE k).1) hu.1,hu.2⟩;rw[qa (qm k ar),qa aH,qM]at aJ
      rcases aJ with h | ⟨j,v,hv,e1,_⟩ | ⟨j,v,hv,e1,e2⟩
      · have a9:z=u:=(yE (tG val h)).symm;subst a9;obtain⟨J,D,hb⟩:=sN.mp ag z hu
        exact⟨J,id,D,differentiableOn_id,inl fun v hv=>⟨hb hv,rfl⟩⟩
      · exfalso;have:u=v:=yE e1;subst this
        have:=qi (p:=(k,false)) (q:=(j,true)) (by intro h;cases h) ar.2
        have:‖u-qc j‖<1/2:=hv.2;dsimp[qO]at*;linarith
      · have ba:z=v:=yE e1;subst ba;have ah:u=ql j z:=yE e2
        have aw:j=k:=by
         by_contra ax;have ha:=ah▸qk j hv
         have:=qi (p:=(j,false)) (q:=(k,false)) (fun h=>ax (tG Prod.fst h)) ha.2
         have:‖u-qf k‖<1/2:=ar.2;dsimp[qO]at*;linarith
        subst aw
        have bc:sB {v:Z|v∈vC j∧ux j (ql j v)}:=by
         have hA:sB (vC j):=(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
         refine sN.mpr fun v ⟨hva,hvp⟩=> ?_
         obtain⟨Y,H,aa⟩:=sN.mp hA v hva
         have hc:=((qx.sew_holo j).continuousOn v hva).continuousAt (hA.mem_nhds hva)
         rcases sD.mp (hc.preimage_mem_nhds (ag.mem_nhds hvp))with⟨δ₂,hδ₂,hb₂⟩
         exact⟨min Y δ₂,sP H hδ₂,fun y hy=>⟨aa (zP (yL _ _) hy),hb₂ (zP (yM _ _) hy)⟩⟩
        obtain⟨J,D,hb⟩:=sN.mp bc z ⟨hv,ah▸hu⟩
        exact⟨J,ql j,D,(qx.sew_holo j).mono fun y hy=>(hb hy).1,
         inl fun y hy=>⟨(hb hy).2,up j (hb hy).1⟩⟩
    · have al:w∈vC k:=⟨yQ (yQ (qn k).2.1 (qE k).1) ap,aq⟩
      have ai:sB {v:Z|q7<‖v-qc k‖∧‖v-qc k‖<1/2}:=(yJ zM (zN.sub zM).norm).inter
        (yJ (zN.sub zM).norm zM)
      rw[qa (qe k al),qa aH,qM]at aU;rcases aU with h | ⟨j,v,hv,e1,e2⟩ | ⟨j,v,hv,_,e2⟩
      · have be:z=w:=(yE (tG val h)).symm;subst be;obtain⟨J,D,hb⟩:=sN.mp ai z ⟨ap,aq⟩
        exact⟨J,id,D,differentiableOn_id,inr fun y hy=>uz k (hb hy).1 (hb hy).2⟩
      · have bf:w=v:=yE e1;subst bf;have a0:z=ql j w:=yE e2
        have aw:j=k:=by
         by_contra ax;have:=qi (p:=(j,true)) (q:=(k,true)) (fun h=>ax (tG Prod.fst h)) hv.2
         dsimp[qO]at this;linarith
        subst aw;have ay:z∈vD j:=a0▸qk j al
        have hA:sB (vD j):=(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
        have am:qq j z=w:=by have hs:qq j (ql j w)=w:=(qx.sew_maps j w al.1 al.2).2.2;rw[a0,hs]
        obtain⟨Y,H,aa⟩:=sN.mp hA z ay
        have hc:=((qx.sewInv_holo j).continuousOn z ay).continuousAt (hA.mem_nhds ay)
        rcases sD.mp
         (hc.preimage_mem_nhds (ai.mem_nhds (by
          change q7<‖qq j z-_‖∧‖qq j z-_‖<1/2;rw[am];exact⟨ap,aq⟩)))
         with⟨δ₂,hδ₂,hb₂⟩
        refine⟨min Y δ₂,id,sP H hδ₂,differentiableOn_id,inr fun y hy=> ?_⟩
        have bg:=aa (zP (yL _ _) hy)
        have a1:q7<‖qq j y-qc j‖∧‖qq j y-qc j‖<1/2:=hb₂ (zP (yM _ _) hy);rw[←pf j bg]
        exact uz j a1.1 a1.2
      · exfalso;have:w=ql j v:=yE e2;have ha:w∈vD j:=this.symm▸qk j hv
        have:=qi (p:=(j,false)) (q:=(k,true)) (by intro h;cases h) ha.2;dsimp[qO]at this;linarith
   cases i with
   | none=>
    cases j with
    | none=>exact⟨1,bZ,ac _⟩
    | some k=>
     obtain⟨J,g,D,hg,ab⟩:=r k ⟨e.1.2,e.2.2⟩
     have l:∀{q:(Fin 1→Z) ×Z},q∈ball (s,z) J→q.2∈ball z J:=
      fun hq=>zS (yO _ _) (by rwa[rZ,Prod.dist_eq]at hq)
     refine⟨J,D,?_⟩;rcases ab with Q | aj
     · exact(((o k).1.comp_differentiableOn
        (differentiableOn_fst.prodMk (hg.comp differentiableOn_snd fun _=>l)))).congr
        fun q hq=>tH (tH ((tG (qN t none (some k) q.1) (Q q.2 (l hq)).2.symm).trans
          (u2 t k q.1 (Q q.2 (l hq)).1).1) a) b
     · exact(zY ((1:qK) a b)).congr fun q hq=>by have hw:=aj q.2 (l hq);simp[qN,hw]
   | some k=>
    cases j with
    | some _=>exact⟨1,bZ,ac _⟩
    | none=>
     obtain⟨J,g,D,hg,ab⟩:=r k ⟨e.2.2,e.1.2⟩
     have l:∀{q:(Fin 1→Z) ×Z},q∈ball (s,z) J→q.2∈ball z J:=
      fun hq=>zS (yO _ _) (by rwa[rZ,Prod.dist_eq]at hq)
     refine⟨J,D,?_⟩;rcases ab with Q | aj
     · exact(((o k).2.comp_differentiableOn
        (differentiableOn_fst.prodMk (hg.comp differentiableOn_snd fun _=>l)))).congr
        fun q hq=>tH (tH ((tG (qN t (some k) none q.1) (Q q.2 (l hq)).2.symm).trans
          (u2 t k q.1 (Q q.2 (l hq)).1).2) a) b
     · exact(zY ((1:qK) a b)).congr fun q hq=>by have hw:=aj q.2 (l hq);simp[qN,hw]
 · intro s _ e
   have d:∀k:Fin qD,sewnInfty qx∉qB (some k):=by
    rintro k ⟨w,hw,a3⟩;rw[qa (qe k hw)]at a3
    rcases (qM _ _).mp a3 with h | ⟨_,_,_,_,e2⟩ | ⟨_,_,_,e1,_⟩
    · exact gO w (tG val h).symm
    · exact gO _ e2
    · exact gO _ e1
   cases i with
   | some k=>exact elim (d k e.1.2)
   | none=>
    cases j with
    | some k=>exact elim (d k e.2.2)
    | none=>
     refine⟨1,bZ,(zY ((1:qK) a b)).congr fun q _=> ?_⟩;split_ifs<;>rfl
private def o4(t:O)(e:t∈dH):PrincipalBundleFamily qx oF 1 1 where
 Idx:=Option (Fin qD)
 cover i:=univ×ˢ qB i
 trans:=qN t
 r_pos:=bZ
 isOpen_cover i:= isOpen_univ.prod (uG i)
 covers _ x _:=let ⟨i,hi⟩:=pL x;⟨i,trivial,hi⟩
 holo:=o3 t
 mem_G i j s x _ _:=by
  have o:(qN t i j s x).det=1:=by
   cases i<;>cases j<;>simp only[qN]
   · exact det_one
   · split_ifs<;>[exact(p0 e s _ _).1;exact det_one]
   · split_ifs<;>[exact(p0 e s _ _).2.1;exact det_one]
   · exact det_one
  exact⟨uP _ o,o,rfl⟩
 cocycle_refl i _ _ _ _:=by cases i<;>rfl
 cocycle_mul i j l s x _ hmem:=by
  cases i<;>cases j<;>cases l
  · exact cB 1
  · exact cA _
  · simp only[qN];split_ifs with h
    · exact(p0 e s _ _).2.2.1
    · exact cB 1
  · rename_i k₁ k₂
    by_cases d:k₁=k₂
    · subst d;exact cB _
    · exfalso;have:x∈qB (some k₁)∩qB (some k₂):=⟨hmem.1.2.2,hmem.2.2⟩;rw[uC d]at this;exact this
  · exact cB _
  · rename_i k₁ k₂
    by_cases d:k₁=k₂
    · subst d;simp only[qN];split_ifs with h
      · exact(p0 e s _ _).2.2.2
      · exact cB 1
    · exfalso;have:x∈qB (some k₁)∩qB (some k₂):=⟨hmem.1.1.2,hmem.2.2⟩;rw[uC d]at this;exact this
  · rename_i k₁ k₂
    by_cases d:k₁=k₂
    · subst d;exact cA _
    · exfalso;have:x∈qB (some k₁)∩qB (some k₂):=⟨hmem.1.1.2,hmem.1.2.2⟩;rw[uC d]at this;exact this
  · exact cB 1
private def pS(t:O)(r:t∈dH):PrincipalBundle qx oF where
 Idx:=Option (Fin qD)
 cover:=qB
 trans i j x:=qN t i j 0 x
 isOpen_cover:=uG
 covers:=pL
 holo i j a b:=by
  have H:=o3 t i j a b;refine⟨(uG i).inter (uG j),?_,?_⟩
  · intro z y d;obtain⟨o,e,D⟩:=H.2.1 0 z (by simp) y ⟨⟨trivial,d.1⟩,⟨trivial,d.2⟩⟩
    exact⟨o,e,D.comp ((zY (0:Fin 1→Z)).prodMk differentiableOn_id)
     fun w J=>by simp[Prod.dist_eq,show dist w z<o from J]⟩
  · intro d;obtain⟨o,e,D⟩:=H.2.2 0 (by simp) ⟨⟨trivial,d.1⟩,⟨trivial,d.2⟩⟩
    exact⟨o,e,D.comp ((zY (0:Fin 1→Z)).prodMk differentiableOn_id)
     fun Q h=>by rw[rZ,wM]at h;simp[Prod.dist_eq,h]⟩
 mem_G i j x d:=(o4 t r).mem_G i j 0 x (by simp) ⟨⟨trivial,d.1⟩,⟨trivial,d.2⟩⟩
 cocycle_refl i x d:=(o4 t r).cocycle_refl i 0 x (by simp) ⟨trivial,d⟩
 cocycle_mul i j l x d:=(o4 t r).cocycle_mul i j l 0 x (by simp)
  ⟨⟨⟨trivial,d.1.1⟩,⟨trivial,d.1.2⟩⟩,⟨trivial,d.2⟩⟩
private def uI(b:Bool)(k:Fin qD)(w:Z):Prop:=q3 k<‖w-qO (k,b)‖∧‖w-qO (k,b)‖<qv k^2/q7
private lemma oD{e j:Bool}{d i:Fin qD}{w:Z}(o:uI e d w) (r:uI j i w):d= i∧e=j:=by
 by_contra l;have y:(d,e)≠(i,j):=fun h=>l ⟨(dG h).1,(dG h).2⟩
 have D:=qE d;have H:=qE i;have:=qi y (show‖w-qO (d,e)‖<1/2 by linarith[o.2]);linarith[r.2]
private def qo(t:O):Option (Fin qD)→vH→qK
 | some k,p=> @ite _ (∃z∈vD k,p.1=(z:wG)) (yY _) (qj t k) 1
 | none,p=>
  @dite _ (∃k:Fin qD,∃w:Z,uI true k w∧p.1=(w:wG)) (yY _) (fun h=>qd t (choose h))
   (fun _=> @dite _ (∃k:Fin qD,∃z:Z,uI false k z∧p.1=(z:wG)) (yY _) (fun h=>qj t (choose h))
    (fun _=>1))
private lemma pr(t:O)(k:Fin qD){w:Z}(h:uI true k w)(p:vH) (i:p.1=(w:wG)):qo t none p=qd t k:=by
 have d:∃j,∃u,uI true j u∧p.1=(u:wG):=⟨k,w,h,i⟩;obtain⟨u,l,e⟩:=cO d
 have:u=w:=yE (e.symm.trans i);subst this;simp only[qo,dif_pos d,(oD l h).1]
private lemma ps(t:O)(k:Fin qD){z:Z}(h:uI false k z)(p:vH) (i:p.1=(z:wG)):qo t none p=qj t k:=by
 have o:¬ ∃j,∃u,uI true j u∧p.1=(u:wG):=by
  rintro⟨j,u,l,d⟩;have:u=z:=yE (d.symm.trans i);subst this;exact Bool.noConfusion (oD l h).2
 have e:∃j,∃u,uI false j u∧p.1=(u:wG):=⟨k,z,h,i⟩;obtain⟨u,l,d⟩:=cO e
 have:u=z:=yE (d.symm.trans i);subst this;simp only[qo,dif_neg o,dif_pos e,(oD l h).1]
private lemma q2(t:O)(p:vH)(h:∀(b:Bool) (k:Fin qD) (w:Z),p.1=(w:wG)→¬uI b k w):qo t none p=1:=by
 have d:¬ ∃j,∃u,uI true j u∧p.1=(u:wG):=fun⟨j,u,hu,hp⟩=>h true j u hp hu
 have e:¬ ∃j,∃u,uI false j u∧p.1=(u:wG):=fun⟨j,u,hu,hp⟩=>h false j u hp hu
 simp only[qo,dif_neg d,dif_neg e]
private lemma pm(t:O)(ht:t∈dH):IsSewnBundle qx oF (pd t ht) (pS t ht)∧
 IsSewnCentralFiber qx oF (o4 t ht) (pd t ht)∧
 (∀(i:Option (Fin qD)) (a b:Fin 2) (z:Z),(z:wG)∈vH→vF z∈qB i→∃δ:O,0<δ∧zA
   (tM (qo t i) a b) (ball z δ))∧
 (∀(i j:Option (Fin qD)) (p:vH),sewnProj qx p∈qB i∩qB j→qN t i j 0 (sewnProj qx p)*qo t j p=
   qo t i p):=by
 have h1:∀(i:Option (Fin qD)) (a b:Fin 2) (z:Z),(z:wG)∈vH→vF z∈qB i→∃δ:O,0<δ∧zA
   (tM (qo t i) a b) (ball z δ):=by
  intro i a b z ar r;have av:z∈qg:=(qh z).mp ar;obtain⟨Y,Q,b3⟩:=sN.mp qr z av
  have e:∀(δ:O) (M:qK),0<δ→δ≤Y→(∀w∈ball z δ,∀H:(w:wG)∈vH,qo t i ⟨(w:wG),H⟩=M)→∃bk:O,0<bk∧zA
    (tM (qo t i) a b) (ball z bk):=
   fun δ M b4 b5 ae=>⟨δ,b4,(zY (M a b)).congr fun w H=>by
    have aV:(w:wG)∈vH:=(qh w).mpr (b3 (zP b5 H))
    simp[chartEval,aV,ae w H aV]⟩
  cases i with
  | some k=>
   by_cases J:z∈vD k
   · have hA:sB (vD k):=(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
     obtain⟨y,o,D⟩:=sN.mp hA z J
     exact e (min Y y) (qj t k) (sP Q o) (yL _ _) fun w H _=> if_pos ⟨w,D (zP (yM _ _) H),rfl⟩
   ·
    have b7:z∈vC k:=by
     obtain⟨w,H,bl⟩:=r;rw[qa (qe k H),qa av,qM]at bl
     rcases bl with h | ⟨j,u,hu,e1,e2⟩ | ⟨j,u,hu,_,e2⟩
     · cases yE (tG val h);exact H
     · exfalso;have bm:w=u:=yE e1;subst bm
       have aj:j=k:=by
        by_contra ad;have:=qi (p:=(j,true)) (q:=(k,true)) (fun h=>ad (tG Prod.fst h)) hu.2
        have:‖w-qc k‖<1/2:=H.2;dsimp[qO]at*;linarith
       subst aj;exact J ((yE e2)▸qk j H)
     · exfalso;have:w=ql j u:=yE e2
       have ha:w∈vD j:=(Eq.subst (motive:=(· ∈vD j)) this.symm (qk j hu))
       have:=qi (p:=(j,false)) (q:=(k,true)) (by intro h;cases h) ha.2
       have:‖w-qc k‖<1/2:=H.2;dsimp[qO]at*;linarith
    have hA:sB (vC k):=(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
    obtain⟨y,o,D⟩:=sN.mp hA z b7
    exact e (min Y y) 1 (sP Q o) (yL _ _) fun w H _=>
     if_neg (by
      rintro⟨u,hu,ax⟩;cases yE ax;have b8:=D (zP (yM _ _) H)
      have:=qi (p:=(k,false)) (q:=(k,true)) (by intro h;cases h) hu.2
      have:‖w-qc k‖<1/2:=b8.2;dsimp[qO]at*;linarith)
  | none=>
   by_cases bn:∃b:Bool,∃k:Fin qD,uI b k z
   · rcases bn with⟨b,k,b9⟩
     have ho:sB {w:Z|uI b k w}:=(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
     obtain⟨y,o,D⟩:=sN.mp ho z b9;cases b with
     | true=>
      exact e (min Y y) (qd t k) (sP Q o) (yL _ _) fun w H _=>pr t k (D (zP (yM _ _) H)) _ rfl
     | false=>
      exact e (min Y y) (qj t k) (sP Q o) (yL _ _) fun w H _=>ps t k (D (zP (yM _ _) H)) _ rfl
   · have a1:∀q:qU,qv q.1^2/q7<‖z-qO q‖:=fun⟨k,b⟩=>by
      have bo:q3 k<‖z-qO (k,b)‖:=by cases b<;>[exact(av k).1;exact(av k).2]
      have cb:qv k^2/q7≤‖z-qO (k,b)‖:=not_lt.mp fun cc=>bn ⟨b,k,bo,cc⟩
      refine lt_of_le_of_ne cb fun ae=> ?_
      obtain⟨p,hp,am⟩:=r;rw[qa av,qM]at hp;have ay:=qE k
      have a2:qv k^2≠0:=pow_ne_zero 2 (wS (yQ (qn k).1 (qn k).2.1))
      have af:q7≠0:=(by unfold q7;norm_num);have bp:qv k^2/(qv k^2/q7)=q7:=by rw[div_div_cancel₀ a2]
      rcases hp with rfl | ⟨j,u,hu,ep,ez⟩ | ⟨j,u,hu,ez,ep⟩
      · cases b
        · have:=(am k z rfl).1;dsimp[qO]at ae;linarith
        · have:=(am k z rfl).2;dsimp[qO]at ae;linarith
      · have br:ql j u=z:=(yE ez).symm;have ha:z∈vD j:=(Eq.subst (motive:=(· ∈vD j)) br (qk j hu))
        have bb:(j,false)=(k,b):=by by_contra ad;have:=qi ad ha.2;linarith
        rcases dG bb with⟨rfl,rfl⟩
        have ct:=(am j u ep).2;have bc:‖u-qc j‖≠0:=wS (yQ (qn j).1 hu.1)
        have az:‖z-qf j‖=qv j^2/‖u-qc j‖:=by rw[←br,uy,sQ,ue]
        have aA:qv j^2/q7=‖z-qf j‖:=ae;rw[←aA]at az
        have:‖u-qc j‖=q7:=by
         have h1:=tG (fun x=>x*‖u-qc j‖*q7) az;field_simp[af,bc]at h1
         nlinarith[sq_pos_of_ne_zero a2]
        linarith
      · have:u=z:=(yE ez).symm;subst this
        have bb:(j,true)=(k,b):=by by_contra ad;have:=qi ad hu.2;linarith
        rcases dG bb with⟨rfl,rfl⟩
        have bd:=(am j (ql j u) ep).1;have aA:qv j^2/q7=‖u-qc j‖:=ae
        rw[uy,sQ,ue,←aA,bp]at bd;linarith
     have ho:sB (⋂ q:qU,{w:Z|qv q.1^2/q7<‖w-qO q‖}):= isOpen_iInter_of_finite fun q=>
       yJ zM (zN.sub zM).norm
     obtain⟨y,o,D⟩:=sN.mp ho z (Set.mem_iInter.mpr a1)
     exact e (min Y y) 1 (sP Q o) (yL _ _) fun w H _=>
      q2 t _ fun b k u ax hu=>by
       cases yE ax;have bs:=Set.mem_iInter.mp (D (zP (yM _ _) H)) (k,b)
       have cd:qv k^2/q7<‖w-qO (k,b)‖:=bs;have bt:‖w-qO (k,b)‖<qv k^2/q7:=hu.2;linarith
 have h2:∀(i:Option (Fin qD)) (a b:Fin 2),sewnInfty qx∈qB i→∃δ:O,0<δ∧zA
   (inftyChartEval (qo t i) a b) (ball 0 δ):=by
  intro i a b r;cases i with
  | some k=>
   exfalso;rcases r with⟨w,H,ae⟩
   rw[qa (qe k H)]at ae;rcases (qM _ _).mp ae with h | ⟨_,_,_,_,e2⟩ | ⟨_,_,_,e1,_⟩
   · exact gO w (tG val h).symm
   · exact gO _ e2
   · exact gO _ e1
  | none=>
   let B:O:=1000*((ud:O)+2)+2;have ce:0<B:=by unfold B ud;norm_num
   refine⟨B⁻¹,rQ.mpr ce,(zY ((1:qK) a b)).congr fun ζ bu=> ?_⟩;rw[rZ,wM]at bu;unfold inftyChartEval
   by_cases h0:ζ=0
   · rw[if_pos h0];rw[q2 t _ fun _ _ w h _=>elim (infty_ne_coe w h)]
   · rw[if_neg h0];have a1:B<‖ζ⁻¹‖:=by rw[sS];exact lt_inv_of_lt_inv₀ (rD.mpr h0) bu
     have an:∀k:Fin qD,(1:O)<‖ζ⁻¹-qf k‖∧(1:O)<‖ζ⁻¹-qc k‖:=fun k=>by
       have ⟨cp,cn⟩:=q9 k;have tp:=zQ ζ⁻¹ (qf k) 0;have tn:=zQ ζ⁻¹ (qc k) 0
       simp only[sub_zero]at tp tn;exact⟨by dsimp[B]at a1;linarith,by dsimp[B]at a1;linarith⟩
     have ar:((ζ⁻¹:Z):wG)∈vH:=(qh ζ⁻¹).mpr fun k=>
       ⟨yQ (zS (qF k) (by norm_num)) (an k).1,
        yQ (zS (qF k) (by norm_num)) (an k).2⟩
     have bv:qo t none ⟨((ζ⁻¹:Z):wG),ar⟩=1:=q2 t _ fun b k w he H=>by
       cases yE he;have ay:=qE k;have a4:‖ζ⁻¹-qO (k,b)‖<qv k^2/q7:=H.2
       have cw:qv k^2/q7<1/2:=by
        have bw:=qE k;have hm:=q6 k;have a2:0<qv k:=yQ (qn k).1 (qn k).2.1
        rw[div_lt_iff₀ (lt_trans a2 bw.1)];nlinarith
       cases b<;>(dsimp[qO]at a4;linarith[(an k).1,(an k).2])
     simp[chartEval,ar,bv]
 have h3:∀(i:Option (Fin qD)) (p:vH),∃g:oi,g∈oF∧g.1=qo t i p:=by
  intro i p
  have hd:(qo t i p).det=1:=by
   cases i with
   | none=>
    simp only[qo];split_ifs with h h'
    · have hm:=(qY ht (choose h)).1;have:=tG Matrix.det hm
      rw[det_mul,uc ht,cA,det_one]at this;exact this
    · exact uc ht _
    · exact det_one
   | some k=>
    simp only[qo];split_ifs<;>[exact uc ht _;exact det_one]
  exact⟨uP _ hd,hd,rfl⟩
 have h4:∀(i j:Option (Fin qD)) (p:vH),sewnProj qx p∈qB i∩qB j→qN t i j 0 (sewnProj qx p)*qo t j p=
   qo t i p:=by
  have aa:∀(k:Fin qD) (p:vH),sewnProj qx p∈qB none∩qB (some k)→qN t none (some k) 0 (sewnProj qx p)*
    qo t (some k) p=qo t none p:=by
   intro k p hx
   have bx:∀z:Z,uY t 0 k z=qd t k:=fun z=>by
    unfold uY;split_ifs
    · simp only[Pi.zero_apply,zero_mul]
      have:(!![(1:Z),0;0,1]:qK)=1:=by ext a b;fin_cases a<;>fin_cases b<;>rfl
      rw[this,cA]
    · rfl
   rcases u8 k hx with⟨z,hz,be⟩ | ⟨w,bf,a4,bg⟩
   · rw[←be,(u2 t k 0 hz).1,bx z];have J:z∈vD k:=⟨yQ (yQ (qn k).2.1 (qE k).1) hz.1,hz.2⟩
     rw[qa (qm k J),qM]at be;rcases be with rfl | ⟨j,u,hu,e1,_⟩ | ⟨j,u,hu,ep,ez⟩
     · have hs:qo t (some k) (qp z (qm k J))=qj t k:= if_pos ⟨z,J,rfl⟩
       have hn:qo t none (qp z (qm k J))=1:=q2 t _ fun b j v ch hv=>by
         cases yE ch;have ay:=qE j;by_cases he:(k,false)=(j,b)
         · rcases dG he with⟨rfl,rfl⟩;dsimp[uI,qO]at hv;linarith[hz.1]
         · have:=qi he (show‖z-qO (k,false)‖<1/2 from J.2);linarith[hv.2]
       rw[hs,hn,(qY ht k).2]
     · exfalso;have:z=u:=yE e1;subst this
       have:=qi (p:=(k,false)) (q:=(j,true)) (by intro h;cases h) J.2
       have:‖z-qc j‖<1/2:=hu.2;dsimp[qO]at*;linarith
     · have az:z=ql j u:=yE ez
       have aj:j=k:=by
        by_contra ad;have ha:=az▸qk j hu
        have:=qi (p:=(j,false)) (q:=(k,false)) (fun h=>ad (tG Prod.fst h)) ha.2
        have:‖z-qf k‖<1/2:=J.2;dsimp[qO]at*;linarith
       subst aj
       have hs:qo t (some j) p=1:= if_neg (by
        rintro⟨v,hv,ci⟩;have:u=v:=yE (ep.symm.trans ci);subst this
        have:=qi (p:=(j,false)) (q:=(j,true)) (by intro h;cases h) hv.2
        have:‖u-qc j‖<1/2:=hu.2;dsimp[qO]at*;linarith)
       have bh:‖u-qc j‖<qv j^2/q7:=by
        have af:0<q7:=(by unfold q7;norm_num);have cj:0<‖u-qc j‖:=yQ (qn j).1 hu.1
        have bd:=hz.1;rw[az,uy,sQ,ue,lt_div_iff₀ cj]at bd;rw[lt_div_iff₀ af];linarith
       have hn:qo t none p=qd t j:=pr t j ⟨hu.1,bh⟩ p ep;rw[hs,hn,cB]
   · have bB:=uz k bf a4;rw[←bg];simp only[qN,bB,↓reduceDIte,one_mul]
     have d:w∈vC k:=⟨yQ (yQ (qn k).2.1 (qE k).1) bf,a4⟩;rw[qa (qe k d),qM]at bg
     rcases bg with rfl | ⟨j,u,hu,e1,ep⟩ | ⟨j,u,hu,_,e2⟩
     · have hs:qo t (some k) (qp w (qe k d))=1:= if_neg (by
        rintro⟨v,hv,aH⟩;cases yE aH;have:=qi (p:=(k,false)) (q:=(k,true)) (by intro h;cases h) hv.2
        dsimp[qO]at this;linarith)
       have hn:qo t none (qp w (qe k d))=1:=q2 t _ fun b j v aH hv=>by
         cases yE aH;have ay:=qE j;by_cases he:(k,true)=(j,b)
         · rcases dG he with⟨rfl,rfl⟩;dsimp[uI,qO]at hv;linarith
         · have:=qi he (show‖w-qO (k,true)‖<1/2 from d.2);linarith[hv.2]
       rw[hs,hn]
     · have:w=u:=yE e1;subst this
       have aj:j=k:=by
        by_contra ad;have:=qi (p:=(j,true)) (q:=(k,true)) (fun h=>ad (tG Prod.fst h)) hu.2
        dsimp[qO]at this;linarith
       subst aj;have ag:ql j w∈vD j:=qk j d
       have ak:‖ql j w-qf j‖<qv j^2/q7:=by
        have af:0<q7:=(by unfold q7;norm_num);rw[uy,sQ,ue]
        exact div_lt_div_of_pos_left (wP (yQ (qn j).1 (qn j).2.1)) af bf
       rw[show qo t (some j) p=qj t j from if_pos ⟨ql j w,ag,ep⟩,ps t j ⟨ag.1,ak⟩ p ep]
     · exfalso;have:w=ql j u:=yE e2
       have ha:w∈vD j:=(Eq.subst (motive:=(· ∈vD j)) this.symm (qk j hu))
       have:=qi (p:=(j,false)) (q:=(k,true)) (by intro h;cases h) ha.2;dsimp[qO]at this;linarith
  intro i j p hx;cases i with
  | none=>
   cases j with
   | none=>exact cA _
   | some k=>exact aa k p hx
  | some k₁=>
   cases j with
   | none=>
    have ck:=aa k₁ p ⟨hx.2,hx.1⟩
    have a6:=(pS t ht).cocycle_mul (some k₁) none (some k₁) (sewnProj qx p) ⟨⟨hx.1,hx.2⟩,hx.1⟩
    have aJ:=(pS t ht).cocycle_refl (some k₁) (sewnProj qx p) hx.1
    change qN t (some k₁) none 0 (sewnProj qx p)*qN t none (some k₁) 0 (sewnProj qx p)=
     qN t (some k₁) (some k₁) 0 (sewnProj qx p)at a6
    change qN t (some k₁) (some k₁) 0 (sewnProj qx p)=1 at aJ;rw[←ck,←cC,a6,aJ,cA]
   | some k₂=>
    by_cases he:k₁=k₂
    · subst he;exact cA _
    · rw[uC he]at hx;exact elim hx
 have h5:∀(i:Option (Fin qD)) (k:Fin qD) (w:Z) (H:(w:wG)∈vH) (hz:(qx.sew k w:wG)∈vH),w∈vC k→
  sewnProj qx ⟨(w:wG),H⟩∈qB i→
  qo t i ⟨(qx.sew k w:wG),hz⟩=qo t i ⟨(w:wG),H⟩*(pd t ht k).1:=by
  intro i k w H hz d r;have J:ql k w∈vD k:=qk k d;cases i with
  | some j=>
   have aj:j=k:=by
    by_contra ad
    have a7:sewnProj qx ⟨(w:wG),H⟩∈qB (some j)∩qB (some k):=⟨r,w,d,by rw[qa (qe k d)];rfl⟩
    rw[uC ad]at a7;exact a7
   subst aj;have hl:qo t (some j) ⟨(ql j w:wG),hz⟩=qj t j:= if_pos ⟨ql j w,J,rfl⟩
   have hr:qo t (some j) ⟨(w:wG),H⟩=1:= if_neg (by
    rintro⟨v,hv,aH⟩;cases yE aH;have:=qi (p:=(j,false)) (q:=(j,true)) (by intro h;cases h) hv.2
    have:‖w-qc j‖<1/2:=d.2;dsimp[qO]at*;linarith)
   change qo t (some j) ⟨(ql j w:wG),hz⟩=_;rw[hl,hr,cA];rfl
  | none=>
   rcases u8 k ⟨r,w,d,by rw[qa (qe k d)];rfl⟩with
    ⟨z,hz_r,a5⟩ | ⟨u,hu1,bt,bi⟩
   · have b0:z=ql k w:=o2 k hz_r (by
       have:z=ql k w:=by
        have ag:z∈vD k:=⟨yQ (yQ (qn k).2.1 (qE k).1) hz_r.1,hz_r.2⟩
        have a8:vF z=vF (ql k w):=by rw[a5,up k d,qa (qe k d)];rfl
        rw[qa (qm k ag),qa (qm k J),qM]at a8;have a5:=a8
        rcases a5 with h | ⟨l,v,hv,e1,_⟩ | ⟨l,v,hv,e2,_⟩
        · exact yE (tG val h)
        · exfalso;cases yE e1;have:=qi (p:=(k,false)) (q:=(l,true)) (by intro h;cases h) ag.2
          have:‖z-qc l‖<1/2:=hv.2;dsimp[qO]at*;linarith
        · exfalso;have ah:=yE e2;have:=qi (p:=(k,false)) (q:=(l,true)) (by intro h;cases h) J.2
          have:‖ql k w-qc l‖<1/2:=ah.symm▸hv.2;dsimp[qO]at*;linarith
       exact this▸hz_r) (by rw[a5,up k d,qa (qe k d)];rfl)
     have bj:‖w-qc k‖<qv k^2/q7:=by
      have af:0<q7:=(by unfold q7;norm_num);have aV:0<‖w-qc k‖:=yQ (qn k).1 d.1;have h1:=b0▸hz_r.1
      rw[uy,sQ,ue,lt_div_iff₀ aV]at h1;rw[lt_div_iff₀ af];linarith
     have hl:qo t none ⟨(ql k w:wG),hz⟩=1:=q2 t _ fun b l v he hv=>by
       have ah:=yE he;have ay:=qE l;by_cases hq:(k,false)=(l,b)
       · rcases dG hq with⟨rfl,rfl⟩;dsimp[uI,qO]at hv;rw[←ah,←b0]at hv
         linarith[hz_r.1]
       · have:=qi hq (show‖ql k w-qO (k,false)‖<1/2 from J.2);rw[ah]at this;linarith[hv.2]
     have hr:qo t none ⟨(w:wG),H⟩=qd t k:=pr t k ⟨d.1,bj⟩ _ rfl;change qo t none ⟨(ql k w:wG),hz⟩=_
     rw[hl,hr];exact((qY ht k).2).symm
   · have ax:u=w:=by
      have b2:u∈vC k:=⟨yQ (yQ (qn k).2.1 (qE k).1) hu1,bt⟩
      have a9:vF u=vF w:=(by rw[bi,qa (qe k d)];rfl);rw[qa (qe k b2),qa (qe k d),qM]at a9
      have bi:=a9;rcases bi with h | ⟨l,v,hv,_,e2⟩ | ⟨l,v,hv,_,e2⟩
      · exact yE (tG val h)
      · exfalso;have ah:=yE e2;have ha:=(Eq.subst (motive:=(· ∈vD l)) ah.symm (qk l hv))
        have:=qi (p:=(l,false)) (q:=(k,true)) (by intro h;cases h) ha.2
        have:‖w-qc k‖<1/2:=d.2;dsimp[qO]at*;linarith
      · exfalso;have ah:=yE e2;have ha:=(Eq.subst (motive:=(· ∈vD l)) ah.symm (qk l hv))
        have:=qi (p:=(l,false)) (q:=(k,true)) (by intro h;cases h) ha.2
        have:‖u-qc k‖<1/2:=b2.2;dsimp[qO]at*;linarith
     subst ax
     have ak:‖ql k u-qf k‖<qv k^2/q7:=by
      have af:0<q7:=(by unfold q7;norm_num);rw[uy,sQ,ue]
      exact div_lt_div_of_pos_left (wP (yQ (qn k).1 (qn k).2.1)) af hu1
     have hl:qo t none ⟨(ql k u:wG),hz⟩=qj t k:=ps t k ⟨J.1,ak⟩ _ rfl
     have hr:qo t none ⟨(u:wG),H⟩=1:=q2 t _ fun b l v he hv=>by
       cases yE he;have ay:=qE l;by_cases hq:(k,true)=(l,b)
       · rcases dG hq with⟨rfl,rfl⟩;dsimp[uI,qO]at hv;linarith
       · have:=qi hq (show‖u-qO (k,true)‖<1/2 from d.2);linarith[hv.2]
     change qo t none ⟨(ql k u:wG),hz⟩=_;rw[hl,hr,cA];rfl
 exact⟨⟨qo t,h1,h2,fun i p _=>h3 i p,h4,h5⟩,⟨qo t,fun i a b z ar r=>h1 i a b z ar r.2,
   fun i a b r=>h2 i a b r.2,fun i p _=>h3 i p,
   fun i j p hx=>h4 i j p ⟨hx.1.2,hx.2.2⟩,
   fun i k w H hz d r=>h5 i k w H hz d r.2⟩,h1,h4⟩
private lemma oN{F:(Fin 1→Z) ×Z→Z}{d:Z}{e:O}(i:0<e)(hd:zA F (ball (0,d) e)):
 zA (fun z=>sA Z F (0,z) (fun _=>1,0)) (ball d e):=by
 let r:=e/2;have hr:=yT i;let P:=2*pi;have hP:=two_pi_pos
 have hm:∀{w z:Z},‖w‖<e→z∈ball d e→((fun _:Fin 1=>w),z)∈ball (0,d) e:=fun hw l=>
  rZ.mpr (by rw[Prod.dist_eq];exact max_lt ((dist_pi_lt_iff i).mpr fun _=>by simpa using hw) l)
 have hs:∀t,‖xS 0 r t‖<e:=fun t=>by rw[norm_circleMap_zero,wK hr];exact fM i
 let c:O→Z:=fun t=>(P*I)⁻¹*(deriv (xS 0 r) t*(xS 0 r t^2)⁻¹)
 have o:Continuous c:=zM.mul ((((aS 0 r).mul zM).congr
  fun t=>(deriv_circleMap 0 r t).symm).mul (((aS 0 r).pow 2).inv₀
   fun _=>pow_ne_zero 2 (circleMap_ne_center hr.ne')))
 let g:O→Z→Z:=fun t z=>c t*F (fun _=>xS 0 r t,z)
 let S:ℕ→Z→Z:=fun n z=>∑ k∈range (n+1),((P/(n+1):O):Z)*g (k*(P/(n+1))) z
 refine TendstoLocallyUniformlyOn.differentiableOn (F:=S) (φ:=atTop) ?_
  (tK fun n=>DifferentiableOn.fun_sum fun k _=>((hd.comp ((zY _).prodMk differentiableOn_id)
    fun _=>hm (hs _)).const_mul _).const_mul _) yH
 rw[tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball];intro K hK ag
 have ah:tA (fun p:O×Z=>g p.1 p.2) (Icc 0 P×ˢ K):=(o.comp aO).continuousOn.mul (hd.continuousOn.comp
   ((continuous_pi fun _=>(aS 0 r).comp aO).prodMk aP).continuousOn
   fun p hp=>hm (hs p.1) (hK hp.2))
 refine Metric.tendstoUniformlyOn_iff.mpr fun y D=>Filter.eventually_atTop.mpr ?_
 obtain⟨α,H,J⟩:=Metric.uniformContinuousOn_iff.mp
  ((aN.prod ag).uniformContinuousOn_of_continuous ah) (y/(P+1)) (div_pos D (by positivity))
 obtain⟨N,hN⟩:=exists_nat_gt (P/α);refine⟨N,fun n hn z l=> ?_⟩
 let h:=P/(n+1);have hh:0<h:=div_pos hP (by positivity)
 have al:h<α:=(wH (by positivity)).mpr (cD α _▸(wH H).mp
  (yQ hN (by linarith[show(N:O)≤n by exact_mod_cast hn]:(N:O)<n+1)))
 have Q:Continuous (fun t=>g t z):=o.mul (hd.continuousOn.comp_continuous
  ((continuous_pi fun _=>aS 0 r).prodMk zM) fun t=>hm (hs t) (hK l))
 have ai:sA Z F (0,z) (fun _=>1,0)=∫ t in (0:O)..P,g t z:=by
  have he:∀w,‖w‖<e→HasDerivAt (F ∘ fun u=>(fun _=>u,z))
   (sA Z F (fun _=>w,z) (fun _=>1,0)) w:=fun w hw=>
   (hd.differentiableAt (yH.mem_nhds (hm hw (hK l)))).hasFDerivAt.comp_hasDerivAt w
    (((ContinuousLinearMap.pi fun _:Fin 1=>ContinuousLinearMap.id Z Z).hasDerivAt (x:=w)).prodMk
     (dU w z))
  have Y:=(Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
   yH (fun u J=>zS (eA.mp J) (fM i))
   (fun u J=>(he u (by simpa using J)).differentiableAt.differentiableWithinAt)
   (yG hr)).trans (he 0 (by rwa[gC])).deriv
  rw[show(fun _:Fin 1=>(0:Z))=0 from rfl]at Y
  rw[←Y,circleIntegral];simp only[P,sub_zero,smul_eq_mul,←intervalIntegral.integral_const_mul]
  exact integral_congr fun t _=>by
   simp only[g,c,P,Function.comp_apply];push_cast;simp only[mul_assoc];rfl
 have aj:(∫ t in (0:O)..P,g t z)-S n z=
  ∑ k∈range (n+1),∫ t in (k*h)..((k+1:ℕ)*h),(g t z-g (k*h) z):=by
  have j:= intervalIntegral.sum_integral_adjacent_intervals (f:=fun t=>g t z) (a:=fun k:ℕ=>(k:O)*h)
   (μ:=wI) (n:=n+1) fun k _=>Q.intervalIntegrable _ _
  rw[Nat.cast_zero,zero_mul,show((n+1:ℕ):O)*h=P by
   push_cast;exact mul_div_cancel₀ P (by positivity)]at j
  rw[←j,←sum_sub_distrib];refine dF fun k _=> ?_
  rw[intervalIntegral.integral_sub (Q.intervalIntegrable _ _) intervalIntegrable_const,
   intervalIntegral.integral_const];simp[h,add_mul,real_smul]
 rw[yK,ai,aj]
 refine zS (norm_sum_le _ _) (zS (sum_le_sum fun k hk=> ?_) (show ∑ _k∈range (n+1),h*(y/(P+1))<y by
   simp only[Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,h];push_cast
   rw[mul_div_cancel₀ P (by positivity),mul_div_left_comm];exact mul_lt_of_lt_one_right D
    ((div_lt_one (by linarith)).mpr (by linarith))))
 have au:((k:O)+1)*h≤P:=by
  have:(k:O)+1≤n+1:=by exact_mod_cast mem_range.mp hk
  simpa[h,mul_div_cancel₀ P (by positivity:(n:O)+1≠0)]using zG this hh.le
 rw[Nat.cast_add_one,show h*(y/(P+1))=(y/(P+1))* |((k:O)+1)*h-k*h| by
  rw[show((k:O)+1)*h-k*h=h by ring,abs_of_pos hh];ring]
 refine bI fun t ht=> ?_
 obtain⟨t1,t2⟩:=Set.uIoc_of_le (by linarith:(k:O)*h≤(k+1)*h)▸ht;have k0:0≤(k:O)*h:=by positivity
 rw[←yK];exact(J (t,z) ⟨⟨by linarith,by linarith⟩,l⟩ (k*h,z) ⟨⟨k0,by linarith⟩,l⟩
  (by
   simp[Prod.dist_eq,dist_eq,abs_of_pos (sub_pos.mpr t1),
   H,show t-k*h<α by linarith])).le
private def qz(A:qK):qK:= !![A 1 1, -A 0 1; -A 1 0,A 0 0]
private lemma pH{A:qK}(d:A.det=1):A*qz A=1∧qz A*A=1:=by
 rw[wC]at d
 constructor<;>(ext a b;fin_cases a<;>fin_cases b<;>
  (simp only[qz,mul_apply,one_apply,sum_univ_two,of_apply,
   cons_val',cons_val_zero,cons_val_one,cons_val_fin_one,
   zero_eta,mk_one,isValue]
   split_ifs<;>first | contradiction | linear_combination d | linear_combination))
private lemma op(gF y:Fin 2→ Fin 2→Z→Z)(v₀:pg)(c:Z) {d:O} (j:0<d)
 (Y:∀p q:Fin 2,∃i>0,zA (gF p q) (ball c i))
 (ht:∀p q:Fin 2,∃i>0,zA (y p q) (ball c i)):
 ∃i:O,0< i∧i≤d∧∀r:Fin 2,zA (fun w=>(qz (of (fun p q=>gF p q w)*
   of (fun p q=>y p q w))).mulVec v₀ r) (ball c i):=by
 choose l e H using Y;choose o h J using ht
 let i:O:=min d (min (min (min (l 0 0) (l 0 1)) (min (l 1 0) (l 1 1)))
  (min (min (o 0 0) (o 0 1)) (min (o 1 0) (o 1 1))))
 have Q:0< i:=sP j (sP (sP (sP (e 0 0) (e 0 1)) (sP (e 1 0) (e 1 1)))
  (sP (sP (h 0 0) (h 0 1)) (sP (h 1 0) (h 1 1))))
 have D:∀p q:Fin 2,zA (fun w=>(of (fun a b=>gF a b w)*of (fun a b=>y a b w)) p q)
  (ball c i):=fun p q=>by
  simp only[mul_apply,of_apply]
  exact DifferentiableOn.sum (u:=(Finset.univ:Finset (Fin 2))) fun s _=>
   ((H p s).mono (zP (by
    fin_cases p<;>fin_cases s<;>exact yP (yM _ _) (yP (yL _ _) (by simp))))).mul
   ((J s q).mono (zP (by
    fin_cases s<;>fin_cases q<;>exact yP (yM _ _) (yP (yM _ _) (by simp)))))
 refine⟨i,Q,yL _ _,fun r=> ?_⟩
 have hi:∀q:Fin 2,zA (fun w=>qz (of (fun a b=>gF a b w)*
   of (fun a b=>y a b w)) r q*v₀ q) (ball c i):=fun q=>by
  refine(?_:zA _ (ball c i)).mul (zY (v₀ q))
  fin_cases r<;>fin_cases q<;>simp only[qz,of_apply,cons_val_zero,cons_val_one,
    cons_val_fin_one,zero_eta,mk_one,isValue]
  · exact D 1 1
  · exact(D 0 1).neg
  · exact(D 1 0).neg
  · exact D 0 0
 simp only[mulVec,dotProduct,sum_univ_two];exact(hi 0).add (hi 1)
private lemma kC{A:qK}(d:A.det=1):(qz A).det=1:=by rw[wC]at d ⊢;dsimp[qz];linear_combination d
private lemma p5(A B:qK):qz (A*B)=qz B*qz A:=by
 ext a b;fin_cases a<;>fin_cases b<;>(simp[qz,mul_apply,sum_univ_two];ring)
private lemma qQ{f:Z→Z}{U:aB}(i:sB U)(j:zA f U):zD aD (fun w:Z=>wF (f w)) U:=by
 have h:zD aD f U:=(j.contDiffOn i).restrict_scalars O
 have d:zD aD (fun w=>(f w).re) U:=reCLM.contDiff.comp_contDiffOn h
 have e:zD aD (fun w=>(f w).im) U:= imCLM.contDiff.comp_contDiffOn h;exact(d.mul d).add (e.mul e)
private lemma o5(t:O){M cE:O}(hM:1≤M)(aA:0<cE)(ar:4*pi*log M/log (1/(16*qs))<5*cE)(F:ut qg)
 (ak:∀(k:Fin qD),k.1≠0→∀w∈vC k,∃c:Z,c≠0∧F.li (ql k w)=c•(qd t k).mulVec (F.li w))
 (J:tB F.ey qA)
 (ρ0:Z→O) (Q:zD 2 ρ0 (vC qb))
 (ac:∀w∈vC qb,|ρ0 w| ≤log M)
 (ab:∀w∈vC qb, -(cE*F.ey w)≤um ρ0 w)
 (g0:Z→O) (e:∀z∈qA,g0 z=cE*F.ey z)
 (y:∀w∈vC qb,g0 w=cE*F.ey w+um (fun u=>uS ‖u-qc qb‖*ρ0 u) w)
 (i:∀z∈vD qb,g0 z=(qs^2/‖z-qf qb‖^4)*(cE*F.ey (qq qb z)+um (fun u=>uS ‖u-qc qb‖*ρ0 u) (qq qb z))):
 tB g0 vE∧0<∫ z in vE,g0 z:=by
 let f0:Z→O:=(fun u=>uS ‖u-qc qb‖*ρ0 u);let H0:Z→O:=fun w=>cE*F.ey w+um f0 w
 have aH:sB (vC qb):=(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
 have al:zD 2 f0 (vC qb):=ContDiffOn.mul (fun w j=>((pZ.contDiffAt.of_le (yZ)).comp w (uw (n:=2)
    (xU.mpr fun h=>by
     have h1:q3 qb<‖w-qc qb‖:=j.1;rw[show w=qc qb from h,cH,gC]at h1
     linarith[(qn qb).1]))).contDiffWithinAt) Q
 have am:zA (qq qb) (vD qb):=fun z l=>
  ((zW (qc qb)).add ((zW (uD qb)).div (differentiableAt_id.sub (zW _)) (xU.mpr fun h=>by
    have h1:q3 qb<‖z-qf qb‖:=l.1;rw[show z=qf qb from h,cH,gC]at h1
    linarith[(qn qb).1]))).differentiableWithinAt
 have ae:tA H0 (vC qb):=(yA.mul (F.ec.mono (qe qb))).add (pR aH al)
 have af:uk<1/4:=(by unfold uk;norm_num);have D:4*qs<uk:=by unfold qs uk;norm_num
 have d:∀{r:O},4*qs≤r→ r≤1/4→q3 qb<r∧r<1/2:=fun h1 h2=>⟨by
   rw[show q3 qb=2*qs from if_pos rfl];linarith[qP],
   by linarith⟩
 have av:(5:O)≤∫ z in qA,F.ey z:=kg t F J ak
 have ⟨Y,an⟩:=kO (E0:=fun w=>cE*F.ey w) (ρ0:=ρ0) hM (yA.mul (F.ec.mono (qe qb)))
  (fun w j=>sF aA.le (F.en w (qe qb j)))
  Q ac ab
 let ai:aB:={z:Z|uk<‖z-qf qb‖∧‖z-qf qb‖<1/4};let AposCl:aB:={z:Z|uk≤‖z-qf qb‖∧‖z-qf qb‖≤1/4}
 let aa:aB:={w:Z|uk<‖w-qc qb‖∧‖w-qc qb‖<1/4};let ao:aB:={w:Z|4*qs<‖w-qc qb‖∧‖w-qc qb‖<uk}
 have hK:IsCompact AposCl:=(zL (qf qb) (1/4)).of_isClosed_subset
   ((isClosed_le zM (zN.sub zM).norm).inter (isClosed_le (zN.sub zM).norm zM))
   (fun z l=>by rw[eA,yK];exact l.2)
 have o:AposCl⊆vD qb:=fun z l=>d (yP D.le l.1) l.2
 have aJ:tA (fun z=>(qs^2/‖z-qf qb‖^4)*H0 (qq qb z))
  AposCl:=
  (yA.div (((zN.sub zM).norm.pow 4).continuousOn) (fun z l=>pow_ne_zero 4 (wS (zR u9 l.1)))).mul
   (ae.comp (am.continuousOn.mono o) fun z l=>q1 qb (o l))
 have aU:tC ai:=((yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)).measurableSet
 have ap:tC aa:=((yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)).measurableSet
 have aq:(∫ z in ai,g0 z)=∫ w in ao,H0 w:=(xQ aU fun z l=> i z (o ⟨l.1.le,l.2.le⟩)).trans
    (oB (ae.mono fun w j=>d j.1 (yP j.2 af.le)))
 have aw:=Y.mono_set (s:=ao) fun w j=>⟨j.1,yQ j.2 af⟩
 have aj:=Y.mono_set (s:=aa) fun w j=>⟨yQ D j.1,j.2⟩
 have H:tB g0 vE:=by
  have aV:tB g0 qA:=IntegrableOn.congr_fun (J.const_mul cE) (fun z l=>(e z l).symm) un
  have a0:tB g0 AposCl:=(aJ.integrableOn_compact hK).congr_fun (fun z l=>(i z (o l)).symm)
    ((isClosed_le zM (zN.sub zM).norm).inter (isClosed_le (zN.sub zM).norm zM)).measurableSet
  have a1:tB g0 aa:=aj.congr_fun (fun w j=>(y w (d (yQ D j.1).le j.2.le)).symm) ap
  refine((aV.union a0).union a1).mono_set fun z l=> ?_
  have ax:uk≤‖z-qf qb‖∧uk<‖z-qc qb‖:=by
   have h0:qv qb≤_∧qv qb<_:=l qb;rwa[show qv qb=uk from if_pos rfl]at h0
  by_cases hp:‖z-qf qb‖<1/4
  · exact inl (inr ⟨ax.1,hp.le⟩)
  · by_cases hn:‖z-qc qb‖<1/4
    · exact inr ⟨ax.2,hn⟩
    · exact inl (inl ⟨l,not_lt.mp hp,not_lt.mp hn⟩)
 refine⟨H,?_⟩
 have ag:(∫ w in ao,H0 w)+(∫ w in aa,g0 w)=∫ w in {w:Z|4*qs<‖w-qc qb‖∧‖w-qc qb‖<1/4},H0 w:=by
  rw[setIntegral_congr_fun ap fun w j=>y w (d (lt_trans D j.1).le j.2.le),←setIntegral_union
    (eO.mpr fun w h1 h2=>not_lt.mpr h1.2.le h2.1) ap aw aj]
  refine setIntegral_congr_set (eventuallyEq_iff_exists_mem.mpr ⟨(aF (qc qb) uk)ᶜ,
    compl_mem_ae_iff.mpr (addHaar_sphere_of_ne_zero _ _ (wS u9)),
    fun w j=>propext ⟨fun h=>h.elim (fun x=>⟨x.1,yQ x.2 af⟩) (fun x=>⟨yQ D x.1,x.2⟩),
     fun⟨h1,h2⟩=>(lt_or_gt_of_ne fun he=>j (by rwa[eB,yK])).elim
       (fun h=> inl ⟨h1,h⟩) (fun h=> inr ⟨h,h2⟩)⟩⟩)
 rw[pT H,add_assoc,aq,ag,setIntegral_congr_fun un e,integral_const_mul]
 have a8:5*cE≤cE*∫ z in qA,F.ey z:=by nlinarith
 have az: -(4*pi*log M/log (1/(16*qs)))≤∫ w in {w:Z|4*qs<‖w-qc qb‖∧‖w-qc qb‖<1/4},H0 w:=by
  simpa only[neg_mul,neg_div]using an
 linarith
private lemma u6(t:O) {Idx0:Type*} (e:Idx0→ Set (vI))(a5:∀i,sB (e i)) (bd:∀x,∃i,x∈e i)
 (sc:Idx0→Idx0→vI→O)
 (a6:∀i j x,x∈e i∩e j→0<sc i j x)
 (ϕ:Idx0→vH→O)
 (hϕ_pos:∀i p,sewnProj qx p∈e i→0<ϕ i p)
 (hϕ_tr:∀i j p,sewnProj qx p∈e i∩e j→ϕ j p=sc i j (sewnProj qx p)*ϕ i p)
 (hϕ_C:∀i (z:Z) (_:z∈qg),vF z∈e i→∃δ:O,0<δ∧(∀w∈ball z δ,w∈qg)∧zD aD (fun w:Z=> @dite _ (w∈qg) (yY _)
     (fun D=>log (ϕ i (qp w D))) (fun _=>0))
    (ball z δ))
 (hϕ_inf:∀i,sewnInfty qx∈e i→∃δ:O,0<δ∧zD aD (fun ζ:Z=> @dite _ (ζ=0) (yY _) (fun _=>log (ϕ i (vG)))
    (fun _=> @dite _ (((ζ⁻¹:Z):wG)∈vH) (yY _) (fun hp=>log (ϕ i ⟨((ζ⁻¹:Z):wG),hp⟩)) (fun _=>0)))
   (ball 0 δ))
 (hϕ_sew_pos:∀i (k:Fin qD),k.1≠0→∀(w:Z) (D:w∈vC k),vF w∈e i→ϕ i (qp (ql k w) (qm k (qk k D)))=
   ϕ i (qp w (qe k D)))
 {M cE:O} (hM:1≤M) (cw:0<cE)
 (b9:4*pi*log M/log (1/(16*qs))<5*cE)
 (hϕ_sew0:∀i (w:Z) (D:w∈vC qb),vF w∈e i→ |log (ϕ i (qp (ql qb w) (qm qb (qk qb D)))/
   ϕ i (qp w (qe qb D)))| ≤log M)
 (F:ut qg)
 (de:∀(k:Fin qD),k.1≠0→∀w∈vC k,∃c:Z,c≠0∧F.li (ql k w)=c•(qd t k).mulVec (F.li w))
 (hϕ_lap:∀i,∀z∈qg,vF z∈e i→um (fun w:Z=> @dite _ (w∈qg) (yY _)
   (fun D=>log (ϕ i (qp w D))) (fun _=>0)) z=cE*F.ey z)
 (h:Idx0→vI→O)
 (aA:∀i x,x∈e i→0<h i x)
 (df:∀i j x,x∈e i∩e j→h j x=(sc i j x)^2*h i x)
 (c8:∀i,∀z∈qg,vF z∈e i→∃δ:O,0<δ∧zD aD (fun w=>h i (vF w)) (ball z δ))
 (cx:∀i,sewnInfty qx∈e i→∃δ:O,0<δ∧zD aD (fun ζ:Z=> @ite _ (ζ=0) (yY _)
    (h i (sewnInfty qx)) (h i (vF ζ⁻¹)))
   (ball 0 δ))
 (a7:Z→O)
 (cy:∀i,∀z∈qg,vF z∈e i→a7 z=um (fun w=>log (h i (vF w))) z):
 tB a7 vE∧0<∫ z in vE,a7 z:=by
 let lϕ:Idx0→Z→O:=fun i w=> @dite _ (w∈qg) (yY _) (fun D=>log (ϕ i (qp w D))) (fun _=>0)
 have hlϕ_smooth:∀i,∀z∈qg,vF z∈e i→∃δ:O,0<δ∧(∀w∈ball z δ,w∈qg∧vF w∈e i)∧zD aD (lϕ i) (ball z δ):=by
  intro i z hz ai;obtain⟨H,d,Y,J⟩:=hϕ_C i z hz ai
  have dQ:sB ((vF) ⁻¹' e i∩qg):=by
   obtain⟨V,dg,ch⟩:= isOpen_induced_iff.mp ((a5 i).preimage continuous_quot_mk)
   convert (dg.preimage continuous_coe).inter qr using 1;ext u;constructor
   · rintro⟨cP,bn⟩;refine⟨?_,bn⟩;have hm:sewnProj qx (qp u bn)∈e i:=by rwa[←qa bn]
     have dR:qp u bn∈(Quot.mk (SewRel qx)) ⁻¹' e i:=hm;rw[←ch]at dR;exact dR
   · rintro⟨el,bn⟩;refine⟨?_,bn⟩;have hm:qp u bn∈val ⁻¹' V:=el;rw[ch]at hm;change vF u∈e i
     rw[qa bn];exact hm
  obtain⟨Q,o,ak⟩:=sN.mp dQ z ⟨ai,hz⟩
  refine⟨min H Q,sP d o,fun w D=>⟨(ak (zP (yM _ _) D)).2,(ak (zP (yM _ _) D)).1⟩,
   J.mono (zP (yL _ _))⟩
 let az:vI→Idx0:=(fun x=>choose (bd x));have ax:∀x,x∈e (az x):=fun x=>cO (bd x)
 let ρ0:Z→O:=fun w=>lϕ (az (vF w)) (ql qb w) - lϕ (az (vF w)) w
 have aH:∀i,∀w∈vC qb,vF w∈e i→ρ0 w=lϕ i (ql qb w)-lϕ i w:=by
  intro i w D al;let j:=az (vF w);have di:vF w∈e j:=ax _;have aj:w∈qg:=qe qb D
  have ae:ql qb w∈qg:=qm qb (qk qb D);have bg:sewnProj qx (qp w aj)=vF w:=(qa aj).symm
  have dj:sewnProj qx (qp (ql qb w) ae)=vF w:=by rw[←qa ae,up qb D]
  have em:=hϕ_tr i j (qp w aj) (by rw[bg];exact⟨al,di⟩)
  have eo:=hϕ_tr i j (qp (ql qb w) ae) (by rw[dj];exact⟨al,di⟩)
  have bz:0<sc i j (vF w):=a6 i j _ ⟨al,di⟩;have dk:0<ϕ i (qp w aj):=hϕ_pos i _ (bg.symm▸al)
  have dl:0<ϕ i (qp (ql qb w) ae):=hϕ_pos i _ (dj.symm▸al)
  dsimp only[ρ0,lϕ];rw[dif_pos ae,dif_pos aj,dif_pos ae,dif_pos aj,bg,dj]at*
  rw[em,eo,log_mul bz.ne' dl.ne',log_mul bz.ne' dk.ne'];ring
 have y:sB (vC qb):=(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
 have am:sB (vD qb):=(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
 have ay:zD aD (ql qb) (vC qb):=((qx.sew_holo qb).contDiffOn y).restrict_scalars O
 have an:zA (qq qb) (vD qb):=fun z hz=>
  (zW (qc qb)).add ((zW (uD qb)).div (differentiableAt_id.sub (zW _)) (xU.mpr fun h=>by
     have dm:q3 qb<‖z-qf qb‖:=hz.1;have he:z=qf qb:=h;rw[he,cH,gC]at dm
     linarith[(qn qb).1])) |>.differentiableWithinAt
 have aJ:zD 2 ρ0 (vC qb):=fun w D=>by
  let i:=az (vF w);have al:vF w∈e i:=ax _;have ai:vF (ql qb w)∈e i:=by rwa[up qb D]
  obtain⟨bA,bh,bB⟩:=sN.mp y w D;obtain⟨H,d,Y,J⟩:=hlϕ_smooth i w (qe qb D) al
  obtain⟨Q,o,_,av⟩:=hlϕ_smooth i (ql qb w) (qm qb (qk qb D)) ai
  obtain⟨a0,aU,bM⟩:=continuousAt_iff.mp
   ((qx.sew_holo qb).continuousOn.continuousAt (y.mem_nhds D)) Q o
  let δ:=min (min bA H) a0;have bb:0<δ:=sP (sP bh d) aU
  have a8:ball w δ⊆vC qb:=fun u hu=>bB (zP (yP (yL _ _) (yL _ _)) hu)
  have a9:ball w δ⊆ball w H:=zP (yP (yL _ _) (yM _ _))
  have hc:zD aD ρ0 (ball w δ):=((av.comp (ay.mono a8) fun u hu=>
    bM (zP (yM _ _) hu)).sub (J.mono a9)).congr fun u hu=>aH i u (a8 hu) (Y u (a9 hu)).2
  exact((hc.contDiffAt (yF w bb)).of_le (yZ)).contDiffWithinAt
 have ci:∀w∈vC qb,|ρ0 w| ≤log M:=fun w D=>by
  let i:=az (vF w);have al:vF w∈e i:=ax _;have aj:=qe qb D;have ae:=qm qb (qk qb D)
  have dk:0<ϕ i (qp w aj):=hϕ_pos i _ (by rwa[←qa aj])
  have dl:0<ϕ i (qp (ql qb w) ae):=hϕ_pos i _ (by rw[←qa ae,up qb D];exact al)
  rw[aH i w D al];dsimp only[lϕ];rw[dif_pos ae,dif_pos aj,←log_div dl.ne' dk.ne']
  exact hϕ_sew0 i w D al
 have ca:∀w∈vC qb, -(cE*F.ey w)≤um ρ0 w:=by
  intro w D;let i:=az (vF w);have al:vF w∈e i:=ax _;have ai:vF (ql qb w)∈e i:=by rwa[up qb D]
  obtain⟨bA,bh,bB⟩:=sN.mp y w D;obtain⟨H,d,Y,J⟩:=hlϕ_smooth i w (qe qb D) al
  obtain⟨Q,o,_,av⟩:=hlϕ_smooth i (ql qb w) (qm qb (qk qb D)) ai
  obtain⟨a0,aU,bM⟩:=continuousAt_iff.mp
   ((qx.sew_holo qb).continuousOn.continuousAt (y.mem_nhds D)) Q o
  let δ:=min (min bA H) a0;have bb:0<δ:=sP (sP bh d) aU
  have a8:ball w δ⊆vC qb:=fun u hu=>bB (zP (yP (yL _ _) (yL _ _)) hu)
  have a9:ball w δ⊆ball w H:=zP (yP (yL _ _) (yM _ _))
  have dZ:MapsTo (ql qb) (ball w δ) (ball (ql qb w) Q):=fun u hu=>bM (zP (yM _ _) hu)
  have ep:zD aD (fun u=>lϕ i (ql qb u)) (ball w δ):=av.comp (ay.mono a8) dZ
  have ad:ρ0=ᶠ[nhds w] fun u=>lϕ i (ql qb u)+(-1:O)*lϕ i u:=by
   filter_upwards[yF w bb]with u hu;rw[aH i u (a8 hu) (Y u (a9 hu)).2];ring
  rw[uZ ad,oU ((ep.contDiffAt (ball_mem_nhds w bb)).of_le (coe_le_coe.mpr le_top))
    ((contDiffAt_const (c:=(-1:O))).mul
     (((J.mono a9).contDiffAt (ball_mem_nhds w bb)).of_le (coe_le_coe.mpr le_top))),
   po,
   pV y D (show zA (ql qb) (qx.annNeg qb)from qx.sew_holo qb)
    ((av.contDiffAt (ball_mem_nhds _ o)).of_le (coe_le_coe.mpr le_top)),
   hϕ_lap i (ql qb w) (qm qb (qk qb D)) ai,
   hϕ_lap i w (qe qb D) al]
  have fb:0≤‖deriv (ql qb) w‖^2*(cE*F.ey (ql qb w)):=sF (yU _) (sF cw.le (F.en _ (qm qb (qk qb D))))
  linarith
 let f0:Z→O:=fun w=>uS ‖w-qc qb‖*ρ0 w
 have af:zD 2 f0 (vC qb):=by
  refine ContDiffOn.mul (fun w D=> ?_) aJ
  have a4:w-qc qb≠0:=xU.mpr fun h=>by
   have er:q3 qb<‖w-qc qb‖:=D.1;rw[show w=qc qb from h,cH,gC]at er;linarith[(qn qb).1]
  exact((pZ.contDiffAt.of_le (yZ)).comp w (uw (n:=2) a4)).contDiffWithinAt
 have bo:∀{be bf:Z},be∈vC qb→bf∈vC qb→vF be=vF bf→be=bf:=by
  intro be bf h1 h2 he;rw[qa (qe qb h1),qa (qe qb h2),qM]at he
  rcases he with h | ⟨k,u,hu,_,e2⟩ | ⟨k,u,hu,_,e2⟩
  · exact yE (tG val h)
  · exfalso;have ha:bf∈vD k:=by rw[coe_injective e2];exact qk k hu
    have:=qi (p:=(k,false)) (q:=(qb,true)) (by intro h;cases h) ha.2
    have fc:‖bf-qc qb‖<1/2:=h2.2;dsimp[qO]at this;linarith
  · exfalso;have ha:be∈vD k:=by rw[coe_injective e2];exact qk k hu
    have:=qi (p:=(k,false)) (q:=(qb,true)) (by intro h;cases h) ha.2
    have fd:‖be-qc qb‖<1/2:=h1.2;dsimp[qO]at this;linarith
 let r:Idx0→vI→O:=fun i x=>
  @dite _ (∃w∈vC qb,x=vF w) (yY _) (fun bc=>lϕ i (choose bc)+f0 (choose bc))
   (fun _=>log (ϕ i (choose (exists_rep x))))
 have ab:∀i,∀w∈vC qb,r i (vF w)=lϕ i w+f0 w:=by
  intro i w D;have bc:∃u∈vC qb,vF w=vF u:=⟨w,D,rfl⟩;obtain⟨hu,es⟩:=cO bc;have:=bo hu D es.symm
  simp only[r,dif_pos bc,this]
 have ag:∀i,∀z∈vD qb,r i (vF z)=lϕ i (qq qb z)+f0 (qq qb z):=by
  intro i z hz;rw[←pf qb hz];exact ab i _ (q1 qb hz)
 have aw:∀i (p:vH),sewnProj qx p∈e i→(¬ ∃w∈vC qb,sewnProj qx p=vF w)→
  r i (sewnProj qx p)=log (ϕ i p):=by
  intro i p cR a4;simp only[r,dif_neg a4];set q:=choose (exists_rep (sewnProj qx p))
  have dp:sewnProj qx q=sewnProj qx p:=cO (exists_rep (sewnProj qx p))
  rcases (qM q p).mp dp with d0 | ⟨k,u,hu,cj,dq⟩ | ⟨k,u,hu,cj,dq⟩
  · rw[d0]
  · have dr:k.1≠0:=fun h=>by
     have ds:k=qb:=tJ h;subst ds;refine a4 ⟨u,hu,?_⟩;rw[←dp,qa (qe qb hu)]
     exact tG (sewnProj qx) (tI cj)
    have cS:q=qp u (qe k hu):=tI cj;have cZ:p=qp (ql k u) (qm k (qk k hu)):=tI dq
    have cP:vF u∈e i:=(by rw[qa (qe k hu),←cS,dp];exact cR);rw[cS,cZ,hϕ_sew_pos i k dr u hu cP]
  · have dr:k.1≠0:=fun h=>by
     have ds:k=qb:=tJ h;subst ds;refine a4 ⟨u,hu,?_⟩;rw[qa (qe qb hu)]
     exact tG (sewnProj qx) (tI cj)
    have cZ:p=qp u (qe k hu):=tI cj;have cS:q=qp (ql k u) (qm k (qk k hu)):=tI dq
    have cP:vF u∈e i:=(by rw[qa (qe k hu),←cZ];exact cR);rw[cS,cZ,hϕ_sew_pos i k dr u hu cP]
 have aq:∀i,∀z∈qg,vF z∈e i→(1/5:O)≤‖z-qf qb‖→(1/5:O)≤‖z-qc qb‖→ r i (vF z)=lϕ i z:=by
  intro i z hz ai ae ck;by_cases ha:z∈vC qb
  · rw[ab i z ha];dsimp only[f0];rw[o1 ck,zero_mul,cG]
  · by_cases hp:z∈vD qb
    · rw[ag i z hp];dsimp only[f0];set w:=qq qb z;have b0:w∈vC qb:=q1 qb hp
      have d1:‖w-qc qb‖≤5*qs:=by
       rw[oc,sQ,ue,show qv qb^2=qs by simp[qv,qb,oH]];have he:=qP;rw[div_le_iff₀ (by linarith)]
       nlinarith
      have al:vF w∈e i:=by
       rwa[←up qb b0,show ql qb w=z by
        dsimp[w,ql,qq]
        have h1:z-qf qb≠0:=sub_ne_zero.mpr fun h=>by rw[h,sub_self,norm_zero]at ae;norm_num at ae
        have h2:=pC qb
        field_simp[h1,h2];ring]
      have bg:ql qb w=z:=by
       dsimp[w,ql,qq];have h1:z-qf qb≠0:=xU.mpr fun h=>by rw[h,cH,gC]at ae;norm_num at ae
       have h2:=pC qb;field_simp[h1,h2];ring
      rw[o0 d1,cA,aH i w b0 al,bg];ring
    · rw[qa hz,aw i (qp z hz) (by rwa[←qa hz]) (by
        rintro⟨w,D,d2⟩;rw[qa (qe qb D),qM]at d2;rcases d2 with h | ⟨k,u,hu,e1,e2⟩ | ⟨k,u,hu,e1,e2⟩
        · cases coe_injective (congrArg val h);exact ha D
        · have:z=u:=coe_injective e1;subst this
          have dt:k=qb:=by
           by_contra a4
           have:=qi (p:=(k,false)) (q:=(qb,true)) (by intro h;cases h)
            (show w∈qx.annPos k by rw[coe_injective e2];exact qk k hu).2
           have et:‖w-qc qb‖<1/2:=D.2;dsimp[qO]at this;linarith
          subst dt;exact ha hu
        · have eu:w=u:=coe_injective e1;subst eu
          have dt:k=qb:=by
           by_contra a4;have:=qi (p:=(k,true)) (q:=(qb,true)) (fun h=>a4 (congrArg Prod.fst h)) hu.2
           have et:‖w-qc qb‖<1/2:=D.2;dsimp[qO]at this;linarith
          subst dt
          exact hp (by rw[coe_injective e2];exact qk qb D))]
      dsimp only[lϕ];rw[dif_pos hz]
 have bp:∀i j x,x∈e i∩e j→ r j x=log (sc i j x)+r i x:=by
  intro i j x hx;have bz:0<sc i j x:=a6 i j x hx;by_cases bc:∃w∈vC qb,x=vF w
  · simp only[r,dif_pos bc];obtain⟨D,ev⟩:=cO bc;set w:=choose bc;have aj:=qe qb D
    have bg:sewnProj qx (qp w aj)=x:=(by rw[ev,qa aj]);have ew:=hϕ_tr i j (qp w aj) (bg.symm▸hx)
    have cR:0<ϕ i (qp w aj):=hϕ_pos i _ (bg.symm▸hx.1)
    dsimp only[lϕ];rw[dif_pos aj,dif_pos aj,ew,bg,log_mul bz.ne' cR.ne'];ring
  · simp only[r,dif_neg bc];set q:=choose (exists_rep x);have du:sewnProj qx q=x:=cO (exists_rep x)
    rw[hϕ_tr i j q (du.symm▸hx),du,log_mul bz.ne' (hϕ_pos i q (du.symm▸hx.1)).ne']
 let u:vI→O:=fun x=>log (h (az x) x)-2*r (az x) x
 have bi:∀i x,x∈e i→u x=log (h i x)-2*r i x:=by
  intro i x c0;let j:=az x;have dv:x∈e j:=ax x;have bz:0<sc i j x:=a6 i j x ⟨c0,dv⟩
  have ex:0<h i x:=aA i x c0;dsimp only[u]
  rw[df i j x ⟨c0,dv⟩,bp i j x ⟨c0,dv⟩,log_mul (pow_pos bz 2).ne' ex.ne',log_pow];push_cast;ring
 have a3:∀i,∀z∈qg,vF z∈e i→∃δ:O,0<δ∧(∀w∈ball z δ,vF w∈e i)∧zD 2 (fun w=>r i (vF w)) (ball z δ):=by
  intro i z hz ai;obtain⟨H,d,Y,J⟩:=hlϕ_smooth i z hz ai;by_cases hn:‖z-qc qb‖<1/2
  · have cc:z∈vC qb:=⟨(hz qb).2,hn⟩;obtain⟨Q,o,ak⟩:=sN.mp y z cc
    refine⟨min H Q,sP d o,fun w D=>(Y _ (zP (yL _ _) D)).2,?_⟩
    refine(((J.of_le (yZ)).mono (zP (yL _ _))).add
     (af.mono fun w D=>ak (zP (yM _ _) D))).congr fun w D=>ab i w (ak (zP (yM _ _) D))
  · by_cases hp:‖z-qf qb‖<1/2
    · have cc:z∈vD qb:=⟨(hz qb).1,hp⟩;obtain⟨Q,o,ak⟩:=sN.mp am z cc;set bq:=qq qb z
      have cl:bq∈vC qb:=q1 qb cc;have c1:vF bq∈e i:=by rwa[pf qb cc]
      obtain⟨a0,aU,_,dw⟩:=hlϕ_smooth i bq (qe qb cl) c1
      have dx:zD aD (qq qb) (vD qb):=(an.contDiffOn am).restrict_scalars O
      obtain⟨b5,cm,c2⟩:=sN.mp y bq cl
      obtain⟨dy,c3,dz⟩:=continuousAt_iff.mp (an.continuousOn.continuousAt (am.mem_nhds cc))
       (min a0 b5) (sP aU cm)
      let δ:=min (min H Q) dy;have bb:0<δ:=sP (sP d o) c3
      have d5:ball z δ⊆vD qb:=fun u hu=>ak (zP (yP (yL _ _) (yM _ _)) hu)
      have c4:zD 2 (fun v=>lϕ i v+f0 v) (ball bq (min a0 b5)):=
       ((dw.of_le (yZ)).mono (zP (yL _ _))).add (af.mono fun v hv=>c2 (zP (yM _ _) hv))
      exact⟨δ,bb,fun u hu=>(Y _ (zP (yP (yL _ _) (yL _ _)) hu)).2,(c4.comp ((dx.of_le (yZ)).mono d5)
        fun u hu=>dz (zP (yM _ _) hu)).congr
        fun u hu=>ag i u (d5 hu)⟩
    · have ho:sB {u:Z| (1/5:O)<‖u-qf qb‖∧(1/5:O)<‖u-qc qb‖}:=(yJ zM (zN.sub zM).norm).inter
        (yJ zM (zN.sub zM).norm)
      obtain⟨Q,o,ak⟩:=sN.mp ho z ⟨by linarith,by linarith⟩
      refine⟨min H Q,sP d o,fun u hu=>(Y _ (zP (yL _ _) hu)).2,
       ((J.of_le (yZ)).mono (zP (yL _ _))).congr fun u hu=> ?_⟩
      have h1:=Y _ (zP (yL _ _) hu);have h2:=ak (zP (yM _ _) hu)
      exact aq i u h1.1 h1.2 h2.1.le h2.2.le
 have d6:∀z∈qg,∃δ:O,0<δ∧zD 2 (fun w=>u (vF w)) (ball z δ):=by
  intro z hz;let i:=az (vF z);have ai:vF z∈e i:=ax _;obtain⟨H,d,Y,J⟩:=a3 i z hz ai
  obtain⟨Q,o,av⟩:=c8 i z hz ai;let δ:=min H Q
  have b1:zD 2 (fun w=>log (h i (vF w))) (ball z δ):=
   ((av.of_le (yZ)).mono (zP (yM _ _))).log fun w D=>(aA i _ (Y _ (zP (yL _ _) D))).ne'
  exact⟨δ,sP d o,(b1.sub (contDiffOn_const.mul (J.mono (zP (yL _ _))))).congr fun w D=>
    bi i _ (Y _ (zP (yL _ _) D))⟩
 let BInf:O:=1000*((ud:O)+2)+2;have ar:0<BInf:=by unfold BInf ud;norm_num
 have ap:∀z:Z,BInf<‖z‖→z∈qg∧(1:O)<‖z-qf qb‖∧(1:O)<‖z-qc qb‖:=by
  intro z hz
  have b6:∀k:Fin qD,(1:O)<‖z-qf k‖∧(1:O)<‖z-qc k‖:=fun k=>by
   have ⟨cp,cn⟩:=q9 k;have tp:=zQ z (qf k) 0;have tn:=zQ z (qc k) 0;simp only[sub_zero]at tp tn
   exact⟨by dsimp[BInf]at hz;linarith,by dsimp[BInf]at hz;linarith⟩
  exact⟨fun k=>⟨yQ (zS (qF k) (by norm_num)) (b6 k).1,
   yQ (zS (qF k) (by norm_num)) (b6 k).2⟩,
   (b6 qb).1,(b6 qb).2⟩
 let iInf:=az (sewnInfty qx);have a1:sewnInfty qx∈e iInf:=ax _
 have ba:∃cd:O,0<cd∧cd≤BInf⁻¹∧(∀ζ:Z,ζ≠0→‖ζ‖<cd→vF ζ⁻¹∈e iInf):=by
  have eE:sB ((sewnProj qx) ⁻¹' e iInf):=(a5 iInf).preimage continuous_quot_mk
  obtain⟨V,dg,ch⟩:= isOpen_induced_iff.mp eE
  have dA:(infty:wG)∈V:=by change(vG:vH)∈val ⁻¹' V;rw[ch];exact a1
  have eN:IsCompact ((fun z:Z=>(z:wG)) ⁻¹' Vᶜ):=((isOpen_iff_of_mem dA).mp dg).2
  obtain⟨R,hR⟩:=eN.isBounded.exists_pos_norm_le;let R':=max BInf R;have d7:0<R':=zR ar (yN _ _)
  refine⟨R'⁻¹,rQ.mpr d7,wO ar (yN _ _),fun ζ h0 b2=> ?_⟩
  have dB:R'<‖ζ⁻¹‖:=by rw[sS];exact lt_inv_of_lt_inv₀ (rD.mpr h0) b2
  have ae:=(ap ζ⁻¹ (zS (yN _ _) dB)).1
  have d8:((ζ⁻¹:Z):wG)∈V:=by by_contra eT;have:=hR.2 ζ⁻¹ eT;linarith[yO BInf R]
  rw[qa ae];change qp ζ⁻¹ ae∈(sewnProj qx) ⁻¹' e iInf;rw[←ch];exact d8
 obtain⟨cd,d9,co,a2⟩:=ba;obtain⟨δϕ,bbϕ,hcϕ_inf⟩:=hϕ_inf iInf a1;obtain⟨ea,eb,cq⟩:=cx iInf a1
 let aa:=min (min cd δϕ) ea;have bj:0<aa:=sP (sP d9 bbϕ) eb
 let ϕInfFn:Z→O:=fun ζ=>
  @dite _ (ζ=0) (yY _) (fun _=>log (ϕ iInf (vG))) (fun _=> @dite _ (((ζ⁻¹:Z):wG)∈vH) (yY _)
    (fun hp=>log (ϕ iInf ⟨((ζ⁻¹:Z):wG),hp⟩)) (fun _=>0))
 have c5:∃δ:O,0<δ∧zD 2 (fun ζ:Z=> @ite _ (ζ=0) (yY _) (u (sewnInfty qx)) (u (vF ζ⁻¹)))
  (ball 0 δ):=by
  have hsϕ:ball (0:Z) aa⊆ball 0 δϕ:=zP (yP (yL _ _) (yM _ _))
  have eU:ball (0:Z) aa⊆ball 0 ea:=zP (yM _ _)
  have dC:zD 2 (fun ζ:Z=>log (@ite _ (ζ=0) (yY _) (h iInf (sewnInfty qx)) (h iInf (vF ζ⁻¹))))
   (ball 0 aa):=
   ((cq.of_le (yZ)).mono eU).log fun ζ b2=>by
    by_cases h0:ζ=0
    · rw[if_pos h0];exact(aA iInf _ a1).ne'
    · rw[if_neg h0];rw[rZ,wM]at b2;exact(aA iInf _ (a2 ζ h0 (zR b2 (yP (yL _ _) (yL _ _))))).ne'
  refine⟨aa,bj,ContDiffOn.congr (dC.sub ((contDiffOn_const (c:=(2:O))).mul
   ((hcϕ_inf.of_le (yZ)).mono hsϕ))) fun ζ b2=> ?_⟩
  rw[rZ,wM]at b2;have da:‖ζ‖<cd:=zR b2 (yP (yL _ _) (yL _ _));by_cases h0:ζ=0
  · simp only[h0,↓reduceIte,↓reduceDIte];rw[bi iInf _ a1]
    have a4:¬ ∃w∈vC qb,sewnInfty qx=vF w:=by
     rintro⟨w,D,he⟩;rw[qa (qe qb D)]at he;rcases (qM _ _).mp he with h | ⟨_,_,_,e1,_⟩ | ⟨_,_,_,_,e2⟩
     · exact gO w (tG val h)
     · exact gO _ e1
     · exact gO _ e2
    rw[show sewnInfty qx=sewnProj qx (inftyPt qx)from rfl,aw iInf _ a1 a4]
  · have dB:BInf<‖ζ⁻¹‖:=by rw[sS];exact lt_inv_of_lt_inv₀ (rD.mpr h0) (zR da co)
    have br:=ap ζ⁻¹ dB;have bk:=a2 ζ h0 da;have ae:((ζ⁻¹:Z):wG)∈vH:=(qh ζ⁻¹).mpr br.1
    simp only[h0,↓reduceIte,↓reduceDIte,ae]
    rw[bi iInf _ bk,aq iInf ζ⁻¹ br.1 bk (by linarith[br.2.1])
     (by linarith[br.2.2])]
    dsimp only[lϕ,qp];rw[dif_pos br.1]
 have ⟨b7,cr⟩:=og u d6 c5
 let g0:Z→O:=fun z=>(1/2:O)*
  (a7 z-um (fun w=>u (vF w)) z)
 have bl:∀i,∀z∈qg,vF z∈e i→g0 z=um (fun w=>r i (vF w)) z:=by
  intro i z hz ai;obtain⟨H,d,Y,J⟩:=a3 i z hz ai;obtain⟨Q,o,av⟩:=c8 i z hz ai;let δ:=min H Q
  have bb:0<δ:=sP d o
  have b1:zE 2 (fun w=>log (h i (vF w))) z:=(((av.of_le (yZ)).contDiffAt (yF z o)).log
    (aA i _ ai).ne')
  have eW:zE 2 (fun w=>r i (vF w)) z:=J.contDiffAt (yF z d)
  have ad:(fun w=>u (vF w))=ᶠ[nhds z] fun w=>log (h i (vF w))+(-2:O)*r i (vF w):=by
   filter_upwards[yF z d]with w D;rw[bi i _ (Y w D)];ring
  dsimp only[g0];rw[cy i z hz ai,uZ ad,oU b1 ((contDiffAt_const (c:=(-2:O))).mul eW),po];ring
 have ce:∀z∈qA,g0 z=cE*F.ey z:=by
  intro z hz;have ae:z∈qg:=fun k=>⟨zR (qn k).2.1 (hz.1 k).1,yQ (qn k).2.1 (hz.1 k).2⟩
  let i:=az (vF z);have ai:vF z∈e i:=ax _;rw[bl i z ae ai];obtain⟨H,d,Y,_⟩:=hlϕ_smooth i z ae ai
  have ho:sB {u:Z| (1/5:O)<‖u-qf qb‖∧(1/5:O)<‖u-qc qb‖}:=(yJ zM (zN.sub zM).norm).inter
    (yJ zM (zN.sub zM).norm)
  obtain⟨Q,o,ak⟩:=sN.mp ho z ⟨by linarith[hz.2.1],by linarith[hz.2.2]⟩
  have ad:(fun w=>r i (vF w))=ᶠ[nhds z] lϕ i:=by
   filter_upwards[yF z (sP d o)]with u hu;have h1:=Y _ (zP (yL _ _) hu);have h2:=ak (zP (yM _ _) hu)
   exact aq i u h1.1 h1.2 h2.1.le h2.2.le
  rw[uZ ad,hϕ_lap i z ae ai]
 let H0:Z→O:=fun w=>cE*F.ey w+um f0 w
 have bs:∀w∈vC qb,g0 w=H0 w:=by
  intro w D;have aj:=qe qb D;let i:=az (vF w);have al:vF w∈e i:=ax _;rw[bl i w aj al]
  obtain⟨H,d,_,J⟩:=hlϕ_smooth i w aj al
  have ad:(fun u=>r i (vF u))=ᶠ[nhds w] fun u=>lϕ i u+f0 u:=by
   filter_upwards[y.mem_nhds D]with u hu;exact ab i u hu
  rw[uZ ad,oU ((J.of_le (coe_le_coe.mpr le_top)).contDiffAt (ball_mem_nhds w d))
    (af.contDiffAt (y.mem_nhds D)),
   hϕ_lap i w aj al]
 have bt:∀z∈vD qb,g0 z=(qs^2/‖z-qf qb‖^4)*H0 (qq qb z):=by
  intro z hz;have ae:=qm qb hz;set w:=qq qb z;have b0:w∈vC qb:=q1 qb hz;let i:=az (vF z)
  have ai:vF z∈e i:=ax _;have al:vF w∈e i:=(by rwa[pf qb hz]);rw[bl i z ae ai]
  obtain⟨H,d,_,J⟩:=hlϕ_smooth i w (qe qb b0) al
  have ad:(fun u=>r i (vF u))=ᶠ[nhds z] (fun v=>lϕ i v+f0 v) ∘ qq qb:=by
   filter_upwards[am.mem_nhds hz]with u hu;exact ag i u hu
  have e0:zE 2 (fun v=>lϕ i v+f0 v) w:=((J.of_le (yZ)).contDiffAt (yF w d)).add
    (af.contDiffAt (y.mem_nhds b0))
  have hd:HasDerivAt (qq qb) (-uD qb/(z-qf qb)^2) z:=by
   have a4:z-qf qb≠0:=xU.mpr fun h=>by
    have dm:q3 qb<‖z-qf qb‖:=hz.1;rw[show z=qf qb from h,cH,gC]at dm;linarith[(qn qb).1]
   have e3:qq qb=fun u=>qc qb+uD qb*(u-qf qb)⁻¹:=by funext u;simp[qq,div_eq_mul_inv]
   rw[e3]
   have h1:HasDerivAt (fun u=>qc qb+uD qb*(u-qf qb)⁻¹) (0+uD qb*(-(1:Z)/(z-qf qb)^2)) z:=
    (dU z (qc qb)).add ((((dT z).sub_const (qf qb)).inv a4).const_mul (uD qb))
   convert h1 using 1;ring
  have e4:‖deriv (qq qb) z‖^2=qs^2/‖z-qf qb‖^4:=by
   rw[hd.deriv,sQ,norm_neg,ue,show qv qb^2=qs by simp[qv,qb,oH],
    sR,div_pow,←pow_mul]
  rw[uZ ad,show(fun v=>lϕ i v+f0 v) ∘ qq qb=fun u=>(fun v=>lϕ i v+f0 v) (qq qb u)from rfl,pV am hz
   an e0,e4,
   oU ((J.of_le (coe_le_coe.mpr le_top)).contDiffAt (ball_mem_nhds w d))
    (af.contDiffAt (y.mem_nhds b0)),
   hϕ_lap i w (qe qb b0) al]
 have bm:tB F.ey qA:=by
  let aV:O:=max (2/aa) (BInf+1);have b3:0<aV:=zR (by positivity) (yO _ _)
  have c6:qA=(qA∩aE 0 aV)∪(qA \ aE 0 aV):=(Set.inter_union_sdiff _ _).symm;rw[c6]
  refine IntegrableOn.union ?_ ?_
  · have hK:IsCompact (closure (qA∩aE 0 aV)):=
     (Metric.isBounded_closedBall.subset inter_subset_right).isCompact_closure
    have dI:closure (qA∩aE 0 aV)⊆qg:=by
     intro z hz k
     have e5:IsClosed {w:Z|qv k≤‖w-qf k‖∧qv k≤‖w-qc k‖}:=(isClosed_le zM (zN.sub zM).norm).inter
       (isClosed_le zM (zN.sub zM).norm)
     have hm:=closure_minimal (s:=qA∩aE 0 aV) (t:={w:Z|qv k≤‖w-qf k‖∧qv k≤‖w-qc k‖}) (fun w
      D=>⟨(D.1.1 k).1,(D.1.1 k).2.le⟩) e5 hz
     exact⟨zR (qn k).2.1 hm.1,zR (qn k).2.1 hm.2⟩
    exact((F.ec.mono dI).integrableOn_compact hK).mono_set subset_closure
  ·
   have hr:aa/2<aa:=fM bj
   have bu:zD 2 ϕInfFn (ball 0 aa):=(hcϕ_inf.of_le (yZ)).mono (zP (yP (yL _ _) (yM _ _)))
   have b4:tA (um ϕInfFn) (aE 0 (aa/2)):=(pR yH bu).mono (closedBall_subset_ball hr)
   obtain⟨CInf,dK⟩:=(zL (0:Z) (aa/2)).exists_bound_of_continuousOn b4;let C':O:=max CInf 0/cE
   have ed:0≤C':=sG (yO _ _) cw.le
   have ee:Integrable (fun z:Z=>(4*C')*((1+z.re^2)⁻¹*(1+z.im^2)⁻¹)) wI:=
    ((volume_preserving_equiv_real_prod.integrable_comp_emb
     equivRealProdCLM.toHomeomorph.measurableEmbedding).mpr
     (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)).const_mul _
   have bv:tC (qA \ aE 0 aV):=un.diff isClosed_closedBall.measurableSet
   refine ee.integrableOn.mono' ((F.ec.mono fun z hz k=>⟨zR (qn k).2.1 (hz.1.1 k).1,
      yQ (qn k).2.1 (hz.1.1 k).2⟩).aestronglyMeasurable bv)
    ((ae_restrict_iff' bv).mpr (tK fun z hz=> ?_))
   have ck:aV<‖z‖:=not_le.mp fun d1=>hz.2 (by rwa[eA,wM])
   have bw:0<‖z‖:=yQ b3 ck;have cs:z≠0:=rD.mp bw
   have ct:‖z⁻¹‖≤aa/2:=by
    rw[sS];have:2/aa<‖z‖:=zS (yN _ _) ck;rw[div_lt_iff₀ bj]at this;rw[inv_le_iff_one_le_mul₀ bw]
    have h1:2≤‖z‖*aa:=this.le;linarith
   have b8:z⁻¹∈ball (0:Z) aa:=by rw[rZ,wM];exact zS ct hr
   have dc:BInf<‖z‖:=zS (by linarith[yO (2/aa) (BInf+1)]) ck;have br:=ap z dc
   have bk:vF z∈e iInf:=by
    simpa using a2 z⁻¹ (inv_ne_zero cs) (zR (by rwa[rZ,wM]at b8)
      (yP (yL _ _) (yL _ _)))
   have ad:lϕ iInf=ᶠ[nhds z] ϕInfFn ∘ Inv.inv:=by
    filter_upwards[(yJ zM aQ).mem_nhds dc]with w D;have dO:w≠0:=rD.mp (yQ ar D);have aj:=(ap w D).1
    have ef:(((w⁻¹)⁻¹:Z):wG)∈vH:=by rw[inv_inv];exact(qh w).mpr aj
    dsimp only[Function.comp,ϕInfFn,lϕ,qp]
    rw[dif_pos aj,dif_neg (inv_ne_zero dO),dif_pos ef];simp[inv_inv]
   have c7:cE*F.ey z=(‖z‖^4)⁻¹*um ϕInfFn z⁻¹:=by
    rw[←hϕ_lap iInf z br.1 bk,uZ ad,show ϕInfFn ∘ Inv.inv=fun u:Z=>ϕInfFn u⁻¹ from rfl,
     pV (U:=({0}:aB)ᶜ) isOpen_compl_singleton (Set.mem_compl_singleton_iff.mpr cs)
      (fun u hu=>(differentiableAt_inv (Set.mem_compl_singleton_iff.mp hu)).differentiableWithinAt)
      (bu.contDiffAt (isOpen_ball.mem_nhds b8))]
    rw[deriv_inv,norm_neg,sS,sR,inv_pow,←pow_mul]
   have eg:=dK z⁻¹ (by rwa[eA,wM]);rw[cV]at eg ⊢;rw[wL (F.en z br.1)]
   have eh:cE*F.ey z≤max CInf 0*(‖z‖^4)⁻¹:=by
    rw[c7,cD];exact zG (yP (le_abs_self _) (yP eg (yN _ _))) (by positivity)
   have fm:1≤‖z‖^2:=by have:1≤aV:=yP (by linarith[ar]) (yO _ _);nlinarith
   have e8:z.re^2+z.im^2=‖z‖^2:=by rw[←xC,gE];ring
   have e9:(1+z.re^2)*(1+z.im^2)≤4*‖z‖^4:=by nlinarith[yU z.re,yU z.im]
   have fn:(‖z‖^4)⁻¹≤4*((1+z.re^2)⁻¹*(1+z.im^2)⁻¹):=by
    rw[←mul_inv,←xG,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)];linarith
   have fo:F.ey z≤C'*(‖z‖^4)⁻¹:=by dsimp only[C'];rw[div_mul_eq_mul_div,le_div_iff₀ cw,cD];exact eh
   nlinarith[ed]
 have ⟨bx,ei⟩:=o5 t hM cw b9 F de bm ρ0 aJ ci ca g0 ce bs bt
 have cf:a7=fun z=>
  um (fun w=>u (vF w)) z+2*g0 z:=by
  funext z;dsimp only[g0];ring
 rw[cf]
 exact⟨b7.add (bx.const_mul 2),by
  rw[integral_add b7 (bx.const_mul 2),cr,zero_add,integral_const_mul]
  linarith⟩
private lemma kh(h:Zˣ→* oi)(e:ℕ)(au:0<e)(d:oi)
 (l:∀t:Zˣ,(h t).1=d.1* !![(t:Z)^e,0;0,((t:Z)⁻¹)^e]*d⁻¹.1):
 ∀X:qK,X∈ParabolicLieSet oF h↔∃a b:Z,X=d.1* !![a,b;0, -a]*d⁻¹.1:=by
 have w:ParabolicLieSet oF h={X:qK|X 0 0+X 1 1=0∧∃Y:qK,Y 0 0+Y 1 1=0∧
   ∀Q:O,0<Q→∃δ:O,0<δ∧∀s:Zˣ,‖(s:Z)‖<δ→∀a c:Fin 2,‖((h s).1*X*(h s⁻¹).1-Y) a c‖<Q}:=by
  ext X;exact⟨fun⟨h1,Y,hY,h2⟩=>⟨(ua X).mp h1,Y,(ua Y).mp hY,h2⟩,
   fun⟨h1,Y,hY,h2⟩=>⟨(ua X).mpr h1,Y,(ua Y).mpr hY,h2⟩⟩
 intro X;rw[w];change(_∧_)↔_
 have o:d⁻¹.1*d.1=1:=by simpa only[val_mul,val_one]using tG (fun g:oi=>g.1) (inv_mul_cancel d)
 have y:d.1*d⁻¹.1=1:=by simpa only[val_mul,val_one]using tG (fun g:oi=>g.1) (mul_inv_cancel d)
 have H:∀(s:Zˣ) (A:qK),(h s).1*(d.1*A*d⁻¹.1)*(h s⁻¹).1=d.1* !![A 0 0,(s:Z)^(2*e)*A 0 1;
    ((s:Z)⁻¹)^(2*e)*A 1 0,A 1 1]*d⁻¹.1:=by
  intro s A;rw[l s,l s⁻¹]
  have h1:d.1* !![(s:Z)^e,0;0,((s:Z)⁻¹)^e]*d⁻¹.1*(d.1*A*d⁻¹.1)*
   (d.1* !![((s⁻¹:Zˣ):Z)^e,0;0,(((s⁻¹:Zˣ):Z)⁻¹)^e]*d⁻¹.1)=
   d.1*(!![(s:Z)^e,0;0,((s:Z)⁻¹)^e]*A* !![((s:Z)⁻¹)^e,0;0,(s:Z)^e])*d⁻¹.1:=by
   simp only[val_inv_eq_inv_val,inv_inv,mul_assoc];simp only[←mul_assoc d⁻¹.1 d.1,o,one_mul]
  rw[h1];congr 2;have ai:(s:Z)^e*((s:Z)⁻¹)^e=1:=by rw[←bT,mul_inv_cancel₀ s.ne_zero,one_pow]
  ext i j;fin_cases i<;>fin_cases j<;>simp[mul_apply,vecMul,dotProduct,sum_univ_two,
    two_mul,pow_add,inv_pow]<;>
   [linear_combination A 0 0*ai;ring;ring;linear_combination A 1 1*ai]
 constructor
 · rintro⟨ac,Y,_,aj⟩;let A:=d⁻¹.1*X*d.1
   have hX:X=d.1*A*d⁻¹.1:=by dsimp[A];simp only[mul_assoc];rw[y,cB,←cC,y,cA]
   have ak:A 0 0+A 1 1=0:=by
    have:A.trace=X.trace:=by dsimp[A];rw[trace_mul_comm (d⁻¹.1*X) d.1,←cC,y,cA]
    have al:X.trace=0:=by simpa[trace,sum_univ_two]using ac
    simpa[trace,sum_univ_two]using this.trans al
   have am:A 1 0=0:=by
    by_contra a1;let B:=d⁻¹.1*Y*d.1
    have hC:0<∑ i:Fin 2,∑ j:Fin 2,‖d⁻¹.1 1 i‖*‖d.1 j 0‖+1:=by positivity
    let M1:O:=(∑ i:Fin 2,∑ j:Fin 2,‖d⁻¹.1 1 i‖*‖d.1 j 0‖)+1;obtain⟨δ,an,av⟩:=aj 1 bZ
    let r:O:=min (δ/2) (min (1/2) (‖A 1 0‖/(‖B 1 0‖+M1+1)))
    have hr:0<r:=sP (yT an) (sP (by norm_num) (by positivity));let su:Zˣ:=mk0 (r:Z) (xD.mpr hr.ne')
    have aw:‖(su:Z)‖<δ:=by simp[su,norm_real,abs_of_pos hr];exact zS (yL _ _) (fM an)
    have ap:=av su aw;let D:=(h su).1*X*(h su⁻¹).1-Y
    have aq:(d⁻¹.1*D*d.1) 1 0=(r⁻¹:Z)^(2*e)*A 1 0-B 1 0:=by
     have ax:∀M:qK,d⁻¹.1*(d.1*M*d⁻¹.1)*d.1=M:=fun M=>by
      calc
       d⁻¹.1*(d.1*M*d⁻¹.1)*d.1
        =(d⁻¹.1*d.1)*M*(d⁻¹.1*d.1):=by simp only[mul_assoc]
       _=M:=by rw[o,cA,cB]
     dsimp[D];rw[Matrix.mul_sub,Matrix.sub_mul,hX,H,ax];simp[su,B]
    have ay:‖(d⁻¹.1*D*d.1) 1 0‖≤M1:=by
     simp only[mul_apply,sum_univ_two];have h0:∀i j:Fin 2,‖D i j‖≤1:=fun i j=>(ap i j).le
     calc
      ‖(d⁻¹.1 1 0*D 0 0+d⁻¹.1 1 1*D 1 0)*d.1 0 0+(d⁻¹.1 1 0*D 0 1+d⁻¹.1 1 1*D 1 1)*d.1 1 0‖
       ≤(‖d⁻¹.1 1 0‖*1+‖d⁻¹.1 1 1‖*1)*‖d.1 0 0‖+(‖d⁻¹.1 1 0‖*1+‖d⁻¹.1 1 1‖*1)*‖d.1 1 0‖:=by
        refine yP (yV _ _) (gM ?_ ?_)<;>(rw[sE];refine zG (yP (yV _ _) (gM ?_ ?_)) (zO _))<;>
         (rw[sE];exact zT (h0 _ _) (zO _))
      _≤M1:=by dsimp[M1];simp only[sum_univ_two];linarith
    have az:r≤1:=yP (yP (yM _ _) (yL _ _)) (by norm_num)
    have J:r⁻¹≤(r⁻¹)^(2*e):=le_self_pow₀ (one_le_inv₀ hr |>.mpr az) (by omega)
    have aV:‖B 1 0‖+M1+1≤(r⁻¹)^(2*e)*‖A 1 0‖:=by
     have ar:r≤‖A 1 0‖/(‖B 1 0‖+M1+1):=yP (yM _ _) (yM ((1:O)/2) _)
     have h1:‖B 1 0‖+M1+1≤r⁻¹*‖A 1 0‖:=by
      rw[inv_mul_eq_div,le_div_iff₀ hr];have:=(le_div_iff₀ (by positivity)).mp ar;linarith
     exact yP h1 (zG J (zO _))
    have ae:(r⁻¹)^(2*e)*‖A 1 0‖-‖B 1 0‖≤‖(d⁻¹.1*D*d.1) 1 0‖:=by
     rw[aq];have:=norm_sub_norm_le ((r⁻¹:Z)^(2*e)*A 1 0) (B 1 0)
     simpa[norm_mul,norm_pow,norm_real,abs_of_pos hr]using this
    linarith
   refine⟨A 0 0,A 0 1,hX.trans ?_⟩
   congr 2;ext i j;fin_cases i<;>fin_cases j<;>simp[am];linear_combination ak
 · rintro⟨a,b,rfl⟩
   have ac:(d.1* !![a,b;0, -a]*d⁻¹.1).trace=0:=by
    rw[trace_mul_comm,←cC,o,cA];simp[trace,sum_univ_two]
   refine⟨by
    simpa[trace,sum_univ_two]using ac,
    d.1* !![a,0;0, -a]*d⁻¹.1,?_,fun Q a3=> ?_⟩
   · have h2:(d.1* !![a,0;0, -a]*d⁻¹.1).trace=0:=by
      rw[trace_mul_comm,←cC,o,cA];simp[trace,sum_univ_two]
     simpa[trace,sum_univ_two]using h2
   · let C:O:=‖d.1 0 0‖*‖d⁻¹.1 1 0‖+‖d.1 0 0‖*‖d⁻¹.1 1 1‖+
      ‖d.1 1 0‖*‖d⁻¹.1 1 0‖+‖d.1 1 0‖*‖d⁻¹.1 1 1‖+1
     let δ:O:=min 1 (Q/(C*(‖b‖+1)));refine⟨δ,sP bZ (by positivity),fun s hs i j=> ?_⟩;rw[H]
     have af:(d.1* !![a,(s:Z)^(2*e)*b;((s:Z)⁻¹)^(2*e)*0, -a]*d⁻¹.1 - d.1* !![a,0;0, -a]*d⁻¹.1) i j=
      (s:Z)^(2*e)*b*(d.1 i 0*d⁻¹.1 1 j):=by
      fin_cases i<;>fin_cases j<;>simp[mul_apply,sum_univ_two]<;>ring
     have aA:‖(s:Z)‖≤1:=(zR hs (yL _ _)).le
     have aH:‖(s:Z)‖^(2*e)≤‖(s:Z)‖:=pow_le_of_le_one (zO _) aA (by omega)
     have a4:=sF (zO (d.1 0 0)) (zO (d⁻¹.1 1 0));have a5:=sF (zO (d.1 0 0)) (zO (d⁻¹.1 1 1))
     have a6:=sF (zO (d.1 1 0)) (zO (d⁻¹.1 1 0));have a7:=sF (zO (d.1 1 0)) (zO (d⁻¹.1 1 1))
     have aJ:‖d.1 i 0‖*‖d⁻¹.1 1 j‖≤C:=by fin_cases i<;>fin_cases j<;>(dsimp[C];linarith)
     change‖(d.1* !![a,(s:Z)^(2*e)*b;((s:Z)⁻¹)^(2*e)*0, -a]*d⁻¹.1 - d.1* !![a,0;0, -a]*d⁻¹.1) i j‖<Q
     rw[af,sE,sE,sE,sR]
     calc
      ‖(s:Z)‖^(2*e)*‖b‖*(‖d.1 i 0‖*‖d⁻¹.1 1 j‖)
       ≤‖(s:Z)‖*(‖b‖+1)*C:=sO (sO aH (by linarith) (zO _) (zO _))
         aJ (by positivity) (by positivity)
      _<(Q/(C*(‖b‖+1)))*(‖b‖+1)*C:=mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
        (zR hs (yM _ _)) (by positivity)) (by dsimp[C];positivity)
      _=Q:=by
       field_simp[show C≠0 by dsimp[C];positivity,
       show‖b‖+1≠0 by positivity]
private lemma oP(w:Zˣ→* oi) (D:ℕ) (y:1≤D) (d:oi) (J:d∈oF)
 (l:∀s:Zˣ,(w s).1=d.1* !![(s:Z)^D,0;0,((s:Z)⁻¹)^D]*d⁻¹.1)
 (P:PrincipalBundle qx oF)
 (aa:∀i j x,x∈P.cover i∩P.cover j→InParabolic oF w (P.trans i j x))
 (L:HolomorphicLineBundle qx)
 (e:P.Idx→ L.Idx)
 (ab:∀(i j:P.Idx) (x:vI),x∈P.cover i∩P.cover j→∀(W:Submodule Z qK),(W:Set qK)=ParabolicLieSet oF w→
  ∀(T:W→ₗ[Z] W),(∀H:W,(T H).1=P.trans i j x*H.1*P.trans j i x)→
   L.trans (e i) (e j) x=LinearMap.det T):
 ∀(i j:P.Idx) (x:vI),x∈P.cover i∩P.cover j→
  ∃u:Zˣ,(P.trans i j x).mulVec (d.1.mulVec ![1,0])=(u:Z)•(d.1.mulVec ![1,0])∧
   L.trans (e i) (e j) x=(u:Z)^2:=by
 let v₀:pg:=d.1.mulVec ![1,0]
 have h:∀X:qK,X∈ParabolicLieSet oF w↔∃a b:Z,X=d.1* !![a,b;0, -a]*d⁻¹.1:=kh w D y d l
 let o:Submodule Z qK:=
  {carrier:=ParabolicLieSet oF w
   zero_mem':=(h 0).mpr ⟨0,0,by
    have:(!![(0:Z),0;0, -(0:Z)]:qK)=0:=by ext i j;fin_cases i<;>fin_cases j<;>simp
    rw[this,mul_zero,zero_mul]⟩
   add_mem':=fun{X₁ X₂} h1 h2=>by
    rcases (h X₁).mp h1 with⟨aj,ak,rfl⟩
    rcases (h X₂).mp h2 with⟨al,am,rfl⟩
    refine(h _).mpr ⟨aj+al,ak+am,?_⟩;rw[←add_mul,←mul_add];congr 2
    ext i j;fin_cases i<;>fin_cases j<;>(simp;try linear_combination)
   smul_mem':=fun c {X} hX=>by
    rcases (h X).mp hX with⟨a,b,rfl⟩
    refine(h _).mpr ⟨c*a,c*b,?_⟩;rw[←Matrix.smul_mul,←Matrix.mul_smul];congr 2
    ext i j;fin_cases i<;>fin_cases j<;>simp[mul_neg]}
 intro i j x hx;obtain⟨u,b,ac⟩:=kt J y w l (P.trans i j x) (aa i j x hx)
 have Q:d⁻¹.1*d.1=1:=by simpa only[val_mul,val_one]using tG (fun g:oi=>g.1) (inv_mul_cancel d)
 have ao:d.1*d⁻¹.1=1:=by simpa only[val_mul,val_one]using tG (fun g:oi=>g.1) (mul_inv_cancel d)
 have ap:P.trans j i x=d.1* !![((u⁻¹:Zˣ):Z), -b;0,(u:Z)]*d⁻¹.1:=by
  have ad:=P.cocycle_mul i j i x ⟨hx,hx.1⟩;rw[P.cocycle_refl i x hx.1]at ad
  have ah:(d.1* !![((u⁻¹:Zˣ):Z), -b;0,(u:Z)]*d⁻¹.1)*(d.1* !![(u:Z),b;0,((u⁻¹:Zˣ):Z)]*d⁻¹.1)=1:=by
   have h1: !![((u⁻¹:Zˣ):Z), -b;0,(u:Z)]* !![(u:Z),b;0,((u⁻¹:Zˣ):Z)]=(1:qK):=by
    ext r s;fin_cases r<;>fin_cases s<;>(simp[mul_apply,sum_univ_two];try linear_combination)
   calc
    _=d.1*(!![((u⁻¹:Zˣ):Z), -b;0,(u:Z)]* !![(u:Z),b;0,((u⁻¹:Zˣ):Z)])*d⁻¹.1:=by
     simp only[mul_assoc];simp only[←mul_assoc d⁻¹.1 d.1,Q,one_mul]
    _=1:=by rw[h1,cB,ao]
  calc
   P.trans j i x=1*P.trans j i x:=(cA _).symm
   _=(d.1* !![((u⁻¹:Zˣ):Z), -b;0,(u:Z)]*d⁻¹.1)*(P.trans i j x*P.trans j i x):=by rw[←ah,←ac,cC]
   _=d.1* !![((u⁻¹:Zˣ):Z), -b;0,(u:Z)]*d⁻¹.1:=by rw[ad,cB]
 have ar:(P.trans i j x).mulVec v₀=(u:Z)•v₀:=by
  dsimp only[v₀];rw[ac,mulVec_mulVec,show d.1* !![(u:Z),b;0,((u⁻¹:Zˣ):Z)]*d⁻¹.1*d.1=
    d.1* !![(u:Z),b;0,((u⁻¹:Zˣ):Z)]by rw[mul_assoc,Q,mul_one],
   ←mulVec_mulVec]
  have:(!![(u:Z),b;0,((u⁻¹:Zˣ):Z)]:qK).mulVec ![1,0]=(u:Z)•(![1,0]:pg):=by
   ext r;fin_cases r<;>simp[mulVec,dotProduct,sum_univ_two]
  rw[this,mulVec_smul]
 have ai:∀H:o,P.trans i j x*H.1*P.trans j i x∈o:=fun H=>by
  obtain⟨a,c,au⟩:=(h H.1).mp H.2;refine(h _).mpr ⟨a,(u:Z)^2*c-2*(u:Z)*b*a,?_⟩;rw[ac,ap,au]
  have aq:(d.1* !![(u:Z),b;0,((u⁻¹:Zˣ):Z)]*d⁻¹.1)*(d.1* !![a,c;0, -a]*d⁻¹.1)*
   (d.1* !![((u⁻¹:Zˣ):Z), -b;0,(u:Z)]*d⁻¹.1)=
   d.1*(!![(u:Z),b;0,((u⁻¹:Zˣ):Z)]* !![a,c;0, -a]* !![((u⁻¹:Zˣ):Z), -b;0,(u:Z)])*d⁻¹.1:=by
   simp only[mul_assoc];simp only[←mul_assoc d⁻¹.1 d.1,Q,one_mul]
  rw[aq];congr 2;ext r s;fin_cases r<;>fin_cases s<;>simp[mul_apply,sum_univ_two,val_inv_eq_inv_val]
  · field_simp[u.ne_zero]
  · ring
  · field_simp[u.ne_zero]
 let ae:o→ₗ[Z] o:=
  {toFun:=fun H=>⟨P.trans i j x*H.1*P.trans j i x,ai H⟩
   map_add':=fun av aw=>tI (by simp[mul_add,add_mul])
   map_smul':=fun c H=>tI (by simp)}
 have af:=ab i j x hx o rfl ae (fun _=>rfl)
 rw[kH J y w l u b o (by
  ext X;exact⟨fun⟨h1,Y,hY,h2⟩=>⟨(ua X).mp h1,Y,(ua Y).mp hY,h2⟩,
   fun⟨h1,Y,hY,h2⟩=>⟨(ua X).mpr h1,Y,(ua Y).mpr hY,h2⟩⟩) ae
  (fun H=>by change P.trans i j x*H.1*P.trans j i x=_;rw[ac,ap])]at af
 exact⟨u,ar,af⟩
private lemma oE{d e i j s:Z→Z}{z:Z}{r:O}(h:0<r)(l:zA d (ball z r))(o:zA e (ball z r))
 (D:zA i (ball z r))
 (H:zA j (ball z r))
 (hs:zA s (ball z r)) (J:s z≠0)
 (Q:∀w∈ball z r,0<wF (d w)+wF (e w))
 (ad:0<wF (i z)+wF (j z))
 (Y:∀w∈ball z r,wF (i w)+wF (j w)=‖s w‖*(wF (d w)+wF (e w))):
 uW d e z=uW i j z:=by
 have ae:=uA yH (yG h) l o (Q z (yG h));have af:=uA yH (yG h) D H ad
 obtain⟨η,ag,aa⟩:=sD.mp ((hs.continuousOn.continuousAt (yF z h)).eventually_ne J)
 have y:(fun w=>log (wF (i w)+wF (j w)))=ᶠ[nhds z] fun w=>(1/2:O)*log (‖s w‖^2)+
   log (wF (d w)+wF (e w)):=by
  filter_upwards[yF z (sP h ag)]with w hw;have ab:w∈ball z r:=zP (yL _ _) hw
  have ah:0<‖s w‖:=rD.mpr (aa (zR hw (yM _ _)))
  rw[Y w ab,log_mul ah.ne' (Q w ab).ne',log_pow];push_cast;ring
 have ai:zE 2 (fun w=>log (‖s w‖^2)) z:=((((qQ yH hs).of_le (yZ)).contDiffAt (yF z h)).log
    (xB.mpr J).ne').congr_of_eventuallyEq (tK fun w=>tG log (xC (s w)).symm)
 have aj:zE 2 (fun w=>log (wF (d w)+wF (e w))) z:=(((((qQ yH l).add (qQ yH o)).of_le
    (yZ)).contDiffAt (yF z h)).log (Q z (yG h)).ne')
 rw[uZ y,oU ((contDiffAt_const (c:=(1/2:O))).mul ai) aj,po,p6 isOpen_ball (mem_ball_self h) hs J,
  mul_zero,zero_add,ae]at af
 linarith
private def oh{Idx0:Type*}(J:Idx0→ Set (vI))(iP:vI→Idx0)(ac:∀x,x∈J (iP x))(y:Idx0→vH→pg)
 (h:∀i p,sewnProj qx p∈J i→y i p≠0)
 (Y:∀i j p,sewnProj qx p∈J i∩J j→∃u:Zˣ,y j p=(u:Z)•y i p)
 (d:Idx0→ Fin 2→Z→Z)
 (D:∀i r w (l:w∈qg),d i r w=y i (qp w l) r)
 (e:∀i,∀z∈qg,vF z∈J i→∃δ:O,0<δ∧(∀w∈ball z δ,w∈qg∧vF w∈J i)∧∀r:Fin 2,zA (d i r) (ball z δ))
 (ab:Z→pg)
 (Q:∀z (hz:z∈qg),ab z=y (iP (vF z)) (qp z hz))
 (ag:Z→O)
 (aa:∀z,ag z=uW (d (iP (vF z)) 0) (d (iP (vF z)) 1) z)
 (H:∀i,∀z∈qg,vF z∈J i→ag z=uW (d i 0) (d i 1) z):ut qg where
 li:=ab
 ey:=ag
 ln:=fun z hz=>by rw[Q z hz];exact h _ _ (by rw[←qa hz];exact ac _)
 en:=fun z _=>by rw[aa z];exact sG (xA _) (yU _)
 ec:=fun z hz=>by
  let i:= iP (vF z);obtain⟨δ,ah,o,hd⟩:=e i z hz (ac _)
  have ak:=(hd 0).continuousOn;have al:=(hd 1).continuousOn
  have aj:tA (uW (d i 0) (d i 1)) (ball z δ):=(xE.comp_continuousOn
    ((ak.mul ((hd 1).deriv yH).continuousOn).sub (al.mul ((hd 0).deriv yH).continuousOn))).div
    (((xE.comp_continuousOn ak).add (xE.comp_continuousOn al)).pow 2) fun w l=>
     pow_ne_zero 2 (wS (by
      by_contra ao;have h0:d i 0 w=0:=normSq_eq_zero.mp (by linarith[xA (d i 0 w),xA (d i 1 w)])
      have h1:d i 1 w=0:=normSq_eq_zero.mp (by linarith[xA (d i 0 w),xA (d i 1 w)])
      refine h i (qp w (o w l).1) (by rw[←qa (o w l).1];exact(o w l).2) ?_
      ext r;fin_cases r<;>[simpa[D i 0 w (o w l).1]using h0;simpa[D i 1 w (o w l).1]using h1]))
  exact((aj.congr fun w l=>H i w (o w l).1 (o w l).2).continuousAt (yF z ah)).continuousWithinAt
 lf:=fun z hz=>by
  let i:= iP (vF z);obtain⟨δ,ah,o,hd⟩:=e i z hz (ac _)
  refine⟨δ,d i 0,d i 1,ah,hd 0,hd 1,fun w l h0=> ?_,fun w ⟨l,_⟩=> ?_,fun w ⟨l,_⟩=>by
    rw[H i w (o w l).1 (o w l).2]
    simp only[uW,normSq_eq_norm_sq]⟩
  · refine h i (qp w (o w l).1) (by rw[←qa (o w l).1];exact(o w l).2) ?_
    ext r;fin_cases r<;>[simpa[D i 0 w (o w l).1]using congrFun h0 0;
      simpa[D i 1 w (o w l).1]using congrFun h0 1]
  · obtain⟨u,an⟩:=Y i (iP (vF w)) (qp w (o w l).1) (by rw[←qa (o w l).1];exact⟨(o w l).2,ac _⟩)
    refine⟨(u:Z),u.ne_zero,?_⟩;rw[Q w (o w l).1,an];congr 1
    ext r;fin_cases r<;>simp[D i _ w (o w l).1]
private lemma ox(t:O)(ht:t∈dH):IsStablePrincipalBundle qx oF (pS t ht):=by
 intro cg ⟨hlam_mem,hlam_laur⟩ hlam_nc P hP_par ⟨gauge,hgauge_holo,hgauge_G,hgauge_coc⟩
  L h κ ⟨e,he_cov,he_det⟩ ⟨hh_pos,hh_tr,hh_C,hh_inf⟩ hκ
 obtain⟨ag,bN,ch,b0,bc⟩:=oO cg hlam_mem hlam_laur hlam_nc;let E:=pS t ht
 obtain⟨H,b1,bd,b2,be,bf⟩:=(pm t ht).1;let v₀:pg:=ag.1.mulVec ![1,0]
 have a7:v₀≠0:=fun hz=>by
  have:(![(1:Z),0]:pg)=0:=by
   calc
    (![(1:Z),0]:pg)=(ag⁻¹.1*ag.1).mulVec ![1,0]:=by
     have:ag⁻¹.1*ag.1=1:=by simpa only[val_mul,val_one]using tG (fun g:oi=>g.1) (inv_mul_cancel ag)
     rw[this,one_mulVec]
    _=ag⁻¹.1.mulVec v₀:=(mulVec_mulVec _ _ _).symm
    _=0:=by rw[hz,mulVec_zero]
  exact bY (tH this 0)
 have ak:∀(i j:P.Idx) (x:vI),x∈P.cover i∩P.cover j→∃u:Zˣ,(P.trans i j x).mulVec v₀=(u:Z)•v₀∧
   L.trans (e i) (e j) x=(u:Z)^2:=
  oP cg ch b0 ag bN bc P hP_par L e he_det
 let ar:vI→E.Idx:=(fun x=>choose (E.covers x));have aq:∀x,x∈E.cover (ar x):=fun x=>cO (E.covers x)
 let al:P.Idx→vH→qK:=fun i p=>
  let x:=sewnProj qx p
  qz (gauge i (ar x) x*H (ar x) p)
 have D:∀(i:P.Idx) (a:E.Idx) (p:vH),sewnProj qx p∈P.cover i∩E.cover a→
  al i p=qz (gauge i a (sewnProj qx p)*H a p)∧(al i p).det=1:=by
  intro i a p ⟨aa,aw⟩;set x:=sewnProj qx p;let b:=ar x;have ci:x∈E.cover b:=aq x
  have ax:=hgauge_coc i i a b x ⟨⟨aa,aa⟩,⟨aw,ci⟩⟩;rw[P.cocycle_refl i x aa,cA]at ax
  have cz:=be a b p ⟨aw,ci⟩;have ay:gauge i b x*H b p=gauge i a x*H a p:=by rw[←cz,←cC,ax]
  obtain⟨dg,b3,bn⟩:=hgauge_G i a x ⟨aa,aw⟩;obtain⟨dh,b4,bo⟩:=b2 a p aw
  have bg:(gauge i a x*H a p).det=1:=by rw[←bn,←bo,det_mul,b3,b4,cB]
  exact⟨tG qz ay,kC (ay.symm▸bg)⟩
 let d:P.Idx→vH→pg:=fun i p=>(al i p).mulVec v₀
 have J:∀i p,sewnProj qx p∈P.cover i→d i p≠0:=by
  intro i p aa hz;set x:=sewnProj qx p;have hd:=(D i (ar x) p ⟨aa,aq x⟩).2
  have:v₀=(qz (al i p)).mulVec (d i p):=by dsimp[d];rw[mulVec_mulVec,(pH hd).2,one_mulVec]
  rw[hz,mulVec_zero]at this;exact a7 this
 have ad:∀i j p,sewnProj qx p∈P.cover i∩P.cover j→∃u:Zˣ,d j p=(u:Z)•d i p∧
   L.trans (e i) (e j) (sewnProj qx p)=(u:Z)^2:=by
  intro i j p ⟨aa,hpj⟩;set x:=sewnProj qx p;let a:=ar x;have aw:=aq x
  obtain⟨u,cP,bg⟩:=ak i j x ⟨aa,hpj⟩;have ax:=hgauge_coc i j a a x ⟨⟨aa,hpj⟩,⟨aw,aw⟩⟩
  rw[E.cocycle_refl a x aw,cB]at ax;obtain⟨gP,cQ,cj⟩:=P.mem_G i j x ⟨aa,hpj⟩
  have cR:(P.trans i j x).det=1:=cj▸cQ
  have b6:al j p=al i p*P.trans i j x:=by
   dsimp only[al];have:gauge i a x*H a p=P.trans i j x*(gauge j a x*H a p):=(by rw[←cC,ax]);symm
   calc
    qz (gauge i a x*H a p)*P.trans i j x
     =qz (gauge j a x*H a p)*(qz (P.trans i j x)*P.trans i j x):=by rw[this,p5,cC]
    _=qz (gauge j a x*H a p):=by rw[(pH cR).2,cB]
  refine⟨u,?_,bg⟩;dsimp only[d];rw[b6,←mulVec_mulVec,cP,mulVec_smul]
 have ab:∀i (k:Fin qD),∀(w:Z) (y:w∈vC k),vF w∈P.cover i→d i (qp (ql k w) (qm k (qk k y)))=
   (qd t k).mulVec (d i (qp w (qe k y))):=by
  intro i k w y au;have bh:=qe k y;have az:=qm k (qk k y)
  have b7:sewnProj qx (qp w bh)=vF w:=(qa bh).symm
  have ck:sewnProj qx (qp (ql k w) az)=vF w:=by rw[←qa az,up k y]
  let a:=ar (vF w);have b8:=aq (vF w)
  have cS:=bf a k w ((qh w).mpr bh) ((qh _).mpr az) y (b7.symm▸b8)
  have bp:qz (pd t ht k).1=qd t k:=by
   have cZ:=(pH (kP t ht k)).2;have cl:=(qY ht k).1;change(pd t ht k).1*qd t k=1 at cl
   calc
    qz (pd t ht k).1
     =qz (pd t ht k).1*((pd t ht k).1*qd t k):=by rw[cl,cB]
    _=qd t k:=by rw[←cC,cZ,cA]
  dsimp only[d]
  rw[(D i a _ (by rw[ck];exact⟨au,b8⟩)).1,
   (D i a _ (by rw[b7];exact⟨au,b8⟩)).1,ck,b7]
  change(qz (gauge i a _*H a ⟨(qx.sew k w:wG),_⟩)).mulVec v₀=_;rw[cS,←cC,p5,bp,←mulVec_mulVec];rfl
 have o:∀i,∀z∈qg,vF z∈P.cover i→∃δ:O,0<δ∧(∀w∈ball z δ,w∈qg∧vF w∈P.cover i)∧∀r:Fin 2,zA
    (fun w:Z=> @dite _ (w∈qg) (yY _) (fun y=>d i (qp w y) r) (fun _=>0)) (ball z δ):=by
  intro i z hz am;let a:=ar (vF z);have b9:=aq (vF z);have az:=(qh z).mpr hz
  have bq:∃an:O,0<an∧∀w∈ball z an,w∈qg∧vF w∈P.cover i∩E.cover a:=by
   rcases isOpen_induced_iff.mp
    (((P.isOpen_cover i).inter (E.isOpen_cover a)).preimage continuous_quot_mk)with
    ⟨V,hVo,hVe⟩
   have ho:sB (((fun u:Z=>(u:wG)) ⁻¹' V)∩qg):=(hVo.preimage continuous_coe).inter qr
   have c0:z∈((fun u:Z=>(u:wG)) ⁻¹' V)∩qg:=by
    refine⟨?_,hz⟩;have hm:sewnProj qx (qp z hz)∈P.cover i∩E.cover a:=by rw[←qa hz];exact⟨am,b9⟩
    have cm:qp z hz∈(Quot.mk (SewRel qx)) ⁻¹' (P.cover i∩E.cover a):=hm;rw[←hVe]at cm;exact cm
   obtain⟨an,av,Y⟩:=sN.mp ho z c0;refine⟨an,av,fun w y=>⟨(Y y).2,?_⟩⟩
   have hm:qp w (Y y).2∈val ⁻¹' V:=(Y y).1;rw[hVe]at hm;rw[qa (Y y).2];exact hm
  obtain⟨an,av,Y⟩:=bq
  obtain⟨δ,ai,ao,a3⟩:=op (fun p q w=>gauge i a (vF w) p q) (fun p q=>tM (H a) p q) v₀ z av
   (fun p q=>(hgauge_holo i a p q).2.1 z az ⟨am,b9⟩)
   (fun p q=>b1 a p q z az b9)
  refine⟨δ,ai,fun w y=>⟨(Y w (zP ao y)).1,(Y w (zP ao y)).2.1⟩,fun r=>(a3 r).congr fun w y=> ?_⟩
  have ae:=Y w (zP ao y);have cn:=(qh w).mpr ae.1;rw[dif_pos ae.1];dsimp only[d]
  rw[(D i a (qp w ae.1) (by rw[←qa ae.1];exact ae.2)).1,
   ←qa ae.1]
  congr 2;congr 1;ext p' q';simp[chartEval,cn,qp]
 let iP:vI→P.Idx:=(fun x=>choose (P.covers x));have ca:∀x,x∈P.cover (iP x):=fun x=>cO (P.covers x)
 let l:P.Idx→ Fin 2→Z→Z:=fun i r w=> @dite _ (w∈qg) (yY _) (fun y=>d i (qp w y) r) (fun _=>0)
 let bi:Z→pg:=fun z=> @dite _ (z∈qg) (yY _) (fun hz=>d (iP (vF z)) (qp z hz)) (fun _=>0)
 let br:Z→O:=fun z=>uW (l (iP (vF z)) 0) (l (iP (vF z)) 1) z
 have aH:∀i,∀z∈qg,vF z∈P.cover i→br z=uW (l i 0) (l i 1) z:=by
  intro i z hz am;let j:= iP (vF z);have c1:=ca (vF z);obtain⟨bj,bs,bk,aU⟩:=o i z hz am
  obtain⟨bl,bt,bm,aV⟩:=o j z hz c1;let δ:=min bj bl;have ai:=sP bs bt
  have h1:∀r,zD aD (fun w=>wF (l i r w)) (ball z δ):=fun r=>qQ yH ((aU r).mono (zP (yL _ _)))
  have h2:∀r,zD aD (fun w=>wF (l j r w)) (ball z δ):=fun r=>qQ yH ((aV r).mono (zP (yM _ _)))
  have bB:∀w∈ball z δ,(![l i 0 w,l i 1 w]:pg)≠0:=fun w y=>by
   have hb:=bk w (zP (yL _ _) y)
   have:(![l i 0 w,l i 1 w]:pg)=d i (qp w hb.1):=by ext r;fin_cases r<;>simp[l,hb.1]
   rw[this];exact J i _ (by rw[←qa hb.1];exact hb.2)
  have co:∀w∈ball z δ,(![l j 0 w,l j 1 w]:pg)≠0:=fun w y=>by
   have hb:=bm w (zP (yM _ _) y)
   have:(![l j 0 w,l j 1 w]:pg)=d j (qp w hb.1):=by ext r;fin_cases r<;>simp[l,hb.1]
   rw[this];exact J j _ (by rw[←qa hb.1];exact hb.2)
  have cp:=bB z (yG ai);have bM:=co z (yG ai)
  have c2:l i 0 z≠0∨l i 1 z≠0:=by
   by_contra h;push Not at h;exact cp (by ext r;fin_cases r<;>simp[h.1,h.2])
  have c3:l j 0 z≠0∨l j 1 z≠0:=by
   by_contra h;push Not at h;exact bM (by ext r;fin_cases r<;>simp[h.1,h.2])
  obtain⟨cb,bu,c4⟩:=(L.holo (e i) (e j)).2.1 z ((qh z).mpr hz) ⟨by rwa[he_cov],by rwa[he_cov]⟩
  let η:=min δ cb;have c5:0<η:=sP ai bu;have cc:ball z η⊆ball z bj:=zP (yP (yL _ _) (yL _ _))
  have cd:ball z η⊆ball z bl:=zP (yP (yL _ _) (yM _ _))
  have c6:∀w∈ball z η,0<wF (l i 0 w)+wF (l i 1 w):=fun w y=>by
   have hn:=bB w (zP (yL _ _) y);by_cases h0:l i 0 w=0
   · have a1:l i 1 w≠0:=fun a1=>hn (by ext r;fin_cases r<;>simp[h0,a1])
     exact sM (xA _) (xB.mpr a1)
   · exact add_pos_of_pos_of_nonneg (xB.mpr h0) (xA _)
  have c7:0<wF (l j 0 z)+wF (l j 1 z):=by
   by_cases h0:l j 0 z=0
   · have a1:l j 1 z≠0:=fun a1=>bM (by ext r;fin_cases r<;>simp[h0,a1])
     exact sM (xA _) (xB.mpr a1)
   · exact add_pos_of_pos_of_nonneg (xB.mpr h0) (xA _)
  dsimp only[br]
  refine(oE c5 ((aU 0).mono cc) ((aU 1).mono cc) ((aV 0).mono cd) ((aV 1).mono cd)
   (c4.mono (zP (yM _ _)))
   (L.ne_zero (e i) (e j) _ ⟨by rwa[he_cov],by rwa[he_cov]⟩) c6 c7
   fun w y=> ?_).symm
  have a8:=bk w (cc y);have c8:=bm w (cd y)
  obtain⟨u,bv,bw⟩:=ad i j (qp w a8.1) (by rw[←qa a8.1];exact⟨a8.2,c8.2⟩);rw[←qa a8.1]at bw
  have cq:l j 0 w=(u:Z)*l i 0 w:=by simpa[l,a8.1]using tH bv 0
  have cr:l j 1 w=(u:Z)*l i 1 w:=(by simpa[l,a8.1]using tH bv 1);dsimp only[l]at cq cr
  rw[cq,cr,bw,map_mul,map_mul,sR,←xC];ring
 let cs:ut qg:=oh P.cover iP ca d J
  (fun i j p hp=>let ⟨u,hu,_⟩:=ad i j p hp;⟨u,hu⟩)
  l (fun i r w y=>dif_pos y) o
  bi (fun z hz=>dif_pos hz) br (fun _=>rfl) aH
 let ϕ:P.Idx→vH→O:=(fun i p=>qS (d i p));let sc:P.Idx→P.Idx→vI→O:=fun i j x=>‖L.trans (e i) (e j) x‖
 have hϕ_pos:∀i p,sewnProj qx p∈P.cover i→0<ϕ i p:=by
  intro i p aa;by_contra ct
  have h0:d i p 0=0:=normSq_eq_zero.mp (by
    dsimp[ϕ,qS]at ct;linarith[xA (d i p 0),
    xA (d i p 1)])
  have h1:d i p 1=0:=normSq_eq_zero.mp (by
    dsimp[ϕ,qS]at ct;linarith[xA (d i p 0),
    xA (d i p 1)])
  refine J i p aa ?_;ext r;fin_cases r<;>[simpa using h0;simpa using h1]
 have ⟨a9,ba⟩:=u6 t P.cover P.isOpen_cover P.covers
  sc (fun i j x hx=>rD.mpr (L.ne_zero (e i) (e j) x
   ⟨by rw[he_cov];exact hx.1,by rw[he_cov];exact hx.2⟩))
  ϕ hϕ_pos
  (fun i j p hp=>by
   obtain⟨u,bv,bw⟩:=ad i j p hp;dsimp only[ϕ,sc,qS];rw[bw,sR,←xC,bv]
   simp[map_mul];ring)
  (fun i z hz am=>by
   obtain⟨δ,ai,hb,hd⟩:=o i z hz am
   have hc:=((qQ yH (hd 0)).add (qQ yH (hd 1))).log fun w y=>by
    have ae:=hb w y;simpa[l,ae.1,ϕ,qS]using(hϕ_pos i (qp w ae.1) (by rw[←qa ae.1];exact ae.2)).ne'
   exact⟨δ,ai,fun w y=>(hb w y).1,hc.congr fun w y=>by have ae:=hb w y;simp[ae.1,ϕ,qS]⟩)
  (fun i aJ=>by
   let a:=ar (sewnInfty qx);have bx:=aq (sewnInfty qx)
   rcases isOpen_induced_iff.mp
    (((P.isOpen_cover i).inter (E.isOpen_cover a)).preimage continuous_quot_mk)with
    ⟨V,hVo,hVe⟩
   have ce:(infty:wG)∈V:=by change vG∈val ⁻¹' V;rw[hVe];exact⟨aJ,bx⟩
   obtain⟨R,hR⟩:=((isOpen_iff_of_mem ce).mp hVo).2.isBounded.exists_pos_norm_le
   let B:O:=max R (1000*((ud:O)+2)+2);have c9:0<B:=zR (by unfold ud;norm_num) (yO _ _)
   let a4:Fin 2→ Fin 2→Z→Z:=fun p q Q=>
    @ite _ (Q=0) (yY _) (gauge i a (sewnInfty qx) p q) (gauge i a (vF Q⁻¹) p q)
   obtain⟨δ,ai,ao,a3⟩:=op a4 (fun p q=> inftyChartEval (H a) p q) v₀ 0 (rQ.mpr c9)
    (fun p q=>(hgauge_holo i a p q).2.2 ⟨aJ,bx⟩)
    (fun p q=>bd a p q bx)
   let ah:Fin 2→Z→Z:=fun r Q=>
    (qz (of (fun p q=>a4 p q Q)*of (fun p q=> inftyChartEval (H a) p q Q))).mulVec v₀ r
   have af:∀Q∈ball (0:Z) δ,(Q=0→∀r,ah r Q=d i (vG) r)∧(Q≠0→∃hp:((Q⁻¹:Z):wG)∈vH,
     sewnProj qx ⟨((Q⁻¹:Z):wG),hp⟩∈P.cover i∧
     ∀r,ah r Q=d i ⟨((Q⁻¹:Z):wG),hp⟩ r):=by
    intro Q ap;rw[rZ,wM]at ap;refine⟨fun h0 r=> ?_,fun h0=> ?_⟩
    · dsimp only[d,ah];rw[(D i a (inftyPt qx) ⟨aJ,bx⟩).1];congr 2;congr 1
      · ext p' q';simp[a4,h0,sewnInfty]
      · ext p' q';simp[inftyChartEval,h0]
    · have da:B<‖Q⁻¹‖:=by rw[sS];exact lt_inv_of_lt_inv₀ (rD.mpr h0) (zR ap ao)
      have cu:Q⁻¹∈qg:=pY (zS (yO _ _) da);have hp:=(qh Q⁻¹).mpr cu
      have a5:sewnProj qx ⟨((Q⁻¹:Z):wG),hp⟩∈P.cover i∩E.cover a:=by
       have db:((Q⁻¹:Z):wG)∈V:=by by_contra dc;linarith[hR.2 Q⁻¹ dc,yN R (1000*((ud:O)+2)+2)]
       exact(Set.ext_iff.mp hVe ⟨((Q⁻¹:Z):wG),hp⟩).mp db
      refine⟨hp,a5.1,fun r=> ?_⟩;dsimp only[d,ah];rw[(D i a _ a5).1]
      have dd:vF Q⁻¹=sewnProj qx ⟨((Q⁻¹:Z):wG),hp⟩:=qa cu;congr 2;congr 1
      · ext p' q';simp[a4,h0,dd]
      · ext p' q';simp[inftyChartEval,chartEval,h0,hp]
   refine⟨δ,ai,(((qQ yH (a3 0)).add (qQ yH (a3 1))).log fun Q ap=> ?_).congr fun Q ap=> ?_⟩
   · change wF (ah 0 Q)+wF (ah 1 Q)≠0;by_cases h0:Q=0
     · rw[(af Q ap).1 h0 0,(af Q ap).1 h0 1];exact(hϕ_pos i _ aJ).ne'
     · rcases (af Q ap).2 h0 with⟨hp,a5,ay⟩
       rw[ay 0,ay 1];exact(hϕ_pos i _ a5).ne'
   · change _=log (wF (ah 0 Q)+wF (ah 1 Q));by_cases h0:Q=0
     · rw[(af Q ap).1 h0 0,(af Q ap).1 h0 1];simp only[h0,↓reduceDIte,ϕ,qS]
     · rcases (af Q ap).2 h0 with⟨hp,_,ay⟩
       rw[ay 0,ay 1];simp only[h0,↓reduceDIte,hp,ϕ,qS])
  (fun i k hk w y au=>by dsimp only[ϕ];rw[ab i k w y au];exact kp t hk _)
  pD (by norm_num:(0:O)<4)
  (by
   have dr:=kc;have aa:=pi_le_four
   have:4*pi*log pq/log (1/(16*qs))=4*pi*(log pq/log (1/(16*qs))):=by ring
   rw[this];nlinarith[eF])
  (fun i w y au=>by
   dsimp only[ϕ];rw[ab i qb w y au]
   exact oG ht (J i _ (by rw[←qa (qe qb y)];exact au)))
  cs
  (fun k hk w y=>by
   have bh:=qe k y;have az:=qm k (qk k y);let i:= iP (vF w);have au:=ca (vF w)
   let j:= iP (vF (ql k w));have de:j= i:=(by dsimp[j,i];rw[up k y]);refine⟨1,bY,?_⟩
   dsimp only[cs,oh,bi];rw[dif_pos az,dif_pos bh,one_smul]
   change d j _=_;rw[de];exact ab i k w y au)
  (fun i z hz am=>by
   obtain⟨δ,ai,hb,hd⟩:=o i z hz am
   have bz:(fun w=> @dite _ (w∈qg) (yY _) (fun y=>log (ϕ i (qp w y))) (fun _=>0))=ᶠ[nhds z]
    fun w=>log (wF (l i 0 w)+wF (l i 1 w)):=by
    filter_upwards[yF z ai]with w y;simp[l,(hb w y).1,ϕ,qS]
   rw[uZ bz,uA isOpen_ball (mem_ball_self ai) (hd 0) (hd 1) (by
     simpa[l,hz,ϕ,qS]using hϕ_pos i (qp z hz) (by rwa[←qa hz]))]
   change _=4*br z;rw[aH i z hz am])
  (fun i x=>h (e i) x)
  (fun i x hx=>hh_pos (e i) x (by rwa[he_cov]))
  (fun i j x hx=>hh_tr (e i) (e j) x ⟨by rw[he_cov];exact hx.1,by rw[he_cov];exact hx.2⟩)
  (fun i z hz am=>hh_C (e i) z ((qh z).mpr hz) (by rwa[he_cov]))
  (fun i aJ=>hh_inf (e i) (by rwa[he_cov]))
  (fun z=> -4*pi*κ z)
  (fun i z hz am=>by
   rw[hκ (e i) z ((qh z).mpr hz) (by rwa[he_cov])];have aa:pi≠0:=pi_ne_zero
   have df:planarLaplacian (fun w=>log (h (e i) (vF w))) z=um (fun w=>log (h (e i) (vF w))) z:=rfl
   rw[df];field_simp[aa])
 have a6:κ=fun z=>(-(1/(4*pi)))*(-4*pi*κ z):=by funext z;field_simp[pi_ne_zero]
 refine⟨by rw[a6];exact a9.const_mul _,?_⟩;rw[a6,integral_const_mul]
 exact mul_neg_of_neg_of_pos (by have:=eF;exact neg_neg_of_pos (by positivity))
  ba
private lemma kQ(t:O)(ht:t∈dH)(l:vH→qK)(av:∀(a b:Fin 2),∀z∈qg,∃δ:O,0<δ∧zA (tM l a b) (ball z δ))
 (ae:∀a b:Fin 2,∃δ:O,0<δ∧zA (inftyChartEval l a b) (ball 0 δ))
 (bp:∀p,(l p).det=1)
 (bq:∀(k:Fin qD),∀(w:Z) (j:w∈vC k),l (qp (ql k w) (qm k (qk k j)))*qj t k=qj t k*l (qp w (qe k j))):
 ∃ε:Z,(ε=1∨ε= -1)∧∀p,l p=ε•(1:qK):=by
 have a9:∀(k:Fin qD),∀(w:Z) (j:w∈vC k),l (qp (ql k w) (qm k (qk k j)))=
   qj t k*l (qp w (qe k j))*qd t k:=by
  intro k w j;rw[←bq k w j,cC,(qY ht k).1,cB]
 let τ:vH→Z:=(fun p=>(2:Z)⁻¹*(l p 0 0+l p 1 1));let aF:vH→Z:=fun p=>(2:Z)⁻¹*(l p 0 0-l p 1 1)
 let bF:vH→Z:=(fun p=>l p 0 1);let cF:vH→Z:=fun p=>l p 1 0
 have d:∀(k:Fin qD),∀w (j:w∈vC k),let pz:=qp (ql k w) (qm k (qk k j))
  let Q:=qp w (qe k j)
  τ pz=τ Q∧
  (k.1=0→aF pz=aF Q∧bF pz=(p9 t)⁻¹^2*bF Q∧cF pz=p9 t^2*cF Q)∧
  (k.1≠0→(k.1-1) % 2=0→aF pz= -aF Q∧bF pz= -cF Q∧cF pz= -bF Q)∧
  (k.1≠0→(k.1-1) % 2≠0→aF pz=aF Q∧bF pz= -bF Q∧cF pz= -cF Q):=by
  intro k w j pz Q;have hc:=a9 k w j;have cb:=tH (tH hc 0) 0;have cc:=tH (tH hc 0) 1
  have cd:=tH (tH hc 1) 0;have ce:=tH (tH hc 1) 1;have c7:p9 t*(p9 t)⁻¹=1:=xH (os ht)
  have bN:I*I= -1:=I_mul_I;by_cases af:k.1=0
  · have cx:(p9 t)⁻¹*p9 t=1:=xI (os ht)
    have a4:l pz 0 0=l Q 0 0:=by
     rw[cb];dsimp only[Q];simp[qj,qd,af,mul_apply,vecMul,dotProduct,sum_univ_two]
     linear_combination l Q 0 0*c7
    have a5:l pz 1 1=l Q 1 1:=by
     rw[ce];dsimp only[Q];simp[qj,qd,af,mul_apply,vecMul,dotProduct,sum_univ_two]
     linear_combination l Q 1 1*cx
    have br:l pz 0 1=(p9 t)⁻¹^2*l Q 0 1:=by
     rw[cc];dsimp only[Q];simp[qj,qd,af,mul_apply,vecMul,dotProduct,sum_univ_two];ring
    have bs:l pz 1 0=p9 t^2*l Q 1 0:=by
     rw[cd];dsimp only[Q];simp[qj,qd,af,mul_apply,vecMul,dotProduct,sum_univ_two];ring
    exact⟨by
     simp only[τ,a4,a5],
     fun _=>⟨by simp only[aF,a4,a5],br,bs⟩,
     fun h=>elim (h af),fun h=>elim (h af)⟩
  · by_cases am:(k.1-1) % 2=0
    · have a4:l pz 0 0=l Q 1 1:=by
       rw[cb];simp[qj,qd,af,am,u1,mul_apply,vecMul,dotProduct,sum_univ_two];rfl
      have a5:l pz 1 1=l Q 0 0:=by
       rw[ce];simp[qj,qd,af,am,u1,mul_apply,vecMul,dotProduct,sum_univ_two];rfl
      have br:l pz 0 1= -l Q 1 0:=by
       rw[cc];simp[qj,qd,af,am,u1,mul_apply,vecMul,dotProduct,sum_univ_two];rfl
      have bs:l pz 1 0= -l Q 0 1:=by
       rw[cd];simp[qj,qd,af,am,u1,mul_apply,vecMul,dotProduct,sum_univ_two];rfl
      exact⟨by
       simp only[τ,a4,a5];ring,fun h=>elim (af h),
       fun _ _=>⟨by simp only[aF,a4,a5];ring,br,bs⟩,
       fun _ h=>elim (h am)⟩
    · have a4:l pz 0 0=l Q 0 0:=by
       rw[cb];dsimp only[Q];simp[qj,qd,af,am,uB,mul_apply,vecMul,dotProduct,sum_univ_two]
       linear_combination -l Q 0 0*bN
      have a5:l pz 1 1=l Q 1 1:=by
       rw[ce];dsimp only[Q];simp[qj,qd,af,am,uB,mul_apply,vecMul,dotProduct,sum_univ_two]
       linear_combination -l Q 1 1*bN
      have br:l pz 0 1= -l Q 0 1:=by
       rw[cc];dsimp only[Q];simp[qj,qd,af,am,uB,mul_apply,vecMul,dotProduct,sum_univ_two]
       linear_combination l Q 0 1*bN
      have bs:l pz 1 0= -l Q 1 0:=by
       rw[cd];dsimp only[Q];simp[qj,qd,af,am,uB,mul_apply,vecMul,dotProduct,sum_univ_two]
       linear_combination l Q 1 0*bN
      exact⟨by
       simp only[τ,a4,a5],fun h=>elim (af h),
       fun _ h=>elim (am h),fun _ _=>⟨by simp only[aF,a4,a5],br,bs⟩⟩
 have ar:∀(g:vH→Z),(∀(k:Fin qD),∀(w:Z) (j:w∈vC k),g (qp (ql k w) (qm k (qk k j)))=
    g (qp w (qe k j)))→
  (∀z∈qg,∃δ:O,0<δ∧zA (fun w:Z=> @dite Z ((w:wG)∈vH) (yY _) (fun h=>g ⟨(w:wG),h⟩) (fun _=>0))
   (ball z δ))→
  (∃δ:O,0<δ∧zA (fun ζ:Z=> @ite Z (ζ=0) (yY _) (g (vG)) (@dite Z (((ζ⁻¹:Z):wG)∈vH)
     (yY _) (fun h=>g ⟨((ζ⁻¹:Z):wG),h⟩) (fun _=>0)))
   (ball 0 δ))→
  ∀p,g p=g (vG):=by
  intro g b6 c8 cf
  let G:vI→Z:=Quot.lift g fun p q hr=>by
   rcases hr with rfl | ⟨k,w,j,hp,hq⟩ | ⟨k,w,j,hp,hq⟩
   · rfl
   · have ep:p=qp w (qe k j):=tI hp;have eq:q=qp (ql k w) (qm k (qk k j)):=tI hq;rw[ep,eq,b6 k w j]
   · have eq:q=qp w (qe k j):=tI hp;have ep:p=qp (ql k w) (qm k (qk k j)):=tI hq;rw[ep,eq,b6 k w j]
  have bt:IsHolomorphicOnSurface qx univ G:=by
   refine⟨isOpen_univ,fun z bu _=> ?_,fun _=> ?_⟩
   · obtain⟨H,o,aw⟩:=c8 z ((qh z).mp bu);obtain⟨ah,aa,cg⟩:=sN.mp qr z ((qh z).mp bu)
     exact⟨min H ah,sP o aa,(aw.mono (zP (yL _ _))).congr fun w j=>by
       have ba:=cg (zP (yM _ _) j);have a0:=(qh w).mpr ba
       simp[a0,qa ba,G,qp,sewnProj]⟩
   · obtain⟨H,o,aw⟩:=cf;let B:O:=1000*((ud:O)+2)+2;have ch:0<B:=by unfold B ud;norm_num
     refine⟨min H B⁻¹,sP o (rQ.mpr ch),(aw.mono (zP (yL _ _))).congr fun ζ al=> ?_⟩;by_cases h0:ζ=0
     · simp[h0,G,sewnInfty,sewnProj]
     · rw[rZ,wM]at al
       have ci:B<‖ζ⁻¹‖:=by rw[sS];exact lt_inv_of_lt_inv₀ (rD.mpr h0) (zR al (yM _ _))
       have b0:ζ⁻¹∈qg:=pY ci;have hp:=(qh ζ⁻¹).mpr b0;simp[h0,hp,qa b0,G,qp,sewnProj]
  exact fun p=>kG G bt (sewnProj qx p)
 have bb:∀p,τ p=τ (vG):=ar τ (fun k w j=>(d k w j).1) (fun z hz=>by
    obtain⟨H,o,ax⟩:=av 0 0 z hz;obtain⟨ah,aa,ay⟩:=av 1 1 z hz;obtain⟨bc,a1,bv⟩:=sN.mp qr z hz
    let δ:=min (min H ah) bc
    exact⟨δ,sP (sP o aa) a1,((zY (2:Z)⁻¹).mul ((ax.mono (zP (yP (yL _ _) (yL _ _)))).add
       (ay.mono (zP (yP (yL _ _) (yM _ _)))))).congr
     fun w j=>by
      have hp:=(qh w).mpr (bv (zP (yM _ _) j))
      simp[chartEval,hp,τ]⟩)
   (by
    obtain⟨H,o,ax⟩:=ae 0 0;obtain⟨ah,aa,ay⟩:=ae 1 1
    exact⟨min H ah,sP o aa,((zY (2:Z)⁻¹).mul ((ax.mono (zP (yL _ _))).add
       (ay.mono (zP (yM _ _))))).congr fun ζ _=>by
      by_cases h0:ζ=0<;>simp[inftyChartEval,chartEval,h0,τ];split_ifs<;>simp⟩)
 have az:∀p,aF p^2=aF (vG)^2:=ar (fun p=>aF p^2) (fun k w j=>by
    have he:=d k w j;by_cases af:k.1=0
    · rw[(he.2.1 af).1]
    · by_cases hp:(k.1-1) % 2=0
      · rw[(he.2.2.1 af hp).1,neg_sq]
      · rw[(he.2.2.2 af hp).1])
   (fun z hz=>by
    obtain⟨H,o,ax⟩:=av 0 0 z hz;obtain⟨ah,aa,ay⟩:=av 1 1 z hz;obtain⟨bc,a1,bv⟩:=sN.mp qr z hz
    let δ:=min (min H ah) bc
    exact⟨δ,sP (sP o aa) a1,(((zY (2:Z)⁻¹).mul ((ax.mono (zP (yP (yL _ _) (yL _ _)))).sub
       (ay.mono (zP (yP (yL _ _) (yM _ _)))))).pow 2).congr
     fun w j=>by
      have hp:=(qh w).mpr (bv (zP (yM _ _) j))
      simp[chartEval,hp,aF]⟩)
   (by
    obtain⟨H,o,ax⟩:=ae 0 0;obtain⟨ah,aa,ay⟩:=ae 1 1
    exact⟨min H ah,sP o aa,(((zY (2:Z)⁻¹).mul ((ax.mono (zP (yL _ _))).sub
       (ay.mono (zP (yM _ _))))).pow 2).congr fun ζ _=>by
      by_cases h0:ζ=0<;>simp[inftyChartEval,chartEval,h0,aF];split_ifs<;>simp⟩)
 let i:Fin qD:=⟨1,by unfold qD ud;omega⟩;let ai:Z:=qc i+(1/3:Z)
 have aA:ai∈vC i:=by
  change q3 i<‖ai-qc i‖∧‖ai-qc i‖<1/2;rw[show ai-qc i=(1/3:Z)from zV _ _]
  simp only[q3,show i.1≠0 by norm_num,↓reduceIte];norm_num
 have y:∀a b:Fin 2,zA (tM l a b) qg:=fun a b z hz=>by
  obtain⟨δ,aH,hd⟩:=av a b z hz;exact(hd.differentiableAt (yF z aH)).differentiableWithinAt
 have bw:∀p,aF p=0:=by
  set a6:=aF (vG)
  let aC:Z→Z:=fun z=>(2:Z)⁻¹*
   (tM l 0 0 z-tM l 1 1 z)
  have bx:zA aC qg:=(zY _).mul ((y 0 0).sub (y 1 1))
  have ao:∀z (hz:z∈qg),aC z=aF (qp z hz):=fun z hz=>by
   have hp:=(qh z).mpr hz;simp[aC,aF,chartEval,hp,qp]
  have bz:(∀z∈qg,aC z-a6=0)∨(∀z∈qg,aC z+a6=0):=oo (bx.sub (zY _)) (bx.add (zY _)) fun z hz=>by
     rw[ao z hz];linear_combination az (qp z hz)
  have cj:a6=0:=by
   have bA:=((d i ai aA).2.2.1 (by norm_num) rfl).1;have h1:=qe i aA;have h2:=qm i (qk i aA)
   rcases bz with h | h
   · have e1:=sub_eq_zero.mp (h ai h1);have e2:=sub_eq_zero.mp (h (ql i ai) h2)
     rw[ao ai h1]at e1;rw[ao _ h2,bA,e1]at e2
     exact(mul_eq_zero.mp (show(2:Z)*a6=0 by linear_combination -e2)).resolve_left
      two_ne_zero
   · have e1:=add_eq_zero_iff_eq_neg.mp (h ai h1)
     have e2:=add_eq_zero_iff_eq_neg.mp (h (ql i ai) h2);rw[ao ai h1]at e1;rw[ao _ h2,bA,e1]at e2
     exact(mul_eq_zero.mp (show(2:Z)*a6=0 by linear_combination e2)).resolve_left
      two_ne_zero
  intro p;exact sq_eq_zero_iff.mp (by rw[az p,cj,zero_pow two_ne_zero])
 set J:=τ (vG)
 have a2:∀p,l p 0 0=J∧l p 1 1=J:=fun p=>by
  have h1:=bb p;have h2:=bw p;dsimp only[τ,aF]at h1 h2
  exact⟨by linear_combination h1+h2,by linear_combination h1-h2⟩
 have b1:∀p,bF p*cF p=J^2-1:=fun p=>by
  have hd:=bp p;rw[wC,(a2 p).1,(a2 p).2]at hd;dsimp[bF,cF];linear_combination -hd
 by_cases a3:J^2-1=0
 · have b2:J=1∨J= -1:=by
    rcases mul_eq_zero.mp (show(J-1)*(J+1)=0 by linear_combination a3)with h | h
    · exact inl (sub_eq_zero.mp h)
    · exact inr (eq_neg_of_add_eq_zero_left h)
   have cP:(∀z∈qg,tM l 0 1 z=0)∨(∀z∈qg,tM l 1 0 z=0):=oo (y 0 1) (y 1 0) fun z hz=>by
     have hp:=(qh z).mpr hz;simpa[chartEval,hp,bF,cF,a3]using b1 ⟨(z:wG),hp⟩
   have be:∀z∈qg,tM l 0 1 z=0∧tM l 1 0 z=0:=by
    have bg:∀(a b:Fin 2),(∀z∈qg,tM l a b z=0)→(∀w∈vC i,tM l b a w= -tM l a b (ql i w))→
     ∀z∈qg,tM l b a z=0:=by
     intro a b ha da;have bm:sB (vC i):=(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
     have bn:∀w∈vC i,tM l b a w=0:=fun w j=>by rw[da w j,ha _ (qm i (qk i j)),neg_zero]
     exact fun z hz=>AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun u hu=>(y b a).analyticAt (qr.mem_nhds hu))
      pj.isPreconnected (qe i aA)
      (by filter_upwards[bm.mem_nhds aA]with w j;exact bn w j) hz
    have ck:∀w∈vC i,tM l 1 0 w= -tM l 0 1 (ql i w):=by
     intro w j;have e:=((d i w j).2.2.1 (by norm_num) rfl).2.1;have Q:=(qh w).mpr (qe i j)
     have pz:=(qh _).mpr (qm i (qk i j));simp only[chartEval,Q,pz,↓reduceDIte]
     exact neg_eq_iff_eq_neg.mp e.symm
    have cl:∀w∈vC i,tM l 0 1 w= -tM l 1 0 (ql i w):=by
     intro w j;have e:=((d i w j).2.2.1 (by norm_num) rfl).2.2;have Q:=(qh w).mpr (qe i j)
     have pz:=(qh _).mpr (qm i (qk i j));simp only[chartEval,Q,pz,↓reduceDIte]
     exact neg_eq_iff_eq_neg.mp e.symm
    rcases cP with h | h
    · exact fun z hz=>⟨h z hz,bg 0 1 h ck z hz⟩
    · exact fun z hz=>⟨bg 1 0 h cl z hz,h z hz⟩
   have aJ:∀a b:Fin 2,(∀z∈qg,tM l a b z=0)→ l (vG) a b=0:=by
    intro a b h0;obtain⟨δ,aH,hd⟩:=ae a b;have hc:=hd.continuousOn.continuousAt (yF 0 aH)
    let B:O:=1000*((ud:O)+2)+2
    have cQ:Tendsto (fun n:ℕ=>((B+(n:O)+1:Z))⁻¹) atTop (nhds 0):=by
     have h1:Tendsto (fun n:ℕ=>B+(n:O)+1) atTop atTop:=Filter.tendsto_atTop_add_const_right _ 1
       (Filter.tendsto_atTop_add_const_left _ B tendsto_natCast_atTop_atTop)
     refine Metric.tendsto_atTop.mpr fun ε db=> ?_
     obtain⟨N,hN⟩:=Filter.eventually_atTop.mp (h1.eventually_gt_atTop ε⁻¹);refine⟨N,fun n hn=> ?_⟩
     have bh:0<B+(n:O)+1:=by unfold B ud;positivity
     have cm:‖((B+(n:O)+1:Z))⁻¹‖=(B+(n:O)+1)⁻¹:=by
      rw[sS,show‖(B+(n:O)+1:Z)‖=B+(n:O)+1 by
       rw[show(B+(n:O)+1:Z)=((B+(n:O)+1:O):Z)by push_cast;rfl,norm_real,norm_eq_abs,abs_of_pos bh]]
     rw[wM,cm];exact inv_lt_of_inv_lt₀ db (hN n hn)
    have cR:∀n:ℕ,inftyChartEval l a b ((B+(n:O)+1:Z))⁻¹=0:=by
     intro n;have bh:0<B+(n:O)+1:=by unfold B ud;positivity
     have co:((B+(n:O)+1:Z))⁻¹≠0:= inv_ne_zero (by
      rw[show(B+(n:O)+1:Z)=((B+(n:O)+1:O):Z)by push_cast;rfl]
      exact xD.mpr bh.ne')
     simp only[inftyChartEval,co,↓reduceIte,inv_inv];refine h0 _ fun k=> ?_
     have cm:‖(B+(n:O)+1:Z)‖=B+(n:O)+1:=by
      rw[show‖(B+(n:O)+1:Z)‖=B+(n:O)+1 by
       rw[show(B+(n:O)+1:Z)=((B+(n:O)+1:O):Z)by push_cast;rfl,norm_real,norm_eq_abs,abs_of_pos bh]]
     have ⟨cp,cn⟩:=q9 k;have tp:=zQ (B+(n:O)+1:Z) (qf k) 0;have tn:=zQ (B+(n:O)+1:Z) (qc k) 0
     simp only[sub_zero,cm]at tp tn;have:=qF k
     exact⟨by
      dsimp[B]at*;linarith[cast_nonneg (α:=O) n],
      by dsimp[B]at*;linarith[cast_nonneg (α:=O) n]⟩
    have cS:=hc.tendsto.comp cQ
    have cq:Tendsto (inftyChartEval l a b ∘ fun n:ℕ=>((B+(n:O)+1:Z))⁻¹) atTop (nhds 0):=
     (tendsto_const_nhds (x:=(0:Z))).congr fun n=>(cR n).symm
    have cZ:=tendsto_nhds_unique cS cq;simpa only[inftyChartEval,↓reduceIte]using cZ
   refine⟨J,b2,fun p=> ?_⟩;obtain⟨q,hq⟩:=p
   have bi:l ⟨q,hq⟩ 0 1=0∧l ⟨q,hq⟩ 1 0=0:=by
    cases q with
    | infty=>exact⟨aJ 0 1 fun z hz=>(be z hz).1,aJ 1 0 fun z hz=>(be z hz).2⟩
    | coe z=>
     have hb:=be z ((qh z).mp hq);simpa[chartEval,hq]using hb
   ext r s;fin_cases r<;>fin_cases s<;>simp[(a2 ⟨q,hq⟩).1,(a2 ⟨q,hq⟩).2,bi.1,bi.2]
 ·
  exfalso;let β:Z:=Complex.exp (Complex.log (J^2-1)/2)
  have bk:β^2=J^2-1:=by
   dsimp[β];rw[←exp_nat_mul];rw[show(2:ℕ)*(Complex.log (J^2-1)/2)=Complex.log (J^2-1)by ring]
   exact exp_log a3
  have D:β≠0:=exp_ne_zero _
  have ab:∀p,bF p≠0:=fun p h0=>by have:=b1 p;rw[h0,zero_mul]at this;exact a3 this.symm
  let bC:Z→Z:=tM l 0 1;have aj:zA bC qg:=y 0 1
  have ak:∀z∈qg,bC z≠0:=fun z hz=>by
   have hp:=(qh z).mpr hz;simpa[bC,chartEval,hp,bF]using ab ⟨(z:wG),hp⟩
  let ϕA:Unit→vH→O:=fun _ p=>(wF (bF p)+wF β)^2/wF (bF p)
  have hϕA_pos:∀p,0<ϕA () p:=fun p=>by have:=xB.mpr (ab p);have:=xB.mpr D;dsimp[ϕA];positivity
  let bl:ut qg:=
   {li:=fun z=> ![bC z,β]
    ey:=uW bC (fun _=>β)
    ln:=fun z _ h0=>D (tH h0 1)
    en:=fun _ _=>by dsimp[uW];exact sG (xA _) (yU _)
    ec:=by
     have hd:tA (deriv bC) qg:=(aj.deriv qr).continuousOn
     have c0:tA (fun z=>wF (bC z*deriv (fun _:Z=>β) z - β*deriv bC z)) qg:=xE.comp_continuousOn
       ((aj.continuousOn.mul ((continuousOn_const (c:=(0:Z))).congr fun z _=>deriv_const z β)).sub
        (yA.mul hd))
     exact c0.div (((xE.comp_continuousOn aj.continuousOn).add yA).pow 2) fun z _=>
       pow_ne_zero 2 (wS (sM (xA (bC z)) (xB.mpr D)))
    lf:=fun z hz=>by
     obtain⟨δ,aH,hb⟩:=sN.mp qr z hz
     exact⟨δ,bC,fun _=>β,aH,aj.mono hb,zY β,fun _ _ h0=>D (tH h0 1),fun _ _=>⟨1,bY,by simp⟩,
      fun _ _=>by simp only[uW,normSq_eq_norm_sq]⟩}
  have ⟨_,bB⟩:=u6 t (Idx0:=Unit) (fun _=>univ)
   (fun _=> isOpen_univ) (fun _=>⟨(),trivial⟩) (fun _ _ _=>1)
   (fun _ _ _ _=>bZ) ϕA (fun _ p _=>hϕA_pos p)
   (fun _ _ _ _=>(cA _).symm)
   (fun _ z hz _=>by
    obtain⟨δ,aH,hb⟩:=sN.mp qr z hz;have a7:=qQ yH (aj.mono hb)
    have hc:zD aD (fun w=>log ((wF (bC w)+wF β)^2/wF (bC w))) (ball z δ):=
     (((a7.add contDiffOn_const).pow 2).div a7 fun w j=>(xB.mpr (ak w (hb j))).ne').log fun w j=>by
      exact wS (div_pos (wP (add_pos (xB.mpr (ak w (hb j))) (xB.mpr D))) (xB.mpr (ak w (hb j))))
    exact⟨δ,aH,fun w j=>hb j,hc.congr fun w j=>by
     have hp:=(qh w).mpr (hb j);dsimp only[ϕA,bF,qp]
     simp[hb j,bC,chartEval,hp]⟩)
   (fun() _=>by
    obtain⟨H,o,aw⟩:=ae 0 1;let bI:= inftyChartEval l 0 1;let B:O:=1000*((ud:O)+2)+2
    have ch:0<B:=(by unfold B ud;norm_num);let δ:=min H B⁻¹
    have a7:=qQ (U:=ball (0:Z) δ) yH (aw.mono (zP (yL _ _)))
    have au:∀ζ∈ball (0:Z) δ,(ζ=0→bI ζ=bF (vG))∧(ζ≠0→∃hp:((ζ⁻¹:Z):wG)∈vH,
      bI ζ=bF ⟨((ζ⁻¹:Z):wG),hp⟩):=by
     intro ζ al;refine⟨fun h0=>by simp[bI,inftyChartEval,h0,bF],fun h0=> ?_⟩;rw[rZ,wM]at al
     have ci:B<‖ζ⁻¹‖:=by rw[sS];exact lt_inv_of_lt_inv₀ (rD.mpr h0) (zR al (yM _ _))
     have b0:ζ⁻¹∈qg:=pY ci;have hp:=(qh ζ⁻¹).mpr b0
     exact⟨hp,by
      simp[bI,inftyChartEval,chartEval,
      h0,hp,bF]⟩
    have aU:∀ζ∈ball (0:Z) δ,0<wF (bI ζ):=fun ζ al=>by
     by_cases h0:ζ=0
     · rw[(au ζ al).1 h0];exact xB.mpr (ab _)
     · rcases (au ζ al).2 h0 with⟨hp,he⟩
       rw[he];exact xB.mpr (ab _)
    refine⟨δ,sP o (rQ.mpr ch),
     ((((a7.add contDiffOn_const).pow 2).div a7 fun ζ al=>(aU ζ al).ne').log
      fun ζ al=>wS (div_pos (wP (add_pos (aU ζ al) (xB.mpr D))) (aU ζ al)))
      |>.congr fun ζ al=> ?_⟩
    change _=log ((wF (bI ζ)+wF β)^2/wF (bI ζ));by_cases h0:ζ=0
    · rw[(au ζ al).1 h0];simp only[h0,↓reduceDIte,ϕA]
    · rcases (au ζ al).2 h0 with⟨hp,he⟩
      rw[he];simp only[h0,↓reduceDIte,hp,ϕA])
   (fun _ k hk w j _=>by
    have he:=d k w j;set Q:=qp w (qe k j);by_cases hp:(k.1-1) % 2=0
    · have cs:cF Q=β^2/bF Q:=eq_div_of_mul_eq (ab Q) (by rw[cD,b1 Q,bk])
      have ct:=(xB.mpr (ab Q)).ne';have b3:=(xB.mpr D).ne';dsimp only[ϕA]
      rw[(he.2.2.1 hk hp).2.1,Complex.normSq_neg,cs,map_div₀,map_pow];field_simp[ct,b3];ring
    · dsimp only[ϕA];rw[(he.2.2.2 hk hp).2.1,Complex.normSq_neg])
   (M:=pq^2) (cE:=8)
   (by nlinarith[pD]) (by norm_num)
   (by
    rw[log_pow];push_cast;have dr:=kc;have ds:=pi_le_four
    have:4*pi*(2*log pq)/log (1/(16*qs))=8*pi*(log pq/log (1/(16*qs))):=by ring
    rw[this];nlinarith[eF])
   (fun _ w j _=>by
    have he:=((d qb w j).2.1 rfl).2.1;set Q:=qp w (qe qb j);let X:=wF (bF Q);let Y:=wF β
    let α:=wF (p9 t)^2;have c1:0<X:=xB.mpr (ab Q);have cu:0<Y:=xB.mpr D;have cv:=oC ht
    have b9:1≤α:=(by dsimp[α];nlinarith[cv.1]);have ca:α≤pq^2:=by dsimp[α];nlinarith[cv.1,cv.2]
    have a8:0<α:=zR bZ b9
    have c2:ϕA () (qp (ql qb w) (qm qb (qk qb j)))/ϕA () Q=(X+α*Y)^2/(α*(X+Y)^2):=by
     have c3:wF ((p9 t)⁻¹^2*bF Q)=α⁻¹*X:=by rw[map_mul,map_pow,map_inv₀];dsimp only[α,X];ring
     change((wF (bF (qp (ql qb w) _))+Y)^2/wF (bF (qp (ql qb w) _)))/((X+Y)^2/X)=_;rw[he,c3]
     have dc:X+Y≠0:=(add_pos c1 cu).ne';field_simp[c1.ne',a8.ne',dc]
    rw[c2,abs_le]
    have dd:(X+α*Y)^2/(α*(X+Y)^2)≤pq^2:=by
     have h1:(X+α*Y)^2≤α^2*(X+Y)^2:=by have:X+α*Y≤α*(X+Y):=(by nlinarith);nlinarith[sF a8.le cu.le]
     calc
      (X+α*Y)^2/(α*(X+Y)^2)
       ≤(α^2*(X+Y)^2)/(α*(X+Y)^2):=div_le_div_of_nonneg_right h1 (by positivity)
      _=α:=by field_simp[a8.ne',(show X+Y≠0 by positivity)]
      _≤pq^2:=ca
    have de:(pq^2)⁻¹≤(X+α*Y)^2/(α*(X+Y)^2):=by
     have h1:(X+Y)^2≤(X+α*Y)^2:=by have:Y≤α*Y:=le_mul_of_one_le_left cu.le b9;nlinarith
     calc
      (pq^2)⁻¹≤α⁻¹:=wO a8 ca
      _=(X+Y)^2/(α*(X+Y)^2):=by field_simp[a8.ne',(show X+Y≠0 by positivity)]
      _≤(X+α*Y)^2/(α*(X+Y)^2):=div_le_div_of_nonneg_right h1 (by positivity)
    exact⟨by
     rw[←log_inv];exact Real.log_le_log (rQ.mpr (wP (zR bZ pD))) de,
     Real.log_le_log (by positivity) dd⟩)
   bl
   (fun k hk w j=>by
    have a0:=qe k j;have bu:=qm k (qk k j)
    have c4:bC w=bF (qp w a0):=by simp[bC,bF,chartEval,(qh w).mpr a0,qp]
    have c5:bC (ql k w)=bF (qp (ql k w) bu):=by simp[bC,bF,chartEval,(qh _).mpr bu,qp]
    have he:=d k w j;by_cases hp:(k.1-1) % 2=0
    · refine⟨-(β/bF (qp w a0)),neg_ne_zero.mpr (div_ne_zero D (ab _)),?_⟩
      have cs:cF (qp w a0)=β^2/bF (qp w a0):=eq_div_of_mul_eq (ab _) (by rw[cD,b1 _,bk])
      dsimp only[bl];rw[c5,c4,(he.2.2.1 hk hp).2.1,cs];simp only[qd,hk,hp,↓reduceIte,u1]
      have co:=ab (qp w a0);ext r;fin_cases r<;>(simp;field_simp[co];try linear_combination)
    · refine⟨-I,neg_ne_zero.mpr I_ne_zero,?_⟩;dsimp only[bl];rw[c5,c4,(he.2.2.2 hk hp).2.1]
      simp only[qd,hk,hp,↓reduceIte,uB]
      ext r;fin_cases r<;>[exact(by simp;linear_combination -bF (qp w a0)*I_mul_I);
        exact(by simp;linear_combination β*I_mul_I)])
   (fun _ z hz _=>by
    obtain⟨δ,aH,hb⟩:=sN.mp qr z hz
    have b4:(fun w=> @dite _ (w∈qg) (yY _) (fun j=>log (ϕA () (qp w j))) (fun _=>0))=ᶠ[nhds z]
     fun w=>(2:O)*log (wF (bC w)+wF β)+(-1:O)*log (‖bC w‖^2):=by
     filter_upwards[yF z aH]with w j;have ba:=hb j;have hp:=(qh w).mpr ba
     have df:0<wF (bC w):=xB.mpr (ak w ba);have di:0<wF β:=xB.mpr D;rw[dif_pos ba];dsimp only[ϕA]
     have:bF (qp w ba)=bC w:=by simp[bC,bF,chartEval,hp,qp]
     rw[this,log_div (by positivity) df.ne',log_pow,
      ←xC];push_cast;ring
    have a7:=qQ yH (aj.mono hb)
    have dg:zE 2 (fun w=>log (wF (bC w)+wF β)) z:=
     (((a7.add contDiffOn_const).of_le (yZ)).contDiffAt (yF z aH)).log
      (by linarith[xA (bC z),xB.mpr D])
    have dh:zE 2 (fun w=>log (‖bC w‖^2)) z:=(((a7.of_le (yZ)).contDiffAt (yF z aH)).log
      (xB.mpr (ak z hz)).ne').congr_of_eventuallyEq (tK fun w=>tG log (xC (bC w)).symm)
    rw[uZ b4,oU ((contDiffAt_const (c:=(2:O))).mul dg) ((contDiffAt_const (c:=(-1:O))).mul dh),
     po,po,
     uA qr hz aj (differentiableOn_const β)
      (add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.mpr D)),
     p6 qr hz aj (ak z hz)]
    dsimp only[bl];ring)
   (fun _ _=>1) (fun _ _ _=>bZ) (fun _ _ _ _=>by norm_num)
   (fun _ _ _ _=>⟨1,bZ,contDiffOn_const⟩)
   (fun _ _=>⟨1,bZ,(contDiffOn_const (c:=(1:O))).congr fun ζ _=>by by_cases h0:ζ=0<;>simp[h0]⟩)
   (fun _=>0)
   (fun _ z _ _=>by simp[um,log_one])
  simp only[integral_zero]at bB;exact lt_irrefl 0 bB
private lemma o6{U:aB}{r:O}(Y:0<r)(F:(Fin 1→Z)→Z→Z)(Q:∀z∈U,∃D:O,0<D∧
  zA (fun q:(Fin 1→Z) ×Z=>F q.1 q.2) (ball (0,z) D)):
 (∀z∈U,HasDerivAt (fun e:Z=>F (fun _=>e) z) (deriv (fun e:Z=>F (fun _=>e) z) 0) 0)∧
 zA (fun z:Z=>deriv (fun e:Z=>F (fun _=>e) z) 0) U:=by
 have i:∀z∈U,HasDerivAt (fun e:Z=>F (fun _=>e) z)
  (sA Z (fun q:(Fin 1→Z) ×Z=>F q.1 q.2) (0,z) (fun _=>1,0)) 0:=by
  intro z y;obtain⟨D,h,H⟩:=Q z y;have l:=(H.differentiableAt (yF (0,z) h)).hasFDerivAt
  have d:HasDerivAt (fun e:Z=>((fun _:Fin 1=>e),z)) ((fun _=>1),(0:Z)) 0:=
   (hasDerivAt_pi.mpr fun _=>dT 0).prodMk (dU 0 z)
  exact l.comp_hasDerivAt (0:Z) d
 have _:=Y;refine⟨fun z y=>by rw[(i z y).deriv];exact i z y,fun z y=> ?_⟩;obtain⟨D,h,H⟩:=Q z y
 have o:zB (fun w:Z=>sA Z (fun j:(Fin 1→Z) ×Z=>F j.1 j.2) (0,w) (fun _=>1,0)) z:=
  (oN (F:=fun j:(Fin 1→Z) ×Z=>F j.1 j.2) h H).differentiableAt (yF z h)
 have J:(fun w=>sA Z (fun j:(Fin 1→Z) ×Z=>F j.1 j.2) (0,w) (fun _=>1,0))
  =ᶠ[nhds z] (fun w=>deriv (fun e:Z=>F (fun _=>e) w) 0):=by
  filter_upwards[yF z h]with w hw
  have l:=(H.differentiableAt (yH.mem_nhds (show((0:Fin 1→Z),w)∈ball (0,z) D by
    simpa[Prod.dist_eq]using hw))).hasFDerivAt
  have d:HasDerivAt (fun e:Z=>((fun _:Fin 1=>e),w)) ((fun _=>1),(0:Z)) 0:=
   (hasDerivAt_pi.mpr fun _=>dT 0).prodMk (dU 0 w)
  exact(l.comp_hasDerivAt (0:Z) d).deriv.symm
 exact(o.congr_of_eventuallyEq J.symm).differentiableWithinAt
private lemma pN{A B A' B':Z→qK}{d:Z}(e:∀a b,HasDerivAt (fun s=>A s a b) (A' d a b) d)
 (i:∀a b,HasDerivAt (fun s=>B s a b) (B' d a b) d):
 ∀a b,HasDerivAt (fun s=>(A s*B s) a b) ((A' d*B d+A d*B' d) a b) d:=by
 intro a b
 have h:HasDerivAt (fun s=>A s a 0*B s 0 b+A s a 1*B s 1 b) (A' d a 0*B d 0 b+A d a 0*B' d 0 b+
   (A' d a 1*B d 1 b+A d a 1*B' d 1 b)) d:=
  ((e a 0).mul (i 0 b)).add ((e a 1).mul (i 1 b))
 convert h using 1
 · funext s;simp only[mul_apply,sum_univ_two]
 · change(A' d*B d) a b+(A d*B' d) a b=_;simp only[mul_apply,sum_univ_two];ring
private lemma oa(A:qK)(d F:Z→qK)(c:Z) {r:O} (Q:0≤r)
 (l:∀z∈aF c r,∀a b:Fin 2,HasDerivAt (fun w=>d w a b) (F z a b) z)
 (o:∀z∈aF c r,∀a b:Fin 2,ContinuousAt (fun w=>F w a b) z):
 (∮ z in C(c,r),(A*F z).trace)=0:=by
 unfold circleIntegral;let P:Z→Z:=fun z=>(A*d z).trace
 have Y:∀h:O,HasDerivAt (fun t:O=>P (xS c r t))
  (deriv (xS c r) h•(A*F (xS c r h)).trace) h:=fun h=>by
  set z:=xS c r h;have e:z∈aF c r:=aT c Q h
  have y:HasDerivAt P (A*F z).trace z:=by
   have D:HasDerivAt (fun w=>(A 0 0*d w 0 0+A 0 1*d w 1 0)+(A 1 0*d w 0 1+A 1 1*d w 1 1))
    ((A 0 0*F z 0 0+A 0 1*F z 1 0)+(A 1 0*F z 0 1+A 1 1*F z 1 1)) z:=
    (((l z e 0 0).const_mul _).add ((l z e 1 0).const_mul _)).add
     (((l z e 0 1).const_mul _).add ((l z e 1 1).const_mul _))
   simpa only[P,trace,diag_apply,mul_apply,sum_univ_two]using D
  have hc:=y.scomp h (hasDerivAt_circleMap c r h);rwa[deriv_circleMap]
 have i:Continuous (fun h:O=>deriv (xS c r) h•(A*F (xS c r h)).trace):=by
  have H:Continuous (deriv (xS c r)):=((aS 0 r).mul zM).congr fun h=>(deriv_circleMap c r h).symm
  refine H.smul (continuous_iff_continuousAt.mpr fun h=> ?_);set z:=xS c r h
  have e:z∈aF c r:=aT c Q h
  have J:ContinuousAt (fun w=>(A*F w).trace) z:=by
   have D:ContinuousAt (fun w=>(A 0 0*F w 0 0+A 0 1*F w 1 0)+(A 1 0*F w 0 1+A 1 1*F w 1 1)) z:=
    ((dY.mul (o z e 0 0)).add (dY.mul (o z e 1 0))).add
     ((dY.mul (o z e 0 1)).add (dY.mul (o z e 1 1)))
   simpa only[trace,diag_apply,mul_apply,sum_univ_two]using D
  exact ContinuousAt.comp_of_eq (g:=fun w=>(A*F w).trace) J (aS c r).continuousAt rfl
 have j:P (xS c r (2*pi))=P (xS c r 0):=by simp[circleMap,exp_two_pi_mul_I]
 rw[integral_eq_sub_of_hasDerivAt (fun h _=>Y h) (i.intervalIntegrable 0 (2*pi)),j,cH]
private lemma oj(e:O)(aA:e∈dH)(am d:Z→qK)(bn:∀z:Z,(∀k:Fin qD,q3 k<‖z-qf k‖∧q3 k<‖z-qc k‖)→
  ∀a b:Fin 2,HasDerivAt (fun w:Z=>am w a b) (d z a b) z)
 (ae:∀z:Z,(∀k:Fin qD,q3 k<‖z-qf k‖∧q3 k<‖z-qc k‖)→∀a b:Fin 2,zB (fun w:Z=>d w a b) z)
 {R₀ C₀:O} (bo:1≤R₀) (bp:0≤C₀)
 (bq:∀z:Z,R₀≤‖z‖→∀a b:Fin 2,‖d z a b‖≤C₀/‖z‖^2)
 (br:(∮ z in C(qf qb,1/3),(z-qf qb)*(ph*d z).trace)=2*pi*I)
 (bc:∀(k:Fin qD) (w:Z),q3 k<‖w-qc k‖→‖w-qc k‖<1/2→deriv (ql k) w•d (ql k w)=qd e k*d w*qj e k)
 (an:aB) (ah:an={z:Z| ∀q:qU,q7<‖z-qO q‖})
 (y:an⊆qg)
 (D:Z→qK) (o:Fin qD→Z→qK) (η:Fin qD→qK)
 (aJ:∀a b:Fin 2,zA (fun z=>D z a b) an)
 (ao:∀(k:Fin qD) (a b:Fin 2),zA (fun w=>o k w a b) (vC k))
 (ax:∃bd ak:O,1≤bd∧0≤ak∧∀z:Z,bd≤‖z‖→∀a b:Fin 2,‖D z a b‖≤ak)
 (a3:∀(k:Fin qD) (z:Z),ux k z→D z=(if k.1=0 then(z-qf qb)•ph else 0)+qd e k*o k (qq k z)*qj e k+η k)
 (a4:∀(k:Fin qD) (w:Z),q7<‖w-qc k‖→‖w-qc k‖<1/2→D w=o k w):False:=by
 have _:=bp;let ac:Z→Z:=fun z=>(D z*d z).trace
 have ay:zA ac an:=by
  have be:∀a b:Fin 2,zA (fun w=>D w a b*d w b a) an:=fun a b=>(aJ a b).mul fun w hw=>
    (ae w (y hw) b a).differentiableWithinAt
  exact((((be 0 0).add (be 0 1)).add ((be 1 0).add (be 1 1))).congr fun w _=>by
   simp only[ac,Pi.add_apply,trace,diag_apply,mul_apply,sum_univ_two])
 have ad:(∑ k:Fin qD,((∮ z in C(qf k,1/3),ac z)+(∮ w in C(qc k,1/3),ac w)))=0:=by
  obtain⟨bd,ak,cg,bx,bs⟩:=ax;let eC:Fin (Fintype.card qU) ≃ qU:=(equivFin qU).symm
  have a5:=pG (fun i=>qO (eC i)) (fun i j b0=>pJ (eC.injective.ne b0)) (ay.mono fun z hz=>ah▸fun q=>
    show q7<‖z-qO q‖by unfold q7;simpa[eC]using hz (eC.symm q))
   (R₀:=max R₀ bd) (C₀:=4*ak*C₀)
   (yP bo (yN _ _)) (by positivity)
   (fun z hz=>by
    have h1:=bs z (yP (yO _ _) hz);have h2:=bq z (yP (yN _ _) hz)
    simp only[ac,trace,diag_apply,mul_apply,sum_univ_two]
    have ap:∀a b:Fin 2,‖D z a b*d z b a‖≤ak*(C₀/‖z‖^2):=fun a b=>by
      rw[sE];exact sO (h1 a b) (h2 b a) (zO _) bx
    calc
     ‖(D z 0 0*d z 0 0+D z 0 1*d z 1 0)+(D z 1 0*d z 0 1+D z 1 1*d z 1 1)‖
      ≤(ak*(C₀/‖z‖^2)+ak*(C₀/‖z‖^2))+(ak*(C₀/‖z‖^2)+ak*(C₀/‖z‖^2)):=yP (yV _ _) (gM
        (yP (yV _ _) (gM (ap 0 0) (ap 0 1)))
        (yP (yV _ _) (gM (ap 1 0) (ap 1 1))))
     _=4*ak*C₀/‖z‖^2:=by ring)
  have b2:(∑ i:Fin (Fintype.card qU),∮ z in C(qO (eC i),1/3),ac z)=∑ q:qU,∮ z in C(qO q,1/3),ac z:=
   eC.sum_comp (fun q=>∮ z in C(qO q,1/3),ac z)
  rw[b2,sum_prod_type]at a5;rw[←a5];refine dF fun k _=> ?_
  simp[qO,add_comm]
 have aq:∀k:Fin qD,(∮ z in C(qf k,1/3),ac z)+(∮ w in C(qc k,1/3),ac w)=
   if k=qb then 2*pi*I else 0:=by
  intro k;have bf:(0:O)≤1/3:=by norm_num
  have Q:∀z∈aF (qf k) (1/3),ux k z:=fun z hz=>by
   rw[eB,yK]at hz;exact⟨by rw[hz];unfold q7;norm_num,by rw[hz];norm_num⟩
  have ar:∀z∈aF (qf k) (1/3),z∈an:=fun z hz=>ah▸fun⟨j,b⟩=>by
   have hr:=Q z hz;by_cases he:(j,b)=(k,false)
   · rcases dG he with⟨rfl,rfl⟩;exact hr.1
   · have:=qi (Ne.symm he) (show‖z-qO (k,false)‖<1/2 from hr.2);have:q7<3/2:=by unfold q7;norm_num
     linarith
  have aU:(∮ z in C(qf k,1/3),(η k*d z).trace)=0:=oa (η k) am d (qf k) (by norm_num)
    (fun z hz=>bn z (y (ar z hz)))
    (fun z hz a b=>(ae z (y (ar z hz)) a b).continuousAt)
  let aa:Z→Z:=fun w=>(o k w*d w).trace
  have az:(∮ z in C(qf k,1/3),(qd e k*o k (qq k z)*qj e k*
    d z).trace)= -(∮ w in C(qc k,1/3),ac w):=by
   let rk:O:=3*qv k^2
   have r:q3 k<rk∧rk≤1/3∧0<rk:=by
    by_cases al:k.1=0
    · simp only[rk,q3,qv,al,↓reduceIte];unfold qs uk;norm_num
    · simp only[rk,q3,qv,al,↓reduceIte];unfold jo;norm_num
   let l:O:= if k.1=0 then 0 else pi
   have a6:Complex.exp ((l:Z)*I)*(qv k:Z)^2=uD k:=by
    dsimp[l,uD,qv];by_cases al:k.1=0
    · simp[al,←ofReal_pow,oH]
    · simp[al,exp_pi_mul_I,←ofReal_pow,k5]
   have ai:∀J:O,ql k (xS (qc k) rk (l-J))=xS (qf k) (1/3) J:=by
    intro J;have b3:(qv k:Z)≠0:=xD.mpr (wS (yQ (qn k).1 (qn k).2.1));have b4:=exp_ne_zero ((l:Z)*I)
    have b5:=exp_ne_zero ((J:Z)*I)
    have aV:Complex.exp ((((l-J:O):Z))*I)=Complex.exp ((l:Z)*I)*(Complex.exp ((J:Z)*I))⁻¹:=by
     rw[←Complex.exp_neg,←exp_add];apply tG Complex.exp;simp only[ofReal_sub];ring
    have b6:((rk:O):Z)=3*(qv k:Z)^2:=by simp only[rk,ofReal_mul,ofReal_pow,Complex.ofReal_ofNat]
    have b7:((1/3:O):Z)=(3:Z)⁻¹:=by norm_num
    simp only[ql,circleMap,add_sub_cancel_left,←a6,b6,aV,b7];field_simp[b3,b4,b5]
   have a0:∀w∈vC k,qq k (ql k w)=w:=fun w hw=>by
    have b8:w-qc k≠0:=xU.mpr fun he=>by
     have h1:q3 k<‖w-qc k‖:=hw.1;rw[he,cH,gC]at h1;linarith[(qn k).1]
    dsimp[ql,qq];field_simp[b8,pC k];ring
   have bg:∀J:O,xS (qc k) rk (l-J)∈vC k:=fun J=>by
    have hm:‖xS (qc k) rk (l-J)-qc k‖=rk:=by
     simpa[mem_sphere,dist_eq_norm]using aT (qc k) r.2.2.le (l-J)
    exact⟨show q3 k<‖xS (qc k) rk (l-J)-qc k‖by
     rw[hm];exact r.1,
     show‖xS (qc k) rk (l-J)-qc k‖<1/2 by rw[hm];linarith[r.2.1]⟩
   have a7:(∮ z in C(qf k,1/3),(qd e k*o k (qq k z)*qj e k*
     d z).trace)= -(∮ w in C(qc k,rk),aa w):=by
    unfold circleIntegral
    have bh:∀J:O,deriv (xS (qf k) (1/3)) J•(qd e k*o k (qq k (xS (qf k) (1/3) J))*
       qj e k*d (xS (qf k) (1/3) J)).trace=
     -(deriv (xS (qc k) rk) (l-J)•aa (xS (qc k) rk (l-J))):=fun J=>by
     set w:=xS (qc k) rk (l-J);have bi:=bg J
     have bj:HasDerivAt (fun t:O=>xS (qc k) rk (l-t)) (-deriv (xS (qc k) rk) (l-J)) J:=by
      have h1:HasDerivAt (xS (qc k) rk) (deriv (xS (qc k) rk) (l-J)) (l-J):=by
       rw[deriv_circleMap];exact hasDerivAt_circleMap (qc k) rk (l-J)
      have h2:HasDerivAt (fun t:O=>l-t) (-1) J:=by simpa using(dT J).const_sub l
      have b9:HasDerivAt (xS (qc k) rk ∘ fun t:O=>l-t)
       ((-1:O)•deriv (xS (qc k) rk) (l-J)) J:=h1.scomp J h2
      simpa[Function.comp_def]using b9
     have a8:deriv (xS (qf k) (1/3)) J=deriv (ql k) w*(-deriv (xS (qc k) rk) (l-J)):=by
      have hA:sB (vC k):=(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
      have ca:HasDerivAt (ql k) (deriv (ql k) w) w:=
       ((qx.sew_holo k).differentiableAt (hA.mem_nhds bi)).hasDerivAt
      have cb:HasDerivAt (ql k ∘ fun t:O=>xS (qc k) rk (l-t))
       ((-deriv (xS (qc k) rk) (l-J))•deriv (ql k) w) J:=
       ca.scomp J bj
      have hc:HasDerivAt (xS (qf k) (1/3)) ((-deriv (xS (qc k) rk) (l-J))•deriv (ql k) w) J:=
       cb.congr_of_eventuallyEq (tK fun t=>(ai t).symm)
      rw[hc.deriv,gD,cD]
     have cd:=bc k w bi.1 bi.2;rw[←ai J,a0 w bi,a8];simp only[smul_eq_mul]
     set a9:Z:=(qd e k*o k w*qj e k*d (ql k w)).trace
     have ce:deriv (ql k) w*a9=aa w:=by
      change deriv (ql k) w•a9=aa w;dsimp only[a9];rw[←trace_smul,←Matrix.mul_smul,cd]
      have h1:qd e k*o k w*qj e k*(qd e k*d w*qj e k)=qd e k*((o k w*d w)*qj e k):=by
       simp only[mul_assoc];simp only[←mul_assoc (qj e k) (qd e k),(qY aA k).1,one_mul]
      rw[h1,trace_mul_comm (qd e k),cC,(qY aA k).1,cB]
     calc
      deriv (ql k) w* -deriv (xS (qc k) rk) (l-J)*a9
       = -deriv (xS (qc k) rk) (l-J)*(deriv (ql k) w*a9):=by ring
      _= -(deriv (xS (qc k) rk) (l-J)*aa w):=by rw[ce];ring
    simp_rw[bh,intervalIntegral.integral_neg,neg_inj]
    let G:O→Z:=fun t=>deriv (xS (qc k) rk) t•aa (xS (qc k) rk t)
    change(∫ J in (0:O)..2*pi,G (l-J))=∫ t in (0:O)..2*pi,G t;rw[integral_comp_sub_left G l]
    have bz:Function.Periodic G (2*pi):=fun t=>by
     have hc:xS (qc k) rk (t+2*pi)=xS (qc k) rk t:=by
      simp[circleMap,add_mul,exp_add,exp_two_pi_mul_I]
     have hd:deriv (xS (qc k) rk) (t+2*pi)=deriv (xS (qc k) rk) t:=by
      simp[deriv_circleMap,circleMap,add_mul,exp_add,exp_two_pi_mul_I]
     simp only[G,hc,hd]
    have:=bz.intervalIntegral_add_eq (l-2*pi) 0;simpa[sub_add_cancel]using this
   have ba:sB (vC k):=(yJ zM (zN.sub zM).norm).inter (yJ (zN.sub zM).norm zM)
   have au:zA aa (vC k):=by
    have hm:∀a b:Fin 2,zA (fun w=>o k w a b*d w b a) (vC k):=fun a b=>(ao k a b).mul fun w hw=>
      (ae w (qe k hw) b a).differentiableWithinAt
    exact((((hm 0 0).add (hm 0 1)).add ((hm 1 0).add (hm 1 1))).congr fun w _=>by
     simp only[aa,Pi.add_apply,trace,diag_apply,mul_apply,sum_univ_two])
   have bA:(∮ w in C(qc k,rk),aa w)=∮ w in C(qc k,1/3),aa w:=uF r.2.2 r.2.1 ba
     (fun w hw=>⟨zR r.1 hw.1,zS hw.2 (show(1/3:O)<qx.outerNeg k by change(1/3:O)<1/2;norm_num)⟩)
     au
   have av:(∮ w in C(qc k,1/3),aa w)=∮ w in C(qc k,1/3),ac w:=
    circleIntegral.integral_congr bf fun w hw=>by
     rw[eB,yK]at hw;dsimp only[aa,ac];rw[a4 k w (by rw[hw];unfold q7;norm_num) (by rw[hw];norm_num)]
   rw[a7,bA,av]
  let Y:Fin qD→Z→qK:=
   fun k' z=> if k'.1=0 then(z-qf qb)•ph else 0
  have bb:(∮ z in C(qf k,1/3),(Y k z*d z).trace)= if k=qb then 2*pi*I else 0:=by
   by_cases hk:k=qb
   · subst hk;rw[if_pos rfl,←br]
     exact circleIntegral.integral_congr bf fun z _=>by simp[Y,show qb.1=0 from rfl,trace_smul]
   · have al:k.1≠0:=(fun h=>hk (tJ h));rw[if_neg hk];simp[Y,al,circleIntegral]
  have a1:∀H:Z→Z,tA H (aF (qf k) (1/3))→xT H (qf k) (1/3):=fun _ hH=>hH.circleIntegrable bf
  have ag:∀a b,tA (fun z=>d z a b) (aF (qf k) (1/3)):=
   fun a b z hz=>(ae z (y (ar z hz)) a b).continuousAt.continuousWithinAt
  have aj:∀M:Z→qK,(∀a b,tA (fun z=>M z a b) (aF (qf k) (1/3)))→
   xT (fun z=>(M z*d z).trace) (qf k) (1/3):=fun M hM=>
   a1 _ ((((((hM 0 0).mul (ag 0 0)).add ((hM 0 1).mul (ag 1 0))).add
    (((hM 1 0).mul (ag 0 1)).add ((hM 1 1).mul (ag 1 1)))).congr fun z _=>by
     simp only[Pi.add_apply,Pi.mul_apply,trace,diag_apply,mul_apply,sum_univ_two]))
  have bl:xT (fun z=>(Y k z*d z).trace) (qf k) (1/3):=aj _ fun a b=>by
    dsimp[Y];by_cases al:k.1=0
    · simp only[al,↓reduceIte,Matrix.smul_apply,smul_eq_mul];exact(aW.sub yA).mul yA
    · simp only[al,↓reduceIte,Matrix.zero_apply];exact yA
  have bm:xT (fun z=>(qd e k*o k (qq k z)*qj e k*d z).trace) (qf k) (1/3):=by
   have bk:tA (qq k) (aF (qf k) (1/3)):=yA.add (yA.div (aW.sub yA) fun z hz h0=>by
      rw[eB,yK,h0,gC]at hz;norm_num at hz)
   have aH:∀a b,tA (fun z=>o k (qq k z) a b) (aF (qf k) (1/3)):=fun a b=>
    ((ao k a b)).continuousOn.comp bk fun z hz=>
     q1 k ⟨yQ (yQ (qn k).2.1 (qE k).1) (Q z hz).1,(Q z hz).2⟩
   exact aj _ fun a b=>by
    simp only[mul_apply,sum_univ_two]
    exact((((yA.mul (aH 0 0)).add (yA.mul (aH 1 0))).mul yA).add
     (((yA.mul (aH 0 1)).add (yA.mul (aH 1 1))).mul yA))
  have bB:xT (fun z=>(η k*d z).trace) (qf k) (1/3):=aj _ fun _ _=>yA
  have aw:(∮ z in C(qf k,1/3),ac z)=(∮ z in C(qf k,1/3),(Y k z*d z).trace)+(∮ z in C(qf k,1/3),
    (qd e k*o k (qq k z)*qj e k*d z).trace)+
   (∮ z in C(qf k,1/3),(η k*d z).trace):=by
   have bv:xT (fun z=>(Y k z*d z).trace+(qd e k*o k (qq k z)*qj e k*
     d z).trace) (qf k) (1/3):=bl.add bm
   rw[←circleIntegral.integral_add bl bm,←circleIntegral.integral_add bv bB]
   refine circleIntegral.integral_congr bf fun z hz=> ?_
   dsimp only[ac];rw[a3 k z (Q z hz),add_mul,add_mul,trace_add,trace_add]
  rw[aw,bb,az,aU];ring
 simp_rw[aq]at ad;rw[Finset.sum_ite_eq',if_pos (dD qb)]at ad
 exact mul_ne_zero (mul_ne_zero two_ne_zero (xD.mpr pi_ne_zero)) I_ne_zero ad
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476722.main) := by
 intro c3;obtain⟨d,bx,c4,l,c5,ch,⟨R₀,C₀,c6,c7,c8⟩,c9,ci⟩:=ky
 have dy:=c3 qD qx 2 oF jc (pd d l) (pS d l) (kP d l) (pm d l).1 (ox d l);let d4:=o4 d l
 obtain⟨r',bA,a5,cR,cj,bk,⟨h,hh,bB⟩,⟨e,a1,bd,da,a2,be⟩⟩:=dy.2 1 1 d4 (pm d l).2.1;have _:=cj
 have ac:‖(0:Fin 1→Z)‖<r':=(by simpa using a5);obtain⟨db,bM⟩:=(pm d l).2.2
 let a6:vI→Option (Fin qD):=
  fun x=>choose (pL x)
 have bl:∀x,x∈qB (a6 x):=fun x=>cO (pL x)
 have bN:∀i p,(qo d i p).det=1:=fun i p=>by
  cases i with
  | none=>
   simp only[qo];split_ifs with h1
   · have hm:=(qY l (choose h1)).1;have:=tG Matrix.det hm
     rw[det_mul,uc l,cA,det_one]at this;exact this
   · exact uc l _
   · exact det_one
  | some k=>simp only[qo];split_ifs<;>[exact uc l _;exact det_one]
 let an:vH→qK:=fun p=>
  let i:=a6 (sewnProj qx p)
  (qz (qo d i p)*e i 0 p*h.1).transpose
 have D:∀i p,sewnProj qx p∈qB i→qz (qo d i p)*e i 0 p*h.1=qz (qo d (a6 (sewnProj qx p)) p)*
    e (a6 (sewnProj qx p)) 0 p*h.1:=by
  intro i p bm;let j:=a6 (sewnProj qx p);have dc:sewnProj qx p∈qB j:=bl _;have d6:=bM i j p ⟨bm,dc⟩
  have dz:=a2 i j 0 p ac ⟨⟨by simp,bm⟩,⟨by simp,dc⟩⟩;change qN d i j 0 _*e j 0 p=e i 0 p at dz
  obtain⟨g,hg,dd⟩:=(pS d l).mem_G i j _ ⟨bm,dc⟩
  have hd:(qN d i j 0 (sewnProj qx p)).det=1:=by
   change((pS d l).trans i j (sewnProj qx p)).det=1;rw[←dd];exact hg
  rw[←d6,←dz,p5,cC (qz (qo d j p)),←cC (qz (qN d i j 0 _)),(pH hd).2,cA]
 have b0:∀i p,sewnProj qx p∈qB i→(qz (qo d i p)*e i 0 p*h.1).det=1:=by
  intro i p bm;obtain⟨g,hg,dd⟩:=da i 0 p ac ⟨by simp,bm⟩;have hd:(e i 0 p).det=1:=dd▸hg
  rw[det_mul,det_mul,kC (bN i p),hd,hh,cB,cB]
 obtain⟨ε,ck,cl⟩:=kQ d l an (fun a b z hz=>by
   let i:=a6 (vF z);have dA:vF z∈qB i:=bl _
   rcases isOpen_induced_iff.mp ((uG i).preimage continuous_quot_mk)with⟨V,d8,dB⟩
   have ho:sB (((fun u:Z=>(u:wG)) ⁻¹' V)∩qg):=(d8.preimage continuous_coe).inter qr
   obtain⟨a3,au,de⟩:=sN.mp ho z ⟨(Set.ext_iff.mp dB (qp z hz)).mpr (by
      change sewnProj qx (qp z hz)∈qB i
      rwa[←qa hz]),hz⟩
   have df:∀p q:Fin 2,∃δ>0,zA (tM (qo d i) p q) (ball z δ):=fun p q=>db i p q z ((qh z).mpr hz) dA
   have bn:∀p q:Fin 2,∃δ>0,zA (tM (e i 0) p q) (ball z δ):=fun p q=>by
    obtain⟨δ,ax,hd⟩:=a1 i p q 0 z ac ((qh z).mpr hz) ⟨by simp,dA⟩
    exact⟨δ,ax,fun w hw=>((hd.differentiableAt (yH.mem_nhds
     (by simpa[Prod.dist_eq]using hw))).comp w
     ((zW (0:Fin 1→Z)).prodMk differentiableAt_id))
     |>.differentiableWithinAt⟩
   choose ak Y dg using df;choose ag J bo using bn
   let δ:=min a3 (min (min (min (ak 0 0) (ak 0 1)) (min (ak 1 0) (ak 1 1)))
    (min (min (ag 0 0) (ag 0 1)) (min (ag 1 0) (ag 1 1))))
   have ax:0<δ:=sP au (sP (sP (sP (Y 0 0) (Y 0 1)) (sP (Y 1 0) (Y 1 1)))
    (sP (sP (J 0 0) (J 0 1)) (sP (J 1 0) (J 1 1))))
   have cm:∀p q,zA (tM (qo d i) p q) (ball z δ):=fun p q=>
    (dg p q).mono (zP (by
     fin_cases p<;>fin_cases q<;>exact yP (yM _ _) (yP (yL _ _) (by simp))))
   have a0:∀p q,zA (tM (e i 0) p q) (ball z δ):=fun p q=>
    (bo p q).mono (zP (by
     fin_cases p<;>fin_cases q<;>exact yP (yM _ _) (yP (yM _ _) (by simp))))
   have co:∀(M:Z→qK),(∀p q,zA (fun w=>M w p q) (ball z δ))→
    ∀p q,zA (fun w=>qz (M w) p q) (ball z δ):=
    fun M hM p q=>by
     fin_cases p<;>fin_cases q<;>dsimp[qz]
     · exact hM 1 1
     · exact(hM 0 1).neg
     · exact(hM 1 0).neg
     · exact hM 0 0
   have bt:∀(M N:Z→qK),(∀p q,zA (fun w=>M w p q) (ball z δ))→(∀p q,zA (fun w=>N w p q) (ball z δ))→
    ∀p q,zA (fun w=>(M w*N w) p q) (ball z δ):=
    fun M N hM hN p q=>by
     simp only[mul_apply,sum_univ_two];exact((hM p 0).mul (hN 0 q)).add ((hM p 1).mul (hN 1 q))
   let b3:Z→qK:=fun w=>of fun p q=>tM (qo d i) p q w
   let av:Z→qK:=fun w=>of fun p q=>tM (e i 0) p q w
   have dC:=(bt _ (fun _=>h.1) (bt _ av (co b3 fun p q=>cm p q) (fun p q=>a0 p q))
    (fun _ _=>zY _)) b a
   refine⟨δ,ax,dC.congr fun w hw=> ?_⟩;have dh:=de (zP (yL _ _) hw);have H:=(qh w).mpr dh.2
   have d9:sewnProj qx ⟨(w:wG),H⟩∈qB i:=by
    change qp w dh.2∈(Quot.mk (SewRel qx)) ⁻¹' qB i;rw[←dB];exact dh.1
   have di:b3 w=qo d i ⟨(w:wG),H⟩:=by ext p q;simp[b3,chartEval,H]
   have bp:av w=e i 0 ⟨(w:wG),H⟩:=by ext p q;simp[av,chartEval,H]
   simp only[chartEval,H,↓reduceDIte,an,transpose_apply,←D i ⟨(w:wG),H⟩ d9,di,bp])
  (fun a b=>by
   have al:sewnInfty qx∈qB none:=⟨vG,rfl,fun _ w h=>elim (gO w h)⟩;let B:O:=1000*((ud:O)+2)+2
   have ea:0<B:=by unfold B ud;norm_num
   have bn:∀p q:Fin 2,∃δ>0,zA (inftyChartEval (e none 0) p q) (ball 0 δ):=fun p q=>by
    obtain⟨δ,ax,hd⟩:=bd none p q 0 ac ⟨by simp,al⟩
    exact⟨δ,ax,fun ζ bf=>((hd.differentiableAt (yH.mem_nhds
     (by simpa[Prod.dist_eq]using bf))).comp ζ
     ((zW (0:Fin 1→Z)).prodMk differentiableAt_id))
     |>.differentiableWithinAt⟩
   choose ag J bo using bn
   let δ:=min B⁻¹ (min (min (ag 0 0) (ag 0 1)) (min (ag 1 0) (ag 1 1)))
   have ax:0<δ:=sP (rQ.mpr ea) (sP (sP (J 0 0) (J 0 1)) (sP (J 1 0) (J 1 1)))
   have a0:∀p q,zA (inftyChartEval (e none 0) p q) (ball 0 δ):=fun p q=>
    (bo p q).mono (zP (by
     fin_cases p<;>fin_cases q<;>exact yP (yM _ _) (by simp)))
   let av:Z→qK:=fun ζ=>of fun p q=> inftyChartEval (e none 0) p q ζ
   have dj:∀p q,zA (fun ζ=>(av ζ*h.1) p q) (ball 0 δ):=fun p q=>by
     simp only[mul_apply,sum_univ_two];exact((a0 p 0).mul (zY _)).add ((a0 p 1).mul (zY _))
   refine⟨δ,ax,(dj b a).congr fun ζ bf=> ?_⟩
   have aa:qz (1:qK)=1:=by ext p q;fin_cases p<;>fin_cases q<;>simp[qz]
   by_cases h0:ζ=0
   · have a4:qo d none (vG)=1:=q2 d _ fun _ _ w he _=>elim (gO w he)
     have bp:av 0=e none 0 (vG):=by ext p q;simp[av,inftyChartEval]
     simp only[inftyChartEval,h0,↓reduceIte,an,transpose_apply,
      ←D none (inftyPt qx) al,a4,aa,one_mul,
      bp]
   · rw[rZ,wM]at bf;have az:B<‖ζ⁻¹‖:=by rw[sS];exact lt_inv_of_lt_inv₀ (rD.mpr h0) (zR bf (yL _ _))
     have a7:∀k:Fin qD,(1:O)<‖ζ⁻¹-qf k‖∧(1:O)<‖ζ⁻¹-qc k‖:=fun k=>by
       have ⟨cp,cn⟩:=q9 k;have tp:=zQ ζ⁻¹ (qf k) 0;have tn:=zQ ζ⁻¹ (qc k) 0
       simp only[sub_zero]at tp tn;exact⟨by dsimp[B]at az;linarith,by dsimp[B]at az;linarith⟩
     have eb:ζ⁻¹∈qg:=fun k=>
      ⟨yQ (zS (qF k) (by norm_num)) (a7 k).1,
       yQ (zS (qF k) (by norm_num)) (a7 k).2⟩
     have hp:=(qh ζ⁻¹).mpr eb
     have bg:sewnProj qx ⟨((ζ⁻¹:Z):wG),hp⟩∈qB none:=⟨⟨((ζ⁻¹:Z):wG),hp⟩,rfl,fun k w he=>by
       cases yE he;have:=qE k
       exact⟨by linarith[(a7 k).1],by linarith[(a7 k).2]⟩⟩
     have a4:qo d none ⟨((ζ⁻¹:Z):wG),hp⟩=1:=q2 d _ fun b k w he hw=>by
       cases yE he;have:=qE k;cases b<;>dsimp[uI,qO]at hw<;>linarith[(a7 k).1,(a7 k).2]
     have bp:av ζ=e none 0 ⟨((ζ⁻¹:Z):wG),hp⟩:=by ext p q;simp[av,inftyChartEval,chartEval,h0,hp]
     simp only[inftyChartEval,chartEval,h0,hp,↓reduceIte,↓reduceDIte,an,transpose_apply,
      ←D none ⟨((ζ⁻¹:Z):wG),hp⟩ bg,a4,aa,one_mul,bp])
  (fun p=>by dsimp only[an];rw[det_transpose];exact b0 _ p (bl _))
  (fun k w hw=>by
   have H:=(qh w).mpr (qe k hw);have ah:=(qh _).mpr (qm k (qk k hw))
   have bu:sewnProj qx ⟨(w:wG),H⟩∈qB (some k):=⟨w,hw,qa (qe k hw)⟩
   have cq:sewnProj qx ⟨(ql k w:wG),ah⟩∈qB (some k):=
    ⟨w,hw,by rw[←up k hw];exact qa (qm k (qk k hw))⟩
   have dk:qo d (some k) ⟨(w:wG),H⟩=1:= if_neg (by
    rintro⟨v,hv,dl⟩;cases yE dl;have:=qi (p:=(k,false)) (q:=(k,true)) (by intro h;cases h) hv.2
    have a9:‖w-qc k‖<1/2:=hw.2;dsimp[qO]at this;linarith)
   have dm:qo d (some k) ⟨(ql k w:wG),ah⟩=qj d k:= if_pos ⟨ql k w,qk k hw,rfl⟩
   have b4:=be (some k) 0 k w H ah ac hw ⟨by simp,bu⟩
   change e (some k) 0 ⟨(ql k w:wG),ah⟩=e (some k) 0 ⟨(w:wG),H⟩*(bA 0 k).1 at b4
   have ed:(bA 0 k).1*h.1=h.1*qj d k:=by
    have:=tG (fun g:oi=>(g*h).1) (bB k)
    simp only[val_mul,mul_assoc,inv_mul_cancel,mul_one]at this;exact this
   have aa:qz (1:qK)=1:=by ext p q;fin_cases p<;>fin_cases q<;>simp[qz]
   have cs:qz (qj d k)=qd d k:=by
    calc
     qz (qj d k)
      =qz (qj d k)*(qj d k*qd d k):=by rw[(qY l k).1,cB]
     _=qd d k:=by rw[←cC,(pH (uc l k)).2,cA]
   set dn:=qz (qo d (some k) ⟨(w:wG),H⟩)*e (some k) 0 ⟨(w:wG),H⟩*h.1
   set dI:=qz (qo d (some k) ⟨(ql k w:wG),ah⟩)*e (some k) 0 ⟨(ql k w:wG),ah⟩*h.1
   have dK:qj d k*dI=dn*qj d k:=by
    dsimp only[dn,dI];rw[dk,aa,cA,dm,cs,b4];simp only[mul_assoc,ed]
    simp only[←mul_assoc,(qY l k).1,one_mul]
   dsimp only[an,qp];rw[←D (some k) _ cq,←D (some k) _ bu];have ct:=tG Matrix.transpose dK
   rw[transpose_mul,transpose_mul]at ct
   have bv:(qz (qo d (some k) ⟨(ql k w:wG),ah⟩)*e (some k) 0 ⟨(ql k w:wG),ah⟩*h.1).transpose*
     (qj d k).transpose=
    (qj d k).transpose*dn.transpose:=by
    simpa only[transpose_mul,mul_assoc]using ct
   by_cases bh:k.1=0
   · have az:(qj d k).transpose=qj d k:=by ext p q;fin_cases p<;>fin_cases q<;>simp[qj,bh]
     rwa[az]at bv
   · by_cases cZ:(k.1-1) % 2=0
     · have az:(qj d k).transpose= -qj d k:=by ext p q;fin_cases p<;>fin_cases q<;>simp[qj,bh,cZ,u1]
       rw[az,Matrix.mul_neg,Matrix.neg_mul]at bv;exact neg_injective bv
     · have az:(qj d k).transpose=qj d k:=by ext p q;fin_cases p<;>fin_cases q<;>simp[qj,bh,cZ,uB]
       rwa[az]at bv)
 have dO:ε*ε=1:=by rcases ck with rfl | rfl<;>norm_num
 have bi:∀i p,sewnProj qx p∈qB i→ε•(qz (qo d i p)*e i 0 p*h.1)=1:=by
  intro i p bm;set θ:=qz (qo d i p)*e i 0 p*h.1
  have ct:θ.transpose=ε•(1:qK):=by have h1:=cl p;dsimp only[an]at h1;rwa[←D i p bm]at h1
  have ee:θ=ε•(1:qK):=by
   have:=tG Matrix.transpose ct;simpa[Matrix.transpose_transpose,Matrix.transpose_smul]using this
  rw[ee,smul_smul,dO,one_smul]
 let ae:aB:={z:Z| ∀q:qU,q7<‖z-qO q‖}
 have c0:sB ae:=by
  have he:ae=⋂ q:qU,{z:Z|q7<‖z-qO q‖}:=by ext z;simp[ae]
  rw[he];exact isOpen_iInter_of_finite fun q=>yJ zM (zN.sub zM).norm
 have o:ae⊆qg:=fun z hz k=>
  ⟨yQ (yQ (qn k).2.1 (qE k).1) (hz (k,false)),yQ (yQ (qn k).2.1 (qE k).1) (hz (k,true))⟩
 have ai:∀z∈ae,vF z∈qB none:=fun z hz=>
  ⟨qp z (o hz),(qa (o hz)).symm,fun k w hw=>by cases yE hw;exact⟨hz (k,false),hz (k,true)⟩⟩
 let y:(Fin 1→Z)→Z→qK:=fun s z=>ε•((of fun a b=>tM (e none s) a b z)*h.1)
 let r:Fin qD→(Fin 1→Z)→Z→qK:=fun k s w=>ε•((of fun a b=>tM (e (some k) s) a b w)*h.1)
 let ad:(Fin 1→Z)→ Fin qD→qK:=fun s k=>h⁻¹.1*(bA s k).1*h.1
 let ab:(Fin 1→Z)→ Fin qD→Z→qK:=fun s k z=>
  if k.1=0 then !![1,0;s 0*(z-qf qb),1]else 1
 have dQ:h⁻¹.1*h.1=1:=by simpa only[val_mul,val_one]using tG (fun g:oi=>g.1) (inv_mul_cancel h)
 have cu:∀z∈ae,y 0 z=1:=fun z hz=>by
  have hp:=(qh z).mpr (o hz)
  have bg:sewnProj qx ⟨(z:wG),hp⟩∈qB none:=by
   change sewnProj qx (qp z (o hz))∈qB none;rw[←qa (o hz)];exact ai z hz
  have a4:qo d none ⟨(z:wG),hp⟩=1:=q2 d _ fun b k w he hw=>by
    cases yE he;have:=qE k;linarith[hz (k,b),hw.2]
  have aa:qz (1:qK)=1:=by ext p q;fin_cases p<;>fin_cases q<;>simp[qz]
  have hM:(of fun a b=>tM (e none 0) a b z)=e none 0 ⟨(z:wG),hp⟩:=by ext a b;simp[chartEval,hp]
  have hv:=bi none ⟨(z:wG),hp⟩ bg;rw[a4,aa,cA]at hv;simpa[y,hM]using hv
 have ba:∀(k:Fin qD),∀w∈vC k,r k 0 w=1:=fun k w hw=>by
  have hp:=(qh w).mpr (qe k hw);have bg:sewnProj qx ⟨(w:wG),hp⟩∈qB (some k):=⟨w,hw,qa (qe k hw)⟩
  have a4:qo d (some k) ⟨(w:wG),hp⟩=1:= if_neg (by
   rintro⟨v,hv,dl⟩;cases yE dl;have:=qi (p:=(k,false)) (q:=(k,true)) (by intro h;cases h) hv.2
   have a9:‖w-qc k‖<1/2:=hw.2;dsimp[qO]at this;linarith)
  have aa:qz (1:qK)=1:=by ext p q;fin_cases p<;>fin_cases q<;>simp[qz]
  have hM:(of fun a b=>tM (e (some k) 0) a b w)=e (some k) 0 ⟨(w:wG),hp⟩:=by
   ext a b;simp[chartEval,hp]
  have hv:=bi (some k) ⟨(w:wG),hp⟩ bg;rw[a4,aa,cA]at hv;simpa[r,hM]using hv
 have bb:∀k:Fin qD,ad 0 k=qj d k:=fun k=>by
  dsimp[ad];rw[bB k,val_mul,val_mul]
  calc
   h⁻¹.1*(h.1*(pd d l k).1*h⁻¹.1)*h.1
    =(h⁻¹.1*h.1)*(pd d l k).1*(h⁻¹.1*h.1):=by simp only[mul_assoc]
   _=qj d k:=by rw[dQ,cA,cB];rfl
 have b5:∀(k:Fin qD) (s:Fin 1→Z) (z:Z),‖s‖<r'→ux k z→y s z=ab s k z*qd d k*r k s (qq k z)*ad s k:=by
  intro k s z hs aV;have b6:z∈vD k:=⟨yQ (yQ (qn k).2.1 (qE k).1) aV.1,aV.2⟩;set w:=qq k z
  have ao:w∈vC k:=q1 k b6
  have dp:ql k w=z:=by
   dsimp[w,ql,qq]
   have h1:z-qf k≠0:=xU.mpr fun he=>by have:=aV.1;rw[he,cH,gC]at this;unfold q7 at this;linarith
   field_simp[h1,pC k];ring
  have ah:=(qh z).mpr (qm k b6);have H:=(qh w).mpr (qe k ao)
  have dq:z∈ae:=fun⟨j,b⟩=>by
   by_cases he:(j,b)=(k,false)
   · rcases dG he with⟨rfl,rfl⟩;exact aV.1
   · have hd:=qi (Ne.symm he) (show‖z-qO (k,false)‖<1/2 from aV.2)
     have eN:=qE j;have:=(qn j).2.2;linarith
  have b7:sewnProj qx ⟨(z:wG),ah⟩=vF z:=(qa (qm k b6)).symm
  have cv:sewnProj qx ⟨(z:wG),ah⟩∈qB none:=by rw[b7];exact ai z dq
  have b8:sewnProj qx ⟨(z:wG),ah⟩∈qB (some k):=⟨w,ao,by rw[b7,←dp,up k ao]⟩
  have ef:s∈ball (0:Fin 1→Z) 1:=by simpa using zR hs cR
  have aH:=a2 none (some k) s ⟨(z:wG),ah⟩ hs ⟨⟨trivial,cv⟩,⟨trivial,b8⟩⟩
  change qN d none (some k) s _*e (some k) s _=e none s _ at aH;rw[b7,(u2 d k s aV).1]at aH
  have c1:(qx.sew k w:wG)∈vH:=by change(ql k w:wG)∈_;rwa[dp]
  have b4:=be (some k) s k w H c1 hs ao ⟨trivial,w,ao,qa (qe k ao)⟩
  have dR:(⟨(qx.sew k w:wG),c1⟩:vH)=⟨(z:wG),ah⟩:=tI (by change(ql k w:wG)=z;rw[dp]);rw[dR]at b4
  have eg:uY d s k z=ab s k z*qd d k:=by
   unfold uY ab;split_ifs with bh
   · have:k=qb:=tJ bh;subst this;rfl
   · rw[cA]
  have eh:(of fun a b=>tM (e none s) a b z)=e none s ⟨(z:wG),ah⟩:=by ext a b;simp[chartEval,ah]
  have ei:(of fun a b=>tM (e (some k) s) a b w)=
   e (some k) s ⟨(w:wG),H⟩:=by ext a b;simp[chartEval,H]
  dsimp only[y,r,ad];rw[eh,ei,←aH,b4,eg,Matrix.mul_smul,Matrix.smul_mul]
  congr 1;simp only[mul_assoc];rw[←cC h.1 h⁻¹.1,
   show h.1*h⁻¹.1=1 by
    simpa only[val_mul,val_one]using congrArg (fun g:oi=>g.1) (mul_inv_cancel h),cA]
 have b9:∀(k:Fin qD) (s:Fin 1→Z) (w:Z),‖s‖<r'→q7<‖w-qc k‖→‖w-qc k‖<1/2→y s w=r k s w:=by
  intro k s w hs bq a9;have ao:w∈vC k:=⟨yQ (yQ (qn k).2.1 (qE k).1) bq,a9⟩
  have H:=(qh w).mpr (qe k ao)
  have dr:w∈ae:=fun⟨j,b⟩=>by
   by_cases he:(j,b)=(k,true)
   · rcases dG he with⟨rfl,rfl⟩;exact bq
   · have hd:=qi (Ne.symm he) (show‖w-qO (k,true)‖<1/2 from a9);have:=qE j;have:=(qn j).2.2;linarith
  have ef:s∈ball (0:Fin 1→Z) 1:=by simpa using zR hs cR
  have ca:sewnProj qx ⟨(w:wG),H⟩=vF w:=(qa (qe k ao)).symm
  have aH:=a2 none (some k) s ⟨(w:wG),H⟩ hs
   ⟨⟨trivial,by rw[ca];exact ai w dr⟩,⟨trivial,w,ao,ca.symm⟩⟩
  change qN d none (some k) s _*e (some k) s _=e none s _ at aH;rw[ca]at aH
  simp only[qN,uz k bq a9,↓reduceDIte,one_mul]at aH
  have di:(of fun a b=>tM (e none s) a b w)=e none s ⟨(w:wG),H⟩:=by ext a b;simp[chartEval,H]
  have bp:(of fun a b=>tM (e (some k) s) a b w)=
   e (some k) s ⟨(w:wG),H⟩:=by ext a b;simp[chartEval,H]
  simp only[y,r,di,bp,aH]
 let aj:Z→qK:=fun z=>of fun a b=>deriv (fun Q=>y (fun _=>Q) z a b) 0
 let ap:Fin qD→Z→qK:=fun k w=>of fun a b=>deriv (fun Q=>r k (fun _=>Q) w a b) 0
 let bc:Fin qD→qK:=fun k=>of fun a b=>deriv (fun Q=>ad (fun _=>Q) k a b) 0
 let η:Fin qD→qK:=fun k=>qd d k*bc k
 have aq:∀a b:Fin 2,(∀z∈ae,HasDerivAt (fun Q=>y (fun _=>Q) z a b) (aj z a b) 0)∧
  zA (fun z=>aj z a b) ae:=fun a b=>
  o6 a5 (fun s z=>y s z a b) fun z hz=>by
   have hp:=(qh z).mpr (o hz);have hc:=ai z hz;obtain⟨a3,au,cb⟩:=a1 none a 0 0 z ac hp ⟨by simp,hc⟩
   obtain⟨ak,Y,cc⟩:=a1 none a 1 0 z ac hp ⟨by simp,hc⟩;refine⟨min a3 ak,sP au Y,?_⟩
   simp only[y,Matrix.smul_apply,mul_apply,of_apply,sum_univ_two,smul_eq_mul]
   exact(zY ε).mul (((cb.mono (zP (yL _ _))).mul (zY _)).add ((cc.mono (zP (yM _ _))).mul (zY _)))
 have ar:∀(k:Fin qD) (a b:Fin 2),(∀w∈vC k,HasDerivAt (fun Q=>r k (fun _=>Q) w a b) (ap k w a b) 0)∧
  zA (fun w=>ap k w a b) (vC k):=fun k a b=>
  o6 a5 (fun s w=>r k s w a b) fun w hw=>by
   have hp:=(qh w).mpr (qe k hw);have hc:vF w∈qB (some k):=⟨w,hw,rfl⟩
   obtain⟨a3,au,cb⟩:=a1 (some k) a 0 0 w ac hp ⟨by simp,hc⟩
   obtain⟨ak,Y,cc⟩:=a1 (some k) a 1 0 w ac hp ⟨by simp,hc⟩;refine⟨min a3 ak,sP au Y,?_⟩
   simp only[r,Matrix.smul_apply,mul_apply,of_apply,sum_univ_two,smul_eq_mul]
   exact(zY ε).mul (((cb.mono (zP (yL _ _))).mul (zY _)).add ((cc.mono (zP (yM _ _))).mul (zY _)))
 have bz:∀(k:Fin qD) (a b:Fin 2),HasDerivAt (fun Q=>ad (fun _=>Q) k a b) (bc k a b) 0:=fun k a b=>by
  have hd:zB (fun Q:Z=>ad (fun _=>Q) k a b) 0:=by
   have az:∀p q:Fin 2,zB (fun Q:Z=>(bA (fun _=>Q) k).1 p q) 0:=
    fun p q=>DifferentiableAt.comp (0:Z) (g:=fun s:Fin 1→Z=>(bA s k).1 p q)
     (f:=fun Q:Z=>fun _:Fin 1=>Q)
     ((bk k p q).differentiableAt (yF (0:Fin 1→Z) a5))
     (differentiableAt_pi.mpr fun _=>differentiableAt_id)
   simp only[ad,mul_apply,sum_univ_two]
   exact((((zW _).mul (az 0 0)).add ((zW _).mul (az 1 0))).mul (zW _)).add
    ((((zW _).mul (az 0 1)).add ((zW _).mul (az 1 1))).mul (zW _))
  exact hd.hasDerivAt
 have br:∃cw cd:O,1≤cw∧0≤cd∧∀z:Z,cw≤‖z‖→∀a b:Fin 2,‖aj z a b‖≤cd:=by
  have al:sewnInfty qx∈qB none:=⟨vG,rfl,fun _ w he=>elim (gO w he)⟩
  have hd:∀a b:Fin 2,∃δ>0,zA (fun q:(Fin 1→Z) ×Z=> inftyChartEval (e none q.1) a b q.2)
   (ball (0,0) δ):=fun a b=>bd none a b 0 ac ⟨by simp,al⟩
  choose cx bw ek using hd
  let δ:=min (min (cx 0 0) (cx 0 1)) (min (cx 1 0) (cx 1 1))
  have ax:0<δ:=sP (sP (bw 0 0) (bw 0 1)) (sP (bw 1 0) (bw 1 1))
  have c2:∀a b,zA (fun q:(Fin 1→Z) ×Z=> inftyChartEval (e none q.1) a b q.2)
   (ball (0,0) δ):=fun a b=>
   (ek a b).mono (zP (by fin_cases a<;>fin_cases b<;>simp[δ]))
  let a8:Fin 2→ Fin 2→(Fin 1→Z) ×Z→Z:=fun a b q=>
   ε*(inftyChartEval (e none q.1) a 0 q.2*h.1 0 b+inftyChartEval (e none q.1) a 1 q.2*h.1 1 b)
  have bj:∀a b,zA (a8 a b) (ball (0,0) δ):=fun a b=>
   (zY ε).mul (((c2 a 0).mul (zY _)).add ((c2 a 1).mul (zY _)))
  have cy:∀a b:Fin 2,∃C:O,0≤C∧∀ζ∈aE (0:Z) (δ/2),‖sA Z (a8 a b) (0,ζ) (fun _=>1,0)‖≤C:=fun a b=>by
   have ds:tA (fun ζ:Z=>sA Z (a8 a b) (0,ζ) (fun _=>1,0)) (aE 0 (δ/2)):=
    (oN ax (bj a b)).continuousOn.mono fun ζ bf=>zS (eA.mp bf) (fM ax)
   obtain⟨C,hC⟩:=(zL (0:Z) (δ/2)).exists_bound_of_continuousOn ds
   exact⟨max C 0,yO _ _,fun ζ bf=>yP (hC ζ bf) (yN _ _)⟩
  choose cz dt d0 using cy
  let cd:=max (max (cz 0 0) (cz 0 1)) (max (cz 1 0) (cz 1 1));let cw:=max 1 (2/δ)
  refine⟨cw,cd,yN _ _,yP (dt 0 0) (yP (yN _ _) (yN _ _)),fun z hz a b=> ?_⟩
  have ah:0<‖z‖:=zR bZ (yP (yN _ _) hz);have el:z≠0:=rD.mp ah
  have cP:‖z⁻¹‖≤δ/2:=by
   rw[sS,inv_le_iff_one_le_mul₀ ah];have h1:2/δ≤‖z‖:=yP (yO _ _) hz
   have h2:2≤‖z‖*δ:=(div_le_iff₀ ax).mp h1;linarith
  have du:z⁻¹∈aE (0:Z) (δ/2):=by rwa[eA,wM]
  have d1:((0:Fin 1→Z),z⁻¹)∈ball (0,0) δ:=by
   rw[rZ,Prod.dist_eq];exact max_lt (by simpa using ax) (by simpa using zS cP (fM ax))
  have em:=((bj a b).differentiableAt (yH.mem_nhds d1)).hasFDerivAt |>.comp_hasDerivAt (0:Z)
   ((hasDerivAt_pi.mpr fun _:Fin 1=>dT (0:Z)).prodMk (dU (0:Z) z⁻¹))
  have cQ:(fun Q:Z=>a8 a b ((fun _=>Q),z⁻¹))=fun Q:Z=>y (fun _=>Q) z a b:=by
   funext Q;simp[a8,y,inftyChartEval,inv_ne_zero el,inv_inv,mul_apply,sum_univ_two]
  have ce:aj z a b=sA Z (a8 a b) (0,z⁻¹) (fun _=>1,0):=by
   dsimp only[aj,of_apply];rw[←cQ];exact em.deriv
  rw[ce];refine yP (d0 a b z⁻¹ du) ?_;fin_cases a<;>fin_cases b<;>simp[cd]
 let am:Fin qD→Z→qK:=fun k z=> if k.1=0 then(z-qf qb)•ph else 0
 have cf:∀(k:Fin qD) (z:Z),ux k z→aj z=am k z+qd d k*ap k (qq k z)*qj d k+η k:=by
  intro k z aV;have b6:z∈vD k:=⟨yQ (yQ (qn k).2.1 (qE k).1) aV.1,aV.2⟩;have ao:qq k z∈vC k:=q1 k b6
  have dq:z∈ae:=fun⟨j,b⟩=>by
   by_cases he:(j,b)=(k,false)
   · rcases dG he with⟨rfl,rfl⟩;exact aV.1
   · have:=qi (Ne.symm he) (show‖z-qO (k,false)‖<1/2 from aV.2);have:q7<3/2:=by unfold q7;norm_num
     linarith
  have eo:ab 0 k z=1:=by
   dsimp[ab];split_ifs
   · ext a b;fin_cases a<;>fin_cases b<;>simp
   · rfl
  have d2:∀a b,HasDerivAt (fun Q:Z=>ab (fun _=>Q) k z a b) (am k z a b) 0:=fun a b=>by
   dsimp[ab,am];by_cases bh:k.1=0
   · simp only[bh,↓reduceIte,ph];fin_cases a<;>fin_cases b<;>simp
     · exact dU 0 1
     · exact dU 0 0
     · simpa using(dT (0:Z)).mul_const (z-qf qb)
     · exact dU 0 1
   · simp only[bh,↓reduceIte,Matrix.zero_apply];exact dU 0 _
  have ep:=pN (A:=fun Q=>ab (fun _=>Q) k z) (B:=fun _=>qd d k) (A':=fun _=>am k z) (B':=fun _=>0)
   d2 (fun a b=>dU 0 _)
  have er:=pN (A:=fun Q=>ab (fun _=>Q) k z*qd d k) (B:=fun Q=>r k (fun _=>Q) (qq k z))
   (A':=fun _=>am k z*qd d k+ab 0 k z*0)
   (B':=fun _=>ap k (qq k z))
   ep (fun a b=>(ar k a b).1 _ ao)
  have es:=pN (A:=fun Q=>ab (fun _=>Q) k z*qd d k*r k (fun _=>Q) (qq k z))
   (B:=fun Q=>ad (fun _=>Q) k)
   (A':=fun _=>(am k z*qd d k+ab 0 k z*0)*r k 0 (qq k z)+(ab 0 k z*qd d k)*ap k (qq k z))
   (B':=fun _=>bc k)
   er (fun a b=>bz k a b)
  ext a b
  have dv:(fun Q:Z=>y (fun _=>Q) z a b)=ᶠ[nhds 0] fun Q=>(ab (fun _=>Q) k z*qd d k*
    r k (fun _=>Q) (qq k z)*ad (fun _=>Q) k) a b:=by
   filter_upwards[yF (0:Z) a5]with Q dw;rw[rZ,wM]at dw
   rw[b5 k (fun _=>Q) z (by rwa[pi_norm_const]) aV]
  have ce:aj z a b=_:=(((es a b).congr_of_eventuallyEq dv).unique ((aq a b).1 z dq)).symm
  rw[ce,show(fun _:Fin 1=>(0:Z))=0 from rfl,eo,ba k _ ao,bb k]
  simp only[mul_zero,add_zero,mul_one,one_mul,add_mul,mul_assoc,(qY l k).2,η]
 have cg:∀(k:Fin qD) (w:Z),q7<‖w-qc k‖→‖w-qc k‖<1/2→aj w=ap k w:=by
  intro k w bq a9;have ao:w∈vC k:=⟨yQ (yQ (qn k).2.1 (qE k).1) bq,a9⟩
  have dr:w∈ae:=fun⟨j,b⟩=>by
   by_cases he:(j,b)=(k,true)
   · rcases dG he with⟨rfl,rfl⟩;exact bq
   · have hd:=qi (Ne.symm he) (show‖w-qO (k,true)‖<1/2 from a9);have:=qE j;have:=(qn j).2.2;linarith
  ext a b
  have dv:(fun Q:Z=>y (fun _=>Q) w a b)=ᶠ[nhds 0] fun Q=>r k (fun _=>Q) w a b:=by
   filter_upwards[yF (0:Z) a5]with Q dw;rw[rZ,wM]at dw
   rw[b9 k (fun _=>Q) w (by rwa[pi_norm_const]) bq a9]
  exact((aq a b).1 w dr).unique (((ar k a b).1 w ao).congr_of_eventuallyEq dv)
 exact oj d l bx c4 c5 ch c6 c7 c8 c9 ci ae rfl o aj ap η
  (fun a b=>(aq a b).2) (fun k a b=>(ar k a b).2)
  br cf cg
end
