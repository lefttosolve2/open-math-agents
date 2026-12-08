import OMAStatements.S_mo_426072
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology ContDiff
namespace AA
abbrev BB:Type:=EuclideanSpace ℝ (Fin 3)
def Ag (f:BB → ℝ) (i:Fin 3) (x:BB):ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)
def BD (a:Fin 3) (f:BB → ℝ) (x:BB):ℝ :=
  match a with
  | 0 => x 1*Ag f 2 x - x 2*Ag f 1 x
  | 1 => x 2*Ag f 0 x - x 0*Ag f 2 x
  | 2 => x 0*Ag f 1 x - x 1*Ag f 0 x
def Ak (f:BB → ℝ) (x:BB):ℝ :=
  BD 0 (BD 0 f) x+BD 1 (BD 1 f) x+BD 2 (BD 2 f) x
def Ao (θ φ : ℝ):BB :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![Real.sin θ*Real.cos φ,Real.sin θ*Real.sin φ,Real.cos θ]
def Al (f:BB → ℝ):ℝ :=
  ∫ θ in (0:ℝ)..Real.pi,
    (∫ φ in (0:ℝ)..(2*Real.pi),f (Ao θ φ))*Real.sin θ
open Real
abbrev a0:=@iteratedDeriv ℝ _ ℝ _ _
lemma a1{k}{f:ℝ → ℝ}:a0 (k+1) f=deriv (a0 k f):=iteratedDeriv_succ
lemma a2{k}{f:ℝ → ℝ}:a0 (k+1) f=a0 k (deriv f):=iteratedDeriv_succ'
lemma a3{f:ℝ → ℝ}:a0 1 f=deriv f:=iteratedDeriv_one
lemma a4{f:ℝ → ℝ}:a0 0 f=f:=iteratedDeriv_zero
lemma a5{k}{f:ℝ → ℝ}:a0 k f=deriv^[k] f:=iteratedDeriv_eq_iterate
lemma a6{f g:ℝ → ℝ}{x}(m)(h:f =ᶠ[𝓝 x] g):a0 m f x=a0 m g x:=h.iteratedDeriv_eq m
abbrev a7(d:ℕ):=EuclideanSpace ℝ (Fin d)
abbrev a8:=fun{E F}[NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup F][NormedSpace ℝ F](f:E → F)=>ContDiff ℝ ∞ f
abbrev a9:=fun{E F}[NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup F][NormedSpace ℝ F](f:E → F)(s:Set E)=>ContDiffOn ℝ ∞ f s
abbrev b0:=fun{X Y}[TopologicalSpace X][TopologicalSpace Y]
 (f:X → Y)(s:Set X)=>ContinuousOn f s
abbrev b3:=@HasDerivAt
abbrev b4:=@HasDerivWithinAt
abbrev b5:=@HasFDerivAt
abbrev b6:=@FiniteDimensional ℝ
abbrev b7:=WithTop ℕ∞
abbrev b8:=@EuclideanSpace.proj
abbrev b9:=@EuclideanSpace.single
abbrev c4:=@Finset.range
abbrev c5:=@Finset.Icc
abbrev c6:=@Finset.univ
abbrev c7:=@Submodule.span ℝ
abbrev c8:=@ContinuousLinearMap.apply ℝ
abbrev c9:=@continuousMultilinearCurryLeftEquiv ℝ
abbrev d1:=@continuousMultilinearCurryFin0 ℝ
abbrev d2:=(Ioo (-1) 2:Set ℝ)
abbrev d3:=@Real.exp_pos
abbrev d4:=@Real.dist_eq
abbrev d5:=@Real.norm_eq_abs
abbrev d6:=@Real.contDiff_exp
abbrev d7:=@Real.continuous_exp
abbrev d8:=@Real.sq_sqrt
abbrev d9:=@Real.sqrt_le_sqrt
abbrev e0:=@intervalIntegral.integral_add_adjacent_intervals
abbrev e3:=@continuousOn_const
abbrev e4:=@continuousOn_id
abbrev e5:=@contDiff_const
abbrev e6:=@contDiff_id
abbrev e7:=@contDiff_snd
abbrev e8:=@contDiffOn_const
abbrev e9:=@continuous_const
abbrev f0:=@continuous_snd
abbrev f3:=@contDiffAt_const
abbrev f4:=@contDiffAt_id
abbrev f5:=@mul_le_mul_of_nonneg_left
abbrev f6:=@mul_le_mul_of_nonneg_right
abbrev f7:=@mul_le_mul
abbrev f8:=@pow_le_pow_left₀
abbrev f9:=@Metric.tendstoUniformlyOn_iff
abbrev g0:=@Metric.continuousWithinAt_iff
abbrev g3:=@eventually_of_mem
abbrev g4:=@Eventually.of_forall
abbrev g5:=@eventually_atTop
abbrev g6:=@isOpen_Ioo
abbrev g7:=@isOpen_univ
abbrev g8:=@isCompact_Icc
abbrev g9:=@isCompact_closedBall
abbrev h5:=@Ioo_subset_Icc_self
abbrev h6:=@uniqueDiffOn_Icc
abbrev h7:=@convex_Icc
abbrev h8:=@sq_nonneg
abbrev h9:=@mul_nonneg
abbrev i0:=@add_nonneg
abbrev i1:=@pow_nonneg
abbrev i2:=@abs_nonneg
abbrev i3:=@norm_nonneg
abbrev i4:=@zero_le_one
abbrev i5:=@le_max_left
abbrev i6:=@le_max_right
abbrev i7:=@le_abs_self
abbrev i8:=@abs_add_le
abbrev i9:=@abs_of_nonneg
abbrev j0:=@abs_of_pos
abbrev j1:=@Function.iterate_succ_apply
abbrev j2:=@ContinuousMultilinearMap.apply ℝ
abbrev j3:=@Finset.sum_range_succ
abbrev j4:=@sub_eq_zero
abbrev j5:=@Nat.cast_nonneg
abbrev j6:=@Nat.factorial_ne_zero
abbrev j7:=@Finset.sum_congr
abbrev j8:=@Finset.sum_nonneg
abbrev j9:=@Finset.sum_le_sum
abbrev k0:=@Finset.sum_insert
abbrev k1:=@Finset.single_le_sum
abbrev k2:=@Finset.mem_univ
abbrev k3:=@HasDerivAt.fun_sum
abbrev k4:=@ContDiff.sum
abbrev k5:=@Continuous.prodMk_right
abbrev k6:=@Submodule.subset_span
abbrev k7:=@Submodule.smul_mem
abbrev k8:=@List.mem_cons_self
abbrev k9:=@List.mem_cons_of_mem
abbrev l0:=@List.mem_cons
abbrev l1:=@List.mem_map
abbrev l2:=@intervalIntegrable_const
abbrev l3:=@intervalIntegral.integral_mono_on
abbrev l4:=@intervalIntegral.integral_neg
abbrev l5:=@intervalIntegral.integral_nonneg
abbrev l6:=@intervalIntegral.integral_congr
abbrev l7:=@intervalIntegral.integral_eq_sub_of_hasDerivAt
abbrev l8:=@iteratedFDeriv_succ_apply_left
abbrev l9:=@hasDerivAt_id
abbrev m0:=@hasDerivAt_const
abbrev m1:=@hasDerivWithinAt_id
abbrev m2:=@hasDerivWithinAt_const
abbrev I1:Set ℝ:=Icc (-1:ℝ) 1
lemma q4 (n:ℕ):(n:b7)≤∞:=WithTop.coe_le_coe.mpr le_top
lemma n0 {z:ℝ}(hz:z ∈ I1):0≤1-z^2:=by nlinarith[hz.1,hz.2]
lemma v5 (z:ℝ):1-z^2≤1:=by nlinarith[h8 z]
lemma t2 {a b:ℕ}(h:a≤ b){z:ℝ}(hz:z ∈ I1) :
  (1-z^2)^b≤(1-z^2)^a :=
 pow_le_pow_of_le_one (n0 hz) (v5 z) h
lemma w3 (m:ℕ) (z:ℝ) :
  b3 (fun s:ℝ => (1-s^2)^(m+1))
   (((m:ℝ)+1)*(1-z^2)^m*(-2*z)) z:=by
 have hp:b3 (fun s:ℝ => 1-s^2) (-2*z) z :=((hasDerivAt_pow 2 z).const_sub 1).congr_deriv (by ring)
 exact(hp.pow (m+1)).congr_deriv (by push_cast;ring)
lemma o1 {E F:Type*} [NormedAddCommGroup E][NormedSpace ℝ E]
  [NormedAddCommGroup F][NormedSpace ℝ F]{U:Set E}(hU:IsOpen U){f:E → F}
  (hf:a9 f U):a9 (fderiv ℝ f) U :=
 fun x hx=>((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m:=∞) (by simp)).contDiffWithinAt
lemma o3 {g:ℝ → ℝ}(hg:a8 g):a8 (deriv g) :=(hg.fderiv_right (m:=∞) (by simp)).clm_apply e5
lemma m4 (k:ℕ){g:ℝ → ℝ}(hg:a8 g) :
  a8 (a0 k g):=by
 induction k with
 | zero=>simpa using hg
 | succ k ih=>rw[a1];exact o3 ih
lemma u7 (k:ℕ){g:ℝ → ℝ}(hg:a8 g) (z:ℝ) :
  b3 (a0 k g) (a0 (k+1) g z) z:=by
 rw[a1];exact((m4 k hg).differentiable (by simp) z).hasDerivAt
lemma u6 (k:ℕ){U:Set ℝ}(hU:IsOpen U){g:ℝ → ℝ}
  (hg:a9 g U):a9 (a0 k g) U:=by
 induction k with
 | zero=>simpa using hg
 | succ k ih =>
  rw[a1];exact(o1 hU ih).clm_apply e8
lemma r2 (k:ℕ){U:Set ℝ}(hU:IsOpen U){f g:ℝ → ℝ}
  (hf:a9 f U) (hg:a9 g U){t:ℝ}(ht:t ∈ U) :
  a0 k (fun s=>f s+g s) t=a0 k f t+a0 k g t:=by
 induction k generalizing t with
 | zero=>simp
 | succ k ih =>
  rw[a1,a1,a1];have he:a0 k (fun s=>f s+g s) =ᶠ[𝓝 t]
    fun s=>a0 k f s+a0 k g s :=
   g3 (hU.mem_nhds ht) fun s hs=>ih hs
  rw[he.deriv_eq];exact deriv_add ((u6 k hU hf).differentiableOn (by simp) t ht |>.differentiableAt
   (hU.mem_nhds ht))
   ((u6 k hU hg).differentiableOn (by simp) t ht |>.differentiableAt (hU.mem_nhds ht))
lemma t3 (k:ℕ) (c:ℝ){U:Set ℝ}(hU:IsOpen U){f:ℝ → ℝ}
  (hf:a9 f U){t:ℝ}(ht:t ∈ U) :
  a0 k (fun s=>c*f s) t=c*a0 k f t:=by
 induction k generalizing t with
 | zero=>simp
 | succ k ih =>
  rw[a1,a1]
  have he:a0 k (fun s=>c*f s) =ᶠ[𝓝 t] fun s=>c*a0 k f s :=g3 (hU.mem_nhds ht) fun s hs=>ih hs
  rw[he.deriv_eq];exact deriv_const_mul c
   (((u6 k hU hf).contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp))
lemma A3 (k:ℕ){U:Set ℝ}(hU:IsOpen U){f g:ℝ → ℝ}
  (hf:a9 f U) (hg:a9 g U){t:ℝ}(ht:t ∈ U) :
  a0 k (fun s=>f s-g s) t=a0 k f t-a0 k g t:=by
 have h1:(fun s=>f s-g s)=fun s=>f s+(-1:ℝ)*g s:=by ext s;ring
 rw[h1,r2 k hU hf (e8.mul hg) ht,t3 k (-1) hU hg ht];ring
lemma A1 (k:ℕ){ι : Type*}(S:Finset ι){U:Set ℝ}(hU:IsOpen U)
  (f : ι → ℝ → ℝ) (hf:∀ i ∈ S,a9 (f i) U){t:ℝ}(ht:t ∈ U) :
  a0 k (fun s => ∑ i ∈ S,f i s) t = ∑ i ∈ S,a0 k (f i) t:=by
 classical
 induction S using Finset.induction_on with
 | empty =>
  cases k with
  | zero=>simp
  | succ k=>simp[a1]
 | insert a S ha ih =>
  have h0:(fun s => ∑ i ∈ insert a S,f i s) =fun s=>f a s+∑ i ∈ S,f i s:=funext fun s=>k0 ha
  rw[h0,k0 ha,r2 k hU (hf a (Finset.mem_insert_self a S))
    (ContDiffOn.sum fun i hi=>hf i (Finset.mem_insert_of_mem hi)) ht,
   ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi))]
lemma w4 (k:ℕ):a8 (fun z:ℝ => (1-z^2)^k) :=(e5.sub (e6.pow 2)).pow k
lemma u3 (p k:ℕ){g:ℝ → ℝ}(hg:a8 g) :
  b0 (fun z=>(1-z^2)^p*a0 k g z^2) I1 :=
 ((w4 p).mul ((m4 k hg).pow 2)).continuous.continuousOn
lemma A2 (k:ℕ){U:Set ℝ}(hU:IsOpen U){f g:ℝ → ℝ}
  (hf:a9 f U) (hg:a9 g U){t:ℝ}(ht:t ∈ U) :
  a0 k (fun s=>f s*g s) t = ∑ j ∈ c4 (k+1),(Nat.choose k j:ℝ)*a0 j f t*a0 (k-j) g t:=by
 induction k generalizing t with
 | zero=>simp
 | succ k ih =>
  have hd:∀ {q:ℝ → ℝ},a9 q U → ∀ m,b3 (a0 m q) (a0 (m+1) q t) t:=fun hq m=>by
   rw[a1];exact(((u6 m hU hq).contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have h0:∀ j ∈ c4 (k+1),b3 (fun s=>(Nat.choose k j:ℝ)*a0 j f s*a0 (k-j) g s)
     ((Nat.choose k j:ℝ)*(a0 (j+1) f t*a0 (k-j) g t +a0 j f t*a0 (k-j+1) g t)) t:=fun j _=>by
   simpa[mul_assoc,mul_add] using((hd hf j).mul (hd hg (k-j))).const_mul (Nat.choose k j:ℝ)
  rw[a1,Filter.EventuallyEq.deriv_eq (g3 (hU.mem_nhds ht) fun s hs=>ih hs),(k3 h0).deriv]
  have h1:∀ j ∈ c4 (k+1),(Nat.choose k j:ℝ) *(a0 (j+1) f t*a0 (k-j) g t +
     a0 j f t*a0 (k-j+1) g t) =
    (Nat.choose k j:ℝ)*a0 (j+1) f t*a0 (k+1-(j+1)) g t +
    (Nat.choose k j:ℝ)*a0 j f t*a0 (k+1-j) g t:=fun j hj=>by
   have:=Finset.mem_range.mp hj
   rw[show k+1-(j+1)=k-j by omega,show k+1-j=k-j+1 by omega];ring
  rw[j7 rfl h1,Finset.sum_add_distrib,j3,
   Finset.sum_range_succ' _ k,j3 _ (k+1),Finset.sum_range_succ' _ k]
  have hm:∀ j ∈ c4 k,(Nat.choose (k+1) (j+1):ℝ) *a0 (j+1) f t*a0 (k+1-(j+1)) g t =
    (Nat.choose k j:ℝ)*a0 (j+1) f t*a0 (k+1-(j+1)) g t +
    (Nat.choose k (j+1):ℝ)*a0 (j+1) f t *a0 (k+1-(j+1)) g t:=fun j _=>by
   rw[Nat.choose_succ_succ,Nat.cast_add];ring
  rw[j7 rfl hm,Finset.sum_add_distrib];simp;ring
lemma D7 (k:ℕ){f g:ℝ → ℝ}(hf:a8 f) (hg:a8 g) (z:ℝ) :
  a0 k (fun s=>f s*g s) z = ∑ j ∈ c4 (k+1),(Nat.choose k j:ℝ)*a0 j f z*a0 (k-j) g z :=
 A2 k g7 hf.contDiffOn hg.contDiffOn trivial
lemma u9 (k:ℕ){f g:ℝ → ℝ}(hf:a8 f) (hg:a8 g) :
  a0 k (fun s=>f s-g s)=fun z=>a0 k f z-a0 k g z :=
 funext fun _=>A3 k g7 hf.contDiffOn hg.contDiffOn trivial
lemma u1 (k:ℕ) (c:ℝ){f:ℝ → ℝ}(hf:a8 f) :
  a0 k (fun s=>c*f s)=fun z=>c*a0 k f z :=
 funext fun _=>t3 k c g7 hf.contDiffOn trivial
lemma E7 (k:ℕ){ι : Type*}(S:Finset ι) (f : ι → ℝ → ℝ)
  (hf:∀ i ∈ S,a8 (f i)) :
  a0 k (fun s => ∑ i ∈ S,f i s)=fun z => ∑ i ∈ S,a0 k (f i) z :=
 funext fun _=>A1 k S g7 f (fun i hi=>(hf i hi).contDiffOn) trivial
lemma o4 {k:ℕ}(hk:1≤ k) (c:ℝ) (z:ℝ) :
  a0 k (fun _:ℝ => c) z=0:=by
 obtain ⟨m,rfl⟩ : ∃ m,k=m+1:=⟨k-1,by omega⟩
 rw[a2];simp
def m3 (g:ℝ → ℝ):ℝ:=∫ z in (-1:ℝ)..1,g z
lemma s6 {g:ℝ → ℝ}(hg:b0 g I1) :
  IntervalIntegrable g volume (-1) 1 :=
 hg.intervalIntegrable_of_Icc (by norm_num)
lemma o5 {f g:ℝ → ℝ}(h:∀ z ∈ I1,f z=g z):m3 f=m3 g :=
 l6 fun z hz=>h z (by rwa [uIcc_of_le (by norm_num)] at hz)
lemma n3 (c:ℝ):m3 (fun _=>c)=2*c:=by
 unfold m3;rw[intervalIntegral.integral_const,smul_eq_mul];ring
lemma m5 (c:ℝ) (g:ℝ → ℝ):m3 (fun z=>c*g z)=c*m3 g :=intervalIntegral.integral_const_mul c g
lemma n5 {f g:ℝ → ℝ}(hf:b0 f I1) (hg:b0 g I1) :
  m3 (fun z=>f z+g z)=m3 f+m3 g :=
 intervalIntegral.integral_add (s6 hf) (s6 hg)
lemma q6 {f g:ℝ → ℝ}(hf:b0 f I1) (hg:b0 g I1) :
  m3 (fun z=>f z-g z)=m3 f-m3 g :=
 intervalIntegral.integral_sub (s6 hf) (s6 hg)
lemma v6 {ι : Type*}(S:Finset ι) (f : ι → ℝ → ℝ)
  (hf:∀ i ∈ S,b0 (f i) I1) :
  m3 (fun z => ∑ i ∈ S,f i z) = ∑ i ∈ S,m3 (f i) :=
 intervalIntegral.integral_finsetSum fun i hi=>s6 (hf i hi)
lemma n8 {g:ℝ → ℝ}(h:∀ z ∈ I1,0≤ g z):0≤ m3 g :=l5 (by norm_num) h
lemma n4 {f g:ℝ → ℝ}(hf:b0 f I1) (hg:b0 g I1)
  (h:∀ z ∈ I1,f z≤ g z):m3 f≤ m3 g :=
 l3 (by norm_num) (s6 hf) (s6 hg) h
lemma y9 {g:ℝ → ℝ}(hg:b0 g I1) :
  |m3 g| ≤ m3 (fun z => |g z|):=by
 refine abs_le.mpr ⟨?_,n4 hg hg.abs fun z _=>i7 _⟩
 have h:=n4 (f:=fun z => -|g z|) (g:=g) hg.abs.neg hg fun z _=>neg_abs_le _
 have hn:m3 (fun z => -|g z|) = -m3 (fun z => |g z|):=l4;linarith
lemma w9 {f f':ℝ → ℝ}(hd:∀ z ∈ I1,b3 f (f' z) z)
  (hc:b0 f' I1):m3 f'=f 1-f (-1) :=
 l7
  (fun z hz=>hd z (by rwa [uIcc_of_le (by norm_num)] at hz)) (s6 hc)
lemma C7 {f f':ℝ → ℝ}(hf:b0 f I1)
  (hd:∀ z ∈ I1,b4 f (f' z) I1 z) (hc:b0 f' I1) :
  m3 f'=f 1-f (-1) :=
 intervalIntegral.integral_eq_sub_of_hasDeriv_right (by rwa [uIcc_of_le (by norm_num)])
  (fun z hz=>by
   rw[min_eq_left (by norm_num),max_eq_right (by norm_num)] at hz
   exact((hd z ⟨hz.1.le,hz.2.le⟩).hasDerivAt (Icc_mem_nhds hz.1 hz.2)).hasDerivWithinAt)
  (s6 hc)
lemma r9 {q:ℝ → ℝ}(hq:b0 q I1)
  (h0:∀ s ∈ I1,0≤ q s){a b:ℝ}(ha:a ∈ I1) (hb:b ∈ I1) :
  ∫ s in a..b,q s≤ m3 q:=by
 have hi:∀ p r,p ∈ I1 → r ∈ I1 → IntervalIntegrable q volume p r:=fun p r hp hr =>
  (hq.mono (uIcc_subset_Icc hp hr)).intervalIntegrable
 have h1:=e0 (hi (-1) a ⟨le_rfl,by norm_num⟩ ha)
  (hi a b ha hb)
 have h2:=e0 (hi (-1) b ⟨le_rfl,by norm_num⟩ hb)
  (hi b 1 hb ⟨by norm_num,le_rfl⟩)
 have n1:0 ≤ ∫ s in (-1)..a,q s :=l5 ha.1 fun s hs=>h0 s ⟨hs.1,hs.2.trans ha.2⟩
 have n2:0 ≤ ∫ s in b..1,q s :=l5 hb.2 fun s hs=>h0 s ⟨hb.1.trans hs.1,hs.2⟩;unfold m3;linarith
lemma p3 {f:ℝ → ℝ}(hf:b0 f I1)
  (h0:m3 (fun z=>f z^2)=0):∀ z ∈ I1,f z=0:=fun z₀ hz₀=>by
 by_contra hne
 have hc:0< f z₀^2/2:=half_pos (sq_pos_of_ne_zero hne)
 obtain ⟨δ,hδ,hb⟩:=g0.mp (hf.pow 2 z₀ hz₀) _ hc
 let a:=max (-1:ℝ) (z₀ - δ / 2);let b:=min (1:ℝ) (z₀+δ / 2)
 have h1:a< b:=max_lt (lt_min (by norm_num) (by linarith[hz₀.1]))
  (lt_min (by linarith[hz₀.2]) (by linarith))
 have h2:a ∈ I1:=⟨i5 _ _,h1.le.trans (min_le_left _ _)⟩
 have h3:b ∈ I1:=⟨h2.1.trans h1.le,min_le_left _ _⟩
 have hm:(b-a)*(f z₀^2/2) ≤ ∫ z in a..b,f z^2:=by
  simpa[smul_eq_mul] using l3 (μ:=volume)
   (f:=fun _=>f z₀^2/2) h1.le l2
   (((hf.pow 2).mono (Icc_subset_Icc h2.1 h3.2)).intervalIntegrable_of_Icc h1.le) fun z hz=>by
    have h:=hb ⟨h2.1.trans hz.1,hz.2.trans h3.2⟩ (by
     rw[d4,abs_lt];exact⟨by linarith[i6 (-1) (z₀ - δ / 2),hz.1],
      by linarith[min_le_right 1 (z₀+δ / 2),hz.2]⟩)
    rw[d4,abs_lt] at h;change _< f z^2-f z₀^2∧_ at h
    show f z₀^2/2≤ f z^2;linarith[h.1]
 have h4:=r9 (q:=fun z=>f z^2) (hf.pow 2) (fun _ _=>h8 _) h2 h3
 linarith[mul_pos (sub_pos.mpr h1) hc]
lemma D9 {f g:ℝ → ℝ}(hf:b0 f I1) (hg:b0 g I1) :
  m3 (fun z=>f z*g z) ≤ sqrt (m3 (fun z=>f z^2))*sqrt (m3 (fun z=>g z^2)):=by
 let A:=m3 (fun z=>f z^2);let B:=m3 (fun z=>g z^2);let C:=m3 (fun z=>f z*g z)
 have hA:0≤ A:=n8 fun _ _=>h8 _;rcases eq_or_lt_of_le hA with h0 | hAp
 · change C≤_;rw[show C=0 from(o5 (g:=fun _=>0) fun z hz=>by
    simp[p3 hf h0.symm z hz]).trans (by simp[n3])];positivity
 · have h2:0≤ m3 (fun z=>(A*g z-C*f z)^2):=n8 fun _ _=>h8 _
   have he:(fun z=>(A*g z-C*f z)^2) =fun z=>A^2*g z^2+C^2*f z^2-(2*A*C)*(f z*g z):=by ext;ring
   rw[he,q6 (by exact((e3.mul (hg.pow 2)).add
      (e3.mul (hf.pow 2)))) (by exact e3.mul (hf.mul hg)),
    n5 (by exact e3.mul (hg.pow 2))
     (by exact e3.mul (hf.pow 2)),m5,m5,m5] at h2
   have h1:0≤ A*(A*B-C^2):=by
    change 0≤ A^2*B+C^2*A-2*A*C*C at h2;linarith
   have h3:C^2≤ A*B:=sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 hAp)
   exact(i7 C).trans ((sqrt_sq_eq_abs C).symm.trans_le ((d9 h3).trans_eq (sqrt_mul hA B)))
lemma B7 {f:ℝ → ℝ}(hf:b0 f I1) :
  0< m3 (fun z=>exp (f z)):=by
 obtain ⟨z₀,h2,h0⟩:=g8.exists_isMinOn ⟨0,by norm_num,by norm_num⟩ hf
 have h1:2*exp (f z₀)≤ m3 (fun z=>exp (f z)):=by
  rw [← n3];exact n4 e3 (d7.comp_continuousOn hf)
   fun z hz=>exp_le_exp.mpr (h0 hz)
 linarith[d3 (f z₀)]
lemma s4 (x:BB) : ‖x‖ ^ 2=x 0^2+x 1^2+x 2^2:=by
 rw[EuclideanSpace.norm_sq_eq,Fin.sum_univ_three];simp[norm_eq_abs,sq_abs]
lemma D4 (θ φ : ℝ) : ‖Ao θ φ‖ = 1:=by
 have h0:‖Ao θ φ‖ ^ 2=1:=by
  rw[s4];change (sin θ*cos φ)^2+(sin θ*sin φ)^2+cos θ ^ 2=1;have h1:=sin_sq_add_cos_sq φ
  have h2:=sin_sq_add_cos_sq θ;nlinarith
 nlinarith[i3 (Ao θ φ)]
lemma u5 {f g:BB → ℝ}(h:∀ u:BB,‖u‖ = 1 → f u=g u) :
  Al f=Al g:=by
 unfold Al;refine l6 fun θ _ => ?_
 rw[l6 fun φ _=>h (Ao θ φ) (D4 θ φ)]
lemma D3 {g:ℝ → ℝ}(hg:b0 g I1) :
  Al (fun u=>g (u 2))=2*π*m3 g:=by
 unfold Al;have h1:∀ θ : ℝ,(∫ φ in (0:ℝ)..(2*π),g (Ao θ φ 2))*sin θ =
   (2*π)*(g (cos θ)*(-(-sin θ))):=fun θ => by
  have:(fun _:ℝ => g (cos θ))=fun φ => g (Ao θ φ 2):=rfl
  rw [← this,intervalIntegral.integral_const,smul_eq_mul];ring
 simp_rw[h1,intervalIntegral.integral_const_mul];congr 1
 have h2:(fun θ => g (cos θ)*- -sin θ) =fun θ => -(g (cos θ)*(-sin θ)):=by ext θ;ring
 rw[h2,l4];have h0:∫ θ in (0:ℝ)..Real.pi,g (cos θ)*(-sin θ) = ∫ z in cos 0..Real.cos π,g z :=
  intervalIntegral.integral_comp_mul_deriv' (a:=0) (b:=π)
   (f:=cos) (f':=fun θ => -sin θ) (g:=g)
   (fun θ _=>hasDerivAt_cos θ) continuous_sin.neg.continuousOn
   (hg.mono fun z hz=>by
    rcases hz with⟨θ,_,rfl⟩;exact⟨neg_one_le_cos θ,cos_le_one θ⟩)
 rw[h0,cos_zero,cos_pi,intervalIntegral.integral_symm,neg_neg];rfl
def y3 (g:ℝ → ℝ) (z:ℝ):ℝ :=(1-z^2)*a0 2 g z-2*z*deriv g z
lemma t9 {g:ℝ → ℝ}(hg:a8 g):a8 (y3 g) :=((e5.sub (e6.pow 2)).mul (m4 2 hg)).sub
  ((e5.mul e6).mul (o3 hg))
lemma z9 (k:ℕ){g:ℝ → ℝ}(hg:a8 g) (z:ℝ) :
  a0 k (y3 g) z=(1-z^2)*a0 (k+2) g z -
   2*((k:ℝ)+1)*z*a0 (k+1) g z -
   (k:ℝ)*((k:ℝ)+1)*a0 k g z:=by
 induction k generalizing z with
 | zero=>simp[y3]
 | succ k ih =>
  rw[a1,show a0 k (y3 g)=fun s =>(1-s^2)*a0 (k+2) g s - 2*((k:ℝ)+1)*s*a0 (k+1) g s -
   (k:ℝ)*((k:ℝ)+1)*a0 k g s from funext ih]
  have h1:b3 (fun s=>(1-s^2)*a0 (k+2) g s)
    ((-2*z)*a0 (k+2) g z+(1-z^2)*a0 (k+3) g z) z:=by
   have hp:b3 (fun s:ℝ => 1-s^2) (-2*z) z:=by
    simpa using((hasDerivAt_pow 2 z).const_sub 1).congr_deriv (by ring)
   exact hp.mul (u7 (k+2) hg z)
  have h2:b3 (fun s=>2*((k:ℝ)+1)*s*a0 (k+1) g s)
    (2*((k:ℝ)+1)*a0 (k+1) g z +2*((k:ℝ)+1)*z*a0 (k+2) g z) z:=by
   have hp:b3 (fun s:ℝ => 2*((k:ℝ)+1)*s) (2*((k:ℝ)+1)) z:=by
    simpa using(l9 z).const_mul (2*((k:ℝ)+1))
   exact hp.mul (u7 (k+1) hg z)
  have h3:=(u7 k hg z).const_mul ((k:ℝ)*((k:ℝ)+1))
  have h0:b3 (fun s=>(1-s^2)*a0 (k+2) g s - 2*((k:ℝ)+1)*s*a0 (k+1) g s -
    (k:ℝ)*((k:ℝ)+1)*a0 k g s) _ z:=(h1.sub h2).sub h3
  rw[h0.deriv];push_cast;ring
lemma D0 (k:ℕ){a g:ℝ → ℝ}(ha:a8 a) (hg:a8 g) :
  m3 (fun z=>(1-z^2)^k*a0 k g z*(a z*a0 k (y3 g) z)) =
   -m3 (fun z=>a z*(1-z^2)^(k+1)*a0 (k+1) g z^2) -
   m3 (fun z=>deriv a z*(1-z^2)^(k+1) *a0 k g z*a0 (k+1) g z) -
   (k:ℝ)*((k:ℝ)+1) *m3 (fun z=>a z*(1-z^2)^k*a0 k g z^2):=by
 let F:ℝ → ℝ:=fun z =>a z*(1-z^2)^(k+1)*a0 k g z*a0 (k+1) g z
 let F':ℝ → ℝ:=fun z =>(1-z^2)^k*a0 k g z*(a z*a0 k (y3 g) z) +a z*(1-z^2)^(k+1)*a0 (k+1) g z^2 +
  deriv a z*(1-z^2)^(k+1)*a0 k g z*a0 (k+1) g z +
  (k:ℝ)*((k:ℝ)+1)*(a z*(1-z^2)^k*a0 k g z^2)
 have hd:∀ z ∈ I1,b3 F (F' z) z:=fun z _=>by
  have ha':b3 a (deriv a z) z:=(ha.differentiable (by simp) z).hasDerivAt
  refine(((ha'.mul (w3 k z)).mul (u7 k hg z)).mul (u7 (k+1) hg z)).congr_deriv ?_
  simp only[F',Pi.mul_apply,z9 k hg z,pow_succ];ring
 have h1:b0 (fun z =>(1-z^2)^k*a0 k g z*(a z*a0 k (y3 g) z)) I1 :=
  (((e5.sub (e6.pow 2)).pow k).mul (m4 k hg) |>.mul
   (ha.mul (m4 k (t9 hg)))).continuous.continuousOn
 have h2:b0 (fun z =>a z*(1-z^2)^(k+1)*a0 (k+1) g z^2) I1 :=
  ((ha.mul ((e5.sub (e6.pow 2)).pow (k+1))).mul ((m4 (k+1) hg).pow 2)).continuous.continuousOn
 have h3:b0 (fun z=>deriv a z*(1-z^2)^(k+1) *a0 k g z*a0 (k+1) g z) I1 :=
  ((((o3 ha).mul ((e5.sub (e6.pow 2)).pow (k+1))).mul
   (m4 k hg)).mul (m4 (k+1) hg)).continuous.continuousOn
 have h4:b0 (fun z =>a z*(1-z^2)^k*a0 k g z^2) I1 :=((ha.mul ((e5.sub (e6.pow 2)).pow k)).mul
   ((m4 k hg).pow 2)).continuous.continuousOn
 have h0:m3 F'=0:=by
  rw[w9 hd (((h1.add h2).add h3).add (e3.mul h4))];simp[F,zero_pow (Nat.succ_ne_zero k)]
 simp only[F'] at h0;rw[n5 (by exact((h1.add h2).add h3)) (by exact e3.mul h4),
  n5 (by exact h1.add h2) h3,n5 h1 h2,m5] at h0
 linarith
def y5 (g:ℝ → ℝ) (z:ℝ):ℝ :=
 (1-z^2)*derivWithin (derivWithin g I1) I1 z-2*z*derivWithin g I1 z
lemma y0:UniqueDiffOn ℝ I1:=h6 (by norm_num)
lemma p4 {g:ℝ → ℝ}(hg:a9 g I1) :
  a9 (derivWithin g I1) I1 :=
 hg.derivWithin y0 (m:=∞) (by simp)
lemma x0 {g:ℝ → ℝ}(hg:a9 g I1){z:ℝ}(hz:z ∈ I1) :
  b4 g (derivWithin g I1 z) I1 z :=
 (hg.differentiableOn (by simp) z hz).hasDerivWithinAt
lemma E1 {g:ℝ → ℝ}(hg:a9 g I1):m3 (y5 g)=0:=by
 have h0:=p4 hg;have h1:=p4 h0;let F:ℝ → ℝ:=fun z=>(1-z^2)*derivWithin g I1 z
 have h2:b0 F I1 :=(e3.sub (e4.pow 2)).mul h0.continuousOn
 have h3:∀ z ∈ I1,b4 F (y5 g z) I1 z:=fun z hz=>by
  have hw:b4 (fun s:ℝ => 1-s^2) (-2*z) I1 z :=
   (((hasDerivAt_pow 2 z).const_sub 1).congr_deriv (by ring)).hasDerivWithinAt
  exact(hw.mul (x0 h0 hz)).congr_deriv (by simp only[y5];ring)
 have h4:b0 (y5 g) I1 :=((e3.sub (e4.pow 2)).mul h1.continuousOn).sub
   ((e3.mul e4).mul h0.continuousOn)
 rw[C7 h2 h3 h4];simp[F]
lemma A0:a8 (fun x:BB => ‖x‖ ^ 2):=by
 have:(fun x:BB => ‖x‖ ^ 2)=fun x=>x 0^2+x 1^2+x 2^2 :=funext s4;rw[this]
 exact(((b8 0:BB →L[ℝ] ℝ).contDiff.pow 2).add ((b8 1:BB →L[ℝ] ℝ).contDiff.pow 2)).add
  ((b8 2:BB →L[ℝ] ℝ).contDiff.pow 2)
def u2 (x:BB):ℝ:=smoothTransition (4*‖x‖ ^ 2-1)
lemma C9:a8 u2 :=smoothTransition.contDiff.comp (((e5.mul A0).sub e5))
lemma w6 {x:BB}(hx : ‖x‖ ≤ 1/2):u2 x=0 :=
 smoothTransition.zero_of_nonpos (by nlinarith[i3 x])
lemma x5 {x:BB}(h1:3/4 < ‖x‖):u2 x=1 :=smoothTransition.one_of_one_le (by nlinarith)
def m8 (j:Fin 3) (x:BB):ℝ:=‖x‖⁻¹*x j
lemma o6 (j:Fin 3) (x:BB):m8 j x ∈ I1:=by
 by_cases hx:x=0
 · simp[m8,hx]
 · refine abs_le.mp ?_
   have hn:0 < ‖x‖:=norm_pos_iff.mpr hx;rw[m8,abs_mul,j0 (inv_pos.mpr hn),← d5]
   calc ‖x‖⁻¹*‖x j‖ ≤ ‖x‖⁻¹*‖x‖ :=
           f5 (PiLp.norm_apply_le x j) (inv_nonneg.mpr hn.le)
     _=1:=inv_mul_cancel₀ hn.ne'
lemma r7 (j:Fin 3){x:BB}(hx:x≠0) :
  ContDiffAt ℝ ∞ (m8 j) x:=by
 have hn:0 < ‖x‖:=norm_pos_iff.mpr hx
 have h0:(fun y:BB => ‖y‖)=fun y=>sqrt (‖y‖ ^ 2) :=funext fun y=>(sqrt_sq (i3 y)).symm
 have h1:ContDiffAt ℝ ∞ (fun y:BB => ‖y‖) x:=by
  rw[h0];exact(contDiffAt_sqrt (pow_pos hn 2).ne').comp x A0.contDiffAt
 exact(h1.inv hn.ne').mul (b8 j:BB →L[ℝ] ℝ).contDiff.contDiffAt
lemma p9 (j i:Fin 3){x:BB}(hx:x≠0) :
  Ag (m8 j) i x = ‖x‖⁻¹*(if i=j then 1 else 0)-(‖x‖ ^ 3)⁻¹*(x j*x i):=by
 have hn:0 < ‖x‖:=norm_pos_iff.mpr hx;have h2:∀ k:Fin 3,b5 (fun y:BB=>y k)
   (b8 k:BB →L[ℝ] ℝ) x :=
  fun k=>(b8 k:BB →L[ℝ] ℝ).hasFDerivAt
 have h4:b5 (fun y:BB => ‖y‖ ^ 2)
   ((2*x 0)•(b8 0:BB →L[ℝ] ℝ) +(2*x 1)•(b8 1:BB →L[ℝ] ℝ) +(2*x 2)•(b8 2:BB →L[ℝ] ℝ)) x:=by
  have heq:(fun y:BB => ‖y‖ ^ 2)=fun y=>y 0^2+y 1^2+y 2^2 :=funext s4;rw[heq]
  have hp:∀ k:Fin 3,b5 (fun y:BB=>y k^2)
    ((2*x k)•(b8 k:BB →L[ℝ] ℝ)) x:=fun k=>by
   simpa[pow_one,smul_smul] using(h2 k).pow 2
  exact((hp 0).add (hp 1)).add (hp 2)
 have h0:b3 (fun r:ℝ => (sqrt r)⁻¹) (-(2*‖x‖ ^ 3)⁻¹) (‖x‖ ^ 2):=by
  have hs:=(hasDerivAt_sqrt (pow_pos hn 2).ne').inv
   (by rw[sqrt_sq hn.le];exact hn.ne')
  refine hs.congr_deriv ?_
  rw[sqrt_sq hn.le];field_simp
 have h1:b5 (fun y:BB => ‖y‖⁻¹)
   ((-(2*‖x‖ ^ 3)⁻¹)•((2*x 0)•(b8 0:BB →L[ℝ] ℝ) +(2*x 1)•(b8 1:BB →L[ℝ] ℝ) +
    (2*x 2)•(b8 2:BB →L[ℝ] ℝ))) x:=by
  have heq:(fun y:BB => ‖y‖⁻¹)=(fun r=>(sqrt r)⁻¹)∘(fun y:BB => ‖y‖ ^ 2) :=
   funext fun y=>by simp[sqrt_sq (norm_nonneg y)]
  rw[heq];simpa using h0.comp_hasFDerivAt x h4
 have h3:=h1.mul (h2 j);change b5 (m8 j) _ x at h3;unfold Ag;rw[h3.fderiv]
 have ha:∀ k:Fin 3,(b8 k:BB →L[ℝ] ℝ) (b9 i 1) =
   if i=k then 1 else 0:=fun k=>by fin_cases i <;> fin_cases k <;> simp
 simp only[add_apply,smul_apply,ha,smul_eq_mul];have hb:(2*x 0)*(if i=0 then (1:ℝ) else 0) +
   (2*x 1)*(if i=1 then 1 else 0)+(2*x 2)*(if i=2 then 1 else 0)=2*x i:=by
  fin_cases i <;> simp
 rw[hb];field_simp;ring
lemma r4 {a:Fin 3}{f g:BB → ℝ}{x:BB}(h:f =ᶠ[𝓝 x] g) :
  BD a f x=BD a g x:=by
 fin_cases a <;> simp[BD,Ag,h.fderiv_eq]
lemma r1 (a:Fin 3){h:ℝ → ℝ}{h':ℝ}{x:BB}(hx:x≠0)
  (hh:b4 h h' I1 (m8 2 x)) :
  BD a (fun y=>h (m8 2 y)) x=h'*BD a (m8 2) x:=by
 have h1:b5 (m8 2) (fderiv ℝ (m8 2) x) x :=((r7 2 hx).differentiableAt (by simp)).hasFDerivAt
 have h0:b5 (h∘m8 2)
   ((ContinuousLinearMap.smulRight (1:ℝ →L[ℝ] ℝ) h').comp (fderiv ℝ (m8 2) x)) x :=
  hasFDerivWithinAt_univ.mp
   (hh.hasFDerivWithinAt.comp x h1.hasFDerivWithinAt fun y _=>o6 2 y)
 have h2:∀ i:Fin 3,Ag (fun y=>h (m8 2 y)) i x=h'*Ag (m8 2) i x:=by
  intro i;unfold Ag;change fderiv ℝ (h∘m8 2) x _=_;rw[h0.fderiv];simp[mul_comm]
 fin_cases a <;> simp only[BD,h2] <;> ring
lemma D1 (a:Fin 3){f g:BB → ℝ}{x:BB}
  (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) :
  BD a (fun y=>f y*g y) x=BD a f x*g x+f x*BD a g x:=by
 have h0:∀ i:Fin 3,Ag (fun y=>f y*g y) i x =f x*Ag g i x+g x*Ag f i x:=fun i=>by
  unfold Ag;rw[fderiv_fun_mul hf hg];simp
 fin_cases a <;> simp only[BD,h0] <;> ring
lemma z6 {g:ℝ → ℝ}(hg:a9 g I1){u:BB}(hu : ‖u‖ = 1) :
  Ak (fun x=>u2 x*g (m8 2 x)) u=y5 g (u 2):=by
 let F:BB → ℝ:=fun x=>u2 x*g (m8 2 x);let g1:=derivWithin g I1;let g2:=derivWithin g1 I1
 have hh:=p4 hg;let A:Set BB:={x | 3/4 < ‖x‖};have he:IsOpen A:=isOpen_lt e9 continuous_norm
 have h4:u ∈ A:=by show(3/4:ℝ) < ‖u‖;linarith
 have h3:∀ x ∈ A,x≠0:=fun x hx h0=>by
  have hl:(3/4:ℝ) < ‖x‖:=hx;rw[h0,norm_zero] at hl;linarith
 have ha:∀ x ∈ A,F =ᶠ[𝓝 x] fun y=>g (m8 2 y):=fun x hx =>
  g3 (he.mem_nhds hx) fun y hy=>by simp[F,x5 hy]
 have hb:∀ x:BB,x≠0 → BD 0 (m8 2) x=m8 1 x:=fun x hx=>by
  simp only[BD,p9 2 _ hx,m8];simp;ring
 have hc:∀ x:BB,x≠0 → BD 1 (m8 2) x = -m8 0 x:=fun x hx=>by
  simp only[BD,p9 2 _ hx,m8];simp;ring
 have hi:∀ x:BB,x≠0 → BD 2 (m8 2) x=0:=fun x hx=>by
  simp only[BD,p9 2 _ hx];simp;ring
 have hj:BD 0 (m8 1) u = -u 2:=by
  simp only[BD,p9 1 _ (h3 u h4),hu,inv_one,one_pow];simp;ring
 have hk:BD 1 (fun y => -m8 0 y) u = -u 2:=by
  have hm:∀ i:Fin 3,Ag (fun y => -m8 0 y) i u = -Ag (m8 0) i u:=by
   intro i;unfold Ag;rw[fderiv_fun_neg,neg_apply]
  simp only[BD,hm,p9 0 _ (h3 u h4),hu,inv_one,one_pow];simp;ring
 have hf:∀ j:Fin 3,m8 j u=u j:=fun j=>by simp[m8,hu]
 have hd:DifferentiableAt ℝ (fun y=>g1 (m8 2 y)) u :=
  (hasFDerivWithinAt_univ.mp ((x0 hh (o6 2 u)).hasFDerivWithinAt.comp u
   ((r7 2 (h3 u h4)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
   fun y _=>o6 2 y)).differentiableAt
 have h0:BD 0 (BD 0 F) u=u 1^2*g2 (u 2)-u 2*g1 (u 2):=by
  have hev:BD 0 F =ᶠ[𝓝 u] fun x=>g1 (m8 2 x)*m8 1 x :=g3 (he.mem_nhds h4) fun x hx =>
    (r4 (ha x hx)).trans
     ((r1 0 (h3 x hx) (x0 hg (o6 2 x))).trans (by rw[hb x (h3 x hx)]))
  rw[r4 hev,D1 0 hd ((r7 1 (h3 u h4)).differentiableAt (by simp)),
   r1 0 (h3 u h4) (x0 hh (o6 2 u)),hb u (h3 u h4),hj,
   hf 1,hf 2];ring
 have h1:BD 1 (BD 1 F) u=u 0^2*g2 (u 2)-u 2*g1 (u 2):=by
  have hev:BD 1 F =ᶠ[𝓝 u] fun x=>g1 (m8 2 x)*(-m8 0 x) :=g3 (he.mem_nhds h4) fun x hx =>
    (r4 (ha x hx)).trans
     ((r1 1 (h3 x hx) (x0 hg (o6 2 x))).trans (by rw[hc x (h3 x hx)]))
  rw[r4 hev,D1 1 (g:=fun x => -m8 0 x) hd ((r7 0 (h3 u h4)).differentiableAt (by simp)).neg,
   r1 1 (h3 u h4) (x0 hh (o6 2 u)),hc u (h3 u h4),hk,
   hf 0,hf 2];ring
 have h2:BD 2 (BD 2 F) u=0:=by
  have hev:BD 2 F =ᶠ[𝓝 u] fun _=>(0:ℝ) :=g3 (he.mem_nhds h4) fun x hx =>(r4 (ha x hx)).trans
     ((r1 2 (h3 x hx) (x0 hg (o6 2 x))).trans (by rw[hi x (h3 x hx),mul_zero]))
  rw[r4 hev];simp[BD,Ag]
 have hn:u 0^2+u 1^2+u 2^2=1:=by rw [← s4,hu,one_pow]
 unfold Ak y5;change BD 0 (BD 0 F) u+BD 1 (BD 1 F) u+BD 2 (BD 2 F) u =
  (1-u 2^2)*g2 (u 2)-2*u 2*g1 (u 2)
 rw[h0,h1,h2];have:u 0^2+u 1^2=1-u 2^2:=by linarith
 linear_combination g2 (u 2)*this
def p7 (k:ℕ) (g:ℝ → ℝ):ℝ :=m3 (fun z=>(1-z^2)^k*a0 k g z^2)
def m9 (K:ℕ) (g:ℝ → ℝ):ℝ:=∑ k ∈ c4 (K+1),p7 k g
lemma q7 (k:ℕ) (g:ℝ → ℝ):0≤ p7 k g :=n8 fun _ hz=>h9 (i1 (n0 hz) k) (h8 _)
lemma o0 (K:ℕ) (g:ℝ → ℝ):0≤ m9 K g :=j8 fun k _=>q7 k g
lemma r3 {K₁ K₂:ℕ}(h:K₁≤ K₂) (g:ℝ → ℝ):m9 K₁ g≤ m9 K₂ g :=
 Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
  fun k _ _=>q7 k g
lemma p2 {k K:ℕ}(h:k≤ K) (g:ℝ → ℝ):p7 k g≤ m9 K g :=
 k1 (fun m _=>q7 m g) (Finset.mem_range.mpr (by omega))
lemma F1 {k p K:ℕ}(hp:k≤ p) (hK:k≤ K){g:ℝ → ℝ}
  (hg:a8 g) :
  m3 (fun z=>(1-z^2)^p*a0 k g z^2)≤ m9 K g:=by
 refine(n4 (((e5.sub (e6.pow 2)).pow p).mul ((m4 k hg).pow 2)
   |>.continuous.continuousOn)
  (((e5.sub (e6.pow 2)).pow k).mul ((m4 k hg).pow 2)
   |>.continuous.continuousOn)
  fun z hz=>f6 (t2 hp hz) (h8 _)).trans
  (p2 hK g)
lemma D5 (r:ℕ){h:ℝ → ℝ}(hh:a8 h) :
  m3 (fun z=>(1-z^2)^r*h z^2) ≤3*m3 (fun z=>(1-z^2)^(r+1)*h z^2) +
   m3 (fun z=>(1-z^2)^(r+2)*deriv h z^2):=by
 let R:ℝ:=(r:ℝ)+1;have hR:1≤ R:=by simp[R]
 have h4:0< R:=by linarith
 let F:ℝ → ℝ:=fun z=>z*(1-z^2)^(r+1)*h z^2;let c0:ℕ → b0 (fun z=>(1-z^2)^r*h z^2) I1:=fun _ =>
  (((e5.sub (e6.pow 2)).pow r).mul (hh.pow 2)).continuous.continuousOn
 have h1:=c0 0;have ha:b0 (fun z=>(1-z^2)^(r+1)*h z^2) I1 :=
  (((e5.sub (e6.pow 2)).pow (r+1)).mul (hh.pow 2)).continuous.continuousOn
 have hb:b0 (fun z=>2*z*(1-z^2)^(r+1)*h z*deriv h z) I1 :=(((((e5.mul e6).mul
   ((e5.sub (e6.pow 2)).pow (r+1))).mul hh).mul
   (o3 hh))).continuous.continuousOn
 have he:b0 (fun z=>(1-z^2)^(r+2)*deriv h z^2) I1 :=(((e5.sub (e6.pow 2)).pow (r+2)).mul
   ((o3 hh).pow 2)).continuous.continuousOn
 let F':ℝ → ℝ:=fun z=>(2*R+1)*((1-z^2)^(r+1)*h z^2) -
  (2*R)*((1-z^2)^r*h z^2)+2*z*(1-z^2)^(r+1)*h z*deriv h z
 have hd:∀ z ∈ I1,b3 F (F' z) z:=fun z _=>by
  have hf:b3 (fun s=>h s^2) (2*h z*deriv h z) z :=
   ((hh.differentiable (by simp) z).hasDerivAt.pow 2).congr_deriv (by ring)
  refine(((l9 z).mul (w3 r z)).mul hf).congr_deriv ?_
  simp only[F',R,Pi.mul_apply,id_eq];ring
 have h0:m3 F'=0:=by
  rw[w9 hd (((e3.mul ha).sub (e3.mul h1)).add hb)];simp[F,zero_pow (Nat.succ_ne_zero r)]
 simp only[F'] at h0;rw[n5 (by exact(e3.mul ha).sub (e3.mul h1)) hb,
  q6 (by exact e3.mul ha) (by exact e3.mul h1),
  m5,m5] at h0
 have ho:m3 (fun z=>2*z*(1-z^2)^(r+1)*h z*deriv h z) ≤ R*m3 (fun z=>(1-z^2)^r*h z^2) +
   R⁻¹*m3 (fun z=>(1-z^2)^(r+2)*deriv h z^2):=by
  rw [← m5,← m5,← n5 (by exact e3.mul h1)
   (by exact e3.mul he)]
  refine n4 hb ((e3.mul h1).add (e3.mul he))
   fun z hz => ?_
  have hg:=n0 hz;have hi:0≤(1-z^2)^r:=i1 hg r
  have hq:0≤ R*(R*h z^2+R⁻¹*(1-z^2)^2*deriv h z^2 - 2*z*(1-z^2)*h z*deriv h z):=by
   have hj:R*(R*h z^2+R⁻¹*(1-z^2)^2*deriv h z^2 - 2*z*(1-z^2)*h z*deriv h z) =
     (R*h z-z*(1-z^2)*deriv h z)^2 +
     (1-z^2)*((1-z^2)*deriv h z)^2:=by
    have hk:R*R⁻¹=1:=mul_inv_cancel₀ h4.ne';linear_combination (1-z^2)^2*deriv h z^2*hk
   rw[hj];nlinarith[h8 (R*h z-z*(1-z^2)*deriv h z),h8 ((1-z^2)*deriv h z)]
  have hq':0≤ R*h z^2+R⁻¹*(1-z^2)^2*deriv h z^2 -
    2*z*(1-z^2)*h z*deriv h z :=
   nonneg_of_mul_nonneg_right hq h4
  have hm:=h9 hi hq'
  have hl:(1-z^2)^r*(R*h z^2+R⁻¹*(1-z^2)^2*deriv h z^2 - 2*z*(1-z^2)*h z*deriv h z) =
    R*((1-z^2)^r*h z^2)+R⁻¹*((1-z^2)^(r+2)*deriv h z^2) -
    2*z*(1-z^2)^(r+1)*h z*deriv h z:=by ring
  linarith
 have hp:R*m3 (fun z=>(1-z^2)^r*h z^2) ≤(2*R+1)*m3 (fun z=>(1-z^2)^(r+1)*h z^2) +
   R⁻¹*m3 (fun z=>(1-z^2)^(r+2)*deriv h z^2):=by linarith
 have hn:0≤ m3 (fun z=>(1-z^2)^(r+1)*h z^2) :=n8 fun z hz=>h9 (i1 (n0 hz) _) (h8 _)
 have hc:0≤ m3 (fun z=>(1-z^2)^(r+2)*deriv h z^2) :=n8 fun z hz=>h9 (i1 (n0 hz) _) (h8 _)
 have h3:R⁻¹≤ R:=by
  have:R⁻¹≤1:=inv_le_one_of_one_le₀ hR;linarith
 have h2:R*m3 (fun z=>(1-z^2)^r*h z^2) ≤ R*(3*m3 (fun z=>(1-z^2)^(r+1)*h z^2) +
    m3 (fun z=>(1-z^2)^(r+2)*deriv h z^2)):=by
  nlinarith[f6 h3 hc]
 exact le_of_mul_le_mul_left h2 h4
lemma x6 (s:ℕ):∀ (r:ℕ){g:ℝ → ℝ},a8 g → m3 (fun z=>(1-z^2)^r*a0 (r+s) g z^2) ≤
   (4:ℝ)^s*m9 (r+2*s) g:=by
 induction s with
 | zero=>intro r g _;simpa[p7] using p2 (k:=r) (K:=r) le_rfl g
 | succ s ih =>
  intro r g hg;have hs:=D5 r (m4 (r+(s+1)) hg);rw [← a1] at hs
  have h1:m3 (fun z=>(1-z^2)^(r+1)*a0 (r+(s+1)) g z^2) ≤(4:ℝ)^s*m9 (r+2*(s+1)) g:=by
   rw[show r+(s+1)=(r+1)+s by omega]
   exact(ih (r+1) hg).trans (f5 (r3 (by omega) g) (by positivity))
  have h2:m3 (fun z=>(1-z^2)^(r+2)*a0 (r+(s+1)+1) g z^2) ≤(4:ℝ)^s*m9 (r+2*(s+1)) g:=by
   rw[show r+(s+1)+1=(r+2)+s by omega]
   simpa[show r+2+2*s=r+2*(s+1) by omega] using ih (r+2) hg
  rw[show(4:ℝ)^(s+1)=4*(4:ℝ)^s by rw[pow_succ];ring];linarith
lemma E9 {h:ℝ → ℝ}(hh:a8 h){z:ℝ}(hz:z ∈ I1) :
  h z^2≤ m3 (fun s=>h s^2)+4*m3 (fun s=>deriv h s^2):=by
 have ha:b0 (fun s => |deriv h s|) I1:=(o3 hh).continuous.abs.continuousOn
 have h0:∀ p q:ℝ,p ∈ I1 → q ∈ I1 → p≤ q →
   |h q-h p| ≤ m3 (fun s => |deriv h s|):=fun p q hp hq hpq=>by
  have h3:h q-h p = ∫ s in p..q,deriv h s :=(l7
    (fun s _=>(hh.differentiable (by simp) s).hasDerivAt)
    ((o3 hh).continuous.intervalIntegrable p q)).symm
  rw[h3];have h1:|∫ s in p..q,deriv h s| ≤ ∫ s in p..q,|deriv h s|:=by
   refine abs_le.mpr ⟨?_,l3 hpq ((o3 hh).continuous.intervalIntegrable p q)
    ((o3 hh).continuous.abs.intervalIntegrable p q) fun s _=>i7 _⟩
   have hm:=l3 (μ:=volume) (f:=fun s => -|deriv h s|) hpq
    ((o3 hh).continuous.abs.neg.intervalIntegrable p q)
    ((o3 hh).continuous.intervalIntegrable p q) fun s _=>neg_abs_le _
   rw[l4] at hm;linarith
  exact h1.trans (r9 ha (fun _ _=>i2 _) hp hq)
 have h2:∀ w ∈ I1,|h z-h w| ≤ m3 (fun s => |deriv h s|):=fun w hw=>by
  rcases le_total w z with hwz | hzw
  · exact h0 w z hw hz hwz
  · rw[abs_sub_comm];exact h0 z w hz hw hzw
 have hd:m3 (fun s => |deriv h s|)^2≤2*m3 (fun s=>deriv h s^2):=by
  have h1:=D9 (f:=fun _=>(1:ℝ)) (g:=fun s => |deriv h s|) e3 ha
  simp only[one_mul,one_pow,n3,mul_one,sq_abs] at h1
  have hb:0≤ m3 (fun s => |deriv h s|):=n8 fun _ _=>i2 _
  calc m3 (fun s => |deriv h s|)^2
         ≤ (sqrt 2*sqrt (m3 (fun s=>deriv h s^2)))^2 :=f8 hb h1 2
    _=2*m3 (fun s=>deriv h s^2):=by
          rw[mul_pow,d8 (by norm_num),
           d8 (n8 fun _ _=>h8 _)]
 have hc:∀ w ∈ I1,h z^2≤2*h w^2+4*m3 (fun s=>deriv h s^2):=fun w hw=>by
  have h1:(h z-h w)^2≤ m3 (fun s => |deriv h s|)^2:=by
   rw [← sq_abs (h z-h w)];exact f8 (i2 _) (h2 w hw) 2
  nlinarith[h8 (h w-(h z-h w))]
 have h4:=n4 (f:=fun _=>h z^2)
  (g:=fun w=>2*h w^2+4*m3 (fun s=>deriv h s^2)) e3
  ((e3.mul (hh.pow 2).continuous.continuousOn).add e3) hc
 rw[n3,n5 (by exact e3.mul (hh.pow 2).continuous.continuousOn)
  e3,m5,n3] at h4
 linarith
lemma x7 (m:ℕ){g:ℝ → ℝ}(hg:a8 g){z:ℝ}(hz:z ∈ I1) :
  |a0 m g z| ≤ 5*(2:ℝ)^m*sqrt (m9 (2*m+2) g):=by
 have hs:=E9 (m4 m hg) hz;rw [← a1] at hs;have h1:m3 (fun s=>a0 m g s^2)≤(4:ℝ)^m*m9 (2*m+2) g:=by
  have:=x6 m 0 hg;simp only[pow_zero,one_mul,zero_add] at this
  exact this.trans (f5 (r3 (by omega) g) (by positivity))
 have h2:m3 (fun s=>a0 (m+1) g s^2) ≤(4:ℝ)^(m+1)*m9 (2*m+2) g:=by
  have:=x6 (m+1) 0 hg
  simpa[Nat.zero_add,pow_zero,one_mul,Nat.mul_add] using this
 have h4:(4:ℝ)^m=((2:ℝ)^m)^2:=by rw [← pow_mul,mul_comm,pow_mul];norm_num
 have h0:a0 m g z^2 ≤(5*(2:ℝ)^m*sqrt (m9 (2*m+2) g))^2:=by
  rw[mul_pow,d8 (o0 _ g),mul_pow];have h3:(4:ℝ)^(m+1)=4*(4:ℝ)^m:=by rw[pow_succ];ring
  rw[h3] at h2;rw[h4] at h1 h2;nlinarith[o0 (2*m+2) g]
 rw [← sqrt_sq_eq_abs];exact(d9 h0).trans_eq (sqrt_sq (by positivity))
lemma E4 (r:ℕ){h:ℝ → ℝ}(hh:a8 h){z:ℝ}(hz:z ∈ I1) :
  (1-z^2)^(r+1)*h z^2 ≤(2*((r:ℝ)+1)+1)*m3 (fun s=>(1-s^2)^r*h s^2) +
   m3 (fun s=>(1-s^2)^(r+2)*deriv h s^2):=by
 let B:ℝ:=(r:ℝ)+1;let F:ℝ → ℝ:=fun s=>(1-s^2)^(r+1)*h s^2
 let F':ℝ → ℝ:=fun s => -2*B*s*(1-s^2)^r*h s^2 +2*(1-s^2)^(r+1)*h s*deriv h s
 let G:ℝ → ℝ:=fun s=>(2*B+1)*((1-s^2)^r*h s^2) +(1-s^2)^(r+2)*deriv h s^2
 have hd:∀ s:ℝ,b3 F (F' s) s:=fun s=>by
  have hb:b3 (fun t=>h t^2) (2*h s*deriv h s) s :=
   ((hh.differentiable (by simp) s).hasDerivAt.pow 2).congr_deriv (by ring)
  exact((w3 r s).mul hb).congr_deriv (by simp only[F',B];ring)
 have h0:Continuous F':=by
  have:=hh.continuous;have:=(o3 hh).continuous;simp only[F'];fun_prop
 have hA:b0 (fun s=>(1-s^2)^r*h s^2) I1 :=
  (((e5.sub (e6.pow 2)).pow r).mul (hh.pow 2)).continuous.continuousOn
 have hD:b0 (fun s=>(1-s^2)^(r+2)*deriv h s^2) I1 :=(((e5.sub (e6.pow 2)).pow (r+2)).mul
   ((o3 hh).pow 2)).continuous.continuousOn
 have h4:b0 G I1:=(e3.mul hA).add hD;have h3:F z = ∫ s in (-1)..z,F' s:=by
  have:=l7 (fun s _=>hd s)
   (h0.intervalIntegrable (-1) z)
  have hf:F (-1)=0:=by simp[F,zero_pow (Nat.succ_ne_zero r)]
  linarith
 have hc:∀ s ∈ I1,F' s≤ G s:=fun s hs=>by
  have ha:0≤(1-s^2)^r:=i1 (n0 hs) r;have hg:0≤ B:=by positivity
  have h1 : -2*B*s*(1-s^2)^r*h s^2≤2*B*((1-s^2)^r*h s^2):=by
   have : 0≤2*B*(1+s)*((1-s^2)^r*h s^2) :=h9 (h9 (by positivity) (by linarith[hs.1]))
     (h9 ha (h8 _))
   linarith
  have h2:2*(1-s^2)^(r+1)*h s*deriv h s ≤(1-s^2)^r*h s^2+(1-s^2)^(r+2)*deriv h s^2:=by
   have : 0≤(1-s^2)^r*(h s-(1-s^2)*deriv h s)^2 :=h9 ha (h8 _)
   linarith[show(1-s^2)^r*(h s-(1-s^2)*deriv h s)^2 =(1-s^2)^r*h s^2+(1-s^2)^(r+2)*deriv h s^2 -
    2*(1-s^2)^(r+1)*h s*deriv h s by ring]
  simp only[F',G];linarith
 have he:∀ s ∈ I1,0≤ G s:=fun s hs =>i0 (h9 (by positivity) (h9 (i1 (n0 hs) r) (h8 _)))
   (h9 (i1 (n0 hs) _) (h8 _))
 calc F z = ∫ s in (-1)..z,F' s:=h3
   _ ≤ ∫ s in (-1)..z,G s:=l3 hz.1
         (h0.intervalIntegrable (-1) z)
         ((h4.mono (Icc_subset_Icc le_rfl hz.2)).intervalIntegrable_of_Icc hz.1)
         fun s hs=>hc s ⟨hs.1,hs.2.trans hz.2⟩
   _≤ m3 G:=r9 h4 he ⟨le_rfl,by norm_num⟩ hz
   _=(2*B+1)*m3 (fun s=>(1-s^2)^r*h s^2) +m3 (fun s=>(1-s^2)^(r+2)*deriv h s^2):=by
         simp only[G];rw[n5 (by exact e3.mul hA) hD,m5]
lemma E8 {d:ℕ}(hd:1≤ d){g:ℝ → ℝ}(hg:a8 g)
  {z:ℝ}(hz:z ∈ I1) :
  (1-z^2)^d*a0 d g z^2≤13*(d:ℝ)*m9 (d+1) g:=by
 obtain ⟨r,rfl⟩ : ∃ r,d=r+1:=⟨d-1,by omega⟩
 have hf:=E4 r (m4 (r+1) hg) hz;rw [← a1] at hf
 have h1:m3 (fun s=>(1-s^2)^r*a0 (r+1) g s^2) ≤4*m9 (r+2) g:=by simpa using x6 1 r hg
 have h2:m3 (fun s=>(1-s^2)^(r+2)*a0 (r+2) g s^2) ≤ m9 (r+2) g:=p2 le_rfl g;have hR:0≤(r:ℝ):=j5 r
 have hE:0≤ m9 (r+2) g:=o0 _ g;push_cast;nlinarith
lemma B4 {d:ℕ}(hd:1≤ d){g:ℝ → ℝ}(hg:a8 g)
  {z:ℝ}(hz:z ∈ I1) :
  (1-z^2)^(d-1)*a0 d g z^2 ≤100*(d:ℝ)*m9 (max 4 (d+2)) g:=by
 rcases eq_or_lt_of_le hd with rfl | hd2
 · have hu:=x7 1 hg hz
   have h0:a0 1 g z^2≤(10*sqrt (m9 4 g))^2:=by
    rw [← sq_abs];exact f8 (i2 _) (by linarith) 2
   rw[mul_pow,d8 (o0 4 g)] at h0
   simp only[Nat.sub_self,pow_zero,one_mul,Nat.cast_one,mul_one,show max 4 (1+2)=4 by omega]
   linarith
 · obtain ⟨r,rfl⟩ : ∃ r,d=r+2:=⟨d-2,by omega⟩
   have hf:=E4 r (m4 (r+2) hg) hz;rw [← a1] at hf
   have h1:m3 (fun s=>(1-s^2)^r*a0 (r+2) g s^2) ≤16*m9 (r+4) g:=by
    have:=x6 2 r hg;norm_num at this;exact this
   have h2:m3 (fun s=>(1-s^2)^(r+2)*a0 (r+3) g s^2) ≤4*m9 (r+4) g:=by
    have:=x6 1 (r+2) hg;norm_num at this
    simpa[show r+2+1=r+3 by omega,show r+2+2=r+4 by omega] using this
   have hR:0≤(r:ℝ):=j5 r;have hE:0≤ m9 (r+4) g:=o0 _ g
   have h3:(1-z^2)^(r+1)*a0 (r+2) g z^2 ≤100*((r:ℝ)+2)*m9 (r+4) g:=by nlinarith
   have hm:max 4 (r+2+2)=r+4:=max_eq_right (by omega)
   simpa[hm,Nat.cast_add] using h3
def m7 (N:ℕ):Submodule ℝ (ℝ → ℝ) :=c7 {f:ℝ → ℝ | ∃ d≤ N,f=fun z=>z^d}
lemma n6 {d N:ℕ}(hd:d≤ N):(fun z:ℝ => z^d) ∈ m7 N :=k6 ⟨d,hd,rfl⟩
lemma x2 {M N:ℕ}(h:M≤ N):m7 M≤ m7 N :=Submodule.span_mono fun _ ⟨d,hd,he⟩=>⟨d,hd.trans h,he⟩
lemma n7 {N:ℕ}{p:ℝ → ℝ}(hp:p ∈ m7 N):a8 p :=
 Submodule.span_induction (fun _ h=>by rcases h with⟨d,_,rfl⟩;exact e6.pow d)
  e5 (fun _ _ _ _ h1 h2=>h1.add h2) (fun _ _ _ h1=>e5.mul h1) hp
lemma t6 {M N:ℕ}{p q:ℝ → ℝ}(hp:p ∈ m7 M) (hq:q ∈ m7 N) :
  (fun z=>p z*q z) ∈ m7 (M+N):=by
 refine Submodule.span_induction (p:=fun p _=>(fun z=>p z*q z) ∈ m7 (M+N))
  (fun _ h => ?_) (by convert (m7 (M+N)).zero_mem using 1;ext;simp)
  (fun f1 f2 _ _ h1 h2=>by convert (m7 (M+N)).add_mem h1 h2 using 1;ext;simp[add_mul])
  (fun c f _ h1=>by convert (m7 (M+N)).smul_mem c h1 using 1;ext;simp[mul_assoc]) hp
 rcases h with⟨d,h0,rfl⟩
 refine Submodule.span_induction (p:=fun q _=>(fun z=>z^d*q z) ∈ m7 (M+N))
  (fun _ h2=>by rcases h2 with⟨e,h3,rfl⟩;simp_rw [← pow_add];exact n6 (by omega))
  (by convert (m7 (M+N)).zero_mem using 1;ext;simp)
  (fun g1 g2 _ _ h1 h2=>by convert (m7 (M+N)).add_mem h1 h2 using 1;ext;simp[mul_add])
  (fun c g _ h1=>by
   convert (m7 (M+N)).smul_mem c h1 using 1;ext;simp[smul_eq_mul];ring) hq
lemma s1 (k:ℕ):(fun z:ℝ => (1-z^2)^k) ∈ m7 (2*k):=by
 induction k with
 | zero=>simpa using n6 (d:=0) (N:=0) le_rfl
 | succ k ih =>
  have h1:(fun z:ℝ => 1-z^2) ∈ m7 2 :=(m7 2).sub_mem (by simpa using n6 (d:=0) (N:=2) (by omega))
    (n6 (d:=2) le_rfl)
  simpa[pow_succ,show 2*k+2=2*(k+1) by omega] using t6 ih h1
lemma z7 (N:ℕ){p:ℝ → ℝ}(hp:p ∈ m7 N) :
  deriv p ∈ m7 (N-1):=by
 refine(Submodule.span_induction (p:=fun p _=>a8 p∧deriv p ∈ m7 (N-1))
  (fun _ h => ?_) ⟨e5,by convert (m7 (N-1)).zero_mem;ext;simp⟩
  (fun f1 f2 _ _ h1 h2=>⟨h1.1.add h2.1,by
   have:deriv (f1+f2)=deriv f1+deriv f2:=funext fun z =>
    deriv_add (h1.1.differentiable (by simp) z) (h2.1.differentiable (by simp) z)
   rw[this];exact(m7 (N-1)).add_mem h1.2 h2.2⟩)
  (fun c f _ h1=>⟨e5.mul h1.1,by
   have:deriv (c•f)=c•deriv f:=funext fun z =>deriv_const_mul c (h1.1.differentiable (by simp) z)
   rw[this];exact(m7 (N-1)).smul_mem c h1.2⟩) hp).2
 rcases h with⟨d,h0,rfl⟩;refine⟨e6.pow d,?_⟩
 cases d with
 | zero=>convert (m7 (N-1)).zero_mem;ext;simp
 | succ m =>
  have:deriv (fun z:ℝ => z^(m+1))=((m+1:ℕ):ℝ)•fun z:ℝ => z^m:=by
   ext z;simp[smul_eq_mul]
  rw[this];exact(m7 (N-1)).smul_mem _ (n6 (by omega))
lemma C8 {p:ℝ → ℝ}(hp:p ∈ m7 0):deriv p=0 :=
 (Submodule.span_induction (p:=fun p _=>a8 p∧deriv p=0) (fun _ h=>by
   rcases h with⟨d,hd,rfl⟩;have:d=0:=by omega
   subst this;exact⟨e5,by ext z;simp⟩)
  ⟨e5,by ext z;simp⟩
  (fun f1 f2 _ _ h1 h2=>⟨h1.1.add h2.1,funext fun z=>by
   have ha:=deriv_add (h1.1.differentiable (by simp) z) (h2.1.differentiable (by simp) z)
   change deriv (f1+f2) z=0;rw[ha,h1.2,h2.2];simp⟩)
  (fun c f _ h1=>⟨e5.mul h1.1,funext fun z=>by
   have hc:=deriv_const_mul c (h1.1.differentiable (by simp) z)
   change deriv (fun s=>c*f s) z=0;rw[hc,h1.2];simp⟩) hp).2
lemma r5 (j:ℕ):∀ {N:ℕ}{p:ℝ → ℝ},p ∈ m7 N → a0 j p ∈ m7 (N-j):=by
 induction j with
 | zero=>intro N p hp;simpa using hp
 | succ j ih =>
  intro N p hp;rw[a1,show N-(j+1)=(N-j)-1 by omega]
  exact z7 (N-j) (ih hp)
lemma q5 {N k:ℕ}(hk:N< k){p:ℝ → ℝ}(hp:p ∈ m7 N) :
  a0 k p=0:=by
 obtain ⟨r,rfl⟩ : ∃ r,k=N+1+r:=⟨k-(N+1),by omega⟩
 clear hk;induction r with
 | zero=>exact(a1 ..).trans (C8 (by simpa using r5 N hp))
 | succ r ih =>
  rw[show N+1+(r+1)=(N+1+r)+1 by omega,a1,ih]
  exact funext fun z=>deriv_const z (0:ℝ)
lemma B8 (k N:ℕ){w:ℝ → ℝ}(hw:w ∈ m7 N) :
  a0 k (fun s=>(1-s^2)^k*a0 k w s) ∈ m7 N:=by
 by_cases hk:k≤ N
 · have h1:=t6 (s1 k) (r5 k hw)
   rw[show 2*k+(N-k)=N+k by omega] at h1
   simpa[show N+k-k=N by omega] using r5 k h1
 · have:(fun s=>(1-s^2)^k*a0 k w s)=0:=by
    ext s;simp[q5 (show N< k by omega) hw]
   rw[this,q5 (N:=0) (by omega) (m7 0).zero_mem];exact(m7 N).zero_mem
lemma B2 (k:ℕ):∀ j≤ k,∀ {p:ℝ → ℝ},a8 p → ∃ q:ℝ → ℝ,a8 q ∧
   a0 j (fun z=>(1-z^2)^k*p z)=fun z=>(1-z^2)^(k-j)*q z:=by
 intro j;induction j with
 | zero=>exact fun _ p hp=>⟨p,hp,by simp⟩
 | succ j ih =>
  intro hj p hp;obtain ⟨q,hq,h1⟩:=ih (by omega) hp
  refine⟨fun z=>(1-z^2)*deriv q z-2*(((k-(j+1):ℕ):ℝ)+1)*z*q z,((e5.sub (e6.pow 2)).mul (o3 hq)).sub
    ((e5.mul e6).mul hq),?_⟩
  rw[a1,h1,show k-j=k-(j+1)+1 by omega];ext z
  have h0:b3 (fun s=>(1-s^2)^(k-(j+1)+1)*q s) _ z :=
   (w3 (k-(j+1)) z).mul (hq.differentiable (by simp) z).hasDerivAt
  rw[h0.deriv];ring
lemma z0 (k:ℕ){p h:ℝ → ℝ}(hp:a8 p) (hh:a8 h) :
  m3 (fun z=>(1-z^2)^k*p z*a0 k h z) =(-1:ℝ)^k*m3 (fun z=>a0 k (fun s=>(1-s^2)^k*p s) z*h z):=by
 let G:ℝ → ℝ:=fun s=>(1-s^2)^k*p s;have hG:a8 G:=(w4 k).mul hp
 have step:∀ j≤ k,m3 (fun z=>a0 (k-j) G z*a0 j h z) =(-1:ℝ)^j*m3 (fun z=>a0 k G z*h z):=fun j=>by
  induction j with
  | zero=>intro _;simp
  | succ j ih =>
   intro hj;let m:=k-(j+1);have c1:b0 _ I1:=((m4 (m+1) hG).mul (m4 j hh)).continuous.continuousOn
   have c2:b0 _ I1:=((m4 m hG).mul (m4 (j+1) hh)).continuous.continuousOn
   have h0:m3 (fun z=>a0 (m+1) G z*a0 j h z +a0 m G z*a0 (j+1) h z)=0:=by
    rw[w9 (fun z _=>(u7 m hG z).mul (u7 j hh z)) (c1.add c2)];obtain ⟨q,_,hq⟩:=B2 k m (by omega) hp
    simp[G,hq,zero_pow (show k-m≠0 by omega)]
   rw[n5 (by exact c1) (by exact c2)] at h0
   have h1:=ih (by omega);rw[show k-j=m+1 by omega] at h1
   change m3 (fun z=>a0 m G z*a0 (j+1) h z)=_;rw[pow_succ];linarith
 simpa[G] using step k le_rfl
lemma B3 (l:List (ℝ → ℝ)) (hl:∀ f ∈ l,b0 f I1) :
  m3 (fun z=>(l.map fun f=>f z).sum)=(l.map m3).sum:=by
 have hc:∀ s:List (ℝ → ℝ),(∀ g ∈ s,b0 g I1) → b0 (fun z=>(s.map fun g=>g z).sum) I1:=by
  intro s;induction s with
  | nil=>exact fun _=>e3
  | cons g gs ih =>
   intro h;simp only[List.map_cons,List.sum_cons]
   exact (h g k8).add (ih fun r hr=>h r (k9 _ hr))
 induction l with
 | nil=>simp[n3]
 | cons f fs ih =>
  have h0:=fun g hg=>hl g (k9 _ hg);simp only[List.map_cons,List.sum_cons]
  rw[n5 (hl f k8) (hc fs h0),ih h0]
lemma s5 {α : Type}(c:ℝ) (l:List α) (f : α → ℝ) :
  c*(l.map f).sum=(l.map fun x=>c*f x).sum:=by
 induction l with | nil=>simp | cons a as ih=>simp[mul_add,ih]
lemma u8 (m:ℕ) :
  a0 m (fun z:ℝ => z^m)=fun _=>(m.factorial:ℝ):=by
 induction m with
 | zero=>ext;simp
 | succ m ih =>
  rw[a2,show deriv (fun z:ℝ => z^(m+1)) =fun z=>((m+1:ℕ):ℝ)*z^m by ext;simp,
   u1 m _ (by exact e6.pow m),ih]
  ext;simp[Nat.factorial_succ,mul_comm]
def t1 (n:ℕ):ℝ → ℝ:=a0 n (fun s=>(1-s^2)^n)
lemma v8 (n:ℕ):t1 n ∈ m7 n:=by
 simpa[t1,show 2*n-n=n by omega] using r5 n (s1 n)
lemma w8 (n:ℕ) (z:ℝ) :
  a0 n (t1 n) z=(-1:ℝ)^n*((2*n).factorial:ℝ):=by
 have h2:∀ m,1≤ m → (fun s:ℝ => (1-s^2)^m-(-1:ℝ)^m*s^(2*m)) ∈ m7 (2*m-1):=by
  intro m hm;induction m with
  | zero=>omega
  | succ m ih =>
   cases m with
   | zero=>simpa using n6 (d:=0) (N:=1) (by omega)
   | succ k =>
    have h1:=t6 (ih (by omega)) (s1 1)
    rw[show 2*(k+1)-1+2*1=2*(k+2)-1 by omega] at h1
    convert (m7 (2*(k+2)-1)).add_mem h1
     ((m7 _).smul_mem ((-1:ℝ)^(k+1)) (n6 (d:=2*(k+1)) (by omega)))
     using 1
    ext s;simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_succ];ring
 cases n with
 | zero=>simp[t1]
 | succ m =>
  let n:=m+1;have h0:=congr_fun (q5 (k:=2*n) (by omega) (h2 n (by omega))) z
  have h3:a8 (fun s:ℝ => s^(2*n)):=e6.pow (2*n);rw[u9 (2*n) (w4 n) (by exact e5.mul h3),
   u1 (2*n) _ h3,u8 (2*n)] at h0
  have ha:a0 n (t1 n)=a0 (2*n) (fun s=>(1-s^2)^n):=by
   simp only[t1,a5,← Function.iterate_add_apply,two_mul]
  exact(congr_fun ha z).trans (j4.mp h0)
lemma A7 (n:ℕ):0< m3 (fun z=>t1 n z^2) :=lt_of_le_of_ne (n8 fun _ _=>h8 _) fun h0=>by
  have he:t1 n =ᶠ[𝓝 (0:ℝ)] fun _=>(0:ℝ) :=g3 (Icc_mem_nhds (by norm_num) (by norm_num))
    (p3 (n7 (v8 n)).continuous.continuousOn h0.symm)
  have hz:a0 n (t1 n) 0=0:=(a6 n he).trans
   (by cases n with | zero=>rfl | succ m=>exact o4 (by omega) 0 0)
  exact mul_ne_zero (pow_ne_zero n (by norm_num))
   (Nat.cast_ne_zero.mpr (j6 (2*n))) ((w8 n 0).symm.trans hz)
def n9 (n:ℕ) (z:ℝ):ℝ :=(sqrt (m3 (fun s=>t1 n s^2)))⁻¹*t1 n z
lemma x8 {n N:ℕ}(h:n≤ N):n9 n ∈ m7 N :=x2 h ((m7 n).smul_mem _ (v8 n))
lemma q3 (n:ℕ):a8 (n9 n):=n7 (x8 le_rfl)
lemma D6 (i j:ℕ) :
  m3 (fun s=>n9 i s*n9 j s)=if i=j then 1 else 0:=by
 have aux:∀ {a b:ℕ},a< b → m3 (fun z=>t1 b z*t1 a z)=0:=fun {a b} hab=>by
  have hb:=z0 b (p:=fun _=>1) e5 (n7 (v8 a))
  simp only[mul_one,q5 hab (v8 a),Pi.zero_apply,mul_zero,n3] at hb
  exact(mul_eq_zero.mp hb.symm).resolve_left (pow_ne_zero b (by norm_num))
 have he:(fun s=>n9 i s*n9 j s)=fun s =>((sqrt (m3 (fun t=>t1 i t^2)))⁻¹ *
    (sqrt (m3 (fun t=>t1 j t^2)))⁻¹)*(t1 i s*t1 j s):=by
  ext;simp only[n9];ring
 rw[he,m5];rcases lt_trichotomy i j with h1 | rfl | h2
 · rw[if_neg h1.ne,show(fun s=>t1 i s*t1 j s)=fun s=>t1 j s*t1 i s by
    ext;ring,aux h1,mul_zero]
 · simp_rw [← sq]
   rw[if_pos trivial,inv_pow,d8 (A7 i).le,inv_mul_cancel₀ (A7 i).ne']
 · rw[if_neg h2.ne',aux h2,mul_zero]
lemma A9 (N:ℕ):m7 N≤ c7 {f | ∃ i≤ N,f=n9 i}:=by
 induction N with
 | zero =>
  refine Submodule.span_le.mpr fun _ ⟨d,hd,he⟩ => ?_
  obtain rfl:d=0:=by omega
  have h0:n9 0=fun _=>(sqrt 2)⁻¹:=by ext;simp[n9,t1,n3]
  have:(fun _:ℝ => (1:ℝ))=sqrt 2•n9 0:=by ext;simp[h0]
  rw[he,show(fun z:ℝ => z^0)=fun _=>(1:ℝ) by ext;simp,this]
  exact k7 _ (sqrt 2)
   (k6 (show ∃ i≤0,n9 0=n9 i from⟨0,le_rfl,rfl⟩))
 | succ m ih =>
  have h3:c7 {f | ∃ i≤ m,f=n9 i} ≤ c7 {f | ∃ i≤ m+1,f=n9 i} :=
   Submodule.span_mono fun _ ⟨i,hi,he⟩=>⟨i,by omega,he⟩
  refine Submodule.span_le.mpr fun _ ⟨d,hd,he⟩ => ?_
  subst he;rcases lt_or_eq_of_le hd with hlt | rfl
  · exact h3 (ih (n6 (by omega)))
  · let n:=m+1
    let c:=(sqrt (m3 (fun s=>t1 n s^2)))⁻¹ *((-1:ℝ)^n*((2*n).factorial:ℝ))
    have hc:c≠0:=mul_ne_zero (inv_ne_zero (sqrt_pos.mpr (A7 n)).ne')
     (mul_ne_zero (pow_ne_zero n (by norm_num))
      (Nat.cast_ne_zero.mpr (j6 _)))
    let a:=(n.factorial:ℝ)/c;let p:ℝ → ℝ:=(fun z=>z^n)-a•n9 n
    have hp:p ∈ m7 n :=(m7 n).sub_mem (n6 le_rfl) ((m7 n).smul_mem a (x8 le_rfl))
    obtain ⟨q,hq,b,hb⟩ : ∃ q ∈ m7 m,∃ b:ℝ,p=q+b•fun z=>z^n :=
     Submodule.span_induction (fun _ ⟨e,he,hf⟩=>by
      subst hf;rcases lt_or_eq_of_le he with hl | rfl
      · exact⟨_,n6 (d:=e) (by omega),0,by simp⟩
      · exact⟨0,(m7 m).zero_mem,1,by simp⟩)
      ⟨0,(m7 m).zero_mem,0,by simp⟩
      (fun _ _ _ _ ⟨q1,h1,b1,e1⟩ ⟨q2,h2,b2,e2⟩ =>⟨q1+q2,(m7 m).add_mem h1 h2,b1+b2,by
        rw[e1,e2];ext;simp[add_mul];ring⟩)
      (fun r _ _ ⟨q1,h1,b1,e1⟩ =>⟨r•q1,(m7 m).smul_mem r h1,r*b1,by rw[e1,smul_add,mul_smul]⟩) hp
    have ha:a8 (fun z:ℝ => z^n):=e6.pow n;have h4:a0 n p 0=0:=by
     change a0 n (fun z=>z^n-a*n9 n z) 0=0;rw[u9 n ha (by exact e5.mul (q3 n)),u8 n,
      u1 n a (q3 n)]
     unfold n9;rw[u1 n _ (n7 (v8 n))];dsimp only;rw[w8 n 0]
     change (n.factorial:ℝ)-a*c=0;simp[a,div_mul_cancel₀ _ hc]
    have hg:b=0:=by
     rw[hb] at h4;change a0 n (fun z=>q z+b*z^n) 0=0 at h4
     rw[r2 n g7 (n7 hq).contDiffOn (by exact(e5.mul ha).contDiffOn) trivial,
      q5 (show m< n by omega) hq,Pi.zero_apply,zero_add,
      u1 n b ha,u8 n] at h4
     exact(mul_eq_zero.mp h4).resolve_right (Nat.cast_ne_zero.mpr (j6 n))
    rw[show(fun z:ℝ => z^n)=p+a•n9 n by simp[p]]
    exact Submodule.add_mem _ (h3 (ih (by simpa[hb,hg] using hq)))
     (k7 _ a (k6 (show ∃ i≤ n,n9 n=n9 i from⟨n,le_rfl,rfl⟩)))
def m6 (N:ℕ) (f:ℝ → ℝ) (z:ℝ):ℝ :=
 ∑ i:Fin (N+1),m3 (fun s=>n9 i.1 s*f s)*n9 i.1 z
lemma y7 (N:ℕ) (f:ℝ → ℝ):m6 N f ∈ m7 N:=by
 rw[show m6 N f = ∑ i:Fin (N+1),m3 (fun s=>n9 i.1 s*f s)•n9 i.1 by
  ext;simp[m6]]
 exact Submodule.sum_mem _ fun i _=>k7 _ _ (x8 (by omega))
lemma q8 (N:ℕ) (f:ℝ → ℝ):a8 (m6 N f) :=n7 (y7 N f)
lemma s2 (N:ℕ){p f:ℝ → ℝ}(hp:p ∈ m7 N) (hf:b0 f I1) :
  m3 (fun z=>p z*m6 N f z)=m3 (fun z=>p z*f z):=by
 have h0:b0 (m6 N f) I1:=(q8 N f).continuous.continuousOn
 refine(Submodule.span_induction (p:=fun q _=>b0 q I1 ∧
   m3 (fun z=>q z*m6 N f z)=m3 (fun z=>q z*f z))
  (fun _ h=>by
   rcases h with⟨i,hi,rfl⟩;refine⟨(q3 i).continuous.continuousOn,?_⟩
   rw[show(fun z=>n9 i z*m6 N f z)=fun z => ∑ j:Fin (N+1),
    m3 (fun s=>n9 j.1 s*f s)*(n9 i z*n9 j.1 z) by
     ext;simp only[m6,Finset.mul_sum];congr 1;ext;ring,
    v6 c6 (fun (j:Fin (N+1)) z=>m3 (fun s=>n9 j.1 s*f s) *(n9 i z*n9 j.1 z)) fun j _=>e3.mul
     ((q3 i).mul (q3 j.1)).continuous.continuousOn]
   simp_rw[m5,D6 i,mul_ite,mul_one,mul_zero]
   rw[Finset.sum_eq_single ⟨i,by omega⟩ (fun j _ hne=>if_neg fun h=>hne (Fin.ext h.symm))
    fun h=>absurd (k2 _) h,if_pos rfl])
  ⟨e3,by simp[n3]⟩
  (fun _ _ _ _ h1 h2=>⟨h1.1.add h2.1,by
   simp_rw[Pi.add_apply,add_mul];rw[n5 (by exact h1.1.mul h0) (by exact h2.1.mul h0),
    n5 (by exact h1.1.mul hf) (by exact h2.1.mul hf),h1.2,h2.2]⟩)
  (fun c _ _ h1=>⟨e3.mul h1.1,by
   simp_rw[Pi.smul_apply,smul_eq_mul,mul_assoc,m5,h1.2]⟩)
  (A9 N hp)).2
lemma y2 (N:ℕ){p f:ℝ → ℝ}(hp:p ∈ m7 N)
  (hf:b0 f I1) :
  m3 (fun z=>(m6 N f z-f z)^2)≤ m3 (fun z=>(p z-f z)^2):=by
 have h0:m6 N f-p ∈ m7 N:=(m7 N).sub_mem (y7 N f) hp
 have hq:b0 (fun z=>m6 N f z-p z) I1 :=((q8 N f).sub (n7 hp)).continuous.continuousOn
 have hr:b0 (fun z=>m6 N f z-f z) I1 :=(q8 N f).continuous.continuousOn.sub hf
 have h2:m3 (fun z=>(m6 N f z-p z)*(m6 N f z-f z))=0:=by
  have h1:(fun z=>(m6 N f z-p z)*(m6 N f z-f z))=fun z =>
    (m6 N f-p) z*m6 N f z-(m6 N f-p) z*f z:=by ext z;simp;ring
  rw[h1,q6 (by exact hq.mul (q8 N f).continuous.continuousOn) (by exact hq.mul hf),
   s2 N h0 hf,sub_self]
 have h3:(fun z=>(p z-f z)^2)=fun z=>(m6 N f z-f z)^2 +
   (m6 N f z-p z)^2-2*((m6 N f z-p z)*(m6 N f z-f z)):=by ext z;ring
 rw[h3,q6 (by exact(hr.pow 2).add (hq.pow 2))
   (by exact e3.mul (hq.mul hr)),
  n5 (by exact hr.pow 2) (by exact hq.pow 2),m5,h2]
 linarith[n8 (g:=fun z=>(m6 N f z-p z)^2) fun _ _=>h8 _]
lemma z1 {f:ℝ → ℝ}(hf:b0 f I1){ε : ℝ}(hε : 0 < ε) :
  ∃ N:ℕ,∃ p ∈ m7 N,∀ z ∈ I1,|p z-f z| < ε:=by
 obtain ⟨q,hq⟩:=exists_polynomial_near_of_continuousOn (-1) 1 f hf ε hε
 refine⟨q.natDegree,fun z=>q.eval z,?_,hq⟩
 have:(fun z=>q.eval z) = ∑ i ∈ c4 (q.natDegree+1),q.coeff i•fun z:ℝ => z^i:=by
  ext z;simp[Polynomial.eval_eq_sum_range]
 rw[this]
 exact Submodule.sum_mem _ fun i hi =>k7 _ _ (n6 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
lemma y4 {f:ℝ → ℝ}(hf:b0 f I1) :
  Tendsto (fun N=>m3 (fun z=>(m6 N f z-f z)^2)) atTop (𝓝 0):=by
 rw[Metric.tendsto_atTop];intro ε hε;let η:=sqrt (ε / 3)
 have hη : 0 < η:=sqrt_pos.mpr (by linarith)
 obtain ⟨N₀,p,hp,h1⟩:=z1 hf hη;refine⟨N₀,fun N hN => ?_⟩
 have h0:0≤ m3 (fun z=>(m6 N f z-f z)^2):=n8 fun _ _=>h8 _;rw[d4,sub_zero,i9 h0]
 calc m3 (fun z=>(m6 N f z-f z)^2)
        ≤ m3 (fun z=>(p z-f z)^2):=y2 N (x2 hN hp) hf
   _≤ m3 (fun _ => η ^ 2):=n4 (((n7 hp).continuous.continuousOn.sub hf).pow 2)
         e3 fun z hz=>by
          rw [← sq_abs (p z-f z)];exact f8 (i2 _) (h1 z hz).le 2
   _=2*(ε / 3):=by rw[n3,d8 (by linarith)]
   _ < ε:=by linarith
lemma t7 (k N:ℕ){w f:ℝ → ℝ}(hw:w ∈ m7 N) (hf:a8 f) :
  m3 (fun z=>(1-z^2)^k*a0 k w z*a0 k (m6 N f) z) =m3 (fun z=>(1-z^2)^k*a0 k w z*a0 k f z):=by
 have h3:=n7 hw;have h0:=q8 N f
 have h4:a8 (fun z:ℝ => (1-z^2)^k*a0 k w z) :=((e5.sub (e6.pow 2)).pow k).mul (m4 k h3)
 rw [← j4,← q6 (by exact(h4.mul (m4 k h0)).continuous.continuousOn)
  (by exact(h4.mul (m4 k hf)).continuous.continuousOn)]
 have h1:(fun z=>(1-z^2)^k*a0 k w z*a0 k (m6 N f) z - (1-z^2)^k*a0 k w z*a0 k f z) =
   fun z=>(1-z^2)^k*a0 k w z *a0 k (fun s=>m6 N f s-f s) z:=by
  ext z;rw[u9 k h0 hf];ring
 rw[h1,z0 k (m4 k h3) (h0.sub hf)];let Q:=a0 k (fun s=>(1-s^2)^k*a0 k w s)
 have hQ:Q ∈ m7 N:=B8 k N hw;have ha:b0 Q I1:=(n7 hQ).continuous.continuousOn
 have h2:(fun z=>Q z*(m6 N f z-f z)) =fun z=>Q z*m6 N f z-Q z*f z:=by ext z;ring
 change (-1:ℝ)^k*m3 (fun z=>Q z*(m6 N f z-f z))=0
 rw[h2,q6 (by exact ha.mul h0.continuous.continuousOn)
   (by exact ha.mul hf.continuous.continuousOn),
  s2 N hQ hf.continuous.continuousOn,sub_self,mul_zero]
lemma t8 (K N:ℕ){f:ℝ → ℝ}(hf:a8 f) :
  m9 K (m6 N f)≤ m9 K f:=by
 refine j9 fun k _ => ?_
 let A:=p7 k (m6 N f);let B:=p7 k f;have hA:0≤ A:=q7 k _;have hB:0≤ B:=q7 k _
 have ha:A=m3 (fun z =>(sqrt (1-z^2)^k*a0 k (m6 N f) z) *(sqrt (1-z^2)^k*a0 k f z)):=by
  change m3 (fun z=>(1-z^2)^k*a0 k (m6 N f) z^2)=_
  have h1:(fun z=>(1-z^2)^k*a0 k (m6 N f) z^2) =fun z=>(1-z^2)^k*a0 k (m6 N f) z *
     a0 k (m6 N f) z:=by ext z;ring
  rw[h1,t7 k N (y7 N f) hf];refine o5 fun z hz => ?_
  have:sqrt (1-z^2)^k*sqrt (1-z^2)^k=(1-z^2)^k:=by
   rw [← mul_pow,mul_self_sqrt (n0 hz)]
  linear_combination a0 k (m6 N f) z*a0 k f z*this.symm
 have h3:b0 (fun z:ℝ => sqrt (1-z^2)^k) I1 :=
  (continuous_sqrt.comp (e9.sub (continuous_id.pow 2))).pow k |>.continuousOn
 have hb:=D9
  (f:=fun z=>sqrt (1-z^2)^k*a0 k (m6 N f) z)
  (g:=fun z=>sqrt (1-z^2)^k*a0 k f z)
  (by exact h3.mul (m4 k (q8 N f)).continuous.continuousOn)
  (by exact h3.mul (m4 k hf).continuous.continuousOn)
 have h2:∀ g:ℝ → ℝ,m3 (fun z=>(sqrt (1-z^2)^k*g z)^2) =m3 (fun z=>(1-z^2)^k*g z^2):=fun g =>
  o5 fun z hz=>by rw[mul_pow,← pow_mul,mul_comm k 2,pow_mul,
   d8 (n0 hz)]
 rw[h2,h2,← ha] at hb;rcases eq_or_lt_of_le hA with h0 | hp
 · linarith
 · have h4:0< sqrt A:=sqrt_pos.mpr hp
   have:sqrt A*sqrt A≤ sqrt A*sqrt B:=by
    rwa [mul_self_sqrt hA]
   have hc:sqrt A≤ sqrt B:=le_of_mul_le_mul_left this h4
   calc A=sqrt A^2:=(d8 hA).symm
     _≤ sqrt B^2:=f8 h4.le hc 2
     _=B:=d8 hB
def p6 (r₂:ℝ) (g:ℝ → ℝ) (z:ℝ):ℝ :=exp (-g z)*(y3 g z-2)+r₂
lemma y1 (r₂:ℝ){g:ℝ → ℝ}(hg:a8 g):a8 (p6 r₂ g) :=
 ((d6.comp hg.neg).mul ((t9 hg).sub e5)).add e5
def u4:List ℕ → List (List ℕ)
 | []=>[]
 | d :: ds=>((d+1) :: ds) :: (u4 ds).map (fun L=>d :: L)
def z3:ℕ → List (ℝ × List ℕ)
 | 0=>[(1,[])]
 | j+1=>(z3 j).flatMap fun t=>(-t.1,1 :: t.2) :: (u4 t.2).map fun L=>(t.1,L)
lemma E3 {L L':List ℕ}(h:L' ∈ u4 L) :
  L'.length=L.length∧L'.sum=L.sum+1∧((∀ d ∈ L,1≤ d) → ∀ d ∈ L',1≤ d):=by
 induction L generalizing L' with
 | nil=>simp[u4] at h
 | cons a ds ih =>
  rcases l0.mp h with rfl | hm
  · refine⟨rfl,by simp;omega,fun ha d hd => ?_⟩
    rcases l0.mp hd with rfl | hds
    · omega
    · exact ha d (k9 _ hds)
  · rcases l1.mp hm with⟨M,hM,rfl⟩
    obtain ⟨h1,h2,h3⟩:=ih hM;refine⟨by simp[h1],by simp[h2];omega,fun ha d hd => ?_⟩
    rcases l0.mp hd with rfl | hds
    · exact ha _ k8
    · exact h3 (fun e he=>ha e (k9 _ he)) d hds
lemma D8 (j:ℕ){t:ℝ × List ℕ}(ht:t ∈ z3 j) :
  t.2.sum=j∧(∀ d ∈ t.2,1≤ d)∧(1≤ j → t.2≠[]):=by
 induction j generalizing t with
 | zero =>
  simp only[z3,List.mem_singleton] at ht;subst ht;simp
 | succ j ih =>
  rcases List.mem_flatMap.mp ht with⟨s,hs,h4⟩
  obtain ⟨h1,h0,ha⟩:=ih hs;rcases l0.mp h4 with rfl | hm
  · refine⟨by simp[h1];omega,fun d hd => ?_,by simp⟩
    rcases l0.mp hd with rfl | hds
    · omega
    · exact h0 d hds
  · rcases l1.mp hm with⟨L,hL,rfl⟩
    obtain ⟨h2,hc,hb⟩:=E3 hL;refine⟨by dsimp;omega,hb h0,fun _ hnil => ?_⟩
    change L=[] at hnil;have h3:s.2=[]:=List.eq_nil_of_length_eq_zero (by rw [← h2,hnil];rfl)
    cases j with
    | zero=>simp[h3,u4] at hL
    | succ m=>exact ha (by omega) h3
lemma r6 {d:ℕ}{L:List ℕ}(h:d ∈ L):d≤ L.sum:=by
 induction L with
 | nil=>cases h
 | cons a as ih =>
  simp only[List.sum_cons];rcases l0.mp h with rfl | has
  · omega
  · have:=ih has;omega
lemma C4 (L:List ℕ){U:Set ℝ}(hU:IsOpen U){g:ℝ → ℝ}
  (hg:a9 g U){t:ℝ}(ht:t ∈ U) :
  b3 (fun s=>(L.map fun d=>a0 d g s).prod)
   (((u4 L).map fun M=>(M.map fun d=>a0 d g t).prod).sum) t:=by
 induction L with
 | nil=>simpa[u4] using m0 t (1:ℝ)
 | cons d ds ih =>
  have hd:b3 (a0 d g) (a0 (d+1) g t) t:=by
   rw[a1];exact(((u6 d hU hg).contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have h0:=hd.mul ih;simp only[List.map_cons,List.prod_cons,u4,List.sum_cons,List.map_map]
  refine h0.congr_deriv ?_
  rw[s5];rfl
lemma v2 (j:ℕ){U:Set ℝ}(hU:IsOpen U){g:ℝ → ℝ}
  (hg:a9 g U){t:ℝ}(ht:t ∈ U) :
  a0 j (fun s=>exp (-g s)) t=exp (-g t) *
   ((z3 j).map fun q=>q.1*(q.2.map fun d=>a0 d g t).prod).sum:=by
 induction j generalizing t with
 | zero=>simp[z3]
 | succ j ih =>
  rw[a1];have he:a0 j (fun s=>exp (-g s)) =ᶠ[𝓝 t] fun s =>exp (-g s) *
     ((z3 j).map fun q=>q.1*(q.2.map fun d=>a0 d g s).prod).sum :=
   g3 (hU.mem_nhds ht) fun s hs=>ih hs
  have h0:∀ l:List (ℝ × List ℕ),b3 (fun s=>(l.map fun q=>q.1*(q.2.map fun d=>a0 d g s).prod).sum)
     ((l.map fun q=>q.1*((u4 q.2).map fun M =>(M.map fun d=>a0 d g t).prod).sum).sum) t:=fun l=>by
   induction l with
   | nil=>simpa using m0 t (0:ℝ)
   | cons q qs ihq =>
    simp only[List.map_cons,List.sum_cons];exact((C4 q.2 hU hg ht).const_mul q.1).add ihq
  have ha:b3 g (a0 1 g t) t:=by
   rw[a3];exact((hg.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have h3:b3 (fun s=>exp (-g s))
    (exp (-g t)*(-a0 1 g t)) t :=
   (show b3 (fun s => -g s) (-a0 1 g t) t from ha.neg).exp
  have h1:b3 (fun s=>exp (-g s) *((z3 j).map fun q=>q.1*(q.2.map fun d=>a0 d g s).prod).sum) _ t :=
   h3.mul (h0 (z3 j))
  rw[he.deriv_eq,h1.deriv];have h2:∀ l:List (ℝ × List ℕ),(-a0 1 g t) *
     (l.map fun q=>q.1*(q.2.map fun d=>a0 d g t).prod).sum +
    (l.map fun q=>q.1*((u4 q.2).map fun M =>(M.map fun d=>a0 d g t).prod).sum).sum =
    ((l.flatMap fun q=>(-q.1,1 :: q.2) :: (u4 q.2).map fun M=>(q.1,M)).map
     fun r=>r.1*(r.2.map fun d=>a0 d g t).prod).sum:=fun l=>by
   induction l with
   | nil=>simp
   | cons q qs ihq =>
    simp only[List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
     List.sum_append,List.map_map,List.prod_cons]
    rw [← ihq]
    have h4:((u4 q.2).map (fun M=>(q.1,M)) |>.map fun r=>r.1*(r.2.map fun d=>a0 d g t).prod).sum =
      q.1*((u4 q.2).map fun M=>(M.map fun d=>a0 d g t).prod).sum:=by
     rw[s5,List.map_map];rfl
    simp only[List.map_map] at h4;rw[h4];ring
  simp only[z3,← h2 (z3 j)];ring
lemma z2 (j:ℕ){g:ℝ → ℝ}(hg:a8 g) (z:ℝ) :
  a0 j (fun s=>exp (-g s)) z=exp (-g z) *
   ((z3 j).map fun q=>q.1*(q.2.map fun d=>a0 d g z).prod).sum :=
 v2 j g7 hg.contDiffOn trivial
lemma t4 (isMax:Bool):(L:List ℕ) → L≠[] →
  ∃ (m:ℕ) (L':List ℕ),m ∈ L∧L'.length+1=L.length∧m+L'.sum=L.sum ∧
   (∀ d ∈ L,if isMax then d≤ m else m≤ d)∧(∀ d ∈ L',d ∈ L) ∧
   (∀ (g:ℝ → ℝ) (z:ℝ),(L.map fun d=>a0 d g z).prod =a0 m g z*(L'.map fun d=>a0 d g z).prod)
 | [],h=>absurd rfl h
 | [a],_=>by
  refine⟨a,[],k8,rfl,by simp,?_,by simp,fun _ _=>by simp⟩
  intro d hd;rcases List.mem_singleton.mp hd with rfl;cases isMax <;> simp
 | a :: b :: rs,_=>by
  obtain ⟨m,L',hm,h1,h2,h0,h3,hpr⟩ :=t4 isMax (b :: rs) (List.cons_ne_nil b rs)
  by_cases h:if isMax then m≤ a else a≤ m
  · refine⟨a,b :: rs,k8,rfl,rfl,fun d hd => ?_,
     fun d hd=>k9 _ hd,fun _ _=>rfl⟩
    rcases l0.mp hd with rfl | hdr
    · cases isMax <;> simp
    · have hd':=h0 d hdr
      cases isMax
      · simp only[Bool.false_eq_true,↓reduceIte] at h hd' ⊢;exact h.trans hd'
      · simp only[↓reduceIte] at h hd' ⊢;exact hd'.trans h
  · refine⟨m,a :: L',k9 _ hm,by simp[h1],
     by simp only[List.sum_cons] at h2 ⊢;omega,
     fun d hd => ?_,fun d hd => ?_,fun g z => ?_⟩
    · rcases l0.mp hd with rfl | hdr
      · cases isMax
        · simp only[Bool.false_eq_true,↓reduceIte] at h ⊢;omega
        · simp only[↓reduceIte] at h ⊢;omega
      · exact h0 d hdr
    · rcases l0.mp hd with rfl | hd'
      · exact k8
      · exact k9 _ (h3 d hd')
    · have hpr':=hpr g z
      simp only[List.map_cons,List.prod_cons] at hpr' ⊢;rw[hpr'];ring
lemma x4 (L:List ℕ){g:ℝ → ℝ}(hg:a8 g) :
  a8 (fun z=>(L.map fun d=>a0 d g z).prod):=by
 induction L with
 | nil=>simpa using e5
 | cons d ds ih=>simp only[List.map_cons,List.prod_cons];exact(m4 d hg).mul ih
lemma z4 (L:List ℕ){K:ℕ}{Mp:ℝ}(h0:0≤ Mp){g:ℝ → ℝ}
  (hg:a8 g) (hE:m9 (K-1) g≤ Mp){z:ℝ}(hz:z ∈ I1)
  (hd:∀ d ∈ L,1≤ d∧d+1≤ K-1) :
  (1-z^2)^L.sum*(L.map fun d=>a0 d g z).prod^2 ≤(13*(K:ℝ)*Mp)^L.length:=by
 induction L with
 | nil=>simp
 | cons d ds ih =>
  obtain ⟨h3,h4⟩:=hd d k8;have h1:(1-z^2)^d*a0 d g z^2≤13*(K:ℝ)*Mp :=(E8 h3 hg hz).trans (calc
    13*(d:ℝ)*m9 (d+1) g
      ≤ 13*(d:ℝ)*Mp:=f5
       ((r3 h4 g).trans hE) (by positivity)
    _≤13*(K:ℝ)*Mp:=f6
       (f5 (Nat.cast_le.mpr (by omega)) (by norm_num)) h0)
  have h2:=ih fun e he=>hd e (k9 _ he)
  simp only[List.sum_cons,List.map_cons,List.prod_cons,List.length_cons];rw[pow_add,mul_pow]
  calc ((1-z^2)^d*(1-z^2)^ds.sum) *
          (a0 d g z^2*(ds.map fun e=>a0 e g z).prod^2)
         = ((1-z^2)^d*a0 d g z^2) *((1-z^2)^ds.sum*(ds.map fun e=>a0 e g z).prod^2):=by ring
    _≤(13*(K:ℝ)*Mp)*(13*(K:ℝ)*Mp)^ds.length :=f7 h1 h2 (h9 (i1 (n0 hz) _) (h8 _)) (by positivity)
    _=(13*(K:ℝ)*Mp)^(ds.length+1):=by rw[pow_succ']
lemma u0 {K p:ℕ}(hK:6≤ K){Mp:ℝ}(hc:0≤ Mp){g:ℝ → ℝ}
  (hg:a8 g) (hE:m9 (K-1) g≤ Mp){L:List ℕ}(hL:L≠[])
  (hd:∀ d ∈ L,1≤ d∧d≤ K) (he:L.sum≤ p) (hk:L.sum≤ K+2) :
  m3 (fun z=>(1-z^2)^p*(L.map fun d=>a0 d g z).prod^2) ≤(13*(K:ℝ)*Mp)^(L.length-1)*m9 K g:=by
 obtain ⟨dm,L',hf,hh,h3,h4,h1,hi⟩:=t4 true L hL;let C:=(13*(K:ℝ)*Mp)^L'.length
 have ha:∀ z ∈ I1,(1-z^2)^p*(L.map fun d=>a0 d g z).prod^2 ≤
   C*((1-z^2)^dm*a0 dm g z^2):=fun z hz=>by
  have h2:∀ d ∈ L',1≤ d∧d+1≤ K-1:=fun d hd'=>by
   have hb:=(hd d (h1 d hd')).1;have hj:d≤ dm:=by simpa using h4 d (h1 d hd')
   have:=r6 hd'
   exact⟨hb,by omega⟩
  calc (1-z^2)^p*(L.map fun d=>a0 d g z).prod^2
         ≤ (1-z^2)^L.sum*(L.map fun d=>a0 d g z).prod^2 :=f6 (t2 he hz) (h8 _)
    _=((1-z^2)^L'.sum*(L'.map fun d=>a0 d g z).prod^2) *((1-z^2)^dm*a0 dm g z^2):=by
          rw [← h3,pow_add,hi g z,mul_pow];ring
    _≤ C*((1-z^2)^dm*a0 dm g z^2) :=f6 (z4 L' hc hg hE hz h2)
           (h9 (i1 (n0 hz) _) (h8 _))
 have h0:=n4
  (f:=fun z=>(1-z^2)^p*(L.map fun d=>a0 d g z).prod^2)
  (g:=fun z=>C*((1-z^2)^dm*a0 dm g z^2))
  (((e5.sub (e6.pow 2)).pow p).mul ((x4 L hg).pow 2)
   |>.continuous.continuousOn)
  (e3.mul ((((e5.sub (e6.pow 2)).pow dm).mul ((m4 dm hg).pow 2)).continuous.continuousOn)) ha
 rw[m5] at h0;rw[show L.length-1=L'.length by omega]
 exact h0.trans (f5 (p2 (hd dm hf).2 g) (by positivity))
lemma B9 {K k:ℕ}(hK:6≤ K) (hk:k≤ K){Mp:ℝ}(hn:0≤ Mp)
  {g:ℝ → ℝ}(hg:a8 g) (hE:m9 (K-1) g≤ Mp){L:List ℕ}
  (hL:2≤ L.length) (hd:∀ d ∈ L,1≤ d∧d≤ K) (hw:L.sum=k+1) :
  m3 (fun z=>(1-z^2)^k*(L.map fun d=>a0 d g z).prod^2) ≤
   100*(K:ℝ)*Mp*(13*(K:ℝ)*Mp)^(L.length-2)*m9 K g:=by
 have he:L≠[]:=by intro h;simp[h] at hL
 obtain ⟨dm,L1,hdm,hb,ho,h2,h3,hj⟩:=t4 true L he;have h4:L1≠[]:=by intro h;simp[h] at hb;omega
 obtain ⟨d0,L2,hv,hp,hq,_,hc,hl⟩:=t4 false L1 h4;have h0:d0 ∈ L:=h3 d0 hv
 have hf:1≤ d0:=(hd d0 h0).1;have hr:d0≤ dm:=by simpa using h2 d0 h0
 have h1:max 4 (d0+2)≤ K-1:=by omega
 let C:=100*(K:ℝ)*Mp*(13*(K:ℝ)*Mp)^L2.length
 have hs:∀ z ∈ I1,(1-z^2)^k*(L.map fun d=>a0 d g z).prod^2 ≤
   C*((1-z^2)^dm*a0 dm g z^2):=fun z hz=>by
  have ht:(1-z^2)^(d0-1)*a0 d0 g z^2≤100*(K:ℝ)*Mp :=(B4 hf hg hz).trans (calc
    100*(d0:ℝ)*m9 (max 4 (d0+2)) g
      ≤ 100*(d0:ℝ)*Mp:=f5
       ((r3 h1 g).trans hE) (by positivity)
    _≤100*(K:ℝ)*Mp:=f6
       (f5 (Nat.cast_le.mpr (by omega)) (by norm_num)) hn)
  have hh:∀ d ∈ L2,1≤ d∧d+1≤ K-1:=fun d hd2=>by
   have hm:d ∈ L:=h3 d (hc d hd2);have hdm':d≤ dm:=by simpa using h2 d hm
   have:=r6 hd2
   exact⟨(hd d hm).1,by omega⟩
  have hu:=z4 L2 hn hg hE hz hh;have hi:k=(d0-1)+L2.sum+dm:=by omega
  rw[hi,pow_add,pow_add,hj g z,hl g z,mul_pow,mul_pow]
  calc ((1-z^2)^(d0-1)*(1-z^2)^L2.sum*(1-z^2)^dm) *
          (a0 dm g z^2*(a0 d0 g z^2 *(L2.map fun d=>a0 d g z).prod^2))
         = (((1-z^2)^(d0-1)*a0 d0 g z^2) *((1-z^2)^L2.sum*(L2.map fun d=>a0 d g z).prod^2)) *
          ((1-z^2)^dm*a0 dm g z^2):=by ring
    _≤ C*((1-z^2)^dm*a0 dm g z^2) :=f6
           (f7 ht hu (h9 (i1 (n0 hz) _) (h8 _)) (by positivity))
           (h9 (i1 (n0 hz) _) (h8 _))
 have ha:=n4
  (f:=fun z=>(1-z^2)^k*(L.map fun d=>a0 d g z).prod^2)
  (g:=fun z=>C*((1-z^2)^dm*a0 dm g z^2))
  (((e5.sub (e6.pow 2)).pow k).mul ((x4 L hg).pow 2)
   |>.continuous.continuousOn)
  (e3.mul ((((e5.sub (e6.pow 2)).pow dm).mul ((m4 dm hg).pow 2)).continuous.continuousOn)) hs
 rw[m5] at ha;rw[show L.length-2=L2.length by omega]
 exact ha.trans (f5 (p2 (hd dm hdm).2 g) (by positivity))
lemma A5 {α : Type}(l:List α) (f : α → ℝ) :
  (l.map f).sum^2≤(l.length:ℝ)*(l.map fun x=>f x^2).sum:=by
 induction l with
 | nil=>simp
 | cons a as ih =>
  simp only[List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
  have h1:0 ≤ ∑ _ ∈ c4 1,(0:ℝ):=by simp
  clear h1;have ha:0≤(as.map fun x=>f x^2).sum :=
   List.sum_nonneg fun y hy=>by rcases l1.mp hy with⟨x,_,rfl⟩;exact h8 _
  have h2:2*f a*(as.map f).sum ≤(as.length:ℝ)*f a^2+(as.map fun x=>f x^2).sum:=by
   rcases Nat.eq_zero_or_pos as.length with h0 | hp
   · rw[List.eq_nil_of_length_eq_zero h0];simp
   · have h4:0<(as.length:ℝ):=Nat.cast_pos.mpr hp
     have : 0≤((as.length:ℝ)*f a-(as.map f).sum)^2:=h8 _
     have : 2*(as.length:ℝ)*f a*(as.map f).sum ≤
       (as.length:ℝ)^2*f a^2+(as.length:ℝ)*(as.map fun x=>f x^2).sum:=by
      nlinarith
     have h3:(as.length:ℝ)*(2*f a*(as.map f).sum) ≤
       (as.length:ℝ)*((as.length:ℝ)*f a^2+(as.map fun x=>f x^2).sum):=by
      linarith
     exact le_of_mul_le_mul_left h3 h4
  nlinarith
def t5 (K:ℕ) (Mp:ℝ) (n:ℕ):ℝ :=
 2*(13*(K:ℝ)*Mp)^n+100*(K:ℝ)*Mp*(13*(K:ℝ)*Mp)^(n-1) +(13*(K:ℝ)*Mp)^(n-1)
def v3 (K j:ℕ) (Mp:ℝ):ℝ :=
 ((z3 j).length:ℝ)*((z3 j).map fun t=>t.1^2*t5 K Mp t.2.length).sum
lemma z5 (K j:ℕ){Mp:ℝ}(h0:0≤ Mp):0≤ v3 K j Mp :=h9 (j5 _) (List.sum_nonneg fun y hy=>by
  rcases l1.mp hy with⟨t,_,rfl⟩;simp only[t5];positivity)
lemma C3 {K k j:ℕ}(hK:6≤ K) (hk:k≤ K) (lq:2≤ j) (lr:j≤ k)
  {Mp Λ : ℝ}(ho:0≤ Mp){g:ℝ → ℝ}(hg:a8 g)
  (hn:∀ z ∈ I1,exp (-g z) ≤ Λ) (hE:m9 (K-1) g≤ Mp) :
  m3 (fun z=>(1-z^2)^k*(a0 j (fun s=>exp (-g s)) z *a0 (k-j) (fun s=>y3 g s-2) z)^2) ≤
   12*Λ ^ 2*((K:ℝ)+1)^4*v3 K j Mp*(m9 K g+1):=by
 let m:=k-j;let M4:=4*((K:ℝ)+1)^4;let R:=13*(K:ℝ)*Mp
 let r0:ℝ → ℝ:=if m=0 then fun _=>1 else fun z=>a0 m g z^2;have ha:b0 r0 I1:=by
  by_cases hm:m=0
  · simp only[r0,hm,↓reduceIte];exact e3
  · simp only[r0,if_neg hm];exact((m4 m hg).pow 2).continuous.continuousOn
 let Q:ℝ → ℝ:=fun z =>(1-z^2)^2*a0 (m+2) g z^2+a0 (m+1) g z^2+r0 z
 have hb:∀ z ∈ I1,a0 m (fun s=>y3 g s-2) z^2≤3*M4*Q z :=fun z hz=>by
   have hw:1≤(K:ℝ)+1:=by linarith[j5 (α:=ℝ) K]
   have lk:1≤((K:ℝ)+1)^4:=one_le_pow₀ hw;have ll:z^2≤1:=by nlinarith[hz.1,hz.2]
   have h3:∀ x y u:ℝ,(x-y-u)^2≤3*(x^2+y^2+u^2):=fun x y u=>by
    nlinarith[h8 (x+y),h8 (x+u),h8 (y-u)]
   have hx:0≤(1-z^2)^2*a0 (m+2) g z^2:=by positivity
   by_cases hm:m=0
   · simp only[hm,a4,y3,Q,r0,↓reduceIte,zero_add,
      a3,M4] at hx ⊢
     nlinarith[h3 ((1-z^2)*a0 2 g z) (2*z*deriv g z) 2,h8 (deriv g z)]
   · rw[congr_fun (u9 m (t9 hg) e5) z,o4 (by omega),
      sub_zero,z9 m hg z]
     simp only[Q,r0,if_neg hm,M4]
     have hy:(m:ℝ)+1≤(K:ℝ)+1:=by exact_mod_cast (show m+1≤ K+1 by omega)
     have lm:((m:ℝ)+1)^2≤((K:ℝ)+1)^4 :=(f8 (by positivity) hy 2).trans (by nlinarith[h8 ((K:ℝ)+1)])
     have la:(2*((m:ℝ)+1)*z)^2≤ M4:=by
      simp only[M4];nlinarith[h8 ((m:ℝ)+1)]
     have lb:((m:ℝ)*((m:ℝ)+1))^2≤ M4:=by
      have:(m:ℝ)*((m:ℝ)+1)≤((K:ℝ)+1)^2:=by nlinarith[j5 (α:=ℝ) m]
      have:=f8 (by positivity) this 2;simp only[M4];nlinarith
     nlinarith[h3 ((1-z^2)*a0 (m+2) g z) (2*((m:ℝ)+1)*z*a0 (m+1) g z) ((m:ℝ)*((m:ℝ)+1)*a0 m g z),
      f6 la (h8 (a0 (m+1) g z)),
      f6 lb (h8 (a0 m g z))]
 let C0:ℝ:=3*Λ ^ 2*M4*((z3 j).length:ℝ)
 have lc:b0 Q I1 :=((u3 2 (m+2) hg).add ((m4 (m+1) hg).pow 2).continuous.continuousOn).add ha
 let term:ℝ × List ℕ → ℝ → ℝ:=fun t z =>t.1^2*((1-z^2)^k*Q z*(t.2.map fun d=>a0 d g z).prod^2)
 have hs:∀ t,b0 (term t) I1:=fun t=>e3.mul
  ((((w4 k).continuous.continuousOn).mul lc).mul ((x4 t.2 hg).pow 2).continuous.continuousOn)
 have ld:∀ l:List (ℝ × List ℕ),b0 (fun z=>((l.map term).map fun f=>f z).sum) I1:=fun l=>by
  induction l with
  | nil=>exact e3
  | cons t ts ih=>simp only[List.map_cons,List.sum_cons];exact(hs t).add ih
 have hc:=n4
  (f:=fun z=>(1-z^2)^k*(a0 j (fun s=>exp (-g s)) z *a0 m (fun s=>y3 g s-2) z)^2)
  (g:=fun z=>C0*(((z3 j).map term).map fun f=>f z).sum)
  (((w4 k).mul (((m4 j (d6.comp hg.neg)).mul
   (m4 m ((t9 hg).sub e5))).pow 2)).continuous.continuousOn)
  (e3.mul (ld (z3 j))) fun z hz=>by
   rw[z2 j hg z,mul_pow,mul_pow];have lf:=f8 (d3 _).le (hn z hz) 2
   have hl:=A5 (z3 j) fun t=>t.1*(t.2.map fun d=>a0 d g z).prod
   have lg:=f7 (f7 lf hl (h8 _) (h8 Λ)) (hb z hz)
    (h8 _) (h9 (h8 Λ) ((h8 _).trans hl))
   refine(f5 lg (i1 (n0 hz) k)).trans_eq ?_
   have lh:(1-z^2)^k*(Λ ^ 2*(((z3 j).length:ℝ) *
     ((z3 j).map fun t=>(t.1*(t.2.map fun d=>a0 d g z).prod)^2).sum) *
     (3*M4*Q z))=C0*((1-z^2)^k*Q z *
     ((z3 j).map fun t=>(t.1*(t.2.map fun d=>a0 d g z).prod)^2).sum):=by
    simp only[C0];ring
   rw[lh,s5,List.map_map]
   exact congr_arg (C0*·) (congr_arg List.sum (List.map_congr_left fun t _=>by
    simp only[Function.comp_apply,term];ring))
 rw[m5,B3 _ fun f hf=>by
  rcases l1.mp hf with⟨t,_,rfl⟩;exact hs t,List.map_map] at hc
 have he:∀ t ∈ z3 j,m3 (term t) ≤ t.1^2*t5 K Mp t.2.length*(m9 K g+1):=fun t ht=>by
  obtain ⟨h4,hr,lj⟩:=D8 j ht;have hh:=lj (by omega);have:=List.length_pos_iff.mpr hh
  have hu:∀ d ∈ t.2,1≤ d∧d≤ K:=fun d hd =>⟨hr d hd,by have:=r6 hd;omega⟩
  have hp:∀ a,1≤ a → a≤ K → ∀ d ∈ a :: t.2,1≤ d∧d≤ K:=fun a h1 h2 d hd=>by
   rcases l0.mp hd with rfl | h;exacts [⟨h1,h2⟩,hu d h]
  let P:=fun z=>(t.2.map fun d=>a0 d g z).prod;have hq:=x4 t.2 hg
  have ln:m3 (fun z=>(1-z^2)^(k+2)*(a0 (m+2) g z*P z)^2) ≤ R^t.2.length*m9 K g:=by
   simpa[P,R] using u0 hK ho hg hE (List.cons_ne_nil (m+2) t.2)
    (hp _ (by omega) (by omega)) (by simp[h4];omega) (by simp[h4];omega)
  have lo:m3 (fun z=>(1-z^2)^k*(a0 (m+1) g z*P z)^2) ≤100*(K:ℝ)*Mp*R^(t.2.length-1)*m9 K g:=by
   simpa[P,R,show t.2.length+1-2=t.2.length-1 by omega] using
    B9 hK hk ho hg hE (L:=(m+1) :: t.2) (by simp;omega)
     (hp _ (by omega) (by omega)) (by simp[h4];omega)
  have hv:=o0 K g;have hR:0≤ R:=by positivity
  have lp:m3 (fun z=>(1-z^2)^k*r0 z*P z^2) ≤(R^t.2.length+R^(t.2.length-1))*m9 K g:=by
   by_cases hm:m=0
   · simp only[r0,hm,↓reduceIte,mul_one]
     linarith[u0 (p:=k) hK ho hg hE hh hu (by omega) (by omega),
      h9 (i1 hR t.2.length) hv]
   · simp only[r0,if_neg hm,show ∀ z,(1-z^2)^k*a0 m g z^2*P z^2 =
      (1-z^2)^k*(a0 m g z*P z)^2 from fun _=>by ring]
     have h0:m3 (fun z=>(1-z^2)^k*(a0 m g z*P z)^2) ≤ R^t.2.length*m9 K g:=by
      simpa[P,R] using u0 hK ho hg hE (List.cons_ne_nil m t.2)
       (hp _ (by omega) (by omega)) (by simp[h4];omega) (by simp[h4];omega)
     linarith[h9 (i1 hR (t.2.length-1)) hv]
  have c1:b0 _ I1 :=((w4 (k+2)).mul (((m4 (m+2) hg).mul hq).pow 2)).continuous.continuousOn
  have c2:b0 _ I1 :=((w4 k).mul (((m4 (m+1) hg).mul hq).pow 2)).continuous.continuousOn
  have c3:b0 _ I1:=(((w4 k).continuous.continuousOn).mul ha).mul
   (hq.pow 2).continuous.continuousOn
  rw[show term t=fun z=>t.1^2 *((1-z^2)^(k+2)*(a0 (m+2) g z*P z)^2 +
    (1-z^2)^k*(a0 (m+1) g z*P z)^2 +
    (1-z^2)^k*r0 z*P z^2) by ext;simp only[term,Q,P];ring,
   m5,n5 (by exact c1.add c2) (by exact c3),n5 (by exact c1) (by exact c2)]
  have li:0≤ t5 K Mp t.2.length:=by simp only[t5];positivity
  have hi:m3 (fun z=>(1-z^2)^(k+2)*(a0 (m+2) g z*P z)^2) +
    m3 (fun z=>(1-z^2)^k*(a0 (m+1) g z*P z)^2) +
    m3 (fun z=>(1-z^2)^k*r0 z*P z^2) ≤
    t5 K Mp t.2.length*(m9 K g+1):=by
   simp only[t5,show 13*(K:ℝ)*Mp=R from rfl] at li ⊢;nlinarith
  rw[mul_assoc];exact f5 hi (h8 t.1)
 have hj:((z3 j).map (m3∘term)).sum ≤
   ((z3 j).map fun t=>t.1^2*t5 K Mp t.2.length).sum*(m9 K g+1):=by
  refine(List.sum_le_sum he).trans_eq ?_
  rw[mul_comm,s5];exact congr_arg List.sum (List.map_congr_left fun _ _=>mul_comm _ _)
 exact hc.trans ((f5 hj (by positivity)).trans_eq
  (by simp only[C0,M4,v3];ring))
lemma E6 {K k:ℕ}(hn:1≤ k) (ho:k≤ K){M1 M2 Λ : ℝ}
  (hh:0≤ M1) (_:0≤ M2) (hΛ : 0 ≤ Λ){g:ℝ → ℝ}(hg:a8 g)
  (h4:∀ z ∈ I1,exp (-g z) ≤ Λ) (hp:∀ z ∈ I1,|deriv g z| ≤ M1)
  (ld:∀ z ∈ I1,|y3 g z-2| ≤ M2+2*M1+2) :
  (k:ℝ)*m3 (fun z=>(1-z^2)^k*a0 k g z *((-exp (-g z)*deriv g z)*a0 (k-1) (fun s=>y3 g s-2) z)) ≤
   (1/2)*m3 (fun z=>exp (-g z)*(1-z^2)^(k+1) *a0 (k+1) g z^2) +
   ((K:ℝ)^2*Λ*M1^2+2*(K:ℝ)^2*Λ*M1+2*(K:ℝ)^3*Λ*M1 +
    1+(Λ*M1*(M2+2*M1+2))^2)*(m9 K g+1):=by
 rw [← m5];have hi:(k:ℝ)≤(K:ℝ):=Nat.cast_le.mpr ho;have hc:(k:ℝ)^2≤(K:ℝ)^2:=f8 (j5 k) hi 2
 have lf:=o0 K g;let a:ℝ → ℝ:=fun z=>exp (-g z);have ha:a8 a:=d6.comp hg.neg
 have h0:b0 (fun z=>a z*(1-z^2)^(k+1) *a0 (k+1) g z^2) I1 :=
  ((ha.mul (w4 (k+1))).mul ((m4 (k+1) hg).pow 2)).continuous.continuousOn
 have hj:0≤ m3 (fun z=>a z*(1-z^2)^(k+1)*a0 (k+1) g z^2) :=n8 fun _ hz =>
   h9 (h9 (d3 _).le (i1 (n0 hz) _)) (h8 _)
 have hr:b0 (fun z=>(k:ℝ)*((1-z^2)^k*a0 k g z *
   ((-a z*deriv g z)*a0 (k-1) (fun s=>y3 g s-2) z))) I1 :=
  e3.mul ((((w4 k).mul (m4 k hg)).mul ((ha.neg.mul (o3 hg)).mul
    (m4 (k-1) ((t9 hg).sub e5)))).continuous.continuousOn)
 rcases eq_or_lt_of_le hn with rfl | hk2
 · let Q1:=Λ*M1*(M2+2*M1+2)
   have hint:=(n4 (g:=fun z=>(1-z^2)^1*a0 1 g z^2+Q1^2/2) hr ((u3 1 1 hg).add e3) fun z hz=>by
    simp only[Nat.cast_one,one_mul,a3,Nat.sub_self,a4,pow_one];have hw0:=n0 hz
    have hb:|(-a z*deriv g z)*(y3 g z-2)| ≤ Q1:=by
     rw[abs_mul,abs_mul,abs_neg,j0 (d3 _)];exact f7 (f7 (h4 z hz) (hp z hz) (i2 _) hΛ)
      (ld z hz) (i2 _) (h9 hΛ hh)
    have h1:(1-z^2)*deriv g z*(-a z*deriv g z*(y3 g z-2)) ≤
      (1-z^2)*|deriv g z| *Q1:=(i7 _).trans (by
     rw[abs_mul,abs_mul,i9 hw0];exact f5 hb (h9 hw0 (i2 _)))
    nlinarith[v5 z,h8 ((1-z^2)*|deriv g z| - Q1/2),sq_abs (deriv g z),
     h9 (h8 (deriv g z)) (show 0≤(1-z^2)-(1-z^2)^2 by
      nlinarith[v5 z])]).trans_eq (by
    rw[n5 (u3 1 1 hg) e3,n3])
   have hw:0≤(K:ℝ)^2*Λ*M1^2+2*(K:ℝ)^2*Λ*M1 +2*(K:ℝ)^3*Λ*M1:=by positivity
   change _≤ p7 1 g+2*(Q1^2/2) at hint;nlinarith[p2 ho g,h9 hw (show 0≤ m9 K g+1 by linarith),h8 Q1]
 · let c1:=(K:ℝ)^2*Λ*M1^2;let c2:=2*(K:ℝ)^2*Λ*M1
   let c3:=(K:ℝ)^3*Λ*M1;have hs:0≤ c1:=by positivity
   have hx:0≤ c2:=by positivity
   have hk:0≤ c3:=by positivity
   have hint:=n4
    (g:=fun z=>(1/2)*(a z*(1-z^2)^(k+1)*a0 (k+1) g z^2) +(c1+c2+c3)*((1-z^2)^k*a0 k g z^2) +
     c3*((1-z^2)^(k-1)*a0 (k-1) g z^2))
    hr (((e3.mul h0).add (e3.mul (u3 k k hg))).add (e3.mul (u3 (k-1) (k-1) hg))) fun z hz=>by
    rw[congr_fun (u9 (k-1) (t9 hg) e5) z,o4 (by omega),
     sub_zero,z9 (k-1) hg z,show k-1+2=k+1 by omega,
     show k-1+1=k by omega,Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
    set w:=1-z^2;set u:=a0 k g z;set v:=a0 (k+1) g z;set r:=a0 (k-1) g z
    set β:=deriv g z;set κ:=(k:ℝ);have hw0:0≤ w:=n0 hz;have hf:0≤ w^k:=i1 hw0 k
    have hl:w^k≤ w^(k-1):=t2 (by omega) hz
    have hy:w^(k+1)≤ w^k:=t2 (by omega) hz
    have ht:0≤ a z:=(d3 _).le;have hd:a z*|β| ≤ Λ*M1:=f7 (h4 z hz) (hp z hz) (i2 _) hΛ
    have hm:a z*β ^ 2 ≤ Λ*M1^2:=f7 (h4 z hz)
     (by rw [← sq_abs];exact f8 (i2 _) (hp z hz) 2) (h8 _) hΛ
    have lg : -(κ*a z*β*w^(k+1)*u*v) ≤(1/2)*(a z*w^(k+1)*v^2)+c1*(w^k*u^2):=by
     have hq:0≤ a z*w^(k+1)*(κ*β*u+v)^2:=h9 (h9 ht (i1 hw0 _)) (h8 _)
     have la : κ ^ 2*(a z*β ^ 2)*w^(k+1)≤ c1*w^k :=(f6 ((f7 hc hm (h9 ht (h8 _))
       (h8 _)).trans_eq (by dsimp only[c1];ring)) (i1 hw0 _)).trans (f5 hy hs)
     linarith[show a z*w^(k+1)*v^2+κ ^ 2*(a z*β ^ 2)*w^(k+1)*u^2+2*(κ*a z*β*w^(k+1)*u*v) =
      a z*w^(k+1)*(κ*β*u+v)^2 by ring,f6 la (h8 u),h9 hs (h9 hf (h8 u))]
    have lh:2*κ ^ 2*(z*(a z*β))*(w^k*u^2)≤ c2*(w^k*u^2):=by
     have li:z*(a z*β) ≤ Λ*M1:=(i7 _).trans (by
      rw[abs_mul,abs_mul,i9 ht]
      exact(f7 (abs_le.mpr hz) hd (h9 ht (i2 _)) i4).trans_eq (one_mul _))
     refine f6 ?_ (h9 hf (h8 u));dsimp only[c2]
     linarith[f5 li (h9 (zero_le_two:0≤(2:ℝ)) (h8 κ)),f6 hc (h9 hΛ hh)]
    have lj : κ ^ 2*(κ - 1)*(a z*β*(u*r))*w^k ≤ c3*(w^k*u^2+w^(k-1)*r^2):=by
     have he:0 ≤ κ - 1:=by linarith[show(1:ℝ) ≤ κ from Nat.one_le_cast.mpr hn]
     have lb : κ ^ 2*(κ - 1)≤(K:ℝ)^3 :=
      (f7 hc (show κ - 1≤(K:ℝ) by linarith) he (h8 _)).trans_eq (by ring)
     have lc:a z*β*(u*r) ≤ Λ*M1*(u^2+r^2):=(i7 _).trans (by
      rw[abs_mul,abs_mul,abs_mul,i9 ht]
      exact f7 hd (by linarith[h8 (|u| - |r|),sq_abs u,sq_abs r,
        show(|u| - |r|)^2=|u|^2+|r|^2-2*(|u| *|r|) by ring,h9 (i2 u) (i2 r)])
       (h9 (i2 u) (i2 r)) (h9 hΛ hh))
     have h1 : κ ^ 2*(κ - 1)*(a z*β*(u*r))*w^k ≤ κ ^ 2*(κ - 1)*(Λ*M1)*((u^2+r^2)*w^k) :=(f6
       (f5 lc (h9 (h8 κ) he)) hf).trans_eq (by ring)
     have h2 : κ ^ 2*(κ - 1)*(Λ*M1)*((u^2+r^2)*w^k) ≤ c3*(w^k*u^2+w^k*r^2) :=
      (f6 (f6 lb (h9 hΛ hh)) (h9 (i0 (h8 u) (h8 r)) hf)).trans_eq (by dsimp only[c3];ring)
     have h3:=f5 (f6 hl (h8 r)) hk;linarith
    linarith[show κ*(w^k*u*(-a z*β*(w*v-2*κ*z*u-(κ - 1)*κ*r))) =
     -(κ*a z*β*w^(k+1)*u*v)+2*κ ^ 2*(z*(a z*β))*(w^k*u^2) +
     κ ^ 2*(κ - 1)*(a z*β*(u*r))*w^k by rw[pow_succ];ring]
   rw[n5 (by exact((e3.mul h0).add (e3.mul (u3 k k hg)))) (by exact e3.mul (u3 (k-1) (k-1) hg)),
    n5 (by exact e3.mul h0) (by exact e3.mul (u3 k k hg)),
    m5 (1/2),m5 (c1+c2+c3),m5 c3] at hint
   change _≤(1/2)*_+(c1+c2+c3)*p7 k g+c3*p7 (k-1) g at hint;have hq:=h8 (Λ*M1*(M2+2*M1+2))
   have hu:(c1+c2+2*c3)*m9 K g≤(c1+c2+2*c3)*(m9 K g+1):=
    f5 (le_add_of_nonneg_right i4) (by linarith only[hs,hx,hk])
   have hv:(c1+c2+2*c3)*(m9 K g+1)+(1+(Λ*M1*(M2+2*M1+2))^2)*(m9 K g+1) =
     ((K:ℝ)^2*Λ*M1^2+2*(K:ℝ)^2*Λ*M1+2*(K:ℝ)^3*Λ*M1 +
      1+(Λ*M1*(M2+2*M1+2))^2)*(m9 K g+1):=by dsimp only[c1,c2,c3];ring
   have h1':(c1+c2+c3)*p7 k g≤(c1+c2+c3)*m9 K g:=f5 (p2 ho g) (i0 (i0 hs hx) hk)
   have h2':c3*p7 (k-1) g≤ c3*m9 K g:=f5 (p2 (show k-1≤ K by omega) g) hk
   have h3':0≤(1+(Λ*M1*(M2+2*M1+2))^2)*(m9 K g+1):=h9 (i0 i4 hq) (show 0≤ m9 K g+1 by linarith)
   refine hint.trans ?_;rw[add_assoc,← hv];refine add_le_add le_rfl ((add_le_add h1' h2').trans ?_)
   rw[show (c1+c2+c3)*m9 K g+c3*m9 K g=(c1+c2+2*c3)*m9 K g by ring]
   exact le_add_of_le_of_nonneg hu h3'
lemma A4 (K:ℕ) (hK:6≤ K){B Mp:ℝ}(hB:0< B) (hl:0< Mp) (r₂:ℝ) :
  ∃ C:ℝ,0< C∧∀ g:ℝ → ℝ,a8 g → m9 6 g≤ B → m9 (K-1) g≤ Mp → 2*∑ k ∈ c4 (K+1),
    m3 (fun z=>(1-z^2)^k*a0 k g z*a0 k (p6 r₂ g) z) ≤
    C*(m9 K g+1):=by
 let sB:=sqrt B;let M0:=5*sB;let M1:=10*sB;let M2:=20*sB
 let Λ:=exp M0;let C0:=2*M0*(Λ*(M2+2*M1+2)+|r₂|)
 let C1:=Λ*M1^2+(K:ℝ)^2*Λ*M1^2+2*(K:ℝ)^2*Λ*M1 +
  2*(K:ℝ)^3*Λ*M1+1+(Λ*M1*(M2+2*M1+2))^2
 let Ch:ℕ → ℝ:=fun k => ∑ j ∈ c5 2 k,(Nat.choose k j:ℝ)*(1+12*Λ ^ 2*((K:ℝ)+1)^4*v3 K j Mp)
 have hn:∀ k,0≤ Ch k:=fun k=>j8 fun j _=>h9 (j5 _)
  (i0 i4 (h9 (by positivity) (z5 K j hl.le)))
 refine⟨2*(C0+∑ k ∈ c5 1 K,(C1+Ch k))+1,by
   have h1:0 ≤ ∑ k ∈ c5 1 K,(C1+Ch k) :=j8 fun k _=>i0 (by positivity:0≤ C1) (hn k)
   have h2:0≤ C0:=by positivity
   linarith,
  fun g hg hBg hMpg => ?_⟩
 have hb:∀ m≤2,∀ z ∈ I1,|a0 m g z| ≤ 5*(2:ℝ)^m*sB:=fun m hm z hz =>(x7 m hg hz).trans (f5
   (d9 ((r3 (by omega) g).trans hBg)) (by positivity))
 have hf:∀ z ∈ I1,|g z| ≤ M0:=fun z hz=>by simpa[M0] using hb 0 (by omega) z hz
 have hc:∀ z ∈ I1,|deriv g z| ≤ M1:=fun z hz=>by
  rw [← a3];exact(hb 1 (by omega) z hz).trans_eq (by simp only[M1];ring)
 have ho:∀ z ∈ I1,|a0 2 g z| ≤ M2:=fun z hz =>(hb 2 le_rfl z hz).trans_eq (by simp only[M2];ring)
 let a:ℝ → ℝ:=fun z=>exp (-g z);let h:ℝ → ℝ:=fun z=>y3 g z-2;have ha:a8 a:=d6.comp hg.neg
 have hh:a8 h:=(t9 hg).sub e5
 have h0:∀ z ∈ I1,a z ≤ Λ:=fun z hz =>exp_le_exp.mpr (by linarith[(abs_le.mp (hf z hz)).1])
 have ha':∀ z,deriv a z = -a z*deriv g z:=fun z=>by
  rw[((show b3 (fun s => -g s) (-deriv g z) z from
   (hg.differentiable (by simp) z).hasDerivAt.neg).exp).deriv];ring
 have hi:∀ z ∈ I1,|h z| ≤ M2+2*M1+2:=fun z hz=>by
  have h1:|(1-z^2)*a0 2 g z| ≤ M2:=by
   rw[abs_mul,i9 (n0 hz)];exact(f7 (v5 z) (ho z hz) (i2 _) i4).trans_eq (one_mul _)
  have h2:|2*z*deriv g z| ≤ 2*M1:=by
   rw[abs_mul,abs_mul,j0 zero_lt_two,mul_assoc];exact f5
    ((f7 (abs_le.mpr hz) (hc z hz) (i2 _) i4).trans_eq (one_mul _))
    zero_le_two
  have hp:=abs_sub ((1-z^2)*a0 2 g z-2*z*deriv g z) 2
  have la:=abs_sub ((1-z^2)*a0 2 g z) (2*z*deriv g z)
  rw[show |(2:ℝ)| = 2 by norm_num] at hp;change |y3 g z-2| ≤ _;unfold y3;linarith
 have lb:=o0 K g;have lc:m3 (fun z=>g z*p6 r₂ g z)≤ C0*(m9 K g+1):=by
  refine((n4 (g:=fun _=>M0*(Λ*(M2+2*M1+2)+|r₂|)) (hg.mul (y1 r₂ hg)).continuous.continuousOn e3
   fun z hz=>(i7 _).trans ?_).trans_eq (by simp[n3,C0,mul_assoc])).trans
   (le_mul_of_one_le_right (by positivity) (by linarith))
  rw[abs_mul];refine f7 (hf z hz) ((i8 _ _).trans ?_) (i2 _)
   (by positivity)
  rw[abs_mul,j0 (d3 _)];exact add_le_add_left (f7 (h0 z hz) (hi z hz) (i2 _) (by positivity)) _
 have hr:∀ k ∈ c5 1 K,m3 (fun z=>(1-z^2)^k*a0 k g z*a0 k (p6 r₂ g) z) ≤
    (C1+Ch k)*(m9 K g+1):=fun k hk_m=>by
  obtain ⟨he,h4⟩:=Finset.mem_Icc.mp hk_m
  let Tj:ℕ → ℝ:=fun j=>m3 (fun z =>(1-z^2)^k*a0 k g z*(a0 j a z*a0 (k-j) h z))
  have ht:m3 (fun z=>(1-z^2)^k*a0 k g z *a0 k (p6 r₂ g) z) =
    ∑ j ∈ c4 (k+1),(Nat.choose k j:ℝ)*Tj j:=by
   have hu:∀ z,a0 k (p6 r₂ g) z = ∑ j ∈ c4 (k+1),
     (Nat.choose k j:ℝ)*a0 j a z*a0 (k-j) h z:=fun z=>by
    change a0 k (fun s=>a s*h s+r₂) z=_
    rw[r2 k g7 (ha.mul hh).contDiffOn e8 trivial,o4 he,add_zero,D7 k ha hh z]
   rw[show(fun z=>(1-z^2)^k*a0 k g z*a0 k (p6 r₂ g) z) =
    fun z => ∑ j ∈ c4 (k+1),(Nat.choose k j:ℝ)*((1-z^2)^k *a0 k g z*(a0 j a z*a0 (k-j) h z)) by
     ext z;rw[hu z,Finset.mul_sum];congr 1;ext;ring,
    v6 (c4 (k+1)) (fun j z=>(Nat.choose k j:ℝ)*((1-z^2)^k *a0 k g z*(a0 j a z*a0 (k-j) h z)))
     fun j _=>e3.mul ((((w4 k).mul (m4 k hg)).mul
     ((m4 j ha).mul (m4 (k-j) hh))).continuous.continuousOn)]
   exact j7 rfl fun _ _=>m5 _ _
  let Dk:=m3 (fun z=>a z*(1-z^2)^(k+1)*a0 (k+1) g z^2)
  have h3:b0 (fun z=>a z*(1-z^2)^(k+1) *a0 (k+1) g z^2) I1 :=
   ((ha.mul (w4 (k+1))).mul ((m4 (k+1) hg).pow 2)).continuous.continuousOn
  have ld:Tj 0 ≤ -(1/2)*Dk+Λ*M1^2*m9 K g:=by
   rw[show Tj 0=m3 (fun z=>(1-z^2)^k*a0 k g z *(a z*a0 k (y3 g) z)) from o5 fun z _=>by
     simp[h,u9 k (t9 hg) contDiff_const,o4 he],D0 k ha hg]
   have lf:0≤(k:ℝ)*((k:ℝ)+1) *m3 (fun z=>a z*(1-z^2)^k*a0 k g z^2) :=
    h9 (by positivity) (n8 fun _ hz =>
     h9 (h9 (d3 _).le (i1 (n0 hz) _)) (h8 _))
   have lg : -m3 (fun z=>deriv a z*(1-z^2)^(k+1) *a0 k g z*a0 (k+1) g z) ≤
     (1/2)*Dk+Λ*M1^2*p7 k g:=by
    rw[show -m3 _=m3 (fun z => -(deriv a z*(1-z^2)^(k+1) *a0 k g z*a0 (k+1) g z)) from l4.symm]
    refine(n4 (g:=fun z=>(1/2)*(a z*(1-z^2)^(k+1) *a0 (k+1) g z^2)+(Λ*M1^2)*((1-z^2)^k *
      a0 k g z^2))
     (((((o3 ha).mul (w4 (k+1))).mul (m4 k hg)).mul (m4 (k+1) hg)).neg.continuous.continuousOn)
     ((e3.mul h3).add (e3.mul (u3 k k hg)))
     fun z hz => ?_).trans_eq (by
      rw[n5 (by exact e3.mul h3)
       (by exact e3.mul (u3 k k hg)),m5 (1/2),
       m5 (Λ*M1^2)];rfl)
    rw[ha' z];have hq:0≤ a z*(1-z^2)^(k+1) *(deriv g z*a0 k g z-a0 (k+1) g z)^2 :=
     h9 (h9 (d3 _).le (i1 (n0 hz) _)) (h8 _)
    have h2:a z*deriv g z^2*(1-z^2)^(k+1) ≤ Λ*M1^2*(1-z^2)^k :=(f6 (f7 (h0 z hz) (by
      rw [← sq_abs];exact f8 (i2 _) (hc z hz) 2) (h8 _)
      (by positivity)) (i1 (n0 hz) _)).trans
      (f5 (t2 (by omega) hz) (by positivity))
    nlinarith[f6 h2 (h8 (a0 k g z)),h9 (i1 (n0 hz) k) (h8 (a0 k g z)),(by positivity:0 ≤ Λ*M1^2)]
   linarith[f5 (p2 h4 g) (by positivity:0 ≤ Λ*M1^2)]
  have lh:(k:ℝ)*Tj 1≤(1/2)*Dk +((K:ℝ)^2*Λ*M1^2+2*(K:ℝ)^2*Λ*M1+2*(K:ℝ)^3*Λ*M1 +
     1+(Λ*M1*(M2+2*M1+2))^2)*(m9 K g+1):=by
   rw[show Tj 1=_ from o5 fun z _=>by rw[a3,ha' z]]
   exact E6 he h4 (by positivity) (by positivity) (by positivity) hg h0 hc hi
  have hv:∀ j ∈ c5 2 k,(Nat.choose k j:ℝ)*Tj j≤(Nat.choose k j:ℝ) *
    (1+12*Λ ^ 2*((K:ℝ)+1)^4*v3 K j Mp)*(m9 K g+1):=fun j hjm=>by
   obtain ⟨hx,hy⟩:=Finset.mem_Icc.mp hjm
   have hj:b0 (fun z=>(1-z^2)^k *(a0 j a z*a0 (k-j) h z)^2) I1 :=
    ((w4 k).mul (((m4 j ha).mul (m4 (k-j) hh)).pow 2)).continuous.continuousOn
   have hw:Tj j≤ p7 k g+m3 (fun z=>(1-z^2)^k *(a0 j a z*a0 (k-j) h z)^2) :=
    (n4 (g:=fun z=>(1-z^2)^k*a0 k g z^2 +(1-z^2)^k*(a0 j a z*a0 (k-j) h z)^2)
     ((((w4 k).mul (m4 k hg)).mul ((m4 j ha).mul (m4 (k-j) hh))).continuous.continuousOn)
     ((u3 k k hg).add hj) fun z hz=>by
      have hd:=i1 (n0 hz) k;have hq:=h9 hd (h8 (a0 k g z-a0 j a z*a0 (k-j) h z))
      have li:=h9 hd (h8 (a0 k g z));have lj:=h9 hd (h8 (a0 j a z*a0 (k-j) h z))
      linarith[show(1-z^2)^k *(a0 k g z-a0 j a z*a0 (k-j) h z)^2 =(1-z^2)^k*a0 k g z^2 +
       (1-z^2)^k*(a0 j a z*a0 (k-j) h z)^2 -
       2*((1-z^2)^k*a0 k g z *(a0 j a z*a0 (k-j) h z)) by ring]).trans_eq
     (n5 (u3 k k hg) hj)
   rw[mul_assoc];refine f5 ?_ (j5 _)
   rw[one_add_mul];exact hw.trans (add_le_add ((p2 h4 g).trans (by linarith))
    (C3 hK h4 hx hy hl.le hg h0 hMpg))
  have hru:c4 (k+1)=insert 0 (insert 1 (c5 2 k)):=by
   ext j;simp only[Finset.mem_range,Finset.mem_insert,Finset.mem_Icc];omega
  rw[ht,hru,k0 (by simp),k0 (by simp)]
  simp only[Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_one_right]
  have hk:=(j9 hv).trans_eq (Finset.sum_mul ..).symm;have lk:Tj 0+(k:ℝ)*Tj 1≤ C1*(m9 K g+1):=by
   have:=f5 (show m9 K g≤ m9 K g+1 by linarith)
    (by positivity:0 ≤ Λ*M1^2)
   simp only[C1];linarith
  rw[add_mul];linarith
 have hru:c4 (K+1)=insert 0 (c5 1 K):=by
  ext k;simp only[Finset.mem_range,Finset.mem_insert,Finset.mem_Icc];omega
 rw[hru,k0 (by simp)]
 simp only[pow_zero,one_mul,a4];have hs:=(j9 hr).trans_eq (Finset.sum_mul ..).symm;nlinarith
lemma s0 {X:Type*} [TopologicalSpace X]{G:X × ℝ → ℝ}
  (hG:Continuous G):Continuous (fun x=>m3 (fun z=>G (x,z))):=by
 rw[continuous_iff_continuousAt];intro x₀;refine Metric.tendsto_nhds.mpr fun ε hε => ?_
 let η:=ε / 3;have hη : 0 < η:=div_pos hε (by norm_num)
 have h3:∀ z:I1,∃ U ∈ 𝓝 x₀,∃ V ∈ 𝓝 z.1,∀ x ∈ U,∀ w ∈ V,
   |G (x,w)-G (x₀,w)| < η:=fun z=>by
  have hc:Continuous (fun q:X × ℝ => G q-G (x₀,q.2)) :=hG.sub (hG.comp (e9.prodMk f0))
  have hm:(fun q:X × ℝ => G q-G (x₀,q.2)) ⁻¹' Metric.ball 0 η ∈ 𝓝 (x₀,z.1) :=
   hc.continuousAt.preimage_mem_nhds (by rw[sub_self];exact Metric.ball_mem_nhds 0 hη)
  rcases mem_nhds_prod_iff.mp hm with⟨U,hU,V,hV,h2⟩
  exact⟨U,hU,V,hV,fun x hx w hw=>by
   simpa[Metric.mem_ball,dist_eq] using h2 ⟨hx,hw⟩⟩
 choose U hU V hV hb using h3
 obtain ⟨S,hS⟩:=g8.elim_finite_subcover (fun z:I1=>interior (V z))
  (fun _=>isOpen_interior)
  (fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,mem_interior_iff_mem_nhds.mpr (hV ⟨z,hz⟩)⟩)
 refine mem_of_superset ((biInter_finset_mem S).mpr fun z _=>hU z) fun x hx => ?_
 have h0:b0 (fun z=>G (x,z)) I1 :=(hG.comp (k5 x)).continuousOn
 have h1:b0 (fun z=>G (x₀,z)) I1 :=(hG.comp (k5 x₀)).continuousOn
 show dist (m3 (fun z=>G (x,z))) (m3 (fun z=>G (x₀,z))) < ε
 rw[d4,← q6 h0 h1]
 calc |m3 (fun z=>G (x,z)-G (x₀,z))|
        ≤ m3 (fun z => |G (x,z)-G (x₀,z)|):=y9 (h0.sub h1)
   _≤ m3 (fun _ => η):=n4 (h0.sub h1).abs e3 fun z hz=>by
         rcases mem_iUnion₂.mp (hS hz) with⟨w,h4,ha⟩
         exact(hb w x (mem_iInter₂.mp hx w h4) z (interior_subset ha)).le
   _=2*(ε / 3):=n3 η
   _ < ε:=by linarith
lemma v7 {d:ℕ}{G:a7 d × ℝ → ℝ}
  (hG:a8 G) (c₀:a7 d) :
  b5 (fun c=>m3 (fun z=>G (c,z)))
   (∑ j:Fin d,m3 (fun z=>fderiv ℝ G (c₀,z) (b9 j 1,0)) • (b8 j:a7 d →L[ℝ] ℝ)) c₀:=by
 let E:=a7 d;let inl:E →L[ℝ] E × ℝ:=ContinuousLinearMap.inl ℝ E ℝ
 let G':E → ℝ → E →L[ℝ] ℝ:=fun c z=>(fderiv ℝ G (c,z)).comp inl
 have h0:Continuous (fun p:E × ℝ => G' p.1 p.2) :=
  ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip inl).continuous.comp
   (hG.fderiv_right (m:=∞) (by simp)).continuous
 obtain ⟨M,hM⟩:=(g9 c₀ 1 |>.prod g8).exists_bound_of_continuousOn
  h0.continuousOn
 have h2:=intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
  (𝕜:=ℝ) (μ:=volume) (a:=-1) (b:=1) (F:=fun c z=>G (c,z)) (F':=G') (x₀:=c₀)
  (Metric.ball_mem_nhds c₀ zero_lt_one)
  (g4 fun c =>(hG.continuous.comp (k5 c)).aestronglyMeasurable)
  ((hG.continuous.comp (k5 c₀)).intervalIntegrable (-1) 1)
  (h0.comp (k5 c₀)).aestronglyMeasurable
  (bound:=fun _=>max M 0)
  (ae_of_all _ fun z hz c hc=>by
   rw[uIoc_of_le (by norm_num)] at hz
   exact(hM (c,z) ⟨Metric.ball_subset_closedBall hc,hz.1.le,hz.2⟩).trans (i5 _ _))
  l2
  (ae_of_all _ fun z _ c _ =>((hG.differentiable (by simp) (c,z)).hasFDerivAt.comp c
    ((hasFDerivAt_id c).prodMk (hasFDerivAt_const z c))))
 refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
 let ev:(E →L[ℝ] ℝ) →L[ℝ] ℝ:=c8 ℝ v
 have h1:(∫ z in (-1:ℝ)..1,G' c₀ z) v = ∫ z in (-1:ℝ)..1,ev (G' c₀ z) :=
  (ev.intervalIntegral_comp_comm ((h0.comp (k5 c₀)).intervalIntegrable (-1) 1)).symm
 rw[h1];have hv:v = ∑ j:Fin d,v j•b9 j 1:=by
  ext i;simp[Finset.sum_apply,Pi.single_apply]
 have he:(fun z=>ev (G' c₀ z))=fun z => ∑ j:Fin d,v j*fderiv ℝ G (c₀,z) (b9 j 1,0):=by
  ext z;change fderiv ℝ G (c₀,z) (v,0)=_
  have:(v,(0:ℝ)) = ∑ j:Fin d,v j•(b9 j 1,(0:ℝ)) :=Prod.ext (by
    change v=(∑ j:Fin d,v j•(b9 j 1,(0:ℝ))).1;rw[Prod.fst_sum];simpa using hv)
    (by
     change (0:ℝ)=(∑ j:Fin d,v j•(b9 j 1,(0:ℝ))).2;rw[Prod.snd_sum];simp)
  rw[this,map_sum];refine j7 rfl fun j _ => ?_
  rw[map_smul,smul_eq_mul]
 change m3 (fun z=>ev (G' c₀ z))=_
 rw[he,v6 c6 (fun j z=>v j*fderiv ℝ G (c₀,z) (b9 j 1,0)) fun j _=>e3.mul
   (((hG.fderiv_right (m:=∞) (by simp)).clm_apply e5).continuous.comp
    (k5 c₀)).continuousOn]
 simp[m5,mul_comm]
lemma B1 {d:ℕ}{G:a7 d × ℝ → ℝ}
  (hG:a8 G):a8 (fun c=>m3 (fun z=>G (c,z))):=by
 refine contDiff_infty.mpr fun n => ?_
 induction n generalizing G with
 | zero=>exact contDiff_zero.mpr (s0 hG.continuous)
 | succ n ih =>
  change ContDiff ℝ ((n:ℕ∞)+1) _;rw[contDiff_succ_iff_fderiv]
  refine⟨fun c=>(v7 hG c).differentiableAt,by simp,?_⟩
  rw[show fderiv ℝ (fun c=>m3 (fun z=>G (c,z)))=fun c =>
   ∑ j:Fin d,m3 (fun z=>fderiv ℝ G (c,z) (b9 j 1,0)) •
    (b8 j:a7 d →L[ℝ] ℝ) from
   funext fun c=>(v7 hG c).fderiv]
  exact k4 fun j _ =>(ih ((hG.fderiv_right (m:=∞) (by simp)).clm_apply e5)).smul e5
lemma v9 {a b t:ℝ}(ht:t ∈ Ioo a b){G G':ℝ × ℝ → ℝ}
  (h2:b0 G (Icc a b×ˢI1)) (h1:b0 G' (Icc a b×ˢI1))
  (hd:∀ s ∈ Ioo a b,∀ z ∈ I1,b3 (fun τ => G (τ,z)) (G' (s,z)) s) :
  b3 (fun s=>m3 (fun z=>G (s,z))) (m3 (fun z=>G' (t,z))) t:=by
 obtain ⟨M,hM⟩:=(g8.prod g8).exists_bound_of_continuousOn h1;have h0:uIoc (-1:ℝ) 1 ⊆ I1:=by
  rw[uIoc_of_le (by norm_num)];exact fun z hz=>⟨hz.1.le,hz.2⟩
 exact(intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
  (F:=fun s z=>G (s,z)) (F':=fun s z=>G' (s,z))
  (Ioo_mem_nhds ht.1 ht.2)
  (g3 (Ioo_mem_nhds ht.1 ht.2) fun s hs =>((h2.comp (k5 s).continuousOn
    fun z hz=>⟨⟨hs.1.le,hs.2.le⟩,h0 hz⟩).aestronglyMeasurable measurableSet_uIoc))
  ((h2.comp (k5 t).continuousOn
   fun z hz=>⟨⟨ht.1.le,ht.2.le⟩,hz⟩).intervalIntegrable_of_Icc (by norm_num))
  ((h1.comp (k5 t).continuousOn
   fun z hz=>⟨⟨ht.1.le,ht.2.le⟩,h0 hz⟩).aestronglyMeasurable measurableSet_uIoc)
  (bound:=fun _=>max M 0)
  (ae_of_all _ fun z hz s (hs:s ∈ Ioo a b) =>(hM (s,z) ⟨⟨hs.1.le,hs.2.le⟩,h0 hz⟩).trans (i5 _ _))
  l2
  (ae_of_all _ fun z hz s (hs:s ∈ Ioo a b)=>hd s hs z (h0 hz))).2
lemma t0 {U:Set ℝ}(hU:IsOpen U){G:ℝ × ℝ → ℝ}
  (hG:a9 G (U×ˢuniv)){s:ℝ}(hs:s ∈ U) :
  b3 (fun τ => m3 (fun z=>G (τ,z)))
   (m3 (fun z=>fderiv ℝ G (s,z) (1,0))) s:=by
 obtain ⟨δ,hδ,h0⟩:=Metric.isOpen_iff.mp hU s hs
 have hI:Icc (s - δ / 2) (s+δ / 2) ⊆ U:=fun τ hτ => h0 (by
  rw[Metric.mem_ball,d4,abs_lt];constructor <;> linarith[hτ.1,hτ.2])
 have h1:a9 (fun p=>fderiv ℝ G p (1,0)) (U×ˢuniv) :=(o1 (hU.prod g7) hG).clm_apply e8
 exact v9 ⟨by linarith,by linarith⟩
  (hG.continuousOn.mono (prod_mono hI (subset_univ _)))
  (h1.continuousOn.mono (prod_mono hI (subset_univ _))) fun τ hτ z _ =>
   ((hG.contDiffAt ((hU.prod g7).mem_nhds
    ⟨hI ⟨hτ.1.le,hτ.2.le⟩,trivial⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    τ ((l9 τ).prodMk (m0 τ z))
lemma v0 {U:Set ℝ}(hU:IsOpen U){G:ℝ × ℝ → ℝ}
  (hG:a9 G (U×ˢuniv)) :
  a9 (fun s=>m3 (fun z=>G (s,z))) U :=
 contDiffOn_infty.mpr fun n=>by
  induction n generalizing G with
  | zero=>exact contDiffOn_zero.mpr (continuousOn_iff_continuous_domRestrict.mpr
    (s0 (hG.continuousOn.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk f0)
     fun q=>⟨q.1.2,trivial⟩)))
  | succ n ih =>
   change ContDiffOn ℝ ((n:ℕ∞)+1) _ U;rw[contDiffOn_succ_iff_derivWithin hU.uniqueDiffOn]
   exact⟨fun s hs=>(t0 hU hG hs).differentiableAt.differentiableWithinAt,
    by simp,(ih ((o1 (hU.prod g7) hG).clm_apply
     e8)).congr fun s hs =>
     (t0 hU hG hs).hasDerivWithinAt.derivWithin (hU.uniqueDiffOn s hs)⟩
lemma A6 (m:ℕ){U:Set ℝ}(hU:IsOpen U){G:ℝ × ℝ → ℝ}
  (hG:a9 G (U×ˢuniv)){t:ℝ}(ht:t ∈ U) :
  a0 m (fun s=>m3 (fun z=>G (s,z))) t =m3 (fun z=>a0 m (fun s=>G (s,z)) t):=by
 induction m generalizing G t with
 | zero=>simp
 | succ m ih =>
  have h0:a9 (fun p=>fderiv ℝ G p (1,0)) (U×ˢuniv) :=(o1 (hU.prod g7) hG).clm_apply e8
  rw[a2,a6 m (g3 (hU.mem_nhds ht) fun s hs=>(t0 hU hG hs).deriv),ih h0 ht];refine o5 fun z _ => ?_
  have h1:deriv (fun s=>G (s,z)) =ᶠ[𝓝 t] fun s=>fderiv ℝ G (s,z) (1,0) :=
   g3 (hU.mem_nhds ht) fun s hs =>
    (((hG.contDiffAt ((hU.prod g7).mem_nhds ⟨hs,trivial⟩)).differentiableAt
     (by simp)).hasFDerivAt.comp_hasDerivAt s
     ((l9 s).prodMk (m0 s z))).deriv
  rw[a2,a6 m h1]
lemma v1 {d:ℕ}
  {Φ : a7 d → a7 d}(hΦ : a8 Φ)
  {R:ℝ}(h0:∀ c,R < ‖c‖ → Φ c=0) (c₀:a7 d) :
  ∃ c:ℝ → a7 d,c 0=c₀∧a9 c (Icc (-1) 2)∧∀ t ∈ d2,b3 c (Φ (c t)) t:=by
 let E:=a7 d;obtain ⟨L0,hc⟩:=(g9 (0:E) R).exists_bound_of_continuousOn
  hΦ.continuous.continuousOn
 let L:NNReal:=⟨max L0 0,i6 _ _⟩;have h3:∀ x:E,‖Φ x‖ ≤ L:=fun x=>by
  by_cases hx : ‖x‖ ≤ R
  · exact(hc x (by simpa using hx)).trans (i5 _ _)
  · rw[h0 x (lt_of_not_ge hx),norm_zero];exact L.2
 obtain ⟨K0,hd⟩:=(g9 (0:E) (R+1)).exists_bound_of_continuousOn
  (hΦ.fderiv_right (m:=∞) (by simp)).continuous.continuousOn
 let K:NNReal:=⟨max K0 0,i6 _ _⟩;have h4:∀ x:E,‖fderiv ℝ Φ x‖ ≤ K:=fun x=>by
  by_cases hx : ‖x‖ ≤ R+1
  · exact(hd x (by simpa using hx)).trans (i5 _ _)
  · have ho:IsOpen {y:E | R < ‖y‖}:=isOpen_lt e9 continuous_norm
    have ha : Φ =ᶠ[𝓝 x] fun _=>(0:E) :=g3 (ho.mem_nhds (show R < ‖x‖ by linarith[lt_of_not_ge hx]))
      fun y hy=>h0 y hy
    rw[ha.fderiv_eq,fderiv_const_apply,norm_zero];exact K.2
 have h2:LipschitzWith K Φ :=
  lipschitzWith_of_nnnorm_fderiv_le (hΦ.differentiable (by simp)) fun x=>h4 x
 let t₀:Icc (-1:ℝ) 2:=⟨0,by norm_num,by norm_num⟩
 have hb:IsPicardLindelof (fun _:ℝ => Φ) t₀ c₀ (2*L+1) 0 L K :=
  {lipschitzOnWith:=fun _ _=>h2.lipschitzOnWith
   continuousOn:=fun _ _=>e3
   norm_le:=fun _ _ x _=>h3 x
   mul_max_le:=by
    simp only[t₀,NNReal.coe_zero,sub_zero,NNReal.coe_add,NNReal.coe_mul,
     NNReal.coe_ofNat,NNReal.coe_one]
    rw[show max (2:ℝ) (0 - -1)=2 by norm_num];linarith[NNReal.coe_nonneg L] }
 obtain ⟨c,he,h1⟩:=hb.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
 refine⟨c,he,contDiffOn_infty.mpr fun n => ?_,
  fun t ht=>(h1 t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
 induction n with
 | zero=>exact contDiffOn_zero.mpr fun t ht=>(h1 t ht).continuousWithinAt
 | succ n ihn =>
  change ContDiffOn ℝ ((n:ℕ∞)+1) c (Icc (-1) 2)
  rw[contDiffOn_succ_iff_derivWithin (h6 (by norm_num))]
  exact⟨fun t ht=>(h1 t ht).differentiableWithinAt,by simp,
   ((hΦ.of_le (q4 _)).comp_contDiffOn ihn).congr
    fun t ht=>(h1 t ht).derivWithin (h6 (by norm_num) t ht)⟩
def o2 (N:ℕ) (c:a7 (N+1)) (z:ℝ):ℝ:=∑ i:Fin (N+1),c i*n9 i.1 z
lemma y8 (N:ℕ) (c:a7 (N+1)):o2 N c ∈ m7 N:=by
 rw[show o2 N c = ∑ i:Fin (N+1),c i•n9 i.1 by ext;simp[o2]]
 exact Submodule.sum_mem _ fun i _=>k7 _ _ (x8 (by omega))
lemma p8 (N:ℕ) (c:a7 (N+1)):a8 (o2 N c) :=n7 (y8 N c)
lemma y6 (k N:ℕ) (c:a7 (N+1)) (z:ℝ) :
  a0 k (o2 N c) z = ∑ i:Fin (N+1),c i*a0 k (n9 i.1) z:=by
 unfold o2;rw[E7 k c6 _ fun i _=>e5.mul (q3 i.1)]
 exact j7 rfl fun i _=>congr_fun (u1 k (c i) (q3 i.1)) z
lemma w0 (k N:ℕ) (v w:a7 (N+1)) :
  m3 (fun z=>(1-z^2)^k*a0 k (o2 N v) z *a0 k (o2 N w) z) = ∑ i:Fin (N+1),∑ j:Fin (N+1),
   (v i*w j)*m3 (fun z=>(1-z^2)^k *a0 k (n9 i.1) z*a0 k (n9 j.1) z):=by
 have hc:∀ i j:Fin (N+1),b0 (fun z=>(1-z^2)^k *a0 k (n9 i.1) z*a0 k (n9 j.1) z) I1:=fun i j =>
  ((((w4 k).mul (m4 k (q3 i.1))).mul (m4 k (q3 j.1)))).continuous.continuousOn
 rw[show(fun z=>(1-z^2)^k*a0 k (o2 N v) z *
   a0 k (o2 N w) z)=fun z => ∑ i:Fin (N+1),∑ j:Fin (N+1),
   (v i*w j)*((1-z^2)^k *a0 k (n9 i.1) z*a0 k (n9 j.1) z) by
   ext;simp only[y6,mul_assoc,Finset.sum_mul,Finset.mul_sum]
   rw[Finset.sum_comm];exact j7 rfl fun _ _ =>j7 rfl fun _ _=>by ring,
  v6 c6 (fun i z => ∑ j:Fin (N+1),(v i*w j) *((1-z^2)^k*a0 k (n9 i.1) z*a0 k (n9 j.1) z))
   fun i _=>continuousOn_finsetSum _ fun j _=>e3.mul (hc i j)]
 exact j7 rfl fun i _ =>(v6 c6 (fun j z=>(v i*w j) *((1-z^2)^k*a0 k (n9 i.1) z*a0 k (n9 j.1) z))
   fun j _=>e3.mul (hc i j)).trans
   (j7 rfl fun _ _=>m5 _ _)
lemma B0 (N:ℕ) (c:a7 (N+1)) :
  ‖c‖ ^ 2=p7 0 (o2 N c):=by
 have h:=w0 0 N c c;simp only[pow_zero,one_mul,a4,D6,Fin.val_inj,mul_ite,mul_one,
  mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at h
 rw[EuclideanSpace.norm_sq_eq];simp only[norm_eq_abs,sq_abs]
 simpa only[p7,pow_zero,one_mul,a4,sq] using h.symm
lemma w5 (K N:ℕ) :
  a8 (fun c:a7 (N+1)=>m9 K (o2 N c)) :=
 k4 fun k _=>by
  rw[show(fun c=>p7 k (o2 N c))=fun c:a7 (N+1) => ∑ i,∑ j,(c i*c j)*m3 (fun z=>(1-z^2)^k *
    a0 k (n9 i.1) z*a0 k (n9 j.1) z) by
   ext c;simpa only[p7,sq,mul_assoc] using w0 k N c c]
  exact k4 fun i _=>k4 fun j _ =>((b8 i:a7 (N+1) →L[ℝ] ℝ).contDiff.mul
    (b8 j:a7 (N+1) →L[ℝ] ℝ).contDiff).mul
    e5
lemma v4 (K N:ℕ){c:ℝ → a7 (N+1)}
  {c':a7 (N+1)}{t:ℝ}(hc:b3 c c' t) :
  b3 (fun s=>m9 K (o2 N (c s)))
   (2*∑ k ∈ c4 (K+1),m3 (fun z=>(1-z^2)^k *a0 k (o2 N (c t)) z*a0 k (o2 N c') z)) t:=by
 have h0:∀ i:Fin (N+1),b3 (fun s=>c s i) (c' i) t:=fun i =>
  (b8 i:a7 (N+1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
   t hc
 have hk:∀ k ∈ c4 (K+1),b3 (fun s=>p7 k (o2 N (c s)))
   (2*m3 (fun z=>(1-z^2)^k *a0 k (o2 N (c t)) z*a0 k (o2 N c') z)) t:=fun k _=>by
  let M:Fin (N+1) → Fin (N+1) → ℝ:=fun i j=>m3 (fun z=>(1-z^2)^k *
   a0 k (n9 i.1) z*a0 k (n9 j.1) z)
  rw[show(fun s=>p7 k (o2 N (c s)))=fun s => ∑ i,∑ j,(c s i*c s j)*M i j by
   ext s;simpa only[p7,sq,mul_assoc,M] using w0 k N (c s) (c s)]
  refine(k3 fun i _=>k3 fun j _ =>((h0 i).mul (h0 j)).mul_const (M i j)).congr_deriv ?_
  rw[w0 k N (c t) c'];change ∑ i,∑ j,(c' i*c t j+c t i*c' j)*M i j=2*∑ i,∑ j,c t i*c' j*M i j
  simp_rw[add_mul,Finset.sum_add_distrib];rw[two_mul,Finset.sum_comm]
  exact congr_arg (·+_) (j7 rfl fun i _=>j7 rfl fun j _=>by
   rw[show M j i=M i j from o5 fun _ _=>by ring];ring)
 simpa only[m9,Finset.mul_sum] using k3 hk
lemma x9 {E E':ℝ → ℝ}{C T:ℝ}(hT:0≤ T)
  (hd:∀ s ∈ Icc 0 T,b3 E (E' s) s) (h2:∀ s ∈ Icc 0 T,E' s≤ C*(E s+1)) :
  ∀ t ∈ Icc 0 T,E t+1≤(E 0+1)*exp (C*t):=by
 let _:=hT;intro t ht;let q:ℝ → ℝ:=fun s=>exp (-C*s)*(E s+1)
 have h1:∀ s ∈ Icc 0 t,b3 q (exp (-C*s)*(E' s-C*(E s+1))) s:=by
  intro s hs;have he:b3 (fun r=>exp (-C*r)) (exp (-C*s)*(-C)) s:=by
   simpa only[Function.comp_def,mul_one,id_eq] using
    (hasDerivAt_exp (-C*s)).comp s ((l9 s).const_mul (-C))
  exact(he.mul ((hd s ⟨hs.1,hs.2.trans ht.2⟩).add_const 1)).congr_deriv (by ring)
 have h0:q t≤ q 0:=antitoneOn_of_deriv_nonpos (h7 0 t)
  (fun s hs=>(h1 s hs).continuousAt.continuousWithinAt)
  (fun s hs=>(h1 s (interior_subset hs)).differentiableAt.differentiableWithinAt)
  (fun s hs=>by
   have hs':s ∈ Icc 0 t:=interior_subset hs;rw[(h1 s hs').deriv]
   exact mul_nonpos_of_nonneg_of_nonpos (d3 _).le
    (sub_nonpos.mpr (h2 s ⟨hs'.1,hs'.2.trans ht.2⟩)))
  ⟨le_rfl,ht.1⟩ ⟨ht.1,le_rfl⟩ ht.1
 simp only[q,mul_zero,exp_zero,one_mul] at h0
 calc E t+1=exp (C*t)*(exp (-C*t)*(E t+1)):=by
         rw [← mul_assoc,← exp_add];simp
   _≤ exp (C*t)*(E 0+1):=f5 h0 (d3 _).le
   _=(E 0+1)*exp (C*t):=mul_comm _ _
def p0 (b:Bool) (F:ℝ × ℝ → ℝ) (p:ℝ × ℝ):ℝ :=
 fderiv ℝ F p (if b then (0,1) else (1,0))
lemma s8 (b:Bool){U:Set (ℝ × ℝ)}(hU:IsOpen U){F:ℝ × ℝ → ℝ}
  (hF:a9 F U):a9 (p0 b F) U :=
 (o1 hU hF).clm_apply e8
lemma o7 (b:Bool) (k:ℕ){U:Set (ℝ × ℝ)}(hU:IsOpen U){F:ℝ × ℝ → ℝ}
  (hF:a9 F U):a9 ((p0 b)^[k] F) U:=by
 induction k generalizing F with
 | zero=>exact hF
 | succ k ih=>simpa only[Function.iterate_succ_apply] using ih (s8 b hU hF)
lemma E0 {U:Set (ℝ × ℝ)}(hU:IsOpen U){F:ℝ × ℝ → ℝ}
  (hF:a9 F U){p:ℝ × ℝ}(hp:p ∈ U) :
  p0 false (p0 true F) p=p0 true (p0 false F) p:=by
 have h1:b5 (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p :=
  (((o1 hU hF).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
 have h2:∀ v:ℝ × ℝ,fderiv ℝ (fun q=>fderiv ℝ F q v) p =
   ((c8 ℝ v).comp (fderiv ℝ (fderiv ℝ F) p)):=fun v =>
  (((c8 ℝ v).hasFDerivAt.comp p h1)).fderiv
 have h0:=((hF.contDiffAt (hU.mem_nhds hp)).of_le (q4 2)).isSymmSndFDerivAt
  (by norm_num)
 unfold p0;simp only[↓reduceIte,Bool.false_eq_true];rw[h2 (0,1),h2 (1,0)];exact h0.eq (1,0) (0,1)
lemma o9 (m:ℕ){U:Set ℝ}(hU:IsOpen U){F:ℝ × ℝ → ℝ}
  (hF:a9 F (U×ˢuniv)){t:ℝ}(ht:t ∈ U) (z:ℝ) :
  (p0 false)^[m] F (t,z)=a0 m (fun s=>F (s,z)) t:=by
 induction m generalizing F t with
 | zero=>simp
 | succ m ih =>
  have he:deriv (fun s=>F (s,z)) =ᶠ[𝓝 t] fun s=>p0 false F (s,z) :=g3 (hU.mem_nhds ht) fun s hs =>
    (((hF.contDiffAt ((hU.prod g7).mem_nhds ⟨hs,trivial⟩)).differentiableAt
     (by simp)).hasFDerivAt.comp_hasDerivAt s
     ((l9 s).prodMk (m0 s z))).deriv
  rw[j1,ih (s8 false (hU.prod g7) hF) ht,a2,a6 m he]
lemma o8 (k:ℕ){U:Set ℝ}(hU:IsOpen U){F:ℝ × ℝ → ℝ}
  (hF:a9 F (U×ˢuniv)){t:ℝ}(ht:t ∈ U) (z:ℝ) :
  (p0 true)^[k] F (t,z)=a0 k (fun y=>F (t,y)) z:=by
 induction k generalizing F z with
 | zero=>simp
 | succ k ih =>
  have he:deriv (fun y=>F (t,y))=fun y=>p0 true F (t,y):=funext fun y =>
   (((hF.contDiffAt ((hU.prod g7).mem_nhds ⟨ht,trivial⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt y
    ((m0 y t).prodMk (l9 y))).deriv
  rw[j1,ih (s8 true (hU.prod g7) hF) z,a2,he]
lemma q9 (m k:ℕ){U:Set ℝ}(hU:IsOpen U){F:ℝ × ℝ → ℝ}
  (hF:a9 F (U×ˢuniv)){p:ℝ × ℝ}(hp:p ∈ U×ˢ(univ:Set ℝ)) :
  (p0 true)^[k] ((p0 false)^[m] F) p=(p0 false)^[m] ((p0 true)^[k] F) p:=by
 have h1:IsOpen (U×ˢ(univ:Set ℝ)):=hU.prod g7
 have step1:∀ r {G:ℝ × ℝ → ℝ},a9 G (U×ˢuniv) → ∀ q ∈ U×ˢ(univ:Set ℝ),
   p0 false ((p0 true)^[r] G) q=(p0 true)^[r] (p0 false G) q:=by
  intro r;induction r with
  | zero=>intro _ _ _ _;rfl
  | succ r ihr =>
   intro G hG q hq;simp only[Function.iterate_succ_apply']
   have he:p0 false ((p0 true)^[r] G) =ᶠ[𝓝 q] (p0 true)^[r] (p0 false G) :=
    g3 (h1.mem_nhds hq) fun x hx=>ihr hG x hx
   rw[E0 h1 (o7 true r h1 hG) hq]
   exact congr_arg (fun L:ℝ × ℝ →L[ℝ] ℝ => L (0,1)) (he.fderiv_eq (𝕜:=ℝ))
 induction m generalizing F p with
 | zero=>rfl
 | succ m ihm =>
  simp only[Function.iterate_succ_apply];rw[ihm (s8 false h1 hF) hp]
  have he:(p0 true)^[k] (p0 false F) =ᶠ[𝓝 p] p0 false ((p0 true)^[k] F) :=
   g3 (h1.mem_nhds hp) fun q hq=>(step1 k hF q hq).symm
  clear ihm
  have h0:∀ j {A B:ℝ × ℝ → ℝ}{x:ℝ × ℝ},A =ᶠ[𝓝 x] B → (p0 false)^[j] A x=(p0 false)^[j] B x:=by
   intro j;induction j with
   | zero=>intro A B x h;exact h.eq_of_nhds
   | succ j ihj =>
    intro A B x h;simp only[Function.iterate_succ_apply];refine ihj ?_
    rcases eventually_nhds_iff.mp h with⟨V,hV,h2,h3⟩
    exact g3 (h2.mem_nhds h3) fun q hq=>by
     have hq':A =ᶠ[𝓝 q] B:=g3 (h2.mem_nhds hq) fun y hy=>hV y hy;unfold p0;rw[hq'.fderiv_eq]
  exact h0 m he
def A8 (T:ℝ) (m:ℕ) (f:ℕ → ℝ → ℝ → ℝ):Prop :=
 (∀ N,a9 (fun p:ℝ × ℝ => f N p.1 p.2) (d2×ˢuniv)) ∧
 ∀ j≤ m,∃ C:ℝ,0≤ C∧∀ N,∀ t ∈ Icc 0 T,∀ z ∈ I1,
  |a0 j (fun s=>f N s z) t| ≤ C
lemma p1 {T:ℝ}(hT:Icc 0 T ⊆ d2){m:ℕ}{f:ℕ → ℝ → ℝ → ℝ}
  (hf:A8 T m f) (N:ℕ) (z:ℝ):a9 (fun s=>f N s z) (d2) :=
 fun s hs=>let _:=hT
 ((hf.1 N).contDiffAt ((g6.prod g7).mem_nhds ⟨hs,trivial⟩)).comp s
  (f4.prodMk (f3 (c:=z))) |>.contDiffWithinAt
lemma p5 {T:ℝ}(m:ℕ){q:ℝ → ℝ}(hq:a8 q) :
  A8 T m (fun _ _ z=>q z):=by
 obtain ⟨M,hM⟩:=g8.exists_bound_of_continuousOn hq.continuous.continuousOn
 refine⟨fun _=>(hq.comp e7).contDiffOn,fun j _=>⟨max M 0,i6 _ _,fun _ t _ z hz => ?_⟩⟩
 cases j with
 | zero=>exact(d5 (q z)▸hM z hz).trans (i5 _ _)
 | succ r=>rw[o4 (by omega),abs_zero];exact i6 _ _
lemma B6 {T:ℝ}(hT:Icc 0 T ⊆ d2){m:ℕ}{f g:ℕ → ℝ → ℝ → ℝ}
  (hf:A8 T m f) (hg:A8 T m g):A8 T m (fun N s z=>f N s z+g N s z):=by
 refine⟨fun N=>(hf.1 N).add (hg.1 N),fun j hj => ?_⟩
 obtain ⟨C1,h0,h1⟩:=hf.2 j hj;obtain ⟨C2,h2,h3⟩:=hg.2 j hj
 refine⟨C1+C2,i0 h0 h2,fun N t ht z hz => ?_⟩
 rw[r2 j g6 (p1 hT hf N z) (p1 hT hg N z) (hT ht)]
 exact(i8 _ _).trans (add_le_add (h1 N t ht z hz) (h3 N t ht z hz))
lemma C5 {T:ℝ}(hT:Icc 0 T ⊆ d2){m:ℕ}{f g:ℕ → ℝ → ℝ → ℝ}
  (hf:A8 T m f) (hg:A8 T m g):A8 T m (fun N s z=>f N s z-g N s z):=by
 refine⟨fun N=>(hf.1 N).sub (hg.1 N),fun j hj => ?_⟩
 obtain ⟨C1,h0,h1⟩:=hf.2 j hj;obtain ⟨C2,h2,h3⟩:=hg.2 j hj
 refine⟨C1+C2,i0 h0 h2,fun N t ht z hz => ?_⟩
 rw[A3 j g6 (p1 hT hf N z) (p1 hT hg N z) (hT ht)]
 exact(abs_sub _ _).trans (add_le_add (h1 N t ht z hz) (h3 N t ht z hz))
lemma s7 {T:ℝ}(hT:Icc 0 T ⊆ d2){m:ℕ}{f g:ℕ → ℝ → ℝ → ℝ}
  (hf:A8 T m f) (hg:A8 T m g):A8 T m (fun N s z=>f N s z*g N s z):=by
 refine⟨fun N=>(hf.1 N).mul (hg.1 N),fun j hj => ?_⟩
 choose C1 h0 h1 using fun i (hi:i≤ j)=>hf.2 i (hi.trans hj)
 choose C2 h2 h3 using fun i (hi:i≤ j)=>hg.2 i (hi.trans hj)
 let M:=∑ i:Fin (j+1),(Nat.choose j i.1:ℝ)*C1 i.1 (Nat.lt_succ_iff.mp i.2) *
   C2 (j-i.1) (Nat.sub_le j i.1)
 refine⟨M,j8 fun i _=>h9 (h9 (j5 _) (h0 _ _)) (h2 _ _),fun N t ht z hz => ?_⟩
 rw[A2 j g6 (p1 hT hf N z) (p1 hT hg N z) (hT ht),← Fin.sum_univ_eq_sum_range]
 refine(Finset.abs_sum_le_sum_abs _ _).trans (j9 fun i _ => ?_)
 rw[abs_mul,abs_mul,i9 (j5 _),mul_assoc,mul_assoc]
 exact f5 (f7 (h1 i.1 _ N t ht z hz) (h3 (j-i.1) _ N t ht z hz) (i2 _) (h0 _ _)) (j5 _)
lemma D2 {T:ℝ}(hT:Icc 0 T ⊆ d2){m:ℕ}{f:ℕ → ℝ → ℝ → ℝ}
  (hf:A8 T m f):A8 T m (fun N s z=>exp (-f N s z)):=by
 refine⟨fun N=>d6.comp_contDiffOn (hf.1 N).neg,fun j hj => ?_⟩
 choose Cf h4 ha using fun i (hi:i≤ m)=>hf.2 i hi
 let K:=max 1 (∑ i:Fin (m+1),Cf i.1 (Nat.lt_succ_iff.mp i.2));have hb:1≤ K:=i5 _ _
 have h1:∀ i (hi:i≤ m) N,∀ t ∈ Icc 0 T,∀ z ∈ I1,
   |a0 i (fun s=>f N s z) t| ≤ K:=fun i hi N t ht z hz =>
  (ha i hi N t ht z hz).trans ((k1 (f:=fun r:Fin (m+1)=>Cf r.1 (Nat.lt_succ_iff.mp r.2))
   (fun r _=>h4 r.1 _) (k2 ⟨i,by omega⟩)).trans (i6 _ _))
 let M:=exp K*((z3 j).map fun q => |q.1| *K^q.2.length).sum
 have hM:0≤ M:=h9 (d3 _).le (List.sum_nonneg fun y hy=>by
  rcases l1.mp hy with⟨q,_,rfl⟩;positivity)
 refine⟨M,hM,fun N t ht z hz => ?_⟩
 rw[v2 j g6 (p1 hT hf N z) (hT ht),abs_mul,j0 (d3 _)]
 have he:exp (-f N t z)≤ exp K:=exp_le_exp.mpr (by
  have h0:=h1 0 (Nat.zero_le m) N t ht z hz;rw[a4,abs_le] at h0;linarith[h0.1])
 have h2:∀ L:List ℕ,(∀ d ∈ L,d≤ m) →
   |(L.map fun d=>a0 d (fun s=>f N s z) t).prod| ≤ K^L.length:=by
  intro L;induction L with
  | nil=>intro _;simp
  | cons d ds ih =>
   intro hd;simp only[List.map_cons,List.prod_cons,List.length_cons,abs_mul,pow_succ']
   exact f7 (h1 d (hd d k8) N t ht z hz)
    (ih fun e he=>hd e (k9 _ he)) (i2 _) (by linarith)
 have h3:∀ l:List (ℝ × List ℕ),(∀ q ∈ l,∀ d ∈ q.2,d≤ m) →
   |(l.map fun q=>q.1*(q.2.map fun d=>a0 d (fun s=>f N s z) t).prod).sum| ≤
   (l.map fun q => |q.1| *K^q.2.length).sum:=by
  intro l;induction l with
  | nil=>intro _;simp
  | cons q qs ih =>
   intro hq;simp only[List.map_cons,List.sum_cons]
   refine(i8 _ _).trans (add_le_add ?_ (ih fun r hr=>hq r (k9 _ hr)))
   rw[abs_mul];exact f5 (h2 q.2 (hq q k8)) (i2 _)
 exact f7 he (h3 (z3 j) fun q hq d hd=>by
  have:=(D8 j hq).1;have:=r6 hd;omega) (i2 _) (d3 _).le
lemma x1 (r₂:ℝ) (f₀:ℝ → ℝ) (kf:a8 f₀) :
  ∃ (T:ℝ) (gN:ℕ → ℝ → ℝ → ℝ),0< T∧T≤1 ∧(∀ N,a9 (fun p:ℝ × ℝ => gN N p.1 p.2) (d2×ˢuniv)) ∧
   (∀ N,gN N 0=m6 N f₀)∧(∀ N t,a8 (gN N t)) ∧
   (∀ N,∀ t ∈ Icc 0 T,∀ z,b3 (fun s=>gN N s z) (m6 N (p6 r₂ (gN N t)) z) t) ∧
   (∀ m k:ℕ,∃ C:ℝ,0≤ C∧∀ N,∀ t ∈ Icc 0 T,∀ z ∈ I1,
    |a0 k (fun y=>a0 m (fun s=>gN N s y) t) z| ≤ C):=by
 let B:ℝ:=2*(m9 6 f₀+1);have hB:0< B:=by linarith[o0 6 f₀]
 have li:0< B+1:=by linarith
 obtain ⟨C6,lu,ld⟩:=A4 6 le_rfl li li r₂;let T:ℝ:=min 1 (log (3/2)/C6)
 have hf:0< T:=lt_min zero_lt_one (div_pos (log_pos (by norm_num)) lu)
 have hn:T≤1:=min_le_left _ _;have h2:Icc 0 T ⊆ d2:=fun _ ht=>⟨by linarith[ht.1],by linarith[ht.2]⟩
 let χ : ℝ → ℝ:=fun s=>1-smoothTransition (s-(B+1))
 have hχ_cd:a8 χ :=e5.sub (smoothTransition.contDiff.comp (e6.sub e5))
 have hχ_one:∀ s≤ B+1,χ s=1:=fun s hs=>by
  simp[χ,smoothTransition.zero_of_nonpos (show s-(B+1)≤0 by linarith)]
 have hk:∀ {n}(a:Fin n → ℝ) (i:Fin n),(∑ j,a j•(b9 j 1:a7 n)) i=a i:=fun a i=>by
  change (b8 i:a7 _ →L[ℝ] ℝ) _=_;rw[map_sum];simp
 have lj:∀ N:ℕ,∃ c:ℝ → a7 (N+1),(∀ i,c 0 i=m3 (fun z=>n9 i.1 z*f₀ z))∧a9 c (Icc (-1) 2) ∧
   ∀ t ∈ d2,b3 c (∑ i:Fin (N+1),(χ (m9 6 (o2 N (c t))) *
    m3 (fun z=>n9 i.1 z*p6 r₂ (o2 N (c t)) z)) •
     b9 i 1) t:=fun N=>by
  let E:=a7 (N+1);let Φ : E → E:=fun c => ∑ i:Fin (N+1),(χ (m9 6 (o2 N c)) *
   m3 (fun z=>n9 i.1 z*p6 r₂ (o2 N c) z))•b9 i 1
  have ho:∀ k,a8 (fun p:E × ℝ => a0 k (o2 N p.1) p.2):=fun k=>by
   simp_rw[y6]
   exact k4 fun i _ =>(((b8 i:E →L[ℝ] ℝ).contDiff.comp contDiff_fst).mul ((m4 k (q3 i.1)).comp e7))
  have lk:a8 (fun p:E × ℝ => p6 r₂ (o2 N p.1) p.2) :=((d6.comp (by simpa using(ho 0).neg)).mul
    ((((e5.sub (e7.pow 2)).mul (ho 2)).sub ((e5.mul e7).mul (by simpa[a3] using ho 1))).sub
     e5)).add e5
  have hΦ : a8 Φ:=k4 fun i _ =>((hχ_cd.comp (w5 6 N)).mul
    (B1 (((q3 i.1).comp e7).mul lk))).smul e5
  have hx:∀ c:E,sqrt (B+2) < ‖c‖ → Φ c=0:=fun c hc=>by
   have kg:B+2 < ‖c‖ ^ 2:=(d8 (by positivity)).symm.trans_lt
    (sq_lt_sq.mpr (by rwa [i9 (sqrt_nonneg _),i9 (i3 _)]))
   have hE:B+2≤ m9 6 (o2 N c) :=kg.le.trans ((B0 N c).trans_le (p2 (Nat.zero_le 6) _))
   simp[Φ,χ,smoothTransition.one_of_one_le (show 1≤ m9 6 (o2 N c)-(B+1) by
    linarith)]
  obtain ⟨c,ko,kp,kq⟩:=v1 hΦ hx
   (∑ i:Fin (N+1),m3 (fun z=>n9 i.1 z*f₀ z)•b9 i 1)
  exact⟨c,fun i=>ko▸hk _ i,kp,kq⟩
 choose cN lx lg lh using lj
 let gN:ℕ → ℝ → ℝ → ℝ:=fun N t z=>o2 N (cN N t) z
 have hq:∀ N,gN N 0=m6 N f₀:=fun N=>by ext;simp[gN,o2,m6,lx N]
 have h3:∀ k N,a9 (fun p:ℝ × ℝ => a0 k (gN N p.1) p.2)
   (d2×ˢuniv):=fun k N=>by
  simp_rw[gN,y6];exact ContDiffOn.sum fun i _ =>(((b8 i:a7 (N+1) →L[ℝ] ℝ).contDiff.comp_contDiffOn
    (((lg N).mono h5).comp contDiffOn_fst fun p hp=>hp.1)).mul
    ((m4 k (q3 i.1)).comp e7).contDiffOn)
 have hg:∀ N,a9 (fun p:ℝ × ℝ => gN N p.1 p.2) (d2×ˢuniv) :=h3 0
 have ll:∀ N,∀ t ∈ Icc 0 T,m9 6 (gN N t)≤ B:=fun N=>by
  let E:ℝ → ℝ:=fun s=>m9 6 (gN N s);have kw:E 0≤ m9 6 f₀:=by simp only[E,hq N];exact t8 6 N kf
  have lz:b0 E (Icc 0 T):=(w5 6 N).continuous.comp_continuousOn
   ((lg N).continuousOn.mono fun _ hs=>h5 (h2 hs))
  by_contra hnot
  rcases not_forall.mp hnot with⟨t₁,kr⟩
  rcases Classical.not_imp.mp kr with⟨lv,lw⟩
  let S:Set ℝ:=Icc 0 T∩E ⁻¹' Ici B;have lm:S.Nonempty:=⟨t₁,lv,le_of_not_ge lw⟩
  have ka:BddBelow S:=⟨0,fun _ hs=>hs.1.1⟩
  have h4:sInf S ∈ S :=(lz.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem lm ka
  let ts:=sInf S;have hm:0< ts:=lt_of_le_of_ne h4.1.1 fun h0=>by
   have:B≤ E 0:=h0▸h4.2;linarith[o0 6 f₀]
  have ln:∀ s ∈ Ico 0 ts,E s< B:=fun s hs=>lt_of_not_ge fun hge =>
   not_le.mpr hs.2 (csInf_le ka ⟨⟨hs.1,hs.2.le.trans h4.1.2⟩,hge⟩)
  have hr:∀ s ∈ Icc 0 ts,E s≤ B+1:=fun s hs=>by
   rcases eq_or_lt_of_le hs.2 with rfl | hl
   · obtain ⟨δ,hδ,hb⟩:=g0.mp (lz ts h4.1) 1 zero_lt_one
     let u:=max 0 (ts - δ / 2);have hu:u ∈ Ico 0 ts:=⟨i5 _ _,max_lt hm (by linarith)⟩
     have hd:=hb ⟨hu.1,hu.2.le.trans h4.1.2⟩ (by
      rw[d4,abs_lt];exact⟨by linarith[i6 0 (ts - δ / 2)],by linarith[hu.2]⟩)
     rw[d4,abs_lt] at hd;linarith[ln u hu,hd.1]
   · exact(ln s ⟨hs.1,hl⟩).le.trans (by linarith)
  have hgr:=x9 (E:=E) (C:=C6) h4.1.1
   (fun s hs=>v4 6 N (lh N s (h2 ⟨hs.1,hs.2.trans h4.1.2⟩)))
   (fun s hs=>by
    have h1:o2 N (∑ i:Fin (N+1),(χ (E s) *m3 (fun z=>n9 i.1 z*p6 r₂ (gN N s) z))•b9 i 1) =
      m6 N (p6 r₂ (gN N s)):=by
     ext;simp[o2,m6,hk,hχ_one (E s) (hr s hs)]
    rw[h1,j7 rfl fun k _ =>t7 k N (y8 N _) (y1 r₂ (p8 N _))]
    exact ld _ (p8 N _) (hr s hs) ((r3 (by omega) _).trans (hr s hs)))
   ts ⟨h4.1.1,le_rfl⟩
  have lo:exp (C6*ts)≤3/2:=(exp_le_exp.mpr ((f5 (h4.1.2.trans (min_le_right _ _)) lu.le).trans_eq
    (mul_div_cancel₀ _ lu.ne'))).trans_eq (exp_log (by norm_num))
  have kh:(E 0+1)*exp (C6*ts)≤ B/2*(3/2) :=f7 (by linarith) lo (d3 _).le (by positivity)
  have ki:B≤ E ts:=h4.2;linarith
 have hi:∀ N,∀ t ∈ Icc 0 T,b3 (cN N)
   (∑ i:Fin (N+1),m3 (fun z=>n9 i.1 z*p6 r₂ (gN N t) z) • b9 i 1) t:=fun N t ht =>
  (lh N t (h2 ht)).congr_deriv (j7 rfl fun _ _=>by
   change (χ (m9 6 (gN N t))*_)•_=_;rw[hχ_one _ (by linarith[ll N t ht]),one_mul])
 have hy:∀ N,∀ t ∈ Icc 0 T,∀ z,b3 (fun s=>gN N s z)
   (m6 N (p6 r₂ (gN N t)) z) t:=fun N t ht z =>
  k3 fun i _ =>((((b8 i:a7 (N+1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    t (hi N t ht)).congr_deriv (hk _ i)).mul_const (n9 i.1 z))
 have kj:∀ r:ℕ,∃ M:ℝ,0< M∧∀ N,∀ t ∈ Icc 0 T,m9 (r+6) (gN N t)≤ M:=fun r=>by
  induction r with
  | zero=>exact⟨B,hB,ll⟩
  | succ r ihr =>
   obtain ⟨Mp,ks,kt⟩:=ihr;let K:=r+7;obtain ⟨CK,ku,lf⟩:=A4 K (by omega) li ks r₂
   refine⟨(m9 K f₀+1)*exp (CK*T),mul_pos (by linarith[o0 K f₀]) (d3 _),fun N t ht => ?_⟩
   have hgr:=x9 (C:=CK) hf.le
    (fun s hs=>v4 K N (hi N s hs))
    (fun s hs=>by
     rw[show o2 N (∑ i:Fin (N+1),m3 (fun z=>n9 i.1 z*p6 r₂ (gN N s) z) •
       b9 i 1)=m6 N (p6 r₂ (gN N s)) by
       ext;simp[o2,m6,hk],
      j7 rfl fun k _ =>t7 k N (y8 N _) (y1 r₂ (p8 N _))]
     exact lf _ (p8 N _) ((ll N s hs).trans (by linarith)) (kt N s hs)) t ht
   have h0:m9 K (gN N 0)≤ m9 K f₀:=by rw[hq N];exact t8 K N kf
   linarith[f7 (show m9 K (gN N 0)+1≤ m9 K f₀+1 by linarith)
    (exp_le_exp.mpr (f5 ht.2 ku.le)) (d3 _).le
    (by linarith[o0 K f₀])]
 have he:∀ m k N,∀ t ∈ d2,∀ z,a0 k (fun y=>a0 m (fun s=>gN N s y) t) z =
   a0 m (fun s=>a0 k (gN N s) z) t:=fun m k N t ht z=>by
  have h1:=q9 m k g6 (hg N) (p:=(t,z)) ⟨ht,trivial⟩
  rw[o8 k g6 (o7 false m (g6.prod g7) (hg N)) ht z,
   show(fun y=>(p0 false)^[m] _ (t,y))=fun y=>a0 m (fun s=>gN N s y) t
    from funext fun y=>o9 m g6 (hg N) ht y,
   o9 m g6
    (o7 true k (g6.prod g7) (hg N)) ht z,
   a6 m (g3 (g6.mem_nhds ht) fun s hs =>o8 k g6 (hg N) hs z)] at h1
  exact h1
 have lp:∀ m k:ℕ,A8 T m (fun N s z=>a0 k (gN N s) z):=fun m=>by
  induction m with
  | zero =>
   intro k;obtain ⟨M,_,kv⟩:=kj (2*k+2);refine⟨h3 k,fun j hj=>⟨5*(2:ℝ)^k*sqrt M,by positivity,
    fun N t ht z hz => ?_⟩⟩
   obtain rfl:j=0:=by omega
   exact(x7 k (p8 N _) hz).trans (f5 (d9 ((r3 (by omega) _).trans (kv N t ht))) (by positivity))
  | succ m ihm =>
   have ha:∀ N,a9 (fun p:ℝ × ℝ => p6 r₂ (gN N p.1) p.2)
     (d2×ˢuniv):=fun N =>
    ((d6.comp_contDiffOn (hg N).neg).mul ((((e8.sub (contDiffOn_snd.pow 2)).mul (h3 2 N)).sub
      ((e8.mul contDiffOn_snd).mul (by simpa[a3] using h3 1 N))).sub e8)).add
     e8
   have la:A8 T m (fun N s z=>exp (-gN N s z)):=D2 h2 (ihm 0)
   have lq:∀ i,A8 T m (fun N s z =>a0 i (fun y=>exp (-gN N s y)) z):=fun i=>by
    have kk:∀ L:List ℕ,A8 T m (fun N s z =>(L.map fun d=>a0 d (gN N s) z).prod):=fun L=>by
     induction L with
     | nil=>simpa using p5 m (q:=fun _=>1) e5
     | cons d ds ih=>simpa using s7 h2 (ihm d) ih
    have kl:∀ l:List (ℝ × List ℕ),A8 T m (fun N s z =>
      (l.map fun q=>q.1*(q.2.map fun d=>a0 d (gN N s) z).prod).sum):=by
     intro l;induction l with
     | nil=>simpa using p5 m (q:=fun _=>0) e5
     | cons q qs ih =>
      simpa only[List.map_cons,List.sum_cons] using B6 h2
       (s7 h2 (p5 m (q:=fun _=>q.1) e5) (kk q.2)) ih
    simpa only[show(fun N s z=>a0 i (fun y=>exp (-gN N s y)) z)=_ from
     funext fun N=>funext fun s=>funext (z2 i (p8 N _))] using
     s7 h2 la (kl (z3 i))
   have lb:∀ i,A8 T m (fun N s z =>a0 i (fun y=>y3 (gN N s) y-2) z):=fun i=>by
    have kb:A8 T m (fun N s z=>a0 i (y3 (gN N s)) z):=by
     rw[show(fun N s z=>a0 i (y3 (gN N s)) z)=fun N s z =>(1-z^2)*a0 (i+2) (gN N s) z -
      (2*((i:ℝ)+1)*z)*a0 (i+1) (gN N s) z -
      ((i:ℝ)*((i:ℝ)+1))*a0 i (gN N s) z by
      ext N s z;exact z9 i (p8 N _) z]
     exact C5 h2 (C5 h2 (s7 h2 (p5 m (e5.sub (e6.pow 2))) (ihm (i+2)))
      (s7 h2 (p5 m (e5.mul e6)) (ihm (i+1))))
      (s7 h2 (p5 m e5) (ihm i))
    cases i with
    | zero=>exact C5 h2 kb (p5 m e5)
    | succ i' =>
     convert kb using 1;ext N s z
     rw[congr_fun (u9 (i'+1) (t9 (p8 N _)) e5) z,o4 (by omega),sub_zero]
   have hv:∀ r,∃ Cr:ℝ,0≤ Cr∧∀ N,∀ t ∈ Icc 0 T,∀ z ∈ I1,
     |a0 m (fun s=>a0 r (p6 r₂ (gN N s)) z) t| ≤ Cr:=fun r=>by
    have km:∀ n,A8 T m (fun N s z => ∑ i ∈ c4 n,(Nat.choose r i:ℝ) *
      a0 i (fun y=>exp (-gN N s y)) z *a0 (r-i) (fun y=>y3 (gN N s) y-2) z):=fun n=>by
     induction n with
     | zero=>simpa using p5 m (q:=fun _=>0) e5
     | succ n ihn =>
      convert B6 h2 ihn (s7 h2 (p5 m e5) (s7 h2 (lq n) (lb (r-n)))) using 1
      ext;rw[j3,mul_assoc]
    refine(show A8 T m (fun N s z=>a0 r (p6 r₂ (gN N s)) z) from ?_).2 m le_rfl
    cases r with
    | zero=>exact B6 h2 (s7 h2 la (lb 0)) (p5 m e5)
    | succ r' =>
     convert km (r'+2) using 1;ext N s z
     have kc:a8 (fun y=>exp (-gN N s y)) :=d6.comp (p8 N _).neg
     have kd:a8 (fun y=>y3 (gN N s) y-2) :=(t9 (p8 N _)).sub e5
     exact(r2 (r'+1) g7 (kc.mul kd).contDiffOn e8
      trivial).trans (by rw[o4 (by omega),add_zero,D7 (r'+1) kc kd z])
   choose Cr kx ly using hv
   intro k;refine⟨h3 k,fun j hj => ?_⟩
   rcases lt_or_eq_of_le hj with ln | rfl
   · exact(ihm k).2 j (by omega)
   · let Ct:=5*(2:ℝ)^k*sqrt (∑ r ∈ c4 (2*k+3),2*Cr r^2)
     refine⟨Ct,by positivity,fun N t ht z hz => ?_⟩
     have lr:∀ s ∈ Ioo 0 T,
       |a0 (m+1) (fun τ => a0 k (gN N τ) z) s| ≤ Ct:=fun s hs=>by
      have hh:s ∈ d2:=h2 ⟨hs.1.le,hs.2.le⟩
      let Fm:ℝ → ℝ:=fun y=>a0 m (fun τ => p6 r₂ (gN N τ) y) s;have ke:a8 Fm:=by
       rw[show Fm=fun y=>(p0 false)^[m] (fun p=>p6 r₂ (gN N p.1) p.2) (s,y) from
        funext fun y=>(o9 m g6 (ha N) hh y).symm]
       exact contDiff_iff_contDiffAt.mpr fun y =>((o7 false m (g6.prod g7) (ha N)).contDiffAt
         ((g6.prod g7).mem_nhds ⟨hh,trivial⟩)).comp y
         (f3.prodMk f4)
      rw [← he (m+1) k N s hh z,show(fun y =>
       a0 (m+1) (fun τ => gN N τ y) s)=m6 N Fm from funext fun y=>by
       rw[a2,a6 m (g3 (Ioo_mem_nhds hs.1 hs.2) fun τ hτ =>
         (hy N τ ⟨hτ.1.le,hτ.2.le⟩ y).deriv)];unfold m6
       have ls:∀ i:Fin (N+1),a9
         (fun p:ℝ × ℝ => n9 i.1 p.2*p6 r₂ (gN N p.1) p.2) (d2×ˢuniv) :=
        fun i=>((q3 i.1).comp e7).contDiffOn.mul (ha N)
       simp_rw[mul_comm (m3 _) (n9 _ y)];rw[A1 m c6 g6 _ (fun i _=>e8.mul (v0 g6 (ls i))) hh]
       refine j7 rfl fun i _ => ?_
       rw[t3 m _ g6 (v0 g6 (ls i)) hh,A6 m g6 (ls i) hh]
       exact congr_arg (n9 i.1 y*·) (o5 fun w _=>t3 m (n9 i.1 w)
        g6 (f:=fun τ => p6 r₂ (gN N τ) w)
        (fun τ hτ => (((ha N).contDiffAt ((g6.prod g7).mem_nhds
         ⟨hτ,trivial⟩)).comp τ (f4.prodMk f3)).contDiffWithinAt)
        hh)]
      refine(x7 k (q8 N Fm) hz).trans (f5 (d9 ((t8 (2*k+2) N ke).trans
        (j9 fun r _ => ?_))) (by positivity))
      refine(n4 (u3 r r ke) e3 fun w hw => ?_).trans_eq
       (n3 _)
      have kn:a0 r Fm w =a0 m (fun τ => a0 r (p6 r₂ (gN N τ)) w) s:=by
       rw[show Fm=fun y=>(p0 false)^[m] _ (s,y) from funext fun y =>(o9 m g6 (ha N) hh y).symm,
        ← o8 r g6
         (o7 false m (g6.prod g7) (ha N)) hh w,
        q9 m r g6 (ha N) (p:=(s,w)) ⟨hh,trivial⟩,
        a6 m (g3 (g6.mem_nhds hh) fun τ hτ => (o8 r g6 (ha N) hτ w).symm),
        o9 m g6
         (o7 true r (g6.prod g7) (ha N)) hh w]
      rw[kn];exact(f7 (pow_le_one₀ (n0 hw) (v5 w)) (by
       rw [← sq_abs];exact f8 (i2 _) (ly r N s ⟨hs.1.le,hs.2.le⟩ w hw) 2)
       (h8 _) i4).trans_eq (one_mul _)
     have lc:b0 (fun s =>
       |a0 (m+1) (fun τ => a0 k (gN N τ) z) s|) (Icc 0 T) :=
      ((u6 (m+1) g6 fun s hs =>(((h3 k N).contDiffAt ((g6.prod g7).mem_nhds ⟨hs,trivial⟩)).comp
        s (f4.prodMk f3)).contDiffWithinAt).continuousOn.mono
       h2).abs
     exact(closure_minimal (fun s hs=>And.intro (h5 hs) (lr s hs))
      (lc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      (by rwa [closure_Ioo hf.ne])).2
 refine⟨T,gN,hf,hn,hg,hq,fun N t=>p8 N _,hy,fun m k => ?_⟩
 obtain ⟨C,hC,hb⟩:=(lp m k).2 m le_rfl
 exact⟨C,hC,fun N t ht z hz=>by rw[he m k N t (h2 ht) z];exact hb N t ht z hz⟩
abbrev E2:Type:=ℝ × ℝ
def e2 (b:Bool):E2:=if b then (0,1) else (1,0)
lemma s9:∀ (d:ℕ) (M:E2 [×d]→L[ℝ] ℝ),
  ‖M‖ ≤ (2:ℝ)^d*∑ w:Fin d → Bool,|M (fun i=>e2 (w i))|
 | 0,M=>by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have h1:∏ i:Fin 0,‖v i‖ = 1:=Finset.prod_empty;rw[pow_zero,one_mul,h1,mul_one,d5]
  have hv:v=fun i=>e2 ((Fin.elim0:Fin 0 → Bool) i):=funext fun i=>Fin.elim0 i
  rw[hv];exact k1 (f:=fun w:Fin 0 → Bool => |M (fun i=>e2 (w i))|)
   (fun _ _=>i2 _) (k2 Fin.elim0)
 | d+1,M=>by
  let cL:=c9 (fun _:Fin (d+1)=>E2) ℝ;rw [← cL.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv:v=v.1•e2 false+v.2•e2 true:=by ext <;> simp[e2]
  have h4:|v.1| ≤ ‖v‖:=i5 _ _;have ha:|v.2| ≤ ‖v‖:=i6 _ _
  have h0:‖cL M v‖ ≤ ‖v‖*(‖cL M (e2 false)‖+‖cL M (e2 true)‖):=by
   conv_lhs=>rw[hv]
   rw[map_add,map_smul,map_smul]
   calc ‖v.1•cL M (e2 false)+v.2•cL M (e2 true)‖
          ≤ |v.1| *‖cL M (e2 false)‖+|v.2| *‖cL M (e2 true)‖:=by
           simpa[norm_smul,norm_eq_abs] using norm_add_le
            (v.1•cL M (e2 false)) (v.2•cL M (e2 true))
     _ ≤ ‖v‖*‖cL M (e2 false)‖+‖v‖*‖cL M (e2 true)‖ :=
           add_le_add (f6 h4 (i3 _))
            (f6 ha (i3 _))
     _ = ‖v‖*(‖cL M (e2 false)‖+‖cL M (e2 true)‖):=by ring
  have hc:=s9 d (cL M (e2 false));have hd:=s9 d (cL M (e2 true))
  have h2:(∑ w:Fin d → Bool,|cL M (e2 false) (fun i=>e2 (w i))|) +
    (∑ w:Fin d → Bool,|cL M (e2 true) (fun i=>e2 (w i))|) ≤
    2*∑ u:Fin (d+1) → Bool,|M (fun i=>e2 (u i))|:=by
   have h3:∀ b:Bool,(∑ w:Fin d → Bool,|cL M (e2 b) (fun i=>e2 (w i))|) ≤
     ∑ u:Fin (d+1) → Bool,|M (fun i=>e2 (u i))|:=fun b=>by
    let emb:(Fin d → Bool) ↪ (Fin (d+1) → Bool) :=
     ⟨fun w=>Fin.cons b w,fun w1 w2 h=>funext fun i=>by
      simpa only[Fin.cons_succ] using congr_fun h i.succ⟩
    have hb:∀ w:Fin d → Bool,cL M (e2 b) (fun i=>e2 (w i)) =M (fun i=>e2 (emb w i)):=fun w=>by
     change M (Fin.cons (e2 b) (fun i=>e2 (w i)))=_
     exact congr_arg M (funext fun i=>Fin.cases rfl (fun _=>rfl) i)
    simp_rw[hb];let F0:(Fin (d+1) → Bool) → ℝ:=fun u => |M (fun i=>e2 (u i))|
    change ∑ w:Fin d → Bool,F0 (emb w) ≤ ∑ u:Fin (d+1) → Bool,F0 u;rw [← Finset.sum_map c6 emb]
    exact Finset.sum_le_univ_sum_of_nonneg fun _=>i2 _
   linarith[h3 false,h3 true]
  calc ‖cL M v‖ ≤ ‖v‖*((2:ℝ)^d *
          ((∑ w:Fin d → Bool,|cL M (e2 false) (fun i=>e2 (w i))|) +
           (∑ w:Fin d → Bool,|cL M (e2 true) (fun i=>e2 (w i))|))) :=
          h0.trans (f5 (by linarith) (i3 v))
    _ ≤ ‖v‖*((2:ℝ)^d*(2*∑ u:Fin (d+1) → Bool,|M (fun i=>e2 (u i))|)) :=
          f5 (f5 h2 (by positivity))
           (i3 v)
    _=(2:ℝ)^(d+1)*(∑ u:Fin (d+1) → Bool,|M (fun i=>e2 (u i))|)*‖v‖:=by
          rw[pow_succ];ring
lemma E5 {A B C:Type*} [NormedAddCommGroup A][NormedSpace ℝ A]
  [NormedAddCommGroup B][NormedSpace ℝ B][NormedAddCommGroup C][NormedSpace ℝ C]
  (L:B →L[ℝ] C){g:A → B}{x:A}(hg:DifferentiableAt ℝ g x) :
  fderiv ℝ (L∘g) x=L.comp (fderiv ℝ g x) :=
 (L.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
lemma x3:∀ (d:ℕ) (w:Fin d → Bool){F:E2 → ℝ},a9 F (d2×ˢuniv) → {p:E2} →
  p ∈ d2×ˢ(univ:Set ℝ) →
  ∃ m k:ℕ,m+k=d∧iteratedFDeriv ℝ d F p (fun i=>e2 (w i)) =(p0 true)^[k] ((p0 false)^[m] F) p
 | 0,_,_,_,_,_=>⟨0,0,rfl,by simp⟩
 | d+1,w,F,hF,p,hp=>by
  let b:=w 0;let w':Fin d → Bool:=fun i=>w i.succ;have h3:IsOpen (d2×ˢ(univ:Set ℝ)):=g6.prod g7
  obtain ⟨m,k,hk,hh⟩:=x3 d w' (s8 b h3 hF) hp
  have h4:iteratedFDeriv ℝ (d+1) F p (fun i=>e2 (w i)) =
    iteratedFDeriv ℝ d (p0 b F) p (fun i=>e2 (w' i)):=by
   have hg:(fun i:Fin (d+1)=>e2 (w i))=Fin.cons (e2 b) (fun i=>e2 (w' i)) :=
    funext fun i=>Fin.cases rfl (fun _=>rfl) i
   rw[hg,l8];have h1:fderiv ℝ (iteratedFDeriv ℝ d F) p (e2 b) =iteratedFDeriv ℝ d (p0 b F) p:=by
    clear hg hh hk m k w';induction d generalizing F p with
    | zero =>
     ext x
     have hi:=((hF.contDiffAt (h3.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
     let L0:ℝ →L[ℝ] (E2 [×0]→L[ℝ] ℝ) :=(d1 E2 ℝ).symm.toLinearIsometry.toContinuousLinearMap
     have h0:b5 (iteratedFDeriv ℝ 0 F) (L0.comp (fderiv ℝ F p)) p :=L0.hasFDerivAt.comp p hi
     rw[h0.fderiv];rfl
    | succ n ihn =>
     let cR:(E2 [×(n+1)]→L[ℝ] ℝ) →L[ℝ] (E2 →L[ℝ] (E2 [×n]→L[ℝ] ℝ)) :=(c9
       (fun _:Fin (n+1)=>E2) ℝ).toLinearIsometry.toContinuousLinearMap
     refine(c9 (fun _:Fin (n+1)=>E2) ℝ).injective ?_
     have hc:DifferentiableAt ℝ (iteratedFDeriv ℝ (n+1) F) p :=
      (((hF.contDiffAt (h3.mem_nhds hp)).iteratedFDeriv_right (m:=(1:b7)) (i:=n+1) (by
        rw[show((1:b7)+((n+1:ℕ):b7)) =((1+(n+1):ℕ):b7) by norm_cast]
        exact q4 _)).differentiableAt one_ne_zero)
     have hj:cR (fderiv ℝ (iteratedFDeriv ℝ (n+1) F) p (e2 b)) =
       fderiv ℝ (cR∘iteratedFDeriv ℝ (n+1) F) p (e2 b):=by
      rw[E5 (C:=E2 →L[ℝ] (E2 [×n]→L[ℝ] ℝ)) cR hc];rfl
     have hd:cR∘iteratedFDeriv ℝ (n+1) F=fderiv ℝ (iteratedFDeriv ℝ n F) :=
      funext fun q=>(congr_fun (fderiv_iteratedFDeriv (f:=F) (n:=n)) q).symm
     change cR ((fderiv ℝ (iteratedFDeriv ℝ (n+1) F) p) (e2 b))=_;rw[hj,hd]
     refine ContinuousLinearMap.ext fun v=>ContinuousMultilinearMap.ext fun m' => ?_
     have ha:ContDiffAt ℝ (2:b7) (iteratedFDeriv ℝ n F) p :=
      (hF.contDiffAt (h3.mem_nhds hp)).iteratedFDeriv_right (m:=(2:b7))
       (i:=n) (by
        rw[show((2:b7)+(n:ℕ))=((2+n:ℕ):b7) by norm_cast]
        exact q4 _)
     have hb:DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ n F)) p :=
      (ha.fderiv_right (m:=(1:b7)) (by norm_num)).differentiableAt one_ne_zero
     have he:(fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n F)) p (e2 b)) v =
       (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n F)) p v) (e2 b) :=
      (ha.isSymmSndFDerivAt (by norm_num)).eq (e2 b) v
     rw[he];let evb:(E2 →L[ℝ] (E2 [×n]→L[ℝ] ℝ)) →L[ℝ] (E2 [×n]→L[ℝ] ℝ) :=c8 (E2 [×n]→L[ℝ] ℝ) (e2 b)
     have hf:(fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n F)) p v) (e2 b) =
       fderiv ℝ (evb∘fderiv ℝ (iteratedFDeriv ℝ n F)) p v:=by
      rw[E5 (A:=E2) (B:=E2 →L[ℝ] (E2 [×n]→L[ℝ] ℝ)) (C:=E2 [×n]→L[ℝ] ℝ) evb hb];rfl
     have h2:evb∘fderiv ℝ (iteratedFDeriv ℝ n F) =ᶠ[𝓝 p]
       iteratedFDeriv ℝ n (p0 b F) :=
      g3 (h3.mem_nhds hp) fun q hq=>ihn (fun _=>b) F hF q hq
     rw[hf,h2.fderiv_eq];change (fderiv ℝ (iteratedFDeriv ℝ n (p0 b F)) p v) m' =
      iteratedFDeriv ℝ (n+1) (p0 b F) p (Fin.cons v m')
     rw[l8];rfl
   change (fderiv ℝ (iteratedFDeriv ℝ d F) p (e2 b)) (fun i=>e2 (w' i))=_;rw[h1]
  rw[h4,hh];cases b with
  | false=>exact⟨m+1,k,by omega,by simp[Function.iterate_succ_apply]⟩
  | true =>
   refine⟨m,k+1,by omega,?_⟩
   rw[q9 m k g6 (s8 true h3 hF) hp,q9 m (k+1) g6 hF hp,j1]
lemma w7:∀ d:ℕ,b6 (E2 [×d]→L[ℝ] ℝ)
 | 0=>(d1 E2 ℝ).symm.toLinearEquiv.finiteDimensional
 | d+1 =>
  have:b6 (E2 [×d]→L[ℝ] ℝ):=w7 d
  (c9 (fun _:Fin (d+1)=>E2) ℝ).symm.toLinearEquiv.finiteDimensional
lemma s3 {F:E2 → ℝ}{p:E2}(hF:ContDiffAt ℝ ∞ F p) (d:ℕ) :
  ContDiffAt ℝ (1:b7) (iteratedFDeriv ℝ d F) p :=
 hF.iteratedFDeriv_right (m:=(1:b7)) (i:=d) (by
  rw[show((1:b7)+(d:ℕ))=((1+d:ℕ):b7) by norm_cast]
  exact q4 _)
lemma z8 (d:ℕ){T:ℝ}(hT:Icc 0 T ⊆ d2){wN:ℕ → E2 → ℝ}
  (hb:∀ N,a9 (wN N) (d2×ˢuniv)){K0 K1:ℝ}(hi:0≤ K1)
  (hf:∀ N,∀ p ∈ Icc 0 T×ˢI1,‖iteratedFDeriv ℝ d (wN N) p‖ ≤ K0)
  (hg:∀ N,∀ p ∈ Icc 0 T×ˢI1,‖iteratedFDeriv ℝ (d+1) (wN N) p‖ ≤ K1)
  (φ : ℕ → ℕ) :
  ∃ (ψ : ℕ → ℕ) (G:E2 → E2 [×d]→L[ℝ] ℝ),StrictMono ψ ∧
   TendstoUniformlyOn (fun k=>iteratedFDeriv ℝ d (wN (φ (ψ k)))) G atTop (Icc 0 T×ˢI1) ∧
   b0 G (Icc 0 T×ˢI1):=by
 have:b6 (E2 [×d]→L[ℝ] ℝ):=w7 d
 have:ProperSpace (E2 [×d]→L[ℝ] ℝ):=FiniteDimensional.proper ℝ (E2 [×d]→L[ℝ] ℝ)
 let Q:Set E2:=Icc 0 T×ˢI1;have:CompactSpace Q:=isCompact_iff_compactSpace.mp (g8.prod g8)
 have hc:Convex ℝ Q:=(h7 0 T).prod (h7 (-1) 1)
 have h0:∀ N,b0 (iteratedFDeriv ℝ d (wN N)) Q:=fun N p hp =>
  (s3 ((hb N).contDiffAt ((g6.prod g7).mem_nhds
   ⟨hT hp.1,trivial⟩)) d).continuousAt.continuousWithinAt
 have h4:∀ N,∀ p ∈ Q,∀ q ∈ Q,
   ‖iteratedFDeriv ℝ d (wN N) p-iteratedFDeriv ℝ d (wN N) q‖ ≤ K1*‖p-q‖ :=
  fun N p hp q hq=>hc.norm_image_sub_le_of_norm_fderiv_le
   (fun z hz=>(s3 ((hb N).contDiffAt ((g6.prod g7).mem_nhds ⟨hT hz.1,trivial⟩)) d).differentiableAt
    one_ne_zero)
   (fun z hz=>by rw[norm_fderiv_iteratedFDeriv];exact hg N z hz) hq hp
 let BCF:Type:=BoundedContinuousFunction Q (E2 [×d]→L[ℝ] ℝ)
 let seq:ℕ → BCF:=fun k=>BoundedContinuousFunction.mkOfCompact
  ⟨fun q:Q=>iteratedFDeriv ℝ d (wN (φ k)) q.1,
   (h0 (φ k)).comp_continuous continuous_subtype_val fun q=>q.2⟩
 have h2:Equicontinuous (fun a:range seq=>(a.1:Q → E2 [×d]→L[ℝ] ℝ)):=by
  intro q0;rw[Metric.equicontinuousAt_iff];intro ε hε
  refine⟨ε / (K1+1),div_pos hε (by linarith),fun q hq ⟨_,k,rfl⟩ => ?_⟩
  have hd:‖q.1-q0.1‖ < ε / (K1+1):=by rwa [Subtype.dist_eq,dist_eq_norm] at hq
  rw[dist_comm,dist_eq_norm]
  calc ‖iteratedFDeriv ℝ d (wN (φ k)) q.1-iteratedFDeriv ℝ d (wN (φ k)) q0.1‖
         ≤ K1*‖q.1-q0.1‖:=h4 (φ k) q.1 q.2 q0.1 q0.2
    _≤(K1+1)*‖q.1-q0.1‖:=by nlinarith[i3 (q.1-q0.1)]
    _<(K1+1)*(ε / (K1+1)):=mul_lt_mul_of_pos_left hd (by linarith)
    _ = ε:=mul_div_cancel₀ ε (by linarith)
 have h3:IsCompact (closure (range seq)) :=
  BoundedContinuousFunction.arzela_ascoli _ (g9 0 K0) (range seq)
   (by rintro _ q ⟨k,rfl⟩;rw[Metric.mem_closedBall,dist_zero_right];exact hf (φ k) q.1 q.2)
   h2
 have:FirstCountableTopology BCF:=UniformSpace.firstCountableTopology BCF
 obtain ⟨g,_,ψ,hψ,ha⟩:=h3.tendsto_subseq fun k=>subset_closure (mem_range_self k)
 classical
 let G:E2 → E2 [×d]→L[ℝ] ℝ:=fun p=>if hp:p ∈ Q then g ⟨p,hp⟩ else 0
 have h1:TendstoUniformlyOn (fun k=>iteratedFDeriv ℝ d (wN (φ (ψ k)))) G atTop Q:=by
  rw[f9];intro ε hε;rcases g5.mp (Metric.tendsto_nhds.mp ha ε hε) with⟨N₀,hh⟩
  refine g5.mpr ⟨N₀,fun k hk p hp => ?_⟩
  simp only[G,dif_pos hp];rw[dist_comm]
  have he:dist (seq (ψ k) ⟨p,hp⟩) (g ⟨p,hp⟩)≤ dist (seq (ψ k)) g :=
   BoundedContinuousFunction.dist_coe_le_dist (⟨p,hp⟩ : Q)
  exact lt_of_le_of_lt he (hh k hk)
 exact⟨ψ,G,hψ,h1,h1.continuousOn (g4 fun k=>h0 (φ (ψ k))).frequently⟩
lemma B5 {F:Type*} [NormedAddCommGroup F][NormedSpace ℝ F]
  {Q:Set E2}(hQ:Convex ℝ Q){fn:ℕ → E2 → F}{gn:ℕ → E2 → E2 →L[ℝ] F}
  {f:E2 → F}{g:E2 → E2 →L[ℝ] F}(he:TendstoUniformlyOn fn f atTop Q)
  (hf:TendstoUniformlyOn gn g atTop Q)
  (hd:∀ n,∀ p ∈ Q,HasFDerivWithinAt (fn n) (gn n p) Q p)
  (hh:b0 g Q){p:E2}(hp:p ∈ Q):HasFDerivWithinAt f (g p) Q p:=by
 rw[hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff];intro ε hε
 obtain ⟨δ,hδ,h4⟩:=g0.mp (hh p hp) (ε / 2) (half_pos hε);rw[eventually_nhdsWithin_iff]
 refine Metric.eventually_nhds_iff.mpr ⟨δ,hδ,fun q hqd hqQ => ?_⟩
 have ha:∀ᶠ n in atTop,‖fn n q-fn n p-gn n p (q-p)‖ ≤ ε*‖q-p‖:=by
  refine(f9.mp hf (ε / 4) (by linarith)).mono fun n hn => ?_
  have h0:segment ℝ p q ⊆ Q:=hQ.segment_subset hp hqQ
  have hc:fn n q-fn n p-gn n p (q-p) =(fun z=>fn n z-gn n p z) q-(fun z=>fn n z-gn n p z) p:=by
   simp only[map_sub];abel
  rw[hc];refine(convex_segment p q).norm_image_sub_le_of_norm_hasFDerivWithin_le
   (fun z hz=>((hd n z (h0 hz)).sub (gn n p).hasFDerivWithinAt).mono h0)
   (fun z hz => ?_) (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  have hg:dist z p < δ:=by
   rcases hz with⟨a,b,_,hb,hi,rfl⟩
   calc dist (a•p+b•q) p
          = ‖(a•p+b•q)-(a+b)•p‖:=by rw[dist_eq_norm,hi,one_smul]
     _ = ‖b•(q-p)‖:=by congr 1;rw[add_smul,smul_sub];abel
     _=b*‖q-p‖:=by rw[norm_smul,d5,i9 hb]
     _≤1*‖q-p‖:=f6 (by linarith) (i3 _)
     _ < δ:=by rwa [one_mul,← dist_eq_norm]
  have h1:‖gn n z-g z‖ < ε / 4:=by simpa[dist_eq_norm,norm_sub_rev] using hn z (h0 hz)
  have h2:‖g z-g p‖ < ε / 2:=by simpa[dist_eq_norm] using h4 (h0 hz) hg
  have h3:‖g p-gn n p‖ < ε / 4:=by simpa[dist_eq_norm] using hn p hp
  have ht:‖gn n z-gn n p‖ ≤ ‖gn n z-g z‖+‖g z-g p‖+‖g p-gn n p‖ :=
   calc ‖gn n z-gn n p‖ = ‖(gn n z-g z)+(g z-g p)+(g p-gn n p)‖:=by congr 1;abel
     _ ≤ ‖(gn n z-g z)+(g z-g p)‖+‖g p-gn n p‖:=norm_add_le _ _
     _≤_:=add_le_add_left (norm_add_le _ _) _
  linarith
 exact le_of_tendsto ((((he.tendsto_at hqQ).sub (he.tendsto_at hp)).sub
  (((c8 F (q-p)).continuous.tendsto (g p)).comp (hf.tendsto_at hp))).norm) ha
lemma r8 {fn gn:ℕ → ℝ → ℝ}{f g:ℝ → ℝ}(hf:b0 f I1)
  (hg:b0 g I1) (ha:TendstoUniformlyOn fn f atTop I1)
  (hb:TendstoUniformlyOn gn g atTop I1) :
  TendstoUniformlyOn (fun k z=>fn k z*gn k z) (fun z=>f z*g z) atTop I1:=by
 obtain ⟨Mf,hc⟩:=g8.exists_bound_of_continuousOn hf
 obtain ⟨Mg,hd⟩:=g8.exists_bound_of_continuousOn hg;let M:=max 1 (max Mf Mg)+1;have h1:0< M:=by
  have:(1:ℝ)≤ max 1 (max Mf Mg):=i5 _ _;linarith
 rw[f9];intro ε hε;let η:=min 1 (ε / (3*M))
 have hη : 0 < η:=lt_min zero_lt_one (div_pos hε (by positivity))
 refine((f9.mp ha η hη).and (f9.mp hb η hη)).mono fun k ⟨hkf,hkg⟩ z hz => ?_
 have he:|f z| ≤ M-1:=by
  have:M-1=max 1 (max Mf Mg):=by simp[M]
  rw[this];exact(d5 (f z)▸hc z hz).trans ((i5 Mf Mg).trans (i6 1 _))
 have h2:|g z| ≤ M:=((d5 (g z)▸hd z hz).trans ((i6 Mf Mg).trans (i6 1 _))).trans (by linarith)
 have h3:|fn k z-f z| < η:=by simpa[dist_eq,abs_sub_comm] using hkf z hz
 have h4:|gn k z-g z| < η:=by simpa[dist_eq,abs_sub_comm] using hkg z hz
 have h0:|fn k z| ≤ M:=by
  have:=i8 (fn k z-f z) (f z)
  rw[sub_add_cancel] at this;linarith[min_le_left 1 (ε / (3*M))]
 have hη2 : η ≤ ε / (3*M):=min_le_right _ _
 rw[d4,show f z*g z-fn k z*gn k z =fn k z*(g z-gn k z)+(f z-fn k z)*g z by ring]
 calc |fn k z*(g z-gn k z)+(f z-fn k z)*g z|
        ≤ |fn k z| *|gn k z-g z|+|fn k z-f z| *|g z|:=by
         simpa[abs_mul,abs_sub_comm] using i8
          (fn k z*(g z-gn k z)) ((f z-fn k z)*g z)
   _≤ M*(ε / (3*M))+(ε / (3*M))*M:=add_le_add
         (f7 h0 (h4.le.trans hη2) (i2 _) h1.le)
         (f7 (h3.le.trans hη2) h2 (i2 _) (div_pos hε (by positivity)).le)
   _=2*ε / 3:=by field_simp;ring
   _ < ε:=by linarith
theorem AF
    (v₀ : BB → ℝ) (hv₀ : ContDiff ℝ (⊤ : ℕ∞) v₀)
    (haxis:∃ f₀ : ℝ → ℝ,ContDiff ℝ (⊤ : ℕ∞) f₀ ∧
      ∀ u:BB, ‖u‖ = 1 → v₀ u = f₀ (u 2)) :
    ∃ (T:ℝ) (v:ℝ × BB → ℝ),
      0 < T ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v (Set.Ico 0 T ×ˢ Set.univ) ∧
      (∀ u:BB, ‖u‖ = 1 → v (0,u) = v₀ u) ∧
      (∀ t ∈ Set.Ico 0 T,
        Al (fun u => Real.exp (v (t,u))) = Al (fun u => Real.exp (v₀ u))) ∧
      (∀ t ∈ Set.Ico 0 T, ∀ u:BB, ‖u‖ = 1 →
        HasDerivWithinAt (fun s => v (s,u))
          (Real.exp (-v (t,u))*(Ak (fun y => v (t,y)) u - 2) +
            8*Real.pi / Al (fun u => Real.exp (v₀ u)))
          (Set.Ico 0 T) t) ∧
      (∀ t ∈ Set.Ico 0 T, ∃ ft:ℝ → ℝ,ContDiffOn ℝ ∞ ft (Set.Icc (-1) 1) ∧
        ∀ u:BB, ‖u‖ = 1 → v (t,u) = ft (u 2) ∧
          Ak (fun y => v (t,y)) u =
            (1 - u 2 ^ 2)*derivWithin (derivWithin ft (Set.Icc (-1) 1)) (Set.Icc (-1) 1) (u 2) -
              2*u 2*derivWithin ft (Set.Icc (-1) 1) (u 2)):=by
 let _:=hv₀;obtain ⟨f₀,lq,hr⟩:=haxis;let A₁₀:ℝ:=m3 (fun z=>exp (f₀ z))
 have ks:0< A₁₀:=B7 lq.continuous.continuousOn;let A₀:ℝ:=Al (fun u=>exp (v₀ u))
 have hl:A₀=2*π*A₁₀ :=(u5 fun u hu=>by rw[hr u hu]).trans
   (D3 (d7.comp lq.continuous).continuousOn)
 let r₂:ℝ:=8*π / A₀;have pk:r₂*A₁₀=4:=by
  simp only[r₂,hl];have:=pi_pos;have:=ks.ne';field_simp;ring
 obtain ⟨T,gN,hi,lo,hf,ky,lh,kz,ki⟩ :=x1 r₂ f₀ lq
 have h3:Icc 0 T ⊆ d2:=fun t ht =>⟨by linarith[ht.1],by linarith[ht.2,lo]⟩
 let Q:Set E2:=Icc 0 T×ˢI1;let Qco:Set E2:=Ico 0 T×ˢI1
 have pl:Qco ⊆ Q:=prod_mono Ico_subset_Icc_self Subset.rfl
 let wN:ℕ → E2 → ℝ:=fun N p=>gN N p.1 p.2
 choose kk kl lp using ki
 have li:∀ d:ℕ,∃ Kd:ℝ,0≤ Kd∧∀ N,∀ p ∈ Q,‖iteratedFDeriv ℝ d (wN N) p‖ ≤ Kd:=fun d=>by
  let M:ℝ:=∑ p:Fin (d+1) × Fin (d+1),kk p.1.1 p.2.1;have hM:0≤ M:=j8 fun p _=>kl p.1.1 p.2.1
  refine⟨(2:ℝ)^d*∑ _:Fin d → Bool,M,by positivity,fun N p hp => ?_⟩
  refine(s9 d _).trans (f5 (j9 fun w _ => ?_) (by positivity))
  obtain ⟨m,k,qd,pz⟩:=x3 d w (hf N) ⟨h3 hp.1,trivial⟩
  rw[pz,o8 k g6 (o7 false m (g6.prod g7) (hf N)) (h3 hp.1) p.2]
  have pm:(fun y=>(p0 false)^[m] (wN N) (p.1,y)) =fun y=>a0 m (fun s=>gN N s y) p.1 :=
   funext fun y=>o9 m g6 (hf N) (h3 hp.1) y
  rw[pm]
  exact(lp m k N p.1 hp.1 p.2 hp.2).trans (k1 (f:=fun q:Fin (d+1) × Fin (d+1)=>kk q.1.1 q.2.1)
   (fun q _=>kl q.1.1 q.2.1) (k2 (⟨m,by omega⟩,⟨k,by omega⟩)))
 choose Kd qa km using li
 have lr:∀ (d:ℕ) (φ : ℕ → ℕ),StrictMono φ → ∃ (ψ : ℕ → ℕ) (G:E2 → E2 [×d]→L[ℝ] ℝ),StrictMono ψ ∧
    TendstoUniformlyOn (fun k=>iteratedFDeriv ℝ d (wN (φ (ψ k)))) G atTop Q ∧
    b0 G Q:=fun d φ _ =>
  z8 d h3 hf (qa (d+1)) (km d) (km (d+1)) φ
 choose ψF GF hψF kn ko using fun d (φ : {φ : ℕ → ℕ // StrictMono φ})=>lr d φ.1 φ.2
 let subF:ℕ → {φ : ℕ → ℕ // StrictMono φ}:=fun n =>
  Nat.rec ⟨ψF 0 ⟨id,strictMono_id⟩,hψF 0 ⟨id,strictMono_id⟩⟩
   (fun d prev=>⟨prev.1 ∘ ψF (d+1) prev,prev.2.comp (hψF (d+1) prev)⟩) n
 have h4:∀ d,(subF (d+1)).1=(subF d).1 ∘ ψF (d+1) (subF d):=fun _=>rfl
 let G:∀ d,E2 → E2 [×d]→L[ℝ] ℝ:=fun d =>match d with
  | 0=>GF 0 ⟨id,strictMono_id⟩
  | d+1=>GF (d+1) (subF d)
 let σ : ℕ → ℕ:=fun k=>(subF k).1 k;have ls:∀ d r n:ℕ,∃ s ≥ n,(subF (d+r)).1 n=(subF d).1 s:=by
  intro d r;induction r with
  | zero=>exact fun n=>⟨n,le_rfl,rfl⟩
  | succ r ihr =>
   intro n;obtain ⟨s,hs,he⟩:=ihr (ψF (d+r+1) (subF (d+r)) n)
   exact⟨s,((hψF (d+r+1) (subF (d+r))).id_le n).trans hs,(congr_fun (h4 (d+r)) n).trans he⟩
 have hσ : StrictMono σ:=strictMono_nat_of_lt_succ fun k=>by
  show(subF k).1 k<(subF (k+1)).1 (k+1)
  rw[h4 k];exact(subF k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) ((hψF (k+1) (subF k)).id_le (k+1)))
 have kp:∀ d,TendstoUniformlyOn (fun k=>iteratedFDeriv ℝ d (wN (σ k))) (G d) atTop Q:=by
  intro d;have lu:TendstoUniformlyOn (fun m=>iteratedFDeriv ℝ d (wN ((subF d).1 m)))
    (G d) atTop Q:=by
   cases d with
   | zero=>exact kn 0 ⟨id,strictMono_id⟩
   | succ d=>exact kn (d+1) (subF d)
  rw[f9];intro ε hε;rcases g5.mp (f9.mp lu ε hε) with⟨M₀,q0⟩
  refine g5.mpr ⟨d+M₀,fun k hk p hp => ?_⟩
  obtain ⟨s,hs,kj⟩:=ls d (k-d) k;have hσs : σ k=(subF d).1 s:=by
   show(subF k).1 k=_;rwa [show d+(k-d)=k by omega] at kj
  rw[hσs];exact q0 s (by omega) p hp
 have kq:∀ d,b0 (G d) Q:=fun d=>by
  cases d with | zero=>exact ko 0 _ | succ d=>exact ko (d+1) _
 let cL:∀ d,(E2 [×(d+1)]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (E2 →L[ℝ] (E2 [×d]→L[ℝ] ℝ)) :=
  fun d=>c9 (fun _:Fin (d+1)=>E2) ℝ
 have la:∀ d,∀ p ∈ Q,HasFDerivWithinAt (G d) (cL d (G (d+1) p)) Q p:=fun d p hp =>
  B5 ((h7 0 T).prod (h7 (-1) 1)) (kp d)
   ((cL d).isometry.isUniformInducing.uniformContinuous.comp_tendstoUniformlyOn (kp (d+1)))
   (fun k q hq=>by
    have hd:=(s3 ((hf (σ k)).contDiffAt
     ((g6.prod g7).mem_nhds ⟨h3 hq.1,trivial⟩)) d).differentiableAt
     one_ne_zero
    simpa only[fderiv_iteratedFDeriv,Function.comp_apply] using
     hd.hasFDerivAt.hasFDerivWithinAt)
   ((cL d).continuous.comp_continuousOn (kq (d+1))) hp
 have pa:UniqueDiffOn ℝ Q:=(h6 hi).prod y0
 have kt:∀ d,a9 (G d) Q:=fun d=>contDiffOn_infty.mpr fun n=>by
  induction n generalizing d with
  | zero=>exact contDiffOn_zero.mpr (kq d)
  | succ n ihn =>
   change ContDiffOn ℝ ((n:ℕ∞)+1) (G d) Q;rw[contDiffOn_succ_iff_fderivWithin pa]
   exact⟨fun p hp=>(la d p hp).differentiableWithinAt,by simp,
    (((cL d).toLinearIsometry.toContinuousLinearMap.contDiff.of_le
     (q4 n)).comp_contDiffOn (ihn (d+1))).congr
     fun p hp=>by rw[(la d p hp).fderivWithin (pa p hp)];rfl⟩
 let c0:(E2 [×0]→L[ℝ] ℝ) →L[ℝ] ℝ :=(d1 E2 ℝ).toLinearIsometry.toContinuousLinearMap
 let f:E2 → ℝ:=fun p=>c0 (G 0 p);have hg:a9 f Q:=c0.contDiff.comp_contDiffOn (kt 0)
 have pb:TendstoUniformlyOn (fun k=>wN (σ k)) f atTop Q :=
  (d1 E2 ℝ).isometry.isUniformInducing.uniformContinuous
   |>.comp_tendstoUniformlyOn (kp 0)
 have h2:∀ t ∈ Icc 0 T,a9 (fun y=>f (t,y)) I1:=fun t ht =>
  hg.comp (e8.prodMk contDiffOn_id) fun y hy=>⟨ht,hy⟩
 have lv:∀ p ∈ Q,HasFDerivWithinAt f (c0.comp (cL 0 (G 1 p))) Q p :=
  fun p hp=>c0.hasFDerivAt.comp_hasFDerivWithinAt p (la 0 p hp)
 have lf:∀ t ∈ Icc 0 T,∀ z ∈ I1,b4 (fun s=>f (s,z)) (G 1 (t,z) (fun _=>(1,0))) (Icc 0 T) t:=by
  intro t ht z hz;have hd:=(lv (t,z) ⟨ht,hz⟩).comp_hasDerivWithinAt t
   ((m1 t (Icc 0 T)).prodMk (m2 t (Icc 0 T) z))
   (fun s (hs:s ∈ Icc 0 T)=>show(s,z) ∈ Q from⟨hs,hz⟩)
  refine hd.congr_deriv ?_
  simp only[ContinuousLinearMap.comp_apply,c0,cL,
   LinearIsometry.coe_toContinuousLinearMap,LinearIsometryEquiv.coe_toLinearIsometry,
   continuousMultilinearCurryFin0_apply,continuousMultilinearCurryLeftEquiv_apply]
  exact congr_arg (G 1 (t,z)) (funext fun i=>Fin.cases rfl (fun j=>Fin.elim0 j) i)
 have hm:∀ t ∈ Icc 0 T,∀ z ∈ I1,
   derivWithin (fun y=>f (t,y)) I1 z=G 1 (t,z) (fun _=>(0,1)):=fun t ht z hz=>by
  have hd:=(lv (t,z) ⟨ht,hz⟩).comp_hasDerivWithinAt z
   ((m2 z I1 t).prodMk (m1 z I1))
   (fun y (hy:y ∈ I1)=>show(t,y) ∈ Q from⟨ht,hy⟩)
  refine(hd.congr_deriv ?_).derivWithin (y0 z hz)
  simp only[ContinuousLinearMap.comp_apply,c0,cL,
   LinearIsometry.coe_toContinuousLinearMap,LinearIsometryEquiv.coe_toLinearIsometry,
   continuousMultilinearCurryFin0_apply,continuousMultilinearCurryLeftEquiv_apply]
  exact congr_arg (G 1 (t,z)) (funext fun i=>Fin.cases rfl (fun j=>Fin.elim0 j) i)
 have lj:∀ t ∈ Icc 0 T,∀ z ∈ I1,derivWithin (derivWithin (fun y=>f (t,y)) I1) I1 z =
    G 2 (t,z) (fun _=>(0,1)):=fun t ht z hz=>by
  let ev1:(E2 [×1]→L[ℝ] ℝ) →L[ℝ] ℝ :=j2 (fun _:Fin 1=>E2) ℝ (fun _=>(0,1))
  have hd:=(ev1.hasFDerivAt.comp_hasFDerivWithinAt (t,z)
   (la 1 (t,z) ⟨ht,hz⟩)).comp_hasDerivWithinAt z
   ((m2 z I1 t).prodMk (m1 z I1)) fun y hy=>⟨ht,hy⟩
  have ku:b4 (derivWithin (fun y=>f (t,y)) I1)
    (G 2 (t,z) (fun _=>(0,1))) I1 z :=
   (hd.congr (fun y hy=>hm t ht y hy) (hm t ht z hz)).congr_deriv (by
    change G 2 (t,z) (Fin.cons (0,1) (fun _=>(0,1)))=_
    exact congr_arg (G 2 (t,z)) (funext fun i=>Fin.cases rfl (fun _=>rfl) i))
  exact ku.derivWithin (y0 z hz)
 have hh:∀ (d:ℕ) (v:Fin d → E2),(∏ i,‖v i‖ = 1) → ∀ t ∈ Icc 0 T,
   TendstoUniformlyOn (fun k z=>iteratedFDeriv ℝ d (wN (σ k)) (t,z) v)
    (fun z=>G d (t,z) v) atTop I1:=fun d v hv t ht=>by
  rw[f9];intro ε hε;refine(f9.mp (kp d) ε hε).mono fun k hk z hz => ?_
  rw[d4,← d5,← sub_apply]
  calc ‖(G d (t,z)-iteratedFDeriv ℝ d (wN (σ k)) (t,z)) v‖
         ≤ ‖G d (t,z)-iteratedFDeriv ℝ d (wN (σ k)) (t,z)‖*∏ i,‖v i‖ :=
          ContinuousMultilinearMap.le_opNorm _ v
    _=dist (G d (t,z)) (iteratedFDeriv ℝ d (wN (σ k)) (t,z)):=by
          rw[hv,mul_one,dist_eq_norm]
    _ < ε:=hk (t,z) ⟨ht,hz⟩
 have lw:∀ t ∈ Icc 0 T,TendstoUniformlyOn (fun k z=>m6 (σ k) (p6 r₂ (gN (σ k) t)) z)
    (fun z=>G 1 (t,z) (fun _=>(1,0))) atTop I1:=fun t ht =>
  (hh 1 (fun _=>(1,0)) (by simp) t ht).congr (g4 fun k z _=>by
   have hd:=(((hf (σ k)).contDiffAt ((g6.prod g7).mem_nhds
    ⟨h3 ht,trivial⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((l9 t).prodMk (m0 t z))
   exact(iteratedFDeriv_one_apply (f:=wN (σ k)) (x:=(t,z)) _).trans
    (hd.unique (kz (σ k) t ht z)))
 have lx:∀ t ∈ Icc 0 T,TendstoUniformlyOn (fun k z=>deriv (gN (σ k) t) z)
   (derivWithin (fun y=>f (t,y)) I1) atTop I1:=fun t ht =>
  ((hh 1 (fun _=>(0,1)) (by simp) t ht).congr (g4 fun k z _ =>
   (iteratedFDeriv_one_apply (f:=wN (σ k)) (x:=(t,z)) _).trans
    ((o8 1 g6 (hf (σ k)) (h3 ht) z).trans
     (congr_fun a3 z)))).congr_right fun z hz=>(hm t ht z hz).symm
 have lk:∀ t ∈ Icc 0 T,TendstoUniformlyOn (fun k z=>a0 2 (gN (σ k) t) z)
   (derivWithin (derivWithin (fun y=>f (t,y)) I1) I1) atTop I1:=fun t ht =>
  ((hh 2 (fun _=>(0,1)) (by simp) t ht).congr (g4 fun k z _=>by
   have pc:IsOpen (d2×ˢ(univ:Set ℝ)):=g6.prod g7;have ly:=((o1 pc (hf (σ k))).contDiffAt
    (pc.mem_nhds (show(t,z) ∈ _ from⟨h3 ht,trivial⟩))).differentiableAt (by simp)
   have h1:iteratedFDeriv ℝ 2 (wN (σ k)) (t,z) (fun _=>(0,1)) =(p0 true)^[2] (wN (σ k)) (t,z):=by
    rw[show(fun _:Fin 2=>((0:ℝ),(1:ℝ)))=Fin.cons (0,1) (fun _=>(0,1)) from
     funext fun i=>Fin.cases rfl (fun _=>rfl) i,l8]
    change (fderiv ℝ (iteratedFDeriv ℝ 1 (wN (σ k))) (t,z) (0,1)) (fun _=>(0,1)) =
     fderiv ℝ (p0 true (wN (σ k))) (t,z) (0,1)
    rw[show iteratedFDeriv ℝ 1 (wN (σ k))=(continuousMultilinearCurryFin1 ℝ E2
      ℝ).symm.toLinearIsometry.toContinuousLinearMap∘fderiv ℝ (wN (σ k)) by
      ext;simp[iteratedFDeriv_one_apply],
     ((continuousMultilinearCurryFin1 ℝ E2
      ℝ).symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp _ ly.hasFDerivAt).fderiv]
    have hev:fderiv ℝ (p0 true (wN (σ k))) (t,z) =(c8 ℝ ((0:ℝ),(1:ℝ))).comp
       (fderiv ℝ (fderiv ℝ (wN (σ k))) (t,z)) :=
     ((c8 ℝ ((0:ℝ),(1:ℝ))).hasFDerivAt.comp _ ly.hasFDerivAt).fderiv
    rw[hev];rfl
   exact h1.trans (o8 2 g6 (hf (σ k)) (h3 ht) z))).congr_right
   fun z hz=>(lj t ht z hz).symm
 have lz:∀ q:ℝ → ℝ,TendstoUniformlyOn (fun _:ℕ => q) q atTop I1:=fun q=>by
  rw[f9];exact fun ε hε => g4 fun _ _ _ =>by simp[hε]
 have ll:∀ t ∈ Icc 0 T,TendstoUniformlyOn (fun k z=>p6 r₂ (gN (σ k) t) z)
   (fun z=>exp (-f (t,z))*(y5 (fun y=>f (t,y)) z-2)+r₂) atTop I1:=by
  intro t ht;have hft:=h2 t ht
  have lg:TendstoUniformlyOn (fun k z=>gN (σ k) t z) (fun z=>f (t,z)) atTop I1:=by
   rw[f9];intro ε hε;exact(f9.mp pb ε hε).mono fun k hk z hz=>hk (t,z) ⟨ht,hz⟩
  have pn:∀ z ∈ I1,|f (t,z)| ≤ kk 0 0:=fun z hz =>le_of_tendsto (lg.tendsto_at hz).abs
    (g4 fun k=>by simpa using lp 0 0 (σ k) t ht z hz)
  have lm:TendstoUniformlyOn (fun k z=>exp (-gN (σ k) t z))
    (fun z=>exp (-f (t,z))) atTop I1:=by
   have po:=(g8 (a:=-kk 0 0) (b:=kk 0 0)).uniformContinuousOn_of_continuous
    (d7.comp continuous_neg).continuousOn
   rw[f9];intro ε hε;obtain ⟨δ,hδ,hδu⟩:=Metric.uniformContinuousOn_iff.mp po ε hε
   exact(f9.mp lg δ hδ).mono fun k hk z hz =>hδu _ (abs_le.mp (pn z hz)) _
     (abs_le.mp (by simpa using lp 0 0 (σ k) t ht z hz)) (hk z hz)
  have ka:TendstoUniformlyOn (fun k z=>y3 (gN (σ k) t) z)
    (y5 (fun y=>f (t,y))) atTop I1 :=
   (r8 (e3.sub (e4.pow 2)) (p4 (p4 hft)).continuousOn (lz _) (lk t ht)).sub
    (r8 (e3.mul e4) (p4 hft).continuousOn (lz _) (lx t ht))
  have kb:b0 (y5 (fun y=>f (t,y))) I1 :=((e3.sub (e4.pow 2)).mul (p4 (p4 hft)).continuousOn).sub
    ((e3.mul e4).mul (p4 hft).continuousOn)
  exact(r8 (d7.comp_continuousOn hft.continuousOn.neg) (kb.sub e3) lm (ka.sub (lz _))).add (lz _)
 have ha:∀ {fn:ℕ → ℝ → ℝ}{q:ℝ → ℝ},(∀ k,b0 (fn k) I1) →
   b0 q I1 → TendstoUniformlyOn fn q atTop I1 →
   Tendsto (fun k=>m3 (fn k)) atTop (𝓝 (m3 q)):=by
  intro fn q kh kf hu;rw[Metric.tendsto_atTop];intro ε hε
  rcases g5.mp (f9.mp hu (ε / 3) (by linarith)) with
   ⟨K₀,hK₀⟩
  refine⟨K₀,fun k hk => ?_⟩
  rw[d4,← q6 (kh k) kf]
  calc |m3 (fun z=>fn k z-q z)|
         ≤ m3 (fun z => |fn k z-q z|):=y9 ((kh k).sub kf)
    _≤ m3 (fun _ => ε / 3):=n4 ((kh k).sub kf).abs e3
          fun z hz=>by simpa[dist_eq,abs_sub_comm] using(hK₀ k hk z hz).le
    _ < ε:=by rw[n3];linarith
 have hj:∀ z ∈ I1,f (0,z)=f₀ z:=by
  have pd:(0:ℝ) ∈ Icc 0 T:=⟨le_rfl,hi.le⟩;have pe:TendstoUniformlyOn (fun k z=>m6 (σ k) f₀ z-f₀ z)
    (fun z=>f (0,z)-f₀ z) atTop I1:=by
   rw[f9];intro ε hε;refine(f9.mp pb ε hε).mono fun k hk z hz => ?_
   simpa[dist_eq,wN,ky (σ k)] using hk (0,z) ⟨pd,hz⟩
  have kr:b0 (fun z=>f (0,z)-f₀ z) I1 :=(h2 0 pd).continuousOn.sub lq.continuous.continuousOn
  have kc:TendstoUniformlyOn (fun k z=>(m6 (σ k) f₀ z-f₀ z)^2)
    (fun z=>(f (0,z)-f₀ z)^2) atTop I1:=by
   simpa only[sq] using r8 kr kr pe pe
  have pp:=ha (fun k=>(((q8 (σ k) f₀).sub lq).pow 2).continuous.continuousOn)
   (kr.pow 2) kc
  have pq:=(y4 lq.continuous.continuousOn).comp hσ.tendsto_atTop
  exact fun z hz=>j4.mp (p3 kr (tendsto_nhds_unique pp pq) z hz)
 have hn:∀ t ∈ Icc 0 T,∀ z ∈ I1,G 1 (t,z) (fun _=>(1,0)) =
   exp (-f (t,z))*(y5 (fun y=>f (t,y)) z-2)+r₂:=fun t ht=>by
  let R:ℝ → ℝ:=fun z=>G 1 (t,z) (fun _=>(1,0)) -
   (exp (-f (t,z))*(y5 (fun y=>f (t,y)) z-2)+r₂)
  have hft:=h2 t ht;have hw:b0 R I1 :=(((j2 (fun _:Fin 1=>E2) ℝ (fun _=>(1,0))).continuous
    |>.comp_continuousOn (kq 1)).comp (e3.prodMk e4)
    fun z hz=>⟨ht,hz⟩).sub
   ((d7.comp_continuousOn hft.continuousOn.neg).mul ((((e3.sub (e4.pow 2)).mul
     (p4 (p4 hft)).continuousOn).sub
     ((e3.mul e4).mul (p4 hft).continuousOn)).sub
     e3) |>.add e3)
  have pr:TendstoUniformlyOn
    (fun k z=>m6 (σ k) (p6 r₂ (gN (σ k) t)) z-p6 r₂ (gN (σ k) t) z) R atTop I1 :=
   (lw t ht).sub (ll t ht)
  have kd:∀ N₀,∀ p ∈ m7 N₀,m3 (fun z=>p z*R z)=0:=fun N₀ p hp=>by
   have hpc:b0 p I1:=(n7 hp).continuous.continuousOn
   have kv:=ha (fun k=>hpc.mul ((q8 (σ k) (p6 r₂ (gN (σ k) t))).sub
     (y1 r₂ (lh (σ k) t))).continuous.continuousOn)
    (hpc.mul hw) (r8 hpc hw (lz p) pr)
   have hev:∀ᶠ k in atTop,m3 (fun z=>p z *
     (m6 (σ k) (p6 r₂ (gN (σ k) t)) z-p6 r₂ (gN (σ k) t) z))=0 :=
    (g5.mpr ⟨N₀,fun _ hk=>hk⟩).mono fun k hk=>by
     have pf:b0 (p6 r₂ (gN (σ k) t)) I1 :=(y1 r₂ (lh (σ k) t)).continuous.continuousOn
     have h1:(fun z=>p z*(m6 (σ k) (p6 r₂ (gN (σ k) t)) z - p6 r₂ (gN (σ k) t) z))=fun z =>
       p z*m6 (σ k) (p6 r₂ (gN (σ k) t)) z -
       p z*p6 r₂ (gN (σ k) t) z:=by ext z;ring
     rw[h1,q6 (by exact hpc.mul (q8 _ _).continuous.continuousOn)
       (by exact hpc.mul pf),
      s2 (σ k) (x2 (hk.trans (hσ.id_le k)) hp) pf,sub_self]
   exact tendsto_nhds_unique kv (tendsto_const_nhds.congr' (hev.mono fun _ h=>h.symm))
  have ps:m3 (fun z=>R z^2)=0:=by
   refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (n8 fun _ _=>h8 _)
   rw[zero_add];obtain ⟨MR,q1⟩:=g8.exists_bound_of_continuousOn hw;let M:=max MR 0+1
   have qb:0< M:=by linarith[i6 MR 0]
   obtain ⟨N₀,p,hp,q2⟩:=z1 hw (div_pos hε (by positivity:0<2*M))
   have hpc:b0 p I1:=(n7 hp).continuous.continuousOn
   have h1:(fun z=>R z^2)=fun z=>(R z-p z)*R z+p z*R z:=by ext z;ring
   rw[h1,n5 (by exact(hw.sub hpc).mul hw) (by exact hpc.mul hw),
    kd N₀ p hp,add_zero]
   calc m3 (fun z=>(R z-p z)*R z)
          ≤ m3 (fun _=>(ε / (2*M))*M):=n4 ((hw.sub hpc).mul hw)
           e3 fun z hz=>(i7 _).trans (by
            rw[abs_mul,abs_sub_comm];exact f7 (q2 z hz).le
             (((d5 (R z)▸q1 z hz).trans (i5 _ _)).trans (by linarith))
             (i2 _) (div_pos hε (by positivity)).le)
     _ = ε:=by rw[n3];field_simp
  exact fun z hz=>j4.mp (p3 hw ps z hz)
 have lb:∀ t ∈ Ico 0 T,m3 (fun z=>exp (f (t,z)))=A₁₀:=by
  let A:ℝ → ℝ:=fun s=>m3 (fun z=>exp (f (s,z)));have pg:A 0=A₁₀:=o5 fun z hz=>by rw[hj z hz]
  have pt:b0 A (Icc 0 T):=continuousOn_iff_continuous_domRestrict.mpr
   (s0 (G:=fun q:Icc (0:ℝ) T × ℝ =>exp (f (q.1.1,max (-1) (min 1 q.2))))
    (d7.comp (hg.continuousOn.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (e9.max (e9.min f0)))
     fun q=>⟨q.1.2,i5 _ _,max_le (by norm_num) (min_le_left _ _)⟩))
    |> fun hc=>hc.congr fun s=>o5 fun z hz=>by
     rw[min_eq_right hz.2,max_eq_right hz.1])
  have pu:∀ s ∈ Ioo 0 T,b3 A (r₂*(A s-A₁₀)) s:=fun s hs=>by
   let G':E2 → ℝ:=fun p=>exp (f p)*G 1 p (fun _=>(1,0))
   have kw:b0 G' Q :=(d7.comp_continuousOn hg.continuousOn).mul
     ((j2 (fun _:Fin 1=>E2) ℝ (fun _=>(1,0))).continuous.comp_continuousOn (kq 1))
   have hd:=v9 hs (d7.comp_continuousOn hg.continuousOn) kw
    fun τ hτ z hz=>by
     simpa only[Function.comp_def,G'] using(hasDerivAt_exp (f (τ,z))).comp τ
      ((lf τ ⟨hτ.1.le,hτ.2.le⟩ z hz).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
   refine hd.congr_deriv ?_
   have hft:=h2 s ⟨hs.1.le,hs.2.le⟩
   have ke:b0 (y5 (fun y=>f (s,y))) I1 :=((e3.sub (e4.pow 2)).mul (p4 (p4 hft)).continuousOn).sub
     ((e3.mul e4).mul (p4 hft).continuousOn)
   have pv:∀ z ∈ I1,G' (s,z) =(y5 (fun y=>f (s,y)) z-2)+r₂*exp (f (s,z)):=fun z hz=>by
    simp only[G',hn s ⟨hs.1.le,hs.2.le⟩ z hz,mul_add,← mul_assoc,← exp_add,
     add_neg_cancel,exp_zero,one_mul,mul_comm _ r₂]
   rw[o5 pv,n5 (by exact ke.sub e3)
     (by exact e3.mul (d7.comp_continuousOn hft.continuousOn)),
    q6 ke e3,E1 hft,n3,m5]
   change (0-2*2)+r₂*A s=r₂*(A s-A₁₀);linarith
  intro t ht;rcases eq_or_lt_of_le ht.1 with rfl | htp
  · exact pg
  · let q:ℝ → ℝ:=fun s=>exp (-r₂*s)*(A s-A₁₀)
    have kf:b0 q (Icc 0 t) :=(d7.comp (e9.mul continuous_id)).continuousOn.mul
      ((pt.mono (Icc_subset_Icc_right ht.2.le)).sub e3)
    have ph:∀ s ∈ Ioo 0 t,b3 q 0 s:=fun s hs=>by
     have he:b3 (fun r=>exp (-r₂*r)) (exp (-r₂*s)*(-r₂)) s:=by
      simpa only[Function.comp_def,mul_one,id_eq] using
       (hasDerivAt_exp (-r₂*s)).comp s ((l9 s).const_mul (-r₂))
     exact(he.mul ((pu s ⟨hs.1,hs.2.trans ht.2⟩).sub_const A₁₀)).congr_deriv (by ring)
    have h0:∀ a:ℝ,a*q t≤ a*q 0:=fun a =>antitoneOn_of_deriv_nonpos (f:=fun s=>a*q s) (h7 0 t)
      (e3.mul kf)
      (fun s hs=>((ph s (by simpa using hs)).const_mul a).differentiableAt.differentiableWithinAt)
      (fun s hs=>by rw[((ph s (by simpa using hs)).const_mul a).deriv,mul_zero])
      ⟨le_rfl,htp.le⟩ ⟨htp.le,le_rfl⟩ htp.le
    have pw:exp (-r₂*t)*(A t-A₁₀)=0:=by
     have qc:q 0=0:=by simp[q,pg]
     linarith[h0 1,h0 (-1)]
    exact j4.mp ((mul_eq_zero.mp pw).resolve_left (d3 _).ne')
 let v:ℝ × BB → ℝ:=fun p=>u2 p.2*f (p.1,m8 2 p.2)
 have hb:∀ s,∀ u:BB,‖u‖ = 1 → v (s,u)=f (s,u 2):=fun s u hu=>by
  simp[v,x5 (show(3/4:ℝ) < ‖u‖ by linarith),m8,hu]
 have kg:ContDiffOn ℝ (⊤ : ℕ∞) v (Ico 0 T×ˢuniv):=fun p hp=>by
  by_cases hx : ‖p.2‖ < 1/2
  · have ho:IsOpen {q:ℝ × BB | ‖q.2‖ < 1/2} :=
     isOpen_lt (continuous_norm.comp f0) e9
    exact(contDiffWithinAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
     (eventually_nhdsWithin_of_eventually_nhds (g3 (ho.mem_nhds hx)
      fun q hq=>by simp[v,w6 (le_of_lt hq)]))
     (by simp[v,w6 hx.le])
  · have pj:p.2≠0:=fun h0=>hx (by simp[h0])
    let O:Set (ℝ × BB):={q | q.2≠0};have px:IsOpen O:=isOpen_ne.preimage f0
    let Φ : ℝ × BB → E2:=fun q=>(q.1,m8 2 q.2);have hΦ : a9 Φ ((Ico 0 T×ˢuniv)∩O):=fun q hq =>
     (contDiffAt_fst.prodMk ((r7 2 hq.2).comp q contDiffAt_snd)).contDiffWithinAt
    have kh:ContDiffWithinAt ℝ ∞ (f ∘ Φ) (Ico 0 T×ˢuniv) p :=
     (contDiffWithinAt_inter (px.mem_nhds pj)).mp
      (((hg.mono pl).comp hΦ fun q hq=>⟨hq.1.1,o6 2 q.2⟩) p ⟨hp,pj⟩)
    exact((C9.comp e7).contDiffAt.contDiffWithinAt).mul kh
 have lc:∀ u:BB,‖u‖ = 1 → v (0,u)=v₀ u:=fun u hu=>by
  have hu2:u 2 ∈ I1:=by simpa[m8,hu] using o6 2 u
  rw[hb 0 u hu,hj (u 2) hu2,hr u hu]
 have ld:∀ t ∈ Ico 0 T,Al (fun u=>exp (v (t,u)))=Al (fun u=>exp (v₀ u)):=fun t ht=>by
  rw[u5 fun u hu=>by rw[hb t u hu],
   D3 (g:=fun z=>exp (f (t,z)))
    (d7.comp_continuousOn (h2 t ⟨ht.1,ht.2.le⟩).continuousOn),
   lb t ht,← hl]
 have ln:∀ t ∈ Ico 0 T,∀ u:BB,‖u‖ = 1 → b4 (fun s=>v (s,u))
    (exp (-v (t,u))*(Ak (fun y=>v (t,y)) u-2) +
     8*π / Al (fun u=>exp (v₀ u))) (Ico 0 T) t:=fun t ht u hu=>by
  have hu2:u 2 ∈ I1:=by simpa[m8,hu] using o6 2 u
  have kx:t ∈ Icc 0 T:=⟨ht.1,ht.2.le⟩
  have py:(fun s=>v (s,u))=fun s=>f (s,u 2):=funext fun s=>hb s u hu
  rw[py,hb t u hu,z6 (h2 t kx) hu]
  exact((lf t kx (u 2) hu2).mono Ico_subset_Icc_self).congr_deriv (hn t kx (u 2) hu2)
 exact⟨T,v,hi,kg,lc,ld,ln,fun t ht=>⟨fun z=>f (t,z),h2 t ⟨ht.1,ht.2.le⟩,
  fun u hu=>⟨hb t u hu,z6 (h2 t ⟨ht.1,ht.2.le⟩) hu⟩⟩⟩
end AA
end
noncomputable section
namespace AB
open scoped ContDiff Manifold
abbrev BL:=fun{E F}[NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup F][NormedSpace ℝ F](f:E→F)(s:Set E)=>ContDiffOn ℝ ∞ f s
abbrev BM:=fun{E F}[NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup F][NormedSpace ℝ F](f:E→F)(x:E)=>ContDiffAt ℝ ∞ f x
abbrev BQ:=@HasDerivAt
abbrev BR:=@HasFDerivAt
abbrev BU:=@EuclideanSpace.proj
abbrev BV:=@ContinuousLinearMap.apply ℝ
abbrev BY:=@contDiffOn_const
abbrev BZ:=@contDiffAt_id
abbrev Be:=@continuous_const
abbrev Bh:=@continuous_id
abbrev Bi:=@continuous_subtype_val
abbrev Bl:=@Subtype.val
abbrev Bm:=@Filter.Eventually.of_forall
abbrev Br:=@IntervalIntegrable
abbrev Bs:=@intervalIntegrable_const
abbrev Bt:=@mul_le_mul_of_nonneg_left
abbrev Bu:=@mul_le_mul_of_nonneg_right
abbrev By:=@intervalIntegral.integral_congr
abbrev Bz:=@intervalIntegral.integral_const_mul
abbrev CE:=@mfderiv_comp
abbrev CF:=@sq_pos_of_pos
abbrev CG:=@lt_of_le_of_lt
abbrev CH:=@lt_of_lt_of_le
abbrev CI:=@lt_of_le_of_ne
abbrev CU:=@Real.sin_pos_of_pos_of_lt_pi
open Real Set Filter Metric Function MeasureTheory EuclideanSpace
open scoped Real
abbrev Euc (n:ℕ):Type:=EuclideanSpace ℝ (Fin n)
abbrev Ai:Type:=sphere (0:Euc 3) 1
def e3 (a b c:ℝ):Euc 3:=(WithLp.equiv 2 (Fin 3→ℝ)).symm ![a,b,c]
def AZ:Set (Euc 3):={x:Euc 3 | (x 0^2+x 1^2)^2+x 2^2=1}
def AY:Set (Euc 3):={x:Euc 3 | (x 0^2+x 1^2)^2+x 2^2≤1}
lemma AQ:Convex ℝ AY:=by
 intro x hx y hy a b ha hb hab;change ((a•x+b•y) 0^2+(a•x+b•y) 1^2)^2+(a•x+b•y) 2^2≤1
 have h7:(x 0^2+x 1^2)^2+x 2^2≤1:=hx;have h8:(y 0^2+y 1^2)^2+y 2^2≤1:=hy
 simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];set rx:=x 0^2+x 1^2;set ry:=y 0^2+y 1^2
 have h4:(a*x 0+b*y 0)^2+(a*x 1+b*y 1)^2≤a*rx+b*ry:=by
  have:a*rx+b*ry-((a*x 0+b*y 0)^2+(a*x 1+b*y 1)^2) =
    a*b*((x 0-y 0)^2+(x 1-y 1)^2):=by
   have h5:b=1-a:=by linarith
   subst h5; simp only[rx,ry]; ring
  nlinarith[mul_nonneg ha hb,sq_nonneg (x 0-y 0),sq_nonneg (x 1-y 1)]
 have h9:0≤rx:=by positivity
 have hc:0≤ry:=by positivity
 have h6:0≤(a*x 0+b*y 0)^2+(a*x 1+b*y 1)^2:=by positivity
 have hd:((a*x 0+b*y 0)^2+(a*x 1+b*y 1)^2)^2≤(a*rx+b*ry)^2 :=pow_le_pow_left₀ h6 h4 2
 have he:(a*rx+b*ry)^2≤a*rx^2+b*ry^2:=by
  have:a*rx^2+b*ry^2-(a*rx+b*ry)^2=a*b*(rx-ry)^2:=by
   have h5:b=1-a:=by linarith
   subst h5; ring
  nlinarith[mul_nonneg ha hb,sq_nonneg (rx-ry)]
 have hf:(a*x 2+b*y 2)^2≤a*x 2^2+b*y 2^2:=by
  have:a*x 2^2+b*y 2^2-(a*x 2+b*y 2)^2=a*b*(x 2-y 2)^2:=by
   have h5:b=1-a:=by linarith
   subst h5; ring
  nlinarith[mul_nonneg ha hb,sq_nonneg (x 2-y 2)]
 calc ((a*x 0+b*y 0)^2+(a*x 1+b*y 1)^2)^2+(a*x 2+b*y 2)^2
     ≤ a*(rx^2+x 2^2)+b*(ry^2+y 2^2):=by linarith
   _≤a*1+b*1:=add_le_add (Bt h7 ha) (Bt h8 hb)
   _=1:=by linarith
def q3 (x:Euc 3):ℝ :=(x 0^2+x 1^2)^2+x 2^2
lemma qb:Continuous q3:=by
 have c:∀ i:Fin 3,Continuous (fun x:Euc 3=>x i):=fun i =>
  (BU (𝕜 := ℝ) i).continuous
 exact (((c 0).pow 2|>.add ((c 1).pow 2)).pow 2).add ((c 2).pow 2)
lemma AP:IsCompact AY:=by
 refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
 · exact isClosed_le qb Be
 · refine isBounded_iff_forall_norm_le.mpr ⟨2,fun x hx => ?_⟩
   have hx':(x 0^2+x 1^2)^2+x 2^2≤1:=hx
   have hr:x 0^2+x 1^2≤1:=by nlinarith[sq_nonneg (x 2),sq_nonneg (x 0^2+x 1^2)]
   have hz:x 2^2≤1:=by nlinarith[sq_nonneg (x 0^2+x 1^2)]
   have h4:‖x‖^2≤2:=by
    rw[norm_sq_eq];simp only[Fin.sum_univ_three,norm_eq_abs,sq_abs];linarith
   nlinarith[norm_nonneg x]
lemma AK:(interior AY).Nonempty:=by
 refine⟨0,mem_interior.mpr ⟨{x | q3 x<1},fun _ (hx:q3 _<1)=>hx.le,isOpen_lt qb Be,?_⟩⟩
 change q3 0<1; simp[q3]
lemma AO:frontier AY=AZ:=by
 have h9:closure AY=AY :=(isClosed_le qb Be).closure_eq
 have h6:interior AY={x | q3 x<1}:=by
  refine Subset.antisymm (fun x hx => ?_) (fun x (hx:q3 x<1) =>
   mem_interior.mpr ⟨{y | q3 y<1},fun _ (hy:q3 _<1)=>hy.le,
    isOpen_lt qb Be,show x∈{y | q3 y<1} from hx⟩)
  have h7:q3 x≤1:=show x∈AY from interior_subset hx
  refine CI h7 fun heq => ?_
  obtain⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have h5:‖x‖≠0:=by
   intro h0; rw[norm_eq_zero.mp h0] at heq; simp[q3] at heq
  let δ:ℝ:=ε/(2*‖x‖)
  have hδ:0 < δ:=div_pos hε (mul_pos two_pos (CI (norm_nonneg x) h5.symm))
  have h8:(1+δ)•x∈AY:=by
   apply hball
   rw[mem_ball,dist_eq_norm,show (1+δ)•x-x=δ•x by module,
    norm_smul,norm_eq_abs,abs_of_pos hδ]
   simp only[δ]; field_simp[h5]; linarith
  have hgt:1 < q3 ((1+δ)•x):=by
   simp only[q3,PiLp.smul_apply,smul_eq_mul]
   have h1:(((1+δ)*x 0)^2+((1+δ)*x 1)^2)^2+((1+δ)*x 2)^2 =
     (1+δ)^4*(x 0^2+x 1^2)^2+(1+δ)^2*x 2^2:=by ring
   have h2:(1+δ)^2>1:=by nlinarith
   have h3:(1+δ)^4≥(1+δ)^2:=by nlinarith[sq_nonneg (1+δ)]
   rw[h1];have h4:(x 0^2+x 1^2)^2+x 2^2=1:=heq;nlinarith[sq_nonneg (x 0^2+x 1^2),sq_nonneg (x 2)]
  have hle:q3 ((1+δ)•x)≤1:=h8;linarith
 ext x
 rw[frontier,h9,h6,Set.mem_sdiff]
 exact ⟨fun⟨h1,h2⟩=>le_antisymm h1 (not_lt.mp h2),fun(h:q3 x=1)=>⟨h.le,not_lt.mpr h.ge⟩⟩
def q0 (α:ℝ):ℝ :=√(cos α^2+4*sin α^3)/(2*sin α)
lemma qe {α:ℝ} (hα:α∈Ioo 0 π) :
  0 < cos α^2+4*sin α^3:=by
 have hs:0 < sin α:=CU hα.1 hα.2;positivity
lemma qj {α:ℝ} (hα:α∈Ioo 0 π):0 < q0 α :=
 div_pos (sqrt_pos.mpr (qe hα)) (mul_pos two_pos (CU hα.1 hα.2))
lemma q5:BL q0 (Ioo 0 π):=by
 intro α hα;have hs:0 < sin α:=CU hα.1 hα.2
 have hr:0 < cos α^2+4*sin α^3:=qe hα
 have h4:BM (fun t=>cos t^2+4*sin t^3) α :=
  (contDiff_cos.contDiffAt.pow 2).add (contDiffAt_const.mul (contDiff_sin.contDiffAt.pow 3))
 have h5:BM (fun t=>√(cos t^2+4*sin t^3)) α :=h4.sqrt hr.ne'
 exact (h5.div (contDiffAt_const.mul contDiff_sin.contDiffAt)
  (mul_pos two_pos hs).ne').contDiffWithinAt
lemma qi {a b l u:ℝ} (ha:a∈Ioo l u) (hb:b∈Ioo l u) :
  uIcc a b⊆Ioo l u:=fun _ hx =>
 ⟨CH (lt_min ha.1 hb.1) hx.1,CG hx.2 (max_lt ha.2 hb.2)⟩
def qf (θ:ℝ):ℝ :=∫ α in (π/2)..θ,q0 α
lemma q7 {θ:ℝ} (hθ:θ∈Ioo 0 π) :
  BQ qf (q0 θ) θ:=by
 have h4:π/2∈Ioo 0 π :=
  ⟨by linarith[pi_pos],by linarith[pi_pos]⟩
 exact intervalIntegral.integral_hasDerivAt_right
  ((q5.continuousOn.mono (qi h4 hθ)).intervalIntegrable)
  ⟨Ioo 0 π,isOpen_Ioo.mem_nhds hθ,q5.continuousOn.aestronglyMeasurable measurableSet_Ioo⟩
  (q5.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hθ))
lemma qr:BL qf (Ioo 0 π):=by
 refine contDiffOn_infty.mpr fun n => ?_
 induction n with
 | zero =>
    exact contDiffOn_zero.mpr fun θ hθ =>
     (q7 hθ).continuousAt.continuousWithinAt
 | succ k _ =>
    rw[show ((k+1:ℕ):ℕ∞ω)=(k:ℕ∞ω)+1 by norm_cast,
     contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun θ hθ=>(q7 hθ).differentiableAt.differentiableWithinAt,
     fun h=>by simp at h,
     (q5.of_le (WithTop.coe_le_coe.mpr le_top)).congr fun θ hθ=>(q7 hθ).deriv⟩
lemma q9:StrictMonoOn qf (Ioo 0 π):=by
 refine strictMonoOn_of_deriv_pos (convex_Ioo 0 π) qr.continuousOn fun θ hθ => ?_
 rw[interior_Ioo] at hθ;rw[(q7 hθ).deriv];exact qj hθ
lemma qC {θ:ℝ} (_:θ∈Ioo 0 π):qf (π-θ) = -qf θ:=by
 have h4:∀ α,q0 (π-α)=q0 α:=fun α=>by
  simp[q0,sin_pi_sub,cos_pi_sub]
 unfold qf;have h:=intervalIntegral.integral_comp_sub_left q0 π (a:=π/2) (b:=π-θ)
 simp only[show π-π/2=π/2 by ring,sub_sub_cancel] at h
 rw[← intervalIntegral.integral_symm,← h];exact By fun α _=>(h4 α).symm
lemma qw:∀ η:ℝ,∃ θ∈Ioo 0 π,qf θ=η:=by
 have hpi:0 < π:=pi_pos
 have h5:∀ α∈Ioc 0 (π/3),(4*α)⁻¹ ≤ q0 α:=by
  intro α hα
  have hh:(1/2:ℝ)≤cos α:=by
   rw[← Real.cos_pi_div_three]
   exact Real.cos_le_cos_of_nonneg_of_le_pi hα.1.le (by linarith[hα.2]) hα.2
  have h4:0 < sin α:=CU hα.1 (by linarith[hα.2])
  have h9:sin α≤α:=Real.sin_le hα.1.le
  have he:(1/2:ℝ)≤√(cos α^2+4*sin α^3):=by
   rw[← sqrt_sq (by norm_num:(0:ℝ)≤1/2)]
   exact Real.sqrt_le_sqrt (by nlinarith[pow_pos h4 3])
  unfold q0
  calc (4*α)⁻¹ = (1/2:ℝ)/(2*α):=by field_simp; ring
    _≤(1/2:ℝ)/(2*sin α) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    _≤√(cos α^2+4*sin α^3)/(2*sin α) :=
        div_le_div_of_nonneg_right he (by positivity)
 have h6:∀ M:ℝ,∃ θ∈Ioo 0 π,qf θ ≤ -M:=by
  intro M;let a:ℝ:=π/3;have ha:a∈Ioo 0 π:=⟨by positivity,by simp only[a]; linarith⟩
  let θ:ℝ:=min (a/2) (a*exp (-4*(|M| + 1)))
  have hθ_pos:0 < θ:=lt_min (by positivity) (by positivity)
  have hθ_lt_a:θ < a:=CG (min_le_left _ _) (by linarith[ha.1])
  have hθ:θ∈Ioo 0 π:=⟨hθ_pos,lt_trans hθ_lt_a ha.2⟩
  refine⟨θ,hθ,?_⟩
  have hf:qf θ=qf a - ∫ α in θ..a,q0 α:=by
   unfold qf
   have h1:Br q0 volume (π/2) a :=
    (q5.continuousOn.mono
     (qi ⟨by linarith,by linarith⟩ ha)).intervalIntegrable
   have h2:Br q0 volume a θ :=(q5.continuousOn.mono (qi ha hθ)).intervalIntegrable
   rw[← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_symm a θ]; ring
  have hb:qf a≤0:=by
   rw[show (0:ℝ)=qf (π/2) by simp[qf]]
   exact q9.monotoneOn ha ⟨by linarith,by linarith⟩ (by simp[a]; linarith)
  have hc:(1/4:ℝ)*log (a/θ) ≤ ∫ α in θ..a,q0 α:=by
   have hi:Br (fun α=>(4*α)⁻¹) volume θ a :=
    (ContinuousOn.inv₀ (continuousOn_const.mul continuousOn_id)
     fun α hα=>mul_ne_zero (by norm_num)
      (CH hθ_pos ((Set.mem_uIcc.mp hα).elim And.left
       fun h=>le_trans hθ_lt_a.le h.1)).ne').intervalIntegrable
   have hj:Br q0 volume θ a :=(q5.continuousOn.mono (qi hθ ha)).intervalIntegrable
   have hk:=intervalIntegral.integral_mono_on hθ_lt_a.le hi hj fun α hα =>
    h5 α ⟨CH hθ_pos hα.1,hα.2⟩
   have h7 : ∫ α in θ..a,(4*α)⁻¹ = (1/4:ℝ)*log (a/θ):=by
    have:(fun α:ℝ=>(4*α)⁻¹)=fun α=>(1/4:ℝ)*α⁻¹ := by ext α; ring
    rw[this,Bz,integral_inv_of_pos hθ_pos ha.1]
   rwa[h7] at hk
  have hd:4*(|M| + 1)≤log (a/θ):=by
   have hθ_le:θ≤a*exp (-4*(|M| + 1)):=min_le_right _ _
   have hg:exp (4*(|M| + 1))≤a/θ:=by
    rw[le_div_iff₀ hθ_pos]
    calc exp (4*(|M| + 1))*θ
        ≤ exp (4*(|M| + 1))*(a*exp (-4*(|M| + 1))) :=Bt hθ_le (exp_pos _).le
      _=a*(exp (4*(|M| + 1))*exp (-4*(|M| + 1))):=by ring
      _=a:=by rw[← exp_add]; simp
   calc 4*(|M| + 1)=log (exp (4*(|M| + 1))):=(log_exp _).symm
     _≤log (a/θ):=log_le_log (exp_pos _) hg
  have:M ≤ |M| := le_abs_self M
  linarith
 intro η;obtain⟨θ₁,hθ₁,h1⟩:=h6 (-η);obtain⟨θ₂',hθ₂',h2'⟩:=h6 η;let θ₂:=π-θ₂'
 have hθ₂:θ₂∈Ioo 0 π:=⟨by linarith[hθ₂'.2],by linarith[hθ₂'.1]⟩
 have h2:η≤qf θ₂:=by have:=qC hθ₂'; linarith
 have h8:θ₁≤θ₂:=by
  by_contra hgt; push Not at hgt
  linarith[q9 hθ₂ hθ₁ hgt]
 obtain⟨θ,hθ_mem,hθ_eq⟩:=intermediate_value_Icc h8
  (qr.continuousOn.mono (Icc_subset_Ioo hθ₁.1 hθ₂.2)) ⟨by linarith,h2⟩
 exact ⟨θ,Icc_subset_Ioo hθ₁.1 hθ₂.2 hθ_mem,hθ_eq⟩
def q1 (η:ℝ):ℝ:=(qw η).choose
lemma q2 (η:ℝ):q1 η∈Ioo 0 π:=(qw η).choose_spec.1
lemma q8 (η:ℝ):qf (q1 η)=η:=(qw η).choose_spec.2
lemma qt {θ:ℝ} (hθ:θ∈Ioo 0 π):q1 (qf θ)=θ :=q9.injOn (q2 _) hθ (q8 _)
lemma qD (η:ℝ):q1 (-η)=π-q1 η:=by
 have hθ:=q2 η;have h1:π-q1 η∈Ioo 0 π:=⟨by linarith[hθ.2],by linarith[hθ.1]⟩
 apply q9.injOn (q2 _) h1
 rw[q8,qC hθ,q8]
lemma qo:ContDiff ℝ ∞ q1:=by
 rw[contDiff_iff_contDiffAt];intro η;set θ:=q1 η;have hθ:θ∈Ioo 0 π:=q2 η
 have h7:BM qf θ:=qr.contDiffAt (isOpen_Ioo.mem_nhds hθ)
 have hd:BQ qf (q0 θ) θ:=q7 hθ;have ha:q0 θ≠0:=(qj hθ).ne'
 let L:ℝ ≃L[ℝ] ℝ:=ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (q0 θ) ha)
 have h8:BR qf (L:ℝ →L[ℝ] ℝ) θ:=by
  refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp[L,smul_eq_mul]
 have h5:HasStrictFDerivAt qf (L:ℝ →L[ℝ] ℝ) θ :=
  h7.hasStrictFDerivAt' h8 (by simp)
 have h6:=h7.to_localInverse h8 (by simp)
 rw[q8 η] at h6
 refine h6.congr_of_eventuallyEq ?_
 have h9:=h5.eventually_right_inverse
 have h4:∀ᶠ y in nhds (qf θ),h5.localInverse qf L θ y∈Ioo 0 π :=
  h5.localInverse_continuousAt.eventually
   (by simp only[h5.localInverse_apply_image]; exact isOpen_Ioo.mem_nhds hθ)
 rw[q8 η] at h9 h4;filter_upwards [h9,h4] with y hy hym
 exact q9.injOn (q2 y) hym ((q8 y).trans hy.symm)
lemma qx (η:ℝ):BQ q1 (q0 (q1 η))⁻¹ η:=by
 have hd:BQ q1 (deriv q1 η) η :=
  (qo.contDiffAt.differentiableAt (by simp)).hasDerivAt
 have hc:=(q7 (q2 η)).comp η hd
 have h5:BQ (qf∘q1) 1 η :=
  (hasDerivAt_id' η).congr_of_eventuallyEq (Bm fun y=>q8 y)
 have h4:q0 (q1 η)*deriv q1 η=1:=hc.unique h5;have hne:q0 (q1 η)≠0:=(qj (q2 η)).ne'
 have:deriv q1 η=(q0 (q1 η))⁻¹ :=eq_inv_of_mul_eq_one_right h4
 rwa[← this]
def qG (s t:ℝ):ℝ :=2*s^3*t^2/(√(1-s^2*t^2) *(√(1-s^2*t^2+4*s^3*t^3)+√(1-s^2*t^2)))
def qk (s:ℝ):ℝ := ∫ t in (0:ℝ)..1,qG s t
lemma qd {s t:ℝ} (hs : |s| < 1/3) (ht : |t| ≤ 1) :
  0<1-s^2*t^2∧0<1-s^2*t^2+4*s^3*t^3:=by
 have h4 : |s*t| < 1/3:=by
  rw[abs_mul]
  calc |s| * |t| ≤ |s| * 1:=Bt ht (abs_nonneg s)
    _<1/3:=by linarith
 have h2:(s*t)^2<1/9:=by nlinarith[abs_lt.mp h4]
 have h3 : -(1/27:ℝ)<(s*t)^3:=by nlinarith[abs_lt.mp h4,sq_nonneg (s*t)]
 exact ⟨by nlinarith,by nlinarith⟩
lemma qm {r:ℝ} {K:ℝ × ℝ→ℝ} (hK:∀ p:ℝ × ℝ,|p.1| ≤ r→p.2∈Icc (0:ℝ) 1→BM K p) :
  BL (fun u => ∫ t in (0:ℝ)..1,K (u,t)) (Ioo (-r) r):=by
 apply contDiffOn_infty.mpr;intro n s₀ hs₀
 suffices hp:∀ (k:ℕ) (K:ℝ × ℝ→ℝ),(∀ p:ℝ × ℝ,|p.1| ≤ r→p.2∈Icc (0:ℝ) 1→BM K p) →
   ∀ s∈Ioo (-r) r,ContDiffAt ℝ k (fun u => ∫ t in (0:ℝ)..1,K (u,t)) s from
  (hp n K hK s₀ hs₀).contDiffWithinAt
 intro k
 induction k with
 | zero =>
   intro K hK s hs
   push_cast; rw[contDiffAt_zero]
   refine⟨Ioo (-r) r,isOpen_Ioo.mem_nhds hs,fun u hu => ?_⟩
   have h5:ContinuousOn K (Icc (-r) r×ˢIcc (0:ℝ) 1):=fun p hp =>
    (hK p (abs_le.mpr hp.1) hp.2).continuousAt.continuousWithinAt
   have h6:IsCompact (Icc (-r) r×ˢIcc (0:ℝ) 1) :=isCompact_Icc.prod isCompact_Icc
   obtain⟨M,hM⟩:=h6.exists_bound_of_continuousOn h5
   refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (F:=fun w t=>K (w,t)) (μ:=volume) (bound:=fun _=>M) ?_ ?_
    Bs ?_
   · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hu)] with w hw
     have h7:ContinuousOn (fun t=>K (w,t)) (uIoc 0 1):=fun t ht =>
      ((hK (w,t) (abs_lt.mpr hw).le (Ioc_subset_Icc_self
       (by simpa [uIoc_of_le zero_le_one] using ht))).continuousAt.comp
       (continuous_const.prodMk Bh).continuousAt).continuousWithinAt
     exact h7.aestronglyMeasurable measurableSet_uIoc
   · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hu)] with w hw
     refine Bm fun t ht => ?_
     exact hM (w,t) ⟨Ioo_subset_Icc_self hw,Ioc_subset_Icc_self
      (by simpa [uIoc_of_le zero_le_one] using ht)⟩
   · refine Bm fun t ht => ?_
     have h8:t∈Icc (0:ℝ) 1:=Ioc_subset_Icc_self
      (by simpa [uIoc_of_le zero_le_one] using ht)
     have hd:ContinuousAt K (u,t):=(hK (u,t) (abs_lt.mpr hu).le h8).continuousAt
     exact (hd.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt
 | succ k ih =>
   intro K hK s hs;let K':ℝ × ℝ→ℝ:=fun p=>deriv (fun u=>K (u,p.2)) p.1
   have h9:∀ p:ℝ × ℝ,|p.1| ≤ r→p.2∈Icc (0:ℝ) 1→BM K' p:=by
    intro p hp1 hp2
    have h1:BM (fun q=>fderiv ℝ K q (1,0)) p :=
     (BV ℝ ((1:ℝ),(0:ℝ))).contDiff.contDiffAt.comp p
      ((hK p hp1 hp2).fderiv_right (m:=∞) (by simp))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [((hK p hp1 hp2).of_le (m:=(2:ℕ)) (WithTop.coe_le_coe.mpr le_top)).eventually
      (by simp)] with q hq
    exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1
     ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
   have h4:ContinuousOn K' (Icc (-r) r×ˢIcc (0:ℝ) 1):=fun p hp =>
    (h9 p (abs_le.mpr hp.1) hp.2).continuousAt.continuousWithinAt
   obtain⟨M,hM⟩:=(isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h4
   have ha:∀ u∈Ioo (-r) r,BQ (fun w => ∫ t in (0:ℝ)..1,K (w,t))
      (∫ t in (0:ℝ)..1,K' (u,t)) u:=by
    intro u hu
    refine(intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
     (F:=fun w t=>K (w,t)) (F':=fun w t=>K' (w,t))
     (μ:=volume) (bound:=fun _=>M) (isOpen_Ioo.mem_nhds hu)
     ?_ ?_ ?_ ?_ Bs ?_).2
    · filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
      have h7:ContinuousOn (fun t=>K (w,t)) (uIoc 0 1):=fun t ht =>
       ((hK (w,t) (abs_lt.mpr hw).le (Ioc_subset_Icc_self
        (by simpa [uIoc_of_le zero_le_one] using ht))).continuousAt.comp
        (continuous_const.prodMk Bh).continuousAt).continuousWithinAt
      exact h7.aestronglyMeasurable measurableSet_uIoc
    · exact ((show ContinuousOn (fun t=>K (u,t)) (uIcc 0 1) from fun t ht =>
       ((hK (u,t) (abs_lt.mpr hu).le
        (by simpa [uIcc_of_le zero_le_one] using ht)).continuousAt.comp
        (continuous_const.prodMk
          Bh).continuousAt).continuousWithinAt)).intervalIntegrable
    · have hc:ContinuousOn (fun t=>K' (u,t)) (uIoc 0 1):=fun t ht =>
       ((h9 (u,t) (abs_lt.mpr hu).le (Ioc_subset_Icc_self
        (by simpa [uIoc_of_le zero_le_one] using ht))).continuousAt.comp
        (continuous_const.prodMk Bh).continuousAt).continuousWithinAt
      exact hc.aestronglyMeasurable measurableSet_uIoc
    · refine Bm fun t ht w hw =>
       hM (w,t) ⟨Ioo_subset_Icc_self hw,Ioc_subset_Icc_self
        (by simpa [uIoc_of_le zero_le_one] using ht)⟩
    · refine Bm fun t ht w (hw:w∈Ioo (-r) r) => ?_
      have h8:t∈Icc (0:ℝ) 1:=Ioc_subset_Icc_self
       (by simpa [uIoc_of_le zero_le_one] using ht)
      have hb:BQ (fun x=>K (x,t)) _ w :=
       ((hK (w,t) (abs_lt.mpr hw).le h8).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt w
        ((hasDerivAt_id' w).prodMk (hasDerivAt_const w t))
      simpa only [K',hb.deriv] using hb
   rw[show ((k+1:ℕ):ℕ∞ω)=(k:ℕ∞ω)+1 by norm_cast,contDiffAt_succ_iff_hasFDerivAt]
   refine⟨fun u=>ContinuousLinearMap.smulRight (1:ℝ →L[ℝ] ℝ) (∫ t in (0:ℝ)..1,K' (u,t)),?_,?_⟩
   · exact ⟨Ioo (-r) r,isOpen_Ioo.mem_nhds hs,fun u hu=>(ha u hu).hasFDerivAt⟩
   · exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.contDiffAt.comp s
      (ih K' h9 s hs)
lemma qg:BL qk (Ioo (-1/3:ℝ) (1/3)):=by
 intro s₀ hs₀;have h9 : |s₀| < 1/3:=abs_lt.mpr ⟨by linarith[hs₀.1],hs₀.2⟩
 let r:ℝ:=(|s₀| + 1/3)/2;have h6:r<1/3:=by simp[r]; linarith
 have h5 : |s₀| < r:=by simp[r]; linarith
 let W:Set (ℝ × ℝ):=Ioo (-r) r×ˢIcc (0:ℝ) 1
 have h7:∀ p:ℝ × ℝ,|p.1| < 1/3 → |p.2| ≤ 1 →
   BM (uncurry qG) p:=by
  intro p hp1 hp2;obtain⟨hd1,hd2⟩:=qd hp1 hp2
  have cs:BM (Prod.fst:ℝ × ℝ→ℝ) p:=contDiff_fst.contDiffAt
  have ct:BM (Prod.snd:ℝ × ℝ→ℝ) p:=contDiff_snd.contDiffAt
  have hc:BM (fun q:ℝ × ℝ=>1-q.1^2*q.2^2) p :=
   contDiffAt_const.sub ((cs.pow 2).mul (ct.pow 2))
  have hd:BM
    (fun q:ℝ × ℝ=>1-q.1^2*q.2^2+4*q.1^3*q.2^3) p :=
   hc.add ((contDiffAt_const.mul (cs.pow 3)).mul (ct.pow 3))
  have h8:BM (fun q:ℝ × ℝ=>√(1-q.1^2*q.2^2)) p :=hc.sqrt hd1.ne'
  have ha:BM
    (fun q:ℝ × ℝ=>√(1-q.1^2*q.2^2+4*q.1^3*q.2^3)) p :=
   hd.sqrt hd2.ne'
  have hb:BM (fun q:ℝ × ℝ=>2*q.1^3*q.2^2) p :=
   (contDiffAt_const.mul (cs.pow 3)).mul (ct.pow 2)
  have h4:0<√(1-p.1^2*p.2^2) *
    (√(1-p.1^2*p.2^2+4*p.1^3*p.2^3) +
     √(1-p.1^2*p.2^2)):=by
   have:=sqrt_pos.mpr hd1; have:=sqrt_pos.mpr hd2; positivity
  exact hb.div (h8.mul (ha.add h8)) h4.ne'
 exact ((qm (r:=r) (K:=uncurry qG)
  (fun p hp1 hp2=>h7 p (CG hp1 h6)
   (abs_le.mpr ⟨by linarith[hp2.1],hp2.2⟩))).contDiffAt
  (isOpen_Ioo.mem_nhds (abs_lt.mp h5))).contDiffWithinAt
lemma qH:qk 0=0:=by simp[qk,qG]
def qE (u:ℝ):ℝ :=2*u^2/(√(1-u^2) *(√(1-u^2+4*u^3)+√(1-u^2)))
lemma qy {s:ℝ} (hs:s∈Ioo (0:ℝ) (1/3)) :
  qk s = ∫ u in (0:ℝ)..s,qE u:=by
 have h:=intervalIntegral.integral_comp_mul_left (fun u=>qE u) (a:=(0:ℝ)) (b:=1) hs.1.ne'
 simp only[mul_zero,mul_one,smul_eq_mul] at h
 have h1:s * ∫ t in (0:ℝ)..1,qE (s*t) = ∫ u in (0:ℝ)..s,qE u:=by
  rw[h,mul_inv_cancel_left₀ hs.1.ne']
 rw[← h1,← Bz,qk]
 refine By fun t _ => ?_
 simp only[qG,qE]; ring
def qa:ℝ :=qf (arcsin (1/6))-qk (1/6)-(1/2:ℝ)*log (1/6)
lemma qA {s:ℝ} (hs:s∈Ioo (0:ℝ) (1/3)) :
  qf (arcsin s)=(1/2:ℝ)*log s+qk s+qa:=by
 have h5:∀ u∈Ioo (0:ℝ) (1/3),arcsin u∈Ioo 0 π:=fun u hu =>
  ⟨arcsin_pos.mpr hu.1,CG (Real.arcsin_le_pi_div_two u)
   (by linarith[pi_pos])⟩
 let D:ℝ→ℝ:=fun u=>qf (arcsin u)-(1/2:ℝ)*log u-qk u
 have hf:∀ u∈Ioo (0:ℝ) (1/3),BQ D 0 u:=by
  intro u hu;have h6 : |u| < 1/3:=abs_lt.mpr ⟨by linarith[hu.1],hu.2⟩
  have he:0<1-u^2:=by nlinarith[abs_lt.mp h6]
  have hg:0<1-u^2+4*u^3:=by
   have h:=(qd h6 (show |(1:ℝ)| ≤ 1 by norm_num)).2
   linarith
  have hi:=(q7 (h5 u hu)).comp u
   (hasDerivAt_arcsin (by linarith[hu.1]) (by linarith[hu.2]))
  have hj:=(hasDerivAt_log hu.1.ne').const_mul (1/2:ℝ)
  have h4:ContinuousOn qE (Ioo (0:ℝ) (1/3)):=by
   intro w hw
   obtain⟨w1,w2⟩:=qd (abs_lt.mpr ⟨by linarith[hw.1],hw.2⟩)
    (show |(1:ℝ)| ≤ 1 by norm_num)
   have w1:0<1-w^2:=by linarith[w1]
   have w2:0<1-w^2+4*w^3:=by linarith[w2]
   have ha:√(1-w^2) *
     (√(1-w^2+4*w^3)+√(1-w^2))≠0 :=
    (mul_pos (sqrt_pos.mpr w1) (add_pos (sqrt_pos.mpr w2) (sqrt_pos.mpr w1))).ne'
   exact ((continuousAt_const.mul (continuousAt_id.pow 2)).div
    (((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt).mul
     (((continuousAt_const.sub (continuousAt_id.pow 2)).add
      (continuousAt_const.mul (continuousAt_id.pow 3))).sqrt.add
      (continuousAt_const.sub (continuousAt_id.pow 2)).sqrt))
    ha).continuousWithinAt
  have h7:ContinuousOn qE (uIcc 0 u):=by
   rw[uIcc_of_le hu.1.le];intro w hw
   obtain⟨w1,w2⟩:=qd (abs_lt.mpr ⟨by linarith[hw.1],CG hw.2 hu.2⟩)
    (show |(1:ℝ)| ≤ 1 by norm_num)
   have w1:0<1-w^2:=by linarith[w1]
   have w2:0<1-w^2+4*w^3:=by linarith[w2]
   have ha:√(1-w^2) *
     (√(1-w^2+4*w^3)+√(1-w^2))≠0 :=
    (mul_pos (sqrt_pos.mpr w1) (add_pos (sqrt_pos.mpr w2) (sqrt_pos.mpr w1))).ne'
   exact ((continuousAt_const.mul (continuousAt_id.pow 2)).div
    (((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt).mul
     (((continuousAt_const.sub (continuousAt_id.pow 2)).add
      (continuousAt_const.mul (continuousAt_id.pow 3))).sqrt.add
      (continuousAt_const.sub (continuousAt_id.pow 2)).sqrt))
    ha).continuousWithinAt
  have hk:BQ qk (qE u) u :=
   (intervalIntegral.integral_hasDerivAt_right h7.intervalIntegrable
    ⟨Ioo (0:ℝ) (1/3),isOpen_Ioo.mem_nhds hu,h4.aestronglyMeasurable measurableSet_Ioo⟩
    (h4.continuousAt (isOpen_Ioo.mem_nhds hu))).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw using qy hw)
  refine((hi.sub hj).sub hk).congr_deriv ?_
  have hl:sin (arcsin u)=u:=sin_arcsin (by linarith[hu.1]) (by linarith[hu.2])
  simp only[q0,qE,hl,cos_arcsin,sq_sqrt he.le];set s1:=√(1-u^2);set s2:=√(1-u^2+4*u^3)
  have hh:0 < s1:=sqrt_pos.mpr he;have hm:0 < s2:=sqrt_pos.mpr hg
  have h8:s2^2-s1^2=4*u^3:=by
   rw[sq_sqrt hg.le,sq_sqrt he.le]; ring
  have h9:s2+s1≠0:=(add_pos hm hh).ne';have hd:u≠0:=hu.1.ne';have hb:s1≠0:=hh.ne'
  field_simp[hd,hb,h9]
  nlinarith[h8]
 have hc:D s=D (1/6) :=
  (convex_Ioo (0:ℝ) (1/3)).is_const_of_fderivWithin_eq_zero
   (fun u hu=>(hf u hu).differentiableAt.differentiableWithinAt)
   (fun u hu=>by
    rw[fderivWithin_of_isOpen isOpen_Ioo hu]
    ext; simp[(hf u hu).deriv])
   hs (show (1/6:ℝ)∈Ioo 0 (1/3) by norm_num)
 simp only[D,qa] at hc ⊢; linarith
def qz (s:ℝ):ℝ:=s*exp (2*qk s+2*qa)
lemma qB:BL qz (Ioo (-1/3:ℝ) (1/3)) :=
 contDiffOn_id.mul (((contDiffOn_const.mul qg).add BY).exp)
lemma qv:qz 0=0:=by simp[qz]
lemma qh:BQ qz (exp (2*qa)) 0:=by
 have hB:DifferentiableAt ℝ qk 0 :=
  (qg.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num))).differentiableAt (by simp)
 have hd:=(hasDerivAt_id' (0:ℝ)).mul
  (((hB.hasDerivAt.const_mul 2).add (hasDerivAt_const 0 (2*qa))).exp)
 have h4:qk 0=0:=by simp[qk,qG]
 refine hd.congr_deriv ?_
 simp[h4]
lemma qq {s:ℝ} (hs:s∈Ioo (0:ℝ) (1/3)) :
  qz s=exp (2*qf (arcsin s)):=by
 rw[qA hs,qz,show 2*((1/2:ℝ)*log s+qk s+qa) =
  log s+(2*qk s+2*qa) by ring,exp_add (log s),exp_log hs.1]
lemma qs :
  ∃ (δ:ℝ) (Phi Q:ℝ→ℝ),0 < δ ∧BL Phi (Ioo (-δ) δ) ∧BL Q (Ioo (-δ) δ) ∧
   Phi 0=0∧Q 0=(exp (2*qa))⁻¹ ∧
   (∀ q∈Ioo (-δ) δ,Phi q=q*Q q∧0 < Q q ∧ |Phi q| < 1/3) ∧
   (∀ q∈Ioo (0:ℝ) δ,Phi q=sin (q1 ((1/2:ℝ)*log q)) ∧
    q1 ((1/2:ℝ)*log q) < π/2):=by
 have hG:BM qz 0:=qB.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num))
 have hO:exp (2*qa)≠0:=(exp_pos _).ne'
 let L:ℝ ≃L[ℝ] ℝ:=ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hO)
 have hP:BR qz (L:ℝ →L[ℝ] ℝ) 0:=by
  refine qh.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp[L,smul_eq_mul]
 have ha:HasStrictFDerivAt qz (L:ℝ →L[ℝ] ℝ) 0 :=
  hG.hasStrictFDerivAt' hP (by simp)
 let Phi:ℝ→ℝ:=ha.localInverse qz L 0
 have hb:Phi 0=0:=by
  simpa [Phi,qv] using ha.localInverse_apply_image
 have hn:BM Phi 0:=by
  have h:=hG.to_localInverse hP (by simp)
  rwa[qv] at h
 have hx:∀ᶠ q in nhds (0:ℝ),qz (Phi q)=q:=by
  simpa [Phi,qv] using ha.eventually_right_inverse
 have hC:∀ᶠ s in nhds (0:ℝ),Phi (qz s)=s:=ha.eventually_left_inverse
 obtain⟨r₁,hr₁,hleft_b⟩:=Metric.eventually_nhds_iff.mp hC
 have h7:ContinuousAt (deriv qz) 0 :=
  ((BV ℝ (1:ℝ)).contDiff.contDiffAt.comp (0:ℝ)
   (hG.fderiv_right (m:=∞) (by simp))).continuousAt
 have he:∀ᶠ s in nhds (0:ℝ),deriv qz s≠0 :=
  h7.eventually_ne (by rw[qh.deriv]; exact hO)
 obtain⟨r₂,hr₂,hdPsi_b⟩:=Metric.eventually_nhds_iff.mp he;let r₀:ℝ:=min (1/3) (min r₁ r₂)
 have hQ:0 < r₀:=lt_min (by norm_num) (lt_min hr₁ hr₂)
 have hz:∀ᶠ q in nhds (0:ℝ),|Phi q| < r₀:=by
  have hR:∀ᶠ y in nhds (Phi 0),|y| < r₀:=by
   rw[hb];filter_upwards [ball_mem_nhds (0:ℝ) hQ] with y hy
   simpa [Real.dist_eq] using hy
  exact hn.continuousAt.eventually hR
 have h8:∀ᶠ q in nhds (0:ℝ),
   BM Phi q∧(qz (Phi q)=q ∧ |Phi q| < 1/3):=by
  have ho:∀ᶠ q in nhds (0:ℝ),qz (Phi q)=q ∧ |Phi q| < r₀ :=hx.and hz
  obtain⟨δ₁,hδ₁,hb₁⟩:=Metric.eventually_nhds_iff.mp ho
  filter_upwards [ball_mem_nhds (0:ℝ) hδ₁] with q hq
  obtain⟨hPq,hPr⟩:=hb₁ hq;have hH : |Phi q| < 1/3:=CH hPr (min_le_left _ _)
  have hI : |Phi q| < r₁:=CH hPr ((min_le_right _ _).trans (min_le_left _ _))
  have hJ : |Phi q| < r₂:=CH hPr ((min_le_right _ _).trans (min_le_right _ _))
  refine⟨?_,hPq,hH⟩
  set s:=Phi q
  have hf:BM qz s :=
   qB.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith[(abs_lt.mp hH).1],(abs_lt.mp hH).2⟩)
  have hD:deriv qz s≠0:=hdPsi_b (by simpa [Real.dist_eq] using hJ)
  let Ls:ℝ ≃L[ℝ] ℝ:=ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv qz s) hD)
  have hs:BR qz (Ls:ℝ →L[ℝ] ℝ) s :=
   (hf.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v=>by simp[Ls,smul_eq_mul])
  have h5:HasStrictFDerivAt qz (Ls:ℝ →L[ℝ] ℝ) s :=
   hf.hasStrictFDerivAt' hs (by simp)
  have hg:=hf.to_localInverse hs (by simp)
  rw[hPq] at hg
  refine hg.congr_of_eventuallyEq ?_
  have hu:=h5.eventually_right_inverse
  have hv:∀ᶠ y in nhds (qz s),dist (h5.localInverse qz Ls s y) 0 < r₁ :=
   h5.localInverse_continuousAt.eventually
    (by rw[h5.localInverse_apply_image]
        filter_upwards [ball_mem_nhds s (sub_pos.mpr hI)] with y hy
        have h1 : |y-s| < r₁ - |s| := by simpa [Real.dist_eq] using hy
        have h2:=abs_add_le (y-s) s;rw[sub_add_cancel] at h2
        show dist y 0 < r₁
        rw[Real.dist_eq,sub_zero]; linarith)
  rw[hPq] at hu hv;filter_upwards [hu,hv] with y hy hyl
  have:=hleft_b hyl
  rwa[hy] at this
 obtain⟨δ₀,hδ₀,hball₀⟩:=Metric.eventually_nhds_iff.mp h8
 let Q:ℝ→ℝ:=fun q => ∫ t in (0:ℝ)..1,deriv Phi (t*q)
 have hh:BL Phi (Ioo (-δ₀) δ₀):=fun q hq =>
  (hball₀ (by simpa [Real.dist_eq] using abs_lt.mpr hq)).1.contDiffWithinAt
 have h6:BL (deriv Phi) (Ioo (-δ₀) δ₀):=fun q hq =>
  ((BV ℝ (1:ℝ)).contDiff.contDiffAt.comp q
   ((hball₀ (by simpa [Real.dist_eq] using abs_lt.mpr hq)).1.fderiv_right
    (m:=∞) (by simp))).contDiffWithinAt
 have h4:∀ q∈Ioo (-δ₀) δ₀,Phi q=q*Q q:=by
  intro q hq;have hqa : |q| < δ₀:=abs_lt.mpr hq
  have hK:∀ t∈Icc (0:ℝ) 1,
    BQ (fun τ=>Phi (τ*q)) (q*deriv Phi (t*q)) t:=by
   intro t ht
   have hS : |t*q| < δ₀:=by
    rw[abs_mul,abs_of_nonneg ht.1]
    calc t * |q| ≤ 1 * |q| := Bu ht.2 (abs_nonneg q)
      _ < δ₀:=by linarith
   have hd:=((hball₀ (show dist (t*q) 0 < δ₀ by
    rw[Real.dist_eq,sub_zero]; exact hS)).1.differentiableAt (by simp)).hasDerivAt
   have hc:=hd.comp t ((hasDerivAt_id' t).mul_const q);exact hc.congr_deriv (by simp[mul_comm])
  have hp:ContinuousOn (fun t=>q*deriv Phi (t*q)) (uIcc 0 1):=by
   rw[uIcc_of_le zero_le_one]
   refine continuousOn_const.mul (h6.continuousOn.comp
    (continuousOn_id.mul continuousOn_const) fun t ht=>abs_lt.mp ?_)
   rw[abs_mul,abs_of_nonneg ht.1]
   calc t * |q| ≤ 1 * |q| := Bu ht.2 (abs_nonneg q)
     _ < δ₀:=by linarith
  have hA:=intervalIntegral.integral_eq_sub_of_hasDerivAt
   (fun t ht=>hK t (by simpa [uIcc_of_le zero_le_one] using ht))
   hp.intervalIntegrable
  rw[Bz] at hA;simp only[one_mul,zero_mul,hb,sub_zero] at hA
  exact hA.symm
 have hi:BL Q (Ioo (-δ₀) δ₀):=by
  intro q₀ hq₀;let r:ℝ:=(|q₀| + δ₀)/2;have hr:r < δ₀:=by simp[r]; linarith[abs_lt.mpr hq₀]
  have hT:q₀∈Ioo (-r) r:=abs_lt.mp (by simp[r]; linarith[abs_lt.mpr hq₀])
  refine(qm (r:=r) (K:=fun p=>deriv Phi (p.2*p.1)) (fun p hp1 hp2 => ?_)
   ).contDiffAt (isOpen_Ioo.mem_nhds hT)|>.contDiffWithinAt
  have hm:p.2*p.1∈Ioo (-δ₀) δ₀:=abs_lt.mp (by
   rw[abs_mul,abs_of_nonneg hp2.1];linarith[mul_le_mul hp2.2 hp1 (abs_nonneg p.1) zero_le_one])
  exact (h6.contDiffAt (isOpen_Ioo.mem_nhds hm)).comp p
   (contDiff_snd.contDiffAt.mul contDiff_fst.contDiffAt)
 have hj:Q 0=(exp (2*qa))⁻¹ := by
  have h:=ha.to_localInverse; rw[qv] at h
  have hU:deriv Phi 0=(exp (2*qa))⁻¹ := by
   simpa [Phi,L,ContinuousLinearEquiv.unitsEquivAut_apply] using h.hasFDerivAt.hasDerivAt.deriv
  simp[Q,hU]
 have hV:0 < Q 0:=by rw[hj]; positivity
 have hk:∀ᶠ q in nhds (0:ℝ),0 < Q q :=
  (hi.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith,hδ₀⟩)).eventually
   (lt_mem_nhds hV)
 obtain⟨δ₁,hδ₁,hb₁⟩:=Metric.eventually_nhds_iff.mp hk;let δ:=min δ₀ δ₁;have hδ:0 < δ:=lt_min hδ₀ hδ₁
 refine⟨δ,Phi,Q,hδ,hh.mono (Ioo_subset_Ioo (by linarith[min_le_left δ₀ δ₁])
   (min_le_left δ₀ δ₁)),
  hi.mono (Ioo_subset_Ioo (by linarith[min_le_left δ₀ δ₁]) (min_le_left δ₀ δ₁)),
  hb,hj,fun q hq => ?_,fun q hq => ?_⟩
 · have hB:q∈Ioo (-δ₀) δ₀ :=
    ⟨CG (neg_le_neg (min_le_left δ₀ δ₁)) hq.1,CH hq.2 (min_le_left _ _)⟩
   have hL:dist q 0 < δ₁:=by
    simpa [Real.dist_eq] using CH (abs_lt.mpr hq) (min_le_right _ _)
   exact ⟨h4 q hB,hb₁ hL,
    (hball₀ (by simpa [Real.dist_eq] using abs_lt.mpr hB)).2.2⟩
 · have hB:q∈Ioo (-δ₀) δ₀ :=
    ⟨by linarith[hq.1],CH hq.2 (min_le_left _ _)⟩
   have hL:dist q 0 < δ₁:=by
    simpa [Real.dist_eq,abs_of_pos hq.1] using CH hq.2 (min_le_right _ _)
   have hE:0 < Q q:=hb₁ hL;have hw:0 < Phi q:=by rw[h4 q hB]; exact mul_pos hq.1 hE
   have hM:Phi q<1/3:=(abs_lt.mp
    (hball₀ (by simpa [Real.dist_eq] using abs_lt.mpr hB)).2.2).2
   have hF:qz (Phi q)=q :=
    (hball₀ (by simpa [Real.dist_eq] using abs_lt.mpr hB)).2.1
   rw[qq ⟨hw,hM⟩] at hF
   have hN:qf (arcsin (Phi q))=(1/2:ℝ)*log q:=by
    have:=congrArg log hF
    rw[log_exp] at this; linarith
   have h9:arcsin (Phi q) < π/2:=by
    rw[← arcsin_one];exact arcsin_lt_arcsin (by linarith) (by linarith) (by norm_num)
   have hl:arcsin (Phi q)∈Ioo 0 π :=
    ⟨arcsin_pos.mpr hw,lt_trans h9 (by linarith[pi_pos])⟩
   have hW:q1 ((1/2:ℝ)*log q)=arcsin (Phi q):=by
    rw[← hN,qt hl]
   rw[hW,sin_arcsin (by linarith) (by linarith)]
   exact ⟨rfl,h9⟩
def Ah (p:Ai):Euc 3 :=if p.1 2=1 then e3 0 0 1 else if p.1 2 = -1 then e3 0 0 (-1)
 else
  let η:ℝ:=(1/2:ℝ)*log ((1-p.1 2)/(1+p.1 2));let sc:ℝ:=√(sin (q1 η)/(1-p.1 2^2))
  e3 (sc*p.1 0) (sc*p.1 1) (cos (q1 η))
lemma q4 (p:Ai):p.1 0^2+p.1 1^2+p.1 2^2=1:=by
 have h1:‖p.1‖=1:=mem_sphere_zero_iff_norm.mp p.2;have h:‖p.1‖^2=1:=by rw[h1,one_pow]
 rw[norm_sq_eq] at h;simpa [Fin.sum_univ_three,sq_abs] using h
lemma qn (p:Ai) : |p.1 2| ≤ 1:=by
 have h:=q4 p
 exact abs_le.mpr ⟨by nlinarith[sq_nonneg (p.1 0),sq_nonneg (p.1 1)],
  by nlinarith[sq_nonneg (p.1 0),sq_nonneg (p.1 1)]⟩
lemma q6 {p:Ai} (h1:p.1 2≠1) (h2:p.1 2 ≠ -1) :
  -1 < p.1 2∧p.1 2<1:=by
 have h:=abs_le.mp (qn p);exact ⟨CI h.1 h2.symm,CI h.2 h1⟩
lemma AV:range Ah=AZ:=by
 refine Subset.antisymm ?_ ?_
 · rintro _ ⟨p,rfl⟩
   change (Ah p 0^2+Ah p 1^2)^2+Ah p 2^2=1
   by_cases h1:p.1 2=1
   · simp[Ah,h1,e3]
   · by_cases h2:p.1 2 = -1
     · have hc:(-1:ℝ)≠1:=by norm_num
       simp only[Ah,h2,hc,↓reduceIte,e3];change (0^2+0^2)^2+(-1:ℝ)^2=1; norm_num
     · obtain⟨hlo,hhi⟩:=q6 h1 h2
       have hd:0<1-p.1 2^2:=by nlinarith
       set η:ℝ:=(1/2:ℝ)*log ((1-p.1 2)/(1+p.1 2))
       have he:0 < sin (q1 η) :=CU (q2 η).1 (q2 η).2
       have hm:p.1 0^2+p.1 1^2=1-p.1 2^2:=by linarith[q4 p]
       simp only[Ah,h1,h2,↓reduceIte,e3]
       change ((√(sin (q1 η)/(1-p.1 2^2))*p.1 0)^2 +
         (√(sin (q1 η)/(1-p.1 2^2))*p.1 1)^2)^2 +
        cos (q1 η)^2=1
       have hf:(√(sin (q1 η)/(1-p.1 2^2))*p.1 0)^2 +(√(sin (q1 η)/(1-p.1 2^2))*p.1 1)^2 =
         √(sin (q1 η)/(1-p.1 2^2))^2*(p.1 0^2+p.1 1^2):=by
        ring
       rw[hf,sq_sqrt (div_pos he hd).le,hm,div_mul_cancel₀ _ hd.ne',sin_sq_add_cos_sq]
 · intro y hy
   have hy':(y 0^2+y 1^2)^2+y 2^2=1:=hy
   by_cases hr0:y 0^2+y 1^2=0
   · have hj:y 0=0:=by nlinarith[sq_nonneg (y 0),sq_nonneg (y 1)]
     have hk:y 1=0:=by nlinarith[sq_nonneg (y 0),sq_nonneg (y 1)]
     have hn:y 2^2=1:=by nlinarith
     rcases sq_eq_one_iff.mp hn with hz | hz
     · refine⟨⟨e3 0 0 1,by simp[e3,EuclideanSpace.norm_eq,Fin.sum_univ_three]⟩,?_⟩
       ext m; fin_cases m<;>simp[Ah,e3,hj,hk,hz]
     · refine⟨⟨e3 0 0 (-1),by simp[e3,EuclideanSpace.norm_eq,Fin.sum_univ_three]⟩,?_⟩
       have hc:(-1:ℝ)≠1:=by norm_num
       ext m; fin_cases m<;>simp[Ah,e3,hj,hk,hz,hc]
   · have h4:0 < y 0^2+y 1^2:=CI (by positivity) (Ne.symm hr0)
     have h9 : -1 < y 2:=by nlinarith[CF h4]
     have ha:y 2<1:=by nlinarith[CF h4]
     let θ:ℝ:=arccos (y 2);have hθ:θ∈Ioo 0 π :=⟨Real.arccos_pos.mpr ha,Real.arccos_lt_pi.mpr h9⟩
     have hcosθ:cos θ=y 2:=Real.cos_arccos h9.le ha.le
     have hsinθ:sin θ=y 0^2+y 1^2:=by
      rw[Real.sin_arccos,show 1-y 2^2=(y 0^2+y 1^2)^2 by linarith,
       sqrt_sq h4.le]
     let η:ℝ:=qf θ;let q:ℝ:=exp (2*η);have hg:0 < q:=exp_pos _;let z:ℝ:=(1-q)/(1+q)
     have hb : -1 < z∧z<1:=by
      have hl:0<1+q:=by linarith
      exact ⟨by rw[lt_div_iff₀ hl]; linarith,by rw[div_lt_iff₀ hl]; linarith⟩
     have hd:1-z^2=4*q/(1+q)^2:=by
      simp only[z]; field_simp[show (1+q)≠0 by linarith]; ring
     have h5:0<1-z^2:=by nlinarith
     let sc:ℝ:=√(sin θ/(1-z^2));have h6:0 < sc:=sqrt_pos.mpr (div_pos (hsinθ▸h4) h5)
     let u:Euc 3:=e3 (y 0/sc) (y 1/sc) z
     have h7:u∈sphere (0:Euc 3) 1:=by
      rw[mem_sphere,dist_zero_right]
      suffices h:‖u‖^2=1 by nlinarith[norm_nonneg u]
      rw[norm_sq_eq];simp only[Fin.sum_univ_three,norm_eq_abs,sq_abs,u,e3,Fin.isValue]
      change (y 0/sc)^2+(y 1/sc)^2+z^2=1
      have hh:sc^2=(y 0^2+y 1^2)/(1-z^2):=by
       rw[← hsinθ]; exact sq_sqrt (div_pos (hsinθ▸h4) h5).le
      have:(y 0/sc)^2+(y 1/sc)^2=(y 0^2+y 1^2)/sc^2:=by ring
      rw[this,hh]; field_simp[h4.ne',h5.ne']; ring
     refine⟨⟨u,h7⟩,?_⟩
     have h1:z≠1:=hb.2.ne;have h2:z ≠ -1:=hb.1.ne'
     have hi:(1-z)/(1+z)=q:=by
      simp only[z]; field_simp[show (1+q)≠0 by linarith]; ring
     have hη_eq:(1/2:ℝ)*log ((1-z)/(1+z))=η:=by
      rw[hi,log_exp]; ring
     have ho:q1 ((1/2:ℝ)*log ((1-z)/(1+z)))=θ:=by
      rw[hη_eq]; exact qt hθ
     have hp:u 2=z:=rfl;have hq:u 0=y 0/sc:=rfl;have hr:u 1=y 1/sc:=rfl
     have h8:Ah ⟨u,h7⟩=e3 (sc*(y 0/sc)) (sc*(y 1/sc)) (cos θ):=by
      simp only[Ah,hp,hq,hr,h1,h2,↓reduceIte]; rw[ho]
     rw[h8,mul_div_cancel₀ _ h6.ne',mul_div_cancel₀ _ h6.ne',hcosθ]
     ext m; fin_cases m<;>rfl
lemma AR:Injective Ah:=by
 intro p₁ p₂ heq;have hf:Ah p₁ 2=Ah p₂ 2:=congrArg (fun v=>v 2) heq
 have h6:∀ p:Ai,p.1 2≠1→p.1 2 ≠ -1 →
   -1 < Ah p 2∧Ah p 2<1:=by
  intro p a b
  have hg:(Ah p) 2=cos (q1 ((1/2:ℝ) *
    log ((1-p.1 2)/(1+p.1 2)))):=by
   simp only[Ah,a,b,↓reduceIte]; rfl
  change -1<(Ah p) 2∧(Ah p) 2<1;have hθ:=q2 ((1/2:ℝ)*log ((1-p.1 2)/(1+p.1 2)))
  refine⟨?_,?_⟩
  · rw[hg,← cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
  · rw[hg]; simpa only [cos_zero] using
     Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
 have h4:∀ p:Ai,∀ s:ℝ,s^2=1→p.1 2=s→p.1=e3 0 0 s:=by
  intro p s hs h9;have ha:=q4 p;rw[h9,hs] at ha
  have h0:p.1 0=0:=by nlinarith[sq_nonneg (p.1 0),sq_nonneg (p.1 1)]
  have h1:p.1 1=0:=by nlinarith[sq_nonneg (p.1 0),sq_nonneg (p.1 1)]
  ext m; fin_cases m<;>simp[e3,h0,h1,h9]
 have h7:∀ p:Ai,p.1 2=1→Ah p 2=1:=fun p h=>by
  simp only[Ah,h,↓reduceIte]; rfl
 have h5:∀ p:Ai,p.1 2 = -1→Ah p 2 = -1:=fun p h=>by
  have hh:(-1:ℝ)≠1:=by norm_num
  simp only[Ah,h,hh,↓reduceIte]; rfl
 by_cases a1:p₁.1 2=1
 · have b1:p₂.1 2=1:=by
    by_contra hb1
    by_cases hb2:p₂.1 2 = -1
    · linarith[h7 p₁ a1,h5 p₂ hb2]
    · linarith[h7 p₁ a1,(h6 p₂ hb1 hb2).2]
   exact Subtype.ext ((h4 p₁ 1 (by norm_num) a1).trans
    (h4 p₂ 1 (by norm_num) b1).symm)
 · by_cases a2:p₁.1 2 = -1
   · have b2:p₂.1 2 = -1:=by
      by_contra hb2
      by_cases hb1:p₂.1 2=1
      · linarith[h5 p₁ a2,h7 p₂ hb1]
      · linarith[h5 p₁ a2,(h6 p₂ hb1 hb2).1]
     exact Subtype.ext ((h4 p₁ (-1) (by norm_num) a2).trans
      (h4 p₂ (-1) (by norm_num) b2).symm)
   · have b1:p₂.1 2≠1:=fun hb1=>by linarith[(h6 p₁ a1 a2).2,h7 p₂ hb1]
     have b2:p₂.1 2 ≠ -1:=fun hb2=>by linarith[(h6 p₁ a1 a2).1,h5 p₂ hb2]
     set η₁:=(1/2:ℝ)*log ((1-p₁.1 2)/(1+p₁.1 2));set η₂:=(1/2:ℝ)*log ((1-p₂.1 2)/(1+p₂.1 2))
     have hb:cos (q1 η₁)=cos (q1 η₂):=by
      have c1:Ah p₁ 2=cos (q1 η₁):=by simp only[Ah,a1,a2,↓reduceIte]; rfl
      have c2:Ah p₂ 2=cos (q1 η₂):=by simp only[Ah,b1,b2,↓reduceIte]; rfl
      linarith
     have hc:q1 η₁=q1 η₂ :=
      Real.injOn_cos (Ioo_subset_Icc_self (q2 η₁)) (Ioo_subset_Icc_self (q2 η₂)) hb
     have hη:η₁=η₂:=by rw[← q8 η₁,hc,q8]
     obtain⟨l1,u1⟩:=q6 a1 a2;obtain⟨l2,u2⟩:=q6 b1 b2
     have hd:log ((1-p₁.1 2)/(1+p₁.1 2)) =
       log ((1-p₂.1 2)/(1+p₂.1 2)):=by
      change (1/2:ℝ)*_=(1/2:ℝ)*_ at hη; linarith
     have he:=Real.log_injOn_pos
      (mem_Ioi.mpr (div_pos (by linarith) (by linarith)))
      (mem_Ioi.mpr (div_pos (by linarith) (by linarith))) hd
     have h9:p₁.1 2=p₂.1 2:=by
      field_simp[show 1+p₁.1 2≠0 by linarith,show 1+p₂.1 2≠0 by linarith] at he
      linarith
     have h8:0<√(sin (q1 η₂)/(1-p₂.1 2^2)) :=
      sqrt_pos.mpr (div_pos (CU (q2 η₂).1 (q2 η₂).2)
       (by nlinarith))
     have hi:p₁.1 0=p₂.1 0:=by
      have h0:=congrArg (fun v=>v 0) heq
      simp only[Ah,a1,a2,b1,b2,↓reduceIte,e3,Fin.isValue] at h0
      change √(sin (q1 η₁)/(1-p₁.1 2^2))*p₁.1 0 =√(sin (q1 η₂)/(1-p₂.1 2^2))*p₂.1 0 at h0
      rw[hc,h9] at h0;exact mul_left_cancel₀ h8.ne' h0
     have hj:p₁.1 1=p₂.1 1:=by
      have h0:=congrArg (fun v=>v 1) heq
      simp only[Ah,a1,a2,b1,b2,↓reduceIte,e3,Fin.isValue] at h0
      change √(sin (q1 η₁)/(1-p₁.1 2^2))*p₁.1 1 =√(sin (q1 η₂)/(1-p₂.1 2^2))*p₂.1 1 at h0
      rw[hc,h9] at h0;exact mul_left_cancel₀ h8.ne' h0
     exact Subtype.ext (by ext m; fin_cases m<;>simp[hi,hj,h9])
lemma qF {E:Type*} [AddCommGroup E] (A B:E →+ Euc 3) {c:ℝ}
  (h:∀ v,@inner ℝ (Euc 3) _ (A v) (A v)=c * @inner ℝ (Euc 3) _ (B v) (B v)) (v w:E) :
  @inner ℝ (Euc 3) _ (A v) (A w)=c * @inner ℝ (Euc 3) _ (B v) (B w):=by
 have ha:=h (v+w);simp only[map_add,inner_add_left,inner_add_right,h v,h w] at ha
 have h1 : @inner ℝ (Euc 3) _ (A w) (A v) = @inner ℝ (Euc 3) _ (A v) (A w):=real_inner_comm _ _
 have h2 : @inner ℝ (Euc 3) _ (B w) (B v) = @inner ℝ (Euc 3) _ (B v) (B w):=real_inner_comm _ _
 linear_combination (ha-h1+c*h2)/2
lemma qp (p:Ai) :
  Injective (mfderiv (𝓡 2) (𝓡 3) Bl p):=by
 intro v w hvw;let _:Fact (Module.finrank ℝ (Euc 3)=2+1):=⟨by simp⟩
 let b:ContDiffBump (p.1:Euc 3):=⟨1/4,1/2,by norm_num,by norm_num⟩
 let y:Euc 3→Euc 3:=fun x=>b x•x+(1-b x)•p.1
 have h4:∀ x:Euc 3,y x≠0:=fun x h0=>by
  by_cases hlt:dist x p.1<1/2
  · have h1:‖y x-p.1‖=b x*‖x-p.1‖:=by
     rw[show y x-p.1=b x•(x-p.1) by simp only[y]; module,
      norm_smul,norm_eq_abs,abs_of_nonneg b.nonneg]
    rw[h0,zero_sub,norm_neg,mem_sphere_zero_iff_norm.mp p.2] at h1
    have hf:‖x-p.1‖≤1/2:=by rw[← dist_eq_norm]; exact hlt.le
    have hg:b x≤1:=b.le_one;linarith[mul_le_mul hg hf (norm_nonneg _) zero_le_one]
  · have hh:b x=0:=b.zero_of_le_dist (not_lt.mp hlt)
    have hb:p.1≠0:=fun hp0=>by simpa [hp0] using mem_sphere_zero_iff_norm.mp p.2
    simp[y,hh,hb] at h0
 let g:Euc 3→Euc 3:=fun x=>‖y x‖⁻¹ • y x
 have h7:ContDiff ℝ ∞ y :=
  (b.contDiff.smul contDiff_id).add ((contDiff_const.sub b.contDiff).smul contDiff_const)
 have ha:ContDiff ℝ ∞ g:=contDiff_iff_contDiffAt.mpr fun x =>
  ((h7.contDiffAt.norm ℝ (h4 x)).inv (norm_ne_zero_iff.mpr (h4 x))).smul h7.contDiffAt
 have h5:∀ x,g x∈sphere (0:Euc 3) 1:=fun x=>by
  rw[mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,
   inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h4 x))]
 let hc:Euc 3→Ai:=codRestrict g _ h5
 have h6:MDifferentiableAt (𝓡 3) (𝓡 2) hc p.1 :=
  (ContMDiff.codRestrict_sphere (n:=2) ha.contMDiff h5).contMDiffAt.mdifferentiableAt
   (by simp)
 have hi:hc∘Bl=ᶠ[nhds p] (id:Ai→Ai):=by
  have hd:ContinuousAt Bl p:=continuous_subtype_val.continuousAt
  filter_upwards [hd (closedBall_mem_nhds p.1 (by norm_num:(0:ℝ)<1/4))]
   with q hq
  apply Subtype.ext
  have hj:b q.1=1:=b.one_of_mem_closedBall hq;simp[hc,g,y,hj,mem_sphere_zero_iff_norm.mp q.2]
 have h9:MDifferentiableAt (𝓡 2) (𝓡 3) Bl p :=
  (contMDiff_coe_sphere (n:=2) (m:=∞)).contMDiffAt.mdifferentiableAt (by simp)
 have h8:=hi.mfderiv_eq.symm.trans (CE p h6 h9);rw[mfderiv_id (I := 𝓡 2)] at h8
 have h0:=congrArg (fun L=>L (v-w)) h8
 have he:mfderiv (𝓡 2) (𝓡 3) Bl p (v-w)=0:=by rw[map_sub,hvw,sub_self]
 simp only[ContinuousLinearMap.coe_comp,Function.comp_apply,he,map_zero] at h0
 exact sub_eq_zero.mp h0
lemma qc {f g:Euc 3→ℝ} {f' g':Euc 3 →L[ℝ] ℝ} {x:Euc 3}
  (hf:BR f f' x) (hg:BR g g' x) (hne:g x≠0) :
  BR (fun y=>f y/g y) ((g x^2)⁻¹ • (g x•f'-f x•g')) x:=by
 have hd:=hf.mul ((hasDerivAt_inv hne).comp_hasFDerivAt x hg)
 refine(hd.congr_of_eventuallyEq (Bm fun y =>
  div_eq_mul_inv (f y) (g y))).congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
 simp only[add_apply,sub_apply,smul_apply,smul_eq_mul,Function.comp_apply];field_simp[hne]; ring
lemma ql {Phi Q:ℝ→ℝ} {δ:ℝ} (hδ:0 < δ) (hPhi_sm:BL Phi (Ioo (-δ) δ))
  (hQ_sm:BL Q (Ioo (-δ) δ))
  (hPhi0:Phi 0=0) (hQ0p:0 < Q 0) (sgn:ℝ) (hsgn:sgn=1∨sgn = -1)
  (p u:Euc 3) (hp0:p 0=0) (hp1:p 1=0) (hp2:p 2=sgn) (hu2:u 2=0) :
  let F:Euc 3→Euc 3:=fun x =>
   let q:=(1-sgn*x 2)/(1+sgn*x 2);let sc:=√(Q q)/(1+sgn*x 2)
   e3 (sc*x 0) (sc*x 1) (sgn*√(1-Phi q^2))
  ‖fderiv ℝ F p u‖^2=(Q 0/4)*‖u‖^2:=by
 intro F
 have hs2:sgn*p 2=1:=by rcases hsgn with rfl | rfl<;>simp[hp2]
 have he:1+sgn*p 2=2:=by linarith
 have hh:1-sgn*p 2=0:=by linarith
 have h9:(1-sgn*p 2)/(1+sgn*p 2)=0:=by rw[hh,he]; norm_num
 have hb:∀ i:Fin 3,ContDiff ℝ ∞ (fun x:Euc 3=>x i):=fun i =>
  (BU (𝕜 := ℝ) i).contDiff
 have hc:BM (fun y:Euc 3=>(1-sgn*y 2)/(1+sgn*y 2)) p :=
  (contDiffAt_const.sub (contDiffAt_const.mul (hb 2).contDiffAt)).div
   (contDiffAt_const.add (contDiffAt_const.mul (hb 2).contDiffAt)) (by linarith)
 have h7:(1-sgn*p 2)/(1+sgn*p 2)∈Ioo (-δ) δ:=by
  rw[h9]; exact ⟨by linarith,hδ⟩
 have h4:BM (fun y:Euc 3 =>
   √(Q ((1-sgn*y 2)/(1+sgn*y 2)))/(1+sgn*y 2)) p :=
  (((hQ_sm.contDiffAt (isOpen_Ioo.mem_nhds h7)).comp p hc).sqrt
   (show Q ((1-sgn*p 2)/(1+sgn*p 2))≠0 by rw[h9]; exact hQ0p.ne')).div
   (contDiffAt_const.add (contDiffAt_const.mul (hb 2).contDiffAt)) (by linarith)
 have h6:DifferentiableAt ℝ (fun y:Euc 3 =>
   √(Q ((1-sgn*y 2)/(1+sgn*y 2)))/(1+sgn*y 2)) p :=
  h4.differentiableAt (by simp)
 have h5:√(Q ((1-sgn*p 2)/(1+sgn*p 2)))/(1+sgn*p 2) =
   √(Q 0)/2:=by rw[h9,he]
 have hn:BR (fun x:Euc 3=>(1-sgn*x 2)/(1+sgn*x 2))
   ((-sgn/2)•BU (𝕜 := ℝ) 2) p:=by
  have hi:BR (fun x:Euc 3=>sgn*x 2)
    (sgn•BU (𝕜 := ℝ) 2) p :=
   ((BU (𝕜 := ℝ) (2:Fin 3)).hasFDerivAt (x:=p)).const_mul sgn
  refine(qc ((hasFDerivAt_const (1:ℝ) p).sub hi) ((hasFDerivAt_const (1:ℝ) p).add hi)
   (show (1:ℝ)+sgn*p 2≠0 by linarith)).congr_fderiv
   (ContinuousLinearMap.ext fun y => ?_)
  change ((1+sgn*p 2)^2)⁻¹ * ((1+sgn*p 2)*(0-sgn*y 2) - (1-sgn*p 2)*(0+sgn*y 2))=(-sgn/2)*y 2
  rw[he,hh]; ring
 have hf:BQ Phi (deriv Phi 0) ((1-sgn*p 2)/(1+sgn*p 2)) :=
  h9.symm▸((hPhi_sm.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith,hδ⟩)).differentiableAt
   (by simp)).hasDerivAt
 have hj:=((((hasFDerivAt_const (1:ℝ) p).sub ((hf.comp_hasFDerivAt p hn).pow 2)).sqrt
  (show 1-Phi ((1-sgn*p 2)/(1+sgn*p 2))^2≠0 by
   rw[h9,hPhi0]; norm_num)).const_mul sgn)
 have hg:DifferentiableAt ℝ F p:=by
  have h0:=(h4.mul (hb 0).contDiffAt).differentiableAt (by simp)
  have h1:=(h4.mul (hb 1).contDiffAt).differentiableAt (by simp)
  have h2:=hj.differentiableAt;rw[differentiableAt_euclidean];intro m; fin_cases m
  · exact h0
  · exact h1
  · exact h2
 have hk:(1:Fin 3)≠0:=by intro h; cases h
 have hl:(2:Fin 3)≠0:=by intro h; cases h
 have hm:(2:Fin 3)≠1:=by intro h; cases h
 have h8:∀ m:Fin 3,(fderiv ℝ F p u) m =if m=0 then (√(Q 0)/2)*u 0
   else if m=1 then (√(Q 0)/2)*u 1 else 0:=by
  intro m
  have ho:(fderiv ℝ F p u) m=fderiv ℝ (fun x:Euc 3=>F x m) p u :=
   (congrArg (fun L=>L u) ((BU (𝕜 := ℝ) m).hasFDerivAt.comp p hg.hasFDerivAt).fderiv).symm
  rw[ho];fin_cases m
  · have hd:=h6.hasFDerivAt.mul (BU (𝕜 := ℝ) (0:Fin 3)).hasFDerivAt
    have ha:=congrArg (fun L=>L u) hd.fderiv
    change fderiv ℝ (fun x:Euc 3=>F x 0) p u =
     (√(Q ((1-sgn*p 2)/(1+sgn*p 2)))/(1+sgn*p 2))*u 0 +p 0*_ at ha
    simp only[Fin.zero_eta,Fin.isValue,↓reduceIte];rw[ha,h5,hp0,zero_mul,add_zero]
  · have hd:=h6.hasFDerivAt.mul (BU (𝕜 := ℝ) (1:Fin 3)).hasFDerivAt
    have ha:=congrArg (fun L=>L u) hd.fderiv
    change fderiv ℝ (fun x:Euc 3=>F x 1) p u =
     (√(Q ((1-sgn*p 2)/(1+sgn*p 2)))/(1+sgn*p 2))*u 1 +p 1*_ at ha
    simp only[Fin.mk_one,Fin.isValue,hk,↓reduceIte];rw[ha,h5,hp1,zero_mul,add_zero]
  · have ha:=congrArg (fun L=>L u) hj.fderiv
    simp only[Fin.reduceFinMk,Fin.isValue,hl,hm,↓reduceIte];simpa [F,e3,h9,hPhi0,hu2] using ha
 rw[norm_sq_eq,norm_sq_eq]
 simp only[Fin.sum_univ_three,norm_eq_abs,sq_abs,h8,hu2,↓reduceIte,Fin.isValue,hk,hl,hm]
 nlinarith[sq_sqrt hQ0p.le,sq_nonneg (u 0),sq_nonneg (u 1)]
lemma qu (p:Ai) (hl : -1 < p.1 2) (hu:p.1 2<1)
  (u:Euc 3) (horth:p.1 0*u 0+p.1 1*u 1+p.1 2*u 2=0) :
  let Fmid:Euc 3→Euc 3:=fun x =>
   let η:=(1/2:ℝ)*log ((1-x 2)/(1+x 2));let sc:=√(sin (q1 η)/(1-x 2^2))
   e3 (sc*x 0) (sc*x 1) (cos (q1 η))
  let η:=(1/2:ℝ)*log ((1-p.1 2)/(1+p.1 2))
  ‖fderiv ℝ Fmid p.1 u‖^2=(sin (q1 η)/(1-p.1 2^2))*‖u‖^2:=by
 intro Fmid η;set z:=p.1 2;set θ:=q1 η;have h6:0<1-z^2:=by nlinarith
 have hθ:θ∈Ioo 0 π:=q2 η;have hsθ:0 < sin θ:=CU hθ.1 hθ.2
 have hrθ:0 < cos θ^2+4*sin θ^3:=qe hθ;have hc:0<1+z:=by linarith
 have he:0<1-z:=by linarith
 set dη:ℝ := -(1-z^2)⁻¹
 have hd:BR (fun x:Euc 3=>(1/2:ℝ)*log ((1-x 2)/(1+x 2)))
   (dη•BU (𝕜 := ℝ) 2) p.1:=by
  have hq:=qc ((hasFDerivAt_const (1:ℝ) p.1).sub
    (BU (𝕜 := ℝ) (2:Fin 3)).hasFDerivAt)
   ((hasFDerivAt_const (1:ℝ) p.1).add (BU (𝕜 := ℝ) (2:Fin 3)).hasFDerivAt) hc.ne'
  refine((hq.log (div_pos he hc).ne').const_mul (1/2:ℝ)).congr_fderiv
   (ContinuousLinearMap.ext fun y => ?_)
  simp only[dη,z,smul_apply,sub_apply,neg_apply,Pi.sub_apply,Pi.add_apply,
   smul_eq_mul,zero_sub,zero_add]
  have hp:(BU (𝕜 := ℝ) (2:Fin 3)) p.1=p.1 2:=rfl;rw[hp]; field_simp[hc.ne',he.ne',h6.ne']; ring
 set dθ:ℝ:=(q0 θ)⁻¹ * dη
 have h9:BR (fun x:Euc 3=>q1 ((1/2:ℝ)*log ((1-x 2)/(1+x 2))))
   (dθ•BU (𝕜 := ℝ) 2) p.1:=by
  refine((qx η).comp_hasFDerivAt p.1 hd).congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  simp only[smul_apply,smul_eq_mul]; exact (mul_assoc _ _ _).symm
 set sc:ℝ:=√(sin θ/(1-z^2));have h5:0 < sc:=sqrt_pos.mpr (div_pos hsθ h6)
 have h8:sc^2=sin θ/(1-z^2):=sq_sqrt (div_pos hsθ h6).le
 set h4:ℝ:=(cos θ*dθ*(1-z^2)+2*z*sin θ) /(2*sc*(1-z^2)^2)
 have hb:BR (fun x:Euc 3 =>
   √(sin (q1 ((1/2:ℝ)*log ((1-x 2)/(1+x 2)))) /(1-x 2^2)))
   (h4•BU (𝕜 := ℝ) 2) p.1:=by
  have hf:BR (fun x:Euc 3=>sin (q1 ((1/2:ℝ)*log ((1-x 2)/(1+x 2)))))
    ((cos θ*dθ)•BU (𝕜 := ℝ) 2) p.1:=by
   refine((hasDerivAt_sin θ).comp_hasFDerivAt p.1 h9).congr_fderiv
    (ContinuousLinearMap.ext fun y => ?_)
   simp only[smul_apply,smul_eq_mul]; ring
  have hg:BR (fun x:Euc 3=>1-x 2^2)
    ((-2*z)•BU (𝕜 := ℝ) 2) p.1 :=
   ((hasFDerivAt_const (1:ℝ) p.1).sub ((BU (𝕜 := ℝ) (2:Fin 3)).hasFDerivAt.pow 2)).congr_fderiv
    (ContinuousLinearMap.ext fun y=>by
     simp only[z,sub_apply,smul_apply,zero_apply,nsmul_eq_mul,smul_eq_mul]
     change 0-2*p.1 2^(2-1)*(BU (𝕜 := ℝ) 2) y = -2*p.1 2*(BU (𝕜 := ℝ) 2) y; ring)
  refine((qc hf hg h6.ne').sqrt (div_pos hsθ h6).ne').congr_fderiv
   (ContinuousLinearMap.ext fun y => ?_)
  simp only[h4,smul_apply,sub_apply,smul_eq_mul]
  change 1/(2*sc)*(((1-z^2)^2)⁻¹ *
   ((1-z^2)*(cos θ*dθ*(BU (𝕜 := ℝ) 2) y) - sin θ*(-2*z*(BU (𝕜 := ℝ) 2) y))) =
   (cos θ*dθ*(1-z^2)+2*z*sin θ) /(2*sc*(1-z^2)^2)*(BU (𝕜 := ℝ) 2) y
  field_simp[h6.ne',h5.ne']; ring
 have h7:BR (fun x:Euc 3 =>
   cos (q1 ((1/2:ℝ)*log ((1-x 2)/(1+x 2)))))
   ((-sin θ*dθ)•BU (𝕜 := ℝ) 2) p.1:=by
  refine((hasDerivAt_cos θ).comp_hasFDerivAt p.1 h9).congr_fderiv
   (ContinuousLinearMap.ext fun y => ?_)
  simp only[smul_apply,smul_eq_mul]; ring
 have hn:=hb.mul (BU (𝕜 := ℝ) (0:Fin 3)).hasFDerivAt
 have ho:=hb.mul (BU (𝕜 := ℝ) (1:Fin 3)).hasFDerivAt
 have hr:DifferentiableAt ℝ Fmid p.1:=by
  rw[differentiableAt_euclidean]; intro m; fin_cases m
  · exact hn.differentiableAt
  · exact ho.differentiableAt
  · exact h7.differentiableAt
 have hh:fderiv ℝ Fmid p.1 u =
   e3 (h4*u 2*p.1 0+sc*u 0) (h4*u 2*p.1 1+sc*u 1)
    (-sin θ*dθ*u 2):=by
  ext m
  have hs:(fderiv ℝ Fmid p.1 u) m=fderiv ℝ (fun x:Euc 3=>Fmid x m) p.1 u :=
   (congrArg (fun L=>L u) ((BU (𝕜 := ℝ) m).hasFDerivAt.comp p.1 hr.hasFDerivAt).fderiv).symm
  rw[hs];fin_cases m
  · have ha:fderiv ℝ (fun x:Euc 3=>Fmid x 0) p.1 u=sc*u 0+p.1 0*(h4*u 2) :=
     congrArg (fun L=>L u) hn.fderiv
    change fderiv ℝ (fun x:Euc 3=>Fmid x 0) p.1 u=h4*u 2*p.1 0+sc*u 0;linarith
  · have ha:fderiv ℝ (fun x:Euc 3=>Fmid x 1) p.1 u=sc*u 1+p.1 1*(h4*u 2) :=
     congrArg (fun L=>L u) ho.fderiv
    change fderiv ℝ (fun x:Euc 3=>Fmid x 1) p.1 u=h4*u 2*p.1 1+sc*u 1;linarith
  · exact congrArg (fun L=>L u) h7.fderiv
 rw[hh,← h8,norm_sq_eq,norm_sq_eq];simp only[Fin.sum_univ_three,norm_eq_abs,sq_abs,e3,Fin.isValue]
 change (h4*u 2*p.1 0+sc*u 0)^2+(h4*u 2*p.1 1+sc*u 1)^2 +
   (-sin θ*dθ*u 2)^2 =
  sc^2*(u 0^2+u 1^2+u 2^2)
 have ht:p.1 0^2+p.1 1^2=1-z^2:=by linarith[q4 p]
 have hi:p.1 0*u 0+p.1 1*u 1 = -z*u 2:=by linarith[horth]
 have hdθ_sq:dθ^2=4*sin θ^2 /
   ((cos θ^2+4*sin θ^3)*(1-z^2)^2):=by
  simp only[dθ,q0,dη];have hv:√(cos θ^2+4*sin θ^3)≠0 :=(sqrt_pos.mpr hrθ).ne'
  field_simp[hsθ.ne',hv,h6.ne']
  rw[sq_sqrt hrθ.le]; ring
 have hj:(h4*u 2*p.1 0+sc*u 0)^2+(h4*u 2*p.1 1+sc*u 1)^2 +
   (-sin θ*dθ*u 2)^2-sc^2*(u 0^2+u 1^2+u 2^2) =
  u 2^2*(h4^2*(1-z^2)-2*sc*h4*z +
   sin θ^2*dθ^2-sc^2):=by
  linear_combination h4^2*u 2^2*ht+2*sc*h4*u 2*hi
 suffices hcoef:h4^2*(1-z^2)-2*sc*h4*z +
   sin θ^2*dθ^2-sc^2=0 by rw[hcoef,mul_zero] at hj; linarith
 have h1:h4^2*(1-z^2)-2*sc*h4*z =
   (cos θ^2*dθ^2*(1-z^2)^2-4*z^2*sin θ^2) /
    (4*sin θ*(1-z^2)^2):=by
  have hk:(cos θ*dθ*(1-z^2)+2*z*sin θ)^2 - 4*z*sc^2*(1-z^2)*(cos θ*dθ*(1-z^2)+2*z*sin θ) =
    cos θ^2*dθ^2*(1-z^2)^2-4*z^2*sin θ^2:=by
   rw[show 4*z*sc^2*(1-z^2)=4*z*(sc^2*(1-z^2)) by ring,
    h8,div_mul_cancel₀ _ h6.ne']; ring
  have hm:4*sc^2*(1-z^2)^3=4*sin θ*(1-z^2)^2:=by
   rw[h8]; field_simp[h6.ne']
  calc h4^2*(1-z^2)-2*sc*h4*z
      = ((cos θ*dθ*(1-z^2)+2*z*sin θ)^2 - 4*z*sc^2*(1-z^2) *(cos θ*dθ*(1-z^2)+2*z*sin θ)) /
          (4*sc^2*(1-z^2)^3):=by
        simp only[h4]; field_simp[h5.ne',h6.ne']; ring
    _=_:=by rw[hk,hm]
 rw[h1,h8,hdθ_sq];field_simp[hsθ.ne',hrθ.ne',h6.ne']; ring
lemma qI {δ:ℝ} (hδ:0 < δ) {Phi Q:ℝ→ℝ} (hQ_sm:BL Q (Ioo (-δ) δ))
  (hPQ:∀ q∈Ioo (-δ) δ,Phi q=q*Q q∧0 < Q q ∧ |Phi q| < 1/3)
  (hPsin:∀ q∈Ioo 0 δ,Phi q=sin (q1 ((1/2:ℝ)*log q)) ∧q1 ((1/2:ℝ)*log q) < π/2) :
  ∃ f₀:ℝ→ℝ,ContDiff ℝ ∞ f₀∧exp (f₀ 1)=Q 0/4 ∧exp (f₀ (-1))=Q 0/4 ∧
   ∀ s:ℝ,|s| < 1→exp (f₀ s) =
    sin (q1 ((1/2:ℝ)*log ((1-s)/(1+s))))/(1-s^2):=by
 let εs:ℝ:=min (1/2) (δ/(2+δ));have hεs:0 < εs:=lt_min (by norm_num) (div_pos hδ (by linarith))
 have h5:∀ {s:ℝ},|1-s| < εs→0 < s ∧ |(1-s)/(1+s)| < δ:=fun {s} hs=>by
  have h1 : |1-s| < 1/2:=CH hs (min_le_left _ _)
  have h2 : |1-s| < δ/(2+δ):=CH hs (min_le_right _ _)
  have h1s:3/2<1+s:=by linarith[(abs_lt.mp h1).2]
  refine⟨by linarith,?_⟩
  rw[abs_div,abs_of_pos (by linarith:0<1+s),div_lt_iff₀ (by linarith)]
  have h3 : |1-s| * (2+δ) < δ:=(lt_div_iff₀ (by linarith)).mp h2
  have h6 : |1-s| < δ/2:=h2.trans (div_lt_div_of_pos_left hδ two_pos (by linarith))
  nlinarith
 let h4:ℝ→ℝ:=fun s =>
  if |s| < 1 then log (sin (q1 ((1/2:ℝ)*log ((1-s)/(1+s))))/(1-s^2))
  else if 0 < s then log (Q ((1-s)/(1+s))/(1+s)^2)
  else log (Q ((1+s)/(1-s))/(1-s)^2)
 have h7:∀ s,|1-s| < εs →
   h4 s=log (Q ((1-s)/(1+s))/(1+s)^2):=fun s hs=>by
  obtain⟨hspos,hqlt⟩:=h5 hs
  by_cases hlt : |s| < 1
  · set q:=(1-s)/(1+s)
    have hk:0 < q:=div_pos (by linarith[(abs_lt.mp hlt).2]) (by linarith)
    simp only[h4,hlt,↓reduceIte]; congr 1
    rw[← (hPsin q ⟨hk,(abs_lt.mp hqlt).2⟩).1,(hPQ q (abs_lt.mp hqlt)).1,
     show 1-s^2=q*(1+s)^2 by
      simp only[q]; field_simp[show 1+s≠0 by linarith]; ring,
     mul_div_mul_left _ _ hk.ne']
  · simp[h4,hlt,hspos]
 have h8:∀ s,h4 (-s)=h4 s:=fun s=>by
  by_cases hlt : |s| < 1
  · have hη:(1/2:ℝ)*log ((1 - -s)/(1 + -s)) =
      -((1/2:ℝ)*log ((1-s)/(1+s))):=by
     rw[show (1 - -s)/(1 + -s)=((1-s)/(1+s))⁻¹ by rw[inv_div]; ring,
      log_inv]; ring
    have hf : |-s| < 1:=by rwa[abs_neg]
    simp only[h4,hlt,hf,↓reduceIte,hη,qD,sin_pi_sub,even_two.neg_pow]
  · have hf : ¬ |-s| < 1:=by rwa[abs_neg]
    by_cases hsp:0 < s
    · simp only[h4,hlt,hf,hsp,show ¬ 0 < -s by linarith,↓reduceIte]
      rw[show 1 + -s=1-s by ring,show 1 - -s=1+s by ring]
    · have hm:s<0:=CI (not_lt.mp hsp) fun h0=>hlt (by simp[h0])
      simp only[h4,hlt,hf,hsp,show 0 < -s by linarith,↓reduceIte]
      rw[show 1 + -s=1-s by ring,show 1 - -s=1+s by ring]
 have hb:BL h4 (Ioo (-1-εs) (1+εs)):=fun s hs=>by
  refine(?_:BM h4 s).contDiffWithinAt
  by_cases hlt : |s| < 1
  · obtain⟨hl,hu⟩:=abs_lt.mp hlt
    have hd:0<1+s:=by linarith
    have hg:0<1-s:=by linarith
    have hη:BM (fun t=>(1/2:ℝ)*log ((1-t)/(1+t))) s :=
     contDiffAt_const.mul (((contDiffAt_const.sub BZ).div
      (contDiffAt_const.add BZ) hd.ne').log (div_pos hg hd).ne')
    have hh:=contDiff_sin.contDiffAt.comp s (qo.contDiffAt.comp s hη)
    have hn:=q2 ((1/2:ℝ)*log ((1-s)/(1+s)))
    exact ((hh.div (contDiffAt_const.sub (contDiffAt_id.pow 2))
     (show (1:ℝ)-s^2≠0 by nlinarith)).log
     (div_pos (CU hn.1 hn.2)
      (show (0:ℝ)<1-s^2 by nlinarith)).ne').congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hl,hu⟩] with t ht; simp[h4,abs_lt.mpr ht])
  · have he:∀ u:ℝ,|1-u| < εs→BM h4 u:=fun u hcl=>by
     obtain⟨hup,hqlt⟩:=h5 hcl;have ho:=abs_lt.mp hqlt;have hi:0<1+u:=by linarith
     have hj:=(hQ_sm.contDiffAt (isOpen_Ioo.mem_nhds ho)).comp u
      ((contDiffAt_const.sub BZ).div (contDiffAt_const.add BZ) hi.ne')
     exact ((hj.div ((contDiffAt_const.add BZ).pow 2) (pow_ne_zero 2 hi.ne')).log
      (div_pos (hPQ _ ho).2.1 (CF hi)).ne').congr_of_eventuallyEq (by
       filter_upwards [isOpen_Ioo.mem_nhds (show u∈Ioo (1-εs) (1+εs) from
        ⟨by linarith[(abs_lt.mp hcl).2],by linarith[(abs_lt.mp hcl).1]⟩)] with t ht
       exact h7 t (abs_lt.mpr ⟨by linarith[ht.2],by linarith[ht.1]⟩))
    by_cases hsp:0 < s
    · have hs1:1≤s:=by by_contra h; exact hlt (abs_lt.mpr ⟨by linarith,lt_of_not_ge h⟩)
      exact he s (abs_lt.mpr ⟨by linarith[hs.2],by linarith⟩)
    · have hp:s ≤ -1:=by by_contra h; exact hlt (abs_lt.mpr ⟨lt_of_not_ge h,by linarith⟩)
      exact ((he (-s) (abs_lt.mpr ⟨by linarith[hs.1],by linarith⟩)).comp s
       contDiffAt_id.neg).congr_of_eventuallyEq
       (Bm fun t=>(h8 t).symm)
 let ha:ContDiffBump (0:ℝ):=⟨1+εs/3,1+2*εs/3,by positivity,by linarith⟩
 let f₀:ℝ→ℝ:=fun s=>if |s| < 1+2*εs/3 then ha s*h4 s else 0
 have hc:ContDiff ℝ ∞ f₀:=contDiff_iff_contDiffAt.mpr fun s=>by
  by_cases h1 : |s| < 1+εs*(3/4)
  · refine(ha.contDiffAt.mul (hb.contDiffAt (isOpen_Ioo.mem_nhds
     ⟨by linarith[(abs_lt.mp h1).1],by linarith[(abs_lt.mp h1).2]⟩))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp h1)] with t ht
    by_cases h2 : |t| < 1+2*εs/3
    · simp[f₀,h2]
    · simp[f₀,h2,ha.zero_of_le_dist (by simpa [Real.dist_eq,ha] using not_lt.mp h2)]
  · refine(contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually
     (lt_mem_nhds (show 1+2*εs/3 < |s| by linarith[not_lt.mp h1]))] with t ht
    simp[f₀,not_lt.mpr ht.le]
 have h9:∀ s:ℝ,|s| ≤ 1→f₀ s=h4 s:=fun s hs=>by
  have hq:ha s=1:=ha.one_of_mem_closedBall (by
   simp[mem_closedBall,ha]; linarith)
  simp[f₀,show |s| < 1+2*εs/3 by linarith,hq]
 have h1:exp (f₀ 1)=Q 0/4:=by
  rw[h9 1 (by norm_num),h7 1 (by simp[hεs]),
   show (1-(1:ℝ))/(1+1)=0 by norm_num,show ((1:ℝ)+1)^2=4 by norm_num]
  exact exp_log (div_pos (hPQ 0 ⟨by linarith,hδ⟩).2.1 (by norm_num))
 refine⟨f₀,hc,h1,?_,fun s hs => ?_⟩
 · rw[h9 (-1) (by norm_num),h8 1,← h9 1 (by norm_num),h1]
 · obtain⟨hl,hu⟩:=abs_lt.mp hs
   rw[h9 s hs.le]; simp only[h4,hs,↓reduceIte]
   exact exp_log (div_pos (CU (q2 _).1 (q2 _).2)
    (by nlinarith))
theorem AJ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ah ∧
    Topology.IsEmbedding Ah ∧
    (∀ p:Ai,Injective (mfderiv (𝓡 2) (𝓡 3) Ah p)) ∧
    ∃ f₀:ℝ→ℝ,ContDiff ℝ ∞ f₀∧exp (f₀ 1)=(exp (qa)^2*4)⁻¹ ∧
      ∀ (p:Ai) (v w:TangentSpace (𝓡 2) p),@inner ℝ (Euc 3) _ (mfderiv (𝓡 2) (𝓡 3) Ah p v)
          (mfderiv (𝓡 2) (𝓡 3) Ah p w) =
        exp (f₀ (p.1 2)) *
          @inner ℝ (Euc 3) _ (mfderiv (𝓡 2) (𝓡 3) Bl p v)
            (mfderiv (𝓡 2) (𝓡 3) Bl p w):=by
  obtain⟨δ,Phi,Q,hδ,hPhi_sm,hQ_sm,hPhi0,hQ0_eq,hPQ,hPsin⟩:=qs
  let Fmid:Euc 3→Euc 3:=fun x =>
    let η:=(1/2:ℝ)*log ((1-x 2)/(1+x 2));let sc:=√(sin (q1 η)/(1-x 2^2))
    e3 (sc*x 0) (sc*x 1) (cos (q1 η))
  let Fnorth:Euc 3→Euc 3:=fun x =>
    let q:=(1-x 2)/(1+x 2);let sc:=√(Q q)/(1+x 2)
    e3 (sc*x 0) (sc*x 1) (√(1-Phi q^2))
  let Fsouth:Euc 3→Euc 3:=fun x =>
    let q:=(1+x 2)/(1-x 2);let sc:=√(Q q)/(1-x 2)
    e3 (sc*x 0) (sc*x 1) (-√(1-Phi q^2))
  have h4:∀ i:Fin 3,ContDiff ℝ ∞ (fun x:Euc 3=>x i):=fun i =>
    (BU (𝕜 := ℝ) i).contDiff
  have h9:∀ {g:Euc 3→ℝ} {x:Euc 3},BM g x→0 < g x →
      BM (fun y=>√(g y)) x:=fun hg hpos=>hg.sqrt hpos.ne'
  have hf:∀ x:Euc 3,|x 2| < 1→BM Fmid x:=by
    intro x hx;obtain⟨hl,hu⟩:=abs_lt.mp hx
    have hη:BM (fun y:Euc 3=>(1/2:ℝ)*log ((1-y 2)/(1+y 2))) x :=
      contDiffAt_const.mul (((contDiffAt_const.sub (h4 2).contDiffAt).div
        (contDiffAt_const.add (h4 2).contDiffAt) (by linarith)).log
        (div_pos (by linarith) (by linarith)).ne')
    have v4:=qo.contDiffAt.comp x hη;have hO:=contDiff_sin.contDiffAt.comp x v4
    have hP:=contDiff_cos.contDiffAt.comp x v4
    have v5:BM (fun y:Euc 3=>1-y 2^2) x :=contDiffAt_const.sub ((h4 2).contDiffAt.pow 2)
    have hF:=h9 (hO.div v5 (by nlinarith))
      (div_pos (CU (q2 _).1 (q2 _).2) (by nlinarith))
    refine(equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun m => ?_)
    fin_cases m
    · exact hF.mul (h4 0).contDiffAt
    · exact hF.mul (h4 1).contDiffAt
    · exact hP
  have h5:∀ x:Euc 3,0 < x 2 → |(1-x 2)/(1+x 2)| < δ →
      BM Fnorth x:=by
    intro x hx hq;have hh:(1-x 2)/(1+x 2)∈Ioo (-δ) δ:=abs_lt.mp hq;obtain⟨_,hQpos,hPlt⟩:=hPQ _ hh
    have v6:0<1+x 2:=by linarith
    have hw:BM (fun y:Euc 3=>(1-y 2)/(1+y 2)) x :=
      (contDiffAt_const.sub (h4 2).contDiffAt).div (contDiffAt_const.add (h4 2).contDiffAt) v6.ne'
    have hQ:=(hQ_sm.contDiffAt (isOpen_Ioo.mem_nhds hh)).comp x hw
    have hR:=(hPhi_sm.contDiffAt (isOpen_Ioo.mem_nhds hh)).comp x hw
    have hF:=(h9 hQ hQpos).div (contDiffAt_const.add (h4 2).contDiffAt) v6.ne'
    have hz:=h9 (contDiffAt_const.sub (hR.pow 2))
      (show 0<1-Phi ((1-x 2)/(1+x 2))^2 by
        have ⟨v7,h2p⟩:=abs_lt.mp hPlt; nlinarith)
    refine(equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun m => ?_)
    fin_cases m
    · exact hF.mul (h4 0).contDiffAt
    · exact hF.mul (h4 1).contDiffAt
    · exact hz
  have ha:∀ x:Euc 3,x 2<0 → |(1+x 2)/(1-x 2)| < δ →
      BM Fsouth x:=by
    intro x hx hq
    have hy:ContDiff ℝ ∞ (fun y:Euc 3=>e3 (y 0) (y 1) (-y 2)) :=
      (equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun m=>by
        fin_cases m
        · exact h4 0
        · exact h4 1
        · exact (h4 2).neg)
    have hS : |(1-(e3 (x 0) (x 1) (-x 2)) 2)/(1+(e3 (x 0) (x 1) (-x 2)) 2)| < δ:=by
      have:(1-(e3 (x 0) (x 1) (-x 2)) 2)/(1+(e3 (x 0) (x 1) (-x 2)) 2) =
          (1+x 2)/(1-x 2):=by change (1 - -x 2)/(1 + -x 2)=_; ring
      rwa[this]
    have hi:=hy.contDiffAt.comp x
      ((h5 (e3 (x 0) (x 1) (-x 2)) (by change 0 < -x 2; linarith) hS).comp x
        hy.contDiffAt)
    refine hi.congr_of_eventuallyEq (Bm fun y => ?_)
    have v8:1 + -y 2=1-y 2:=by ring
    have v9:(1 - -y 2)/(1-y 2)=(1+y 2)/(1-y 2):=by ring
    have va:(e3 (y 0) (y 1) (-y 2)) 2 = -y 2:=rfl;have vb:(e3 (y 0) (y 1) (-y 2)) 0=y 0:=rfl
    have vc:(e3 (y 0) (y 1) (-y 2)) 1=y 1:=rfl
    ext m; fin_cases m <;>
      (dsimp only[Fsouth,Fnorth,Function.comp_apply]
       simp only[Fin.isValue,va,vb,vc,v8,v9]; rfl)
  have h6:∀ p:Ai,0 < p.1 2 → |(1-p.1 2)/(1+p.1 2)| < δ →
      Ah p=Fnorth p.1:=by
    intro p hpz hq
    by_cases h1:p.1 2=1
    · have hm:=q4 p; rw[h1] at hm
      have h0:p.1 0=0:=by nlinarith[sq_nonneg (p.1 0),sq_nonneg (p.1 1)]
      have hG:p.1 1=0:=by nlinarith[sq_nonneg (p.1 0),sq_nonneg (p.1 1)]
      simp[Ah,Fnorth,h1,h0,hG,hPhi0,e3]
    · have h2:p.1 2 ≠ -1:=by linarith
      obtain⟨_,hhi⟩:=q6 h1 h2;set q:=(1-p.1 2)/(1+p.1 2)
      have ho:0 < q:=div_pos (by linarith) (by linarith)
      have hA:q < δ:=(abs_lt.mp hq).2;obtain⟨hPqQ,hQpos,_⟩:=hPQ q ⟨by linarith,hA⟩
      obtain⟨hPs,hThlt⟩:=hPsin q ⟨ho,hA⟩;set η:=(1/2:ℝ)*log q
      have hC:√(sin (q1 η)/(1-p.1 2^2)) =
          √(Q q)/(1+p.1 2):=by
        have hT:sin (q1 η)/(1-p.1 2^2)=Q q/(1+p.1 2)^2:=by
          rw[← hPs,hPqQ]
          have:1-p.1 2^2=q*(1+p.1 2)^2:=by
            simp only[q]; field_simp[show 1+p.1 2≠0 by linarith]; ring
          rw[this,mul_div_mul_left _ _ ho.ne']
        rw[hT,Real.sqrt_div hQpos.le,sqrt_sq (by linarith)]
      have hv:cos (q1 η)=√(1-Phi q^2):=by
        have vd:0≤cos (q1 η) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith[(q2 η).1],hThlt.le⟩
        rw[hPs,show 1-sin (q1 η)^2=cos (q1 η)^2 by
          linarith[sin_sq_add_cos_sq (q1 η)],sqrt_sq vd]
      simp only[Ah,Fnorth,h1,h2,↓reduceIte];rw[hC,hv]
  have hb:∀ p:Ai,p.1 2<0 → |(1+p.1 2)/(1-p.1 2)| < δ →
      Ah p=Fsouth p.1:=by
    intro p hpz hq
    let pr:Ai:=⟨e3 (p.1 0) (p.1 1) (-p.1 2),by
      rw[mem_sphere,dist_zero_right]
      suffices h:‖e3 (p.1 0) (p.1 1) (-p.1 2)‖^2=1 by
        nlinarith[norm_nonneg (e3 (p.1 0) (p.1 1) (-p.1 2))]
      rw[norm_sq_eq];simp only[Fin.sum_univ_three,norm_eq_abs,sq_abs,Fin.isValue]
      change p.1 0^2+p.1 1^2+(-p.1 2)^2=1;linarith[q4 p]⟩
    have hS : |(1-pr.1 2)/(1+pr.1 2)| < δ:=by
      have:(1-pr.1 2)/(1+pr.1 2)=(1+p.1 2)/(1-p.1 2):=by
        change (1 - -p.1 2)/(1 + -p.1 2)=_; ring
      rwa[this]
    have hn:=h6 pr (by change 0 < -p.1 2; linarith) hS
    have hk:Ah p=e3 (Ah pr 0) (Ah pr 1) (-Ah pr 2):=by
      by_cases h2:p.1 2 = -1
      · have hD:pr.1 2=1:=by change -p.1 2=1; linarith
        simp only[Ah,h2,hD,↓reduceIte]
        norm_num; ext m; fin_cases m<;>simp[e3]
      · have h1:p.1 2≠1:=by linarith
        obtain⟨hlp,hup⟩:=q6 h1 h2;have hD:pr.1 2≠1:=by change -p.1 2≠1; linarith
        have hU:pr.1 2 ≠ -1:=by change -p.1 2 ≠ -1; linarith
        have hη:(1/2:ℝ)*log ((1-p.1 2)/(1+p.1 2)) =
            -((1/2:ℝ)*log ((1-pr.1 2)/(1+pr.1 2))):=by
          change (1/2:ℝ)*log ((1-p.1 2)/(1+p.1 2)) = -((1/2:ℝ)*log ((1 - -p.1 2)/(1 + -p.1 2)))
          rw[show (1 - -p.1 2)/(1 + -p.1 2)=((1-p.1 2)/(1+p.1 2))⁻¹ by
            rw[inv_div]; ring,log_inv]; ring
        have hip:Ah p=_:=if_neg h1
        simp only[Ah,h1,h2,hD,hU,↓reduceIte,hη,qD,sin_pi_sub,cos_pi_sub]
        have ve:pr.1 2^2=p.1 2^2:=by change (-p.1 2)^2=_; ring
        rw[ve]; ext m; fin_cases m<;>rfl
    rw[hk,hn]
    have hqp:(1-pr.1 2)/(1+pr.1 2)=(1+p.1 2)/(1-p.1 2):=by
      change (1 - -p.1 2)/(1 + -p.1 2)=_; ring
    have v7:1+pr.1 2=1-p.1 2:=by change 1 + -p.1 2=_; ring
    have hV:(1-pr.1 2)/(1-p.1 2)=(1+p.1 2)/(1-p.1 2):=by
      change (1 - -p.1 2)/(1-p.1 2)=_; ring
    simp only[Fnorth,Fsouth,v7,hV]; ext m; fin_cases m<;>rfl
  have hj:ContMDiff (𝓡 2) (𝓡 3) ∞ Ah:=by
    let _:Fact (Module.finrank ℝ (Euc 3)=2+1):=⟨by simp⟩
    have hE:∀ q:Ai,ContMDiffAt (𝓡 2) (𝓡 3) ∞ Bl q :=
      fun _=>contMDiff_coe_sphere.contMDiffAt
    intro p
    by_cases h1:p.1 2=1
    · have he:IsOpen {q:Ai | 0 < q.1 2 ∧ |(1-q.1 2)/(1+q.1 2)| < δ}:=by
        have cz:Continuous (fun q:Ai=>q.1 2) :=(h4 2).continuous.comp Bi
        refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
        have hW:0 < q.1 2:=hq.1
        have hG:∀ᶠ r in nhds q,0 < r.1 2:=cz.continuousAt.eventually (lt_mem_nhds hW)
        have hX:∀ᶠ r in nhds q,|(1-r.1 2)/(1+r.1 2)| < δ :=
          (((continuous_const.sub cz).continuousAt.div (continuous_const.add cz).continuousAt
            (show 1+q.1 2≠0 by linarith)).abs).eventually (gt_mem_nhds hq.2)
        exact hG.and hX
      have h7:p∈{q:Ai | 0 < q.1 2 ∧ |(1-q.1 2)/(1+q.1 2)| < δ}:=by
        simp[h1,hδ]
      exact ((h5 p.1 h7.1 h7.2).contMDiffAt.comp p (hE p)).congr_of_eventuallyEq
        (by filter_upwards [he.mem_nhds h7] with q hq using h6 q hq.1 hq.2)
    · by_cases h2:p.1 2 = -1
      · have he:IsOpen {q:Ai | q.1 2<0 ∧ |(1+q.1 2)/(1-q.1 2)| < δ}:=by
          have cz:Continuous (fun q:Ai=>q.1 2) :=(h4 2).continuous.comp Bi
          refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
          have hY:q.1 2<0:=hq.1
          have hG:∀ᶠ r in nhds q,r.1 2<0:=cz.continuousAt.eventually (gt_mem_nhds hY)
          have hX:∀ᶠ r in nhds q,|(1+r.1 2)/(1-r.1 2)| < δ :=
            (((continuous_const.add cz).continuousAt.div (continuous_const.sub cz).continuousAt
              (show 1-q.1 2≠0 by linarith)).abs).eventually (gt_mem_nhds hq.2)
          exact hG.and hX
        have h7:p∈{q:Ai | q.1 2<0 ∧ |(1+q.1 2)/(1-q.1 2)| < δ}:=by
          simp[h2,hδ]
        exact ((ha p.1 h7.1 h7.2).contMDiffAt.comp p (hE p)).congr_of_eventuallyEq
          (by filter_upwards [he.mem_nhds h7] with q hq using hb q hq.1 hq.2)
      · obtain⟨hl,hu⟩:=q6 h1 h2
        have he:IsOpen {q:Ai | -1 < q.1 2∧q.1 2<1} :=
          (isOpen_lt Be ((h4 2).continuous.comp Bi)).inter
            (isOpen_lt ((h4 2).continuous.comp Bi) Be)
        exact ((hf p.1 (abs_lt.mpr ⟨hl,hu⟩)).contMDiffAt.comp p (hE p)).congr_of_eventuallyEq
          (by filter_upwards [he.mem_nhds ⟨hl,hu⟩] with q hq
              simp[Ah,hq.2.ne,hq.1.ne',Fmid])
  have hZ:Topology.IsEmbedding Ah :=
    hj.continuous.isClosedEmbedding AR|>.isEmbedding
  obtain⟨f₀,hf₀_sm,hf0_q,hf0_m1,hf0_mid⟩:=qI hδ hQ_sm hPQ hPsin
  have hB:∀ (p:Ai) (v w:TangentSpace (𝓡 2) p),
      @inner ℝ (Euc 3) _ (mfderiv (𝓡 2) (𝓡 3) Ah p v) (mfderiv (𝓡 2) (𝓡 3) Ah p w) =
      exp (f₀ (p.1 2)) *
        @inner ℝ (Euc 3) _ (mfderiv (𝓡 2) (𝓡 3) Bl p v)
          (mfderiv (𝓡 2) (𝓡 3) Bl p w):=by
    let _:Fact (Module.finrank ℝ (Euc 3)=2+1):=⟨by simp⟩
    have h8:∀ q:Ai,MDifferentiableAt (𝓡 2) (𝓡 3) Bl q :=
      fun _=>(contMDiff_coe_sphere (m:=∞)).contMDiffAt.mdifferentiableAt (by simp)
    have hp:∀ (p:Ai) (v:TangentSpace (𝓡 2) p),
        @inner ℝ (Euc 3) _ p.1 (mfderiv (𝓡 2) (𝓡 3) Bl p v)=0:=by
      intro p v
      have hg:BR (fun x:Euc 3 => @inner ℝ (Euc 3) _ x x)
          ((2:ℝ)•innerSL ℝ p.1) p.1 :=
        ((hasFDerivAt_id p.1).inner ℝ (hasFDerivAt_id p.1)).congr_fderiv
          (ContinuousLinearMap.ext fun y=>by simp[two_smul,real_inner_comm])
      have hi:mfderiv (𝓡 2) 𝓘(ℝ,ℝ) (fun q:Ai => @inner ℝ (Euc 3) _ q.1 q.1) p =
          ((2:ℝ)•innerSL ℝ p.1).comp (mfderiv (𝓡 2) (𝓡 3) Bl p) :=
        (CE p hg.hasMFDerivAt.mdifferentiableAt (h8 p)).trans
          (by rw[hg.hasMFDerivAt.mfderiv]; rfl)
      have hH:mfderiv (𝓡 2) 𝓘(ℝ,ℝ) (fun q:Ai => @inner ℝ (Euc 3) _ q.1 q.1) p=0:=by
        rw[show (fun q:Ai => @inner ℝ (Euc 3) _ q.1 q.1)=fun _=>(1:ℝ) from
          funext fun q=>by rw[real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp q.2,one_pow]]
        exact mfderiv_const
      rw[hH] at hi
      have vf:(2:ℝ) * @inner ℝ (Euc 3) _ p.1 (mfderiv (𝓡 2) (𝓡 3) Bl p v)=0 :=
        congrArg (fun L=>L v) hi.symm
      linarith
    have hI:0 < Q 0:=(hPQ 0 ⟨by linarith,hδ⟩).2.1
    have cz:Continuous (fun q:Ai=>q.1 2) :=(h4 2).continuous.comp Bi
    intro p
    refine qF (E:=TangentSpace (𝓡 2) p) (mfderiv (𝓡 2) (𝓡 3) Ah p).toAddMonoidHom
      (mfderiv (𝓡 2) (𝓡 3) Bl p).toAddMonoidHom fun v => ?_
    change @inner ℝ (Euc 3) _ (mfderiv (𝓡 2) (𝓡 3) Ah p v)
        (mfderiv (𝓡 2) (𝓡 3) Ah p v) =
      exp (f₀ (p.1 2)) * @inner ℝ (Euc 3) _ (mfderiv (𝓡 2) (𝓡 3) Bl p v)
        (mfderiv (𝓡 2) (𝓡 3) Bl p v)
    set u:Euc 3:=mfderiv (𝓡 2) (𝓡 3) Bl p v;set wi:Euc 3:=mfderiv (𝓡 2) (𝓡 3) Ah p v
    rw[real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    have hr:p.1 0*u 0+p.1 1*u 1+p.1 2*u 2=0:=by
      have h : @inner ℝ (Euc 3) _ p.1 u=0:=hp p v;rw[inner_eq_star_dotProduct] at h
      simp only[Fin.sum_univ_three,Fin.isValue,dotProduct,star_trivial] at h;linarith
    have hN:p.1 2∈Icc (-1:ℝ) 1:=abs_le.mp (qn p)
    by_cases h1:p.1 2=1
    · have hm:=q4 p; rw[h1] at hm
      have hJ:p.1 0=0:=by nlinarith[sq_nonneg (p.1 0),sq_nonneg (p.1 1)]
      have hK:p.1 1=0:=by nlinarith[sq_nonneg (p.1 0),sq_nonneg (p.1 1)]
      have v1:u 2=0:=by rw[hJ,hK,h1] at hr; linarith
      have hL:Ah=ᶠ[nhds p] Fnorth∘Bl:=by
        filter_upwards [cz.continuousAt.eventually
            (lt_mem_nhds (show (0:ℝ) < p.1 2 by rw[h1]; norm_num)),
          (((continuous_const.sub cz).continuousAt.div (continuous_const.add cz).continuousAt
            (show (1:ℝ)+p.1 2≠0 by rw[h1]; norm_num)).abs).eventually
            (gt_mem_nhds (show |(1-p.1 2)/(1+p.1 2)| < δ by simp[h1,hδ]))]
          with q hq1 hq2 using h6 q hq1 hq2
      have hs:wi=fderiv ℝ Fnorth p.1 u:=by
        change mfderiv (𝓡 2) (𝓡 3) Ah p v=_
        rw[hL.mfderiv_eq,CE p
          ((h5 p.1 (by rw[h1]; norm_num) (by simp[h1,hδ])).differentiableAt
            (by simp)).mdifferentiableAt (h8 p),mfderiv_eq_fderiv]; rfl
      rw[hs,h1,hf0_q]
      simpa only [one_mul] using ql hδ hPhi_sm hQ_sm hPhi0 hI 1 (Or.inl rfl) p.1 u hJ hK h1 v1
    · by_cases h2:p.1 2 = -1
      · have hm:=q4 p; rw[h2] at hm
        have hJ:p.1 0=0:=by nlinarith[sq_nonneg (p.1 0),sq_nonneg (p.1 1)]
        have hK:p.1 1=0:=by nlinarith[sq_nonneg (p.1 0),sq_nonneg (p.1 1)]
        have v1:u 2=0:=by rw[hJ,hK,h2] at hr; linarith
        have hL:Ah=ᶠ[nhds p] Fsouth∘Bl:=by
          filter_upwards [cz.continuousAt.eventually
              (gt_mem_nhds (show p.1 2<(0:ℝ) by rw[h2]; norm_num)),
            (((continuous_const.add cz).continuousAt.div (continuous_const.sub cz).continuousAt
              (show (1:ℝ)-p.1 2≠0 by rw[h2]; norm_num)).abs).eventually
              (gt_mem_nhds (show |(1+p.1 2)/(1-p.1 2)| < δ by simp[h2,hδ]))]
            with q hq1 hq2 using hb q hq1 hq2
        have hs:wi=fderiv ℝ Fsouth p.1 u:=by
          change mfderiv (𝓡 2) (𝓡 3) Ah p v=_
          rw[hL.mfderiv_eq,CE p
            ((ha p.1 (by rw[h2]; norm_num) (by simp[h2,hδ])).differentiableAt
              (by simp)).mdifferentiableAt (h8 p),mfderiv_eq_fderiv]; rfl
        have ht:=ql hδ hPhi_sm hQ_sm hPhi0 hI (-1) (Or.inr rfl) p.1 u hJ hK h2 v1
        have hM:(fun x:Euc 3 =>
            e3 (√(Q ((1 - -1*x 2)/(1 + -1*x 2)))/(1 + -1*x 2)*x 0)
               (√(Q ((1 - -1*x 2)/(1 + -1*x 2)))/(1 + -1*x 2)*x 1)
               (-1*√(1-Phi ((1 - -1*x 2)/(1 + -1*x 2))^2)))=Fsouth:=by
          funext x; simp only[Fsouth,neg_one_mul,sub_neg_eq_add,← sub_eq_add_neg]
        dsimp only at ht; rw[hM] at ht;rw[hs,h2,hf0_m1]; exact ht
      · obtain⟨hl,hu⟩:=q6 h1 h2
        have v5:0<1-p.1 2^2:=by nlinarith
        have he:IsOpen {q:Ai | -1 < q.1 2∧q.1 2<1} :=
          (isOpen_lt Be cz).inter (isOpen_lt cz Be)
        have hL:Ah=ᶠ[nhds p] Fmid∘Bl:=by
          filter_upwards [he.mem_nhds ⟨hl,hu⟩] with q hq
          simp[Ah,Fmid,hq.2.ne,hq.1.ne']
        have hs:wi=fderiv ℝ Fmid p.1 u:=by
          change mfderiv (𝓡 2) (𝓡 3) Ah p v=_
          rw[hL.mfderiv_eq,CE p
            ((hf p.1 (abs_lt.mpr ⟨hl,hu⟩)).differentiableAt (by simp)).mdifferentiableAt
            (h8 p),mfderiv_eq_fderiv]; rfl
        rw[hs,hf0_mid _ (abs_lt.mpr ⟨hl,hu⟩)];exact qu p hl hu u hr
  have v2:∀ p:Ai,Injective (mfderiv (𝓡 2) (𝓡 3) Ah p):=by
    intro p v w hvw;let wi:Euc 3:=mfderiv (𝓡 2) (𝓡 3) Ah p (v-w)
    let ws:Euc 3:=mfderiv (𝓡 2) (𝓡 3) Bl p (v-w)
    have hd:wi=0:=by change mfderiv (𝓡 2) (𝓡 3) Ah p (v-w)=0; rw[map_sub,hvw,sub_self]
    have hc : @inner ℝ (Euc 3) _ wi wi=exp (f₀ (p.1 2)) * @inner ℝ (Euc 3) _ ws ws :=
      hB p (v-w) (v-w)
    rw[hd,inner_zero_left,eq_comm,mul_eq_zero,or_iff_right (exp_pos _).ne',inner_self_eq_zero] at hc
    have vg:mfderiv (𝓡 2) (𝓡 3) Bl p v=mfderiv (𝓡 2) (𝓡 3) Bl p w:=by
      have:mfderiv (𝓡 2) (𝓡 3) Bl p (v-w)=0:=hc
      rwa[map_sub,sub_eq_zero] at this
    exact qp p vg
  have v3:exp (f₀ 1)=(exp qa^2*4)⁻¹ := by
    rw[hf0_q,hQ0_eq,sq,← exp_add,show qa+qa=2*qa by ring,
      div_eq_mul_inv,← mul_inv]
  exact ⟨hj,hZ,v2,f₀,hf₀_sm,v3,hB⟩
def Ad (q:ℝ):ℝ:=exp (qk q+qa)
lemma AT:BL Ad (Ioo (-1/4:ℝ) (1/4)) ∧
  (∀ q<(1/4:ℝ),0 < Ad q)∧Ad 0=exp qa :=
 ⟨((qg.mono (Ioo_subset_Ioo (by norm_num) (by norm_num))).add BY).exp,
  fun _ _=>exp_pos _,by simp[Ad,qH]⟩
def Ac (x:Euc 2):Ai :=
 let q:ℝ:=x 0^2+x 1^2;let a:ℝ:=exp (qk q+qa);let w0:ℝ:=a*x 0;let w1:ℝ:=a*x 1;let w2:ℝ:=w0^2+w1^2
 ⟨e3 (2*w0/(1+w2)) (2*w1/(1+w2)) ((1-w2)/(1+w2)),by
  rw[mem_sphere,dist_zero_right]
  suffices h:‖e3 (2*w0/(1+w2)) (2*w1/(1+w2)) ((1-w2)/(1+w2))‖^2=1 by
   nlinarith[norm_nonneg (e3 (2*w0/(1+w2)) (2*w1/(1+w2)) ((1-w2)/(1+w2)))]
  rw[norm_sq_eq];have h1w:(1+w2)≠0:=by positivity
  simp only[Fin.sum_univ_three,norm_eq_abs,sq_abs,e3,Fin.isValue]
  change (2*w0/(1+w2))^2+(2*w1/(1+w2))^2+((1-w2)/(1+w2))^2=1;field_simp[h1w]
  simp only[w2]; ring⟩
lemma AM :
  let U:=ball (0:Euc 2) (1/2:ℝ)
  ContMDiffOn (𝓡 2) (𝓡 2) ∞ Ac U ∧
  InjOn Ac U ∧
  (∀ x∈U,Injective (mfderiv (𝓡 2) (𝓡 2) Ac x)) ∧
  (∀ x∈U,Ah (Ac x) =
   e3 (x 0) (x 1) (√(1-(x 0^2+x 1^2)^2))):=by
 intro U
 have h9:∀ x∈U,x 0^2+x 1^2<1/4:=fun x hx=>by
  have h1:‖x‖<1/2:=by simpa [U,dist_zero_right] using hx
  have h2:‖x‖^2=x 0^2+x 1^2:=by
   rw[norm_sq_eq]; simp[Fin.sum_univ_two,sq_abs]
  nlinarith[norm_nonneg x]
 have h4:∀ x∈U,Ah (Ac x) =
   e3 (x 0) (x 1) (√(1-(x 0^2+x 1^2)^2)):=by
  intro x hx;set q:=x 0^2+x 1^2;have hj:0≤q:=by positivity
  have ho:q<1/4:=h9 x hx;set a:=exp (qk q+qa);have h7:0 < a:=exp_pos _;set w2:=(a*x 0)^2+(a*x 1)^2
  have h5:w2=a^2*q:=by simp only[w2,q]; ring
  have hf:w2=qz q:=by
   rw[h5,qz,mul_comm];congr 1; simp only[a,sq,← exp_add]; congr 1; ring
  by_cases hq0:q=0
  · have hF:x 0=0:=by nlinarith[sq_nonneg (x 0),sq_nonneg (x 1)]
    have hG:x 1=0:=by nlinarith[sq_nonneg (x 0),sq_nonneg (x 1)]
    have hq:(Ac x).1 2=1:=by
     change (1-w2)/(1+w2)=1; rw[h5,hq0,mul_zero]; norm_num
    simp only[Ah,hq,↓reduceIte,hF,hG,hq0]; norm_num
  · have h8:0 < q:=CI hj (Ne.symm hq0)
    have hm:0 < w2:=by rw[h5]; positivity
    have hb:0<1+w2:=by linarith
    have h6:(Ac x).1 2=(1-w2)/(1+w2):=rfl
    have hq:(Ac x).1 2≠1:=by
     rw[h6]; intro h; rw[div_eq_iff hb.ne'] at h; linarith
    have hH:(Ac x).1 2 ≠ -1:=by
     rw[h6]; intro h; rw[div_eq_iff hb.ne'] at h; linarith
    have hr:(1-(Ac x).1 2)/(1+(Ac x).1 2)=w2:=by
     rw[h6]; field_simp[hb.ne']; ring
    have hη:(1/2:ℝ)*log ((1-(Ac x).1 2)/(1+(Ac x).1 2)) =
      qf (arcsin q):=by
     rw[hr,hf,qq ⟨h8,by linarith⟩,log_exp]; ring
    have hc:arcsin q∈Ioo 0 π :=
     ⟨arcsin_pos.mpr h8,CG (Real.arcsin_le_pi_div_two q)
      (by linarith[pi_pos])⟩
    have hI:q1 ((1/2:ℝ)*log
      ((1-(Ac x).1 2)/(1+(Ac x).1 2)))=arcsin q:=by
     rw[hη]; exact qt hc
    have hs:sin (arcsin q)=q :=
     sin_arcsin (by linarith) (by linarith)
    have ht:cos (arcsin q)=√(1-q^2):=cos_arcsin q
    have hJ:1-(Ac x).1 2^2=4*a^2*q/(1+w2)^2:=by
     rw[h6,show 4*a^2*q=4*w2 by linarith[h5]]; field_simp[hb.ne']; ring
    have hK:√(sin (arcsin q)/(1-(Ac x).1 2^2)) =
      (1+w2)/(2*a):=by
     have hk:q/(4*a^2*q/(1+w2)^2)=((1+w2)/(2*a))^2:=by
      field_simp[h8.ne',h7.ne',hb.ne']; ring
     rw[hs,hJ,hk,sqrt_sq (by positivity)]
    have hL:(Ac x).1 0=2*(a*x 0)/(1+w2):=rfl
    have hM:(Ac x).1 1=2*(a*x 1)/(1+w2):=rfl
    simp only[Ah,hq,hH,↓reduceIte,hI,hK,ht,hL,hM];ext m; fin_cases m
    · change (1+w2)/(2*a)*(2*(a*x 0)/(1+w2))=x 0
      field_simp[h7.ne',hb.ne']
    · change (1+w2)/(2*a)*(2*(a*x 1)/(1+w2))=x 1
      field_simp[h7.ne',hb.ne']
    · rfl
 have hn:BL (fun x:Euc 2=>(Ac x).1) U:=by
  have c0:BL (fun x:Euc 2=>x 0) U :=(BU (𝕜 := ℝ) (0:Fin 2)).contDiff.contDiffOn
  have c1:BL (fun x:Euc 2=>x 1) U :=(BU (𝕜 := ℝ) (1:Fin 2)).contDiff.contDiffOn
  have cq:BL (fun x:Euc 2=>x 0^2+x 1^2) U:=(c0.pow 2).add (c1.pow 2)
  have cB:BL (fun x:Euc 2=>qk (x 0^2+x 1^2)) U :=
   qg.comp cq fun x hx=>⟨by linarith[show 0≤x 0^2+x 1^2 by positivity],
    lt_trans (h9 x hx) (by norm_num)⟩
  have ca:BL (fun x:Euc 2=>exp (qk (x 0^2+x 1^2)+qa)) U :=(cB.add BY).exp
  have hB:=ca.mul c0;have hC:=ca.mul c1;have hD:=(hB.pow 2).add (hC.pow 2)
  have hu:=(BY (c:=(1:ℝ))).add hD
  have hb:∀ x∈U,(1:ℝ)+((exp (qk (x 0^2+x 1^2)+qa)*x 0)^2 +
    (exp (qk (x 0^2+x 1^2)+qa)*x 1)^2)≠0 :=
   fun _ _=>by positivity
  refine(equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun m => ?_)
  fin_cases m
  · exact (contDiffOn_const.mul hB).div hu hb
  · exact (contDiffOn_const.mul hC).div hu hb
  · exact (contDiffOn_const.sub hD).div hu hb
 have hd:ContMDiffOn (𝓡 2) (𝓡 2) ∞ Ac U:=by
  let _:Fact (Module.finrank ℝ (Euc 3)=2+1):=⟨by simp⟩
  let st:Euc 2→Euc 3:=fun w =>
   let w2:=w 0^2+w 1^2
   e3 (2*w 0/(1+w2)) (2*w 1/(1+w2)) ((1-w2)/(1+w2))
  have hg:ContDiff ℝ ∞ st:=by
   have p0:ContDiff ℝ ∞ (fun w:Euc 2=>w 0) :=(BU (𝕜 := ℝ) (0:Fin 2)).contDiff
   have p1:ContDiff ℝ ∞ (fun w:Euc 2=>w 1) :=(BU (𝕜 := ℝ) (1:Fin 2)).contDiff
   have hE:=(p0.pow 2).add (p1.pow 2);have hv:=(contDiff_const (c:=(1:ℝ))).add hE
   have hl:∀ w:Euc 2,(1:ℝ)+(w 0^2+w 1^2)≠0:=fun _=>by positivity
   refine(equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun m => ?_)
   fin_cases m
   · exact (contDiff_const.mul p0).div hv hl
   · exact (contDiff_const.mul p1).div hv hl
   · exact (contDiff_const.sub hE).div hv hl
  have ha:∀ w:Euc 2,st w∈sphere (0:Euc 3) 1:=fun w=>by
   rw[mem_sphere,dist_zero_right]
   suffices h:‖st w‖^2=1 by nlinarith[norm_nonneg (st w)]
   rw[norm_sq_eq];have hl:(1:ℝ)+(w 0^2+w 1^2)≠0:=by positivity
   simp only[Fin.sum_univ_three,norm_eq_abs,sq_abs,Fin.isValue]
   change (2*w 0/(1+(w 0^2+w 1^2)))^2 +(2*w 1/(1+(w 0^2+w 1^2)))^2 +
    ((1-(w 0^2+w 1^2))/(1+(w 0^2+w 1^2)))^2=1
   field_simp[hl]; ring
  have hh:ContMDiff (𝓡 2) (𝓡 2) ∞ (codRestrict st _ ha) :=
   ContMDiff.codRestrict_sphere (n:=2) hg.contMDiff ha
  have hi:BL
    (fun x:Euc 2=>exp (qk (x 0^2+x 1^2)+qa)•x) U:=by
   have cq:BL (fun x:Euc 2=>x 0^2+x 1^2) U :=
    (((BU (𝕜 := ℝ) (0:Fin 2)).contDiff.pow 2).add
     ((BU (𝕜 := ℝ) (1:Fin 2)).contDiff.pow 2)).contDiffOn
   exact (((qg.comp cq fun x hx =>
    ⟨by linarith[show 0≤x 0^2+x 1^2 by positivity],
        lt_trans (h9 x hx) (by norm_num)⟩).add BY).exp).smul contDiffOn_id
  exact (hh.comp_contMDiffOn hi.contMDiffOn).congr fun x _=>by
   ext m; fin_cases m<;>rfl
 have hw:InjOn Ac U:=by
  intro x hx y hy hxy;have h:=(h4 x hx).symm.trans ((congrArg Ah hxy).trans (h4 y hy))
  ext i; fin_cases i
  · simpa [e3] using congrArg (fun v=>v 0) h
  · simpa [e3] using congrArg (fun v=>v 1) h
 have hz:∀ x∈U,Injective (mfderiv (𝓡 2) (𝓡 2) Ac x):=by
  obtain⟨hι_sm,_,_,_⟩:=AJ;intro x hx v w hvw
  have hN:Ah∘Ac=ᶠ[nhds x]
    fun y:Euc 2=>e3 (y 0) (y 1) (√(1-(y 0^2+y 1^2)^2)):=by
   filter_upwards [isOpen_ball.mem_nhds hx] with y hy using h4 y hy
  have hO:mfderiv (𝓡 2) (𝓡 3) (Ah∘Ac) x =
    (mfderiv (𝓡 2) (𝓡 3) Ah (Ac x)).comp (mfderiv (𝓡 2) (𝓡 2) Ac x) :=
   CE x ((hι_sm (Ac x)).mdifferentiableAt (by simp))
    ((hd.contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp))
  have heq_rhs:mfderiv (𝓡 2) (𝓡 3) (Ah∘Ac) x v =
    mfderiv (𝓡 2) (𝓡 3) (Ah∘Ac) x w:=by
   rw[hO]; simp[hvw]
  rw[hN.mfderiv_eq,mfderiv_eq_fderiv] at heq_rhs
  have hP:DifferentiableAt ℝ
    (fun y:Euc 2=>e3 (y 0) (y 1) (√(1-(y 0^2+y 1^2)^2))) x:=by
   have hA:0<1-(x 0^2+x 1^2)^2:=by
    nlinarith[h9 x hx,show 0≤x 0^2+x 1^2 by positivity]
   refine(equiv (Fin 3) ℝ).symm.toContinuousLinearMap.differentiableAt.comp x
    (differentiableAt_pi.mpr fun m => ?_)
   fin_cases m
   · exact (BU (𝕜 := ℝ) (0:Fin 2)).differentiableAt
   · exact (BU (𝕜 := ℝ) (1:Fin 2)).differentiableAt
   · exact ((differentiableAt_const (1:ℝ)).sub
      ((((BU (𝕜 := ℝ) (0:Fin 2)).differentiableAt.pow 2).add
       ((BU (𝕜 := ℝ) (1:Fin 2)).differentiableAt.pow 2)).pow 2)).sqrt
      hA.ne'
  let v':Euc 2:=v;let w':Euc 2:=w
  have he:∀ (i:Fin 2) (m:Fin 3),(i:ℕ)=(m:ℕ)→v' i=w' i:=by
   intro i m him;have hp:=((BU (𝕜 := ℝ) m).hasFDerivAt.comp x hP.hasFDerivAt).fderiv
   have hQ:((BU (𝕜 := ℝ) m) ∘fun y:Euc 2=>e3 (y 0) (y 1) (√(1-(y 0^2+y 1^2)^2))) =
     BU (𝕜 := ℝ) i:=by
    ext y; fin_cases i<;>fin_cases m<;>simp at him<;>rfl
   rw[hQ,(BU (𝕜 := ℝ) i).fderiv] at hp;have h1:=congrArg (fun L=>L v') hp
   have h2:=congrArg (fun L=>L w') hp
   have heq':fderiv ℝ (fun y:Euc 2 =>
     e3 (y 0) (y 1) (√(1-(y 0^2+y 1^2)^2))) x v' =
     fderiv ℝ (fun y:Euc 2 =>
     e3 (y 0) (y 1) (√(1-(y 0^2+y 1^2)^2))) x w':=heq_rhs
   exact h1.trans ((congrArg (BU (𝕜 := ℝ) m) heq').trans h2.symm)
  exact (equiv (Fin 2) ℝ).injective (funext fun i=>by
   fin_cases i
   · exact he 0 0 rfl
   · exact he 1 1 rfl)
 exact ⟨hd,hw,hz,h4⟩
end AB
end
noncomputable section
namespace AC
open scoped ContDiff Manifold
abbrev BL:=fun{E F}[NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup F][NormedSpace ℝ F](f:E→F)(s:Set E)=>ContDiffOn ℝ ∞ f s
abbrev BM:=fun{E F}[NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup F][NormedSpace ℝ F](f:E→F)(x:E)=>ContDiffAt ℝ ∞ f x
abbrev BP:=@derivWithin
abbrev BQ:=@HasDerivAt
abbrev BR:=@HasFDerivAt
abbrev BT:=@EuclideanSpace.single
abbrev BU:=@EuclideanSpace.proj
abbrev BV:=@ContinuousLinearMap.apply ℝ
abbrev BX:=@contDiff_const
abbrev Be:=@continuous_const
abbrev Bf:=@continuous_fst
abbrev Bg:=@continuous_snd
abbrev Bl:=@Subtype.val
abbrev Bm:=@Filter.Eventually.of_forall
abbrev Bx:=(WithLp.equiv 2 (Fin 3→ℝ)).symm
abbrev Bz:=@intervalIntegral.integral_const_mul
abbrev CA:=@intervalIntegral.integral_sub
abbrev CE:=@mfderiv_comp
abbrev CJ:=@pow_ne_zero
abbrev CL:=@Finset.sum_congr
abbrev CN:=@Real.sin_sq_add_cos_sq
abbrev CO:=@Real.cos_sq_add_sin_sq
abbrev CP:=@Real.continuous_sin
abbrev CU:=@Real.sin_pos_of_pos_of_lt_pi
abbrev CV:=@MeasureTheory.setIntegral_congr_fun
open Real Set Filter Metric Function MeasureTheory EuclideanSpace
open scoped Real
abbrev Euc (n:ℕ):Type:=EuclideanSpace ℝ (Fin n)
abbrev Ai:Type:=sphere (0:Euc 3) 1
def Ag (f:Euc 3→ℝ) (i:Fin 3) (x:Euc 3):ℝ :=fderiv ℝ f x (BT i 1)
def BD (a:Fin 3) (f:Euc 3→ℝ) (x:Euc 3):ℝ :=
 match a with
 | 0=>x 1*Ag f 2 x-x 2*Ag f 1 x
 | 1=>x 2*Ag f 0 x-x 0*Ag f 2 x
 | 2=>x 0*Ag f 1 x-x 1*Ag f 0 x
def Ak (f:Euc 3→ℝ) (x:Euc 3):ℝ :=BD 0 (BD 0 f) x+BD 1 (BD 1 f) x+BD 2 (BD 2 f) x
def Ao (θ φ:ℝ):Euc 3 :=Bx ![sin θ*cos φ,sin θ*sin φ,cos θ]
def Al (f:Euc 3→ℝ):ℝ :=∫ θ in (0:ℝ)..Real.pi,(∫ φ in (0:ℝ)..(2*π),f (Ao θ φ))*sin θ
def Aj (f:Euc 2→ℝ) (i:Fin 2) (x:Euc 2):ℝ :=fderiv ℝ f x (BT i 1)
lemma q4 {f g:Euc 2→ℝ} {x:Euc 2} (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (i:Fin 2) :
  Aj (fun y=>f y*g y) i x=Aj f i x*g x+f x*Aj g i x:=by
 have h:Aj (fun y=>f y*g y) i x=f x*Aj g i x+g x*Aj f i x :=
  congrArg (fun L=>L (BT i 1)) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
 linarith
lemma q2 {f g:Euc 2→ℝ} {x:Euc 2}
  (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (h0:g x≠0) (i:Fin 2) :
  Aj (fun y=>f y/g y) i x=(Aj f i x*g x-f x*Aj g i x)/g x^2:=by
 have h4:=(hasDerivAt_inv h0).comp_hasFDerivAt x hg.hasFDerivAt
 have hd:BR (fun y=>f y/g y) _ x :=
  (hf.hasFDerivAt.mul h4).congr_of_eventuallyEq
   (Bm fun y=>(div_eq_mul_inv (f y) (g y)).symm)
 have h:=congrArg (fun L=>L (BT i 1)) hd.fderiv
 have h':Aj (fun y=>f y/g y) i x =
   -(f x*((g x^2)⁻¹ * Aj g i x))+(g x)⁻¹ * Aj f i x:=by
  simpa [Aj] using h
 rw[h']; field_simp[h0]; ring
lemma qt (j i:Fin 2) (x:Euc 2) :
  Aj (fun y:Euc 2=>y j) i x=if i=j then 1 else 0:=by
 have h:=congrArg (fun L=>L (BT i 1)) ((BU (𝕜 := ℝ) j).hasFDerivAt (x:=x)).fderiv
 fin_cases j<;>fin_cases i<;>simpa [Aj,PiLp.single_apply] using h
lemma qC {f g:Euc 3→ℝ} {x:Euc 3} (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (i:Fin 3) :
  Ag (fun y=>f y*g y) i x=Ag f i x*g x+f x*Ag g i x:=by
 have h:Ag (fun y=>f y*g y) i x=f x*Ag g i x+g x*Ag f i x :=
  congrArg (fun L=>L (BT i 1)) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
 linarith
lemma qB (j i:Fin 3) (x:Euc 3) :
  Ag (fun y:Euc 3=>y j) i x=if i=j then 1 else 0:=by
 have h:=congrArg (fun L=>L (BT i 1)) ((BU (𝕜 := ℝ) j).hasFDerivAt (x:=x)).fderiv
 fin_cases j<;>fin_cases i<;>simpa [Ag,PiLp.single_apply] using h
def Af (s:ℝ) (x:Euc 2):Euc 3 :=
 let r2:=x 0^2+x 1^2;let D:=1+r2
 Bx ![2*x 0/D,2*x 1/D,s*(r2-1)/D]
lemma AN {s:ℝ} (hs:s^2=1) (x:Euc 2) :
  Af s x∈sphere (0:Euc 3) 1:=by
 rw[mem_sphere,dist_zero_right]
 suffices h:‖Af s x‖^2=1 by nlinarith[norm_nonneg (Af s x)]
 rw[norm_sq_eq];have hD:1+(x 0^2+x 1^2)≠0:=by positivity
 simp only[Af,Fin.sum_univ_three,norm_eq_abs,sq_abs,Fin.isValue]
 change (2*x 0/(1+(x 0^2+x 1^2)))^2 +(2*x 1/(1+(x 0^2+x 1^2)))^2 +
  (s*(x 0^2+x 1^2-1)/(1+(x 0^2+x 1^2)))^2=1
 field_simp[hD]
 linear_combination (x 0^2+x 1^2-1)^2*hs
lemma AS (s:ℝ):ContDiff ℝ ∞ (Af s):=by
 have c0:ContDiff ℝ ∞ (fun x:Euc 2=>x 0):=(BU (𝕜 := ℝ) (0:Fin 2)).contDiff
 have c1:ContDiff ℝ ∞ (fun x:Euc 2=>x 1):=(BU (𝕜 := ℝ) (1:Fin 2)).contDiff
 have h4:=(c0.pow 2).add (c1.pow 2)
 have cD:ContDiff ℝ ∞ (fun x:Euc 2=>1+(x 0^2+x 1^2)):=contDiff_const.add h4
 have hD:∀ x:Euc 2,(1:ℝ)+(x 0^2+x 1^2)≠0:=fun _=>by positivity
 refine(equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun m => ?_)
 fin_cases m
 · exact ((BX (c:=(2:ℝ))).mul c0).div cD hD
 · exact ((BX (c:=(2:ℝ))).mul c1).div cD hD
 · exact ((BX (c:=s)).mul (h4.sub (BX (c:=(1:ℝ))))).div cD hD
lemma qs (s:ℝ) (x:Euc 2) (i:Fin 2) (m:Fin 3) :
  Aj (fun y=>Af s y m) i x =
   let D:=1+(x 0^2+x 1^2)
   match i,m with
   | 0,0=>2*(1-x 0^2+x 1^2)/D^2
   | 0,1 => -4*x 0*x 1/D^2
   | 0,2=>4*s*x 0/D^2
   | 1,0 => -4*x 0*x 1/D^2
   | 1,1=>2*(1+x 0^2-x 1^2)/D^2
   | 1,2=>4*s*x 1/D^2:=by
 have d0:DifferentiableAt ℝ (fun y:Euc 2=>y 0) x :=(BU (𝕜 := ℝ) (0:Fin 2)).differentiableAt
 have d1:DifferentiableAt ℝ (fun y:Euc 2=>y 1) x :=(BU (𝕜 := ℝ) (1:Fin 2)).differentiableAt
 have dD:DifferentiableAt ℝ (fun y:Euc 2=>1+(y 0^2+y 1^2)) x :=
  (differentiableAt_const 1).add ((d0.pow 2).add (d1.pow 2))
 have h4:Aj (fun y:Euc 2=>1+(y 0^2+y 1^2)) i x=2*x i:=by
  have hd:=((hasFDerivAt_const (1:ℝ) x).add
   (((BU (𝕜 := ℝ) (0:Fin 2)).hasFDerivAt.pow 2).add ((BU (𝕜 := ℝ) (1:Fin 2)).hasFDerivAt.pow
     2)))
  have h:=congrArg (fun L=>L (BT i 1)) hd.fderiv
  change Aj (fun y:Euc 2=>1+(y 0^2+y 1^2)) i x=_ at h
  rw[h]; fin_cases i<;>simp
 have hD:1+(x 0^2+x 1^2)≠0:=by positivity
 have h5:∀ (c:ℝ) (f:Euc 2→ℝ),DifferentiableAt ℝ f x →
   Aj (fun y=>c*f y) i x=c*Aj f i x:=fun c _ hf =>
  congrArg (fun L=>L (BT i 1)) (hf.hasFDerivAt.const_mul c).fderiv
 have h8:Aj (fun y:Euc 2=>s*(y 0^2+y 1^2-1)) i x=2*s*x i:=by
  have h6:Aj (fun y:Euc 2=>y 0^2+y 1^2-1) i x=2*x i:=by
   have hd:BR (fun y:Euc 2=>y 0^2+y 1^2-1) _ x :=
    (((BU (𝕜 := ℝ) (0:Fin 2)).hasFDerivAt.pow 2).add
     ((BU (𝕜 := ℝ) (1:Fin 2)).hasFDerivAt.pow 2)).sub (hasFDerivAt_const 1 x)
   have h:=congrArg (fun L=>L (BT i 1)) hd.fderiv
   change Aj (fun y:Euc 2=>y 0^2+y 1^2-1) i x=_ at h
   rw[h]; fin_cases i<;>simp
  have h7:DifferentiableAt ℝ (fun y:Euc 2=>y 0^2+y 1^2-1) x :=
   ((d0.pow 2).add (d1.pow 2)).sub (differentiableAt_const 1)
  rw[h5 s _ h7,h6]; ring
 fin_cases m
 · change Aj (fun y=>2*y 0/(1+(y 0^2+y 1^2))) i x=_
   rw[q2 (d0.const_mul 2) dD hD,h5 2 _ d0,h4]
   fin_cases i<;>simp[qt]<;>ring
 · change Aj (fun y=>2*y 1/(1+(y 0^2+y 1^2))) i x=_
   rw[q2 (d1.const_mul 2) dD hD,h5 2 _ d1,h4]
   fin_cases i<;>simp[qt]<;>ring
 · change Aj (fun y=>s*(y 0^2+y 1^2-1)/(1+(y 0^2+y 1^2))) i x=_
   rw[q2 (f:=fun y=>s*(y 0^2+y 1^2-1)) (by fun_prop)
    dD hD,h8,h4]
   fin_cases i<;>simp<;>ring
lemma qc (a:Fin 3) {f:Euc 3→ℝ} (hf:ContDiff ℝ ∞ f) :
  ContDiff ℝ ∞ (BD a f):=by
 have cp:∀ i:Fin 3,ContDiff ℝ ∞ (Ag f i):=fun i =>
  (BV ℝ (BT i (1:ℝ))).contDiff.comp
   (hf.fderiv_right (m:=∞) (by simp))
 have cx:∀ i:Fin 3,ContDiff ℝ ∞ (fun x:Euc 3=>x i):=fun i =>
  (BU (𝕜 := ℝ) i).contDiff
 fin_cases a
 · exact ((cx 1).mul (cp 2)).sub ((cx 2).mul (cp 1))
 · exact ((cx 2).mul (cp 0)).sub ((cx 0).mul (cp 2))
 · exact ((cx 0).mul (cp 1)).sub ((cx 1).mul (cp 0))
def AW (w:Euc 3→ℝ) (f:ℝ→ℝ):Prop :=
 ∀ u:Euc 3,‖u‖=1 →w u=f (u 2) ∧
  Ak w u =
   (1-u 2^2)*BP (BP f (Icc (-1) 1)) (Icc (-1) 1) (u 2) -
    2*u 2*BP f (Icc (-1) 1) (u 2)
lemma qA {f:ℝ→ℝ} (hf:BL f (Icc (-1) 1)) :
  BL (BP f (Icc (-1) 1)) (Icc (-1) 1) :=
 hf.derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)
lemma qz {f g:ℝ→ℝ} (hf:BL f (Icc (-1) 1))
  (hg:∀ x,g x∈Icc (-1) 1) {x g':ℝ} (hd:BQ g g' x) :
  BQ (fun y=>f (g y)) (BP f (Icc (-1) 1) (g x)*g') x :=
 hasDerivWithinAt_univ.mp <|
  ((hf.differentiableOn (by simp) (g x) (hg x)).hasDerivWithinAt).comp x
   hd.hasDerivWithinAt (fun y _=>hg y)
lemma qp {f:ℝ→ℝ} {g:Euc 2→ℝ} (hf:BL f (Icc (-1) 1)) (hg:∀ y,g y∈Icc (-1) 1)
  {y:Euc 2} {L:Euc 2 →L[ℝ] ℝ} (hd:BR g L y) :
  BR (fun z=>f (g z)) (BP f (Icc (-1) 1) (g y)•L) y :=
 hasFDerivWithinAt_univ.mp <|
  ((hf.differentiableOn (by simp) (g y) (hg y)).hasDerivWithinAt).comp_hasFDerivWithinAt y
   hd.hasFDerivWithinAt (fun z _=>hg z)
lemma sphInt_sphLap_axis_zero {w:Euc 3→ℝ} {f:ℝ→ℝ}
  (hf:BL f (Icc (-1) 1)) (hwf:AW w f) :
  Al (Ak w)=0:=by
 set I:Set ℝ:=Icc (-1) 1;have h4:BL (BP f I) I:=qA hf
 have h5:BL (BP (BP f I) I) I:=qA h4
 let g:ℝ→ℝ:=fun θ =>
  (sin θ^2*BP (BP f I) I (cos θ) - 2*cos θ*BP f I (cos θ))*sin θ
 have h6:∀ θ φ,Ak w (Ao θ φ)*sin θ=g θ:=fun θ φ=>by
  have hn:‖Ao θ φ‖=1:=by
   rw[EuclideanSpace.norm_eq,Fin.sum_univ_three]
   have:(sin θ*cos φ)^2+(sin θ*sin φ)^2+cos θ^2=1:=by
    linear_combination sin θ^2*CO φ+CN θ
   simp only[Ao,norm_eq_abs,sq_abs];change √((sin θ*cos φ)^2+(sin θ*sin φ)^2 +cos θ^2)=1
   rw[this,sqrt_one]
  rw[(hwf (Ao θ φ) hn).2];have h2:Ao θ φ 2=cos θ:=rfl
  have h7:1-cos θ^2=sin θ^2:=by
   linear_combination -CN θ
  rw[h2,h7]
 have heq:Al (Ak w)=2*π * ∫ θ in (0:ℝ)..Real.pi,g θ:=by
  unfold Al
  have h1:∀ θ,(∫ φ in (0:ℝ)..(2*π),Ak w (Ao θ φ))*sin θ =
    2*π*g θ:=fun θ=>by
   rw[← intervalIntegral.integral_mul_const]
   simp only[h6,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  simp_rw [h1,Bz]
 let G:ℝ→ℝ:=fun θ => -(sin θ^2*BP f I (cos θ))
 have h8:∀ θ,BQ G (g θ) θ:=fun θ=>by
  have d1:=(hasDerivAt_sin θ).pow 2;have d2:=qz h4 Real.cos_mem_Icc (hasDerivAt_cos θ)
  exact (d1.mul d2).neg.congr_deriv (by
   change -(2*sin θ^(2-1)*cos θ*BP f I (cos θ) +
    sin θ^2*(BP (BP f I) I (cos θ) * -sin θ))=g θ
   simp only[g]; ring)
 have h9:Continuous g:=by
  have cs:=CP; have cc:=continuous_cos
  have c1:Continuous (fun θ=>BP f I (cos θ)) :=
   h4.continuousOn.comp_continuous cc Real.cos_mem_Icc
  have c2:Continuous (fun θ=>BP (BP f I) I (cos θ)) :=
   h5.continuousOn.comp_continuous cc Real.cos_mem_Icc
  exact (((cs.pow 2).mul c2).sub ((continuous_const.mul cc).mul c1)).mul cs
 rw[heq,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>h8 θ) (h9.intervalIntegrable 0 π)]
 simp[G,sin_zero,sin_pi]
lemma laplacian_comp_stereo_axis {s:ℝ} (hs:s^2=1) {w:Euc 3→ℝ} {f:ℝ→ℝ}
  (hf:BL f (Icc (-1) 1)) (hwf:AW w f) (x:Euc 2) :
  Aj (Aj (w∘Af s) 0) 0 x+Aj (Aj (w∘Af s) 1) 1 x =
   (4/(1+(x 0^2+x 1^2))^2)*Ak w (Af s x):=by
 set I:Set ℝ:=Icc (-1) 1;have hk:BL (BP f I) I:=qA hf
 let q:Euc 2→ℝ:=fun y=>y 0^2+y 1^2;let ζ:ℝ→ℝ:=fun r=>s*(r-1)/(1+r)
 have hh:∀ y,‖Af s y‖=1:=fun y =>
  mem_sphere_zero_iff_norm.mp (AN hs y)
 have h7:w∘Af s=fun y=>f (ζ (q y)):=funext fun y =>
  (hwf (Af s y) (hh y)).1
 have hζI:∀ y,ζ (q y)∈I:=fun y=>by
  have hl:0≤q y:=add_nonneg (sq_nonneg _) (sq_nonneg _);have h1:0<1+q y:=by linarith
  have hm:ζ (q y)^2≤1:=by
   have hi:1-ζ (q y)^2=4*q y/(1+q y)^2:=by
    dsimp only[ζ]; field_simp[h1.ne'];linear_combination -(q y-1)^2*hs
   linarith[div_nonneg (mul_nonneg (by norm_num:(0:ℝ)≤4) hl) (sq_nonneg (1+q y))]
  exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hm))
 have hc:∀ y,DifferentiableAt ℝ q y:=fun y =>
  ((BU (𝕜 := ℝ) (0:Fin 2)).differentiableAt.pow 2).add
   ((BU (𝕜 := ℝ) (1:Fin 2)).differentiableAt.pow 2)
 have he:∀ y (i:Fin 2),Aj q i y=2*y i:=fun y i=>by
  have hd:=(((BU (𝕜 := ℝ) (0:Fin 2)).hasFDerivAt (x:=y)).pow 2).add
   (((BU (𝕜 := ℝ) (1:Fin 2)).hasFDerivAt (x:=y)).pow 2)
  have h:Aj q i y=_:=congrArg (fun L=>L (BT i 1)) hd.fderiv
  rw[h]; fin_cases i<;>simp
 have h8:∀ y,0<1+q y:=fun y=>by dsimp only[q]; positivity
 have hdζ:∀ {r:ℝ},1+r≠0→BQ ζ (2*s/(1+r)^2) r:=fun {r} hr=>by
  have h1:=((hasDerivAt_id r).sub_const (1:ℝ)).const_mul s
  have h2:=(hasDerivAt_id r).const_add (1:ℝ)
  exact (h1.div h2 hr).congr_deriv (by simp only[id_eq]; field_simp[hr]; ring)
 have hg:∀ i y,Aj (fun z=>f (ζ (q z))) i y =
   BP f I (ζ (q y))*(4*s*y i/(1+q y)^2):=fun i y=>by
  have hd:=qp hf hζI ((hdζ (h8 y).ne').comp_hasFDerivAt y (hc y).hasFDerivAt)
  have h:=congrArg (fun L=>L (BT i 1)) hd.fderiv;simp only[smul_apply,smul_eq_mul] at h
  change Aj (fun z=>f (ζ (q z))) i y =
   BP f I (ζ (q y))*(2*s/(1+q y)^2*Aj q i y) at h
  rw[h,he]; field_simp[(h8 y).ne']; ring
 have h9:∀ i:Fin 2,Aj (Aj (fun z=>f (ζ (q z))) i) i x =
   BP (BP f I) I (ζ (q x))*(16*x i^2/(1+q x)^4) +
   BP f I (ζ (q x))*(4*s*(1+q x-4*x i^2)/(1+q x)^3):=fun i=>by
  rw[funext (hg i)];have d1:=qp hk hζI ((hdζ (h8 x).ne').comp_hasFDerivAt x (hc x).hasFDerivAt)
  have h4:BR (fun y:Euc 2=>4*s*y i)
    ((4*s)•BU (𝕜 := ℝ) i) x :=
   ((BU (𝕜 := ℝ) i).hasFDerivAt (x:=x)).const_mul (4*s)
  have h6:1+q x≠0:=(h8 x).ne';have ha:(1+q x)^2≠0:=CJ 2 h6
  have h5:BR (fun y:Euc 2=>(1+q y)^2)
    ((2+2*q x)•fderiv ℝ q x) x:=by
   simpa using ((hc x).hasFDerivAt.const_add (1:ℝ)).pow 2
  have h1:Aj (fun y=>BP f I (ζ (q y))) i x =
    BP (BP f I) I (ζ (q x))*(2*s/(1+q x)^2*(2*x i)):=by
   rw[← he x i]
   simpa only [Aj,smul_apply,smul_eq_mul] using congrArg (fun L=>L (BT i (1:ℝ))) d1.fderiv
  have h2:Aj (fun y=>4*s*y i/(1+q y)^2) i x =
    4*s*(1+q x-4*x i^2)/(1+q x)^3:=by
   rw[q2 (f:=fun y=>4*s*y i) (g:=fun y=>(1+q y)^2) h4.differentiableAt h5.differentiableAt ha i]
   have hn:Aj (fun y:Euc 2=>4*s*y i) i x=4*s:=by
    simpa [Aj] using congrArg (fun L=>L (BT i (1:ℝ))) h4.fderiv
   have ho:Aj (fun y=>(1+q y)^2) i x=(2+2*q x)*(2*x i):=by
    rw[← he x i]
    simpa only [Aj,smul_apply,smul_eq_mul] using congrArg (fun L=>L (BT i (1:ℝ))) h5.fderiv
   rw[hn,ho]; field_simp[h6]; ring
  have hp:DifferentiableAt ℝ (fun y:Euc 2=>4*s*y i) x:=h4.differentiableAt
  have hq:DifferentiableAt ℝ (fun y:Euc 2=>(1+q y)^2) x:=h5.differentiableAt
  have hj:DifferentiableAt ℝ (fun y:Euc 2=>4*s*y i*((1+q y)^2)⁻¹) x :=hp.mul (hq.inv ha)
  simp only[← div_eq_mul_inv] at hj
  rw[q4 (f:=fun y=>BP f I (ζ (q y)))
   (g:=fun y=>4*s*y i/(1+q y)^2) d1.differentiableAt hj i,h1,h2]
  field_simp[h6]
  linear_combination 16*BP (BP f I) I (ζ (q x))*x i^2*hs
 rw[h7,h9 0,h9 1,(hwf (Af s x) (hh x)).2];have ht:Af s x 2=ζ (q x):=rfl
 have h6:1+q x≠0:=(h8 x).ne'
 have hu:1-ζ (q x)^2=4*q x/(1+q x)^2:=by
  dsimp only[ζ]; field_simp[h6]; linear_combination -(q x-1)^2*hs
 rw[ht,hu]; dsimp only[ζ];have hb:x 0^2+x 1^2=q x:=rfl;simp only[hb]; field_simp[h6]; ring
lemma stereo_integral_eq_sphInt {f:Euc 3→ℝ} (hf:Continuous f) :
  ∫ x:Euc 2,f (Af 1 x)*(4/(1+(x 0^2+x 1^2))^2)=Al f:=by
 let g:ℝ × ℝ→ℝ:=fun p =>
  f (Bx
   ![2*p.1/(1+(p.1^2+p.2^2)),2*p.2/(1+(p.1^2+p.2^2)),(p.1^2+p.2^2-1)/(1+(p.1^2+p.2^2))]) *
  (4/(1+(p.1^2+p.2^2))^2)
 have h8:(∫ x:Euc 2,f (Af 1 x)*(4/(1+(x 0^2+x 1^2))^2)) =
   ∫ p:ℝ × ℝ,g p:=by
  rw[← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (equiv (Fin 2) ℝ).symm.toHomeomorph.measurableEmbedding,
   ← (MeasureTheory.volume_preserving_finTwoArrow (α:=ℝ)).integral_comp
    (MeasurableEquiv.finTwoArrow (α:=ℝ)).measurableEmbedding]
  refine integral_congr_ae (Bm fun x => ?_)
  simp[g,Af]
 rw[h8,← integral_comp_polarCoord_symm]
 have hn:∀ r φ:ℝ,g (polarCoord.symm (r,φ)) =
   f (Bx
    ![2*r*cos φ/(1+r^2),2*r*sin φ/(1+r^2),
     (r^2-1)/(1+r^2)])*(4/(1+r^2)^2):=by
  intro r φ
  have hC:(r*cos φ)^2+(r*sin φ)^2=r^2:=by
   calc (r*cos φ)^2+(r*sin φ)^2
       = r^2*(cos φ^2+sin φ^2):=by ring
     _=r^2:=by rw[CO,mul_one]
  simp[g,polarCoord_symm_apply,hC,mul_assoc]
 obtain⟨M,hM⟩:=(isCompact_sphere (0:Euc 3) 1).exists_bound_of_continuousOn hf.continuousOn
 have hu:∀ r φ:ℝ,‖f (Bx
   ![2*r*cos φ/(1+r^2),2*r*sin φ/(1+r^2),
    (r^2-1)/(1+r^2)])‖≤M:=by
  intro r φ;apply hM
  rw[mem_sphere,dist_zero_right]
  suffices h:‖_‖^2=1 by nlinarith[norm_nonneg (Bx
   ![2*r*cos φ/(1+r^2),2*r*sin φ/(1+r^2),(r^2-1)/(1+r^2)])]
  rw[norm_sq_eq];have hb:1+r^2≠0:=by positivity
  simp only[Fin.sum_univ_three,norm_eq_abs,sq_abs,Fin.isValue]
  change (2*r*cos φ/(1+r^2))^2+(2*r*sin φ/(1+r^2))^2 +((r^2-1)/(1+r^2))^2=1;field_simp[hb]
  linear_combination 4*r^2*CO φ
 have hh:IntegrableOn
   (fun p:ℝ × ℝ=>p.1•g (polarCoord.symm p)) polarCoord.target:=by
  have hv:Continuous (fun p:ℝ × ℝ=>p.1•g (polarCoord.symm p)):=by
   have cD:Continuous (fun p:ℝ × ℝ=>1+p.1^2) :=continuous_const.add (continuous_fst.pow 2)
   have hD:∀ p:ℝ × ℝ,(1:ℝ)+p.1^2≠0:=fun _=>by positivity
   have hE:Continuous (fun p:ℝ × ℝ=>Bx
     ![2*p.1*cos p.2/(1+p.1^2),2*p.1*sin p.2/(1+p.1^2),(p.1^2-1)/(1+p.1^2)]) :=
    (equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun m=>by
     fin_cases m
     · exact ((continuous_const.mul Bf).mul
        (continuous_cos.comp Bg)).div cD hD
     · exact ((continuous_const.mul Bf).mul
        (continuous_sin.comp Bg)).div cD hD
     · exact ((continuous_fst.pow 2).sub Be).div cD hD)
   have hc:=continuous_fst.mul ((hf.comp hE).mul
    ((Be (y:=(4:ℝ))).div (cD.pow 2) fun p=>CJ 2 (hD p)))
   have heq:(fun p:ℝ × ℝ=>p.1•g (polarCoord.symm p))=fun p:ℝ × ℝ =>
     p.1*(f (Bx
      ![2*p.1*cos p.2/(1+p.1^2),2*p.1*sin p.2/(1+p.1^2),
       (p.1^2-1)/(1+p.1^2)])*(4/(1+p.1^2)^2)):=by
    ext p; rw[smul_eq_mul,hn]
   rwa[heq]
  have ho:IntegrableOn
    (fun r:ℝ => |M| * (4*r/(1+r^2)^2)) (Ioi 0):=by
   let hq:ℝ→ℝ:=fun r => -2 * |M| / (1+r^2)
   have hF:ContinuousAt hq 0 :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2)) (by norm_num)
   refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg (l:=0) hF.continuousWithinAt
    (fun r _=>by
     have hb:(1:ℝ)+r^2≠0:=by positivity
     have hd:BQ hq (-2 * |M| * (-(0+2*r^(2-1))/(1+r^2)^2)) r :=
      (((hasDerivAt_const r (1:ℝ)).add (hasDerivAt_pow 2 r)).inv hb).const_mul (-2 * |M|)
     convert hd using 1; field_simp[hb]; ring)
    (fun r (hr:0 < r)=>mul_nonneg (abs_nonneg M)
     (div_nonneg (by linarith) (by positivity))) ?_
   have hx:Tendsto (fun r:ℝ=>(1+r^2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
     (Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_pow_atTop (by norm_num)))
   simpa [hq,div_eq_mul_inv] using hx.const_mul (-2 * |M|)
  have hi:IntegrableOn (fun _:ℝ=>(1:ℝ))
    (Ioo (-π) π):=by simp
  have hy:IntegrableOn (fun p:ℝ × ℝ=>(|M| * (4*p.1/(1+p.1^2)^2))*1)
    (Ioi 0×ˢIoo (-π) π):=by
   have hp:=ho.integrable.mul_prod hi.integrable;rwa[Measure.prod_restrict] at hp
  rw[polarCoord_target]
  refine hy.mono' hv.aestronglyMeasurable ?_
  rw[ae_restrict_iff' (isOpen_Ioi.prod isOpen_Ioo).measurableSet]
  refine Bm fun p hp => ?_
  have hr:0 < p.1:=hp.1
  simp only[hn,smul_eq_mul,norm_mul,norm_eq_abs,abs_of_pos hr,
   abs_of_pos (show 0<4/(1+p.1^2)^2 by positivity),mul_one]
  have h1:=hu p.1 p.2;have h2:M ≤ |M| := le_abs_self M
  have h3:‖f (Bx
    ![2*p.1*cos p.2/(1+p.1^2),2*p.1*sin p.2/(1+p.1^2),(p.1^2-1)/(1+p.1^2)])‖ ≤ |M| := le_trans h1 h2
  calc p.1*(‖f _‖*(4/(1+p.1^2)^2))
      ≤ p.1*(|M| * (4/(1+p.1^2)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity)) hr.le
    _ = |M| * (4*p.1/(1+p.1^2)^2):=by ring
 have hg:IntegrableOn (fun p:ℝ × ℝ=>p.1•g (polarCoord.symm p))
   (Ioi 0×ˢIoo (-π) π):=by rwa[polarCoord_target] at hh
 have hG:(∫ p in Ioi (0:ℝ)×ˢIoo (-π) π,p.1•g (polarCoord.symm p)) =
   ∫ r in Ioi (0:ℝ),∫ φ in Ioo (-π) π,r•g (polarCoord.symm (r,φ)) :=
  MeasureTheory.setIntegral_prod (fun p:ℝ × ℝ=>p.1•g (polarCoord.symm p)) hg
 rw[polarCoord_target,hG];let h5:ℝ→ℝ:=fun θ=>(1+cos θ)/sin θ
 let h7:ℝ→ℝ:=fun r =>
  (∫ φ in (0:ℝ)..(2*π),f (Bx
    ![2*r*cos φ/(1+r^2),2*r*sin φ/(1+r^2),(r^2-1)/(1+r^2)]))*(4*r/(1+r^2)^2)
 have ha:∀ r>0,
   (∫ φ in Ioo (-π) π,r•g (polarCoord.symm (r,φ)))=h7 r:=by
  intro r _
  have hz:Function.Periodic (fun φ=>f (Bx
    ![2*r*cos φ/(1+r^2),2*r*sin φ/(1+r^2),
     (r^2-1)/(1+r^2)])) (2*π):=fun φ=>by
   simp[Real.cos_add_two_pi,Real.sin_add_two_pi]
  have heq_int:(∫ φ in (-π)..Real.pi,f (Bx
    ![2*r*cos φ/(1+r^2),2*r*sin φ/(1+r^2),(r^2-1)/(1+r^2)])) =
   ∫ φ in (0:ℝ)..(2*π),f (Bx
    ![2*r*cos φ/(1+r^2),2*r*sin φ/(1+r^2),
     (r^2-1)/(1+r^2)]):=by
   have h1:=intervalIntegral.integral_comp_add_right
    (fun φ=>f (Bx
     ![2*r*cos φ/(1+r^2),2*r*sin φ/(1+r^2),(r^2-1)/(1+r^2)])) (2*π) (a := -π) (b:=0)
   have h2:(∫ φ in (-π)..0,f (Bx
     ![2*r*cos (φ+2*π)/(1+r^2),2*r*sin (φ+2*π)/(1+r^2),(r^2-1)/(1+r^2)])) =
    ∫ φ in (-π)..0,f (Bx
     ![2*r*cos φ/(1+r^2),2*r*sin φ/(1+r^2),(r^2-1)/(1+r^2)]) :=
    intervalIntegral.integral_congr fun φ _=>hz φ
   have hc:Continuous (fun φ=>f (Bx
     ![2*r*cos φ/(1+r^2),2*r*sin φ/(1+r^2),(r^2-1)/(1+r^2)])) :=
    hf.comp ((equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun m=>by
     fin_cases m
     · exact (((Be (y:=2*r)).mul continuous_cos).div_const (1+r^2))
     · exact (((Be (y:=2*r)).mul CP).div_const (1+r^2))
     · exact Be (y:=(r^2-1)/(1+r^2))))
   have h3:=intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) (-π) 0)
    (hc.intervalIntegrable (μ:=volume) 0 π)
   have h4:=intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ:=volume) 0 π)
    (hc.intervalIntegrable (μ:=volume) π (2*π))
   rw[h2,show -π+2*π=π by ring,zero_add] at h1
   linarith
  rw[← MeasureTheory.integral_Ioc_eq_integral_Ioo,
   ← intervalIntegral.integral_of_le (by linarith[pi_pos] : -π≤π)]
  simp only[hn,smul_eq_mul,show ∀ a b:ℝ,r*(a*b)=a*(r*b) from fun a b=>by ring,
   intervalIntegral.integral_mul_const,heq_int,h7]
  ring
 rw[CV measurableSet_Ioi fun r hr=>ha r hr]
 have h9:∀ {θ:ℝ},θ∈Ioo 0 π→cos θ<1:=fun hθ=>by
  rw[← cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
 have he:∀ {θ:ℝ},θ∈Ioo 0 π → -1 < cos θ:=fun hθ=>by
  rw[← cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
 have hj:∀ θ∈Ioo 0 π,0 < h5 θ:=fun θ hθ =>
  div_pos (by linarith[he hθ]) (CU hθ.1 hθ.2)
 have h6:∀ θ∈Ioo 0 π,
   BQ h5 (-(1/(1-cos θ))) θ:=by
  intro θ hθ;have hs:sin θ≠0:=(CU hθ.1 hθ.2).ne'
  have ht:1-cos θ≠0:=by linarith[h9 hθ]
  have hd:BQ h5
    (((0 + -sin θ)*sin θ-(1+cos θ)*cos θ)/sin θ^2) θ :=
   ((hasDerivAt_const θ (1:ℝ)).add (hasDerivAt_cos θ)).div (hasDerivAt_sin θ) hs
  convert hd using 1
  rw[show -(1/(1-cos θ)) = -1/(1-cos θ) by ring,
   div_eq_div_iff ht (CJ 2 hs)]
  linear_combination (-cos θ)*CN θ
 have hk:InjOn h5 (Ioo 0 π):=by
  have hw:StrictAntiOn h5 (Ioo 0 π) :=
   strictAntiOn_of_deriv_neg (convex_Ioo 0 π) (fun θ hθ=>(h6 θ hθ).continuousAt.continuousWithinAt)
    fun θ hθ=>by
     rw[interior_Ioo] at hθ;rw[(h6 θ hθ).deriv]
     exact neg_neg_of_pos (one_div_pos.mpr (by linarith[h9 hθ]))
  exact hw.injOn
 have hl:h5 '' Ioo 0 π=Ioi 0:=by
  refine Subset.antisymm (by rintro _ ⟨θ,hθ,rfl⟩; exact hj θ hθ) fun r (hr:0 < r) => ?_
  let θ:ℝ:=arccos ((r^2-1)/(1+r^2))
  have hm : -1<(r^2-1)/(1+r^2)∧(r^2-1)/(1+r^2)<1:=by
   have hb:0<1+r^2:=by positivity
   exact ⟨by rw[lt_div_iff₀ hb]; nlinarith,by rw[div_lt_iff₀ hb]; nlinarith⟩
  have hθ:θ∈Ioo 0 π :=⟨Real.arccos_pos.mpr hm.2,Real.arccos_lt_pi.mpr hm.1⟩
  refine⟨θ,hθ,?_⟩
  have hb:0<1+r^2:=by positivity
  have hA:sin θ=2*r/(1+r^2):=by
   rw[Real.sin_arccos,show 1-((r^2-1)/(1+r^2))^2 =
    (2*r/(1+r^2))^2 by field_simp[hb.ne']; ring,
    sqrt_sq (by positivity)]
  simp only[h5,hA,Real.cos_arccos hm.1.le hm.2.le,θ];field_simp[hr.ne',hb.ne']; ring
 rw[← hl,MeasureTheory.integral_image_eq_integral_abs_deriv_smul
  measurableSet_Ioo (fun θ hθ=>(h6 θ hθ).hasDerivWithinAt) hk h7]
 unfold Al
 rw[intervalIntegral.integral_of_le pi_pos.le,MeasureTheory.integral_Ioc_eq_integral_Ioo]
 refine CV measurableSet_Ioo fun θ hθ => ?_
 have hs:0 < sin θ:=CU hθ.1 hθ.2;have ht:0<1-cos θ:=by linarith[h9 hθ]
 have h1p:0<1+cos θ:=by linarith[he hθ]
 have hb:1+h5 θ^2=2/(1-cos θ):=by
  simp only[h5]; field_simp[hs.ne',ht.ne'];nlinarith[CN θ]
 have hH:2*h5 θ/(1+h5 θ^2)=sin θ:=by
  rw[hb]; simp only[h5]; field_simp[hs.ne',ht.ne'];nlinarith[CN θ]
 have hI:(h5 θ^2-1)/(1+h5 θ^2)=cos θ:=by
  rw[hb]; simp only[h5]; field_simp[hs.ne',ht.ne'];nlinarith[CN θ]
 have hJ:∀ φ,Bx
   ![2*h5 θ*cos φ/(1+h5 θ^2),2*h5 θ*sin φ/(1+h5 θ^2),
    (h5 θ^2-1)/(1+h5 θ^2)]=Ao θ φ:=fun φ=>by
  ext m; fin_cases m<;>simp[Ao,← hH,← hI]<;>ring
 have hB : |-(1/(1-cos θ))| * (4*h5 θ/(1+h5 θ^2)^2)=sin θ:=by
  rw[abs_neg,abs_of_pos (one_div_pos.mpr ht),hb];simp only[h5]; field_simp[hs.ne',ht.ne']
  nlinarith[CN θ]
 simp only[h7,hJ,smul_eq_mul];rw[← mul_assoc,mul_comm |-(1/(1-cos θ))|,mul_assoc,hB]
lemma sphInt_one:Al (fun _=>(1:ℝ))=4*π:=by
 unfold Al;simp[intervalIntegral.integral_const,integral_sin,cos_zero,cos_pi];ring
section Part3
def BG (U:Set (Euc 2)) (ψ:Euc 2→Ai):Prop :=IsOpen U ∧ContMDiffOn (𝓡 2) (𝓡 2) ∞ ψ U ∧
 InjOn ψ U ∧
 ∀ x∈U,Injective (mfderiv (𝓡 2) (𝓡 2) ψ x)
abbrev BI:Type :=∀ p:Ai,TangentSpace (𝓡 2) p →ₗ[ℝ] TangentSpace (𝓡 2) p →ₗ[ℝ] ℝ
def BK (ψ:Euc 2→Ai) (x:Euc 2) (i:Fin 2) :
  TangentSpace (𝓡 2) (ψ x) :=
 mfderiv (𝓡 2) (𝓡 2) ψ x (BT i 1)
def BJ (g:BI) (ψ:Euc 2→Ai) (x:Euc 2)
  (i j:Fin 2):ℝ :=
 g (ψ x) (BK ψ x i) (BK ψ x j)
def BF (g:BI):Prop :=(∀ p v w,g p v w=g p w v) ∧(∀ p v,v≠0→0 < g p v v) ∧
 ∀ U ψ,BG U ψ → ∀ i j:Fin 2,BL (fun x=>BJ g ψ x i j) U
def BH (φ:Ai→Euc 3):BI :=
 fun p =>
  ((innerₛₗ ℝ (E:=Euc 3)).comp (mfderiv (𝓡 2) (𝓡 3) φ p).toLinearMap).compl₂
   (mfderiv (𝓡 2) (𝓡 3) φ p).toLinearMap
def Ay (g:Euc 2→Fin 2→Fin 2→ℝ) (x:Euc 2):ℝ :=g x 0 0*g x 1 1-g x 0 1*g x 1 0
def Az (g:Euc 2→Fin 2→Fin 2→ℝ) (x:Euc 2) (i j:Fin 2):ℝ :=
 (if i=j then g x (1-i) (1-j) else -g x i j)/Ay g x
def An (g:Euc 2→Fin 2→Fin 2→ℝ) (k i j:Fin 2) (x:Euc 2):ℝ :=
 (1/2:ℝ) * ∑ l:Fin 2,Az g x k l *
  (Aj (fun y=>g y j l) i x+Aj (fun y=>g y i l) j x - Aj (fun y=>g y i j) l x)
def Aq (g:Euc 2→Fin 2→Fin 2→ℝ) (l i j k:Fin 2) (x:Euc 2):ℝ :=
 Aj (An g l j k) i x-Aj (An g l i k) j x +
  ∑ m:Fin 2,(An g l i m x*An g m j k x-An g l j m x*An g m i k x)
def BA (g:Euc 2→Fin 2→Fin 2→ℝ) (j k:Fin 2) (x:Euc 2):ℝ :=∑ i:Fin 2,Aq g i i j k x
def Ar (g:Euc 2→Fin 2→Fin 2→ℝ) (x:Euc 2):ℝ :=∑ j:Fin 2,∑ k:Fin 2,Az g x j k*BA g j k x
def roundMetric:BI:=BH Bl
def Ae (w:Euc 3→ℝ):BI :=fun p=>exp (w p.1)•roundMetric p
lemma qq {f g:Euc 2→ℝ} {x:Euc 2} (h:f=ᶠ[nhds x] g) (i:Fin 2) :
  Aj f i x=Aj g i x:=by
 simp only[Aj,h.fderiv_eq]
lemma qg {f g:Euc 2→ℝ} {x:Euc 2} (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (i:Fin 2) :
  Aj (fun y=>f y+g y) i x=Aj f i x+Aj g i x :=
 congrArg (fun L=>L (BT i 1)) (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
lemma qx {f g:Euc 2→ℝ} {x:Euc 2} (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (i:Fin 2) :
  Aj (fun y=>f y-g y) i x=Aj f i x-Aj g i x :=
 congrArg (fun L=>L (BT i 1)) (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
lemma qi {f:Fin 2→Euc 2→ℝ} {x:Euc 2} (hf:∀ a:Fin 2,DifferentiableAt ℝ (f a) x) (i:Fin 2) :
  Aj (fun y => ∑ a:Fin 2,f a y) i x = ∑ a:Fin 2,Aj (f a) i x :=
 congrArg (fun L=>L (BT i 1))
  (HasFDerivAt.fun_sum (u:=Finset.univ) fun a _=>(hf a).hasFDerivAt).fderiv
lemma qe {f:Euc 2→ℝ} {x:Euc 2} (hf:BM f x)
  (i j:Fin 2):Aj (Aj f j) i x=Aj (Aj f i) j x:=by
 have h4:=(hf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
 have h1:=congrArg (fun L=>L (BT i 1))
  ((BV ℝ (BT j (1:ℝ))).hasFDerivAt.comp x h4.hasFDerivAt).fderiv
 have h2:=congrArg (fun L=>L (BT j 1))
  ((BV ℝ (BT i (1:ℝ))).hasFDerivAt.comp x h4.hasFDerivAt).fderiv
 exact h1.trans (((hf.isSymmSndFDerivAt (by rw[minSmoothness_of_isRCLikeNormedField]; exact
                                             WithTop.coe_le_coe.mpr le_top)).eq _ _).trans h2.symm)
lemma q5 {f:Euc 2→ℝ} {x:Euc 2} (hf:BM f x) (i:Fin 2) :
  BM (Aj f i) x :=
 (BV ℝ (BT i (1:ℝ))).contDiff.contDiffAt.comp x
  (hf.fderiv_right (m:=∞) (by simp))
lemma qu {Ω:Euc 2→ℝ} (hΩ:ContDiff ℝ ∞ Ω) (b c:Fin 2) (z:Euc 2) :
    let h:Euc 2→Fin 2→Fin 2→ℝ:=fun y p q=>exp (Ω y)*if p=q then 1 else 0
    BA h b c z =
      -(1/2:ℝ)*(Aj (Aj Ω 0) 0 z+Aj (Aj Ω 1) 1 z) *
        (if b=c then 1 else 0):=by
  intro h
  have h4:∀ y:Euc 2,∀ k i j:Fin 2,An h k i j y =
      (1/2:ℝ)*((if k=j then Aj Ω i y else 0) +(if k=i then Aj Ω j y else 0) -
        (if i=j then Aj Ω k y else 0)):=by
    intro y k i j;have he:exp (Ω y)≠0:=(exp_pos _).ne'
    have h8:∀ p q r:Fin 2,Aj (fun u=>h u p q) r y =
        exp (Ω y)*Aj Ω r y*(if p=q then 1 else 0):=fun p q r=>by
      rw[q4 (f:=fun u=>exp (Ω u)) (g:=fun _=>if p=q then (1:ℝ) else 0)
        ((hΩ.differentiable (by simp) y).exp) (differentiableAt_const _) r]
      have h9:Aj (fun u=>exp (Ω u)) r y=exp (Ω y)*Aj Ω r y:=by
        have hd:=(hasDerivAt_exp (Ω y)).comp_hasFDerivAt y
          (hΩ.differentiable (by simp) y).hasFDerivAt
        exact congrArg (fun L=>L (BT r 1)) hd.fderiv
      have ha:Aj (fun _:Euc 2=>if p=q then (1:ℝ) else 0) r y=0:=by simp[Aj]
      rw[h9,ha]; ring
    have hb:(1-(0:Fin 2))=1:=rfl;have hc:(1-(1:Fin 2))=0:=rfl
    fin_cases k<;>fin_cases i<;>fin_cases j <;>
      (simp only[Fin.zero_eta,Fin.mk_one,An,h8,Fin.sum_univ_two]
       simp only[Az,Ay,h,Fin.isValue,↓reduceIte,Fin.zero_ne_one,one_ne_zero,hb,hc]
       have hf:exp (Ω y)*exp (Ω y)≠0:=mul_ne_zero he he;field_simp[he,hf]; ring)
  have hpΩ:∀ i:Fin 2,DifferentiableAt ℝ (Aj Ω i) z:=fun i =>
    (q5 hΩ.contDiffAt i).differentiableAt (by simp)
  have h7:∀ (c:ℝ) (i r:Fin 2),Aj (fun y=>c*Aj Ω i y) r z =
      c*Aj (Aj Ω i) r z:=fun c i r =>
    congrArg (fun L=>L (BT r 1)) ((hpΩ i).hasFDerivAt.const_mul c).fderiv
  have h5:∀ k i j r:Fin 2,Aj (An h k i j) r z =
      (1/2:ℝ)*((if k=j then Aj (Aj Ω i) r z else 0) +
        (if k=i then Aj (Aj Ω j) r z else 0) -
        (if i=j then Aj (Aj Ω k) r z else 0)):=by
    intro k i j r
    have hg:An h k i j=fun y =>
        (if k=j then (1/2:ℝ)*Aj Ω i y else 0) +
        (if k=i then (1/2:ℝ)*Aj Ω j y else 0) -
        (if i=j then (1/2:ℝ)*Aj Ω k y else 0):=by
      ext y; rw[h4 y k i j]; split_ifs<;>ring
    have d1:DifferentiableAt ℝ (fun y=>if k=j then (1/2:ℝ)*Aj Ω i y else 0) z:=by
      by_cases h1:k=j
      · simp only[h1,↓reduceIte]; exact (hpΩ i).const_mul _
      · simp only[h1,↓reduceIte]; exact differentiableAt_const _
    have d2:DifferentiableAt ℝ (fun y=>if k=i then (1/2:ℝ)*Aj Ω j y else 0) z:=by
      by_cases h1:k=i
      · simp only[h1,↓reduceIte]; exact (hpΩ j).const_mul _
      · simp only[h1,↓reduceIte]; exact differentiableAt_const _
    have d3:DifferentiableAt ℝ (fun y=>if i=j then (1/2:ℝ)*Aj Ω k y else 0) z:=by
      by_cases h1:i=j
      · simp only[h1,↓reduceIte]; exact (hpΩ k).const_mul _
      · simp only[h1,↓reduceIte]; exact differentiableAt_const _
    rw[hg]
    have hh:Aj (fun y=>(if k=j then (1/2:ℝ)*Aj Ω i y else 0) +
        (if k=i then (1/2:ℝ)*Aj Ω j y else 0) -
        (if i=j then (1/2:ℝ)*Aj Ω k y else 0)) r z =
      (Aj (fun y=>if k=j then (1/2:ℝ)*Aj Ω i y else 0) r z +
        Aj (fun y=>if k=i then (1/2:ℝ)*Aj Ω j y else 0) r z) -
        Aj (fun y=>if i=j then (1/2:ℝ)*Aj Ω k y else 0) r z :=
      (qx (d1.add d2) d3 r).trans (congrArg (· - _) (qg d1 d2 r))
    rw[hh]
    exact (by
      have e1:Aj (fun y=>if k=j then (1/2:ℝ)*Aj Ω i y else 0) r z =
          if k=j then (1/2:ℝ)*Aj (Aj Ω i) r z else 0:=by
        by_cases h1:k=j
        · simp only[h1,↓reduceIte]; exact h7 (1/2) i r
        · simp[h1,Aj]
      have e2:Aj (fun y=>if k=i then (1/2:ℝ)*Aj Ω j y else 0) r z =
          if k=i then (1/2:ℝ)*Aj (Aj Ω j) r z else 0:=by
        by_cases h1:k=i
        · simp only[h1,↓reduceIte]; exact h7 (1/2) j r
        · simp[h1,Aj]
      have e3:Aj (fun y=>if i=j then (1/2:ℝ)*Aj Ω k y else 0) r z =
          if i=j then (1/2:ℝ)*Aj (Aj Ω k) r z else 0:=by
        by_cases h1:i=j
        · simp only[h1,↓reduceIte]; exact h7 (1/2) k r
        · simp[h1,Aj]
      rw[e1,e2,e3]; split_ifs<;>ring)
  have h6:Aj (Aj Ω 1) 0 z=Aj (Aj Ω 0) 1 z :=qe hΩ.contDiffAt 0 1
  fin_cases b<;>fin_cases c <;>
    (simp only[Fin.zero_eta,Fin.mk_one,BA,Aq,Fin.sum_univ_two,h5,h4,
      Fin.isValue,↓reduceIte,Fin.zero_ne_one,one_ne_zero]
     try rw[h6]
     ring)
def qb (Φ:Euc 2→Euc 2) (i a:Fin 2) (y:Euc 2):ℝ :=
 (match i,a with
  | 0,0=>Aj (fun u=>Φ u 1) 1 y
  | 0,1 => -Aj (fun u=>Φ u 0) 1 y
  | 1,0 => -Aj (fun u=>Φ u 1) 0 y
  | 1,1=>Aj (fun u=>Φ u 0) 0 y) /
  (Aj (fun u=>Φ u 0) 0 y*Aj (fun u=>Φ u 1) 1 y -
   Aj (fun u=>Φ u 0) 1 y*Aj (fun u=>Φ u 1) 0 y)
lemma qv {h:Euc 2→Fin 2→Fin 2→ℝ} (hh:∀ a b:Fin 2,ContDiff ℝ ∞ (fun z=>h z a b))
  (hhdet:∀ z,0 < Ay h z) (c a b:Fin 2) :
  ContDiff ℝ ∞ (An h c a b):=by
 have h4:ContDiff ℝ ∞ (Ay h) :=((hh 0 0).mul (hh 1 1)).sub ((hh 0 1).mul (hh 1 0))
 have h5:∀ r t:Fin 2,ContDiff ℝ ∞ (fun z=>Az h z r t):=fun r t=>by
  by_cases hrt:r=t
  · have h6:ContDiff ℝ ∞ (fun z=>h z (1-r) (1-t)/Ay h z) :=
     (hh (1-r) (1-t)).div h4 fun z=>(hhdet z).ne'
    simpa only [Az,hrt,↓reduceIte] using h6
  · have h6:ContDiff ℝ ∞ (fun z => -h z r t/Ay h z) :=
     (hh r t).neg.div h4 fun z=>(hhdet z).ne'
    simpa only [Az,hrt,↓reduceIte] using h6
 have h7:∀ r t m,ContDiff ℝ ∞ (Aj (fun z=>h z r t) m):=fun r t m =>
  (BV ℝ (BT m (1:ℝ))).contDiff.comp
   ((hh r t).fderiv_right (m:=∞) (by simp))
 exact contDiff_const.mul (ContDiff.sum fun d _ =>
  (h5 c d).mul (((h7 b d a).add (h7 a d b)).sub (h7 a b d)))
lemma qo {V:Set (Euc 2)} (hV:IsOpen V) {Φ:Euc 2→Euc 2}
  (hΦ:BL Φ V) {f:Euc 2→ℝ} (hf:ContDiff ℝ ∞ f)
  {y:Euc 2} (hy:y∈V) (r:Fin 2) :
  Aj (fun u=>f (Φ u)) r y =
   ∑ e:Fin 2,Aj (fun u=>Φ u e) r y*Aj f e (Φ y):=by
 have hΦy:BM Φ y:=hΦ.contDiffAt (hV.mem_nhds hy)
 have hd:=(hf.differentiable (by simp) (Φ y)).hasFDerivAt.comp y
  (hΦy.differentiableAt (by simp)).hasFDerivAt
 have hv:fderiv ℝ Φ y (BT r 1) =
   Aj (fun u=>Φ u 0) r y•BT (0:Fin 2) 1 +
    Aj (fun u=>Φ u 1) r y•BT (1:Fin 2) 1:=by
  ext a
  have ha:Aj (fun u=>Φ u a) r y=(fderiv ℝ Φ y (BT r 1)) a :=
   congrArg (fun L=>L (BT r 1))
    (((BU (𝕜 := ℝ) a).hasFDerivAt.comp y
     (hΦy.differentiableAt (by simp)).hasFDerivAt).fderiv)
  rw[← ha]; fin_cases a<;>simp
 have ha:Aj (fun u=>f (Φ u)) r y =
   fderiv ℝ f (Φ y) (fderiv ℝ Φ y (BT r 1)) :=
  congrArg (fun L=>L (BT r 1)) hd.fderiv
 rw[ha,hv,map_add,map_smul,map_smul,Fin.sum_univ_two]; rfl
lemma qw {V:Set (Euc 2)} (hV:IsOpen V) {Φ:Euc 2→Euc 2}
    (hΦ:BL Φ V) {h g:Euc 2→Fin 2→Fin 2→ℝ}
    (hh:∀ a b:Fin 2,ContDiff ℝ ∞ (fun z=>h z a b))
    (hhsym:∀ z,h z 1 0=h z 0 1) (hhdet:∀ z,0 < Ay h z)
    (hg:∀ y∈V,∀ i j:Fin 2,g y i j = ∑ a:Fin 2,∑ b:Fin 2,
      Aj (fun u=>Φ u a) i y*Aj (fun u=>Φ u b) j y*h (Φ y) a b)
    {y:Euc 2} (hy:y∈V)
    (hdj:Aj (fun u=>Φ u 0) 0 y*Aj (fun u=>Φ u 1) 1 y -
      Aj (fun u=>Φ u 0) 1 y*Aj (fun u=>Φ u 1) 0 y≠0)
    (l p q:Fin 2) :
    An g l p q y = ∑ c:Fin 2,qb Φ l c y *
      (Aj (Aj (fun u=>Φ u c) q) p y + ∑ a:Fin 2,∑ b:Fin 2,
        Aj (fun u=>Φ u a) p y*Aj (fun u=>Φ u b) q y*An h c a b (Φ y)):=by
  let J:Fin 2→Fin 2→Euc 2→ℝ:=fun a i z=>Aj (fun u=>Φ u a) i z
  let h4:Euc 2→ℝ:=fun z=>J 0 0 z*J 1 1 z-J 0 1 z*J 1 0 z;have h5:h4 y≠0:=hdj
  have hΦ_ca:BM Φ y:=hΦ.contDiffAt (hV.mem_nhds hy)
  have hf:∀ a i,BM (J a i) y:=fun a i =>
    q5 ((BU (𝕜 := ℝ) a).contDiff.contDiffAt.comp _ hΦ_ca) i
  have ha:∀ a i r,Aj (J a i) r y=Aj (J a r) i y:=fun a i r =>
    qe ((BU (𝕜 := ℝ) a).contDiff.contDiffAt.comp _ hΦ_ca) r i
  have hk:(1-(0:Fin 2))=1:=rfl;have hl:(1-(1:Fin 2))=0:=rfl
  have he:Ay h (Φ y)≠0:=(hhdet (Φ y)).ne'
  have hb:Ay g y=h4 y^2*Ay h (Φ y):=by
    simp only[Ay,hg y hy,Fin.sum_univ_two,hhsym (Φ y),h4,J]; ring
  have hc:∀ r t:Fin 2,Az g y r t =
      ∑ c:Fin 2,∑ d:Fin 2,qb Φ r c y*qb Φ t d y*Az h (Φ y) c d:=by
    intro r t
    fin_cases r<;>fin_cases t <;>
      (simp only[Fin.zero_eta,Fin.mk_one,Az,hb,hg y hy,qb,Fin.sum_univ_two,
        Fin.isValue,↓reduceIte,Fin.zero_ne_one,one_ne_zero,hk,hl,hhsym (Φ y)]
       simp only[Ay,hhsym (Φ y),h4,J] at he h5 ⊢;field_simp[h5,he]; ring)
  have hn:∀ r t m:Fin 2,Aj (fun u=>g u r t) m y =
      ∑ a:Fin 2,∑ b:Fin 2,((Aj (J a r) m y*J b t y+J a r y*Aj (J b t) m y)*h (Φ y) a b +
          J a r y*J b t y * ∑ e:Fin 2,J e m y *
            Aj (fun z=>h z a b) e (Φ y)):=by
    intro r t m
    have ho:(fun u=>g u r t)=ᶠ[nhds y] fun u =>
        ∑ a:Fin 2,∑ b:Fin 2,J a r u*J b t u*h (Φ u) a b:=by
      filter_upwards [hV.mem_nhds hy] with u hu using hg u hu r t
    rw[qq ho]
    have dJ:∀ a s,DifferentiableAt ℝ (J a s) y:=fun a s =>
      (hf a s).differentiableAt (by simp)
    have dh:∀ a b,DifferentiableAt ℝ (fun u=>h (Φ u) a b) y:=fun a b =>
      ((hh a b).contDiffAt.comp y hΦ_ca).differentiableAt (by simp)
    rw[qi (f:=fun a u => ∑ b:Fin 2,J a r u*J b t u*h (Φ u) a b)
      (fun a=>DifferentiableAt.fun_sum fun b _=>((dJ a r).mul (dJ b t)).mul (dh a b)) m]
    refine CL rfl fun a _ => ?_
    rw[qi (f:=fun b u=>J a r u*J b t u*h (Φ u) a b) (fun b=>((dJ a r).mul (dJ b t)).mul (dh a b)) m]
    refine CL rfl fun b _ => ?_
    rw[q4 (f:=fun u=>J a r u*J b t u) (g:=fun u=>h (Φ u) a b) ((dJ a r).mul (dJ b t)) (dh a b) m,
      q4 (dJ a r) (dJ b t) m,qo hV hΦ (hh a b) hy m]
  have hp:∀ c a:Fin 2,∑ t:Fin 2,qb Φ t c y*J a t y=if c=a then 1 else 0:=by
    intro c a; by_cases hca:c=a
    · subst hca; simp only[↓reduceIte]; fin_cases c <;>
        (simp only[Fin.zero_eta,Fin.mk_one,qb,Fin.sum_univ_two,Fin.isValue,J]
         rw[div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_one_iff_eq hdj]; ring)
    · simp only[hca,↓reduceIte]; fin_cases c<;>fin_cases a <;>
        first | exact (hca rfl).elim |
          (simp only[Fin.zero_eta,Fin.mk_one,qb,Fin.sum_univ_two,Fin.isValue]
           simp only[h4,J] at h5 ⊢; field_simp[h5]; ring)
  have hj:∀ c a:Fin 2,∑ d:Fin 2,Az h (Φ y) c d*h (Φ y) a d =
      if c=a then 1 else 0:=by
    intro c a; by_cases hca:c=a
    · subst hca; simp only[↓reduceIte]
      fin_cases c
      · simp only[Fin.zero_eta,Az,Fin.sum_univ_two,Fin.isValue,↓reduceIte,Fin.zero_ne_one,hk]
        field_simp[he]; simp only[Ay,hhsym (Φ y)]; ring
      · simp only[Fin.mk_one,Az,Fin.sum_univ_two,Fin.isValue,↓reduceIte,one_ne_zero,hl,hhsym (Φ
        y)]
        field_simp[he]; simp only[Ay,hhsym (Φ y)]; ring
    · simp only[hca,↓reduceIte]
      fin_cases c<;>fin_cases a
      · exact (hca rfl).elim
      · simp only[Fin.zero_eta,Fin.mk_one,Az,Fin.sum_univ_two,Fin.isValue,↓reduceIte,
        Fin.zero_ne_one,hk,hhsym (Φ y)]
        field_simp[he]; ring
      · simp only[Fin.zero_eta,Fin.mk_one,Az,Fin.sum_univ_two,Fin.isValue,↓reduceIte,one_ne_zero,
        hl,hhsym (Φ y)]
        field_simp[he]; ring
      · exact (hca rfl).elim
  have hm:∀ a,Aj (J a 1) 0 y=Aj (J a 0) 1 y:=fun a=>ha a 1 0
  have hi:∀ a,Aj (fun z=>h z 1 0) a (Φ y)=Aj (fun z=>h z 0 1) a (Φ y) :=
    fun a=>by rw[show (fun z=>h z 1 0)=fun z=>h z 0 1 from funext hhsym]
  have hd:An g l p q y =
      (∑ c:Fin 2,∑ d:Fin 2,∑ a:Fin 2,∑ b:Fin 2,qb Φ l c y*Az h (Φ y) c d *
        Aj (J a q) p y*h (Φ y) a b*(∑ t:Fin 2,qb Φ t d y*J b t y)) +
      (1/2:ℝ) * ∑ c:Fin 2,∑ d:Fin 2,∑ a:Fin 2,∑ b:Fin 2,∑ e:Fin 2,qb Φ l c y*Az h (Φ y) c d *
          ((J a q y*J e p y*Aj (fun z=>h z a b) e (Φ y) +
            J a p y*J e q y*Aj (fun z=>h z a b) e (Φ y)) *(∑ t:Fin 2,qb Φ t d y*J b t y) -
            J a p y*J b q y*Aj (fun z=>h z a b) e (Φ y) *
              (∑ t:Fin 2,qb Φ t d y*J e t y)):=by
    fin_cases p<;>fin_cases q <;>
      (simp only[Fin.zero_eta,Fin.mk_one,An,hc,hn,Fin.sum_univ_two,Fin.isValue]
       try simp only[hhsym (Φ y)]
       try simp only[hi]
       try simp only[hm]
       ring)
  rw[hd]
  simp only[hp,An,Fin.sum_univ_two,Fin.isValue,↓reduceIte,
    Fin.zero_ne_one,one_ne_zero,hhsym (Φ y),hi,J]
  have h6:=hj 0 0; have h7:=hj 0 1; have h8:=hj 1 0; have h9:=hj 1 1
  simp only[Fin.sum_univ_two,Fin.isValue,↓reduceIte,Fin.zero_ne_one,one_ne_zero,
    hhsym (Φ y)] at h6 h7 h8 h9
  linear_combination (norm:=ring)
    (qb Φ l 0 y*Aj (J 0 q) p y)*h6+(qb Φ l 0 y*Aj (J 1 q) p y)*h7 +
    (qb Φ l 1 y*Aj (J 0 q) p y)*h8+(qb Φ l 1 y*Aj (J 1 q) p y)*h9
lemma qy {V:Set (Euc 2)} (hV:IsOpen V) {Φ:Euc 2→Euc 2}
    (hΦ:BL Φ V) {h g:Euc 2→Fin 2→Fin 2→ℝ}
    (hh:∀ a b:Fin 2,ContDiff ℝ ∞ (fun z=>h z a b))
    (hhsym:∀ z,h z 1 0=h z 0 1) (hhdet:∀ z,0 < Ay h z)
    (hg:∀ y∈V,∀ i j:Fin 2,g y i j = ∑ a:Fin 2,∑ b:Fin 2,
      Aj (fun u=>Φ u a) i y*Aj (fun u=>Φ u b) j y*h (Φ y) a b)
    {x:Euc 2} (hx:x∈V)
    (hJdet:Aj (fun u=>Φ u 0) 0 x*Aj (fun u=>Φ u 1) 1 x -
      Aj (fun u=>Φ u 0) 1 x*Aj (fun u=>Φ u 1) 0 x≠0)
    (j k:Fin 2) :
    BA g j k x = ∑ b:Fin 2,∑ c:Fin 2,
      Aj (fun u=>Φ u b) j x*Aj (fun u=>Φ u c) k x*BA h b c (Φ x):=by
  let J:Fin 2→Fin 2→Euc 2→ℝ:=fun a i y=>Aj (fun u=>Φ u a) i y
  let h6:Euc 2→ℝ:=fun y=>J 0 0 y*J 1 1 y-J 0 1 y*J 1 0 y
  let K:Fin 2→Fin 2→Euc 2→ℝ:=fun i a y =>
    (match i,a with
      | 0,0=>J 1 1 y
      | 0,1 => -J 0 1 y
      | 1,0 => -J 1 0 y
      | 1,1=>J 0 0 y)/h6 y
  have hc:(∞:ℕ∞ω)≠0:=by simp
  have hΦ_ca:∀ {y},y∈V→BM Φ y:=fun hy=>hΦ.contDiffAt (hV.mem_nhds hy)
  have h4:∀ {y},y∈V → ∀ a i,BM (J a i) y:=fun hy a i =>
    q5 ((BU (𝕜 := ℝ) a).contDiff.contDiffAt.comp _ (hΦ_ca hy)) i
  have h7:BM h6 x :=((h4 hx 0 0).mul (h4 hx 1 1)).sub ((h4 hx 0 1).mul (h4 hx 1 0))
  have hm:∀ᶠ y in nhds x,y∈V∧h6 y≠0 :=
    Filter.inter_mem (hV.mem_nhds hx) (h7.continuousAt.eventually_ne hJdet)
  have hk:∀ {y},y∈V → ∀ a i r,Aj (J a i) r y=Aj (J a r) i y :=
    fun hy a i r=>qe ((BU (𝕜 := ℝ) a).contDiff.contDiffAt.comp _ (hΦ_ca hy)) r i
  have hl:∀ {f:Euc 2→ℝ},ContDiff ℝ ∞ f → ∀ {y},y∈V → ∀ r:Fin 2,
      Aj (fun u=>f (Φ u)) r y = ∑ e:Fin 2,J e r y*Aj f e (Φ y) :=
    fun {_} hf {_} hy r=>qo hV hΦ hf hy r
  let A:Fin 2→Fin 2→Fin 2→Euc 2→ℝ:=fun c p q y =>
    Aj (J c q) p y + ∑ a:Fin 2,∑ b:Fin 2,J a p y*J b q y*An h c a b (Φ y)
  have h8:∀ {y},y∈V→h6 y≠0 → ∀ l p q:Fin 2,An g l p q y = ∑ c:Fin 2,K l c y*A c p q y :=
    fun hy hdj l p q=>qw hV hΦ hh hhsym hhdet hg hy hdj l p q
  have h5:∀ c a b,ContDiff ℝ ∞ (An h c a b) :=fun c a b=>qv hh hhdet c a b
  have hi:∀ l c,DifferentiableAt ℝ (K l c) x:=fun l c=>by
    fin_cases l<;>fin_cases c <;>
      exact (ContDiffAt.div (by first | exact h4 hx _ _ | exact (h4 hx _ _).neg)
        h7 hJdet).differentiableAt (by simp)
  have hj:∀ c p q,DifferentiableAt ℝ (A c p q) x:=fun c p q =>
    ((q5 (h4 hx c q) p).add (ContDiffAt.sum fun a _=>ContDiffAt.sum fun b _ =>
      (((h4 hx a p).mul (h4 hx b q)).mul
        ((h5 c a b).contDiffAt.comp x (hΦ_ca hx))))).differentiableAt (by simp)
  have hD:∀ l c r:Fin 2,Aj (K l c) r x =
      -∑ m:Fin 2,∑ e:Fin 2,K l e x*Aj (J e m) r x*K m c x:=by
    intro l c r
    have dJ:∀ a s,DifferentiableAt ℝ (J a s) x:=fun a s =>
      (h4 hx a s).differentiableAt (by simp)
    have hd:DifferentiableAt ℝ h6 x:=h7.differentiableAt (by simp)
    have h9:Aj h6 r x=Aj (J 0 0) r x*J 1 1 x+J 0 0 x*Aj (J 1 1) r x -
        (Aj (J 0 1) r x*J 1 0 x+J 0 1 x*Aj (J 1 0) r x):=by
      rw[qx (f:=fun y=>J 0 0 y*J 1 1 y) (g:=fun y=>J 0 1 y*J 1 0 y)
          ((dJ 0 0).mul (dJ 1 1)) ((dJ 0 1).mul (dJ 1 0)) r,
        q4 (dJ 0 0) (dJ 1 1) r,q4 (dJ 0 1) (dJ 1 0) r]
    have hs:∀ a s,Aj (fun y => -J a s y) r x = -Aj (J a s) r x:=fun a s =>
      congrArg (fun L=>L (BT r 1)) (dJ a s).hasFDerivAt.neg.fderiv
    fin_cases l<;>fin_cases c
    · simp only[K,Fin.sum_univ_two,Fin.isValue]
      rw[q2 (dJ 1 1) hd hJdet r,h9]; field_simp[hJdet]; simp only[h6]; ring
    · simp only[K,Fin.sum_univ_two,Fin.isValue]
      rw[q2 (f:=fun y => -J 0 1 y) (dJ 0 1).neg hd hJdet r,hs 0 1,h9]
      field_simp[hJdet]; simp only[h6]; ring
    · simp only[K,Fin.sum_univ_two,Fin.isValue]
      rw[q2 (f:=fun y => -J 1 0 y) (dJ 1 0).neg hd hJdet r,hs 1 0,h9]
      field_simp[hJdet]; simp only[h6]; ring
    · simp only[K,Fin.sum_univ_two,Fin.isValue]
      rw[q2 (dJ 0 0) hd hJdet r,h9]; field_simp[hJdet]; simp only[h6]; ring
  have hE:∀ c p q r:Fin 2,Aj (A c p q) r x =
      Aj (Aj (J c q) p) r x + ∑ a:Fin 2,∑ b:Fin 2,
        ((Aj (J a p) r x*J b q x+J a p x*Aj (J b q) r x) *
            An h c a b (Φ x) +
          J a p x*J b q x * ∑ e:Fin 2,J e r x *
            Aj (An h c a b) e (Φ x)):=by
    intro c p q r
    have dJ:∀ a s,DifferentiableAt ℝ (J a s) x:=fun a s =>
      (h4 hx a s).differentiableAt hc
    have dc:∀ a b,DifferentiableAt ℝ (fun y=>An h c a b (Φ y)) x:=fun a b =>
      ((h5 c a b).differentiable hc (Φ x)).comp x ((hΦ_ca hx).differentiableAt hc)
    rw[qg (f:=Aj (J c q) p)
      (g:=fun y => ∑ a:Fin 2,∑ b:Fin 2,J a p y*J b q y*An h c a b (Φ y))
      ((q5 (h4 hx c q) p).differentiableAt hc)
      (DifferentiableAt.fun_sum fun a _=>DifferentiableAt.fun_sum fun b _ =>
        ((dJ a p).mul (dJ b q)).mul (dc a b)) r]
    congr 1
    rw[qi (f:=fun a y => ∑ b:Fin 2,J a p y*J b q y*An h c a b (Φ y))
      (fun a=>DifferentiableAt.fun_sum fun b _=>((dJ a p).mul (dJ b q)).mul (dc a b)) r]
    refine CL rfl fun a _ => ?_
    rw[qi (f:=fun b y=>J a p y*J b q y*An h c a b (Φ y))
      (fun b=>((dJ a p).mul (dJ b q)).mul (dc a b)) r]
    refine CL rfl fun b _ => ?_
    rw[q4 (f:=fun y=>J a p y*J b q y) (g:=fun y=>An h c a b (Φ y))
      ((dJ a p).mul (dJ b q)) (dc a b) r,
      q4 (dJ a p) (dJ b q) r,hl (h5 c a b) hx r]
  have hF:∀ l p q r:Fin 2,Aj (An g l p q) r x =
      ∑ c:Fin 2,(Aj (K l c) r x*A c p q x+K l c x*Aj (A c p q) r x):=by
    intro l p q r
    have hG:An g l p q=ᶠ[nhds x] fun y => ∑ c:Fin 2,K l c y*A c p q y:=by
      filter_upwards [hm] with y ⟨hy,hdj⟩ using h8 hy hdj l p q
    rw[qq hG,qi (f:=fun c y=>K l c y*A c p q y) (fun c=>(hi l c).mul (hj c p q)) r]
    exact CL rfl fun c _=>q4 (hi l c) (hj c p q) r
  have he:h6 x≠0:=hJdet
  have ha:∀ c a:Fin 2,∑ m:Fin 2,K m c x*J a m x=if c=a then 1 else 0:=by
    intro c a; by_cases hca:c=a
    · subst hca; simp only[↓reduceIte]; fin_cases c <;>
        (simp only[Fin.zero_eta,Fin.mk_one,K,Fin.sum_univ_two,Fin.isValue]; field_simp[he];
          simp only[h6]; ring)
    · simp only[hca,↓reduceIte]; fin_cases c<;>fin_cases a <;>
        first
          | exact (hca rfl).elim
          | (simp only[Fin.zero_eta,Fin.mk_one,K,Fin.sum_univ_two,Fin.isValue]
             field_simp[he]; ring)
  have hq:∀ m r:Fin 2,∑ e:Fin 2,J e m x*K r e x=if m=r then 1 else 0:=by
    intro m r; by_cases hca:m=r
    · subst hca; simp only[↓reduceIte]; fin_cases m <;>
        (simp only[Fin.zero_eta,Fin.mk_one,K,Fin.sum_univ_two,Fin.isValue]; field_simp[he];
          simp only[h6]; ring)
    · simp only[hca,↓reduceIte]; fin_cases m<;>fin_cases r <;>
        first
          | exact (hca rfl).elim
          | (simp only[Fin.zero_eta,Fin.mk_one,K,Fin.sum_univ_two,Fin.isValue]
             field_simp[he]; ring)
  have hb:∀ i:Fin 2,Aq g i i j k x =
      ∑ d:Fin 2,∑ e:Fin 2,∑ b:Fin 2,∑ c:Fin 2,
        K i d x*J e i x*J b j x*J c k x*Aq h d e b c (Φ x):=by
    intro i
    have hn:∀ c,Aj (Aj (J c k) j) i x=Aj (Aj (J c k) i) j x :=
      fun c=>qe (h4 hx c k) i j
    have ho:∀ a,Aj (J a j) i x=Aj (J a i) j x:=fun a=>hk hx a j i
    have hp:Aq g i i j k x =
        (∑ d:Fin 2,∑ e:Fin 2,∑ b:Fin 2,∑ c:Fin 2,
          K i d x*J e i x*J b j x*J c k x*Aq h d e b c (Φ x)) +
        ∑ d:Fin 2,∑ c:Fin 2,∑ a:Fin 2,∑ b:Fin 2,∑ m:Fin 2,
          K i d x*Aj (J a m) i x*J b j x*J c k x*An h d a b (Φ x) *
            ((if m=0 then (if c=0 then 1 else 0) else 0) +
             (if m=1 then (if c=1 then 1 else 0) else 0) -
             (if m=0 then (K 0 c x*J 0 0 x+K 0 c x*0) else 0)*0)*0:=by
      simp only[Aq,hF,h8 hx hJdet,hD,hE,A,hn,ho]
      have ht:=ha 0 0; have hu:=ha 0 1; have hv:=ha 1 0; have hw:=ha 1 1
      simp only[Fin.sum_univ_two,Fin.isValue,↓reduceIte,Fin.zero_ne_one,one_ne_zero]
        at ht hu hv hw ⊢
      have hz:K 0 0 x*J 0 0 x+K 1 0 x*J 0 1 x=1:=ht;have hA:K 0 0 x*J 1 0 x+K 1 0 x*J 1 1 x=0:=hu
      have hB:K 0 1 x*J 0 0 x+K 1 1 x*J 0 1 x=0:=hv;have hC:K 0 1 x*J 1 0 x+K 1 1 x*J 1 1 x=1:=hw
      set C:=fun d a b=>An h d a b (Φ x);set dC:=fun d a b e=>Aj (An h d a b) e (Φ x)
      set dJ:=fun a s r=>Aj (J a s) r x
      linear_combination (norm:=ring)
        ((K i 0 x*(J 0 i x*C 0 0 0+J 1 i x*C 0 1 0) +K i 1 x*(J 0 i x*C 1 0 0+J 1 i x*C 1 1 0)) *
          (J 0 j x*J 0 k x*C 0 0 0+J 0 j x*J 1 k x*C 0 0 1 +
           J 1 j x*J 0 k x*C 0 1 0+J 1 j x*J 1 k x*C 0 1 1) -
         (K i 0 x*(J 0 j x*C 0 0 0+J 1 j x*C 0 1 0) +K i 1 x*(J 0 j x*C 1 0 0+J 1 j x*C 1 1 0)) *
          (J 0 i x*J 0 k x*C 0 0 0+J 0 i x*J 1 k x*C 0 0 1 +
           J 1 i x*J 0 k x*C 0 1 0+J 1 i x*J 1 k x*C 0 1 1))*hz +
        ((K i 0 x*(J 0 i x*C 0 0 1+J 1 i x*C 0 1 1) +K i 1 x*(J 0 i x*C 1 0 1+J 1 i x*C 1 1 1)) *
          (J 0 j x*J 0 k x*C 0 0 0+J 0 j x*J 1 k x*C 0 0 1 +
           J 1 j x*J 0 k x*C 0 1 0+J 1 j x*J 1 k x*C 0 1 1) -
         (K i 0 x*(J 0 j x*C 0 0 1+J 1 j x*C 0 1 1) +K i 1 x*(J 0 j x*C 1 0 1+J 1 j x*C 1 1 1)) *
          (J 0 i x*J 0 k x*C 0 0 0+J 0 i x*J 1 k x*C 0 0 1 +
           J 1 i x*J 0 k x*C 0 1 0+J 1 i x*J 1 k x*C 0 1 1))*hA +
        ((K i 0 x*(J 0 i x*C 0 0 0+J 1 i x*C 0 1 0) +K i 1 x*(J 0 i x*C 1 0 0+J 1 i x*C 1 1 0)) *
          (J 0 j x*J 0 k x*C 1 0 0+J 0 j x*J 1 k x*C 1 0 1 +
           J 1 j x*J 0 k x*C 1 1 0+J 1 j x*J 1 k x*C 1 1 1) -
         (K i 0 x*(J 0 j x*C 0 0 0+J 1 j x*C 0 1 0) +K i 1 x*(J 0 j x*C 1 0 0+J 1 j x*C 1 1 0)) *
          (J 0 i x*J 0 k x*C 1 0 0+J 0 i x*J 1 k x*C 1 0 1 +
           J 1 i x*J 0 k x*C 1 1 0+J 1 i x*J 1 k x*C 1 1 1))*hB +
        ((K i 0 x*(J 0 i x*C 0 0 1+J 1 i x*C 0 1 1) +K i 1 x*(J 0 i x*C 1 0 1+J 1 i x*C 1 1 1)) *
          (J 0 j x*J 0 k x*C 1 0 0+J 0 j x*J 1 k x*C 1 0 1 +
           J 1 j x*J 0 k x*C 1 1 0+J 1 j x*J 1 k x*C 1 1 1) -
         (K i 0 x*(J 0 j x*C 0 0 1+J 1 j x*C 0 1 1) +K i 1 x*(J 0 j x*C 1 0 1+J 1 j x*C 1 1 1)) *
          (J 0 i x*J 0 k x*C 1 0 0+J 0 i x*J 1 k x*C 1 0 1 +
           J 1 i x*J 0 k x*C 1 1 0+J 1 i x*J 1 k x*C 1 1 1))*hC +
        ((K i 0 x*(J 0 i x*C 0 0 0+J 1 i x*C 0 1 0) +
          K i 1 x*(J 0 i x*C 1 0 0+J 1 i x*C 1 1 0))*dJ 0 k j -
         (K i 0 x*(J 0 j x*C 0 0 0+J 1 j x*C 0 1 0) +
          K i 1 x*(J 0 j x*C 1 0 0+J 1 j x*C 1 1 0))*dJ 0 k i)*hz +
        ((K i 0 x*(J 0 i x*C 0 0 1+J 1 i x*C 0 1 1) +
          K i 1 x*(J 0 i x*C 1 0 1+J 1 i x*C 1 1 1))*dJ 0 k j -
         (K i 0 x*(J 0 j x*C 0 0 1+J 1 j x*C 0 1 1) +
          K i 1 x*(J 0 j x*C 1 0 1+J 1 j x*C 1 1 1))*dJ 0 k i)*hA +
        ((K i 0 x*(J 0 i x*C 0 0 0+J 1 i x*C 0 1 0) +
          K i 1 x*(J 0 i x*C 1 0 0+J 1 i x*C 1 1 0))*dJ 1 k j -
         (K i 0 x*(J 0 j x*C 0 0 0+J 1 j x*C 0 1 0) +
          K i 1 x*(J 0 j x*C 1 0 0+J 1 j x*C 1 1 0))*dJ 1 k i)*hB +
        ((K i 0 x*(J 0 i x*C 0 0 1+J 1 i x*C 0 1 1) +
          K i 1 x*(J 0 i x*C 1 0 1+J 1 i x*C 1 1 1))*dJ 1 k j -
         (K i 0 x*(J 0 j x*C 0 0 1+J 1 j x*C 0 1 1) +
          K i 1 x*(J 0 j x*C 1 0 1+J 1 j x*C 1 1 1))*dJ 1 k i)*hC
    simpa only [mul_zero,Finset.sum_const_zero,add_zero] using hp
  have _:=hq;simp only[BA,hb]
  have hr:(∑ i:Fin 2,∑ d:Fin 2,∑ e:Fin 2,∑ b:Fin 2,∑ c:Fin 2,
      K i d x*J e i x*J b j x*J c k x*Aq h d e b c (Φ x)) =
    ∑ b:Fin 2,∑ c:Fin 2,J b j x*J c k x *
      ∑ d:Fin 2,∑ e:Fin 2,(∑ i:Fin 2,K i d x*J e i x)*Aq h d e b c (Φ x):=by
    simp only[Fin.sum_univ_two]; ring
  rw[hr];simp only[ha,Fin.sum_univ_two,Fin.isValue,↓reduceIte,Fin.zero_ne_one,one_ne_zero]; ring
def stereoChart (s:ℝ):Euc 2→Ai :=
 fun x=>if hs:s^2=1 then ⟨Af s x,AN hs x⟩
  else ⟨Af 1 x,AN (one_pow 2) x⟩
lemma q0 {s:ℝ} (hs:s^2=1) (x:Euc 2) :
  (stereoChart s x).1=Af s x:=by simp only[stereoChart,hs,↓reduceDIte]
def invStereo (s:ℝ) (u:Euc 3):Euc 2 :=(WithLp.equiv 2 (Fin 2→ℝ)).symm ![u 0/(1-s*u 2),u 1/(1-s*u 2)]
lemma q3 {s:ℝ} (hs:s^2=1) (x:Euc 2) :
  invStereo s (Af s x)=x:=by
 have hD:1+(x 0^2+x 1^2)≠0:=by positivity
 have h0:Af s x 0=2*x 0/(1+(x 0^2+x 1^2)):=rfl
 have h1:Af s x 1=2*x 1/(1+(x 0^2+x 1^2)):=rfl
 have h2:Af s x 2=s*(x 0^2+x 1^2-1)/(1+(x 0^2+x 1^2)):=rfl
 have h4:1-s*Af s x 2=2/(1+(x 0^2+x 1^2)):=by
  rw[h2]; field_simp[hD]; linear_combination (1-x 0^2-x 1^2)*hs
 ext i; fin_cases i
 · change Af s x 0/(1-s*Af s x 2)=x 0; rw[h4,h0]; field_simp[hD]
 · change Af s x 1/(1-s*Af s x 2)=x 1; rw[h4,h1]; field_simp[hD]
lemma qm (p:Ai):p.1 0^2+p.1 1^2+p.1 2^2=1:=by
 have h1:‖p.1‖=1:=mem_sphere_zero_iff_norm.mp p.2;have h:‖p.1‖^2=1:=by rw[h1,one_pow]
 rw[norm_sq_eq] at h;simpa [Fin.sum_univ_three,sq_abs] using h
lemma qa {s:ℝ} (hs:s^2=1) {p:Ai} (hp:p.1 2≠s) :
  1-s*p.1 2≠0:=by
 intro h0;apply hp
 rcases sq_eq_one_iff.mp hs with rfl | rfl<;>linarith
lemma ql {s:ℝ} (hs:s^2=1) (p:Ai) (hp:p.1 2≠s) :
  Af s (invStereo s p.1)=p.1:=by
 have h4:1-s*p.1 2≠0:=qa hs hp;have h5:=qm p;have i0:invStereo s p.1 0=p.1 0/(1-s*p.1 2):=rfl
 have i1:invStereo s p.1 1=p.1 1/(1-s*p.1 2):=rfl
 have hD:1+(invStereo s p.1 0^2+invStereo s p.1 1^2)=2/(1-s*p.1 2):=by
  rw[i0,i1]; field_simp[h4];linear_combination h5+p.1 2^2*hs
 have hr:invStereo s p.1 0^2+invStereo s p.1 1^2-1 =
   2*s*p.1 2/(1-s*p.1 2):=by
  rw[i0,i1]; field_simp[h4];linear_combination h5+p.1 2^2*hs
 ext m; fin_cases m
 · change 2*invStereo s p.1 0/(1+(invStereo s p.1 0^2+invStereo s p.1 1^2))=p.1 0
   rw[hD,i0]; field_simp[h4]
 · change 2*invStereo s p.1 1/(1+(invStereo s p.1 0^2+invStereo s p.1 1^2))=p.1 1
   rw[hD,i1]; field_simp[h4]
 · change s*(invStereo s p.1 0^2+invStereo s p.1 1^2-1) /
    (1+(invStereo s p.1 0^2+invStereo s p.1 1^2))=p.1 2
   rw[hD,hr]; field_simp[h4]; linear_combination p.1 2*hs
lemma q8 (s:ℝ) {u:Euc 3} (hu:1-s*u 2≠0) :
  BM (invStereo s) u:=by
 have h4:BM (fun v:Euc 3=>1-s*v 2) u :=
  contDiffAt_const.sub (contDiffAt_const.mul (BU (𝕜 := ℝ) (2:Fin 3)).contDiff.contDiffAt)
 refine(equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u (contDiffAt_pi.mpr fun i => ?_)
 fin_cases i
 · exact (BU (𝕜 := ℝ) (0:Fin 3)).contDiff.contDiffAt.div h4 hu
 · exact (BU (𝕜 := ℝ) (1:Fin 3)).contDiff.contDiffAt.div h4 hu
lemma qr:Fact (Module.finrank ℝ (Euc 3)=2+1):=⟨by simp⟩
lemma q6 {s:ℝ} (hs:s^2=1) :
  ContMDiff (𝓡 2) (𝓡 2) ∞ (stereoChart s):=by
 have:=qr
 have heq:stereoChart s=fun x=>⟨Af s x,AN hs x⟩:=by
  ext x m; simp[stereoChart,hs]
 rw[heq]
 exact ContMDiff.codRestrict_sphere (n:=2) (AS s).contMDiff (AN hs)
lemma q7:ContMDiff (𝓡 2) (𝓡 3) ∞ (Bl:Ai→Euc 3):=by
 have:=qr; exact contMDiff_coe_sphere
lemma qk (p:Ai) :
  Injective (mfderiv (𝓡 2) (𝓡 3) (Bl:Ai→Euc 3) p):=by
 let s:ℝ:=if p.1 2=1 then -1 else 1
 have hs:s^2=1:=by by_cases h:p.1 2=1<;>simp[s,h]
 have hp:p.1 2≠s:=by
  by_cases h:p.1 2=1
  · simp only[s,h,↓reduceIte]; norm_num
  · simp only[s,h,↓reduceIte]; exact h
 have h5:1-s*p.1 2≠0:=qa hs hp;let G:Euc 3→Ai:=stereoChart s∘invStereo s
 have hG:MDifferentiableAt (𝓡 3) (𝓡 2) G p.1 :=
  ((q6 hs).mdifferentiableAt (by simp)).comp p.1
   ((q8 s h5).contMDiffAt.mdifferentiableAt (by simp))
 have h4:=CE p hG (q7.mdifferentiableAt (by simp))
 have h6:G∘(Bl:Ai→Euc 3)=ᶠ[nhds p] id:=by
  have h7:IsOpen {q:Ai | q.1 2≠s} :=
   isOpen_ne.preimage (((BU (𝕜 := ℝ) (2:Fin 3)).continuous).comp continuous_subtype_val)
  filter_upwards [h7.mem_nhds hp] with q hq
  exact Subtype.ext ((q0 hs _).trans (ql hs q hq))
 rw[h6.mfderiv_eq,mfderiv_id] at h4;intro v₁ v₂ hv
 have h1:v₁=mfderiv (𝓡 3) (𝓡 2) G p.1 (mfderiv (𝓡 2) (𝓡 3) Bl p v₁) :=
  congrArg (fun L=>L v₁) h4
 have h2:v₂=mfderiv (𝓡 3) (𝓡 2) G p.1 (mfderiv (𝓡 2) (𝓡 3) Bl p v₂) :=
  congrArg (fun L=>L v₂) h4
 rw[h1,h2,hv]
lemma q1 {w:Euc 3→ℝ} {U:Set (Euc 2)} {ψ:Euc 2→Ai}
  (hψ:BG U ψ) {x:Euc 2} (hx:x∈U) (i j:Fin 2) :
  BJ (Ae w) ψ x i j=exp (w (ψ x).1) *
   @inner ℝ (Euc 3) _ (fderiv ℝ (Bl∘ψ) x (BT i 1))
    (fderiv ℝ (Bl∘ψ) x (BT j 1)):=by
 have h4:MDifferentiableAt (𝓡 2) (𝓡 2) ψ x :=
  ((hψ.2.1.contMDiffAt (hψ.1.mem_nhds hx)).mdifferentiableAt (by simp))
 have hc:∀ k:Fin 2,mfderiv (𝓡 2) (𝓡 3) (Bl:Ai→Euc 3) (ψ x)
   (BK ψ x k)=fderiv ℝ (Bl∘ψ) x (BT k 1):=fun k=>by
  have h1:=CE x (q7.mdifferentiableAt (by simp)) h4
  rw[mfderiv_eq_fderiv] at h1;exact (congrArg (fun L=>L (BT k 1)) h1).symm
 change exp (w (ψ x).1) * @inner ℝ (Euc 3) _
  (mfderiv (𝓡 2) (𝓡 3) Bl (ψ x) (BK ψ x i))
  (mfderiv (𝓡 2) (𝓡 3) Bl (ψ x) (BK ψ x j))=_
 rw[hc i,hc j]
lemma qh {U:Set (Euc 2)} {ψ:Euc 2→Ai} (hψ:BG U ψ) :
  BL (Bl∘ψ) U :=
 contMDiffOn_iff_contDiffOn.mp (q7.comp_contMDiffOn hψ.2.1)
lemma qd {w:Euc 3→ℝ} (hw:ContDiff ℝ ∞ w) :
  BF (Ae w):=by
 refine⟨fun p v₁ v₂ => ?_,fun p v hv => ?_,fun U ψ hψ i j => ?_⟩
 · change exp (w p.1) * @inner ℝ (Euc 3) _ _ _=exp (w p.1) * @inner ℝ (Euc 3) _ _ _
   rw[real_inner_comm]
 · change 0 < exp (w p.1) * @inner ℝ (Euc 3) _
    (mfderiv (𝓡 2) (𝓡 3) (Bl:Ai→Euc 3) p v)
    (mfderiv (𝓡 2) (𝓡 3) (Bl:Ai→Euc 3) p v)
   have h5:mfderiv (𝓡 2) (𝓡 3) (Bl:Ai→Euc 3) p v≠0:=fun h0 =>
    hv (qk p (h0.trans (map_zero _).symm))
   exact mul_pos (exp_pos _) (real_inner_self_pos.mpr h5)
 · have hF:=qh hψ
   have h4:∀ k:Fin 2,BL
     (fun x=>fderiv ℝ (Bl∘ψ) x (BT k 1)) U:=fun k x hx =>
    ((BV (Euc 3) (BT k (1:ℝ))).contDiff.contDiffAt.comp x
     ((hF.contDiffAt (hψ.1.mem_nhds hx)).fderiv_right (m:=∞) (by simp))).contDiffWithinAt
   exact (((hw.comp_contDiffOn hF).exp).mul ((h4 i).inner ℝ (h4 j))).congr fun x hx=>q1 hψ hx i j
lemma q9 {s:ℝ} (hs:s^2=1) :
  BG univ (stereoChart s):=by
 refine⟨isOpen_univ,(q6 hs).contMDiffOn,fun x₁ _ x₂ _ h => ?_,fun x _ => ?_⟩
 · have hv:Af s x₁=Af s x₂:=by
    have h5:(stereoChart s x₁).1=(stereoChart s x₂).1:=congrArg Bl h
    rwa[q0 hs x₁,q0 hs x₂] at h5
   rw[← q3 hs x₁,hv,q3 hs x₂]
 · have hp:(stereoChart s x).1 2≠s:=by
    rw[q0 hs];change s*(x 0^2+x 1^2-1)/(1+(x 0^2+x 1^2))≠s;have hD:1+(x 0^2+x 1^2)≠0:=by positivity
    intro heq;have h':s*(x 0^2+x 1^2-1)=s*(1+(x 0^2+x 1^2)) :=(div_eq_iff hD).mp heq
    rcases sq_eq_one_iff.mp hs with rfl | rfl<;>linarith
   have h4:MDifferentiableAt (𝓡 2) (𝓡 2) (invStereo s∘Bl) (stereoChart s x) :=
    ((q8 s (qa hs hp)).contMDiffAt.mdifferentiableAt
     (by simp)).comp _ (q7.mdifferentiableAt (by simp))
   have hc:=CE x h4 ((q6 hs).mdifferentiableAt (by simp))
   have h6:(invStereo s∘Bl)∘stereoChart s=id :=
    funext fun y=>by
     change invStereo s (stereoChart s y).1=y;rw[q0 hs,q3 hs]
   rw[h6,mfderiv_id] at hc;intro v₁ v₂ hv
   have h1:v₁=mfderiv (𝓡 2) (𝓡 2) (invStereo s∘Bl) (stereoChart s x)
     (mfderiv (𝓡 2) (𝓡 2) (stereoChart s) x v₁):=congrArg (fun L=>L v₁) hc
   have h2:v₂=mfderiv (𝓡 2) (𝓡 2) (invStereo s∘Bl) (stereoChart s x)
     (mfderiv (𝓡 2) (𝓡 2) (stereoChart s) x v₂):=congrArg (fun L=>L v₂) hc
   rw[h1,h2,hv]
lemma qn {s:ℝ} (hs:s^2=1) (w:Euc 3→ℝ) (x:Euc 2) (i j:Fin 2) :
  BJ (Ae w) (stereoChart s) x i j =
   exp (w (Af s x))*(4/(1+(x 0^2+x 1^2))^2) *
    (if i=j then 1 else 0):=by
 rw[q1 (q9 hs) (mem_univ x) i j];have h4:(Bl∘stereoChart s)=Af s:=funext (q0 hs)
 rw[h4,q0 hs,mul_assoc];congr 1
 rw[inner_eq_star_dotProduct]
 have h5:∀ k:Fin 2,∀ m:Fin 3,(fderiv ℝ (Af s) x (BT k 1)) m =
    Aj (fun y=>Af s y m) k x:=fun k m =>
  (congrArg (fun L=>L (BT k 1))
   (((BU (𝕜 := ℝ) m).hasFDerivAt.comp x
    ((AS s).differentiable (by simp) x).hasFDerivAt).fderiv)).symm
 have hD:1+(x 0^2+x 1^2)≠0:=by positivity
 simp only[dotProduct,Fin.sum_univ_three,star_trivial,h5,qs]
 by_cases hij:i=j
 · subst hij; simp only[↓reduceIte]
   rcases sq_eq_one_iff.mp hs with rfl | rfl<;>fin_cases i <;> (field_simp[hD]; ring)
 · simp only[hij,↓reduceIte]
   rcases sq_eq_one_iff.mp hs with rfl | rfl<;>fin_cases i<;>fin_cases j <;>
    first | exact (hij rfl).elim | (field_simp[hD]; ring)
lemma qj (x:Euc 2) :
  let L:Euc 2→ℝ:=fun y=>log (4/(1+(y 0^2+y 1^2))^2)
  Aj (Aj L 0) 0 x+Aj (Aj L 1) 1 x =
   -8/(1+(x 0^2+x 1^2))^2:=by
 intro L
 have h5:∀ (i:Fin 2) (y:Euc 2),Aj L i y =
   -4*y i/(1+(y 0^2+y 1^2)):=fun i y=>by
  have hD:0<1+(y 0^2+y 1^2):=by positivity
  have h7:=(hasFDerivAt_const (1:ℝ) y).add
   (((BU (𝕜 := ℝ) (0:Fin 2)).hasFDerivAt.pow 2).add ((BU (𝕜 := ℝ) (1:Fin 2)).hasFDerivAt.pow 2))
  have heq:L=fun z=>log 4-2*log (1+(z 0^2+z 1^2)):=by
   ext z; have hz:0<1+(z 0^2+z 1^2):=by positivity
   simp only[L]; rw[log_div (by norm_num) (CJ 2 hz.ne'),Real.log_pow]
   push_cast; ring
  rw[heq];have hd:=(hasFDerivAt_const (log 4) y).sub ((h7.log hD.ne').const_mul 2)
  have ha:=congrArg (fun L'=>L' (BT i 1)) hd.fderiv
  refine ha.trans ?_
  fin_cases i<;>(simp[Fin.zero_eta,Fin.mk_one]; field_simp[hD.ne']; ring)
 have hD:1+(x 0^2+x 1^2)≠0:=by positivity
 have d0:DifferentiableAt ℝ (fun y:Euc 2=>y 0) x :=(BU (𝕜 := ℝ) (0:Fin 2)).differentiableAt
 have d1:DifferentiableAt ℝ (fun y:Euc 2=>y 1) x :=(BU (𝕜 := ℝ) (1:Fin 2)).differentiableAt
 have dD:DifferentiableAt ℝ (fun y:Euc 2=>1+(y 0^2+y 1^2)) x :=
  (differentiableAt_const 1).add ((d0.pow 2).add (d1.pow 2))
 have h6:∀ i:Fin 2,Aj (fun y:Euc 2=>1+(y 0^2+y 1^2)) i x=2*x i:=by
  intro i
  have hd:=(hasFDerivAt_const (1:ℝ) x).add
   (((BU (𝕜 := ℝ) (0:Fin 2)).hasFDerivAt.pow 2).add ((BU (𝕜 := ℝ) (1:Fin 2)).hasFDerivAt.pow 2))
  have ha:Aj (fun y:Euc 2=>1+(y 0^2+y 1^2)) i x=_ :=congrArg (fun L'=>L' (BT i 1)) hd.fderiv
  rw[ha]; fin_cases i<;>simp
 have h8:Aj (fun y:Euc 2 => -4*y 0) 0 x = -4:=by
  simpa [Aj] using congrArg (fun L'=>L' (BT 0 1))
   (((BU (𝕜 := ℝ) (0:Fin 2)).hasFDerivAt (x:=x)).const_mul (-4)).fderiv
 have h4:Aj (fun y:Euc 2 => -4*y 1) 1 x = -4:=by
  simpa [Aj] using congrArg (fun L'=>L' (BT 1 1))
   (((BU (𝕜 := ℝ) (1:Fin 2)).hasFDerivAt (x:=x)).const_mul (-4)).fderiv
 have e0:=q2 (f:=fun y => -4*y 0) (g:=fun y=>1+(y 0^2+y 1^2)) (d0.const_mul (-4)) dD hD 0
 have e1:=q2 (f:=fun y => -4*y 1) (g:=fun y=>1+(y 0^2+y 1^2)) (d1.const_mul (-4)) dD hD 1
 rw[show Aj L 0=_ from funext (h5 0),show Aj L 1=_ from funext (h5 1),e0,e1,h8,h4,h6 0,h6 1]
 field_simp[hD]; ring
lemma qf {s:ℝ} (hs:s^2=1) {w:Euc 3→ℝ} {U:Set (Euc 2)} {ψ:Euc 2→Ai} (hψ:BG U ψ) :
  let V:Set (Euc 2):={y∈U | (ψ y).1 2≠s};let Φ:Euc 2→Euc 2:=fun y=>invStereo s (ψ y).1
  IsOpen V∧BL Φ V∧InjOn Φ V ∧
  (∀ y∈V,ψ y=stereoChart s (Φ y)) ∧
  (∀ y∈V,∀ i j:Fin 2,BJ (Ae w) ψ y i j =
   ∑ a:Fin 2,∑ b:Fin 2,Aj (fun u=>Φ u a) i y*Aj (fun u=>Φ u b) j y *
     BJ (Ae w) (stereoChart s) (Φ y) a b) ∧
  (∀ y∈V,(fderiv ℝ Φ y).det =
   Aj (fun u=>Φ u 0) 0 y*Aj (fun u=>Φ u 1) 1 y -
    Aj (fun u=>Φ u 0) 1 y*Aj (fun u=>Φ u 1) 0 y) ∧
  (∀ y∈V,(fderiv ℝ Φ y).det≠0) ∧
  (∀ y∈V,√(Ay (BJ (Ae w) ψ) y) =
   |(fderiv ℝ Φ y).det| * (exp (w (Af s (Φ y))) *
    (4/(1+(Φ y 0^2+Φ y 1^2))^2))):=by
 intro V Φ;have hF:=qh hψ
 have hV:IsOpen V:=by
  have h8:ContinuousOn (fun y=>(ψ y).1 2) U :=
   (BU (𝕜 := ℝ) (2:Fin 3)).continuous.comp_continuousOn hF.continuousOn
  exact h8.isOpen_inter_preimage hψ.1 isOpen_ne
 have hΦ:BL Φ V:=fun y hy =>
  (ContDiffAt.comp (g:=invStereo s) (f:=Bl∘ψ) y (q8 s (qa hs hy.2))
   (hF.contDiffAt (hψ.1.mem_nhds hy.1))).contDiffWithinAt
 have hψ_eq:∀ y∈V,ψ y=stereoChart s (Φ y):=fun y hy =>
  Subtype.ext ((ql hs (ψ y) hy.2).symm.trans (q0 hs _).symm)
 have hΦ_inj:InjOn Φ V:=fun y₁ hy₁ y₂ hy₂ h =>
  hψ.2.2.1 hy₁.1 hy₂.1 (by rw[hψ_eq y₁ hy₁,hψ_eq y₂ hy₂,h])
 have h9:∀ y∈V,∀ i j:Fin 2,BJ (Ae w) ψ y i j =
   ∑ a:Fin 2,∑ b:Fin 2,Aj (fun u=>Φ u a) i y*Aj (fun u=>Φ u b) j y *
     BJ (Ae w) (stereoChart s) (Φ y) a b:=by
  intro y hy i j;have hΦd:BM Φ y:=hΦ.contDiffAt (hV.mem_nhds hy)
  have he:(Bl∘ψ)=ᶠ[nhds y] Af s∘Φ:=by
   filter_upwards [hV.mem_nhds hy] with z hz
   exact (congrArg Bl (hψ_eq z hz)).trans (q0 hs (Φ z))
  have hg:∀ k:Fin 2,fderiv ℝ (Bl∘ψ) y (BT k 1) =
    ∑ a:Fin 2,Aj (fun u=>Φ u a) k y •
     fderiv ℝ (Af s) (Φ y) (BT a 1):=fun k=>by
   have hc:=(((AS s).differentiable (by simp) (Φ y)).hasFDerivAt.comp y
    (hΦd.differentiableAt (by simp)).hasFDerivAt).fderiv
   rw[← he.fderiv_eq] at hc
   have hv:fderiv ℝ Φ y (BT k 1) =
     ∑ a:Fin 2,Aj (fun u=>Φ u a) k y•BT a 1:=by
    ext a
    have ha:Aj (fun u=>Φ u a) k y=(fderiv ℝ Φ y (BT k 1)) a :=
     congrArg (fun L=>L (BT k 1))
      (((BU (𝕜 := ℝ) a).hasFDerivAt.comp y
       (hΦd.differentiableAt (by simp)).hasFDerivAt).fderiv)
    rw[← ha]; fin_cases a<;>simp[Fin.sum_univ_two]
   rw[hc,ContinuousLinearMap.comp_apply,hv,map_sum]
   exact CL rfl fun a _=>map_smul _ _ _
  have h5:(Bl∘stereoChart s)=Af s:=funext (q0 hs)
  rw[q1 hψ hy.1 i j,hg i,hg j,hψ_eq y hy,q0 hs]
  simp only[Fin.sum_univ_two,inner_add_left,inner_add_right,real_inner_smul_left,
   real_inner_smul_right,q1 (q9 hs) (mem_univ (Φ y)),h5,q0 hs]
  ring
 have h4:∀ y∈V,(fderiv ℝ Φ y).det =
   Aj (fun u=>Φ u 0) 0 y*Aj (fun u=>Φ u 1) 1 y -
    Aj (fun u=>Φ u 0) 1 y*Aj (fun u=>Φ u 1) 0 y:=by
  intro y hy;have hΦd:BM Φ y:=hΦ.contDiffAt (hV.mem_nhds hy);let b:=basisFun (Fin 2) ℝ
  rw[ContinuousLinearMap.det,← LinearMap.det_toMatrix b.toBasis];rw[Matrix.det_fin_two]
  have hf:∀ a i:Fin 2,LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ Φ y).toLinearMap a i =
     Aj (fun u=>Φ u a) i y:=fun a i=>by
   have ha:Aj (fun u=>Φ u a) i y=(fderiv ℝ Φ y (BT i 1)) a :=
    congrArg (fun L=>L (BT i 1))
     (((BU (𝕜 := ℝ) a).hasFDerivAt.comp y
      (hΦd.differentiableAt (by simp)).hasFDerivAt).fderiv)
   rw[ha,LinearMap.toMatrix_apply]
   simp[b,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr]
  simp only[hf]
 have h6:∀ y∈V,(fderiv ℝ Φ y).det≠0:=by
  intro y hy
  have he:ψ=ᶠ[nhds y] stereoChart s∘Φ:=by
   filter_upwards [hV.mem_nhds hy] with z hz using hψ_eq z hz
  have hΦd:BM Φ y:=hΦ.contDiffAt (hV.mem_nhds hy)
  have hc:=CE y ((q6 hs).mdifferentiableAt (by simp))
   (hΦd.contMDiffAt.mdifferentiableAt (by simp))
  rw[← he.mfderiv_eq,mfderiv_eq_fderiv] at hc
  have hb:Injective (fderiv ℝ Φ y).toLinearMap:=fun v₁ v₂ hv =>
   hψ.2.2.2 y hy.1 (by
    have h1:=congrArg (fun L=>L v₁) hc;have h2:=congrArg (fun L=>L v₂) hc
    exact h1.trans ((congrArg (mfderiv (𝓡 2) (𝓡 2) (stereoChart s) (Φ y)) hv).trans h2.symm))
  exact (LinearEquiv.ofBijective (fderiv ℝ Φ y).toLinearMap
   ⟨hb,LinearMap.injective_iff_surjective.mp hb⟩).isUnit_det'.ne_zero
 have hd:∀ y∈V,√(Ay (BJ (Ae w) ψ) y) =
   |(fderiv ℝ Φ y).det| * (exp (w (Af s (Φ y))) *
    (4/(1+(Φ y 0^2+Φ y 1^2))^2)):=by
  intro y hy;set c:ℝ:=exp (w (Af s (Φ y)))*(4/(1+(Φ y 0^2+Φ y 1^2))^2)
  have h7:0 < c:=mul_pos (exp_pos _) (by positivity)
  have hh:Ay (BJ (Ae w) ψ) y=((fderiv ℝ Φ y).det*c)^2:=by
   simp only[Ay,h9 y hy,qn hs w (Φ y),h4 y hy,
    Fin.sum_univ_two,Fin.isValue,↓reduceIte,Fin.zero_ne_one,one_ne_zero,c]
   ring
  rw[hh,Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos h7]
 exact ⟨hV,hΦ,hΦ_inj,hψ_eq,h9,h4,h6,hd⟩
lemma AL {w:Euc 3→ℝ} (hw:ContDiff ℝ ∞ w) {fw:ℝ→ℝ}
  (hfw:BL fw (Icc (-1) 1)) (hwf:AW w fw)
  {U:Set (Euc 2)} {ψ:Euc 2→Ai} (hψ:BG U ψ) {x:Euc 2} (hx:x∈U) :
  (∀ j k:Fin 2,BA (BJ (Ae w) ψ) j k x =
   (1/2:ℝ)*exp (-w (ψ x).1)*(2-Ak w (ψ x).1) *BJ (Ae w) ψ x j k) ∧
  Ar (BJ (Ae w) ψ) x =
   exp (-w (ψ x).1)*(2-Ak w (ψ x).1):=by
 let s:ℝ:=if (ψ x).1 2=1 then -1 else 1
 have hs:s^2=1:=by by_cases h:(ψ x).1 2=1<;>simp[s,h]
 have hn:(ψ x).1 2≠s:=by
  by_cases h:(ψ x).1 2=1
  · simp only[s,h,↓reduceIte]; norm_num
  · simp only[s,h,↓reduceIte]; exact h
 obtain⟨hV,hΦ,_,hψ_eq,hmet,hdet_eq,hdet_ne,hsqrt⟩ :=qf hs (w:=w) hψ
 have h8:x∈{y∈U | (ψ y).1 2≠s}:=⟨hx,hn⟩;let Φ:Euc 2→Euc 2:=fun y=>invStereo s (ψ y).1
 let L:Euc 2→ℝ:=fun z=>log (4/(1+(z 0^2+z 1^2))^2);let Ω:Euc 2→ℝ:=fun z=>w (Af s z)+L z
 have h6:ContDiff ℝ ∞ L:=by
  have c0:ContDiff ℝ ∞ (fun z:Euc 2=>z 0):=(BU (𝕜 := ℝ) (0:Fin 2)).contDiff
  have c1:ContDiff ℝ ∞ (fun z:Euc 2=>z 1):=(BU (𝕜 := ℝ) (1:Fin 2)).contDiff
  have cD:ContDiff ℝ ∞ (fun z:Euc 2=>(1+(z 0^2+z 1^2))^2) :=
   (contDiff_const.add ((c0.pow 2).add (c1.pow 2))).pow 2
  have hb:∀ z:Euc 2,(1+(z 0^2+z 1^2))^2≠0:=fun z =>
   CJ 2 (by positivity)
  have hh:∀ z:Euc 2,(4:ℝ)/(1+(z 0^2+z 1^2))^2≠0:=fun z =>
   div_ne_zero (by norm_num) (hb z)
  exact ((BX (c:=(4:ℝ))).div cD hb).log hh
 have hΩ_sm:ContDiff ℝ ∞ Ω:=(hw.comp (AS s)).add h6
 let h:Euc 2→Fin 2→Fin 2→ℝ:=fun z a b=>exp (Ω z)*if a=b then 1 else 0
 have hc:BJ (Ae w) (stereoChart s)=h:=by
  ext z a b
  rw[qn hs w z a b]
  simp only[h,Ω,L,exp_add,exp_log (show 0<4/(1+(z 0^2+z 1^2))^2
   by positivity)]
 have hd:∀ a b:Fin 2,ContDiff ℝ ∞ (fun z=>h z a b):=fun a b =>
  hΩ_sm.exp.mul BX
 have h9:∀ z,h z 1 0=h z 0 1:=fun z=>by simp[h]
 have ha:∀ z,0 < Ay h z:=fun z=>by
  simp only[Ay,h,↓reduceIte,Fin.zero_ne_one,one_ne_zero,mul_one,mul_zero,sub_zero]
  exact mul_pos (exp_pos _) (exp_pos _)
 have h4:∀ b c:Fin 2,BA h b c (Φ x) =
   (1/2:ℝ)*exp (-w (ψ x).1)*(2-Ak w (ψ x).1)*h (Φ x) b c:=by
  intro b c
  have hlapΩ:Aj (Aj Ω 0) 0 (Φ x)+Aj (Aj Ω 1) 1 (Φ x) =
    (4/(1+(Φ x 0^2+Φ x 1^2))^2)*(Ak w (Af s (Φ x))-2):=by
   have hk:=hw.comp (AS s)
   have hp:∀ i:Fin 2,Aj Ω i=fun z=>Aj (w∘Af s) i z+Aj L i z :=
    fun i=>funext fun z=>qg (hk.differentiable (by simp) z)
     (h6.differentiable (by simp) z) i
   have hl:∀ i:Fin 2,Aj (Aj Ω i) i (Φ x) =
     Aj (Aj (w∘Af s) i) i (Φ x)+Aj (Aj L i) i (Φ x):=fun i=>by
    rw[hp i]
    exact qg ((q5 hk.contDiffAt i).differentiableAt (by simp))
     ((q5 h6.contDiffAt i).differentiableAt (by simp)) i
   rw[hl 0,hl 1];have h1:=laplacian_comp_stereo_axis hs hfw hwf (Φ x);have h2:=qj (Φ x)
   change Aj (Aj (w∘Af s) 0) 0 (Φ x) +
    Aj (Aj (w∘Af s) 1) 1 (Φ x)=_ at h1
   change Aj (Aj L 0) 0 (Φ x)+Aj (Aj L 1) 1 (Φ x)=_ at h2
   have hD:1+(Φ x 0^2+Φ x 1^2)≠0:=by positivity
   have hi:(Aj (Aj (w∘Af s) 0) 0 (Φ x)+Aj (Aj L 0) 0 (Φ x)) +
     (Aj (Aj (w∘Af s) 1) 1 (Φ x)+Aj (Aj L 1) 1 (Φ x)) =
     (Aj (Aj (w∘Af s) 0) 0 (Φ x) +Aj (Aj (w∘Af s) 1) 1 (Φ x)) +
     (Aj (Aj L 0) 0 (Φ x)+Aj (Aj L 1) 1 (Φ x)):=by ring
   rw[hi,h1,h2]; field_simp[hD]; ring
  have hm:=qu hΩ_sm b c (Φ x);change BA h b c (Φ x)=_ at hm;rw[hm,hlapΩ,hψ_eq x h8,q0 hs]
  change _=(1/2:ℝ)*exp (-w (Af s (Φ x))) *(2-Ak w (Af s (Φ x))) *
   (exp (w (Af s (Φ x))+L (Φ x))*if b=c then 1 else 0)
  rw[exp_add,exp_log (show 0<4/(1+(Φ x 0^2+Φ x 1^2))^2 by positivity),
   exp_neg]
  have he:exp (w (Af s (Φ x)))≠0:=(exp_pos _).ne'
  by_cases hbc:b=c
  · simp only[hbc,↓reduceIte]; field_simp[he]; ring
  · simp only[hbc,↓reduceIte]; ring
 have hf:∀ j k:Fin 2,BA (BJ (Ae w) ψ) j k x =
   (1/2:ℝ)*exp (-w (ψ x).1)*(2-Ak w (ψ x).1) *
    BJ (Ae w) ψ x j k:=by
  intro j k
  have h7:∀ y∈{y∈U | (ψ y).1 2≠s},∀ p q:Fin 2,
    BJ (Ae w) ψ y p q = ∑ a:Fin 2,∑ b:Fin 2,
     Aj (fun u=>Φ u a) p y*Aj (fun u=>Φ u b) q y*h (Φ y) a b:=by
   intro y hy p q; rw[← hc]; exact hmet y hy p q
  have ho:Aj (fun u=>Φ u 0) 0 x*Aj (fun u=>Φ u 1) 1 x -
    Aj (fun u=>Φ u 0) 1 x*Aj (fun u=>Φ u 1) 0 x≠0:=by
   rw[← hdet_eq x h8]; exact hdet_ne x h8
  rw[qy hV hΦ hd h9 ha h7 h8 ho j k,h7 x h8 j k]
  rw[Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two,h4 0 0,h4 0 1,h4 1 0,h4 1 1]
  simp only[Fin.sum_univ_two]; ring
 refine⟨hf,?_⟩
 have hg:BJ (Ae w) ψ x 1 0=BJ (Ae w) ψ x 0 1 :=(qd hw).1 (ψ x) _ _
 have h5:0<√(Ay (BJ (Ae w) ψ) x):=by
  rw[hsqrt x h8];exact mul_pos (abs_pos.mpr (hdet_ne x h8)) (mul_pos (exp_pos _) (by positivity))
 have hj:Ay (BJ (Ae w) ψ) x≠0:=fun h0=>by
  rw[h0,sqrt_zero] at h5; linarith
 have hq:(1-(0:Fin 2))=1:=rfl;have hr:(1-(1:Fin 2))=0:=rfl
 have ht : ∑ j:Fin 2,∑ k:Fin 2,Az (BJ (Ae w) ψ) x j k *
   BJ (Ae w) ψ x j k=2:=by
  simp only[Az,Fin.sum_univ_two,Fin.isValue,↓reduceIte,Fin.zero_ne_one,one_ne_zero,hq,hr,hg]
  field_simp[hj]; simp only[Ay,hg]; ring
 calc Ar (BJ (Ae w) ψ) x
     = ((1/2:ℝ)*exp (-w (ψ x).1)*(2-Ak w (ψ x).1)) *
         ∑ j:Fin 2,∑ k:Fin 2,Az (BJ (Ae w) ψ) x j k *
           BJ (Ae w) ψ x j k:=by
       simp only[Ar,hf,Fin.sum_univ_two]; ring
   _=exp (-w (ψ x).1)*(2-Ak w (ψ x).1):=by rw[ht]; ring
lemma chart_integral_confMetric {w F:Euc 3→ℝ} (hw:Continuous w) (hF:Continuous F)
  {U:Set (Euc 2)} {ψ:Euc 2→Ai} (hψ:BG U ψ)
  (hfin:(ψ '' U)ᶜ.Finite) :
  (∫ x in U,F (ψ x).1*√(Ay (BJ (Ae w) ψ) x)) =
   Al (fun u=>F u*exp (w u)):=by
 have h8:(1:ℝ)^2=1:=one_pow 2;obtain⟨hV,hΦ,hΦ_inj,hψ_eq,_,_,_,hsqrt⟩ :=qf h8 (w:=w) hψ
 set V:Set (Euc 2):={y∈U | (ψ y).1 2≠1};set Φ:Euc 2→Euc 2:=fun y=>invStereo 1 (ψ y).1
 have hb:(U \ V).Subsingleton:=by
  intro y₁ hy₁ y₂ hy₂;have hc:(ψ y₁).1 2=1:=Classical.not_not.mp (fun h=>hy₁.2 ⟨hy₁.1,h⟩)
  have hd:(ψ y₂).1 2=1:=Classical.not_not.mp (fun h=>hy₂.2 ⟨hy₂.1,h⟩)
  have h9:ψ y₁=ψ y₂:=by
   have s1:=qm (ψ y₁); rw[hc] at s1;have s2:=qm (ψ y₂); rw[hd] at s2
   refine Subtype.ext ?_
   ext m; fin_cases m
   · have a:(ψ y₁).1 0=0:=by nlinarith[sq_nonneg ((ψ y₁).1 0),sq_nonneg ((ψ y₁).1 1)]
     have b:(ψ y₂).1 0=0:=by nlinarith[sq_nonneg ((ψ y₂).1 0),sq_nonneg ((ψ y₂).1 1)]
     exact a.trans b.symm
   · have a:(ψ y₁).1 1=0:=by nlinarith[sq_nonneg ((ψ y₁).1 0),sq_nonneg ((ψ y₁).1 1)]
     have b:(ψ y₂).1 1=0:=by nlinarith[sq_nonneg ((ψ y₂).1 0),sq_nonneg ((ψ y₂).1 1)]
     exact a.trans b.symm
   · exact hc.trans hd.symm
  exact hψ.2.2.1 hy₁.1 hy₂.1 h9
 have h6:(V:Set (Euc 2)) =ᵐ[volume] U:=by
  have ha:volume (U \ V)=0:=hb.finite.measure_zero _
  exact MeasureTheory.ae_eq_set.mpr ⟨by
   rw[show V \ U = ∅ from Set.sdiff_eq_empty.mpr fun _ hy=>hy.1,MeasureTheory.measure_empty],
   ha⟩
 let G:Euc 2→ℝ:=fun z =>
  (F (Af 1 z)*exp (w (Af 1 z)))*(4/(1+(z 0^2+z 1^2))^2)
 rw[← setIntegral_congr_set h6]
 have h7:(∫ x in V,F (ψ x).1*√(Ay (BJ (Ae w) ψ) x)) =
   ∫ x in V,|(fderiv ℝ Φ x).det| • G (Φ x) :=
  CV hV.measurableSet fun x hx=>by
   rw[hsqrt x hx,hψ_eq x hx,q0 h8,smul_eq_mul];simp only[G]; ring
 rw[h7,← MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hV.measurableSet
  (fun x hx=>((hΦ.contDiffAt (hV.mem_nhds hx)).differentiableAt
   (by simp)).hasFDerivAt.hasFDerivWithinAt) hΦ_inj G]
 have h4:(Φ '' V)ᶜ.Finite:=by
  refine Finite.of_injOn (f:=stereoChart 1) (t:=(ψ '' U)ᶜ)
   (fun z hz hmem=>hz ?_)
   (fun z₁ _ z₂ _ h=>(q9 h8).2.2.1 trivial trivial h) hfin
  obtain⟨y,hyU,hyz⟩:=hmem
  have he:(ψ y).1 2≠1:=by
   rw[hyz,q0 h8];change 1*(z 0^2+z 1^2-1)/(1+(z 0^2+z 1^2))≠1
   have hD:1+(z 0^2+z 1^2)≠0:=by positivity
   intro h; have:=(div_eq_iff hD).mp h; linarith
  refine⟨y,⟨hyU,he⟩,?_⟩
  show invStereo 1 (ψ y).1=z
  rw[hyz,q0 h8]; exact q3 h8 z
 have h5:(Φ '' V:Set (Euc 2)) =ᵐ[volume] univ :=
  MeasureTheory.ae_eq_set.mpr ⟨by simp,by
   rw[show univ \ Φ '' V=(Φ '' V)ᶜ by ext z; simp]
   exact h4.measure_zero volume⟩
 rw[setIntegral_congr_set h5,setIntegral_univ]
 exact stereo_integral_eq_sphInt (hF.mul (continuous_exp.comp hw))
theorem AG {g₀:BI} {v₀:Euc 3→ℝ} (hg₀:g₀=Ae v₀)
  {T:ℝ} (hT:0 < T) {v:ℝ × Euc 3→ℝ}
  (hv_sm:BL v (Ico 0 T×ˢuniv))
  (hv_axis:∀ t∈Ico 0 T,∃ ft:ℝ→ℝ,BL ft (Icc (-1) 1)∧AW (fun u=>v (t,u)) ft)
  (hv_init:∀ p:Ai,v (0,p.1)=v₀ p.1)
  (hv_area:∀ t∈Ico 0 T,Al (fun u=>exp (v (t,u)))=Al (fun u=>exp (v₀ u)))
  (hv_pde:∀ t∈Ico 0 T,∀ p:Ai,HasDerivWithinAt (fun s=>v (s,p.1))
    (exp (-v (t,p.1))*(Ak (fun y=>v (t,y)) p.1-2) +8*π/Al (fun u=>exp (v₀ u)))
    (Ico 0 T) t) :
  let g:ℝ→BI:=fun t=>Ae (fun u=>v (t,u))
  (∀ t∈Ico 0 T,BF (g t)) ∧
  g 0=g₀ ∧
  (∀ U ψ,BG U ψ → ∀ i j:Fin 2,
   BL (fun p:ℝ × Euc 2=>BJ (g p.1) ψ p.2 i j) (Ico 0 T×ˢU)) ∧
  ∃ r:ℝ→ℝ,(∀ t∈Ico 0 T,∀ U ψ,BG U ψ→(ψ '' U)ᶜ.Finite →
    r t=(∫ x in U,Ar (BJ (g t) ψ) x *
      √(Ay (BJ (g t) ψ) x)) /
     (∫ x in U,√(Ay (BJ (g t) ψ) x))) ∧
   ∀ t∈Ico 0 T,∀ U ψ,BG U ψ → ∀ x∈U,∀ i j:Fin 2,
    HasDerivWithinAt (fun s=>BJ (g s) ψ x i j)
     (-2*BA (BJ (g t) ψ) i j x+r t*BJ (g t) ψ x i j)
     (Ico 0 T) t:=by
 intro g
 have h5:∀ t∈Ico 0 T,ContDiff ℝ ∞ (fun u=>v (t,u)):=fun t ht=>by
  rw[← contDiffOn_univ]
  exact hv_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun u _=>⟨ht,trivial⟩
 refine⟨fun t ht=>qd (h5 t ht),?_,?_,?_⟩
 · rw[hg₀]; funext p; simp only[g,Ae,hv_init p]
 · intro U ψ hψ i j
   have hF:=qh hψ
   have h8:∀ k:Fin 2,BL
     (fun x=>fderiv ℝ (Bl∘ψ) x (BT k 1)) U:=fun k x hx =>
    ((BV (Euc 3) (BT k (1:ℝ))).contDiff.contDiffAt.comp x
     ((hF.contDiffAt (hψ.1.mem_nhds hx)).fderiv_right (m:=∞) (by simp))).contDiffWithinAt
   have hd:∀ k:Fin 2,BL (fun p:ℝ × Euc 2=>fderiv ℝ (Bl∘ψ) p.2 (BT k 1))
     (Ico 0 T×ˢU):=fun k=>(h8 k).comp contDiffOn_snd fun _ hp=>hp.2
   have hg:BL (fun p:ℝ × Euc 2=>v (p.1,(ψ p.2).1)) (Ico 0 T×ˢU) :=
    hv_sm.comp (contDiffOn_fst.prodMk (hF.comp contDiffOn_snd fun _ hp=>hp.2))
     fun _ hp=>⟨hp.1,trivial⟩
   exact (hg.exp.mul ((hd i).inner ℝ (hd j))).congr fun p hp =>
    q1 hψ hp.2 i j
 · let r₀:ℝ:=8*π/Al (fun u=>exp (v₀ u))
   refine⟨fun _=>r₀,?_,?_⟩
   · intro t ht U ψ hψ hfin
     have hw:=h5 t ht
     have h4:Continuous (Ak (fun u=>v (t,u))) :=
      (((qc 0 (qc 0 hw)).add (qc 1 (qc 1 hw))).add (qc 2 (qc 2 hw))).continuous
     have h9:(∫ x in U,Ar (BJ (g t) ψ) x *
       √(Ay (BJ (g t) ψ) x))=8*π:=by
      have hc:(∫ x in U,Ar (BJ (g t) ψ) x *
        √(Ay (BJ (g t) ψ) x)) =
       ∫ x in U,(exp (-v (t,(ψ x).1))*(2-Ak (fun u=>v (t,u)) (ψ x).1)) *
        √(Ay (BJ (g t) ψ) x) :=
       CV hψ.1.measurableSet fun x hx=>by
        obtain⟨ft,hft,hfte⟩:=hv_axis t ht;rw[(AL hw hft hfte hψ hx).2]
      rw[hc,chart_integral_confMetric (w:=fun u=>v (t,u))
       (F:=fun u=>exp (-v (t,u))*(2-Ak (fun y=>v (t,y)) u))
       hw.continuous ((continuous_exp.comp hw.continuous.neg).mul
        (continuous_const.sub h4)) hψ hfin]
      have h6:(fun u:Euc 3 =>
        exp (-v (t,u))*(2-Ak (fun u=>v (t,u)) u)*exp (v (t,u))) =
        fun u=>2-Ak (fun u=>v (t,u)) u:=by
       ext u; rw[exp_neg]; field_simp[(exp_pos (v (t,u))).ne']
      rw[h6]
      have h7:Continuous (fun p:ℝ × ℝ=>Ao p.1 p.2) :=
       (equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun m=>by
        fin_cases m
        · exact (continuous_sin.comp Bf).mul
           (continuous_cos.comp Bg)
        · exact (continuous_sin.comp Bf).mul
           (continuous_sin.comp Bg)
        · exact continuous_cos.comp Bf)
      have ha:Al (fun u=>2-Ak (fun u=>v (t,u)) u) =
        2*Al (fun _=>(1:ℝ))-Al (Ak (fun u=>v (t,u))):=by
       unfold Al
       have hφ:∀ θ:ℝ,(∫ φ in (0:ℝ)..(2*π),(2-Ak (fun u=>v (t,u)) (Ao θ φ)))*sin θ =
        2*((∫ _ in (0:ℝ)..(2*π),(1:ℝ))*sin θ) -
         (∫ φ in (0:ℝ)..(2*π),
          Ak (fun u=>v (t,u)) (Ao θ φ))*sin θ:=fun θ=>by
        rw[CA (f:=fun _=>(2:ℝ))
         (g:=fun φ=>Ak (fun u=>v (t,u)) (Ao θ φ)) intervalIntegrable_const
         (((h4.comp h7).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
        simp[intervalIntegral.integral_const]; ring
       simp_rw [hφ]
       have hh:IntervalIntegrable (fun θ=>2*((∫ _ in (0:ℝ)..(2*π),(1:ℝ))*sin θ))
         volume 0 π :=
        ((continuous_const.mul CP).const_mul 2).intervalIntegrable _ _
       have hi:IntervalIntegrable
         (fun θ=>(∫ φ in (0:ℝ)..(2*π),Ak (fun u=>v (t,u)) (Ao θ φ))*sin θ)
         volume 0 π :=
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
         (f:=fun θ φ=>Ak (fun u=>v (t,u)) (Ao θ φ))
         (h4.comp h7) 0 (2*π)).mul
         CP).intervalIntegrable _ _
       rw[CA hh hi,Bz]
      obtain⟨ft,hft,hfte⟩:=hv_axis t ht;rw[ha,sphInt_one,sphInt_sphLap_axis_zero hft hfte]; ring
     have hb:(∫ x in U,√(Ay (BJ (g t) ψ) x)) =
       Al (fun u=>exp (v₀ u)):=by
      have h1:=chart_integral_confMetric (F:=fun _=>(1:ℝ)) hw.continuous Be hψ hfin
      simp only[one_mul] at h1;rw[h1,hv_area t ht]
     rw[h9,hb]
   · intro t ht U ψ hψ x hx i j
     have _:=hT;have hw:=h5 t ht
     have hf:=((hv_pde t ht (ψ x)).exp).mul_const
      (@inner ℝ (Euc 3) _ (fderiv ℝ (Bl∘ψ) x (BT i 1))
       (fderiv ℝ (Bl∘ψ) x (BT j 1)))
     have hj:(fun s=>exp (v (s,(ψ x).1)) *
       @inner ℝ (Euc 3) _ (fderiv ℝ (Bl∘ψ) x (BT i 1))
        (fderiv ℝ (Bl∘ψ) x (BT j 1))) =
       fun s=>BJ (g s) ψ x i j :=
      funext fun s=>(q1 (w:=fun u=>v (s,u)) hψ hx i j).symm
     rw[hj] at hf
     refine hf.congr_deriv ?_
     obtain⟨ft,hft,hfte⟩:=hv_axis t ht
     rw[(AL hw hft hfte hψ hx).1 i j,q1 (w:=fun u=>v (t,u)) hψ hx i j,
      exp_neg]
     have he:exp (v (t,(ψ x).1))≠0:=(exp_pos _).ne';simp only[r₀]; field_simp[he]; ring
lemma AU {w:Euc 3→ℝ} (hw:ContDiff ℝ ∞ w) {fw:ℝ→ℝ}
  (hfw:BL fw (Icc (-1) 1)) (hwf:AW w fw) (z:Euc 2) :
  let Ω:Euc 2→ℝ :=fun y=>w (Af (-1) y)+log (4/(1+(y 0^2+y 1^2))^2)
  Aj (Aj Ω 0) 0 z+Aj (Aj Ω 1) 1 z =
   (4/(1+(z 0^2+z 1^2))^2)*(Ak w (Af (-1) z)-2):=by
 intro Ω;let L:Euc 2→ℝ:=fun y=>log (4/(1+(y 0^2+y 1^2))^2)
 have h4:ContDiff ℝ ∞ (w∘Af (-1)):=hw.comp (AS (-1))
 have h5:ContDiff ℝ ∞ L:=(contDiff_const.div
  ((contDiff_const.add (((BU (𝕜 := ℝ) (0:Fin 2)).contDiff.pow 2).add
   ((BU (𝕜 := ℝ) (1:Fin 2)).contDiff.pow 2))).pow 2)
  fun y=>show (1+(y 0^2+y 1^2))^2≠0 by positivity).log
  fun y=>show (4:ℝ)/(1+(y 0^2+y 1^2))^2≠0 by positivity
 have hp:∀ i,Aj (Aj Ω i) i z =
   Aj (Aj (w∘Af (-1)) i) i z+Aj (Aj L i) i z:=fun i=>by
  rw[show Aj Ω i=fun y=>Aj (w∘Af (-1)) i y+Aj L i y from
   funext fun y=>qg (h4.differentiable (by simp) y)
    (h5.differentiable (by simp) y) i]
  exact qg ((q5 h4.contDiffAt i).differentiableAt (by simp))
   ((q5 h5.contDiffAt i).differentiableAt (by simp)) i
 have h1:=laplacian_comp_stereo_axis (s := -1) (by norm_num) hfw hwf z
 have h2:=qj z;change Aj (Aj L 0) 0 z+Aj (Aj L 1) 1 z=_ at h2
 have hD:1+(z 0^2+z 1^2)≠0:=by positivity
 rw[hp 0,hp 1,add_add_add_comm,h1,h2]; field_simp[hD]; ring
end Part3
end AC
end
noncomputable section
namespace AD
open scoped ContDiff Manifold
abbrev BN:=fun{X Y}[TopologicalSpace X][TopologicalSpace Y](f:X→Y)(s:Set X)=>ContinuousOn f s
abbrev BQ:=@HasDerivAt
abbrev BR:=@HasFDerivAt
abbrev BU:=@EuclideanSpace.proj
abbrev BV:=@ContinuousLinearMap.apply ℝ
abbrev BW:=@contDiffAt_const
abbrev BZ:=@contDiffAt_id
abbrev Be:=@continuous_const
abbrev Bj:=@hasDerivAt_id
abbrev Bl:=@Subtype.val
abbrev Bm:=@Filter.Eventually.of_forall
abbrev Bx:=(WithLp.equiv 2 (Fin 3→ℝ)).symm
abbrev CD:=@EuclideanSpace.equiv
abbrev CE:=@mfderiv_comp
abbrev CF:=@sq_pos_of_pos
abbrev CI:=@lt_of_le_of_ne
abbrev CS:=@Real.hasDerivAt_sin
abbrev CT:=@Real.hasDerivAt_cos
abbrev CU:=@Real.sin_pos_of_pos_of_lt_pi
abbrev Euc (n:ℕ):Type:=EuclideanSpace ℝ (Fin n)
abbrev Ai:Type:=Metric.sphere (0:Euc 3) 1
def Am (u v:Euc 3):Euc 3 :=
  Bx
    ![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0]
def At (F:Euc 2→Euc 3) (i:Fin 2) (x:Euc 2):Euc 3 :=
  fderiv ℝ F x (EuclideanSpace.single i 1)
def Aa (F:Euc 2→Euc 3) (x:Euc 2):Euc 3 :=
  (‖Am (At F 0 x) (At F 1 x)‖)⁻¹ • Am (At F 0 x) (At F 1 x)
def BE (F:Euc 2→Euc 3) (i j:Fin 2) (x:Euc 2):ℝ :=
  @inner ℝ (Euc 3) _ (At (At F j) i x) (Aa F x)
open Real Set Metric Filter Function MeasureTheory EuclideanSpace ENNReal
open ContinuousLinearMap intervalIntegral
abbrev E2:=Euc 2
abbrev E3:=Euc 3
abbrev S2:=Ai
abbrev uN:=Aa
abbrev Q0:E2:=single 0 1
abbrev Q1:E2:=single 1 1
abbrev R2:=𝓡 2
abbrev R3:=𝓡 3
abbrev M3 (f:S2→E3):=ContMDiff R2 R3 ∞ f
abbrev A3 (f:S2→E3):=ContMDiffAt R2 R3 ∞ f
abbrev A2 (f:E2→S2):=ContMDiffAt R2 R2 ∞ f
abbrev d3 (f:S2→E3):=mfderiv R2 R3 f
abbrev d2 (f:E2→S2):=mfderiv R2 R2 f
abbrev xC (p:S2):=extChartAt R2 p
abbrev Inj:=@Function.Injective
abbrev cA {A B} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
 [NormedSpace ℝ B] (f:A→B):=ContDiffAt ℝ ∞ f
abbrev dA {A B} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
 [NormedSpace ℝ B] (f:A→B):=DifferentiableAt ℝ f
lemma t0:(∞:WithTop ℕ∞)≠0:=by simp
lemma t2:(∞:WithTop ℕ∞)+1≤(∞:WithTop ℕ∞):=by simp
lemma iC (u v:E3):inner ℝ v u=inner ℝ u v:=real_inner_comm u v
lemma iS (u:E3):inner ℝ u u=‖u‖^2:=real_inner_self_eq_norm_sq u
abbrev cS {x:ℝ}:=contDiff_sin.contDiffAt (x:=x) (n:=∞)
abbrev cC0 {x:ℝ}:=contDiff_cos.contDiffAt (x:=x) (n:=∞)
lemma mR {b c:ℝ} (h:b≤c) {a:ℝ} (ha:0≤a):b*a≤c*a:=mul_le_mul_of_nonneg_right h ha
lemma mL {b c:ℝ} (h:b≤c) {a:ℝ} (ha:0≤a):a*b≤a*c:=mul_le_mul_of_nonneg_left h ha
abbrev xS (p:S2):=mem_extChartAt_source (I:=R2) p
abbrev oS (p:S2):=isOpen_extChartAt_source (I:=R2) p
abbrev oT (p:S2):=isOpen_extChartAt_target (I:=R2) p
abbrev cX (p:S2):=continuousOn_extChartAt (I:=R2) p
abbrev sQ:=sin_sq_add_cos_sq
abbrev cQ:=cos_sq_add_sin_sq
lemma nZ {E} [NormedAddCommGroup E] {x:E} (h:x≠0):‖x‖≠0:=norm_ne_zero_iff.mpr h
abbrev qI (i:Fin 2):E2:=single i 1
abbrev eP {n} (i:Fin n):Euc n→L[ℝ] ℝ:=BU i
def a3 (a b:ℝ):E2:=(WithLp.equiv 2 (Fin 2→ℝ)).symm ![a,b]
def a4 (a b c:ℝ):E3:=Bx ![a,b,c]
lemma a5 {x y:E2} (h0:x 0=y 0) (h1:x 1=y 1):x=y:=by
 ext i;fin_cases i<;>assumption
lemma a6 {x y:E3} (h0:x 0=y 0) (h1:x 1=y 1) (h2:x 2=y 2):x=y:=by
 ext i;fin_cases i<;>assumption
lemma a7 (v:E2):v=v 0•Q0+v 1•Q1:=by
 apply a5<;>simp
lemma a8 (x:E2):a3 (x 0) (x 1)=x:=a5 rfl rfl
lemma a9 (u v:E3):inner ℝ u v=u 0*v 0+u 1*v 1+u 2*v 2:=by
 rw[PiLp.inner_apply,Fin.sum_univ_three];simp[mul_comm]
lemma aa (u:E3):‖u‖^2=u 0^2+u 1^2+u 2^2:=by
 rw[← iS,a9];ring
lemma ab (u:E2):‖u‖^2=u 0^2+u 1^2:=by
 rw[PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two];simp
lemma ac (u v:E3):inner ℝ u (Am u v)=0:=by
 rw[a9];dsimp[Am];ring
lemma ad (u v:E3):inner ℝ v (Am u v)=0:=by
 rw[a9];dsimp[Am];ring
lemma af (u v:E3):‖Am u v‖^2=‖u‖^2*‖v‖^2-(inner ℝ u v)^2:=by
 simp only[aa,a9];dsimp[Am];ring
lemma ag (u v:E3) (a b c d:ℝ):Am (a•u+b•v) (c•u+d•v)=(a*d-b*c)•Am u v:=by
 apply a6<;>simp[Am]<;>ring
lemma ah {u v:E3} (h:∀ a b:ℝ,a•u+b•v=0→a=0∧b=0):Am u v≠0:=fun hc=>by
 have hu:0<‖u‖^2:=CF (norm_pos_iff.mpr fun h0=>one_ne_zero (h 1 0 (by simp[h0])).1)
 have gT:=af u v;rw[hc,norm_zero] at gT
 refine hu.ne' (h (-inner ℝ u v) (‖u‖^2) (@inner_self_eq_zero ℝ (E3) _ _ _|>.mp ?_)).2
 simp only[inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
 simp only[iC u v,iS];linear_combination -‖u‖^2*gT
lemma ai {u v:E3} (hc:Am u v≠0) {a b:ℝ} (gU:a•u+b•v=0):a=0∧b=0:=by
 have h1:=ag u v a b 0 1;have h2:=ag u v 1 0 a b
 have z0:∀ w,Am 0 w=0∧Am w 0=0:=fun w=>⟨by apply a6<;>simp[Am],by apply
  a6<;>simp[Am]⟩
 rw[gU] at h1 h2
 simp only[one_smul,zero_smul,add_zero,zero_add,(z0 _).1,(z0
  _).2,mul_one,one_mul,mul_zero,zero_mul,sub_zero] at h1 h2
 exact ⟨(smul_eq_zero.mp h1.symm).resolve_right hc,(smul_eq_zero.mp h2.symm).resolve_right hc⟩
lemma aj {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L:E2→L[ℝ] E) (v:E2) :
 L v=v 0•L (Q0)+v 1•L (Q1):=by
 conv_lhs=>rw[a7 v]
 rw[map_add,map_smul,map_smul]
lemma ak {u v r:E3} (hc:Am u v≠0) (gW:inner ℝ u r=0) (gX:inner ℝ v r=0)
 (gY:inner ℝ (Am u v) r=0):r=0:=by
 set z:=Am u v;have hz:=(CF (norm_pos_iff.mpr hc)).ne'
 have hd:u 0*(v 1*z 2-v 2*z 1)-u 1*(v 0*z 2-v 2*z 0)+
  u 2*(v 0*z 1-v 1*z 0)=‖z‖^2:=by rw[aa];dsimp[z,Am];ring
 rw[a9] at gW gX gY;have k:∀{t:ℝ},‖z‖^2*t=0→t=0:=fun h=>(mul_eq_zero.mp h).resolve_left hz
 exact a6
  (k (by linear_combination (v 1*z 2-v 2*z 1)*gW -
   (u 1*z 2-u 2*z 1)*gX+(u 1*v 2-u 2*v 1)*gY-r 0*hd))
  (k (by linear_combination -(v 0*z 2-v 2*z 0)*gW+
   (u 0*z 2-u 2*z 0)*gX-(u 0*v 2-u 2*v 0)*gY-r 1*hd))
  (k (by linear_combination (v 0*z 1-v 1*z 0)*gW -
   (u 0*z 1-u 1*z 0)*gX+(u 0*v 1-u 1*v 0)*gY-r 2*hd))
lemma al {u v w:E3} (hc:Am u v≠0) (gZ:inner ℝ w u=0) (h6:inner ℝ w v=0) :
 w=(inner ℝ w (Am u v)/‖Am u v‖^2)•Am u v:=
 sub_eq_zero.mp <|ak hc (by rw[inner_sub_right,inner_smul_right,ac,iC,gZ];ring)
  (by rw[inner_sub_right,inner_smul_right,ad,iC,h6];ring)
  (by rw[inner_sub_right,inner_smul_right,iS,iC _ w,
   div_mul_cancel₀ _ (CF (norm_pos_iff.mpr hc)).ne',sub_self])
lemma am {u v n w:E3} (hu:0<‖u‖^2) (hv:0<‖v‖^2) (h7:inner ℝ u v=0)
 (h8:inner ℝ u n=0) (h9:inner ℝ v n=0) (hn:‖n‖=1) :
 w=(inner ℝ w u/‖u‖^2)•u+(inner ℝ w v/‖v‖^2)•v+(inner ℝ w n)•n:=by
 have f8:Am u v≠0:=fun h0=>by
  have:=af u v;rw[h0,norm_zero,h7] at this;nlinarith
 have f9:=al f8 (by rwa[iC]) (by rwa[iC])
 set r:=w-((inner ℝ w u/‖u‖^2)•u+(inner ℝ w v/‖v‖^2)•v+(inner ℝ w n)•n)
 refine sub_eq_zero.mp (ak (r:=r) f8 ?_ ?_ ?_)
 · simp only[r,inner_sub_right,inner_add_right,inner_smul_right,iS,
    h7,h8,mul_zero,add_zero,iC u w,div_mul_cancel₀ _ hu.ne',sub_self]
 · simp only[r,inner_sub_right,inner_add_right,inner_smul_right,iS,
    show inner ℝ v u=0 by rwa[iC],h9,mul_zero,add_zero,zero_add,iC v w,
    div_mul_cancel₀ _ hv.ne',sub_self]
 · have fa:inner ℝ n r=0:=by
    simp only[r,inner_sub_right,inner_add_right,inner_smul_right,iS,
     show inner ℝ n u=0 by rwa[iC],
     show inner ℝ n v=0 by rwa[iC],
     hn,one_pow,mul_zero,mul_one,zero_add,iC n w,sub_self]
   rw[f9,real_inner_smul_left] at fa
   exact (mul_eq_zero.mp fa).resolve_left fun h0=>by rw[h0,zero_smul] at f9;simp[f9] at hn
lemma an {u v n e:E3} (hc:Am u v≠0) (h8:inner ℝ n u=0) (h9:inner ℝ n v=0) (hn:‖n‖=1)
 (hj:inner ℝ e u=0) (fi:inner ℝ e v=0) (he:‖e‖=1) :
 e=n∨e= -n:=by
 have f9:=al hc h8 h9;have fk:=al hc hj fi
 have hm:∀(x:E3) (c:ℝ),x=c•Am u v→‖x‖=1→ |c| * ‖Am u v‖=1:=
  fun x c hx h1=>by rw[← Real.norm_eq_abs,← norm_smul,← hx,h1]
 rcases abs_eq_abs.mp (mul_right_cancel₀ (nZ hc)
  ((hm _ _ fk he).trans (hm _ _ f9 hn).symm)) with h|h
 · exact Or.inl (by rw[fk,h,← f9])
 · exact Or.inr (by rw[fk,h,neg_smul,← f9])
lemma ao {F:E2→E3} {x:E2} (hc:Am (At F 0 x) (At F 1 x)≠0):‖uN F x‖=1:=by
 simp[uN,Aa,norm_smul,inv_mul_cancel₀ (nZ hc)]
lemma ap (F:E2→E3) (i:Fin 2) (x:E2):inner ℝ (At F i x) (uN F x)=0:=by
 fin_cases i<;>simp[uN,Aa,inner_smul_right,ac,ad]
lemma aq {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {f g h:E→ℝ} {x:E} (hf:cA f x) (hg:cA g x)
 (hh:cA h x):cA (fun y=>a4 (f y) (g y) (h y)) x:=
 (CD (Fin 3) ℝ).symm.contDiff.contDiffAt.comp x
  (contDiffAt_pi.mpr fun i=>by fin_cases i;exacts [hf,hg,hh])
lemma ar {n:ℕ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {F:E→Euc n} {x:E} (hF:cA F x) (k:Fin n) :
 cA (fun y=>F y k) x:=
 (BU k:Euc n→L[ℝ] ℝ).contDiff.contDiffAt.comp x hF
lemma au {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {f g:E→E3} {x:E} (hf:cA f x) (hg:cA g x) :
 cA (fun y=>Am (f y) (g y)) x:=by
 have a:=ar hf;have b:=ar hg
 exact aq (((a 1).mul (b 2)).sub ((a 2).mul (b 1)))
  (((a 2).mul (b 0)).sub ((a 0).mul (b 2))) (((a 0).mul (b 1)).sub ((a 1).mul (b 0)))
lemma av {F:E2→E3} {x:E2} (hF:cA F x) (i:Fin 2):cA (At F i) x:=
 (hF.fderiv_right t2).clm_apply BW
lemma aw {F:E2→E3} {x:E2} (hF:cA F x) (hc:Am (At F 0 x) (At F 1 x)≠0) :
 cA (uN F) x:=by
 have r:=au (av hF 0) (av hF 1);exact ((r.norm ℝ hc).inv (nZ hc)).smul r
lemma ax {F:E2→E3} {x:E2} (hF:cA F x) (hc:Am (At F 0 x) (At F 1 x)≠0) (i j:Fin 2) :
 cA (BE F i j) x:=
 (av (av hF j) i).inner ℝ (aw hF hc)
lemma ay {F G:E2→E3} {x:E2} (h:F=ᶠ[nhds x] G) (i:Fin 2) :
 At F i x=At G i x:=by simp only[At,h.fderiv_eq]
lemma az {F G:E2→E3} {x:E2} (h:F=ᶠ[nhds x] G) :
 uN F x=uN G x:=by simp only[uN,Aa,ay h]
lemma aA {F G:E2→E3} {x:E2} (h:F=ᶠ[nhds x] G) (i j:Fin 2):BE F i j x=BE G i j x:=by
 simp only[BE,ay (h.eventually_nhds.mono fun _ hy=>ay hy j),az h]
lemma aB {F:E2→E3} {x:E2} (hF:cA F x)
 (i j:Fin 2):At (At F j) i x=At (At F i) j x:=by
 have df:∀ k,fderiv ℝ (At F k) x =
  (BV (E3) (qI k)).comp (fderiv ℝ (fderiv ℝ F) x):=fun k =>
  ((BV (E3) (qI k):(E2→L[ℝ] E3)→L[ℝ] E3).hasFDerivAt.comp x
   ((hF.fderiv_right t2).differentiableAt t0).hasFDerivAt).fderiv
 simp only[At,df,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
 exact (hF.isSymmSndFDerivAt
  (by rw[minSmoothness_of_isRCLikeNormedField];exact WithTop.coe_le_coe.mpr le_top)).eq _ _
lemma aC {F:E2→E3} {x:E2} (hF:cA F x)
 (i j:Fin 2):BE F i j x=BE F j i x:=by simp only[BE,aB hF i j]
lemma aD {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {f:E2→E} {x:E2} (hf:dA f x) (i:Fin 2) :
 BQ (fun t:ℝ=>f (x+t•qI i)) (fderiv ℝ f x (qI i)) 0:=
 (show BR f _ (x+(0:ℝ)•_) by simpa using hf.hasFDerivAt).comp_hasDerivAt 0
  (by simpa using ((Bj (0:ℝ)).smul_const (qI i)).const_add x)
lemma aE {f g:E2→E3} {x:E2} (hf:dA f x) (hg:dA g x) (i:Fin 2) :
 fderiv ℝ (fun y=>inner ℝ (f y) (g y)) x (qI i) =
  inner ℝ (At f i x) (g x)+inner ℝ (f x) (At g i x):=
 (aD (hf.inner ℝ hg) i).unique
  (((aD hf i).inner ℝ (aD hg i)).congr_deriv (by simp[At,add_comm]))
lemma aF {f:E2→ℝ} {g:E2→E3} {x:E2} (hf:dA f x) (hg:dA g x) (i:Fin 2) :
 At (fun y=>f y•g y) i x =(fderiv ℝ f x (qI i))•g x+f x•At g i x:=
 (aD (hf.fun_smul hg) i).unique (((aD hf i).smul (aD hg i)).congr_deriv (by simp[At,add_comm]))
lemma aG {f g:E2→E3} {x:E2} (hf:dA f x) (hg:dA g x) (i:Fin 2) :
 At (fun y=>f y+g y) i x=At f i x+At g i x:=
 (aD (hf.fun_add hg) i).unique ((aD hf i).add (aD hg i))
lemma aH {g:ℝ→ℝ} {x:E2} (hg:dA g (x 0)) :
 fderiv ℝ (fun y:E2=>g (y 0)) x (Q0)=deriv g (x 0)∧
 fderiv ℝ (fun y:E2=>g (y 0)) x (Q1)=0:=by
 have hf:=(hg.hasDerivAt.comp_hasFDerivAt x (eP 0).hasFDerivAt).fderiv
 exact ⟨by simpa [Function.comp_def] using congrArg (· (Q0)) hf,
  by simpa [Function.comp_def] using congrArg (· (Q1)) hf⟩
lemma aI {F:E2→E3} {τ:E2→E2} {x:E2} (hF:dA F (τ x)) (hτ:dA τ x) (i:Fin 2) :
 At (F∘τ) i x=(fderiv ℝ τ x (qI i) 0)•At F 0 (τ x)+(fderiv ℝ τ x (qI i) 1)•At F 1 (τ x):=by
 simpa [At,fderiv_comp x hF hτ] using aj (fderiv ℝ F (τ x)) (fderiv ℝ τ x (qI i))
lemma aJ (L:E2→L[ℝ] E2):LinearMap.det L.toLinearMap =L (Q0) 0*L (Q1) 1 -
 L (Q0) 1*L (Q1) 0:=by
 let b:=(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
 rw[← LinearMap.det_toMatrix b,Matrix.det_fin_two]
 simp[LinearMap.toMatrix_apply,b,EuclideanSpace.basisFun_apply];ring
lemma aK {F:E2→E3} {τ:E2→E2} {x:E2} (hF:dA F (τ x)) (hτ:dA τ x) :
 Am (At (F∘τ) 0 x) (At (F∘τ) 1 x) =
  (fderiv ℝ τ x).det•Am (At F 0 (τ x)) (At F 1 (τ x)):=by
 rw[aI hF hτ 0,aI hF hτ 1,ag,← aJ]
lemma aL {F:E2→E3} {τ:E2→E2} {x:E2} (hF:dA F (τ x)) (hτ:dA τ x) :
 uN (F∘τ) x =(|(fderiv ℝ τ x).det|⁻¹*(fderiv ℝ τ x).det)•uN F (τ x):=by
 simp only[uN,Aa,aK hF hτ,norm_smul,Real.norm_eq_abs,mul_inv,smul_smul];congr 1;ring
lemma aM {F:E2→E3} {τ:E2→E2} {x:E2} (hF:cA F (τ x)) (hτ:cA τ x) (i j:Fin 2) :
 BE (F∘τ) i j x=(|(fderiv ℝ τ x).det|⁻¹*(fderiv ℝ τ x).det) *
  ∑ a:Fin 2,∑ b:Fin 2,(fderiv ℝ τ x (qI i) a) *(fderiv ℝ τ x (qI j) b)*BE F a b (τ x):=by
 have hd:∀ a,dA (fun y=>fderiv ℝ τ y (qI j) a) x:=
  fun a=>(ar ((hτ.fderiv_right t2).clm_apply BW) a).differentiableAt t0
 have dB:At (F∘τ) j=ᶠ[nhds x] fun y =>
  (fderiv ℝ τ y (qI j) 0)•At F 0 (τ y)+
  (fderiv ℝ τ y (qI j) 1)•At F 1 (τ y):=by
  filter_upwards [hτ.continuousAt.eventually ((hF.of_le (m:=(2:ℕ))
   (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)),
   (hτ.of_le (m:=(2:ℕ)) (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)] with y hyF hyτ
   using aI (hyF.differentiableAt (by norm_num)) (hyτ.differentiableAt (by norm_num)) j
 have dτ:=hτ.differentiableAt t0
 have hFk:∀ k,dA (fun y=>At F k (τ y)) x:=fun k=>((av hF k).differentiableAt t0).comp x dτ
 rw[BE,show Aa=uN from rfl,ay dB i,aG ((hd 0).fun_smul (hFk 0)) ((hd 1).fun_smul (hFk 1))
  i,
  aF (hd 0) (hFk 0) i,aF (hd 1) (hFk 1) i,
  aL (hF.differentiableAt t0) dτ]
 change inner ℝ (_+_•At (At F 0∘τ) i x+(_+_•At (At F 1∘τ) i x)) _=_
 rw[aI ((av hF 0).differentiableAt t0) dτ i,aI ((av hF 1).differentiableAt t0) dτ i]
 simp only[inner_smul_right,inner_add_left,real_inner_smul_left,ap,
  mul_zero,zero_add,BE,Fin.sum_univ_two];ring
def aN:E3 ≃ₗᵢ[ℝ] E3 where
 toFun x:=a4 (-x 0) (x 1) (x 2)
 invFun x:=a4 (-x 0) (x 1) (x 2)
 map_add' x y:=by apply a6<;>simp[a4];ring
 map_smul' c x:=by apply a6<;>simp[a4]
 left_inv x:=by apply a6<;>simp[a4]
 right_inv x:=by apply a6<;>simp[a4]
 norm_map' x:=(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
  rw[aa,aa];change (-x 0)^2+x 1^2+x 2^2=_;ring)
lemma aO (F:E2→E3) (i:Fin 2) (x:E2):At (aN∘F) i x=aN (At F i x):=by
 simpa [At] using congrArg (· (qI i)) (aN.toContinuousLinearEquiv.comp_fderiv (f:=F) (x:=x))
lemma aP (F:E2→E3) (i j:Fin 2) (x:E2):BE (aN∘F) i j x= -BE F i j x:=by
 have hc:∀ u v,Am (aN u) (aN v)= -aN (Am u v):=fun u v=>by
  apply a6<;>simp[aN,a4,Am]<;>ring
 simp only[BE,Aa,show At (aN∘F) j=aN∘At F j from funext (aO F j),
  aO,hc,norm_neg,LinearIsometryEquiv.norm_map,smul_neg,← map_smul,inner_neg_right,
  LinearIsometryEquiv.inner_map_map]
lemma aQ {L:E2→L[ℝ] E2} (h:Inj L):∃ e:E2 ≃L[ℝ] E2,(e:E2→L[ℝ] E2)=L:=
 ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap h).toContinuousLinearEquiv,by ext;rfl⟩
lemma aR {g:E2→E2} {y:E2} (hg:cA g y) (hi:Inj (fderiv ℝ g y)) :
 ∃ e:E2 ≃L[ℝ] E2,BR g (e:E2→L[ℝ] E2) y:=
 let ⟨e,he⟩:=aQ hi;⟨e,he▸(hg.differentiableAt t0).hasFDerivAt⟩
def aS (u0 u1:E3):E3→L[ℝ] E2:=(innerSL ℝ u0).smulRight (Q0)+(innerSL ℝ u1).smulRight (Q1)
lemma aT {F:E2→E3} {z:E2} (hF:dA F z) (hc:Am (At F 0 z) (At F 1 z)≠0) :
 ∃ e:E2 ≃L[ℝ] E2,BR (aS (At F 0 z) (At F 1 z)∘F) (e:E2→L[ℝ] E2) z:=by
 set P0:=aS (At F 0 z) (At F 1 z)
 suffices h:Inj (P0.comp (fderiv ℝ F z)) from
  let ⟨e,he⟩:=aQ h;⟨e,he▸P0.hasFDerivAt.comp z hF.hasFDerivAt⟩
 intro v w gV;have h0:P0 (fderiv ℝ F z (v-w))=0:=by simpa [map_sub,sub_eq_zero] using gV
 set y:=fderiv ℝ F z (v-w);have hy:y=(v-w) 0•At F 0 z+(v-w) 1•At F 1 z:=aj (fderiv ℝ F z) (v-w)
 have hi:inner ℝ y y=0:=by
  have i0:inner ℝ (At F 0 z) y=0:=by simpa [P0,aS,y] using congrArg (· 0) h0
  have i1:inner ℝ (At F 1 z) y=0:=by simpa [P0,aS,y] using congrArg (· 1) h0
  calc
   inner ℝ y y=inner ℝ ((v-w) 0•At F 0 z+(v-w) 1•At F 1 z) y:=by rw[← hy]
   _ =0:=by rw[inner_add_left,inner_smul_left,inner_smul_left,i0,i1];simp
 have hd:=ai hc (hy.symm.trans (inner_self_eq_zero.mp hi));exact sub_eq_zero.mp (a5 hd.1 hd.2)
def aU:Set (E3):={x|(x 0^2+x 1^2)^2+x 2^2=1}
def aV:E3:=a4 0 0 1
def aW:E3:=a4 0 0 (-1)
lemma aX:aV∈aU:=by simp[aV,aU,a4]
lemma aY:aW∈aU:=by simp[aW,aU,a4]
def aZ:Set (E2):={y|y 0∈Ioo 0 π}
def b3:Set (E2):={y|y 0∈Ioo 0 π∧y 1∈Ioo 0 (2*π)}
lemma b4:IsOpen aZ:= isOpen_Ioo.preimage (eP 0).continuous
lemma b5:IsOpen b3:=b4.inter (isOpen_Ioo.preimage (eP 1).continuous)
lemma b6:a3 (π/2) 0∈aZ:=⟨half_pos pi_pos,half_lt_self pi_pos⟩
lemma b7:IsConnected aZ:=
 ⟨⟨_,b6⟩,((convex_Ioo 0 π).linear_preimage (eP 0).toLinearMap).isPreconnected⟩
lemma b8 {f:E2→ℝ} (hc:BN f aZ) (hne:∀ y∈aZ,f y≠0) {y0:E2} (hy0:y0∈aZ) (hp:0<f y0)
 {y:E2} (hy:y∈aZ):0<f y:=
 (lt_or_gt_of_ne (hne y hy)).resolve_left fun hn =>
  let ⟨w,hw,hw0⟩:=b7.isPreconnected.intermediate_value hy hy0 hc ⟨hn.le,hp.le⟩;hne w hw hw0
def b9 (θ:ℝ):ℝ:=√(sin θ)
def ba (y:E2):E3:=a4 (b9 (y 0)*cos (y 1)) (-b9 (y 0)*sin (y 1)) (cos (y 0))
lemma bb {y:E2} (hy:y∈aZ):0<sin (y 0):=CU hy.1 hy.2
lemma bc {y:E2} (hy:y∈aZ):ba y∈aU:=by
 change (ba y 0^2+ba y 1^2)^2+ba y 2^2=1;dsimp[ba,a4,b9]
 have h:(√(sin (y 0))*cos (y 1))^2+(-√(sin (y 0))*sin (y 1))^2=sin (y 0):=by
  linear_combination (cos (y 1)^2+sin (y 1)^2) *sq_sqrt (bb hy).le+sin (y 0)*cQ (y 1)
 rw[h,sQ]
lemma bd (y:E2) (k:ℤ):ba (y+((k:ℝ)*(2*π))•Q1)=ba y:=by
 apply a6<;>simp[ba,a4,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
lemma be {a b:ℝ} (f5:cos a=cos b) (f6:sin a=sin b) (gU : |a-b| < 2*π):a=b:=by
 have h2:sin ((a-b)/2)=0:=by
  have f4:cos (a-b)=1:=by
   rw[cos_sub,f5,f6];linear_combination cQ b
  have:=cos_two_mul' ((a-b)/2);rw[show 2*((a-b)/2)=a-b by ring] at this
  nlinarith[sQ ((a-b)/2)]
 rcases sin_eq_zero_iff.mp h2 with ⟨k,hk⟩;have hpi:=pi_pos;have habs : |a-b|=2*(|(k:ℝ)| * π):=by
  rw[show a-b=2*(k*π) by linarith,abs_mul,abs_mul,abs_of_pos two_pos,abs_of_pos hpi]
 have hk0:k=0:=Int.abs_lt_one_iff.mp (by exact_mod_cast (show |(k:ℝ)| < 1 by nlinarith))
 simp[hk0] at hk;linarith
lemma bf {y z:E2} (hy:y∈aZ) (hz:z∈aZ) (hs : |y 1-z 1| < 2*π) (gS:ba y=ba z):y=z:=by
 have h0:=strictAntiOn_cos.injOn ⟨hy.1.le,hy.2.le⟩ ⟨hz.1.le,hz.2.le⟩ (congrArg (· 2) gS)
 have hr:=(sqrt_pos.mpr (bb hy)).ne'
 exact a5 h0 (be (mul_left_cancel₀ hr (by simpa [ba,a4,b9,← h0] using congrArg (· 0) gS))
  (mul_left_cancel₀ hr (neg_inj.mp (by simpa [ba,a4,b9,← h0] using congrArg (· 1) gS)))
  hs)
lemma bg {a b:ℝ} (gU:a^2+b^2=1):∃ α,cos α=a∧sin α=b:=by
 let z:ℂ:=⟨a,b⟩
 have hz:‖z‖=1:=by rw[Complex.norm_def,Complex.normSq_mk];simpa [sq] using congrArg Real.sqrt gU
 exact ⟨z.arg,by simpa [z,hz] using Complex.cos_arg (x:=z) (by intro h;simp[h] at hz),
  by simpa [z,hz] using Complex.sin_arg z⟩
lemma bh {x:E3} (hx:x∈aU) (hN:x≠aV) (hS:x≠aW):∃ y∈aZ,ba y=x:=by
 have hC:(x 0^2+x 1^2)^2+x 2^2=1:=hx;have hne:∀ s:ℝ,x 2=s→s^2=1→x=a4 0 0 s:=fun s hs hs2=>by
  have hq:(x 0^2+x 1^2)^2=0:=by have:x 2^2=1:=hs.symm▸hs2;linarith
  have h0:x 0^2+x 1^2=0:=sq_eq_zero_iff.mp hq
  exact a6 (show x 0=0 by nlinarith[sq_nonneg (x 0),sq_nonneg (x 1)]) (show x 1=0
   by nlinarith[sq_nonneg (x 0),sq_nonneg (x 1)]) hs
 have hlt:x 2<1:=CI (by nlinarith[sq_nonneg (x 0^2+x 1^2)])
  fun h=>hN (hne 1 h (one_pow 2))
 have hgt : -1<x 2:=CI (by nlinarith[sq_nonneg (x 0^2+x 1^2)])
  fun h=>hS (hne (-1) h.symm (by norm_num))
 set θ:=arccos (x 2);have hθ:θ∈Ioo 0 π:=⟨arccos_pos.mpr hlt,arccos_lt_pi.mpr hgt⟩
 have hc:=cos_arccos hgt.le hlt.le;have hs:=CU hθ.1 hθ.2
 have hr2:x 0^2+x 1^2=sin θ:=by
  nlinarith[sQ θ,show cos θ^2=x 2^2 by rw[hc],sq_nonneg (x 0),sq_nonneg (x 1)]
 have hr:=(sqrt_pos.mpr hs).ne'
 rcases bg (a:=x 0/b9 θ) (b:= -x 1/b9 θ)
  (by dsimp[b9] at hr ⊢;field_simp[hr];rw[sq_sqrt hs.le];linarith) with ⟨α,f5,f6⟩
 exact ⟨a3 θ α,hθ,a6 (by dsimp[ba,a4,a3,b9];rw[f5];exact mul_div_cancel₀ _ hr)
  (by change -b9 θ*sin α=x 1;rw[f6];dsimp[b9] at hr ⊢;field_simp[hr]) hc⟩
lemma bi {y:E2} (hy:y∈aZ):cA ba y:=by
 have c0:=ar (x:=y) BZ (0:Fin 2);have c1:=ar (x:=y) BZ (1:Fin 2)
 have hr:=(contDiffAt_sqrt (bb hy).ne').comp y (cS.comp y c0)
 exact aq (hr.mul (cC0.comp y c1)) (hr.neg.mul (cS.comp y c1)) (cC0.comp y c0)
def bj (θ:ℝ):ℝ:=4*sin θ^3+cos θ^2
def bk (θ:ℝ):ℝ:=bj θ/(4*sin θ)
def bl (θ:ℝ):ℝ:=sin θ
def bm (θ:ℝ):ℝ:=√(bj θ)/2
lemma bn {θ:ℝ} (hθ:θ∈Icc 0 π):0<bj θ:=by
 rcases eq_or_lt_of_le (sin_nonneg_of_mem_Icc hθ) with h|h
 · have:=sQ θ;rw[← h] at this;unfold bj;rw[← h];nlinarith
 · exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (pow_pos h 3)) (sq_nonneg _)
lemma bo {θ:ℝ} (hθ:θ∈Ioo 0 π):0<bl θ:=CU hθ.1 hθ.2
lemma bp {θ:ℝ} (hθ:θ∈Ioo 0 π):0<bk θ:=
 div_pos (bn ⟨hθ.1.le,hθ.2.le⟩) (mul_pos (by norm_num) (bo hθ))
lemma bq {θ:ℝ} (hθ:θ∈Ioo 0 π):0<bm θ:=half_pos (sqrt_pos.mpr (bn ⟨hθ.1.le,hθ.2.le⟩))
lemma br {θ:ℝ} (hθ:θ∈Ioo 0 π):bk θ*bl θ=bm θ^2:=by
 rw[bm,div_pow,sq_sqrt (bn ⟨hθ.1.le,hθ.2.le⟩).le,bk,bl]
 have:=(bo hθ).ne';dsimp[bl] at this;field_simp[this];ring
lemma bs {θ:ℝ}:cA bj θ:=(contDiffAt_const.mul (cS.pow 3)).add (cC0.pow 2)
lemma bt {θ:ℝ} (hθ:θ∈Ioo 0 π):cA bk θ:=
 bs.div (contDiffAt_const.mul cS) (mul_ne_zero (by norm_num) (bo hθ).ne')
lemma bu (θ:ℝ):cA bl θ:=cS
lemma bv {θ:ℝ} (hθ:θ∈Ioo 0 π):cA bm θ:=
 ((contDiffAt_sqrt (bn ⟨hθ.1.le,hθ.2.le⟩).ne').comp θ bs).div_const 2
lemma bw {θ:ℝ} (hθ:θ∈Ioo 0 π) :
 deriv bm θ/bm θ=deriv bk θ/(2*bk θ)+deriv bl θ/(2*bl θ):=by
 have gS:(fun t=>bk t*bl t)=ᶠ[nhds θ] fun t=>bm t^2:=by
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with _ using br
 have h1:deriv bk θ*bl θ+bk θ*deriv bl θ=2*bm θ*deriv bm θ:=by
  simpa [mul_assoc] using
   ((((bt hθ).differentiableAt t0).hasDerivAt.mul
    ((bu θ).differentiableAt t0).hasDerivAt).congr_of_eventuallyEq
    gS.symm).unique (((bv hθ).differentiableAt t0).hasDerivAt.pow 2)
 have hE:=(bp hθ).ne';have hL:=(bo hθ).ne';have hG:=(bq hθ).ne'
 field_simp[hE,hL,hG];linear_combination 2*deriv bm θ*br hθ-bm θ*h1
lemma bx {θ:ℝ} (hθ:θ∈Ioo 0 π):BQ b9 (cos θ/(2*b9 θ)) θ:=
 (CS θ).sqrt (bo hθ).ne'
lemma bz {f0 f1 f2:ℝ→ℝ} {a0 a1 a2 t:ℝ}
 (d0:BQ f0 a0 t) (d1:BQ f1 a1 t) (d2:BQ f2 a2 t) :
 BQ (fun s=>a4 (f0 s) (f1 s) (f2 s)) (a4 a0 a1 a2) t:=by
 refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
 refine(CD (Fin 3) ℝ).symm.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr
  fun k=>?_)
 fin_cases k
 · simpa [a4] using hasDerivAt_iff_tendsto_slope_zero.mp d0
 · simpa [a4] using hasDerivAt_iff_tendsto_slope_zero.mp d1
 · simpa [a4] using hasDerivAt_iff_tendsto_slope_zero.mp d2
lemma bA {f:ℝ→ℝ} {a x:ℝ} (hf:BQ f a x):BQ (fun t=>f (x+t)) a 0:=
 ((show BQ f a (x+0) by simpa using hf).comp (0:ℝ)
  (by simpa using (Bj (0:ℝ)).const_add x)).congr_deriv (mul_one a)
lemma bB {y:E2} (hy:y∈aZ) :
 At ba 0 y=a4 (cos (y 0)/(2*b9 (y 0))*cos (y 1))
  (-(cos (y 0)/(2*b9 (y 0)))*sin (y 1)) (-sin (y 0)):=by
 have hr:=bA (bx hy)
 have h:=bz (hr.mul_const (cos (y 1))) (hr.neg.mul_const (sin (y 1))) (bA (CT (y 0)))
 exact (aD ((bi hy).differentiableAt t0) 0).unique (by simpa [ba] using h)
lemma bC {y:E2} (hy:y∈aZ):At ba 1 y=a4 (-b9 (y 0)*sin (y 1)) (-b9 (y 0)*cos (y 1)) 0:=
 (aD ((bi hy).differentiableAt t0) 1).unique
  ((show BQ (fun t:ℝ=>ba (y+t•Q1)) _ 0 by
   simpa [ba] using bz ((bA (CT (y 1))).const_mul (b9 (y 0)))
    ((bA (CS (y 1))).const_mul (-b9 (y 0)))
    (hasDerivAt_const (0:ℝ) (cos (y 0)))).congr_deriv (by apply a6<;>simp[a4]))
lemma bD {y:E2} (hy:y∈aZ) :
 Am (At ba 0 y) (At ba 1 y) =
  a4 (-b9 (y 0)*sin (y 0)*cos (y 1)) (b9 (y 0)*sin (y 0)*sin (y 1)) (-cos (y 0)/2):=by
 have hr:b9 (y 0)≠0:=(sqrt_pos.mpr (bb hy)).ne';rw[bB hy,bC hy];apply a6
 · dsimp[Am,a4];ring
 · dsimp[Am,a4];ring
 · dsimp[Am,a4];field_simp[hr]
   linear_combination -cos (y 0)*cQ (y 1)
lemma bE {y:E2} (hy:y∈aZ):inner ℝ (At ba 0 y) (At ba 0 y)=bk (y 0)∧
 inner ℝ (At ba 0 y) (At ba 1 y)=0∧
 inner ℝ (At ba 1 y) (At ba 1 y)=bl (y 0):=by
 have hs:=bb hy;have di:b9 (y 0)^2=sin (y 0):=sq_sqrt hs.le
 have hr:b9 (y 0)≠0:=(sqrt_pos.mpr hs).ne';have hsc:=cQ (y 1);rw[bB hy,bC hy]
 refine⟨?_,by rw[a9];dsimp[a4];ring,?_⟩
 · rw[a9,bk,bj];dsimp[a4]
   have:cos (y 0)/(2*b9 (y 0))*cos (y 1)*(cos (y 0)/(2*b9 (y 0))*cos (y 1))+ -(cos (y 0)/(2*b9 (y
    0)))*sin (y 1)*(-(cos (y 0)/(2*b9 (y 0)))*sin (y 1))=cos (y 0)^2*(cos (y 1)^2+sin (y
    1)^2)/(4*b9 (y 0)^2):=by ring
   rw[this,di,hsc];field_simp[hs.ne'];ring
 · rw[a9,bl];dsimp[a4]
   linear_combination (cos (y 1)^2+sin (y 1)^2)*di+sin (y 0)*hsc
lemma bF {y:E2} (hy:y∈aZ):‖Am (At ba 0 y) (At ba 1 y)‖=bm (y 0):=by
 rcases bE hy with ⟨a,b,c⟩;exact (sq_eq_sq₀ (norm_nonneg _) (bq hy).le).mp (by
  rw[af,← iS,← iS,a,b,c,br hy];ring)
lemma bG {y:E2} (hy:y∈aZ):BE ba 0 0 y=(2+cos (y 0)^2)/(4*bm (y 0))∧BE ba 0 1 y=0∧
 BE ba 1 1 y=sin (y 0)^2/bm (y 0):=by
 have hs:=bb hy;have di:b9 (y 0)^2=sin (y 0):=sq_sqrt hs.le
 have hr:b9 (y 0)≠0:=(sqrt_pos.mpr hs).ne';have hG:=(bq hy).ne';have dj:=sQ (y 0);have dk:=cQ (y 1)
 have ev:∀ i,∀ᶠ t:ℝ in nhds 0,y+t•qI i∈aZ:=fun i =>
  (continuous_const.add (continuous_id.smul Be)).continuousAt.preimage_mem_nhds
   (b4.mem_nhds (by simpa using hy))
 have dW:BQ (fun t=>cos t/(2*b9 t)) (-(1+sin (y 0)^2)/(4*b9 (y 0)^3)) (y 0):=
  ((CT (y 0)).div ((bx hy).const_mul 2)
   (mul_ne_zero two_ne_zero hr)).congr_deriv (by field_simp[hr];rw[di];linarith)
 have dp:=fun j=>(av (bi hy) j).differentiableAt t0;have hdd:=bA dW;have hdr:=bA (bx hy)
 have dX:At (At ba 0) 0 y=_:=(aD (dp 0) 0).unique ((bz (hdd.mul_const _)
  (hdd.neg.mul_const _) (bA (CS (y 0))).neg).congr_of_eventuallyEq
  ((ev 0).mono fun t ht=>by simpa using bB ht))
 have dY:At (At ba 1) 0 y=_:=(aD (dp 1) 0).unique ((bz (hdr.neg.mul_const _)
  (hdr.neg.mul_const _) (hasDerivAt_const 0 0)).congr_of_eventuallyEq
  ((ev 0).mono fun t ht=>by simpa using bC ht))
 have e3:At (At ba 1) 1 y=a4 (-b9 (y 0)*cos (y 1)) (b9 (y 0)*sin (y 1)) 0:=(aD (dp 1) 1).unique
  (((bz
  ((bA (CS (y 1))).const_mul (-b9 (y 0)))
  ((bA (CT (y 1))).const_mul (-b9 (y 0)))
  (hasDerivAt_const 0 0)).congr_of_eventuallyEq
  ((ev 1).mono fun t ht=>by simpa using bC ht)).congr_deriv
  (by apply a6<;>simp[a4]))
 simp only[BE,Aa,dX,dY,e3,inner_smul_right];rw[bF hy,bD hy];simp only[a9];dsimp[a4]
 refine⟨?_,by ring,?_⟩
 · have h1 : -(1+sin (y 0)^2)/(4*b9 (y 0)^3)*cos (y 1) *(-b9 (y 0)*sin (y 0)*cos (y 1))+
    -(-(1+sin (y 0)^2)/(4*b9 (y 0)^3))*sin (y 1) *(b9 (y 0)*sin (y 0)*sin (y 1)) =
    (1+sin (y 0)^2)*sin (y 0)*(cos (y 1)^2+sin (y 1)^2) /(4*b9 (y 0)^2):=by field_simp[hr]
   rw[h1,di,dk,mul_one,mul_div_mul_right _ _ hs.ne',show (1+sin (y 0)^2)/4+ -cos (y 0)*(-cos (y
    0)/2)=(2+cos (y 0)^2)/4 by linarith];field_simp[hG]
 · have hn : -b9 (y 0)*cos (y 1)*(-b9 (y 0)*sin (y 0)*cos (y 1))+b9 (y 0)*sin (y 1)*(b9 (y 0)*sin
    (y 0)*sin (y 1))+0*(-cos (y 0)/2)=sin (y 0)^2:=by
    linear_combination sin (y 0)*(cos (y 1)^2+sin (y 1)^2)*di+sin (y 0)^2*dk
   rw[hn,div_eq_inv_mul]
lemma bH {y:E2} (hy:y∈aZ):0 < -inner ℝ (ba y) (uN ba y):=by
 rw[uN,Aa,bF hy,bD hy,inner_smul_right,← mul_neg];refine mul_pos (inv_pos.mpr (bq hy)) ?_
 rw[a9];dsimp[ba,a4]
 have : -(b9 (y 0)*cos (y 1)*(-b9 (y 0)*sin (y 0)*cos (y 1))+
  -b9 (y 0)*sin (y 1)*(b9 (y 0)*sin (y 0)*sin (y 1))+
  cos (y 0)*(-cos (y 0)/2))=(1+sin (y 0)^2)/2:=by
  have di:b9 (y 0)^2=sin (y 0):=sq_sqrt (bb hy).le
  linear_combination sin (y 0)*(cos (y 1)^2+sin (y 1)^2)*di+sin (y 0)^2*cQ (y 1)+sQ (y 0)/2
 rw[this];positivity
def bI (θ:ℝ):ℝ:=4*(2+cos θ^2)*sin θ^2/bj θ^2
lemma bJ {y:E2} (hy:y∈aZ) :
 BE ba 0 0 y*BE ba 1 1 y-BE ba 0 1 y^2 =bI (y 0)*bm (y 0)^2:=by
 rcases bG hy with ⟨a,b,c⟩;have hd:=bn ⟨hy.1.le,hy.2.le⟩;have hG:=(bq hy).ne'
 have eS:bm (y 0)^2=bj (y 0)/4:=by rw[bm,div_pow,sq_sqrt hd.le];norm_num
 rw[a,b,c,bI,show (2+cos (y 0)^2)/(4*bm (y 0))*(sin (y 0)^2/bm (y 0))-0^2=(2+cos (y 0)^2)*sin (y
  0)^2/(4*bm (y 0)^2) by field_simp[hG];ring,eS];field_simp[hd.ne']
lemma bK {θ:ℝ} (hθ:θ∈Ioo 0 π):0<bI θ:=
 div_pos (by have:=CU hθ.1 hθ.2;positivity)
  (CF (bn ⟨hθ.1.le,hθ.2.le⟩))
lemma bL (f:ℝ→ENNReal) (hf:Measurable f) (a b c d:ℝ) :
 ∫⁻ y:E2 in {y|y 0∈Ioo a b∧y 1∈Ioo c d},f (y 0) =ENNReal.ofReal (d-c)*∫⁻ θ in Ioo a b,f θ:=by
 let e:=(MeasurableEquiv.toLp 2 (Fin 2→ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α:=ℝ))
 have mp:MeasurePreserving e volume volume:=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_toLp (Fin 2)).symm
 refine(mp.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun p:ℝ × ℝ=>f p.1)
  (Ioo a b×ˢIoo c d)).trans ?_
 rw[Measure.volume_eq_prod,← Measure.prod_restrict,
  lintegral_prod (fun p:ℝ × ℝ=>f p.1) (hf.comp measurable_fst).aemeasurable]
 simp[Real.volume_Ioo,lintegral_mul_const _ hf,mul_comm]
lemma bM : ∫⁻ y in b3,ENNReal.ofReal (bI (y 0)*bm (y 0)) =ENNReal.ofReal (4*π):=by
 let k:=fun θ=>bI θ*bm θ;have eY:Measurable k:=by unfold k bI bm bj;fun_prop
 rw[b3,bL _ eY.ennreal_ofReal 0 π 0 (2*π)]
 have eZ:∀ θ∈Icc 0 π,BQ (fun t=> -cos t/√(bj t)) (k θ) θ:=fun θ hθ=>by
  have hd:=bn hθ;have hq:=sqrt_pos.mpr hd
  have hdd:BQ bj _ θ:=(((CS θ).pow 3).const_mul 4).add ((CT θ).pow
   2)
  refine((CT θ).neg.div (hdd.sqrt hd.ne') hq.ne').congr_deriv ?_
  simp only[k,bI,bm,Pi.neg_apply,neg_neg];have hs:=sq_sqrt hd.le
  have hI:√(bj θ)^4=bj θ^2:=by calc _=(√(bj θ)^2)^2:=by ring
   _ =_:=by rw[hs]
  field_simp[hd.ne',hq.ne'];rw[hI,hs];dsimp[bj]
  linear_combination (12*sin θ^2*cos θ^4+96*sin θ^5*cos θ^2+192*sin θ^8 -
   4*sin θ^2*(4*sin θ^3+cos θ^2)^2)*sQ θ
 have f4:Continuous bj:=by unfold bj;fun_prop
 have f3:BN k (Icc 0 π):=fun θ hθ =>
  ((ContinuousAt.div (by fun_prop) (f4.pow 2).continuousAt (pow_ne_zero 2 (bn hθ).ne')).mul
   (f4.sqrt.div_const 2).continuousAt).continuousWithinAt
 rw[← ofReal_integral_eq_lintegral_ofReal (f3.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ =>
   mul_nonneg (bK hθ).le (bq hθ).le),
  ← integral_Ioc_eq_integral_Ioo,
  ← integral_of_le pi_pos.le,
  integral_eq_sub_of_hasDerivAt (fun θ hθ=>eZ θ (by rwa[uIcc_of_le pi_pos.le] at hθ))
   (f3.intervalIntegrable_of_Icc pi_pos.le)]
 rw[show (-cos π/√(bj π) - -cos 0/√(bj 0):ℝ)=2 by simp[bj];norm_num,sub_zero,←
  ENNReal.ofReal_mul (by linarith[pi_pos])]
 exact congrArg ENNReal.ofReal (by ring)
def bN (H:E2→E3):Prop:=
 (∀ y∈aZ,cA H y)∧∀ y∈aZ,inner ℝ (At H 0 y) (At H 0 y)=bk (y 0)∧
  inner ℝ (At H 0 y) (At H 1 y)=0∧
  inner ℝ (At H 1 y) (At H 1 y)=bl (y 0)
lemma bO:bN ba:=⟨fun _=>bi,fun _=>bE⟩
lemma bP {H:E2→E3} (hH:bN H)
 {y:E2} (hy:y∈aZ):‖Am (At H 0 y) (At H 1 y)‖=bm (y 0):=by
 rcases hH.2 y hy with ⟨a,b,c⟩;exact (sq_eq_sq₀ (norm_nonneg _) (bq hy).le).mp (by
  rw[af,← iS,← iS,a,b,c,br hy];ring)
lemma bQ {H:E2→E3} (hH:bN H) {y:E2} (hy:y∈aZ):Am (At H 0 y) (At H 1 y)≠0:=
 norm_ne_zero_iff.mp ((bP hH hy).symm▸(bq hy).ne')
lemma bR {H:E2→E3} (hH:bN H) {y:E2} (hy:y∈aZ) (i:Fin 2) :
 inner ℝ (At (uN H) i y) (uN H y)=0:=by
 have dn:=(aw (hH.1 y hy) (bQ hH hy)).differentiableAt t0;have h:=aE dn dn i
 have gR:(fun z=>inner ℝ (uN H z) (uN H z))=ᶠ[nhds y] fun _=>(1:ℝ):=by
  filter_upwards [b4.mem_nhds hy] with z hz
  rw[iS,ao (bQ hH hz),one_pow]
 rw[gR.fderiv_eq,fderiv_const_apply,zero_apply] at h;linarith[iC (uN H y) (At (uN H) i y)]
lemma bS {H:E2→E3} (hH:bN H) {y:E2} (hy:y∈aZ) :
 At (At H 0) 0 y=(deriv bk (y 0)/(2*bk (y 0)))•At H 0 y+BE H 0 0 y•uN H y∧
 At (At H 1) 0 y=(deriv bl (y 0)/(2*bl (y 0)))•At H 1 y+BE H 0 1 y•uN H y∧
 At (At H 0) 1 y=(deriv bl (y 0)/(2*bl (y 0)))•At H 1 y+BE H 0 1 y•uN H y∧
 At (At H 1) 1 y=(-deriv bl (y 0)/(2*bk (y 0)))•At H 0 y+BE H 1 1 y•uN H y:=by
 have i4:=hH.1 y hy;have om:=b4.mem_nhds hy;have hd:=fun i=>(av i4 i).differentiableAt t0
 have hc:=aB i4 0 1;have gj:=aH (x:=y) ((bt hy).differentiableAt t0)
 have gk:=aH (x:=y) ((bu (y 0)).differentiableAt t0)
 have e0:(fun z=>inner ℝ (At H 0 z) (At H 0 z))=ᶠ[nhds y] fun z=>bk (z 0):=
  mem_of_superset om fun z hz=>(hH.2 z hz).1
 have e1:(fun z=>inner ℝ (At H 1 z) (At H 1 z))=ᶠ[nhds y] fun z=>bl (z 0):=
  mem_of_superset om fun z hz=>(hH.2 z hz).2.2
 have e2:(fun z=>inner ℝ (At H 0 z) (At H 1 z))=ᶠ[nhds y] fun _=>0:=
  mem_of_superset om fun z hz=>(hH.2 z hz).2.1
 have h0:=aE (hd 0) (hd 0) 0;rw[e0.fderiv_eq,gj.1] at h0
 have h1:=aE (hd 0) (hd 0) 1;rw[e0.fderiv_eq,gj.2] at h1
 have h2:=aE (hd 1) (hd 1) 0;rw[e1.fderiv_eq,gk.1] at h2
 have h3:=aE (hd 1) (hd 1) 1;rw[e1.fderiv_eq,gk.2] at h3
 have h4:=aE (hd 0) (hd 1) 0;rw[e2.fderiv_eq,fderiv_const_apply,zero_apply] at h4
 have h5:=aE (hd 0) (hd 1) 1;rw[e2.fderiv_eq,fderiv_const_apply,zero_apply] at h5
 have dR:inner ℝ (At (At H 1) 0 y) (At H 0 y)=0:=by
  rw[hc];linarith[iC (At H 0 y) (At (At H 0) 1 y)]
 have dS:inner ℝ (At (At H 1) 0 y) (At H 1 y)=deriv bl (y 0)/2:=by
  linarith[iC (At H 1 y) (At (At H 1) 0 y)]
 rcases hH.2 y hy with ⟨gl,gm,gn⟩;have n0:‖At H 0 y‖^2=bk (y 0):=by rw[← iS,gl]
 have n1:‖At H 1 y‖^2=bl (y 0):=by rw[← iS,gn]
 have dec:=fun w=>am (w:=w) (n0.symm▸bp hy) (n1.symm▸bo hy) gm (ap H 0 y) (ap H 1 y)
  (ao (bQ hH hy))
 have p10:At (At H 1) 0 y=(deriv bl (y 0)/(2*bl (y 0)))•At H 1 y+BE H 0 1 y•uN H y:=by
  simpa [dR,dS,n0,n1,div_div,BE] using dec (At (At H 1) 0 y)
 refine⟨?_,p10,hc▸p10,?_⟩
 · have a:inner ℝ (At (At H 0) 0 y) (At H 0 y)=deriv bk (y 0)/2:=by
    linarith[iC (At H 0 y) (At (At H 0) 0 y)]
   have b:inner ℝ (At (At H 0) 0 y) (At H 1 y)=0:=by
    linarith[iC (At (At H 1) 0 y) (At H 0 y)]
   simpa [a,b,n0,n1,div_div,BE] using dec (At (At H 0) 0 y)
 · rw[← hc,dS] at h5
   have a:inner ℝ (At (At H 1) 1 y) (At H 0 y)= -deriv bl (y 0)/2:=by
    linarith[iC (At (At H 1) 1 y) (At H 0 y)]
   have b:inner ℝ (At (At H 1) 1 y) (At H 1 y)=0:=by
    linarith[iC (At H 1 y) (At (At H 1) 1 y)]
   simpa [a,b,n0,n1,div_div,BE] using dec (At (At H 1) 1 y)
lemma bT {H:E2→E3} (hH:bN H) {y:E2} (hy:y∈aZ) (i j:Fin 2) :
 inner ℝ (At H j y) (At (uN H) i y)= -BE H i j y:=by
 have h:=aE ((av (hH.1 y hy) j).differentiableAt t0)
  ((aw (hH.1 y hy) (bQ hH hy)).differentiableAt t0) i
 rw[funext (ap H j),fderiv_const_apply,zero_apply] at h;dsimp[BE];linarith
lemma bU {g:ℝ→ℝ} {t:ℝ} (hg:cA g t) (hne:g t≠0):cA (fun s=>deriv g s/(2*g s)) t:=
 ((hg.fderiv_right t2).clm_apply BW).div (contDiffAt_const.mul hg)
  (mul_ne_zero two_ne_zero hne)
lemma bV {g:ℝ→ℝ} {y:E2} (hg:cA g (y 0)):dA (fun z:E2=>g (z 0)) y:=
 (hg.differentiableAt t0).comp y (eP 0).differentiableAt
lemma bW {H:E2→E3} (hH:bN H) {y:E2} (hy:y∈aZ) :
 BE H 0 0 y*BE H 1 1 y-BE H 0 1 y^2=bI (y 0)*bm (y 0)^2:=by
 have fm:∀{G},bN G→BE G 0 0 y*BE G 1 1 y-BE G 0 1 y^2 =
  deriv (fun t=> -deriv bl t/(2*bk t)) (y 0)*bk (y 0)+
  (-deriv bl (y 0)/(2*bk (y 0)))*(deriv bk (y 0)/2) -
  (deriv bl (y 0)/(2*bl (y 0)))*(-deriv bl (y 0)/2):=fun {G} hG=>by
  have i4:=hG.1 y hy;have hc:=bQ hG hy;have om:=b4.mem_nhds hy
  have dT:cA (fun t=> -deriv bl t/(2*bk t)) (y 0):=
   (((bu (y 0)).fderiv_right t2).clm_apply BW).neg.div
    (contDiffAt_const.mul (bt hy)) (mul_ne_zero two_ne_zero (bp hy).ne')
  have dU:=bU (bu (y 0)) (bo hy).ne';have dp:=fun i=>(av i4 i).differentiableAt t0
  have dn:=(aw i4 hc).differentiableAt t0;have ds:=fun i j=>(ax i4 hc i j).differentiableAt t0
  rcases hG.2 y hy with ⟨gl,gm,_⟩
  have hL:inner ℝ (At (At (At G 1) 1) 0 y) (At G 0 y) =
   deriv (fun t=> -deriv bl t/(2*bk t)) (y 0)*bk (y 0)+
   (-deriv bl (y 0)/(2*bk (y 0)))*(deriv bk (y 0)/2) -
   BE G 1 1 y*BE G 0 0 y:=by
   rw[ay (by filter_upwards [om] with z hz using (bS hG hz).2.2.2) 0,
    aG ((bV dT).fun_smul (dp 0)) ((ds 1 1).fun_smul dn) 0,
    aF (bV dT) (dp 0) 0,aF (ds 1 1) dn 0,
    (aH (x:=y) (dT.differentiableAt t0)).1,(bS hG hy).1]
   rw[iC];simp only[inner_add_right,real_inner_smul_right,gl,ap,bT hG hy 0 0,mul_zero,add_zero]
   field_simp[(bp hy).ne'];ring
  have hR:inner ℝ (At (At (At G 1) 0) 1 y) (At G 0 y) =
   (deriv bl (y 0)/(2*bl (y 0)))*(-deriv bl (y 0)/2)-BE G 0 1 y^2:=by
   rw[ay (by filter_upwards [om] with z hz using (bS hG hz).2.1) 1,
    aG ((bV dU).fun_smul (dp 1)) ((ds 0 1).fun_smul dn) 1,
    aF (bV dU) (dp 1) 1,aF (ds 0 1) dn 1,
    (aH (x:=y) (dU.differentiableAt t0)).2,(bS hG hy).2.2.2,
    iC]
   simp only[inner_add_right,real_inner_smul_right,gl,gm,ap,
    bT hG hy 1 0,aC i4 1 0,mul_zero,add_zero,zero_add]
   field_simp[(bp hy).ne'];ring
  rw[aB (av i4 1) 0 1] at hL;linarith
 rw[fm hH,← fm bO,bJ hy]
lemma bX {H:E2→E3} (hH:bN H) {y:E2} (hy:y∈aZ) :
 ‖Am (At (uN H) 0 y) (At (uN H) 1 y)‖=bI (y 0)*bm (y 0):=by
 rcases hH.2 y hy with ⟨gl,gm,gn⟩;have n0:‖At H 0 y‖^2=bk (y 0):=by rw[← iS,gl]
 have n1:‖At H 1 y‖^2=bl (y 0):=by rw[← iS,gn]
 have w:∀ i,At (uN H) i y=(-BE H i 0 y/bk (y 0))•At H 0 y+
  (-BE H i 1 y/bl (y 0))•At H 1 y:=fun i=>by
  have h:=am (w:=At (uN H) i y) (n0.symm▸bp hy) (n1.symm▸bo hy) gm (ap H 0 y) (ap H 1 y)
   (ao (bQ hH hy))
  rwa[bR hH hy i,zero_smul,add_zero,n0,n1,iC (At H 0 y),bT hH hy i 0,
   iC (At H 1 y),bT hH hy i 1] at h
 rw[w 0,w 1,aC (hH.1 y hy) 1 0,ag,norm_smul,bP hH hy,Real.norm_eq_abs]
 have hE:=(bp hy).ne';have hL:=(bo hy).ne';have hG:=(bq hy).ne'
 have hq : -BE H 0 0 y/bk (y 0)*(-BE H 1 1 y/bl (y 0)) -
  -BE H 0 1 y/bl (y 0)*(-BE H 0 1 y/bk (y 0))=bI (y 0):=by
  have : -BE H 0 0 y/bk (y 0)*(-BE H 1 1 y/bl (y 0)) -
   -BE H 0 1 y/bl (y 0)*(-BE H 0 1 y/bk (y 0)) =
   (BE H 0 0 y*BE H 1 1 y-BE H 0 1 y^2)/(bk (y 0)*bl (y 0)):=by
   field_simp[hE,hL]
  rw[this,bW hH hy,br hy,mul_div_cancel_right₀ _ (pow_ne_zero 2 hG)]
 rw[hq,abs_of_pos (bK hy)]
lemma bY {H:E2→E3} (hH:bN H) {y:E2} (hy:y∈aZ) :
 fderiv ℝ (BE H 1 1) y (Q0) -
  fderiv ℝ (BE H 0 1) y (Q1) =(deriv bl (y 0)/(2*bl (y 0)))*BE H 1 1 y+
   (deriv bl (y 0)/(2*bk (y 0)))*BE H 0 0 y∧
 fderiv ℝ (BE H 0 0) y (Q1) -
  fderiv ℝ (BE H 0 1) y (Q0) =
   (deriv bl (y 0)/(2*bl (y 0))-deriv bk (y 0)/(2*bk (y 0)))*BE H 0 1 y:=by
 have i4:=hH.1 y hy;have hc:=bQ hH hy;have om:=b4.mem_nhds hy
 have ev:∀(m i j:Fin 2) (c0:E2→ℝ) (k:Fin 2),dA c0 y→
  (At (At H j) i=ᶠ[nhds y] fun z=>c0 z•At H k z+BE H i j z•uN H z)→
  inner ℝ (At (At (At H j) i) m y) (uN H y) =
   c0 y*BE H m k y+fderiv ℝ (BE H i j) y (single m 1):=by
  intro m i j c0 k dc gR;have dp:=(av i4 k).differentiableAt t0
  have dn:=(aw i4 hc).differentiableAt t0;have ds:=(ax i4 hc i j).differentiableAt t0
  rw[ay gR m,aG (dc.fun_smul dp) (ds.fun_smul dn) m,aF dc dp m,aF ds dn m]
  simp[inner_add_left,real_inner_smul_left,ap,ao hc,bR hH hy m,BE]
 have go:=bV (y:=y) (bU (bt hy) (bp hy).ne');have gp:=bV (y:=y) (bU (bu (y 0)) (bo hy).ne')
 have dV:=bV (g:=fun t=> -deriv bl t/(2*bk t)) (y:=y)
  ((((bu (y 0)).fderiv_right t2).clm_apply BW).neg.div
   (contDiffAt_const.mul (bt hy)) (mul_ne_zero two_ne_zero (bp hy).ne'))
 constructor
 · have e1:=ev 0 1 1 _ 0 dV (mem_of_superset om fun z hz=>(bS hH hz).2.2.2)
   have e2:=ev 1 0 1 _ 1 gp (mem_of_superset om fun z hz=>(bS hH hz).2.1)
   rw[aB (av i4 1) 0 1] at e1;dsimp only at e1 e2;rw[neg_div] at e1;linarith
 · have e1:=ev 1 0 0 _ 0 go (mem_of_superset om fun z hz=>(bS hH hz).1)
   have e2:=ev 0 1 0 _ 1 gp
    (by filter_upwards [om] with z hz;rw[aC (hH.1 z hz) 1 0];exact (bS hH hz).2.2.1)
   rw[aB (av i4 0) 1 0,aC i4 1 0] at e1
   have hs10:BE H 1 0=ᶠ[nhds y] BE H 0 1:=
    by filter_upwards [om] with z hz using aC (hH.1 z hz) 1 0
   rw[hs10.fderiv_eq] at e2;dsimp only at e1 e2;linarith
def bZ (F Ft:E2→E3) (c:E3) (k:Fin 2) (y:E2):ℝ:=
 (bm (y 0))⁻¹*(if k=0 then (BE Ft 1 1 y-BE F 1 1 y)*inner ℝ (Ft y-c) (At Ft 0 y) -
  (BE Ft 0 1 y-BE F 0 1 y)*inner ℝ (Ft y-c) (At Ft 1 y)
 else -(BE Ft 0 1 y-BE F 0 1 y)*inner ℝ (Ft y-c) (At Ft 0 y)+
  (BE Ft 0 0 y-BE F 0 0 y)*inner ℝ (Ft y-c) (At Ft 1 y))
def c2 (F Ft:E2→E3) (c c':E3) (k:Fin 2) (y:E2):ℝ:=bZ F Ft c k y+bZ Ft F c' k y
lemma c3 {F Ft:E2→E3} (hF:bN F) (g7:bN Ft) (c:E3) (k:Fin 2) {y:E2} (hy:y∈aZ) :
 cA (bZ F Ft c k) y:=by
 have eR:cA (fun z:E2=>bm (z 0)) y:=ContDiffAt.comp (g:=bm) y (bv hy) (ar (x:=y) BZ 0)
 have hG:=eR.inv (bq hy).ne'
 have hd:=fun i j=>(ax (g7.1 y hy) (bQ g7 hy) i j).sub (ax (hF.1 y hy) (bQ hF hy) i j)
 have hw:=fun i=>((g7.1 y hy).sub (BW (c:=c))).inner ℝ (av (g7.1 y hy) i);fin_cases k
 · exact hG.mul (((hd 1 1).mul (hw 0)).sub ((hd 0 1).mul (hw 1)))
 · exact hG.mul (((hd 0 1).neg.mul (hw 0)).add ((hd 0 0).mul (hw 1)))
lemma c4 {F Ft:E2→E3} (hF:bN F) (g7:bN Ft) (c c':E3) (k:Fin 2) {y:E2} (hy:y∈aZ) :
 cA (c2 F Ft c c' k) y:=
 (c3 hF g7 c k hy).add (c3 g7 hF c' k hy)
lemma c5 {f g:E2→ℝ} {y:E2} (hf:dA f y) (hg:dA g y) (i:Fin 2) :
 fderiv ℝ (fun z=>f z+g z) y (qI i) =fderiv ℝ f y (qI i)+fderiv ℝ g y (qI i):=
 (aD (hf.fun_add hg) i).unique ((aD hf i).add (aD hg i))
lemma c6 {f g:E2→ℝ} {y:E2} (hf:dA f y) (hg:dA g y) (i:Fin 2) :
 fderiv ℝ (fun z=>f z*g z) y (qI i) =fderiv ℝ f y (qI i)*g y+f y*fderiv ℝ g y (qI i):=
 (aD (hf.fun_mul hg) i).unique (((aD hf i).mul (aD hg i)).congr_deriv (by simp))
lemma c7 {F Ft:E2→E3} (hF:bN F) (g7:bN Ft) (c:E3) {y:E2} (hy:y∈aZ) :
 fderiv ℝ (bZ F Ft c 0) y (Q0)+fderiv ℝ (bZ F Ft c 1) y (Q1) =
  (bm (y 0))⁻¹*((BE Ft 1 1 y-BE F 1 1 y)*bk (y 0)+(BE Ft 0 0 y-BE F 0 0 y)*bl (y 0)+
   inner ℝ (Ft y-c) (uN Ft y) *
    ((BE Ft 0 0 y-BE F 0 0 y)*(BE Ft 1 1 y-BE F 1 1 y) -(BE Ft 0 1 y-BE F 0 1 y)^2)):=by
 have ds:∀{G},bN G→∀ i j,dA (BE G i j) y:=fun hG i j =>
  (ax (hG.1 y hy) (bQ hG hy) i j).differentiableAt t0
 have dd:∀ i j,dA (fun z=>BE Ft i j z-BE F i j z) y:=fun i j=>(ds g7 i j).fun_sub (ds hF i j)
 have gv:=(g7.1 y hy).differentiableAt t0
 have dK:dA (fun z=>Ft z-c) y:=gv.sub (differentiableAt_const c)
 have dp:=fun i=>(av (g7.1 y hy) i).differentiableAt t0
 have dw:∀ i,dA (fun z=>inner ℝ (Ft z-c) (At Ft i z)) y:=fun i=>dK.inner ℝ (dp i)
 have eL:=(bq hy).ne';have gq:cA (fun t=>(bm t)⁻¹) (y 0):=(bv hy).inv eL;have gr:=bV (y:=y) gq
 have dI:=aH (x:=y) (gq.differentiableAt t0)
 have dJ:deriv (fun t=>(bm t)⁻¹) (y 0) =
  -(bm (y 0))⁻¹*(deriv bk (y 0)/(2*bk (y 0))+deriv bl (y 0)/(2*bl (y 0))):=by
  have hd:BQ (fun t=>(bm t)⁻¹) _ (y 0):=((bv hy).differentiableAt t0).hasDerivAt.inv eL
  rw[hd.deriv,← bw hy];field_simp[eL]
 have ps:∀{f g:E2→ℝ},dA f y→dA g y→∀ i,
  fderiv ℝ (fun z=>f z-g z) y (qI i) =fderiv ℝ f y (qI i)-fderiv ℝ g y (qI i):=
  fun hf hg i=>(aD (hf.fun_sub hg) i).unique ((aD hf i).sub (aD hg i))
 have pn:∀{f:E2→ℝ},dA f y→∀ i,fderiv ℝ (fun z=> -f z) y (qI i) = -fderiv ℝ f y (qI i):=
  fun hf i=>(aD hf.fun_neg i).unique (aD hf i).neg
 rcases bS g7 hy with ⟨gw,gx,gy,gz⟩;rcases g7.2 y hy with ⟨gl,gm,gn⟩
 have dL:∀ i,At (fun z=>Ft z-c) i y=At Ft i y:=fun i =>
  (aD dK i).unique ((aD gv i).sub_const c)
 have dM:=aE dK (dp 0) 0;rw[dL 0,gl,gw] at dM
 have dN:=aE dK (dp 0) 1;rw[dL 1,show inner ℝ (At Ft 1 y) (At Ft 0 y)=0 by rwa[iC],gy] at dN
 have dO:=aE dK (dp 1) 0;rw[dL 0,gm,gx] at dO;have dQ:=aE dK (dp 1) 1;rw[dL 1,gn,gz] at dQ
 simp only[inner_add_right,inner_smul_right] at dM dN dO dQ
 have dG:fderiv ℝ (fun z=>BE Ft 1 1 z-BE F 1 1 z) y (Q0) -
  fderiv ℝ (fun z=>BE Ft 0 1 z-BE F 0 1 z) y (Q1) =
  deriv bl (y 0)/(2*bl (y 0))*(BE Ft 1 1 y-BE F 1 1 y)+
  deriv bl (y 0)/(2*bk (y 0))*(BE Ft 0 0 y-BE F 0 0 y):=by
  rw[ps (ds g7 1 1) (ds hF 1 1) 0,ps (ds g7 0 1) (ds hF 0 1) 1]
  linarith[(bY g7 hy).1,(bY hF hy).1]
 have dH:fderiv ℝ (fun z=>BE Ft 0 0 z-BE F 0 0 z) y (Q1) -
  fderiv ℝ (fun z=>BE Ft 0 1 z-BE F 0 1 z) y (Q0) =
  (deriv bl (y 0)/(2*bl (y 0))-deriv bk (y 0)/(2*bk (y 0))) *(BE Ft 0 1 y-BE F 0 1 y):=by
  rw[ps (ds g7 0 0) (ds hF 0 0) 1,ps (ds g7 0 1) (ds hF 0 1) 0]
  linarith[(bY g7 hy).2,(bY hF hy).2]
 have dl:=(bW g7 hy).trans (bW hF hy).symm
 have gs:bZ F Ft c 0=fun z=>(bm (z 0))⁻¹ *
  ((BE Ft 1 1 z-BE F 1 1 z)*inner ℝ (Ft z-c) (At Ft 0 z) -
   (BE Ft 0 1 z-BE F 0 1 z)*inner ℝ (Ft z-c) (At Ft 1 z)):=rfl
 have gu:bZ F Ft c 1=fun z=>(bm (z 0))⁻¹ *
  (-(BE Ft 0 1 z-BE F 0 1 z)*inner ℝ (Ft z-c) (At Ft 0 z)+
   (BE Ft 0 0 z-BE F 0 0 z)*inner ℝ (Ft z-c) (At Ft 1 z)):=by
  ext z;simp[bZ]
 rw[gs,gu,c6 gr (((dd 1 1).fun_mul (dw 0)).fun_sub ((dd 0 1).fun_mul (dw 1))) 0,
  c6 gr (((dd 0 1).fun_neg.fun_mul (dw 0)).fun_add ((dd 0 0).fun_mul (dw 1))) 1,
  dI.1,dI.2,dJ,zero_mul,zero_add,
  ps ((dd 1 1).fun_mul (dw 0)) ((dd 0 1).fun_mul (dw 1)) 0,
  c5 ((dd 0 1).fun_neg.fun_mul (dw 0)) ((dd 0 0).fun_mul (dw 1)) 1,
  c6 (dd 1 1) (dw 0) 0,c6 (dd 0 1) (dw 1) 0,
  c6 (dd 0 1).fun_neg (dw 0) 1,c6 (dd 0 0) (dw 1) 1,
  pn (dd 0 1) 1,dM,dN,dO,dQ]
 linear_combination (bm (y 0))⁻¹*inner ℝ (Ft y-c) (At Ft 0 y)*dG+
  (bm (y 0))⁻¹*inner ℝ (Ft y-c) (At Ft 1 y)*dH+
  (bm (y 0))⁻¹*inner ℝ (Ft y-c) (uN Ft y)*dl
lemma c8 {F Ft:E2→E3} (hF:bN F) (g7:bN Ft) (c c':E3) {y:E2} (hy:y∈aZ) :
 fderiv ℝ (c2 F Ft c c' 0) y (Q0)+fderiv ℝ (c2 F Ft c c' 1) y (Q1) =
  -((-inner ℝ (F y-c') (uN F y))+(-inner ℝ (Ft y-c) (uN Ft y)))*(bm (y 0))⁻¹ *
   ((BE Ft 0 0 y-BE F 0 0 y)*(BE Ft 1 1 y-BE F 1 1 y) -(BE Ft 0 1 y-BE F 0 1 y)^2):=by
 unfold c2
 rw[c5 ((c3 hF g7 c 0 hy).differentiableAt t0) ((c3 g7 hF c' 0 hy).differentiableAt t0) 0,
  c5 ((c3 hF g7 c 1 hy).differentiableAt t0) ((c3 g7 hF c' 1 hy).differentiableAt t0) 1]
 linear_combination c7 hF g7 c hy+c7 g7 hF c' hy
lemma c9 (p:S2) {z:E2} (hz:z∈(xC p).target):ContMDiffAt R2 R2 ∞ (xC p).symm z:=
 (contMDiffOn_extChartAt_symm p).contMDiffAt ((oT p).mem_nhds hz)
lemma ca (p:S2) {q:S2} (hq:q∈(xC p).source):ContMDiffAt R2 R2 ∞ (xC p) q:=
 contMDiffAt_extChartAt' (by simpa [extChartAt_source] using hq)
lemma cb:Fact (Module.finrank ℝ (E3)=2+1):=⟨finrank_euclideanSpace_fin⟩
lemma cc (p:S2) {z:E2} (hz:z∈(xC p).target):Inj (mfderiv R2 R2 (xC p).symm z):=by
 have:=cb;let e:=xC p
 have h:=EventuallyEq.mfderiv_eq (I:=R2) (I':=R2)
  (mem_of_superset ((oT p).mem_nhds hz) fun _=>e.right_inv:e∘e.symm=ᶠ[nhds z] id)
 rw[CE z ((ca p (e.map_target hz)).mdifferentiableAt t0)
  ((c9 p hz).mdifferentiableAt t0),mfderiv_id] at h
 exact Function.LeftInverse.injective fun v=>congrArg (· v) h
lemma cd (p:S2) {q:S2} (hq:q∈(xC p).source):Inj (mfderiv R2 R2 (xC p) q):=by
 have:=cb;let e:=xC p
 have h:=EventuallyEq.mfderiv_eq (I:=R2) (I':=R2)
  (mem_of_superset ((oS p).mem_nhds hq) fun _=>e.left_inv:e.symm∘e=ᶠ[nhds q] id)
 rw[CE q ((c9 p (e.map_source hq)).mdifferentiableAt t0)
  ((ca p hq).mdifferentiableAt t0),mfderiv_id] at h
 exact Function.LeftInverse.injective fun v=>congrArg (· v) h
lemma ce {p:S2} {ψ:E2→S2} {z:E2} (hs:ψ z∈(xC p).source) (hψ:A2 ψ z) (hi:Inj (d2 ψ z)) :
 cA (xC p∘ψ) z∧Inj (fderiv ℝ (xC p∘ψ) z):=
 ⟨contMDiffAt_iff_contDiffAt.mp ((ca p hs).comp z hψ),by
  rw[← mfderiv_eq_fderiv,CE z ((ca p hs).mdifferentiableAt t0)
   (hψ.mdifferentiableAt t0)];exact (cd p hs).comp hi⟩
lemma cf {Φ:S2→E3} {ψ:E2→S2} {z:E2} (hΦ:A3 Φ (ψ z)) (hψ:A2 ψ z) (i:Fin 2) :
 At (Φ∘ψ) i z =d3 Φ (ψ z) (d2 ψ z (qI i)):=by
 have hc:=CE z (hΦ.mdifferentiableAt t0) (hψ.mdifferentiableAt t0)
 rw[mfderiv_eq_fderiv] at hc;exact congrArg (· (qI i)) hc
lemma cg {Φ:S2→E3} {ψ:E2→S2} {z:E2} (hΦ:A3 Φ (ψ z)) (hΦi:Inj (d3 Φ (ψ z)))
 (hψ:A2 ψ z) (hψi:Inj (d2 ψ z)) :
 Am (At (Φ∘ψ) 0 z) (At (Φ∘ψ) 1 z)≠0:=
 ah fun a b gU=>by
  rw[cf hΦ hψ 0,cf hΦ hψ 1] at gU;let e0:TangentSpace (R2) z:=Q0;let e1:TangentSpace (R2) z:=Q1
  have h0:a•e0+b•e1=0:=hψi (hΦi (by
   rw[map_add,map_smul,map_smul,map_add,map_smul,map_smul,map_zero,map_zero];exact gU))
  have hA:a•Q0+b•Q1=0:=h0
  exact ⟨by simpa [Q0,Q1] using congrArg (· 0) hA,by simpa [Q0,Q1] using congrArg (· 1) hA⟩
lemma ch {Φ:S2→E3} {p:S2} {z:E2} (hΦ:M3 Φ) (hz:z∈(xC p).target):cA (Φ∘(xC p).symm) z:=
 contMDiffAt_iff_contDiffAt.mp (hΦ.contMDiffAt.comp z (c9 p hz))
lemma cj:M3 (Bl:S2→E3):=
 have:=cb;contMDiff_coe_sphere
lemma ck:aV∈sphere (0:E3) 1:=
 mem_sphere_zero_iff_norm.mpr <|(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp[aV,aa,a4])
lemma cl:(univ:Set S2).Nonempty:=⟨⟨aV,ck⟩,trivial⟩
open Classical in
def cm (ι:S2→E3) (hr:range ι=aU) (y:E2):S2:=
 if hy:y∈aZ then (hr.symm▸bc hy:ba y∈range ι).choose
 else ⟨aV,ck⟩
lemma cn {ι:S2→E3} (hr:range ι=aU) {y:E2} (hy:y∈aZ):ι (cm ι hr y)=ba y:=by
 classical dsimp[cm];rw[dif_pos hy];exact (hr.symm▸bc hy:ba y∈range ι).choose_spec
lemma co {ι:S2→E3} (hι_sm:M3 ι) (hι_inj:Inj ι) (hι_imm:∀ p:S2,Inj (d3 ι p))
 (hr:range ι=aU) {y:E2} (hy:y∈aZ) :
 A2 (cm ι hr) y∧
 Inj (d2 (cm ι hr) y):=by
 have:=cb;set ψ₀:=cm ι hr;set p:=ψ₀ y;let e:=xC p;have fn:=xS p;have fo:=e.map_source fn
 let F:=ι∘e.symm;have hF:=ch hι_sm fo;set P0:=aS (At F 0 (e p)) (At F 1 (e p))
 rcases aT (hF.differentiableAt t0) (cg
  hι_sm.contMDiffAt (hι_imm _) (c9 p fo) (cc p fo)) with ⟨L,i5⟩
 have hg:cA (P0∘F) (e p):=P0.contDiff.contDiffAt.comp (e p) hF
 let ee:=hg.toOpenPartialHomeomorph (P0∘F) i5 t0;let gi:=hg.localInverse i5 t0
 have eT:F (e p)=ba y:=by simp[F,e.left_inv fn,p,ψ₀,cn hr hy]
 have hψc:ContinuousAt ψ₀ y:=((hι_sm.continuous.isClosedEmbedding
  hι_inj).isEmbedding.continuousOn_iff.mpr
  (ContinuousOn.congr (fun _ h=>(bi h).continuousAt.continuousWithinAt)
   fun _=>cn hr)).continuousAt (b4.mem_nhds hy)
 have gR:ψ₀=ᶠ[nhds y] fun z=>e.symm (gi (P0 (ba z))):=by
  filter_upwards [b4.mem_nhds hy,hψc.preimage_mem_nhds ((oS p).mem_nhds fn),
   (ContinuousAt.comp (g:=e) (f:=ψ₀) (ca p fn).continuousAt hψc).preimage_mem_nhds
    (ee.open_source.mem_nhds (hg.mem_toOpenPartialHomeomorph_source i5 t0))] with z h1 h2 h3
  have hi:gi (P0 (ba z))=e (ψ₀ z):=by
   rw[show P0 (ba z)=(P0∘F) (e (ψ₀ z)) by simp[F,e.left_inv h2,ψ₀,cn hr h1]]
   exact ee.left_inv h3
  rw[hi,e.left_inv h2]
 have hat:gi (P0 (ba y))∈e.target:=by
  rw[show gi (P0 (ba y))=e p by simpa [eT] using hg.localInverse_apply_image i5 t0];exact fo
 have i4:A2 ψ₀ y:=((c9 p hat).comp y
  (contMDiffAt_iff_contDiffAt.mpr ((show cA gi (P0 (ba y)) by
   simpa [eT] using hg.to_localInverse i5 t0).comp y
   (P0.contDiff.contDiffAt.comp y (bi hy))))).congr_of_eventuallyEq gR
 refine⟨i4,fun v w gV=>?_⟩
 have dD:ι∘ψ₀=ᶠ[nhds y] ba:=mem_of_superset (b4.mem_nhds hy) fun _=>cn hr
 have fg:mfderiv R2 R3 (ι∘ψ₀) y=fderiv ℝ ba y:=dD.mfderiv_eq.trans mfderiv_eq_fderiv
 rw[CE y (hι_sm.contMDiffAt.mdifferentiableAt t0) (i4.mdifferentiableAt t0)] at fg
 have h0:fderiv ℝ ba y (v-w)=0:=by
  rw[← fg];exact (map_sub _ v w).trans (sub_eq_zero.mpr (congrArg (d3 ι p) gV))
 have hd:=ai (bQ bO hy) ((aj (fderiv ℝ ba y) (v-w)).symm.trans h0)
 exact sub_eq_zero.mp (a5 hd.1 hd.2)
lemma cp {ι:S2→E3} (hι_inj:Inj ι) (hr:range ι=aU) {y:E2} (hy:y∈aZ) (k:ℤ) :
 cm ι hr (y+((k:ℝ)*(2*π))•Q1)=cm ι hr y:=
 hι_inj ((cn hr (by simpa [aZ] using hy)).trans ((bd y k).trans (cn hr hy).symm))
lemma cq {ι φ:S2→E3} (hι_sm:M3 ι) (hι_inj:Inj ι) (hι_imm:∀ p:S2,Inj (d3 ι p))
 (hr:range ι=aU) (hφ_sm:M3 φ)
 (dh:∀(p:S2) (v w:TangentSpace (R2) p),@inner ℝ E3 _ (d3 φ p v) (d3 φ p w) =
  @inner ℝ E3 _ (d3 ι p v) (d3 ι p w)) :
 bN (φ∘cm ι hr):=
 ⟨fun y hy=>contMDiffAt_iff_contDiffAt.mp
  (hφ_sm.contMDiffAt.comp y (co hι_sm hι_inj hι_imm hr hy).1),fun y hy=>by
  have hψ:=(co hι_sm hι_inj hι_imm hr hy).1
  have gR:ι∘cm ι hr=ᶠ[nhds y] ba:=mem_of_superset (b4.mem_nhds hy) fun _=>cn hr
  have eqm:∀ i j,inner ℝ (At (φ∘cm ι hr) i y) (At (φ∘cm ι hr) j y) =
   inner ℝ (At ba i y) (At ba j y):=fun i j=>by
   rw[← ay gR i,← ay gR j,cf hφ_sm.contMDiffAt hψ i,
    cf hφ_sm.contMDiffAt hψ j,cf hι_sm.contMDiffAt hψ i,
    cf hι_sm.contMDiffAt hψ j];exact dh _ _ _
  simpa only [eqm] using bE hy⟩
def ct (ψ:E2→S2) (z:E2):ℝ:=
 inner ℝ (ψ z:E3) (Am (At (Bl∘ψ) 0 z) (At (Bl∘ψ) 1 z))
open Classical in
def cu (t:ℝ):ℝ:=if 0<t then 1 else -1
lemma cv {ψ:E2→S2} {z:E2} (hψ:A2 ψ z) (hψi:Inj (d2 ψ z)):ct ψ z≠0:=by
 have:=cb;let G:E2→E3:=Bl∘ψ
 have hG:=(contMDiffAt_iff_contDiffAt.mp (cj.contMDiffAt.comp z hψ)).differentiableAt t0
 have hc:=cg cj.contMDiffAt (injective_mvfderiv_subtypeVal_sphere (ψ z)) hψ hψi
 have ho:∀ i,inner ℝ (ψ z:E3) (At G i z)=0:=fun i=>by
  have h:=aE hG hG i
  rw[show (fun w=>inner ℝ (G w) (G w))=fun _=>1 by ext;simp[G],
   fderiv_const_apply,zero_apply] at h
  have:0=inner ℝ (At G i z) (ψ z:E3)+ inner ℝ (ψ z:E3) (At G i z):=h
  linarith[iC (At G i z) (ψ z:E3)]
 have fb:inner ℝ (uN G z) (Am (At G 0 z) (At G 1 z)) =
  ‖Am (At G 0 z) (At G 1 z)‖:=by
  rw[uN,Aa,real_inner_smul_left,iS,sq,inv_mul_cancel_left₀ (nZ hc)]
 rcases an hc (by rw[iC];exact ap G 0 z) (by rw[iC];exact ap G 1 z) (ao hc)
  (ho 0) (ho 1) (by simp) with h|h<;>
  simp[ct,G,h,fb,nZ hc]
def cw (φ:S2→E3) (p:S2):E3:=cu (ct (xC p).symm (xC p p))•uN (φ∘(xC p).symm) (xC p p)
lemma cx {φ:S2→E3} (hφ:M3 φ) {ψ:E2→S2} {z:E2} (hψ:A2 ψ z) (hψi:Inj (d2 ψ z)) :
 cu (ct ψ z)•uN (φ∘ψ) z=cw φ (ψ z):=by
 set p:=ψ z;let e:=xC p;have fn:=xS p;have fo:=e.map_source fn;rcases ce fn hψ hψi with ⟨hτ,hτi⟩
 have dτ:=hτ.differentiableAt t0;set d:=(fderiv ℝ (e∘ψ) z).det;have hd:d≠0:=by
  rcases aQ hτi with ⟨L,hL⟩
  exact right_ne_zero_of_mul_eq_one (a:=LinearMap.det L.symm.toLinearMap) (by
   change _*LinearMap.det (fderiv ℝ (e∘ψ) z).toLinearMap=1
   have gd:L.symm.toLinearMap.comp L.toLinearMap=LinearMap.id:=by ext;simp
   rw[← hL];exact (LinearMap.det_comp L.symm.toLinearMap L.toLinearMap).symm.trans
    (by rw[gd,LinearMap.det_id]))
 have gR:ψ=ᶠ[nhds z] e.symm∘(e∘ψ):=
  mem_of_superset (hψ.continuousAt.preimage_mem_nhds ((oS p).mem_nhds fn))
   fun _ hw=>(e.left_inv hw).symm
 have fh:ct ψ z=d*ct e.symm (e p):=by
  have hi:(Bl∘ψ)=ᶠ[nhds z] ((Bl:S2→E3)∘e.symm)∘(e∘ψ):=
   gR.mono fun _=>congrArg Bl
  rw[ct,ay hi 0,ay hi 1,
   aK (F:=(Bl:S2→E3)∘e.symm) ((ch cj fo).differentiableAt t0) dτ,inner_smul_right]
  dsimp[ct,p,d];congr 2;exact congrArg Bl (e.left_inv fn).symm
 have fi:=cv (c9 p fo) (cc p fo)
 rw[az (gR.mono fun _=>congrArg φ:φ∘ψ=ᶠ[nhds z] (φ∘e.symm)∘(e∘ψ)),
  aL (F:=φ∘e.symm) ((ch hφ fo).differentiableAt t0) dτ,
  smul_smul,cw]
 congr 1;change cu (ct ψ z)*(|d|⁻¹*d)=_;simp only[cu,fh]
 rcases lt_or_gt_of_ne hd with h1|h1<;>rcases lt_or_gt_of_ne fi with h2|h2
 · rw[abs_of_neg h1,if_pos (mul_pos_of_neg_of_neg h1 h2),if_neg h2.not_gt];field_simp[hd]
 · rw[abs_of_neg h1,if_neg (mul_neg_of_neg_of_pos h1 h2).not_gt,if_pos h2];field_simp[hd]
 · rw[abs_of_pos h1,if_neg (mul_neg_of_pos_of_neg h1 h2).not_gt,if_neg h2.not_gt];field_simp[hd]
 · rw[abs_of_pos h1,if_pos (mul_pos h1 h2),if_pos h2];field_simp[hd]
lemma cy {ι φ:S2→E3} (hι_sm:M3 ι) (hι_inj:Inj ι) (hι_imm:∀ p:S2,Inj (d3 ι p))
 (hr:range ι=aU) (hφ:M3 φ)
 (hφi:∀ p:S2,Inj (d3 φ p)) :
 ∃ N:S2→E3,M3 N∧(∀ p,‖N p‖=1)∧
  (∀ p z,z∈(xC p).target→∀ i,inner ℝ (N ((xC p).symm z)) (At (φ∘(xC p).symm) i z)=0)∧
  (∀ y∈aZ,N (cm ι hr y)=uN (φ∘cm ι hr) y):=by
 have fl:∀{ψ:E2→S2} {z},A2 ψ z→ContinuousAt (ct ψ) z:=fun hψ=>by
  have hG:=contMDiffAt_iff_contDiffAt.mp (cj.contMDiffAt.comp _ hψ)
  exact (hG.inner ℝ (au (av hG 0) (av hG 1))).continuousAt
 have em:M3 (cw φ):=fun p=>by
  let e:=xC p;have fn:=xS p;have fo:=e.map_source fn
  have fj:∀ᶠ z in nhds (e p),cu (ct e.symm z)=cu (ct e.symm (e p)):=by
   rcases lt_or_gt_of_ne (cv (c9 p fo) (cc p fo)) with h|h
   · exact ((fl (c9 p fo)).eventually (gt_mem_nhds h)).mono
      fun _ hz=>by dsimp[cu];rw[if_neg hz.not_gt,if_neg h.not_gt]
   · exact ((fl (c9 p fo)).eventually (lt_mem_nhds h)).mono
      fun _ hz=>by dsimp[cu];rw[if_pos hz,if_pos h]
  have fk:=(ca p fn).continuousAt
  refine((contMDiffAt_iff_contDiffAt.mpr ((BW (c:=cu (ct e.symm (e p)))).smul
   (aw (ch hφ fo) (cg hφ.contMDiffAt (hφi _) (c9 p fo) (cc p fo))))).comp p
   (ca p fn)).congr_of_eventuallyEq ?_
  filter_upwards [(oS p).mem_nhds fn,fk.preimage_mem_nhds ((oT p).mem_nhds fo),
   fk.preimage_mem_nhds fj] with q h1 h2 h3
  change cw φ q=cu _•_;rw[← h3,cx hφ (c9 p h2) (cc p h2),e.left_inv h1]
 have s1:∀ t,|cu t|=1∧cu t*cu t=1:=fun t=>by unfold cu;split_ifs<;>norm_num
 set ψ₀:=cm ι hr;set s₀:=cu (ct ψ₀ (a3 (π/2) 0))
 refine⟨fun p=>s₀•cw φ p,(contMDiff_const (I:=R2) (I':=𝓘(ℝ,ℝ)) (c:=s₀)).smul em,
  fun p=>?_,fun p z hz i=>?_,fun y hy=>?_⟩
 · have fo:=(xC p).map_source (mem_extChartAt_source p)
   dsimp only[cw];rw[smul_smul,norm_smul,ao (cg hφ.contMDiffAt
    (hφi _) (c9 p fo) (cc p fo)),Real.norm_eq_abs,abs_mul,
    (s1 _).1,(s1 _).1,mul_one,mul_one]
 · dsimp only
   rw[← cx hφ (c9 p hz) (cc p hz),smul_smul,real_inner_smul_left,iC,ap,mul_zero]
 · dsimp only;rcases co hι_sm hι_inj hι_imm hr hy with ⟨i4,hi⟩
   have hne:∀ w∈aZ,ct ψ₀ w≠0:=fun w hw =>
    let ⟨a,b⟩:=co hι_sm hι_inj hι_imm hr hw;cv a b
   have hco:BN (ct ψ₀) aZ:=fun w hw =>
    (fl (co hι_sm hι_inj hι_imm hr hw).1).continuousWithinAt
   have gS:cu (ct ψ₀ y)=s₀:=by
    rcases lt_or_gt_of_ne (hne _ b6) with h|h
    · have:=neg_pos.mp (b8 hco.neg (fun w hw=>neg_ne_zero.mpr (hne w hw))
       b6 (neg_pos.mpr h) hy);simp[s₀,cu,h.not_gt,this.not_gt]
    · simp[s₀,cu,h,b8 hco hne b6 h hy]
   rw[← cx hφ i4 hi,smul_smul,gS,(s1 _).2,one_smul]
lemma cB {ι φ N:S2→E3} (hι_sm:M3 ι) (hι_inj:Inj ι) (hι_imm:∀ p:S2,Inj (d3 ι p))
 (hr:range ι=aU) (hφ:M3 φ)
 (hφi:∀ p:S2,Inj (d3 φ p))
 (g7:bN (φ∘cm ι hr)) (hN:M3 N)
 (gb:∀ y∈aZ,N (cm ι hr y)=uN (φ∘cm ι hr) y) :
 ∃ M:ℝ,0≤M∧∀ y∈aZ,∀ i j,
  |BE (φ∘cm ι hr) i j y| ≤M*‖At (φ∘cm ι hr) i y‖*‖At (φ∘cm ι hr) j y‖:=by
 have:=cb;set ψ₀:=cm ι hr;set Ft:=φ∘ψ₀
 have loc:∀ p:S2,∃ O:Set S2,IsOpen O∧p∈O∧∃ M:ℝ,0≤M∧
  ∀ y∈aZ,ψ₀ y∈O→∀ i j,|BE Ft i j y| ≤M*‖At Ft i y‖*‖At Ft j y‖:=by
  intro p;let e:=xC p;let F:=φ∘e.symm;let G:=N∘e.symm;have fn:=xS p;have fo:=e.map_source fn
  rcases(isCompact_sphere (0:E2) 1).exists_isMinOn ⟨Q0,by simp⟩
   (fderiv ℝ F (e p)).continuous.norm.continuousOn with ⟨ua,hua,dr⟩
  set c:=‖fderiv ℝ F (e p) ua‖;have hc:0<c:=norm_pos_iff.mpr fun h0=>by
   have hd:=ai (cg hφ.contMDiffAt (hφi _) (c9 p fo) (cc p fo))
    ((aj (fderiv ℝ F (e p)) ua).symm.trans h0)
   have:ua=0:=a5 hd.1 hd.2;simpa [this] using mem_sphere_zero_iff_norm.mp hua
  set K:=‖fderiv ℝ G (e p)‖+1
  have eH:ContinuousAt (fun z=>fderiv ℝ F z-fderiv ℝ F (e p)) (e p):=
   ((ch hφ fo).fderiv_right t2).continuousAt.sub continuousAt_const
  have eI:ContinuousAt (fderiv ℝ G) (e p):=((ch hN fo).fderiv_right t2).continuousAt
  rcases Metric.eventually_nhds_iff.mp (inter_mem ((oT p).mem_nhds fo) (inter_mem
   (eH.norm.eventually (gt_mem_nhds (show ‖fderiv ℝ F (e p)-fderiv ℝ F (e p)‖<c/2
    by rw[sub_self,norm_zero];exact half_pos hc)))
   (eI.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ G (e p)‖))))) with ⟨r,fL,fM⟩
  have hO:IsOpen (e.source∩e ⁻¹' ball (e p) r):=
   (cX p).isOpen_inter_preimage (oS p) (isOpen_ball (x:=e p))
  have hpo:e p∈ball (e p) r:=mem_ball_self fL;have hK0:0≤K:=add_nonneg (norm_nonneg _) zero_le_one
  refine⟨_,hO,⟨fn,hpo⟩,K/(c/2),div_nonneg hK0 (half_pos hc).le,fun y hy fv i j=>?_⟩
  rcases fM fv.2 with ⟨fu,eJ,eK⟩;have hψ:=co hι_sm hι_inj hι_imm hr hy
  have hτ:=(ce fv.1 hψ.1 hψ.2).1.differentiableAt t0
  have gR:ψ₀=ᶠ[nhds y] e.symm∘(e∘ψ₀):=
   mem_of_superset (hψ.1.continuousAt.preimage_mem_nhds (hO.mem_nhds fv)) fun _ h=>(e.left_inv
    h.1).symm
  set u:=fderiv ℝ (e∘ψ₀) y (qI i)
  have i6:At Ft i y=fderiv ℝ F (e (ψ₀ y)) u:=
   (ay (F:=Ft) (G:=F∘(e∘ψ₀)) (gR.mono fun _=>congrArg φ) i).trans
    (congrArg (· (qI i)) (fderiv_comp y ((ch hφ fu).differentiableAt t0) hτ))
  have i7:At (uN Ft) i y=fderiv ℝ G (e (ψ₀ y)) u:=
   (ay (G:=G∘(e∘ψ₀)) (mem_of_superset
    (inter_mem (b4.mem_nhds hy) gR) fun w ⟨h1,h2⟩ =>
     (gb w h1).symm.trans (congrArg N h2)) i).trans
    (congrArg (· (qI i)) (fderiv_comp y ((ch hN fu).differentiableAt t0) hτ))
  have dt:c/2*‖u‖≤‖fderiv ℝ F (e (ψ₀ y)) u‖:=by
   by_cases hu:u=0;· simp[hu]
   have h8:=norm_pos_iff.mpr hu
   have hm:c≤‖fderiv ℝ F (e p) (‖u‖⁻¹•u)‖:=dr (mem_sphere_zero_iff_norm.mpr
    (by simp[norm_smul,inv_mul_cancel₀ h8.ne']))
   rw[map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,← div_eq_inv_mul,le_div_iff₀ h8] at hm
   have hd:‖fderiv ℝ F (e (ψ₀ y)) u-fderiv ℝ F (e p) u‖≤c/2*‖u‖:=
    (le_opNorm (fderiv ℝ F (e (ψ₀ y))-fderiv ℝ F (e p)) u).trans (mR eJ.le h8.le)
   linarith[norm_sub_rev (fderiv ℝ F (e p) u) (fderiv ℝ F (e (ψ₀ y)) u),
    norm_sub_norm_le (fderiv ℝ F (e p) u) (fderiv ℝ F (e (ψ₀ y)) u)]
  have gO:‖At (uN Ft) i y‖≤K/(c/2)*‖At Ft i y‖:=by
   rw[i7,i6,div_mul_eq_mul_div,le_div_iff₀ (half_pos hc)]
   have hg:=(le_opNorm (fderiv ℝ G (e (ψ₀ y))) u).trans (mR eK.le (norm_nonneg u));nlinarith
  rw[← abs_neg,← bT g7 hy i j]
  exact (abs_real_inner_le_norm _ _).trans ((mL gO (norm_nonneg _)).trans_eq (by ring))
 choose O hO hpO M hM hb using loc
 rcases isCompact_univ.elim_finite_subcover O hO (fun p _=>mem_iUnion.mpr ⟨p,hpO p⟩) with ⟨fs,hfs⟩
 refine⟨∑ q∈fs,M q,Finset.sum_nonneg fun q _=>hM q,fun y hy i j=>?_⟩
 rcases mem_iUnion₂.mp (hfs (mem_univ (ψ₀ y))) with ⟨q,hq,hyq⟩
 exact (hb q y hy hyq i j).trans (mR (mR
  (Finset.single_le_sum (fun r _=>hM r) hq) (norm_nonneg _)) (norm_nonneg _))
lemma cC {g g':ℝ→ℝ} {a:ℝ} (dr:IsLocalMin g 0) (hd:∀ᶠ t in nhds 0,BQ g (g' t) t)
 (hg0:g' 0=0) (gN:BQ g' a 0):0≤a:=by
 by_contra ha;have eo:∀ᶠ t in nhdsWithin 0 {0}ᶜ,t⁻¹*(g' t-g' 0)<0:=by
  simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp gN).eventually (gt_mem_nhds
   (lt_of_not_ge ha))
 have hlt:=eventually_nhdsWithin_iff.mp eo
 rcases Metric.eventually_nhds_iff.mp (dr.and (hd.and hlt)) with ⟨δ,hδ,hb⟩
 have hi:∀ t∈Icc 0 (δ/2),dist t 0<δ:=fun t ht=>by
  rw[dist_eq,sub_zero,abs_of_nonneg ht.1];linarith[ht.2]
 rcases exists_deriv_eq_slope g (half_pos hδ)
  (fun t ht=>(hb (hi t ht)).2.1.continuousAt.continuousWithinAt)
  (fun t ht=>(hb (hi t ⟨ht.1.le,ht.2.le⟩)).2.1.differentiableAt.differentiableWithinAt)
  with ⟨c,hc,gA⟩
 have hc':=hi c ⟨hc.1.le,hc.2.le⟩;have gB:c⁻¹*g' c<0:=by simpa [hg0] using (hb hc').2.2 hc.1.ne'
 have hn:=mul_lt_mul_of_pos_left gB hc.1
 rw[← mul_assoc,mul_inv_cancel₀ hc.1.ne',one_mul,mul_zero,← (hb hc').2.1.deriv,gA,sub_zero] at hn
 linarith[div_nonneg (sub_nonneg.mpr (hb (hi (δ/2) ⟨(half_pos hδ).le,le_rfl⟩)).1) (half_pos
  hδ).le]
lemma cD:Continuous (fun p:ℝ × ℝ=>a3 p.1 p.2):=
 (CD (Fin 2) ℝ).symm.continuous.comp
  (continuous_pi fun i=>by fin_cases i;exacts [continuous_fst,continuous_snd])
lemma cE (t:ℝ):∃ k:ℤ,0≤t+k*(2*π)∧t+k*(2*π)<2*π:=by
 have hp:0<2*π:=by linarith[pi_pos]
 refine⟨-Int.floor (t/(2*π)),?_,?_⟩<;>push_cast
 · linarith[(le_div_iff₀ hp).mp (Int.floor_le (t/(2*π)))]
 · linarith[(div_lt_iff₀ hp).mp (Int.lt_floor_add_one (t/(2*π)))]
lemma cF {f:E2→ℝ} (gE:BN f aZ) (gG:∀ y∈aZ,∀ k:ℤ,f (y+((k:ℝ)*(2*π))•Q1)=f y)
 (gH:∀ y∈b3,0≤f y) {y:E2} (hy:y∈aZ):0≤f y:=by
 rcases cE (y 1) with ⟨k,h0,h1⟩;rw[← gG y hy k];set z:=y+((k:ℝ)*(2*π))•Q1
 have gC:z∈aZ:=by simpa [z,aZ] using hy
 have gD:z 1=y 1+k*(2*π):=by simp[z]
 rcases eq_or_lt_of_le (gD▸h0:0≤z 1) with he|hpos
 · have hA:Tendsto (fun n:ℕ=>π/((n:ℝ)+2)) atTop (nhds 0):=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
   have ht:Tendsto (fun n:ℕ =>
    z+(π/((n:ℝ)+2))•Q1) atTop (nhds z):=by
    simpa using (hA.smul_const (Q1)).const_add z
   refine ge_of_tendsto ((gE.continuousAt (b4.mem_nhds gC)).tendsto.comp ht)
    (Bm fun n=>gH _ ⟨by simpa [aZ] using gC,
     by simp[← he];exact div_pos pi_pos (by positivity),by
      simp[← he];linarith[div_le_self pi_pos.le
       (by linarith[Nat.cast_nonneg (α:=ℝ) n]:(1:ℝ)≤n+2),pi_pos]⟩)
 · exact gH z ⟨gC,hpos,gD▸h1⟩
lemma cG:volume {y:E2|y 1=0}=0:=by
 let e:=(MeasurableEquiv.toLp 2 (Fin 2→ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α:=ℝ))
 have mp:MeasurePreserving e volume volume:=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_toLp (Fin 2)).symm
 have gS : {y:E2|y 1=0}=e ⁻¹' (univ×ˢ{(0:ℝ)}):=by ext y;simp[e]
 rw[gS,
  mp.measure_preimage (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
  Measure.volume_eq_prod,Measure.prod_prod,Real.volume_singleton,mul_zero]
lemma cH :
 ∫⁻ u:E2 in ball 0 1,ENNReal.ofReal ((√(1-‖u‖^2))⁻¹) =ENNReal.ofReal (2*π):=by
 let P:E2→E2:=fun w=>a3 (sin (w 0)*cos (w 1)) (sin (w 0)*sin (w 1))
 let R:Set (E2):={w|w 0∈Ioo 0 (π/2)∧w 1∈Ioo 0 (2*π)}
 have eE:IsOpen R:=(isOpen_Ioo.preimage (eP 0).continuous).inter
  (isOpen_Ioo.preimage (eP 1).continuous)
 have ej:ContDiff ℝ ∞ P:=by
  have c:∀ k:Fin 2,ContDiff ℝ ∞ (fun w:E2=>w k):=fun k=>(BU k:E2→L[ℝ] ℝ).contDiff
  change ContDiff ℝ ∞ ((CD (Fin 2) ℝ).symm∘_)
  refine(CD (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i=>?_)
  fin_cases i
  · exact (contDiff_sin.comp (c 0)).mul (contDiff_cos.comp (c 1))
  · exact (contDiff_sin.comp (c 0)).mul (contDiff_sin.comp (c 1))
 have hpi:=pi_pos;have hn:∀ w,‖P w‖^2=sin (w 0)^2:=fun w=>by
  rw[ab];dsimp[P,a3];linear_combination sin (w 0)^2*cQ (w 1)
 have gc:∀{w:E2},w∈R→0<sin (w 0):=fun hw =>
  CU hw.1.1 (by linarith[hw.1.2])
 have hPi:InjOn P R:=fun a ha b hb h=>by
  have hs:=(sq_eq_sq₀ (gc ha).le (gc hb).le).mp
   ((hn a).symm.trans ((congrArg (‖·‖^2) h).trans (hn b)))
  exact a5 (strictMonoOn_sin.injOn ⟨by linarith[ha.1.1],ha.1.2.le⟩
   ⟨by linarith[hb.1.1],hb.1.2.le⟩ hs)
   (be (mul_left_cancel₀ (gc ha).ne' (by simpa [P,a3,hs] using congrArg (· 0) h))
    (mul_left_cancel₀ (gc ha).ne' (by simpa [P,a3,hs] using congrArg (· 1) h))
    (abs_lt.mpr ⟨by linarith[ha.2.1,hb.2.2],by linarith[ha.2.2,hb.2.1]⟩))
 have hae:(P '' R:Set (E2)) =ᵐ[volume] ball 0 1:=by
  refine ae_eq_set.mpr ⟨measure_mono_null (fun _ ⟨⟨w,hw,gZ⟩,h2⟩ =>
   h2 ?_) measure_empty,
   measure_mono_null ?_ cG⟩
  · rw[← gZ,mem_ball_zero_iff]
    have:sin (w 0)<1:=sin_pi_div_two▸strictMonoOn_sin
     ⟨by linarith[hw.1.1],hw.1.2.le⟩ ⟨by linarith,le_rfl⟩ hw.1.2
    nlinarith[hn w,norm_nonneg (P w),gc hw]
  · intro u ⟨hu,h8⟩;by_contra hu1;rw[mem_ball_zero_iff] at hu
    have fL:0<‖u‖:=norm_pos_iff.mpr fun h0=>hu1 (by simp[h0])
    rcases bg (a:=u 0/‖u‖) (b:=u 1/‖u‖) (by field_simp[fL.ne'];linarith[ab u]) with ⟨α0,g0,hs0⟩
    rcases cE α0 with ⟨k,hk0,hk1⟩;have hc:=(cos_add_int_mul_two_pi α0 k).trans g0
    have hs:=(sin_add_int_mul_two_pi α0 k).trans hs0;have f6:=sin_arcsin (by linarith) hu.le
    exact h8 ⟨a3 (arcsin ‖u‖) (α0+k*(2*π)),
     ⟨⟨arcsin_pos.mpr fL,arcsin_lt_pi_div_two.mpr hu⟩,
      CI hk0 fun h=>hu1 ((div_eq_zero_iff.mp
       (by rw[← hs,show α0+k*(2*π)=0 from h.symm,sin_zero])).resolve_right fL.ne'),hk1⟩,
     a5 (by simp[P,a3,f6,hc,mul_div_cancel₀ _ fL.ne'])
      (by simp[P,a3,f6,hs,mul_div_cancel₀ _ fL.ne'])⟩
 have dP:=fun w=>(ej.contDiffAt (x:=w)).differentiableAt t0
 rw[← setLIntegral_congr hae,
  lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
   eE.measurableSet (fun w _=>(dP w).hasFDerivAt.hasFDerivWithinAt) hPi,
  setLIntegral_congr_fun eE.measurableSet fun w hw=>by
   have pj:∀ i (k:Fin 2),BQ (fun t:ℝ=>P (w+t•qI i) k) (fderiv ℝ P w (qI i) k) 0:=fun i k =>
    (BU k:E2→L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 (aD (dP w) i)
   have dl:(fderiv ℝ P w).det=sin (w 0)*cos (w 0):=by
    change LinearMap.det (fderiv ℝ P w).toLinearMap=_
    rw[aJ,(pj 0 0).unique (by simpa [P,a3] using (bA (CS (w 0))).mul_const _),
     (pj 0 1).unique (by simpa [P,a3] using (bA (CS (w 0))).mul_const _),
     (pj 1 0).unique (by simpa [P,a3] using (bA (CT (w 1))).const_mul _),
     (pj 1 1).unique (by simpa [P,a3] using (bA (CS (w 1))).const_mul _)]
    linear_combination sin (w 0)*cos (w 0)*cQ (w 1)
   have fe:=cos_pos_of_mem_Ioo ⟨by linarith[hw.1.1],hw.1.2⟩
   rw[← ENNReal.ofReal_mul (abs_nonneg _),dl,abs_of_pos (mul_pos (gc hw) fe),hn,
    show 1-sin (w 0)^2=cos (w 0)^2 by linarith[sQ (w 0)],
    sqrt_sq fe.le,mul_inv_cancel_right₀ fe.ne'],
  bL _ continuous_sin.measurable.ennreal_ofReal 0 (π/2) 0 (2*π),
  ← ofReal_integral_eq_lintegral_ofReal
   (continuous_sin.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
   ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ =>
    (CU hθ.1 (by linarith[hθ.2])).le),
  ← integral_Ioc_eq_integral_Ioo,
  ← integral_of_le (by linarith),integral_sin]
 simp
lemma cI (G:E2→E3) (v:E2) (i:Fin 2) (w:E2):At (fun u=>G (u+v)) i w=At G i (w+v):=by
 have hd:BR (fun u:E2=>u+v) (ContinuousLinearMap.id ℝ (E2)) w:=(hasFDerivAt_id
  w).add_const v
 by_cases hG:dA G (w+v)
 · change fderiv ℝ (G∘fun u=>u+v) w _=_
   rw[fderiv_comp w hG hd.differentiableAt,hd.fderiv];rfl
 · have hGs : ¬dA (fun u=>G (u+v)) w:=fun h=>hG<|by
    simpa [Function.comp_def] using DifferentiableAt.comp (w+v) (g:=fun u=>G (u+v))
     (f:=fun u=>u-v) (by simpa using h) ((hasFDerivAt_id _).sub_const v).differentiableAt
   simp[At,fderiv_zero_of_not_differentiableAt hG,fderiv_zero_of_not_differentiableAt hGs]
lemma cJ (G:E2→E3) (v w:E2):uN (fun u=>G (u+v)) w=uN G (w+v):=by
 simp only[uN,Aa,cI]
lemma cK (G:E2→E3) (v:E2) (i j:Fin 2) (w:E2) :
 BE (fun u=>G (u+v)) i j w=BE G i j (w+v):=by
 rw[BE,show Aa=uN from rfl,show At (fun u=>G (u+v)) j=fun u=>At G j (u+v) from
  funext (cI G v j),cI,cJ];rfl
lemma cL {ι φ N:S2→E3} (hι_inj:Inj ι) (hr:range ι=aU) (hφ:M3 φ) (hφi:∀ p:S2,Inj (d3 φ p))
 (g7:bN (φ∘cm ι hr))
 (db:∀ p,‖N p‖=1)
 (de:∀ p z,z∈(xC p).target→∀ i,inner ℝ (N ((xC p).symm z)) (At (φ∘(xC p).symm) i z)=0)
 (dg:∀ y∈aZ,N (cm ι hr y)=uN (φ∘cm ι hr) y)
 (da:∀ y∈aZ,0<BE (φ∘cm ι hr) 0 0 y)
 (pN pS:S2) (i7:ι pN=aV) (i8:ι pS=aW) :
 ∀ y∈aZ,0≤ -inner ℝ (φ (cm ι hr y)-φ pN) (uN (φ∘cm ι hr) y):=by
 set ψ₀:=cm ι hr;set Ft:=φ∘ψ₀;set ν:=uN Ft;have hνc:∀{y},y∈aZ→cA ν y:=fun hy =>
  aw (g7.1 _ hy) (bQ g7 hy)
 classical
 let eg:Finset (E3):={N pN,-N pN,N pS,-N pS}
 have dr:∀ e:E3,‖e‖=1→e∉eg→
  ∃ y∈aZ,0≤y 1∧y 1<2*π∧ν y=e∧∀ q,inner ℝ (Ft y) e≤ inner ℝ (φ q) e:=fun e hen heb=>by
  have:=cb
  rcases isCompact_univ.exists_isMinOn cl
   (show Continuous fun q:S2=>inner ℝ (φ q) e from
    hφ.continuous.inner Be).continuousOn with ⟨q0,_,hq0⟩
  have hm:∀ q,inner ℝ (φ q0) e≤ inner ℝ (φ q) e:=fun q=>hq0 trivial;let ec:=xC q0
  have fp:=xS q0;have fq:=ec.map_source fp
  have gI:∀ i,inner ℝ e (At (φ∘ec.symm) i (ec q0))=0:=fun i=>by
   let γ:ℝ→ℝ:=fun t=>inner ℝ ((φ∘ec.symm) (ec q0+t•qI i)) e
   have gK:IsLocalMin γ 0:=Bm fun t=>by
    simpa [γ,ec.left_inv fp] using hm (ec.symm (ec q0+t•qI i))
   rw[iC];exact gK.hasDerivAt_eq_zero
    (((aD ((ch hφ fq).differentiableAt t0) i).inner ℝ
     (hasDerivAt_const (0:ℝ) e)).congr_deriv (by simp[At,ec]))
  have gJ:=an (cg hφ.contMDiffAt (hφi _) (c9 q0 fq) (cc q0 fq))
   (by have:=de q0 (ec q0) fq 0;rwa[ec.left_inv fp] at this)
   (by have:=de q0 (ec q0) fq 1;rwa[ec.left_inv fp] at this)
   (db q0) (gI 0) (gI 1) hen
  rcases bh (show ι q0∈aU from hr▸⟨q0,rfl⟩)
   (fun h=>heb (by rcases gJ with rfl|rfl<;>simp[eg,hι_inj (h.trans i7.symm)]))
   (fun h=>heb (by rcases gJ with rfl|rfl<;>simp[eg,hι_inj (h.trans i8.symm)]))
   with ⟨y0,hy0,hyq⟩
  have el:ψ₀ y0=q0:=hι_inj ((cn hr hy0).trans hyq);rcases cE (y0 1) with ⟨k,hk0,hk1⟩
  set y:=y0+((k:ℝ)*(2*π))•Q1;have hy:y∈aZ:=by simpa [y,aZ] using hy0
  have hψe:ψ₀ y=q0:=(cp hι_inj hr hy0 k).trans el
  refine⟨y,hy,by simpa [y] using hk0,by simpa [y] using hk1,
   ?_,fun q=>by simpa [Ft,hψe] using hm q⟩
  rcases(show e=ν y∨e= -ν y by rwa[← hψe,dg y hy] at gJ) with h|h
  · exact h.symm
  exfalso;let g':ℝ→ℝ:=fun t=>inner ℝ (At Ft 0 (y+t•Q0)) e
  have hd:∀ᶠ t in nhds (0:ℝ),BQ (fun s=>inner ℝ (Ft (y+s•Q0)) e) (g' t) t:=by
   have gL:Continuous fun s:ℝ=>y+s•Q0:=continuous_const.add (continuous_id.smul Be)
   filter_upwards [gL.continuousAt.preimage_mem_nhds (b4.mem_nhds (by simpa using hy))] with t ht
   have hl:BQ (fun s:ℝ=>y+s•Q0) (Q0) t:=by
    simpa using ((Bj t).smul_const (Q0)).const_add y
   have gM:=((g7.1 _ ht).differentiableAt t0).hasFDerivAt.comp_hasDerivAt t hl
   exact (gM.inner ℝ (hasDerivAt_const t e)).congr_deriv (by simp[g',At])
  have gK:IsLocalMin (fun s:ℝ=>inner ℝ (Ft (y+s•Q0)) e) 0:=
   Bm fun t=>by simpa [Ft,hψe] using hm (ψ₀ (y+t•Q0))
  have gN:BQ g' (-BE Ft 0 0 y) 0:=
   ((aD ((av (g7.1 y hy) 0).differentiableAt t0) 0).inner ℝ
    (hasDerivAt_const (0:ℝ) e)).congr_deriv (by simp[At,h,BE,ν])
  linarith[cC gK hd (by simp[g',h,ν,ap]) gN,da y hy]
 let P0:E3→L[ℝ] E2:=(eP 0).smulRight (Q0)+(eP 1).smulRight (Q1)
 have hP0:∀ x,P0 x=a3 (x 0) (x 1):=fun x=>by apply a5<;>simp[P0,a3]
 let ξ:=P0∘ν;let f:E2→ENNReal:=fun y=>ENNReal.ofReal (bI (y 0)*bm (y 0))
 have hξ:∀{y},y∈aZ→cA ξ y∧|(fderiv ℝ ξ y).det|=bI (y 0)*bm (y 0) * |ν y 2| ∧
  |ν y 2|=√(1-‖ξ y‖^2):=fun {y} hy=>by
  have fa:=(hνc hy).differentiableAt t0;set cr:=Am (At ν 0 y) (At ν 1 y)
  have dl:(fderiv ℝ ξ y).det=cr 2:=by
   change LinearMap.det (fderiv ℝ ξ y).toLinearMap=_
   rw[aJ,(P0.hasFDerivAt.comp y fa.hasFDerivAt).fderiv];simp[hP0,a3,At,cr,Am]
  have fc:=bX g7 hy;have fe:0<‖cr‖:=fc▸mul_pos (bK hy) (bq hy);have fb:=ao (bQ g7 hy)
  have en:=al (norm_pos_iff.mp fe) (by rw[iC];exact bR g7 hy 0) (by rw[iC];exact bR g7 hy 1)
  have ht : |inner ℝ (ν y) cr/‖cr‖^2| * ‖cr‖=1:=by
   rw[← Real.norm_eq_abs,← norm_smul,← en,fb]
  have hc2 : |ν y 2|= |inner ℝ (ν y) cr/‖cr‖^2| * |cr 2|:=by
   rw[congrArg (· 2) en,PiLp.smul_apply,smul_eq_mul,abs_mul]
  have h1:1-‖ξ y‖^2=ν y 2^2:=by
   have:=aa (ν y);rw[fb,one_pow] at this
   have h2:=ab (ξ y);have h3:ξ y 0=ν y 0:=by simp[ξ,hP0,a3]
   have h4:ξ y 1=ν y 1:=by simp[ξ,hP0,a3]
   rw[h3,h4] at h2;linarith
  refine⟨P0.contDiff.contDiffAt.comp y (hνc hy),?_,by rw[h1,sqrt_sq_eq_abs]⟩
  rw[dl,← fc,hc2];linear_combination -|cr 2| * ht
 let U:Set (E2):=⋃ q:S2,{y∈b3|inner ℝ (φ q) (ν y)< inner ℝ (Ft y) (ν y)}
 have eC:IsOpen U:=isOpen_iUnion fun q=>isOpen_iff_mem_nhds.mpr fun y hy =>
  inter_mem (b5.mem_nhds hy.1)
   ((continuousAt_const.inner (hνc hy.1.1).continuousAt).eventually_lt
    ((g7.1 y hy.1.1).continuousAt.inner (hνc hy.1.1).continuousAt) hy.2)
 let G:=b3 \ U;have eB:MeasurableSet G:=b5.measurableSet.diff eC.measurableSet
 have hΩo:∀ s:ℝ,IsOpen {y∈aZ|0<s*ν y 2}:=fun s =>
  isOpen_iff_mem_nhds.mpr fun y hy=>inter_mem (b4.mem_nhds hy.1)
   ((continuousAt_const.mul (ar (hνc hy.1) 2).continuousAt).eventually (lt_mem_nhds hy.2))
 have dy:∀ s:ℝ,s^2=1→ENNReal.ofReal (2*π)≤∫⁻ y in G∩{y∈aZ|0<s*ν y 2},f y:=by
  intro s hs2;set Ωs:={y∈aZ|0<s*ν y 2}
  have dz:∀ y:Ωs,∃ B,IsOpen B∧y.1∈B∧B⊆Ωs∧InjOn ξ B:=fun⟨y,hy1,hy2⟩=>by
   rcases hξ hy1 with ⟨f4,hjd,_⟩
   have dm:(fderiv ℝ ξ y).det≠0:=abs_pos.mp (hjd▸mul_pos (mul_pos (bK hy1)
    (bq hy1)) (abs_pos.mpr fun h=>by simp[h] at hy2))
   have dq:Inj (fderiv ℝ ξ y):=fun a b gU=>by
    set L:=fderiv ℝ ξ y;set d:=a-b
    have h0:d 0•L (Q0)+d 1•L (Q1)=0:=
     (aj L d).symm.trans (by simpa [L,d,map_sub,sub_eq_zero] using gU)
    have c0:d 0*L (Q0) 0+d 1*L (Q1) 0=0:=by simpa [Q0,Q1] using congrArg (· 0) h0
    have c1:d 0*L (Q0) 1+d 1*L (Q1) 1=0:=by simpa [Q0,Q1] using congrArg (· 1) h0
    have gf:(fderiv ℝ ξ y).det=L (Q0) 0*L (Q1) 1-L (Q0) 1*L (Q1) 0:=aJ L
    exact sub_eq_zero.mp (a5
     ((mul_eq_zero.mp
      (by rw[gf];linear_combination L (Q1) 1*c0-L (Q1) 0*c1:(fderiv ℝ ξ y).det*d
      0=0)).resolve_left dm)
     ((mul_eq_zero.mp
      (by rw[gf];linear_combination L (Q0) 0*c1-L (Q0) 1*c0:(fderiv ℝ ξ y).det*d
      1=0)).resolve_left dm))
   rcases aR f4 dq with ⟨L,f7⟩;let ee:=f4.toOpenPartialHomeomorph ξ f7 t0
   exact ⟨Ωs∩ee.source,(hΩo s).inter ee.open_source,
    ⟨⟨hy1,hy2⟩,f4.mem_toOpenPartialHomeomorph_source f7 t0⟩,
    inter_subset_left,ee.injOn.mono inter_subset_right⟩
  choose B hJ hP hBΩ hT using dz
  rcases TopologicalSpace.isOpen_iUnion_countable B hJ with ⟨T,hV,hW⟩
  have hUΩ : ⋃ y∈T,B y=Ωs:=hW▸Subset.antisymm (iUnion_subset hBΩ)
   fun w hw=>mem_iUnion.mpr ⟨⟨w,hw⟩,hP ⟨w,hw⟩⟩
  have _:Countable T:=hV.to_subtype;let eh:=Encodable.ofCountable T
  let F0:ℕ→Set (E2):=fun n=>((@Encodable.decode T eh n).map fun z=>G∩B z.1).getD ∅
  let E:=disjointed F0;have hX:∀ n,MeasurableSet (E n):=MeasurableSet.disjointed fun n=>by
   dsimp[F0];cases @Encodable.decode T eh n with
   | none=>exact MeasurableSet.empty
   | some z=>exact eB.inter (hJ z.1).measurableSet
  have hY : ⋃ n,E n=G∩Ωs:=by
   rw[iUnion_disjointed];ext w;simp only[mem_iUnion,mem_inter_iff,F0,← hUΩ];exact ⟨fun⟨n,hw⟩=>by
    cases h:@Encodable.decode T eh n with
    | none=>simp[h] at hw
    | some z=>simp[h] at hw;exact ⟨hw.1,z.1,z.2,hw.2⟩,
    fun⟨h1,z,hz,h2⟩=>⟨@Encodable.encode T eh ⟨z,hz⟩,by
     simp[@Encodable.encodek T eh,h1,h2]⟩⟩
  let g:E2→ENNReal:=fun u=>ENNReal.ofReal ((√(1-‖u‖^2))⁻¹);let L0:={y∈Ωs|y 1=0}
  let Ds:Set (E2):=ball 0 1 \ (eg.image P0:Set (E2))
  have dv:Ds⊆(⋃ n,ξ '' E n)∪ξ '' L0:=fun u ⟨hu,hZ⟩=>by
   rw[mem_ball_zero_iff] at hu;have h1:0<1-‖u‖^2:=by nlinarith[norm_nonneg u]
   let ev:=a4 (u 0) (u 1) (s*√(1-‖u‖^2))
   rcases dr ev ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw[aa];dsimp[ev,a4];rw[mul_pow,hs2,sq_sqrt h1.le];linarith[ab u]))
    (fun h=>hZ (by simpa [hP0,ev,a4,a8] using Finset.mem_image_of_mem P0 h))
    with ⟨y,hy,hy0,hy1,hνy,fz⟩
   have hyΩ:y∈Ωs:=⟨hy,by
    rw[hνy];dsimp[ev,a4];rw[← mul_assoc,← sq,hs2,one_mul];exact sqrt_pos.mpr h1⟩
   have hξy:ξ y=u:=by simp[ξ,hνy,hP0,ev,a4,a8]
   rcases eq_or_lt_of_le hy0 with he|hp
   · exact Or.inr ⟨y,⟨hyΩ,he.symm⟩,hξy⟩
   · rw[← image_iUnion,hY]
     exact Or.inl ⟨y,⟨⟨⟨hy,hp,hy1⟩,fun hU=>by
      rcases mem_iUnion.mp hU with ⟨q,hq⟩;linarith[hq.2,hνy▸fz q]⟩,hyΩ⟩,hξy⟩
  have dx:∀ n,∫⁻ u in ξ '' E n,g u=∫⁻ y in E n,f y:=fun n=>by
   have hs:=disjointed_subset F0 n;dsimp[F0] at hs;cases h:@Encodable.decode T eh n with
   | none=>have h0:E n=∅:=subset_empty_iff.mp (by simpa [h] using hs);simp[h0]
   | some z =>
     simp only[h,Option.map_some,Option.getD_some] at hs
     have hEΩ:∀ y∈E n,y∈Ωs:=fun y hy=>hBΩ z.1 (hs hy).2
     rw[lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (hX n) (fun y hy=>((hξ (hEΩ y hy).1).1.differentiableAt t0).hasFDerivAt.hasFDerivWithinAt)
      ((hT z.1).mono fun y hy=>(hs hy).2)]
     refine setLIntegral_congr_fun (hX n) fun y hy=>?_
     rcases hξ (hEΩ y hy).1 with ⟨_,hjd,hj2⟩
     rw[← ENNReal.ofReal_mul (abs_nonneg _),hjd,← hj2,mul_inv_cancel_right₀
      (abs_pos.mpr fun h0=>(hEΩ y hy).2.ne (by rw[h0,mul_zero])).ne']
  have eV:volume (ξ '' L0)=0:=
   addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun y hy=>((hξ hy.1.1).1.differentiableAt t0).differentiableWithinAt)
    (measure_mono_null (fun _ h=>h.2) cG)
  have ed:Ds =ᵐ[volume] ball 0 1:=
   sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right
    ((Finset.finite_toSet _).measure_zero _))
  calc
   ENNReal.ofReal (2*π)=∫⁻ u in Ds,g u:=by
    rw[setLIntegral_congr ed,cH]
   _ ≤(∫⁻ u in ⋃ n,ξ '' E n,g u)+∫⁻ u in ξ '' L0,g u:=
    (lintegral_mono_set dv).trans (lintegral_union_le _ _ _)
   _ ≤∑' n,∫⁻ u in ξ '' E n,g u:=by
    rw[setLIntegral_measure_zero _ _ eV,add_zero];exact lintegral_iUnion_le _ _
   _ =∫⁻ y in G∩Ωs,f y:=by
    simp_rw [dx];rw[← lintegral_iUnion hX (disjoint_disjointed F0),hY]
 have h4:ENNReal.ofReal (4*π)≤∫⁻ y in G,f y:=by
  rw[show (4*π:ℝ)=2*π+2*π by ring,
   ENNReal.ofReal_add (by linarith[pi_pos]) (by linarith[pi_pos])]
  exact (add_le_add (dy 1 (one_pow 2)) (dy (-1) (by norm_num))).trans
   ((lintegral_union (eB.inter (hΩo (-1)).measurableSet)
    (disjoint_left.mpr fun _ a b=>by linarith[a.2.2,b.2.2])).symm.trans_le
    (lintegral_mono_set (union_subset inter_subset_left inter_subset_left)))
 have du:(∫⁻ y in G,f y)+∫⁻ y in U,f y=ENNReal.ofReal (4*π):=by
  rw[← lintegral_union eC.measurableSet disjoint_sdiff_left,
   sdiff_union_of_subset (iUnion_subset fun _ _ h=>h.1),bM]
 rw[le_antisymm (du▸le_self_add) h4] at du
 have eW:=(ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (du.trans (add_zero _).symm)
 have eX:Measurable f:=by
  unfold f bI bm bj;exact (by fun_prop:Measurable fun y:E2=>_).ennreal_ofReal
 refine fun y hy=>cF (f:=fun w=> -inner ℝ (Ft w-φ pN) (ν w))
  (fun w hw=>(((g7.1 w hw).sub BW).inner ℝ (hνc
   hw)).neg.continuousAt.continuousWithinAt)
  (fun w hw k=>?_) (fun w hw=>?_) hy
 · set v:E2:=((k:ℝ)*(2*π))•Q1
   have gR:(fun u=>Ft (u+v))=ᶠ[nhds w] Ft:=by
    filter_upwards [b4.mem_nhds hw] with u hu using congrArg φ (cp hι_inj hr hu k)
   rw[show Ft (w+v)=Ft w from gR.self_of_nhds,
    show ν (w+v)=ν w from (cJ Ft v w).symm.trans (az gR)]
 · rw[inner_sub_left,neg_sub,sub_nonneg];by_contra hlt
   have hae:=(ae_restrict_iff' eC.measurableSet).mp ((lintegral_eq_zero_iff eX).mp eW)
   have _:(ae (volume.restrict U)).NeBot:=
    ae_neBot.mpr (by simp[eC.measure_ne_zero _ ⟨w,mem_iUnion.mpr ⟨pN,hw,not_le.mp hlt⟩⟩])
   rcases((ae_restrict_mem eC.measurableSet).and (ae_restrict_of_ae hae)).exists with ⟨u,fA,fB⟩
   rcases mem_iUnion.mp fA with ⟨_,fC,_⟩
   exact (ENNReal.ofReal_pos.mpr (mul_pos (bK fC.1) (bq fC.1))).ne' (fB fA)
lemma cM {b00 b01 b11 t00 t01 t11 D:ℝ} (hb:b00*b11-b01^2=D) (ht:t00*t11-t01^2=D) :
 b00*t00*(-((t00-b00)*(t11-b11)-(t01-b01)^2)) =D*(t00-b00)^2+(b00*t01-t00*b01)^2:=by
 linear_combination (t00-b00)*t00*hb-(t00-b00)*b00*ht
lemma cN {f:E2→ℝ} (gE:BN f aZ) (gF:∀ y∈aZ,0≤f y)
 (gG:∀ y∈aZ,∀ k:ℤ,f (y+((k:ℝ)*(2*π))•Q1)=f y)
 {C:ℝ} (er:∀ δ,0<δ→δ<π/2→
  ∫ θ in δ..(π-δ),(∫ α in (0:ℝ)..(2*π),f (a3 θ α))≤4*π*C*√(sin δ)) {y:E2} (hy:y∈aZ):f y=0:=
 le_antisymm (neg_nonneg.mp <|cF (f:=fun z=> -f z) gE.neg
  (fun w hw k=>congrArg Neg.neg (gG w hw k)) (fun w hw=>by
   rw[neg_nonneg];by_contra hlt;have hp:=lt_of_not_ge hlt
   have f5:ContinuousAt (fun p:ℝ × ℝ=>f (a3 p.1 p.2)) (w 0,w 1):=
    ContinuousAt.comp (g:=f) (f:=fun p:ℝ × ℝ=>a3 p.1 p.2)
     (gE.continuousAt (b4.mem_nhds (by rw[a8];exact hw.1))) cD.continuousAt
   rcases Metric.eventually_nhds_iff.mp (f5.eventually (lt_mem_nhds
    (by change f w/2<f (a3 _ _);rw[a8];exact half_lt_self hp)))
    with ⟨ε,hε,hεb⟩
   set m:=min (min (w 0) (π-w 0)) (min (w 1) (2*π-w 1))
   have hm:0<m:=by simp[m,hw.1.1,hw.1.2,hw.2.1,hw.2.2]
   set r:=min ε m/2;have hr:0<r:=half_pos (lt_min hε hm)
   have ff:2*r≤m:=by dsimp[r];linarith[min_le_right ε m]
   have hrε:r<ε:=by dsimp[r];linarith[min_le_left ε m]
   have h1:(2*r≤w 0∧2*r≤π-w 0)∧2*r≤w 1∧2*r≤2*π-w 1:=by
    simpa [m] using ff
   set η:=2*r*(2*r)*(f w/2)
   rcases Metric.eventually_nhds_iff.mp ((show Tendsto
    (fun δ=>4*π*C*√(sin δ)) (nhds 0) (nhds 0) by
    simpa using ((continuous_sqrt.comp continuous_sin).const_mul _).tendsto 0).eventually
    (gt_mem_nhds (by positivity:0<η))) with ⟨δ0,hδ0,hδb⟩
   set δ:=min (min δ0 (π/2)) r/2;have hδ:0<δ:=half_pos (lt_min (lt_min hδ0 (half_pos pi_pos)) hr)
   have hδs:(2*δ≤δ0∧2*δ≤π/2)∧2*δ≤r:=by
    simpa using (by dsimp[δ];linarith:2*δ≤min (min δ0 (π/2)) r)
   let B:Set (ℝ × ℝ):=Ioo (w 0-r) (w 0+r)×ˢIoo (w 1-r) (w 1+r);let R:=Ioo δ (π-δ)×ˢIoo (0:ℝ) (2*π)
   have eG:IntegrableOn (fun p:ℝ × ℝ=>f (a3 p.1 p.2)) R:=
    ((gE.comp (f:=fun p:ℝ × ℝ=>a3 p.1 p.2) cD.continuousOn fun p hp =>
     ⟨by change 0<p.1;linarith[hp.1.1],by change p.1<π;linarith[hp.1.2]⟩ :
     BN _ (Icc δ (π-δ)×ˢIcc 0 (2*π))).integrableOn_compact
     (isCompact_Icc.prod isCompact_Icc)).mono_set
     (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
   have dt:ENNReal.ofReal η≤ENNReal.ofReal (∫ θ in δ..(π-δ),∫ α in (0:ℝ)..(2*π),f (a3 θ α)):=by
    rw[integral_of_le (by linarith),integral_Ioc_eq_integral_Ioo,
     show (∫ θ in Ioo δ (π-δ),∫ α in (0:ℝ)..(2*π),f (a3 θ α)) =∫ p in R,f (a3 p.1 p.2) by
      rw[Measure.volume_eq_prod,← Measure.prod_restrict,
       integral_prod _
        (by simpa only [IntegrableOn,R,Measure.volume_eq_prod,Measure.prod_restrict] using eG)]
      simp[integral_of_le (mul_nonneg zero_le_two pi_pos.le),integral_Ioc_eq_integral_Ioo],
     ofReal_integral_eq_lintegral_ofReal eG
      ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono
       fun p hp=>gF _ ⟨by change 0<p.1;linarith[hp.1.1],by change p.1<π;linarith[hp.1.2]⟩)]
    calc
     ENNReal.ofReal η=∫⁻ _ in B,ENNReal.ofReal (f w/2):=by
      simp only[B,setLIntegral_const,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,
       show w 0+r-(w 0-r)=2*r by ring,show w 1+r-(w 1-r)=2*r by ring,
       ← ENNReal.ofReal_mul (by positivity:0≤2*r),
       ← ENNReal.ofReal_mul (by positivity:0≤f w/2)]
      exact congrArg ENNReal.ofReal (by dsimp[η];ring)
     _ ≤∫⁻ p in B,ENNReal.ofReal (f (a3 p.1 p.2)):=
      setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp =>
       ENNReal.ofReal_le_ofReal (hεb (by
        rw[Prod.dist_eq,max_lt_iff,dist_eq,dist_eq]
        exact ⟨(abs_lt.mpr ⟨by linarith[hp.1.1,hp.1.2],by linarith[hp.1.1,hp.1.2]⟩).trans hrε,
         (abs_lt.mpr ⟨by linarith[hp.2.1,hp.2.2],by linarith[hp.2.1,hp.2.2]⟩).trans hrε⟩)).le
     _ ≤_:=lintegral_mono_set (prod_mono
      (Ioo_subset_Ioo (by linarith) (by linarith))
      (Ioo_subset_Ioo (by linarith) (by linarith)))
   have gO : ∫ θ in δ..(π-δ),(∫ α in (0:ℝ)..(2*π),f (a3 θ α))<η:=
    (er δ hδ (by linarith)).trans_lt (hδb (by
     rw[dist_eq,sub_zero,abs_of_pos hδ];linarith[hδs.1.1]))
   exact not_lt_of_ge dt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr gO)) hy) (gF y hy)
lemma cO {Ft:E2→E3} (g7:bN Ft) (c:E3) {M0 Rt:ℝ} (fT:0≤M0) (fU:0≤Rt)
 (fR:∀ y∈aZ,∀ i j,|BE Ft i j y| ≤M0*‖At Ft i y‖*‖At Ft j y‖)
 (fS:∀ y∈aZ,‖Ft y-c‖≤Rt) :
 ∃ C,∀ y∈aZ,|c2 ba Ft c 0 0 y| ≤C*√(sin (y 0)):=by
 set M:=M0+4;set R:=Rt+2;refine⟨2*M*R,fun y hy=>?_⟩
 have gP:∀{H},bN H→‖At H 0 y‖=√(bk (y 0))∧‖At H 1 y‖=√(bl (y 0)):=fun hH=>by
  rcases hH.2 y hy with ⟨a,_,b⟩
  exact ⟨by rw[← sqrt_sq (norm_nonneg _),← iS,a],by rw[← sqrt_sq (norm_nonneg _),← iS,b]⟩
 have eM:=(bp hy).le;have eN:=(bo hy).le;have eL:=bq hy
 have eO:√(bk (y 0))*√(bl (y 0))=bm (y 0):=by
  rw[← sqrt_mul eM,br hy,sqrt_sq eL.le]
 have eQ:(1/4:ℝ)≤bm (y 0):=by
  have:(1/2:ℝ)^2≤bj (y 0):=by
   dsimp[bj];dsimp[bl] at eN;nlinarith[sQ (y 0),sq_nonneg (sin (y 0)-1/2),
    mul_nonneg eN (sq_nonneg (sin (y 0)))]
  have hq:(1/2:ℝ)≤√(bj (y 0)):=(sqrt_sq (by norm_num:(0:ℝ)≤1/2)).symm.trans_le
   (sqrt_le_sqrt this)
  rw[bm];linarith
 rcases bG hy with ⟨_,e4,e5⟩;have e6 : |BE Ft 1 1 y-BE ba 1 1 y| ≤M*bl (y 0):=by
  have h1:=fR y hy 1 1;rw[(gP g7).2,mul_assoc,← sq,sq_sqrt eN] at h1
  have h2 : |BE ba 1 1 y| ≤4*bl (y 0):=by
   rw[e5,abs_of_pos (div_pos (CF (bb hy)) eL),div_le_iff₀ eL]
   dsimp[bl] at eN ⊢;nlinarith[sin_le_one (y 0)]
  exact (abs_sub _ _).trans (by dsimp[M];linarith)
 have e7 : |BE Ft 0 1 y-BE ba 0 1 y| ≤M*bm (y 0):=by
  have h1:=fR y hy 0 1;rw[(gP g7).1,(gP g7).2,mul_assoc,eO] at h1
  rw[e4,sub_zero];exact h1.trans (mR (by dsimp[M];linarith) eL.le)
 have gQ:‖ba y-0‖≤2:=(sq_le_sq₀ (norm_nonneg _) zero_le_two).mp (by
  have:(ba y 0^2+ba y 1^2)^2+ba y 2^2=1:=bc hy
  rw[sub_zero,aa];nlinarith[sq_nonneg (ba y 0^2+ba y 1^2-1),sq_nonneg (ba y 2)])
 have hM:0≤M:=by dsimp[M];linarith
 have e8:∀(G:E2→E3) (d:E3) (K:ℝ),bN G→‖G y-d‖≤K→
  0≤K→ |(BE Ft 1 1 y-BE ba 1 1 y)*inner ℝ (G y-d) (At G 0 y) -
   (BE Ft 0 1 y-BE ba 0 1 y)*inner ℝ (G y-d) (At G 1 y)| ≤
   2*M*K*bm (y 0)*√(bl (y 0)):=fun G d K hG hK hKp=>by
  have wi:∀ i,|inner ℝ (G y-d) (At G i y)| ≤K*‖At G i y‖:=fun i =>
   (abs_real_inner_le_norm _ _).trans (mR hK (norm_nonneg _))
  have w0:=wi 0;rw[(gP hG).1] at w0;have w1:=wi 1;rw[(gP hG).2] at w1
  calc
   _ ≤_:=(abs_sub _ _).trans (by simp only[abs_mul];exact le_rfl)
   _ ≤M*bl (y 0)*(K*√(bk (y 0)))+
    M*bm (y 0)*(K*√(bl (y 0))):=
    add_le_add (mul_le_mul e6 w0 (abs_nonneg _) (by positivity))
     (mul_le_mul e7 w1 (abs_nonneg _) (by positivity))
   _ =_:=by
    conv_lhs=>enter [1,1,2];rw[← mul_self_sqrt eN]
    linear_combination M*K*√(bl (y 0))*eO
 have gS:c2 ba Ft c 0 0 y=(bm (y 0))⁻¹ *
  (((BE Ft 1 1 y-BE ba 1 1 y)*inner ℝ (Ft y-c) (At Ft 0 y) -
   (BE Ft 0 1 y-BE ba 0 1 y)*inner ℝ (Ft y-c) (At Ft 1 y)) -
   ((BE Ft 1 1 y-BE ba 1 1 y)*inner ℝ (ba y-0) (At ba 0 y) -
    (BE Ft 0 1 y-BE ba 0 1 y)*inner ℝ (ba y-0) (At ba 1 y))):=by
  simp only[c2,bZ,↓reduceIte];ring
 rw[gS,abs_mul,abs_inv,abs_of_pos eL,inv_mul_le_iff₀ eL]
 exact (abs_sub _ _).trans ((add_le_add (e8 Ft c Rt g7 (fS y hy) fU)
  (e8 ba 0 2 bO gQ zero_le_two)).trans_eq (by dsimp[bl,R];ring))
lemma cP {ι φ:S2→E3} (hι_sm:M3 ι) (hι_inj:Inj ι) (hι_imm:∀ p:S2,Inj (d3 ι p))
 (hr:range ι=aU) (hφ:M3 φ)
 (hφi:∀ p:S2,Inj (d3 φ p))
 (dh:∀(p:S2) (v w:TangentSpace (R2) p),@inner ℝ E3 _ (d3 φ p v) (d3 φ p w) =
  @inner ℝ E3 _ (d3 ι p v) (d3 ι p w))
 (da:∀ y∈aZ,0<BE (φ∘cm ι hr) 0 0 y)
 {y:E2} (hy:y∈aZ) (i j:Fin 2) :
 BE (φ∘cm ι hr) i j y=BE ba i j y:=by
 have:=cb;set ψ₀:=cm ι hr;set Ft:=φ∘ψ₀;have hF:=bO;have g7:=cq hι_sm hι_inj hι_imm hr hφ dh
 rcases(hr.symm▸aX:aV∈range ι) with ⟨pN,i7⟩;rcases(hr.symm▸aY:aW∈range ι) with ⟨pS,i8⟩
 rcases cy hι_sm hι_inj hι_imm hr hφ hφi with ⟨N,g8,g9,ga,gb⟩
 have fo:=cL hι_inj hr hφ hφi g7 g9 ga gb da pN pS i7 i8
 rcases cB hι_sm hι_inj hι_imm hr hφ hφi g7 g8 gb with ⟨M0,fT,fR⟩
 rcases isCompact_univ.exists_isMaxOn cl
  (hφ.continuous.sub Be).norm.continuousOn with ⟨qm,_,fQ⟩
 rcases cO g7 (φ pN) fT (norm_nonneg (φ qm-φ pN)) fR (fun w _=>fQ (mem_univ (ψ₀ w))) with ⟨C,fV⟩
 let Z:=c2 ba Ft (φ pN) 0;have cZ:∀ k {w},w∈aZ→cA (Z k) w:=fun k {_} hw =>
  c4 hF g7 (φ pN) 0 k hw
 have per:∀{w},w∈aZ→∀ k:ℤ,
  let v:E2:=((k:ℝ)*(2*π))•Q1
  ba (w+v)=ba w∧Ft (w+v)=Ft w∧
  (∀ a,At ba a (w+v)=At ba a w∧At Ft a (w+v)=At Ft a w)∧
  uN ba (w+v)=uN ba w∧uN Ft (w+v)=uN Ft w∧
  (∀ a b,BE ba a b (w+v)=BE ba a b w∧BE Ft a b (w+v)=BE Ft a b w):=by
  intro w hw k v;have eF:(fun u=>ba (u+v))=ᶠ[nhds w] ba:=Bm fun u=>bd u k
  have eFt:(fun u=>Ft (u+v))=ᶠ[nhds w] Ft:=
   mem_of_superset (b4.mem_nhds hw) fun u hu=>congrArg φ (cp hι_inj hr hu k)
  exact ⟨eF.self_of_nhds,eFt.self_of_nhds,
   fun a=>⟨(cI _ v a w).symm.trans (ay eF a),(cI _ v a w).symm.trans (ay eFt a)⟩,
   (cJ _ v w).symm.trans (az eF),
   (cJ _ v w).symm.trans (az eFt),
   fun a b=>⟨(cK _ v a b w).symm.trans (aA eF a b),(cK _ v a b w).symm.trans (aA eFt a b)⟩⟩
 let ef:E2→ℝ:=fun w=> -((-inner ℝ (ba w-0) (uN ba w))+
  (-inner ℝ (Ft w-φ pN) (uN Ft w)))*(bm (w 0))⁻¹ *
  ((BE Ft 0 0 w-BE ba 0 0 w)*(BE Ft 1 1 w-BE ba 1 1 w) -(BE Ft 0 1 w-BE ba 0 1 w)^2)
 have e9:∀{w},w∈aZ→0<BE ba 0 0 w:=fun hw=>by
  rw[(bG hw).1];exact div_pos (by positivity) (mul_pos (by norm_num) (bq hw))
 have gc:∀{w},w∈aZ→0<(-inner ℝ (ba w-0) (uN ba w))+(-inner ℝ (Ft w-φ pN) (uN Ft w)):=fun hw =>
  add_pos_of_pos_of_nonneg (by simpa using bH hw) (fo _ hw)
 let dZ:=fun k (w:E2)=>fderiv ℝ (Z k) w (qI k)
 have fW:∀ k {w},w∈aZ→ContinuousAt (dZ k) w:=fun k {_} hw =>
  (((cZ k hw).fderiv_right t2).clm_apply BW).continuousAt
 have hz:ef y=0:=cN (f:=ef)
  (fun w hw=>(((fW 0 hw).add (fW 1 hw)).congr
   (mem_of_superset (b4.mem_nhds hw) fun u=>c8 hF g7 (φ pN) 0)).continuousWithinAt)
  (fun w hw=>by
   have gd:=cM (bJ hw) (bW g7 hw);have hd:=nonneg_of_mul_nonneg_right (by
    rw[gd];have:=bK hw;have:=bq hw;positivity)
    (mul_pos (e9 hw) (da w hw))
   have hrw:ef w=((-inner ℝ (ba w-0) (uN ba w))+(-inner ℝ (Ft w-φ pN) (uN Ft w)))*(bm (w 0))⁻¹ *
    (-((BE Ft 0 0 w-BE ba 0 0 w)*(BE Ft 1 1 w-BE ba 1 1 w) -
     (BE Ft 0 1 w-BE ba 0 1 w)^2)):=by dsimp[ef];ring
   rw[hrw];exact mul_nonneg (mul_nonneg (gc hw).le (inv_nonneg.mpr (bq hw).le)) hd)
  (fun w hw k=>by
   rcases per hw k with ⟨a,b,_,d,e,f⟩;dsimp only[ef]
   have h0:(w+((k:ℝ)*(2*π))•Q1:E2) 0=w 0:=by simp
   rw[h0,a,b,d,e,(f 0 0).1,(f 0 0).2,(f 0 1).1,(f 0 1).2,(f 1 1).1,(f 1 1).2])
  (fun δ hδ0 hδp=>by
   have h1:δ≤π-δ:=by linarith
   have h2:(0:ℝ)≤2*π:=by linarith[pi_pos]
   have hm:∀ θ∈Icc δ (π-δ),∀ α,a3 θ α∈aZ:=
    fun θ hθ _=>⟨by change 0<θ;linarith[hθ.1],by change θ<π;linarith[hθ.2]⟩
   have fX:∀ k,BN (fun p:ℝ × ℝ=>dZ k (a3 p.1 p.2))
    (Icc δ (π-δ)×ˢIcc 0 (2*π)):=fun k p hp =>
    (ContinuousAt.comp (g:=dZ k) (f:=fun p:ℝ × ℝ=>a3 p.1 p.2)
     (fW k (hm p.1 hp.1 p.2)) cD.continuousAt).continuousWithinAt
   have fY:∀ θ∈Icc δ (π-δ),∫ α in (0:ℝ)..(2*π),dZ 1 (a3 θ α)=0:=by
    intro θ hθ
    rw[integral_eq_sub_of_hasDerivAt (f:=fun s=>Z 1 (a3 θ s)) (f':=fun α=>dZ 1 (a3 θ α)) (fun α
     _ =>
     ((cZ 1 (hm θ hθ α)).differentiableAt t0).hasFDerivAt.comp_hasDerivAt α (by
      have hl:BQ (fun s:ℝ=>a3 θ 0+s•Q1) (Q1) α:=by
       simpa using ((Bj α).smul_const (Q1)).const_add (a3 θ 0)
      exact hl.congr_of_eventuallyEq (Bm fun s=>by apply a5<;>simp[a3])))
     (((fX 1).comp (Continuous.prodMk_right θ).continuousOn fun s hs =>
      ⟨hθ,hs⟩).intervalIntegrable_of_Icc h2)]
    rcases per (hm θ hθ 0) 1 with ⟨a,b,c,_,_,f⟩
    have fZ:a3 θ (2*π)=a3 θ 0+(((1:ℤ):ℝ)*(2*π))•Q1:=by apply a5<;>simp[a3]
    rw[fZ];dsimp only[Z,c2,bZ];have h0:(a3 θ 0+(((1:ℤ):ℝ)*(2*π))•Q1:E2) 0=(a3 θ 0) 0:=by simp
    rw[h0,a,b,(c 0).1,(c 0).2,(c 1).1,(c 1).2,
     (f 0 0).1,(f 0 0).2,(f 0 1).1,(f 0 1).2,(f 1 1).1,(f 1 1).2,sub_self]
   have ea:(∫ θ in δ..(π-δ),∫ α in (0:ℝ)..(2*π),ef (a3 θ α)) =
    ∫ α in (0:ℝ)..(2*π),(Z 0 (a3 (π-δ) α)-Z 0 (a3 δ α)):=by
    refine(integral_congr fun θ hθ => ?_).trans
     ((show (∫ θ in δ..(π-δ),∫ α in (0:ℝ)..(2*π),dZ 0 (a3 θ α))=∫ α in (0:ℝ)..(2*π),∫ θ in
      δ..(π-δ),dZ 0 (a3 θ α) from
      intervalIntegral_intervalIntegral_swap (by
       rw[uIoc_of_le h1,uIoc_of_le h2]
       exact ((fX 0).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))).trans
     (integral_congr fun α hα => ?_))
    · rw[uIcc_of_le h1] at hθ
      have gS:∀ α∈uIcc 0 (2*π),ef (a3 θ α)=dZ 0 (a3 θ α)+dZ 1 (a3 θ α):=
       fun α _=>(c8 hF g7 (φ pN) 0 (hm θ hθ α)).symm
      have ci:∀ k,IntervalIntegrable (fun s=>dZ k (a3 θ s)) volume 0 (2*π):=fun k=>((fX k).comp
       (Continuous.prodMk_right θ).continuousOn fun s hs=>⟨hθ,hs⟩:BN (fun s=>dZ k (a3 θ
       s)) _).intervalIntegrable_of_Icc h2
      rw[integral_congr gS,integral_add (ci 0) (ci 1),fY θ hθ,add_zero]
    · rw[uIcc_of_le h2] at hα
      have g0:BN (fun θ=>dZ 0 (a3 θ α)) (Icc δ (π-δ)):=(fX 0).comp
       (Continuous.prodMk_left α).continuousOn fun t ht=>⟨ht,hα⟩
      refine integral_eq_sub_of_hasDerivAt (f:=fun t=>Z 0 (a3 t α)) (f':=fun θ=>dZ 0 (a3 θ α))
       (fun θ hθ => ?_) (by exact g0.intervalIntegrable_of_Icc h1)
      have hl:BQ (fun t:ℝ=>a3 t α) (Q0) θ:=
       (show BQ (fun t:ℝ=>a3 0 α+t•Q0) (Q0) θ by
        simpa using ((Bj θ).smul_const (Q0)).const_add (a3 0 α)).congr_of_eventuallyEq
        (Bm fun t=>by apply a5<;>simp[a3])
      exact ((cZ 0 (hm θ (by rwa[uIcc_of_le h1] at hθ) α)).differentiableAt
       t0).hasFDerivAt.comp_hasDerivAt θ hl
   have cz:∀ θ∈Icc δ (π-δ),BN (fun α=>Z 0 (a3 θ α)) (Icc 0 (2*π)):=fun θ hθ α _ =>
    ((cZ 0 (hm θ hθ α)).continuousAt.comp
     (cD.comp (Continuous.prodMk_right θ)).continuousAt).continuousWithinAt
   rw[ea]
   refine(integral_mono_on h2
    (((cz _ ⟨h1,le_rfl⟩).sub (cz _ ⟨le_rfl,h1⟩):BN (fun α=>Z 0 (a3 (π-δ) α)-Z 0 (a3 δ
     α)) _).intervalIntegrable_of_Icc h2)
    (intervalIntegrable_const (c:=2*C*√(sin δ))) fun α _=>?_).trans_eq (by simp;ring)
   have b1:=fV _ (hm _ ⟨h1,le_rfl⟩ α);have b2:=fV _ (hm _ ⟨le_rfl,h1⟩ α)
   change |Z 0 _| ≤C*√(sin (π-δ)) at b1
   rw[sin_pi_sub] at b1;change |Z 0 _| ≤C*√(sin δ) at b2
   change Z 0 _-Z 0 _≤_;linarith[(abs_le.mp b1).2,(abs_le.mp b2).1]) hy
 have gd:=cM (bJ hy) (bW g7 hy)
 rw[(mul_eq_zero.mp hz).resolve_left (mul_ne_zero (neg_ne_zero.mpr (gc hy).ne')
  (inv_ne_zero (bq hy).ne')),neg_zero,mul_zero] at gd
 have hD:=mul_pos (bK hy) (CF (bq hy));have hb:=e9 hy
 have gg:BE Ft 0 0 y=BE ba 0 0 y:=sub_eq_zero.mp <|sq_eq_zero_iff.mp
  (by nlinarith[sq_nonneg (BE Ft 0 0 y-BE ba 0 0 y),
   sq_nonneg (BE ba 0 0 y*BE Ft 0 1 y-BE Ft 0 0 y*BE ba 0 1 y)])
 rw[gg] at gd
 have gh:BE Ft 0 1 y=BE ba 0 1 y:=sub_eq_zero.mp <|
  (mul_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith:(BE ba 0 0 y *
   (BE Ft 0 1 y-BE ba 0 1 y))^2=0))).resolve_left hb.ne'
 have gf:=(bW g7 hy).trans (bJ hy).symm;rw[gg,gh] at gf;fin_cases i<;>fin_cases j
 · exact gg
 · exact gh
 · change BE Ft 1 0 y=BE ba 1 0 y
   rw[aC (g7.1 y hy) 1 0,aC (hF.1 y hy) 1 0,gh]
 · exact mul_left_cancel₀ hb.ne' (by change _*BE Ft 1 1 y=_*BE ba 1 1 y;linarith)
lemma cR {ι φ:S2→E3} (hι_sm:M3 ι) (hι_inj:Inj ι) (hι_imm:∀ p:S2,Inj (d3 ι p))
 (hr:range ι=aU) (hφ:M3 φ)
 (hφi:∀ p:S2,Inj (d3 φ p))
 (dh:∀(p:S2) (v w:TangentSpace (R2) p),@inner ℝ E3 _ (d3 φ p v) (d3 φ p w) =
  @inner ℝ E3 _ (d3 ι p v) (d3 ι p w))
 (da:∀ y∈aZ,0<BE (φ∘cm ι hr) 0 0 y)
 {U:Set (E2)} {ψ:E2→S2} (eC:IsOpen U)
 (hψ_sm:ContMDiffOn (R2) (R2) ∞ ψ U)
 (hψ_imm:∀ x∈U,Inj (d2 ψ x))
 {x:E2} (hx:x∈U) (i j:Fin 2):BE (φ∘ψ) i j x=BE (ι∘ψ) i j x:=by
 set ψ₀:=cm ι hr;rcases(hr.symm▸aX:aV∈range ι) with ⟨pN,i7⟩
 rcases(hr.symm▸aY:aW∈range ι) with ⟨pS,i8⟩
 have g4:∀ z∈U,ψ z≠pN→ψ z≠pS→BE (φ∘ψ) i j z=BE (ι∘ψ) i j z:=by
  intro z hz h1 h2
  rcases bh (hr▸⟨ψ z,rfl⟩) (fun h=>h1 (hι_inj (h.trans i7.symm)))
   (fun h=>h2 (hι_inj (h.trans i8.symm))) with ⟨y,hy,g6⟩
  have g5:ψ₀ y=ψ z:=hι_inj ((cn hr hy).trans g6);let e:=xC (ψ z)
  have fr:=xS (ψ z);have ft:ψ₀ y∈e.source:=g5.symm▸fr;have hψy:=co hι_sm hι_inj hι_imm hr hy
  rcases ce ft hψy.1 hψy.2 with ⟨f4,dq⟩;rcases aR f4 dq with ⟨L,f7⟩
  let ee:=f4.toOpenPartialHomeomorph (e∘ψ₀) f7 t0;have hψz:=hψ_sm.contMDiffAt (eC.mem_nhds hz)
  let hi:=f4.localInverse f7 t0;let τ:E2→E2:=fun w=>hi (e (ψ w))
  have g1:cA hi (e (ψ z)):=by rw[← g5];exact f4.to_localInverse f7 t0
  have hτ:cA τ z:=g1.comp z (ce fr hψz (hψ_imm z hz)).1
  have hτz:τ z=y:=by change hi (e (ψ z))=y;rw[← g5];exact f4.localInverse_apply_image f7 t0
  let S:=ee.source∩aZ∩ψ₀ ⁻¹' e.source
  have eU:IsOpen (ee '' S):=ee.isOpen_image_of_subset_source
   (isOpen_iff_mem_nhds.mpr fun w hw=>inter_mem ((ee.open_source.inter b4).mem_nhds hw.1)
    ((co hι_sm hι_inj hι_imm hr hw.1.2).1.continuousAt.preimage_mem_nhds
     ((oS (ψ z)).mem_nhds hw.2))) fun _ h=>h.1.1
  have gR:ψ=ᶠ[nhds z] ψ₀∘τ:=by
   filter_upwards [hψz.continuousAt.preimage_mem_nhds ((oS (ψ z)).mem_nhds fr),
    (((ca (ψ z) fr).comp z hψz).continuousAt).preimage_mem_nhds
     (eU.mem_nhds ⟨y,⟨⟨f4.mem_toOpenPartialHomeomorph_source f7 t0,hy⟩,ft⟩,
      by change (e∘ψ₀) y=e (ψ z);simp[g5]⟩)] with w fD ⟨u,hu,huw⟩
   have eb:ee u=e (ψ w):=huw
   have hτu:τ w=u:=by change hi (e (ψ w))=u;rw[← eb];exact ee.left_inv hu.1.1
   change ψ w=ψ₀ (τ w);rw[hτu];exact e.injOn fD hu.2 eb.symm
  rw[aA (gR.mono fun _=>congrArg φ:φ∘ψ=ᶠ[nhds z] (φ∘ψ₀)∘τ) i j,
   aA (mem_of_superset (inter_mem gR (hτ.continuousAt.preimage_mem_nhds
    (b4.mem_nhds (hτz.symm▸hy)))) fun w ⟨a,b⟩ =>
    (congrArg ι a).trans (cn hr b):ι∘ψ=ᶠ[nhds z] ba∘τ) i j,
   aM (contMDiffAt_iff_contDiffAt.mp (hφ.contMDiffAt.comp _ (hτz.symm▸hψy.1))) hτ i j,
   aM (bi (hτz.symm▸hy)) hτ i j]
  have he:∀ a b,BE (φ∘ψ₀) a b y=BE ba a b y:=cP hι_sm hι_inj hι_imm hr hφ hφi dh da hy
  simp only[hτz,he]
 have hψx:=hψ_sm.contMDiffAt (eC.mem_nhds hx)
 rcases ce (mem_extChartAt_source (ψ x)) hψx (hψ_imm x hx) with ⟨f4,dq⟩;rcases aR f4 dq with ⟨L,f7⟩
 let ee:=f4.toOpenPartialHomeomorph _ f7 t0
 have cs:∀{Φ:S2→E3},M3 Φ→(∀ p,Inj (d3 Φ p))→ContinuousAt (BE (Φ∘ψ) i j) x:=
  fun hΦ hΦi=>(ax (contMDiffAt_iff_contDiffAt.mp (hΦ.contMDiffAt.comp x hψx))
   (cg hΦ.contMDiffAt (hΦi _) hψx (hψ_imm x hx)) i j).continuousAt
 by_contra hne
 rcases Metric.eventually_nhds_iff.mp (inter_mem (inter_mem (eC.mem_nhds hx)
  (ee.open_source.mem_nhds (f4.mem_toOpenPartialHomeomorph_source f7 t0)))
  (((cs hφ hφi).sub (cs hι_sm hι_imm)).eventually_ne (sub_ne_zero.mpr hne))) with ⟨δ,hδ,hb⟩
 have dC:(ball x δ∩ψ ⁻¹' ({pN,pS}:Set S2)).Finite:=
  Finite.of_finite_image ((Set.toFinite {pN,pS}).subset fun _ ⟨_,h,e⟩=>e▸h.2)
   fun a ha b hb' e=>ee.injOn (hb ha.1).1.2 (hb hb'.1).1.2 (congrArg (xC (ψ x)) e)
 let γ:ℝ→E2:=fun t=>x+t•Q0;have hγi:Inj γ:=fun a b h=>by simpa [γ] using congrArg (· 0) h
 rcases(((Ioo_infinite hδ).image hγi.injOn).sdiff dC).nonempty with ⟨_,⟨t,ht,rfl⟩,fO⟩
 have fN:dist (γ t) x<δ:=by simp[γ,dist_eq_norm,norm_smul,abs_of_pos ht.1,ht.2]
 exact (hb fN).2 (sub_eq_zero.mpr (g4 _ (hb fN).1.1 (fun h=>fO ⟨fN,Or.inl h⟩)
  (fun h=>fO ⟨fN,Or.inr h⟩)))
theorem AI
    (ι φ:Ai→Euc 3)
    (hι_sm:ContMDiff (𝓡 2) (𝓡 3) ∞ ι)
    (hι_inj:Function.Injective ι)
    (hι_imm:∀ p:Ai,Function.Injective (mfderiv (𝓡 2) (𝓡 3) ι p))
    (hι_range:Set.range ι={x:Euc 3 | (x 0^2+x 1^2)^2+x 2^2=1})
    (hφ_sm:ContMDiff (𝓡 2) (𝓡 3) ∞ φ)
    (hφ_inj:Function.Injective φ)
    (hφ_imm:∀ p:Ai,Function.Injective (mfderiv (𝓡 2) (𝓡 3) φ p))
    (hiso:∀ (p:Ai) (v w:TangentSpace (𝓡 2) p),
      @inner ℝ (Euc 3) _ (mfderiv (𝓡 2) (𝓡 3) φ p v) (mfderiv (𝓡 2) (𝓡 3) φ p w) =
      @inner ℝ (Euc 3) _ (mfderiv (𝓡 2) (𝓡 3) ι p v) (mfderiv (𝓡 2) (𝓡 3) ι p w))
    (U:Set (Euc 2)) (ψ:Euc 2→Ai)
    (hU_open:IsOpen U) (hU_conn:IsConnected U)
    (hψ_sm:ContMDiffOn (𝓡 2) (𝓡 2) ∞ ψ U)
    (hψ_imm:∀ x∈U,Function.Injective (mfderiv (𝓡 2) (𝓡 2) ψ x)) :
    ∃ s:ℝ,(s=1∨s = -1) ∧
      ∀ x∈U,∀ i j:Fin 2,BE (φ∘ψ) i j x=s*BE (ι∘ψ) i j x:=by
 have _:=hφ_inj.eq_iff (a:=⟨aV,ck⟩) (b:=⟨aV,ck⟩);have _:=hU_conn.nonempty
 have hFt:=cq hι_sm hι_inj hι_imm hι_range hφ_sm hiso
 have hne:∀ y∈aZ,BE (φ∘cm ι hι_range) 0 0 y≠0:=fun y hy h0=>by
  have hd:=bW hFt hy;rw[h0] at hd
  nlinarith[mul_pos (bK hy) (CF (bq hy)),sq_nonneg (BE (φ∘cm ι hι_range) 0 1 y)]
 have hco:BN (BE (φ∘cm ι hι_range) 0 0) aZ:=fun y hy =>
  (ax (hFt.1 y hy) (bQ hFt hy) 0 0).continuousAt.continuousWithinAt
 rcases lt_or_gt_of_ne (hne _ b6) with hn|hp
 · have hrm:ContMDiff (R3) (R3) ∞ (aN:E3→E3):=
    contMDiff_iff_contDiff.mpr aN.toContinuousLinearEquiv.contDiff
   have hrm':∀ q,mfderiv (R3) (R3) (aN:E3→E3) q=(aN.toContinuousLinearEquiv:E3→L[ℝ] E3):=fun q=>by
    rw[mfderiv_eq_fderiv];exact aN.toContinuousLinearEquiv.hasFDerivAt.fderiv
   have hmf:∀ p,d3 (aN∘φ) p =(aN.toContinuousLinearEquiv:E3→L[ℝ] E3).comp (d3 φ p):=fun p=>by
    have hc:=CE p (hrm.contMDiffAt.mdifferentiableAt t0)
     (hφ_sm.contMDiffAt.mdifferentiableAt t0)
    rwa[hrm'] at hc
   refine⟨-1,Or.inr rfl,fun x hx i j=>?_⟩
   have h1:BE (aN∘(φ∘ψ)) i j x=BE (ι∘ψ) i j x:=
    cR hι_sm hι_inj hι_imm hι_range (hrm.comp hφ_sm)
     (fun p=>(hmf p).symm▸aN.injective.comp (hφ_imm p))
     (fun p v w=>by rw[hmf p];exact (aN.inner_map_map _ _).trans (hiso p v w))
     (fun y hy=>by
      change 0<BE (aN∘(φ∘_)) 0 0 y;rw[aP]
      exact b8 hco.neg (fun w hw=>neg_ne_zero.mpr (hne w hw))
       b6 (neg_pos.mpr hn) hy) hU_open hψ_sm hψ_imm hx i j
   rw[aP] at h1;linarith
 · exact ⟨1,Or.inl rfl,fun x hx i j=>by
    rw[one_mul];exact cR hι_sm hι_inj hι_imm hι_range hφ_sm hφ_imm hiso
     (fun _=>b8 hco hne b6 hp) hU_open hψ_sm hψ_imm hx i j⟩
end AD
end
noncomputable section
namespace AE
open scoped ContDiff
abbrev BL:=fun{E F}[NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup F][NormedSpace ℝ F](f:E→F)(s:Set E)=>ContDiffOn ℝ ∞ f s
abbrev BM:=fun{E F}[NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup F][NormedSpace ℝ F](f:E→F)(x:E)=>ContDiffAt ℝ ∞ f x
abbrev BO:=fun{X Y}[TopologicalSpace X][TopologicalSpace Y](f:X→Y)(x:X)=>ContinuousAt f x
abbrev BP:=@derivWithin
abbrev BR:=@HasFDerivAt
abbrev BS:=@HasDerivWithinAt
abbrev BT:=@EuclideanSpace.single
abbrev BU:=@EuclideanSpace.proj
abbrev BV:=@ContinuousLinearMap.apply ℝ
abbrev BX:=@contDiff_const
abbrev Bb:=@contDiff_id
abbrev Bj:=@hasDerivAt_id
abbrev Bk:=@hasFDerivAt_id
abbrev Bm:=@Filter.Eventually.of_forall
abbrev Bq:=@nhdsWithin_le_nhds
abbrev Bx:=(WithLp.equiv 2 (Fin 3→ℝ)).symm
abbrev CF:=@sq_pos_of_pos
abbrev CJ:=@pow_ne_zero
open Real Set Filter Metric Function MeasureTheory EuclideanSpace
open scoped Real
abbrev Euc (n:ℕ):Type:=EuclideanSpace ℝ (Fin n)
def Am (u v:Euc 3):Euc 3 :=
 Bx ![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0]
def Aj (f:Euc 2→ℝ) (i:Fin 2) (x:Euc 2):ℝ :=fderiv ℝ f x (BT i 1)
def At (F:Euc 2→Euc 3) (i:Fin 2) (x:Euc 2):Euc 3 :=fderiv ℝ F x (BT i 1)
def Aa (F:Euc 2→Euc 3) (x:Euc 2):Euc 3 :=
 (‖Am (At F 0 x) (At F 1 x)‖)⁻¹ • Am (At F 0 x) (At F 1 x)
def BE (F:Euc 2→Euc 3) (i j:Fin 2) (x:Euc 2):ℝ :=
 @inner ℝ (Euc 3) _ (At (At F j) i x) (Aa F x)
def Au (g:Euc 2→Fin 2→Fin 2→ℝ) (x:Euc 2):ℝ :=g x 0 0*g x 1 1-g x 0 1*g x 1 0
def Av (g:Euc 2→Fin 2→Fin 2→ℝ) (x:Euc 2) (i j:Fin 2):ℝ :=
 (if i=j then g x (1-i) (1-j) else -g x i j)/Au g x
def As (g:Euc 2→Fin 2→Fin 2→ℝ) (k i j:Fin 2) (x:Euc 2):ℝ :=
 (1/2:ℝ) * ∑ l:Fin 2,Av g x k l *
  (Aj (fun y=>g y j l) i x+Aj (fun y=>g y i l) j x - Aj (fun y=>g y i j) l x)
def Aw (g:Euc 2→Fin 2→Fin 2→ℝ) (l i j k:Fin 2) (x:Euc 2):ℝ :=
 Aj (As g l j k) i x-Aj (As g l i k) j x +
  ∑ m:Fin 2,(As g l i m x*As g m j k x-As g l j m x*As g m i k x)
def ric (g:Euc 2→Fin 2→Fin 2→ℝ) (j k:Fin 2) (x:Euc 2):ℝ :=∑ i:Fin 2,Aw g i i j k x
def Ax (g:Euc 2→Fin 2→Fin 2→ℝ) (x:Euc 2):ℝ :=∑ j:Fin 2,∑ k:Fin 2,Av g x j k*ric g j k x
def Ab (x:Euc 2):Euc 3 :=Bx ![x 0,x 1,√(1-(x 0^2+x 1^2)^2)]
lemma qM {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g:E→ℝ} {x:E} (hf:BM f x) (hg:BM g x) (h:g x≠0) :
  BM (fun y=>f y/g y) x:=hf.div hg h
lemma qH {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g:E→ℝ} {s:Set E} (hf:BL f s) (hg:BL g s)
  (h:∀ x∈s,g x≠0):BL (fun y=>f y/g y) s:=hf.div hg h
lemma q2 {f₁ f₂:Euc 2→ℝ} {x:Euc 2} (h:f₁=ᶠ[nhds x] f₂) (c:Fin 2) :
  Aj f₁ c x=Aj f₂ c x:=by
 simp only[Aj,h.fderiv_eq]
lemma qA {α β:Type*} [TopologicalSpace β] {f:α→β} {l:Filter α}
  {b:β} {s:Set β} (h1:Tendsto f l (nhds b)) (h2:∀ᶠ a in l,f a∈s) :
  Tendsto f l (nhdsWithin b s) :=
 Filter.tendsto_inf.mpr ⟨h1,Filter.tendsto_principal.mpr h2⟩
lemma qm {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f:E→ℝ} {x:E} (hf:BM f x) (hne:f x≠0) :
  BM (fun y=>√(f y)) x:=hf.sqrt hne
lemma qn {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f:E→ℝ} {s:Set E} (hf:BL f s) (hne:∀ x∈s,f x≠0) :
  BL (fun y=>√(f y)) s:=hf.sqrt hne
lemma q5 {f:ℝ→ℝ} {x:ℝ} (hf:BM f x) :
  BM (deriv f) x :=
 (BV ℝ (1:ℝ)).contDiff.contDiffAt.comp x
  (hf.fderiv_right (m:=∞) (by simp))
lemma q9 {f:Euc 2→ℝ} {x:Euc 2} (hf:BM f x)
  (c:Fin 2):BM (Aj f c) x :=
 (BV ℝ (BT c (1:ℝ))).contDiff.contDiffAt.comp x
  (hf.fderiv_right (m:=∞) (by simp))
lemma q7 {F:Euc 2→Euc 3} {x:Euc 2} (hF:BM F x)
  (c:Fin 2):BM (At F c) x :=
 (BV (Euc 3) (BT c (1:ℝ))).contDiff.contDiffAt.comp x
  (hF.fderiv_right (m:=∞) (by simp))
def e2 (a b:ℝ):Euc 2:=(WithLp.equiv 2 (Fin 2→ℝ)).symm ![a,b]
lemma qG (a b:ℝ):e2 a b 0=a:=rfl
lemma qI (a b:ℝ):e2 a b 1=b:=rfl
lemma qJ:e2 0 0=0:=by
 ext i; fin_cases i<;>rfl
lemma qL (a b:ℝ):‖e2 a b‖^2=a^2+b^2:=by
 rw[norm_sq_eq];simp[Fin.sum_univ_two,e2]
lemma qf (x:Euc 2):‖x‖^2=x 0^2+x 1^2:=by
 rw[norm_sq_eq];simp[Fin.sum_univ_two,norm_eq_abs,sq_abs]
def Ap:Set (Euc 2):=ball (0:Euc 2) (1/2:ℝ)
lemma qs {x:Euc 2} (hx:x∈Ap):x 0^2+x 1^2<1/4:=by
 have h1:‖x‖<1/2:=by simpa [Ap,dist_zero_right] using hx
 have h2:0≤‖x‖:=norm_nonneg x;rw[← qf];nlinarith
lemma q4 {x:Euc 2} (hx:x∈Ap) :
  0<1-(x 0^2+x 1^2)^2:=by
 have hq:=qs hx;have hq0:0≤x 0^2+x 1^2:=by positivity
 nlinarith
lemma qi {ε:ℝ} {U:Set (Euc 2)} (hU:IsOpen U) {f:ℝ × Euc 2→ℝ} (hf:BL f (Ico 0 ε×ˢU))
  {t:ℝ} (ht:t∈Ico 0 ε) {x:Euc 2} (hx:x∈U) (i:Fin 2) :
  Aj (fun y=>BP (fun s=>f (s,y)) (Ico 0 ε) t) i x =
   BP (fun s=>Aj (fun y=>f (s,y)) i x) (Ico 0 ε) t:=by
 have hε:0 < ε:=lt_of_le_of_lt ht.1 ht.2
 have hi:UniqueDiffOn ℝ (Ico 0 ε×ˢU):=UniqueDiffOn.prod (uniqueDiffOn_Ico 0 ε) hU.uniqueDiffOn
 have h9:(t,x)∈Ico 0 ε×ˢU:=⟨ht,hx⟩;let vt:ℝ × Euc 2:=(1,0);let vx:ℝ × Euc 2:=(0,BT i 1)
 have hl:∀ q∈Ico 0 ε×ˢU,BP (fun s=>f (s,q.2)) (Ico 0 ε) q.1 =
    fderivWithin ℝ f (Ico 0 ε×ˢU) q vt:=by
  intro q hq
  have hd:HasFDerivWithinAt f (fderivWithin ℝ f (Ico 0 ε×ˢU) q)
    (Ico 0 ε×ˢU) q :=
   (hf.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hg:BS (fun s:ℝ=>(s,q.2)) vt (Ico 0 ε) q.1 :=
   (hasDerivWithinAt_id q.1 (Ico 0 ε)).prodMk (hasDerivWithinAt_const q.1 (Ico 0 ε) q.2)
  have h4:BS (fun s=>f (s,q.2))
    (fderivWithin ℝ f (Ico 0 ε×ˢU) q vt) (Ico 0 ε) q.1 :=
   hd.comp_hasDerivWithinAt q.1 hg (show MapsTo _ (Ico 0 ε) (Ico 0 ε×ˢU) from fun s hs=>⟨hs,hq.2⟩)
  exact h4.derivWithin (uniqueDiffOn_Ico 0 ε q.1 hq.1)
 have hj:∀ q∈Ico 0 ε×ˢU,Aj (fun y=>f (q.1,y)) i q.2 =
    fderivWithin ℝ f (Ico 0 ε×ˢU) q vx:=by
  intro q hq
  have hd:HasFDerivWithinAt f (fderivWithin ℝ f (Ico 0 ε×ˢU) q)
    (Ico 0 ε×ˢU) q :=
   (hf.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hg:BR (fun y:Euc 2=>(q.1,y))
    (ContinuousLinearMap.inr ℝ ℝ (Euc 2)) q.2 :=
   (hasFDerivAt_const q.1 q.2).prodMk (Bk q.2)
  have ha:MapsTo (fun y:Euc 2=>(q.1,y)) U (Ico 0 ε×ˢU) :=fun y hy=>⟨hq.1,hy⟩
  have h4:=hd.comp q.2 hg.hasFDerivWithinAt ha
  have hm:BR (fun y:Euc 2=>f (q.1,y)) _ q.2 :=h4.hasFDerivAt (hU.mem_nhds hq.2)
  simpa [Aj,vx] using congrArg (fun L=>L (BT i 1)) hm.fderiv
 have hb:BL (fderivWithin ℝ f (Ico 0 ε×ˢU)) (Ico 0 ε×ˢU) :=
  hf.fderivWithin hi (m:=∞) (by simp)
 have hc:Aj (fun y=>BP (fun s=>f (s,y)) (Ico 0 ε) t) i x =
   (fderivWithin ℝ (fderivWithin ℝ f (Ico 0 ε×ˢU))
    (Ico 0 ε×ˢU) (t,x) vx) vt:=by
  have hd:=(hb.differentiableOn (by simp) (t,x) h9).hasFDerivWithinAt
  have hg:BR (fun y:Euc 2=>(t,y)) (ContinuousLinearMap.inr ℝ ℝ (Euc 2)) x :=
   (hasFDerivAt_const t x).prodMk (Bk x)
  have h4:=(hd.comp x hg.hasFDerivWithinAt (fun y hy=>⟨ht,hy⟩)).hasFDerivAt (hU.mem_nhds hx)
  have hn:(fun y=>BP (fun s=>f (s,y)) (Ico 0 ε) t)=ᶠ[nhds x]
    (fun y=>fderivWithin ℝ f (Ico 0 ε×ˢU) (t,y) vt):=by
   filter_upwards [hU.mem_nhds hx] with y hy using hl (t,y) ⟨ht,hy⟩
  have h1:=((BV ℝ vt).hasFDerivAt.comp x h4).congr_of_eventuallyEq hn
  simpa [Aj,vx] using congrArg (fun L=>L (BT i 1)) h1.fderiv
 have he:BP (fun s=>Aj (fun y=>f (s,y)) i x) (Ico 0 ε) t =
   (fderivWithin ℝ (fderivWithin ℝ f (Ico 0 ε×ˢU))
    (Ico 0 ε×ˢU) (t,x) vt) vx:=by
  have hd:=(hb.differentiableOn (by simp) (t,x) h9).hasFDerivWithinAt
  have hg:BS (fun s:ℝ=>(s,x)) vt (Ico 0 ε) t :=
   (hasDerivWithinAt_id t (Ico 0 ε)).prodMk (hasDerivWithinAt_const t (Ico 0 ε) x)
  have h4:=((BV ℝ vx).hasFDerivAt.comp_hasDerivWithinAt t
   (hd.comp_hasDerivWithinAt t hg (show MapsTo _ (Ico 0 ε) (Ico 0 ε×ˢ_) from fun s hs=>⟨hs,
     hx⟩))).congr
   (fun s hs=>hj (s,x) ⟨hs,hx⟩) (hj (t,x) h9)
  exact h4.derivWithin (uniqueDiffOn_Ico 0 ε t ht)
 rw[hc,he]
 have h5:∀ s∈Ioo 0 ε,(fderivWithin ℝ (fderivWithin ℝ f (Ico 0 ε×ˢU))
    (Ico 0 ε×ˢU) (s,x) vx) vt =
   (fderivWithin ℝ (fderivWithin ℝ f (Ico 0 ε×ˢU))
    (Ico 0 ε×ˢU) (s,x) vt) vx:=by
  intro s hs
  have h7:Ico 0 ε×ˢU∈nhds (s,x) :=
   Filter.mem_of_superset ((isOpen_Ioo.prod hU).mem_nhds ⟨hs,hx⟩)
    (fun q hq=>⟨Set.Ioo_subset_Ico_self hq.1,hq.2⟩)
  have ho:BM f (s,x):=hf.contDiffAt h7
  have heq1:fderivWithin ℝ f (Ico 0 ε×ˢU)=ᶠ[nhds (s,x)] fderiv ℝ f:=by
   filter_upwards [(isOpen_Ioo.prod hU).mem_nhds ⟨hs,hx⟩] with q hq
   exact fderivWithin_of_mem_nhds
    (Filter.mem_of_superset ((isOpen_Ioo.prod hU).mem_nhds hq)
     (fun z hz=>⟨Set.Ioo_subset_Ico_self hz.1,hz.2⟩))
  have heq2:fderivWithin ℝ (fderivWithin ℝ f (Ico 0 ε×ˢU))
    (Ico 0 ε×ˢU) (s,x)=fderiv ℝ (fderiv ℝ f) (s,x):=by
   rw[fderivWithin_of_mem_nhds h7];exact EventuallyEq.fderiv_eq heq1
  rw[heq2]
  exact (ho.isSymmSndFDerivAt (by rw[minSmoothness_of_isRCLikeNormedField]; exact
                                   WithTop.coe_le_coe.mpr le_top)).eq vx vt
 have hh:ContinuousOn (fderivWithin ℝ (fderivWithin ℝ f (Ico 0 ε×ˢU)) (Ico 0 ε×ˢU))
   (Ico 0 ε×ˢU) :=
  (hb.fderivWithin hi (m:=∞) (by simp)).continuousOn
 have hk:t∈closure (Ioo 0 ε):=by
  rw[closure_Ioo hε.ne]; exact Ico_subset_Icc_self ht
 rw[mem_closure_iff_seq_limit] at hk;obtain⟨u,hu_mem,hu_lim⟩:=hk
 have h8:Tendsto (fun n=>(u n,x)) atTop (nhds (t,x)) :=hu_lim.prodMk_nhds tendsto_const_nhds
 have hp:Tendsto (fun n=>(u n,x)) atTop
   (nhdsWithin (t,x) (Ico 0 ε×ˢU)) :=
  qA h8 (Bm fun n =>
   ⟨Set.Ioo_subset_Ico_self (hu_mem n),hx⟩)
 have h6:=(hh.continuousWithinAt h9).tendsto.comp hp
 have hr:=((BV (ℝ × Euc 2 →L[ℝ] ℝ) vx).continuous.tendsto _).comp h6
 have hL:=((BV ℝ vt).continuous.tendsto _).comp hr
 have hu:=((BV (ℝ × Euc 2 →L[ℝ] ℝ) vt).continuous.tendsto _).comp h6
 have hR:=((BV ℝ vx).continuous.tendsto _).comp hu
 exact tendsto_nhds_unique hL (hR.congr fun n=>(h5 (u n) (hu_mem n)).symm)
lemma q1 {ε:ℝ} (_hε:0 < ε) {U:Set (Euc 2)} (hU:IsOpen U)
  {f:ℝ × Euc 2→ℝ} (hf:BL f (Ico 0 ε×ˢU)) :
  BL (fun q:ℝ × Euc 2=>BP (fun s=>f (s,q.2)) (Ico 0 ε) q.1)
   (Ico 0 ε×ˢU):=by
 have h4:UniqueDiffOn ℝ (Ico 0 ε×ˢU):=UniqueDiffOn.prod (uniqueDiffOn_Ico 0 ε) hU.uniqueDiffOn
 let vt:ℝ × Euc 2:=(1,0)
 have h5:BL
   (fun q=>fderivWithin ℝ f (Ico 0 ε×ˢU) q vt) (Ico 0 ε×ˢU) :=
  (BV ℝ vt).contDiff.comp_contDiffOn
   (hf.fderivWithin h4 (m:=∞) (by simp))
 refine h5.congr fun q hq => ?_
 have hd:=(hf.differentiableOn (by simp) q hq).hasFDerivWithinAt
 have hg:BS (fun s:ℝ=>(s,q.2)) vt (Ico 0 ε) q.1 :=
  (hasDerivWithinAt_id q.1 (Ico 0 ε)).prodMk (hasDerivWithinAt_const q.1 (Ico 0 ε) q.2)
 exact (hd.comp_hasDerivWithinAt q.1 hg (show MapsTo _ (Ico 0 ε) (Ico 0 ε×ˢU) from fun s hs=>⟨hs,
   hq.2⟩)).derivWithin
  (uniqueDiffOn_Ico 0 ε q.1 hq.1)
lemma q6 {ε:ℝ} (_hε:0 < ε) {U:Set (Euc 2)} (hU:IsOpen U)
  {f:ℝ × Euc 2→ℝ} (hf:BL f (Ico 0 ε×ˢU)) (i:Fin 2) :
  BL (fun q:ℝ × Euc 2=>Aj (fun y=>f (q.1,y)) i q.2)
   (Ico 0 ε×ˢU):=by
 have h5:UniqueDiffOn ℝ (Ico 0 ε×ˢU):=UniqueDiffOn.prod (uniqueDiffOn_Ico 0 ε) hU.uniqueDiffOn
 let vx:ℝ × Euc 2:=(0,BT i 1)
 have h6:BL
   (fun q=>fderivWithin ℝ f (Ico 0 ε×ˢU) q vx) (Ico 0 ε×ˢU) :=
  (BV ℝ vx).contDiff.comp_contDiffOn
   (hf.fderivWithin h5 (m:=∞) (by simp))
 refine h6.congr fun q hq => ?_
 have hd:=(hf.differentiableOn (by simp) q hq).hasFDerivWithinAt
 have hg:BR (fun y:Euc 2=>(q.1,y))
   (ContinuousLinearMap.inr ℝ ℝ (Euc 2)) q.2 :=
  (hasFDerivAt_const q.1 q.2).prodMk (Bk q.2)
 have h4:MapsTo (fun y:Euc 2=>(q.1,y)) U (Ico 0 ε×ˢU) :=fun y hy=>⟨hq.1,hy⟩
 have h7:=(hd.comp q.2 hg.hasFDerivWithinAt h4).hasFDerivAt (hU.mem_nhds hq.2)
 simpa [Aj,vx,Function.comp_def] using congrArg (fun L=>L (BT i 1)) h7.fderiv
lemma qb (u v:Euc 3) : @inner ℝ (Euc 3) _ u (Am u v)=0:=by
 simp[Am,inner_eq_star_dotProduct,Fin.sum_univ_three,dotProduct];ring
lemma qa (u v:Euc 3) : @inner ℝ (Euc 3) _ v (Am u v)=0:=by
 simp[Am,inner_eq_star_dotProduct,Fin.sum_univ_three,dotProduct];ring
lemma qc (u v:Euc 3) :
  ‖Am u v‖^2 =
   @inner ℝ (Euc 3) _ u u * @inner ℝ (Euc 3) _ v v-(@inner ℝ (Euc 3) _ u v)^2:=by
 rw[real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_sq_eq,norm_sq_eq,norm_sq_eq]
 simp[Am,inner_eq_star_dotProduct,Fin.sum_univ_three,dotProduct,sq_abs];ring
lemma qK {U:Set (Euc 2)} (hU:IsOpen U) {f:Euc 2→ℝ}
  (hf:BL f U) {x:Euc 2} (hx:x∈U) (i j:Fin 2) :
  Aj (Aj f j) i x=Aj (Aj f i) j x:=by
 have h4:BM f x:=hf.contDiffAt (hU.mem_nhds hx)
 have h1:Aj (Aj f j) i x =
   (fderiv ℝ (fderiv ℝ f) x (BT i 1)) (BT j 1):=by
  have h5:DifferentiableAt ℝ (fderiv ℝ f) x :=
   (h4.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hc:=((BV ℝ (BT j 1)).hasFDerivAt.comp x h5.hasFDerivAt)
  exact congrArg (fun L=>L (BT i 1)) hc.fderiv
 have h2:Aj (Aj f i) j x =
   (fderiv ℝ (fderiv ℝ f) x (BT j 1)) (BT i 1):=by
  have h5:DifferentiableAt ℝ (fderiv ℝ f) x :=
   (h4.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hc:=((BV ℝ (BT i 1)).hasFDerivAt.comp x h5.hasFDerivAt)
  exact congrArg (fun L=>L (BT j 1)) hc.fderiv
 rw[h1,h2]
 exact (h4.isSymmSndFDerivAt (by rw[minSmoothness_of_isRCLikeNormedField]; exact
                                  WithTop.coe_le_coe.mpr le_top)).eq _ _
lemma qj {U:Set (Euc 2)} (hU:IsOpen U) {F:Euc 2→Euc 3}
  (hF:BL F U) {x:Euc 2} (hx:x∈U) (i j:Fin 2) :
  At (At F j) i x=At (At F i) j x:=by
 have h4:BM F x:=hF.contDiffAt (hU.mem_nhds hx)
 have h5:DifferentiableAt ℝ (fderiv ℝ F) x :=
  (h4.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
 have h1:At (At F j) i x =
   (fderiv ℝ (fderiv ℝ F) x (BT i 1)) (BT j 1):=by
  have hc:=(BV (Euc 3) (BT j 1)).hasFDerivAt.comp x h5.hasFDerivAt
  exact congrArg (fun L=>L (BT i 1)) hc.fderiv
 have h2:At (At F i) j x =
   (fderiv ℝ (fderiv ℝ F) x (BT j 1)) (BT i 1):=by
  have hc:=(BV (Euc 3) (BT i 1)).hasFDerivAt.comp x h5.hasFDerivAt
  exact congrArg (fun L=>L (BT j 1)) hc.fderiv
 rw[h1,h2]
 exact (h4.isSymmSndFDerivAt (by rw[minSmoothness_of_isRCLikeNormedField]; exact
                                  WithTop.coe_le_coe.mpr le_top)).eq _ _
lemma qt {F G:Euc 2→Euc 3} {x:Euc 2}
  (hF:DifferentiableAt ℝ F x) (hG:DifferentiableAt ℝ G x) (i:Fin 2) :
  Aj (fun y => @inner ℝ (Euc 3) _ (F y) (G y)) i x =
   @inner ℝ (Euc 3) _ (At F i x) (G x) + @inner ℝ (Euc 3) _ (F x) (At G i x):=by
 have h:=congrArg (fun L=>L (BT i 1)) (hF.hasFDerivAt.inner ℝ hG.hasFDerivAt).fderiv
 simpa [Aj,At,add_comm] using h
lemma qu {U:Set (Euc 2)} (hU:IsOpen U) {F:Euc 2→Euc 3}
  (hF:BL F U) {g:Euc 2→Fin 2→Fin 2→ℝ}
  (hg:∀ y∈U,∀ i j:Fin 2,g y i j = @inner ℝ (Euc 3) _ (At F i y) (At F j y))
  {x:Euc 2} (hx:x∈U) (hdet:0 < Au g x) (i j:Fin 2) :
  At (At F j) i x =
   (∑ k:Fin 2,As g k i j x•At F k x)+BE F i j x•Aa F x:=by
 have hh:∀ k:Fin 2,BM (At F k) x:=fun k =>
  q7 (hF.contDiffAt (hU.mem_nhds hx)) k
 have h6:∀ l:Fin 2,@inner ℝ (Euc 3) _ (At (At F j) i x) (At F l x) =
    (1/2:ℝ)*(Aj (fun y=>g y j l) i x+Aj (fun y=>g y i l) j x -
     Aj (fun y=>g y i j) l x):=by
  intro l
  have hf:∀ a b c:Fin 2,Aj (fun y=>g y a b) c x =
     @inner ℝ (Euc 3) _ (At (At F a) c x) (At F b x) +
      @inner ℝ (Euc 3) _ (At F a x) (At (At F b) c x):=by
   intro a b c
   have hi:(fun y=>g y a b)=ᶠ[nhds x]
     (fun y => @inner ℝ (Euc 3) _ (At F a y) (At F b y)):=by
    filter_upwards [hU.mem_nhds hx] with y hy using hg y hy a b
   rw[show Aj (fun y=>g y a b) c x =
     Aj (fun y => @inner ℝ (Euc 3) _ (At F a y) (At F b y)) c x from
    q2 hi _]
   exact qt ((hh a).differentiableAt (by simp))
    ((hh b).differentiableAt (by simp)) c
  rw[hf j l i,hf i l j,hf i j l,qj hU hF hx j i,qj hU hF hx l i,qj hU hF hx l j]
  simp only[real_inner_comm (At F _ x)];ring
 have ha:‖Am (At F 0 x) (At F 1 x)‖^2=Au g x:=by
  rw[qc,← hg x hx 0 0,← hg x hx 1 1,← hg x hx 0 1,Au,
   show g x 1 0=g x 0 1 by rw[hg x hx 1 0,hg x hx 0 1,real_inner_comm],sq]
 have h5:0<‖Am (At F 0 x) (At F 1 x)‖:=by
  have hj:‖Am (At F 0 x) (At F 1 x)‖≠0:=by
   intro h0; rw[h0] at ha; linarith
  exact lt_of_le_of_ne (norm_nonneg _) hj.symm
 have h7 : @inner ℝ (Euc 3) _ (Aa F x) (At F 0 x)=0:=by
  rw[Aa,real_inner_smul_left,real_inner_comm (At F 0 _),qb,mul_zero]
 have h8 : @inner ℝ (Euc 3) _ (Aa F x) (At F 1 x)=0:=by
  rw[Aa,real_inner_smul_left,real_inner_comm (At F 1 _),qa,mul_zero]
 have hb : @inner ℝ (Euc 3) _ (Aa F x) (Aa F x)=1:=by
  rw[real_inner_self_eq_norm_sq,Aa,norm_smul,norm_eq_abs,abs_inv,
   abs_norm,inv_mul_cancel₀ h5.ne',one_pow]
 set h4:=At (At F j) i x - ((∑ k:Fin 2,As g k i j x•At F k x)+BE F i j x•Aa F x)
 have hc:g x 1 0=g x 0 1:=by rw[hg x hx 1 0,hg x hx 0 1,real_inner_comm]
 have h9:Au g x≠0:=hdet.ne'
 have hk : @inner ℝ (Euc 3) _ h4 (At F 0 x)=0:=by
  simp only[h4,inner_sub_left,inner_add_left,real_inner_smul_left,
   Fin.sum_univ_two,h7,h6,As,Av,← hg x hx]
  have:(1-(0:Fin 2))=1:=rfl
  have:(1-(1:Fin 2))=0:=rfl
  simp only[↓reduceIte,Fin.zero_ne_one,one_ne_zero,this,hc];field_simp[h9]
  simp[Au,hc]; ring
 have hl : @inner ℝ (Euc 3) _ h4 (At F 1 x)=0:=by
  simp only[h4,inner_sub_left,inner_add_left,real_inner_smul_left,
   Fin.sum_univ_two,h8,h6,As,Av,← hg x hx]
  have hm:(1-(0:Fin 2))=1:=rfl;have hn:(1-(1:Fin 2))=0:=rfl
  simp only[↓reduceIte,Fin.zero_ne_one,one_ne_zero,hm,hn,hc];field_simp[h9]
  simp[Au,hc]; ring
 have ho : @inner ℝ (Euc 3) _ h4 (Aa F x)=0:=by
  simp only[h4,inner_sub_left,inner_add_left,real_inner_smul_left,
   Fin.sum_univ_two,Fin.isValue,hb,BE]
  rw[real_inner_comm (Aa F x) (At F 0 x),h7,
   real_inner_comm (Aa F x) (At F 1 x),h8]; ring
 have hp : @inner ℝ (Euc 3) _ h4 (Am (At F 0 x) (At F 1 x))=0:=by
  have hq:Am (At F 0 x) (At F 1 x) =
    ‖Am (At F 0 x) (At F 1 x)‖•Aa F x:=by
   rw[Aa,smul_smul,mul_inv_cancel₀ h5.ne',one_smul]
  rw[hq,real_inner_smul_right,ho,mul_zero]
 have hd:h4=0:=by
  set u:=At F 0 x;set v:=At F 1 x
  have he:(‖Am u v‖^2)*(h4 0^2+h4 1^2+h4 2^2) =
    ((v 1*(u 0*v 1-u 1*v 0)-v 2*(u 2*v 0-u 0*v 2)) *
      @inner ℝ (Euc 3) _ h4 u -
     (u 1*(u 0*v 1-u 1*v 0)-u 2*(u 2*v 0-u 0*v 2)) *@inner ℝ (Euc 3) _ h4 v +
     (u 1*v 2-u 2*v 1) * @inner ℝ (Euc 3) _ h4 (Am u v))*h4 0 +
    ((v 2*(u 1*v 2-u 2*v 1)-v 0*(u 0*v 1-u 1*v 0)) *
      @inner ℝ (Euc 3) _ h4 u -
     (u 2*(u 1*v 2-u 2*v 1)-u 0*(u 0*v 1-u 1*v 0)) *@inner ℝ (Euc 3) _ h4 v +
     (u 2*v 0-u 0*v 2) * @inner ℝ (Euc 3) _ h4 (Am u v))*h4 1 +
    ((v 0*(u 2*v 0-u 0*v 2)-v 1*(u 1*v 2-u 2*v 1)) *
      @inner ℝ (Euc 3) _ h4 u -
     (u 0*(u 2*v 0-u 0*v 2)-u 1*(u 1*v 2-u 2*v 1)) *@inner ℝ (Euc 3) _ h4 v +
     (u 0*v 1-u 1*v 0) * @inner ℝ (Euc 3) _ h4 (Am u v))*h4 2:=by
   have c0:Am u v 0=u 1*v 2-u 2*v 1:=rfl;have c1:Am u v 1=u 2*v 0-u 0*v 2:=rfl
   have c2:Am u v 2=u 0*v 1-u 1*v 0:=rfl;rw[norm_sq_eq]
   simp only[inner_eq_star_dotProduct,Fin.sum_univ_three,Fin.isValue,
    dotProduct,norm_eq_abs,sq_abs,star_trivial,c0,c1,c2]
   ring
  rw[hk,hl,hp] at he;simp only[mul_zero,sub_zero,add_zero,zero_mul] at he
  have hr:0<‖Am u v‖^2:=CF h5;have hs:h4 0^2+h4 1^2+h4 2^2=0:=by nlinarith
  have d0:h4 0=0:=by nlinarith[sq_nonneg (h4 0),sq_nonneg (h4 1),sq_nonneg (h4 2)]
  have d1:h4 1=0:=by nlinarith[sq_nonneg (h4 0),sq_nonneg (h4 1),sq_nonneg (h4 2)]
  have d2:h4 2=0:=by nlinarith[sq_nonneg (h4 0),sq_nonneg (h4 1),sq_nonneg (h4 2)]
  exact (equiv (Fin 3) ℝ).injective (funext fun m=>by fin_cases m<;>assumption)
 exact sub_eq_zero.mp hd
lemma gauss_theorema_egregium {U:Set (Euc 2)} (hU:IsOpen U) {F:Euc 2→Euc 3}
  (hF:BL F U) {g:Euc 2→Fin 2→Fin 2→ℝ}
  (hg:∀ y∈U,∀ i j:Fin 2,g y i j = @inner ℝ (Euc 3) _ (At F i y) (At F j y))
  {x:Euc 2} (hx:x∈U) (hdet:0 < Au g x) :
  (1/2:ℝ)*Ax g x*Au g x=BE F 0 0 x*BE F 1 1 x-BE F 0 1 x^2:=by
 have hi:BO (Au g) x:=by
  have v3:∀ k:Fin 2,BM (At F k) x:=fun k =>
   q7 (hF.contDiffAt (hU.mem_nhds hx)) k
  have hP:∀ i j:Fin 2,BO (fun y=>g y i j) x:=fun i j =>
   (((v3 i).inner ℝ (v3 j)).congr_of_eventuallyEq
    (by filter_upwards [hU.mem_nhds hx] with y hy using hg y hy i j)).continuousAt
  exact ((hP 0 0).mul (hP 1 1)).sub ((hP 0 1).mul (hP 1 0))
 have hj:∀ᶠ y in nhds x,y∈U∧0 < Au g y :=
  Filter.inter_mem (hU.mem_nhds hx) (hi.eventually (lt_mem_nhds hdet))
 have h7:∀ k:Fin 2,BM (At F k) x:=fun k =>
  q7 (hF.contDiffAt (hU.mem_nhds hx)) k
 have hH:∀ j k:Fin 2,BM (At (At F k) j) x:=fun j k =>
  q7 (h7 k) j
 have h8:∀ i j:Fin 2,BM (fun y=>g y i j) x:=fun i j =>
  ((h7 i).inner ℝ (h7 j)).congr_of_eventuallyEq
   (by filter_upwards [hU.mem_nhds hx] with y hy using hg y hy i j)
 have hh:BM (Au g) x :=((h8 0 0).mul (h8 1 1)).sub ((h8 0 1).mul (h8 1 0))
 have hs:∀ i j:Fin 2,BM (fun y=>Av g y i j) x:=by
  intro i j
  by_cases hij:i=j
  · have hQ:BM (fun y=>g y (1-i) (1-j)/Au g y) x :=
     (h8 (1-i) (1-j)).div hh hdet.ne'
    simpa only [Av,hij,↓reduceIte] using hQ
  · have hQ:BM (fun y => -g y i j/Au g y) x :=
     (h8 i j).neg.div hh hdet.ne'
    simpa only [Av,hij,↓reduceIte] using hQ
 have ha:∀ k i j:Fin 2,BM (As g k i j) x:=by
  intro k i j
  have hp:∀ a b c:Fin 2,BM (Aj (fun y=>g y a b) c) x:=fun a b c =>
   q9 (h8 a b) c
  exact contDiffAt_const.mul (ContDiffAt.sum fun l _ =>
   (hs k l).mul (((hp j l i).add (hp i l j)).sub (hp i j l)))
 have h9:0<‖Am (At F 0 x) (At F 1 x)‖:=by
  have v6:‖Am (At F 0 x) (At F 1 x)‖^2=Au g x:=by
   rw[qc,← hg x hx 0 0,← hg x hx 1 1,← hg x hx 0 1,Au,
    show g x 1 0=g x 0 1 by rw[hg x hx 1 0,hg x hx 0 1,real_inner_comm],sq]
  have v7:‖Am (At F 0 x) (At F 1 x)‖≠0:=fun h0=>by rw[h0] at v6; linarith
  exact lt_of_le_of_ne (norm_nonneg _) v7.symm
 have hb:BM (fun y=>Am (At F 0 y) (At F 1 y)) x:=by
  rw[show (fun y=>Am (At F 0 y) (At F 1 y)) =
    Bx∘fun y i =>
     (Am (At F 0 y) (At F 1 y)) i from rfl]
  refine(equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun m => ?_)
  have hc:∀ k (r:Fin 3),BM (fun y=>At F k y r) x:=fun k r =>
   (BU (𝕜 := ℝ) r).contDiff.contDiffAt.comp x (h7 k)
  fin_cases m<;>simp[Am]
  · exact ((hc 0 1).mul (hc 1 2)).sub ((hc 0 2).mul (hc 1 1))
  · exact ((hc 0 2).mul (hc 1 0)).sub ((hc 0 0).mul (hc 1 2))
  · exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
 have ho:BM (Aa F) x:=by
  have hR:BM (fun y=>‖Am (At F 0 y) (At F 1 y)‖) x :=
   (contDiffAt_norm ℝ (norm_pos_iff.mp h9)).comp x hb
  exact (hR.inv h9.ne').smul hb
 have ht:∀ i j:Fin 2,BM (BE F i j) x:=fun i j =>
  (hH i j).inner ℝ ho
 have hu:∀ k:Fin 2,@inner ℝ (Euc 3) _ (Aa F x) (At F k x)=0:=by
  intro k; fin_cases k
  · rw[Fin.zero_eta,Aa,real_inner_smul_left,real_inner_comm,qb,mul_zero]
  · rw[Fin.mk_one,Aa,real_inner_smul_left,real_inner_comm,qa,mul_zero]
 have he:∀ i k:Fin 2,
   @inner ℝ (Euc 3) _ (At (Aa F) i x) (At F k x) = -BE F i k x:=by
  intro i k
  have hS:(fun y => @inner ℝ (Euc 3) _ (Aa F y) (At F k y))=ᶠ[nhds x] 0:=by
   filter_upwards [hU.mem_nhds hx] with y _
   fin_cases k
   · simp only[Fin.zero_eta,Pi.zero_apply,Aa,real_inner_smul_left]
     rw[real_inner_comm,qb,mul_zero]
   · simp only[Fin.mk_one,Pi.zero_apply,Aa,real_inner_smul_left]
     rw[real_inner_comm,qa,mul_zero]
  have h0:Aj (fun y => @inner ℝ (Euc 3) _ (Aa F y) (At F k y)) i x=0:=by
   rw[show Aj (fun y => @inner ℝ (Euc 3) _ (Aa F y) (At F k y)) i x =
     Aj 0 i x from q2 hS _]
   simp[Aj]
  rw[qt (ho.differentiableAt (by simp))
   ((h7 k).differentiableAt (by simp)) i,
   real_inner_comm (At (At F k) i x),show @inner ℝ (Euc 3) _ (At (At F k) i x)
    (Aa F x)=BE F i k x from rfl] at h0
  linarith
 have h4:∀ q i j k:Fin 2,(∑ l:Fin 2,Aw g l i j k x*g x l q) =
    BE F j k x*BE F i q x-BE F i k x*BE F j q x:=by
  intro q i j k
  have hO:At (At (At F k) j) i x=At (At (At F k) i) j x:=by
   have h1:BL (At F k) U:=fun y hy =>
    (q7 (hF.contDiffAt (hU.mem_nhds hy)) k).contDiffWithinAt
   exact qj hU h1 hx i j
  have h5:∀ a b:Fin 2,@inner ℝ (Euc 3) _ (At (At (At F k) b) a x) (At F q x) =
     (∑ l:Fin 2,(Aj (As g l b k) a x*g x l q +
      ∑ m:Fin 2,As g m b k x*As g l a m x*g x l q)) -
     BE F b k x*BE F a q x:=by
   intro a b
   have hS:At (At F k) b=ᶠ[nhds x] fun y =>
     (∑ l:Fin 2,As g l b k y•At F l y)+BE F b k y•Aa F y:=by
    filter_upwards [hj] with y ⟨hyU,hydet⟩
    exact qu hU hF hg hyU hydet b k
   have v8:At (At (At F k) b) a x =
     (∑ l:Fin 2,(Aj (As g l b k) a x•At F l x +As g l b k x•At (At F l) a x)) +
     (Aj (BE F b k) a x•Aa F x +
      BE F b k x•At (Aa F) a x):=by
    have hI:BR (fun y => ∑ l:Fin 2,As g l b k y•At F l y)
      (∑ l:Fin 2,((fderiv ℝ (As g l b k) x).smulRight (At F l x) +
       As g l b k x•fderiv ℝ (At F l) x)) x :=
     by
      have h0:=((ha 0 b k).differentiableAt (by simp)).hasFDerivAt.smul
       ((h7 0).differentiableAt (by simp)).hasFDerivAt
      have h1:=((ha 1 b k).differentiableAt (by simp)).hasFDerivAt.smul
       ((h7 1).differentiableAt (by simp)).hasFDerivAt
      have hT:=h0.add h1
      have hJ:(fun y=>As g 0 b k y•At F 0 y+As g 1 b k y•At F 1 y) =
        fun y => ∑ l:Fin 2,As g l b k y•At F l y:=by
       ext y m; simp[Fin.sum_univ_two]
      have hv :
        (As g 0 b k x•fderiv ℝ (At F 0) x +
          (fderiv ℝ (As g 0 b k) x).smulRight (At F 0 x)) +
         (As g 1 b k x•fderiv ℝ (At F 1) x +
          (fderiv ℝ (As g 1 b k) x).smulRight (At F 1 x)) =
        ∑ l:Fin 2,((fderiv ℝ (As g l b k) x).smulRight (At F l x) +
         As g l b k x•fderiv ℝ (At F l) x):=by
       ext v; simp only[Fin.sum_univ_two,add_apply,smul_apply,
        ContinuousLinearMap.smulRight_apply]; abel_nf
      exact (hT.congr_of_eventuallyEq (Bm (congrFun hJ.symm))).congr_fderiv hv
    have hV:BR (fun y=>BE F b k y•Aa F y)
      ((fderiv ℝ (BE F b k) x).smulRight (Aa F x) +
       BE F b k x•fderiv ℝ (Aa F) x) x:=by
     exact (((ht b k).differentiableAt (by simp)).hasFDerivAt.smul
      (ho.differentiableAt (by simp)).hasFDerivAt).congr_fderiv (add_comm _ _)
    have hd:=(hI.add hV).congr_of_eventuallyEq hS
    simpa [At,Aj,Fin.sum_univ_two] using congrArg (fun L=>L (BT a 1)) hd.fderiv
   rw[v8]
   simp only[Fin.sum_univ_two,inner_add_left,real_inner_smul_left,
    hu q,he a q,← hg x hx,qu hU hF hg hx hdet a]
   ring
  have heq0 : @inner ℝ (Euc 3) _ (At (At (At F k) j) i x) (At F q x) -
    @inner ℝ (Euc 3) _ (At (At (At F k) i) j x) (At F q x)=0:=by
   rw[hO,sub_self]
  rw[h5 i j,h5 j i] at heq0;simp only[Aw,Fin.sum_univ_two] at heq0 ⊢;linarith
 have hw:=h4 0 1 0 1;have hz:=h4 1 0 1 0;have v4:=h4 0 0 0 0;have v5:=h4 1 1 1 1;have hA:=h4 0 1 0 0
 have hB:=h4 1 0 1 1
 have hq:BE F 1 0 x=BE F 0 1 x:=by
  simp only[BE,qj hU hF hx 1 0]
 have hf:g x 1 0=g x 0 1:=by rw[hg x hx 1 0,hg x hx 0 1,real_inner_comm]
 have h6:Au g x≠0:=hdet.ne';have hW:Aw g 0 0 0 0 x=0:=by simp[Aw]
 have hX:Aw g 0 0 0 1 x=0:=by simp[Aw]
 have hY:Aw g 1 1 1 0 x=0:=by simp[Aw]
 have hZ:Aw g 1 1 1 1 x=0:=by simp[Aw]
 have hC:=h4 1 1 0 0;have hD:=h4 0 0 1 1;have hE:=h4 1 1 0 1;have hG:=h4 0 0 1 0
 simp only[Fin.sum_univ_two,hf,hq] at hw hz hA hB hC hD hE hG
 set D:=BE F 0 0 x*BE F 1 1 x-BE F 0 1 x^2
 have hk:Aw g 1 1 0 0 x*Au g x=D*g x 0 0:=by
  simp only[Au,hf,D]; linear_combination g x 0 0*hC-g x 0 1*hA
 have hl:Aw g 0 0 1 1 x*Au g x=D*g x 1 1:=by
  simp only[Au,hf,D]; linear_combination g x 1 1*hD-g x 0 1*hB
 have hm:Aw g 1 1 0 1 x*Au g x=D*g x 0 1:=by
  simp only[Au,hf,D]; linear_combination g x 0 0*hE-g x 0 1*hw
 have hn:Aw g 0 0 1 0 x*Au g x=D*g x 0 1:=by
  simp only[Au,hf,D]; linear_combination g x 1 1*hG-g x 0 1*hz
 have hK:ric g 0 0 x=D*g x 0 0/Au g x:=by
  rw[ric,Fin.sum_univ_two,hW,zero_add,eq_div_iff h6]; exact hk
 have hL:ric g 1 1 x=D*g x 1 1/Au g x:=by
  rw[ric,Fin.sum_univ_two,hZ,add_zero,eq_div_iff h6]; exact hl
 have hM:ric g 0 1 x=D*g x 0 1/Au g x:=by
  rw[ric,Fin.sum_univ_two,hX,zero_add,eq_div_iff h6]; exact hm
 have hN:ric g 1 0 x=D*g x 0 1/Au g x:=by
  rw[ric,Fin.sum_univ_two,hY,add_zero,eq_div_iff h6]; exact hn
 have v1:(1-(0:Fin 2))=1:=rfl;have v2:(1-(1:Fin 2))=0:=rfl
 simp only[Ax,Fin.sum_univ_two,hK,hL,hM,hN,Av,↓reduceIte,Fin.zero_ne_one,one_ne_zero,v1,v2,hf]
 have hr:g x 0 0*g x 1 1-g x 0 1*g x 0 1=Au g x:=by simp[Au,hf]
 field_simp[h6]
 rw[← hr]; ring
def q0 (x:Euc 2):ℝ:=x 0^2+x 1^2
def q8 (x:Euc 2):ℝ:=√(1-q0 x^2)
def g0 (x:Euc 2) (i j:Fin 2):ℝ :=@inner ℝ (Euc 3) _ (At Ab i x) (At Ab j x)
lemma qk {x:Euc 2} (hx:x∈Ap):0 < q8 x :=sqrt_pos.mpr (q4 hx)
lemma q3:ContDiff ℝ ∞ q0:=by
 have h0:ContDiff ℝ ∞ (fun x:Euc 2=>x 0):=(BU (𝕜 := ℝ) (0:Fin 2)).contDiff
 have h1:ContDiff ℝ ∞ (fun x:Euc 2=>x 1):=(BU (𝕜 := ℝ) (1:Fin 2)).contDiff
 exact (h0.pow 2).add (h1.pow 2)
lemma qg:BL q8 Ap:=fun _ hx =>
 (qm (contDiffAt_const.sub (q3.contDiffAt.pow 2)) (q4 hx).ne').contDiffWithinAt
lemma qv:BL Ab Ap:=by
 refine(equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun m => ?_)
 fin_cases m
 · exact (BU (𝕜 := ℝ) (0:Fin 2)).contDiff.contDiffOn
 · exact (BU (𝕜 := ℝ) (1:Fin 2)).contDiff.contDiffOn
 · exact qg
lemma qr {x:Euc 2} (hx:x∈Ap) (i:Fin 2) :
  Aj q8 i x = -2*x i*q0 x/q8 x:=by
 have h5:=q4 hx
 have h7:∀ {y:Euc 2} (j:Fin 2),Aj q0 j y=2*y j:=fun {y} j=>by
  have h8:=(((BU (𝕜 := ℝ) (0:Fin 2)).hasFDerivAt (x:=y)).pow 2).add
   (((BU (𝕜 := ℝ) (1:Fin 2)).hasFDerivAt (x:=y)).pow 2)
  have h:=congrArg (fun L=>L (BT j 1)) h8.fderiv;change Aj q0 j y=_ at h
  rw[h]; fin_cases j<;>simp
 have h9:=(hasDerivAt_sqrt h5.ne').comp_hasFDerivAt x
  ((hasFDerivAt_const (1:ℝ) x).sub
   ((q3.differentiable (by simp) x).hasFDerivAt.pow 2))
 have h4:=congrArg (fun L=>L (BT i 1)) h9.fderiv;change Aj q8 i x=_ at h4
 simp only[smul_apply,sub_apply,zero_apply,smul_eq_mul,nsmul_eq_mul] at h4
 rw[h4,show fderiv ℝ q0 x (BT i 1)=Aj q0 i x from rfl,
  h7 i,show √(1-(x 0^2+x 1^2)^2)=q8 x from rfl]
 have h6:q8 x≠0:=(qk hx).ne';norm_num; field_simp[h6]
lemma qe {x:Euc 2} (hx:x∈Ap) (i:Fin 2) :
  At Ab i x=Bx
   ![if i=0 then 1 else 0,if i=1 then 1 else 0,Aj q8 i x]:=by
 have h6:DifferentiableAt ℝ q8 x :=
  (qg.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
 have h4:BR (fun y:Euc 2 => ![y 0,y 1,q8 y])
   (ContinuousLinearMap.pi fun m:Fin 3 =>
    match m with
    | 0=>BU (𝕜 := ℝ) 0
    | 1=>BU (𝕜 := ℝ) 1
    | 2=>fderiv ℝ q8 x) x:=by
  refine hasFDerivAt_pi.mpr fun m => ?_
  fin_cases m
  · exact (BU (𝕜 := ℝ) (0:Fin 2)).hasFDerivAt
  · exact (BU (𝕜 := ℝ) (1:Fin 2)).hasFDerivAt
  · exact h6.hasFDerivAt
 have hd:=(equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x h4
 have h5:=congrArg (fun L=>L (BT i 1)) hd.fderiv;ext m
 have hm:=congrArg (fun v:Euc 3=>v m) h5;change At Ab i x m=_ at hm;rw[hm]
 fin_cases m<;>fin_cases i<;>simp[Aj]
lemma qE {x:Euc 2} (hx:x∈Ap) (i j:Fin 2) :
  g0 x i j=(if i=j then 1 else 0)+Aj q8 i x*Aj q8 j x:=by
 simp only[g0,qe hx,inner_eq_star_dotProduct,Fin.sum_univ_three,Fin.isValue,dotProduct,star_trivial]
 fin_cases i<;>fin_cases j<;>(simp; try ring)
lemma qy {x:Euc 2} (hx:x∈Ap) :
  Au g0 x=(1-q0 x^2+4*q0 x^3)/(1-q0 x^2):=by
 have h4:1-q0 x^2≠0:=(q4 hx).ne'
 have h6:q8 x*q8 x=1-q0 x^2:=by
  rw[← sq]; exact sq_sqrt (q4 hx).le
 have h1:∀ a:ℝ,1+a/(1-q0 x^2)=(1-q0 x^2+a)/(1-q0 x^2) :=fun a=>one_add_div h4
 simp only[Au,qE hx,qr hx,Fin.isValue,↓reduceIte,Fin.zero_ne_one,one_ne_zero,zero_add]
 have h5:∀ a b:ℝ,a/q8 x*(b/q8 x)=a*b/(1-q0 x^2):=fun a b=>by
  rw[div_mul_div_comm,h6]
 rw[h5,h5,h5,h5,h1,h1,div_mul_div_comm,div_mul_div_comm,← sub_div,
  div_eq_div_iff (mul_ne_zero h4 h4) h4]
 unfold q0; ring
lemma AX {x:Euc 2} (hx:x∈Ap):0 < Au g0 x:=by
 rw[qy hx];have h4:=q4 hx;have hq:0≤q0 x:=by unfold q0; positivity
 exact div_pos (by nlinarith[pow_nonneg hq 3]) h4
lemma qo {x:Euc 2} (hx:x∈Ap) (i j:Fin 2) :
  Aj (Aj q8 j) i x =
   -((if i=j then 2*q0 x else 0)+4*x i*x j)/q8 x -
    4*x i*x j*q0 x^2/q8 x^3:=by
 have hc:Aj q8 j=ᶠ[nhds x] fun y => -2*y j*q0 y/q8 y:=by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy using qr hy j
 rw[show Aj (Aj q8 j) i x=Aj (fun y => -2*y j*q0 y/q8 y) i x from q2 hc _]
 have h8:DifferentiableAt ℝ q8 x :=
  (qg.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
 have h9:BR (fun y:Euc 2=>y j) (BU (𝕜 := ℝ) j) x :=(BU (𝕜 := ℝ) j).hasFDerivAt
 have he:Aj q0 i x=2*x i:=by
  have hf:=(((BU (𝕜 := ℝ) (0:Fin 2)).hasFDerivAt (x:=x)).pow 2).add
   (((BU (𝕜 := ℝ) (1:Fin 2)).hasFDerivAt (x:=x)).pow 2)
  have h:=congrArg (fun L=>L (BT i 1)) hf.fderiv;change Aj q0 i x=_ at h
  rw[h]; fin_cases i<;>simp
 have h4:=((h9.const_mul (-2)).mul (q3.differentiable (by simp) x).hasFDerivAt)
 have hd:=(h4.mul ((hasDerivAt_inv (qk hx).ne').comp_hasFDerivAt x
  h8.hasFDerivAt)).congr_of_eventuallyEq
  (Bm fun y=>(div_eq_mul_inv (-2*y j*q0 y) (q8 y)).symm)
 have h5:Aj (fun y=>(q8 y)⁻¹) i x = -(Aj q8 i x/q8 x^2):=by
  have h1:Aj (fun y=>(q8 y)⁻¹) i x = -((q8 x^2)⁻¹)*Aj q8 i x :=
   congrArg (fun L=>L (BT i 1))
    ((hasDerivAt_inv (qk hx).ne').comp_hasFDerivAt x h8.hasFDerivAt).fderiv
  rw[h1]; ring
 have hg:Aj (fun y:Euc 2 => -2*y j) i x=if i=j then -2 else 0:=by
  have h1:=congrArg (fun L=>L (BT i 1)) (h9.const_mul (-2)).fderiv
  change Aj _ i x = -2*(BT i (1:ℝ):Euc 2) j at h1
  rw[h1]; fin_cases i<;>fin_cases j<;>simp
 have h6:∀ (a b:Euc 2→ℝ),DifferentiableAt ℝ a x→DifferentiableAt ℝ b x →
   Aj (fun y=>a y*b y) i x=Aj a i x*b x+a x*Aj b i x:=fun a b ha hb=>by
  have h1:Aj (fun y=>a y*b y) i x=a x*Aj b i x+b x*Aj a i x :=
   congrArg (fun L=>L (BT i 1)) (ha.hasFDerivAt.mul hb.hasFDerivAt).fderiv
  linarith
 have dq:=q3.differentiable (by simp) x
 have dj:=(BU (𝕜 := ℝ) j).differentiableAt (x:=x)
 rw[show (fun y => -2*y j*q0 y/q8 y)=fun y=>((-2*y j)*q0 y)*(q8 y)⁻¹ by
   ext y; exact div_eq_mul_inv _ _,
  h6 (fun y=>(-2*y j)*q0 y) (fun y=>(q8 y)⁻¹) ((dj.const_mul (-2)).mul dq) (h8.inv (qk hx).ne'),
  h6 (fun y => -2*y j) q0 (dj.const_mul (-2)) dq,hg,he,h5,qr hx i]
 have h7:q8 x≠0:=(qk hx).ne'
 by_cases hij:i=j
 · subst hij; simp only[↓reduceIte]; field_simp[h7]; ring
 · simp only[hij,↓reduceIte]; field_simp[h7]; ring
lemma qh {x:Euc 2} (hx:x∈Ap) (i j:Fin 2) :
  BE Ab i j x=Aj (Aj q8 j) i x/√(Au g0 x):=by
 have h7:At Ab j=ᶠ[nhds x] fun y=>Bx
   ![if j=0 then 1 else 0,if j=1 then 1 else 0,Aj q8 j y]:=by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy using qe hy j
 have h8:DifferentiableAt ℝ (Aj q8 j) x :=
  (q9 (qg.contDiffAt (isOpen_ball.mem_nhds hx)) j).differentiableAt
   (by simp)
 have h9:At (At Ab j) i x =
   Bx ![0,0,Aj (Aj q8 j) i x]:=by
  have h5:BR
    (fun y:Euc 2 => ![if j=0 then (1:ℝ) else 0,if j=1 then 1 else 0,Aj q8 j y])
    (ContinuousLinearMap.pi fun m:Fin 3 =>
     match m with | 0=>0 | 1=>0 | 2=>fderiv ℝ (Aj q8 j) x) x:=by
   refine hasFDerivAt_pi.mpr fun m => ?_
   fin_cases m
   · exact hasFDerivAt_const (if j=0 then (1:ℝ) else 0) x
   · exact hasFDerivAt_const (if j=1 then (1:ℝ) else 0) x
   · exact h8.hasFDerivAt
  have hd:=((equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
   x h5).congr_of_eventuallyEq h7
  have h6:=congrArg (fun L=>L (BT i 1)) hd.fderiv;ext m; have hm:=congrArg (fun v:Euc 3=>v m) h6
  change At (At Ab j) i x m=_ at hm
  rw[hm]; fin_cases m<;>simp[Aj]
 have ha:Am (At Ab 0 x) (At Ab 1 x) =
   Bx ![-Aj q8 0 x, -Aj q8 1 x,1]:=by
  ext m; fin_cases m<;>simp[Am,qe hx]
 have h4:‖Am (At Ab 0 x) (At Ab 1 x)‖=√(Au g0 x):=by
  have hb:‖Am (At Ab 0 x) (At Ab 1 x)‖^2=Au g0 x:=by
   rw[qc];simp only[Au,g0,sq]; rw[real_inner_comm (At Ab 1 x) (At Ab 0 x)]
  rw[← hb,sqrt_sq (norm_nonneg _)]
 rw[BE,Aa,h9,h4,ha,real_inner_smul_right,inner_eq_star_dotProduct]
 simp[Fin.sum_univ_three,Fin.isValue,dotProduct,div_eq_mul_inv,mul_comm]
def qp (q:ℝ):ℝ :=4*q^2*(3-q^2)/(1-q^2+4*q^3)^2
lemma qz {x:Euc 2} (hx:x∈Ap) :
  (1/2:ℝ)*Ax g0 x=qp (q0 x):=by
 have h4:=AX hx;have hg:=gauss_theorema_egregium isOpen_ball qv (fun _ _ _ _=>rfl) hx h4
 have h5:=q4 hx;have h9:q8 x^2=1-q0 x^2:=sq_sqrt h5.le
 have ha:√(Au g0 x)^2=Au g0 x:=sq_sqrt h4.le;have hb:q8 x≠0:=(qk hx).ne'
 have h8:Au g0 x≠0:=h4.ne';have hc:√(Au g0 x)≠0:=(sqrt_pos.mpr h4).ne'
 have hd:1-q0 x^2+4*q0 x^3≠0:=by
  have hh:0≤q0 x:=by unfold q0; positivity
  have hq3:0≤q0 x^3:=pow_nonneg hh 3;have hp1:0<1-q0 x^2:=h5;linarith
 have h6:BE Ab 0 0 x*BE Ab 1 1 x-BE Ab 0 1 x^2 =
   qp (q0 x)*Au g0 x:=by
  simp only[qh hx,qo hx,↓reduceIte,Fin.zero_ne_one]
  have he:(-((2*q0 x+4*x 0*x 0)/q8 x) -
     4*x 0*x 0*q0 x^2/q8 x^3) *
    (-((2*q0 x+4*x 1*x 1)/q8 x) - 4*x 1*x 1*q0 x^2/q8 x^3) -
    (-(4*x 0*x 1/q8 x)-4*x 0*x 1*q0 x^2/q8 x^3)^2 =
   4*q0 x^2*(3-q0 x^2)/(1-q0 x^2)^2:=by
   have hh4:q8 x^4=(1-q0 x^2)^2:=by
    calc q8 x^4=(q8 x^2)^2:=by ring
      _=(1-q0 x^2)^2:=by rw[h9]
   have hi:q8 x^6=(1-q0 x^2)^3:=by
    calc q8 x^6=(q8 x^2)^3:=by ring
      _=(1-q0 x^2)^3:=by rw[h9]
   have h7:∀ a b:ℝ, -(a/q8 x)-b/q8 x^3 =
     (-(a*(1-q0 x^2))-b)/q8 x^3:=fun a b=>by
    rw[← h9]; field_simp[hb]
   have hj:(1-q0 x^2)^3≠0:=CJ 3 h5.ne';have hk:(1-q0 x^2)^2≠0:=CJ 2 h5.ne'
   rw[h7,h7,h7,div_mul_div_comm,div_pow,show q8 x^3*q8 x^3=q8 x^6 by ring,
    show (q8 x^3)^2=q8 x^6 by ring,hi,← sub_div,div_eq_div_iff hj hk]
   unfold q0; ring
  have hf:(- (2*q0 x+4*x 0*x 0)/q8 x -
     4*x 0*x 0*q0 x^2/q8 x^3)/√(Au g0 x) *
    ((- (2*q0 x+4*x 1*x 1)/q8 x - 4*x 1*x 1*q0 x^2/q8 x^3)/√(Au g0 x)) -
    ((- (0+4*x 0*x 1)/q8 x - 4*x 0*x 1*q0 x^2/q8 x^3)/√(Au g0 x))^2 =
   ((-((2*q0 x+4*x 0*x 0)/q8 x)-4*x 0*x 0*q0 x^2/q8 x^3) *
    (-((2*q0 x+4*x 1*x 1)/q8 x)-4*x 1*x 1*q0 x^2/q8 x^3) -
    (-(4*x 0*x 1/q8 x)-4*x 0*x 1*q0 x^2/q8 x^3)^2) /
    Au g0 x:=by
   field_simp[hc,h8]
   rw[ha]; ring
  rw[hf,he,qy hx,qp];field_simp[h5.ne',hd]
 rw[h6] at hg;exact mul_right_cancel₀ h8 hg
def BC (f:Euc 2→ℝ) (z:Euc 2):ℝ :=Aj (Aj f 0) 0 z+Aj (Aj f 1) 1 z
lemma qC {ε:ℝ} (hε:0 < ε) {f:ℝ × Euc 2→ℝ} (hf:BL f (Ico 0 ε×ˢuniv)) :
  BL (fun p:ℝ × Euc 2=>BC (fun z=>f (p.1,z)) p.2) (Ico 0 ε×ˢuniv) :=
 (q6 hε isOpen_univ (q6 hε isOpen_univ hf 0) 0).add (q6 hε isOpen_univ (q6 hε isOpen_univ hf 1) 1)
lemma qF {ε:ℝ} (hε:0 < ε) {f:ℝ × Euc 2→ℝ} (hf:BL f (Ico 0 ε×ˢuniv)) {t:ℝ} (ht:t∈Ico 0 ε)
  (z:Euc 2) :
  BS (fun s=>BC (fun y=>f (s,y)) z)
   (BC (fun y=>BP (fun s=>f (s,y)) (Ico 0 ε) t) z)
   (Ico 0 ε) t:=by
 have hd:∀ i:Fin 2,BS (fun s=>Aj (Aj (fun y=>f (s,y)) i) i z)
   (Aj (Aj (fun y=>BP (fun s=>f (s,y)) (Ico 0 ε) t) i) i z)
   (Ico 0 ε) t:=fun i=>by
  have h5:=q6 hε isOpen_univ hf i;have h4:=q6 hε isOpen_univ h5 i
  have h6:BS (fun s=>Aj (Aj (fun y=>f (s,y)) i) i z)
    (BP (fun s=>Aj (Aj (fun y=>f (s,y)) i) i z) (Ico 0 ε) t)
    (Ico 0 ε) t :=
   ((h4.comp (contDiff_id.prodMk BX).contDiffOn
    fun s hs=>⟨hs,trivial⟩).differentiableOn (by simp) t ht).hasDerivWithinAt
  have h1:=(qi isOpen_univ h5 ht (mem_univ z) i).symm
  have h7:(fun y=>BP (fun s=>Aj (fun w=>f (s,w)) i y) (Ico 0 ε) t)=ᶠ[nhds z]
    Aj (fun y=>BP (fun s=>f (s,y)) (Ico 0 ε) t) i :=
   Bm fun y =>
    (qi isOpen_univ hf ht (mem_univ y) i).symm
  rw[q2 h7 i] at h1;exact h1▸h6
 exact (hd 0).add (hd 1)
lemma ql (z:Euc 2) (i:Fin 2):Aj q0 i z=2*z i:=by
 have hd:=(((BU (𝕜 := ℝ) (0:Fin 2)).hasFDerivAt (x:=z)).pow 2).add
  (((BU (𝕜 := ℝ) (1:Fin 2)).hasFDerivAt (x:=z)).pow 2)
 have h:Aj q0 i z=_:=congrArg (fun L=>L (BT i 1)) hd.fderiv
 rw[h]; fin_cases i<;>simp
lemma qx {ψ:ℝ→ℝ} {z:Euc 2} (hψ:BM ψ (q0 z)) (i:Fin 2) :
  Aj (fun y=>ψ (q0 y)) i z=deriv ψ (q0 z)*(2*z i):=by
 have hq:DifferentiableAt ℝ q0 z:=q3.differentiable (by simp) z
 have hd:=(hψ.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z hq.hasFDerivAt
 have h:Aj (fun y=>ψ (q0 y)) i z=deriv ψ (q0 z)*Aj q0 i z :=
  congrArg (fun L=>L (BT i 1)) hd.fderiv
 rw[h,ql]
lemma qD {δ:ℝ} {ψ:ℝ→ℝ} (hψ:BL ψ (Ioo (-δ) δ)) {z:Euc 2} (hz:q0 z∈Ioo (-δ) δ) :
  BC (fun y=>ψ (q0 y)) z =
   4*deriv ψ (q0 z)+4*q0 z*deriv (deriv ψ) (q0 z):=by
 have h4:∀ᶠ y in nhds z,q0 y∈Ioo (-δ) δ :=
  q3.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds hz)
 have h5:∀ i:Fin 2,Aj (Aj (fun y=>ψ (q0 y)) i) i z =
   deriv (deriv ψ) (q0 z)*(4*z i^2)+deriv ψ (q0 z)*2:=fun i=>by
  have h6:Aj (fun y=>ψ (q0 y)) i=ᶠ[nhds z] fun y=>deriv ψ (q0 y)*(2*y i) :=
   h4.mono fun y hy=>qx (hψ.contDiffAt (isOpen_Ioo.mem_nhds hy)) i
  rw[q2 h6 i]
  have h7:=((q5 (hψ.contDiffAt (isOpen_Ioo.mem_nhds hz))).differentiableAt
   (by simp)).hasDerivAt.comp_hasFDerivAt z (q3.differentiable (by simp) z).hasFDerivAt
  have h8:=((BU (𝕜 := ℝ) i).hasFDerivAt (x:=z)).const_mul (2:ℝ)
  have h:Aj (fun y=>deriv ψ (q0 y)*(2*y i)) i z =
    deriv ψ (q0 z)*(2*(BT i (1:ℝ):Euc 2) i) +2*z i*(deriv (deriv ψ) (q0 z)*Aj q0 i z) :=
   congrArg (fun L=>L (BT i 1)) (h7.mul h8).fderiv
  rw[h,ql]; simp only[PiLp.single_apply,↓reduceIte]; ring
 rw[BC,h5 0,h5 1]; unfold q0; ring
lemma qw {V:Set (Euc 2)} (hV:IsOpen V) (h0:(0:Euc 2)∈V) {G:Euc 2→ℝ} (hG:BL G V) :
  BC (fun z=>q0 z*G z) 0=4*G 0:=by
 have h4:∀ i:Fin 2,Aj (Aj (fun z=>q0 z*G z) i) i 0=2*G 0:=fun i=>by
  have h6:Aj (fun z=>q0 z*G z) i=ᶠ[nhds 0]
    fun z=>2*z i*G z+q0 z*Aj G i z:=by
   filter_upwards [hV.mem_nhds h0] with z hz
   have hd:=(q3.differentiable (by simp) z).hasFDerivAt.mul
    ((hG.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
   have h:Aj (fun y=>q0 y*G y) i z=q0 z*Aj G i z+G z*Aj q0 i z :=
    congrArg (fun L=>L (BT i 1)) hd.fderiv
   rw[h,ql]; ring
  rw[q2 h6 i];have h5:=hG.contDiffAt (hV.mem_nhds h0)
  have h7:=(((BU (𝕜 := ℝ) i).hasFDerivAt (x:=(0:Euc 2))).const_mul
   (2:ℝ)).mul (h5.differentiableAt (by simp)).hasFDerivAt
  have h8:=(q3.differentiable (by simp) (0:Euc 2)).hasFDerivAt.mul
   ((q9 h5 i).differentiableAt (by simp)).hasFDerivAt
  have h:Aj (fun z=>2*z i*G z+q0 z*Aj G i z) i 0 =
    (2*(0:Euc 2) i*Aj G i 0 +G 0*(2*(BT i (1:ℝ):Euc 2) i)) +
    (q0 0*Aj (Aj G i) i 0+Aj G i 0*Aj q0 i 0) :=
   congrArg (fun L=>L (BT i 1)) (h7.add h8).fderiv
  rw[h,ql]; simp[q0,mul_comm]
 rw[BC,h4 0,h4 1]; ring
lemma qq {U:Set (Euc 2)} (hU:IsOpen U) {g₁ g₂:Euc 2→Fin 2→Fin 2→ℝ}
  (h:∀ y∈U,∀ i j,g₁ y i j=g₂ y i j) {x:Euc 2} (hx:x∈U) :
  Ax g₁ x=Ax g₂ x:=by
 have h4:∀ k i j,As g₁ k i j=ᶠ[nhds x] As g₂ k i j:=fun k i j=>by
  filter_upwards [hU.mem_nhds hx] with y hy
  have h5:∀ c d,(fun w=>g₁ w c d)=ᶠ[nhds y] (fun w=>g₂ w c d):=fun c d=>by
   filter_upwards [hU.mem_nhds hy] with w hw using h w hw c d
  simp only[As,Fin.sum_univ_two,q2 (h5 _ _),Av,Au,h y hy]
 simp only[Ax,ric,Aw,Fin.sum_univ_two,q2 (h4 _ _ _),(h4 _ _ _).self_of_nhds,Av,Au,h x hx]
lemma qB {a:ℝ→ℝ} (ha_sm:BL a (Ioo (-1/4:ℝ) (1/4))) (ha_pos:∀ q<(1/4:ℝ),0 < a q) :
  ∃ (δ:ℝ) (ρ:ℝ→ℝ),0 < δ∧BL ρ (Ioo (-δ) δ)∧ρ 0=0 ∧
   (∀ s∈Ioo (-δ) δ,|ρ s| < 1/4∧a (ρ s)^2*ρ s=s) ∧
   (∀ s∈Ico 0 δ,0≤ρ s):=by
 have hh:0 < a 0:=ha_pos 0 (by norm_num)
 let fq:ℝ→ℝ:=fun q=>a q^2*q
 have h7:BL fq (Ioo (-1/4:ℝ) (1/4)):=(ha_sm.pow 2).mul contDiffOn_id
 have h8:BM fq 0:=h7.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num))
 let L0:ℝ ≃L[ℝ] ℝ:=ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (a 0^2) (by positivity))
 have h9:BR fq (L0:ℝ →L[ℝ] ℝ) 0 :=
  ((((ha_sm.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num))).pow 2).differentiableAt
   (by simp)).hasDerivAt.mul (Bj (0:ℝ))).hasFDerivAt.congr_fderiv
   (ContinuousLinearMap.ext fun y=>by
    simp[L0,ContinuousLinearEquiv.unitsEquivAut_apply,Units.val_mk0,mul_comm])
 have h4:HasStrictFDerivAt fq (L0:ℝ →L[ℝ] ℝ) 0 :=
  h8.hasStrictFDerivAt' h9 (by simp)
 let h5:=h4.toOpenPartialHomeomorph fq;let ρ:ℝ→ℝ:=h5.symm
 have h6:(0:ℝ)∈h5.target :=
  (show fq 0=0 by simp[fq])▸h5.map_source h4.mem_toOpenPartialHomeomorph_source
 have hρ0:ρ 0=0:=by
  have h1:h5.symm (h5 0)=0:=h5.left_inv h4.mem_toOpenPartialHomeomorph_source
  rwa[show h5 0=0 by change fq 0=0; simp[fq]] at h1
 have hρ_cont:BO ρ 0:=(h5.continuousOn_symm 0 h6).continuousAt
  (h5.open_target.mem_nhds h6)
 have hc:∀ᶠ q in nhds (0:ℝ),deriv fq q≠0 :=
  (q5 h8).continuousAt.eventually_ne
   (by rw[h9.hasDerivAt.deriv]; change (L0:ℝ →L[ℝ] ℝ) 1≠0
       simp[L0,ContinuousLinearEquiv.unitsEquivAut_apply,hh.ne'])
 have ha:h5.target∈nhds (0:ℝ):=h5.open_target.mem_nhds h6
 rcases Metric.mem_nhds_iff.mp (Eventually.and ha
  ((hρ_cont.abs.eventually (gt_mem_nhds (show |ρ 0| < 1/4 by simp[hρ0]))).and
   (hρ_cont.eventually (by simpa only [hρ0] using hc)))) with ⟨δ,hδ,hsub⟩
 have hm:∀ {s},s∈Ioo (-δ) δ→s∈ball (0:ℝ) δ:=fun hs=>by
  simpa [Real.dist_eq] using abs_lt.mpr hs
 refine⟨δ,ρ,hδ,fun s hs => ?_,hρ0,
  fun s hs=>⟨(hsub (hm hs)).2.1,h5.right_inv (hsub (hm hs)).1⟩,fun s hs => ?_⟩
 · obtain⟨hst,hlt,hdne⟩:=hsub (hm hs)
   have hd:=h7.contDiffAt
    (isOpen_Ioo.mem_nhds ⟨by linarith[(abs_lt.mp hlt).1],(abs_lt.mp hlt).2⟩)
   let Lq:ℝ ≃L[ℝ] ℝ:=ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv fq (ρ s)) hdne)
   have hb:BR fq (Lq:ℝ →L[ℝ] ℝ) (ρ s) :=
    (hd.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.congr_fderiv
     (ContinuousLinearMap.ext fun y=>by
      simp[Lq,ContinuousLinearEquiv.unitsEquivAut_apply,Units.val_mk0])
   have hf:BM (hd.localInverse hb (by simp)) (fq (ρ s)) :=
    hd.to_localInverse hb (by simp)
   have hi:fq (ρ s)=s:=h5.right_inv hst;rw[hi] at hf
   refine(hf.congr_of_eventuallyEq ?_).contDiffWithinAt
   filter_upwards [h5.open_target.mem_nhds hst,
    ((h5.continuousOn_symm s hst).continuousAt (h5.open_target.mem_nhds hst)).eventually
     (hd.hasStrictFDerivAt' hb (by simp)).eventually_left_inverse] with u hut hlu
   have h1:(hd.localInverse hb (by simp)) (fq (ρ u))=ρ u:=hlu
   have hj:fq (ρ u)=u:=h5.right_inv hut;rw[hj] at h1; exact h1.symm
 · have hg:s∈Ioo (-δ) δ:=⟨by linarith[hs.1],hs.2⟩
   have he:a (ρ s)^2*ρ s=s:=h5.right_inv (hsub (hm hg)).1
   nlinarith[hs.1,CF (ha_pos _ (abs_lt.mp (hsub (hm hg)).2.1).2),he]
lemma qd (ε:ℝ) (hε:0 < ε) (g:ℝ→Euc 2→Fin 2→Fin 2→ℝ) (F:ℝ→Euc 2→Euc 3)
  (K:ℝ × Euc 2→ℝ) (s_sign:ℝ) (hs_sign:s_sign=1∨s_sign = -1)
  (hg_pos:∀ t∈Ico 0 ε,∀ x∈Ap,0 < Au (g t) x)
  (hg_sm:∀ i j:Fin 2,BL (fun p:ℝ × Euc 2=>g p.1 p.2 i j) (Ico 0 ε×ˢAp))
  (hg_init:∀ x∈Ap,∀ i j:Fin 2,g 0 x i j=g0 x i j)
  (hK_sm:BL K (Ico 0 ε×ˢAp))
  (hK_eq:∀ t∈Ico 0 ε,∀ x∈Ap,K (t,x)=(1/2:ℝ)*Ax (g t) x)
  (hK0_zero:K (0,0)=0)
  (hdK0_zero:BP (fun u=>K (u,0)) (Ico 0 ε) 0=0)
  (hddK0:BP (fun s=>BP (fun u=>K (u,0)) (Ico 0 ε) s) (Ico 0 ε) 0=768)
  (hdK0_div_q:Tendsto (fun x=>BP (fun u=>K (u,x)) (Ico 0 ε) 0/q0 x)
   (nhdsWithin 0 {(0:Euc 2)}ᶜ) (nhds 192))
  (hK0_div_q:Tendsto (fun x=>K (0,x)/q0 x) (nhdsWithin 0 {(0:Euc 2)}ᶜ) (nhds 0))
  (hF_sm:BL (fun p:ℝ × Euc 2=>F p.1 p.2) (Ico 0 ε×ˢAp))
  (hF_iso:∀ t∈Ico 0 ε,∀ x∈Ap,∀ i j:Fin 2,
   @inner ℝ (Euc 3) _ (At (F t) i x) (At (F t) j x)=g t x i j)
  (hF_rigid:∀ x∈Ap,∀ i j:Fin 2,BE (F 0) i j x=s_sign*BE Ab i j x) :
  False:=by
 have hU:IsOpen Ap:=isOpen_ball;have hj:(0:Euc 2)∈Ap:=mem_ball_self (by norm_num)
 have h0ε:(0:ℝ)∈Ico 0 ε:=⟨le_rfl,hε⟩
 let dK:ℝ × Euc 2→ℝ:=fun p=>BP (fun u=>K (u,p.2)) (Ico 0 ε) p.1
 have hw:BL dK (Ico 0 ε×ˢAp):=q1 hε hU hK_sm
 have he:∀ t∈Ico 0 ε,BL (F t) Ap:=fun t ht =>
  hF_sm.comp (contDiff_const.prodMk Bb).contDiffOn fun x hx=>⟨ht,hx⟩
 have hz:∀ t∈Ico 0 ε,∀ x∈Ap,g t x 1 0=g t x 0 1:=fun t ht x hx=>by
  rw[← hF_iso t ht x hx 1 0,← hF_iso t ht x hx 0 1,real_inner_comm]
 have h8:∀ i j,BL (fun x=>g0 x i j) Ap:=fun i j =>
  ((hg_sm i j).comp (contDiff_const.prodMk Bb).contDiffOn
   fun x hx=>⟨h0ε,hx⟩).congr fun x hx=>(hg_init x hx i j).symm
 have h7:BL (fun p:ℝ × Euc 2=>Au (g p.1) p.2)
   (Ico 0 ε×ˢAp) :=
  ((hg_sm 0 0).mul (hg_sm 1 1)).sub ((hg_sm 0 1).mul (hg_sm 1 0))
 let b:Fin 2→Fin 2→ℝ × Euc 2→ℝ:=fun i j p=>BE (F p.1) i j p.2
 have h5:∀ i j,BL (b i j) (Ico 0 ε×ˢAp):=by
  intro i j
  have hT:∀ k,BL (fun p:ℝ × Euc 2=>At (F p.1) k p.2)
    (Ico 0 ε×ˢAp):=fun k =>
   (equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun m =>
    (q6 hε hU ((BU (𝕜 := ℝ) m).contDiff.comp_contDiffOn hF_sm) k).congr
     fun p hp=>by
      have hd:=((he p.1 hp.1).contDiffAt (hU.mem_nhds hp.2)).differentiableAt (by simp)
      exact (congrArg (fun L=>L (BT k 1))
       ((BU (𝕜 := ℝ) m).hasFDerivAt.comp p.2 hd.hasFDerivAt).fderiv).symm)
  have hM:BL (fun p:ℝ × Euc 2=>fderiv ℝ (At (F p.1) j) p.2 (BT i 1))
    (Ico 0 ε×ˢAp) :=
   (equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun m =>
    (q6 hε hU ((BU (𝕜 := ℝ) m).contDiff.comp_contDiffOn (hT j)) i).congr
     fun p hp=>by
      have hd:=(q7 ((he p.1 hp.1).contDiffAt (hU.mem_nhds hp.2)) j).differentiableAt (by simp)
      exact (congrArg (fun L=>L (BT i 1))
       ((BU (𝕜 := ℝ) m).hasFDerivAt.comp p.2 hd.hasFDerivAt).fderiv).symm)
  have hW:BL (fun p:ℝ × Euc 2=>Am (At (F p.1) 0 p.2) (At (F p.1) 1 p.2))
    (Ico 0 ε×ˢAp):=by
   have hc:∀ k (l:Fin 3),BL (fun p:ℝ × Euc 2=>At (F p.1) k p.2 l)
     (Ico 0 ε×ˢAp):=fun k l =>
    (BU (𝕜 := ℝ) l).contDiff.comp_contDiffOn (hT k)
   refine(equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun m => ?_)
   fin_cases m
   · exact ((hc 0 1).mul (hc 1 2)).sub ((hc 0 2).mul (hc 1 1))
   · exact ((hc 0 2).mul (hc 1 0)).sub ((hc 0 0).mul (hc 1 2))
   · exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  have hE:BL (fun p:ℝ × Euc 2=>Aa (F p.1) p.2)
    (Ico 0 ε×ˢAp) :=
   (((qn h7 fun p hp=>(hg_pos p.1 hp.1 p.2 hp.2).ne').inv
    fun p hp=>(sqrt_pos.mpr (hg_pos p.1 hp.1 p.2 hp.2)).ne').smul hW).congr fun p hp=>by
     have hX:‖Am (At (F p.1) 0 p.2) (At (F p.1) 1 p.2)‖^2=Au (g p.1) p.2:=by
      rw[qc,hF_iso p.1 hp.1 p.2 hp.2 0 0,hF_iso p.1 hp.1 p.2 hp.2 1 1,
       hF_iso p.1 hp.1 p.2 hp.2 0 1,Au,hz p.1 hp.1 p.2 hp.2,sq]
     simp[Aa,← hX,sqrt_sq (norm_nonneg _)]
  exact hM.inner ℝ hE
 have h6:∀ t∈Ico 0 ε,∀ x∈Ap,
   K (t,x)*Au (g t) x=b 0 0 (t,x)*b 1 1 (t,x)-b 0 1 (t,x)^2:=fun t ht x hx =>
  hK_eq t ht x hx▸gauss_theorema_egregium hU (he t ht)
   (fun y hy i j=>(hF_iso t ht y hy i j).symm) hx (hg_pos t ht x hx)
 let db:Fin 2→Fin 2→Euc 2→ℝ:=fun i j x =>
  BP (fun s=>b i j (s,x)) (Ico 0 ε) 0
 have h9:∀ i j,BO (db i j) 0:=fun i j =>
  (((q1 hε hU (h5 i j)).comp ((contDiff_const.prodMk Bb).contDiffOn)
   (fun x hx=>⟨h0ε,hx⟩)).contDiffAt (hU.mem_nhds hj)).continuousAt
 let hk:Euc 2→ℝ:=fun x=>BP (fun s=>Au (g s) x) (Ico 0 ε) 0
 have hg:BO hk 0 :=
  (((q1 hε hU h7).comp ((contDiff_const.prodMk Bb).contDiffOn)
   (fun x hx=>⟨h0ε,hx⟩)).contDiffAt (hU.mem_nhds hj)).continuousAt
 have hh:∀ x∈Ap,dK (0,x)*Au g0 x+K (0,x)*hk x =db 0 0 x*(s_sign*BE Ab 1 1 x) +
    (s_sign*BE Ab 0 0 x)*db 1 1 x -
    2*(s_sign*BE Ab 0 1 x)*db 0 1 x:=by
  intro x hx
  have hF:∀ {f:ℝ × Euc 2→ℝ},BL f (Ico 0 ε×ˢAp) →
    BS (fun s=>f (s,x))
     (BP (fun s=>f (s,x)) (Ico 0 ε) 0) (Ico 0 ε) 0:=fun hf =>
   ((hf.comp (contDiff_id.prodMk BX).contDiffOn
    (show MapsTo _ (Ico 0 ε) (Ico 0 ε×ˢ_) from fun s hs=>⟨hs,hx⟩)).differentiableOn (by simp) 0
      h0ε).hasDerivWithinAt
  have hL:=(hF hK_sm).mul (hF h7)
  have hR:=((hF (h5 0 0)).mul (hF (h5 1 1))).sub ((hF (h5 0 1)).pow 2)
  have hN:BS (fun s=>b 0 0 (s,x)*b 1 1 (s,x)-b 0 1 (s,x)^2) _
    (Ico 0 ε) 0 :=
   hL.congr (fun s hs=>(h6 s hs x hx).symm) (h6 0 h0ε x hx).symm
  have heq:=(hN.derivWithin (uniqueDiffOn_Ico 0 ε 0 h0ε)).symm.trans
   (hR.derivWithin (uniqueDiffOn_Ico 0 ε 0 h0ε))
  have hl:Au (g 0) x=Au g0 x:=by simp[Au,hg_init x hx]
  simp only[dK,hk,db,hl,b,hF_rigid x hx,Nat.cast_ofNat,Nat.add_one_sub_one,pow_one] at heq ⊢
  linarith
 set μ:=db 0 0 0;set ν:=db 0 1 0;set hr:=db 1 1 0
 have hi:∀ (a₁ a₂:ℝ),a₁^2+a₂^2≠0 →
   192*(a₁^2+a₂^2) =μ*(s_sign * -(2*(a₁^2+a₂^2)+4*a₂^2)) +hr*(s_sign * -(2*(a₁^2+a₂^2)+4*a₁^2)) -
    2*(s_sign * -(4*a₁*a₂))*ν:=by
  intro a₁ a₂ ha;let γ:ℝ→Euc 2:=fun s=>e2 (a₁*s) (a₂*s)
  have hγc:Continuous γ :=
   (equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i=>by
     fin_cases i<;>exact continuous_const.mul continuous_id)
  have hγ0:γ 0=0:=by simp[γ,qJ]
  have hqγ:∀ s,q0 (γ s)=(a₁^2+a₂^2)*s^2:=fun s=>by simp[q0,γ,e2]; ring
  have hγ_lim:Tendsto γ (nhdsWithin 0 {(0:ℝ)}ᶜ)
    (nhdsWithin 0 {(0:Euc 2)}ᶜ):=by
   refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ
    (hγ0▸hγc.continuousAt.tendsto.mono_left Bq) ?_
   rw[eventually_nhdsWithin_iff]
   refine Bm fun s hs h0 => ?_
   have hG:s≠0:=mem_compl_singleton_iff.mp hs
   have:q0 (γ s)=0:=by rw[h0]; simp[q0]
   rw[hqγ] at this;exact (mul_ne_zero ha (CJ 2 hG)) this
  have hγU:∀ᶠ s in nhds (0:ℝ),γ s∈Ap :=hγc.continuousAt.eventually (hγ0.symm▸hU.mem_nhds hj)
  have hn:∀ {ϕ : Euc 2→ℝ},BO ϕ 0 →
    Tendsto (fun s => ϕ (γ s)) (nhdsWithin 0 {(0:ℝ)}ᶜ) (nhds (ϕ 0)):=fun hϕ =>
   (hϕ.tendsto.comp (hγ0▸hγc.continuousAt.tendsto)).mono_left Bq
  have hv:BO (Au g0) 0 :=
   ((((h8 0 0).mul (h8 1 1)).sub ((h8 0 1).mul (h8 1 0))).contDiffAt (hU.mem_nhds hj)).continuousAt
  have hl:Au g0 0=1:=by rw[qy hj]; simp[q0]
  have hH:BO q8 0:=(qg.contDiffAt (hU.mem_nhds hj)).continuousAt
  have hO:q8 0=1:=by simp[q8,q0]
  have hb:∀ i j:Fin 2,Tendsto (fun s:ℝ=>BE Ab i j (γ s)/s^2) (nhdsWithin 0 {(0:ℝ)}ᶜ)
     (nhds (-((if i=j then 2*(a₁^2+a₂^2) else 0) +
      4*(if i=0 then a₁ else a₂)*(if j=0 then a₁ else a₂)))):=by
   intro i j
   let A:ℝ:=(if i=j then 2*(a₁^2+a₂^2) else 0) +4*(if i=0 then a₁ else a₂)*(if j=0 then a₁ else a₂)
   let B:ℝ:=4*(if i=0 then a₁ else a₂)*(if j=0 then a₁ else a₂)
   have h1:=((hn hH).inv₀ (by rw[hO]; norm_num)).const_mul (-A)
   have h2:=(((hn q3.continuous.continuousAt).pow 2).const_mul B).div
    ((hn hH).pow 3) (by rw[hO]; norm_num)
   have h3:=(h1.sub h2).div (hn hv).sqrt (by rw[hl]; norm_num)
   have hA:(-A*(q8 0)⁻¹ - B*q0 0^2/q8 0^3)/√(Au g0 0) = -A:=by
    simp[hO,hl,q0]
   refine(hA▸h3).congr' ?_
   rw[EventuallyEq,eventually_nhdsWithin_iff];filter_upwards [hγU] with s hs hsne
   have hG:s≠0:=mem_compl_singleton_iff.mp hsne
   change ((-A*(q8 (γ s))⁻¹ - B*q0 (γ s)^2/q8 (γ s)^3) /√(Au g0 (γ s)))=_;rw[qh hs,qo hs]
   have hY:∀ k:Fin 2,γ s k=(if k=0 then a₁ else a₂)*s:=fun k=>by
    fin_cases k<;>simp[γ,e2]
   simp only[A,B,hqγ,hY];field_simp[hG,(qk hs).ne',(sqrt_pos.mpr (AX hs)).ne']
   split_ifs<;>ring
  have hB:Tendsto (fun s:ℝ=>(dK (0,γ s)*Au g0 (γ s)+K (0,γ s)*hk (γ s))/s^2)
    (nhdsWithin 0 {(0:ℝ)}ᶜ) (nhds (192*(a₁^2+a₂^2))):=by
   have hZ:=((hdK0_div_q.comp hγ_lim).const_mul (a₁^2+a₂^2)).mul (hn hv)
   have v1:=((hK0_div_q.comp hγ_lim).const_mul (a₁^2+a₂^2)).mul (hn hg);have hP:=hZ.add v1
   have hA:(a₁^2+a₂^2)*192*Au g0 0+(a₁^2+a₂^2)*0*hk 0 =
     192*(a₁^2+a₂^2):=by rw[hl]; ring
   refine(hA▸hP).congr' ?_
   rw[EventuallyEq,eventually_nhdsWithin_iff]
   refine Bm fun s hs => ?_
   have hG:s≠0:=mem_compl_singleton_iff.mp hs
   simp only[dK,Function.comp_apply,hqγ]; field_simp[hG,ha]
  have hC:Tendsto
    (fun s:ℝ=>(db 0 0 (γ s)*(s_sign*BE Ab 1 1 (γ s)) +
     (s_sign*BE Ab 0 0 (γ s))*db 1 1 (γ s) -
     2*(s_sign*BE Ab 0 1 (γ s))*db 0 1 (γ s))/s^2)
    (nhdsWithin 0 {(0:ℝ)}ᶜ)
    (nhds (μ*(s_sign * -(2*(a₁^2+a₂^2)+4*a₂^2)) +hr*(s_sign * -(2*(a₁^2+a₂^2)+4*a₁^2)) -
     2*(s_sign * -(4*a₁*a₂))*ν)):=by
   have r1:=(hn (h9 0 0)).mul ((hb 1 1).const_mul s_sign)
   have r2:=((hb 0 0).const_mul s_sign).mul (hn (h9 1 1))
   have r3:=(((hb 0 1).const_mul s_sign).const_mul 2).mul (hn (h9 0 1));have hQ:=(r1.add r2).sub r3
   have v2:μ*(s_sign * -(2*(a₁^2+a₂^2) +
      4*(if (1:Fin 2)=0 then a₁ else a₂)*(if (1:Fin 2)=0 then a₁ else a₂))) +
     s_sign * -(2*(a₁^2+a₂^2) +
      4*(if (0:Fin 2)=0 then a₁ else a₂)*(if (0:Fin 2)=0 then a₁ else a₂)) *
      hr -
     2*(s_sign * -(0+4*(if (0:Fin 2)=0 then a₁ else a₂) *(if (1:Fin 2)=0 then a₁ else a₂)))*ν =
     μ*(s_sign * -(2*(a₁^2+a₂^2)+4*a₂^2)) +
     hr*(s_sign * -(2*(a₁^2+a₂^2)+4*a₁^2)) -
     2*(s_sign * -(4*a₁*a₂))*ν:=by
    simp only[Fin.isValue,↓reduceIte,one_ne_zero]; ring
   refine(v2▸hQ).congr' (Bm fun s=>by dsimp only; ring)
  have ho:=hC.congr' (by
   rw[EventuallyEq,eventually_nhdsWithin_iff]
   filter_upwards [hγU] with s hs _ using by rw[← hh (γ s) hs])
  exact tendsto_nhds_unique hB ho
 have hs1:=hi 1 0 (by norm_num)
 have hs2:=hi 0 1 (by norm_num)
 have hs3:=hi 1 1 (by norm_num)
 have hV:s_sign^2=1:=by rcases hs_sign with rfl | rfl<;>norm_num
 have hq:μ*hr-ν^2=576:=by
  rcases hs_sign with rfl | rfl
  · have hμ:μ = -24:=by linarith
    have hD:hr = -24:=by linarith
    have hν:ν=0:=by linarith
    rw[hμ,hD,hν]; norm_num
  · have hμ:μ=24:=by linarith
    have hD:hr=24:=by linarith
    have hν:ν=0:=by linarith
    rw[hμ,hD,hν]; norm_num
 have hm:∀ i j,b i j (0,0)=0:=fun i j=>by
  change BE (F 0) i j 0=0;rw[hF_rigid 0 hj i j,qh hj,qo hj];simp[q0]
 have h4:∀ {f:ℝ × Euc 2→ℝ},BL f (Ico 0 ε×ˢAp) →
   ∀ s∈Ico 0 ε,BS (fun u=>f (u,0))
    (BP (fun u=>f (u,0)) (Ico 0 ε) s) (Ico 0 ε) s:=fun hf s hs =>
  ((hf.comp (contDiff_id.prodMk BX).contDiffOn
   (fun u hu=>⟨hu,hj⟩)).differentiableOn (by simp) s hs).hasDerivWithinAt
 have hI:∀ s∈Ico 0 ε,dK (s,0)*Au (g s) 0+K (s,0)*BP (fun u=>Au (g u) 0) (Ico 0 ε) s =
    BP (fun u=>b 0 0 (u,0)) (Ico 0 ε) s*b 1 1 (s,0) +
    b 0 0 (s,0)*BP (fun u=>b 1 1 (u,0)) (Ico 0 ε) s -
    2*b 0 1 (s,0)*BP (fun u=>b 0 1 (u,0)) (Ico 0 ε) s:=by
  intro s hs;have hL:=(h4 hK_sm s hs).mul (h4 h7 s hs)
  have hR:=((h4 (h5 0 0) s hs).mul (h4 (h5 1 1) s hs)).sub ((h4 (h5 0 1) s hs).pow 2)
  have hN:BS (fun u=>b 0 0 (u,0)*b 1 1 (u,0)-b 0 1 (u,0)^2) _
    (Ico 0 ε) s :=
   hL.congr (fun u hu=>(h6 u hu 0 hj).symm) (h6 s hs 0 hj).symm
  have:=(hN.derivWithin (uniqueDiffOn_Ico 0 ε s hs)).symm.trans
   (hR.derivWithin (uniqueDiffOn_Ico 0 ε s hs))
  simp only[dK,Nat.cast_ofNat,Nat.add_one_sub_one,pow_one] at this ⊢; linarith
 have v3:=((h4 hw 0 h0ε).mul (h4 h7 0 h0ε)).add ((h4 hK_sm 0 h0ε).mul (h4 (q1 hε hU h7) 0 h0ε))
 have v4:=(((h4 (q1 hε hU (h5 0 0)) 0 h0ε).mul
   (h4 (h5 1 1) 0 h0ε)).add
  ((h4 (h5 0 0) 0 h0ε).mul (h4 (q1 hε hU (h5 1 1)) 0 h0ε))).sub
  (((h4 (h5 0 1) 0 h0ε).const_mul 2).mul (h4 (q1 hε hU (h5 0 1)) 0 h0ε))
 have hS:BS
   (fun s=>BP (fun u=>b 0 0 (u,0)) (Ico 0 ε) s*b 1 1 (s,0) +
    b 0 0 (s,0)*BP (fun u=>b 1 1 (u,0)) (Ico 0 ε) s -
    2*b 0 1 (s,0)*BP (fun u=>b 0 1 (u,0)) (Ico 0 ε) s) _
   (Ico 0 ε) 0 :=
  v3.congr (fun s hs=>(hI s hs).symm) (hI 0 h0ε).symm
 have hJ:=(hS.derivWithin (uniqueDiffOn_Ico 0 ε 0 h0ε)).symm.trans
  (v4.derivWithin (uniqueDiffOn_Ico 0 ε 0 h0ε))
 have hK:Au (g 0) 0=1:=by
  have:Au (g 0) 0=Au g0 0:=by simp[Au,hg_init 0 hj]
  rw[this,qy hj]; simp[q0]
 simp only[dK,hddK0,hK,hdK0_zero,hK0_zero,hm,
  show BP (fun u=>b 0 0 (u,0)) (Ico 0 ε) 0=μ from rfl,
  show BP (fun u=>b 1 1 (u,0)) (Ico 0 ε) 0=hr from rfl,
  show BP (fun u=>b 0 1 (u,0)) (Ico 0 ε) 0=ν from rfl,
  mul_zero,zero_mul,add_zero,zero_add,mul_one] at hJ
 linarith[hq,hJ]
theorem AH (ε:ℝ) (hε:0 < ε) (r₀:ℝ) (g:ℝ→Euc 2→Fin 2→Fin 2→ℝ)
  (Ω:ℝ × Euc 2→ℝ)
  (a:ℝ→ℝ)
  (F:ℝ→Euc 2→Euc 3)
  (s_sign:ℝ) (hs_sign:s_sign=1∨s_sign = -1)
  (hg_pos:∀ t∈Ico 0 ε,∀ x∈Ap,0 < Au (g t) x)
  (hg_sm:∀ i j:Fin 2,BL (fun p:ℝ × Euc 2=>g p.1 p.2 i j) (Ico 0 ε×ˢAp))
  (hg_init:∀ x∈Ap,∀ i j:Fin 2,g 0 x i j=g0 x i j)
  (ha_sm:BL a (Ioo (-1/4:ℝ) (1/4)))
  (ha_pos:∀ q<(1/4:ℝ),0 < a q)
  (hΩ_sm:BL Ω (Ico 0 ε×ˢuniv))
  (hΩ00:exp (-Ω (0,0))=a 0^2)
  (hΩ_dt:∀ t∈Ico 0 ε,∀ z:Euc 2,BS (fun s=>Ω (s,z))
    (r₀-(-exp (-Ω (t,z))*BC (fun y=>Ω (t,y)) z)) (Ico 0 ε) t)
  (hscal_eq:∀ t∈Ico 0 ε,∀ x∈Ap,Ax (g t) x = -exp (-Ω (t,a (q0 x)•x)) *
    BC (fun y=>Ω (t,y)) (a (q0 x)•x))
  (hF_sm:BL (fun p:ℝ × Euc 2=>F p.1 p.2) (Ico 0 ε×ˢAp))
  (hF_iso:∀ t∈Ico 0 ε,∀ x∈Ap,∀ i j:Fin 2,
   @inner ℝ (Euc 3) _ (At (F t) i x) (At (F t) j x)=g t x i j)
  (hF_rigid:∀ x∈Ap,∀ i j:Fin 2,BE (F 0) i j x=s_sign*BE Ab i j x) :
  False:=by
 have hU:IsOpen Ap:=isOpen_ball;have hK:(0:Euc 2)∈Ap:=mem_ball_self (by norm_num)
 have h0ε:(0:ℝ)∈Ico 0 ε:=⟨le_rfl,hε⟩;have hV:0 < a 0:=ha_pos 0 (by norm_num)
 obtain⟨δ,ρ,hδ,hρ_sm,hρ0,hρ_li,hρ_nonneg⟩:=qB ha_sm ha_pos
 have hρ_lt:∀ s∈Ioo (-δ) δ,|ρ s| < 1/4:=fun s hs=>(hρ_li s hs).1
 have hρ_inv:∀ s∈Ioo (-δ) δ,a (ρ s)^2*ρ s=s:=fun s hs=>(hρ_li s hs).2
 let Q:ℝ→ℝ:=fun s=>(a (ρ s)^2)⁻¹;have hW:Q 0=(a 0^2)⁻¹ := by simp[Q,hρ0]
 have hM:BL Q (Ioo (-δ) δ):=fun s hs=>by
  have vc:BM (fun u=>a (ρ u)^2) s :=
   ((ha_sm.contDiffAt (isOpen_Ioo.mem_nhds
    ⟨by linarith[(abs_lt.mp (hρ_lt s hs)).1],(abs_lt.mp (hρ_lt s hs)).2⟩)).comp s
    (hρ_sm.contDiffAt (isOpen_Ioo.mem_nhds hs))).pow 2
  exact (vc.inv (CF (ha_pos _ (abs_lt.mp (hρ_lt s hs)).2)).ne').contDiffWithinAt
 have hρ_eq:∀ s∈Ioo (-δ) δ,ρ s=s*Q s:=fun s hs=>by
  have hX:a (ρ s)^2≠0:=(CF (ha_pos _ (abs_lt.mp (hρ_lt s hs)).2)).ne'
  have hY:a (ρ s)^2*ρ s=s:=hρ_inv s hs;rw[show Q s=1/a (ρ s)^2 from (one_div _).symm,mul_one_div]
  exact (eq_div_iff hX).mpr (by rw[mul_comm]; exact hY)
 let R:ℝ × Euc 2→ℝ:=fun p => -exp (-Ω p)*BC (fun y=>Ω (p.1,y)) p.2
 have h6:BL R (Ico 0 ε×ˢuniv) :=hΩ_sm.neg.exp.neg.mul (qC hε hΩ_sm)
 let dR:ℝ × Euc 2→ℝ:=fun p=>BP (fun u=>R (u,p.2)) (Ico 0 ε) p.1
 have hF:BL dR (Ico 0 ε×ˢuniv) :=q1 hε isOpen_univ h6
 have h9:∀ t∈Ico 0 ε,∀ z:Euc 2,dR (t,z)=(R (t,z)-r₀)*R (t,z) +
    exp (-Ω (t,z))*BC (fun y=>R (t,y)) z:=by
  intro t ht z
  have he:BS (fun s => -exp (-Ω (s,z)))
    ((r₀-R (t,z))*exp (-Ω (t,z))) (Ico 0 ε) t :=
   (((hΩ_dt t ht z).neg.exp).neg).congr_deriv (by change -(exp (-Ω (t,z))*_)=_; ring)
  have hG:(fun y=>BP (fun s=>Ω (s,y)) (Ico 0 ε) t) =
    fun y=>r₀-R (t,y):=funext fun y =>
   (hΩ_dt t ht y).derivWithin (uniqueDiffOn_Ico 0 ε t ht)
  have hl:=qF hε hΩ_sm ht z;rw[hG] at hl
  have hv:∀ y,BM (fun w=>R (t,w)) y:=fun y =>
   (h6.comp (contDiff_const.prodMk Bb).contDiffOn
    fun w _=>⟨ht,trivial⟩).contDiffAt univ_mem
  have hi:BC (fun y=>r₀-R (t,y)) z = -BC (fun y=>R (t,y)) z:=by
   have vd:∀ i y,Aj (fun w=>r₀-R (t,w)) i y = -Aj (fun w=>R (t,w)) i y :=
    fun i y=>by
     have hd:=(hasFDerivAt_const r₀ y).sub ((hv y).differentiableAt (by simp)).hasFDerivAt
     have h:Aj (fun w=>r₀-R (t,w)) i y=0-Aj (fun w=>R (t,w)) i y :=
      congrArg (fun L=>L (BT i 1)) hd.fderiv
     linarith
   have ve:∀ i,Aj (Aj (fun w=>r₀-R (t,w)) i) i z =
     -Aj (Aj (fun w=>R (t,w)) i) i z:=fun i=>by
    rw[show Aj (fun w=>r₀-R (t,w)) i=fun y => -Aj (fun w=>R (t,w)) i y from funext (vd i)]
    have hd:=((q9 (hv z) i).differentiableAt (by simp)).hasFDerivAt.neg
    exact congrArg (fun L=>L (BT i 1)) hd.fderiv
   simp only[BC,ve]; ring
  rw[hi] at hl;have hN:dR (t,z)=_:=(he.mul hl).derivWithin (uniqueDiffOn_Ico 0 ε t ht)
  rw[hN]; dsimp only[R]; ring
 let Ψ:ℝ→ℝ:=fun s=>8*Q s^2*(3-ρ s^2)/(1-ρ s^2+4*ρ s^3)^2
 have hΨ_den:∀ s∈Ioo (-δ) δ,1-ρ s^2+4*ρ s^3≠0:=fun s hs=>by
  have h1 : |ρ s| < 1/4:=hρ_lt s hs;have h2:ρ s^2<1/16:=by nlinarith[abs_lt.mp h1]
  have h3 : |ρ s^3| < 1/64:=by
   rw[abs_pow]; calc |ρ s| ^ 3 = |ρ s| ^ 2 * |ρ s| := by ring
    _<(1/16)*(1/4):=by nlinarith[sq_abs (ρ s),abs_nonneg (ρ s)]
    _=1/64:=by norm_num
  linarith[(abs_lt.mp h3).1]
 have hΨ_sm:BL Ψ (Ioo (-δ) δ) :=
  qH (((contDiffOn_const.mul (hM.pow 2)).mul (contDiffOn_const.sub (hρ_sm.pow 2))))
   (((contDiffOn_const.sub (hρ_sm.pow 2)).add (contDiffOn_const.mul (hρ_sm.pow 3))).pow 2)
   fun s hs=>CJ 2 (hΨ_den s hs)
 have hΨ0:Ψ 0=24*Q 0^2:=by simp[Ψ,hρ0]; ring
 let ψ:ℝ→ℝ:=fun s=>s^2*Ψ s;have hψ_sm:BL ψ (Ioo (-δ) δ):=(contDiffOn_id.pow 2).mul hΨ_sm
 have ha:∀ z:Euc 2,q0 z < δ→R (0,z)=ψ (q0 z):=by
  intro z hz;have hZ:0≤q0 z:=by unfold q0; positivity
  have hL:q0 z∈Ioo (-δ) δ:=⟨by linarith,hz⟩
  have hρp:0≤ρ (q0 z):=hρ_nonneg _ ⟨hZ,hz⟩;have hρu:ρ (q0 z)<1/4:=(abs_lt.mp (hρ_lt _ hL)).2
  have hX:0 < a (ρ (q0 z)):=ha_pos _ hρu;let x:Euc 2:=(a (ρ (q0 z)))⁻¹ • z
  have v8:q0 x=ρ (q0 z):=by
   have:q0 x=q0 z*Q (q0 z):=by
    simp only[q0,x,Q,PiLp.smul_apply,smul_eq_mul]; ring
   rw[this,← hρ_eq _ hL]
  have v1:x∈Ap:=by
   rw[Ap,mem_ball,dist_zero_right];have v9:‖x‖^2<(1/2:ℝ)^2:=by rw[qf]; change q0 x < _; linarith
   have vf:0≤‖x‖:=norm_nonneg x;nlinarith
  have vg:a (q0 x)•x=z:=by
   simp only[x,v8,smul_smul,mul_inv_cancel₀ hX.ne',one_smul]
  have vh:Ax (g 0) x=R (0,a (q0 x)•x):=hscal_eq 0 h0ε x v1
  have hO:Ax (g 0) x=Ax g0 x:=qq hU hg_init v1;have hk0:=qz v1
  have v2:Ax g0 x=2*qp (q0 x):=by linarith
  have vi:R (0,z)=Ax (g 0) x:=by rw[← vg,vh]
  rw[vi,hO,v2,v8];simp only[ψ,Ψ,qp];have h4:4*ρ (q0 z)^2=4*(q0 z*Q (q0 z))^2:=by rw[← hρ_eq _ hL]
  rw[h4]; ring
 have hP:R (0,0)=0:=by rw[ha 0 (by simp[q0,hδ])]; simp[ψ,q0]
 let ψ1:ℝ→ℝ:=fun s=>2*Ψ s+s*deriv Ψ s
 have hdψ:∀ s∈Ioo (-δ) δ,deriv ψ s=s*ψ1 s:=fun s hs=>by
  have hd:HasDerivAt ψ (2*s*Ψ s+s^2*deriv Ψ s) s :=
   (((Bj s).pow 2).mul
    ((hΨ_sm.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
     (by simp)).hasDerivAt).congr_deriv (by simp)
  rw[hd.deriv]; simp only[ψ1]; ring
 have hΨ'_sm:BL (deriv Ψ) (Ioo (-δ) δ):=fun s hs =>
  (q5 (hΨ_sm.contDiffAt (isOpen_Ioo.mem_nhds hs))).contDiffWithinAt
 have hψ1_sm:BL ψ1 (Ioo (-δ) δ) :=
  (contDiffOn_const.mul hΨ_sm).add (contDiffOn_id.mul hΨ'_sm)
 have hψ1_0:ψ1 0=2*Ψ 0:=by simp[ψ1]
 have hd2ψ_0:deriv (deriv ψ) 0=2*Ψ 0:=by
  have vj:deriv ψ=ᶠ[nhds 0] fun s=>s*ψ1 s:=by
   filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith,hδ⟩:(0:ℝ)∈Ioo (-δ) δ)]
    with s hs using hdψ s hs
  rw[vj.deriv_eq]
  have hd:HasDerivAt (fun s=>s*ψ1 s) _ 0:=(Bj (0:ℝ)).mul
   ((hψ1_sm.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith,hδ⟩)).differentiableAt
    (by simp)).hasDerivAt
  rw[hd.deriv,hψ1_0]; simp
 let Φ₁:ℝ→ℝ:=fun s=>4*ψ1 s+4*deriv (deriv ψ) s
 have hΦ₁_sm:BL Φ₁ (Ioo (-δ) δ) :=
  (contDiffOn_const.mul hψ1_sm).add (contDiffOn_const.mul fun s hs =>
   (q5 (q5 (hψ_sm.contDiffAt (isOpen_Ioo.mem_nhds hs)))).contDiffWithinAt)
 have hΦ₁_0:Φ₁ 0=384*Q 0^2:=by simp only[Φ₁,hψ1_0,hd2ψ_0,hΨ0]; ring
 let Vz:Set (Euc 2):={z:Euc 2 | q0 z < δ}
 have hH:IsOpen Vz:=isOpen_lt q3.continuous continuous_const;have hf:(0:Euc 2)∈Vz:=by simp[Vz,q0,hδ]
 have hj:∀ z:Euc 2,0≤q0 z:=fun z=>by unfold q0; positivity
 have hm:∀ z∈Vz,BC (fun y=>R (0,y)) z=q0 z*Φ₁ (q0 z):=by
  intro z hz;have hL:q0 z∈Ioo (-δ) δ:=⟨by linarith[hj z],hz⟩
  have h8:BC (fun y=>R (0,y)) z=BC (fun y=>ψ (q0 y)) z:=by
   have hp:∀ i,Aj (fun y=>R (0,y)) i=ᶠ[nhds z] Aj (fun y=>ψ (q0 y)) i :=
    fun i=>by
     filter_upwards [hH.mem_nhds hz] with y hy
     exact q2 (by filter_upwards [hH.mem_nhds hy] with w hw using ha w hw) i
   simp only[BC,q2 (hp 0) 0,q2 (hp 1) 1]
  rw[h8,qD hψ_sm hL,hdψ _ hL]; simp only[Φ₁]; ring
 have hr:BC (fun y=>R (0,y)) 0=0:=by rw[hm 0 hf]; simp[q0]
 let G:Euc 2→ℝ:=fun z =>
  (R (0,z)-r₀)*(q0 z*Ψ (q0 z))+exp (-Ω (0,z))*Φ₁ (q0 z)
 have hA:BL G Vz:=by
  have va:MapsTo q0 Vz (Ioo (-δ) δ):=fun z hz=>⟨by linarith[hj z],hz⟩
  have v3:BL (fun z=>R (0,z)) Vz :=
   h6.comp (contDiff_const.prodMk Bb).contDiffOn fun _ _=>⟨h0ε,trivial⟩
  have hΩ0s:BL (fun z=>Ω (0,z)) Vz :=
   hΩ_sm.comp (contDiff_const.prodMk Bb).contDiffOn fun _ _=>⟨h0ε,trivial⟩
  exact ((v3.sub contDiffOn_const).mul (q3.contDiffOn.mul (hΨ_sm.comp q3.contDiffOn va))).add
   (hΩ0s.neg.exp.mul (hΦ₁_sm.comp q3.contDiffOn va))
 have h7:∀ z∈Vz,dR (0,z)=q0 z*G z:=fun z hz=>by
  rw[h9 0 h0ε z,hm z hz,show (R (0,z)-r₀)*R (0,z) =
   (R (0,z)-r₀)*(q0 z^2*Ψ (q0 z)) by rw[ha z hz]]
  simp only[G]; ring
 have vb:G 0=384*Q 0:=by
  have hQ:a 0^2≠0:=(CF hV).ne'
  simp only[G,q0,Fin.isValue,PiLp.zero_apply,ne_eq,OfNat.ofNat_ne_zero,
   not_false_eq_true,zero_pow,add_zero,zero_mul,mul_zero,zero_add,hΩ00,hΦ₁_0,hW]
  field_simp[hQ]
 have hB:dR (0,0)=0:=by rw[h7 0 hf]; simp[q0]
 have hn:BC (fun z=>dR (0,z)) 0=1536*Q 0:=by
  have h8:BC (fun z=>dR (0,z)) 0=BC (fun z=>q0 z*G z) 0:=by
   have hp:∀ i,Aj (fun z=>dR (0,z)) i=ᶠ[nhds 0] Aj (fun z=>q0 z*G z) i :=
    fun i=>by filter_upwards [hH.mem_nhds hf] with y hy
              exact q2 (by filter_upwards [hH.mem_nhds hy] with w hw using h7 w hw) i
   simp only[BC,q2 (hp 0) 0,q2 (hp 1) 1]
  rw[h8,qw hH hf hA,vb]; ring
 have hR:BP (fun t=>dR (t,0)) (Ico 0 ε) 0=1536:=by
  have hC:BS (fun t=>R (t,0)) (dR (0,0)) (Ico 0 ε) 0 :=
   ((h6.comp (contDiff_id.prodMk BX).contDiffOn
    fun t ht=>⟨ht,trivial⟩).differentiableOn (by simp) 0 h0ε).hasDerivWithinAt
  have h1:=(hC.sub_const r₀).mul hC;have h2:=((hΩ_dt 0 h0ε 0).neg.exp).mul (qF hε h6 h0ε 0)
  have vk:BS (fun t=>dR (t,0)) _ (Ico 0 ε) 0 :=
   (h1.add h2).congr (fun t ht=>h9 t ht 0) (h9 0 h0ε 0)
  change derivWithin _ _ _=_
  rw[vk.derivWithin (uniqueDiffOn_Ico 0 ε 0 h0ε)];have hQ:a 0^2≠0:=(CF hV).ne'
  have vl:BC (fun y=>BP (fun s=>R (s,y)) (Ico 0 ε) 0) 0 =1536*Q 0:=hn
  have v4:exp ((-fun s=>Ω (s,0)) 0)=a 0^2:=hΩ00;rw[hB,hP,hr,vl,v4,hΩ00,hW];field_simp[hQ]; ring
 let Φ:Euc 2→Euc 2:=fun x=>a (q0 x)•x
 have hΦ_sm:BL Φ Ap :=
  (ha_sm.comp q3.contDiffOn
   fun x hx=>⟨by dsimp[q0]; linarith[sq_nonneg (x 0),sq_nonneg (x 1)],qs hx⟩).smul contDiffOn_id
 let K:ℝ × Euc 2→ℝ:=fun p=>(1/2:ℝ)*R (p.1,Φ p.2)
 have hD:∀ t∈Ico 0 ε,∀ x∈Ap,K (t,x)=(1/2:ℝ)*Ax (g t) x :=
  fun t ht x hx=>by simp only[K,Φ,R,hscal_eq t ht x hx]
 have hE:BL K (Ico 0 ε×ˢAp) :=
  contDiffOn_const.mul (h6.comp (contDiffOn_fst.prodMk
   (hΦ_sm.comp contDiffOn_snd fun _ hp=>hp.2)) fun _ hp=>⟨hp.1,trivial⟩)
 let dK:ℝ × Euc 2→ℝ:=fun p=>BP (fun u=>K (u,p.2)) (Ico 0 ε) p.1
 have v5:BL dK (Ico 0 ε×ˢAp):=q1 hε hU hE
 have h5:∀ t∈Ico 0 ε,∀ x∈Ap,dK (t,x)=(1/2:ℝ)*dR (t,Φ x):=by
  intro t ht x _
  have hd:BS (fun u=>R (u,Φ x)) (dR (t,Φ x)) (Ico 0 ε) t :=
   ((h6.comp (contDiff_id.prodMk BX).contDiffOn
    fun u hu=>⟨hu,trivial⟩).differentiableOn (by simp) t ht).hasDerivWithinAt
  exact (hd.const_mul (1/2:ℝ)).derivWithin (uniqueDiffOn_Ico 0 ε t ht)
 have hΦ0:Φ 0=0:=by simp[Φ]
 have ho:K (0,0)=0:=by simp[K,hΦ0,hP]
 have hg:dK (0,0)=0:=by rw[h5 0 h0ε 0 hK,hΦ0,hB,mul_zero]
 have hS:BP (fun s=>dK (s,0)) (Ico 0 ε) 0=768:=by
  have hd:BS (fun s=>dR (s,0)) 1536 (Ico 0 ε) 0 :=
   hR▸((hF.comp (contDiff_id.prodMk BX).contDiffOn
    fun u hu=>⟨hu,trivial⟩).differentiableOn (by simp) 0 h0ε).hasDerivWithinAt
  have hc:BS (fun s=>dK (s,0)) ((1/2:ℝ)*1536) (Ico 0 ε) 0 :=
   (hd.const_mul (1/2:ℝ)).congr
    (fun s hs=>by rw[h5 s hs 0 hK,hΦ0]) (by rw[h5 0 h0ε 0 hK,hΦ0])
  change derivWithin _ _ _=_
  rw[hc.derivWithin (uniqueDiffOn_Ico 0 ε 0 h0ε)]; norm_num
 have hb:Tendsto (fun x=>dK (0,x)/q0 x)
   (nhdsWithin 0 {(0:Euc 2)}ᶜ) (nhds 192):=by
  have hΦc:BO Φ 0:=(hΦ_sm.contDiffAt (hU.mem_nhds hK)).continuousAt
  have vm:BO (fun x=>G (Φ x)) 0 :=
   (hA.contDiffAt (hH.mem_nhds (by simpa [hΦ0] using hf))).continuousAt.comp hΦc
  have vn:BO (fun x=>a (q0 x)^2) 0 :=
   (((ha_sm.contDiffAt (isOpen_Ioo.mem_nhds (by simp[q0]; norm_num))).continuousAt.comp
    q3.continuous.continuousAt).pow 2)
  have hq:=((vn.tendsto.mul vm.tendsto).const_mul (1/2:ℝ)).mono_left
   (Bq (s:={(0:Euc 2)}ᶜ))
  have v6:(1/2:ℝ)*(a 0^2*G 0)=192:=by
   have hQ:a 0^2≠0:=(CF hV).ne';simp only[vb,hW]; field_simp[hQ]; ring
  rw[show (1/2:ℝ)*(a (q0 0)^2*G (Φ 0))=192 by
   simpa [q0,hΦ0] using v6] at hq
  have hI:∀ {x:Euc 2},x∈({(0:Euc 2)}ᶜ : Set (Euc 2))→q0 x≠0 :=
   fun {x} hx h0=>mem_compl_singleton_iff.mp hx (norm_eq_zero.mp (by
    have v9:‖x‖^2=0:=(qf x).trans h0;nlinarith[norm_nonneg x]))
  refine hq.congr' ?_
  rw[EventuallyEq,eventually_nhdsWithin_iff]
  filter_upwards [hU.mem_nhds hK,hΦc.eventually (hH.mem_nhds (by simpa [hΦ0] using hf))]
   with x hx hxV hxne
  have hJ:q0 x≠0:=hI hxne
  have hqΦ:q0 (Φ x)=a (q0 x)^2*q0 x:=by
   simp only[q0,Φ,PiLp.smul_apply,smul_eq_mul]; ring
  rw[h5 0 h0ε x hx,h7 (Φ x) hxV,hqΦ]; field_simp[hJ]
 have hh:Tendsto (fun x=>K (0,x)/q0 x)
   (nhdsWithin 0 {(0:Euc 2)}ᶜ) (nhds 0):=by
  have hk:BO (fun x=>q0 x*(4*(3-q0 x^2) /
    (1-q0 x^2+4*q0 x^3)^2)) 0:=by
   have hT:BO q0 0:=q3.continuous.continuousAt
   exact hT.mul ((continuousAt_const.mul (continuousAt_const.sub (hT.pow 2))).div
    (((continuousAt_const.sub (hT.pow 2)).add
     (continuousAt_const.mul (hT.pow 3))).pow 2) (by simp[q0]))
  have hq:=hk.tendsto.mono_left (Bq (s:={(0:Euc 2)}ᶜ))
  simp only[q0,Fin.isValue,PiLp.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
   zero_pow,add_zero,zero_mul] at hq
  refine hq.congr' ?_
  rw[EventuallyEq,eventually_nhdsWithin_iff];filter_upwards [hU.mem_nhds hK] with x hx hxne
  have hJ:q0 x≠0:=fun h0=>mem_compl_singleton_iff.mp hxne (norm_eq_zero.mp (by
   have v9:‖x‖^2=0:=(qf x).trans h0;nlinarith[norm_nonneg x]))
  have v7:Ax (g 0) x=Ax g0 x:=qq hU hg_init hx;rw[hD 0 h0ε x hx,v7,qz hx,qp]
  unfold q0; field_simp[hJ]
 exact qd ε hε g F K s_sign hs_sign hg_pos hg_sm hg_init hE hD ho hg hS hb hh hF_sm hF_iso hF_rigid
end AE
end
section
open scoped ContDiff Manifold
open OMA.S_mo_426072
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426072.main) := by
  intro hmain
  obtain⟨hι_sm,hι_emb,hι_imm,f₀,hf₀_sm,hf₀_1,hι_conf⟩ :=
    AB.AJ
  obtain⟨ha_sm,ha_pos,ha0⟩:=AB.AT
  have hι_conv:IsConvexEmbeddedSphere AB.Ah :=
    ⟨⟨hι_sm,hι_emb,hι_imm⟩,AB.AY,
      AB.AQ,AB.AP,
      AB.AK,
      AB.AV.trans AB.AO.symm⟩
  let v₀:Euc 3→ℝ:=fun u=>f₀ (u 2)
  have hv₀:ContDiff ℝ ∞ v₀ :=
    hf₀_sm.comp (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).contDiff
  obtain⟨T,v,hT,hv_sm,hv_init,hv_area,hv_pde,hv_axis⟩ :=
    AA.AF v₀ hv₀ ⟨f₀,hf₀_sm,fun _ _=>rfl⟩
  have hg₀_eq:inducedMetric AB.Ah =
      AC.Ae v₀:=by
    funext p; exact LinearMap.ext fun v₁=>LinearMap.ext fun v₂=>hι_conf p v₁ v₂
  let g:ℝ→MetricTensor :=
    fun t=>AC.Ae (fun u=>v (t,u))
  have hflow:IsNormalizedRicciFlow
      (inducedMetric AB.Ah) T g :=
    AC.AG hg₀_eq hT hv_sm hv_axis
      (fun p=>hv_init p.1 (mem_sphere_zero_iff_norm.mp p.2)) hv_area
      (fun t ht p=>hv_pde t ht p.1 (mem_sphere_zero_iff_norm.mp p.2))
  obtain⟨ε,hε,hεT,φ,hφ_sm,hφ_iso⟩ :=
    hmain AB.Ah hι_conv T hT g hflow
  have hsubT:Set.Ico 0 ε⊆Set.Ico 0 T:=Set.Ico_subset_Ico_right hεT
  have h0ε:(0:ℝ)∈Set.Ico 0 ε:=⟨le_rfl,hε⟩
  let U:Set (Euc 2):=AE.Ap
  let ψ:Euc 2→Sphere2:=AB.Ac
  obtain⟨hψ_sm,hψ_inj,hψ_imm,hψ_eq⟩:=AB.AM
  have hψ:IsSmoothChart U ψ:=⟨Metric.isOpen_ball,hψ_sm,hψ_inj,hψ_imm⟩
  have hU_conn:IsConnected U :=
    (convex_ball (0:Euc 2) (1/2)).isConnected
      (Metric.nonempty_ball.mpr (by norm_num))
  obtain⟨⟨hφ0_sm,hφ0_emb,hφ0_imm⟩,hφ0_met⟩:=hφ_iso 0 h0ε
  have hiso0:∀ (p:Sphere2) (v₁ v₂:TangentSpace (𝓡 2) p),
      @inner ℝ (Euc 3) _
        (mfderiv (𝓡 2) (𝓡 3) (φ 0) p v₁) (mfderiv (𝓡 2) (𝓡 3) (φ 0) p v₂) =
      @inner ℝ (Euc 3) _
        (mfderiv (𝓡 2) (𝓡 3) AB.Ah p v₁)
        (mfderiv (𝓡 2) (𝓡 3) AB.Ah p v₂):=fun p v₁ v₂ =>
    congrArg (fun M:MetricTensor=>M p v₁ v₂) (hφ0_met.trans hflow.2.1)
  obtain⟨s_sign,hs_sign,hrigid⟩ :=
    AD.AI AB.Ah (φ 0)
      hι_sm AB.AR hι_imm AB.AV
      hφ0_sm hφ0_emb.injective hφ0_imm hiso0 U ψ Metric.isOpen_ball hU_conn hψ_sm hψ_imm
  have hsff_eq:∀ x∈U,∀ i j:Fin 2,
      AE.BE (AB.Ah∘ψ) i j x =
        AE.BE AE.Ab i j x:=by
    intro x hx i j
    have hpv:∀ k:Fin 2,
        AE.At (AB.Ah∘ψ) k=ᶠ[nhds x]
          AE.At AE.Ab k:=fun k=>by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      have hevy:AB.Ah∘ψ=ᶠ[nhds y] AE.Ab:=by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz using hψ_eq z hz
      exact congrArg (fun L=>L (EuclideanSpace.single k (1:ℝ))) (hevy.fderiv_eq (𝕜 := ℝ))
    have hun:AE.Aa (AB.Ah∘ψ) x =
        AE.Aa AE.Ab x:=by
      simp only[AE.Aa,(hpv 0).self_of_nhds,(hpv 1).self_of_nhds]
    simp only[AE.BE,AE.At,hun,(hpv j).fderiv_eq (𝕜 := ℝ)]
  have hpvec_comp:∀ (f:Sphere2→Euc 3),
      ContMDiff (𝓡 2) (𝓡 3) ∞ f → ∀ x∈U,∀ k:Fin 2,
      AE.At (f∘ψ) k x =
        mfderiv (𝓡 2) (𝓡 3) f (ψ x) (chartVec ψ x k):=by
    intro f hf x hx k
    have hc:=congrArg (fun L=>L (EuclideanSpace.single k (1:ℝ))) (mfderiv_comp x
      (hf.contMDiffAt.mdifferentiableAt (by simp))
      ((hψ_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)))
    rwa[mfderiv_eq_fderiv] at hc
  have hg_init:∀ x∈U,∀ i j:Fin 2,
      chartMetric (g 0) ψ x i j=AE.g0 x i j:=by
    intro x hx i j
    have hev:AB.Ah∘ψ=ᶠ[nhds x] AE.Ab:=by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy using hψ_eq y hy
    have hpv:∀ k:Fin 2,AE.At AE.Ab k x =
        mfderiv (𝓡 2) (𝓡 3) AB.Ah (ψ x) (chartVec ψ x k) :=
      fun k=>(congrArg (fun L=>L (EuclideanSpace.single k (1:ℝ)))
        (hev.fderiv_eq (𝕜 := ℝ)).symm).trans (hpvec_comp AB.Ah hι_sm x hx k)
    rw[hflow.2.1]; simp only[AE.g0,hpv i,hpv j]; rfl
  let gLoc:ℝ→Euc 2→Fin 2→Fin 2→ℝ :=
    fun t x i j=>chartMetric (g t) ψ x i j
  let r₀:ℝ:=8*Real.pi/AA.Al (fun u=>Real.exp (v₀ u))
  let F:ℝ→Euc 2→Euc 3:=fun t x=>φ t (ψ x)
  let σ:Euc 2→Euc 3:=AC.Af (-1)
  have hσ_n:∀ z,‖σ z‖=1:=fun z =>
    mem_sphere_zero_iff_norm.mp (AC.AN (by norm_num) z)
  let Ω:ℝ × Euc 2→ℝ:=fun p =>
    v (p.1,σ p.2)+Real.log (4/(1+(p.2 0^2+p.2 1^2))^2)
  have hg_pos:∀ t∈Set.Ico 0 ε,∀ x∈U,0 < AE.Au (gLoc t) x:=by
    intro t _ x hx
    have hmd:AE.Au (gLoc t) x =
        Real.exp (v (t,(ψ x).1)-v₀ (ψ x).1)^2*AE.Au AE.g0 x:=by
      have hc:∀ i j,gLoc t x i j =
          Real.exp (v (t,(ψ x).1)-v₀ (ψ x).1)*AE.g0 x i j:=fun i j=>by
        rw[← hg_init x hx i j,hflow.2.1,hg₀_eq]
        change Real.exp (v (t,(ψ x).1))*_ =
          Real.exp (v (t,(ψ x).1)-v₀ (ψ x).1)*(Real.exp (v₀ (ψ x).1)*_)
        rw[← mul_assoc,← Real.exp_add,sub_add_cancel]
      simp only[AE.Au,hc]; ring
    rw[hmd]; exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) (AE.AX hx)
  have hΩ_sm:ContDiffOn ℝ ∞ Ω (Set.Ico 0 ε×ˢSet.univ):=by
    have hL:ContDiff ℝ ∞ (fun z:Euc 2 =>
        Real.log (4/(1+(z 0^2+z 1^2))^2)) :=
      (contDiff_const.div ((contDiff_const.add
        (((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).contDiff.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).contDiff.pow 2))).pow 2)
        fun z=>show (1+(z 0^2+z 1^2))^2≠0 by positivity).log
        fun z=>show (4:ℝ)/(1+(z 0^2+z 1^2))^2≠0 by positivity
    exact (hv_sm.comp (contDiffOn_fst.prodMk
        ((AC.AS (-1)).contDiffOn.comp contDiffOn_snd fun _ hp=>hp.2))
      fun _ hp=>⟨hsubT hp.1,trivial⟩).add (hL.contDiffOn.comp contDiffOn_snd fun _ hp=>hp.2)
  have hΩ00:Real.exp (-Ω (0,0))=AB.Ad 0^2:=by
    have hv00:v (0,σ 0)=f₀ 1:=by
      rw[hv_init (σ 0) (hσ_n 0)]; change f₀ (σ 0 2)=f₀ 1
      have:σ 0 2=1:=by change (-1:ℝ)*(0^2+0^2-1)/(1+(0^2+0^2))=1; norm_num
      rw[this]
    have hL0:Real.log (4/(1+((0:Euc 2) 0^2+(0:Euc 2) 1^2))^2) =
        Real.log 4:=by simp
    change Real.exp (-(v (0,σ 0)+_))=_
    rw[hv00,hL0,Real.exp_neg,Real.exp_add,hf₀_1,
      Real.exp_log (show (0:ℝ)<4 by norm_num),ha0]
    simp only[mul_inv_rev,inv_inv]; ring
  have hR_val:∀ t∈Set.Ico 0 ε,∀ z:Euc 2,
      -Real.exp (-Ω (t,z))*AE.BC (fun y=>Ω (t,y)) z =
        Real.exp (-v (t,σ z))*(2-AA.Ak (fun y=>v (t,y)) (σ z)):=by
    intro t ht z
    obtain⟨ft,hft,hfte⟩:=hv_axis t (hsubT ht)
    have hl:=AC.AU (w:=fun y=>v (t,y))
      (contDiffOn_univ.mp (hv_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ _=>⟨hsubT ht,trivial⟩)) hft hfte z
    change AE.BC (fun y=>Ω (t,y)) z=_ at hl
    have hD:(4:ℝ)/(1+(z 0^2+z 1^2))^2>0:=by positivity
    dsimp only[Ω]; rw[hl,neg_add,Real.exp_add,Real.exp_neg (Real.log _),Real.exp_log hD]
    have hL_eq:AC.Ak (fun y=>v (t,y)) (σ z) =
        AA.Ak (fun y=>v (t,y)) (σ z):=rfl
    change _=Real.exp (-v (t,σ z))*(2-AA.Ak (fun y=>v (t,y)) (σ z))
    rw[← hL_eq]; field_simp[hD.ne']; ring
  have hΩ_dt:∀ t∈Set.Ico 0 ε,∀ z:Euc 2,
      HasDerivWithinAt (fun s=>Ω (s,z))
        (r₀-(-Real.exp (-Ω (t,z))*AE.BC (fun y=>Ω (t,y)) z))
        (Set.Ico 0 ε) t:=fun t ht z=>by
    refine(((hv_pde t (hsubT ht) (σ z) (hσ_n z)).mono hsubT).add_const
      (Real.log (4/(1+(z 0^2+z 1^2))^2))).congr_deriv ?_
    rw[hR_val t ht z]; ring
  have hscal_eq:∀ t∈Set.Ico 0 ε,∀ x∈U,
      AE.Ax (gLoc t) x =
        -Real.exp (-Ω (t,AB.Ad (x 0^2+x 1^2)•x)) *
          AE.BC (fun y=>Ω (t,y))
            (AB.Ad (x 0^2+x 1^2)•x):=by
    intro t ht x hx
    set z:=AB.Ad (x 0^2+x 1^2)•x
    have hψσ:(ψ x).1=σ z:=by
      have hz:∀ k,z k=AB.Ad (x 0^2+x 1^2)*x k:=fun _=>rfl
      ext m; fin_cases m
      · exact rfl
      · exact rfl
      · change (1-_)/(1+_)=(-1)*(z 0^2+z 1^2-1)/(1+(z 0^2+z 1^2))
        rw[hz 0,hz 1]; dsimp only[AB.Ad]; ring
    obtain⟨ft,hft,hfte⟩:=hv_axis t (hsubT ht)
    have hsc:=(AC.AL
      (contDiffOn_univ.mp (hv_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ _=>⟨hsubT ht,trivial⟩)) hft hfte hψ hx).2
    rw[hR_val t ht z,← hψσ]; exact hsc
  have hF_sm:ContDiffOn ℝ ∞ (fun p:ℝ × Euc 2=>F p.1 p.2)
      (Set.Ico 0 ε×ˢU):=by
    rw[← contMDiffOn_iff_contDiffOn,modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    exact hφ_sm.comp (contMDiffOn_fst.prodMk (hψ_sm.comp contMDiffOn_snd fun _ hp=>hp.2))
      fun _ hp=>⟨hp.1,trivial⟩
  have hF_iso:∀ t∈Set.Ico 0 ε,∀ x∈U,∀ i j:Fin 2,
      @inner ℝ (Euc 3) _
        (AE.At (F t) i x) (AE.At (F t) j x)=gLoc t x i j:=by
    intro t ht x hx i j
    obtain⟨⟨hφt_sm,_,_⟩,hφt_met⟩:=hφ_iso t ht
    change @inner ℝ (Euc 3) _
        (AE.At (φ t∘ψ) i x) (AE.At (φ t∘ψ) j x)=_
    rw[hpvec_comp (φ t) hφt_sm x hx i,hpvec_comp (φ t) hφt_sm x hx j]
    exact congrArg (fun M:MetricTensor =>
      M (ψ x) (chartVec ψ x i) (chartVec ψ x j)) hφt_met
  exact AE.AH ε hε r₀ gLoc Ω
    AB.Ad F s_sign hs_sign hg_pos
    (fun i j=>(hflow.2.2.1 U ψ hψ i j).mono (Set.prod_mono hsubT Set.Subset.rfl))
    hg_init ha_sm ha_pos hΩ_sm hΩ00 hΩ_dt hscal_eq hF_sm hF_iso
    (fun x hx i j=>(hrigid x hx i j).trans (congrArg (s_sign * ·) (hsff_eq x hx i j)))
end
