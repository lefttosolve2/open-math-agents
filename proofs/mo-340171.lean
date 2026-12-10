import OMAStatements.S_mo_340171
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.Matrix

namespace OMA.P_mo_340171
open OMA.S_mo_340171 MeasureTheory MvPolynomial Matrix
open Finset (range sum_congr sum_mul mul_sum sum_add_distrib sum_sub_distrib sum_eq_zero
  sum_eq_single sum_insert sum_nonneg sum_le_sum sum_le_sum_of_subset_of_nonneg sum_comm
  sum_const_zero sum_ite_eq sum_ite_eq' sum_singleton sum_range_succ prod_range_succ
  prod_mul_distrib single_le_sum sum_sdiff sum_image mem_univ mem_range mem_filter mem_image
  mem_biUnion eq_empty_of_forall_notMem mem_union mem_union_left mem_union_right prod_congr
  mem_product sum_empty)
open Submodule (subset_span span_induction span_le mem_orthogonal' isClosed_orthogonal
  starProjection_apply_mem sub_starProjection_mem_orthogonal bot_orthogonal_eq_top mem_bot)
open Complex (I ofReal_re ofReal_pow ofReal_mul ofReal_add ofReal_sub ofReal_neg ofReal_one
  ofReal_zero ofReal_natCast ofReal_sum ofReal_div add_re mul_re zero_re one_re re_sum conj_ofReal
  mul_conj conj_mul' norm_real normSq_eq_norm_sq continuous_ofReal reCLM ofRealCLM)
open Sum (elim elim_inl elim_inr)
open Set (univ Icc left_mem_Icc right_mem_Icc subset_univ uIcc_of_le uIcc_of_ge mem_singleton_iff
  indicator_of_mem indicator_of_notMem)
open Filter (Eventually Tendsto atTop)
open ContinuousMap (coe_mk coe_sum)
open Real (sqrt cosh sinh cos sin log pi_pos norm_eq_abs dist_eq exp_pos exp_neg exp_add exp_log
  sqrt_sq sq_sqrt sqrt_nonneg sqrt_pos rpow_add rpow_natCast rpow_neg rpow_zero rpow_nonneg
  rpow_mul cosh_sq_sub_sinh_sq hasDerivAt_cos hasDerivAt_sin hasDerivAt_cosh hasDerivAt_sinh
  continuous_exp continuous_sqrt)
open Metric (tendsto_atTop eventually_nhds_iff isOpen_iff mem_closedBall closedBall
  uniformContinuousOn_iff ball_mem_nhds)
open Nat (cast_add cast_one cast_zero cast_nonneg cast_pos cast_le cast_lt cast_sub factorial)
noncomputable section
private lemma hcsK {X E:Type} [TopologicalSpace X] [CompactSpace X] [Zero E] (f:X→E) :
  HasCompactSupport f := HasCompactSupport.of_compactSpace f
private lemma cInt {X E:Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ:Measure X} [IsFiniteMeasureOnCompacts μ]
  {f:X→E} (hf:Continuous f) : Integrable f μ := hf.integrable_of_hasCompactSupport (hcsK f)
private abbrev MvP := MvPolynomial
private abbrev SOpq := specialOrthogonalPQ
private abbrev GLm := Matrix.GeneralLinearGroup
private abbrev hSub := homogeneousSubmodule
private abbrev ISV := IsSmoothVector
private abbrev HDW := HasDerivedWord
private abbrev IOP := IsOneParamSubgroup
private abbrev URep := UnitaryRepresentation
private abbrev ICIF := IsContinuousInvariantFunctional
private abbrev IUR := IsUnipotentRadical
private abbrev IUS := IsUnipotentSubgroup
private abbrev IPS := IsParabolicSubgroup
private abbrev ITI := IsTotallyIsotropic
private abbrev sopq := soLieAlgebra
private def Sph (n:ℕ):Type :={u:Fin n→ℝ // ∑ i:Fin n,(u i)^2=1}
private lemma sc (p q:ℕ)(x y:Fin p⊕Fin q→ℝ) : signatureForm p q x y=signatureForm p q y x:=by
 simp only[signatureForm,mul_comm]
private lemma se (p q:ℕ)(x1 x2 y:Fin p⊕Fin q→ℝ) :
  signatureForm p q (x1+x2) y=signatureForm p q x1 y+signatureForm p q x2 y:=by
 simp only[signatureForm,Pi.add_apply,add_mul,sum_add_distrib];ring
private lemma s2 (p q:ℕ)(x y1 y2:Fin p⊕Fin q→ℝ) :
  signatureForm p q x (y1+y2)=signatureForm p q x y1+signatureForm p q x y2:=by
 rw[sc,se,sc p q y1,sc p q y2]
private lemma ss (p q:ℕ)(c:ℝ)(x y:Fin p⊕Fin q→ℝ) :
  signatureForm p q (c•x) y=c*signatureForm p q x y:=by
 simp only[signatureForm,Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum];ring
private lemma s1 (p q:ℕ)(c:ℝ)(x y:Fin p⊕Fin q→ℝ) :
  signatureForm p q x (c•y)=c*signatureForm p q x y:=by
 rw[sc,ss,sc]
private def si (p q:ℕ) : (Fin p⊕Fin q→ℝ) →ₗ[ℝ] (Fin p⊕Fin q→ℝ) →ₗ[ℝ] ℝ where
 toFun x :=
  { toFun:=fun y=>signatureForm p q x y
    map_add':=s2 p q x
    map_smul':=fun c y=>s1 p q c x y }
 map_add' x1 x2:=LinearMap.ext fun y=>se p q x1 x2 y
 map_smul' c x:=LinearMap.ext fun y=>ss p q c x y
private lemma sb (p q:ℕ) : signatureMatrix p q*signatureMatrix p q=1:=by
 simp only[signatureMatrix,diagonal_mul_diagonal];rw[←diagonal_one]
 congr 1
 ext s
 cases s <;> norm_num
private lemma sf (p q:ℕ)(x y:Fin p⊕Fin q→ℝ) :
  signatureForm p q x y=dotProduct x ((signatureMatrix p q).mulVec y):=by
 simp only[signatureForm,signatureMatrix,dotProduct,mulVec_diagonal,
  Fintype.sum_sum_type,elim_inl,elim_inr,one_mul,neg_one_mul,mul_neg,
  Finset.sum_neg_distrib,sub_eq_add_neg]
private lemma sy (p q:ℕ){x:Fin p⊕Fin q→ℝ}(h:∀ y,signatureForm p q x y=0):x=0:=by
 funext s
 cases s with
 | inl i =>
   have hi:=h (Pi.single (Sum.inl i) 1);simp[signatureForm,Pi.single_apply] at hi;exact hi
 | inr j =>
   have hj:=h (Pi.single (Sum.inr j) 1);simp[signatureForm,Pi.single_apply] at hj;exact hj
private lemma mb (p q:ℕ) (M:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ) :
   (∀ x y,signatureForm p q (M.mulVec x) (M.mulVec y)=signatureForm p q x y) ↔
    M.transpose*signatureMatrix p q*M=signatureMatrix p q:=by
 constructor
 · intro h
   ext r s
   have hrs:=h (Pi.single r 1) (Pi.single s 1)
   have hA:∀ a b,signatureForm p q (M.mulVec a) (M.mulVec b) =
     dotProduct a ((M.transpose*signatureMatrix p q*M).mulVec b):=fun a b=>by
    rw[sf,dotProduct_mulVec,←vecMul_transpose,
     ← dotProduct_mulVec,←dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec]
   rw[hA,sf] at hrs;simpa[mulVec,dotProduct,Pi.single_apply] using hrs
 · intro h x y
   have hA:signatureForm p q (M.mulVec x) (M.mulVec y) =
     dotProduct x ((M.transpose*signatureMatrix p q*M).mulVec y):=by
    rw[sf,dotProduct_mulVec,←vecMul_transpose,
     ← dotProduct_mulVec,←dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec]
   rw[hA,h,sf]
private def m0 {p q:ℕ}(M N:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ) (hMN:M*N=1) (hNM:N*M=1)
  (hform:∀ x y,signatureForm p q (M.mulVec x) (M.mulVec y)=signatureForm p q x y)
  (hdet:M.det=1):SOpq p q :=
 ⟨⟨M,N,hMN,hNM⟩,hform,hdet⟩
private lemma s6 {P:Subgroup (SOpq 1 1)}(hP:IPS 1 1 P):P=⊤:=by
 rcases hP with ⟨k,W,⟨hne,hiso,hmono⟩,hmem⟩
 by_cases hk:k=0
 · subst hk
   rw[eq_top_iff];intro g _
   exact(hmem g).2 fun i=>Fin.elim0 i
 · have hI:0<k:=Nat.pos_of_ne_zero hk
   let i0:Fin k:=⟨0,hI⟩
   have hex:∃ z∈W i0,z≠0:=by
    by_contra hall
    apply hne i0
    rw[eq_bot_iff];intro z hz
    by_contra hzne
    exact hall ⟨z,hz,hzne⟩
   rcases hex with ⟨z,hzW,hzne⟩
   have hzz:z (Sum.inl 0)^2=z (Sum.inr 0)^2:=by
    have:=hiso i0 z hzW z hzW
    simp[signatureForm] at this;linarith
   have hz0:z (Sum.inl 0)≠0:=by
    intro h0
    have h1:z (Sum.inr 0)=0:=by nlinarith
    apply hzne
    funext s
    rcases s with i | j
    · fin_cases i;exact h0
    · fin_cases j;exact h1
   have hε : ∃ ε : ℝ,(ε = 1 ∨ ε = -1)∧z (Sum.inr 0) = ε * z (Sum.inl 0):=by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzz.symm with h | h
    · exact⟨1,Or.inl rfl,by linarith⟩
    · exact⟨-1,Or.inr rfl,by linarith⟩
   rcases hε with ⟨ε,hεval,hzε⟩
   have hε2 : ε ^ 2=1:=by rcases hεval with rfl | rfl <;> norm_num
   let e:Fin 1⊕Fin 1→ℝ:=elim (fun _=>1) (fun _=>ε)
   have hsub:∀ j:Fin k,∀ w∈W j,w=w (Sum.inl 0)•e:=by
    intro j w hw;have hA:z∈W j:=hmono.monotone (show i0≤j from Nat.zero_le j.1) hzW
    have hzw:=hiso j z hA w hw;simp only[signatureForm,Fin.sum_univ_one,hzε] at hzw
    have hwε : w (Sum.inr 0) = ε * w (Sum.inl 0):=by
      have:z (Sum.inl 0)*(w (Sum.inl 0) - ε * w (Sum.inr 0))=0:=by linarith[hzw]
      have h2:=(mul_eq_zero.mp this).resolve_left hz0
      calc w (Sum.inr 0) = ε ^ 2*w (Sum.inr 0):=by rw[hε2,one_mul]
        _ = ε * (ε * w (Sum.inr 0)):=by ring
        _ = ε * w (Sum.inl 0):=by rw[show ε * w (Sum.inr 0)=w (Sum.inl 0) by linarith]
    funext s
    rcases s with r | r <;> fin_cases r <;> simp[e,hwε,mul_comm]
   have heW:∀ j:Fin k,e∈W j:=by
    intro j;have hA:z∈W j:=hmono.monotone (show i0≤j from Nat.zero_le j.1) hzW
    have hze:z=z (Sum.inl 0)•e:=hsub j z hA
    have hsm:(z (Sum.inl 0))⁻¹ • (z (Sum.inl 0)•e)∈W j :=hze▸(W j).smul_mem (z (Sum.inl 0))⁻¹ hA
    rwa[smul_smul,inv_mul_cancel₀ hz0,one_smul] at hsm
   rw[eq_top_iff];intro g _;rw[hmem];intro j w hw;rw[hsub j w hw,mulVec_smul]
   apply(W j).smul_mem
   let a:=g.1.1 (Sum.inl 0) (Sum.inl 0);let b:=g.1.1 (Sum.inl 0) (Sum.inr 0)
   let c:=g.1.1 (Sum.inr 0) (Sum.inl 0);let d:=g.1.1 (Sum.inr 0) (Sum.inr 0)
   have hJ:=(mb 1 1 g.1.1).mp g.2.1
   have h11:a^2-c^2=1:=by
    have:=congrFun (congrFun hJ (Sum.inl 0)) (Sum.inl 0)
    simp[mul_apply,signatureMatrix,Fintype.sum_sum_type] at this;dsimp only[a,c];linarith
   have h22:b^2-d^2 = -1:=by
    have:=congrFun (congrFun hJ (Sum.inr 0)) (Sum.inr 0)
    simp[mul_apply,signatureMatrix,Fintype.sum_sum_type] at this;dsimp only[b,d];linarith
   have h12:a*b-c*d=0:=by
    have:=congrFun (congrFun hJ (Sum.inl 0)) (Sum.inr 0)
    simp[mul_apply,signatureMatrix,Fintype.sum_sum_type] at this;dsimp only[a,b,c,d];linarith
   have hdet:a*d-b*c=1:=by
    have hd:=g.2.2
    let eqv:Fin 2 ≃ Fin 1⊕Fin 1 :=
      { toFun:=fun i=>if i=0 then Sum.inl 0 else Sum.inr 0
        invFun:=elim (fun _=>0) (fun _=>1)
        left_inv:=fun i=>by fin_cases i <;> rfl
        right_inv:=fun s=>by rcases s with i | i <;> fin_cases i <;> rfl }
    rw[←Matrix.det_reindex_self eqv.symm g.1.1,Matrix.det_fin_two] at hd
    simpa[eqv,a,b,c,d] using hd
   have hge:c + ε * d = ε * (a + ε * b):=by
    rcases hεval with rfl | rfl
    · have hsq:(c+d)^2=(a+b)^2:=by nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · linarith
      · exfalso
        have hE:a+c≠0:=fun h0=>by
          have:(a+c)*(a-c)=1:=by ring_nf;linarith[h11]
          rw[h0,zero_mul] at this;norm_num at this
        have hbd:b+d = -(a+c):=by linarith
        have hdb:(a+c)*((a-c)+(d-b))=0:=by
          calc (a+c)*((a-c)+(d-b))
              = (a^2-c^2)-(-(a+c))*(d-b):=by ring
            _ = (a^2-c^2)-(d^2-b^2):=by rw[←hbd];ring
            _ = 0:=by linarith
        have h2:a-c = -(d-b):=by
          linarith[(mul_eq_zero.mp hdb).resolve_left hE]
        have h3:a*d-b*c = -(d^2-b^2):=by
          calc a*d-b*c=((a+c)*(d-b)+(a-c)*(d+b))/2:=by ring
            _ = (-(b+d)*(d-b) + -(d-b)*(d+b))/2:=by
                rw[show a+c = -(b+d) by linarith,h2]
            _ = -(d^2-b^2):=by ring
        linarith
    · have hsq:(c-d)^2=(a-b)^2:=by nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exfalso
        have hE:a-c≠0:=fun h0=>by
          have:(a-c)*(a+c)=1:=by ring_nf;linarith[h11]
          rw[h0,zero_mul] at this;norm_num at this
        have hbd:d-b = -(a-c):=by linarith
        have hdb:(a-c)*((a+c)+(d+b))=0:=by
          calc (a-c)*((a+c)+(d+b))
              = (a^2-c^2)-(-(a-c))*(d+b):=by ring
            _ = (a^2-c^2)-(d^2-b^2):=by rw[←hbd];ring
            _ = 0:=by linarith
        have h2:a+c = -(d+b):=by
          linarith[(mul_eq_zero.mp hdb).resolve_left hE]
        have h3:a*d-b*c = -(d^2-b^2):=by
          calc a*d-b*c=((a+c)*(d-b)+(a-c)*(d+b))/2:=by ring
            _ = (-(d+b)*(d-b) + -(d-b)*(d+b))/2:=by
                rw[h2,show a-c = -(d-b) by linarith]
            _ = -(d^2-b^2):=by ring
        linarith
      · linarith
   have hmv:g.1.1.mulVec e=(a + ε * b)•e:=by
    funext s
    rcases s with r | r <;> fin_cases r
    · simp[mulVec,dotProduct,Fintype.sum_sum_type,e,a,b,mul_comm]
    · simp only[mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_one,e,
        elim_inl,elim_inr,mul_one,Pi.smul_apply,smul_eq_mul]
      change c+d * ε = (a + ε * b) * ε;linarith[hge]
   rw[hmv];exact(W j).smul_mem _ (heW j)
private lemma nu {V:Type}[AddCommGroup V][Module ℝ V] [FiniteDimensional ℝ V]{H:Set (V ≃ₗ[ℝ] V)}
  (hmul:∀ f∈H,∀ g∈H,f.trans g∈H)
  (hconj:∀ S:V ≃ₗ[ℝ] V,∀ f∈H,(S.symm.trans f).trans S∈H)
  (hunip:∀ f∈H,∃ m:ℕ,(f.toLinearMap-LinearMap.id)^m=0)
  {f:V ≃ₗ[ℝ] V}(hf:f∈H):f=LinearEquiv.refl ℝ V:=by
 classical
 by_contra hne
 let N:V →ₗ[ℝ] V:=f.toLinearMap-LinearMap.id
 have hN0:N≠0:=by
  intro h0
  apply hne
  ext x
  have:=LinearMap.congr_fun h0 x
  simp[N,sub_eq_zero] at this;exact this
 let hm:=Nat.find_spec (hunip f hf);let m:=Nat.find (hunip f hf);have hE:N^m=0:=hm
 have hm0:m≠0:=by
  intro h0;rw[h0,pow_zero] at hE
  have:N=0:=by
    have h1:=LinearMap.congr_fun hE
    obtain⟨x,hx⟩:∃ x:V,N x≠0:=by
     by_contra hall;apply hN0;ext x;by_contra hnx;exact hall ⟨x,hnx⟩
    exact absurd (h1 (N x)) (by simpa using hx)
  exact hN0 this
 have hm1:m≠1:=by
  intro h1;rw[h1,pow_one] at hE;exact hN0 hE
 have hm2:2≤m:=by omega
 have hZ:N^(m-1)≠0:=Nat.find_min (hunip f hf) (by omega)
 obtain⟨x,hx⟩:∃ x:V,(N^(m-1)) x≠0:=by
  by_contra hall;apply hZ;ext x;by_contra hnx;exact hall ⟨x,hnx⟩
 let v:V:=(N^(m-2)) x;let y:V:=N v
 have hy:y≠0:=by
  have:y=(N^(m-1)) x:=by
    have hk:m-1=(m-2)+1:=by omega
    rw[hk,pow_succ'];rfl
  rwa[this]
 have hNy:N y=0:=by
  have:N y=(N^m) x:=by
    have hk:m=(m-2)+1+1:=by omega
    rw[hk,pow_succ',pow_succ'];rfl
  rw[this,hE,LinearMap.zero_apply]
 have hfv:f v=v+y:=by
  have:f v-v=y:=rfl
  rw[←this];abel
 have hfy:f y=y:=by
  have:f y-y=0:=hNy
  exact sub_eq_zero.mp this
 have hli:LinearIndependent ℝ ![v,y]:=by
  rw[Fintype.linearIndependent_iff];intro c hc
  have hsum:c 0•v+c 1•y=0:=by simpa[Fin.sum_univ_two] using hc
  have hNc:c 0•y=0:=by
    have:=congrArg N hsum
    simpa[map_add,map_smul,hNy] using this
  have hc0:c 0=0:=(smul_eq_zero.mp hNc).resolve_right hy
  have hc1:c 1=0:=by
    rw[hc0,zero_smul,zero_add] at hsum;exact(smul_eq_zero.mp hsum).resolve_right hy
  intro i;fin_cases i <;> assumption
 let W2:Submodule ℝ V:=Submodule.span ℝ (Set.range ![v,y])
 obtain⟨Wc,hWc⟩:=Submodule.exists_isCompl W2
 let b2:Module.Basis (Fin 2) ℝ W2:=Module.Basis.span hli
 let hA:W2 ≃ₗ[ℝ] W2:=b2.equiv (b2.reindex (Equiv.swap (0:Fin 2) 1)) (Equiv.refl _)
 have hT:(hA ⟨v,subset_span ⟨0,rfl⟩⟩:V)=y:=by
  have hb0:(⟨v,subset_span ⟨0,rfl⟩⟩:W2)=b2 0 :=
    Subtype.ext (congrArg Subtype.val (Module.Basis.span_apply hli 0).symm)
  have hs0:hA (b2 0)=b2 1:=by
    simp only[hA,Module.Basis.equiv_apply,Equiv.refl_apply,Module.Basis.reindex_apply]
    congr 1
  rw[hb0,hs0];exact congrArg Subtype.val (Module.Basis.span_apply hli 1)
 have hW:(hA ⟨y,subset_span ⟨1,rfl⟩⟩:V)=v:=by
  have hb1:(⟨y,subset_span ⟨1,rfl⟩⟩:W2)=b2 1 :=
    Subtype.ext (congrArg Subtype.val (Module.Basis.span_apply hli 1).symm)
  have hs1:hA (b2 1)=b2 0:=by
    simp only[hA,Module.Basis.equiv_apply,Equiv.refl_apply,Module.Basis.reindex_apply]
    congr 1
  rw[hb1,hs1];exact congrArg Subtype.val (Module.Basis.span_apply hli 0)
 let E2:=Submodule.prodEquivOfIsCompl W2 Wc hWc
 let S:V ≃ₗ[ℝ] V :=E2.symm.trans ((hA.prodCongr (LinearEquiv.refl ℝ Wc)).trans E2)
 have hSv:S v=y:=by
  have hv:E2.symm v=(⟨v,subset_span ⟨0,rfl⟩⟩,(0:Wc)) :=E2.symm_apply_eq.mpr (add_zero v).symm
  change E2 ((hA.prodCongr (LinearEquiv.refl ℝ Wc)) (E2.symm v))=y
  rw[hv];exact(add_zero _).trans hT
 have hSy:S y=v:=by
  have hy':E2.symm y=(⟨y,subset_span ⟨1,rfl⟩⟩,(0:Wc)) :=E2.symm_apply_eq.mpr (add_zero y).symm
  change E2 ((hA.prodCongr (LinearEquiv.refl ℝ Wc)) (E2.symm y))=v
  rw[hy'];exact(add_zero _).trans hW
 have hV:S.symm v=y:=S.symm_apply_eq.mpr hSy.symm;have hI:S.symm y=v:=S.symm_apply_eq.mpr hSv.symm
 let g:V ≃ₗ[ℝ] V:=f.trans ((S.symm.trans f).trans S);have hgH:g∈H:=hmul f hf _ (hconj S f hf)
 have hgv:g v=(2:ℝ)•v+y:=by
  simp only[g,LinearEquiv.trans_apply,hfv,map_add,hV,hI,hfy,hSv,hSy]
  module
 have hgy:g y=v+y:=by
  simp only[g,LinearEquiv.trans_apply,hfy,hI,hfv,map_add,hSv,hSy];rw[add_comm]
 let φ : ℝ:=(1+sqrt 5)/2
 have hφpos:0 < φ := by positivity
 have hφsq : φ ^ 2 = φ + 1:=by
  simp only[φ];ring_nf;rw[sq_sqrt (by norm_num)];ring
 let e:V := φ • v+y
 have z1:e≠0:=by
  intro he0
  have:=Fintype.linearIndependent_iff.mp hli ![φ,1] (by simpa[Fin.sum_univ_two,e] using he0) 1
  norm_num at this
 let M:V →ₗ[ℝ] V:=g.toLinearMap-LinearMap.id
 have hMe:M e = φ • e:=by
  change g (φ • v+y)-(φ • v+y) = φ • (φ • v+y)
  rw[map_add,map_smul,hgv,hgy,smul_add,smul_smul,smul_add,smul_smul,←sq,hφsq]
  module
 have z0:∀ r:ℕ,(M^r) e=(φ ^ r)•e:=by
  intro r
  induction r with
  | zero=>simp
  | succ r ih =>
    rw[pow_succ',Module.End.mul_apply,ih,map_smul,hMe,smul_smul,pow_succ',mul_comm]
 obtain⟨r,hr⟩:=hunip g hgH
 have h0:(φ ^ r)•e=0:=by rw[←z0 r,hr,LinearMap.zero_apply]
 exact absurd ((smul_eq_zero.mp h0).resolve_right z1) (pow_ne_zero r hφpos.ne')
private lemma edi (p q:ℕ){m:ℕ}(w:Fin m→Fin p⊕Fin q→ℝ) (hli:LinearIndependent ℝ w)
   (hiso:∀ a b:Fin m,signatureForm p q (w a) (w b)=0) :
   ∃ w':Fin m→Fin p⊕Fin q→ℝ,(∀ a b:Fin m,signatureForm p q (w' a) (w b)=if a=b then 1 else 0) ∧
     (∀ a b:Fin m,signatureForm p q (w' a) (w' b)=0):=by
 let Φ : (Fin p⊕Fin q→ℝ) →ₗ[ℝ] (Fin m→ℝ) :=
   { toFun:=fun z a=>signatureForm p q z (w a)
     map_add':=fun z1 z2=>funext fun a=>se p q z1 z2 (w a)
     map_smul':=fun c z=>funext fun a=>ss p q c z (w a) }
 have hsurj:Function.Surjective Φ := by
   rw[←LinearMap.range_eq_top]
   by_contra hne
   obtain⟨f,hfr,hfne⟩:∃ f:Module.Dual ℝ (Fin m→ℝ),
       (∀ y∈LinearMap.range Φ,f y=0)∧f≠0:=by
     obtain⟨Q,hQ⟩:=Submodule.exists_isCompl (LinearMap.range Φ)
     have hQne:Q≠⊥:=by
       intro h0
       apply hne
       have:=hQ.sup_eq_top
       rwa[h0,sup_bot_eq] at this
     obtain⟨q0,hq0,hq0ne⟩:∃ q0∈Q,q0≠0:=by
       by_contra hall;apply hQne;rw[eq_bot_iff];intro x hx;by_contra hnx
       exact hall ⟨x,hx,hnx⟩
     obtain⟨a0,ha0⟩:∃ a0:Fin m,(q0:Fin m→ℝ) a0≠0:=by
       by_contra hall;apply hq0ne;funext a;by_contra hna;exact hall ⟨a,hna⟩
     let g':Q →ₗ[ℝ] ℝ:=(LinearMap.proj a0).comp Q.subtype;have hg:g' ⟨q0,hq0⟩≠0:=ha0
     let EQ:=Submodule.prodEquivOfIsCompl (LinearMap.range Φ) Q hQ
     let f:(Fin m→ℝ) →ₗ[ℝ] ℝ :=
       g'.comp ((LinearMap.snd ℝ (LinearMap.range Φ) Q).comp EQ.symm.toLinearMap)
     refine⟨f,fun y hy => ?_,fun hf0 => ?_⟩
     · have hyE:EQ.symm y=(⟨y,hy⟩,0):=EQ.symm_apply_eq.mpr (add_zero y).symm
       change g' (EQ.symm y).2=0;rw[hyE,map_zero]
     · have hqE:EQ.symm q0=(0,⟨q0,hq0⟩):=EQ.symm_apply_eq.mpr (zero_add q0).symm
       have h0:g' (EQ.symm q0).2=0:=LinearMap.congr_fun hf0 q0;rw[hqE] at h0;exact hg h0
   let c:Fin m→ℝ:=fun a=>f (Pi.single a 1)
   have hfc:∀ y:Fin m→ℝ,f y=∑ a:Fin m,c a*y a:=by
     intro y
     have hy:y=∑ a:Fin m,y a•Pi.single a 1:=by
       funext a;simp[Pi.single_apply]
     conv_lhs=>rw[hy]
     simp[map_sum,map_smul,c,mul_comm]
   have hA:∑ a:Fin m,c a•w a=0:=by
     apply sy p q
     intro z;rw[sc];have h1:=hfr (Φ z) ⟨z,rfl⟩;rw[hfc] at h1
     have h2:signatureForm p q z (∑ a:Fin m,c a•w a) =
        ∑ a:Fin m,c a*signatureForm p q z (w a):=by
       change(si p q z) (∑ a:Fin m,c a•w a)=_;rw[map_sum];simp[si]
     exact h2.trans h1
   have hc0:∀ a,c a=0:=Fintype.linearIndependent_iff.mp hli c hA
   apply hfne
   ext y
   simp[hfc,hc0]
 choose z hz using fun a:Fin m=>hsurj (Pi.single a 1)
 have hzw:∀ a b:Fin m,signatureForm p q (z a) (w b)=if a=b then 1 else 0:=by
   intro a b
   have:=congrFun (hz a) b
   simpa[Φ,Pi.single_apply,eq_comm] using this
 let w':Fin m→Fin p⊕Fin q→ℝ :=fun a=>z a-((1/2:ℝ) • ∑ c:Fin m,signatureForm p q (z a) (z c)•w c)
 refine⟨w',fun a b => ?_,fun a b => ?_⟩
 · have hsum:signatureForm p q (∑ c,signatureForm p q (z a) (z c)•w c) (w b)=0:=by
     change(si p q (∑ c,signatureForm p q (z a) (z c)•w c)) (w b)=0;rw[map_sum,LinearMap.sum_apply]
     exact sum_eq_zero fun c _=>by simp[si,hiso]
   change(si p q) (w' a) (w b)=_
   simp only[w',map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
   change signatureForm p q (z a) (w b) -
     1/2*signatureForm p q (∑ c,signatureForm p q (z a) (z c)•w c) (w b)=_
   rw[hsum,mul_zero,sub_zero,hzw]
 · have h1:∀ x y,signatureForm p q (∑ c,signatureForm p q (z x) (z c)•w c) (z y) =
       signatureForm p q (z x) (z y):=by
     intro x y
     have:signatureForm p q (z y) (∑ c,signatureForm p q (z x) (z c)•w c) =
        ∑ c,signatureForm p q (z x) (z c)*signatureForm p q (z y) (w c):=by
       change si p q (z y) _=_;simp[map_sum,map_smul,si]
     rw[sc,this];simp[hzw]
   have h2:signatureForm p q (∑ c,signatureForm p q (z a) (z c)•w c)
       (∑ d,signatureForm p q (z b) (z d)•w d)=0:=by
     change si p q _ _=0;simp[map_sum,map_smul,si,hiso]
   change si p q (w' a) (w' b)=0
   simp only[w',map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
   have ha:si p q (z a) (∑ c,signatureForm p q (z b) (z c)•w c) =
       signatureForm p q (z b) (z a):=by
     rw[←h1 b a];exact sc p q _ _
   have hb:(si p q (∑ c,signatureForm p q (z a) (z c)•w c)) (z b) =
       signatureForm p q (z a) (z b):=h1 a b
   have hab:(si p q (∑ c,signatureForm p q (z a) (z c)•w c))
       (∑ c,signatureForm p q (z b) (z c)•w c)=0:=h2
   have hsym:signatureForm p q (z b) (z a)=signatureForm p q (z a) (z b) :=sc p q _ _;rw[ha,hb,hab]
   change signatureForm p q (z a) (z b)-1/2*signatureForm p q (z a) (z b) -
     1/2*(signatureForm p q (z b) (z a)-1/2*0)=0
   rw[hsym];ring
private lemma e5 (p q:ℕ){k:ℕ} (W:Fin k→Submodule ℝ (Fin p⊕Fin q→ℝ))
  (hiso:∀ i:Fin k,ITI p q (W i)) (hmono:StrictMono W)
  (hk:0<k) (A:W ⟨0,hk⟩ ≃ₗ[ℝ] W ⟨0,hk⟩) :
  ∃ g:SOpq p q,(∀(i:Fin k) (x:Fin p⊕Fin q→ℝ),x∈W i→g.1.1.mulVec x∈W i) ∧
    (∀ x:W ⟨0,hk⟩,g.1.1.mulVec x.1=(A x).1):=by
 classical
 let i0:Fin k:=⟨0,hk⟩;let hZ:Fin k:=⟨k-1,Nat.sub_lt hk Nat.one_pos⟩;let d0:=Module.finrank ℝ (W i0)
 let b0:Module.Basis (Fin d0) ℝ (W i0):=Module.finBasis ℝ (W i0)
 let W0_in:Submodule ℝ (W hZ):=(W i0).comap (W hZ).subtype
 obtain⟨Wr_in,hWr⟩:=Submodule.exists_isCompl W0_in
 let Wr:Submodule ℝ (Fin p⊕Fin q→ℝ):=Wr_in.map (W hZ).subtype;let dr:=Module.finrank ℝ Wr
 let br:Module.Basis (Fin dr) ℝ Wr:=Module.finBasis ℝ Wr
 let w:Fin d0⊕Fin dr→Fin p⊕Fin q→ℝ :=elim (fun a=>(b0 a).1) (fun b=>(br b).1)
 have zh:Disjoint (W i0) Wr:=by
  rw[Submodule.disjoint_def];intro x hx0 hxr
  rcases hxr with ⟨y,hy,rfl⟩
  have hy0:y∈W0_in:=hx0
  have:y∈W0_in ⊓ Wr_in:=⟨hy0,hy⟩
  rw[hWr.inf_eq_bot,mem_bot] at this;simp[this]
 have zc:LinearIndependent ℝ w:=by
  rw[Fintype.linearIndependent_iff];intro c hc;rw[Fintype.sum_sum_type] at hc
  let u0:Fin p⊕Fin q→ℝ:=∑ a:Fin d0,c (Sum.inl a)•(b0 a).1
  let ur:Fin p⊕Fin q→ℝ:=∑ b:Fin dr,c (Sum.inr b)•(br b).1
  have hu0:u0∈W i0:=Submodule.sum_mem _ fun a _=>(W i0).smul_mem _ (b0 a).2
  have hur : -ur∈Wr :=(Wr).neg_mem (Submodule.sum_mem _ fun b _=>Wr.smul_mem _ (br b).2)
  have heq:u0 = -ur:=eq_neg_of_add_eq_zero_left hc
  have z2:u0=0:=Submodule.disjoint_def.mp zh u0 hu0 (heq▸hur)
  have z8:ur=0:=by
    have : -ur=0:=heq▸z2;exact neg_eq_zero.mp this
  have h0':∑ a:Fin d0,c (Sum.inl a)•b0 a=0:=Subtype.ext (by simpa[u0] using z2)
  have hr':∑ b:Fin dr,c (Sum.inr b)•br b=0:=Subtype.ext (by simpa[ur] using z8)
  intro s
  cases s with
  | inl a=>exact Fintype.linearIndependent_iff.mp b0.linearIndependent _ h0' a
  | inr b=>exact Fintype.linearIndependent_iff.mp br.linearIndependent _ hr' b
 have z4:∀ s,w s∈W hZ:=by
  rintro(a | b)
  · exact hmono.monotone (by simp[i0,hZ]) (b0 a).2
  · rcases(br b).2 with ⟨y,_,hy⟩
    change(br b).1∈W hZ;rw[←hy];exact y.2
 have z3:∀ s t,signatureForm p q (w s) (w t)=0 :=fun s t=>hiso hZ (w s) (z4 s) (w t) (z4 t)
 let eqv:Fin (d0+dr) ≃ Fin d0⊕Fin dr:=finSumFinEquiv.symm
 obtain⟨w'0,hdual0,hiso'0⟩:=edi p q (w∘eqv) (zc.comp eqv eqv.injective) (fun a b=>z3 _ _)
 let w':Fin d0⊕Fin dr→Fin p⊕Fin q→ℝ:=w'0∘eqv.symm
 have zj:∀ s t,signatureForm p q (w' s) (w t)=if s=t then 1 else 0:=by
  intro s t;simpa[w',eqv.symm.apply_eq_iff_eq] using hdual0 (eqv.symm s) (eqv.symm t)
 have hiso':∀ s t,signatureForm p q (w' s) (w' t)=0 :=fun s t=>hiso'0 (eqv.symm s) (eqv.symm t)
 let u:Fin d0→Fin p⊕Fin q→ℝ:=fun a=>w (Sum.inl a)
 let u':Fin d0→Fin p⊕Fin q→ℝ:=fun a=>w' (Sum.inl a)
 have huu:∀ a b,signatureForm p q (u a) (u b)=0:=fun a b=>z3 _ _
 have hu'u':∀ a b,signatureForm p q (u' a) (u' b)=0:=fun a b=>hiso' _ _
 have z6:∀ a b,signatureForm p q (u' a) (u b)=if a=b then 1 else 0:=by
  intro a b;simpa[u,u'] using zj (Sum.inl a) (Sum.inl b)
 have huu':∀ a b,signatureForm p q (u a) (u' b)=if a=b then 1 else 0:=by
  intro a b;rw[sc,z6];simp[eq_comm]
 let hA:(W i0 ≃ₗ[ℝ] W i0)→((Fin p⊕Fin q→ℝ) →ₗ[ℝ] (Fin p⊕Fin q→ℝ)):=fun E =>
  let ME:=E.toLinearMap.toMatrix b0 b0;let MEs:=E.symm.toLinearMap.toMatrix b0 b0
  { toFun:=fun x =>(x - ∑ a,signatureForm p q x (u' a)•u a - ∑ a,signatureForm p q x (u a)•u' a) +
        (∑ a,(∑ b,ME a b*signatureForm p q x (u' b))•u a) +
        (∑ a,(∑ b,MEs b a*signatureForm p q x (u b))•u' a)
    map_add':=fun x y=>by
      simp only[se,add_smul,sum_add_distrib,mul_add];abel
    map_smul':=fun c x=>by
      simp only[ss,RingHom.id_apply,smul_sub,smul_add,
        Finset.smul_sum,smul_smul,mul_left_comm _ c,←mul_sum] }
 have hV:∀ x a,signatureForm p q
      (x - ∑ c,signatureForm p q x (u' c)•u c - ∑ c,signatureForm p q x (u c)•u' c)
      (u a)=0 ∧
    signatureForm p q (x - ∑ c,signatureForm p q x (u' c)•u c - ∑ c,signatureForm p q x (u c)•u' c)
      (u' a)=0:=by
  intro x a
  constructor
  · change si p q _ (u a)=0
    simp[map_sub,map_sum,map_smul,si,huu,z6]
  · change si p q _ (u' a)=0
    simp[map_sub,map_sum,map_smul,si,huu',hu'u']
 have zf:∀(E:W i0 ≃ₗ[ℝ] W i0) (x a),signatureForm p q (hA E x) (u a) =
      ∑ b,E.symm.toLinearMap.toMatrix b0 b0 b a*signatureForm p q x (u b):=by
  intro E x a;have hp:=(hV x a).1;change si p q (hA E x) (u a)=_
  simp only[hA,LinearMap.coe_mk,AddHom.coe_mk,map_add,LinearMap.add_apply]
  have h1:(si p q _) (u a)=0:=hp;rw[h1,zero_add];simp[map_sum,map_smul,si,huu,z6]
 have hOp_u':∀(E:W i0 ≃ₗ[ℝ] W i0) (x a),signatureForm p q (hA E x) (u' a) =
      ∑ b,E.toLinearMap.toMatrix b0 b0 a b*signatureForm p q x (u' b):=by
  intro E x a;have hp:=(hV x a).2;change si p q (hA E x) (u' a)=_
  simp only[hA,LinearMap.coe_mk,AddHom.coe_mk,map_add,LinearMap.add_apply]
  have h1:(si p q _) (u' a)=0:=hp;rw[h1,zero_add];simp[map_sum,map_smul,si,huu',hu'u']
 have z0:∀(E:W i0 ≃ₗ[ℝ] W i0) (x),hA E x - ∑ a,signatureForm p q (hA E x) (u' a)•u a -
        ∑ a,signatureForm p q (hA E x) (u a)•u' a =
      x - ∑ a,signatureForm p q x (u' a)•u a - ∑ a,signatureForm p q x (u a)•u' a:=by
  intro E x;simp only[zf,hOp_u'];simp only[hA,LinearMap.coe_mk,AddHom.coe_mk];abel
 have hE:∀ E:W i0 ≃ₗ[ℝ] W i0,
    E.toLinearMap.toMatrix b0 b0*E.symm.toLinearMap.toMatrix b0 b0=1:=by
  intro E;rw[←LinearMap.toMatrix_comp]
  have:E.toLinearMap.comp E.symm.toLinearMap=LinearMap.id :=LinearMap.ext E.apply_symm_apply
  rw[this,LinearMap.toMatrix_id]
 have z1:∀ E:W i0 ≃ₗ[ℝ] W i0,(hA E).comp (hA E.symm)=LinearMap.id:=by
  intro E
  refine LinearMap.ext fun x => ?_
  have hEs:E.symm.symm=E:=rfl;have h1:=z0 E (hA E.symm x);have h2:=z0 E.symm x;have za:=hE E
  have z9:=hE E.symm
  have hsum1:∑ a,(∑ b,E.toLinearMap.toMatrix b0 b0 a b *
      signatureForm p q (hA E.symm x) (u' b))•u a =
      ∑ a,signatureForm p q x (u' a)•u a:=by
    refine sum_congr rfl fun a _=>congrArg (· • u a) ?_
    have hs1:∑ b,E.toLinearMap.toMatrix b0 b0 a b *signatureForm p q (hA E.symm x) (u' b) =
        ∑ c,(∑ b,E.toLinearMap.toMatrix b0 b0 a b *
          E.symm.toLinearMap.toMatrix b0 b0 b c)*signatureForm p q x (u' c):=by
      have h0:∑ b,E.toLinearMap.toMatrix b0 b0 a b *signatureForm p q (hA E.symm x) (u' b) =
          ∑ b,E.toLinearMap.toMatrix b0 b0 a b *
           ∑ c,E.symm.toLinearMap.toMatrix b0 b0 b c*signatureForm p q x (u' c) :=
        sum_congr rfl fun b _=>congrArg _ (hOp_u' E.symm x b)
      rw[h0];simp_rw[mul_sum];rw[sum_comm]
      refine sum_congr rfl fun c _=>?_
      rw[sum_mul];exact sum_congr rfl fun b _=>by ring
    have hs2:∑ c,(∑ b,E.toLinearMap.toMatrix b0 b0 a b *
          E.symm.toLinearMap.toMatrix b0 b0 b c)*signatureForm p q x (u' c) =
        ∑ c,(if a=c then(1:ℝ) else 0)*signatureForm p q x (u' c) :=
      sum_congr rfl fun c _=>congrArg (· * _) ((congrFun (congrFun za a) c).trans Matrix.one_apply)
    rw[hs1,hs2];simp
  have zm:∑ a,(∑ b,E.symm.toLinearMap.toMatrix b0 b0 b a *
      signatureForm p q (hA E.symm x) (u b))•u' a =
      ∑ a,signatureForm p q x (u a)•u' a:=by
    refine sum_congr rfl fun a _=>congrArg (· • u' a) ?_
    have hstep1:∑ b,E.symm.toLinearMap.toMatrix b0 b0 b a *signatureForm p q (hA E.symm x) (u b) =
        ∑ b,E.symm.toLinearMap.toMatrix b0 b0 b a *
          ∑ c,E.toLinearMap.toMatrix b0 b0 c b*signatureForm p q x (u c) :=
      sum_congr rfl fun b _=>congrArg _ (zf E.symm x b)
    rw[hstep1]
    calc ∑ b,E.symm.toLinearMap.toMatrix b0 b0 b a *
          ∑ c,E.toLinearMap.toMatrix b0 b0 c b*signatureForm p q x (u c)
        = ∑ c,(∑ b,E.toLinearMap.toMatrix b0 b0 c b *
           E.symm.toLinearMap.toMatrix b0 b0 b a)*signatureForm p q x (u c):=by
          simp_rw[mul_sum];rw[sum_comm]
          refine sum_congr rfl fun c _=>?_
          exact(sum_congr rfl fun b _=>by ring).trans (sum_mul _ _ _).symm
      _ = ∑ c,(if c=a then(1:ℝ) else 0)*signatureForm p q x (u c) :=
          sum_congr rfl fun c _=>congrArg (· * _)
           ((congrFun (congrFun za c) a).trans Matrix.one_apply)
      _ = signatureForm p q x (u a):=by simp
  change hA E (hA E.symm x)=x
  have zo:hA E (hA E.symm x) =(hA E.symm x - ∑ a,signatureForm p q (hA E.symm x) (u' a)•u a -
        ∑ a,signatureForm p q (hA E.symm x) (u a)•u' a) +
      (∑ a,(∑ b,E.toLinearMap.toMatrix b0 b0 a b *signatureForm p q (hA E.symm x) (u' b))•u a) +
      (∑ a,(∑ b,E.symm.toLinearMap.toMatrix b0 b0 b a *
        signatureForm p q (hA E.symm x) (u b))•u' a):=rfl
  rw[zo,h2,hsum1,zm];abel
 have zb:∀ x y,signatureForm p q (hA A x) (hA A y)=signatureForm p q x y:=by
  intro x y;let px:=x - ∑ a,signatureForm p q x (u' a)•u a - ∑ a,signatureForm p q x (u a)•u' a
  let py:=y - ∑ a,signatureForm p q y (u' a)•u a - ∑ a,signatureForm p q y (u a)•u' a
  have z5:∀(z pz:Fin p⊕Fin q→ℝ) (α β : Fin d0→ℝ),
      (∀ a,signatureForm p q pz (u a)=0∧signatureForm p q pz (u' a)=0) →
      z=pz+∑ a,α a•u a+∑ a,β a•u' a →
      ∀(z' pz':Fin p⊕Fin q→ℝ) (α' β':Fin d0→ℝ),
      (∀ a,signatureForm p q pz' (u a)=0∧signatureForm p q pz' (u' a)=0) →
      z'=pz'+∑ a,α' a•u a+∑ a,β' a•u' a →
      signatureForm p q z z'=signatureForm p q pz pz' +
        ∑ a,(α a * β' a + β a * α' a):=by
    intro z pz α β hpz hz z' pz' α' β' hpz' hz';subst hz hz'
    have ze:∀ a,signatureForm p q (u a) pz'=0∧signatureForm p q (u' a) pz'=0 :=
      fun a=>⟨(sc p q _ _).trans (hpz' a).1,(sc p q _ _).trans (hpz' a).2⟩
    change si p q _ _=_
    simp only[map_add,map_sum,map_smul,LinearMap.add_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul]
    simp only[si,LinearMap.coe_mk,AddHom.coe_mk,
      (hpz _).1,(hpz _).2,(ze _).1,(ze _).2,huu,hu'u',huu',z6,
      mul_zero,sum_const_zero,add_zero,zero_add,mul_ite,mul_one,
      sum_ite_eq',mem_univ,ite_true]
    rw[add_assoc,←sum_add_distrib]
    congr 1;refine sum_congr rfl fun a _=>by ring
  rw[z5 (hA A x) px _ _ (hV x) rfl (hA A y) py _ _ (hV y) rfl,
    z5 x px _ _ (hV x) (by dsimp only[px];abel) y py _ _ (hV y) (by dsimp only[py];abel)]
  congr 1
  have za:=hE A;have z9:=hE A.symm
  have ht1:∑ a,(∑ b,A.toLinearMap.toMatrix b0 b0 a b*signatureForm p q x (u' b)) *
      (∑ c,A.symm.toLinearMap.toMatrix b0 b0 c a*signatureForm p q y (u c)) =
      ∑ a,signatureForm p q x (u' a)*signatureForm p q y (u a):=by
    calc _=∑ b,∑ c,(∑ a,A.symm.toLinearMap.toMatrix b0 b0 c a *
           A.toLinearMap.toMatrix b0 b0 a b) *
           (signatureForm p q x (u' b)*signatureForm p q y (u c)):=by
          simp_rw[sum_mul,mul_sum];rw[sum_comm]
          refine sum_congr rfl fun b _=>?_
          rw[sum_comm]
          refine sum_congr rfl fun c _=>?_
          exact sum_congr rfl fun a _=>by ring
      _ = ∑ b,∑ c,(if c=b then(1:ℝ) else 0) *
           (signatureForm p q x (u' b)*signatureForm p q y (u c)) :=
          sum_congr rfl fun b _=>sum_congr rfl fun c _=>congrArg (· * _)
           ((congrFun (congrFun z9 c) b).trans Matrix.one_apply)
      _ = _:=by simp
  have ht2:∑ a,(∑ b,A.symm.toLinearMap.toMatrix b0 b0 b a*signatureForm p q x (u b)) *
      (∑ c,A.toLinearMap.toMatrix b0 b0 a c*signatureForm p q y (u' c)) =
      ∑ a,signatureForm p q x (u a)*signatureForm p q y (u' a):=by
    calc _=∑ b,∑ c,(∑ a,A.symm.toLinearMap.toMatrix b0 b0 b a *
           A.toLinearMap.toMatrix b0 b0 a c) *
           (signatureForm p q x (u b)*signatureForm p q y (u' c)):=by
          simp_rw[sum_mul,mul_sum];rw[sum_comm]
          refine sum_congr rfl fun b _=>?_
          rw[sum_comm]
          refine sum_congr rfl fun c _=>?_
          exact sum_congr rfl fun a _=>by ring
      _ = ∑ b,∑ c,(if b=c then(1:ℝ) else 0) *
           (signatureForm p q x (u b)*signatureForm p q y (u' c)) :=
          sum_congr rfl fun b _=>sum_congr rfl fun c _=>congrArg (· * _)
           ((congrFun (congrFun z9 b) c).trans Matrix.one_apply)
      _ = _:=by simp
  simp_rw[sum_add_distrib,ht1,ht2]
 have zd:LinearMap.det (hA A)=1:=by
  let Vp:Submodule ℝ (Fin p⊕Fin q→ℝ) :=
    { carrier:={z | ∀ a,signatureForm p q z (u a)=0∧signatureForm p q z (u' a)=0}
      zero_mem':=fun a=>by
        simp[show signatureForm p q 0=0 from funext fun y=>by
          simpa using ss p q 0 0 y]
      add_mem':=fun {x y} hx hy a =>⟨by rw[se,(hx a).1,(hy a).1,add_zero],
         by rw[se,(hx a).2,(hy a).2,add_zero]⟩
      smul_mem':=fun c {x} hx a =>⟨by rw[ss,(hx a).1,mul_zero],
         by rw[ss,(hx a).2,mul_zero]⟩ }
  let dp:=Module.finrank ℝ Vp;let bp:Module.Basis (Fin dp) ℝ Vp:=Module.finBasis ℝ Vp
  let z7:(Fin d0⊕Fin d0)⊕Fin dp→Fin p⊕Fin q→ℝ :=elim (elim u u') (fun c=>(bp c).1)
  have zn:LinearIndependent ℝ z7:=by
    rw[Fintype.linearIndependent_iff];intro c hc
    simp only[Fintype.sum_sum_type,z7,elim_inl,elim_inr] at hc
    have hc1:∀ a,c (Sum.inl (Sum.inl a))=0:=by
      intro a
      have:=congrArg (fun z=>signatureForm p q z (u' a)) hc
      rw[show signatureForm p q 0 (u' a)=0 by simp[signatureForm]] at this
      change si p q _ (u' a)=0 at this
      simpa[map_add,map_sum,map_smul,si,huu',hu'u',((bp _).2 a).2] using this
    have hc2:∀ a,c (Sum.inl (Sum.inr a))=0:=by
      intro a
      have:=congrArg (fun z=>signatureForm p q z (u a)) hc
      rw[show signatureForm p q 0 (u a)=0 by simp[signatureForm]] at this
      change si p q _ (u a)=0 at this
      simpa[map_add,map_sum,map_smul,si,huu,z6,((bp _).2 a).1] using this
    simp only[hc1,hc2,zero_smul,sum_const_zero,add_zero,zero_add] at hc
    have hcp:∑ i,c (Sum.inr i)•bp i=0:=Subtype.ext (by simpa using hc)
    rintro((a | a) | i)
    · exact hc1 a
    · exact hc2 a
    · exact Fintype.linearIndependent_iff.mp bp.linearIndependent _ hcp i
  have zq:⊤≤Submodule.span ℝ (Set.range z7):=by
    intro x _
    let px:Vp :=⟨x - ∑ a,signatureForm p q x (u' a)•u a - ∑ a,signatureForm p q x (u a)•u' a,hV x⟩
    have hx:x=(px:Fin p⊕Fin q→ℝ)+∑ a,signatureForm p q x (u' a)•u a +
        ∑ a,signatureForm p q x (u a)•u' a:=by dsimp only[px];abel
    have hpx:(px:Fin p⊕Fin q→ℝ)=∑ i,bp.repr px i•(bp i).1:=by
      have hsr:=congrArg Subtype.val (bp.sum_repr px).symm
      rw[AddSubmonoidClass.coe_finsetSum] at hsr;exact hsr
    rw[hx,hpx]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.sum_mem _ fun i _ =>Submodule.smul_mem _ _ (subset_span ⟨Sum.inr i,rfl⟩)
    · exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (subset_span ⟨Sum.inl (Sum.inl a),rfl⟩)
    · exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (subset_span ⟨Sum.inl (Sum.inr a),rfl⟩)
  let hT:=Module.Basis.mk zn zq;rw[←LinearMap.det_toMatrix hT];let MA:=A.toLinearMap.toMatrix b0 b0
  let MAs:=A.symm.toLinearMap.toMatrix b0 b0
  have hmat:(hA A).toMatrix hT hT =
      Matrix.fromBlocks (Matrix.fromBlocks MA 0 0 MAs.transpose) 0 0 1:=by
    apply Matrix.ext
    intro r s
    have hcol:∀ t,(hA A) (hT t) =
        ∑ r',(Matrix.fromBlocks (Matrix.fromBlocks MA 0 0 MAs.transpose) 0 0
          (1:Matrix (Fin dp) (Fin dp) ℝ)) r' t•hT r':=by
      rintro((a | a) | i)
      · simp only[hT,Module.Basis.mk_apply,z7,elim_inl,elim_inr,
          Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply,zero_smul,sum_const_zero,add_zero]
        simp[hA,huu',huu,MA]
      · simp only[hT,Module.Basis.mk_apply,z7,elim_inl,elim_inr,
          Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,zero_smul,
          sum_const_zero,add_zero,zero_add,Matrix.transpose_apply]
        simp[hA,hu'u',z6,MAs]
      · simp only[hT,Module.Basis.mk_apply,z7,elim_inl,elim_inr,
          Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply,zero_smul,sum_const_zero,zero_add,Matrix.one_apply,
          ite_smul,one_smul,sum_ite_eq',mem_univ,ite_true]
        simp[hA,((bp i).2 _).1,((bp i).2 _).2]
    have hrepr:=congrArg (fun z=>hT.repr z r) (hcol s)
    rw[map_sum] at hrepr
    simp only[map_smul,Module.Basis.repr_self,Finsupp.smul_single,smul_eq_mul,mul_one,
      Finsupp.finsetSum_apply,Finsupp.single_apply,sum_ite_eq',mem_univ,
      ite_true] at hrepr
    exact(LinearMap.toMatrix_apply hT hT (hA A) r s).trans hrepr
  rw[hmat,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fromBlocks_zero₁₂,det_one,
    mul_one,det_transpose,←det_mul,hE A,det_one]
 let hI:=Pi.basisFun ℝ (Fin p⊕Fin q);let M:=(hA A).toMatrix hI hI;let N:=(hA A.symm).toMatrix hI hI
 have hMN:M*N=1:=by
  rw[←LinearMap.toMatrix_comp,z1 A,LinearMap.toMatrix_id]
 have hNM:N*M=1:=by
  change(hA A.symm).toMatrix hI hI*(hA A.symm.symm).toMatrix hI hI=1
  rw[←LinearMap.toMatrix_comp,z1 A.symm,LinearMap.toMatrix_id]
 have hW:∀ x,M.mulVec x=hA A x:=fun x=>by
  have hr:=LinearMap.toMatrix_mulVec_repr hI hI (hA A) x
  change M.mulVec (hI.repr x)=hI.repr (hA A x) at hr;exact hr
 have zi:M.det=1:=by rw[LinearMap.det_toMatrix,zd]
 let g:SOpq p q :=m0 M N hMN hNM (fun x y=>by simp only[hW];exact zb x y) zi
 have zg:∀ x:W i0,hA A x.1=(A x).1:=by
  intro x
  have hx:x.1=∑ b,b0.repr x b•u b:=by
    have hsr:=congrArg Subtype.val (b0.sum_repr x).symm;rw[AddSubmonoidClass.coe_finsetSum] at hsr
    exact hsr
  have hxu:∀ a,signatureForm p q x.1 (u a)=0:=fun a=>hiso i0 x.1 x.2 (b0 a).1 (b0 a).2
  have hxu':∀ b,signatureForm p q x.1 (u' b)=b0.repr x b:=by
    intro b
    conv_lhs=>rw[hx]
    change si p q _ (u' b)=_;simp[map_sum,map_smul,si,huu']
  have hAx:(A x).1=∑ a,(∑ b,A.toLinearMap.toMatrix b0 b0 a b*b0.repr x b)•u a:=by
    have h1:=congrArg Subtype.val (b0.sum_repr (A x)).symm
    rw[AddSubmonoidClass.coe_finsetSum] at h1
    have h2:∀ a,b0.repr (A x) a=∑ b,A.toLinearMap.toMatrix b0 b0 a b*b0.repr x b:=by
      intro a
      have:=congrFun (LinearMap.toMatrix_mulVec_repr b0 b0 A.toLinearMap x) a
      simpa[mulVec,dotProduct] using this.symm
    exact h1.trans (sum_congr rfl fun a _=>by rw[←h2 a];rfl)
  simp only[hA,LinearMap.coe_mk,AddHom.coe_mk,hxu,hxu',zero_smul,mul_zero,
    sum_const_zero,sub_zero,add_zero,hAx]
  rw[←hx,sub_self,zero_add]
 refine⟨g,fun j x hx => ?_,fun x=>(hW x.1).trans (zg x)⟩
 change M.mulVec x∈W j;rw[hW];have zk:x∈W hZ:=hmono.monotone (Nat.le_sub_one_of_lt j.2) hx
 have hxu:∀ a,signatureForm p q x (u a)=0 :=fun a=>hiso hZ x zk (u a) (z4 (Sum.inl a))
 let x0:W i0:=⟨∑ a,signatureForm p q x (u' a)•u a,
  Submodule.sum_mem _ fun a _=>(W i0).smul_mem _ (b0 a).2⟩
 have zp:(∑ a,(∑ b,A.toLinearMap.toMatrix b0 b0 a b*signatureForm p q x (u' b))•u a) ∈
    W i0:=Submodule.sum_mem _ fun a _=>(W i0).smul_mem _ (b0 a).2
 have zl:W i0≤W j:=hmono.monotone (show i0≤j from Nat.zero_le j.1)
 have heq:hA A x=x-x0.1 +
    ∑ a,(∑ b,A.toLinearMap.toMatrix b0 b0 a b*signatureForm p q x (u' b))•u a:=by
  simp[hA,hxu,x0]
 rw[heq];exact(W j).add_mem ((W j).sub_mem hx (zl x0.2)) (zl zp)
private lemma parabolic_fixed_null_pair {p q:ℕ} {P U:Subgroup (SOpq p q)}
  (hP:IPS p q P) (hPne:P≠⊤) (hU:IUR p q P U) :
  1≤p∧1≤q∧3≤p+q ∧∃(u₀:Sph p) (v0:Sph q),
      ∀ u∈U,u⁻¹.1.1.mulVec (elim u₀.1 v0.1)=elim u₀.1 v0.1:=by
 have hP':=hP
 rcases hP with ⟨k,W,⟨hne,hiso,hmono⟩,hmem⟩
 have hk:0<k:=by
  by_contra hk0
  have:k=0:=by omega
  subst this
  apply hPne
  rw[eq_top_iff];intro g _
  exact(hmem g).2 fun i=>Fin.elim0 i
 let i0:Fin k:=⟨0,hk⟩
 obtain⟨z0,hz0W,hz0ne⟩:∃ z0∈W i0,z0≠0:=by
  by_contra hall;apply hne i0;rw[eq_bot_iff];intro z hz;by_contra hnz
  exact hall ⟨z,hz,hnz⟩
 have hI:(∑ i:Fin p,z0 (Sum.inl i)^2)=∑ j:Fin q,z0 (Sum.inr j)^2:=by
  have:=hiso i0 z0 hz0W z0 hz0W
  simp only[signatureForm,←sq,sub_eq_zero] at this;exact this
 have hA:0<∑ i:Fin p,z0 (Sum.inl i)^2:=by
  by_contra hle
  have h0L:∑ i:Fin p,z0 (Sum.inl i)^2=0 :=
    le_antisymm (not_lt.mp hle) (sum_nonneg fun i _=>sq_nonneg _)
  have h0R:∑ j:Fin q,z0 (Sum.inr j)^2=0:=hI▸h0L
  have hi:∀ i:Fin p,z0 (Sum.inl i)=0:=fun i =>
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _=>sq_nonneg _).mp h0L i
      (mem_univ i))
  have hj:∀ j:Fin q,z0 (Sum.inr j)=0:=fun j =>
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _=>sq_nonneg _).mp h0R j
      (mem_univ j))
  exact hz0ne (funext fun s=>by cases s with | inl i=>exact hi i | inr j=>exact hj j)
 have hp:1≤p:=by
  by_contra hp0
  have:p=0:=by omega
  subst this;simp at hA
 have hq:1≤q:=by
  by_contra hq0
  have:q=0:=by omega
  subst this;rw[hI] at hA;simp at hA
 have hpq:3≤p+q:=by
  by_contra hlt
  have hp1:p=1:=by omega
  have hq1:q=1:=by omega
  subst hp1 hq1;exact hPne (s6 hP')
 rcases hU with ⟨hUP,hUunip,hUnorm,_⟩
 let hE:∀ g:SOpq p q,g∈P→(W i0 ≃ₗ[ℝ] W i0):=fun g hg =>
  have z3:∀ x:W i0,g.1.1.mulVec x.1∈W i0:=fun x=>(hmem g).1 hg i0 x.1 x.2
  have z2:∀ x:W i0,g⁻¹.1.1.mulVec x.1∈W i0 :=fun x=>(hmem g⁻¹).1 (P.inv_mem hg) i0 x.1 x.2
  { toFun:=fun x=>⟨g.1.1.mulVec x.1,z3 x⟩
    map_add':=fun x y=>Subtype.ext (mulVec_add g.1.1 x.1 y.1)
    map_smul':=fun c x=>Subtype.ext (mulVec_smul g.1.1 c x.1)
    invFun:=fun x=>⟨g⁻¹.1.1.mulVec x.1,z2 x⟩
    left_inv:=fun x=>Subtype.ext (by
      dsimp only
      rw[mulVec_mulVec,show g⁻¹.1.1*g.1.1=1 from congrArg Units.val (inv_mul_cancel g.1),
        one_mulVec])
    right_inv:=fun x=>Subtype.ext (by
      dsimp only
      rw[mulVec_mulVec,show g.1.1*g⁻¹.1.1=1 from congrArg Units.val (mul_inv_cancel g.1),
        one_mulVec]) }
 let HU:Set (W i0 ≃ₗ[ℝ] W i0):={f | ∃(u:SOpq p q) (hu:u∈U),f=hE u (hUP hu)}
 have hZ:∀ f∈HU,∀ f'∈HU,f.trans f'∈HU:=by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨u',hu',rfl⟩
  refine⟨u'*u,U.mul_mem hu' hu,?_⟩
  ext x;simp[hE,mulVec_mulVec]
 have hV:∀ S:W i0 ≃ₗ[ℝ] W i0,∀ f∈HU,(S.symm.trans f).trans S∈HU:=by
  rintro S _ ⟨u,hu,rfl⟩;obtain⟨g,hgflag,hgW0⟩:=e5 p q W hiso hmono hk S
  have hgP:g∈P:=(hmem g).2 hgflag
  refine⟨g*u*g⁻¹,hUnorm g hgP u hu,?_⟩
  have hgS:hE g hgP=S:=LinearEquiv.ext fun x=>Subtype.ext (hgW0 x)
  have z1:hE g⁻¹ (P.inv_mem hgP)=S.symm:=LinearEquiv.ext fun x=>by
    apply S.injective
    rw[S.apply_symm_apply,←hgS]
    exact Subtype.ext (by
      change g.1.1.mulVec (g⁻¹.1.1.mulVec x.1)=x.1
      rw[mulVec_mulVec,show g.1.1*g⁻¹.1.1=1 from congrArg Units.val (mul_inv_cancel g.1),
        one_mulVec])
  refine LinearEquiv.ext fun x => ?_
  have:(hE (g*u*g⁻¹) (hUP (hUnorm g hgP u hu))) x =
      hE g hgP (hE u (hUP hu) (hE g⁻¹ (P.inv_mem hgP) x)) :=
    Subtype.ext (by
      change(g.1.1*u.1.1*g⁻¹.1.1).mulVec x.1 =g.1.1.mulVec (u.1.1.mulVec (g⁻¹.1.1.mulVec x.1))
      simp[mulVec_mulVec,Matrix.mul_assoc])
  rw[this,z1,hgS];rfl
 have hT:∀ f∈HU,∃ m:ℕ,(f.toLinearMap-LinearMap.id)^m=0:=by
  rintro _ ⟨u,hu,rfl⟩;obtain⟨m,hm⟩:=hUunip u hu
  refine⟨m,LinearMap.ext fun x=>Subtype.ext ?_⟩
  let Nu:Module.End ℝ (W i0):=(hE u (hUP hu)).toLinearMap-LinearMap.id
  have hpow:∀ r:ℕ,∀ y:W i0,((Nu^r) y).1=((u.1.1-1)^r).mulVec y.1:=by
    intro r
    induction r with
    | zero=>intro y;simp
    | succ r ih =>
      intro y;rw[pow_succ',Module.End.mul_apply];change u.1.1.mulVec ((Nu^r) y).1-((Nu^r) y).1=_
      calc u.1.1.mulVec ((Nu^r) y).1-((Nu^r) y).1
          = u.1.1.mulVec (((u.1.1-1)^r).mulVec y.1) -
             (1:Matrix _ _ ℝ).mulVec (((u.1.1-1)^r).mulVec y.1):=by
            rw[ih y,one_mulVec]
        _ = ((u.1.1-1)^(r+1)).mulVec y.1:=by
            rw[←sub_mulVec,mulVec_mulVec,←pow_succ']
  rw[hpow m x,hm,zero_mulVec];rfl
 have hfix:∀ u∈U,u.1.1.mulVec z0=z0:=by
  intro u hu;have hid:=nu hZ hV hT ⟨u,hu,rfl⟩
  exact congrArg Subtype.val (LinearEquiv.congr_fun hid ⟨z0,hz0W⟩)
 let r0:ℝ:=sqrt (∑ i:Fin p,z0 (Sum.inl i)^2);have hr0:0<r0:=sqrt_pos.mpr hA
 have hW:r0^2=∑ i:Fin p,z0 (Sum.inl i)^2:=sq_sqrt hA.le
 let u₀:Sph p:=⟨fun i=>r0⁻¹ * z0 (Sum.inl i),by
  rw[show(∑ i:Fin p,(r0⁻¹ * z0 (Sum.inl i))^2) =
    (r0^2)⁻¹ * ∑ i:Fin p,z0 (Sum.inl i)^2 by
      simp_rw[mul_pow,inv_pow,←mul_sum],hW,inv_mul_cancel₀ hA.ne']⟩
 let v0:Sph q:=⟨fun j=>r0⁻¹ * z0 (Sum.inr j),by
  rw[show(∑ j:Fin q,(r0⁻¹ * z0 (Sum.inr j))^2) =
    (r0^2)⁻¹ * ∑ j:Fin q,z0 (Sum.inr j)^2 by
      simp_rw[mul_pow,inv_pow,←mul_sum],hW,hI,
    inv_mul_cancel₀ (hI▸hA).ne']⟩
 have hsum_eq:elim u₀.1 v0.1=r0⁻¹ • z0:=by
  funext s;cases s <;> rfl
 refine⟨hp,hq,hpq,u₀,v0,fun u hu => ?_⟩
 rw[hsum_eq,mulVec_smul,hfix u⁻¹ (U.inv_mem hu)]
private lemma s3 {p q:ℕ} {X:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ}(hX:X∈sopq p q) : X.trace=0:=by
 have hA:∀ s:Fin p⊕Fin q,X s s=0:=by
  intro s;have hs:=congrFun (congrFun hX s) s
  cases s <;> simp[signatureMatrix] at hs <;> linarith
 simp[Matrix.trace,Matrix.diag,hA]
private instance instMatNormedRing {n:Type}[Fintype n][DecidableEq n] :
 NormedRing (Matrix n n ℝ):=Matrix.linftyOpNormedRing
private instance instMatNormedAlgebra {n:Type}[Fintype n][DecidableEq n] :
 NormedAlgebra ℝ (Matrix n n ℝ):=Matrix.linftyOpNormedAlgebra
private lemma hes {n:Type}[Fintype n][DecidableEq n] (X:Matrix n n ℝ) (i j:n) :
  HasDerivAt (fun h:ℝ=>NormedSpace.exp (h•X) i j) (X i j) 0:=by
 have hf:=hasFDerivAt_exp_zero (𝔸 := Matrix n n ℝ) (𝕂 := ℝ)
 let hA:ℝ →L[ℝ] Matrix n n ℝ:=(ContinuousLinearMap.id ℝ ℝ).smulRight X
 have hE:HasFDerivAt hA hA 0:=hA.hasFDerivAt;have hT:hA 0=0:=map_zero hA
 have hc:=HasFDerivAt.comp (0:ℝ) (hT.symm▸hf) hE
 let hI:Matrix n n ℝ →ₗ[ℝ] ℝ :=
  { toFun:=fun M=>M i j
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
 let proj:Matrix n n ℝ →L[ℝ] ℝ:=hI.toContinuousLinearMap
 have hp:=(proj.hasFDerivAt.comp (0:ℝ) hc).hasDerivAt
 have hval:(proj.comp ((1:Matrix n n ℝ →L[ℝ] Matrix n n ℝ).comp hA)) 1=X i j:=by
  change proj ((1:ℝ)•X)=X i j;rw[one_smul];rfl
 exact hval▸hp
private lemma he3 {n:Type}[Fintype n][DecidableEq n] (X:Matrix n n ℝ) (t:ℝ) (i j:n) :
  HasDerivAt (fun s:ℝ=>NormedSpace.exp (s•X) i j)
   ((NormedSpace.exp (t•X)*X) i j) t:=by
 have hsh:HasDerivAt (fun h:ℝ=>NormedSpace.exp ((t+h)•X) i j)
   ((NormedSpace.exp (t•X)*X) i j) 0:=by
  have heq:(fun h:ℝ=>NormedSpace.exp ((t+h)•X) i j) =
    fun h:ℝ=>∑ k:n,NormedSpace.exp (t•X) i k*NormedSpace.exp (h•X) k j:=by
   funext h
   rw[add_smul,Matrix.exp_add_of_commute _ _
    ((Commute.refl X).smul_left t |>.smul_right h),mul_apply]
  rw[heq]
  simpa[mul_apply] using HasDerivAt.fun_sum (u:=(Finset.univ:Finset n)) fun k _ =>
   (hes X k j).const_mul (NormedSpace.exp (t•X) i k)
 have hsub:HasDerivAt (fun s:ℝ=>s-t) 1 t:=by
  simpa using(hasDerivAt_id t).sub_const t
 have hsub0:(fun s:ℝ=>s-t) t=0:=sub_self t
 have hcomp:=HasDerivAt.comp t (hsub0▸hsh) hsub
 have hfn:((fun h:ℝ=>NormedSpace.exp ((t+h)•X) i j)∘fun s:ℝ=>s-t) =
   fun s:ℝ=>NormedSpace.exp (s•X) i j:=by funext s;simp
 rw[hfn] at hcomp;simpa using hcomp
private lemma da {n:Type}[Fintype n][DecidableEq n] (X:Matrix n n ℝ) (htr:X.trace=0) (t:ℝ) :
  (NormedSpace.exp (t•X)).det=1:=by
 have h0:HasDerivAt (fun h:ℝ=>(NormedSpace.exp (h•X)).det) X.trace 0:=by
  have hA:∀ i j:n,
    HasDerivAt (fun h:ℝ=>NormedSpace.exp (h•X) i j) (X i j) 0 :=
   hes X
  have hterm:∀ σ : Equiv.Perm n,
    HasDerivAt (fun h:ℝ=>((Equiv.Perm.sign σ : ℤ):ℝ) *∏ i:n,NormedSpace.exp (h•X) (σ i) i)
      (if σ = 1 then X.trace else 0) 0:=by
   intro σ
   have hprod:HasDerivAt (fun h:ℝ=>∏ i:n,NormedSpace.exp (h•X) (σ i) i)
      (∑ i:n,(∏ j∈Finset.univ.erase i,NormedSpace.exp ((0:ℝ)•X) (σ j) j) *
       X (σ i) i) 0:=by
    simpa[smul_eq_mul] using
      HasDerivAt.fun_finsetProd (u:=(Finset.univ:Finset n)) fun i _=>hA (σ i) i
   have hmul:=hprod.const_mul ((Equiv.Perm.sign σ : ℤ):ℝ)
   have hval:((Equiv.Perm.sign σ : ℤ):ℝ) *
      (∑ i:n,(∏ j∈Finset.univ.erase i,NormedSpace.exp ((0:ℝ)•X) (σ j) j) *
       X (σ i) i)=if σ = 1 then X.trace else 0:=by
    simp only[zero_smul,NormedSpace.exp_zero]
    by_cases hσ : σ = 1
    · subst hσ
      rw[if_pos rfl,Equiv.Perm.sign_one,Units.val_one,Int.cast_one,one_mul]
      refine sum_congr rfl fun i _=>?_
      have h1:∏ j∈Finset.univ.erase i,(1:Matrix n n ℝ) j j=1 :=
       Finset.prod_eq_one fun j _=>Matrix.one_apply_eq j
      change(∏ j∈Finset.univ.erase i,(1:Matrix n n ℝ) j j)*X i i=X i i;rw[h1,one_mul]
    · rw[if_neg hσ]
      have hex:∃ i0:n,σ i0≠i0:=by
       by_contra hall;apply hσ;ext i;by_contra hni;exact hall ⟨i,hni⟩
      rcases hex with ⟨i0,hi0⟩
      suffices ∑ i:n,(∏ j∈Finset.univ.erase i,(1:Matrix n n ℝ) (σ j) j) *
         X (σ i) i=0 by rw[this,mul_zero]
      refine sum_eq_zero fun i _=>?_
      have hzero:∏ j∈Finset.univ.erase i,(1:Matrix n n ℝ) (σ j) j=0:=by
       by_cases hi:i=i0
       · subst hi
         refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi0,mem_univ (σ i)⟩) ?_
         have : σ (σ i) ≠ σ i:=fun h=>hi0 (σ.injective h)
         exact Matrix.one_apply_ne this
       · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h=>hi h.symm,mem_univ i0⟩) ?_
         exact Matrix.one_apply_ne hi0
      rw[hzero,zero_mul]
   rwa[hval] at hmul
  have hsum:HasDerivAt (fun h:ℝ=>∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ):ℝ)*∏ i:n,NormedSpace.exp (h•X) (σ i) i)
    (∑ σ : Equiv.Perm n,if σ = 1 then X.trace else 0) 0 :=
   HasDerivAt.fun_sum fun σ _=>hterm σ
  have hfn:(fun h:ℝ=>∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ):ℝ)*∏ i:n,NormedSpace.exp (h•X) (σ i) i) =
    fun h:ℝ=>(NormedSpace.exp (h•X)).det:=by
   funext h;simp[Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  rw[hfn,sum_ite_eq',if_pos (mem_univ _)] at hsum;exact hsum
 rw[htr] at h0
 have hall:∀ s:ℝ,HasDerivAt (fun r:ℝ=>(NormedSpace.exp (r•X)).det) 0 s:=by
  intro s
  have hsh:HasDerivAt (fun h:ℝ=>(NormedSpace.exp ((s+h)•X)).det) 0 0:=by
   have heq:(fun h:ℝ=>(NormedSpace.exp ((s+h)•X)).det) =
      fun h:ℝ=>(NormedSpace.exp (s•X)).det*(NormedSpace.exp (h•X)).det:=by
    funext h
    rw[add_smul,Matrix.exp_add_of_commute _ _
      ((Commute.refl X).smul_left s |>.smul_right h),det_mul]
   rw[heq];simpa using h0.const_mul (NormedSpace.exp (s•X)).det
  have hsub:HasDerivAt (fun r:ℝ=>r-s) 1 s:=by
   simpa using(hasDerivAt_id s).sub_const s
  have hsub0:(fun r:ℝ=>r-s) s=0:=sub_self s
  have hcomp:=HasDerivAt.comp s (hsub0▸hsh) hsub
  have hfn:((fun h:ℝ=>(NormedSpace.exp ((s+h)•X)).det)∘fun r:ℝ=>r-s) =
    fun r:ℝ=>(NormedSpace.exp (r•X)).det:=by funext r;simp
  rw[hfn] at hcomp;simpa using hcomp
 have hc:=is_const_of_deriv_eq_zero (fun s=>(hall s).differentiableAt) (fun s=>(hall s).deriv) t 0
 simpa using hc
private def ex {p q:ℕ} (X:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ) (hX:X∈sopq p q) (t:ℝ):SOpq p q :=
 let M:=NormedSpace.exp (t•X);let N:=NormedSpace.exp ((-t)•X)
 have hcomm:Commute (t•X) ((-t)•X) :=(Commute.refl X).smul_left t |>.smul_right (-t)
 have hMN:M*N=1:=by
  dsimp only[M,N]
  rw[←Matrix.exp_add_of_commute _ _ hcomm,←add_smul,add_neg_cancel,zero_smul,NormedSpace.exp_zero]
 have hNM:N*M=1:=by
  dsimp only[M,N]
  rw[←Matrix.exp_add_of_commute _ _ hcomm.symm,←add_smul,neg_add_cancel,zero_smul,
    NormedSpace.exp_zero]
 have hform:∀ x y,signatureForm p q (M.mulVec x) (M.mulVec y)=signatureForm p q x y:=by
  rw[mb];let J:=signatureMatrix p q
  let uJ:(Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ)ˣ :=⟨J,J,sb p q,sb p q⟩
  have hXt:(t•X).transpose=uJ*((-t)•X)*uJ⁻¹ := by
    have h1:X.transpose*J = -(J*X):=eq_neg_of_add_eq_zero_left hX
    calc (t•X).transpose=t•(X.transpose*(J*J)):=by
          rw[sb,Matrix.mul_one,transpose_smul]
      _ = t•(-(J*X)*J):=by rw[←Matrix.mul_assoc,h1]
      _ = uJ*((-t)•X)*uJ⁻¹ := by
          simp[uJ,J,Matrix.mul_assoc]
  have hMt:M.transpose=J*N*J:=by
    dsimp only[M,N];rw[←Matrix.exp_transpose,hXt,Matrix.exp_units_conj]
    rfl
  calc M.transpose*J*M=J*N*(J*J)*M:=by
        simp only[hMt,J,Matrix.mul_assoc]
    _ = J*(N*M):=by
        rw[sb,Matrix.mul_one,Matrix.mul_assoc]
    _ = J:=by rw[hNM,Matrix.mul_one]
 have hdet:M.det=1:=da X (s3 hX) t
 m0 M N hMN hNM hform hdet
private lemma ei {p q:ℕ} {X:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ}(hX:X∈sopq p q) :
  IOP p q X (ex X hX) :=
 fun _=>rfl
private lemma i3 {p q:ℕ} {X:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ}(hX:X∈sopq p q)
  {γ : ℝ→SOpq p q} (hγ : IOP p q X γ) (t:ℝ) :
  γ t=ex X hX t:=by
 apply Subtype.ext
 apply Units.ext
 exact hγ t
private lemma eb {p q:ℕ} {X:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ}(hX:X∈sopq p q) : ex X hX 0=1:=by
 apply Subtype.ext;apply Units.ext
 change NormedSpace.exp ((0:ℝ)•X)=1;rw[zero_smul,NormedSpace.exp_zero]
private lemma et {p q:ℕ} {X:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ}(hX:X∈sopq p q) (s t:ℝ) :
  ex X hX (s+t)=ex X hX s*ex X hX t:=by
 apply Subtype.ext;apply Units.ext
 change NormedSpace.exp ((s+t)•X)=NormedSpace.exp (s•X)*NormedSpace.exp (t•X)
 have hcomm:Commute (s•X) (t•X) :=(Commute.refl X).smul_left s |>.smul_right t
 rw[add_smul,Matrix.exp_add_of_commute _ _ hcomm]
private lemma en0 {p q:ℕ} {X:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ}(hX:X∈sopq p q) (t:ℝ) :
  (ex X hX t)⁻¹ = ex X hX (-t):=by
 apply mul_left_cancel (a:=ex X hX t)
 rw[mul_inv_cancel,←et,add_neg_cancel,eb]
private lemma er {n:Type}[Fintype n][DecidableEq n] (X:Matrix n n ℝ) (B:ℝ→Matrix n n ℝ)
   (h0:B 0=1) (hd:∀(t:ℝ) (i j:n),HasDerivAt (fun r=>B r i j) ((X*B t) i j) t)
   (t:ℝ):NormedSpace.exp (t•X)=B t:=by
 let F:ℝ→Matrix n n ℝ:=fun s=>NormedSpace.exp ((-s)•X)*B s
 have hFd:∀(s:ℝ) (i j:n),HasDerivAt (fun r=>F r i j) 0 s:=by
   intro s i j
   have hstep:∀ k:n,HasDerivAt
       (fun r=>NormedSpace.exp ((-r)•X) i k*B r k j)
       ((-(NormedSpace.exp ((-s)•X)*X) i k)*B s k j +
        NormedSpace.exp ((-s)•X) i k*(X*B s) k j) s:=fun k=>by
     have ha:HasDerivAt (fun r=>NormedSpace.exp ((-r)•X) i k)
        (-(NormedSpace.exp ((-s)•X)*X) i k) s:=by
       simpa[neg_smul,smul_neg] using he3 (-X) s i k
     exact ha.mul (hd s k j)
   have hsum:=HasDerivAt.fun_sum (u:=(Finset.univ:Finset n)) fun k _=>hstep k
   have hcancel:(∑ k:n,((-(NormedSpace.exp ((-s)•X)*X) i k)*B s k j +
       NormedSpace.exp ((-s)•X) i k*(X*B s) k j))=0:=by
     rw[sum_add_distrib]
     have heq:(∑ k:n,(-(NormedSpace.exp ((-s)•X)*X) i k)*B s k j) =
        -((NormedSpace.exp ((-s)•X)*X)*B s) i j:=by
       simp[mul_apply]
     have hA:(∑ k:n,NormedSpace.exp ((-s)•X) i k*(X*B s) k j) =
        (NormedSpace.exp ((-s)•X)*(X*B s)) i j:=rfl
     rw[heq,hA,Matrix.mul_assoc,neg_add_cancel]
   rwa[hcancel] at hsum
 have hconst:F t=F 0:=Matrix.ext fun i j =>
   is_const_of_deriv_eq_zero (fun s=>(hFd s i j).differentiableAt) (fun s=>(hFd s i j).deriv) t 0
 have hF0:F 0=1:=by simp[F,h0]
 rw[hF0] at hconst;have hc:Commute (t•X) ((-t)•X) :=(Commute.refl X).smul_left t |>.smul_right (-t)
 calc NormedSpace.exp (t•X)=NormedSpace.exp (t•X)*F t:=by rw[hconst,Matrix.mul_one]
   _ = (NormedSpace.exp (t•X)*NormedSpace.exp ((-t)•X))*B t:=by
       simp[F,Matrix.mul_assoc]
   _ = B t:=by
       rw[←Matrix.exp_add_of_commute _ _ hc,←add_smul,add_neg_cancel,zero_smul,
        NormedSpace.exp_zero,Matrix.one_mul]
private def ro (p q:ℕ) (i₁ i₂:Fin p):Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ :=
 Matrix.single (Sum.inl i₁) (Sum.inl i₂) 1-Matrix.single (Sum.inl i₂) (Sum.inl i₁) 1
private def rc (p q:ℕ)(j1 j2:Fin q):Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ :=
 Matrix.single (Sum.inr j1) (Sum.inr j2) 1-Matrix.single (Sum.inr j2) (Sum.inr j1) 1
private def bg (p q:ℕ)(i:Fin p)(j:Fin q) : Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ :=
 Matrix.single (Sum.inl i) (Sum.inr j) 1+Matrix.single (Sum.inr j) (Sum.inl i) 1
private lemma rm (p q:ℕ) (i₁ i₂:Fin p):ro p q i₁ i₂∈sopq p q:=by
 ext r s
 rcases r with r | r <;> rcases s with s | s <;>
  simp[ro,signatureMatrix,Matrix.sub_mul,Matrix.mul_sub,Matrix.single_apply,and_comm]
private lemma ms (p q:ℕ) (X:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ) : X∈sopq p q↔∀ r s:Fin p⊕Fin q,
   X s r*elim (fun _:Fin p=>(1:ℝ)) (fun _:Fin q => -1) s +
    elim (fun _:Fin p=>(1:ℝ)) (fun _:Fin q => -1) r*X r s=0:=by
 change X.transpose*signatureMatrix p q+signatureMatrix p q*X=0↔_;rw[←Matrix.ext_iff]
 refine forall₂_congr fun r s => ?_
 simp only[signatureMatrix,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
  Matrix.transpose_apply,Matrix.zero_apply]
private lemma ra (p q:ℕ)(j1 j2:Fin q):rc p q j1 j2∈sopq p q:=by
 rw[ms]
 rintro(r | r) (s | s) <;> simp[rc,Matrix.single_apply,and_comm]
private lemma bm (p q:ℕ)(i:Fin p)(j:Fin q) : bg p q i j∈sopq p q:=by
 rw[ms]
 rintro(r | r) (s | s) <;> simp[bg,Matrix.single_apply]
 · by_cases h1:i=r <;> by_cases h2:j=s <;> simp[h1,h2]
 · by_cases h1:i=s <;> by_cases h2:j=r <;> simp[h1,h2]
private def bn (p q:ℕ)(i:Fin p)(j:Fin q)(t:ℝ) : Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ :=
 1+(cosh t-1)•(Matrix.single (Sum.inl i) (Sum.inl i) 1 +Matrix.single (Sum.inr j) (Sum.inr j) 1) +
  sinh t•bg p q i j
private lemma ebe (p q:ℕ)(i:Fin p)(j:Fin q)(t:ℝ) : NormedSpace.exp (t•bg p q i j)=bn p q i j t:=by
 refine er (bg p q i j) (bn p q i j) ?_ (fun s r c => ?_) t
 · simp[bn]
 · have hmul:bg p q i j*bn p q i j s =sinh s•(Matrix.single (Sum.inl i) (Sum.inl i) 1 +
      Matrix.single (Sum.inr j) (Sum.inr j) 1) +
     cosh s•bg p q i j:=by
    have hsq:bg p q i j*bg p q i j =
      Matrix.single (Sum.inl i) (Sum.inl i) 1+Matrix.single (Sum.inr j) (Sum.inr j) 1:=by
     simp[bg,add_mul,mul_add,add_comm]
    have hcube:bg p q i j *
      (Matrix.single (Sum.inl i) (Sum.inl i) 1+Matrix.single (Sum.inr j) (Sum.inr j) 1) =
      bg p q i j:=by
     simp[bg,add_mul,mul_add,add_comm]
    simp only[bn,mul_add,mul_smul_comm,Matrix.mul_one,hcube,hsq]
    ext r c;simp;ring
   rw[hmul];simp only[bn,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
   let Dij:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ :=
    Matrix.single (Sum.inl i) (Sum.inl i) 1+Matrix.single (Sum.inr j) (Sum.inr j) 1
   have hc1:=((hasDerivAt_cosh s).sub_const 1).mul_const (Dij r c)
   have hc2:=(hasDerivAt_sinh s).mul_const (bg p q i j r c)
   have htot:=((hasDerivAt_const s ((1:Matrix _ _ ℝ) r c)).add hc1).add hc2
   simp only[zero_add] at htot;exact htot
private lemma bl (p q:ℕ)(i:Fin p)(j:Fin q)(t:ℝ) (x:Fin p⊕Fin q→ℝ) :
   (bn p q i j t).mulVec x=fun s =>
     if s=Sum.inl i then cosh t*x (Sum.inl i)+sinh t*x (Sum.inr j)
     else if s=Sum.inr j then sinh t*x (Sum.inl i)+cosh t*x (Sum.inr j)
     else x s:=by
 funext s
 have hsingle:∀(a b:Fin p⊕Fin q) (u:Fin p⊕Fin q→ℝ),
     (Matrix.single a b (1:ℝ)).mulVec u=fun r=>if r=a then u b else 0:=fun a b u=>by
   funext r
   simp only[mulVec,dotProduct,Matrix.single_apply,ite_mul,one_mul,zero_mul]
   by_cases h:a=r
   · subst h;simp
   · simp[h,Ne.symm h]
 simp only[bn,bg,add_mulVec,smul_mulVec,one_mulVec,hsingle,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
 rcases s with i' | j'
 · by_cases h:i'=i
   · subst h;simp;ring
   · simp[h]
 · by_cases h:j'=j
   · subst h;simp;ring
   · simp[h]
private def rg (p q:ℕ) (i₁ i₂:Fin p)(t:ℝ) : Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ :=
 if i₁=i₂ then 1
 else 1+(cos t-1)•(Matrix.single (Sum.inl i₁) (Sum.inl i₁) 1 +
   Matrix.single (Sum.inl i₂) (Sum.inl i₂) 1) +
  sin t•ro p q i₁ i₂
private lemma ere (p q:ℕ) (i₁ i₂:Fin p)(t:ℝ) : NormedSpace.exp (t•ro p q i₁ i₂)=rg p q i₁ i₂ t:=by
 by_cases hij:i₁=i₂
 · subst hij;simp[ro,rg]
 · refine er (ro p q i₁ i₂) (rg p q i₁ i₂) ?_ (fun s r c => ?_) t
   · simp[rg,hij]
   · have h12:(Sum.inl i₁:Fin p⊕Fin q)≠Sum.inl i₂:=fun h=>hij (Sum.inl.inj h)
     have hsq:ro p q i₁ i₂*ro p q i₁ i₂ = -(Matrix.single (Sum.inl i₁) (Sum.inl i₁) 1 +
        Matrix.single (Sum.inl i₂) (Sum.inl i₂) 1):=by
      simp[ro,sub_mul,mul_sub,h12,h12.symm];abel
     have hcube:ro p q i₁ i₂ *(Matrix.single (Sum.inl i₁) (Sum.inl i₁) 1 +
        Matrix.single (Sum.inl i₂) (Sum.inl i₂) 1)=ro p q i₁ i₂:=by
      simp[ro,sub_mul,mul_add,h12,h12.symm];abel
     have hmul:ro p q i₁ i₂*rg p q i₁ i₂ s =(-sin s)•(Matrix.single (Sum.inl i₁) (Sum.inl i₁) 1 +
        Matrix.single (Sum.inl i₂) (Sum.inl i₂) 1) +
       cos s•ro p q i₁ i₂:=by
      simp only[rg,if_neg hij,mul_add,mul_smul_comm,Matrix.mul_one,hcube,hsq]
      ext r c;simp;ring
     rw[hmul];simp only[rg,if_neg hij,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
     let D12:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ :=
      Matrix.single (Sum.inl i₁) (Sum.inl i₁) 1+Matrix.single (Sum.inl i₂) (Sum.inl i₂) 1
     have hc1:=((hasDerivAt_cos s).sub_const 1).mul_const (D12 r c)
     have hc2:=(hasDerivAt_sin s).mul_const (ro p q i₁ i₂ r c)
     have htot:=((hasDerivAt_const s ((1:Matrix _ _ ℝ) r c)).add hc1).add hc2
     simp only[zero_add] at htot;exact htot
private def rh (p q:ℕ)(j1 j2:Fin q)(t:ℝ) : Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ :=
 if j1=j2 then 1
 else 1+(cos t-1)•(Matrix.single (Sum.inr j1) (Sum.inr j1) 1 +
   Matrix.single (Sum.inr j2) (Sum.inr j2) 1) +
  sin t•rc p q j1 j2
private lemma er0 (p q:ℕ)(j1 j2:Fin q)(t:ℝ) : NormedSpace.exp (t•rc p q j1 j2)=rh p q j1 j2 t:=by
 by_cases hij:j1=j2
 · subst hij;simp[rc,rh]
 · refine er (rc p q j1 j2) (rh p q j1 j2) ?_ (fun s r c => ?_) t
   · simp[rh,hij]
   · have h12:(Sum.inr j1:Fin p⊕Fin q)≠Sum.inr j2:=fun h=>hij (Sum.inr.inj h)
     have hsq:rc p q j1 j2*rc p q j1 j2 = -(Matrix.single (Sum.inr j1) (Sum.inr j1) 1 +
        Matrix.single (Sum.inr j2) (Sum.inr j2) 1):=by
      simp[rc,sub_mul,mul_sub,h12,h12.symm];abel
     have hcube:rc p q j1 j2 *(Matrix.single (Sum.inr j1) (Sum.inr j1) 1 +
        Matrix.single (Sum.inr j2) (Sum.inr j2) 1)=rc p q j1 j2:=by
      simp[rc,sub_mul,mul_add,h12,h12.symm];abel
     have hmul:rc p q j1 j2*rh p q j1 j2 s =(-sin s)•(Matrix.single (Sum.inr j1) (Sum.inr j1) 1 +
        Matrix.single (Sum.inr j2) (Sum.inr j2) 1) +
       cos s•rc p q j1 j2:=by
      simp only[rh,if_neg hij,mul_add,mul_smul_comm,Matrix.mul_one,hcube,hsq]
      ext r c;simp;ring
     rw[hmul];simp only[rh,if_neg hij,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
     let D12:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ :=
      Matrix.single (Sum.inr j1) (Sum.inr j1) 1+Matrix.single (Sum.inr j2) (Sum.inr j2) 1
     have hc1:=((hasDerivAt_cos s).sub_const 1).mul_const (D12 r c)
     have hc2:=(hasDerivAt_sin s).mul_const (rc p q j1 j2 r c)
     have htot:=((hasDerivAt_const s ((1:Matrix _ _ ℝ) r c)).add hc1).add hc2
     simp only[zero_add] at htot;exact htot
private def cb (p q:ℕ):Subgroup (SOpq p q) where
 carrier:={g | ∀(i:Fin p) (j:Fin q),
  g.1.1 (Sum.inl i) (Sum.inr j)=0∧g.1.1 (Sum.inr j) (Sum.inl i)=0}
 one_mem':=fun i j=>⟨rfl,rfl⟩
 mul_mem':=fun {a b} ha hb i j=>by
  constructor <;>
   simp[mul_apply,Fintype.sum_sum_type,(ha _ _).1,(ha _ _).2,(hb _ _).1,(hb _ _).2]
 inv_mem':=fun {a} ha=>by
  have hJ:=(mb p q a.1.1).mp a.2.1
  have hcomm:a.1.1.transpose*signatureMatrix p q=signatureMatrix p q*a.1.1.transpose:=by
   ext r s
   cases r <;> cases s <;> simp[signatureMatrix,(ha _ _).1,(ha _ _).2]
  have horth:a.1.1.transpose*a.1.1=1:=by
   have h1:signatureMatrix p q*(a.1.1.transpose*a.1.1)=signatureMatrix p q:=by
     simpa[Matrix.mul_assoc,hcomm] using hJ
   calc a.1.1.transpose*a.1.1 =
         (signatureMatrix p q*signatureMatrix p q)*(a.1.1.transpose*a.1.1):=by
         rw[sb,Matrix.one_mul]
     _ = signatureMatrix p q*signatureMatrix p q:=by rw[Matrix.mul_assoc,h1]
     _ = 1:=sb p q
  have hinv:a⁻¹.1.1=a.1.1.transpose:=by
   calc a⁻¹.1.1=(a.1.1.transpose*a.1.1)*a⁻¹.1.1:=by rw[horth,Matrix.one_mul]
     _ = a.1.1.transpose*(a.1.1*a⁻¹.1.1):=by rw[Matrix.mul_assoc]
     _ = a.1.1.transpose:=by
         rw[show a.1.1*a⁻¹.1.1=1 from congrArg Units.val (mul_inv_cancel a.1),Matrix.mul_one]
  intro i j;rw[hinv];exact⟨(ha i j).2,(ha i j).1⟩
private def mw {p q:ℕ}(U1:Matrix (Fin p) (Fin p) ℝ) (U2:Matrix (Fin q) (Fin q) ℝ)
  (h₁:U1.transpose*U1=1) (h₂:U2.transpose*U2=1)
  (hdet:U1.det*U2.det=1):SOpq p q :=
 let M:=Matrix.fromBlocks U1 0 0 U2;let N:=Matrix.fromBlocks U1.transpose 0 0 U2.transpose
 have h₁':U1*U1.transpose=1:=mul_eq_one_comm.mpr h₁
 have h₂':U2*U2.transpose=1:=mul_eq_one_comm.mpr h₂
 have hMN:M*N=1:=by
  simp[M,N,Matrix.fromBlocks_multiply,h₁',h₂',Matrix.fromBlocks_one]
 have hNM:N*M=1:=by
  simp[M,N,Matrix.fromBlocks_multiply,h₁,h₂,Matrix.fromBlocks_one]
 have hform:∀ x y,signatureForm p q (M.mulVec x) (M.mulVec y)=signatureForm p q x y:=by
  rw[mb]
  have hJ:signatureMatrix p q=Matrix.fromBlocks 1 0 0 (-1):=by
   ext (i | j) (i' | j')
   · by_cases h:i=i' <;> simp[signatureMatrix,h]
   · simp[signatureMatrix]
   · simp[signatureMatrix]
   · by_cases h:j=j' <;> simp[signatureMatrix,h]
  simp[M,hJ,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,h₁,h₂]
 have hd:M.det=1:=by rw[Matrix.det_fromBlocks_zero₁₂,hdet]
 m0 M N hMN hNM hform hd
private lemma mx {p q:ℕ}(U1:Matrix (Fin p) (Fin p) ℝ)
  (U2:Matrix (Fin q) (Fin q) ℝ) (h₁:U1.transpose*U1=1) (h₂:U2.transpose*U2=1)
  (hdet:U1.det*U2.det=1):mw U1 U2 h₁ h₂ hdet∈cb p q :=
 fun _ _=>⟨rfl,rfl⟩
private lemma isc (p q:ℕ) : CompactSpace (cb p q):=by
 rw[←isCompact_univ_iff]
 let S:Set (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ) :={M | M.transpose*M=1∧M.det=1 ∧
   ∀(i:Fin p) (j:Fin q),M (Sum.inl i) (Sum.inr j)=0∧M (Sum.inr j) (Sum.inl i)=0}
 have hA:IsClosed S:=by
  refine(isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id)
   continuous_const).inter ((isClosed_eq continuous_id.matrix_det continuous_const).inter ?_)
  change IsClosed {M:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ | ∀(i:Fin p) (j:Fin q),
       M (Sum.inl i) (Sum.inr j)=0∧M (Sum.inr j) (Sum.inl i)=0}
  have hT:{M:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ | ∀(i:Fin p) (j:Fin q),
       M (Sum.inl i) (Sum.inr j)=0∧M (Sum.inr j) (Sum.inl i)=0} =
     ⋂ i:Fin p,⋂ j:Fin q,
       {M | M (Sum.inl i) (Sum.inr j)=0}∩{M | M (Sum.inr j) (Sum.inl i)=0}:=by
   ext M;simp
  rw[hT]
  exact isClosed_iInter fun i=>isClosed_iInter fun j =>
   (isClosed_eq ((continuous_apply _).comp (continuous_apply _)) continuous_const).inter
     (isClosed_eq ((continuous_apply _).comp (continuous_apply _)) continuous_const)
 have hI:S⊆Set.pi univ fun _=>Set.pi univ fun _=>Icc (-1:ℝ) 1:=by
  intro M ⟨horth,_,_⟩ r _ s _;have hss:=congrFun (congrFun horth s) s
  simp only[mul_apply,Matrix.transpose_apply,←sq,Matrix.one_apply_eq] at hss
  have hsq:M r s^2≤1:=by
   rw[←hss]
   exact single_le_sum (fun k _=>sq_nonneg (M k s)) (mem_univ r)
  exact abs_le.mp (by simpa using Real.sqrt_le_sqrt hsq)
 have hE:IsCompact S :=IsCompact.of_isClosed_subset
   (isCompact_univ_pi fun _=>isCompact_univ_pi fun _=>isCompact_Icc) hA hI
 have hmemS:∀ M∈S,M*M.transpose=1 ∧
   (∀ x y,signatureForm p q (M.mulVec x) (M.mulVec y)=signatureForm p q x y):=by
  intro M ⟨horth,_,hblk⟩
  refine⟨mul_eq_one_comm.mpr horth,(mb p q M).mpr ?_⟩
  have hcomm:M.transpose*signatureMatrix p q=signatureMatrix p q*M.transpose:=by
   ext r s;cases r <;> cases s <;> simp[signatureMatrix,(hblk _ _).1,(hblk _ _).2]
  rw[hcomm,Matrix.mul_assoc,horth,Matrix.mul_one]
 let φ : S→cb p q:=fun⟨M,hM⟩ =>⟨m0 M M.transpose (hmemS M hM).1 hM.1 (hmemS M hM).2 hM.2.1,hM.2.2⟩
 have hφcont:Continuous φ := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine Units.continuous_iff.mpr ⟨continuous_subtype_val,continuous_subtype_val.matrix_transpose⟩
 have hφsurj:Function.Surjective φ := by
  rintro⟨g,hg⟩;have hJ:=(mb p q g.1.1).mp g.2.1
  have hcomm:g.1.1.transpose*signatureMatrix p q=signatureMatrix p q*g.1.1.transpose:=by
   ext r s;cases r <;> cases s <;> simp[signatureMatrix,(hg _ _).1,(hg _ _).2]
  have horth:g.1.1.transpose*g.1.1=1:=by
   have h1:signatureMatrix p q*(g.1.1.transpose*g.1.1)=signatureMatrix p q:=by
     simpa[Matrix.mul_assoc,hcomm] using hJ
   calc g.1.1.transpose*g.1.1 =
         (signatureMatrix p q*signatureMatrix p q)*(g.1.1.transpose*g.1.1):=by
         rw[sb,Matrix.one_mul]
     _ = signatureMatrix p q*signatureMatrix p q:=by rw[Matrix.mul_assoc,h1]
     _ = 1:=sb p q
  refine⟨⟨g.1.1,horth,g.2.2,hg⟩,?_⟩
  ext r s;rfl
 have:(univ:Set (cb p q)) = φ '' univ:=by
  ext x;simp[hφsurj x]
 rw[this];have hSc:CompactSpace S:=isCompact_iff_compactSpace.mp hE
 exact isCompact_univ.image hφcont
private lemma sj {p q:ℕ}(hq:1≤q) (H:Subgroup (SOpq p q)) (hK:∀ k∈cb p q,k∈H)
  (hB:∀(i:Fin p) (j:Fin q) (t:ℝ),ex (bg p q i j) (bm p q i j) t∈H) :
  ∀ g:SOpq p q,g∈H:=by
 classical
 intro g
 let A:Matrix (Fin p) (Fin p) ℝ:=fun i i'=>g.1.1 (Sum.inl i) (Sum.inl i')
 let C:Matrix (Fin q) (Fin p) ℝ:=fun j i'=>g.1.1 (Sum.inr j) (Sum.inl i')
 have hJ:=(mb p q g.1.1).mp g.2.1
 have hAC:A.transpose*A-C.transpose*C=1:=by
  ext i₁ i₂
  have hj:=g.2.1 (Pi.single (Sum.inl i₁) 1) (Pi.single (Sum.inl i₂) 1)
  have hcol:∀ r,g.1.1.mulVec (Pi.single (Sum.inl i₁) 1) r=g.1.1 r (Sum.inl i₁) :=
    fun r=>by simp[mulVec,dotProduct,Pi.single_apply]
  have zn:∀ r,g.1.1.mulVec (Pi.single (Sum.inl i₂) 1) r=g.1.1 r (Sum.inl i₂) :=
    fun r=>by simp[mulVec,dotProduct,Pi.single_apply]
  simp only[signatureForm,hcol,zn] at hj
  have hrhs:(∑ i:Fin p,(Pi.single (Sum.inl i₁) (1:ℝ):Fin p⊕Fin q→ℝ) (Sum.inl i) *
        (Pi.single (Sum.inl i₂) (1:ℝ):Fin p⊕Fin q→ℝ) (Sum.inl i)) -
      (∑ j:Fin q,(Pi.single (Sum.inl i₁) (1:ℝ):Fin p⊕Fin q→ℝ) (Sum.inr j) *
        (Pi.single (Sum.inl i₂) (1:ℝ):Fin p⊕Fin q→ℝ) (Sum.inr j)) =
      (1:Matrix (Fin p) (Fin p) ℝ) i₁ i₂:=by
    by_cases h:i₁=i₂
    · subst h;simp[Pi.single_apply]
    · simp[Pi.single_apply,Matrix.one_apply_ne h,Ne.symm h]
  exact hj.trans hrhs
 let P:Matrix (Fin p) (Fin p) ℝ:=C.transpose*C
 have z3:P.IsHermitian:=by
  ext i₁ i₂;simp[P,mul_apply,mul_comm]
 let hZ:OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)):=z3.eigenvectorBasis
 let μ : Fin p→ℝ:=z3.eigenvalues
 let O1:Matrix (Fin p) (Fin p) ℝ:=fun r i=>(hZ i).ofLp r
 have hO1:O1.transpose*O1=1:=by
  ext i₁ i₂
  have:=hZ.orthonormal.2
  by_cases h:i₁=i₂
  · subst h
    have hn:=hZ.orthonormal.1 i₁;rw[EuclideanSpace.norm_eq] at hn;have hsq:=congrArg (· ^ 2) hn
    rw[sq_sqrt (sum_nonneg fun _ _=>by positivity)] at hsq
    rw[mul_apply,Matrix.one_apply_eq]
    exact(sum_congr rfl fun x _=>sq ((hZ i₁).ofLp x) |>.symm).trans (by simpa using hsq)
  · have ho:@inner ℝ (EuclideanSpace ℝ (Fin p)) _ (hZ i₁) (hZ i₂)=0 :=hZ.orthonormal.2 h
    rw[EuclideanSpace.inner_eq_star_dotProduct] at ho;rw[mul_apply,Matrix.one_apply_ne h]
    exact(sum_congr rfl fun x _=>mul_comm _ _).trans (by simpa[dotProduct] using ho)
 have zg:∀ i:Fin p,P.mulVec (fun r=>O1 r i) = μ i•(fun r=>O1 r i):=by
  intro i
  have:=z3.mulVec_eigenvectorBasis i
  simpa[O1,μ] using this
 have hW:∀ i₁ i₂:Fin p,
    dotProduct (C.mulVec (fun r=>O1 r i₁)) (C.mulVec (fun r=>O1 r i₂)) =
      if i₁=i₂ then μ i₁ else 0:=by
  intro i₁ i₂
  calc dotProduct (C.mulVec (fun r=>O1 r i₁)) (C.mulVec (fun r=>O1 r i₂))
      = dotProduct (fun r=>O1 r i₁) (P.mulVec (fun r=>O1 r i₂)):=by
        dsimp only[P];rw[←mulVec_mulVec,dotProduct_mulVec,←vecMul_transpose,←dotProduct_mulVec,
          ←dotProduct_mulVec]
    _ = μ i₂*(O1.transpose*O1) i₁ i₂:=by
        rw[zg i₂,dotProduct_smul,smul_eq_mul];rfl
    _ = if i₁=i₂ then μ i₁ else 0:=by
        rw[hO1,Matrix.one_apply];split_ifs with h <;> simp[h]
 have hμnn:∀ i:Fin p,0 ≤ μ i:=by
  intro i
  have:=hW i i
  simp only[if_true] at this;rw[←this]
  exact sum_nonneg fun j _=>mul_self_nonneg _
 have zj:∀ i₁ i₂:Fin p,
    dotProduct (A.mulVec (fun r=>O1 r i₁)) (A.mulVec (fun r=>O1 r i₂)) =
      if i₁=i₂ then 1 + μ i₁ else 0:=by
  intro i₁ i₂;have zt:A.transpose*A=1+P:=eq_add_of_sub_eq hAC
  calc dotProduct (A.mulVec (fun r=>O1 r i₁)) (A.mulVec (fun r=>O1 r i₂))
      = dotProduct (fun r=>O1 r i₁) ((A.transpose*A).mulVec (fun r=>O1 r i₂)):=by
        rw[←mulVec_mulVec,dotProduct_mulVec,←vecMul_transpose,←dotProduct_mulVec,←dotProduct_mulVec]
    _ = (1 + μ i₂)*(O1.transpose*O1) i₁ i₂:=by
        rw[zt,add_mulVec,one_mulVec,zg i₂]
        simp only[dotProduct,mul_apply,Matrix.transpose_apply,Pi.add_apply,
          Pi.smul_apply,smul_eq_mul,mul_add,add_mul,sum_add_distrib,mul_sum,
          one_mul]
        congr 1
        exact sum_congr rfl fun r _=>by ring
    _ = if i₁=i₂ then 1 + μ i₁ else 0:=by
        rw[hO1,Matrix.one_apply];split_ifs with h <;> simp[h]
 let t0:Fin p→ℝ:=fun i=>log (sqrt (μ i)+sqrt (1 + μ i))
 have hV:∀ i,Real.exp (t0 i)=sqrt (μ i)+sqrt (1 + μ i):=fun i =>
  exp_log (by
    have h1:0≤sqrt (μ i):=sqrt_nonneg _
    have h2:0<sqrt (1 + μ i):=sqrt_pos.mpr (by linarith[hμnn i])
    linarith)
 have hI:∀ i,Real.exp (-t0 i)=sqrt (1 + μ i)-sqrt (μ i):=by
  intro i;rw[exp_neg]
  apply inv_eq_of_mul_eq_one_right
  rw[hV];have h1:=sq_sqrt (hμnn i)
  have h2:=sq_sqrt (show 0≤1 + μ i by linarith[hμnn i])
  calc (sqrt (μ i)+sqrt (1 + μ i))*(sqrt (1 + μ i)-sqrt (μ i))
      = sqrt (1 + μ i)^2-sqrt (μ i)^2:=by ring
    _ = 1:=by linarith
 have zf:∀ i,sinh (t0 i)=sqrt (μ i):=by
  intro i;rw[Real.sinh_eq,hV,hI];ring
 have zo:∀ i,cosh (t0 i)=sqrt (1 + μ i):=by
  intro i;rw[Real.cosh_eq,hV,hI];ring
 have z1:∀ i,0<cosh (t0 i):=fun i=>Real.cosh_pos _
 let U1:Matrix (Fin p) (Fin p) ℝ :=fun r i=>(cosh (t0 i))⁻¹ * (A.mulVec (fun s=>O1 s i) r)
 have hU1:U1.transpose*U1=1:=by
  ext i₁ i₂
  have h1:(U1.transpose*U1) i₁ i₂ =(cosh (t0 i₁))⁻¹ * (cosh (t0 i₂))⁻¹ *
        dotProduct (A.mulVec (fun s=>O1 s i₁)) (A.mulVec (fun s=>O1 s i₂)):=by
    change(∑ r:Fin p,((cosh (t0 i₁))⁻¹ * (A.mulVec (fun s=>O1 s i₁) r)) *
        ((cosh (t0 i₂))⁻¹ * (A.mulVec (fun s=>O1 s i₂) r)))=_
    rw[dotProduct,mul_sum]
    exact sum_congr rfl fun r _=>by ring
  rw[h1,zj,Matrix.one_apply]
  split_ifs with h
  · subst h
    rw[zo,←mul_inv,Real.mul_self_sqrt (by linarith[hμnn i₁]),
      inv_mul_cancel₀ (by linarith[hμnn i₁])]
  · simp
 let Spos:Set (Fin p):={i | 0 < μ i}
 let z2:Spos→EuclideanSpace ℝ (Fin q):=fun⟨i,hi⟩ =>
  WithLp.equiv 2 (Fin q→ℝ) |>.symm fun j =>(sinh (t0 i))⁻¹ * (C.mulVec (fun s=>O1 s i) j)
 have zm:Orthonormal ℝ z2:=by
  refine orthonormal_iff_ite.mpr fun⟨i₁,h₁⟩ ⟨i₂,h₂⟩ => ?_
  have hinner:@inner ℝ (EuclideanSpace ℝ (Fin q)) _ (z2 ⟨i₁,h₁⟩) (z2 ⟨i₂,h₂⟩) =
      (sinh (t0 i₁))⁻¹ * (sinh (t0 i₂))⁻¹ *
        dotProduct (C.mulVec (fun s=>O1 s i₁)) (C.mulVec (fun s=>O1 s i₂)):=by
    rw[EuclideanSpace.inner_eq_star_dotProduct];simp only[star_trivial,dotProduct,mul_sum]
    refine sum_congr rfl fun j _=>?_
    change((sinh (t0 i₂))⁻¹ * (C.mulVec (fun s=>O1 s i₂) j)) *
      ((sinh (t0 i₁))⁻¹ * (C.mulVec (fun s=>O1 s i₁) j))=_
    ring
  rw[hinner,hW]
  by_cases h:i₁=i₂
  · subst h
    simp only[if_true];rw[zf,←mul_inv,Real.mul_self_sqrt h₁.le,inv_mul_cancel₀ h₁.ne']
  · have hne:(⟨i₁,h₁⟩:Spos)≠⟨i₂,h₂⟩:=fun he=>h (congrArg Subtype.val he)
    simp[h,hne]
 have zl:Module.finrank ℝ (EuclideanSpace ℝ (Fin q))=q:=by
  simp[finrank_euclideanSpace]
 have zk:Fintype.card Spos≤q:=by
  simpa[zl] using zm.linearIndependent.fintype_card_le_finrank
 let emb:Spos ↪ Fin q :=(Fintype.equivFin Spos).toEmbedding.trans (Fin.castLEEmb zk)
 let z6:Fin q→EuclideanSpace ℝ (Fin q) :=fun j=>if hj:j∈Set.range emb then z2 hj.choose else 0
 have zb:Orthonormal ℝ ((Set.range emb).domRestrict z6):=by
  refine orthonormal_iff_ite.mpr fun⟨j1,hj1⟩ ⟨j2,hj2⟩ => ?_
  change @inner ℝ (EuclideanSpace ℝ (Fin q)) _ (z6 j1) (z6 j2)=_
  simp only[z6,dif_pos hj1,dif_pos hj2];have h12:=orthonormal_iff_ite.mp zm hj1.choose hj2.choose
  by_cases h:(⟨j1,hj1⟩:Set.range emb)=⟨j2,hj2⟩
  · have hc:hj1.choose=hj2.choose :=
      emb.injective (hj1.choose_spec.trans ((congrArg Subtype.val h).trans hj2.choose_spec.symm))
    rw[h12,if_pos hc,if_pos h]
  · have hc:hj1.choose≠hj2.choose:=fun hc =>
      h (Subtype.ext (hj1.choose_spec.symm.trans ((congrArg emb hc).trans hj2.choose_spec)))
    rw[h12,if_neg hc,if_neg h]
 obtain⟨bQ,hbQ⟩:=zb.exists_orthonormalBasis_extension_of_card_eq
  (ι := Fin q) (by simp[zl])
 have z9:∀ x:Spos,bQ (emb x)=z2 x:=by
  intro x;have hx:emb x∈Set.range emb:=⟨x,rfl⟩;rw[hbQ (emb x) hx];simp only[z6,dif_pos hx]
  congr 1
  exact emb.injective hx.choose_spec
 let U₂0:Matrix (Fin q) (Fin q) ℝ:=fun j l=>(bQ l).ofLp j
 have hU₂0:U₂0.transpose*U₂0=1:=by
  ext l1 l2
  by_cases h:l1=l2
  · subst h
    have hn:=bQ.orthonormal.1 l1;rw[EuclideanSpace.norm_eq] at hn;have hsq:=congrArg (· ^ 2) hn
    rw[sq_sqrt (sum_nonneg fun _ _=>by positivity)] at hsq
    rw[mul_apply,Matrix.one_apply_eq]
    exact(sum_congr rfl fun x _=>sq ((bQ l1).ofLp x) |>.symm).trans (by simpa using hsq)
  · have ho:@inner ℝ (EuclideanSpace ℝ (Fin q)) _ (bQ l1) (bQ l2)=0 :=bQ.orthonormal.2 h
    rw[EuclideanSpace.inner_eq_star_dotProduct] at ho;rw[mul_apply,Matrix.one_apply_ne h]
    exact(sum_congr rfl fun x _=>mul_comm _ _).trans (by simpa[dotProduct] using ho)
 have za:U1.det*U₂0.det=1∨U1.det*U₂0.det = -1:=by
  have h1:U1.det^2=1:=by
    have:=congrArg Matrix.det hU1;rw[det_mul,det_transpose,det_one] at this;linarith
  have h2:U₂0.det^2=1:=by
    have:=congrArg Matrix.det hU₂0;rw[det_mul,det_transpose,det_one] at this;linarith
  exact sq_eq_one_iff.mp (by rw[mul_pow,h1,h2,mul_one])
 have zd:∃(U2:Matrix (Fin q) (Fin q) ℝ) (t:Fin p→ℝ),U2.transpose*U2=1∧U1.det*U2.det=1 ∧
    (∀ i,cosh (t i)=cosh (t0 i)) ∧
    (∀ i,μ i=0→t i=0) ∧
    (∀ x:Spos,∀ j,C.mulVec (fun s=>O1 s x.1) j=sinh (t x.1)*U2 j (emb x)):=by
  have hbase:∀ x:Spos,∀ j,
      C.mulVec (fun s=>O1 s x.1) j=sinh (t0 x.1)*U₂0 j (emb x):=by
    intro x j
    have hpos:0<sinh (t0 x.1):=by rw[zf];exact sqrt_pos.mpr x.2
    have hcol:U₂0 j (emb x)=(sinh (t0 x.1))⁻¹ * C.mulVec (fun s=>O1 s x.1) j:=by
      simpa[U₂0,z2] using congrFun (congrArg WithLp.ofLp (z9 x)) j
    rw[hcol,←mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]
  have zi:∀ i,μ i=0→t0 i=0:=fun i hi=>by simp[t0,hi]
  rcases za with hpos | hneg
  · exact⟨U₂0,t0,hU₂0,hpos,fun _=>rfl,zi,hbase⟩
  · have hT:∀ l0:Fin q,
        let D:Matrix (Fin q) (Fin q) ℝ:=diagonal fun l=>if l=l0 then -1 else 1
        (U₂0*D).transpose*(U₂0*D)=1∧(U₂0*D).det = -U₂0.det:=by
      intro l0 D
      refine⟨?_,?_⟩
      · have hD:D*D=1:=by
          simp only[D,diagonal_mul_diagonal,←diagonal_one]
          congr 1;ext l;split_ifs <;> norm_num
        have hDt:D.transpose=D:=by simp[D]
        calc (U₂0*D).transpose*(U₂0*D)=D*(U₂0.transpose*U₂0)*D:=by
              simp[Matrix.mul_assoc,hDt]
          _ = 1:=by rw[hU₂0,Matrix.mul_one,hD]
      · rw[det_mul,det_diagonal]
        simp[Finset.prod_ite_eq',mem_univ]
    by_cases hsurj:∃ l0:Fin q,l0∉Set.range emb
    · rcases hsurj with ⟨l0,hl0⟩
      let D:Matrix (Fin q) (Fin q) ℝ:=diagonal fun l=>if l=l0 then -1 else 1
      refine⟨U₂0*D,t0,(hT l0).1,by rw[(hT l0).2];linarith,fun _=>rfl,zi,fun x j => ?_⟩
      have hne:emb x≠l0:=fun h=>hl0 ⟨x,h⟩
      simpa[D,Matrix.mul_diagonal,hne] using hbase x j
    · have hj0:Fin q:=⟨0,hq⟩
      have hmem0:hj0∈Set.range emb:=by by_contra h;exact hsurj ⟨hj0,h⟩
      rcases hmem0 with ⟨x0,hx0⟩
      let D:Matrix (Fin q) (Fin q) ℝ:=diagonal fun l=>if l=emb x0 then -1 else 1
      let t:Fin p→ℝ:=fun i=>if i=x0.1 then -t0 i else t0 i
      refine⟨U₂0*D,t,(hT (emb x0)).1,by rw[(hT (emb x0)).2];linarith,
        fun i=>by dsimp only[t];split_ifs <;> simp,
        fun i hi=>by
          have hne:i≠x0.1:=fun h=>(h▸hi).not_gt x0.2
          simp[t,hne,zi i hi],
        fun x j => ?_⟩
      by_cases hx:x=x0
      · subst hx
        simp[t,D,Matrix.mul_diagonal,hbase x j]
      · have zq:x.1≠x0.1:=fun h=>hx (Subtype.ext h)
        have zr:emb x≠emb x0:=fun h=>hx (emb.injective h)
        simp[t,D,Matrix.mul_diagonal,zq,zr,hbase x j]
 rcases zd with ⟨U2,t,hU2,hdetU,hcosht,htz,hCeq⟩
 let k1:=mw U1 U2 hU1 hU2 hdetU;have hk₁H:k1∈H:=hK k1 (mx U1 U2 hU1 hU2 hdetU)
 let hA:List Spos:=Finset.univ.toList;have zh:hA.Nodup:=Finset.nodup_toList _
 have z5:∀ x:Spos,x∈hA:=fun x=>Finset.mem_toList.mpr (mem_univ x)
 let hE:SOpq p q :=(hA.map fun x=>ex (bg p q x.1 (emb x)) (bm p q x.1 (emb x)) (t x.1)).prod
 have haH:hE∈H :=
  H.list_prod_mem fun y hy=>by
    rcases List.mem_map.mp hy with ⟨x,_,rfl⟩
    exact hB x.1 (emb x) (t x.1)
 have zp:∀(L:List Spos),L.Nodup→∀ i:Fin p,
    ((L.map fun x=>ex (bg p q x.1 (emb x))
        (bm p q x.1 (emb x)) (t x.1)).prod).1.1.mulVec (Pi.single (Sum.inl i) 1) =
      if h:∃ x∈L,x.1=i then
        cosh (t i)•Pi.single (Sum.inl i) 1 +sinh (t i)•Pi.single (Sum.inr (emb h.choose)) 1
      else Pi.single (Sum.inl i) 1:=by
  intro L hnd i
  induction L with
  | nil =>
    have hn:¬ ∃ x∈([]:List Spos),x.1=i:=by simp
    rw[dif_neg hn];exact one_mulVec _
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hxnot,hndxs⟩
    rw[List.map_cons,List.prod_cons]
    change((ex (bg p q x.1 (emb x)) (bm p q x.1 (emb x)) (t x.1)).1.1 *
      ((xs.map fun y=>ex (bg p q y.1 (emb y))
        (bm p q y.1 (emb y)) (t y.1)).prod).1.1).mulVec (Pi.single (Sum.inl i) 1)=_
    rw[←mulVec_mulVec,ih hndxs];change(NormedSpace.exp (t x.1•bg p q x.1 (emb x))).mulVec _=_
    rw[ebe]
    by_cases hxi:x.1=i
    · have zc:¬ ∃ y∈xs,y.1=i:=by
        rintro⟨y,hy,hyi⟩;have hyx:y=x:=Subtype.ext (hyi.trans hxi.symm);exact hxnot (hyx▸hy)
      have hex:∃ y∈x :: xs,y.1=i:=⟨x,List.mem_cons_self,hxi⟩
      have hch:hex.choose=x:=by
        rcases List.mem_cons.mp hex.choose_spec.1 with h | h
        · exact h
        · exact absurd ⟨hex.choose,h,hex.choose_spec.2⟩ zc
      rw[dif_neg zc,dif_pos hex,hch,←hxi]
      funext s
      rw[bl]
      by_cases hs1:s=Sum.inl x.1
      · subst hs1;simp
      · by_cases hs2:s=Sum.inr (emb x)
        · subst hs2;simp
        · simp[hs1,hs2]
    · by_cases hex:∃ y∈xs,y.1=i
      · have hex':∃ y∈x :: xs,y.1=i :=
          ⟨hex.choose,List.mem_cons_of_mem x hex.choose_spec.1,hex.choose_spec.2⟩
        have hch:hex'.choose=hex.choose :=
          Subtype.ext (hex'.choose_spec.2.trans hex.choose_spec.2.symm)
        have z0:emb hex.choose≠emb x:=fun he =>
          hxi (congrArg Subtype.val (emb.injective he.symm) |>.trans hex.choose_spec.2)
        rw[dif_pos hex,dif_pos hex',hch]
        funext s
        rw[bl]
        have h1:(Sum.inl x.1:Fin p⊕Fin q)≠Sum.inl i:=fun h=>hxi (Sum.inl.inj h)
        have h2:(Sum.inr (emb x):Fin p⊕Fin q)≠Sum.inr (emb hex.choose) :=
          fun h=>z0 (Sum.inr.inj h).symm
        by_cases hs1:s=Sum.inl x.1
        · subst hs1
          have zs:x≠hex.choose:=fun he=>hxi (he▸hex.choose_spec.2)
          simp[hxi,zs]
        · by_cases hs2:s=Sum.inr (emb x)
          · subst hs2;simp[hxi,z0.symm]
          · simp[hs1,hs2]
      · have hex':¬ ∃ y∈x :: xs,y.1=i:=by
          rintro⟨y,hy,hyi⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hxi hyi
          · exact hex ⟨y,hy,hyi⟩
        rw[dif_neg hex,dif_neg hex']
        funext s
        rw[bl]
        have h1:(Sum.inl i:Fin p⊕Fin q)≠Sum.inl x.1 :=fun h=>hxi (Sum.inl.inj h).symm
        by_cases hs1:s=Sum.inl x.1
        · subst hs1;simp[h1.symm]
        · by_cases hs2:s=Sum.inr (emb x)
          · subst hs2;simp[hxi]
          · simp[hs1,hs2]
 have hk₁a:∀ i:Fin p,(k1*hE).1.1.mulVec (Pi.single (Sum.inl i) 1) =
      g.1.1.mulVec (elim (fun s=>O1 s i) 0):=by
  intro i;change(k1.1.1*hE.1.1).mulVec (Pi.single (Sum.inl i) 1)=_;rw[←mulVec_mulVec]
  rw[zp hA zh i]
  have ze:∀ r,cosh (t i)*U1 r i=A.mulVec (fun s=>O1 s i) r:=by
    intro r;rw[hcosht i];simp only[U1,←mul_assoc,mul_inv_cancel₀ (z1 i).ne',one_mul]
  by_cases hpos:0 < μ i
  · let x:Spos:=⟨i,hpos⟩
    have hex:∃ y∈hA,y.1=i:=⟨x,z5 x,rfl⟩;have hch:hex.choose=x:=Subtype.ext hex.choose_spec.2
    rw[dif_pos hex,hch]
    funext s
    cases s with
    | inl r =>
      have hl:k1.1.1.mulVec (cosh (t i)•Pi.single (Sum.inl i) 1 +
          sinh (t i)•Pi.single (Sum.inr (emb x)) 1) (Sum.inl r) =
          cosh (t i)*U1 r i:=by
        change((Matrix.fromBlocks U1 0 0 U2).mulVec _) (Sum.inl r)=_
        simp only[mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        have h1:(Matrix.fromBlocks U1 0 0 U2).mulVec (Pi.single (Sum.inl i) 1) (Sum.inl r) =
            U1 r i:=by simp[mulVec,dotProduct,Pi.single_apply]
        have h2:(Matrix.fromBlocks U1 0 0 U2).mulVec
            (Pi.single (Sum.inr (emb x)) 1) (Sum.inl r)=0:=by
          simp[mulVec,dotProduct,Pi.single_apply]
        rw[h1,h2,mul_zero,add_zero]
      have hr:g.1.1.mulVec (elim (fun s=>O1 s i) 0) (Sum.inl r) =
          A.mulVec (fun s=>O1 s i) r:=by
        simp[mulVec,dotProduct,Fintype.sum_sum_type,A]
      exact hl.trans ((ze r).trans hr.symm)
    | inr j =>
      have hl:k1.1.1.mulVec (cosh (t i)•Pi.single (Sum.inl i) 1 +
          sinh (t i)•Pi.single (Sum.inr (emb x)) 1) (Sum.inr j) =
          sinh (t i)*U2 j (emb x):=by
        change((Matrix.fromBlocks U1 0 0 U2).mulVec _) (Sum.inr j)=_
        simp only[mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        have h1:(Matrix.fromBlocks U1 0 0 U2).mulVec (Pi.single (Sum.inl i) 1) (Sum.inr j) =
            0:=by simp[mulVec,dotProduct,Pi.single_apply]
        have h2:(Matrix.fromBlocks U1 0 0 U2).mulVec
            (Pi.single (Sum.inr (emb x)) 1) (Sum.inr j)=U2 j (emb x):=by
          simp[mulVec,dotProduct,Pi.single_apply]
        rw[h1,h2,mul_zero,zero_add]
      have hr:g.1.1.mulVec (elim (fun s=>O1 s i) 0) (Sum.inr j) =
          C.mulVec (fun s=>O1 s i) j:=by
        simp[mulVec,dotProduct,Fintype.sum_sum_type,C]
      exact hl.trans ((hCeq x j).symm.trans hr.symm)
  · have hμ0 : μ i=0:=le_antisymm (not_lt.mp hpos) (hμnn i)
    have zc:¬ ∃ y∈hA,y.1=i:=by rintro⟨y,_,rfl⟩;exact hpos y.2
    have hC0:∀ j,C.mulVec (fun s=>O1 s i) j=0:=by
      have h0:=hW i i;simp only[if_true,hμ0,dotProduct] at h0;intro j
      exact mul_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _=>mul_self_nonneg _).mp h0 j (mem_univ j))
    rw[dif_neg zc]
    funext s
    cases s with
    | inl r =>
      have hct:cosh (t i)=1:=by rw[htz i hμ0,Real.cosh_zero]
      have ha1:=ze r;rw[hct,one_mul] at ha1
      have hl:k1.1.1.mulVec (Pi.single (Sum.inl i) 1) (Sum.inl r)=U1 r i:=by
        change((Matrix.fromBlocks U1 0 0 U2).mulVec (Pi.single (Sum.inl i) 1)) _=_
        simp[mulVec,dotProduct,Pi.single_apply]
      have hr:g.1.1.mulVec (elim (fun s=>O1 s i) 0) (Sum.inl r) =
          A.mulVec (fun s=>O1 s i) r:=by
        simp[mulVec,dotProduct,Fintype.sum_sum_type,A]
      exact hl.trans (ha1.trans hr.symm)
    | inr j =>
      have hl:k1.1.1.mulVec (Pi.single (Sum.inl i) 1) (Sum.inr j)=0:=by
        change((Matrix.fromBlocks U1 0 0 U2).mulVec (Pi.single (Sum.inl i) 1)) _=_
        simp[mulVec,dotProduct,Pi.single_apply]
      have hr:g.1.1.mulVec (elim (fun s=>O1 s i) 0) (Sum.inr j) =
          C.mulVec (fun s=>O1 s i) j:=by
        simp[mulVec,dotProduct,Fintype.sum_sum_type,C]
      exact hl.trans ((hC0 j).symm.trans hr.symm)
 let h:SOpq p q:=(k1*hE)⁻¹ * g
 have z8:∀ i:Fin p,
    h.1.1.mulVec (elim (fun s=>O1 s i) 0)=Pi.single (Sum.inl i) 1:=by
  intro i;change((k1*hE)⁻¹.1.1*g.1.1).mulVec _=_
  rw[←mulVec_mulVec,←hk₁a i,mulVec_mulVec,show(k1*hE)⁻¹.1.1*(k1*hE).1.1=1 from
      congrArg Units.val (inv_mul_cancel (k1*hE).1),one_mulVec]
 have z4:∀ s:Fin p,
    h.1.1.mulVec (Pi.single (Sum.inl s) 1)=elim (fun i=>O1 s i) 0:=by
  intro s;have hO₁':O1*O1.transpose=1:=mul_eq_one_comm.mpr hO1
  have hdec:(Pi.single (Sum.inl s) 1:Fin p⊕Fin q→ℝ) =
      ∑ i:Fin p,O1 s i•elim (fun r=>O1 r i) 0:=by
    refine funext fun u => ?_
    rcases u with r | j
    · have h1:=congrFun (congrFun hO₁' r) s
      have hl:(Pi.single (Sum.inl s) (1:ℝ):Fin p⊕Fin q→ℝ) (Sum.inl r) =
          (1:Matrix (Fin p) (Fin p) ℝ) r s:=by
        by_cases hrs:r=s
        · subst hrs;simp
        · simp[Matrix.one_apply_ne hrs,hrs]
      rw[hl,←h1];simp[mul_apply,mul_comm]
    · simp
  rw[hdec]
  have hlin:h.1.1.mulVec (∑ i:Fin p,O1 s i•elim (fun r=>O1 r i) 0) =
      ∑ i:Fin p,O1 s i•h.1.1.mulVec (elim (fun r=>O1 r i) 0):=by
    simp[mulVec_sum,mulVec_smul]
  rw[hlin];simp_rw[z8]
  refine funext fun t => ?_
  rcases t with i | j <;> simp[Pi.single_apply]
 have hhK:h∈cb p q:=by
  intro i j
  have h2:h.1.1 (Sum.inr j) (Sum.inl i)=0:=by
    have:=congrFun (z4 i) (Sum.inr j)
    simpa[mulVec,dotProduct,Pi.single_apply] using this
  have h1:h.1.1 (Sum.inl i) (Sum.inr j)=0:=by
    have z7:=h.2.1 (elim (fun s=>O1 s i) 0) (Pi.single (Sum.inr j) 1)
    rw[z8 i] at z7
    have hrhs:signatureForm p q (elim (fun s=>O1 s i) 0) (Pi.single (Sum.inr j) 1) =
        0:=by simp[signatureForm,Pi.single_apply]
    rw[hrhs] at z7;simpa[signatureForm,Pi.single_apply,mulVec,dotProduct] using z7
  exact⟨h1,h2⟩
 have hgeq:g=(k1*hE)*h:=by dsimp only[h];group
 rw[hgeq];exact H.mul_mem (H.mul_mem hk₁H haH) (hK h hhK)
private instance instSphMetric (n:ℕ):MetricSpace (Sph n) :=Subtype.metricSpace
private instance instMeasSph (n:ℕ):MeasurableSpace (Sph n) :=Subtype.instMeasurableSpace
private instance instBorelSph (n:ℕ):BorelSpace (Sph n) :=Subtype.borelSpace _
private instance instSecondCountSph (n:ℕ):SecondCountableTopology (Sph n) :=
 inferInstanceAs (SecondCountableTopology {u:Fin n→ℝ // ∑ i:Fin n,(u i)^2=1})
private lemma sg {n:ℕ}(u:Sph n)(i:Fin n) : |u.1 i| ≤ 1:=by
 have hsq:(u.1 i)^2≤1 :=(single_le_sum (fun k _=>sq_nonneg (u.1 k)) (mem_univ i)).trans u.2.le
 rw[←sq_abs] at hsq;nlinarith[abs_nonneg (u.1 i)]
private instance instCompactSph (n:ℕ):CompactSpace (Sph n):=by
 refine isCompact_iff_compactSpace.mp ?_
 refine IsCompact.of_isClosed_subset
  (isCompact_univ_pi fun _:Fin n=>isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  (isClosed_eq (continuous_finsetSum _ fun i _=>(continuous_apply i).pow 2) continuous_const)
  fun x (hx:∑ i:Fin n,(x i)^2=1) i _=>?_
 exact abs_le.mp (sg ⟨x,hx⟩ i)
private def sph {n:ℕ}(hn:1≤n):Sph n :=⟨Pi.single ⟨0,hn⟩ 1,by simp[Pi.single_apply]⟩
private def sd {n:ℕ}(u:Sph n):Sph n :=⟨-u.1,by simpa using u.2⟩
private lemma ci (n:ℕ):Continuous (sd (n:=n)) :=Continuous.subtype_mk continuous_subtype_val.neg _
private lemma s8 {n:ℕ}(u:Sph n):sd (sd u)=u :=Subtype.ext (neg_neg u.1)
private lemma oa {n:ℕ}(O:Matrix (Fin n) (Fin n) ℝ) (hO:O.transpose*O=1) (x:Fin n→ℝ) :
  ∑ i:Fin n,(O.mulVec x i)^2=∑ i:Fin n,(x i)^2:=by
 have hd:dotProduct (O.mulVec x) (O.mulVec x)=dotProduct x x:=by
  rw[dotProduct_mulVec,←vecMul_transpose,←dotProduct_mulVec,←dotProduct_mulVec,
   mulVec_mulVec,hO,one_mulVec]
 simpa only[dotProduct,sq] using hd
private def sa {n:ℕ}(O:Matrix (Fin n) (Fin n) ℝ)(hO:O.transpose*O=1) (u:Sph n):Sph n :=
 ⟨O.mulVec u.1,(oa O hO u.1).trans u.2⟩
private lemma cj {n:ℕ}(O:Matrix (Fin n) (Fin n) ℝ) : Continuous (O.mulVec:(Fin n→ℝ)→(Fin n→ℝ)):=by
 refine continuous_pi fun i => ?_
 change Continuous fun x:Fin n→ℝ=>∑ j:Fin n,O i j*x j
 exact continuous_finsetSum _ fun j _=>continuous_const.mul (continuous_apply j)
private lemma cs {n:ℕ}(O:Matrix (Fin n) (Fin n) ℝ) (hO:O.transpose*O=1):Continuous (sa O hO) :=
 Continuous.subtype_mk ((cj O).comp continuous_subtype_val) _
private lemma s9 {n:ℕ}(u v:Sph n) :
  ∃(O:Matrix (Fin n) (Fin n) ℝ) (hO:O.transpose*O=1),sa O hO u=v:=by
 have hn:1≤n:=by
  by_contra h0
  have:n=0:=by omega
  subst this
  have:=u.2;simp at this
 let i0:Fin n:=⟨0,hn⟩
 let toE:Sph n→EuclideanSpace ℝ (Fin n):=fun w=>(WithLp.equiv 2 (Fin n→ℝ)).symm w.1
 have hE:∀ w:Sph n,‖toE w‖=1:=fun w=>by
  rw[EuclideanSpace.norm_eq]
  have:∑ i:Fin n,‖(toE w).ofLp i‖^2=1:=by
    simpa[toE,norm_eq_abs,sq_abs] using w.2
  rw[this,Real.sqrt_one]
 have hbasis:∀ w:Sph n,∃ b:OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
    b i0=toE w:=fun w=>by
  let f:Fin n→EuclideanSpace ℝ (Fin n):=fun _=>toE w
  have hon:Orthonormal ℝ (({i0}:Set (Fin n)).domRestrict f):=by
    refine orthonormal_iff_ite.mpr fun⟨a,ha⟩ ⟨b,hb⟩ => ?_
    rw[mem_singleton_iff] at ha hb
    have hab:(⟨a,ha⟩:({i0}:Set (Fin n)))=⟨b,hb⟩:=Subtype.ext (ha.trans hb.symm);rw[if_pos hab]
    change @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (toE w) (toE w)=1
    rw[real_inner_self_eq_norm_sq,hE w,one_pow]
  obtain⟨b,hb⟩:=hon.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin n) (by simp[finrank_euclideanSpace])
  exact⟨b,hb i0 (Set.mem_singleton i0)⟩
 obtain⟨bu,hbu⟩:=hbasis u;obtain⟨bv,hbv⟩:=hbasis v
 let hA:OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))→Matrix (Fin n) (Fin n) ℝ :=
  fun b r c=>(b c).ofLp r
 have horth:∀ b,(hA b).transpose*hA b=1:=fun b=>by
  ext c₁ c₂
  rw[mul_apply]
  by_cases h:c₁=c₂
  · subst h
    rw[Matrix.one_apply_eq];have hn1:=congrArg (· ^ 2) (b.orthonormal.1 c₁)
    rw[EuclideanSpace.norm_eq,sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)] at hn1
    exact(sum_congr rfl fun r _=>(sq ((b c₁).ofLp r)).symm).trans (by simpa using hn1)
  · rw[Matrix.one_apply_ne h]
    have ho:@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b c₁) (b c₂)=0:=b.orthonormal.2 h
    rw[EuclideanSpace.inner_eq_star_dotProduct] at ho
    exact(sum_congr rfl fun r _=>mul_comm _ _).trans (by simpa[dotProduct] using ho)
 let O:Matrix (Fin n) (Fin n) ℝ:=hA bv*(hA bu).transpose
 have hO:O.transpose*O=1:=by
  have hbu':hA bu*(hA bu).transpose=1:=mul_eq_one_comm.mpr (horth bu)
  calc O.transpose*O=hA bu*((hA bv).transpose*hA bv)*(hA bu).transpose:=by
        simp[O,Matrix.mul_assoc]
    _ = 1:=by rw[horth bv,Matrix.mul_one,hbu']
 refine⟨O,hO,Subtype.ext ?_⟩
 change(hA bv*(hA bu).transpose).mulVec u.1=v.1;rw[←mulVec_mulVec]
 have h1:(hA bu).transpose.mulVec u.1=Pi.single i0 1:=by
  have hcol:u.1=(hA bu).mulVec (Pi.single i0 1):=by
    funext r
    have:=congrFun (congrArg WithLp.ofLp hbu) r
    simpa[hA,toE,mulVec,dotProduct,Pi.single_apply] using this.symm
  rw[hcol,mulVec_mulVec,horth bu,one_mulVec]
 rw[h1]
 funext r
 have:=congrFun (congrArg WithLp.ofLp hbv) r
 simpa[hA,toE,mulVec,dotProduct,Pi.single_apply] using this
private def gb (n:ℕ)(x:Fin n→ℝ):ENNReal :=ENNReal.ofReal (Real.exp (- ∑ i:Fin n,(x i)^2))
private lemma lg:∀ n:ℕ,∫⁻ x:Fin n→ℝ,gb n x=ENNReal.ofReal ((sqrt Real.pi)^n)
 | 0=>by
   change ∫⁻ _:Fin 0→ℝ,gb 0 _ ∂(Measure.pi fun _=>(volume:Measure ℝ))=_
   simp[gb]
 | m+1=>by
   have h1d:∫⁻ t:ℝ,ENNReal.ofReal (Real.exp (-t^2)) =
       ENNReal.ofReal (sqrt Real.pi):=by
     have hint:Integrable (fun t:ℝ=>Real.exp (-t^2)):=by
       simpa using integrable_exp_neg_mul_sq (zero_lt_one' ℝ)
     rw[←ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t=>(exp_pos _).le)]
     congr 1
     simpa using integral_gaussian (1:ℝ)
   let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (m+1)=>ℝ) 0
   have hmp:=MeasureTheory.volume_preserving_piFinSuccAbove (fun _:Fin (m+1)=>ℝ) 0
   rw[←hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
   have hsplit:∀ p:ℝ×(Fin m→ℝ),gb (m+1) (e.symm p) =
         ENNReal.ofReal (Real.exp (-p.1^2))*gb m p.2:=fun⟨t,y⟩=>by
     simp only[e,gb,Fin.sum_univ_succ,MeasurableEquiv.piFinSuccAbove_symm_apply,
       Fin.insertNthEquiv_apply,Fin.insertNth_zero,neg_add,exp_add,
       ENNReal.ofReal_mul (exp_pos _).le]
     refine congrArg (ENNReal.ofReal (Real.exp (-t^2)) * ·) ?_
     exact congrArg (fun r=>ENNReal.ofReal (Real.exp (-r))) (sum_congr rfl fun i _=>by
       simp only[Fin.cons_succ];rfl)
   have hm1:Measurable (fun t:ℝ=>ENNReal.ofReal (Real.exp (-t^2))) :=
     ENNReal.measurable_ofReal.comp (continuous_exp.comp
       ((continuous_id:Continuous fun t:ℝ=>t).pow 2).neg).measurable
   have hmG:Measurable (gb m) :=ENNReal.measurable_ofReal.comp (continuous_exp.comp
       (continuous_finsetSum _ fun i _=>(continuous_apply i).pow 2).neg).measurable
   have hm2:Measurable (fun p:ℝ×(Fin m→ℝ) =>
       ENNReal.ofReal (Real.exp (-p.1^2))*gb m p.2) :=
     (hm1.comp measurable_fst).mul (hmG.comp measurable_snd)
   have hA:∫⁻ a,gb (m+1) (e.symm a)∂volume =
       ∫⁻ p:ℝ×(Fin m→ℝ),ENNReal.ofReal (Real.exp (-p.1^2))*gb m p.2 ∂volume :=
     lintegral_congr hsplit
   change ∫⁻ a,gb (m+1) (e.symm a)∂volume=_;rw[hA]
   change ∫⁻ p:ℝ×(Fin m→ℝ),_ ∂((volume:Measure ℝ).prod (volume:Measure (Fin m→ℝ)))=_
   rw[lintegral_prod _ hm2.aemeasurable]
   have hstep:∀ t:ℝ,∫⁻ y:Fin m→ℝ,ENNReal.ofReal (Real.exp (-t^2))*gb m y =
       ENNReal.ofReal (Real.exp (-t^2))*ENNReal.ofReal ((sqrt Real.pi)^m) :=
     fun t=>(lintegral_const_mul _ hmG).trans (by rw[lg m])
   calc ∫⁻ t:ℝ,∫⁻ y:Fin m→ℝ,ENNReal.ofReal (Real.exp (-t^2))*gb m y
       = ∫⁻ t:ℝ,ENNReal.ofReal (Real.exp (-t^2)) *
          ENNReal.ofReal ((sqrt Real.pi)^m):=lintegral_congr hstep
     _ = ENNReal.ofReal ((sqrt Real.pi)^(m+1)):=by
         rw[lintegral_mul_const _ hm1,h1d,←ENNReal.ofReal_mul (sqrt_nonneg _),pow_succ']
private def gc (n:ℕ):Measure (Fin n→ℝ) :=
 (ENNReal.ofReal ((sqrt Real.pi)^n))⁻¹ • (volume.withDensity (gb n))
private lemma isp (n:ℕ):IsProbabilityMeasure (gc n):=by
 refine⟨?_⟩
 have hpos:0<(sqrt Real.pi)^n:=pow_pos (sqrt_pos.mpr pi_pos) n
 simp only[gc,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
  Measure.restrict_univ,lg]
 exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
private lemma vo {n:ℕ}(O:Matrix (Fin n) (Fin n) ℝ)(hO:O.transpose*O=1) :
  Measure.map O.mulVec (volume:Measure (Fin n→ℝ))=volume:=by
 have hdet : |O.det| = 1:=by
  have hd:=congrArg Matrix.det hO;rw[det_mul,det_transpose,det_one,←sq] at hd
  exact sq_eq_one_iff.mp hd |>.elim (fun h=>by simp[h]) (fun h=>by simp[h])
 have hdne:(Matrix.toLin' O).det≠0:=by
  rw[LinearMap.det_toLin'];intro h0;rw[h0,abs_zero] at hdet;norm_num at hdet
 have hinv:O.transpose.mulVec∘O.mulVec=id:=by
  funext x;simp[mulVec_mulVec,hO]
 have hm:Measurable (O.mulVec:(Fin n→ℝ)→(Fin n→ℝ)):=(cj O).measurable
 ext s hs
 rw[Measure.map_apply hm hs]
 have hA:=Measure.addHaar_preimage_linearMap (μ := (volume:Measure (Fin n→ℝ)))
  (f:=Matrix.toLin' O) hdne s
 rw[LinearMap.det_toLin',abs_inv,hdet,inv_one,ENNReal.ofReal_one,one_mul] at hA;exact hA
private lemma go {n:ℕ}(O:Matrix (Fin n) (Fin n) ℝ)
  (hO:O.transpose*O=1):Measure.map O.mulVec (gc n)=gc n:=by
 have hA:Measurable (O.mulVec:(Fin n→ℝ)→(Fin n→ℝ)):=(cj O).measurable
 ext s hs
 simp only[gc,Measure.map_apply hA hs,Measure.smul_apply,smul_eq_mul,
  withDensity_apply _ hs,withDensity_apply _ (hA hs)]
 congr 1
 have h1:∫⁻ x in s,gb n x ∂volume =
   ∫⁻ x in s,gb n x ∂(Measure.map O.mulVec volume):=by rw[vo O hO]
 rw[h1,setLIntegral_map hs (by
  unfold gb
  exact ENNReal.measurable_ofReal.comp
   (continuous_exp.comp (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).pow 2).neg).measurable) hA]
 refine lintegral_congr fun x => ?_
 simp only[gb,oa O hO]
private def rb {n:ℕ}(hn:1≤n)(x:Fin n→ℝ):Sph n :=
 if h:∑ i:Fin n,(x i)^2=0 then sph hn
 else⟨fun i=>(sqrt (∑ k:Fin n,(x k)^2))⁻¹ * x i,by
  have hpos:0<∑ k:Fin n,(x k)^2 :=lt_of_le_of_ne (sum_nonneg fun k _=>sq_nonneg _) (Ne.symm h)
  have h1:∑ i:Fin n,((sqrt (∑ k:Fin n,(x k)^2))⁻¹ * x i)^2 =
    ((sqrt (∑ k:Fin n,(x k)^2))^2)⁻¹ * ∑ i:Fin n,(x i)^2:=by
   simp_rw[mul_pow,inv_pow,←mul_sum]
  rw[h1,sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']⟩
private lemma rv {n:ℕ}(hn:1≤n){x:Fin n→ℝ}(h:∑ i:Fin n,(x i)^2≠0) :
  (rb hn x).1=fun i=>(sqrt (∑ k:Fin n,(x k)^2))⁻¹ * x i:=by
 have hd:rb hn x=⟨fun i=>(sqrt (∑ k:Fin n,(x k)^2))⁻¹ * x i,by
   have hpos:0<∑ k:Fin n,(x k)^2 :=lt_of_le_of_ne (sum_nonneg fun k _=>sq_nonneg _) (Ne.symm h)
   have h1:∑ i:Fin n,((sqrt (∑ k:Fin n,(x k)^2))⁻¹ * x i)^2 =
     ((sqrt (∑ k:Fin n,(x k)^2))^2)⁻¹ * ∑ i:Fin n,(x i)^2:=by
    simp_rw[mul_pow,inv_pow,←mul_sum]
   rw[h1,sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']⟩:=dif_neg h
 exact congrArg Subtype.val hd
private lemma c3 {n:ℕ}(hn:1≤n) : ContinuousOn (rb hn) {x:Fin n→ℝ | x≠0}:=by
 have hne:∀ x:Fin n→ℝ,x≠0→∑ k:Fin n,(x k)^2≠0:=fun x hx h0=>by
  apply hx;funext i
  exact sq_eq_zero_iff.mp
   ((Finset.sum_eq_zero_iff_of_nonneg fun k _=>sq_nonneg _).mp h0 i (mem_univ i))
 have hcont:ContinuousOn
   (fun x:Fin n→ℝ=>fun i:Fin n=>(sqrt (∑ k:Fin n,(x k)^2))⁻¹ * x i)
   {x:Fin n→ℝ | x≠0}:=by
  refine continuousOn_pi.mpr fun i=>ContinuousOn.mul ?_ (continuous_apply i).continuousOn
  refine ContinuousOn.inv₀
   (continuous_sqrt.comp (continuous_finsetSum _ fun k _ =>
    (continuous_apply k).pow 2)).continuousOn fun x hx => ?_
  exact(sqrt_pos.mpr (lt_of_le_of_ne (sum_nonneg fun _ _=>sq_nonneg _) (Ne.symm (hne x hx)))).ne'
 intro x hx
 have heq:∀ y∈({x:Fin n→ℝ | x≠0}:Set (Fin n→ℝ)),
   (rb hn y).1=fun i=>(sqrt (∑ k:Fin n,(y k)^2))⁻¹ * y i:=fun y hy=>by
  exact rv hn (hne y hy)
 have h1:Tendsto (fun y=>(rb hn y).1)
   (nhdsWithin x {x:Fin n→ℝ | x≠0}) (nhds (rb hn x).1):=by
  have hc:ContinuousWithinAt (fun y=>(rb hn y).1) {x | x≠0} x :=
   (hcont x hx).congr (fun y hy=>heq y hy) (heq x hx)
  exact hc
 exact tendsto_subtype_rng.mpr h1
private lemma mr {n:ℕ}(hn:1≤n):Measurable (rb hn):=by
 let g:(Fin n→ℝ)→(Fin n→ℝ):=fun x =>
  if ∑ k:Fin n,(x k)^2=0 then(sph hn).1
  else fun i=>(sqrt (∑ k:Fin n,(x k)^2))⁻¹ * x i
 have hg:Measurable g :=Measurable.ite
   (measurableSet_eq_fun (Finset.measurable_sum _ fun k _=>(measurable_pi_apply k).pow_const 2)
    measurable_const)
   measurable_const
   (measurable_pi_lambda _ fun i =>((continuous_sqrt.measurable.comp
     (Finset.measurable_sum _ fun k _=>(measurable_pi_apply k).pow_const 2)).inv).mul
     (measurable_pi_apply i))
 have hval:∀ x,(rb hn x).1=g x:=fun x=>by
  by_cases h:∑ k:Fin n,(x k)^2=0 <;> simp[rb,g,h]
 have hfg:(fun x=>(rb hn x).1)=g:=funext hval
 exact Measurable.subtype_mk (hfg.symm▸hg)
private def sp {n:ℕ}(hn:1≤n):Measure (Sph n) :=Measure.map (rb hn) (gc n)
private lemma ib {n:ℕ}(hn:1≤n):IsProbabilityMeasure (sp hn) :=
 have _:=isp n
 Measure.isProbabilityMeasure_map (mr hn).aemeasurable
private lemma so {n:ℕ}(hn:1≤n) (O:Matrix (Fin n) (Fin n) ℝ) (hO:O.transpose*O=1) :
   Measure.map (sa O hO) (sp hn)=sp hn:=by
 have hmO:Measurable (O.mulVec:(Fin n→ℝ)→(Fin n→ℝ)):=(cj O).measurable
 have hcomp:sa O hO∘rb hn =ᵐ[gc n] rb hn∘O.mulVec:=by
   have h0:gc n ({0}:Set (Fin n→ℝ))=0:=by
     have hv0:(volume:Measure (Fin n→ℝ)) ({0})=0:=by
       have hsub:({0}:Set (Fin n→ℝ))=univ.pi fun _:Fin n=>({0}:Set ℝ):=by
        ext x;simp[funext_iff]
       rw[hsub]
       change(Measure.pi fun _:Fin n=>(volume:Measure ℝ)) _=0
       rw[Measure.pi_pi];exact Finset.prod_eq_zero (mem_univ ⟨0,hn⟩) Real.volume_singleton
     have hw0:(volume.withDensity (gb n)) ({0})=0:=by
       rw[withDensity_apply _ (measurableSet_singleton 0),Measure.restrict_eq_zero.mpr hv0,
        lintegral_zero_measure]
     simp[gc,hw0]
   filter_upwards [compl_mem_ae_iff.mpr h0] with x (hx:x≠0)
   have hsum:∑ k:Fin n,(x k)^2≠0:=fun hs =>
     hx (funext fun i=>sq_eq_zero_iff.mp
       ((Finset.sum_eq_zero_iff_of_nonneg fun _ _=>sq_nonneg _).mp hs i (mem_univ i)))
   have hA:∑ k:Fin n,(O.mulVec x k)^2≠0:=by rwa[oa O hO]
   apply Subtype.ext
   change O.mulVec (rb hn x).1=(rb hn (O.mulVec x)).1;rw[rv hn hsum,rv hn hA];simp only[oa O hO]
   exact mulVec_smul O (sqrt (∑ k:Fin n,(x k)^2))⁻¹ x
 calc Measure.map (sa O hO) (sp hn)
     = Measure.map (sa O hO∘rb hn) (gc n) :=Measure.map_map (cs O hO).measurable (mr hn)
   _ = Measure.map (rb hn∘O.mulVec) (gc n):=Measure.map_congr hcomp
   _ = Measure.map (rb hn) (Measure.map O.mulVec (gc n)) :=(Measure.map_map (mr hn) hmO).symm
   _ = sp hn:=by rw[go O hO];rfl
private lemma il {n:ℕ}(hn:1≤n) {E:Type} [NormedAddCommGroup E][NormedSpace ℝ E]
   (O:Matrix (Fin n) (Fin n) ℝ) (hO:O.transpose*O=1) (f:Sph n→E) :
   ∫ u,f (sa O hO u)∂(sp hn)=∫ u,f u ∂(sp hn):=by
 by_cases hf:AEStronglyMeasurable f (sp hn)
 · have h1:=integral_map (cs O hO).measurable.aemeasurable (by rwa[so hn O hO])
   rw[so hn O hO] at h1;exact h1.symm
 · have hinv:O*O.transpose=1:=mul_eq_one_comm.mpr hO
   have hf':¬ AEStronglyMeasurable (fun u=>f (sa O hO u)) (sp hn):=by
    intro h
    apply hf
    have h2:AEStronglyMeasurable (fun u=>f (sa O hO (sa O.transpose
      (by simpa using hinv) u))) (sp hn) :=
     h.comp_measurePreserving ⟨(cs O.transpose _).measurable,so hn O.transpose _⟩
    refine h2.congr (Eventually.of_forall fun u => ?_)
    refine congrArg f (Subtype.ext ?_)
    change O.mulVec (O.transpose.mulVec u.1)=u.1;rw[mulVec_mulVec,hinv,one_mulVec]
   rw[integral_non_aestronglyMeasurable hf',integral_non_aestronglyMeasurable hf]
private lemma s5 {n:ℕ}(hn:1≤n) : Measure.map sd (sp hn)=sp hn:=by
 have hO:(-1:Matrix (Fin n) (Fin n) ℝ).transpose*(-1)=1:=by simp
 have heq:(sd:Sph n→Sph n)=sa (-1) hO :=
  funext fun u=>Subtype.ext (by
   change -u.1=(-1:Matrix (Fin n) (Fin n) ℝ).mulVec u.1;rw[neg_mulVec,one_mulVec])
 rw[heq];exact so hn (-1) hO
private lemma sr {n:ℕ}(hn:1≤n) {U:Set (Sph n)}(hU:IsOpen U) (hne:U.Nonempty):0<sp hn U:=by
 rcases hne with ⟨u0,hu0⟩
 have hI:u0.1≠0:=fun h0=>by have:=u0.2;simp[h0] at this
 have hrad:rb hn u0.1=u0:=by
  apply Subtype.ext
  have hs:∑ k:Fin n,(u0.1 k)^2≠0:=by rw[u0.2];exact one_ne_zero
  have h2:∑ k:Fin n,(u0.1 k)^2=1:=u0.2;rw[rv hn hs,h2];simp
 let V:Set (Fin n→ℝ):={x | x≠0}∩rb hn ⁻¹' U
 have hE:IsOpen V:=(c3 hn).isOpen_inter_preimage isOpen_compl_singleton hU
 have hV:u0.1∈V:=⟨hI,by simpa[hrad] using hu0⟩
 obtain⟨ε,hε,hball⟩:=isOpen_iff.mp hE u0.1 hV;let B:=closedBall u0.1 (ε / 2)
 have hBV:B⊆rb hn ⁻¹' U:=fun x hx =>(hball (Metric.closedBall_subset_ball (half_lt_self hε) hx)).2
 have hT:0<(volume:Measure (Fin n→ℝ)) B :=
  Metric.isOpen_ball.measure_pos volume ⟨u0.1,Metric.mem_ball_self (half_pos hε)⟩
   |>.trans_le (measure_mono Metric.ball_subset_closedBall)
 have hbound:∀ x∈B,ENNReal.ofReal (Real.exp (-(n:ℝ)*(1 + ε)^2))≤gb n x:=by
  intro x hx
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hxi:∀ i:Fin n,(x i)^2≤(1 + ε)^2:=fun i=>by
   have hd : |x i-u0.1 i| ≤ ε / 2:=by
    have hx':dist x u0.1 ≤ ε / 2:=mem_closedBall.mp hx
    have:=(dist_pi_le_iff (by positivity)).mp hx' i
    simpa[dist_eq] using this
   have h1:=sg u0 i;rw[abs_le] at hd h1;nlinarith
  have hsum:∑ i:Fin n,(x i)^2≤(n:ℝ)*(1 + ε)^2 :=
   (sum_le_sum fun i (_:i∈(Finset.univ:Finset (Fin n)))=>hxi i).trans (by simp)
  linarith
 have hgp:0<gc n (rb hn ⁻¹' U):=by
  refine lt_of_lt_of_le ?_ (measure_mono hBV)
  have hA:MeasurableSet B:=Metric.isClosed_closedBall.measurableSet
  simp only[gc,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hA]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
  have hle:ENNReal.ofReal (Real.exp (-(n:ℝ)*(1 + ε)^2))*volume B ≤
    ∫⁻ x in B,gb n x ∂volume :=
   (setLIntegral_const B _).symm.trans_le (setLIntegral_mono' hA hbound)
  exact((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' hT.ne').trans_le hle).ne'
 rwa[sp,Measure.map_apply (mr hn) hU.measurableSet]
private lemma eo0 {n:ℕ}(hn:1≤n) {α : Type}[TopologicalSpace α][T2Space α]
  {f g:Sph n → α}(hf:Continuous f) (hg:Continuous g) (h:f =ᵐ[sp hn] g) :
  ∀ u,f u=g u:=by
 intro u
 by_contra hne
 have hA:IsOpen {w:Sph n | f w≠g w}:=isOpen_ne_fun hf hg
 have hpos:=sr hn hA ⟨u,hne⟩
 have hzero:sp hn {w:Sph n | f w≠g w}=0:=ae_iff.mp h
 exact hpos.ne' hzero
private def ea {n:ℕ}(P:MvP (Fin n) ℂ)(u:Sph n):ℂ :=eval (fun i=>(u.1 i:ℂ)) P
private lemma ce {n:ℕ}(P:MvP (Fin n) ℂ) : Continuous (ea P):=by
 induction P using MvPolynomial.induction_on with
 | C c =>
   have h0:ea (C c)=fun _:Sph n=>c:=funext fun _=>eval_C c
   rw[h0];exact continuous_const
 | add p q hp hq =>
   have h0:ea (p+q)=fun u=>ea p u+ea q u :=funext fun _=>map_add _ p q
   rw[h0];exact hp.add hq
 | mul_X p i hp =>
   have h0:ea (p*X i)=fun u=>ea p u*(u.1 i:ℂ) :=funext fun _=>by simp only[ea,map_mul,eval_X]
   rw[h0];exact hp.mul (continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val))
private lemma ed {n:ℕ}(P Q:MvP (Fin n) ℂ)(u:Sph n) : ea (P+Q) u=ea P u+ea Q u:=map_add _ P Q
private lemma e8 {n:ℕ}(P Q:MvP (Fin n) ℂ)(u:Sph n) : ea (P-Q) u=ea P u-ea Q u:=map_sub _ P Q
private lemma em {n:ℕ}(P Q:MvP (Fin n) ℂ)(u:Sph n) : ea (P*Q) u=ea P u*ea Q u:=map_mul _ P Q
private lemma es {n:ℕ}(c:ℂ) (P:MvP (Fin n) ℂ)(u:Sph n) : ea (c•P) u=c*ea P u:=by
 simp[ea,Algebra.smul_def]
private lemma ek {n:ℕ}(i:Fin n)(u:Sph n) : ea (X i) u=(u.1 i:ℂ):=eval_X _
private lemma eva {n:ℕ}(c:ℂ)(u:Sph n) : ea (C c) u=c:=eval_C c
private lemma sta {n:ℕ}(P:MvP (Fin n) ℂ)(u:Sph n) :
   star (ea P u)=ea (MvPolynomial.map (starRingEnd ℂ) P) u:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[ea]
 | add p q hp hq=>simp[ed,hp,hq]
 | mul_X p i hp=>simp[em,ek,hp]
private def rSq (n:ℕ):MvP (Fin n) ℂ :=∑ i:Fin n,(X i:MvP (Fin n) ℂ)^2
private lemma rn (n:ℕ):(rSq n).IsHomogeneous 2 :=
 (hSub (Fin n) ℂ 2).sum_mem fun i _=>(isHomogeneous_X ℂ i).pow 2
private lemma er1 {n:ℕ}(u:Sph n):ea (rSq n) u=1:=by
 simp only[rSq,ea,map_sum,map_pow,eval_X];exact_mod_cast u.2
private def pdl {n:ℕ}(i:Fin n) : MvP (Fin n) ℂ →ₗ[ℂ] MvP (Fin n) ℂ :=(pderiv i).toLinearMap
private lemma wo {n:ℕ}(d:Fin n →₀ ℕ) : Finsupp.weight 1 d=d.sum fun _ k=>k:=by
 simp[Finsupp.weight_apply]
private lemma iu {n a:ℕ}{P:MvP (Fin n) ℂ}(hP:P.IsHomogeneous a)
  {d:Fin n →₀ ℕ}(hd:P.coeff d≠0):(d.sum fun _ k=>k)=a :=
 (wo d).symm.trans (hP hd)
private lemma isHomog_zero_eq_C {n:ℕ}{P:MvP (Fin n) ℂ}(hP:P.IsHomogeneous 0) : ∃ c:ℂ,P=C c:=by
 refine⟨P.coeff 0,?_⟩
 ext d
 by_cases hd:d=0
 · subst hd;simp
 · rw[coeff_C,if_neg (Ne.symm hd)]
   by_contra hne
   have h0:=iu hP hne
   obtain⟨i,hi⟩:∃ i:Fin n,d i≠0:=by
    by_contra hall;apply hd;ext i;by_contra hni;exact hall ⟨i,hni⟩
   have hle:d i≤d.sum fun _ k=>k :=
    single_le_sum (fun _ _=>Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
   omega
private lemma ec {n a:ℕ}{P:MvP (Fin n) ℂ}(hP:P.IsHomogeneous a) (c:ℂ) (x:Fin n→ℂ) :
  eval (c•x) P=c^a*eval x P:=by
 classical
 rw[eval_eq,eval_eq,mul_sum]
 refine sum_congr rfl fun d hd => ?_
 have hda:=iu hP (mem_support_iff.mp hd)
 simp only[Pi.smul_apply,smul_eq_mul,mul_pow,prod_mul_distrib]
 have hpow:∏ i∈d.support,c^d i=c^a:=by
  rw[Finset.prod_pow_eq_pow_sum,←hda];rfl
 rw[hpow];ring
private lemma pc0 {n:ℕ}(i j:Fin n) (P:MvP (Fin n) ℂ) : pdl i (pdl j P)=pdl j (pdl i P):=by
 classical
 ext d
 simp only[pdl,Derivation.coeFn_coe,coeff_pderiv,add_assoc]
 rw[add_comm (Finsupp.single j 1) (Finsupp.single i 1)]
 by_cases hij:i=j
 · subst hij;rfl
 · simp only[Finsupp.add_apply,Finsupp.single_apply,if_neg hij,if_neg (Ne.symm hij)]
   ring
private def lap (n:ℕ) : MvP (Fin n) ℂ →ₗ[ℂ] MvP (Fin n) ℂ :=∑ i:Fin n,(pdl i).comp (pdl i)
private lemma la {n:ℕ}(P:MvP (Fin n) ℂ) : lap n P=∑ i:Fin n,pderiv i (pderiv i P):=by
 simp[lap,pdl]
private lemma lp {n:ℕ}(i:Fin n) (P:MvP (Fin n) ℂ) : lap n (pderiv i P)=pderiv i (lap n P):=by
 simp only[la,map_sum]
 refine sum_congr rfl fun j _=>?_
 change pdl j (pdl j (pdl i P))=pdl i (pdl j (pdl j P));rw[pc0 j i,pc0 j i]
private lemma p4 {n a:ℕ}{P:MvP (Fin n) ℂ}
  (hP:P.IsHomogeneous (a+1)) (i:Fin n):(pderiv i P).IsHomogeneous a:=by
 classical
 rw[IsHomogeneous] at hP ⊢;intro d hd;rw[coeff_pderiv] at hd
 have hne:coeff (d+Finsupp.single i 1) P≠0:=fun h0=>by simp[h0] at hd
 have hd1:=iu hP hne
 rw[Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),Finsupp.sum_single_index rfl] at hd1
 rw[wo];omega
private lemma pj {n:ℕ}{P:MvP (Fin n) ℂ}(hP:P.IsHomogeneous 0) (i:Fin n):pderiv i P=0:=by
 rcases isHomog_zero_eq_C hP with ⟨c,rfl⟩;simp
private lemma li {n a:ℕ}{P:MvP (Fin n) ℂ}(hP:P.IsHomogeneous (a+2)):(lap n P).IsHomogeneous a :=
 by rw[la];exact(hSub (Fin n) ℂ a).sum_mem fun i _=>p4 (p4 hP i) i
private lemma lo {n a:ℕ}(ha:a<2) {P:MvP (Fin n) ℂ}(hP:P.IsHomogeneous a):lap n P=0:=by
 rw[la]
 refine sum_eq_zero fun i _=>?_
 rcases(show a=0∨a=1 by omega) with rfl | rfl
 · rw[pj hP,map_zero]
 · exact pj (p4 (a:=0) (by simpa using hP) i) i
private lemma eg {n a:ℕ}{P:MvP (Fin n) ℂ}
  (hP:P.IsHomogeneous a):∑ i:Fin n,X i*pderiv i P=(a:ℂ)•P:=by
 classical
 have hmon:∀(d:Fin n →₀ ℕ) (c:ℂ),(d.sum fun _ k=>k)=a →
   ∑ i:Fin n,X i*pderiv i (monomial d c)=(a:ℂ)•monomial d c:=fun d c hd=>by
  have hterm:∀ i:Fin n,X i*pderiv i (monomial d c)=(d i:ℂ)•monomial d c:=fun i=>by
   rw[pderiv_monomial]
   by_cases hi:d i=0
   · simp[hi]
   · rw[X,monomial_mul,one_mul,
      show Finsupp.single i 1+(d-Finsupp.single i 1)=d by
       ext j;by_cases h:j=i
       · subst h;simp;omega
       · simp[h]]
     rw[smul_monomial];congr 1;ring
  simp_rw[hterm,←Finset.sum_smul]
  congr 1
  have hA:∑ i:Fin n,d i=a:=by
   rw[←hd,Finsupp.sum]
   exact(Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
     Finsupp.notMem_support_iff.mp hi).symm
  exact_mod_cast hA
 conv_lhs=>rw[P.as_sum]
 conv_rhs=>rw[P.as_sum]
 simp_rw[map_sum,mul_sum,Finset.smul_sum];rw[sum_comm]
 exact sum_congr rfl fun d hd =>hmon d (P.coeff d) (iu hP (mem_support_iff.mp hd))
private lemma lx {n:ℕ}(i:Fin n) (P:MvP (Fin n) ℂ) : lap n (X i*P)=X i*lap n P+(2:ℂ)•pderiv i P:=by
 classical
 have hstep:∀ j:Fin n,pderiv j (pderiv j (X i*P)) =
    X i*pderiv j (pderiv j P)+if j=i then(2:ℂ)•pderiv i P else 0:=fun j=>by
  have h1:pderiv j (X i*P)=(if i=j then(1:MvP (Fin n) ℂ) else 0)*P +
     X i*pderiv j P:=by
    rw[Derivation.leibniz,pderiv_X];simp[Pi.single_apply,smul_eq_mul,add_comm]
  rw[h1,map_add]
  by_cases hji:j=i
  · subst hji
    rw[if_pos rfl,if_pos rfl,one_mul,Derivation.leibniz,pderiv_X]
    simp only[Pi.single_apply,if_true,smul_eq_mul,Algebra.smul_def,map_ofNat];ring
  · rw[if_neg (Ne.symm hji),if_neg hji,zero_mul,map_zero,zero_add,add_zero,
     Derivation.leibniz,pderiv_X]
    simp[Ne.symm hji]
 simp_rw[la,hstep,sum_add_distrib,←mul_sum,sum_ite_eq',mem_univ,ite_true]
private lemma lr {n a:ℕ}{P:MvP (Fin n) ℂ}(hP:P.IsHomogeneous a) :
   lap n (rSq n*P)=rSq n*lap n P+(2*((n:ℂ)+2*(a:ℂ)))•P:=by
 have hterm:∀ i:Fin n,lap n (X i^2*P) =
     X i^2*lap n P+(4:ℂ)•(X i*pderiv i P)+(2:ℂ)•P:=fun i=>by
   rw[sq,mul_assoc,lx,lx,Derivation.leibniz,pderiv_X]
   simp only[Pi.single_apply,if_true,smul_eq_mul,Algebra.smul_def,map_ofNat];ring
 have he:=eg hP;rw[Algebra.smul_def] at he
 calc lap n (rSq n*P)=∑ i:Fin n,lap n (X i^2*P):=by
       simp only[rSq,sum_mul,map_sum]
   _ = (∑ i:Fin n,X i^2)*lap n P+C 4*(∑ i:Fin n,X i*pderiv i P) +
        ∑ _i:Fin n,C 2*P:=by
       simp_rw[hterm,sum_add_distrib,←sum_mul,Algebra.smul_def,map_ofNat, ← mul_sum]
       simp only[Finset.sum_const,nsmul_eq_mul];ring
   _ = rSq n*lap n P+(2*((n:ℂ)+2*(a:ℂ)))•P:=by
       rw[rSq,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Algebra.smul_def]
       simp only[map_mul,map_add,map_ofNat,map_natCast];ring
private abbrev Ho (n a:ℕ):Submodule ℂ (MvP (Fin n) ℂ) :=
 MvPolynomial.homogeneousSubmodule (Fin n) ℂ a
private def Hb (n a:ℕ):Submodule ℂ (MvP (Fin n) ℂ) :=Ho n a ⊓ LinearMap.ker (lap n)
private lemma mo {n a:ℕ}{P:MvP (Fin n) ℂ} : P∈Hb n a↔P.IsHomogeneous a∧lap n P=0:=Iff.rfl
private lemma eh {n a:ℕ}{P:MvP (Fin n) ℂ}(hP:P.IsHomogeneous a) (u:Sph n) :
  ea P (sd u)=(-1:ℂ)^a*ea P u:=by
 have h1:(fun i:Fin n=>((sd u).1 i:ℂ))=(-1:ℂ)•fun i=>(u.1 i:ℂ):=by
  funext i;simp[sd]
 simp only[ea,h1,ec hP]
private lemma fh (n a:ℕ):FiniteDimensional ℂ (Ho n a) ∧Module.finrank ℂ (Ho n a)≤(a+1)^n:=by
 classical
 let S:Finset (Fin n →₀ ℕ) :=
  (Fintype.piFinset fun _:Fin n=>range (a+1)).image
    (fun f=>Finsupp.equivFunOnFinite.symm f) |>.filter fun d=>(d.sum fun _ k=>k)=a
 have hmemS:∀ d:Fin n →₀ ℕ,d∈S↔(d.sum fun _ k=>k)=a:=fun d=>by
  simp only[S,mem_filter,mem_image,Fintype.mem_piFinset,mem_range]
  refine⟨fun h=>h.2,fun h=>⟨⟨d,fun i => ?_,by simp⟩,h⟩⟩
  have hle:d i≤d.sum fun _ k=>k:=by
    by_cases hi:d i=0
    · omega
    · exact single_le_sum (fun _ _=>Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
  omega
 have hA:S.card≤(a+1)^n:=by
  calc S.card≤((Fintype.piFinset fun _:Fin n=>range (a+1)).image
        (fun f=>Finsupp.equivFunOnFinite.symm f)).card:=Finset.card_filter_le _ _
    _ ≤ (Fintype.piFinset fun _:Fin n=>range (a+1)).card:=Finset.card_image_le
    _ = (a+1)^n:=by simp[Fintype.card_piFinset]
 let φ : Ho n a →ₗ[ℂ] (S→ℂ) :=
  { toFun:=fun P d=>P.1.coeff d.1
    map_add':=fun P Q=>funext fun d=>coeff_add d.1 P.1 Q.1
    map_smul':=fun c P=>funext fun d=>by simp }
 have hinj:Function.Injective φ := by
  intro P Q hPQ
  apply Subtype.ext;ext d
  by_cases hd:(d.sum fun _ k=>k)=a
  · exact congrFun hPQ ⟨d,(hmemS d).mpr hd⟩
  · have hP0:P.1.coeff d=0:=by
      by_contra hne;exact hd (iu P.2 hne)
    have hQ0:Q.1.coeff d=0:=by
      by_contra hne;exact hd (iu Q.2 hne)
    rw[hP0,hQ0]
 have hfd:FiniteDimensional ℂ (Ho n a):=FiniteDimensional.of_injective φ hinj
 have hle:Module.finrank ℂ (Ho n a)≤S.card:=by
  simpa[Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hinj
 exact⟨hfd,hle.trans hA⟩
private instance instFinDimHomog (n a:ℕ):FiniteDimensional ℂ (Ho n a) :=(fh n a).1
private instance instFinDimHarm (n a:ℕ):FiniteDimensional ℂ (Hb n a) :=
 Submodule.finiteDimensional_inf_left _ _
private lemma fb (n a:ℕ):Module.finrank ℂ (Hb n a)≤(a+1)^n :=
 (Submodule.finrank_mono inf_le_left).trans (fh n a).2
private def fa {n:ℕ}(P Q:MvP (Fin n) ℂ):ℂ :=
 open Classical in
 ∑ d∈P.support,((∏ i:Fin n,(d i).factorial:ℕ):ℂ)*P.coeff d*star (Q.coeff d)
private lemma fs {n:ℕ}{P:MvP (Fin n) ℂ}(h:fa P P=0):P=0:=by
 classical
 have hre:=congrArg Complex.re h;simp only[fa,zero_re] at hre;rw[re_sum] at hre
 have hterm:∀ d:Fin n →₀ ℕ,(((∏ i:Fin n,(d i).factorial:ℕ):ℂ)*P.coeff d*star (P.coeff d)).re =
    ((∏ i:Fin n,(d i).factorial:ℕ):ℝ)*Complex.normSq (P.coeff d):=fun d=>by
  have h1:((∏ i:Fin n,(d i).factorial:ℕ):ℂ)*P.coeff d*star (P.coeff d) =
    ((((∏ i:Fin n,(d i).factorial:ℕ):ℝ)*Complex.normSq (P.coeff d):ℝ):ℂ):=by
   rw[mul_assoc,RCLike.star_def,mul_conj,←ofReal_natCast,←ofReal_mul]
  rw[h1,ofReal_re]
 simp_rw[hterm] at hre
 have hnn:∀ d∈P.support,
   0≤((∏ i:Fin n,(d i).factorial:ℕ):ℝ)*Complex.normSq (P.coeff d) :=
  fun d _=>mul_nonneg (cast_nonneg _) (Complex.normSq_nonneg _)
 ext d
 rw[coeff_zero]
 by_contra hne
 have h0:=(Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre d (mem_support_iff.mpr hne)
 have hA:(0:ℝ)<((∏ i:Fin n,(d i).factorial:ℕ):ℝ) :=
  cast_pos.mpr (Finset.prod_pos fun i _=>Nat.factorial_pos _)
 have hns:=(mul_eq_zero.mp h0).resolve_left hA.ne';exact hne (Complex.normSq_eq_zero.mp hns)
private lemma fr {n:ℕ}(P S:MvP (Fin n) ℂ) : fa P (rSq n*S)=fa (lap n P) S:=by
 classical
 have hI:∀ d:Fin n →₀ ℕ,(rSq n*S).coeff d =
     ∑ i:Fin n,if 2≤d i then S.coeff (d-Finsupp.single i 2) else 0:=fun d=>by
   simp only[rSq,sum_mul,coeff_sum]
   refine sum_congr rfl fun i _=>?_
   rw[X_pow_eq_monomial,coeff_monomial_mul']
   by_cases h:Finsupp.single i 2≤d
   · have h2:2≤d i:=by simpa using h i
     simp[h,h2]
   · have h2:¬ 2≤d i:=fun h2=>h fun j=>by
       by_cases hj:j=i
       · subst hj;simpa using h2
       · simp[Ne.symm hj]
     simp[h,h2]
 have hlap:∀ e:Fin n →₀ ℕ,(lap n P).coeff e =∑ i:Fin n,((e i+2:ℕ):ℂ)*((e i+1:ℕ):ℂ) *
       P.coeff (e+Finsupp.single i 2):=fun e=>by
   simp only[la,coeff_sum]
   refine sum_congr rfl fun i _=>?_
   rw[coeff_pderiv,coeff_pderiv,add_assoc,show Finsupp.single i 1+Finsupp.single i 1 =
     Finsupp.single i 2 from(Finsupp.single_add i 1 1).symm]
   simp only[Finsupp.add_apply,Finsupp.single_eq_same];push_cast;ring
 simp only[fa,hI,star_sum,mul_sum];rw[sum_comm]
 have hlhs':∀ i:Fin n,(∑ d∈P.support,((∏ k:Fin n,(d k).factorial:ℕ):ℂ)*P.coeff d *
         star (if 2≤d i then S.coeff (d-Finsupp.single i 2) else 0)) =
     ∑ e∈S.support,((∏ k:Fin n,(e k).factorial:ℕ):ℂ) *
         (((e i+2:ℕ):ℂ)*((e i+1:ℕ):ℂ)*P.coeff (e+Finsupp.single i 2)) *
         star (S.coeff e):=fun i=>by
   have hE:∀ e:Fin n →₀ ℕ,((∏ k:Fin n,(e k+Finsupp.single i 2 k).factorial:ℕ):ℂ) =
         ((∏ k:Fin n,(e k).factorial:ℕ):ℂ) *
          ((e i+2:ℕ):ℂ)*((e i+1:ℕ):ℂ):=fun e=>by
     rw[←Finset.mul_prod_erase Finset.univ _ (mem_univ i)]
     conv_rhs=>rw[←Finset.mul_prod_erase Finset.univ _ (mem_univ i)]
     have her:∏ k∈Finset.univ.erase i,(e k+Finsupp.single i 2 k).factorial =
         ∏ k∈Finset.univ.erase i,(e k).factorial :=
       prod_congr rfl fun k hk=>by
         rw[Finsupp.single_eq_of_ne (Finset.mem_erase.mp hk).1,add_zero]
     have hi:(e i+Finsupp.single i 2 i).factorial =
         (e i+2)*((e i+1)*(e i).factorial):=by
       rw[Finsupp.single_eq_same,Nat.factorial_succ (e i+1),Nat.factorial_succ (e i)]
     rw[her,hi];push_cast;ring
   let A:=P.support.filter fun d=>2≤d i∧d-Finsupp.single i 2∈S.support
   let B:=S.support.filter fun e=>e+Finsupp.single i 2∈P.support
   have hA:(∑ d∈P.support,((∏ k:Fin n,(d k).factorial:ℕ):ℂ)*P.coeff d *
         star (if 2≤d i then S.coeff (d-Finsupp.single i 2) else 0)) =
       ∑ d∈A,((∏ k:Fin n,(d k).factorial:ℕ):ℂ)*P.coeff d *
         star (S.coeff (d-Finsupp.single i 2)):=by
     rw[←Finset.sum_filter_of_ne (p:=fun d=>2≤d i∧d-Finsupp.single i 2∈S.support)]
     · exact sum_congr rfl fun d hd=>by simp[(mem_filter.mp hd).2.1]
     · intro d _ hne
       by_cases h2:2≤d i
       · refine⟨h2,mem_support_iff.mpr fun h0=>hne ?_⟩
         simp[h0]
       · exact absurd (by simp[if_neg h2]) hne
   have hB:(∑ e∈S.support,((∏ k:Fin n,(e k).factorial:ℕ):ℂ) *
         (((e i+2:ℕ):ℂ)*((e i+1:ℕ):ℂ)*P.coeff (e+Finsupp.single i 2)) *
         star (S.coeff e)) =
       ∑ e∈B,((∏ k:Fin n,(e k).factorial:ℕ):ℂ) *
         (((e i+2:ℕ):ℂ)*((e i+1:ℕ):ℂ)*P.coeff (e+Finsupp.single i 2)) *
         star (S.coeff e):=by
     rw[←Finset.sum_filter_of_ne (p:=fun e=>e+Finsupp.single i 2∈P.support)]
     intro e _ hne
     refine mem_support_iff.mpr fun h0=>hne ?_
     simp[h0]
   rw[hA,hB]
   refine Finset.sum_bij (fun d _=>d-Finsupp.single i 2) ?_ ?_ ?_ ?_
   · intro d hd
     rcases mem_filter.mp hd with ⟨hdP,h2,hdS⟩
     have hadd:d-Finsupp.single i 2+Finsupp.single i 2=d:=by
       ext k;by_cases hk:k=i
       · subst hk;simp;omega
       · simp[hk]
     exact mem_filter.mpr ⟨hdS,hadd.symm▸hdP⟩
   · intro d₁ hd₁ d₂ hd₂ heq
     have h1:=(mem_filter.mp hd₁).2.1;have h2:=(mem_filter.mp hd₂).2.1
     ext k
     have hk:=congrFun (congrArg DFunLike.coe heq) k
     by_cases hki:k=i
     · subst hki;simp at hk;omega
     · simpa[hki] using hk
   · intro e he
     rcases mem_filter.mp he with ⟨heS,heP⟩
     have hsub:e+Finsupp.single i 2-Finsupp.single i 2=e:=by
       ext k;by_cases hk:k=i <;> simp[hk]
     exact⟨e+Finsupp.single i 2,mem_filter.mpr ⟨heP,by simp,hsub.symm▸heS⟩,hsub⟩
   · intro d hd
     have h2:=(mem_filter.mp hd).2.1
     have hadd:d-Finsupp.single i 2+Finsupp.single i 2=d:=by
       ext k;by_cases hk:k=i
       · subst hk;simp;omega
       · simp[hk]
     let e0:Fin n →₀ ℕ:=d-Finsupp.single i 2
     change((∏ k:Fin n,(d k).factorial:ℕ):ℂ)*P.coeff d*star (S.coeff e0) =
       ((∏ k:Fin n,(e0 k).factorial:ℕ):ℂ) *(((e0 i+2:ℕ):ℂ)*((e0 i+1:ℕ):ℂ) *
          P.coeff (e0+Finsupp.single i 2))*star (S.coeff e0)
     have hpr:((∏ k:Fin n,(d k).factorial:ℕ):ℂ) =((∏ k:Fin n,(e0 k).factorial:ℕ):ℂ) *
          ((e0 i+2:ℕ):ℂ)*((e0 i+1:ℕ):ℂ):=by
       rw[←hE e0]
       refine congrArg (fun m:ℕ=>(m:ℂ)) (prod_congr rfl fun k _=>?_)
       exact congrArg factorial (by rw[←Finsupp.add_apply,hadd])
     rw[hpr,show e0+Finsupp.single i 2=d from hadd];ring
 simp_rw[hlhs'];rw[sum_comm]
 calc ∑ e∈S.support,∑ i:Fin n,((∏ k:Fin n,(e k).factorial:ℕ):ℂ) *
         (((e i+2:ℕ):ℂ)*((e i+1:ℕ):ℂ)*P.coeff (e+Finsupp.single i 2)) *
         star (S.coeff e)
     = ∑ e∈S.support,
         ((∏ k:Fin n,(e k).factorial:ℕ):ℂ)*(lap n P).coeff e*star (S.coeff e) :=
       sum_congr rfl fun e _=>by rw[hlap e,mul_sum,sum_mul]
   _ = ∑ e∈(lap n P).support∪S.support,
         ((∏ k:Fin n,(e k).factorial:ℕ):ℂ)*(lap n P).coeff e*star (S.coeff e) :=
       Finset.sum_subset (Finset.subset_union_right (s₁:=(lap n P).support) (s₂:=S.support)) fun e
         _ he=>by rw[notMem_support_iff.mp he,star_zero,mul_zero]
   _ = ∑ e∈(lap n P).support,
         ((∏ k:Fin n,(e k).factorial:ℕ):ℂ)*(lap n P).coeff e*star (S.coeff e) :=
       (Finset.sum_subset (Finset.subset_union_left (s₁:=(lap n P).support) (s₂:=S.support)) fun e
         _ he=>by rw[notMem_support_iff.mp he,mul_zero,zero_mul]).symm
private lemma hfs {n b:ℕ}{P:MvP (Fin n) ℂ}(hP:P.IsHomogeneous (b+2)) :
   ∃ Q R:MvP (Fin n) ℂ,Q∈Hb n (b+2)∧R.IsHomogeneous b ∧
     P=Q+rSq n*R:=by
 by_cases hn:n=0
 · subst hn
   refine⟨P,0,⟨hP,by simp[la]⟩,isHomogeneous_zero _ _ _,by simp⟩
 · let T:Ho n b →ₗ[ℂ] Ho n b :=
     { toFun:=fun S=>⟨lap n (rSq n*S.1),li (by simpa[add_comm 2 b] using(rn n).mul S.2)⟩
       map_add':=fun S1 S2=>Subtype.ext (by simp[mul_add,map_add])
       map_smul':=fun c S=>Subtype.ext (by simp[map_smul]) }
   have hinj:Function.Injective T:=by
     rw[←LinearMap.ker_eq_bot,eq_bot_iff];intro S hS
     have h0:lap n (rSq n*S.1)=0:=congrArg Subtype.val hS
     have hf:fa (rSq n*S.1) (rSq n*S.1)=0:=by
       rw[fr,h0];simp[fa]
     have hrs:rSq n*S.1=0:=fs hf
     have hrne:rSq n≠0:=by
       let i0:Fin n:=⟨0,Nat.pos_of_ne_zero hn⟩;intro hr0
       have hc:=congrArg (coeff (Finsupp.single i0 2)) hr0
       simp only[rSq,coeff_sum,X_pow_eq_monomial,coeff_monomial,coeff_zero] at hc
       have:(∑ i:Fin n,if Finsupp.single i 2=Finsupp.single i0 2 then(1:ℂ) else 0)=1:=by
        have heq:∀ i:Fin n,Finsupp.single i 2=Finsupp.single i0 2↔i=i0:=fun i =>
         ⟨fun h=>by
          by_contra hne
          have:=congrFun (congrArg DFunLike.coe h) i
          simp[hne] at this,fun h=>h▸rfl⟩
        simp[heq]
       rw[this] at hc;exact one_ne_zero hc
     exact Subtype.ext ((mul_eq_zero.mp hrs).resolve_left hrne)
   have hsurj:Function.Surjective T:=LinearMap.injective_iff_surjective.mp hinj
   obtain⟨R,hR⟩:=hsurj ⟨lap n P,li hP⟩;have hA:lap n (rSq n*R.1)=lap n P:=congrArg Subtype.val hR
   refine⟨P-rSq n*R.1,R.1,⟨?_,?_⟩,R.2,by ring⟩
   · exact hP.sub (by simpa[add_comm 2 b] using(rn n).mul R.2)
   · change lap n (P-rSq n*R.1)=0;rw[map_sub,hA,sub_self]
private lemma hh0 {n:ℕ}:∀(a:ℕ) {P:MvP (Fin n) ℂ},P.IsHomogeneous a →∃ f:ℕ→MvP (Fin n) ℂ,
     (∀ k,f k∈Hb n k) ∧
     (∀ k,a<k→f k=0) ∧
     (∀ k,¬(2∣a+k)→f k=0) ∧
     (∀ u:Sph n,ea P u=∑ k∈range (a+1),ea (f k) u):=by
 intro a
 induction a using Nat.strong_induction_on with
 | h a ih =>
   intro P hP
   by_cases ha:a<2
   · refine⟨fun k=>if k=a then P else 0,fun k => ?_,fun k hk=>if_neg hk.ne',
       fun k hnd=>if_neg fun hka=>hnd ⟨a,by omega⟩,fun u => ?_⟩
     · by_cases hka:k=a
       · subst hka;simp[mo,hP,lo ha hP]
       · simp[hka,(Hb n k).zero_mem]
     · have hite:∀ k,ea (if k=a then P else 0) u=if k=a then ea P u else 0 :=
         fun k=>by split_ifs <;> simp[ea]
       simp[hite]
   · obtain⟨b,rfl⟩:∃ b,a=b+2:=⟨a-2,by omega⟩
     obtain⟨Q,R,hQ,hR,rfl⟩:=hfs hP
     obtain⟨g,hgH,hgtop,hgpar,hgev⟩:=ih b (by omega) hR
     refine⟨fun k=>if k=b+2 then Q else g k,fun k => ?_,fun k hk => ?_,fun k hnd => ?_,fun u => ?_⟩
     · by_cases hk:k=b+2
       · subst hk;simpa using hQ
       · simpa[hk] using hgH k
     · dsimp only;rw[if_neg hk.ne'];exact hgtop k (by omega)
     · have hne:k≠b+2:=fun h=>hnd (by subst h;exact⟨b+2,by omega⟩)
       dsimp only;rw[if_neg hne];exact hgpar k fun⟨m,hm⟩=>hnd ⟨m+1,by omega⟩
     · rw[ed,em,er1,one_mul,hgev u]
       have h1:ea (if b+1=b+2 then Q else g (b+1)) u=0:=by
         rw[if_neg (by omega),hgtop (b+1) (by omega)];exact map_zero _
       have h2:∑ k∈range (b+1),ea (if k=b+2 then Q else g k) u =
           ∑ k∈range (b+1),ea (g k) u :=
         sum_congr rfl fun k hk=>by
           rw[if_neg (by have:=mem_range.mp hk;omega)]
       calc ea Q u+∑ k∈range (b+1),ea (g k) u
           = (∑ k∈range (b+1),ea (if k=b+2 then Q else g k) u +
              ea (if b+1=b+2 then Q else g (b+1)) u) +
              ea (if b+2=b+2 then Q else g (b+2)) u:=by
             rw[h2,h1,add_zero,if_pos rfl,add_comm]
         _ = ∑ k∈range (b+2+1),ea (if k=b+2 then Q else g k) u:=by
             rw[←sum_range_succ,←sum_range_succ]
private lemma mj {n:ℕ}{P:MvP (Fin n) ℂ}(h:∀ x:Fin n→ℝ,eval (fun i=>(x i:ℂ)) P=0):P=0:=by
 classical
 have hA:∀{Q:MvP (Fin n) ℂ},
    (∀ x:Fin n→ℝ,eval (fun i=>(x i:ℂ)) Q=0) →
    ∀(i:Fin n) (x:Fin n→ℝ),
      eval (fun k=>(x k:ℂ)) (pderiv i Q)=0:=by
  intro Q hQ i x
  have hd:∀ R:MvP (Fin n) ℂ,
      HasDerivAt (fun t:ℝ=>eval
         (fun k=>((Function.update x i t k:ℝ):ℂ)) R)
        (eval (fun k=>(x k:ℂ)) (pderiv i R)) (x i):=fun R=>by
    induction R using MvPolynomial.induction_on with
    | C c=>simpa only[eval_C,pderiv_C,map_zero] using hasDerivAt_const (x i) c
    | add p q hp hq =>
      simp only[map_add];exact HasDerivAt.add hp hq
    | mul_X p j hp =>
      simp only[map_mul,eval_X,Derivation.leibniz,pderiv_X,Pi.single_apply,smul_eq_mul]
      by_cases hji:j=i
      · subst hji
        have ht:HasDerivAt (fun t:ℝ=>((Function.update x j t j:ℝ):ℂ)) 1 (x j):=by
         have h:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 (x j):=by
          simpa using(hasDerivAt_id (x j)).ofReal_comp
         exact h.congr_of_eventuallyEq (Eventually.of_forall fun t=>by simp)
        exact(hp.mul ht).congr_deriv (by simp[Function.update_self];ring)
      · have ht:HasDerivAt (fun t:ℝ=>((Function.update x i t j:ℝ):ℂ)) 0 (x i):=by
         simpa only[Function.update_of_ne hji] using hasDerivAt_const (x i) (x j:ℂ)
        exact(hp.mul ht).congr_deriv (by rw[if_neg hji];simp;ring)
  have h1:=hd Q
  have h2:HasDerivAt (fun _:ℝ=>(0:ℂ)) 0 (x i):=hasDerivAt_const (x i) 0
  have heq:(fun t:ℝ=>eval
      (fun k=>((Function.update x i t k:ℝ):ℂ)) Q)=fun _=>0 :=
    funext fun t=>hQ _
  rw[heq] at h1;exact h1.unique h2
 have hE:∀(m:ℕ) (Q:MvP (Fin n) ℂ),
    (∀ x:Fin n→ℝ,eval (fun i=>(x i:ℂ)) Q=0) →
    ∀ d:Fin n →₀ ℕ,(d.sum fun _ k=>k)=m→Q.coeff d=0:=by
  intro m
  induction m with
  | zero =>
    intro Q hQ d hd
    have hd0:d=0:=by
      ext i;by_contra hi
      have hle:d i≤d.sum fun _ k=>k :=
        single_le_sum (fun _ _=>Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
      have hpos:1≤d i:=Nat.pos_of_ne_zero hi;omega
    subst hd0
    have:=hQ 0
    simpa[←constantCoeff_eq,eval_eq] using this
  | succ m ih =>
    intro Q hQ d hd
    obtain⟨i,hi⟩:∃ i:Fin n,1≤d i:=by
      by_contra hall
      have:(d.sum fun _ k=>k)=0 :=
        sum_eq_zero fun i _=>Nat.lt_one_iff.mp (not_le.mp (not_exists.mp hall i))
      omega
    let e:Fin n →₀ ℕ:=d-Finsupp.single i 1
    have hed:e+Finsupp.single i 1=d:=by
      ext k;by_cases hk:k=i
      · subst hk;simp[e];omega
      · simp[e,hk]
    have hem:(e.sum fun _ k=>k)=m:=by
      have:(d.sum fun _ k=>k)=(e.sum fun _ k=>k)+1:=by
        rw[←hed,Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),Finsupp.sum_single_index rfl]
      omega
    have h0:=ih (pderiv i Q) (hA hQ i) e hem;rw[coeff_pderiv,hed] at h0
    have hne:((e i+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact(mul_eq_zero.mp h0).resolve_right (by exact_mod_cast Nat.succ_ne_zero (e i))
 ext d
 exact hE (d.sum fun _ k=>k) P h d rfl
private lemma hez {n a:ℕ}(hn:1≤n) {P:MvP (Fin n) ℂ}
   (hP:P.IsHomogeneous a) (h:∀ u:Sph n,ea P u=0):P=0:=by
 by_cases ha:a=0
 · subst ha
   rcases isHomog_zero_eq_C hP with ⟨c,rfl⟩
   have:=h (sph hn)
   rw[eva] at this;simp[this]
 · refine mj fun x => ?_
   by_cases hx:x=0
   · subst hx
     have h1:(fun i:Fin n=>(((0:Fin n→ℝ) i):ℂ))=(0:ℂ)•fun _=>(0:ℂ):=by
      funext _;simp
     rw[h1,ec hP,zero_pow ha,zero_mul]
   · have hpos:0<∑ i:Fin n,(x i)^2:=by
      by_contra hle
      have h0:=le_antisymm (not_lt.mp hle) (sum_nonneg fun i _=>sq_nonneg _)
      exact hx (funext fun i=>sq_eq_zero_iff.mp
       ((Finset.sum_eq_zero_iff_of_nonneg fun _ _=>sq_nonneg _).mp h0 i (mem_univ i)))
     let r:=sqrt (∑ i:Fin n,(x i)^2);have hr:0<r:=sqrt_pos.mpr hpos
     let u:Sph n:=⟨fun i=>r⁻¹ * x i,by
      have h1:∑ i:Fin n,(r⁻¹ * x i)^2=(r^2)⁻¹ * ∑ i:Fin n,(x i)^2:=by
       simp_rw[mul_pow,inv_pow,←mul_sum]
      rw[h1,sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']⟩
     have hx':(fun i:Fin n=>(x i:ℂ))=(r:ℂ)•fun i=>(u.1 i:ℂ):=by
      funext i
      have:x i=r*(r⁻¹ * x i):=by rw[←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
      simpa[u] using congrArg (Complex.ofReal:ℝ→ℂ) this
     rw[hx',ec hP];change(r:ℂ)^a*ea P u=0;rw[h u,mul_zero]
private lemma hoe {a:ℕ}(ha:2≤a) {P:MvP (Fin 1) ℂ}(hP:P∈Hb 1 a):P=0:=by
 classical
 rcases hP with ⟨hPh,hPl⟩
 ext d
 rw[coeff_zero]
 by_cases hd:d=Finsupp.single 0 a
 · subst hd
   have hc:=congrArg (coeff (Finsupp.single 0 (a-2))) hPl
   rw[la,Fin.sum_univ_one,coeff_pderiv,coeff_pderiv,coeff_zero] at hc
   have hadd:Finsupp.single (0:Fin 1) (a-2)+Finsupp.single 0 1+Finsupp.single 0 1 =
      Finsupp.single 0 a:=by
    refine Finsupp.ext fun i => ?_;fin_cases i;simp;omega
   rw[hadd] at hc;simp only[Finsupp.add_apply,Finsupp.single_apply,if_true] at hc
   have h1:((a-2+1:ℕ):ℂ)+1≠0:=by exact_mod_cast (show a-2+1+1≠0 by omega)
   have h2:((a-2:ℕ):ℂ)+1≠0:=by exact_mod_cast (show a-2+1≠0 by omega)
   exact(mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right h2)).resolve_right h1
 · by_contra hne
   have hdeg:(d.sum fun _ k=>k)=a:=iu hPh hne
   apply hd;refine Finsupp.ext fun i => ?_;fin_cases i
   simp only[Finsupp.single_apply]
   have hsum1:(d.sum fun _ k=>k)=d 0:=by
    rw[Finsupp.sum]
    by_cases h0:d 0=0
    · have hs:d.support = ∅ := by ext j;fin_cases j;simp[h0]
      rw[hs,sum_empty,h0]
    · have hs:d.support={0}:=by
       ext j;fin_cases j
       simp only[Finsupp.mem_support_iff,Finset.mem_singleton]
       exact⟨fun _=>rfl,fun _=>h0⟩
      rw[hs,sum_singleton]
   exact hsum1.symm.trans hdeg
private lemma ep {n a:ℕ}(ha:1≤a) {P:MvP (Fin n) ℂ}
  (hP:P.IsHomogeneous a) (hne:P≠0):∃ i:Fin n,pderiv i P≠0:=by
 by_contra hall
 have h0:∀ i:Fin n,pderiv i P=0:=fun i=>by
  by_contra hi;exact hall ⟨i,hi⟩
 have he:=eg hP;simp only[h0,mul_zero,sum_const_zero] at he
 have hA:(a:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 exact hne ((smul_eq_zero.mp he.symm).resolve_left hA)
private lemma pmh {n a:ℕ}{P:MvP (Fin n) ℂ}(hP:P∈Hb n (a+1)) (i:Fin n):pderiv i P∈Hb n a :=
 mo.mpr ⟨p4 hP.1 i,by rw[lp,hP.2,map_zero]⟩
private lemma Xm {n:ℕ}{P:MvP (Fin n) ℂ}(hP:P∈Hb n 0) (i:Fin n):X i*P∈Hb n 1 :=
 ⟨by simpa using(isHomogeneous_X ℂ i).mul hP.1,
  show lap n (X i*P)=0 by
   rw[lx,hP.2,pj hP.1,mul_zero,smul_zero,add_zero]⟩
private def h7 (n a:ℕ)(i:Fin n) (P:MvP (Fin n) ℂ) : MvP (Fin n) ℂ :=
 if a=0 then X i*P
 else X i*P-(((n:ℂ)+2*(a:ℂ)-2)⁻¹)•(rSq n*pderiv i P)
private lemma hdn {n a:ℕ}(hn:1≤n)(ha:1≤a) : (n:ℂ)+2*(a:ℂ)-2≠0:=by
 have hpos:(0:ℝ)<(n:ℝ)+2*(a:ℝ)-2:=by
  have:(1:ℝ)≤n:=Nat.one_le_cast.mpr hn
  have:(1:ℝ)≤a:=Nat.one_le_cast.mpr ha
  linarith
 exact_mod_cast hpos.ne'
private lemma pm {n a:ℕ}{P:MvP (Fin n) ℂ}(hP:P∈Hb n a) (i:Fin n):pderiv i P∈Hb n (a-1):=by
 cases a with
 | zero=>rw[pj hP.1 i];exact(Hb n 0).zero_mem
 | succ a=>exact pmh hP i
private lemma h5 {n a:ℕ}(hn:1≤n) {P:MvP (Fin n) ℂ}
   (hP:P∈Hb n a) (i:Fin n):h7 n a i P∈Hb n (a+1):=by
 rcases a with _ | b
 · simpa[h7] using Xm hP i
 · have hdne:=hdn hn (Nat.succ_pos b)
   have hpd:pderiv i P∈Hb n b:=pmh hP i;simp only[h7,Nat.succ_ne_zero,if_false]
   refine⟨?_,?_⟩
   · have h1:(X i*P).IsHomogeneous (b+2):=by
      simpa[add_comm 1 (b+1)] using(isHomogeneous_X ℂ i).mul hP.1
     have h2:(rSq n*pderiv i P).IsHomogeneous (b+2):=by
      simpa[add_comm 2 b] using(rn n).mul hpd.1
     exact(hSub (Fin n) ℂ (b+2)).sub_mem h1 ((hSub (Fin n) ℂ (b+2)).smul_mem _ h2)
   · change lap n _=0
     rw[map_sub,lx,hP.2,mul_zero,zero_add,map_smul,lr hpd.1,hpd.2,mul_zero,zero_add,smul_smul]
     have hA:((n:ℂ)+2*((b+1:ℕ):ℂ)-2)⁻¹ *
       (2*((n:ℂ)+2*(b:ℂ)))=2:=by
      have heq:(n:ℂ)+2*(b:ℂ)=(n:ℂ)+2*((b+1:ℕ):ℂ)-2:=by
       push_cast;ring
      rw[heq,mul_left_comm,inv_mul_cancel₀ hdne,mul_one]
     rw[hA,sub_self]
private lemma ee {n a:ℕ}{P:MvP (Fin n) ℂ}(i:Fin n) (u:Sph n) : (u.1 i:ℂ)*ea P u=ea (h7 n a i P) u +
   if a=0 then 0 else((n:ℂ)+2*(a:ℂ)-2)⁻¹ * ea (pderiv i P) u:=by
 by_cases ha:a=0
 · simp[h7,ha,em,ek]
 · simp[h7,ha,e8,em,es,ek,er1]
private def an {n:ℕ}(i j:Fin n) (P:MvP (Fin n) ℂ) : MvP (Fin n) ℂ :=X i*pderiv j P-X j*pderiv i P
private lemma ac {n a:ℕ}{P:MvP (Fin n) ℂ}(hP:P.IsHomogeneous a) :
  ∑ i:Fin n,∑ j:Fin n,an i j (an i j P) =
    (2:ℂ)•(rSq n*lap n P)-(2*((a:ℂ)*((a:ℂ)+(n:ℂ)-2)))•P:=by
 classical
 have hterm:∀ i j:Fin n,an i j (an i j P) =
    X i^2*pderiv j (pderiv j P)+X j^2*pderiv i (pderiv i P) -
     (2:ℂ)•(X i*X j*pderiv i (pderiv j P)) -
     X i*pderiv i P-X j*pderiv j P +
     (if i=j then(2:ℂ)•(X i*pderiv i P) else 0):=fun i j=>by
  by_cases hij:i=j
  · subst hij;simp only[an,sub_self,map_zero,if_true,Algebra.smul_def,map_ofNat];ring
  · have hcomm:pderiv j (pderiv i P)=pderiv i (pderiv j P):=pc0 j i P
    have h1:pderiv j (X i*pderiv j P)=X i*pderiv j (pderiv j P):=by
     rw[Derivation.leibniz,pderiv_X];simp[hij]
    have h2:pderiv j (X j*pderiv i P)=pderiv i P+X j*pderiv i (pderiv j P):=by
     rw[Derivation.leibniz,pderiv_X,hcomm];simp[smul_eq_mul,add_comm]
    have h3:pderiv i (X i*pderiv j P)=pderiv j P+X i*pderiv i (pderiv j P):=by
     rw[Derivation.leibniz,pderiv_X];simp[smul_eq_mul,add_comm]
    have h4:pderiv i (X j*pderiv i P)=X j*pderiv i (pderiv i P):=by
     rw[Derivation.leibniz,pderiv_X];simp[Ne.symm hij]
    simp only[an,map_sub,h1,h2,h3,h4,if_neg hij,Algebra.smul_def,map_ofNat];ring
 have hA:∑ i:Fin n,∑ j:Fin n,X i*X j*pderiv i (pderiv j P) =
    ((a:ℂ)*((a:ℂ)-1))•P:=by
  rcases a with _ | b
  · have h0:∀ j,pderiv j P=0:=pj hP
    simp[h0]
  · have h1:∀ j:Fin n,∑ i:Fin n,X i*X j*pderiv i (pderiv j P) =
      X j*((b:ℂ)•pderiv j P):=fun j=>by
     rw[←eg (p4 hP j),mul_sum]
     exact sum_congr rfl fun i _=>by ring
    rw[sum_comm]
    have h1':∀ j:Fin n,X j*((b:ℂ)•pderiv j P)=C (b:ℂ)*(X j*pderiv j P) :=
     fun j=>by rw[Algebra.smul_def,algebraMap_eq];ring
    simp_rw[h1,h1'];rw[←mul_sum];have he:=eg hP;rw[Algebra.smul_def] at he;rw[he]
    rw[Algebra.smul_def,←mul_assoc]
    have hC:C (b:ℂ)*(algebraMap ℂ (MvP (Fin n) ℂ)) ((b+1:ℕ):ℂ) =(algebraMap ℂ (MvP (Fin n) ℂ))
       (((b+1:ℕ):ℂ)*(((b+1:ℕ):ℂ)-1)):=by
     change C (b:ℂ)*C ((b+1:ℕ):ℂ)=C _;rw[←map_mul];congr 1;push_cast;ring
    rw[hC]
 have hE:=eg hP;simp_rw[hterm]
 have hs1:∑ i:Fin n,∑ j:Fin n,X i^2*pderiv j (pderiv j P)=rSq n*lap n P:=by
  simp_rw[←mul_sum,←la,←sum_mul,rSq]
 have hs2:∑ i:Fin n,∑ j:Fin n,X j^2*pderiv i (pderiv i P)=rSq n*lap n P:=by
  rw[sum_comm];exact hs1
 have hs3:∑ i:Fin n,∑ j:Fin n,X i*pderiv i P=(n:ℂ)•((a:ℂ)•P):=by
  rw[sum_comm];simp only[hE,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw[←Nat.cast_smul_eq_nsmul ℂ n]
 have hs4:∑ i:Fin n,∑ j:Fin n,X j*pderiv j P=(n:ℂ)•((a:ℂ)•P):=by
  rw[sum_comm];exact hs3
 have hs5:∑ i:Fin n,∑ j:Fin n,
    (if i=j then(2:ℂ)•(X i*pderiv i P) else 0)=(2:ℂ)•((a:ℂ)•P):=by
  simp only[sum_ite_eq,mem_univ,ite_true,←Finset.smul_sum,hE]
 simp only[sum_add_distrib,sum_sub_distrib,←Finset.smul_sum,hs1,hs2,hA,hs3,hs4,hs5]
 have hsm:∀(c:ℂ) (Q:MvP (Fin n) ℂ),c•Q=C c*Q :=fun _ _=>by rw[Algebra.smul_def,algebraMap_eq]
 simp only[hsm,map_mul,map_add,map_sub,map_one,map_ofNat,map_natCast];ring
private def cf (n a:ℕ):ℝ :=(a:ℝ)*((a:ℝ)+(n:ℝ)-2)
private lemma cu {n a:ℕ}(hn:1≤n)(h:¬(n=1∧2≤a)) : 0≤cf n a:=by
 by_cases hn2:2≤n
 · refine mul_nonneg (cast_nonneg a) ?_
   have h1:(2:ℝ)≤(n:ℝ):=Nat.ofNat_le_cast.mpr hn2;have h2:(0:ℝ)≤(a:ℝ):=cast_nonneg a
   linarith[h1,h2]
 · have hn1:n=1:=by omega
   have ha:a=0∨a=1:=by by_contra hc;exact h ⟨hn1,by omega⟩
   rcases ha with rfl | rfl <;> norm_num [cf,hn1]
private lemma ct {n:ℕ}(hn:2≤n):StrictMono (cf n):=by
 intro a b hab
 have hn':(2:ℝ)≤n:=by exact_mod_cast hn
 have hab':(a:ℝ)<b:=cast_lt.mpr hab;have ha':(0:ℝ)≤a:=cast_nonneg a;simp only[cf];nlinarith
private lemma ef {n a:ℕ}{P:MvP (Fin n) ℂ}(hP:P∈Hb n a) (u:Sph n) :
  -(1/2:ℂ)*∑ i:Fin n,∑ j:Fin n,ea (an i j (an i j P)) u =
   (cf n a:ℂ)*ea P u:=by
 have hlp:lap n P=0:=hP.2;have hc:=ac hP.1;rw[hlp,mul_zero,smul_zero,zero_sub] at hc
 have hev:=congrArg (fun Q=>ea Q u) hc
 have hrhs:ea (-((2*((a:ℂ)*((a:ℂ)+(n:ℂ)-2)))•P)) u =
   -(2*((a:ℂ)*((a:ℂ)+(n:ℂ)-2)))*ea P u:=by
  simp only[ea,map_neg,Algebra.smul_def,map_mul,algebraMap_eq,eval_C,neg_mul]
 have hlhs:ea (∑ i:Fin n,∑ j:Fin n,an i j (an i j P)) u =
   ∑ i:Fin n,∑ j:Fin n,ea (an i j (an i j P)) u:=by
  simp only[ea,map_sum]
 rw[hlhs,hrhs] at hev;rw[hev]
 simp only[cf,ofReal_mul,ofReal_sub,ofReal_add,ofReal_natCast,Complex.ofReal_ofNat];ring
private def pu {n:ℕ}(i j:Fin n)(t:ℝ):Matrix (Fin n) (Fin n) ℝ :=
 if i=j then 1
 else 1+(cos t-1)•(Matrix.single i i 1+Matrix.single j j 1) +
  sin t•(Matrix.single j i 1-Matrix.single i j 1)
private lemma ps {n:ℕ}(i j:Fin n)(hij:i≠j)(t:ℝ)(x:Fin n→ℝ)(k:Fin n) : (pu i j t).mulVec x k =
     if k=i then cos t*x i-sin t*x j
     else if k=j then sin t*x i+cos t*x j
     else x k:=by
 have hsingle:∀(a b:Fin n),(Matrix.single a b (1:ℝ)).mulVec x k =
     if k=a then x b else 0:=fun a b=>by
   simp only[mulVec,dotProduct,Matrix.single_apply,ite_mul,one_mul,zero_mul]
   by_cases h:a=k
   · subst h;simp
   · simp[h,Ne.symm h]
 simp only[pu,if_neg hij,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,
   Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hsingle]
 by_cases hki:k=i
 · subst hki;simp[hij];ring
 · by_cases hkj:k=j
   · subst hkj;simp[Ne.symm hij];ring
   · simp[hki,hkj]
private lemma pv {n:ℕ}(i j:Fin n)(t:ℝ) : (pu i j t).transpose*pu i j t=1:=by
 by_cases hij:i=j
 · simp[pu,hij]
 · have hsum:∀ x y:Fin n→ℝ,
     dotProduct ((pu i j t).mulVec x) ((pu i j t).mulVec y)=dotProduct x y:=by
    intro x y;simp only[dotProduct]
    rw[←Finset.add_sum_erase Finset.univ _ (mem_univ i),
     ← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨(Ne.symm hij),mem_univ j⟩)]
    conv_rhs =>
     rw[←Finset.add_sum_erase Finset.univ _ (mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
       (Finset.mem_erase.mpr ⟨(Ne.symm hij),mem_univ j⟩)]
    have hA:∑ k∈(Finset.univ.erase i).erase j,(pu i j t).mulVec x k*(pu i j t).mulVec y k =
      ∑ k∈(Finset.univ.erase i).erase j,x k*y k :=
     sum_congr rfl fun k hk=>by
      have hkj:=(Finset.mem_erase.mp hk).1
      have hki:=(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1;simp[ps i j hij,hki,hkj]
    rw[hA,ps i j hij t x i,ps i j hij t y i,ps i j hij t x j,ps i j hij t y j]
    simp only[if_true,if_neg (Ne.symm hij)];have hcs:=Real.sin_sq_add_cos_sq t
    linear_combination (x i*y i+x j*y j)*hcs
   ext r s
   have hrs:=hsum (Pi.single r 1) (Pi.single s 1)
   rw[dotProduct_mulVec,←vecMul_transpose,←dotProduct_mulVec,←dotProduct_mulVec,
    mulVec_mulVec] at hrs
   simpa[mulVec,dotProduct,Pi.single_apply,Matrix.one_apply,eq_comm] using hrs
private lemma he2 {n:ℕ}(i j:Fin n)(hij:i≠j) (P:MvP (Fin n) ℂ) (u:Sph n) (t:ℝ) :
   HasDerivAt (fun s:ℝ=>ea P (sa (pu i j s) (pv i j s) u))
     (ea (an i j P) (sa (pu i j t) (pv i j t) u)) t:=by
 let w:ℝ→Sph n:=fun s=>sa (pu i j s) (pv i j s) u
 have hA:∀ k:Fin n,HasDerivAt (fun s:ℝ=>((w s).1 k:ℂ))
     (if k=i then -((w t).1 j:ℂ) else if k=j then((w t).1 i:ℂ) else 0) t:=fun k=>by
   have hfn:(fun s:ℝ=>(w s).1 k)=fun s:ℝ =>
       if k=i then cos s*u.1 i-sin s*u.1 j
       else if k=j then sin s*u.1 i+cos s*u.1 j
       else u.1 k:=funext fun s=>ps i j hij s u.1 k
   have hwi:(w t).1 i=cos t*u.1 i-sin t*u.1 j:=by
     have:=ps i j hij t u.1 i;rw[if_pos rfl] at this;exact this
   have hwj:(w t).1 j=sin t*u.1 i+cos t*u.1 j:=by
     have:=ps i j hij t u.1 j
     rw[if_neg (Ne.symm hij),if_pos rfl] at this;exact this
   by_cases hki:k=i
   · subst hki
     have hr:HasDerivAt (fun s:ℝ=>(w s).1 k) (-(w t).1 j) t:=by
       rw[hfn];simp only[if_true,hwj]
       have h1:=((hasDerivAt_cos t).mul_const (u.1 k)).sub ((hasDerivAt_sin t).mul_const (u.1 j))
       exact h1.congr_deriv (by ring)
     simpa using hr.ofReal_comp
   · by_cases hkj:k=j
     · subst hkj
       have hr:HasDerivAt (fun s:ℝ=>(w s).1 k) ((w t).1 i) t:=by
        rw[hfn];simp only[if_neg hki,if_true,hwi]
        have h1:=((hasDerivAt_sin t).mul_const (u.1 i)).add ((hasDerivAt_cos t).mul_const (u.1 k))
        exact h1.congr_deriv (by ring)
       simpa[hki] using hr.ofReal_comp
     · have hr:HasDerivAt (fun s:ℝ=>(w s).1 k) 0 t:=by
        rw[hfn];simpa[hki,hkj] using hasDerivAt_const t (u.1 k)
       simpa[hki,hkj] using hr.ofReal_comp
 induction P using MvPolynomial.induction_on with
 | C c =>
   have h0:ea (an i j (C c)) (w t)=0:=by simp[an,ea]
   have hf:(fun s=>ea (C c) (w s))=fun _=>c:=funext fun s=>eva c (w s)
   rw[hf,h0];exact hasDerivAt_const t c
 | add p q hp hq =>
   have hfn:(fun s=>ea (p+q) (w s))=fun s=>ea p (w s)+ea q (w s) :=funext fun s=>ed p q (w s)
   rw[hfn]
   exact(hp.add hq).congr_deriv (by simp[an,ed,e8,em];ring)
 | mul_X p k hp =>
   have hfn:(fun s=>ea (p*X k) (w s)) =
       fun s=>ea p (w s)*((w s).1 k:ℂ) :=
     funext fun s=>by rw[em,ek]
   rw[hfn]
   refine(hp.mul (hA k)).congr_deriv ?_
   simp only[an,Derivation.leibniz,pderiv_X,Pi.single_apply,smul_eq_mul,e8,ed,em,ek]
   have hI:∀ z:Sph n,ea (1:MvP (Fin n) ℂ) z=1 :=fun _=>map_one _
   have hE:∀ z:Sph n,ea (0:MvP (Fin n) ℂ) z=0 :=fun _=>map_zero _
   by_cases hki:k=i
   · subst hki;simp only[ite_true,if_neg hij,hI,hE];ring
   · by_cases hkj:k=j
     · subst hkj;simp only[if_neg hki,ite_true,hI,hE];ring
     · simp only[if_neg hki,if_neg hkj,hE];ring
private lemma eo {n:ℕ}(P:MvP (Fin n) ℂ) : ∃ M:ℝ,0≤M∧∀ u:Sph n,‖ea P u‖≤M:=by
 by_cases hn:n=0
 · refine⟨0,le_rfl,fun u => ?_⟩
   subst hn;have:=u.2;simp at this
 · obtain⟨u0,hu0⟩:=isCompact_univ.exists_isMaxOn ⟨sph (Nat.pos_of_ne_zero hn),trivial⟩
    (ce P).norm.continuousOn
   exact⟨‖ea P u0‖,norm_nonneg _,fun u=>hu0.2 trivial⟩
private lemma as {n:ℕ}(hn:1≤n)(i j:Fin n) (P Q:MvP (Fin n) ℂ) :
   ∫ u,ea (an i j P) u*star (ea Q u)∂(sp hn) =
    - ∫ u,ea P u*star (ea (an i j Q) u)∂(sp hn):=by
 have _:=ib hn
 by_cases hij:i=j
 · subst hij;simp[an,show ∀ u,ea (0:MvP (Fin n) ℂ) u=0 from fun _=>map_zero _]
 · let w:ℝ→Sph n→Sph n:=fun s u=>sa (pu i j s) (pv i j s) u
   have hw0:∀ u,w 0 u=u:=fun u=>Subtype.ext (by simp[w,sa,pu])
   obtain⟨MP,hMP0,hMP⟩:=eo P;obtain⟨MQ,hMQ0,hMQ⟩:=eo Q;obtain⟨MdP,hMdP0,hMdP⟩:=eo (an i j P)
   obtain⟨MdQ,hMdQ0,hMdQ⟩:=eo (an i j Q)
   let F:ℝ→Sph n→ℂ:=fun s u=>ea P (w s u)*star (ea Q (w s u))
   let F':ℝ→Sph n→ℂ:=fun s u =>ea (an i j P) (w s u)*star (ea Q (w s u)) +
     ea P (w s u)*star (ea (an i j Q) (w s u))
   have hderiv:∀ s u,HasDerivAt (fun r=>F r u) (F' s u) s:=fun s u=>by
    have hp:=he2 i j hij P u s
    have hq:HasDerivAt (fun r=>star (ea Q (w r u)))
      (star (ea (an i j Q) (w s u))) s:=by
     simpa[sta] using (he2 i j hij (MvPolynomial.map (starRingEnd ℂ) Q) u s).congr_deriv
       (by
        have hpd:∀ k:Fin n,MvPolynomial.map (starRingEnd ℂ) (pderiv k Q) =
          pderiv k (MvPolynomial.map (starRingEnd ℂ) Q):=fun k=>by
         classical
         ext d;simp[coeff_map,coeff_pderiv]
        have hmap:MvPolynomial.map (starRingEnd ℂ) (an i j Q) =
          an i j (MvPolynomial.map (starRingEnd ℂ) Q):=by
         simp only[an,map_sub,map_mul,map_X,hpd]
        rw[hmap])
    exact hp.mul hq
   have hbound:∀ s u,‖F' s u‖≤MdP*MQ+MP*MdQ:=fun s u =>(norm_add_le _ _).trans (add_le_add
     (by rw[norm_mul,norm_star];exact mul_le_mul (hMdP _) (hMQ _) (norm_nonneg _) hMdP0)
     (by rw[norm_mul,norm_star];exact mul_le_mul (hMP _) (hMdQ _) (norm_nonneg _) hMP0))
   have hE:∀ s,Integrable (F s) (sp hn):=fun s =>((ce P).comp (cs _ _)).mul
     ((ce Q).comp (cs _ _)).star |>.integrable_of_hasCompactSupport
     ((hcsK _))
   have hA:∀ s,AEStronglyMeasurable (F' s) (sp hn):=fun s =>(((ce (an i j P)).comp (cs _ _)).mul
     ((ce Q).comp (cs _ _)).star).add
     (((ce P).comp (cs _ _)).mul ((ce (an i j Q)).comp (cs _ _)).star)
     |>.aestronglyMeasurable
   have hdI:HasDerivAt (fun s=>∫ u,F s u ∂(sp hn))
     (∫ u,F' 0 u ∂(sp hn)) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 one_pos)
     (Eventually.of_forall fun s=>(hE s).aestronglyMeasurable)
     (hE 0) (hA 0)
     (Eventually.of_forall fun u s _=>hbound s u)
     (integrable_const _)
     (Eventually.of_forall fun u s _=>hderiv s u)).2
   have hconst:(fun s:ℝ=>∫ u,F s u ∂(sp hn)) =
     fun _=>∫ u,ea P u*star (ea Q u)∂(sp hn) :=
    funext fun s=>il hn (pu i j s) (pv i j s) (fun u=>ea P u*star (ea Q u))
   rw[hconst] at hdI;have h0:∫ u,F' 0 u ∂(sp hn)=0:=hdI.unique (hasDerivAt_const 0 _)
   have hint1:Integrable (fun u=>ea (an i j P) u*star (ea Q u)) (sp hn) :=
    ((ce _).mul (ce _).star).integrable_of_hasCompactSupport ((hcsK _))
   have hint2:Integrable (fun u=>ea P u*star (ea (an i j Q) u)) (sp hn) :=
    ((ce _).mul (ce _).star).integrable_of_hasCompactSupport ((hcsK _))
   simp only[F',hw0] at h0;rw[integral_add hint1 hint2] at h0;exact eq_neg_of_add_eq_zero_left h0
private lemma c9 {n:ℕ}(hn:1≤n) (P Q:MvP (Fin n) ℂ) :
  ∫ u,(-(1/2:ℂ)*∑ i:Fin n,∑ j:Fin n,ea (an i j (an i j P)) u) *star (ea Q u)∂(sp hn) =∫ u,ea P u *
    star (-(1/2:ℂ)*∑ i:Fin n,∑ j:Fin n,ea (an i j (an i j Q)) u)
    ∂(sp hn):=by
 have _:=ib hn
 have hI:∀ i j:Fin n,∫ u,ea (an i j (an i j P)) u*star (ea Q u)∂(sp hn) =
    ∫ u,ea P u*star (ea (an i j (an i j Q)) u)∂(sp hn) :=
  fun i j=>by rw[as,as,neg_neg]
 have hE:∀(i j:Fin n),
   Integrable (fun u=>ea (an i j (an i j P)) u*star (ea Q u))
    (sp hn):=fun i j =>
  ((ce _).mul (ce _).star).integrable_of_hasCompactSupport ((hcsK _))
 have hA:∀(i j:Fin n),
   Integrable (fun u=>ea P u*star (ea (an i j (an i j Q)) u))
    (sp hn):=fun i j =>
  ((ce _).mul (ce _).star).integrable_of_hasCompactSupport ((hcsK _))
 have hsum:∫ u,(∑ i:Fin n,∑ j:Fin n,ea (an i j (an i j P)) u*star (ea Q u))∂(sp hn) =
   ∫ u,(∑ i:Fin n,∑ j:Fin n,
    ea P u*star (ea (an i j (an i j Q)) u))∂(sp hn):=by
  rw[integral_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hE i j,
   integral_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hA i j]
  refine sum_congr rfl fun i _=>?_
  rw[integral_finsetSum _ fun j _=>hE i j,integral_finsetSum _ fun j _=>hA i j]
  exact sum_congr rfl fun j _=>hI i j
 have hL:(fun u=>(-(1/2:ℂ)*∑ i:Fin n,∑ j:Fin n,ea (an i j (an i j P)) u)*star (ea Q u)) =
   fun u => -(1/2:ℂ)*∑ i:Fin n,∑ j:Fin n,
    ea (an i j (an i j P)) u*star (ea Q u):=by
  funext u;simp[sum_mul,mul_assoc]
 have hR:(fun u=>ea P u*star (-(1/2:ℂ)*∑ i:Fin n,∑ j:Fin n,ea (an i j (an i j Q)) u)) =
   fun u => -(1/2:ℂ)*∑ i:Fin n,∑ j:Fin n,
    ea P u*star (ea (an i j (an i j Q)) u):=by
  funext u
  have hs:star (-(1/2:ℂ)) = -(1/2:ℂ):=by simp
  simp[mul_sum,mul_left_comm]
 rw[hL,hR,integral_const_mul,integral_const_mul,hsum]
private lemma ho0 {n a b:ℕ}(hn:1≤n)(hab:a≠b) {P Q:MvP (Fin n) ℂ}(hP:P∈Hb n a) (hQ:Q∈Hb n b) :
   ∫ u,ea P u*star (ea Q u)∂(sp hn)=0:=by
 by_cases hn2:2≤n
 · have hcs:=c9 hn P Q
   simp_rw[ef hP,ef hQ] at hcs
   have hL:(fun u=>((cf n a:ℂ)*ea P u)*star (ea Q u)) =
       fun u=>(cf n a:ℂ)*(ea P u*star (ea Q u)) :=
     funext fun _=>mul_assoc _ _ _
   have hR:(fun u=>ea P u*star ((cf n b:ℂ)*ea Q u)) =
       fun u=>(cf n b:ℂ)*(ea P u*star (ea Q u)) :=
     funext fun _=>by rw[star_mul',RCLike.star_def,conj_ofReal];ring
   rw[hL,hR,integral_const_mul,integral_const_mul] at hcs
   have hne:(cf n a:ℂ)-(cf n b:ℂ)≠0:=by
     have hA:cf n a≠cf n b:=(ct hn2).injective.ne hab
     exact sub_ne_zero.mpr (by exact_mod_cast hA)
   have hsub:((cf n a:ℂ)-(cf n b:ℂ)) *
       ∫ u,ea P u*star (ea Q u)∂(sp hn)=0:=by
     rw[sub_mul,sub_eq_zero];exact hcs
   exact(mul_eq_zero.mp hsub).resolve_left hne
 · have hn1:n=1:=by omega
   subst hn1
   by_cases ha2:2≤a
   · rw[hoe ha2 hP];simp[show ∀ u,ea (0:MvP (Fin 1) ℂ) u=0 from fun _=>map_zero _]
   · by_cases hb2:2≤b
     · rw[hoe hb2 hQ];simp[show ∀ u,ea (0:MvP (Fin 1) ℂ) u=0 from fun _=>map_zero _]
     · have hO:(-1:Matrix (Fin 1) (Fin 1) ℝ).transpose*(-1)=1:=by simp
       have hinv:=il (le_rfl:1≤1) (-1) hO (fun u=>ea P u*star (ea Q u))
       have hneg:∀ u:Sph 1,sa (-1) hO u=sd u :=
        fun u=>Subtype.ext (by change(-1:Matrix (Fin 1) (Fin 1) ℝ).mulVec u.1 = -u.1;rw[neg_mulVec,
          one_mulVec])
       have hodd:(-1:ℂ)^a*star ((-1:ℂ)^b) = -1:=by
        rcases(show(a=0∧b=1)∨(a=1∧b=0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
          norm_num
       have hlhs:(fun u=>ea P (sa (-1) hO u) *star (ea Q (sa (-1) hO u))) =
          fun u => -(ea P u*star (ea Q u)):=funext fun u=>by
        rw[hneg,eh hP.1,eh hQ.1,star_mul']
        calc ((-1:ℂ)^a*ea P u)*(star ((-1:ℂ)^b)*star (ea Q u))
            = ((-1:ℂ)^a*star ((-1:ℂ)^b))*(ea P u*star (ea Q u)):=by ring
          _ = -(ea P u*star (ea Q u)):=by rw[hodd,neg_one_mul]
       rw[hlhs,integral_neg] at hinv
       have h2:(2:ℂ)*∫ u,ea P u*star (ea Q u)∂(sp (le_rfl:1≤1))=0:=by
        rw[two_mul];exact add_eq_zero_iff_eq_neg.mpr hinv.symm
       exact(mul_eq_zero.mp h2).resolve_left two_ne_zero
private def po {n:ℕ}(O:Matrix (Fin n) (Fin n) ℝ) : MvP (Fin n) ℂ →ₐ[ℂ] MvP (Fin n) ℂ :=
 aeval fun i=>∑ k:Fin n,C (O i k:ℂ)*X k
private lemma ey {n:ℕ}(O:Matrix (Fin n) (Fin n) ℝ)
   (hO:O.transpose*O=1) (P:MvP (Fin n) ℂ) (u:Sph n) :
   ea (po O P) u=ea P (sa O hO u):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[po,ea]
 | add p q hp hq=>rw[map_add,ed,ed,hp,hq]
 | mul_X p i hp =>
   rw[map_mul,em,em,hp]
   congr 1
   simp[po,ea,sa,mulVec,dotProduct]
private lemma pde {n:ℕ}(O:Matrix (Fin n) (Fin n) ℝ) (P:MvP (Fin n) ℂ) (k:Fin n) :
   pderiv k (po O P)=∑ i:Fin n,C (O i k:ℂ)*po O (pderiv i P):=by
 classical
 induction P using MvPolynomial.induction_on with
 | C c=>simp[po]
 | add p q hp hq=>simp[map_add,hp,hq,mul_add,sum_add_distrib]
 | mul_X p j hp =>
 simp only[map_mul,Derivation.leibniz,hp,pderiv_X,Pi.single_apply,smul_eq_mul]
 have hxj:pderiv k (po O (X j))=C (O j k:ℂ):=by
   simp[po,map_sum,Derivation.leibniz,pderiv_X,Pi.single_apply]
 rw[hxj];simp_rw[map_add,map_mul,mul_add,sum_add_distrib,mul_sum]
 have h1:∑ i:Fin n,C (O i k:ℂ)*(po O p*po O (if j=i then 1 else 0)) =
    po O p*C (O j k:ℂ):=by
   have hite:∀ i:Fin n,C (O i k:ℂ)*(po O p*po O (if j=i then 1 else 0)) =
      if j=i then po O p*C (O j k:ℂ) else 0:=fun i=>by
    by_cases h:j=i
    · subst h;rw[if_pos rfl,if_pos rfl,map_one,mul_one,mul_comm]
    · rw[if_neg h,if_neg h,map_zero,mul_zero,mul_zero]
   simp_rw[hite,sum_ite_eq,mem_univ,ite_true]
 have h2:∑ i:Fin n,C (O i k:ℂ)*(po O (X j)*po O (pderiv i p)) =
    ∑ i:Fin n,po O (X j)*(C (O i k:ℂ)*po O (pderiv i p)) :=
   sum_congr rfl fun i _=>by
    rw[←mul_assoc,←mul_assoc,mul_comm (C (O i k:ℂ)) (po O (X j))]
 rw[h1,h2,add_comm]
private lemma p9 {n a:ℕ}(O:Matrix (Fin n) (Fin n) ℝ)
  (hO:O.transpose*O=1) {P:MvP (Fin n) ℂ}(hP:P∈Hb n a) :
  po O P∈Hb n a:=by
 classical
 have hlin:∀ i:Fin n,(∑ k:Fin n,C (O i k:ℂ)*(X k:MvP (Fin n) ℂ)).IsHomogeneous 1 :=
  fun i=>(hSub (Fin n) ℂ 1).sum_mem fun k _=>by
    simpa using(isHomogeneous_C (Fin n) (O i k:ℂ)).mul (isHomogeneous_X ℂ k)
 have hA:(po O P).IsHomogeneous a:=by
  rw[P.as_sum,map_sum]
  refine(hSub (Fin n) ℂ a).sum_mem fun d hd => ?_
  have hda:(d.sum fun _ k=>k)=a:=iu hP.1 (mem_support_iff.mp hd)
  rw[monomial_eq,map_mul,show po O (C (P.coeff d))=C (P.coeff d) from aeval_C _ _,
    Finsupp.prod,map_prod]
  have hpr:(∏ i∈d.support,po O (X i)^d i).IsHomogeneous (d.sum fun _ k=>k):=by
    have:∀ s:Finset (Fin n),
        (∏ i∈s,po O (X i)^d i).IsHomogeneous (∑ i∈s,d i):=fun s=>by
      induction s using Finset.induction_on with
      | empty=>simpa using isHomogeneous_one (Fin n) ℂ
      | insert i s hi ih =>
        rw[Finset.prod_insert hi,sum_insert hi]
        have hpi:(po O (X i)).IsHomogeneous 1:=by simpa[po] using hlin i
        simpa using(hpi.pow (d i)).mul ih
    exact this d.support
  rw[hda] at hpr;simpa using(isHomogeneous_C (Fin n) (P.coeff d)).mul hpr
 have hO':O*O.transpose=1:=mul_eq_one_comm.mpr hO
 have hlap:lap n (po O P)=po O (lap n P):=by
  simp only[la,pde];rw[map_sum]
  have hstep:∀ k:Fin n,pderiv k (∑ i:Fin n,C (O i k:ℂ)*po O (pderiv i P)) =
        ∑ i:Fin n,∑ j:Fin n,C ((O i k*O j k:ℝ):ℂ) *
         po O (pderiv j (pderiv i P)):=fun k=>by
    rw[map_sum]
    refine sum_congr rfl fun i _=>?_
    rw[Derivation.leibniz,pderiv_C,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,pde,mul_sum]
    refine sum_congr rfl fun j _=>?_
    rw[←mul_assoc,←map_mul,ofReal_mul]
  rw[sum_congr rfl fun k _=>hstep k]
  rw[sum_comm]
  refine sum_congr rfl fun i _=>?_
  rw[sum_comm]
  calc ∑ j:Fin n,∑ k:Fin n,C ((O i k*O j k:ℝ):ℂ) *
         po O (pderiv j (pderiv i P))
      = ∑ j:Fin n,C (((O*O.transpose) i j:ℝ):ℂ) *
         po O (pderiv j (pderiv i P)) :=
        sum_congr rfl fun j _=>by
         rw[←sum_mul,mul_apply]
         congr 1;rw[←map_sum];congr 1;simp[ofReal_sum]
    _ = po O (pderiv i (pderiv i P)):=by
        have hite:∀ j:Fin n,C (((O*O.transpose) i j:ℝ):ℂ) *po O (pderiv j (pderiv i P)) =
          if i=j then po O (pderiv j (pderiv i P)) else 0:=fun j=>by
         rw[hO',Matrix.one_apply]
         by_cases h:i=j <;> simp[h]
        simp_rw[hite,sum_ite_eq,mem_univ,ite_true]
 exact mo.mpr ⟨hA,by rw[hlap,hP.2,map_zero]⟩
private lemma h9 {n a:ℕ}(hn:1≤n) {P:MvP (Fin n) ℂ}(hP:P.IsHomogeneous a) (hne:P≠0) :
  0<∫ u,‖ea P u‖^2 ∂(sp hn):=by
 have _:=ib hn
 obtain⟨u0,hu0⟩:∃ u0:Sph n,ea P u0≠0:=by
  by_contra hall
  exact hne (hez hn hP fun u=>by by_contra hu;exact hall ⟨u,hu⟩)
 have hint:Integrable (fun u=>‖ea P u‖^2) (sp hn) :=
  ((ce P).norm.pow 2).integrable_of_hasCompactSupport ((hcsK _))
 by_contra hle
 have h0:∫ u,‖ea P u‖^2 ∂(sp hn)=0 :=
  le_antisymm (not_lt.mp hle) (integral_nonneg fun _=>sq_nonneg _)
 have hae:=(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _=>sq_nonneg _) hint).mp h0
 have hall:=eo0 hn ((ce P).norm.pow 2) continuous_const hae u0
 exact hu0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hall))
private lemma hp6 {n a:ℕ}(hn:1≤n) {P:MvP (Fin n) ℂ}(hP:P∈Hb n a) (u:Sph n) :
  ‖ea P u‖^2≤((a+1)^n:ℝ)*∫ w,‖ea P w‖^2 ∂(sp hn):=by
 classical
 have _:=ib hn
 let ip:Hb n a→Hb n a→ℂ:=fun x y => ∫ w,ea y.1 w*star (ea x.1 w)∂(sp hn)
 have hint:∀ x y:MvP (Fin n) ℂ,
    Integrable (fun w=>ea x w*star (ea y w)) (sp hn):=fun x y =>
  ((ce x).mul (ce y).star).integrable_of_hasCompactSupport ((hcsK _))
 have hA:∀ x:Hb n a,(ip x x).re=∫ w,‖ea x.1 w‖^2 ∂(sp hn):=fun x=>by
  have:∀ w,ea x.1 w*star (ea x.1 w)=((‖ea x.1 w‖^2:ℝ):ℂ) :=
    fun w=>by rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq]
  change(∫ w,ea x.1 w*star (ea x.1 w)∂(sp hn)).re=_
  simp_rw[this];rw[integral_complex_ofReal,ofReal_re]
 let d:=Module.finrank ℂ (Hb n a)
 have z1:∃ e:Fin d→Hb n a,(∀ α β : Fin d,ip (e α) (e β)=if α = β then 1 else 0) ∧
    (∀ x:Hb n a,x=∑ α : Fin d,ip (e α) x•e α):=by
  let b0:Module.Basis (Fin d) ℂ (Hb n a):=Module.finBasis ℂ (Hb n a)
  have hgs:∀ k:ℕ,(hk:k≤d) →∃ e:Fin k→Hb n a,(∀ α β : Fin k,ip (e α) (e β)=if α = β then 1 else 0) ∧
        (∀ j:Fin k,b0 ⟨j.1,lt_of_lt_of_le j.2 hk⟩∈Submodule.span ℂ (Set.range e)):=by
    intro k
    induction k with
    | zero=>exact fun _=>⟨Fin.elim0,fun α => Fin.elim0 α,fun j=>Fin.elim0 j⟩
    | succ k ih =>
      intro hk;obtain⟨e,he,hsp⟩:=ih (Nat.le_of_succ_le hk);let v:=b0 ⟨k,hk⟩
      let w:Hb n a:=v - ∑ α : Fin k,ip (e α) v•e α
      have hT:∀ β : Fin k,ip (e β) w=0:=fun β => by
        have h1:ip (e β) w=ip (e β) v - ∑ α : Fin k,ip (e α) v*ip (e β) (e α):=by
          have hval:∀ z:Sph n,ea w.1 z*star (ea (e β).1 z) =ea v.1 z*star (ea (e β).1 z) -
              ∑ α : Fin k,ip (e α) v*(ea (e α).1 z*star (ea (e β).1 z)):=by
            intro z
            have hwv:w.1=v.1 - ∑ α : Fin k,ip (e α) v•(e α).1:=by
             change v.1-(∑ α : Fin k,ip (e α) v•e α).1=_;rw[AddSubmonoidClass.coe_finsetSum];rfl
            rw[hwv,e8,sub_mul]
            congr 1
            rw[show ea (∑ α : Fin k,ip (e α) v•(e α).1) z =
              ∑ α : Fin k,ip (e α) v*ea (e α).1 z by
             simp only[ea,map_sum,Algebra.smul_def,map_mul,algebraMap_eq,eval_C],sum_mul]
            exact sum_congr rfl fun α _=>mul_assoc _ _ _
          change ∫ z,ea w.1 z*star (ea (e β).1 z)∂(sp hn)=_;simp_rw[hval]
          rw[integral_sub (hint _ _)
            (integrable_finsetSum _ fun α _=>(hint _ _).const_mul _),
            integral_finsetSum _ fun α _=>(hint _ _).const_mul _]
          simp only[ip,integral_const_mul]
        rw[h1];simp[he]
      have z4:w≠0:=by
        intro hw0
        have hv:v∈Submodule.span ℂ (Set.range e):=by
          rw[show v=∑ α : Fin k,ip (e α) v•e α from sub_eq_zero.mp hw0]
          exact Submodule.sum_mem _ fun α _ =>Submodule.smul_mem _ _ (subset_span ⟨α,rfl⟩)
        have hle:Submodule.span ℂ (b0 '' {i:Fin d | i.1<k+1}) ≤
            Submodule.span ℂ (Set.range e):=by
          rw[span_le];rintro _ ⟨i,hi,rfl⟩
          by_cases hik:i.1=k
          · have:i=⟨k,hk⟩:=Fin.ext hik;subst this;exact hv
          · exact hsp ⟨i.1,by have:i.1<k+1:=hi;omega⟩
        have z8:=Submodule.finrank_mono hle
        have hfr2:Module.finrank ℂ (Submodule.span ℂ (Set.range e))≤k :=
          (finrank_span_le_card (Set.range e)).trans (by
            have hc:(Set.range e).toFinset.card≤(Finset.univ:Finset (Fin k)).card:=by
             rw[Set.toFinset_range];exact Finset.card_image_le
            simpa using hc)
        let emb:Fin (k+1) ↪ Fin d:=Fin.castLEEmb hk
        have z9:b0 '' {i:Fin d | i.1<k+1}=Set.range (b0∘emb):=by
          ext x;simp only[Set.mem_image,Set.mem_ofPred_eq,Set.mem_range,Function.comp_apply]
          exact⟨fun⟨i,hi,hx⟩=>⟨⟨i.1,hi⟩,hx⟩,fun⟨j,hx⟩=>⟨emb j,j.2,hx⟩⟩
        rw[z9,finrank_span_eq_card (b0.linearIndependent.comp emb emb.injective),
          Fintype.card_fin] at z8
        omega
      have hI:0<(ip w w).re:=by
        rw[hA]
        exact h9 hn w.2.1 (fun h0=>z4 (Subtype.ext h0))
      let r:ℝ:=sqrt (ip w w).re;have hr:0<r:=sqrt_pos.mpr hI;let uk:Hb n a:=((r⁻¹ : ℝ):ℂ)•w
      have hZ:ip uk uk=1:=by
        have:∀ z,ea uk.1 z*star (ea uk.1 z) =
            (((r⁻¹)^2*‖ea w.1 z‖^2:ℝ):ℂ):=fun z=>by
          change ea (((r⁻¹ : ℝ):ℂ)•w.1) z*star (ea (((r⁻¹ : ℝ):ℂ)•w.1) z)=_
          rw[es,RCLike.star_def,mul_conj,Complex.normSq_mul,
            Complex.normSq_ofReal,normSq_eq_norm_sq,←sq]
        change ∫ z,ea uk.1 z*star (ea uk.1 z)∂(sp hn)=1;simp_rw[this]
        rw[integral_complex_ofReal,integral_const_mul,←hA,inv_pow,
          sq_sqrt hI.le,inv_mul_cancel₀ hI.ne',ofReal_one]
      let e':Fin (k+1)→Hb n a:=Fin.snoc e uk
      refine⟨e',fun α β => ?_,fun j => ?_⟩
      · refine Fin.lastCases ?_ (fun α0 => ?_) α <;> refine Fin.lastCases ?_ (fun β0 => ?_) β
        · simp[e',hZ]
        · have h0:ip uk (e β0)=0:=by
            have hconj:ip uk (e β0)=star (ip (e β0) uk):=by
             change ∫ w,_ ∂_=(starRingEnd ℂ) (∫ w,_ ∂_);rw[←integral_conj];congr 1;funext z
             simp only[←RCLike.star_def,star_mul',star_star,mul_comm]
            have hsm:ip (e β0) uk=((r⁻¹ : ℝ):ℂ)*ip (e β0) w:=by
             simp only[ip,←integral_const_mul];congr 1;funext z;change ea (((r⁻¹ : ℝ):ℂ)•w.1) z*_=_
             rw[es,mul_assoc]
            rw[hconj,hsm,hT β0,mul_zero,star_zero]
          simp[e',h0,(Fin.castSucc_lt_last β0).ne']
        · have hsm:ip (e α0) uk=((r⁻¹ : ℝ):ℂ)*ip (e α0) w:=by
            simp only[ip,←integral_const_mul];congr 1;funext z;change ea (((r⁻¹ : ℝ):ℂ)•w.1) z*_=_
            rw[es,mul_assoc]
          simp[e',hsm,hT α0,(Fin.castSucc_lt_last α0).ne]
        · simpa[e',Fin.castSucc_inj] using he α0 β0
      · refine Fin.lastCases ?_ (fun j0 => ?_) j
        · have hwu:w=(r:ℂ)•uk:=by
            simp only[uk,smul_smul,←ofReal_mul,mul_inv_cancel₀ hr.ne',ofReal_one,one_smul]
          have hv:v=(r:ℂ)•e' (Fin.last k) +
             ∑ α : Fin k,ip (e α) v•e' α.castSucc:=by
            simp only[e',Fin.snoc_last,Fin.snoc_castSucc,←hwu];simp[w]
          change v∈_;rw[hv]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (subset_span ⟨Fin.last k,rfl⟩))
            (Submodule.sum_mem _ fun α _ =>Submodule.smul_mem _ _ (subset_span ⟨α.castSucc,rfl⟩))
        · refine Submodule.span_mono ?_ (hsp j0)
          rintro _ ⟨α,rfl⟩;exact⟨α.castSucc,by simp[e']⟩
  obtain⟨e,he,hsp⟩:=hgs d le_rfl
  have hli:LinearIndependent ℂ e:=by
    rw[Fintype.linearIndependent_iff];intro c hc α
    have h0:ip (e α) (∑ β : Fin d,c β • e β)=0:=by rw[hc];simp[ip,ea]
    have hexp:ip (e α) (∑ β : Fin d,c β • e β)=∑ β : Fin d,c β * ip (e α) (e β):=by
      have hval:∀ z,ea (∑ β : Fin d,c β • e β).1 z*star (ea (e α).1 z) =
          ∑ β : Fin d,c β * (ea (e β).1 z*star (ea (e α).1 z)):=fun z=>by
        rw[AddSubmonoidClass.coe_finsetSum];simp[ea,map_sum,Algebra.smul_def,sum_mul,mul_assoc]
      simp_rw[ip,hval,integral_finsetSum _ fun β _=>(hint _ _).const_mul _,integral_const_mul]
    rw[hexp] at h0;simpa[he,eq_comm] using h0
  refine⟨e,he,fun x => ?_⟩
  have htop:Submodule.span ℂ (Set.range e)=⊤:=by
    rw[eq_top_iff,←b0.span_eq,span_le];rintro _ ⟨j,rfl⟩;exact hsp j
  let be:=Module.Basis.mk hli htop.ge;have hxr:=(be.sum_repr x).symm
  have z2:∀ α : Fin d,be.repr x α = ip (e α) x:=fun α => by
    have:ip (e α) x=∑ β : Fin d,be.repr x β * ip (e α) (e β):=by
      conv_lhs=>rw[hxr]
      have hval:∀ z,ea (∑ β : Fin d,be.repr x β • be β).1 z *star (ea (e α).1 z) =
          ∑ β : Fin d,be.repr x β * (ea (e β).1 z*star (ea (e α).1 z)):=fun z=>by
        rw[AddSubmonoidClass.coe_finsetSum];simp[be,ea,map_sum,Algebra.smul_def,sum_mul,mul_assoc]
      simp_rw[ip,hval,integral_finsetSum _ fun β _=>(hint _ _).const_mul _,integral_const_mul]
    simpa[he,eq_comm] using this.symm
  conv_lhs=>rw[hxr]
  exact sum_congr rfl fun α _=>by rw[z2 α];simp[be]
 obtain⟨e,he,hrepr⟩:=z1
 have hV:∀(x:Hb n a) (c:Fin d→ℂ),
    ip x (∑ β : Fin d,c β • e β)=∑ β : Fin d,c β * ip x (e β):=fun x c=>by
  have hval:∀ z,ea (∑ β : Fin d,c β • e β).1 z*star (ea x.1 z) =
      ∑ β : Fin d,c β * (ea (e β).1 z*star (ea x.1 z)):=fun z=>by
    rw[AddSubmonoidClass.coe_finsetSum];simp[ea,map_sum,Algebra.smul_def,sum_mul,mul_assoc]
  simp_rw[ip,hval,integral_finsetSum _ fun β _=>(hint _ _).const_mul _,integral_const_mul]
 have hE:∀ x y:Hb n a,ip x y=star (ip y x):=fun x y=>by
  change ∫ w,_ ∂_=(starRingEnd ℂ) (∫ w,_ ∂_);rw[←integral_conj];congr 1;funext z
  simp only[←RCLike.star_def,star_mul',star_star,mul_comm]
 let K:Sph n→ℝ:=fun w=>∑ α : Fin d,‖ea (e α).1 w‖^2
 have z0:∀ w1 w2:Sph n,K w1=K w2:=fun w1 w2=>by
  obtain⟨O,hO,rfl⟩:=s9 w2 w1
  let f:Fin d→Hb n a:=fun α => ⟨po O (e α).1,p9 O hO (e α).2⟩
  have z6:∀ α β : Fin d,ip (f α) (f β)=if α = β then 1 else 0:=fun α β => by
    simp only[ip,f,ey O hO]
    rw[il hn O hO (fun z=>ea (e β).1 z*star (ea (e α).1 z))]
    exact he α β
  let U:Matrix (Fin d) (Fin d) ℂ:=fun α β => ip (e β) (f α)
  have hU:U*U.conjTranspose=1:=by
    ext α1 α2
    have h1:ip (f α2) (f α1)=∑ β : Fin d,U α1 β * star (U α2 β):=by
      conv_lhs=>rw[hrepr (f α1)]
      rw[hV]
      exact sum_congr rfl fun β _=>by rw[hE (f α2) (e β)]
    rw[z6] at h1;simpa[mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm] using h1.symm
  have hUt:U.conjTranspose*U=1:=mul_eq_one_comm.mpr hU
  have z5:∀ α,ea (f α).1 w2=∑ β,U α β * ea (e β).1 w2:=fun α => by
    have:=congrArg (fun x:Hb n a=>ea x.1 w2) (hrepr (f α))
    rw[AddSubmonoidClass.coe_finsetSum] at this;simpa[ea,map_sum,Algebra.smul_def,U] using this
  calc K (sa O hO w2)=∑ α : Fin d,‖ea (f α).1 w2‖^2 :=
        sum_congr rfl fun α _=>by rw[ey O hO]
    _ = (∑ α : Fin d,ea (f α).1 w2*star (ea (f α).1 w2)).re:=by
        have:∀ α,ea (f α).1 w2*star (ea (f α).1 w2) =
            ((‖ea (f α).1 w2‖^2:ℝ):ℂ):=fun α => by
          rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq]
        rw[sum_congr rfl fun α _=>this α,←ofReal_sum,ofReal_re]
    _ = (∑ β1:Fin d,∑ β2:Fin d,(U.conjTranspose*U) β2 β1 *
          (ea (e β1).1 w2*star (ea (e β2).1 w2))).re:=by
        congr 1
        simp_rw[z5,star_sum,sum_mul,mul_sum,star_mul'];rw[sum_comm]
        refine sum_congr rfl fun β1 _=>?_
        rw[sum_comm]
        refine sum_congr rfl fun β2 _=>?_
        rw[mul_apply,sum_mul]
        refine sum_congr rfl fun α _=>?_
        simp only[Matrix.conjTranspose_apply];ring
    _ = K w2:=by
        have hsum1:∑ β1:Fin d,∑ β2:Fin d,(U.conjTranspose*U) β2 β1 *
             (ea (e β1).1 w2*star (ea (e β2).1 w2)) =
            ((K w2:ℝ):ℂ):=by
          simp_rw[hUt,Matrix.one_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',
            mem_univ,ite_true,RCLike.star_def,mul_conj,
            normSq_eq_norm_sq]
          simp only[K,ofReal_sum]
        rw[hsum1,ofReal_re]
 have z3:K u=(d:ℝ):=by
  have z7:∫ w,K w ∂(sp hn)=(d:ℝ):=by
    change ∫ w,∑ α : Fin d,‖ea (e α).1 w‖^2 ∂(sp hn)=(d:ℝ)
    rw[integral_finsetSum Finset.univ (f:=fun α w=>‖ea (e α).1 w‖^2) fun α _ =>
      ((ce _).norm.pow 2).integrable_of_hasCompactSupport ((hcsK _))]
    have h1:∀ α : Fin d,∫ w,‖ea (e α).1 w‖^2 ∂(sp hn)=1:=fun α => by
      rw[←hA,he α α,if_pos rfl,one_re]
    simp[h1]
  have hc:∫ w,K w ∂(sp hn)=K u:=by
    have hfn:K=fun _=>K u:=funext fun w=>z0 w u
    rw[hfn,integral_const];simp[measureReal_def]
  exact hc.symm.trans z7
 let xP:Hb n a:=⟨P,hP⟩
 have za:ea P u=∑ α : Fin d,ip (e α) xP*ea (e α).1 u:=by
  have:=congrArg (fun x:Hb n a=>ea x.1 u) (hrepr xP)
  rw[AddSubmonoidClass.coe_finsetSum] at this;simpa[ea,map_sum,Algebra.smul_def] using this
 have hW:∑ α : Fin d,‖ip (e α) xP‖^2=∫ w,‖ea P w‖^2 ∂(sp hn):=by
  rw[←hA xP]
  have h1:ip xP xP=∑ α : Fin d,ip (e α) xP*star (ip (e α) xP):=by
    conv_lhs=>arg 2;rw[hrepr xP]
    rw[hV]
    exact sum_congr rfl fun α _=>by rw[hE xP (e α)]
  rw[h1]
  have h2:∀ α,ip (e α) xP*star (ip (e α) xP)=((‖ip (e α) xP‖^2:ℝ):ℂ):=fun α => by
    rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq]
  rw[sum_congr rfl fun α _=>h2 α,←ofReal_sum,ofReal_re]
 have hcs:‖ea P u‖^2≤(∑ α : Fin d,‖ip (e α) xP‖^2)*K u:=by
  rw[za]
  calc ‖∑ α : Fin d,ip (e α) xP*ea (e α).1 u‖^2
      ≤ (∑ α : Fin d,‖ip (e α) xP‖*‖ea (e α).1 u‖)^2:=by
        gcongr
        exact(norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun _ _=>norm_mul _ _))
    _ ≤ (∑ α : Fin d,‖ip (e α) xP‖^2)*(∑ α : Fin d,‖ea (e α).1 u‖^2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
 rw[hW,z3,mul_comm] at hcs
 refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _=>sq_nonneg _))
 exact_mod_cast fb n a
private lemma p7 {p q:ℕ}(f:C(Sph p×Sph q,ℂ)) {ε : ℝ} (hε : 0 < ε) :
  ∃(N:ℕ) (H:ℕ×ℕ→C(Sph p×Sph q,ℂ)),(∀ a b,H (a,b)∈Submodule.span ℂ
      {g:C(Sph p×Sph q,ℂ) | ∃ P∈Hb p a,∃ Q∈Hb q b,∀ x,g x=ea P x.1*ea Q x.2}) ∧
    (∀ x:Sph p×Sph q,
      ‖f x - ∑ ab∈range N×ˢrange N,H ab x‖ < ε):=by
 let gen:Set C(Sph p×Sph q,ℂ) :=
  (Set.range fun i:Fin p =>
    (⟨fun x=>(x.1.1 i:ℂ),continuous_ofReal.comp ((continuous_apply i).comp
       (continuous_subtype_val.comp continuous_fst))⟩:C(Sph p×Sph q,ℂ))) ∪
  (Set.range fun j:Fin q =>
    (⟨fun x=>(x.2.1 j:ℂ),continuous_ofReal.comp ((continuous_apply j).comp
       (continuous_subtype_val.comp continuous_snd))⟩:C(Sph p×Sph q,ℂ)))
 let A:StarSubalgebra ℂ C(Sph p×Sph q,ℂ):=StarAlgebra.adjoin ℂ gen
 have hW:A.SeparatesPoints:=by
  intro x y hxy
  have hT:(∃ i:Fin p,x.1.1 i≠y.1.1 i)∨(∃ j:Fin q,x.2.1 j≠y.2.1 j):=by
    by_contra hall
    apply hxy
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun j => ?_))
    · by_contra hi;exact hall (Or.inl ⟨i,hi⟩)
    · by_contra hj;exact hall (Or.inr ⟨j,hj⟩)
  rcases hT with ⟨i,hi⟩ | ⟨j,hj⟩
  · let fi:C(Sph p×Sph q,ℂ):=⟨fun z=>(z.1.1 i:ℂ),continuous_ofReal.comp ((continuous_apply i).comp
       (continuous_subtype_val.comp continuous_fst))⟩
    refine⟨fi,⟨fi,StarAlgebra.subset_adjoin ℂ gen (Or.inl ⟨i,rfl⟩),rfl⟩,?_⟩
    change(x.1.1 i:ℂ)≠(y.1.1 i:ℂ);exact_mod_cast hi
  · let fj:C(Sph p×Sph q,ℂ):=⟨fun z=>(z.2.1 j:ℂ),continuous_ofReal.comp ((continuous_apply j).comp
       (continuous_subtype_val.comp continuous_snd))⟩
    refine⟨fj,⟨fj,StarAlgebra.subset_adjoin ℂ gen (Or.inr ⟨j,rfl⟩),rfl⟩,?_⟩
    change(x.2.1 j:ℂ)≠(y.2.1 j:ℂ);exact_mod_cast hj
 have htop:A.topologicalClosure=⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hW
 have hZ:f∈A.topologicalClosure:=by rw[htop];trivial
 obtain⟨g,hgA,hfg⟩:=Metric.mem_closure_iff.mp hZ ε hε
 let hA:MvP (Fin p) ℂ→MvP (Fin q) ℂ→C(Sph p×Sph q,ℂ) :=
  fun P Q=>⟨fun x=>ea P x.1*ea Q x.2,((ce P).comp continuous_fst).mul ((ce Q).comp continuous_snd)⟩
 let Sprod:Submodule ℂ C(Sph p×Sph q,ℂ) :=
  Submodule.span ℂ {h | ∃(P:MvP (Fin p) ℂ) (Q:MvP (Fin q) ℂ),h=hA P Q}
 have hgS:g∈Sprod:=by
  refine StarAlgebra.adjoin_induction (p:=fun h _=>h∈Sprod)
    (fun h hh => ?_) (fun c => ?_) (fun h₁ h₂ _ _ h1 h2=>Sprod.add_mem h1 h2)
    (fun h₁ h₂ _ _ h1 h2 => ?_) (fun h _ h1 => ?_) hgA
  · rcases hh with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · refine subset_span ⟨X i,1,?_⟩;ext x;simp[hA,ea]
    · refine subset_span ⟨1,X j,?_⟩;ext x;simp[hA,ea]
  · refine subset_span ⟨C c,1,?_⟩;ext x;simp[hA,ea]
  · refine span_induction (p:=fun u _=>u*h₂∈Sprod)
      (fun u hu=>by
       rcases hu with ⟨P1,Q1,rfl⟩
       refine span_induction (p:=fun v _=>hA P1 Q1*v∈Sprod)
         (fun v hv=>by
          rcases hv with ⟨P2,Q2,rfl⟩
          refine subset_span ⟨P1*P2,Q1*Q2,?_⟩
          ext x;simp[hA,em];ring)
         (by simp[Sprod.zero_mem])
         (fun v1 v2 _ _ hv1 hv2=>by rw[mul_add];exact Sprod.add_mem hv1 hv2)
         (fun c v _ hv=>by rw[mul_smul_comm];exact Sprod.smul_mem c hv) h2)
      (by simp[Sprod.zero_mem])
      (fun u₁ u₂ _ _ hu1 hu2=>by rw[add_mul];exact Sprod.add_mem hu1 hu2)
      (fun c u _ hu=>by rw[smul_mul_assoc];exact Sprod.smul_mem c hu) h1
  · refine span_induction (p:=fun u _=>star u∈Sprod)
      (fun u hu=>by
       rcases hu with ⟨P,Q,rfl⟩
       refine subset_span
         ⟨MvPolynomial.map (starRingEnd ℂ) P,MvPolynomial.map (starRingEnd ℂ) Q,?_⟩
       ext x;simp[hA,←sta])
      (by simp[Sprod.zero_mem])
      (fun u₁ u₂ _ _ hu1 hu2=>by rw[star_add];exact Sprod.add_mem hu1 hu2)
      (fun c u _ hu=>by rw[star_smul];exact Sprod.smul_mem (star c) hu) h1
 let Sharm (a b:ℕ):Submodule ℂ C(Sph p×Sph q,ℂ) :=Submodule.span ℂ {h | ∃ P∈Hb p a,∃ Q∈Hb q b,
    ∀ x,h x=ea P x.1*ea Q x.2}
 have hspan:∀ h∈Sprod,∃(N:ℕ) (H:ℕ×ℕ→C(Sph p×Sph q,ℂ)),(∀ a b,H (a,b)∈Sharm a b) ∧
    h=∑ ab∈range N×ˢrange N,H ab:=by
  classical
  intro h hh
  have hE:∀{n:ℕ}(P:MvP (Fin n) ℂ),∃(M:ℕ) (fn:ℕ→MvP (Fin n) ℂ),(∀ a,fn a∈Hb n a) ∧
       (∀ u:Sph n,ea P u=∑ a∈range M,ea (fn a) u):=by
    intro n P
    refine MvPolynomial.induction_on' P (fun d c => ?_)
      (fun P1 P2 ⟨M1,f1,hf₁,he₁⟩ ⟨M2,f2,hf2,he₂⟩ => ?_)
    · have hmon:(monomial d c).IsHomogeneous (d.sum fun _ k=>k):=by
       intro d' hd';rw[coeff_monomial] at hd'
       split_ifs at hd' with h
       · exact h▸wo d
       · exact absurd rfl hd'
      obtain⟨fn,hf,_,_,he⟩:=hh0 (d.sum fun _ k=>k) hmon
      exact⟨(d.sum fun _ k=>k)+1,fn,hf,he⟩
    · have hV:∀(M K:ℕ) (hMK:M≤K) (fn:ℕ→MvP (Fin n) ℂ) (u:Sph n),
         ∑ a∈range K,ea (if a<M then fn a else 0) u =
          ∑ a∈range M,ea (fn a) u:=fun M K hMK fn u=>by
       have h1:∑ a∈range M,ea (fn a) u =
          ∑ a∈range M,ea (if a<M then fn a else 0) u :=
         sum_congr rfl fun a ha=>by rw[if_pos (mem_range.mp ha)]
       have h2:∑ a∈range M,ea (if a<M then fn a else 0) u =
          ∑ a∈range K,ea (if a<M then fn a else 0) u :=
         Finset.sum_subset (Finset.range_mono hMK) fun a _ ha=>by
          rw[if_neg (fun hlt=>ha (mem_range.mpr hlt))];exact map_zero _
       exact(h1.trans h2).symm
      refine⟨max M1 M2,fun a=>(if a<M1 then f1 a else 0)+(if a<M2 then f2 a else 0),
       fun a=>(Hb n a).add_mem (by split_ifs <;> simp[hf₁ a,(Hb n a).zero_mem])
         (by split_ifs <;> simp[hf2 a,(Hb n a).zero_mem]),fun u => ?_⟩
      simp only[ed,sum_add_distrib,he₁ u,he₂ u,
       hV M1 _ (le_max_left _ _) f1 u,hV M2 _ (le_max_right _ _) f2 u]
  refine span_induction
    (fun u hu => ?_)
    ⟨0,fun _=>0,fun a b=>(Sharm a b).zero_mem,by simp⟩
    (fun u₁ u₂ _ _ ⟨N1,H1,hH1,hu₁⟩ ⟨N2,H2,hH2,hu₂⟩ => ?_)
    (fun c u _ ⟨N,H,hH,hu⟩=>⟨N,fun ab=>c•H ab,
      fun a b=>(Sharm a b).smul_mem c (hH a b),by rw[hu,Finset.smul_sum]⟩) hh
  · rcases hu with ⟨P,Q,rfl⟩
    obtain⟨M1,fP,hfP,heP⟩:=hE P;obtain⟨M2,fQ,hfQ,heQ⟩:=hE Q
    refine⟨max M1 M2,fun ab =>
       if ab.1<M1∧ab.2<M2 then hA (fP ab.1) (fQ ab.2) else 0,
      fun a b=>by
       dsimp only;split_ifs
       · exact subset_span ⟨fP a,hfP a,fQ b,hfQ b,fun _=>rfl⟩
       · exact(Sharm a b).zero_mem,?_⟩
    ext x
    simp only[hA,coe_mk,ContinuousMap.sum_apply,heP x.1,heQ x.2,
      Finset.sum_mul_sum,←Finset.sum_product']
    have h1:∑ ab∈range M1×ˢrange M2,ea (fP ab.1) x.1 *ea (fQ ab.2) x.2 =∑ ab∈range M1×ˢrange M2,
         (if ab.1<M1∧ab.2<M2 then hA (fP ab.1) (fQ ab.2) else 0) x :=
      sum_congr rfl fun ab hab=>by
       rcases mem_product.mp hab with ⟨ha,hb⟩
       rw[if_pos ⟨mem_range.mp ha,mem_range.mp hb⟩];rfl
    rw[h1]
    exact Finset.sum_subset (Finset.product_subset_product
       (Finset.range_mono (le_max_left _ _)) (Finset.range_mono (le_max_right _ _)))
      fun ab _ hab=>by
       rw[if_neg fun⟨ha,hb⟩ =>hab (mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hb⟩)];rfl
  · have hI:∀(M K:ℕ) (hMK:M≤K) (F:ℕ×ℕ→C(Sph p×Sph q,ℂ)),∑ ab∈range M×ˢrange M,F ab =
         ∑ ab∈range K×ˢrange K,
          if ab.1<M∧ab.2<M then F ab else 0:=fun M K hMK F =>
      (sum_congr rfl fun ab hab=>by
       rcases mem_product.mp hab with ⟨ha,hb⟩
       rw[if_pos ⟨mem_range.mp ha,mem_range.mp hb⟩]).trans
       (Finset.sum_subset (Finset.product_subset_product
         (Finset.range_mono hMK) (Finset.range_mono hMK)) fun ab _ hab=>by
         rw[if_neg fun⟨ha,hb⟩ =>hab (mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hb⟩)])
    refine⟨max N1 N2,fun ab =>(if ab.1<N1∧ab.2<N1 then H1 ab else 0) +
       (if ab.1<N2∧ab.2<N2 then H2 ab else 0),
      fun a b=>(Sharm a b).add_mem (by split_ifs <;> simp[hH1 a b,(Sharm a b).zero_mem])
       (by split_ifs <;> simp[hH2 a b,(Sharm a b).zero_mem]),?_⟩
    rw[hu₁,hu₂,sum_add_distrib,hI N1 _ (le_max_left _ _) H1,hI N2 _ (le_max_right _ _) H2]
 obtain⟨N,H,hH,rfl⟩:=hspan g hgS
 refine⟨N,H,hH,fun x => ?_⟩
 have hle:=ContinuousMap.norm_coe_le_norm (f - ∑ ab∈range N×ˢrange N,H ab) x
 have:‖f - ∑ ab∈range N×ˢrange N,H ab‖ < ε := by
  rwa[dist_eq_norm] at hfg
 simpa[ContinuousMap.sum_apply] using lt_of_le_of_lt hle this
private lemma phe {p q:ℕ}(f:C(Sph p×Sph q,ℂ)) (heven:∀ x:Sph p×Sph q,f (sd x.1,sd x.2)=f x)
   {ε : ℝ} (hε : 0 < ε) :
   ∃(N:ℕ) (H:ℕ×ℕ→C(Sph p×Sph q,ℂ)),(∀ a b,H (a,b)∈Submodule.span ℂ
       {g:C(Sph p×Sph q,ℂ) | ∃ P∈Hb p a,∃ Q∈Hb q b,∀ x,g x=ea P x.1*ea Q x.2}) ∧
     (∀ a b,¬(2∣a+b)→H (a,b)=0) ∧
     (∀ x:Sph p×Sph q,
       ‖f x - ∑ ab∈range N×ˢrange N,H ab x‖ < ε):=by
 obtain⟨N,H,hH,hdist⟩:=p7 f hε
 have hneg:∀(a b:ℕ) (x:Sph p×Sph q),
     H (a,b) (sd x.1,sd x.2)=(-1:ℂ)^(a+b)*H (a,b) x:=fun a b x=>by
   refine span_induction
     (fun g hgm=>by
       rcases hgm with ⟨P,hP,Q,hQ,hg⟩
       rw[hg,hg,eh hP.1,eh hQ.1,pow_add];ring)
     (by simp)
     (fun g₁ g₂ _ _ h1 h2=>by simp[h1,h2,mul_add])
     (fun c g _ hg=>by simp[hg,mul_left_comm]) (hH a b)
 let He:ℕ×ℕ→C(Sph p×Sph q,ℂ):=fun ab=>if 2∣ab.1+ab.2 then H ab else 0
 refine⟨N,He,fun a b=>by
     dsimp only[He];split_ifs
     · exact hH a b
     · exact Submodule.zero_mem _,
   fun a b hnd=>if_neg hnd,fun x => ?_⟩
 have hE:∑ ab∈range N×ˢrange N,He ab x =((1/2:ℂ)*∑ ab∈range N×ˢrange N,H ab x) +
       ((1/2:ℂ)*∑ ab∈range N×ˢrange N,
        H ab (sd x.1,sd x.2)):=by
   simp_rw[mul_sum,←sum_add_distrib]
   refine sum_congr rfl fun ab _=>?_
   rw[hneg ab.1 ab.2 x]
   by_cases hd:2∣ab.1+ab.2
   · simp only[He,if_pos hd]
     rcases hd with ⟨m,hm⟩
     rw[hm,pow_mul,show(-1:ℂ)^2=1 by norm_num,one_pow]
     ring
   · have hodd:∃ m,ab.1+ab.2=2*m+1:=⟨(ab.1+ab.2)/2,by omega⟩
     rcases hodd with ⟨m,hm⟩
     simp only[He,if_neg hd,ContinuousMap.zero_apply,hm,pow_add,pow_mul,
       show(-1:ℂ)^2=1 by norm_num,one_pow,pow_one]
     ring
 have hdiff:f x - ∑ ab∈range N×ˢrange N,He ab x =(1/2:ℂ)*(f x - ∑ ab∈range N×ˢrange N,H ab x) +
       (1/2:ℂ)*(f (sd x.1,sd x.2) -
        ∑ ab∈range N×ˢrange N,H ab (sd x.1,sd x.2)):=by
   rw[hE,heven x];ring
 rw[hdiff];have h1:=hdist x;have h2:=hdist (sd x.1,sd x.2)
 have hA:‖(1/2:ℂ)‖=1/2:=by norm_num
 calc ‖(1/2:ℂ)*(f x - ∑ ab∈range N×ˢrange N,H ab x) +
        (1/2:ℂ)*(f (sd x.1,sd x.2) -∑ ab∈range N×ˢrange N,H ab (sd x.1,sd x.2))‖
     ≤ (1/2)*‖f x - ∑ ab∈range N×ˢrange N,H ab x‖ +(1/2)*‖f (sd x.1,sd x.2) -
         ∑ ab∈range N×ˢrange N,H ab (sd x.1,sd x.2)‖ :=
       (norm_add_le _ _).trans (by simp only[norm_mul,hA,le_rfl])
   _ < (1/2) * ε + (1/2) * ε := by linarith
   _ = ε := by ring
private def pc {p q:ℕ}(hp:1≤p)(hq:1≤q) : Measure (Sph p×Sph q) :=
 have _:=ib hq
 (sp hp).prod (sp hq)
private lemma ig {p q:ℕ}(hp:1≤p)(hq:1≤q) : IsProbabilityMeasure (pc hp hq):=by
 have _:=ib hp;have _:=ib hq;dsimp only[pc]
 infer_instance
private lemma pi0 {p q:ℕ}(hp:1≤p)(hq:1≤q) {U:Set (Sph p×Sph q)}(hU:IsOpen U) (hne:U.Nonempty) :
  0<pc hp hq U:=by
 have _:=ib hq
 rcases hne with ⟨⟨u,v⟩,huv⟩
 rcases isOpen_prod_iff.mp hU u v huv with ⟨U1,U2,hU1,hU2,hu,hv,hsub⟩
 refine lt_of_lt_of_le ?_ (measure_mono hsub)
 dsimp only[pc];rw[Measure.prod_prod]
 exact ENNReal.mul_pos (sr hp hU1 ⟨u,hu⟩).ne' (sr hq hU2 ⟨v,hv⟩).ne'
private lemma eoa {p q:ℕ}(hp:1≤p)(hq:1≤q) {f g:Sph p×Sph q→ℂ}(hf:Continuous f) (hg:Continuous g)
  (h:f =ᵐ[pc hp hq] g):∀ x,f x=g x:=by
 intro x
 by_contra hne
 have hpos:0<pc hp hq {y | f y≠g y} :=pi0 hp hq (isOpen_ne_fun hf hg) ⟨x,hne⟩
 have hzero:pc hp hq {y | f y≠g y}=0:=h
 exact hpos.ne' hzero
private lemma ix {p q:ℕ}(hp:1≤p)(hq:1≤q) (f:C(Sph p×Sph q,ℂ)) : ∫ x,f x ∂(pc hp hq) =
  ∫ u,(∫ v,f (u,v)∂(sp hq))∂(sp hp):=by
 have _:=ib hp;have _:=ib hq;have _:=ig hp hq
 have hint:Integrable f (pc hp hq) :=f.continuous.integrable_of_hasCompactSupport ((hcsK _))
 exact integral_prod f hint
private lemma i2 {p q:ℕ}(hp:1≤p)(hq:1≤q)
  (f1:Sph p→ℂ) (f2:Sph q→ℂ) (hf₁:Continuous f1) (hf2:Continuous f2) :
  ∫ x,f1 x.1*f2 x.2 ∂(pc hp hq) =
   (∫ u,f1 u ∂(sp hp))*(∫ v,f2 v ∂(sp hq)):=by
 let F:C(Sph p×Sph q,ℂ) :=
  ⟨fun x=>f1 x.1*f2 x.2,(hf₁.comp continuous_fst).mul (hf2.comp continuous_snd)⟩
 change ∫ x,F x ∂(pc hp hq)=_;rw[ix hp hq F]
 simp_rw[show ∀ u:Sph p,∫ v,F (u,v)∂(sp hq) =
   f1 u*∫ v,f2 v ∂(sp hq) from fun u=>integral_const_mul (f1 u) f2]
 exact integral_mul_const _ f1
private def pg {p q:ℕ}(x:Sph p×Sph q):Sph p×Sph q :=(sd x.1,sd x.2)
private lemma cl (p q:ℕ):Continuous (pg (p:=p) (q:=q)) :=((ci p).comp continuous_fst).prodMk
 ((ci q).comp continuous_snd)
private lemma pp0 {p q:ℕ}(x:Sph p×Sph q):pg (pg x)=x :=Prod.ext (s8 x.1) (s8 x.2)
private lemma mc {p q:ℕ}(hp:1≤p)(hq:1≤q) : MeasurePreserving pg (pc hp hq) (pc hp hq):=by
 have _:=ib hp;have _:=ib hq
 have h1:MeasurePreserving (sd (n:=p)) (sp hp) (sp hp) :=⟨(ci p).measurable,s5 hp⟩
 have h2:MeasurePreserving (sd (n:=q)) (sp hq) (sp hq) :=⟨(ci q).measurable,s5 hq⟩;exact h1.prod h2
private def co {p q:ℕ}(x:Sph p×Sph q):Fin p⊕Fin q→ℝ :=elim x.1.1 x.2.1
private lemma s7 {p q:ℕ}(x:Sph p×Sph q) : signatureForm p q (co x) (co x)=0:=by
 simp only[signatureForm,co,elim_inl,elim_inr,←sq,x.1.2,x.2.2,sub_self]
private lemma c6 {p q:ℕ}(x:Sph p×Sph q) : co x≠0:=by
 intro h0
 have:∀ i:Fin p,x.1.1 i=0:=fun i=>congrFun h0 (Sum.inl i)
 have hs:=x.1.2;simp[this] at hs
private lemma mg {p q:ℕ}(g:SOpq p q) (x:Sph p×Sph q) :
  (∑ i:Fin p,(g⁻¹.1.1.mulVec (co x) (Sum.inl i))^2) =
   (∑ j:Fin q,(g⁻¹.1.1.mulVec (co x) (Sum.inr j))^2):=by
 have h:=g⁻¹.2.1 (co x) (co x);rw[s7] at h;simp only[signatureForm,←sq] at h;exact sub_eq_zero.mp h
private def rd {p q:ℕ}(g:SOpq p q)(x:Sph p×Sph q):ℝ :=
 ∑ i:Fin p,(g⁻¹.1.1.mulVec (co x) (Sum.inl i))^2
private lemma rt {p q:ℕ}(_hp:1≤p)(g:SOpq p q) (x:Sph p×Sph q):0<rd g x:=by
 have hnn:0≤rd g x:=sum_nonneg fun _ _=>sq_nonneg _
 refine lt_of_le_of_ne hnn fun h0 => ?_
 have h0':rd g x=0:=h0.symm
 have hl:∀ i:Fin p,g⁻¹.1.1.mulVec (co x) (Sum.inl i)=0:=fun i=>by
  have hle:(g⁻¹.1.1.mulVec (co x) (Sum.inl i))^2≤rd g x :=
   single_le_sum (f:=fun k=>(g⁻¹.1.1.mulVec (co x) (Sum.inl k))^2)
    (fun _ _=>sq_nonneg _) (mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (h0'▸hle) (sq_nonneg _))
 have hr0:∑ j:Fin q,(g⁻¹.1.1.mulVec (co x) (Sum.inr j))^2=0 :=(mg g x).symm.trans h0'
 have hr:∀ j:Fin q,g⁻¹.1.1.mulVec (co x) (Sum.inr j)=0:=fun j=>by
  have hle:(g⁻¹.1.1.mulVec (co x) (Sum.inr j))^2 ≤
    ∑ k:Fin q,(g⁻¹.1.1.mulVec (co x) (Sum.inr k))^2 :=
   single_le_sum (f:=fun k=>(g⁻¹.1.1.mulVec (co x) (Sum.inr k))^2)
    (fun _ _=>sq_nonneg _) (mem_univ j)
  exact sq_eq_zero_iff.mp (le_antisymm (hr0▸hle) (sq_nonneg _))
 have hz:g⁻¹.1.1.mulVec (co x)=0:=funext fun s=>Sum.casesOn s hl hr
 have hcx:co x=0:=by
  have:=congrArg (g.1.1.mulVec) hz
  rw[Matrix.mulVec_zero,mulVec_mulVec,
   show g.1.1*g⁻¹.1.1=(1:Matrix _ _ ℝ) from by
    change(g.1*g⁻¹.1).1=1;simp,
   one_mulVec] at this
  exact this
 exact c6 x hcx
private def rad {p q:ℕ}(g:SOpq p q)(x:Sph p×Sph q):ℝ :=sqrt (rd g x)
private lemma rp {p q:ℕ}(hp:1≤p)(g:SOpq p q) (x:Sph p×Sph q):0<rad g x :=sqrt_pos.mpr (rt hp g x)
private lemma r5 {p q:ℕ}(g:SOpq p q)(x:Sph p×Sph q) : rad g x^2=rd g x :=
 sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)
private def act {p q:ℕ}(hp:1≤p)(g:SOpq p q) (x:Sph p×Sph q):Sph p×Sph q :=
 let r:=rad g x;have hr:r≠0:=(rp hp g x).ne'
 (⟨fun i=>r⁻¹ * g⁻¹.1.1.mulVec (co x) (Sum.inl i),by
   simp_rw[mul_pow,←mul_sum];change r⁻¹ ^ 2*rd g x=1
   rw[←r5,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hr)]⟩,
  ⟨fun j=>r⁻¹ * g⁻¹.1.1.mulVec (co x) (Sum.inr j),by
   simp_rw[mul_pow,←mul_sum,←mg];change r⁻¹ ^ 2*rd g x=1
   rw[←r5,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hr)]⟩)
private lemma cy {p q:ℕ}(hp:1≤p)(g:SOpq p q) (x:Sph p×Sph q) :
  co (act hp g x)=(rad g x)⁻¹ • (g⁻¹.1.1.mulVec (co x)):=by
 ext s;cases s <;> rfl
private lemma rj {p q:ℕ}(x:Sph p×Sph q) : rad (1:SOpq p q) x=1:=by
 simp only[rad,rd,inv_one];change sqrt (∑ i:Fin p,((1:Matrix _ _ ℝ).mulVec (co x) (Sum.inl i))^2)=1
 simp only[one_mulVec,co,elim_inl,x.1.2,Real.sqrt_one]
private lemma ao {p q:ℕ}(hp:1≤p)(x:Sph p×Sph q) : act hp (1:SOpq p q) x=x:=by
 refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun j => ?_)) <;>
  simp[act,rj,co]
private lemma ru {p q:ℕ}(hp:1≤p) (g₁ g₂:SOpq p q) (x:Sph p×Sph q) :
  rad (g₁*g₂) x=rad g₂ (act hp g₁ x)*rad g₁ x:=by
 have hr1:0<rad g₁ x:=rp hp g₁ x
 have hmat:g₂⁻¹.1.1*g₁⁻¹.1.1=(g₁*g₂)⁻¹.1.1:=by
  rw[_root_.mul_inv_rev];rfl
 have hA:g₂⁻¹.1.1.mulVec (co (act hp g₁ x)) =
   (rad g₁ x)⁻¹ • (g₁*g₂)⁻¹.1.1.mulVec (co x):=by
  rw[cy,mulVec_smul,mulVec_mulVec,hmat]
 have hsq:rd g₂ (act hp g₁ x)=(rad g₁ x)⁻¹ ^ 2*rd (g₁*g₂) x:=by
  simp only[rd,hA,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum]
 have h1:rad g₂ (act hp g₁ x)=(rad g₁ x)⁻¹ * rad (g₁*g₂) x:=by
  rw[rad,hsq,Real.sqrt_mul (sq_nonneg _),sqrt_sq (inv_nonneg.mpr hr1.le),←rad]
 rw[h1];field_simp [hr1.ne']
private lemma am {p q:ℕ}(hp:1≤p) (g₁ g₂:SOpq p q) (x:Sph p×Sph q) :
  act hp (g₁*g₂) x=act hp g₂ (act hp g₁ x):=by
 have hmat:g₂⁻¹.1.1*g₁⁻¹.1.1=(g₁*g₂)⁻¹.1.1:=by
  rw[_root_.mul_inv_rev];rfl
 have hcv:co (act hp (g₁*g₂) x)=co (act hp g₂ (act hp g₁ x)):=by
  rw[cy,cy,cy,ru,mul_inv,mulVec_smul,mulVec_mulVec,hmat,smul_smul]
 exact Prod.ext
  (Subtype.ext (funext fun i=>congrFun hcv (Sum.inl i)))
  (Subtype.ext (funext fun j=>congrFun hcv (Sum.inr j)))
private lemma rq {p q:ℕ}(g:SOpq p q)(x:Sph p×Sph q) : rad g (pg x)=rad g x:=by
 have hcv:co (pg x) = -co x:=by ext s;cases s <;> rfl
 simp only[rad,rd,hcv,Matrix.mulVec_neg,Pi.neg_apply,neg_sq]
private lemma ap {p q:ℕ}(hp:1≤p)(g:SOpq p q) (x:Sph p×Sph q) : act hp g (pg x)=pg (act hp g x):=by
 have hcv:co (pg x) = -co x:=by ext s;cases s <;> rfl
 have h1:=rq g x
 refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun j => ?_))
 · change(rad g (pg x))⁻¹ * (g⁻¹.1.1.mulVec (co (pg x)) (Sum.inl i))=_
   rw[h1,hcv,Matrix.mulVec_neg,Pi.neg_apply,mul_neg];rfl
 · change(rad g (pg x))⁻¹ * (g⁻¹.1.1.mulVec (co (pg x)) (Sum.inr j))=_
   rw[h1,hcv,Matrix.mulVec_neg,Pi.neg_apply,mul_neg];rfl
private lemma cg (p q:ℕ) : Continuous (co (p:=p) (q:=q)) :=
 continuous_pi fun s=>Sum.casesOn s
  (fun i=>(continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  (fun j=>(continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
private lemma cv (p q:ℕ)(r s:Fin p⊕Fin q) : Continuous (fun g:SOpq p q=>g⁻¹.1.1 r s):=by
 have h1:Continuous (fun g:SOpq p q =>
   ((g⁻¹ : SOpq p q).1:GLm (Fin p⊕Fin q) ℝ).1) :=
  (Units.continuous_val.comp continuous_subtype_val).comp continuous_inv
 exact(continuous_apply s).comp ((continuous_apply r).comp h1)
private lemma ck {p q:ℕ} : Continuous (fun gx:SOpq p q×(Sph p×Sph q)=>rad gx.1 gx.2):=by
 refine continuous_sqrt.comp (continuous_finsetSum _ fun i _=>?_)
 refine Continuous.pow ?_ 2
 simp only[mulVec,dotProduct]
 exact continuous_finsetSum _ fun s _ =>((cv p q (Sum.inl i) s).comp continuous_fst).mul
  (((continuous_apply s).comp (cg p q)).comp continuous_snd)
private lemma c4 {p q:ℕ}(hp:1≤p) : Continuous (fun gx:SOpq p q×(Sph p×Sph q)=>act hp gx.1 gx.2):=by
 have hrinv:Continuous (fun gx:SOpq p q×(Sph p×Sph q) =>
   (rad gx.1 gx.2)⁻¹) :=
  ck.inv₀ fun gx=>(rp hp gx.1 gx.2).ne'
 have hmv:∀ r:Fin p⊕Fin q,
   Continuous (fun gx:SOpq p q×(Sph p×Sph q) =>
    gx.1⁻¹.1.1.mulVec (co gx.2) r):=fun r=>by
  simp only[mulVec,dotProduct]
  exact continuous_finsetSum _ fun s _ =>((cv p q r s).comp continuous_fst).mul
    (((continuous_apply s).comp (cg p q)).comp continuous_snd)
 exact((continuous_pi fun i=>hrinv.mul (hmv (Sum.inl i))).subtype_mk _).prodMk
  ((continuous_pi fun j=>hrinv.mul (hmv (Sum.inr j))).subtype_mk _)
private lemma cr {p q:ℕ}(g:SOpq p q) : Continuous (fun x:Sph p×Sph q=>rad g x):=by
 refine continuous_sqrt.comp (continuous_finsetSum _ fun i _=>Continuous.pow ?_ 2)
 simp only[mulVec,dotProduct]
 exact continuous_finsetSum _ fun r _ =>continuous_const.mul ((continuous_apply r).comp (cg p q))
private lemma cz {p q:ℕ}(hp:1≤p)(g:SOpq p q) : Continuous (fun x:Sph p×Sph q=>act hp g x):=by
 have hri:Continuous (fun x:Sph p×Sph q=>(rad g x)⁻¹) :=(cr g).inv₀ fun x=>(rp hp g x).ne'
 have hmv:∀ r:Fin p⊕Fin q,
   Continuous (fun x:Sph p×Sph q=>g⁻¹.1.1.mulVec (co x) r):=fun r=>by
  simp only[mulVec,dotProduct]
  exact continuous_finsetSum _ fun r' _ =>
   continuous_const.mul ((continuous_apply r').comp (cg p q))
 exact((continuous_pi fun i=>hri.mul (hmv (Sum.inl i))).subtype_mk _).prodMk
  ((continuous_pi fun j=>hri.mul (hmv (Sum.inr j))).subtype_mk _)
private lemma cw {p q:ℕ}{k:SOpq p q}(hk:k∈cb p q) :
   ∃(O1:Matrix (Fin p) (Fin p) ℝ) (O2:Matrix (Fin q) (Fin q) ℝ)
    (h₁:O1.transpose*O1=1) (h₂:O2.transpose*O2=1),
    (∀ x:Sph p×Sph q,rad k x=1) ∧
    (∀(hp:1≤p) (x:Sph p×Sph q),
     act hp k x=(sa O1 h₁ x.1,sa O2 h₂ x.2)):=by
 have hkinv:k⁻¹ ∈ cb p q:=(cb p q).inv_mem hk;let M:=k⁻¹.1.1
 let O1:Matrix (Fin p) (Fin p) ℝ:=fun i₁ i₂=>M (Sum.inl i₁) (Sum.inl i₂)
 let O2:Matrix (Fin q) (Fin q) ℝ:=fun j1 j2=>M (Sum.inr j1) (Sum.inr j2)
 have hJ:=(mb p q M).mp k⁻¹.2.1
 have hM1:∀(i:Fin p) (j:Fin q),M (Sum.inl i) (Sum.inr j)=0:=fun i j=>(hkinv i j).1
 have hM2:∀(i:Fin p) (j:Fin q),M (Sum.inr j) (Sum.inl i)=0:=fun i j=>(hkinv i j).2
 have hmv1:∀ x:Sph p×Sph q,∀ i:Fin p,
    M.mulVec (co x) (Sum.inl i)=O1.mulVec x.1.1 i:=fun x i=>by
   simp[mulVec,dotProduct,Fintype.sum_sum_type,co,O1,hM1]
 have hmv2:∀ x:Sph p×Sph q,∀ j:Fin q,
    M.mulVec (co x) (Sum.inr j)=O2.mulVec x.2.1 j:=fun x j=>by
   simp[mulVec,dotProduct,Fintype.sum_sum_type,co,O2,hM2]
 have h₁:O1.transpose*O1=1:=by
   ext i₁ i₂
   have h:=congrFun (congrFun hJ (Sum.inl i₁)) (Sum.inl i₂)
   simp[mul_apply,Fintype.sum_sum_type,signatureMatrix,Matrix.diagonal_apply,hM2] at h
   rw[mul_apply,Matrix.one_apply];exact h
 have h₂:O2.transpose*O2=1:=by
   ext j1 j2
   have h:=congrFun (congrFun hJ (Sum.inr j1)) (Sum.inr j2)
   simp[mul_apply,Fintype.sum_sum_type,signatureMatrix,Matrix.diagonal_apply,hM1] at h
   rw[mul_apply,Matrix.one_apply]
   refine neg_injective (h.trans ?_)
   by_cases hj:j1=j2 <;> simp[hj]
 have hrad:∀ x:Sph p×Sph q,rad k x=1:=fun x=>by
   have hsq:rd k x=1:=by
    change ∑ i:Fin p,(M.mulVec (co x) (Sum.inl i))^2=1;simp_rw[hmv1 x];exact(sa O1 h₁ x.1).2
   simp[rad,hsq]
 refine⟨O1,O2,h₁,h₂,hrad,fun hp x => ?_⟩
 refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun j => ?_))
 · change(rad k x)⁻¹ * M.mulVec (co x) (Sum.inl i)=O1.mulVec x.1.1 i
   rw[hrad x,inv_one,one_mul,hmv1]
 · change(rad k x)⁻¹ * M.mulVec (co x) (Sum.inr j)=O2.mulVec x.2.1 j
   rw[hrad x,inv_one,one_mul,hmv2]
private def bo {p q:ℕ}(i:Fin p)(j:Fin q)(t:ℝ) : SOpq p q :=ex (bg p q i j) (bm p q i j) t
private lemma bb {p q:ℕ}(i:Fin p)(j:Fin q)(t:ℝ) (x:Sph p×Sph q) (s:Fin p⊕Fin q) :
   (bo i j t)⁻¹.1.1.mulVec (co x) s =
     if s=Sum.inl i then cosh t*x.1.1 i-sinh t*x.2.1 j
     else if s=Sum.inr j then -sinh t*x.1.1 i+cosh t*x.2.1 j
     else co x s:=by
 have hmat:(bo i j t)⁻¹.1.1=bn p q i j (-t):=by
   rw[bo,en0,ei,ebe]
 rw[hmat,bl];simp only[Real.cosh_neg,Real.sinh_neg,co,elim_inl,elim_inr]
 by_cases h1:s=Sum.inl i
 · subst h1;simp[sub_eq_add_neg]
 · by_cases h2:s=Sum.inr j
   · subst h2;simp[h1]
   · simp[h1,h2]
private lemma rl {p q:ℕ}(i:Fin p)(j:Fin q)(t:ℝ) (x:Sph p×Sph q) : rd (bo i j t) x =
     1+((x.1.1 i)^2+(x.2.1 j)^2)*(sinh t)^2 -
       2*x.1.1 i*x.2.1 j*sinh t*cosh t:=by
 dsimp only[rd];rw[←Finset.add_sum_erase Finset.univ _ (mem_univ i)]
 have her:∑ k∈Finset.univ.erase i,
     ((bo i j t)⁻¹.1.1.mulVec (co x) (Sum.inl k))^2=1-(x.1.1 i)^2:=by
   have h1:∑ k∈Finset.univ.erase i,((bo i j t)⁻¹.1.1.mulVec (co x) (Sum.inl k))^2 =
       ∑ k∈Finset.univ.erase i,(x.1.1 k)^2 :=
     sum_congr rfl fun k hk=>by
       rw[bb,if_neg (fun h=>(Finset.mem_erase.mp hk).1 (Sum.inl.inj h)),
        if_neg (by simp),co,elim_inl]
   rw[h1]
   have h2:=Finset.add_sum_erase Finset.univ (fun k:Fin p=>(x.1.1 k)^2) (mem_univ i)
   rw[x.1.2] at h2;linarith
 have hi:(bo i j t)⁻¹.1.1.mulVec (co x) (Sum.inl i) =
     cosh t*x.1.1 i-sinh t*x.2.1 j:=by
   rw[bb,if_pos rfl]
 rw[hi,her]
 have hch:(cosh t)^2=1+(sinh t)^2:=by
   linarith[cosh_sq_sub_sinh_sq t]
 calc (cosh t*x.1.1 i-sinh t*x.2.1 j)^2+(1-(x.1.1 i)^2)
     = 1+(x.1.1 i)^2*((cosh t)^2-1)+(x.2.1 j)^2*(sinh t)^2 -
        2*x.1.1 i*x.2.1 j*sinh t*cosh t:=by ring
   _ = _:=by rw[hch];ring
private lemma hr3 {p q:ℕ}(i:Fin p)(j:Fin q) (x:Sph p×Sph q) :
  HasDerivAt (fun t:ℝ=>rad (bo i j t) x) (-(x.1.1 i*x.2.1 j)) 0:=by
 have hsq:HasDerivAt (fun t:ℝ=>rd (bo i j t) x)
   (-(2*x.1.1 i*x.2.1 j)) 0:=by
  have hfn:(fun t:ℝ=>rd (bo i j t) x)=fun t:ℝ =>1+((x.1.1 i)^2+(x.2.1 j)^2)*(sinh t)^2 -
    (2*x.1.1 i*x.2.1 j)*(sinh t*cosh t) :=
   funext fun t=>by rw[rl];ring
  rw[hfn]
  have hs1:HasDerivAt (fun t:ℝ=>(sinh t)^2) 0 0 :=
   ((hasDerivAt_sinh 0).pow 2).congr_deriv (by simp[Real.sinh_zero])
  have hs2:HasDerivAt (fun t:ℝ=>sinh t*cosh t) 1 0 :=
   ((hasDerivAt_sinh 0).mul (hasDerivAt_cosh 0)).congr_deriv (by simp)
  exact(((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hs1.const_mul _)).sub
   (hs2.const_mul (2*x.1.1 i*x.2.1 j))).congr_deriv (by ring)
 have hA:rd (bo i j 0) x=1:=by simp[rl]
 refine(hsq.sqrt (by rw[hA];norm_num)).congr_deriv ?_
 rw[hA,Real.sqrt_one];ring
private lemma ha3 {p q:ℕ}(hp:1≤p)(i:Fin p)(j:Fin q) (x:Sph p×Sph q) (k:Fin p) :
   HasDerivAt (fun t:ℝ=>(act hp (bo i j t) x).1.1 k)
     (x.1.1 i*x.2.1 j*x.1.1 k-if k=i then x.2.1 j else 0) 0:=by
 have hr0:rad (bo i j 0) x=1:=by simp[bo,eb,rj]
 have hrinv:HasDerivAt (fun t:ℝ=>(rad (bo i j t) x)⁻¹) (x.1.1 i*x.2.1 j) 0 :=
   ((hr3 i j x).fun_inv (by rw[hr0];norm_num)).congr_deriv (by rw[hr0];ring)
 have hnum:HasDerivAt (fun t:ℝ =>(bo i j t)⁻¹.1.1.mulVec (co x) (Sum.inl k))
     (if k=i then -x.2.1 j else 0) 0:=by
   have hfn:(fun t:ℝ=>(bo i j t)⁻¹.1.1.mulVec (co x) (Sum.inl k)) =
      fun t=>if k=i then cosh t*x.1.1 i-sinh t*x.2.1 j else x.1.1 k :=
     funext fun t=>by
      rw[bb];by_cases hki:k=i <;> simp[hki,co]
   rw[hfn]
   by_cases hki:k=i
   · subst hki;simp only[ite_true]
     exact(((hasDerivAt_cosh 0).mul_const (x.1.1 k)).sub
      ((hasDerivAt_sinh 0).mul_const (x.2.1 j))).congr_deriv (by simp)
   · simp only[if_neg hki];exact hasDerivAt_const 0 _
 have hnum0:(bo i j 0)⁻¹.1.1.mulVec (co x) (Sum.inl k)=x.1.1 k:=by
   rw[bb];by_cases hki:k=i <;> simp[hki,co]
 refine(hrinv.mul hnum).congr_deriv ?_
 rw[hnum0,hr0];by_cases hki:k=i
 · simp only[if_pos hki];ring
 · simp[hki]
private lemma ha4 {p q:ℕ}(hp:1≤p)(i:Fin p)(j:Fin q) (x:Sph p×Sph q) (l:Fin q) :
   HasDerivAt (fun t:ℝ=>(act hp (bo i j t) x).2.1 l)
     (x.1.1 i*x.2.1 j*x.2.1 l-if l=j then x.1.1 i else 0) 0:=by
 have hr0:rad (bo i j 0) x=1:=by simp[bo,eb,rj]
 have hrinv:HasDerivAt (fun t:ℝ=>(rad (bo i j t) x)⁻¹) (x.1.1 i*x.2.1 j) 0 :=
   ((hr3 i j x).fun_inv (by rw[hr0];norm_num)).congr_deriv (by rw[hr0];ring)
 have hnum:HasDerivAt (fun t:ℝ =>(bo i j t)⁻¹.1.1.mulVec (co x) (Sum.inr l))
     (if l=j then -x.1.1 i else 0) 0:=by
   have hfn:(fun t:ℝ=>(bo i j t)⁻¹.1.1.mulVec (co x) (Sum.inr l)) =
      fun t=>if l=j then -sinh t*x.1.1 i+cosh t*x.2.1 j else x.2.1 l :=
     funext fun t=>by
      rw[bb];by_cases hlj:l=j <;> simp[hlj,co]
   rw[hfn]
   by_cases hlj:l=j
   · subst hlj;simp only[ite_true]
     exact(((hasDerivAt_sinh 0).neg.mul_const (x.1.1 i)).add
      ((hasDerivAt_cosh 0).mul_const (x.2.1 l))).congr_deriv (by simp)
   · simp only[if_neg hlj];exact hasDerivAt_const 0 _
 have hnum0:(bo i j 0)⁻¹.1.1.mulVec (co x) (Sum.inr l)=x.2.1 l:=by
   rw[bb];by_cases hlj:l=j <;> simp[hlj,co]
 refine(hrinv.mul hnum).congr_deriv ?_
 rw[hnum0,hr0];by_cases hlj:l=j
 · simp only[if_pos hlj];ring
 · simp[hlj]
private lemma hec {n:ℕ}(P:MvP (Fin n) ℂ) (γ : ℝ→Sph n) (γ':Fin n→ℝ)
   (hγ : ∀ k:Fin n,HasDerivAt (fun t=>(γ t).1 k) (γ' k) 0) :
   HasDerivAt (fun t:ℝ=>ea P (γ t))
    (∑ k:Fin n,(γ' k:ℂ)*ea (pderiv k P) (γ 0)) 0:=by
 classical
 induction P using MvPolynomial.induction_on with
 | C c =>
   simp only[pderiv_C,ea,eval_C,map_zero,mul_zero,sum_const_zero];exact hasDerivAt_const (0:ℝ) c
 | add P1 P2 h₁ h₂ =>
   have hfn:(fun t=>ea (P1+P2) (γ t)) =
      fun t=>ea P1 (γ t)+ea P2 (γ t):=funext fun _=>ed _ _ _
   rw[hfn]
   refine(h₁.add h₂).congr_deriv ?_
   simp[map_add,ed,mul_add,sum_add_distrib]
 | mul_X P1 k0 h₁ =>
   have hfn:(fun t=>ea (P1*X k0) (γ t)) =
      fun t=>ea P1 (γ t)*((γ t).1 k0:ℂ) :=
    funext fun t=>by rw[em,ek]
   rw[hfn]
   have hk:HasDerivAt (fun t:ℝ=>((γ t).1 k0:ℂ)) (γ' k0:ℂ) 0:=by
    simpa using(hγ k0).ofReal_comp
   refine(h₁.mul hk).congr_deriv ?_
   simp only[Derivation.leibniz,pderiv_X,Pi.single_apply,smul_eq_mul,
    ed,em,ek,mul_add,sum_add_distrib,sum_mul]
   have hite:∀ k:Fin n,(γ' k:ℂ)*(ea P1 (γ 0)*ea (if k0=k then 1 else 0) (γ 0)) =
      if k0=k then ea P1 (γ 0)*(γ' k0:ℂ) else 0:=fun k=>by
    by_cases h:k0=k
    · subst h;simp[ea,mul_comm]
    · simp[h,ea]
   simp_rw[hite,sum_ite_eq,mem_univ,ite_true];rw[add_comm];congr 1
   exact sum_congr rfl fun k _=>by ring
private def rf (m:ℕ) (ν : ℝ)(r:ℝ):ℂ :=((r^(-(m:ℝ)/2):ℝ):ℂ) *Complex.exp (-(I*(ν : ℂ)*(log r:ℂ)))
private lemma ri (m:ℕ) (ν : ℝ):rf m ν 1=1:=by
 simp[rf]
private lemma r6 (m:ℕ) (ν : ℝ) {r₁ r₂:ℝ} (h₁:0<r₁) (h₂:0<r₂) :
  rf m ν (r₁*r₂)=rf m ν r₁*rf m ν r₂:=by
 simp only[rf,Real.mul_rpow h₁.le h₂.le,Real.log_mul h₁.ne' h₂.ne',ofReal_mul,ofReal_add]
 rw[show -(I*(ν : ℂ)*((log r₁:ℂ)+(log r₂:ℂ))) = -(I*(ν : ℂ)*(log r₁:ℂ)) +
   -(I*(ν : ℂ)*(log r₂:ℂ)) by ring,
  Complex.exp_add]
 ring
private lemma rx (m:ℕ) (ν : ℝ){r:ℝ}(hr:0<r) : ‖rf m ν r‖^2=r^(-(m:ℝ)):=by
 have hexp:‖Complex.exp (-(I*(ν : ℂ)*(log r:ℂ)))‖=1:=by
  rw[show -(I*(ν : ℂ)*(log r:ℂ)) =((-(ν * log r):ℝ):ℂ)*I by push_cast;ring]
  exact Complex.norm_exp_ofReal_mul_I _
 have hrp:0≤r^(-(m:ℝ)/2):=rpow_nonneg hr.le _
 rw[rf,norm_mul,hexp,mul_one,norm_real,Real.norm_of_nonneg hrp, ← rpow_natCast _ 2,←rpow_mul hr.le]
 congr 1;push_cast;ring
private lemma hr6 (m:ℕ) (ν : ℝ){r:ℝ→ℝ}{r':ℝ}(hr:HasDerivAt r r' 0) (hr0:r 0=1) :
  HasDerivAt (fun t:ℝ=>rf m ν (r t))
   ((-((m:ℂ)/2)-I*(ν : ℂ))*(r':ℂ)) 0:=by
 have h1r:HasDerivAt (fun t:ℝ=>r t^(-(m:ℝ)/2)) ((-(m:ℝ)/2)*r') 0 :=
  (hr.rpow_const (Or.inl (by rw[hr0];norm_num))).congr_deriv (by simp[hr0];ring)
 have h1:HasDerivAt (fun t:ℝ=>((r t^(-(m:ℝ)/2):ℝ):ℂ))
   (((-(m:ℝ)/2)*r':ℝ):ℂ) 0:=h1r.ofReal_comp
 have hlog:HasDerivAt (fun t:ℝ=>(log (r t):ℂ)) (r':ℂ) 0:=by
  have hl:HasDerivAt (fun t:ℝ=>log (r t)) r' 0:=by
   simpa[hr0] using hr.log (by rw[hr0];norm_num)
  exact hl.ofReal_comp
 have hA:HasDerivAt (fun t:ℝ => -(I*(ν : ℂ)*(log (r t):ℂ)))
   (-(I*(ν : ℂ)*(r':ℂ))) 0 :=
  (hlog.const_mul (I*(ν : ℂ))).neg
 have h2:HasDerivAt (fun t:ℝ =>Complex.exp (-(I*(ν : ℂ)*(log (r t):ℂ))))
   (-(I*(ν : ℂ)*(r':ℂ))) 0:=by
  simpa[hr0] using hA.cexp
 refine(h1.mul h2).congr_deriv ?_
 simp only[hr0,Real.one_rpow,ofReal_one,Real.log_one,ofReal_zero,
  mul_zero,neg_zero,Complex.exp_zero,ofReal_mul,ofReal_div,
  ofReal_neg,ofReal_natCast,Complex.ofReal_ofNat]
 ring
private def bc {p q:ℕ}(s:ℂ)(a b:ℕ) (i:Fin p) (j:Fin q) (P:MvP (Fin p) ℂ) (Q:MvP (Fin q) ℂ)
  (x:Sph p×Sph q):ℂ :=
 let cp:ℂ:=if a=0 then 0 else((p:ℂ)+2*(a:ℂ)-2)⁻¹;let cq:ℂ:=if b=0 then 0 else((q:ℂ)+2*(b:ℂ)-2)⁻¹
 let Pp:=ea (h7 p a i P) x.1;let Pm:=ea (pderiv i P) x.1;let Qp:=ea (h7 q b j Q) x.2
 let Qm:=ea (pderiv j Q) x.2
 (-s+(a:ℂ)+(b:ℂ))*(Pp*Qp) +(if b=0 then 0 else cq*(-s+(a:ℂ)-(b:ℂ)-(q:ℂ)+2)*(Pp*Qm)) +
  (if a=0 then 0 else cp*(-s+(b:ℂ)-(a:ℂ)-(p:ℂ)+2)*(Pm*Qp)) +
  (if a=0∨b=0 then 0 else cp*cq*(-s-(a:ℂ)-(b:ℂ)-(p:ℂ)-(q:ℂ)+4)*(Pm*Qm))
private lemma bx {p q:ℕ}(hp:1≤p)(hq:1≤q) (s:ℂ) (a b:ℕ) (i:Fin p) (j:Fin q)
   {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
   (hP:P.IsHomogeneous a) (hQ:Q.IsHomogeneous b) (x:Sph p×Sph q) :
   (-s+(a:ℂ)+(b:ℂ))*((x.1.1 i:ℂ)*ea P x.1) *((x.2.1 j:ℂ)*ea Q x.2) -
    ea (pderiv i P) x.1*((x.2.1 j:ℂ)*ea Q x.2) -
    ((x.1.1 i:ℂ)*ea P x.1)*ea (pderiv j Q) x.2 =
   bc s a b i j P Q x:=by
 rw[ee (a:=a) i x.1,ee (a:=b) j x.2];dsimp only[bc]
 by_cases ha:a=0 <;> by_cases hb:b=0
 · subst ha;subst hb
   simp only[pj hP i,pj hQ j,ite_true,true_or,add_zero,ea,map_zero,mul_zero,zero_mul,sub_zero];ring
 · have hqd:((q:ℂ)+2*(b:ℂ)-2)*((q:ℂ)+2*(b:ℂ)-2)⁻¹ = 1 :=
    mul_inv_cancel₀ (by
     have h1:(1:ℝ)≤q:=Nat.one_le_cast.mpr hq
     have h2:(1:ℝ)≤b:=Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hb)
     exact_mod_cast (show(0:ℝ)<(q:ℝ)+2*(b:ℝ)-2 by linarith).ne')
   subst ha;simp only[pj hP i,hb,ite_true,ite_false,true_or,cast_zero,add_zero]
   rw[show ea (0:MvP (Fin p) ℂ) x.1=0 from map_zero _]
   linear_combination ea (h7 p 0 i P) x.1*ea (pderiv j Q) x.2*hqd
 · have hpd:((p:ℂ)+2*(a:ℂ)-2)*((p:ℂ)+2*(a:ℂ)-2)⁻¹ = 1 :=
    mul_inv_cancel₀ (by
     have h1:(1:ℝ)≤p:=Nat.one_le_cast.mpr hp
     have h2:(1:ℝ)≤a:=Nat.one_le_cast.mpr (Nat.pos_of_ne_zero ha)
     exact_mod_cast (show(0:ℝ)<(p:ℝ)+2*(a:ℝ)-2 by linarith).ne')
   subst hb;simp only[pj hQ j,ha,ite_true,ite_false,or_true,cast_zero,add_zero]
   rw[show ea (0:MvP (Fin q) ℂ) x.2=0 from map_zero _]
   linear_combination ea (pderiv i P) x.1*ea (h7 q 0 j Q) x.2*hpd
 · have hpd:((p:ℂ)+2*(a:ℂ)-2)*((p:ℂ)+2*(a:ℂ)-2)⁻¹ = 1 :=
    mul_inv_cancel₀ (by
     have h1:(1:ℝ)≤p:=Nat.one_le_cast.mpr hp
     have h2:(1:ℝ)≤a:=Nat.one_le_cast.mpr (Nat.pos_of_ne_zero ha)
     exact_mod_cast (show(0:ℝ)<(p:ℝ)+2*(a:ℝ)-2 by linarith).ne')
   have hqd:((q:ℂ)+2*(b:ℂ)-2)*((q:ℂ)+2*(b:ℂ)-2)⁻¹ = 1 :=
    mul_inv_cancel₀ (by
     have h1:(1:ℝ)≤q:=Nat.one_le_cast.mpr hq
     have h2:(1:ℝ)≤b:=Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hb)
     exact_mod_cast (show(0:ℝ)<(q:ℝ)+2*(b:ℝ)-2 by linarith).ne')
   simp only[ha,hb,ite_false,or_self]
   linear_combination (ea (h7 p a i P) x.1*ea (pderiv j Q) x.2 +
     ((p:ℂ)+2*(a:ℂ)-2)⁻¹ * ea (pderiv i P) x.1 *ea (pderiv j Q) x.2)*hqd +
    (ea (pderiv i P) x.1*ea (h7 q b j Q) x.2 +((q:ℂ)+2*(b:ℂ)-2)⁻¹ * ea (pderiv i P) x.1 *
      ea (pderiv j Q) x.2)*hpd
private lemma hbh {p q:ℕ}(hp:1≤p)(hq:1≤q) {a b:ℕ}{P:MvP (Fin p) ℂ} {Q:MvP (Fin q) ℂ}
  (hP:P∈Hb p a) (hQ:Q∈Hb q b)
  (i:Fin p) (j:Fin q) (x:Sph p×Sph q)
  {w:ℝ→ℂ}{s:ℂ}(hw0:w 0=1)
  (hw:HasDerivAt w (-s*((x.1.1 i:ℂ)*(x.2.1 j:ℂ))) 0) :
  HasDerivAt (fun t:ℝ=>w t *(ea P (act hp (bo i j t) x).1*ea Q (act hp (bo i j t) x).2))
   (bc s a b i j P Q x) 0:=by
 have hx0:act hp (bo i j 0) x=x:=by simp[bo,eb,ao]
 have hdP:=hec P (fun t=>(act hp (bo i j t) x).1) _ (ha3 hp i j x)
 have hdQ:=hec Q (fun t=>(act hp (bo i j t) x).2) _ (ha4 hp i j x)
 have heP:∑ k:Fin p,(x.1.1 k:ℂ)*ea (pderiv k P) x.1 =
   (a:ℂ)*ea P x.1:=by
  have:=congrArg (fun R=>ea R x.1) (eg hP.1)
  have hsum:ea (∑ k:Fin p,X k*pderiv k P) x.1 =
    ∑ k:Fin p,(x.1.1 k:ℂ)*ea (pderiv k P) x.1:=by
   unfold ea;rw[map_sum]
   exact sum_congr rfl fun k _=>by rw[map_mul,eval_X]
  rw[es,hsum] at this;exact this
 have heQ:∑ l:Fin q,(x.2.1 l:ℂ)*ea (pderiv l Q) x.2 =
   (b:ℂ)*ea Q x.2:=by
  have:=congrArg (fun R=>ea R x.2) (eg hQ.1)
  have hsum:ea (∑ l:Fin q,X l*pderiv l Q) x.2 =
    ∑ l:Fin q,(x.2.1 l:ℂ)*ea (pderiv l Q) x.2:=by
   unfold ea;rw[map_sum]
   exact sum_congr rfl fun l _=>by rw[map_mul,eval_X]
  rw[es,hsum] at this;exact this
 have hdP':HasDerivAt (fun t=>ea P (act hp (bo i j t) x).1)
   ((a:ℂ)*(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*ea P x.1 -
    (x.2.1 j:ℂ)*ea (pderiv i P) x.1) 0:=by
  refine hdP.congr_deriv ?_
  rw[hx0];simp only[ofReal_sub,ofReal_mul,sub_mul,sum_sub_distrib]
  have h1:∑ k:Fin p,(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*(x.1.1 k:ℂ) *ea (pderiv k P) x.1 =
    (a:ℂ)*(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*ea P x.1:=by
   simp_rw[mul_assoc ((x.1.1 i:ℂ)*(x.2.1 j:ℂ)),←mul_sum,heP];ring
  have h2:∑ k:Fin p,((if k=i then x.2.1 j else 0:ℝ):ℂ) *
     ea (pderiv k P) x.1=(x.2.1 j:ℂ)*ea (pderiv i P) x.1:=by
   have hite:∀ k:Fin p,((if k=i then x.2.1 j else 0:ℝ):ℂ) *ea (pderiv k P) x.1 =
     if k=i then(x.2.1 j:ℂ)*ea (pderiv i P) x.1 else 0:=fun k=>by
    by_cases hk:k=i <;> simp[hk]
   simp_rw[hite,sum_ite_eq',mem_univ,ite_true]
  rw[h1,h2]
 have hdQ':HasDerivAt (fun t=>ea Q (act hp (bo i j t) x).2)
   ((b:ℂ)*(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*ea Q x.2 -
    (x.1.1 i:ℂ)*ea (pderiv j Q) x.2) 0:=by
  refine hdQ.congr_deriv ?_
  rw[hx0];simp only[ofReal_sub,ofReal_mul,sub_mul,sum_sub_distrib]
  have h1:∑ l:Fin q,(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*(x.2.1 l:ℂ) *ea (pderiv l Q) x.2 =
    (b:ℂ)*(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*ea Q x.2:=by
   simp_rw[mul_assoc ((x.1.1 i:ℂ)*(x.2.1 j:ℂ)),←mul_sum,heQ];ring
  have h2:∑ l:Fin q,((if l=j then x.1.1 i else 0:ℝ):ℂ) *
     ea (pderiv l Q) x.2=(x.1.1 i:ℂ)*ea (pderiv j Q) x.2:=by
   have hite:∀ l:Fin q,((if l=j then x.1.1 i else 0:ℝ):ℂ) *ea (pderiv l Q) x.2 =
     if l=j then(x.1.1 i:ℂ)*ea (pderiv j Q) x.2 else 0:=fun l=>by
    by_cases hl:l=j <;> simp[hl]
   simp_rw[hite,sum_ite_eq',mem_univ,ite_true]
  rw[h1,h2]
 have hx1:(act hp (bo i j 0) x).1=x.1:=congrArg Prod.fst hx0
 have hx2:(act hp (bo i j 0) x).2=x.2:=congrArg Prod.snd hx0
 have hPQ:HasDerivAt (fun t =>ea P (act hp (bo i j t) x).1*ea Q (act hp (bo i j t) x).2)
   (((a:ℂ)*(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*ea P x.1 -(x.2.1 j:ℂ)*ea (pderiv i P) x.1)*ea Q x.2 +
    ea P x.1*((b:ℂ)*(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*ea Q x.2 -
     (x.1.1 i:ℂ)*ea (pderiv j Q) x.2)) 0 :=
  (hdP'.mul hdQ').congr_deriv (by rw[hx1,hx2])
 refine(hw.mul hPQ).congr_deriv ?_
 rw[hw0,hx1,hx2,←bx hp hq s a b i j hP.1 hQ.1 x];ring
private lemma om (n:ℕ):(1:MvP (Fin n) ℂ)∈Hb n 0:=by
 refine⟨isHomogeneous_one _ _,?_⟩
 simp[la]
private lemma i1 {p q:ℕ}(hp:1≤p)(hq:1≤q) (hpq:3≤p+q) {a b:ℕ}{P:MvP (Fin p) ℂ} {Q:MvP (Fin q) ℂ}
  (hP:P∈Hb p a) (hQ:Q∈Hb q b) (i:Fin p) (j:Fin q) :
  ∫ x,bc (-((p+q-2:ℕ):ℂ)) a b i j P Q x ∂(pc hp hq)=0:=by
 have _:=ig hp hq
 have horth:∀{a' b':ℕ}{R:MvP (Fin p) ℂ} {S:MvP (Fin q) ℂ},R∈Hb p a'→S∈Hb q b'→(a'≠0∨b'≠0) →
    ∫ x,ea R x.1*ea S x.2 ∂(pc hp hq)=0:=by
  intro a' b' R S hR hS hne;rw[i2 hp hq _ _ (ce R) (ce S)]
  rcases hne with ha' | hb'
  · have h0:∫ u,ea R u ∂(sp hp)=0:=by
      simpa[ea] using ho0 hp ha' hR (om p)
    rw[h0,zero_mul]
  · have h0:∫ v,ea S v ∂(sp hq)=0:=by
      simpa[ea] using ho0 hq hb' hS (om q)
    rw[h0,mul_zero]
 have hint:∀(c:ℂ) (R:MvP (Fin p) ℂ) (S:MvP (Fin q) ℂ),
    Integrable (fun x:Sph p×Sph q=>c*(ea R x.1*ea S x.2))
      (pc hp hq):=fun c R S =>
  (continuous_const.mul (((ce R).comp continuous_fst).mul
    ((ce S).comp continuous_snd))).integrable_of_hasCompactSupport ((hcsK _))
 let s:ℂ := -((p+q-2:ℕ):ℂ);let cp:ℂ:=if a=0 then 0 else((p:ℂ)+2*(a:ℂ)-2)⁻¹
 let cq:ℂ:=if b=0 then 0 else((q:ℂ)+2*(b:ℂ)-2)⁻¹
 let g1:Sph p×Sph q→ℂ:=fun x=>(-s+(a:ℂ)+(b:ℂ)) *(ea (h7 p a i P) x.1*ea (h7 q b j Q) x.2)
 let g2:Sph p×Sph q→ℂ:=fun x=>if b=0 then 0 else
  cq*(-s+(a:ℂ)-(b:ℂ)-(q:ℂ)+2) *(ea (h7 p a i P) x.1*ea (pderiv j Q) x.2)
 let g3:Sph p×Sph q→ℂ:=fun x=>if a=0 then 0 else
  cp*(-s+(b:ℂ)-(a:ℂ)-(p:ℂ)+2) *(ea (pderiv i P) x.1*ea (h7 q b j Q) x.2)
 let g4:Sph p×Sph q→ℂ:=fun x=>if a=0∨b=0 then 0 else
  cp*cq*(-s-(a:ℂ)-(b:ℂ)-(p:ℂ)-(q:ℂ)+4) *(ea (pderiv i P) x.1*ea (pderiv j Q) x.2)
 have hi1:∫ x,g1 x ∂(pc hp hq)=0:=by
  dsimp only[g1];rw[integral_const_mul,horth (h5 hp hP i) (h5 hq hQ j)
      (Or.inl (Nat.succ_ne_zero a)),mul_zero]
 have hi2:∫ x,g2 x ∂(pc hp hq)=0:=by
  by_cases hb:b=0
  · simp[g2,hb]
  · simp only[g2,if_neg hb,integral_const_mul]
    rw[horth (h5 hp hP i) (pm hQ j) (Or.inl (Nat.succ_ne_zero a)),mul_zero]
 have hi3:∫ x,g3 x ∂(pc hp hq)=0:=by
  by_cases ha:a=0
  · simp[g3,ha]
  · simp only[g3,if_neg ha,integral_const_mul]
    rw[horth (pm hP i) (h5 hq hQ j) (Or.inr (Nat.succ_ne_zero b)),mul_zero]
 have hi4:∫ x,g4 x ∂(pc hp hq)=0:=by
  by_cases hab:a=0∨b=0
  · simp[g4,hab]
  · simp only[g4,if_neg hab,integral_const_mul]
    by_cases h11:a=1∧b=1
    · rcases h11 with ⟨rfl,rfl⟩
      have hc : -s-((1:ℕ):ℂ)-((1:ℕ):ℂ)-(p:ℂ)-(q:ℂ)+4=0:=by
       have hI:((p+q-2:ℕ):ℂ)=(p:ℂ)+(q:ℂ)-2:=by
        rw[cast_sub (show 2≤p+q by omega),cast_add];norm_num
       dsimp only[s];rw[hI];push_cast;ring
      rw[hc,mul_zero,zero_mul]
    · rw[horth (pm hP i) (pm hQ j) (by omega),mul_zero]
 have hint1:Integrable g1 (pc hp hq):=hint _ _ _
 have hint2:Integrable g2 (pc hp hq):=by
  by_cases hb:b=0
  · simp[g2,hb]
  · simp only[g2,if_neg hb];exact hint _ _ _
 have hA:Integrable g3 (pc hp hq):=by
  by_cases ha:a=0
  · simp[g3,ha]
  · simp only[g3,if_neg ha];exact hint _ _ _
 have hE:Integrable g4 (pc hp hq):=by
  by_cases hab:a=0∨b=0
  · simp[g4,hab]
  · simp only[g4,if_neg hab];exact hint _ _ _
 change ∫ x,(((g1+g2)+g3) x+g4 x)∂(pc hp hq)=0;rw[integral_add ((hint1.add hint2).add hA) hE]
 change(∫ x,((g1+g2) x+g3 x)∂(pc hp hq))+_=0;rw[integral_add (hint1.add hint2) hA]
 change((∫ x,(g1 x+g2 x)∂(pc hp hq))+_)+_=0;rw[integral_add hint1 hint2,hi1,hi2,hi3,hi4]
 simp
private def bi (α : ℝ):ℕ→ℝ
 | 0=>1
 | r+1=>bi α r*(α - (r:ℝ))/((r+1:ℕ):ℝ)
private lemma bs (α : ℝ)(r:ℕ) : ((r+1:ℕ):ℝ)*bi α (r+1) = α * bi (α - 1) r:=by
 induction r with
 | zero=>simp[bi]
 | succ r ih =>
   have hr2:((r+1+1:ℕ):ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
   have hr1:((r+1:ℕ):ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
   rw[bi,mul_div_cancel₀ _ hr2,bi]
   calc bi α (r+1)*(α - ((r+1:ℕ):ℝ))
       = (((r+1:ℕ):ℝ)*bi α (r+1))*(α - ((r+1:ℕ):ℝ)) /
          ((r+1:ℕ):ℝ):=by field_simp [hr1]
     _ = α * (bi (α - 1) r*(α - 1-(r:ℝ))/((r+1:ℕ):ℝ)):=by
         rw[ih];push_cast;ring
private lemma bw (α : ℝ) : Summable (fun r:ℕ => |bi α r| * (3/5:ℝ)^r):=by
 let K:ℕ:=Nat.ceil (4 * |α|)+4
 have hstep:∀ r:ℕ,K≤r → |bi α (r+1)| * (3/5:ℝ)^(r+1) ≤
      (3/4:ℝ)*(|bi α r| * (3/5:ℝ)^r):=fun r hr=>by
  have h1:4 * |α| ≤ (Nat.ceil (4 * |α|):ℝ):=Nat.le_ceil _;have h2:(K:ℝ)≤(r:ℝ):=cast_le.mpr hr
  have h3:(K:ℝ)=(Nat.ceil (4 * |α|):ℝ)+4:=by simp[K]
  have hE : |α - (r:ℝ)| / ((r+1:ℕ):ℝ)*(3/5:ℝ)≤3/4:=by
    have habs : |α - (r:ℝ)| ≤ |α| + (r:ℝ):=by
      simpa[sub_eq_add_neg] using abs_add_le α (-(r:ℝ))
    have hrp:(0:ℝ)<((r+1:ℕ):ℝ):=cast_pos.mpr (by omega)
    rw[div_mul_eq_mul_div,div_le_iff₀ hrp]
    have hr1:((r+1:ℕ):ℝ)=(r:ℝ)+1:=by push_cast;ring
    rw[hr1];nlinarith[abs_nonneg α]
  rw[bi,abs_div,abs_mul,Nat.abs_cast,pow_succ]
  calc |bi α r| * |α - (r:ℝ)| / ((r+1:ℕ):ℝ)*((3/5:ℝ)^r*(3/5))
      = (|α - (r:ℝ)| / ((r+1:ℕ):ℝ)*(3/5)) *
          (|bi α r| * (3/5:ℝ)^r):=by ring
    _ ≤ (3/4:ℝ)*(|bi α r| * (3/5:ℝ)^r) :=
        mul_le_mul_of_nonneg_right hE (mul_nonneg (abs_nonneg _) (by positivity))
 let C:ℝ := |bi α K| * (3/5:ℝ)^K
 have hA:∀ m:ℕ,|bi α (m+K)| * (3/5:ℝ)^(m+K)≤C*(3/4:ℝ)^m:=by
  intro m;induction m with
  | zero=>simp[C]
  | succ m ih =>
    rw[Nat.succ_add]
    calc |bi α (m+K+1)| * (3/5:ℝ)^(m+K+1)
        ≤ (3/4:ℝ)*(|bi α (m+K)| * (3/5:ℝ)^(m+K)) :=hstep (m+K) (Nat.le_add_left K m)
      _ ≤ (3/4:ℝ)*(C*(3/4:ℝ)^m):=mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = C*(3/4:ℝ)^(m+1):=by ring
 rw[←summable_nat_add_iff K]
 exact Summable.of_nonneg_of_le (fun _=>mul_nonneg (abs_nonneg _) (by positivity)) hA
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C)
private lemma b7 {y h:ℝ}(hy : |y| ≤ 1/2)(hh : |h| ≤ 1/10)(m:ℕ) :
  |(y+h)^(m+1)-y^(m+1)-((m+1:ℕ):ℝ)*y^m*h| ≤
    ((m+1:ℕ):ℝ)*(m:ℝ)*(3/5:ℝ)^(m-1) * |h| ^ 2:=by
 have hlip:∀ z∈Set.uIcc y (y+h), |((m+1:ℕ):ℝ)*z^m-((m+1:ℕ):ℝ)*y^m| ≤
     ((m+1:ℕ):ℝ)*(m:ℝ)*(3/5:ℝ)^(m-1) * |h| := fun z hz=>by
  rcases m with _ | k
  · simp
  · have hzy : |z-y| ≤ |h| ∧ |z| ≤ 3/5:=by
     rcases abs_le.mp hy with ⟨hy1,hy2⟩
     rcases abs_le.mp hh with ⟨hh1,hh2⟩
     rcases le_total 0 h with h0 | h0
     · have hA:y≤y+h:=by linarith
       rw[uIcc_of_le hA] at hz;rcases hz with ⟨hz1,hz2⟩
       exact⟨by rw[abs_of_nonneg (by linarith),abs_of_nonneg h0];linarith,
        abs_le.mpr ⟨by linarith,by linarith⟩⟩
     · have hA:y+h≤y:=by linarith
       rw[uIcc_of_ge hA] at hz;rcases hz with ⟨hz1,hz2⟩
       exact⟨by rw[abs_of_nonpos (by linarith),abs_of_nonpos h0];linarith,
        abs_le.mpr ⟨by linarith,by linarith⟩⟩
    have hzm : |z^(k+1)-y^(k+1)| ≤
       ((k+1:ℕ):ℝ)*(3/5:ℝ)^k * |z-y| := by
     have hdb:∀ w∈Set.uIcc y z,
        ‖((k+1:ℕ):ℝ)*w^k‖≤((k+1:ℕ):ℝ)*(3/5:ℝ)^k:=fun w hw=>by
       have hwa : |w| ≤ 3/5:=by
        rcases abs_le.mp hy with ⟨hy1,hy2⟩
        rcases abs_le.mp hzy.2 with ⟨hz1,hz2⟩
        rcases le_total y z with hyz | hyz
        · rw[uIcc_of_le hyz] at hw;rcases hw with ⟨hw1,hw2⟩
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        · rw[uIcc_of_ge hyz] at hw;rcases hw with ⟨hw1,hw2⟩
          exact abs_le.mpr ⟨by linarith,by linarith⟩
       rw[norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (cast_nonneg _)]
       exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) hwa k) (cast_nonneg _)
     rcases le_total y z with hyz | hyz
     · simpa[norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f:=fun w:ℝ=>w^(k+1))
          (f':=fun w:ℝ=>((k+1:ℕ):ℝ)*w^k) (s:=Icc y z)
          (fun w _=>(hasDerivAt_pow (k+1) w).hasDerivWithinAt)
          (fun w hw=>hdb w (by rwa[uIcc_of_le hyz]))
          (convex_Icc y z) (left_mem_Icc.mpr hyz) (right_mem_Icc.mpr hyz)
     · have:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f:=fun w:ℝ=>w^(k+1))
        (f':=fun w:ℝ=>((k+1:ℕ):ℝ)*w^k) (s:=Icc z y)
        (fun w _=>(hasDerivAt_pow (k+1) w).hasDerivWithinAt)
        (fun w hw=>hdb w (by rwa[uIcc_of_ge hyz]))
        (convex_Icc z y) (left_mem_Icc.mpr hyz) (right_mem_Icc.mpr hyz)
       simpa only[norm_eq_abs,abs_sub_comm y z,abs_sub_comm (y^(k+1)) (z^(k+1))] using this
    rw[←mul_sub,abs_mul,abs_of_nonneg (cast_nonneg _),Nat.add_sub_cancel,
     mul_assoc ((k+1+1:ℕ):ℝ),mul_assoc ((k+1+1:ℕ):ℝ)]
    exact mul_le_mul_of_nonneg_left
     (hzm.trans (mul_le_mul_of_nonneg_left hzy.1 (by positivity))) (cast_nonneg _)
 let ϕ : ℝ→ℝ:=fun z=>z^(m+1)-((m+1:ℕ):ℝ)*y^m*z
 have hϕd:∀ z:ℝ,HasDerivAt ϕ
    (((m+1:ℕ):ℝ)*z^m-((m+1:ℕ):ℝ)*y^m) z:=fun z =>
  ((hasDerivAt_pow (m+1) z).sub
    ((hasDerivAt_id z).const_mul (((m+1:ℕ):ℝ)*y^m))).congr_deriv (by simp)
 have hmv : |ϕ (y+h) - ϕ y| ≤
    (((m+1:ℕ):ℝ)*(m:ℝ)*(3/5:ℝ)^(m-1) * |h|) * |h| := by
  rcases le_total 0 h with h0 | h0
  · have hA:y≤y+h:=by linarith
    have hbd:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
     (s:=Icc y (y+h)) (fun z _=>(hϕd z).hasDerivWithinAt)
     (fun z hz=>by rw[norm_eq_abs];exact hlip z (by rwa[uIcc_of_le hA]))
     (convex_Icc y (y+h)) (left_mem_Icc.mpr hA) (right_mem_Icc.mpr hA)
    rwa[norm_eq_abs,norm_eq_abs,add_sub_cancel_left] at hbd
  · have hA:y+h≤y:=by linarith
    have hbd:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
     (s:=Icc (y+h) y) (fun z _=>(hϕd z).hasDerivWithinAt)
     (fun z hz=>by rw[norm_eq_abs];exact hlip z (by rwa[uIcc_of_ge hA]))
     (convex_Icc (y+h) y) (left_mem_Icc.mpr hA) (right_mem_Icc.mpr hA)
    rw[norm_sub_rev,norm_eq_abs,norm_eq_abs,show y-(y+h) = -h by ring,abs_neg] at hbd
    exact hbd
 rw[show(y+h)^(m+1)-y^(m+1)-((m+1:ℕ):ℝ)*y^m*h =ϕ (y+h) - ϕ y by dsimp only[ϕ];ring]
 exact hmv.trans (le_of_eq (by ring))
private lemma bt (α : ℝ) : ∀ ε : ℝ,0 < ε → ∃ N:ℕ,∀ n:ℕ,N≤n→∀ y:ℝ,|y| ≤ 1/2 →
     |(∑ r∈range n,bi α r*y^r)-(1+y) ^ α| < ε := by
 have hE:Summable (fun r:ℕ => |bi α r| * (1/2:ℝ)^r) :=
   Summable.of_nonneg_of_le (fun _=>mul_nonneg (abs_nonneg _) (by positivity))
     (fun r=>mul_le_mul_of_nonneg_left
       (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (abs_nonneg _))
     (bw α)
 have hA:∀ α' y:ℝ,|y| ≤ 3/5→Summable (fun r:ℕ=>bi α' r*y^r) :=
   fun α' y hy=>Summable.of_norm_bounded (bw α') fun r=>by
     rw[norm_eq_abs,abs_mul,abs_pow]
     exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy r) (abs_nonneg _)
 let S:ℝ→ℝ→ℝ:=fun α' y=>∑' r:ℕ,bi α' r*y^r
 have hderiv:∀ y:ℝ,|y| ≤ 1/2→HasDerivAt (S α) (α * S (α - 1) y) y:=by
   intro y hy
   let bd2:ℕ→ℝ:=fun m=>match m with
     | 0=>0
     | k+1 => |α| * |α - 1| * (|bi (α - 2) k| * (3/5:ℝ)^k)
   have z4:Summable bd2:=(summable_nat_add_iff 1).mp ((bw (α - 2)).mul_left (|α| * |α - 1|))
   let C2:ℝ:=∑' m,bd2 m
   have hC2:0≤C2:=tsum_nonneg fun m=>by
     rcases m with _ | k
     · simp[bd2]
     · simp only[bd2];positivity
   rw[hasDerivAt_iff_tendsto_slope_zero,Metric.tendsto_nhds];intro ε hε
   refine eventually_nhdsWithin_iff.mpr<|eventually_nhds_iff.mpr
     ⟨min (1/10) (ε / (C2+1)),lt_min (by norm_num) (by positivity),fun {h} hh hne => ?_⟩
   have hh_ne:h≠0:=hne;simp only[dist_eq,sub_zero] at hh
   have hh1 : |h| ≤ 1/10:=(lt_of_lt_of_le hh (min_le_left _ _)).le
   have hhd : |h| < ε / (C2+1):=lt_of_lt_of_le hh (min_le_right _ _)
   have hyh : |y+h| ≤ 3/5:=abs_le.mpr ⟨by linarith[(abs_le.mp hy).1,(abs_le.mp hh1).1],
      by linarith[(abs_le.mp hy).2,(abs_le.mp hh1).2]⟩
   have hW:HasSum (fun m:ℕ=>bi α (m+1)*(y+h)^(m+1))
       (S α (y+h)-1):=by
     have:=(hasSum_nat_add_iff' (f:=fun r=>bi α r*(y+h)^r) 1).mpr (hA α (y+h) hyh).hasSum
     simpa[S,Finset.sum_range_one,bi] using this
   have z3:HasSum (fun m:ℕ=>bi α (m+1)*y^(m+1)) (S α y-1):=by
     have:=(hasSum_nat_add_iff' (f:=fun r=>bi α r*y^r) 1).mpr (hA α y (by linarith)).hasSum
     simpa[S,Finset.sum_range_one,bi] using this
   have z5:HasSum (fun m:ℕ=>bi α (m+1)*(((m+1:ℕ):ℝ)*y^m))
       (α * S (α - 1) y) :=
     ((hA (α - 1) y (by linarith)).hasSum.mul_left α).congr_fun fun m=>by
       rw[←mul_assoc,mul_comm (bi α (m+1)),bs];ring
   let rem:ℕ→ℝ:=fun m=>h⁻¹ * (bi α (m+1)*(y+h)^(m+1) -bi α (m+1)*y^(m+1)) -
     bi α (m+1)*(((m+1:ℕ):ℝ)*y^m)
   have hI:HasSum rem (h⁻¹ * (S α (y+h)-S α y) - α * S (α - 1) y):=by
     have h0:=((hW.sub z3).mul_left h⁻¹).sub z5;rw[sub_sub_sub_cancel_right] at h0;exact h0
   have hT:∀ m:ℕ,‖rem m‖≤bd2 m * |h| := fun m=>by
     have hha:0 < |h| := abs_pos.mpr hh_ne
     have z2:rem m=h⁻¹ * (bi α (m+1) *
         ((y+h)^(m+1)-y^(m+1)-((m+1:ℕ):ℝ)*y^m*h)):=by
       dsimp only[rem];field_simp [hh_ne]
     rw[z2,norm_eq_abs,abs_mul,abs_mul,abs_inv]
     have h1 : |h|⁻¹ * (|bi α (m+1)| * |(y+h)^(m+1)-y^(m+1)-((m+1:ℕ):ℝ)*y^m*h|) ≤
         |bi α (m+1)| * ((m+1:ℕ):ℝ)*(m:ℝ) *
           (3/5:ℝ)^(m-1) * |h| := by
       calc |h|⁻¹ * (|bi α (m+1)| *
             |(y+h)^(m+1)-y^(m+1)-((m+1:ℕ):ℝ)*y^m*h|)
           ≤ |h|⁻¹ * (|bi α (m+1)| *
             (((m+1:ℕ):ℝ)*(m:ℝ)*(3/5:ℝ)^(m-1) * |h| ^ 2)) :=
             mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b7 hy hh1 m) (abs_nonneg _))
               (inv_nonneg.mpr hha.le)
         _ = _:=by field_simp [hha.ne']
     refine h1.trans (le_of_eq ?_)
     rcases m with _ | k
     · simp[bd2]
     · simp only[bd2,Nat.add_sub_cancel]
       have hb1:((k+1+1:ℕ):ℝ)*bi α (k+1+1) =
           α * bi (α - 1) (k+1):=bs α (k+1)
       have hb2:((k+1:ℕ):ℝ)*bi (α - 1) (k+1) =
           (α - 1)*bi (α - 2) k:=by
         simpa[show α - 1-1 = α - 2 by ring] using bs (α - 1) k
       have hprod:bi α (k+1+1)*((k+1+1:ℕ):ℝ)*((k+1:ℕ):ℝ) =
           α * (α - 1)*bi (α - 2) k:=by
         calc bi α (k+1+1)*((k+1+1:ℕ):ℝ)*((k+1:ℕ):ℝ)
             = (((k+1+1:ℕ):ℝ)*bi α (k+1+1))*((k+1:ℕ):ℝ):=by
               ring
           _ = α * (((k+1:ℕ):ℝ)*bi (α - 1) (k+1)):=by rw[hb1];ring
           _ = α * (α - 1)*bi (α - 2) k:=by rw[hb2];ring
       have habs:=congrArg abs hprod
       rw[abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast,abs_mul,abs_mul] at habs;rw[habs];ring
   rw[dist_eq,smul_eq_mul,←hI.tsum_eq]
   have hle : |∑' m,rem m| ≤ C2 * |h| := by
     calc |∑' m,rem m| ≤ ∑' m,‖rem m‖:=norm_tsum_le_tsum_norm hI.summable.norm
       _ ≤ ∑' m,bd2 m * |h| := hI.summable.norm.tsum_le_tsum hT (z4.mul_right |h|)
       _ = C2 * |h| := tsum_mul_right
   refine lt_of_le_of_lt hle ?_
   calc C2 * |h| ≤ (C2+1) * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
     _ < (C2+1)*(ε / (C2+1)):=mul_lt_mul_of_pos_left hhd (by positivity)
     _ = ε := mul_div_cancel₀ ε (by positivity)
 have hrel:∀ y:ℝ,|y| ≤ 1/2→(1+y)*S (α - 1) y=S α y:=by
   intro y hy
   have hy' : |y| ≤ 3/5:=by linarith
   have hs1:=(hA (α - 1) y hy').hasSum
   have hs2:HasSum (fun r:ℕ=>bi (α - 1) r*y^(r+1)) (y*S (α - 1) y) :=
     (hs1.mul_left y).congr_fun fun r=>by rw[pow_succ];ring
   have hZ:∀ r:ℕ,bi (α - 1) (r+1)+bi (α - 1) r=bi α (r+1):=by
     intro r
     have z6:∀ m:ℕ,bi (α - 1) m+(if m=0 then 0 else bi (α - 1) (m-1)) =
         bi α m:=by
       intro m;induction m with
       | zero=>simp[bi]
       | succ m ih =>
         rcases m with _ | k
         · simp[bi]
         · simp only[Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at ih ⊢
           change bi (α - 1) (k+1)*(α - 1-((k+1:ℕ):ℝ)) /((k+1+1:ℕ):ℝ) +
             bi (α - 1) k*(α - 1-(k:ℝ))/((k+1:ℕ):ℝ) =
             bi α (k+1)*(α - ((k+1:ℕ):ℝ))/((k+1+1:ℕ):ℝ)
           rw[←ih]
           have hbk:bi (α - 1) (k+1) =
             bi (α - 1) k*(α - 1-(k:ℝ))/((k+1:ℕ):ℝ):=rfl
           rw[hbk]
           have hk1:((k+1:ℕ):ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
           have hk2:((k+1+1:ℕ):ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
           field_simp [hk1,hk2];push_cast;ring
     simpa using z6 (r+1)
   have hV:HasSum (fun r:ℕ=>bi (α - 1) (r+1)*y^(r+1))
       (S (α - 1) y-1):=by
     have:=(hasSum_nat_add_iff' (f:=fun r=>bi (α - 1) r*y^r) 1).mpr hs1
     simpa[S,Finset.sum_range_one,bi] using this
   have hadd:=hV.add hs2
   have hfn:(fun r:ℕ=>bi (α - 1) (r+1)*y^(r+1) +bi (α - 1) r*y^(r+1)) =
       fun r:ℕ=>bi α (r+1)*y^(r+1) :=
     funext fun r=>by rw[←add_mul,hZ]
   rw[hfn] at hadd
   have hα : HasSum (fun r:ℕ=>bi α (r+1)*y^(r+1)) (S α y-1):=by
     have:=(hasSum_nat_add_iff' (f:=fun r=>bi α r*y^r) 1).mpr (hA α y hy').hasSum
     simpa[S,Finset.sum_range_one,bi] using this
   have heq:=hadd.unique hα;linarith
 have z1:∀ y:ℝ,|y| ≤ 1/2→S α y=(1+y) ^ α := by
   let g:ℝ→ℝ:=fun z=>(1+z)^(-α)*S α z
   have hg':∀ z∈Icc (-(1/2:ℝ)) (1/2),HasDerivAt g 0 z:=by
     intro z hz;have hza : |z| ≤ 1/2:=abs_le.mpr hz
     have h1z:0<1+z:=by linarith[hz.1]
     have hd1:HasDerivAt (fun w:ℝ=>(1+w)^(-α)) ((-α)*(1+z)^(-α - 1)) z :=
       (((hasDerivAt_id z).const_add 1).rpow_const (Or.inl h1z.ne')).congr_deriv (by simp)
     refine(hd1.mul (hderiv z hza)).congr_deriv ?_
     have hrp:(1+z)^(-α)=(1+z)^(-α - 1)*(1+z):=by
       rw[←Real.rpow_add_one h1z.ne'];congr 1;ring
     rw[hrp,mul_assoc ((1+z)^(-α - 1)),mul_left_comm (1+z) α,hrel z hza];ring
   have hconst:∀ y:ℝ,|y| ≤ 1/2→g y=g 0:=fun y hy =>
     (convex_Icc (-(1/2:ℝ)) (1/2)).is_const_of_fderivWithin_eq_zero
       (fun z hz=>(hg' z hz).differentiableAt.differentiableWithinAt)
       (fun z hz=>by
         exact((hg' z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin
           (uniqueDiffOn_Icc (by norm_num) z hz)).trans (by ext;simp))
       (abs_le.mp hy) (by constructor <;> norm_num)
   have hg0:g 0=1:=by
     have hs0:HasSum (fun r:ℕ=>bi α r*(0:ℝ)^r) 1:=by
       simpa[bi] using hasSum_single (f:=fun r:ℕ=>bi α r*(0:ℝ)^r) 0
         (fun r hr=>by rw[zero_pow hr,mul_zero])
     simp[g,S,hs0.tsum_eq]
   intro y hy
   have h1y:0<1+y:=by linarith[(abs_le.mp hy).1]
   have hgy:(1+y)^(-α)*S α y=1:=(hconst y hy).trans hg0
   calc S α y=(1+y) ^ α * ((1+y)^(-α)*S α y):=by
         rw[←mul_assoc,←rpow_add h1y,add_neg_cancel,rpow_zero,one_mul]
     _ = (1+y) ^ α := by rw[hgy,mul_one]
 intro ε hε;obtain⟨N,hN⟩:=tendsto_atTop.mp hE.hasSum.tendsto_sum_nat ε hε
 refine⟨N,fun n hn y hy => ?_⟩
 rw[←z1 y hy]
 have hts:(∑ r∈range n,bi α r*y^r)-S α y =
     -(∑' r:ℕ,bi α (r+n)*y^(r+n)):=by
   have:=((hA α y (by linarith)).sum_add_tsum_nat_add n).symm
   change S α y=_ at this;linarith
 have z7:(∑' r:ℕ,|bi α (r+n)| * (1/2:ℝ)^(r+n)) < ε := by
   have h1:dist (∑ r∈range n,|bi α r| * (1/2:ℝ)^r)
       (∑' r,|bi α r| * (1/2:ℝ)^r) < ε := hN n hn
   rw[dist_eq] at h1;have h2:=(hE.sum_add_tsum_nat_add n).symm
   have hnn:0≤∑' r:ℕ,|bi α (r+n)| * (1/2:ℝ)^(r+n) :=
     tsum_nonneg fun _=>mul_nonneg (abs_nonneg _) (by positivity)
   rw[abs_of_nonpos (by linarith)] at h1;linarith
 rw[hts,abs_neg]
 refine lt_of_le_of_lt ?_ z7
 have hsn:Summable (fun r:ℕ=>bi α (r+n)*y^(r+n)) :=
   (summable_nat_add_iff n).mpr (hA α y (by linarith))
 have z0:Summable (fun r:ℕ => |bi α (r+n)| * (1/2:ℝ)^(r+n)) :=(summable_nat_add_iff n).mpr hE
 calc |∑' r:ℕ,bi α (r+n)*y^(r+n)|
     ≤ ∑' r:ℕ,‖bi α (r+n)*y^(r+n)‖:=norm_tsum_le_tsum_norm hsn.norm
   _ ≤ ∑' r:ℕ,|bi α (r+n)| * (1/2:ℝ)^(r+n) :=
       hsn.norm.tsum_le_tsum (fun r=>by
         rw[norm_eq_abs,abs_mul,abs_pow]
         exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy _) (abs_nonneg _))
         z0
private def pd (p q:ℕ):Subalgebra ℂ (Sph p×Sph q→ℂ) :=
 Algebra.adjoin ℂ ({f | ∃ P:MvP (Fin p) ℂ,f=fun x=>ea P x.1} ∪
  {f | ∃ Q:MvP (Fin q) ℂ,f=fun x=>ea Q x.2})
private lemma eu {n:ℕ}(P:MvP (Fin n) ℂ) : (fun u:Sph n=>ea P u)∈Submodule.span ℂ
   {g:Sph n→ℂ | ∃(a:ℕ) (R:MvP (Fin n) ℂ),R∈Hb n a∧g=ea R}:=by
 classical
 let d:=P.totalDegree
 have hsum:P=∑ a∈range (d+1),homogeneousComponent a P :=(sum_homogeneousComponent P).symm
 rw[hsum,show(fun u=>ea (∑ a∈range (d+1),homogeneousComponent a P) u) =
   ∑ a∈range (d+1),fun u=>ea (homogeneousComponent a P) u from
  funext fun u=>by simp[ea,map_sum]]
 refine Submodule.sum_mem _ fun a _=>?_
 obtain⟨H,hH,_,_,hdec⟩:=hh0 a (homogeneousComponent_isHomogeneous a P)
 have hev:(fun u=>ea (homogeneousComponent a P) u) =
   ∑ k∈range (a+1),ea (H k):=funext fun u=>by
  rw[hdec u,Finset.sum_apply]
 rw[hev]
 exact Submodule.sum_mem _ fun k _=>subset_span ⟨k,H k,hH k,rfl⟩
private lemma pip {p q:ℕ}{f:Sph p×Sph q→ℂ}(hf:f∈pd p q) : f∈Submodule.span ℂ {g:Sph p×Sph q→ℂ |
    ∃(a b:ℕ) (P:MvP (Fin p) ℂ) (Q:MvP (Fin q) ℂ),
      P∈Hb p a∧Q∈Hb q b∧g=fun x=>ea P x.1*ea Q x.2}:=by
 let S:Set (Sph p×Sph q→ℂ):={g | ∃(P:MvP (Fin p) ℂ) (Q:MvP (Fin q) ℂ),g=fun x=>ea P x.1*ea Q x.2}
 have h1:f∈Submodule.span ℂ S:=by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
  · rintro g (⟨P,rfl⟩ | ⟨Q,rfl⟩)
    · exact subset_span ⟨P,1,funext fun x=>by simp[ea]⟩
    · exact subset_span ⟨1,Q,funext fun x=>by simp[ea]⟩
  · intro c;exact subset_span ⟨C c,1,funext fun x=>by simp[ea]⟩
  · intro _ _ _ _ h₁ h₂;exact Submodule.add_mem _ h₁ h₂
  · intro g₁ g₂ _ _ h₁ h₂
    refine span_induction ?_ (by rw[zero_mul];exact Submodule.zero_mem (Submodule.span ℂ S))
      (fun _ _ _ _ hu₁ hu₂=>by rw[add_mul];exact Submodule.add_mem _ hu₁ hu₂)
      (fun c _ _ hu=>by rw[smul_mul_assoc];exact Submodule.smul_mem _ c hu) h₁
    rintro _ ⟨P1,Q1,rfl⟩
    refine span_induction ?_ (by rw[mul_zero];exact Submodule.zero_mem _)
      (fun _ _ _ _ hv₁ hv₂=>by rw[mul_add];exact Submodule.add_mem _ hv₁ hv₂)
      (fun c _ _ hv=>by rw[mul_smul_comm];exact Submodule.smul_mem _ c hv) h₂
    rintro _ ⟨P2,Q2,rfl⟩
    exact subset_span ⟨P1*P2,Q1*Q2,funext fun x=>by
      simp only[Pi.mul_apply,em];ring⟩
 refine span_induction ?_ (Submodule.zero_mem _)
  (fun _ _ _ _=>Submodule.add_mem _) (fun c _ _=>Submodule.smul_mem _ c) h1
 rintro _ ⟨P,Q,rfl⟩
 let Tset:Set (Sph p×Sph q→ℂ):={g | ∃(a b:ℕ) (R:MvP (Fin p) ℂ) (T:MvP (Fin q) ℂ),
    R∈Hb p a∧T∈Hb q b∧g=fun x=>ea R x.1*ea T x.2}
 refine span_induction (p:=fun u _ =>
    (fun x:Sph p×Sph q=>u x.1*ea Q x.2)∈Submodule.span ℂ Tset) ?_
  (by convert Submodule.zero_mem (Submodule.span ℂ Tset) using 1;ext;exact zero_mul _)
  (fun u₁ u₂ _ _ hu₁ hu₂=>by
    have:(fun x:Sph p×Sph q=>(u₁+u₂) x.1*ea Q x.2) =
       (fun x=>u₁ x.1*ea Q x.2)+(fun x=>u₂ x.1*ea Q x.2) :=
      funext fun _=>add_mul _ _ _
    rw[this];exact Submodule.add_mem _ hu₁ hu₂)
  (fun c u _ hu=>by
    have:(fun x:Sph p×Sph q=>(c•u) x.1*ea Q x.2) =
       c•(fun x=>u x.1*ea Q x.2):=funext fun _=>mul_assoc _ _ _
    rw[this];exact Submodule.smul_mem _ c hu)
  (eu P)
 rintro _ ⟨a,R,hR,rfl⟩
 refine span_induction (p:=fun v _ =>
    (fun x:Sph p×Sph q=>ea R x.1*v x.2)∈Submodule.span ℂ Tset) ?_
  (by convert Submodule.zero_mem (Submodule.span ℂ Tset) using 1;ext;exact mul_zero _)
  (fun v1 v2 _ _ hv₁ hv₂=>by
    have:(fun x:Sph p×Sph q=>ea R x.1*(v1+v2) x.2) =
       (fun x=>ea R x.1*v1 x.2)+(fun x=>ea R x.1*v2 x.2) :=
      funext fun _=>mul_add _ _ _
    rw[this];exact Submodule.add_mem _ hv₁ hv₂)
  (fun c v _ hv=>by
    have:(fun x:Sph p×Sph q=>ea R x.1*(c•v) x.2) =
       c•(fun x=>ea R x.1*v x.2):=funext fun _=>mul_left_comm _ _ _
    rw[this];exact Submodule.smul_mem _ c hv)
  (eu Q)
 rintro _ ⟨b,T,hT,rfl⟩;exact subset_span ⟨a,b,R,T,hR,hT,rfl⟩
private lemma it {p q:ℕ}(hp:1≤p)(hq:1≤q) (hpq:3≤p+q) (i:Fin p) (j:Fin q)
   {f:Sph p×Sph q→ℂ}(hf:f∈pd p q) :
   ∃ f':C(Sph p×Sph q,ℂ),
     (∀ x,HasDerivAt (fun t:ℝ =>((rad (bo i j t) x^(-((p+q-2:ℕ):ℝ)):ℝ):ℂ) *
          f (act hp (bo i j t) x)) (f' x) 0) ∧
     ∫ x,f' x ∂(pc hp hq)=0:=by
 have _:=ig hp hq
 refine span_induction ?_ ?_ ?_ ?_ (pip hf)
 · rintro _ ⟨a,b,P,Q,hP,hQ,rfl⟩
   let m:=p+q-2
   have hcont:Continuous (fun x=>bc (-((m:ℕ):ℂ)) a b i j P Q x):=by
     dsimp only[bc]
     have hc:∀(R:MvP (Fin p) ℂ) (S:MvP (Fin q) ℂ),
         Continuous (fun x:Sph p×Sph q=>ea R x.1*ea S x.2) :=
       fun R S=>((ce R).comp continuous_fst).mul ((ce S).comp continuous_snd)
     refine(((continuous_const.mul (hc _ _)).add ?_).add ?_).add ?_
     · by_cases hb:b=0 <;> simp only[hb,ite_true,ite_false]
       · exact continuous_const
       · exact continuous_const.mul (hc _ _)
     · by_cases ha:a=0 <;> simp only[ha,ite_true,ite_false]
       · exact continuous_const
       · exact continuous_const.mul (hc _ _)
     · by_cases hab:a=0∨b=0 <;> simp only[hab,ite_true,ite_false]
       · exact continuous_const
       · exact continuous_const.mul (hc _ _)
   refine⟨⟨_,hcont⟩,fun x => ?_,i1 hp hq hpq hP hQ i j⟩
   have hr0:rad (bo i j 0) x=1:=by simp[bo,eb,rj]
   have hw:HasDerivAt (fun t:ℝ=>((rad (bo i j t) x^(-(m:ℝ)):ℝ):ℂ))
       (-(-((m:ℕ):ℂ))*((x.1.1 i:ℂ)*(x.2.1 j:ℂ))) 0:=by
     have hwr:HasDerivAt (fun t:ℝ=>rad (bo i j t) x^(-(m:ℝ)))
         ((-(m:ℝ))*(-(x.1.1 i*x.2.1 j))) 0 :=
       ((hr3 i j x).rpow_const (Or.inl (by rw[hr0];norm_num))).congr_deriv (by simp[hr0];ring)
     exact hwr.ofReal_comp.congr_deriv (by push_cast;ring)
   exact hbh hp hq hP hQ i j x (by simp[hr0]) hw
 · exact⟨0,fun x=>by simpa using hasDerivAt_const (0:ℝ) (0:ℂ),by simp⟩
 · rintro g₁ g₂ _ _ ⟨f₁',hd₁,hi₁⟩ ⟨f₂',hd₂,hi₂⟩
   refine⟨f₁'+f₂',fun x=>by
     simp only[Pi.add_apply,mul_add,ContinuousMap.add_apply]
     exact HasDerivAt.add (hd₁ x) (hd₂ x),?_⟩
   change ∫ x,f₁' x+f₂' x ∂(pc hp hq)=0
   rw[integral_add (f₁'.continuous.integrable_of_hasCompactSupport ((hcsK _)))
     (f₂'.continuous.integrable_of_hasCompactSupport ((hcsK _))),
     hi₁,hi₂,add_zero]
 · rintro c g _ ⟨f',hd,hi⟩
   refine⟨c•f',fun x => ?_,?_⟩
   · have hfn:(fun t:ℝ =>((rad (bo i j t) x^(-((p+q-2:ℕ):ℝ)):ℝ):ℂ) *(c•g) (act hp (bo i j t) x)) =
         fun t=>c*(((rad (bo i j t) x^(-((p+q-2:ℕ):ℝ)):ℝ):ℂ) *
          g (act hp (bo i j t) x)):=funext fun _=>by
       simp only[Pi.smul_apply,smul_eq_mul];ring
     rw[hfn];exact(hd x).const_mul c
   · change ∫ x,c*f' x ∂(pc hp hq)=0
     rw[integral_const_mul,hi,mul_zero]
private lemma b3 {p q:ℕ}(i:Fin p)(j:Fin q){t:ℝ}(ht : |t| ≤ 1/10) (x:Sph p×Sph q) :
  |((x.1.1 i)^2+(x.2.1 j)^2)*(sinh t)^2 -
    2*x.1.1 i*x.2.1 j*sinh t*cosh t| ≤ 1/2:=by
 have hem:(9/10:ℝ)≤Real.exp (-|t|):=by
  calc (9/10:ℝ)≤1+(-|t|):=by linarith
    _ ≤ Real.exp (-|t|):=by linarith[Real.add_one_le_exp (-|t|)]
 have hep:Real.exp |t| ≤ 10/9:=by
  rw[exp_neg] at hem
  have h1:(9/10:ℝ)*Real.exp |t| ≤ 1:=by
    calc (9/10:ℝ)*Real.exp |t| ≤ (Real.exp |t|)⁻¹ * Real.exp |t| :=
          mul_le_mul_of_nonneg_right hem (exp_pos _).le
      _ = 1:=inv_mul_cancel₀ (exp_pos _).ne'
  linarith
 have hsh : |sinh t| ≤ 1/8:=by
  have : |sinh t| = sinh |t| := by
    rcases le_total 0 t with h | h
    · rw[abs_of_nonneg h,abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
    · rw[abs_of_nonpos h,Real.sinh_neg,abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
  rw[this,Real.sinh_eq];linarith
 have hch:cosh t≤10/9:=by
  have:cosh t=cosh |t| := by
    rcases le_total 0 t with h | h
    · rw[abs_of_nonneg h]
    · rw[abs_of_nonpos h,Real.cosh_neg]
  rw[this,Real.cosh_eq]
  have h2:Real.exp (-|t|)≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg t));linarith
 have hu : |x.1.1 i| ≤ 1:=sg x.1 i;have hv : |x.2.1 j| ≤ 1:=sg x.2 j
 have hu2:(x.1.1 i)^2≤1:=by nlinarith[abs_nonneg (x.1.1 i),sq_abs (x.1.1 i)]
 have hv2:(x.2.1 j)^2≤1:=by nlinarith[abs_nonneg (x.2.1 j),sq_abs (x.2.1 j)]
 have hsh2:(sinh t)^2≤(1/8:ℝ)^2:=by
  nlinarith[abs_nonneg (sinh t),sq_abs (sinh t)]
 have ht1 : |((x.1.1 i)^2+(x.2.1 j)^2)*(sinh t)^2| ≤ 2*(1/8:ℝ)^2:=by
  rw[abs_of_nonneg (by positivity)];nlinarith[sq_nonneg (sinh t)]
 have ht2 : |2*x.1.1 i*x.2.1 j*sinh t*cosh t| ≤ 2*(1/8)*(10/9):=by
  rw[abs_mul,abs_mul,abs_mul,abs_mul,show |(2:ℝ)| = 2 by norm_num,
    abs_of_nonneg (Real.cosh_pos t).le]
  have hp1 : |x.1.1 i| * |x.2.1 j| ≤ 1:=mul_le_one₀ hu (abs_nonneg _) hv
  have hp2 : |sinh t| * cosh t≤(1/8)*(10/9) :=mul_le_mul hsh hch (Real.cosh_pos t).le (by norm_num)
  have hnn:0 ≤ |x.1.1 i| * |x.2.1 j| := by positivity
  have hnn2:0 ≤ |sinh t| * cosh t:=by positivity
  nlinarith
 have hsub:=abs_sub (((x.1.1 i)^2+(x.2.1 j)^2)*(sinh t)^2) (2*x.1.1 i*x.2.1 j*sinh t*cosh t)
 linarith
private def ja {p q:ℕ}(hp:1≤p) (g0:SOpq p q) (F:C(Sph p×Sph q,ℂ)):C(Sph p×Sph q,ℂ) :=
 ⟨fun x=>((rad g0 x^(-((p+q-2:ℕ):ℝ)):ℝ):ℂ)*F (act hp g0 x),(continuous_ofReal.comp
  ((cr g0).rpow_const fun x=>Or.inl (rp hp g0 x).ne')).mul
  (F.continuous.comp (cz hp g0))⟩
private lemma jo {p q:ℕ}(hp:1≤p) (F:C(Sph p×Sph q,ℂ)) : ja hp 1 F=F:=by
 ext x;simp[ja,rj,ao]
private lemma jm {p q:ℕ}(hp:1≤p) (g₁ g₂:SOpq p q) (F:C(Sph p×Sph q,ℂ)) :
  ja hp (g₁*g₂) F=ja hp g₁ (ja hp g₂ F):=by
 ext x
 simp only[ja,coe_mk,ru hp g₁ g₂ x,am hp g₁ g₂ x,
  Real.mul_rpow (rp hp g₂ _).le (rp hp g₁ x).le,ofReal_mul]
 ring
private lemma hic {p q:ℕ}(hp:1≤p)(hq:1≤q) (ψ ψ':ℝ→Sph p×Sph q→ℂ) (hψ_cont:∀ τ : ℝ,Continuous (ψ τ))
   (hψ_d:∀(τ : ℝ) (x:Sph p×Sph q),HasDerivAt (fun u => ψ u x) (ψ' τ x) τ)
   (hψ'_cont:Continuous (fun p0:ℝ×(Sph p×Sph q) => ψ' p0.1 p0.2)) :
   HasDerivAt (fun h:ℝ=>∫ x,ψ h x ∂(pc hp hq))
     (∫ x,ψ' 0 x ∂(pc hp hq)) 0:=by
 have _:=ig hp hq;rw[hasDerivAt_iff_tendsto_slope_zero,Metric.tendsto_nhds];intro ε hε
 have hK:IsCompact (Icc (-1:ℝ) 1×ˢ(univ:Set (Sph p×Sph q))) :=isCompact_Icc.prod isCompact_univ
 obtain⟨δ0,hδ0,huc0⟩:=uniformContinuousOn_iff.mp
   (hK.uniformContinuousOn_of_continuous hψ'_cont.continuousOn) (ε / 2) (half_pos hε)
 refine eventually_nhdsWithin_iff.mpr <| eventually_nhds_iff.mpr ⟨min 1 δ0,lt_min one_pos hδ0,?_⟩
 intro h hh hne;have hh_ne:h≠0:=hne;rw[dist_eq,sub_zero] at hh
 have hh1 : |h| ≤ 1:=le_of_lt (lt_of_lt_of_le hh (min_le_left _ _))
 have hhδ : |h| < δ0:=lt_of_lt_of_le hh (min_le_right _ _)
 have hpt:∀ x,‖h⁻¹ • (ψ h x - ψ 0 x) - ψ' 0 x‖ ≤ ε / 2:=fun x=>by
   have hsub:∀ τ ∈ Set.uIcc 0 h,‖ψ' τ x - ψ' 0 x‖ ≤ ε / 2:=fun τ hτ => by
     have hτa : |τ| ≤ |h| := by
       rcases Set.mem_uIcc.mp hτ with ⟨h1,h2⟩ | ⟨h1,h2⟩
       · rw[abs_of_nonneg h1,abs_of_nonneg (h1.trans h2)];exact h2
       · rw[abs_of_nonpos h2,abs_of_nonpos (h1.trans h2)];linarith
     rw[←dist_eq_norm]
     refine le_of_lt (huc0 (τ,x) ⟨abs_le.mp (hτa.trans hh1),Set.mem_univ x⟩
       (0,x) ⟨by norm_num,Set.mem_univ x⟩ ?_)
     rw[Prod.dist_eq,max_lt_iff]
     exact⟨by simpa[dist_eq] using lt_of_le_of_lt hτa hhδ,by simp[hδ0]⟩
   have hsd:∀ τ : ℝ,HasDerivAt (fun u => ψ u x-u • ψ' 0 x)
       (ψ' τ x - ψ' 0 x) τ := fun τ =>
     ((hψ_d τ x).sub ((hasDerivAt_id τ).smul_const (ψ' 0 x))).congr_deriv (by rw[one_smul])
   have hE:‖ψ h x-h • ψ' 0 x - ψ 0 x‖≤(ε / 2) * |h| := by
     rcases le_total 0 h with h0 | h0
     · simpa[abs_of_nonneg h0] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
         (s:=Icc 0 h) (fun τ _=>(hsd τ).hasDerivWithinAt)
         (fun τ hτ => hsub τ (by rwa[uIcc_of_le h0]))
         (convex_Icc 0 h) (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0)
     · have hbd:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
         (s:=Icc h 0) (fun τ _=>(hsd τ).hasDerivWithinAt)
         (fun τ hτ => hsub τ (by rwa[uIcc_of_ge h0]))
         (convex_Icc h 0) (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0)
       rw[norm_sub_rev] at hbd;simpa[abs_of_nonpos h0] using hbd
   have hha:0 < |h| := abs_pos.mpr hh_ne
   rw[show h⁻¹ • (ψ h x - ψ 0 x) - ψ' 0 x=h⁻¹ • (ψ h x-h • ψ' 0 x - ψ 0 x) by
       simp only[smul_sub,inv_smul_smul₀ hh_ne];abel,
     norm_smul,norm_eq_abs,abs_inv]
   calc |h|⁻¹ * ‖ψ h x-h • ψ' 0 x - ψ 0 x‖
       ≤ |h|⁻¹ * ((ε / 2) * |h|):=mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hha.le)
     _ = ε / 2:=by field_simp [hha.ne']
 have hint:∀ τ : ℝ,Integrable (ψ τ) (pc hp hq):=fun τ =>
   (hψ_cont τ).integrable_of_hasCompactSupport ((hcsK _))
 have hG_int:Integrable (ψ' 0) (pc hp hq) :=
   (hψ'_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
     ((hcsK _))
 have hA:Integrable (fun x=>h⁻¹ • (ψ h x - ψ 0 x)) (pc hp hq) :=((hint h).sub (hint 0)).smul h⁻¹
 rw[dist_eq_norm,zero_add,←integral_sub (hint h) (hint 0),
   ← integral_smul h⁻¹,←integral_sub hA hG_int]
 calc ‖∫ x,(h⁻¹ • (ψ h x - ψ 0 x) - ψ' 0 x)∂(pc hp hq)‖
     ≤ ∫ x,‖h⁻¹ • (ψ h x - ψ 0 x) - ψ' 0 x‖ ∂(pc hp hq) :=norm_integral_le_integral_norm _
   _ ≤ ∫ _,(ε / 2)∂(pc hp hq) :=integral_mono (hA.sub hG_int).norm (integrable_const _) hpt
   _ = ε / 2:=by simp
   _ < ε := half_lt_self hε
private lemma cx {p q:ℕ}(hp:1≤p)(m:ℕ) (i:Fin p) (j:Fin q) {G:Sph p×Sph q→ℂ}(hcG:Continuous G) :
  Continuous (fun p0:ℝ×(Sph p×Sph q) =>((rad (bo i j p0.1) p0.2^(-(m:ℝ)):ℝ):ℂ) *
      G (act hp (bo i j p0.1) p0.2)):=by
 have hmv:∀ r:Fin p⊕Fin q,Continuous (fun p0:ℝ×(Sph p×Sph q) =>
    (bo i j p0.1)⁻¹.1.1.mulVec (co p0.2) r):=fun r=>by
  have hfn:∀ p0:ℝ×(Sph p×Sph q),(bo i j p0.1)⁻¹.1.1.mulVec (co p0.2) r =
       if r=Sum.inl i then
        cosh (-p0.1)*co p0.2 (Sum.inl i) +sinh (-p0.1)*co p0.2 (Sum.inr j)
       else if r=Sum.inr j then
        sinh (-p0.1)*co p0.2 (Sum.inl i) +cosh (-p0.1)*co p0.2 (Sum.inr j)
       else co p0.2 r:=fun p0=>by
    rw[bb,Real.cosh_neg,Real.sinh_neg];simp only[co,elim_inl,elim_inr,neg_mul,sub_eq_add_neg]
  simp_rw[hfn]
  have hc:∀ s,Continuous (fun p0:ℝ×(Sph p×Sph q)=>co p0.2 s) :=
    fun s=>((continuous_apply s).comp (cg p q)).comp continuous_snd
  have hch:Continuous (fun p0:ℝ×(Sph p×Sph q)=>cosh (-p0.1)) :=
    Real.continuous_cosh.comp continuous_fst.neg
  have hsh:Continuous (fun p0:ℝ×(Sph p×Sph q)=>sinh (-p0.1)) :=
    Real.continuous_sinh.comp continuous_fst.neg
  by_cases h1:r=Sum.inl i
  · simp only[if_pos h1];exact(hch.mul (hc _)).add (hsh.mul (hc _))
  · by_cases h2:r=Sum.inr j
    · simp only[if_neg h1,if_pos h2];exact(hsh.mul (hc _)).add (hch.mul (hc _))
    · simp only[if_neg h1,if_neg h2];exact hc r
 have hrad:Continuous (fun p0:ℝ×(Sph p×Sph q)=>rad (bo i j p0.1) p0.2) :=
  continuous_sqrt.comp (continuous_finsetSum _ fun k _=>(hmv (Sum.inl k)).pow 2)
 have hrinv:Continuous (fun p0:ℝ×(Sph p×Sph q)=>(rad (bo i j p0.1) p0.2)⁻¹) :=
  hrad.inv₀ fun p0=>(rp hp _ p0.2).ne'
 have hact:Continuous (fun p0:ℝ×(Sph p×Sph q)=>act hp (bo i j p0.1) p0.2) :=
  ((continuous_pi fun k=>hrinv.mul (hmv (Sum.inl k))).subtype_mk _).prodMk
    ((continuous_pi fun l=>hrinv.mul (hmv (Sum.inr l))).subtype_mk _)
 exact(continuous_ofReal.comp
  (hrad.rpow_const fun p0=>Or.inl (rp hp _ p0.2).ne')).mul (hcG.comp hact)
private lemma i9 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (g:SOpq p q) (H:C(Sph p×Sph q,ℂ)) :
   ∫ x,((rad g x^(-((p+q-2:ℕ):ℝ)):ℝ):ℂ)*H (act hp g x)∂(pc hp hq) =
     ∫ x,H x ∂(pc hp hq):=by
 have _:=ib hp;have _:=ib hq;have _:=ig hp hq;let m:ℕ:=p+q-2;let hA:=ja (q:=q) hp
 have hV:∀ F,hA 1 F=F:=jo hp;have hI:∀ g₁ g₂ F,hA (g₁*g₂) F=hA g₁ (hA g₂ F):=jm hp
 let Jsub:Subgroup (SOpq p q) :=
   { carrier:={g0 | ∀ F:C(Sph p×Sph q,ℂ),∫ x,hA g0 F x ∂(pc hp hq)=∫ x,F x ∂(pc hp hq)}
     one_mem':=fun F=>by rw[hV]
     mul_mem':=fun {g₁ g₂} h₁ h₂ F=>by rw[hI,h₁,h₂]
     inv_mem':=fun {g0} hg₀ F=>by
       have h:=hg₀ (hA g0⁻¹ F);rw[←hI,mul_inv_cancel,hV] at h;exact h.symm }
 refine sj hq Jsub ?_ ?_ g H
 · intro k hk F
   obtain⟨O1,O2,h₁,h₂,hrad,hact⟩:=cw hk
   have hfn:∀ x,hA k F x=F (sa O1 h₁ x.1,sa O2 h₂ x.2):=fun x=>by
     change((rad k x^(-(m:ℝ)):ℝ):ℂ)*F (act hp k x)=_
     rw[hrad x,Real.one_rpow,ofReal_one,one_mul,hact hp x]
   change ∫ x,hA k F x ∂(pc hp hq)=∫ x,F x ∂(pc hp hq);rw[ix hp hq (hA k F),ix hp hq F]
   simp_rw[hfn]
   have hinner:∀ u:Sph p,∫ v,F (sa O1 h₁ u,sa O2 h₂ v)∂(sp hq) =
         ∫ v,F (sa O1 h₁ u,v)∂(sp hq):=fun u =>
     il hq O2 h₂ (fun v=>F (sa O1 h₁ u,v))
   simp_rw[hinner]
   exact il hp O1 h₁ (fun u=>∫ v,F (u,v)∂(sp hq))
 · intro i j t
   have zg:∀ t₀:ℝ,|t₀| ≤ 1/10→bo i j t₀∈Jsub:=by
     have zi:∀(a b:ℕ) {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ},P∈Hb p a→Q∈Hb q b→∀ t₀:ℝ,|t₀| ≤ 1/10 →
         ∫ x,hA (bo i j t₀)
           ⟨fun y=>ea P y.1*ea Q y.2,((ce P).comp continuous_fst).mul
               ((ce Q).comp continuous_snd)⟩ x ∂(pc hp hq) =
         ∫ x,ea P x.1*ea Q x.2 ∂(pc hp hq):=by
       intro a b P Q hP hQ
       let F0:C(Sph p×Sph q,ℂ):=⟨fun y=>ea P y.1*ea Q y.2,((ce P).comp continuous_fst).mul
           ((ce Q).comp continuous_snd)⟩
       let φ : ℝ→ℂ:=fun s=>∫ x,hA (bo i j s) F0 x ∂(pc hp hq)
       have hderiv:∀ s:ℝ,|s| ≤ 1/10→HasDerivAt φ 0 s:=by
         intro s hs;let α : ℝ := -(((m+a+b:ℕ):ℝ)/2)
         let δ : Sph p×Sph q→ℝ:=fun x =>((x.1.1 i)^2+(x.2.1 j)^2)*(sinh s)^2 -
             2*x.1.1 i*x.2.1 j*sinh s*cosh s
         have hδ_le:∀ x,|δ x| ≤ 1/2:=b3 i j hs
         have hδ_pos:∀ x,0<1 + δ x:=fun x=>by linarith[(abs_le.mp (hδ_le x)).1]
         have hδ_eq:∀ x,rd (bo i j s) x=1 + δ x:=fun x=>by
           rw[rl];dsimp only[δ];ring
         let hZ:Sph p×Sph q→Fin p→ℂ:=fun x k =>(((bo i j s)⁻¹.1.1.mulVec (co x) (Sum.inl k):ℝ):ℂ)
         let hW:Sph p×Sph q→Fin q→ℂ:=fun x l =>(((bo i j s)⁻¹.1.1.mulVec (co x) (Sum.inr l):ℝ):ℂ)
         let R:Sph p×Sph q→ℂ:=fun x =>eval (hZ x) P*eval (hW x) Q
         have z1:∀ x,hA (bo i j s) F0 x =
             (((1 + δ x) ^ α : ℝ):ℂ)*R x:=fun x=>by
           have hrp:0<rad (bo i j s) x:=rp hp _ x
           have zo:ea P (act hp (bo i j s) x).1 =
               (((rad (bo i j s) x)⁻¹ ^ a:ℝ):ℂ)*eval (hZ x) P:=by
             have:=ec hP.1 (((rad (bo i j s) x)⁻¹ : ℝ):ℂ) (hZ x)
             rw[←ofReal_pow] at this
             exact(congrArg (fun f=>eval f P) (funext fun k=>ofReal_mul _ _)).trans this
           have zv:ea Q (act hp (bo i j s) x).2 =
               (((rad (bo i j s) x)⁻¹ ^ b:ℝ):ℂ)*eval (hW x) Q:=by
             have:=ec hQ.1 (((rad (bo i j s) x)⁻¹ : ℝ):ℂ) (hW x)
             rw[←ofReal_pow] at this
             exact(congrArg (fun f=>eval f Q) (funext fun l=>ofReal_mul _ _)).trans this
           change((rad (bo i j s) x^(-(m:ℝ)):ℝ):ℂ) *(ea P (act hp (bo i j s) x).1 *
               ea Q (act hp (bo i j s) x).2)=_
           rw[zo,zv]
           have z4:rad (bo i j s) x^(-(m:ℝ)) *((rad (bo i j s) x)⁻¹ ^ a*(rad (bo i j s) x)⁻¹ ^ b) =
               (1 + δ x) ^ α := by
             rw[←hδ_eq x,←r5,←rpow_natCast (rad _ x) 2, ← rpow_mul hrp.le,inv_pow,inv_pow,
               ← rpow_natCast (rad _ x) a,←rpow_natCast (rad _ x) b,
               ← rpow_neg hrp.le,←rpow_neg hrp.le,
               ← rpow_add hrp,←rpow_add hrp]
             congr 1;simp only[α];push_cast;ring
           calc ((rad (bo i j s) x^(-(m:ℝ)):ℝ):ℂ) *
                 ((((rad (bo i j s) x)⁻¹ ^ a:ℝ):ℂ)*eval (hZ x) P *
                   ((((rad (bo i j s) x)⁻¹ ^ b:ℝ):ℂ)*eval (hW x) Q))
               = (((rad (bo i j s) x^(-(m:ℝ)) *((rad (bo i j s) x)⁻¹ ^ a *
                     (rad (bo i j s) x)⁻¹ ^ b):ℝ):ℂ))*R x:=by
                 push_cast;dsimp only[R];ring
             _ = (((1 + δ x) ^ α : ℝ):ℂ)*R x:=by rw[z4]
         have hT:∀ k:Fin p,(fun x:Sph p×Sph q=>(x.1.1 k:ℂ)) ∈
             pd p q:=fun k =>
           Algebra.subset_adjoin (Or.inl ⟨X k,funext fun x=>(ek k x.1).symm⟩)
         have hE:∀ l:Fin q,(fun x:Sph p×Sph q=>(x.2.1 l:ℂ)) ∈
             pd p q:=fun l =>
           Algebra.subset_adjoin (Or.inr ⟨X l,funext fun x=>(ek l x.2).symm⟩)
         have ze:∀ k:Fin p,(fun x=>hZ x k)∈pd p q:=fun k=>by
           have hfn:(fun x=>hZ x k)=fun x =>
               if k=i then(cosh s:ℂ)*(x.1.1 i:ℂ) -(sinh s:ℂ)*(x.2.1 j:ℂ)
               else(x.1.1 k:ℂ):=funext fun x=>by
             simp only[hZ,bb]
             by_cases hki:k=i <;> simp[hki,co]
           rw[hfn]
           by_cases hki:k=i
           · simp only[if_pos hki]
             exact(pd p q).sub_mem ((pd p q).smul_mem (hT i) (cosh s:ℂ))
               ((pd p q).smul_mem (hE j) (sinh s:ℂ))
           · simp only[if_neg hki];exact hT k
         have zb:∀ l:Fin q,(fun x=>hW x l)∈pd p q:=fun l=>by
           have hfn:(fun x=>hW x l)=fun x =>
               if l=j then(-(sinh s):ℂ)*(x.1.1 i:ℂ) +(cosh s:ℂ)*(x.2.1 j:ℂ)
               else(x.2.1 l:ℂ):=funext fun x=>by
             simp only[hW,bb]
             by_cases hlj:l=j <;> simp[hlj,co]
           rw[hfn]
           by_cases hlj:l=j
           · simp only[if_pos hlj]
             exact(pd p q).add_mem ((pd p q).smul_mem (hT i) (-(sinh s):ℂ))
               ((pd p q).smul_mem (hE j) (cosh s:ℂ))
           · simp only[if_neg hlj];exact hE l
         have zh:∀ P0:MvP (Fin p) ℂ,
             (fun x=>eval (hZ x) P0)∈pd p q:=fun P0=>by
           induction P0 using MvPolynomial.induction_on with
           | C c=>simp only[eval_C];exact(pd p q).algebraMap_mem c
           | add _ _ h₁ h₂=>simp only[map_add];exact(pd p q).add_mem h₁ h₂
           | mul_X _ k h₁ =>
             simp only[map_mul,eval_X];exact(pd p q).mul_mem h₁ (ze k)
         have za:(fun x=>eval (hZ x) P)∈pd p q:=zh P
         have zd:∀ Q0:MvP (Fin q) ℂ,
             (fun x=>eval (hW x) Q0)∈pd p q:=fun Q0=>by
           induction Q0 using MvPolynomial.induction_on with
           | C c=>simp only[eval_C];exact(pd p q).algebraMap_mem c
           | add _ _ h₁ h₂=>simp only[map_add];exact(pd p q).add_mem h₁ h₂
           | mul_X _ l h₁ =>
             simp only[map_mul,eval_X];exact(pd p q).mul_mem h₁ (zb l)
         have z9:(fun x=>eval (hW x) Q)∈pd p q:=zd Q
         have z6:R∈pd p q:=(pd p q).mul_mem za z9
         have hδ_mem:(fun x=>(δ x:ℂ))∈pd p q:=by
           have hfn:(fun x=>(δ x:ℂ))=fun x =>(((sinh s)^2:ℝ):ℂ) •
                 ((x.1.1 i:ℂ)*(x.1.1 i:ℂ)+(x.2.1 j:ℂ)*(x.2.1 j:ℂ)) -
               ((2*sinh s*cosh s:ℝ):ℂ) •
                 ((x.1.1 i:ℂ)*(x.2.1 j:ℂ)):=funext fun x=>by
             simp only[δ,smul_eq_mul];push_cast;ring
           rw[hfn]
           exact(pd p q).sub_mem ((pd p q).smul_mem ((pd p q).add_mem
               ((pd p q).mul_mem (hT i) (hT i))
               ((pd p q).mul_mem (hE j) (hE j))) _)
             ((pd p q).smul_mem ((pd p q).mul_mem (hT i) (hE j)) _)
         obtain⟨R',hR',_⟩:=it hp hq hpq i j z6
         have hc1:Continuous (fun x:Sph p×Sph q=>x.1.1 i) :=
           (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
         have hc2:Continuous (fun x:Sph p×Sph q=>x.2.1 j) :=
           (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
         have hcδ : Continuous δ := by
           exact(((hc1.pow 2).add (hc2.pow 2)).mul continuous_const).sub
             ((((continuous_const.mul hc1).mul hc2).mul continuous_const).mul continuous_const)
         have hδ':∃ δ':C(Sph p×Sph q,ℝ),
             ∀ x,HasDerivAt (fun h:ℝ => δ (act hp (bo i j h) x)) (δ' x) 0:=by
           let d1:Sph p×Sph q→ℝ:=fun x=>x.1.1 i*x.2.1 j*x.1.1 i-x.2.1 j
           let d2:Sph p×Sph q→ℝ:=fun x=>x.1.1 i*x.2.1 j*x.2.1 j-x.1.1 i
           have zj:Continuous d1:=((hc1.mul hc2).mul hc1).sub hc2
           have zn:Continuous d2:=((hc1.mul hc2).mul hc2).sub hc1
           refine⟨⟨fun x =>(2*x.1.1 i*d1 x+2*x.2.1 j*d2 x)*(sinh s)^2 -
               2*(d1 x*x.2.1 j+x.1.1 i*d2 x)*sinh s*cosh s,
             (((((continuous_const.mul hc1).mul zj).add
               ((continuous_const.mul hc2).mul zn)).mul continuous_const).sub
               ((((continuous_const.mul ((zj.mul hc2).add (hc1.mul zn))).mul
                 continuous_const).mul continuous_const)))⟩,fun x => ?_⟩
           have ha1:HasDerivAt (fun h=>(act hp (bo i j h) x).1.1 i) (d1 x) 0:=by
             simpa[d1] using ha3 hp i j x i
           have ha2:HasDerivAt (fun h=>(act hp (bo i j h) x).2.1 j) (d2 x) 0:=by
             simpa[d2] using ha4 hp i j x j
           have hx0:act hp (bo i j 0) x=x:=by simp[bo,eb,ao]
           have hx1:(act hp (bo i j 0) x).1.1 i=x.1.1 i:=by rw[hx0]
           have hx2:(act hp (bo i j 0) x).2.1 j=x.2.1 j:=by rw[hx0]
           have hsq1:HasDerivAt (fun h=>((act hp (bo i j h) x).1.1 i)^2)
               (2*x.1.1 i*d1 x) 0:=(ha1.pow 2).congr_deriv (by rw[hx1];push_cast;ring)
           have hsq2:HasDerivAt (fun h=>((act hp (bo i j h) x).2.1 j)^2)
               (2*x.2.1 j*d2 x) 0:=(ha2.pow 2).congr_deriv (by rw[hx2];push_cast;ring)
           have hpr:HasDerivAt (fun h =>(act hp (bo i j h) x).1.1 i*(act hp (bo i j h) x).2.1 j)
               (d1 x*x.2.1 j+x.1.1 i*d2 x) 0 :=
             (ha1.mul ha2).congr_deriv (by rw[hx1,hx2])
           have zm:HasDerivAt (fun h =>(((act hp (bo i j h) x).1.1 i)^2 +
                 ((act hp (bo i j h) x).2.1 j)^2)*(sinh s)^2)
               ((2*x.1.1 i*d1 x+2*x.2.1 j*d2 x)*(sinh s)^2) 0 :=
             (hsq1.add hsq2).mul_const ((sinh s)^2)
           have zq:HasDerivAt (fun h =>2*(act hp (bo i j h) x).1.1 i*(act hp (bo i j h) x).2.1 j *
                 sinh s*cosh s)
               (2*(d1 x*x.2.1 j+x.1.1 i*d2 x)*sinh s*cosh s) 0 :=
             ((((hpr.const_mul 2).mul_const (sinh s)).mul_const (cosh s))).congr_of_eventuallyEq
               (Eventually.of_forall fun h=>by dsimp only;ring)
           exact zm.sub zq
         obtain⟨δ',hδ'⟩:=hδ'
         let G:Sph p×Sph q→ℂ:=fun x =>(((1 + δ x) ^ α : ℝ):ℂ)*R' x +
             ((α * (1 + δ x)^(α - 1) * δ' x:ℝ):ℂ)*R x
         have z0:Continuous R:=by
           have hmv:∀ r:Fin p⊕Fin q,
               Continuous (fun x:Sph p×Sph q =>
                 (((bo i j s)⁻¹.1.1.mulVec (co x) r:ℝ):ℂ)):=fun r=>by
             simp only[mulVec,dotProduct]
             exact continuous_ofReal.comp (continuous_finsetSum _ fun r' _ =>
               continuous_const.mul ((continuous_apply r').comp (cg p q)))
           have hcP:∀ P0:MvP (Fin p) ℂ,
               Continuous (fun x=>eval (hZ x) P0):=fun P0=>by
             induction P0 using MvPolynomial.induction_on with
             | C _=>simp only[eval_C];exact continuous_const
             | add _ _ h₁ h₂=>simp only[map_add];exact h₁.add h₂
             | mul_X _ k h₁=>simp only[map_mul,eval_X];exact h₁.mul (hmv (Sum.inl k))
           have hcQ:∀ Q0:MvP (Fin q) ℂ,
               Continuous (fun x=>eval (hW x) Q0):=fun Q0=>by
             induction Q0 using MvPolynomial.induction_on with
             | C _=>simp only[eval_C];exact continuous_const
             | add _ _ h₁ h₂=>simp only[map_add];exact h₁.add h₂
             | mul_X _ l h₁=>simp only[map_mul,eval_X];exact h₁.mul (hmv (Sum.inr l))
           exact(hcP P).mul (hcQ Q)
         have hcG:Continuous G :=((continuous_ofReal.comp
             ((continuous_const.add hcδ).rpow_const fun x =>
               Or.inl (hδ_pos x).ne')).mul R'.continuous).add
           ((continuous_ofReal.comp
             ((continuous_const.mul ((continuous_const.add hcδ).rpow_const fun x =>
               Or.inl (hδ_pos x).ne')).mul δ'.continuous)).mul z0)
         have zk:∫ x,G x ∂(pc hp hq)=0:=by
           have z3:∀ n:ℕ,∫ x,(((∑ r∈range (n+1),bi α r*(δ x)^r:ℝ):ℂ)*R' x +
                 ((α * (∑ r∈range n,bi (α - 1) r*(δ x)^r) * δ' x:ℝ):ℂ) *
                   R x)∂(pc hp hq)=0:=by
             intro n
             let Tn:Sph p×Sph q→ℂ:=fun x =>(∑ r∈range (n+1),((bi α r:ℝ):ℂ)*(δ x:ℂ)^r)*R x
             have z7:Tn∈pd p q:=by
               have zc:(∑ r∈range (n+1),fun x:Sph p×Sph q =>
                   ((bi α r:ℝ):ℂ)*(δ x:ℂ)^r)∈pd p q :=
                 (pd p q).sum_mem fun r _ =>(pd p q).smul_mem ((pd p q).pow_mem hδ_mem r)
                     ((bi α r:ℝ):ℂ)
               have zu:Tn=(∑ r∈range (n+1),fun x:Sph p×Sph q =>
                   ((bi α r:ℝ):ℂ)*(δ x:ℂ)^r)*R :=
                 funext fun x=>by simp[Tn]
               rw[zu];exact(pd p q).mul_mem zc z6
             obtain⟨Tn',hTn',hiTn⟩:=it hp hq hpq i j z7
             have heq:∀ x,Tn' x =(((∑ r∈range (n+1),bi α r*(δ x)^r:ℝ):ℂ)*R' x +
                   ((α * (∑ r∈range n,bi (α - 1) r*(δ x)^r) * δ' x:ℝ):ℂ) *
                     R x):=fun x=>by
               have hx0:act hp (bo i j 0) x=x:=by simp[bo,eb,ao]
               have zt:HasDerivAt (fun h:ℝ => ∑ r∈range (n+1),bi α r*(δ (act hp (bo i j h) x))^r)
                   (α * (∑ r∈range n,bi (α - 1) r*(δ x)^r) * δ' x) 0:=by
                 have hsum:=HasDerivAt.fun_sum (u:=range (n+1))
                   (A:=fun r h=>bi α r*(δ (act hp (bo i j h) x))^r)
                   (A':=fun r=>match r with
                     | 0=>0
                     | k+1 => α * bi (α - 1) k*(δ x)^k * δ' x)
                   (x:=0) fun r _=>by
                     rcases r with _ | k
                     · simpa using hasDerivAt_const (0:ℝ) (bi α 0)
                     · refine(((hδ' x).pow (k+1)).const_mul (bi α (k+1))).congr_deriv ?_
                       rw[hx0,Nat.add_sub_cancel];have hb:=bs α k
                       calc bi α (k+1)*(((k+1:ℕ):ℝ) * δ x^k * δ' x)
                           = (((k+1:ℕ):ℝ)*bi α (k+1)) * δ x^k * δ' x:=by ring
                         _ = α * bi (α - 1) k * δ x^k * δ' x:=by rw[hb]
                 refine hsum.congr_deriv ?_
                 rw[Finset.sum_range_succ',add_zero,mul_sum,sum_mul]
                 exact sum_congr rfl fun k _=>by ring
               have z8:HasDerivAt (fun h:ℝ =>((rad (bo i j h) x^(-(m:ℝ)):ℝ):ℂ) *
                     Tn (act hp (bo i j h) x)) _ 0 :=
                 (zt.ofReal_comp.mul (hR' x)).congr_of_eventuallyEq
                   (Eventually.of_forall fun h=>by
                     dsimp only[Pi.mul_apply,Function.comp_apply,Tn,m];push_cast;ring)
               have hr0:rad (bo i j 0) x=1:=by simp[bo,eb,rj]
               refine(hTn' x).unique (z8.congr_deriv ?_)
               rw[hx0,hr0,Real.one_rpow,ofReal_one,one_mul,add_comm]
             simpa only[heq] using hiTn
           by_contra hne
           let η : ℝ:=‖∫ x,G x ∂(pc hp hq)‖;have hη : 0 < η := norm_pos_iff.mpr hne
           let CR:C(Sph p×Sph q,ℂ):=⟨R,z0⟩;let M:ℝ:=1+‖R'‖+(|α| + 1)*(‖δ'‖+1)*(‖CR‖+1)
           have hM:0<M:=by
             have h1:0≤(|α| + 1)*(‖δ'‖+1)*(‖CR‖+1):=by positivity
             linarith[norm_nonneg R']
           obtain⟨N1,hN1⟩:=bt α (η / (3*M)) (by positivity)
           obtain⟨N2,hN2⟩:=bt (α - 1) (η / (3*M)) (by positivity)
           let n:=max N1 N2
           let Pn:Sph p×Sph q→ℂ:=fun x =>((∑ r∈range (n+1),bi α r*(δ x)^r:ℝ):ℂ)*R' x +
               ((α * (∑ r∈range n,bi (α - 1) r*(δ x)^r) * δ' x:ℝ):ℂ)*R x
           have hpt:∀ x:Sph p×Sph q,‖G x-Pn x‖≤2 * η / 3:=fun x=>by
             have hb1:=(hN1 (n+1) (le_trans (le_max_left _ _) (Nat.le_succ n)) (δ x) (hδ_le x)).le
             have hb2:=(hN2 n (le_max_right _ _) (δ x) (hδ_le x)).le;rw[abs_sub_comm] at hb1 hb2
             have hdiff:G x-Pn x =((((1 + δ x) ^ α -∑ r∈range (n+1),bi α r*(δ x)^r:ℝ):ℂ))*R' x +
                 ((α * ((1 + δ x)^(α - 1) -
                   ∑ r∈range n,bi (α - 1) r*(δ x)^r) * δ' x:ℝ):ℂ)*R x:=by
               dsimp only[G,Pn];push_cast;ring
             rw[hdiff];have hR'x:‖R' x‖≤‖R'‖:=ContinuousMap.norm_coe_le_norm R' x
             have hδ'x : |δ' x| ≤ ‖δ'‖:=ContinuousMap.norm_coe_le_norm δ' x
             have hRx:‖R x‖≤‖CR‖:=ContinuousMap.norm_coe_le_norm CR x
             have zr:‖R' x‖≤M:=by
               have h1:0≤(|α| + 1)*(‖δ'‖+1)*(‖CR‖+1):=by positivity
               linarith
             have haM : |α| * |δ' x| * ‖R x‖≤M:=by
               have h1 : |α| * |δ' x| ≤ (|α| + 1)*(‖δ'‖+1) :=
                 mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by positivity)
               have h2 : |α| * |δ' x| * ‖R x‖≤(|α| + 1)*(‖δ'‖+1)*(‖CR‖+1) :=
                 mul_le_mul h1 (by linarith) (norm_nonneg _) (by positivity)
               linarith[norm_nonneg R']
             calc ‖((((1 + δ x) ^ α -
                     ∑ r∈range (n+1),bi α r*(δ x)^r:ℝ):ℂ))*R' x +
                   ((α * ((1 + δ x)^(α - 1) -∑ r∈range n,bi (α - 1) r*(δ x)^r) * δ' x:ℝ):ℂ) *R x‖
                 ≤ |(1 + δ x) ^ α - ∑ r∈range (n+1),bi α r*(δ x)^r| *‖R' x‖ +
                   |(1 + δ x)^(α - 1) - ∑ r∈range n,bi (α - 1) r*(δ x)^r| *
                     (|α| * |δ' x| * ‖R x‖):=by
                   refine(norm_add_le _ _).trans (add_le_add ?_ ?_)
                   · rw[norm_mul,norm_real,norm_eq_abs]
                   · rw[norm_mul,norm_real,norm_eq_abs,abs_mul,abs_mul]
                     exact le_of_eq (by ring)
               _ ≤ (η / (3*M))*M+(η / (3*M))*M :=
                   add_le_add (mul_le_mul hb1 zr (norm_nonneg _) (by positivity))
                     (mul_le_mul hb2 haM (by positivity) (by positivity))
               _ = 2 * η / 3:=by field_simp [hM.ne'];ring
           have hG_int:Integrable G (pc hp hq) :=hcG.integrable_of_hasCompactSupport ((hcsK _))
           have z5:Integrable Pn (pc hp hq):=by
             have hc:Continuous Pn :=
               ((continuous_ofReal.comp (continuous_finsetSum _ fun r _ =>
                 continuous_const.mul (hcδ.pow r))).mul R'.continuous).add
               ((continuous_ofReal.comp ((continuous_const.mul
                 (continuous_finsetSum _ fun r _=>continuous_const.mul (hcδ.pow r))).mul
                   δ'.continuous)).mul z0)
             exact hc.integrable_of_hasCompactSupport ((hcsK _))
           have hle : η ≤ 2 * η / 3:=by
             calc η = ‖∫ x,G x ∂(pc hp hq) - ∫ x,Pn x ∂(pc hp hq)‖:=by
                   rw[z3 n,sub_zero]
               _ = ‖∫ x,(G x-Pn x)∂(pc hp hq)‖:=by rw[integral_sub hG_int z5]
               _ ≤ ∫ x,‖G x-Pn x‖ ∂(pc hp hq):=norm_integral_le_integral_norm _
               _ ≤ ∫ _,(2 * η / 3:ℝ)∂(pc hp hq) :=
                   integral_mono (hG_int.sub z5).norm (integrable_const _) hpt
               _ = 2 * η / 3:=by simp[measureReal_def]
           linarith
         let ψ : ℝ→Sph p×Sph q→ℂ:=fun h x =>(((1 + δ (act hp (bo i j h) x)) ^ α : ℝ):ℂ) *
             (((rad (bo i j h) x^(-(m:ℝ)):ℝ):ℂ)*R (act hp (bo i j h) x))
         have hψ_eq:∀ h:ℝ,φ (s+h)=∫ x,ψ h x ∂(pc hp hq):=fun h=>by
           dsimp only[φ]
           rw[show bo i j (s+h)=bo i j h*bo i j s from by
             rw[add_comm];exact et _ h s]
           refine integral_congr_ae (Eventually.of_forall fun x => ?_)
           rw[hI];change((rad (bo i j h) x^(-(m:ℝ)):ℝ):ℂ) *hA (bo i j s) F0 (act hp (bo i j h) x)=_
           rw[z1];dsimp only[ψ];ring
         have hψ0:∀ x,HasDerivAt (fun τ => ψ τ x) (G x) 0:=fun x=>by
           have hx0:act hp (bo i j 0) x=x:=by simp[bo,eb,ao]
           have hr0:rad (bo i j 0) x=1:=by simp[bo,eb,rj]
           have h1d:HasDerivAt (fun τ => 1 + δ (act hp (bo i j τ) x)) (δ' x) 0 :=
             ((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hδ' x)).congr_deriv (zero_add _)
           have zs:HasDerivAt (fun τ => (1 + δ (act hp (bo i j τ) x)) ^ α)
               (α * (1 + δ x)^(α - 1) * δ' x) 0 :=
             (h1d.rpow_const (p := α) (Or.inl (by rw[hx0];exact(hδ_pos x).ne'))).congr_deriv
               (by rw[hx0];ring)
           refine(zs.ofReal_comp.mul (hR' x)).congr_deriv ?_
           dsimp only[G];rw[hx0,hr0,Real.one_rpow,ofReal_one,one_mul,add_comm]
         let ψ':ℝ→Sph p×Sph q→ℂ:=fun τ x =>
           ((rad (bo i j τ) x^(-(m:ℝ)):ℝ):ℂ)*G (act hp (bo i j τ) x)
         have hψ_d:∀ τ x,HasDerivAt (fun u => ψ u x) (ψ' τ x) τ := fun τ x=>by
           have hfn:(fun σ => ψ (τ + σ) x)=fun σ =>((rad (bo i j τ) x^(-(m:ℝ)):ℝ):ℂ) *
                 ψ σ (act hp (bo i j τ) x):=funext fun σ => by
             have hb:bo i j (τ + σ)=bo i j τ * bo i j σ :=et _ τ σ;dsimp only[ψ]
             rw[hb,ru hp,am hp,Real.mul_rpow (rp hp _ _).le (rp hp _ _).le,ofReal_mul];ring
           have hd:=(hψ0 (act hp (bo i j τ) x)).const_mul ((rad (bo i j τ) x^(-(m:ℝ)):ℝ):ℂ)
           rw[←hfn] at hd
           have hsub0:HasDerivAt (fun u:ℝ=>u - τ) 1 τ :=
             ((hasDerivAt_id τ).sub_const τ).congr_deriv (by simp)
           have hd':HasDerivAt (fun σ : ℝ => ψ (τ + σ) x) (ψ' τ x) (τ - τ):=by
             rw[sub_self];exact hd
           have hc1:=HasDerivAt.scomp (g₁:=fun σ => ψ (τ + σ) x) (h:=fun u=>u - τ) τ hd' hsub0
           rw[one_smul] at hc1
           exact hc1.congr_of_eventuallyEq
             (Eventually.of_forall fun u=>by dsimp only[Function.comp_apply];ring_nf)
         have hψ_cont:∀ τ : ℝ,Continuous (ψ τ):=fun τ => by
           refine(hA (bo i j (s + τ)) F0).continuous.congr fun x => ?_
           rw[show bo i j (s + τ)=bo i j τ * bo i j s from by
               rw[add_comm];exact et _ τ s,hI]
           change((rad (bo i j τ) x^(-(m:ℝ)):ℝ):ℂ) *hA (bo i j s) F0 (act hp (bo i j τ) x)=_
           rw[z1];dsimp only[ψ];ring
         have hψ0_eq : ψ' 0=G:=funext fun x=>by
           simp[ψ',bo,eb,rj,ao]
         have z2:HasDerivAt (fun h => φ (s+h)) (∫ x,G x ∂(pc hp hq)) 0:=by
           have hd0:=hic hp hq ψ ψ' hψ_cont hψ_d (cx hp m i j hcG);rw[hψ0_eq] at hd0
           exact hd0.congr_of_eventuallyEq (Eventually.of_forall fun h=>hψ_eq h)
         rw[zk] at z2
         have zf:HasDerivAt (fun u:ℝ=>u-s) 1 s :=
           ((hasDerivAt_id s).sub_const s).congr_deriv (by simp)
         have hsh':HasDerivAt (fun h => φ (s+h)) 0 (s-s):=by
           rw[sub_self];exact z2
         have hcs:=HasDerivAt.scomp (g₁:=fun h => φ (s+h)) (h:=fun u=>u-s) s hsh' zf
         rw[smul_zero] at hcs
         exact hcs.congr_of_eventuallyEq
           (Eventually.of_forall fun u=>by
             change φ u = φ (s+(u-s));congr 1;ring)
       intro t₀ ht₀
       have hconst : φ t₀ = φ 0 :=(convex_Icc (-(1/10:ℝ)) (1/10)).is_const_of_fderivWithin_eq_zero
           (fun z hz=>(hderiv z (abs_le.mpr hz)).differentiableAt.differentiableWithinAt)
           (fun z hz=>by
             exact((hderiv z (abs_le.mpr hz)).hasFDerivAt.hasFDerivWithinAt.fderivWithin
               (uniqueDiffOn_Icc (by norm_num) z hz)).trans (by ext;simp))
           (abs_le.mp ht₀) (by constructor <;> norm_num)
       simpa[φ,bo,eb,hV,F0] using hconst
     intro t₀ ht₀ F
     have hspan:∀(a b:ℕ) (G:C(Sph p×Sph q,ℂ)),G∈Submodule.span ℂ {g:C(Sph p×Sph q,ℂ) |
           ∃ P∈Hb p a,∃ Q∈Hb q b,∀ x,g x=ea P x.1*ea Q x.2} →
         ∫ x,hA (bo i j t₀) G x ∂(pc hp hq)=∫ x,G x ∂(pc hp hq):=by
       intro a b G hG
       refine span_induction ?_ (by simp[hA,ja]) ?_ ?_ hG
       · rintro g ⟨P,hP,Q,hQ,hg⟩
         have hgeq:g=⟨fun y=>ea P y.1*ea Q y.2,((ce P).comp continuous_fst).mul
               ((ce Q).comp continuous_snd)⟩:=by ext x;exact hg x
         rw[hgeq];exact zi a b hP hQ t₀ ht₀
       · intro g₁ g₂ _ _ h₁ h₂
         have hpa:(fun x=>hA (bo i j t₀) (g₁+g₂) x) =
             fun x=>hA (bo i j t₀) g₁ x+hA (bo i j t₀) g₂ x :=
           funext fun x=>by simp[hA,ja,mul_add]
         simp_rw[hpa]
         rw[integral_add ((hA _ g₁).continuous.integrable_of_hasCompactSupport ((hcsK _)))
           ((hA _ g₂).continuous.integrable_of_hasCompactSupport ((hcsK _))),h₁,h₂]
         exact(integral_add (g₁.continuous.integrable_of_hasCompactSupport ((hcsK _)))
           (g₂.continuous.integrable_of_hasCompactSupport ((hcsK _)))).symm
       · intro c g _ hg
         have hps:(fun x=>hA (bo i j t₀) (c•g) x) =
             fun x=>c*hA (bo i j t₀) g x :=
           funext fun x=>by simp[hA,ja,mul_left_comm]
         simp_rw[hps];rw[integral_const_mul,hg];exact(integral_const_mul c g).symm
     by_contra hne
     let η : ℝ:=‖∫ x,hA (bo i j t₀) F x ∂(pc hp hq) -∫ x,F x ∂(pc hp hq)‖
     have hη : 0 < η := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
     let W:C(Sph p×Sph q,ℝ):=⟨fun x=>rad (bo i j t₀) x^(-(m:ℝ)),((cr _)).rpow_const
         fun x=>Or.inl (rp hp _ x).ne'⟩
     let M:ℝ:=‖W‖+2
     have hM:0<M:=by linarith[norm_nonneg W]
     obtain⟨N,Hn,hHn,hdist⟩:=p7 F (ε := η / (2*M)) (by positivity)
     let S:C(Sph p×Sph q,ℂ):=∑ ab∈range N×ˢrange N,Hn ab
     have zl:∫ x,hA (bo i j t₀) S x ∂(pc hp hq) =
         ∫ x,S x ∂(pc hp hq):=by
       have h1:(fun x=>hA (bo i j t₀) S x) =
           fun x=>∑ ab∈range N×ˢrange N,hA (bo i j t₀) (Hn ab) x :=
         funext fun x=>by simp[S,hA,ja,mul_sum]
       have h2:(fun x=>S x) =
           fun x=>∑ ab∈range N×ˢrange N,Hn ab x :=
         funext fun x=>by simp[S]
       simp_rw[h1,h2]
       rw[integral_finsetSum _ fun ab _ =>(hA _ (Hn ab)).continuous.integrable_of_hasCompactSupport
             ((hcsK _)),
         integral_finsetSum _ fun ab _ =>(Hn ab).continuous.integrable_of_hasCompactSupport
             ((hcsK _))]
       exact sum_congr rfl fun ab _=>hspan ab.1 ab.2 (Hn ab) (hHn ab.1 ab.2)
     have hdS:∀ x,‖F x-S x‖ ≤ η / (2*M):=fun x=>by
       have:S x=∑ ab∈range N×ˢrange N,Hn ab x:=by simp[S]
       rw[this];exact(hdist x).le
     have hle1:‖∫ x,(hA (bo i j t₀) F x-hA (bo i j t₀) S x)
         ∂(pc hp hq)‖≤‖W‖*(η / (2*M)):=by
       refine(norm_integral_le_integral_norm _).trans ?_
       refine(integral_mono
         (((hA _ F).continuous.sub (hA _ S).continuous).norm.integrable_of_hasCompactSupport
           ((hcsK _)))
         (integrable_const (‖W‖*(η / (2*M)))) fun x => ?_).trans (by simp)
       change ‖((W x:ℝ):ℂ)*F (act hp _ x)-((W x:ℝ):ℂ)*S (act hp _ x)‖≤_
       rw[←mul_sub,norm_mul,norm_real,norm_eq_abs]
       exact mul_le_mul (ContinuousMap.norm_coe_le_norm W x) (hdS _) (norm_nonneg _)
         (norm_nonneg W)
     have hle2:‖∫ x,(S x-F x)∂(pc hp hq)‖ ≤ η / (2*M):=by
       refine(norm_integral_le_integral_norm _).trans ?_
       refine(integral_mono ((S.continuous.sub F.continuous).norm.integrable_of_hasCompactSupport
           ((hcsK _)))
         (integrable_const (η / (2*M))) fun x=>by
           change ‖S x-F x‖≤_;rw[norm_sub_rev];exact hdS x).trans (by simp)
     have htot : η ≤ (‖W‖+1)*(η / (2*M)):=by
       have heq:(∫ x,hA (bo i j t₀) F x ∂(pc hp hq) -∫ x,F x ∂(pc hp hq)) =
           (∫ x,(hA (bo i j t₀) F x-hA (bo i j t₀) S x)∂(pc hp hq)) +
             (∫ x,(S x-F x)∂(pc hp hq)):=by
         rw[integral_sub ((hA _ F).continuous.integrable_of_hasCompactSupport ((hcsK _)))
             ((hA _ S).continuous.integrable_of_hasCompactSupport ((hcsK _))),
           integral_sub (S.continuous.integrable_of_hasCompactSupport ((hcsK _)))
             (F.continuous.integrable_of_hasCompactSupport ((hcsK _))),
           zl]
         ring
       change ‖∫ x,hA (bo i j t₀) F x ∂(pc hp hq) -∫ x,F x ∂(pc hp hq)‖≤(‖W‖+1)*(η / (2*M));rw[heq]
       have htr:=norm_add_le (∫ x,(hA (bo i j t₀) F x-hA (bo i j t₀) S x)∂(pc hp hq))
         (∫ x,(S x-F x)∂(pc hp hq))
       calc ‖(∫ x,(hA (bo i j t₀) F x-hA (bo i j t₀) S x)∂(pc hp hq)) +
               (∫ x,(S x-F x)∂(pc hp hq))‖
           ≤ ‖W‖*(η / (2*M)) + η / (2*M):=htr.trans (add_le_add hle1 hle2)
         _ = (‖W‖+1)*(η / (2*M)):=by ring
     have hlt:(‖W‖+1)*(η / (2*M)) < η := by
       rw[mul_div_assoc',div_lt_iff₀ (by positivity)]
       dsimp only[M];nlinarith[norm_nonneg W]
     linarith
   let K:ℕ:=Nat.ceil (10 * |t|)+1
   have hKp:(0:ℝ)<(K:ℝ):=cast_pos.mpr (by omega)
   have zp : |t/(K:ℝ)| ≤ 1/10:=by
     rw[abs_div,abs_of_pos hKp,div_le_iff₀ hKp]
     have h1:10 * |t| ≤ (Nat.ceil (10 * |t|):ℝ):=Nat.le_ceil _
     have h2:(K:ℝ)=(Nat.ceil (10 * |t|):ℝ)+1:=by simp[K]
     linarith
   have hpow:∀ n:ℕ,bo i j ((n:ℝ)*(t/(K:ℝ))) =
       (bo i j (t/(K:ℝ)))^n:=by
     intro n;induction n with
     | zero=>simp[bo,eb]
     | succ n ih =>
       rw[cast_add,cast_one,add_mul,one_mul,pow_succ,←ih];exact et _ _ _
   have hKt:(K:ℝ)*(t/(K:ℝ))=t:=mul_div_cancel₀ t hKp.ne';change bo i j t∈Jsub;rw[←hKt,hpow K]
   exact Jsub.pow_mem (zg _ zp) K
private def ta {p q:ℕ}(hp:1≤p)(hq:1≤q) (f:C(Sph p×Sph q,ℂ)):Lp ℂ 2 (pc hp hq) :=
 have _:=ig hp hq
 ContinuousMap.toLp (E:=ℂ) 2 (pc hp hq) ℂ f
private lemma tg {p q:ℕ}(hp:1≤p)(hq:1≤q)(f:C(Sph p×Sph q,ℂ)) :
  (ta hp hq f:Sph p×Sph q→ℂ) =ᵐ[pc hp hq] f:=by
 have _:=ig hp hq;exact ContinuousMap.coeFn_toLp (E:=ℂ) (p:=2) (μ := pc hp hq) (𝕜 := ℂ) f
private lemma tc {p q:ℕ}(hp:1≤p)(hq:1≤q) (f g:C(Sph p×Sph q,ℂ)) :
 ta hp hq (f+g)=ta hp hq f+ta hp hq g:=map_add _ f g
private lemma tj {p q:ℕ}(hp:1≤p)(hq:1≤q) (f g:C(Sph p×Sph q,ℂ)) :
 ta hp hq (f-g)=ta hp hq f-ta hp hq g:=map_sub _ f g
private lemma ts {p q:ℕ}(hp:1≤p)(hq:1≤q) (c:ℂ) (f:C(Sph p×Sph q,ℂ)) :
 ta hp hq (c•f)=c•ta hp hq f:=map_smul _ c f
private lemma inn {p q:ℕ}(hp:1≤p)(hq:1≤q) (f g:C(Sph p×Sph q,ℂ)) :
  inner ℂ (ta hp hq f) (ta hp hq g) =
   ∫ x,g x*star (f x)∂(pc hp hq):=by
 rw[L2.inner_def]
 refine integral_congr_ae ?_
 filter_upwards [tg hp hq f,tg hp hq g] with x hfx hgx
 rw[hfx,hgx,RCLike.inner_apply,RCLike.star_def]
private lemma ns {p q:ℕ}(hp:1≤p)(hq:1≤q) (f:C(Sph p×Sph q,ℂ)) :
  ‖ta hp hq f‖^2=∫ x,‖f x‖^2 ∂(pc hp hq):=by
 have h:=congrArg Complex.re (inn hp hq f f);rw[inner_self_eq_norm_sq_to_K] at h
 have h':‖ta hp hq f‖^2=(∫ x,f x*star (f x)∂(pc hp hq)).re:=by
  simpa[sq] using h
 rw[h']
 have hpt:∀ x,f x*star (f x)=((‖f x‖^2:ℝ):ℂ) :=
  fun x=>by rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq]
 simp_rw[hpt];rw[integral_complex_ofReal,ofReal_re]
private lemma nt {p q:ℕ}(hp:1≤p)(hq:1≤q) (f:C(Sph p×Sph q,ℂ)) : ‖ta hp hq f‖≤‖f‖:=by
 have _:=ig hp hq
 have hsq:‖ta hp hq f‖^2≤‖f‖^2:=by
  rw[ns]
  refine(integral_mono ((f.continuous.norm.pow 2).integrable_of_hasCompactSupport ((hcsK _)))
   (integrable_const _) fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f x) 2).trans ?_
  simp[measureReal_def]
 exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg f) (by simpa only[sq] using hsq)
private lemma ti {p q:ℕ}(hp:1≤p)(hq:1≤q) : Function.Injective (ta hp hq):=fun f g hfg=>by
 ext x
 have hae:(ta hp hq f:Sph p×Sph q→ℂ) =ᵐ[pc hp hq]
  (ta hp hq g:Sph p×Sph q→ℂ):=by rw[hfg]
 exact eoa hp hq f.continuous g.continuous ((tg hp hq f).symm.trans (hae.trans (tg hp hq g))) x
private lemma td {p q:ℕ}(hp:1≤p)(hq:1≤q) : DenseRange (ta hp hq):=by
 have _:=ig hp hq
 exact ContinuousMap.toLp_denseRange (p:=2) ℂ (pc hp hq) ℂ (by norm_num)
private def na {p q:ℕ}(hp:1≤p)(hq:1≤q) : Lp ℂ 2 (pc hp hq) →L[ℂ] Lp ℂ 2 (pc hp hq) :=
 (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ pg (mc hp hq)).toContinuousLinearMap
private lemma nb {p q:ℕ}(hp:1≤p)(hq:1≤q) (f:C(Sph p×Sph q,ℂ)) : na hp hq (ta hp hq f) =
   ta hp hq ⟨fun x=>f (pg x),f.continuous.comp (cl p q)⟩:=by
 apply Lp.ext
 have h1:=MeasureTheory.Lp.coeFn_compMeasurePreserving (ta hp hq f) (mc hp hq)
 have h2:(fun x=>(ta hp hq f:Sph p×Sph q→ℂ) (pg x)) =ᵐ[pc hp hq]
   (fun x=>f (pg x)) :=
  (mc hp hq).quasiMeasurePreserving.ae_eq_comp (tg hp hq f)
 let fn:C(Sph p×Sph q,ℂ) :=⟨fun x=>f (pg x),f.continuous.comp (cl p q)⟩
 exact h1.trans (h2.trans (tg hp hq fn).symm)
private def Ha {p q:ℕ}(hp:1≤p)(hq:1≤q) : Submodule ℂ (Lp ℂ 2 (pc hp hq)) :=
 LinearMap.ker ((na hp hq-ContinuousLinearMap.id ℂ _).toLinearMap)
private lemma mn {p q:ℕ}(hp:1≤p)(hq:1≤q) {F:Lp ℂ 2 (pc hp hq)} : F∈Ha hp hq↔na hp hq F=F:=by
 simp[Ha,sub_eq_zero]
private lemma ih0 {p q:ℕ}(hp:1≤p)(hq:1≤q) : IsClosed (Ha hp hq:Set (Lp ℂ 2 (pc hp hq))):=by
 change IsClosed ((na hp hq-ContinuousLinearMap.id ℂ (Lp ℂ 2 (pc hp hq))) ⁻¹' {0})
 exact isClosed_singleton.preimage (na hp hq-ContinuousLinearMap.id ℂ _).continuous
private instance instCompleteHeven {p q:ℕ}(hp:1≤p)(hq:1≤q) : CompleteSpace (Ha hp hq) :=
 (ih0 hp hq).completeSpace_coe
private lemma tm {p q:ℕ}(hp:1≤p)(hq:1≤q) {f:C(Sph p×Sph q,ℂ)}(hf:∀ x,f (pg x)=f x) :
  ta hp hq f∈Ha hp hq:=by
 rw[mn,nb]
 congr 1;ext x;exact hf x
private def tb {p q:ℕ}(hp:1≤p)(hq:1≤q) (f:C(Sph p×Sph q,ℂ)) (hf:∀ x,f (pg x)=f x):Ha hp hq :=
 ⟨ta hp hq f,tm hp hq hf⟩
private lemma ew {p q:ℕ}(hp:1≤p)(hq:1≤q) (F:Ha hp hq) {ε : ℝ} (hε : 0 < ε) :
  ∃(f:C(Sph p×Sph q,ℂ)) (hf:∀ x,f (pg x)=f x),
   ‖F-tb hp hq f hf‖ < ε := by
 obtain⟨g,hg⟩:=Metric.denseRange_iff.mp (td hp hq) F.1 ε hε;rw[dist_eq_norm] at hg
 let f:C(Sph p×Sph q,ℂ):=⟨fun x=>(1/2:ℂ)*(g x+g (pg x)),
  continuous_const.mul (g.continuous.add (g.continuous.comp (cl p q)))⟩
 have hf:∀ x,f (pg x)=f x:=fun x=>by
  change(1/2:ℂ)*(g (pg x)+g (pg (pg x))) =(1/2:ℂ)*(g x+g (pg x));rw[pp0,add_comm]
 refine⟨f,hf,?_⟩
 have hfeq:ta hp hq f=(1/2:ℂ)•(ta hp hq g+na hp hq (ta hp hq g)):=by
  rw[nb,←tc,←ts];rfl
 have hE:F.1=(1/2:ℂ)•(F.1+na hp hq F.1):=by
  rw[(mn hp hq).mp F.2,←two_smul ℂ F.1,smul_smul];norm_num
 have hA:‖na hp hq (F.1-ta hp hq g)‖=‖F.1-ta hp hq g‖ :=
  (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ pg (mc hp hq)).norm_map _
 change ‖F.1-ta hp hq f‖ < ε
 have hdiff:F.1-ta hp hq f =
   (1/2:ℂ)•((F.1-ta hp hq g)+na hp hq (F.1-ta hp hq g)):=by
  conv_lhs=>arg 1;rw[hE]
  rw[hfeq,map_sub,←smul_sub];congr 1;abel
 rw[hdiff,norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
 have htr:=norm_add_le (F.1-ta hp hq g) (na hp hq (F.1-ta hp hq g));rw[hA] at htr;linarith
private def ph {p q:ℕ}(hp:1≤p) (ν : ℝ) (g:SOpq p q) (f:C(Sph p×Sph q,ℂ)):C(Sph p×Sph q,ℂ) :=
 ⟨fun x=>rf (p+q-2) ν (rad g x)*f (act hp g x),
  by
   have hr:Continuous (fun x=>rad g x) :=(cr _)
   have hrp:∀ x,rad g x≠0:=fun x=>(rp hp g x).ne'
   have hpow:Continuous (fun x=>rf (p+q-2) ν (rad g x)) :=
    (continuous_ofReal.comp (hr.rpow_const fun x=>Or.inl (hrp x))).mul
     (Complex.continuous_exp.comp ((continuous_const.mul
      (continuous_ofReal.comp (hr.log hrp))).neg))
   exact hpow.mul (f.continuous.comp ((cz hp _)))⟩
private lemma pic {p q:ℕ}(hp:1≤p) (ν : ℝ)(f:C(Sph p×Sph q,ℂ)) : ph hp ν 1 f=f:=by
 ext x;simp[ph,rj,ri,ao]
private lemma pm2 {p q:ℕ}(hp:1≤p) (ν : ℝ) (g₁ g₂:SOpq p q) (f:C(Sph p×Sph q,ℂ)) :
  ph hp ν (g₁*g₂) f=ph hp ν g₁ (ph hp ν g₂ f):=by
 ext x
 simp only[ph,coe_mk,ru hp g₁ g₂ x,am hp g₁ g₂ x,r6 _ ν (rp hp g₂ _) (rp hp g₁ x)];ring
private lemma pa0 {p q:ℕ}(hp:1≤p) (ν : ℝ) (g:SOpq p q) (f1 f2:C(Sph p×Sph q,ℂ)) :
  ph hp ν g (f1+f2)=ph hp ν g f1+ph hp ν g f2:=by
 ext x;simp[ph,mul_add]
private lemma ps1 {p q:ℕ}(hp:1≤p) (ν : ℝ) (g:SOpq p q) (c:ℂ) (f:C(Sph p×Sph q,ℂ)) :
  ph hp ν g (c•f)=c•ph hp ν g f:=by
 ext x;simp[ph,mul_left_comm]
private lemma pe0 {p q:ℕ}(hp:1≤p) (ν : ℝ) (g:SOpq p q) {f:C(Sph p×Sph q,ℂ)}
  (hf:∀ x,f (pg x)=f x) (x:Sph p×Sph q) :
  ph hp ν g f (pg x)=ph hp ν g f x:=by
 simp only[ph,coe_mk,rq,ap,hf]
private lemma pnt {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (g:SOpq p q) (f:C(Sph p×Sph q,ℂ)) :
  ‖ta hp hq (ph hp ν g f)‖=‖ta hp hq f‖:=by
 have hsq:‖ta hp hq (ph hp ν g f)‖^2=‖ta hp hq f‖^2:=by
  rw[ns,ns]
  let H:C(Sph p×Sph q,ℂ) :=
   ⟨fun x=>((‖f x‖^2:ℝ):ℂ),continuous_ofReal.comp (f.continuous.norm.pow 2)⟩
  have hj:=congrArg Complex.re (i9 hp hq hpq g H)
  have hlhs:∀ x,((rad g x^(-((p+q-2:ℕ):ℝ)):ℝ):ℂ)*H (act hp g x) =
    ((‖ph hp ν g f x‖^2:ℝ):ℂ):=fun x=>by
   simp only[ph,coe_mk,norm_mul,mul_pow,rx _ ν (rp hp g x),H,ofReal_mul]
  simp_rw[hlhs] at hj
  change(∫ x,((‖ph hp ν g f x‖^2:ℝ):ℂ)∂(pc hp hq)).re =(∫ x,((‖f x‖^2:ℝ):ℂ)∂(pc hp hq)).re at hj
  rw[integral_complex_ofReal,ofReal_re,integral_complex_ofReal,ofReal_re] at hj;exact hj
 exact(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
private def tl {p q:ℕ}(hp:1≤p)(hq:1≤q) : C(Sph p×Sph q,ℂ) →ₗ[ℂ] Lp ℂ 2 (pc hp hq) where
 toFun:=ta hp hq
 map_add':=tc hp hq
 map_smul':=ts hp hq
private def pi1 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (g:SOpq p q) :
  LinearMap.range (tl hp hq) →ₗᵢ[ℂ] Lp ℂ 2 (pc hp hq) where
 toFun:=fun y=>ta hp hq (ph hp ν g (Classical.choose y.2))
 map_add':=fun y1 y2=>by
  have heq:Classical.choose (y1+y2).2 =
    Classical.choose y1.2+Classical.choose y2.2 :=
   ti hp hq (by
    have h1:ta hp hq (Classical.choose y1.2)=y1.1:=Classical.choose_spec y1.2
    have h2:ta hp hq (Classical.choose y2.2)=y2.1:=Classical.choose_spec y2.2
    have h12:ta hp hq (Classical.choose (y1+y2).2)=(y1+y2).1 :=Classical.choose_spec (y1+y2).2
    rw[h12,tc,h1,h2];rfl)
  rw[heq,pa0,tc]
 map_smul':=fun c y=>by
  have heq:Classical.choose (c•y).2=c•Classical.choose y.2 :=
   ti hp hq (by
    have h1:ta hp hq (Classical.choose y.2)=y.1:=Classical.choose_spec y.2
    have hc:ta hp hq (Classical.choose (c•y).2)=(c•y).1 :=Classical.choose_spec (c•y).2
    rw[hc,ts,h1];rfl)
  simp only[RingHom.id_apply,heq,ps1,ts]
 norm_map':=fun y=>by
  have h1:ta hp hq (Classical.choose y.2)=y.1:=Classical.choose_spec y.2
  exact(pnt hp hq hpq ν g _).trans (congrArg norm h1)
private def pk {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (g:SOpq p q) :
  Lp ℂ 2 (pc hp hq) →L[ℂ] Lp ℂ 2 (pc hp hq) :=
 (pi1 hp hq hpq ν g).toContinuousLinearMap.extend (LinearMap.range (tl hp hq)).subtypeL
private lemma p3 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (g:SOpq p q) (f:C(Sph p×Sph q,ℂ)) :
  pk hp hq hpq ν g (ta hp hq f)=ta hp hq (ph hp ν g f):=by
 let D:=LinearMap.range (tl hp hq);let y:D:=⟨ta hp hq f,⟨f,rfl⟩⟩
 have hd:DenseRange D.subtypeL:=Metric.denseRange_iff.mpr fun x ε hε => by
  obtain⟨f0,hf₀⟩:=Metric.denseRange_iff.mp (td hp hq) x ε hε;exact⟨⟨ta hp hq f0,⟨f0,rfl⟩⟩,hf₀⟩
 have hui:IsUniformInducing D.subtypeL:=Isometry.isUniformInducing fun _ _=>rfl
 have h:=ContinuousLinearMap.extend_eq (pi1 hp hq hpq ν g).toContinuousLinearMap hd hui y
 have hch:Classical.choose y.2=f:=ti hp hq (Classical.choose_spec y.2)
 exact h.trans (congrArg (fun f0=>ta hp hq (ph hp ν g f0)) hch)
private lemma pil {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) :
  pk hp hq hpq ν 1=ContinuousLinearMap.id ℂ _ :=
 ContinuousLinearMap.ext<|congrFun ((td hp hq).equalizer
  (pk hp hq hpq ν 1).continuous continuous_id
  (funext fun f=>by simp[p3,pic]))
private lemma pm1 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (g₁ g₂:SOpq p q) :
  pk hp hq hpq ν (g₁*g₂) =
   (pk hp hq hpq ν g₁).comp (pk hp hq hpq ν g₂) :=
 ContinuousLinearMap.ext<|congrFun ((td hp hq).equalizer (pk hp hq hpq ν (g₁*g₂)).continuous
  ((pk hp hq hpq ν g₁).comp (pk hp hq hpq ν g₂)).continuous
  (funext fun f=>by simp[p3,pm2]))
private lemma pn0 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (g:SOpq p q) (F:Lp ℂ 2 (pc hp hq)) :
  ‖pk hp hq hpq ν g F‖=‖F‖ :=
 congrFun ((td hp hq).equalizer
  (continuous_norm.comp (pk hp hq hpq ν g).continuous) continuous_norm
  (funext fun f=>by
   dsimp only[Function.comp_apply];rw[p3 hp hq hpq,pnt hp hq hpq])) F
private lemma pm0 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ)
  (g:SOpq p q) {F:Lp ℂ 2 (pc hp hq)}(hF:F∈Ha hp hq) :
  pk hp hq hpq ν g F∈Ha hp hq:=by
 have hcomm:(na hp hq).comp (pk hp hq hpq ν g) =
   (pk hp hq hpq ν g).comp (na hp hq) :=
  ContinuousLinearMap.ext<|congrFun ((td hp hq).equalizer
   ((na hp hq).comp (pk hp hq hpq ν g)).continuous
   ((pk hp hq hpq ν g).comp (na hp hq)).continuous
   (funext fun f=>by
    dsimp only[Function.comp_apply,ContinuousLinearMap.comp_apply];rw[p3,nb,nb,p3]
    congr 1;ext x;simp[ph,rq,ap]))
 rw[mn] at hF ⊢
 have:=congrFun (congrArg DFunLike.coe hcomm) F
 simpa only[ContinuousLinearMap.comp_apply,hF] using this
private lemma c0 {p q:ℕ}(hp:1≤p) (ν : ℝ) (f:C(Sph p×Sph q,ℂ)) :
  Continuous (fun gx:SOpq p q×(Sph p×Sph q) =>
   ph hp ν gx.1 f gx.2):=by
 have hrp:∀ gx:SOpq p q×(Sph p×Sph q),rad gx.1 gx.2≠0 :=fun gx=>(rp hp gx.1 gx.2).ne'
 have hpow:Continuous (fun gx:SOpq p q×(Sph p×Sph q) =>
   rf (p+q-2) ν (rad gx.1 gx.2)) :=
  (continuous_ofReal.comp (ck.rpow_const fun gx =>Or.inl (hrp gx))).mul
   (Complex.continuous_exp.comp ((continuous_const.mul (continuous_ofReal.comp (ck.log hrp))).neg))
 exact hpow.mul (f.continuous.comp (c4 hp))
private lemma c5 {α β : Type}[TopologicalSpace α][TopologicalSpace β]
  [CompactSpace β] {ϕ : α → β → ℝ} (hϕ : Continuous fun ab : α × β => ϕ ab.1 ab.2)
  (a₀ : α) (h0:∀ b,ϕ a₀ b=0) {δ : ℝ} (hδ : 0 < δ) :
  ∀ᶠ a in nhds a₀,∀ b,ϕ a b ≤ δ := by
 have ho:IsOpen {ab : α × β | ϕ ab.1 ab.2 < δ}:=isOpen_lt hϕ continuous_const
 have hA:∀ b : β,∃(U:Set α) (V:Set β),
   IsOpen U∧IsOpen V∧a₀∈U∧b∈V∧U×ˢV⊆{ab | ϕ ab.1 ab.2 < δ}:=fun b =>
  isOpen_prod_iff.mp ho a₀ b (by change ϕ a₀ b < δ;rw[h0 b];exact hδ)
 choose U V hUo hVo haU hbV hUV using hA
 obtain⟨s,hs⟩:=isCompact_univ.elim_finite_subcover V hVo fun b _ =>Set.mem_iUnion.mpr ⟨b,hbV b⟩
 filter_upwards [(isOpen_biInter_finset fun b _=>hUo b).mem_nhds
  (Set.mem_iInter₂.mpr fun b _=>haU b)] with a ha b
 obtain⟨b₀,hb₀s,hbb0⟩:=Set.mem_iUnion₂.mp (hs (Set.mem_univ b))
 have hlt : ϕ a b < δ := @hUV b₀ (a,b) ⟨Set.mem_iInter₂.mp ha b₀ hb₀s,hbb0⟩;exact hlt.le
private lemma epn {p q:ℕ}(hp:1≤p) (ν : ℝ) (f:C(Sph p×Sph q,ℂ)) (g0:SOpq p q) {δ : ℝ} (hδ : 0 < δ) :
  ∀ᶠ g in nhds g0,‖ph hp ν g f-ph hp ν g0 f‖ ≤ δ := by
 filter_upwards [c5 (ϕ := fun g x=>‖ph hp ν g f x-ph hp ν g0 f x‖)
  (continuous_norm.comp ((c0 hp ν f).sub ((ph hp ν g0 f).continuous.comp continuous_snd)))
  g0 (fun x=>by simp) hδ] with g hg
 exact(ContinuousMap.norm_le _ hδ.le).mpr hg
private lemma psc {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (F:Lp ℂ 2 (pc hp hq)) :
  Continuous (fun g:SOpq p q=>pk hp hq hpq ν g F):=by
 rw[continuous_iff_continuousAt];intro g0;rw[ContinuousAt,Metric.tendsto_nhds];intro ε hε
 obtain⟨f,hf⟩:=Metric.denseRange_iff.mp (td hp hq) F (ε / 3) (by positivity)
 rw[dist_eq_norm] at hf
 filter_upwards [epn hp ν f g0 (by positivity:0 < ε / 3)] with g hsup
 have hcont_diff:‖pk hp hq hpq ν g (ta hp hq f) -
   pk hp hq hpq ν g0 (ta hp hq f)‖ ≤ ε / 3:=by
  rw[p3 hp hq hpq,p3 hp hq hpq,←tj];exact(nt hp hq _).trans hsup
 rw[dist_eq_norm]
 have hsplit:pk hp hq hpq ν g F-pk hp hq hpq ν g0 F =pk hp hq hpq ν g (F-ta hp hq f) +
    (pk hp hq hpq ν g (ta hp hq f)-pk hp hq hpq ν g0 (ta hp hq f)) -
    pk hp hq hpq ν g0 (F-ta hp hq f):=by
  simp only[map_sub];abel
 rw[hsplit]
 have h1:=norm_sub_le (pk hp hq hpq ν g (F-ta hp hq f) +
   (pk hp hq hpq ν g (ta hp hq f)-pk hp hq hpq ν g0 (ta hp hq f)))
  (pk hp hq hpq ν g0 (F-ta hp hq f))
 have h2:=norm_add_le (pk hp hq hpq ν g (F-ta hp hq f))
  (pk hp hq hpq ν g (ta hp hq f)-pk hp hq hpq ν g0 (ta hp hq f))
 rw[pn0 hp hq hpq] at h1 h2;linarith
private def pb {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ):URep (SOpq p q) (Ha hp hq) where
 toHom :=
  { toFun:=fun g =>
     { toFun:=fun F=>⟨pk hp hq hpq ν g F.1,pm0 hp hq hpq ν g F.2⟩
       invFun:=fun F=>⟨pk hp hq hpq ν g⁻¹ F.1,pm0 hp hq hpq ν g⁻¹ F.2⟩
       map_add':=fun F1 F2=>Subtype.ext (map_add _ F1.1 F2.1)
       map_smul':=fun c F=>Subtype.ext (map_smul _ c F.1)
       left_inv:=fun F=>Subtype.ext (by
        change((pk hp hq hpq ν g⁻¹).comp (pk hp hq hpq ν g)) F.1=F.1
        rw[←pm1,inv_mul_cancel,pil];rfl)
       right_inv:=fun F=>Subtype.ext (by
        change((pk hp hq hpq ν g).comp (pk hp hq hpq ν g⁻¹)) F.1=F.1
        rw[←pm1,mul_inv_cancel,pil];rfl)
       norm_map':=fun F=>pn0 hp hq hpq ν g F.1 }
    map_one':=by
     ext F:1;apply Subtype.ext
     change pk hp hq hpq ν 1 F.1=F.1;rw[pil];rfl
    map_mul':=fun g₁ g₂=>by
     ext F:1;apply Subtype.ext
     change pk hp hq hpq ν (g₁*g₂) F.1 =((pk hp hq hpq ν g₁).comp (pk hp hq hpq ν g₂)) F.1
     rw[pm1] }
 continuous_apply:=fun F =>(psc hp hq hpq ν F.1).subtype_mk _
private lemma p1 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (g:SOpq p q) (f:C(Sph p×Sph q,ℂ))
  (hf:∀ x,f (pg x)=f x) :
  (pb hp hq hpq ν).toHom g (tb hp hq f hf) =
   tb hp hq (ph hp ν g f) (pe0 hp ν g hf) :=
 Subtype.ext (p3 hp hq hpq ν g f)
private lemma cn {n:Type}[Fintype n][DecidableEq n] (X:Matrix n n ℝ) (r s:n) :
  ContDiff ℝ (⊤:ℕ∞) (fun t:ℝ=>NormedSpace.exp (t•X) r s):=by
 have hdiff:∀(M:Matrix n n ℝ) (t:ℝ),
    HasDerivAt (fun τ => (NormedSpace.exp (τ • X)*M) r s)
     ((NormedSpace.exp (t•X)*(X*M)) r s) t:=fun M t=>by
  simp only[mul_apply]
  refine(HasDerivAt.fun_sum fun a _ =>(he3 X t r a).mul_const (M a s)).congr_deriv ?_
  simp only[mul_apply,sum_mul,mul_sum];rw[sum_comm]
  exact sum_congr rfl fun a _=>sum_congr rfl fun b _=>by ring
 have hstep:∀ k:ℕ,∀ M:Matrix n n ℝ,
    ContDiff ℝ (k:ℕ) (fun t:ℝ=>(NormedSpace.exp (t•X)*M) r s):=by
  intro k;induction k with
  | zero =>
    intro M
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t=>(hdiff M t).continuousAt)
  | succ k ih =>
    intro M
    refine(contDiff_succ_iff_deriv (n:=(k:ℕ∞))).mpr
     ⟨fun t=>(hdiff M t).differentiableAt,fun h=>absurd h (by simp),?_⟩
    have hA:deriv (fun τ => (NormedSpace.exp (τ • X)*M) r s) =
      fun t=>(NormedSpace.exp (t•X)*(X*M)) r s :=
     funext fun t=>(hdiff M t).deriv
    rw[hA];exact ih (X*M)
 exact contDiff_infty.mpr fun k=>by simpa only[Matrix.mul_one] using hstep k 1
private def Is (p q:ℕ)(f:C(Sph p×Sph q,ℂ)):Prop :=∃(U:Set (Fin p⊕Fin q→ℝ)) (F:(Fin p⊕Fin q→ℝ)→ℂ),
 IsOpen U∧(∀ x:Sph p×Sph q,co x∈U) ∧
 (∀ z,z∈U → -z∈U)∧(∀ z∈U,F (-z)=F z) ∧
 ContDiffOn ℝ (⊤:ℕ∞) F U∧∀ x:Sph p×Sph q,f x=F (co x)
private lemma ie {p q:ℕ}{f:C(Sph p×Sph q,ℂ)}(hf:Is p q f) (x:Sph p×Sph q) : f (pg x)=f x:=by
 obtain⟨U,F,_,hU,_,hFev,_,hfeq⟩:=hf
 have hcv:co (pg x) = -co x:=by ext s;cases s <;> rfl
 rw[hfeq (pg x),hcv,hFev _ (hU x),←hfeq x]
private lemma iz {p q:ℕ}(hp:1≤p) (ν : ℝ) (g:SOpq p q) {f:C(Sph p×Sph q,ℂ)}(hf:Is p q f) :
  Is p q (ph hp ν g f):=by
 obtain⟨U,F,hUo,hUmem,hUsym,hFev,hFs,hfeq⟩:=hf
 let hT:(Fin p⊕Fin q→ℝ)→(Fin p⊕Fin q→ℝ):=fun z=>g⁻¹.1.1.mulVec z
 let hE:(Fin p⊕Fin q→ℝ)→ℝ:=fun z=>∑ i:Fin p,(hT z (Sum.inl i))^2
 let rG:(Fin p⊕Fin q→ℝ)→ℝ:=fun z=>sqrt (hE z)
 let aG:(Fin p⊕Fin q→ℝ)→(Fin p⊕Fin q→ℝ):=fun z r=>(rG z)⁻¹ * hT z r
 have hlin_s:ContDiff ℝ (⊤:ℕ∞) hT:=contDiff_pi.mpr fun r=>by
  simp only[hT,mulVec,dotProduct]
  exact ContDiff.sum fun s _=>contDiff_const.mul (contDiff_apply ℝ ℝ s)
 have hrsq_s:ContDiff ℝ (⊤:ℕ∞) hE :=
  ContDiff.sum fun i _=>((contDiff_apply ℝ ℝ (Sum.inl i)).comp hlin_s).pow 2
 let W0:Set (Fin p⊕Fin q→ℝ):={z | 0<hE z}
 have hW0o:IsOpen W0:=isOpen_lt continuous_const hrsq_s.continuous
 have hZ:ContDiffOn ℝ (⊤:ℕ∞) rG W0 :=
  fun z hz=>(hrsq_s.contDiffAt.sqrt (ne_of_gt hz)).contDiffWithinAt
 have hW:ContDiffOn ℝ (⊤:ℕ∞) aG W0 :=
  contDiffOn_pi.mpr fun r =>
   (hZ.inv fun _ hz=>(sqrt_pos.mpr hz).ne').mul ((contDiff_apply ℝ ℝ r).comp hlin_s).contDiffOn
 let V:Set (Fin p⊕Fin q→ℝ):=W0∩aG ⁻¹' U
 have hVo:IsOpen V:=hW.continuousOn.isOpen_inter_preimage hW0o hUo
 have hV:∀ x:Sph p×Sph q,aG (co x)=co (act hp g x):=fun x=>by
  ext s;cases s <;> rfl
 have z0:∀ x:Sph p×Sph q,co x∈V:=fun x =>⟨rt hp g x,by rw[Set.mem_preimage,hV];exact hUmem _⟩
 have z1:∀ z,z∈V → -z∈V:=fun z ⟨hz1,hz2⟩=>by
  have hA:hE (-z)=hE z:=by simp[hE,hT,Matrix.mulVec_neg]
  have hI:aG (-z) = -aG z:=by
   ext r;simp[aG,rG,hA,hT,Matrix.mulVec_neg,mul_neg]
  exact⟨by change 0<hE (-z);rwa[hA],
   by rw[Set.mem_preimage,hI];exact hUsym _ hz2⟩
 let G:(Fin p⊕Fin q→ℝ)→ℂ:=fun z=>rf (p+q-2) ν (rG z)*F (aG z)
 have z2:∀ z∈V,G (-z)=G z:=fun z ⟨_,hz2⟩=>by
  have hA:hE (-z)=hE z:=by simp[hE,hT,Matrix.mulVec_neg]
  have hI:aG (-z) = -aG z:=by
   ext r;simp[aG,rG,hA,hT,Matrix.mulVec_neg,mul_neg]
  simp only[G,rG,hA,hI,hFev _ hz2]
 have hrp_s:ContDiffOn ℝ (⊤:ℕ∞) (fun z=>rf (p+q-2) ν (rG z)) V:=by
  have hrV:ContDiffOn ℝ (⊤:ℕ∞) rG V:=hZ.mono Set.inter_subset_left
  have hrne:∀ z∈V,rG z≠0:=fun _ hz=>(sqrt_pos.mpr hz.1).ne'
  have h1:ContDiffOn ℝ (⊤:ℕ∞)
    (fun z=>((rG z^(-((p+q-2:ℕ):ℝ)/2):ℝ):ℂ)) V :=
   ofRealCLM.contDiff.comp_contDiffOn (fun z hz=>(hrV z hz).rpow_const_of_ne (hrne z hz))
  have h2:ContDiffOn ℝ (⊤:ℕ∞)
    (fun z=>Complex.exp (-(I*(ν : ℂ)*(log (rG z):ℂ)))) V :=
   Complex.contDiff_exp.comp_contDiffOn ((contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn
     (hrV.log hrne))).neg)
  exact h1.mul h2
 have hGs:ContDiffOn ℝ (⊤:ℕ∞) G V :=
  hrp_s.mul (hFs.comp (hW.mono Set.inter_subset_left) fun _ hz=>hz.2)
 exact⟨V,G,hVo,z0,z1,z2,hGs,fun x=>by
  simp only[ph,coe_mk,G,hV,←hfeq (act hp g x)];rfl⟩
private lemma ii {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
   (ν : ℝ) {X:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ}(hX:X∈sopq p q)
   {f:C(Sph p×Sph q,ℂ)}(hf:Is p q f) :
   ∃(f1:C(Sph p×Sph q,ℂ)) (hf₁:Is p q f1),
     (∀ x,HasDerivAt (fun t:ℝ=>ph hp ν (ex X hX t) f x) (f1 x) 0) ∧
     (∀ γ : ℝ→SOpq p q,IOP p q X γ →
       HasDerivAt (fun t:ℝ=>(pb hp hq hpq ν).toHom (γ t) (tb hp hq f (ie hf)))
         (tb hp hq f1 (ie hf₁)) 0):=by
 rcases id hf with ⟨U,F,hUo,hUmem,hUsym,hFev,hFs,hfeq⟩
 let E:Type:=ℝ×(Fin p⊕Fin q→ℝ)
 let hI:E→(Fin p⊕Fin q→ℝ):=fun tz r => ∑ s,NormedSpace.exp ((-tz.1)•X) r s*tz.2 s
 let hA:E→ℝ:=fun tz=>∑ i:Fin p,(hI tz (Sum.inl i))^2
 let rX:E→ℝ:=fun tz=>sqrt (hA tz)
 let aX:E→(Fin p⊕Fin q→ℝ):=fun tz r=>(rX tz)⁻¹ * hI tz r
 have hlin_s:ContDiff ℝ (⊤:ℕ∞) hI :=
   contDiff_pi.mpr fun r=>ContDiff.sum fun s _ =>((cn X r s).comp contDiff_fst.neg).mul
       ((contDiff_apply ℝ ℝ s).comp contDiff_snd)
 have hrsq_s:ContDiff ℝ (⊤:ℕ∞) hA :=
   ContDiff.sum fun i _=>((contDiff_apply ℝ ℝ (Sum.inl i)).comp hlin_s).pow 2
 let W0:Set E:={tz | 0<hA tz}
 have hW0o:IsOpen W0:=isOpen_lt continuous_const hrsq_s.continuous
 have z1:ContDiffOn ℝ (⊤:ℕ∞) rX W0 :=
   fun _ htz=>(hrsq_s.contDiffAt.sqrt (ne_of_gt htz)).contDiffWithinAt
 have z3:ContDiffOn ℝ (⊤:ℕ∞) aX W0 :=
   contDiffOn_pi.mpr fun r =>
     (z1.inv fun _ htz=>(sqrt_pos.mpr htz).ne').mul ((contDiff_apply ℝ ℝ r).comp hlin_s).contDiffOn
 let W:Set E:=W0∩aX ⁻¹' U;have hWo:IsOpen W:=z3.continuousOn.isOpen_inter_preimage hW0o hUo
 let Φ : E→ℂ:=fun tz=>rf (p+q-2) ν (rX tz)*F (aX tz)
 have hrp_s:ContDiffOn ℝ (⊤:ℕ∞) (fun tz=>rf (p+q-2) ν (rX tz)) W:=by
   have hrW:ContDiffOn ℝ (⊤:ℕ∞) rX W:=z1.mono Set.inter_subset_left
   have hrne:∀ tz∈W,rX tz≠0:=fun _ htz=>(sqrt_pos.mpr htz.1).ne'
   exact(ofRealCLM.contDiff.comp_contDiffOn
     (fun tz htz=>(hrW tz htz).rpow_const_of_ne (hrne tz htz))).mul
     (Complex.contDiff_exp.comp_contDiffOn
       ((contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn (hrW.log hrne))).neg))
 have hΦs:ContDiffOn ℝ (⊤:ℕ∞) Φ W :=
   hrp_s.mul (hFs.comp (z3.mono Set.inter_subset_left) fun _ htz=>htz.2)
 have hT:∀(t:ℝ) (x:Sph p×Sph q),
     hI (t,co x)=(ex X hX t)⁻¹.1.1.mulVec (co x):=fun t x=>by
   ext r
   have hmat:(ex X hX t)⁻¹.1.1=NormedSpace.exp ((-t)•X):=by
     rw[en0,ei]
   change ∑ s,NormedSpace.exp ((-t)•X) r s*co x s=_;rw[←hmat];rfl
 have hE:∀(t:ℝ) (x:Sph p×Sph q),(t,co x)∈W:=fun t x=>by
   have hW:hA (t,co x)=rd (ex X hX t) x:=by
     dsimp only[hA,rd];simp_rw[hT]
   have ha:aX (t,co x)=co (act hp (ex X hX t) x):=by
     have h1:=hW;have h2:=hT t x
     ext s;cases s
     · change(sqrt (hA (t,co x)))⁻¹ * hI (t,co x) (Sum.inl _)=_
       rw[h1,h2];rfl
     · change(sqrt (hA (t,co x)))⁻¹ * hI (t,co x) (Sum.inr _)=_
       rw[h1,h2];rfl
   exact⟨by change 0<hA _;rw[hW];exact rt hp _ x,
     by rw[Set.mem_preimage,ha];exact hUmem _⟩
 have hΦ_eq:∀(t:ℝ) (x:Sph p×Sph q),
     Φ (t,co x)=ph hp ν (ex X hX t) f x:=fun t x=>by
   have hW:hA (t,co x)=rd (ex X hX t) x:=by
     dsimp only[hA,rd];simp_rw[hT]
   have ha:aX (t,co x)=co (act hp (ex X hX t) x):=by
     have h1:=hW;have h2:=hT t x
     ext s;cases s
     · change(sqrt (hA (t,co x)))⁻¹ * hI (t,co x) (Sum.inl _)=_
       rw[h1,h2];rfl
     · change(sqrt (hA (t,co x)))⁻¹ * hI (t,co x) (Sum.inr _)=_
       rw[h1,h2];rfl
   simp only[Φ,rX,hW,ha,←hfeq (act hp (ex X hX t) x),ph,coe_mk,rad]
 let e1:E:=(1,0)
 let Φ₁:E→ℂ:=fun tz=>fderiv ℝ Φ tz e1
 let Φ₂:E→ℂ:=fun tz=>fderiv ℝ Φ₁ tz e1
 have hΦ₁s:ContDiffOn ℝ (⊤:ℕ∞) Φ₁ W :=
   (hΦs.fderiv_of_isOpen hWo (by simp)).clm_apply contDiffOn_const
 have hΦ₂s:ContDiffOn ℝ (⊤:ℕ∞) Φ₂ W :=
   (hΦ₁s.fderiv_of_isOpen hWo (by simp)).clm_apply contDiffOn_const
 have hΦ_td:∀ tz∈W,HasDerivAt (fun t:ℝ => Φ (t,tz.2)) (Φ₁ tz) tz.1:=fun tz htz=>by
   have hf1:HasFDerivAt Φ (fderiv ℝ Φ tz) tz :=
     ((hΦs.differentiableOn (by simp) tz htz).differentiableAt (hWo.mem_nhds htz)).hasFDerivAt
   exact hf1.comp_hasDerivAt tz.1 ((hasDerivAt_id tz.1).prodMk (hasDerivAt_const tz.1 tz.2))
 have hΦ₁_td:∀ tz∈W,HasDerivAt (fun t:ℝ => Φ₁ (t,tz.2)) (Φ₂ tz) tz.1:=fun tz htz=>by
   have hf1:HasFDerivAt Φ₁ (fderiv ℝ Φ₁ tz) tz :=
     ((hΦ₁s.differentiableOn (by simp) tz htz).differentiableAt (hWo.mem_nhds htz)).hasFDerivAt
   exact hf1.comp_hasDerivAt tz.1 ((hasDerivAt_id tz.1).prodMk (hasDerivAt_const tz.1 tz.2))
 have z2:∀(t:ℝ) (z:Fin p⊕Fin q→ℝ),(t,z)∈W→(t,-z)∈W:=by
   intro t z ⟨hz1,hz2⟩
   have hln:hI (t,-z) = -hI (t,z):=by
     ext r;simp only[hI,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
   have hV:hA (t,-z)=hA (t,z):=by simp[hA,hln]
   have han:aX (t,-z) = -aX (t,z):=by ext r;simp[aX,rX,hV,hln,mul_neg]
   exact⟨by change 0<hA _;rwa[hV],
     by rw[Set.mem_preimage,han];exact hUsym _ hz2⟩
 have hΦev:∀(t:ℝ) (z:Fin p⊕Fin q→ℝ),(t,z)∈W → Φ (t,-z) = Φ (t,z):=by
   intro t z ⟨_,hz2⟩
   have hln:hI (t,-z) = -hI (t,z):=by
     ext r;simp only[hI,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
   have hV:hA (t,-z)=hA (t,z):=by simp[hA,hln]
   have han:aX (t,-z) = -aX (t,z):=by ext r;simp[aX,rX,hV,hln,mul_neg]
   simp only[Φ,rX,hV,han,hFev _ hz2]
 let V:Set (Fin p⊕Fin q→ℝ):={z | ((0:ℝ),z)∈W}
 have hVo:IsOpen V:=hWo.preimage (continuous_const.prodMk continuous_id)
 let F1:(Fin p⊕Fin q→ℝ)→ℂ:=fun z => Φ₁ (0,z)
 have hF₁s:ContDiffOn ℝ (⊤:ℕ∞) F1 V :=
   hΦ₁s.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz=>hz
 have hF₁ev:∀ z∈V,F1 (-z)=F1 z:=fun z hz=>by
   have hd1:HasDerivAt (fun t:ℝ => Φ (t,-z)) (F1 (-z)) 0:=hΦ_td (0,-z) (z2 0 z hz)
   have hd2:HasDerivAt (fun t:ℝ => Φ (t,z)) (F1 z) 0:=hΦ_td (0,z) hz
   have z4:IsOpen {t:ℝ | (t,z)∈W} :=hWo.preimage (continuous_id.prodMk continuous_const)
   have hev:(fun t:ℝ => Φ (t,-z)) =ᶠ[nhds 0](fun t:ℝ => Φ (t,z)):=by
     filter_upwards [z4.mem_nhds hz] with t ht using hΦev t z ht
   exact(hd1.congr_of_eventuallyEq hev.symm).unique hd2
 let f1:C(Sph p×Sph q,ℂ):=⟨fun x=>F1 (co x),
   hF₁s.continuousOn.comp_continuous (cg p q) fun x=>hE 0 x⟩
 have hf₁:Is p q f1 :=⟨V,F1,hVo,fun x=>hE 0 x,fun z hz=>z2 0 z hz,hF₁ev,hF₁s,fun _=>rfl⟩
 have z6:∀ x,HasDerivAt (fun t:ℝ=>ph hp ν (ex X hX t) f x) (f1 x) 0 :=
   fun x=>(hΦ_td (0,co x) (hE 0 x)).congr_of_eventuallyEq
     (Eventually.of_forall fun t=>(hΦ_eq t x).symm)
 refine⟨f1,hf₁,z6,fun γ hγ => ?_⟩
 simp_rw[i3 hX hγ]
 have hΦ₂_cont:Continuous (fun tx:ℝ×(Sph p×Sph q) => Φ₂ (tx.1,co tx.2)) :=
   hΦ₂s.continuousOn.comp_continuous (continuous_fst.prodMk ((cg p q).comp continuous_snd))
     fun tx=>hE tx.1 tx.2
 obtain⟨M,hM⟩:=((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod
   isCompact_univ).exists_bound_of_continuousOn hΦ₂_cont.continuousOn
 let M':ℝ:=max M 0;have z5:0≤M':=le_max_right _ _
 have hM':∀ t∈Icc (-1:ℝ) 1,∀ x:Sph p×Sph q,‖Φ₂ (t,co x)‖≤M' :=
   fun t ht x=>(hM (t,x) ⟨ht,trivial⟩).trans (le_max_left _ _)
 rw[hasDerivAt_iff_tendsto_slope_zero,Metric.tendsto_nhds];intro ε hε
 refine eventually_nhdsWithin_iff.mpr<|eventually_nhds_iff.mpr
   ⟨min 1 (ε / (M'+1)),lt_min one_pos (by positivity),fun {t} ht hne => ?_⟩
 have ht_ne:t≠0:=hne;simp only[dist_eq,sub_zero] at ht
 have ht1 : |t| ≤ 1:=(lt_of_lt_of_le ht (min_le_left _ _)).le
 have htd : |t| < ε / (M'+1):=lt_of_lt_of_le ht (min_le_right _ _)
 have hsup:‖t⁻¹ • (ph hp ν (ex X hX t) f-f)-f1‖≤M' * |t| :=
   (ContinuousMap.norm_le _ (mul_nonneg z5 (abs_nonneg t))).mpr fun x=>by
     have hΦ₁_lip:∀ s∈Set.uIcc 0 t,
         ‖Φ₁ (s,co x) - Φ₁ (0,co x)‖≤M' * |t| := fun s hs=>by
       have hsa : |s| ≤ |t| := by
         rcases le_total 0 t with h0 | h0
         · rw[uIcc_of_le h0] at hs
           rw[abs_of_nonneg hs.1,abs_of_nonneg h0];exact hs.2
         · rw[uIcc_of_ge h0] at hs
           rw[abs_of_nonpos hs.2,abs_of_nonpos h0];linarith[hs.1]
       have hstep:‖Φ₁ (s,co x) - Φ₁ (0,co x)‖≤M' * |s| := by
         rcases le_total 0 s with h0 | h0
         · simpa[abs_of_nonneg h0] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f:=fun τ => Φ₁ (τ,co x)) (f':=fun τ => Φ₂ (τ,co x))
            (s:=Icc 0 s)
            (fun τ _=>(hΦ₁_td (τ,co x) (hE τ x)).hasDerivWithinAt)
            (fun τ hτ => hM' τ ⟨by linarith[hτ.1],
             hτ.2.trans ((le_abs_self s).trans (hsa.trans ht1))⟩ x)
            (convex_Icc 0 s) (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0)
         · have:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f:=fun τ => Φ₁ (τ,co x)) (f':=fun τ => Φ₂ (τ,co x))
            (s:=Icc s 0)
            (fun τ _=>(hΦ₁_td (τ,co x) (hE τ x)).hasDerivWithinAt)
            (fun τ hτ => hM' τ ⟨by
             have hle : -1≤s:=(abs_le.mp (hsa.trans ht1)).1;linarith[hτ.1],
             by linarith[hτ.2]⟩ x)
            (convex_Icc s 0) (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0)
           rw[norm_sub_rev] at this;simpa[abs_of_nonpos h0] using this
       exact hstep.trans (mul_le_mul_of_nonneg_left hsa z5)
     have hZ:∀ τ : ℝ,HasDerivAt (fun u => Φ (u,co x)-u • Φ₁ (0,co x))
         (Φ₁ (τ,co x) - Φ₁ (0,co x)) τ := fun τ =>
       ((hΦ_td (τ,co x) (hE τ x)).sub
         ((hasDerivAt_id τ).smul_const (Φ₁ (0,co x)))).congr_deriv (by rw[one_smul])
     have hΦ_rem:‖Φ (t,co x)-t • Φ₁ (0,co x) - Φ (0,co x)‖ ≤
         (M' * |t|) * |t| := by
       rcases le_total 0 t with h0 | h0
       · simpa[abs_of_nonneg h0] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
           (s:=Icc 0 t) (fun τ _=>(hZ τ).hasDerivWithinAt)
           (fun τ hτ => hΦ₁_lip τ (by rwa[uIcc_of_le h0]))
           (convex_Icc 0 t) (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0)
       · have hbd:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
           (s:=Icc t 0) (fun τ _=>(hZ τ).hasDerivWithinAt)
           (fun τ hτ => hΦ₁_lip τ (by rwa[uIcc_of_ge h0]))
           (convex_Icc t 0) (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0)
         rw[norm_sub_rev] at hbd;simpa[abs_of_nonpos h0] using hbd
     have hΦ0 : Φ (0,co x)=f x:=by rw[hΦ_eq,eb,pic]
     have hta:0 < |t| := abs_pos.mpr ht_ne
     change ‖(t:ℝ)⁻¹ • (ph hp ν (ex X hX t) f x-f x) - Φ₁ (0,co x)‖≤_
     rw[←hΦ_eq,←hΦ0,show(t:ℝ)⁻¹ • (Φ (t,co x) - Φ (0,co x)) -Φ₁ (0,co x) =
         (t:ℝ)⁻¹ • (Φ (t,co x)-t • Φ₁ (0,co x) - Φ (0,co x)) by
       simp only[smul_sub,inv_smul_smul₀ ht_ne];abel,
       norm_smul,norm_eq_abs,abs_inv]
     calc |t|⁻¹ * ‖Φ (t,co x)-t • Φ₁ (0,co x) - Φ (0,co x)‖
         ≤ |t|⁻¹ * ((M' * |t|) * |t|):=mul_le_mul_of_nonneg_left hΦ_rem (inv_nonneg.mpr hta.le)
       _ = M' * |t| := by field_simp [hta.ne']
 rw[dist_eq_norm,zero_add,p1,eb hX,map_one]
 change ‖t⁻¹ • (tb hp hq (ph hp ν (ex X hX t) f) (pe0 hp ν _ (ie hf)) -tb hp hq f (ie hf)) -
   tb hp hq f1 (ie hf₁)‖ < ε
 have z0:‖t⁻¹ • (tb hp hq (ph hp ν (ex X hX t) f) (pe0 hp ν _ (ie hf)) -tb hp hq f (ie hf)) -
     tb hp hq f1 (ie hf₁)‖ =
     ‖ta hp hq (t⁻¹ • (ph hp ν (ex X hX t) f-f)-f1)‖:=by
   change ‖t⁻¹ • (ta hp hq (ph hp ν (ex X hX t) f)-ta hp hq f) -ta hp hq f1‖=_
   rw[←tj,show(t⁻¹ : ℝ)•ta hp hq (ph hp ν (ex X hX t) f-f) =
       ((t⁻¹ : ℝ):ℂ)•ta hp hq (ph hp ν (ex X hX t) f-f) from rfl,
     ← ts,
     show((t⁻¹ : ℝ):ℂ)•(ph hp ν (ex X hX t) f-f) =(t⁻¹ : ℝ)•(ph hp ν (ex X hX t) f-f) from rfl,
     ← tj]
 rw[z0]
 refine lt_of_le_of_lt ((nt hp hq _).trans hsup) ?_
 calc M' * |t| ≤ (M'+1) * |t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
   _ < (M'+1)*(ε / (M'+1)):=mul_lt_mul_of_pos_left htd (by positivity)
   _ = ε := mul_div_cancel₀ ε (by positivity)
private lemma io {p q:ℕ}(hp:1≤p)(hq:1≤q) (hpq:3≤p+q) (ν : ℝ) {f:C(Sph p×Sph q,ℂ)}(hf:Is p q f) :
  ISV p q (pb hp hq hpq ν) (tb hp hq f (ie hf)):=by
 have hA:∀ D:List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ),(∀ X∈D,X∈sopq p q) →
    ∃(g:C(Sph p×Sph q,ℂ)) (hg:Is p q g),HDW p q (pb hp hq hpq ν) D (tb hp hq f (ie hf))
     (tb hp hq g (ie hg)):=by
  intro D;induction D with
  | nil=>exact fun _=>⟨f,hf,HasDerivedWord.nil _⟩
  | cons X D ih =>
    intro hD
    obtain⟨g,hg,hgw⟩:=ih (fun Y hY=>hD Y (List.mem_cons_of_mem X hY))
    obtain⟨g₁,hg₁,_,hgd⟩ :=ii hp hq hpq ν (hD X List.mem_cons_self) hg
    exact⟨g₁,hg₁,HasDerivedWord.cons X D _ _ _ hgw hgd⟩
 intro D hD;obtain⟨g,hg,hgw⟩:=hA D hD;exact⟨tb hp hq g (ie hg),hgw⟩
private lemma hso {p q:ℕ}(hp:1≤p)(hq:1≤q)
  (hpq:3≤p+q) (ν : ℝ) {X:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ}
  (hX:X∈sopq p q) {f g:C(Sph p×Sph q,ℂ)}
  (hf:Is p q f) (hg:∀ x,g (pg x)=g x)
  (hd:∀ x,HasDerivAt (fun t:ℝ=>ph hp ν (ex X hX t) f x) (g x) 0) :
  HDW p q (pb hp hq hpq ν) [X]
   (tb hp hq f (ie hf)) (tb hp hq g hg):=by
 obtain⟨f1,hf₁,hpt,hstep⟩:=ii hp hq hpq ν hX hf
 have hgeq:g=f1:=by ext x;exact(hd x).unique (hpt x)
 have hA:tb hp hq g hg=tb hp hq f1 (ie hf₁) :=Subtype.ext (congrArg (ta hp hq) hgeq);rw[hA]
 exact HasDerivedWord.cons X [] _ _ _ (HasDerivedWord.nil _) hstep
private def pr {p q:ℕ} (P:MvP (Fin p) ℂ) (Q:MvP (Fin q) ℂ):C(Sph p×Sph q,ℂ) :=
 ⟨fun x=>ea P x.1*ea Q x.2,((ce P).comp continuous_fst).mul ((ce Q).comp continuous_snd)⟩
private lemma pe {p q a b:ℕ}{P:MvP (Fin p) ℂ}
  {Q:MvP (Fin q) ℂ}(hP:P.IsHomogeneous a) (hQ:Q.IsHomogeneous b)
  (heven:2∣a+b) (x:Sph p×Sph q) :
  pr P Q (pg x)=pr P Q x:=by
 rcases heven with ⟨k,hk⟩
 change ea P (sd x.1)*ea Q (sd x.2)=ea P x.1*ea Q x.2
 rw[eh hP,eh hQ,show(-1:ℂ)^a*ea P x.1*((-1:ℂ)^b*ea Q x.2) =
   (-1:ℂ)^(a+b)*(ea P x.1*ea Q x.2) by rw[pow_add];ring,
  hk,pow_mul,show(-1:ℂ)^2=1 by norm_num,one_pow,one_mul]
private lemma ic {p q a b:ℕ}{P:MvP (Fin p) ℂ}
  {Q:MvP (Fin q) ℂ}(hP:P.IsHomogeneous a) (hQ:Q.IsHomogeneous b)
  (heven:2∣a+b) :
  Is p q (pr P Q):=by
 let F:(Fin p⊕Fin q→ℝ)→ℂ:=fun z =>
  eval (fun i:Fin p=>(z (Sum.inl i):ℂ)) P *eval (fun j:Fin q=>(z (Sum.inr j):ℂ)) Q
 have hA:∀{n:ℕ}(R:MvP (Fin n) ℂ) (ι : Fin n→Fin p⊕Fin q),
    ContDiff ℝ (⊤:ℕ∞) (fun z:Fin p⊕Fin q→ℝ =>
     eval (fun k=>(z (ι k):ℂ)) R):=by
  intro n R ι
  induction R using MvPolynomial.induction_on with
  | C c=>simp only[eval_C];exact contDiff_const
  | add R1 R2 h₁ h₂=>simp only[map_add];exact ContDiff.add h₁ h₂
  | mul_X R1 k h₁ =>
    simp only[map_mul,eval_X]
    exact ContDiff.mul h₁ (ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (ι k)))
 have hFs:ContDiff ℝ (⊤:ℕ∞) F:=(hA P Sum.inl).mul (hA Q Sum.inr)
 have hFev:∀ z,F (-z)=F z:=fun z=>by
  rcases heven with ⟨k,hk⟩
  have h1':eval (fun i=>((-z) (Sum.inl i):ℂ)) P =
     (-1:ℂ)^a*eval (fun i=>(z (Sum.inl i):ℂ)) P:=by
    have h:=ec hP (-1:ℂ) (fun i=>(z (Sum.inl i):ℂ))
    exact(congrArg (fun f=>eval f P) (funext fun _=>by simp)).trans h
  have h2':eval (fun j=>((-z) (Sum.inr j):ℂ)) Q =
     (-1:ℂ)^b*eval (fun j=>(z (Sum.inr j):ℂ)) Q:=by
    have h:=ec hQ (-1:ℂ) (fun j=>(z (Sum.inr j):ℂ))
    exact(congrArg (fun f=>eval f Q) (funext fun _=>by simp)).trans h
  dsimp only[F];rw[h1',h2',
    show(-1:ℂ)^a*eval (fun i=>(z (Sum.inl i):ℂ)) P *
      ((-1:ℂ)^b*eval (fun j=>(z (Sum.inr j):ℂ)) Q) =
     (-1:ℂ)^(a+b)*(eval (fun i=>(z (Sum.inl i):ℂ)) P *
      eval (fun j=>(z (Sum.inr j):ℂ)) Q) by rw[pow_add];ring,
    hk,pow_mul,show(-1:ℂ)^2=1 by norm_num,one_pow,one_mul]
 exact⟨univ,F,isOpen_univ,fun _=>trivial,fun _ _=>trivial,
  fun z _=>hFev z,hFs.contDiffOn,fun _=>rfl⟩
private lemma hs6 {p q:ℕ} {H:Type}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
  (π : URep (SOpq p q) H)
  {X:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ}(hX:X∈sopq p q)
  {v v' w w':H}
  (hv:HDW p q π [X] v v') (hw:HDW p q π [X] w w') :
  inner ℂ v' w = -inner ℂ v w':=by
 have hA:∀{a a':H},HDW p q π [X] a a' →
    HasDerivAt (fun t:ℝ => π.toHom (ex X hX t) a) a' 0:=by
  intro a a' h
  cases h with
  | cons _ _ _ _ _ hnil hd =>
    cases hnil
    exact hd (ex X hX) (ei hX)
 have hprod:HasDerivAt (fun t:ℝ =>inner ℂ (π.toHom (ex X hX t) v) (π.toHom (ex X hX t) w))
    (inner ℂ v' w+inner ℂ v w') 0 :=
  ((hA hv).inner ℂ (hA hw)).congr_deriv (by rw[eb hX,map_one];exact add_comm _ _)
 have hconst:(fun t:ℝ =>inner ℂ (π.toHom (ex X hX t) v) (π.toHom (ex X hX t) w)) =
    fun _=>inner ℂ v w :=
  funext fun t=>(π.toHom (ex X hX t)).inner_map_map v w
 rw[hconst] at hprod;exact eq_neg_of_add_eq_zero_left (hprod.unique (hasDerivAt_const 0 _))
private lemma hu5 {p q:ℕ} {H:Type}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
   (π : URep (SOpq p q) H) :
   ∀{D:List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ)},(∀ X∈D,X∈sopq p q)→∀{v w1 w2:H},
    HDW p q π D v w1→HDW p q π D v w2→w1=w2
 | [],_hD,_,_,_,.nil _,.nil _=>rfl
 | X :: D,hD,_,_,_,.cons _ _ _ u₁ _ h₁ hd₁,.cons _ _ _ u₂ _ h₂ hd₂=>by
   have hu:u₁=u₂ :=hu5 π (fun Y hY=>hD Y (List.mem_cons_of_mem X hY)) h₁ h₂
   subst hu;have hX:X∈sopq p q:=hD X List.mem_cons_self
   exact(hd₁ (ex X hX) (ei hX)).unique (hd₂ (ex X hX) (ei hX))
private lemma hmi {p q:ℕ} {H:Type}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
  (π : URep (SOpq p q) H)
  {W:Submodule ℂ H}(hWc:IsClosed (W:Set H))
  (hWinv:∀ g:SOpq p q,∀ w∈W,π.toHom g w∈W)
  {X:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ}(hX:X∈sopq p q)
  {v v':H}(hv:v∈W) (hd:HDW p q π [X] v v'):v'∈W:=by
 have hda:HasDerivAt (fun t:ℝ => π.toHom (ex X hX t) v) v' 0:=by
  cases hd with
  | cons _ _ _ _ _ hnil h=>cases hnil;exact h (ex X hX) (ei hX)
 have hE:=hasDerivAt_iff_tendsto_slope_zero.mp hda
 have hA:Tendsto (fun n:ℕ=>((n+1:ℕ):ℝ)⁻¹)
    atTop (nhdsWithin 0 {(0:ℝ)}ᶜ) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_inv_atTop_zero.comp
     (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
    (Eventually.of_forall fun _=>inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
 refine hWc.mem_of_tendsto (hE.comp hA) (Eventually.of_forall fun n => ?_)
 dsimp only[Function.comp_apply];rw[zero_add,inv_inv,eb hX,map_one]
 change(((n+1:ℕ):ℝ):ℂ) •(π.toHom (ex X hX ((n+1:ℕ):ℝ)⁻¹) v-v)∈(W:Set H)
 exact W.smul_mem (((n+1:ℕ):ℝ):ℂ) (W.sub_mem (hWinv _ v hv) hv)
private lemma ai {n a:ℕ}(i j:Fin n) {P:MvP (Fin n) ℂ}
   (hP:P.IsHomogeneous a):(an i j P).IsHomogeneous a:=by
 rcases a with _ | a0
 · simp[an,pj hP,isHomogeneous_zero]
 · exact Submodule.sub_mem (hSub (Fin n) ℂ (a0+1))
    (by simpa[add_comm 1 a0] using(isHomogeneous_X ℂ i).mul (p4 hP j))
    (by simpa[add_comm 1 a0] using(isHomogeneous_X ℂ j).mul (p4 hP i))
private lemma hr4 {p q a b:ℕ}(hp:1≤p)(hq:1≤q) (hpq:3≤p+q) (ν : ℝ) (i₁ i₂:Fin p)
   {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
   (hP:P.IsHomogeneous a) (hQ:Q.IsHomogeneous b) (heven:2∣a+b) :
   HDW p q (pb hp hq hpq ν) [ro p q i₁ i₂] (tb hp hq (pr P Q) (pe hP hQ heven))
    (tb hp hq (pr (an i₁ i₂ P) Q)
      (pe (ai i₁ i₂ hP) hQ heven)):=by
 refine hso hp hq hpq ν (rm p q i₁ i₂) (ic hP hQ heven) (pe (ai i₁ i₂ hP) hQ heven) fun x => ?_
 by_cases hij:i₁=i₂
 · subst hij
   have h1:∀ t,ex (ro p q i₁ i₁) (rm p q i₁ i₁) t=1:=fun t=>by
    apply Subtype.ext;apply Units.ext
    rw[ei,ere];simp[rg]
   simp_rw[h1,pic]
   exact(hasDerivAt_const (0:ℝ) (pr P Q x)).congr_deriv (by simp[pr,an,ea])
 · have hact_eq:∀ t:ℝ,rad (ex (ro p q i₁ i₂) (rm p q i₁ i₂) t) x=1 ∧
      act hp (ex (ro p q i₁ i₂) (rm p q i₁ i₂) t) x =
        (sa (pu i₁ i₂ t) (pv i₁ i₂ t) x.1,x.2):=fun t=>by
    have hmat:(ex (ro p q i₁ i₂) (rm p q i₁ i₂) t)⁻¹.1.1 =
        rg p q i₁ i₂ (-t):=by rw[en0,ei,ere]
    have hsingle:∀(a b r:Fin p⊕Fin q),(Matrix.single a b (1:ℝ)).mulVec (co x) r =
          if r=a then co x b else 0:=fun a b r=>by
      simp only[mulVec,dotProduct,Matrix.single_apply,ite_mul,one_mul,zero_mul]
      by_cases h:r=a
      · subst h;simp
      · rw[if_neg h];exact sum_eq_zero fun s _=>if_neg fun hs=>h hs.1.symm
    have hmv1:∀ k:Fin p,(rg p q i₁ i₂ (-t)).mulVec (co x) (Sum.inl k) =
          (pu i₁ i₂ t).mulVec x.1.1 k:=fun k=>by
      unfold rg ro;rw[if_neg hij]
      simp only[add_mulVec,Matrix.sub_mulVec,smul_mulVec,one_mulVec,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hsingle,
        Real.cos_neg,Real.sin_neg,ps i₁ i₂ hij,Sum.inl.injEq]
      simp only[co,elim_inl]
      by_cases hk1:k=i₁
      · subst hk1;simp only[ite_true,if_neg hij];ring
      · by_cases hk2:k=i₂
        · subst hk2;simp only[if_neg hk1,ite_true];ring
        · simp only[if_neg hk1,if_neg hk2];ring
    have hmv2:∀ l:Fin q,
        (rg p q i₁ i₂ (-t)).mulVec (co x) (Sum.inr l)=x.2.1 l:=fun l=>by
      unfold rg ro;rw[if_neg hij]
      simp only[add_mulVec,Matrix.sub_mulVec,smul_mulVec,one_mulVec,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,hsingle,reduceCtorEq,ite_false,
        smul_zero,add_zero,sub_zero]
      rfl
    let gL:=ex (ro p q i₁ i₂) (rm p q i₁ i₂) t
    have hr:rad gL x=1:=by
      have hsq:rd gL x=1:=by
        simp only[rd,gL,hmat,hmv1];exact(sa (pu i₁ i₂ t) (pv i₁ i₂ t) x.1).2
      simp[rad,hsq]
    refine⟨hr,Prod.ext (Subtype.ext (funext fun k => ?_)) (Subtype.ext (funext fun l => ?_))⟩
    · change(rad gL x)⁻¹ * (gL⁻¹.1.1.mulVec (co x) (Sum.inl k))=_
      rw[hr,inv_one,one_mul,hmat,hmv1];rfl
    · change(rad gL x)⁻¹ * (gL⁻¹.1.1.mulVec (co x) (Sum.inr l))=_
      rw[hr,inv_one,one_mul,hmat,hmv2]
   have hfn:(fun t:ℝ =>ph hp ν (ex (ro p q i₁ i₂) (rm p q i₁ i₂) t) (pr P Q) x) =
      fun t=>ea P (sa (pu i₁ i₂ t) (pv i₁ i₂ t) x.1) *
        ea Q x.2:=funext fun t=>by
    simp[ph,pr,(hact_eq t).1,(hact_eq t).2,ri]
   rw[hfn];have hd:=(he2 i₁ i₂ hij P x.1 0).mul_const (ea Q x.2)
   have hp0:sa (pu i₁ i₂ 0) (pv i₁ i₂ 0) x.1=x.1:=by
    apply Subtype.ext;ext k
    simp only[sa,ps i₁ i₂ hij,Real.cos_zero,Real.sin_zero]
    by_cases h1:k=i₁
    · subst h1;simp
    · by_cases h2:k=i₂
      · subst h2;simp[h1]
      · simp[h1,h2]
   simpa only[hp0,pr,coe_mk] using hd
private lemma hr5 {p q a b:ℕ}(hp:1≤p)(hq:1≤q) (hpq:3≤p+q) (ν : ℝ) (j1 j2:Fin q)
   {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
   (hP:P.IsHomogeneous a) (hQ:Q.IsHomogeneous b) (heven:2∣a+b) :
   HDW p q (pb hp hq hpq ν) [rc p q j1 j2] (tb hp hq (pr P Q) (pe hP hQ heven))
    (tb hp hq (pr P (an j1 j2 Q))
      (pe hP (ai j1 j2 hQ) heven)):=by
 refine hso hp hq hpq ν (ra p q j1 j2) (ic hP hQ heven) (pe hP (ai j1 j2 hQ) heven) fun x => ?_
 by_cases hjj:j1=j2
 · subst hjj
   have h1:∀ t,ex (rc p q j1 j1) (ra p q j1 j1) t=1:=fun t=>by
    apply Subtype.ext;apply Units.ext
    rw[ei,er0];simp[rh]
   simp_rw[h1,pic]
   exact(hasDerivAt_const (0:ℝ) (pr P Q x)).congr_deriv (by simp[pr,an,ea])
 · have hact_eq:∀ t:ℝ,rad (ex (rc p q j1 j2) (ra p q j1 j2) t) x=1 ∧
      act hp (ex (rc p q j1 j2) (ra p q j1 j2) t) x =
        (x.1,sa (pu j1 j2 t) (pv j1 j2 t) x.2):=fun t=>by
    have hmat:(ex (rc p q j1 j2) (ra p q j1 j2) t)⁻¹.1.1 =
        rh p q j1 j2 (-t):=by rw[en0,ei,er0]
    have hsingle:∀(a b r:Fin p⊕Fin q),(Matrix.single a b (1:ℝ)).mulVec (co x) r =
          if r=a then co x b else 0:=fun a b r=>by
      simp only[mulVec,dotProduct,Matrix.single_apply,ite_mul,one_mul,zero_mul]
      by_cases h:r=a
      · subst h;simp
      · rw[if_neg h];exact sum_eq_zero fun s _=>if_neg fun hs=>h hs.1.symm
    have hmv1:∀ k:Fin p,
        (rh p q j1 j2 (-t)).mulVec (co x) (Sum.inl k)=x.1.1 k:=fun k=>by
      unfold rh rc;rw[if_neg hjj]
      simp only[add_mulVec,Matrix.sub_mulVec,smul_mulVec,one_mulVec,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,hsingle,reduceCtorEq,ite_false,
        smul_zero,add_zero,sub_zero]
      rfl
    have hmv2:∀ l:Fin q,(rh p q j1 j2 (-t)).mulVec (co x) (Sum.inr l) =
          (pu j1 j2 t).mulVec x.2.1 l:=fun l=>by
      unfold rh rc;rw[if_neg hjj]
      simp only[add_mulVec,Matrix.sub_mulVec,smul_mulVec,one_mulVec,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hsingle,
        Real.cos_neg,Real.sin_neg,ps j1 j2 hjj,Sum.inr.injEq]
      simp only[co,elim_inr]
      by_cases hl1:l=j1
      · subst hl1;simp only[ite_true,if_neg hjj];ring
      · by_cases hl2:l=j2
        · subst hl2;simp only[if_neg hl1,ite_true];ring
        · simp only[if_neg hl1,if_neg hl2];ring
    let gR:=ex (rc p q j1 j2) (ra p q j1 j2) t
    have hr:rad gR x=1:=by
      have hsq:rd gR x=1:=by simp only[rd,gR,hmat,hmv1,x.1.2]
      simp[rad,hsq]
    refine⟨hr,Prod.ext (Subtype.ext (funext fun k => ?_)) (Subtype.ext (funext fun l => ?_))⟩
    · change(rad gR x)⁻¹ * (gR⁻¹.1.1.mulVec (co x) (Sum.inl k))=_
      rw[hr,inv_one,one_mul,hmat,hmv1]
    · change(rad gR x)⁻¹ * (gR⁻¹.1.1.mulVec (co x) (Sum.inr l))=_
      rw[hr,inv_one,one_mul,hmat,hmv2];rfl
   have hfn:(fun t:ℝ =>ph hp ν (ex (rc p q j1 j2) (ra p q j1 j2) t) (pr P Q) x) =
      fun t=>ea P x.1 *
        ea Q (sa (pu j1 j2 t) (pv j1 j2 t) x.2) :=
    funext fun t=>by simp[ph,pr,(hact_eq t).1,(hact_eq t).2,ri]
   rw[hfn];have hd:=(he2 j1 j2 hjj Q x.2 0).const_mul (ea P x.1)
   have hq0:sa (pu j1 j2 0) (pv j1 j2 0) x.2=x.2:=by
    apply Subtype.ext;ext l
    simp only[sa,ps j1 j2 hjj,Real.cos_zero,Real.sin_zero]
    by_cases h1:l=j1
    · subst h1;simp
    · by_cases h2:l=j2
      · subst h2;simp[h1]
      · simp[h1,h2]
   simpa only[hq0,pr,coe_mk] using hd
private def bd {p q a b:ℕ}(hp:1≤p)(hq:1≤q)
  (ν : ℝ) (i:Fin p) (j:Fin q) {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
  (hP:P∈Hb p a) (hQ:Q∈Hb q b) (heven:2∣a+b):Ha hp hq :=
 let s:ℂ := -(((p+q-2:ℕ):ℂ)/2)-I*(ν : ℂ);let cp:ℂ:=if a=0 then 0 else((p:ℂ)+2*(a:ℂ)-2)⁻¹
 let cq:ℂ:=if b=0 then 0 else((q:ℂ)+2*(b:ℂ)-2)⁻¹
 let t1:Ha hp hq:=(-s+(a:ℂ)+(b:ℂ)) •tb hp hq (pr (h7 p a i P) (h7 q b j Q))
   (pe (h5 hp hP i).1 (h5 hq hQ j).1 (by rcases heven with ⟨k,hk⟩;exact⟨k+1,by omega⟩))
 let t2:Ha hp hq :=
  if hb:b=0 then 0
  else(cq*(-s+(a:ℂ)-(b:ℂ)-(q:ℂ)+2)) •tb hp hq (pr (h7 p a i P) (pderiv j Q))
    (pe (h5 hp hP i).1 (pm hQ j).1 (by rcases heven with ⟨k,hk⟩;exact⟨k,by omega⟩))
 let t3:Ha hp hq :=
  if ha:a=0 then 0
  else(cp*(-s+(b:ℂ)-(a:ℂ)-(p:ℂ)+2)) •tb hp hq (pr (pderiv i P) (h7 q b j Q))
    (pe (pm hP i).1 (h5 hq hQ j).1 (by rcases heven with ⟨k,hk⟩;exact⟨k,by omega⟩))
 let t4:Ha hp hq :=
  if hab:a=0∨b=0 then 0
  else(cp*cq*(-s-(a:ℂ)-(b:ℂ)-(p:ℂ)-(q:ℂ)+4)) •tb hp hq (pr (pderiv i P) (pderiv j Q))
    (pe (pm hP i).1 (pm hQ j).1 (by rcases heven with ⟨k,hk⟩;exact⟨k-1,by omega⟩))
 t1+t2+t3+t4
private lemma hb4 {p q a b:ℕ}(hp:1≤p)(hq:1≤q) (hpq:3≤p+q) (ν : ℝ) (i:Fin p) (j:Fin q)
  {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
  (hP:P∈Hb p a) (hQ:Q∈Hb q b) (heven:2∣a+b) :
  HDW p q (pb hp hq hpq ν) [bg p q i j] (tb hp hq (pr P Q) (pe hP.1 hQ.1 heven))
    (bd hp hq ν i j hP hQ heven):=by
 let s:ℂ := -(((p+q-2:ℕ):ℂ)/2)-I*(ν : ℂ)
 have hcont:Continuous (fun x=>bc s a b i j P Q x):=by
  dsimp only[bc]
  have hc:∀(R:MvP (Fin p) ℂ) (S:MvP (Fin q) ℂ),
      Continuous (fun x:Sph p×Sph q=>ea R x.1*ea S x.2) :=
    fun R S=>((ce R).comp continuous_fst).mul ((ce S).comp continuous_snd)
  refine(((continuous_const.mul (hc _ _)).add ?_).add ?_).add ?_
  · by_cases hb:b=0 <;> simp only[hb,ite_true,ite_false]
    · exact continuous_const
    · exact continuous_const.mul (hc _ _)
  · by_cases ha:a=0 <;> simp only[ha,ite_true,ite_false]
    · exact continuous_const
    · exact continuous_const.mul (hc _ _)
  · by_cases hab:a=0∨b=0 <;> simp only[hab,ite_true,ite_false]
    · exact continuous_const
    · exact continuous_const.mul (hc _ _)
 let g:C(Sph p×Sph q,ℂ):=⟨fun x=>bc s a b i j P Q x,hcont⟩
 have hpt:∀ x,HasDerivAt (fun t:ℝ =>ph hp ν (ex (bg p q i j) (bm p q i j) t) (pr P Q) x)
    (g x) 0:=fun x=>by
  have hr0:rad (bo i j 0) x=1:=by simp[bo,eb,rj]
  have hw:HasDerivAt (fun t:ℝ=>rf (p+q-2) ν (rad (bo i j t) x))
      (-s*((x.1.1 i:ℂ)*(x.2.1 j:ℂ))) 0 :=
    (hr6 (p+q-2) ν (hr3 i j x) hr0).congr_deriv (by dsimp only[s];push_cast;ring)
  exact hbh hp hq hP hQ i j x (by change rf (p+q-2) ν (rad (bo i j 0) x)=1;rw[hr0,ri]) hw
 have hgev:∀ x,g (pg x)=g x:=fun x=>by
  obtain⟨f1,hf₁,hpt1,_⟩:=ii hp hq hpq ν (bm p q i j) (ic hP.1 hQ.1 heven)
  rw[(hpt (pg x)).unique (hpt1 (pg x)),(hpt x).unique (hpt1 x),ie hf₁]
 have heq:tb hp hq g hgev=bd hp hq ν i j hP hQ heven:=by
  apply Subtype.ext
  change ta hp hq g=(bd hp hq ν i j hP hQ heven).1;dsimp only[bd]
  by_cases ha:a=0 <;> by_cases hb:b=0
  · simp only[ha,hb,dite_true,true_or,add_zero]
    change ta hp hq g=_•ta hp hq _;rw[←ts];congr 1;ext x;simp[g,bc,ha,hb,s,pr]
  · simp only[ha,hb,dite_true,dite_false,true_or,add_zero]
    change ta hp hq g=_•ta hp hq _+_•ta hp hq _;rw[←ts,←ts,←tc]
    congr 1;ext x;simp[g,bc,ha,hb,s,pr]
  · simp only[ha,hb,dite_true,dite_false,or_true,add_zero]
    change ta hp hq g=_•ta hp hq _+_•ta hp hq _;rw[←ts,←ts,←tc]
    congr 1;ext x;simp[g,bc,ha,hb,s,pr]
  · simp only[ha,hb,dite_false]
    change ta hp hq g =_•ta hp hq _+_•ta hp hq _+_•ta hp hq _+_•ta hp hq _;simp only[←ts,←tc]
    congr 1;ext x;simp[g,bc,ha,hb,s,pr]
 rw[←heq];exact hso hp hq hpq ν (bm p q i j) (ic hP.1 hQ.1 heven) hgev hpt
private lemma iv {p q:ℕ}(hp:1≤p)(hq:1≤q)(c:ℂ)(x y:Ha hp hq) :
  inner ℂ (c•x) y=(starRingEnd ℂ) c*inner ℂ x y :=
 @inner_smul_left ℂ (Ha hp hq) _ _ _ x y c
private lemma iq {p q:ℕ}(hp:1≤p)(hq:1≤q)(c:ℂ)(x y:Ha hp hq) : inner ℂ x (c•y)=c*inner ℂ x y :=
 @inner_smul_right ℂ (Ha hp hq) _ _ _ x y c
private lemma is0 {p q:ℕ}(hp:1≤p)(hq:1≤q)(c:ℝ)(x y:Ha hp hq) : inner ℂ x (c•y)=(c:ℂ)*inner ℂ x y :=
 @inner_smul_real_right ℂ (Ha hp hq) _ _ _ x y c
private lemma isr {p q:ℕ}(hp:1≤p)(hq:1≤q)(x:Ha hp hq) : (inner ℂ x x).re=‖x‖^2 :=
 @inner_self_eq_norm_sq ℂ (Ha hp hq) _ _ _ x
private lemma is1 {p q:ℕ}(hp:1≤p)(hq:1≤q)(x:Ha hp hq) : inner ℂ x x=((‖x‖^2:ℝ):ℂ):=by
 rw[@inner_self_eq_norm_sq_to_K ℂ (Ha hp hq) _ _ _ x];simp
private lemma i5 {p q:ℕ}(hp:1≤p)(hq:1≤q)(x:Ha hp hq) : inner ℂ 0 x=0:=inner_zero_left x
private lemma i6 {p q:ℕ}(hp:1≤p)(hq:1≤q)(x:Ha hp hq) : inner ℂ x 0=0:=inner_zero_right x
private lemma te {p q:ℕ}(hp:1≤p)(hq:1≤q):ta hp hq 0=0:=by
 have h:=ts hp hq 0 (0:C(Sph p×Sph q,ℂ));rwa[zero_smul,zero_smul] at h
private lemma tn {p q:ℕ}(hp:1≤p)(hq:1≤q)
  {f g:C(Sph p×Sph q,ℂ)}(hf:∀ x,f (pg x)=f x) (hg:∀ x,g (pg x)=g x)
  (h:∀ x,f x=g x):tb hp hq f hf=tb hp hq g hg :=
 Subtype.ext (congrArg (ta hp hq) (ContinuousMap.ext h))
private lemma el {n:ℕ} {ι : Type}(s:Finset ι) (g : ι → MvP (Fin n) ℂ) (u:Sph n) :
  ea (∑ i∈s,g i) u=∑ i∈s,ea (g i) u :=
 map_sum (eval₂Hom (algebraMap ℂ ℂ) fun i=>(u.1 i:ℂ)) g s
private structure Hd {n:ℕ}(hn:1≤n) (a:ℕ) where
 d:ℕ
 vec:Fin d→MvP (Fin n) ℂ
 mem:∀ α,vec α ∈ Hb n a
 orthonorm:∀ α β,∫ u,ea (vec β) u*star (ea (vec α) u)∂(sp hn)=if α = β then 1 else 0
 expand:∀{P},P∈Hb n a →P=∑ α,(∫ u,ea P u*star (ea (vec α) u)∂(sp hn))•vec α
private def ga {n:ℕ}(hn:1≤n)(a:ℕ):Hd hn a :=Classical.choice<|by
 have _:=ib hn
 let hint:∀ P Q:MvP (Fin n) ℂ,
     Integrable (fun u=>ea P u*star (ea Q u)) (sp hn):=fun P Q =>
   ((ce P).mul (continuous_star.comp (ce Q))) |>.integrable_of_hasCompactSupport ((hcsK _))
 let hA:InnerProductSpace.Core ℂ (Hb n a) :=
   { inner:=fun x y=>∫ u,ea y.1 u*star (ea x.1 u)∂(sp hn)
     conj_inner_symm:=fun x y=>by
      change(starRingEnd ℂ) (∫ u,ea x.1 u*star (ea y.1 u)∂(sp hn))=_;rw[←integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun u=>by
       dsimp only;rw[←RCLike.star_def,star_mul',star_star,mul_comm])
     re_inner_nonneg:=fun x=>by
      have hpt:∀ u,ea x.1 u*star (ea x.1 u)=((‖ea x.1 u‖^2:ℝ):ℂ) :=
       fun u=>by rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq]
      change 0≤(∫ u,ea x.1 u*star (ea x.1 u)∂(sp hn)).re;simp_rw[hpt]
      rw[integral_complex_ofReal,ofReal_re]
      exact integral_nonneg fun _=>sq_nonneg _
     definite:=fun x hx=>Subtype.ext<|by
      by_contra hne
      have hpos:=h9 hn x.2.1 hne
      have hpt:∀ u,ea x.1 u*star (ea x.1 u)=((‖ea x.1 u‖^2:ℝ):ℂ) :=
       fun u=>by rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq]
      change ∫ u,ea x.1 u*star (ea x.1 u)∂(sp hn)=0 at hx;simp_rw[hpt] at hx
      rw[integral_complex_ofReal,Complex.ofReal_eq_zero] at hx;linarith
     add_left:=fun x y z=>by
      simp_rw[show ∀ u,ea z.1 u*star (ea (x+y).1 u) =
       ea z.1 u*star (ea x.1 u)+ea z.1 u*star (ea y.1 u) from
       fun u=>by change _*star (ea (x.1+y.1) u)=_;simp[ed,mul_add]]
      exact integral_add (hint z.1 x.1) (hint z.1 y.1)
     smul_left:=fun x y r=>by
      simp_rw[show ∀ u,ea y.1 u*star (ea (r•x).1 u) =
       star r*(ea y.1 u*star (ea x.1 u)) from fun u=>by
       change _*star (ea (r•x.1) u)=_;rw[es,star_mul];ring]
      exact integral_const_mul (star r) _ }
 let nrm:NormedAddCommGroup (Hb n a):=hA.toNormedAddCommGroup
 let ips:@InnerProductSpace ℂ (Hb n a) _ nrm.toSeminormedAddCommGroup :=
   @InnerProductSpace.ofCore ℂ (Hb n a) _ _ _ hA.toCore
 let b:=@stdOrthonormalBasis ℂ _ (Hb n a) nrm ips (instFinDimHarm n a)
 refine⟨⟨Module.finrank ℂ (Hb n a),fun α => (b α).1,fun α => (b α).2,fun α β => ?_,
   fun {P} hP => ?_⟩⟩
 · by_cases h : α = β
   · subst h;rw[if_pos rfl]
     have h1:=@inner_self_eq_norm_sq_to_K ℂ (Hb n a) _ nrm.toSeminormedAddCommGroup ips (b α)
     rw[b.orthonormal.1 α] at h1;exact h1.trans (by simp)
   · rw[if_neg h];exact b.orthonormal.2 h
 · have hE:=b.sum_repr' ⟨P,hP⟩
   have hval:=congrArg Subtype.val hE;rw[AddSubmonoidClass.coe_finsetSum] at hval;exact hval.symm
private def ma {p q a b:ℕ}(hp:1≤p)(hq:1≤q) (heven:2∣a+b) {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
  (hP:P∈Hb p a) (hQ:Q∈Hb q b):Ha hp hq :=
 tb hp hq (pr P Q) (pe hP.1 hQ.1 heven)
private lemma iy {p q a b a' b':ℕ}(hp:1≤p)(hq:1≤q) (h:2∣a+b) (h':2∣a'+b')
  {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
  {P':MvP (Fin p) ℂ}{Q':MvP (Fin q) ℂ}
  (hP:P∈Hb p a) (hQ:Q∈Hb q b) (hP':P'∈Hb p a') (hQ':Q'∈Hb q b') :
  inner ℂ (ma hp hq h hP hQ) (ma hp hq h' hP' hQ') =(∫ u,ea P' u*star (ea P u)∂(sp hp)) *
    (∫ v,ea Q' v*star (ea Q v)∂(sp hq)):=by
 change inner ℂ (ta hp hq (pr P Q)) (ta hp hq (pr P' Q'))=_;rw[inn]
 have hfn:(fun x:Sph p×Sph q =>pr P' Q' x*star (pr P Q x)) =
   fun x=>(ea P' x.1*star (ea P x.1)) *
    (ea Q' x.2*star (ea Q x.2)):=funext fun x=>by
  simp only[pr,coe_mk,star_mul];ring
 rw[hfn]
 exact i2 hp hq _ _ ((ce P').mul (continuous_star.comp (ce P)))
  ((ce Q').mul (continuous_star.comp (ce Q)))
private lemma mt {p q a b:ℕ}(hp:1≤p)(hq:1≤q)(h:2∣a+b) {P1 P2:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
  (hP1:P1∈Hb p a) (hP2:P2∈Hb p a) (hQ:Q∈Hb q b) :
  ma hp hq h ((Hb p a).add_mem hP1 hP2) hQ =
   ma hp hq h hP1 hQ+ma hp hq h hP2 hQ:=by
 apply Subtype.ext
 change ta hp hq (pr (P1+P2) Q) =ta hp hq (pr P1 Q)+ta hp hq (pr P2 Q)
 rw[←tc];refine congrArg (ta hp hq) (ContinuousMap.ext fun x => ?_)
 simp[pr,ed,add_mul]
private lemma mq {p q a b:ℕ}(hp:1≤p)(hq:1≤q)(h:2∣a+b) {P:MvP (Fin p) ℂ}{Q1 Q2:MvP (Fin q) ℂ}
  (hP:P∈Hb p a) (hQ1:Q1∈Hb q b) (hQ2:Q2∈Hb q b) :
  ma hp hq h hP ((Hb q b).add_mem hQ1 hQ2) =
   ma hp hq h hP hQ1+ma hp hq h hP hQ2:=by
 apply Subtype.ext
 change ta hp hq (pr P (Q1+Q2)) =ta hp hq (pr P Q1)+ta hp hq (pr P Q2)
 rw[←tc];refine congrArg (ta hp hq) (ContinuousMap.ext fun x => ?_)
 simp[pr,ed,mul_add]
private lemma ml {p q a b:ℕ}(hp:1≤p)(hq:1≤q)(h:2∣a+b) (c:ℂ) {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
  (hP:P∈Hb p a) (hQ:Q∈Hb q b) :
  ma hp hq h ((Hb p a).smul_mem c hP) hQ=c•ma hp hq h hP hQ:=by
 apply Subtype.ext
 change ta hp hq (pr (c•P) Q)=c•ta hp hq (pr P Q)
 rw[←ts];refine congrArg (ta hp hq) (ContinuousMap.ext fun x => ?_)
 simp[pr,es,mul_assoc]
private lemma mi {p q a b:ℕ}(hp:1≤p)(hq:1≤q)(h:2∣a+b) (c:ℂ) {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
  (hP:P∈Hb p a) (hQ:Q∈Hb q b) :
  ma hp hq h hP ((Hb q b).smul_mem c hQ)=c•ma hp hq h hP hQ:=by
 apply Subtype.ext
 change ta hp hq (pr P (c•Q))=c•ta hp hq (pr P Q)
 rw[←ts];refine congrArg (ta hp hq) (ContinuousMap.ext fun x => ?_)
 simp[pr,es,mul_left_comm]
private lemma me {p q a b:ℕ}(hp:1≤p)(hq:1≤q)(h:2∣a+b) {Q:MvP (Fin q) ℂ}(hQ:Q∈Hb q b) :
  ma hp hq h (Hb p a).zero_mem hQ=0:=by
 simpa using ml hp hq h 0 (Hb p a).zero_mem hQ
private lemma mz {p q a b:ℕ}(hp:1≤p)(hq:1≤q)(h:2∣a+b) {P:MvP (Fin p) ℂ}(hP:P∈Hb p a) :
  ma hp hq h hP (Hb q b).zero_mem=0:=by
 simpa using mi hp hq h 0 hP (Hb q b).zero_mem
private def ba {p q a b:ℕ}(hp:1≤p)(hq:1≤q)(h:2∣a+b)
  (α : Fin (ga hp a).d) (β : Fin (ga hq b).d):Ha hp hq :=
 ma hp hq h ((ga hp a).mem α) ((ga hq b).mem β)
private lemma ibd {p q a b a' b':ℕ}(hp:1≤p)(hq:1≤q) (h:2∣a+b) (h':2∣a'+b') (hne:(a,b)≠(a',b'))
   (α : Fin (ga hp a).d) (β : Fin (ga hq b).d)
   (α':Fin (ga hp a').d) (β':Fin (ga hq b').d) :
   inner ℂ (ba hp hq h α β) (ba hp hq h' α' β')=0:=by
 dsimp only[ba];rw[iy]
 by_cases ha:a=a'
 · have hb:b'≠b:=fun h0=>hne (Prod.ext ha h0.symm)
   rw[ho0 hq hb ((ga hq b').mem β') ((ga hq b).mem β),mul_zero]
 · rw[ho0 hp (Ne.symm ha) ((ga hp a').mem α') ((ga hp a).mem α),zero_mul]
private def Hc {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) : Submodule ℂ (Ha hp hq) :=
 if h:2∣a+b then
  Submodule.span ℂ {F | ∃(P:MvP (Fin p) ℂ) (Q:MvP (Fin q) ℂ)
   (hP:P∈Hb p a) (hQ:Q∈Hb q b),F=ma hp hq h hP hQ}
 else ⊥
private lemma mm {p q a b:ℕ}(hp:1≤p)(hq:1≤q)(h:2∣a+b) {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
  (hP:P∈Hb p a) (hQ:Q∈Hb q b) :
  ma hp hq h hP hQ∈Hc hp hq a b:=by
 rw[Hc,dif_pos h];exact subset_span ⟨P,Q,hP,hQ,rfl⟩
private def pa {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) : Ha hp hq →L[ℂ] Ha hp hq :=
 if h:2∣a+b then
  ∑ α : Fin (ga hp a).d,∑ β : Fin (ga hq b).d,
   (innerSL ℂ (ba hp hq h α β)).smulRight (ba hp hq h α β)
 else 0
private lemma pq {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (h:2∣a+b) (F:Ha hp hq) : pa hp hq a b F =
   ∑ α : Fin (ga hp a).d,∑ β : Fin (ga hq b).d,
    inner ℂ (ba hp hq h α β) F•ba hp hq h α β := by
 simp only[pa,dif_pos h,FunLike.coe_sum,Finset.sum_apply,
  ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
private lemma pt {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (F:Ha hp hq) : pa hp hq a b F∈Hc hp hq a b:=by
 by_cases h:2∣a+b
 · rw[pq hp hq a b h]
   exact Submodule.sum_mem _ fun α _=>Submodule.sum_mem _ fun β _ =>
    Submodule.smul_mem _ _ (mm hp hq h _ _)
 · simp[pa,dif_neg h]
private lemma pf {p q:ℕ}(hp:1≤p)(hq:1≤q){a b:ℕ}
   {G:Ha hp hq}(hG:G∈Hc hp hq a b):pa hp hq a b G=G:=by
 by_cases h:2∣a+b
 · rw[Hc,dif_pos h] at hG
   refine span_induction ?_ (map_zero _)
    (fun u v _ _ hu hv=>by rw[map_add,hu,hv])
    (fun c u _ hu=>by rw[map_smul,hu]) hG
   rintro _ ⟨P,Q,hP,hQ,rfl⟩;let bp:=ga hp a;let bq:=ga hq b;rw[pq hp hq a b h]
   have hE:∀(s:Finset (Fin bp.d)) (c:Fin bp.d→ℂ) (R:MvP (Fin q) ℂ) (hR:R∈Hb q b),
      ma hp hq h (Submodule.sum_mem (Hb p a) fun α _ =>
        (Hb p a).smul_mem (c α) (bp.mem α):∑ α ∈ s,c α • bp.vec α ∈ Hb p a) hR =
      ∑ α ∈ s,c α • ma hp hq h (bp.mem α) hR:=by
    classical
    intro s c R hR
    induction s using Finset.induction_on with
    | empty=>simpa using me hp hq h hR
    | insert α s hα ih =>
      have h1:(∑ α'∈insert α s,c α'•bp.vec α') =
          c α • bp.vec α + ∑ α'∈s,c α'•bp.vec α':=sum_insert hα
      have hm1:c α • bp.vec α ∈ Hb p a:=(Hb p a).smul_mem _ (bp.mem α)
      have hm2:∑ α'∈s,c α'•bp.vec α'∈Hb p a :=
        Submodule.sum_mem _ fun α' _=>(Hb p a).smul_mem _ (bp.mem α')
      have hA:ma hp hq h (Submodule.sum_mem (Hb p a) fun α' _ =>
          (Hb p a).smul_mem (c α') (bp.mem α') : ∑ α'∈insert α s,c α'•bp.vec α'∈Hb p a) hR =
          ma hp hq h ((Hb p a).add_mem hm1 hm2) hR:=by
        congr 1
      calc _=ma hp hq h ((Hb p a).add_mem hm1 hm2) hR:=hA
        _ = c α • ma hp hq h (bp.mem α) hR +
             ∑ α'∈s,c α'•ma hp hq h (bp.mem α') hR:=by
            rw[mt hp hq h hm1 hm2 hR,ml,ih]
        _ = _:=(sum_insert hα).symm
   have hI:∀(α : Fin bp.d) (s:Finset (Fin bq.d)) (c:Fin bq.d→ℂ),
      ma hp hq h (bp.mem α) (Submodule.sum_mem (Hb q b) fun β _ =>
        (Hb q b).smul_mem (c β) (bq.mem β):∑ β ∈ s,c β • bq.vec β ∈ Hb q b) =
      ∑ β ∈ s,c β • ba hp hq h α β := by
    classical
    intro α s c
    induction s using Finset.induction_on with
    | empty=>simpa using mz hp hq h (bp.mem α)
    | insert β s hβ ih =>
      have hm1:c β • bq.vec β ∈ Hb q b:=(Hb q b).smul_mem _ (bq.mem β)
      have hm2:∑ β'∈s,c β'•bq.vec β'∈Hb q b :=
        Submodule.sum_mem _ fun β' _=>(Hb q b).smul_mem _ (bq.mem β')
      have hA:ma hp hq h (bp.mem α) (Submodule.sum_mem (Hb q b) fun β' _ =>
          (Hb q b).smul_mem (c β') (bq.mem β') : ∑ β'∈insert β s,c β'•bq.vec β'∈Hb q b) =
          ma hp hq h (bp.mem α) ((Hb q b).add_mem hm1 hm2):=by
        congr 1;exact sum_insert hβ
      calc _=ma hp hq h (bp.mem α) ((Hb q b).add_mem hm1 hm2):=hA
        _ = c β • ba hp hq h α β + ∑ β'∈s,c β'•ba hp hq h α β':=by
            rw[mq hp hq h (bp.mem α) hm1 hm2,mi,ih];rfl
        _ = _:=(sum_insert hβ).symm
   let cp:Fin bp.d→ℂ:=fun α => ∫ u,ea P u*star (ea (bp.vec α) u)∂(sp hp)
   let cq:Fin bq.d→ℂ:=fun β => ∫ v,ea Q v*star (ea (bq.vec β) v)∂(sp hq)
   have hPeq:P=∑ α,cp α • bp.vec α := bp.expand hP;have hQeq:Q=∑ β,cq β • bq.vec β := bq.expand hQ
   have hexp:ma hp hq h hP hQ =
      ∑ α,∑ β,(cp α * cq β)•ba hp hq h α β := by
    have hmP:∑ α,cp α • bp.vec α ∈ Hb p a :=
      Submodule.sum_mem _ fun α _=>(Hb p a).smul_mem _ (bp.mem α)
    have hmQ:∑ β,cq β • bq.vec β ∈ Hb q b :=
      Submodule.sum_mem _ fun β _=>(Hb q b).smul_mem _ (bq.mem β)
    calc ma hp hq h hP hQ
        = ma hp hq h hmP hmQ:=by congr 1
      _ = ∑ α,cp α • ma hp hq h (bp.mem α) hmQ:=hE Finset.univ cp _ hmQ
      _ = ∑ α,∑ β,(cp α * cq β)•ba hp hq h α β :=
          sum_congr rfl fun α _=>by
            rw[hI α Finset.univ cq,Finset.smul_sum]
            exact sum_congr rfl fun β _=>smul_smul _ _ _
   refine(sum_congr rfl fun α _=>sum_congr rfl fun β _=>?_).trans hexp.symm
   rw[show inner ℂ (ba hp hq h α β) (ma hp hq h hP hQ) =cp α * cq β from iy hp hq h h _ _ hP hQ]
 · rw[Hc,dif_neg h,mem_bot] at hG
   simp[hG]
private lemma ia {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (F1 F2:Ha hp hq) : inner ℂ (pa hp hq a b F1) F2 =
    inner ℂ F1 (pa hp hq a b F2):=by
 by_cases h:2∣a+b
 · rw[pq hp hq a b h,pq hp hq a b h,sum_inner,inner_sum]
   refine sum_congr rfl fun α _=>?_
   rw[sum_inner,inner_sum]
   refine sum_congr rfl fun β _=>?_
   rw[iv hp hq,iq hp hq,inner_conj_symm,mul_comm]
 · simp[pa,dif_neg h]
private lemma p6 {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (F:Ha hp hq) :
  pa hp hq a b (pa hp hq a b F)=pa hp hq a b F :=
 pf hp hq (pt hp hq a b F)
private lemma pn {p q:ℕ}(hp:1≤p)(hq:1≤q){a b a' b':ℕ}(hne:(a,b)≠(a',b')) (F:Ha hp hq) :
   pa hp hq a b (pa hp hq a' b' F)=0:=by
 by_cases h:2∣a+b
 · by_cases h':2∣a'+b'
   · rw[pq hp hq a b h,pq hp hq a' b' h']
     refine sum_eq_zero fun α _=>sum_eq_zero fun β _=>?_
     simp only[inner_sum,iq hp hq,ibd hp hq h h' hne,mul_zero,sum_const_zero,zero_smul]
   · simp[pa,dif_neg h']
 · simp[pa,dif_neg h]
private lemma ho1 {p q:ℕ}(hp:1≤p)(hq:1≤q){a b a' b':ℕ}(hne:(a,b)≠(a',b')) {G G':Ha hp hq}
  (hG:G∈Hc hp hq a b) (hG':G'∈Hc hp hq a' b') :
  inner ℂ G G'=0:=by
 rw[←pf hp hq hG,←pf hp hq hG',ia,pn hp hq hne,i6 hp hq]
private lemma nc {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (F:Ha hp hq) :
  (‖pa hp hq a b F‖^2:ℝ)=(inner ℂ (pa hp hq a b F) F).re:=by
 have h:=congrArg Complex.re (ia hp hq a b (pa hp hq a b F) F);rw[p6,isr hp hq] at h;exact h.symm
private lemma nd {p q:ℕ}(hp:1≤p)(hq:1≤q){a b:ℕ}(h:2∣a+b) (F:Ha hp hq) : ‖pa hp hq a b F‖^2 =
  ∑ α : Fin (ga hp a).d,∑ β : Fin (ga hq b).d,
   ‖inner ℂ (ba hp hq h α β) F‖^2:=by
 rw[nc,pq hp hq a b h,sum_inner,re_sum]
 refine sum_congr rfl fun α _=>?_
 rw[sum_inner,re_sum]
 refine sum_congr rfl fun β _=>?_
 rw[iv hp hq,←RCLike.star_def,RCLike.star_def,conj_mul', ← ofReal_pow,ofReal_re]
private lemma pyt {p q:ℕ}(hp:1≤p)(hq:1≤q) (S:Finset (ℕ×ℕ)) (F:Ha hp hq) :
  ‖F - ∑ ab∈S,pa hp hq ab.1 ab.2 F‖^2 +
    ∑ ab∈S,‖pa hp hq ab.1 ab.2 F‖^2=‖F‖^2:=by
 have horth:inner ℂ
    (F - ∑ ab∈S,pa hp hq ab.1 ab.2 F) (∑ ab∈S,pa hp hq ab.1 ab.2 F)=0:=by
  rw[inner_sum]
  refine sum_eq_zero fun ab hab => ?_
  rw[inner_sub_left,sum_inner,←ia,sum_eq_single ab
    (fun cd _ hne=>by
     rw[←ia,pn hp hq hne.symm,i5 hp hq])
    (fun h=>absurd hab h),←ia,p6,sub_self]
 have hsum_sq:‖∑ ab∈S,pa hp hq ab.1 ab.2 F‖^2 =
    ∑ ab∈S,‖pa hp hq ab.1 ab.2 F‖^2:=by
  clear horth;classical
  induction S using Finset.induction_on with
  | empty=>simp
  | insert ab s hab ih =>
    rw[sum_insert hab,sum_insert hab]
    have ho:inner ℂ (pa hp hq ab.1 ab.2 F)
      (∑ cd∈s,pa hp hq cd.1 cd.2 F)=0:=by
     rw[inner_sum]
     exact sum_eq_zero fun cd hcd =>
      ho1 hp hq (fun h:ab=cd=>hab (h▸hcd)) (pt _ _ _ _ _) (pt _ _ _ _ _)
    have hns:=norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    simp only[sq] at hns ih ⊢;rw[hns,ih]
 have htot:=norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
 rw[sub_add_cancel] at htot;simp only[sq] at htot hsum_sq ⊢;linarith
private lemma b1 {p q:ℕ}(hp:1≤p)(hq:1≤q) (S:Finset (ℕ×ℕ)) (F:Ha hp hq) :
  ∑ ab∈S,‖pa hp hq ab.1 ab.2 F‖^2≤‖F‖^2:=by
 linarith[pyt hp hq S F,sq_nonneg ‖F - ∑ ab∈S,pa hp hq ab.1 ab.2 F‖]
private lemma np {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (F:Ha hp hq) : ‖pa hp hq a b F‖≤‖F‖:=by
 have h:=b1 hp hq {(a,b)} F;rw[sum_singleton] at h
 exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg F) (by simpa[sq] using h)
private lemma s4 {p q:ℕ}(hp:1≤p)(hq:1≤q) (F:Ha hp hq) :
  Summable (fun ab:ℕ×ℕ=>‖pa hp hq ab.1 ab.2 F‖^2) :=
 summable_of_sum_le (fun _=>sq_nonneg _) (fun S=>b1 hp hq S F)
private lemma hp5 {p q:ℕ}(hp:1≤p)(hq:1≤q) (F:Ha hp hq) :
  HasSum (fun ab:ℕ×ℕ=>pa hp hq ab.1 ab.2 F) F:=by
 change Tendsto _ atTop _;rw[tendsto_atTop];intro ε hε;obtain⟨f,hf,hFf⟩:=ew hp hq F (half_pos hε)
 obtain⟨N,H,hHspan,hHodd,hfH⟩:=phe f hf (half_pos hε);let S0:Finset (ℕ×ℕ):=range N×ˢrange N
 have hA:∀ ab:ℕ×ℕ,∀ x,H ab (pg x)=H ab x:=fun⟨a,b⟩=>by
  by_cases h:2∣a+b
  · refine span_induction ?_ (fun _=>rfl)
      (fun g₁ g₂ _ _ h₁ h₂ x=>by simp[h₁ x,h₂ x])
      (fun c g _ hg x=>by simp[hg x]) (hHspan a b)
    rintro g ⟨P,hP,Q,hQ,hg⟩ x
    have hge:g=pr P Q:=by ext y;exact hg y
    rw[hge];exact pe hP.1 hQ.1 h x
  · rw[hHodd a b h];exact fun _=>rfl
 have hE:∀ ab:ℕ×ℕ,tb hp hq (H ab) (hA ab)∈Hc hp hq ab.1 ab.2:=by
  rintro⟨a,b⟩
  by_cases h:2∣a+b
  · have hsub:∀ g∈Submodule.span ℂ {g:C(Sph p×Sph q,ℂ) |
        ∃ P∈Hb p a,∃ Q∈Hb q b,∀ x,g x=ea P x.1*ea Q x.2},
        ∃ hg:∀ x,g (pg x)=g x,tb hp hq g hg∈Hc hp hq a b:=fun g hg=>by
      refine span_induction ?_ ⟨fun _=>rfl,by
         have:tb hp hq 0 (fun _=>rfl)=0:=Subtype.ext (te hp hq)
         rw[this];exact Submodule.zero_mem _⟩
        (fun g₁ g₂ _ _ ⟨h₁,hm₁⟩ ⟨h₂,hm₂⟩=>⟨fun x=>by simp[h₁ x,h₂ x],by
         have:tb hp hq (g₁+g₂) (fun x=>by simp[h₁ x,h₂ x]) =
           tb hp hq g₁ h₁+tb hp hq g₂ h₂ :=
          Subtype.ext (tc hp hq g₁ g₂)
         rw[this];exact Submodule.add_mem _ hm₁ hm₂⟩)
        (fun c g₁ _ ⟨h₁,hm₁⟩=>⟨fun x=>by simp[h₁ x],by
         have:tb hp hq (c•g₁) (fun x=>by simp[h₁ x]) =
           c•tb hp hq g₁ h₁:=Subtype.ext (ts hp hq c g₁)
         rw[this];exact Submodule.smul_mem _ c hm₁⟩) hg
      rintro g0 ⟨P,hP,Q,hQ,hg₀⟩
      have hge:g0=pr P Q:=by ext y;exact hg₀ y
      subst hge;exact⟨pe hP.1 hQ.1 h,mm hp hq h hP hQ⟩
    obtain⟨_,hm⟩:=hsub (H (a,b)) (hHspan a b);exact hm
  · simp only[hHodd a b h]
    have:tb hp hq 0 (fun _=>rfl)=0:=Subtype.ext (te hp hq)
    exact this▸Submodule.zero_mem _
 let G:Ha hp hq:=∑ ab∈S0,tb hp hq (H ab) (hA ab)
 have hFG:‖F-G‖ < ε := by
  have hsum_eq:G=tb hp hq (∑ ab∈S0,H ab) (fun x=>by
      simp only[coe_sum,Finset.sum_apply,hA]):=by
    apply Subtype.ext
    rw[AddSubmonoidClass.coe_finsetSum];change(∑ ab∈S0,ta hp hq (H ab))=ta hp hq (∑ ab∈S0,H ab)
    classical
    induction S0 using Finset.induction_on with
    | empty=>symm;simpa using te hp hq
    | insert ab s hab ih =>
      rw[sum_insert hab,sum_insert hab,tc,←ih]
  have hfG:‖tb hp hq f hf-G‖ ≤ ε / 2:=by
    rw[hsum_eq];change ‖ta hp hq f-ta hp hq (∑ ab∈S0,H ab)‖ ≤ ε / 2;rw[←tj]
    refine(nt hp hq _).trans ((ContinuousMap.norm_le _ (half_pos hε).le).mpr ?_)
    intro x;simpa only[ContinuousMap.sub_apply,coe_sum,Finset.sum_apply] using (hfH x).le
  calc ‖F-G‖=‖(F-tb hp hq f hf)+(tb hp hq f hf-G)‖:=by simp
    _ ≤ ‖F-tb hp hq f hf‖+‖tb hp hq f hf-G‖:=norm_add_le _ _
    _ < ε / 2 + ε / 2:=add_lt_add_of_lt_of_le hFf hfG
    _ = ε := add_halves ε
 refine⟨S0,fun S hS => ?_⟩
 rw[dist_eq_norm,norm_sub_rev]
 have horth:inner ℂ
    (F - ∑ ab∈S,pa hp hq ab.1 ab.2 F) (∑ ab∈S,pa hp hq ab.1 ab.2 F-G)=0:=by
  have hdiff:∑ ab∈S,pa hp hq ab.1 ab.2 F-G =∑ ab∈S,(pa hp hq ab.1 ab.2 F -
        if ab∈S0 then tb hp hq (H ab) (hA ab) else 0):=by
    rw[sum_sub_distrib,Finset.sum_ite_mem,Finset.inter_eq_right.mpr hS]
  rw[hdiff,inner_sum]
  refine sum_eq_zero fun ab hab => ?_
  have hm:pa hp hq ab.1 ab.2 F -
      (if ab∈S0 then tb hp hq (H ab) (hA ab) else 0)∈Hc hp hq ab.1 ab.2:=by
    refine Submodule.sub_mem _ (pt _ _ _ _ _) ?_
    by_cases h0:ab∈S0 <;> simp[h0,hE ab]
  rw[←pf hp hq hm,←ia,map_sub,map_sum,
    sum_eq_single ab (fun cd _ hne=>pn hp hq hne.symm F)
      (fun h=>absurd hab h),p6,sub_self,i5 hp hq]
 have hpy:=norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
 rw[sub_add_sub_cancel] at hpy
 have hle:‖F - ∑ ab∈S,pa hp hq ab.1 ab.2 F‖≤‖F-G‖ :=nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
    (by linarith[hpy,sq_nonneg ‖∑ ab∈S,pa hp hq ab.1 ab.2 F-G‖])
 exact lt_of_le_of_lt hle hFG
private lemma ez {p q:ℕ}(hp:1≤p)(hq:1≤q) {F:Ha hp hq}(h:∀ a b,pa hp hq a b F=0):F=0:=by
 have hs:=hp5 hp hq F;simp_rw[h] at hs;exact hs.unique hasSum_zero
private lemma pci {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  (ν1 ν2:ℝ) {k:SOpq p q}(hk:k∈cb p q) (F:Ha hp hq) :
  (pb hp hq hpq ν1).toHom k F=(pb hp hq hpq ν2).toHom k F:=by
 obtain⟨_,_,_,_,hrad,_⟩:=cw hk
 have hcont:∀(f:C(Sph p×Sph q,ℂ)) (hf:∀ x,f (pg x)=f x),(pb hp hq hpq ν1).toHom k (tb hp hq f hf) =
    (pb hp hq hpq ν2).toHom k (tb hp hq f hf):=fun f hf=>by
  rw[p1,p1]
  exact tn hp hq _ _ fun x=>by simp[ph,hrad x,ri]
 by_contra hne
 let η := ‖(pb hp hq hpq ν1).toHom k F-(pb hp hq hpq ν2).toHom k F‖
 have hη : 0 < η := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
 obtain⟨f,hf,hFf⟩:=ew hp hq F (by positivity:0 < η / 3)
 have h1:‖(pb hp hq hpq ν1).toHom k (F-tb hp hq f hf)‖ < η / 3:=by
  rwa[LinearIsometryEquiv.norm_map]
 have h2:‖(pb hp hq hpq ν2).toHom k (tb hp hq f hf-F)‖ < η / 3:=by
  rw[LinearIsometryEquiv.norm_map,norm_sub_rev];exact hFf
 have heq:(pb hp hq hpq ν1).toHom k F-(pb hp hq hpq ν2).toHom k F =
   (pb hp hq hpq ν1).toHom k (F-tb hp hq f hf) +
    (pb hp hq hpq ν2).toHom k (tb hp hq f hf-F):=by
  simp only[map_sub,hcont f hf];abel
 have htr:=norm_add_le ((pb hp hq hpq ν1).toHom k (F-tb hp hq f hf))
  ((pb hp hq hpq ν2).toHom k (tb hp hq f hf-F))
 rw[←heq] at htr;linarith
private lemma p8 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) {k:SOpq p q}(hk:k∈cb p q) {a b:ℕ}
   {G:Ha hp hq}(hG:G∈Hc hp hq a b) :
   (pb hp hq hpq ν).toHom k G∈Hc hp hq a b:=by
 obtain⟨O1,O2,h₁,h₂,hrad,hact⟩:=cw hk
 by_cases h:2∣a+b
 · rw[Hc,dif_pos h] at hG
   refine span_induction ?_ (by simp)
    (fun u v _ _ hu hv=>by rw[map_add];exact Submodule.add_mem _ hu hv)
    (fun c u _ hu=>by rw[map_smul];exact Submodule.smul_mem _ c hu) hG
   rintro _ ⟨P,Q,hP,hQ,rfl⟩
   have heq:(pb hp hq hpq ν).toHom k (ma hp hq h hP hQ) =
     ma hp hq h (p9 O1 h₁ hP) (p9 O2 h₂ hQ):=by
    dsimp only[ma];rw[p1]
    exact tn hp hq _ _ fun x=>by
     simp[ph,pr,hrad x,ri,hact hp x,←ey]
   rw[heq];exact mm hp hq h _ _
 · rw[Hc,dif_neg h,mem_bot] at hG;simp[hG]
private lemma ppc {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
   (ν : ℝ) {k:SOpq p q}(hk:k∈cb p q) (a b:ℕ) (F:Ha hp hq) :
   pa hp hq a b ((pb hp hq hpq ν).toHom k F) =
     (pb hp hq hpq ν).toHom k (pa hp hq a b F):=by
 refine ext_inner_left ℂ fun y => ?_
 have hkinv:k⁻¹ ∈ cb p q:=(cb p q).inv_mem hk
 have hA:∀ u v,inner ℂ u ((pb hp hq hpq ν).toHom k v) =
     inner ℂ ((pb hp hq hpq ν).toHom k⁻¹ u) v:=fun u v=>by
   have h1:=((pb hp hq hpq ν).toHom k⁻¹).inner_map_map u ((pb hp hq hpq ν).toHom k v)
   have h2:(pb hp hq hpq ν).toHom k⁻¹ ((pb hp hq hpq ν).toHom k v)=v:=by
     change((pb hp hq hpq ν).toHom k⁻¹ * (pb hp hq hpq ν).toHom k) v=v
     rw[←map_mul,inv_mul_cancel,map_one];rfl
   rw[h2] at h1;exact h1.symm
 have hm:=p8 hp hq hpq ν hkinv (pt hp hq a b y)
 calc inner ℂ y (pa hp hq a b ((pb hp hq hpq ν).toHom k F))
     = inner ℂ ((pb hp hq hpq ν).toHom k⁻¹ (pa hp hq a b y)) F:=by
       rw[←ia,hA]
   _ = inner ℂ (pa hp hq a b
        ((pb hp hq hpq ν).toHom k⁻¹ (pa hp hq a b y))) F:=by
       rw[pf hp hq hm]
   _ = inner ℂ y ((pb hp hq hpq ν).toHom k (pa hp hq a b F)):=by
       rw[ia,←hA,ia,pf hp hq (p8 hp hq hpq ν hk (pt _ _ _ _ _))]
private def h6 {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (F:Ha hp hq):C(Sph p×Sph q,ℂ) :=
 if h:2∣a+b then
  ∑ α : Fin (ga hp a).d,∑ β : Fin (ga hq b).d,inner ℂ (ba hp hq h α β) F •
   pr ((ga hp a).vec α) ((ga hq b).vec β)
 else 0
private lemma ha6 {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (F1 F2:Ha hp hq) :
   h6 hp hq a b (F1+F2)=h6 hp hq a b F1+h6 hp hq a b F2:=by
 by_cases h:2∣a+b
 · simp only[h6,dif_pos h,inner_add_right,add_smul,sum_add_distrib]
 · simp[h6,dif_neg h]
private lemma hs8 {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (c:ℂ) (F:Ha hp hq) :
   h6 hp hq a b (c•F)=c•h6 hp hq a b F:=by
 by_cases h:2∣a+b
 · simp only[h6,dif_pos h,iq hp hq,Finset.smul_sum,mul_smul]
 · simp[h6,dif_neg h]
private lemma he4 {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (F:Ha hp hq) (x:Sph p×Sph q) :
   h6 hp hq a b F (pg x)=h6 hp hq a b F x:=by
 by_cases h:2∣a+b
 · simp only[h6,dif_pos h,coe_sum,Finset.sum_apply,ContinuousMap.smul_apply]
   exact sum_congr rfl fun α _=>sum_congr rfl fun β _=>by
    rw[pe ((ga hp a).mem α).1 ((ga hq b).mem β).1 h]
 · simp[h6,dif_neg h]
private lemma th {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (F:Ha hp hq) :
   tb hp hq (h6 hp hq a b F) (he4 hp hq a b F)=pa hp hq a b F:=by
 apply Subtype.ext
 by_cases h:2∣a+b
 · change ta hp hq (h6 hp hq a b F)=(pa hp hq a b F).1
   rw[h6,dif_pos h,pq hp hq a b h,AddSubmonoidClass.coe_finsetSum]
   have hmap:∀{ι : Type}(s:Finset ι) (g : ι → C(Sph p×Sph q,ℂ)),
      ta hp hq (∑ i∈s,g i)=∑ i∈s,ta hp hq (g i):=by
    classical
    intro ι s g
    induction s using Finset.induction_on with
    | empty=>simpa using te hp hq
    | insert i s hi ih=>rw[sum_insert hi,sum_insert hi,tc,ih]
   rw[hmap]
   refine sum_congr rfl fun α _=>?_
   rw[hmap,AddSubmonoidClass.coe_finsetSum]
   exact sum_congr rfl fun β _=>ts hp hq _ _
 · simp only[h6,pa,dif_neg h]
   change ta hp hq 0=0;simpa using te hp hq
private lemma har {p q a b:ℕ}(hp:1≤p)(hq:1≤q)(h:2∣a+b) {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
  (hP:P∈Hb p a) (hQ:Q∈Hb q b) :
  h6 hp hq a b (ma hp hq h hP hQ)=pr P Q:=by
 apply ti hp hq
 have h1:=congrArg Subtype.val (th hp hq a b (ma hp hq h hP hQ))
 rw[pf hp hq (mm hp hq h hP hQ)] at h1;exact h1
private lemma ho2 {p q a b a' b':ℕ}(hp:1≤p)(hq:1≤q)
  (hne:(a,b)≠(a',b')) {G:Ha hp hq}(hG:G∈Hc hp hq a' b') :
  h6 hp hq a b G=0:=by
 apply ti hp hq
 have h1:ta hp hq (h6 hp hq a b G)=(pa hp hq a b G).1 :=
  congrArg Subtype.val (th hp hq a b G)
 have hp0:pa hp hq a b G=0:=by rw[←pf hp hq hG,pn hp hq hne]
 rw[hp0] at h1;exact h1.trans (te hp hq).symm
private lemma hp7 {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (F:Ha hp hq) (x:Sph p×Sph q) :
   ‖h6 hp hq a b F x‖^2 ≤
     (((a+1)^p:ℝ)*((b+1)^q:ℝ))*‖pa hp hq a b F‖^2:=by
 by_cases h:2∣a+b
 · have _:=ib hp
   have _:=ib hq;let bp:=ga hp a;let bq:=ga hq b
   let c:Fin bp.d→Fin bq.d→ℂ:=fun α β =>inner ℂ (ba hp hq h α β) F
   let Pβ : Fin bq.d→MvP (Fin p) ℂ:=fun β => ∑ α,c α β • bp.vec α
   have hPβ : ∀ β,Pβ β ∈ Hb p a:=fun β =>
     Submodule.sum_mem _ fun α _=>(Hb p a).smul_mem _ (bp.mem α)
   let Px:MvP (Fin p) ℂ:=∑ β,ea (bq.vec β) x.2•Pβ β
   have hPx:Px∈Hb p a:=Submodule.sum_mem _ fun β _=>(Hb p a).smul_mem _ (hPβ β)
   have hA:∀{n ι : ℕ}(g:Fin ι → MvP (Fin n) ℂ) (u:Sph n),
       ea (∑ k,g k) u=∑ k,ea (g k) u:=fun g u=>map_sum _ g Finset.univ
   have hW:ea Px x.1=h6 hp hq a b F x:=by
     simp only[Px,Pβ,h6,dif_pos h,hA,es,coe_sum,
       Finset.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,pr,
       coe_mk,mul_sum]
     rw[sum_comm]
     exact sum_congr rfl fun α _=>sum_congr rfl fun β _=>by ring
   have h1:=hp6 hp hPx x.1;rw[hW] at h1
   have h2:∀ u:Sph p,
       ‖ea Px u‖^2≤((b+1)^q:ℝ)*∑ β,‖ea (Pβ β) u‖^2:=fun u=>by
     let Qu:MvP (Fin q) ℂ:=∑ β,ea (Pβ β) u•bq.vec β
     have hQu:Qu∈Hb q b:=Submodule.sum_mem _ fun β _=>(Hb q b).smul_mem _ (bq.mem β)
     have hZ:ea Qu x.2=ea Px u:=by
       simp only[Qu,Px,hA,es]
       exact sum_congr rfl fun β _=>mul_comm _ _
     have hq1:=hp6 hq hQu x.2;rw[hZ] at hq1
     have hV:∫ v,‖ea Qu v‖^2 ∂(sp hq)=∑ β,‖ea (Pβ β) u‖^2:=by
       have hre:∫ v,‖ea Qu v‖^2 ∂(sp hq) =
          (∫ v,ea Qu v*star (ea Qu v)∂(sp hq)).re:=by
         have hpt:∀ v,ea Qu v*star (ea Qu v)=((‖ea Qu v‖^2:ℝ):ℂ) :=
          fun v=>by rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq]
         simp_rw[hpt];rw[integral_complex_ofReal,ofReal_re]
       rw[hre]
       have hexp:∀ v,ea Qu v*star (ea Qu v) =∑ β1,∑ β2,(ea (Pβ β1) u*star (ea (Pβ β2) u)) *
           (ea (bq.vec β1) v*star (ea (bq.vec β2) v)):=fun v=>by
         simp only[Qu,hA,es,star_sum,star_mul',sum_mul]
         refine sum_congr rfl fun β1 _=>?_
         rw[mul_sum]
         exact sum_congr rfl fun β2 _=>by ring
       simp_rw[hexp]
       have hE:∀(c:ℂ) (Q1 Q2:MvP (Fin q) ℂ),
          Integrable (fun v=>c*(ea Q1 v*star (ea Q2 v))) (sp hq) :=
         fun c Q1 Q2=>(continuous_const.mul ((ce Q1).mul
          (continuous_star.comp (ce Q2)))).integrable_of_hasCompactSupport ((hcsK _))
       rw[integral_finsetSum _ fun β1 _=>integrable_finsetSum _ fun β2 _=>hE _ _ _]
       have hT:∀ β1,∫ v,∑ β2,(ea (Pβ β1) u*star (ea (Pβ β2) u)) *
          (ea (bq.vec β1) v*star (ea (bq.vec β2) v))∂(sp hq) =
          ((‖ea (Pβ β1) u‖^2:ℝ):ℂ):=fun β1=>by
         rw[integral_finsetSum _ fun β2 _=>hE _ _ _]
         have hob:∀ β2,∫ v,ea (bq.vec β1) v*star (ea (bq.vec β2) v)
           ∂(sp hq)=if β1 = β2 then 1 else 0:=fun β2=>by
          rw[bq.orthonorm β2 β1];by_cases e : β1 = β2 <;> simp[e,eq_comm]
         simp only[integral_const_mul,hob,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
         rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq]
       simp only[hT,re_sum,ofReal_re]
     rwa[hV] at hq1
   have hPβ_int:∀ β,Integrable (fun u=>‖ea (Pβ β) u‖^2) (sp hp):=fun β =>
     ((ce (Pβ β)).norm.pow 2).integrable_of_hasCompactSupport ((hcsK _))
   have h3:∫ u,‖ea Px u‖^2 ∂(sp hp) ≤
       ((b+1)^q:ℝ)*∑ β,∫ u,‖ea (Pβ β) u‖^2 ∂(sp hp):=by
     refine(integral_mono (((ce Px).norm.pow 2).integrable_of_hasCompactSupport ((hcsK _)))
       ((integrable_finsetSum _ fun β _=>hPβ_int β).const_mul _) h2).trans ?_
     rw[integral_const_mul,integral_finsetSum _ fun β _=>hPβ_int β]
   have h4:∀ β,∫ u,‖ea (Pβ β) u‖^2 ∂(sp hp)=∑ α,‖c α β‖^2:=fun β => by
     have hre:∫ u,‖ea (Pβ β) u‖^2 ∂(sp hp) =
         (∫ u,ea (Pβ β) u*star (ea (Pβ β) u)∂(sp hp)).re:=by
       have hpt:∀ u,ea (Pβ β) u*star (ea (Pβ β) u) =
          ((‖ea (Pβ β) u‖^2:ℝ):ℂ) :=
         fun u=>by rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq]
       simp_rw[hpt];rw[integral_complex_ofReal,ofReal_re]
     rw[hre]
     have hexp:∀ u,ea (Pβ β) u*star (ea (Pβ β) u) =∑ α1,∑ α2,(c α1 β * star (c α2 β)) *
          (ea (bp.vec α1) u*star (ea (bp.vec α2) u)):=fun u=>by
       simp only[Pβ,hA,es,star_sum,star_mul',sum_mul]
       refine sum_congr rfl fun α1 _=>?_
       rw[mul_sum]
       exact sum_congr rfl fun α2 _=>by ring
     simp_rw[hexp]
     have hI:∀(z:ℂ) (P1 P2:MvP (Fin p) ℂ),
         Integrable (fun u=>z*(ea P1 u*star (ea P2 u))) (sp hp) :=
       fun z P1 P2=>(continuous_const.mul ((ce P1).mul
         (continuous_star.comp (ce P2)))).integrable_of_hasCompactSupport ((hcsK _))
     rw[integral_finsetSum _ fun α1 _=>integrable_finsetSum _ fun α2 _=>hI _ _ _]
     have hT:∀ α1,∫ u,∑ α2,(c α1 β * star (c α2 β)) *
         (ea (bp.vec α1) u*star (ea (bp.vec α2) u))∂(sp hp) =
         ((‖c α1 β‖^2:ℝ):ℂ):=fun α1=>by
       rw[integral_finsetSum _ fun α2 _=>hI _ _ _]
       have hob:∀ α2,∫ u,ea (bp.vec α1) u*star (ea (bp.vec α2) u)
          ∂(sp hp)=if α1 = α2 then 1 else 0:=fun α2=>by
         rw[bp.orthonorm α2 α1];by_cases e : α1 = α2 <;> simp[e,eq_comm]
       simp only[integral_const_mul,hob,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
       rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq]
     simp only[hT,re_sum,ofReal_re]
   simp_rw[h4] at h3;rw[sum_comm,←nd hp hq h F] at h3
   calc ‖h6 hp hq a b F x‖^2
       ≤ ((a+1)^p:ℝ)*(((b+1)^q:ℝ)*‖pa hp hq a b F‖^2) :=
         h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
     _ = (((a+1)^p:ℝ)*((b+1)^q:ℝ))*‖pa hp hq a b F‖^2:=by ring
 · simp only[h6,dif_neg h,ContinuousMap.zero_apply,norm_zero,ne_eq,
     OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
   positivity
private lemma ha5 {p q:ℕ} {H:Type}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
   (π : URep (SOpq p q) H) :
   ∀{D:List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ)}{v1 w1 v2 w2:H},
    HDW p q π D v1 w1→HDW p q π D v2 w2 →
    HDW p q π D (v1+v2) (w1+w2)
 | [],_,_,_,_,.nil _,.nil _=>.nil _
 | X :: _,_,_,_,_,.cons _ _ _ _ _ h₁ hd₁,.cons _ _ _ _ _ h₂ hd₂ =>
   .cons X _ _ _ _ (ha5 π h₁ h₂) fun γ hγ => by
    exact((hd₁ γ hγ).add (hd₂ γ hγ)).congr_of_eventuallyEq
     (Eventually.of_forall fun t=>map_add (π.toHom (γ t)) _ _)
private lemma hs7 {p q:ℕ} {H:Type}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
   (π : URep (SOpq p q) H) (c:ℂ) :
   ∀{D:List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ)}{v w:H},HDW p q π D v w→HDW p q π D (c•v) (c•w)
 | [],_,_,.nil _=>.nil _
 | X :: _,_,_,.cons _ _ _ _ _ h₁ hd₁ =>
   .cons X _ _ _ _ (hs7 π c h₁) fun γ hγ => by
    exact((hd₁ γ hγ).const_smul c).congr_of_eventuallyEq
     (Eventually.of_forall fun t=>map_smul (π.toHom (γ t)) c _)
private lemma hz3 {p q:ℕ} {H:Type}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
   (π : URep (SOpq p q) H) :
   ∀ D:List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ),HDW p q π D 0 0
 | [] => .nil 0
 | X :: D => .cons X D 0 0 0 (hz3 π D) fun γ _=>by
    simpa only[map_zero] using hasDerivAt_const (0:ℝ) (0:H)
private lemma h8 {p q:ℕ} {H:Type}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
   (π : URep (SOpq p q) H)
   {ι : Type}(s:Finset ι) (D:List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ))
   (v w : ι → H) (h:∀ i∈s,HDW p q π D (v i) (w i)) :
   HDW p q π D (∑ i∈s,v i) (∑ i∈s,w i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using hz3 π D
 | insert i s hi ih =>
   rw[sum_insert hi,sum_insert hi]
   exact ha5 π (h i (Finset.mem_insert_self i s)) (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
private lemma c7 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ)
   (a b:ℕ) {G:Ha hp hq}(hG:G∈Hc hp hq a b) :
   ∃(g₁ g₂:Fin p→Fin p→Ha hp hq),(∀ i₁ i₂,HDW p q (pb hp hq hpq ν) [ro p q i₁ i₂] G (g₁ i₁ i₂) ∧
       HDW p q (pb hp hq hpq ν) [ro p q i₁ i₂] (g₁ i₁ i₂) (g₂ i₁ i₂)) ∧
     (-(1/2:ℂ)) • ∑ i₁:Fin p,∑ i₂:Fin p,g₂ i₁ i₂=(cf p a:ℂ)•G:=by
 by_cases h:2∣a+b
 · rw[←pf hp hq hG,pq hp hq a b h]
   let bp:=ga hp a;let bq:=ga hq b
   let c:=fun α β => inner ℂ (ba hp hq h α β) G
   let u₁:Fin p→Fin p→Fin bp.d→Fin bq.d→Ha hp hq:=fun i₁ i₂ α β =>
     tb hp hq (pr (an i₁ i₂ (bp.vec α)) (bq.vec β)) (pe (ai i₁ i₂ (bp.mem α).1) (bq.mem β).1 h)
   let u₂:Fin p→Fin p→Fin bp.d→Fin bq.d→Ha hp hq:=fun i₁ i₂ α β =>
     tb hp hq (pr (an i₁ i₂ (an i₁ i₂ (bp.vec α))) (bq.vec β))
       (pe (ai i₁ i₂ (ai i₁ i₂ (bp.mem α).1)) (bq.mem β).1 h)
   refine⟨fun i₁ i₂=>∑ α,∑ β,c α β • u₁ i₁ i₂ α β,
     fun i₁ i₂=>∑ α,∑ β,c α β • u₂ i₁ i₂ α β,fun i₁ i₂=>⟨?_,?_⟩,?_⟩
   · exact h8 _ _ _ _ _ fun α _=>h8 _ _ _ _ _ fun β _ =>hs7 _ (c α β)
         (hr4 hp hq hpq ν i₁ i₂ (bp.mem α).1 (bq.mem β).1 h)
   · exact h8 _ _ _ _ _ fun α _=>h8 _ _ _ _ _ fun β _ =>hs7 _ (c α β) (hr4 hp hq hpq ν i₁ i₂
           (ai i₁ i₂ (bp.mem α).1) (bq.mem β).1 h)
   · have hbase:∀ α β,(-(1/2:ℂ)) • ∑ i₁:Fin p,∑ i₂:Fin p,u₂ i₁ i₂ α β =
         (cf p a:ℂ)•ba hp hq h α β := fun α β => by
       apply Subtype.ext
       have hmap:∀{ι : Type}(s:Finset ι) (g : ι → C(Sph p×Sph q,ℂ)),
           ∑ k∈s,ta hp hq (g k)=ta hp hq (∑ k∈s,g k):=by
         classical
         intro ι s g
         induction s using Finset.induction_on with
         | empty=>symm;simpa using te hp hq
         | insert k s hk ih=>rw[sum_insert hk,sum_insert hk,tc,ih]
       rw[Submodule.coe_smul,Submodule.coe_smul,AddSubmonoidClass.coe_finsetSum]
       simp_rw[AddSubmonoidClass.coe_finsetSum]
       change(-(1/2:ℂ)) • ∑ i₁:Fin p,∑ i₂:Fin p,
         ta hp hq (pr (an i₁ i₂ (an i₁ i₂ (bp.vec α))) (bq.vec β)) =
         (cf p a:ℂ)•ta hp hq (pr (bp.vec α) (bq.vec β))
       simp_rw[hmap,←ts]
       congr 1;ext x
       simp only[ContinuousMap.smul_apply,coe_sum,Finset.sum_apply,
         pr,coe_mk,smul_eq_mul,←sum_mul,←mul_assoc,
         ef (bp.mem α) x.1]
     simp only[Finset.smul_sum]
     calc ∑ i₁,∑ i₂,∑ α,∑ β,(-(1/2:ℂ))•c α β • u₂ i₁ i₂ α β
         = ∑ α,∑ β,c α β • ((-(1/2:ℂ)) • ∑ i₁,∑ i₂,u₂ i₁ i₂ α β):=by
           rw[sum_comm]
           refine(sum_congr rfl fun i₁ _=>sum_comm).trans ?_
           rw[sum_comm]
           refine sum_congr rfl fun α _=>?_
           rw[sum_comm]
           refine(sum_congr rfl fun i₁ _=>sum_comm).trans ?_
           rw[sum_comm]
           exact sum_congr rfl fun β _=>by
            simp only[Finset.smul_sum]
            exact sum_congr rfl fun i₁ _=>sum_congr rfl fun i₂ _ =>smul_comm _ _ _
       _ = ∑ α,∑ β,(cf p a:ℂ)•c α β • ba hp hq h α β :=
           sum_congr rfl fun α _=>sum_congr rfl fun β _=>by
            rw[hbase,smul_comm]
 · rw[Hc,dif_neg h,mem_bot] at hG;subst hG
   exact⟨fun _ _=>0,fun _ _=>0,fun _ _=>⟨hz3 _ _,hz3 _ _⟩,by simp⟩
private lemma c8 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ)
   (a b:ℕ) {G:Ha hp hq}(hG:G∈Hc hp hq a b) :
   ∃(g₁ g₂:Fin q→Fin q→Ha hp hq),(∀ j1 j2,HDW p q (pb hp hq hpq ν) [rc p q j1 j2] G (g₁ j1 j2) ∧
       HDW p q (pb hp hq hpq ν) [rc p q j1 j2] (g₁ j1 j2) (g₂ j1 j2)) ∧
     (-(1/2:ℂ)) • ∑ j1:Fin q,∑ j2:Fin q,g₂ j1 j2=(cf q b:ℂ)•G:=by
 by_cases h:2∣a+b
 · rw[←pf hp hq hG,pq hp hq a b h]
   let bp:=ga hp a;let bq:=ga hq b
   let c:=fun α β => inner ℂ (ba hp hq h α β) G
   let u₁:Fin q→Fin q→Fin bp.d→Fin bq.d→Ha hp hq:=fun j1 j2 α β =>
     tb hp hq (pr (bp.vec α) (an j1 j2 (bq.vec β))) (pe (bp.mem α).1 (ai j1 j2 (bq.mem β).1) h)
   let u₂:Fin q→Fin q→Fin bp.d→Fin bq.d→Ha hp hq:=fun j1 j2 α β =>
     tb hp hq (pr (bp.vec α) (an j1 j2 (an j1 j2 (bq.vec β)))) (pe (bp.mem α).1
         (ai j1 j2 (ai j1 j2 (bq.mem β).1)) h)
   refine⟨fun j1 j2=>∑ α,∑ β,c α β • u₁ j1 j2 α β,
     fun j1 j2=>∑ α,∑ β,c α β • u₂ j1 j2 α β,fun j1 j2=>⟨?_,?_⟩,?_⟩
   · exact h8 _ _ _ _ _ fun α _=>h8 _ _ _ _ _ fun β _ =>hs7 _ (c α β)
         (hr5 hp hq hpq ν j1 j2 (bp.mem α).1 (bq.mem β).1 h)
   · exact h8 _ _ _ _ _ fun α _=>h8 _ _ _ _ _ fun β _ =>hs7 _ (c α β)
         (hr5 hp hq hpq ν j1 j2 (bp.mem α).1 (ai j1 j2 (bq.mem β).1) h)
   · have hbase:∀ α β,(-(1/2:ℂ)) • ∑ j1:Fin q,∑ j2:Fin q,u₂ j1 j2 α β =
         (cf q b:ℂ)•ba hp hq h α β := fun α β => by
       apply Subtype.ext
       have hmap:∀{ι : Type}(s:Finset ι) (g : ι → C(Sph p×Sph q,ℂ)),
           ∑ k∈s,ta hp hq (g k)=ta hp hq (∑ k∈s,g k):=by
         classical
         intro ι s g
         induction s using Finset.induction_on with
         | empty=>symm;simpa using te hp hq
         | insert k s hk ih=>rw[sum_insert hk,sum_insert hk,tc,ih]
       rw[Submodule.coe_smul,Submodule.coe_smul,AddSubmonoidClass.coe_finsetSum]
       simp_rw[AddSubmonoidClass.coe_finsetSum]
       change(-(1/2:ℂ)) • ∑ j1:Fin q,∑ j2:Fin q,
         ta hp hq (pr (bp.vec α) (an j1 j2 (an j1 j2 (bq.vec β)))) =
         (cf q b:ℂ)•ta hp hq (pr (bp.vec α) (bq.vec β))
       simp_rw[hmap,←ts]
       congr 1;ext x
       simp only[ContinuousMap.smul_apply,coe_sum,Finset.sum_apply,pr,coe_mk,smul_eq_mul,←mul_sum]
       rw[mul_left_comm (-(1/2:ℂ)),ef (bq.mem β) x.2,mul_left_comm]
     simp only[Finset.smul_sum]
     calc ∑ j1,∑ j2,∑ α,∑ β,(-(1/2:ℂ))•c α β • u₂ j1 j2 α β
         = ∑ α,∑ β,c α β • (-(1/2:ℂ)) • ∑ j1,∑ j2,u₂ j1 j2 α β := by
           rw[sum_comm]
           refine(sum_congr rfl fun j1 _=>sum_comm).trans ?_
           rw[sum_comm]
           refine sum_congr rfl fun α _=>?_
           rw[sum_comm]
           refine(sum_congr rfl fun j1 _=>sum_comm).trans ?_
           rw[sum_comm]
           exact sum_congr rfl fun β _=>by
            simp only[Finset.smul_sum]
            exact sum_congr rfl fun j1 _=>sum_congr rfl fun j2 _ =>smul_comm _ _ _
       _ = ∑ α,∑ β,(cf q b:ℂ)•c α β • ba hp hq h α β :=
           sum_congr rfl fun α _=>sum_congr rfl fun β _=>by
            rw[hbase,smul_comm]
 · rw[Hc,dif_neg h,mem_bot] at hG;subst hG
   exact⟨fun _ _=>0,fun _ _=>0,fun _ _=>⟨hz3 _ _,hz3 _ _⟩,by simp⟩
private lemma i7 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ)
  {v:Ha hp hq}{v1 v2:Fin p→Fin p→Ha hp hq}
  (hv:∀ i₁ i₂,HDW p q (pb hp hq hpq ν) [ro p q i₁ i₂] v (v1 i₁ i₂) ∧
   HDW p q (pb hp hq hpq ν) [ro p q i₁ i₂] (v1 i₁ i₂) (v2 i₁ i₂))
  {a b:ℕ}{G:Ha hp hq}(hG:G∈Hc hp hq a b) :
  inner ℂ G ((-(1/2:ℂ)) • ∑ i₁:Fin p,∑ i₂:Fin p,v2 i₁ i₂) =
   (cf p a:ℂ)*inner ℂ G v:=by
 obtain⟨g₁,g₂,hg,hcas⟩:=c7 hp hq hpq ν a b hG
 have hterm:∀ i₁ i₂,inner ℂ G (v2 i₁ i₂) =
   inner ℂ (g₂ i₁ i₂) v:=fun i₁ i₂=>by
  have h1:=hs6 (pb hp hq hpq ν) (rm p q i₁ i₂) (hg i₁ i₂).1 (hv i₁ i₂).2
  have h2:=hs6 (pb hp hq hpq ν) (rm p q i₁ i₂) (hg i₁ i₂).2 (hv i₁ i₂).1
  have h1':inner ℂ G (v2 i₁ i₂) = -inner ℂ (g₁ i₁ i₂) (v1 i₁ i₂):=by
   rw[h1,neg_neg]
  rw[h1',←h2]
 rw[iq hp hq,inner_sum];simp_rw[inner_sum,hterm,←sum_inner]
 have hsc:(-(1/2:ℂ))*inner ℂ (∑ i₁,∑ i₂,g₂ i₁ i₂) v =
   inner ℂ ((-(1/2:ℂ)) • ∑ i₁,∑ i₂,g₂ i₁ i₂) v:=by
  rw[iv hp hq];exact congrArg (· * _) (Complex.ext (by simp) (by simp)).symm
 rw[hsc,hcas,iv hp hq];simp[conj_ofReal]
private lemma i8 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ)
  {v:Ha hp hq}{v1 v2:Fin q→Fin q→Ha hp hq}
  (hv:∀ j1 j2,HDW p q (pb hp hq hpq ν) [rc p q j1 j2] v (v1 j1 j2) ∧
   HDW p q (pb hp hq hpq ν) [rc p q j1 j2] (v1 j1 j2) (v2 j1 j2))
  {a b:ℕ}{G:Ha hp hq}(hG:G∈Hc hp hq a b) :
  inner ℂ G ((-(1/2:ℂ)) • ∑ j1:Fin q,∑ j2:Fin q,v2 j1 j2) =
   (cf q b:ℂ)*inner ℂ G v:=by
 obtain⟨g₁,g₂,hg,hcas⟩:=c8 hp hq hpq ν a b hG
 have hterm:∀ j1 j2,inner ℂ G (v2 j1 j2) =
   inner ℂ (g₂ j1 j2) v:=fun j1 j2=>by
  have h1:=hs6 (pb hp hq hpq ν) (ra p q j1 j2) (hg j1 j2).1 (hv j1 j2).2
  have h2:=hs6 (pb hp hq hpq ν) (ra p q j1 j2) (hg j1 j2).2 (hv j1 j2).1
  have h1':inner ℂ G (v2 j1 j2) = -inner ℂ (g₁ j1 j2) (v1 j1 j2):=by
   rw[h1,neg_neg]
  rw[h1',←h2]
 rw[iq hp hq,inner_sum];simp_rw[inner_sum,hterm,←sum_inner]
 have hsc:(-(1/2:ℂ))*inner ℂ (∑ j1,∑ j2,g₂ j1 j2) v =
   inner ℂ ((-(1/2:ℂ)) • ∑ j1,∑ j2,g₂ j1 j2) v:=by
  rw[iv hp hq];exact congrArg (· * _) (Complex.ext (by simp) (by simp)).symm
 rw[hsc,hcas,iv hp hq];simp[conj_ofReal]
private def mu {p q:ℕ}(hp:1≤p)(hq:1≤q) (i:Fin p) (j:Fin q) (a b:ℕ) (F:Ha hp hq):Ha hp hq :=tb hp hq
 ⟨fun x=>(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*h6 hp hq a b F x,
  ((continuous_ofReal.comp ((continuous_apply i).comp
   (continuous_subtype_val.comp continuous_fst))).mul
   (continuous_ofReal.comp ((continuous_apply j).comp
    (continuous_subtype_val.comp continuous_snd)))).mul (h6 hp hq a b F).continuous⟩
 (fun x=>by
  change(((pg x).1.1 i:ℝ):ℂ)*(((pg x).2.1 j:ℝ):ℂ) *h6 hp hq a b F (pg x) =
   ((x.1.1 i:ℝ):ℂ)*((x.2.1 j:ℝ):ℂ)*h6 hp hq a b F x
  have h1:(pg x).1.1 i = -x.1.1 i:=rfl;have h2:(pg x).2.1 j = -x.2.1 j:=rfl
  rw[h1,h2,he4 hp hq a b F x];push_cast;ring)
private lemma nm {p q:ℕ}(hp:1≤p)(hq:1≤q) (i:Fin p) (j:Fin q) (a b:ℕ) (F:Ha hp hq) :
  ‖mu hp hq i j a b F‖≤‖pa hp hq a b F‖:=by
 have _:=ig hp hq
 refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_
 have h1:‖mu hp hq i j a b F‖^2 =
   ∫ x,‖(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*h6 hp hq a b F x‖^2 ∂(pc hp hq):=by
  exact ns hp hq ⟨fun x=>(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*h6 hp hq a b F x,
   ((continuous_ofReal.comp ((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_fst))).mul
    (continuous_ofReal.comp ((continuous_apply j).comp
     (continuous_subtype_val.comp continuous_snd)))).mul (h6 _ _ _ _ _).continuous⟩
 have h2:‖pa hp hq a b F‖^2 =
   ∫ x,‖h6 hp hq a b F x‖^2 ∂(pc hp hq):=by
  rw[←th hp hq a b F];exact ns hp hq _
 rw[←sq,←sq,h1,h2]
 have hcm:Continuous (fun x:Sph p×Sph q =>
   (x.1.1 i:ℂ)*(x.2.1 j:ℂ)*h6 hp hq a b F x) :=
  ((continuous_ofReal.comp ((continuous_apply i).comp
   (continuous_subtype_val.comp continuous_fst))).mul
   (continuous_ofReal.comp ((continuous_apply j).comp
    (continuous_subtype_val.comp continuous_snd)))).mul (h6 hp hq a b F).continuous
 refine integral_mono ((hcm.norm.pow 2).integrable_of_hasCompactSupport ((hcsK _)))
  (((h6 hp hq a b F).continuous.norm.pow 2).integrable_of_hasCompactSupport ((hcsK _))) fun x => ?_
 rw[norm_mul,norm_mul,norm_real,norm_real,norm_eq_abs,norm_eq_abs]
 have hprod : |x.1.1 i| * |x.2.1 j| ≤ 1:=by
  simpa using mul_le_mul (sg x.1 i) (sg x.2 j) (abs_nonneg _) zero_le_one
 have hsq:(|x.1.1 i| * |x.2.1 j|)^2≤1:=by
  nlinarith[hprod,mul_nonneg (abs_nonneg (x.1.1 i)) (abs_nonneg (x.2.1 j))]
 rw[mul_pow];exact mul_le_of_le_one_left (sq_nonneg _) hsq
private def bj (p q:ℕ) (ν : ℝ)(a b:ℕ):ℂ :=(((p+q-2:ℕ):ℂ)/2+(a:ℂ)+(b:ℂ))+I*(ν : ℂ)
private def bf (p q:ℕ) (ν : ℝ)(a b:ℕ):ℂ :=(((p+q-2:ℕ):ℂ)/2+(a:ℂ)-(b:ℂ)-(q:ℂ)+2)+I*(ν : ℂ)
private def bh (p q:ℕ) (ν : ℝ)(a b:ℕ):ℂ :=(((p+q-2:ℕ):ℂ)/2+(b:ℂ)-(a:ℂ)-(p:ℂ)+2)+I*(ν : ℂ)
private def bk (p q:ℕ) (ν : ℝ)(a b:ℕ):ℂ :=(((p+q-2:ℕ):ℂ)/2-(a:ℂ)-(b:ℂ)-(p:ℂ)-(q:ℂ)+4)+I*(ν : ℂ)
private def db {p q:ℕ}(hp:1≤p)(hq:1≤q) (ν : ℝ) (i:Fin p) (j:Fin q) (a b:ℕ) (F:Ha hp hq):Ha hp hq :=
 let M:=mu hp hq i j a b F
 bj p q ν a b•pa hp hq (a+1) (b+1) M +(if b=0 then 0 else bf p q ν a b•pa hp hq (a+1) (b-1) M) +
  (if a=0 then 0 else bh p q ν a b•pa hp hq (a-1) (b+1) M) +
  (if a=0∨b=0 then 0 else bk p q ν a b•pa hp hq (a-1) (b-1) M)
private lemma de {p q a b:ℕ}(hp:1≤p)(hq:1≤q) (ν : ℝ) (i:Fin p) (j:Fin q) (h:2∣a+b)
   {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
   (hP:P∈Hb p a) (hQ:Q∈Hb q b) :
   db hp hq ν i j a b (ma hp hq h hP hQ) =
     bd hp hq ν i j hP hQ h:=by
 let cp:ℂ:=if a=0 then 0 else((p:ℂ)+2*(a:ℂ)-2)⁻¹;let cq:ℂ:=if b=0 then 0 else((q:ℂ)+2*(b:ℂ)-2)⁻¹
 have he1:2∣(a+1)+(b+1):=by rcases h with ⟨k,hk⟩;exact⟨k+1,by omega⟩
 let u1:Ha hp hq:=ma hp hq he1 (h5 hp hP i) (h5 hq hQ j)
 let u2:Ha hp hq:=if hb:b=0 then 0 else
   cq•ma hp hq (by rcases h with ⟨k,hk⟩;exact⟨k,by omega⟩) (h5 hp hP i) (pm hQ j)
 let u3:Ha hp hq:=if ha:a=0 then 0 else
   cp•ma hp hq (by rcases h with ⟨k,hk⟩;exact⟨k,by omega⟩) (pm hP i) (h5 hq hQ j)
 let u4:Ha hp hq:=if hab:a=0∨b=0 then 0 else
   (cp*cq)•ma hp hq (by rcases h with ⟨k,hk⟩;exact⟨k-1,by omega⟩) (pm hP i) (pm hQ j)
 have hM:mu hp hq i j a b (ma hp hq h hP hQ)=u1+u2+u3+u4:=by
   apply Subtype.ext
   have hpt:∀ x:Sph p×Sph q,(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*pr P Q x =pr (h7 p a i P) (h7 q b j Q) x +
       (if b=0 then 0 else cq*pr (h7 p a i P) (pderiv j Q) x) +
       (if a=0 then 0 else cp*pr (pderiv i P) (h7 q b j Q) x) +
       (if a=0∨b=0 then 0 else
        cp*cq*pr (pderiv i P) (pderiv j Q) x):=fun x=>by
     have hp1:=ee (n:=p) (a:=a) (P:=P) i x.1;have hq1:=ee (n:=q) (a:=b) (P:=Q) j x.2
     have hmul:(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*pr P Q x =
       ((x.1.1 i:ℂ)*ea P x.1)*((x.2.1 j:ℂ)*ea Q x.2):=by
      simp only[pr,coe_mk];ring
     rw[hmul,hp1,hq1]
     by_cases ha:a=0 <;> by_cases hb:b=0 <;>
      simp[ha,hb,cp,cq,pr] <;> first | rfl | ring
   let fc:C(Sph p×Sph q,ℂ):=⟨fun x=>(x.1.1 i:ℂ)*(x.2.1 j:ℂ) *h6 hp hq a b (ma hp hq h hP hQ) x,
     ((continuous_ofReal.comp ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_fst))).mul
      (continuous_ofReal.comp ((continuous_apply j).comp
       (continuous_subtype_val.comp continuous_snd)))).mul (h6 _ _ _ _ _).continuous⟩
   change ta hp hq fc=(u1+u2+u3+u4).1
   by_cases ha:a=0 <;> by_cases hb:b=0 <;>
     simp only[u1,u2,u3,u4,ma,ha,hb,or_self,or_true,true_or,dite_true,dite_false,add_zero]
   · change ta hp hq fc=ta hp hq (pr (h7 p 0 i P) (h7 q 0 j Q))
     refine congrArg (ta hp hq) (ContinuousMap.ext fun x => ?_)
     simpa[fc,har,ha,hb] using hpt x
   · change ta hp hq fc =ta hp hq (pr (h7 p 0 i P) (h7 q b j Q)) +
       cq•ta hp hq (pr (h7 p 0 i P) (pderiv j Q))
     rw[←ts,←tc];refine congrArg (ta hp hq) (ContinuousMap.ext fun x => ?_)
     simpa[fc,har,ha,hb] using hpt x
   · change ta hp hq fc =ta hp hq (pr (h7 p a i P) (h7 q 0 j Q)) +
       cp•ta hp hq (pr (pderiv i P) (h7 q 0 j Q))
     rw[←ts,←tc];refine congrArg (ta hp hq) (ContinuousMap.ext fun x => ?_)
     simpa[fc,har,ha,hb] using hpt x
   · change ta hp hq fc =ta hp hq (pr (h7 p a i P) (h7 q b j Q)) +
       cq•ta hp hq (pr (h7 p a i P) (pderiv j Q)) +
       cp•ta hp hq (pr (pderiv i P) (h7 q b j Q)) +
       (cp*cq)•ta hp hq (pr (pderiv i P) (pderiv j Q))
     simp only[←ts,←tc];refine congrArg (ta hp hq) (ContinuousMap.ext fun x => ?_)
     simpa[fc,har,ha,hb] using hpt x
 have hu1:u1∈Hc hp hq (a+1) (b+1):=mm hp hq he1 _ _
 have hu2:u2∈Hc hp hq (a+1) (b-1):=by
   by_cases hb:b=0 <;> simp only[u2,hb,dite_true,dite_false,Submodule.zero_mem]
   exact Submodule.smul_mem _ _ (mm hp hq _ _ _)
 have hu3:u3∈Hc hp hq (a-1) (b+1):=by
   by_cases ha:a=0 <;> simp only[u3,ha,dite_true,dite_false,Submodule.zero_mem]
   exact Submodule.smul_mem _ _ (mm hp hq _ _ _)
 have hu4:u4∈Hc hp hq (a-1) (b-1):=by
   by_cases hab:a=0∨b=0 <;> simp only[u4,hab,dite_true,dite_false,Submodule.zero_mem]
   exact Submodule.smul_mem _ _ (mm hp hq _ _ _)
 have hp0:∀{c d c' d'}(hne:(c,d)≠(c',d')) {v}(hv:v∈Hc hp hq c' d'),
     pa hp hq c d v=0:=fun {c d c' d'} hne {v} hv=>by
   have h0:=pn hp hq hne v;rwa[pf hp hq hv] at h0
 have hp1:pa hp hq (a+1) (b+1) (u1+u2+u3+u4)=u1:=by
   simp only[map_add,pf hp hq hu1,
     hp0 (show(a+1,b+1)≠(a+1,b-1) from fun h0=>by have:=Prod.mk.inj h0;omega) hu2,
     hp0 (show(a+1,b+1)≠(a-1,b+1) from fun h0=>by have:=Prod.mk.inj h0;omega) hu3,
     hp0 (show(a+1,b+1)≠(a-1,b-1) from fun h0=>by have:=Prod.mk.inj h0;omega) hu4,add_zero]
 have hp2:b≠0→pa hp hq (a+1) (b-1) (u1+u2+u3+u4)=u2:=fun hb=>by
   simp only[map_add,pf hp hq hu2,
     hp0 (show(a+1,b-1)≠(a+1,b+1) from fun h0=>by have:=Prod.mk.inj h0;omega) hu1,
     hp0 (show(a+1,b-1)≠(a-1,b+1) from fun h0=>by have:=Prod.mk.inj h0;omega) hu3,
     hp0 (show(a+1,b-1)≠(a-1,b-1) from fun h0=>by have:=Prod.mk.inj h0;omega) hu4,
     add_zero,zero_add]
 have hp3:a≠0→pa hp hq (a-1) (b+1) (u1+u2+u3+u4)=u3:=fun ha=>by
   simp only[map_add,pf hp hq hu3,
     hp0 (show(a-1,b+1)≠(a+1,b+1) from fun h0=>by have:=Prod.mk.inj h0;omega) hu1,
     hp0 (show(a-1,b+1)≠(a+1,b-1) from fun h0=>by have:=Prod.mk.inj h0;omega) hu2,
     hp0 (show(a-1,b+1)≠(a-1,b-1) from fun h0=>by have:=Prod.mk.inj h0;omega) hu4,
     add_zero,zero_add]
 have hp4:¬(a=0∨b=0)→pa hp hq (a-1) (b-1) (u1+u2+u3+u4)=u4 :=
   fun hab=>by
     obtain⟨_,_⟩:=not_or.mp hab
     simp only[map_add,pf hp hq hu4,
      hp0 (show(a-1,b-1)≠(a+1,b+1) from fun h0=>by have:=Prod.mk.inj h0;omega) hu1,
      hp0 (show(a-1,b-1)≠(a+1,b-1) from fun h0=>by have:=Prod.mk.inj h0;omega) hu2,
      hp0 (show(a-1,b-1)≠(a-1,b+1) from fun h0=>by have:=Prod.mk.inj h0;omega) hu3,
      add_zero,zero_add]
 dsimp only[db,bd];rw[hM,hp1]
 by_cases ha:a=0 <;> by_cases hb:b=0
 · rw[if_pos hb,if_pos ha,if_pos (Or.inl ha)]
   simp only[ha,hb,or_self,dite_true,add_zero,u1,ma,bj]
   exact congrArg (fun z:ℂ=>z•tb hp hq _ _) (by ring)
 · rw[if_neg hb,hp2 hb,if_pos ha,if_pos (Or.inl ha)]
   simp only[u1,u2,ha,hb,true_or,dite_true,dite_false,ite_false,add_zero,ma,smul_smul,bj,bf,cq]
   exact congrArg₂ (· + ·) (congrArg (fun z:ℂ=>z•tb hp hq _ _) (by ring))
     (congrArg (fun z:ℂ=>z•tb hp hq _ _) (by ring))
 · rw[if_pos hb,if_neg ha,hp3 ha,if_pos (Or.inr hb)]
   simp only[u1,u3,ha,hb,or_true,dite_true,dite_false,ite_false,add_zero,ma,smul_smul,bj,bh,cp]
   exact congrArg₂ (· + ·) (congrArg (fun z:ℂ=>z•tb hp hq _ _) (by ring))
     (congrArg (fun z:ℂ=>z•tb hp hq _ _) (by ring))
 · have hab:¬(a=0∨b=0):=fun h0=>h0.elim ha hb
   rw[if_neg hb,hp2 hb,if_neg ha,hp3 ha,if_neg hab,hp4 hab]
   have s0 : -(-(((p+q-2:ℕ):ℂ)/2)-I*(ν : ℂ)) =
      ((p+q-2:ℕ):ℂ)/2+I*(ν : ℂ):=by ring
   have e1:bj p q ν a b=((p+q-2:ℕ):ℂ)/2+I*(ν : ℂ)+a+b:=by
     dsimp only[bj];ring
   have e2:bf p q ν a b*cq =
      cq*(((p+q-2:ℕ):ℂ)/2+I*(ν : ℂ)+a-b-q+2):=by
     dsimp only[bf];ring
   have e3:bh p q ν a b*cp =
      cp*(((p+q-2:ℕ):ℂ)/2+I*(ν : ℂ)+b-a-p+2):=by
     dsimp only[bh];ring
   have e4:bk p q ν a b*(cp*cq) =
      cp*cq*(((p+q-2:ℕ):ℂ)/2+I*(ν : ℂ)-a-b-p-q+4):=by
     dsimp only[bk];ring
   simp only[u1,u2,u3,u4,ha,hb,or_self,dite_false,ma,smul_smul,s0,e1,e2,e3,e4]
   simp only[cp,cq,ha,hb,ite_false]
private lemma my {p q:ℕ}(hp:1≤p)(hq:1≤q) (i:Fin p) (j:Fin q) (a b:ℕ) (F1 F2:Ha hp hq) :
  mu hp hq i j a b (F1+F2) =
   mu hp hq i j a b F1+mu hp hq i j a b F2:=by
 let mf:Ha hp hq→C(Sph p×Sph q,ℂ):=fun G =>
  ⟨fun x=>(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*h6 hp hq a b G x,
   ((continuous_ofReal.comp ((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_fst))).mul
    (continuous_ofReal.comp ((continuous_apply j).comp
     (continuous_subtype_val.comp continuous_snd)))).mul (h6 hp hq a b G).continuous⟩
 apply Subtype.ext
 change ta hp hq (mf (F1+F2))=ta hp hq (mf F1)+ta hp hq (mf F2)
 rw[←tc];exact congrArg (ta hp hq) (ContinuousMap.ext fun x=>by
  simp[mf,ha6,mul_add])
private lemma mv {p q:ℕ}(hp:1≤p)(hq:1≤q) (i:Fin p) (j:Fin q) (a b:ℕ) (c:ℂ) (F:Ha hp hq) :
  mu hp hq i j a b (c•F)=c•mu hp hq i j a b F:=by
 let mf:Ha hp hq→C(Sph p×Sph q,ℂ):=fun G =>
  ⟨fun x=>(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*h6 hp hq a b G x,
   ((continuous_ofReal.comp ((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_fst))).mul
    (continuous_ofReal.comp ((continuous_apply j).comp
     (continuous_subtype_val.comp continuous_snd)))).mul (h6 hp hq a b G).continuous⟩
 apply Subtype.ext
 change ta hp hq (mf (c•F))=c•ta hp hq (mf F)
 rw[←ts];exact congrArg (ta hp hq) (ContinuousMap.ext fun x=>by
  simp[mf,hs8];ring)
private lemma ds {p q:ℕ}(hp:1≤p)(hq:1≤q) (ν : ℝ) (i:Fin p) (j:Fin q) (a b:ℕ) (c:ℂ) (F:Ha hp hq) :
  db hp hq ν i j a b (c•F)=c•db hp hq ν i j a b F:=by
 dsimp only[db];simp only[mv,map_smul,smul_add,smul_comm c]
 by_cases ha:a=0 <;> by_cases hb:b=0 <;> simp[ha,hb,smul_comm c]
private lemma dc {p q:ℕ}(hp:1≤p)(hq:1≤q) (ν : ℝ) (i:Fin p) (j:Fin q) (a b:ℕ) (F1 F2:Ha hp hq) :
  db hp hq ν i j a b (F1+F2) =
   db hp hq ν i j a b F1+db hp hq ν i j a b F2:=by
 dsimp only[db];simp only[my,map_add,smul_add]
 by_cases ha:a=0 <;> by_cases hb:b=0 <;> simp[ha,hb] <;> abel
private lemma hb3 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
   (ν : ℝ) (i:Fin p) (j:Fin q) (a b:ℕ) (F:Ha hp hq) :
   HDW p q (pb hp hq hpq ν) [bg p q i j]
     (pa hp hq a b F) (db hp hq ν i j a b F):=by
 have hzero:db hp hq ν i j a b 0=0:=by
   simpa using ds hp hq ν i j a b 0 0
 have hsum:∀{ι : Type}(s:Finset ι) (g : ι → Ha hp hq),
     db hp hq ν i j a b (∑ k∈s,g k)=∑ k∈s,db hp hq ν i j a b (g k):=by
   classical
   intro ι s g
   induction s using Finset.induction_on with
   | empty=>exact hzero
   | insert k s hk ih=>rw[sum_insert hk,sum_insert hk,dc,ih]
 have hA:db hp hq ν i j a b (pa hp hq a b F)=db hp hq ν i j a b F:=by
   have hhc:h6 hp hq a b (pa hp hq a b F)=h6 hp hq a b F:=by
     apply ti hp hq
     have h1:=congrArg Subtype.val (th hp hq a b (pa hp hq a b F))
     have h2:=congrArg Subtype.val (th hp hq a b F);rw[p6] at h1;exact h1.trans h2.symm
   simp only[db,mu,hhc]
 rw[←hA]
 by_cases h:2∣a+b
 · rw[pq hp hq a b h,hsum]
   refine h8 _ _ _ _ _ fun α _=>?_
   rw[hsum]
   refine h8 _ _ _ _ _ fun β _=>?_
   rw[ds,ba,de];exact hs7 _ _ (hb4 hp hq hpq ν i j _ _ h)
 · simp only[pa,dif_neg h,_root_.zero_apply,hzero]
   exact hz3 _ _
private lemma nf {p q:ℕ}(hp:1≤p)(hq:1≤q) (ν : ℝ) (i:Fin p) (j:Fin q) (a b:ℕ) (F:Ha hp hq) :
  ‖db hp hq ν i j a b F‖ ≤
    (4*((p:ℝ)+(q:ℝ)+(a:ℝ)+(b:ℝ) + |ν| + 4))*‖pa hp hq a b F‖:=by
 let B:ℝ:=(p:ℝ)+(q:ℝ)+(a:ℝ)+(b:ℝ) + |ν| + 4
 have hcb:∀(r:ℝ),|r| ≤ (p:ℝ)+(q:ℝ)+(a:ℝ)+(b:ℝ)+4 →
    ‖(r:ℂ)+I*(ν : ℂ)‖≤B:=fun r hr=>by
  calc ‖(r:ℂ)+I*(ν : ℂ)‖
      ≤ ‖(r:ℂ)‖+‖I*(ν : ℂ)‖:=norm_add_le _ _
    _ = |r| + |ν| := by simp[norm_real,norm_eq_abs]
    _ ≤ B:=by dsimp only[B];linarith
 have hm:((p+q-2:ℕ):ℝ)≤(p:ℝ)+(q:ℝ):=by exact_mod_cast Nat.sub_le (p+q) 2
 have hmp:0≤((p+q-2:ℕ):ℝ):=cast_nonneg _;have hap:(0:ℝ)≤a:=cast_nonneg a
 have hbp:(0:ℝ)≤b:=cast_nonneg b;have hpp:(0:ℝ)≤p:=cast_nonneg p;have hqp:(0:ℝ)≤q:=cast_nonneg q
 have hc1:‖bj p q ν a b‖≤B:=by
  simpa[bj] using hcb (((p+q-2:ℕ):ℝ)/2+a+b) (by rw[abs_le];constructor <;> linarith)
 have hc2:‖bf p q ν a b‖≤B:=by
  simpa[bf] using hcb (((p+q-2:ℕ):ℝ)/2+a-b-q+2) (by rw[abs_le];constructor <;> linarith)
 have hc3:‖bh p q ν a b‖≤B:=by
  simpa[bh] using hcb (((p+q-2:ℕ):ℝ)/2+b-a-p+2) (by rw[abs_le];constructor <;> linarith)
 have hc4:‖bk p q ν a b‖≤B:=by
  simpa[bk] using hcb (((p+q-2:ℕ):ℝ)/2-a-b-p-q+4) (by rw[abs_le];constructor <;> linarith)
 have hterm:∀(c:ℂ) (a' b':ℕ),‖c‖≤B →
    ‖c•pa hp hq a' b' (mu hp hq i j a b F)‖≤B*‖pa hp hq a b F‖ :=
  fun c a' b' hc=>by
    rw[norm_smul]
    exact mul_le_mul hc ((np hp hq a' b' _).trans
      (nm hp hq i j a b F)) (norm_nonneg _) (by dsimp only[B];positivity)
 have hif:∀(P:Prop) [Decidable P](v:Ha hp hq),‖v‖≤B*‖pa hp hq a b F‖ →
    ‖if P then(0:Ha hp hq) else v‖≤B*‖pa hp hq a b F‖:=fun P _ v hv=>by
  split_ifs
  · rw[norm_zero];exact mul_nonneg (by dsimp only[B];positivity) (norm_nonneg _)
  · exact hv
 dsimp only[db];have h1:=hterm _ (a+1) (b+1) hc1;have h2:=hif (b=0) _ (hterm _ (a+1) (b-1) hc2)
 have h3:=hif (a=0) _ (hterm _ (a-1) (b+1) hc3);have h4:=hif (a=0∨b=0) _ (hterm _ (a-1) (b-1) hc4)
 have ht1:=norm_add_le (bj p q ν a b•pa hp hq (a+1) (b+1) (mu hp hq i j a b F) +
    (if b=0 then 0 else bf p q ν a b•pa hp hq (a+1) (b-1) (mu hp hq i j a b F)) +
    (if a=0 then 0 else bh p q ν a b•pa hp hq (a-1) (b+1) (mu hp hq i j a b F)))
  (if a=0∨b=0 then 0 else bk p q ν a b•pa hp hq (a-1) (b-1) (mu hp hq i j a b F))
 have ht2:=norm_add_le (bj p q ν a b•pa hp hq (a+1) (b+1) (mu hp hq i j a b F) +
    (if b=0 then 0 else bf p q ν a b•pa hp hq (a+1) (b-1) (mu hp hq i j a b F)))
  (if a=0 then 0 else bh p q ν a b•pa hp hq (a-1) (b+1) (mu hp hq i j a b F))
 have ht3:=norm_add_le (bj p q ν a b•pa hp hq (a+1) (b+1) (mu hp hq i j a b F))
  (if b=0 then 0 else bf p q ν a b•pa hp hq (a+1) (b-1) (mu hp hq i j a b F))
 dsimp only[B] at h1 h2 h3 h4;linarith
private lemma heb {p q a b:ℕ}(hp:1≤p)(hq:1≤q) (h:(p=1∧2≤a)∨(q=1∧2≤b)):Hc hp hq a b=⊥:=by
 by_cases hev:2∣a+b
 · rw[Hc,dif_pos hev,Submodule.span_eq_bot]
   rintro _ ⟨P,Q,hP,hQ,rfl⟩
   rcases h with ⟨rfl,ha⟩ | ⟨rfl,hb⟩
   · have hP0:P=0:=hoe ha hP
     subst hP0;exact me hp hq hev hQ
   · have hQ0:Q=0:=hoe hb hQ
     subst hQ0;exact mz hp hq hev hP
 · simp[Hc,dif_neg hev]
private lemma pp {p q a b:ℕ}(hp:1≤p)(hq:1≤q)
  (h:(p=1∧2≤a)∨(q=1∧2≤b)) (F:Ha hp hq):pa hp hq a b F=0:=by
 have hm:=pt hp hq a b F;rwa[heb hp hq h,mem_bot] at hm
private lemma ch {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (F:Ha hp hq) :
   ((max 0 (cf p a):ℝ):ℂ)•pa hp hq a b F =(cf p a:ℂ)•pa hp hq a b F ∧
   ((max 0 (cf q b):ℝ):ℂ)•pa hp hq a b F =
     (cf q b:ℂ)•pa hp hq a b F:=by
 constructor
 · by_cases h1:p=1∧2≤a
   · simp[pp hp hq (Or.inl h1)]
   · rw[max_eq_right (cu hp h1)]
 · by_cases h2:q=1∧2≤b
   · simp[pp hp hq (Or.inr h2)]
   · rw[max_eq_right (cu hq h2)]
private lemma sw {p q:ℕ}(hp:1≤p)(hq:1≤q)
  (μ : ℕ×ℕ→ℂ) {M:ℝ}(hM:0≤M) (hμ : ∀ ab,‖μ ab‖≤M) (F:Ha hp hq) :
  Summable (fun ab:ℕ×ℕ => μ ab•pa hp hq ab.1 ab.2 F) ∧
    ‖∑' ab:ℕ×ℕ,μ ab•pa hp hq ab.1 ab.2 F‖≤M*‖F‖:=by
 have horth:∀{ab cd:ℕ×ℕ},ab≠cd →inner ℂ (μ ab•pa hp hq ab.1 ab.2 F)
     (μ cd•pa hp hq cd.1 cd.2 F)=0:=fun hne=>by
  rw[iv hp hq,iq hp hq,ho1 hp hq hne (pt _ _ _ _ _) (pt _ _ _ _ _),mul_zero,mul_zero]
 have hsum_sq:∀ s:Finset (ℕ×ℕ),‖∑ ab∈s,μ ab•pa hp hq ab.1 ab.2 F‖^2 =
     ∑ ab∈s,‖μ ab•pa hp hq ab.1 ab.2 F‖^2:=by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty=>simp
  | insert ab s hab ih =>
    rw[sum_insert hab,sum_insert hab]
    have ho:inner ℂ (μ ab•pa hp hq ab.1 ab.2 F)
      (∑ cd∈s,μ cd•pa hp hq cd.1 cd.2 F)=0:=by
     rw[inner_sum]
     exact sum_eq_zero fun cd hcd=>horth fun h=>hab (h▸hcd)
    have hn:=norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho;rw[sq,hn,←sq,←sq,ih]
 have hA:∀ ab,‖μ ab•pa hp hq ab.1 ab.2 F‖^2 ≤
    M^2*‖pa hp hq ab.1 ab.2 F‖^2:=fun ab=>by
  rw[norm_smul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hμ ab) 2) (sq_nonneg _)
 have hss:Summable (fun ab:ℕ×ℕ=>‖μ ab•pa hp hq ab.1 ab.2 F‖^2) :=
  ((s4 hp hq F).mul_left (M^2)).of_nonneg_of_le (fun _=>sq_nonneg _) hA
 have hE:Summable (fun ab:ℕ×ℕ => μ ab•pa hp hq ab.1 ab.2 F):=by
  rw[summable_iff_cauchySeq_finset,Metric.cauchySeq_iff'];intro ε hε
  obtain⟨S0,hS0⟩:=Metric.cauchySeq_iff'.mp hss.hasSum.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
  refine⟨S0,fun S hS => ?_⟩
  classical
  have hsub:∑ ab∈S,μ ab•pa hp hq ab.1 ab.2 F -∑ ab∈S0,μ ab•pa hp hq ab.1 ab.2 F =
     ∑ ab∈S \ S0,μ ab•pa hp hq ab.1 ab.2 F:=(eq_sub_of_add_eq (sum_sdiff hS)).symm
  have hI:∑ ab∈S,‖μ ab•pa hp hq ab.1 ab.2 F‖^2 -∑ ab∈S0,‖μ ab•pa hp hq ab.1 ab.2 F‖^2 =
     ∑ ab∈S \ S0,‖μ ab•pa hp hq ab.1 ab.2 F‖^2:=(eq_sub_of_add_eq (sum_sdiff hS)).symm
  have hlt:=hS0 S hS
  rw[dist_eq,hI,abs_of_nonneg (sum_nonneg fun _ _=>sq_nonneg _), ← hsum_sq] at hlt
  rw[dist_eq_norm,hsub];nlinarith[hlt,norm_nonneg (∑ ab∈S \ S0,μ ab•pa hp hq ab.1 ab.2 F)]
 refine⟨hE,?_⟩
 have hbound:∀ s:Finset (ℕ×ℕ),
    ‖∑ ab∈s,μ ab•pa hp hq ab.1 ab.2 F‖≤M*‖F‖:=fun s=>by
  refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hM (norm_nonneg F)) ?_
  rw[←sq,←sq,hsum_sq,mul_pow]
  exact(sum_le_sum fun ab _=>hA ab).trans (by
   rw[←mul_sum];exact mul_le_mul_of_nonneg_left (b1 hp hq s F) (sq_nonneg M))
 exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hE.hasSum)
  (Eventually.of_forall hbound)
private def md {p q:ℕ}(hp:1≤p)(hq:1≤q) (μ : ℕ×ℕ→ℂ) {M:ℝ}(hM:0≤M) (hμ : ∀ ab,‖μ ab‖≤M) :
  Ha hp hq →L[ℂ] Ha hp hq :=
 LinearMap.mkContinuous
  { toFun:=fun F=>∑' ab:ℕ×ℕ,μ ab•pa hp hq ab.1 ab.2 F
    map_add':=fun F1 F2=>by
     simp only[map_add,smul_add];exact(sw hp hq μ hM hμ F1).1.tsum_add (sw hp hq μ hM hμ F2).1
    map_smul':=fun c F=>by
     simp only[map_smul,smul_comm (μ _),RingHom.id_apply]
     exact(sw hp hq μ hM hμ F).1.tsum_const_smul c }
  M (fun F=>(sw hp hq μ hM hμ F).2)
private lemma pl {p q:ℕ}(hp:1≤p)(hq:1≤q) (μ : ℕ×ℕ→ℂ) {M:ℝ}(hM:0≤M) (hμ : ∀ ab,‖μ ab‖≤M)
  (a b:ℕ) (F:Ha hp hq) :
  pa hp hq a b (md hp hq μ hM hμ F) = μ (a,b)•pa hp hq a b F:=by
 have hs:=((pa hp hq a b).hasSum (sw hp hq μ hM hμ F).1.hasSum)
 refine hs.unique ?_
 have h1:=hasSum_single (f:=fun cd:ℕ×ℕ =>
   pa hp hq a b (μ cd•pa hp hq cd.1 cd.2 F)) (a,b) fun cd hne=>by
  rw[map_smul,pn hp hq hne.symm,smul_zero]
 simpa only[map_smul,p6] using h1
private lemma imr {p q:ℕ}(hp:1≤p)(hq:1≤q) (r:ℕ×ℕ→ℝ) {M:ℝ}(hM:0≤M) (hr:∀ ab,|r ab| ≤ M)
  (F1 F2:Ha hp hq) :
  inner ℂ
   (md hp hq (fun ab=>(r ab:ℂ)) hM (fun ab=>by simpa[norm_real] using hr ab) F1) F2 =
  inner ℂ F1
   (md hp hq (fun ab=>(r ab:ℂ)) hM
    (fun ab=>by simpa[norm_real] using hr ab) F2):=by
 let μ : ℕ×ℕ→ℂ:=fun ab=>(r ab:ℂ)
 have hμ : ∀ ab,‖μ ab‖≤M:=fun ab=>by simpa[μ,norm_real] using hr ab
 have h1:HasSum (fun ab:ℕ×ℕ =>inner ℂ (μ ab•pa hp hq ab.1 ab.2 F1) F2)
   (inner ℂ (md hp hq μ hM hμ F1) F2) :=
  ((sw hp hq μ hM hμ F1).1.hasSum).mapL ((innerSL ℂ).flip F2)
 have h2:HasSum (fun ab:ℕ×ℕ =>inner ℂ F1 (μ ab•pa hp hq ab.1 ab.2 F2))
   (inner ℂ F1 (md hp hq μ hM hμ F2)) :=
  ((sw hp hq μ hM hμ F2).1.hasSum).mapL (innerSL ℂ F1)
 have heq:(fun ab:ℕ×ℕ=>inner ℂ (μ ab•pa hp hq ab.1 ab.2 F1) F2) =
   fun ab=>inner ℂ F1 (μ ab•pa hp hq ab.1 ab.2 F2) :=
  funext fun ab=>by
   simp only[μ,iv hp hq,iq hp hq,conj_ofReal,ia]
 rw[heq] at h1;exact h1.unique h2
private lemma mh {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  (ν : ℝ) (μ : ℕ×ℕ→ℂ) {M:ℝ}(hM:0≤M) (hμ : ∀ ab,‖μ ab‖≤M)
  {k:SOpq p q}(hk:k∈cb p q) (F:Ha hp hq) :
  md hp hq μ hM hμ ((pb hp hq hpq ν).toHom k F) =
   (pb hp hq hpq ν).toHom k (md hp hq μ hM hμ F):=by
 refine sub_eq_zero.mp (ez hp hq fun a b => ?_)
 rw[map_sub,pl,ppc hp hq hpq ν hk,ppc hp hq hpq ν hk,pl,map_smul,sub_self]
private instance instCompactK (p q:ℕ):CompactSpace (cb p q):=isc p q
private instance instMeasK (p q:ℕ):MeasurableSpace (cb p q):=borel (cb p q)
private instance instBorelK (p q:ℕ):BorelSpace (cb p q):=⟨rfl⟩
private def haa (p q:ℕ):Measure (cb p q) :=
 Measure.haarMeasure ⟨⟨univ,isCompact_univ⟩,by rw[interior_univ];exact Set.univ_nonempty⟩
private lemma ish (p q:ℕ):(haa p q).IsHaarMeasure :=Measure.isHaarMeasure_haarMeasure _
private lemma i4 (p q:ℕ):IsProbabilityMeasure (haa p q) :=⟨Measure.haarMeasure_self⟩
private def sm {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  (ν : ℝ) (φ : C(cb p q,ℝ)) (F:Ha hp hq):Ha hp hq :=
 have _:=i4 p q
 let l:Ha hp hq →L[ℂ] ℂ:=LinearMap.mkContinuous
  { toFun:=fun y => ∫ k:cb p q,(φ k:ℂ) *inner ℂ ((pb hp hq hpq ν).toHom k.1 F) y ∂(haa p q)
    map_add':=fun y1 y2=>by
     have hint:∀ z,Integrable (fun k:cb p q=>(φ k:ℂ) *
       inner ℂ ((pb hp hq hpq ν).toHom k.1 F) z) (haa p q):=fun z =>
      ((continuous_ofReal.comp φ.continuous).mul
       (((pb hp hq hpq ν).continuous_apply F).comp continuous_subtype_val |>.inner
        continuous_const)).integrable_of_hasCompactSupport
       ((hcsK _))
     simp_rw[inner_add_right,mul_add];exact integral_add (hint y1) (hint y2)
    map_smul':=fun c y=>by
     simp only[iq hp hq,RingHom.id_apply];simp_rw[mul_left_comm (φ _:ℂ) c]
     exact integral_const_mul c _ }
  (‖φ‖*‖F‖) (fun y=>by
    refine(norm_integral_le_integral_norm _).trans ?_
    have hci:Continuous (fun k:cb p q=>(φ k:ℂ) *
      inner ℂ ((pb hp hq hpq ν).toHom k.1 F) y) :=
     (continuous_ofReal.comp φ.continuous).mul
      ((((pb hp hq hpq ν).continuous_apply F).comp continuous_subtype_val).inner continuous_const)
    refine(integral_mono (hci.norm.integrable_of_hasCompactSupport ((hcsK _)))
     (integrable_const (‖φ‖*‖F‖*‖y‖)) fun k => ?_).trans (by simp)
    rw[norm_mul,norm_real,norm_eq_abs,mul_assoc]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm φ k)
     ((norm_inner_le_norm _ y).trans (by rw[LinearIsometryEquiv.norm_map]))
     (norm_nonneg _) (norm_nonneg φ))
 (InnerProductSpace.toDual ℂ (Ha hp hq)).symm l
private lemma iw {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (φ : C(cb p q,ℝ)) (F y:Ha hp hq) :
  inner ℂ (sm hp hq hpq ν φ F) y =∫ k:cb p q,(φ k:ℂ) *
   inner ℂ ((pb hp hq hpq ν).toHom k.1 F) y ∂(haa p q) :=
 InnerProductSpace.toDual_symm_apply
private lemma ik {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (φ : C(cb p q,ℝ)) (y F:Ha hp hq) :
  inner ℂ y (sm hp hq hpq ν φ F) =∫ k:cb p q,(φ k:ℂ) *
   inner ℂ y ((pb hp hq hpq ν).toHom k.1 F)∂(haa p q):=by
 rw[←inner_conj_symm,iw];change(starRingEnd ℂ) (∫ k,_ ∂(haa p q))=_;rw[←integral_conj]
 exact integral_congr_ae (Eventually.of_forall fun k=>by
  simp[map_mul,conj_ofReal])
private lemma ng {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (φ : C(cb p q,ℝ)) (F:Ha hp hq) :
  ‖sm hp hq hpq ν φ F‖≤‖φ‖*‖F‖:=by
 dsimp only[sm];rw[LinearIsometryEquiv.norm_map]
 exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg φ) (norm_nonneg F)) _
private lemma sme {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (φ1 φ2:C(cb p q,ℝ)) (F:Ha hp hq) :
  sm hp hq hpq ν φ1 F-sm hp hq hpq ν φ2 F=sm hp hq hpq ν (φ1 - φ2) F:=by
 have _:=i4 p q
 refine ext_inner_right ℂ fun y => ?_
 have hint:∀ ψ : C(cb p q,ℝ),Integrable (fun k:cb p q=>(ψ k:ℂ) *
   inner ℂ ((pb hp hq hpq ν).toHom k.1 F) y) (haa p q):=fun ψ =>
  ((continuous_ofReal.comp ψ.continuous).mul
   (((pb hp hq hpq ν).continuous_apply F).comp continuous_subtype_val |>.inner
    continuous_const)).integrable_of_hasCompactSupport ((hcsK _))
 rw[inner_sub_left,iw,iw,iw, ← integral_sub (hint φ1) (hint φ2)]
 exact integral_congr_ae (Eventually.of_forall fun k=>by
  simp[ContinuousMap.sub_apply,sub_mul])
private lemma ssf {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (c:ℝ) (φ : C(cb p q,ℝ)) (F:Ha hp hq) :
  (c:ℝ)•sm hp hq hpq ν φ F=sm hp hq hpq ν (c • φ) F:=by
 refine ext_inner_left ℂ fun y => ?_
 rw[is0 hp hq,ik,ik,←integral_const_mul]
 exact integral_congr_ae (Eventually.of_forall fun k=>by
  simp[ContinuousMap.smul_apply,mul_assoc])
private def sk {p q:ℕ}(hp:1≤p)(hq:1≤q)
  (hpq:3≤p+q) (ν : ℝ) (φ : C(cb p q,ℝ)) (F:Ha hp hq):Ha hp hq :=
 have _:=i4 p q
 ((InnerProductSpace.toDual ℂ (Ha hp hq)).symm)<|LinearMap.mkContinuous
  { toFun:=fun y=>∫ k:cb p q,(φ k:ℂ) *inner ℂ ((pb hp hq hpq ν).toHom k.1⁻¹ F) y ∂(haa p q)
    map_add':=fun y1 y2=>by
      have hint:∀ z,Integrable (fun k:cb p q=>(φ k:ℂ) *
          inner ℂ ((pb hp hq hpq ν).toHom k.1⁻¹ F) z) (haa p q) :=
        fun z=>((continuous_ofReal.comp φ.continuous).mul
          ((((pb hp hq hpq ν).continuous_apply F).comp
           (continuous_inv.comp continuous_subtype_val)).inner continuous_const))
          |>.integrable_of_hasCompactSupport ((hcsK _))
      simp_rw[inner_add_right,mul_add];exact integral_add (hint y1) (hint y2)
    map_smul':=fun c y=>by
      simp only[iq hp hq,RingHom.id_apply];simp_rw[←mul_assoc,mul_comm (φ _:ℂ) c,mul_assoc]
      exact integral_const_mul c _ }
  (‖φ‖*‖F‖) (fun y=>by
    refine(norm_integral_le_integral_norm _).trans ?_
    have hci:Continuous (fun k:cb p q=>(φ k:ℂ) *
        inner ℂ ((pb hp hq hpq ν).toHom k.1⁻¹ F) y) :=
      (continuous_ofReal.comp φ.continuous).mul ((((pb hp hq hpq ν).continuous_apply F).comp
          (continuous_inv.comp continuous_subtype_val)).inner continuous_const)
    refine(integral_mono (hci.norm.integrable_of_hasCompactSupport ((hcsK _)))
      (integrable_const (‖φ‖*‖F‖*‖y‖)) fun k => ?_).trans (by simp)
    dsimp only;rw[norm_mul,norm_real]
    calc ‖φ k‖*‖inner ℂ ((pb hp hq hpq ν).toHom k.1⁻¹ F) y‖
        ≤ ‖φ‖*(‖(pb hp hq hpq ν).toHom k.1⁻¹ F‖*‖y‖) :=
          mul_le_mul (ContinuousMap.norm_coe_le_norm φ k) (norm_inner_le_norm _ _)
           (norm_nonneg _) (norm_nonneg φ)
      _ = ‖φ‖*‖F‖*‖y‖:=by rw[LinearIsometryEquiv.norm_map];ring)
private lemma ir {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (φ : C(cb p q,ℝ)) (F y:Ha hp hq) :
  inner ℂ (sk hp hq hpq ν φ F) y =∫ k:cb p q,(φ k:ℂ) *
   inner ℂ ((pb hp hq hpq ν).toHom k.1⁻¹ F) y ∂(haa p q):=by
 exact InnerProductSpace.toDual_symm_apply
private lemma isa {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (φ : C(cb p q,ℝ)) (x y:Ha hp hq) :
  inner ℂ x (sm hp hq hpq ν φ y) =
   inner ℂ (sk hp hq hpq ν φ x) y:=by
 rw[ik,ir]
 refine integral_congr_ae (Eventually.of_forall fun k => ?_)
 dsimp only;congr 1
 have h1:=((pb hp hq hpq ν).toHom k.1⁻¹).inner_map_map x ((pb hp hq hpq ν).toHom k.1 y)
 have h2:(pb hp hq hpq ν).toHom k.1⁻¹ ((pb hp hq hpq ν).toHom k.1 y)=y:=by
  change((pb hp hq hpq ν).toHom k.1⁻¹ * (pb hp hq hpq ν).toHom k.1) y=y
  rw[←map_mul,inv_mul_cancel,map_one];rfl
 rw[h2] at h1;exact h1.symm
private lemma st {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  (ν : ℝ) {W:Submodule ℂ (Ha hp hq)}(hWc:IsClosed (W:Set (Ha hp hq)))
  (hWinv:∀ g,∀ w∈W,(pb hp hq hpq ν).toHom g w∈W)
  (φ : C(cb p q,ℝ)) {w:Ha hp hq}(hw:w∈W) :
  sk hp hq hpq ν φ w∈W:=by
 have _:CompleteSpace W:=hWc.completeSpace_coe;rw[←W.orthogonal_orthogonal]
 refine(mem_orthogonal' Wᗮ _).mpr fun u hu => ?_
 rw[ir]
 refine(integral_congr_ae (Eventually.of_forall fun k => ?_)).trans (integral_zero _ _)
 have h0:inner ℂ ((pb hp hq hpq ν).toHom k.1⁻¹ w) u=0:=by
  rw[←inner_conj_symm,(mem_orthogonal' W u).mp hu _ (hWinv k.1⁻¹ w hw),map_zero]
 change(φ k:ℂ)*inner ℂ ((pb hp hq hpq ν).toHom k.1⁻¹ w) u=0;rw[h0,mul_zero]
private lemma scc {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (T:Ha hp hq →L[ℂ] Ha hp hq)
  (hTsym:∀ x y,inner ℂ (T x) y=inner ℂ x (T y))
  (hTK:∀ k∈cb p q,∀ x,T ((pb hp hq hpq ν).toHom k x)=(pb hp hq hpq ν).toHom k (T x))
  (φ : C(cb p q,ℝ)) (F:Ha hp hq) :
  T (sk hp hq hpq ν φ F)=sk hp hq hpq ν φ (T F):=by
 refine ext_inner_right ℂ fun y => ?_
 rw[hTsym,ir,ir]
 exact integral_congr_ae (Eventually.of_forall fun k=>by
  dsimp only;rw[←hTsym,hTK k.1⁻¹ (Subgroup.inv_mem _ k.2)])
private lemma sl {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  (ν : ℝ) {W:Submodule ℂ (Ha hp hq)}(hWc:IsClosed (W:Set (Ha hp hq)))
  (hWinv:∀ g,∀ w∈W,(pb hp hq hpq ν).toHom g w∈W)
  (φ : C(cb p q,ℝ)) {w:Ha hp hq}(hw:w∈W) :
  sm hp hq hpq ν φ w∈W:=by
 have _:CompleteSpace W:=hWc.completeSpace_coe;rw[←W.orthogonal_orthogonal];intro y hy;rw[ik]
 have h0:∀ k:cb p q,
   inner ℂ y ((pb hp hq hpq ν).toHom k.1 w)=0:=fun k =>
  (mem_orthogonal' W y).mp hy _ (hWinv k.1 w hw)
 simp[h0]
private lemma ps0 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  (ν : ℝ) (g0:cb p q) (φ : C(cb p q,ℝ)) (F:Ha hp hq) :
  (pb hp hq hpq ν).toHom g0.1 (sm hp hq hpq ν φ F) =
   sm hp hq hpq ν ⟨fun k => φ (g0⁻¹ * k),
    φ.continuous.comp (continuous_const.mul continuous_id)⟩ F:=by
 have _:=ish p q
 refine ext_inner_left ℂ fun y => ?_
 have hA:∀ u,inner ℂ y ((pb hp hq hpq ν).toHom g0.1 u) =
   inner ℂ ((pb hp hq hpq ν).toHom g0.1⁻¹ y) u:=fun u=>by
  have h1:=((pb hp hq hpq ν).toHom g0.1⁻¹).inner_map_map y ((pb hp hq hpq ν).toHom g0.1 u)
  have h2:(pb hp hq hpq ν).toHom g0.1⁻¹ ((pb hp hq hpq ν).toHom g0.1 u)=u:=by
   change((pb hp hq hpq ν).toHom g0.1⁻¹ * (pb hp hq hpq ν).toHom g0.1) u=u
   rw[←map_mul,inv_mul_cancel,map_one];rfl
  rw[h2] at h1;exact h1.symm
 rw[hA,ik,ik]
 let ψ : cb p q→ℂ:=fun k=>(φ (g0⁻¹ * k):ℂ) *inner ℂ y ((pb hp hq hpq ν).toHom k.1 F)
 have hml:=integral_mul_left_eq_self (μ := haa p q) ψ g0
 refine(integral_congr_ae (Eventually.of_forall fun k => ?_)).trans hml
 dsimp only[ψ]
 have hm:(pb hp hq hpq ν).toHom g0.1 ((pb hp hq hpq ν).toHom k.1 F) =
   (pb hp hq hpq ν).toHom (g0*k).1 F:=by
  change((pb hp hq hpq ν).toHom g0.1*(pb hp hq hpq ν).toHom k.1) F=_;rw[←map_mul];rfl
 rw[inv_mul_cancel_left,←hA,hm]
private def Ia (p q:ℕ) (φ : C(cb p q,ℝ)):Prop :=∃ Φ : (Fin p⊕Fin q→Fin p⊕Fin q→ℝ)→ℝ,
 ContDiff ℝ (⊤:ℕ∞) Φ ∧ ∀ k:cb p q,φ k = Φ k.1.1.1
private lemma c1 (p q:ℕ) : Continuous (fun k:cb p q=>(k.1.1.1:Fin p⊕Fin q→Fin p⊕Fin q→ℝ)) :=
 Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
private lemma su {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
   (ν : ℝ) {X:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ}(hX:X∈sopq p q)
   (hXK:∀ t:ℝ,ex X hX t∈cb p q)
   {φ : C(cb p q,ℝ)} (hφ : Ia p q φ) :
   ∃(φ1:C(cb p q,ℝ)),Ia p q φ1 ∧∀ F:Ha hp hq,HDW p q (pb hp hq hpq ν) [X]
       (sm hp hq hpq ν φ F) (sm hp hq hpq ν φ1 F):=by
 obtain⟨Φ,hΦ,hφeq⟩:=hφ;let E:=Fin p⊕Fin q→Fin p⊕Fin q→ℝ
 let hA:ℝ×E→E:=fun tM r s => ∑ u,NormedSpace.exp ((-tM.1)•X) r u*tM.2 u s
 have hE:ContDiff ℝ (⊤:ℕ∞) hA :=
   contDiff_pi.mpr fun r=>contDiff_pi.mpr fun s =>
     ContDiff.sum fun u _ =>((cn X r u).comp contDiff_fst.neg).mul
         (((contDiff_apply ℝ ℝ s).comp (contDiff_apply ℝ _ u)).comp contDiff_snd)
 let Ψ : ℝ×E→ℝ:=fun tM => Φ (hA tM)
 have hΨ : ContDiff ℝ (⊤:ℕ∞) Ψ := hΦ.comp hE;let e1:ℝ×E:=(1,0)
 let Ψ₁:ℝ×E→ℝ:=fun tM=>fderiv ℝ Ψ tM e1
 let Ψ₂:ℝ×E→ℝ:=fun tM=>fderiv ℝ Ψ₁ tM e1
 have hΨ₁:ContDiff ℝ (⊤:ℕ∞) Ψ₁:=(hΨ.fderiv_right (by simp)).clm_apply contDiff_const
 have hΨ₂:ContDiff ℝ (⊤:ℕ∞) Ψ₂:=(hΨ₁.fderiv_right (by simp)).clm_apply contDiff_const
 have hΨ_d:∀(t:ℝ) (M:E),HasDerivAt (fun τ => Ψ (τ,M)) (Ψ₁ (t,M)) t:=fun t M=>by
   have hd:=((hΨ.differentiable (by simp) (t,M)).hasFDerivAt.comp t
     ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t M).hasFDerivAt)).hasDerivAt
   have heq:((fderiv ℝ Ψ (t,M)).comp ((ContinuousLinearMap.toSpanSingleton ℝ (1:ℝ)).prod
     (ContinuousLinearMap.toSpanSingleton ℝ (0:E)))) 1 = Ψ₁ (t,M):=by simp[Ψ₁,e1]
   exact heq▸hd
 have hΨ₁_d:∀(t:ℝ) (M:E),HasDerivAt (fun τ => Ψ₁ (τ,M)) (Ψ₂ (t,M)) t:=fun t M=>by
   have hd:=((hΨ₁.differentiable (by simp) (t,M)).hasFDerivAt.comp t
     ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t M).hasFDerivAt)).hasDerivAt
   have heq:((fderiv ℝ Ψ₁ (t,M)).comp ((ContinuousLinearMap.toSpanSingleton ℝ (1:ℝ)).prod
     (ContinuousLinearMap.toSpanSingleton ℝ (0:E)))) 1 = Ψ₂ (t,M):=by simp[Ψ₂,e1]
   exact heq▸hd
 let Φ₁:E→ℝ:=fun M => Ψ₁ (0,M)
 have hΦ₁:ContDiff ℝ (⊤:ℕ∞) Φ₁:=hΨ₁.comp (contDiff_const.prodMk contDiff_id)
 let φ1:C(cb p q,ℝ):=⟨fun k => Φ₁ k.1.1.1,hΦ₁.continuous.comp (c1 p q)⟩
 refine⟨φ1,⟨Φ₁,hΦ₁,fun _=>rfl⟩,fun F => .cons X [] _ _ _ (.nil _) fun γ hγ => ?_⟩
 simp_rw[i3 hX hγ]
 have hcΨ₂:Continuous (fun tk:ℝ×cb p q => Ψ₂ (tk.1,tk.2.1.1.1)) :=
   hΨ₂.continuous.comp (continuous_fst.prodMk ((c1 p q).comp continuous_snd))
 obtain⟨B,hB⟩:=(isCompact_Icc.prod (isCompact_univ:IsCompact (univ:Set (cb p q))))
   |>.exists_bound_of_continuousOn hcΨ₂.continuousOn
 let B':ℝ:=max B 0;have hI:0≤B':=le_max_right B 0
 have hB':∀ t∈Icc (-1:ℝ) 1,∀ k:cb p q,|Ψ₂ (t,k.1.1.1)| ≤ B' :=
   fun t ht k=>(norm_eq_abs _▸hB (t,k) ⟨ht,Set.mem_univ k⟩).trans (le_max_left B 0)
 have hΨ_val:∀(t:ℝ) (k:cb p q),
     φ (⟨ex X hX t,hXK t⟩⁻¹ * k) = Ψ (t,k.1.1.1):=fun t k=>by
   rw[hφeq]
   have hm:((ex X hX t)⁻¹.1.1*k.1.1.1)=hA (t,k.1.1.1):=by
     rw[en0,ei];rfl
   exact congrArg Φ hm
 refine hasDerivAt_iff_tendsto_slope_zero.mpr (Metric.tendsto_nhds.mpr fun ε hε => ?_)
 let D:ℝ:=(B'+1)*(‖F‖+1)
 have hDp:0<D:=by positivity
 refine eventually_nhdsWithin_iff.mpr <|
   eventually_nhds_iff.mpr ⟨min 1 (ε / D),lt_min one_pos (div_pos hε hDp),?_⟩
 intro t ht hne;have ht_ne:t≠0:=hne;rw[dist_eq,sub_zero] at ht
 have ht1 : |t| ≤ 1:=(lt_of_lt_of_le ht (min_le_left _ _)).le
 have htd : |t| < ε / D:=lt_of_lt_of_le ht (min_le_right _ _);let g0:cb p q:=⟨ex X hX t,hXK t⟩
 let φt:C(cb p q,ℝ):=⟨fun k => φ (g0⁻¹ * k),φ.continuous.comp (continuous_const.mul continuous_id)⟩
 have hsup:‖t⁻¹ • (φt - φ) - φ1‖≤B' * |t| :=
   (ContinuousMap.norm_le _ (mul_nonneg hI (abs_nonneg t))).mpr fun k=>by
     have hlip:∀ s∈Set.uIcc 0 t,|Ψ₁ (s,k.1.1.1) - Ψ₁ (0,k.1.1.1)| ≤ B' * |t| :=
       fun s hs=>by
         have hsa : |s| ≤ |t| := by
           rcases Set.mem_uIcc.mp hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
           · rw[abs_of_nonneg h1,abs_of_nonneg (h1.trans h2)];exact h2
           · rw[abs_of_nonpos h2,abs_of_nonpos (h1.trans h2)];linarith
         have hstep : |Ψ₁ (s,k.1.1.1) - Ψ₁ (0,k.1.1.1)| ≤ B' * |s| := by
           rcases le_total 0 s with h0 | h0
           · simpa[norm_eq_abs,abs_of_nonneg h0] using
              Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=Icc 0 s)
               (fun τ _=>(hΨ₁_d τ k.1.1.1).hasDerivWithinAt)
               (fun τ hτ => by
                rw[norm_eq_abs]
                exact hB' τ ⟨by linarith[hτ.1],
                 hτ.2.trans ((le_abs_self s).trans (hsa.trans ht1))⟩ k)
               (convex_Icc 0 s) (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0)
           · have hbd:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=Icc s 0)
              (fun τ _=>(hΨ₁_d τ k.1.1.1).hasDerivWithinAt)
              (fun τ hτ => by
               rw[norm_eq_abs];have hsn : -1≤s:=(abs_le.mp (hsa.trans ht1)).1
               exact hB' τ ⟨hsn.trans hτ.1,hτ.2.trans (by norm_num)⟩ k)
              (convex_Icc s 0) (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0)
             rw[norm_sub_rev] at hbd;simpa[norm_eq_abs,abs_of_nonpos h0] using hbd
         exact hstep.trans (mul_le_mul_of_nonneg_left hsa hI)
     have hsd:∀ τ : ℝ,HasDerivAt (fun u => Ψ (u,k.1.1.1)-u * Ψ₁ (0,k.1.1.1))
         (Ψ₁ (τ,k.1.1.1) - Ψ₁ (0,k.1.1.1)) τ := fun τ =>
       ((hΨ_d τ k.1.1.1).sub ((hasDerivAt_id τ).mul_const (Ψ₁ (0,k.1.1.1)))).congr_deriv (by simp)
     have hT : |Ψ (t,k.1.1.1)-t * Ψ₁ (0,k.1.1.1) - Ψ (0,k.1.1.1)| ≤
         (B' * |t|) * |t| := by
       rcases le_total 0 t with h0 | h0
       · simpa[norm_eq_abs,abs_of_nonneg h0] using
           Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=Icc 0 t)
             (fun τ _=>(hsd τ).hasDerivWithinAt)
             (fun τ hτ => by rw[norm_eq_abs];simpa only[abs_of_nonneg h0] using hlip τ (by
               rwa[uIcc_of_le h0]))
             (convex_Icc 0 t) (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0)
       · have hbd:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=Icc t 0)
           (fun τ _=>(hsd τ).hasDerivWithinAt)
           (fun τ hτ => by rw[norm_eq_abs];exact(hlip τ (by rwa[uIcc_of_ge h0])).trans (le_of_eq
             (by rw[abs_of_nonpos h0,mul_neg])))
           (convex_Icc t 0) (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0)
         rw[norm_sub_rev] at hbd;simpa[norm_eq_abs,abs_of_nonpos h0] using hbd
     have hΨ0 : φ k = Ψ (0,k.1.1.1):=by
       have h0:=hΨ_val 0 k;have hg1:(⟨ex X hX 0,hXK 0⟩:cb p q)=1:=Subtype.ext (eb hX)
       simpa only[hg1,inv_one,one_mul] using h0
     have hta:0 < |t| := abs_pos.mpr ht_ne
     change |t⁻¹ * (φ (g0⁻¹ * k) - φ k) - Ψ₁ (0,k.1.1.1)| ≤ B' * |t|
     rw[hΨ_val t k,hΨ0,show t⁻¹ * (Ψ (t,k.1.1.1) - Ψ (0,k.1.1.1)) - Ψ₁ (0,k.1.1.1) =
         t⁻¹ * (Ψ (t,k.1.1.1)-t * Ψ₁ (0,k.1.1.1) - Ψ (0,k.1.1.1)) by
       field_simp [ht_ne];ring,abs_mul,abs_inv]
     calc |t|⁻¹ * |Ψ (t,k.1.1.1)-t * Ψ₁ (0,k.1.1.1) - Ψ (0,k.1.1.1)|
         ≤ |t|⁻¹ * ((B' * |t|) * |t|):=mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hta.le)
       _ = B' * |t| := by field_simp [hta.ne']
 rw[dist_eq_norm,zero_add,eb hX,map_one]
 change ‖t⁻¹ • ((pb hp hq hpq ν).toHom g0.1 (sm hp hq hpq ν φ F) -
   sm hp hq hpq ν φ F)-sm hp hq hpq ν φ1 F‖ < ε
 rw[ps0,sme,ssf,sme]
 calc ‖sm hp hq hpq ν (t⁻¹ • (φt - φ) - φ1) F‖
     ≤ ‖t⁻¹ • (φt - φ) - φ1‖*‖F‖:=ng _ _ _ _ _ _
   _ ≤ (B' * |t|)*‖F‖:=mul_le_mul_of_nonneg_right hsup (norm_nonneg F)
   _ ≤ D * |t| := by
       dsimp only[D];nlinarith[abs_nonneg t,hI,norm_nonneg F]
   _ < D*(ε / D):=mul_lt_mul_of_pos_left htd hDp
   _ = ε := mul_div_cancel₀ ε hDp.ne'
private def gd (p q:ℕ) (ε : ℝ):C(cb p q,ℝ) :=
 ⟨fun k=>Real.exp (-(∑ r:Fin p⊕Fin q,∑ s:Fin p⊕Fin q,
   (k.1.1.1 r s-(1:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ) r s)^2) / ε),
  continuous_exp.comp (((continuous_finsetSum _ fun r _ =>
   continuous_finsetSum _ fun s _ =>
    ((((continuous_apply s).comp (continuous_apply r)).comp (c1 p q)).sub
     continuous_const).pow 2).neg).div_const ε)⟩
private lemma iss (p q:ℕ) (ε : ℝ):Ia p q (gd p q ε) :=
 ⟨fun M=>Real.exp (-(∑ r:Fin p⊕Fin q,∑ s:Fin p⊕Fin q,
   (M r s-(1:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ) r s)^2) / ε),
  Real.contDiff_exp.comp (((ContDiff.sum fun r _=>ContDiff.sum fun s _ =>
   (((contDiff_apply ℝ ℝ s).comp (contDiff_apply ℝ _ r)).sub contDiff_const).pow 2).neg).mul
   contDiff_const|>fun h=>by simpa only[div_eq_mul_inv] using h),
  fun _=>rfl⟩
private lemma ezo {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) {F:Ha hp hq}
  (h:∀ ε : ℝ,0 < ε → sm hp hq hpq ν (gd p q ε) F=0):F=0:=by
 have _:=ish p q;have _:=i4 p q
 by_contra hne
 have hFp:0<‖F‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hne)
 let dK:cb p q→ℝ:=fun k=>∑ r:Fin p⊕Fin q,∑ s:Fin p⊕Fin q,
  (k.1.1.1 r s-(1:Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ) r s)^2
 have z2:Continuous dK:=continuous_finsetSum _ fun r _ =>
  continuous_finsetSum _ fun s _ =>
    ((((continuous_apply s).comp (continuous_apply r)).comp (c1 p q)).sub continuous_const).pow 2
 have z0:∀ k:cb p q,k≠1→0<dK k:=fun k hk=>by
  by_contra hle
  have h0:dK k=0:=le_antisymm (le_of_not_gt hle)
    (sum_nonneg fun r _=>sum_nonneg fun s _=>sq_nonneg _)
  have ze:∀ r s,k.1.1.1 r s=(1:Matrix _ _ ℝ) r s:=fun r s=>by
    have hr:=(Finset.sum_eq_zero_iff_of_nonneg fun r' _ =>
      sum_nonneg fun s' _=>sq_nonneg _).mp h0 r (mem_univ r)
    have hs:=(Finset.sum_eq_zero_iff_of_nonneg fun s' _=>sq_nonneg _).mp hr s (mem_univ s)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  exact hk (Subtype.ext (Subtype.ext (Units.ext (Matrix.ext ze))))
 let ip:cb p q→ℝ:=fun k =>(inner ℂ F ((pb hp hq hpq ν).toHom k.1 F)).re
 have z3:Continuous ip:=Complex.continuous_re.comp
  (continuous_const.inner (((pb hp hq hpq ν).continuous_apply F).comp continuous_subtype_val))
 have zd:ip 1=‖F‖^2:=by
  change(inner ℂ F ((pb hp hq hpq ν).toHom 1 F)).re=_;rw[map_one];change(inner ℂ F F).re=_
  rw[isr hp hq]
 let V:Set (cb p q):={k | ‖F‖^2/2 < ip k}
 have hVo:IsOpen V:=isOpen_lt continuous_const z3
 have h1V:(1:cb p q)∈V:=by change ‖F‖^2/2 < ip 1;rw[zd];linarith
 have hδ_ex:∃ δ : ℝ,0 < δ ∧ ∀ k∈Vᶜ,δ ≤ dK k:=by
  by_cases hne_c:Vᶜ.Nonempty
  · obtain⟨k0,hk₀,hmin⟩:=hVo.isClosed_compl.isCompact.exists_isMinOn hne_c z2.continuousOn
    exact⟨dK k0,z0 k0 fun h1=>hk₀ (h1▸h1V),fun k hk=>hmin hk⟩
  · exact⟨1,one_pos,fun k hk=>absurd ⟨k,hk⟩ hne_c⟩
 obtain⟨δ,hδ,hVc⟩:=hδ_ex
 let V1:Set (cb p q):={k | dK k < δ / 2}
 have hV₁o:IsOpen V1:=isOpen_lt z2 continuous_const
 have zc:(1:cb p q)∈V1:=by
  change dK 1 < δ / 2
  have:dK 1=0:=by simp[dK]
  rw[this];linarith
 have hV₁sub:V1⊆V:=fun k hk=>by
  by_contra hnk
  have:=hVc k hnk
  change dK k < δ / 2 at hk;linarith
 have z9:0<(haa p q).real V1 :=
  ENNReal.toReal_pos (hV₁o.measure_ne_zero (haa p q) ⟨1,zc⟩) (measure_ne_top _ _)
 let m1:=(haa p q).real V1;let ε : ℝ := δ / (2*(max 1 (log (4/m1)+1)))
 have hε : 0 < ε := by
  refine div_pos hδ (mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_left _ _)))
 have za:Real.exp (-(δ / (2 * ε)))<m1/2:=by
  have hlog:log (4/m1) < δ / (2 * ε):=by
    have heq : δ / (2 * ε)=max 1 (log (4/m1)+1):=by
      dsimp only[ε];field_simp [hδ.ne']
    rw[heq];linarith[le_max_right (1:ℝ) (log (4/m1)+1)]
  have hexp:Real.exp (-(δ / (2 * ε)))<Real.exp (-log (4/m1)) :=Real.exp_lt_exp.mpr (by linarith)
  rw[exp_neg (log (4/m1)),exp_log (div_pos (by norm_num) z9),inv_div] at hexp
  linarith
 have hI:∫ k,gd p q ε k*ip k ∂(haa p q)=0:=by
  have h0:=congrArg Complex.re (ik hp hq hpq ν (gd p q ε) F F);rw[h ε hε,i6 hp hq,zero_re] at h0
  have z4:Integrable (fun k:cb p q=>(gd p q ε k:ℂ) *
      inner ℂ F ((pb hp hq hpq ν).toHom k.1 F)) (haa p q) :=
    ((continuous_ofReal.comp (gd p q ε).continuous).mul
      (continuous_const.inner (((pb hp hq hpq ν).continuous_apply F).comp
       continuous_subtype_val))).integrable_of_hasCompactSupport
      ((hcsK _))
  have z1:=reCLM.integral_comp_comm z4
  change ∫ k,((gd p q ε k:ℂ) *inner ℂ F ((pb hp hq hpq ν).toHom k.1 F)).re ∂(haa p q) =
    (∫ k,(gd p q ε k:ℂ) *inner ℂ F ((pb hp hq hpq ν).toHom k.1 F)∂(haa p q)).re at z1
  rw[←z1] at h0
  refine(integral_congr_ae (Eventually.of_forall fun k => ?_)).trans h0.symm
  simp[ip,mul_re]
 let a:ℝ:=Real.exp (-(δ / (2 * ε)));have hap:0<a:=exp_pos _
 let f:cb p q→ℝ:=fun k=>gd p q ε k*ip k
 let g:cb p q→ℝ :=V1.indicator (fun _=>a*(‖F‖^2/2))+Vᶜ.indicator (fun _=>-(a^2*‖F‖^2))
 have hle:∀ k,g k≤f k:=fun k=>by
  have hA:0<gd p q ε k:=exp_pos _
  by_cases hk1:k∈V1
  · have hkV:k∈V:=hV₁sub hk1
    have hT:k∉Vᶜ := fun hc=>hc hkV
    simp only[g,Pi.add_apply,indicator_of_mem hk1,indicator_of_notMem hT,add_zero]
    have hZ:a≤gd p q ε k:=Real.exp_le_exp.mpr<|by
      have hlt:dK k < δ / 2:=hk1
      have:dK k / ε ≤ δ / (2 * ε):=by
       rw[show δ / (2 * ε)=(δ / 2) / ε by ring]
       exact div_le_div_of_nonneg_right hlt.le hε.le
      simpa only[neg_div] using neg_le_neg this
    exact mul_le_mul hZ (le_of_lt hkV) (by positivity) hA.le
  · by_cases hkV:k∈V
    · have hT:k∉Vᶜ := fun hc=>hc hkV
      simp only[g,Pi.add_apply,indicator_of_notMem hk1,indicator_of_notMem hT,add_zero]
      exact mul_nonneg hA.le (by linarith[show ‖F‖^2/2 < ip k from hkV])
    · have zb:k∈Vᶜ := hkV
      simp only[g,Pi.add_apply,indicator_of_notMem hk1,indicator_of_mem zb,zero_add]
      have hW:gd p q ε k≤a^2:=by
       rw[sq,←exp_add]
       refine Real.exp_le_exp.mpr ?_
       have hge : δ ≤ dK k:=hVc k zb
       have : δ / ε ≤ dK k / ε := div_le_div_of_nonneg_right hge hε.le
       have heq : -(δ / (2 * ε)) + -(δ / (2 * ε)) = -(δ / ε):=by ring
       rw[heq,neg_div];linarith
      have z6 : -‖F‖^2 ≤ ip k:=by
       have hcs : |ip k| ≤ ‖F‖^2 :=(Complex.abs_re_le_norm _).trans ((norm_inner_le_norm F _).trans
        (by rw[LinearIsometryEquiv.norm_map,sq]))
       linarith[(abs_le.mp hcs).1]
      nlinarith[hW,z6,hA,hFp]
 have z5:Integrable g (haa p q) :=((integrable_const _).indicator hV₁o.measurableSet).add
    ((integrable_const _).indicator hVo.isClosed_compl.measurableSet)
 have z7:Integrable f (haa p q) :=((gd p q ε).continuous.mul z3).integrable_of_hasCompactSupport
    ((hcsK _))
 have hE:=integral_mono z5 z7 hle
 change ∫ k,(V1.indicator (fun _=>a*(‖F‖^2/2)) k +
  Vᶜ.indicator (fun _=>-(a^2*‖F‖^2)) k)∂(haa p q)≤_ at hE
 rw[hI,integral_add ((integrable_const _).indicator hV₁o.measurableSet)
    ((integrable_const _).indicator hVo.isClosed_compl.measurableSet),
  integral_indicator_const _ hV₁o.measurableSet,
  integral_indicator_const _ hVo.isClosed_compl.measurableSet,
  smul_eq_mul,smul_eq_mul] at hE
 have z8:(haa p q).real Vᶜ ≤ 1:=by
  exact(measureReal_mono (subset_univ Vᶜ)).trans (by simp)
 have hprod_le:(haa p q).real Vᶜ * (a^2*‖F‖^2)≤a^2*‖F‖^2 :=mul_le_of_le_one_left (by positivity) z8
 have hpos_g:0<m1*(a*(‖F‖^2/2))-a^2*‖F‖^2:=by
  have heq:m1*(a*(‖F‖^2/2))-a^2*‖F‖^2 =
      (a*‖F‖^2)*(m1/2-a):=by ring
  rw[heq];exact mul_pos (mul_pos hap hFp) (sub_pos.mpr za)
 linarith
private lemma ry (p q:ℕ) (i₁ i₂:Fin p)(t:ℝ) : ex (ro p q i₁ i₂) (rm p q i₁ i₂) t∈cb p q:=by
 intro i j;rw[ei,ere]
 unfold rg ro
 by_cases h:i₁=i₂ <;> simp[h,Matrix.single]
private lemma rz (p q:ℕ)(j1 j2:Fin q)(t:ℝ) : ex (rc p q j1 j2) (ra p q j1 j2) t∈cb p q:=by
 intro i j;rw[ei,er0]
 unfold rh rc
 by_cases h:j1=j2 <;> simp[h,Matrix.single]
private def r7 {p q:ℕ}(hp:1≤p)(hq:1≤q) : Ha hp hq →L[ℂ] Ha hp hq :=
 md hp hq (fun ab=>(((1+max 0 (cf p ab.1))⁻¹ : ℝ):ℂ)) zero_le_one fun ab=>by
  rw[norm_real,norm_eq_abs,abs_of_pos (inv_pos.mpr (by positivity))]
  exact inv_le_one_of_one_le₀ (by linarith[le_max_left (0:ℝ) (cf p ab.1)])
private def r8 {p q:ℕ}(hp:1≤p)(hq:1≤q) : Ha hp hq →L[ℂ] Ha hp hq :=
 md hp hq (fun ab=>(((1+max 0 (cf q ab.2))⁻¹ : ℝ):ℂ)) zero_le_one fun ab=>by
  rw[norm_real,norm_eq_abs,abs_of_pos (inv_pos.mpr (by positivity))]
  exact inv_le_one_of_one_le₀ (by linarith[le_max_left (0:ℝ) (cf q ab.2)])
private lemma rk {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  (ν : ℝ) {ι : Type}[Fintype ι](rot : ι → ι → Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ)
  (hrot_so:∀ i₁ i₂,rot i₁ i₂∈sopq p q)
  (hrot_K:∀ i₁ i₂ t,ex (rot i₁ i₂) (hrot_so i₁ i₂) t∈cb p q)
  (eig:ℕ×ℕ→ℝ)
  (heig:∀{u:Ha hp hq} {u₁ u₂ : ι → ι → Ha hp hq},
   (∀ i₁ i₂,HDW p q (pb hp hq hpq ν) [rot i₁ i₂] u (u₁ i₁ i₂) ∧
     HDW p q (pb hp hq hpq ν) [rot i₁ i₂] (u₁ i₁ i₂) (u₂ i₁ i₂)) →
   ∀ a b (G:Ha hp hq),G∈Hc hp hq a b →inner ℂ G ((-(1/2:ℂ)) • ∑ i₁,∑ i₂,u₂ i₁ i₂) =
       (eig (a,b):ℂ)*inner ℂ G u)
  (hmax:∀ a b (F:Ha hp hq),((max 0 (eig (a,b)):ℝ):ℂ)•pa hp hq a b F =(eig (a,b):ℂ)•pa hp hq a b F)
  {W:Submodule ℂ (Ha hp hq)}(hWc:IsClosed (W:Set (Ha hp hq)))
  (hWinv:∀ g,∀ w∈W,(pb hp hq hpq ν).toHom g w∈W)
  {w:Ha hp hq}(hw:w∈W) :
  let R:=md hp hq (fun ab=>(((1+max 0 (eig ab))⁻¹ : ℝ):ℂ)) zero_le_one (fun ab=>by
   rw[norm_real,norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by positivity))]
   exact inv_le_one_of_one_le₀ (by linarith[le_max_left (0:ℝ) (eig ab)]))
  R w∈W:=by
 intro R;have _:CompleteSpace W:=hWc.completeSpace_coe
 have hA:IsClosed (Wᗮ : Set (Ha hp hq)):=isClosed_orthogonal W
 have hWo_inv:∀ g,∀ u∈Wᗮ,(pb hp hq hpq ν).toHom g u∈Wᗮ := fun g u hu=>by
  rw[mem_orthogonal'] at hu ⊢;intro z hz
  have h1:=((pb hp hq hpq ν).toHom g⁻¹).inner_map_map ((pb hp hq hpq ν).toHom g u) z
  have h2:(pb hp hq hpq ν).toHom g⁻¹ ((pb hp hq hpq ν).toHom g u)=u:=by
   change((pb hp hq hpq ν).toHom g⁻¹ * (pb hp hq hpq ν).toHom g) u=u
   rw[←map_mul,inv_mul_cancel,map_one];rfl
  rw[←h1,h2];exact hu _ (hWinv g⁻¹ z hz)
 have hrb:∀ ab,|(1+max 0 (eig ab))⁻¹| ≤ 1:=fun ab=>by
  rw[abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  exact inv_le_one_of_one_le₀ (by linarith[le_max_left (0:ℝ) (eig ab)])
 let pW:Ha hp hq:=W.starProjection (R w);have hpW:pW∈W:=starProjection_apply_mem W (R w)
 let v:Ha hp hq:=R w-pW;have hv:v∈Wᗮ := sub_starProjection_mem_orthogonal (R w)
 have hsym:∀ x y,inner ℂ (R x) y=inner ℂ x (R y):=imr hp hq _ zero_le_one hrb
 have hcomm:∀ k∈cb p q,∀ x,
   R ((pb hp hq hpq ν).toHom k x)=(pb hp hq hpq ν).toHom k (R x) :=
  fun _ hk=>mh hp hq hpq ν _ zero_le_one (fun ab=>by rw[norm_real,norm_eq_abs];exact hrb ab) hk
 have hv0:v=0:=by
  refine ezo hp hq hpq ν fun ε hε => ?_
  let φ := gd p q ε;let vε := sm hp hq hpq ν φ v
  have hvε : vε ∈ Wᗮ := sl hp hq hpq ν hA hWo_inv φ hv
  have hderiv:∀ i₁ i₂ : ι,∃ u₁ u₂:Ha hp hq,u₁∈Wᗮ ∧ u₂∈Wᗮ ∧
     HDW p q (pb hp hq hpq ν) [rot i₁ i₂] vε u₁ ∧
     HDW p q (pb hp hq hpq ν) [rot i₁ i₂] u₁ u₂:=fun i₁ i₂=>by
   obtain⟨φ1,hφ1,hd₁⟩:=su hp hq hpq ν (hrot_so i₁ i₂) (hrot_K i₁ i₂) (iss p q ε)
   obtain⟨φ2,_,hd₂⟩:=su hp hq hpq ν (hrot_so i₁ i₂) (hrot_K i₁ i₂) hφ1
   exact⟨sm hp hq hpq ν φ1 v,sm hp hq hpq ν φ2 v,sl hp hq hpq ν hA hWo_inv φ1 hv,
     sl hp hq hpq ν hA hWo_inv φ2 hv,hd₁ v,hd₂ v⟩
  choose u₁ u₂ hu₁ hu₂ hd₁ hd₂ using hderiv
  let uε : Ha hp hq:=vε + (-(1/2:ℂ)) • ∑ i₁ : ι,∑ i₂ : ι,u₂ i₁ i₂
  have huε : uε ∈ Wᗮ := Wᗮ.add_mem hvε
   (Wᗮ.smul_mem _ (Wᗮ.sum_mem fun i₁ _=>Wᗮ.sum_mem fun i₂ _=>hu₂ i₁ i₂))
  have hI:R uε = vε := by
   refine sub_eq_zero.mp (ez hp hq fun a b => ?_)
   have hE:pa hp hq a b ((-(1/2:ℂ)) • ∑ i₁,∑ i₂,u₂ i₁ i₂) =
       ((max 0 (eig (a,b)):ℝ):ℂ)•pa hp hq a b vε := by
     rw[hmax a b vε];refine ext_inner_left ℂ fun y => ?_
     rw[←ia,heig (fun i₁ i₂=>⟨hd₁ i₁ i₂,hd₂ i₁ i₂⟩) a b _ (pt hp hq a b y),ia,←iq hp hq]
   have hpos:(1:ℝ)+max 0 (eig (a,b))≠0:=by linarith[le_max_left (0:ℝ) (eig (a,b))]
   rw[map_sub];dsimp only[R];rw[pl,map_add,hE]
   have has:pa hp hq a b vε + ((max 0 (eig (a,b)):ℝ):ℂ)•pa hp hq a b vε =
       (1+((max 0 (eig (a,b)):ℝ):ℂ))•pa hp hq a b vε := by rw[add_smul,one_smul]
   have hmul:(((1+max 0 (eig (a,b)))⁻¹ : ℝ):ℂ) *
       (1+((max 0 (eig (a,b)):ℝ):ℂ))=1:=by exact_mod_cast inv_mul_cancel₀ hpos
   rw[has,smul_smul,hmul,one_smul,sub_self]
  have hT:inner ℂ uε vε = 0:=by
   have hV:inner ℂ (sk hp hq hpq ν φ uε) pW=0 :=(mem_orthogonal' W _).mp
       (st hp hq hpq ν hA hWo_inv φ huε) pW hpW
   have hvw:inner ℂ (sk hp hq hpq ν φ vε) w=0 :=(mem_orthogonal' W _).mp
       (st hp hq hpq ν hA hWo_inv φ hvε) w hw
   calc inner ℂ uε vε = inner ℂ (sk hp hq hpq ν φ uε) v :=
         isa hp hq hpq ν φ uε v
     _ = inner ℂ (sk hp hq hpq ν φ uε) (R w):=by
         dsimp only[v];rw[inner_sub_right,hV,sub_zero]
     _ = inner ℂ (R (sk hp hq hpq ν φ uε)) w:=(hsym _ _).symm
     _ = inner ℂ (sk hp hq hpq ν φ vε) w:=by
         rw[scc hp hq hpq ν R hsym hcomm,hI]
     _ = 0:=hvw
  have hre:=congrArg Complex.re hT
  have hpos_sum:0≤((-(1/2:ℂ))*∑ i₁,∑ i₂,inner ℂ (u₂ i₁ i₂) vε).re:=by
   have hterm:∀ i₁ i₂,inner ℂ (u₂ i₁ i₂) vε = -((‖u₁ i₁ i₂‖^2:ℝ):ℂ):=fun i₁ i₂=>by
     rw[hs6 (pb hp hq hpq ν) (hrot_so i₁ i₂) (hd₂ i₁ i₂) (hd₁ i₁ i₂),is1 hp hq]
   simp_rw[hterm]
   have hsum:(-(1/2:ℂ))*∑ i₁,∑ i₂,-((‖u₁ i₁ i₂‖^2:ℝ):ℂ) =
       (((1/2:ℝ)*∑ i₁,∑ i₂,‖u₁ i₁ i₂‖^2:ℝ):ℂ):=by
     push_cast;simp only[mul_sum]
     exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
   rw[hsum,ofReal_re]
   exact mul_nonneg (by norm_num) (sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _)
  dsimp only[uε] at hre;simp only[inner_add_left,iv hp hq,sum_inner,add_re,zero_re] at hre
  have hvε_re:(inner ℂ vε vε).re=‖vε‖^2:=isr hp hq vε
  have hsc:(starRingEnd ℂ) (-(1/2:ℂ)) = -(1/2:ℂ):=Complex.ext (by simp) (by simp)
  rw[hvε_re,hsc] at hre
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
 exact(sub_eq_zero.mp hv0).symm▸hpW
private lemma rr {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  (ν : ℝ) {W:Submodule ℂ (Ha hp hq)}(hWc:IsClosed (W:Set (Ha hp hq)))
  (hWinv:∀ g,∀ w∈W,(pb hp hq hpq ν).toHom g w∈W) {w:Ha hp hq}(hw:w∈W) :
  r7 hp hq w∈W :=
 rk hp hq hpq ν (ro p q) (rm p q) (ry p q)
  (fun ab=>cf p ab.1) (fun hu _ _ _ hG=>i7 hp hq hpq ν hu hG)
  (fun a b F=>(ch hp hq a b F).1) hWc hWinv hw
private lemma rs {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  (ν : ℝ) {W:Submodule ℂ (Ha hp hq)}(hWc:IsClosed (W:Set (Ha hp hq)))
  (hWinv:∀ g,∀ w∈W,(pb hp hq hpq ν).toHom g w∈W) {w:Ha hp hq}(hw:w∈W) :
  r8 hp hq w∈W :=
 rk hp hq hpq ν (rc p q) (ra p q) (rz p q)
  (fun ab=>cf q ab.2) (fun hu _ _ _ hG=>i8 hp hq hpq ν hu hG)
  (fun a b F=>(ch hp hq a b F).2) hWc hWinv hw
private lemma sz {p q:ℕ}(hp:1≤p)(hq:1≤q)
   {W:Submodule ℂ (Ha hp hq)}(hWc:IsClosed (W:Set (Ha hp hq)))
   (idx:ℕ×ℕ→ℕ) (lam:ℕ→ℝ) (hlam_nn:∀ k,0≤lam k) (hlam_mono:StrictMono lam)
   (hres:∀ w∈W,md hp hq (fun ab=>(((1+max 0 (lam (idx ab)))⁻¹ : ℝ):ℂ))
    zero_le_one (fun ab=>by
      rw[norm_real,norm_eq_abs,abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ (by linarith[le_max_left (0:ℝ) (lam (idx ab))])) w∈W) :
   ∀(k:ℕ) {w:Ha hp hq},w∈W →
    md hp hq (fun ab=>if idx ab=k then 1 else 0) zero_le_one
      (fun ab=>by by_cases h:idx ab=k <;> simp[h]) w∈W:=by
 let P:ℕ→Ha hp hq →L[ℂ] Ha hp hq:=fun k =>
   md hp hq (fun ab=>if idx ab=k then 1 else 0) zero_le_one
    (fun ab=>by by_cases h:idx ab=k <;> simp[h])
 let R:Ha hp hq →L[ℂ] Ha hp hq :=
   md hp hq (fun ab=>(((1+max 0 (lam (idx ab)))⁻¹ : ℝ):ℂ)) zero_le_one fun ab=>by
    rw[norm_real,norm_eq_abs,abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (by linarith[le_max_left (0:ℝ) (lam (idx ab))])
 intro k
 induction k using Nat.strong_induction_on with
 | h k ih =>
   intro w hw;let u:Ha hp hq:=w - ∑ j∈range k,P j w
   have hu:u∈W:=W.sub_mem hw (Submodule.sum_mem W fun j hj=>ih j (mem_range.mp hj) hw)
   have hI:∀ ab:ℕ×ℕ,idx ab<k→pa hp hq ab.1 ab.2 u=0:=fun ab hab=>by
    dsimp only[u]
    rw[map_sub,map_sum,sum_eq_single (idx ab)
      (fun j _ hne=>by rw[pl];simp[hne.symm])
      (fun h=>absurd (mem_range.mpr hab) h),pl]
    simp
   have hZ:P k u=P k w:=by
    refine sub_eq_zero.mp (ez hp hq fun a b => ?_)
    rw[map_sub,pl,pl]
    by_cases h:idx (a,b)=k
    · simp only[h,ite_true,one_smul];dsimp only[u]
      rw[map_sub,map_sum,sum_eq_zero fun j hj=>by
        rw[pl,h,if_neg (Nat.ne_of_gt (mem_range.mp hj)),zero_smul],
        sub_zero,sub_self]
    · simp[h]
   let c:ℝ:=1+lam k
   have hcp:0<c:=by dsimp only[c];linarith[hlam_nn k]
   let seq:ℕ→Ha hp hq:=Nat.rec u fun _ z=>(c:ℂ)•R z
   have hA:∀ N,seq N∈W:=fun N=>by
    induction N with
    | zero=>exact hu
    | succ N ihN=>exact W.smul_mem _ (hres _ ihN)
   let r:ℝ:=c/(1+lam (k+1))
   have hr0:0≤r:=div_nonneg hcp.le (by linarith[hlam_nn (k+1)])
   have hr1:r<1:=(div_lt_one (by linarith[hlam_nn (k+1)])).mpr
    (by dsimp only[c];linarith[hlam_mono (Nat.lt_succ_self k)])
   have hV:∀ N,seq N-P k u =
      md hp hq (fun ab=>if k < idx ab then
          (((c/(1+lam (idx ab)))^N:ℝ):ℂ) else 0)
        (pow_nonneg hr0 N) (fun ab=>by
          by_cases h:k < idx ab
          · simp only[if_pos h,norm_real,norm_eq_abs]
            have hle:c/(1+lam (idx ab))≤r:=by
             refine div_le_div_of_nonneg_left hcp.le (by linarith[hlam_nn (k+1)]) ?_
             have hm:lam (k+1)≤lam (idx ab):=hlam_mono.monotone (by omega)
             linarith
            have hnn:0≤c/(1+lam (idx ab)) :=div_nonneg hcp.le (by linarith[hlam_nn (idx ab)])
            rw[abs_of_nonneg (pow_nonneg hnn N)];exact pow_le_pow_left₀ hnn hle N
          · simp[if_neg h];exact pow_nonneg hr0 N) u:=fun N=>by
    refine sub_eq_zero.mp (ez hp hq fun a b => ?_)
    have hE:∀ M,pa hp hq a b (seq M) =
        (((c/(1+lam (idx (a,b))))^M:ℝ):ℂ)•pa hp hq a b u:=fun M=>by
      induction M with
      | zero=>simp[seq]
      | succ M ihM =>
        change pa hp hq a b ((c:ℂ)•R (seq M))=_
        rw[map_smul,pl,max_eq_right (hlam_nn (idx (a,b))),ihM,smul_smul,smul_smul,pow_succ]
        congr 1;push_cast;rw[div_eq_mul_inv];ring
    rw[map_sub,map_sub,hE N,pl,pl]
    rcases lt_trichotomy (idx (a,b)) k with hlt | heq | hgt
    · simp[hI (a,b) hlt]
    · have hd1:c/(1+lam k)=1:=div_self hcp.ne'
      rw[heq,hd1];simp
    · simp[hgt,Nat.ne_of_gt hgt]
   have hT:Tendsto seq atTop (nhds (P k u)):=by
    rw[tendsto_atTop];intro ε hε
    have hW:Tendsto (fun N:ℕ=>r^N*‖u‖) atTop (nhds 0):=by
      simpa using(tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ‖u‖
    obtain⟨N0,hN₀⟩:=tendsto_atTop.mp hW ε hε
    refine⟨N0,fun N hN => ?_⟩
    rw[dist_eq_norm,hV N]
    refine lt_of_le_of_lt (sw hp hq _ (pow_nonneg hr0 N)
      (fun ab=>by
        split_ifs with hgt
        · rw[norm_real,norm_eq_abs,
            abs_of_nonneg (pow_nonneg (div_nonneg hcp.le (by linarith[hlam_nn (idx ab)])) N)]
          exact pow_le_pow_left₀ (div_nonneg hcp.le (by linarith[hlam_nn (idx ab)]))
            (div_le_div_of_nonneg_left hcp.le (by linarith[hlam_nn (k+1)])
             (by linarith[show lam (k+1)≤lam (idx ab) from hlam_mono.monotone (by omega)])) N
        · simp[pow_nonneg hr0 N]) u).2 ?_
    have:=hN₀ N hN
    rwa[dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (pow_nonneg hr0 N) (norm_nonneg u))] at this
   rw[←hZ];exact hWc.mem_of_tendsto hT (Eventually.of_forall hA)
private lemma p5 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
   (ν : ℝ) {W:Submodule ℂ (Ha hp hq)}(hWc:IsClosed (W:Set (Ha hp hq)))
   (hWinv:∀ g,∀ w∈W,(pb hp hq hpq ν).toHom g w∈W)
   (a b:ℕ) {w:Ha hp hq}(hw:w∈W):pa hp hq a b w∈W:=by
 have hPA:2≤p→∀(a₀:ℕ) {z},z∈W →
     md hp hq (fun ab=>if ab.1=a₀ then 1 else 0) zero_le_one
       (fun ab=>by by_cases h:ab.1=a₀ <;> simp[h]) z∈W:=fun hp2 =>
   sz hp hq hWc Prod.fst (cf p)
     (fun k=>cu hp (fun h=>by omega)) (ct hp2)
     (fun _ hz=>rr hp hq hpq ν hWc hWinv hz)
 have hPB:2≤q→∀(b₀:ℕ) {z},z∈W →
     md hp hq (fun ab=>if ab.2=b₀ then 1 else 0) zero_le_one
       (fun ab=>by by_cases h:ab.2=b₀ <;> simp[h]) z∈W:=fun hq2 =>
   sz hp hq hWc Prod.snd (cf q)
     (fun k=>cu hq (fun h=>by omega)) (ct hq2)
     (fun _ hz=>rs hp hq hpq ν hWc hWinv hz)
 by_cases hp2:2≤p
 · by_cases hq2:2≤q
   · have hm:=hPB hq2 b (hPA hp2 a hw)
     have heq:md hp hq (fun ab=>if ab.2=b then 1 else 0) zero_le_one
         (fun ab=>by by_cases h:ab.2=b <;> simp[h])
         (md hp hq (fun ab=>if ab.1=a then 1 else 0) zero_le_one
           (fun ab=>by by_cases h:ab.1=a <;> simp[h]) w)=pa hp hq a b w:=by
       refine sub_eq_zero.mp (ez hp hq fun a' b' => ?_)
       rw[map_sub,pl,pl]
       by_cases h1:a'=a <;> by_cases h2:b'=b
       · subst h1;subst h2;simp[p6]
       · rw[pn hp hq (fun h=>h2 (congrArg Prod.snd h))];simp[h1,h2]
       · rw[pn hp hq (fun h=>h1 (congrArg Prod.fst h))];simp[h1,h2]
       · rw[pn hp hq (fun h=>h1 (congrArg Prod.fst h))];simp[h1,h2]
     rwa[←heq]
   · have hq1:q=1:=by omega
     by_cases h:2∣a+b∧b≤1
     · have hm:=hPA hp2 a hw
       have heq:md hp hq (fun ab=>if ab.1=a then 1 else 0) zero_le_one
           (fun ab=>by by_cases h0:ab.1=a <;> simp[h0]) w=pa hp hq a b w:=by
         refine sub_eq_zero.mp (ez hp hq fun a' b' => ?_)
         rw[map_sub,pl]
         by_cases ha':a'=a
         · subst ha';simp only[ite_true,one_smul]
           by_cases hb':b'=b
           · subst hb';rw[p6,sub_self]
           · rw[pn hp hq (fun h0=>hb' (congrArg Prod.snd h0)),sub_zero]
             by_cases hb2:2≤b'
             · exact pp hp hq (Or.inr ⟨hq1,hb2⟩) w
             · have hodd:¬(2∣a'+b'):=by
                rcases h.1 with ⟨k,hk⟩;intro ⟨k',hk'⟩;omega
               simp[pa,dif_neg hodd]
         · simp[ha',pn hp hq (fun h0=>ha' (congrArg Prod.fst h0))]
       rwa[←heq]
     · have h0:pa hp hq a b w=0:=by
         by_cases hev:2∣a+b
         · exact pp hp hq (Or.inr ⟨hq1,by omega⟩) w
         · simp[pa,dif_neg hev]
       rw[h0];exact W.zero_mem
 · have hp1:p=1:=by omega
   have hq2:2≤q:=by omega
   by_cases h:2∣a+b∧a≤1
   · have hm:=hPB hq2 b hw
     have heq:md hp hq (fun ab=>if ab.2=b then 1 else 0) zero_le_one
         (fun ab=>by by_cases h0:ab.2=b <;> simp[h0]) w=pa hp hq a b w:=by
       refine sub_eq_zero.mp (ez hp hq fun a' b' => ?_)
       rw[map_sub,pl]
       by_cases hb':b'=b
       · subst hb';simp only[ite_true,one_smul]
         by_cases ha':a'=a
         · subst ha';rw[p6,sub_self]
         · rw[pn hp hq (fun h0=>ha' (congrArg Prod.fst h0)),sub_zero]
           by_cases ha2:2≤a'
           · exact pp hp hq (Or.inl ⟨hp1,ha2⟩) w
           · have hodd:¬(2∣a'+b'):=by
               rcases h.1 with ⟨k,hk⟩;intro ⟨k',hk'⟩;omega
             simp[pa,dif_neg hodd]
       · simp[hb',pn hp hq (fun h0=>hb' (congrArg Prod.snd h0))]
     rwa[←heq]
   · have h0:pa hp hq a b w=0:=by
       by_cases hev:2∣a+b
       · exact pp hp hq (Or.inl ⟨hp1,by omega⟩) w
       · simp[pa,dif_neg hev]
     rw[h0];exact W.zero_mem
private lemma bz (p q a b:ℕ) : bj p q 1 a b≠0∧bf p q 1 a b≠0 ∧bh p q 1 a b≠0∧bk p q 1 a b≠0:=by
 refine⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩ <;>
  (have hi:=congrArg Complex.im h;simp[bj,bf,bh,bk] at hi)
private def sp0 {n:ℕ}(i:Fin n):Sph n :=⟨fun k=>if k=i then 1 else 0,by simp⟩
private lemma hzo {n:ℕ}(i:Fin n) : h7 n 0 i (1:MvP (Fin n) ℂ)≠0:=by
 intro h0;have h:=ee (n:=n) (a:=0) (P:=1) i (sp0 i)
 have he1:ea (1:MvP (Fin n) ℂ) (sp0 i)=1:=map_one _
 have he0:ea (0:MvP (Fin n) ℂ) (sp0 i)=0:=map_zero _;rw[h0,he1,he0] at h;simp[sp0] at h
private lemma hz4 {n:ℕ}{P:MvP (Fin n) ℂ}(hP:P∈Hb n 0) : ∃ c:ℂ,P=C c :=⟨P.coeff 0,by
 ext d
 by_cases hd:d=0
 · subst hd;simp
 · rw[coeff_C,if_neg (Ne.symm hd)]
   by_contra hne
   have hdeg:=hP.1 hne
   exact hd (Finsupp.support_eq_empty.mp<|eq_empty_of_forall_notMem fun i hi=>by
    have hpos:0<d i:=Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle:d i≤∑ j∈d.support,d j:=single_le_sum (fun _ _=>Nat.zero_le _) hi
    have:∑ j∈d.support,d j=0:=by
     simpa[Finsupp.weight_apply,Finsupp.linearCombination_apply,Finsupp.sum] using hdeg
    omega)⟩
private lemma hzs {p q:ℕ}(hp:1≤p)(hq:1≤q) {G:Ha hp hq}(hG:G∈Hc hp hq 0 0) :
  ∃ c:ℂ,G=c•ma hp hq ⟨0,rfl⟩ (om p) (om q):=by
 rw[Hc,dif_pos ⟨0,rfl⟩] at hG
 refine span_induction ?_ ⟨0,by simp⟩
  (fun _ _ _ _ ⟨c₁,h₁⟩ ⟨c₂,h₂⟩=>⟨c₁+c₂,by rw[h₁,h₂,add_smul]⟩)
  (fun c _ _ ⟨c₁,h₁⟩=>⟨c*c₁,by rw[h₁,smul_smul]⟩) hG
 rintro _ ⟨P,Q,hP,hQ,rfl⟩;obtain⟨c₁,rfl⟩:=hz4 hP;obtain⟨c₂,rfl⟩:=hz4 hQ
 refine⟨c₁*c₂,?_⟩
 apply Subtype.ext
 change ta hp hq (pr (C c₁) (C c₂))=(c₁*c₂)•ta hp hq (pr 1 1)
 rw[←ts];exact congrArg (ta hp hq) (ContinuousMap.ext fun x=>by
  simp[pr,ea])
private lemma b4 {p q a b:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ha:1≤a) (hb:1≤b) (h:2∣a+b)
  {W:Submodule ℂ (Ha hp hq)}(hWc:IsClosed (W:Set (Ha hp hq)))
  (hWinv:∀ g,∀ w∈W,(pb hp hq hpq 1).toHom g w∈W)
  {G:Ha hp hq}(hGW:G∈W) (hGH:G∈Hc hp hq a b) (hGne:G≠0) :
  ∃ G'∈W,G'∈Hc hp hq (a-1) (b-1)∧G'≠0:=by
 let bp:=ga hp a;let bq:=ga hq b;let bp':=ga hp (a-1)
 let c:Fin bp.d→Fin bq.d→ℂ:=fun α β =>inner ℂ (ba hp hq h α β) G
 have hGeq:G=∑ α,∑ β,c α β • ba hp hq h α β := by
  rw[←pf hp hq hGH,pq hp hq a b h]
 obtain⟨α₀,β₀,hcne⟩:∃ α₀ β₀,c α₀ β₀≠0:=by
  by_contra hall
  refine hGne (hGeq.trans (sum_eq_zero fun α _=>sum_eq_zero fun β _=>?_))
  have:c α β = 0:=by by_contra h0;exact hall ⟨α,β,h0⟩
  simp[this]
 let Pβ : Fin bq.d→MvP (Fin p) ℂ:=fun β => ∑ α,c α β • bp.vec α
 have hPβ : ∀ β,Pβ β ∈ Hb p a:=fun β =>Submodule.sum_mem _ fun α _=>(Hb p a).smul_mem _ (bp.mem α)
 have hPβ₀:Pβ β₀≠0:=fun h0=>hcne<|by
  have hint:∫ u,ea (Pβ β₀) u*star (ea (bp.vec α₀) u)∂(sp hp)=c α₀ β₀:=by
   have hfn:∀ u,ea (Pβ β₀) u*star (ea (bp.vec α₀) u) =
      ∑ α,c α β₀*(ea (bp.vec α) u*star (ea (bp.vec α₀) u)):=fun u=>by
     have hs:ea (Pβ β₀) u=∑ α,c α β₀*ea (bp.vec α) u:=by
      rw[el];exact sum_congr rfl fun _ _=>es _ _ _
     rw[hs,sum_mul];exact sum_congr rfl fun _ _=>mul_assoc _ _ _
   simp_rw[hfn];have _:=ib hp
   have hi:∀ α,Integrable (fun u =>
      c α β₀*(ea (bp.vec α) u*star (ea (bp.vec α₀) u))) (sp hp) :=
     fun α => (continuous_const.mul ((ce _).mul
      (continuous_star.comp (ce _)))).integrable_of_hasCompactSupport ((hcsK _))
   rw[integral_finsetSum _ fun α _=>hi α]
   simp only[integral_const_mul,bp.orthonorm,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  rw[h0] at hint;simp[show ea (0:MvP (Fin p) ℂ)=0 from funext fun _ =>
   map_zero _] at hint;exact hint.symm
 obtain⟨i,hi⟩:=ep ha (hPβ β₀).1 hPβ₀
 let d:Fin bp'.d→Fin bq.d→ℂ:=fun γ β => ∫ u,ea (pderiv i (Pβ β)) u*star (ea (bp'.vec γ) u)∂(sp hp)
 obtain⟨γ0,hdne⟩:∃ γ0,d γ0 β₀≠0:=by
  by_contra hall
  have hex:=bp'.expand (pm (hPβ β₀) i)
  refine hi (hex.trans (sum_eq_zero fun γ _=>?_))
  have:d γ β₀=0:=by by_contra h0;exact hall ⟨γ,h0⟩
  exact smul_eq_zero_of_left this _
 let Q:MvP (Fin q) ℂ:=∑ β,d γ0 β • bq.vec β
 have hQ:Q∈Hb q b:=Submodule.sum_mem _ fun β _=>(Hb q b).smul_mem _ (bq.mem β)
 have hQne:Q≠0:=fun h0=>hdne<|by
  have hint:∫ v,ea Q v*star (ea (bq.vec β₀) v)∂(sp hq)=d γ0 β₀:=by
   have hfn:∀ v,ea Q v*star (ea (bq.vec β₀) v) =
      ∑ β,d γ0 β * (ea (bq.vec β) v*star (ea (bq.vec β₀) v)):=fun v=>by
     have hs:ea Q v=∑ β,d γ0 β * ea (bq.vec β) v:=by
      rw[el];exact sum_congr rfl fun _ _=>es _ _ _
     rw[hs,sum_mul];exact sum_congr rfl fun _ _=>mul_assoc _ _ _
   simp_rw[hfn];have _:=ib hq
   have hi:∀ β,Integrable (fun v =>
      d γ0 β * (ea (bq.vec β) v*star (ea (bq.vec β₀) v))) (sp hq) :=
     fun β => (continuous_const.mul ((ce _).mul
      (continuous_star.comp (ce _)))).integrable_of_hasCompactSupport ((hcsK _))
   rw[integral_finsetSum _ fun β _=>hi β]
   simp only[integral_const_mul,bq.orthonorm,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  rw[h0] at hint;simp[show ea (0:MvP (Fin q) ℂ)=0 from funext fun _ =>
   map_zero _] at hint;exact hint.symm
 obtain⟨j,hj⟩:=ep hb hQ.1 hQne;have hdG:=hb3 hp hq hpq 1 i j a b G;rw[pf hp hq hGH] at hdG
 have hdW:db hp hq 1 i j a b G∈W :=hmi (pb hp hq hpq 1) hWc hWinv (bm p q i j) hGW hdG
 let G':Ha hp hq:=pa hp hq (a-1) (b-1) (db hp hq 1 i j a b G)
 refine⟨G',p5 hp hq hpq 1 hWc hWinv (a-1) (b-1) hdW,pt hp hq (a-1) (b-1) _,?_⟩
 have h':2∣(a-1)+(b-1):=by rcases h with ⟨k,hk⟩;exact⟨k-1,by omega⟩
 have ha0:a≠0:=by omega
 have hb0:b≠0:=by omega
 have hE:¬(a=0∨b=0):=fun h0=>h0.elim ha0 hb0
 let cp:ℂ:=((p:ℂ)+2*(a:ℂ)-2)⁻¹;let cq:ℂ:=((q:ℂ)+2*(b:ℂ)-2)⁻¹
 have hcp:cp≠0:=inv_ne_zero<|by
  have h1:(1:ℝ)≤p:=Nat.one_le_cast.mpr hp;have h2:(1:ℝ)≤a:=Nat.one_le_cast.mpr ha
  exact_mod_cast (show(0:ℝ)<(p:ℝ)+2*(a:ℝ)-2 by linarith).ne'
 have hcq:cq≠0:=inv_ne_zero<|by
  have h1:(1:ℝ)≤q:=Nat.one_le_cast.mpr hq;have h2:(1:ℝ)≤b:=Nat.one_le_cast.mpr hb
  exact_mod_cast (show(0:ℝ)<(q:ℝ)+2*(b:ℝ)-2 by linarith).ne'
 have hG'eq:G'=(bk p q 1 a b*cp*cq) •∑ α,∑ β,c α β • ma hp hq h' (pm (bp.mem α) i)
     (pm (bq.mem β) j):=by
  have hbase:∀ α β,pa hp hq (a-1) (b-1) (db hp hq 1 i j a b (ba hp hq h α β)) =
     (bk p q 1 a b*cp*cq) •
      ma hp hq h' (pm (bp.mem α) i) (pm (bq.mem β) j) :=
   fun α β => by
     rw[ba,de];dsimp only[bd];rw[dif_neg hb0,dif_neg ha0,dif_neg hE];simp only[map_add,map_smul]
     have hp0:∀{c d}(hne:(a-1,b-1)≠(c,d)) (hc:2∣c+d) {R S}(hR:R∈Hb p c) (hS:S∈Hb q d),
       pa hp hq (a-1) (b-1)
        (tb hp hq (pr R S) (pe hR.1 hS.1 hc))=0 :=
      fun {c d} hne hc {R S} hR hS=>by
       have hm:tb hp hq (pr R S) (pe hR.1 hS.1 hc) ∈
         Hc hp hq c d:=mm hp hq hc hR hS
       have h0:=pn hp hq hne (tb hp hq (pr R S) (pe hR.1 hS.1 hc));rwa[pf hp hq hm] at h0
     rw[hp0 (fun e=>by have:=Prod.mk.inj e;omega) (by rcases h with ⟨k,hk⟩;exact⟨k+1,by omega⟩)
       (h5 hp (bp.mem α) i) (h5 hq (bq.mem β) j),
      hp0 (fun e=>by have:=Prod.mk.inj e;omega) (by rcases h with ⟨k,hk⟩;exact⟨k,by omega⟩)
       (h5 hp (bp.mem α) i) (pm (bq.mem β) j),
      hp0 (fun e=>by have:=Prod.mk.inj e;omega) (by rcases h with ⟨k,hk⟩;exact⟨k,by omega⟩)
       (pm (bp.mem α) i) (h5 hq (bq.mem β) j),
      show pa hp hq (a-1) (b-1) (tb hp hq (pr (pderiv i (bp.vec α)) (pderiv j (bq.vec β)))
        (pe (pm (bp.mem α) i).1 (pm (bq.mem β) j).1 h')) =
       ma hp hq h' (pm (bp.mem α) i) (pm (bq.mem β) j) from
       pf hp hq (mm hp hq h' (pm (bp.mem α) i) (pm (bq.mem β) j))]
     simp only[smul_zero,zero_add,cp,cq,ha0,hb0,ite_false,bk]
     exact congrArg (fun z:ℂ=>z•ma hp hq h' (pm (bp.mem α) i) (pm (bq.mem β) j)) (by ring)
  have hsum:∀{ι : Type}(s:Finset ι) (g : ι → Ha hp hq),
     db hp hq 1 i j a b (∑ k∈s,g k)=∑ k∈s,db hp hq 1 i j a b (g k):=by
   classical
   intro ι s g
   induction s using Finset.induction_on with
   | empty=>simpa using ds hp hq 1 i j a b 0 0
   | insert k s hk ih=>rw[sum_insert hk,sum_insert hk,dc,ih]
  dsimp only[G']
  conv_lhs=>rw[hGeq]
  simp only[hsum,ds,map_sum,map_smul,hbase,Finset.smul_sum]
  exact sum_congr rfl fun α _=>sum_congr rfl fun β _=>smul_comm _ _ _
 let T:Ha hp hq:=ma hp hq h' (bp'.mem γ0) (pm hQ j);intro hG'0
 have hip:inner ℂ T G' =(bk p q 1 a b*cp*cq) *
     ∫ v,ea (pderiv j Q) v*star (ea (pderiv j Q) v)∂(sp hq):=by
  rw[hG'eq,iq hp hq]
  congr 1
  dsimp only[T];rw[inner_sum];simp_rw[inner_sum,iq hp hq,iy];rw[sum_comm]
  have hstep1:∀ β,∑ α,c α β *((∫ u,ea (pderiv i (bp.vec α)) u*star (ea (bp'.vec γ0) u)∂(sp hp)) *
      ∫ v,ea (pderiv j (bq.vec β)) v*star (ea (pderiv j Q) v)∂(sp hq)) =
     d γ0 β *
      ∫ v,ea (pderiv j (bq.vec β)) v*star (ea (pderiv j Q) v)∂(sp hq) :=
   fun β => by
     simp_rw[←mul_assoc,←sum_mul]
     congr 1;dsimp only[d,Pβ]
     have hfn:∀ u,ea (pderiv i (Pβ β)) u*star (ea (bp'.vec γ0) u) =
       ∑ α,c α β * (ea (pderiv i (bp.vec α)) u*star (ea (bp'.vec γ0) u)) :=
      fun u=>by
       dsimp only[Pβ];rw[map_sum,el,sum_mul]
       exact sum_congr rfl fun α _=>by
        rw[Derivation.map_smul,es,mul_assoc]
     have _:=ib hp;rw[integral_congr_ae (Eventually.of_forall hfn)]
     have hi:∀ α,Integrable (fun u =>c α β * (ea (pderiv i (bp.vec α)) u*star (ea (bp'.vec γ0) u)))
       (sp hp):=fun α =>
      (continuous_const.mul ((ce _).mul
       (continuous_star.comp (ce _)))).integrable_of_hasCompactSupport ((hcsK _))
     rw[integral_finsetSum _ fun α _=>hi α]
     exact sum_congr rfl fun α _=>(integral_const_mul _ _).symm
  refine(sum_congr rfl fun β _=>hstep1 β).trans ?_
  have hcm:∀ β,d γ0 β * ∫ v,ea (pderiv j (bq.vec β)) v *star (ea (pderiv j Q) v)∂(sp hq) =
     ∫ v,d γ0 β * (ea (pderiv j (bq.vec β)) v *
      star (ea (pderiv j Q) v))∂(sp hq):=fun β => (integral_const_mul _ _).symm
  simp_rw[hcm];have _:=ib hq
  have hiq:∀ β,Integrable (fun v =>d γ0 β * (ea (pderiv j (bq.vec β)) v*star (ea (pderiv j Q) v)))
     (sp hq):=fun β =>
   (continuous_const.mul ((ce _).mul
     (continuous_star.comp (ce _)))).integrable_of_hasCompactSupport ((hcsK _))
  rw[←integral_finsetSum _ fun β _=>hiq β]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have hqv:ea (pderiv j Q) v=∑ x,d γ0 x*ea (pderiv j (bq.vec x)) v:=by
   dsimp only[Q];rw[map_sum,el]
   exact sum_congr rfl fun x _=>by rw[Derivation.map_smul,es]
  exact(sum_congr rfl fun _ _=>(mul_assoc _ _ _).symm).trans
   ((sum_mul _ _ _).symm.trans (congrArg (· * _) hqv.symm))
 rw[hG'0,i6 hp hq] at hip
 have hfac:bk p q 1 a b*cp*cq≠0 :=mul_ne_zero (mul_ne_zero (bz p q a b).2.2.2 hcp) hcq
 have hA:∫ v,ea (pderiv j Q) v*star (ea (pderiv j Q) v)∂(sp hq)=0 :=
  (mul_eq_zero.mp hip.symm).resolve_left hfac
 have hpt:∀ v,ea (pderiv j Q) v*star (ea (pderiv j Q) v) =
   ((‖ea (pderiv j Q) v‖^2:ℝ):ℂ) :=
  fun v=>by rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq]
 simp_rw[hpt] at hA;rw[integral_complex_ofReal,Complex.ofReal_eq_zero] at hA
 linarith[h9 hq (pm hQ j).1 hj]
private lemma b6 {p q a b:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (h:2∣a+b) (hab:(2≤a∧b=0)∨(a=0∧2≤b))
   {W:Submodule ℂ (Ha hp hq)}(hWc:IsClosed (W:Set (Ha hp hq)))
   (hWinv:∀ g,∀ w∈W,(pb hp hq hpq 1).toHom g w∈W)
   {G:Ha hp hq}(hGW:G∈W) (hGH:G∈Hc hp hq a b) (hGne:G≠0) :
   ∃(a' b':ℕ),a'+b'=a+b∧1≤a'∧1≤b'∧2∣a'+b' ∧
    ∃ G'∈W,G'∈Hc hp hq a' b'∧G'≠0:=by
 rcases hab with ⟨ha2,rfl⟩ | ⟨rfl,hb2⟩
 · have hV:∃(P:MvP (Fin p) ℂ) (hP:P∈Hb p a),G=ma hp hq h hP (om q)∧P≠0:=by
    let bp:=ga hp a;let bq:=ga hq 0
    let c:=fun α β => inner ℂ (ba hp hq h α β) G
    have hbq:∀ β,∃ z:ℂ,bq.vec β = C z:=fun β => hz4 (bq.mem β)
    choose z hz using hbq;let P:MvP (Fin p) ℂ:=∑ α,(∑ β,c α β * z β)•bp.vec α
    have hP:P∈Hb p a:=Submodule.sum_mem _ fun α _=>(Hb p a).smul_mem _ (bp.mem α)
    have hGeq:G=ma hp hq h hP (om q):=by
     rw[←pf hp hq hGH,pq hp hq a 0 h]
     apply Subtype.ext
     simp only[AddSubmonoidClass.coe_finsetSum,SetLike.val_smul]
     change(∑ α,∑ β,c α β • (ba hp hq h α β).1)=ta hp hq (pr P 1)
     have hmap:∀{ι : Type}(s:Finset ι) (g : ι → C(Sph p×Sph q,ℂ)),
        ∑ k∈s,ta hp hq (g k)=ta hp hq (∑ k∈s,g k):=by
      classical
      intro ι s g
      induction s using Finset.induction_on with
      | empty=>symm;simpa using te hp hq
      | insert k s hk ih=>rw[sum_insert hk,sum_insert hk,tc,ih]
     have hsm:∀ α β,c α β • (ba hp hq h α β).1 =
        ta hp hq (c α β • pr (bp.vec α) (bq.vec β)) :=
      fun α β => (ts hp hq _ _).symm
     simp_rw[hsm,hmap]
     congr 1;ext x
     simp only[coe_sum,Finset.sum_apply,ContinuousMap.smul_apply,pr,coe_mk,smul_eq_mul,hz,
      show ea P x.1=∑ α,(∑ β,c α β * z β)*ea (bp.vec α) x.1 from by
        dsimp only[P];rw[el]
        exact sum_congr rfl fun α _=>es _ _ _,
      eva,show ea (1:MvP (Fin q) ℂ) x.2=1 from map_one _,
      mul_one,sum_mul]
     exact sum_congr rfl fun α _=>sum_congr rfl fun β _=>by ring
    exact⟨P,hP,hGeq,fun h0=>hGne (by rw[hGeq];simpa only[h0] using me hp hq h (om q))⟩
   obtain⟨P,hP,rfl,hPne⟩:=hV
   obtain⟨i,hi⟩:=ep (by omega) hP.1 hPne
   let j:Fin q:=⟨0,hq⟩;have hd:=hb4 hp hq hpq 1 i j hP (om q) h
   have hdW:=hmi (pb hp hq hpq 1) hWc hWinv (bm p q i j) hGW hd
   let G':=pa hp hq (a-1) 1 (bd hp hq 1 i j hP (om q) h)
   have h':2∣(a-1)+1:=by simpa[show a-1+1=a by omega] using h
   refine⟨a-1,1,by omega,by omega,le_rfl,h',G',
    p5 hp hq hpq 1 hWc hWinv (a-1) 1 hdW,pt _ _ _ _ _,?_⟩
   have ha0:a≠0:=by omega
   have hG'eq:G'=(((p:ℂ)+2*(a:ℂ)-2)⁻¹ * bh p q 1 a 0) •
     ma hp hq h' (pm hP i) (h5 hq (om q) j):=by
    dsimp only[G',bd];simp only[ha0,dite_true,dite_false,or_true,add_zero,map_add,map_smul]
    have h1z:pa hp hq (a-1) 1 (ma hp hq (by rcases h with ⟨k,hk⟩;exact⟨k+1,by omega⟩)
      (h5 hp hP i) (h5 hq (om q) j))=0:=by
     have h0:=pn hp hq (show(a-1,1)≠(a+1,0+1) from
      fun e=>by have:=Prod.mk.inj e;omega) (ma hp hq
      (by rcases h with ⟨k,hk⟩;exact⟨k+1,by omega⟩)
      (h5 hp hP i) (h5 hq (om q) j))
     rwa[pf hp hq (mm hp hq _ _ _)] at h0
    have he1:2∣(a+1)+(0+1):=by rcases h with ⟨k,hk⟩;exact⟨k+1,by omega⟩
    have h1z':pa hp hq (a-1) 1 (tb hp hq (pr (h7 p a i P) (h7 q 0 j 1)) (pe (h5 hp hP i).1
        (h5 hq (om q) j).1 he1))=0:=h1z
    have h2e:pa hp hq (a-1) 1 (tb hp hq (pr (pderiv i P) (h7 q 0 j 1)) (pe (pm hP i).1
        (h5 hq (om q) j).1 h')) =
      ma hp hq h' (pm hP i) (h5 hq (om q) j) :=
     pf hp hq (mm hp hq h' (pm hP i) (h5 hq (om q) j))
    rw[h1z',smul_zero,zero_add,h2e]
    congr 1;dsimp only[bh];push_cast;ring
   intro h0;rw[hG'eq,smul_eq_zero] at h0
   have hcp:((p:ℂ)+2*(a:ℂ)-2)⁻¹ ≠ 0:=inv_ne_zero<|by
    have h1:(1:ℝ)≤p:=Nat.one_le_cast.mpr hp;have h2:(2:ℝ)≤a:=Nat.ofNat_le_cast.mpr ha2
    exact_mod_cast (show(0:ℝ)<(p:ℝ)+2*(a:ℝ)-2 by linarith).ne'
   have hI:=h0.resolve_left (mul_ne_zero hcp (bz p q a 0).2.2.1)
   have hns:=congrArg Complex.re (iy hp hq h' h' (pm hP i) (h5 hq (om q) j) (pm hP i)
    (h5 hq (om q) j))
   rw[hI,i5 hp hq,zero_re] at hns
   have hsq1:∫ u,ea (pderiv i P) u*star (ea (pderiv i P) u)∂(sp hp) =
     ((∫ u,‖ea (pderiv i P) u‖^2 ∂(sp hp):ℝ):ℂ):=by
    simp_rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq];exact integral_complex_ofReal
   have hsq2:∫ v,ea (h7 q 0 j 1) v *star (ea (h7 q 0 j 1) v)∂(sp hq) =
     ((∫ v,‖ea (h7 q 0 j 1) v‖^2 ∂(sp hq):ℝ):ℂ):=by
    simp_rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq];exact integral_complex_ofReal
   rw[hsq1,hsq2,←ofReal_mul,ofReal_re] at hns;have hA:=h9 hp (pm hP i).1 hi
   have hE:=h9 hq (h5 hq (om q) j).1 (hzo j);linarith[mul_pos hA hE]
 · have hT:∃(Q:MvP (Fin q) ℂ) (hQ:Q∈Hb q b),G=ma hp hq h (om p) hQ∧Q≠0:=by
    let bp:=ga hp 0;let bq:=ga hq b
    let c:=fun α β => inner ℂ (ba hp hq h α β) G
    choose z hz using fun α => hz4 (bp.mem α)
    let Q:MvP (Fin q) ℂ:=∑ β,(∑ α,c α β * z α)•bq.vec β
    have hQ:Q∈Hb q b:=Submodule.sum_mem _ fun β _=>(Hb q b).smul_mem _ (bq.mem β)
    have hGeq:G=ma hp hq h (om p) hQ:=by
     rw[←pf hp hq hGH,pq hp hq 0 b h]
     apply Subtype.ext
     simp only[AddSubmonoidClass.coe_finsetSum,SetLike.val_smul]
     change(∑ α,∑ β,c α β • (ba hp hq h α β).1)=ta hp hq (pr 1 Q)
     have hmap:∀{ι : Type}(s:Finset ι) (g : ι → C(Sph p×Sph q,ℂ)),
        ∑ k∈s,ta hp hq (g k)=ta hp hq (∑ k∈s,g k):=by
      classical
      intro ι s g
      induction s using Finset.induction_on with
      | empty=>symm;simpa using te hp hq
      | insert k s hk ih=>rw[sum_insert hk,sum_insert hk,tc,ih]
     have hsm:∀ α β,c α β • (ba hp hq h α β).1 =
        ta hp hq (c α β • pr (bp.vec α) (bq.vec β)) :=
      fun α β => (ts hp hq _ _).symm
     simp_rw[hsm,hmap]
     congr 1;ext x
     simp only[coe_sum,Finset.sum_apply,ContinuousMap.smul_apply,pr,coe_mk,smul_eq_mul,hz,
      show ea Q x.2=∑ β,(∑ α,c α β * z α)*ea (bq.vec β) x.2 from by
        dsimp only[Q];rw[el]
        exact sum_congr rfl fun β _=>es _ _ _,
      eva,show ea (1:MvP (Fin p) ℂ) x.1=1 from map_one _,
      one_mul,sum_mul]
     rw[sum_comm]
     exact sum_congr rfl fun α _ =>sum_congr rfl fun β _=>by ring
    exact⟨Q,hQ,hGeq,fun h0=>hGne (by rw[hGeq];simpa only[h0] using mz hp hq h (om p))⟩
   obtain⟨Q,hQ,rfl,hQne⟩:=hT
   obtain⟨j,hj⟩:=ep (by omega) hQ.1 hQne
   let i:Fin p:=⟨0,hp⟩;have hd:=hb4 hp hq hpq 1 i j (om p) hQ h
   have hdW:=hmi (pb hp hq hpq 1) hWc hWinv (bm p q i j) hGW hd
   let G':=pa hp hq 1 (b-1) (bd hp hq 1 i j (om p) hQ h)
   have h':2∣1+(b-1):=by simpa[show 1+(b-1)=b by omega] using h
   refine⟨1,b-1,by omega,le_rfl,by omega,h',G',
    p5 hp hq hpq 1 hWc hWinv 1 (b-1) hdW,pt _ _ _ _ _,?_⟩
   have hb0:b≠0:=by omega
   have hG'eq:G'=(((q:ℂ)+2*(b:ℂ)-2)⁻¹ * bf p q 1 0 b) •
     ma hp hq h' (h5 hp (om p) i) (pm hQ j):=by
    dsimp only[G',bd];simp only[hb0,dite_true,dite_false,true_or,add_zero,map_add,map_smul]
    have h1z:pa hp hq 1 (b-1) (ma hp hq (by rcases h with ⟨k,hk⟩;exact⟨k+1,by omega⟩)
      (h5 hp (om p) i) (h5 hq hQ j))=0:=by
     have h0:=pn hp hq (show(1,b-1)≠(0+1,b+1) from
      fun e=>by have:=Prod.mk.inj e;omega) (ma hp hq
      (by rcases h with ⟨k,hk⟩;exact⟨k+1,by omega⟩)
      (h5 hp (om p) i) (h5 hq hQ j))
     rwa[pf hp hq (mm hp hq _ _ _)] at h0
    have he1:2∣(0+1)+(b+1):=by rcases h with ⟨k,hk⟩;exact⟨k+1,by omega⟩
    have h1z':pa hp hq 1 (b-1) (tb hp hq (pr (h7 p 0 i 1) (h7 q b j Q)) (pe (h5 hp (om p) i).1
        (h5 hq hQ j).1 he1))=0:=h1z
    have h2e:pa hp hq 1 (b-1) (tb hp hq (pr (h7 p 0 i 1) (pderiv j Q)) (pe (h5 hp (om p) i).1
        (pm hQ j).1 h')) =
      ma hp hq h' (h5 hp (om p) i) (pm hQ j) :=
     pf hp hq (mm hp hq h' (h5 hp (om p) i) (pm hQ j))
    rw[h1z',smul_zero,zero_add,h2e]
    congr 1;dsimp only[bf];push_cast;ring
   intro h0;rw[hG'eq,smul_eq_zero] at h0
   have hcq:((q:ℂ)+2*(b:ℂ)-2)⁻¹ ≠ 0:=inv_ne_zero<|by
    have h1:(1:ℝ)≤q:=Nat.one_le_cast.mpr hq;have h2:(2:ℝ)≤b:=Nat.ofNat_le_cast.mpr hb2
    exact_mod_cast (show(0:ℝ)<(q:ℝ)+2*(b:ℝ)-2 by linarith).ne'
   have hI:=h0.resolve_left (mul_ne_zero hcq (bz p q 0 b).2.1)
   have hns:=congrArg Complex.re (iy hp hq h' h' (h5 hp (om p) i) (pm hQ j)
    (h5 hp (om p) i) (pm hQ j))
   rw[hI,i5 hp hq,zero_re] at hns
   have hsq1:∫ u,ea (h7 p 0 i 1) u *star (ea (h7 p 0 i 1) u)∂(sp hp) =
     ((∫ u,‖ea (h7 p 0 i 1) u‖^2 ∂(sp hp):ℝ):ℂ):=by
    simp_rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq];exact integral_complex_ofReal
   have hsq2:∫ v,ea (pderiv j Q) v*star (ea (pderiv j Q) v)∂(sp hq) =
     ((∫ v,‖ea (pderiv j Q) v‖^2 ∂(sp hq):ℝ):ℂ):=by
    simp_rw[RCLike.star_def,mul_conj,normSq_eq_norm_sq];exact integral_complex_ofReal
   rw[hsq1,hsq2,←ofReal_mul,ofReal_re] at hns
   linarith[mul_pos (h9 hp (h5 hp (om p) i).1 (hzo i)) (h9 hq (pm hQ j).1 hj)]
private lemma ob {p q:ℕ}(hp:1≤p)(hq:1≤q) : ‖ma hp hq ⟨0,rfl⟩ (om p) (om q)‖=1:=by
 have _:=ig hp hq
 have hsq:‖ma hp hq ⟨0,rfl⟩ (om p) (om q)‖^2=1:=by
  change ‖ta hp hq (pr 1 1)‖^2=1;rw[ns]
  have hpt:∀ x:Sph p×Sph q,‖pr 1 1 x‖^2=1:=fun x=>by
   simp[pr,ea]
  simp[hpt]
 nlinarith[norm_nonneg (ma hp hq ⟨0,rfl⟩ (om p) (om q))]
private lemma pir {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) : IsIrreducibleUnitary (pb hp hq hpq 1):=by
 let e₀:Ha hp hq:=ma hp hq ⟨0,rfl⟩ (om p) (om q)
 have he₀:e₀≠0:=fun h=>by
   have:=ob hp hq;change ‖e₀‖=1 at this;simp[h] at this
 have hA:∀(W:Submodule ℂ (Ha hp hq)),IsClosed (W:Set (Ha hp hq)) →
    (∀ g,∀ w∈W,(pb hp hq hpq 1).toHom g w∈W)→W≠⊥→e₀∈W:=by
   intro W hWc hWinv hWne;obtain⟨w,hw,hwne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hWne
   have hex:∃ n:ℕ,∃ a b:ℕ,a+b=n∧∃ G∈W,G∈Hc hp hq a b∧G≠0:=by
    by_contra hall
    refine hwne (ez hp hq fun a b => ?_)
    by_contra hne
    exact hall ⟨a+b,a,b,rfl,pa hp hq a b w,p5 hp hq hpq 1 hWc hWinv a b hw,pt hp hq a b w,hne⟩
   have hE:∀ n:ℕ,(∃ a b:ℕ,a+b=n∧∃ G∈W,G∈Hc hp hq a b∧G≠0) →
      e₀∈W:=fun n=>by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro⟨a,b,hab,G,hGW,hGH,hGne⟩
      have hev:2∣a+b:=by
        by_contra hodd;rw[Hc,dif_neg hodd,mem_bot] at hGH;exact hGne hGH
      by_cases hn0:n=0
      · have ha0:a=0:=by omega
        have hb0:b=0:=by omega
        subst ha0;subst hb0;obtain⟨c,rfl⟩:=hzs hp hq hGH
        have hc:c≠0:=fun h0=>hGne (by simp[h0])
        simpa[smul_smul,inv_mul_cancel₀ hc] using W.smul_mem c⁻¹ hGW
      · have hn2:2≤n:=by rcases hev with ⟨k,hk⟩;omega
        by_cases hboth:1≤a∧1≤b
        · obtain⟨G',hG'W,hG'H,hG'ne⟩ :=b4 hp hq hpq hboth.1 hboth.2 hev hWc hWinv hGW hGH hGne
          exact ih (n-2) (by omega) ⟨a-1,b-1,by omega,G',hG'W,hG'H,hG'ne⟩
        · have hI:(2≤a∧b=0)∨(a=0∧2≤b):=by omega
          obtain⟨a',b',hab',ha'1,hb'1,hev',G1,hG₁W,hG₁H,hG₁ne⟩ :=
           b6 hp hq hpq hev hI hWc hWinv hGW hGH hGne
          obtain⟨G',hG'W,hG'H,hG'ne⟩ :=b4 hp hq hpq ha'1 hb'1 hev' hWc hWinv hG₁W hG₁H hG₁ne
          exact ih (n-2) (by omega) ⟨a'-1,b'-1,by omega,G',hG'W,hG'H,hG'ne⟩
   obtain⟨n,hn⟩:=hex;exact hE n hn
 refine⟨⟨⟨e₀,0,he₀⟩⟩,fun W hWc hWinv => ?_⟩
 by_cases hWb:W=⊥
 · exact Or.inl hWb
 · refine Or.inr ?_
   have _:CompleteSpace W:=hWc.completeSpace_coe
   by_contra hWt
   have hT:Wᗮ ≠ ⊥:=fun h0=>hWt<|by
    rw[←W.orthogonal_orthogonal,h0,bot_orthogonal_eq_top]
   have hWo_inv:∀ g,∀ u∈Wᗮ,(pb hp hq hpq 1).toHom g u∈Wᗮ := fun g u hu=>by
    rw[mem_orthogonal'] at hu ⊢;intro z hz
    have h1:=((pb hp hq hpq 1).toHom g⁻¹).inner_map_map ((pb hp hq hpq 1).toHom g u) z
    have h2:(pb hp hq hpq 1).toHom g⁻¹ ((pb hp hq hpq 1).toHom g u)=u:=by
      change((pb hp hq hpq 1).toHom g⁻¹ * (pb hp hq hpq 1).toHom g) u=u
      rw[←map_mul,inv_mul_cancel,map_one];rfl
    rw[←h1,h2];exact hu _ (hWinv g⁻¹ z hz)
   have h1:=hA W hWc hWinv hWb;have h2:=hA Wᗮ (isClosed_orthogonal W) hWo_inv hT
   exact he₀ (inner_self_eq_zero.mp ((mem_orthogonal' W e₀).mp h2 e₀ h1))
private def cc (p q:ℕ):ℕ→Finset (List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ))
 | 0=>{[]}
 | k+1 =>
   open Classical in
   cc p q k ∪
    ((Finset.univ:Finset (Fin p×Fin p)).biUnion fun ij =>
     (cc p q k).image fun D=>ro p q ij.1 ij.2 :: ro p q ij.1 ij.2 :: D) ∪
    ((Finset.univ:Finset (Fin q×Fin q)).biUnion fun ij =>
     (cc p q k).image fun D=>rc p q ij.1 ij.2 :: rc p q ij.1 ij.2 :: D)
private lemma cm (p q:ℕ) : ∀(N:ℕ) {D},D∈cc p q N→∀ X∈D,X∈sopq p q
 | 0,_,hD,_,hX=>by simp[cc] at hD;subst hD;cases hX
 | k+1,D,hD,X,hX=>by
   classical
   simp only[cc,mem_union,mem_biUnion,mem_univ,true_and,mem_image] at hD
   rcases hD with (h0 | ⟨⟨i₁,i₂⟩,D0,hD0,rfl⟩) | ⟨⟨j1,j2⟩,D0,hD0,rfl⟩
   · exact cm p q k h0 X hX
   · simp only[List.mem_cons] at hX
     rcases hX with rfl | rfl | hX0
     · exact rm p q i₁ i₂
     · exact rm p q i₁ i₂
     · exact cm p q k hD0 X hX0
   · simp only[List.mem_cons] at hX
     rcases hX with rfl | rfl | hX0
     · exact ra p q j1 j2
     · exact ra p q j1 j2
     · exact cm p q k hD0 X hX0
private lemma c2 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  (ν : ℝ) (N:ℕ) {v:Ha hp hq}(hv:ISV p q (pb hp hq hpq ν) v)
  (w:List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ)→Ha hp hq)
  (hw:∀ D∈cc p q N,HDW p q (pb hp hq hpq ν) D v (w D))
  (a b:ℕ) :
  (1+max 0 (cf p a)+max 0 (cf q b))^N*‖pa hp hq a b v‖ ≤
    (1+(p:ℝ)^2+(q:ℝ)^2)^N*∑ D∈cc p q N,‖w D‖:=by
 classical
 let _:=hv
 have hsingle:∀(u:Ha hp hq) (uL:Fin p→Fin p→Ha hp hq) (uR:Fin q→Fin q→Ha hp hq),
    (∀ i₁ i₂,∃ u₁,HDW p q (pb hp hq hpq ν) [ro p q i₁ i₂] u u₁ ∧
      HDW p q (pb hp hq hpq ν) [ro p q i₁ i₂] u₁ (uL i₁ i₂)) →
    (∀ j1 j2,∃ u₁,HDW p q (pb hp hq hpq ν) [rc p q j1 j2] u u₁ ∧
      HDW p q (pb hp hq hpq ν) [rc p q j1 j2] u₁ (uR j1 j2)) →
    (1+max 0 (cf p a)+max 0 (cf q b))*‖pa hp hq a b u‖ ≤‖pa hp hq a b u‖ +
        (∑ ij:Fin p×Fin p,‖pa hp hq a b (uL ij.1 ij.2)‖) +
        (∑ ij:Fin q×Fin q,‖pa hp hq a b (uR ij.1 ij.2)‖):=by
  intro u uL uR hL hR;choose uL1 huL1 using hL;choose uR1 huR1 using hR
  have hpL:((max 0 (cf p a):ℝ):ℂ)•pa hp hq a b u =
      (-(1/2:ℂ)) • ∑ i₁,∑ i₂,pa hp hq a b (uL i₁ i₂):=by
    rw[(ch hp hq a b u).1]
    refine ext_inner_left ℂ fun y => ?_
    rw[iq hp hq,←ia, ← i7 hp hq hpq ν huL1 (pt hp hq a b y),ia,map_smul,map_sum];simp_rw[map_sum]
  have hpR:((max 0 (cf q b):ℝ):ℂ)•pa hp hq a b u =
      (-(1/2:ℂ)) • ∑ j1,∑ j2,pa hp hq a b (uR j1 j2):=by
    rw[(ch hp hq a b u).2]
    refine ext_inner_left ℂ fun y => ?_
    rw[iq hp hq,←ia, ← i8 hp hq hpq ν huR1 (pt hp hq a b y),ia,map_smul,map_sum];simp_rw[map_sum]
  have hnL:max 0 (cf p a)*‖pa hp hq a b u‖ ≤
      ∑ ij:Fin p×Fin p,‖pa hp hq a b (uL ij.1 ij.2)‖:=by
    have h:=congrArg norm hpL
    rw[norm_smul,norm_smul,norm_real,norm_eq_abs,
      abs_of_nonneg (le_max_left _ _),show ‖(-(1/2:ℂ))‖=1/2 by norm_num] at h
    have hle:‖∑ i₁:Fin p,∑ i₂:Fin p,pa hp hq a b (uL i₁ i₂)‖ ≤
        ∑ ij:Fin p×Fin p,‖pa hp hq a b (uL ij.1 ij.2)‖:=by
      rw[Fintype.sum_prod_type]
      exact(norm_sum_le _ _).trans (sum_le_sum fun _ _=>norm_sum_le _ _)
    have hnn:0≤∑ ij:Fin p×Fin p,‖pa hp hq a b (uL ij.1 ij.2)‖ :=sum_nonneg fun _ _=>norm_nonneg _
    linarith
  have hnR:max 0 (cf q b)*‖pa hp hq a b u‖ ≤
      ∑ ij:Fin q×Fin q,‖pa hp hq a b (uR ij.1 ij.2)‖:=by
    have h:=congrArg norm hpR
    rw[norm_smul,norm_smul,norm_real,norm_eq_abs,
      abs_of_nonneg (le_max_left _ _),show ‖(-(1/2:ℂ))‖=1/2 by norm_num] at h
    have hle:‖∑ j1:Fin q,∑ j2:Fin q,pa hp hq a b (uR j1 j2)‖ ≤
        ∑ ij:Fin q×Fin q,‖pa hp hq a b (uR ij.1 ij.2)‖:=by
      rw[Fintype.sum_prod_type]
      exact(norm_sum_le _ _).trans (sum_le_sum fun _ _=>norm_sum_le _ _)
    have hnn:0≤∑ ij:Fin q×Fin q,‖pa hp hq a b (uR ij.1 ij.2)‖ :=sum_nonneg fun _ _=>norm_nonneg _
    linarith
  linarith
 let K:ℝ:=1+(p:ℝ)^2+(q:ℝ)^2;let c:ℝ:=1+max 0 (cf p a)+max 0 (cf q b)
 have hI:∀ k:ℕ,(∀ D∈cc p q k,HDW p q (pb hp hq hpq ν) D v (w D)) →
    c^k*‖pa hp hq a b v‖≤K^k*∑ D∈cc p q k,‖pa hp hq a b (w D)‖:=by
  intro k
  induction k with
  | zero =>
    intro hwk;classical
    have heq:w []=v:=hu5 (pb hp hq hpq ν) (by simp) (hwk [] (by simp[cc])) (.nil v)
    simp[cc,heq]
  | succ k ih =>
    intro hwk;classical
    have hmem0:∀ D∈cc p q k,D∈cc p q (k+1):=fun D hD=>by
      classical
      exact mem_union_left _ (mem_union_left _ hD)
    have hA:∀(i₁ i₂:Fin p) {D},D∈cc p q k →
        ro p q i₁ i₂ :: ro p q i₁ i₂ :: D∈cc p q (k+1):=fun i₁ i₂ {D} hD=>by
      classical
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨(i₁,i₂),mem_univ _,
          mem_image.mpr ⟨D,hD,rfl⟩⟩))
    have hE:∀(j1 j2:Fin q) {D},D∈cc p q k →
        rc p q j1 j2 :: rc p q j1 j2 :: D∈cc p q (k+1):=fun j1 j2 {D} hD=>by
      classical
      exact mem_union_right _ (mem_biUnion.mpr ⟨(j1,j2),mem_univ _,mem_image.mpr ⟨D,hD,rfl⟩⟩)
    let f:List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ)→ℝ :=fun D=>‖pa hp hq a b (w D)‖
    let S1:=∑ D∈cc p q (k+1),f D
    have hstep:∑ D∈cc p q k,c*f D≤K*S1:=by
      have h1:∑ D∈cc p q k,c*f D ≤(∑ D∈cc p q k,f D) +(∑ ij:Fin p×Fin p,∑ D∈cc p q k,
              f (ro p q ij.1 ij.2 :: ro p q ij.1 ij.2 :: D)) +
            (∑ ij:Fin q×Fin q,∑ D∈cc p q k,
              f (rc p q ij.1 ij.2 :: rc p q ij.1 ij.2 :: D)):=by
        rw[sum_comm (s:=Finset.univ) (t:=cc p q k),
          sum_comm (s:=Finset.univ) (t:=cc p q k),
          ← sum_add_distrib,←sum_add_distrib]
        refine sum_le_sum fun D hD =>
          hsingle (w D) (fun i₁ i₂=>w (ro p q i₁ i₂ :: ro p q i₁ i₂ :: D))
            (fun j1 j2=>w (rc p q j1 j2 :: rc p q j1 j2 :: D))
            (fun i₁ i₂ => ?_) (fun j1 j2 => ?_)
        · cases hwk _ (hA i₁ i₂ hD) with
          | cons _ _ _ u₁ _ h1 hd2 =>
            cases h1 with
            | cons _ _ _ u₀ _ h0 hd1 =>
              have hu₀:u₀=w D:=hu5 (pb hp hq hpq ν) (cm p q k hD) h0 (hwk D (hmem0 D hD));subst hu₀
              exact⟨u₁,.cons _ [] _ _ _ (.nil _) hd1,.cons _ [] _ _ _ (.nil _) hd2⟩
        · cases hwk _ (hE j1 j2 hD) with
          | cons _ _ _ u₁ _ h1 hd2 =>
            cases h1 with
            | cons _ _ _ u₀ _ h0 hd1 =>
              have hu₀:u₀=w D:=hu5 (pb hp hq hpq ν) (cm p q k hD) h0 (hwk D (hmem0 D hD));subst hu₀
              exact⟨u₁,.cons _ [] _ _ _ (.nil _) hd1,.cons _ [] _ _ _ (.nil _) hd2⟩
      have hb0:∑ D∈cc p q k,f D≤S1 :=
        sum_le_sum_of_subset_of_nonneg (fun D hD=>hmem0 D hD) fun _ _ _=>norm_nonneg _
      have hbL:∀ ij:Fin p×Fin p,
          ∑ D∈cc p q k,f (ro p q ij.1 ij.2 :: ro p q ij.1 ij.2 :: D)≤S1 :=
        fun ij=>by
          have hinj:∀ D1∈cc p q k,∀ D2∈cc p q k,ro p q ij.1 ij.2 :: ro p q ij.1 ij.2 :: D1 =
               ro p q ij.1 ij.2 :: ro p q ij.1 ij.2 :: D2→D1=D2:=by simp
          rw[←sum_image hinj]
          exact sum_le_sum_of_subset_of_nonneg
            (fun _ h=>by
              rcases mem_image.mp h with ⟨D,hD,rfl⟩;exact hA ij.1 ij.2 hD)
            fun _ _ _=>norm_nonneg _
      have hbR:∀ ij:Fin q×Fin q,
          ∑ D∈cc p q k,f (rc p q ij.1 ij.2 :: rc p q ij.1 ij.2 :: D)≤S1 :=
        fun ij=>by
          have hinj:∀ D1∈cc p q k,∀ D2∈cc p q k,rc p q ij.1 ij.2 :: rc p q ij.1 ij.2 :: D1 =
               rc p q ij.1 ij.2 :: rc p q ij.1 ij.2 :: D2→D1=D2:=by simp
          rw[←sum_image hinj]
          exact sum_le_sum_of_subset_of_nonneg
            (fun _ h=>by
              rcases mem_image.mp h with ⟨D,hD,rfl⟩;exact hE ij.1 ij.2 hD)
            fun _ _ _=>norm_nonneg _
      have hsL:(∑ ij:Fin p×Fin p,∑ D∈cc p q k,
          f (ro p q ij.1 ij.2 :: ro p q ij.1 ij.2 :: D))≤(p:ℝ)^2*S1 :=
        (sum_le_sum fun ij _=>hbL ij).trans (le_of_eq (by simp[sq,mul_assoc]))
      have hsR:(∑ ij:Fin q×Fin q,∑ D∈cc p q k,
          f (rc p q ij.1 ij.2 :: rc p q ij.1 ij.2 :: D))≤(q:ℝ)^2*S1 :=
        (sum_le_sum fun ij _=>hbR ij).trans (le_of_eq (by simp[sq,mul_assoc]))
      dsimp only[K];linarith
    calc c^(k+1)*‖pa hp hq a b v‖
        = c*(c^k*‖pa hp hq a b v‖):=by rw[pow_succ'];ring
      _ ≤ c*(K^k*∑ D∈cc p q k,f D) :=
          mul_le_mul_of_nonneg_left (ih fun D hD=>hwk D (hmem0 D hD)) (by dsimp only[c];positivity)
      _ = K^k*∑ D∈cc p q k,c*f D:=by rw[←mul_sum];ring
      _ ≤ K^k*(K*S1):=mul_le_mul_of_nonneg_left hstep (by dsimp only[K];positivity)
      _ = K^(k+1)*S1:=by rw[pow_succ'];ring
 exact(hI N hw).trans (mul_le_mul_of_nonneg_left
  (sum_le_sum fun D _=>np hp hq a b (w D))
  (by dsimp only[K];positivity))
private lemma sx {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
   (ν : ℝ) (M:ℕ) {v:Ha hp hq}(hv:ISV p q (pb hp hq hpq ν) v)
   (w:List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ)→Ha hp hq)
   (hw:∀ D∈cc p q M,HDW p q (pb hp hq hpq ν) D v (w D))
   (a b:ℕ) :
   ((a+1:ℝ)^M*(b+1:ℝ)^M)*‖pa hp hq a b v‖ ≤
     (4*(1+(p:ℝ)^2+(q:ℝ)^2))^M*∑ D∈cc p q M,‖w D‖:=by
 by_cases h0:pa hp hq a b v=0
 · rw[h0,norm_zero,mul_zero]
   exact mul_nonneg (by positivity) (sum_nonneg fun _ _=>norm_nonneg _)
 · have hca:(a+1:ℝ)^2≤4*(1+max 0 (cf p a)+max 0 (cf q b)):=by
     have hm2:0≤max 0 (cf q b):=le_max_left _ _
     by_cases hp2:2≤p
     · have hp':(2:ℝ)≤p:=Nat.ofNat_le_cast.mpr hp2
       have hge:(a:ℝ)^2≤max 0 (cf p a) :=
         le_trans (by dsimp only[cf];nlinarith[cast_nonneg (α := ℝ) a]) (le_max_right _ _)
       nlinarith[sq_nonneg ((a:ℝ)-1)]
     · have ha1:a≤1:=by
         by_contra ha2
         exact h0 (pp hp hq (Or.inl ⟨by omega,by omega⟩) v)
       have ha':(a:ℝ)≤1:=by exact_mod_cast ha1
       nlinarith[cast_nonneg (α := ℝ) a,le_max_left (0:ℝ) (cf p a)]
   have hcb:(b+1:ℝ)^2≤4*(1+max 0 (cf p a)+max 0 (cf q b)):=by
     have hm1:0≤max 0 (cf p a):=le_max_left _ _
     by_cases hq2:2≤q
     · have hq':(2:ℝ)≤q:=Nat.ofNat_le_cast.mpr hq2
       have hge:(b:ℝ)^2≤max 0 (cf q b) :=
         le_trans (by dsimp only[cf];nlinarith[cast_nonneg (α := ℝ) b]) (le_max_right _ _)
       nlinarith[sq_nonneg ((b:ℝ)-1)]
     · have hb1:b≤1:=by
         by_contra hb2
         exact h0 (pp hp hq (Or.inr ⟨by omega,by omega⟩) v)
       have hb':(b:ℝ)≤1:=by exact_mod_cast hb1
       nlinarith[cast_nonneg (α := ℝ) b,le_max_left (0:ℝ) (cf q b)]
   let c:=1+max 0 (cf p a)+max 0 (cf q b)
   have hprod:(a+1:ℝ)*(b+1:ℝ)≤4*c:=by
     refine nonneg_le_nonneg_of_sq_le_sq (by dsimp only[c];positivity) ?_
     nlinarith[hca,hcb,sq_nonneg (a+1:ℝ),sq_nonneg (b+1:ℝ)]
   have hpow:(a+1:ℝ)^M*(b+1:ℝ)^M≤4^M*c^M:=by
     rw[←mul_pow,←mul_pow]
     exact pow_le_pow_left₀ (by positivity) hprod M
   calc ((a+1:ℝ)^M*(b+1:ℝ)^M)*‖pa hp hq a b v‖
       ≤ (4^M*c^M)*‖pa hp hq a b v‖ :=mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
     _ = 4^M*(c^M*‖pa hp hq a b v‖):=by ring
     _ ≤ 4^M*((1+(p:ℝ)^2+(q:ℝ)^2)^M*∑ D∈cc p q M,‖w D‖) :=
         mul_le_mul_of_nonneg_left (c2 hp hq hpq ν M hv w hw a b) (by positivity)
     _ = (4*(1+(p:ℝ)^2+(q:ℝ)^2))^M*∑ D∈cc p q M,‖w D‖:=by
         rw[mul_pow];ring
private lemma sn : Summable (fun ab:ℕ×ℕ=>((ab.1+1:ℝ)^2)⁻¹ * ((ab.2+1:ℝ)^2)⁻¹):=by
 have h1:Summable (fun n:ℕ=>((n+1:ℝ)^2)⁻¹):=by
  have hs:Summable (fun n:ℕ=>((n:ℝ)^2)⁻¹) :=Real.summable_nat_pow_inv.mpr one_lt_two
  have hs1:=(summable_nat_add_iff 1).mpr hs
  exact hs1.congr fun n=>by push_cast;rfl
 exact h1.mul_of_nonneg h1 (fun _=>by positivity) (fun _=>by positivity)
private def pw (r:ℝ):ℂ :=((r:ℂ)-I)/((r:ℂ)+I)
private lemma pai (r:ℝ):(r:ℂ)+I≠0:=fun h=>by
 have hi:=congrArg Complex.im h;simp at hi
private lemma p2 (r:ℝ) : pw r*((r:ℂ)+I)=(r:ℂ)-I :=div_mul_cancel₀ _ (pai r)
private lemma pha (r:ℝ):‖pw r‖=1:=by
 dsimp only[pw]
 have hconj:star ((r:ℂ)+I)=(r:ℂ)-I:=by
  simp[conj_ofReal,sub_eq_add_neg]
 rw[norm_div,←hconj,norm_star];exact div_self (norm_ne_zero_iff.mpr (pai r))
private lemma pno (r:ℝ):pw r≠1:=fun h=>by
 have hm:=p2 r;rw[h,one_mul] at hm;have hi:=congrArg Complex.im hm;simp at hi;norm_num at hi
private def kc (m u:ℕ):ℂ :=∏ t∈range u,pw ((m:ℝ)/2+2*(t:ℝ))
private def kb (d:ℤ)(k:ℕ):ℂ :=∏ t∈range k,pw ((d:ℝ)/2+1+2*(t:ℝ))
private def ka (p q a b:ℕ):ℂ :=kc (p+q-2) ((a+b)/2) *
 if b≤a then kb ((p:ℤ)-(q:ℤ)) ((a-b)/2)
 else kb ((q:ℤ)-(p:ℤ)) ((b-a)/2)
private lemma kn (p q a b:ℕ):‖ka p q a b‖=1:=by
 have hr:∀ m u,‖kc m u‖=1:=fun m u=>by
  simp[kc,norm_prod,pha]
 have ha:∀ d k,‖kb d k‖=1:=fun d k=>by
  simp[kb,norm_prod,pha]
 dsimp only[ka];rw[norm_mul,hr]
 split_ifs <;> simp[ha]
private lemma kz (p q:ℕ):ka p q 0 0=1:=by
 simp[ka,kc,kb]
private lemma ko (p q:ℕ):ka p q 1 1≠1:=by
 have heq:ka p q 1 1=pw (((p+q-2:ℕ):ℝ)/2):=by
  simp[ka,kc,kb]
 rw[heq];exact pno _
private lemma kf (p q a b:ℕ)(hp:1≤p)(hq:1≤q)(h:2∣a+b) : ka p q (a+1) (b+1)*bj p q 1 a b =
       ka p q a b*bj p q (-1) a b ∧
     (b≠0→ka p q (a+1) (b-1)*bf p q 1 a b =ka p q a b*bf p q (-1) a b) ∧
     (a≠0→ka p q (a-1) (b+1)*bh p q 1 a b =ka p q a b*bh p q (-1) a b) ∧
     (a≠0→b≠0→ka p q (a-1) (b-1)*bk p q 1 a b =
       ka p q a b*bk p q (-1) a b):=by
 let m:=p+q-2
 have hE:((m:ℕ):ℂ)=(p:ℂ)+(q:ℂ)-2:=by
   have h2:2≤p+q:=by omega
   simp[m,cast_sub h2,cast_add]
 rcases h with ⟨u,hu⟩
 refine⟨?_,fun hb => ?_,fun ha => ?_,fun ha hb => ?_⟩
 · have hZ:((a+1)+(b+1))/2=u+1:=by omega
   have z0:(a+b)/2=u:=by omega
   have hrad:kc m (u+1)=kc m u*pw ((m:ℝ)/2+2*(u:ℝ)) :=prod_range_succ _ u
   have hV:(if b+1≤a+1 then kb ((p:ℤ)-q) (((a+1)-(b+1))/2) else kb ((q:ℤ)-p) (((b+1)-(a+1))/2)) =
       (if b≤a then kb ((p:ℤ)-q) ((a-b)/2)
       else kb ((q:ℤ)-p) ((b-a)/2)):=by
     by_cases hba:b≤a <;> simp[hba]
   have hc1:bj p q 1 a b=(((m:ℝ)/2+2*(u:ℝ):ℝ):ℂ)+I:=by
     have hu':(a:ℂ)+(b:ℂ)=2*(u:ℂ):=by exact_mod_cast hu
     dsimp only[bj,m];push_cast;linear_combination hu'
   have hc2:bj p q (-1) a b=(((m:ℝ)/2+2*(u:ℝ):ℝ):ℂ)-I:=by
     have hu':(a:ℂ)+(b:ℂ)=2*(u:ℂ):=by exact_mod_cast hu
     dsimp only[bj,m];push_cast;linear_combination hu'
   change kc m (((a+1)+(b+1))/2)*_*_=kc m ((a+b)/2)*_*_;rw[hZ,z0,hV,hrad,hc1,hc2]
   linear_combination kc m u *(if b≤a then kb ((p:ℤ)-q) ((a-b)/2) else kb ((q:ℤ)-p) ((b-a)/2)) *
     p2 ((m:ℝ)/2+2*(u:ℝ))
 · have hsum:(a+1)+(b-1)=a+b:=by omega
   by_cases hba:b≤a
   · obtain⟨k,hk⟩:∃ k:ℕ,a-b=2*k:=⟨(a-b)/2,by omega⟩
     have hd0:(a-b)/2=k:=by omega
     have hd1:((a+1)-(b-1))/2=k+1:=by omega
     have hW:b-1≤a+1:=by omega
     let r:ℝ:=(((p:ℤ)-(q:ℤ):ℤ):ℝ)/2+1+2*(k:ℝ)
     have hV:kb ((p:ℤ)-q) (k+1)=kb ((p:ℤ)-q) k*pw r :=prod_range_succ _ k
     have hA:(r:ℂ)=((m:ℕ):ℂ)/2+(a:ℂ)-(b:ℂ)-(q:ℂ)+2:=by
       have hab:(a:ℂ)=(b:ℂ)+2*(k:ℂ):=by
         exact_mod_cast (show a=b+2*k by omega)
       dsimp only[r];push_cast;rw[hE];linear_combination -hab
     have hc1:bf p q 1 a b=(r:ℂ)+I:=by
       dsimp only[bf,m];rw[←hA];simp
     have hc2:bf p q (-1) a b=(r:ℂ)-I:=by
       dsimp only[bf,m];rw[←hA];simp[sub_eq_add_neg]
     change kc m (((a+1)+(b-1))/2)*_*_=kc m ((a+b)/2)*_*_
     rw[hsum,if_pos hW,if_pos hba,hd0,hd1,hV,hc1,hc2]
     linear_combination kc m ((a+b)/2)*kb ((p:ℤ)-q) k*p2 r
   · obtain⟨k,hk⟩:∃ k:ℕ,b-a=2*(k+1):=⟨(b-a)/2-1,by omega⟩
     have hd0:(b-a)/2=k+1:=by omega
     let r:ℝ:=(((q:ℤ)-(p:ℤ):ℤ):ℝ)/2+1+2*(k:ℝ)
     have hT:(if b-1≤a+1 then kb ((p:ℤ)-q) (((a+1)-(b-1))/2)
         else kb ((q:ℤ)-p) (((b-1)-(a+1))/2))=kb ((q:ℤ)-p) k:=by
       by_cases h1:b-1≤a+1
       · have hk0:k=0:=by omega
         have h0:((a+1)-(b-1))/2=0:=by omega
         rw[if_pos h1,hk0,h0];rfl
       · have h0:((b-1)-(a+1))/2=k:=by omega
         rw[if_neg h1,h0]
     have hI:kb ((q:ℤ)-p) (k+1)=kb ((q:ℤ)-p) k*pw r :=prod_range_succ _ k
     have hA : -(r:ℂ)=((m:ℕ):ℂ)/2+(a:ℂ)-(b:ℂ)-(q:ℂ)+2:=by
       have hab:(b:ℂ)=(a:ℂ)+2*((k:ℂ)+1):=by
         exact_mod_cast (show b=a+2*(k+1) by omega)
       dsimp only[r];push_cast;rw[hE];linear_combination hab
     have hc1:bf p q 1 a b = -((r:ℂ)-I):=by
       dsimp only[bf,m];rw[←hA];simp;ring
     have hc2:bf p q (-1) a b = -((r:ℂ)+I):=by
       dsimp only[bf,m];rw[←hA];simp;ring
     change kc m (((a+1)+(b-1))/2)*_*_=kc m ((a+b)/2)*_*_;rw[hsum,hT,if_neg hba,hd0,hI,hc1,hc2]
     linear_combination kc m ((a+b)/2)*kb ((q:ℤ)-p) k*p2 r
 · have hsum:(a-1)+(b+1)=a+b:=by omega
   by_cases hab:a≤b
   · obtain⟨k,hk⟩:∃ k:ℕ,b-a=2*k:=⟨(b-a)/2,by omega⟩
     have hd0:(b-a)/2=k:=by omega
     have hd1:((b+1)-(a-1))/2=k+1:=by omega
     have z1:¬(b+1≤a-1):=by omega
     let r:ℝ:=(((q:ℤ)-(p:ℤ):ℤ):ℝ)/2+1+2*(k:ℝ)
     have hI:(if b≤a then kb ((p:ℤ)-q) ((a-b)/2)
         else kb ((q:ℤ)-p) ((b-a)/2))=kb ((q:ℤ)-p) k:=by
       by_cases hba:b≤a
       · have hk0:k=0:=by omega
         have h0:(a-b)/2=0:=by omega
         simp[if_pos hba,hk0,h0,kb]
       · simp[if_neg hba,hd0]
     have hT:kb ((q:ℤ)-p) (k+1)=kb ((q:ℤ)-p) k*pw r :=prod_range_succ _ k
     have hA:(r:ℂ)=((m:ℕ):ℂ)/2+(b:ℂ)-(a:ℂ)-(p:ℂ)+2:=by
       have hba':(b:ℂ)=(a:ℂ)+2*(k:ℂ):=by
         exact_mod_cast (show b=a+2*k by omega)
       dsimp only[r];push_cast;rw[hE];linear_combination -hba'
     have hc1:bh p q 1 a b=(r:ℂ)+I:=by
       dsimp only[bh,m];rw[←hA];simp
     have hc2:bh p q (-1) a b=(r:ℂ)-I:=by
       dsimp only[bh,m];rw[←hA];simp[sub_eq_add_neg]
     change kc m (((a-1)+(b+1))/2)*_*_=kc m ((a+b)/2)*_*_;rw[hsum,if_neg z1,hd1,hI,hT,hc1,hc2]
     linear_combination kc m ((a+b)/2)*kb ((q:ℤ)-p) k*p2 r
   · obtain⟨k,hk⟩:∃ k:ℕ,a-b=2*(k+1):=⟨(a-b)/2-1,by omega⟩
     have hba:b≤a:=by omega
     have hd0:(a-b)/2=k+1:=by omega
     have hW:b+1≤a-1:=by omega
     have hd1:((a-1)-(b+1))/2=k:=by omega
     let r:ℝ:=(((p:ℤ)-(q:ℤ):ℤ):ℝ)/2+1+2*(k:ℝ)
     have hI:kb ((p:ℤ)-q) (k+1)=kb ((p:ℤ)-q) k*pw r :=prod_range_succ _ k
     have hA : -(r:ℂ)=((m:ℕ):ℂ)/2+(b:ℂ)-(a:ℂ)-(p:ℂ)+2:=by
       have hab':(a:ℂ)=(b:ℂ)+2*((k:ℂ)+1):=by
         exact_mod_cast (show a=b+2*(k+1) by omega)
       dsimp only[r];push_cast;rw[hE];linear_combination hab'
     have hc1:bh p q 1 a b = -((r:ℂ)-I):=by
       dsimp only[bh,m];rw[←hA];simp;ring
     have hc2:bh p q (-1) a b = -((r:ℂ)+I):=by
       dsimp only[bh,m];rw[←hA];simp;ring
     change kc m (((a-1)+(b+1))/2)*_*_=kc m ((a+b)/2)*_*_
     rw[hsum,if_pos hW,hd1,if_pos hba,hd0,hI,hc1,hc2]
     linear_combination kc m ((a+b)/2)*kb ((p:ℤ)-q) k*p2 r
 · obtain⟨u',rfl⟩:∃ u',u=u'+1:=⟨u-1,by omega⟩
   have hd1:((a-1)+(b-1))/2=u':=by omega
   have hd0:(a+b)/2=u'+1:=by omega
   let r:ℝ:=(m:ℝ)/2+2*(u':ℝ);have hrad:kc m (u'+1)=kc m u'*pw r:=prod_range_succ _ u'
   have hV:(if b-1≤a-1 then kb ((p:ℤ)-q) (((a-1)-(b-1))/2) else kb ((q:ℤ)-p) (((b-1)-(a-1))/2)) =
       (if b≤a then kb ((p:ℤ)-q) ((a-b)/2)
       else kb ((q:ℤ)-p) ((b-a)/2)):=by
     have hs1:(a-1)-(b-1)=a-b:=by omega
     have hs2:(b-1)-(a-1)=b-a:=by omega
     have z2:b-1≤a-1↔b≤a:=by omega
     simp[hs1,hs2,z2]
   have hA : -(r:ℂ)=((m:ℕ):ℂ)/2-(a:ℂ)-(b:ℂ)-(p:ℂ)-(q:ℂ)+4:=by
     have hu':(a:ℂ)+(b:ℂ)=2*((u':ℂ)+1):=by exact_mod_cast hu
     dsimp only[r];push_cast;rw[hE];linear_combination hu'
   have hc1:bk p q 1 a b = -((r:ℂ)-I):=by
     dsimp only[bk,m];rw[←hA];simp;ring
   have hc2:bk p q (-1) a b = -((r:ℂ)+I):=by
     dsimp only[bk,m];rw[←hA];simp;ring
   change kc m (((a-1)+(b-1))/2)*_*_=kc m ((a+b)/2)*_*_;rw[hd1,hd0,hV,hrad,hc1,hc2]
   linear_combination kc m u' *(if b≤a then kb ((p:ℤ)-q) ((a-b)/2)
      else kb ((q:ℤ)-p) ((b-a)/2))*p2 r
private def ks {p q:ℕ}(hp:1≤p)(hq:1≤q) : Ha hp hq →L[ℂ] Ha hp hq :=
 md hp hq (fun ab=>ka p q ab.1 ab.2) zero_le_one fun ab=>(kn p q ab.1 ab.2).le
private def kg {p q:ℕ}(hp:1≤p)(hq:1≤q) : Ha hp hq →L[ℂ] Ha hp hq :=
 md hp hq (fun ab=>star (ka p q ab.1 ab.2)) zero_le_one fun ab=>by rw[norm_star,kn]
private lemma pro {p q:ℕ}(hp:1≤p)(hq:1≤q)(a b:ℕ) (F:Ha hp hq) :
  pa hp hq a b (ks hp hq F)=ka p q a b•pa hp hq a b F :=
 pl hp hq _ zero_le_one (fun ab=>(kn p q ab.1 ab.2).le) a b F
private lemma kk {p q:ℕ}(hp:1≤p)(hq:1≤q) (F:Ha hp hq) : kg hp hq (ks hp hq F)=F:=by
 refine sub_eq_zero.mp (ez hp hq fun a b => ?_)
 rw[map_sub];dsimp only[kg]
 rw[pl,pro,smul_smul,RCLike.star_def,conj_mul',kn,ofReal_one,one_pow,one_smul,sub_self]
private lemma nk {p q:ℕ}(hp:1≤p)(hq:1≤q) (F:Ha hp hq) : ‖ks hp hq F‖=‖F‖ :=
 le_antisymm ((sw hp hq _ zero_le_one
   (fun ab=>(kn p q ab.1 ab.2).le) F).2.trans (by simp))
  (calc ‖F‖=‖kg hp hq (ks hp hq F)‖:=by rw[kk]
   _ ≤ 1*‖ks hp hq F‖:=(sw hp hq _ zero_le_one (fun ab=>by rw[norm_star,kn]) _).2
   _ = ‖ks hp hq F‖:=one_mul _)
private lemma kj {p q:ℕ}(hp:1≤p)(hq:1≤q) (i:Fin p) (j:Fin q) (a b:ℕ) (F:Ha hp hq) :
   ks hp hq (db hp hq 1 i j a b F) =
     db hp hq (-1) i j a b (ks hp hq F):=by
 have hA:∀ c d G,ks hp hq (pa hp hq c d G) =
     ka p q c d•pa hp hq c d G:=fun c d G=>by
   refine sub_eq_zero.mp (ez hp hq fun c' d' => ?_)
   rw[map_sub,pro,map_smul]
   by_cases he:(c',d')=(c,d)
   · cases he;rw[sub_self]
   · rw[pn hp hq he,smul_zero,smul_zero,sub_self]
 have hM:mu hp hq i j a b (ks hp hq F) =
     ka p q a b•mu hp hq i j a b F:=by
   have hhc:h6 hp hq a b (ks hp hq F)=ka p q a b•h6 hp hq a b F:=by
     apply ti hp hq
     have h1:=congrArg Subtype.val (th hp hq a b (ks hp hq F))
     have h2:=congrArg Subtype.val (th hp hq a b F);rw[pro] at h1
     exact h1.trans ((congrArg (ka p q a b • ·) h2.symm).trans (ts hp hq _ _).symm)
   let mf:Ha hp hq→C(Sph p×Sph q,ℂ):=fun G =>
     ⟨fun x=>(x.1.1 i:ℂ)*(x.2.1 j:ℂ)*h6 hp hq a b G x,
       ((continuous_ofReal.comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_ofReal.comp ((continuous_apply j).comp
         (continuous_subtype_val.comp continuous_snd)))).mul (h6 hp hq a b G).continuous⟩
   apply Subtype.ext
   change ta hp hq (mf (ks hp hq F))=ka p q a b•ta hp hq (mf F)
   rw[←ts];exact congrArg (ta hp hq) (ContinuousMap.ext fun x=>by
     simp[mf,hhc];ring)
 by_cases h:2∣a+b
 · obtain⟨r1,r2,r3,r4⟩:=kf p q a b hp hq h
   dsimp only[db];simp only[map_add,map_smul,hA,hM,smul_smul]
   refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
     (by rw[mul_comm (bj _ _ 1 _ _),r1,mul_comm (ka p q a b)]) ?_) ?_) ?_
   · by_cases hb:b=0
     · simp[hb]
     · simp only[if_neg hb,map_smul,hA,smul_smul,
        mul_comm (bf p q 1 a b),r2 hb,mul_comm (ka p q a b)]
   · by_cases ha:a=0
     · simp[ha]
     · simp only[if_neg ha,map_smul,hA,smul_smul,
        mul_comm (bh p q 1 a b),r3 ha,mul_comm (ka p q a b)]
   · by_cases hab:a=0∨b=0
     · simp[hab]
     · obtain⟨ha,hb⟩:=not_or.mp hab
       simp only[if_neg hab,map_smul,hA,smul_smul,
        mul_comm (bk p q 1 a b),r4 ha hb,mul_comm (ka p q a b)]
 · have hM0:mu hp hq i j a b F=0 :=norm_le_zero_iff.mp ((nm hp hq i j a b F).trans
       (by simp[pa,dif_neg h]))
   simp[db,hM,hM0]
private lemma b5 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (i:Fin p) (j:Fin q) {v w:Ha hp hq}
  (hv:ISV p q (pb hp hq hpq ν) v)
  (hw:HDW p q (pb hp hq hpq ν) [bg p q i j] v w) :
  HasSum (fun ab:ℕ×ℕ=>db hp hq ν i j ab.1 ab.2 v) w:=by
 have hex:∀ D∈cc p q 3,∃ u,HDW p q (pb hp hq hpq ν) D v u :=fun D hD=>hv D (cm p q 3 hD)
 choose u₀ hu₀ using hex
 let u:List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ)→Ha hp hq:=fun D=>by
  classical exact if hD:D∈cc p q 3 then u₀ D hD else 0
 have hu:∀ D (hD:D∈cc p q 3),HDW p q (pb hp hq hpq ν) D v (u D) :=
  fun D hD=>by dsimp only[u];rw[dif_pos hD];exact hu₀ D hD
 let S:ℝ:=(4*(1+(p:ℝ)^2+(q:ℝ)^2))^3*∑ D∈cc p q 3,‖u D‖;let A:ℝ:=4*((p:ℝ)+(q:ℝ) + |ν| + 4)
 have hsum:Summable (fun ab:ℕ×ℕ=>‖db hp hq ν i j ab.1 ab.2 v‖):=by
  refine(sn.mul_left (A*S)).of_nonneg_of_le (fun _=>norm_nonneg _) fun⟨a,b⟩ => ?_
  have hdec:=sx hp hq hpq ν 3 hv u (fun D hD=>hu D hD) a b
  have hnb:=nf hp hq ν i j a b v
  have hfac:4*((p:ℝ)+(q:ℝ)+(a:ℝ)+(b:ℝ) + |ν| + 4) ≤
      A*((a+1:ℝ)*(b+1:ℝ)):=by
    dsimp only[A];have ha0:(0:ℝ)≤a:=cast_nonneg a;have hb0:(0:ℝ)≤b:=cast_nonneg b
    nlinarith[cast_nonneg (α := ℝ) p,cast_nonneg (α := ℝ) q,abs_nonneg ν,mul_nonneg ha0 hb0]
  calc ‖db hp hq ν i j a b v‖
      ≤ (A*((a+1:ℝ)*(b+1:ℝ)))*‖pa hp hq a b v‖ :=
        hnb.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))
    _ = A*(((a+1:ℝ)^2)⁻¹ * ((b+1:ℝ)^2)⁻¹) *
         (((a+1:ℝ)^3*(b+1:ℝ)^3)*‖pa hp hq a b v‖):=by
        field_simp
    _ ≤ A*(((a+1:ℝ)^2)⁻¹ * ((b+1:ℝ)^2)⁻¹)*S :=
        mul_le_mul_of_nonneg_left hdec (by dsimp only[A];positivity)
    _ = (A*S)*(((a+1:ℝ)^2)⁻¹ * ((b+1:ℝ)^2)⁻¹):=by ring
 have hs:=hsum.of_norm.hasSum;let w':=∑' ab:ℕ×ℕ,db hp hq ν i j ab.1 ab.2 v;change HasSum _ w' at hs
 have heq:w'=w:=by
  refine sub_eq_zero.mp (ez hp hq fun a b => ?_)
  refine ext_inner_left ℂ fun y => ?_
  rw[i6 hp hq,←ia,inner_sub_right];have hA:=hb3 hp hq hpq ν i j a b y
  have h1:inner ℂ (pa hp hq a b y) w =
      -inner ℂ (db hp hq ν i j a b y) v:=by
    exact neg_eq_iff_eq_neg.mp (hs6 (pb hp hq hpq ν) (bm p q i j) hA hw).symm
  have h2:HasSum (fun cd:ℕ×ℕ =>inner ℂ (pa hp hq a b y) (db hp hq ν i j cd.1 cd.2 v))
      (inner ℂ (pa hp hq a b y) w') :=
    hs.mapL (innerSL ℂ (pa hp hq a b y))
  have h3:HasSum (fun cd:ℕ×ℕ => -inner ℂ (db hp hq ν i j a b y) (pa hp hq cd.1 cd.2 v))
      (-inner ℂ (db hp hq ν i j a b y) v) :=
    ((hp5 hp hq v).mapL (innerSL ℂ (db hp hq ν i j a b y))).neg
  have hfn:(fun cd:ℕ×ℕ =>inner ℂ (pa hp hq a b y) (db hp hq ν i j cd.1 cd.2 v)) =
      fun cd =>
        -inner ℂ (db hp hq ν i j a b y) (pa hp hq cd.1 cd.2 v) :=
    funext fun cd=>by
      exact neg_eq_iff_eq_neg.mp (hs6 (pb hp hq hpq ν) (bm p q i j) hA
        (hb3 hp hq hpq ν i j cd.1 cd.2 v)).symm
  rw[hfn] at h2;rw[h2.unique h3,h1,sub_self]
 rwa[heq] at hs
private lemma ke {p q:ℕ}(hp:1≤p)(hq:1≤q) (hpq:3≤p+q) (i:Fin p) (j:Fin q) (t:ℝ)
  (f1 f2:C(Sph p×Sph q,ℂ))
  (hf₁:Is p q f1) (hf2:Is p q f2) :
  let X:=bg p q i j;let hX:X∈sopq p q:=bm p q i j
  inner ℂ (ks hp hq ((pb hp hq hpq 1).toHom (ex X hX t) (tb hp hq f1 (ie hf₁))))
    ((pb hp hq hpq (-1)).toHom (ex X hX t) (tb hp hq f2 (ie hf2))) =
  inner ℂ (ks hp hq (tb hp hq f1 (ie hf₁)))
    (tb hp hq f2 (ie hf2)):=by
 let X:=bg p q i j;have hX:X∈sopq p q:=bm p q i j;let v1:=tb hp hq f1 (ie hf₁)
 let v2:=tb hp hq f2 (ie hf2)
 let φ : ℝ→ℂ:=fun s=>inner ℂ (ks hp hq ((pb hp hq hpq 1).toHom (ex X hX s) v1))
  ((pb hp hq hpq (-1)).toHom (ex X hX s) v2)
 have hφd:∀ s:ℝ,HasDerivAt φ 0 s:=fun s=>by
  let g₁s:=ph hp 1 (ex X hX s) f1;let g₂s:=ph hp (-1) (ex X hX s) f2
  have hg₁:Is p q g₁s:=iz hp 1 _ hf₁;have hg2:Is p q g₂s:=iz hp (-1) _ hf2
  let u₁:=tb hp hq g₁s (ie hg₁);let u₂:=tb hp hq g₂s (ie hg2)
  obtain⟨g₁',hg₁',_,hd₁⟩:=ii hp hq hpq 1 hX hg₁;obtain⟨g₂',hg₂',_,hd₂⟩:=ii hp hq hpq (-1) hX hg2
  let w1:=tb hp hq g₁' (ie hg₁');let w2:=tb hp hq g₂' (ie hg₂')
  have hw₁:HDW p q (pb hp hq hpq 1) [X] u₁ w1 :=.cons X [] u₁ u₁ w1 (.nil u₁) hd₁
  have hw₂:HDW p q (pb hp hq hpq (-1)) [X] u₂ w2 :=.cons X [] u₂ u₂ w2 (.nil u₂) hd₂
  have hE:HasDerivAt (fun τ : ℝ =>ks hp hq ((pb hp hq hpq 1).toHom (ex X hX (s + τ)) v1))
     (ks hp hq w1) 0:=by
    have hfn:(fun τ : ℝ=>(pb hp hq hpq 1).toHom (ex X hX (s + τ)) v1) =
      fun τ => (pb hp hq hpq 1).toHom (ex X hX τ) u₁:=funext fun τ => by
     rw[add_comm,et,map_mul];exact congrArg ((pb hp hq hpq _).toHom (ex X hX τ)) (p1 _ _ _ _ _ _ _)
    have h0:=((ks hp hq).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd₁ _ (ei hX))
    exact h0.congr_of_eventuallyEq (Eventually.of_forall fun τ =>
     congrArg (ks hp hq) (congrFun hfn τ))
  have hA:HasDerivAt (fun τ : ℝ =>
     (pb hp hq hpq (-1)).toHom (ex X hX (s + τ)) v2) w2 0:=by
    have hfn:(fun τ : ℝ=>(pb hp hq hpq (-1)).toHom (ex X hX (s + τ)) v2) =
      fun τ => (pb hp hq hpq (-1)).toHom (ex X hX τ) u₂:=funext fun τ => by
     rw[add_comm,et,map_mul];exact congrArg ((pb hp hq hpq _).toHom (ex X hX τ)) (p1 _ _ _ _ _ _ _)
    rw[hfn];exact hd₂ _ (ei hX)
  have hsh:HasDerivAt (fun τ : ℝ => φ (s + τ)) 0 0:=by
    refine(hE.inner ℂ hA).congr_deriv ?_
    have hu₁0:(pb hp hq hpq 1).toHom (ex X hX (s+0)) v1=u₁:=by
     rw[add_zero,p1]
    have hu₂0:(pb hp hq hpq (-1)).toHom (ex X hX (s+0)) v2=u₂:=by
     rw[add_zero,p1]
    rw[hu₁0,hu₂0]
    have hs1:=(b5 hp hq hpq 1 i j (io hp hq hpq 1 hg₁) hw₁).mapL
      (((innerSL ℂ).flip u₂).comp (ks hp hq))
    have h3:=((hp5 hp hq (ks hp hq u₁)).mapL ((innerSL ℂ).flip w2)).neg
    have hfn:(fun ab:ℕ×ℕ =>(((innerSL ℂ).flip u₂).comp (ks hp hq)) (db hp hq 1 i j ab.1 ab.2 u₁)) =
      fun ab => -inner ℂ
       (pa hp hq ab.1 ab.2 (ks hp hq u₁)) w2:=funext fun ab=>by
     change inner ℂ (ks hp hq (db hp hq 1 i j ab.1 ab.2 u₁)) u₂=_;rw[kj]
     exact hs6 (pb hp hq hpq (-1)) hX (hb3 hp hq hpq (-1) i j ab.1 ab.2 (ks hp hq u₁)) hw₂
    rw[hfn] at hs1
    have hcancel:inner ℂ (ks hp hq w1) u₂ =
      -inner ℂ (ks hp hq u₁) w2:=hs1.unique h3
    change inner ℂ (ks hp hq u₁) w2+inner ℂ (ks hp hq w1) u₂=0;rw[hcancel];ring
  have hsub:HasDerivAt (fun u:ℝ=>u-s) 1 s :=((hasDerivAt_id s).sub_const s).congr_deriv (by simp)
  have hsh':HasDerivAt (fun τ : ℝ => φ (s + τ)) 0 (s-s):=by
    rw[sub_self];exact hsh
  have hc:=HasDerivAt.scomp (g₁:=fun τ => φ (s + τ)) (h:=fun u=>u-s) s hsh' hsub
  rw[smul_zero] at hc
  exact hc.congr_of_eventuallyEq
    (Eventually.of_forall fun u=>by change φ u = φ (s+(u-s));congr 1;ring)
 have hconst : φ t = φ 0:=by
  let a₀:=min t 0;let b₀:=max t 0
  by_cases hne:a₀=b₀
  · have ht0:t=0:=by
     dsimp only[a₀,b₀] at hne
     linarith[min_le_left t 0,le_max_left t 0,min_le_right t 0,le_max_right t 0]
    rw[ht0]
  · have hlt:a₀<b₀:=lt_of_le_of_ne (le_trans (min_le_left t 0) (le_max_left t 0)) hne
    exact(convex_Icc a₀ b₀).is_const_of_fderivWithin_eq_zero
     (fun z _=>(hφd z).differentiableAt.differentiableWithinAt)
     (fun z hz=>((hφd z).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc hlt z hz)).trans (by ext;simp))
     ⟨min_le_left t 0,le_max_left t 0⟩ ⟨min_le_right t 0,le_max_right t 0⟩
 have h0e : φ 0=inner ℂ (ks hp hq v1) v2:=by
  simp only[φ,eb hX,map_one];rfl
 exact h0e▸hconst
private lemma ice {H:Type}[NormedAddCommGroup H][InnerProductSpace ℂ H]
  {ι : Type}(P : ι → H →L[ℂ] H) (hP:∀ x:H,HasSum (fun i=>P i x) x)
  (U1 U2 K:H →L[ℂ] H)
  (h:∀ i j (x y:H),inner ℂ (U1 (P i x)) (U2 (P j y))=inner ℂ (K (P i x)) (P j y))
  (x y:H):inner ℂ (U1 x) (U2 y)=inner ℂ (K x) y:=by
 have hstep:∀ i,inner ℂ (U1 (P i x)) (U2 y)=inner ℂ (K (P i x)) y:=fun i=>by
  have hl:=((hP y).mapL U2).mapL (innerSL ℂ (U1 (P i x)))
  have hr:=(hP y).mapL (innerSL ℂ (K (P i x)))
  have hfn:(fun j=>(innerSL ℂ (K (P i x))) (P j y)) =
    fun j=>(innerSL ℂ (U1 (P i x))) (U2 (P j y)):=funext fun j=>(h i j x y).symm
  rw[hfn] at hr;exact hl.unique hr
 have hl:=(((hP x).mapL U1).mapL (innerSL ℂ (U2 y))).star
 have hr:=(((hP x).mapL K).mapL (innerSL ℂ y)).star
 have hfn:(fun i=>star ((innerSL ℂ y) (K (P i x)))) =
   fun i=>star ((innerSL ℂ (U2 y)) (U1 (P i x))):=funext fun i=>by
  change(starRingEnd ℂ) (inner ℂ y (K (P i x))) =(starRingEnd ℂ) (inner ℂ (U2 y) (U1 (P i x)))
  rw[inner_conj_symm,inner_conj_symm];exact(hstep i).symm
 rw[hfn] at hr
 have heq:(starRingEnd ℂ) (inner ℂ (U2 y) (U1 x)) =
   (starRingEnd ℂ) (inner ℂ y (K x)):=hl.unique hr
 rwa[inner_conj_symm,inner_conj_symm] at heq
private lemma ki {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (g:SOpq p q) (F:Ha hp hq) :
   ks hp hq ((pb hp hq hpq 1).toHom g F) =
     (pb hp hq hpq (-1)).toHom g (ks hp hq F):=by
 let J:Subgroup (SOpq p q) :=
   { carrier:={g0 | ∀ F0,ks hp hq ((pb hp hq hpq 1).toHom g0 F0) =
       (pb hp hq hpq (-1)).toHom g0 (ks hp hq F0)}
     one_mem':=fun _=>by simp
     mul_mem':=fun {g₁ g₂} h₁ h₂ F0=>by
       rw[map_mul,map_mul]
       change ks hp hq ((pb hp hq hpq 1).toHom g₁ ((pb hp hq hpq 1).toHom g₂ F0)) =
         (pb hp hq hpq (-1)).toHom g₁ ((pb hp hq hpq (-1)).toHom g₂ (ks hp hq F0))
       rw[h₁,h₂]
     inv_mem':=fun {g0} hg₀ F0=>by
       have h:=hg₀ ((pb hp hq hpq 1).toHom g0⁻¹ F0)
       have h1:(pb hp hq hpq 1).toHom g0 ((pb hp hq hpq 1).toHom g0⁻¹ F0)=F0:=by
         change((pb hp hq hpq 1).toHom g0*(pb hp hq hpq 1).toHom g0⁻¹) F0=F0
         rw[←map_mul,mul_inv_cancel,map_one];rfl
       rw[h1] at h;have h2:=congrArg ((pb hp hq hpq (-1)).toHom g0⁻¹) h
       have h3:∀ v,(pb hp hq hpq (-1)).toHom g0⁻¹ ((pb hp hq hpq (-1)).toHom g0 v)=v :=
         fun v=>by
          change((pb hp hq hpq (-1)).toHom g0⁻¹ * (pb hp hq hpq (-1)).toHom g0) v=v
          rw[←map_mul,inv_mul_cancel,map_one];rfl
       rw[h3] at h2;exact h2.symm }
 refine sj hq J ?_ ?_ g F
 · intro k hk F0
   dsimp only[ks];rw[mh hp hq hpq 1 _ zero_le_one
       (fun ab=>(kn p q ab.1 ab.2).le) hk,
     pci hp hq hpq 1 (-1) hk]
 · intro i j t F0
   let X:=bg p q i j;have hX:X∈sopq p q:=bm p q i j
   have hbasis:∀(a b c d:ℕ) (G1 G2:Ha hp hq),G1∈Hc hp hq a b→G2∈Hc hp hq c d →
       inner ℂ (ks hp hq ((pb hp hq hpq 1).toHom (ex X hX t) G1))
         ((pb hp hq hpq (-1)).toHom (ex X hX t) G2) =
       inner ℂ (ks hp hq G1) G2:=by
     intro a b c d G1 G2 hG1 hG2
     by_cases h1:2∣a+b
     · by_cases h2:2∣c+d
       · have e1:G1=∑ α,∑ β,
           inner ℂ (ba hp hq h1 α β) G1•ba hp hq h1 α β :=
          (pf hp hq hG1).symm.trans (pq hp hq a b h1 G1)
         have e2:G2=∑ γ,∑ δ,
           inner ℂ (ba hp hq h2 γ δ) G2•ba hp hq h2 γ δ :=
          (pf hp hq hG2).symm.trans (pq hp hq c d h2 G2)
         rw[e1,e2];simp only[map_sum,map_smul,sum_inner,iv hp hq]
         refine sum_congr rfl fun α _=>sum_congr rfl fun β _=>?_
         congr 1;simp only[inner_sum,iq hp hq]
         refine sum_congr rfl fun γ _=>sum_congr rfl fun δ _=>?_
         congr 1
         exact ke hp hq hpq i j t _ _ (ic ((ga hp a).mem α).1 ((ga hq b).mem β).1 h1)
          (ic ((ga hp c).mem γ).1 ((ga hq d).mem δ).1 h2)
       · rw[Hc,dif_neg h2,mem_bot] at hG2
         rw[hG2,map_zero,i6 hp hq,i6 hp hq]
     · rw[Hc,dif_neg h1,mem_bot] at hG1
       rw[hG1,map_zero,map_zero,i5 hp hq,i5 hp hq]
   let g0:=ex X hX t
   let U1:Ha hp hq →L[ℂ] Ha hp hq :=
     (ks hp hq).comp ((pb hp hq hpq 1).toHom g0).toLinearIsometry.toContinuousLinearMap
   let U2:Ha hp hq →L[ℂ] Ha hp hq :=
     ((pb hp hq hpq (-1)).toHom g0).toLinearIsometry.toContinuousLinearMap
   have hinner:∀ X1 X2:Ha hp hq,inner ℂ (U1 X1) (U2 X2) =
         inner ℂ (ks hp hq X1) X2 :=
     ice (fun ab:ℕ×ℕ=>pa hp hq ab.1 ab.2) (hp5 hp hq)
       U1 U2 (ks hp hq) fun ab cd X1 X2 =>
         hbasis ab.1 ab.2 cd.1 cd.2 _ _ (pt _ _ _ _ _) (pt _ _ _ _ _)
   refine ext_inner_right ℂ fun Y => ?_
   let Z:=(pb hp hq hpq (-1)).toHom (ex X hX (-t)) Y
   have hY:Y=U2 Z:=by
     have he:g0*ex X hX (-t)=1:=by
       dsimp only[g0];rw[←et,add_neg_cancel,eb hX]
     have hm:=congrArg (fun g=>(pb hp hq hpq (-1)).toHom g Y) he
     rw[map_mul,map_one] at hm;exact hm.symm
   rw[hY]
   exact(hinner F0 Z).trans (((pb hp hq hpq (-1)).toHom g0).inner_map_map (ks hp hq F0) Z).symm
private lemma kh {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) :
   ∀{D:List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ)}{v w:Ha hp hq},HDW p q (pb hp hq hpq 1) D v w →
    HDW p q (pb hp hq hpq (-1)) D (ks hp hq v) (ks hp hq w)
 | [],_,_,.nil _=>.nil _
 | X :: D,_,_,.cons _ _ _ u _ h₁ hd =>
   .cons X D _ (ks hp hq u) _ (kh hp hq hpq h₁) fun γ hγ => by
    have h0:=((ks hp hq).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd γ hγ)
    exact h0.congr_of_eventuallyEq (Eventually.of_forall fun t =>(ki hp hq hpq (γ t) u).symm)
private lemma kd {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) {v:Ha hp hq}(hv:ISV p q (pb hp hq hpq 1) v) :
  ISV p q (pb hp hq hpq (-1)) (ks hp hq v):=fun D hD =>
 let ⟨w,hw⟩:=hv D hD
 ⟨ks hp hq w,kh hp hq hpq hw⟩
private lemma hsb {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
   (ν : ℝ) {v:Ha hp hq}(hv:ISV p q (pb hp hq hpq ν) v)
   (w:List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ)→Ha hp hq)
   (hw:∀ D∈cc p q (p+q+2),HDW p q (pb hp hq hpq ν) D v (w D))
   (a b:ℕ) (x:Sph p×Sph q) :
   ‖h6 hp hq a b v x‖ ≤((4*(1+(p:ℝ)^2+(q:ℝ)^2))^(p+q+2) *∑ D∈cc p q (p+q+2),‖w D‖) *
       (((a+1:ℝ)^2)⁻¹ * ((b+1:ℝ)^2)⁻¹):=by
 let M:=p+q+2
 have hpt:‖h6 hp hq a b v x‖ ≤
     ((a+1:ℝ)^p*(b+1:ℝ)^q)*‖pa hp hq a b v‖:=by
   have hsq:=hp7 hp hq a b v x
   have hle1:(a+1:ℝ)^p≤((a+1:ℝ)^p)^2:=by
     have h1:(1:ℝ)≤(a+1:ℝ)^p:=one_le_pow₀ (by linarith[cast_nonneg (α := ℝ) a])
     nlinarith
   have hle2:(b+1:ℝ)^q≤((b+1:ℝ)^q)^2:=by
     have h1:(1:ℝ)≤(b+1:ℝ)^q:=one_le_pow₀ (by linarith[cast_nonneg (α := ℝ) b])
     nlinarith
   refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
   calc ‖h6 hp hq a b v x‖*‖h6 hp hq a b v x‖
       ≤ ((a+1:ℝ)^p*(b+1:ℝ)^q)*‖pa hp hq a b v‖^2:=by
         simpa[sq] using hsq
     _ ≤ (((a+1:ℝ)^p)^2*((b+1:ℝ)^q)^2)*‖pa hp hq a b v‖^2 :=
         mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 (by positivity) (by positivity))
          (sq_nonneg _)
     _ = (((a+1:ℝ)^p*(b+1:ℝ)^q)*‖pa hp hq a b v‖) *
          (((a+1:ℝ)^p*(b+1:ℝ)^q)*‖pa hp hq a b v‖):=by ring
 have hpa:(a+1:ℝ)^p*(a+1:ℝ)^2≤(a+1:ℝ)^M:=by
   rw[←pow_add]
   exact pow_le_pow_right₀ (by linarith[cast_nonneg (α := ℝ) a]) (by omega)
 have hpb:(b+1:ℝ)^q*(b+1:ℝ)^2≤(b+1:ℝ)^M:=by
   rw[←pow_add]
   exact pow_le_pow_right₀ (by linarith[cast_nonneg (α := ℝ) b]) (by omega)
 have hdec:=sx hp hq hpq ν M hv w hw a b
 have hmul:(((a+1:ℝ)^p*(a+1:ℝ)^2)*((b+1:ℝ)^q*(b+1:ℝ)^2)) *‖pa hp hq a b v‖ ≤
     (4*(1+(p:ℝ)^2+(q:ℝ)^2))^M*∑ D∈cc p q M,‖w D‖ :=
   (mul_le_mul_of_nonneg_right (mul_le_mul hpa hpb (by positivity) (by positivity))
     (norm_nonneg _)).trans hdec
 calc ‖h6 hp hq a b v x‖
     ≤ ((a+1:ℝ)^p*(b+1:ℝ)^q)*‖pa hp hq a b v‖:=hpt
   _ = ((((a+1:ℝ)^p*(a+1:ℝ)^2)*((b+1:ℝ)^q*(b+1:ℝ)^2)) *
         ‖pa hp hq a b v‖)*(((a+1:ℝ)^2)⁻¹ * ((b+1:ℝ)^2)⁻¹):=by
       field_simp
   _ ≤ _:=mul_le_mul_of_nonneg_right hmul (by positivity)
private lemma sh {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  (ν : ℝ) {v:Ha hp hq}(hv:ISV p q (pb hp hq hpq ν) v) :
  Summable (fun ab:ℕ×ℕ=>h6 hp hq ab.1 ab.2 v):=by
 have hex:∀ D∈cc p q (p+q+2),
   ∃ u,HDW p q (pb hp hq hpq ν) D v u :=
  fun D hD=>hv D (cm p q (p+q+2) hD)
 choose w0 hw₀ using hex
 let w:List (Matrix (Fin p⊕Fin q) (Fin p⊕Fin q) ℝ)→Ha hp hq:=fun D=>by
  classical exact if hD:D∈cc p q (p+q+2) then w0 D hD else 0
 have hw:∀ D (hD:D∈cc p q (p+q+2)),
   HDW p q (pb hp hq hpq ν) D v (w D) :=
  fun D hD=>by dsimp only[w];rw[dif_pos hD];exact hw₀ D hD
 let B:ℝ:=(4*(1+(p:ℝ)^2+(q:ℝ)^2))^(p+q+2) *∑ D∈cc p q (p+q+2),‖w D‖
 have hB:0≤B:=mul_nonneg (by positivity) (sum_nonneg fun _ _=>norm_nonneg _)
 have hn:Summable (fun ab:ℕ×ℕ=>‖h6 hp hq ab.1 ab.2 v‖) :=
  (sn.mul_left B).of_nonneg_of_le (fun _=>norm_nonneg _) fun ab =>
   (ContinuousMap.norm_le _ (mul_nonneg hB (by positivity))).mpr fun x =>
    hsb hp hq hpq ν hv w (fun D hD=>hw D hD) ab.1 ab.2 x
 exact hn.of_norm
private def sv {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  (ν : ℝ) (v:{v:Ha hp hq // ISV p q (pb hp hq hpq ν) v}) :
  C(Sph p×Sph q,ℂ) :=
 ∑' ab:ℕ×ℕ,h6 hp hq ab.1 ab.2 v.1
private lemma tf {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  (ν : ℝ) (v:{v:Ha hp hq // ISV p q (pb hp hq hpq ν) v}) :
  ta hp hq (sv hp hq hpq ν v)=v.1.1:=by
 let hA:C(Sph p×Sph q,ℂ) →L[ℂ] Lp ℂ 2 (pc hp hq) :=LinearMap.mkContinuous
   { toFun:=ta hp hq,map_add':=tc hp hq,map_smul':=ts hp hq }
   1 (fun f=>by simpa using nt hp hq f)
 have h1:=((sh hp hq hpq ν v.2).hasSum).mapL hA
 have h2:HasSum (fun ab:ℕ×ℕ=>(pa hp hq ab.1 ab.2 v.1).1) v.1.1 :=
  (hp5 hp hq v.1).mapL (Ha hp hq).subtypeL
 have he:(fun ab:ℕ×ℕ=>hA (h6 hp hq ab.1 ab.2 v.1)) =
   fun ab=>(pa hp hq ab.1 ab.2 v.1).1 :=
  funext fun ab=>congrArg Subtype.val (th hp hq ab.1 ab.2 v.1)
 rw[he] at h1;exact h1.unique h2
private def en {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (x₀:Sph p×Sph q)
  (v:{v:Ha hp hq // ISV p q (pb hp hq hpq ν) v}):ℂ :=
 ∑' ab:ℕ×ℕ,h6 hp hq ab.1 ab.2 v.1 x₀
private def e7 {p q:ℕ}(x:Sph p×Sph q):C(Sph p×Sph q,ℂ) →L[ℂ] ℂ :=LinearMap.mkContinuous
 { toFun:=fun f=>f x,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 1 (fun f=>by simpa using ContinuousMap.norm_coe_le_norm f x)
private lemma e9 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (x₀:Sph p×Sph q)
  (v:{v:Ha hp hq // ISV p q (pb hp hq hpq ν) v}) :
  en hp hq hpq ν x₀ v=sv hp hq hpq ν v x₀ :=
 ((sh hp hq hpq ν v.2).hasSum.mapL (e7 x₀)).tsum_eq
private lemma e6 {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
   (ν : ℝ) {U:Subgroup (SOpq p q)} (x₀:Sph p×Sph q)
   (hfix:∀ u∈U,u⁻¹.1.1.mulVec (co x₀)=co x₀) :
   ICIF p q (pb hp hq hpq ν) U (en hp hq hpq ν x₀):=by
 have hsum:∀ v:{v:Ha hp hq // ISV p q (pb hp hq hpq ν) v},
     Summable (fun ab:ℕ×ℕ=>h6 hp hq ab.1 ab.2 v.1 x₀):=fun v =>
   (((sh hp hq hpq ν v.2).hasSum).mapL (e7 x₀)).summable
 refine⟨fun a b ab hab => ?_,fun c a ca hca => ?_,?_,fun u hu v uv huv => ?_⟩
 · dsimp only[en]
   simp_rw[hab,ha6,ContinuousMap.add_apply];exact(hsum a).tsum_add (hsum b)
 · dsimp only[en]
   simp_rw[hca,hs8,ContinuousMap.smul_apply,smul_eq_mul];exact(hsum a).tsum_const_smul c
 · let M:=p+q+2
   let K:ℝ:=(4*(1+(p:ℝ)^2+(q:ℝ)^2))^M;let Z:ℝ:=∑' ab:ℕ×ℕ,((ab.1+1:ℝ)^2)⁻¹ * ((ab.2+1:ℝ)^2)⁻¹
   have hZ:0≤Z:=tsum_nonneg fun _=>by positivity
   refine⟨cc p q M,K*Z,fun D hD=>cm p q M hD,
     by positivity,fun v w hw => ?_⟩
   have hT:Summable (fun ab:ℕ×ℕ=>(K*∑ D∈cc p q M,‖w D‖) *
       (((ab.1+1:ℝ)^2)⁻¹ * ((ab.2+1:ℝ)^2)⁻¹)) :=
     sn.mul_left _
   have hbd:∀ ab:ℕ×ℕ,‖h6 hp hq ab.1 ab.2 v.1 x₀‖ ≤(K*∑ D∈cc p q M,‖w D‖) *
         (((ab.1+1:ℝ)^2)⁻¹ * ((ab.2+1:ℝ)^2)⁻¹) :=
     fun ab=>hsb hp hq hpq ν v.2 w hw ab.1 ab.2 x₀
   have hsn:Summable (fun ab:ℕ×ℕ=>‖h6 hp hq ab.1 ab.2 v.1 x₀‖) :=
     hT.of_nonneg_of_le (fun _=>norm_nonneg _) hbd
   calc ‖en hp hq hpq ν x₀ v‖
       ≤ ∑' ab:ℕ×ℕ,‖h6 hp hq ab.1 ab.2 v.1 x₀‖:=norm_tsum_le_tsum_norm hsn
     _ ≤ ∑' ab:ℕ×ℕ,(K*∑ D∈cc p q M,‖w D‖) *
          (((ab.1+1:ℝ)^2)⁻¹ * ((ab.2+1:ℝ)^2)⁻¹):=hsn.tsum_le_tsum hbd hT
     _ = (K*Z)*∑ D∈cc p q M,‖w D‖:=by rw[tsum_mul_left];ring
 · rw[e9,e9]
   let fv:=sv hp hq hpq ν v
   have hE:∀ x,fv (pg x)=fv x:=fun x=>by
     have hs:=(sh hp hq hpq ν v.2).hasSum
     exact(hs.mapL (e7 (pg x))).tsum_eq.symm.trans
       ((tsum_congr fun ab:ℕ×ℕ=>he4 hp hq ab.1 ab.2 v.1 x).trans (hs.mapL (e7 x)).tsum_eq)
   have hV:v.1=tb hp hq fv hE :=Subtype.ext (tf hp hq hpq ν v).symm
   have hfeq:sv hp hq hpq ν uv=ph hp ν u fv:=by
     apply ti hp hq
     rw[tf,huv,hV,p1];rfl
   have hA:rad u x₀=1:=by
     have hsq:rd u x₀=1:=by
       dsimp only[rd];rw[hfix u hu];simp only[co,elim_inl];exact x₀.1.2
     simp[rad,hsq]
   have hI:act hp u x₀=x₀:=by
     refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun j => ?_))
     · change(rad u x₀)⁻¹ * (u⁻¹.1.1.mulVec (co x₀) (Sum.inl i))=x₀.1.1 i
       rw[hA,inv_one,one_mul,hfix u hu];rfl
     · change(rad u x₀)⁻¹ * (u⁻¹.1.1.mulVec (co x₀) (Sum.inr j))=x₀.2.1 j
       rw[hA,inv_one,one_mul,hfix u hu];rfl
   rw[hfeq];simp[ph,hA,hI,ri,fv]
private lemma ej {p q a b:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q) (ν : ℝ) (x₀:Sph p×Sph q) (h:2∣a+b)
  {P:MvP (Fin p) ℂ}{Q:MvP (Fin q) ℂ}
  (hP:P∈Hb p a) (hQ:Q∈Hb q b)
  (hv:ISV p q (pb hp hq hpq ν) (ma hp hq h hP hQ)) :
  en hp hq hpq ν x₀ ⟨ma hp hq h hP hQ,hv⟩ =
   ea P x₀.1*ea Q x₀.2:=by
 dsimp only[en]
 rw[tsum_eq_single (a,b) fun cd hne=>by
  rw[ho2 hp hq hne (mm hp hq h hP hQ)];rfl]
 rw[har];rfl
private lemma not_isGelfandPair_soPQ {p q:ℕ}(hp:1≤p)(hq:1≤q)(hpq:3≤p+q)
  {U:Subgroup (SOpq p q)} (u₀:Sph p) (v0:Sph q)
  (hfix:∀ u∈U,u⁻¹.1.1.mulVec (elim u₀.1 v0.1)=elim u₀.1 v0.1) :
  ¬ IsGelfandPair p q U:=by
 intro hGP;let x₀:Sph p×Sph q:=(u₀,v0)
 let Λ₁:{v:Ha hp hq // ISV p q (pb hp hq hpq 1) v}→ℂ :=en hp hq hpq 1 x₀
 let Λ₂:{v:Ha hp hq // ISV p q (pb hp hq hpq 1) v}→ℂ :=
  fun v=>en hp hq hpq (-1) x₀ ⟨ks hp hq v.1,kd hp hq hpq v.2⟩
 have hΛ₁:ICIF p q (pb hp hq hpq 1) U Λ₁ :=e6 hp hq hpq 1 x₀ hfix
 have hΛ₂_base:=e6 hp hq hpq (-1) x₀ hfix
 have hΛ₂:ICIF p q (pb hp hq hpq 1) U Λ₂:=by
  refine⟨fun a b ab hab=>hΛ₂_base.1 _ _ _ (by dsimp only;rw[hab,map_add]),
    fun c a ca hca=>hΛ₂_base.2.1 c _ _ (by dsimp only;rw[hca,map_smul]),?_,
    fun u hu v uv huv=>hΛ₂_base.2.2.2 u hu _ _ (by dsimp only;rw[huv,ki])⟩
  obtain⟨S,C,hSso,hC,hbd⟩:=hΛ₂_base.2.2.1
  refine⟨S,C,hSso,hC,fun v w hw => ?_⟩
  refine(hbd ⟨ks hp hq v.1,kd hp hq hpq v.2⟩
    (fun D=>ks hp hq (w D))
    (fun D hD=>kh hp hq hpq (hw D hD))).trans (le_of_eq ?_)
  simp_rw[nk]
 obtain⟨c₁,c₂,hcne,hrel⟩ :=hGP (Ha hp hq) (pb hp hq hpq 1) (pir hp hq hpq) Λ₁ Λ₂ hΛ₁ hΛ₂
 have hs0:ISV p q (pb hp hq hpq 1)
    (ma hp hq ⟨0,rfl⟩ (om p) (om q)) :=
  io hp hq hpq 1 (ic (om p).1 (om q).1 ⟨0,rfl⟩)
 let e₀:{v:Ha hp hq // ISV p q (pb hp hq hpq 1) v} :=⟨ma hp hq ⟨0,rfl⟩ (om p) (om q),hs0⟩
 have hA:∀{a b}(h:2∣a+b) {P Q}(hP:P∈Hb p a) (hQ:Q∈Hb q b),ks hp hq (ma hp hq h hP hQ) =
     ka p q a b•ma hp hq h hP hQ:=fun {a b} h {_ _} hP hQ=>by
  refine sub_eq_zero.mp (ez hp hq fun c d => ?_)
  rw[map_sub,pro,map_smul]
  by_cases hcd:(c,d)=(a,b)
  · cases hcd;rw[sub_self]
  · rw[←pf hp hq (mm hp hq h hP hQ),pn hp hq hcd,smul_zero,smul_zero,sub_self]
 have hT : Λ₁ e₀=1:=by
  dsimp only[Λ₁,e₀];rw[ej];simp[ea]
 have hZ : Λ₂ e₀=1:=by
  have hI:ISV p q (pb hp hq hpq (-1))
     (ma hp hq ⟨0,rfl⟩ (om p) (om q)) :=
    io hp hq hpq (-1) (ic (om p).1 (om q).1 ⟨0,rfl⟩)
  have hke:(⟨ks hp hq e₀.1,kd hp hq hpq e₀.2⟩ : {v:Ha hp hq // ISV p q (pb hp hq hpq (-1)) v}) =
     ⟨ma hp hq ⟨0,rfl⟩ (om p) (om q),hI⟩ :=
    Subtype.ext (by simp[e₀,hA,kz])
  dsimp only[Λ₂];rw[hke,ej];simp[ea]
 let P1:MvP (Fin p) ℂ:=∑ i:Fin p,(u₀.1 i:ℂ)•(X i*1)
 let Q1:MvP (Fin q) ℂ:=∑ j:Fin q,(v0.1 j:ℂ)•(X j*1)
 have hP1:P1∈Hb p 1:=Submodule.sum_mem _ fun i _ =>(Hb p 1).smul_mem _ (Xm (om p) i)
 have hQ1:Q1∈Hb q 1:=Submodule.sum_mem _ fun j _ =>(Hb q 1).smul_mem _ (Xm (om q) j)
 have hevP₁:ea P1 u₀=1:=by
  have hs:ea P1 u₀=∑ i:Fin p,(u₀.1 i:ℂ)^2:=by
    dsimp only[P1];rw[el]
    exact sum_congr rfl fun i _=>by
     rw[mul_one,es,ek,sq]
  rw[hs];exact_mod_cast u₀.2
 have hevQ₁:ea Q1 v0=1:=by
  have hs:ea Q1 v0=∑ j:Fin q,(v0.1 j:ℂ)^2:=by
    dsimp only[Q1];rw[el]
    exact sum_congr rfl fun j _=>by
     rw[mul_one,es,ek,sq]
  rw[hs];exact_mod_cast v0.2
 have hs1:ISV p q (pb hp hq hpq 1) (ma (a:=1) (b:=1) hp hq ⟨1,rfl⟩ hP1 hQ1) :=io hp hq hpq 1
    (ic hP1.1 hQ1.1 ⟨1,rfl⟩)
 let e₁:{v:Ha hp hq // ISV p q (pb hp hq hpq 1) v} :=
  ⟨ma (a:=1) (b:=1) hp hq ⟨1,rfl⟩ hP1 hQ1,hs1⟩
 have hW : Λ₁ e₁=1:=by
  dsimp only[Λ₁,e₁];rw[ej,hevP₁,hevQ₁,mul_one]
 have hV : Λ₂ e₁=ka p q 1 1:=by
  have hE:ISV p q (pb hp hq hpq (-1)) (ma (a:=1) (b:=1) hp hq ⟨1,rfl⟩ hP1 hQ1) :=io hp hq hpq (-1)
     (ic hP1.1 hQ1.1 ⟨1,rfl⟩)
  have hlin:=hΛ₂_base.2.1 (ka p q 1 1) ⟨ma (a:=1) (b:=1) hp hq ⟨1,rfl⟩ hP1 hQ1,hE⟩
    ⟨ks hp hq e₁.1,kd hp hq hpq e₁.2⟩ (hA (a:=1) (b:=1) ⟨1,rfl⟩ hP1 hQ1)
  dsimp only[Λ₂];rw[hlin,ej,hevP₁,hevQ₁,mul_one,mul_one]
 have hr0:=hrel e₀;have hr1:=hrel e₁;rw[hT,hZ,mul_one,mul_one] at hr0;rw[hW,hV,mul_one] at hr1
 have hdiff:c₂*(ka p q 1 1-1)=0:=by linear_combination hr1-hr0
 have hc₂:c₂=0:=(mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (ko p q))
 have hc₁:c₁=0:=by linear_combination hr0-hc₂
 exact hcne.elim (fun h=>h hc₁) (fun h=>h hc₂)
end
end OMA.P_mo_340171

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340171.main) := by
  rintro ⟨p, q, P, L, U, hP, hPne, hLevi, hGP⟩
  obtain ⟨hp, hq, hpq, u0, v0, hfix⟩ :=
    OMA.P_mo_340171.parabolic_fixed_null_pair hP hPne hLevi.2.2.1
  exact OMA.P_mo_340171.not_isGelfandPair_soPQ hp hq hpq u0 v0 hfix hGP
