import OMAStatements.S_mo_203402
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
open Metric Filter Set Function Topology
private abbrev cT:ℕ∞:=⊤
private abbrev Eu (n:ℕ):=EuclideanSpace ℝ (Fin n)
private noncomputable abbrev MI (n:ℕ):=modelWithCornersSelf ℝ (Eu n)
private abbrev LM:=@OMA.S_mo_203402.LorentzianMetric
private abbrev LI:=@OMA.S_mo_203402.LorentzIsometry
private abbrev IH:=@OMA.S_mo_203402.IsHomogeneous
private abbrev OP:=OpenPartialHomeomorph
private abbrev cb:=@Metric.closedBall
private abbrev cCA:=@ContinuousLinearMap.comp_apply
private abbrev cIA:=@ContinuousLinearMap.id_apply
private abbrev CDW:=@ContDiffWithinAt ℝ _
private abbrev CA {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup F][NormedSpace ℝ F]:=@ContDiffAt ℝ _ E _ _ F _ _ cT
private abbrev CF {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup F][NormedSpace ℝ F]:=@ContDiff ℝ _ E _ _ F _ _ cT
private abbrev CMO (n:ℕ){M N:Type*}[TopologicalSpace M][ChartedSpace (Eu n) M]
 [TopologicalSpace N][ChartedSpace (Eu n) N]:=ContMDiffOn (MI n) (MI n) cT (M:=M) (M':=N)
private abbrev CMD (n:ℕ){M N:Type*}[TopologicalSpace M][ChartedSpace (Eu n) M]
 [TopologicalSpace N][ChartedSpace (Eu n) N]:=ContMDiff (MI n) (MI n) cT (M:=M) (M':=N)
private abbrev CMA (n:ℕ){M N:Type*}[TopologicalSpace M][ChartedSpace (Eu n) M]
 [TopologicalSpace N][ChartedSpace (Eu n) N]:=ContMDiffAt (MI n) (MI n) cT (M:=M) (M':=N)
private noncomputable abbrev mfd (n:ℕ){M N:Type*}[TopologicalSpace M]
 [ChartedSpace (Eu n) M][TopologicalSpace N][ChartedSpace (Eu n) N] :=
 mfderiv (MI n) (MI n) (M:=M) (M':=N)
private abbrev TS (n:ℕ){M:Type*}[TopologicalSpace M][ChartedSpace (Eu n) M] :=
 TangentSpace (MI n) (M:=M)
private abbrev HSF:=@HasStrictFDerivAt
private abbrev DWA:=@DifferentiableWithinAt ℝ _
private abbrev DOn:=@DifferentiableOn ℝ _
private abbrev DAt:=@DifferentiableAt ℝ _
private abbrev Dif:=@Differentiable ℝ _
private abbrev CMp:=ContinuousMap
private abbrev SCT := SecondCountableTopology
private abbrev LCS := LocallyCompactSpace
private abbrev FD:=FiniteDimensional ℝ
private abbrev NSR:=NormedSpace ℝ
private abbrev NACG:=NormedAddCommGroup
private abbrev ITG:=IsTopologicalGroup
private abbrev TSp:=TopologicalSpace
private abbrev CCs:=ConnectedComponents
private abbrev SCS := SimplyConnectedSpace
private abbrev CSp:=ConnectedSpace
private abbrev IIn:=@IntervalIntegrable
private noncomputable abbrev vol {α : Type*}[MeasureTheory.MeasureSpace α] :=
 (MeasureTheory.volume:MeasureTheory.Measure α)
private abbrev mP:=MvPolynomial
private abbrev cEx:=@ContinuousLinearMap.ext
private abbrev cF1:=@ContinuousLinearMap.fst ℝ _
private abbrev cF2:=@ContinuousLinearMap.snd ℝ _
private abbrev cI1:=@ContinuousLinearMap.inl ℝ _
private abbrev cI2:=@ContinuousLinearMap.inr ℝ _
private abbrev cIC:=@ContinuousLinearMap.id_comp
private abbrev cCD:=@ContinuousLinearMap.comp_id
private noncomputable abbrev cSR:=@ContinuousLinearMap.smulRight
private abbrev cOC:=@ContinuousLinearMap.opNorm_comp_le
private abbrev cLO:=@ContinuousLinearMap.le_opNorm
private abbrev eGL:=@EuclideanDomain.gcd_dvd_left
private abbrev eGR:=@EuclideanDomain.gcd_dvd_right
private abbrev eGZ:=@EuclideanDomain.gcd_eq_zero_iff
private abbrev pMR:=@Polynomial.mem_roots
private abbrev pEM:=@Polynomial.eval_mul
private abbrev pEA:=@Polynomial.eval_add
private abbrev pES:=@Polynomial.eval_sub
private abbrev pEP:=@Polynomial.eval_pow
private abbrev pEX:=@Polynomial.eval_X
private abbrev pEC:=@Polynomial.eval_C
private noncomputable abbrev pAe:=@Polynomial.aeval
private abbrev pEv:=@Polynomial.eval
private noncomputable abbrev pC:=@Polynomial.C
private noncomputable abbrev pX:=@Polynomial.X
private noncomputable abbrev mEv:=@MvPolynomial.eval
private noncomputable abbrev mC:=@MvPolynomial.C
private noncomputable abbrev mX:=@MvPolynomial.X
private abbrev fSCg:=@Finset.sum_congr
private abbrev fMF:=@Finset.mem_filter
private abbrev fMR:=@Finset.mem_range
private abbrev fMUv:=@Finset.mem_univ
private abbrev fMI:=@Finset.mem_image
private abbrev fMIn:=@Finset.mem_insert
private abbrev fSL:=@Finset.sum_le_sum
private abbrev fRg:=Finset.range
private abbrev rNN:=@Real.norm_of_nonneg
private abbrev rNA:=@Real.norm_eq_abs
private abbrev eFA:=@Filter.Eventually.of_forall
private abbrev dCF:=@DFunLike.congr_fun
private abbrev wNZ:=@WithTop.coe_ne_zero
private abbrev eNZ:=ENat.top_ne_zero
private abbrev mLL:=@mul_le_mul_of_nonneg_left
private abbrev mLR:=@mul_le_mul_of_nonneg_right
private abbrev mCZ:=@mem_closedBall_zero_iff
private abbrev mBZ:=@mem_ball_zero_iff
private abbrev cSC:=@Metric.closedBall_subset_closedBall
private abbrev cSB:=@Metric.closedBall_subset_ball
private abbrev bSC:=@Metric.ball_subset_closedBall
private abbrev bSB:=@Metric.ball_subset_ball
private abbrev mCS:=@Metric.mem_closedBall_self
private abbrev mBS:=@Metric.mem_ball_self
private abbrev bMN:=@Metric.ball_mem_nhds
private abbrev oBl:=@Metric.isOpen_ball
private abbrev cCB:=@Metric.isClosed_closedBall
private abbrev kCB:=@isCompact_closedBall
private abbrev cSV:=@continuous_subtype_val
private abbrev cCt:=@continuous_const
private abbrev cOCt:=@continuousOn_const
private abbrev cACt:=@continuousAt_const
private abbrev Ply:=Polynomial
private abbrev SMd := Submodule
private abbrev SGp := Subgroup
private noncomputable abbrev nexp {𝔸 : Type*}[NormedRing 𝔸][NormedAlgebra ℝ 𝔸] :=
 NormedSpace.exp (𝔸:=𝔸)
private abbrev HDW:=@HasDerivWithinAt
private abbrev HDA:=@HasDerivAt
private abbrev HFW:=@HasFDerivWithinAt
private abbrev CAt:=@ContinuousAt
private abbrev LWi:=@LipschitzWith
private abbrev eOM:=@Filter.eventually_of_mem
private abbrev eNI:=@Metric.eventually_nhds_iff
private abbrev uCI:=@Metric.uniformContinuousOn_iff
private abbrev tNh:=@Metric.tendsto_nhds
private abbrev mNI:=@Metric.mem_nhds_iff
private abbrev oIf:=@Metric.isOpen_iff
private abbrev mTF:=@Multiset.mem_toFinset
private abbrev nLS:=@Nat.le_of_succ_le
private abbrev nCN:=@Nat.cast_nonneg
private abbrev nCP:=@Nat.cast_pos
private abbrev nCL:=@Nat.cast_le
private abbrev iIC:=@intervalIntegral.integral_congr
private abbrev iIS:=@intervalIntegral.integral_smul
private abbrev iIB:=@intervalIntegral.integral_sub
private abbrev iIA:=@intervalIntegral.integral_add
private abbrev iFT:=@intervalIntegral.integral_eq_sub_of_hasDerivAt
private abbrev iNB:=@intervalIntegral.norm_integral_le_of_norm_le_const
private abbrev nNN:=@norm_nonneg
private abbrev hLS:=@half_lt_self
private abbrev hPs:=@half_pos
private abbrev lOL:=@le_of_lt
private abbrev nOG:=@ne_of_gt
private abbrev lLL:=@lt_of_le_of_lt
private abbrev lTL:=@lt_of_lt_of_le
private abbrev mNN:=@mul_nonneg
private abbrev dNN:=@div_nonneg
private abbrev aNN:=@add_nonneg
private abbrev sNN:=@sub_nonneg
private abbrev dZR:=@dist_zero_right
private abbrev dEN:=@dist_eq_norm
private abbrev nAL:=@norm_add_le
private abbrev nSR:=@norm_sub_rev
private abbrev nSm:=@norm_smul
private abbrev aNNg:=@abs_of_nonneg
private abbrev aPs:=@abs_of_pos
private abbrev kIc:=@isCompact_Icc
private abbrev pIc:=@isPreconnected_Icc
private abbrev cId:=@continuous_id
private abbrev cFs:=@continuous_fst
private abbrev cSn:=@continuous_snd
private abbrev zLO:=@zero_le_one
private abbrev zTO:=@zero_lt_one
namespace N1
private noncomputable def z026 (r:ℝ):ℤ := if r<0 then -1 else if 0<r then 1 else 0
private lemma z019 (r:ℝ):z026 r=0↔r=0:=by
 unfold z026
 split_ifs with h1 h2
 · constructor <;> intro h
   · norm_num at h
   · linarith
 · constructor <;> intro h
   · norm_num at h
   · linarith
 · constructor <;> intro _
   · linarith
   · rfl
private lemma z06 {α : Type*}[TSp α]{s:Set α}
 (q:IsPreconnected s){f:α → ℝ}(r:ContinuousOn f s) (d:∀ x∈s,f x≠0)
 {x y:α}(o:x∈s) (k:y∈s):z026 (f x)=z026 (f y):=by
 have j:∀ a∈s,∀ b∈s,¬ (f a<0∧0<f b):=by
  intro a u b hb ⟨hfa,hfb⟩;rcases q.intermediate_value u hb r ⟨hfa.le,hfb.le⟩ with⟨z,hz,p⟩
  exact d z hz p
 rcases lt_trichotomy (f x) 0 with hxn | hx0 | e
 · rcases lt_trichotomy (f y) 0 with i | hy0 | hyp
   · simp[z026,hxn,i]
   · exact False.elim (d y k hy0)
   · exact False.elim (j x o y k ⟨hxn,hyp⟩)
 · exact False.elim (d x o hx0)
 · rcases lt_trichotomy (f y) 0 with i | hy0 | hyp
   · exact False.elim (j y k x o ⟨i,e⟩)
   · exact False.elim (d y k hy0)
   · simp[z026,e,hyp,not_lt.mpr e.le,not_lt.mpr hyp.le]
private lemma z012 {α : Type*}[TSp α]{C:Set α} (hC:IsPreconnected C){f:α → ℝ}(hf:ContinuousOn f C)
 (j:∀ x∈C,f x=0→∀ᶠ y in nhds x,y∈C→f y=0) :
 ∀ x∈C,∀ y∈C,z026 (f x)=z026 (f y):=by
 have:PreconnectedSpace C := Subtype.preconnectedSpace hC;let U:Set C:={z:C | f z.1=0}
 have e:IsClosed U:=by
  have p:Continuous (fun z:C=>f z.1) :=
   hf.comp_continuous cSV (fun z=>z.2)
  exact isClosed_singleton.preimage p
 have i:IsOpen U:=by
  rw[isOpen_iff_mem_nhds];intro z o
  have q:=continuous_subtype_val.continuousAt.preimage_mem_nhds (j z.1 z.2 o)
  exact mem_of_superset q (fun w hw=>hw w.2)
 rcases isClopen_iff.mp ⟨e,i⟩ with hempty | huniv
 · have r:∀ x∈C,f x≠0:=by
    intro x k u;have d:(⟨x,k⟩:C)∈U:=u;rw[hempty] at d;exact d
   exact fun x k y hy=>z06 hC hf r k hy
 · have o:∀ x∈C,f x=0:=by
    intro x k;have d:(⟨x,k⟩:C)∈U:=by rw[huniv];trivial
    exact d
   intro x k y hy;rw[o x k,o y hy]
private lemma z0c {α β : Type*}[TSp α]{C:Set α} (r:IsPreconnected C){g:α → β}
 (j:∀ x∈C,∀ᶠ y in nhds x,y∈C→g y=g x)
 {x y:α}(u:x∈C) (hy:y∈C):g y=g x:=by
 have:PreconnectedSpace C := Subtype.preconnectedSpace r;let U:Set C:={z:C | g z.1=g x}
 have e:IsOpen U:=by
  rw[isOpen_iff_mem_nhds];intro z o
  have k:=continuous_subtype_val.continuousAt.preimage_mem_nhds (j z.1 z.2)
  exact mem_of_superset k (fun w p=>(p w.2).trans o)
 have i:IsOpen Uᶜ:=by
  rw[isOpen_iff_mem_nhds];intro z o
  have k:=continuous_subtype_val.continuousAt.preimage_mem_nhds (j z.1 z.2)
  exact mem_of_superset k (fun w p q=>o ((p w.2).symm.trans q))
 rcases isClopen_iff.mp ⟨isOpen_compl_iff.mp i,e⟩ with he | hu
 · have d:(⟨x,u⟩:C)∈U:=rfl
   rw[he] at d;exact False.elim d
 · have d:(⟨y,hy⟩:C)∈U:=by rw[hu];trivial
   exact d
private lemma z01a {N:ℕ}(p:mP (Fin N) ℝ) : Continuous (fun x:Fin N→ℝ=>mEv x p):=by
 induction p using MvPolynomial.induction_on with
 | C a=>simpa only[MvPolynomial.eval_C] using cCt
 | add p q hp hq =>
  simp only[map_add];exact hp.add hq
 | mul_X p i hp =>
  simp only[map_mul,MvPolynomial.eval_X];exact hp.mul (continuous_apply i)
private lemma z018 {N:ℕ} : Continuous (fun p:ℝ × (Fin N→ℝ)=>(Fin.cons p.1 p.2:Fin (N+1)→ℝ)):=by
 refine continuous_pi (fun i=>?_)
 refine Fin.cases ?_ ?_ i
 · simpa using cFs
 · intro j
   simp only[Fin.cons_succ];exact(continuous_apply j).comp cSn
private abbrev MvR (N:ℕ):=mP (Fin N) ℝ
private noncomputable def z022 {N:ℕ}(x:Fin N→ℝ) (A:Ply (MvR N)) : Ply ℝ := A.map (mEv x)
private noncomputable def z01e {N:ℕ}(A:Ply (MvR N)):Finset (MvR N) :=
 (fRg (A.natDegree+1)).image A.coeff
private lemma z01 {N:ℕ}{A:Ply (MvR N)} {x y:Fin N→ℝ} (h:∀ q∈z01e A,z026 (mEv x q)=z026 (mEv y q))
 (k:ℕ):(z022 x A).coeff k=0↔(z022 y A).coeff k=0:=by
 simp only[z022,Polynomial.coeff_map]
 by_cases hk:k≤A.natDegree
 · have d:A.coeff k∈z01e A :=
    Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩
   rw[← z019,← z019,h _ d]
 · have e:A.coeff k=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
   simp[e]
private lemma z07 {N:ℕ}{A:Ply (MvR N)} {x y:Fin N→ℝ} (h:∀ q∈z01e A,z026 (mEv x q)=z026 (mEv y q)) :
 z022 x A=0↔z022 y A=0:=by
 simp only[Polynomial.ext_iff,Polynomial.coeff_zero,z01 h]
private lemma z05 {N:ℕ}{A:Ply (MvR N)} {x y:Fin N→ℝ} (h:∀ q∈z01e A,z026 (mEv x q)=z026 (mEv y q)) :
 (z022 x A).natDegree=(z022 y A).natDegree:=by
 apply le_antisymm
 · rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
   intro k d;exact(z01 h k).mpr (Polynomial.coeff_eq_zero_of_natDegree_lt d)
 · rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
   intro k d;exact(z01 h k).mp (Polynomial.coeff_eq_zero_of_natDegree_lt d)
private noncomputable def z01f {N:ℕ}(B:Ply (MvR N)) (d:ℕ) : Ply (MvR N) :=
 ∑ i∈fRg (d+1),Polynomial.monomial i (B.coeff i)
private lemma z01d {N:ℕ}(B:Ply (MvR N)) (d k:ℕ) :
 (z01f B d).coeff k = if k≤d then B.coeff k else 0:=by
 simp only[z01f,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
 by_cases hk:k≤d
 · rw[if_pos hk,Finset.sum_eq_single k]
   · simp
   · intro i _ e;exact if_neg e
   · intro j;exact False.elim (j (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
 · rw[if_neg hk]
   apply Finset.sum_eq_zero
   intro i o
   have e:i≠k:=by
    have p:=Finset.mem_range.mp o;omega
   exact if_neg e
private lemma z015 {N:ℕ}(x:Fin N→ℝ) (B:Ply (MvR N)) (d:ℕ) (i:(z022 x B).natDegree≤d) :
 z022 x (z01f B d)=z022 x B:=by
 ext k;simp only[z022,Polynomial.coeff_map,z01d]
 split_ifs with hk
 · rfl
 · symm
   have e:(z022 x B).natDegree<k:=by omega
   simpa[z022] using Polynomial.coeff_eq_zero_of_natDegree_lt e
private noncomputable def z023 {N:ℕ}(A B:Ply (MvR N)) (k d:ℕ) : Ply (MvR N) := pC (B.coeff d)*A -
  pC (A.coeff k)*(z01f B d*pX^(k - d))
private lemma z013 {N:ℕ}(A B:Ply (MvR N)) (k d:ℕ) (q:d≤k) (r:∀ j,k<j→A.coeff j=0) :
 ∀ j,k≤j→(z023 A B k d).coeff j=0:=by
 intro j u;have e:k - d≤j:=by omega
 simp only[z023,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
  Polynomial.coeff_mul_X_pow',if_pos e,z01d]
 by_cases hjk:j=k
 · subst hjk
   have i:j - (j - d)=d:=by omega
   rw[i,if_pos le_rfl];ring
 · have o:k<j:=by omega
   have p:¬ (j - (k - d)≤d):=by omega
   rw[r j o,if_neg p];ring
private lemma z0a {K:Type*}[Field K]{p q:Ply K} (d:p ∣ q) (e:q ∣ p):p.natDegree=q.natDegree:=by
 by_cases hp:p=0
 · subst hp
   rw[zero_dvd_iff.mp d]
 · have i:q≠0:=by rintro rfl;exact hp (zero_dvd_iff.mp e)
   exact le_antisymm (Polynomial.natDegree_le_of_dvd d i)
    (Polynomial.natDegree_le_of_dvd e hp)
private lemma z0d {N:ℕ}(x:Fin N→ℝ) (A B:Ply (MvR N))
 (k d:ℕ) (p:z022 x B≠0) (i:(z022 x B).natDegree=d) :
 (EuclideanDomain.gcd (z022 x A) (z022 x B)).natDegree =
  (EuclideanDomain.gcd (z022 x (z023 A B k d)) (z022 x B)).natDegree:=by
 set a:=z022 x A
 set b:=z022 x B
 set r:=z022 x (z023 A B k d)
 have q:b.coeff d≠0:=by
  rw[← i];exact Polynomial.leadingCoeff_ne_zero.mpr p
 have e:z022 x (z01f B d)=b:=z015 x B d i.le
 have hr:r=pC (b.coeff d)*a -
  (pC (a.coeff k)*pX^(k - d))*b:=by
  have u:mEv x (A.coeff k)=a.coeff k :=
   (Polynomial.coeff_map (mEv x) k).symm
  have z:mEv x (B.coeff d)=b.coeff d :=
   (Polynomial.coeff_map (mEv x) d).symm
  have aa:(z01f B d).map (mEv x)=b:=e
  simp only[r,z023,z022,Polynomial.map_sub,Polynomial.map_mul,
   Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,u,z,aa]
  change pC (b.coeff d)*a -
   pC (a.coeff k)*(b*pX^(k - d))=_
  ring
 apply z0a
 · refine EuclideanDomain.dvd_gcd ?_ (eGR a b)
   rw[hr]
   exact dvd_sub (dvd_mul_of_dvd_right (eGL a b) _)
    (dvd_mul_of_dvd_right (eGR a b) _)
 · refine EuclideanDomain.dvd_gcd ?_ (eGR r b)
   have ab:EuclideanDomain.gcd r b ∣ pC (b.coeff d)*a:=by
    have j:pC (b.coeff d)*a =
     r+(pC (a.coeff k)*pX^(k - d))*b:=by
     rw[hr];ring
    rw[j]
    exact dvd_add (eGL r b)
     (dvd_mul_of_dvd_right (eGR r b) _)
   have o:=dvd_mul_of_dvd_right ab (pC (b.coeff d)⁻¹)
   rwa[← mul_assoc,← Polynomial.C_mul,inv_mul_cancel₀ q,Polynomial.C_1,one_mul] at o
private noncomputable def z025 {N:ℕ}(B:Ply (MvR N)) (d:ℕ) : ℕ → Ply (MvR N)→Ply (MvR N)
 | 0,A=>A
 | m+1,A=>z025 B d m (z023 A B (d+m) d)
private lemma z016 {N:ℕ}(B:Ply (MvR N)) (d:ℕ) : ∀(m:ℕ) (A:Ply (MvR N)),(∀ j,d+m≤j→A.coeff j=0) →
  ∀ j,d≤j→(z025 B d m A).coeff j=0
 | 0,_,hA=>fun j e=>hA j (by simpa using e)
 | m+1,A,hA =>
  z016 B d m (z023 A B (d+m) d)
   (z013 A B (d+m) d (Nat.le_add_right d m)
    (fun j e=>hA j (by omega)))
private lemma z0f {N:ℕ}(x:Fin N→ℝ) (B:Ply (MvR N))
 (d:ℕ) (hB0:z022 x B≠0) (hBd:(z022 x B).natDegree=d) :
 ∀(m:ℕ) (A:Ply (MvR N)),
  (EuclideanDomain.gcd (z022 x A) (z022 x B)).natDegree =
   (EuclideanDomain.gcd (z022 x (z025 B d m A)) (z022 x B)).natDegree
 | 0,_ => rfl
 | m+1,A =>
  (z0d x A B (d+m) d hB0 hBd).trans
   (z0f x B d hB0 hBd m (z023 A B (d+m) d))
private noncomputable def z027 {N:ℕ}(A B:Ply (MvR N)) (d:ℕ) : Ply (MvR N) :=
 z025 B d (A.natDegree+1 - d) A
private lemma z01b {N:ℕ}(A B:Ply (MvR N)){d:ℕ}(o:1≤d) : (z027 A B d).natDegree<d:=by
 have e:∀ j,d≤j→(z027 A B d).coeff j=0:=by
  refine z016 B d (A.natDegree+1 - d) A (fun j i=>?_)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
 have k:(z027 A B d).natDegree≤d - 1:=by
  rw[Polynomial.natDegree_le_iff_coeff_eq_zero];exact fun j i=>e j (by omega)
 omega
private lemma z017 {K:Type*}[Field K][DecidableEq K] (p q:Ply K) :
 (EuclideanDomain.gcd p q).natDegree=(EuclideanDomain.gcd q p).natDegree :=
 z0a
  (EuclideanDomain.dvd_gcd (eGR p q) (eGL p q))
  (EuclideanDomain.dvd_gcd (eGR q p) (eGL q p))
private noncomputable def z024 {N:ℕ} : (n:ℕ)→Ply (MvR N)→Ply (MvR N)→Finset (MvR N)
 | 0,A,B=>z01e A∪z01e B
 | m+1,A,B =>
  z01e A∪z01e B ∪
   (Finset.Icc 1 (min m B.natDegree)).attach.biUnion (fun d =>
    have:d.1<m+1 :=
     Nat.lt_succ_of_le (le_trans (Finset.mem_Icc.mp d.2).2 (min_le_left _ _))
    z024 d.1 B (z027 A B d.1))
termination_by n=>n
private lemma z02 {N:ℕ}(n:ℕ) : ∀(A B:Ply (MvR N)) (x y:Fin N→ℝ),B.natDegree<n →
  (∀ q∈z024 n A B,z026 (mEv x q)=z026 (mEv y q)) →
  (EuclideanDomain.gcd (z022 x A) (z022 x B)).natDegree =
   (EuclideanDomain.gcd (z022 y A) (z022 y B)).natDegree:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro A B x y hBn hsign;rcases n with _ | m
  · omega
  rw[z024] at hsign
  have hA:∀ q∈z01e A,
   z026 (mEv x q)=z026 (mEv y q) :=
   fun q k=>hsign q (Finset.mem_union_left _ (Finset.mem_union_left _ k))
  have u:∀ q∈z01e B,
   z026 (mEv x q)=z026 (mEv y q) :=
   fun q k=>hsign q (Finset.mem_union_left _ (Finset.mem_union_right _ k))
  have e:(z022 x B).natDegree=(z022 y B).natDegree :=
   z05 u
  by_cases hBx:z022 x B=0
  · have i:z022 y B=0:=(z07 u).mp hBx
    rw[hBx,i]
    have z:(EuclideanDomain.gcd (z022 x A) 0).natDegree=(z022 x A).natDegree :=
     z0a (eGL _ _)
      (EuclideanDomain.dvd_gcd dvd_rfl (dvd_zero _))
    have aa:(EuclideanDomain.gcd (z022 y A) 0).natDegree=(z022 y A).natDegree :=
     z0a (eGL _ _)
      (EuclideanDomain.dvd_gcd dvd_rfl (dvd_zero _))
    rw[z,aa,z05 hA]
  · have i:z022 y B≠0:=fun h=>hBx ((z07 u).mpr h)
    set d:=(z022 x B).natDegree with hd_def
    by_cases hd0:d=0
    · have af:(EuclideanDomain.gcd (z022 x A) (z022 x B)).natDegree≤0 :=
       hd0▸Polynomial.natDegree_le_of_dvd (eGR _ _) hBx
      have ag:(EuclideanDomain.gcd (z022 y A) (z022 y B)).natDegree≤0 :=
       (e.symm.trans hd0) ▸
        Polynomial.natDegree_le_of_dvd (eGR _ _) i
      omega
    · have o:1≤d:=by omega
      have ab:d≤B.natDegree:=Polynomial.natDegree_map_le
      have j:d∈Finset.Icc 1 (min m B.natDegree) :=
       Finset.mem_Icc.mpr ⟨o,le_min (by omega) ab⟩
      have p:∀ q∈z024 d B (z027 A B d),
       z026 (mEv x q)=z026 (mEv y q) :=
       fun q k=>hsign q (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨⟨d,j⟩,Finset.mem_attach _ _,k⟩))
      have r := ih d (by omega) B (z027 A B d) x y (z01b A B o) p
      have ac:(EuclideanDomain.gcd (z022 x A) (z022 x B)).natDegree =
       (EuclideanDomain.gcd (z022 x (z027 A B d)) (z022 x B)).natDegree :=
       z0f x B d hBx rfl (A.natDegree+1 - d) A
      have ad:(EuclideanDomain.gcd (z022 y A) (z022 y B)).natDegree =
       (EuclideanDomain.gcd (z022 y (z027 A B d)) (z022 y B)).natDegree :=
       z0f y B d i e.symm (A.natDegree+1 - d) A
      rw[ac,z017,r,← z017,← ad]
private noncomputable def z021 (P:Ply ℝ):Ply ℂ := P.map (algebraMap ℝ ℂ)
private lemma z014 (r:ℝ):algebraMap ℝ ℂ r=(r:ℂ):=rfl
private lemma z010 (P:Ply ℝ) (r:ℝ) : (z021 P).eval (r:ℂ)=((P.eval r:ℝ):ℂ):=by
 simp only[z021,Polynomial.eval_eq_sum_range,
  Polynomial.natDegree_map (algebraMap ℝ ℂ),Polynomial.coeff_map,z014,
  Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]
private lemma z00 (P:Ply ℂ) (j:P≠0) :
 P.roots.toFinset.card+(EuclideanDomain.gcd P P.derivative).natDegree=P.natDegree:=by
 set G:=EuclideanDomain.gcd P P.derivative
 have u:G≠0:=by
  intro h0;exact j (zero_dvd_iff.mp (h0▸eGL P P.derivative))
 have d:P.natDegree = ∑ z∈P.roots.toFinset,P.rootMultiplicity z:=by
  rw[(IsAlgClosed.splits P).natDegree_eq_card_roots,← Multiset.toFinset_sum_count_eq P.roots]
  exact fSCg rfl (fun z _ => Polynomial.count_roots P)
 have k:G.roots.toFinset⊆P.roots.toFinset:=by
  intro z e;rw[mTF,pMR u] at e;rw[mTF,pMR j];exact Polynomial.IsRoot.dvd e (eGL P P.derivative)
 have o:G.natDegree = ∑ z∈P.roots.toFinset,G.rootMultiplicity z:=by
  rw[(IsAlgClosed.splits G).natDegree_eq_card_roots,← Multiset.toFinset_sum_count_eq G.roots]
  have h1 : ∑ z∈G.roots.toFinset,G.roots.count z =
   ∑ z∈G.roots.toFinset,G.rootMultiplicity z :=
   fSCg rfl (fun z _ => Polynomial.count_roots G)
  rw[h1];refine Finset.sum_subset k (fun z _ e=>?_);rw[mTF,pMR u] at e
  exact Polynomial.rootMultiplicity_eq_zero e
 have p:∀ z∈P.roots.toFinset,G.rootMultiplicity z=P.rootMultiplicity z - 1:=by
  intro z q;have e:P.IsRoot z:=(pMR j).mp (Multiset.mem_toFinset.mp q)
  have aa:1≤P.rootMultiplicity z:=(Polynomial.rootMultiplicity_pos j).mpr e
  have r:P.derivative.rootMultiplicity z=P.rootMultiplicity z - 1 :=
   Polynomial.derivative_rootMultiplicity_of_root e
  have i:P.derivative≠0:=by
   intro ab;have ac:P.natDegree=0:=Polynomial.derivative_eq_zero.mp ab
   have af:P.rootMultiplicity z≤P.natDegree:=by
    rw[d]
    exact Finset.single_le_sum (f:=fun w=>P.rootMultiplicity w)
     (fun _ _ => Nat.zero_le _) q
   omega
  apply le_antisymm
  · rw[← r,Polynomial.le_rootMultiplicity_iff i]
    exact dvd_trans (Polynomial.pow_rootMultiplicity_dvd G z)
     (eGR P P.derivative)
  · rw[Polynomial.le_rootMultiplicity_iff u]
    refine EuclideanDomain.dvd_gcd ?_ ?_
    · exact(Polynomial.le_rootMultiplicity_iff j).mp (Nat.sub_le _ _)
    · exact(Polynomial.le_rootMultiplicity_iff i).mp r.ge
 rw[d,o,fSCg rfl p,Finset.card_eq_sum_ones,← Finset.sum_add_distrib];refine fSCg rfl (fun z e=>?_)
 rw[mTF,pMR j] at e;have aa:1≤P.rootMultiplicity z:=(Polynomial.rootMultiplicity_pos j).mpr e;omega
private lemma z0b (P:Ply ℝ) (r:P≠0) : (z021 P).roots.toFinset.card =
  P.natDegree - (EuclideanDomain.gcd P P.derivative).natDegree:=by
 have j:z021 P≠0:=Polynomial.map_ne_zero r;have o:=z00 (z021 P) j
 have p:(z021 P).natDegree=P.natDegree:=Polynomial.natDegree_map (algebraMap ℝ ℂ)
 have d:(z021 P).derivative=z021 P.derivative :=
  Polynomial.derivative_map P (algebraMap ℝ ℂ)
 have q:(EuclideanDomain.gcd (z021 P) (z021 P).derivative).natDegree =
  (EuclideanDomain.gcd P P.derivative).natDegree:=by
  rw[d];let g:=EuclideanDomain.gcd P P.derivative
  have k:(z021 g).natDegree=g.natDegree :=
   Polynomial.natDegree_map (algebraMap ℝ ℂ)
  rw[← k];apply z0a
  · have e:=EuclideanDomain.gcd_eq_gcd_ab P P.derivative
    have i:z021 g =
     z021 P*z021 (EuclideanDomain.gcdA P P.derivative) +
     z021 P.derivative*z021 (EuclideanDomain.gcdB P P.derivative):=by
     simp only[g,z021];rw[e,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
    rw[i]
    exact dvd_add (dvd_mul_of_dvd_left (eGL _ _) _)
     (dvd_mul_of_dvd_left (eGR _ _) _)
  · exact EuclideanDomain.dvd_gcd
     (Polynomial.map_dvd (algebraMap ℝ ℂ) (eGL _ _))
     (Polynomial.map_dvd (algebraMap ℝ ℂ) (eGR _ _))
 omega
private lemma z03 (P₀:Ply ℂ) (d:ℕ) (aa:P₀.natDegree≤d) {e:ℂ}(ab:P₀.eval e=0){ε : ℝ}(hε : 0<ε)
 (ah:∀ w∈Metric.sphere e ε,P₀.eval w≠0) :
 ∃ δ : ℝ,0<δ∧∀ P:Ply ℂ,P.natDegree≤d →(∀ k≤d,‖P.coeff k - P₀.coeff k‖<δ) →
  ∃ w∈ball e ε,P.eval w=0:=by
 have an:(Metric.sphere e ε).Nonempty :=
  ⟨e+(ε : ℂ),by simp[aPs hε]⟩
 have ac:ContinuousOn (fun w:ℂ=>‖P₀.eval w‖) (Metric.sphere e ε) :=
  P₀.continuous.norm.continuousOn
 obtain⟨z,ad,ai⟩:=(isCompact_sphere e ε).exists_isMinOn an ac
 set μ:=‖P₀.eval z‖
 have hμ : 0<μ:=norm_pos_iff.mpr (ah z ad)
 set M:ℝ:=max 1 (‖e‖+ε)
 have aj:1≤M := le_max_left _ _;have ae:0<M := lTL zTO aj
 have o:0<((d+1:ℕ):ℝ)*M^d :=
  mul_pos (Nat.cast_pos.mpr (Nat.succ_pos d)) (pow_pos ae d)
 refine⟨(μ / 3)/(((d+1:ℕ):ℝ)*M^d),div_pos (by linarith) o,?_⟩
 intro P hdP hcoeff
 have p:∀ w∈cb e ε,‖P.eval w - P₀.eval w‖<μ / 2:=by
  intro w i
  have ao:‖w‖≤M:=by
   have h1:‖w - e‖≤ε:=by simpa[mem_closedBall,dEN] using i
   have h2:‖w‖≤‖e‖+ε:=by
    calc
     ‖w‖=‖(w - e)+e‖:=by ring_nf
     _ ≤ ‖w - e‖+‖e‖:=nAL _ _
     _ ≤ ‖e‖+ε:=by linarith
   exact le_trans h2 (le_max_right _ _)
  have af:P.eval w - P₀.eval w =
   ∑ k∈fRg (d+1),(P.coeff k - P₀.coeff k)*w^k:=by
   rw[Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdP),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le aa),← Finset.sum_sub_distrib]
   refine fSCg rfl (fun k _ => by ring)
  rw[af]
  have aw:‖∑ k∈fRg (d+1),(P.coeff k - P₀.coeff k)*w^k‖ ≤
   ∑ _k∈fRg (d+1),
    ((μ / 3)/(((d+1:ℕ):ℝ)*M^d))*M^d:=by
   refine le_trans (norm_sum_le _ _) (fSL (fun k hk=>?_))
   rw[norm_mul,norm_pow];have ak:k≤d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
   have al:‖w‖^k≤M^d :=
    le_trans (pow_le_pow_left₀ (nNN w) ao k) (pow_le_pow_right₀ aj ak)
   exact mul_le_mul (hcoeff k ak).le al (pow_nonneg (nNN w) k)
    (dNN (by linarith) o.le)
  have ap:(∑ _k∈fRg (d+1),
   ((μ / 3)/(((d+1:ℕ):ℝ)*M^d))*M^d)=μ / 3:=by
   rw[Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc];field_simp [o.ne']
  linarith
 have q:∀ w∈Metric.sphere e ε,μ / 2<‖P.eval w‖:=by
  intro w i;have h1:μ≤‖P₀.eval w‖:=ai i
  have h2:‖P.eval w - P₀.eval w‖<μ / 2:=p w (Metric.sphere_subset_closedBall i)
  have h3:‖P₀.eval w‖≤‖P.eval w‖+‖P.eval w - P₀.eval w‖:=by
   calc
    ‖P₀.eval w‖=‖P.eval w - (P.eval w - P₀.eval w)‖:=by ring_nf
    _ ≤ ‖P.eval w‖+‖P.eval w - P₀.eval w‖:=norm_sub_le _ _
  linarith
 have aq:∃ w∈cb e ε,P.eval w=0:=by
  by_contra hno
  push Not at hno
  let f:ℂ → ℂ:=fun w=>(P.eval w)⁻¹
  have j:DiffContOnCl ℂ f (ball e ε):=by
   refine⟨fun w i=>?_,fun w i=>?_⟩
   · exact(P.differentiableAt.inv (hno w (bSC i))).differentiableWithinAt
   · rw[closure_ball e hε.ne'] at i
     exact(P.continuous.continuousAt.inv₀ (hno w i)).continuousWithinAt
  have ar:∀ w∈frontier (ball e ε),‖f w‖≤(μ / 2)⁻¹:=by
   rw[frontier_ball e hε.ne'];intro w i;rw[norm_inv];exact inv_anti₀ (by linarith) (q w i).le
  have ag:e∈closure (ball e ε):=by
   rw[closure_ball e hε.ne'];exact mCS hε.le
  have az:=Complex.norm_le_of_forall_mem_frontier_norm_le
   Metric.isBounded_ball j ar ag
  have u:‖P.eval e‖<μ / 2:=by
   simpa[ab] using p e (mCS hε.le)
  have r:0<‖P.eval e‖ :=
   norm_pos_iff.mpr (hno e (mCS hε.le))
  have aA:(μ / 2)⁻¹<‖f e‖:=by
   rw[norm_inv];exact(inv_lt_inv₀ (by linarith) r).mpr u
  linarith
 rcases aq with⟨w,i,am⟩;refine⟨w,?_,am⟩;rw[mem_ball];rw[mem_closedBall] at i
 rcases lt_or_eq_of_le i with hlt | heq
 · exact hlt
 · have au:μ / 2<‖P.eval w‖:=q w heq
   rw[am,norm_zero] at au;linarith
private lemma z01c (S:Finset ℂ) : ∃ ε : ℝ,0<ε ∧ (∀ d ∈ S,∀ e ∈ S,d≠e→2*ε < dist d e) ∧
  (∀ z ∈ S,z.im≠0→ε < |z.im|):=by
 let T:Finset ℝ :=
  ((S ×ˢ S).filter (fun p=>p.1≠p.2)).image (fun p=>dist p.1 p.2/3) ∪
   (S.filter (fun z=>z.im≠0)).image (fun z=>|z.im| / 2)
 by_cases hT:T.Nonempty
 · refine⟨T.min' hT,?_,?_,?_⟩
   · have j:=Finset.min'_mem T hT
     rcases Finset.mem_union.mp j with h1 | h2
     · rcases Finset.mem_image.mp h1 with⟨p,hp,q⟩
       rw[← q];have i:p.1≠p.2:=(Finset.mem_filter.mp hp).2
       exact div_pos (dist_pos.mpr i) (by norm_num)
     · rcases Finset.mem_image.mp h2 with⟨z,r,u⟩
       rw[← u];have i:z.im≠0:=(Finset.mem_filter.mp r).2
       exact div_pos (abs_pos.mpr i) (by norm_num)
   · intro d k e o i
     have j:dist d e/3∈T:=Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(d,e),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨k,o⟩,i⟩,rfl⟩)
     have ab:T.min' hT≤dist d e/3:=Finset.min'_le T _ j;have aa:0<dist d e:=dist_pos.mpr i;linarith
   · intro z r i
     have j : |z.im| / 2∈T:=Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨r,i⟩,rfl⟩)
     have ab:T.min' hT≤|z.im| / 2:=Finset.min'_le T _ j;have aa:0 < |z.im|:=abs_pos.mpr i;linarith
 · refine⟨1,zTO,?_,?_⟩
   · intro d k e o i
     exact False.elim (hT ⟨dist d e/3,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(d,e),
       Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨k,o⟩,i⟩,rfl⟩)⟩)
   · intro z r i
     exact False.elim (hT ⟨|z.im| / 2,Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨r,i⟩,rfl⟩)⟩)
private lemma z08 {N:ℕ}{C:Set (Fin N→ℝ)} {Q:(Fin N→ℝ)→Ply ℝ}{d m:ℕ}
 (ao:∀ k,ContinuousOn (fun x=>(Q x).coeff k) C)
 (aK:∀ x∈C,Q x≠0)
 (aB:∀ x∈C,(Q x).natDegree=d)
 (af:∀ x∈C,(z021 (Q x)).roots.toFinset.card=m)
 {x₀:Fin N→ℝ}(o:x₀∈C){ε : ℝ}(hε : 0<ε)
 (ag:∀ i∈(z021 (Q x₀)).roots.toFinset,∀ e∈(z021 (Q x₀)).roots.toFinset,i≠e→2*ε < dist i e) :
 ∀ᶠ x in nhds x₀,x∈C →
  (∀ z∈(z021 (Q x₀)).roots.toFinset,∃ w∈(z021 (Q x)).roots.toFinset,w∈ball z ε) ∧
  (∀ w∈(z021 (Q x)).roots.toFinset,∃ z∈(z021 (Q x₀)).roots.toFinset,w∈ball z ε) ∧
  (∀ z∈(z021 (Q x₀)).roots.toFinset,∀ p∈(z021 (Q x)).roots.toFinset,
   ∀ q∈(z021 (Q x)).roots.toFinset,
   p∈ball z ε → q∈ball z ε → p=q):=by
 set S₀:=(z021 (Q x₀)).roots.toFinset
 have ap:∀ x∈C,z021 (Q x)≠0:=fun x hx=>Polynomial.map_ne_zero (aK x hx)
 have aC:∀ x∈C,(z021 (Q x)).natDegree≤d:=by
  intro x hx;rw[z021,Polynomial.natDegree_map (algebraMap ℝ ℂ),aB x hx]
 have ad:∀ z ∈ S₀,∀ᶠ x in nhds x₀,x∈C →
  ∃ w∈(z021 (Q x)).roots.toFinset,w∈ball z ε:=by
  intro z r
  have aq:(z021 (Q x₀)).eval z=0 :=
   (pMR (ap x₀ o)).mp (Multiset.mem_toFinset.mp r)
  have aD:∀ w∈Metric.sphere z ε,(z021 (Q x₀)).eval w≠0:=by
   intro w hw ar
   have aL:w ∈ S₀ :=
    Multiset.mem_toFinset.mpr ((pMR (ap x₀ o)).mpr ar)
   have al:dist w z=ε:=hw
   by_cases hwz:w=z
   · subst hwz;simp at al;linarith
   · have aO:=ag w aL z r hwz;linarith
  obtain⟨δ,hδ,hball⟩:=z03 (z021 (Q x₀)) d
   (aC x₀ o) aq hε aD
  have ab:∀ k∈fRg (d+1),
   ∀ᶠ x in nhds x₀,x∈C → |(Q x).coeff k - (Q x₀).coeff k| < δ:=by
   intro k _;have aE:=(ao k x₀ o).eventually (bMN _ hδ);rw[eventually_nhdsWithin_iff] at aE
   exact aE.mono (fun x hx u=>by simpa[Real.dist_eq] using hx u)
  have aF:∀ᶠ x in nhds x₀,∀ k∈fRg (d+1),
   x∈C → |(Q x).coeff k - (Q x₀).coeff k| < δ :=
   (Filter.eventually_all_finset (fRg (d+1))).mpr ab
  refine aF.mono (fun x hx u=>?_)
  obtain⟨w,hw,ar⟩:=hball (z021 (Q x)) (aC x u) (fun k hk=>by
   have aM:=hx k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) u
   simpa only[z021,Polynomial.coeff_map,z014,← Complex.ofReal_sub,Complex.norm_real,rNA] using aM)
  exact⟨w,Multiset.mem_toFinset.mpr ((pMR (ap x u)).mpr ar),hw⟩
 have am:∀ᶠ x in nhds x₀,∀ z ∈ S₀,x∈C →
  ∃ w∈(z021 (Q x)).roots.toFinset,w∈ball z ε :=
  (Filter.eventually_all_finset S₀).mpr ad
 refine am.mono (fun x hx u=>?_)
 set Sx:=(z021 (Q x)).roots.toFinset
 have au:∀ z ∈ S₀,∃ w ∈ Sx,w∈ball z ε:=fun z r=>hx z r u
 classical
 let f:ℂ → ℂ:=fun z => if r:z ∈ S₀ then (au z r).choose else 0
 have j:∀ z ∈ S₀,f z ∈ Sx∧f z∈ball z ε:=by
  intro z r;simp only[f,dif_pos r];exact(au z r).choose_spec
 have an:InjOn f S₀:=by
  intro i ai e aj aG;by_contra av;have h1:dist (f i) i<ε:=(j i ai).2
  have h2:dist (f e) e<ε:=(j e aj).2
  have h3:dist i e≤dist (f i) i+dist (f e) e:=by
   rw[aG,dist_comm (f e) i];exact dist_triangle i (f e) e
  have h4:=ag i ai e aj av;linarith
 have ae:S₀.image f ⊆ Sx:=by
  intro w hw;rcases Finset.mem_image.mp hw with⟨z,r,rfl⟩;exact(j z r).1
 have aa:S₀.image f = Sx:=by
  refine Finset.eq_of_subset_of_card_le ae ?_
  rw[Finset.card_image_of_injOn an,af x₀ o,af x u]
 have aH:∀ w ∈ Sx,∃ z ∈ S₀,w∈ball z ε:=by
  intro w hw;rw[← aa] at hw;rcases Finset.mem_image.mp hw with⟨z,r,rfl⟩;exact⟨z,r,(j z r).2⟩
 have aw:∀ z ∈ S₀,∀ p ∈ Sx,∀ q ∈ Sx,
  p∈ball z ε → q∈ball z ε → p=q:=by
  have aI:∀ z ∈ S₀,∀ w ∈ Sx,w∈ball z ε → w=f z:=by
   intro z r w hw aN;rw[← aa] at hw;rcases Finset.mem_image.mp hw with⟨z',aJ,rfl⟩
   suffices z'=z by rw[this]
   by_contra av;have h1:dist (f z') z'<ε:=(j z' aJ).2;have h2:dist (f z') z<ε:=aN
   have h3:dist z' z≤dist (f z') z'+dist (f z') z:=by
    rw[dist_comm (f z') z'];exact dist_triangle z' (f z') z
   have h4:=ag z' aJ z r av;linarith
  intro z r p ax q ay az aA;rw[aI z r p ax az,aI z r q ay aA]
 exact⟨au,aH,aw⟩
private lemma z09 {P:Ply ℝ}(e:P≠0) (r:ℝ) : (r:ℂ)∈(z021 P).roots.toFinset↔r∈P.roots.toFinset:=by
 have d:z021 P≠0:=Polynomial.map_ne_zero e
 rw[mTF,mTF,pMR d,pMR e,Polynomial.IsRoot,Polynomial.IsRoot,z010,Complex.ofReal_eq_zero]
private lemma z0e {P:Ply ℝ}(j:P≠0){w:ℂ} (i:w∈(z021 P).roots.toFinset) :
 starRingEnd ℂ w∈(z021 P).roots.toFinset:=by
 have d:z021 P≠0:=Polynomial.map_ne_zero j;rw[mTF,pMR d,Polynomial.IsRoot] at i ⊢
 have e:(z021 P).eval (starRingEnd ℂ w)=starRingEnd ℂ ((z021 P).eval w):=by
  simp only[z021,Polynomial.eval_map,Polynomial.eval₂_eq_sum_range,
   z014,map_sum,map_mul,map_pow,Complex.conj_ofReal]
 rw[e,i,map_zero]
private lemma z011 {N:ℕ}{C:Set (Fin N→ℝ)} {Q:(Fin N→ℝ)→Ply ℝ}{d m:ℕ}
 (av:∀ k,ContinuousOn (fun x=>(Q x).coeff k) C)
 (ab:∀ x∈C,Q x≠0)
 (aD:∀ x∈C,(Q x).natDegree=d)
 (aw:∀ x∈C,(z021 (Q x)).roots.toFinset.card=m)
 {x₀:Fin N→ℝ}(e:x₀∈C){ε : ℝ}(hε : 0<ε)
 (aq:∀ z₁∈(z021 (Q x₀)).roots.toFinset,∀ z₂∈(z021 (Q x₀)).roots.toFinset,z₁≠z₂→2*ε < dist z₁ z₂)
 (aR:∀ z∈(z021 (Q x₀)).roots.toFinset,z.im≠0→ε < |z.im|) :
 ∀ᶠ x in nhds x₀,x∈C →(Q x).roots.toFinset.card=(Q x₀).roots.toFinset.card ∧
  ∀(s:ℕ) (p:(Q x₀).roots.toFinset.card=s) (hx:(Q x).roots.toFinset.card=s)
   (k:Fin s),
   |(Q x).roots.toFinset.orderEmbOfFin hx k -
    (Q x₀).roots.toFinset.orderEmbOfFin p k| < ε:=by
 refine(z08 av ab aD aw e hε aq).mono (fun x hx ag=>?_)
 rcases hx ag with⟨aT,aE,ah⟩
 set R₀:=(Q x₀).roots.toFinset
 set Rx:=(Q x).roots.toFinset
 set S₀:=(z021 (Q x₀)).roots.toFinset
 set Sx:=(z021 (Q x)).roots.toFinset
 have ai:∀ r∈R₀,∃ u∈Rx,|u - r| < ε:=by
  intro r hr;have aF:(r:ℂ) ∈ S₀:=(z09 (ab x₀ e) r).mpr hr;rcases aT (r:ℂ) aF with⟨w,aG,am⟩
  have aH:starRingEnd ℂ w ∈ Sx:=z0e (ab x ag) aG
  have aI:starRingEnd ℂ w∈ball (r:ℂ) ε:=by
   rw[mem_ball,dEN] at am ⊢
   have h1:starRingEnd ℂ w - (r:ℂ)=starRingEnd ℂ (w - (r:ℂ)):=by
    simp[map_sub,Complex.conj_ofReal]
   rwa[h1,Complex.norm_conj]
  have ax:starRingEnd ℂ w=w:=ah (r:ℂ) aF _ aH w aG aI am
  have aJ:w.im=0:=Complex.conj_eq_iff_im.mp ax;have ar:(w.re:ℂ)=w:=Complex.ext rfl aJ.symm
  have aU:w.re∈Rx:=by
   refine(z09 (ab x ag) w.re).mp ?_
   rwa[ar]
  have ay : |w.re - r| < ε:=by
   rw[mem_ball,← ar,dEN,← Complex.ofReal_sub,Complex.norm_real,rNA] at am;exact am
  exact⟨w.re,aU,ay⟩
 classical
 let g:ℝ → ℝ:=fun r => if hr:r∈R₀ then (ai r hr).choose else 0
 have hg:∀ r∈R₀,g r∈Rx∧|g r - r| < ε:=by
  intro r hr;simp only[g,dif_pos hr];exact(ai r hr).choose_spec
 have ac:StrictMonoOn g R₀:=by
  intro r₁ aj q ak aA;have an:(r₁:ℂ) ∈ S₀:=(z09 (ab x₀ e) r₁).mpr aj
  have ao:(q:ℂ) ∈ S₀:=(z09 (ab x₀ e) q).mpr ak
  have aB:(r₁:ℂ)≠(q:ℂ):=fun h=>aA.ne (Complex.ofReal_inj.mp h)
  have hd:2*ε < q - r₁:=by
   have h:=aq (r₁:ℂ) an (q:ℂ) ao aB
   rw[dEN,← Complex.ofReal_sub,Complex.norm_real,rNA,abs_of_neg (sub_neg.mpr aA),neg_sub] at h
   exact h
  have h1:=abs_lt.mp (hg r₁ aj).2;have h2:=abs_lt.mp (hg q ak).2;linarith
 have ap:R₀.image g=Rx:=by
  ext u;simp only[fMI];constructor
  · rintro⟨r,hr,rfl⟩;exact(hg r hr).1
  · intro hu
    have aK:(u:ℂ) ∈ Sx:=(z09 (ab x ag) u).mpr hu;rcases aE (u:ℂ) aK with⟨z,aL,aM⟩
    have aN:z.im=0:=by
     by_contra aB;have aA:=aR z aL aB
     have a0 : |z.im|≤dist (u:ℂ) z:=by
      rw[dEN];have h1:=Complex.abs_im_le_norm ((u:ℂ) - z)
      simpa using h1
     have aY:dist (u:ℂ) z<ε:=aM;linarith
    have au:(z.re:ℂ)=z:=Complex.ext rfl aN.symm
    have hr:z.re∈R₀ :=
     (z09 (ab x₀ e) z.re).mp (by rwa[au])
    refine⟨z.re,hr,?_⟩
    have aO:(g z.re:ℂ) ∈ Sx :=
     (z09 (ab x ag) (g z.re)).mpr (hg z.re hr).1
    have aP:(g z.re:ℂ)∈ball z ε:=by
     rw[mem_ball,← au,dEN,← Complex.ofReal_sub,Complex.norm_real,rNA];exact(hg z.re hr).2
    exact Complex.ofReal_inj.mp (ah z aL _ aO _ aK aP aM)
 have ad:Rx.card=R₀.card:=by
  rw[← ap,Finset.card_image_of_injOn ac.injOn]
 refine⟨ad,fun s p aC k=>?_⟩
 let aa:=R₀.orderEmbOfFin p
 have ae:StrictMono (fun i:Fin s=>g (aa i)):=fun i j aV =>
  ac (Finset.orderEmbOfFin_mem R₀ p i) (Finset.orderEmbOfFin_mem R₀ p j)
   (aa.strictMono aV)
 let f':Fin s ↪o ℝ:=OrderEmbedding.ofStrictMono (fun i=>g (aa i)) ae
 have al:∀ i,f' i∈Rx:=fun i=>(hg (aa i) (Finset.orderEmbOfFin_mem R₀ p i)).1
 have aW:f'=Rx.orderEmbOfFin aC:=Finset.orderEmbOfFin_unique' aC al
 have aX:Rx.orderEmbOfFin aC k=g (aa k):=(dCF aW k).symm;rw[aX]
 exact(hg (aa k) (Finset.orderEmbOfFin_mem R₀ p k)).2
private lemma z020 {N:ℕ}(F:Finset (mP (Fin (N+1)) ℝ)) (C:Set (Fin N→ℝ)) (hC:IsConnected C)
 (am:∀ p∈F,∀ q∈z01e (MvPolynomial.finSuccEquiv ℝ N p),∀ x∈C,∀ y∈C,z026 (mEv x q)=z026 (mEv y q))
 (aN:∀ S∈F.powerset,
  let P:=∏ p ∈ S,MvPolynomial.finSuccEquiv ℝ N p
  ∀ q∈z024 (P.derivative.natDegree+1) P P.derivative,
   ∀ x∈C,∀ y∈C,z026 (mEv x q)=z026 (mEv y q)) :
 ∃ L:Finset (Set (Fin (N+1)→ℝ)),
  (∀ z:Fin (N+1)→ℝ,Fin.tail z∈C→∃ D ∈ L,z∈D) ∧
  (∀ D ∈ L,IsConnected D) ∧
  (∀ D ∈ L,∀ p∈F,∀ u∈D,∀ v∈D,
   z026 (mEv u p)=z026 (mEv v p)):=by
 classical
 rcases hC.nonempty with⟨i,aj⟩
 let fp:mP (Fin (N+1)) ℝ → Ply (MvR N) :=
  fun p=>MvPolynomial.finSuccEquiv ℝ N p
 let S:Finset (mP (Fin (N+1)) ℝ) :=
  F.filter (fun p=>z022 i (fp p)≠0)
 have av:∀ p∈F,∀ x∈C,z022 x (fp p)≠0↔p ∈ S:=by
  intro p hp x hx;simp only[S,fMF,hp,true_and]
  exact not_congr (z07 (fun q hq=>am p hp q hq x hx i aj))
 have aP:∀ p∈F,∀ x∈C,(z022 x (fp p)).natDegree =
  (z022 i (fp p)).natDegree :=
  fun p hp x hx=>z05
   (fun q hq=>am p hp q hq x hx i aj)
 let P:Ply (MvR N):=∏ p ∈ S,fp p;let Q:(Fin N→ℝ)→Ply ℝ:=fun x=>z022 x P
 have ao:∀ x,Q x = ∏ p ∈ S,z022 x (fp p):=by
  intro x;simp only[Q,P,z022,Polynomial.map_prod]
 have af:∀ x∈C,Q x≠0:=by
  intro x hx;rw[ao]
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => (av p (Finset.mem_filter.mp hp).1 x hx).mpr hp)
 set d:=(Q i).natDegree
 have ap:∀ x∈C,(Q x).natDegree=d:=by
  intro x hx;simp only[d,ao]
  have h1:=Polynomial.natDegree_prod S (fun p=>z022 x (fp p))
   (fun p hp=>(av p (Finset.mem_filter.mp hp).1 x hx).mpr hp)
  have h2:=Polynomial.natDegree_prod S (fun p=>z022 i (fp p))
   (fun p hp=>(Finset.mem_filter.mp hp).2)
  rw[h1,h2];exact fSCg rfl (fun p hp=>aP p (Finset.mem_filter.mp hp).1 x hx)
 have aq:∀ k,ContinuousOn (fun x=>(Q x).coeff k) C:=by
  intro k
  simpa only[Q,z022,Polynomial.coeff_map] using (z01a (P.coeff k)).continuousOn
 have a7:∀ x∈C,(EuclideanDomain.gcd (Q x) (Q x).derivative).natDegree =
  (EuclideanDomain.gcd (Q i) (Q i).derivative).natDegree:=by
  intro x hx;have bg:S∈F.powerset:=Finset.mem_powerset.mpr (Finset.filter_subset _ F)
  have bf:∀ y,(Q y).derivative=z022 y P.derivative:=fun y=>by
   simp only[Q,z022,Polynomial.derivative_map]
  rw[bf x,bf i]
  exact z02 (P.derivative.natDegree+1) P P.derivative x i
   (Nat.lt_succ_self _) (fun q hq=>aN S bg q hq x hx i aj)
 set m:=(z021 (Q i)).roots.toFinset.card
 have ar:∀ x∈C,(z021 (Q x)).roots.toFinset.card=m:=by
  intro x hx;simp only[m]
  rw[z0b (Q x) (af x hx),z0b (Q i) (af i aj),ap x hx,a7 x hx]
 set s:=(Q i).roots.toFinset.card
 have ag:∀ x∈C,(Q x).roots.toFinset.card=s:=by
  intro x hx
  refine z0c (g:=fun y=>(Q y).roots.toFinset.card)
   hC.isPreconnected ?_ aj hx
  intro x₀ o;obtain⟨ε,hε,hsep,him⟩:=z01c (z021 (Q x₀)).roots.toFinset
  exact(z011 aq af ap ar o hε hsep him).mono
   (fun y hy bI=>(hy bI).1)
 let rk:Fin s→(Fin N→ℝ)→ℝ:=fun k x =>
  if h:(Q x).roots.toFinset.card=s then (Q x).roots.toFinset.orderEmbOfFin h k else 0
 have ab:∀ x (hx:x∈C) (k:Fin s),
  rk k x=(Q x).roots.toFinset.orderEmbOfFin (ag x hx) k:=by
  intro x hx k;simp only[rk,dif_pos (ag x hx)]
 have ai:∀ x∈C,StrictMono (fun k:Fin s=>rk k x):=by
  intro x hx br bs az;dsimp only;rw[ab x hx br,ab x hx bs]
  exact((Q x).roots.toFinset.orderEmbOfFin (ag x hx)).strictMono az
 have aU:∀ x∈C,∀ t:ℝ,(Q x).eval t=0↔∃ k:Fin s,t=rk k x:=by
  intro x hx t
  have aW:(Q x).eval t=0↔t∈(Q x).roots.toFinset:=by
   rw[mTF,pMR (af x hx),Polynomial.IsRoot]
  rw[aW];constructor
  · intro ht
    have a8:t∈range ((Q x).roots.toFinset.orderEmbOfFin (ag x hx)):=by
     rw[Finset.range_orderEmbOfFin];exact ht
    rcases a8 with⟨k,hk⟩;exact⟨k,by rw[ab x hx k,hk]⟩
  · rintro⟨k,rfl⟩
    rw[ab x hx k];exact Finset.orderEmbOfFin_mem _ (ag x hx) k
 have ae:∀ k:Fin s,ContinuousOn (rk k) C:=by
  intro k x₀ o;rw[ContinuousWithinAt,tNh];intro η hη
  obtain⟨ε,hε,hsep,him⟩:=z01c (z021 (Q x₀)).roots.toFinset;let ε':=min ε (η / 2)
  have hε':0<ε' := lt_min hε (hPs hη)
  have bh:∀ aQ∈(z021 (Q x₀)).roots.toFinset,
   ∀ aR∈(z021 (Q x₀)).roots.toFinset,aQ≠aR→2*ε'<dist aQ aR :=
   fun aQ bi aR bj aX => lLL (by linarith [min_le_left ε (η / 2)])
    (hsep aQ bi aR bj aX)
  have bu:∀ z∈(z021 (Q x₀)).roots.toFinset,z.im≠0→ε' < |z.im| :=
   fun z hz aX => lLL (min_le_left ε (η / 2)) (him z hz aX)
  have bJ:=z011 aq af ap ar o hε' bh bu;rw[eventually_nhdsWithin_iff]
  refine bJ.mono (fun x hx au=>?_)
  rw[Real.dist_eq,ab x au k,ab x₀ o k];have az:=(hx au).2 s (ag x₀ o) (ag x au) k
  exact lt_trans az (lLL (min_le_right ε (η / 2)) (by linarith))
 have ak:∀(p:mP (Fin (N+1)) ℝ) (z:Fin (N+1)→ℝ),
  mEv z p=(z022 (Fin.tail z) (fp p)).eval (z 0):=by
  intro p z;have hz:Fin.cons (z 0) (Fin.tail z)=z:=Fin.cons_self_tail z
  conv_lhs=>rw[← hz]
  exact MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail z) (z 0) p
 have ah:∀ D:Set (Fin (N+1)→ℝ),IsConnected D →
  (∀ z∈D,Fin.tail z∈C∧∀ k:Fin s,z 0≠rk k (Fin.tail z)) →
  ∀ p∈F,∀ u∈D,∀ v∈D,
   z026 (mEv u p)=z026 (mEv v p):=by
  intro D hD aI p hp u hu v hv
  by_cases aO:p ∈ S
  · refine z06 hD.isPreconnected
     (z01a p).continuousOn ?_ hu hv
    intro z hz aZ;rcases aI z hz with⟨ad,aX⟩;rw[ak] at aZ
    have aS:z022 (Fin.tail z) (fp p) ∣ Q (Fin.tail z):=by
     rw[ao];exact Finset.dvd_prod_of_mem _ aO
    have bK:(Q (Fin.tail z)).eval (z 0)=0 :=
     Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero aS aZ
    rcases (aU (Fin.tail z) ad (z 0)).mp bK with⟨k,hk⟩;exact aX k hk
  · have bw:z022 (Fin.tail u) (fp p)=0:=by
     by_contra h;exact aO ((av p hp (Fin.tail u) (aI u hu).1).mp h)
    have bL:z022 (Fin.tail v) (fp p)=0:=by
     by_contra h;exact aO ((av p hp (Fin.tail v) (aI v hv).1).mp h)
    rw[ak p u,bw,Polynomial.eval_zero,ak p v,bL,Polynomial.eval_zero]
 have aJ:∀(k:Fin s) (p:mP (Fin (N+1)) ℝ),p∈F →
  ∀ x∈C,∀ y∈C,
   z026 (mEv (Fin.cons (rk k x) x) p) =
    z026 (mEv (Fin.cons (rk k y) y) p):=by
  intro k p hp
  by_cases aO:p ∈ S
  · let g:(Fin N→ℝ)→ℝ:=fun x=>mEv (Fin.cons (rk k x) x) p
    have a0:ContinuousOn g C :=
     (z01a p).comp_continuousOn
      (z018.comp_continuousOn ((ae k).prodMk continuousOn_id))
    refine z012 hC.isPreconnected a0 ?_
    intro x₀ o a9
    have aM:∀ x,g x=(z022 x (fp p)).eval (rk k x) :=
     fun x=>MvPolynomial.eval_eq_eval_mv_eval' x (rk k x) p
    have a1:(z022 x₀ (fp p)).eval (rk k x₀)=0:=(aM x₀).symm.trans a9
    obtain⟨ε,hε,hsep,him⟩:=z01c (z021 (Q x₀)).roots.toFinset
    set z₀:ℂ:=(rk k x₀:ℂ)
    have aS:∀ x,z022 x (fp p) ∣ Q x:=fun x=>by
     rw[ao];exact Finset.dvd_prod_of_mem _ aO
    have ba:(z021 (z022 x₀ (fp p))).eval z₀=0:=by
     simp only[z₀,z010,a1,Complex.ofReal_zero]
    have aT:z₀∈(z021 (Q x₀)).roots.toFinset:=by
     refine(z09 (af x₀ o) (rk k x₀)).mpr ?_
     rw[ab x₀ o k];exact Finset.orderEmbOfFin_mem _ (ag x₀ o) k
    have bl:∀ w∈Metric.sphere z₀ ε,
     (z021 (z022 x₀ (fp p))).eval w≠0:=by
     intro w hw a2
     have a3:(z021 (Q x₀)).eval w=0 :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
       (Polynomial.map_dvd (algebraMap ℝ ℂ) (aS x₀)) a2
     have bM:w∈(z021 (Q x₀)).roots.toFinset :=
      Multiset.mem_toFinset.mpr
       ((pMR (Polynomial.map_ne_zero (af x₀ o))).mpr a3)
     have bN:dist w z₀=ε:=hw
     by_cases hwz:w=z₀
     · subst hwz;simp at bN;linarith
     · have b1:=hsep w bM z₀ aT hwz;linarith
    set dp:=(z022 i (fp p)).natDegree
    have bx:∀ x∈C,(z021 (z022 x (fp p))).natDegree≤dp:=by
     intro x hx;rw[z021,Polynomial.natDegree_map (algebraMap ℝ ℂ),aP p hp x hx]
    obtain⟨δ,hδ,hball⟩:=z03 (z021 (z022 x₀ (fp p)))
     dp (bx x₀ o) ba hε bl
    have bm:∀ᶠ x in nhds x₀,∀ j∈fRg (dp+1),x∈C →
     |(z022 x (fp p)).coeff j - (z022 x₀ (fp p)).coeff j| < δ:=by
     refine(Filter.eventually_all_finset (fRg (dp+1))).mpr (fun j _ => ?_)
     have hc:Continuous (fun x=>(z022 x (fp p)).coeff j):=by
      simpa only[z022,Polynomial.coeff_map] using z01a ((fp p).coeff j)
     exact(hc.continuousAt.eventually (bMN _ hδ)).mono
      (fun x hx _ => by simpa[Real.dist_eq] using hx)
    have bO:=z08 aq af ap ar o hε hsep;have bP:=z011 aq af ap ar o hε hsep him
    refine(bm.and (bO.and bP)).mono (fun x ⟨bQ,bR,bS⟩ au=>?_)
    obtain⟨w,bT,a2⟩:=hball (z021 (z022 x (fp p))) (bx x au) (fun j hj=>by
     have bU:=bQ j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) au
     simpa only[z021,Polynomial.coeff_map,z014,
      ← Complex.ofReal_sub,Complex.norm_real,rNA] using bU)
    have a3:(z021 (Q x)).eval w=0 :=
     Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      (Polynomial.map_dvd (algebraMap ℝ ℂ) (aS x)) a2
    have bz:w∈(z021 (Q x)).roots.toFinset :=
     Multiset.mem_toFinset.mpr
      ((pMR (Polynomial.map_ne_zero (af x au))).mpr a3)
    have bn:(rk k x:ℂ)∈(z021 (Q x)).roots.toFinset:=by
     refine(z09 (af x au) (rk k x)).mpr ?_
     rw[ab x au k];exact Finset.orderEmbOfFin_mem _ (ag x au) k
    have bA:(rk k x:ℂ)∈ball z₀ ε:=by
     rw[mem_ball,dEN,← Complex.ofReal_sub,Complex.norm_real,rNA,ab x au k,ab x₀ o k]
     exact(bS au).2 s (ag x₀ o) (ag x au) k
    have bB:w=(rk k x:ℂ) :=
     (bR au).2.2 z₀ aT w bz (rk k x:ℂ) bn bT bA
    rw[bB,z010,Complex.ofReal_eq_zero] at a2;change g x=0;rw[aM,a2]
  · intro x hx y hy
    have bV:z022 x (fp p)=0:=by
     by_contra h;exact aO ((av p hp x hx).mp h)
    have bW:z022 y (fp p)=0:=by
     by_contra h;exact aO ((av p hp y hy).mp h)
    have h1:mEv (Fin.cons (rk k x) x) p =
     (z022 x (fp p)).eval (rk k x):=MvPolynomial.eval_eq_eval_mv_eval' x (rk k x) p
    have h2:mEv (Fin.cons (rk k y) y) p =
     (z022 y (fp p)).eval (rk k y):=MvPolynomial.eval_eq_eval_mv_eval' y (rk k y) p
    rw[h1,bV,Polynomial.eval_zero,h2,bW,Polynomial.eval_zero]
 cases hs_case:s with
 | zero =>
  let D0:Set (Fin (N+1)→ℝ):={z | Fin.tail z∈C}
  have bb:D0=(fun p:ℝ × (Fin N→ℝ)=>Fin.cons p.1 p.2) '' (univ×ˢC):=by
   ext z
   simp only[D0,Set.mem_ofPred,mem_image,mem_prod,Set.mem_univ,true_and,Prod.exists];constructor
   · intro hz;exact⟨z 0,Fin.tail z,hz,Fin.cons_self_tail z⟩
   · rintro⟨t,x,hx,rfl⟩;simpa using hx
  have aE:IsConnected D0:=by
   rw[bb];exact(isConnected_univ.prod hC).image _ z018.continuousOn
  refine⟨{D0},?_,?_,?_⟩
  · intro z hz;exact⟨D0,Finset.mem_singleton_self D0,hz⟩
  · intro D hD;rw[Finset.mem_singleton.mp hD];exact aE
  · intro D hD
    rw[Finset.mem_singleton.mp hD];refine ah D0 aE (fun z hz=>⟨hz,fun k=>?_⟩)
    exact Fin.elim0 (hs_case▸k)
 | succ r =>
  let e:Fin (r+1)→Fin s:=fun k=>Fin.cast hs_case.symm k
  let aw:Set (Fin (N+1)→ℝ) :=
   {z | Fin.tail z∈C∧z 0<rk (e 0) (Fin.tail z)}
  let ax:Set (Fin (N+1)→ℝ) :=
   {z | Fin.tail z∈C∧rk (e (Fin.last r)) (Fin.tail z)<z 0}
  let aF:Fin r → Set (Fin (N+1)→ℝ):=fun k =>
   {z | Fin.tail z∈C∧rk (e k.castSucc) (Fin.tail z)<z 0 ∧ z 0<rk (e k.succ) (Fin.tail z)}
  let aA:Fin (r+1) → Set (Fin (N+1)→ℝ):=fun k =>
   {z | Fin.tail z∈C∧z 0=rk (e k) (Fin.tail z)}
  have aB:IsConnected aw:=by
   have aK:aw=(fun p:ℝ × (Fin N→ℝ) =>
    Fin.cons (rk (e 0) p.2 - p.1) p.2) '' (Set.Ioi (0:ℝ)×ˢC):=by
    ext z
    simp only[aw,Set.mem_ofPred,mem_image,mem_prod,Set.mem_Ioi,Prod.exists];constructor
    · rintro⟨ad,az⟩
      refine⟨rk (e 0) (Fin.tail z) - z 0,Fin.tail z,⟨by linarith,ad⟩,?_⟩
      have bC:rk (e 0) (Fin.tail z) - (rk (e 0) (Fin.tail z) - z 0)=z 0:=by
       ring
      rw[bC,Fin.cons_self_tail]
    · rintro⟨u,x,⟨hu,hx⟩,rfl⟩
      simp only[Fin.tail_cons,Fin.cons_zero];exact⟨hx,by linarith⟩
   rw[aK];refine(isConnected_Ioi.prod hC).image _ ?_
   exact z018.comp_continuousOn
    ((((ae (e 0)).comp continuousOn_snd (fun p hp=>hp.2)).sub
     continuousOn_fst).prodMk continuousOn_snd)
  have aC:IsConnected ax:=by
   have aK:ax=(fun p:ℝ × (Fin N→ℝ) =>
    Fin.cons (rk (e (Fin.last r)) p.2+p.1) p.2) '' (Set.Ioi (0:ℝ)×ˢC):=by
    ext z
    simp only[ax,Set.mem_ofPred,mem_image,mem_prod,Set.mem_Ioi,Prod.exists];constructor
    · rintro⟨ad,az⟩
      refine⟨z 0 - rk (e (Fin.last r)) (Fin.tail z),Fin.tail z,⟨by linarith,ad⟩,?_⟩
      have bD:rk (e (Fin.last r)) (Fin.tail z) +
       (z 0 - rk (e (Fin.last r)) (Fin.tail z))=z 0:=by ring
      rw[bD,Fin.cons_self_tail]
    · rintro⟨u,x,⟨hu,hx⟩,rfl⟩
      simp only[Fin.tail_cons,Fin.cons_zero];exact⟨hx,by linarith⟩
   rw[aK];refine(isConnected_Ioi.prod hC).image _ ?_
   exact z018.comp_continuousOn
    ((((ae (e (Fin.last r))).comp continuousOn_snd (fun p hp=>hp.2)).add
     continuousOn_fst).prodMk continuousOn_snd)
  have ay:∀ k:Fin r,IsConnected (aF k):=by
   intro k
   have aK:aF k=(fun p:ℝ × (Fin N→ℝ) =>
    Fin.cons ((1 - p.1)*rk (e k.castSucc) p.2+p.1*rk (e k.succ) p.2) p.2) ''
    (Ioo (0:ℝ) 1×ˢC):=by
    ext z
    simp only[aF,Set.mem_ofPred,mem_image,mem_prod,mem_Ioo,Prod.exists];constructor
    · rintro⟨ad,h1,h2⟩
      set a:=rk (e k.castSucc) (Fin.tail z)
      set b:=rk (e k.succ) (Fin.tail z)
      have bo:0<b - a:=by linarith
      refine⟨(z 0 - a)/(b - a),Fin.tail z,
       ⟨⟨div_pos (by linarith) bo,(div_lt_one bo).mpr (by linarith)⟩,ad⟩,?_⟩
      have bE:(1 - (z 0 - a)/(b - a))*a+((z 0 - a)/(b - a))*b=z 0:=by
       field_simp [bo.ne'];ring
      rw[bE,Fin.cons_self_tail]
    · rintro⟨u,x,⟨⟨bw,b3⟩,hx⟩,rfl⟩
      simp only[Fin.tail_cons,Fin.cons_zero]
      have az:rk (e k.castSucc) x<rk (e k.succ) x :=
       ai x hx (by simp[e])
      exact⟨hx,by nlinarith,by nlinarith⟩
   rw[aK];refine((isConnected_Ioo (by norm_num:(0:ℝ)<1)).prod hC).image _ ?_
   have bX:ContinuousOn (fun p:ℝ × (Fin N→ℝ)=>rk (e k.castSucc) p.2)
    (Ioo 0 1×ˢC):=(ae _).comp continuousOn_snd (fun p hp=>hp.2)
   have bY:ContinuousOn (fun p:ℝ × (Fin N→ℝ)=>rk (e k.succ) p.2)
    (Ioo 0 1×ˢC):=(ae _).comp continuousOn_snd (fun p hp=>hp.2)
   exact z018.comp_continuousOn
    ((((continuousOn_const.sub continuousOn_fst).mul bX).add
     (continuousOn_fst.mul bY)).prodMk continuousOn_snd)
  have aD:∀ k:Fin (r+1),
   aA k=(fun x:Fin N→ℝ=>Fin.cons (rk (e k) x) x) '' C:=by
   intro k;ext z;simp only[aA,Set.mem_ofPred,mem_image];constructor
   · rintro⟨ad,aK⟩
     exact⟨Fin.tail z,ad,by rw[← aK,Fin.cons_self_tail]⟩
   · rintro⟨x,hx,rfl⟩
     exact⟨by simpa using hx,by simp⟩
  have aL:∀ k:Fin (r+1),IsConnected (aA k):=by
   intro k;rw[aD k]
   exact hC.image _ (z018.comp_continuousOn ((ae (e k)).prodMk continuousOn_id))
  let L:Finset (Set (Fin (N+1)→ℝ)) :=
   {aw,ax}∪Finset.univ.image aF∪Finset.univ.image aA
  refine⟨L,?_,?_,?_⟩
  · intro z ad
    by_cases h1:z 0<rk (e 0) (Fin.tail z)
    · exact⟨aw,by simp[L],ad,h1⟩
    · by_cases h2:rk (e (Fin.last r)) (Fin.tail z)<z 0
      · exact⟨ax,by simp[L],ad,h2⟩
      · by_cases h3:∃ k:Fin (r+1),z 0=rk (e k) (Fin.tail z)
        · rcases h3 with⟨k,hk⟩
          exact⟨aA k,by simp[L],ad,hk⟩
        · push Not at h1 h2 h3
          let A:Finset (Fin (r+1)) :=
           Finset.univ.filter (fun k=>rk (e k) (Fin.tail z)<z 0)
          have bF:(0:Fin (r+1))∈A :=
           Finset.mem_filter.mpr ⟨fMUv _,lt_of_le_of_ne h1 (h3 0).symm⟩
          let aG:=A.max' ⟨0,bF⟩
          have aH:rk (e aG) (Fin.tail z)<z 0 :=
           (Finset.mem_filter.mp (Finset.max'_mem A ⟨0,bF⟩)).2
          have aV:aG≠Fin.last r:=by
           intro aK;rw[aK] at aH;linarith
          let k:Fin r:=⟨aG.1,lt_of_le_of_ne (Nat.lt_succ_iff.mp aG.2)
           (fun h=>aV (Fin.ext h))⟩
          have bG:k.castSucc=aG:=Fin.ext rfl
          have a4:k.succ∉A:=by
           intro aW;have a5:=Finset.le_max' A k.succ aW;have az:aG<k.succ:=bG▸Fin.castSucc_lt_succ
           exact not_lt_of_ge a5 az
          have bc:z 0≤rk (e k.succ) (Fin.tail z):=by
           have h:=mt (fun az=>Finset.mem_filter.mpr ⟨fMUv _,az⟩) a4;linarith
          exact⟨aF k,by simp[L],ad,bG.symm▸aH,
           lt_of_le_of_ne bc (h3 k.succ)⟩
  · intro D hD
    simp only[L,Finset.mem_union,fMIn,Finset.mem_singleton,fMI,fMUv,true_and] at hD
    rcases hD with ((rfl | rfl) | ⟨k,rfl⟩) | ⟨k,rfl⟩
    · exact aB
    · exact aC
    · exact ay k
    · exact aL k
  · intro D hD
    simp only[L,Finset.mem_union,fMIn,Finset.mem_singleton,fMI,fMUv,true_and] at hD
    rcases hD with ((rfl | rfl) | ⟨k,rfl⟩) | ⟨k,rfl⟩
    · refine ah aw aB (fun z ⟨ad,az⟩=>⟨ad,fun j hj=>?_⟩)
      have a5:rk (e 0) (Fin.tail z)≤rk j (Fin.tail z) :=
       (ai (Fin.tail z) ad).monotone (by simp[e,Fin.le_iff_val_le_val])
      linarith
    · refine ah ax aC (fun z ⟨ad,az⟩=>⟨ad,fun j hj=>?_⟩)
      have a5:rk j (Fin.tail z)≤rk (e (Fin.last r)) (Fin.tail z) :=
       (ai (Fin.tail z) ad).monotone
        (by simp[e,Fin.le_iff_val_le_val];omega)
      linarith
    · refine ah (aF k) (ay k)
       (fun z ⟨ad,h1,h2⟩=>⟨ad,fun j hj=>?_⟩)
      by_cases hjk:j.1≤k.1
      · have a5:rk j (Fin.tail z)≤rk (e k.castSucc) (Fin.tail z) :=
         (ai (Fin.tail z) ad).monotone (Fin.le_iff_val_le_val.mpr hjk)
        linarith
      · have a5:rk (e k.succ) (Fin.tail z)≤rk j (Fin.tail z):=by
         have b4:(e k.succ).1=k.1+1:=rfl
         exact(ai (Fin.tail z) ad).monotone
          (Fin.le_iff_val_le_val.mpr (by omega))
        linarith
    · intro p hp u hu v hv
      rw[aD k] at hu hv;rcases hu with⟨x,hx,rfl⟩;rcases hv with⟨y,hy,rfl⟩
      exact aJ (e k) p hp x hx y hy
private lemma z04 : ∀(N:ℕ) (F:Finset (mP (Fin N) ℝ)),∃ cells:Finset (Set (Fin N→ℝ)),
   (∀ x:Fin N→ℝ,∃ C∈cells,x∈C) ∧
   (∀ C∈cells,IsConnected C) ∧
   (∀ C∈cells,∀ p∈F,∀ x∈C,∀ y∈C,z026 (mEv x p)=z026 (mEv y p))
 | 0,_ => by
  refine⟨{univ},fun x=>⟨univ,Finset.mem_singleton_self _,trivial⟩,?_,?_⟩
  · intro C i
    rw[Finset.mem_singleton.mp i];exact isConnected_univ
  · intro _ _ p _ x _ y _
    rw[Subsingleton.elim x y]
 | N+1,F=>by
  classical
  let j:Finset (MvR N) :=
   F.biUnion (fun p=>z01e (MvPolynomial.finSuccEquiv ℝ N p))
  let k:Finset (MvR N) :=
   F.powerset.biUnion (fun S =>
    let P:=∏ p ∈ S,MvPolynomial.finSuccEquiv ℝ N p
    z024 (P.derivative.natDegree+1) P P.derivative)
  obtain⟨base,ab,aa,o⟩:=z04 N (j∪k)
  have e:∀ C∈base,∃ L:Finset (Set (Fin (N+1)→ℝ)),
   (∀ z:Fin (N+1)→ℝ,Fin.tail z∈C→∃ D ∈ L,z∈D) ∧
   (∀ D ∈ L,IsConnected D) ∧
   (∀ D ∈ L,∀ p∈F,∀ u∈D,∀ v∈D,
    z026 (mEv u p)=z026 (mEv v p)):=by
   intro C i;refine z020 F C (aa C i) ?_ ?_
   · intro p hp q hq x hx y hy
     exact o C i q
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,hp,hq⟩)) x hx y hy
   · intro S hS P q hq x hx y hy
     exact o C i q
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S,hS,hq⟩)) x hx y hy
  let d:Set (Fin N→ℝ)→Finset (Set (Fin (N+1)→ℝ)) :=
   fun C => if i:C∈base then (e C i).choose else ∅
  refine⟨base.biUnion d,?_,?_,?_⟩
  · intro z
    obtain⟨C,i,ag⟩:=ab (Fin.tail z);obtain⟨D,hD,ah⟩:=(e C i).choose_spec.1 z ag
    refine⟨D,Finset.mem_biUnion.mpr ⟨C,i,?_⟩,ah⟩
    simpa only[d,dif_pos i] using hD
  · intro D hD
    rcases Finset.mem_biUnion.mp hD with⟨C,i,r⟩;simp only[d,dif_pos i] at r
    exact(e C i).choose_spec.2.1 D r
  · intro D hD
    rcases Finset.mem_biUnion.mp hD with⟨C,i,r⟩;simp only[d,dif_pos i] at r
    exact(e C i).choose_spec.2.2 D r
private lemma fCAD (N:ℕ) (F:Finset (mP (Fin N) ℝ)) : Finite (CCs {x:Fin N→ℝ | ∀ p∈F,mEv x p=0}):=by
 classical
 set Z:Set (Fin N→ℝ):={x | ∀ p∈F,mEv x p=0}
 obtain⟨cells,u,j,k⟩:=z04 N F;let d:=cells.filter (fun C=>(C∩Z).Nonempty)
 let z:d→CCs Z:=fun C =>
  let e:(C.1∩Z).Nonempty:=(Finset.mem_filter.mp C.2).2
  ConnectedComponents.mk ⟨e.choose,e.choose_spec.2⟩
 refine Finite.of_surjective z ?_
 intro cc;obtain⟨⟨x,o⟩,rfl⟩:=ConnectedComponents.surjective_coe cc;obtain⟨C,hC,q⟩:=u x
 have ac:C⊆Z:=by
  intro y hy p hp;have h0:z026 (mEv x p)=0:=(z019 _).mpr (o p hp)
  exact(z019 _).mp ((k C hC p hp y hy x q).trans h0)
 have i:C∈d:=Finset.mem_filter.mpr ⟨hC,⟨x,q,o⟩⟩;refine⟨⟨C,i⟩,?_⟩
 let e:(C∩Z).Nonempty:=(Finset.mem_filter.mp i).2
 set S:Set Z:=((↑):Z→Fin N→ℝ) ⁻¹' C
 have aa:((↑):Z→Fin N→ℝ) '' S=C :=
  Set.image_preimage_eq_of_subset (by simpa using ac)
 have r:IsPreconnected S:=by
  rw[← Topology.IsInducing.subtypeVal.isPreconnected_image,aa];exact(j C hC).isPreconnected
 apply ConnectedComponents.coe_eq_coe.mpr
 have ad:(⟨e.choose,e.choose_spec.2⟩:Z) ∈ S:=e.choose_spec.1;have ae:(⟨x,o⟩:Z) ∈ S:=q
 exact connectedComponent_eq (r.subset_connectedComponent ad ae)
end N1
namespace N2
noncomputable section
universe u
 MI n
private lemma z174:(cT:WithTop ℕ∞)≠0:=by simp
private lemma z124 {E F:Type} [NACG E][NSR E] [NACG F][NSR F] {f:E→F}{x:E}(hf:CA f x) :
 CA (fderiv ℝ f) x :=
 hf.fderiv_right (m:=cT) (by simp)
private lemma z15c {α : Type*}{E F G:Type}{l:Filter α} [NACG E][NSR E] [NACG F][NSR F]
 [NACG G][NSR G]
 {f:α → F→L[ℝ]G}{g:α → E→L[ℝ]F}
 {f₀:F→L[ℝ]G}{g₀:E→L[ℝ]F}
 (hf:Tendsto f l (nhds f₀)) (hg:Tendsto g l (nhds g₀)) :
 Tendsto (fun k=>(f k).comp (g k)) l (nhds (f₀.comp g₀)) :=
 ((ContinuousLinearMap.compL ℝ E F G).isBoundedBilinearMap.continuous.tendsto
  (f₀,g₀)).comp (hf.prodMk_nhds hg)
private lemma z14f {α : Type*}{E F:Type}{l:Filter α} [NACG E][NSR E] [NACG F][NSR F]
 {f:α → E→L[ℝ]F}{x:α → E}{f₀:E→L[ℝ]F}{x₀:E}
 (hf:Tendsto f l (nhds f₀)) (hx:Tendsto x l (nhds x₀)) :
 Tendsto (fun k=>f k (x k)) l (nhds (f₀ x₀)) :=
 ((isBoundedBilinearMap_apply (𝕜:=ℝ) (E:=E) (F:=F)).continuous.tendsto
  (f₀,x₀)).comp (hf.prodMk_nhds hx)
private lemma z12a {E F:Type} [NACG E][NSR E] [NACG F][InnerProductSpace ℝ F] {f g:E→F}{s:Set E}
 (hf:ContDiffOn ℝ cT f s) (hg:ContDiffOn ℝ cT g s) :
 ContDiffOn ℝ cT (fun x => inner ℝ (f x) (g x)) s :=
 (isBoundedBilinearMap_inner (𝕜:=ℝ) (E:=F)).contDiff.comp_contDiffOn (hf.prodMk hg)
private lemma z113 {E F:Type} [NACG E][NSR E] [NACG F][InnerProductSpace ℝ F]
 {f g:E→F}{f' d:E→L[ℝ]F}{x:E}
 (e:HasFDerivAt f f' x) (i:HasFDerivAt g d x) (z:E) :
 ∃ L:E→L[ℝ]ℝ,HasFDerivAt (fun y => inner ℝ (f y) (g y)) L x ∧
  L z = inner ℝ (f' z) (g x) + inner ℝ (f x) (d z):=by
 have j:=((isBoundedBilinearMap_inner (𝕜:=ℝ) (E:=F)).hasFDerivAt
  (f x,g x)).comp x (e.prodMk i)
 exact⟨_,j,add_comm _ _⟩
private lemma z147 {E F:Type}[PseudoMetricSpace E][PseudoMetricSpace F] {a x:E}{b y:F}{r s:ℝ}
 (hx:x∈ball a r) (hy:y∈ball b s) :
 ball a r×ˢball b s∈nhds (x,y) :=
 (Metric.isOpen_ball.prod oBl).mem_nhds ⟨hx,hy⟩
private lemma z139 {E F G:Type} [NACG E][NSR E] [NACG F][NSR F] [NACG G][NSR G]
 {f:E × F→G}{a x:E}{b y:F}{r s:ℝ}
 (hf:ContDiffOn ℝ cT f (ball a r×ˢball b s))
 (hx:x∈ball a r) (hy:y∈ball b s) :
 CA f (x,y) :=
 hf.contDiffAt (z147 hx hy)
private lemma z1f {E F G:Type} [NACG E][NSR E] [NACG F][NSR F] [NACG G][NSR G]
 {f:E→F→G}{a x:E}{b y:F}{r s:ℝ}
 (hf:ContDiffOn ℝ cT (uncurry f) (ball a r×ˢball b s))
 (hx:x∈ball a r) (hy:y∈ball b s) :
 CA (f x) y :=
 (z139 hf hx hy).comp y (contDiffAt_const.prodMk contDiffAt_id)
private lemma z1b {E F G:Type} [NACG E][NSR E] [NACG F][NSR F] [NACG G][NSR G]
 {f:E→F→G}{a x:E}{b y:F}{r s:ℝ}
 (hf:ContDiffOn ℝ cT (uncurry f) (ball a r×ˢball b s))
 (hx:x∈ball a r) (hy:y∈ball b s) :
 CA (fun u=>f u y) x :=
 (z139 hf hx hy).comp x (contDiffAt_id.prodMk contDiffAt_const)
private lemma z17 {E F:Type} [PseudoMetricSpace E][PseudoMetricSpace F]
 {f:E→F}{a:E}{b:F}{r s:ℝ}(hf:ContinuousOn f (ball a r)) :
 IsOpen {u∈ball a r | f u∈ball b s} :=
 hf.isOpen_inter_preimage oBl oBl
private lemma z1e {E:Type}[SeminormedAddCommGroup E] {x:E}{r:ℝ}(h:x∈ball (0:E) r):‖x‖<r:=by
 rwa[mBZ] at h
private lemma z110 {E:Type}[SeminormedAddCommGroup E] {x:E}{r:ℝ}(h:‖x‖<r):x∈ball (0:E) r:=by
 rwa[mBZ]
private lemma z10 {E:Type}[SeminormedAddCommGroup E] {x:E}{r:ℝ}(h:‖x‖≤r):x∈cb (0:E) r:=by
 rwa[mCZ]
private lemma z132 {E F:Type}[PseudoMetricSpace E][PseudoMetricSpace F] {x a:E}{y b:F}{r:ℝ}
 (d:x∈ball a r) (e:y∈ball b r) :
 (x,y)∈ball (a,b) r:=by
 rw[mem_ball,Prod.dist_eq,max_lt_iff];exact⟨d,e⟩
private lemma z15 {E F:Type} [PseudoMetricSpace E][PseudoMetricSpace F]
 {f:E→F}{a:E}{b:F}{ε : ℝ}(hε : 0<ε)
 (e:CAt f a) (d:f a=b) :
 ∃ ρ > 0,ball a ρ⊆f ⁻¹' ball b ε:=by
 refine Metric.mem_nhds_iff.mp (e.preimage_mem_nhds ?_)
 rw[d];exact bMN b hε
private lemma z19 {E:Type}[SeminormedAddCommGroup E] {f:E→E→E}{a:E}{ε : ℝ}(hε : 0<ε)
 (e:CAt (uncurry f) (a,a)) (d:f a a=0) :
 ∃ ρ > 0,∀ x∈ball a ρ,∀ y∈ball a ρ,‖f x y‖<ε:=by
 obtain⟨ρ,hρ,hs⟩:=z15 hε e d
 exact⟨ρ,hρ,fun x i y j => z1e (hs (z132 i j))⟩
private lemma z12c {E:Type}[SeminormedAddCommGroup E]
 {y c:E}{s:ℝ}(d:y∈ball (0:E) s):y+c∈ball c s:=by
 simpa only[mem_ball,dEN,add_sub_cancel_right,sub_zero] using d
private lemma z14b {E:Type}[SeminormedAddCommGroup E]
 {x c:E}{s:ℝ}(d:x∈ball c s):x - c∈ball (0:E) s:=by
 simpa only[mem_ball,dEN,sub_zero] using d
private lemma z141 {E:Type}[SeminormedAddCommGroup E][NSR E]
 {v:E}{s r:ℝ}(d:v∈ball (0:E) r) (e : |s|≤1) :
 s•v∈ball (0:E) r:=by
 rw[mBZ] at d ⊢;rw[nSm,rNA];exact lLL (mul_le_of_le_one_left (nNN v) e) d
private lemma z14a {E:Type} [NACG E][NSR E] {f:E→E→E}{a b:E}{r s:ℝ} (i:ContDiffOn ℝ cT (uncurry f)
  (ball a r×ˢball b s)) :
 ContDiffOn ℝ cT (fun p:E × E=>fderiv ℝ (f p.1) p.2)
  (ball a r×ˢball b s):=by
 have d:IsOpen (ball a r×ˢball b s) :=
  Metric.isOpen_ball.prod oBl
 have e:ContDiffOn ℝ cT
  (fun p:E × E=>(fderiv ℝ (uncurry f) p).comp (cI2 E E)) (ball a r×ˢball b s) :=
  (i.fderiv_of_isOpen d (m:=cT) (by simp)).clm_comp contDiffOn_const
 refine e.congr fun p j=>?_
 have k:HasFDerivAt (uncurry f)
  (fderiv ℝ (uncurry f) (p.1,p.2)) (p.1,p.2) :=
  ((i.differentiableOn z174 (p.1,p.2) j).differentiableAt (d.mem_nhds j)).hasFDerivAt
 exact(k.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv
private lemma fTFI {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M] {g:LM n M} :
 Injective (OMA.S_mo_203402.LorentzIsometry.toFun (g:=g)):=by
 intro φ ψ h
 have d:φ.invFun=ψ.invFun:=by
  funext y
  calc
   φ.invFun y=φ.invFun (ψ.toFun (ψ.invFun y)):=by rw[ψ.right_inv y]
   _ = φ.invFun (φ.toFun (ψ.invFun y)):=by rw[h]
   _ = ψ.invFun y:=φ.left_inv (ψ.invFun y)
 cases φ
 cases ψ
 subst h;subst d
 rfl
private def z183 {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M] {g:LM n M} (φ ψ : LI g) :
 LI g where
 toFun:=φ.toFun∘ψ.toFun
 invFun:=ψ.invFun∘φ.invFun
 left_inv x:=by
  change ψ.invFun (φ.invFun (φ.toFun (ψ.toFun x)))=x;rw[φ.left_inv,ψ.left_inv]
 right_inv x:=by
  change φ.toFun (ψ.toFun (ψ.invFun (φ.invFun x)))=x;rw[ψ.right_inv,φ.right_inv]
 smooth_toFun:=φ.smooth_toFun.comp ψ.smooth_toFun
 smooth_invFun:=ψ.smooth_invFun.comp φ.smooth_invFun
 pullback_eq x v w:=by
  have hφ:=(φ.smooth_toFun (ψ.toFun x)).mdifferentiableAt z174
  have hψ:=(ψ.smooth_toFun x).mdifferentiableAt z174;rw[mfderiv_comp x hφ hψ]
  simp only[ContinuousLinearMap.coe_comp,Function.comp_apply];rw[φ.pullback_eq,ψ.pullback_eq]
private def z180 {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M] (g:LM n M) :
 LI g where
 toFun := id
 invFun := id
 left_inv _ := rfl
 right_inv _ := rfl
 smooth_toFun:=contMDiff_id
 smooth_invFun:=contMDiff_id
 pullback_eq x v w:=by simp[mfderiv_id]
private lemma z177 {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M](g:LM n M) {x y:M}(h:x=y)
 {d:TS n x}{e:TS n y}
 {i:TS n x}{j:TS n y}
 (k:(d:Eu n)=(e:Eu n)) (o:(i:Eu n)=(j:Eu n)) :
 g.toFun x d i=g.toFun y e j:=by
 subst h;rw[k,o]
private def z181 {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M] {g:LM n M} (φ : LI g) :
 LI g where
 toFun:=φ.invFun
 invFun:=φ.toFun
 left_inv:=φ.right_inv
 right_inv:=φ.left_inv
 smooth_toFun:=φ.smooth_invFun
 smooth_invFun:=φ.smooth_toFun
 pullback_eq x v w:=by
  have hφ:=(φ.smooth_toFun (φ.invFun x)).mdifferentiableAt z174
  have hψ:=(φ.smooth_invFun x).mdifferentiableAt z174
  have d:φ.toFun∘φ.invFun = id:=funext φ.right_inv
  have e:(mfd n φ.toFun (φ.invFun x)).comp
   (mfd n φ.invFun x) =
   ContinuousLinearMap.id ℝ (TS n x):=by
   rw[← mfderiv_comp x hφ hψ,d,mfderiv_id]
  have i:=dCF e v;have j:=dCF e w
  simp only[ContinuousLinearMap.coe_comp,Function.comp_apply] at i j
  exact(φ.pullback_eq (φ.invFun x) _ _).symm.trans
   (z177 g (φ.right_inv x) i j)
private instance fGRP {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M] (g:LM n M) :
 Group (LI g) where
 mul:=z183
 one:=z180 g
 inv:=z181
 mul_assoc _ _ _ := fTFI rfl
 one_mul _ := fTFI rfl
 mul_one _ := fTFI rfl
 inv_mul_cancel φ:=fTFI (funext φ.left_inv)
private lemma fMTF {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M] {g:LM n M} (φ ψ : LI g) :
 (φ * ψ).toFun=φ.toFun∘ψ.toFun:=rfl
private lemma fOTF {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M] (g:LM n M) :
 (1:LI g).toFun = id:=rfl
private lemma fITF {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M] {g:LM n M} (φ : LI g) :
 φ⁻¹.toFun=φ.invFun:=rfl
private abbrev Jet (n:ℕ):Type := Eu n × (Eu n→L[ℝ]Eu n)
section SmoothODE
private lemma z15f {E:Type}[NACG E][NSR E] [CompleteSpace E]{A:ℝ → E→L[ℝ]E}{d e:ℝ}{K:NNReal}
 (u:d≤e) (hA:ContinuousOn A (Icc d e))
 (z:∀ t∈Icc d e,‖A t‖≤(K:ℝ))
 (j:e - d≤(2*(K:ℝ)+1)⁻¹) (Z₁:E→L[ℝ]E) :
 ∃ α : ℝ → E→L[ℝ]E,α d=Z₁ ∧
  ∀ t∈Icc d e,
   HDW α ((A t).comp (α t)) (Icc d e) t:=by
 let a:NNReal:=‖Z₁‖₊ + 1;let L:NNReal:=K*(2*a)
 have q:IsPicardLindelof (fun t (Z:E→L[ℝ]E)=>(A t).comp Z)
  ⟨d,le_rfl,u⟩ Z₁ a 0 L K:=by
  refine⟨?_,?_,?_,?_⟩
  · intro t k
    refine LipschitzOnWith.of_dist_le_mul fun X _ Y _ => ?_
    simp only[dEN,← ContinuousLinearMap.comp_sub]
    exact(cOC (A t) (X - Y)).trans
     (mLR (z t k) (nNN _))
  · intro X _
    exact((ContinuousLinearMap.compL ℝ E E E).flip X).continuous.comp_continuousOn hA
  · intro t k X hX
    have r:‖X‖≤(2*a:NNReal):=by
     have h1:‖X - Z₁‖≤(a:ℝ):=mem_closedBall_iff_norm.mp hX
     have h2:‖X‖≤‖Z₁‖+‖X - Z₁‖:=norm_le_insert' X Z₁
     have h3:‖Z₁‖≤(a:ℝ):=by
      change (‖Z₁‖₊ : ℝ)≤(‖Z₁‖₊ : ℝ)+1;linarith
     push_cast [a] at h1 h3 ⊢;linarith
    refine(cOC (A t) X).trans ?_
    push_cast [L];exact mul_le_mul (z t k) r (nNN _) K.coe_nonneg
  · have o:max (e - d) (d - d)=e - d:=by
     rw[sub_self,max_eq_left (sub_nonneg.mpr u)]
    rw[o];have i:(0:ℝ)<2*(K:ℝ)+1:=by positivity
    have p:2*(K:ℝ)*(e - d)≤1:=by
     calc
      2*(K:ℝ)*(e - d)
       ≤ 2*(K:ℝ)*(2*(K:ℝ)+1)⁻¹ :=
        mLL j (by positivity)
      _ ≤ (2*(K:ℝ)+1)*(2*(K:ℝ)+1)⁻¹ :=
       mLR (by linarith) (inv_nonneg.mpr i.le)
      _ = 1:=mul_inv_cancel₀ i.ne'
    push_cast [L]
    calc
     (K:ℝ)*(2*(a:ℝ))*(e - d)
      = (2*(K:ℝ)*(e - d))*(a:ℝ):=by ring
     _ ≤ 1*(a:ℝ):=mLR p a.coe_nonneg
     _ = (a:ℝ) - 0:=by ring
 exact q.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
private lemma z152 {E:Type}[NACG E][NSR E] [CompleteSpace E]{A:ℝ → E→L[ℝ]E}{ε : ℝ}{K:NNReal}
 (hε : 0<ε) (hA:ContinuousOn A (Icc 0 ε))
 (hK:∀ t∈Icc 0 ε,‖A t‖≤(K:ℝ)) (Z₀:E→L[ℝ]E) :
 ∃ Z:ℝ → E→L[ℝ]E,Z 0=Z₀ ∧
  ∀ t∈Icc 0 ε,
   HDW Z ((A t).comp (Z t)) (Icc 0 ε) t:=by
 obtain⟨N,hN⟩:=exists_nat_gt (ε * (2*(K:ℝ)+1))
 have al:0<N:=by
  by_contra h0;simp only[not_lt,Nat.le_zero] at h0;subst h0
  have:(0:ℝ)<ε * (2*(K:ℝ)+1):=by positivity
  simp only[Nat.cast_zero] at hN;linarith
 have ac:(0:ℝ)<(N:ℝ):=Nat.cast_pos.mpr al;let δ : ℝ:=ε / (N:ℝ);have hδ : 0<δ:=div_pos hε ac
 have hδ_le:δ≤(2*(K:ℝ)+1)⁻¹:=by
  have hp:(0:ℝ)<2*(K:ℝ)+1:=by positivity
  rw[div_le_iff₀ ac,inv_mul_eq_div,le_div_iff₀ hp];exact hN.le
 have ai:∀ j:ℕ,j≤N →
  ∃ Z:ℝ → E→L[ℝ]E,Z 0=Z₀ ∧
   ∀ t∈Icc 0 ((j:ℝ)*δ),
    HDW Z ((A t).comp (Z t)) (Icc 0 ((j:ℝ)*δ)) t:=by
  intro j
  induction j with
  | zero =>
   intro _;refine⟨fun _ => Z₀,rfl,fun t ht=>?_⟩
   simp only[Nat.cast_zero,zero_mul,Set.Icc_self,Set.mem_singleton_iff] at ht ⊢;subst ht
   simp[hasDerivWithinAt_iff_tendsto_slope]
  | succ j ih =>
   intro hj;obtain⟨Z,ag,z⟩ := ih (nLS hj);let e:ℝ:=(j:ℝ)*δ;let i:ℝ:=((j+1:ℕ):ℝ)*δ
   have o:0≤e:=by positivity
   have k:e ≤ i:=by
    dsimp only[e,i];push_cast;linarith
   have ht₂ε : i≤ε:=by
    calc
     i≤(N:ℝ)*δ := mLR (Nat.cast_le.mpr hj) hδ.le
     _ = ε:=mul_div_cancel₀ ε ac.ne'
   have af:Icc e i⊆Icc 0 ε :=
    fun s hs=>⟨o.trans hs.1,hs.2.trans ht₂ε⟩
   have ah:i - e≤(2*(K:ℝ)+1)⁻¹:=by
    have:i - e=δ:=by
     dsimp only[e,i];push_cast;ring
    rwa[this]
   obtain⟨α,hα1,hαd⟩:=z15f k (hA.mono af)
    (fun s hs=>hK s (af hs)) ah (Z e)
   let W:ℝ → E→L[ℝ]E:=fun s => if s≤e then Z s else α s
   have r:EqOn W Z (Icc 0 e):=fun s hs => if_pos hs.2
   have hWα : EqOn W α (Icc e i):=fun s hs=>by
    dsimp only[W]
    split_ifs with h
    · have:s=e := le_antisymm h hs.1
      rw[this,hα1]
    · rfl
   refine⟨W,by simp[W,o,ag],fun s hs=>?_⟩
   have ad:Icc 0 i=Icc 0 e∪Icc e i :=
    (Set.Icc_union_Icc_eq_Icc o k).symm
   rcases lt_trichotomy s e with hlt | heq | hgt
   · have p:s∈Icc 0 e:=⟨hs.1,hlt.le⟩
     have ae:=(z s p).congr r (r p);rw[r p]
     exact ae.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio e,isOpen_Iio,hlt,fun u hu=>⟨hu.2.1,hu.1.le⟩⟩)
   · subst heq
     have p:e∈Icc 0 e:=⟨o,le_rfl⟩;have q:e∈Icc e i:=⟨le_rfl,k⟩;have ae:=(z e p).congr r (r p)
     have ab:=(hαd e q).congr hWα (hWα q);rw[← r p] at ae;rw[← hWα q] at ab
     rw[show Icc 0 (((j+1:ℕ):ℝ)*δ)=Icc 0 e∪Icc e i from ad];exact ae.union ab
   · have q:s∈Icc e i:=⟨hgt.le,hs.2⟩
     have ab:=(hαd s q).congr hWα (hWα q);rw[← hWα q] at ab
     exact ab.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Ioi e,isOpen_Ioi,hgt,fun u hu=>⟨hu.1.le,hu.2.2⟩⟩)
 obtain⟨Z,ag,z⟩:=ai N le_rfl;have hNδ : (N:ℝ)*δ = ε:=mul_div_cancel₀ ε ac.ne';rw[hNδ] at z
 exact⟨Z,ag,z⟩
private lemma z140 {E:Type}[NACG E][NSR E] {A:ℝ → E→L[ℝ]E}{Z:ℝ → E→L[ℝ]E}{ε K:ℝ}
 (p:∀ t∈Icc 0 ε,‖A t‖≤K)
 (j:∀ t∈Icc 0 ε,HDW Z ((A t).comp (Z t)) (Icc 0 ε) t) :
 ∀ t∈Icc 0 ε,‖Z t‖≤‖Z 0‖*Real.exp (K*t):=by
 have d:ContinuousOn Z (Icc 0 ε):=fun t e =>
  (j t e).continuousWithinAt
 intro t e
 have k:∀ s∈Ico 0 t,
  HDW Z ((A s).comp (Z s)) (Set.Ici s) s:=fun s i =>
  (j s ⟨i.1,i.2.le.trans e.2⟩).mono_of_mem_nhdsWithin
   (mem_nhdsWithin.mpr ⟨Set.Iio ε,isOpen_Iio,i.2.trans_le e.2,fun u o=>⟨i.1.trans o.2,o.1.le⟩⟩)
 have h:=norm_le_gronwallBound_of_norm_deriv_right_le
  (d.mono (Set.Icc_subset_Icc_right e.2)) k le_rfl
  (fun s i=>by
   rw[add_zero]
   exact(cOC (A s) (Z s)).trans
    (mLR (p s ⟨i.1,i.2.le.trans e.2⟩) (nNN _)))
  t ⟨e.1,le_rfl⟩
 rwa[sub_zero,gronwallBound_ε0] at h
private lemma z12f {E F:Type} [NACG E][NSR E] [NACG F][NSR F]
 {f:E→F}{U S:Set E}(j:IsOpen U) (k:IsCompact S) (e:S⊆U)
 (o:ContDiffOn ℝ cT f U) :
 ∃ K:NNReal,∀ x ∈ S,‖fderiv ℝ f x‖≤(K:ℝ):=by
 have i:ContDiffOn ℝ cT (fderiv ℝ f) U :=
  o.fderiv_of_isOpen j (by simp)
 have d:ContinuousOn (fun x=>‖fderiv ℝ f x‖) S :=
  continuous_norm.comp_continuousOn (i.continuousOn.mono e)
 obtain⟨M,p⟩:=k.exists_bound_of_continuousOn d;refine⟨(max M 0).toNNReal,fun x q=>?_⟩
 have r:‖fderiv ℝ f x‖≤M:=by
  have:=p x q;rwa[rNN (nNN _)] at this
 have u:M≤((max M 0).toNNReal:ℝ):=by
  rw[Real.coe_toNNReal _ (le_max_right M 0)];exact le_max_left M 0
 exact r.trans u
private lemma z18 {E:Type} [NACG E][NSR E] {F:E→E}{U S:Set E}{K₂:NNReal}
 (u:IsOpen U) (i:Convex ℝ S) (j:S⊆U)
 (hF:ContDiffOn ℝ cT F U)
 (p:∀ z ∈ S,‖fderiv ℝ (fderiv ℝ F) z‖≤(K₂:ℝ))
 {x y:E}(hx:x ∈ S) (hy:y ∈ S) :
 ‖F y - F x - fderiv ℝ F x (y - x)‖≤(K₂:ℝ)*‖y - x‖^2:=by
 let G:E→E:=fun z=>F z - fderiv ℝ F x z
 have aa:ContDiffOn ℝ cT (fderiv ℝ F) U :=
  hF.fderiv_of_isOpen u (by simp)
 have q:LipschitzOnWith K₂ (fderiv ℝ F) S :=
  i.lipschitzOnWith_of_nnnorm_fderiv_le
   (fun z e=>(aa.differentiableOn z174 z (j e)).differentiableAt (u.mem_nhds (j e)))
   (fun z e=>p z e)
 have ab:∀ z ∈ S,HFW G (fderiv ℝ F z - fderiv ℝ F x) S z:=by
  intro z e
  have hd:HasFDerivAt F (fderiv ℝ F z) z :=
   ((hF.differentiableOn z174 z (j e)).differentiableAt (u.mem_nhds (j e))).hasFDerivAt
  exact(hd.sub (fderiv ℝ F x).hasFDerivAt).hasFDerivWithinAt
 have r:Convex ℝ (segment ℝ x y):=convex_segment x y
 have d:segment ℝ x y ⊆ S := i.segment_subset hx hy
 have k:∀ z∈segment ℝ x y,
  ‖fderiv ℝ F z - fderiv ℝ F x‖≤(K₂:ℝ)*‖y - x‖:=by
  intro z e;have h1:=q.dist_le_mul z (d e) x hx;rw[dEN,dEN] at h1
  have h2:‖z - x‖≤‖y - x‖:=by
   rcases e with⟨a,b,_,hb,ac,rfl⟩
   have ad:a•x+b•y - x=b•(y - x):=by
    calc
     a•x+b•y - x=a•x+b•y - (a+b)•x:=by rw[ac,one_smul]
     _ = b•(y - x):=by rw[add_smul,smul_sub];abel
   rw[ad,nSm,rNN hb];exact mul_le_of_le_one_left (nNN _) (by linarith)
  exact h1.trans (mLL h2 K₂.coe_nonneg)
 have o:=r.norm_image_sub_le_of_norm_hasFDerivWithin_le
  (fun z e=>(ab z (d e)).mono d) k
  (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
 have ae:G y - G x=F y - F x - fderiv ℝ F x (y - x):=by
  simp only[G,map_sub];abel
 rw[ae] at o
 calc
  ‖F y - F x - fderiv ℝ F x (y - x)‖
   ≤ (K₂:ℝ)*‖y - x‖*‖y - x‖:=o
  _ = (K₂:ℝ)*‖y - x‖^2:=by ring
private lemma z123 {K ε t:ℝ}(i:0≤K) (hε : 0≤ε) : gronwallBound 0 K ε t≤ε * (t*Real.exp (K*t)):=by
 by_cases hK0:K=0
 · simp[gronwallBound,hK0]
 · have e:0<K := lt_of_le_of_ne i (Ne.symm hK0)
   simp only[gronwallBound,if_neg hK0,zero_mul,zero_add]
   have d:Real.exp (K*t) - 1≤K*t*Real.exp (K*t):=by
    have j:=Real.add_one_le_exp (-(K*t));have k:=mLR j (Real.exp_nonneg (K*t))
    rw[add_mul,one_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero] at k;linarith
   calc
    ε / K*(Real.exp (K*t) - 1)
     ≤ ε / K*(K*t*Real.exp (K*t)) := mLL d (dNN hε e.le)
    _ = ε * (t*Real.exp (K*t)):=by field_simp
private lemma z15b {E:Type}[NACG E][NSR E] {F:E→E}{U S Ω : Set E}{ε : ℝ}{Φ : E→ℝ → E}{K:NNReal}
 (hU:IsOpen U) (k:Convex ℝ S) (p:S⊆U)
 (hF:ContDiffOn ℝ cT F U)
 (hK:∀ z ∈ S,‖fderiv ℝ F z‖≤(K:ℝ))
 (hΦ0:∀ x∈Ω,Φ x 0=x)
 (hΦS:∀ x∈Ω,∀ t∈Icc 0 ε,Φ x t ∈ S)
 (hΦd:∀ x∈Ω,∀ t∈Icc 0 ε,HDW (Φ x) (F (Φ x t)) (Icc 0 ε) t)
 {x y:E}(r:x∈Ω) (hy:y∈Ω){t:ℝ}(o:t∈Icc 0 ε) :
 ‖Φ y t - Φ x t‖≤‖y - x‖*Real.exp ((K:ℝ)*t):=by
 have q:LipschitzOnWith K F S :=
  k.lipschitzOnWith_of_nnnorm_fderiv_le
   (fun z hz=>(hF.differentiableOn z174 z (p hz)).differentiableAt (hU.mem_nhds (p hz)))
   (fun z hz=>hK z hz)
 have e:∀ w∈Ω,∀ s∈Ico 0 t,
  HDW (Φ w) (F (Φ w s)) (Set.Ici s) s:=fun w hw s i =>
  (hΦd w hw s ⟨i.1,i.2.le.trans o.2⟩).mono_of_mem_nhdsWithin
   (mem_nhdsWithin.mpr ⟨Set.Iio ε,isOpen_Iio,i.2.trans_le o.2,fun u hu=>⟨i.1.trans hu.2,hu.1.le⟩⟩)
 have j:∀ w∈Ω,ContinuousOn (Φ w) (Icc 0 t):=fun w hw s i =>
  ((hΦd w hw s ⟨i.1,i.2.trans o.2⟩).continuousWithinAt).mono
   (Set.Icc_subset_Icc_right o.2)
 have hd:=dist_le_of_trajectories_ODE_of_mem (v:=fun _ => F) (s:=fun _ => S)
  (fun _ _ => q) (j y hy) (e y hy)
  (fun s i=>hΦS y hy s ⟨i.1,i.2.le.trans o.2⟩)
  (j x r) (e x r)
  (fun s i=>hΦS x r s ⟨i.1,i.2.le.trans o.2⟩)
  (by rw[hΦ0 y hy,hΦ0 x r]) t ⟨o.1,le_rfl⟩
 simpa only[dEN,sub_zero] using hd
private lemma z161 {E:Type}[NACG E][NSR E] {F:E→E}{U S Ω : Set E}{ε : ℝ}{Φ : E→ℝ → E}{K K₂:NNReal}
 (hU:IsOpen U) (j:Convex ℝ S) (ac:S⊆U) (hΩ : IsOpen Ω)
 (hF:ContDiffOn ℝ cT F U)
 (hK:∀ z ∈ S,‖fderiv ℝ F z‖≤(K:ℝ))
 (aa:∀ z ∈ S,‖fderiv ℝ (fderiv ℝ F) z‖≤(K₂:ℝ))
 (hΦ0:∀ x∈Ω,Φ x 0=x)
 (hΦS:∀ x∈Ω,∀ t∈Icc 0 ε,Φ x t ∈ S)
 (hΦd:∀ x∈Ω,∀ t∈Icc 0 ε,HDW (Φ x) (F (Φ x t)) (Icc 0 ε) t)
 {x:E}(hx:x∈Ω){Z:ℝ → E→L[ℝ]E}
 (ai:Z 0=ContinuousLinearMap.id ℝ E)
 (ad:∀ t∈Icc 0 ε,HDW Z ((fderiv ℝ F (Φ x t)).comp (Z t)) (Icc 0 ε) t)
 {t:ℝ}(i:t∈Icc 0 ε) :
 HasFDerivAt (fun y=>Φ y t) (Z t) x:=by
 let C:ℝ:=(K₂:ℝ)*Real.exp ((K:ℝ)*ε)^2*(ε * Real.exp ((K:ℝ)*ε))
 have hC:0≤C:=by
  have:0≤ε := i.1.trans i.2;positivity
 have p:∀ y∈Ω,‖Φ y t - Φ x t - Z t (y - x)‖≤C*‖y - x‖^2:=by
  intro y hy;let Δ : ℝ → E:=fun s=>Φ y s - Φ x s - Z s (y - x)
  let Δ':ℝ → E:=fun s =>
   F (Φ y s) - F (Φ x s) - fderiv ℝ F (Φ x s) (Z s (y - x))
  have hΔ0:‖Δ 0‖≤0:=by
   simp[Δ,hΦ0 y hy,hΦ0 x hx,ai]
  have hΔc:ContinuousOn Δ (Icc 0 t):=by
   intro s o;have e:s∈Icc 0 ε:=⟨o.1,o.2.trans i.2⟩;have h1:=(hΦd y hy s e).continuousWithinAt
   have h2:=(hΦd x hx s e).continuousWithinAt
   have h3:ContinuousWithinAt (fun u=>Z u (y - x)) (Icc 0 ε) s :=
    ((ContinuousLinearMap.apply ℝ E (y - x)).continuous.continuousAt).comp_continuousWithinAt
     (ad s e).continuousWithinAt
   exact((h1.sub h2).sub h3).mono (Set.Icc_subset_Icc_right i.2)
  have hΔd:∀ s∈Ico 0 t,HDW Δ (Δ' s) (Set.Ici s) s:=by
   intro s o;have e:s∈Icc 0 ε:=⟨o.1,o.2.le.trans i.2⟩
   have k:Icc 0 ε∈nhdsWithin s (Set.Ici s) :=
    mem_nhdsWithin.mpr ⟨Set.Iio ε,isOpen_Iio,o.2.trans_le i.2,fun u hu=>⟨o.1.trans hu.2,hu.1.le⟩⟩
   have h1:=(hΦd y hy s e).mono_of_mem_nhdsWithin k
   have h2:=(hΦd x hx s e).mono_of_mem_nhdsWithin k
   have h3:=(ContinuousLinearMap.apply ℝ E (y - x)).hasFDerivAt.comp_hasDerivWithinAt
    s ((ad s e).mono_of_mem_nhdsWithin k)
   exact(h1.sub h2).sub h3
  let η : ℝ:=(K₂:ℝ)*(‖y - x‖*Real.exp ((K:ℝ)*ε))^2
  have hΔb:∀ s∈Ico 0 t,‖Δ' s‖≤(K:ℝ)*‖Δ s‖+η:=by
   intro s o;have e:s∈Icc 0 ε:=⟨o.1,o.2.le.trans i.2⟩
   have q:Δ' s=fderiv ℝ F (Φ x s) (Δ s) +
    (F (Φ y s) - F (Φ x s) - fderiv ℝ F (Φ x s) (Φ y s - Φ x s)):=by
    simp only[Δ',Δ,map_sub];abel
   rw[q]
   have h1:‖fderiv ℝ F (Φ x s) (Δ s)‖≤(K:ℝ)*‖Δ s‖ :=
    (cLO _ _).trans
     (mLR (hK _ (hΦS x hx s e)) (nNN _))
   have h2:‖F (Φ y s) - F (Φ x s) - fderiv ℝ F (Φ x s) (Φ y s - Φ x s)‖ ≤
    (K₂:ℝ)*‖Φ y s - Φ x s‖^2 :=
    z18 hU j ac hF aa (hΦS x hx s e) (hΦS y hy s e)
   have h3:‖Φ y s - Φ x s‖≤‖y - x‖*Real.exp ((K:ℝ)*ε) :=
    (z15b hU j ac hF hK hΦ0 hΦS hΦd hx hy e).trans
     (mLL (Real.exp_le_exp.mpr (mLL e.2 K.coe_nonneg)) (nNN _))
   have h4:(K₂:ℝ)*‖Φ y s - Φ x s‖^2≤η :=
    mLL (pow_le_pow_left₀ (nNN _) h3 2) K₂.coe_nonneg
   exact(nAL _ _).trans (add_le_add h1 (h2.trans h4))
  have hg:=norm_le_gronwallBound_of_norm_deriv_right_le hΔc hΔd hΔ0 hΔb t ⟨i.1,le_rfl⟩
  rw[sub_zero] at hg;have hη : 0≤η:=by positivity
  have aj:=z123 (t:=t) K.coe_nonneg hη
  have ak:t*Real.exp ((K:ℝ)*t)≤ε * Real.exp ((K:ℝ)*ε) :=
   mul_le_mul i.2 (Real.exp_le_exp.mpr (mLL i.2 K.coe_nonneg))
    (Real.exp_nonneg _) (i.1.trans i.2)
  calc
   ‖Δ t‖≤η * (t*Real.exp ((K:ℝ)*t)):=hg.trans aj
   _ ≤ η * (ε * Real.exp ((K:ℝ)*ε)):=mLL ak hη
   _ = C*‖y - x‖^2:=by dsimp only[η,C];ring
 rw[hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff];intro c hc
 obtain⟨r,hr,hrΩ⟩:=Metric.isOpen_iff.mp hΩ x hx;let δ : ℝ:=min r (c/(C+1))
 have hδ : 0<δ := lt_min hr (div_pos hc (by linarith))
 filter_upwards[bMN (0:E) hδ] with h hh
 rw[mBZ] at hh
 have am:x+h∈Ω:=hrΩ (by
  rw[mem_ball,dEN,add_sub_cancel_left]
  exact hh.trans_le (min_le_left _ _))
 have hb:=p (x+h) am;simp only[add_sub_cancel_left] at hb
 have an:C*‖h‖≤c:=by
  have ao:‖h‖≤c/(C+1):=hh.le.trans (min_le_right _ _);have hp:0<C+1:=by linarith
  calc
   C*‖h‖≤C*(c/(C+1)):=mLL ao hC
   _ ≤ (C+1)*(c/(C+1)) :=
    mLR (by linarith) (dNN hc.le hp.le)
   _ = c:=mul_div_cancel₀ c hp.ne'
 calc
  ‖Φ (x+h) t - Φ x t - Z t h‖
   ≤ C*‖h‖^2:=hb
  _ = (C*‖h‖)*‖h‖:=by ring
  _ ≤ c*‖h‖:=mLR an (nNN h)
private lemma z118 (m:ℕ) : ∀{E:Type}[NACG E][NSR E]
  [FD E]{F:E→E}{U S Ω : Set E}{ε : ℝ}{Φ : E→ℝ → E},
  IsOpen U→IsCompact S→Convex ℝ S → S⊆U→IsOpen Ω → 0<ε →
  ContDiffOn ℝ cT F U →
  (∀ x∈Ω,Φ x 0=x) →
  (∀ x∈Ω,∀ t∈Icc 0 ε,Φ x t ∈ S) →
  (∀ x∈Ω,∀ t∈Icc 0 ε,HDW (Φ x) (F (Φ x t)) (Icc 0 ε) t) →
  ∀ t∈Icc 0 ε,ContDiffOn ℝ (m:ℕ∞) (fun x=>Φ x t) Ω:=by
 induction m with
 | zero =>
  intro E _ _ _ F U S Ω ε Φ hU hS hconv hSU _ _ hF hΦ0 hΦS hΦd t ht;obtain⟨K,hK⟩:=z12f hU hS hSU hF
  change ContDiffOn ℝ 0 (fun x=>Φ x t) Ω;rw[contDiffOn_zero]
  let Klip:NNReal:=(Real.exp ((K:ℝ)*t)).toNNReal
  have ad:LipschitzOnWith Klip (fun x=>Φ x t) Ω :=
   LipschitzOnWith.of_dist_le_mul fun y hy x o=>by
    rw[dEN,dEN,Real.coe_toNNReal _ (Real.exp_nonneg _),mul_comm]
    exact z15b hU hconv hSU hF hK hΦ0 hΦS hΦd o hy ht
  exact ad.continuousOn
 | succ m ih =>
  intro E _ _ _ F U S Ω ε Φ hU hS hconv hSU hΩ hε hF hΦ0 hΦS hΦd t ht
  have:CompleteSpace E:=FiniteDimensional.complete ℝ E;obtain⟨K,hK⟩:=z12f hU hS hSU hF
  have z:ContDiffOn ℝ cT (fderiv ℝ F) U :=
   hF.fderiv_of_isOpen hU (by simp)
  obtain⟨K₂,aa⟩:=z12f hU hS hSU z
  have ae:∀ p:E × (E→L[ℝ]E),
   ∃ Z:ℝ → E→L[ℝ]E,
    p.1∈Ω → Z 0=p.2 ∧
     ∀ s∈Icc 0 ε,
      HDW Z ((fderiv ℝ F (Φ p.1 s)).comp (Z s)) (Icc 0 ε) s:=by
   intro p
   by_cases e:p.1∈Ω
   · have ah:ContinuousOn (fun s=>fderiv ℝ F (Φ p.1 s)) (Icc 0 ε) :=
      (z.continuousOn.mono hSU).comp
       (fun s r=>(hΦd p.1 e s r).continuousWithinAt) (hΦS p.1 e)
     obtain⟨Z,ai,aj⟩:=z152 hε ah
      (fun s r=>hK _ (hΦS p.1 e s r)) p.2
     exact⟨Z,fun _ => ⟨ai,aj⟩⟩
   · exact⟨fun _ => 0,fun h=>absurd h e⟩
  choose Zf j using ae;let I₀:E→L[ℝ]E:=ContinuousLinearMap.id ℝ E
  have i:∀ x∈Ω,HasFDerivAt (fun y=>Φ y t) (Zf (x,I₀) t) x:=fun x o =>
   z161 hU hconv hSU hΩ hF hK aa hΦ0 hΦS hΦd o
    (j (x,I₀) o).1 (j (x,I₀) o).2 ht
  let U':Set (E × (E→L[ℝ]E)):=U×ˢuniv;let R':ℝ:=(‖I₀‖+1)*Real.exp ((K:ℝ)*ε)
  let S':Set (E × (E→L[ℝ]E)) := S×ˢcb 0 R';let Ω':Set (E × (E→L[ℝ]E)):=Ω×ˢball I₀ 1
  let F':E × (E→L[ℝ]E)→E × (E→L[ℝ]E) :=
   fun p=>(F p.1,(fderiv ℝ F p.1).comp p.2)
  let Φ':E × (E→L[ℝ]E)→ℝ → E × (E→L[ℝ]E) :=
   fun p s=>(Φ p.1 s,Zf p s)
  have af:ContDiffOn ℝ cT F' U':=by
   refine(hF.comp contDiff_fst.contDiffOn (fun _ e=>e.1)).prodMk ?_
   have ag:CF
    (fun q:(E→L[ℝ]E) × (E→L[ℝ]E)=>q.1.comp q.2) :=
    IsBoundedBilinearMap.contDiff (ContinuousLinearMap.compL ℝ E E E).isBoundedBilinearMap
   exact ag.comp_contDiffOn
    ((z.comp contDiff_fst.contDiffOn (fun _ e=>e.1)).prodMk contDiff_snd.contDiffOn)
  have hΦ'S:∀ p∈Ω',∀ s∈Icc 0 ε,Φ' p s ∈ S':=by
   intro p e s r;refine⟨hΦS p.1 e.1 s r,?_⟩;rw[mCZ]
   have h1:=z140 (fun u hu=>hK _ (hΦS p.1 e.1 u hu))
    (j p e.1).2 s r
   rw[(j p e.1).1] at h1
   have ak:‖p.2‖≤‖I₀‖+1:=by
    have:‖p.2 - I₀‖<1:=mem_ball_iff_norm.mp e.2;have:=norm_le_insert' p.2 I₀;linarith
   exact h1.trans (mul_le_mul ak (Real.exp_le_exp.mpr (mLL r.2 K.coe_nonneg))
    (Real.exp_nonneg _) (by positivity))
  have al:ContDiffOn ℝ (m:ℕ∞) (fun p=>Φ' p t) Ω' :=
   ih (hU.prod isOpen_univ)
    (hS.prod (kCB 0 R'))
    (hconv.prod (convex_closedBall 0 R'))
    (Set.prod_mono hSU (Set.subset_univ _))
    (hΩ.prod oBl) hε af
    (fun p e=>Prod.ext (hΦ0 p.1 e.1) (j p e.1).1)
    hΦ'S
    (fun p e s r=>(hΦd p.1 e.1 s r).prodMk ((j p e.1).2 s r))
    t ht
  have k:ContDiffOn ℝ (m:ℕ∞) (fun x=>Zf (x,I₀) t) Ω :=
   contDiff_snd.comp_contDiffOn
    (al.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x o=>⟨o,mBS zTO⟩))
  have ab:(((m+1:ℕ):ℕ∞):WithTop ℕ∞)=((m:ℕ∞):WithTop ℕ∞)+1:=by
   norm_cast
  rw[ab,contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine⟨fun x o=>(i x o).differentiableAt.differentiableWithinAt,
   fun h=>by simp at h,?_⟩
  exact k.congr fun x o=>(i x o).fderiv
private lemma fODE {E:Type}[NACG E][NSR E] [FD E]{F:E→E}{U:Set E}{x₀:E}
 (hU:IsOpen U) (q:x₀∈U) (hF:ContDiffOn ℝ cT F U) :
 ∃(a r ε : ℝ) (Φ : E→ℝ → E),
  0<a∧0<r∧r≤a∧0<ε∧cb x₀ a⊆U ∧
  (∀ x∈ball x₀ r,Φ x 0=x) ∧
  (∀ x∈ball x₀ r,∀ t∈Icc (-ε) ε,Φ x t∈cb x₀ a) ∧
  (∀ x∈ball x₀ r,∀ t∈Icc (-ε) ε,HDW (Φ x) (F (Φ x t)) (Icc (-ε) ε) t) ∧
  ContDiffOn ℝ cT (fun x=>Φ x ε) (ball x₀ r):=by
 have:CompleteSpace E:=FiniteDimensional.complete ℝ E;obtain⟨R,hR,ai⟩:=Metric.isOpen_iff.mp hU x₀ q
 let a:ℝ:=R/2;have ha:0<a:=hPs hR
 have e:cb x₀ a⊆U :=
  (cSB (hLS hR)).trans ai
 obtain⟨K,hK⟩:=z12f hU (kCB x₀ a) e hF
 obtain⟨M,hM⟩:=(kCB x₀ a).exists_bound_of_continuousOn
  (hF.continuousOn.mono e)
 let L:NNReal:=(max M 1).toNNReal
 have ab:(0:ℝ)<(L:ℝ):=by
  rw[Real.coe_toNNReal _ (le_trans zLO (le_max_right M 1))];exact lTL zTO (le_max_right M 1)
 let r:ℝ:=a/2;have hr:0<r:=hPs ha;let ε : ℝ:=r/(L:ℝ);have hε : 0<ε:=div_pos hr ab
 let aN:NNReal:=a.toNNReal;let rN:NNReal:=r.toNNReal;have k:(aN:ℝ)=a:=Real.coe_toNNReal a ha.le
 have ac:(rN:ℝ)=r:=Real.coe_toNNReal r hr.le
 have ad:LipschitzOnWith K F (cb x₀ aN):=by
  rw[k]
  exact(convex_closedBall x₀ a).lipschitzOnWith_of_nnnorm_fderiv_le
   (fun z u=>(hF.differentiableOn z174 z (e u)).differentiableAt (hU.mem_nhds (e u)))
   (fun z u=>hK z u)
 have o:IsPicardLindelof (fun _ => F)
  (⟨0,by linarith,hε.le⟩:Icc (-ε) ε) x₀ aN rN L K:=by
  refine⟨fun _ _ => ad,fun _ _ => cOCt,fun _ _ z u=>?_,?_⟩
  · rw[k] at u
    exact(hM z u).trans (by
     rw[Real.coe_toNNReal _ (le_trans zLO (le_max_right M 1))]
     exact le_max_left M 1)
  · have ae:max (ε - 0) (0 - -ε)=ε:=by simp
    rw[ae,k,ac];have:(L:ℝ)*ε = r:=mul_div_cancel₀ r ab.ne';rw[this];dsimp only[r];linarith
 have am:∀ x:E,∃ α : ℝ → E,
  x∈ball x₀ r→α 0=x ∧(∀ t∈Icc (-ε) ε,α t∈cb x₀ a) ∧
   (∀ t∈Icc (-ε) ε,HDW α (F (α t)) (Icc (-ε) ε) t):=by
  intro x
  by_cases d:x∈ball x₀ r
  · have an:x∈cb x₀ rN:=by
     rw[ac];exact bSC d
    obtain⟨α,hα⟩:=ODE.FunSpace.exists_isFixedPt_next o an;refine⟨α.compProj,fun _ => ⟨?_,?_,?_⟩⟩
    · have h0:=α.compProj_val (t:=⟨0,by linarith,hε.le⟩)
      rw[h0,← hα,ODE.FunSpace.next_apply₀]
    · intro t _
      have hm:=α.compProj_mem_closedBall o.mul_max_le (t:=t);rwa[k] at hm
    · intro t ht
      refine(ODE.hasDerivWithinAt_picard_Icc ⟨by linarith,hε.le⟩
       o.continuousOn_uncurry α.continuous_compProj.continuousOn
       (fun _ _ => α.compProj_mem_closedBall o.mul_max_le) x ht).congr_of_mem
       (fun s p=>?_) ht
      conv_lhs=>rw[ODE.FunSpace.compProj_of_mem p,← hα,ODE.FunSpace.next_apply]
  · exact⟨fun _ => x₀,fun h=>absurd h d⟩
 choose Φ hΦ using am;have i:Icc 0 ε⊆Icc (-ε) ε:=fun s p=>⟨by linarith [p.1],p.2⟩
 have j:ContDiffOn ℝ cT (fun x=>Φ x ε) (ball x₀ r):=by
  rw[contDiffOn_infty];intro m
  exact z118 m hU (kCB x₀ a)
   (convex_closedBall x₀ a) e oBl hε hF
   (fun x d=>(hΦ x d).1)
   (fun x d s p=>(hΦ x d).2.1 s (i p))
   (fun x d s p=>((hΦ x d).2.2 s (i p)).mono i)
   ε ⟨hε.le,le_rfl⟩
 exact⟨a,r,ε,Φ,ha,hr,(hLS ha).le,hε,e,fun x d=>(hΦ x d).1,fun x d t ht=>(hΦ x d).2.1 t ht,
  fun x d t ht=>(hΦ x d).2.2 t ht,
  j⟩
private lemma z15d {E:Type}[NACG E][NSR E] [FD E](L:E→L[ℝ]E) (d:Injective L) :
 ∃ e:E≃L[ℝ]E,(e:E→L[ℝ]E) = L:=by
 have i:Bijective L.toLinearMap :=
  ⟨d,LinearMap.injective_iff_surjective.mp d⟩
 exact⟨(LinearEquiv.ofBijective L.toLinearMap i).toContinuousLinearEquiv,cEx fun _ => rfl⟩
private lemma z129 {E:Type}[NACG E][NSR E] [FD E] : IsOpen {L:E→L[ℝ]E | L.IsInvertible}:=by
 rw[oIf];rintro _ ⟨e,rfl⟩;let S:E→L[ℝ]E:=(e.symm:E→L[ℝ]E)
 refine⟨(‖S‖+1)⁻¹,inv_pos.mpr (by positivity),fun L hL=>?_⟩
 have j:‖S‖*‖L - (e:E→L[ℝ]E)‖<1:=by
  have q:‖L - (e:E→L[ℝ]E)‖<(‖S‖+1)⁻¹:=mem_ball_iff_norm.mp hL;have p:0<‖S‖+1:=by positivity
  calc
   ‖S‖*‖L - (e:E→L[ℝ]E)‖
    ≤ ‖S‖*(‖S‖+1)⁻¹:=mLL q.le (nNN S)
   _ < (‖S‖+1)*(‖S‖+1)⁻¹ :=
    mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr p)
   _ = 1:=mul_inv_cancel₀ p.ne'
 obtain⟨r,k⟩:=z15d L fun v w o=>by
  by_contra hne;have d:0<‖v - w‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have i:v - w = -(S ((L - (e:E→L[ℝ]E)) (v - w))):=by
   have z:(L - (e:E→L[ℝ]E)) (v - w) = -(e (v - w)):=by
    change L (v - w) - e (v - w) = -(e (v - w));rw[map_sub,o,sub_self,zero_sub]
   rw[z,map_neg,neg_neg];exact(e.symm_apply_apply (v - w)).symm
  have hn:‖v - w‖≤(‖S‖*‖L - (e:E→L[ℝ]E)‖)*‖v - w‖:=by
   conv_lhs=>rw[i,norm_neg]
   calc
    ‖S ((L - (e:E→L[ℝ]E)) (v - w))‖
     ≤ ‖S‖*‖(L - (e:E→L[ℝ]E)) (v - w)‖ := S.le_opNorm _
    _ ≤ ‖S‖*(‖L - (e:E→L[ℝ]E)‖*‖v - w‖) := mLL ((L - (e:E→L[ℝ]E)).le_opNorm _) (nNN S)
    _ = (‖S‖*‖L - (e:E→L[ℝ]E)‖)*‖v - w‖:=by ring
  have:‖v - w‖<‖v - w‖ :=
   lLL hn (mul_lt_of_lt_one_left d j)
  exact lt_irrefl _ this
 exact⟨r,k⟩
end SmoothODE
section LeviCivita
variable {n:ℕ}{M:Type u}[TSp M]
 [ChartedSpace (Eu n) M][IsManifold (MI n) cT M]
private def z17c (i:Fin n):Eu n:=EuclideanSpace.single i 1
private def z17f (i:Fin n):Eu n→L[ℝ]ℝ := (EuclideanSpace.proj i:Eu n→L[ℝ]ℝ)
private lemma z175 (v:Eu n) : ∑ i:Fin n,(z17f i v)•z17c i=v:=by
 ext j
 have d:∀ s:Finset (Fin n),
  (∑ i∈s,(z17f i v)•z17c i).ofLp j =
   ∑ i∈s,v.ofLp i*(z17c i).ofLp j:=by
  intro s;refine Finset.induction_on s rfl fun a s e ih=>?_
  rw[Finset.sum_insert e,Finset.sum_insert e]
  change v.ofLp a*(z17c a).ofLp j + (∑ i∈s,(z17f i v)•z17c i).ofLp j=_;rw[ih]
 rw[d Finset.univ];simp[z17c]
private lemma z167 (v:Eu n) (i:Fin n) : inner ℝ v (z17c i)=z17f i v:=by
 simp[z17c,z17f,PiLp.inner_apply]
private lemma z150 (e:OP M (Eu n)) (he:e∈atlas (Eu n) M){x:M}(hx:x∈e.source) : CMA n e x :=
 contMDiffAt_of_mem_maximalAtlas
  (StructureGroupoid.subset_maximalAtlas _ he) hx
private lemma z11b (e:OP M (Eu n)) (he:e∈atlas (Eu n) M){y:Eu n}(hy:y∈e.target) : CMA n e.symm y :=
 contMDiffAt_symm_of_mem_maximalAtlas
  (StructureGroupoid.subset_maximalAtlas _ he) hy
private lemma z121 (e:OP M (Eu n)) (o:e∈atlas (Eu n) M){y:Eu n}(i:y∈e.target) (v:Eu n) :
 mfd n e (e.symm y)
  (mfd n e.symm y v)=v:=by
 have p:=(z150 e o (e.map_target i)).mdifferentiableAt z174
 have q:=(z11b e o i).mdifferentiableAt z174;have d:=mfderiv_comp y p q
 have j:(e∘e.symm)=ᶠ[nhds y] id:=by
  filter_upwards[e.open_target.mem_nhds i] with z r
  exact e.right_inv r
 have k:mfd n (e∘e.symm) y =
  ContinuousLinearMap.id ℝ (Eu n):=by
  exact j.mfderiv_eq.trans mfderiv_id
 exact dCF (d.symm.trans k) v
private lemma z116 (e:OP M (Eu n)) (o:e∈atlas (Eu n) M){x:M}(i:x∈e.source) (v:TS n x) :
 (mfd n e.symm (e x)
  (mfd n e x v):Eu n)=(v:Eu n):=by
 have p:=(z11b e o (e.map_source i)).mdifferentiableAt z174
 have q:=(z150 e o i).mdifferentiableAt z174;have d:=mfderiv_comp x p q
 have j:(e.symm∘e)=ᶠ[nhds x] id:=by
  filter_upwards[e.open_source.mem_nhds i] with z r
  exact e.left_inv r
 have k:mfd n (e.symm∘e) x =
  ContinuousLinearMap.id ℝ (TS n x):=by
  exact j.mfderiv_eq.trans mfderiv_id
 exact dCF (d.symm.trans k) v
omit [IsManifold (MI n) cT M] in
private lemma z17b (g:LM n M) (x:M) {v:TS n x} (r:∀ w:TS n x,g.toFun x v w=0):v=0:=by
 obtain⟨b,e,d,k,o⟩:=g.lorentzian x;apply b.ext_elem;intro j
 have p:v = ∑ i:Fin n,(b.repr v i)•b i:=(b.sum_repr v).symm;have q:=r (b j);rw[p,map_sum] at q
 simp only[LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at q
 rw[Finset.sum_eq_single j
  (fun i _ hij=>by rw[d i j hij,mul_zero])
  (fun h=>absurd (fMUv j) h)] at q
 simp only[map_zero,Finsupp.coe_zero,Pi.zero_apply]
 by_cases hji:j=e
 · subst hji;rw[k] at q;linarith
 · rw[o j hji] at q;linarith
private def z178 (g:LM n M) (e:OP M (Eu n)) (i j:Fin n) (y:Eu n):ℝ := g.toFun (e.symm y)
  (mfd n e.symm y (z17c i))
  (mfd n e.symm y (z17c j))
private def z17d (g:LM n M) (e:OP M (Eu n)) (y:Eu n):Eu n→L[ℝ]Eu n := ∑ i:Fin n,∑ j:Fin n,
  z178 g e i j y•(z17f i).smulRight (z17c j)
omit [IsManifold (MI n) cT M] in
private lemma z165 (g:LM n M) (e:OP M (Eu n)) (y u v:Eu n) : inner ℝ (z17d g e y u) v =
  g.toFun (e.symm y)
   (mfd n e.symm y u)
   (mfd n e.symm y v):=by
 have d:inner ℝ (z17d g e y u) v =
  ∑ i:Fin n,∑ j:Fin n,z178 g e i j y*z17f i u*z17f j v:=by
  simp only[z17d,FunLike.coe_sum,FunLike.coe_smul,
   Finset.sum_apply,Pi.smul_apply,ContinuousLinearMap.smulRight_apply,sum_inner,
   inner_smul_left,RCLike.conj_to_real]
  refine fSCg rfl fun i _ => fSCg rfl fun j _ => ?_
  rw[real_inner_comm v (z17c j),z167];ring
 have k:g.toFun (e.symm y) (mfd n e.symm y u)
  (mfd n e.symm y v) =
  ∑ i:Fin n,∑ j:Fin n,z178 g e i j y*z17f i u*z17f j v:=by
  let L:Eu n→L[ℝ]TS n (e.symm y) :=
   mfd n e.symm y
  change g.toFun (e.symm y) (L u) (L v)=_
  conv_lhs=>rw[← z175 u,← z175 v]
  simp only[map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw[Finset.sum_comm];refine fSCg rfl fun i _ => fSCg rfl fun j _ => ?_
  change z17f j v*(z17f i u*z178 g e i j y)=_;ring
 exact d.trans k.symm
omit [IsManifold (MI n) cT M] in
private lemma z16e (g:LM n M) (e:OP M (Eu n)) (y u v:Eu n) :
 inner ℝ (z17d g e y u) v = inner ℝ (z17d g e y v) u:=by
 rw[z165,z165,g.symm]
omit [IsManifold (MI n) cT M] in
private lemma z13d (g:LM n M) {e:OP M (Eu n)}(he:e∈atlas (Eu n) M) :
 ContDiffOn ℝ cT (z17d g e) e.target :=
 ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>(g.smooth e he i j).smul contDiffOn_const
private lemma z144 (g:LM n M) {e:OP M (Eu n)}(q:e∈atlas (Eu n) M) {y:Eu n}(o:y∈e.target) :
 Injective (z17d g e y):=by
 intro d i h
 suffices p:d - i=0 from sub_eq_zero.mp p
 have r:z17d g e y (d - i)=0:=by rw[map_sub,h,sub_self]
 have u:mfd n e.symm y (d - i)=0:=by
  refine z17b g (e.symm y) fun w=>?_
  let v:Eu n:=mfd n e (e.symm y) w
  have z:(mfd n e.symm y v:Eu n)=(w:Eu n):=by
   have h1:=z116 e q (e.map_target o) w;rwa[e.right_inv o] at h1
  have j:mfd n e.symm y v=w:=z;rw[← j,← z165,r,inner_zero_left]
 have k:=z121 e q o (d - i);rw[u,map_zero] at k;exact k.symm
private lemma z162 (g:LM n M) {e:OP M (Eu n)}(j:e∈atlas (Eu n) M) {y:Eu n}(k:y∈e.target){d i:Eu n}
 (h:∀ w:Eu n,inner ℝ (z17d g e y d) w = inner ℝ (z17d g e y i) w) :
 d = i:=by
 refine z144 g j k ?_
 apply ext_inner_right ℝ
 exact h
private lemma z125 (g:LM n M) {e:OP M (Eu n)}(i:e∈atlas (Eu n) M) {y:Eu n}(j:y∈e.target) :
 (z17d g e y).IsInvertible:=by
 obtain⟨eqv,d⟩:=z15d (z17d g e y) (z144 g i j);exact⟨eqv,d⟩
private lemma z130 (g:LM n M) {e:OP M (Eu n)}(i:e∈atlas (Eu n) M) {y:Eu n}(j:y∈e.target) (v:Eu n) :
 z17d g e y ((z17d g e y).inverse v)=v:=by
 obtain⟨eqv,d⟩:=z125 g i j;rw[← d,ContinuousLinearMap.inverse_equiv];exact eqv.apply_symm_apply v
private lemma z114 (g:LM n M) {e:OP M (Eu n)}(d:e∈atlas (Eu n) M) :
 ContDiffOn ℝ cT (fun y=>(z17d g e y).inverse) e.target:=by
 intro y i
 exact((z125 g d i).contDiffAt_map_inverse.comp y
  ((z13d g d).contDiffAt (e.open_target.mem_nhds i))).contDiffWithinAt
private def z187 (g:LM n M) (e:OP M (Eu n)) (y z u v:Eu n):ℝ :=
 inner ℝ (fderiv ℝ (z17d g e) y z u) v
omit [IsManifold (MI n) cT M] in
private def z176 (g:LM n M) (e:OP M (Eu n)) (y u v:Eu n):Eu n :=
 fderiv ℝ (z17d g e) y u v+fderiv ℝ (z17d g e) y v u -
  ∑ k:Fin n,inner ℝ (fderiv ℝ (z17d g e) y (z17c k) u) v•z17c k
omit [IsManifold (MI n) cT M] in
private lemma z157 (g:LM n M) (e:OP M (Eu n)) (y u v w:Eu n) : inner ℝ (z176 g e y u v) w =
  z187 g e y u v w+z187 g e y v u w - z187 g e y w u v:=by
 have d:inner ℝ
  (∑ k:Fin n,inner ℝ (fderiv ℝ (z17d g e) y (z17c k) u) v•z17c k) w =
  z187 g e y w u v:=by
  have i:inner ℝ
   (∑ k:Fin n,inner ℝ (fderiv ℝ (z17d g e) y (z17c k) u) v•z17c k) w =
   ∑ k:Fin n,inner ℝ (fderiv ℝ (z17d g e) y (z17c k) u) v*z17f k w:=by
   simp only[sum_inner,inner_smul_left,RCLike.conj_to_real]
   refine fSCg rfl fun k _ => by
    rw[real_inner_comm w (z17c k),z167]
  have j:z187 g e y w u v =
   ∑ k:Fin n,inner ℝ (fderiv ℝ (z17d g e) y (z17c k) u) v*z17f k w:=by
   rw[z187]
   conv_lhs=>rw[← z175 w]
   simp only[map_sum,map_smul,FunLike.coe_sum,FunLike.coe_smul,Finset.sum_apply,Pi.smul_apply,
    sum_inner,inner_smul_left,RCLike.conj_to_real]
   exact fSCg rfl fun k _ => mul_comm _ _
  exact i.trans j.symm
 simp only[z176,inner_sub_left,inner_add_left,d,z187]
private def z172 (g:LM n M) (e:OP M (Eu n)) (y u v:Eu n):Eu n :=
 (2⁻¹:ℝ)•(z17d g e y).inverse (z176 g e y u v)
private lemma z149 (g:LM n M) {e:OP M (Eu n)}(d:e∈atlas (Eu n) M)
 {y:Eu n}(i:y∈e.target) (u v w:Eu n) :
 2 * inner ℝ (z17d g e y (z172 g e y u v)) w =
  z187 g e y u v w+z187 g e y v u w - z187 g e y w u v:=by
 rw[z172,map_smul,z130 g d i,inner_smul_left,RCLike.conj_to_real,z157];ring
omit [IsManifold (MI n) cT M] in
private lemma z128 (g:LM n M) (e:OP M (Eu n)) (y:Eu n) (c:ℝ) (u v:Eu n) :
 z172 g e y (c•u) v=c•z172 g e y u v:=by
 have d:z176 g e y (c•u) v=c•z176 g e y u v:=by
  simp only[z176,map_smul,FunLike.coe_smul,Pi.smul_apply,
   inner_smul_left,RCLike.conj_to_real,mul_smul,← Finset.smul_sum,smul_sub,smul_add]
 rw[z172,d,map_smul,smul_comm,← z172]
omit [IsManifold (MI n) cT M] in
private lemma z11f (g:LM n M) (e:OP M (Eu n)) (y:Eu n) (c:ℝ) (u v:Eu n) :
 z172 g e y u (c•v)=c•z172 g e y u v:=by
 have d:z176 g e y u (c•v)=c•z176 g e y u v:=by
  simp only[z176,map_smul,FunLike.coe_smul,Pi.smul_apply,inner_smul_right,
   mul_smul,← Finset.smul_sum,smul_sub,smul_add]
 rw[z172,d,map_smul,smul_comm,← z172]
private lemma z11e (g:LM n M) {e:OP M (Eu n)}(he:e∈atlas (Eu n) M) : ContDiffOn ℝ cT
  (fun p:Eu n × (Eu n × Eu n)=>z172 g e p.1 p.2.1 p.2.2)
  (e.target×ˢuniv):=by
 let S:Set (Eu n × (Eu n × Eu n)):=e.target×ˢuniv
 have j:ContDiffOn ℝ cT (fderiv ℝ (z17d g e)) e.target :=
  (z13d g he).fderiv_of_isOpen e.open_target (by simp)
 have d:ContDiffOn ℝ cT
  (fun p:Eu n × (Eu n × Eu n)=>fderiv ℝ (z17d g e) p.1) S :=
  j.comp contDiff_fst.contDiffOn (fun _ hp=>hp.1)
 have o:ContDiffOn ℝ cT (fun p:Eu n × (Eu n × Eu n)=>p.2.1) S :=
  (contDiff_fst.comp contDiff_snd).contDiffOn
 have q:ContDiffOn ℝ cT (fun p:Eu n × (Eu n × Eu n)=>p.2.2) S :=
  (contDiff_snd.comp contDiff_snd).contDiffOn
 have r:ContDiffOn ℝ cT
  (fun p:Eu n × (Eu n × Eu n)=>fderiv ℝ (z17d g e) p.1 p.2.1 p.2.2) S :=
  (d.clm_apply o).clm_apply q
 have u:ContDiffOn ℝ cT
  (fun p:Eu n × (Eu n × Eu n)=>fderiv ℝ (z17d g e) p.1 p.2.2 p.2.1) S :=
  (d.clm_apply q).clm_apply o
 have z:ContDiffOn ℝ cT (fun p:Eu n × (Eu n × Eu n) =>
  ∑ k:Fin n,inner ℝ (fderiv ℝ (z17d g e) p.1 (z17c k) p.2.1) p.2.2 •
   z17c k) S :=
  ContDiffOn.sum fun k _ =>
   (z12a ((d.clm_apply contDiffOn_const).clm_apply o) q).smul contDiffOn_const
 have hk:ContDiffOn ℝ cT
  (fun p:Eu n × (Eu n × Eu n)=>z176 g e p.1 p.2.1 p.2.2) S :=
  (r.add u).sub z
 have i:ContDiffOn ℝ cT
  (fun p:Eu n × (Eu n × Eu n)=>(z17d g e p.1).inverse) S :=
  (z114 g he).comp contDiff_fst.contDiffOn (fun _ hp=>hp.1)
 exact(i.clm_apply hk).const_smul (2⁻¹:ℝ)
private def z186 (φ : M→M) (e₁ e₂:OP M (Eu n)) : Eu n→Eu n := e₂∘φ∘e₁.symm
private def z185 (φ : M→M) (e₁ e₂:OP M (Eu n)) : Set (Eu n) := e₁.target∩(φ∘e₁.symm) ⁻¹' e₂.source
omit [ChartedSpace (Eu n) M][IsManifold (MI n) cT M] in
private lemma z16a {φ : M→M}(hφ : Continuous φ) (e₁ e₂:OP M (Eu n)) : IsOpen (z185 φ e₁ e₂) :=
 e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target
  (e₂.open_source.preimage hφ)
private lemma z14e {φ : M→M} (hφ : CMD n φ) {d e:OP M (Eu n)}
 (i:d∈atlas (Eu n) M) (j:e∈atlas (Eu n) M)
 {y:Eu n}(k:y∈z185 φ d e) :
 CA (z186 φ d e) y:=by
 have o:CMA n (e∘φ∘d.symm) y :=
  (z150 e j k.2).comp y
   ((hφ (d.symm y)).comp y (z11b d i k.1))
 exact contMDiffAt_iff_contDiffAt.mp o
private lemma z12e {g:LM n M} (φ : LI g) {d e:OP M (Eu n)}
 (o:d∈atlas (Eu n) M) (j:e∈atlas (Eu n) M)
 {y:Eu n}(q:y∈z185 φ.toFun d e) (u v:Eu n) :
 inner ℝ (z17d g e (z186 φ.toFun d e y) (fderiv ℝ (z186 φ.toFun d e) y u))
  (fderiv ℝ (z186 φ.toFun d e) y v) =
  inner ℝ (z17d g d y u) v:=by
 have k:=(z150 e j q.2).mdifferentiableAt z174
 have hdφ:=(φ.smooth_toFun (d.symm y)).mdifferentiableAt z174
 have i:=(z11b d o q.1).mdifferentiableAt z174
 have p:∀ w:Eu n,
  (mfd n e.symm (z186 φ.toFun d e y) (fderiv ℝ (z186 φ.toFun d e) y w):Eu n) =
   (mfd n φ.toFun (d.symm y)
    (mfd n d.symm y w):Eu n):=by
  intro w;rw[← mfderiv_eq_fderiv];have r:=mfderiv_comp y k (hdφ.comp y i)
  rw[mfderiv_comp y hdφ i] at r
  exact(congrArg (fun L=>(mfd n e.symm (e (φ.toFun (d.symm y))) (L w):Eu n)) r).trans (by
   exact z116 e j q.2 _)
 rw[z165,z165]
 exact(z177 g (e.left_inv q.2) (p u) (p v)).trans
  (φ.pullback_eq (d.symm y) _ _)
private lemma z11d {g:LM n M} (φ : LI g) {e d:OP M (Eu n)}
 (i:e∈atlas (Eu n) M) (j:d∈atlas (Eu n) M)
 {y:Eu n}(k:y∈z185 φ.toFun e d) :
 (fderiv ℝ (z186 φ.invFun d e) (z186 φ.toFun e d y)).comp
  (fderiv ℝ (z186 φ.toFun e d) y) =
  ContinuousLinearMap.id ℝ (Eu n):=by
 have o:z186 φ.toFun e d y∈z185 φ.invFun d e:=by
  have h2:φ.toFun (e.symm y)∈d.source:=k.2;refine⟨d.map_source h2,?_⟩
  show φ.invFun (d.symm (d (φ.toFun (e.symm y))))∈e.source
  rw[d.left_inv h2,φ.left_inv];exact e.map_target k.1
 have p:=(z14e φ.smooth_toFun i j k).differentiableAt z174
 have q:=(z14e φ.smooth_invFun j i o).differentiableAt z174;rw[← fderiv_comp y q p]
 have r:(z186 φ.invFun d e∘z186 φ.toFun e d)=ᶠ[nhds y] id:=by
  filter_upwards[(z16a φ.smooth_toFun.continuous e d).mem_nhds k] with z hz
  have u:φ.toFun (e.symm z)∈d.source:=hz.2
  show e (φ.invFun (d.symm (d (φ.toFun (e.symm z)))))=z
  rw[d.left_inv u,φ.left_inv,e.right_inv hz.1]
 rw[r.fderiv_eq];exact fderiv_fun_id
private lemma z112 {g:LM n M} (φ : LI g) {d e:OP M (Eu n)}
 (j:d∈atlas (Eu n) M) (k:e∈atlas (Eu n) M)
 {y:Eu n}(u:y∈z185 φ.toFun d e) :
 Surjective (fderiv ℝ (z186 φ.toFun d e) y):=by
 have i:=z11d φ j k u
 have o:Injective (fderiv ℝ (z186 φ.toFun d e) y):=fun a b p=>by
  have q:=dCF i a;have r:=dCF i b
  simp only[ContinuousLinearMap.coe_comp,Function.comp_apply,cIA] at q r;rw[← q,← r,p]
 exact LinearMap.injective_iff_surjective.mp o
private lemma z156 {g:LM n M} (φ : LI g) {e d:OP M (Eu n)}
 (i:e∈atlas (Eu n) M) (j:d∈atlas (Eu n) M)
 {y:Eu n}(q:y∈z185 φ.toFun e d) (z u v:Eu n) :
 z187 g e y z u v =
  z187 g d (z186 φ.toFun e d y) (fderiv ℝ (z186 φ.toFun e d) y z)
   (fderiv ℝ (z186 φ.toFun e d) y u) (fderiv ℝ (z186 φ.toFun e d) y v) +
  inner ℝ (z17d g d (z186 φ.toFun e d y) (fderiv ℝ (fderiv ℝ (z186 φ.toFun e d)) y z u))
   (fderiv ℝ (z186 φ.toFun e d) y v) +
  inner ℝ (z17d g d (z186 φ.toFun e d y) (fderiv ℝ (z186 φ.toFun e d) y u))
   (fderiv ℝ (fderiv ℝ (z186 φ.toFun e d)) y z v):=by
 let f:=z186 φ.toFun e d;have hf:CA f y:=z14e φ.smooth_toFun i j q
 have r:f y∈d.target:=d.map_source q.2
 have ad:HasFDerivAt f (fderiv ℝ f y) y :=
  (hf.differentiableAt z174).hasFDerivAt
 have k:HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
  ((z124 hf).differentiableAt z174).hasFDerivAt
 have ae:HasFDerivAt (z17d g e) (fderiv ℝ (z17d g e) y) y :=
  (((z13d g i).differentiableOn z174 y q.1).differentiableAt
   (e.open_target.mem_nhds q.1)).hasFDerivAt
 have af:HasFDerivAt (z17d g d) (fderiv ℝ (z17d g d) (f y)) (f y) :=
  (((z13d g j).differentiableOn z174 (f y) r).differentiableAt
   (d.open_target.mem_nhds r)).hasFDerivAt
 have ag:HasFDerivAt (fun x=>fderiv ℝ f x u)
  ((ContinuousLinearMap.apply ℝ (Eu n) u).comp (fderiv ℝ (fderiv ℝ f) y)) y :=
  (ContinuousLinearMap.apply ℝ (Eu n) u).hasFDerivAt.comp y k
 have ah:HasFDerivAt (fun x=>fderiv ℝ f x v)
  ((ContinuousLinearMap.apply ℝ (Eu n) v).comp (fderiv ℝ (fderiv ℝ f) y)) y :=
  (ContinuousLinearMap.apply ℝ (Eu n) v).hasFDerivAt.comp y k
 have ai:HasFDerivAt (fun x=>z17d g d (f x))
  ((fderiv ℝ (z17d g d) (f y)).comp (fderiv ℝ f y)) y :=
  af.comp y ad
 have aa:=ai.clm_apply ag;obtain⟨Llhs,ab,o⟩:=z113 aa ah z
 have ac:HasFDerivAt (fun x => inner ℝ v (z17d g e x u))
  ((innerSL ℝ v).comp ((ContinuousLinearMap.apply ℝ (Eu n) u).comp (fderiv ℝ (z17d g e) y))) y :=
  (innerSL ℝ v).hasFDerivAt.comp y
   ((ContinuousLinearMap.apply ℝ (Eu n) u).hasFDerivAt.comp y ae)
 have aj:(fun x => inner ℝ (z17d g d (f x) (fderiv ℝ f x u)) (fderiv ℝ f x v))
  =ᶠ[nhds y](fun x => inner ℝ v (z17d g e x u)):=by
  filter_upwards[(z16a φ.smooth_toFun.continuous e d).mem_nhds q] with x hx
  rw[real_inner_comm _ v];exact z12e φ i j hx u v
 have p:=dCF ((ab.congr_of_eventuallyEq aj.symm).unique ac) z;rw[o] at p
 simp only[ContinuousLinearMap.coe_comp,Function.comp_apply,
  ContinuousLinearMap.apply_apply,innerSL_apply_apply,
  add_apply,ContinuousLinearMap.flip_apply,inner_add_left] at p
 have ak:inner ℝ v (fderiv ℝ (z17d g e) y z u) =
  inner ℝ (fderiv ℝ (z17d g e) y z u) v:=real_inner_comm _ _
 dsimp only[z187,f] at p ak ⊢;linarith
private lemma z117 {g:LM n M} (φ : LI g) {e d:OP M (Eu n)}
 (j:e∈atlas (Eu n) M) (i:d∈atlas (Eu n) M)
 {y:Eu n}(o:y∈z185 φ.toFun e d) (u v:Eu n) :
 fderiv ℝ (z186 φ.toFun e d) y (z172 g e y u v) =
  z172 g d (z186 φ.toFun e d y)
   (fderiv ℝ (z186 φ.toFun e d) y u)
   (fderiv ℝ (z186 φ.toFun e d) y v) +
  fderiv ℝ (fderiv ℝ (z186 φ.toFun e d)) y u v:=by
 let f:=z186 φ.toFun e d;have p:f y∈d.target:=d.map_source o.2
 have k:∀ a b:Eu n,
  fderiv ℝ (fderiv ℝ f) y a b=fderiv ℝ (fderiv ℝ f) y b a:=fun a b =>
  ((z14e φ.smooth_toFun j i o).isSymmSndFDerivAt
   (by rw[minSmoothness_of_isRCLikeNormedField];exact WithTop.coe_le_coe.mpr le_top)).eq a b
 refine z162 g i p fun w'=>?_
 obtain⟨w,rfl⟩:=z112 φ j i o w'
 suffices q:2 * inner ℝ (z17d g d (f y) (fderiv ℝ f y (z172 g e y u v))) (fderiv ℝ f y w) =
  2 * inner ℝ (z17d g d (f y) (z172 g d (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) +
    fderiv ℝ (fderiv ℝ f) y u v)) (fderiv ℝ f y w) by linarith
 rw[z12e φ j i o (z172 g e y u v) w,z149 g j o.1 u v w,map_add,inner_add_left,mul_add,
  z149 g i p (fderiv ℝ f y u) (fderiv ℝ f y v) (fderiv ℝ f y w)]
 have h1:=z156 φ j i o u v w;have q:=z156 φ j i o v u w;have h3:=z156 φ j i o w u v
 change z187 g e y u v w=_ at h1;change z187 g e y v u w=_ at q;change z187 g e y w u v=_ at h3
 rw[h1,q,h3];have r:fderiv ℝ (fderiv ℝ f) y v u=fderiv ℝ (fderiv ℝ f) y u v:=k v u
 have z:fderiv ℝ (fderiv ℝ f) y w u=fderiv ℝ (fderiv ℝ f) y u w:=k w u
 have aa:fderiv ℝ (fderiv ℝ f) y w v=fderiv ℝ (fderiv ℝ f) y v w:=k w v
 have ae:=z16e g d (f y) (fderiv ℝ f y v) (fderiv ℝ (fderiv ℝ f) y u w)
 have af:=z16e g d (f y) (fderiv ℝ f y u) (fderiv ℝ (fderiv ℝ f) y v w);rw[r,z,aa];linarith
private def z184 (g:LM n M) (e:OP M (Eu n)) (p:Eu n × Eu n):Eu n × Eu n :=
 (p.2,-z172 g e p.1 p.2 p.2)
private lemma z14d (g:LM n M) {e:OP M (Eu n)}(d:e∈atlas (Eu n) M) :
 ContDiffOn ℝ cT (z184 g e) (e.target×ˢuniv):=by
 refine contDiff_snd.contDiffOn.prodMk ?_
 refine((z11e g d).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_snd)).contDiffOn
  (fun _ hp=>⟨hp.1,trivial⟩)).neg
private def z173 (g:LM n M) (e:OP M (Eu n)) (γ γ':ℝ → Eu n) (a b:ℝ):Prop :=
 (∀ t∈Icc a b,γ t∈e.target) ∧
 (∀ t∈Icc a b,HDW γ (γ' t) (Icc a b) t) ∧
 (∀ t∈Icc a b,HDW γ' (-z172 g e (γ t) (γ' t) (γ' t)) (Icc a b) t)
private lemma z146 {g:LM n M} (φ : LI g) {e d:OP M (Eu n)}
 (i:e∈atlas (Eu n) M) (j:d∈atlas (Eu n) M)
 {γ γ':ℝ → Eu n}{a b:ℝ}
 (hγ : z173 g e γ γ' a b)
 (p:∀ t∈Icc a b,φ.toFun (e.symm (γ t))∈d.source) :
 z173 g d (z186 φ.toFun e d∘γ)
  (fun t=>fderiv ℝ (z186 φ.toFun e d) (γ t) (γ' t)) a b:=by
 let f:=z186 φ.toFun e d
 have o:∀ t∈Icc a b,γ t∈z185 φ.toFun e d :=
  fun t k=>⟨hγ.1 t k,p t k⟩
 refine⟨fun t k=>d.map_source (p t k),?_,?_⟩
 · intro t k
   have q:HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
    ((z14e φ.smooth_toFun i j (o t k)).differentiableAt z174).hasFDerivAt
   exact q.comp_hasDerivWithinAt t (hγ.2.1 t k)
 · intro t k
   have z:CA f (γ t) :=
    z14e φ.smooth_toFun i j (o t k)
   have r:HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (γ t)) (γ t) :=
    ((z124 z).differentiableAt z174).hasFDerivAt
   have qγ : HDW (fun s=>fderiv ℝ f (γ s))
    (fderiv ℝ (fderiv ℝ f) (γ t) (γ' t)) (Icc a b) t :=
    r.comp_hasDerivWithinAt t (hγ.2.1 t k)
   have hd:=qγ.clm_apply (hγ.2.2 t k)
   have u : -z172 g d ((f∘γ) t) (fderiv ℝ f (γ t) (γ' t))
    (fderiv ℝ f (γ t) (γ' t)) =
    fderiv ℝ (fderiv ℝ f) (γ t) (γ' t) (γ' t) +
     fderiv ℝ f (γ t) (-z172 g e (γ t) (γ' t) (γ' t)):=by
    rw[map_neg,z117 φ i j (o t k) (γ' t) (γ' t)];dsimp only[Function.comp_apply,f];abel
   rwa[u]
private lemma z159 [T2Space M](g:LM n M) {e:OP M (Eu n)}(he:e∈atlas (Eu n) M)
 {γ₁ γ₁' γ₂ γ₂':ℝ → Eu n}{a b o:ℝ}
 (ap:o∈Icc a b)
 (r:z173 g e γ₁ γ₁' a b) (ac:z173 g e γ₂ γ₂' a b)
 (h0:γ₁ o=γ₂ o) (aE:γ₁' o=γ₂' o) :
 ∀ t∈Icc a b,γ₁ t=γ₂ t∧γ₁' t=γ₂' t:=by
 let _ : T2Space M := inferInstance;let α₁:ℝ → Eu n × Eu n:=fun t=>(γ₁ t,γ₁' t)
 let α₂:ℝ → Eu n × Eu n:=fun t=>(γ₂ t,γ₂' t)
 have p:ContinuousOn α₁ (Icc a b):=fun t ht =>
  (r.2.1 t ht).continuousWithinAt.prodMk (r.2.2 t ht).continuousWithinAt
 have q:ContinuousOn α₂ (Icc a b):=fun t ht =>
  (ac.2.1 t ht).continuousWithinAt.prodMk (ac.2.2 t ht).continuousWithinAt
 have af:∀ t∈Icc a b,
  HDW α₁ (z184 g e (α₁ t)) (Icc a b) t :=
  fun t ht=>(r.2.1 t ht).prodMk (r.2.2 t ht)
 have ag:∀ t∈Icc a b,
  HDW α₂ (z184 g e (α₂ t)) (Icc a b) t :=
  fun t ht=>(ac.2.1 t ht).prodMk (ac.2.2 t ht)
 have aw:∀ s∈Icc a b,α₁ s=α₂ s →
  ∃ ρ > 0,∀ u∈Icc a b,|u - s|≤ρ → α₁ u=α₂ u:=by
  intro s hs ah;have ay:α₁ s∈e.target×ˢ(univ:Set (Eu n)):=⟨r.1 s hs,trivial⟩
  have ab:IsOpen (e.target×ˢ(univ:Set (Eu n))) :=
   e.open_target.prod isOpen_univ
  obtain⟨R,hR,aF⟩:=Metric.isOpen_iff.mp ab (α₁ s) ay;let S:=cb (α₁ s) (R/2)
  have aq:S⊆e.target×ˢuniv :=
   (cSB (hLS hR)).trans aF
  obtain⟨K,hK⟩:=z12f ab (kCB _ _) aq
   (z14d g he)
  have ao:LipschitzOnWith K (z184 g e) S :=
   (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z hz=>((z14d g he).differentiableOn z174 z (aq hz)
     |>.differentiableAt (ab.mem_nhds (aq hz))))
    (fun z hz=>hK z hz)
  have ai:ball (α₁ s) (R/2)∈nhds (α₁ s) :=
   bMN _ (hPs hR)
  have am:ball (α₁ s) (R/2)∈nhds (α₂ s):=ah▸ai
  obtain⟨δ₁,hδ₁,hsub₁⟩:=Metric.mem_nhdsWithin_iff.mp (p s hs ai)
  obtain⟨δ₂,hδ₂,hsub₂⟩:=Metric.mem_nhdsWithin_iff.mp (q s hs am);let ρ : ℝ:=min δ₁ δ₂/2
  have hρ : 0<ρ:=hPs (lt_min hδ₁ hδ₂);refine⟨ρ,hρ,fun u hu az=>?_⟩;let lo:=max a (s - ρ)
  let hi:=min b (s+ρ);have j:lo≤s:=max_le hs.1 (by linarith)
  have k:s≤hi := le_min hs.2 (by linarith)
  have i:Icc lo hi⊆Icc a b :=
   fun w d=>⟨(le_max_left _ _).trans d.1,d.2.trans (min_le_left _ _)⟩
  have aj:∀ w∈Icc lo hi,α₁ w ∈ S:=fun w d=>by
   refine bSC (hsub₁ ⟨?_,i d⟩)
   rw[mem_ball,Real.dist_eq];have h1:s - ρ≤w:=(le_max_right _ _).trans d.1
   have h2:w≤s+ρ:=d.2.trans (min_le_right _ _);rw[abs_lt]
   have hρ1:ρ < δ₁:=(hLS (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _);constructor <;> linarith
  have ak:∀ w∈Icc lo hi,α₂ w ∈ S:=fun w d=>by
   refine bSC (hsub₂ ⟨?_,i d⟩)
   rw[mem_ball,Real.dist_eq];have h1:s - ρ≤w:=(le_max_right _ _).trans d.1
   have h2:w≤s+ρ:=d.2.trans (min_le_right _ _);rw[abs_lt]
   have hρ2:ρ < δ₂:=(hLS (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _);constructor <;> linarith
  rcases le_total s u with hsu | hus'
  · have av:u∈Icc s hi :=
     ⟨hsu,le_min hu.2 (by linarith [(abs_le.mp az).2])⟩
    have ad:∀(α : ℝ → Eu n × Eu n),
     (∀ w∈Icc a b,HDW α (z184 g e (α w)) (Icc a b) w) →
     ∀ w∈Ico s hi,HDW α (z184 g e (α w)) (Set.Ici w) w :=
     fun α hd w d =>
      (hd w (i ⟨j.trans d.1,d.2.le⟩)).mono_of_mem_nhdsWithin
       (mem_nhdsWithin.mpr ⟨Set.Iio hi,isOpen_Iio,d.2,
        fun v hv => i ⟨j.trans (d.1.trans hv.2),hv.1.le⟩⟩)
    exact ODE_solution_unique_of_mem_Icc_right (v:=fun _ => z184 g e)
     (s:=fun _ => S) (fun _ _ => ao)
     (p.mono (fun w d => i ⟨j.trans d.1,d.2⟩))
     (ad α₁ af) (fun w d=>aj w ⟨j.trans d.1,d.2.le⟩)
     (q.mono (fun w d => i ⟨j.trans d.1,d.2⟩))
     (ad α₂ ag) (fun w d=>ak w ⟨j.trans d.1,d.2.le⟩)
     ah av
  · have av:u∈Icc lo s :=
     ⟨max_le hu.1 (by linarith [(abs_le.mp az).1]),hus'⟩
    have al:∀(α : ℝ → Eu n × Eu n),
     (∀ w∈Icc a b,HDW α (z184 g e (α w)) (Icc a b) w) →
     ∀ w∈Ioc lo s,HDW α (z184 g e (α w)) (Set.Iic w) w :=
     fun α hd w d =>
      (hd w (i ⟨d.1.le,d.2.trans k⟩)).mono_of_mem_nhdsWithin
       (mem_nhdsWithin.mpr ⟨Set.Ioi lo,isOpen_Ioi,d.1,
        fun v hv => i ⟨hv.1.le,(Set.mem_Iic.mp hv.2).trans (d.2.trans k)⟩⟩)
    exact ODE_solution_unique_of_mem_Icc_left (v:=fun _ => z184 g e)
     (s:=fun _ => S) (fun _ _ => ao)
     (p.mono (fun w d => i ⟨d.1,d.2.trans k⟩))
     (al α₁ af) (fun w d=>aj w ⟨d.1.le,d.2.trans k⟩)
     (q.mono (fun w d => i ⟨d.1,d.2.trans k⟩))
     (al α₂ ag) (fun w d=>ak w ⟨d.1.le,d.2.trans k⟩)
     ah av
 let J:Set (Icc a b):={t | α₁ t.1=α₂ t.1}
 have an:IsOpen J:=by
  rw[oIf];intro t ht;obtain⟨ρ,hρ,hρeq⟩:=aw t.1 t.2 ht;refine⟨ρ,hρ,fun u hu=>hρeq u.1 u.2 ?_⟩
  have:dist u.1 t.1<ρ:=hu;rw[Real.dist_eq] at this;exact this.le
 have ae:IsClosed J :=
  isClosed_eq p.domRestrict q.domRestrict
 have:PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace pIc
 have aB:=IsClopen.eq_univ ⟨ae,an⟩ ⟨⟨o,ap⟩,Prod.ext h0 aE⟩;intro t ht
 have hm:(⟨t,ht⟩:Icc a b)∈J:=aB.symm ▸ Set.mem_univ _;exact Prod.mk.inj hm
private lemma z136 [T2Space M] {g:LM n M} (φ : LI g) {e d:OP M (Eu n)}
 (r:e∈atlas (Eu n) M) (k:d∈atlas (Eu n) M)
 {γ γ' η η':ℝ → Eu n}
 (hγ : z173 g e γ γ' 0 1) (hη : z173 g d η η' 0 1)
 (h0:φ.toFun (e.symm (γ 0))=d.symm (η 0))
 (an:fderiv ℝ (z186 φ.toFun e d) (γ 0) (γ' 0)=η' 0) :
 ∀ t∈Icc (0:ℝ) 1,
  φ.toFun (e.symm (γ t))=d.symm (η t) ∧
   fderiv ℝ (z186 φ.toFun e d) (γ t) (γ' t)=η' t:=by
 let f:=z186 φ.toFun e d
 let J:Set (Icc (0:ℝ) 1) :=
  {t | φ.toFun (e.symm (γ t.1))=d.symm (η t.1) ∧ fderiv ℝ f (γ t.1) (γ' t.1)=η' t.1}
 have hγc:ContinuousOn γ (Icc 0 1):=fun t ht=>(hγ.2.1 t ht).continuousWithinAt
 have hγ'c:ContinuousOn γ' (Icc 0 1):=fun t ht=>(hγ.2.2 t ht).continuousWithinAt
 have hηc:ContinuousOn η (Icc 0 1):=fun t ht=>(hη.2.1 t ht).continuousWithinAt
 have hη'c:ContinuousOn η' (Icc 0 1):=fun t ht=>(hη.2.2 t ht).continuousWithinAt
 have hφγc:ContinuousOn (fun t=>φ.toFun (e.symm (γ t))) (Icc 0 1) :=
  φ.smooth_toFun.continuous.comp_continuousOn
   (e.continuousOn_invFun.comp hγc hγ.1)
 have ab:IsOpen J:=by
  rw[oIf];rintro⟨s,q⟩ ⟨o,ag⟩
  have ai:φ.toFun (e.symm (γ s))∈d.source:=by
   rw[o];exact d.map_target (hη.1 s q)
  obtain⟨δ,hδ,j⟩:=Metric.mem_nhdsWithin_iff.mp
   (hφγc s q (d.open_source.mem_nhds ai))
  let ρ:=δ / 2;have hρ : 0<ρ:=hPs hδ;let a:=max (0:ℝ) (s - ρ);let b:=min (1:ℝ) (s+ρ)
  have z:Icc a b⊆Icc 0 1 :=
   fun u i=>⟨(le_max_left _ _).trans i.1,i.2.trans (min_le_left _ _)⟩
  have ad:∀ u∈Icc a b,φ.toFun (e.symm (γ u))∈d.source:=by
   intro u i;refine j ⟨?_,z i⟩;rw[mem_ball,Real.dist_eq,abs_lt]
   have h1:s - ρ≤u:=(le_max_right _ _).trans i.1;have h2:u≤s+ρ := i.2.trans (min_le_right _ _)
   have hρδ : ρ < δ:=hLS hδ;constructor <;> linarith
  have hγsub:z173 g e γ γ' a b :=
   ⟨fun u i=>hγ.1 u (z i),fun u i=>(hγ.2.1 u (z i)).mono z,fun u i=>(hγ.2.2 u (z i)).mono z⟩
  have hηsub:z173 g d η η' a b :=
   ⟨fun u i=>hη.1 u (z i),fun u i=>(hη.2.1 u (z i)).mono z,fun u i=>(hη.2.2 u (z i)).mono z⟩
  have hfγ:=z146 φ r k hγsub ad
  have aj:s∈Icc a b:=⟨max_le q.1 (by linarith),le_min q.2 (by linarith)⟩
  have ao:(f∘γ) s=η s:=by
   simp only[Function.comp_apply,f,z186,o,d.right_inv (hη.1 s q)]
  have ap:=z159 g k aj hfγ hηsub ao ag;refine⟨ρ,hρ,fun ⟨u,i⟩ ac=>?_⟩
  have ae : |u - s| < ρ:=by rwa[← Real.dist_eq]
  have af:u∈Icc a b :=
   ⟨max_le i.1 (by linarith [(abs_lt.mp ae).1]),
    le_min i.2 (by linarith [(abs_lt.mp ae).2])⟩
  obtain⟨h1,h2⟩:=ap u af;refine⟨?_,h2⟩;rw[← d.left_inv (ad u af),← h1]
  rfl
 have p:IsClosed J:=by
  rw[← isOpen_compl_iff,oIf];rintro⟨s,q⟩ hns
  by_cases o:φ.toFun (e.symm (γ s))=d.symm (η s)
  · have ag:fderiv ℝ f (γ s) (γ' s)≠η' s:=fun h=>hns ⟨o,h⟩
    have ak:γ s∈z185 φ.toFun e d:=by
     refine⟨hγ.1 s q,?_⟩
     show φ.toFun (e.symm (γ s))∈d.source
     rw[o];exact d.map_target (hη.1 s q)
    have al:CAt (fderiv ℝ f) (γ s) :=
     (z124 (z14e φ.smooth_toFun r k ak)).continuousAt
    have aq:ContinuousWithinAt
     (fun u=>fderiv ℝ f (γ u) (γ' u) - η' u) (Icc 0 1) s :=
     ((al.comp_continuousWithinAt (hγc s q)).clm_apply (hγ'c s q)).sub (hη'c s q)
    have ar:({0}ᶜ : Set (Eu n))∈nhds (fderiv ℝ f (γ s) (γ' s) - η' s) :=
     isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr ag)
    obtain⟨δ,hδ,j⟩:=Metric.mem_nhdsWithin_iff.mp (aq ar)
    exact⟨δ,hδ,fun ⟨u,i⟩ ac ah => j ⟨ac,i⟩ (sub_eq_zero.mpr ah.2)⟩
  · have au:ContinuousOn (fun u=>d.symm (η u)) (Icc 0 1) :=
     d.continuousOn_invFun.comp hηc hη.1
    have av:IsClosed {t:Icc (0:ℝ) 1 |
     φ.toFun (e.symm (γ t.1))=d.symm (η t.1)} :=
     isClosed_eq hφγc.domRestrict au.domRestrict
    obtain⟨δ,hδ,j⟩:=Metric.isOpen_iff.mp av.isOpen_compl ⟨s,q⟩ o;exact⟨δ,hδ,fun u ac ah=>j ac ah.1⟩
 have:PreconnectedSpace (Icc (0:ℝ) 1) :=
  Subtype.preconnectedSpace pIc
 have am:=IsClopen.eq_univ ⟨p,ab⟩
  ⟨⟨0,le_rfl,zLO⟩,h0,an⟩
 intro t ht;have hm:(⟨t,ht⟩:Icc (0:ℝ) 1)∈J:=am.symm ▸ Set.mem_univ _;exact hm
private structure z16c (g:LM n M)
 (e:OP M (Eu n)) (y₀:Eu n) where
 r₁:ℝ
 δ : ℝ
 Exp:Eu n→Eu n→Eu n
 Log:Eu n→Eu n→Eu n
 r₁_pos:0<r₁
 r₁_le_δ : r₁≤δ
 ball_sub:ball y₀ δ⊆e.target
 exp_mem:∀ x∈ball y₀ δ,∀ v∈cb (0:Eu n) δ,
  Exp x v∈e.target
 smooth_exp:ContDiffOn ℝ cT (uncurry Exp)
  (ball y₀ δ×ˢball (0:Eu n) (2*δ))
 smooth_log:ContDiffOn ℝ cT (uncurry Log)
  (ball y₀ r₁×ˢball y₀ r₁)
 exp_geod:∀ x∈ball y₀ δ,∀ v∈cb (0:Eu n) δ,
  ∃ γ':ℝ → Eu n,
   z173 g e (fun t=>Exp x (t•v)) γ' 0 1∧γ' 0=v
 exp_injOn:∀ x∈ball y₀ δ,
  InjOn (Exp x) (cb (0:Eu n) δ)
 exp_zero:∀ x∈ball y₀ δ,Exp x 0=x
 hasFDerivAt_exp_zero:∀ x∈ball y₀ δ,
  HasFDerivAt (Exp x) (ContinuousLinearMap.id ℝ (Eu n)) 0
 log_mem:∀ x∈ball y₀ r₁,∀ y∈ball y₀ r₁,
  Log x y∈ball (0:Eu n) δ
 exp_log:∀ x∈ball y₀ r₁,∀ y∈ball y₀ r₁,
  Exp x (Log x y)=y
 log_exp:∀ x∈ball y₀ δ,∀ v∈cb (0:Eu n) δ,
  Log x (Exp x v)=v
 log_self:∀ x∈ball y₀ r₁,Log x x=0
 hasFDerivAt_log_self:∀ x∈ball y₀ r₁,
  HasFDerivAt (Log x) (ContinuousLinearMap.id ℝ (Eu n)) x
omit [IsManifold (MI n) cT M] in
private lemma z168 (g:LM n M) (e:OP M (Eu n)){α : ℝ → Eu n × Eu n} {ε c:ℝ}(hε : 0<ε) (r : |c|≤ε)
 (hα : ∀ s∈Icc (-ε) ε,HDW α (z184 g e (α s)) (Icc (-ε) ε) s)
 (j:∀ s∈Icc (-ε) ε,(α s).1∈e.target) :
 let β : ℝ → Eu n × Eu n:=fun t=>((α (c*t)).1,c•(α (c*t)).2)
 ∀ t∈Icc (-1:ℝ) 1,
  (β t).1∈e.target ∧
   HDW β (z184 g e (β t)) (Icc (-1:ℝ) 1) t:=by
 intro β t ht
 have d:MapsTo (fun u:ℝ=>c*u) (Icc (-1:ℝ) 1) (Icc (-ε) ε):=by
  intro u z
  have k : |c*u|≤ε:=by
   rw[abs_mul]
   calc
    |c| * |u|≤|c| * 1 := mLL (abs_le.mpr z) (abs_nonneg c)
    _ = |c|:=mul_one _
    _ ≤ ε:=r
  exact abs_le.mp k
 have _ := hε;refine⟨j (c*t) (d ht),?_⟩
 have o:HDW (fun u:ℝ=>c*u) c (Icc (-1:ℝ) 1) t:=by
  simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
 have i:HDW (fun u=>α (c*u))
  (c•z184 g e (α (c*t))) (Icc (-1:ℝ) 1) t :=
  (hα (c*t) (d ht)).scomp t o d
 have h1:HDW (fun u=>(α (c*u)).1)
  (c•(α (c*t)).2) (Icc (-1:ℝ) 1) t :=
  (cF1 (Eu n) (Eu n)).hasFDerivAt.comp_hasDerivWithinAt t i
 have q:HDW (fun u=>c•(α (c*u)).2)
  (c•(c•-z172 g e (α (c*t)).1 (α (c*t)).2 (α (c*t)).2))
  (Icc (-1:ℝ) 1) t :=
  ((cF2 (Eu n) (Eu n)).hasFDerivAt.comp_hasDerivWithinAt t i).const_smul c
 have p:c•(c•-z172 g e (α (c*t)).1 (α (c*t)).2 (α (c*t)).2) =
  -z172 g e (α (c*t)).1 (c•(α (c*t)).2) (c•(α (c*t)).2):=by
  rw[z128,z11f,smul_neg,smul_neg]
 rw[p] at q;exact h1.prodMk q
omit [IsManifold (MI n) cT M] in
private lemma z138 {r ρ ε : ℝ}{i:Eu n} {g:LM n M} {e:OP M (Eu n)}
 {Φ : Eu n × Eu n→ℝ → Eu n × Eu n}{Exp:Eu n→Eu n→Eu n}
 (hρ : 0<ρ) (hε : 0<ε)
 (o:∀{a b:Eu n},a∈ball i r→b∈ball (0:Eu n) ρ → (a,ε⁻¹•b)∈ball (i,(0:Eu n)) r)
 (hΦ0:∀ q∈ball (i,(0:Eu n)) r,Φ q 0=q)
 (hΦd:∀ q∈ball (i,(0:Eu n)) r,∀ t∈Icc (-ε) ε,HDW (Φ q) (z184 g e (Φ q t)) (Icc (-ε) ε) t)
 (aa:ContDiffOn ℝ cT (uncurry Exp) (ball i r×ˢball 0 ρ))
 (ab:∀ x∈ball i r,∀ v∈ball (0:Eu n) ρ,∀ s∈Icc (-1:ℝ) 1,Exp x (s•v)=(Φ (x,ε⁻¹•v) (s*ε)).1)
 {x:Eu n}(hx:x∈ball i r) :
 HasFDerivAt (Exp x) (ContinuousLinearMap.id ℝ (Eu n)) 0:=by
 have p:DAt (Exp x) 0 :=
  (z1f (E:=Eu n) (F:=Eu n) (G:=Eu n) aa hx (mBS hρ)).differentiableAt z174
 suffices hfd:fderiv ℝ (Exp x) 0=ContinuousLinearMap.id ℝ (Eu n) by
  rw[← hfd];exact p.hasFDerivAt
 refine cEx fun w=>?_
 let c:ℝ:=‖w‖/ρ + 1
 have j:0<c:=by
  have:0≤‖w‖/ρ:=dNN (nNN w) hρ.le;dsimp only[c];linarith
 let v:Eu n:=c⁻¹•w
 have hv:v∈ball (0:Eu n) ρ :=
  z110 (E:=Eu n) (by
   rw[nSm,rNN (inv_nonneg.mpr j.le),inv_mul_lt_iff₀ j,← div_lt_iff₀ hρ]
   dsimp only[c];linarith)
 have hp:(x,ε⁻¹•v)∈ball (i,(0:Eu n)) r:=o hx hv
 have ad:HDA (fun s:ℝ=>Exp x (s•v)) (fderiv ℝ (Exp x) 0 v) 0:=by
  have ae:HDA (fun s:ℝ=>s•v) v 0:=by
   simpa using (hasDerivAt_id (0:ℝ)).smul_const v
  have af:HasFDerivAt (Exp x) (fderiv ℝ (Exp x) 0) ((0:ℝ)•v):=by
   rw[zero_smul];exact p.hasFDerivAt
  exact af.comp_hasDerivAt (0:ℝ) ae
 have ag:HDA (fun s:ℝ=>(Φ (x,ε⁻¹•v) (s*ε)).1) v 0:=by
  have hΦ0':HDA (Φ (x,ε⁻¹•v))
   (z184 g e (Φ (x,ε⁻¹•v) 0)) ((0:ℝ)*ε):=by
   rw[zero_mul];exact(hΦd _ hp 0 ⟨by linarith,hε.le⟩).hasDerivAt (Icc_mem_nhds (by linarith) hε)
  have u:HDA (fun s:ℝ=>s*ε) ε 0:=by
   simpa using (hasDerivAt_id (0:ℝ)).mul_const ε
  have hc:HDA (fun s:ℝ=>(Φ (x,ε⁻¹•v) (s*ε)).1)
   ((cF1 (Eu n) (Eu n)) (ε•z184 g e (Φ (x,ε⁻¹•v) 0))) 0 :=
   (cF1 (Eu n) (Eu n)).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) (hΦ0'.scomp (0:ℝ) u)
  have z:(cF1 (Eu n) (Eu n))
   (ε•z184 g e (Φ (x,ε⁻¹•v) 0))=v:=by
   rw[hΦ0 _ hp];change ε•(ε⁻¹•v)=v;rw[smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
  rwa[z] at hc
 have ah:(fun s:ℝ=>Exp x (s•v))=ᶠ[nhds (0:ℝ)]
  (fun s:ℝ=>(Φ (x,ε⁻¹•v) (s*ε)).1):=by
  filter_upwards[Icc_mem_nhds (by norm_num:(-1:ℝ)<0) zTO] with s hs
  exact ab x hx v hv s hs
 have k:fderiv ℝ (Exp x) 0 v=v:=(ad.congr_of_eventuallyEq ah.symm).unique ag
 have hw:w=c•v:=by simp only[v,smul_smul,mul_inv_cancel₀ j.ne',one_smul]
 rw[hw,map_smul,k,cIA]
omit [IsManifold (MI n) cT M] in
private lemma z11a {g:LM n M} {e:OP M (Eu n)}{α : ℝ → Eu n × Eu n}{ε : ℝ}(c:ℝ)
 (hε : 0<ε) (k : |c|≤ε)
 (o:∀ u∈Icc (-ε) ε,HDW α (z184 g e (α u)) (Icc (-ε) ε) u)
 (p:∀ u∈Icc (-ε) ε,(α u).1∈e.target) :
 z173 g e (fun u=>(α (c*u)).1) (fun u=>c•(α (c*u)).2) 0 1:=by
 have j:=z168 g e (c:=c) hε k o p
 have d:Icc (0:ℝ) 1⊆Icc (-1:ℝ) 1 :=
  fun u i=>⟨by linarith [i.1],i.2⟩
 refine⟨fun u i=>(j u (d i)).1,fun u i=>?_,fun u i=>?_⟩
 · have q:=((cF1 (Eu n) (Eu n)).hasFDerivAt.comp_hasDerivWithinAt
    u (j u (d i)).2).mono d
   exact q
 · have r:=((cF2 (Eu n) (Eu n)).hasFDerivAt.comp_hasDerivWithinAt
    u (j u (d i)).2).mono d
   exact r
private lemma z166 [T2Space M]{r ρ ε : ℝ}{i:Eu n} {g:LM n M} {e:OP M (Eu n)}(he:e∈atlas (Eu n) M)
 {Φ : Eu n × Eu n→ℝ → Eu n × Eu n}(hε : 0<ε)
 (p:∀{a b:Eu n},a∈ball i r→b∈ball (0:Eu n) ρ → (a,ε⁻¹•b)∈ball (i,(0:Eu n)) r)
 (hΦ0:∀ q∈ball (i,(0:Eu n)) r,Φ q 0=q)
 (hΦd:∀ q∈ball (i,(0:Eu n)) r,∀ t∈Icc (-ε) ε,HDW (Φ q) (z184 g e (Φ q t)) (Icc (-ε) ε) t)
 (hmemΦ : ∀ q∈ball (i,(0:Eu n)) r,∀ u∈Icc (-ε) ε,(Φ q u).1∈e.target)
 {x:Eu n}(hx:x∈ball i r)
 {v:Eu n}(hv:v∈ball (0:Eu n) ρ)
 {s:ℝ}(hs:s∈Icc (-1:ℝ) 1) :
 (Φ (x,ε⁻¹•(s•v)) ε).1=(Φ (x,ε⁻¹•v) (s*ε)).1:=by
 have z:(x,ε⁻¹•v)∈ball (i,(0:Eu n)) r:=p hx hv
 have aa:s•v∈ball (0:Eu n) ρ :=
  z141 (E:=Eu n) hv (abs_le.mpr hs)
 have j:(x,ε⁻¹•(s•v))∈ball (i,(0:Eu n)) r:=p hx aa
 have ab:=z11a ε hε (by rw[aPs hε]) (hΦd _ j) (hmemΦ _ j)
 have ac:=z11a (s*ε) hε
  (by rw[abs_mul,aPs hε];exact mul_le_of_le_one_left hε.le (abs_le.mpr hs))
  (hΦd _ z) (hmemΦ _ z)
 have k:(Φ (x,ε⁻¹•(s•v)) (ε * 0)).1 =
  (Φ (x,ε⁻¹•v) ((s*ε)*0)).1:=by
  simp only[mul_zero,hΦ0 _ j,hΦ0 _ z]
 have o:ε•(Φ (x,ε⁻¹•(s•v)) (ε * 0)).2 =
  (s*ε)•(Φ (x,ε⁻¹•v) ((s*ε)*0)).2:=by
  simp only[mul_zero,hΦ0 _ j,hΦ0 _ z];rw[smul_comm ε⁻¹ s v,smul_smul,mul_comm ε s]
 simpa only[mul_one] using
  (z159 g he ⟨le_rfl,zLO⟩ ab ac k o 1 ⟨zLO,le_rfl⟩).1
private lemma z127 [T2Space M] (g:LM n M) {e:OP M (Eu n)}(he:e∈atlas (Eu n) M)
 {i:Eu n}(ad:i∈e.target) :
 ∃(r ρ : ℝ) (Exp:Eu n→Eu n→Eu n),
  0<r∧0<ρ ∧
  ContDiffOn ℝ cT (uncurry Exp) (ball i r×ˢball 0 ρ) ∧
  (∀ x∈ball i r,∀ v∈ball (0:Eu n) ρ,Exp x v∈e.target) ∧
  (∀ x∈ball i r,∀ v∈ball (0:Eu n) ρ,∃ γ':ℝ → Eu n,z173 g e (fun t=>Exp x (t•v)) γ' 0 1∧γ' 0=v) ∧
  (∀ x∈ball i r,Exp x 0=x) ∧
  (∀ x∈ball i r,
   HasFDerivAt (Exp x) (ContinuousLinearMap.id ℝ (Eu n)) 0):=by
 have ae:IsOpen (e.target×ˢ(univ:Set (Eu n))) :=
  e.open_target.prod isOpen_univ
 obtain⟨a,r,ε,Φ,_,hr,_,hε,haU,hΦ0,hΦa,hΦd,hΦs⟩ :=
  fODE (x₀:=(i,(0:Eu n))) ae ⟨ad,trivial⟩
   (z14d g he)
 let ρ : ℝ:=ε * r;have hρ : 0<ρ:=mul_pos hε hr;let Exp:Eu n→Eu n→Eu n:=fun x v=>(Φ (x,ε⁻¹•v) ε).1
 let Ωexp:Set (Eu n × Eu n):=ball i r×ˢball 0 ρ
 have j:∀{a b:Eu n},a∈ball i r →
  b∈ball (0:Eu n) ρ →
  (a,ε⁻¹•b)∈ball (i,(0:Eu n)) r:=fun ha hb=>by
  refine z132 (E:=Eu n) (F:=Eu n) ha
   (z110 (E:=Eu n) ?_)
  rw[nSm,rNN (inv_nonneg.mpr hε.le),inv_mul_lt_iff₀ hε];exact z1e (E:=Eu n) hb
 have o:ContDiffOn ℝ cT (uncurry Exp) Ωexp :=
  contDiff_fst.comp_contDiffOn
   (hΦs.comp (contDiff_fst.prodMk (contDiff_snd.const_smul ε⁻¹)).contDiffOn
    (fun _ hp=>j hp.1 hp.2))
 have hmemΦ : ∀ q∈ball (i,(0:Eu n)) r,
  ∀ u∈Icc (-ε) ε,(Φ q u).1∈e.target :=
  fun q hq u hu=>(haU (hΦa q hq u hu)).1
 have k:∀ x∈ball i r,∀ v∈ball (0:Eu n) ρ,
  ∀ s∈Icc (-1:ℝ) 1,
   Exp x (s•v)=(Φ (x,ε⁻¹•v) (s*ε)).1:=fun x hx v hv s hs =>
  z166 he hε j hΦ0 hΦd hmemΦ hx hv hs
 have p:∀ x∈ball i r,Exp x 0=x:=by
  intro x hx;have aj:(0:Eu n)∈ball (0:Eu n) ρ:=mBS hρ;have:=k x hx 0 aj 0 (by norm_num)
  simp only[zero_smul,zero_mul] at this;rw[this,hΦ0 _ (j hx aj)]
 have aa:∀ x∈ball i r,
  HasFDerivAt (Exp x) (ContinuousLinearMap.id ℝ (Eu n)) 0:=fun x hx =>
  z138 hρ hε j hΦ0 hΦd o k hx
 have af:∀ x∈ball i r,∀ v∈ball (0:Eu n) ρ,
  ∃ γ':ℝ → Eu n,z173 g e (fun t=>Exp x (t•v)) γ' 0 1∧γ' 0=v:=by
  intro x hx v hv;have hp:=j hx hv;have ag:=z11a ε hε (by rw[aPs hε]) (hΦd _ hp) (hmemΦ _ hp)
  have z:∀ u∈Icc (0:ℝ) 1,
   Exp x (u•v)=(Φ (x,ε⁻¹•v) (ε * u)).1:=fun u hu=>by
   rw[k x hx v hv u ⟨by linarith [hu.1],hu.2⟩,mul_comm]
  refine⟨fun t=>ε•(Φ (x,ε⁻¹•v) (ε * t)).2,⟨?_,?_,?_⟩,?_⟩
  · intro t ht;dsimp only;rw[z t ht];exact ag.1 t ht
  · intro t ht;exact(ag.2.1 t ht).congr z (z t ht)
  · intro t ht;dsimp only;rw[z t ht];exact ag.2.2 t ht
  · simp only[mul_zero,hΦ0 _ hp,smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
 exact⟨r,ρ,Exp,hr,hρ,o,
  fun x hx v hv=>hmemΦ _ (j hx hv) ε ⟨by linarith,le_rfl⟩,
  af,p,aa⟩
private lemma z13a [T2Space M] (g:LM n M) {e:OP M (Eu n)}(he:e∈atlas (Eu n) M)
 {d:Eu n}(aj:d∈e.target) :
 Nonempty (z16c g e d):=by
 obtain⟨r,ρexp,Exp,hr,hρexp,hExp_smooth,hExp_mem,hExp_geod,k,hExp_fderiv0⟩:=z127 g he aj
 let Ωexp:Set (Eu n × Eu n):=ball d r×ˢball 0 ρexp
 let Ψfn:Eu n × Eu n→Eu n × Eu n:=fun p=>(p.1,Exp p.1 p.2)
 have hΨ_smooth:ContDiffOn ℝ cT Ψfn Ωexp :=
  contDiff_fst.contDiffOn.prodMk hExp_smooth
 have aa:(d,(0:Eu n))∈Ωexp :=
  ⟨mBS hr,mBS hρexp⟩
 have hΩopen:IsOpen Ωexp:=Metric.isOpen_ball.prod oBl
 have hΨ_at:CA Ψfn (d,0) :=
  hΨ_smooth.contDiffAt (hΩopen.mem_nhds aa)
 let L₀:(Eu n × Eu n)≃L[ℝ](Eu n × Eu n) :=
  { toLinearEquiv :=
     { toFun:=fun p=>(p.1,p.1+p.2)
       map_add':=fun p q=>Prod.ext rfl (by simp only[Prod.fst_add,Prod.snd_add];abel)
       map_smul':=fun c p=>by ext <;> simp[smul_add]
       invFun:=fun p=>(p.1,p.2 - p.1)
       left_inv:=fun p=>by simp
       right_inv:=fun p=>by simp }
    continuous_toFun:=continuous_fst.prodMk (continuous_fst.add cSn)
    continuous_invFun:=continuous_fst.prodMk (continuous_snd.sub cFs) }
 have hΨ_fderiv:HasFDerivAt Ψfn (L₀:(Eu n × Eu n)→L[ℝ](Eu n × Eu n)) (d,0):=by
  have hd:DAt (uncurry Exp) (d,0) :=
   (z139 hExp_smooth (mBS hr) (mBS hρexp)).differentiableAt z174
  have h1:(fderiv ℝ (uncurry Exp) (d,0)).comp
   (cI1 (Eu n) (Eu n)) =
   ContinuousLinearMap.id ℝ (Eu n):=by
   have az:HasFDerivAt (fun x:Eu n=>(x,(0:Eu n)))
    (cI1 (Eu n) (Eu n)) d :=
    (hasFDerivAt_id d).prodMk (hasFDerivAt_const (0:Eu n) d)
   have hc:=hd.hasFDerivAt.comp d az
   have an:(uncurry Exp∘fun x:Eu n=>(x,(0:Eu n)))=ᶠ[nhds d] id:=by
    filter_upwards[bMN d hr] with x j
    exact k x j
   exact(hc.congr_of_eventuallyEq an.symm).unique (hasFDerivAt_id d)
  have h2:(fderiv ℝ (uncurry Exp) (d,0)).comp
   (cI2 (Eu n) (Eu n)) =
   ContinuousLinearMap.id ℝ (Eu n):=by
   have aA:HasFDerivAt (fun v:Eu n=>(d,v))
    (cI2 (Eu n) (Eu n)) 0 :=
    (hasFDerivAt_const d (0:Eu n)).prodMk (hasFDerivAt_id (0:Eu n))
   have hc:=hd.hasFDerivAt.comp (0:Eu n) aA;exact hc.unique (hExp_fderiv0 d (mBS hr))
  have ao:fderiv ℝ (uncurry Exp) (d,0) =
   cF1 (Eu n) (Eu n) +
    cF2 (Eu n) (Eu n):=by
   refine cEx fun p=>?_
   have hp:p=(p.1,0)+(0,p.2):=Prod.ext (add_zero p.1).symm (zero_add p.2).symm
   conv_lhs=>rw[hp,map_add]
   have ha:=dCF h1 p.1;have hb:=dCF h2 p.2
   simp only[ContinuousLinearMap.coe_comp,Function.comp_apply,
    ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
    cIA] at ha hb
   rw[ha,hb]
   rfl
  have aB:=(cF1 (Eu n) (Eu n)).hasFDerivAt (x:=(d,(0:Eu n)))
  have aC:HasFDerivAt (uncurry Exp)
   (cF1 (Eu n) (Eu n) + cF2 (Eu n) (Eu n)) (d,0) :=
   ao▸hd.hasFDerivAt
  exact aB.prodMk aC
 let Ψ:=hΨ_at.toOpenPartialHomeomorph Ψfn hΨ_fderiv z174
 have hΨ_src:(d,(0:Eu n))∈Ψ.source :=
  hΨ_at.mem_toOpenPartialHomeomorph_source hΨ_fderiv z174
 have hΨ_coe:(Ψ : Eu n × Eu n→Eu n × Eu n)=Ψfn:=rfl
 have hΨ_y₀:Ψ (d,0)=(d,d):=Prod.ext rfl (k d (mBS hr))
 have hΨ_tgt:(d,d)∈Ψ.target:=by
  rw[← hΨ_y₀];exact hΨ_at.image_mem_toOpenPartialHomeomorph_target hΨ_fderiv z174
 have ae:IsOpen {p:Eu n × Eu n |
  p∈Ωexp∩Ψ.source∧(fderiv ℝ Ψfn p).IsInvertible}:=by
  have h1:IsOpen (Ωexp∩Ψ.source):=hΩopen.inter Ψ.open_source
  have ai:ContinuousOn (fderiv ℝ Ψfn) (Ωexp∩Ψ.source) :=
   ((hΨ_smooth.fderiv_of_isOpen hΩopen (m:=cT) (by simp)).continuousOn).mono
    inter_subset_left
  exact ai.isOpen_inter_preimage h1 z129
 have af:(d,(0:Eu n)) ∈
  {p:Eu n × Eu n | p∈Ωexp∩Ψ.source∧(fderiv ℝ Ψfn p).IsInvertible} :=
  ⟨⟨aa,hΨ_src⟩,⟨L₀,hΨ_fderiv.fderiv.symm⟩⟩
 obtain⟨ρ₀,hρ₀,hρ₀_sub⟩:=Metric.isOpen_iff.mp ae (d,0) af
 obtain⟨ρe,hρe,hρe_sub⟩:=Metric.isOpen_iff.mp e.open_target d aj;let δ : ℝ:=min (ρ₀/3) (ρe/2)
 have hδ : 0<δ := lt_min (by positivity) (hPs hρe)
 have h2δ_sub:ball d δ×ˢball (0:Eu n) (2*δ) ⊆
  {p:Eu n × Eu n | p∈Ωexp∩Ψ.source∧(fderiv ℝ Ψfn p).IsInvertible}:=by
  intro p hp;refine hρ₀_sub ?_;rw[mem_ball,Prod.dist_eq,max_lt_iff]
  have hδρ : δ≤ρ₀/3:=min_le_left _ _;refine⟨lTL hp.1 (by linarith),lTL hp.2 (by linarith)⟩
 have i:∀ x∈ball d δ,∀ v∈cb (0:Eu n) δ,
  (x,v)∈ball d δ×ˢball (0:Eu n) (2*δ) :=
  fun x j v hv=>⟨j,cSB (by linarith) hv⟩
 let Log:Eu n→Eu n→Eu n:=fun x y=>(Ψ.symm (x,y)).2
 have ag:∀ q∈Ψ.target,(Ψ.symm q).1=q.1:=fun q hq=>by
  have h:=congrArg Prod.fst (Ψ.right_inv hq);change (Ψ.symm q).1=q.1 at h;exact h
 have ad:Ψ.symm (d,d)=(d,0):=by
  rw[← hΨ_y₀];exact Ψ.left_inv hΨ_src
 have aD:IsOpen {q:Eu n × Eu n |
  q∈Ψ.target∧Ψ.symm q∈ball d δ×ˢball (0:Eu n) δ} :=
  Ψ.continuousOn_invFun.isOpen_inter_preimage Ψ.open_target
   (Metric.isOpen_ball.prod oBl)
 have ah:(d,d)∈{q:Eu n × Eu n |
  q∈Ψ.target∧Ψ.symm q∈ball d δ×ˢball (0:Eu n) δ} :=
  ⟨hΨ_tgt,by rw[ad];exact⟨mBS hδ,mBS hδ⟩⟩
 obtain⟨ρ₁,hρ₁,hρ₁_sub⟩:=Metric.isOpen_iff.mp aD (d,d) ah;let r₁:ℝ:=min ρ₁ δ
 have aq:0<r₁ := lt_min hρ₁ hδ
 have u:∀ x∈ball d r₁,∀ y∈ball d r₁,
  (x,y)∈Ψ.target∧Ψ.symm (x,y)∈ball d δ×ˢball (0:Eu n) δ:=by
  intro x j y hy;refine hρ₁_sub ?_;rw[mem_ball,Prod.dist_eq,max_lt_iff]
  exact⟨lTL j (min_le_left _ _),lTL hy (min_le_left _ _)⟩
 have z:ContDiffOn ℝ cT (uncurry Log)
  (ball d r₁×ˢball d r₁):=by
  intro q hq;obtain⟨al,aE⟩:=u q.1 hq.1 q.2 hq.2;have am:=h2δ_sub (i _ aE.1 _ (bSC aE.2))
  obtain⟨eqv,aF⟩:=am.2
  have aG:CA Ψ (Ψ.symm q) :=
   hΨ_smooth.contDiffAt (hΩopen.mem_nhds am.1.1)
  have aQ:HasFDerivAt Ψ (eqv:(Eu n × Eu n)→L[ℝ](Eu n × Eu n)) (Ψ.symm q):=by
   rw[hΨ_coe,aF];exact(aG.differentiableAt z174).hasFDerivAt
  exact(contDiff_snd.contDiffAt.comp q (Ψ.contDiffAt_symm al aQ aG)).contDiffWithinAt
 have ac:∀ x∈ball d r₁,∀ y∈ball d r₁,
  Exp x (Log x y)=y:=by
  intro x j y hy;obtain⟨al,_⟩:=u x j y hy;have au:=Ψ.right_inv al;have aR:=ag (x,y) al
  change ( (Ψ.symm (x,y)).1,Exp (Ψ.symm (x,y)).1 (Log x y) )=(x,y) at au;rw[aR] at au
  exact(Prod.mk.inj au).2
 have o:∀ x∈ball d δ,∀ v∈cb (0:Eu n) δ,
  Log x (Exp x v)=v:=by
  intro x j v hv;have aH:(x,v)∈Ψ.source:=(h2δ_sub (i x j v hv)).1.2
  exact congrArg Prod.snd (Ψ.left_inv aH)
 have ab:∀ x∈ball d r₁,Log x x=0:=by
  intro x j;have jδ : x∈ball d δ:=bSB (min_le_right _ _) j
  have jΩ : (x,(0:Eu n))∈Ωexp :=
   (h2δ_sub (i x jδ 0 (mCS hδ.le))).1.1
  have aS:=o x jδ 0 (mCS hδ.le);rwa[k x jΩ.1] at aS
 refine⟨{
  r₁:=r₁
  δ:=δ
  Exp:=Exp
  Log := Log
  r₁_pos:=aq
  r₁_le_δ:=min_le_right _ _
  ball_sub:=fun x j=>hρe_sub (lTL j (by
   calc
    δ≤ρe/2:=min_le_right _ _
    _ ≤ ρe:=(hLS hρe).le))
  exp_mem:=fun x j v hv=>by
   have hΩ:=(h2δ_sub (i x j v hv)).1.1;exact hExp_mem x hΩ.1 v hΩ.2
  smooth_exp:=hExp_smooth.mono fun p hp=>(h2δ_sub hp).1.1
  smooth_log:=z
  exp_geod:=fun x j v hv=>by
   have hΩ:=(h2δ_sub (i x j v hv)).1.1;exact hExp_geod x hΩ.1 v hΩ.2
  exp_injOn:=fun x j aI av aJ aw ao=>by
   rw[← o x j aI av,← o x j aJ aw,ao]
  exp_zero:=fun x j => k x (h2δ_sub (i x j 0 (mCS hδ.le))).1.1.1
  hasFDerivAt_exp_zero:=fun x j => hExp_fderiv0 x (h2δ_sub (i x j 0 (mCS hδ.le))).1.1.1
  log_mem:=fun x j y hy=>(u x j y hy).2.2
  exp_log:=ac
  log_exp:=o
  log_self:=ab
  hasFDerivAt_log_self:=fun x j=>by
   have jδ : x∈ball d δ:=bSB (min_le_right _ _) j
   have jΩ : (x,(0:Eu n))∈Ωexp :=
    (h2δ_sub (i x jδ 0 (mCS hδ.le))).1.1
   have aK:HasFDerivAt (Log x) (fderiv ℝ (Log x) x) x :=
    ((z1f z j j).differentiableAt z174).hasFDerivAt
   have aT:HasFDerivAt (Exp x) (ContinuousLinearMap.id ℝ (Eu n)) (Log x x):=by
    rw[ab x j];exact hExp_fderiv0 x jΩ.1
   have ax:=aT.comp x aK
   have an:(Exp x ∘ Log x)=ᶠ[nhds x] id:=by
    filter_upwards[Metric.isOpen_ball.mem_nhds j] with y hy
    exact ac x j y hy
   have aL:=(ax.congr_of_eventuallyEq an.symm).unique (hasFDerivAt_id x);simp only[cIC] at aL
   rwa[aL] at aK }⟩
private lemma z137 [T2Space M] {g:LM n M} (φ : LI g) {i d:OP M (Eu n)}
 (r:i∈atlas (Eu n) M) (z:d∈atlas (Eu n) M)
 {o p:Eu n}(W₁:z16c g i o) (W₂:z16c g d p)
 {e:Eu n}(j:e∈ball o W₁.δ)
 {v:Eu n}(hv:v∈cb (0:Eu n) W₁.δ)
 (aa:φ.toFun (i.symm e)∈d.source)
 (k:d (φ.toFun (i.symm e))∈ball p W₂.δ)
 (hw:fderiv ℝ (z186 φ.toFun i d) e v∈cb (0:Eu n) W₂.δ) :
 φ.toFun (i.symm (W₁.Exp e v)) =
  d.symm (W₂.Exp (d (φ.toFun (i.symm e))) (fderiv ℝ (z186 φ.toFun i d) e v)) ∧
  φ.toFun (i.symm (W₁.Exp e v))∈d.source ∧
  z186 φ.toFun i d (W₁.Exp e v) =
   W₂.Exp (d (φ.toFun (i.symm e)))
    (fderiv ℝ (z186 φ.toFun i d) e v):=by
 obtain⟨γ',hγ,hγ0⟩:=W₁.exp_geod e j v hv;obtain⟨η',hη,hη0⟩:=W₂.exp_geod _ k _ hw
 have h0:φ.toFun (i.symm (W₁.Exp e ((0:ℝ)•v))) =
  d.symm (W₂.Exp (d (φ.toFun (i.symm e)))
   ((0:ℝ)•fderiv ℝ (z186 φ.toFun i d) e v)):=by
  rw[zero_smul,zero_smul,W₁.exp_zero e j,W₂.exp_zero _ k,d.left_inv aa]
 have ac:fderiv ℝ (z186 φ.toFun i d) (W₁.Exp e ((0:ℝ)•v)) (γ' 0)=η' 0:=by
  rw[zero_smul,W₁.exp_zero e j,hγ0,hη0]
 have h1:=(z136 φ r z hγ hη h0 ac 1 ⟨zLO,le_rfl⟩).1;simp only[one_smul] at h1
 have q:W₂.Exp (d (φ.toFun (i.symm e)))
  (fderiv ℝ (z186 φ.toFun i d) e v)∈d.target :=
  W₂.exp_mem _ k _ hw
 refine⟨h1,h1▸d.map_target q,?_⟩
 change d (φ.toFun (i.symm (W₁.Exp e v)))=_;rw[h1,d.right_inv q]
end LeviCivita
section JetPropagation
variable {n:ℕ}{M:Type u}[TSp M][T2Space M]
 [ChartedSpace (Eu n) M][IsManifold (MI n) cT M]
omit [T2Space M][IsManifold (MI n) cT M] in
private lemma z1d {g:LM n M} {e:OP M (Eu n)}{y₀:Eu n} (W:z16c g e y₀){x v:Eu n}
 (hx:x∈ball y₀ W.δ) (hv:v∈ball (0:Eu n) (2*W.δ)) :
 CA (uncurry W.Exp) (x,v) :=
 z139 W.smooth_exp hx hv
omit [T2Space M][IsManifold (MI n) cT M] in
private lemma z14 {g:LM n M} {e:OP M (Eu n)}{y₀:Eu n} (W:z16c g e y₀){x v:Eu n}
 (hx:x∈ball y₀ W.δ) (hv:v∈ball (0:Eu n) (2*W.δ)) :
 CA (W.Exp x) v :=
 z1f W.smooth_exp hx hv
omit [T2Space M][IsManifold (MI n) cT M] in
private lemma z111 {g:LM n M} {e:OP M (Eu n)}{y₀:Eu n} (W:z16c g e y₀){x z:Eu n}
 (hx:x∈ball y₀ W.r₁) (hz:z∈ball y₀ W.r₁) :
 CA (uncurry W.Log) (x,z) :=
 z139 W.smooth_log hx hz
omit [T2Space M][IsManifold (MI n) cT M] in
private lemma z13 {g:LM n M} {e:OP M (Eu n)}{y₀:Eu n} (W:z16c g e y₀){x z:Eu n}
 (hx:x∈ball y₀ W.r₁) (hz:z∈ball y₀ W.r₁) :
 CA (W.Log x) z :=
 z1f W.smooth_log hx hz
omit [T2Space M][IsManifold (MI n) cT M] in
private lemma z11 {g:LM n M} {e:OP M (Eu n)}{y₀:Eu n} (W:z16c g e y₀){x:Eu n}(hx:x∈ball y₀ W.r₁) :
 ContinuousOn (W.Log x) (ball y₀ W.r₁):=fun _ hz =>
 (z13 W hx hz).continuousAt.continuousWithinAt
omit [ChartedSpace (Eu n) M][T2Space M][IsManifold (MI n) cT M] in
private lemma z154 {φ : M→M} {e₁ e₂:OP M (Eu n)}{x:M} (hx:x∈e₁.source) (hφ : φ x∈e₂.source) :
 e₁ x∈z185 φ e₁ e₂ :=
 ⟨e₁.map_source hx,by show φ (e₁.symm (e₁ x))∈e₂.source;rwa[e₁.left_inv hx]⟩
omit [T2Space M] in
private lemma z11c {e d:OP M (Eu n)} (o:e∈atlas (Eu n) M) (j:d∈atlas (Eu n) M)
 {x:M}(k:x∈e.source) (p:x∈d.source) :
 CA (d∘e.symm) (e x):=by
 have i:e.symm (e x)∈d.source:=by rwa[e.left_inv k]
 exact contMDiffAt_iff_contDiffAt.mp
  ((z150 d j i).comp (e x) (z11b e o (e.map_source k)))
omit [T2Space M] in
private lemma z120 {e d:OP M (Eu n)} (r:e∈atlas (Eu n) M) (j:d∈atlas (Eu n) M)
 {x:M}(u:x∈e.source) (i:x∈d.source) :
 (fderiv ℝ (d∘e.symm) (e x)).comp (fderiv ℝ (e∘d.symm) (d x)) =
  ContinuousLinearMap.id ℝ (Eu n):=by
 have p:=(z11c j r i u).differentiableAt z174;have ab:=(z11c r j u i).differentiableAt z174
 have k:(e∘d.symm) (d x)=e x:=by
  dsimp only[Function.comp_apply];rw[d.left_inv i]
 have o:DAt (d∘e.symm) ((e∘d.symm) (d x)):=by rwa[k]
 have q:((d∘e.symm)∘(e∘d.symm))=ᶠ[nhds (d x)] id:=by
  have ho:d.target∩d.symm ⁻¹' e.source∈nhds (d x) :=
   (d.continuousOn_invFun.isOpen_inter_preimage d.open_target e.open_source).mem_nhds
    ⟨d.map_source i,by show d.symm (d x)∈e.source;rwa[d.left_inv i]⟩
  filter_upwards[ho] with z hz
  dsimp only[Function.comp_apply,id_eq];rw[e.left_inv hz.2,d.right_inv hz.1]
 rw[← k,← fderiv_comp (d x) o p,q.fderiv_eq];exact fderiv_fun_id
omit [T2Space M] in
private lemma z134 {φ : M→M} (hφ : CMD n φ) {e i d j:OP M (Eu n)}
 (q:e∈atlas (Eu n) M) (r:i∈atlas (Eu n) M)
 (aa:d∈atlas (Eu n) M) (ab:j∈atlas (Eu n) M)
 {x:M}(o:x∈e.source) (k:x∈d.source)
 (u:φ x ∈ i.source) (ac:φ x∈j.source) :
 fderiv ℝ (z186 φ d j) (d x) =
  (fderiv ℝ (j ∘ i.symm) (i (φ x))).comp
   ((fderiv ℝ (z186 φ e i) (e x)).comp
    (fderiv ℝ (e∘d.symm) (d x))):=by
 have ae:=(z11c aa q k o).differentiableAt z174;have ap:=(z11c r ab u ac).differentiableAt z174
 have ag:e x∈z185 φ e i:=z154 o u;have hf:=(z14e hφ q r ag).differentiableAt z174
 have p:(e∘d.symm) (d x)=e x:=by
  dsimp only[Function.comp_apply];rw[d.left_inv k]
 have ad:(z186 φ e i∘(e∘d.symm)) (d x) = i (φ x):=by
  dsimp only[z186,Function.comp_apply];rw[d.left_inv k,e.left_inv o]
 have ah:DAt (z186 φ e i) ((e∘d.symm) (d x)):=by rwa[p]
 have ai:DAt (j ∘ i.symm)
  ((z186 φ e i∘(e∘d.symm)) (d x)):=by rwa[ad]
 have aj:z186 φ d j=ᶠ[nhds (d x)]
  (j ∘ i.symm)∘(z186 φ e i∘(e∘d.symm)):=by
  have af:(e∘d.symm) (d x)∈z185 φ e i:=by rwa[p]
  have ak:(e∘d.symm) ⁻¹' z185 φ e i∈nhds (d x) :=
   ae.continuousAt.preimage_mem_nhds
    ((z16a hφ.continuous e i).mem_nhds af)
  have al:d.target∩d.symm ⁻¹' e.source∈nhds (d x) :=
   (d.continuousOn_invFun.isOpen_inter_preimage d.open_target e.open_source).mem_nhds
    ⟨d.map_source k,by show d.symm (d x)∈e.source;rwa[d.left_inv k]⟩
  filter_upwards[ak,al] with z am an
  have ao:φ (e.symm (e (d.symm z))) ∈ i.source:=am.2;dsimp only[z186,Function.comp_apply]
  rw[i.left_inv ao,e.left_inv an.2]
 rw[aj.fderiv_eq,fderiv_comp (d x) ai (ah.comp (d x) ae),fderiv_comp (d x) ah ae,ad,p]
private lemma z148 [CSp M] {g:LM n M} (φ : LI g) (d:M) {o:OP M (Eu n)}(ae:o∈atlas (Eu n) M)
 (af:d∈o.source) (ad:φ.toFun d=d)
 (av:fderiv ℝ (z186 φ.toFun o o) (o d) = ContinuousLinearMap.id ℝ (Eu n)) :
 φ = 1:=by
 have i:∀(x:M) (e e':OP M (Eu n)),
  e∈atlas (Eu n) M→e'∈atlas (Eu n) M →
  x∈e.source→x∈e'.source→φ.toFun x=x →
  fderiv ℝ (z186 φ.toFun e e) (e x)=ContinuousLinearMap.id ℝ (Eu n) →
  fderiv ℝ (z186 φ.toFun e' e') (e' x)=ContinuousLinearMap.id ℝ (Eu n):=by
  intro x e e' u ag q ah j aw
  rw[z134 φ.smooth_toFun u u ag ag q ah (j.symm▸q) (j.symm▸ah),j,aw,cIC];exact z120 u ag q ah
 let S:Set M:={x | φ.toFun x=x ∧
  fderiv ℝ (z186 φ.toFun (chartAt (Eu n) x) (chartAt (Eu n) x))
   (chartAt (Eu n) x x)=ContinuousLinearMap.id ℝ (Eu n)}
 have aa:IsOpen S:=by
  rw[isOpen_iff_mem_nhds];intro x ⟨j,hfc⟩;let e:=chartAt (Eu n) x
  have u:e∈atlas (Eu n) M:=chart_mem_atlas (Eu n) x;have q:x∈e.source:=mem_chart_source (Eu n) x
  obtain⟨W⟩:=z13a g u (e.map_source q)
  have k:∀ z∈ball (e x) W.r₁,φ.toFun (e.symm z)=e.symm z:=by
   intro z hz
   have qδ : e x∈ball (e x) W.δ :=
    mBS (lTL W.r₁_pos W.r₁_le_δ)
   have ai:e x∈ball (e x) W.r₁:=mBS W.r₁_pos
   have hv:W.Log (e x) z∈cb (0:Eu n) W.δ :=
    bSC (W.log_mem (e x) ai z hz)
   have ao:φ.toFun (e.symm (e x))∈e.source:=by rwa[e.left_inv q,j]
   have aj:e (φ.toFun (e.symm (e x)))∈ball (e x) W.δ:=by
    rwa[e.left_inv q,j]
   have hw:fderiv ℝ (z186 φ.toFun e e) (e x) (W.Log (e x) z) ∈
    cb (0:Eu n) W.δ:=by
    rw[hfc,cIA];exact hv
   have ha:=(z137 φ u u W W qδ hv ao aj hw).1
   rw[W.exp_log (e x) ai z hz,hfc,cIA,e.left_inv q,j,W.exp_log (e x) ai z hz] at ha;exact ha
  have ab:IsOpen (e.source∩e ⁻¹' ball (e x) W.r₁) :=
   e.continuousOn.isOpen_inter_preimage e.open_source oBl
  filter_upwards[ab.mem_nhds ⟨q,mBS W.r₁_pos⟩] with p hp
  have ac:φ.toFun p=p:=by
   have:=k (e p) hp.2;rwa[e.left_inv hp.1] at this
  refine⟨ac,i p e (chartAt (Eu n) p) u (chart_mem_atlas (Eu n) p)
   hp.1 (mem_chart_source (Eu n) p) ac ?_⟩
  have ax:z186 φ.toFun e e=ᶠ[nhds (e p)] id:=by
   filter_upwards[Metric.isOpen_ball.mem_nhds hp.2] with z hz
   dsimp only[z186,Function.comp_apply,id_eq]
   rw[k z hz,e.right_inv (W.ball_sub (bSB W.r₁_le_δ hz))]
  rw[ax.fderiv_eq];exact fderiv_fun_id
 have r:IsClosed S:=by
  rw[← isOpen_compl_iff,isOpen_iff_mem_nhds];intro x ay
  by_cases j:φ.toFun x=x
  · let e:=chartAt (Eu n) x
    have u:e∈atlas (Eu n) M:=chart_mem_atlas (Eu n) x;have q:x∈e.source:=mem_chart_source (Eu n) x
    have az:fderiv ℝ (z186 φ.toFun e e) (e x) ≠
     ContinuousLinearMap.id ℝ (Eu n):=fun h=>ay ⟨j,h⟩
    have ap:e x∈z185 φ.toFun e e:=z154 q (j.symm▸q)
    have ak:CAt (fderiv ℝ (z186 φ.toFun e e)) (e x) :=
     (z124 (z14e φ.smooth_toFun u u ap)).continuousAt
    have aq:(fderiv ℝ (z186 φ.toFun e e)) ⁻¹'
     ({ContinuousLinearMap.id ℝ (Eu n)}ᶜ)∈nhds (e x) :=
     ak.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds az)
    filter_upwards[e.open_source.mem_nhds q,
     (e.continuousAt q).preimage_mem_nhds aq] with p hp1 hp2 ⟨ac,ar⟩
    exact hp2 (i p (chartAt (Eu n) p) e (chart_mem_atlas (Eu n) p) u
     (mem_chart_source (Eu n) p) hp1 ac ar)
  · have aA:IsClosed {p:M | φ.toFun p=p} :=
     isClosed_eq φ.smooth_toFun.continuous cId
    filter_upwards[aA.isOpen_compl.mem_nhds j] with p hp aB
    exact hp aB.1
 have au:S=univ:=IsClopen.eq_univ ⟨r,aa⟩
  ⟨d,ad,i d o (chartAt (Eu n) d) ae (chart_mem_atlas (Eu n) d)
   af (mem_chart_source (Eu n) d) ad av⟩
 refine fTFI (funext fun x=>?_)
 have q:x ∈ S:=au.symm ▸ Set.mem_univ x;exact q.1
private lemma z14c [CSp M] {g:LM n M} {φ ψ : LI g}{j:M} {d e:OP M (Eu n)}
 (o:d∈atlas (Eu n) M) (p:e∈atlas (Eu n) M)
 (k:j∈d.source) (q:φ.toFun j∈e.source)
 (u:φ.toFun j=ψ.toFun j)
 (aa:fderiv ℝ (z186 φ.toFun d e) (d j) = fderiv ℝ (z186 ψ.toFun d e) (d j)) :
 φ = ψ:=by
 suffices h:ψ⁻¹*φ = 1 from (inv_mul_eq_one.mp h).symm
 refine z148 (ψ⁻¹*φ) j o k ?_ ?_
 · change ψ.invFun (φ.toFun j)=j
   rw[u,ψ.left_inv]
 · have hdomφ : d j∈z185 φ.toFun d e:=z154 k q
   have hdomψ : d j∈z185 ψ.toFun d e:=z154 k (u▸q)
   have hdomψi:z186 φ.toFun d e (d j)∈z185 ψ.invFun e d:=by
    have h2:φ.toFun (d.symm (d j))∈e.source:=hdomφ.2;refine⟨e.map_source h2,?_⟩
    show ψ.invFun (e.symm (e (φ.toFun (d.symm (d j)))))∈d.source
    rwa[e.left_inv h2,d.left_inv k,u,ψ.left_inv]
   have ab:z186 (ψ⁻¹*φ).toFun d d=ᶠ[nhds (d j)]
    z186 ψ.invFun e d∘z186 φ.toFun d e:=by
    filter_upwards[(z16a φ.smooth_toFun.continuous d e).mem_nhds hdomφ] with z hz
    have ac:φ.toFun (d.symm z)∈e.source:=hz.2
    change d (ψ.invFun (φ.toFun (d.symm z))) = d (ψ.invFun (e.symm (e (φ.toFun (d.symm z)))))
    rw[e.left_inv ac]
   have r:z186 φ.toFun d e (d j)=z186 ψ.toFun d e (d j):=by
    dsimp only[z186,Function.comp_apply];rw[d.left_inv k,u]
   rw[ab.fderiv_eq,fderiv_comp (d j) ((z14e ψ.smooth_invFun p o hdomψi).differentiableAt z174)
     ((z14e φ.smooth_toFun o p hdomφ).differentiableAt z174),
    r,aa]
   exact z11d ψ o p hdomψ
private def z179 {g:LM n M} (φ : ℕ → LI g) (x q:M) (e₁ e₂:OP M (Eu n)) (A:Eu n→L[ℝ]Eu n):Prop :=
 e₁∈atlas (Eu n) M∧x∈e₁.source∧e₂∈atlas (Eu n) M∧q∈e₂.source ∧
 Tendsto (fun k=>(φ k).toFun x) atTop (nhds q) ∧
 Tendsto (fun k=>fderiv ℝ (z186 (φ k).toFun e₁ e₂) (e₁ x))
  atTop (nhds A)
private def z182 {g:LM n M} (φ : ℕ → LI g) (x:M):Prop := ∃ q e₁ e₂ A,z179 φ x q e₁ e₂ A
omit [T2Space M] in
private lemma z158 {g:LM n M} {φ : ℕ → LI g}{x q:M} {z d e i:OP M (Eu n)}{A:Eu n→L[ℝ]Eu n}
 (h:z179 φ x q z d A)
 (r:e∈atlas (Eu n) M) (u:x∈e.source)
 (j:i∈atlas (Eu n) M) (o:q ∈ i.source) :
 z179 φ x q e i
  ((fderiv ℝ (i∘d.symm) (d q)).comp
   (A.comp (fderiv ℝ (z∘e.symm) (e x)))):=by
 obtain⟨ac,ad,aa,p,ab,ai⟩:=h;refine⟨r,u,j,o,ab,?_⟩
 have ae:CA (i∘d.symm) (d q) :=
  z11c aa j p o
 have af:CAt (fderiv ℝ (i∘d.symm)) (d q) :=
  (z124 (E:=Eu n) (F:=Eu n) ae).continuousAt
 have ag:Tendsto (fun k=>d ((φ k).toFun x)) atTop (nhds (d q)) :=
  (d.continuousAt p).tendsto.comp ab
 have ah:=z15c (af.tendsto.comp ag)
  (z15c ai (tendsto_const_nhds (x:=fderiv ℝ (z∘e.symm) (e x))))
 refine ah.congr' ?_
 filter_upwards[ab (d.open_source.mem_nhds p),ab (i.open_source.mem_nhds o)] with k hk2 hk2'
 exact(z134 (φ k).smooth_toFun ac aa r j ad u hk2 hk2').symm
omit [T2Space M] in
private lemma z142 {g:LM n M} {φ : ℕ → LI g}{x q:M} {e d:OP M (Eu n)}{A:Eu n→L[ℝ]Eu n}
 (h:z179 φ x q e d A) (u v:Eu n) :
 inner ℝ (z17d g d (d q) (A u)) (A v) =
  inner ℝ (z17d g e (e x) u) v:=by
 obtain⟨r,j,o,i,z,aa⟩:=h
 have ab:Tendsto (fun k=>d ((φ k).toFun x)) atTop (nhds (d q)) :=
  (d.continuousAt i).tendsto.comp z
 have ae:CAt (z17d g d) (d q) :=
  (z13d g o).continuousOn.continuousAt
   (d.open_target.mem_nhds (d.map_source i))
 have af:Tendsto
  (fun k=>fderiv ℝ (z186 (φ k).toFun e d) (e x) u) atTop (nhds (A u)) :=
  z14f aa tendsto_const_nhds
 have ag:Tendsto
  (fun k=>fderiv ℝ (z186 (φ k).toFun e d) (e x) v) atTop (nhds (A v)) :=
  z14f aa tendsto_const_nhds
 have ac:Tendsto
  (fun k => inner ℝ (z17d g d (d ((φ k).toFun x)) (fderiv ℝ (z186 (φ k).toFun e d) (e x) u))
   (fderiv ℝ (z186 (φ k).toFun e d) (e x) v))
  atTop (nhds (inner ℝ (z17d g d (d q) (A u)) (A v))) :=
  Filter.Tendsto.inner (z14f (ae.tendsto.comp ab) af) ag
 have p:Tendsto
  (fun k => inner ℝ (z17d g d (d ((φ k).toFun x)) (fderiv ℝ (z186 (φ k).toFun e d) (e x) u))
   (fderiv ℝ (z186 (φ k).toFun e d) (e x) v))
  atTop (nhds (inner ℝ (z17d g e (e x) u) v)):=by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards[z (d.open_source.mem_nhds i)] with k hk
  have ad:e x∈z185 (φ k).toFun e d:=z154 j hk;have hp:=z12e (φ k) r o ad u v
  have ah:z186 (φ k).toFun e d (e x)=d ((φ k).toFun x):=by
   dsimp only[z186,Function.comp_apply];rw[e.left_inv j]
  rw[ah] at hp;exact hp.symm
 exact tendsto_nhds_unique ac p
omit [T2Space M] in
private lemma z15e {g:LM n M} {φ : ℕ → LI g}{x q:M} {d j:OP M (Eu n)}{A:Eu n→L[ℝ]Eu n}
 (h:z179 φ x q d j A) :
 ∃ p:Eu n≃L[ℝ]Eu n,(p:Eu n→L[ℝ]Eu n)=A:=by
 have e:=h.1;have i:=h.2.1;refine z15d A fun k o r=>?_;refine z162 g e (d.map_source i) fun w=>?_
 rw[← z142 h k w,← z142 h o w,r]
private lemma z131 {g:LM n M} {φ : ℕ → LI g} {i e:OP M (Eu n)}{p af d q r:Eu n} {A:Eu n→L[ℝ]Eu n}
 (W₁:z16c g i p) (W₂:z16c g e af)
 (o:d∈ball p W₁.r₁) (ab:q∈ball af W₂.δ)
 (ag:r∈ball p W₁.r₁)
 (hJ:z179 φ (i.symm d) (e.symm q) i e A)
 (an:A (W₁.Log d r)∈ball (0:Eu n) W₂.δ) :
 ∃ Ω : Set (Eu n),IsOpen Ω∧r∈Ω∧Ω⊆ball p W₁.r₁ ∧
  ∀ᶠ k in atTop,∀ u∈Ω,
   (φ k).toFun (i.symm u) =
    e.symm (W₂.Exp (e ((φ k).toFun (i.symm d))) (fderiv ℝ (z186 (φ k).toFun i e) d (W₁.Log d u))) ∧
   (φ k).toFun (i.symm u)∈e.source ∧
   z186 (φ k).toFun i e u =
    W₂.Exp (e ((φ k).toFun (i.symm d)))
     (fderiv ℝ (z186 (φ k).toFun i e) d (W₁.Log d u)):=by
 obtain⟨ah,_,ai,_,aj,ak⟩:=hJ;have ac:d ∈ i.target:=W₁.ball_sub (bSB W₁.r₁_le_δ o)
 have z:q∈e.target:=W₂.ball_sub ab;rw[i.right_inv ac] at ak;let j:=W₁.Log d r
 have ad:‖A j‖<W₂.δ:=mem_ball_zero_iff.mp an;let η : ℝ:=(W₂.δ - ‖A j‖)/2
 have hη : 0<η:=hPs (sub_pos.mpr ad);have hδ₁:0<W₁.δ := lTL W₁.r₁_pos W₁.r₁_le_δ
 let Ω : Set (Eu n) :=
  {u∈ball p W₁.r₁ | A (W₁.Log d u)∈ball (A j) η}
 have hΩopen:IsOpen Ω:=z17
  (A.continuous.comp_continuousOn (z11 W₁ o))
 have aa:e.symm q∈e.source:=e.map_target z
 have al:Tendsto (fun k=>e ((φ k).toFun (i.symm d)))
  atTop (nhds q):=by
  have:=(e.continuousAt aa).tendsto.comp aj;rwa[e.right_inv z] at this
 refine⟨Ω,hΩopen,⟨ag,mBS hη⟩,fun _ hu=>hu.1,?_⟩
 filter_upwards[aj (e.open_source.mem_nhds aa),al (Metric.isOpen_ball.mem_nhds ab),
  ak (bMN A (div_pos hη hδ₁))] with k hk1 hk2 hk3 u hu
 have am:W₁.Log d u∈ball (0:Eu n) W₁.δ:=W₁.log_mem d o u hu.1
 have ao:‖fderiv ℝ (z186 (φ k).toFun i e) d (W₁.Log d u)‖<W₂.δ:=by
  let Dk:=fderiv ℝ (z186 (φ k).toFun i e) d
  have ae:Dk (W₁.Log d u) =
   (Dk - A) (W₁.Log d u)+(A (W₁.Log d u) - A j)+A j:=by
   have ap:(Dk - A) (W₁.Log d u)=Dk (W₁.Log d u) - A (W₁.Log d u):=rfl;rw[ap];abel
  have aq:‖(Dk - A) (W₁.Log d u)‖<η:=by
   have hd:‖Dk - A‖<η / W₁.δ:=mem_ball_iff_norm.mp hk3
   have ar:‖W₁.Log d u‖≤W₁.δ:=(mem_ball_zero_iff.mp am).le
   calc
    ‖(Dk - A) (W₁.Log d u)‖
     ≤ ‖Dk - A‖*‖W₁.Log d u‖:=(Dk - A).le_opNorm _
    _ ≤ ‖Dk - A‖*W₁.δ:=mLL ar (nNN _)
    _ < (η / W₁.δ)*W₁.δ:=mul_lt_mul_of_pos_right hd hδ₁
    _ = η:=div_mul_cancel₀ η hδ₁.ne'
  have au:‖A (W₁.Log d u) - A j‖<η:=mem_ball_iff_norm.mp hu.2;rw[ae]
  have av:=nAL ((Dk - A) (W₁.Log d u)+(A (W₁.Log d u) - A j)) (A j)
  have aw:=nAL ((Dk - A) (W₁.Log d u)) (A (W₁.Log d u) - A j);dsimp only[η] at aq au;linarith
 have ha:=z137 (φ k) ah ai W₁ W₂
  (bSB W₁.r₁_le_δ o)
  (bSC am) hk1 hk2
  (mem_closedBall_zero_iff.mpr ao.le)
 rwa[W₁.exp_log d o u hu.1] at ha
private lemma z170 {g:LM n M} {φ : ℕ → LI g} {e d:OP M (Eu n)}{ab ak i q j:Eu n} {A:Eu n→L[ℝ]Eu n}
 (W₁:z16c g e ab) (W₂:z16c g d ak)
 (aa:i∈ball ab W₁.r₁) (r:q∈ball ak W₂.δ)
 (o:j∈ball ab W₁.r₁)
 (hJ:z179 φ (e.symm i) (d.symm q) e d A)
 (ah:A (W₁.Log i j)∈ball (0:Eu n) W₂.δ) :
 ∃ Ω : Set (Eu n),IsOpen Ω∧j∈Ω∧Ω⊆ball ab W₁.r₁ ∧
  (∀ᶠ k in atTop,∀ u∈Ω,(φ k).toFun (e.symm u) = d.symm (W₂.Exp (d ((φ k).toFun (e.symm i)))
     (fderiv ℝ (z186 (φ k).toFun e d) i (W₁.Log i u))) ∧
   (φ k).toFun (e.symm u)∈d.source ∧
   z186 (φ k).toFun e d u =
    W₂.Exp (d ((φ k).toFun (e.symm i)))
     (fderiv ℝ (z186 (φ k).toFun e d) i (W₁.Log i u))) ∧
  z179 φ (e.symm j) (d.symm (W₂.Exp q (A (W₁.Log i j)))) e d
   ((fderiv ℝ (W₂.Exp q) (A (W₁.Log i j))).comp
    (A.comp (fderiv ℝ (W₁.Log i) j))):=by
 obtain⟨Ω,hΩopen,oΩ,hΩsub,hev_form⟩ := z131 W₁ W₂ aa r o hJ ah;obtain⟨al,_,am,_,ax,an⟩:=hJ
 have ai:i∈e.target:=W₁.ball_sub (bSB W₁.r₁_le_δ aa);have ac:q∈d.target:=W₂.ball_sub r
 have ad:j∈e.target:=W₁.ball_sub (bSB W₁.r₁_le_δ o);rw[e.right_inv ai] at an;let z:=W₁.Log i j
 have hδ₂:0<W₂.δ := lLL (nNN _) (mem_ball_zero_iff.mp ah)
 have ae:A z∈ball (0:Eu n) (2*W₂.δ) :=
  bSB (by linarith) ah
 have af:Tendsto (fun k=>d ((φ k).toFun (e.symm i)))
  atTop (nhds q):=by
  have:=(d.continuousAt (d.map_target ac)).tendsto.comp ax;rwa[d.right_inv ac] at this
 have ag:Tendsto
  (fun k=>fderiv ℝ (z186 (φ k).toFun e d) i z)
  atTop (nhds (A z)) :=
  z14f an tendsto_const_nhds
 have ap:W₂.Exp q (A z)∈d.target :=
  W₂.exp_mem q r (A z) (bSC ah)
 refine⟨Ω,hΩopen,oΩ,hΩsub,hev_form,al,e.map_target ad,am,d.map_target ap,?_,?_⟩
 · have ao:=(z1d W₂ r ae).continuousAt.tendsto.comp
    (af.prodMk_nhds ag)
   have aj:=(d.continuousOn_invFun.continuousAt
    (d.open_target.mem_nhds ap)).tendsto.comp ao
   exact aj.congr' (by filter_upwards[hev_form] with k hk;exact(hk j oΩ).1.symm)
 · rw[e.right_inv ad]
   have aq:CAt (fun p:Eu n × Eu n=>fderiv ℝ (W₂.Exp p.1) p.2)
    (q,A z) :=
    (z139 (E:=Eu n) (F:=Eu n) (G:=Eu n→L[ℝ]Eu n) (z14a W₂.smooth_exp) r ae).continuousAt
   have ar:=aq.tendsto.comp (af.prodMk_nhds ag)
   have au:=z15c ar
    (z15c an (tendsto_const_nhds (x:=fderiv ℝ (W₁.Log i) j)))
   have av:DAt (W₁.Log i) j :=
    (z13 W₁ aa o).differentiableAt z174
   refine au.congr' ?_
   filter_upwards[hev_form,af (Metric.isOpen_ball.mem_nhds r),
    ag (Metric.isOpen_ball.mem_nhds ae)] with k hk hyk hwk
   let Dk:=fderiv ℝ (z186 (φ k).toFun e d) i
   have az:z186 (φ k).toFun e d=ᶠ[nhds j]
    W₂.Exp (d ((φ k).toFun (e.symm i)))∘(Dk∘W₁.Log i):=by
    filter_upwards[hΩopen.mem_nhds oΩ] with u hu
    exact(hk u hu).2.2
   have aw:DAt (W₂.Exp (d ((φ k).toFun (e.symm i)))) (Dk z) :=
    (z14 W₂ hyk hwk).differentiableAt z174
   rw[az.fderiv_eq,fderiv_comp j aw (Dk.differentiableAt.comp j av),
    fderiv_comp j Dk.differentiableAt av,Dk.fderiv]
   rfl
private lemma z169 {g:LM n M} (φ : ℕ → LI g) : IsOpen {x:M | z182 φ x}:=by
 rw[isOpen_iff_mem_nhds];rintro x ⟨q,d,e,A,hJ⟩
 have o:=hJ.1;have i:=hJ.2.1;have r:=hJ.2.2.1;have j:=hJ.2.2.2.1
 obtain⟨W₁⟩:=z13a g o (d.map_source i);obtain⟨W₂⟩:=z13a g r (e.map_source j)
 have hδ₂:0<W₂.δ := lTL W₂.r₁_pos W₂.r₁_le_δ;have k:d x∈ball (d x) W₁.r₁:=mBS W₁.r₁_pos
 have hqδ : e q∈ball (e q) W₂.δ:=mBS hδ₂
 have u:CAt (fun z=>A (W₁.Log (d x) z)) (d x) :=
  A.continuous.continuousAt.comp (z13 W₁ k k).continuousAt
 have h0:A (W₁.Log (d x) (d x))∈ball (0:Eu n) W₂.δ:=by
  rw[W₁.log_self (d x) k,map_zero];exact mBS hδ₂
 have aa:ball (d x) W₁.r₁ ∩
  (fun z=>A (W₁.Log (d x) z)) ⁻¹' ball (0:Eu n) W₂.δ∈nhds (d x) :=
  Filter.inter_mem (bMN _ W₁.r₁_pos)
   (u.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h0))
 filter_upwards[d.open_source.mem_nhds i,(d.continuousAt i).preimage_mem_nhds aa] with p hp1 hp2
 have ad:z179 φ (d.symm (d x)) (e.symm (e q)) d e A:=by
  rwa[d.left_inv i,e.left_inv j]
 obtain⟨_,_,_,_,_,ab⟩:=z170 W₁ W₂ k hqδ hp2.1 ad hp2.2;rw[d.left_inv hp1] at ab;exact⟨_,_,_,_,ab⟩
omit [T2Space M] in
private lemma z12 {g:LM n M} {φ : ℕ → LI g}{x q:M} {d e:OP M (Eu n)}{j:Eu n≃L[ℝ]Eu n}
 (hJ:z179 φ x q d e (j:Eu n→L[ℝ]Eu n)) :
 Tendsto
  (fun k=>fderiv ℝ (z186 (φ k).invFun e d) (e ((φ k).toFun x)))
  atTop (nhds (j.symm:Eu n→L[ℝ]Eu n)):=by
 obtain⟨u,o,z,aa,ae,ac⟩:=hJ
 have h1:=(contDiffAt_map_inverse (n:=cT) j).continuousAt.tendsto.comp ac
 rw[ContinuousLinearMap.inverse_equiv] at h1;refine h1.congr' ?_
 have i:{L:Eu n→L[ℝ]Eu n | L.IsInvertible} ∈
  nhds (j:Eu n→L[ℝ]Eu n):=z129.mem_nhds ⟨j,rfl⟩
 filter_upwards[ae (e.open_source.mem_nhds aa),ac i] with k hk ab
 obtain⟨ek,af⟩:=ab
 have r:(ek:Eu n→L[ℝ]Eu n) =
  fderiv ℝ (z186 (φ k).toFun d e) (d x):=af
 have p:=z11d (φ k) u z (z154 o hk)
 have ad:z186 (φ k).toFun d e (d x)=e ((φ k).toFun x):=by
  dsimp only[z186,Function.comp_apply];rw[d.left_inv o]
 rw[ad,← r] at p;change (fderiv ℝ (z186 (φ k).toFun d e) (d x)).inverse=_
 rw[← r,ContinuousLinearMap.inverse_equiv];refine cEx fun w=>?_;have hw:=dCF p (ek.symm w)
 change fderiv ℝ (z186 (φ k).invFun e d) (e ((φ k).toFun x))
  (ek (ek.symm w))=ek.symm w at hw
 rw[ek.apply_symm_apply] at hw;exact hw.symm
private lemma z13c {g:LM n M} (ψ : LI g){x q:M} {e d:OP M (Eu n)}
 (o:e∈atlas (Eu n) M) (ac:x∈e.source) (p:d∈atlas (Eu n) M)
 (W₁:z16c g e (e x)) (W₂:z16c g d (d q))
 {M':ℝ}(r:0<M')
 (z:ψ.toFun x∈d.source)
 (j:d (ψ.toFun x)∈ball (d q) W₂.r₁)
 (ad:‖fderiv ℝ (z186 ψ.invFun d e) (d (ψ.toFun x))‖<M')
 {u:Eu n}(aa:u∈ball (d q) W₂.r₁)
 (ae:‖W₂.Log (d (ψ.toFun x)) u‖<W₁.δ / M') :
 ψ.invFun (d.symm u) =
  e.symm (W₁.Exp (e x) (fderiv ℝ (z186 ψ.invFun d e) (d (ψ.toFun x)) (W₂.Log (d (ψ.toFun x)) u))) ∧
 z186 ψ.invFun d e u =
  W₁.Exp (e x)
   (fderiv ℝ (z186 ψ.invFun d e) (d (ψ.toFun x))
    (W₂.Log (d (ψ.toFun x)) u)):=by
 let i:=d (ψ.toFun x)
 have hxδ : e x∈ball (e x) W₁.δ :=
  mBS (lTL W₁.r₁_pos W₁.r₁_le_δ)
 have af:W₂.Log i u∈cb (0:Eu n) W₂.δ :=
  bSC (W₂.log_mem i j u aa)
 have ab:(ψ⁻¹).toFun (d.symm i)∈e.source:=by
  show ψ.invFun (d.symm (d (ψ.toFun x)))∈e.source
  rwa[d.left_inv z,ψ.left_inv]
 have k:e ((ψ⁻¹).toFun (d.symm i))=e x:=by
  show e (ψ.invFun (d.symm (d (ψ.toFun x))))=e x
  rw[d.left_inv z,ψ.left_inv]
 have hxδ':e ((ψ⁻¹).toFun (d.symm i))∈ball (e x) W₁.δ:=by
  rwa[k]
 have ag:‖fderiv ℝ (z186 ψ.invFun d e) i (W₂.Log i u)‖≤W₁.δ :=
  calc
   ‖fderiv ℝ (z186 ψ.invFun d e) i (W₂.Log i u)‖
    ≤ ‖fderiv ℝ (z186 ψ.invFun d e) i‖*‖W₂.Log i u‖ := cLO _ _
   _ ≤ M'*(W₁.δ / M'):=mul_le_mul ad.le ae.le (nNN _) r.le
   _ = W₁.δ:=mul_div_cancel₀ W₁.δ r.ne'
 have ah:fderiv ℝ (z186 (ψ⁻¹).toFun d e) i (W₂.Log i u) ∈
  cb (0:Eu n) W₁.δ :=
  z10 (E:=Eu n) ag
 have ha:=z137 ψ⁻¹ p o W₂ W₁
  (bSB W₂.r₁_le_δ j) af ab hxδ' ah
 rw[W₂.exp_log i j u aa,k] at ha;exact⟨ha.1,ha.2.2⟩
private lemma z15a {g:LM n M} {φ : ℕ → LI g}{x q:M} {e d:OP M (Eu n)}{B:Eu n→L[ℝ]Eu n}
 (p:e∈atlas (Eu n) M) (r:x∈e.source)
 (z:d∈atlas (Eu n) M) (i:q∈d.source)
 (W₁:z16c g e (e x)) (W₂:z16c g d (d q))
 (ab:Tendsto (fun k=>(φ k).toFun x) atTop (nhds q))
 (j:Tendsto (fun k=>fderiv ℝ (z186 (φ k).invFun d e) (d ((φ k).toFun x))) atTop (nhds B)) :
 ∀ᶠ k in atTop,∃ r'>0,
  ∀ u∈ball (d q) r',
   (φ k).invFun (d.symm u) =
    e.symm (W₁.Exp (e x) (fderiv ℝ (z186 (φ k).invFun d e) (d ((φ k).toFun x))
      (W₂.Log (d ((φ k).toFun x)) u))) ∧
   z186 (φ k).invFun d e u =
    W₁.Exp (e x)
     (fderiv ℝ (z186 (φ k).invFun d e) (d ((φ k).toFun x))
      (W₂.Log (d ((φ k).toFun x)) u)):=by
 have hδ₁:0<W₁.δ := lTL W₁.r₁_pos W₁.r₁_le_δ;have aa:d q∈ball (d q) W₂.r₁:=mBS W₂.r₁_pos
 have ac:Tendsto (fun k=>d ((φ k).toFun x)) atTop (nhds (d q)) :=
  (d.continuousAt i).tendsto.comp ab
 let M':ℝ:=‖B‖+1;have ad:0<M':=by positivity
 have o:∀ᶠ k in atTop,
  ‖fderiv ℝ (z186 (φ k).invFun d e) (d ((φ k).toFun x))‖<M':=by
  filter_upwards[j.norm (gt_mem_nhds (lt_add_one ‖B‖))] with k hk
  exact hk
 obtain⟨ρ',hρ',hρ's⟩:=z19 (E:=Eu n) (f:=W₂.Log)
  (div_pos hδ₁ ad) (z111 W₂ aa aa).continuousAt
  (W₂.log_self (d q) aa)
 let r':=min W₂.r₁ ρ';have ae:0<r' := lt_min W₂.r₁_pos hρ'
 filter_upwards[ab (d.open_source.mem_nhds i),ac (bMN (d q) ae),o] with k hk1 hk2 hnb
 have af:d ((φ k).toFun x)∈ball (d q) W₂.r₁ :=
  bSB (min_le_left _ _) hk2
 have ag:d ((φ k).toFun x)∈ball (d q) ρ' :=
  bSB (min_le_right _ _) hk2
 exact⟨r',ae,fun u hu => z13c (φ k) p r z W₁ W₂ ad hk1 af hnb (bSB (min_le_left _ _) hu)
   (hρ's _ ag u (bSB (min_le_right _ _) hu))⟩
private lemma z126 {g:LM n M} {φ : ℕ → LI g}{x q:M} {e d:OP M (Eu n)}{ac:Eu n≃L[ℝ]Eu n}
 (W₁:z16c g e (e x)) (W₂:z16c g d (d q))
 (hJ:z179 φ x q e d (ac:Eu n→L[ℝ]Eu n)) :
 Tendsto
  (fun k=>fderiv ℝ (z186 (φ k).invFun d e) (d ((φ k).toFun x)))
  atTop (nhds (ac.symm:Eu n→L[ℝ]Eu n)) ∧
 Tendsto
  (fun k=>fderiv ℝ (z186 (φ k).invFun d e) (d ((φ k).toFun x)) (W₂.Log (d ((φ k).toFun x)) (d q)))
  atTop (nhds 0) ∧
 ∀ᶠ k in atTop,∃ r'>0,
  ∀ u∈ball (d q) r',
   (φ k).invFun (d.symm u) =
    e.symm (W₁.Exp (e x) (fderiv ℝ (z186 (φ k).invFun d e) (d ((φ k).toFun x))
      (W₂.Log (d ((φ k).toFun x)) u))) ∧
   z186 (φ k).invFun d e u =
    W₁.Exp (e x)
     (fderiv ℝ (z186 (φ k).invFun d e) (d ((φ k).toFun x))
      (W₂.Log (d ((φ k).toFun x)) u)):=by
 have i:=z12 hJ;obtain⟨o,p,r,j,ad,_⟩:=hJ;have z:d q∈ball (d q) W₂.r₁:=mBS W₂.r₁_pos
 have ae:Tendsto (fun k=>d ((φ k).toFun x)) atTop (nhds (d q)) :=
  (d.continuousAt j).tendsto.comp ad
 have aa:Tendsto
  (fun k=>W₂.Log (d ((φ k).toFun x)) (d q)) atTop (nhds 0):=by
  have ht:=(z111 W₂ z z).continuousAt.tendsto.comp
   (ae.prodMk_nhds (tendsto_const_nhds (x:=d q)))
  rwa[show uncurry W₂.Log (d q,d q)=0 from W₂.log_self (d q) z] at ht
 have ab:Tendsto
  (fun k=>fderiv ℝ (z186 (φ k).invFun d e) (d ((φ k).toFun x)) (W₂.Log (d ((φ k).toFun x)) (d q)))
  atTop (nhds 0):=by
  have:=z14f i aa;rwa[map_zero] at this
 exact⟨i,ab,z15a o p r j W₁ W₂ ad i⟩
private lemma z16b {g:LM n M} {φ : ℕ → LI g}{x q:M} {e d:OP M (Eu n)}{A:Eu n→L[ℝ]Eu n}
 (hJ:z179 φ x q e d A) :
 ∃ ad:Eu n≃L[ℝ]Eu n,(ad:Eu n→L[ℝ]Eu n)=A ∧
  z179 (fun k=>(φ k)⁻¹) q x d e (ad.symm:Eu n→L[ℝ]Eu n):=by
 obtain⟨ad,af⟩:=z15e hJ;have z:=hJ.1;have j:=hJ.2.1;have aa:=hJ.2.2.1;have o:=hJ.2.2.2.1
 obtain⟨W₁⟩:=z13a g z (e.map_source j);obtain⟨W₂⟩:=z13a g aa (d.map_source o)
 obtain⟨ae,p,i⟩ := z126 W₁ W₂ (af.symm▸hJ);have hδ₁:0<W₁.δ := lTL W₁.r₁_pos W₁.r₁_le_δ
 have hxδ : e x∈ball (e x) W₁.δ:=mBS hδ₁;have ab:d q∈ball (d q) W₂.r₁:=mBS W₂.r₁_pos
 have ag:Tendsto (fun k=>d ((φ k).toFun x)) atTop (nhds (d q)) :=
  (d.continuousAt o).tendsto.comp hJ.2.2.2.2.1
 refine⟨ad,af,aa,o,z,j,?_,?_⟩
 · have am:CAt (W₁.Exp (e x)) 0 :=
    (W₁.hasFDerivAt_exp_zero (e x) hxδ).continuousAt
   have ac:=am.tendsto.comp p;rw[W₁.exp_zero (e x) hxδ] at ac
   have r:=(e.continuousAt_symm (e.map_source j)).tendsto.comp ac;rw[e.left_inv j] at r
   refine r.congr' ?_
   filter_upwards[i] with k ⟨r',an,hk⟩
   have:=(hk (d q) (mBS an)).1;rw[d.left_inv o] at this;exact this.symm
 · have h02δ : (0:Eu n)∈ball (0:Eu n) (2*W₁.δ) :=
    mBS (by linarith)
   have ao:CAt (fun v:Eu n=>fderiv ℝ (W₁.Exp (e x)) v) 0 :=
    (z1f (f:=fun a b=>fderiv ℝ (W₁.Exp a) b) (z14a W₁.smooth_exp) hxδ h02δ).continuousAt
   have ah:=ao.tendsto.comp p;rw[(W₁.hasFDerivAt_exp_zero (e x) hxδ).fderiv] at ah
   have ap:CAt (fun y:Eu n=>fderiv ℝ (W₂.Log y) (d q)) (d q) :=
    (z1b (f:=fun a b=>fderiv ℝ (W₂.Log a) b) (z14a W₂.smooth_log) ab ab).continuousAt
   have ai:=ap.tendsto.comp ag;rw[(W₂.hasFDerivAt_log_self (d q) ab).fderiv] at ai
   have aj:=z15c ah (z15c ae ai);simp only[cCD,cIC] at aj;refine aj.congr' ?_
   filter_upwards[i,ag (Metric.isOpen_ball.mem_nhds ab),
    p (bMN (0:Eu n) (by linarith:0<2*W₁.δ))]
    with k ⟨r',an,hk⟩ hyk huk
   let Gk:=fderiv ℝ (z186 (φ k).invFun d e) (d ((φ k).toFun x))
   have au:z186 (φ k).invFun d e=ᶠ[nhds (d q)]
    W₁.Exp (e x)∘(Gk∘W₂.Log (d ((φ k).toFun x))):=by
    filter_upwards[bMN (d q) an] with u hu
    exact(hk u hu).2
   have aq:DAt (W₁.Exp (e x))
    (Gk (W₂.Log (d ((φ k).toFun x)) (d q))) :=
    (z14 W₁ hxδ huk).differentiableAt z174
   have ak:DAt (W₂.Log (d ((φ k).toFun x))) (d q) :=
    (z13 W₂ hyk ab).differentiableAt z174
   symm;change fderiv ℝ (z186 (φ k).invFun d e) (d q)=_
   rw[au.fderiv_eq,fderiv_comp (d q) aq (Gk.differentiableAt.comp (d q) ak),
    fderiv_comp (d q) Gk.differentiableAt ak,Gk.fderiv]
   rfl
omit [T2Space M] in
private lemma z13f {g:LM n M} (ψ : LI g) {φ : ℕ → LI g}{x q:M} {e d i:OP M (Eu n)}{A:Eu n→L[ℝ]Eu n}
 (hJ:z179 φ x q e d A)
 (j:i∈atlas (Eu n) M) (o:ψ.toFun q ∈ i.source) :
 z179 (fun k=>ψ * φ k) x (ψ.toFun q) e i
  ((fderiv ℝ (z186 ψ.toFun d i) (d q)).comp A):=by
 obtain⟨aa,p,r,u,ad,ai⟩:=hJ
 refine⟨aa,p,j,o,(ψ.smooth_toFun.continuous.tendsto q).comp ad,?_⟩
 have ab:d q∈z185 ψ.toFun d i:=z154 u o
 have af:CAt (fderiv ℝ (z186 ψ.toFun d i)) (d q) :=
  (z124 (z14e ψ.smooth_toFun r j ab)).continuousAt
 have ag:Tendsto (fun k=>d ((φ k).toFun x)) atTop (nhds (d q)) :=
  (d.continuousAt u).tendsto.comp ad
 have ah:=z15c (af.tendsto.comp ag) ai;refine ah.congr' ?_
 filter_upwards[ad (d.open_source.mem_nhds u),
  ad ((i.open_source.preimage ψ.smooth_toFun.continuous).mem_nhds o)] with k hk2 hk3
 have ac:e x∈z185 (φ k).toFun e d:=z154 p hk2
 have abψk:d ((φ k).toFun x)∈z185 ψ.toFun d i:=z154 hk2 hk3
 have aj:z186 (ψ * φ k).toFun e i=ᶠ[nhds (e x)]
  z186 ψ.toFun d i∘z186 (φ k).toFun e d:=by
  filter_upwards[(z16a (φ k).smooth_toFun.continuous e d).mem_nhds ac]
   with z hz
  have ak:(φ k).toFun (e.symm z)∈d.source:=hz.2
  change i (ψ.toFun ((φ k).toFun (e.symm z))) = i (ψ.toFun (d.symm (d ((φ k).toFun (e.symm z)))))
  rw[d.left_inv ak]
 have ae:z186 (φ k).toFun e d (e x)=d ((φ k).toFun x):=by
  dsimp only[z186,Function.comp_apply];rw[e.left_inv p]
 have hdψ : DAt (z186 ψ.toFun d i)
  (z186 (φ k).toFun e d (e x)):=by
  rw[ae];exact(z14e ψ.smooth_toFun r j abψk).differentiableAt z174
 have hdφ:=(z14e (φ k).smooth_toFun aa r ac).differentiableAt z174
 rw[aj.fderiv_eq,fderiv_comp (e x) hdψ hdφ,ae]
 rfl
private lemma z155 {g:LM n M} (φ : ℕ → LI g) : IsClosed {x:M | z182 φ x}:=by
 rw[← closure_subset_iff_isClosed];intro y hy;let d:=chartAt (Eu n) y
 have r:d∈atlas (Eu n) M:=chart_mem_atlas (Eu n) y;have u:y∈d.source:=mem_chart_source (Eu n) y
 obtain⟨W₁⟩:=z13a g r (d.map_source u)
 have ae:IsOpen (d.source∩d ⁻¹' ball (d y) W₁.r₁) :=
  d.continuousOn.isOpen_inter_preimage d.open_source oBl
 obtain⟨x,⟨ad,af⟩,q,ea,eb,A0,hJx0⟩ := mem_closure_iff.mp hy _ ae ⟨u,mBS W₁.r₁_pos⟩
 let i:=chartAt (Eu n) q;have ag:i∈atlas (Eu n) M:=chart_mem_atlas (Eu n) q
 have ah:q ∈ i.source:=mem_chart_source (Eu n) q;have am:=z158 hJx0 r ad ag ah
 set A:=(fderiv ℝ (i∘eb.symm) (eb q)).comp (A0.comp (fderiv ℝ (ea∘d.symm) (d x)))
 obtain⟨eqv,an,z⟩:=z16b am;have ao:d y∈ball (d y) W₁.r₁:=mBS W₁.r₁_pos;let j:=W₁.Log (d x) (d y)
 have ai:j∈ball (0:Eu n) W₁.δ:=W₁.log_mem (d x) af (d y) ao
 have hxδ : d x∈ball (d y) W₁.δ:=bSB W₁.r₁_le_δ af
 have p:Tendsto (fun k=>(φ k).invFun q) atTop (nhds x) :=
  z.2.2.2.2.1
 have aa:Tendsto (fun k=>fderiv ℝ (z186 (φ k).invFun i d) (i q))
  atTop (nhds (eqv.symm:Eu n→L[ℝ]Eu n)):=z.2.2.2.2.2
 have ap:Tendsto (fun k=>d ((φ k).invFun q)) atTop (nhds (d x)) :=
  (d.continuousAt ad).tendsto.comp p
 have aq:Tendsto
  (fun k=>fderiv ℝ (z186 (φ k).invFun i d) (i q) (A j))
  atTop (nhds j):=by
  have ht:=z14f aa (tendsto_const_nhds (x:=A j))
  have ax:(eqv.symm:Eu n→L[ℝ]Eu n) (A j)=j:=by
   rw[← an];exact eqv.symm_apply_apply j
  rwa[ax] at ht
 obtain⟨ar,aj⟩:=Filter.eventually_atTop.mp (p (d.open_source.mem_nhds ad))
 obtain⟨au,ak⟩:=Filter.eventually_atTop.mp (ap (Metric.isOpen_ball.mem_nhds hxδ))
 obtain⟨av,al⟩:=Filter.eventually_atTop.mp (aq (Metric.isOpen_ball.mem_nhds ai))
 let e:ℕ:=max (max ar au) av
 have o:(φ e).invFun q∈d.source :=
  aj e ((le_max_left _ _).trans (le_max_left _ _))
 have ab:d ((φ e).invFun q)∈ball (d y) W₁.δ :=
  ak e ((le_max_right _ _).trans (le_max_left _ _))
 have ac:fderiv ℝ (z186 (φ e).invFun i d) (i q) (A j) ∈
  ball (0:Eu n) W₁.δ:=al e (le_max_right _ _)
 have hJψ:=z13f (φ e)⁻¹ am r o
 have hJψ':z179 (fun k=>(φ e)⁻¹*φ k) (d.symm (d x))
  (d.symm (d ((φ e).invFun q))) d d
  ((fderiv ℝ (z186 (φ e).invFun i d) (i q)).comp A):=by
  rw[d.left_inv ad,d.left_inv o];exact hJψ
 obtain⟨_,_,_,_,_,hJψy⟩:=z170 W₁ W₁ af ab ao hJψ' ac;rw[d.left_inv u] at hJψy
 let qy:=(φ e).toFun (d.symm (W₁.Exp (d ((φ e).invFun q))
  (fderiv ℝ (z186 (φ e).invFun i d) (i q) (A j))))
 have hJφy:=z13f (φ e) hJψy
  (chart_mem_atlas (Eu n) qy) (mem_chart_source (Eu n) qy)
 have aw:(fun k=>φ e*((φ e)⁻¹*φ k))=φ :=
  funext fun k=>mul_inv_cancel_left (φ e) (φ k)
 rw[aw] at hJφy;exact⟨_,_,_,_,hJφy⟩
private lemma z171 {g:LM n M} {ψ : ℕ → LI g}{F:M→M}
 (ai:∀ x:M,Tendsto (fun k=>(ψ k).toFun x) atTop (nhds (F x)))
 {x q:M}{d e:OP M (Eu n)}{D:Eu n→L[ℝ]Eu n}
 (aj:z179 ψ x q d e D) :
 ∃(W₁:z16c g d (d x)) (W₂:z16c g e (e q))
  (Ω : Set (Eu n)),
  IsOpen Ω∧d x∈Ω∧Ω⊆ball (d x) W₁.r₁ ∧
  (∀ u∈Ω,D (W₁.Log (d x) u)∈ball (0:Eu n) W₂.δ ∧
   F (d.symm u)=e.symm (W₂.Exp (e q) (D (W₁.Log (d x) u)))) ∧
  (∀ᶠ k in atTop,∀ u∈Ω,(ψ k).toFun (d.symm u) = e.symm (W₂.Exp (e ((ψ k).toFun x))
     (fderiv ℝ (z186 (ψ k).toFun d e) (d x) (W₁.Log (d x) u)))):=by
 obtain⟨p,i,r,j,aa,ab⟩:=aj;obtain⟨W₁⟩:=z13a g p (d.map_source i)
 obtain⟨W₂⟩:=z13a g r (e.map_source j);have hδ₂:0<W₂.δ := lTL W₂.r₁_pos W₂.r₁_le_δ
 have z:d x∈ball (d x) W₁.r₁:=mBS W₁.r₁_pos;have hqδ : e q∈ball (e q) W₂.δ:=mBS hδ₂
 have h0:D (W₁.Log (d x) (d x))∈ball (0:Eu n) W₂.δ:=by
  rw[W₁.log_self (d x) z,map_zero];exact mBS hδ₂
 have ad:z179 ψ (d.symm (d x)) (e.symm (e q)) d e D:=by
  rw[d.left_inv i,e.left_inv j];exact⟨p,i,r,j,aa,ab⟩
 obtain⟨Ω₀,hΩ₀o,hxΩ₀,hΩ₀s,hev₀,_⟩ := z170 W₁ W₂ z hqδ z ad h0
 let Ω:=Ω₀∩{u∈ball (d x) W₁.r₁ |
  D (W₁.Log (d x) u)∈ball (0:Eu n) W₂.δ}
 have hΩo:IsOpen Ω:=hΩ₀o.inter
  (z17 (D.continuous.comp_continuousOn (z11 W₁ z)))
 have ae:Tendsto (fun k=>e ((ψ k).toFun x)) atTop (nhds (e q)) :=
  (e.continuousAt j).tendsto.comp aa
 refine⟨W₁,W₂,Ω,hΩo,⟨hxΩ₀,z,h0⟩,fun u hu=>hΩ₀s hu.1,fun u hu=>⟨hu.2.2,?_⟩,?_⟩
 · have af:D (W₁.Log (d x) u)∈ball (0:Eu n) (2*W₂.δ) :=
    bSB (by linarith) hu.2.2
   have ak:=(z1d W₂ hqδ af).continuousAt
   have al:W₂.Exp (e q) (D (W₁.Log (d x) u))∈e.target :=
    W₂.exp_mem (e q) hqδ _ (bSC hu.2.2)
   have ag:=z14f ab (tendsto_const_nhds (x:=W₁.Log (d x) u))
   have ah:Tendsto (fun k=>(ψ k).toFun (d.symm u)) atTop
    (nhds (e.symm (W₂.Exp (e q) (D (W₁.Log (d x) u))))) :=
    ((e.continuousAt_symm al).tendsto.comp
     (ak.tendsto.comp (ae.prodMk_nhds ag))).congr' (by
      filter_upwards[hev₀] with k hk
      have:=(hk u hu.1).1;rw[d.left_inv i] at this
      exact this.symm)
   exact tendsto_nhds_unique (ai (d.symm u)) ah
 · filter_upwards[hev₀] with k hk u hu
   have:=(hk u hu.1).1;rwa[d.left_inv i] at this
private lemma z151 {g:LM n M} {ψ : ℕ → LI g}{F:M→M}
 (ao:∀ x:M,Tendsto (fun k=>(ψ k).toFun x) atTop (nhds (F x)))
 {d e:M→OP M (Eu n)}{C:M→Eu n→L[ℝ]Eu n}
 (hF:∀ x:M,z179 ψ x (F x) (d x) (e x) (C x))
 {K:Set M}(hK:IsCompact K){O:Set M}(hO:IsOpen O) (ap:MapsTo F K O) :
 ∀ᶠ k in atTop,MapsTo (ψ k).toFun K O:=by
 have af:∀ x∈K,∃ V:Set M,IsOpen V∧x∈V ∧
  ∀ᶠ k in atTop,MapsTo (ψ k).toFun V O:=by
  intro x aq;obtain⟨W₁,W₂,Ω,hΩo,jΩ,_,_,hevk⟩:=z171 ao (hF x);obtain⟨_,aa,_,i,ag,ah⟩:=hF x
  have hδ₂:0<W₂.δ := lTL W₂.r₁_pos W₂.r₁_le_δ;have ab:d x x∈ball (d x x) W₁.r₁:=mBS W₁.r₁_pos
  have hqδ : e x (F x)∈ball (e x (F x)) W₂.δ:=mBS hδ₂
  have ac:IsOpen ((e x).target∩(e x).symm ⁻¹' O) :=
   (e x).continuousOn_invFun.isOpen_inter_preimage (e x).open_target hO
  have ar:uncurry W₂.Exp (e x (F x),0) ∈
   (e x).target∩(e x).symm ⁻¹' O:=by
   change W₂.Exp (e x (F x)) 0 ∈ _;rw[W₂.exp_zero _ hqδ]
   exact⟨(e x).map_source i,by
    show (e x).symm (e x (F x))∈O;rw[(e x).left_inv i];exact ap aq⟩
  have au:=(z1d W₂ hqδ
   (mBS (by linarith))).continuousAt
  obtain⟨ρ,hρ,hρs⟩:=Metric.mem_nhds_iff.mp
   (au.preimage_mem_nhds (ac.mem_nhds ar))
  let M':ℝ:=‖C x‖+1;have q:0<M':=by positivity
  have av:W₁.Log (d x x) (d x x)∈ball (0:Eu n) (ρ / M'):=by
   rw[W₁.log_self (d x x) ab];exact mBS (div_pos hρ q)
  let Ω':=Ω∩{u∈ball (d x x) W₁.r₁ |
   W₁.Log (d x x) u∈ball (0:Eu n) (ρ / M')}
  have hΩ'o:IsOpen Ω':=hΩo.inter
   (z17 (z11 W₁ ab))
  let V:Set M:=(d x).source∩(d x) ⁻¹' Ω'
  have ad:IsOpen V:=(d x).continuousOn.isOpen_inter_preimage
   (d x).open_source hΩ'o
  have ai:Tendsto (fun k=>e x ((ψ k).toFun x))
   atTop (nhds (e x (F x))) :=
   ((e x).continuousAt i).tendsto.comp ag
  refine⟨V,ad,⟨aa,jΩ,ab,av⟩,?_⟩
  filter_upwards[hevk,ai (bMN _ hρ),ah (bMN (C x) zTO)] with k hk hyk hdk p hp
  have z:=hk (d x p) hp.2.1;rw[(d x).left_inv hp.1] at z;rw[z]
  let Dk:=fderiv ℝ (z186 (ψ k).toFun (d x) (e x)) (d x x)
  have al:‖Dk‖≤M':=by
   have h1:=mem_ball_iff_norm.mp hdk;have h2:=norm_le_insert' Dk (C x);dsimp only[M'];linarith
  have aD:‖Dk (W₁.Log (d x x) (d x p))‖<ρ:=by
   have aw:‖W₁.Log (d x x) (d x p)‖<ρ / M':=by
    have ax:W₁.Log (d x x) (d x p)∈ball (0:Eu n) (ρ / M'):=hp.2.2.2;rwa[mem_ball,dZR] at ax
   calc
    ‖Dk (W₁.Log (d x x) (d x p))‖
     ≤ ‖Dk‖*‖W₁.Log (d x x) (d x p)‖:=Dk.le_opNorm _
    _ < M'*(ρ / M'):=by
     rcases eq_or_lt_of_le (nNN Dk) with h0' | hp'
     · rw[← h0',zero_mul];exact mul_pos q (div_pos hρ q)
     · exact lTL (mul_lt_mul_of_pos_left aw hp')
        (mLR al (div_pos hρ q).le)
    _ = ρ:=mul_div_cancel₀ ρ q.ne'
  have hm:(e x ((ψ k).toFun x),Dk (W₁.Log (d x x) (d x p))) ∈
   ball (e x (F x),(0:Eu n)) ρ:=by
   rw[mem_ball,Prod.dist_eq,max_lt_iff];exact⟨hyk,by rwa[dZR]⟩
  exact(hρs hm).2
 classical
 choose V ad ay am using fun x (j:x∈K)=>af x j
 obtain⟨s,an,hs⟩:=hK.elim_nhds_subcover
  (fun x => if j:x∈K then V x j else univ)
  (fun x j=>by simp only[dif_pos j];exact(ad x j).mem_nhds (ay x j))
 have r:∀ᶠ k in atTop,
  ∀ x:s,∀ j:x.1∈K,MapsTo (ψ k).toFun (V x.1 j) O:=by
  rw[Filter.eventually_all];intro x
  by_cases j:x.1∈K
  · exact(am x.1 j).mono fun _ hk _ => hk
  · exact Filter.Eventually.of_forall fun _ h=>absurd h j
 filter_upwards[r] with k hk p hp
 rcases Set.mem_iUnion₂.mp (hs hp) with⟨x,ae,h2⟩
 exact hk ⟨x,ae⟩ (an x ae) (by simpa only[dif_pos (an x ae)] using h2)
private lemma z160 [CSp M] {g:LM n M} (ψ : ℕ → LI g) {a b:M}{ea eb:OP M (Eu n)}{B:Eu n→L[ℝ]Eu n}
 (aE:z179 ψ a b ea eb B) :
 ∃ F:M→M,
  CMD n F ∧
  (∀ x:M,Tendsto (fun k=>(ψ k).toFun x) atTop (nhds (F x))) ∧
  (∀(x q:M) (i j:OP M (Eu n)) (D:Eu n→L[ℝ]Eu n),z179 ψ x q i j D →
   F x=q∧fderiv ℝ (z186 F i j) (i x)=D) ∧
  (∀ x:M,∀ v w:TS n x,g.toFun (F x) (mfd n F x v) (mfd n F x w)=g.toFun x v w) ∧
  (∀ K:Set M,IsCompact K→∀ O:Set M,IsOpen O→MapsTo F K O →
   ∀ᶠ k in atTop,MapsTo (ψ k).toFun K O):=by
 have av:∀ x:M,z182 ψ x:=by
  have aw:{x:M | z182 ψ x}=univ :=
   IsClopen.eq_univ ⟨z155 ψ,z169 ψ⟩ ⟨a,b,ea,eb,B,aE⟩
  intro x;have hx:x∈{p:M | z182 ψ p}:=aw.symm ▸ Set.mem_univ x;exact hx
 choose F d e C hF using av
 have ag:∀ x:M,Tendsto (fun k=>(ψ k).toFun x) atTop (nhds (F x)) :=
  fun x=>(hF x).2.2.2.2.1
 have ac:CMD n F:=by
  intro x;obtain⟨W₁,W₂,Ω,hΩo,hxΩ,_,hFeq,_⟩:=z171 ag (hF x);obtain⟨aa,r,ab,ad,_,_⟩:=hF x
  have hδ₂:0<W₂.δ := lTL W₂.r₁_pos W₂.r₁_le_δ;have ae:d x x∈ball (d x x) W₁.r₁:=mBS W₁.r₁_pos
  have hqδ : e x (F x)∈ball (e x (F x)) W₂.δ:=mBS hδ₂
  let G:Eu n→Eu n:=fun u=>W₂.Exp (e x (F x)) (C x (W₁.Log (d x x) u))
  have ay:CA G (d x x):=by
   have hL:CA (fun u=>C x (W₁.Log (d x x) u)) (d x x) :=
    (C x).contDiff.contDiffAt.comp (d x x) (z13 W₁ ae ae)
   have h0:C x (W₁.Log (d x x) (d x x))∈ball (0:Eu n) (2*W₂.δ):=by
    rw[W₁.log_self (d x x) ae,map_zero];exact mBS (by linarith)
   exact(z14 W₂ hqδ h0).comp (d x x) hL
  have aQ:G (d x x)∈(e x).target:=by
   dsimp only[G];rw[W₁.log_self (d x x) ae,map_zero,W₂.exp_zero _ hqδ];exact(e x).map_source ad
  have an:CMA n
   ((e x).symm∘G∘d x) x :=
   (z11b (e x) ab (by rwa[Function.comp_apply])).comp x
    ((contMDiffAt_iff_contDiffAt.mpr ay).comp x (z150 (d x) aa r))
  refine an.congr_of_eventuallyEq ?_
  filter_upwards[(d x).open_source.mem_nhds r,
   ((d x).continuousAt r).preimage_mem_nhds (hΩo.mem_nhds hxΩ)] with p hp1 hp2
  have:=(hFeq (d x p) hp2).2;rw[(d x).left_inv hp1] at this;exact this
 have ak:∀(x q:M) (i j:OP M (Eu n))
  (D:Eu n→L[ℝ]Eu n),z179 ψ x q i j D →
  F x=q∧fderiv ℝ (z186 F i j) (i x)=D:=by
  intro x q i j D hJc;refine⟨tendsto_nhds_unique (ag x) hJc.2.2.2.2.1,?_⟩
  obtain⟨W₁,W₂,Ω,hΩo,hxΩ,_,hFeq,_⟩:=z171 ag hJc;have hδ₂:0<W₂.δ := lTL W₂.r₁_pos W₂.r₁_le_δ
  have ae:i x∈ball (i x) W₁.r₁:=mBS W₁.r₁_pos;have hqδ : j q∈ball (j q) W₂.δ:=mBS hδ₂
  have aF:(fun u=>W₂.Exp (j q) (D (W₁.Log (i x) u)))=ᶠ[nhds (i x)]
   z186 F i j:=by
   filter_upwards[hΩo.mem_nhds hxΩ] with u hu
   obtain⟨aG,aH⟩:=hFeq u hu;dsimp only[z186,Function.comp_apply]
   rw[aH,j.right_inv (W₂.exp_mem (j q) hqδ _ (bSC aG))]
  have aI:=W₁.hasFDerivAt_log_self (i x) ae
  have aJ:HasFDerivAt (W₂.Exp (j q)) (ContinuousLinearMap.id ℝ (Eu n))
   (D (W₁.Log (i x) (i x))):=by
   rw[W₁.log_self (i x) ae,map_zero];exact W₂.hasFDerivAt_exp_zero (j q) hqδ
  have hd:=(aJ.comp (i x) (D.hasFDerivAt.comp (i x) aI)).congr_of_eventuallyEq aF.symm
  simpa only[cIC,cCD] using hd.fderiv
 have ao:∀ x:M,∀ v w:TS n x,
  g.toFun (F x) (mfd n F x v)
   (mfd n F x w)=g.toFun x v w:=by
  intro x v w;obtain⟨aa,r,ab,ad,_,_⟩:=hF x
  have az:fderiv ℝ (z186 F (d x) (e x)) (d x x)=C x :=
   (ak x (F x) (d x) (e x) (C x) (hF x)).2
  let u':Eu n:=mfd n (d x) x v;let w':Eu n:=mfd n (d x) x w;have aA:=z142 (hF x) u' w'
  rw[z165,z165,← az] at aA
  have al:∀ z:TS n x,
   (mfd n (e x).symm (e x (F x)) (fderiv ℝ (z186 F (d x) (e x)) (d x x) (mfd n (d x) x z)):Eu n) =
    (mfd n F x z:Eu n):=by
   intro z;have ap:(d x).symm (d x x)=x:=(d x).left_inv r
   have ah:F ((d x).symm (d x x))∈(e x).source:=by rwa[ap]
   have aB:=(z150 (e x) ab ah).mdifferentiableAt z174
   have aq:=(ac ((d x).symm (d x x))).mdifferentiableAt z174
   have ar:=(z11b (d x) aa
    ((d x).map_source r)).mdifferentiableAt z174
   rw[← mfderiv_eq_fderiv];have au:=mfderiv_comp (d x x) aB (aq.comp (d x x) ar)
   rw[mfderiv_comp (d x x) aq ar] at au;have ai:=dCF au (mfd n (d x) x z)
   simp only[ContinuousLinearMap.coe_comp,Function.comp_apply] at ai
   change (mfd n (e x).symm (e x (F x)) (mfd n (e x∘(F∘(d x).symm)) (d x x)
     (mfd n (d x) x z)):Eu n)=_
   rw[ai]
   have af:=z116 (e x) ab ah
    (mfd n F ((d x).symm (d x x)) (mfd n (d x).symm (d x x) (mfd n (d x) x z)))
   have aj:e x (F x)=e x (F ((d x).symm (d x x))):=by rw[ap]
   rw[aj,af];have hr:=z116 (d x) aa r z
   generalize mfd n (d x).symm (d x x)
    (mfd n (d x) x z)=z' at hr ⊢
   clear af ai au aB aq ar ah aj
   revert z'
   rw[ap];intro z' hr;exact congrArg (mfd n F x) hr
  have aC:=z177 g ((e x).left_inv ad) (al v) (al w)
  have aD:=z177 g ((d x).left_inv r)
   (z116 (d x) aa r v)
   (z116 (d x) aa r w)
  exact aC.symm.trans (aA.trans aD)
 exact⟨F,ac,ag,ak,ao,fun _ hK _ hO hKO=>z151 ag hF hK hO hKO⟩
private lemma z16 [CSp M] {g:LM n M} {φ : ℕ → LI g}{d o:M} {e r:OP M (Eu n)}{A₀:Eu n→L[ℝ]Eu n}
 (j:z179 φ d o e r A₀) :
 ∃ Φ : LI g,
  Φ.toFun d=o ∧
  fderiv ℝ (z186 Φ.toFun e r) (e d)=A₀ ∧
  Tendsto φ atTop (nhds Φ) ∧
  Tendsto (fun k=>(φ k)⁻¹) atTop (nhds Φ⁻¹):=by
 obtain⟨F,am,af,ah,ad,ai⟩:=z160 φ j;obtain⟨_,_,i⟩:=z16b j
 obtain⟨G,an,ag,_,_,aj⟩:=z160 (fun k=>(φ k)⁻¹) i
 have ao:LeftInverse G F:=by
  intro x
  have aa:{p:M | z182 φ p}=univ :=
   IsClopen.eq_univ ⟨z155 φ,z169 φ⟩ ⟨d,o,e,r,A₀,j⟩
  have ab:x∈{p:M | z182 φ p}:=aa.symm ▸ Set.mem_univ x;obtain⟨q,_,_,_,ak⟩:=ab
  have hq:F x=q:=tendsto_nhds_unique (af x) ak.2.2.2.2.1;obtain⟨_,_,ae⟩:=z16b ak;rw[hq]
  exact tendsto_nhds_unique (ag q) ae.2.2.2.2.1
 have ap:RightInverse G F:=by
  intro y
  have aa:{p:M | z182 (fun k=>(φ k)⁻¹) p}=univ :=
   IsClopen.eq_univ ⟨z155 _,z169 _⟩
    ⟨o,d,r,e,_,i⟩
  have ab:y∈{p:M | z182 (fun k=>(φ k)⁻¹) p}:=aa.symm ▸ Set.mem_univ y;obtain⟨x,_,_,_,al⟩:=ab
  have hx:G y=x:=tendsto_nhds_unique (ag y) al.2.2.2.2.1;obtain⟨_,_,ae⟩:=z16b al
  have z:(fun k=>((φ k)⁻¹)⁻¹)=φ:=funext fun k => inv_inv (φ k);rw[z] at ae;rw[hx]
  exact tendsto_nhds_unique (af x) ae.2.2.2.2.1
 let Φ : LI g :=
  { toFun:=F
    invFun:=G
    left_inv:=ao
    right_inv:=ap
    smooth_toFun:=am
    smooth_invFun:=an
    pullback_eq:=ad }
 have hΦ₀:=ah d o e r A₀ j
 have ac:∀(ψ : ℕ → LI g)
  (Ψ : LI g),
  (∀ K:Set M,IsCompact K→∀ O:Set M,IsOpen O→MapsTo Ψ.toFun K O →
   ∀ᶠ k in atTop,MapsTo (ψ k).toFun K O) →
  Tendsto ψ atTop (nhds Ψ):=by
  intro ψ Ψ hco;rw[nhds_induced,Filter.tendsto_comap_iff,ContinuousMap.tendsto_nhds_compactOpen]
  exact hco
 exact⟨Φ,hΦ₀.1,hΦ₀.2,ac φ Φ ai,ac (fun k=>(φ k)⁻¹) Φ⁻¹ aj⟩
end JetPropagation
section IsomTopology
variable {n:ℕ}{M:Type u}[TSp M][T2Space M]
 [SCT M][ChartedSpace (Eu n) M]
 [IsManifold (MI n) cT M][CSp M]
private def z16d {g:LM n M} (φ : LI g):C(M,M) := ContinuousMap.mk φ.toFun φ.smooth_toFun.continuous
omit [T2Space M][SCT M][IsManifold (MI n) cT M]
 [CSp M] in
private lemma z1a (g:LM n M) : IsInducing (z16d (g:=g)):=⟨rfl⟩
omit [T2Space M][SCT M][IsManifold (MI n) cT M]
 [CSp M] in
private lemma z119 (g:LM n M) : Injective (z16d (g:=g)) :=
 fun _ _ h=>fTFI (congrArg DFunLike.coe h)
omit [SCT M][IsManifold (MI n) cT M][CSp M] in
private lemma z17e (g:LM n M) : T2Space (LI g) := (Topology.IsEmbedding.mk (z1a g)
  (z119 g)).t2Space
omit [T2Space M][IsManifold (MI n) cT M][CSp M] in
private lemma z135 (g:LM n M) : SCT (LI g):=by
 have:LCS M:=ChartedSpace.locallyCompactSpace (Eu n) M;exact(z1a g).secondCountableTopology
omit [T2Space M][SCT M][IsManifold (MI n) cT M]
 [CSp M] in
private lemma z133 (g:LM n M) : Continuous (fun q:LI g × M=>q.1.toFun q.2):=by
 have:LCS M:=ChartedSpace.locallyCompactSpace (Eu n) M
 have d:Continuous (z16d (g:=g)):=(z1a g).continuous;exact continuous_eval.comp (d.prodMap cId)
omit [SCT M][IsManifold (MI n) cT M][CSp M] in
private lemma z143 (g:LM n M) (p₀:M) : IsClosed {φ : LI g | φ.toFun p₀=p₀} :=
 isClosed_eq ((z133 g).comp (continuous_id.prodMk cCt))
  cCt
omit [T2Space M][SCT M][IsManifold (MI n) cT M]
 [CSp M] in
private lemma z13e (g:LM n M) : Continuous (fun p:LI g × LI g=>p.1*p.2):=by
 have:LCS M:=ChartedSpace.locallyCompactSpace (Eu n) M;rw[(z1a g).continuous_iff]
 have d:Continuous (z16d (g:=g)):=(z1a g).continuous
 exact ContinuousMap.continuous_comp'.comp
  ((d.comp cSn).prodMk (d.comp cFs))
omit [SCT M][CSp M] in
private lemma z1c {g:LM n M} {φ : ℕ → LI g} (ht:Tendsto φ atTop (nhds 1)) (e:M){d:OP M (Eu n)}
 (o:d∈atlas (Eu n) M) (j:e∈d.source) :
 z179 φ e e d d (ContinuousLinearMap.id ℝ (Eu n)):=by
 have q:∀ x:M,Tendsto (fun k=>(φ k).toFun x) atTop (nhds x):=by
  intro x
  have hc:Continuous (fun ψ : LI g=>ψ.toFun x) :=
   (z133 g).comp (continuous_id.prodMk cCt)
  exact(hc.tendsto 1).comp ht
 refine⟨o,j,o,j,q e,?_⟩
 obtain⟨W⟩:=z13a g o (d.map_source j);have hδ : 0<W.δ := lTL W.r₁_pos W.r₁_le_δ
 have ap:d e∈ball (d e) W.r₁:=mBS W.r₁_pos;have hxδ : d e∈ball (d e) W.δ:=mBS hδ
 have aC:CAt (W.Exp (d e)) 0 :=
  (W.hasFDerivAt_exp_zero (d e) hxδ).continuousAt
 have aD:W.Exp (d e) 0∈ball (d e) W.r₁:=by
  rw[W.exp_zero (d e) hxδ];exact ap
 obtain⟨ρ₀,hρ₀,hρ₀s⟩:=Metric.mem_nhds_iff.mp
  (aC.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds aD))
 let ρ : ℝ:=min (ρ₀/2) (W.δ / 2);have hρ : 0<ρ := lt_min (hPs hρ₀) (hPs hδ)
 have p:cb (0:Eu n) ρ⊆ball (0:Eu n) ρ₀ :=
  cSB
   (lLL (min_le_left _ _) (hLS hρ₀))
 have hcb_δ : cb (0:Eu n) ρ⊆cb (0:Eu n) W.δ :=
  cSC
   ((min_le_right _ _).trans (hLS hδ).le)
 have aj:ContinuousOn (W.Exp (d e)) (cb (0:Eu n) ρ) :=
  fun v hv=>(z14 W hxδ
   (cSB (by linarith) (hcb_δ hv))).continuousAt.continuousWithinAt
 let K:Set M:=d.symm '' (W.Exp (d e) '' cb (0:Eu n) ρ)
 have hK:IsCompact K:=by
  refine((kCB (0:Eu n) ρ).image_of_continuousOn aj).image_of_continuousOn
   (d.continuousOn_invFun.mono ?_)
  rintro _ ⟨v,hv,rfl⟩;exact W.ball_sub (bSB W.r₁_le_δ (hρ₀s (p hv)))
 let O:Set M:=d.source∩d ⁻¹' ball (d e) W.r₁
 have hO:IsOpen O:=d.continuousOn.isOpen_inter_preimage
  d.open_source oBl
 have aE:MapsTo (z16d (1:LI g)) K O:=by
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩;have hm:W.Exp (d e) v∈ball (d e) W.r₁:=hρ₀s (p hv)
  have ak:W.Exp (d e) v∈d.target :=
   W.ball_sub (bSB W.r₁_le_δ hm)
  refine⟨d.map_target ak,?_⟩
  show d (d.symm (W.Exp (d e) v))∈ball (d e) W.r₁
  rwa[d.right_inv ak]
 have aF:Tendsto (fun k=>z16d (φ k)) atTop
  (nhds (z16d 1)) :=
  ((z1a g).continuous.tendsto 1).comp ht
 have aq:∀ᶠ k in atTop,MapsTo (φ k).toFun K O :=
  aF ((ContinuousMap.isOpen_setOfPred_mapsTo hK hO).mem_nhds aE)
 have an:Tendsto (fun k=>d ((φ k).toFun e)) atTop (nhds (d e)) :=
  (d.continuousAt j).tendsto.comp (q e)
 have ar:∀ v∈cb (0:Eu n) ρ,
  Tendsto (fun k=>fderiv ℝ (z186 (φ k).toFun d d) (d e) v)
   atTop (nhds v):=by
  intro v hv;have ac:W.Exp (d e) v∈ball (d e) W.r₁:=hρ₀s (p hv)
  have ad:W.Exp (d e) v∈d.target :=
   W.ball_sub (bSB W.r₁_le_δ ac)
  have au:d.symm (W.Exp (d e) v)∈d.source:=d.map_target ad
  have av:Tendsto
   (fun k=>d ((φ k).toFun (d.symm (W.Exp (d e) v))))
   atTop (nhds (W.Exp (d e) v)):=by
   have:=(d.continuousAt au).tendsto.comp (q (d.symm (W.Exp (d e) v)));rwa[d.right_inv ad] at this
  have aG:CAt (uncurry W.Log) (d e,W.Exp (d e) v) :=
   (z111 W ap ac).continuousAt
  have ao:=aG.tendsto.comp (an.prodMk_nhds av)
  have aH:uncurry W.Log (d e,W.Exp (d e) v)=v :=
   W.log_exp (d e) hxδ v (hcb_δ hv)
  rw[aH] at ao;refine ao.congr' ?_
  filter_upwards[aq,q e (d.open_source.mem_nhds j),
   an (Metric.isOpen_ball.mem_nhds ap)] with k hkKO hksrc hky
  let Dk:=fderiv ℝ (z186 (φ k).toFun d d) (d e)
  have ay:‖Dk v‖<W.δ:=by
   by_contra hge;rw[not_lt] at hge;have ae:0<‖Dk v‖ := lTL hδ hge;let s:ℝ:=W.δ / ‖Dk v‖
   have az:0≤s:=dNN hδ.le ae.le;have aI:s≤1:=(div_le_one ae).mpr hge
   have aA:s•v∈cb (0:Eu n) ρ:=by
    rw[mCZ,nSm,rNN az]
    exact(mul_le_of_le_one_left (nNN v) aI).trans
     (mem_closedBall_zero_iff.mp hv)
   have aw:‖Dk (s•v)‖=W.δ:=by
    rw[map_smul,nSm,rNN az,div_mul_cancel₀ W.δ ae.ne']
   have aa:(φ k).toFun (d.symm (d e))∈d.source:=by
    rwa[d.left_inv j]
   have af:d ((φ k).toFun (d.symm (d e)))∈ball (d e) W.δ:=by
    rw[d.left_inv j];exact bSB W.r₁_le_δ hky
   have ha:=z137 (φ k) o o W W hxδ (hcb_δ aA) aa af
    (mem_closedBall_zero_iff.mpr aw.le)
   rw[d.left_inv j] at ha
   have ax:d.symm (W.Exp (d e) (s•v))∈K :=
    ⟨_,⟨s•v,aA,rfl⟩,rfl⟩
   have ag:d ((φ k).toFun (d.symm (W.Exp (d e) (s•v)))) ∈
    ball (d e) W.r₁:=(hkKO ax).2
   have ah:d ((φ k).toFun (d.symm (W.Exp (d e) (s•v)))) =
    W.Exp (d ((φ k).toFun e)) (Dk (s•v)):=ha.2.2
   rw[ah] at ag
   have r:‖W.Log (d ((φ k).toFun e))
    (W.Exp (d ((φ k).toFun e)) (Dk (s•v)))‖<W.δ :=
    mem_ball_zero_iff.mp (W.log_mem _ hky _ ag)
   rw[W.log_exp _ (bSB W.r₁_le_δ hky) _ (mem_closedBall_zero_iff.mpr aw.le),aw] at r
   exact lt_irrefl _ r
  have aa:(φ k).toFun (d.symm (d e))∈d.source:=by rwa[d.left_inv j]
  have af:d ((φ k).toFun (d.symm (d e)))∈ball (d e) W.δ:=by
   rw[d.left_inv j];exact bSB W.r₁_le_δ hky
  have ha:=(z137 (φ k) o o W W hxδ (hcb_δ hv) aa af
   (mem_closedBall_zero_iff.mpr ay.le)).2.2
  rw[d.left_inv j] at ha
  change W.Log (d ((φ k).toFun e)) (z186 (φ k).toFun d d (W.Exp (d e) v))=Dk v
  rw[ha,W.log_exp _ (bSB W.r₁_le_δ hky) _ (mem_closedBall_zero_iff.mpr ay.le)]
 have al:∀ i:Fin n,
  Tendsto
   (fun k=>fderiv ℝ (z186 (φ k).toFun d d) (d e) (z17c i))
   atTop (nhds (z17c i)):=by
  intro i;let v:Eu n:=ρ•z17c i
  have hv:v∈cb (0:Eu n) ρ:=by
   rw[mCZ,nSm,rNN hρ.le];have hn:‖z17c i‖=1:=by simp[z17c]
   rw[hn,mul_one]
  have ak:=(ar v hv).const_smul ρ⁻¹
  simpa only[v,map_smul,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul] using ak
 have ai:∀ L:Eu n→L[ℝ]Eu n,
  L = ∑ i:Fin n,(z17f i).smulRight (L (z17c i)):=by
  intro L;ext w
  conv_lhs=>rw[← z175 w,map_sum]
  simp only[map_smul,FunLike.coe_sum,Finset.sum_apply,ContinuousLinearMap.smulRight_apply]
 have z:∀ i:Fin n,
  Continuous (fun u:Eu n=>(z17f i).smulRight u):=fun i =>
  ContinuousLinearMap.smulRightL ℝ (Eu n) (Eu n) (z17f i) |>.continuous
 have am:Tendsto
  (fun k=>∑ i:Fin n,(z17f i).smulRight (fderiv ℝ (z186 (φ k).toFun d d) (d e) (z17c i)))
  atTop
  (nhds (∑ i:Fin n,(z17f i).smulRight (ContinuousLinearMap.id ℝ (Eu n) (z17c i)))) :=
  tendsto_finsetSum _ fun i _ =>((z i).tendsto _).comp (al i)
 simpa only[← ai] using am
private lemma z115 (j:2≤n) (g:LM n M) (d:M) : ITG (LI g):=by
 have _ : 0<n := lTL Nat.zero_lt_two j
 have:SCT (LI g) :=
  z135 g
 have e:=z13e g;refine { continuous_mul:=e,continuous_inv:=?_ }
 refine SeqContinuous.continuous fun φ ψ hφ=>?_
 have o:Tendsto (fun k=>ψ⁻¹*φ k) atTop (nhds 1):=by
  have h:=(e.tendsto (ψ⁻¹,ψ)).comp (tendsto_const_nhds.prodMk_nhds hφ);rw[inv_mul_cancel] at h
  exact h
 have p:=z1c o d (chart_mem_atlas (Eu n) d)
  (mem_chart_source (Eu n) d)
 obtain⟨Φ,hΦpt,hΦfd,_,hΦinv⟩:=z16 p
 have hΦ1:Φ = 1 :=
  z148 Φ d (chart_mem_atlas (Eu n) d)
   (mem_chart_source (Eu n) d) hΦpt hΦfd
 rw[hΦ1,inv_one] at hΦinv;have i:=(e.tendsto (1,ψ⁻¹)).comp (hΦinv.prodMk_nhds tendsto_const_nhds)
 rw[one_mul] at i;refine i.congr fun k=>?_;change (ψ⁻¹*φ k)⁻¹*ψ⁻¹=(φ k)⁻¹
 rw[mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,mul_one]
omit [CSp M] in
private lemma z13b (g:LM n M) (e:M) {d:OP M (Eu n)} (i:d∈atlas (Eu n) M) (j:e∈d.source) :
 ContinuousOn (fun φ : LI g => fderiv ℝ (z186 φ.toFun d d) (d e))
  {φ | φ.toFun e∈d.source}:=by
 have:SCT (LI g) :=
  z135 g
 rw[continuousOn_iff_continuous_domRestrict];refine SeqContinuous.continuous fun φ ψ hφ=>?_
 have hφ':Tendsto (fun k=>(φ k).1) atTop (nhds ψ.1) :=
  continuous_subtype_val.continuousAt.tendsto.comp hφ
 have r:Tendsto (fun k=>ψ.1⁻¹*(φ k).1) atTop (nhds 1):=by
  have h:=((z13e g).tendsto (ψ.1⁻¹,ψ.1)).comp
   (tendsto_const_nhds.prodMk_nhds hφ')
  rw[inv_mul_cancel] at h;exact h
 have q:=z1c r e i j;have hJψ:=z13f ψ.1 q i ψ.2
 have o:(fun k=>ψ.1*(ψ.1⁻¹*(φ k).1))=(fun k=>(φ k).1) :=
  funext fun k=>mul_inv_cancel_left ψ.1 (φ k).1
 rw[o] at hJψ;have p:=hJψ.2.2.2.2.2;rw[cCD] at p;exact p
end IsomTopology
private lemma z153 {X Y:Type*}[TSp X] [TSp Y][FirstCountableTopology Y]{f:X→Y} (o:Continuous f)
 (i:∀(u:ℕ → X) (x:X),Tendsto (fun k=>f (u k)) atTop (nhds (f x)) → Tendsto u atTop (nhds x)) :
 IsInducing f:=by
 rw[Topology.isInducing_iff_nhds];intro x
 refine le_antisymm o.continuousAt.tendsto.le_comap fun s hs=>?_
 by_contra hnot;obtain⟨B,p⟩:=(nhds (f x)).exists_antitone_basis
 have d:∀ k:ℕ,∃ y:X,f y∈B k∧y∉s:=by
  intro k;by_contra j
  have e:f ⁻¹' B k⊆s:=fun y hy =>
   Classical.not_not.mp fun q=>j ⟨y,hy,q⟩
  exact hnot ⟨B k,p.mem k,e⟩
 choose u r z using d
 have aa:Tendsto (fun k=>f (u k)) atTop (nhds (f x)) :=
  p.toHasBasis.tendsto_right_iff.mpr fun k _ =>
   Filter.eventually_atTop.mpr ⟨k,fun m hm=>p.antitone hm (r m)⟩
 have ab:∀ᶠ k in atTop,u k∈s := i u x aa hs;obtain⟨k,hk⟩:=ab.exists;exact z k hk
private def z17a {n:ℕ}(ExpC LogC:Eu n→Eu n→Eu n) : Jet n→Jet n→Jet n:=fun p q =>
 let I₀:=ContinuousLinearMap.id ℝ (Eu n);let L₁:=I₀+p.2;let L₂:=I₀+q.2;let v := L₁ (LogC 0 q.1)
 (ExpC p.1 v,(fderiv ℝ (ExpC p.1) v).comp (L₁.comp ((fderiv ℝ (LogC 0) q.1).comp L₂)) - I₀)
private lemma z16f {n:ℕ}{ExpC LogC:Eu n→Eu n→Eu n} {r₀ δ R:ℝ}(ac:0<r₀) (hδ : 0<δ)
 (i:R<r₀) (hR_δ : R<δ)
 (e:ContDiffOn ℝ cT (uncurry ExpC) (ball 0 δ×ˢball 0 (2*δ)))
 (j:ContDiffOn ℝ cT (uncurry LogC) (ball 0 r₀×ˢball 0 r₀))
 (k:LogC 0 0=0)
 (ad:∀ x∈ball (0:Eu n) δ,ExpC x 0=x)
 (o:∀ x∈ball (0:Eu n) δ,HasFDerivAt (ExpC x) (ContinuousLinearMap.id ℝ (Eu n)) 0)
 (r:HasFDerivAt (LogC 0) (ContinuousLinearMap.id ℝ (Eu n)) 0)
 (d:∀ y∈ball (0:Eu n) r₀,ExpC 0 (LogC 0 y)=y)
 (ai:∀ a∈ball (0:Eu n) R,‖LogC 0 a‖<δ / 2)
 (ak:∀ B:Eu n→L[ℝ]Eu n,‖B‖<R → ∀ a∈ball (0:Eu n) R,
   ‖(ContinuousLinearMap.id ℝ (Eu n)+B) (LogC 0 a)‖<δ) :
 ContDiffOn ℝ cT (uncurry (z17a ExpC LogC))
  (ball 0 R×ˢball 0 R) ∧
 (∀ y∈ball (0:Jet n) R,z17a ExpC LogC 0 y=y) ∧
 (∀ x∈ball (0:Jet n) R,z17a ExpC LogC x 0=x):=by
 let I₀:Eu n→L[ℝ]Eu n:=ContinuousLinearMap.id ℝ (Eu n)
 have aa:∀ z:Jet n,z∈ball (0:Jet n) R →
  z.1∈ball (0:Eu n) R∧‖z.2‖<R:=fun z hz=>by
  rw[mem_ball,Prod.dist_eq,max_lt_iff] at hz;have h2:dist z.2 0<R:=hz.2;rw[dZR] at h2
  exact⟨hz.1,h2⟩
 refine⟨?_,?_,?_⟩
 · let Dom:Set (Jet n × Jet n):=ball 0 R×ˢball 0 R
   have ae:ContDiffOn ℝ cT (fun w:Jet n × Jet n=>w.1.1) Dom :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
   have ao:ContDiffOn ℝ cT (fun w:Jet n × Jet n=>I₀+w.1.2) Dom :=
    contDiffOn_const.add (contDiff_snd.comp contDiff_fst).contDiffOn
   have ab:ContDiffOn ℝ cT (fun w:Jet n × Jet n=>w.2.1) Dom :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
   have ax:ContDiffOn ℝ cT (fun w:Jet n × Jet n=>I₀+w.2.2) Dom :=
    contDiffOn_const.add (contDiff_snd.comp contDiff_snd).contDiffOn
   have af:ContDiffOn ℝ cT (LogC 0) (ball 0 r₀) :=
    j.comp (contDiff_const.prodMk contDiff_id).contDiffOn
     (fun a ha=>⟨mBS ac,ha⟩)
   have ag:∀ w∈Dom,w.2.1∈ball (0:Eu n) r₀:=fun w hw =>
    bSB i.le (aa w.2 hw.2).1
   have al:ContDiffOn ℝ cT (fun w:Jet n × Jet n => LogC 0 w.2.1) Dom :=
    af.comp ab ag
   have aj:ContDiffOn ℝ cT
    (fun w:Jet n × Jet n=>fderiv ℝ (LogC 0) w.2.1) Dom :=
    (af.fderiv_of_isOpen oBl (m:=cT) (by simp)).comp ab ag
   have ap:ContDiffOn ℝ cT
    (fun w:Jet n × Jet n=>(I₀+w.1.2) (LogC 0 w.2.1)) Dom :=
    ao.clm_apply al
   have ah:MapsTo
    (fun w:Jet n × Jet n=>(w.1.1,(I₀+w.1.2) (LogC 0 w.2.1)))
    Dom (ball 0 δ×ˢball 0 (2*δ)):=fun w hw=>by
    obtain⟨aq,ar⟩:=aa w.1 hw.1
    have ay:‖(I₀+w.1.2) (LogC 0 w.2.1)‖<2*δ :=
     (ak w.1.2 ar w.2.1 (aa w.2 hw.2).1).trans (by linarith)
    exact⟨bSB hR_δ.le aq,by rwa[mem_ball,dZR]⟩
   have au:ContDiffOn ℝ cT
    (fun w:Jet n × Jet n=>(z17a ExpC LogC w.1 w.2).1) Dom :=
    e.comp (ae.prodMk ap) ah
   have am:ContDiffOn ℝ cT
    (fun w:Jet n × Jet n => fderiv ℝ (ExpC w.1.1) ((I₀+w.1.2) (LogC 0 w.2.1))) Dom :=
    (z14a e).comp (ae.prodMk ap) ah
   exact au.prodMk
    ((am.clm_comp (ao.clm_comp (aj.clm_comp ax))).sub contDiffOn_const)
 · intro q hq
   have ab:q.1∈ball (0:Eu n) r₀ :=
    bSB i.le (aa q hq).1
   have az:(0:Eu n)∈ball (0:Eu n) r₀:=mBS ac;apply Prod.ext
   · change ExpC 0 ((I₀+0) (LogC 0 q.1))=q.1
     rw[add_zero,cIA];exact d q.1 ab
   · change (fderiv ℝ (ExpC 0) ((I₀+0) (LogC 0 q.1))).comp
      ((I₀+0).comp ((fderiv ℝ (LogC 0) q.1).comp (I₀+q.2))) - I₀=q.2
     rw[add_zero,cIA,cIC]
     have hv:LogC 0 q.1∈ball (0:Eu n) (2*δ):=by
      have ay:‖LogC 0 q.1‖<2*δ:=(ai q.1 (aa q hq).1).trans (by linarith)
      rwa[mem_ball,dZR]
     have am:DAt (ExpC 0) (LogC 0 q.1) :=
      (z1f e (mBS hδ) hv).differentiableAt
       z174
     have aA:DAt (LogC 0) q.1 :=
      (z1f j az ab).differentiableAt z174
     have aB:(ExpC 0 ∘ LogC 0)=ᶠ[nhds q.1] id:=by
      filter_upwards[Metric.isOpen_ball.mem_nhds ab] with u hu
      exact d u hu
     have an:(fderiv ℝ (ExpC 0) (LogC 0 q.1)).comp (fderiv ℝ (LogC 0) q.1)=I₀:=by
      rw[← fderiv_comp q.1 am aA,aB.fderiv_eq];exact fderiv_id
     rw[← ContinuousLinearMap.comp_assoc,an,cIC,add_sub_cancel_left]
 · intro p hp
   have ae:p.1∈ball (0:Eu n) δ :=
    bSB hR_δ.le (aa p hp).1
   apply Prod.ext
   · change ExpC p.1 ((I₀+p.2) (LogC 0 0))=p.1
     rw[k,map_zero,ad p.1 ae]
   · change (fderiv ℝ (ExpC p.1) ((I₀+p.2) (LogC 0 0))).comp
      ((I₀+p.2).comp ((fderiv ℝ (LogC 0) 0).comp (I₀+0))) - I₀=p.2
     rw[k,map_zero,add_zero,(o p.1 ae).fderiv,r.fderiv,cIC,cCD,cCD,add_sub_cancel_left]
private structure SJD {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M]
 (g:LM n M) (p₀:M) where
 fTG:ITG (LI g)
 t2:T2Space (LI g)
 fSC:SCT (LI g)
 fLC:LCS (LI g)
 continuous_eval :
  Continuous (fun q:LI g × M=>q.1.toFun q.2)
 fCS :
  IsClosed {φ : LI g | φ.toFun p₀=p₀}
 R:ℝ
 fRp:0<R
 U:Set (LI g)
 fOU:IsOpen U
 fMU:(1:LI g)∈U
 U₁:Set (LI g)
 fO1:IsOpen U₁
 fM1:(1:LI g)∈U₁
 fS1:U₁⊆U
 fT:LI g→Jet n
 fT1:fT 1=0
 fIT:InjOn fT U
 fMT:MapsTo fT U (ball 0 R)
 fDT:IsInducing (U.domRestrict fT)
 fCI:IsClosed (fT '' U∩cb 0 (R/2))
 fS:Jet n→Jet n→Jet n
 fSS :
  ContDiffOn ℝ cT (uncurry fS)
   (ball 0 R×ˢball 0 R)
 fZS:∀ y∈ball (0:Jet n) R,fS 0 y=y
 fSZ:∀ x∈ball (0:Jet n) R,fS x 0=x
 fTM :
  ∀ φ∈U₁,∀ ψ∈U₁,φ * ψ∈U∧fT (φ * ψ)=fS (fT φ) (fT ψ)
 V₀:Set M
 fOV:IsOpen V₀
 fMV:p₀∈V₀
 coord:M→Eu n
 fCIv:Eu n→M
 r₀:ℝ
 fR0:0<r₀
 fC0:coord p₀=0
 fCM:MapsTo coord V₀ (ball 0 r₀)
 fIM:MapsTo fCIv (ball 0 r₀) V₀
 fCL:∀ x∈V₀,fCIv (coord x)=x
 fCR:∀ y∈ball 0 r₀,coord (fCIv y)=y
 fSD :
  ContMDiffOn (MI n)
   (MI n) cT coord V₀
 fSI :
  ContMDiffOn (MI n)
   (MI n) cT
   fCIv (ball 0 r₀)
 fTF:∀ φ∈U,φ.toFun p₀∈V₀∧(fT φ).1=coord (φ.toFun p₀)
 g₀:Eu n→ₗ[ℝ]Eu n→ₗ[ℝ]ℝ
 fG0 :
  ∀ v w:Eu n,
   g₀ v w=g.toFun p₀
    (mfderiv (MI n) (MI n) fCIv 0 v)
    (mfderiv (MI n) (MI n) fCIv 0 w)
 pullback_at_p₀ :
  ∀ ψ : M→M,
   ContMDiff (MI n)
    (MI n) cT ψ →
   ψ p₀=p₀ →
   (∀ v w:Eu n,g₀ (fderiv ℝ (coord∘ψ∘fCIv) 0 v) (fderiv ℝ (coord∘ψ∘fCIv) 0 w)=g₀ v w) →
   ∀ v w:TS n p₀,
    g.toFun p₀
     (mfderiv (MI n) (MI n) ψ p₀ v)
     (mfderiv (MI n) (MI n) ψ p₀ w) =
    g.toFun p₀ v w
private lemma z12d {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M][IsManifold (MI n) cT M]
 (g:LM n M) (d:M)
 {V₀:Set M}{coord:M→Eu n}{fCIv:Eu n→M}{r₀:ℝ}
 (k:IsOpen V₀) (o:d∈V₀) (ad:0<r₀)
 (p:coord d=0) (e:fCIv 0=d)
 (aa:∀ x∈V₀,fCIv (coord x)=x)
 (r:CMO n coord V₀)
 (i:CMO n fCIv (ball 0 r₀)) :
 ∃ g₀:Eu n→ₗ[ℝ]Eu n→ₗ[ℝ]ℝ,
  (∀ v w:Eu n,g₀ v w=g.toFun d (mfd n fCIv 0 v) (mfd n fCIv 0 w)) ∧
  (∀ φ : LI g,φ.toFun d=d → ∀ v w:Eu n,g₀ (fderiv ℝ (coord∘φ.toFun∘fCIv) 0 v)
     (fderiv ℝ (coord∘φ.toFun∘fCIv) 0 w)=g₀ v w) ∧
  (∀ ψ : M→M,CMD n ψ → ψ d=d → (∀ v w:Eu n,g₀ (fderiv ℝ (coord∘ψ∘fCIv) 0 v)
     (fderiv ℝ (coord∘ψ∘fCIv) 0 w)=g₀ v w) →
   ∀ v w:TS n d,
    g.toFun d (mfd n ψ d v)
     (mfd n ψ d w)=g.toFun d v w):=by
 let Lci:Eu n→ₗ[ℝ]TS n (fCIv 0) :=
  (mfd n fCIv 0).toLinearMap
 let Lci₀:Eu n→ₗ[ℝ]TS n d:=e ▸ Lci;let g₀:Eu n→ₗ[ℝ]Eu n→ₗ[ℝ]ℝ:=(g.toFun d).compl₁₂ Lci₀ Lci₀
 have j:∀ v w:Eu n,
  g₀ v w=g.toFun d (mfd n fCIv 0 v)
   (mfd n fCIv 0 w):=fun v w=>by
  dsimp only[g₀,LinearMap.compl₁₂_apply,Lci₀,Lci];refine z177 g rfl ?_ ?_
  · revert e;generalize fCIv 0=q;intro h;subst h;rfl
  · revert e;generalize fCIv 0=q;intro h;subst h;rfl
 have ac:∀ ψ : M→M,
  CMD n ψ → ψ d=d→∀ v:Eu n,
  (mfd n fCIv 0 (fderiv ℝ (coord∘ψ∘fCIv) 0 v):Eu n) =
   (mfd n ψ d
    (mfd n fCIv 0 v):Eu n):=by
  intro ψ hψ hψ0 v
  have ab:=(i.contMDiffAt
   (bMN 0 ad)).mdifferentiableAt z174
  have ae:=(r.contMDiffAt
   (k.mem_nhds o)).mdifferentiableAt z174
  have hmψ:=(hψ d).mdifferentiableAt z174
  have ai:(coord∘ψ∘fCIv) 0=0:=by
   show coord (ψ (fCIv 0))=0;rw[e,hψ0,p]
  have hψci0:(ψ∘fCIv) 0=d:=by
   show ψ (fCIv 0)=d;rw[e,hψ0]
  have aj:MDifferentiableAt (MI n) (MI n) (coord∘ψ∘fCIv) 0 :=
   (hψci0.symm▸ae).comp (0:Eu n)
    ((e.symm▸hmψ).comp (0:Eu n) ab)
  have af:(fCIv∘(coord∘ψ∘fCIv))=ᶠ[nhds (0:Eu n)]
   ψ∘fCIv:=by
   have ho:(ψ∘fCIv) ⁻¹' V₀∈nhds (0:Eu n) :=
    (hψ.continuous.continuousAt.comp (i.continuousOn.continuousAt (bMN 0 ad))).preimage_mem_nhds
     (k.mem_nhds (hψci0.symm▸o))
   filter_upwards[ho] with u hu
   exact aa _ hu
  rw[← mfderiv_eq_fderiv];have h1:=mfderiv_comp (0:Eu n) (ai.symm▸ab) aj
  have h2:=mfderiv_comp (0:Eu n) (e.symm▸hmψ) ab
  have ag:=dCF ((h1.symm.trans af.mfderiv_eq).trans h2) v
  change (mfd n fCIv ((coord∘ψ∘fCIv) 0) (mfd n (coord∘ψ∘fCIv) 0 v):Eu n) =
   (mfd n ψ (fCIv 0) (mfd n fCIv 0 v):Eu n) at ag
  rw[ai] at ag
  have ah:∀ u:Eu n,
   (mfd n ψ (fCIv 0) u:Eu n) =
    (mfd n ψ d u:Eu n):=fun u=>by
   clear j g₀ Lci₀ Lci ag h1 h2 af aj hψci0 ai ab ae hmψ
   revert e;generalize fCIv 0=q;intro h;subst h;rfl
  exact ag.trans (ah _)
 refine⟨g₀,j,?_,?_⟩
 · intro φ hφ0 v w
   rw[j,j]
   exact(z177 (x:=d) (y:=φ.toFun d) g hφ0.symm (ac φ.toFun φ.smooth_toFun hφ0 v)
    (ac φ.toFun φ.smooth_toFun hφ0 w)).trans (φ.pullback_eq d _ _)
 · intro ψ hψ hψ0 hpres v w
   have ak:∀ z:TS n d,
    (mfd n fCIv 0
     (mfd n coord d z):Eu n)=(z:Eu n):=fun z=>by
    have ab:=(i.contMDiffAt
     (bMN 0 ad)).mdifferentiableAt z174
    have ae:=(r.contMDiffAt
     (k.mem_nhds o)).mdifferentiableAt z174
    have af:(fCIv∘coord)=ᶠ[nhds d] id:=by
     filter_upwards[k.mem_nhds o] with x hx
     exact aa x hx
    have hc:=(mfderiv_comp d (p.symm▸ab) ae).symm.trans
     (af.mfderiv_eq.trans mfderiv_id)
    have hz:=dCF hc z
    change (mfd n fCIv (coord d) (mfd n coord d z):Eu n)=(z:Eu n) at hz;rwa[p] at hz
   let v':Eu n:=mfd n coord d v;let w':Eu n:=mfd n coord d w
   have hv:(mfd n fCIv 0 v':Eu n)=(v:Eu n):=ak v;have hw:(mfd n fCIv 0 w':Eu n)=(w:Eu n):=ak w
   have hp:=hpres v' w';rw[j,j] at hp
   have hl:=z177 (x:=d) (y:=d) g rfl
    (ac ψ hψ hψ0 v') (ac ψ hψ hψ0 w')
   have an:(mfd n ψ d
    (mfd n fCIv 0 v'):Eu n) =
    (mfd n ψ d v:Eu n) :=
    congrArg (mfd n ψ d) hv
   have ao:(mfd n ψ d
    (mfd n fCIv 0 w'):Eu n) =
    (mfd n ψ d w:Eu n) :=
    congrArg (mfd n ψ d) hw
   exact(z177 (x:=d) (y:=d) g rfl an ao).symm.trans
    (hl.symm.trans (hp.trans (z177 (x:=d) (y:=d) g rfl hv hw)))
private lemma z12b {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M]{g:LM n M} [ITG (LI g)]
 [T2Space (LI g)]
 {U:Set (LI g)}
 {fT:LI g→Jet n}
 {R:ℝ}(hR:0<R) (hU:IsOpen U) (aa:1∈U) (o:fT 1=0)
 (p:InjOn fT U) (d:IsInducing (U.domRestrict fT))
 (ab:IsClosed (fT '' U∩cb 0 (R/2))) :
 LCS (LI g):=by
 let KJ:Set (Jet n):=fT '' U∩cb 0 (R/2)
 have ah:IsCompact KJ :=
  (kCB (0:Jet n) (R/2)).of_isClosed_subset ab
   inter_subset_right
 have q:Topology.IsEmbedding (U.domRestrict fT) :=
  ⟨d,fun a b ac => Subtype.ext (p a.2 b.2 ac)⟩
 let KU:Set U:=(U.domRestrict fT) ⁻¹' KJ
 have ad:IsCompact KU:=q.isCompact_iff.mpr (by
  rwa[Set.image_preimage_eq_of_subset fun z hz=>by
   rcases hz.1 with⟨φ,hφ,rfl⟩;exact⟨⟨φ,hφ⟩,rfl⟩])
 let K₁:Set (LI g) := Subtype.val '' KU;have i:IsCompact K₁:=ad.image cSV
 have j:ContinuousOn fT U :=
  continuousOn_iff_continuous_domRestrict.mpr d.continuous
 have e:K₁∈nhds (1:LI g):=by
  have ho:IsOpen {φ∈U | fT φ∈ball (0:Jet n) (R/2)} :=
   j.isOpen_inter_preimage hU oBl
  have k:(1:LI g) ∈
   {φ∈U | fT φ∈ball (0:Jet n) (R/2)} :=
   ⟨aa,by rw[o];exact mBS (hPs hR)⟩
  refine mem_of_superset (ho.mem_nhds k) ?_
  rintro φ ⟨hφU,hφb⟩;exact⟨⟨φ,hφU⟩,⟨⟨φ,hφU,rfl⟩,bSC hφb⟩,rfl⟩
 have:WeaklyLocallyCompactSpace (LI g):=by
  refine⟨fun φ=>⟨(fun ψ=>φ * ψ) '' K₁,i.image (continuous_const.mul cId),?_⟩⟩
  have ae:Continuous (fun ψ : LI g=>φ⁻¹*ψ) :=
   continuous_const.mul cId
  have k:K₁∈nhds (φ⁻¹*φ):=by rwa[inv_mul_cancel]
  have r:(fun ψ=>φ⁻¹*ψ) ⁻¹' K₁∈nhds φ :=
   ae.continuousAt.preimage_mem_nhds k
  exact mem_of_superset r fun ψ hψ =>⟨φ⁻¹*ψ,hψ,mul_inv_cancel_left φ ψ⟩
 exact inferInstance
private lemma z164 {n:ℕ}{r₀ δ R:ℝ} {ExpC LogC:Eu n→Eu n→Eu n}
 (i:0<r₀) (hδ : 0<δ) (e:R<r₀) (hR_δ : R<δ)
 (z:ContDiffOn ℝ cT (uncurry ExpC) (ball 0 δ×ˢball 0 (2*δ)))
 (aa:ContDiffOn ℝ cT (uncurry LogC) (ball 0 r₀×ˢball 0 r₀))
 {p q:Jet n}{fψ fφψ : Eu n→Eu n}
 (ab:p.1∈ball (0:Eu n) R)
 (ac:q.1∈ball (0:Eu n) R)
 (ad:‖(ContinuousLinearMap.id ℝ (Eu n)+p.2) (LogC 0 q.1)‖<δ)
 (hfψ0:fψ 0=q.1) (hfψd:DAt fψ 0)
 (hDfψ : fderiv ℝ fψ 0=ContinuousLinearMap.id ℝ (Eu n)+q.2)
 (k:fφψ=ᶠ[nhds (0:Eu n)] fun u=>ExpC p.1 ((ContinuousLinearMap.id ℝ (Eu n)+p.2) (LogC 0 (fψ u)))) :
 (fφψ 0,fderiv ℝ fφψ 0 - ContinuousLinearMap.id ℝ (Eu n)) =
  z17a ExpC LogC p q:=by
 let I₀:=ContinuousLinearMap.id ℝ (Eu n);apply Prod.ext
 · have h0:=k.self_of_nhds
   dsimp only at h0;rwa[hfψ0] at h0
 · change fderiv ℝ fφψ 0 - I₀=_
   have j:q.1∈ball (0:Eu n) r₀ :=
    bSB e.le ac
   have ae:DAt (LogC 0) q.1 :=
    (z1f (E:=Eu n) (F:=Eu n) (G:=Eu n) aa (mBS i) j).differentiableAt z174
   have af:(I₀+p.2) (LogC 0 q.1)∈ball (0:Eu n) (2*δ) :=
    z110 (E:=Eu n) (ad.trans (by linarith))
   have ag:DAt (ExpC p.1) ((I₀+p.2) (LogC 0 q.1)) :=
    (z1f (E:=Eu n) (F:=Eu n) (G:=Eu n) z (bSB hR_δ.le ab) af).differentiableAt z174
   have o:HasFDerivAt (LogC 0) (fderiv ℝ (LogC 0) q.1) (fψ 0):=by
    rw[hfψ0];exact ae.hasFDerivAt
   have r:HasFDerivAt (ExpC p.1)
    (fderiv ℝ (ExpC p.1) ((I₀+p.2) (LogC 0 q.1)))
    ((I₀+p.2) (LogC 0 (fψ 0))):=by
    rw[hfψ0];exact ag.hasFDerivAt
   have hd:=(r.comp (0:Eu n)
    ((I₀+p.2).hasFDerivAt.comp (0:Eu n)
     (o.comp (0:Eu n) hfψd.hasFDerivAt))).congr_of_eventuallyEq k
   rw[hd.fderiv,hDfψ]
   rfl
private lemma z145 {n:ℕ}{M:Type u}[TSp M][T2Space M]
 [ChartedSpace (Eu n) M][IsManifold (MI n) cT M]
 {g:LM n M}{i:M}
 {d:OP M (Eu n)}(ak:d∈atlas (Eu n) M)
 (ae:i∈d.source) (W:z16c g d (d i)){R:ℝ}
 (af:R<W.r₁) (hR_δ : R<W.δ)
 {coord:M→Eu n}{fCIv:Eu n→M}{ExpC LogC:Eu n→Eu n→Eu n}
 (p:∀ x,coord x=d x - d i)
 (k:∀ y,fCIv y=d.symm (y+d i))
 (ah:∀ x v,ExpC x v=W.Exp (x+d i) v - d i)
 (ai:∀ x y,LogC x y=W.Log (x+d i) (y+d i))
 (r:CMO n coord (d.source∩d ⁻¹' ball (d i) W.r₁))
 (o:CMO n fCIv (ball 0 W.r₁))
 (ac:ContDiffOn ℝ cT (uncurry ExpC) (ball 0 W.δ×ˢball 0 (2*W.δ)))
 (ad:ContDiffOn ℝ cT (uncurry LogC) (ball 0 W.r₁×ˢball 0 W.r₁))
 (hv_lt_δ : ∀ B:Eu n→L[ℝ]Eu n,‖B‖<R → ∀ a∈ball (0:Eu n) R,
   ‖(ContinuousLinearMap.id ℝ (Eu n)+B) (LogC 0 a)‖<W.δ)
 (aa:∀ χ : M→M,CMD n χ → χ i∈d.source → fderiv ℝ (coord∘χ∘fCIv) 0=fderiv ℝ (z186 χ d d) (d i))
 {fT:LI g→Jet n}
 (j:∀ χ,fT χ = (coord (χ.toFun i),
   fderiv ℝ (coord∘χ.toFun∘fCIv) 0 - ContinuousLinearMap.id ℝ (Eu n)))
 (φ ψ : LI g)
 (hφV:φ.toFun i∈d.source∩d ⁻¹' ball (d i) W.r₁)
 (hψV:ψ.toFun i∈d.source∩d ⁻¹' ball (d i) W.r₁)
 (az:(fT φ).1∈ball (0:Eu n) R)
 (aq:‖(fT φ).2‖<R)
 (ar:(fT ψ).1∈ball (0:Eu n) R) :
 fT (φ * ψ)=z17a ExpC LogC (fT φ) (fT ψ):=by
 let e:=d i;let I₀:=ContinuousLinearMap.id ℝ (Eu n);let V₀:Set M:=d.source∩d ⁻¹' ball e W.r₁
 have ab:0<W.r₁:=W.r₁_pos;have hδ : 0<W.δ := lTL ab W.r₁_le_δ
 have q:IsOpen V₀ :=
  d.continuousOn.isOpen_inter_preimage d.open_source oBl
 have al:fCIv 0 = i:=by
  rw[k,zero_add,d.left_inv ae]
 have aA:∀ x∈V₀,fCIv (coord x)=x:=fun x hx=>by
  rw[k,p,sub_add_cancel,d.left_inv hx.1]
 have am:∀ a:Eu n,W.Log e (a+e) = LogC 0 a:=fun a=>by
  rw[ai,zero_add]
 have hφ_form:∀ a∈ball (0:Eu n) R,
  (coord∘φ.toFun∘fCIv) a =
   ExpC (fT φ).1 ((I₀+(fT φ).2) (LogC 0 a)):=by
  intro a ha
  have an:a+e∈ball e W.r₁:=by
   have hn:=(z1e (E:=Eu n) ha).trans af;rw[mem_ball,dEN,add_sub_cancel_right];exact hn
  have hc₀_δ : e∈ball e W.δ:=mBS hδ;have ag:e∈ball e W.r₁:=mBS ab
  have hv:W.Log e (a+e)∈cb (0:Eu n) W.δ :=
   bSC (W.log_mem e ag (a+e) an)
  have au:φ.toFun (d.symm e)∈d.source:=by
   rw[d.left_inv ae];exact hφV.1
  have ap:d (φ.toFun (d.symm e))∈ball e W.δ:=by
   rw[d.left_inv ae];exact bSB W.r₁_le_δ hφV.2
  have hDφ : fderiv ℝ (z186 φ.toFun d d) e=I₀+(fT φ).2:=by
   rw[← aa φ.toFun φ.smooth_toFun hφV.1,j,add_sub_cancel]
  have hw:fderiv ℝ (z186 φ.toFun d d) e (W.Log e (a+e)) ∈
   cb (0:Eu n) W.δ :=
   z10 (E:=Eu n) (by
    rw[hDφ,am a];exact(hv_lt_δ (fT φ).2 aq a ha).le)
  have ao:=(z137 φ ak ak W W hc₀_δ hv au ap hw).2.2
  rw[W.exp_log e ag (a+e) an,hDφ,am a,d.left_inv ae] at ao
  have av:(fT φ).1+e=d (φ.toFun i):=by
   rw[j,p,sub_add_cancel]
  dsimp only[Function.comp_apply];rw[p,k,ah,av];exact congrArg (fun z=>z - e) ao
 let fψ : Eu n→Eu n:=coord∘ψ.toFun∘fCIv
 have hfψ0:fψ 0=(fT ψ).1:=by
  dsimp only[fψ,Function.comp_apply];rw[al,j]
 have hψci0:ψ.toFun (fCIv 0)∈V₀:=by rwa[al]
 have hfψ_diff:DAt fψ 0:=by
  have hm:CMA n fψ 0 :=
   (r.contMDiffAt (q.mem_nhds hψci0)).comp (0:Eu n)
    ((ψ.smooth_toFun (fCIv 0)).comp (0:Eu n) (o.contMDiffAt (bMN 0 ab)))
  exact(contMDiffAt_iff_contDiffAt.mp hm).differentiableAt z174
 have aj:(coord∘(φ * ψ).toFun∘fCIv)=ᶠ[nhds (0:Eu n)]
  fun u=>ExpC (fT φ).1 ((I₀+(fT φ).2) (LogC 0 (fψ u))):=by
  have aB:(ψ.toFun∘fCIv) ⁻¹' V₀∈nhds (0:Eu n) :=
   (ψ.smooth_toFun.continuous.continuousAt.comp (o.continuousOn.continuousAt
     (bMN 0 ab))).preimage_mem_nhds (q.mem_nhds hψci0)
  have aw:fψ 0∈ball (0:Eu n) R:=by rwa[hfψ0]
  have aC:fψ ⁻¹' ball (0:Eu n) R∈nhds (0:Eu n) :=
   hfψ_diff.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds aw)
  filter_upwards[aB,aC] with u aD aE
  have h1:fCIv (fψ u)=ψ.toFun (fCIv u):=aA _ aD;have h2:=hφ_form (fψ u) aE
  dsimp only[Function.comp_apply] at h2;rw[h1] at h2;exact h2
 have hDfψ : fderiv ℝ fψ 0=I₀+(fT ψ).2:=by
  rw[j,add_sub_cancel]
 have ax:=z164 ab hδ af hR_δ ac ad
  az ar (hv_lt_δ (fT φ).2 aq (fT ψ).1 ar) hfψ0 hfψ_diff hDfψ aj
 rw[j]
 have ay:(coord∘(φ * ψ).toFun∘fCIv) 0=coord ((φ * ψ).toFun i):=by
  dsimp only[Function.comp_apply];rw[al]
 rwa[ay] at ax
private lemma z163 {n:ℕ}{M:Type u}[TSp M][T2Space M]
 [ChartedSpace (Eu n) M][IsManifold (MI n) cT M][CSp M]
 {g:LM n M}{r:M}
 {j:OP M (Eu n)}(ad:j∈atlas (Eu n) M)
 (af:r∈j.source){r₀ R:ℝ}(ae:R<r₀)
 {V₀:Set M}{coord:M→Eu n}{fCIv:Eu n→M}
 (i:V₀⊆j.source)
 (p:MapsTo fCIv (ball 0 r₀) V₀)
 (ab:∀ x∈V₀,fCIv (coord x)=x)
 (ac:∀ y∈ball (0:Eu n) r₀,coord (fCIv y)=y)
 (o:CMO n fCIv (ball 0 r₀))
 (d:∀ χ : M→M,CMD n χ → χ r∈j.source → fderiv ℝ (coord∘χ∘fCIv) 0=fderiv ℝ (z186 χ j j) (j r))
 {fT:LI g→Jet n}
 (e:∀ χ,fT χ = (coord (χ.toFun r),
   fderiv ℝ (coord∘χ.toFun∘fCIv) 0 - ContinuousLinearMap.id ℝ (Eu n)))
 {U:Set (LI g)}
 (aa:∀ χ,χ∈U↔χ.toFun r∈V₀∧fT χ∈ball (0:Jet n) R)
 (φ : ℕ → LI g) (z:Jet n)
 (hφU:∀ k,φ k∈U) (hz:z∈ball (0:Jet n) R)
 (ag:z.1∈ball (0:Eu n) R)
 (ai:Tendsto (fun k=>fT (φ k)) atTop (nhds z)) :
 ∃ Φ : LI g,
  Φ∈U∧fT Φ = z∧Tendsto φ atTop (nhds Φ):=by
 let I₀:=ContinuousLinearMap.id ℝ (Eu n)
 have ah:z.1∈ball (0:Eu n) r₀ :=
  bSB ae.le ag
 let q:=fCIv z.1;have aj:q∈V₀:=p ah
 have hJ:z179 φ r q j j (I₀+z.2):=by
  refine⟨ad,af,ad,i aj,?_,?_⟩
  · have h1:Tendsto (fun k=>(fT (φ k)).1) atTop (nhds z.1) :=
     (continuous_fst.tendsto z).comp ai
    have ak:CAt fCIv z.1 :=
     o.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ah)
    refine(ak.tendsto.comp h1).congr fun k=>?_
    dsimp only[Function.comp_apply];rw[e];exact ab _ ((aa (φ k)).mp (hφU k)).1
  · have h2:Tendsto (fun k=>I₀+(fT (φ k)).2)
     atTop (nhds (I₀+z.2)) :=
     tendsto_const_nhds.add ((continuous_snd.tendsto z).comp ai)
    refine h2.congr fun k=>?_
    rw[e,add_sub_cancel,d (φ k).toFun (φ k).smooth_toFun (i ((aa (φ k)).mp (hφU k)).1)]
 obtain⟨Φ,hΦq,hΦfd,hΦt,_⟩:=z16 hJ;have hΦV:Φ.toFun r∈V₀:=hΦq▸aj
 have hthΦ : fT Φ = z:=by
  rw[e];apply Prod.ext
  · rw[hΦq];exact ac z.1 ah
  · dsimp only
    rw[d Φ.toFun Φ.smooth_toFun (i hΦV),hΦfd,add_sub_cancel_left]
 exact⟨Φ,(aa Φ).mpr ⟨hΦV,hthΦ.symm▸hz⟩,hthΦ,hΦt⟩
private lemma z122 {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M][IsManifold (MI n) cT M]
 {d:OP M (Eu n)}(j:d∈atlas (Eu n) M)
 {i:M}(k:i∈d.source)
 (ψ : M→M) (hψ : CMD n ψ)
 (hψp:ψ i∈d.source) :
 fderiv ℝ ((fun x=>d x - d i)∘ψ∘(fun y=>d.symm (y+d i))) 0 =
  fderiv ℝ (z186 ψ d d) (d i):=by
 let e:=d i
 have q:e∈z185 ψ d d :=
  ⟨d.map_source k,by change ψ (d.symm e)∈d.source;rwa[d.left_inv k]⟩
 have hf:=(z14e hψ j j q).differentiableAt z174
 have r:HasFDerivAt (fun z:Eu n=>z - e)
  (ContinuousLinearMap.id ℝ (Eu n)) (z186 ψ d d (0+e)):=by
  simpa using (hasFDerivAt_id (z186 ψ d d (0+e))).sub_const e
 have aa:HasFDerivAt (fun y:Eu n=>y+e)
  (ContinuousLinearMap.id ℝ (Eu n)) 0:=by
  simpa using (hasFDerivAt_id (0:Eu n)).add_const e
 have ab:HasFDerivAt (z186 ψ d d) (fderiv ℝ (z186 ψ d d) e) (0+e):=by
  rw[zero_add];exact hf.hasFDerivAt
 have o:=r.comp (0:Eu n) (ab.comp (0:Eu n) aa)
 change fderiv ℝ ((fun z:Eu n=>z - e)∘z186 ψ d d ∘ (fun y:Eu n=>y+e)) 0=_;rw[o.fderiv,cIC,cCD]
private lemma fLJD {n:ℕ}{M:Type u}[TSp M][T2Space M] [SCT M][ChartedSpace (Eu n) M]
 [IsManifold (MI n) cT M]
 [CSp M](hn:2≤n)
 (g:LM n M) (q:M) :
 Nonempty (SJD g q):=by
 have a8:ITG (LI g) :=
  z115 hn g q
 have a9:T2Space (LI g):=z17e g
 have ba:SCT (LI g) :=
  z135 g
 let d:=chartAt (Eu n) q;have ad:d∈atlas (Eu n) M:=chart_mem_atlas (Eu n) q
 have ag:q∈d.source:=mem_chart_source (Eu n) q;let e:Eu n:=d q
 obtain⟨W⟩:=z13a g ad (d.map_source ag);let r₀:ℝ:=W.r₁;have ac:0<r₀:=W.r₁_pos
 have hδ : 0<W.δ := lTL W.r₁_pos W.r₁_le_δ;let coord:M→Eu n:=fun x=>d x - e
 let fCIv:Eu n→M:=fun y=>d.symm (y+e);let V₀:Set M:=d.source∩d ⁻¹' ball e r₀
 have ah:IsOpen V₀ :=
  d.continuousOn.isOpen_inter_preimage d.open_source oBl
 have ai:q∈V₀:=⟨ag,mBS ac⟩;have ae:coord q=0:=sub_self e
 have av:fCIv 0=q:=by
  change d.symm (0+e)=q;rw[zero_add,d.left_inv ag]
 have i:∀{s:ℝ}{y:Eu n},
  y∈ball (0:Eu n) s→y+e∈ball e s :=
  fun hy=>z12c (E:=Eu n) hy
 have aA:MapsTo coord V₀ (ball 0 r₀) :=
  fun _ hx=>z14b (E:=Eu n) hx.2
 have af:MapsTo fCIv (ball 0 r₀) V₀:=by
  intro y hy;have bb:y+e∈ball e r₀ := i hy
  have aW:y+e∈d.target :=
   W.ball_sub (bSB W.r₁_le_δ bb)
  refine⟨d.map_target aW,?_⟩
  show d (d.symm (y+e))∈ball e r₀
  rwa[d.right_inv aW]
 have aa:∀ x∈V₀,fCIv (coord x)=x:=by
  intro x hx;change d.symm (d x - e+e)=x;rw[sub_add_cancel,d.left_inv hx.1]
 have am:∀ y∈ball (0:Eu n) r₀,coord (fCIv y)=y:=by
  intro y hy
  have aW:y+e∈d.target :=
   W.ball_sub (bSB W.r₁_le_δ (i hy))
  change d (d.symm (y+e)) - e=y;rw[d.right_inv aW,add_sub_cancel_right]
 have r:CMO n coord V₀:=by
  have he:CMO n d V₀ :=
   (contMDiffOn_of_mem_maximalAtlas
    (StructureGroupoid.subset_maximalAtlas _ ad)).mono inter_subset_left
  exact(contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const)).comp_contMDiffOn he
 have j :
  CMO n fCIv (ball 0 r₀) :=
  (contMDiffOn_symm_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ ad)).comp
   (contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)).contMDiffOn
   (fun y hy=>W.ball_sub (bSB W.r₁_le_δ (i hy)))
 have o:∀ ψ : M→M,
  CMD n ψ → ψ q∈d.source →
  fderiv ℝ (coord∘ψ∘fCIv) 0=fderiv ℝ (z186 ψ d d) e :=
  z122 ad ag
 let I₀:Eu n→L[ℝ]Eu n:=ContinuousLinearMap.id ℝ (Eu n)
 let fT:LI g→Jet n :=
  fun φ=>(coord (φ.toFun q),fderiv ℝ (coord∘φ.toFun∘fCIv) 0 - I₀)
 have aj:fT 1=0:=by
  apply Prod.ext
  · exact ae
  · have bc:(coord∘(1:LI g).toFun∘fCIv)
     =ᶠ[nhds (0:Eu n)] id:=by
     filter_upwards[bMN (0:Eu n) ac] with y hy
     exact am y hy
    change fderiv ℝ _ 0 - I₀=0;rw[bc.fderiv_eq,fderiv_id,sub_self]
 let ExpC:Eu n→Eu n→Eu n:=fun x v=>W.Exp (x+e) v - e
 let LogC:Eu n→Eu n→Eu n:=fun x y=>W.Log (x+e) (y+e)
 have ak:ContDiffOn ℝ cT (uncurry ExpC)
  (ball 0 W.δ×ˢball 0 (2*W.δ)) :=
  (W.smooth_exp.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
   (fun p hp=>⟨i hp.1,hp.2⟩)).sub contDiffOn_const
 have al:ContDiffOn ℝ cT (uncurry LogC)
  (ball 0 r₀×ˢball 0 r₀) :=
  W.smooth_log.comp
   ((contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const)).contDiffOn
   (fun p hp=>⟨i hp.1,i hp.2⟩)
 have au:LogC 0 0=0:=by
  dsimp only[LogC];rw[zero_add];exact W.log_self e (mBS ac)
 have aC:∀ x∈ball (0:Eu n) W.δ,ExpC x 0=x:=fun x hx=>by
  dsimp only[ExpC];rw[W.exp_zero _ (i hx),add_sub_cancel_right]
 have aK:∀ x∈ball (0:Eu n) W.δ,
  HasFDerivAt (ExpC x) I₀ 0:=fun x hx =>
  (W.hasFDerivAt_exp_zero _ (i hx)).sub_const e
 have ax:HasFDerivAt (LogC 0) I₀ 0:=by
  have a5:HasFDerivAt (fun y:Eu n=>y+e) I₀ 0 :=
   (hasFDerivAt_id (0:Eu n)).add_const e
  have hd:HasFDerivAt (W.Log (0+e)) I₀ (0+e):=by
   rw[zero_add];exact W.hasFDerivAt_log_self e (mBS ac)
  have hc:=hd.comp (0:Eu n) a5;rw[cIC] at hc;exact hc
 have aD:∀ x∈ball (0:Eu n) r₀,
  ∀ y∈ball (0:Eu n) r₀,ExpC x (LogC x y)=y:=fun x hx y hy=>by
  dsimp only[ExpC,LogC];rw[W.exp_log _ (i hx) _ (i hy),add_sub_cancel_right]
 obtain⟨ρL,hρL,hρLs⟩:=z15 (E:=Eu n) (F:=Eu n)
  (hPs hδ) ax.continuousAt au
 let R:ℝ:=min (min (r₀/2) (2⁻¹:ℝ)) ρL;have hR:0<R := lt_min (lt_min (hPs ac) (by norm_num)) hρL
 have ao:R<r₀ :=
  lLL ((min_le_left _ _).trans (min_le_left _ _)) (hLS ac)
 have hR_δ : R<W.δ := lTL ao W.r₁_le_δ
 have aS:R≤(2⁻¹:ℝ):=(min_le_left _ _).trans (min_le_right _ _)
 have aM:∀ a∈ball (0:Eu n) R,‖LogC 0 a‖<W.δ / 2:=fun a ha =>
  z1e (E:=Eu n)
   (hρLs (bSB (min_le_right _ _) ha))
 have hv_lt_δ : ∀ B:Eu n→L[ℝ]Eu n,‖B‖<R →
  ∀ a∈ball (0:Eu n) R,‖(I₀+B) (LogC 0 a)‖<W.δ:=by
  intro B hB a ha
  have be:‖I₀+B‖≤2:=by
   have h1:=nAL I₀ B;have h2:‖I₀‖≤1:=ContinuousLinearMap.norm_id_le
   have h3:‖B‖<(2⁻¹:ℝ) := lTL hB aS;linarith
  calc
   ‖(I₀+B) (LogC 0 a)‖
    ≤ ‖I₀+B‖*‖LogC 0 a‖:=(I₀+B).le_opNorm _
   _ ≤ 2*‖LogC 0 a‖:=mLR be (nNN _)
   _ < 2*(W.δ / 2):=mul_lt_mul_of_pos_left (aM a ha) zero_lt_two
   _ = W.δ:=mul_div_cancel₀ W.δ two_ne_zero
 let fS:Jet n→Jet n→Jet n:=z17a ExpC LogC
 have an:∀ z:Jet n,z∈ball (0:Jet n) R →
  z.1∈ball (0:Eu n) R∧‖z.2‖<R:=fun z hz=>by
  rw[mem_ball,Prod.dist_eq,max_lt_iff] at hz;exact⟨hz.1,z1e (E:=Eu n→L[ℝ]Eu n) hz.2⟩
 obtain⟨ay,aE,aF⟩ :=
  z16f ac hδ ao hR_δ ak al au
   aC aK ax (aD 0 (mBS ac))
   aM hv_lt_δ
 let U₀:Set (LI g):={φ | φ.toFun q∈V₀}
 have aG:IsOpen U₀ :=
  ah.preimage
   ((z133 g).comp (continuous_id.prodMk cCt))
 have ap:ContinuousOn fT U₀:=by
  have bf:ContinuousOn
   (fun φ : LI g=>coord (φ.toFun q)) U₀ :=
   ((r.continuousOn).comp (((z133 g).comp (continuous_id.prodMk cCt)).continuousOn) (fun _ h=>h))
  have bg:ContinuousOn
   (fun φ : LI g => fderiv ℝ (z186 φ.toFun d d) e - I₀) U₀ :=
   ((z13b g q ad ag).mono (fun _ h=>h.1)).sub cOCt
  refine bf.prodMk (bg.congr fun φ hφ=>?_)
  rw[o φ.toFun φ.smooth_toFun hφ.1]
 let U:Set (LI g) :=
  {φ∈U₀ | fT φ∈ball (0:Jet n) R}
 have aq:IsOpen U :=
  ap.isOpen_inter_preimage aG oBl
 have aw:(1:LI g)∈U :=
  ⟨ai,by rw[aj];exact mBS hR⟩
 have aT:MapsTo fT U (ball 0 R):=fun _ h=>h.2
 have aB:InjOn fT U:=by
  intro φ hφ ψ hψ heq;obtain⟨h1,h2⟩:=Prod.mk.inj heq
  have bh:φ.toFun q=ψ.toFun q:=by
   rw[← aa _ hφ.1,← aa _ hψ.1];exact congrArg fCIv h1
  have bi:fderiv ℝ (z186 φ.toFun d d) e =
   fderiv ℝ (z186 ψ.toFun d d) e:=by
   have:fderiv ℝ (coord∘φ.toFun∘fCIv) 0 =
    fderiv ℝ (coord∘ψ.toFun∘fCIv) 0:=sub_left_inj.mp h2
   rwa[o φ.toFun φ.smooth_toFun hφ.1.1,o ψ.toFun ψ.smooth_toFun hψ.1.1] at this
  exact z14c ad ad ag hφ.1.1 bh bi
 have ab:∀(φ : ℕ → LI g) (z:Jet n),
  (∀ k,φ k∈U)→z∈ball (0:Jet n) R →
  Tendsto (fun k=>fT (φ k)) atTop (nhds z) →
  ∃ Φ : LI g,
   Φ∈U∧fT Φ = z∧Tendsto φ atTop (nhds Φ) :=
  fun φ z hφU hz a2 =>
   z163 ad ag ao inter_subset_left af aa
    am j o (fun _ => rfl) (fun _ => Iff.rfl)
    φ z hφU hz (an z hz).1 a2
 have aN:IsInducing (U.domRestrict fT):=by
  refine z153
   (continuousOn_iff_continuous_domRestrict.mp (ap.mono fun _ h=>h.1))
   fun u x bj=>?_
  obtain⟨Φ,hΦU,hthΦ,hΦt⟩:=ab (fun k=>(u k).1) (fT x.1)
   (fun k=>(u k).2) x.2.2 bj
  have hΦx:Φ = x.1:=aB hΦU x.2 hthΦ;rw[hΦx] at hΦt
  exact Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hΦt
 have ar:IsClosed (fT '' U∩cb 0 (R/2)):=by
  refine IsSeqClosed.isClosed fun z aO hz a6=>?_
  have az:aO∈cb (0:Jet n) (R/2) :=
   Metric.isClosed_closedBall.mem_of_tendsto a6
    (Filter.Eventually.of_forall fun k=>(hz k).2)
  have aU:aO∈ball (0:Jet n) R :=
   cSB (hLS hR) az
  choose φ hφU hφz using fun k=>(hz k).1
  have a2:Tendsto (fun k=>fT (φ k)) atTop (nhds aO):=by
   simpa only[hφz] using a6
  obtain⟨Φ,hΦU,hthΦ,_⟩:=ab φ aO hφU aU a2;exact⟨⟨Φ,hΦU,hthΦ⟩,az⟩
 have bk:LCS (LI g) :=
  z12b hR aq aw aj aB aN ar
 have aP:(1,(1:LI g)) ∈
  (fun p:LI g ×
   LI g=>p.1*p.2) ⁻¹' U:=by
  change (1:LI g)*1∈U
  simpa using aw
 obtain⟨W₁,W₂,aY,aZ,a0,a1,a3⟩ := isOpen_prod_iff.mp (aq.preimage (z13e g)) 1 1 aP
 let U₁:Set (LI g):=U∩(W₁∩W₂);have aH:IsOpen U₁:=aq.inter (aY.inter aZ)
 have aL:(1:LI g)∈U₁:=⟨aw,a0,a1⟩
 have aI:∀ φ∈U₁,∀ ψ∈U₁,
  φ * ψ∈U∧fT (φ * ψ)=fS (fT φ) (fT ψ):=fun φ hφ ψ hψ=>by
  refine⟨a3 (mk_mem_prod hφ.2.1 hψ.2.2),?_⟩
  obtain⟨bl,bm⟩:=an (fT φ) hφ.1.2;obtain⟨bn,_⟩:=an (fT ψ) hψ.1.2
  exact z145 ad ag W ao hR_δ
   (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
   r j ak al hv_lt_δ o
   (fun _ => rfl) φ ψ hφ.1.1 hψ.1.1 bl bm bn
 obtain⟨g₀,aQ,_,aJ⟩ :=
  z12d g q ah ai ac ae av
   aa r j
 exact⟨{
  fTG:=a8
  t2:=a9
  fSC:=ba
  fLC:=bk
  continuous_eval:=z133 g
  fCS:=z143 g q
  R:=R
  fRp:=hR
  U:=U
  fOU:=aq
  fMU:=aw
  U₁:=U₁
  fO1:=aH
  fM1:=aL
  fS1 := inter_subset_left
  fT:=fT
  fT1:=aj
  fIT:=aB
  fMT:=aT
  fDT:=aN
  fCI:=ar
  fS:=fS
  fSS:=ay
  fZS:=aE
  fSZ:=aF
  fTM:=aI
  V₀:=V₀
  fOV:=ah
  fMV:=ai
  coord:=coord
  fCIv:=fCIv
  r₀:=r₀
  fR0:=ac
  fC0:=ae
  fCM:=aA
  fIM:=af
  fCL:=aa
  fCR:=am
  fSD:=r
  fSI:=j
  fTF:=fun _ hφ=>⟨hφ.1,rfl⟩
  g₀:=g₀
  fG0:=aQ
  pullback_at_p₀:=aJ }⟩
end
end N2
namespace N3
open Metric Filter Set Function ContinuousLinearMap
private abbrev SOH:Prop := ∀{E:Type}[NACG E][NSR E][FD E] {F:E→E}{U:Set E}{x₀:E},
  IsOpen U→x₀∈U→ContDiffOn ℝ cT F U →
  ∃(a r ε : ℝ) (Φ : E→ℝ → E),
   0<a∧0<r∧r≤a∧0<ε∧cb x₀ a⊆U ∧
   (∀ x∈ball x₀ r,Φ x 0=x) ∧
   (∀ x∈ball x₀ r,∀ t∈Icc (-ε) ε,Φ x t∈cb x₀ a) ∧
   (∀ x∈ball x₀ r,∀ t∈Icc (-ε) ε,HDW (Φ x) (F (Φ x t)) (Icc (-ε) ε) t) ∧
   ContDiffOn ℝ cT (fun x=>Φ x ε) (ball x₀ r)
private structure SLG (G:Type*)[Group G][TSp G]
 (J:Type*)[NACG J][NSR J] where
 R:ℝ
 fRp:0<R
 U:Set G
 fOU:IsOpen U
 fMU:(1:G)∈U
 U₁:Set G
 fO1:IsOpen U₁
 fM1:(1:G)∈U₁
 fS1:U₁⊆U
 fT:G→J
 fT1:fT 1=0
 fIT:InjOn fT U
 fMT:MapsTo fT U (ball 0 R)
 fDT:IsInducing (domRestrict U fT)
 fCI:IsClosed (fT '' U∩cb 0 (R/2))
 fS:J→J→J
 fSS:ContDiffOn ℝ cT (uncurry fS) (ball 0 R×ˢball 0 R)
 fZS:∀ y∈ball (0:J) R,fS 0 y=y
 fSZ:∀ x∈ball (0:J) R,fS x 0=x
 fTM:∀ a∈U₁,∀ b∈U₁,a*b∈U∧fT (a*b)=fS (fT a) (fT b)
private lemma z222:(cT:WithTop ℕ∞)≠0:=WithTop.coe_ne_zero.mpr eNZ
section StarCalc
variable {G:Type*}[Group G][TSp G]
variable {J:Type}[NACG J][NSR J]
private noncomputable def SLG.fL (D:SLG G J) (x:J):J→L[ℝ]J := fderiv ℝ (fun y=>D.fS x y) 0
private lemma z21f (D:SLG G J){x y:J} (hx:x∈ball (0:J) D.R) (hy:y∈ball (0:J) D.R) :
 CA (uncurry D.fS) (x,y) :=
 D.fSS.contDiffAt ((isOpen_ball.prod oBl).mem_nhds ⟨hx,hy⟩)
private noncomputable def z226 (D:SLG G J) (p:J × J):J→L[ℝ]J :=
 (fderiv ℝ (uncurry D.fS) p).comp (inl ℝ J J)
private noncomputable def z223 (D:SLG G J) (p:J × J):J→L[ℝ]J :=
 (fderiv ℝ (uncurry D.fS) p).comp (inr ℝ J J)
private lemma z213 (D:SLG G J){x y:J} (d:x∈ball (0:J) D.R) (e:y∈ball (0:J) D.R) :
 HasFDerivAt (fun z=>D.fS z y) (z226 D (x,y)) x:=by
 have h:HasFDerivAt (uncurry D.fS) (fderiv ℝ (uncurry D.fS) (x,y)) (x,y) :=
  ((z21f D d e).differentiableAt z222).hasFDerivAt
 exact h.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜:=ℝ) y x))
private lemma z2f (D:SLG G J){x y:J} (d:x∈ball (0:J) D.R) (e:y∈ball (0:J) D.R) :
 HasFDerivAt (fun z=>D.fS x z) (z223 D (x,y)) y:=by
 have h:HasFDerivAt (uncurry D.fS) (fderiv ℝ (uncurry D.fS) (x,y)) (x,y) :=
  ((z21f D d e).differentiableAt z222).hasFDerivAt
 exact h.comp y ((hasFDerivAt_const (𝕜:=ℝ) x y).prodMk (hasFDerivAt_id y))
private lemma z217 (D:SLG G J){x:J}(hx:x∈ball (0:J) D.R) :
 z226 D (x,0)=ContinuousLinearMap.id ℝ J :=
 (z213 D hx (mBS D.fRp)).unique <|
  (hasFDerivAt_id x).congr_of_eventuallyEq <| eOM (isOpen_ball.mem_nhds hx) fun z d=>D.fSZ z d
private lemma z216 (D:SLG G J) : ContDiffOn ℝ cT (z226 D) (ball 0 D.R×ˢball 0 D.R) :=
 ((compL ℝ J (J × J) J).flip (inl ℝ J J)).contDiff.comp_contDiffOn
  (D.fSS.fderiv_of_isOpen (isOpen_ball.prod oBl) (m:=cT) (by simp))
private lemma z215 (D:SLG G J) : ContDiffOn ℝ cT (z223 D) (ball 0 D.R×ˢball 0 D.R) :=
 ((compL ℝ J (J × J) J).flip (inr ℝ J J)).contDiff.comp_contDiffOn
  (D.fSS.fderiv_of_isOpen (isOpen_ball.prod oBl) (m:=cT) (by simp))
private lemma z21c (D:SLG G J) : ContDiffOn ℝ cT D.fL (ball 0 D.R) :=
 ((z215 D).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hx=>⟨hx,mBS D.fRp⟩).congr
  fun _ hx=>(z2f D hx (mBS D.fRp)).fderiv
private lemma z21d (D:SLG G J):D.fL 0=ContinuousLinearMap.id ℝ J:=by
 have d:(fun y=>D.fS 0 y)=ᶠ[nhds (0:J)] _root_.id :=
  eOM (bMN 0 D.fRp) D.fZS
 exact d.fderiv_eq.trans fderiv_id
private noncomputable def SLG.fLB (D:SLG G J) (v w:J):J :=
 fderiv ℝ (fun x=>D.fL x w) 0 v - fderiv ℝ (fun x=>D.fL x v) 0 w
private lemma z219 (D:SLG G J) (v w:J) :
 D.fLB v w=(fderiv ℝ D.fL 0 v) w - (fderiv ℝ D.fL 0 w) v:=by
 have d:∀ u:J,fderiv ℝ (fun x=>D.fL x u) 0 =
  (apply ℝ J u).comp (fderiv ℝ D.fL 0):=fun u =>
  ((apply ℝ J u).hasFDerivAt.comp 0 (((z21c D).contDiffAt (bMN 0 D.fRp)).differentiableAt
    z222).hasFDerivAt).fderiv
 rw[SLG.fLB,d w,d v];rfl
private lemma SLG.fBAL (D:SLG G J) (d e w:J) : D.fLB (d+e) w=D.fLB d w+D.fLB e w:=by
 simp only[z219,map_add,add_apply];abel
private lemma SLG.fBSL (D:SLG G J) (c:ℝ) (v w:J) : D.fLB (c•v) w=c•D.fLB v w:=by
 simp only[z219,map_smul,smul_apply,smul_sub]
private lemma SLG.fBAR (D:SLG G J) (v d e:J) : D.fLB v (d+e)=D.fLB v d+D.fLB v e:=by
 simp only[z219,map_add,add_apply];abel
private lemma SLG.fBSR (D:SLG G J) (c:ℝ) (v w:J) : D.fLB v (c•w)=c•D.fLB v w:=by
 simp only[z219,map_smul,smul_apply,smul_sub]
private lemma z2c (D:SLG G J) : HSF (uncurry D.fS) (fst ℝ J J+snd ℝ J J) (0,0):=by
 have d:(0:J)∈ball 0 D.R:=mBS D.fRp;have i:=(z21f D d d).hasStrictFDerivAt z222
 have j:z226 D (0,0)=ContinuousLinearMap.id ℝ J:=z217 D d
 have k:z223 D (0,0)=ContinuousLinearMap.id ℝ J :=
  (z2f D d d).fderiv.symm.trans (z21d D)
 have e:fderiv ℝ (uncurry D.fS) (0,0)=fst ℝ J J+snd ℝ J J:=by
  apply cEx;rintro⟨x,y⟩
  rw[show (x,y) = inl ℝ J J x + inr ℝ J J y by simp,map_add,map_add]
  simpa[z226,z223] using congrArg₂ (· + ·) (congrArg (· x) j) (congrArg (· y) k)
 exact e ▸ i
private lemma z27 {E F:Type*}[NACG E][NSR E] [FD E][NACG F][NSR F]
 {f:E→F}{U s:Set E}(j:IsOpen U) (o:IsCompact s) (e:Convex ℝ s)
 (d:s⊆U) (k:ContDiffOn ℝ cT f U) :
 ∃ K:ℝ,0<K∧∀ x∈s,∀ y∈s,‖f x - f y‖≤K*‖x - y‖:=by
 obtain⟨M,p⟩:=o.exists_bound_of_continuousOn
  ((k.fderiv_of_isOpen j (m:=(0:ℕ∞)) (by simp)).continuousOn.mono d)
 refine⟨max M 1,lTL zTO (le_max_right _ _),fun x q y r =>
  e.norm_image_sub_le_of_norm_hasFDerivWithin_le
   (fun z i=>((k.contDiffAt (j.mem_nhds (d i))).differentiableAt
    z222).hasFDerivAt.hasFDerivWithinAt)
   (fun z i=>(p z i).trans (le_max_left _ _)) r q⟩
private lemma z221 [FD J](D:SLG G J) : ∃ C:ℝ,1≤C ∧ (∀ x∈cb (0:J) (D.R/2),∀ y∈cb (0:J) (D.R/2),
   ‖D.fL x - D.fL y‖≤C*‖x - y‖) ∧
  (∀ x∈cb (0:J) (D.R/2),‖D.fL x‖≤C) ∧
  (∀ x∈cb (0:J) (D.R/2),∀ y∈cb (0:J) (D.R/2),‖D.fS x y - x - D.fL x y‖≤C*‖y‖^2) ∧
  (∀ e∈cb (0:J) (D.R/2),∀ i∈cb (0:J) (D.R/2),∀ y∈cb (0:J) (D.R/2),
   ‖D.fS e y - D.fS i y - (e - i)‖≤C*‖y‖*‖e - i‖):=by
 let B:=cb (0:J) (D.R/2);have af:(0:J)∈B:=mCS (hPs D.fRp).le;have k:B⊆ball 0 D.R:=cSB (hLS D.fRp)
 have j:IsCompact B:=kCB 0 _;have d:Convex ℝ B:=convex_closedBall 0 _
 obtain⟨K₁,_,u⟩:=z27 oBl j d k (z21c D)
 obtain⟨M,hM⟩:=j.exists_bound_of_continuousOn ((z21c D).continuousOn.mono k)
 have ag:B×ˢB⊆ball 0 D.R×ˢball 0 D.R := Set.prod_mono k k
 obtain⟨K₂,_,aa⟩:=z27 (isOpen_ball.prod oBl) (j.prod j)
  (d.prod d) ag (z215 D)
 obtain⟨K₃,_,ab⟩:=z27 (isOpen_ball.prod oBl) (j.prod j)
  (d.prod d) ag (z216 D)
 let C:=max (max (max K₁ M) (max K₂ K₃)) 1;have ah:1≤C := le_max_right _ _
 have ai:K₁≤C:=((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
 have aj:M≤C:=((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
 have ak:K₂≤C:=((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
 have al:K₃≤C:=((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
 refine⟨C,ah,fun x p y hy=>(u x p y hy).trans (mLR ai
  (nNN _)),fun x p=>(hM x p).trans aj,fun x p y hy=>?_,
  fun e ac i ad y hy=>?_⟩
 · have r:cb (0:J) ‖y‖⊆B :=
    cSC (by simpa using hy)
   have q:=(convex_closedBall (0:J) ‖y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f:=fun z=>D.fS x z - D.fL x z) (C:=C*‖y‖)
    (fun z o=>((z2f D (k p) (k (r o))).sub (D.fL x).hasFDerivAt).hasFDerivWithinAt)
    (fun z o=>by
     rw[show D.fL x=z223 D (x,0) from (z2f D (k p) (mBS D.fRp)).fderiv]
     have h:=aa (x,z) ⟨p,r o⟩ (x,0) ⟨p,af⟩
     have am:‖((x,z) - (x,(0:J)))‖≤‖y‖:=by simpa using mem_closedBall_zero_iff.mp o
     exact h.trans (mul_le_mul ak am (nNN _) (zero_le_one.trans ah)))
    (show (0:J)∈cb 0 ‖y‖ by simp)
    (show y∈cb (0:J) ‖y‖ by simp)
   rw[D.fSZ x (k p),map_zero,sub_zero,sub_zero,sub_right_comm,mul_assoc,← sq] at q;exact q
 · have q:=d.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f:=fun z=>D.fS z y - z) (C:=C*‖y‖)
    (fun z o=>((z213 D (k o) (k hy)).sub (hasFDerivAt_id z)).hasFDerivWithinAt)
    (fun z o=>by
     rw[← z217 D (k o)];have h:=ab (z,y) ⟨o,hy⟩ (z,0) ⟨o,af⟩
     have an:‖((z,y) - (z,(0:J)))‖=‖y‖:=by simp
     rw[an] at h
     exact h.trans (mLR al (nNN y))) ad ac
   simpa[sub_sub_sub_comm] using q
private lemma z2a (D:SLG G J){V:Set G}(p:V∈nhds (1:G)) :
 ∃ r:ℝ,0<r∧r≤D.R/2∧∀ g∈D.U,D.fT g∈cb 0 r→g∈V:=by
 have j:{x:D.U | x.1∈V}∈nhds ⟨1,D.fMU⟩:=continuous_subtype_val.continuousAt p
 rw[D.fDT.nhds_eq_comap,mem_comap] at j;rcases j with⟨O,k,d⟩
 simp only[domRestrict_apply,D.fT1] at k;obtain⟨r,o,e⟩:=Metric.mem_nhds_iff.mp k
 refine⟨min (r/2) (D.R/2),lt_min (hPs o) (hPs D.fRp),min_le_right _ _,
  fun g q i=>d (a:=⟨g,q⟩) (e (mem_ball.mpr (lLL
   (mem_closedBall.mp i) (lLL (min_le_left _ _) (hLS o)))))⟩
private lemma z24 (D:SLG G J){ι : Type*}{l:Filter ι} {f:ι → G}{a:G}(o:a∈D.U) (p:∀ᶠ i in l,f i∈D.U)
 (q:Tendsto (fun i=>D.fT (f i)) l (nhds (D.fT a))) :
 Tendsto f l (nhds a):=by
 intro V hV;have k:{x:D.U | x.1∈V}∈nhds ⟨a,o⟩:=continuous_subtype_val.continuousAt hV
 rw[D.fDT.nhds_eq_comap,mem_comap] at k;rcases k with⟨O,r,d⟩
 exact(p.and (q.eventually r)).mono fun i ⟨e,j⟩=>d (a:=⟨f i,e⟩) j
private lemma z21 (D:SLG G J){ι : Type*}{l:Filter ι} {f:ι → G}(j:Tendsto f l (nhds 1)) :
 Tendsto (fun i=>D.fT (f i)) l (nhds 0):=by
 intro O hO
 have k:(domRestrict D.U D.fT) ⁻¹' O∈nhds ⟨1,D.fMU⟩ :=
  D.fDT.continuous.continuousAt (by simpa[D.fT1] using hO)
 rw[nhds_subtype_eq_comap,mem_comap] at k;rcases k with⟨W,o,d⟩
 exact((j.eventually (D.fOU.mem_nhds D.fMU)).and (j.eventually o)).mono
  fun i ⟨p,e⟩=>d (a:=⟨f i,p⟩) e
private lemma z211 (D:SLG G J){g:G}(hg:g∈D.U) : CAt D.fT g:=fun O hO=>by
 have i:(domRestrict D.U D.fT) ⁻¹' O∈nhds ⟨g,hg⟩ :=
  D.fDT.continuous.continuousAt hO
 rw[nhds_subtype_eq_comap,mem_comap] at i;rcases i with⟨V,j,d⟩;change D.fT ⁻¹' O∈nhds g
 exact mem_of_superset (inter_mem (D.fOU.mem_nhds hg) j) fun a ⟨k,e⟩=>d (a:=⟨a,k⟩) e
private lemma z23 [ITG G](D:SLG G J) {h:ℕ → ℝ}{g:ℕ → G}{v:J}(j:∀ k,0<h k)
 (hg:Tendsto g atTop (nhds 1))
 (hv:Tendsto (fun k=>(h k)⁻¹•D.fT (g k)) atTop (nhds v)) :
 Tendsto (fun k=>(h k)⁻¹•D.fT ((g k)⁻¹)) atTop (nhds (-v)):=by
 have hd:=(z2c D).hasFDerivAt;have o:Tendsto (fun k=>(g k)⁻¹) atTop (nhds 1):=by simpa using hg.inv
 have ad:=z21 D hg;have p:=z21 D o
 have d:∀(ε : ℝ),0<ε → ∀ᶠ k in atTop,
  ‖D.fT (g k)+D.fT ((g k)⁻¹)‖≤ε * (‖D.fT (g k)‖+‖D.fT ((g k)⁻¹)‖):=by
  intro ε hε
  filter_upwards[Asymptotics.isLittleO_iff.mp hd.isLittleO hε |> (ad.prodMk_nhds p).eventually,
   hg (D.fO1.mem_nhds D.fM1),
   o (D.fO1.mem_nhds D.fM1)] with k z h1 h2
  have h0:D.fS (D.fT (g k)) (D.fT ((g k)⁻¹))=0:=by
   rw[← (D.fTM _ h1 _ h2).2,mul_inv_cancel,D.fT1]
  have ae:‖(D.fT (g k),D.fT ((g k)⁻¹))‖ ≤
   ‖D.fT (g k)‖+‖D.fT ((g k)⁻¹)‖ :=
   max_le (le_add_of_nonneg_right (nNN _)) (le_add_of_nonneg_left (nNN _))
  have af:‖D.fT (g k)+D.fT ((g k)⁻¹)‖ ≤
   ε * ‖(D.fT (g k),D.fT ((g k)⁻¹))‖:=by
   rw[← norm_neg (D.fT (g k)+D.fT ((g k)⁻¹))];simpa[h0,D.fSZ 0 (mBS D.fRp),neg_add] using z
  exact af.trans (mLL ae hε.le)
 have q:∀ᶠ k in atTop,‖(h k)⁻¹•D.fT ((g k)⁻¹)‖≤3*(‖v‖+1):=by
  filter_upwards[d (1/2) (by norm_num),
   hv (bMN v zTO)] with k z e
  have hn:‖D.fT ((g k)⁻¹)‖≤3*‖D.fT (g k)‖:=by
   have r:=norm_sub_norm_le (D.fT ((g k)⁻¹)) (-D.fT (g k))
   rw[sub_neg_eq_add,add_comm,norm_neg] at r;linarith
  have i:‖(h k)⁻¹•D.fT (g k)‖≤‖v‖+1:=by
   have:=norm_sub_norm_le ((h k)⁻¹•D.fT (g k)) v;have:=mem_ball_iff_norm.mp e;linarith
  rw[nSm,rNN (inv_nonneg.mpr (j k).le)] at i ⊢
  exact(mLL hn (inv_nonneg.mpr (j k).le)).trans
   (by linarith)
 have u:Tendsto (fun k=>(h k)⁻¹•(D.fT (g k)+D.fT ((g k)⁻¹)))
  atTop (nhds 0):=by
  rw[Metric.tendsto_atTop];intro ε hε;let η:=ε / (6*(‖v‖+1))
  have hη : 0<η:=div_pos hε (by positivity)
  obtain⟨N,hN⟩:=Filter.eventually_atTop.mp<|(d η hη).and <| q.and (hv (bMN v zTO))
  refine⟨N,fun k z=>?_⟩
  rcases hN k z with⟨hs,ag,e⟩
  have i:‖(h k)⁻¹•D.fT (g k)‖≤‖v‖+1:=by
   have:=norm_sub_norm_le ((h k)⁻¹•D.fT (g k)) v;have:=mem_ball_iff_norm.mp e;linarith
  rw[dZR,nSm,rNN (inv_nonneg.mpr (j k).le)];have h1:=mLL hs (inv_nonneg.mpr (j k).le)
  rw[← mul_assoc,mul_comm (h k)⁻¹ η,mul_assoc,mul_add] at h1
  rw[nSm,rNN (inv_nonneg.mpr (j k).le)] at i ag
  have am:(h k)⁻¹*‖D.fT (g k)+D.fT ((g k)⁻¹)‖≤η * (4*(‖v‖+1)) :=
   h1.trans (mLL (by linarith) hη.le)
  have:η * (6*(‖v‖+1))=ε:=div_mul_cancel₀ ε (by positivity)
  linarith [mul_pos hη (add_pos_of_nonneg_of_pos (nNN v) zTO)]
 have:=u.sub hv;simpa[smul_add] using this
private lemma z212 {E:Type*}[NACG E][NSR E] {F:E→E}{s:Set E}{K:NNReal}(p:LipschitzOnWith K F s)
 {a b j:ℝ}(o:j∈Icc a b){α β : ℝ → E}
 (hαs:∀ t∈Icc a b,α t∈s) (hβs:∀ t∈Icc a b,β t∈s)
 (hαd:∀ t∈Icc a b,HDW α (F (α t)) (Icc a b) t)
 (hβd:∀ t∈Icc a b,HDW β (F (β t)) (Icc a b) t)
 (r:α j=β j):EqOn α β (Icc a b):=by
 intro t z;rcases le_total j t with q | q
 · have e:Icc j t⊆Icc a b:=Icc_subset_Icc o.1 z.2
   have k:Ico j t⊆Icc a b:=Ico_subset_Icc_self.trans e
   exact ODE_solution_unique_of_mem_Icc_right (v:=fun _ => F) (fun _ _ => p)
    (fun u i=>(hαd u (e i)).continuousWithinAt.mono e)
    (fun u i=>((hαd u (k i)).mono e).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem i))
    (fun u i=>hαs u (k i))
    (fun u i=>(hβd u (e i)).continuousWithinAt.mono e)
    (fun u i=>((hβd u (k i)).mono e).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem i))
    (fun u i=>hβs u (k i)) r ⟨q,le_rfl⟩
 · have e:Icc t j⊆Icc a b:=Icc_subset_Icc z.1 o.2
   have k:Ioc t j⊆Icc a b:=Ioc_subset_Icc_self.trans e
   exact ODE_solution_unique_of_mem_Icc_left (v:=fun _ => F) (fun _ _ => p)
    (fun u i=>(hαd u (e i)).continuousWithinAt.mono e)
    (fun u i=>((hαd u (k i)).mono e).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem i))
    (fun u i=>hαs u (k i))
    (fun u i=>(hβd u (e i)).continuousWithinAt.mono e)
    (fun u i=>((hβd u (k i)).mono e).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem i))
    (fun u i=>hβs u (k i)) r ⟨le_rfl,q⟩
private lemma z22 [FD J](an:SOH) (D:SLG G J) : ∃(δ₀ C:ℝ) (e:J→ℝ → J),0<δ₀∧1≤C ∧
  (∀ v∈cb (0:J) δ₀,e v 0=0) ∧
  (∀ v∈cb (0:J) δ₀,∀ t∈Icc (-1:ℝ) 1,e v t∈cb (0:J) (D.R/2) ∧ ‖e v t‖≤C * |t| * ‖v‖ ∧
   HDW (e v) (D.fL (e v t) v) (Icc (-1:ℝ) 1) t) ∧
  (∀ v∈cb (0:J) δ₀,∀ c∈Icc (-1:ℝ) 1,∀ t∈Icc (-1:ℝ) 1,e (c•v) t=e v (c*t)) ∧
  ContDiffOn ℝ cT (fun v=>e v 1) (ball (0:J) (2*δ₀)) ∧
  (∀(v:J){a b o:ℝ},o∈Icc a b→∀{α β : ℝ → J},(∀ t∈Icc a b,α t∈cb (0:J) (D.R/2)) →
   (∀ t∈Icc a b,β t∈cb (0:J) (D.R/2)) →
   (∀ t∈Icc a b,HDW α (D.fL (α t) v) (Icc a b) t) →
   (∀ t∈Icc a b,HDW β (D.fL (β t) v) (Icc a b) t) →
   α o=β o→EqOn α β (Icc a b)):=by
 obtain⟨C,ao,ap,av,_,_⟩:=z221 D;have aD:0<C := lTL zTO ao
 let U:Set (J × J):=ball (0:J) (D.R/2)×ˢuniv;let F:J × J→J × J:=fun p=>(D.fL p.1 p.2,0)
 have aw:ContDiffOn ℝ cT F U:=by
  have hl:ContDiffOn ℝ cT (fun p:J × J=>D.fL p.1) U :=
   ((z21c D).mono (bSB (hLS D.fRp).le)).comp
    contDiff_fst.contDiffOn (fun p hp=>hp.1)
  exact(hl.clm_apply contDiff_snd.contDiffOn).prodMk contDiffOn_const
 obtain⟨a,r,ε,Φ,_,hr,_,hε,haU,hΦ0,hΦm,hΦd,hΦs⟩ :=
  an (x₀:=((0:J),(0:J))) (isOpen_ball.prod isOpen_univ)
   ⟨mBS (hPs D.fRp),trivial⟩ aw
 let δ₀:=ε * r/2;have hδ₀:0<δ₀:=hPs (mul_pos hε hr);let e:J→ℝ → J:=fun v t=>(Φ (0,ε⁻¹•v) (ε * t)).1
 have ai:∀{v:J},‖v‖<2*δ₀→((0:J),ε⁻¹•v)∈ball (0:J × J) r:=by
  intro v hv;have:2*δ₀=ε * r:=mul_div_cancel₀ _ two_ne_zero;rw[this] at hv
  rw[mBZ,Prod.norm_mk,norm_zero,nSm,
   rNN (inv_nonneg.mpr hε.le),max_eq_right (by positivity)]
  exact(inv_mul_lt_iff₀ hε).mpr hv
 have ad:∀(v:J){j k o:ℝ},o∈Icc j k→∀{α β : ℝ → J},
  (∀ t∈Icc j k,α t∈cb (0:J) (D.R/2)) →
  (∀ t∈Icc j k,β t∈cb (0:J) (D.R/2)) →
  (∀ t∈Icc j k,HDW α (D.fL (α t) v) (Icc j k) t) →
  (∀ t∈Icc j k,HDW β (D.fL (β t) v) (Icc j k) t) →
  α o=β o→EqOn α β (Icc j k):=by
  intro v j k o aj α β hαs hβs hαd hβd h0
  have hl:LipschitzOnWith (C*‖v‖).toNNReal (fun x=>D.fL x v)
   (cb 0 (D.R/2)):=by
   rw[lipschitzOnWith_iff_norm_sub_le];intro x hx y hy
   rw[Real.coe_toNNReal _ (by positivity),← sub_apply]
   exact(le_opNorm (D.fL x - D.fL y) v).trans
    ((mLR (ap x hx y hy) (nNN v)).trans_eq (by ring))
  exact z212 hl aj hαs hβs hαd hβd h0
 have i:∀ v∈ball (0:J) (2*δ₀),∀ t∈Icc (-1:ℝ) 1,
  e v t∈cb (0:J) (D.R/2) ∧
  HDW (e v) (D.fL (e v t) v) (Icc (-1:ℝ) 1) t:=by
  intro v hv t ht;have hp:=ai (mem_ball_zero_iff.mp hv)
  have ac:MapsTo (fun s:ℝ=>ε * s) (Icc (-1) 1) (Icc (-ε) ε) :=
   fun s hs=>⟨by nlinarith [hs.1],by nlinarith [hs.2]⟩
  have aq:∀ s∈Icc (-ε) ε,(Φ (0,ε⁻¹•v) s).2=ε⁻¹•v:=by
   intro s hs
   have ay:∀ u∈Icc (-ε) ε,
    HDW (fun q=>(Φ (0,ε⁻¹•v) q).2) 0 (Icc (-ε) ε) u :=
    fun u hu=>(snd ℝ J J).hasFDerivAt.comp_hasDerivWithinAt u (hΦd _ hp u hu)
   have ah:=(convex_Icc (-ε) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun q=>(Φ (0,ε⁻¹•v) q).2) (C:=0) (fun u hu=>ay u hu)
    (fun _ _ => by simp) ⟨by linarith,hε.le⟩ hs
   simp only[zero_mul,norm_le_zero_iff,sub_eq_zero,hΦ0 _ hp] at ah;exact ah
  have ar:e v t∈cb 0 (D.R/2) :=
   bSC (haU (hΦm _ hp _ (ac ht))).1
  have aA:=((fst ℝ J J).hasFDerivAt.comp_hasDerivWithinAt (ε * t)
   (hΦd _ hp _ (ac ht))).scomp t
   (((hasDerivAt_id t).const_mul ε).hasDerivWithinAt) ac
  exact⟨ar,by simpa[comp_def,e,F,aq _ (ac ht),smul_smul,
   mul_inv_cancel₀ hε.ne'] using aA⟩
 have ag:∀ v∈ball (0:J) (2*δ₀),e v 0=0:=fun v hv=>by
  simp[e,hΦ0 _ (ai (mem_ball_zero_iff.mp hv))]
 have z:cb (0:J) δ₀⊆ball 0 (2*δ₀) :=
  cSB (by linarith)
 refine⟨δ₀,C,e,hδ₀,ao,fun v hv=>ag v (z hv),fun v hv t ht=>?_,fun v hv c hc t ht=>?_,?_,ad⟩
 · refine⟨(i v (z hv) t ht).1,?_,(i v (z hv) t ht).2⟩
   have ae:uIcc 0 t⊆Icc (-1) 1 :=
    uIcc_subset_Icc ⟨by norm_num,by norm_num⟩ ht
   have au:=(convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=e v) (C:=C*‖v‖)
    (fun s hs=>(i v (z hv) s (ae hs)).2.mono ae)
    (fun s hs=>(le_opNorm _ v).trans (mLR (av _ (i v (z hv) s (ae hs)).1) (nNN v)))
    left_mem_uIcc right_mem_uIcc
   rw[ag v (z hv),sub_zero,sub_zero,rNA] at au;exact au.trans_eq (by ring)
 · have ak:c•v∈cb (0:J) δ₀:=by
    rw[mCZ,nSm,rNA];have : |c|≤1:=abs_le.mpr hc
    exact(mul_le_of_le_one_left (nNN v) this).trans (mem_closedBall_zero_iff.mp hv)
   have al:MapsTo (fun s:ℝ=>c*s) (Icc (-1) 1) (Icc (-1) 1):=fun s hs =>
    abs_le.mp (by rw[abs_mul];exact mul_le_one₀ (abs_le.mpr hc) (abs_nonneg _) (abs_le.mpr hs))
   exact ad (c•v) (show (0:ℝ)∈Icc (-1) 1 from ⟨by norm_num,by norm_num⟩)
    (fun s hs=>(i _ (z ak) s hs).1)
    (fun s hs=>(i v (z hv) _ (al hs)).1)
    (fun s hs=>(i _ (z ak) s hs).2)
    (fun s hs=>by
     have hd:=(i v (z hv) (c*s) (al hs)).2.scomp s
      (((hasDerivAt_id s).const_mul c).hasDerivWithinAt) al
     simpa[comp_def,map_smul] using hd)
    (by simp[ag _ (z ak),ag v (z hv)]) ht
 · have aB:CF (fun v:J=>((0:J),ε⁻¹•v)) :=
    contDiff_const.prodMk (contDiff_const.smul contDiff_id)
   have h1:=contDiff_fst.comp_contDiffOn (hΦs.comp aB.contDiffOn
    fun v hv=>ai (mem_ball_zero_iff.mp hv))
   simpa[e,comp_def] using h1
private def SLG.fOP (D:SLG G J) (v:J) (γ : ℝ → G):Prop :=
 Continuous γ∧γ 0=1∧(∀ s t:ℝ,γ (s+t)=γ s*γ t)∧HDA (D.fT∘γ) v 0
private lemma z220 [ITG G][FD J] (D:SLG G J){δ₀ C r_u δ_e:ℝ}{d:J→ℝ → J}
 (aU:1≤C) (ac:0<r_u) (aV:r_u≤D.R/2)
 (ad:∀ g∈D.U,D.fT g∈cb 0 r_u→g∈D.U₁)
 (hδ_e:δ_e≤δ₀) (hCδ : C*δ_e≤r_u/2)
 (aW:∀ v∈cb (0:J) δ₀,d v 0=0)
 (i:∀ v∈cb (0:J) δ₀,∀ t∈Icc (-1:ℝ) 1,d v t∈cb (0:J) (D.R/2) ∧ ‖d v t‖≤C * |t| * ‖v‖ ∧
  HDW (d v) (D.fL (d v t) v) (Icc (-1:ℝ) 1) t)
 {C₁:ℝ}(ag:1≤C₁)
 (aI:∀ x∈cb (0:J) (D.R/2),∀ y∈cb (0:J) (D.R/2),‖D.fL x - D.fL y‖≤C₁*‖x - y‖)
 (aJ:∀ x∈cb (0:J) (D.R/2),‖D.fL x‖≤C₁)
 (ax:∀ x∈cb (0:J) (D.R/2),∀ y∈cb (0:J) (D.R/2),‖D.fS x y - x - D.fL x y‖≤C₁*‖y‖^2)
 (ay:∀ x₁∈cb (0:J) (D.R/2),∀ x₂∈cb (0:J) (D.R/2),∀ y∈cb (0:J) (D.R/2),
  ‖D.fS x₁ y - D.fS x₂ y - (x₁ - x₂)‖≤C₁*‖y‖*‖x₁ - x₂‖)
 {w:J}(hw:w∈cb (0:J) δ_e)
 {h:ℕ → ℝ}{g:ℕ → G}(j:∀ k,0<h k) (az:Tendsto h atTop (nhds 0))
 (aX:Tendsto g atTop (nhds 1))
 (aK:Tendsto (fun k=>(h k)⁻¹•D.fT (g k)) atTop (nhds w))
 {t:ℝ}(ht:t∈Icc (0:ℝ) 1) :
 ∃ a∈D.U₁,D.fT a=d w t ∧
  Tendsto (fun k=>g k ^ ⌊t/h k⌋₊) atTop (nhds a):=by
 have r:w∈cb (0:J) δ₀:=cSC hδ_e hw;have aY:‖w‖≤δ_e:=mem_closedBall_zero_iff.mp hw;let M:=‖w‖+1
 let K:=C₁*M
 let η : ℕ → ℝ:=fun k =>
  (C₁+C₁^2)*M^2*h k+C₁*‖(h k)⁻¹•D.fT (g k) - w‖
 have hη0:Tendsto η atTop (nhds 0):=by
  have h1:Tendsto (fun k=>‖(h k)⁻¹•D.fT (g k) - w‖) atTop (nhds 0):=by
   simpa using (aK.sub_const w).norm
  simpa[η] using (az.const_mul ((C₁+C₁^2)*M^2)).add (h1.const_mul C₁)
 have aA:0≤K:=mNN (zero_le_one.trans ag) (by positivity)
 have e:0≤C₁:=zero_le_one.trans ag
 have hη_nn:∀ k,0≤η k:=fun k =>
  aNN (mNN (mNN (aNN e (sq_nonneg C₁)) (sq_nonneg M)) (j k).le)
   (mNN e (nNN _))
 have ap:∀ s∈Icc (0:ℝ) 1,‖d w s‖≤r_u/2:=fun s z =>
  ((i w r s ⟨by linarith [z.1],z.2⟩).2.1).trans<|by
   have aL:0≤C:=zero_le_one.trans aU;rw[aNNg z.1]
   exact((mLR (mul_le_of_le_one_right aL z.2) (nNN w)).trans (mLL aY aL)).trans hCδ
 have aB:∀ᶠ k in atTop,g k ^ ⌊t/h k⌋₊∈D.U₁ ∧
  ‖D.fT (g k ^ ⌊t/h k⌋₊) - d w (⌊t/h k⌋₊ * h k)‖≤η k*Real.exp K:=by
  filter_upwards[aX (D.fO1.mem_nhds D.fM1),aK (bMN w zTO),
   az (bMN 0 (div_pos (hPs ac) (show 0<M by positivity))),
   (by simpa using hη0.mul_const (Real.exp K) :
    Tendsto (fun k=>η k*Real.exp K) atTop (nhds 0))
    (bMN 0 (hPs ac))] with k hgk hwk hhk hηk
  have aM:‖D.fT (g k)‖≤M*h k:=by
   have h1:‖(h k)⁻¹•D.fT (g k)‖≤M:=by
    have:=norm_sub_norm_le ((h k)⁻¹•D.fT (g k)) w;have:=mem_ball_iff_norm.mp hwk;linarith
   rw[nSm,rNN (inv_nonneg.mpr (j k).le)] at h1;exact(inv_mul_le_iff₀' (j k)).mp h1
  have av:D.fT (g k)∈cb 0 (D.R/2):=by
   rw[mCZ]
   have h1:h k<r_u/2/M:=by
    simpa[rNN (j k).le] using mem_ball_zero_iff.mp hhk
   have:M*h k<r_u/2:=(lt_div_iff₀' (by positivity)).mp h1
   linarith
  have hηlt:η k*Real.exp K<r_u/2:=by
   have h1:=mem_ball_zero_iff.mp hηk;rwa[rNN (mNN (hη_nn k) (Real.exp_nonneg K))] at h1
  have q:∀{u:ℝ},0≤u→u≤1→u*η k*Real.exp (K*u)≤η k*Real.exp K:=by
   intro u _ hu1
   calc
    u*η k*Real.exp (K*u)≤η k*Real.exp (K*u) :=
     mLR (mul_le_of_le_one_left (hη_nn k) hu1) (Real.exp_nonneg _)
    _ ≤ η k*Real.exp K := mLL (Real.exp_le_exp.mpr (mul_le_of_le_one_right aA hu1)) (hη_nn k)
  have aN:∀ m≤⌊t/h k⌋₊,g k^m∈D.U₁ ∧
   ‖D.fT (g k^m) - d w (m*h k)‖ ≤
    (m:ℝ)*h k*η k*Real.exp (K*(m*h k)):=by
   intro m hm
   induction m with
   | zero=>simp[D.fM1,D.fT1,aW w r]
   | succ m ih =>
    have aO:((m+1:ℕ):ℝ)*h k≤1 :=
     ((Nat.floor_le (dNN ht.1 (j k).le)).trans'
      (Nat.cast_le.mpr hm)|>(le_div_iff₀ (j k)).mp).trans ht.2
    have aC:(m:ℝ)*h k≤((m+1:ℕ):ℝ)*h k:=by
     push_cast;linarith [j k]
    have aa:(m:ℝ)*h k∈Icc (0:ℝ) 1 :=
     ⟨mNN m.cast_nonneg (j k).le,aC.trans aO⟩
    have ai:((m+1:ℕ):ℝ)*h k∈Icc (0:ℝ) 1 :=
     ⟨mNN (nCN _) (j k).le,aO⟩
    rcases ih (nLS hm) with⟨aP,aZ⟩;have aj:=D.fTM _ aP _ hgk;let p:=D.fT (g k^m);let x:=D.fT (g k)
    let y:=d w (m*h k);let y':=d w (((m+1:ℕ):ℝ)*h k);have aT:=q aa.1 aa.2
    have a0:p∈cb 0 (D.R/2):=by
     rw[mCZ];have:=norm_sub_norm_le p y;linarith [ap _ aa]
    have aq:y∈cb 0 (D.R/2):=(i w r _ ⟨by linarith [aa.1],aa.2⟩).1
    have e1:‖D.fS p x - D.fS y x - (p - y)‖≤K*h k*‖p - y‖ :=
     (ay p a0 y aq x av).trans<|by
      have:C₁*‖x‖≤K*h k:=by
       simpa[K,mul_assoc] using mLL aM (by linarith)
      exact mLR this (nNN _)
    have e2:‖D.fS y x - y - D.fL y x‖≤C₁*M^2*(h k)^2 :=
     (ax y aq x av).trans<|by
      have:‖x‖^2≤(M*h k)^2:=sq_le_sq' (by linarith [nNN x]) aM
      nlinarith
    have e3:‖D.fL y (x - h k•w)‖≤C₁*‖(h k)⁻¹•x - w‖*h k:=by
     have aD:x - h k•w=h k•((h k)⁻¹•x - w):=by
      rw[smul_sub,smul_inv_smul₀ (j k).ne']
     rw[aD,map_smul,nSm,rNN (j k).le,mul_comm (h k)]
     exact mLR ((le_opNorm _ _).trans (mLR (aJ y aq) (nNN _))) (j k).le
    have e4:‖y' - y - h k•D.fL y w‖≤C₁^2*M^2*(h k)^2:=by
     have ae:Icc ((m:ℝ)*h k) (((m+1:ℕ):ℝ)*h k)⊆Icc (-1) 1 :=
      fun s z=>⟨by linarith [aa.1,z.1],z.2.trans ai.2⟩
     have aw:((m+1:ℕ):ℝ)*h k - (m:ℝ)*h k=h k:=by push_cast;ring
     have aQ:=(convex_Icc ((m:ℝ)*h k) (((m+1:ℕ):ℝ)*h
       k)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun s=>d w s - s•D.fL y w) (C:=C₁^2*M^2*h k)
      (fun s z=>((i w r s (ae z)).2.2.mono ae).sub
       (((hasDerivAt_id s).smul_const (D.fL y w)).hasDerivWithinAt))
      (fun s z=>by
       simp only[one_smul,← sub_apply];have aR:‖w‖≤M := le_add_of_nonneg_right zLO
       have aE:Icc ((m:ℝ)*h k) s⊆Icc (-1) 1 :=
        fun u hu=>ae ⟨hu.1,hu.2.trans z.2⟩
       have a1:=(convex_Icc ((m:ℝ)*h k) s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f:=d w) (C:=C₁*‖w‖)
        (fun u hu=>(i w r u (aE hu)).2.2.mono aE)
        (fun u hu=>(le_opNorm _ w).trans (mLR (aJ _ (i w r u (aE hu)).1) (nNN w)))
        ⟨le_rfl,z.1⟩ ⟨z.1,le_rfl⟩
       have a2:‖s - (m:ℝ)*h k‖≤h k:=by
        rw[rNN (sub_nonneg.mpr z.1)];linarith [z.2]
       have ab:‖d w s - y‖≤C₁*M*h k:=a1.trans
        (mul_le_mul (mLL aR e) a2
         (nNN _) (mNN e (by positivity)))
       refine(le_opNorm _ w).trans ((mLR (aI _ (i w r s (ae z)).1 y aq) (nNN w)).trans ?_)
       calc
        C₁*‖d w s - y‖*‖w‖≤C₁*(C₁*M*h k)*M :=
         mul_le_mul (mLL ab e) aR
          (nNN _) (mNN e (mNN (mNN e (by positivity)) (j k).le))
        _ = C₁^2*M^2*h k:=by ring)
      ⟨le_rfl,aC⟩ ⟨aC,le_rfl⟩
     have aD:y' - (((m+1:ℕ):ℝ)*h k)•D.fL y w -
      (y - ((m:ℝ)*h k)•D.fL y w)=y' - y - h k•D.fL y w:=by
      rw[← aw,sub_smul];module
     rw[aD,aw,rNN (j k).le] at aQ;exact aQ.trans_eq (by ring)
    have ak:D.fS p x - y'=(D.fS p x - D.fS y x - (p - y))+(p - y) +
     (D.fS y x - y - D.fL y x)+D.fL y (x - h k•w) -
     (y' - y - h k•D.fL y w):=by
     simp only[map_sub,map_smul];abel
    have aF:‖D.fS p x - y'‖≤(1+K*h k)*‖p - y‖+h k*η k:=by
     rw[ak]
     have t1:=norm_sub_le ((D.fS p x - D.fS y x - (p - y))+(p - y) +
      (D.fS y x - y - D.fL y x)+D.fL y (x - h k•w)) (y' - y - h k•D.fL y w)
     have t2:=nAL ((D.fS p x - D.fS y x - (p - y))+(p - y) +
      (D.fS y x - y - D.fL y x)) (D.fL y (x - h k•w))
     have t3:=nAL ((D.fS p x - D.fS y x - (p - y))+(p - y))
      (D.fS y x - y - D.fL y x)
     have t4:=nAL (D.fS p x - D.fS y x - (p - y)) (p - y);dsimp only[η];linarith
    have af:‖D.fS p x - y'‖ ≤
     ((m+1:ℕ):ℝ)*h k*η k*Real.exp (K*(((m+1:ℕ):ℝ)*h k)):=by
     have a3:1+K*h k≤Real.exp (K*h k):=by
      linarith [Real.add_one_le_exp (K*h k)]
     have al:Real.exp (K*h k)*Real.exp (K*(m*h k)) =
      Real.exp (K*(((m+1:ℕ):ℝ)*h k)):=by
      rw[← Real.exp_add];congr 1;push_cast;ring
     have a4:1≤Real.exp (K*(((m+1:ℕ):ℝ)*h k)) :=
      Real.one_le_exp (mNN aA ai.1)
     have a5:0≤1+K*h k:=aNN zLO (mNN aA (j k).le)
     have a6:0≤(m:ℝ)*h k*η k*Real.exp (K*(m*h k)) :=
      mNN (mNN aa.1 (hη_nn k)) (Real.exp_nonneg _)
     calc
      ‖D.fS p x - y'‖
       ≤ (1+K*h k)*((m:ℝ)*h k*η k*Real.exp (K*(m*h k)))+h k*η k :=
        aF.trans (add_le_add_left (mLL aZ a5) _)
      _ ≤ Real.exp (K*h k)*((m:ℝ)*h k*η k*Real.exp (K*(m*h k))) +
       h k*η k*Real.exp (K*(((m+1:ℕ):ℝ)*h k)) :=
       add_le_add (mLR a3 a6)
        (le_mul_of_one_le_right (mNN (j k).le (hη_nn k)) a4)
      _ = ((m+1:ℕ):ℝ)*h k*η k*Real.exp (K*(((m+1:ℕ):ℝ)*h k)):=by
       rw[← al];push_cast;ring
    have a7:g k^(m+1)∈D.U₁:=by
     rw[pow_succ];refine ad _ aj.1 ?_;rw[aj.2,mCZ];have bd:=q ai.1 ai.2
     have:=norm_sub_norm_le (D.fS p x) y';linarith [ap _ ai]
    refine⟨a7,?_⟩
    rw[pow_succ,aj.2];exact af
  rcases aN ⌊t/h k⌋₊ le_rfl with⟨hU,hb⟩
  have a8:(⌊t/h k⌋₊ : ℝ)*h k≤1 :=
   ((le_div_iff₀ (j k)).mp (Nat.floor_le (dNN ht.1 (j k).le))).trans ht.2
  exact⟨hU,hb.trans (q (mNN (nCN _) (j k).le) a8)⟩
 have am:Tendsto (fun k=>(⌊t/h k⌋₊ : ℝ)*h k) atTop (nhds t) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub az)
   tendsto_const_nhds
   (eFA fun k=>by
    have:=(div_lt_iff₀ (j k)).mp (Nat.lt_floor_add_one (t/h k))
    linarith)
   (eFA fun k => (le_div_iff₀ (j k)).mp (Nat.floor_le (dNN ht.1 (j k).le)))
 have an:Tendsto (fun k=>d w (⌊t/h k⌋₊ * h k)) atTop (nhds (d w t)) :=
  ((i w r t ⟨by linarith [ht.1],ht.2⟩).2.2.continuousWithinAt).tendsto.comp
   (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ am
    (eFA fun k=>⟨by linarith [mNN (nCN ⌊t/h k⌋₊) (j k).le],
     ((le_div_iff₀ (j k)).mp (Nat.floor_le (dNN ht.1 (j k).le))).trans ht.2⟩))
 have o:Tendsto (fun k=>D.fT (g k ^ ⌊t/h k⌋₊)) atTop (nhds (d w t)):=by
  have ab:Tendsto (fun k=>D.fT (g k ^ ⌊t/h k⌋₊) - d w (⌊t/h k⌋₊ * h k))
   atTop (nhds 0) :=
   squeeze_zero_norm' (aB.mono fun _ h=>h.2)
    (by simpa using hη0.mul_const (Real.exp K))
  simpa using ab.add an
 have a9:d w t∈D.fT '' D.U∩cb 0 (D.R/2) :=
  D.fCI.mem_of_tendsto o <|
   (aB.and (o (bMN (d w t) (hPs ac)))).mono fun k ⟨hk,ba⟩ =>
    ⟨⟨_,D.fS1 hk.1,rfl⟩,mem_closedBall_zero_iff.mpr<|by
     have:=norm_sub_norm_le (D.fT (g k ^ ⌊t/h k⌋₊)) (d w t)
     have:=mem_ball_iff_norm.mp ba;linarith [ap t ht]⟩
 rcases a9.1 with⟨a,aS,aG⟩
 have ar:a∈D.U₁:=ad a aS (mem_closedBall_zero_iff.mpr
  (aG.symm▸(ap t ht).trans (half_le_self ac.le)))
 exact⟨a,ar,aG,z24 D aS (aB.mono fun _ h=>D.fS1 h.1) (aG.symm▸o)⟩
private lemma z28 [ITG G][T2Space G][FD J] (D:SLG G J){δ₀ C:ℝ}{i:J→ℝ → J} (hδ₀:0<δ₀) (az:1≤C)
 (am:∀ v∈cb (0:J) δ₀,i v 0=0)
 (aa:∀ v∈cb (0:J) δ₀,∀ t∈Icc (-1:ℝ) 1,i v t∈cb (0:J) (D.R/2) ∧ ‖i v t‖≤C * |t| * ‖v‖ ∧
  HDW (i v) (D.fL (i v t) v) (Icc (-1:ℝ) 1) t)
 (aI:∀ v∈cb (0:J) δ₀,∀ c∈Icc (-1:ℝ) 1,∀ t∈Icc (-1:ℝ) 1,i (c•v) t = i v (c*t))
 {h:ℕ → ℝ}{g:ℕ → G}{v:J}
 (hh:∀ k,0<h k) (aT:Tendsto h atTop (nhds 0))
 (an:Tendsto g atTop (nhds 1))
 (aU:Tendsto (fun k=>(h k)⁻¹•D.fT (g k)) atTop (nhds v)) :
 ∃(γ : ℝ → G) (τ : ℝ),0<τ∧D.fOP v γ ∧
  ∀ t∈Icc (0:ℝ) τ,Tendsto (fun k=>g k ^ ⌊t/h k⌋₊) atTop (nhds (γ t)):=by
 obtain⟨C₁,ae,ar,aJ,af,ag⟩:=z221 D;obtain⟨aK,ah,ai,ac⟩:=z2a D (D.fO1.mem_nhds D.fM1)
 have aA:0<C := lTL zTO az;let δ_e:=min δ₀ (aK/2/C)
 have hδ_e:0<δ_e := lt_min hδ₀ (div_pos (hPs ah) aA)
 have hCδ : C*δ_e≤aK/2 :=
  (mLL (min_le_right _ _) aA.le).trans_eq (mul_div_cancel₀ _ aA.ne')
 let N:ℕ:=⌊‖v‖/δ_e⌋₊ + 1;have ab:(0:ℝ)<N:=by positivity
 let w:J:=(N:ℝ)⁻¹•v
 have hw:w∈cb 0 δ_e:=by
  rw[mCZ,nSm,rNN (inv_nonneg.mpr ab.le)]
  have bf:‖v‖<δ_e*N:=by
   have:=(div_lt_iff₀ hδ_e).mp (Nat.lt_floor_add_one (‖v‖/δ_e));dsimp[N];push_cast;linarith
  exact(inv_mul_le_iff₀ ab).mpr (by linarith)
 have aW : -w∈cb 0 δ_e:=by simpa using hw
 have ao:w∈cb 0 δ₀:=cSC (min_le_left _ _) hw;let o:ℕ → ℝ:=fun k=>(N:ℝ)*h k
 have aj:∀ k,0<o k:=fun k=>mul_pos ab (hh k)
 have au:Tendsto o atTop (nhds 0):=by simpa[o] using aT.const_mul (N:ℝ)
 have av:Tendsto (fun k=>(o k)⁻¹•D.fT (g k)) atTop (nhds w):=by
  have:(fun k=>(o k)⁻¹•D.fT (g k)) =
   fun k=>(N:ℝ)⁻¹•((h k)⁻¹•D.fT (g k)):=by
   ext k;simp[o,smul_smul,mul_comm]
  rw[this];exact aU.const_smul (N:ℝ)⁻¹
 have aw:∀ t∈Icc (0:ℝ) 1,∃ a∈D.U₁,D.fT a = i w t ∧
  Tendsto (fun k=>g k ^ ⌊t/o k⌋₊) atTop (nhds a):=fun t e =>
  z220 D az ah ai ac (min_le_left _ _) hCδ am aa ae ar aJ af ag
   hw aj au an av e
 have aL:∀ t∈Icc (0:ℝ) 1,∃ a∈D.U₁,D.fT a = i (-w) t ∧
  Tendsto (fun k=>(g k)⁻¹ ^ ⌊t/o k⌋₊) atTop (nhds a):=fun t e =>
  z220 D az ah ai ac (min_le_left _ _) hCδ am aa ae ar aJ af ag
   aW aj au (by simpa using an.inv) (z23 D aj an av) e
 let γp:ℝ → G:=fun t => if e:t∈Icc (0:ℝ) 1 then (aw t e).choose else 1
 have hγp:∀ t (e:t∈Icc (0:ℝ) 1),γp t∈D.U₁∧D.fT (γp t) = i w t ∧
  Tendsto (fun k=>g k ^ ⌊t/o k⌋₊) atTop (nhds (γp t)):=fun t e=>by
  simpa only[γp,dif_pos e] using (aw t e).choose_spec
 have hγp0:γp 0=1:=by
  have h0:=hγp 0 ⟨le_rfl,zLO⟩;exact D.fIT (D.fS1 h0.1) D.fMU (by rw[h0.2.1,am w ao,D.fT1])
 have hγp_add:∀{s t:ℝ},0≤s→0≤t→s+t≤1→γp (s+t)=γp s*γp t:=by
  intro s t hs e r;have aX:=(hγp s ⟨hs,by linarith⟩).2.2
  have aY:=(hγp t ⟨e,by linarith⟩).2.2
  have aM:=(hγp (s+t) ⟨by linarith,r⟩).2.2
  have ad:Tendsto (fun k=>g k^(⌊s/o k⌋₊ + ⌊t/o k⌋₊)) atTop
   (nhds (γp s*γp t)):=by simpa only[pow_add] using aX.mul aY
  have hd:∀ k,⌊(s+t)/o k⌋₊ = ⌊s/o k⌋₊ + ⌊t/o k⌋₊ ∨
   ⌊(s+t)/o k⌋₊ = ⌊s/o k⌋₊ + ⌊t/o k⌋₊ + 1:=fun k=>by
   have ha:0≤s/o k:=dNN hs (aj k).le;have hb:0≤t/o k:=dNN e (aj k).le
   have bg : ⌊s/o k⌋₊ + ⌊t/o k⌋₊≤⌊(s+t)/o k⌋₊:=by
    rw[add_div];exact Nat.le_floor (by push_cast;linarith [Nat.floor_le ha,Nat.floor_le hb])
   have bh : ⌊(s+t)/o k⌋₊ < ⌊s/o k⌋₊ + ⌊t/o k⌋₊ + 2:=by
    rw[← Nat.cast_lt (α:=ℝ),add_div];push_cast
    linarith [Nat.floor_le (aNN ha hb),Nat.lt_floor_add_one (s/o k),Nat.lt_floor_add_one (t/o k)]
   omega
  have aO:Tendsto (fun k=>g k ^ ⌊(s+t)/o k⌋₊) atTop (nhds (γp s*γp t)):=by
   intro V hV
   have aB:Tendsto (fun k=>g k^(⌊s/o k⌋₊ + ⌊t/o k⌋₊)*g k) atTop
    (nhds (γp s*γp t)):=by simpa using ad.mul an
   exact((ad.eventually hV).and (aB.eventually hV)).mono fun k ⟨h0,h1⟩=>by
    change g k ^ ⌊(s+t)/o k⌋₊∈V;rcases hd k with he | he
    · rwa[he]
    · rwa[he,pow_succ]
  exact tendsto_nhds_unique aM aO
 let γ₀:ℝ → G:=fun t => if 0≤t then γp t else (γp (-t))⁻¹
 have hγ₀_th:∀ t∈Icc (-1:ℝ) 1,γ₀ t∈D.U₁∧D.fT (γ₀ t) = i w t:=by
  intro t e
  by_cases h0:0≤t
  · simp only[γ₀,if_pos h0]
    exact⟨(hγp t ⟨h0,e.2⟩).1,(hγp t ⟨h0,e.2⟩).2.1⟩
  · simp only[γ₀,if_neg h0]
    have aD : -t∈Icc (0:ℝ) 1:=⟨by linarith,by linarith [e.1]⟩
    rcases aL (-t) aD with⟨a,aZ,a0,a1⟩
    have ad:Tendsto (fun k=>(g k)⁻¹ ^ ⌊-t/o k⌋₊ * g k ^ ⌊-t/o k⌋₊) atTop
     (nhds (a*γp (-t))):=a1.mul (hγp (-t) aD).2.2
    have h1:a*γp (-t)=1:=tendsto_nhds_unique
     (ad.congr fun k=>by rw[inv_pow,inv_mul_cancel]) tendsto_const_nhds
    have aP:(γp (-t))⁻¹=a:=eq_inv_of_mul_eq_one_left h1 |>.symm;rw[aP];refine⟨aZ,a0.trans ?_⟩
    simpa using aI w ao (-1) ⟨by norm_num,by norm_num⟩ (-t) ⟨by linarith,aD.2⟩
 have hγ₀_add:∀ s∈Icc (-1/2:ℝ) (1/2),∀ t∈Icc (-1/2:ℝ) (1/2),
  γ₀ (s+t)=γ₀ s*γ₀ t:=by
  intro s hs t e
  by_cases z:0≤s <;> by_cases ht0:0≤t
  · simp only[γ₀,if_pos z,if_pos ht0,if_pos (aNN z ht0)]
    exact hγp_add z ht0 (by linarith [hs.2,e.2])
  · by_cases r:0≤s+t
    · simp only[γ₀,if_pos z,if_neg ht0,if_pos r]
      rw[eq_mul_inv_iff_mul_eq,← hγp_add r (by linarith) (by linarith [hs.2])];ring_nf
    · simp only[γ₀,if_pos z,if_neg ht0,if_neg r]
      have h:=hγp_add (show 0≤-(s+t) by linarith) z (by linarith [e.1])
      rw[show -(s+t)+s = -t by ring] at h
      rw[h,mul_inv_rev,mul_inv_cancel_left]
  · by_cases r:0≤s+t
    · simp only[γ₀,if_neg z,if_pos ht0,if_pos r]
      rw[eq_inv_mul_iff_mul_eq,← hγp_add (by linarith) r (by linarith [e.2])];ring_nf
    · simp only[γ₀,if_neg z,if_pos ht0,if_neg r]
      have h:=hγp_add ht0 (show 0≤-(s+t) by linarith) (by linarith [hs.1])
      rw[show t + -(s+t) = -s by ring] at h
      rw[h,mul_inv_rev,inv_mul_cancel_right]
  · simp only[γ₀,if_neg z,if_neg ht0,if_neg (show ¬0≤s+t by linarith)]
    rw[← mul_inv_rev,← hγp_add (by linarith) (by linarith) (by linarith [hs.1,e.1])];ring_nf
 have d:∀{x:ℝ},|x|≤1/2→x∈Icc (-1/2:ℝ) (1/2):=fun hx =>
  ⟨by linarith [(abs_le.mp hx).1],(abs_le.mp hx).2⟩
 have q:∀(u:ℝ) (k:ℕ),1≤k → |u|≤1/2→γ₀ (u/k)^k=γ₀ u:=by
  intro u k hk hu
  have aE:∀ j≤k,γ₀ (u/k)^j=γ₀ (j*(u/k)):=by
   intro j hj;induction j with
   | zero=>simp[γ₀,hγp0]
   | succ j ih =>
    have aF:(0:ℝ)<k:=Nat.cast_pos.mpr (by omega)
    have h1 : |u/k|≤1/2:=by
     rw[abs_div,aPs aF];exact(div_le_self (abs_nonneg u) (by exact_mod_cast hk)).trans hu
    have h2 : |(j:ℝ)*(u/k)|≤1/2:=by
     rw[abs_mul,abs_div,aNNg j.cast_nonneg,aPs aF,
      show (j:ℝ)*(|u| / k) = |u| * (j/k) by ring]
     exact(mul_le_of_le_one_right (abs_nonneg u)
      ((div_le_one aF).mpr (by exact_mod_cast nLS hj))).trans hu
    rw[pow_succ,ih (nLS hj),← hγ₀_add _ (d h2) _ (d h1)];push_cast;ring_nf
  rw[aE k le_rfl,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
 let ap:ℝ → ℕ:=fun t=>⌊2 * |t|⌋₊ + 1;let γ₁:ℝ → G:=fun t=>γ₀ (t/ap t)^ap t
 have hγ₁_eq:∀(t:ℝ) (m:ℕ),1≤m→2 * |t|≤m→γ₁ t=γ₀ (t/m)^m:=by
  intro t m hm bi;let k:=ap t;have hk:1≤k:=Nat.succ_le_succ (Nat.zero_le _)
  have bj:2 * |t|≤k:=by
   have:=(Nat.lt_floor_add_one (2 * |t|)).le;dsimp[k,ap];exact_mod_cast this
  have a3 : |t/m|≤1/2:=by
   have:(0:ℝ)<m:=Nat.cast_pos.mpr (by omega)
   rw[abs_div,aPs this,div_le_div_iff₀ this two_pos];linarith
  have a4 : |t/k|≤1/2:=by
   have:(0:ℝ)<k:=Nat.cast_pos.mpr (by omega)
   rw[abs_div,aPs this,div_le_div_iff₀ this two_pos];linarith
  calc
   γ₀ (t/k)^k=(γ₀ (t/k/m)^m)^k:=by rw[q _ m hm a4]
   _ = (γ₀ (t/m/k)^k)^m:=by
    rw[← pow_mul,← pow_mul,mul_comm m k,div_div,div_div,mul_comm (k:ℝ) m]
   _ = γ₀ (t/m)^m:=by rw[q _ k hk a3]
 have hγ₁_loc:∀ t∈Icc (-1/2:ℝ) (1/2),γ₁ t=γ₀ t:=fun t e=>by
  have:2 * |t|≤(1:ℕ):=by
   push_cast;linarith [abs_le.mpr (⟨by linarith [e.1],e.2⟩ : -(1/2)≤t∧t≤1/2)]
  simpa using hγ₁_eq t 1 le_rfl this
 have hγ₁_hom:∀ s t:ℝ,γ₁ (s+t)=γ₁ s*γ₁ t:=by
  intro s t;let m:=⌊2*(|s| + |t|)⌋₊ + 1;have aG:1≤m:=Nat.succ_le_succ (Nat.zero_le _)
  have hm:2*(|s| + |t|)≤m:=by
   have:=(Nat.lt_floor_add_one (2*(|s| + |t|))).le;dsimp[m];exact_mod_cast this
  have aq:(0:ℝ)<m:=Nat.cast_pos.mpr (by omega)
  have hs : |s/m|≤1/2:=by
   rw[abs_div,aPs aq,div_le_div_iff₀ aq two_pos];linarith [abs_nonneg t]
  have e : |t/m|≤1/2:=by
   rw[abs_div,aPs aq,div_le_div_iff₀ aq two_pos];linarith [abs_nonneg s]
  have aH:Commute (γ₀ (s/m)) (γ₀ (t/m)):=by
   change γ₀ (s/m)*γ₀ (t/m)=γ₀ (t/m)*γ₀ (s/m)
   rw[← hγ₀_add _ (d hs) _ (d e),← hγ₀_add _ (d e) _ (d hs),add_comm]
  rw[hγ₁_eq (s+t) m aG (by linarith [abs_add_le s t]),
   hγ₁_eq s m aG (by linarith [abs_nonneg t]),
   hγ₁_eq t m aG (by linarith [abs_nonneg s]),add_div,
   hγ₀_add _ (d hs) _ (d e),aH.mul_pow]
 have hγ₁_0:γ₁ 0=1:=by simp[hγ₁_loc 0 ⟨by norm_num,by norm_num⟩,γ₀,hγp0]
 have ay:HDA (D.fT∘γ₁) w 0:=by
  have a5:HDA (i w) w 0:=by
   have hd:=(aa w ao 0 ⟨by norm_num,by norm_num⟩).2.2.hasDerivAt
    (Icc_mem_nhds (by norm_num) (by norm_num))
   simpa[am w ao,z21d] using hd
  refine a5.congr_of_eventuallyEq ?_
  filter_upwards[Icc_mem_nhds (show (-1/2:ℝ)<0 by norm_num)
   (show (0:ℝ)<1/2 by norm_num)] with t e
  rw[Function.comp_apply,hγ₁_loc t e,(hγ₀_th t ⟨by linarith [e.1],by linarith [e.2]⟩).2]
 have hc_γ₁:Continuous γ₁:=by
  have a6:CAt γ₁ 0:=by
   change Tendsto γ₁ (nhds 0) (nhds (γ₁ 0));rw[hγ₁_0]
   exact z24 D D.fMU
    (eOM (Icc_mem_nhds (show (-1/2:ℝ)<0 by norm_num)
     (show (0:ℝ)<1/2 by norm_num)) fun t e =>
     hγ₁_loc t e▸D.fS1 (hγ₀_th t ⟨by linarith [e.1],by linarith [e.2]⟩).1)
    (by simpa[comp_def,hγ₁_0,D.fT1] using ay.continuousAt.tendsto)
  refine continuous_iff_continuousAt.mpr fun t=>?_
  have aQ:Tendsto (fun s:ℝ=>s - t) (nhds t) (nhds 0):=by
   have h1:Tendsto (fun s:ℝ=>s - t) (nhds t) (nhds (t - t)) :=
    tendsto_id.sub tendsto_const_nhds
   rwa[sub_self] at h1
  change Tendsto γ₁ (nhds t) (nhds (γ₁ t))
  have hm:Tendsto (fun s=>γ₁ t*γ₁ (s - t)) (nhds t) (nhds (γ₁ t*γ₁ 0)) :=
   (a6.tendsto.comp aQ).const_mul (γ₁ t)
  simpa[← hγ₁_hom,hγ₁_0] using hm
 refine⟨fun t=>γ₁ ((N:ℝ)*t),(2*(N:ℝ))⁻¹,by positivity,
  ⟨hc_γ₁.comp (continuous_const.mul cId),by simp[hγ₁_0],
   fun s t=>by simp[mul_add,hγ₁_hom],?_⟩,fun t e=>?_⟩
 · have hd:=(show HDA (D.fT∘γ₁) w ((N:ℝ)*0) by simpa using ay).scomp (0:ℝ)
    (by simpa using (hasDerivAt_id (0:ℝ)).const_mul (N:ℝ))
   have a7:(N:ℝ)•w=v:=smul_inv_smul₀ ab.ne' v;simpa[comp_def,a7] using hd
 · have al:(N:ℝ)*t∈Icc (0:ℝ) (1/2) :=
    ⟨mNN ab.le e.1,by
     have h1:=mLL e.2 ab.le;have h2:(N:ℝ)*(2*(N:ℝ))⁻¹=1/2:=by field_simp
     linarith⟩
   dsimp only;rw[hγ₁_loc _ ⟨by linarith [al.1],al.2⟩];simp only[γ₀,if_pos al.1]
   have aR:=(hγp _ ⟨al.1,by linarith [al.2]⟩).2.2
   simpa only[o,mul_div_mul_left _ _ ab.ne'] using aR
private lemma z20 [ITG G][T2Space G] [FD J](D:SLG G J){δ₀ C:ℝ}{e:J→ℝ → J} (hδ₀:0<δ₀) (aJ:1≤C)
 (aK:∀ v∈cb (0:J) δ₀,e v 0=0)
 (i:∀ v∈cb (0:J) δ₀,∀ t∈Icc (-1:ℝ) 1,e v t∈cb (0:J) (D.R/2) ∧ ‖e v t‖≤C * |t| * ‖v‖ ∧
  HDW (e v) (D.fL (e v t) v) (Icc (-1:ℝ) 1) t)
 (aj:∀(v:J){a b d:ℝ},d∈Icc a b→∀{α β : ℝ → J},(∀ t∈Icc a b,α t∈cb (0:J) (D.R/2)) →
  (∀ t∈Icc a b,β t∈cb (0:J) (D.R/2)) →
  (∀ t∈Icc a b,HDW α (D.fL (α t) v) (Icc a b) t) →
  (∀ t∈Icc a b,HDW β (D.fL (β t) v) (Icc a b) t) →
  α d=β d→EqOn α β (Icc a b)) :
 ∃ δ₁:ℝ,0<δ₁∧δ₁≤δ₀ ∧
  (∀ v∈cb (0:J) δ₁,∀ γ : ℝ → G,D.fOP v γ → ∀ t∈Icc (-1:ℝ) 1,γ t∈D.U₁∧D.fT (γ t)=e v t) ∧
  (∀(v:J) (γ₁ γ₂:ℝ → G),D.fOP v γ₁→D.fOP v γ₂→γ₁=γ₂):=by
 obtain⟨ak,z,al,ac⟩:=z2a D (D.fO1.mem_nhds D.fM1);have am:0<C := lTL zTO aJ;let δ₁:=min δ₀ (ak/2/C)
 have hδ₁:0<δ₁ := lt_min hδ₀ (div_pos (hPs z) am)
 have ae:∀{v:J}{γ : ℝ → G},D.fOP v γ → ∀ t:ℝ,γ t∈D.U₁ →
  HDA (D.fT∘γ) (D.fL (D.fT (γ t)) v) t:=by
  intro v γ hγ t ht;have aL:=D.fMT (D.fS1 ht)
  have aM:HasFDerivAt (fun y=>D.fS (D.fT (γ t)) y) (D.fL (D.fT (γ t))) 0:=by
   have h:=z2f D aL (mBS D.fRp);rwa[← h.fderiv] at h
  have aZ:HDA (fun s=>D.fS (D.fT (γ t)) (D.fT (γ s)))
   (D.fL (D.fT (γ t)) v) 0 :=
   (by simpa[hγ.2.1,D.fT1] using aM :
    HasFDerivAt (fun y=>D.fS (D.fT (γ t)) y) _ ((D.fT∘γ) 0)).comp_hasDerivAt
    (0:ℝ) hγ.2.2.2
  have aq:HDA (fun s:ℝ=>s - t) 1 t:=(hasDerivAt_id' t).sub_const t
  have ar:HDA (fun s=>D.fS (D.fT (γ t)) (D.fT (γ s)))
   (D.fL (D.fT (γ t)) v) (t - t):=by rwa[sub_self]
  have au:=HasDerivAt.scomp (h:=fun s:ℝ=>s - t) t ar aq;rw[one_smul] at au
  refine au.congr_of_eventuallyEq ?_
  have h0:Tendsto (fun s=>γ (s - t)) (nhds t) (nhds 1):=by
   rw[← hγ.2.1]
   exact(hγ.1.continuousAt (x:=0)).tendsto.comp
    (by simpa only[sub_self,id_eq] using (tendsto_id (x:=nhds t)).sub (tendsto_const_nhds (x:=t)))
  filter_upwards[h0.eventually (D.fO1.mem_nhds D.fM1)] with s j
  simp[← (D.fTM _ ht _ j).2,← hγ.2.2.1]
 have o:∀ v∈cb (0:J) δ₁,∀ γ : ℝ → G,D.fOP v γ →
  ∀ t∈Icc (-1:ℝ) 1,γ t∈D.U₁∧D.fT (γ t)=e v t:=by
  intro v hv γ hγ;have r:v∈cb 0 δ₀:=cSC (min_le_left _ _) hv
  have av:∀ s∈Icc (-1:ℝ) 1,‖e v s‖≤ak/2:=fun s j =>
   (i v r s j).2.1.trans<|by
    have h1:C * |s| * ‖v‖≤C*(ak/2/C):=by
     have:=mul_le_of_le_one_right am.le (abs_le.mpr j)
     have:=(mem_closedBall_zero_iff.mp hv).trans (min_le_right _ _);nlinarith [nNN v]
    exact h1.trans_eq (mul_div_cancel₀ _ am.ne')
  let S:={t:Icc (-1:ℝ) 1 | γ t.1∈D.U₁∧D.fT (γ t.1)=e v t.1}
  have an:IsOpen S:=by
   rw[isOpen_iff_mem_nhds];rintro⟨d,p⟩ ⟨aw,af⟩;have aN:CAt (D.fT∘γ) d:=(ae hγ d aw).continuousAt
   have aO:(D.fT∘γ) ⁻¹' ball 0 (D.R/2)∈nhds d :=
    aN (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by
     change ‖D.fT (γ d)‖<D.R/2;rw[af]
     exact lLL (av d p) (lTL (hLS z) al))))
   obtain⟨η,hη,hηsub⟩:=Metric.mem_nhds_iff.mp
    (inter_mem aO (hγ.1.continuousAt (D.fO1.mem_nhds aw)))
   let a:=max (-1) (d - η / 2);let b:=min 1 (d+η / 2)
   have ao:Icc a b⊆Icc (-1) 1:=Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
   have aa:d∈Icc a b:=⟨max_le p.1 (by linarith),le_min p.2 (by linarith)⟩
   have q:∀ s∈Icc a b,s∈ball d η:=fun s j=>by
    rw[mem_ball,Real.dist_eq,abs_lt]
    exact⟨by linarith [(le_max_right _ _).trans j.1],
     by linarith [j.2.trans (min_le_right _ _)]⟩
   have aP:=aj v aa
    (fun s j=>bSC (hηsub (q s j)).1)
    (fun s j=>(i v r s (ao j)).1)
    (fun s j=>(ae hγ s (hηsub (q s j)).2).hasDerivWithinAt)
    (fun s j=>(i v r s (ao j)).2.2.mono ao) af
   filter_upwards[continuous_subtype_val.continuousAt (bMN d (hPs hη))]
    with⟨s,j⟩ hsb
   have ag:s∈Icc a b:=by
    have ax:s∈ball d (η / 2):=hsb;have:=abs_lt.mp (by rwa[mem_ball,Real.dist_eq] at ax)
    exact⟨max_le j.1 (by linarith),le_min j.2 (by linarith)⟩
   exact⟨(hηsub (q s ag)).2,aP ag⟩
  have ab:IsClosed S:=by
   rw[← isSeqClosed_iff_isClosed];intro u x hu ay
   have aQ:Tendsto (fun k=>e v (u k).1) atTop (nhds (e v x.1)) :=
    ((i v r x.1 x.2).2.2.continuousWithinAt.tendsto).comp
     (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_subtype_val.continuousAt.tendsto.comp ay)
      (eFA fun k=>(u k).2))
   have az:Tendsto (fun k=>D.fT (γ (u k).1)) atTop (nhds (e v x.1)) :=
    aQ.congr' (eFA fun k=>(hu k).2.symm)
   have aR:e v x.1∈D.fT '' D.U∩cb 0 (D.R/2) :=
    D.fCI.mem_of_tendsto az<|eFA fun k =>
     ⟨⟨_,D.fS1 (hu k).1,rfl⟩,(hu k).2.symm▸(i v r _ (u k).2).1⟩
   rcases aR.1 with⟨a,aA,ap⟩
   have aS:=z24 D aA (eFA fun k=>D.fS1 (hu k).1)
    (ap.symm▸az)
   have aB:γ x.1=a:=tendsto_nhds_unique
    (hγ.1.continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp ay)) aS
   exact⟨aB.symm▸ac a aA (mem_closedBall_zero_iff.mpr
    (ap.symm▸(av x.1 x.2).trans (half_le_self z.le))),aB.symm▸ap⟩
  have aT:(⟨0,by norm_num,by norm_num⟩:Icc (-1:ℝ) 1) ∈ S :=
   ⟨hγ.2.1.symm▸D.fM1,by rw[hγ.2.1,D.fT1,aK v r]⟩
  have _ : PreconnectedSpace (Icc (-1:ℝ) 1) := Subtype.preconnectedSpace pIc
  have aC := isClopen_iff.mp (⟨ab,an⟩:IsClopen S);intro t ht
  have aU:S=univ:=aC.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨_,aT⟩)
  change (⟨t,ht⟩:Icc (-1:ℝ) 1) ∈ S;rw[aU];trivial
 refine⟨δ₁,hδ₁,min_le_left _ _,o,fun v γ₁ γ₂ h₁ h₂=>?_⟩
 let c:=δ₁/(‖v‖+1);have hc:0<c:=div_pos hδ₁ (by positivity)
 have aE:c•v∈cb 0 δ₁:=by
  rw[mCZ,nSm,rNN hc.le,div_mul_eq_mul_div]
  exact(div_le_iff₀ (by positivity)).mpr (by nlinarith [nNN v])
 have aF:∀{γ : ℝ → G},D.fOP v γ → D.fOP (c•v) (fun s=>γ (c*s)) :=
  fun {γ} h=>⟨h.1.comp (continuous_const.mul cId),by simp[h.2.1],
   fun s t=>by simp[mul_add,h.2.2.1],by
    simpa[comp_def] using (show HDA (D.fT∘γ) v (c*0) by
     simpa using h.2.2.2).scomp (0:ℝ)
     (by simpa using (hasDerivAt_id (0:ℝ)).const_mul c)⟩
 have aG:∀ s,|s|≤c→γ₁ s=γ₂ s:=fun s j=>by
  have ah:s/c∈Icc (-1:ℝ) 1:=abs_le.mp<|by
   rwa[abs_div,aPs hc,div_le_one hc]
  have e1:=o _ aE _ (aF h₁) _ ah;have e2:=o _ aE _ (aF h₂) _ ah
  simpa[mul_div_cancel₀ s hc.ne'] using D.fIT (D.fS1 e1.1) (D.fS1 e2.1) (e1.2.trans e2.2.symm)
 have ai:∀{γ : ℝ → G},D.fOP v γ → ∀ u (k:ℕ),γ (k*u)=γ u^k:=fun h u k=>by
  induction k with
  | zero=>simp[h.2.1]
  | succ k ih=>push_cast;rw[add_one_mul,h.2.2.1,ih,pow_succ]
 funext t
 let m:ℕ:=⌊|t| / c⌋₊ + 1;have ad:(0:ℝ)<m:=by positivity
 have aV : |t/m|≤c:=by
  rw[abs_div,aPs ad,div_le_iff₀' ad];have:=(div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (|t| / c))
  dsimp[m];push_cast;linarith
 calc
  γ₁ t=γ₁ (m*(t/m)):=by rw[mul_div_cancel₀ _ ad.ne']
  _ = γ₁ (t/m)^m:=ai h₁ _ m
  _ = γ₂ (t/m)^m:=by rw[aG _ aV]
  _ = γ₂ t:=by rw[← ai h₂,mul_div_cancel₀ _ ad.ne']
private lemma z225 (D:SLG G J){v:J}{γ : ℝ → G}(h:D.fOP v γ) (t:ℝ):γ (-t)=(γ t)⁻¹ :=
 eq_inv_of_mul_eq_one_left (by rw[← h.2.2.1,neg_add_cancel,h.2.1])
private lemma z214 (D:SLG G J){v w:J}{γ₁ γ₂:ℝ → G} (d:D.fOP v γ₁) (e:D.fOP w γ₂) :
 let h:ℕ → ℝ:=fun k=>((k:ℝ)+1)⁻¹
 (∀ k,0<h k)∧Tendsto h atTop (nhds 0) ∧
 Tendsto (fun k=>γ₁ (h k)*γ₂ (h k)) atTop (nhds 1) ∧
 Tendsto (fun k=>(h k)⁻¹•D.fT (γ₁ (h k)*γ₂ (h k))) atTop (nhds (v+w)):=by
 intro h;have j:∀ k,0<h k:=fun k => inv_pos.mpr (by positivity)
 have i:Tendsto h atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
 have r:=d.1.continuousAt (d.2.1▸D.fO1.mem_nhds D.fM1)
 have u:=e.1.continuousAt (e.2.1▸D.fO1.mem_nhds D.fM1)
 have o:HasFDerivAt (uncurry D.fS) (fst ℝ J J+snd ℝ J J)
  (D.fT (γ₁ 0),D.fT (γ₂ 0)):=by
  simpa[d.2.1,e.2.1,D.fT1] using (z2c D).hasFDerivAt
 have z:HDA (fun t=>D.fT (γ₁ t*γ₂ t)) (v+w) 0:=by
  have h0:=o.comp_hasDerivAt (0:ℝ) (d.2.2.2.prodMk e.2.2.2)
  have p:HDA (fun t=>D.fS (D.fT (γ₁ t)) (D.fT (γ₂ t))) (v+w) 0:=by
   simpa[comp_def] using h0
  exact p.congr_of_eventuallyEq (by
   filter_upwards[r,u] with t a b using (D.fTM _ a _ b).2)
 refine⟨j,i,z24 D D.fMU
  (by filter_upwards[i.eventually r,i.eventually u] with k a b
   using (D.fTM _ a _ b).1)
  (by
   have q:Tendsto (fun t=>D.fT (γ₁ t*γ₂ t)) (nhds 0) (nhds (D.fT 1)):=by
    simpa[d.2.1,e.2.1] using z.continuousAt.tendsto
   exact q.comp i),?_⟩
 simpa[comp_def,d.2.1,e.2.1,D.fT1] using z.tendsto_slope_zero.comp
  (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h i (eFA fun k=>(j k).ne'))
private lemma z25 [ITG G][FD J] (D:SLG G J){δ₀ δ₁:ℝ}{o:J→ℝ → J} (hδ₁:0<δ₁) (hδ₁₀:δ₁≤δ₀)
 (ai:∀ v∈cb (0:J) δ₀,∀ c∈Icc (-1:ℝ) 1,∀ t∈Icc (-1:ℝ) 1,o (c•v) t=o v (c*t))
 (aC:ContDiffOn ℝ cT (fun v=>o v 1) (ball (0:J) (2*δ₀)))
 (aa:∀ v∈cb (0:J) δ₁,∀ γ : ℝ → G,D.fOP v γ → ∀ t∈Icc (-1:ℝ) 1,γ t∈D.U₁∧D.fT (γ t)=o v t)
 {v w:J}{γ₁ γ₂:ℝ → G}(e:D.fOP v γ₁) (i:D.fOP w γ₂) :
 CA (fun p:ℝ × ℝ=>D.fT (γ₁ p.1*γ₂ p.2*γ₁ (-p.1))) (0,0) ∧
 (∀ᶠ s:ℝ in nhds 0,HDA (fun t=>D.fT (γ₁ s*γ₂ t*γ₁ (-s)))
  (z226 D (D.fT (γ₁ s),D.fT (γ₁ (-s))) (D.fL (D.fT (γ₁ s)) w)) 0) ∧
 HDA (fun s=>z226 D (D.fT (γ₁ s),D.fT (γ₁ (-s)))
  (D.fL (D.fT (γ₁ s)) w)) (D.fLB v w) 0:=by
 have r:∀{u:J}{γ : ℝ → G},D.fOP u γ →
  CA (D.fT∘γ) 0:=fun {u γ} hγ=>by
  let c:=δ₁/(‖u‖+1);have hc:0<c:=div_pos hδ₁ (by positivity)
  have aj:c•u∈cb 0 δ₁:=by
   rw[mCZ,nSm,rNN hc.le,div_mul_eq_mul_div]
   exact(div_le_iff₀ (by positivity)).mpr (by nlinarith [nNN u])
  have ak:c•u∈cb 0 δ₀:=cSC hδ₁₀ aj
  have aD:D.fOP (c•u) (fun s=>γ (c*s)) :=
   ⟨hγ.1.comp (continuous_const.mul cId),by simp[hγ.2.1],
    fun s t=>by simp[mul_add,hγ.2.2.1],by
     simpa[comp_def] using (show HDA (D.fT∘γ) u (c*0) by
      simpa using hγ.2.2.2).scomp (0:ℝ)
      (by simpa using (hasDerivAt_id (0:ℝ)).const_mul c)⟩
  have aE:CA (fun s:ℝ=>o (s•u) 1) 0 :=
   (by simpa using aC.contDiffAt (bMN (0:J)
    (by linarith [lTL hδ₁ hδ₁₀])) :
    CA (fun z=>o z 1) ((0:ℝ)•u)).comp (0:ℝ)
    ((contDiff_id.smul (contDiff_const (c:=u))).contDiffAt)
  refine aE.congr_of_eventuallyEq ?_
  filter_upwards[Icc_mem_nhds (neg_lt_zero.mpr hc) hc] with s hs
  have ae:s/c∈Icc (-1:ℝ) 1:=abs_le.mp<|by
   rw[abs_div,aPs hc,div_le_one hc];exact abs_le.mpr hs
  have he:=(aa _ aj _ aD _ ae).2;have hf:=ai _ ak _ ae 1 ⟨by norm_num,by norm_num⟩
  simp only[Function.comp_apply,mul_div_cancel₀ s hc.ne',smul_smul,
   div_mul_cancel₀ s hc.ne',mul_one] at he hf ⊢
  exact he.trans hf.symm
 have am:=r e;have aF:=r i
 have an:CA (fun s:ℝ=>D.fT (γ₁ (-s))) 0 :=
  (show CA (D.fT∘γ₁) (-(0:ℝ)) by simpa using am).comp (0:ℝ)
   contDiff_neg.contDiffAt
 have k:(0:J)∈ball 0 D.R:=mBS D.fRp;have ao:=z21f D k k
 have aG:CA
  (fun p:ℝ × ℝ=>D.fS (D.fT (γ₁ p.1)) (D.fT (γ₂ p.2))) (0,0) :=
  (by simpa[e.2.1,i.2.1,D.fT1] using ao :
   CA (uncurry D.fS) (D.fT (γ₁ 0),D.fT (γ₂ 0))).comp
   ((0:ℝ),(0:ℝ))
   ((am.comp ((0:ℝ),(0:ℝ)) contDiff_fst.contDiffAt).prodMk
    (aF.comp ((0:ℝ),(0:ℝ)) contDiff_snd.contDiffAt))
 have af:CA (fun p:ℝ × ℝ=>D.fT (γ₁ (-p.1))) (0,0) :=
  ContDiffAt.comp (g:=fun s:ℝ=>D.fT (γ₁ (-s))) ((0:ℝ),(0:ℝ)) an contDiff_fst.contDiffAt
 have ap:CA (fun p:ℝ × ℝ =>
  D.fS (D.fS (D.fT (γ₁ p.1)) (D.fT (γ₂ p.2))) (D.fT (γ₁ (-p.1)))) (0,0):=by
  have aH:CA (uncurry D.fS)
   (D.fS (D.fT (γ₁ 0)) (D.fT (γ₂ 0)),D.fT (γ₁ (-0))):=by
   simpa[e.2.1,i.2.1,D.fT1,D.fSZ 0 k] using ao
  exact aH.comp ((0:ℝ),(0:ℝ)) (aG.prodMk af)
 have j:=D.fO1.mem_nhds D.fM1
 have aI:(fun p:ℝ × ℝ=>D.fT (γ₁ p.1*γ₂ p.2*γ₁ (-p.1)))=ᶠ[nhds (0,0)]
  fun p=>D.fS (D.fS (D.fT (γ₁ p.1)) (D.fT (γ₂ p.2))) (D.fT (γ₁ (-p.1))):=by
  have hm:{p:ℝ × ℝ | γ₁ p.1∈D.U₁∧γ₂ p.2∈D.U₁∧γ₁ (-p.1)∈D.U₁ ∧
   γ₁ p.1*γ₂ p.2∈D.U₁}∈nhds (0,0) :=
   inter_mem ((e.1.comp cFs).continuousAt (by simpa[e.2.1] using j))
    (inter_mem ((i.1.comp cSn).continuousAt (by simpa[i.2.1] using j))
     (inter_mem ((e.1.comp (continuous_neg.comp cFs)).continuousAt
      (by simpa[e.2.1] using j))
      (((e.1.comp cFs).mul (i.1.comp cSn)).continuousAt
       (by simpa[e.2.1,i.2.1] using j))))
  filter_upwards[hm] with p ⟨a,b,c,d⟩
  rw[(D.fTM _ d _ c).2,(D.fTM _ a _ b).2]
 have aq:∀ᶠ s:ℝ in nhds 0,HDA (fun t=>D.fT (γ₁ s*γ₂ t*γ₁ (-s)))
  (z226 D (D.fT (γ₁ s),D.fT (γ₁ (-s))) (D.fL (D.fT (γ₁ s)) w)) 0:=by
  filter_upwards[e.1.continuousAt (by simpa[e.2.1] using j),
   (e.1.comp continuous_neg).continuousAt (by simpa[e.2.1] using j)] with s hs hns
  have ag:=D.fMT (D.fS1 hs);have ar:=D.fMT (D.fS1 hns)
  have hl:HasFDerivAt (fun y=>D.fS (D.fT (γ₁ s)) y) (D.fL (D.fT (γ₁ s))) 0:=by
   have h:=z2f D ag k;rwa[← h.fderiv] at h
  have hi:HDA (fun t=>D.fS (D.fT (γ₁ s)) (D.fT (γ₂ t)))
   (D.fL (D.fT (γ₁ s)) w) 0 :=
   (by simpa[i.2.1,D.fT1] using hl :
    HasFDerivAt (fun y=>D.fS (D.fT (γ₁ s)) y) _ ((D.fT∘γ₂) 0)).comp_hasDerivAt
    (0:ℝ) i.2.2.2
  have ho:HDA
   (fun t=>D.fS (D.fS (D.fT (γ₁ s)) (D.fT (γ₂ t))) (D.fT (γ₁ (-s))))
   (z226 D (D.fT (γ₁ s),D.fT (γ₁ (-s))) (D.fL (D.fT (γ₁ s)) w)) 0:=by
   have ah:HasFDerivAt (fun z=>D.fS z (D.fT (γ₁ (-s))))
    (z226 D (D.fT (γ₁ s),D.fT (γ₁ (-s))))
    (D.fS (D.fT (γ₁ s)) (D.fT (γ₂ 0))):=by
    simpa[i.2.1,D.fT1,D.fSZ _ ag] using z213 D ag ar
   exact ah.comp_hasDerivAt (0:ℝ) hi
  refine ho.congr_of_eventuallyEq ?_
  have aK:CAt (fun t=>γ₁ s*γ₂ t) 0 :=
   continuousAt_const.mul i.1.continuousAt
  filter_upwards[i.1.continuousAt (by simpa[i.2.1] using j),
   aK (by simpa[i.2.1] using D.fO1.mem_nhds hs)] with t ht hst'
  exact(D.fTM _ hst' _ hns).2.trans (congrArg (D.fS · _) (D.fTM _ hs _ ht).2)
 have au:HDA (fun s=>z226 D (D.fT (γ₁ s),D.fT (γ₁ (-s)))
  (D.fL (D.fT (γ₁ s)) w)) (D.fLB v w) 0:=by
  let T:ℝ → J→L[ℝ]J:=fun s=>z226 D (D.fT (γ₁ s),D.fT (γ₁ (-s)))
  let u:ℝ → J:=fun s=>D.fL (D.fT (γ₁ s)) w
  have aL:T 0=ContinuousLinearMap.id ℝ J:=by
   simpa[T,e.2.1,D.fT1] using z217 D k
  have aM:u 0=w:=by simp[u,e.2.1,D.fT1,z21d]
  have aN:HDA u (fderiv ℝ (fun x=>D.fL x w) 0 v) 0:=by
   have hl:CA (fun x=>D.fL x w) 0 :=
    ((apply ℝ J w).contDiff.contDiffAt).comp (0:J) ((z21c D).contDiffAt (bMN 0 D.fRp))
   exact(by simpa[e.2.1,D.fT1] using (hl.differentiableAt z222).hasFDerivAt :
    HasFDerivAt (fun x=>D.fL x w) _ ((D.fT∘γ₁) 0)).comp_hasDerivAt (0:ℝ) e.2.2.2
  have av:HDA (fun s=>D.fT (γ₁ (-s))) (-v) 0:=by
   simpa[comp_def] using (show HDA (D.fT∘γ₁) v (-(0:ℝ)) by
    simpa using e.2.2.2).scomp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  have aw:HasFDerivAt (z226 D) (fderiv ℝ (z226 D) (0,0)) (0,0) :=
   (((z216 D).contDiffAt ((isOpen_ball.prod oBl).mem_nhds
    ⟨k,k⟩)).differentiableAt z222).hasFDerivAt
  have ax:HDA T (fderiv ℝ (z226 D) (0,0) (v,-v)) 0:=by
   have ay:HDA (fun s=>D.fT (γ₁ s)) v 0:=e.2.2.2
   exact(by simpa[e.2.1,D.fT1] using aw :
    HasFDerivAt (z226 D) _ (D.fT (γ₁ 0),D.fT (γ₁ (-0)))).comp_hasDerivAt
    (0:ℝ) (ay.prodMk av)
  have q:HDA (fun s=>T s (u s))
   (T 0 (fderiv ℝ (fun x=>D.fL x w) 0 v) +
    (fderiv ℝ (z226 D) (0,0) (v,-v)) (u 0)) 0:=by
   have hb:=(ContinuousLinearMap.id ℝ (J→L[ℝ]J)).isBoundedBilinearMap.hasFDerivAt (T 0,u 0)
   exact hb.comp_hasDerivAt (0:ℝ) (ax.prodMk aN)
  rw[aL,aM,id_apply] at q
  have ab:HasFDerivAt (fun x:J=>(x,(0:J))) (inl ℝ J J) 0 :=
   (hasFDerivAt_id (0:J)).prodMk (hasFDerivAt_const (𝕜:=ℝ) (0:J) (0:J))
  have ah:fderiv ℝ (z226 D) (0,0) (v,0)=0:=by
   have hc:HasFDerivAt (fun x=>z226 D (x,0))
    ((fderiv ℝ (z226 D) (0,0)).comp (inl ℝ J J)) 0 :=
    HasFDerivAt.comp (g:=z226 D) (0:J) aw ab
   have h0:HasFDerivAt (fun x=>z226 D (x,0)) 0 0 :=
    (hasFDerivAt_const (𝕜:=ℝ) (ContinuousLinearMap.id ℝ J) (0:J)).congr_of_eventuallyEq
     (eOM (bMN 0 D.fRp) fun x hx=>z217 D hx)
   exact congrArg (· v) (hc.unique h0)
  have az:(fderiv ℝ (z226 D) (0,0) (0,v)) w=fderiv ℝ (fun x=>D.fL x v) 0 w:=by
   let f2:=fderiv ℝ (fderiv ℝ (uncurry D.fS)) (0,0)
   have aP:IsSymmSndFDerivAt ℝ (uncurry D.fS) (0,0) :=
    (z21f D k k).isSymmSndFDerivAt
     (by rw[minSmoothness_of_isRCLikeNormedField];exact WithTop.coe_le_coe.mpr le_top)
   have aA:HasFDerivAt (fderiv ℝ (uncurry D.fS)) f2 (0,0) :=
    (((D.fSS.fderiv_of_isOpen (isOpen_ball.prod oBl) (m:=cT)
     (by simp)).contDiffAt ((isOpen_ball.prod oBl).mem_nhds
     ⟨k,k⟩)).differentiableAt z222).hasFDerivAt
   have aQ:fderiv ℝ (z226 D) (0,0) =
    ((compL ℝ J (J × J) J).flip (inl ℝ J J)).comp f2 :=
    (((compL ℝ J (J × J) J).flip (inl ℝ J J)).hasFDerivAt.comp (0,0) aA).fderiv
   have aR:fderiv ℝ (fun x=>D.fL x v) 0 =
    ((apply ℝ J v).comp ((compL ℝ J (J × J) J).flip (inr ℝ J J))).comp
     (f2.comp (inl ℝ J J)):=by
    have aS:HasFDerivAt (fun p:J × J=>z223 D p v)
     (((apply ℝ J v).comp ((compL ℝ J (J × J) J).flip (inr ℝ J J))).comp f2) (0,0) :=
     ((apply ℝ J v).comp ((compL ℝ J (J × J) J).flip (inr ℝ J J))).hasFDerivAt.comp (0,0) aA
    have h:=HasFDerivAt.comp (f:=fun x:J=>(x,(0:J))) (0:J) aS ab
    refine(h.congr_of_eventuallyEq ?_).fderiv
    filter_upwards[bMN 0 D.fRp] with x hx
    exact congrArg (· v) (z2f D hx k).fderiv
   rw[aQ,aR];exact aP.eq (0,v) (w,0)
  have ad:(v,-v)=(v,(0:J)) - ((0:J),v):=by simp
  rw[ad,map_sub,ah,zero_sub,neg_apply,az,← sub_eq_add_neg] at q;exact q
 exact⟨ap.congr_of_eventuallyEq aI,aq,au⟩
private lemma z26 [ITG G][FD J] (D:SLG G J){δ₀ δ₁:ℝ}{z:J→ℝ → J} (hδ₁:0<δ₁) (hδ₁₀:δ₁≤δ₀)
 (af:∀ v∈cb (0:J) δ₀,∀ c∈Icc (-1:ℝ) 1,∀ t∈Icc (-1:ℝ) 1,z (c•v) t=z v (c*t))
 (ao:ContDiffOn ℝ cT (fun v=>z v 1) (ball (0:J) (2*δ₀)))
 (r:∀ v∈cb (0:J) δ₁,∀ γ : ℝ → G,D.fOP v γ → ∀ t∈Icc (-1:ℝ) 1,γ t∈D.U₁∧D.fT (γ t)=z v t)
 {v w:J}{γ₁ γ₂:ℝ → G}(j:D.fOP v γ₁) (i:D.fOP w γ₂) :
 let h:ℕ → ℝ:=fun k=>((k:ℝ)+1)⁻¹;let e:ℕ → ℝ:=fun k=>Real.sqrt (h k)
 let g:ℕ → G:=fun k=>γ₁ (e k)*γ₂ (e k)*γ₁ (-e k)*γ₂ (-e k)
 (∀ k,0<h k)∧Tendsto h atTop (nhds 0)∧Tendsto g atTop (nhds 1) ∧
 Tendsto (fun k=>(h k)⁻¹•D.fT (g k)) atTop (nhds (D.fLB v w)):=by
 intro h e g;have aa:∀ k,0<h k:=fun k => inv_pos.mpr (by positivity)
 have ap:Tendsto h atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
 have ad:Tendsto e atTop (nhds 0):=by simpa[e] using ap.sqrt
 have aB:Tendsto g atTop (nhds 1):=by
  have aq:Tendsto (fun k=>-e k) atTop (nhds 0):=by simpa using ad.neg
  have h1:Tendsto (γ₁∘e) atTop (nhds 1) :=
   (j.2.1▸j.1.continuousAt.tendsto).comp ad
  have h2:Tendsto (γ₂∘e) atTop (nhds 1) :=
   (i.2.1 ▸ i.1.continuousAt.tendsto).comp ad
  have aC:Tendsto (γ₁∘fun k=>-e k) atTop (nhds 1) :=
   (j.2.1▸j.1.continuousAt.tendsto).comp aq
  have aD:Tendsto (γ₂∘fun k=>-e k) atTop (nhds 1) :=
   (i.2.1 ▸ i.1.continuousAt.tendsto).comp aq
  simpa[g,comp_def] using ((h1.mul h2).mul aC).mul aD
 rcases z25 D hδ₁ hδ₁₀ af ao r j i with⟨hκ,hκt,hκs⟩
 let φ : ℝ × ℝ → J:=fun p=>D.fT (γ₁ p.1*γ₂ p.2*γ₁ (-p.1)*γ₂ (-p.2))
 have hφ_cd:CA φ (0,0):=by
  have aE:CA (fun p:ℝ × ℝ=>D.fT (γ₂ (-p.2))) (0,0):=by
   have h0:=(z25 D hδ₁ hδ₁₀ af ao r (v:=0) (w:=w)
    ⟨cCt,rfl,fun _ _ => (mul_one 1).symm,by
     simpa[comp_def,D.fT1] using hasDerivAt_const (0:ℝ) (0:J)⟩ i).1
   have aF:CF (fun p:ℝ × ℝ=>((0:ℝ),-p.2)) :=
    contDiff_const.prodMk (contDiff_neg.comp contDiff_snd)
   simpa[comp_def] using (show CA _ ((0:ℝ),-(0:ℝ)) by
    simpa using h0).comp ((0:ℝ),(0:ℝ)) aF.contDiffAt
  have ar:(0:J)∈ball 0 D.R:=mBS D.fRp
  have ah:CA (fun p:ℝ × ℝ =>
   D.fS (D.fT (γ₁ p.1*γ₂ p.2*γ₁ (-p.1))) (D.fT (γ₂ (-p.2)))) (0,0):=by
   have aG:CA (uncurry D.fS)
    (D.fT (γ₁ 0*γ₂ 0*γ₁ (-0)),D.fT (γ₂ (-0))):=by
    simpa[j.2.1,i.2.1,D.fT1] using z21f D ar ar
   exact aG.comp ((0:ℝ),(0:ℝ)) (hκ.prodMk aE)
  refine ah.congr_of_eventuallyEq ?_
  have o:=D.fO1.mem_nhds D.fM1
  have aH:Continuous (fun p:ℝ × ℝ=>γ₁ p.1*γ₂ p.2*γ₁ (-p.1)) :=
   ((j.1.comp cFs).mul (i.1.comp cSn)).mul
    (j.1.comp (continuous_neg.comp cFs))
  filter_upwards[aH.continuousAt (by simpa[j.2.1,i.2.1] using o),
   (i.1.comp (continuous_neg.comp cSn)).continuousAt
    (by simpa[i.2.1] using o)] with p a b
  exact(D.fTM _ a _ b).2
 let ψ : ℝ × ℝ → J:=fun p=>fderiv ℝ φ p (0,1)
 have hψ_cd:ContDiffAt ℝ (1:ℕ∞) ψ (0,0):=by
  obtain⟨O,ai,aj⟩:=hφ_cd.contDiffOn (m:=(2:ℕ∞))
   (WithTop.coe_le_coe.mpr le_top) (by simp)
  obtain⟨V,ak,ab,al⟩ := _root_.mem_nhds_iff.mp ai
  have aI:ContDiffOn ℝ (1:ℕ∞) (fderiv ℝ φ) V :=
   (aj.mono ak).fderiv_of_isOpen ab (m:=(1:ℕ∞)) (by norm_num)
  have aJ:ContDiff ℝ (1:ℕ∞) (apply ℝ J ((0:ℝ),(1:ℝ)):(ℝ × ℝ→L[ℝ]J)→J) :=
   ContinuousLinearMap.contDiff _
  exact(aJ.comp_contDiffOn aI).contDiffAt (ab.mem_nhds al)
 have hφ_dif:∀ᶠ p:ℝ × ℝ in nhds (0,0),DAt φ p:=by
  obtain⟨O,ai,aj⟩:=hφ_cd.contDiffOn (m:=(1:ℕ∞))
   (WithTop.coe_le_coe.mpr le_top) (by simp)
  obtain⟨V,ak,ab,al⟩ := _root_.mem_nhds_iff.mp ai
  exact eOM (ab.mem_nhds al) fun p hp =>
   ((aj.mono ak).contDiffAt (ab.mem_nhds hp)).differentiableAt one_ne_zero
 have hψ_t:∀ᶠ p:ℝ × ℝ in nhds (0,0),HDA (fun t=>φ (p.1,t)) (ψ p) p.2 :=
  hφ_dif.mono fun ⟨a,b⟩ hp=>by
   simpa[comp_def,ψ] using hp.hasFDerivAt.comp_hasDerivAt b
    (HasDerivAt.prodMk (hasDerivAt_const b a) (hasDerivAt_id b))
 have hφ0t:∀ t,φ (0,t)=0:=fun t=>by
  simp[φ,j.2.1,z225 D i t,D.fT1]
 have hφs0:∀ s,φ (s,0)=0:=fun s=>by
  simp[φ,i.2.1,z225 D j s,D.fT1]
 have hψ_fd:HasFDerivAt ψ ((fst ℝ ℝ ℝ).smulRight (D.fLB v w)) (0,0):=by
  have hd:=(hψ_cd.differentiableAt one_ne_zero).hasFDerivAt
  have aM:HDA (fun t=>ψ (0,t)) 0 0 :=
   (hasDerivAt_const (0:ℝ) (0:J)).congr_of_eventuallyEq<|by
    filter_upwards[(continuous_const.prodMk cId).continuousAt hψ_t] with t ht
    have au:HDA (fun u=>φ (0,u)) (ψ (0,t)) t:=ht;simp only[hφ0t] at au
    exact au.unique (hasDerivAt_const t (0:J))
  have aN:HDA (fun s=>ψ (s,0)) (D.fLB v w) 0:=by
   refine(hκs.sub_const w).congr_of_eventuallyEq ?_
   have o:=D.fO1.mem_nhds D.fM1
   filter_upwards[(continuous_id.prodMk cCt).continuousAt hψ_t,hκt,
    j.1.continuousAt (by simpa[j.2.1] using o),
    (j.1.comp continuous_neg).continuousAt (by simpa[j.2.1] using o)]
    with s ah hkt hs1 hs1n
   have av:HDA (fun t=>D.fT (γ₂ (-t))) (-w) 0:=by
    simpa[comp_def] using (show HDA (D.fT∘γ₂) w (-(0:ℝ)) by
     simpa using i.2.2.2).scomp (0:ℝ) (hasDerivAt_neg (0:ℝ))
   have aw:HasFDerivAt (uncurry D.fS) (fst ℝ J J+snd ℝ J J)
    (D.fT (γ₁ s*γ₂ 0*γ₁ (-s)),D.fT (γ₂ (-0))):=by
    simpa[i.2.1,z225 D j s,D.fT1] using (z2c D).hasFDerivAt
   have ax:=aw.comp_hasDerivAt (0:ℝ) (hkt.prodMk av)
   have hφd:HDA (fun t=>φ (s,t))
    (z226 D (D.fT (γ₁ s),D.fT (γ₁ (-s))) (D.fL (D.fT (γ₁ s)) w) + -w) 0:=by
    have ay:HDA (fun t=>D.fS (D.fT (γ₁ s*γ₂ t*γ₁ (-s)))
     (D.fT (γ₂ (-t))))
     (z226 D (D.fT (γ₁ s),D.fT (γ₁ (-s))) (D.fL (D.fT (γ₁ s)) w) + -w) 0 :=
     ax
    refine ay.congr_of_eventuallyEq ?_
    have hc:Continuous (fun t=>γ₁ s*γ₂ t*γ₁ (-s)) :=
     (continuous_const.mul i.1).mul cCt
    have aO:γ₁ s*γ₂ 0*γ₁ (-s)=1:=by simp[i.2.1,z225 D j s]
    filter_upwards[hc.continuousAt (aO.symm▸o),
     (i.1.comp continuous_neg).continuousAt (by simpa[i.2.1] using o)] with t a b
    exact(D.fTM _ a _ b).2
   have az:HDA (fun t=>φ (s,t)) (ψ (s,0)) 0:=ah;simpa[sub_eq_add_neg] using az.unique hφd
  have aP:HDA (fun s:ℝ=>(s,(0:ℝ))) (1,0) 0 :=
   (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  have aQ:HDA (fun t:ℝ=>((0:ℝ),t)) (0,1) 0 :=
   (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id' (0:ℝ))
  have aR:fderiv ℝ ψ (0,0) (1,0)=D.fLB v w :=
   (HasFDerivAt.comp_hasDerivAt (f:=fun s:ℝ=>(s,(0:ℝ))) (0:ℝ) hd aP).unique aN
  have ae:fderiv ℝ ψ (0,0) (0,1)=0 :=
   (HasFDerivAt.comp_hasDerivAt (f:=fun t:ℝ=>((0:ℝ),t)) (0:ℝ) hd aQ).unique aM
  have am:fderiv ℝ ψ (0,0)=(fst ℝ ℝ ℝ).smulRight (D.fLB v w):=by
   apply cEx;rintro⟨a,b⟩
   rw[show (a,b)=a•((1:ℝ),(0:ℝ))+b•((0:ℝ),(1:ℝ)) by simp,
    map_add,map_smul,map_smul,aR,ae];simp
  exact am▸hd
 have hψ0:ψ (0,0)=0 :=
  hψ_t.self_of_nhds.unique (by simpa only[hφ0t] using hasDerivAt_const (0:ℝ) (0:J))
 refine⟨aa,ap,aB,Metric.tendsto_atTop.mpr fun ε hε=>?_⟩
 obtain⟨ρ,hρ,hρb⟩:=Metric.eventually_nhds_iff.mp <|
  (Asymptotics.isLittleO_iff.mp hψ_fd.isLittleO (hPs hε)).and hψ_t
 obtain⟨N,hN⟩:=Filter.eventually_atTop.mp (ad (bMN 0 hρ));refine⟨N,fun k hk=>?_⟩
 have q:0<e k:=Real.sqrt_pos.mpr (aa k)
 have an:e k<ρ:=by
  simpa[rNN q.le] using mem_ball_zero_iff.mp (hN k hk)
 have ag:∀ t∈Icc 0 (e k),dist (e k,t) ((0:ℝ),(0:ℝ))<ρ:=fun t ht=>by
  rw[Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,aPs q,
   aNNg ht.1,max_eq_left ht.2];exact an
 have aA:=(convex_Icc 0 (e k)).norm_image_sub_le_of_norm_hasDerivWithin_le
  (f:=fun t=>φ (e k,t) - (t*e k)•D.fLB v w) (C:=ε / 2*e k)
  (fun t ht=>((hρb (ag t ht)).2.sub
   (((hasDerivAt_id t).mul_const (e k)).smul_const (D.fLB v w))).hasDerivWithinAt)
  (fun t ht=>by
   have hb:=(hρb (ag t ht)).1
   have aS:‖((e k,t) - ((0:ℝ),(0:ℝ)))‖=e k:=by
    rw[Prod.mk_sub_mk,sub_zero,sub_zero,Prod.norm_mk,rNN q.le,rNN ht.1,max_eq_left ht.2]
   rw[aS] at hb;simpa[hψ0] using hb)
  ⟨le_rfl,q.le⟩ ⟨q.le,le_rfl⟩
 have ae:e k*e k=h k:=Real.mul_self_sqrt (aa k).le
 simp only[hφs0,zero_mul,zero_smul,sub_zero,ae,rNN q.le] at aA;rw[mul_assoc,ae] at aA
 have am:(h k)⁻¹•φ (e k,e k) - D.fLB v w =
  (h k)⁻¹•(φ (e k,e k) - h k•D.fLB v w):=by
  rw[smul_sub,inv_smul_smul₀ (aa k).ne']
 rw[dEN];change ‖(h k)⁻¹•φ (e k,e k) - D.fLB v w‖<ε;refine lLL ?_ (hLS hε)
 rw[am,nSm,rNN (inv_nonneg.mpr (aa k).le)];exact(inv_mul_le_iff₀ (aa k)).mpr (by linarith)
private lemma z224 {𝔹 : Type*}[NormedRing 𝔹][NormedAlgebra ℝ 𝔹][CompleteSpace 𝔹] :
 CF (nexp:𝔹 → 𝔹):=by
 have h:=NormedSpace.hasFPowerSeriesOnBall_exp_of_radius_pos (𝕂:=ℝ) (𝔸:=𝔹)
  (by rw[NormedSpace.expSeries_radius_eq_top];exact ENNReal.coe_lt_top)
 rw[NormedSpace.expSeries_radius_eq_top] at h
 exact(AnalyticOnNhd.contDiff fun _ _ => h.analyticAt_of_mem (by simp))
private lemma z210 {F:Type*}[NACG F][NSR F] [FD F](T:F→L[ℝ]F) (c:ℝ) (x:F) (t:ℝ) :
 HDA (fun s:ℝ=>nexp ((c*s)•T) x)
  ((c•T) (nexp ((c*t)•T) x)) t:=by
 have h:=hasDerivAt_exp_smul_const (c•T) t;rw[((Commute.refl (c•T)).smul_left t).exp_left] at h
 have e:HDA (fun s:ℝ=>nexp (s•(c•T)) x)
  ((c•T) (nexp (t•(c•T)) x)) t :=
  (apply ℝ F x).hasFDerivAt.comp_hasDerivAt t h
 have d:(fun s:ℝ=>nexp (s•(c•T)) x) =
  fun s=>nexp ((c*s)•T) x:=by ext s;rw[smul_smul,mul_comm]
 rwa[d,smul_smul,mul_comm t c] at e
private lemma z2b {F:Type*}[NACG F][NSR F] [FD F](T:F→L[ℝ]F) (f:ℝ → F)
 (q:∀ t:ℝ,HDA f (T (f t)) t) (s:ℝ) :
 f s=nexp (s•T) (f 0):=by
 have d:∀(g:ℝ → F),(∀ t,HDA g (T (g t)) t) →
  nexp ((-s)•T) (g s)=g 0:=fun g r=>by
  have k:∀ t,HDA (fun u=>nexp ((-u)•T) (g u)) 0 t:=fun t=>by
   have o:=hasDerivAt_exp_smul_const (-T) t;rw[((Commute.refl (-T)).smul_left t).exp_left] at o
   have i:HDA (fun u:ℝ=>nexp ((-u)•T))
    ((-T)*nexp ((-t)•T)) t:=by simpa[neg_smul,smul_neg] using o
   have z:=((ContinuousLinearMap.id ℝ (F→L[ℝ]F)).isBoundedBilinearMap.hasFDerivAt
    (nexp ((-t)•T),g t)).comp_hasDerivAt t (i.prodMk (r t))
   have e:nexp ((-t)•T) (T (g t))=T (nexp ((-t)•T) (g t)) :=
    congrArg (· (g t)) (((Commute.refl T).smul_left (-t)).exp_left)
   have hz:nexp ((-t)•T) (T (g t)) + -(T (nexp ((-t)•T) (g t)))=0:=by
    rw[e,add_neg_cancel]
   exact hz▸z
  simpa[NormedSpace.exp_zero] using
   is_const_of_deriv_eq_zero (fun t=>(k t).differentiableAt) (fun t=>(k t).deriv) s 0
 have h1:=congrArg (fun x=>nexp (s•T) x) (d f q)
 have e:nexp (s•T) (nexp ((-s)•T) (f s)) =
  nexp ((-s)•T) (nexp (s•T) (f s)) :=
  congrArg (· (f s)) (((Commute.refl T).smul_left s |>.smul_right (-s)).exp)
 have p:=d (fun u=>nexp (u•T) (f s))
  fun t=>by simpa using z210 T 1 (f s) t
 have j:nexp (0:F→L[ℝ]F)=1:=NormedSpace.exp_zero;rw[zero_smul,j] at p
 exact(p.symm.trans e.symm).trans h1
private noncomputable def z227 {E:Type*}[NACG E][NSR E] [FD E](A:E→L[ℝ]E):E→L[ℝ]E :=
 LinearMap.toContinuousLinearMap
  { toFun:=fun w=>∫ u in (0:ℝ)..1,nexp ((-u)•A) w
    map_add':=fun x y=>by
     have d:∀ z:E,IIn (fun u:ℝ=>nexp ((-u)•A) z)
      vol 0 1:=fun z =>
      (((apply ℝ E z).continuous.comp (z224.continuous.comp
       (continuous_neg.smul cCt)))).intervalIntegrable 0 1
     simp only[map_add];exact iIA (d x) (d y)
    map_smul':=fun c x=>by
     simp only[map_smul,RingHom.id_apply,iIS] }
private lemma z218 {E:Type*}[NACG E][NSR E] [FD E](A:E→L[ℝ]E) (w:E) :
 z227 A w = ∫ u in (0:ℝ)..1,nexp ((-u)•A) w:=rfl
private lemma z21b {E:Type*}[NACG E][NSR E] [FD E]:z227 (0:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E:=by
 ext w;simp[z218,NormedSpace.exp_zero]
private lemma z21e {E:Type*}[NACG E][NSR E] [FD E](R:ℝ) :
 ∃ K:ℝ,0<K∧∀ A∈cb (0:E→L[ℝ]E) R,∀ B∈cb (0:E→L[ℝ]E) R,
  ‖z227 A - z227 B‖≤K*‖A - B‖:=by
 obtain⟨K,k,j⟩:=z27 isOpen_univ (kCB (0:E→L[ℝ]E) R)
  (convex_closedBall 0 R) (subset_univ _) (z224.contDiffOn)
 refine⟨K,k,fun A hA B hB=>opNorm_le_bound _ (by positivity) fun w=>?_⟩
 have e:∀{T:E→L[ℝ]E},T∈cb 0 R→∀ u∈Icc (0:ℝ) 1,
  (-u)•T∈cb 0 R:=fun p u i=>by
  rw[mCZ,nSm,rNA,abs_neg,aNNg i.1]
  exact(mul_le_of_le_one_left (nNN _) i.2).trans (mem_closedBall_zero_iff.mp p)
 have o:∀ T:E→L[ℝ]E,IIn (fun u:ℝ=>nexp ((-u)•T) w)
  vol 0 1:=fun T =>
  (((apply ℝ E w).continuous.comp (z224.continuous.comp
   (continuous_neg.smul cCt)))).intervalIntegrable 0 1
 rw[sub_apply,z218,z218,← iIB (o A) (o B)]
 have q := iNB (C:=K*‖A - B‖*‖w‖)
  fun u i=>by
   have d:u∈Icc (0:ℝ) 1:=by rw[uIoc_of_le zLO] at i;exact⟨i.1.le,i.2⟩
   change ‖(nexp ((-u)•A) - nexp ((-u)•B)) w‖ ≤ _;refine(le_opNorm _ w).trans (mLR ?_ (nNN w))
   refine(j _ (e hA u d) _ (e hB u d)).trans ?_
   rw[← smul_sub,nSm,rNA,abs_neg,aNNg d.1];exact mLL (mul_le_of_le_one_left (nNN _) d.2) k.le
 simpa using q
private lemma z21a {E:Type*}[NACG E][NSR E] [FD E](α A B:E→L[ℝ]E) (d:∀ x,B (α x)=α (A x)) (w:E) :
 z227 B (α w)=α (z227 A w):=by
 have e:∀ s:ℝ,nexp (s•B) (α w)=α (nexp (s•A) w):=fun s=>by
  symm;simpa[NormedSpace.exp_zero] using z2b B
   (fun t=>α (nexp (t•A) w)) (fun t=>by
    have i:HDA (fun r=>nexp (r•A) w)
     (A (nexp (t•A) w)) t:=by simpa using z210 A 1 w t
    simpa[comp_def,← d] using α.hasFDerivAt.comp_hasDerivAt t i) s
 have j:IIn (fun u:ℝ=>nexp ((-u)•A) w)
  vol 0 1 :=
  (((apply ℝ E w).continuous.comp (z224.continuous.comp
   (continuous_neg.smul cCt)))).intervalIntegrable 0 1
 rw[z218,z218,← α.intervalIntegral_comp_comm j];exact iIC fun u _ => e (-u)
private structure CLD {G:Type*}[Group G][TSp G] {J:Type}[NACG J][NSR J]
 (D:SLG G J) where
 fA:SMd ℝ J
 fBM:∀ v∈fA,∀ w∈fA,D.fLB v w∈fA
 f1P:fA→ℝ → G
 fIO:∀ v:fA,D.fOP v.1 (f1P v)
 fOZ:∀ t:ℝ,f1P 0 t=1
 fOS:∀(c:ℝ) (v:fA) (t:ℝ),f1P (c•v) t=f1P v (c*t)
 fE:fA→G
 fED:∀ v:fA,fE v=f1P v 1
 fε : ℝ
 fEp:0<fε
 W:Set G
 isOpen_W:IsOpen W
 one_mem_W:(1:G)∈W
 W_sub_U₁:W⊆D.U₁
 W_eq:W=fE '' ball 0 fε
 fEO:∀ ε : ℝ,0<ε → ε≤fε → IsOpen (fE '' ball 0 ε)
 fEI:InjOn fE (ball 0 fε)
 fEC:ContinuousOn fE (ball 0 fε)
 fG:G→fA
 fLCg:ContinuousOn fG W
 fLE:∀ v∈ball (0:fA) fε,fG (fE v)=v
 fEL:∀ g∈W,fG g∈ball (0:fA) fε∧fE (fG g)=g
 smooth_expJ:ContDiffOn ℝ cT (fun v:fA=>D.fT (fE v)) (ball 0 fε)
 hasStrictFDerivAt_expJ:HSF (fun v:fA=>D.fT (fE v)) fA.subtypeL 0
 fDC:G→(fA≃ₗ[ℝ]fA)
 fDC1:∀(φ : G) (v:fA) (t:ℝ),
  φ * f1P v t*φ⁻¹=f1P (fDC φ v) t
 fDC0:fDC 1 = LinearEquiv.refl ℝ fA
 fDCM:∀ φ ψ : G,fDC (φ * ψ)=(fDC ψ).trans (fDC φ)
 fDCB:∀(φ : G) (v w:fA),
  (fDC φ ⟨D.fLB v.1 w.1,fBM v.1 v.2 w.1 w.2⟩).1 = D.fLB (fDC φ v).1 (fDC φ w).1
 continuous_dConj_apply:∀ v:fA,Continuous (fun φ : G=>fDC φ v)
 fAM:∀ α : fA≃ₗ[ℝ]fA,
  (∀ v w:fA,(α ⟨D.fLB v.1 w.1,fBM v.1 v.2 w.1 w.2⟩).1 = D.fLB (α v).1 (α w).1) →
  ∃ ε_α : ℝ,0<ε_α∧ε_α≤fε ∧
   ∀ v∈ball (0:fA) ε_α,∀ w∈ball (0:fA) ε_α,
    fE v*fE w∈W ∧
    fE (α v)*fE (α w)=fE (α (fG (fE v*fE w)))
 euler_closed_subgroup:∀(H:SGp G),IsClosed (H:Set G) →
  ∀(h:ℕ → ℝ) (g:ℕ → G) (v:J),
   (∀ k,0<h k)→(∀ k,g k∈H) →
   Tendsto h atTop (nhds 0)→Tendsto g atTop (nhds 1) →
   Tendsto (fun k=>(h k)⁻¹•D.fT (g k)) atTop (nhds v) →
   ∃ hv:v∈fA,∀ t:ℝ,f1P ⟨v,hv⟩ t∈H
private lemma z2d {E:Type*}[NACG E][NSR E]
 [CompleteSpace E]{T:E→L[ℝ]E}(h:‖ContinuousLinearMap.id ℝ E - T‖≤1/2) :
 ∃ S:E→L[ℝ]E,‖S‖≤2 ∧ S.comp T=ContinuousLinearMap.id ℝ E ∧
  T.comp S=ContinuousLinearMap.id ℝ E:=by
 let u:=Units.oneSub (1 - T) (lLL h (by norm_num))
 have e:(u:E→L[ℝ]E)=T:=by simp[u]
 refine⟨↑u⁻¹,?_,by rw[← ContinuousLinearMap.mul_def,← e,u.inv_mul];rfl,
  by rw[← ContinuousLinearMap.mul_def,← e,u.mul_inv];rfl⟩
 have d:(↑u⁻¹:E→L[ℝ]E)=1+(1 - T)*↑u⁻¹:=by
  have:(1 - (1 - T))*(↑u⁻¹:E→L[ℝ]E)=1:=u.mul_inv
  rw[sub_mul,one_mul] at this;exact eq_add_of_sub_eq this
 have i:=(nAL (1:E→L[ℝ]E) ((1 - T)*↑u⁻¹)).trans
  (add_le_add (opNorm_le_bound (1:E→L[ℝ]E) zLO fun x=>by simp)
   ((norm_mul_le _ _).trans (mLR h (nNN _))))
 rw[← d] at i;linarith
private lemma z29 {G:Type*}[Group G][TSp G] [ITG G][T2Space G]{J:Type}[NACG J][NSR J]
 [FD J](D:SLG G J) (fA:SMd ℝ J)
 {E:Type}[NACG E][NSR E][FD E]
 (d:fA≃L[ℝ]E)
 (aX:∀ v∈fA,∀ w∈fA,D.fLB v w∈fA)
 (o:J→L[ℝ]fA) (aY:∀ v:fA,o v.1=v)
 (op:fA→ℝ → G) (ar:∀ v:fA,D.fOP v.1 (op v))
 (aj:∀(c:ℝ) (v:fA) (t:ℝ),op (c•v) t=op v (c*t))
 {fε : ℝ}(hε₁:0<fε)
 (aZ:∀ ε,0<ε → ε≤fε → IsOpen ((fun v:fA=>op v 1) '' ball 0 ε))
 (aK:(fun v:fA=>op v 1) '' ball 0 fε⊆D.U₁)
 (a0:ContinuousOn (fun v:fA=>op v 1) (ball 0 fε))
 (fG:G→fA) (aa:∀ v∈ball (0:fA) fε,fG (op v 1)=v)
 (az:∀ g∈(fun v:fA=>op v 1) '' ball 0 fε,fG g∈ball (0:fA) fε∧op (fG g) 1=g)
 (e:E→L[ℝ](E→L[ℝ]E))
 (a9:∀ v w:fA,(d.symm (e (d v) (d w))).1=D.fLB v.1 w.1)
 (aQ:HSF (fun v:fA=>D.fT (op v 1)) fA.subtypeL 0)
 (an:ContDiffOn ℝ cT (fun v:fA=>D.fT (op v 1)) (ball 0 fε))
 (bw:∀ v∈ball (0:fA) fε,∀ w:fA,fderiv ℝ (fun z:fA=>D.fT (op z 1)) v w =
  D.fL (D.fT (op v 1)) (d.symm (z227 (e (d v)) (d w))).1)
 (α : fA≃ₗ[ℝ]fA)
 (hα : ∀ v w:fA,(α ⟨D.fLB v.1 w.1,aX v.1 v.2 w.1 w.2⟩).1 = D.fLB (α v).1 (α w).1) :
 ∃ ε_α : ℝ,0<ε_α∧ε_α≤fε ∧
  ∀ v∈ball (0:fA) ε_α,∀ w∈ball (0:fA) ε_α,
   op v 1*op w 1∈(fun z:fA=>op z 1) '' ball 0 fε ∧
   op (α v) 1*op (α w) 1=op (α (fG (op v 1*op w 1))) 1:=by
 have _ : CompleteSpace J:=FiniteDimensional.complete ℝ J
 have _ : CompleteSpace E:=FiniteDimensional.complete ℝ E;let fE:fA→G:=fun v=>op v 1
 let j:fA→J:=fun v=>D.fT (fE v)
 have aE:j 0=0:=by
  have:fE 0=1:=by change op 0 1=1;rw[← zero_smul ℝ (0:fA),aj,zero_mul,(ar 0).2.1]
  simp[j,this,D.fT1]
 let k:E→E:=fun z=>d (o (j (d.symm z)))
 have aF:HSF k (ContinuousLinearEquiv.refl ℝ E:E→L[ℝ]E) 0:=by
  have h1:=(show HSF j fA.subtypeL (d.symm 0) by
   simpa using aQ).comp (0:E) (d.symm:E→L[ℝ]fA).hasStrictFDerivAt
  have h2:=((d:fA→L[ℝ]E).comp o).hasStrictFDerivAt.comp (0:E) h1
  have he:((d:fA→L[ℝ]E).comp o).comp
   (fA.subtypeL.comp (d.symm:E→L[ℝ]fA)) =
   (ContinuousLinearEquiv.refl ℝ E:E→L[ℝ]E):=by
   apply cEx;intro z;simp[aY]
  exact he▸h2
 let ph:=aF.toOpenPartialHomeomorph k;let ao:fA→fA:=fun y=>d.symm (ph.symm (d y))
 have aR:ContDiffOn ℝ cT k ((d.symm:E→L[ℝ]fA) ⁻¹' ball 0 fε) :=
  (d:fA→L[ℝ]E).contDiff.comp_contDiffOn (o.contDiff.comp_contDiffOn
   (an.comp (d.symm:E→L[ℝ]fA).contDiff.contDiffOn fun _ h=>h))
 have av:IsOpen ((d.symm:E→L[ℝ]fA) ⁻¹' ball 0 fε) :=
  isOpen_ball.preimage d.symm.continuous
 have aB:∀ᶠ v:fA in nhds 0,
  ao (o (j v))=v∧DAt ao (o (j v)):=by
  have ba:(0:E)∈(d.symm:E→L[ℝ]fA) ⁻¹' ball 0 fε:=by
   simp[mBS hε₁]
  have bb:CAt (fderiv ℝ k) 0 :=
   (aR.fderiv_of_isOpen av (m:=(0:ℕ∞)) (by simp)).continuousOn.continuousAt
    (av.mem_nhds ba)
  have bx:Tendsto (fun z:E=>‖ContinuousLinearMap.id ℝ E - fderiv ℝ k z‖)
   (nhds 0) (nhds 0):=by
   have bz:fderiv ℝ k 0=ContinuousLinearMap.id ℝ E:=aF.hasFDerivAt.fderiv
   simpa[bz] using ((tendsto_const_nhds (x:=ContinuousLinearMap.id ℝ E)).sub bb.tendsto).norm
  have bc:ph.source∈nhds (0:E) :=
   ph.open_source.mem_nhds (aF.mem_toOpenPartialHomeomorph_source)
  have bA:(d:fA→L[ℝ]E) ⁻¹' (ph.source ∩
   (((d.symm:E→L[ℝ]fA) ⁻¹' ball 0 fε) ∩
    {z | ‖ContinuousLinearMap.id ℝ E - fderiv ℝ k z‖<1/2}))∈nhds (0:fA) :=
   d.continuous.continuousAt (by
    simpa using inter_mem bc (inter_mem (av.mem_nhds ba)
     (bx.eventually (bMN 0 (by norm_num:(0:ℝ)<1/2)))))
  filter_upwards[bA] with v ⟨a1,ag,bB⟩
  have a2:ph.symm (k (d v))=d v:=ph.left_inv a1
  refine⟨by dsimp[ao,k] at a2 ⊢;rw[d.symm_apply_apply] at a2;rw[a2,d.symm_apply_apply],?_⟩
  have bd:‖ContinuousLinearMap.id ℝ E - fderiv ℝ k (d v)‖≤1/2 := lOL bB;obtain⟨S,_,aL,bC⟩:=z2d bd
  let eL:E≃L[ℝ]E:=ContinuousLinearEquiv.equivOfInverse (fderiv ℝ k (d v)) S
   (fun x=>congrArg (· x) aL) (fun x=>congrArg (· x) bC)
  have b3:HSF k (eL:E→L[ℝ]E) (d v) :=
   (aR.contDiffAt (av.mem_nhds ag)).hasStrictFDerivAt z222
  have be:HSF k (eL:E→L[ℝ]E) (ph.symm (k (d v))):=by
   have:ph.symm (k (d v))=d v:=ph.left_inv a1;rwa[this]
  have bf:DAt ph.symm (d (o (j v))):=by
   simpa[ph,k] using (ph.hasStrictFDerivAt_symm (ph.map_source a1) be).differentiableAt
  exact(d.symm:E→L[ℝ]fA).differentiableAt.comp _
   (bf.comp _ (d:fA→L[ℝ]E).differentiableAt)
 obtain⟨Kψ,hKψ,hψl⟩:=z21e (E:=E) (‖e‖+1)
 have hψc:∀ z:E,‖z‖≤1→‖ContinuousLinearMap.id ℝ E - z227 (e z)‖ ≤
  Kψ * ‖e‖*‖z‖:=fun z hz=>by
  have bD:e z∈cb 0 (‖e‖+1):=by
   rw[mCZ];exact(le_opNorm e z).trans (by nlinarith [nNN e])
  rw[← z21b,nSR]
  exact(hψl _ bD 0 (mCS (by positivity))).trans
   (by rw[sub_zero,mul_assoc];exact mLL (le_opNorm e z) hKψ.le)
 have aH:CAt (fun v:fA=>D.fL (j v)) 0 :=
  ((z21c D).continuousOn.continuousAt
   (by simpa[aE] using bMN (0:J) D.fRp)).comp aQ.continuousAt
 have aC:∀ᶠ v:fA in nhds 0,Injective (D.fL (j v)):=by
  have bE:D.fL (j 0)=ContinuousLinearMap.id ℝ J:=by rw[aE,z21d]
  have bF:Tendsto (fun v:fA=>‖ContinuousLinearMap.id ℝ J - D.fL (j v)‖)
   (nhds 0) (nhds 0):=by
   simpa[bE] using ((tendsto_const_nhds (x:=ContinuousLinearMap.id ℝ J)).sub aH.tendsto).norm
  filter_upwards[bF.eventually (bMN 0 (by norm_num:(0:ℝ)<1/2))]
   with v hv x y hxy
  obtain⟨S,_,aL,_⟩:=z2d (by simpa using (mem_ball_zero_iff.mp hv).le)
  simpa using (congrArg (· x) aL).symm.trans
   ((congrArg S hxy).trans (congrArg (· y) aL))
 let rE:ℝ:=min 1 ((2*(Kψ * ‖e‖+1))⁻¹);have bg:0<rE := lt_min zTO (inv_pos.mpr (by positivity))
 have hψ_half:∀ z∈cb (0:E) rE,
  ‖ContinuousLinearMap.id ℝ E - z227 (e z)‖≤1/2:=fun z hz=>by
  have bh:‖z‖≤rE:=mem_closedBall_zero_iff.mp hz;refine(hψc z (bh.trans (min_le_left _ _))).trans ?_
  have:‖z‖≤(2*(Kψ * ‖e‖+1))⁻¹:=bh.trans (min_le_right _ _);have hd:0<2*(Kψ * ‖e‖+1):=by positivity
  rw[le_div_iff₀ two_pos]
  calc
   Kψ * ‖e‖*‖z‖*2≤(Kψ * ‖e‖+1)*(2*‖z‖):=by nlinarith [nNN z]
   _ ≤ (Kψ * ‖e‖+1)*(2*(2*(Kψ * ‖e‖+1))⁻¹):=by gcongr
   _ = 1:=by field_simp
 have aI:∀ z:E,∃ S:E→L[ℝ]E,z∈cb (0:E) rE →
  ‖S‖≤2∧(∀ u,S (z227 (e z) u)=u)∧(∀ u,z227 (e z) (S u)=u):=fun z=>by
  by_cases hz:z∈cb (0:E) rE
  · rcases z2d (hψ_half z hz) with⟨S,hn,hl,hr⟩
    exact⟨S,fun _ => ⟨hn,fun u=>congrArg (· u) hl,fun u=>congrArg (· u) hr⟩⟩
  · exact⟨0,fun h=>absurd h hz⟩
 choose i ah using aI
 have ai:∀ z∈cb (0:E) rE,‖i z‖≤2 ∧
  ∀ u:E,i z (z227 (e z) u)=u:=fun z hz =>
  ⟨(ah z hz).1,(ah z hz).2.1⟩
 have ap:∀ z∈cb (0:E) rE,∀ u:E,z227 (e z) (i z u)=u :=
  fun z hz=>(ah z hz).2.2
 have aD:∀ q:E,LipschitzOnWith (4*Kψ * ‖e‖*‖q‖).toNNReal
  (fun z => i z q) (cb 0 rE):=fun q=>by
  rw[lipschitzOnWith_iff_norm_sub_le];intro x hx y hy;rw[Real.coe_toNNReal _ (by positivity)]
  have bI:i x q - i y q =
   i x ((z227 (e y) - z227 (e x)) (i y q)):=by
   simp[sub_apply,ap y hy,(ai x hx).2]
  have hR:∀{z:E},z∈cb 0 rE→e z∈cb 0 (‖e‖+1):=fun hz=>by
   rw[mCZ];have:‖_‖≤1:=(mem_closedBall_zero_iff.mp hz).trans (min_le_left _ _)
   exact(le_opNorm e _).trans (by nlinarith [nNN e])
  rw[bI]
  have h1:‖z227 (e y) - z227 (e x)‖≤Kψ * (‖e‖*‖x - y‖):=by
   refine(hψl _ (hR hy) _ (hR hx)).trans (mLL ?_ hKψ.le)
   rw[nSR (e y) (e x),← map_sub];exact le_opNorm e (x - y)
  have h2:‖i y q‖≤2*‖q‖ :=
   (le_opNorm _ _).trans (mLR (ai y hy).1 (nNN _))
  calc
   ‖i x ((z227 (e y) - z227 (e x)) (i y q))‖
    ≤ 2*‖(z227 (e y) - z227 (e x)) (i y q)‖ :=(le_opNorm _ _).trans (mLR (ai x hx).1 (nNN _))
   _ ≤ 2*((Kψ * (‖e‖*‖x - y‖))*(2*‖q‖)) :=
    mLL ((le_opNorm _ _).trans
     (mul_le_mul h1 h2 (nNN _) (by positivity))) two_pos.le
   _ = 4*Kψ * ‖e‖*‖q‖*‖x - y‖:=by ring
 obtain⟨r₀,a3,ak⟩:=Metric.eventually_nhds_iff.mp <|
  aB.and (aC.and (bMN (0:fA)
   (lt_min hε₁ (div_pos bg (show 0<‖(d:fA→L[ℝ]E)‖+1 by positivity)))))
 have af:∀{v w:fA},(∀ t∈Icc (0:ℝ) 1,fE v*fE (t•w)∈fE '' ball 0 r₀) →
  ∀ t∈Icc (0:ℝ) 1,d (fG (fE v*fE (t•w)))∈cb 0 rE ∧
   HDW (fun s=>d (fG (fE v*fE (s•w))))
    (i (d (fG (fE v*fE (t•w)))) (d w)) (Icc 0 1) t:=by
  intro v w bj t ht;let z:ℝ → fA:=fun s=>fG (fE v*fE (s•w))
  have aq:∀ s∈Icc (0:ℝ) 1,‖z s‖<r₀∧fE (z s)=fE v*fE (s•w):=fun s hs=>by
   rcases bj s hs with⟨u,hu,aM⟩
   have bJ:u∈ball 0 fε:=mem_ball_zero_iff.mpr
    ((mem_ball_zero_iff.mp (ak (mem_ball.mp hu)).2.2).trans_le (min_le_left _ _))
   have aN:z s=u:=by dsimp[z];rw[← aM,aa u bJ]
   exact⟨aN▸mem_ball_zero_iff.mp hu,aN▸aM⟩
  rcases ak (show dist (z t) 0<r₀ by simpa using (aq t ht).1) with⟨⟨bK,bL⟩,hlinj,hzb⟩
  have a5:z t∈ball 0 fε:=mem_ball_zero_iff.mpr
   ((mem_ball_zero_iff.mp hzb).trans_le (min_le_left _ _))
  have bk:d (z t)∈cb 0 rE:=by
   rw[mCZ]
   have h1:‖z t‖<rE/(‖(d:fA→L[ℝ]E)‖+1) :=
    (mem_ball_zero_iff.mp hzb).trans_le (min_le_right _ _)
   exact(le_opNorm (d:fA→L[ℝ]E) (z t)).trans
    ((lt_div_iff₀' (by positivity)).mp h1 |>.le.trans' (by nlinarith [nNN (z t)]))
  have bl:HDA (fun s=>D.fT (fE v*fE (s•w)))
   (D.fL (j (z t)) w.1) t:=by
   have aU:fE (z t)∈D.U₁:=aK ⟨z t,a5,rfl⟩
   have hl:HasFDerivAt (fun y=>D.fS (j (z t)) y) (D.fL (j (z t))) 0:=by
    have h:=z2f D (D.fMT (D.fS1 aU)) (mBS D.fRp);rwa[← h.fderiv] at h
   have b6:=(show HasFDerivAt (fun y=>D.fS (j (z t)) y) _ ((D.fT∘op w) 0) by
    simpa[(ar w).2.1,D.fT1] using hl).comp_hasDerivAt (0:ℝ) (ar w).2.2.2
   have bM:HDA (fun s:ℝ=>s - t) 1 t:=(hasDerivAt_id' t).sub_const t
   have bm:HDA (fun r=>D.fS (j (z t)) (D.fT (op w r)))
    (D.fL (j (z t)) w.1) (t - t):=by rwa[sub_self]
   have hc:=HasDerivAt.scomp (h:=fun s:ℝ=>s - t) t bm bM;rw[one_smul] at hc
   have bN:(fun s=>D.fS (j (z t)) (D.fT (op w (s - t))))=ᶠ[nhds t]
    fun s=>D.fT (fE v*fE (s•w)):=by
    have h0:Tendsto (fun s=>op w (s - t)) (nhds t) (nhds 1):=by
     rw[← (ar w).2.1]
     exact((ar w).1.continuousAt (x:=0)).tendsto.comp
      (by simpa only[sub_self,id_eq] using (tendsto_id (x:=nhds t)).sub (tendsto_const_nhds
        (x:=t)))
    filter_upwards[h0 (D.fO1.mem_nhds D.fM1)] with s hs
    have bn:fE (z t)*op w (s - t)=fE v*fE (s•w):=by
     simp only[fE,(aq t ht).2,aj,mul_one,mul_assoc,← (ar w).2.2.1,add_sub_cancel]
    simpa[j,bn] using (D.fTM _ aU _ hs).2.symm
   exact hc.congr_of_eventuallyEq bN.symm
  have bo:HDW z (derivWithin z (Icc 0 1) t) (Icc 0 1) t:=by
   have bp:HasFDerivAt ao (fderiv ℝ ao (o (j (z t))))
    (o (D.fT (fE v*fE (t•w)))):=by
    simpa only[j,(aq t ht).2] using bL.hasFDerivAt
   have bO:HDA (fun s=>o (D.fT (fE v*fE (s•w)))) _ t :=
    o.hasFDerivAt.comp_hasDerivAt t bl
   have hp:=HasFDerivAt.comp_hasDerivAt (f:=fun s=>o (D.fT (fE v*fE (s•w)))) t bp bO
   have bP:=hp.hasDerivWithinAt.congr (fun s hs=>by
    rcases ak (show dist (z s) 0<r₀ by simpa using (aq s hs).1) with⟨⟨hl,_⟩,_⟩
    simpa[j,(aq s hs).2] using hl.symm)
    (by simpa[j,(aq t ht).2] using bK.symm)
   rwa[bP.derivWithin (uniqueDiffOn_Icc zTO t ht)]
  have bq:=(((an.contDiffAt (isOpen_ball.mem_nhds a5)).differentiableAt
   z222).hasFDerivAt.comp_hasDerivWithinAt t bo).congr
   (fun s hs=>congrArg D.fT (aq s hs).2.symm) (congrArg D.fT (aq t ht).2.symm)
  have aO:fderiv ℝ j (z t) (derivWithin z (Icc 0 1) t)=D.fL (j (z t)) w.1 :=
   (uniqueDiffOn_Icc zTO t ht).eq_deriv _ bq bl.hasDerivWithinAt
  rw[bw (z t) a5] at aO
  have br:z227 (e (d (z t))) (d (derivWithin z (Icc 0 1) t))=d w:=by
   have h1:=hlinj aO
   have h2:d.symm (z227 (e (d (z t))) (d (derivWithin z (Icc 0 1) t)))=w :=
    Subtype.ext h1
   simpa using congrArg d h2
  refine⟨bk,?_⟩
  have bQ:HDW (fun s=>d (z s))
   (d (derivWithin z (Icc 0 1) t)) (Icc 0 1) t :=
   (d:fA→L[ℝ]E).hasFDerivAt.comp_hasDerivWithinAt t bo
  rwa[← (ai _ bk).2 (d (derivWithin z (Icc 0 1) t)),br] at bQ
 let αE:E→L[ℝ]E:=(d:fA→L[ℝ]E).comp
  (α.toLinearMap.toContinuousLinearMap.comp (d.symm:E→L[ℝ]fA))
 let r₁:=min (min r₀ fε) (rE/((‖αE‖+1)*(‖(d:fA→L[ℝ]E)‖+1)))
 have aJ:0<r₁ := lt_min (lt_min a3 hε₁) (div_pos bg (by positivity))
 have ab:r₁≤fε:=(min_le_left _ _).trans (min_le_right _ _)
 have ad:r₁≤r₀:=(min_le_left _ _).trans (min_le_left _ _)
 have al:fE 0=1:=by
  change op 0 1=1;rw[← zero_smul ℝ (0:fA),aj,zero_mul,(ar 0).2.1]
 have bR:fE '' ball 0 r₁∈nhds (1:G) :=
  (aZ _ aJ ab).mem_nhds ⟨0,mBS aJ,al⟩
 have a6:Tendsto (fun p:G × G=>p.1*p.2) (nhds (1,1)) (nhds 1):=by
  simpa using ((continuous_mul:Continuous fun p:G × G=>p.1*p.2).continuousAt (x:=(1,1))).tendsto
 rcases mem_nhds_prod_iff.mp (a6 bR) with⟨V₁,a7,V₂,a8,aP⟩
 have hαc:Continuous α:=α.toLinearMap.continuous_of_finiteDimensional
 have bs:CAt fE 0:=a0.continuousAt (bMN 0 hε₁)
 have hα0c:CAt (fE∘α) 0 :=
  (show CAt fE (α 0) by simpa using bs).comp hαc.continuousAt
 have ax:V₁∩V₂∈nhds (fE 0):=al.symm ▸ inter_mem a7 a8
 have axα : V₁∩V₂∈nhds ((fE∘α) 0):=by simpa[comp_def] using ax
 have hbα : ball (0:fA) fε∈nhds (α 0):=by simpa using bMN (0:fA) hε₁
 obtain⟨δ,hδ,hδb⟩:=Metric.eventually_nhds_iff.mp <|
  (bs.eventually ax).and ((hα0c.eventually axα).and (hαc.continuousAt.eventually hbα))
 let ε_α:=min δ fε;refine⟨ε_α,lt_min hδ hε₁,min_le_right _ _,fun v hv w hw=>?_⟩
 have ag:∀{u:fA},u∈ball 0 ε_α →
  fE u∈V₁∩V₂∧fE (α u)∈V₁∩V₂∧α u∈ball 0 fε:=fun hu =>
  hδb (show dist _ 0<δ from lTL (mem_ball.mp hu) (min_le_left _ _))
 have bt:∀ t∈Icc (0:ℝ) 1,t•w∈ball 0 ε_α:=fun t ht=>by
  rw[mBZ,nSm,rNN ht.1];exact lLL (mul_le_of_le_one_left (nNN w) ht.2) (mem_ball_zero_iff.mp hw)
 have aV:∀ t∈Icc (0:ℝ) 1,fE v*fE (t•w)∈fE '' ball 0 r₁:=fun t ht =>
  aP (mk_mem_prod (ag hv).1.1 (ag (bt t ht)).1.2)
 have bu:∀ t∈Icc (0:ℝ) 1,fE v*fE (t•w)∈fE '' ball 0 r₀:=fun t ht =>
  image_mono (bSB ad) (aV t ht)
 have bv:∀ t∈Icc (0:ℝ) 1,fE (α v)*fE (t•α w)∈fE '' ball 0 r₀:=fun t ht=>by
  rw[← map_smul];exact image_mono (bSB ad) (aP (mk_mem_prod (ag hv).2.1.1 (ag (bt t ht)).2.1.2))
 refine⟨image_mono (bSB ab) (aP (mk_mem_prod (ag hv).1.1 (ag hw).1.2)),?_⟩
 have hαE:∀ u:fA,αE (d u)=d (α u):=fun u=>by simp[αE]
 have hα_ad:∀ z x:E,e (αE z) (αE x)=αE (e z x):=fun z x=>by
  apply d.symm.injective;apply Subtype.ext
  have h1:αE z=d (α (d.symm z)):=by simp[αE]
  have h2:αE x=d (α (d.symm x)):=by simp[αE]
  have h3:(d.symm (αE (e z x))).1 =
   (α ⟨D.fLB (d.symm z).1 (d.symm x).1,
    aX _ (d.symm z).2 _ (d.symm x).2⟩).1:=by
   have hk:d.symm (e z x)=⟨D.fLB (d.symm z).1 (d.symm x).1,
    aX _ (d.symm z).2 _ (d.symm x).2⟩ := Subtype.ext (by
    have:=a9 (d.symm z) (d.symm x)
    rwa[d.apply_symm_apply,d.apply_symm_apply] at this)
   have bT:d.symm (αE (e z x))=α (d.symm (e z x)):=by simp[αE]
   rw[bT,hk]
  rw[h1,h2,a9,h3,hα]
 have hα_inv:∀ z∈cb (0:E) rE,αE z∈cb 0 rE →
  ∀ u:E,αE (i z u) = i (αE z) (αE u):=fun z hz hαz u=>by
  have h1:=z21a αE (e z) (e (αE z)) (hα_ad z) (i z u);rw[ap z hz] at h1
  have h2:=congrArg (i (αE z)) h1;rwa[(ai _ hαz).2] at h2
 let ae:ℝ → E:=fun t=>αE (d (fG (fE v*fE (t•w))));let ay:ℝ → E:=fun t=>d (fG (fE (α v)*fE (t•α w)))
 have bU:ae 0=ay 0:=by
  have bV:v∈ball 0 fε:=bSB (min_le_right _ _) hv;dsimp[ae,ay]
  rw[zero_smul,zero_smul,al,mul_one,mul_one,aa v bV,aa (α v) (ag hv).2.2,hαE]
 have aW:∀ t∈Icc (0:ℝ) 1,ae t∈cb 0 rE:=fun t ht=>by
  rcases aV t ht with⟨u,hu,aM⟩
  have aN:fG (fE v*fE (t•w))=u:=by
   rw[← aM,aa u (bSB ab hu)]
  rw[mCZ];dsimp only[ae];rw[aN]
  have bW:‖u‖<rE/((‖αE‖+1)*(‖(d:fA→L[ℝ]E)‖+1)) :=
   lTL (mem_ball_zero_iff.mp hu) (min_le_right _ _)
  calc
   ‖αE (d u)‖≤‖αE‖*(‖(d:fA→L[ℝ]E)‖*‖u‖) :=
    (le_opNorm αE _).trans (mLL (le_opNorm (d:fA→L[ℝ]E) u) (nNN _))
   _ ≤ (‖αE‖+1)*(‖(d:fA→L[ℝ]E)‖+1)*‖u‖:=by
    nlinarith [nNN u,nNN αE,nNN (d:fA→L[ℝ]E)]
   _ ≤ rE:=((lt_div_iff₀' (by positivity)).mp bW).le
 have aO:=z212 (aD (d (α w))) (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zLO⟩)
  aW (fun t ht=>(af bv t ht).1)
  (fun t ht=>by
   rw[show i (ae t) (d (α w)) =
    αE (i (d (fG (fE v*fE (t•w)))) (d w)) by
    dsimp only[ae];rw[hα_inv _ (af bu t ht).1 (aW t ht),hαE,hαE]]
   exact αE.hasFDerivAt.comp_hasDerivWithinAt t (af bu t ht).2)
  (fun t ht=>(af bv t ht).2) bU ⟨zLO,le_rfl⟩
 have h1:ae 1=d (α (fG (fE v*fE w))):=by dsimp[ae];rw[one_smul,hαE]
 have h2:ay 1=d (fG (fE (α v)*fE (α w))):=by dsimp[ay];rw[one_smul]
 have bX:fE (α v)*fE (α w)∈fE '' ball 0 fε :=
  image_mono (bSB ab) (aP (mk_mem_prod (ag hv).2.1.1 (ag hw).2.1.2))
 have bY:=d.injective (h1.symm.trans (aO.trans h2));exact((congrArg fE bY).trans (az _ bX).2).symm
private lemma z2e [ITG G][T2Space G][FD J] (D:SLG G J) (fA:SMd ℝ J) {E:Type}[NACG E][NSR E][FD E]
 (e:fA≃L[ℝ]E) (op:fA→ℝ → G) (j:∀ v:fA,D.fOP v.1 (op v))
 (aw:∀ t,op 0 t=1)
 (ai:∀(c:ℝ) (v:fA) (t:ℝ),op (c•v) t=op v (c*t))
 {δ₁:ℝ}(hδ₁:0<δ₁)
 (aj:ContDiffOn ℝ cT (fun v:fA=>D.fT (op v 1)) (ball 0 δ₁))
 (ab:ContinuousOn (fun v:fA=>op v 1) (ball 0 δ₁))
 (fDC:G→(fA≃ₗ[ℝ]fA))
 (ap:∀ φ v t,φ * op v t*φ⁻¹=op (fDC φ v) t)
 (ac:E→L[ℝ](E→L[ℝ]E))
 (ak:∀(v w:fA) (s:ℝ),e (fDC (op v s) w)=nexp (s•ac (e v)) (e w)) :
 ∀ᶠ v:fA in nhds 0,∀ w:fA,fderiv ℝ (fun z:fA=>D.fT (op z 1)) v w =
  D.fL (D.fT (op v 1)) (e.symm (z227 (ac (e v)) (e w))).1:=by
 let fE:fA→G:=fun v=>op v 1;let aa:fA→J:=fun v=>D.fT (fE v)
 have ae:∀{φ : G},φ∈D.U₁→φ⁻¹∈D.U₁→∀{ξ : ℝ → G}{z:fA},
  CAt ξ 0→ξ 0=1→HDA (D.fT∘ξ) z.1 0 →
  HDA (fun s=>D.fT (φ * ξ s*φ⁻¹)) (fDC φ z).1 0:=by
  intro φ hφ hφi ξ z hξc hξ0 hξd;have aX:(0:J)∈ball 0 D.R:=mBS D.fRp;have hφR:=D.fMT (D.fS1 hφ)
  have hφiR:=D.fMT (D.fS1 hφi);let L:J→L[ℝ]J:=(z226 D (D.fT φ,D.fT φ⁻¹)).comp (D.fL (D.fT φ))
  have aE:∀{η : ℝ → G}{u:J},CAt η 0→η 0=1 →
   HDA (D.fT∘η) u 0 →
   HDA (fun s=>D.fT (φ * η s*φ⁻¹)) (L u) 0:=fun {η u} hηc hη0 hηd=>by
   have hl:HasFDerivAt (fun y=>D.fS (D.fT φ) y) (D.fL (D.fT φ)) 0:=by
    have h:=z2f D hφR aX;rwa[← h.fderiv] at h
   have aY:HasFDerivAt (fun x=>D.fS x (D.fT φ⁻¹))
    (z226 D (D.fT φ,D.fT φ⁻¹)) (D.fS (D.fT φ) 0):=by
    simpa[D.fSZ _ hφR] using z213 D hφR hφiR
   have hL:HasFDerivAt (fun y=>D.fS (D.fS (D.fT φ) y) (D.fT φ⁻¹)) L
    ((D.fT∘η) 0):=by
    have aZ:HasFDerivAt (fun y=>D.fS (D.fS (D.fT φ) y) (D.fT φ⁻¹)) L 0 :=
     aY.comp (0:J) hl
    simpa only[Function.comp_apply,hη0,D.fT1] using aZ
   have h1:HDA (fun s=>D.fS (D.fS (D.fT φ) (D.fT (η s))) (D.fT φ⁻¹))
    (L u) 0:=hL.comp_hasDerivAt (0:ℝ) hηd
   refine h1.congr_of_eventuallyEq ?_
   have o:=D.fO1.mem_nhds D.fM1
   filter_upwards[hηc (hη0.symm▸o),(continuousAt_const.mul hηc)
    (by simpa[hη0] using D.fO1.mem_nhds hφ)] with s a b
   exact((D.fTM _ b _ hφi).2.trans (congrArg (D.fS · _) (D.fTM _ hφ _ a).2))
  have h1:=aE hξc hξ0 hξd;have h2:=aE (j z).1.continuousAt (j z).2.1 (j z).2.2.2
  have h3:HDA (fun s=>D.fT (φ * op z s*φ⁻¹)) (fDC φ z).1 0:=by
   have:=(j (fDC φ z)).2.2.2
   exact this.congr_of_eventuallyEq (eFA fun s => congrArg D.fT (ap φ z s))
  rwa[h2.unique h3] at h1
 have o:=D.fO1.mem_nhds D.fM1;have al:Continuous (fun p:G × G=>p.1*p.2):=continuous_mul
 rcases mem_nhds_prod_iff.mp (al.continuousAt (x:=(1,1)) (by simpa using o))
  with⟨V₁,ay,V₂,az,am⟩
 have a0:CAt fE 0:=ab.continuousAt (bMN 0 hδ₁);have aq:fE 0=1:=aw 1
 obtain⟨ρ,hρ,hρb⟩:=Metric.eventually_nhds_iff.mp <|
  inter_mem (a0 (aq.symm ▸ inter_mem o (inter_mem ay az))) (bMN 0 hδ₁)
 have hρ':∀{u:fA},‖u‖<ρ → fE u∈D.U₁∩(V₁∩V₂)∧u∈ball 0 δ₁ :=
  fun hu=>hρb (by simpa using hu)
 filter_upwards[bMN (0:fA) (hPs hρ)] with v hv w
 have hvρ : ‖v‖<ρ / 2:=mem_ball_zero_iff.mp hv;have hvδ : v∈ball 0 δ₁:=(hρ' (hvρ.trans (hLS hρ))).2
 have aG:HDA (fun h:ℝ=>aa (v+h•w)) (fderiv ℝ aa v w) 0:=by
  have h1:HDA (fun h:ℝ=>v+h•w) w 0:=by
   simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have hf:HasFDerivAt aa (fderiv ℝ aa v) (v+(0:ℝ)•w):=by
   simpa using ((aj.contDiffAt (isOpen_ball.mem_nhds hvδ)).differentiableAt z222).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f:=fun h:ℝ=>v+h•w) (0:ℝ) hf h1
 let δh:=ρ / (2*(‖w‖+1));have hδh:0<δh:=div_pos hρ (by positivity)
 let g:ℝ → ℝ → J:=fun h t=>D.fT (op v (-t)*op (v+h•w) t)
 have k:∀{h:ℝ},|h| < δh→∀ t∈Icc (-1:ℝ) 1,
  op v t∈D.U₁∩(V₁∩V₂)∧op (v+h•w) t∈D.U₁∩(V₁∩V₂):=fun {h} hh t q=>by
  have h1:‖t•v‖<ρ:=by
   rw[nSm,rNA]
   exact lLL (mul_le_of_le_one_left (nNN v) (abs_le.mpr q))
    (hvρ.trans (hLS hρ))
  have h2:‖t•(v+h•w)‖<ρ:=by
   rw[nSm,rNA]
   have a1:‖h•w‖<ρ / 2:=by
    rw[nSm,rNA]
    calc
     |h| * ‖w‖≤δh*‖w‖:=mLR hh.le (nNN w)
     _ < ρ / 2:=by
      dsimp[δh];rw[div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [nNN w]
   exact lLL (mul_le_of_le_one_left (nNN _) (abs_le.mpr q))
    (lLL (nAL _ _) (by linarith))
  have a1:=(hρ' h1).1;have a2:=(hρ' h2).1;simp only[fE,ai,mul_one] at a1 a2;exact⟨a1,a2⟩
 let F:ℝ → ℝ → J:=fun h t=>D.fL (g h t)
  (e.symm (nexp ((-t)•ac (e (v+h•w))) (e w))).1
 have aH:∀{h:ℝ},|h| < δh→∀ t∈Icc (0:ℝ) 1,
  HDA (g h) (h•F h t) t:=fun {h} hh t q=>by
  have aI:t∈Icc (-1:ℝ) 1:=⟨by linarith [q.1],q.2⟩
  have au : -t∈Icc (-1:ℝ) 1:=⟨by linarith [q.2],by linarith [q.1]⟩
  let u:=v+h•w
  have ah:op v (-t)*op u t∈D.U₁ :=
   am (mk_mem_prod (k hh (-t) au).1.2.1 (k hh t aI).2.2.2)
  let ξ : ℝ → G:=fun s=>op v (-s)*op u s
  have hξd:HDA (D.fT∘ξ) (h•w).1 0:=by
   have a2:HDA (fun s=>D.fT (op v (-s))) (-v.1) 0:=by
    have a3:HDA (D.fT∘op v) v.1 (-(0:ℝ)):=by simpa using (j v).2.2.2
    simpa[comp_def] using a3.scomp (0:ℝ) (hasDerivAt_neg (0:ℝ))
   have aJ:HasFDerivAt (uncurry D.fS) (fst ℝ J J+snd ℝ J J)
    (D.fT (op v (-0)),D.fT (op u 0)):=by
    simpa[(j v).2.1,(j u).2.1,D.fT1] using (z2c D).hasFDerivAt
   have a4:HDA (fun s=>D.fT (op u s)) u.1 0:=(j u).2.2.2
   have aK:HDA (fun s=>D.fS (D.fT (op v (-s))) (D.fT (op u s)))
    (h•w).1 0:=by
    have aA : -v.1+u.1=(h•w).1:=by simp[u]
    simpa[comp_def,aA] using aJ.comp_hasDerivAt (0:ℝ) (a2.prodMk a4)
   refine aK.congr_of_eventuallyEq ?_
   filter_upwards[((j v).1.comp continuous_neg).continuousAt
    (by simpa[(j v).2.1] using o),
    (j u).1.continuousAt (by simpa[(j u).2.1] using o)] with s a b
   exact(D.fTM _ a _ b).2
  have hξc:Continuous ξ:=((j v).1.comp continuous_neg).mul (j u).1
  have a5:=ae (k hh (-t) au).2.1
   (by rw[← z225 D (j u),neg_neg];exact(k hh t aI).2.1)
   hξc.continuousAt (by simp[ξ,(j v).2.1,(j u).2.1]) hξd
  have hl:HasFDerivAt (fun y=>D.fS (g h t) y) (D.fL (g h t)) 0:=by
   have hm:=z2f D (D.fMT (D.fS1 ah)) (mBS D.fRp);rwa[← hm.fderiv] at hm
  have a6:HDA (fun r=>D.fS (g h t) (D.fT (op u (-t)*ξ r*(op u (-t))⁻¹)))
   (D.fL (g h t) (fDC (op u (-t)) (h•w)).1) (t - t):=by
   rw[sub_self]
   have a7:D.fT (op u (-t)*ξ 0*(op u (-t))⁻¹)=0:=by
    simp[ξ,(j v).2.1,(j u).2.1,D.fT1]
   exact(a7.symm▸hl).comp_hasDerivAt (0:ℝ) a5
  have af:=HasDerivAt.scomp (h:=fun s:ℝ=>s - t) t a6 ((hasDerivAt_id' t).sub_const t)
  rw[one_smul] at af
  have a8:(fun s=>D.fS (g h t) (D.fT (op u (-t)*ξ (s - t)*(op u (-t))⁻¹)))
   =ᶠ[nhds t] g h:=by
   have hc:Continuous (fun s=>op u (-t)*ξ (s - t)*(op u (-t))⁻¹) :=
    (continuous_const.mul (hξc.comp (continuous_id.sub cCt))).mul cCt
   filter_upwards[hc.continuousAt (by simpa[ξ,(j v).2.1,(j u).2.1] using o)] with s hs
   have aB:(op v (-t)*op u t)*(op u (-t)*ξ (s - t)*(op u (-t))⁻¹) =
    op v (-s)*op u s:=by
    have a9:(op u (-t))⁻¹=op u t:=by rw[z225 D (j u),inv_inv]
    have ba:op u t*op u (-t)=1:=by rw[← (j u).2.2.1,add_neg_cancel,(j u).2.1]
    have bb:op u (s - t)*op u t=op u s:=by rw[← (j u).2.2.1,sub_add_cancel]
    have aA:op v (-t)*op v (-(s - t))=op v (-s):=by
     rw[← (j v).2.2.1];congr 1;ring
    calc
     (op v (-t)*op u t)*(op u (-t)*(op v (-(s - t))*op u (s - t))*(op u (-t))⁻¹)
      = op v (-t)*(op u t*op u (-t))*op v (-(s - t))*(op u (s - t)*op u t):=by
       rw[a9];simp only[mul_assoc]
     _ = op v (-s)*op u s:=by rw[ba,mul_one,aA,bb]
   simpa[g,aB] using (D.fTM _ ah _ hs).2.symm
  have aM:D.fL (g h t) (fDC (op u (-t)) (h•w)).1=h•F h t:=by
   rw[map_smul,Submodule.coe_smul,map_smul];congr 2;have:=congrArg e.symm (ak u w (-t))
   rw[e.symm_apply_apply] at this;exact congrArg Subtype.val this
  exact aM▸af.congr_of_eventuallyEq a8.symm
 have bc:∀{h:ℝ},|h| < δh→g h 1=h•∫ t in (0:ℝ)..1,F h t:=fun {h} hh=>by
  have bd:ContinuousOn (F h) (Icc 0 1):=by
   have be:ContinuousOn (g h) (Icc 0 1):=fun t q =>
    (aH hh t q).continuousAt.continuousWithinAt
   have bf:ContinuousOn (fun t=>D.fL (g h t)) (Icc 0 1) :=
    (z21c D).continuousOn.comp be fun t q =>
     D.fMT (D.fS1 (am (mk_mem_prod
      (k hh (-t) ⟨by linarith [q.2],by linarith [q.1]⟩).1.2.1
      (k hh t ⟨by linarith [q.1],q.2⟩).2.2.2)))
   have aN:Continuous (fun t:ℝ =>
    (e.symm (nexp ((-t)•ac (e (v+h•w))) (e w))).1) :=
    continuous_subtype_val.comp (e.symm.continuous.comp
     ((apply ℝ E (e w)).continuous.comp (z224.continuous.comp (continuous_neg.smul cCt))))
   exact bf.clm_apply aN.continuousOn
  have hi:IIn (fun t=>h•F h t) vol 0 1 :=
   (continuousOn_const.smul bd).intervalIntegrable_of_Icc zLO
  have av : ∫ t in (0:ℝ)..1,h•F h t=g h 1 - g h 0 :=
   iFT
    (fun t q=>aH hh t (by rwa[uIcc_of_le zLO] at q)) hi
  have bg:g h 0=0:=by
   dsimp only[g];rw[neg_zero,(j v).2.1,(j (v+h•w)).2.1,one_mul,D.fT1]
  rw[iIS,bg,sub_zero] at av;exact av.symm
 have ar:Tendsto (fun h:ℝ=>∫ t in (0:ℝ)..1,F h t) (nhds 0)
  (nhds (e.symm (z227 (ac (e v)) (e w))).1):=by
  have bh : ∫ t in (0:ℝ)..1,F 0 t=(e.symm (z227 (ac (e v)) (e w))).1:=by
   have aO:∀ t,g 0 t=0:=fun t=>by
    dsimp[g];rw[zero_smul,add_zero,← (j v).2.2.1,neg_add_cancel,(j v).2.1,D.fT1]
   have hi:IIn (fun t:ℝ=>nexp ((-t)•ac (e v)) (e w))
    vol 0 1 :=
    ((apply ℝ E (e w)).continuous.comp (z224.continuous.comp
     (continuous_neg.smul cCt))).intervalIntegrable 0 1
   let an:E→L[ℝ]J:=fA.subtypeL.comp (e.symm:E→L[ℝ]fA);change _ = an (z227 (ac (e v)) (e w))
   rw[z218,← an.intervalIntegral_comp_comm hi];exact iIC fun t _ => by simp[F,an,aO,z21d]
  rw[← bh,tNh];intro ε hε
  have aP:ContinuousOn (fun p:ℝ × ℝ=>F p.1 p.2)
   (cb 0 (δh/2)×ˢIcc 0 1):=by
   have bi:ContinuousOn (fun p:ℝ × ℝ=>g p.1 p.2)
    (cb 0 (δh/2)×ˢIcc 0 1):=by
    intro ⟨h,t⟩ ⟨hh,q⟩;have ag : |h| < δh := lLL (by simpa using hh) (hLS hδh)
    have ah:op v (-t)*op (v+h•w) t∈D.U:=D.fS1
     (am (mk_mem_prod (k ag (-t) ⟨by linarith [q.2],by linarith [q.1]⟩).1.2.1
      (k ag t ⟨by linarith [q.1],q.2⟩).2.2.2))
    have bj:CAt (fun p:ℝ × ℝ=>op v (-p.2)*op (v+p.1•w) p.2) (h,t):=by
     have h2:CAt (fun p:ℝ × ℝ=>fE (p.2•(v+p.1•w))) (h,t):=by
      have bk:t•(v+h•w)∈ball 0 δ₁:=by
       have bl:‖t•(v+h•w)‖<ρ:=by
        rw[nSm,rNN q.1]
        have a1:‖h•w‖<ρ / 2:=by
         rw[nSm,rNA]
         calc
          |h| * ‖w‖≤δh*‖w‖:=mLR ag.le (nNN w)
          _ < ρ / 2:=by
           dsimp[δh];rw[div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) two_pos]
           nlinarith [nNN w]
        exact lLL (mul_le_of_le_one_left (nNN _) q.2)
         (lLL (nAL _ _) (by linarith))
       exact(hρ' bl).2
      exact ContinuousAt.comp (g:=fE) (ab.continuousAt (isOpen_ball.mem_nhds bk))
       (continuous_snd.smul (continuous_const.add (continuous_fst.smul cCt))).continuousAt
     exact((j v).1.comp (continuous_neg.comp cSn)).continuousAt.mul
      (by simpa only[fE,ai,mul_one] using h2)
    have aQ:CAt D.fT (op v (-t)*op (v+h•w) t):=by
     intro O hO
     rcases mem_comap.mp (by
      simpa only[nhds_subtype_eq_comap,mem_map] using
       D.fDT.continuous.continuousAt (x:=⟨_,ah⟩) hO) with⟨W,hW,aR⟩
     exact mem_map.mpr (by
      filter_upwards[D.fOU.mem_nhds ah,hW] with a ha bm using aR (a:=⟨a,ha⟩) bm)
    exact(ContinuousAt.comp (f:=fun p:ℝ × ℝ=>op v (-p.2)*op (v+p.1•w) p.2)
     aQ bj).continuousWithinAt
   have bn:ContinuousOn (fun p:ℝ × ℝ=>D.fL (g p.1 p.2))
    (cb 0 (δh/2)×ˢIcc 0 1) :=
    (z21c D).continuousOn.comp bi fun ⟨h,t⟩ ⟨hh,q⟩=>by
     have ag : |h| < δh := lLL (by simpa using hh) (hLS hδh)
     exact D.fMT (D.fS1
      (am (mk_mem_prod (k ag (-t) ⟨by linarith [q.2],by linarith [q.1]⟩).1.2.1
       (k ag t ⟨by linarith [q.1],q.2⟩).2.2.2)))
   have bo:Continuous (fun p:ℝ × ℝ =>
    (e.symm (nexp ((-p.2)•ac (e (v+p.1•w))) (e w))).1) :=
    continuous_subtype_val.comp (e.symm.continuous.comp
     ((apply ℝ E (e w)).continuous.comp (z224.continuous.comp ((continuous_neg.comp cSn).smul
       (ac.continuous.comp (e.continuous.comp
        (continuous_const.add (continuous_fst.smul cCt))))))))
   exact bn.clm_apply bo.continuousOn
  have bp:=((kCB (0:ℝ) (δh/2)).prod kIc).uniformContinuousOn_of_continuous aP
  obtain⟨η,hη,hηb⟩:=Metric.uniformContinuousOn_iff.mp bp (ε / 2) (hPs hε)
  filter_upwards[bMN (0:ℝ) (lt_min (hPs hδh) hη)] with h hh
  have aS:h∈cb 0 (δh/2) :=
   bSC (bSB (min_le_left _ _) hh)
  have bq : |h| < η:=by simpa using lTL (mem_ball_zero_iff.mp hh) (min_le_right _ _)
  have hi:∀ r∈cb (0:ℝ) (δh/2),
   IIn (F r) vol 0 1:=fun r hr =>
   (aP.comp (continuousOn_const.prodMk continuousOn_id)
    fun t q=>⟨hr,q⟩).intervalIntegrable_of_Icc zLO
  rw[dEN,← iIB (hi h aS) (hi 0 (mCS (hPs hδh).le))]
  have br:‖∫ t in (0:ℝ)..1,F h t - F 0 t‖≤ε / 2:=by
   have := iNB
    (f:=fun t=>F h t - F 0 t) (a:=(0:ℝ)) (b:=1) (C:=ε / 2)
    fun t q=>by
     have aT:t∈Icc (0:ℝ) 1:=by rw[uIoc_of_le zLO] at q;exact⟨q.1.le,q.2⟩
     rw[← dEN]
     exact(hηb (h,t) ⟨aS,aT⟩ (0,t) ⟨mCS (hPs hδh).le,aT⟩
      (by simpa using bq)).le
   simpa using this
  exact lLL br (hLS hε)
 have aU:HDA (fun h=>g h 1) (e.symm (z227 (ac (e v)) (e w))).1 0:=by
  refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
  refine(ar.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards[nhdsWithin_le_nhds (bMN (0:ℝ) hδh),self_mem_nhdsWithin] with h hh hne
  have ao:g 0 1=0:=by dsimp[g];rw[zero_smul,add_zero,← (j v).2.2.1,neg_add_cancel,(j v).2.1,D.fT1]
  simp[ao,bc (by simpa using mem_ball_zero_iff.mp hh),inv_smul_smul₀ hne]
 have aV:fE v∈D.U₁:=(k (h:=0) (by simpa using hδh) 1 ⟨by norm_num,by norm_num⟩).1.1
 have hl:HasFDerivAt (fun y=>D.fS (aa v) y) (D.fL (aa v)) 0:=by
  have hm:=z2f D (D.fMT (D.fS1 aV)) (mBS D.fRp);rwa[← hm.fderiv] at hm
 have ao:g 0 1=0:=by
  dsimp[g];rw[zero_smul,add_zero,← (j v).2.2.1,neg_add_cancel,(j v).2.1,D.fT1]
 have af:=((show HasFDerivAt (fun y=>D.fS (aa v) y) _ (g 0 1) by
  rwa[ao]).comp_hasDerivAt (0:ℝ) aU).congr_of_eventuallyEq<|by
  filter_upwards[bMN (0:ℝ) hδh] with h hh
  have ag : |h| < δh:=by simpa using mem_ball_zero_iff.mp hh
  have ah:op v (-1)*op (v+h•w) 1∈D.U₁ :=
   am (mk_mem_prod (k ag (-1) ⟨by norm_num,by norm_num⟩).1.2.1
    (k ag 1 ⟨by norm_num,by norm_num⟩).2.2.2)
  have aB:fE v*(op v (-1)*op (v+h•w) 1)=fE (v+h•w):=by
   simp only[fE,← mul_assoc,← (j v).2.2.1,add_neg_cancel,(j v).2.1,one_mul]
  simpa[comp_def,aa,g,aB] using (D.fTM _ aV _ ah).2
 exact aG.unique af
private lemma fCLD [ITG G][T2Space G][FD J] (bx:SOH) (D:SLG G J):Nonempty (CLD D):=by
 have _ : CompleteSpace J:=FiniteDimensional.complete ℝ J
 obtain⟨δ₀,C,flow,hδ₀,hC1,hf0,hfode,hfsm,hfs,huniq⟩:=z22 bx D
 obtain⟨δ₁,hδ₁,hδ₁₀,hode_eq,hop_uniq⟩ := z20 D hδ₀ hC1 hf0 hfode huniq
 have aN:∀(c:ℝ){v:J}{γ : ℝ → G},D.fOP v γ →
  D.fOP (c•v) (fun t=>γ (c*t)):=fun c {v γ} h =>
  ⟨h.1.comp (continuous_const.mul cId),by simp[h.2.1],
   fun s t=>by simp[mul_add,h.2.2.1],by
    simpa[comp_def] using (show HDA (D.fT∘γ) v (c*0) by
     simpa using h.2.2.2).scomp (0:ℝ)
     (by simpa using (hasDerivAt_id (0:ℝ)).const_mul c)⟩
 let fA:SMd ℝ J :=
  { carrier:={v | ∃ γ,D.fOP v γ}
    zero_mem':=⟨fun _ => 1,cCt,rfl,fun _ _ => (mul_one 1).symm,by
     simpa[comp_def,D.fT1] using hasDerivAt_const (0:ℝ) (0:J)⟩
    add_mem':=fun {_ _} ⟨_,aU⟩ ⟨_,aV⟩=>by
     rcases z214 D aU aV with⟨a,b,c,d⟩;rcases z28 D hδ₀ hC1 hf0 hfode hfsm a b c d with⟨γ,_,_,hγ,_⟩
     exact⟨γ,hγ⟩
    smul_mem':=fun c {_} ⟨γ,hγ⟩=>⟨_,aN c hγ⟩ }
 have ay:∀ v∈fA,∀ w∈fA,D.fLB v w∈fA:=fun _ ⟨_,aU⟩ _ ⟨_,aV⟩=>by
  rcases z26 D hδ₁ hδ₁₀ hfsm hfs hode_eq aU aV with⟨a,b,c,d⟩
  rcases z28 D hδ₀ hC1 hf0 hfode hfsm a b c d with⟨γ,_,_,hγ,_⟩;exact⟨γ,hγ⟩
 let op:fA→ℝ → G:=fun v=>v.2.choose;have aa:∀ v:fA,D.fOP v.1 (op v):=fun v=>v.2.choose_spec
 have au:∀ t,op 0 t=1:=congrFun<|hop_uniq 0 (op 0) (fun _ => 1) (aa 0)
  ⟨cCt,rfl,fun _ _ => (mul_one 1).symm,by
   simpa[comp_def,D.fT1] using hasDerivAt_const (0:ℝ) (0:J)⟩
 have af:∀(c:ℝ) (v:fA) (t:ℝ),op (c•v) t=op v (c*t):=fun c v =>
  congrFun (hop_uniq (c•v.1) (op (c•v)) _ (aa (c•v)) (aN c (aa v)))
 have aF:∀(H:SGp G),IsClosed (H:Set G) →
  ∀(h:ℕ → ℝ) (g:ℕ → G) (v:J),(∀ k,0<h k)→(∀ k,g k∈H) →
   Tendsto h atTop (nhds 0)→Tendsto g atTop (nhds 1) →
   Tendsto (fun k=>(h k)⁻¹•D.fT (g k)) atTop (nhds v) →
   ∃ hv:v∈fA,∀ t:ℝ,op ⟨v,hv⟩ t∈H:=by
  intro H hHc h g v hh hgH hhl aJ hvl
  rcases z28 D hδ₀ hC1 hf0 hfode hfsm hh hhl aJ hvl with⟨γ,τ,hτ,hγ,hlim⟩;refine⟨⟨γ,hγ⟩,fun t=>?_⟩
  rw[hop_uniq v (op ⟨v,⟨γ,hγ⟩⟩) γ (aa _) hγ]
  have aA:∀ s∈Icc (0:ℝ) τ,γ s∈H:=fun s hs =>
   hHc.mem_of_tendsto (hlim s hs) (eFA fun k=>H.pow_mem (hgH k) _)
  have aG:∀ s:ℝ,0≤s→γ s∈H:=fun s hs=>by
   let m:ℕ:=⌊s/τ⌋₊ + 1;have aL:(0:ℝ)<m:=by positivity
   have bk:s/m∈Icc (0:ℝ) τ:=⟨dNN hs aL.le,(div_le_iff₀' aL).mpr<|by
    have:=(div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (s/τ))
    dsimp[m];push_cast;linarith⟩
   have bz:∀ k:ℕ,γ (k*(s/m))∈H:=fun k=>by
    induction k with
    | zero=>simp[hγ.2.1]
    | succ k ih=>push_cast;rw[add_one_mul,hγ.2.2.1];exact H.mul_mem ih (aA _ bk)
   simpa[mul_div_cancel₀ s aL.ne'] using bz m
  rcases le_total 0 t with ht | ht
  · exact aG t ht
  · have:=H.inv_mem (aG (-t) (by linarith))
    rwa[z225 D hγ,inv_inv] at this
 let fE:fA→G:=fun v=>op v 1;let ad:fA→J:=fun v=>D.fT (fE v)
 have aj:∀ v:fA,‖v‖≤δ₁→fE v∈D.U₁∧ad v=flow v.1 1:=fun v hv =>
  hode_eq v.1 (mem_closedBall_zero_iff.mpr hv) (op v) (aa v) 1 ⟨by norm_num,by norm_num⟩
 have ak:ContDiffOn ℝ cT ad (ball 0 δ₁) :=
  (hfs.comp fA.subtypeL.contDiff.contDiffOn fun v hv =>
   mem_ball_zero_iff.mpr (lTL (mem_ball_zero_iff.mp hv) (by linarith))).congr
   fun v hv=>(aj v (mem_ball_zero_iff.mp hv).le).2
 have aO:HSF ad fA.subtypeL 0:=by
  have hs:=(ak.contDiffAt (bMN 0 hδ₁)).hasStrictFDerivAt z222
  have he:fderiv ℝ ad 0=fA.subtypeL:=by
   apply cEx;intro v
   have bl:HDA (fun t:ℝ=>ad (t•v)) (fderiv ℝ ad 0 v) 0:=by
    have bU:HDA (fun t:ℝ=>t•v) v 0:=by
     have:=(hasDerivAt_id' (0:ℝ)).smul_const v;rwa[one_smul] at this
    have bV:HasFDerivAt ad (fderiv ℝ ad 0) ((0:ℝ)•v):=by
     rw[zero_smul];exact hs.hasFDerivAt
    exact bV.comp_hasDerivAt (0:ℝ) bU
   have bm:HDA (fun t:ℝ=>ad (t•v)) v.1 0:=by
    have bW:(fun t:ℝ=>ad (t•v))=D.fT∘op v:=by
     ext t;simp[ad,fE,af]
    rw[bW];exact(aa v).2.2.2
   exact bl.unique bm
  exact he▸hs
 have ah:ContinuousOn fE (ball 0 δ₁):=fun v hv=>by
  refine ContinuousAt.continuousWithinAt<|z24 D
   (D.fS1 (aj v (mem_ball_zero_iff.mp hv).le).1)
   (eOM (isOpen_ball.mem_nhds hv) fun u hu => D.fS1 (aj u (mem_ball_zero_iff.mp hu).le).1)
   (ak.continuousOn.continuousAt (isOpen_ball.mem_nhds hv))
 obtain⟨Ksub,bB⟩ := Submodule.exists_isCompl fA
 let ab:J→L[ℝ]fA:=(Submodule.projectionOnto fA Ksub bB).toContinuousLinearMap
 have av:∀ v:fA,ab v.1=v := Submodule.projectionOnto_apply_left bB
 let E:=Fin (Module.finrank ℝ fA)→ℝ
 let i:fA≃L[ℝ]E:=(Module.finBasis ℝ fA).equivFun.toContinuousLinearEquiv
 let ai:E→E:=fun z => i (ab (ad (i.symm z)))
 have bc:HSF ai (ContinuousLinearEquiv.refl ℝ E:E→L[ℝ]E) 0:=by
  have h1:=(show HSF ad fA.subtypeL (i.symm 0) by
   simpa using aO).comp (0:E) (i.symm:E→L[ℝ]fA).hasStrictFDerivAt
  have h2:=((i:fA→L[ℝ]E).comp ab).hasStrictFDerivAt.comp (0:E) h1
  have he:((i:fA→L[ℝ]E).comp ab).comp
   (fA.subtypeL.comp (i.symm:E→L[ℝ]fA)) =
   (ContinuousLinearEquiv.refl ℝ E:E→L[ℝ]E):=by
   apply cEx;intro z;simp[av]
  exact he▸h2
 let ph:=bc.toOpenPartialHomeomorph ai
 have bC:(i:fA→E) ⁻¹' ph.source∈nhds (0:fA) :=
  i.continuous.continuousAt (by
   have hm:=ph.open_source.mem_nhds bc.mem_toOpenPartialHomeomorph_source
   simpa using hm)
 obtain⟨ε₀,hε₀,hε₀b⟩:=Metric.eventually_nhds_iff.mp (inter_mem bC (bMN 0 hδ₁))
 have aI:InjOn fE (ball 0 ε₀):=fun v hv w hw bY =>
  i.injective<|ph.injOn (hε₀b (mem_ball.mp hv)).1
   (hε₀b (mem_ball.mp hw)).1 (by change ai (i v)=ai (i w);simp[ai,ad,bY])
 have aX:ad 0=0:=by simp[ad,fE,au,D.fT1]
 have al:∀ ε,0<ε → ε≤ε₀→fE '' ball 0 ε∈nhds (1:G):=by
  intro ε hε hεle;let Φ : E × J→E × J:=fun p=>(i (ab (D.fS (ad (-i.symm p.1)) p.2)),p.2)
  let LΦ : E × J→L[ℝ]E × J :=
   (-(fst ℝ E J)+(i:fA→L[ℝ]E).comp (ab.comp (snd ℝ E J))).prod (snd ℝ E J)
  let eΦ : (E × J)≃L[ℝ](E × J):=ContinuousLinearEquiv.equivOfInverse LΦ LΦ
   (fun ⟨a,b⟩=>Prod.ext (by simp[LΦ];abel) rfl)
   (fun ⟨a,b⟩=>Prod.ext (by simp[LΦ];abel) rfl)
  have hΦfd:HSF Φ (eΦ : E × J→L[ℝ]E × J) (0,0):=by
   have hn:HSF (fun p:E × J=>-i.symm p.1)
    (-((i.symm:E→L[ℝ]fA).comp (fst ℝ E J))) (0,0) :=
    (((i.symm:E→L[ℝ]fA).comp (fst ℝ E J)).hasStrictFDerivAt).neg
   have bZ:HSF (fun p:E × J=>ad (-i.symm p.1))
    (fA.subtypeL.comp (-((i.symm:E→L[ℝ]fA).comp (fst ℝ E J)))) (0,0) :=
    (show HSF ad fA.subtypeL (-i.symm ((0:E),(0:J)).1) by
     simpa using aO).comp ((0:E),(0:J)) hn
   have b0:HSF (fun p:E × J=>D.fS (ad (-i.symm p.1)) p.2) _ (0,0) :=
    (show HSF (uncurry D.fS) _ (ad (-i.symm 0),(0:J)) by
     simpa[aX] using z2c D).comp ((0:E),(0:J))
     (bZ.prodMk (snd ℝ E J).hasStrictFDerivAt)
   have h1:=(((i:fA→L[ℝ]E).comp ab).hasStrictFDerivAt.comp
    ((0:E),(0:J)) b0).prodMk (snd ℝ E J).hasStrictFDerivAt
   have he:(((i:fA→L[ℝ]E).comp ab).comp
    ((fst ℝ J J+snd ℝ J J).comp ((fA.subtypeL.comp (-((i.symm:E→L[ℝ]fA).comp (fst ℝ E J)))).prod
      (snd ℝ E J)))).prod (snd ℝ E J)=(eΦ : E × J→L[ℝ]E × J):=by
    apply cEx;rintro⟨a,b⟩;exact Prod.ext (by simp[eΦ,LΦ,av]) rfl
   exact he▸h1
  let ψh:=hΦfd.toOpenPartialHomeomorph Φ
  have hψ0:ψh (0,0)=(0,0):=by
   simp[ψh,Φ,aX,D.fSZ 0 (mBS D.fRp)]
  have hψt:ψh.target∈nhds ((0:E),(0:J)) :=
   ψh.open_target.mem_nhds (hψ0▸ψh.map_source hΦfd.mem_toOpenPartialHomeomorph_source)
  have hψc:CAt ψh.symm (0,0) :=
   ψh.continuousAt_symm (mem_of_mem_nhds hψt)
  by_contra hnot
  have b1:∀ k:ℕ,∃ g∈D.U₁,‖D.fT g‖<((k:ℝ)+1)⁻¹ ∧
   g∉fE '' ball 0 ε:=fun k=>by
   have b2:{g:G | ‖D.fT g‖<((k:ℝ)+1)⁻¹}∈nhds (1:G) :=
    mem_of_superset ((z21 D (l:=nhds (1:G)) tendsto_id).eventually
     (bMN (0:J) (inv_pos.mpr (by positivity)))) fun g hg =>
     mem_ball_zero_iff.mp hg
   have hV:{g∈D.U₁ | ‖D.fT g‖<((k:ℝ)+1)⁻¹}∈nhds (1:G) :=
    inter_mem (D.fO1.mem_nhds D.fM1) b2
   rcases not_subset.mp (fun hs=>hnot (mem_of_superset hV hs)) with⟨g,⟨a4,aY⟩,b4⟩;exact⟨g,a4,aY,b4⟩
  choose g a4 aY bn using b1
  have aZ:Tendsto (fun k=>D.fT (g k)) atTop (nhds 0) :=
   squeeze_zero_norm (fun k=>(aY k).le)
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have b5:Tendsto g atTop (nhds 1):=z24 D D.fMU
   (eFA fun k=>D.fS1 (a4 k)) (by simpa[D.fT1] using aZ)
  let v:ℕ → fA:=fun k => i.symm (ψh.symm (0,D.fT (g k))).1
  have bD:Tendsto v atTop (nhds 0):=by
   have b6:ψh.symm (0,0)=(0,0):=by
    simpa[hψ0] using ψh.left_inv hΦfd.mem_toOpenPartialHomeomorph_source
   have h1:=hψc.tendsto.comp ((tendsto_const_nhds (x:=(0:E))).prodMk_nhds aZ);rw[b6] at h1
   simpa[v,comp_def] using
    ((i.symm.continuous.comp cFs).continuousAt (x:=((0:E),(0:J)))).tendsto.comp h1
  let q:ℕ → G:=fun k=>fE (-v k)*g k
  have bd:Tendsto (fun k=>fE (-v k)) atTop (nhds 1):=by
   have b7:Tendsto (fun k=>-v k) atTop (nhds 0):=by simpa using bD.neg
   have b8:Tendsto fE (nhds 0) (nhds 1):=by
    simpa[fE,au] using (ah.continuousAt (bMN 0 hδ₁)).tendsto
   exact b8.comp b7
  have bo:Tendsto q atTop (nhds 1):=by simpa[q] using bd.mul b5
  have bE:Tendsto (fun k=>D.fT (q k)) atTop (nhds 0):=z21 D bo
  have b9:∀ᶠ k in atTop,D.fT (q k)≠0∧ab (D.fT (q k))=0:=by
   filter_upwards[bD (bMN 0 hε),bo (D.fOU.mem_nhds D.fMU),bd (D.fO1.mem_nhds D.fM1),
    (tendsto_const_nhds.prodMk_nhds aZ) hψt] with k hvk hqU hnvU htk
   refine⟨fun h0=>?_,?_⟩
   · have bT:q k=1:=D.fIT hqU D.fMU (h0.trans D.fT1.symm)
     have bF:(fE (v k))⁻¹*g k=1:=by
      have:fE (-v k)=(fE (v k))⁻¹:=by
       change op (-v k) 1=(op (v k) 1)⁻¹
       rw[← neg_one_smul ℝ (v k),af,neg_one_mul,z225 D (aa (v k))]
      rwa[← this]
     exact bn k ⟨v k,hvk,eq_of_inv_mul_eq_one bF⟩
   · have bG:=ψh.right_inv htk
     have h2:(ψh.symm (0,D.fT (g k))).2=D.fT (g k):=congrArg Prod.snd bG
     have h1:i (ab (D.fS (ad (-v k)) (D.fT (g k))))=0:=by
      simpa[ψh,Φ,v,h2] using congrArg Prod.fst bG
     rw[(D.fTM _ hnvU _ (a4 k)).2];exact i.injective (by simpa using h1)
  obtain⟨N,hN⟩:=Filter.eventually_atTop.mp b9;let s:ℕ → J:=fun k=>‖D.fT (q (k+N))‖⁻¹•D.fT (q (k+N))
  have cc:∀ k,s k∈sphere (0:J) 1:=fun k=>by
   have cd:=(hN _ (Nat.le_add_left N k)).1;simp[s,nSm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr cd)]
  obtain⟨u,huS,φ,hφm,hφl⟩:=(isCompact_sphere (0:J) 1).tendsto_subseq cc
  have ce:ab u=0:=tendsto_nhds_unique
   (ab.continuous.continuousAt.tendsto.comp hφl)
   (tendsto_const_nhds.congr fun k=>by
    simp[s,(hN _ (Nat.le_add_left N (φ k))).2])
  let h':ℕ → ℝ:=fun k=>‖D.fT (q (φ k+N))‖
  have cg:∀ k,0<h' k:=fun k=>norm_pos_iff.mpr (hN _ (Nat.le_add_left N (φ k))).1
  have bH:Tendsto h' atTop (nhds 0):=by
   simpa[h',comp_def] using (bE.norm.comp (tendsto_add_atTop_nat N)).comp hφm.tendsto_atTop
  have bI:Tendsto (fun k=>q (φ k+N)) atTop (nhds 1) :=
   (bo.comp (tendsto_add_atTop_nat N)).comp hφm.tendsto_atTop
  rcases z28 D hδ₀ hC1 hf0 hfode hfsm cg bH bI hφl with⟨γ,_,_,hγ,_⟩
  have ch:u=0:=by simpa[ce] using congrArg Subtype.val (av ⟨u,⟨γ,hγ⟩⟩).symm
  exact absurd (by simpa[ch] using mem_sphere_zero_iff_norm.mp huS:(0:ℝ)=1) zero_ne_one
 have aB:∀{γ : ℝ → G}{o:ℝ}{u:fA},Continuous γ → γ 0=1 →
  (∀ a b,γ (a+b)=γ a*γ b)→0<o→u∈ball 0 (ε₀/2)→γ o=fE u →
  (∀ n:ℕ,γ (o/2^n)∈fE '' ball 0 (ε₀/2)) →
  ∀ r:ℝ,γ r=op (o⁻¹•u) r:=by
  intro γ o u hcγ hγ0 hγm aD hu aS aY;let w:fA:=o⁻¹•u
  have hd:∀ n:ℕ,γ (o/2^n)=op w (o/2^n):=fun n=>by
   induction n with
   | zero=>simpa[w,fE,af,inv_mul_cancel₀ aD.ne'] using aS
   | succ n ih =>
    rcases aY (n+1) with⟨z,hz,bJ⟩
    have ci:fE ((2:ℝ)•z)=fE ((2^n:ℝ)⁻¹•u):=by
     have h1:γ (o/2^n)=γ (o/2^(n+1))*γ (o/2^(n+1)):=by
      rw[← hγm];congr 1;rw[pow_succ];ring
     have h2:fE ((2:ℝ)•z)=fE z*fE z:=by
      simp[fE,af,← (aa z).2.2.1];ring_nf
     have h3:op w (o/2^n)=fE ((2^n:ℝ)⁻¹•u):=by
      simp[w,fE,af];congr 1;field_simp
     rw[h2,bJ,← h1,ih,h3]
    have cj:(2:ℝ)•z∈ball 0 ε₀:=by
     rw[mBZ,nSm,rNN two_pos.le];linarith [mem_ball_zero_iff.mp hz]
    have ck:(2^n:ℝ)⁻¹•u∈ball 0 ε₀:=by
     rw[mBZ,nSm,rNN (by positivity)]
     exact lLL (mul_le_of_le_one_left (nNN u)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
      ((mem_ball_zero_iff.mp hu).trans (hLS hε₀))
    have cl:z=(2^(n+1):ℝ)⁻¹•u:=by
     rw[show z=(2:ℝ)⁻¹•((2:ℝ)•z) by simp,aI cj ck ci,smul_smul,pow_succ]
     congr 1;ring
    rw[← bJ,cl];simp[w,fE,af];congr 1;field_simp
  have be:∀(k n:ℕ),γ (k*(o/2^n))=op w (k*(o/2^n)):=fun k n=>by
   induction k with
   | zero=>simp[hγ0,(aa w).2.1]
   | succ k ih=>push_cast;rw[add_one_mul,hγm,(aa w).2.2.1,ih,hd n]
  have bK:∀(m:ℤ) (n:ℕ),γ (m*(o/2^n))=op w (m*(o/2^n)):=fun m n=>by
   cases m with
   | ofNat k=>simpa using be k n
   | negSucc k =>
    have bL:∀{f:ℝ → G},f 0=1→(∀ a b,f (a+b)=f a*f b) →
     ∀ r,f (-r)=(f r)⁻¹:=fun h0 hm r =>
     eq_inv_of_mul_eq_one_left (by rw[← hm,neg_add_cancel,h0])
    have:((Int.negSucc k:ℤ):ℝ)*(o/2^n) =
     -(((k+1:ℕ):ℝ)*(o/2^n)):=by push_cast;ring
    rw[this,bL hγ0 hγm,bL (aa w).2.1 (aa w).2.2.1,be (k+1) n]
  intro r;let sq:ℕ → ℝ:=fun n=>(⌊r/(o/2^n)⌋ : ℤ)*(o/2^n)
  have bf:Tendsto sq atTop (nhds r):=by
   have bq:Tendsto (fun n:ℕ=>o/2^n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
   refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub bq)
    tendsto_const_nhds
    (eFA fun n=>by
     have cm:0<o/2^n:=by positivity
     have h1:=(div_lt_iff₀ cm).mp (Int.lt_floor_add_one (r/(o/2^n)))
     rw[add_mul,one_mul] at h1;dsimp[sq];linarith)
    (eFA fun n=>(le_div_iff₀ (by positivity)).mp (Int.floor_le _))
  exact tendsto_nhds_unique (hcγ.continuousAt.tendsto.comp bf)
   (((aa w).1.continuousAt.tendsto.comp bf).congr fun n=>(bK _ n).symm)
 have aq:∀(φ : G) (v:fA),∃! w:fA,∀ t,φ * op v t*φ⁻¹=op w t:=by
  intro φ v;let γ : ℝ → G:=fun t=>φ * op v t*φ⁻¹
  have hcγ : Continuous γ:=(continuous_const.mul (aa v).1).mul cCt
  have hγ0:γ 0=1:=by simp[γ,(aa v).2.1]
  have hγm:∀ a b,γ (a+b)=γ a*γ b:=fun a b=>by simp[γ,(aa v).2.2.1,mul_assoc]
  obtain⟨η,hη,hηb⟩:=Metric.mem_nhds_iff.mp
   (hcγ.continuousAt (hγ0.symm▸al (ε₀/2) (hPs hε₀) (half_le_self hε₀.le)))
  have bg:∀ n:ℕ,γ (η / 2/2^n)∈fE '' ball 0 (ε₀/2):=fun n=>hηb<|by
   rw[mem_ball,Real.dist_eq,sub_zero,aPs (by positivity)]
   exact lLL (div_le_self (hPs hη).le (one_le_pow₀ (by norm_num)))
    (hLS hη)
  rcases bg 0 with⟨u,hu,aS⟩;have bh:=aB hcγ hγ0 hγm (hPs hη) hu (by simpa using aS.symm) bg
  refine⟨(η / 2)⁻¹•u,bh,fun w' cn => Subtype.ext ?_⟩
  exact((aa w').2.2.2.congr_of_eventuallyEq (eFA fun t =>
   congrArg D.fT ((bh t).symm.trans (cn t)))).unique (aa _).2.2.2
 let j:G→fA→fA:=fun φ v=>(aq φ v).choose
 have ae:∀ φ v t,φ * op v t*φ⁻¹=op (j φ v) t :=
  fun φ v=>(aq φ v).choose_spec.1
 have ao:∀ φ v w,(∀ t,φ * op v t*φ⁻¹=op w t)→j φ v=w :=
  fun φ v w h=>((aq φ v).choose_spec.2 w h).symm
 have ar:∀ v,j 1 v=v:=fun v=>ao 1 v v fun t=>by simp
 have am:∀ φ ψ v,j (φ * ψ) v=j φ (j ψ v):=fun φ ψ v =>
  ao (φ * ψ) v _ fun t=>by simp[mul_assoc,← ae]
 have a6:∀ φ (c:ℝ) v,j φ (c•v)=c•j φ v:=fun φ c v =>
  ao φ (c•v) _ fun t=>by simp[af,ae]
 have a0:∀ φ v w,j φ (v+w)=j φ v+j φ w:=fun φ v w=>by
  rcases z214 D (aa (j φ v)) (aa (j φ w)) with⟨a,b,c,d⟩
  rcases z28 D hδ₀ hC1 hf0 hfode hfsm a b c d with⟨γ,τ,hτ,hγ,hlim⟩
  have hγeq:γ = op (j φ v+j φ w):=hop_uniq _ _ _ hγ (aa _)
  rcases z214 D (aa v) (aa w) with⟨a',b',c',d'⟩
  rcases z28 D hδ₀ hC1 hf0 hfode hfsm a' b' c' d' with⟨γ',τ',hτ',hγ',hlim'⟩
  have hγ'eq:γ'=op (v+w):=hop_uniq _ _ _ hγ' (aa _)
  have aA:∀ t∈Icc (0:ℝ) (min τ τ'),
   φ * op (v+w) t*φ⁻¹=op (j φ v+j φ w) t:=fun t ht=>by
   have l1:=hlim t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
   have l2:Tendsto (fun k:ℕ=>φ * (op v (((k:ℝ)+1)⁻¹) *
    op w (((k:ℝ)+1)⁻¹)) ^ ⌊t/((k:ℝ)+1)⁻¹⌋₊ * φ⁻¹) atTop
    (nhds (φ * γ' t*φ⁻¹)) :=
    ((hlim' t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩).const_mul φ).mul_const φ⁻¹
   have br:∀ k:ℕ,φ * (op v (((k:ℝ)+1)⁻¹)*op w (((k:ℝ)+1)⁻¹)) ^
    ⌊t/((k:ℝ)+1)⁻¹⌋₊ * φ⁻¹=(op (j φ v) (((k:ℝ)+1)⁻¹) *
    op (j φ w) (((k:ℝ)+1)⁻¹)) ^ ⌊t/((k:ℝ)+1)⁻¹⌋₊:=fun k=>by
    have hm:∀ n:ℕ,∀ x:G,φ * x^n*φ⁻¹=(φ * x*φ⁻¹)^n:=fun n x=>by
     induction n with
     | zero=>simp
     | succ n ih=>rw[pow_succ,pow_succ,← ih];group
    rw[hm,← ae,← ae];group
   rw[← hγ'eq,← hγeq];exact tendsto_nhds_unique (l2.congr br) l1
  refine ao φ (v+w) _ fun t=>?_
  have h0 := lt_min hτ hτ'
  have aG:∀ s≥0,op (j φ (v+w)) s=op (j φ v+j φ w) s:=fun s hs=>by
   let m:ℕ:=⌊s/min τ τ'⌋₊ + 1;have aL:(0:ℝ)<m:=by positivity
   have bk:s/m∈Icc (0:ℝ) (min τ τ'):=⟨dNN hs aL.le,
    (div_le_iff₀' aL).mpr (by
     have:=(div_lt_iff₀ h0).mp (Nat.lt_floor_add_one (s/min τ τ'))
     dsimp[m];push_cast;linarith)⟩
   have hp:∀ k:ℕ,op (j φ (v+w)) (k*(s/m)) =
    op (j φ v+j φ w) (k*(s/m)):=fun k=>by
    induction k with
    | zero=>simp[(aa _).2.1]
    | succ k ih =>
     push_cast;rw[add_one_mul,(aa _).2.2.1,(aa _).2.2.1,ih,← ae,aA _ bk]
   simpa[mul_div_cancel₀ s aL.ne'] using hp m
  rw[ae];rcases le_total 0 t with ht | ht
  · exact aG t ht
  · have h1:=z225 D (aa (j φ (v+w))) (-t)
    have h2:=z225 D (aa (j φ v+j φ w)) (-t);rw[neg_neg] at h1 h2;rw[h1,h2,aG (-t) (by linarith)]
 let fDC:G→(fA≃ₗ[ℝ]fA):=fun φ =>
  { toFun:=j φ,map_add':=a0 φ,map_smul':=a6 φ
    invFun:=j φ⁻¹
    left_inv:=fun v=>by rw[← am,inv_mul_cancel,ar]
    right_inv:=fun v=>by rw[← am,mul_inv_cancel,ar] }
 have aQ:∀(φ : G) (v w:fA),
  (fDC φ ⟨D.fLB v.1 w.1,ay v.1 v.2 w.1 w.2⟩).1 =
   D.fLB (fDC φ v).1 (fDC φ w).1:=by
  intro φ v w;let bv:fA:=⟨D.fLB v.1 w.1,ay v.1 v.2 w.1 w.2⟩
  let bw:fA:=⟨D.fLB (fDC φ v).1 (fDC φ w).1,
   ay _ (fDC φ v).2 _ (fDC φ w).2⟩
  suffices fDC φ bv=bw from congrArg Subtype.val this
  rcases z26 D hδ₁ hδ₁₀ hfsm hfs hode_eq (aa (fDC φ v)) (aa (fDC φ w))
   with⟨a,b,c,d⟩
  rcases z28 D hδ₀ hC1 hf0 hfode hfsm a b c d with⟨γ,τ,hτ,hγ,hlim⟩
  have hγeq:γ = op bw:=hop_uniq _ _ _ hγ (aa _)
  rcases z26 D hδ₁ hδ₁₀ hfsm hfs hode_eq (aa v) (aa w) with⟨a',b',c',d'⟩
  rcases z28 D hδ₀ hC1 hf0 hfode hfsm a' b' c' d' with⟨γ',τ',hτ',hγ',hlim'⟩
  have hγ'eq:γ'=op bv:=hop_uniq _ _ _ hγ' (aa _)
  have aA:∀ t∈Icc (0:ℝ) (min τ τ'),op (fDC φ bv) t=op bw t:=fun t ht=>by
   rw[← ae,← hγ'eq,← hγeq];have l1:=hlim t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
   have l2:=((hlim' t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩).const_mul φ).mul_const φ⁻¹
   refine tendsto_nhds_unique (l2.congr fun k=>?_) l1
   let ek:=Real.sqrt (((k:ℝ)+1)⁻¹)
   have hm:∀(n:ℕ) (x:G),φ * x^n*φ⁻¹=(φ * x*φ⁻¹)^n:=fun n x=>by
    induction n with
    | zero=>simp
    | succ n ih=>rw[pow_succ,pow_succ,← ih];group
   change φ * (op v ek*op w ek*op v (-ek)*op w (-ek))^_ * φ⁻¹ =
    (op (j φ v) ek*op (j φ w) ek * op (j φ v) (-ek)*op (j φ w) (-ek))^_
   rw[hm];congr 1;simp only[← ae];group
  have h0 := lt_min hτ hτ'
  have bl:HDW (D.fT∘op (fDC φ bv)) (fDC φ bv).1 (Icc 0 (min τ τ')) 0 :=
   (aa _).2.2.2.hasDerivWithinAt
  have bm:HDW (D.fT∘op bw) bw.1 (Icc 0 (min τ τ')) 0 :=
   (aa _).2.2.2.hasDerivWithinAt
  exact Subtype.ext ((bm.congr (fun t ht=>congrArg D.fT (aA t ht))
   (congrArg D.fT (aA 0 ⟨le_rfl,h0.le⟩)))|>fun h2=>(uniqueDiffOn_Icc h0 0 ⟨le_rfl,h0.le⟩).eq_deriv
     _ bl h2)
 let ac:G→fA:=fun g => i.symm (ph.symm (i (ab (D.fT g))))
 have ag:∀ v∈ball (0:fA) ε₀,ac (fE v)=v:=fun v hv=>by
  have bs:ph.symm (ai (i v)) = i v:=ph.left_inv (hε₀b (mem_ball.mp hv)).1;dsimp[ac,ai,ad] at bs ⊢
  rw[i.symm_apply_apply] at bs;rw[bs,i.symm_apply_apply]
 have an:∀ g∈fE '' ball 0 ε₀,CAt ac g:=by
  rintro _ ⟨v,hv,rfl⟩
  have cu:CAt ph.symm (i (ab (ad v))) :=
   ph.continuousAt_symm (by
    have hm:ph (i v)∈ph.target:=ph.map_source (hε₀b (mem_ball.mp hv)).1
    change ai (i v)∈ph.target at hm
    dsimp only[ai] at hm;rwa[i.symm_apply_apply] at hm)
  have cv:fE v∈D.U:=D.fS1
   (aj v (mem_ball_zero_iff.mp (hε₀b (mem_ball.mp hv)).2).le).1
  have bt:CAt (fun g => i (ab (D.fT g))) (fE v) :=
   (i.continuous.comp ab.continuous).continuousAt.comp (z211 D cv)
  have cw:CAt (fun g=>ph.symm (i (ab (D.fT g)))) (fE v) :=
   ContinuousAt.comp (g:=ph.symm) cu bt
  exact ContinuousAt.comp (g := i.symm) i.symm.continuous.continuousAt cw
 have aT:∀ v:fA,Continuous (fun φ : G=>fDC φ v):=by
  have cx:∀ v:fA,CAt (fun φ : G=>fDC φ v) 1:=fun v=>by
   have cy:=al (ε₀/2) (hPs hε₀) (half_le_self hε₀.le)
   have cz:Continuous (fun p:G × ℝ=>p.1*op v p.2*p.1⁻¹) :=
    (continuous_fst.mul ((aa v).1.comp cSn)).mul (continuous_inv.comp cFs)
   rcases mem_nhds_prod_iff.mp (cz.continuousAt (x:=(1,0))
    (by simpa[(aa v).2.1] using cy)) with⟨V₁,a1,V₂,bu,bv⟩
   obtain⟨s,hs,cA⟩:=Metric.mem_nhds_iff.mp bu;let o:=s/2;have aD:0<o:=hPs hs
   have bO:∀ n:ℕ,o/2^n∈V₂:=fun n=>cA<|by
    rw[mem_ball,Real.dist_eq,sub_zero,aPs (by positivity)]
    exact lLL (div_le_self aD.le (one_le_pow₀ (by norm_num))) (hLS hs)
   have bj:o∈V₂:=by simpa using bO 0
   have a2:∀ᶠ φ in nhds (1:G),fDC φ v=o⁻¹•ac (φ * op v o*φ⁻¹):=by
    filter_upwards[a1] with φ hφ
    rcases bv (mk_mem_prod hφ bj) with⟨u,hu,aS⟩;have bP:fE u=φ * op v o*φ⁻¹:=aS
    have cB:ac (φ * op v o*φ⁻¹)=u:=by
     rw[← bP,ag u (bSB (half_le_self hε₀.le) hu)]
    rw[cB]
    exact ao φ v (o⁻¹•u)<|aB
     ((continuous_const.mul (aa v).1).mul cCt)
     (by simp[(aa v).2.1]) (fun a b=>by simp[(aa v).2.2.1,mul_assoc])
     aD hu aS.symm fun n=>bv (mk_mem_prod hφ (bO n))
   have cC:op v o∈fE '' ball 0 ε₀ := image_mono (bSB (half_le_self hε₀.le))
    (by simpa using bv (mk_mem_prod (mem_of_mem_nhds a1) bj))
   have cD:CAt (fun φ : G=>φ * op v o*φ⁻¹) 1 :=
    ((continuous_id.mul cCt).mul continuous_inv).continuousAt
   have cE:CAt (fun φ : G=>ac (φ * op v o*φ⁻¹)) 1 :=
    ContinuousAt.comp (g:=ac) (f:=fun φ : G=>φ * op v o*φ⁻¹)
     (by simpa using an _ cC) cD
   exact(cE.const_smul o⁻¹).congr_of_eventuallyEq a2
  intro v;refine continuous_iff_continuousAt.mpr fun φ=>?_
  have bw:CAt (fun ψ : G=>φ⁻¹*ψ) φ :=
   (continuous_const.mul cId).continuousAt
  have bt:CAt (fun ψ : G=>fDC (φ⁻¹*ψ) v) φ :=
   ContinuousAt.comp (g:=fun a:G=>fDC a v) (f:=fun ψ : G=>φ⁻¹*ψ)
    (by simpa using cx v) bw
  have:CAt (fun ψ : G=>fDC φ (fDC (φ⁻¹*ψ) v)) φ :=
   (fDC φ).toLinearMap.continuous_of_finiteDimensional.continuousAt.comp bt
  exact this.congr (eFA fun ψ=>by
   change j φ (j (φ⁻¹*ψ) v)=j ψ v
   rw[← am,mul_inv_cancel_left])
 let aM:E→L[ℝ](E→L[ℝ]E) := LinearMap.toContinuousLinearMap
  { toFun:=fun x => LinearMap.toContinuousLinearMap
     { toFun:=fun y => i ⟨D.fLB (i.symm x).1 (i.symm y).1,
        ay _ (i.symm x).2 _ (i.symm y).2⟩
       map_add':=fun cL cM=>by
        rw[← map_add];congr 1;apply Subtype.ext;simp[D.fBAR]
       map_smul':=fun c y=>by
        simp only[RingHom.id_apply,← map_smul];congr 1;apply Subtype.ext
        simp[D.fBSR] }
    map_add':=fun cN cO=>by
     ext1 y;change i _ = i _ + i _;rw[← map_add];congr 1;apply Subtype.ext;simp[D.fBAL]
    map_smul':=fun c x=>by
     ext1 y;change i _ = c • i _
     rw[← map_smul];congr 1;apply Subtype.ext;simp[D.fBSL] }
 have bQ:∀ v w:fA,(i.symm (aM (i v) (i w))).1=D.fLB v.1 w.1 :=
  fun v w=>by simp[aM]
 have a3:∀(v w:fA) (s:ℝ),
  i (fDC (op v s) w)=nexp (s•aM (i v)) (i w):=by
  intro v w
  have bq:HDA (fun s:ℝ=>fDC (op v s) w)
   ⟨D.fLB v.1 w.1,ay v.1 v.2 w.1 w.2⟩ 0:=by
   rcases z25 D hδ₁ hδ₁₀ hfsm hfs hode_eq (aa v) (aa w) with⟨_,hκt,hκs⟩
   have h1:=ab.hasFDerivAt.comp_hasDerivAt 0 hκs
   have cF:ab (D.fLB v.1 w.1)=⟨D.fLB v.1 w.1,ay v.1 v.2 w.1 w.2⟩ :=
    av ⟨D.fLB v.1 w.1,ay v.1 v.2 w.1 w.2⟩
   rw[cF] at h1;refine h1.congr_of_eventuallyEq ?_;filter_upwards[hκt] with s hs
   have cG:HDA (fun t=>D.fT (op v s*op w t*(op v s)⁻¹))
    (fDC (op v s) w).1 0 :=
    (aa (fDC (op v s) w)).2.2.2.congr_of_eventuallyEq
     (eFA fun t=>congrArg D.fT (ae (op v s) w t))
   have cH:HDA (fun t=>D.fT (op v s*op w t*(op v s)⁻¹))
    (z226 D (D.fT (op v s),D.fT (op v (-s))) (D.fL (D.fT (op v s)) w.1)) 0:=by
    simpa only[z225 D (aa v) s] using hs
   have a2:=cH.unique cG;simp[a2,av]
  have bR:∀ s:ℝ,fDC (op v s) v=v:=fun s =>
   ao (op v s) v v fun t=>by
    rw[← z225 D (aa v) s,← (aa v).2.2.1,← (aa v).2.2.1];congr 1;ring
  intro s
  have cI:i (fDC (op v 0) w) = i w:=by
   rw[(aa v).2.1];exact congrArg i (ar w)
  rw[← cI];refine z2b (aM (i v)) (fun r => i (fDC (op v r) w)) (fun s=>?_) s
  have cJ:HDA (fun r:ℝ=>fDC (op v s) (fDC (op v r) w))
   (fDC (op v s) ⟨D.fLB v.1 w.1,ay v.1 v.2 w.1 w.2⟩) (s - s):=by
   rw[sub_self]
   exact((fDC (op v s)).toLinearMap.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) bq
  have hc:=HasDerivAt.scomp (h:=fun u:ℝ=>u - s) s cJ ((hasDerivAt_id' s).sub_const s)
  rw[one_smul] at hc
  have cK:HDA (fun u:ℝ=>fDC (op v u) w)
   (fDC (op v s) ⟨D.fLB v.1 w.1,ay v.1 v.2 w.1 w.2⟩) s :=
   hc.congr_of_eventuallyEq (eFA fun u=>by
    change j (op v u) w=j (op v s) (j (op v (u - s)) w)
    rw[← am,← (aa v).2.2.1,add_sub_cancel])
  have hi:=(i:fA→L[ℝ]E).hasFDerivAt.comp_hasDerivAt s cK
  have bS:i (fDC (op v s) ⟨D.fLB v.1 w.1,ay v.1 v.2 w.1 w.2⟩) =
   aM (i v) (i (fDC (op v s) w)):=by
   apply i.symm.injective;apply Subtype.ext
   rw[i.symm_apply_apply,bQ,aQ,bR s]
  exact bS▸hi
 have a7:=z2e D fA i op aa au af hδ₁ ak ah fDC ae aM a3
 obtain⟨ε_m,hε_m,hε_mb⟩:=Metric.eventually_nhds_iff.mp a7;let fε:=min (min ε₀ ε_m) δ₁
 have hε₁:0<fε := lt_min (lt_min hε₀ hε_m) hδ₁;let O₀:Set G := interior (fE '' ball 0 ε₀)
 have a8:O₀∈nhds (1:G) :=
  isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (al ε₀ hε₀ le_rfl))
 obtain⟨ε_o,hε_o,hε_ob⟩:=Metric.eventually_nhds_iff.mp
  ((ah.continuousAt (bMN 0 hδ₁)) (by simpa[fE,au] using a8))
 let ε₂:=min ε_o fε;have hε₂:0<ε₂ := lt_min hε_o hε₁;have hε₂₁:ε₂≤fε:=min_le_right _ _
 have aw:∀ ε,0<ε → ε≤ε₂→IsOpen (fE '' ball 0 ε):=by
  intro ε _ hεle
  have a2:fE '' ball 0 ε = O₀∩ac ⁻¹' ball 0 ε:=by
   ext g;constructor
   · rintro⟨v,hv,rfl⟩
     exact⟨hε_ob (lTL (mem_ball.mp hv) (hεle.trans (min_le_left _ _))),
      by simpa[ag v (bSB (hεle.trans (hε₂₁.trans
       ((min_le_left _ _).trans (min_le_left _ _)))) hv)] using hv⟩
   · rintro⟨a9,aJ⟩
     rcases interior_subset a9 with⟨w,hw,rfl⟩;change ac (fE w)∈ball 0 ε at aJ
     rw[ag w hw] at aJ;exact⟨w,aJ,rfl⟩
  rw[a2];rw[isOpen_iff_mem_nhds];rintro g ⟨a9,aJ⟩
  exact inter_mem (isOpen_interior.mem_nhds a9)
   ((an g (interior_subset a9)) (isOpen_ball.mem_nhds aJ))
 have h2ε₀:ε₂≤ε₀:=hε₂₁.trans ((min_le_left _ _).trans (min_le_left _ _))
 have h2δ₁:ε₂≤δ₁:=hε₂₁.trans (min_le_right _ _)
 have h2εm:ε₂≤ε_m:=hε₂₁.trans ((min_le_left _ _).trans (min_le_right _ _));let W:=fE '' ball 0 ε₂
 have aR:W⊆D.U₁:=by
  rintro _ ⟨v,hv,rfl⟩;exact(aj v ((mem_ball_zero_iff.mp hv).trans_le h2δ₁).le).1
 have ax:∀ v∈ball (0:fA) ε₂,ac (fE v)=v :=
  fun v hv=>ag v (bSB h2ε₀ hv)
 have aC:∀ g∈W,ac g∈ball (0:fA) ε₂∧fE (ac g)=g:=by
  rintro _ ⟨v,hv,rfl⟩;rw[ax v hv];exact⟨hv,rfl⟩
 have ba:ContinuousOn ac W:=fun g hg =>
  (an g (image_mono (bSB h2ε₀) hg)).continuousWithinAt
 exact⟨{
  fA,fBM:=ay,f1P:=op,fIO:=aa,
  fOZ:=au,fOS:=af,fE,fED:=fun _ => rfl,
  fε:=ε₂,fEp:=hε₂,W,isOpen_W:=aw ε₂ hε₂ le_rfl,
  one_mem_W:=⟨0,mBS hε₂,by simp[fE,au]⟩,
  W_sub_U₁:=aR,W_eq:=rfl,fEO:=aw,
  fEI:=aI.mono (bSB h2ε₀),
  fEC:=ah.mono (bSB h2δ₁),
  fG:=ac,fLCg:=ba,fLE:=ax,fEL:=aC,
  smooth_expJ:=ak.mono (bSB h2δ₁),
  hasStrictFDerivAt_expJ:=aO,fDC,fDC1:=ae,
  fDC0 := LinearEquiv.ext ar,
  fDCM:=fun φ ψ => LinearEquiv.ext (am φ ψ),
  fDCB:=aQ,continuous_dConj_apply:=aT,
  fAM:=z29 D fA i ay ab av op aa af hε₂ aw
   aR (ah.mono (bSB h2δ₁)) ac ax aC aM bQ aO
   (ak.mono (bSB h2δ₁))
   (fun v hv=>hε_mb ((mem_ball.mp hv).trans_le h2εm)),
  euler_closed_subgroup:=aF }⟩
end StarCalc
end N3
namespace N4
universe u
private lemma z30 {n:ℕ}{E:Type*} [NACG E][NSR E][FD E] (az:Module.finrank ℝ E<n){f:E→Eu n}{r K:ℝ}
 (hr:0<r) (hK:0≤K)
 (aR:∀ x∈cb (0:E) r,∀ y∈cb (0:E) r,‖f x - f y‖≤K*‖x - y‖) :
 interior (f '' cb (0:E) r) = ∅:=by
 by_contra hne;rcases Set.nonempty_iff_ne_empty.mpr hne with⟨aj,aB⟩
 rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp aB) with⟨δ,hδ,hδ_sub⟩
 set k:=Module.finrank ℝ E
 have a7:k+1≤n:=Nat.succ_le_of_lt az;have ax:0<n := lLL (Nat.zero_le k) az
 let e:(Fin k→ℝ)≃L[ℝ]E :=
  (Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv
 let A:ℝ:=‖(e.symm:E→L[ℝ]Fin k→ℝ)‖*r+1;have hA:0<A:=by positivity
 let L:ℝ:=K*‖(e:(Fin k→ℝ)→L[ℝ]E)‖+1;have hL:0 < L:=by positivity
 let S:Set (Fin k→ℝ):={z | ‖z‖≤A∧e z∈cb (0:E) r}
 have ao:ball aj δ⊆(f∘e) '' S:=by
  intro y hy;rcases hδ_sub hy with⟨x,hx,rfl⟩;refine⟨e.symm x,⟨?_,by simpa using hx⟩,by simp⟩
  have h1:=cLO (e.symm:E→L[ℝ]Fin k→ℝ) x;have h2:‖x‖≤r:=by simpa[mem_closedBall,dZR] using hx
  have h3:=mLL h2 (nNN (e.symm:E→L[ℝ]Fin k→ℝ))
  have bu:‖e.symm x‖≤‖(e.symm:E→L[ℝ]Fin k→ℝ)‖*r := le_trans h1 h3;dsimp only[A];linarith
 have aC:∀ aa ∈ S,∀ ab ∈ S,‖f (e aa) - f (e ab)‖ ≤ L*‖aa - ab‖:=by
  intro aa aD ab aE;have h1:=aR (e aa) aD.2 (e ab) aE.2;rw[← map_sub] at h1
  have h2:=mLL
   (cLO (e:(Fin k→ℝ)→L[ℝ]E) (aa - ab)) hK
  have h3:K*(‖(e:(Fin k→ℝ)→L[ℝ]E)‖*‖aa - ab‖) ≤ L*‖aa - ab‖:=by
   dsimp only[L];nlinarith [nNN (aa - ab)]
  exact le_trans h1 (le_trans h2 h3)
 let sn:ℝ:=Real.sqrt (n:ℝ);have a8:0<sn:=Real.sqrt_pos.mpr (Nat.cast_pos.mpr ax)
 let C₀:ℕ:=Nat.floor (6 * L*A*sn/δ)+1;have ae:0<C₀:=Nat.succ_pos _
 have ap:6 * L*A*sn/δ < (C₀:ℝ):=by
  dsimp only[C₀];push_cast;exact Nat.lt_floor_add_one _
 let M:ℕ:=C₀^k+1;have ac:0<M:=Nat.succ_pos _;have aF:(0:ℝ)<M:=Nat.cast_pos.mpr ac;let N:ℕ:=C₀*M
 have af:0<N:=Nat.mul_pos ae ac;have aV:(0:ℝ)<N:=Nat.cast_pos.mpr af;let η : ℝ:=δ / (2*sn*(M:ℝ))
 have hη : 0<η:=div_pos hδ (by positivity)
 let pt:(Fin n→Fin M)→Eu n:=fun q =>
  aj+WithLp.toLp 2 (fun j:Fin n=>((q j:ℕ):ℝ)*η)
 have aq:∀ q:Fin n→Fin M,pt q∈ball aj δ:=fun q=>by
  rw[mem_ball,dEN]
  have aW:pt q - aj=WithLp.toLp 2 (fun j:Fin n=>((q j:ℕ):ℝ)*η) :=
   add_sub_cancel_left _ _
  rw[aW,EuclideanSpace.norm_eq]
  have ay:∀ j:Fin n,‖((q j:ℕ):ℝ)*η‖^2≤((M:ℝ)*η)^2:=fun j=>by
   rw[rNN (by positivity)]
   refine pow_le_pow_left₀ (by positivity) ?_ 2
   exact mLR (Nat.cast_le.mpr (lOL (q j).2)) (lOL hη)
  have aX : ∑ j:Fin n,‖((q j:ℕ):ℝ)*η‖^2≤(n:ℝ)*((M:ℝ)*η)^2:=by
   simpa using Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => ay j)
  have aY:Real.sqrt (∑ j:Fin n,‖((q j:ℕ):ℝ)*η‖^2)≤sn*((M:ℝ)*η):=by
   refine le_trans (Real.sqrt_le_sqrt aX) ?_
   rw[Real.sqrt_mul (nCN n),Real.sqrt_sq (by positivity)]
  have bl:sn*((M:ℝ)*η)=δ / 2:=by
   dsimp only[η];have:=nOG a8;have:=nOG aF;field_simp
  linarith [hLS hδ]
 have ar:∀ d o:Fin n→Fin M,d≠o→η≤‖pt d - pt o‖:=by
  intro d o au
  have a9:∃ j:Fin n,d j≠o j:=by
   by_contra hall;push Not at hall;exact au (funext hall)
  rcases a9 with⟨j,hj⟩
  have aG:pt d - pt o =
   WithLp.toLp 2 (fun i:Fin n=>(((d i:ℕ):ℝ) - ((o i:ℕ):ℝ))*η):=by
   ext i;simp[pt,sub_mul]
  have bm:(1:ℝ)≤|((d j:ℕ):ℝ) - ((o j:ℕ):ℝ)|:=by
   rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with aZ | aH
   · have:((d j:ℕ):ℝ)+1≤((o j:ℕ):ℝ):=by exact_mod_cast Nat.succ_le_of_lt aZ
     rw[abs_of_nonpos (by linarith)];linarith
   · have:((o j:ℕ):ℝ)+1≤((d j:ℕ):ℝ):=by exact_mod_cast Nat.succ_le_of_lt aH
     rw[aNNg (by linarith)];linarith
  have ba:η≤‖(pt d - pt o).ofLp j‖:=by
   rw[aG];dsimp only;rw[rNA,abs_mul,aPs hη];nlinarith
  have bb:‖(pt d - pt o).ofLp j‖≤‖pt d - pt o‖:=by
   have bc:((pt d - pt o).ofLp j)^2≤‖pt d - pt o‖^2:=by
    rw[EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    simpa using Finset.single_le_sum (f:=fun i:Fin n=>‖(pt d - pt o).ofLp i‖^2)
     (fun _ _ => sq_nonneg _) (fMUv j)
   have a0:=sq_le_sq.mp bc;rwa[aNNg (nNN (pt d - pt o)),← rNA] at a0
  exact le_trans ba bb
 have aI:∀ q:Fin n→Fin M,∃ z ∈ S,f (e z)=pt q:=fun q=>ao (aq q);choose zq ak al using aI
 let p:ℝ → Fin N:=fun u =>
  let m:=min (N - 1) (Nat.floor ((u+A)/(2*A/(N:ℝ))))
  ⟨m,lLL (min_le_left _ _) (Nat.sub_lt af one_pos)⟩
 have ag:∀ ah ai:ℝ,|ah|≤A → |ai|≤A →
  p ah=p ai → |ah - ai|≤2*A/(N:ℝ):=by
  intro ah ai aK aL bd;have hw:0<2*A/(N:ℝ):=div_pos (by positivity) aV
  have am:∀ u:ℝ,|u|≤A →
   ((p u:ℕ):ℝ)*(2*A/(N:ℝ))≤u+A ∧
   u+A≤(((p u:ℕ):ℝ)+1)*(2*A/(N:ℝ)):=by
   intro u hu
   have aM:0≤u+A∧u+A≤2*A:=⟨by linarith [(abs_le.mp hu).1],
    by linarith [(abs_le.mp hu).2]⟩
   set fl:=Nat.floor ((u+A)/(2*A/(N:ℝ)))
   by_cases aY:fl≤N - 1
   · have aN:(p u:ℕ)=fl:=min_eq_right aY
     rw[aN]
     exact⟨(le_div_iff₀ hw).mp (Nat.floor_le (dNN aM.1 (lOL hw))),
      lOL ((div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _))⟩
   · have aH:N≤fl:=by omega
     have aN:(p u:ℕ)=N - 1:=min_eq_left (by omega)
     have be:((N - 1:ℕ):ℝ)+1=(N:ℝ):=by
      rw[Nat.cast_sub af];simp
     rw[aN,be];have bf:(N:ℝ)*(2*A/(N:ℝ))=2*A:=mul_div_cancel₀ _ (nOG aV)
     have a1:2*A≤u+A:=by
      have:=(le_div_iff₀ hw).mp (le_trans (Nat.cast_le.mpr aH)
       (Nat.floor_le (dNN aM.1 (lOL hw))))
      linarith
     have a2:u+A=2*A := le_antisymm aM.2 a1;rw[a2,bf];exact⟨by nlinarith [lOL hw],le_rfl⟩
  rcases am ah aK with⟨a3,r₁⟩;rcases am ai aL with⟨bo,bp⟩;rw[bd] at a3 r₁
  rw[abs_le];constructor <;> linarith
 let an:(Fin n→Fin M)→(Fin k→Fin N):=fun q i=>p (zq q i)
 have a4:Injective an:=by
  intro d o aO;by_contra au;have bq:=ar d o au
  have bg:‖zq d - zq o‖≤2*A/(N:ℝ) :=
   (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i=>by
    rw[Pi.sub_apply,rNA]
    have bh : |zq d i|≤A:=by
     simpa[rNA] using le_trans (norm_le_pi_norm (zq d) i) (ak d).1
    have bi : |zq o i|≤A:=by
     simpa[rNA] using le_trans (norm_le_pi_norm (zq o) i) (ak o).1
    exact ag _ _ bh bi (congrFun aO i)
  have bw:‖pt d - pt o‖ ≤ L*(2*A/(N:ℝ)):=by
   rw[← al d,← al o];exact le_trans (aC _ (ak d) _ (ak o)) (mLL bg (lOL hL))
  have aZ:L*(2*A/(N:ℝ))<η:=by
   dsimp only[η,N];push_cast
   rw[← mul_div_assoc,div_lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr ae) aF) (by positivity)]
   have h1:=(div_lt_iff₀ hδ).mp ap;have h2:L*(2*A)*(2*sn*(M:ℝ))=4 * L*A*sn*(M:ℝ):=by ring
   have h3:δ * ((C₀:ℝ)*(M:ℝ))=((C₀:ℝ)*δ)*(M:ℝ):=by ring
   rw[h2,h3];refine mul_lt_mul_of_pos_right ?_ aF;nlinarith
  linarith [mul_div_assoc L (2*A) (N:ℝ)]
 have av:M^n≤N^k:=by
  simpa[Fintype.card_pi,Fintype.card_fin] using Fintype.card_le_of_injective an a4
 have a5:M^(k+1)≤M^n:=Nat.pow_le_pow_right ac a7;have bj:N^k=C₀^k*M^k:=Nat.mul_pow C₀ M k
 have a6:M^(k+1)=M^k*M:=pow_succ M k;rw[bj] at av
 have aw:M*M^k≤C₀^k*M^k:=by
  rw[mul_comm M (M^k),← a6];exact le_trans a5 av
 have aP:M≤C₀^k:=Nat.le_of_mul_le_mul_right aw (Nat.pow_pos ac);dsimp only[M] at aP;omega
private lemma z36 {n:ℕ}{M:Type u}[TSp M] [ChartedSpace (Eu n) M](d:M) (S:ℕ → Set M)
 (k:∀ m,IsClosed (S m)) (z:(⋃ m,S m)=univ) :
 ∃ m:ℕ,(interior (S m)).Nonempty:=by
 let e:=chartAt (Eu n) d;have hp:d∈e.source:=mem_chart_source _ d
 have ag:e d∈e.target:=e.map_source hp
 rcases Metric.isOpen_iff.mp e.open_target (e d) ag with⟨ρ,hρ,hρ_sub⟩
 have i:cb (e d) (ρ / 2)⊆e.target :=
  le_trans (cSB (hLS hρ)) hρ_sub
 let T:Option ℕ → Set (Eu n):=fun o =>
  match o with
  | none=>(ball (e d) (ρ / 2))ᶜ
  | some m=>cb (e d) (ρ / 2)∩e.symm ⁻¹' S m
 have j:∀ o:Option ℕ,IsClosed (T o):=fun o=>by
  cases o with
  | none=>exact Metric.isOpen_ball.isClosed_compl
  | some m =>
   have ah:ContinuousOn e.symm (cb (e d) (ρ / 2)) :=
    e.continuousOn_symm.mono i
   rcases ContinuousOn.preimage_isClosed_of_isClosed ah cCB (k m) with
    p
   exact p
 have q:(⋃ o:Option ℕ,T o)=univ:=by
  ext y;simp only[mem_iUnion,Set.mem_univ,iff_true]
  by_cases hy:y∈ball (e d) (ρ / 2)
  · have r:e.symm y∈⋃ m,S m:=z.symm ▸ Set.mem_univ _
    rcases Set.mem_iUnion.mp r with⟨m,hm⟩;exact⟨some m,bSC hy,hm⟩
  · exact⟨none,hy⟩
 have aa:Dense (⋃ o:Option ℕ,interior (T o)):=by
  have hd:=dense_iUnion_interior_of_closed j q;exact hd
 rcases aa.inter_open_nonempty (ball (e d) (ρ / 2)) oBl
  ⟨e d,mBS (hPs hρ)⟩ with⟨y,ac,ai⟩
 rcases Set.mem_iUnion.mp ai with⟨o,ad⟩
 cases o with
 | none =>
  have:y∈(ball (e d) (ρ / 2))ᶜ := interior_subset ad;exact False.elim (this ac)
 | some m =>
  refine⟨m,e.symm y,mem_interior_iff_mem_nhds.mpr ?_⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ad) with⟨δ,hδ,hδs⟩
  have ab:y∈e.target := i (bSC ac);have ae:e.symm y∈e.source:=e.map_target ab
  have p:e ⁻¹' ball y δ∩e.source∈nhds (e.symm y) :=
   Filter.inter_mem ((e.continuousOn.continuousAt (e.open_source.mem_nhds ae))
    (by rw[e.right_inv ab];exact bMN y hδ))
    (e.open_source.mem_nhds ae)
  refine mem_of_superset p ?_
  rintro x ⟨aj,af⟩;have r:e.symm (e x) ∈ S m:=(hδs aj).2;rwa[e.left_inv af] at r
private lemma z33 {X:Type*}[TSp X] [LCS X][SCT X][Nonempty X] :
 ∃ K:ℕ → Set X,(∀ m,IsCompact (K m))∧(⋃ m,K m)=univ:=by
 have k:∀ x:X,∃ K:Set X,IsCompact K∧x ∈ interior K:=fun x=>by
  rcases exists_compact_mem_nhds x with⟨K,i,r⟩;exact⟨K,i,mem_interior_iff_mem_nhds.mpr r⟩
 choose Kc i o using k
 obtain⟨S,e,d⟩:=TopologicalSpace.isOpen_iUnion_countable
  (fun x:X => interior (Kc x)) (fun x => isOpen_interior)
 have j:S.Nonempty:=by
  rcases ‹Nonempty X› with⟨x₀⟩;have p:x₀∈⋃ x:X,interior (Kc x) := Set.mem_iUnion.mpr ⟨x₀,o x₀⟩
  rw[← d] at p;rcases Set.mem_iUnion₂.mp p with⟨x,u,_⟩;exact⟨x,u⟩
 rcases e.exists_eq_range j with⟨seq,q⟩;refine⟨fun m=>Kc (seq m),fun m => i (seq m),?_⟩
 ext x;simp only[mem_iUnion,Set.mem_univ,iff_true]
 have p:x∈⋃ y:X,interior (Kc y) := Set.mem_iUnion.mpr ⟨x,o x⟩;rw[← d,q] at p
 rcases Set.mem_iUnion₂.mp p with⟨_,⟨m,rfl⟩,z⟩;exact⟨m,interior_subset z⟩
section Monodromy
variable {G:Type*}[Group G][TSp G][ITG G][T2Space G]
variable {J:Type}[NACG J][NSR J]
variable {D:N3.SLG G J}(C:N3.CLD D)
private def z32a (α : C.fA≃ₗ[ℝ]C.fA):Prop := ∀ v w:C.fA,
  (α ⟨D.fLB v.1 w.1,C.fBM v.1 v.2 w.1 w.2⟩).1 = D.fLB (α v).1 (α w).1
omit [ITG G][T2Space G] in
private lemma z320 {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α) : z32a C α.symm:=fun v w=>by
 let d:C.fA:=⟨D.fLB (α.symm v).1 (α.symm w).1,
  C.fBM _ (α.symm v).2 _ (α.symm w).2⟩
 let e:C.fA:=⟨D.fLB v.1 w.1,C.fBM v.1 v.2 w.1 w.2⟩
 suffices d=α.symm e from (congrArg Subtype.val this).symm
 apply α.injective
 rw[α.apply_symm_apply];apply Subtype.ext;simpa[d,e] using hα (α.symm v) (α.symm w)
omit [ITG G][T2Space G] in
private lemma z321:C.fE 0=1:=by
 rw[C.fED,C.fOZ]
omit [ITG G][T2Space G] in
private lemma z323 (v:C.fA):C.fE (-v)=(C.fE v)⁻¹:=by
 apply mul_left_cancel (a:=C.fE v)
 have d:(-1:ℝ)•v = -v:=neg_one_smul ℝ v
 rw[mul_inv_cancel,C.fED,C.fED,← d,C.fOS,neg_one_mul,
  ← (C.fIO v).2.2.1,add_neg_cancel,(C.fIO v).2.1]
omit [ITG G][T2Space G] in
private lemma z324:C.fG 1=0:=by
 have:=C.fLE 0 (mBS C.fEp);rwa[z321 C] at this
omit [ITG G][T2Space G] in
private noncomputable def z32c (α : C.fA≃ₗ[ℝ]C.fA) (a b:G):G := C.fE (α (C.fG (a⁻¹*b)))
private noncomputable def z329 (α : C.fA≃ₗ[ℝ]C.fA) (γ : ℝ → G) (N:ℕ):ℕ → G
 | 0=>1
 | k+1=>z329 α γ N k *
  z32c C α (γ ((k:ℝ)/(N:ℝ))) (γ (((k+1:ℕ):ℝ)/(N:ℝ)))
omit [ITG G][T2Space G] in
private lemma z317 (α : C.fA≃ₗ[ℝ]C.fA) (hα : z32a C α) : ∃ δ : ℝ,0<δ∧δ≤C.fε ∧
  (∀ v∈ball (0:C.fA) δ,∀ w∈ball (0:C.fA) δ,C.fE v*C.fE w∈C.W ∧
   C.fE (α v)*C.fE (α w)=C.fE (α (C.fG (C.fE v*C.fE w)))) :=
 C.fAM α hα
private noncomputable def z328 (α : C.fA≃ₗ[ℝ]C.fA) (hα : z32a C α):ℝ := (z317 C α hα).choose
private def z32d (α : C.fA≃ₗ[ℝ]C.fA) (hα : z32a C α) (γ : ℝ → G) (N:ℕ):Prop :=
 0<N∧∀ s∈Icc (0:ℝ) 1,∀ t∈Icc (0:ℝ) 1,
  |s - t|≤1/(N:ℝ)→(γ s)⁻¹*γ t∈C.fE '' ball 0 (z328 C α hα)
omit [ITG G][T2Space G] in
private lemma z322 (α : C.fA≃ₗ[ℝ]C.fA) (a:G):z32c C α a a=1:=by
 simp[z32c,z324 C,map_zero,z321 C]
omit [ITG G][T2Space G] in
private lemma z326 {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α){a b c:G}
 (j:a⁻¹*b∈C.fE '' ball 0 (z328 C α hα))
 (k:b⁻¹*c∈C.fE '' ball 0 (z328 C α hα)) :
 z32c C α a b*z32c C α b c=z32c C α a c:=by
 have d:=(z317 C α hα).choose_spec;rcases j with⟨v,r,e⟩;rcases k with⟨w,u,i⟩
 have o:=C.fLE v (bSB d.2.1 r);have p:=C.fLE w (bSB d.2.1 u)
 have q:a⁻¹*c=C.fE v*C.fE w:=by rw[e,i];group
 dsimp only[z32c];rw[← e,← i,o,p,q,(d.2.2 v r w u).2]
omit [T2Space G] in
private lemma z312 {U:Set G}(hU:IsOpen U) (z:(1:G)∈U) {γ : ℝ → G}(hγ : ContinuousOn γ (Icc 0 1)) :
 ∃ N:ℕ,0<N∧∀ s∈Icc (0:ℝ) 1,∀ t∈Icc (0:ℝ) 1,
  |s - t|≤1/(N:ℝ)→(γ s)⁻¹*γ t∈U:=by
 let Q:Set (ℝ × ℝ):=Icc 0 1×ˢIcc 0 1;have aa:IsCompact Q := isCompact_Icc.prod kIc
 have ab:ContinuousOn (fun p:ℝ × ℝ=>(γ p.1)⁻¹*γ p.2) Q :=
  ((hγ.comp continuous_fst.continuousOn (fun _ h=>h.1)).inv).mul
   (hγ.comp continuous_snd.continuousOn (fun _ h=>h.2))
 let e:Set (ℝ × ℝ):={p∈Q | (γ p.1)⁻¹*γ p.2∉U}
 have i:IsCompact e:=by
  have k:e=Q∩(fun p:ℝ × ℝ=>(γ p.1)⁻¹*γ p.2) ⁻¹' Uᶜ:=rfl;rw[k]
  exact aa.of_isClosed_subset (ab.preimage_isClosed_of_isClosed
   (isClosed_Icc.prod isClosed_Icc) hU.isClosed_compl) inter_subset_left
 by_cases hne:e.Nonempty
 · obtain⟨d,o,q⟩ := i.exists_isMinOn hne
    (continuous_fst.sub cSn).abs.continuousOn
   have j:0 < |d.1 - d.2|:=by
    refine lt_of_le_of_ne (abs_nonneg _) (fun h0=>o.2 ?_)
    have k:d.1=d.2:=sub_eq_zero.mp (abs_eq_zero.mp h0.symm);rw[k,inv_mul_cancel];exact z
   obtain⟨N,hN⟩:=exists_nat_gt (1 / |d.1 - d.2|)
   have r:0<N:=Nat.pos_of_ne_zero (fun h0=>by
    simp[h0] at hN;linarith [div_pos one_pos j])
   refine⟨N,r,fun s hs t ht ah=>?_⟩
   by_contra hnot;have u:(s,t)∈e:=⟨⟨hs,ht⟩,hnot⟩;have ai : |d.1 - d.2|≤|s - t|:=q u
   have aj:1/(N:ℝ) < |d.1 - d.2| :=
    (div_lt_comm₀ j (Nat.cast_pos.mpr r)).mp hN
   linarith
 · refine⟨1,one_pos,fun s hs t ht _ => ?_⟩
   by_contra hnot;exact hne ⟨(s,t),⟨hs,ht⟩,hnot⟩
omit [T2Space G] in
private lemma z3b {U:Set G}(hU:IsOpen U) (ak:(1:G)∈U) {H:ℝ → ℝ → G}
 (hH:ContinuousOn (fun p:ℝ × ℝ=>H p.1 p.2) (Icc 0 1×ˢIcc 0 1)) :
 ∃ N:ℕ,0<N ∧ ∀ i∈Icc (0:ℝ) 1,∀ j∈Icc (0:ℝ) 1,
  ∀ k∈Icc (0:ℝ) 1,∀ o∈Icc (0:ℝ) 1,
   |i - k|≤1/(N:ℝ) → |j - o|≤1/(N:ℝ) →
   (H i j)⁻¹*H k o∈U:=by
 let I:Set ℝ:=Icc 0 1;let Q:Set ((ℝ × ℝ) × (ℝ × ℝ)):=(I×ˢI)×ˢ(I×ˢI)
 have al:IsCompact Q:=(isCompact_Icc.prod kIc).prod
  (isCompact_Icc.prod kIc)
 have af:IsClosed Q:=(isClosed_Icc.prod isClosed_Icc).prod
  (isClosed_Icc.prod isClosed_Icc)
 have am:ContinuousOn (fun q:(ℝ × ℝ) × (ℝ × ℝ)=>(H q.1.1 q.1.2)⁻¹*H q.2.1 q.2.2) Q :=
  ((hH.comp continuous_fst.continuousOn (fun _ h=>h.1)).inv).mul
   (hH.comp continuous_snd.continuousOn (fun _ h=>h.2))
 let ad:=Q∩(fun q:(ℝ × ℝ) × (ℝ × ℝ)=>(H q.1.1 q.1.2)⁻¹*H q.2.1 q.2.2) ⁻¹' Uᶜ
 have ab:IsCompact ad :=
  al.of_isClosed_subset (am.preimage_isClosed_of_isClosed af hU.isClosed_compl)
   inter_subset_left
 by_cases hne:ad.Nonempty
 · let d:(ℝ × ℝ) × (ℝ × ℝ)→ℝ:=fun q=>max |q.1.1 - q.2.1| |q.1.2 - q.2.2|
   have an:Continuous d :=
    ((continuous_fst.fst.sub continuous_snd.fst).abs).max
     ((continuous_fst.snd.sub continuous_snd.snd).abs)
   obtain⟨e,ae,ag⟩:=ab.exists_isMinOn hne an.continuousOn
   have ac:0<d e:=by
    refine lt_of_le_of_ne (le_max_of_le_left (abs_nonneg _)) (fun h0=>ae.2 ?_)
    have h1 : |e.1.1 - e.2.1|≤0:=(le_max_left _ _).trans (le_of_eq h0.symm)
    have h2 : |e.1.2 - e.2.2|≤0:=(le_max_right _ _).trans (le_of_eq h0.symm)
    have e1:e.1.1=e.2.1:=sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
    have e2:e.1.2=e.2.2:=sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _)))
    change (H e.1.1 e.1.2)⁻¹*H e.2.1 e.2.2∈U;rw[e1,e2,inv_mul_cancel];exact ak
   obtain⟨N,hN⟩:=exists_nat_gt (1/d e)
   have ah:0<N:=Nat.pos_of_ne_zero (fun h0=>by
    simp[h0] at hN;linarith [div_pos one_pos ac])
   refine⟨N,ah,fun i r j u k z o aa ao ap=>?_⟩
   by_contra hnot;have ai:((i,j),(k,o))∈ad:=⟨⟨⟨r,u⟩,⟨z,aa⟩⟩,hnot⟩
   have az:d e≤max |i - k| |j - o|:=ag ai
   have aA:1/(N:ℝ)<d e:=(div_lt_comm₀ ac (Nat.cast_pos.mpr ah)).mp hN;linarith [max_le ao ap]
 · refine⟨1,one_pos,fun i r j u k z o aa _ _ => ?_⟩
   by_contra hnot;exact hne ⟨((i,j),(k,o)),⟨⟨r,u⟩,⟨z,aa⟩⟩,hnot⟩
omit [ITG G][T2Space G] in
private lemma z31b {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α) : IsOpen (C.fE '' ball 0 (z328 C α hα)) ∧
 (1:G)∈C.fE '' ball 0 (z328 C α hα):=by
 have d:=(z317 C α hα).choose_spec
 exact⟨C.fEO _ d.1 d.2.1,⟨0,mBS d.1,z321 C⟩⟩
omit [T2Space G] in
private lemma z31f {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α)
 {γ : ℝ → G}(hγ : ContinuousOn γ (Icc 0 1)):∃ N:ℕ,z32d C α hα γ N :=
 z312 (z31b C hα).1 (z31b C hα).2 hγ
omit [ITG G][T2Space G] in
private lemma z325 {α : C.fA≃ₗ[ℝ]C.fA}{hα : z32a C α}{γ : ℝ → G}{N M:ℕ}
 (hN:z32d C α hα γ N) (hNM:N≤M):z32d C α hα γ M :=
 ⟨lTL hN.1 hNM,fun s e t i d=>hN.2 s e t i
  (le_trans d (one_div_le_one_div_of_le (Nat.cast_pos.mpr hN.1) (Nat.cast_le.mpr hNM)))⟩
omit [ITG G][T2Space G] in
private lemma z315 {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α)
 {γ : ℝ → G}{N:ℕ}(d:z32d C α hα γ N){M:ℕ}(hM:0<M) :
 ∀ k≤N,z329 C α γ (N*M) (k*M)=z329 C α γ N k:=by
 have i:(0:ℝ)<N:=Nat.cast_pos.mpr d.1;have p:(0:ℝ)<M:=Nat.cast_pos.mpr hM
 have u:(0:ℝ)<(N*M:ℕ):=Nat.cast_pos.mpr (Nat.mul_pos d.1 hM)
 have e:∀ j≤N*M,(j:ℝ)/((N*M:ℕ):ℝ)∈Icc (0:ℝ) 1:=fun j hj =>
  ⟨dNN (nCN j) (lOL u),(div_le_one u).mpr (Nat.cast_le.mpr hj)⟩
 intro k
 induction k with
 | zero => intro _;simp[z329]
 | succ k ih =>
  intro ab
  have q:∀ r≤M,z329 C α γ (N*M) (k*M+r) =
   z329 C α γ N k *
    z32c C α (γ ((k:ℝ)/(N:ℝ)))
     (γ (((k*M+r:ℕ):ℝ)/((N*M:ℕ):ℝ))):=by
   intro r
   induction r with
   | zero =>
    intro _
    have o:(k:ℝ)*M/((N:ℝ)*M)=(k:ℝ)/N :=
     mul_div_mul_right (k:ℝ) (N:ℝ) (nOG p)
    rw[Nat.add_zero,ih (nLS ab)];push_cast;rw[o,z322 C,mul_one]
   | succ r ihr =>
    intro ac
    have z:k*M+(r+1)≤N*M:=by
     calc
      k*M+(r+1)≤k*M+M:=Nat.add_le_add_left ac _
      _ = (k+1)*M:=by ring
      _ ≤ N*M:=Nat.mul_le_mul_right M ab
    have ae:k*M+r≤N*M:=nLS z
    have ah:(k:ℝ)/(N:ℝ)∈Icc (0:ℝ) 1 :=
     ⟨dNN (nCN k) (lOL i),(div_le_one i).mpr (Nat.cast_le.mpr (nLS ab))⟩
    have ai : |(k:ℝ)/(N:ℝ) - ((k*M+r:ℕ):ℝ)/((N*M:ℕ):ℝ)| ≤
     1/(N:ℝ):=by
     have ad:((k*M+r:ℕ):ℝ)/((N*M:ℕ):ℝ) - (k:ℝ)/(N:ℝ) =
      (r:ℝ)/((N:ℝ)*(M:ℝ)):=by
      push_cast;have:=nOG i;have:=nOG p;field_simp;ring
     rw[abs_sub_comm,ad,aNNg (by positivity)]
     have ao:(r:ℝ)≤(M:ℝ):=Nat.cast_le.mpr (nLS ac);rw[div_le_div_iff₀ (mul_pos i p) i];nlinarith
    have aj : |((k*M+r:ℕ):ℝ)/((N*M:ℕ):ℝ) -
     ((k*M+r+1:ℕ):ℝ)/((N*M:ℕ):ℝ)|≤1/(N:ℝ):=by
     have ad:((k*M+r+1:ℕ):ℝ)/((N*M:ℕ):ℝ) -
      ((k*M+r:ℕ):ℝ)/((N*M:ℕ):ℝ)=1/((N*M:ℕ):ℝ):=by
      push_cast;ring
     rw[abs_sub_comm,ad,aNNg (by positivity)]
     refine one_div_le_one_div_of_le i ?_
     exact_mod_cast Nat.le_mul_of_pos_right N hM
    have ak:=d.2 _ ah _ (e _ ae) ai;have af:=d.2 _ (e _ ae) _ (e _ z) aj
    have aa:k*M+(r+1)=(k*M+r)+1:=by omega
    rw[aa] at af;rw[aa,z329,ihr (nLS ac),mul_assoc,z326 C hα ak af]
  have hm:=q M le_rfl;have al:k*M+M=(k+1)*M:=by ring
  have o:(((k+1)*M:ℕ):ℝ)/((N*M:ℕ):ℝ) =
   ((k+1:ℕ):ℝ)/(N:ℝ):=by
   push_cast;exact mul_div_mul_right _ _ (nOG p)
  rw[al,o] at hm;rw[hm,z329]
omit [ITG G][T2Space G] in
private lemma z311 {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α)
 {γ : ℝ → G}{N₁ N₂:ℕ}(d:z32d C α hα γ N₁) (e:z32d C α hα γ N₂) :
 z329 C α γ N₁ N₁=z329 C α γ N₂ N₂:=by
 rw[← z315 C hα d e.1 N₁ le_rfl,← z315 C hα e d.1 N₂ le_rfl,Nat.mul_comm]
private noncomputable def z32b (α : C.fA≃ₗ[ℝ]C.fA) (hα : z32a C α) (γ : ℝ → G):G:=by
 classical
 exact if h:∃ N:ℕ,z32d C α hα γ N then z329 C α γ h.choose h.choose else 1
omit [ITG G][T2Space G] in
private lemma z316 {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α) {γ : ℝ → G}{N:ℕ}(e:z32d C α hα γ N) :
 z32b C α hα γ = z329 C α γ N N:=by
 classical
 have d:∃ M,z32d C α hα γ M:=⟨N,e⟩;dsimp only[z32b];rw[dif_pos d];exact z311 C hα d.choose_spec e
omit [ITG G][T2Space G] in
private lemma z31e {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α) (g₀:G) : z32b C α hα (fun _ => g₀)=1:=by
 have d:z32d C α hα (fun _ => g₀) 1 :=
  ⟨one_pos,fun _ _ _ _ _ => by simp[(z31b C hα).2]⟩
 rw[z316 C hα d];simp[z329,z322 C]
omit [T2Space G] in
private lemma z310 {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α) {H:ℝ → ℝ → G}
 (hH:ContinuousOn (fun p:ℝ × ℝ=>H p.1 p.2) (Icc 0 1×ˢIcc 0 1))
 (am:∀ s∈Icc (0:ℝ) 1,H s 0=1) :
 z32b C α hα (H 0)*z32b C α hα (fun s=>(H 0 1)⁻¹*H s 1) =
  z32b C α hα (H 1):=by
 obtain⟨N,af,hN⟩:=z3b (z31b C hα).1
  (z31b C hα).2 hH
 have d:(0:ℝ)<N:=Nat.cast_pos.mpr af
 have ab:∀ k≤N,(k:ℝ)/(N:ℝ)∈Icc (0:ℝ) 1:=fun k hk =>
  ⟨dNN (nCN k) (lOL d),(div_le_one d).mpr (Nat.cast_le.mpr hk)⟩
 have q:∀ k<N,|(k:ℝ)/(N:ℝ) - ((k+1:ℕ):ℝ)/(N:ℝ)|≤1/(N:ℝ) :=
  fun k _ => by
   have:((k+1:ℕ):ℝ)/(N:ℝ) - (k:ℝ)/(N:ℝ)=1/(N:ℝ):=by
    push_cast;ring
   rw[abs_sub_comm,this,aPs (div_pos one_pos d)]
 have e:∀ s∈Icc (0:ℝ) 1,z32d C α hα (H s) N:=fun s hs =>
  ⟨af,fun an ag ao ah aw=>hN s hs an ag s hs ao ah (by simp[lOL d]) aw⟩
 let ρ : ℝ → G:=fun s=>(H 0 1)⁻¹*H s 1;have ai:(1:ℝ)∈Icc (0:ℝ) 1:=⟨zLO,le_rfl⟩
 have ax:(0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zLO⟩
 have hfine_ρ : z32d C α hα ρ N:=⟨af,fun u aj z ak ay=>by
  have az:(ρ u)⁻¹*ρ z=(H u 1)⁻¹*H z 1:=by dsimp only[ρ];group
  rw[az];exact hN u aj 1 ai z ak 1 ai ay (by simp[lOL d])⟩
 have ap:∀ j<N,∀ i≤N,
  z329 C α (H ((j:ℝ)/(N:ℝ))) N i *
   z32c C α (H ((j:ℝ)/(N:ℝ)) ((i:ℝ)/(N:ℝ)))
    (H (((j+1:ℕ):ℝ)/(N:ℝ)) ((i:ℝ)/(N:ℝ))) =
  z329 C α (H (((j+1:ℕ):ℝ)/(N:ℝ))) N i:=by
  intro j hj i;have aa:=ab j (Nat.le_of_lt hj);have o:=ab (j+1) (Nat.succ_le_of_lt hj)
  have aq:=q j hj
  induction i with
  | zero =>
   intro _
   simp only[z329,Nat.cast_zero,zero_div,am _ aa,am _ o,z322 C,mul_one]
  | succ i ih =>
   intro ac;have ad:=ab i (nLS ac);have r:=ab (i+1) ac;have ar:=q i (Nat.lt_of_succ_le ac)
   have aB:=hN _ aa _ ad _ aa _ r (by simp[lOL d]) ar
   have aC:=hN _ aa _ r _ o _ r aq (by simp[lOL d])
   have aD:=hN _ aa _ ad _ o _ ad aq (by simp[lOL d])
   have aE:=hN _ o _ ad _ o _ r (by simp[lOL d]) ar
   have aF:z32c C α (H (j/N) (i/N)) (H (j/N) (((i+1:ℕ):ℝ)/N)) *
    z32c C α (H (j/N) (((i+1:ℕ):ℝ)/N))
     (H (((j+1:ℕ):ℝ)/N) (((i+1:ℕ):ℝ)/N)) =
    z32c C α (H (j/N) (i/N)) (H (((j+1:ℕ):ℝ)/N) (i/N)) *
     z32c C α (H (((j+1:ℕ):ℝ)/N) (i/N))
      (H (((j+1:ℕ):ℝ)/N) (((i+1:ℕ):ℝ)/N)):=by
    rw[z326 C hα aB aC,z326 C hα aD aE]
   rw[z329,mul_assoc,aF,← mul_assoc,ih (nLS ac),z329]
 have au:∀ j≤N,
  z329 C α (H 0) N N*z329 C α ρ N j =
   z329 C α (H ((j:ℝ)/(N:ℝ))) N N:=by
  intro j
  induction j with
  | zero => intro _;simp[z329]
  | succ j ih =>
   intro av;have hr:=ap j (Nat.lt_of_succ_le av) N le_rfl;rw[div_self (nOG d)] at hr
   have aG:z32c C α (ρ (j/N)) (ρ (((j+1:ℕ):ℝ)/N)) =
    z32c C α (H (j/N) 1) (H (((j+1:ℕ):ℝ)/N) 1):=by
    dsimp only[z32c,ρ];congr 3;group
   rw[z329,← mul_assoc,ih (nLS av),aG,hr]
 have ae:=au N le_rfl;rw[div_self (nOG d)] at ae
 rw[z316 C hα (e 0 ax),z316 C hα hfine_ρ,z316 C hα (e 1 ai),ae]
omit [T2Space G] in
private lemma z314 {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α) {H:ℝ → ℝ → G}{g₁:G}
 (u:ContinuousOn (fun p:ℝ × ℝ=>H p.1 p.2) (Icc 0 1×ˢIcc 0 1))
 (q:∀ s∈Icc (0:ℝ) 1,H s 0=1)
 (d:∀ s∈Icc (0:ℝ) 1,H s 1=g₁) :
 z32b C α hα (H 0)=z32b C α hα (H 1):=by
 have r:=z310 C hα u q
 have e:z32b C α hα (fun s=>(H 0 1)⁻¹*H s 1)=1:=by
  have z:z32d C α hα (fun s=>(H 0 1)⁻¹*H s 1) 1 :=
   ⟨one_pos,fun k i o j _ => by
    simp[d 0 ⟨le_rfl,zLO⟩,d k i,d o j,(z31b C hα).2]⟩
  rw[z316 C hα z];simp[z329,d 0 ⟨le_rfl,zLO⟩,d 1 ⟨zLO,le_rfl⟩,z322 C]
 rw[e,mul_one] at r;exact r
omit [T2Space G] in
private lemma z31d {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α){γ₁ γ₂:ℝ → G}
 (hγ₁:ContinuousOn γ₁ (Icc 0 1)) (d:∀ t∈Icc (0:ℝ) 1,γ₁ t=γ₂ t) :
 z32b C α hα γ₁=z32b C α hα γ₂:=by
 rcases z31f C hα hγ₁ with⟨N,o⟩
 have e:z32d C α hα γ₂ N:=⟨o.1,fun s q t r p=>by
  rw[← d s q,← d t r];exact o.2 s q t r p⟩
 rw[z316 C hα o,z316 C hα e];have j:(0:ℝ)<N:=Nat.cast_pos.mpr o.1
 have u:∀ k≤N,z329 C α γ₁ N k=z329 C α γ₂ N k:=by
  intro k
  induction k with
  | zero => intro _;rfl
  | succ k ih =>
   intro i
   have z:(k:ℝ)/(N:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one j).mpr (Nat.cast_le.mpr (nLS i))⟩
   have h2:((k+1:ℕ):ℝ)/(N:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one j).mpr (Nat.cast_le.mpr i)⟩
   simp only[z329,ih (nLS i),d _ z,d _ h2]
 exact u N le_rfl
private noncomputable def z327 (γ₁ γ₂:ℝ → G) (t:ℝ):G :=
 if t≤1/2 then γ₁ (2*t) else γ₁ 1*γ₂ (2*t - 1)
omit [T2Space G] in
private lemma z3d {γ₁ γ₂:ℝ → G} (k:ContinuousOn γ₁ (Icc 0 1)) (o:ContinuousOn γ₂ (Icc 0 1))
 (d:γ₂ 0=1):ContinuousOn (z327 γ₁ γ₂) (Icc 0 1):=by
 have p:ContinuousOn (fun t:ℝ=>γ₁ (2*t)) (Icc 0 (1/2)) :=
  k.comp (continuous_const.mul cId).continuousOn
   (fun t j=>⟨by linarith [j.1],by linarith [j.2]⟩)
 have q:ContinuousOn (fun t:ℝ=>γ₁ 1*γ₂ (2*t - 1)) (Icc (1/2) 1) :=
  continuousOn_const.mul (o.comp ((continuous_const.mul cId).sub
   cCt).continuousOn (fun t j=>⟨by linarith [j.1],by linarith [j.2]⟩))
 intro t j
 by_cases i:t<1/2
 · refine((p t ⟨j.1,lOL i⟩).congr
    (fun u e => if_pos e.2) (if_pos (lOL i))).mono_of_mem_nhdsWithin ?_
   exact Filter.inter_mem (mem_of_superset self_mem_nhdsWithin (fun u e=>e.1))
    (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds i))
 · by_cases hgt:1/2<t
   · have r:ContinuousWithinAt (z327 γ₁ γ₂) (Ioc (1/2) 1) t :=
      ((q t ⟨lOL hgt,j.2⟩).mono Set.Ioc_subset_Icc_self).congr
       (fun u e => if_neg (not_le.mpr e.1)) (if_neg (not_le.mpr hgt))
     refine r.mono_of_mem_nhdsWithin ?_
     exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hgt))
      (mem_of_superset self_mem_nhdsWithin (fun u e=>e.2))
   · have z:t=1/2 := le_antisymm (not_lt.mp hgt) (not_lt.mp i)
     subst z;have ac:z327 γ₁ γ₂ (1/2)=γ₁ 1:=by simp[z327]
     have hl:ContinuousWithinAt (z327 γ₁ γ₂) (Set.Iic (1/2)) (1/2):=by
      have aa:ContinuousWithinAt (z327 γ₁ γ₂) (Icc 0 (1/2)) (1/2) :=
       (p (1/2) ⟨by norm_num,le_rfl⟩).congr
       (fun u e => if_pos e.2) (if_pos le_rfl)
      exact aa.mono_of_mem_nhdsWithin (Filter.inter_mem
       (mem_nhdsWithin_of_mem_nhds (le_mem_nhds (by norm_num:(0:ℝ)<1/2)))
       self_mem_nhdsWithin)
     have hr:ContinuousWithinAt (z327 γ₁ γ₂) (Set.Ici (1/2)) (1/2):=by
      have ab:ContinuousWithinAt (z327 γ₁ γ₂) (Icc (1/2) 1) (1/2) :=
       (q (1/2) ⟨le_rfl,by norm_num⟩).congr
        (fun u e=>by
         by_cases hu0:u=1/2
         · subst hu0;norm_num [z327,d]
         · exact if_neg (not_le.mpr (lt_of_le_of_ne e.1 (Ne.symm hu0))))
        (by norm_num [z327,d])
      exact ab.mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin
       (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num:(1/2:ℝ)<1))))
     exact(continuousAt_iff_continuous_left_right.mpr ⟨hl,hr⟩).continuousWithinAt
omit [T2Space G] in
private lemma z31c {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α){γ₁ γ₂:ℝ → G}
 (q:ContinuousOn γ₁ (Icc 0 1)) (r:ContinuousOn γ₂ (Icc 0 1))
 (j:γ₂ 0=1) :
 z32b C α hα (z327 γ₁ γ₂)=z32b C α hα γ₁*z32b C α hα γ₂:=by
 rcases z31f C hα q with⟨N₁,z⟩;rcases z31f C hα r with⟨N₂,aa⟩
 rcases z31f C hα (z3d q r j) with⟨N₃,ab⟩;let N:ℕ:=max (max N₁ N₂) N₃
 have ac:z32d C α hα γ₁ N:=z325 C z (le_trans (le_max_left _ _) (le_max_left _ _))
 have ae:z32d C α hα γ₂ N:=z325 C aa (le_trans (le_max_right _ _) (le_max_left _ _))
 have af:z32d C α hα (z327 γ₁ γ₂) (2*N) :=
  z325 C ab (le_trans (le_max_right _ _) (Nat.le_mul_of_pos_left N two_pos))
 have aj:(0:ℝ)<N:=Nat.cast_pos.mpr ac.1;rw[z316 C hα af,z316 C hα ac,z316 C hα ae]
 have e:∀ k≤N,z327 γ₁ γ₂ ((k:ℝ)/((2*N:ℕ):ℝ)) =
  γ₁ ((k:ℝ)/(N:ℝ)):=fun k hk=>by
  have ag:(k:ℝ)/((2*N:ℕ):ℝ)≤1/2:=by
   push_cast;rw[div_le_div_iff₀ (by positivity) two_pos]
   linarith [show (k:ℝ)≤N from Nat.cast_le.mpr hk]
  rw[z327,if_pos ag];congr 1;push_cast;field_simp
 have i:∀ k≤N,z327 γ₁ γ₂ (((N+k:ℕ):ℝ)/((2*N:ℕ):ℝ)) =
  γ₁ 1*γ₂ ((k:ℝ)/(N:ℝ)):=fun k hk=>by
  by_cases hk0:k=0
  · subst hk0
    have ad:((N+0:ℕ):ℝ)/((2*N:ℕ):ℝ)=1/2:=by
     rw[Nat.add_zero];push_cast;field_simp
    rw[ad,z327,if_pos le_rfl];rw[show (2:ℝ)*(1/2)=1 by norm_num,Nat.cast_zero,zero_div,j,mul_one]
  · have ak:(0:ℝ)<k:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have ah:¬ (((N+k:ℕ):ℝ)/((2*N:ℕ):ℝ)≤1/2):=not_le.mpr (by
     push_cast;rw[div_lt_div_iff₀ two_pos (by positivity)];linarith)
    rw[z327,if_neg ah];congr 2;push_cast;field_simp;ring_nf
 have p:∀ k≤N,z329 C α (z327 γ₁ γ₂) (2*N) k=z329 C α γ₁ N k:=by
  intro k
  induction k with
  | zero => intro _;rfl
  | succ k ih =>
   intro d
   rw[z329,z329,ih (nLS d),e k (nLS d),e (k+1) d]
 have o:∀ k≤N,z329 C α (z327 γ₁ γ₂) (2*N) (N+k) =
  z329 C α γ₁ N N*z329 C α γ₂ N k:=by
  intro k
  induction k with
  | zero => intro _;simpa[z329] using p N le_rfl
  | succ k ih =>
   intro d;have u:N+(k+1)=(N+k)+1:=by omega
   rw[u,z329,ih (nLS d),i k (nLS d),← u,i (k+1) d];simp only[z329,mul_assoc]
   congr 2;dsimp only[z32c];congr 3;group
 simpa only[Nat.two_mul N] using o N le_rfl
omit [T2Space G] in
private lemma z319 {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α){γ : ℝ → G}
 (hγ : ContinuousOn γ (Icc 0 1)) (hγ0:γ 0=1) :
 z32b C α hα (fun t=>(γ 1)⁻¹*γ (1 - t))=(z32b C α hα γ)⁻¹:=by
 let γ':ℝ → G:=fun t=>(γ 1)⁻¹*γ (1 - t)
 have hγ':ContinuousOn γ' (Icc 0 1) :=
  continuousOn_const.mul (hγ.comp (continuous_const.sub cId).continuousOn
   (fun t i=>⟨by linarith [i.2],by linarith [i.1]⟩))
 have hγ'0:γ' 0=1:=by simp[γ']
 apply mul_left_cancel (a:=z32b C α hα γ)
 rw[mul_inv_cancel,← z31c C hα hγ hγ' hγ'0]
 let H:ℝ → ℝ → G:=fun s t =>
  if t≤1/2 then γ ((1 - s)*(2*t)) else γ ((1 - s)*(2 - 2*t))
 have o:ContinuousOn (fun p:ℝ × ℝ=>H p.1 p.2) (Icc 0 1×ˢIcc 0 1):=by
  have j:ContinuousOn (fun p:ℝ × ℝ =>
   (1 - p.1)*min (2*p.2) (2 - 2*p.2)) (Icc 0 1×ˢIcc 0 1) :=
   ((continuous_const.sub cFs).mul ((continuous_const.mul cSn).min
     (continuous_const.sub (continuous_const.mul cSn)))).continuousOn
  refine(hγ.comp j (fun p ⟨u,i⟩=>?_)).congr (fun p _ => ?_)
  · have d:0≤min (2*p.2) (2 - 2*p.2) := le_min (by linarith [i.1]) (by linarith [i.2])
    have e:min (2*p.2) (2 - 2*p.2)≤1:=by
     rcases le_total p.2 (1/2) with h | h
     · exact le_trans (min_le_left _ _) (by linarith)
     · exact le_trans (min_le_right _ _) (by linarith)
    exact⟨mNN (by linarith [u.2]) d,
     mul_le_one₀ (by linarith [u.1]) d e⟩
  · dsimp only[H]
    by_cases h:p.2≤1/2
    · dsimp only[Function.comp_apply];rw[if_pos h,min_eq_left (by linarith)]
    · dsimp only[Function.comp_apply];rw[if_neg h,min_eq_right (by linarith)]
 have k:=z314 C hα o (g₁:=1)
  (fun s _ => by simp[H,hγ0])
  (fun s _ => by norm_num [H,hγ0])
 have q:z32b C α hα (z327 γ γ')=z32b C α hα (H 0) :=
  z31d C hα (z3d hγ hγ' hγ'0) (fun t _ => by
   dsimp only[z327,γ',H]
   by_cases h:t≤1/2
   · rw[if_pos h,if_pos h,sub_zero,one_mul]
   · rw[if_neg h,if_neg h,sub_zero,one_mul,mul_inv_cancel_left]
     congr 1;ring)
 have r:z32b C α hα (H 1)=1 :=
  (z31d C hα (cOCt (c:=(1:G))) (fun t _ => by
   by_cases h:t≤1/2
   · rw[show H 1 t=γ 0 by dsimp only[H];rw[if_pos h];congr 1;ring,hγ0]
   · rw[show H 1 t=γ 0 by dsimp only[H];rw[if_neg h];congr 1;ring,hγ0])).symm.trans (z31e C hα 1)
 rw[q,k,r]
omit [ITG G][T2Space G] in
private lemma z31a {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α) (v:C.fA) (r:ℝ) :
 z32b C α hα (fun t=>C.f1P v (t*r))=C.f1P (α v) r:=by
 have d:=(z317 C α hα).choose_spec;let δ : ℝ:=z328 C α hα;have hδ : 0<δ:=d.1
 obtain⟨N,hN⟩:=exists_nat_gt (|r| * (‖v‖+1)/δ)
 have p:0<N:=Nat.pos_of_ne_zero (fun h0=>by
  rw[h0,Nat.cast_zero] at hN
  have ac:0≤|r| * (‖v‖+1)/δ:=dNN (mNN (abs_nonneg r) (by positivity)) (lOL hδ)
  linarith)
 have j:(0:ℝ)<N:=Nat.cast_pos.mpr p
 have i:∀ u:ℝ,|u|≤1/(N:ℝ)→(u*r)•v∈ball (0:C.fA) δ :=
  fun u hu=>by
   rw[mem_ball,dZR,nSm,rNA,abs_mul]
   have h1 : |u| * |r| * ‖v‖≤(1/(N:ℝ))*(|r| * (‖v‖+1)):=by
    have a1 : |u| * |r|≤(1/(N:ℝ)) * |r| :=
     mLR hu (abs_nonneg r)
    have a2:‖v‖≤‖v‖+1:=by linarith
    calc
     |u| * |r| * ‖v‖≤((1/(N:ℝ)) * |r|)*(‖v‖+1) :=
      mul_le_mul a1 a2 (nNN v) (by positivity)
     _ = (1/(N:ℝ))*(|r| * (‖v‖+1)):=by ring
   have h2:(1/(N:ℝ))*(|r| * (‖v‖+1))<δ:=by
    rw[one_div,inv_mul_eq_div,div_lt_iff₀ j];have:=(div_lt_iff₀ hδ).mp hN
    linarith [mul_comm (N:ℝ) δ]
   linarith
 have e:∀(w:C.fA) (s:ℝ),(C.f1P w s)⁻¹=C.f1P w (-s):=fun w s=>by
  apply mul_left_cancel (a:=C.f1P w s)
  rw[mul_inv_cancel,← (C.fIO w).2.2.1,add_neg_cancel,(C.fIO w).2.1]
 have o:z32d C α hα (fun t=>C.f1P v (t*r)) N:=⟨p,fun s _ t _ hst=>by
  refine⟨((t - s)*r)•v,i (t - s) (by rwa[abs_sub_comm]),?_⟩
  dsimp only;rw[C.fED,C.fOS,mul_one,e,← (C.fIO v).2.2.1]
  congr 1;ring⟩
 rw[z316 C hα o]
 have hp:∀ k≤N,z329 C α (fun t=>C.f1P v (t*r)) N k =
  C.f1P (α v) (((k:ℝ)/(N:ℝ))*r):=by
  intro k
  induction k with
  | zero => intro _;simp[z329,(C.fIO (α v)).2.1]
  | succ k ih =>
   intro z;rw[z329,ih (nLS z)]
   have q:(C.f1P v (((k:ℝ)/(N:ℝ))*r))⁻¹ *
    C.f1P v ((((k+1:ℕ):ℝ)/(N:ℝ))*r) =
    C.fE (((1/(N:ℝ))*r)•v):=by
    rw[C.fED,C.fOS,mul_one,e,← (C.fIO v).2.2.1];congr 1;push_cast;ring
   have hb:=bSB d.2.1
    (i (1/(N:ℝ)) (by rw[aPs (div_pos one_pos j)]))
   dsimp only[z32c]
   rw[q,C.fLE _ hb,map_smul,C.fED,C.fOS,mul_one,← (C.fIO (α v)).2.2.1];congr 1;push_cast;ring
 simpa[div_self (nOG j)] using hp N le_rfl
omit [T2Space G] in
private lemma z3f [FD J]{α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α)
 {γ : ℝ → G}(hγ : ContinuousOn γ (Icc 0 1)) (hγ0:γ 0=1) :
 let γα : ℝ → G:=fun t=>z32b C α hα (fun u=>γ (u*t))
 ContinuousOn γα (Icc 0 1)∧γα 0=1∧γα 1=z32b C α hα γ ∧
 z32b C α.symm (z320 C hα) γα = γ 1:=by
 intro γα;have hαs:=z320 C hα;have aC:=(z317 C α hα).choose_spec
 have ar:=(z317 C α.symm hαs).choose_spec;have _ : FD C.fA := inferInstance
 let αL:C.fA→L[ℝ]C.fA:=α.toLinearMap.toContinuousLinearMap
 let r₀:ℝ:=min (z328 C α hα) (z328 C α.symm hαs/(‖αL‖+1))
 have af:0<r₀ := lt_min aC.1 (div_pos ar.1 (by positivity))
 have ag:r₀≤z328 C α hα:=min_le_left _ _;have hr₀_ε₁:r₀≤C.fε := le_trans ag aC.2.1
 have hα_maps:∀ v∈ball (0:C.fA) r₀,
  α v∈ball (0:C.fA) (z328 C α.symm hαs):=fun v hv=>by
  rw[mem_ball,dZR]
  have aR:‖v‖<z328 C α.symm hαs/(‖αL‖+1) :=
   lTL (by rwa[mem_ball,dZR] at hv) (min_le_right _ _)
  have h1:=(lt_div_iff₀ (show 0<‖αL‖+1 by positivity)).mp aR
  have h2:‖α v‖≤‖αL‖*‖v‖:=αL.le_opNorm v;nlinarith [nNN v]
 let U₀:Set G:=C.fE '' ball 0 r₀
 obtain⟨N,aD,hN⟩:=z312 (C.fEO r₀ af hr₀_ε₁)
  ⟨0,mBS af,z321 C⟩ hγ
 have ai:(0:ℝ)<N:=Nat.cast_pos.mpr aD
 have hstep_γα : ∀ s∈Icc (0:ℝ) 1,∀ t∈Icc (0:ℝ) 1,
  |s - t|≤1/(N:ℝ)→γα t=γα s*z32c C α (γ s) (γ t):=by
  intro s q t z aj;rcases hN s q t z aj with⟨v,hv,aa⟩;let η₁:ℝ → G:=fun u=>γ (u*s)
  let η₂:ℝ → G:=fun u=>C.f1P v u
  have hη₁:ContinuousOn η₁ (Icc 0 1) :=
   hγ.comp (continuous_id.mul cCt).continuousOn
    (fun u e=>⟨mNN e.1 q.1,mul_le_one₀ e.2 q.1 q.2⟩)
  have hη₂:ContinuousOn η₂ (Icc 0 1):=(C.fIO v).1.continuousOn
  have aE:z32b C α hα (z327 η₁ η₂)=γα s*z32c C α (γ s) (γ t):=by
   rw[z31c C hα hη₁ hη₂ (C.fIO v).2.1];congr 1;have h1:=z31a C hα v 1;simp only[mul_one] at h1
   rw[h1,← C.fED];dsimp only[z32c];rw[← aa,C.fLE v (bSB hr₀_ε₁ hv)]
  rw[← aE]
  let H:ℝ → ℝ → G:=fun r u =>
   if u≤1/2 then γ ((r*(2*u)+(1 - r)*u)*s+(1 - r)*u*(t - s))
   else
    let a:=r*s+(1 - r)*(u*t);let b:=r*(2*u - 1)
    γ a*C.f1P v b
  let d:ℝ → G:=fun u=>(γ s)⁻¹*γ ((1 - u)*s+u*t)
  have ab:∀ u∈Icc (0:ℝ) 1,(1 - u)*s+u*t∈Icc (0:ℝ) 1 :=
   fun u e=>(convex_Icc (0:ℝ) 1) q z (by linarith [e.2]) e.1 (by ring)
  have i:ContinuousOn d (Icc 0 1):=continuousOn_const.mul
   (hγ.comp (((continuous_const.sub cId).mul cCt).add (continuous_id.mul cCt)).continuousOn ab)
  have ae:γα t=z32b C α hα (z327 η₁ d):=by
   let pw:ℝ → ℝ:=fun u => if u≤1/2 then (2*u)*s else (2 - 2*u)*s+(2*u - 1)*t
   have au:Continuous pw:=by
    have h1:Continuous (fun u:ℝ=>(2*u)*s) :=
     (continuous_const.mul cId).mul cCt
    have h2:Continuous (fun u:ℝ=>(2 - 2*u)*s+(2*u - 1)*t) :=
     ((continuous_const.sub (continuous_const.mul cId)).mul cCt).add
      (((continuous_const.mul cId).sub cCt).mul cCt)
    refine continuous_iff_continuousAt.mpr (fun u=>?_)
    rcases lt_trichotomy u (1/2) with hl | rfl | hg
    · exact h1.continuousAt.congr (eOM (gt_mem_nhds hl) (fun x (hx:x<1/2)=>(if_pos (lOL hx)).symm))
    · refine continuousAt_iff_continuous_left_right.mpr ⟨?_,?_⟩
      · exact h1.continuousWithinAt.congr (fun x hx => if_pos hx) (if_pos le_rfl)
      · exact h2.continuousWithinAt.congr (fun x (hx:1/2≤x)=>by
         by_cases he:x=1/2
         · subst he;dsimp only[pw];rw[if_pos le_rfl];ring
         · exact if_neg (not_le.mpr (lt_of_le_of_ne hx (Ne.symm he))))
         (by dsimp only[pw];rw[if_pos le_rfl];ring)
    · exact h2.continuousAt.congr (eOM (lt_mem_nhds hg)
       (fun x (hx:1/2<x)=>(if_neg (not_le.mpr hx)).symm))
   have aw:∀ u∈Icc (0:ℝ) 1,pw u∈Icc (0:ℝ) 1:=fun u e=>by
    dsimp only[pw]
    by_cases h:u≤1/2
    · rw[if_pos h];exact⟨mNN (by linarith [e.1]) q.1,
       mul_le_one₀ (by linarith) q.1 q.2⟩
    · rw[if_neg h];exact⟨by nlinarith [q.1,z.1,e.2],by nlinarith [q.2,z.2,e.2]⟩
   let H₁:ℝ → ℝ → G:=fun r u=>γ ((1 - r)*(u*t)+r*pw u)
   have ac:ContinuousOn (fun p:ℝ × ℝ=>H₁ p.1 p.2) (Icc 0 1×ˢIcc 0 1) :=
    hγ.comp (((continuous_const.sub cFs).mul (continuous_snd.mul cCt)).add
     (continuous_fst.mul (au.comp cSn))).continuousOn
     (fun p ⟨hr,e⟩=>(convex_Icc 0 1) ⟨mNN e.1 z.1,mul_le_one₀ e.2 z.1 z.2⟩ (aw p.2 e)
      (by linarith [hr.2]) hr.1 (by ring))
   have ak:=z314 C hα ac (g₁:=γ t)
    (fun r _ => by simp[H₁,pw,hγ0])
    (fun r _ => by
     dsimp only[H₁,pw];rw[if_neg (by norm_num:¬ (1:ℝ)≤1/2)]
     congr 1;ring)
   have ax:γα t=z32b C α hα (H₁ 0) :=
    z31d C hα (hγ.comp (continuous_id.mul cCt).continuousOn
     (fun u e=>⟨mNN e.1 z.1,mul_le_one₀ e.2 z.1 z.2⟩))
     (fun u _ => by simp[H₁])
   have ay:z32b C α hα (H₁ 1)=z32b C α hα (z327 η₁ d) :=
    z31d C hα (ac.comp (continuous_const.prodMk cId).continuousOn
     (fun u e=>⟨⟨zLO,le_rfl⟩,e⟩)) (fun u _ => by
     dsimp only[Function.comp_apply,H₁,pw,z327,η₁,d]
     by_cases h:u≤1/2
     · rw[if_pos h,if_pos h];simp only[sub_self,zero_mul,zero_add,one_mul]
     · rw[if_neg h,if_neg h];simp only[sub_self,zero_mul,zero_add,one_mul,
        mul_inv_cancel_left];congr 1;ring)
   rw[ax,ak,ay]
  have al:z32b C α hα d=z32b C α hα η₂:=by
   have j:∀ u∈Icc (0:ℝ) 1,d u∈C.W ∧
    C.fG (d u)∈ball (0:C.fA) r₀:=fun u e=>by
    have hd : |s - ((1 - u)*s+u*t)|≤1/(N:ℝ):=by
     have:s - ((1 - u)*s+u*t)=u*(s - t):=by ring
     rw[this,abs_mul,aNNg e.1];exact le_trans (mul_le_of_le_one_left (abs_nonneg _) e.2) aj
    rcases hN s q _ (ab u e) hd with⟨w,hw,aG⟩;have aH:=bSB hr₀_ε₁ hw;refine⟨C.W_eq▸⟨w,aH,aG⟩,?_⟩
    dsimp only[d];rw[← aG,C.fLE w aH];exact hw
   let H₂:ℝ → ℝ → G:=fun r u =>
    C.fE ((1 - r)•C.fG (d u)+r•(u•v))
   have ap:∀ p∈Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1,
    (1 - p.1)•C.fG (d p.2)+p.1•(p.2•v)∈ball (0:C.fA) C.fε:=by
    rintro⟨r,u⟩ ⟨hr,e⟩
    refine bSB hr₀_ε₁ ((convex_ball (0:C.fA) r₀)
     (j u e).2 ?_ (by linarith [hr.2]) hr.1 (by ring))
    rw[mem_ball,dZR,nSm,rNA,aNNg e.1]
    exact lLL (mul_le_of_le_one_left (nNN v) e.2) (by simpa using hv)
   have o:ContinuousOn (fun u=>C.fG (d u)) (Icc 0 1) :=
    C.fLCg.comp i (fun u e=>(j u e).1)
   have ad:ContinuousOn (fun p:ℝ × ℝ=>H₂ p.1 p.2) (Icc 0 1×ˢIcc 0 1) :=
    C.fEC.comp
     ((((continuous_const.sub cFs).continuousOn).smul
      (o.comp continuous_snd.continuousOn (fun _ h=>h.2))).add
      (continuous_fst.continuousOn.smul (continuous_snd.continuousOn.smul cOCt))) ap
   have az:C.fG (d 1)=v:=by
    have:d 1=(γ s)⁻¹*γ t:=by dsimp only[d];congr 2;ring
    rw[this,← aa,C.fLE v (bSB hr₀_ε₁ hv)]
   have ak:=z314 C hα ad (g₁:=C.fE v)
    (fun r _ => by simp[H₂,d,z324 C,z321 C])
    (fun r _ => by
     dsimp only[H₂];rw[az,one_smul,← add_smul];norm_num)
   have ax:z32b C α hα d=z32b C α hα (H₂ 0) :=
    z31d C hα i (fun u e=>by
     dsimp only[H₂];simp[(C.fEL _ (j u e).1).2])
   have ay:z32b C α hα (H₂ 1)=z32b C α hα η₂ :=
    z31d C hα (ad.comp (continuous_const.prodMk cId).continuousOn
     (fun u e=>⟨⟨zLO,le_rfl⟩,e⟩)) (fun u _ => by
     simp[H₂,η₂,C.fED,C.fOS])
   rw[ax,ak,ay]
  rw[ae,z31c C hα hη₁ i (by simp[d]),al,
   ← z31c C hα hη₁ hη₂ (C.fIO v).2.1]
 have hγα_cont:ContinuousOn γα (Icc 0 1):=by
  intro s q
  have o:ContinuousWithinAt (fun t=>C.fE (α (C.fG ((γ s)⁻¹*γ t))))
   (Icc 0 1) s:=by
   have aI:ContinuousWithinAt (fun t=>(γ s)⁻¹*γ t) (Icc 0 1) s :=
    continuousWithinAt_const.mul (hγ s q)
   have aJ:(γ s)⁻¹*γ s∈C.W:=by rw[inv_mul_cancel];exact C.one_mem_W
   have aK:CAt C.fG ((γ s)⁻¹*γ s) :=
    (C.fLCg _ aJ).continuousAt (C.isOpen_W.mem_nhds aJ)
   have aL:α (C.fG ((γ s)⁻¹*γ s))∈ball (0:C.fA) C.fε:=by
    simp[z324 C,mBS C.fEp]
   have aM:CAt C.fE (α (C.fG ((γ s)⁻¹*γ s))) :=
    (C.fEC _ aL).continuousAt (Metric.isOpen_ball.mem_nhds aL)
   have aN:CAt (fun g:G=>C.fE (αL (C.fG g))) ((γ s)⁻¹*γ s) :=
    ContinuousAt.comp (g:=C.fE) aM
     (ContinuousAt.comp (g:=αL) αL.continuous.continuousAt aK)
   exact ContinuousAt.comp_continuousWithinAt (g:=fun g:G=>C.fE (αL (C.fG g))) aN aI
  have aq:ContinuousWithinAt (fun t=>γα s*z32c C α (γ s) (γ t)) (Icc 0 1) s :=
   continuousWithinAt_const.mul o
  exact aq.congr_of_eventuallyEq (by
   filter_upwards[self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (bMN s (div_pos one_pos ai))] with t z htb
   exact hstep_γα s q t z (lOL
    (by rw[abs_sub_comm];simpa[Real.dist_eq] using htb)))
   (by dsimp only[γα];rw[z322 C,mul_one])
 have hγα0:γα 0=1:=by
  dsimp only[γα];simpa[hγ0] using z31e C hα 1
 have hγα1:γα 1=z32b C α hα γ:=by
  change z32b C α hα (fun u=>γ (u*1))=_;simp only[mul_one]
 have am:z32d C α.symm hαs γα N:=⟨aD,fun s q t z aj=>by
  rw[show (γα s)⁻¹*γα t=z32c C α (γ s) (γ t) by
   rw[hstep_γα s q t z aj,inv_mul_cancel_left]]
  rcases hN s q t z aj with⟨v,hv,aa⟩;refine⟨α v,hα_maps v hv,?_⟩;dsimp only[z32c]
  rw[← aa,C.fLE v (bSB hr₀_ε₁ hv)]⟩
 refine⟨hγα_cont,hγα0,hγα1,?_⟩
 rw[z316 C hαs am]
 have hp:∀ k≤N,z329 C α.symm γα N k=γ ((k:ℝ)/(N:ℝ)):=by
  intro k
  induction k with
  | zero => intro _;simp[z329,hγ0]
  | succ k ih =>
   intro aA
   have h1:(k:ℝ)/(N:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one ai).mpr (Nat.cast_le.mpr (nLS aA))⟩
   have h2:((k+1:ℕ):ℝ)/(N:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one ai).mpr (Nat.cast_le.mpr aA)⟩
   have hd : |(k:ℝ)/(N:ℝ) - ((k+1:ℕ):ℝ)/(N:ℝ)|≤1/(N:ℝ):=by
    have:((k+1:ℕ):ℝ)/(N:ℝ) - (k:ℝ)/(N:ℝ)=1/(N:ℝ):=by
     push_cast;ring
    rw[abs_sub_comm,this,aPs (div_pos one_pos ai)]
   rcases hN _ h1 _ h2 hd with⟨v,hv,aa⟩
   have aO:(γα (k/N))⁻¹*γα (((k+1:ℕ):ℝ)/N)=C.fE (α v):=by
    rw[hstep_γα _ h1 _ h2 hd,inv_mul_cancel_left];dsimp only[z32c];rw[← aa,C.fLE v (bSB hr₀_ε₁ hv)]
   have hαv_ε₁:α v∈ball (0:C.fA) C.fε :=
    bSB ar.2.1 (hα_maps v hv)
   rw[z329,ih (nLS aA)];dsimp only[z32c]
   rw[aO,C.fLE (α v) hαv_ε₁,α.symm_apply_apply,aa,mul_inv_cancel_left]
 simpa[div_self (nOG ai)] using hp N le_rfl
omit [T2Space G] in
private lemma z38 {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α) {L:SGp G}{sub:SMd ℝ C.fA}{ε_L:ℝ}
 (hε_L:0<ε_L) (hε_L1:ε_L≤C.fε)
 (e:∀ v∈ball (0:C.fA) ε_L,C.fE v ∈ L↔v∈sub)
 (d:∀ v∈sub,C.fE v ∈ L)
 (hα_sub:∀ v∈sub,α v∈sub)
 {γ : ℝ → G}(hγ : ContinuousOn γ (Icc 0 1)) (hγL:∀ t∈Icc (0:ℝ) 1,γ t ∈ L) :
 z32b C α hα γ ∈ L:=by
 let r:=min (z328 C α hα) ε_L;have hr:0<r := lt_min (z317 C α hα).choose_spec.1 hε_L
 have z:r≤C.fε := le_trans (min_le_right _ _) hε_L1
 obtain⟨N,aa,hN⟩:=z312 (C.fEO r hr z)
  ⟨0,mBS hr,z321 C⟩ hγ
 have p:z32d C α hα γ N:=⟨aa,fun s hs t ht ac=>by
  rcases hN s hs t ht ac with⟨v,hv,i⟩
  exact⟨v,bSB (min_le_left _ _) hv,i⟩⟩
 rw[z316 C hα p];have q:(0:ℝ)<N:=Nat.cast_pos.mpr aa
 have hp:∀ k≤N,z329 C α γ N k ∈ L:=by
  intro k
  induction k with
  | zero => intro _;exact L.one_mem
  | succ k ih =>
   intro u
   have h1:(k:ℝ)/(N:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one q).mpr (Nat.cast_le.mpr (nLS u))⟩
   have h2:((k+1:ℕ):ℝ)/(N:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one q).mpr (Nat.cast_le.mpr u)⟩
   have hd : |(k:ℝ)/(N:ℝ) - ((k+1:ℕ):ℝ)/(N:ℝ)|≤1/(N:ℝ):=by
    have:((k+1:ℕ):ℝ)/(N:ℝ) - (k:ℝ)/(N:ℝ)=1/(N:ℝ):=by
     push_cast;ring
    rw[abs_sub_comm,this,aPs (div_pos one_pos q)]
   rcases hN _ h1 _ h2 hd with⟨v,hv,i⟩
   have j:C.fE v ∈ L := i.symm ▸ L.mul_mem (L.inv_mem (hγL _ h1)) (hγL _ h2)
   have o:v∈sub:=(e v (bSB (min_le_right _ _) hv)).mp j;rw[z329];refine L.mul_mem (ih (nLS u)) ?_
   dsimp only[z32c];rw[← i,C.fLE v (bSB z hv)];exact d _ (hα_sub v o)
 exact hp N le_rfl
end Monodromy
private noncomputable def z32 {H Z:Type*} [Group H][TSp H][ITG H][LCS H]
 [SCT H][TSp Z][T2Space Z][BaireSpace Z]
 (f:H→Z) (q:Continuous f) (i:Bijective f)
 (k:H→Z→Z) (j:∀ a:H,Continuous (k a))
 (d:∀ a b:H,f (a*b)=k a (f b)) :
 H ≃ₜ Z:=by
 have r:∀ a:H,IsOpenMap (k a):=fun a U hU=>by
  have az:∀ z:Z,k a (k a⁻¹ z)=z:=fun z=>by
   rcases i.2 z with⟨b,rfl⟩;rw[← d,← d,mul_inv_cancel_left]
  have ap:k a '' U=k a⁻¹ ⁻¹' U:=by
   ext z;constructor
   · rintro⟨w,hw,rfl⟩
     rcases i.2 w with⟨b,rfl⟩;change k a⁻¹ (k a (f b))∈U;rwa[← d,← d,inv_mul_cancel_left]
   · intro hz;exact⟨k a⁻¹ z,hz,az z⟩
  rw[ap];exact hU.preimage (j a⁻¹)
 have ah:IsOpenMap f:=by
  intro O hO;rw[isOpen_iff_mem_nhds];rintro _ ⟨x₀,aq,rfl⟩
  have al:(1:H)∈(fun h=>x₀*h) ⁻¹' O:=by simpa using aq
  have ae:IsOpen ((fun h=>x₀*h) ⁻¹' O) :=
   hO.preimage (continuous_const.mul cId)
  have aD:((1:H),(1:H))∈{p:H × H | p.1⁻¹*p.2∈(fun h=>x₀*h) ⁻¹' O}:=by
   simpa using al
  rcases isOpen_prod_iff.mp
   (ae.preimage (continuous_fst.inv.mul cSn)) 1 1 aD with
   ⟨A,B,hA,hB,aE,aF,aG⟩
  rcases exists_compact_subset (hA.inter hB) ⟨aE,aF⟩ with⟨K,aH,aI,ai⟩
  have aJ:∀ an∈K,∀ aa∈K,x₀*(an⁻¹*aa)∈O :=
   fun an ar aa ab=>aG (mk_mem_prod (ai ar).1 (ai ab).2)
  have ad:(1:H) ∈ interior K:=aI
  obtain⟨S,au,ao⟩:=TopologicalSpace.isOpen_iUnion_countable
   (fun y:H=>(fun h=>y⁻¹*h) ⁻¹' interior K)
   (fun y => isOpen_interior.preimage (continuous_const.mul cId))
  have aA:S.Nonempty:=by
   have hm:(1:H)∈⋃ y:H,(fun h=>y⁻¹*h) ⁻¹' interior K :=
    Set.mem_iUnion.mpr ⟨1,by simpa using ad⟩
   rw[← ao] at hm;rcases Set.mem_iUnion₂.mp hm with⟨y,aK,_⟩;exact⟨y,aK⟩
  rcases au.exists_eq_range aA with⟨ym,aL⟩;let F:ℕ → Set Z:=fun m=>k (ym m) '' (f '' K)
  have aw:∀ m,IsClosed (F m):=fun m =>
   ((aH.image q).image (j (ym m))).isClosed
  have aj:(⋃ m,F m)=univ:=by
   ext z;simp only[mem_iUnion,Set.mem_univ,iff_true];rcases i.2 z with⟨h,rfl⟩
   have hm:h∈⋃ y:H,(fun a=>y⁻¹*a) ⁻¹' interior K :=
    Set.mem_iUnion.mpr ⟨h,by simpa using ad⟩
   rw[← ao,aL] at hm;rcases Set.mem_iUnion₂.mp hm with⟨_,⟨m,rfl⟩,aM⟩
   refine⟨m,f ((ym m)⁻¹*h),⟨_,interior_subset aM,rfl⟩,?_⟩
   rw[← d,mul_inv_cancel_left]
  have ak:∃ m,(interior (F m)).Nonempty:=by
   have _ : Nonempty Z:=⟨f 1⟩;rcases (dense_iUnion_interior_of_closed aw aj).nonempty with⟨z,hz⟩
   rcases Set.mem_iUnion.mp hz with⟨m,hm⟩;exact⟨m,z,hm⟩
  rcases ak with⟨m,z,hz⟩;have ax:z∈F m := interior_subset hz;rcases ax with⟨w,⟨o,ay,rfl⟩,rfl⟩
  have af:f '' K∈nhds (f o):=by
   have aB:k (ym m) ⁻¹' (F m)∈nhds (f o) :=
    (j (ym m)).continuousAt (mem_interior_iff_mem_nhds.mp hz)
   refine mem_of_superset aB (fun u hu=>?_)
   rcases hu with⟨v,hv,aC⟩;rcases i.2 u with⟨bu,rfl⟩;rcases i.2 v with⟨bv,rfl⟩;rw[← d,← d] at aC
   have:=mul_left_cancel (i.1 aC);exact this▸hv
  have ac:IsOpen (k (x₀*o⁻¹) '' interior (f '' K)) :=
   r (x₀*o⁻¹) _ isOpen_interior
  have ag:f x₀∈k (x₀*o⁻¹) '' interior (f '' K):=by
   refine⟨f o,mem_interior_iff_mem_nhds.mpr af,?_⟩
   rw[← d,mul_assoc,inv_mul_cancel,mul_one]
  refine mem_of_superset (ac.mem_nhds ag) ?_
  rintro _ ⟨_,hu,rfl⟩;rcases interior_subset hu with⟨aa,ab,rfl⟩;rw[← d,mul_assoc]
  exact⟨x₀*(o⁻¹*aa),aJ o ay aa ab,rfl⟩
 let e:H ≃ Z:=Equiv.ofBijective f i
 exact
  { toEquiv:=e
    continuous_toFun:=q
    continuous_invFun:=continuous_def.mpr (fun U hU=>by
     have ap:e.invFun ⁻¹' U=f '' U:=by
      change e.symm ⁻¹' U=f '' U;ext z;constructor
      · intro hz;exact⟨e.symm z,hz,e.apply_symm_apply z⟩
      · rintro⟨x,hx,rfl⟩;change e.symm (e x)∈U;rwa[e.symm_apply_apply]
     rw[ap];exact ah U hU) }
private lemma z31 {M G:Type*}[TSp M][SCS M] [Group G][TSp G][ITG G][T2Space G]
 {J:Type}[NACG J][NSR J]
 {D:N3.SLG G J}(C:N3.CLD D)
 (k:G→M→M) (af:Continuous (fun q:G × M=>k q.1 q.2))
 (o:∀ x,k 1 x=x)
 (i:∀ a b x,k (a*b) x=k a (k b x))
 (d:M) (G₀:SGp G) (ay:∀ x:M,∃ h∈G₀,k h d=x)
 {V_σ : Set M}(aR:IsOpen V_σ) (aS:d∈V_σ)
 {ao:M→G}(aE:ContinuousOn ao V_σ) (_hsec_p₀:ao d=1)
 (aT:∀ x∈V_σ,k (ao x) d=x)
 {L:SGp G}(aH:∀ h:G,h ∈ L↔k h d=d)
 {sub:SMd ℝ C.fA}{ε_L:ℝ}(hε_L:0<ε_L) (hε_L1:ε_L≤C.fε)
 (aI:∀ v∈ball (0:C.fA) ε_L,C.fE v ∈ L↔v∈sub)
 (av:∀ v∈sub,C.fE v ∈ L)
 {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α) (hα_sub:∀ v∈sub,α v∈sub)
 {γ : ℝ → G}(hγ : ContinuousOn γ (Icc 0 1)) (hγ0:γ 0=1) (hγ1:k (γ 1) d=d) :
 z32b C α hα γ ∈ L:=by
 let β : Path d d :=
  { toContinuousMap :=
     { toFun:=fun t:unitInterval=>k (γ t.1) d
       continuous_toFun:=af.comp
        ((hγ.comp_continuous cSV (fun t=>t.2)).prodMk cCt) }
    source':=by change k (γ 0) d=d;rw[hγ0,o]
    target':=hγ1 }
 have bx:Path.Homotopic β (Path.refl d) :=
  SimplyConnectedSpace.paths_homotopic β (Path.refl d)
 rcases bx with⟨F⟩
 let Hm:ℝ → ℝ → M:=fun s t =>
  F (Set.projIcc (0:ℝ) 1 zLO s,Set.projIcc (0:ℝ) 1 zLO t)
 have ak:Continuous (fun p:ℝ × ℝ=>Hm p.1 p.2) :=
  F.continuous.comp ((continuous_projIcc.comp cFs).prodMk (continuous_projIcc.comp cSn))
 have r:∀(u:ℝ) (hu:u∈Icc (0:ℝ) 1),
  Set.projIcc (0:ℝ) 1 zLO u=⟨u,hu⟩ :=
  fun u hu => Set.projIcc_of_mem zLO hu
 have a4:∀ s∈Icc (0:ℝ) 1,Hm s 0=d:=fun s hs=>by
  change F.toFun (Set.projIcc 0 1 zLO s,Set.projIcc 0 1 zLO 0)=d;rw[r s hs,r 0 ⟨le_rfl,zLO⟩]
  exact(F.prop' ⟨s,hs⟩ 0 (by simp)).trans β.source
 have aJ:∀ s∈Icc (0:ℝ) 1,Hm s 1=d:=fun s hs=>by
  change F.toFun (Set.projIcc 0 1 zLO s,Set.projIcc 0 1 zLO 1)=d;rw[r s hs,r 1 ⟨zLO,le_rfl⟩]
  exact(F.prop' ⟨s,hs⟩ 1 (by simp)).trans β.target
 have a5:∀ t∈Icc (0:ℝ) 1,Hm 0 t=k (γ t) d:=fun t ht=>by
  change F.toFun (Set.projIcc (0:ℝ) 1 zLO 0,Set.projIcc (0:ℝ) 1 zLO t)=_
  rw[r 0 ⟨le_rfl,zLO⟩,r t ht];exact F.map_zero_left ⟨t,ht⟩
 have a6:∀ t∈Icc (0:ℝ) 1,Hm 1 t=d:=fun t ht=>by
  change F.toFun (Set.projIcc (0:ℝ) 1 zLO 1,Set.projIcc (0:ℝ) 1 zLO t)=_
  rw[r 1 ⟨zLO,le_rfl⟩,r t ht];exact F.map_one_left ⟨t,ht⟩
 have a7:∀ x:M,∃(Ux:Set M) (Δx:M→M→G),
  IsOpen Ux∧x∈Ux ∧
  ContinuousOn (fun q:M × M=>Δx q.1 q.2) (Ux×ˢUx) ∧
  (∀ y∈Ux,Δx y y=1) ∧
  (∀ ac∈Ux,∀ ah∈Ux,∀ g:G,k g d=ac→k (Δx ac ah*g) d=ah):=by
  intro x;rcases ay x with⟨gx,_,bI⟩;let Ux:Set M:=(fun y=>k gx⁻¹ y) ⁻¹' V_σ
  have al:IsOpen Ux :=
   aR.preimage (af.comp (continuous_const.prodMk cId))
  have aF:x∈Ux:=by
   show k gx⁻¹ x∈V_σ;rw[← bI,← i,inv_mul_cancel,o];exact aS
  let τx:M→G:=fun y=>gx*ao (k gx⁻¹ y)
  have hτ_c:ContinuousOn τx Ux:=continuousOn_const.mul
   (aE.comp (af.comp (continuous_const.prodMk cId)).continuousOn (fun _ h=>h))
  have hτ_eq:∀ y∈Ux,k (τx y) d=y:=fun y hy=>by
   dsimp only[τx];rw[i,aT _ hy,← i,mul_inv_cancel,o]
  let Δx:M→M→G:=fun ac ah=>τx ah*(τx ac)⁻¹
  refine⟨Ux,Δx,al,aF,(hτ_c.comp continuous_snd.continuousOn (fun _ h=>h.2)).mul
    ((hτ_c.comp continuous_fst.continuousOn (fun _ h=>h.1)).inv),
   fun y _ => mul_inv_cancel _,fun ac bj ah bk g hg=>?_⟩
  dsimp only[Δx]
  have bA:k (τx ac)⁻¹ ac=d:=by
   have h1:=congrArg (k (τx ac)⁻¹) (hτ_eq ac bj).symm;rwa[← i,inv_mul_cancel,o] at h1
  calc
   k (τx ah*(τx ac)⁻¹*g) d=k (τx ah) (k (τx ac)⁻¹ (k g d)):=by
    rw[i,i]
   _ = ah:=by rw[hg,bA,hτ_eq ah bk]
 choose Ux Δx al aF hΔ_cont hΔ_diag hΔ_act using a7
 let S:Set ℝ:={s∈Icc (0:ℝ) 1 | ∃ η : ℝ → G,
  ContinuousOn η (Icc 0 1)∧η 0=1 ∧
  (∀ t∈Icc (0:ℝ) 1,k (η t) d=Hm s t) ∧
  (z32b C α hα η ∈ L↔z32b C α hα γ ∈ L)}
 have aU:∀ e∈Icc (0:ℝ) 1,∃ δ : ℝ,0<δ ∧
  ∀ z∈Icc (0:ℝ) 1,∀ ad∈Icc (0:ℝ) 1,
   |z - e| < δ → |ad - e| < δ → z ∈ S→ad ∈ S:=by
  intro e am
  have a8:∀ t:ℝ,∃ ε : ℝ,0<ε ∧
   ∀ s' t':ℝ,|s' - e| < ε → |t' - t| < ε → Hm s' t'∈Ux (Hm e t):=fun t=>by
   have bB:(fun p:ℝ × ℝ=>Hm p.1 p.2) ⁻¹' Ux (Hm e t)∈nhds (e,t) :=
    ((al (Hm e t)).preimage ak).mem_nhds (aF (Hm e t))
   rcases Metric.mem_nhds_iff.mp bB with⟨ε,hε,hεs⟩
   exact⟨ε,hε,fun s' t' aG a9=>hεs (show dist (s',t') (e,t)<ε by
    rw[Prod.dist_eq];exact max_lt (by simpa[Real.dist_eq] using aG)
     (by simpa[Real.dist_eq] using a9))⟩
  choose εt hεt hεt_in using a8
  rcases isCompact_Icc.elim_nhds_subcover (fun t=>ball t (εt t/2))
   (fun t _ => bMN t (hPs (hεt t))) with⟨pts,_,aw⟩
  have aA:pts.Nonempty:=by
   have hm:(0:ℝ)∈⋃ t∈pts,ball t (εt t/2) :=
    aw ⟨le_rfl,zLO⟩
   rcases Set.mem_iUnion₂.mp hm with⟨t,ht,_⟩;exact⟨t,ht⟩
  let δ : ℝ:=pts.inf' aA (fun t=>εt t/2)
  have hδ : 0<δ:=(Finset.lt_inf'_iff aA).mpr (fun t _ => hPs (hεt t))
  obtain⟨K,hK⟩:=exists_nat_gt (1/δ)
  have bJ:0<K:=Nat.pos_of_ne_zero (fun h0=>by
   simp[h0] at hK;linarith [div_pos one_pos hδ])
  have aV:(0:ℝ)<K:=Nat.cast_pos.mpr bJ;have bK:1/(K:ℝ)<δ:=(div_lt_comm₀ hδ aV).mp hK
  have ba:∀ j:ℕ,j<K→∃ xj:M,
   ∀ s':ℝ,|s' - e| < δ → ∀ t'∈Icc ((j:ℝ)/K) (((j+1:ℕ):ℝ)/K),
    Hm s' t'∈Ux xj:=by
   intro j hj
   have bL:(j:ℝ)/(K:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one aV).mpr (Nat.cast_le.mpr (Nat.le_of_lt hj))⟩
   rcases Set.mem_iUnion₂.mp (aw bL) with⟨tp,bC,bM⟩
   refine⟨Hm e tp,fun s' aG t' a9=>hεt_in tp s' t' ?_ ?_⟩
   · exact lTL aG (le_trans (Finset.inf'_le _ bC) (lOL (hLS (hεt tp))))
   · have hδ_le:δ≤εt tp/2:=Finset.inf'_le _ bC
     have ca : |(j:ℝ)/(K:ℝ) - tp| < εt tp/2:=by simpa[Real.dist_eq] using bM
     have cc : |t' - (j:ℝ)/(K:ℝ)|≤1/(K:ℝ):=by
      rw[aNNg (by linarith [a9.1])]
      have:((j+1:ℕ):ℝ)/(K:ℝ) - (j:ℝ)/(K:ℝ)=1/(K:ℝ):=by
       push_cast;ring
      linarith [a9.2]
     have b2 : |t' - tp|≤|t' - (j:ℝ)/(K:ℝ)| + |(j:ℝ)/(K:ℝ) - tp|:=by
      simpa using abs_add_le (t' - (j:ℝ)/(K:ℝ)) ((j:ℝ)/(K:ℝ) - tp)
     linarith
  refine⟨δ,hδ,fun z bl ad aW ai bb bc=>?_⟩
  rcases bc.2 with⟨η₁,hη₁c,hη₁0,hη₁_act,hη₁_iff⟩;let su:ℝ → ℝ:=fun u=>(1 - u)*z+u*ad
  have aq:∀ u∈Icc (0:ℝ) 1,su u∈Icc (0:ℝ) 1∧|su u - e| < δ :=
   fun u hu=>⟨(convex_Icc 0 1) bl aW (by linarith [hu.2]) hu.1 (by ring),by
    have:su u - e=(1 - u)*(z - e)+u*(ad - e):=by dsimp only[su];ring
    rw[this];refine lLL (abs_add_le _ _) ?_;rw[abs_mul,abs_mul,aNNg (by linarith [hu.2]),aNNg hu.1]
    by_cases hu0:u=0
    · subst hu0;simpa using ai
    · have h1 : |(1 - u)*z+u*ad - e|≤(1 - u) * |z - e| + u * |ad - e|:=by
       rw[show (1 - u)*z+u*ad - e=(1 - u)*(z - e)+u*(ad - e) by ring]
       refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
       · rw[abs_mul,aNNg (by linarith [hu.2])]
       · rw[abs_mul,aNNg hu.1]
      have h2:(1 - u) * |z - e|≤(1 - u)*δ:=mLL (lOL ai) (by linarith [hu.2])
      have h3:u * |ad - e| < u*δ:=mul_lt_mul_of_pos_left bb (lt_of_le_of_ne hu.1 (Ne.symm hu0))
      linarith⟩
  have bd:∀ m:ℕ,m≤K→∃ Hlift:ℝ → ℝ → G,
   ContinuousOn (fun p:ℝ × ℝ=>Hlift p.1 p.2)
    (Icc 0 1×ˢIcc 0 ((m:ℝ)/(K:ℝ))) ∧
   (∀ t∈Icc (0:ℝ) ((m:ℝ)/K),Hlift 0 t=η₁ t) ∧
   (∀ u∈Icc (0:ℝ) 1,Hlift u 0=1) ∧
   (∀ u∈Icc (0:ℝ) 1,∀ t∈Icc (0:ℝ) ((m:ℝ)/K),
    k (Hlift u t) d=Hm (su u) t):=by
   intro m
   induction m with
   | zero =>
    intro _;refine⟨fun _ _ => 1,cOCt,fun t ht=>?_,fun _ _ => rfl,fun u hu t ht=>?_⟩
    · have bm:t=0 := le_antisymm (by simpa using ht.2) ht.1
      rw[bm,hη₁0]
    · have bm:t=0 := le_antisymm (by simpa using ht.2) ht.1
      rw[bm,o,a4 _ (aq u hu).1]
   | succ m ih =>
    intro bn;rcases ih (nLS bn) with⟨Hprev,aX,bh,bo,aB⟩
    rcases ba m (Nat.lt_of_succ_le bn) with⟨xm,aY⟩;let tm:ℝ:=(m:ℝ)/(K:ℝ)
    let au:ℝ:=((m+1:ℕ):ℝ)/(K:ℝ);have ae:0≤tm:=by positivity
    have ap:tm≤au:=div_le_div_of_nonneg_right
     (Nat.cast_le.mpr (Nat.le_succ m)) (lOL aV)
    have aC:au≤1:=(div_le_one aV).mpr (Nat.cast_le.mpr bn)
    let an:ℝ → ℝ → G:=fun u t=>Δx xm (Hm z t) (Hm (su u) t)*η₁ t
    let lm:ℝ → G:=fun u=>(an u tm)⁻¹*Hprev u tm
    let Hnext:ℝ → ℝ → G:=fun u t => if t≤tm then Hprev u t else an u t * lm u
    have aD:ContinuousOn (fun p:ℝ × ℝ=>an p.1 p.2)
     (Icc 0 1×ˢIcc tm au):=by
     have bp:ContinuousOn (fun p:ℝ × ℝ=>(Hm z p.2,Hm (su p.1) p.2))
      (Icc 0 1×ˢIcc tm au) :=
      ((ak.comp (continuous_const.prodMk cSn)).prodMk
       (ak.comp ((((continuous_const.sub cFs).mul cCt).add
        (continuous_fst.mul cCt)).prodMk cSn))).continuousOn
     refine(hΔ_cont xm |>.comp bp (fun p ⟨hu,ht⟩ =>
      ⟨aY z ai p.2 ht,aY (su p.1) (aq p.1 hu).2 p.2 ht⟩)).mul
      (hη₁c.comp continuous_snd.continuousOn (fun _ ⟨_,ht⟩=>⟨le_trans ae ht.1,le_trans ht.2 aC⟩))
    have bq:ContinuousOn lm (Icc 0 1) :=
     ((aD.comp (continuous_id.prodMk cCt).continuousOn (fun u hu=>⟨hu,le_rfl,ap⟩)).inv).mul
      (aX.comp (continuous_id.prodMk cCt).continuousOn (fun u hu=>⟨hu,ae,le_rfl⟩))
    have ax:ContinuousOn (fun p:ℝ × ℝ=>an p.1 p.2 * lm p.1)
     (Icc 0 1×ˢIcc tm au) :=
     aD.mul (bq.comp continuous_fst.continuousOn (fun _ h=>h.1))
    have aZ:∀ p:ℝ × ℝ,p.2=tm→an p.1 p.2 * lm p.1=Hprev p.1 p.2 :=
     fun p hp=>by rw[hp];dsimp only[lm];exact mul_inv_cancel_left _ _
    have bD:ContinuousOn (fun p:ℝ × ℝ=>Hnext p.1 p.2)
     (Icc 0 1×ˢIcc 0 au):=by
     rintro⟨u,t⟩ ⟨hu,ht⟩
     by_cases hlt:t<tm
     · refine((aX (u,t) ⟨hu,ht.1,lOL hlt⟩).congr
        (fun q hq => if_pos hq.2.2) (if_pos (lOL hlt))).mono_of_mem_nhdsWithin ?_
       have bN:{q:ℝ × ℝ | q.2<tm}∈nhds (u,t) :=
        ((isOpen_Iio (a:=tm)).preimage cSn).mem_nhds hlt
       filter_upwards[self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds bN] with q hq bO
       exact⟨hq.1,hq.2.1,lOL bO⟩
     · by_cases hgt:tm<t
       · refine(((ax (u,t) ⟨hu,lOL hgt,ht.2⟩).mono (fun q (hq:q.1∈Icc 0 1∧q.2∈Ioc tm au) =>
           ⟨hq.1,lOL hq.2.1,hq.2.2⟩)).congr
          (fun q hq => if_neg (not_le.mpr hq.2.1))
          (if_neg (not_le.mpr hgt))).mono_of_mem_nhdsWithin ?_
         exact Filter.inter_mem
          (mem_of_superset self_mem_nhdsWithin (fun q hq=>hq.1))
          (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds
            (((isOpen_Ioi (a:=tm)).preimage cSn).mem_nhds (show tm<t from hgt)))
           (mem_of_superset self_mem_nhdsWithin (fun q hq=>hq.2.2)))
       · have aO:t=tm := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
         have b3:IsClosed {q:ℝ × ℝ | q.2≤tm} := isClosed_le cSn cCt
         have b4:IsClosed {q:ℝ × ℝ | tm≤q.2} := isClosed_le cCt cSn
         rw[ContinuousWithinAt,Filter.tendsto_def];intro W hW
         have bP:ContinuousWithinAt (fun q:ℝ × ℝ=>Hnext q.1 q.2)
          (Icc 0 1×ˢIcc 0 tm) (u,t) :=
          (aX (u,t) ⟨hu,ht.1,le_of_eq aO⟩).congr
           (fun q hq => if_pos hq.2.2) (if_pos (le_of_eq aO))
         have bQ:=bP hW
         have bR:ContinuousWithinAt (fun q:ℝ × ℝ=>Hnext q.1 q.2)
          (Icc 0 1×ˢIcc tm au) (u,t) :=
          (ax (u,t) ⟨hu,le_of_eq aO.symm,aO▸ap⟩).congr
           (fun q hq=>by
            dsimp only[Hnext]
            by_cases he:q.2=tm
            · rw[if_pos (le_of_eq he),← aZ q he]
            · exact if_neg (not_le.mpr (lt_of_le_of_ne hq.2.1 (Ne.symm he))))
           (by dsimp only[Hnext];rw[if_pos (le_of_eq aO),← aZ (u,t) aO])
         have bS:=bR hW;rcases mem_nhdsWithin.mp bQ with⟨O₁,br,bs,bf⟩
         rcases mem_nhdsWithin.mp bS with⟨O₂,bt,bu,bg⟩
         refine mem_nhdsWithin.mpr ⟨O₁∩O₂,br.inter bt,⟨bs,bu⟩,?_⟩
         rintro q ⟨⟨bT,bU⟩,hqI⟩;rcases le_total q.2 tm with hle | hge
         · exact bf ⟨bT,hqI.1,hqI.2.1,hle⟩
         · exact bg ⟨bU,hqI.1,hge,hqI.2.2⟩
    have aL:∀ t∈Icc tm au,an 0 t=η₁ t:=fun t ht=>by
     have bE:su 0=z:=by simp[su]
     dsimp only[an];rw[bE,hΔ_diag xm _ (aY z ai t ht),one_mul]
    have bF:lm 0=1:=by
     dsimp only[lm];rw[aL tm ⟨le_rfl,ap⟩,bh tm ⟨ae,le_rfl⟩,inv_mul_cancel]
    have ar:∀ u∈Icc (0:ℝ) 1,∀ t∈Icc tm au,
     k (an u t) d=Hm (su u) t:=fun u hu t ht =>
     hΔ_act xm _ (aY z ai t ht) _ (aY (su u) (aq u hu).2 t ht) (η₁ t)
      (hη₁_act t ⟨le_trans ae ht.1,le_trans ht.2 aC⟩)
    have a0:∀ u∈Icc (0:ℝ) 1,k (lm u) d=d:=fun u hu=>by
     dsimp only[lm]
     rw[i,aB u hu tm ⟨ae,le_rfl⟩,← ar u hu tm ⟨le_rfl,ap⟩,← i,inv_mul_cancel,o]
    refine⟨Hnext,bD,fun t ht=>?_,fun u hu=>?_,fun u hu t ht=>?_⟩
    · dsimp only[Hnext]
      by_cases h:t≤tm
      · rw[if_pos h];exact bh t ⟨ht.1,h⟩
      · rw[if_neg h,aL t ⟨le_of_not_ge h,ht.2⟩,bF,mul_one]
    · dsimp only[Hnext];rw[if_pos ae];exact bo u hu
    · dsimp only[Hnext]
      by_cases h:t≤tm
      · rw[if_pos h];exact aB u hu t ⟨ht.1,h⟩
      · rw[if_neg h,i,a0 u hu,ar u hu t ⟨le_of_not_ge h,ht.2⟩]
  rcases bd K le_rfl with⟨Hlift,aM,bi,a1,aj⟩;rw[div_self (nOG aV)] at aM bi aj
  have bG:=z310 C hα aM a1;let ρ : ℝ → G:=fun u=>(Hlift 0 1)⁻¹*Hlift u 1
  have hρ_c:ContinuousOn ρ (Icc 0 1):=continuousOn_const.mul
   (aM.comp (continuous_id.prodMk cCt).continuousOn (fun u hu=>⟨hu,zLO,le_rfl⟩))
  have hρ_L:∀ u∈Icc (0:ℝ) 1,ρ u ∈ L:=fun u hu=>by
   rw[aH];dsimp only[ρ]
   have bV:k (Hlift 0 1) d=d:=by
    rw[aj 0 ⟨le_rfl,zLO⟩ 1 ⟨zLO,le_rfl⟩,aJ _ (aq 0 ⟨le_rfl,zLO⟩).1]
   have bW:k (Hlift u 1) d=d:=by
    rw[aj u hu 1 ⟨zLO,le_rfl⟩,aJ _ (aq u hu).1]
   have bv:k (Hlift 0 1)⁻¹ d=d:=by
    have:=congrArg (k (Hlift 0 1)⁻¹) bV.symm;rwa[← i,inv_mul_cancel,o] at this
   rw[i,bW,bv]
  have hρ_lift_L:z32b C α hα ρ ∈ L :=
   z38 C hα hε_L hε_L1 aI av hα_sub hρ_c hρ_L
  have bX:z32b C α hα (Hlift 0)=z32b C α hα η₁ :=
   (z31d C hα hη₁c (fun t ht=>(bi t ht).symm)).symm
  rw[bX] at bG;let η₂:ℝ → G:=Hlift 1
  have hη₂_c:ContinuousOn η₂ (Icc 0 1) :=
   aM.comp (continuous_const.prodMk cId).continuousOn
    (fun t ht=>⟨⟨zLO,le_rfl⟩,ht⟩)
  have bH:su 1=ad:=by simp[su]
  refine⟨aW,η₂,hη₂_c,a1 1 ⟨zLO,le_rfl⟩,fun t ht=>?_,?_⟩
  · have:=aj 1 ⟨zLO,le_rfl⟩ t ht;rwa[bH] at this
  · rw[← bG]
    exact(L.mul_mem_cancel_right hρ_lift_L).trans hη₁_iff
 have a2:IsOpen ((Subtype.val:Icc (0:ℝ) 1→ℝ) ⁻¹' S):=by
  rw[oIf];rintro⟨e,am⟩ hs₀S;rcases aU e am with⟨δ,hδ,hδp⟩;refine⟨δ,hδ,fun ⟨s',aG⟩ hdist=>?_⟩
  exact hδp e am s' aG (by simp[hδ]) (by simpa[Subtype.dist_eq,Real.dist_eq,abs_sub_comm] using
    hdist) hs₀S
 have aP:IsOpen ((Subtype.val:Icc (0:ℝ) 1→ℝ) ⁻¹' Sᶜ):=by
  rw[oIf];rintro⟨e,am⟩ hns₀;rcases aU e am with⟨δ,hδ,hδp⟩
  refine⟨δ,hδ,fun ⟨s',aG⟩ hdist hs'S=>hns₀ ?_⟩
  exact hδp s' aG e am (by simpa[Subtype.dist_eq,Real.dist_eq] using hdist) (by simp[hδ]) hs'S
 have bY:(0:ℝ) ∈ S :=
  ⟨⟨le_rfl,zLO⟩,γ,hγ,hγ0,fun t ht=>(a5 t ht).symm,Iff.rfl⟩
 have bZ:(1:ℝ) ∈ S:=by
  have a3:IsClopen ((Subtype.val:Icc (0:ℝ) 1→ℝ) ⁻¹' S) :=
   ⟨isOpen_compl_iff.mp aP,a2⟩
  have:IsPreconnected (univ:Set (Icc (0:ℝ) 1)) :=
   (isPreconnected_iff_preconnectedSpace.mp pIc).isPreconnected_univ
  have bw := isClopen_iff.mp a3;rcases bw with hempty | hfull
  · have:(⟨0,le_rfl,zLO⟩:Icc (0:ℝ) 1) ∈
     (∅ : Set (Icc (0:ℝ) 1)):=hempty▸bY
    exact False.elim this
  · have:(⟨1,zLO,le_rfl⟩:Icc (0:ℝ) 1) ∈
     Subtype.val ⁻¹' S:=hfull.symm ▸ Set.mem_univ _
    exact this
 rcases bZ.2 with⟨η,hηc,_,hη_act,hη_iff⟩
 exact hη_iff.mp (z38 C hα hε_L hε_L1 aI av hα_sub hηc
  (fun t ht=>(aH _).mpr ((hη_act t ht).trans (a6 t ht))))
private lemma z3a {n:ℕ}{E:Type*} [NACG E][NSR E][FD E] (br:E→E→E) (sub:SMd ℝ E) (ev:E→L[ℝ]Eu n)
 (g₀:Eu n→ₗ[ℝ]Eu n→ₗ[ℝ]ℝ)
 (al:∀ v:E,v∈sub↔ev v=0) :
 let d:=Module.finrank ℝ E;let N:=d*d+1
 let Adm:(E≃ₗ[ℝ]E)→Prop:=fun α =>
  (∀ v w:E,α (br v w)=br (α v) (α w)) ∧
  (∀ v∈sub,α v∈sub) ∧
  (∀ v w:E,g₀ (ev (α v)) (ev (α w))=g₀ (ev v) (ev w))
 (∀ v₁ v₂ w,br (v₁+v₂) w=br v₁ w+br v₂ w) →
 (∀(c:ℝ) v w,br (c•v) w=c•br v w) →
 (∀ v w₁ w₂,br v (w₁+w₂)=br v w₁+br v w₂) →
 (∀(c:ℝ) v w,br v (c•w)=c•br v w) →
 ∃(F:Finset (mP (Fin N) ℝ))
  (ab:(E≃ₗ[ℝ]E)→(Fin N→ℝ))
  (ae:(Fin N→ℝ)→(Fin N→ℝ)→(Fin N→ℝ)),
  (∀ α,Adm α → ab α∈{x:Fin N→ℝ | ∀ p∈F,mEv x p=0}) ∧
  (∀ α₁ α₂,ab α₁=ab α₂→α₁=α₂) ∧
  (∀ x∈{x:Fin N→ℝ | ∀ p∈F,mEv x p=0},∃ α : E≃ₗ[ℝ]E,Adm α∧ab α = x) ∧
  (∀(H:Type*)[TSp H](ρ : H→E≃ₗ[ℝ]E),
   (∀ v:E,Continuous (fun h=>ρ h v))→Continuous (fun h=>ab (ρ h))) ∧
  (∀ α,Continuous (ae (ab α))) ∧
  (∀ α β,ab (β.trans α)=ae (ab α) (ab β)):=by
 classical
 intro d N Adm hbr_al hbr_sl hbr_ar hbr_sr;let b:Module.Basis (Fin d) ℝ E:=Module.finBasis ℝ E
 let ax:Fin d→Fin d→Fin N:=fun i j=>Fin.castSucc (finProdFinEquiv (i,j))
 let e:Fin N:=Fin.last (d*d)
 let aa:(Fin N→ℝ)→Matrix (Fin d) (Fin d) ℝ:=fun x=>Matrix.of (fun i j=>x (ax i j))
 let af:Fin d→Fin d→mP (Fin N) ℝ:=fun i j=>mX (ax i j);let aJ:mP (Fin N) ℝ:=mX e
 let aw:mP (Fin N) ℝ:=(Matrix.of af).det*aJ - 1
 have an:∀ x:Fin N→ℝ,
  mEv x aw=(aa x).det*x e - 1:=fun x=>by
  simp only[aw,map_sub,map_mul,map_one,MvPolynomial.eval_X,aJ];congr 1
  have hd:=RingHom.map_det (mEv x) (Matrix.of af)
  have hm:(RingHom.mapMatrix (mEv x)) (Matrix.of af)=aa x:=by
   ext i j;simp[RingHom.mapMatrix_apply,Matrix.map_apply,af,aa]
  rw[hd,hm]
 let c:Fin d→Fin d→Fin d→ℝ:=fun j k l=>b.repr (br (b j) (b k)) l
 let aB:Fin d × Fin d × Fin d→mP (Fin N) ℝ:=fun ⟨j,k,i⟩ =>
  (∑ l:Fin d,mC (c j k l)*af i l) -
  (∑ p:Fin d,∑ q:Fin d,mC (c p q i)*(af p j*af q k))
 let dl:=Module.finrank ℝ sub;let bl:Module.Basis (Fin dl) ℝ sub:=Module.finBasis ℝ sub
 let ao:Fin dl × Fin n→mP (Fin N) ℝ:=fun ⟨r,a⟩ =>
  ∑ i:Fin d,mC ((ev (b i)).ofLp a) * (∑ j:Fin d,mC (b.repr (bl r).1 j)*af i j)
 let G:Fin d→Fin d→ℝ:=fun p q=>g₀ (ev (b p)) (ev (b q))
 let ap:Fin d × Fin d→mP (Fin N) ℝ:=fun ⟨j,k⟩ =>
  (∑ p:Fin d,∑ q:Fin d,mC (G p q)*(af p j*af q k)) -
  mC (G j k)
 let F:Finset (mP (Fin N) ℝ) :=
  {aw}∪Finset.univ.image aB∪Finset.univ.image ao∪Finset.univ.image ap
 let o:(E≃ₗ[ℝ]E)→Matrix (Fin d) (Fin d) ℝ :=
  fun α => LinearMap.toMatrix b b α.toLinearMap
 let ab:(E≃ₗ[ℝ]E)→(Fin N→ℝ):=fun α s =>
  Fin.lastCases ((o α).det)⁻¹ (fun t =>
   o α (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) s
 have ac:∀ α,aa (ab α)=o α:=fun α=>by
  ext i j;dsimp only[aa,ab,ax,Matrix.of_apply];rw[Fin.lastCases_castSucc,Equiv.symm_apply_apply]
 have ad:∀ α,ab α e=((o α).det)⁻¹:=fun α =>
  @Fin.lastCases_last (d*d) (fun _ => ℝ) ((o α).det)⁻¹
   (fun t=>o α (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
 let ae:(Fin N→ℝ)→(Fin N→ℝ)→(Fin N→ℝ):=fun x y s =>
  Fin.lastCases (x e*y e) (fun t =>
   (aa x*aa y) (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) s
 have aj:∀ x:Fin N→ℝ,(∀ p∈F,mEv x p=0) ↔
  (aa x).det*x e=1 ∧
  (let f:=Matrix.toLin b b (aa x)
   (∀ v w:E,f (br v w)=br (f v) (f w)) ∧
   (∀ v∈sub,f v∈sub) ∧
   (∀ v w:E,g₀ (ev (f v)) (ev (f w))=g₀ (ev v) (ev w))):=by
  intro x;let f:E→ₗ[ℝ]E:=Matrix.toLin b b (aa x)
  have aq:∀ j:Fin d,f (b j) = ∑ i:Fin d,aa x i j•b i :=
   fun j=>Matrix.toLin_self b b (aa x) j
  have ar:∀(v:E) (i:Fin d),
   b.repr (f v) i = ∑ j:Fin d,b.repr v j*aa x i j:=fun v i=>by
   conv_lhs=>rw[← b.sum_repr v,map_sum,map_sum]
   simp only[map_smul,aq,map_sum,Finsupp.coe_finsetSum,Finset.sum_apply,
    Finsupp.smul_apply,b.repr_self,smul_eq_mul,Finsupp.single_apply,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',fMUv,if_true]
  have aM:(∀ p∈F,mEv x p=0) ↔
   mEv x aw=0 ∧
   (∀ t,mEv x (aB t)=0) ∧
   (∀ t,mEv x (ao t)=0) ∧
   (∀ t,mEv x (ap t)=0):=by
   simp only[F,Finset.mem_union,Finset.mem_singleton,fMI,fMUv,true_and];constructor
   · intro h
     exact⟨h _ (Or.inl (Or.inl (Or.inl rfl))),fun t=>h _ (Or.inl (Or.inl (Or.inr ⟨t,rfl⟩))),
      fun t=>h _ (Or.inl (Or.inr ⟨t,rfl⟩)),
      fun t=>h _ (Or.inr ⟨t,rfl⟩)⟩
   · rintro⟨h1,h2,h3,h4⟩ p ((((rfl | ⟨t,rfl⟩) | ⟨t,rfl⟩)) | ⟨t,rfl⟩)
     · exact h1
     · exact h2 t
     · exact h3 t
     · exact h4 t
  rw[aM,an,sub_eq_zero]
  have aC:(∀ t,mEv x (aB t)=0) ↔
   ∀ v w:E,f (br v w)=br (f v) (f w):=by
   have ag:∀ j k i:Fin d,mEv x (aB (j,k,i)) =
    b.repr (f (br (b j) (b k))) i - b.repr (br (f (b j)) (f (b k))) i:=by
    intro j k i;simp only[aB,map_sub,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,af]
    congr 1
    · exact(ar (br (b j) (b k)) i).symm
    · have aD:∀(u:E) (s:Fin d→ℝ),
       br u (∑ q:Fin d,s q•b q) = ∑ q:Fin d,s q•br u (b q):=fun u s=>by
       induction (Finset.univ:Finset (Fin d)) using Finset.induction_on with
       | empty =>
        rw[Finset.sum_empty,Finset.sum_empty]
        have h0:=hbr_sr 0 u 0;rw[zero_smul,zero_smul] at h0;exact h0
       | insert q s' hq ih =>
        rw[Finset.sum_insert hq,Finset.sum_insert hq,hbr_ar,hbr_sr,ih]
      have ay:∀(s:Fin d→ℝ) (u:E),
       br (∑ p:Fin d,s p•b p) u = ∑ p:Fin d,s p•br (b p) u:=fun s u=>by
       induction (Finset.univ:Finset (Fin d)) using Finset.induction_on with
       | empty =>
        rw[Finset.sum_empty,Finset.sum_empty]
        have h0:=hbr_sl 0 0 u;rw[zero_smul,zero_smul] at h0;exact h0
       | insert p s' hp ih =>
        rw[Finset.sum_insert hp,Finset.sum_insert hp,hbr_al,hbr_sl,ih]
      rw[aq j,aq k,ay]
      simp only[aD,map_sum,map_smul,Finsupp.coe_finsetSum,Finset.sum_apply,
       Finsupp.smul_apply,smul_eq_mul]
      refine fSCg rfl (fun p _ => ?_)
      rw[Finset.mul_sum];exact fSCg rfl (fun q _ => by dsimp only[c,aa,Matrix.of_apply];ring)
   constructor
   · intro h v w
     have am:∀ j k:Fin d,f (br (b j) (b k))=br (f (b j)) (f (b k)):=fun j k =>
      b.repr.injective (Finsupp.ext (fun i=>sub_eq_zero.mp (ag j k i▸h (j,k,i))))
     let B₁:E→ₗ[ℝ]E→ₗ[ℝ]E :=
      { toFun:=fun u =>
         { toFun:=fun z=>f (br u z)
           map_add':=fun aP aQ=>by rw[hbr_ar,map_add]
           map_smul':=fun r z=>by dsimp;rw[hbr_sr,map_smul] }
        map_add':=fun aR aS => LinearMap.ext (fun z=>by dsimp;rw[hbr_al,map_add])
        map_smul':=fun r u => LinearMap.ext (fun z=>by dsimp;rw[hbr_sl,map_smul]) }
     let B₂:E→ₗ[ℝ]E→ₗ[ℝ]E :=
      { toFun:=fun u =>
         { toFun:=fun z=>br (f u) (f z)
           map_add':=fun aP aQ=>by rw[map_add,hbr_ar]
           map_smul':=fun r z=>by dsimp;rw[map_smul,hbr_sr] }
        map_add':=fun aR aS => LinearMap.ext (fun z=>by dsimp;rw[map_add,hbr_al])
        map_smul':=fun r u => LinearMap.ext (fun z=>by dsimp;rw[map_smul,hbr_sl]) }
     have aT:B₁=B₂:=b.ext (fun j=>b.ext (fun k=>am j k))
     exact congrArg (fun T:E→ₗ[ℝ]E=>T w) (congrArg (fun S:E→ₗ[ℝ]E→ₗ[ℝ]E => S v) aT)
   · intro h ⟨j,k,i⟩
     rw[ag j k i,h (b j) (b k),sub_self]
  have az:(∀ t,mEv x (ao t)=0)↔∀ v∈sub,f v∈sub:=by
   have ag:∀(r:Fin dl) (a:Fin n),
    mEv x (ao (r,a))=(ev (f (bl r).1)).ofLp a:=fun r a=>by
    simp only[ao,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,af]
    conv_rhs=>rw[← b.sum_repr (f (bl r).1),map_sum]
    simp only[map_smul,ar]
    change _ = (∑ i:Fin d,(∑ j:Fin d,b.repr (bl r).1 j*x (ax i j))•ev (b i)).ofLp a
    simp only[WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
    exact fSCg rfl (fun i _ => mul_comm _ _)
   constructor
   · intro h v hv
     have aX:∀ r:Fin dl,f (bl r).1∈sub:=fun r =>
      (al _).mpr (by ext a;exact(ag r a).symm.trans (h (r,a)))
     rw[show v=(⟨v,hv⟩:sub).1 from rfl,← bl.sum_repr ⟨v,hv⟩,Submodule.coe_sum,map_sum]
     refine Submodule.sum_mem sub (fun r _ => ?_)
     rw[Submodule.coe_smul_of_tower,map_smul];exact Submodule.smul_mem sub _ (aX r)
   · intro h ⟨r,a⟩
     rw[ag r a,(al _).mp (h _ (bl r).2)];rfl
  have aA:(∀ t,mEv x (ap t)=0) ↔
   ∀ v w:E,g₀ (ev (f v)) (ev (f w))=g₀ (ev v) (ev w):=by
   have ag:∀ j k:Fin d,mEv x (ap (j,k)) =
    g₀ (ev (f (b j))) (ev (f (b k))) - g₀ (ev (b j)) (ev (b k)):=fun j k=>by
    simp only[ap,map_sub,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,af];congr 1
    rw[aq j,aq k,map_sum,map_sum,map_sum,LinearMap.sum_apply];refine fSCg rfl (fun p _ => ?_)
    simp only[map_smul,LinearMap.smul_apply,smul_eq_mul,map_sum]
    exact fSCg rfl (fun q _ => by dsimp only[G,aa,Matrix.of_apply];ring)
   constructor
   · intro h v w
     have am:∀ j k:Fin d,g₀ (ev (f (b j))) (ev (f (b k))) =
      g₀ (ev (b j)) (ev (b k)):=fun j k=>sub_eq_zero.mp (ag j k▸h (j,k))
     let Q₁:E→ₗ[ℝ]E→ₗ[ℝ]ℝ :=
      (g₀.comp (ev.toLinearMap.comp f)).compl₂ (ev.toLinearMap.comp f)
     let Q₂:E→ₗ[ℝ]E→ₗ[ℝ]ℝ:=(g₀.comp ev.toLinearMap).compl₂ ev.toLinearMap
     have hQ:Q₁=Q₂:=b.ext (fun j=>b.ext (fun k=>am j k))
     exact congrArg (fun T:E→ₗ[ℝ]ℝ=>T w) (congrArg (fun S:E→ₗ[ℝ]E→ₗ[ℝ]ℝ => S v) hQ)
   · intro h ⟨j,k⟩
     rw[ag j k,h (b j) (b k),sub_self]
  rw[aC,az,aA]
 refine⟨F,ab,ae,?_,?_,?_,?_,?_,?_⟩
 · intro α hα
   refine(aj (ab α)).mpr ⟨?_,?_⟩
   · rw[ac,ad]
     have ak:(o α).det≠0:=by
      have hm:o α * o α.symm=1:=by
       dsimp only[o];rw[← LinearMap.toMatrix_comp];simp
      intro h0;have:=congrArg Matrix.det hm;simp[Matrix.det_mul,h0] at this
     exact mul_inv_cancel₀ ak
   · have aY:Matrix.toLin b b (aa (ab α))=α.toLinearMap:=by
      rw[ac];exact Matrix.toLin_toMatrix b b α.toLinearMap
     simpa[aY] using hα
 · intro α₁ α₂ heq
   have hm:o α₁=o α₂:=by rw[← ac,← ac,heq]
   have hl:α₁.toLinearMap=α₂.toLinearMap :=
    (LinearMap.toMatrix b b).injective hm
   exact LinearEquiv.ext (fun v=>congrArg (fun T:E→ₗ[ℝ]E=>T v) hl)
 · intro x hx
   rcases (aj x).mp hx with⟨au,aN,aF,aG⟩
   have aO:(aa x).det≠0:=fun h0=>by rw[h0,zero_mul] at au;norm_num at au
   let α : E≃ₗ[ℝ]E:=Matrix.toLin b b (aa x) |>.equivOfDetNeZero
    (by simpa[LinearMap.det_toLin b] using aO)
   have hα_lin:α.toLinearMap=Matrix.toLin b b (aa x):=rfl
   have hα_mat:o α = aa x:=by
    dsimp only[o];rw[hα_lin,LinearMap.toMatrix_toLin]
   refine⟨α,⟨aN,aF,aG⟩,funext (fun s=>?_)⟩
   refine Fin.lastCases ?_ (fun t=>?_) s
   · rw[ad,hα_mat];exact inv_eq_of_mul_eq_one_right au
   · dsimp only[ab];rw[Fin.lastCases_castSucc,hα_mat]
     dsimp only[aa,ax,Matrix.of_apply];rw[Equiv.apply_symm_apply]
 · intro H _ ρ hρ
   refine continuous_pi (fun s=>Fin.lastCases ?_ (fun t=>?_) s)
   · have aH:∀ i j:Fin d,Continuous (fun h:H=>o (ρ h) i j):=fun i j=>by
      let ci:E→L[ℝ]ℝ:=(b.coord i).toContinuousLinearMap
      have aZ:(fun h:H=>o (ρ h) i j)=fun h=>ci (ρ h (b j)):=funext (fun h =>
       LinearMap.toMatrix_apply b b (ρ h).toLinearMap i j)
      rw[aZ];exact ci.continuous.comp (hρ (b j))
     have aI:Continuous (fun h:H=>(o (ρ h)).det):=by
      simp only[Matrix.det_apply']
      exact continuous_finsetSum _ (fun σ _ => continuous_const.mul
       (continuous_finsetProd _ (fun i _ => aH (σ i) i)))
     have ak:∀ h:H,(o (ρ h)).det≠0:=fun h=>by
      have hm:o (ρ h)*o (ρ h).symm=1:=by
       dsimp only[o];rw[← LinearMap.toMatrix_comp];simp
      intro h0;have:=congrArg Matrix.det hm;simp[Matrix.det_mul,h0] at this
     have av:(fun h:H=>ab (ρ h) e)=fun h=>((o (ρ h)).det)⁻¹:=funext (fun h=>ad (ρ h))
     change Continuous (fun h:H=>ab (ρ h) e);rw[av];exact Continuous.inv₀ aI ak
   · let p:=finProdFinEquiv.symm t
     let ci:E→L[ℝ]ℝ:=(b.coord p.1).toContinuousLinearMap
     have av:(fun h:H=>ab (ρ h) t.castSucc)=fun h=>ci (ρ h (b p.2)):=funext (fun h=>by
      dsimp only[ab];rw[Fin.lastCases_castSucc]
      exact LinearMap.toMatrix_apply b b (ρ h).toLinearMap p.1 p.2)
     change Continuous (fun h:H=>ab (ρ h) t.castSucc);rw[av];exact ci.continuous.comp (hρ (b p.2))
 · intro α
   refine continuous_pi (fun s=>Fin.lastCases ?_ (fun t=>?_) s)
   · have av:(fun y:Fin N→ℝ=>ae (ab α) y e) =
      fun y=>ab α e*y e:=funext (fun _ => by
      dsimp only[ae,e];rw[Fin.lastCases_last])
     change Continuous (fun y:Fin N→ℝ=>ae (ab α) y e);rw[av]
     exact continuous_const.mul (continuous_apply e)
   · let p:=finProdFinEquiv.symm t
     have av:(fun y:Fin N→ℝ=>ae (ab α) y t.castSucc) =
      fun y=>∑ k:Fin d,o α p.1 k*y (ax k p.2):=funext (fun y=>by
      dsimp only[ae];rw[Fin.lastCases_castSucc,ac,Matrix.mul_apply];rfl)
     change Continuous (fun y:Fin N→ℝ=>ae (ab α) y t.castSucc);rw[av]
     exact continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_apply _))
 · intro α β
   have aV:o (β.trans α)=o α * o β :=
    LinearMap.toMatrix_comp b b b α.toLinearMap β.toLinearMap
   ext s;refine Fin.lastCases ?_ (fun t=>?_) s
   · change ab (β.trans α) e=ae (ab α) (ab β) e
     rw[ad,aV,Matrix.det_mul,mul_inv_rev,mul_comm];dsimp only[ae,e];rw[Fin.lastCases_last,ad,ad]
   · dsimp only[ab,ae];rw[Fin.lastCases_castSucc,Fin.lastCases_castSucc,aV,ac,ac]
private lemma z3e {n:ℕ}{M:Type u} [TSp M][T2Space M][SCT M] [ChartedSpace (Eu n) M][CSp M]
 {G:Type u}[Group G][TSp G][ITG G][T2Space G]
 [SCT G][LCS G]
 {J:Type}[NACG J][NSR J]
 {D:N3.SLG G J}(C:N3.CLD D)
 (d:G→M→M) (o:Continuous (fun q:G × M=>d q.1 q.2))
 (j:∀ x,d 1 x=x)
 (e:∀ a b x,d (a*b) x=d a (d b x))
 (ag:∀ x y:M,∃ φ : G,d φ x=y) (ad:M) :
 let G₀:SGp G := Subgroup.closure (C.fE '' ball 0 (C.fε / 2))
 IsOpen (G₀:Set G) ∧
 (∀(v:C.fA) (t:ℝ),C.f1P v t∈G₀) ∧
 (∀ g∈G₀,∃ γ : ℝ → G,ContinuousOn γ (Icc 0 1) ∧ (∀ t∈Icc (0:ℝ) 1,γ t∈G₀)∧γ 0=1∧γ 1=g) ∧
 (∀(φ : G){g:G},g∈G₀→φ * g*φ⁻¹∈G₀) ∧
 (∀ x:M,∃ h∈G₀,d h ad=x):=by
 intro G₀;let S:Set G:=C.fE '' ball 0 (C.fε / 2);have hε2:0<C.fε / 2:=hPs C.fEp
 have aw:IsOpen S:=C.fEO (C.fε / 2) hε2 (half_le_self (lOL C.fEp))
 have p:IsOpen (G₀:Set G):=by
  rw[isOpen_iff_mem_nhds];intro g hg;have a4:Continuous (fun x:G=>g*x):=continuous_const.mul cId
  have an:IsOpen ((fun x:G=>g*x) '' S) :=
   (Homeomorph.mulLeft g).isOpenMap S aw
  have aG:g∈(fun x:G=>g*x) '' S :=
   ⟨1,⟨0,mBS hε2,z321 C⟩,mul_one g⟩
  refine mem_of_superset (an.mem_nhds aG) ?_
  rintro _ ⟨s,hs,rfl⟩;exact G₀.mul_mem hg (Subgroup.subset_closure hs)
 have r:∀(v:C.fA) (t:ℝ),C.f1P v t∈G₀:=fun v t=>by
  obtain⟨N,hN⟩:=exists_nat_gt (|t| * ‖v‖/(C.fε / 2));let m:ℕ:=N+1;have af:(0:ℝ)<m:=by positivity
  have aW:(t/m)•v∈ball (0:C.fA) (C.fε / 2):=by
   rw[mem_ball,dZR,nSm,rNA,abs_div,aPs af,div_mul_eq_mul_div,div_lt_iff₀ af]
   have aX:(N:ℝ)<(m:ℝ):=by exact_mod_cast Nat.lt_succ_self N
   have h1:=(div_lt_iff₀ hε2).mp (lt_trans hN aX);linarith [mul_comm (C.fε / 2) (m:ℝ)]
  have aH:C.f1P v (t/m)∈G₀:=by
   have ao:C.f1P v (t/m)=C.fE ((t/m)•v):=by
    rw[C.fED,C.fOS,mul_one]
   rw[ao];exact Subgroup.subset_closure ⟨(t/m)•v,aW,rfl⟩
  have aO:∀ k:ℕ,C.f1P v ((k:ℝ)*(t/m))∈G₀:=fun k=>by
   induction k with
   | zero=>simp[(C.fIO v).2.1,G₀.one_mem]
   | succ k ih =>
    have aP:((k+1:ℕ):ℝ)*(t/m)=(k:ℝ)*(t/m)+t/m:=by
     push_cast;ring
    rw[aP,(C.fIO v).2.2.1];exact G₀.mul_mem ih aH
  have aY:(m:ℝ)*(t/m)=t:=mul_div_cancel₀ t (nOG af);simpa[aY] using aO m
 have aI:∀ g∈G₀,∃ γ : ℝ → G,ContinuousOn γ (Icc 0 1) ∧
  (∀ t∈Icc (0:ℝ) 1,γ t∈G₀)∧γ 0=1∧γ 1=g:=by
  let P:SGp G :=
   { carrier:={g:G | ∃ γ : ℝ → G,ContinuousOn γ (Icc 0 1) ∧
      (∀ t∈Icc (0:ℝ) 1,γ t∈G₀)∧γ 0=1∧γ 1=g}
     one_mem':=⟨fun _ => 1,cOCt,fun _ _ => G₀.one_mem,rfl,rfl⟩
     mul_mem':=fun {a b} ⟨γ₁,hc₁,hm₁,h0₁,h1₁⟩ ⟨γ₂,hc₂,hm₂,h0₂,h1₂⟩=>by
      refine⟨z327 γ₁ γ₂,z3d hc₁ hc₂ h0₂,
       fun t ht=>?_,by simp[z327,h0₁],by norm_num [z327,h1₁,h1₂]⟩
      dsimp only[z327];split_ifs with h
      · exact hm₁ (2*t) ⟨by linarith [ht.1],by linarith⟩
      · exact G₀.mul_mem (hm₁ 1 ⟨zLO,le_rfl⟩)
         (hm₂ (2*t - 1) ⟨by linarith,by linarith [ht.2]⟩)
     inv_mem':=fun {a} ⟨γ,hc,hm,h0,h1⟩=>by
      refine⟨fun t=>a⁻¹*γ (1 - t),
       continuousOn_const.mul (hc.comp (continuousOn_const.sub continuousOn_id)
        (fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩)),
       fun t ht=>G₀.mul_mem (G₀.inv_mem (h1▸hm 1 ⟨zLO,le_rfl⟩))
        (hm (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩),
       by simp[h1],by simp[h0]⟩ }
  have ax:G₀≤P:=(Subgroup.closure_le _).mpr (by
   rintro _ ⟨v,_,rfl⟩
   exact⟨fun t=>C.f1P v t,(C.fIO v).1.continuousOn,fun t _ => r v t,(C.fIO v).2.1,(C.fED v).symm⟩)
  exact fun g hg=>ax hg
 have ay:∀(φ : G){g:G},g∈G₀→φ * g*φ⁻¹∈G₀:=fun φ=>by
  let Q:SGp G :=
   { carrier:={g:G | φ * g*φ⁻¹∈G₀}
     one_mem':=by simp[G₀.one_mem]
     mul_mem':=fun {a b} ha hb=>by
      change φ * (a*b)*φ⁻¹∈G₀;rw[show φ * (a*b)*φ⁻¹=(φ * a*φ⁻¹)*(φ * b*φ⁻¹) by group]
      exact G₀.mul_mem ha hb
     inv_mem':=fun {a} ha=>by
      change φ * a⁻¹*φ⁻¹∈G₀;rw[show φ * a⁻¹*φ⁻¹=(φ * a*φ⁻¹)⁻¹ by group]
      exact G₀.inv_mem ha }
  have ax:G₀≤Q:=(Subgroup.closure_le _).mpr (by
   rintro _ ⟨v,_,rfl⟩;change φ * C.fE v*φ⁻¹∈G₀;rw[C.fED,C.fDC1]
   exact r (C.fDC φ v) 1)
  exact fun {g} hg=>ax hg
 obtain⟨K,z,az⟩:=z33 (X:=G)
 have aa:∀ y:M,IsOpen {x:M | ∃ h∈G₀,d h y=x}:=fun y=>by
  obtain⟨ah,aQ,ap⟩:∃ ah:ℕ,(interior ((fun φ : G=>d φ y) '' K ah)).Nonempty :=
   z36 (n:=n) ad _
    (fun m=>((z m).image (o.comp (continuous_id.prodMk cCt))).isClosed)
    (Set.eq_univ_of_forall (fun x=>by
     obtain⟨φ,rfl⟩:=ag y x;obtain⟨m,hm⟩ := Set.mem_iUnion.mp (az ▸ Set.mem_univ φ)
     exact Set.mem_iUnion.mpr ⟨m,φ,hm,rfl⟩))
  obtain⟨F,aA⟩:=(z ah).elim_finite_subcover
   (fun φ : G=>(fun h:G=>h*φ) '' (G₀:Set G))
   (fun φ=>(Homeomorph.mulRight φ).isOpenMap _ p)
   (fun φ hφ => Set.mem_iUnion.mpr ⟨φ,1,G₀.one_mem,one_mul φ⟩)
  have ab:IsClosed (G₀:Set G):=by
   rw[← isOpen_compl_iff,isOpen_iff_mem_nhds];intro g hg
   have an:IsOpen ((fun h:G=>h*g) '' (G₀:Set G)) :=
    (Homeomorph.mulRight g).isOpenMap _ p
   refine mem_of_superset (an.mem_nhds ⟨1,G₀.one_mem,one_mul g⟩) ?_
   rintro _ ⟨h,hh,rfl⟩ ai;exact hg ((G₀.mul_mem_cancel_left hh).mp ai)
  let A:G → Set M:=fun φ=>(fun g:G=>d g y) '' (K ah∩(fun h:G=>h*φ) '' G₀)
  have aq:∀ φ : G,IsClosed (A φ):=fun φ =>
   (((z ah).inter_right ((Homeomorph.mulRight φ).isClosedMap _ ab)).image
    (o.comp (continuous_id.prodMk cCt))).isClosed
  have aj:(interior (⋃ φ∈F,A φ)).Nonempty:=by
   refine⟨aQ,interior_mono ?_ ap⟩
   rintro _ ⟨g,aR,rfl⟩;rcases Set.mem_iUnion₂.mp (aA aR) with⟨φ,hφF,hcos⟩
   exact Set.mem_iUnion₂.mpr ⟨φ,hφF,g,⟨aR,hcos⟩,rfl⟩
  have ak:∀(S':Finset G),(interior (⋃ φ ∈ S',A φ)).Nonempty →
   ∃ φ ∈ S',(interior (A φ)).Nonempty:=fun S'=>by
   classical
   refine Finset.induction_on S' ?_ ?_
   · intro ⟨w,hw⟩;simp at hw
   · intro a s _ ih ⟨w,hw⟩
     by_cases hwa:(interior (A a)).Nonempty
     · exact⟨a,Finset.mem_insert_self a s,hwa⟩
     · have hU:IsOpen (interior (⋃ φ ∈ insert a s,A φ) \ A a) :=
        isOpen_interior.sdiff (aq a)
       have a0:(interior (⋃ φ ∈ insert a s,A φ) \ A a).Nonempty:=by
        by_contra hem;rw[Set.not_nonempty_iff_eq_empty,Set.sdiff_eq_empty] at hem
        exact hwa ⟨w,interior_maximal hem isOpen_interior hw⟩
       rcases a0 with⟨u,aC,aJ⟩
       have aD:interior (⋃ φ ∈ insert a s,A φ) \ A a⊆⋃ φ∈s,A φ:=by
        intro q ⟨hq1,hq2⟩;have aS := interior_subset hq1
        simp only[fMIn,Set.iUnion_iUnion_eq_or_left] at aS;exact aS.resolve_left hq2
       rcases ih ⟨u,interior_maximal aD hU ⟨aC,aJ⟩⟩ with⟨φ,hφs,hφi⟩
       exact⟨φ,Finset.mem_insert_of_mem hφs,hφi⟩
  obtain⟨φ₀,_,w₀,hw₀⟩:=ak F aj;have au:w₀∈A φ₀ := interior_subset hw₀
  rcases au with⟨_,⟨_,ae,aK,rfl⟩,hw₀_eq⟩
  have av:A φ₀⊆{x:M | ∃ h∈G₀,d h (d φ₀ y)=x}:=by
   rintro _ ⟨_,⟨_,h,hh,rfl⟩,rfl⟩;exact⟨h,hh,(e h φ₀ y).symm⟩
  have ar:w₀ ∈ interior {x:M | ∃ h∈G₀,d h (d φ₀ y)=x} :=
   interior_mono av hw₀
  have aT:{x:M | ∃ h∈G₀,d h y=x}∈nhds y:=by
   let tr:M→M:=fun x=>d (ae*φ₀) x;have aL:Continuous tr:=o.comp (continuous_const.prodMk cId)
   have aM:tr y=w₀:=hw₀_eq
   have ai:tr ⁻¹' {x:M | ∃ h∈G₀,d h (d φ₀ y)=x}∈nhds y :=
    aL.continuousAt (mem_interior_iff_mem_nhds.mp (aM.symm▸ar))
   refine mem_of_superset ai ?_
   intro x ⟨h,hh,ao⟩
   refine⟨φ₀⁻¹*(ae⁻¹*h)*φ₀,by simpa only[inv_inv] using ay φ₀⁻¹ (G₀.mul_mem (G₀.inv_mem aK) hh),?_⟩
   have h1:d (ae*φ₀) x=d h (d φ₀ y):=ao.symm;have h2:=congrArg (d (ae*φ₀)⁻¹) h1
   simp only[← e,inv_mul_cancel,j] at h2;have aU:(ae*φ₀)⁻¹*(h*φ₀)=φ₀⁻¹*(ae⁻¹*h)*φ₀:=by group
   rw[← aU];exact h2.symm
  rw[isOpen_iff_mem_nhds];rintro _ ⟨h,hh,rfl⟩
  have hc:Continuous (fun x:M=>d h⁻¹ x) :=
   o.comp (continuous_const.prodMk cId)
  have ai:(fun x:M=>d h⁻¹ x) ⁻¹' {x:M | ∃ k∈G₀,d k y=x} ∈
   nhds (d h y):=by
   refine hc.continuousAt ?_
   have a2:d h⁻¹ (d h y)=y:=by rw[← e,inv_mul_cancel,j]
   rwa[a2]
  refine mem_of_superset ai ?_
  intro x ⟨k,hk,ao⟩;refine⟨h*k,G₀.mul_mem hh hk,?_⟩;rw[e,ao,← e,mul_inv_cancel,j]
 let O₀:Set M:={x:M | ∃ h∈G₀,d h ad=x};have al:IsOpen O₀:=aa ad
 have ac:IsClosed O₀:=by
  rw[← isOpen_compl_iff,isOpen_iff_mem_nhds];intro y hy
  refine mem_of_superset ((aa y).mem_nhds ⟨1,G₀.one_mem,j y⟩) ?_
  rintro _ ⟨h,hh,rfl⟩ ⟨k,hk,ao⟩;refine hy ⟨h⁻¹*k,G₀.mul_mem (G₀.inv_mem hh) hk,?_⟩
  rw[e,ao,← e,inv_mul_cancel,j]
 have am:O₀=univ :=
  IsClopen.eq_univ ⟨ac,al⟩ ⟨ad,1,G₀.one_mem,j ad⟩
 refine⟨p,r,aI,ay,fun x=>?_⟩
 have:x∈O₀:=am ▸ Set.mem_univ x;exact this
private lemma z318 {G:Type*}[Group G][TSp G] [ITG G]{J:Type}[NACG J][NSR J] [FD J]{D:N3.SLG G J}
 (C:N3.CLD D){sub 𝔪 : SMd ℝ C.fA}(ac:IsCompl sub 𝔪)
 {δ : ℝ}(hδ : 0<δ) (hδ1:δ≤C.fε / 2) :
 ∃ ε_p:ℝ,0<ε_p∧ε_p≤C.fε / 2 ∧
  ∀ v∈ball (0:C.fA) ε_p,∃(m:𝔪) (s:sub),
   ‖m‖<δ∧‖s‖<δ∧C.fE v=C.fE m.1*C.fE s.1:=by
 have _ : FD C.fA := inferInstance
 let am:(𝔪 × sub)≃L[ℝ]C.fA :=
  (LinearEquiv.ofBijective (𝔪.subtype.coprod sub.subtype)
   ⟨fun ⟨j,u⟩ ⟨k,aa⟩ he=>by
    have ae:(j - k).1=(aa - u).1:=by
     change j.1+u.1=k.1+aa.1 at he
     exact sub_eq_zero.mp (by
      calc
       (j.1 - k.1) - (aa.1 - u.1)=(j.1+u.1) - (k.1+aa.1):=by abel
       _ = 0:=sub_eq_zero.mpr he)
    have af:(j - k).1∈sub ⊓ 𝔪:=⟨ae▸(aa - u).2,(j - k).2⟩;rw[ac.inf_eq_bot,Submodule.mem_bot] at af
    have hm:j=k:=sub_eq_zero.mp (Subtype.ext af);rw[af] at ae
    exact Prod.ext hm (sub_eq_zero.mp (Subtype.ext ae.symm)).symm,
   fun v=>by
    rcases Submodule.mem_sup.mp (ac.sup_eq_top.symm ▸ Submodule.mem_top:v∈sub ⊔ 𝔪) with
     ⟨s,hs,m,hm,rfl⟩
    exact⟨(⟨m,hm⟩,⟨s,hs⟩),add_comm m s⟩⟩).toContinuousLinearEquiv
 obtain⟨Q,hQ⟩ := Submodule.exists_isCompl C.fA
 let d:J→L[ℝ]C.fA:=(C.fA.projectionOnto Q hQ).toContinuousLinearMap
 have q:∀ v:C.fA,d v.1=v:=C.fA.projectionOnto_apply_left hQ;let e:C.fA→J:=fun v=>D.fT (C.fE v)
 have aq:e 0=0:=by simp[e,z321 C,D.fT1]
 let r:𝔪 × sub→C.fA:=fun p=>d (D.fS (e p.1.1) (e p.2.1))
 have aL:((0:J),(0:J))∈ball (0:J) D.R×ˢball (0:J) D.R :=
  ⟨mBS D.fRp,mBS D.fRp⟩
 have ad:=(D.fSS.contDiffAt
  ((Metric.isOpen_ball.prod oBl).mem_nhds aL)).hasStrictFDerivAt (WithTop.coe_ne_zero.mpr eNZ)
 have i:HSF r (am:𝔪 × sub→L[ℝ]C.fA) 0:=by
  let l1:𝔪 × sub→L[ℝ]J :=
   C.fA.subtypeL.comp (𝔪.subtypeL.comp (cF1 𝔪 sub))
  let l2:𝔪 × sub→L[ℝ]J :=
   C.fA.subtypeL.comp (sub.subtypeL.comp (cF2 𝔪 sub))
  have h1:HSF (fun p:𝔪 × sub=>e p.1.1) l1 0 :=
   C.hasStrictFDerivAt_expJ.comp 0 (𝔪.subtypeL.hasStrictFDerivAt.comp 0
    (cF1 𝔪 sub).hasStrictFDerivAt)
  have h2:HSF (fun p:𝔪 × sub=>e p.2.1) l2 0 :=
   C.hasStrictFDerivAt_expJ.comp 0 (sub.subtypeL.hasStrictFDerivAt.comp 0
    (cF2 𝔪 sub).hasStrictFDerivAt)
  have aM:HSF (uncurry D.fS)
   (fderiv ℝ (uncurry D.fS) (0,0))
   (e (0:𝔪 × sub).1.1,e (0:𝔪 × sub).2.1):=by
   change HSF _ _ (e 0,e 0);rwa[aq]
  have ar:=d.hasStrictFDerivAt.comp 0 (aM.comp 0 (h1.prodMk h2))
  have aN:∀ x:J,fderiv ℝ (uncurry D.fS) (0,0) (x,0)=x:=fun x=>by
   have hc:HasFDerivAt (fun z:J=>D.fS z 0)
    ((fderiv ℝ (uncurry D.fS) (0,0)).comp (cI1 J J)) 0 :=
    HasFDerivAt.comp (g:=uncurry D.fS) (f:=cI1 J J)
     (0:J) ad.hasFDerivAt (cI1 J J).hasFDerivAt
   have au:HasFDerivAt (fun z:J=>D.fS z 0) (ContinuousLinearMap.id ℝ J) 0 :=
    (hasFDerivAt_id (0:J)).congr_of_eventuallyEq
     (eOM (bMN 0 D.fRp) (fun z hz=>D.fSZ z hz))
   exact congrArg (fun T:J→L[ℝ]J=>T x) (hc.unique au)
  have aP:∀ y:J,fderiv ℝ (uncurry D.fS) (0,0) (0,y)=y:=fun y=>by
   have hc:HasFDerivAt (fun z:J=>D.fS 0 z)
    ((fderiv ℝ (uncurry D.fS) (0,0)).comp (cI2 J J)) 0 :=
    HasFDerivAt.comp (g:=uncurry D.fS) (f:=cI2 J J)
     (0:J) ad.hasFDerivAt (cI2 J J).hasFDerivAt
   have au:HasFDerivAt (fun z:J=>D.fS 0 z) (ContinuousLinearMap.id ℝ J) 0 :=
    (hasFDerivAt_id (0:J)).congr_of_eventuallyEq
     (eOM (bMN 0 D.fRp) (fun z hz=>D.fZS z hz))
   exact congrArg (fun T:J→L[ℝ]J=>T y) (hc.unique au)
  have aB:d.comp ((fderiv ℝ (uncurry D.fS) (0,0)).comp (l1.prod l2)) =
   (am:𝔪 × sub→L[ℝ]C.fA):=by
   refine cEx (fun p=>?_)
   change d (fderiv ℝ (uncurry D.fS) (0,0) (p.1.1.1,p.2.1.1))=p.1.1+p.2.1
   rw[show (p.1.1.1,p.2.1.1)=(p.1.1.1,(0:J))+((0:J),p.2.1.1) by simp,
    map_add,aN,aP,map_add,q,q]
  rwa[aB] at ar
 let ab := i.toOpenPartialHomeomorph r
 have ak:(0:𝔪 × sub)∈ab.source := i.mem_toOpenPartialHomeomorph_source
 have o:HSF (fun v:C.fA=>d (e v))
  (ContinuousLinearEquiv.refl ℝ C.fA:C.fA→L[ℝ]C.fA) 0:=by
  have hc:=d.hasStrictFDerivAt.comp 0 C.hasStrictFDerivAt_expJ
  rwa[show d.comp C.fA.subtypeL = (ContinuousLinearEquiv.refl ℝ C.fA:C.fA→L[ℝ]C.fA) from
   cEx q] at hc
 let aC:=o.toOpenPartialHomeomorph (fun v:C.fA=>d (e v))
 rcases Metric.isOpen_iff.mp aC.open_source 0 o.mem_toOpenPartialHomeomorph_source with
  ⟨ri,av,an⟩
 have aQ:IsOpen (C.fE '' ball 0 (min (C.fε / 2) ri)) :=
  C.fEO _ (lt_min (hPs C.fEp) av)
   (le_trans (min_le_left _ _) (half_le_self (lOL C.fEp)))
 rcases isOpen_prod_iff.mp (aQ.preimage continuous_mul) 1 1
  ⟨0,mBS (lt_min (hPs C.fEp) av),by simp[z321 C]⟩ with
  ⟨Ai,Bi,aR,aS,aD,aE,aF⟩
 have aT:CAt C.fE 0 :=
  (C.fEC 0 (mBS C.fEp)).continuousAt
   (Metric.isOpen_ball.mem_nhds (mBS C.fEp))
 rcases Metric.mem_nhds_iff.mp
  (aT ((z321 C).symm▸(aR.inter aS).mem_nhds ⟨aD,aE⟩)) with⟨rmi,ag,ah⟩
 let δ'':ℝ:=min δ (rmi/2);have hδ'':0<δ'' := lt_min hδ (hPs ag)
 have al:IsOpen (ab '' (ab.source∩ball 0 δ'')) :=
  ab.isOpen_image_of_subset_source (ab.open_source.inter oBl)
   inter_subset_left
 have aG:(0:C.fA)∈ab '' (ab.source∩ball 0 δ'') :=
  ⟨0,⟨ak,mBS hδ''⟩,by
   change r 0=0
   simp[r,aq,D.fZS 0 (mBS D.fRp)]⟩
 have aw:d (e 0)=0:=by simp[aq]
 rcases Metric.mem_nhds_iff.mp
  (o.continuousAt (aw.symm▸al.mem_nhds aG)) with⟨rp,aH,aI⟩
 refine⟨min (min (C.fε / 2) ri) (rp/2),lt_min (lt_min (hPs C.fEp) av) (hPs aH),
  le_trans (min_le_left _ _) (min_le_left _ _),fun v hv=>?_⟩
 rcases aI (lTL hv (le_trans (min_le_right _ _) (lOL (hLS aH)))) with
  ⟨⟨m,s⟩,⟨_,ao⟩,hms_eq⟩
 have ai:‖m‖<δ'' := lLL (le_max_left ‖m‖ ‖s‖)
  (by rwa[mem_ball,dZR] at ao)
 have aj:‖s‖<δ'' := lLL (le_max_right ‖m‖ ‖s‖)
  (by rwa[mem_ball,dZR] at ao)
 have hm_δ : ‖m‖<δ := lTL ai (min_le_left _ _);have hs_δ : ‖s‖<δ := lTL aj (min_le_left _ _)
 have ax:C.fE m.1∈D.U₁:=C.W_sub_U₁ (by rw[C.W_eq];exact⟨m.1,by
  rw[mem_ball,dZR]
  exact lTL hm_δ (le_trans hδ1 (half_le_self (lOL C.fEp))),rfl⟩)
 have ay:C.fE s.1∈D.U₁:=C.W_sub_U₁ (by rw[C.W_eq];exact⟨s.1,by
  rw[mem_ball,dZR]
  exact lTL hs_δ (le_trans hδ1 (half_le_self (lOL C.fEp))),rfl⟩)
 have aU:C.fE m.1∈Ai∩Bi:=ah (by
  rw[mem_ball,dZR]
  exact lTL ai (le_trans (min_le_right _ _) (lOL (hLS ag))))
 have aV:C.fE s.1∈Ai∩Bi:=ah (by
  rw[mem_ball,dZR]
  exact lTL aj (le_trans (min_le_right _ _) (lOL (hLS ag))))
 rcases aF (mk_mem_prod aU.1 aV.2) with⟨w,hw,aJ⟩
 have az:d (e w)=d (e v):=by
  dsimp only[e];rw[aJ,(D.fTM _ ax _ ay).2];exact hms_eq
 have aW:w=v:=aC.injOn
  (an (bSB (min_le_right _ _) hw))
  (an (bSB (le_trans (min_le_left _ _) (min_le_right _ _)) hv)) az
 have ap:C.fE w=C.fE m.1*C.fE s.1:=aJ;rw[aW] at ap;exact⟨m,s,hm_δ,hs_δ,ap⟩
private lemma z37 {E F:Type*} [NACG E][NSR E][FD E] [NACG F][NSR F]
 {f:E→F}{R r:ℝ}(k:r<R) (j:ContDiffOn ℝ cT f (ball 0 R)) :
 ∃ K:ℝ,0≤K∧∀ a∈cb (0:E) r,∀ b∈cb (0:E) r,
  ‖f a - f b‖≤K*‖a - b‖:=by
 have d:cb (0:E) r⊆ball 0 R:=fun x o => lLL o k
 have e:ContinuousOn (fderiv ℝ f) (cb 0 r) :=
  (j.fderiv_of_isOpen oBl (m:=(0:ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).continuousOn.mono d
 obtain⟨K,p⟩:=(kCB (0:E) r).exists_bound_of_continuousOn e
 refine⟨max K 0,le_max_right K 0,fun a q b u =>
  (convex_closedBall (0:E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
   (fun z i=>((j.contDiffAt (Metric.isOpen_ball.mem_nhds (d i))).differentiableAt
    (WithTop.coe_ne_zero.mpr eNZ)).hasFDerivAt.hasFDerivWithinAt)
   (fun z i => le_trans (p z i) (le_max_left K 0)) u q⟩
private lemma z39 {E F:Type*} [NACG E][NSR E][FD E] [NACG F][NSR F][FD F]
 (ac:Module.finrank ℝ E=Module.finrank ℝ F)
 {f:E→F}{R r_m r_s:ℝ}(eM:E≃L[ℝ]F) (d:OP E F)
 (ae:∀ x,d x=f x)
 (hf:ContDiffOn ℝ cT f (ball 0 R)) (af:r_m≤R)
 (ag:ball (0:E) r_m⊆d.source)
 (ah:∀ x∈ball (0:E) r_m,‖(fderiv ℝ f x).comp (eM.symm:F→L[ℝ]E) - ContinuousLinearMap.id ℝ F‖<1/2)
 (ai:∀ y∈ball (0:F) r_s,d.symm y∈ball (0:E) r_m∧f (d.symm y)=y) :
 ContDiffOn ℝ cT d.symm (ball 0 r_s):=by
 intro y hy;rcases ai y hy with⟨aa,r⟩;have p:=ah _ aa
 have q:Injective ((fderiv ℝ f (d.symm y)).comp (eM.symm:F→L[ℝ]E)) :=
  fun i j he=>by
   have hs:((fderiv ℝ f (d.symm y)).comp (eM.symm:F→L[ℝ]E)) (i - j)=0:=by
    rw[map_sub,he,sub_self]
   have h1:‖i - j‖=‖((fderiv ℝ f (d.symm y)).comp (eM.symm:F→L[ℝ]E) -
    ContinuousLinearMap.id ℝ F) (i - j)‖:=by
    rw[sub_apply,hs,cIA,zero_sub,norm_neg]
   have h2 := le_trans (cLO _ (i - j))
    (mLR (lOL p) (nNN _))
   exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [nNN (i - j)]))
 have k:Surjective (fderiv ℝ f (d.symm y)) :=
  fun z => let ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp q z;⟨eM.symm u,hu⟩
 let Ay:E≃L[ℝ]F:=(LinearEquiv.ofBijective (fderiv ℝ f (d.symm y)).toLinearMap
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ac).mpr k,k⟩).toContinuousLinearEquiv
 have ab:CA f (d.symm y) :=
  hf.contDiffAt (Metric.isOpen_ball.mem_nhds (bSB af aa))
 have o:HasFDerivAt f (Ay:E→L[ℝ]F) (d.symm y) :=
  (ab.differentiableAt (WithTop.coe_ne_zero.mpr eNZ)).hasFDerivAt
 have e:HSF f (Ay:E→L[ℝ]F) (d.symm y) :=
  ab.hasStrictFDerivAt' o (WithTop.coe_ne_zero.mpr eNZ)
 have aj:y∈d.target:=(ae (d.symm y)).trans r▸d.map_source (ag aa)
 have ak:CAt d.symm y:=d.continuousOn_symm.continuousAt (d.open_target.mem_nhds aj)
 have al:d.symm=ᶠ[nhds y] e.localInverse f Ay (d.symm y):=by
  filter_upwards[d.open_target.mem_nhds aj,ak e.eventually_left_inverse] with z am an
  exact an.symm.trans (congrArg (e.localInverse f Ay (d.symm y))
   ((ae (d.symm z)).symm.trans (d.right_inv am)))
 exact((r▸ab.to_localInverse o (WithTop.coe_ne_zero.mpr eNZ)).congr_of_eventuallyEq
  al).contDiffWithinAt
private lemma z34 {n:ℕ}{M:Type u}{G:Type u} [Group G][TSp G] {J:Type}[NACG J][NSR J][FD J]
 {D:N3.SLG G J}
 (C:N3.CLD D) (r:J→L[ℝ]Eu n)
 (ar:G→M→M) (af:M)
 {V₀:Set M}{coord:M→Eu n}{fCIv:Eu n→M}
 {r₀:ℝ}(ag:0<r₀) (p:∀ x∈V₀,fCIv (coord x)=x)
 (aa:∀ φ∈D.U,ar φ af∈V₀∧r (D.fT φ)=coord (ar φ af))
 (ah:C.fA→L[ℝ]Eu n)
 (ax:ah=r.comp C.fA.subtypeL)
 (𝔪 : SMd ℝ C.fA) (q:Module.finrank ℝ 𝔪 = n)
 (eM:𝔪≃L[ℝ]Eu n)
 (ay:(eM:𝔪→L[ℝ]Eu n)=ah.comp 𝔪.subtypeL) :
 ∃(r_σ : ℝ) (σ_vec:Eu n→C.fA),
  0<r_σ∧r_σ≤r₀∧σ_vec 0=0 ∧
  ContDiffOn ℝ cT σ_vec (ball 0 r_σ) ∧
  (∀ y∈ball (0:Eu n) r_σ,σ_vec y∈ball (0:C.fA) C.fε∧ar (C.fE (σ_vec y)) af=fCIv y) ∧
  (∀ u:Eu n,ah (fderiv ℝ σ_vec 0 u)=u):=by
 have _ : FD C.fA := inferInstance;let an:C.fA→J:=fun v=>D.fT (C.fE v)
 let fM:𝔪 → Eu n:=fun m=>r (an m.1)
 have i:ContDiffOn ℝ cT fM (ball 0 C.fε) :=
  r.contDiff.comp_contDiffOn
   (C.smooth_expJ.comp 𝔪.subtypeL.contDiff.contDiffOn (fun _ hm=>hm))
 have e:HSF fM (eM:𝔪→L[ℝ]Eu n) 0:=by
  rw[ay,ax]
  exact r.hasStrictFDerivAt.comp 0
   (C.hasStrictFDerivAt_expJ.comp 0 𝔪.subtypeL.hasStrictFDerivAt)
 let j:=e.toOpenPartialHomeomorph fM;have k:(0:𝔪)∈j.source:=e.mem_toOpenPartialHomeomorph_source
 have ab:fM 0=0:=by simp[fM,an,z321 C,D.fT1]
 have ac:(0:Eu n)∈j.target:=ab▸j.map_source k
 have au:CAt (fderiv ℝ fM) 0 :=
  (ContDiffOn.fderiv_of_isOpen (n:=cT) (m:=(0:ℕ∞)) i oBl
   (WithTop.coe_le_coe.mpr le_top)).continuousOn.continuousAt
   (Metric.isOpen_ball.mem_nhds (mBS C.fEp))
 have az:fderiv ℝ fM 0=(eM:𝔪→L[ℝ]Eu n) :=
  e.hasFDerivAt.fderiv
 have ai:∀ᶠ m in nhds (0:𝔪),
  ‖(fderiv ℝ fM m).comp (eM.symm:Eu n→L[ℝ]𝔪) -
   ContinuousLinearMap.id ℝ (Eu n)‖<1/2:=by
  let o:=(ContinuousLinearMap.compL ℝ
   (Eu n) 𝔪 (Eu n)).flip
   (eM.symm:Eu n→L[ℝ]𝔪)
  have aD:CAt (fun m:𝔪=>o (fderiv ℝ fM m) -
   ContinuousLinearMap.id ℝ (Eu n)) 0 :=
   (o.continuous.continuousAt.comp au).sub cACt
  refine aD.norm (gt_mem_nhds ?_)
  have hz:o (fderiv ℝ fM 0) - ContinuousLinearMap.id ℝ (Eu n)=0:=by
   rw[az];ext x;simp[o]
  change ‖o (fderiv ℝ fM 0) - ContinuousLinearMap.id ℝ _‖<1/2;rw[hz,norm_zero];norm_num
 rcases Metric.mem_nhds_iff.mp
  (Filter.inter_mem (j.open_source.mem_nhds k) ai) with⟨rf,av,ap⟩
 let aj:ℝ:=min C.fε (rf/2);have aA:0<aj := lt_min C.fEp (hPs av)
 have d:ball (0:𝔪) aj⊆j.source:=fun m hm =>
  (ap (lTL hm (le_trans (min_le_right _ _) (lOL (hLS av))))).1
 have ak:IsOpen (j '' ball 0 aj) :=
  j.isOpen_image_of_subset_source oBl d
 have aB:(0:Eu n)∈j '' ball 0 aj :=
  ⟨0,mBS aA,ab⟩
 rcases Metric.isOpen_iff.mp (ak.inter oBl) 0
  ⟨aB,mBS ag⟩ with⟨r_σ,hr_σ,hr_σ_sub⟩
 let r_σ':ℝ:=min r_σ r₀;have hr_σ':0<r_σ' := lt_min hr_σ ag
 let σ_vec:Eu n→C.fA:=fun y=>(j.symm y).1
 have hσ0:σ_vec 0=0:=by
  have h1:j.symm (fM 0)=0:=j.left_inv k;rw[ab] at h1;simp[σ_vec,h1]
 have hσ_mem:∀ y∈ball (0:Eu n) r_σ',
  j.symm y∈ball (0:𝔪) aj∧fM (j.symm y)=y:=fun y hy=>by
  rcases (hr_σ_sub (bSB (min_le_left _ _) hy)).1 with⟨m,hm,rfl⟩
  have aq:j.symm (j m)=m:=j.left_inv (d hm);exact⟨aq.symm▸hm,aq.symm▸rfl⟩
 have ae:ContDiffOn ℝ cT j.symm (ball 0 r_σ') :=
  z39
   (by rw[q,finrank_euclideanSpace,Fintype.card_fin]) eM j (fun _ => rfl)
   i (min_le_left _ _) d
   (fun m hm=>(ap (lTL hm (le_trans (min_le_right _ _) (lOL (hLS av))))).2) hσ_mem
 have hσ_smooth:ContDiffOn ℝ cT σ_vec (ball 0 r_σ') :=
  𝔪.subtypeL.contDiff.comp_contDiffOn ae
 have hσ_fderiv:∀ u:Eu n,ah (fderiv ℝ σ_vec 0 u)=u:=fun u=>by
  have am:j.symm 0=0:=ab▸j.left_inv k
  have aw:HasFDerivAt j.symm (eM.symm:Eu n→L[ℝ]𝔪) 0 :=
   HasFDerivAt.of_local_left_inverse
    (j.continuousOn_symm.continuousAt (j.open_target.mem_nhds ac))
    (am.symm▸e.hasFDerivAt)
    (eOM (j.open_target.mem_nhds ac) (fun z hz=>j.right_inv hz))
  have hfd_σ : HasFDerivAt σ_vec
   (𝔪.subtypeL.comp (eM.symm:Eu n→L[ℝ]𝔪)) 0 :=
   𝔪.subtypeL.hasFDerivAt.comp 0 aw
  rw[hfd_σ.fderiv];change (ah.comp 𝔪.subtypeL) (eM.symm u)=u;rw[← ay];exact eM.apply_symm_apply u
 refine⟨r_σ',σ_vec,hr_σ',min_le_right _ _,hσ0,hσ_smooth,fun y hy=>?_,hσ_fderiv⟩
 rcases hσ_mem y hy with⟨aG,aC⟩
 have hm_ε₁:σ_vec y∈ball (0:C.fA) C.fε :=
  bSB (min_le_left _ _) aG
 refine⟨hm_ε₁,?_⟩
 rcases aa _ (D.fS1 (C.W_sub_U₁ (by rw[C.W_eq];exact⟨σ_vec y,hm_ε₁,rfl⟩))) with⟨hV,aH⟩
 exact(p _ hV).symm.trans (congrArg fCIv (aH.symm.trans aC))
private lemma z35 {n:ℕ}{M:Type u} [TSp M][T2Space M][SCT M] [ChartedSpace (Eu n) M][CSp M]
 {G:Type u}[Group G][TSp G][ITG G][T2Space G]
 [SCT G]
 {J:Type}[NACG J][NSR J][FD J]
 {D:N3.SLG G J}
 (C:N3.CLD D) (ap:J→L[ℝ]Eu n)
 (e:G→M→M) (ac:Continuous (fun q:G × M=>e q.1 q.2))
 (ah:∀ x,e 1 x=x)
 (aa:∀ a b x,e (a*b) x=e a (e b x))
 (d:M) (G₀:SGp G)
 (aw:∀ x:M,∃ h∈G₀,e h d=x)
 (L:SGp G) (ax:∀ φ : G,φ ∈ L↔e φ d=d) (aI:IsClosed (L:Set G))
 {V₀:Set M}(aj:IsOpen V₀) (ad:d∈V₀)
 {coord:M→Eu n}{fCIv:Eu n→M}
 {r₀:ℝ}(a7:0<r₀) (o:coord d=0)
 (ay:MapsTo coord V₀ (ball 0 r₀))
 (i:∀ x∈V₀,fCIv (coord x)=x)
 (av:∀ y∈ball (0:Eu n) r₀,coord (fCIv y)=y)
 (an:ContinuousOn fCIv (ball 0 r₀))
 (af:∀ φ : G,e φ d∈V₀ → DAt (coord∘e φ∘fCIv) 0)
 (z:∀ φ∈D.U,e φ d∈V₀∧ap (D.fT φ)=coord (e φ d)) :
 let az:C.fA→L[ℝ]Eu n:=ap.comp C.fA.subtypeL;let j:SMd ℝ C.fA := LinearMap.ker az.toLinearMap
 (∀ v:C.fA,v∈j↔∀ t:ℝ,C.f1P v t ∈ L) ∧
 (∃ ε_L:ℝ,0<ε_L∧ε_L≤C.fε ∧ ∀ v∈ball (0:C.fA) ε_L,C.fE v ∈ L↔v∈j) ∧
 (∃(r_σ : ℝ) (σ_vec:Eu n→C.fA),0<r_σ∧r_σ≤r₀∧σ_vec 0=0 ∧ ContDiffOn ℝ cT σ_vec (ball 0 r_σ) ∧
  (∀ y∈ball (0:Eu n) r_σ,σ_vec y∈ball (0:C.fA) C.fε∧e (C.fE (σ_vec y)) d=fCIv y) ∧
  (∀ u:Eu n,az (fderiv ℝ σ_vec 0 u)=u)):=by
 intro az j;have _ : FD C.fA := inferInstance
 have ab:∀ v:C.fA,
  HDA (fun s:ℝ=>coord (e (C.f1P v s) d)) (az v) 0:=fun v=>by
  have hd:HDA (fun s:ℝ=>ap (D.fT (C.f1P v s))) (az v) 0 :=
   ap.hasFDerivAt.comp_hasDerivAt 0 (C.fIO v).2.2.2
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards[(C.fIO v).1.continuousAt ((C.fIO v).2.1▸D.fOU.mem_nhds D.fMU)] with s hs
  exact(z _ hs).2.symm
 have p:∀ v:C.fA,v∈j↔∀ t:ℝ,C.f1P v t ∈ L:=fun v=>by
  constructor
  · intro hv
    have bq:az v=0:=hv;let c:ℝ → M:=fun s=>e (C.f1P v s) d
    have aB:Continuous c :=
     ac.comp ((C.fIO v).1.prodMk cCt)
    have aO:c 0=d:=by dsimp[c];rw[(C.fIO v).2.1,ah]
    rcases Metric.mem_nhds_iff.mp (aB.continuousAt (aO▸aj.mem_nhds ad)) with
     ⟨δ,hδ,hδs⟩
    let T:ℝ:=δ / 2;have hT:0<T:=hPs hδ
    have aU:∀ s∈Icc (-T) T,HDA (coord∘c) 0 s:=fun s hs=>by
     have a8:c s∈V₀:=hδs (by
      rw[mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact⟨by dsimp[T] at hs;linarith [hs.1],by dsimp[T] at hs;linarith [hs.2]⟩)
     have a9:=(af (C.f1P v s) a8).hasFDerivAt;have ba:coord (c 0)=0:=by rw[aO,o]
     have aQ:=(ba.symm▸a9).comp_hasDerivAt 0 (ab v);rw[bq,map_zero] at aQ
     have bE:(fun h:ℝ=>coord (c (s+h)))=ᶠ[nhds (0:ℝ)]
      (fun h:ℝ=>(coord∘e (C.f1P v s)∘fCIv) (coord (c h))):=by
      filter_upwards[aB.continuousAt (aO▸aj.mem_nhds ad)] with h hh
      dsimp only[c,Function.comp_apply];rw[(C.fIO v).2.2.1,aa,i _ hh]
     have aV:HDA (fun h:ℝ=>coord (c (s+h))) 0
      ((fun r:ℝ=>r - s) s):=by
      simpa only[sub_self] using aQ.congr_of_eventuallyEq bE
     simpa only[comp_def,one_smul,add_sub_cancel] using
      HasDerivAt.scomp (h:=fun r:ℝ=>r - s) s aV ((hasDerivAt_id s).sub_const s)
    have aW:∀ s∈Icc (-T) T,C.f1P v s ∈ L:=fun s hs=>by
     have aJ:=(convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=coord∘c) (f':=fun _ => 0) (C:=0)
      (fun u hu=>(aU u hu).hasDerivWithinAt)
      (fun _ _ => by simp) (⟨by linarith,by linarith⟩:(0:ℝ)∈Icc (-T) T) hs
     have br:coord (c s)=0:=by
      have ba:(coord∘c) 0=0:=by simp[c,aO,o]
      rw[ba,sub_zero,zero_mul] at aJ;exact norm_eq_zero.mp (le_antisymm aJ (nNN _))
     have a8:c s∈V₀:=hδs (by
      rw[mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact⟨by dsimp[T] at hs;linarith [hs.1],by dsimp[T] at hs;linarith [hs.2]⟩)
     rw[ax];have:=(i (c s) a8).symm.trans (congrArg fCIv br);exact this.trans (by rw[← o,i d ad])
    intro t;obtain⟨N,hN⟩:=exists_nat_gt (|t| / T);let m:ℕ:=N+1;have aA:(0:ℝ)<m:=by positivity
    have bb:C.f1P v (t/m) ∈ L:=aW (t/m) (by
     have bs : |t/m|≤T:=by
      rw[abs_div,aPs aA,div_le_iff₀ aA];have bG:(N:ℝ)<(m:ℝ):=by exact_mod_cast Nat.lt_succ_self N
      have h1:=(div_lt_iff₀ hT).mp (lt_trans hN bG);linarith [mul_comm T (m:ℝ)]
     exact abs_le.mp bs)
    have bt:∀ k:ℕ,C.f1P v ((k:ℝ)*(t/m)) ∈ L:=fun k=>by
     induction k with
     | zero=>simp[(C.fIO v).2.1,L.one_mem]
     | succ k ih =>
      rw[show ((k+1:ℕ):ℝ)*(t/m)=(k:ℝ)*(t/m)+t/m by push_cast;ring,
       (C.fIO v).2.2.1]
      exact L.mul_mem ih bb
    simpa[mul_div_cancel₀ t (nOG aA)] using bt m
  · intro h
    have bH:HDA (fun s:ℝ=>coord (e (C.f1P v s) d)) 0 0:=by
     have bI:(fun s:ℝ=>coord (e (C.f1P v s) d))=fun _ => 0:=by
      ext s;rw[(ax _).mp (h s),o]
     rw[bI];exact hasDerivAt_const 0 0
    exact(ab v).unique bH
 obtain⟨𝔪,hcompl⟩ := Submodule.exists_isCompl j;let ak:C.fA→J:=fun v=>D.fT (C.fE v)
 have al:∀ δ : ℝ,0<δ → δ≤C.fε / 2 →
  ∃ ε_p:ℝ,0<ε_p∧ε_p≤C.fε / 2 ∧
   ∀ v∈ball (0:C.fA) ε_p,∃(m:𝔪) (s:j),
    ‖m‖<δ∧‖s‖<δ∧C.fE v=C.fE m.1*C.fE s.1 :=
  fun δ hδ hδ1=>z318 C hcompl hδ hδ1
 obtain⟨δ_L,hδ_L,hδ_L_no⟩:∃ δ_L:ℝ,0<δ_L∧δ_L≤C.fε / 2 ∧
  ∀ m:𝔪,‖m‖<δ_L→C.fE m.1 ∈ L→m=0:=by
  by_contra hno
  push Not at hno
  have bu:∀ k:ℕ,∃ m:𝔪,
   ‖m‖<min (C.fε / 2) ((k:ℝ)+1)⁻¹∧C.fE m.1 ∈ L∧m≠0:=fun k =>
   hno (min (C.fε / 2) ((k:ℝ)+1)⁻¹)
    (lt_min (hPs C.fEp) (inv_pos.mpr (by positivity))) (min_le_left _ _)
  choose m bc bv bd using bu;let h:ℕ → ℝ:=fun k=>‖m k‖
  have ae:∀ k,0<h k:=fun k=>norm_pos_iff.mpr (bd k)
  have aL:Tendsto h atTop (nhds 0) :=
   squeeze_zero (fun _ => nNN _)
    (fun k => lOL (lTL (bc k) (min_le_right _ _)))
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  let u:ℕ → 𝔪:=fun k=>(h k)⁻¹•m k
  have aX:∀ k,u k∈Metric.sphere (0:𝔪) 1:=fun k=>by
   rw[Metric.mem_sphere,dZR,nSm,rNA,aPs (inv_pos.mpr (ae k)),inv_mul_cancel₀ (nOG (ae k))]
  obtain⟨u₀,hu₀_sph,φ,hφ_mono,hφ_lim⟩ :=(isCompact_sphere (0:𝔪) 1).tendsto_subseq aX
  have hmφ_lim:Tendsto (fun k=>(m (φ k)).1) atTop (nhds 0) :=
   tendsto_zero_iff_norm_tendsto_zero.mpr (aL.comp hφ_mono.tendsto_atTop)
  have aY:Tendsto (fun k=>C.fE (m (φ k)).1) atTop (nhds 1):=by
   have aO:CAt C.fE 0 :=
    (C.fEC 0 (mBS C.fEp)).continuousAt
     (Metric.isOpen_ball.mem_nhds (mBS C.fEp))
   have ht:=aO.tendsto.comp hmφ_lim;rwa[z321 C] at ht
  have bJ:Tendsto (fun k=>(h (φ k))⁻¹•D.fT (C.fE (m (φ k)).1))
   atTop (nhds u₀.1.1):=by
   have a9:=C.hasStrictFDerivAt_expJ.hasFDerivAt;have be:ak 0=0:=by simp[ak,z321 C,D.fT1]
   have bf:Tendsto
    (fun k=>(h (φ k))⁻¹•(ak (m (φ k)).1 - (m (φ k)).1.1))
    atTop (nhds 0):=by
    rw[tNh];intro ε hε
    have ho:=Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp a9) (hPs hε)
    filter_upwards[hmφ_lim.eventually ho] with k hk
    simp only[sub_zero,Submodule.subtypeL_apply] at hk
    change ‖ak (m (φ k)).1 - ak 0 - (m (φ k)).1.1‖ ≤ _ at hk;rw[be,sub_zero] at hk
    rw[dZR,nSm,rNA,aPs (inv_pos.mpr (ae (φ k)))];have aJ:=mLL hk (inv_nonneg.mpr (lOL (ae (φ k))))
    have bg:(h (φ k))⁻¹*(ε / 2*‖(m (φ k)).1‖)=ε / 2:=by
     change (h (φ k))⁻¹*(ε / 2*h (φ k))=ε / 2
     rw[mul_comm (ε / 2),← mul_assoc,inv_mul_cancel₀ (nOG (ae (φ k))),one_mul]
    rw[bg] at aJ;exact lLL aJ (hLS hε)
   have aZ:Tendsto (fun k=>(u (φ k)).1.1) atTop (nhds u₀.1.1) :=
    (C.fA.subtypeL.comp 𝔪.subtypeL).continuous.tendsto u₀ |>.comp hφ_lim
   have a6:=bf.add aZ;rw[zero_add] at a6;refine a6.congr (fun k=>?_)
   have h1:(h (φ k))⁻¹•(ak (m (φ k)).1 - (m (φ k)).1.1)+(u (φ k)).1.1 =
    (h (φ k))⁻¹•(ak (m (φ k)).1 - (m (φ k)).1.1+(m (φ k)).1.1):=by
    rw[smul_add];rfl
   rw[h1,sub_add_cancel]
  obtain⟨bD,bw⟩:=C.euler_closed_subgroup L aI
   (fun k=>h (φ k)) (fun k=>C.fE (m (φ k)).1) u₀.1.1
   (fun k=>ae (φ k)) (fun k=>bv (φ k))
   (aL.comp hφ_mono.tendsto_atTop) aY bJ
  have bh:∀ t:ℝ,C.f1P u₀.1 t ∈ L:=bw;have aM:u₀.1∈j ⊓ 𝔪:=⟨(p u₀.1).mpr bh,u₀.2⟩
  rw[hcompl.inf_eq_bot,Submodule.mem_bot] at aM;have bK:u₀=0 := Subtype.ext aM
  rw[bK,Metric.mem_sphere,dist_self] at hu₀_sph;norm_num at hu₀_sph
 rcases hδ_L_no with⟨hδ_L1,hδ_L_zero⟩;obtain⟨ε_L,hε_L,hε_L2,hε_L_dec⟩:=al δ_L hδ_L hδ_L1
 have hε_L_iff:∀ v∈ball (0:C.fA) ε_L,C.fE v ∈ L↔v∈j:=fun v hv=>by
  constructor
  · intro bx
    rcases hε_L_dec v hv with⟨m,s,hm,hs,a0⟩;have bL:C.fE s.1 ∈ L:=C.fED s.1▸(p s.1).mp s.2 1
    have bM:C.fE m.1 ∈ L:=by
     rw[a0] at bx;exact(L.mul_mem_cancel_right bL).mp bx
    have bN:m=0:=hδ_L_zero m hm bM
    have bi:C.fE v=C.fE s.1:=by
     rw[a0,bN];change C.fE 0*C.fE s.1=C.fE s.1;rw[z321 C,one_mul]
    have bz:v=s.1:=C.fEI
     (bSB (le_trans hε_L2 (half_le_self (lOL C.fEp))) hv)
     (by rw[mem_ball,dZR];exact lTL hs (le_trans hδ_L1 (half_le_self (lOL C.fEp)))) bi
    rw[bz];exact s.2
  · intro bi;exact C.fED v▸(p v).mp bi 1
 let bj:𝔪→L[ℝ]Eu n:=az.comp 𝔪.subtypeL
 have ai:Injective bj:=fun aR aS he=>by
  have h0:az (aR - aS).1=0:=by
   rw[Submodule.coe_sub,map_sub];exact sub_eq_zero.mpr he
  have aN:(aR - aS).1∈j ⊓ 𝔪:=⟨h0,(aR - aS).2⟩;rw[hcompl.inf_eq_bot,Submodule.mem_bot] at aN
  exact sub_eq_zero.mp (Subtype.ext aN)
 have ag:Module.finrank ℝ 𝔪 = n:=by
  have aJ:Module.finrank ℝ 𝔪≤n:=by
   simpa[finrank_euclideanSpace,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective (f:=bj.toLinearMap) ai
  refine le_antisymm aJ ?_
  by_contra hlt
  push Not at hlt
  let fM:𝔪 → Eu n:=fun m=>ap (ak m.1)
  have aD:ContDiffOn ℝ cT fM (ball 0 C.fε) :=
   ap.contDiff.comp_contDiffOn
    (C.smooth_expJ.comp 𝔪.subtypeL.contDiff.contDiffOn (fun m hm=>hm))
  let δm:ℝ:=C.fε / 2;have hδm:0<δm:=hPs C.fEp
  have aq:cb (0:𝔪) δm⊆ball 0 C.fε:=fun m hm =>
   lLL hm (hLS C.fEp)
  obtain⟨Kf,a1,aT⟩ := z37 (hLS C.fEp) aD;obtain⟨ε_p,hε_p,hε_p2,hε_p_dec⟩:=al δm hδm le_rfl
  let W_p:Set G:=C.fE '' ball 0 ε_p
  have aP:IsOpen W_p :=
   C.fEO ε_p hε_p (le_trans hε_p2 (half_le_self (lOL C.fEp)))
  have bA:(1:G)∈W_p:=⟨0,mBS hε_p,z321 C⟩
  have _ : SCT G₀:=Topology.IsInducing.subtypeVal.secondCountableTopology
  let Ucov:G₀ → Set G₀:=fun g => Subtype.val ⁻¹' ((fun x:G=>g.1*x) '' W_p)
  obtain⟨T,a2,a3⟩:=TopologicalSpace.isOpen_iUnion_countable Ucov
   (fun g=>((Homeomorph.mulLeft g.1).isOpenMap W_p aP).preimage cSV)
  have aE : ⋃ g∈T,Ucov g=univ:=by
   rw[a3];ext g;simp only[mem_iUnion,Set.mem_univ,iff_true];exact⟨g,1,bA,mul_one g.1⟩
  have bk:T.Nonempty:=by
   rcases Set.mem_iUnion₂.mp (aE ▸ Set.mem_univ (⟨1,G₀.one_mem⟩:G₀)) with⟨g,hg,_⟩;exact⟨g,hg⟩
  obtain⟨enum,bl⟩:=a2.exists_eq_range bk;let K₀:Set M:=(fun m:𝔪=>e (C.fE m.1) d) '' cb 0 δm
  have aF:IsCompact K₀ :=
   (kCB (0:𝔪) δm).image_of_continuousOn
    (ac.comp_continuousOn ((C.fEC.comp
     𝔪.subtypeL.continuous.continuousOn (fun _ hm=>aq hm)).prodMk cOCt))
  obtain⟨bB,aG,bm⟩:=z36 (n:=n) d _
   (fun k:ℕ=>(aF.image (ac.comp (continuous_const.prodMk cId))).isClosed)
   (Set.eq_univ_of_forall (fun x=>by
    obtain⟨h,hh,rfl⟩:=aw x
    rcases Set.mem_iUnion₂.mp (aE ▸ Set.mem_univ (⟨h,hh⟩:G₀)) with
     ⟨g,hgT,w,⟨v,hv,rfl⟩,hgw⟩
    obtain⟨k,hk⟩:∃ k:ℕ,enum k=g := Set.mem_range.mp (bl▸hgT);rcases hε_p_dec v hv with⟨m,s,hm,_,a0⟩
    refine Set.mem_iUnion.mpr ⟨k,e (C.fE m.1) d,
     ⟨m,Metric.mem_closedBall.mpr (by rw[dZR];exact lOL hm),rfl⟩,?_⟩
    have bO:(enum k).1=g.1:=congrArg Subtype.val hk
    have a4:e (C.fE s.1) d=d :=
     (ax _).mp (C.fED s.1▸(p s.1).mp s.2 1)
    change e (enum k).1 (e (C.fE m.1) d)=e h d;have bC:g.1*C.fE v=h:=hgw
    rw[bO,← bC,a0,aa,aa,a4]))
  let gk:G:=(enum bB).1
  have ar:e gk⁻¹ aG ∈ interior K₀:=by
   have hc:Continuous (fun y:M=>e gk y) :=
    ac.comp (continuous_const.prodMk cId)
   have aN:(fun y:M=>e gk y) ⁻¹'
    ((fun y:M=>e gk y) '' K₀)∈nhds (e gk⁻¹ aG):=by
    refine hc.continuousAt ?_
    have bg:e gk (e gk⁻¹ aG)=aG:=by rw[← aa,mul_inv_cancel,ah]
    rw[bg];exact mem_interior_iff_mem_nhds.mp bm
   refine mem_interior_iff_mem_nhds.mpr (mem_of_superset aN ?_)
   rintro y ⟨w,hw,bP⟩;have:=congrArg (e gk⁻¹) bP;simp only[← aa,inv_mul_cancel,ah] at this
   exact this▸hw
  have ao:K₀⊆V₀:=by
   rintro _ ⟨m,hm,rfl⟩;exact(z _ (D.fS1 (C.W_sub_U₁ (by rw[C.W_eq];exact⟨m.1,aq hm,rfl⟩)))).1
  have au:(interior (fM '' cb (0:𝔪) δm)).Nonempty:=by
   let x₀:M:=e gk⁻¹ aG;have am:x₀∈V₀:=ao (interior_subset ar)
   have aH:coord x₀∈ball (0:Eu n) r₀:=ay am
   have bQ:CAt fCIv (coord x₀) :=
    an.continuousAt (Metric.isOpen_ball.mem_nhds aH)
   have bn:fCIv ⁻¹' K₀∈nhds (coord x₀) :=
    bQ ((i x₀ am).symm▸mem_interior_iff_mem_nhds.mp ar)
   refine⟨coord x₀,mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (Filter.inter_mem bn (Metric.isOpen_ball.mem_nhds aH)) ?_)⟩
   rintro y ⟨⟨m,hm,bR⟩,hyb⟩;refine⟨m,hm,?_⟩
   have bS:=z _ (D.fS1 (C.W_sub_U₁ (by rw[C.W_eq];exact⟨m.1,aq hm,rfl⟩)))
   have bT:coord (fCIv y)=y:=by
    exact av y hyb
   exact bS.2.trans ((congrArg coord bR).trans bT)
  exact Set.not_nonempty_iff_eq_empty.mpr
   (z30 hlt hδm a1 aT) au
 let eM:𝔪≃L[ℝ]Eu n :=
  (LinearEquiv.ofBijective bj.toLinearMap
   ⟨ai,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw[ag,finrank_euclideanSpace,Fintype.card_fin])).mp ai⟩).toContinuousLinearEquiv
 exact⟨p,⟨ε_L,hε_L,le_trans hε_L2 (half_le_self (lOL C.fEp)),hε_L_iff⟩,
  z34 C ap e d a7 i z az rfl 𝔪 ag eM
   (by ext m;rfl)⟩
private lemma z3c {n:ℕ}{M:Type u} [TSp M][T2Space M] [ChartedSpace (Eu n) M]
 [IsManifold (MI n) cT M]
 [SCS M]
 (g:LM n M)
 [Group (LI g)]
 (aw:∀ φ ψ : LI g,(φ * ψ).toFun=φ.toFun∘ψ.toFun)
 (ax:(1:LI g).toFun = id)
 (_hinv_toFun:∀ φ : LI g,(φ⁻¹).toFun=φ.invFun)
 [ITG (LI g)]
 [T2Space (LI g)]
 (ay:Continuous (fun q:LI g × M=>q.1.toFun q.2))
 {J:Type}[NACG J][NSR J][FD J]
 {D:N3.SLG (LI g) J}
 (C:N3.CLD D) (an:J→L[ℝ]Eu n) (d:M)
 (G₀:SGp (LI g))
 (_hop_G₀:∀(v:C.fA) (t:ℝ),C.f1P v t∈G₀)
 (az:∀ h∈G₀,∃ γ : ℝ → LI g,ContinuousOn γ (Icc 0 1)∧(∀ t∈Icc (0:ℝ) 1,γ t∈G₀)∧γ 0=1∧γ 1=h)
 (ac:∀ x:M,∃ h∈G₀,h.toFun d=x)
 (L:SGp (LI g))
 (aI:∀ φ : LI g,φ ∈ L↔φ.toFun d=d)
 {V₀:Set M}(aj:IsOpen V₀) (ak:d∈V₀)
 {coord:M→Eu n}{fCIv:Eu n→M}
 {r₀:ℝ}(k:coord d=0)
 (au:MapsTo coord V₀ (ball 0 r₀))
 (o:∀ x∈V₀,fCIv (coord x)=x)
 (_hcoord_right:∀ y∈ball (0:Eu n) r₀,coord (fCIv y)=y)
 (e:ContMDiffOn (MI n) (MI n) cT coord V₀)
 (ad:ContMDiffOn (MI n) (MI n) cT fCIv (ball 0 r₀))
 (aA:∀ φ∈D.U,φ.toFun d∈V₀∧an (D.fT φ)=coord (φ.toFun d))
 (g₀:Eu n→ₗ[ℝ]Eu n→ₗ[ℝ]ℝ)
 (al:∀(ψ : M→M),ContMDiff (MI n) (MI n) cT ψ → ψ d=d → (∀ v w:Eu n,
   g₀ (fderiv ℝ (coord∘ψ∘fCIv) 0 v) (fderiv ℝ (coord∘ψ∘fCIv) 0 w)=g₀ v w) →
  ∀ v w:TS n d,
   g.toFun d (mfderiv (MI n) (MI n) ψ d v)
    (mfderiv (MI n) (MI n) ψ d w)=g.toFun d v w)
 {aD:C.fA→L[ℝ]Eu n}
 (a6:∀ v:C.fA,aD v=an v.1)
 {ae:SMd ℝ C.fA}
 (aE:∀ v:C.fA,v∈ae↔∀ t:ℝ,C.f1P v t ∈ L)
 {ε_L:ℝ}(hε_L:0<ε_L) (hε_L1:ε_L≤C.fε)
 (aV:∀ v∈ball (0:C.fA) ε_L,C.fE v ∈ L↔v∈ae)
 {r_σ : ℝ}{σ_vec:Eu n→C.fA}
 (hr_σ : 0<r_σ) (_hr_σ_r₀:r_σ≤r₀) (hσ0:σ_vec 0=0)
 (hσ_smooth:ContDiffOn ℝ cT σ_vec (ball 0 r_σ))
 (hσ_spec:∀ y∈ball (0:Eu n) r_σ,σ_vec y∈ball (0:C.fA) C.fε∧(C.fE (σ_vec y)).toFun d=fCIv y)
 (hσ_fderiv:∀ u:Eu n,aD (fderiv ℝ σ_vec 0 u)=u)
 {α : C.fA≃ₗ[ℝ]C.fA}(hα : z32a C α) (hα_sub:∀ v∈ae,α v∈ae)
 (hα_met:∀ v w:C.fA,g₀ (aD (α v)) (aD (α w))=g₀ (aD v) (aD w)) :
 ∃ ψ : M→M,
  ψ d=d ∧
  (∀(γ : ℝ → LI g),ContinuousOn γ (Icc 0 1) → γ 0=1→(z32b C α hα γ).toFun d=ψ ((γ 1).toFun d)) ∧
  (∀(γ : ℝ → LI g),ContinuousOn γ (Icc 0 1) →
   γ 0=1→∀ y:M,ψ ((γ 1).toFun y)=(z32b C α hα γ).toFun (ψ y)) ∧
  ContMDiff (MI n)
   (MI n) cT ψ ∧
  (∀(x:M) (v w:TS n x),g.toFun (ψ x) (mfderiv (MI n) (MI n) ψ x v) (mfderiv (MI n)
     (MI n) ψ x w)=g.toFun x v w):=by
 have _ : FD C.fA := inferInstance;let I:=MI n;let af:LI g→M→M:=fun φ x=>φ.toFun x
 have ah:∀ x:M,af 1 x=x:=fun x=>congrFun ax x
 have i:∀ a b x,af (a*b) x=af a (af b x):=fun a b x=>congrFun (aw a b) x
 let V_σ : Set M:=V₀∩coord ⁻¹' ball 0 r_σ
 have hV_σ_open:IsOpen V_σ :=
  e.continuousOn.isOpen_inter_preimage aj oBl
 have hp₀_Vσ : d∈V_σ:=⟨ak,by simp[k,hr_σ]⟩
 let am:M → LI g:=fun x=>C.fE (σ_vec (coord x))
 have aF:ContinuousOn am V_σ :=
  C.fEC.comp (hσ_smooth.continuousOn.comp (e.continuousOn.mono inter_subset_left) (fun _ hx=>hx.2))
   (fun _ hx=>(hσ_spec _ hx.2).1)
 have aG:am d=1:=by simp[am,k,hσ0,z321 C]
 have aP:∀ x∈V_σ,af (am x) d=x:=fun x hx =>
  (hσ_spec _ hx.2).2.trans (o x hx.1)
 have aQ:∀{γ : ℝ → LI g},
  ContinuousOn γ (Icc 0 1)→γ 0=1→(γ 1).toFun d=d →
  z32b C α hα γ ∈ L:=fun hγ hγ0 hγ1 =>
  z31 C af ay ah i d G₀ ac
   hV_σ_open hp₀_Vσ aF aG aP aI hε_L hε_L1 aV
   (fun v hv=>C.fED v▸(aE v).mp hv 1) hα hα_sub hγ hγ0 hγ1
 have a9:∀{γ₁ γ₂:ℝ → LI g},
  ContinuousOn γ₁ (Icc 0 1)→γ₁ 0=1 →
  ContinuousOn γ₂ (Icc 0 1)→γ₂ 0=1 →
  (γ₁ 1).toFun d=(γ₂ 1).toFun d →
  (z32b C α hα γ₁).toFun d=(z32b C α hα γ₂).toFun d :=
  fun {γ₁ γ₂} hc₁ h0₁ hc₂ h0₂ he=>by
   let η : ℝ → LI g:=fun t=>(γ₂ 1)⁻¹*γ₂ (1 - t);let δ:=z327 η γ₁
   have hηc:ContinuousOn η (Icc 0 1):=continuousOn_const.mul
    (hc₂.comp (continuousOn_const.sub continuousOn_id)
     (fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩))
   have hδc:ContinuousOn δ (Icc 0 1):=z3d hηc hc₁ h0₁;have hδ0:δ 0=1:=by simp[δ,z327,η]
   have hδ1:(δ 1).toFun d=d:=by
    have a0:δ 1=(γ₂ 1)⁻¹*γ₁ 1:=by norm_num [δ,z327,η,h0₂]
    rw[a0];change af ((γ₂ 1)⁻¹*γ₁ 1) d=d;rw[i]
    rw[show af (γ₁ 1) d=af (γ₂ 1) d from he,← i,inv_mul_cancel,ah]
   have aY:=(aI _).mp (aQ hδc hδ0 hδ1)
   have aR:z32b C α hα δ = (z32b C α hα γ₂)⁻¹*z32b C α hα γ₁:=by
    rw[z31c C hα hηc hc₁ h0₁,z319 C hα hc₂ h0₂]
   rw[aR] at aY;have:=congrArg (z32b C α hα γ₂).toFun aY
   change af (z32b C α hα γ₂) (af ((z32b C α hα γ₂)⁻¹*z32b C α hα γ₁) d) =
    af (z32b C α hα γ₂) d at this
   rwa[← i,← mul_assoc,mul_inv_cancel,one_mul] at this
 have j:∀ x:M,∃ γ : ℝ → LI g,
  ContinuousOn γ (Icc 0 1)∧γ 0=1∧(γ 1).toFun d=x:=fun x=>by
  obtain⟨h,hh,bb⟩:=ac x;obtain⟨γ,hγc,_,hγ0,hγ1⟩:=az h hh;exact⟨γ,hγc,hγ0,hγ1.symm▸bb⟩
 let ψ : M→M:=fun x=>(z32b C α hα (j x).choose).toFun d
 have hψ_path:∀(γ : ℝ → LI g),ContinuousOn γ (Icc 0 1) →
  γ 0=1→(z32b C α hα γ).toFun d=ψ ((γ 1).toFun d):=fun γ hγ hγ0=>by
  rcases (j ((γ 1).toFun d)).choose_spec with⟨hc,h0,h1⟩;exact a9 hγ hγ0 hc h0 h1.symm
 have hψ_p₀:ψ d=d:=by
  have h1:=hψ_path (fun _ => 1) cOCt rfl;rw[z31e C hα 1] at h1;have bc:(1:LI g).toFun d=d:=ah d
  rw[bc] at h1;exact h1.symm
 have hψ_equiv:∀(γ : ℝ → LI g),ContinuousOn γ (Icc 0 1) →
  γ 0=1→∀ y:M,ψ ((γ 1).toFun y)=(z32b C α hα γ).toFun (ψ y) :=
  fun γ hγ hγ0 y=>by
   rcases j y with⟨η,hη,hη0,hη1⟩;let δ:=z327 γ η;have hδc:ContinuousOn δ (Icc 0 1):=z3d hγ hη hη0
   have hδ0:δ 0=1:=by simp[δ,z327,hγ0]
   have hδ1:(δ 1).toFun d=(γ 1).toFun y:=by
    have a0:δ 1=γ 1*η 1:=by norm_num [δ,z327]
    rw[a0];change af (γ 1*η 1) d=(γ 1).toFun y;rw[i];exact congrArg (γ 1).toFun hη1
   have aR:z32b C α hα δ = z32b C α hα γ * z32b C α hα η :=
    z31c C hα hγ hη hη0
   rw[← hδ1,← hψ_path δ hδc hδ0,aR];change af (z32b C α hα γ * z32b C α hα η) d=_;rw[i]
   exact congrArg (z32b C α hα γ).toFun (hη1▸hψ_path η hη hη0)
 let αL:C.fA→L[ℝ]C.fA:=α.toLinearMap.toContinuousLinearMap
 have hασ_cont:CAt (fun y=>αL (σ_vec y)) 0 :=
  αL.continuous.continuousAt.comp
   (hσ_smooth.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (mBS hr_σ)))
 have hασ0:αL (σ_vec 0)=0:=by simp[hσ0]
 have aB:ball (0:C.fA) C.fε∈nhds (αL (σ_vec 0)):=by
  rw[hασ0];exact Metric.isOpen_ball.mem_nhds (mBS C.fEp)
 rcases Metric.mem_nhds_iff.mp (hασ_cont aB) with
  ⟨bd,aZ,a1⟩
 let ai:ℝ:=min r_σ (bd/2);have aJ:0<ai := lt_min hr_σ (hPs aZ)
 let ag:Eu n→Eu n :=
  fun y=>an (D.fT (C.fE (αL (σ_vec y))))
 have p:∀ y∈ball (0:Eu n) ai,
  αL (σ_vec y)∈ball (0:C.fA) C.fε ∧
  ψ (fCIv y)∈V₀ ∧
  coord (ψ (fCIv y))=ag y ∧
  ψ (fCIv y)=fCIv (ag y):=fun y hy=>by
  have hyσ : y∈ball (0:Eu n) r_σ :=
   bSB (min_le_left _ _) hy
  have hαb:αL (σ_vec y)∈ball (0:C.fA) C.fε :=
   a1 (lTL hy (le_trans (min_le_right _ _) (lOL (hLS aZ))))
  have hψy:ψ (fCIv y)=(C.fE (αL (σ_vec y))).toFun d:=by
   have hp:=hψ_path (fun t=>C.f1P (σ_vec y) t)
    (C.fIO (σ_vec y)).1.continuousOn (C.fIO (σ_vec y)).2.1
   have hl:z32b C α hα (fun t=>C.f1P (σ_vec y) t)=C.fE (α (σ_vec y)):=by
    have h1:=z31a C hα (σ_vec y) 1;simp only[mul_one] at h1;rw[h1,C.fED]
   rw[hl,← C.fED,(hσ_spec y hyσ).2] at hp;exact hp.symm
  rcases aA _ (D.fS1 (C.W_sub_U₁ (by rw[C.W_eq];exact⟨αL (σ_vec y),hαb,rfl⟩))) with⟨hV,be⟩
  have hc:coord (ψ (fCIv y))=ag y:=by rw[hψy];exact be.symm
  exact⟨hαb,hψy▸hV,hc,(o _ (hψy▸hV)).symm.trans (congrArg fCIv hc)⟩
 have ao:ContDiffOn ℝ cT ag (ball 0 ai) :=
  an.contDiff.comp_contDiffOn (C.smooth_expJ.comp
   (αL.contDiff.comp_contDiffOn (hσ_smooth.mono (bSB (min_le_left _ _))))
   (fun y hy=>(p y hy).1))
 have hψ_smooth_p₀:ContMDiffAt I I cT ψ d:=by
  have aN:ContMDiffOn I I cT ag (ball 0 ai) :=
   ao.contMDiffOn
  have aC:MapsTo ag (ball 0 ai) (ball 0 r₀):=fun y hy =>
   (p y hy).2.2.1▸au (p y hy).2.1
  let V_loc:Set M:=V₀∩coord ⁻¹' ball 0 ai
  have ap:IsOpen V_loc :=
   e.continuousOn.isOpen_inter_preimage aj oBl
  have aq:d∈V_loc:=⟨ak,by simp[k,aJ]⟩
  have av:ContMDiffOn I I cT (fun x=>fCIv (ag (coord x))) V_loc :=
   ad.comp (aN.comp (e.mono inter_subset_left) (fun _ hx=>hx.2)) (fun _ hx=>aC hx.2)
  refine(av.contMDiffAt (ap.mem_nhds aq)).congr_of_eventuallyEq ?_
  filter_upwards[ap.mem_nhds aq] with x hx
  have h1:=(p (coord x) hx.2).2.2.2;rw[o x hx.1] at h1;exact h1
 have hψ_smooth:ContMDiff I I cT ψ:=fun x=>by
  rcases j x with⟨γ,hγ,hγ0,hγ1⟩;let h:=γ 1;let hα_g:=z32b C α hα γ
  have aH:h.invFun x=d:=by rw[← hγ1,h.left_inv]
  have bf:∀ z:M,ψ z=hα_g.toFun (ψ (h.invFun z)):=fun z=>by
   have he:=hψ_equiv γ hγ hγ0 (h.invFun z);rwa[h.right_inv] at he
  have hc:ContMDiffAt I I cT (fun z=>hα_g.toFun (ψ (h.invFun z))) x :=
   (hα_g.smooth_toFun.contMDiffAt).comp x
    (ContMDiffAt.comp (g:=ψ) (f:=h.invFun) x (aH.symm▸hψ_smooth_p₀) h.smooth_invFun.contMDiffAt)
  exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall bf)
 have aO:∀ v w:TangentSpace I d,
  g.toFun d (mfderiv I I ψ d v) (mfderiv I I ψ d w)=g.toFun d v w:=by
  refine al ψ hψ_smooth hψ_p₀ (fun u w=>?_)
  have bg:coord∘ψ∘fCIv=ᶠ[nhds (0:Eu n)] ag :=
   eOM (bMN 0 aJ) (fun y hy=>(p y hy).2.2.1)
  have hσ_fd:HasFDerivAt σ_vec (fderiv ℝ σ_vec 0) 0 :=
   ((hσ_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds
    (mBS hr_σ))).differentiableAt (WithTop.coe_ne_zero.mpr eNZ)).hasFDerivAt
  have hα_fd:HasFDerivAt (fun y=>αL (σ_vec y)) (αL.comp (fderiv ℝ σ_vec 0)) 0 :=
   αL.hasFDerivAt.comp 0 hσ_fd
  have aT:HasFDerivAt ag
   (an.comp (C.fA.subtypeL.comp (αL.comp (fderiv ℝ σ_vec 0)))) 0:=by
   have aU:HasFDerivAt (fun v:C.fA=>D.fT (C.fE v)) C.fA.subtypeL
    (αL (σ_vec 0)):=by rw[hασ0];exact C.hasStrictFDerivAt_expJ.hasFDerivAt
   exact an.hasFDerivAt.comp 0 (HasFDerivAt.comp (g:=fun v:C.fA=>D.fT (C.fE v))
    (f:=fun y=>αL (σ_vec y)) 0 aU hα_fd)
  have aW:fderiv ℝ (coord∘ψ∘fCIv) 0 =
   an.comp (C.fA.subtypeL.comp (αL.comp (fderiv ℝ σ_vec 0))) :=
   (aT.congr_of_eventuallyEq bg).fderiv
  have aK:∀ z:Eu n,
   fderiv ℝ (coord∘ψ∘fCIv) 0 z=aD (α (fderiv ℝ σ_vec 0 z)):=fun z=>by
   rw[aW];exact(a6 (α (fderiv ℝ σ_vec 0 z))).symm
  rw[aK u,aK w,hα_met,hσ_fderiv u,hσ_fderiv w]
 refine⟨ψ,hψ_p₀,hψ_path,hψ_equiv,hψ_smooth,fun x v w=>?_⟩
 rcases j x with⟨γ,hγ,hγ0,hγ1⟩;let h:=γ 1;let hα_g:=z32b C α hα γ
 have h1:(ψ∘h.toFun)=(hα_g.toFun∘ψ):=funext (hψ_equiv γ hγ hγ0);have bh:x=h.toFun d:=hγ1.symm
 subst bh
 have ar:∀ z:TangentSpace I (h.toFun d),∃ r:TangentSpace I d,
  mfderiv I I h.toFun d r=z:=fun z=>by
  have av:=mfderiv_comp (I:=I) (I':=I) (I'':=I) (h.toFun d)
   (h.smooth_toFun.mdifferentiableAt (WithTop.coe_ne_zero.mpr eNZ))
   (h.smooth_invFun.mdifferentiableAt (WithTop.coe_ne_zero.mpr eNZ))
  rw[show h.toFun∘h.invFun = id from funext h.right_inv,mfderiv_id] at av
  have aK:mfderiv I I h.toFun (h.invFun (h.toFun d))
   (mfderiv I I h.invFun (h.toFun d) z)=z :=
   congrArg (fun T=>T z) av.symm
  have bi:∀(q:M),q=d→∀ u:TangentSpace I q,
   ∃ r:TangentSpace I d,mfderiv I I h.toFun d r=mfderiv I I h.toFun q u:=by
   intro q hq u;subst hq;exact⟨u,rfl⟩
  rcases bi (h.invFun (h.toFun d)) (h.left_inv d) (mfderiv I I h.invFun (h.toFun d) z) with⟨r,a2⟩
  exact⟨r,a2.trans aK⟩
 obtain⟨aa,rfl⟩:=ar v;obtain⟨ab,rfl⟩:=ar w
 have bj:mfderiv I I (ψ∘h.toFun) d =
  (mfderiv I I ψ (h.toFun d)).comp (mfderiv I I h.toFun d) :=
  mfderiv_comp d (hψ_smooth.mdifferentiableAt (WithTop.coe_ne_zero.mpr eNZ))
   (h.smooth_toFun.mdifferentiableAt (WithTop.coe_ne_zero.mpr eNZ))
 have bk:mfderiv I I (hα_g.toFun∘ψ) d =
  (mfderiv I I hα_g.toFun (ψ d)).comp (mfderiv I I ψ d) :=
  mfderiv_comp d (hα_g.smooth_toFun.mdifferentiableAt (WithTop.coe_ne_zero.mpr eNZ))
   (hψ_smooth.mdifferentiableAt (WithTop.coe_ne_zero.mpr eNZ))
 have a7:∀ r:TangentSpace I d,
  mfderiv I I ψ (h.toFun d) (mfderiv I I h.toFun d r) =
   mfderiv I I hα_g.toFun (ψ d) (mfderiv I I ψ d r):=fun r=>by
  have:=congrArg (fun T=>T r) (bj.symm.trans ((show mfderiv I I (ψ∘h.toFun) d=mfderiv I I
    (hα_g.toFun∘ψ) d by rw[h1]).trans bk))
  exact this
 have hψx:ψ (h.toFun d)=hα_g.toFun (ψ d):=hψ_equiv γ hγ hγ0 d
 have a3:g.toFun (ψ (h.toFun d))
  (mfderiv I I ψ (h.toFun d) (mfderiv I I h.toFun d aa))
  (mfderiv I I ψ (h.toFun d) (mfderiv I I h.toFun d ab)) =
  g.toFun (h.toFun d) (mfderiv I I h.toFun d aa) (mfderiv I I h.toFun d ab):=by
  rw[a7 aa,a7 ab];have hpb_hα:=hα_g.pullback_eq (ψ d) (mfderiv I I ψ d aa) (mfderiv I I ψ d ab)
  have aX:g.toFun (hα_g.toFun (ψ d))
   (mfderiv I I hα_g.toFun (ψ d) (mfderiv I I ψ d aa))
   (mfderiv I I hα_g.toFun (ψ d) (mfderiv I I ψ d ab)) =
   g.toFun d aa ab:=by
   rw[hpb_hα]
   generalize hq:ψ d=q
   rw[hψ_p₀] at hq;subst hq;exact aO aa ab
  have a4:g.toFun (ψ (h.toFun d))
   (mfderiv I I hα_g.toFun (ψ d) (mfderiv I I ψ d aa))
   (mfderiv I I hα_g.toFun (ψ d) (mfderiv I I ψ d ab)) =
   g.toFun (hα_g.toFun (ψ d))
   (mfderiv I I hα_g.toFun (ψ d) (mfderiv I I ψ d aa))
   (mfderiv I I hα_g.toFun (ψ d) (mfderiv I I ψ d ab)):=by
   rw[hψx]
  rw[a4,aX,h.pullback_eq d aa ab]
 exact a3
private lemma z313 {n:ℕ}{G:Type u}[Group G][TSp G] [ITG G][SCT G][LCS G]
 {J:Type}[NACG J][NSR J][FD J]
 {D:N3.SLG G J}
 (C:N3.CLD D) (L:SGp G) (ac:IsClosed (L:Set G))
 (k:C.fA→L[ℝ]Eu n) (j:SMd ℝ C.fA)
 (ah:∀ v:C.fA,v∈j↔k v=0)
 (g₀:Eu n→ₗ[ℝ]Eu n→ₗ[ℝ]ℝ)
 (am:∀ φ : L,z32a C (C.fDC φ.1)∧(∀ v∈j,C.fDC φ.1 v∈j) ∧
  (∀ v w:C.fA,g₀ (k (C.fDC φ.1 v)) (k (C.fDC φ.1 w))=g₀ (k v) (k w)))
 (aq:∀ φ₁ φ₂:L,C.fDC φ₁.1=C.fDC φ₂.1→φ₁=φ₂)
 (ap:∀ α : C.fA≃ₗ[ℝ]C.fA,(z32a C α∧(∀ v∈j,α v∈j) ∧
   (∀ v w:C.fA,g₀ (k (α v)) (k (α w))=g₀ (k v) (k w))) →
  ∃ φ : L,C.fDC φ.1=α) :
 Finite (CCs L):=by
 have _ : FD C.fA := inferInstance
 let aC:C.fA→C.fA→C.fA:=fun v w=>⟨D.fLB v.1 w.1,C.fBM v.1 v.2 w.1 w.2⟩
 let d:ℕ:=Module.finrank ℝ C.fA
 obtain⟨F,enc,mulZ,ai,aj,ad,ae,aa,o⟩ :=
  z3a aC j k g₀ ah
   (fun ar au w => Subtype.ext (D.fBAL ar.1 au.1 w.1))
   (fun c v w => Subtype.ext (D.fBSL c v.1 w.1))
   (fun v av aw => Subtype.ext (D.fBAR v.1 av.1 aw.1))
   (fun c v w => Subtype.ext (D.fBSR c v.1 w.1))
 let Zset:Set (Fin (d*d+1)→ℝ) :=
  {x:Fin (d*d+1)→ℝ | ∀ p∈F,mEv x p=0}
 have an:∀ p:mP (Fin (d*d+1)) ℝ,
  Continuous (fun x:Fin (d*d+1)→ℝ=>mEv x p):=fun p =>
  MvPolynomial.induction_on (motive:=fun q => Continuous (fun x:Fin (d*d+1)→ℝ=>mEv x q)) p
   (fun a=>by simpa only[MvPolynomial.eval_C] using
    (cCt:Continuous fun _ : Fin (d*d+1)→ℝ=>a))
   (fun ax ay az aA=>(Continuous.add az aA).congr fun x=>(map_add _ ax ay).symm)
   (fun q i hq=>(Continuous.mul hq (continuous_apply i)).congr fun x=>by
    simp only[Pi.mul_apply,map_mul,MvPolynomial.eval_X])
 have af:IsClosed Zset:=by
  rw[show Zset = ⋂ p∈F,{x | mEv x p=0} by
   ext x;exact⟨fun hx => Set.mem_iInter₂.mpr hx,fun hx p hp => Set.mem_iInter₂.mp hx p hp⟩]
  exact isClosed_biInter (fun p _ => isClosed_eq (an p) cCt)
 have _ : CompleteSpace Zset:=af.isComplete.completeSpace_coe
 have _ : LCS L:=ac.locallyCompactSpace
 let ak:L→Zset:=fun φ=>⟨enc (C.fDC φ.1),ai _
  ⟨fun v w => Subtype.ext ((am φ).1 v w),(am φ).2.1,(am φ).2.2⟩⟩
 have ag:Continuous ak:=Continuous.subtype_mk
  (ae L (fun φ : L=>C.fDC φ.1) (fun v=>(C.continuous_dConj_apply v).comp cSV)) _
 have r:Bijective ak :=
  ⟨fun φ₁ φ₂ he=>aq φ₁ φ₂ (aj _ _ (congrArg Subtype.val he)),
   fun ⟨x,hx⟩=>by
    obtain⟨α,⟨h1,h2,h3⟩,rfl⟩:=ad x hx
    obtain⟨φ,hφ⟩:=ap α ⟨fun v w=>congrArg Subtype.val (h1 v w),h2,h3⟩
    exact⟨φ,Subtype.ext (congrArg enc hφ)⟩⟩
 let ao:L→Zset→Zset:=fun φ z=>⟨mulZ (enc (C.fDC φ.1)) z.1,by
  obtain⟨ψ,hψ⟩:=r.2 z
  rw[show z.1=enc (C.fDC ψ.1) from (congrArg Subtype.val hψ).symm,← o,← C.fDCM]
  exact(ak (φ * ψ)).2⟩
 have ab:∀ φ : L,Continuous (ao φ):=fun φ =>
  Continuous.subtype_mk ((aa (C.fDC φ.1)).comp cSV) _
 have al:∀ φ ψ : L,ao φ (ak ψ)=ak (φ * ψ):=fun φ ψ =>
  Subtype.ext ((o (C.fDC φ.1) (C.fDC ψ.1)).symm.trans (congrArg enc (C.fDCM φ.1 ψ.1).symm))
 have _ : SCT L:=Topology.IsInducing.subtypeVal.secondCountableTopology
 let e:=z32 ak ag r ao ab
  (fun a b=>(al a b).symm)
 have _ : Finite (CCs Zset) :=
  N1.fCAD (d*d+1) F
 refine Finite.of_equiv (CCs Zset)
  { toFun:=Continuous.connectedComponentsMap e.symm.continuous
    invFun:=Continuous.connectedComponentsMap e.continuous
    left_inv:=fun c=>Quotient.inductionOn' c fun z=>by
     change e.continuous.connectedComponentsMap (e.symm.continuous.connectedComponentsMap
      (ConnectedComponents.mk z))=ConnectedComponents.mk z
     rw[Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk,
      e.apply_symm_apply]
    right_inv:=fun c=>Quotient.inductionOn' c fun x=>by
     change e.symm.continuous.connectedComponentsMap (e.continuous.connectedComponentsMap
      (ConnectedComponents.mk x))=ConnectedComponents.mk x
     rw[Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk,
      e.symm_apply_apply] }
private lemma fGLB {n:ℕ}{M:Type u} [TSp M][T2Space M][SCT M] [ChartedSpace (Eu n) M]
 [IsManifold (MI n) cT M]
 [CSp M][SCS M]
 (g:LM n M)
 (aZ:IH g) (d:M)
 [Group (LI g)]
 (al:∀ φ ψ : LI g,(φ * ψ).toFun=φ.toFun∘ψ.toFun)
 (am:(1:LI g).toFun = id)
 (af:∀ φ : LI g,(φ⁻¹).toFun=φ.invFun)
 (ap:∀ φ ψ : LI g,φ.toFun=ψ.toFun→φ = ψ)
 [ITG (LI g)]
 [T2Space (LI g)]
 [SCT (LI g)]
 [LCS (LI g)]
 (ag:Continuous (fun q:LI g × M=>q.1.toFun q.2))
 (av:IsClosed {φ : LI g | φ.toFun d=d})
 {J:Type}[NACG J][NSR J][FD J]
 (D:N3.SLG (LI g) J)
 (aw:J→L[ℝ]Eu n)
 {V₀:Set M}(ah:IsOpen V₀) (r:d∈V₀)
 {coord:M→Eu n}{fCIv:Eu n→M}
 {r₀:ℝ}(aH:0<r₀) (o:coord d=0)
 (aj:MapsTo coord V₀ (ball 0 r₀))
 (_hcoordInv_maps:MapsTo fCIv (ball 0 r₀) V₀)
 (p:∀ x∈V₀,fCIv (coord x)=x)
 (ai:∀ y∈ball (0:Eu n) r₀,coord (fCIv y)=y)
 (ad:ContMDiffOn (MI n) (MI n) cT coord V₀)
 (k:ContMDiffOn (MI n) (MI n) cT fCIv (ball 0 r₀))
 (aa:∀ φ∈D.U,φ.toFun d∈V₀∧aw (D.fT φ)=coord (φ.toFun d))
 (g₀:Eu n→ₗ[ℝ]Eu n→ₗ[ℝ]ℝ)
 (aB:∀ φ : LI g,φ.toFun d=d → ∀ v w:Eu n,g₀ (fderiv ℝ (coord∘φ.toFun∘fCIv) 0 v)
    (fderiv ℝ (coord∘φ.toFun∘fCIv) 0 w)=g₀ v w)
 (ak:∀(ψ : M→M),ContMDiff (MI n) (MI n) cT ψ → ψ d=d → (∀ v w:Eu n,
   g₀ (fderiv ℝ (coord∘ψ∘fCIv) 0 v) (fderiv ℝ (coord∘ψ∘fCIv) 0 w)=g₀ v w) →
  ∀ v w:TS n d,
   g.toFun d (mfderiv (MI n) (MI n) ψ d v)
    (mfderiv (MI n) (MI n) ψ d w)=g.toFun d v w) :
 Finite (CCs (LI g)):=by
 let I:=MI n;let G := LI g;have ac:∀ x:M,(1:G).toFun x=x:=fun x=>congrFun am x
 have i:∀(a b:G) (x:M),(a*b).toFun x=a.toFun (b.toFun x) :=
  fun a b x=>congrFun (al a b) x
 have az:fCIv 0=d:=by rw[← o,p d r]
 have ae:∀ φ : G,φ.toFun d∈V₀ →
  DAt (coord∘φ.toFun∘fCIv) 0:=fun φ hφV=>by
  have a9:ContMDiffAt I I cT fCIv 0 :=
   k.contMDiffAt (Metric.isOpen_ball.mem_nhds (mBS aH))
  have hφc:ContMDiffAt I I cT (φ.toFun∘fCIv) 0 :=
   ContMDiffAt.comp 0 φ.smooth_toFun.contMDiffAt a9
  have ba:ContMDiffAt I I cT coord (φ.toFun (fCIv 0)) :=
   ad.contMDiffAt (ah.mem_nhds (az.symm▸hφV))
  exact((ContMDiffAt.comp 0 ba hφc).contDiffAt).differentiableAt (WithTop.coe_ne_zero.mpr eNZ)
 obtain⟨C⟩:=N3.fCLD (@N2.fODE) D;have _ : FD C.fA := inferInstance
 let G₀:SGp G := Subgroup.closure (C.fE '' ball 0 (C.fε / 2))
 obtain⟨_,ax,ab,_,j⟩ := z3e (n:=n) C (fun φ x=>φ.toFun x) ag ac i aZ d
 let L:SGp G :=
  { carrier:={φ : G | φ.toFun d=d}
    one_mem':=ac d
    mul_mem':=fun {a b} ha hb=>by change (a*b).toFun d=d;rw[i,hb,ha]
    inv_mem':=fun {a} ha=>by
     change (a⁻¹).toFun d=d
     rw[af];exact(congrArg a.invFun ha).symm.trans (a.left_inv d) }
 have ao:∀ φ : G,φ ∈ L↔φ.toFun d=d:=fun _ => Iff.rfl;have ar:IsClosed (L:Set G):=av
 let au:C.fA→L[ℝ]Eu n:=aw.comp C.fA.subtypeL;let an:SMd ℝ C.fA := LinearMap.ker au.toLinearMap
 obtain⟨hmem_stab,⟨ε_L,hε_L,hε_L1,hlocal⟩,
  ⟨r_σ,σ_vec,hr_σ,hr_σ_r₀,hσ0,hσ_smooth,hσ_spec,hσ_fderiv⟩⟩ :=
  z35 C aw (fun φ x=>φ.toFun x) ag ac i
   d G₀ j L ao ar ah r aH o aj
   p ai k.continuousOn ae aa
 let Adm:(C.fA≃ₗ[ℝ]C.fA)→Prop:=fun α =>
  z32a C α∧(∀ v∈an,α v∈an) ∧
  (∀ v w:C.fA,g₀ (au (α v)) (au (α w))=g₀ (au v) (au w))
 have aE:∀{α : C.fA≃ₗ[ℝ]C.fA},Adm α → Adm α.symm :=
  fun {α} ⟨bb,a0,a1⟩=>by
   refine⟨z320 C bb,?_,fun v w=>?_⟩
   · let αS:an→ₗ[ℝ]an :=
      { toFun:=fun x=>⟨α x.1,a0 x.1 x.2⟩
        map_add':=fun x y => Subtype.ext (map_add α x.1 y.1)
        map_smul':=fun c x => Subtype.ext (map_smul α c x.1) }
     have a2:Injective αS:=fun x y h =>
      Subtype.ext (α.injective (congrArg Subtype.val h))
     intro v hv;obtain⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp a2 ⟨v,hv⟩
     have bd:α u.1=v:=congrArg Subtype.val hu;rw[← bd,α.symm_apply_apply];exact u.2
   · have h:=a1 (α.symm v) (α.symm w)
     simp only[LinearEquiv.apply_symm_apply] at h;exact h.symm
 have aC:∀ φ : L,Adm (C.fDC φ.1):=fun ⟨φ,hφ⟩=>by
  refine⟨C.fDCB φ,fun v hv=>(hmem_stab _).mpr (fun t=>?_),fun v w=>?_⟩
  · rw[← C.fDC1]
    exact L.mul_mem (L.mul_mem hφ ((hmem_stab v).mp hv t)) (L.inv_mem hφ)
  ·
   let fφ:=coord∘φ.toFun∘fCIv;have hφV:φ.toFun d∈V₀:=hφ.symm▸r
   have ay:∀ z:C.fA,au (C.fDC φ z)=fderiv ℝ fφ 0 (au z):=fun z=>by
    have aI:∀ u:C.fA,
     HDA (fun s:ℝ=>coord ((C.f1P u s).toFun d)) (au u) 0:=fun u =>
     (aw.hasFDerivAt.comp_hasDerivAt 0 (C.fIO u).2.2.2).congr_of_eventuallyEq
      (eOM ((C.fIO u).1.continuousAt ((C.fIO u).2.1▸D.fOU.mem_nhds D.fMU))
       (fun s hs=>(aa _ hs).2.symm))
    have h1:=aI (C.fDC φ z)
    have bf:coord ((C.f1P z 0).toFun d)=0:=by
     rw[(C.fIO z).2.1,ac,o]
    have hfφ_fd:HasFDerivAt fφ (fderiv ℝ fφ 0) (coord ((C.f1P z 0).toFun d)):=by
     rw[bf];exact(ae φ hφV).hasFDerivAt
    have h2:=hfφ_fd.comp_hasDerivAt 0 (aI z)
    have aN:(fun s:ℝ=>coord ((C.f1P (C.fDC φ z) s).toFun d))=ᶠ[nhds 0]
     (fun s:ℝ=>fφ (coord ((C.f1P z s).toFun d))):=by
     filter_upwards[(C.fIO z).1.continuousAt ((C.fIO z).2.1▸D.fOU.mem_nhds D.fMU)] with s hs
     have aO:(φ⁻¹).toFun d=d:=(ao _).mp (L.inv_mem hφ);rw[← C.fDC1,i,i,aO]
     dsimp only[fφ,Function.comp_apply];rw[p _ (aa _ hs).1]
    exact h1.unique (h2.congr_of_eventuallyEq aN)
   rw[ay v,ay w];exact aB φ hφ (au v) (au w)
 have aD:∀ φ₁ φ₂:L,C.fDC φ₁.1=C.fDC φ₂.1→φ₁=φ₂:=fun φ₁ φ₂ he=>by
  have a4:∀ ψ : G,ψ ∈ L→C.fDC ψ = LinearEquiv.refl ℝ C.fA→ψ = 1 :=
   fun ψ hψ hid=>by
    let Zψ : SGp G :=
     { carrier:={h:G | ψ * h*ψ⁻¹=h}
       one_mem':=by change ψ * 1*ψ⁻¹=1;group
       mul_mem':=fun {a b}(ha:ψ * a*ψ⁻¹=a) (hb:ψ * b*ψ⁻¹=b)=>by
        change ψ * (a*b)*ψ⁻¹=a*b
        calc
         ψ * (a*b)*ψ⁻¹=(ψ * a*ψ⁻¹)*(ψ * b*ψ⁻¹):=by group
         _ = a*b:=by rw[ha,hb]
       inv_mem':=fun {a}(ha:ψ * a*ψ⁻¹=a)=>by
        change ψ * a⁻¹*ψ⁻¹=a⁻¹
        calc
         ψ * a⁻¹*ψ⁻¹=(ψ * a*ψ⁻¹)⁻¹:=by group
         _ = a⁻¹:=by rw[ha] }
    have bg:G₀≤Zψ:=(Subgroup.closure_le _).mpr (by
     rintro _ ⟨v,_,rfl⟩;change ψ * C.fE v*ψ⁻¹=C.fE v
     rw[C.fED,C.fDC1,hid];rfl)
    refine ap ψ 1 (funext (fun x=>?_))
    obtain⟨h,hh,rfl⟩:=j x;have aT:ψ * h=h*ψ:=eq_mul_of_mul_inv_eq (bg hh)
    calc
     ψ.toFun (h.toFun d)=(ψ * h).toFun d:=(i ψ h d).symm
     _ = (h*ψ).toFun d:=by rw[aT]
     _ = h.toFun (ψ.toFun d) := i h ψ d
     _ = (1:G).toFun (h.toFun d):=by rw[(ao ψ).mp hψ,ac]
  have h1:C.fDC (φ₂.1⁻¹*φ₁.1) = LinearEquiv.refl ℝ C.fA :=
   LinearEquiv.ext (fun v=>by
    have bh:(C.fDC (φ₂.1⁻¹*φ₁.1)) v=(C.fDC φ₂.1⁻¹) ((C.fDC φ₁.1) v) :=
     congrArg (fun T:C.fA≃ₗ[ℝ]C.fA=>T v) (C.fDCM φ₂.1⁻¹ φ₁.1)
    have a5:=congrArg (fun T:C.fA≃ₗ[ℝ]C.fA=>T v) (C.fDCM φ₂.1⁻¹ φ₂.1)
    rw[inv_mul_cancel,C.fDC0] at a5;have a6:(C.fDC φ₂.1⁻¹) ((C.fDC φ₂.1) v)=v:=a5.symm
    exact bh.trans ((congrArg (C.fDC φ₂.1⁻¹) (congrArg (fun T:C.fA≃ₗ[ℝ]C.fA=>T v) he)).trans a6))
  exact Subtype.ext (inv_mul_eq_one.mp
   (a4 (φ₂.1⁻¹*φ₁.1) (L.mul_mem (L.inv_mem φ₂.2) φ₁.2) h1)).symm
 have aA:∀ α : C.fA≃ₗ[ℝ]C.fA,Adm α → ∃ φ : L,C.fDC φ.1=α :=
  fun α hα_adm=>by
   obtain⟨ψ,hψ_p₀,hψ_path,hψ_eq,hψ_sm,hψ_pb⟩:=z3c
    g al am af ag C aw d G₀ ax ab j L ao
    ah r o aj p ai ad
    k aa g₀ ak (fun _ => rfl) hmem_stab hε_L hε_L1 hlocal
    hr_σ hr_σ_r₀ hσ0 hσ_smooth hσ_spec hσ_fderiv hα_adm.1 hα_adm.2.1 hα_adm.2.2
   have e:=aE hα_adm
   obtain⟨ψ',_,hψ'_path,_,hψ'_sm,_⟩:=z3c
    g al am af ag C aw d G₀ ax ab j L ao
    ah r o aj p ai ad
    k aa g₀ ak (fun _ => rfl) hmem_stab hε_L hε_L1 hlocal
    hr_σ hr_σ_r₀ hσ0 hσ_smooth hσ_spec hσ_fderiv e.1 e.2.1 e.2.2
   have aU:LeftInverse ψ' ψ:=fun x=>by
    obtain⟨h,hh,rfl⟩:=j x;obtain⟨γ,hγc,_,hγ0,hγ1⟩:=ab h hh
    rcases z3f C hα_adm.1 hγc hγ0 with⟨hγα_c,hγα_0,_,hγα_symm⟩
    have h1:(z32b C α hα_adm.1 γ).toFun d=ψ (h.toFun d) :=
     hγ1▸hψ_path γ hγc hγ0
    have hγα_1:z32b C α hα_adm.1 (fun u=>γ (u*1))=z32b C α hα_adm.1 γ:=by
     simp only[mul_one]
    have h2:=hψ'_path (fun t=>z32b C α hα_adm.1 (fun u=>γ (u*t))) hγα_c hγα_0
    have aJ:=h2;simp only[mul_one] at aJ
    have aK:(z32b C α.symm e.1
     (fun t=>z32b C α hα_adm.1 (fun u=>γ (u*t)))).toFun d =
     h.toFun d:=by rw[hγα_symm,hγ1]
    exact(h1▸aJ).symm.trans aK
   have aF:RightInverse ψ' ψ:=fun x=>by
    obtain⟨h,hh,rfl⟩:=j x;obtain⟨γ,hγc,_,hγ0,hγ1⟩:=ab h hh
    rcases z3f C e.1 hγc hγ0 with⟨hγα_c,hγα_0,_,hγα_symm⟩
    have h1:(z32b C α.symm e.1 γ).toFun d=ψ' (h.toFun d) :=
     hγ1▸hψ'_path γ hγc hγ0
    have hγα_1:z32b C α.symm e.1 (fun u=>γ (u*1)) =
     z32b C α.symm e.1 γ:=by simp only[mul_one]
    have h2:=hψ_path (fun t=>z32b C α.symm e.1 (fun u=>γ (u*t)))
     hγα_c hγα_0
    have bi:z32b C α.symm.symm (z320 C e.1)
     (fun t=>z32b C α.symm e.1 (fun u=>γ (u*t))) =
     z32b C α hα_adm.1
     (fun t=>z32b C α.symm e.1 (fun u=>γ (u*t))):=rfl
    have aJ:=h2;simp only[mul_one] at aJ
    have aK:(z32b C α hα_adm.1
     (fun t=>z32b C α.symm e.1 (fun u=>γ (u*t)))).toFun d =
     h.toFun d:=by rw[← bi,hγα_symm,hγ1]
    exact(h1▸aJ).symm.trans aK
   let φ : G :=
    { toFun:=ψ
      invFun:=ψ'
      left_inv:=aU
      right_inv:=aF
      smooth_toFun:=hψ_sm
      smooth_invFun:=hψ'_sm
      pullback_eq:=hψ_pb }
   refine⟨⟨φ,hψ_p₀⟩,LinearEquiv.ext (fun v=>?_)⟩
   have aV:∀ t:ℝ,φ * C.f1P v t*φ⁻¹=C.f1P (α v) t:=fun t=>by
    refine ap _ _ (funext (fun z=>?_))
    have he:=hψ_eq (fun u=>C.f1P v (u*t))
     ((C.fIO v).1.comp (continuous_id.mul cCt)).continuousOn
     (by simp[(C.fIO v).2.1]) (ψ' z)
    rw[z31a C hα_adm.1 v t] at he;simp only[one_mul] at he;rw[i,i,af]
    change ψ ((C.f1P v t).toFun (ψ' z))=(C.f1P (α v) t).toFun z;rw[he,aF z]
   obtain⟨N,hN⟩:=exists_nat_gt ((‖C.fDC φ v‖+‖α v‖)/C.fε);let s:ℝ:=((N:ℝ)+1)⁻¹
   have aq:0<s := inv_pos.mpr (by positivity)
   have a7:∀ w:C.fA,‖w‖≤‖C.fDC φ v‖+‖α v‖ →
    s•w∈ball (0:C.fA) C.fε:=fun w hw=>by
    rw[mem_ball,dZR,nSm,rNA,aPs aq]
    have bj:(‖C.fDC φ v‖+‖α v‖)<C.fε * ((N:ℝ)+1):=by
     have:=(div_lt_iff₀ C.fEp).mp (lt_trans hN (lt_add_one (N:ℝ)))
     linarith [mul_comm ((N:ℝ)+1) C.fε]
    have h1:s*‖w‖≤s*(‖C.fDC φ v‖+‖α v‖) :=
     mLL hw (lOL aq)
    have h2:s*(C.fε * ((N:ℝ)+1))=C.fε:=by
     have bk:(N:ℝ)+1≠0:=by positivity
     calc
      s*(C.fε * ((N:ℝ)+1))=C.fε * (((N:ℝ)+1)⁻¹*((N:ℝ)+1)):=by
       dsimp only[s];ring
      _ = C.fε:=by rw[inv_mul_cancel₀ bk,mul_one]
    exact lLL h1 (h2▸mul_lt_mul_of_pos_left bj aq)
   have aL:C.fE (s•C.fDC φ v)=C.fE (s•α v):=by
    have el:C.fE (s•C.fDC φ v)=C.f1P (C.fDC φ v) s:=by
     rw[C.fED,C.fOS,mul_one]
    have er:C.fE (s•α v)=C.f1P (α v) s:=by
     rw[C.fED,C.fOS,mul_one]
    rw[el,er];exact(C.fDC1 φ v s).symm.trans (aV s)
   have aP:s•C.fDC φ v=s•α v:=C.fEI
    (a7 _ (le_add_of_nonneg_right (nNN _)))
    (a7 _ (le_add_of_nonneg_left (nNN _))) aL
   have:=congrArg (fun u:C.fA=>s⁻¹•u) aP;simpa[smul_smul,inv_mul_cancel₀ (nOG aq)] using this
 have aW:Finite (CCs L) :=
  z313 C L ar au an (fun _ => Iff.rfl) g₀
   aC aD aA
 let a8:Continuous (Subtype.val:L→G):=cSV
 have aG:Surjective (a8.connectedComponentsMap):=by
  intro c;obtain⟨φ,rfl⟩:=Quotient.exists_rep c;obtain⟨h,hh,bl⟩:=j (φ.toFun d)
  have aQ:h⁻¹*φ ∈ L:=by
   rw[ao,i,← bl,← i,inv_mul_cancel,ac]
  let l:L:=⟨h⁻¹*φ,aQ⟩;refine⟨ConnectedComponents.mk l,?_⟩;rw[Continuous.connectedComponentsMap_mk]
  obtain⟨γ,hγc,_,hγ0,hγ1⟩:=ab h hh
  have aX:IsPreconnected ((fun t:ℝ=>γ t * l.1) '' Icc 0 1) :=
   isPreconnected_Icc.image _ (hγc.mul cOCt)
  have aY:(l:G)∈(fun t:ℝ=>γ t * l.1) '' Icc 0 1 :=
   ⟨0,⟨le_rfl,zLO⟩,by simp[hγ0]⟩
  have hφ_in:φ∈(fun t:ℝ=>γ t * l.1) '' Icc 0 1 :=
   ⟨1,⟨zLO,le_rfl⟩,by simp[hγ1,l]⟩
  exact ConnectedComponents.coe_eq_coe.mpr
   (connectedComponent_eq (aX.subset_connectedComponent aY hφ_in))
 exact @Finite.of_surjective _ _ aW _ aG
end N4
theorem OMA.disproof:¬ (type_of% @OMA.S_mo_203402.main):=by
 rintro⟨n,M,j,ah,ai,o,ab,p,aa,g,hn,ac,ad⟩;let d:M:=Classical.choice p.toNonempty
 let aj:Group (LI g):=N2.fGRP g;obtain⟨L⟩:=N2.fLJD (g:=g) hn d;let I:=MI n
 have q:L.fCIv 0=d:=by rw[← L.fC0,L.fCL d L.fMV]
 have u:ContMDiffAt I I cT L.fCIv 0 :=
  L.fSI.contMDiffAt (Metric.isOpen_ball.mem_nhds (mBS L.fR0))
 have k:ContMDiffAt I I cT L.coord d :=
  L.fSD.contMDiffAt (L.fOV.mem_nhds L.fMV)
 have i:mfderiv I I L.fCIv 0∘Lmfderiv I I L.coord d =
  ContinuousLinearMap.id ℝ (TangentSpace I d):=by
  have ae:ContMDiffAt I I cT L.fCIv (L.coord d):=by rwa[L.fC0]
  have r:mfderiv I I (L.fCIv ∘ L.coord) d =
   mfderiv I I L.fCIv (L.coord d)∘Lmfderiv I I L.coord d :=
   mfderiv_comp d (ae.mdifferentiableAt (by simp)) (k.mdifferentiableAt (by simp))
  have ak:L.fCIv ∘ L.coord=ᶠ[nhds d] id :=
   eOM (L.fOV.mem_nhds L.fMV) L.fCL
  rw[L.fC0] at r;rw[← r,ak.mfderiv_eq,mfderiv_id]
 have e:∀(ψ : M→M),ContMDiff I I cT ψ → ψ d=d →
  ∀ v:Eu n,
   mfderiv I I L.fCIv 0 (fderiv ℝ (L.coord∘ψ ∘ L.fCIv) 0 v) =
    mfderiv I I ψ d (mfderiv I I L.fCIv 0 v):=by
  intro ψ hψ hψ0 v
  have hψm:MDifferentiableAt I I ψ (L.fCIv 0):=by
   rw[q];exact hψ.contMDiffAt.mdifferentiableAt (by simp)
  have af:MDifferentiableAt I I L.coord (ψ (L.fCIv 0)):=by
   rw[q,hψ0];exact k.mdifferentiableAt (by simp)
  have z:MDifferentiableAt I I L.fCIv 0:=u.mdifferentiableAt (by simp)
  have al:fderiv ℝ (L.coord∘ψ ∘ L.fCIv) 0 =
   mfderiv I I (L.coord∘ψ ∘ L.fCIv) 0:=mfderiv_eq_fderiv.symm
  rw[al,mfderiv_comp 0 af (hψm.comp 0 z),mfderiv_comp 0 hψm z]
  change mfderiv I I L.fCIv 0 (mfderiv I I L.coord (ψ (L.fCIv 0))
   (mfderiv I I ψ (L.fCIv 0) (mfderiv I I L.fCIv 0 v)))=_
  rw[q,hψ0];exact dCF i (mfderiv I I ψ d (mfderiv I I L.fCIv 0 v))
 let D:N3.SLG (LI g) (N2.Jet n) :=
  { R := L.R,fRp := L.fRp,U := L.U,fOU := L.fOU,fMU := L.fMU,
    U₁ := L.U₁,fO1 := L.fO1,fM1 := L.fM1,fS1 := L.fS1,
    fT := L.fT,fT1 := L.fT1,fIT := L.fIT,
    fMT := L.fMT,fDT := L.fDT,
    fCI := L.fCI,fS := L.fS,fSS := L.fSS,
    fZS := L.fZS,fSZ := L.fSZ,fTM := L.fTM }
 have ag:Finite (CCs (LI g)) :=
  @N4.fGLB n M j ah ai o ab p aa
   g ac d aj (fun φ ψ=>@N2.fMTF n M j o g φ ψ)
   (@N2.fOTF n M j o g)
   (fun φ=>@N2.fITF n M j o g φ)
   (@N2.fTFI n M j o g)
   L.fTG L.t2 L.fSC L.fLC L.continuous_eval
   L.fCS (N2.Jet n) _ _ _ D
   (cF1 (Eu n) (Eu n→L[ℝ]Eu n))
   L.V₀ L.fOV L.fMV L.coord L.fCIv L.r₀ L.fR0 L.fC0
   L.fCM L.fIM L.fCL L.fCR
   L.fSD L.fSI L.fTF L.g₀
   (fun φ hφ v w=>by
    rw[L.fG0,L.fG0,e φ.toFun φ.smooth_toFun hφ v,e φ.toFun φ.smooth_toFun hφ w]
    have am:=φ.pullback_eq d (mfderiv I I L.fCIv 0 v) (mfderiv I I L.fCIv 0 w)
    rwa[hφ] at am)
   (fun ψ hψ hψ0 hpres v w=>by
    let cv:Eu n:=mfderiv I I L.coord d v;let cw:Eu n:=mfderiv I I L.coord d w
    have hv:mfderiv I I L.fCIv 0 cv=v:=dCF i v;have hw:mfderiv I I L.fCIv 0 cw=w:=dCF i w
    have h:=hpres cv cw;rw[L.fG0,L.fG0,e ψ hψ hψ0 cv,e ψ hψ hψ0 cw,hv,hw] at h
    exact h)
 exact @not_finite _ ad ag
