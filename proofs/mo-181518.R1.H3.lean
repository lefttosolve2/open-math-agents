-- Credit: @longvvy
import OMAReductions.R_mo_181518_R1
noncomputable section
abbrev VG {R:Type*} [CommSemiring R] (S:Submonoid R) (M:Type*) [AddCommMonoid M] [Module R M]:=LocalizedModule S M
abbrev VH:=MvPolynomial
abbrev VI {R:Type*} [CommMonoid R] (M:Submonoid R):=Localization M
abbrev VJ:=Equiv.Perm
abbrev VK:=IsLocalRing
abbrev VL:=Submodule
abbrev VM:=Submonoid
abbrev VN:=Polynomial
abbrev VO:=CommRing
abbrev VP:=ℂ
open Finset (univ filter cons_induction orderIsoOfFin)
open Pi (single)
open Function (Injective Surjective Bijective update)
open Nat (factorial)
open Fin (last lastCases)
open Submonoid (powers)
open Polynomial (derivative)
open LocalizedModule (mk map induction_on induction_on₂)
open LinearMap (toMatrix' range ker fst snd)
open Equiv (ofBijective arrowCongr)
open Matrix (toLin')
open Set (BijOn)
alias VQ:=Finset.mem_univ
alias VR:=Finset.sum_congr
alias VS:=Finset.sum_eq_single
alias VT:=Finset.sum_eq_zero
alias VU:=LocalizedModule.map_mk
alias VV:=congr_arg
alias VW:=Subtype.ext
alias VX:=Algebra.smul_def
alias VY:=Finset.card_erase_of_mem
alias VZ:=map_zero
alias X0:=Function.update_of_ne
alias X1:=if_neg
alias X2:=zero_mul
alias X3:=Finset.mem_filter
alias X4:=congr_fun
alias X5:=Finset.sum_const_zero
alias X6:=dif_pos
alias X7:=dif_neg
alias X8:=smul_zero
alias X9:=Finset.sum_comm
alias Xa:=Finset.smul_sum
alias Xb:=Fintype.sum_prod_type
alias Xc:=if_pos
alias Xd:=Finset.mul_sum
alias Xe:=mul_zero
alias Xf:=Finset.sum_add_distrib
alias Xg:=map_smul
alias Xh:=LocalizedModule.zero_mk
alias Xi:=Finset.orderEmbOfFin_mem
alias Xj:=Finset.prod_congr
alias Xk:=Finset.sum_mul
alias Xl:=smul_smul
alias Xm:=Function.update_self
alias Xn:=Fintype.card_fin
alias Xo:=add_zero
alias Xp:=Finset.card_insert_of_notMem
alias Xq:=Finset.prod_mul_distrib
alias Xr:=Prod.ext
alias Xs:=Finset.erase_subset
alias Xt:=Finset.singleton_nonempty
alias Xu:=one_smul
alias Xv:=Pi.single_eq_of_ne
alias Xw:=LocalizedModule.mk_eq
alias Xx:=map_add
alias Xy:=Finset.sum_sub_distrib
alias Xz:=LinearEquiv.apply_symm_apply
alias XA:=Equiv.swap_apply_of_ne_of_ne
alias XB:=LocalizedModule.mk_add_mk
alias XC:=map_sum
alias XD:=MvPolynomial.coeff_monomial
alias XE:=Nat.le_add_left
alias XF:=Finset.prod_eq_zero
alias XG:=Submonoid.smul_def
alias XH:=Finset.sum_cons
alias XI:=map_mul
alias XJ:=Equiv.swap_apply_right
alias XK:=zero_add
alias XL:=mul_one
alias XM:=Subsingleton.elim
alias XN:=Finset.mem_insert
alias XO:=mul_assoc
alias XP:=Finset.card_univ
alias XQ:=mul_comm
alias XR:=one_mul
alias XS:=Fin.ext
alias XT:=Nat.le_succ_of_le
alias XU:=Classical.choose_spec
alias XV:=smul_eq_mul
alias XW:=Equiv.symm_apply_apply
alias XX:=Finset.mem_singleton
alias XY:=Finset.add_sum_erase
alias XZ:=LocalizedModule.smul'_mk
alias q3:=Finset.range_orderEmbOfFin
alias q4:=Ne.symm
alias q5:=Finset.sum_neg_distrib
alias q6:=Finsupp.sum_fintype
alias q7:=Equiv.sum_comp
alias q8:=Finset.sum_apply
alias q9:=sub_self
alias qa:=Localization.r_iff_exists
alias qb:=Localization.mk_eq_mk_iff
alias qc:=Finset.prod_eq_one
alias qd:=Finset.sum_const
alias qe:=Sum.inl.inj
alias qf:=Nat.factorial_ne_zero
alias qg:=Finset.mul_prod_erase
alias qh:=MvPolynomial.coeff_smul
alias qi:=Pi.smul_apply
alias qj:=map_sub
alias qk:=Equiv.apply_symm_apply
alias ql:=smul_add
alias qm:=Finset.card_le_univ
alias qn:=Equiv.swap_apply_left
alias qo:=Finset.mem_map
alias qp:=Nat.zero_lt_succ
alias qq:=Finset.mem_union
alias qr:=Pi.zero_apply
alias qs:=smul_mul_assoc
alias qt:=MvPolynomial.coeff_sum
alias qu:=Finset.prod_cons
alias qv:=Nat.mul_div_cancel
alias qw:=mul_smul_comm
alias qx:=Finset.sum_le_sum
alias qy:=inv_mul_cancel₀
alias qz:=Finset.prod_bij
alias qA:=Finset.mem_image
alias qB:=Finset.mem_erase
alias qC:=Polynomial.finsetSum_coeff
alias qD:=mul_pow
alias qE:=map_one
alias qF:=Pi.add_apply
alias qG:=Nat.ne_of_gt
alias qH:=Submonoid.coe_mul
alias qI:=Fintype.sum_sum_type
alias qJ:=Finsupp.single_apply
alias qK:=LinearMap.ext
alias qL:=Finset.mem_insert_of_mem
alias qM:=lt_irrefl
alias qN:=RingHom.id_apply
alias qO:=Nat.lt_succ_self
alias qP:=MvPolynomial.coeff_zero
alias qQ:=Submodule.Quotient.mk_eq_zero
alias qR:=Nat.exists_eq_succ_of_ne_zero
alias qS:=pow_add
alias qT:=map_neg
alias qU:=Polynomial.map_pow
alias qV:=Nat.pos_of_ne_zero
alias qW:=Finset.prod_filter
alias qX:=Polynomial.coeff_C_mul
alias qY:=add_smul
alias qZ:=Finset.card_map
alias j2:=MvPolynomial.totalDegree_one
alias j3:=LinearEquiv.symm_apply_apply
alias j4:=zero_smul
alias j5:=Prod.smul_fst
alias j6:=Polynomial.coeff_eq_zero_of_natDegree_lt
alias j7:=Finset.univ_inter
alias j8:=Finset.sum_subset
alias j9:=Fin.val_mk
alias ja:=LinearMap.comp_apply
alias jb:=Fin.castSucc_ne_last
alias jc:=MvPolynomial.algebraMap_eq
alias jd:=Finset.filter_mem_eq_inter
alias je:=Finset.filter_eq_empty_iff
alias jf:=Finset.card_add_card_compl
alias jg:=Prod.fst_sum
alias jh:=Localization.mk_mul
alias ji:=Localization.add_mk
alias jj:=Int.toNat_of_nonneg
alias jk:=mul_add
alias jl:=Finset.subset_univ
alias jm:=Finsupp.finsetSum_apply
alias jn:=Finset.mem_image_of_mem
alias jo:=Equiv.ofBijective_apply
alias jp:=nsmul_eq_mul
alias jq:=sub_add_cancel
alias jr:=Submodule.coe_sum
alias js:=Fintype.card_perm
alias jt:=Finset.sum_filter
alias ju:=Finset.prod_union
alias jv:=Polynomial.coeff_X_pow
alias jw:=Finset.mem_insert_self
alias jx:=Finset.card_singleton
alias jy:=Fin.sum_univ_castSucc
alias jz:=pow_succ
alias jA:=Module.End.one_apply
alias jB:=Module.End.mul_apply
alias jC:=Localization.mk_zero
alias jD:=LinearMap.smul_apply
alias jE:=Finset.card_union_of_disjoint
alias jF:=Quotient.sound'
alias jG:=LinearMap.sub_apply
alias jH:=LinearMap.snd_apply
alias jI:=LinearMap.fst_apply
alias jJ:=Finset.card_eq_zero
alias jK:=Nat.cast_mul
alias jL:=neg_zero
alias jM:=Finsupp.tsub_apply
alias jN:=Pi.single_eq_same
alias jO:=Fintype.sum_equiv
alias jP:=Fin.succ_pred
alias jQ:=sub_mul
alias jR:=Nat.eq_zero_of_le_zero
alias jS:=Equiv.inv_apply
alias jT:=sub_zero
alias jU:=add_comm
alias jV:=map_natCast
alias jW:=Finset.sum_map
alias jX:=Polynomial.coeff_map
alias jY:=LinearMap.zero_apply
alias jZ:=Finsupp.weight_apply
alias z3:=Finset.disjoint_left
alias z4:=LinearMap.inr_apply
alias z5:=LinearMap.inl_apply
alias z6:=Finset.erase_insert
alias z7:=Nat.cast_zero
alias z8:=Polynomial.map_sum
alias z9:=Polynomial.map_mul
alias za:=Fin.succ_injective
alias zb:=Polynomial.coeff_zero_eq_eval_zero
alias zc:=Polynomial.derivative_C_mul_X_pow
alias zd:=MvPolynomial.totalDegree_monomial
alias ze:=mul_sub
alias zf:=pow_zero
alias zg:=le_trans
alias zh:=Prod.snd_sum
alias zi:=Nat.succ_pos
alias zj:=Int.toNat_natCast
alias zk:=Finsupp.add_apply
alias zl:=Submodule.Quotient.mk_surjective
alias zm:=Polynomial.map_X
alias zn:=Polynomial.map_C
alias zo:=Nat.succ_sub_one
alias zp:=Nat.succ_ne_zero
alias zq:=Fintype.prod_sum
alias zr:=Fintype.card_coe
alias zs:=Prod.mk.eta
alias zt:=Nat.zero_le
alias zu:=Fin.le_last
alias zv:=Equiv.symm_swap
alias zw:=map_pow
alias zx:=add_mul
alias zy:=Polynomial.natDegree_pow_le
alias zz:=MvPolynomial.C_mul_monomial
alias zA:=Function.Embedding.coeFn_mk
alias zB:=Fin.lt_def
alias zC:=sub_eq_add_neg
alias zD:=Prod.mk.injEq
alias zE:=Submonoid.coe_finsetProd
alias zF:=MvPolynomial.algHom_ext
alias zG:=le_rfl
alias zH:=one_pow
alias zJ:=Nat.sub_zero
alias zK:=Nat.cast_sum
alias zL:=Fin.succ_pos
alias zM:=Nat.cast_smul_eq_nsmul
alias zN:=MvPolynomial.X_ne_zero
alias zO:=Finset.prod_const_one
alias zP:=Sum.inr.inj
alias zQ:=Polynomial.coeff_mul
alias zR:=MvPolynomial.coeff_C
alias zS:=Fintype.card_subtype
alias zT:=Finset.single_le_sum
alias zU:=Fin.succ_lt_succ_iff
alias zV:=OneMemClass.coe_one
alias zW:=Nat.mul_le_mul_left
alias zX:=Int.units_eq_one_or
alias zY:=Finset.notMem_empty
alias zZ:=LinearMap.map_zero
alias w0:=LinearEquiv.coe_mk
alias w1:=Fintype.sum_unique
alias w2:=Fintype.card_congr
alias w3:=Finsupp.zero_apply
alias w4:=Finsupp.smul_apply
alias w5:=Finset.sum_ite_mem
alias w6:=Fin.prod_univ_succ
alias w7:=mul_neg
alias w8:=Finset.prod_image
alias w9:=Finset.prod_const
section
open MvPolynomial
namespace M1
lemma Jn {α:Type*} (s:α→₀ℕ):(Finsupp.weight 1) s=s.sum (fun _ k=>k):=by simp[jZ]
def Uv (b:ℕ):VN (VH (Fin (b+1)) VP):=∑ j:Fin (b+1),Polynomial.C (X j)*Polynomial.X^(j:ℕ)
def US (a b:ℕ) (k:Fin (a*b+1)):VH (Fin (b+1)) VP:=((Uv b)^a).coeff (k:ℕ)
def K6 (a b:ℕ):VH (Fin (a*b+1)) VP→ₐ[VP] VH (Fin (b+1)) VP:=aeval (US a b)
lemma KO (a b:ℕ) (k:Fin (a*b+1)):(US a b k).IsHomogeneous a:=by
 have q:∀ n:ℕ,∀ m:ℕ,((Uv b)^n).coeff m |>.IsHomogeneous n:=by
  intro n
  induction n with
  | zero=>
   intro m;rw[zf,Polynomial.coeff_one];split_ifs
   ·exact isHomogeneous_one _ _
   ·exact isHomogeneous_zero _ _ _
  | succ n ih=>
   intro m;rw[jz,zQ]
   refine IsHomogeneous.sum _ _ _ fun ij _=>?_
   have h1:((Uv b)^n).coeff ij.1 |>.IsHomogeneous n:=ih ij.1
   have h2:((Uv b).coeff ij.2).IsHomogeneous 1:=by
    rw[Uv,qC]
    refine IsHomogeneous.sum _ _ _ fun j _=>?_
    rw[Polynomial.coeff_C_mul_X_pow];split_ifs
    ·exact isHomogeneous_X VP j
    ·exact isHomogeneous_zero _ _ _
   exact h1.mul h2
 exact q a k.val
lemma YK (a b r:ℕ):Set.MapsTo (K6 a b) (homogeneousSubmodule (Fin (a*b+1)) VP r:Set _) (homogeneousSubmodule (Fin (b+1)) VP (r*a):Set _):=by
 intro F hF;change F.IsHomogeneous r at hF;change (K6 a b F).IsHomogeneous (r*a);rw[F.as_sum,XC]
 refine IsHomogeneous.sum _ _ _ fun s hs=>?_
 have q:s.sum (fun _ k=>k)=r:=(by rw[<-Jn];exact hF (mem_support_iff.1 hs));rw[K6,aeval_monomial,algebraMap_eq];have hc:(C (F.coeff s):VH (Fin (b+1)) VP).IsHomogeneous 0:=isHomogeneous_C _ _
 have hp:(s.prod fun k e=>US a b k^e).IsHomogeneous (r*a):=by
  rw[Finsupp.prod]
  have z:(∏ k∈s.support,US a b k^s k).IsHomogeneous (∑ k∈s.support,s k*a):=by
   refine IsHomogeneous.prod _ _ _ fun k _=>?_
   simpa [Nat.mul_comm] using (KO a b k).pow (s k)
  have w:∑ k∈s.support,s k*a=r*a:=by
   rw[<-Xk]
   exact VV (·*a) q
  rwa [w] at z
 simpa using hc.mul hp
end M1
end
section
open MvPolynomial
namespace M1
abbrev Qu (b:ℕ):=VH (Fin (b+1)) VP
def Qy (b:ℕ):Qu b≃ₐ[VP] Qu b:=AlgEquiv.ofAlgHom
  (aeval (fun j:Fin (b+1)=>C (2:VP)*X j))
  (aeval (fun j:Fin (b+1)=>C ((2:VP)⁻¹)*X j))
  (by
   apply zF;intro j;simp only[AlgHom.coe_comp,Function.comp_apply,aeval_X,AlgHom.id_apply,XI,aeval_C,algebraMap_eq];rw[<-XO,<-XI]
   norm_num)
  (by
   apply zF;intro j;simp only[AlgHom.coe_comp,Function.comp_apply,aeval_X,AlgHom.id_apply,XI,aeval_C,algebraMap_eq];rw[<-XO,<-XI]
   norm_num)
lemma Uk (b:ℕ) (j:Fin (b+1)):Qy b (X j)=C (2:VP)*X j:=by simp[Qy]
lemma Zr (b:ℕ) (s:Fin (b+1)→₀ℕ) (c:VP):Qy b (monomial s c)=((2:VP)^(s.sum fun _ k=>k))•monomial s c:=by
 change aeval (fun j:Fin (b+1)=>C (2:VP)*X j) (monomial s c)=_;rw[aeval_monomial,algebraMap_eq]
 have q:(s.prod fun j k=>(C (2:VP)*X j)^k)=C ((2:VP)^(s.sum fun _ k=>k))*s.prod (fun j k=>X j^k):=by
  rw[Finsupp.prod,Finsupp.prod,Finsupp.sum]
  simp_rw[qD,Xq,<-zw,<-map_prod,Finset.prod_pow_eq_pow_sum]
 rw[q,<-XO,XQ (C c),XO,<-monomial_eq,smul_eq_C_mul]
lemma KS {j k:ℤ} (h:j≠k):(2:VP)^j≠(2:VP)^k:=by
 intro z;apply h
 have q:(((2:ℝ)^j:ℝ):VP)=(((2:ℝ)^k:ℝ):VP):=by
  push_cast;exact z
 have hr:(2:ℝ)^j=(2:ℝ)^k:=Complex.ofReal_injective q;exact StrictMono.injective (zpow_right_strictMono₀ (by norm_num:(1:ℝ) < 2)) hr
lemma YY (b d:ℕ) (f:Qu b):f.IsHomogeneous d<->Qy b f=(2:VP)^d•f:=by
 constructor
 ·intro hf
  conv_lhs=>rw[f.as_sum]
  conv_rhs=>rw[f.as_sum]
  rw[XC,Xa]
  refine VR rfl fun s hs=>?_
  rw[Zr]
  have j:(s.sum fun _ k=>k)=d:=by
   simpa [jZ] using hf (mem_support_iff.1 hs)
  rw[j]
 ·intro hf s hs;have hc:=VV (coeff s) hf
  have y:coeff s (Qy b f)=(2:VP)^(s.sum fun _ k=>k)*coeff s f:=by
   conv_lhs=>rw[f.as_sum,XC]
   rw[coeff_sum,VS s]
   ·rw[Zr,coeff_smul,coeff_monomial,Xc rfl,XV]
   ·intro t _ ht;rw[Zr,coeff_smul,coeff_monomial,X1 ht,X8]
   ·intro v;exact (v (mem_support_iff.2 hs)).elim
  rw[y,coeff_smul,XV] at hc;have z:(2:VP)^(s.sum fun _ k=>k)=(2:VP)^d:=mul_right_cancel₀ hs hc;have q:(2:VP)^((s.sum fun _ k=>k:ℕ):ℤ)=(2:VP)^(d:ℤ):=(by rw[zpow_natCast,zpow_natCast];exact z)
  have w:((s.sum fun _ k=>k:ℕ):ℤ)=(d:ℤ):=by
   by_contra hne;exact KS hne q
  have a:(s.sum fun _ k=>k)=d:=Int.ofNat.inj w
  simpa [jZ] using a
def Zd {M:Type*} [AddCommGroup M][Module VP M] (z:Module.End VP M) (q:ℤ):List ℤ->Module.End VP M
 | []=>1
 | k :: ks=>(((2:VP)^q-(2:VP)^k)⁻¹•(z-(2:VP)^k•(1:Module.End VP M)))*Zd z q ks
lemma Wd {M:Type*} [AddCommGroup M][Module VP M] (y:Module.End VP M) (q:ℤ) (l:List ℤ) (hl:q∉l)
  {v:M} (hv:y v=(2:VP)^q•v):
  Zd y q l v=v:=by
 induction l with
 | nil=>rfl
 | cons k ks ih=>
  have j:q≠k:=fun h=>hl (h ▸ List.mem_cons_self ..);have z:q∉ks:=fun h=>hl (List.mem_cons_of_mem _ h);simp only[Zd,jB,ih z,jD,jG,jA,hv,<-sub_smul,Xl];have w:(2:VP)^q-(2:VP)^k≠0:=sub_ne_zero.2 (KS j);rw[qy w,Xu]
lemma WQ {M:Type*} [AddCommGroup M][Module VP M] (z:Module.End VP M) (q j:ℤ) (l:List ℤ) (hj:j∈l)
  {v:M} (hv:z v=(2:VP)^j•v):
  Zd z q l v=0:=by
 induction l with
 | nil=>cases hj
 | cons k ks ih=>
  simp only[Zd,jB];rcases List.mem_cons.1 hj with rfl|hmem
  ·have w:∀(m:List ℤ),z (Zd z q m v)=(2:VP)^j•(Zd z q m v):=by
    intro m
    induction m with
    | nil=>exact hv
    | cons a as iha=>
     simp only[Zd,jB,jD,jG,jA,iha,<-sub_smul,Xl,Xg];congr 1;ring
   simp only[jD,jG,jA,w ks,q9,X8]
  ·rw[ih hmem,VZ]
lemma WF {M N:Type*} [AddCommGroup M][Module VP M][AddCommGroup N][Module VP N] (w:Module.End VP M) (z:Module.End VP N) (f:M→ₗ[VP] N) (hf:∀ m,f (w m)=z (f m)) (q:ℤ) (l:List ℤ) (m:M):f (Zd w q l m)=Zd z q l (f m):=by
 induction l with
 | nil=>rfl
 | cons k ks ih=>
  simp only[Zd,jB,jD,jG,jA,Xg,qj,hf,ih]
structure Qn (b:ℕ) where
 carrier:Type
 [Yn:AddCommGroup carrier]
 [Vr:Module (Qu b) carrier]
 [Vs:Module VP carrier]
 [Vh:IsScalarTower VP (Qu b) carrier]
 τ:carrier≃ₗ[VP] carrier
 τ_smul:∀(r:Qu b) (m:carrier),τ (r•m)=Qy b r•τ m
 Wb:∀ m:carrier,∃(S:Finset ℤ) (c:ℤ->carrier),
  m=∑ k∈S,c k/\∀ k∈S,τ (c k)=(2:VP)^k•c k
instance {b:ℕ} (M:Qn b):AddCommGroup M.carrier:=M.Yn
instance {b:ℕ} (M:Qn b):Module (Qu b) M.carrier:=M.Vr
instance {b:ℕ} (M:Qn b):Module VP M.carrier:=M.Vs
instance {b:ℕ} (M:Qn b):IsScalarTower VP (Qu b) M.carrier:=M.Vh
structure Q6 {b:ℕ} (M N:Qn b) where
 QM:M.carrier→ₗ[Qu b] N.carrier
 comm_τ:∀ m,QM (M.τ m)=N.τ (QM m)
def W0 {b:ℕ} (M:Qn b):VL VP M.carrier where
 carrier:={m|M.τ m=m}
 add_mem' {a b} ha hb:=by change M.τ (a+b)=a+b;rw[Xx,ha,hb]
 zero_mem':=by change M.τ 0=0;exact VZ M.τ
 smul_mem' c {x} hx:=by change M.τ (c•x)=c•x;rw[Xg,hx]
def Zc {b:ℕ} {M N:Qn b} (f:Q6 M N):(W0 M)→ₗ[VP] (W0 N) where
 toFun x:=⟨f.QM x.1,by
  change N.τ (f.QM x.1)=f.QM x.1
  rw[<-f.comm_τ,x.2]⟩
 map_add' x y:=VW (f.QM.map_add x.1 y.1)
 map_smul' c x:=VW (by
  change f.QM (c•x.1)=c•f.QM x.1
  exact f.QM.restrictScalars VP |>.map_smul c x.1)
def QB (b:ℕ) (s:ℤ):Qn b where
 carrier:=Qu b
 τ:=
  {toFun:=fun f=>(2:VP)^(-s)•Qy b f
   invFun:=fun f=>(2:VP)^s•(Qy b).symm f
   map_add':=fun f g=>by simp[Xx,ql]
   map_smul':=fun c f=>by
    simp only[Xg,qN];exact smul_comm ((2:VP)^(-s)) c (Qy b f)
   left_inv:=fun f=>by
    simp only[Xg,AlgEquiv.symm_apply_apply,Xl];rw[<-zpow_add₀ (by norm_num:(2:VP)≠0),add_neg_cancel,zpow_zero,Xu]
   right_inv:=fun f=>by
    simp only[Xg,AlgEquiv.apply_symm_apply,Xl]
    rw[<-zpow_add₀ (by norm_num:(2:VP)≠0),neg_add_cancel,zpow_zero,Xu] }
 τ_smul:=fun r f=>by
  simp only[w0,LinearMap.coe_mk,AddHom.coe_mk,XV,XI,Algebra.mul_smul_comm]
 Wb:=fun f=>by
  let q (t:Fin (b+1)→₀ℕ):ℤ:=(t.sum fun _ k=>k:ℕ)-s;let S:Finset ℤ:=f.support.image q;let c:ℤ->Qu b:=fun k=>∑ t∈f.support.filter (fun t=>q t=k),monomial t (f.coeff t);refine ⟨S,c,?_,?_⟩
  ·conv_lhs=>rw[f.as_sum]
   exact (Finset.sum_fiberwise_of_maps_to (fun t ht=>jn q ht) _).symm
  ·intro k _;simp only[w0,LinearMap.coe_mk,AddHom.coe_mk,c,XC,Xa]
   refine VR rfl fun t ht=>?_
   have z:q t=k:=(X3.1 ht).2;rw[Zr,Xl,<-zpow_natCast,<-zpow_add₀ (by norm_num:(2:VP)≠0)];congr 2;simp only[q] at z;omega
def Qm {b:ℕ} (I:Finset (Fin (b+1))):Qu b:=∏ j∈I,X j
lemma Uq {b:ℕ} (I:Finset (Fin (b+1))):Qm I=monomial (∑ j∈I,Finsupp.single j 1) (1:VP):=by
 rw[Qm]
 induction I using cons_induction with
 | empty=>simp[monomial_zero']
 | cons a s ha ih=>
  rw[qu,ih,XH,X,monomial_mul,XR]
lemma WJ {b:ℕ} (I:Finset (Fin (b+1))) (n:ℕ):Qm I^n=monomial (n•∑ j∈I,Finsupp.single j 1) (1:VP):=by rw[Uq,monomial_pow,zH]
lemma YU {b:ℕ} (I:Finset (Fin (b+1))) (n:ℕ):Qy b (Qm I^n)=(2:VP)^(Qm I^n).totalDegree•Qm I^n:=by rw[WJ,Zr,zd _ one_ne_zero]
lemma QL {b:ℕ} (I:Finset (Fin (b+1))) (n:ℕ):(Qm I^n).totalDegree=n*I.card:=by
 rw[WJ,zd _ one_ne_zero];rw[q6 _ _ (fun _=>rfl)];simp only[w4,XV,jm,qJ,<-Xd];congr 1;rw[X9]
 simp
lemma K9 {b:ℕ} (I:Finset (Fin (b+1))) (m n:ℕ):(Qm I^m*Qm I^n).totalDegree=(Qm I^m).totalDegree+(Qm I^n).totalDegree:=by rw[<-qS,QL,QL,QL,zx]
def QQ {b:ℕ} (I:Finset (Fin (b+1))) (M:Qn b):Qn b:=
 let S:VM (Qu b):=powers (Qm I);have w:∀ s:S,Qy b s.1=(2:VP)^s.1.totalDegree•s.1:=(by rintro ⟨_,n,rfl⟩;exact YU I n);have g:∀ s1 s2:S,(s1.1*s2.1).totalDegree=s1.1.totalDegree+s2.1.totalDegree:=(by rintro ⟨_,n1,rfl⟩ ⟨_,n2,rfl⟩;exact K9 I n1 n2);have f:∀ s:S,(Qy b).symm s.1=(2:VP)^(-(s.1.totalDegree:ℤ))•s.1:=(by intro s;apply (Qy b).injective;rw[AlgEquiv.apply_symm_apply,Xg,w,Xl,<-zpow_natCast,<-zpow_add₀ (by norm_num:(2:VP)≠0),neg_add_cancel,zpow_zero,Xu]);have z:∀(c:VP) (m:M.carrier) (s:S),c•mk m s=mk (c•m) s:=(by intro c m s;rw[<-algebraMap_smul (Qu b) c,XZ,algebraMap_smul])
 let toFun:VG S M.carrier->VG S M.carrier:=fun x=>Quotient.liftOn' x
   (fun p=>(2:VP)^(-(p.2.1.totalDegree:ℤ))•mk (M.τ p.1) p.2)
   (by
    rintro ⟨m1,s1⟩ ⟨m2,s2⟩ d;obtain ⟨u,d⟩:=Xw.1 (jF d);simp only[XG] at d;have o:=VV M.τ d;simp only[M.τ_smul,w,smul_assoc] at o;have hu:(2:VP)^u.1.totalDegree≠0:=pow_ne_zero _ (by norm_num)
    have hτ':(2:VP)^s2.1.totalDegree•(u.1•s2.1•M.τ m1)=(2:VP)^s1.1.totalDegree•(u.1•s1.1•M.τ m2):=by
     have hL:(2:VP)^u.1.totalDegree•((2:VP)^s2.1.totalDegree•(u.1•s2.1•M.τ m1))=(2:VP)^u.1.totalDegree•((2:VP)^s1.1.totalDegree•(u.1•s1.1•M.τ m2)):=by
      rw[smul_comm ((2:VP)^s2.1.totalDegree) u.1,smul_comm ((2:VP)^s1.1.totalDegree) u.1] at *
      exact o
     exact smul_right_injective M.carrier hu hL
    have hτ'':u.1•(s2.1•((2:VP)^(-(s1.1.totalDegree:ℤ))•M.τ m1))=u.1•(s1.1•((2:VP)^(-(s2.1.totalDegree:ℤ))•M.τ m2)):=by
     have:=VV (fun v=>(2:VP)^(-(s1.1.totalDegree:ℤ)-(s2.1.totalDegree:ℤ))•v) hτ'
     simp only[Xl,<-zpow_natCast,<-zpow_add₀ (by norm_num:(2:VP)≠0)] at this
     have e1:-(s1.1.totalDegree:ℤ)-(s2.1.totalDegree:ℤ)+(s2.1.totalDegree:ℤ)=-(s1.1.totalDegree:ℤ):=by omega
     have e2:-(s1.1.totalDegree:ℤ)-(s2.1.totalDegree:ℤ)+(s1.1.totalDegree:ℤ)=-(s2.1.totalDegree:ℤ):=by omega
     rw[e1,e2] at this;rw[mul_smul,mul_smul] at this;rw[<-smul_comm ((2:VP)^(-(s1.1.totalDegree:ℤ))) s2.1,<-smul_comm ((2:VP)^(-(s1.1.totalDegree:ℤ))) u.1,<-smul_comm ((2:VP)^(-(s2.1.totalDegree:ℤ))) s1.1,<-smul_comm ((2:VP)^(-(s2.1.totalDegree:ℤ))) u.1];exact this
    dsimp only;rw[z,z]
    exact Xw.2 ⟨u,hτ''⟩)
 let invFun:VG S M.carrier->VG S M.carrier:=fun x=>Quotient.liftOn' x
   (fun p=>(2:VP)^(p.2.1.totalDegree:ℤ)•mk (M.τ.symm p.1) p.2)
   (by
    rintro ⟨m1,s1⟩ ⟨m2,s2⟩ d;obtain ⟨u,d⟩:=Xw.1 (jF d);simp only[XG] at d;have l:∀(r:Qu b) (m:M.carrier),M.τ.symm (r•m)=(Qy b).symm r•M.τ.symm m:=(by intro r m;apply M.τ.injective;rw[Xz,M.τ_smul,AlgEquiv.apply_symm_apply,Xz]);have o:=VV M.τ.symm d;simp only[l,f,smul_assoc] at o;have hu:(2:VP)^(-(u.1.totalDegree:ℤ))≠0:=zpow_ne_zero _ (by norm_num)
    have hτ':(2:VP)^(-(s2.1.totalDegree:ℤ))•(u.1•s2.1•M.τ.symm m1)=(2:VP)^(-(s1.1.totalDegree:ℤ))•(u.1•s1.1•M.τ.symm m2):=by
     have hL:(2:VP)^(-(u.1.totalDegree:ℤ))•((2:VP)^(-(s2.1.totalDegree:ℤ))•(u.1•s2.1•M.τ.symm m1))=(2:VP)^(-(u.1.totalDegree:ℤ))•((2:VP)^(-(s1.1.totalDegree:ℤ))•(u.1•s1.1•M.τ.symm m2)):=(by rw[smul_comm ((2:VP)^(-(s2.1.totalDegree:ℤ))) u.1,smul_comm ((2:VP)^(-(s1.1.totalDegree:ℤ))) u.1];exact o);exact smul_right_injective M.carrier hu hL
    have hτ'':u.1•(s2.1•((2:VP)^(s1.1.totalDegree:ℤ)•M.τ.symm m1))=u.1•(s1.1•((2:VP)^(s2.1.totalDegree:ℤ)•M.τ.symm m2)):=by
     have:=VV (fun v=>(2:VP)^((s1.1.totalDegree:ℤ)+(s2.1.totalDegree:ℤ))•v) hτ'
     simp only[Xl,<-zpow_add₀ (by norm_num:(2:VP)≠0)] at this
     have e1:(s1.1.totalDegree:ℤ)+(s2.1.totalDegree:ℤ)+-(s2.1.totalDegree:ℤ)=(s1.1.totalDegree:ℤ):=by omega
     have e2:(s1.1.totalDegree:ℤ)+(s2.1.totalDegree:ℤ)+-(s1.1.totalDegree:ℤ)=(s2.1.totalDegree:ℤ):=by omega
     rw[e1,e2] at this;rw[mul_smul,mul_smul] at this;rw[<-smul_comm ((2:VP)^(s1.1.totalDegree:ℤ)) s2.1,<-smul_comm ((2:VP)^(s1.1.totalDegree:ℤ)) u.1,<-smul_comm ((2:VP)^(s2.1.totalDegree:ℤ)) s1.1,<-smul_comm ((2:VP)^(s2.1.totalDegree:ℤ)) u.1];exact this
    dsimp only;rw[z,z]
    exact Xw.2 ⟨u,hτ''⟩)
 have q:∀(m:M.carrier) (s:S),toFun (mk m s)=(2:VP)^(-(s.1.totalDegree:ℤ))•mk (M.τ m) s:=fun _ _=>rfl;have e:∀(m:M.carrier) (s:S),invFun (mk m s)=(2:VP)^(s.1.totalDegree:ℤ)•mk (M.τ.symm m) s:=fun _ _=>rfl
 {carrier:=VG S M.carrier
  τ:=
   {toFun:=toFun
    invFun:=invFun
    map_add':=fun x y=>by
     refine induction_on₂ (fun m1 m2 s1 s2=>?_) x y;rw[XB,q,q,q];simp only[XG,qH];rw[Xx,M.τ_smul,M.τ_smul,w,w,g,Nat.cast_add,neg_add,zpow_add₀ (by norm_num:(2:VP)≠0)];have hA:mk (s2.1•M.τ m1) (s1*s2)=mk (M.τ m1) s1:=(by rw[Xw];exact ⟨1,by simp[XG,mul_smul]⟩);have hB:mk (s1.1•M.τ m2) (s1*s2)=mk (M.τ m2) s2:=(by rw[Xw];refine ⟨1,?_⟩;simp only[Xu,XG,qH,<-mul_smul,XQ])
     have H0:mk (((2:VP)^s2.1.totalDegree•s2.1)•M.τ m1+((2:VP)^s1.1.totalDegree•s1.1)•M.τ m2) (s1*s2)=(2:VP)^s2.1.totalDegree•mk (M.τ m1) s1+(2:VP)^s1.1.totalDegree•mk (M.τ m2) s2:=by
      have h1:mk (((2:VP)^s2.1.totalDegree•s2.1)•M.τ m1) (s1*s2)=(2:VP)^s2.1.totalDegree•mk (M.τ m1) s1:=(by rw[smul_assoc,<-z,hA]);have h2:mk (((2:VP)^s1.1.totalDegree•s1.1)•M.τ m2) (s1*s2)=(2:VP)^s1.1.totalDegree•mk (M.τ m2) s2:=(by rw[smul_assoc,<-z,hB]);rw[<-h1,<-h2,XB,Xw];refine ⟨1,?_⟩;simp[mul_smul,ql]
     rw[H0,ql];congr 1
     ·rw[Xl,<-zpow_natCast];congr 1;rw[XO,<-zpow_add₀ (by norm_num:(2:VP)≠0),neg_add_cancel,zpow_zero,XL]
     ·rw[Xl,<-zpow_natCast];congr 1;rw[XQ ((2:VP)^(-(s1.1.totalDegree:ℤ))),XO,<-zpow_add₀ (by norm_num:(2:VP)≠0),neg_add_cancel,zpow_zero,XL]
    map_smul':=fun c x=>by
     refine induction_on (fun m s=>?_) x;rw[z,q,q,Xg,<-z];exact smul_comm ((2:VP)^(-(s.1.totalDegree:ℤ))) c _
    left_inv:=fun x=>by
     refine induction_on (fun m s=>?_) x;rw[q,z,e,Xg,j3,<-z,Xl,<-zpow_add₀ (by norm_num:(2:VP)≠0),add_neg_cancel,zpow_zero,Xu]
    right_inv:=fun x=>by
     refine induction_on (fun m s=>?_) x
     rw[e,z,q,Xg,Xz,<-z,Xl,<-zpow_add₀ (by norm_num:(2:VP)≠0),neg_add_cancel,zpow_zero,Xu] }
  τ_smul:=fun r x=>by
   refine induction_on (fun m s=>?_) x;change toFun (r•mk m s)=Qy b r•toFun (mk m s);rw[XZ,q,q,M.τ_smul,<-XZ];exact smul_comm ((2:VP)^(-(s.1.totalDegree:ℤ))) (Qy b r) _
  Wb:=fun x=>by
   refine induction_on (fun m s=>?_) x;obtain ⟨T,c,H1,H2⟩:=M.Wb m
   refine ⟨T.image (· - (s.1.totalDegree:ℤ)),fun k=>mk (c (k+(s.1.totalDegree:ℤ))) s,?_,?_⟩
   ·rw[Finset.sum_image (fun a _ b _ h=>by omega)];simp only[jq];rw[H1]
    have t:∀(U:Finset ℤ),mk (∑ k∈U,c k) s=∑ k∈U,mk (c k) s:=by
     intro U
     induction U using cons_induction with
     | empty=>simp
     | cons a U ha ih=>
      rw[XH,XH,<-ih,XB,Xw];exact ⟨1,by simp[mul_smul,ql]⟩
    exact t T
   ·intro k hk;obtain ⟨j,hj,rfl⟩:=qA.1 hk;change toFun (mk (c (j-(s.1.totalDegree:ℤ)+(s.1.totalDegree:ℤ))) s)=_;simp only[jq];rw[q,H2 j hj,<-z,Xl,<-zpow_add₀ (by norm_num:(2:VP)≠0)]
    congr 2;omega }
structure Zt where
 obj:ℤ->Type
 [add:∀ i,AddCommGroup (obj i)]
 [mod:∀ i,Module VP (obj i)]
 d:∀ i j:ℤ,obj i→ₗ[VP] obj j
 shape:∀ i j,i+1≠j->d i j=0
 d_sq:∀ i j k x,d j k (d i j x)=0
instance (C:Zt) (i:ℤ):AddCommGroup (C.obj i):=C.add i
instance (C:Zt) (i:ℤ):Module VP (C.obj i):=C.mod i
def Zt.JM (C:Zt) {i j:ℤ} (h:i=j):C.obj i→ₗ[VP] C.obj j:=h ▸ LinearMap.id
@[simp] lemma Zt.eqHom_refl (C:Zt) {i:ℤ} (x:C.obj i):C.JM rfl x=x:=rfl
lemma Zt.eqHom_trans (C:Zt) {i j k:ℤ} (h1:i=j) (h2:j=k) (x:C.obj i):C.JM h2 (C.JM h1 x)=C.JM (h1.trans h2) x:=by subst h1;subst h2;rfl
lemma Zt.d_eqHom (C:Zt) {i i' j:ℤ} (h:i=i') (x:C.obj i):C.d i' j (C.JM h x)=C.d i j x:=by subst h;rfl
lemma Zt.eqHom_d (C:Zt) {i j j':ℤ} (h:j=j') (x:C.obj i):C.JM h (C.d i j x)=C.d i j' x:=by subst h;rfl
def Zt.V9 (C:Zt) (i:ℤ):Prop:=∀ x:C.obj i,C.d i (i+1) x=0->∃ y:C.obj (i-1),C.d (i-1) i y=x
def Zt.IsExact (C:Zt):Prop:=∀ i:ℤ,C.V9 i
lemma Zt.isExact_at_any {C:Zt} (hC:C.IsExact) {i j k:ℤ} (z:i+1=j) (q:j+1=k) (x:C.obj j) (hx:C.d j k x=0):∃ y:C.obj i,C.d i j y=x:=by
 have hx':C.d j (j+1) x=0:=by rw[q];exact hx
 obtain ⟨y,hy⟩:=hC j x hx'
 have hi:j-1=i:=by omega
 exact ⟨C.JM hi y,by rw[C.d_eqHom,hy]⟩
structure Qj (C D:Zt) where
 f:∀ i,C.obj i→ₗ[VP] D.obj i
 comm:∀ i j x,f j (C.d i j x)=D.d i j (f i x)
def Qj.ZR {C D:Zt} (q:Qj C D):Prop:=(∀ i (y:D.obj i),D.d i (i+1) y=0->∃ x:C.obj i,C.d i (i+1) x=0/\∃ z:D.obj (i-1),D.d (i-1) i z=y-q.f i x) ∧
 (∀ i (x:C.obj i),C.d i (i+1) x=0->(∃ z:D.obj (i-1),D.d (i-1) i z=q.f i x)->∃ w:C.obj (i-1),C.d (i-1) i w=x)
lemma Qj.isExact_iff_of_isQis {C D:Zt} (q:Qj C D) (h:q.ZR):C.IsExact<->D.IsExact:=by
 constructor
 ·intro hC i y hy;obtain ⟨x,hx,z,hz⟩:=h.1 i y hy;obtain ⟨w,hw⟩:=hC i x hx;refine ⟨z+q.f (i-1) w,?_⟩;rw[Xx,hz,<-q.comm,hw,jq]
 ·intro hD i x hx
  have j:D.d i (i+1) (q.f i x)=0:=by rw[<-q.comm,hx,VZ]
  exact h.2 i x hx (hD i (q.f i x) j)
abbrev Qj.cone {C D:Zt} (z:Qj C D):Zt where
 obj i:=C.obj (i+1)×D.obj i
 d i j:=if h:i+1=j then
   {toFun:=fun p=>(-C.d (i+1) (j+1) p.1,z.f j (C.JM h p.1)+D.d i j p.2)
    map_add':=fun p q=>by
     apply Xr
     ·simp[jU]
     ·simp[add_add_add_comm]
    map_smul':=fun c p=>by
     apply Xr
     ·simp
     ·simp[ql] }
  else 0
 shape i j h:=X7 h
 d_sq i j k p:=by
  by_cases h1:i+1=j
  ·by_cases h2:j+1=k
   ·subst h1;subst h2;simp only[↓reduceDIte,LinearMap.coe_mk,AddHom.coe_mk,Zt.eqHom_refl];apply Xr
    ·change -C.d (i+1+1) (i+1+1+1) (-C.d (i+1) (i+1+1) p.1)=0;rw[qT,C.d_sq,jL,jL]
    ·change z.f (i+1+1) (-C.d (i+1) (i+1+1) p.1)+D.d (i+1) (i+1+1) (z.f (i+1) p.1+D.d i (i+1) p.2)=0;rw[qT,Xx,D.d_sq,Xo,z.comm,neg_add_cancel]
   ·simp[X7 h2]
  ·simp[X7 h1]
lemma Qj.cone_d_apply {C D:Zt} (q:Qj C D) {i j:ℤ} (h:i+1=j) (p:C.obj (i+1)×D.obj i):q.cone.d i j p=(-C.d (i+1) (j+1) p.1,q.f j (C.JM h p.1)+D.d i j p.2):=by simp only[Qj.cone,X6 h];rfl
lemma Qj.isQis_iff_cone_isExact {C D:Zt} (v:Qj C D):v.ZR<->v.cone.IsExact:=by
 constructor
 ·intro ⟨hsurj,hinj⟩ i ⟨x,y⟩ hxy;rw[v.cone_d_apply rfl] at hxy;simp only[Zt.eqHom_refl] at hxy;have hx:C.d (i+1) (i+1+1) x=0:=neg_eq_zero.1 (VV Prod.fst hxy);have hy:v.f (i+1) x+D.d i (i+1) y=0:=VV Prod.snd hxy;have h:D.d i (i+1) (-y)=v.f (i+1) x:=(by rw[qT,eq_neg_of_add_eq_zero_right hy,neg_neg])
  have b:i=i+1-1:=by omega
  obtain ⟨w,hw⟩:=hinj (i+1) x hx ⟨D.JM b (-y),by rw[D.d_eqHom,h]⟩;let w':C.obj i:=C.JM b.symm w
  have hw':C.d i (i+1) w'=x:=by rw[C.d_eqHom,hw]
  have hy':D.d i (i+1) (y+v.f i w')=0:=(by rw[Xx,<-v.comm,hw',jU (D.d i (i+1) y)];exact hy);obtain ⟨a,e,z,hz⟩:=hsurj i (y+v.f i w') hy'
  have q:i=i-1+1:=by omega
  refine ⟨(C.JM q (-w'+a),z),?_⟩;rw[v.cone_d_apply q.symm];apply Xr
  ·change -C.d (i-1+1) (i+1) (C.JM q (-w'+a))=x;rw[C.d_eqHom,Xx,qT,e,Xo,neg_neg,hw']
  ·change v.f i (C.JM q.symm (C.JM q (-w'+a)))+D.d (i-1) i z=y;rw[C.eqHom_trans,C.eqHom_refl,Xx,qT,hz];abel
 ·intro c;refine ⟨?_,?_⟩
  ·intro i y hy
   have h0:v.cone.d i (i+1) (0,y)=0:=by
    rw[v.cone_d_apply rfl];apply Xr
    ·change -C.d (i+1) (i+1+1) 0=0;simp
    ·change v.f (i+1) (C.JM rfl 0)+D.d i (i+1) y=0;simp[hy]
   obtain ⟨⟨x,z⟩,hxz⟩:=c i (0,y) h0
   have q:i-1+1=i:=by omega
   rw[v.cone_d_apply q] at hxz;have hx:C.d i (i+1) (C.JM q x)=0:=(by rw[C.d_eqHom];exact neg_eq_zero.1 (VV Prod.fst hxz));have hz:v.f i (C.JM q x)+D.d (i-1) i z=y:=VV Prod.snd hxz;exact ⟨C.JM q x,hx,z,eq_sub_of_add_eq' hz⟩
  ·intro i x hx ⟨z,hz⟩
   have q:i-1+1=i:=by omega
   have h0:v.cone.d (i-1) i (C.JM q.symm x,-z)=0:=by
    rw[v.cone_d_apply q];apply Xr
    ·change -C.d (i-1+1) (i+1) (C.JM q.symm x)=0;rw[C.d_eqHom,hx,jL]
    ·change v.f i (C.JM q (C.JM q.symm x))+D.d (i-1) i (-z)=0;rw[C.eqHom_trans,C.eqHom_refl,qT,hz,add_neg_cancel]
   obtain ⟨⟨w,_⟩,hw⟩:=Zt.isExact_at_any c (i:=i-1 - 1) (j:=i-1) (k:=i)
    (by omega) q (C.JM q.symm x,-z) h0
   have b:i-1 - 1+1=i-1:=by omega
   rw[v.cone_d_apply b] at hw;have g:-C.d (i-1 - 1+1) (i-1+1) w=C.JM q.symm x:=VV Prod.fst hw;refine ⟨-C.JM b w,?_⟩;rw[qT,C.d_eqHom,<-C.eqHom_d q,<-qT,g,C.eqHom_trans,C.eqHom_refl]
structure Z1 (b:ℕ) where
 obj:ℕ->ℤ->Type
 [add:∀ p q,AddCommGroup (obj p q)]
 [mod:∀ p q,Module VP (obj p q)]
 dv:∀ p q₁ q₂,obj p q₁→ₗ[VP] obj p q₂
 dh:∀ p₁ q₁ p₂ q₂,obj p₁ q₁→ₗ[VP] obj p₂ q₂
 Va:∀ p q₁ q₂,q₁+1≠q₂->dv p q₁ q₂=0
 U6:∀ p₁ q₁ p₂ q₂,¬(p₁+1=p₂/\q₁=q₂)->dh p₁ q₁ p₂ q₂=0
 V4:∀ p q₁ q₂ q₃ x,dv p q₂ q₃ (dv p q₁ q₂ x)=0
 V5:∀ p₁ q₁ p₂ q₂ p₃ q₃ x,dh p₂ q₂ p₃ q₃ (dh p₁ q₁ p₂ q₂ x)=0
 comm:∀ p₁ p₂ q₁ q₂ x,
  dv p₂ q₁ q₂ (dh p₁ q₁ p₂ q₁ x)=dh p₁ q₂ p₂ q₂ (dv p₁ q₁ q₂ x)
 YI:∀ p q,b < p->Subsingleton (obj p q)
instance {b:ℕ} (X:Z1 b) (p:ℕ) (q:ℤ):AddCommGroup (X.obj p q):=X.add p q
instance {b:ℕ} (X:Z1 b) (p:ℕ) (q:ℤ):Module VP (X.obj p q):=X.mod p q
def Z1.QJ {b:ℕ} (X:Z1 b) (p:ℕ) {q₁ q₂:ℤ} (h:q₁=q₂):X.obj p q₁→ₗ[VP] X.obj p q₂:=h ▸ LinearMap.id
@[simp] lemma Z1.eqHomQ_refl {b:ℕ} (X:Z1 b) (p:ℕ) {q:ℤ} (x:X.obj p q):X.QJ p rfl x=x:=rfl
lemma Z1.eqHomQ_trans {b:ℕ} (X:Z1 b) (p:ℕ) {q₁ q₂ q₃:ℤ} (h1:q₁=q₂) (h2:q₂=q₃) (x:X.obj p q₁):X.QJ p h2 (X.QJ p h1 x)=X.QJ p (h1.trans h2) x:=by subst h1;subst h2;rfl
lemma Z1.dv_eqHomQ {b:ℕ} (X:Z1 b) (p:ℕ) {q₁ q q₂:ℤ} (h:q₁=q) (x:X.obj p q₁):X.dv p q q₂ (X.QJ p h x)=X.dv p q₁ q₂ x:=by subst h;rfl
lemma Z1.eqHomQ_dv {b:ℕ} (X:Z1 b) (p:ℕ) {q₁ q₂ q:ℤ} (h:q₂=q) (x:X.obj p q₁):X.QJ p h (X.dv p q₁ q₂ x)=X.dv p q₁ q x:=by subst h;rfl
lemma Z1.dh_eqHomQ {b:ℕ} (X:Z1 b) {p₁ p₂:ℕ} {q₁ q q₂:ℤ} (h:q₁=q) (x:X.obj p₁ q₁):X.dh p₁ q p₂ q₂ (X.QJ p₁ h x)=X.dh p₁ q₁ p₂ q₂ x:=by subst h;rfl
lemma Z1.eqHomQ_dh {b:ℕ} (X:Z1 b) {p₁ p₂:ℕ} {q₁ q₂ q:ℤ} (h:q₂=q) (x:X.obj p₁ q₁):X.QJ p₂ h (X.dh p₁ q₁ p₂ q₂ x)=X.dh p₁ q₁ p₂ q x:=by subst h;rfl
lemma Z1.comm_eq {b:ℕ} (X:Z1 b) {p₁ p₂:ℕ} {q₁ q₂ q₃ q₄:ℤ} (z:q₁=q₂) (q:q₃=q₄) (x:X.obj p₁ q₁):X.dv p₂ q₂ q₄ (X.dh p₁ q₁ p₂ q₂ x)=X.dh p₁ q₃ p₂ q₄ (X.dv p₁ q₁ q₃ x):=by subst z;subst q;exact X.comm p₁ p₂ q₁ q₃ x
structure JF {b:ℕ} (X Y:Z1 b) where
 f:∀ p q,X.obj p q→ₗ[VP] Y.obj p q
 comm_v:∀ p q₁ q₂ x,f p q₂ (X.dv p q₁ q₂ x)=Y.dv p q₁ q₂ (f p q₁ x)
 comm_h:∀ p₁ q₁ p₂ q₂ x,f p₂ q₂ (X.dh p₁ q₁ p₂ q₂ x)=Y.dh p₁ q₁ p₂ q₂ (f p₁ q₁ x)
abbrev Z1.col {b:ℕ} (X:Z1 b) (p:ℕ):Zt where
 obj q:=X.obj p q
 d q₁ q₂:=X.dv p q₁ q₂
 shape q₁ q₂ h:=X.Va p q₁ q₂ h
 d_sq q₁ q₂ q₃ x:=X.V4 p q₁ q₂ q₃ x
def JF.col {b:ℕ} {X Y:Z1 b} (z:JF X Y) (p:ℕ):Qj (X.col p) (Y.col p) where
 f q:=z.f p q
 comm q₁ q₂ x:=z.comm_v p q₁ q₂ x
def Z1.RowExact {b:ℕ} (X:Z1 b) (q:ℤ):Prop:=(∀ x:X.obj 0 q,X.dh 0 q 1 q x=0->x=0) ∧
 (∀(p:Fin (b+1)),0 < p.val->∀ x:X.obj p.val q,X.dh p.val q (p.val+1) q x=0->∃ y:X.obj (p.val-1) q,X.dh (p.val-1) q p.val q y=x)
abbrev Z1.tot {b:ℕ} (X:Z1 b):Zt where
 obj n:=(p:Fin (b+1))->X.obj p.val (n-p.val)
 d n m:=if n+1=m then
   {toFun:=fun x p=>((-1:VP)^p.val)•X.dv p.val (n-p.val) (m-p.val) (x p)+if hp:0 < p.val then X.dh (p.val-1) (n-(p.val-1:ℕ)) p.val (m-p.val) (x ⟨p.val-1,by omega⟩)
     else 0
    map_add':=fun x y=>by
     funext p;simp only[qF,Xx,ql];split_ifs <;> abel
    map_smul':=fun c x=>by
     funext p;simp only[qi,Xg,qN,ql];split_ifs
     ·rw[smul_comm]
     ·simp only[X8,smul_comm ((-1:VP)^p.val) c] }
  else 0
 shape n m h:=X1 h
 d_sq n m k x:=by
  by_cases h1:n+1=m
  ·by_cases h2:m+1=k
   ·subst h1;subst h2;funext p;simp only[↓reduceIte,LinearMap.coe_mk,AddHom.coe_mk,qr,Xx,Xg];rw[X.V4,X8,XK]
    by_cases hp:0 < p.val
    ·rw[X6 hp,X6 hp]
     have j:X.dh (p.val-1) (n+1 - ↑(p.val-1)) p.val (n+1+1 - ↑p.val) (if w:0 < p.val-1 then X.dh (p.val-1 - 1) (n - ↑(p.val-1 - 1)) (p.val-1) (n+1 - ↑(p.val-1)) (x ⟨p.val-1 - 1,by omega⟩) else 0)=0:=by
      split_ifs with w
      ·exact X.V5 _ _ _ _ _ _ _
      ·exact VZ _
     rw[j,Xo]
     have z:=X.comm_eq (p₁:=p.val-1) (p₂:=p.val)
      (q₁:=n - ↑(p.val-1)) (q₂:=n+1 - ↑p.val)
      (q₃:=n+1 - ↑(p.val-1)) (q₄:=n+1+1 - ↑p.val)
      (by omega) (by omega) (x ⟨p.val-1,by omega⟩)
     rw[z,<-qY];have q:(-1:VP)^p.val+(-1:VP)^(p.val-1)=0:=(by obtain ⟨r,hr⟩:=qR (qG hp);rw[hr,zo,jz];ring);rw[q,j4]
    ·rw[X7 hp,X7 hp,VZ,X8,Xo]
   ·simp[X1 h2]
  ·simp[X1 h1]
lemma Z1.tot_d_apply {b:ℕ} (X:Z1 b) {n m:ℤ} (h:n+1=m) (x:X.tot.obj n) (p:Fin (b+1)):X.tot.d n m x p=((-1:VP)^p.val)•X.dv p.val (n-p.val) (m-p.val) (x p)+if hp:0 < p.val then X.dh (p.val-1) (n-(p.val-1:ℕ)) p.val (m-p.val) (x ⟨p.val-1,by omega⟩) else 0:=by simp only[Z1.tot,Xc h];rfl
def JF.tot {b:ℕ} {X Y:Z1 b} (z:JF X Y):Qj X.tot Y.tot where
 f n:=
  {toFun:=fun x p=>z.f p.val (n-p.val) (x p)
   map_add':=fun x y=>by funext p;exact Xx _ _ _
   map_smul':=fun c x=>by funext p;exact Xg _ _ _ }
 comm n m x:=by
  by_cases h:n+1=m
  ·funext p;change z.f p.val (m-p.val) (X.tot.d n m x p)=Y.tot.d n m (show Y.tot.obj n from fun q=>z.f q.val (n-q.val) (x q)) p;rw[X.tot_d_apply h,Y.tot_d_apply h,Xx,Xg,z.comm_v];congr 1;split_ifs with hp
   ·exact z.comm_h _ _ _ _ _
   ·exact VZ _
  ·rw[X.tot.shape n m h,Y.tot.shape n m h];funext p;change z.f p.val (m-p.val) 0=0;exact VZ _
lemma Z1.tot_isExact_of_cols {b:ℕ} (X:Z1 b) (s:∀ p:Fin (b+1),(X.col p.val).IsExact):X.tot.IsExact:=by
 intro n x hx;dsimp only[Z1.tot] at x
 have e:∀(k:ℕ) (hk:k<=b+1),∃ y:(p:Fin k)->X.obj p.val (n-1 - p.val),∀ p:Fin k,((-1:VP)^p.val)•X.dv p.val (n-1 - p.val) (n-p.val) (y p)+(if hp:0 < p.val then X.dh (p.val-1) (n-1 - ↑(p.val-1)) p.val (n-p.val) (y ⟨p.val-1,by omega⟩) else 0)=x ⟨p.val,by omega⟩:=by
  intro k
  induction k with
  | zero=>intro _;exact ⟨fun p=>Fin.elim0 p,fun p=>Fin.elim0 p⟩
  | succ k ih=>
   intro hk;obtain ⟨y,hy⟩:=ih (by omega)
   let z:X.obj k (n-k):=if q:0 < k then X.dh (k-1) (n-1 - ↑(k-1)) k (n-k) (y ⟨k-1,by omega⟩)
    else 0
   let c:X.obj k (n-k):=((-1:VP)^k)•(x ⟨k,hk⟩ - z)
   have H0:X.dv k (n-k) (n-k+1) c=0:=by
    simp only[c,Xg,qj];have f:X.tot.d n (n+1) x ⟨k,hk⟩=0:=X4 hx ⟨k,hk⟩;rw[X.tot_d_apply rfl] at f
    have H1:n+1-(k:ℤ)=n-(k:ℤ)+1:=by omega
    have hx_k':((-1:VP)^k)•X.dv k (n-k) (n-k+1) (x ⟨k,hk⟩)+(if q:0 < k then X.dh (k-1) (n - ↑(k-1)) k (n-k+1) (x ⟨k-1,by omega⟩) else 0)=0:=by
     have:=VV (X.QJ k H1) f
     rw[VZ,Xx,Xg,X.eqHomQ_dv] at this
     by_cases q:0 < k
     ·rw[X6 q,X.eqHomQ_dh] at this
      simpa only [X6 q] using this
     ·rw[X7 q,VZ] at this
      simpa only [X7 q] using this
    by_cases q:0 < k
    ·rw[X6 q] at hx_k'
     have l:X.dv k (n-k) (n-k+1) z=X.dh (k-1) (n - ↑(k-1)) k (n-k+1) (X.dv (k-1) (n-1 - ↑(k-1)) (n - ↑(k-1)) (y ⟨k-1,by omega⟩)):=by
      simp only[z,X6 q]
      exact X.comm_eq (p₁:=k-1) (p₂:=k)
       (q₁:=n-1 - ↑(k-1)) (q₂:=n - ↑k) (q₃:=n - ↑(k-1)) (q₄:=n - ↑k+1)
       (by omega) (by omega) (y ⟨k-1,by omega⟩)
     have w:=hy ⟨k-1,by omega⟩;simp only[j9] at w
     have v:X.dh (k-1) (n - ↑(k-1)) k (n-k+1) (x ⟨k-1,by omega⟩)=((-1:VP)^(k-1))•X.dv k (n-k) (n-k+1) z:=by
      rw[<-w,Xx,Xg,l]
      have u:X.dh (k-1) (n - ↑(k-1)) k (n-k+1) (if hp:0 < k-1 then X.dh (k-1 - 1) (n-1 - ↑(k-1 - 1)) (k-1) (n - ↑(k-1)) (y ⟨k-1 - 1,by omega⟩) else 0)=0:=by
       split_ifs with hp
       ·exact X.V5 _ _ _ _ _ _ _
       ·exact VZ _
      rw[u,Xo]
     rw[v] at hx_k';have h:(-1:VP)^(k-1)=-((-1:VP)^k):=(by obtain ⟨r,hr⟩:=qR (qG q);rw[hr,zo,jz];ring);rw[h,neg_smul,<-zC,<-smul_sub] at hx_k';exact hx_k'
    ·rw[X7 q,Xo] at hx_k';simp only[z,X7 q,VZ,jT];exact hx_k'
   obtain ⟨yk,t⟩:=Zt.isExact_at_any (s ⟨k,hk⟩) (i:=n-1 - k) (j:=n-k) (k:=n-k+1)
    (by omega) rfl c H0
   dsimp only[Z1.col] at yk t
   let y':(p:Fin (k+1))->X.obj p.val (n-1 - p.val):=fun p=>if a:p.val < k then y ⟨p.val,a⟩
    else
     have m:k=p.val:=by have:=p.isLt;omega
     m ▸ yk
   refine ⟨y',?_⟩;intro p
   by_cases a:p.val < k
   ·have h1:y' p=y ⟨p.val,a⟩:=X6 a;rw[h1];have g:=hy ⟨p.val,a⟩;simp only[j9] at g
    by_cases hp:0 < p.val
    ·have h2:y' ⟨p.val-1,by omega⟩=y ⟨p.val-1,by omega⟩:=X6 (by simp;omega);rw[X6 hp,h2]
     simpa only [X6 hp] using g
    ·rw[X7 hp]
     simpa only [X7 hp] using g
   ·have m:p=⟨k,qO k⟩:=XS (by have:=p.isLt;simp;omega);subst m;have h1:y' ⟨k,qO k⟩=yk:=X7 (qM k)
    change ((-1:VP)^k)•X.dv k (n-1 - k) (n-k) (y' ⟨k,qO k⟩)+(if hp:0 < k then X.dh (k-1) (n-1 - ↑(k-1)) k (n-k) (y' ⟨k-1,by omega⟩)
      else 0)=x ⟨k,hk⟩
    rw[h1,t];simp only[c,Xl,<-qD]
    have o:(-1:VP)*(-1:VP)=1:=by norm_num
    rw[o,zH,Xu]
    by_cases q:0 < k
    ·have h2:y' ⟨k-1,by omega⟩=y ⟨k-1,by omega⟩:=X6 (by simp;omega);rw[X6 q,h2];simp[z,X6 q]
    ·rw[X7 q];simp[z,X7 q]
 obtain ⟨y,hy⟩:=e (b+1) zG;refine ⟨y,?_⟩;funext p;change X.tot.d (n-1) n (show X.tot.obj (n-1) from y) p=x p;rw[X.tot_d_apply (by omega)];exact hy p
abbrev JF.vCone {b:ℕ} {X Y:Z1 b} (z:JF X Y):Z1 b where
 obj p q:=(z.col p).cone.obj q
 dv p q₁ q₂:=(z.col p).cone.d q₁ q₂
 dh p₁ q₁ p₂ q₂:=
  {toFun:=fun w=>(X.dh p₁ (q₁+1) p₂ (q₂+1) w.1,Y.dh p₁ q₁ p₂ q₂ w.2)
   map_add':=fun a c=>by
    apply Xr
    ·exact Xx (X.dh p₁ (q₁+1) p₂ (q₂+1)) a.1 c.1
    ·exact Xx (Y.dh p₁ q₁ p₂ q₂) a.2 c.2
   map_smul':=fun c a=>by
    apply Xr
    ·exact Xg (X.dh p₁ (q₁+1) p₂ (q₂+1)) c a.1
    ·exact Xg (Y.dh p₁ q₁ p₂ q₂) c a.2 }
 Va p q₁ q₂ h:=(z.col p).cone.shape q₁ q₂ h
 U6 p₁ q₁ p₂ q₂ h:=by
  apply qK;intro w;apply Xr
  ·change X.dh p₁ (q₁+1) p₂ (q₂+1) w.1=0;rw[X.U6 p₁ (q₁+1) p₂ (q₂+1) (by omega)];rfl
  ·change Y.dh p₁ q₁ p₂ q₂ w.2=0;rw[Y.U6 p₁ q₁ p₂ q₂ h];rfl
 V4 p q₁ q₂ q₃ x:=(z.col p).cone.d_sq q₁ q₂ q₃ x
 V5 p₁ q₁ p₂ q₂ p₃ q₃ x:=by
  apply Xr
  ·exact X.V5 _ _ _ _ _ _ _
  ·exact Y.V5 _ _ _ _ _ _ _
 comm p₁ p₂ q₁ q₂ x:=by
  by_cases j:q₁+1=q₂
  ·subst j;change (z.col p₂).cone.d q₁ (q₁+1) (X.dh p₁ (q₁+1) p₂ (q₁+1) x.1,Y.dh p₁ q₁ p₂ q₁ x.2)=(X.dh p₁ (q₁+1+1) p₂ (q₁+1+1) ((z.col p₁).cone.d q₁ (q₁+1) x).1,Y.dh p₁ (q₁+1) p₂ (q₁+1) ((z.col p₁).cone.d q₁ (q₁+1) x).2);rw[(z.col p₂).cone_d_apply rfl,(z.col p₁).cone_d_apply rfl];apply Xr
   ·change -X.dv p₂ (q₁+1) (q₁+1+1) (X.dh p₁ (q₁+1) p₂ (q₁+1) x.1)=X.dh p₁ (q₁+1+1) p₂ (q₁+1+1) (-X.dv p₁ (q₁+1) (q₁+1+1) x.1);rw[qT,X.comm]
   ·change z.f p₂ (q₁+1) (X.dh p₁ (q₁+1) p₂ (q₁+1) x.1)+Y.dv p₂ q₁ (q₁+1) (Y.dh p₁ q₁ p₂ q₁ x.2)=Y.dh p₁ (q₁+1) p₂ (q₁+1) (z.f p₁ (q₁+1) x.1+Y.dv p₁ q₁ (q₁+1) x.2);rw[Xx,z.comm_h,Y.comm]
  ·change (z.col p₂).cone.d q₁ q₂ (X.dh p₁ (q₁+1) p₂ (q₁+1) x.1,Y.dh p₁ q₁ p₂ q₁ x.2)=(X.dh p₁ (q₂+1) p₂ (q₂+1) ((z.col p₁).cone.d q₁ q₂ x).1,Y.dh p₁ q₂ p₂ q₂ ((z.col p₁).cone.d q₁ q₂ x).2);rw[(z.col p₂).cone.shape q₁ q₂ j,(z.col p₁).cone.shape q₁ q₂ j];apply Xr
   ·change 0=X.dh p₁ (q₂+1) p₂ (q₂+1) 0;simp
   ·change 0=Y.dh p₁ q₂ p₂ q₂ 0;simp
 YI p q hp:=by
  have:=X.YI p (q+1) hp
  have:=Y.YI p q hp
  change Subsingleton (X.obj p (q+1)×Y.obj p q);exact inferInstance
lemma JF.tot_isQis_of_cols {b:ℕ} {X Y:Z1 b} (e:JF X Y) (H0:∀ p:Fin (b+1),(e.col p.val).ZR):e.tot.ZR:=by
 rw[Qj.isQis_iff_cone_isExact];have l:e.vCone.tot.IsExact:=e.vCone.tot_isExact_of_cols fun p=>(e.col p.val).isQis_iff_cone_isExact.1 (H0 p)
 have a:∀(n:ℤ) (p:Fin (b+1)),n-(p.val:ℤ)+1=n+1-(p.val:ℤ):=fun _ _=>by omega
 let ψ:Qj e.vCone.tot e.tot.cone:=
  {f:=fun n=>
    {toFun:=fun z=>(fun p=>((-1:VP)^p.val)•X.QJ p.val (a n p) (z p).1,fun p=>(z p).2)
     map_add':=fun z1 z2=>by
      apply Xr
      ·funext p;dsimp only[Z1.tot,JF.vCone,Qj.cone,Z1.col] at z1 z2 ⊢;change ((-1:VP)^p.val)•X.QJ p.val (a n p) ((z1 p).1+(z2 p).1)=((-1:VP)^p.val)•X.QJ p.val (a n p) (z1 p).1+((-1:VP)^p.val)•X.QJ p.val (a n p) (z2 p).1;rw[Xx,ql]
      ·funext p;rfl
     map_smul':=fun c z=>by
      apply Xr
      ·funext p;dsimp only[Z1.tot,JF.vCone,Qj.cone,Z1.col] at z ⊢;change ((-1:VP)^p.val)•X.QJ p.val (a n p) (c•(z p).1)=c•(((-1:VP)^p.val)•X.QJ p.val (a n p) (z p).1);rw[Xg,smul_comm]
      ·funext p;rfl }
   comm:=fun n m z=>by
    by_cases s:n+1=m
    ·subst s
     have g:=e.tot.cone_d_apply (i:=n) (j:=n+1) rfl
      (fun p=>((-1:VP)^p.val)•X.QJ p.val (a n p) (z p).1,fun p=>(z p).2)
     change (fun p=>((-1:VP)^p.val)•X.QJ p.val (a (n+1) p) (e.vCone.tot.d n (n+1) z p).1,fun p=>(e.vCone.tot.d n (n+1) z p).2)=e.tot.cone.d n (n+1) (fun p=>((-1:VP)^p.val)•X.QJ p.val (a n p) (z p).1,fun p=>(z p).2);rw[g];apply Xr
     ·funext p;change ((-1:VP)^p.val)•X.QJ p.val (a (n+1) p) (e.vCone.tot.d n (n+1) z p).1=-(X.tot.d (n+1) (n+1+1) (fun q=>((-1:VP)^q.val)•X.QJ q.val (a n q) (z q).1) p);rw[e.vCone.tot_d_apply rfl,X.tot_d_apply rfl];have h:(e.vCone.dv p.val (n - ↑p.val) (n+1 - ↑p.val) (z p))=(-X.dv p.val (n - ↑p.val+1) (n+1 - ↑p.val+1) (z p).1,e.f p.val (n+1 - ↑p.val) (X.QJ p.val (a n p) (z p).1)+Y.dv p.val (n - ↑p.val) (n+1 - ↑p.val) (z p).2):=(e.col p.val).cone_d_apply (a n p) (z p);rw[h];have H5:((-1:VP)^p.val)*((-1:VP)^p.val)=1:=(by rw[<-qD];norm_num);have h1:((-1:VP)^p.val)•X.QJ p.val (a (n+1) p) (((-1:VP)^p.val)•(-X.dv p.val (n - ↑p.val+1) (n+1 - ↑p.val+1) (z p).1))=-(((-1:VP)^p.val)•X.dv p.val (n+1 - ↑p.val) (n+1+1 - ↑p.val) (((-1:VP)^p.val)•X.QJ p.val (a n p) (z p).1)):=(by rw[Xg,qT,X.eqHomQ_dv,Xg,X.dv_eqHomQ,smul_neg,smul_neg,Xl])
      by_cases hp:0 < p.val
      ·simp only[X6 hp,Prod.fst_add,j5,Xx,ql,neg_add,h1];congr 1
       change ((-1:VP)^p.val)•X.QJ p.val (a (n+1) p)
         (X.dh (p.val-1) (n - ↑(p.val-1)+1) p.val (n+1 - ↑p.val+1) (z ⟨p.val-1,by omega⟩).1) =
        -(X.dh (p.val-1) (n+1 - ↑(p.val-1)) p.val (n+1+1 - ↑p.val) (((-1:VP)^(p.val-1))•X.QJ (p.val-1) (a n ⟨p.val-1,by omega⟩) (z ⟨p.val-1,by omega⟩).1))
       rw[X.eqHomQ_dh,Xg,X.dh_eqHomQ];have o:(-1:VP)^p.val=-((-1:VP)^(p.val-1)):=(by obtain ⟨r,hr⟩:=qR (qG hp);rw[hr,zo,jz];ring);rw[o,neg_smul]
      ·simp only[X7 hp,Xo,j5,h1]
     ·funext p;change (e.vCone.tot.d n (n+1) z p).2=e.f p.val (n+1 - ↑p.val) (((-1:VP)^p.val)•X.QJ p.val (a n p) (z p).1)+Y.tot.d n (n+1) (fun q=>(z q).2) p;rw[e.vCone.tot_d_apply rfl,Y.tot_d_apply rfl];have h:(e.vCone.dv p.val (n - ↑p.val) (n+1 - ↑p.val) (z p))=(-X.dv p.val (n - ↑p.val+1) (n+1 - ↑p.val+1) (z p).1,e.f p.val (n+1 - ↑p.val) (X.QJ p.val (a n p) (z p).1)+Y.dv p.val (n - ↑p.val) (n+1 - ↑p.val) (z p).2):=(e.col p.val).cone_d_apply (a n p) (z p);rw[h,Xg]
      by_cases hp:0 < p.val
      ·simp only[X6 hp,Prod.snd_add,Prod.smul_snd,ql];abel
      ·simp only[X7 hp,Xo,Prod.smul_snd,ql]
    ·rw[e.vCone.tot.shape n m s,e.tot.cone.shape n m s];simp only[jY];apply Xr
     ·funext p;change ((-1:VP)^p.val)•X.QJ p.val (a m p) 0=0;simp
     ·funext p;rfl }
 have k:∀ n,Bijective (ψ.f n):=by
  intro n;constructor
  ·intro z1 z2 H4;have h1:=VV Prod.fst H4;have h2:=VV Prod.snd H4;funext p;apply Xr
   ·have H2:=X4 h1 p;dsimp only[ψ,LinearMap.coe_mk,AddHom.coe_mk] at H2;have hu:(-1:VP)^p.val≠0:=pow_ne_zero _ (by norm_num);have heq':X.QJ p.val (a n p) (z1 p).1=X.QJ p.val (a n p) (z2 p).1:=smul_right_injective _ hu H2
    have:=VV (X.QJ p.val (a n p).symm) heq'
    dsimp only[Z1.tot,JF.vCone,Qj.cone,Z1.col] at this ⊢;rw[X.eqHomQ_trans,X.eqHomQ_refl,X.eqHomQ_trans,X.eqHomQ_refl] at this;exact this
   ·exact X4 h2 p
  ·intro ⟨u,v⟩;refine ⟨fun p=>(X.QJ p.val (a n p).symm (((-1:VP)^p.val)•u p),v p),?_⟩;apply Xr
   ·funext p
    change ((-1:VP)^p.val)•X.QJ p.val (a n p)
      (X.QJ p.val (a n p).symm (((-1:VP)^p.val)•u p))=u p
    rw[X.eqHomQ_trans,X.eqHomQ_refl,Xl,<-qD]
    have t:(-1:VP)*(-1:VP)=1:=by norm_num
    rw[t,zH,Xu]
   ·funext p;rfl
 have H1:ψ.ZR:=by
  refine ⟨?_,?_⟩
  ·intro i y hy;obtain ⟨x,rfl⟩:=(k i).2 y;refine ⟨x,(k (i+1)).1 (by rw[ψ.comm,hy,VZ]),0,?_⟩;simp only[VZ,q9]
  ·intro i x _ ⟨z,hz⟩;obtain ⟨w,rfl⟩:=(k (i-1)).2 z;exact ⟨w,(k i).1 (by rw[ψ.comm,hz])⟩
 exact (ψ.isExact_iff_of_isQis H1).1 l
lemma Z1.tot_isExact_of_rows {b:ℕ} (X:Z1 b) (t:∀ q:ℤ,X.RowExact q):X.tot.IsExact:=by
 intro n x hx;dsimp only[Z1.tot] at x
 have H2:∀(r:ℕ) (hr:r<=b),∃ y:(p:Fin (b+1))->X.obj p.val (n-1 - p.val),(y ⟨b,qO b⟩=0)/\(∀(p:Fin (b+1)),b-r < p.val->((-1:VP)^p.val)•X.dv p.val (n-1 - p.val) (n-p.val) (y p)+X.dh (p.val-1) (n-1 - ↑(p.val-1)) p.val (n-p.val) (y ⟨p.val-1,by omega⟩)=x p):=by
  intro r
  induction r with
  | zero=>
   intro _;refine ⟨fun _=>0,rfl,fun p hp=>by omega⟩
  | succ r ih=>
   intro hr;obtain ⟨y,H8,hy⟩:=ih (by omega);let k:ℕ:=b-r
   have m:0 < k:=by omega
   have H1:k < b+1:=by omega
   let pk:Fin (b+1):=⟨k,H1⟩;let a:X.obj k (n-k):=x pk-((-1:VP)^k)•X.dv k (n-1 - k) (n-k) (y pk)
   have e:X.dh k (n-k) (k+1) (n-k) a=0:=by
    simp only[a,qj,Xg]
    by_cases He:k=b
    ·have:=X.YI (k+1) (n-k) (by omega)
     exact XM _ _
    ·let j:Fin (b+1):=⟨k+1,by omega⟩;have l:=hy j (by simp[j,k]);have f:X.tot.d n (n+1) x j=0:=X4 hx j;rw[X.tot_d_apply rfl] at f;simp only[X6 (by simp[j]:0 < j.val)] at f;have w:=VV (fun v=>((-1:VP)^(k+1))•X.dv (k+1) (n - ↑(k+1)) (n-k) v) l;simp only[j,j9,Xx,Xg,X.V4,X8,XK] at w
     have g:=X.comm_eq (p₁:=k) (p₂:=k+1)
      (q₁:=n-1 - k) (q₂:=n - ↑(k+1)) (q₃:=n-k) (q₄:=n-k)
      (by omega) rfl (y pk)
     have hstep':((-1:VP)^(k+1))•X.dh k (n-k) (k+1) (n-k) (X.dv k (n-1 - k) (n-k) (y pk))=((-1:VP)^(k+1))•X.dv (k+1) (n - ↑(k+1)) (n-k) (x j):=(by change ((-1:VP)^(k+1))•X.dv (k+1) (n - ↑(k+1)) (n-k) (X.dh k (n-1 - k) (k+1) (n - ↑(k+1)) (y pk))=((-1:VP)^(k+1))•X.dv (k+1) (n - ↑(k+1)) (n-k) (x j) at w;rw[g] at w;exact w)
     have c:n+1-(↑(k+1):ℤ)=n-(k:ℤ):=by omega
     have hx1':((-1:VP)^(k+1))•X.dv (k+1) (n - ↑(k+1)) (n-k) (x j)+X.dh k (n-k) (k+1) (n-k) (x pk)=0:=by
      have z:=VV (X.QJ (k+1) c) f;rw[VZ,Xx,Xg] at z;have Hd:X.QJ (k+1) c (X.dv (k+1) (n - ↑(k+1)) (n+1 - ↑(k+1)) (x j))=X.dv (k+1) (n - ↑(k+1)) (n-k) (x j):=X.eqHomQ_dv _ c _;have Hc:X.QJ (k+1) c (X.dh k (n - ↑k) (k+1) (n+1 - ↑(k+1)) (x pk))=X.dh k (n - ↑k) (k+1) (n-k) (x pk):=X.eqHomQ_dh c _
      have h:(j.val-1:ℕ)=k:=by simp[j]
      have H7:(⟨j.val-1,by omega⟩:Fin (b+1))=pk:=XS h
      change ((-1:VP)^(k+1))•X.QJ (k+1) c
        (X.dv (k+1) (n - ↑(k+1)) (n+1 - ↑(k+1)) (x j)) +
       X.QJ (k+1) c (X.dh k (n - ↑k) (k+1) (n+1 - ↑(k+1)) (x pk))=0 at z
      rwa [Hd,Hc] at z
     rw[<-hstep'] at hx1';rw[jz,mul_neg_one,neg_smul,jU (-((-1:VP)^k•_)),<-zC] at hx1';exact hx1'
   obtain ⟨H4,H5⟩:=(t (n-k)).2 pk m a e
   have o:n-(k:ℤ)=n-1 - ↑(k-1):=by omega
   let yk1':X.obj (k-1) (n-1 - ↑(k-1)):=X.QJ (k-1) o H4;let y':(p:Fin (b+1))->X.obj p.val (n-1 - p.val):=fun p=>if hp:p.val=k-1 then hp ▸ yk1' else y p;refine ⟨y',?_,?_⟩
   ·simp only[y',X7 (by omega:b≠k-1)];exact H8
   ·intro p hp
    by_cases H9:p.val=k
    ·have H0:p=pk:=XS H9;subst H0
     have h1:y' pk=y pk:=by simp[y',pk,X7 (by omega:k≠k-1)]
     have h2:y' ⟨k-1,by omega⟩=yk1':=by simp[y']
     rw[h1,h2];change ((-1:VP)^k)•X.dv k (n-1 - k) (n-k) (y pk)+X.dh (k-1) (n-1 - ↑(k-1)) k (n-k) (X.QJ (k-1) o H4)=x pk;rw[X.dh_eqHomQ,H5];simp[a]
    ·have Hb:b-r < p.val:=by omega
     have h1:y' p=y p:=by simp[y',X7 (by omega:p.val≠k-1)]
     have h2:y' ⟨p.val-1,by omega⟩=y ⟨p.val-1,by omega⟩:=(by simp[y',X7 (by omega:p.val-1≠k-1)]);rw[h1,h2];exact hy p Hb
 obtain ⟨y,_,hy⟩:=H2 b zG;refine ⟨y,?_⟩;funext p;change X.tot.d (n-1) n (show X.tot.obj (n-1) from y) p=x p;rw[X.tot_d_apply (by omega)]
 by_cases hp:0 < p.val
 ·rw[X6 hp];exact hy p (by omega)
 ·rw[X7 hp,Xo];have Ha:p=⟨0,qp b⟩:=XS (Nat.eq_zero_of_not_pos hp);subst Ha;change ((-1:VP)^0)•X.dv 0 (n-1 - ↑(0:ℕ)) (n - ↑(0:ℕ)) (y ⟨0,qp b⟩)=x ⟨0,qp b⟩;rw[zf,Xu]
  have H6:n-(↑(0:ℕ):ℤ)=n:=by omega
  apply sub_eq_zero.1
  have u:X.QJ 0 H6 (X.dv 0 (n-1 - ↑(0:ℕ)) (n - ↑(0:ℕ)) (y ⟨0,qp b⟩)-x ⟨0,qp b⟩)=0:=by
   apply (t n).1;rw[X.dh_eqHomQ,qj]
   by_cases Hf:b=0
   ·have:=X.YI 1 n (by omega)
    exact XM _ _
   ·let p1:Fin (b+1):=⟨1,by omega⟩;have l:=hy p1 (by simp[p1]);have f:X.tot.d n (n+1) x p1=0:=X4 hx p1;rw[X.tot_d_apply rfl] at f;simp only[p1,j9,X6 (by omega:0 < 1)] at f l;have w:=VV (fun v=>(-1:VP)•X.dv 1 (n - ↑(1:ℕ)) n v) l;simp only[pow_one,Xx,Xg,X.V4,X8,XK] at w
    have g:=X.comm_eq (p₁:=0) (p₂:=1)
     (q₁:=n-1 - ↑(0:ℕ)) (q₂:=n - ↑(1:ℕ)) (q₃:=n - ↑(0:ℕ)) (q₄:=n)
     (by omega) (by omega) (y ⟨0,qp b⟩)
    have hstep':(-1:VP)•X.dh 0 (n - ↑(0:ℕ)) 1 n (X.dv 0 (n-1 - ↑(0:ℕ)) (n - ↑(0:ℕ)) (y ⟨0,qp b⟩))=(-1:VP)•X.dv 1 (n - ↑(1:ℕ)) n (x ⟨1,by omega⟩):=by
     change (-1:VP)•X.dv 1 (n - ↑(1:ℕ)) n
       (X.dh 0 (n-1 - ↑(0:ℕ)) 1 (n - ↑(1:ℕ)) (y ⟨0,qp b⟩)) =
      (-1:VP)•X.dv 1 (n - ↑(1:ℕ)) n (x ⟨1,by omega⟩) at w
     rw[g] at w;exact w
    have z:=VV (X.QJ 1 (show n+1 - ↑(1:ℕ)=n by omega)) f;rw[VZ,Xx,Xg,X.eqHomQ_dv,X.eqHomQ_dh] at z
    have hx1':(-1:VP)•X.dv 1 (n - ↑(1:ℕ)) n (x ⟨1,by omega⟩)+X.dh 0 (n - ↑(0:ℕ)) 1 n (x ⟨0,qp b⟩)=0:=by
     change ((-1:VP)^1)•X.dv 1 (n - ↑(1:ℕ)) n (x ⟨1,by omega⟩) +
      X.dh 0 (n - ↑(0:ℕ)) 1 n (x ⟨0,qp b⟩)=0 at z
     rwa [pow_one] at z
    rw[<-hstep',neg_one_smul,neg_add_eq_zero] at hx1';rw[hx1',q9]
  have s:=VV (X.QJ 0 H6.symm) u;rw[X.eqHomQ_trans,X.eqHomQ_refl,VZ] at s;exact s
def Zk {b:ℕ} (j:Fin (b+1)) (J:Finset (Fin (b+1))):ℕ:=(J.filter (· < j)).card
lemma YX {b:ℕ} {J:Finset (Fin (b+1))} {a c:Fin (b+1)} (ha:a∈J) (hc:c∈J) (d:a≠c):((-1:VP)^Zk a J)*((-1:VP)^Zk c (J.erase a))+((-1:VP)^Zk c J)*((-1:VP)^Zk a (J.erase c))=0:=by
 have q:a < c\/c < a:=lt_or_gt_of_ne d
 have h1:∀ {x y:Fin (b+1)},x∈J->x < y->Zk y (J.erase x)+1=Zk y J:=by
  intro x y hx v;simp only[Zk]
  have w:(J.erase x).filter (· < y)=(J.filter (· < y)).erase x:=(by ext z;simp[and_comm,and_left_comm])
  rw[w,Finset.card_erase_add_one (X3.2 ⟨hx,v⟩)]
 have h2:∀ {x y:Fin (b+1)},y < x->Zk y (J.erase x)=Zk y J:=by
  intro x y j;simp only[Zk];congr 1;ext z;simp only[X3,qB];constructor
  ·rintro ⟨⟨_,hz⟩,hzy⟩;exact ⟨hz,hzy⟩
  ·rintro ⟨hz,hzy⟩;exact ⟨⟨ne_of_lt (hzy.trans j),hz⟩,hzy⟩
 rcases q with hac|hca
 ·rw[h2 hac,<-h1 ha hac,jz];ring
 ·rw[h2 hca,<-h1 hc hca,jz];ring
abbrev Z3 (b p:ℕ):={I:Finset (Fin (b+1)) // I.card=p+1}
lemma Qx {b p:ℕ} (I:Z3 b p):I.1.Nonempty:=Finset.card_pos.1 (by omega)
lemma KQ {b p:ℕ} (h:b < p):IsEmpty (Z3 b p):=by
 refine ⟨fun I=>?_⟩
 have q:I.1.card<=b+1:=by
  simpa [Xn] using qm I.1
 omega
def W4 {b p:ℕ} (α:Z3 b p->VP) (J:Z3 b (p+1)):VP:=∑ j:Fin (b+1),if hj:j∈J.1 then ((-1:VP)^Zk j J.1)*α ⟨J.1.erase j,by rw[VY hj,J.2];omega⟩
 else 0
lemma Yo {b:ℕ} (N:Finset (Fin (b+1))) (u:N.Nonempty) (g:N≠univ):(∀(α:Z3 b 0->VP),(∀ I:Z3 b 0,¬ N⊆I.1->α I=0)->(∀ J:Z3 b 1,W4 α J=0)->∀ I,α I=0)/\(∀(k:ℕ) (α:Z3 b (k+1)->VP),(∀ I,¬ N⊆I.1->α I=0)->(∀ J:Z3 b (k+2),W4 α J=0)->∃ β:Z3 b k->VP,(∀ I,¬ N⊆I.1->β I=0)/\∀ J:Z3 b (k+1),W4 β J=α J):=by
 have Hh:∃ q:Fin (b+1),q∉N:=by
  by_contra hall
  push Not at hall
  apply g;ext j;simp[hall j]
 obtain ⟨q,s⟩:=Hh;constructor
 ·intro α e t I
  by_cases H0:N⊆I.1
  ·have l:q∉I.1:=by
    intro H6;obtain ⟨x,hx⟩:=u;have n:x∈I.1:=H0 hx;obtain ⟨y,hy⟩:=Finset.card_eq_one.1 I.2;rw[hy,XX] at H6 n;exact s (H6 ▸ n ▸ hx)
   let J:Z3 b 1:=⟨insert q I.1,by rw[Xp l,I.2]⟩;have hJ:=t J
   have H2:W4 α J=((-1:VP)^Zk q J.1)*α I:=by
    simp only[W4];rw[VS q]
    ·rw[X6 (jw q I.1)];congr 1;apply VV α;exact VW (z6 l)
    ·intro j _ d
     by_cases hj:j∈J.1
     ·rw[X6 hj];have r:¬ N⊆J.1.erase j:=(by intro o;obtain ⟨x,hx⟩:=u;have n:x∈I.1:=H0 hx;have Hd:j∈I.1:=(XN.1 hj).resolve_left d;obtain ⟨y,hy⟩:=Finset.card_eq_one.1 I.2;rw[hy,XX] at n Hd;exact (qB.1 (o hx)).1 (n.trans Hd.symm));rw[e _ r,Xe]
     ·rw[X7 hj]
    ·intro H9;exact (H9 (VQ q)).elim
   rw[H2] at hJ;exact (mul_eq_zero.1 hJ).resolve_left (pow_ne_zero _ (by norm_num))
  ·exact e I H0
 ·intro k α e t
  let β:Z3 b k->VP:=fun I=>if h:q∉I.1 then ((-1:VP)^Zk q (insert q I.1))*α ⟨insert q I.1,by rw[Xp h,I.2]⟩
   else 0
  refine ⟨β,?_,?_⟩
  ·intro I H0;simp only[β]
   by_cases h:q∉I.1
   ·rw[X6 h];have r:¬ N⊆insert q I.1:=(by intro o;apply H0;intro x hx;exact (XN.1 (o hx)).resolve_left (fun Hg=>s (Hg ▸ hx)));rw[e ⟨insert q I.1,by rw[Xp h,I.2]⟩ r,Xe]
   ·rw[X7 h]
  ·intro J
   by_cases w:q∈J.1
   ·simp only[W4];rw[VS q]
    ·rw[X6 w];have v:q∉J.1.erase q:=Finset.notMem_erase q J.1;simp only[β,X6 v,Finset.insert_erase w];rw[<-XO,<-qD]
     have h1:(-1:VP)*(-1:VP)=1:=by norm_num
     rw[h1,zH,XR]
    ·intro j _ d
     by_cases hj:j∈J.1
     ·rw[X6 hj];have m:q∈J.1.erase j:=qB.2 ⟨q4 d,w⟩;simp only[β,X7 (not_not.2 m),Xe]
     ·rw[X7 hj]
    ·intro H9;exact (H9 (VQ q)).elim
   ·let K:Z3 b (k+2):=⟨insert q J.1,by rw[Xp w,J.2]⟩;have hK:=t K
    have p:W4 α K=((-1:VP)^Zk q K.1)*α J+∑ j:Fin (b+1),if hj:j∈J.1 then ((-1:VP)^Zk j K.1)*α ⟨K.1.erase j,by rw[VY (qL hj),K.2];omega⟩ else 0:=by
     simp only[W4];rw[<-XY _ _ (VQ q)];congr 1
     ·rw[X6 (jw q J.1)];congr 1;apply VV α;exact VW (z6 w)
     ·rw[<-j8 (jl (univ.erase q))]
      ·refine VR rfl fun j hj=>?_
       have d:j≠q:=(qB.1 hj).1;have H7:j∈K.1<->j∈J.1:=(by simp only[K,XN,or_iff_right d])
       by_cases H4:j∈J.1
       ·rw[X6 (H7.2 H4),X6 H4]
       ·rw[X7 (fun h=>H4 (H7.1 h)),X7 H4]
      ·intro j _ Hb
       have Hc:j=q:=by
        by_contra d
        exact Hb (qB.2 ⟨d,VQ j⟩)
       subst Hc;rw[X7 w]
    rw[p] at hK;have hK':=VV (fun z=>((-1:VP)^Zk q K.1)*z) hK;rw[Xe,jk,<-XO,<-qD] at hK'
    have h1:(-1:VP)*(-1:VP)=1:=by norm_num
    rw[h1,zH,XR,Xd] at hK'
    have H8:∀ j:Fin (b+1),(if hj:j∈J.1 then ((-1:VP)^Zk j J.1)*β ⟨J.1.erase j,by rw[VY hj,J.2];omega⟩ else 0)=- (((-1:VP)^Zk q K.1)*if hj:j∈J.1 then ((-1:VP)^Zk j K.1)*α ⟨K.1.erase j,by rw[VY (qL hj),K.2];omega⟩ else 0):=by
     intro j
     by_cases hj:j∈J.1
     ·rw[X6 hj,X6 hj];have d:j≠q:=fun h=>w (h ▸ hj);have v:q∉J.1.erase j:=fun h=>w (Finset.mem_of_mem_erase h);simp only[β,X6 v]
      have f:insert q (J.1.erase j)=K.1.erase j:=by
       ext x;simp only[K,XN,qB];constructor
       ·rintro (rfl|⟨h1,h2⟩)
        ·exact ⟨d.symm,Or.inl rfl⟩
        ·exact ⟨h1,Or.inr h2⟩
       ·rintro ⟨h1,rfl|h2⟩
        ·exact Or.inl rfl
        ·exact Or.inr ⟨h1,h2⟩
      have H1:α ⟨insert q (J.1.erase j),
        by rw[Xp v,VY hj,J.2];omega⟩ =
        α ⟨K.1.erase j,by rw[VY (qL hj),K.2];omega⟩:=by
       apply VV α;exact VW f
      rw[H1,f];have Ha:J.1=K.1.erase q:=(z6 w).symm
      have H5:=YX (J:=K.1) (a:=q) (c:=j)
       (jw q J.1) (qL hj) (q4 d)
      rw[<-Ha] at H5
      have hpar':((-1:VP)^Zk j J.1)*((-1:VP)^Zk q (K.1.erase j))=- (((-1:VP)^Zk q K.1)*((-1:VP)^Zk j K.1)):=by
       have hm:=VV (fun z=>((-1:VP)^Zk q K.1)*((-1:VP)^Zk q (K.1.erase j))*z) H5;rw[Xe] at hm;have Hf:((-1:VP)^Zk q K.1)*((-1:VP)^Zk q K.1)=1:=(by rw[<-qD];norm_num);have He:((-1:VP)^Zk q (K.1.erase j))*((-1:VP)^Zk q (K.1.erase j))=1:=(by rw[<-qD];norm_num)
       linear_combination hm
        - ((-1:VP)^Zk j J.1)*((-1:VP)^Zk q (K.1.erase j))*Hf
        - ((-1:VP)^Zk q K.1)*((-1:VP)^Zk j K.1)*He
      rw[<-XO,hpar'];ring
     ·rw[X7 hj,X7 hj,Xe,jL]
    simp only[W4];rw[VR rfl (fun j _=>H8 j),q5];linear_combination -hK'
lemma UI {b:ℕ} {I J:Finset (Fin (b+1))} (h:I⊆J):Qm I*Qm (J \ I)=Qm J:=by simp only[Qm];rw[<-ju Finset.disjoint_sdiff,Finset.union_sdiff_of_subset h]
lemma Zq {b:ℕ} {I:Finset (Fin (b+1))} (hI:I.Nonempty) (s:powers (Qm I)):Qm I^(s.1.totalDegree/I.card)=s.1:=by obtain ⟨k,hk⟩:=s.2;rw[<-hk,QL,qv _ hI.card_pos]
def Zl {b:ℕ} (I:Finset (Fin (b+1))) {M N:Qn b} (f:Q6 M N):Q6 (QQ I M) (QQ I N) where
 QM:=(map (powers (Qm I)) f.QM).restrictScalars (Qu b)
 comm_τ:=fun x=>by
  refine induction_on (fun m s=>?_) x;have h1:(QQ I M).τ (mk m s)=(2:VP)^(-(s.1.totalDegree:ℤ))•mk (M.τ m) s:=rfl;have h2:(QQ I N).τ (mk (f.QM m) s)=(2:VP)^(-(s.1.totalDegree:ℤ))•mk (N.τ (f.QM m)) s:=rfl;let g:VG (powers (Qm I)) M.carrier→ₗ[VP] VG (powers (Qm I)) N.carrier:=(map (powers (Qm I)) f.QM).restrictScalars VP;have q:∀ a t,g (mk a t)=mk (f.QM a) t:=fun a t=>VU (powers (Qm I)) f.QM a t;change g ((QQ I M).τ (mk m s))=(QQ I N).τ (g (mk m s));rw[h1,q,h2,g.map_smul,q,f.comm_τ]
lemma ZN {b:ℕ} (I:Finset (Fin (b+1))) {M N:Qn b} (f:Q6 M N) (m:M.carrier) (s:powers (Qm I)):(Zl I f).QM (mk m s)=mk (f.QM m) s:=VU (powers (Qm I)) f.QM m s
def Jf {b:ℕ} {I J:Finset (Fin (b+1))} (h:I⊆J) (hI:I.Nonempty) (M:Qn b):Q6 (QQ I M) (QQ J M):=by
 let S:=powers (Qm I);let T:=powers (Qm J);have j:Qm I*Qm (J \ I)=Qm J:=UI h;let w:ℕ->T:=fun k=>⟨Qm J^k,⟨k,rfl⟩⟩
 let toFun:VG S M.carrier->VG T M.carrier:=fun x=>Quotient.liftOn' x
   (fun p=>
    let k:=p.2.1.totalDegree/I.card
    mk ((Qm (J \ I))^k•p.1) (w k))
   (fun ⟨m1,s1⟩ ⟨m2,s2⟩ hrel=>by
    obtain ⟨u,hu⟩:=Xw.1 (jF hrel);let k1:=s1.1.totalDegree/I.card;let k2:=s2.1.totalDegree/I.card;let ka:=u.1.totalDegree/I.card;have f:Qm I^k1=s1.1:=Zq hI s1;have e:Qm I^k2=s2.1:=Zq hI s2;have o:Qm I^ka=u.1:=Zq hI u;dsimp only;rw[Xw];refine ⟨w ka,?_⟩;simp only[XG,w]
    have hu':(Qm I^ka)•((Qm I^k2)•m1)=(Qm I^ka)•((Qm I^k1)•m2):=by
     simpa only [XG,f,e,o] using hu
    have d:=VV (fun v=>(Qm (J \ I)^(ka+k1+k2))•v) hu';simp only[<-mul_smul] at d ⊢;have hL:Qm J^ka*(Qm J^k2*Qm (J \ I)^k1)=Qm (J \ I)^(ka+k1+k2)*(Qm I^ka*Qm I^k2):=(by rw[<-j,qD,qD,qS,qS];ring);have hR:Qm J^ka*(Qm J^k1*Qm (J \ I)^k2)=Qm (J \ I)^(ka+k1+k2)*(Qm I^ka*Qm I^k1):=(by rw[<-j,qD,qD,qS,qS];ring);rw[hL,hR]
    exact d)
 have q:∀(m:M.carrier) (s:S),toFun (mk m s)=mk ((Qm (J \ I))^(s.1.totalDegree/I.card)•m) (w (s.1.totalDegree/I.card)):=fun _ _=>rfl
 let n:VG S M.carrier→ₗ[Qu b] VG T M.carrier:=
  {toFun:=toFun
   map_add':=fun x y=>by
    refine induction_on₂ (fun m1 m2 s1 s2=>?_) x y;rw[XB,q,q,q,XB,Xw];refine ⟨1,?_⟩;let k1:=s1.1.totalDegree/I.card;let k2:=s2.1.totalDegree/I.card;have f:Qm I^k1=s1.1:=Zq hI s1;have e:Qm I^k2=s2.1:=Zq hI s2;have g:(s1.1*s2.1).totalDegree/I.card=k1+k2:=(by rw[<-f,<-e,<-qS,QL,qv _ hI.card_pos]);simp only[Xu,XG,qH,w,ql,<-mul_smul];rw[g];have h1:(Qm J^k1*Qm J^k2)*(Qm (J \ I)^(k1+k2)*s2.1)=Qm J^(k1+k2)*(Qm J^k2*Qm (J \ I)^k1):=(by rw[<-e,<-j,qD,qD,qS,qS];ring);have h2:(Qm J^k1*Qm J^k2)*(Qm (J \ I)^(k1+k2)*s1.1)=Qm J^(k1+k2)*(Qm J^k1*Qm (J \ I)^k2):=(by rw[<-f,<-j,qD,qD,qS,qS];ring);change (Qm J^k1*Qm J^k2*(Qm (J \ I)^(k1+k2)*s2.1))•m1+(Qm J^k1*Qm J^k2*(Qm (J \ I)^(k1+k2)*s1.1))•m2=(Qm J^(k1+k2)*(Qm J^k2*Qm (J \ I)^k1))•m1+(Qm J^(k1+k2)*(Qm J^k1*Qm (J \ I)^k2))•m2;rw[h1,h2]
   map_smul':=fun r x=>by
    refine induction_on (fun m s=>?_) x;simp only[qN]
    rw[XZ,q,q,XZ,<-mul_smul,<-mul_smul,XQ] }
 refine
  {QM:=n
   comm_τ:=fun x=>by
    refine induction_on (fun m s=>?_) x;let k:=s.1.totalDegree/I.card;have hs:Qm I^k=s.1:=Zq hI s
    have z:∀ {K:Finset (Fin (b+1))} (c:VP) (a:M.carrier) (t:powers (Qm K)),c•mk a t=mk (c•a) t:=fun c a t=>by
     rw[<-algebraMap_smul (Qu b) c (mk a t),<-algebraMap_smul (Qu b) c a,XZ]
    change toFun ((2:VP)^(-(s.1.totalDegree:ℤ))•mk (M.τ m) s)=(2:VP)^(-((w k).1.totalDegree:ℤ))•mk (M.τ ((Qm (J \ I)^k)•m)) (w k);rw[z,q,M.τ_smul,YU];have l:(Qm (J \ I)^k).totalDegree+s.1.totalDegree=(w k).1.totalDegree:=(by change (Qm (J \ I)^k).totalDegree+s.1.totalDegree=(Qm J^k).totalDegree;rw[<-hs,QL,QL,QL,<-jk,Finset.card_sdiff_add_card_eq_card h]);rw[smul_assoc,<-z,Xl,<-zpow_natCast,<-zpow_add₀ (by norm_num:(2:VP)≠0)];rw[smul_comm (Qm (J \ I)^k) ((2:VP)^(-(s.1.totalDegree:ℤ))) (M.τ m),<-z]
    congr 2;omega }
lemma Y5 {b:ℕ} {I J:Finset (Fin (b+1))} (h:I⊆J) (hI:I.Nonempty) (M:Qn b) (m:M.carrier) (s:powers (Qm I)):(Jf h hI M).QM (mk m s)=mk ((Qm (J \ I))^(s.1.totalDegree/I.card)•m) (⟨(Qm J)^(s.1.totalDegree/I.card),⟨_,rfl⟩⟩:powers (Qm J)):=rfl
lemma Vb {b:ℕ} {I J K:Finset (Fin (b+1))} (h1:I⊆J) (h2:J⊆K) (hI:I.Nonempty) (M:Qn b) (x:(QQ I M).carrier):(Jf h2 (hI.mono h1) M).QM ((Jf h1 hI M).QM x)=(Jf (h1.trans h2) hI M).QM x:=by
 refine induction_on (fun m s=>?_) x;rw[Y5,Y5,Y5];have hJ:J.Nonempty:=hI.mono h1;let k:=s.1.totalDegree/I.card;have j:((Qm J)^k).totalDegree/J.card=k:=(by rw[QL,qv _ hJ.card_pos])
 have w:Qm (K \ J)*Qm (J \ I)=Qm (K \ I):=by
  simp only[Qm];rw[<-ju]
  ·congr 1;ext a;simp only[qq,Finset.mem_sdiff];constructor
   ·rintro (⟨haK,q⟩|⟨q,z⟩)
    ·exact ⟨haK,fun z=>q (h1 z)⟩
    ·exact ⟨h2 q,z⟩
   ·rintro ⟨haK,z⟩
    by_cases q:a∈J
    ·exact Or.inr ⟨q,z⟩
    ·exact Or.inl ⟨haK,q⟩
  ·exact z3.2 (fun a y v=>(Finset.mem_sdiff.1 y).2 (Finset.mem_sdiff.1 v).1)
 change mk (Qm (K \ J)^(((Qm J)^k).totalDegree/J.card)•(Qm (J \ I)^k•m))
   (⟨Qm K^(((Qm J)^k).totalDegree/J.card),⟨_,rfl⟩⟩:powers (Qm K)) =
  mk (Qm (K \ I)^k•m) (⟨Qm K^k,⟨k,rfl⟩⟩:powers (Qm K))
 rw[j,<-mul_smul,<-qD,w]
lemma UX {b:ℕ} {I J:Finset (Fin (b+1))} (h:I⊆J) (hI:I.Nonempty) {M N:Qn b} (f:Q6 M N) (x:(QQ I M).carrier):(Jf h hI N).QM ((Zl I f).QM x)=(Zl J f).QM ((Jf h hI M).QM x):=by refine induction_on (fun m s=>?_) x;rw[ZN,Y5,Y5,ZN,Xg]
structure Qh (b:ℕ) where
 obj:ℤ->Qn b
 d:∀ i j:ℤ,Q6 (obj i) (obj j)
 shape:∀ i j,i+1≠j->∀ x,(d i j).QM x=0
 d_sq:∀ i j k x,(d j k).QM ((d i j).QM x)=0
structure QD {b:ℕ} (X Y:Qh b) where
 f:∀ i:ℤ,Q6 (X.obj i) (Y.obj i)
 comm:∀ i j x,(f j).QM ((X.d i j).QM x) =
  (Y.d i j).QM ((f i).QM x)
abbrev Qh.Ke {b:ℕ} (X:Qh b):Zt where
 obj i:=(X.obj i).carrier
 d i j:=(X.d i j).QM.restrictScalars VP
 shape i j h:=by ext x;exact X.shape i j h x
 d_sq i j k x:=X.d_sq i j k x
def QD.toCplxCHom {b:ℕ} {X Y:Qh b} (q:QD X Y):Qj X.Ke Y.Ke where
 f i:=(q.f i).QM.restrictScalars VP
 comm i j x:=q.comm i j x
abbrev Qh.Z6 {b:ℕ} (X:Qh b):Zt where
 obj i:=W0 (X.obj i)
 d i j:=Zc (X.d i j)
 shape i j h:=by ext x;exact X.shape i j h x.1
 d_sq i j k x:=VW (X.d_sq i j k x.1)
def QD.W0CplxHom {b:ℕ} {X Y:Qh b} (q:QD X Y):Qj X.Z6 Y.Z6 where
 f i:=Zc (q.f i)
 comm i j x:=VW (q.comm i j x.1)
lemma JW {b:ℕ} (M:Qn b) (x:M.carrier)
  {S:Finset ℤ} {c:ℤ->M.carrier}
  (z:x=∑ k∈S,c k) (q:∀ k∈S,M.τ (c k)=(2:VP)^k•c k)
  (l:List ℤ) (h0:(0:ℤ)∉l) (hl:∀ k∈S,k≠0->k∈l):
  Zd M.τ.toLinearMap 0 l x∈W0 M:=by
 have v:Zd M.τ.toLinearMap 0 l x=if (0:ℤ)∈S then c 0 else 0:=by
  rw[z,XC];split_ifs with h0S
  ·rw[VS 0]
   ·exact Wd _ 0 l h0 (by simpa using q 0 h0S)
   ·intro k hk j;exact WQ _ 0 k l (hl k hk j) (q k hk)
   ·intro w;exact (w h0S).elim
  ·refine VT fun k hk=>?_
   exact WQ _ 0 k l (hl k hk (fun h=>h0S (h ▸ hk))) (q k hk)
 rw[v];split_ifs with h0S
 ·change M.τ (c 0)=c 0;simpa using q 0 h0S
 ·exact (W0 M).zero_mem
lemma QD.W0_isQis {b:ℕ} {X Y:Qh b} (a:QD X Y) (v:a.toCplxCHom.ZR):a.W0CplxHom.ZR:=by
 constructor
 ·
  intro n y hy;have hy':Y.Ke.d n (n+1) y.1=0:=VV Subtype.val hy;obtain ⟨x,hx,z,s⟩:=v.1 n y.1 hy';obtain ⟨Sx,cx,g,m⟩:=(X.obj n).Wb x;obtain ⟨Sz,cz,e,h⟩:=(Y.obj (n-1)).Wb z;let l:List ℤ:=((Sx ∪ Sz).erase 0).toList
  have h0:(0:ℤ)∉l:=by simp[l]
  let x0:=Zd (X.obj n).τ.toLinearMap 0 l x;let z0:=Zd (Y.obj (n-1)).τ.toLinearMap 0 l z;have w:x0∈W0 (X.obj n):=JW _ x g m l h0 (fun k hk j=>by simp[l,hk,j]);have q:z0∈W0 (Y.obj (n-1)):=JW _ z e h l h0 (fun k hk j=>by simp[l,hk,j]);refine ⟨⟨x0,w⟩,VW ?_,⟨z0,q⟩,VW ?_⟩
  ·change ((X.d n (n+1)).QM.restrictScalars VP) (Zd (X.obj n).τ.toLinearMap 0 l x)=0;rw[WF _ _ ((X.d n (n+1)).QM.restrictScalars VP) (X.d n (n+1)).comm_τ 0 l x];change Zd _ 0 l (X.Ke.d n (n+1) x)=0;rw[hx,VZ]
  ·change ((Y.d (n-1) n).QM.restrictScalars VP) (Zd (Y.obj (n-1)).τ.toLinearMap 0 l z)=y.1-((a.f n).QM.restrictScalars VP) (Zd (X.obj n).τ.toLinearMap 0 l x);rw[WF _ _ ((Y.d (n-1) n).QM.restrictScalars VP) (Y.d (n-1) n).comm_τ 0 l z,WF _ _ ((a.f n).QM.restrictScalars VP) (a.f n).comm_τ 0 l x];change Zd _ 0 l (Y.Ke.d (n-1) n z)=y.1-Zd _ 0 l (a.toCplxCHom.f n x);rw[s,qj];have r:Zd (Y.obj n).τ.toLinearMap 0 l y.1=y.1:=Wd _ 0 l h0 (by rw[zpow_zero,Xu];exact y.2);rw[r]
 ·
  intro n x hx ⟨y,hy⟩;have hx':X.Ke.d n (n+1) x.1=0:=VV Subtype.val hx;have hy':Y.Ke.d (n-1) n y.1=a.toCplxCHom.f n x.1:=VV Subtype.val hy;obtain ⟨z,hz⟩:=v.2 n x.1 hx' ⟨y.1,hy'⟩;obtain ⟨S,c,o,p⟩:=(X.obj (n-1)).Wb z;let l:List ℤ:=(S.erase 0).toList
  have h0:(0:ℤ)∉l:=by simp[l]
  let z0:(X.obj (n-1)).carrier:=Zd (X.obj (n-1)).τ.toLinearMap 0 l z;have q:z0∈W0 (X.obj (n-1)):=JW _ z o p l h0 (fun k hk j=>by simp[l,hk,j]);refine ⟨⟨z0,q⟩,VW ?_⟩;change ((X.d (n-1) n).QM.restrictScalars VP) (Zd (X.obj (n-1)).τ.toLinearMap 0 l z)=x.1;rw[WF (X.obj (n-1)).τ.toLinearMap (X.obj n).τ.toLinearMap ((X.d (n-1) n).QM.restrictScalars VP) (X.d (n-1) n).comm_τ 0 l z];change Zd (X.obj n).τ.toLinearMap 0 l (X.Ke.d (n-1) n z)=x.1;rw[hz];exact Wd _ 0 l h0 (by rw[zpow_zero,Xu];exact x.2)
def Uf {b:ℕ} (I:Finset (Fin (b+1))) (X:Qh b):Qh b where
 obj i:=QQ I (X.obj i)
 d i j:=Zl I (X.d i j)
 shape i j h x:=by refine induction_on (fun m s=>?_) x;rw[ZN,X.shape i j h m];exact Xh s
 d_sq i j k x:=by refine induction_on (fun m s=>?_) x;rw[ZN,ZN,X.d_sq i j k m];exact Xh s
def Ys {b:ℕ} (I:Finset (Fin (b+1))) {X Y:Qh b} (q:QD X Y):QD (Uf I X) (Uf I Y) where
 f i:=Zl I (q.f i)
 comm i j x:=by change (Zl I (q.f j)).QM ((Zl I (X.d i j)).QM x)=(Zl I (Y.d i j)).QM ((Zl I (q.f i)).QM x);refine induction_on (fun m s=>?_) x;rw[ZN,ZN,ZN,ZN,q.comm]
def Zg {b:ℕ} (M:Qn b) (p:ℕ):((I:Z3 b p)->W0 (QQ I.1 M))→ₗ[VP] ((J:Z3 b (p+1))->W0 (QQ J.1 M)) where
 toFun x J:=∑ j:Fin (b+1),if hj:j∈J.1 then ((-1:VP)^Zk j J.1)•Zc (Jf (Xs j J.1) (Finset.card_pos.1 (by rw[VY hj,J.2];omega)) M)
     (x ⟨J.1.erase j,by rw[VY hj,J.2];omega⟩)
  else 0
 map_add' x y:=by
  funext J;simp only[qF,<-Xf]
  refine VR rfl fun j _=>?_
  split_ifs with hj
  ·rw[Xx,ql]
  ·simp
 map_smul' c x:=by
  funext J;simp only[qi,qN,Xa]
  refine VR rfl fun j _=>?_
  split_ifs with hj
  ·rw[Xg,smul_comm]
  ·simp
lemma Vj {b:ℕ} (M:Qn b) (p:ℕ) (x:(I:Z3 b p)->W0 (QQ I.1 M)):Zg M (p+1) (Zg M p x)=0:=by
 funext K
 let q:Fin (b+1)->Fin (b+1)->W0 (QQ K.1 M):=fun a c=>if h:a∈K.1/\c∈K.1/\a≠c then (((-1:VP)^Zk a K.1)*((-1:VP)^Zk c (K.1.erase a)))•Zc (Jf ((Xs c (K.1.erase a)).trans (Xs a K.1)) (Finset.card_pos.1 (by
      rw[VY (qB.2 ⟨h.2.2.symm,h.2.1⟩),VY h.1,K.2];omega)) M)
     (x ⟨(K.1.erase a).erase c,by
      rw[VY (qB.2 ⟨h.2.2.symm,h.2.1⟩),VY h.1,K.2];omega⟩)
  else 0
 have l:Zg M (p+1) (Zg M p x) K=∑ a:Fin (b+1),∑ c:Fin (b+1),q a c:=by
  simp only[Zg,LinearMap.coe_mk,AddHom.coe_mk]
  refine VR rfl fun a _=>?_
  by_cases ha:a∈K.1
  ·rw[X6 ha,XC,Xa]
   refine VR rfl fun c _=>?_
   by_cases hc:c∈K.1.erase a
   ·have e:a∈K.1/\c∈K.1/\a≠c:=⟨ha,(qB.1 hc).2,q4 (qB.1 hc).1⟩;rw[X6 hc];simp only[q,X6 e,Xg,Xl];congr 1;exact VW (Vb _ _ _ M _)
   ·have v:¬ (a∈K.1/\c∈K.1/\a≠c):=by
     rintro ⟨_,hcK,hne⟩;exact hc (qB.2 ⟨hne.symm,hcK⟩)
    rw[X7 hc,VZ,X8];simp only[q,X7 v]
  ·rw[X7 ha];symm
   refine VT fun c _=>?_
   have v:¬ (a∈K.1/\c∈K.1/\a≠c):=fun h=>ha h.1;simp only[q,X7 v]
 rw[l]
 have d:∀ a c:Fin (b+1),q a c+q c a=0:=by
  intro a c
  by_cases h:a∈K.1/\c∈K.1/\a≠c
  ·have h':c∈K.1/\a∈K.1/\c≠a:=⟨h.2.1,h.1,h.2.2.symm⟩;simp only[q,X6 h,X6 h'];have y:(K.1.erase a).erase c=(K.1.erase c).erase a:=Finset.erase_right_comm;have j:∀(w z:Z3 b p) (g:w.1⊆K.1) (f:z.1⊆K.1),w=z->Zc (Jf g (Qx w) M) (x w)=Zc (Jf f (Qx z) M) (x z):=(by intro w z _ _ m;subst m;rfl)
   have k:=j
    ⟨(K.1.erase a).erase c,by
     rw[VY (qB.2 ⟨h.2.2.symm,h.2.1⟩),VY h.1,K.2];omega⟩
    ⟨(K.1.erase c).erase a,by
     rw[VY (qB.2 ⟨h.2.2,h.1⟩),VY h.2.1,K.2];omega⟩
    ((Xs c (K.1.erase a)).trans (Xs a K.1))
    ((Xs a (K.1.erase c)).trans (Xs c K.1))
    (VW y)
   rw[k,<-qY,YX h.1 h.2.1 h.2.2,j4]
  ·have h':¬ (c∈K.1/\a∈K.1/\c≠a):=by
    rintro ⟨hc,ha,hne⟩;exact h ⟨ha,hc,hne.symm⟩
   simp only[q,X7 h,X7 h',Xo]
 have n:(2:VP)•(∑ a:Fin (b+1),∑ c:Fin (b+1),q a c)=0:=by
  rw[two_smul]
  calc (∑ a,∑ c,q a c)+(∑ a,∑ c,q a c)
      = (∑ a,∑ c,q a c)+(∑ a,∑ c,q c a):=by
        congr 1;exact X9
    _=∑ a,∑ c,(q a c+q c a):=by
        simp_rw[<-Xf]
    _=0:=by simp[d]
 exact (smul_eq_zero.1 n).resolve_left (by norm_num)
lemma ZV {b:ℕ} {M N:Qn b} (f:Q6 M N) (p:ℕ) (x:(I:Z3 b p)->W0 (QQ I.1 M)) (J:Z3 b (p+1)):Zc (Zl J.1 f) (Zg M p x J)=Zg N p (fun I=>Zc (Zl I.1 f) (x I)) J:=by
 simp only[Zg,LinearMap.coe_mk,AddHom.coe_mk,XC]
 refine VR rfl fun j _=>?_
 split_ifs with hj
 ·rw[Xg];congr 1;exact VW (UX _ _ f _).symm
 ·exact VZ _
def Js {b:ℕ} (X:Qh b):Z1 b where
 obj p q:=(I:Z3 b p)->W0 (QQ I.1 (X.obj q))
 YI p q h:=by
  have:=KQ h
  infer_instance
 dv p q₁ q₂:=
  {toFun:=fun x I=>Zc (Zl I.1 (X.d q₁ q₂)) (x I)
   map_add':=fun x y=>by funext I;exact (Zc (Zl I.1 (X.d q₁ q₂))).map_add (x I) (y I)
   map_smul':=fun c x=>by funext I;exact (Zc (Zl I.1 (X.d q₁ q₂))).map_smul c (x I) }
 Va p q₁ q₂ h:=by apply qK;intro x;funext I;apply VW;change (Zl I.1 (X.d q₁ q₂)).QM (x I).1=0;refine induction_on (fun m s=>?_) (x I).1;rw[ZN,X.shape q₁ q₂ h m];exact Xh s
 V4 p q₁ q₂ q₃ x:=by funext I;apply VW;change (Zl I.1 (X.d q₂ q₃)).QM ((Zl I.1 (X.d q₁ q₂)).QM (x I).1)=0;refine induction_on (fun m s=>?_) (x I).1;rw[ZN,ZN,X.d_sq q₁ q₂ q₃ m];exact Xh s
 dh p₁ q₁ p₂ q₂:=if h:p₁+1=p₂/\q₁=q₂ then h.1 ▸ h.2 ▸ Zg (X.obj q₁) p₁
  else 0
 U6 p₁ q₁ p₂ q₂ h:=by rw[X7 h]
 V5 p₁ q₁ p₂ q₂ p₃ q₃ x:=by
  by_cases h1:p₁+1=p₂/\q₁=q₂
  ·by_cases h2:p₂+1=p₃/\q₂=q₃
   ·rcases h1 with ⟨rfl,rfl⟩;rcases h2 with ⟨rfl,rfl⟩;simp only[and_self,↓reduceDIte];exact Vj (X.obj q₁) p₁ x
   ·simp only[X7 h2,jY]
  ·simp only[X7 h1,jY,VZ]
 comm p₁ p₂ q₁ q₂ x:=by
  by_cases h:p₁+1=p₂
  ·subst h;simp only[and_self,↓reduceDIte];funext J;exact ZV (X.d q₁ q₂) p₁ x J
  ·simp[h];rfl
lemma J6 {b:ℕ} (X:Qh b) (p:ℕ) (q:ℤ) (x:(Js X).obj p q):(Js X).dh p q (p+1) q x=Zg (X.obj q) p x:=by change (if h:p+1=p+1/\q=q then (h.1 ▸ h.2 ▸ Zg (X.obj q) p:(Js X).obj p q→ₗ[VP] (Js X).obj (p+1) q) else 0) x=_;rw[X6 ⟨rfl,rfl⟩];rfl
def Yu {b:ℕ} {X Y:Qh b} (z:QD X Y):JF (Js X) (Js Y) where
 f p q:=
  {toFun:=fun x I=>Zc (Zl I.1 (z.f q)) (x I)
   map_add':=fun x y=>by funext I;exact (Zc (Zl I.1 (z.f q))).map_add (x I) (y I)
   map_smul':=fun c x=>by funext I;exact (Zc (Zl I.1 (z.f q))).map_smul c (x I) }
 comm_v p q₁ q₂ x:=by funext I;apply VW;change (Zl I.1 (z.f q₂)).QM ((Zl I.1 (X.d q₁ q₂)).QM (x I).1)=(Zl I.1 (Y.d q₁ q₂)).QM ((Zl I.1 (z.f q₁)).QM (x I).1);refine induction_on (fun m s=>?_) (x I).1;rw[ZN,ZN,ZN,ZN,z.comm]
 comm_h p₁ q₁ p₂ q₂ x:=by
  by_cases h:p₁+1=p₂/\q₁=q₂
  ·rcases h with ⟨rfl,rfl⟩;rw[J6,J6];funext J;exact ZV (z.f q₁) p₁ x J
  ·rw[(Js X).U6 p₁ q₁ p₂ q₂ h,(Js Y).U6 p₁ q₁ p₂ q₂ h]
   simp
lemma JN {b:ℕ} {X Y:Qh b} (a:QD X Y) (v:∀(I:Finset (Fin (b+1))),I.Nonempty->(Ys I a).toCplxCHom.ZR):(Yu a).tot.ZR:=by
 apply JF.tot_isQis_of_cols;intro p;have q:∀ I:Z3 b p.val,(Ys I.1 a).W0CplxHom.ZR:=fun I=>QD.W0_isQis _ (v I.1 (Qx I));constructor
 ·intro n y hy;have j:∀ I:Z3 b p.val,∃ xI,Zc (Zl I.1 (X.d n (n+1))) xI=0/\∃ zI,Zc (Zl I.1 (Y.d (n-1) n)) zI=y I-Zc (Zl I.1 (a.f n)) xI:=fun I=>(q I).1 n (y I) (X4 hy I)
  choose x hx z hz using j
  exact ⟨x,funext hx,z,funext hz⟩
 ·intro n x hx ⟨z,hz⟩;have j:∀ I:Z3 b p.val,∃ wI,Zc (Zl I.1 (X.d (n-1) n)) wI=x I:=fun I=>(q I).2 n (x I) (X4 hx I) ⟨z I,X4 hz I⟩
  choose w hw using j
  exact ⟨w,funext hw⟩
def Kq {b:ℕ} (A:Finset (Fin (b+1))) (r:ℕ):Fin (b+1)→₀ℕ:=r•∑ j∈A,Finsupp.single j 1
lemma Yg {b:ℕ} (A:Finset (Fin (b+1))) (r:ℕ) (j:Fin (b+1)):Kq A r j=if j∈A then r else 0:=by simp only[Kq,w4,XV,jm,qJ,Finset.sum_ite_eq',mul_ite,XL,Xe]
lemma KK {b:ℕ} (A:Finset (Fin (b+1))) (r:ℕ):Qm A^r=monomial (Kq A r) (1:VP):=WJ A r
lemma YH {b:ℕ} (A:Finset (Fin (b+1))) (r:ℕ) (f:Qu b) (m:Fin (b+1)→₀ℕ):(Qm A^r*f).coeff m=if ∀ j∈A,r<=m j then f.coeff (m-Kq A r) else 0:=by
 rw[KK,MvPolynomial.coeff_monomial_mul',XR]
 have q:Kq A r<=m<->∀ j∈A,r<=m j:=by
  rw[Finsupp.le_def];constructor
  ·intro h j hj;have:=h j;rwa [Yg,Xc hj] at this
  ·intro h j;rw[Yg];split_ifs with hj
   ·exact h j hj
   ·exact zt _
 by_cases h:Kq A r<=m
 ·rw[Xc h,Xc (q.1 h)]
 ·rw[X1 h,X1 (fun h'=>h (q.2 h'))]
def QN {b:ℕ} (I:Finset (Fin (b+1))) (e:Fin (b+1)->ℤ) (f:Qu b) (k:ℕ):VP:=if ∀ j:Fin (b+1),0<=e j+if j∈I then (k:ℤ) else 0 then f.coeff (Finsupp.equivFunOnFinite.symm (fun j=>(e j+if j∈I then (k:ℤ) else 0).toNat))
 else 0
lemma Ja {b:ℕ} (I:Finset (Fin (b+1))) (e:Fin (b+1)->ℤ) (f:Qu b) (k r:ℕ):QN I e (Qm I^r*f) (k+r)=QN I e f k:=by
 simp only[QN]
 by_cases q:∀ j:Fin (b+1),0<=e j+if j∈I then ((k+r:ℕ):ℤ) else 0
 ·rw[Xc q,YH];have v:∀ j:Fin (b+1),(Finsupp.equivFunOnFinite.symm (fun i=>(e i+if i∈I then ((k+r:ℕ):ℤ) else 0).toNat)) j=(e j+if j∈I then ((k+r:ℕ):ℤ) else 0).toNat:=fun _=>rfl
  simp_rw[v]
  have z:(∀ j∈I,r<=(e j+if j∈I then ((k+r:ℕ):ℤ) else 0).toNat)<->∀ j:Fin (b+1),0<=e j+if j∈I then (k:ℤ) else 0:=by
   constructor
   ·intro h j
    by_cases hj:j∈I
    ·have hj':=h j hj;have y:=q j;simp only[Xc hj] at hj' y ⊢;omega
    ·have hj':=q j;simp only[X1 hj] at hj' ⊢;exact hj'
   ·intro h j hj;have hj':=h j;simp only[Xc hj] at hj' ⊢;omega
  by_cases hk:∀ j:Fin (b+1),0<=e j+if j∈I then (k:ℤ) else 0
  ·rw[Xc (z.2 hk),Xc hk];congr 1;ext j;rw[jM,Yg];change (e j+if j∈I then ((k+r:ℕ):ℤ) else 0).toNat-(if j∈I then r else 0)=(e j+if j∈I then (k:ℤ) else 0).toNat
   by_cases hj:j∈I
   ·have h1:=hk j;simp only[Xc hj] at h1 ⊢;omega
   ·simp only[X1 hj,zJ]
  ·rw[X1 (fun h=>hk (z.1 h)),X1 hk]
 ·rw[X1 q];have w:¬ ∀ j:Fin (b+1),0<=e j+if j∈I then (k:ℤ) else 0:=(by intro hk;apply q;intro j;have:=hk j;split_ifs at this ⊢ <;> omega);rw[X1 w]
def Ql {b:ℕ} (I:Finset (Fin (b+1))) (hI:I.Nonempty) (e:Fin (b+1)->ℤ):VG (powers (Qm I)) (Qu b)→ₗ[VP] VP:=by
 let S:=powers (Qm I)
 let toFun:VG S (Qu b)->VP:=fun x=>Quotient.liftOn' x
   (fun p=>QN I e p.1 (p.2.1.totalDegree/I.card))
   (fun ⟨f1,s1⟩ ⟨f2,s2⟩ hrel=>by
    obtain ⟨u,hu⟩:=Xw.1 (jF hrel);let k1:=s1.1.totalDegree/I.card;let k2:=s2.1.totalDegree/I.card;let ka:=u.1.totalDegree/I.card;have v:Qm I^k1=s1.1:=Zq hI s1;have j:Qm I^k2=s2.1:=Zq hI s2;have d:Qm I^ka=u.1:=Zq hI u
    have hu':Qm I^(ka+k2)*f1=Qm I^(ka+k1)*f2:=by
     simp only[XG,XV] at hu;rw[<-v,<-j,<-d] at hu
     simpa only [qS,XO] using hu
    dsimp only
    calc QN I e f1 k1
        = QN I e (Qm I^(ka+k2)*f1) (k1+(ka+k2)):=
          (Ja I e f1 k1 (ka+k2)).symm
      _=QN I e (Qm I^(ka+k1)*f2) (k2+(ka+k1)):=by
          rw[hu',show k1+(ka+k2)=k2+(ka+k1) by omega]
      _=QN I e f2 k2:=
          Ja I e f2 k2 (ka+k1))
 have q:∀(f:Qu b) (s:S),toFun (mk f s)=QN I e f (s.1.totalDegree/I.card):=fun _ _=>rfl
 exact
  {toFun:=toFun
   map_add':=fun x y=>by
    refine induction_on₂ (fun f1 f2 s1 s2=>?_) x y;rw[XB,q,q,q];let k1:=s1.1.totalDegree/I.card;let k2:=s2.1.totalDegree/I.card;have v:Qm I^k1=s1.1:=Zq hI s1;have j:Qm I^k2=s2.1:=Zq hI s2;have a:(s1*s2).1.totalDegree/I.card=k1+k2:=(by change (s1.1*s2.1).totalDegree/I.card=k1+k2;rw[<-v,<-j,<-qS,QL,qv _ hI.card_pos]);rw[a];simp only[XG,XV,<-v,<-j]
    have z:∀(g1 g2:Qu b) (k:ℕ),QN I e (g1+g2) k=QN I e g1 k+QN I e g2 k:=by
     intro g1 g2 k;simp only[QN];split_ifs
     ·exact MvPolynomial.coeff_add _ _ _
     ·simp
    rw[z,Ja I e f1 k1 k2,show k1+k2=k2+k1 by omega,Ja I e f2 k2 k1,
     QL,QL,
     qv _ hI.card_pos,qv _ hI.card_pos]
   map_smul':=fun c x=>by
    refine induction_on (fun f s=>?_) x;have w:c•mk f s=mk (c•f) s:=(by rw[<-algebraMap_smul (Qu b) c (mk f s),<-algebraMap_smul (Qu b) c f,XZ]);rw[w,q,q,qN,XV];simp only[QN];split_ifs
    ·exact qh _ _ _
    ·simp }
lemma ZQ {b:ℕ} (I:Finset (Fin (b+1))) (hI:I.Nonempty) (e:Fin (b+1)->ℤ) (f:Qu b) (s:powers (Qm I)):Ql I hI e (mk f s)=QN I e f (s.1.totalDegree/I.card):=rfl
lemma WP {b:ℕ} {I J:Finset (Fin (b+1))} (h:I⊆J) (hI:I.Nonempty) (s:ℤ) (e:Fin (b+1)->ℤ) (x:(QQ I (QB b s)).carrier):Ql J (hI.mono h) e ((Jf h hI (QB b s)).QM x)=Ql I hI e x:=by
 refine induction_on (fun (f:Qu b) t=>?_) x;erw[Y5]
 change Ql J (hI.mono h) e
   (mk (Qm (J \ I)^(t.1.totalDegree/I.card)*f) ⟨Qm J^(t.1.totalDegree/I.card),⟨_,rfl⟩⟩) =
  Ql I hI e (mk f t)
 rw[ZQ,ZQ];have hJ:J.Nonempty:=hI.mono h;let k:=t.1.totalDegree/I.card;have d:((Qm J)^k).totalDegree/J.card=k:=(by rw[QL,qv _ hJ.card_pos]);rw[d];simp only[QN]
 by_cases v:∀ j:Fin (b+1),0<=e j+if j∈J then (k:ℤ) else 0
 ·rw[Xc v,YH];have l:∀ j:Fin (b+1),(Finsupp.equivFunOnFinite.symm (fun i=>(e i+if i∈J then (k:ℤ) else 0).toNat)) j=(e j+if j∈J then (k:ℤ) else 0).toNat:=fun _=>rfl
  simp_rw[l]
  have y:(∀ j∈J \ I,k<=(e j+if j∈J then (k:ℤ) else 0).toNat)<->∀ j:Fin (b+1),0<=e j+if j∈I then (k:ℤ) else 0:=by
   constructor
   ·intro g j
    by_cases z:j∈I
    ·have w:=v j;simp only[Xc z,Xc (h z)] at w ⊢;exact w
    ·by_cases w:j∈J
     ·have h1:=g j (Finset.mem_sdiff.2 ⟨w,z⟩);have h2:=v j;simp only[Xc w,X1 z] at h1 h2 ⊢;omega
     ·have h1:=v j;simp only[X1 w,X1 z] at h1 ⊢;exact h1
   ·intro q j hj;have w:j∈J:=(Finset.mem_sdiff.1 hj).1;have z:j∉I:=(Finset.mem_sdiff.1 hj).2;have h1:=q j;simp only[Xc w,X1 z] at h1 ⊢;omega
  by_cases q:∀ j:Fin (b+1),0<=e j+if j∈I then (k:ℤ) else 0
  ·rw[Xc (y.2 q),Xc q];congr 1;ext j;rw[jM,Yg];change (e j+if j∈J then (k:ℤ) else 0).toNat-(if j∈J \ I then k else 0)=(e j+if j∈I then (k:ℤ) else 0).toNat
   by_cases z:j∈I
   ·rw[Xc z,Xc (h z),X1 (fun h'=>(Finset.mem_sdiff.1 h').2 z),zJ]
   ·by_cases w:j∈J
    ·rw[Xc w,X1 z,Xc (Finset.mem_sdiff.2 ⟨w,z⟩),Xo]
     have c:0<=e j:=by simpa [z] using q j
     have h1:((e j).toNat:ℤ)=e j:=jj c;rw[<-h1,<-Nat.cast_add,zj,zj,Nat.add_sub_cancel]
    ·rw[X1 w,X1 z,X1 (fun h'=>w (Finset.mem_sdiff.1 h').1),zJ]
  ·rw[X1 (fun h'=>q (y.1 h')),X1 q]
 ·rw[X1 v]
  have a:¬ ∀ j:Fin (b+1),0<=e j+if j∈I then (k:ℤ) else 0:=by
   intro q;apply v;intro j
   by_cases z:j∈I
   ·simpa [z,h z] using q j
   ·by_cases w:j∈J
    ·have c:0<=e j:=by simpa [z] using q j
     rw[Xc w];exact add_nonneg c (Nat.cast_nonneg _)
    ·simpa [z,w] using q j
  rw[X1 a]
lemma JV {b:ℕ} (I:Finset (Fin (b+1))) (hI:I.Nonempty) (s:ℤ) (e:Fin (b+1)->ℤ) (c:VP) (x:(QQ I (QB b s)).carrier):Ql I hI e (c•x)=c*Ql I hI e x:=(Ql I hI e).map_smul c x
def Yr {b:ℕ} (e:Fin (b+1)->ℤ):Finset (Fin (b+1)):=univ.filter (fun j=>e j < 0)
lemma ZO {b:ℕ} (I:Finset (Fin (b+1))) (hI:I.Nonempty) (e:Fin (b+1)->ℤ) (q:¬ Yr e⊆I) (x:VG (powers (Qm I)) (Qu b)):Ql I hI e x=0:=by
 refine induction_on (fun f s=>?_) x;rw[ZQ];simp only[QN];rw[X1];intro z;apply q;intro j hj;have v:e j < 0:=(X3.1 hj).2
 by_contra hjI
 have w:=z j;rw[X1 hjI,Xo] at w;omega
lemma Yl {b:ℕ} (I:Finset (Fin (b+1))) (hI:I.Nonempty) (x:VG (powers (Qm I)) (Qu b)) (h:∀ e:Fin (b+1)->ℤ,Ql I hI e x=0):x=0:=by
 refine induction_on (fun f s=>?_) x h;intro hf
 have z:f=0:=by
  ext m;rw[qP];let k:=s.1.totalDegree/I.card;let e:Fin (b+1)->ℤ:=fun j=>(m j:ℤ)-if j∈I then (k:ℤ) else 0;have he:=hf e;rw[ZQ] at he;simp only[QN] at he;have q:∀ j:Fin (b+1),0<=e j+if j∈I then (k:ℤ) else 0:=(by intro j;simp only[e,jq];omega);rw[Xc q] at he;have hm:Finsupp.equivFunOnFinite.symm (fun j=>(e j+if j∈I then (k:ℤ) else 0).toNat)=m:=(by ext j;change (e j+if j∈I then (k:ℤ) else 0).toNat=m j;simp only[e,jq,zj])
  rwa [hm] at he
 rw[z,Xh]
lemma WX {b:ℕ} (I:Finset (Fin (b+1))) (hI:I.Nonempty)
  {x y:VG (powers (Qm I)) (Qu b)}
  (h:∀ e:Fin (b+1)->ℤ,Ql I hI e x=Ql I hI e y):x=y:=by
 apply sub_eq_zero.1;apply Yl I hI (x-y);intro e;rw[qj,h e,q9]
lemma WY {b:ℕ} (I:Finset (Fin (b+1))) (hI:I.Nonempty) (s:ℤ) (x:W0 (QQ I (QB b s))) (e:Fin (b+1)->ℤ) (c:Ql I hI e x.1≠0):∑ j:Fin (b+1),e j=s:=by
 have d:Ql I hI e ((QQ I (QB b s)).τ x.1)=(2:VP)^((∑ j:Fin (b+1),e j)-s)*Ql I hI e x.1:=by
  refine induction_on (fun (f:Qu b) t=>?_) x.1;let k:=t.1.totalDegree/I.card;have ht:Qm I^k=t.1:=Zq hI t
  have y:t.1.totalDegree=k*I.card:=by rw[<-ht,QL]
  change Ql I hI e ((2:VP)^(-(t.1.totalDegree:ℤ))•mk ((2:VP)^(-s)•Qy b f) t)=(2:VP)^((∑ j:Fin (b+1),e j)-s)*Ql I hI e (mk f t);rw[Xg,XV,ZQ,ZQ];simp only[QN];split_ifs with hok
  ·let m:Fin (b+1)→₀ℕ:=Finsupp.equivFunOnFinite.symm (fun j=>(e j+if j∈I then (k:ℤ) else 0).toNat)
   have z:(Qy b f).coeff m=(2:VP)^(m.sum fun _ r=>r)*f.coeff m:=by
    conv_lhs=>rw[f.as_sum]
    rw[XC,qt];rw[VS m]
    ·rw[Zr,qh,XD,Xc rfl,XV]
    ·intro u _ c;rw[Zr,qh,XD,X1 c,X8]
    ·intro v
     have h0:f.coeff m=0:=by simpa [MvPolynomial.mem_support_iff] using v
     rw[h0,VZ,VZ,qP]
   rw[qh,XV,z]
   have w:((m.sum fun _ r=>r:ℕ):ℤ)=(∑ j:Fin (b+1),e j)+(t.1.totalDegree:ℤ):=by
    rw[q6 _ _ (fun _=>rfl),zK,y];have a:∀ j:Fin (b+1),((m j:ℕ):ℤ)=e j+if j∈I then (k:ℤ) else 0:=(by intro j;change (((e j+if j∈I then (k:ℤ) else 0).toNat:ℕ):ℤ)=_;exact jj (hok j))
    simp_rw[a,Xf]
    congr 1;simp only[Finset.sum_ite,qd,jd,j7,jp,jK];ring
   rw[<-XO,<-XO,<-zpow_natCast,w,<-zpow_add₀ (by norm_num:(2:VP)≠0),<-zpow_add₀ (by norm_num:(2:VP)≠0)];congr 2;omega
  ·simp
 have g:(QQ I (QB b s)).τ x.1=x.1:=x.2;rw[g] at d
 have h:(2:VP)^((∑ j:Fin (b+1),e j)-s)=1:=by
  have l:((2:VP)^((∑ j:Fin (b+1),e j)-s)-1)*Ql I hI e x.1=0:=(by linear_combination -d);exact sub_eq_zero.1 ((mul_eq_zero.1 l).resolve_right c)
 have n:(∑ j:Fin (b+1),e j)-s=0:=by
  by_contra hnz
  have q:(2:VP)^((∑ j:Fin (b+1),e j)-s)≠(2:VP)^(0:ℤ):=KS hnz;rw[zpow_zero] at q;exact q h
 omega
lemma WN {b:ℕ} (I:Finset (Fin (b+1))) (hI:I.Nonempty) (x:VG (powers (Qm I)) (Qu b)):∃ E:Finset (Fin (b+1)->ℤ),∀ e,e∉E->Ql I hI e x=0:=by
 refine induction_on (fun f s=>?_) x;let k:=s.1.totalDegree/I.card;refine ⟨f.support.image (fun m j=>(m j:ℤ)-if j∈I then (k:ℤ) else 0),?_⟩;intro e he;rw[ZQ];simp only[QN];split_ifs with hok
 ·let m:Fin (b+1)→₀ℕ:=Finsupp.equivFunOnFinite.symm (fun j=>(e j+if j∈I then (k:ℤ) else 0).toNat)
  by_contra hne
  apply he;refine qA.2 ⟨m,MvPolynomial.mem_support_iff.2 hne,?_⟩;funext j
  change (((e j+if j∈I then (k:ℤ) else 0).toNat:ℕ):ℤ) -
   (if j∈I then (k:ℤ) else 0)=e j
  rw[jj (hok j),add_sub_cancel_right]
 ·rfl
def Y6 {b:ℕ} (I:Finset (Fin (b+1))) (s:ℤ) (E:Finset (Fin (b+1)->ℤ)) (K:ℕ) (hK:∀ e∈E,∀ j:Fin (b+1),-e j<=(K:ℤ)) (y:∀ e∈E,∑ j:Fin (b+1),e j=s) (c:(Fin (b+1)->ℤ)->VP):W0 (QQ I (QB b s)):=by
 let f:Qu b:=∑ e∈E,if Yr e⊆I then monomial (Finsupp.equivFunOnFinite.symm (fun j=>(e j+if j∈I then (K:ℤ) else 0).toNat)) (c e)
 else 0
 let sK:powers (Qm I):=⟨Qm I^K,⟨K,rfl⟩⟩;refine ⟨mk f sK,?_⟩;change (2:VP)^(-(sK.1.totalDegree:ℤ))•mk ((2:VP)^(-s)•Qy b f) sK=mk f sK
 have q:Qy b f=(2:VP)^(s+(sK.1.totalDegree:ℤ))•f:=by
  simp only[f,XC,Xa]
  refine VR rfl fun e he=>?_
  split_ifs with hsub
  ·rw[Zr,<-zpow_natCast];congr 2;rw[q6 _ _ (fun _=>rfl),zK];change ∑ j:Fin (b+1),(((e j+if j∈I then (K:ℤ) else 0).toNat:ℕ):ℤ)=s+((Qm I^K).totalDegree:ℤ);rw[QL]
   have w:∀ j:Fin (b+1),(((e j+if j∈I then (K:ℤ) else 0).toNat:ℕ):ℤ)=e j+if j∈I then (K:ℤ) else 0:=by
    intro j;apply jj
    by_cases hj:j∈I
    ·rw[Xc hj];have:=hK e he j;omega
    ·rw[X1 hj,Xo]
     by_contra hlt;push Not at hlt
     exact hj (hsub (X3.2 ⟨VQ j,hlt⟩))
   simp_rw[w,Xf,y e he]
   congr 1;simp only[Finset.sum_ite,qd,jd,j7,jp,jK];ring
  ·simp
 have z:∀(a:VP) (p:Qu b) (t:powers (Qm I)),a•mk p t=mk (a•p) t:=fun a p t=>by
  rw[<-algebraMap_smul (Qu b) a (mk p t),<-algebraMap_smul (Qu b) a p,XZ]
 rw[q,Xl,<-zpow_add₀ (by norm_num:(2:VP)≠0),
  z,Xl,<-zpow_add₀ (by norm_num:(2:VP)≠0)]
 have v:-(sK.1.totalDegree:ℤ)+(-s+(s+(sK.1.totalDegree:ℤ)))=0:=by omega
 rw[v,zpow_zero,Xu]
lemma Kn {b:ℕ} (I:Finset (Fin (b+1))) (hI:I.Nonempty) (s:ℤ) (E:Finset (Fin (b+1)->ℤ)) (K:ℕ) (hK:∀ e∈E,∀ j:Fin (b+1),-e j<=(K:ℤ)) (d:∀ e∈E,∑ j:Fin (b+1),e j=s) (c:(Fin (b+1)->ℤ)->VP) (e:Fin (b+1)->ℤ):Ql I hI e (Y6 I s E K hK d c).1=if e∈E/\Yr e⊆I then c e else 0:=by
 rw[Y6];erw[ZQ];have y:((Qm I)^K).totalDegree/I.card=K:=(by rw[QL,qv _ hI.card_pos]);rw[y];simp only[QN]
 by_cases he:e∈E/\Yr e⊆I
 ·rw[Xc he]
  have w:∀ j:Fin (b+1),0<=e j+if j∈I then (K:ℤ) else 0:=by
   intro j
   by_cases hj:j∈I
   ·rw[Xc hj];have:=hK e he.1 j;omega
   ·rw[X1 hj,Xo]
    by_contra hlt;push Not at hlt
    exact hj (he.2 (X3.2 ⟨VQ j,hlt⟩))
  rw[Xc w,qt];rw[VS e]
  ·rw[Xc he.2,XD,Xc rfl]
  ·intro e' v g;split_ifs with hsub'
   ·rw[XD,X1];intro z;apply g;funext j;have q:=VV (fun m:Fin (b+1)→₀ℕ=>m j) z;change (e' j+if j∈I then (K:ℤ) else 0).toNat=(e j+if j∈I then (K:ℤ) else 0).toNat at q
    have hok':0<=e' j+if j∈I then (K:ℤ) else 0:=by
     by_cases hj:j∈I
     ·rw[Xc hj];have:=hK e' v j;omega
     ·rw[X1 hj,Xo]
      by_contra hlt;push Not at hlt
      exact hj (hsub' (X3.2 ⟨VQ j,hlt⟩))
    have:=w j
    omega
   ·exact qP _
  ·intro f;exact (f he.1).elim
 ·rw[X1 he];split_ifs with w
  ·rw[qt]
   refine VT fun e' v=>?_
   split_ifs with hsub'
   ·rw[XD,X1];intro z
    have a:e'=e:=by
     funext j;have q:=VV (fun m:Fin (b+1)→₀ℕ=>m j) z;change (e' j+if j∈I then (K:ℤ) else 0).toNat=(e j+if j∈I then (K:ℤ) else 0).toNat at q
     have hok':0<=e' j+if j∈I then (K:ℤ) else 0:=by
      by_cases hj:j∈I
      ·rw[Xc hj];have:=hK e' v j;omega
      ·rw[X1 hj,Xo]
       by_contra hlt;push Not at hlt
       exact hj (hsub' (X3.2 ⟨VQ j,hlt⟩))
     have:=w j
     omega
    exact he ⟨a ▸ v,a ▸ hsub'⟩
   ·exact qP _
  ·rfl
def JI {b:ℕ} (M:Qn b):Prop:=(∀ x:(I:Z3 b 0)->W0 (QQ I.1 M),Zg M 0 x=0->x=0) ∧
 (∀(p:ℕ) (x:(I:Z3 b (p+1))->W0 (QQ I.1 M)),Zg M (p+1) x=0->∃ y:(I:Z3 b p)->W0 (QQ I.1 M),Zg M p y=x)
lemma Wm {b:ℕ} (X:Qh b) (q:ℤ) (h:JI (X.obj q)):(Js X).RowExact q:=by
 constructor
 ·intro x hx;apply h.1 x
  rwa [J6] at hx
 ·intro p hp x hx;obtain ⟨k,hk⟩:=qR (qG hp);have z:∀(n:ℕ) (hn:n=k+1) (x:(Js X).obj n q),(Js X).dh n q (n+1) q x=0->∃ y:(Js X).obj (n-1) q,(Js X).dh (n-1) q n q y=x:=(by rintro _ rfl x hx;rw[J6] at hx;obtain ⟨y,hy⟩:=h.2 k x hx;refine ⟨y,?_⟩;change (Js X).dh k q (k+1) q y=x;exact (J6 X k q y).trans hy);exact z p.val hk x hx
lemma JU {b:ℕ} (M:Qn b) [Subsingleton M.carrier]:JI M:=by
 have q:∀ I,Subsingleton (W0 (QQ I M)):=fun I=>⟨fun a b=>VW (by
   refine induction_on₂ (fun m1 m2 s1 s2=>?_) a.1 b.1
   rw[XM m1 0,XM m2 0,Xh,Xh])⟩
 constructor
 ·intro x _;funext I;exact (q I.1).elim _ _
 ·intro p x _;exact ⟨0,funext fun I=>(q I.1).elim _ _⟩
lemma Kw {b:ℕ} {s:ℤ} (H8:-(b:ℤ)<=s) (H9:s<=-1):JI (QB b s):=by
 have c:∀ e:Fin (b+1)->ℤ,∑ j:Fin (b+1),e j=s->(Yr e).Nonempty/\Yr e≠Finset.univ:=by
  intro e he;constructor
  ·by_contra hempty
   rw[Finset.not_nonempty_iff_eq_empty] at hempty
   have H7:∀ j:Fin (b+1),0<=e j:=by
    intro j
    by_contra H1;push Not at H1
    have a:j∈Yr e:=X3.2 ⟨VQ j,H1⟩;rw[hempty] at a;exact zY j a
   have w:0<=∑ j:Fin (b+1),e j:=Finset.sum_nonneg (fun j _=>H7 j);omega
  ·intro H0;have H2:∀ j:Fin (b+1),e j<=-1:=(by intro j;have a:j∈Yr e:=H0 ▸ VQ j;have H1:e j < 0:=(X3.1 a).2;omega);have w:∑ j:Fin (b+1),e j<=∑ _j:Fin (b+1),(-1:ℤ):=qx (fun j _=>H2 j);simp only[qd,XP,Xn,jp] at w;omega
 have q:∀(p:ℕ) (x:(I:Z3 b p)->W0 (QQ I.1 (QB b s))) (e:Fin (b+1)->ℤ) (J:Z3 b (p+1)),Ql J.1 (Qx J) e (Zg (QB b s) p x J).1=W4 (fun I=>Ql I.1 (Qx I) e (x I).1) J:=by
  intro p x e J;have H5:(Zg (QB b s) p x J).1=∑ j:Fin (b+1),(if hj:j∈J.1 then ((-1:VP)^Zk j J.1)•Zc (Jf (Xs j J.1) (Finset.card_pos.1 (by rw[VY hj,J.2];omega)) (QB b s)) (x ⟨J.1.erase j,by rw[VY hj,J.2];omega⟩) else (0:W0 (QQ J.1 (QB b s)))).1:=(by simp only[Zg,LinearMap.coe_mk,AddHom.coe_mk,jr]);rw[H5];erw[XC];simp only[W4]
  refine VR rfl fun j _=>?_
  by_cases hj:j∈J.1
  ·rw[X6 hj,X6 hj];have h1:(((-1:VP)^Zk j J.1)•Zc (Jf (Xs j J.1) (Finset.card_pos.1 (by rw[VY hj,J.2];omega)) (QB b s)) (x ⟨J.1.erase j,by rw[VY hj,J.2];omega⟩)).1=((-1:VP)^Zk j J.1)•((Jf (Xs j J.1) (Finset.card_pos.1 (by rw[VY hj,J.2];omega)) (QB b s)).QM (x ⟨J.1.erase j,by rw[VY hj,J.2];omega⟩).1):=rfl;rw[h1,JV,WP]
  ·rw[X7 hj,X7 hj];exact VZ _
 constructor
 ·intro x hx;funext I;apply VW;apply Yl I.1 (Qx I);intro e
  by_cases w:∑ j:Fin (b+1),e j=s
  ·obtain ⟨k,g⟩:=c e w
   exact (Yo (Yr e) k g).1
    (fun I'=>Ql I'.1 (Qx I') e (x I').1)
    (fun I' n=>ZO I'.1 (Qx I') e n (x I').1)
    (fun J=>by rw[<-q 0 x e J,hx];exact VZ _) I
  ·by_contra k
   exact w (WY I.1 (Qx I) s (x I) e k)
 ·intro p x hx;have H4:∀ J:Z3 b (p+1),∃ EJ:Finset (Fin (b+1)->ℤ),∀ e,e∉EJ->Ql J.1 (Qx J) e (x J).1=0:=fun J=>WN J.1 (Qx J) (x J).1
  choose EJ hEJ using H4
  let H6:Finset (Fin (b+1)->ℤ):=univ.biUnion EJ;let E:Finset (Fin (b+1)->ℤ):=H6.filter (fun e=>∑ j:Fin (b+1),e j=s);have l:∀ e∈E,∑ j:Fin (b+1),e j=s:=fun e he=>(X3.1 he).2
  have r:∀(J:Z3 b (p+1)) (e:Fin (b+1)->ℤ),e∉E->Ql J.1 (Qx J) e (x J).1=0:=by
   intro J e he
   by_cases w:∑ j:Fin (b+1),e j=s
   ·apply hEJ J e;intro a;exact he (X3.2 ⟨Finset.mem_biUnion.2 ⟨J,VQ J,a⟩,w⟩)
   ·by_contra k
    exact w (WY J.1 (Qx J) s (x J) e k)
  have t:∀ e:Fin (b+1)->ℤ,∃ u:Z3 b p->VP,(∀ I,¬ Yr e⊆I.1->u I=0)/\(e∈E->∀ J:Z3 b (p+1),W4 u J=Ql J.1 (Qx J) e (x J).1):=by
   intro e
   by_cases he:e∈E
   ·obtain ⟨k,g⟩:=c e (l e he)
    obtain ⟨u,z,d⟩:=(Yo (Yr e) k g).2 p
     (fun J=>Ql J.1 (Qx J) e (x J).1)
     (fun J n=>ZO J.1 (Qx J) e n (x J).1)
     (fun K=>by rw[<-q (p+1) x e K,hx];exact VZ _)
    exact ⟨u,z,fun _=>d⟩
   ·exact ⟨fun _=>0,fun _ _=>rfl,fun h=>(he h).elim⟩
  choose u z d using t
  let K:ℕ:=E.sup (fun e=>univ.sup (fun j:Fin (b+1)=>(-e j).toNat));have hK:∀ e∈E,∀ j:Fin (b+1),-e j<=(K:ℤ):=(by intro e he j;have h1:(-e j).toNat<=univ.sup (fun j':Fin (b+1)=>(-e j').toNat):=Finset.le_sup (f:=fun j':Fin (b+1)=>(-e j').toNat) (VQ j);have h2:univ.sup (fun j':Fin (b+1)=>(-e j').toNat)<=K:=Finset.le_sup (f:=fun e'=>univ.sup (fun j':Fin (b+1)=>(-e' j').toNat)) he;have h3:(-e j).toNat<=K:=zg h1 h2;omega);let y:(I:Z3 b p)->W0 (QQ I.1 (QB b s)):=fun I=>Y6 I.1 s E K hK l (fun e=>u e I);refine ⟨y,?_⟩;funext J;apply VW;apply WX J.1 (Qx J);intro e;rw[q p y e J]
  have v:∀ I:Z3 b p,Ql I.1 (Qx I) e (y I).1=if e∈E then u e I else 0:=by
   intro I;rw[Kn]
   by_cases he:e∈E
   ·rw[Xc he]
    by_cases m:Yr e⊆I.1
    ·rw[Xc ⟨he,m⟩]
    ·rw[X1 (fun h=>m h.2),z e I m]
   ·rw[X1 he,X1 (fun h=>he h.1)]
  by_cases he:e∈E
  ·have o:(fun I:Z3 b p=>Ql I.1 (Qx I) e (y I).1)=u e:=by
    funext I;rw[v I,Xc he]
   rw[o,d e he J]
  ·have o:(fun I:Z3 b p=>Ql I.1 (Qx I) e (y I).1)=0:=by
    funext I;rw[v I,X1 he];rfl
   rw[o,r J e he];simp[W4]
structure VB {b:ℕ} (M N:Qn b) where
 toHom:Q6 M N
 invHom:Q6 N M
 left_inv:∀ m,invHom.QM (toHom.QM m)=m
 right_inv:∀ n,toHom.QM (invHom.QM n)=n
def W6 {b:ℕ} {q:Type} [Fintype q] (F:q->Qn b):Qn b where
 carrier:=∀ i:q,(F i).carrier
 τ:=
  {toFun:=fun v i=>(F i).τ (v i)
   invFun:=fun v i=>(F i).τ.symm (v i)
   map_add':=fun u v=>by funext i;exact Xx _ _ _
   map_smul':=fun c v=>by funext i;exact Xg _ _ _
   left_inv:=fun v=>by funext i;exact (F i).τ.left_inv _
   right_inv:=fun v=>by funext i;exact (F i).τ.right_inv _ }
 τ_smul:=fun r v=>by funext i;exact (F i).τ_smul r (v i)
 Wb:=fun v=>by
  classical
  have w:∀ i:q,∃(Si:Finset ℤ) (ci:ℤ->(F i).carrier),v i=∑ k∈Si,ci k/\∀ k∈Si,(F i).τ (ci k)=(2:VP)^k•ci k:=fun i=>(F i).Wb (v i)
  choose S c hsum heig using w
  refine ⟨univ.biUnion S,fun k i=>if k∈S i then c i k else 0,?_,?_⟩
  ·funext i;rw[q8,hsum i];symm;rw[<-j8 (Finset.subset_biUnion_of_mem S (VQ i))]
   ·exact VR rfl fun k hk=>Xc hk
   ·intro k _ z;exact X1 z
  ·intro k _;funext i;change (F i).τ (if k∈S i then c i k else 0)=(2:VP)^k•(if k∈S i then c i k else 0);split_ifs with hk
   ·exact heig i k hk
   ·simp
def ZG {b:ℕ} {q:Type} [Fintype q] (F:q->Qn b) (i:q):Q6 (W6 F) (F i) where
 QM:=LinearMap.proj i
 comm_τ:=fun _=>rfl
def JJ {b:ℕ} {q:Type} [Fintype q][DecidableEq q] (F:q->Qn b) (i:q):Q6 (F i) (W6 F) where
 QM:=LinearMap.single (Qu b) (fun j=>(F j).carrier) i
 comm_τ:=fun m=>by
  funext j;change (single i ((F i).τ m):∀ k,(F k).carrier) j=(F j).τ ((single i m:∀ k,(F k).carrier) j)
  by_cases h:j=i
  ·subst h;simp
  ·simp[Xv h]
lemma WR {b:ℕ} {z:Type} [Fintype z][DecidableEq z] (F:z->Qn b) (I:Finset (Fin (b+1))) (x:W0 (QQ I (W6 F))):∑ i:z,Zc (Zl I (JJ F i)) (Zc (Zl I (ZG F i)) x)=x:=by
 apply VW;rw[jr]
 change ∑ i:z,(Zl I (JJ F i)).QM
   ((Zl I (ZG F i)).QM x.1)=x.1
 refine induction_on (fun v s=>?_) x.1
 have q:∀(T:Finset z) (g:z->(W6 F).carrier),∑ i∈T,mk (g i) s=mk (∑ i∈T,g i) s:=by
  intro T g
  induction T using cons_induction with
  | empty=>simp
  | cons a T ha ih=>
   rw[XH,XH,ih,XB,Xw];exact ⟨1,by simp[mul_smul,ql]⟩
 simp_rw[ZN]
 have h1:∑ i:z,mk ((JJ F i).QM ((ZG F i).QM v)) s=mk (∑ i:z,(JJ F i).QM ((ZG F i).QM v)) s:=q univ (fun i=>(JJ F i).QM ((ZG F i).QM v));erw[h1];congr 1;funext j;erw[q8];change ∑ i:z,(single i (v i):∀ k,(F k).carrier) j=v j;rw[VS j]
 ·simp
 ·intro i _ y;exact Xv (q4 y) _
 ·intro w;exact (w (VQ j)).elim
lemma UK {b:ℕ} {z:Type} [Fintype z] (F:z->Qn b) (hF:∀ i,JI (F i)):JI (W6 F):=by
 classical
 constructor
 ·intro x hx;funext I;rw[<-WR F I.1 (x I)]
  refine VT fun i _=>?_
  have w:Zg (F i) 0 (fun (I':Z3 b 0)=>Zc (Zl I'.1 (ZG F i)) (x I'))=0:=(by funext J;rw[<-ZV (ZG F i) 0 x J,hx];exact VZ _);have h0:Zc (Zl I.1 (ZG F i)) (x I)=0:=X4 ((hF i).1 _ w) I;rw[h0,VZ]
 ·intro p x hx;have j:∀ i:z,∃ yi:(I:Z3 b p)->W0 (QQ I.1 (F i)),Zg (F i) p yi=fun (J:Z3 b (p+1))=>Zc (Zl J.1 (ZG F i)) (x J):=(by intro i;apply (hF i).2 p;funext K;rw[<-ZV (ZG F i) (p+1) x K,hx];exact VZ _)
  choose yi hyi using j
  let g:z->(I:Z3 b p)->W0 (QQ I.1 (W6 F)):=fun i I=>Zc (Zl I.1 (JJ F i)) (yi i I);refine ⟨∑ i:z,g i,?_⟩;funext J;rw[XC,q8];have q:∀ i:z,Zg (W6 F) p (g i) J=Zc (Zl J.1 (JJ F i)) (Zc (Zl J.1 (ZG F i)) (x J)):=(by intro i;rw[<-ZV (JJ F i) p (yi i) J,hyi i])
  simp_rw[q]
  exact WR F J.1 (x J)
def Yk {b:ℕ} (I:Finset (Fin (b+1))) (M:Qn b):Q6 M (QQ I M) where
 QM:=
  {toFun:=fun m=>mk m (1:powers (Qm I))
   map_add':=fun x y=>by
    change mk (x+y) (1:powers (Qm I))=mk x (1:powers (Qm I))+mk y (1:powers (Qm I));rw[XB,Xw];exact ⟨1,by simp⟩
   map_smul':=fun r x=>by
    simp only[qN]
    exact (XZ r x (1:powers (Qm I))).symm }
 comm_τ:=fun m=>by
  change mk (M.τ m) (1:powers (Qm I))=(2:VP)^(-((1:Qu b).totalDegree:ℤ))•mk (M.τ m) (1:powers (Qm I));simp[j2]
lemma KY {b:ℕ} (I:Finset (Fin (b+1))) (M:Qn b) (m:M.carrier):(Yk I M).QM m=mk m 1:=rfl
lemma UA {b:ℕ} {I J:Finset (Fin (b+1))} (h:I⊆J) (hI:I.Nonempty) (M:Qn b) (m:M.carrier):(Jf h hI M).QM ((Yk I M).QM m)=(Yk J M).QM m:=by
 rw[KY,KY,Y5];have q:((1:powers (Qm I)).1.totalDegree)/I.card=0:=(by simp[j2]);simp only[q,zf,Xu];rfl
def ZY {b:ℕ} (M:Qn b):W0 M→ₗ[VP] ((I:Z3 b 0)->W0 (QQ I.1 M)) where
 toFun x I:=Zc (Yk I.1 M) x
 map_add' x y:=by funext I;exact Xx _ _ _
 map_smul' c x:=by funext I;exact Xg _ _ _
lemma Yp {b:ℕ} (M:Qn b) (x:W0 M):Zg M 0 (ZY M x)=0:=by
 funext J;simp only[Zg,LinearMap.coe_mk,AddHom.coe_mk,ZY];obtain ⟨a,c,d,hJ⟩:=Finset.card_eq_two.1 J.2
 have q:∀ j:Fin (b+1),(if hj:j∈J.1 then ((-1:VP)^Zk j J.1)•Zc (Jf (Xs j J.1) (Finset.card_pos.1 (by rw[VY hj,J.2];omega)) M) (Zc (Yk (J.1.erase j) M) x) else 0)=if j∈J.1 then ((-1:VP)^Zk j J.1)•Zc (Yk J.1 M) x else 0:=by
  intro j
  by_cases hj:j∈J.1
  ·rw[X6 hj,Xc hj];congr 1;exact VW (UA _ _ M x.1)
  ·rw[X7 hj,X1 hj]
 simp_rw[q]
 have w:=j8 (jl J.1)
  (fun j _ hj=>by
   change (if j∈J.1 then ((-1:VP)^Zk j J.1)•Zc (Yk J.1 M) x else 0)=0
   rw[X1 hj])
 rw[<-w];have z:(∑ j∈J.1,if j∈J.1 then ((-1:VP)^Zk j J.1)•Zc (Yk J.1 M) x else 0)=(∑ j∈J.1,(-1:VP)^Zk j J.1)•Zc (Yk J.1 M) x:=(by rw[Finset.sum_smul];exact VR rfl fun j hj=>Xc hj);rw[z]
 have v:∑ j∈J.1,(-1:VP)^Zk j J.1=0:=by
  rw[hJ,Finset.sum_pair d];rcases lt_or_gt_of_ne d with hac|hca
  ·have pa:Zk a {a,c}=0:=by
    simp only[Zk,jJ,je];intro y hy;simp only[XN,XX] at hy;rcases hy with rfl|rfl
    ·exact qM _
    ·exact not_lt.2 (le_of_lt hac)
   have pc:Zk c {a,c}=1:=by
    simp only[Zk]
    have hf:({a,c}:Finset (Fin (b+1))).filter (· < c)={a}:=by
     ext y;simp only[X3,XN,XX];constructor
     ·rintro ⟨rfl|rfl,hlt⟩
      ·rfl
      ·exact (qM _ hlt).elim
     ·rintro rfl;exact ⟨Or.inl rfl,hac⟩
    rw[hf,jx]
   rw[pa,pc];norm_num
  ·have pc:Zk c {a,c}=0:=by
    simp only[Zk,jJ,je];intro y hy;simp only[XN,XX] at hy;rcases hy with rfl|rfl
    ·exact not_lt.2 (le_of_lt hca)
    ·exact qM _
   have pa:Zk a {a,c}=1:=by
    simp only[Zk]
    have hf:({a,c}:Finset (Fin (b+1))).filter (· < a)={c}:=by
     ext y;simp only[X3,XN,XX];constructor
     ·rintro ⟨rfl|rfl,hlt⟩
      ·exact (qM _ hlt).elim
      ·rfl
     ·rintro rfl;exact ⟨Or.inr rfl,hca⟩
    rw[hf,jx]
   rw[pa,pc];norm_num
 rw[v,j4];rfl
lemma Jw {b:ℕ} {M N:Qn b} (f:Q6 M N) (x:W0 M) (I:Z3 b 0):Zc (Zl I.1 f) (ZY M x I)=ZY N (Zc f x) I:=by apply VW;change (Zl I.1 f).QM (mk x.1 1)=mk (f.QM x.1) 1;rw[ZN]
lemma WG {b:ℕ} (s:ℤ):Injective (ZY (QB b s)):=by
 intro x y w;apply VW;let I0:Z3 b 0:=⟨{0},by simp⟩;have h0:mk (x.1:Qu b) (1:powers (Qm I0.1))=mk (y.1:Qu b) (1:powers (Qm I0.1)):=VV Subtype.val (X4 w I0);apply MvPolynomial.ext;intro m;let e:Fin (b+1)->ℤ:=fun j=>(m j:ℤ);have he:=VV (Ql I0.1 (Qx I0) e) h0;erw[ZQ,ZQ] at he;have z:((1:powers (Qm I0.1)).1.totalDegree)/I0.1.card=0:=(by simp[j2]);rw[z] at he;simp only[QN,z7,ite_self,Xo,e] at he;have q:∀ j:Fin (b+1),(0:ℤ)<=(m j:ℤ):=fun j=>Nat.cast_nonneg _;rw[Xc q,Xc q] at he;have hm:Finsupp.equivFunOnFinite.symm (fun j=>((m j:ℤ)).toNat)=m:=(by ext j;change ((m j:ℤ)).toNat=m j;simp)
 rwa [hm] at he
lemma KF {b:ℕ} (hb:1<=b) (s:ℤ) (x:(I:Z3 b 0)->W0 (QQ I.1 (QB b s))) (hx:Zg (QB b s) 0 x=0):∃ y:W0 (QB b s),ZY (QB b s) y=x:=by
 let j0:Fin (b+1):=⟨0,by omega⟩;let j1:Fin (b+1):=⟨1,by omega⟩;let I0:Z3 b 0:=⟨{j0},by simp⟩;let I1:Z3 b 0:=⟨{j1},by simp⟩
 have v:∀(a c:Fin (b+1)) (z:a≠c) (e:Fin (b+1)->ℤ),Ql {a} (Xt a) e (x ⟨{a},by simp⟩).1=Ql {c} (Xt c) e (x ⟨{c},by simp⟩).1:=by
  intro a c z e;let J:Z3 b 1:=⟨{a,c},Finset.card_pair z⟩;have hJ:Ql J.1 (Qx J) e (Zg (QB b s) 0 x J).1=0:=(by rw[hx];exact VZ _);have Hd:(Zg (QB b s) 0 x J).1=∑ j:Fin (b+1),(if hj:j∈J.1 then ((-1:VP)^Zk j J.1)•Zc (Jf (Xs j J.1) (Finset.card_pos.1 (by rw[VY hj,J.2];omega)) (QB b s)) (x ⟨J.1.erase j,by rw[VY hj,J.2]⟩) else (0:W0 (QQ J.1 (QB b s)))).1:=(by simp only[Zg,LinearMap.coe_mk,AddHom.coe_mk,jr]);rw[Hd] at hJ;erw[XC] at hJ
  have d:=j8 (jl J.1) (fun j _ hj=>by
   change Ql J.1 (Qx J) e
    ((if Hb:j∈J.1 then ((-1:VP)^Zk j J.1)•Zc (Jf (Xs j J.1) (Finset.card_pos.1 (by rw[VY Hb,J.2];omega)) (QB b s))
        (x ⟨J.1.erase j,by rw[VY Hb,J.2]⟩)
     else (0:W0 (QQ J.1 (QB b s)))).1)=0
   rw[X7 hj];exact VZ _)
  rw[<-d] at hJ;have k:a∈J.1:=jw a {c};have f:c∈J.1:=qL (Finset.mem_singleton_self c);have q:(∑ j∈({a,c}:Finset (Fin (b+1))),Ql J.1 (Qx J) e (if hj:j∈J.1 then ((-1:VP)^Zk j J.1)•Zc (Jf (Xs j J.1) (Finset.card_pos.1 (by rw[VY hj,J.2];omega)) (QB b s)) (x ⟨J.1.erase j,by rw[VY hj,J.2]⟩) else (0:W0 (QQ J.1 (QB b s)))).1)=0:=hJ;rw[Finset.sum_pair z,X6 k,X6 f] at q
  have Hi:J.1.erase a={c}:=by
   ext y;simp only[J,qB,XN,XX];constructor
   ·rintro ⟨h1,rfl|rfl⟩;exact (h1 rfl).elim;rfl
   ·rintro rfl;exact ⟨z.symm,Or.inr rfl⟩
  have Hh:J.1.erase c={a}:=by
   ext y;simp only[J,qB,XN,XX];constructor
   ·rintro ⟨h1,rfl|rfl⟩;rfl;exact (h1 rfl).elim
   ·rintro rfl;exact ⟨z,Or.inl rfl⟩
  have H0:∀(l n:Z3 b 0),l=n->Ql l.1 (Qx l) e (x l).1=Ql n.1 (Qx n) e (x n).1:=(by rintro l _ rfl;rfl);have p:Ql J.1 (Qx J) e (((-1:VP)^Zk a J.1)•Zc (Jf (Xs a J.1) (Finset.card_pos.1 (by rw[VY k,J.2];omega)) (QB b s)) (x ⟨J.1.erase a,by rw[VY k,J.2]⟩)).1=((-1:VP)^Zk a J.1)*Ql {c} (Xt c) e (x ⟨{c},by simp⟩).1:=(by have h1:(((-1:VP)^Zk a J.1)•Zc (Jf (Xs a J.1) (Finset.card_pos.1 (by rw[VY k,J.2];omega)) (QB b s)) (x ⟨J.1.erase a,by rw[VY k,J.2]⟩)).1=((-1:VP)^Zk a J.1)•((Jf (Xs a J.1) (Finset.card_pos.1 (by rw[VY k,J.2];omega)) (QB b s)).QM (x ⟨J.1.erase a,by rw[VY k,J.2]⟩).1):=rfl;rw[h1,JV,WP];congr 1;exact H0 ⟨J.1.erase a,by rw[VY k,J.2]⟩ ⟨{c},by simp⟩ (VW Hi));have o:Ql J.1 (Qx J) e (((-1:VP)^Zk c J.1)•Zc (Jf (Xs c J.1) (Finset.card_pos.1 (by rw[VY f,J.2];omega)) (QB b s)) (x ⟨J.1.erase c,by rw[VY f,J.2]⟩)).1=((-1:VP)^Zk c J.1)*Ql {a} (Xt a) e (x ⟨{a},by simp⟩).1:=(by have h1:(((-1:VP)^Zk c J.1)•Zc (Jf (Xs c J.1) (Finset.card_pos.1 (by rw[VY f,J.2];omega)) (QB b s)) (x ⟨J.1.erase c,by rw[VY f,J.2]⟩)).1=((-1:VP)^Zk c J.1)•((Jf (Xs c J.1) (Finset.card_pos.1 (by rw[VY f,J.2];omega)) (QB b s)).QM (x ⟨J.1.erase c,by rw[VY f,J.2]⟩).1):=rfl;rw[h1,JV,WP];congr 1;exact H0 ⟨J.1.erase c,by rw[VY f,J.2]⟩ ⟨{a},by simp⟩ (VW Hh));rw[p,o] at q;rcases lt_or_gt_of_ne z with hac|hca
  ·have pa:Zk a J.1=0:=by
    simp only[Zk,J,jJ,je];intro y hy;simp only[XN,XX] at hy;rcases hy with rfl|rfl
    ·exact qM _
    ·exact not_lt.2 (le_of_lt hac)
   have pc:Zk c J.1=1:=by
    simp only[Zk,J]
    have hf:({a,c}:Finset (Fin (b+1))).filter (· < c)={a}:=by
     ext y;simp only[X3,XN,XX];constructor
     ·rintro ⟨rfl|rfl,hlt⟩
      ·rfl
      ·exact (qM _ hlt).elim
     ·rintro rfl;exact ⟨Or.inl rfl,hac⟩
    rw[hf,jx]
   rw[pa,pc] at q;linear_combination -q
  ·have pc:Zk c J.1=0:=by
    simp only[Zk,J,jJ,je];intro y hy;simp only[XN,XX] at hy;rcases hy with rfl|rfl
    ·exact not_lt.2 (le_of_lt hca)
    ·exact qM _
   have pa:Zk a J.1=1:=by
    simp only[Zk,J]
    have hf:({a,c}:Finset (Fin (b+1))).filter (· < a)={c}:=by
     ext y;simp only[X3,XN,XX];constructor
     ·rintro ⟨rfl|rfl,hlt⟩
      ·exact (qM _ hlt).elim
      ·rfl
     ·rintro rfl;exact ⟨Or.inr rfl,hca⟩
    rw[hf,jx]
   rw[pa,pc] at q;linear_combination q
 have H7:j0≠j1:=by intro h;have:=VV Fin.val h;simp[j0,j1] at this
 have Hf:∀ e:Fin (b+1)->ℤ,Ql {j0} (Xt j0) e (x I0).1≠0->∀ j:Fin (b+1),0<=e j:=by
  intro e z j
  by_contra hlt;push Not at hlt
  have H6:j∈Yr e:=X3.2 ⟨VQ j,hlt⟩
  by_cases hj:j=j0
  ·rw[v j0 j1 H7 e] at z;apply z;apply ZO {j1} (Xt j1) e;intro d;exact H7 (XX.1 (d (hj ▸ H6)))
  ·apply z;apply ZO {j0} (Xt j0) e;intro d;exact hj (XX.1 (d H6))
 obtain ⟨E0,Hj⟩:=WN {j0} (Xt j0) (x I0).1;let E:=E0.filter (fun e=>(∀ j,0<=e j)/\∑ j,e j=s)
 let g:Qu b:=∑ e∈E,monomial (Finsupp.equivFunOnFinite.symm (fun j=>(e j).toNat))
   (Ql {j0} (Xt j0) e (x I0).1)
 have H2:g∈W0 (QB b s):=by
  change (2:VP)^(-s)•Qy b g=g
  have H1:Qy b g=(2:VP)^s•g:=by
   simp only[g,XC,Xa]
   refine VR rfl fun e he=>?_
   have w:∀ j,0<=e j:=(X3.1 he).2.1;have H4:∑ j,e j=s:=(X3.1 he).2.2;rw[Zr,<-zpow_natCast];congr 1
   have H9:(((Finsupp.equivFunOnFinite.symm (fun j=>(e j).toNat)).sum fun _ r=>r:ℕ):ℤ)=s:=by
    rw[q6 _ _ (fun _=>rfl),zK];change ∑ j:Fin (b+1),(((e j).toNat:ℕ):ℤ)=s
    have:∀ j,(((e j).toNat:ℕ):ℤ)=e j:=fun j=>jj (w j)
    simp_rw[this,H4]
   rw[H9]
  rw[H1,Xl,<-zpow_add₀ (by norm_num:(2:VP)≠0),neg_add_cancel,zpow_zero,Xu]
 refine ⟨⟨g,H2⟩,?_⟩;funext I;obtain ⟨a,ha⟩:=Finset.card_eq_one.1 I.2;have Ha:I=⟨{a},by simp⟩:=VW ha;subst Ha;apply VW;apply WX {a} (Xt a);intro e;change Ql {a} (Xt a) e (mk g 1)=Ql {a} (Xt a) e (x ⟨{a},by simp⟩).1
 have t:Ql {a} (Xt a) e (x ⟨{a},by simp⟩).1=Ql {j0} (Xt j0) e (x I0).1:=by
  by_cases He:a=j0
  ·subst He;rfl
  ·exact v a j0 He e
 rw[t,ZQ];have Hc:((1:powers (Qm ({a}:Finset (Fin (b+1))))).1.totalDegree)/({a}:Finset (Fin (b+1))).card=0:=(by simp[j2]);rw[Hc];simp only[QN,z7,ite_self,Xo]
 by_cases he:e∈E
 ·have w:∀ j,0<=e j:=(X3.1 he).2.1;rw[Xc w];simp only[g,qt];rw[VS e]
  ·rw[XD,Xc rfl]
  ·intro e' H5 z;rw[XD,X1];intro u;apply z;funext j;have hj:=VV (fun m:Fin (b+1)→₀ℕ=>m j) u;change (e' j).toNat=(e j).toNat at hj;have h1:=(X3.1 H5).2.1 j;have h2:=w j;omega
  ·intro H8;exact (H8 he).elim
 ·symm
  have h0:Ql {j0} (Xt j0) e (x I0).1=0:=by
   by_contra z
   apply he;refine X3.2 ⟨?_,Hf e z,WY {j0} _ s (x I0) e z⟩
   by_contra H8
   exact z (Hj e H8)
  rw[h0];split_ifs with w
  ·symm;simp only[g,qt]
   refine VT fun e' H5=>?_
   rw[XD,X1];intro u;have Hg:e'=e:=(by funext j;have hj:=VV (fun m:Fin (b+1)→₀ℕ=>m j) u;change (e' j).toNat=(e j).toNat at hj;have h1:=(X3.1 H5).2.1 j;have h2:=w j;omega);exact he (Hg ▸ H5)
  ·rfl
lemma U3 {b:ℕ} {z:Type} [Fintype z] (F:z->Qn b) (hF:∀ i,Injective (ZY (F i))):Injective (ZY (W6 F)):=by
 intro x y q;apply VW;funext i;have h1:Zc (ZG F i) x=Zc (ZG F i) y:=(by apply hF i;funext I;rw[<-Jw,<-Jw,q]);exact VV Subtype.val h1
lemma UZ {b:ℕ} {z:Type} [Fintype z] (F:z->Qn b) (hF:∀ i x,Zg (F i) 0 x=0->∃ y,ZY (F i) y=x) (x:(I:Z3 b 0)->W0 (QQ I.1 (W6 F))) (hx:Zg (W6 F) 0 x=0):∃ y:W0 (W6 F),ZY (W6 F) y=x:=by
 classical
 have w:∀ i:z,∃ yi:W0 (F i),ZY (F i) yi=fun (I:Z3 b 0)=>Zc (Zl I.1 (ZG F i)) (x I):=(by intro i;apply hF i;funext J;rw[<-ZV (ZG F i) 0 x J,hx];exact VZ _)
 choose yi hyi using w
 let y:W0 (W6 F):=⟨fun i=>(yi i).1,funext fun i=>(yi i).2⟩;refine ⟨y,?_⟩;funext I;rw[<-WR F I.1 (ZY (W6 F) y I),<-WR F I.1 (x I)]
 refine VR rfl fun i _=>?_
 rw[Jw];have q:Zc (ZG F i) y=yi i:=VW rfl;rw[q,hyi i]
lemma Z1.kill_pos_cols {b:ℕ} (X:Z1 b) (n:ℤ) (g:∀ k:ℕ,1<=k->k<=b->X.RowExact (n-1 - k)) (w:X.tot.obj (n-1)) (c:∀ p:Fin (b+1),0 < p.val->X.tot.d (n-1) n w p=0):∃ w':X.tot.obj (n-1),X.tot.d (n-1) n w'=X.tot.d (n-1) n w/\∀ p:Fin (b+1),0 < p.val->w' p=0:=by
 have l:∀(r:ℕ) (hr:r<=b),∃ w':X.tot.obj (n-1),X.tot.d (n-1) n w'=X.tot.d (n-1) n w/\∀ p:Fin (b+1),b-r < p.val->w' p=0:=by
  intro r
  induction r with
  | zero=>
   intro _;refine ⟨w,rfl,fun p hp=>by omega⟩
  | succ r ih=>
   intro hr;obtain ⟨w',a,j⟩:=ih (by omega);let k:=b-r
   have H6:1<=k:=by omega
   have H5:k<=b:=by omega
   let pk:Fin (b+1):=⟨k,by omega⟩
   have o:X.dh k (n-1 - k) (k+1) (n-1 - k) (w' pk)=0:=by
    by_cases H2:k=b
    ·have:=X.YI (k+1) (n-1 - k) (by omega)
     exact XM _ _
    ·let v:Fin (b+1):=⟨k+1,by omega⟩;have q:X.tot.d (n-1) n w' v=0:=(by rw[a];exact c v (by simp[v]));rw[X.tot_d_apply (by omega)] at q;simp only[v,j9,X6 (by omega:0 < k+1)] at q;have e:w' v=0:=j v (by simp[v,k])
     have x:k+1-1=k:=by omega
     have f:X.dh (k+1-1) (n-1 - ↑(k+1-1)) (k+1) (n - ↑(k+1)) (w' ⟨k+1-1,by omega⟩)=X.dh k (n-1 - ↑k) (k+1) (n - ↑(k+1)) (w' pk):=by
      have H0:∀(m:ℕ) (hm:m < b+1) (H8:m=k),X.dh m (n-1 - ↑m) (k+1) (n - ↑(k+1)) (w' ⟨m,hm⟩)=X.dh k (n-1 - ↑k) (k+1) (n - ↑(k+1)) (w' pk):=(by rintro _ _ rfl;rfl);exact H0 (k+1-1) (by omega) x
     change ((-1:VP)^(k+1))•X.dv (k+1) (n-1 - ↑(k+1)) (n - ↑(k+1)) (w' v)+X.dh (k+1-1) (n-1 - ↑(k+1-1)) (k+1) (n - ↑(k+1)) (w' ⟨k+1-1,by omega⟩)=0 at q;rw[e,VZ,X8,XK,f] at q;have s:=VV (X.QJ (k+1) (show n - ↑(k+1)=n-1 - ↑k by omega)) q
     rwa [VZ,X.eqHomQ_dh] at s
   obtain ⟨u,hu⟩:=(g k H6 H5).2 pk (by simp[pk];omega) (w' pk) o
   let U:X.tot.obj (n-2):=fun p=>if hp:p.val=k-1 then hp ▸ X.QJ (k-1) (show n-1 - ↑k=n-2 - ↑(k-1) by omega) u
    else 0
   let w'':X.tot.obj (n-1):=w' - X.tot.d (n-2) (n-1) U;refine ⟨w'',?_,?_⟩
   ·rw[qj,X.tot.d_sq,jT,a]
   ·intro p hp;change w' p-X.tot.d (n-2) (n-1) U p=0;rw[X.tot_d_apply (by omega)]
    by_cases H4:p.val=k
    ·have h:p=pk:=XS H4;subst h
     have y:0 < pk.val:=by simp[pk];omega
     rw[X6 y]
     have t:U pk=0:=by simp[U,pk,X7 (by omega:k≠k-1)]
     have z:U ⟨pk.val-1,by omega⟩=X.QJ (k-1) (show n-1 - ↑k=n-2 - ↑(k-1) by omega) u:=(by simp[U,pk]);rw[t,VZ,X8,XK,z]
     change w' pk-X.dh (k-1) (n-2 - ↑(k-1)) k (n-1 - ↑k)
       (X.QJ (k-1) (show n-1 - ↑k=n-2 - ↑(k-1) by omega) u)=0
     rw[X.dh_eqHomQ,hu,q9]
    ·have H7:b-r < p.val:=by omega
     rw[j p H7]
     have H1:U p=0:=by simp[U,X7 (by omega:p.val≠k-1)]
     rw[H1,VZ,X8,XK];split_ifs with y
     ·have z:U ⟨p.val-1,by omega⟩=0:=by
       simp[U,X7 (by omega:p.val-1≠k-1)]
      rw[z,VZ,q9]
     ·simp
 obtain ⟨w',a,j⟩:=l b zG;exact ⟨w',a,fun p hp=>j p (by omega)⟩
lemma K7 {b:ℕ} (hb:1<=b) (E:Qh b) (h2:Subsingleton (E.obj 2).carrier) (Ha:∀ q:ℤ,q<=-1->JI (E.obj q)) (H4:Injective (ZY (E.obj 0))) (H1:Injective (ZY (E.obj 1))) (H2:∀ x,Zg (E.obj 0) 0 x=0->∃ y,ZY (E.obj 0) y=x) (H5:(Js E).tot.IsExact):Bijective (Zc (E.d 0 1)):=by
 let X:=Js E;have H6:∀ q:ℤ,q<=-1->X.RowExact q:=fun q hq=>Wm E q (Ha q hq);let p0:Fin (b+1):=⟨0,by omega⟩;let p1:Fin (b+1):=⟨1,by omega⟩;constructor
 ·
  intro v1 v2 hv;apply sub_eq_zero.1;set v:=v1-v2
  have Hh:Zc (E.d 0 1) v=0:=by simp[v,qj,hv]
  let g:X.obj 0 0:=ZY (E.obj 0) v
  let z:X.tot.obj 0:=fun p=>if hp:p.val=0 then hp ▸ X.QJ 0 (by omega:(0:ℤ)=0 - ↑(0:ℕ)) g
   else 0
  have m:X.tot.d 0 1 z=0:=by
   funext p;rw[X.tot_d_apply (by omega)];change _=(0:X.obj p.val (1-p.val))
   by_cases u:p.val=0
   ·have h:p=p0:=XS u;subst h;rw[X7 (by simp[p0]),Xo];have H8:z p0=X.QJ 0 (by omega:(0:ℤ)=0 - ↑(0:ℕ)) g:=(by simp[z,p0]);rw[H8,zf,Xu]
    change X.dv 0 (0 - ↑(0:ℕ)) (1 - ↑(0:ℕ))
      (X.QJ 0 (by omega:(0:ℤ)=0 - ↑(0:ℕ)) g)=0
    rw[X.dv_eqHomQ];funext I;change Zc (Zl I.1 (E.d 0 (1 - ↑(0:ℕ)))) (ZY (E.obj 0) v I)=0;rw[Jw]
    have hdv':Zc (E.d 0 (1 - ↑(0:ℕ))) v=0:=by simpa using Hh
    rw[hdv'];exact X4 (VZ (ZY (E.obj (1 - ↑(0:ℕ))))) I
   ·rw[X6 (qV u)]
    have Hd:z p=0:=by dsimp only[z];rw[X7 u]
    rw[Hd,VZ,X8,XK]
    by_cases Hf:p.val=1
    ·have h:p=p1:=XS Hf;subst h;have e:z ⟨p1.val-1,by omega⟩=X.QJ 0 (by omega:(0:ℤ)=0 - ↑(0:ℕ)) g:=(by simp[z,p1]);rw[e]
     change X.dh 0 (0 - ↑(0:ℕ)) 1 (1 - ↑(1:ℕ))
       (X.QJ 0 (by omega:(0:ℤ)=0 - ↑(0:ℕ)) g)=0
     rw[X.dh_eqHomQ];have Hj:X.dh 0 0 1 0 g=0:=(by rw[J6];exact Yp (E.obj 0) v);have j:=VV (X.QJ 1 (by omega:(0:ℤ)=1 - ↑(1:ℕ))) Hj
     rwa [VZ,X.eqHomQ_dh] at j
    ·have e:z ⟨p.val-1,by omega⟩=0:=by
      dsimp only[z];rw[X7 (by omega:p.val-1≠0)]
     rw[e,zZ]
  obtain ⟨w,hw⟩:=H5 0 z m;have n:∀ p:Fin (b+1),0 < p.val->X.tot.d (0-1) 0 w p=0:=(by intro p hp;rw[hw];dsimp only[z];rw[X7 (qG hp)]);obtain ⟨w',l,H0⟩:=X.kill_pos_cols 0 (fun k hk _=>H6 (0-1 - k) (by omega)) w n;rw[hw] at l
  have Hc:Zg (E.obj (-1)) 0 (X.QJ 0 (by omega:0-1 - ↑(0:ℕ)=-1) (w' p0))=0:=by
   have c:X.tot.d (0-1) 0 w' p1=z p1:=X4 l p1;rw[X.tot_d_apply (by omega)] at c;simp only[p1,j9,X6 (by omega:0 < 1)] at c
   have H7:z p1=0:=by simp[z,p1]
   rw[H7,H0 p1 (by simp[p1]),VZ,X8,XK] at c;have o:X.dh 0 (0-1 - ↑(0:ℕ)) 1 (0 - ↑(1:ℕ)) (w' p0)=0:=c;have j:=VV (X.QJ 1 (by omega:0 - ↑(1:ℕ)=-1)) o;rw[VZ,X.eqHomQ_dh] at j;have r:X.dh 0 (-1) 1 (-1) (X.QJ 0 (by omega:0-1 - ↑(0:ℕ)=-1) (w' p0))=0:=(by rw[X.dh_eqHomQ];exact j)
   rwa [J6] at r
  have t:X.QJ 0 (by omega:0-1 - ↑(0:ℕ)=-1) (w' p0)=0:=
   (Ha (-1) zG).1 _ Hc
  have H9:w' p0=0:=by
   have:=VV (X.QJ 0 (by omega:(-1:ℤ)=0-1 - ↑(0:ℕ))) t
   rwa [X.eqHomQ_trans,X.eqHomQ_refl,VZ] at this
  have Hg:g=0:=by
   have f:X.tot.d (0-1) 0 w' p0=z p0:=X4 l p0;rw[X.tot_d_apply (by omega)] at f
   have Hb:¬ (0 < p0.val):=by simp[p0]
   rw[X7 Hb,Xo,H9,VZ,X8] at f;have H8:z p0=X.QJ 0 (by omega:(0:ℤ)=0 - ↑(0:ℕ)) g:=(by simp[z,p0]);rw[H8] at f;have hp0_eq':(0:X.obj 0 (0 - ↑(0:ℕ)))=X.QJ 0 (by omega:(0:ℤ)=0 - ↑(0:ℕ)) g:=f
   have:=VV (X.QJ 0 (by omega:0 - ↑(0:ℕ)=(0:ℤ))) hp0_eq'
   rw[VZ,X.eqHomQ_trans,X.eqHomQ_refl] at this;exact this.symm
  exact H4 (Hg.trans (VZ (ZY (E.obj 0))).symm)
 ·
  intro y;let s:X.obj 0 1:=ZY (E.obj 1) y
  let z:X.tot.obj 1:=fun p=>if hp:p.val=0 then hp ▸ X.QJ 0 (by omega:(1:ℤ)=1 - ↑(0:ℕ)) s
   else 0
  have m:X.tot.d 1 2 z=0:=by
   funext p;rw[X.tot_d_apply (by omega)];change _=(0:X.obj p.val (2-p.val))
   by_cases u:p.val=0
   ·have h:p=p0:=XS u;subst h;rw[X7 (by simp[p0]),Xo]
    have He:Subsingleton (X.obj 0 (2 - ↑(0:ℕ))):=by
     have h2':Subsingleton (E.obj (2 - ↑(0:ℕ))).carrier:=by simpa using h2
     refine ⟨fun a b=>funext fun I=>VW ?_⟩;refine induction_on₂ (fun m1 m2 s1 s2=>?_) (a I).1 (b I).1;rw[XM m1 0,XM m2 0,Xh,Xh]
    exact He.elim _ _
   ·rw[X6 (qV u)]
    have Hd:z p=0:=by dsimp only[z];rw[X7 u]
    rw[Hd,VZ,X8,XK]
    by_cases Hf:p.val=1
    ·have h:p=p1:=XS Hf;subst h;have e:z ⟨p1.val-1,by omega⟩=X.QJ 0 (by omega:(1:ℤ)=1 - ↑(0:ℕ)) s:=(by simp[z,p1]);rw[e]
     change X.dh 0 (1 - ↑(0:ℕ)) 1 (2 - ↑(1:ℕ))
       (X.QJ 0 (by omega:(1:ℤ)=1 - ↑(0:ℕ)) s)=0
     rw[X.dh_eqHomQ];have Hi:X.dh 0 1 1 1 s=0:=(by rw[J6];exact Yp (E.obj 1) y);have j:=VV (X.QJ 1 (by omega:(1:ℤ)=2 - ↑(1:ℕ))) Hi
     rwa [X.eqHomQ_dh,VZ] at j
    ·have e:z ⟨p.val-1,by omega⟩=0:=by
      dsimp only[z];rw[X7 (by omega:p.val-1≠0)]
     rw[e,zZ]
  obtain ⟨w,hw⟩:=H5 1 z m;have n:∀ p:Fin (b+1),0 < p.val->X.tot.d (1-1) 1 w p=0:=(by intro p hp;rw[hw];dsimp only[z];rw[X7 (qG hp)]);obtain ⟨w',l,H0⟩:=X.kill_pos_cols 1 (fun k hk _=>H6 (1-1 - k) (by omega)) w n;rw[hw] at l
  have Hc:Zg (E.obj 0) 0 (X.QJ 0 (by omega:(1:ℤ)-1 - ↑(0:ℕ)=0) (w' p0))=0:=by
   have c:X.tot.d (1-1) 1 w' p1=z p1:=X4 l p1;rw[X.tot_d_apply (by omega)] at c;simp only[p1,j9,X6 (by omega:0 < 1)] at c
   have H7:z p1=0:=by simp[z,p1]
   rw[H7,H0 p1 (by simp[p1]),VZ,X8,XK] at c;have o:X.dh 0 ((1:ℤ)-1 - ↑(0:ℕ)) 1 ((1:ℤ) - ↑(1:ℕ)) (w' p0)=0:=c;have j:=VV (X.QJ 1 (by omega:(1:ℤ) - ↑(1:ℕ)=0)) o;rw[VZ,X.eqHomQ_dh] at j;have r:X.dh 0 0 1 0 (X.QJ 0 (by omega:(1:ℤ)-1 - ↑(0:ℕ)=0) (w' p0))=0:=(by rw[X.dh_eqHomQ];exact j)
   rwa [J6] at r
  obtain ⟨v,hv⟩:=H2 _ Hc;refine ⟨v,?_⟩;apply H1;let g:X.obj 0 0:=ZY (E.obj 0) v;have hv':g=X.QJ 0 (by omega:(1:ℤ)-1 - ↑(0:ℕ)=0) (w' p0):=hv;have f:X.tot.d (1-1) 1 w' p0=z p0:=X4 l p0;rw[X.tot_d_apply (by omega)] at f
  have Hb:¬ (0 < p0.val):=by simp[p0]
  rw[X7 Hb,Xo] at f
  have hp0_eq':X.dv 0 ((1:ℤ)-1 - ↑(0:ℕ)) ((1:ℤ) - ↑(0:ℕ)) (w' p0)=z p0:=by
   simpa only [p0,j9,zf,Xu] using f
  have H9:w' p0=X.QJ 0 (by omega:(0:ℤ)=(1:ℤ)-1 - ↑(0:ℕ)) g:=by
   have:=VV (X.QJ 0 (by omega:(0:ℤ)=(1:ℤ)-1 - ↑(0:ℕ))) hv'.symm
   rwa [X.eqHomQ_trans,X.eqHomQ_refl] at this
  have H8:z p0=X.QJ 0 (by omega:(1:ℤ)=(1:ℤ) - ↑(0:ℕ)) s:=(by simp[z,p0]);rw[H9,H8,X.dv_eqHomQ] at hp0_eq';have j:=VV (X.QJ 0 (by omega:(1:ℤ) - ↑(0:ℕ)=(1:ℤ))) hp0_eq';rw[X.eqHomQ_dv,X.eqHomQ_trans,X.eqHomQ_refl] at j;funext I;have hI:=X4 j I;change Zc (Zl I.1 (E.d 0 1)) (ZY (E.obj 0) v I)=ZY (E.obj 1) y I at hI
  rwa [Jw] at hI
end M1
end
section
namespace M3
open MvPolynomial
section AnyAlg
variable {A:Type*} [VO A][Algebra VP A]
def QY {b:ℕ} (u:Fin (b+1)->A):VN A:=∑ j:Fin (b+1),Polynomial.C (u j)*Polynomial.X^j.val
omit [Algebra VP A] in
lemma WL {b:ℕ} (u:Fin (b+1)->A):(QY u).natDegree<=b:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _=>?_
 calc (Polynomial.C (u j)*Polynomial.X^j.val).natDegree
     ≤ (Polynomial.C (u j)).natDegree+(Polynomial.X^j.val).natDegree:=
       Polynomial.natDegree_mul_le
   _<=0+j.val:=by
       rw[Polynomial.natDegree_C]
       exact Nat.add_le_add_left (Polynomial.natDegree_X_pow_le j.val) _
   _<=b:=by omega
omit [Algebra VP A] in
lemma U2 {b:ℕ} (u:Fin (b+1)->A) (n:ℕ):(QY u).coeff n=if h:n < b+1 then u ⟨n,h⟩ else 0:=by
 simp only[QY,qC,qX,jv,mul_ite,XL,Xe];split_ifs with h
 ·rw[VS ⟨n,h⟩]
  ·simp
  ·intro j _ w;rw[X1];intro q;exact w (XS q.symm)
  ·intro z;exact (z (VQ _)).elim
 ·refine VT fun j _=>?_
  rw[X1];intro q;exact h (q ▸ j.isLt)
def Qo (a:ℕ) {b:ℕ} (u:Fin (b+1)->A) (k:Fin (a*b+1)):A:=((QY u)^a).coeff k.val
omit [Algebra VP A] in
lemma Uc (a:ℕ) {b:ℕ} (u:Fin (b+1)->A):(QY u)^a=∑ k:Fin (a*b+1),Polynomial.C (Qo a u k)*Polynomial.X^k.val:=by
 have j:((QY u)^a).natDegree<=a*b:=zg zy (zW a (WL u));ext n;simp only[qC,qX,jv,mul_ite,XL,Xe]
 by_cases hn:n < a*b+1
 ·rw[VS ⟨n,hn⟩]
  ·simp[Qo]
  ·intro k _ w;rw[X1];intro q;exact w (XS q.symm)
  ·intro z;exact (z (VQ _)).elim
 ·rw[j6 (by omega)];symm
  refine VT fun k _=>?_
  rw[X1];intro q;exact hn (q ▸ k.isLt)
def Qw (a:ℕ) {b:ℕ} (u:Fin (b+1)->A) (m:Fin (a*b+b-1)) (k:Fin (a*b+1)):A:=if h:k.val<=m.val+1/\m.val+1<=k.val+b then (((a*(m.val+1-k.val):ℕ):VP)-(k.val:VP))•u ⟨m.val+1-k.val,by omega⟩
 else 0
def Wy (a:ℕ) {b:ℕ} (u:Fin (b+1)->A):(Fin (a*b+1)->A)→ₗ[A] A where
 toFun v:=∑ k:Fin (a*b+1),v k*Qo a u k
 map_add' v w:=by simp[zx,Xf]
 map_smul' r v:=by simp[XO,Xd]
def Uz (a:ℕ) {b:ℕ} (u:Fin (b+1)->A):(Fin (a*b+1)->A)→ₗ[A] (Fin (a*b+b-1)->A) where
 toFun f m:=∑ k:Fin (a*b+1),Qw a u m k*f k
 map_add' f g:=by funext m;simp[jk,Xf]
 map_smul' r f:=by funext m;simp[Xd,mul_left_comm]
def YB (a:ℕ) {b:ℕ} (u:Fin (b+1)->A):(Fin (a*b+b-1)->A)→ₗ[A] (Fin (a*b+1)->A) where
 toFun w k:=∑ m:Fin (a*b+b-1),Qw a u m k*w m
 map_add' w₁ w₂:=by funext k;simp[jk,Xf]
 map_smul' r w:=by funext k;simp[Xd,mul_left_comm]
lemma Ks (a:ℕ) {b:ℕ} (u:Fin (b+1)->A) (f:Fin (a*b+1)->A) (n:ℕ):let F:VN A:=∑ k:Fin (a*b+1),Polynomial.C (f k)*Polynomial.X^k.val
  (Polynomial.C (a:A)*F*derivative (QY u)-derivative F*QY u).coeff n =
  ∑ k:Fin (a*b+1),∑ j:Fin (b+1),if k.val+j.val=n+1 then ((((a*j.val:ℕ):VP)-(k.val:VP))•u j)*f k
   else 0:=by
 intro F
 have y:∀(k:Fin (a*b+1)) (j:Fin (b+1)),(Polynomial.C (a:A)*(Polynomial.C (f k)*Polynomial.X^k.val)*derivative (Polynomial.C (u j)*Polynomial.X^j.val)-derivative (Polynomial.C (f k)*Polynomial.X^k.val)*(Polynomial.C (u j)*Polynomial.X^j.val)).coeff n=if k.val+j.val=n+1 then ((((a*j.val:ℕ):VP)-(k.val:VP))•u j)*f k else 0:=by
  intro k j;rw[zc,zc,Polynomial.coeff_sub]
  have h1:(Polynomial.C (a:A)*(Polynomial.C (f k)*Polynomial.X^k.val)*(Polynomial.C (u j*(j.val:A))*Polynomial.X^(j.val-1))).coeff n=if j.val≠0/\k.val+(j.val-1)=n then (a:A)*f k*(u j*(j.val:A)) else 0:=by
   by_cases z:j.val=0
   ·simp[z]
   ·have w:Polynomial.C (a:A)*(Polynomial.C (f k)*Polynomial.X^k.val)*(Polynomial.C (u j*(j.val:A))*Polynomial.X^(j.val-1))=Polynomial.C ((a:A)*f k*(u j*(j.val:A)))*Polynomial.X^(k.val+(j.val-1)):=by
     simp only[XI,qS];ring
    rw[w,qX,jv,mul_ite,XL,Xe];simp[z,eq_comm]
  have h2:((Polynomial.C (f k*(k.val:A))*Polynomial.X^(k.val-1))*(Polynomial.C (u j)*Polynomial.X^j.val)).coeff n=if k.val≠0/\(k.val-1)+j.val=n then f k*(k.val:A)*u j else 0:=by
   by_cases q:k.val=0
   ·simp[q]
   ·have w:(Polynomial.C (f k*(k.val:A))*Polynomial.X^(k.val-1))*(Polynomial.C (u j)*Polynomial.X^j.val)=Polynomial.C (f k*(k.val:A)*u j)*Polynomial.X^((k.val-1)+j.val):=by
     simp only[XI,qS];ring
    rw[w,qX,jv,mul_ite,XL,Xe];simp[q,eq_comm]
  rw[h1,h2];have c:((((a*j.val:ℕ):VP)-(k.val:VP))•u j)*f k=(a:A)*f k*(u j*(j.val:A))-f k*(k.val:A)*u j:=(by rw[sub_smul,VX,VX,jV,jV,jK];ring)
  by_cases v:k.val+j.val=n+1
  ·rw[Xc v,c]
   by_cases z:j.val=0
   ·have q:k.val≠0:=by omega
    rw[X1 (fun h=>h.1 z),Xc ⟨q,by omega⟩,z,z7,Xe,
     Xe,zero_sub]
   ·by_cases q:k.val=0
    ·rw[Xc ⟨z,by omega⟩,X1 (fun h=>h.1 q),q,z7,Xe,
      X2,jT]
    ·rw[Xc ⟨z,by omega⟩,Xc ⟨q,by omega⟩]
  ·rw[X1 v,X1 (fun h=>v (by omega)),X1 (fun h=>v (by omega)),q9]
 have d:Polynomial.C (a:A)*F*derivative (QY u)-derivative F*QY u=∑ k:Fin (a*b+1),∑ j:Fin (b+1),(Polynomial.C (a:A)*(Polynomial.C (f k)*Polynomial.X^k.val)*derivative (Polynomial.C (u j)*Polynomial.X^j.val)-derivative (Polynomial.C (f k)*Polynomial.X^k.val)*(Polynomial.C (u j)*Polynomial.X^j.val)):=(by simp only[F,QY,XC,Xd,Xk,Xy];congr 1 <;> rw[X9]);rw[d,qC]
 refine VR rfl fun k _=>?_
 rw[qC];exact VR rfl fun j _=>y k j
lemma KW (a:ℕ) {b:ℕ} (u:Fin (b+1)->A) (f:Fin (a*b+1)->A) (m:Fin (a*b+b-1)):let F:VN A:=∑ k:Fin (a*b+1),Polynomial.C (f k)*Polynomial.X^k.val
  Uz a u f m=(Polynomial.C (a:A)*F*derivative (QY u)-derivative F*QY u).coeff m.val:=by
 intro F;rw[Ks];simp only[Uz,LinearMap.coe_mk,AddHom.coe_mk,Qw]
 refine VR rfl fun k _=>?_
 by_cases h:k.val<=m.val+1/\m.val+1<=k.val+b
 ·rw[X6 h];let j0:Fin (b+1):=⟨m.val+1-k.val,by omega⟩;symm;rw[VS j0]
  ·rw[Xc (by simp[j0];omega)]
  ·intro j _ z;rw[X1];intro w;apply z;apply XS;simp[j0];omega
  ·intro q;exact (q (VQ j0)).elim
 ·rw[X7 h,X2];symm
  refine VT fun j _=>?_
  rw[X1];intro w;exact h ⟨by omega,by omega⟩
lemma YC {a b:ℕ} (ha:1<=a) (u:Fin (b+1)->A):Uz a u (Qo a u)=0:=by
 funext m;rw[KW,<-Uc a u,Polynomial.derivative_pow];have z:(QY u)^(a-1)*QY u=(QY u)^a:=(by rw[<-jz,show a-1+1=a by omega])
 have q:Polynomial.C (a:A)*(QY u)^a*derivative (QY u)-Polynomial.C (a:A)*(QY u)^(a-1)*derivative (QY u)*QY u=0:=by
  calc Polynomial.C (a:A)*(QY u)^a*derivative (QY u) -
        Polynomial.C (a:A)*(QY u)^(a-1)*derivative (QY u) *
          QY u
      = Polynomial.C (a:A)*(QY u)^a*derivative (QY u) -
        Polynomial.C (a:A)*((QY u)^(a-1)*QY u) *
          derivative (QY u):=by ring
    _=0:=by rw[z,q9]
 rw[q,Polynomial.coeff_zero];rfl
end AnyAlg
def ZL (a b:ℕ):Prop:=∀(B:Type) [VO B][VK B][Algebra VP B] (u:Fin (b+1)->B),(∃ j:Fin (b+1),IsUnit (u j)) →
  ∃(e1:((Fin (b-1)->B)×(Fin (a*b)->B))≃ₗ[B] (Fin (a*b+b-1)->B))
   (e0:((Fin (a*b)->B)×B)≃ₗ[B] (Fin (a*b+1)->B)),
   (∀ x y,YB a u (e1 (x,y))=e0 (y,0)) ∧
   (∀ y z,Wy a u (e0 (y,z))=z)
lemma KC {R:Type*} [VO R] (S:VM R)
  {w z e:Type*} [AddCommGroup w][Module R w]
  [AddCommGroup z][Module R z][AddCommGroup e][Module R e]
  (f:w→ₗ[R] z) (g:z→ₗ[R] e)
  (b:∀(P:Ideal R) [P.IsPrime],Disjoint (S:Set R) (P:Set R)->∀ x:VG P.primeCompl z,map P.primeCompl g x=0->∃ y:VG P.primeCompl w,map P.primeCompl f y=x):
  ∀ x:VG S z,map S g x=0 →
   ∃ y:VG S w,map S f y=x:=by
 intro x hx;refine induction_on (fun m s=>?_) x hx;intro p;rw[VU,<-Xh s,Xw] at p;obtain ⟨t,ht⟩:=p;simp only[XG,X8,<-Xg] at ht
 have n:g ((t.1*s.1)•m)=0:=by rwa [mul_smul]
 let m':z:=(t.1*s.1)•m
 let J:Ideal R:=
  {carrier:={r:R|∃ a:w,f a=r•m'}
   add_mem':=by rintro H6 H5 ⟨a₁,h₁⟩ ⟨a₂,h₂⟩;exact ⟨a₁+a₂,by rw[Xx,h₁,h₂,qY]⟩
   zero_mem':=⟨0,by simp⟩
   smul_mem':=by rintro c r ⟨a,ha⟩;exact ⟨c•a,by rw[Xg,ha,XV,mul_smul]⟩ }
 have q:¬ Disjoint (S:Set R) (J:Set R):=by
  intro o;obtain ⟨P,j,H4,h⟩:=Ideal.exists_le_prime_disjoint J S o.symm;have hPdisj':Disjoint (S:Set R) (P:Set R):=h.symm
  have:P.IsPrime:=j
  have H2:map P.primeCompl g (mk m' 1)=0:=(by rw[VU,n,Xh]);obtain ⟨y,hy⟩:=b P hPdisj' (mk m' 1) H2;refine induction_on (fun a u=>?_) y hy;intro H0;rw[VU,Xw] at H0;obtain ⟨v,hv⟩:=H0;simp only[XG,Xu] at hv;have l:v.1*u.1∈J:=⟨v.1•a,by rw[Xg,hv,mul_smul]⟩;have k:v.1*u.1∈P:=H4 l;rcases j.mem_or_mem k with hvP|huP
  ·exact v.2 hvP
  ·exact u.2 huP
 rw[Set.not_disjoint_iff] at q;obtain ⟨r,H1,⟨a,ha⟩⟩:=q;let d:S:=⟨r,H1⟩*t*s*s;refine ⟨mk a d,?_⟩;rw[VU,Xw];refine ⟨1,?_⟩;simp only[Xu,XG,qH,d,ha,m',<-mul_smul];congr 1;ring
end M3
end
section
namespace M4a
section
open scoped Classical
def Q8 (z:ℤ):VP:=(-1:VP)^z
lemma Zs (a b:ℤ):Q8 (a+b)=Q8 a*Q8 b:=by simp[Q8,zpow_add₀ (by norm_num:(-1:VP)≠0)]
lemma Zf (a:ℤ):Q8 a*Q8 a=1:=by rw[<-Zs,Q8,<-two_mul,zpow_mul];norm_num
lemma Wo:Q8 0=1:=by simp[Q8]
lemma Y7:Q8 1=-1:=by simp[Q8]
lemma V2 (a:ℤ):Q8 (-a)=Q8 a:=by
 have h:Q8 (-a)*Q8 a=1:=by rw[<-Zs,neg_add_cancel,Wo]
 have h2:=Zf a
 have q:Q8 a≠0:=by simp[Q8,zpow_ne_zero]
 exact mul_right_cancel₀ q (h.trans h2.symm)
lemma V1 (a b:ℤ):Q8 (a-b)=Q8 a*Q8 b:=by rw[zC,Zs,V2]
lemma Yw (a:ℤ):Q8 (2*a)=1:=by rw[two_mul,Zs,Zf]
lemma U4 {α:Type*} (s:Finset α) (f:α->ℤ):Q8 (∑ i∈s,f i)=∏ i∈s,Q8 (f i):=by
 classical
 induction s using cons_induction with
 | empty=>simp[Wo]
 | cons a s ha ih=>rw[XH,qu,Zs,ih]
lemma Ye (a:ℤ):Q8 (a+1)+Q8 a=0:=by rw[Zs,Y7];ring
lemma ite_mul_ite {R:Type*} [MulZeroClass R] (P Q:Prop) [Decidable P][Decidable Q] (a b:R):(if P then a else 0)*(if Q then b else 0)=if P/\Q then a*b else 0:=by
 by_cases hP:P <;> by_cases hQ:Q <;> simp[hP,hQ]
structure Q7 (A:Type*) [VO A][Algebra VP A] where
 ι:Type
 [fin:Fintype ι]
 [dec:DecidableEq ι]
 deg:ι->ℤ
 mat:ι->ι->A
 shape:∀ b a,deg a+1≠deg b->mat b a=0
 d_sq:∀ c a,∑ b:ι,mat c b*mat b a=0
instance {A:Type*} [VO A][Algebra VP A] (C:Q7 A):Fintype C.ι:=C.fin
instance {A:Type*} [VO A][Algebra VP A] (C:Q7 A):DecidableEq C.ι:=C.dec
section GFreeCore
variable {A:Type*} [VO A][Algebra VP A]
abbrev Zo (C:Q7 A) (n:ℤ):={a:C.ι // C.deg a=n}
lemma YT (C:Q7 A) (j:ℤ) (f:C.ι->A) (h0:∀ b,C.deg b≠j->f b=0):(∑ b:Zo C j,f b.1)=∑ b:C.ι,f b:=by
 have h1:(∑ b:Zo C j,f b.1)=∑ b∈univ.filter (fun b:C.ι=>C.deg b=j),f b:=(Finset.sum_subtype (univ.filter (fun b:C.ι=>C.deg b=j)) (fun b=>by simp) f).symm;rw[h1]
 refine j8 (jl _) fun b _ hb=>?_
 exact h0 b (by simpa using hb)
def Q7.Yz (C:Q7 A):(C.ι->A)→ₗ[A] (C.ι->A) where
 toFun v b:=∑ a:C.ι,C.mat b a*v a
 map_add' v w:=by funext b;simp[jk,Xf]
 map_smul' r v:=by funext b;simp[Xd,mul_left_comm]
def Q7.d (C:Q7 A) (i j:ℤ):(Zo C i->A)→ₗ[A] (Zo C j->A) where
 toFun v b:=∑ a:Zo C i,C.mat b.1 a.1*v a
 map_add' v w:=by funext b;simp[jk,Xf]
 map_smul' r v:=by funext b;simp[Xd,mul_left_comm]
lemma Q7.d_shape (C:Q7 A) {i j:ℤ} (h:i+1≠j) (v:Zo C i->A):C.d i j v=0:=by
 funext b;simp only[Q7.d,LinearMap.coe_mk,AddHom.coe_mk,qr]
 refine VT fun a _=>?_
 rw[C.shape b.1 a.1 (by rw[a.2,b.2];exact h),X2]
lemma Q7.d_sq_deg (C:Q7 A) (i j k:ℤ) (v:Zo C i->A):C.d j k (C.d i j v)=0:=by
 by_cases h1:i+1=j
 ·by_cases h2:j+1=k
  ·funext c;simp only[Q7.d,LinearMap.coe_mk,AddHom.coe_mk,Xd,qr];rw[X9]
   refine VT fun a _=>?_
   have q:(∑ b:Zo C j,C.mat c.1 b.1*C.mat b.1 a.1)=∑ b:C.ι,C.mat c.1 b*C.mat b a.1:=YT C j (fun b=>C.mat c.1 b*C.mat b a.1) fun b z=>by
     rw[C.shape b a.1 (by rw[a.2];omega),Xe]
   calc ∑ b:Zo C j,C.mat c.1 b.1*(C.mat b.1 a.1*v a)
       = (∑ b:Zo C j,C.mat c.1 b.1*C.mat b.1 a.1)*v a:=by
         rw[Xk];exact VR rfl fun b _=>by ring
     _=0:=by rw[q,C.d_sq,X2]
  ·rw[C.d_shape h2]
 ·rw[C.d_shape h1,VZ]
structure Q0 (C D:Q7 A) where
 Q3:D.ι->C.ι->A
 QW:∀ b a,C.deg a≠D.deg b->Q3 b a=0
 comm:∀ c a,∑ b:C.ι,Q3 c b*C.mat b a=∑ b:D.ι,D.mat c b*Q3 b a
def Q0.QK {C D:Q7 A} (f:Q0 C D):(C.ι->A)→ₗ[A] (D.ι->A) where
 toFun v b:=∑ a:C.ι,f.Q3 b a*v a
 map_add' v w:=by funext b;simp[jk,Xf]
 map_smul' r v:=by funext b;simp[Xd,mul_left_comm]
def Q0.eval {C D:Q7 A} (f:Q0 C D) (i:ℤ):(Zo C i->A)→ₗ[A] (Zo D i->A) where
 toFun v b:=∑ a:Zo C i,f.Q3 b.1 a.1*v a
 map_add' v w:=by funext b;simp[jk,Xf]
 map_smul' r v:=by funext b;simp[Xd,mul_left_comm]
lemma Q0.eval_comm {C D:Q7 A} (f:Q0 C D) (i j:ℤ) (v:Zo C i->A):f.eval j (C.d i j v)=D.d i j (f.eval i v):=by
 by_cases h:i+1=j
 ·funext c;simp only[Q0.eval,Q7.d,LinearMap.coe_mk,AddHom.coe_mk,Xd]
  rw[X9];conv_rhs=>rw[X9]
  refine VR rfl fun a _=>?_
  have hL:(∑ b:Zo C j,f.Q3 c.1 b.1*C.mat b.1 a.1)=∑ b:C.ι,f.Q3 c.1 b*C.mat b a.1:=YT C j (fun b=>f.Q3 c.1 b*C.mat b a.1) fun b q=>by
    rw[C.shape b a.1 (by rw[a.2];omega),Xe]
  have hR:(∑ b:Zo D i,D.mat c.1 b.1*f.Q3 b.1 a.1)=∑ b:D.ι,D.mat c.1 b*f.Q3 b a.1:=YT D i (fun b=>D.mat c.1 b*f.Q3 b a.1) fun b q=>by
    rw[f.QW b a.1 (by rw[a.2];exact q4 q),Xe]
  calc ∑ b:Zo C j,f.Q3 c.1 b.1*(C.mat b.1 a.1*v a)
      = (∑ b:Zo C j,f.Q3 c.1 b.1*C.mat b.1 a.1)*v a:=by
        rw[Xk];exact VR rfl fun b _=>by ring
    _=(∑ b:D.ι,D.mat c.1 b*f.Q3 b a.1)*v a:=by rw[hL,f.comm]
    _=(∑ b:Zo D i,D.mat c.1 b.1*f.Q3 b.1 a.1)*v a:=by rw[hR]
    _=∑ b:Zo D i,D.mat c.1 b.1*(f.Q3 b.1 a.1*v a):=by
        rw[Xk];exact VR rfl fun b _=>by ring
 ·rw[C.d_shape h,D.d_shape h,VZ]
def Q0.id (C:Q7 A):Q0 C C where
 Q3 b a:=if b=a then 1 else 0
 QW b a h:=X1 (fun q:b=a=>h (q ▸ rfl))
 comm c a:=by simp
def Q0.comp {C D E:Q7 A} (g:Q0 D E) (f:Q0 C D):Q0 C E where
 Q3 c a:=∑ b:D.ι,g.Q3 c b*f.Q3 b a
 QW c a h:=VT fun b _=>by
  by_cases hb:C.deg a=D.deg b
  ·rw[g.QW c b (by omega),X2]
  ·rw[f.QW b a hb,Xe]
 comm d a:=by
  simp only[Xk,Xd]
  calc ∑ b:C.ι,∑ c:D.ι,g.Q3 d c*f.Q3 c b*C.mat b a
      = ∑ c:D.ι,g.Q3 d c*(∑ b:C.ι,f.Q3 c b*C.mat b a):=by
        rw[X9];refine VR rfl fun c _=>by
          rw[Xd];exact VR rfl fun b _=>by ring
    _=∑ c:D.ι,g.Q3 d c*(∑ b:D.ι,D.mat c b*f.Q3 b a):=by
        refine VR rfl fun c _=>by rw[f.comm]
    _=∑ b:D.ι,(∑ c:D.ι,g.Q3 d c*D.mat c b)*f.Q3 b a:=by
        simp_rw[Xd];rw[X9]
        refine VR rfl fun b _=>by
          rw[Xk];exact VR rfl fun c _=>by ring
    _=∑ b:D.ι,(∑ e:E.ι,E.mat d e*g.Q3 e b)*f.Q3 b a:=by
        refine VR rfl fun b _=>by rw[g.comm]
    _=∑ e:E.ι,∑ b:D.ι,E.mat d e*(g.Q3 e b*f.Q3 b a):=by
        simp_rw[Xk];rw[X9]
        refine VR rfl fun e _=>VR rfl fun b _=>by ring
structure Zx {C D:Q7 A} (f₁ f₂:Q0 C D) where
 Jg:D.ι->C.ι->A
 QW:∀ b a,D.deg b+1≠C.deg a->Jg b a=0
 homotopy:∀ b a,
  f₁.Q3 b a-f₂.Q3 b a =
   (∑ c:D.ι,D.mat b c*Jg c a)+(∑ c:C.ι,Jg b c*C.mat c a)
structure Je (C D:Q7 A) where
 toMap:Q0 C D
 invMap:Q0 D C
 leftH:Zx (invMap.comp toMap) (Q0.id C)
 rightH:Zx (toMap.comp invMap) (Q0.id D)
def Q7.map {B:Type*} [VO B][Algebra VP B] (g:A→ₐ[VP] B) (C:Q7 A):Q7 B where
 ι:=C.ι
 deg:=C.deg
 mat b a:=g (C.mat b a)
 shape b a h:=by rw[C.shape b a h,VZ]
 d_sq c a:=by simp_rw[<-XI];rw[<-XC,C.d_sq,VZ]
def Q0.map {B:Type*} [VO B][Algebra VP B] (g:A→ₐ[VP] B)
  {C D:Q7 A} (f:Q0 C D):Q0 (C.map g) (D.map g) where
 Q3 b a:=g (f.Q3 b a)
 QW b a h:=by rw[f.QW b a h,VZ]
 comm c a:=by simp only[Q7.map,<-XI,<-XC];exact VV g (f.comm c a)
def Q7.tensor (C D:Q7 A):Q7 A where
 ι:=C.ι×D.ι
 deg p:=C.deg p.1+D.deg p.2
 mat q p:=(if q.2=p.2 then C.mat q.1 p.1 else 0)+(if q.1=p.1 then Q8 (C.deg p.1)•D.mat q.2 p.2 else 0)
 shape q p h:=by
  have h1:(if q.2=p.2 then C.mat q.1 p.1 else 0)=0:=by
   split_ifs with h2
   ·exact C.shape q.1 p.1 (by rw[h2] at h;omega)
   ·rfl
  have h2:(if q.1=p.1 then Q8 (C.deg p.1)•D.mat q.2 p.2 else 0)=0:=by
   split_ifs with h1'
   ·rw[D.shape q.2 p.2 (by rw[h1'] at h;omega),X8]
   ·rfl
  rw[h1,h2,Xo]
 d_sq r p:=by
  rw[Xb]
  have h4:∀ x y,((if r.2=y then C.mat r.1 x else 0)+(if r.1=x then Q8 (C.deg x)•D.mat r.2 y else 0))*((if y=p.2 then C.mat x p.1 else 0)+(if x=p.1 then Q8 (C.deg p.1)•D.mat y p.2 else 0))=(if r.2=y/\y=p.2 then C.mat r.1 x*C.mat x p.1 else 0)+(if r.1=x/\x=p.1 then (Q8 (C.deg x)*Q8 (C.deg p.1))•(D.mat r.2 y*D.mat y p.2) else 0)+(if r.2=y/\x=p.1 then Q8 (C.deg p.1)•(C.mat r.1 x*D.mat y p.2) else 0)+(if r.1=x/\y=p.2 then Q8 (C.deg x)•(D.mat r.2 y*C.mat x p.1) else 0):=by
   intro x y;rw[zx,jk,jk,ite_mul_ite,ite_mul_ite,ite_mul_ite,ite_mul_ite];have ha:(if r.2=y/\x=p.1 then C.mat r.1 x*(Q8 (C.deg p.1)•D.mat y p.2) else 0)=if r.2=y/\x=p.1 then Q8 (C.deg p.1)•(C.mat r.1 x*D.mat y p.2) else 0:=(by split_ifs <;> simp[VX,mul_left_comm]);have hb:(if r.1=x/\y=p.2 then (Q8 (C.deg x)•D.mat r.2 y)*C.mat x p.1 else 0)=if r.1=x/\y=p.2 then Q8 (C.deg x)•(D.mat r.2 y*C.mat x p.1) else 0:=(by split_ifs <;> simp[VX,XO]);have hc:(if r.1=x/\x=p.1 then (Q8 (C.deg x)•D.mat r.2 y)*(Q8 (C.deg p.1)•D.mat y p.2) else 0)=if r.1=x/\x=p.1 then (Q8 (C.deg x)*Q8 (C.deg p.1))•(D.mat r.2 y*D.mat y p.2) else 0:=(by split_ifs <;> simp[VX,XI];ring);rw[ha,hb,hc];abel
  simp_rw[h4,Xf]
  have d:(∑ x:C.ι,∑ y:D.ι,if r.2=y/\y=p.2 then C.mat r.1 x*C.mat x p.1 else 0)=0:=by
   by_cases j:r.2=p.2
   ·rw[X9];rw[VS p.2]
    ·simp[j,C.d_sq]
    ·intro y _ w;refine VT fun x _=>X1 (fun h=>w h.2)
    ·intro z;exact (z (VQ _)).elim
   ·exact VT fun x _=>VT fun y _=>X1 (fun h=>j (h.1.trans h.2))
  have c:(∑ x:C.ι,∑ y:D.ι,if r.1=x/\x=p.1 then (Q8 (C.deg x)*Q8 (C.deg p.1))•(D.mat r.2 y*D.mat y p.2) else 0)=0:=by
   by_cases j:r.1=p.1
   ·rw[VS p.1]
    ·simp only[j,and_self,↓reduceIte,Zf,Xu,D.d_sq]
    ·intro x _ w;refine VT fun y _=>X1 (fun h=>w h.2)
    ·intro z;exact (z (VQ _)).elim
   ·exact VT fun x _=>VT fun y _=>X1 (fun h=>j (h.1.trans h.2))
  have b:(∑ x:C.ι,∑ y:D.ι,if r.2=y/\x=p.1 then Q8 (C.deg p.1)•(C.mat r.1 x*D.mat y p.2) else 0)=Q8 (C.deg p.1)•(C.mat r.1 p.1*D.mat r.2 p.2):=by
   rw[VS p.1]
   ·rw[VS r.2]
    ·simp
    ·intro y _ w;exact X1 (fun h=>w h.1.symm)
    ·intro z;exact (z (VQ _)).elim
   ·intro x _ w;exact VT fun y _=>X1 (fun h=>w h.2)
   ·intro z;exact (z (VQ _)).elim
  have a:(∑ x:C.ι,∑ y:D.ι,if r.1=x/\y=p.2 then Q8 (C.deg x)•(D.mat r.2 y*C.mat x p.1) else 0)=Q8 (C.deg r.1)•(C.mat r.1 p.1*D.mat r.2 p.2):=by
   rw[VS r.1]
   ·rw[VS p.2]
    ·simp[XQ]
    ·intro y _ w;exact X1 (fun h=>w h.2)
    ·intro z;exact (z (VQ _)).elim
   ·intro x _ w;exact VT fun y _=>X1 (fun h=>w h.1.symm)
   ·intro z;exact (z (VQ _)).elim
  rw[d,c,b,a,XK,XK,<-qY]
  by_cases v:C.deg p.1+1=C.deg r.1
  ·rw[<-v,jU (Q8 (C.deg p.1)),Ye,j4]
  ·rw[C.shape r.1 p.1 v,X2,X8]
def Q0.tensor {w z v j:Q7 A} (f:Q0 w z) (g:Q0 v j):Q0 (w.tensor v) (z.tensor j) where
 Q3 q p:=f.Q3 q.1 p.1*g.Q3 q.2 p.2
 QW q p h:=by
  by_cases h1:w.deg p.1=z.deg q.1
  ·rw[g.QW q.2 p.2 (by simp[Q7.tensor] at h;omega),Xe]
  ·rw[f.QW q.1 p.1 h1,X2]
 comm r p:=by
  change (∑ b:w.ι×v.ι,(f.Q3 r.1 b.1*g.Q3 r.2 b.2)*((if b.2=p.2 then w.mat b.1 p.1 else 0)+(if b.1=p.1 then Q8 (w.deg p.1)•v.mat b.2 p.2 else 0)))=∑ b:z.ι×j.ι,((if r.2=b.2 then z.mat r.1 b.1 else 0)+(if r.1=b.1 then Q8 (z.deg b.1)•j.mat r.2 b.2 else 0))*(f.Q3 b.1 p.1*g.Q3 b.2 p.2)
  rw[Xb];conv_rhs=>rw[Xb]
  have hL:∀ x y,(f.Q3 r.1 x*g.Q3 r.2 y)*((if y=p.2 then w.mat x p.1 else 0)+(if x=p.1 then Q8 (w.deg p.1)•v.mat y p.2 else 0))=(if y=p.2 then (f.Q3 r.1 x*w.mat x p.1)*g.Q3 r.2 y else 0)+(if x=p.1 then Q8 (w.deg p.1)•(f.Q3 r.1 x*(g.Q3 r.2 y*v.mat y p.2)) else 0):=by
   intro x y;by_cases hy:y=p.2 <;> by_cases hx:x=p.1 <;>
    simp[hy,hx,VX] <;> ring
  have hR:∀ x y,((if r.2=y then z.mat r.1 x else 0)+(if r.1=x then Q8 (z.deg x)•j.mat r.2 y else 0))*(f.Q3 x p.1*g.Q3 y p.2)=(if r.2=y then (z.mat r.1 x*f.Q3 x p.1)*g.Q3 y p.2 else 0)+(if r.1=x then Q8 (z.deg x)•(f.Q3 x p.1*(j.mat r.2 y*g.Q3 y p.2)) else 0):=by
   intro x y;by_cases hy:r.2=y <;> by_cases hx:r.1=x <;>
    simp[hy,hx,VX] <;> ring
  simp_rw[hL,hR,Xf]
  congr 1
  ·rw[X9];rw[VS p.2]
   ·simp only[↓reduceIte,<-Xk,f.comm];symm;rw[X9,VS r.2]
    ·simp only[↓reduceIte,<-Xk]
    ·intro y _ c;exact VT fun x _=>X1 (q4 c)
    ·intro a;exact (a (VQ _)).elim
   ·intro y _ c;exact VT fun x _=>X1 c
   ·intro a;exact (a (VQ _)).elim
  ·rw[VS p.1]
   ·simp only[↓reduceIte,<-Xa,<-Xd,g.comm];symm;rw[VS r.1]
    ·simp only[↓reduceIte,<-Xa,<-Xd]
     by_cases d:w.deg p.1=z.deg r.1
     ·rw[d]
     ·rw[f.QW r.1 p.1 d,X2,X8,X8]
    ·intro x _ c;exact VT fun y _=>X1 (q4 c)
    ·intro a;exact (a (VQ _)).elim
   ·intro x _ c;exact VT fun y _=>X1 c
   ·intro a;exact (a (VQ _)).elim
def Q7.hom (C D:Q7 A):Q7 A where
 ι:=C.ι×D.ι
 deg p:=D.deg p.2-C.deg p.1
 mat q p:=(if q.1=p.1 then D.mat q.2 p.2 else 0) -
  (if q.2=p.2 then Q8 (D.deg p.2-C.deg p.1)•C.mat p.1 q.1 else 0)
 shape q p h:=by
  have h1:(if q.1=p.1 then D.mat q.2 p.2 else 0)=0:=by
   split_ifs with h1'
   ·exact D.shape q.2 p.2 (by rw[h1'] at h;omega)
   ·rfl
  have h2:(if q.2=p.2 then Q8 (D.deg p.2-C.deg p.1)•C.mat p.1 q.1 else 0)=0:=by
   split_ifs with h2'
   ·rw[C.shape p.1 q.1 (by rw[h2'] at h;omega),X8]
   ·rfl
  rw[h1,h2,q9]
 d_sq r p:=by
  rw[Xb]
  have h4:∀ x y,((if r.1=x then D.mat r.2 y else 0)-(if r.2=y then Q8 (D.deg y-C.deg x)•C.mat x r.1 else 0))*((if x=p.1 then D.mat y p.2 else 0)-(if y=p.2 then Q8 (D.deg p.2-C.deg p.1)•C.mat p.1 x else 0))=(if r.1=x/\x=p.1 then D.mat r.2 y*D.mat y p.2 else 0)+(if r.2=y/\y=p.2 then (Q8 (D.deg y-C.deg x)*Q8 (D.deg p.2-C.deg p.1))•(C.mat p.1 x*C.mat x r.1) else 0)-((if r.1=x/\y=p.2 then Q8 (D.deg p.2-C.deg p.1)•(D.mat r.2 y*C.mat p.1 x) else 0)+(if r.2=y/\x=p.1 then Q8 (D.deg y-C.deg x)•(C.mat x r.1*D.mat y p.2) else 0)):=by
   intro x y;rw[jQ,ze,ze,ite_mul_ite,ite_mul_ite,ite_mul_ite,ite_mul_ite];have ha:(if r.1=x/\y=p.2 then D.mat r.2 y*(Q8 (D.deg p.2-C.deg p.1)•C.mat p.1 x) else 0)=if r.1=x/\y=p.2 then Q8 (D.deg p.2-C.deg p.1)•(D.mat r.2 y*C.mat p.1 x) else 0:=(by split_ifs <;> simp[VX,mul_left_comm]);have hb:(if r.2=y/\x=p.1 then (Q8 (D.deg y-C.deg x)•C.mat x r.1)*D.mat y p.2 else 0)=if r.2=y/\x=p.1 then Q8 (D.deg y-C.deg x)•(C.mat x r.1*D.mat y p.2) else 0:=(by split_ifs <;> simp[VX,XO]);have hc:(if r.2=y/\y=p.2 then (Q8 (D.deg y-C.deg x)•C.mat x r.1)*(Q8 (D.deg p.2-C.deg p.1)•C.mat p.1 x) else 0)=if r.2=y/\y=p.2 then (Q8 (D.deg y-C.deg x)*Q8 (D.deg p.2-C.deg p.1))•(C.mat p.1 x*C.mat x r.1) else 0:=(by split_ifs <;> simp[VX,XI];ring);rw[ha,hb,hc];abel
  simp_rw[h4,Xy,Xf]
  have e:(∑ x:C.ι,∑ y:D.ι,if r.1=x/\x=p.1 then D.mat r.2 y*D.mat y p.2 else 0)=0:=by
   by_cases j:r.1=p.1
   ·rw[VS p.1]
    ·simp[j,D.d_sq]
    ·intro x _ w;exact VT fun y _=>X1 (fun h=>w h.2)
    ·intro z;exact (z (VQ _)).elim
   ·exact VT fun x _=>VT fun y _=>X1 (fun h=>j (h.1.trans h.2))
  have d:(∑ x:C.ι,∑ y:D.ι,if r.2=y/\y=p.2 then (Q8 (D.deg y-C.deg x)*Q8 (D.deg p.2-C.deg p.1))•(C.mat p.1 x*C.mat x r.1) else 0)=0:=by
   by_cases j:r.2=p.2
   ·rw[X9,VS p.2]
    ·have v:∀ x:C.ι,(if r.2=p.2/\p.2=p.2 then (Q8 (D.deg p.2-C.deg x)*Q8 (D.deg p.2-C.deg p.1))•(C.mat p.1 x*C.mat x r.1) else 0)=Q8 1•(C.mat p.1 x*C.mat x r.1):=by
      intro x;rw[Xc ⟨j,rfl⟩]
      by_cases a:C.deg x+1=C.deg p.1
      ·rw[<-Zs,show D.deg p.2-C.deg x+(D.deg p.2-C.deg p.1)=2*(D.deg p.2-C.deg p.1)+1 by omega,Zs,Yw,XR]
      ·rw[C.shape p.1 x a,X2,X8,X8]
     rw[VR rfl fun x _=>v x,<-Xa,C.d_sq,X8]
    ·intro y _ w;exact VT fun x _=>X1 (fun h=>w h.2)
    ·intro z;exact (z (VQ _)).elim
   ·exact VT fun x _=>VT fun y _=>X1 (fun h=>j (h.1.trans h.2))
  have c:(∑ x:C.ι,∑ y:D.ι,if r.1=x/\y=p.2 then Q8 (D.deg p.2-C.deg p.1)•(D.mat r.2 y*C.mat p.1 x) else 0)=Q8 (D.deg p.2-C.deg p.1)•(D.mat r.2 p.2*C.mat p.1 r.1):=by
   rw[VS r.1]
   ·rw[VS p.2];simp
    ·intro y _ w;exact X1 (fun h=>w h.2)
    ·intro z;exact (z (VQ _)).elim
   ·intro x _ w;exact VT fun y _=>X1 (fun h=>w h.1.symm)
   ·intro z;exact (z (VQ _)).elim
  have b:(∑ x:C.ι,∑ y:D.ι,if r.2=y/\x=p.1 then Q8 (D.deg y-C.deg x)•(C.mat x r.1*D.mat y p.2) else 0)=Q8 (D.deg r.2-C.deg p.1)•(D.mat r.2 p.2*C.mat p.1 r.1):=by
   rw[VS p.1]
   ·rw[VS r.2];simp[XQ]
    ·intro y _ w;exact X1 (fun h=>w h.1.symm)
    ·intro z;exact (z (VQ _)).elim
   ·intro x _ w;exact VT fun y _=>X1 (fun h=>w h.2)
   ·intro z;exact (z (VQ _)).elim
  rw[e,d,c,b,XK,zero_sub,<-qY]
  by_cases hd:D.deg p.2+1=D.deg r.2
  ·rw[show D.deg r.2-C.deg p.1=(D.deg p.2-C.deg p.1)+1 by omega,
    jU (Q8 (D.deg p.2-C.deg p.1)),Ye,j4,jL]
  ·rw[D.shape r.2 p.2 hd,X2,X8,jL]
def Z9 (r:ℕ):Finset (Fin r×Fin r):=(univ.product univ).filter (fun p=>p.1 < p.2)
def V {C:Q7 A} {r:ℕ} (q:VJ (Fin r)) (t:Fin r->C.ι):VP:=∏ p∈Z9 r,if q p.2 < q p.1 then Q8 (C.deg (t p.1)*C.deg (t p.2)) else 1
lemma Wa {C:Q7 A} {r:ℕ} (t:Fin r->C.ι):V (1:VJ (Fin r)) t=1:=by
 simp only[V,Equiv.Perm.one_apply]
 refine qc fun p hp=>?_
 have q:p.1 < p.2:=(X3.1 hp).2;simp[not_lt.2 (le_of_lt q)]
lemma Jc {C:Q7 A} {r:ℕ} (w z:VJ (Fin r)) (t:Fin r->C.ι):V (w*z) t=V w (t∘z.symm)*V z t:=by
 let Φ:Fin r×Fin r->Fin r×Fin r:=fun p=>if z p.1 < z p.2 then (z p.1,z p.2) else (z p.2,z p.1)
 have hΦ_bij:V w (t∘z.symm)=∏ p∈Z9 r,if w (Φ p).2 < w (Φ p).1 then Q8 (C.deg (t (z.symm (Φ p).1))*C.deg (t (z.symm (Φ p).2))) else 1:=by
  simp only[V,Function.comp_apply];symm;refine qz (fun p _=>Φ p) ?_ ?_ ?_ (fun _ _=>rfl)
  ·intro p hp;have j:z p.1≠z p.2:=fun h=>ne_of_lt (X3.1 hp).2 (z.injective h);dsimp only[Φ];split_ifs with h
   ·simp[Z9,h]
   ·simp[Z9,lt_of_le_of_ne (not_lt.1 h) j.symm]
  ·intro p₁ e p₂ d hΦeq;have h1:p₁.1 < p₁.2:=(X3.1 e).2;have h2:p₂.1 < p₂.2:=(X3.1 d).2;simp only[Φ] at hΦeq;split_ifs at hΦeq with c1 c2 c2
   ·exact Xr (z.injective (VV Prod.fst hΦeq)) (z.injective (VV Prod.snd hΦeq))
   ·exfalso;have ha:p₁.1=p₂.2:=z.injective (VV Prod.fst hΦeq);have hb:p₁.2=p₂.1:=z.injective (VV Prod.snd hΦeq);omega
   ·exfalso;have ha:p₁.2=p₂.1:=z.injective (VV Prod.fst hΦeq);have hb:p₁.1=p₂.2:=z.injective (VV Prod.snd hΦeq);omega
   ·exact Xr (z.injective (VV Prod.snd hΦeq)) (z.injective (VV Prod.fst hΦeq))
  ·intro q hq;have v:q.1 < q.2:=(X3.1 hq).2
   by_cases h:z.symm q.1 < z.symm q.2
   ·refine ⟨(z.symm q.1,z.symm q.2),?_,?_⟩
    ·simp[Z9,h]
    ·simp[Φ,v]
   ·have j:z.symm q.1≠z.symm q.2:=fun g=>ne_of_lt v (z.symm.injective g);have f:z.symm q.2 < z.symm q.1:=lt_of_le_of_ne (not_lt.1 h) j.symm;refine ⟨(z.symm q.2,z.symm q.1),?_,?_⟩
    ·simp[Z9,f]
    ·simp[Φ,not_lt.2 (le_of_lt v)]
 rw[hΦ_bij,V,V,<-Xq]
 refine Xj rfl fun p hp=>?_
 have j:z p.1≠z p.2:=fun h=>ne_of_lt (X3.1 hp).2 (z.injective h);simp only[Equiv.Perm.mul_apply,Φ]
 by_cases c:z p.1 < z p.2
 ·have y:¬ (z p.2 < z p.1):=not_lt.2 (le_of_lt c);simp only[c,y,↓reduceIte,XL,XW];rfl
 ·have hσ':z p.2 < z p.1:=lt_of_le_of_ne (not_lt.1 c) j.symm;simp only[c,hσ',↓reduceIte,XW];rw[XQ (C.deg (t p.2))];have a:w (z p.1)≠w (z p.2):=fun h=>j (w.injective h)
  by_cases b:w (z p.2) < w (z p.1)
  ·have y:¬ (w (z p.1) < w (z p.2)):=not_lt.2 (le_of_lt b);simp only[b,y,↓reduceIte,XR]
  ·have hτ':w (z p.1) < w (z p.2):=lt_of_le_of_ne (not_lt.1 b) a;simp only[b,hτ',↓reduceIte,Zf]
lemma KM {C:Q7 A} {r:ℕ} (q:VJ (Fin r)) (t:Fin r->C.ι) (k:Fin r) (a:C.ι) (l:C.deg a=C.deg (t k)+1):V q (update t k a)*Q8 (∑ u∈univ.filter (· < k),C.deg (t u))=V q t*Q8 (∑ u∈univ.filter (fun u=>q u < q k),C.deg (t u)):=by
 have e:V q (update t k a)*V q t=(∏ u∈univ.filter (fun u=>u < k/\q k < q u),Q8 (C.deg (t u)))*(∏ v∈univ.filter (fun v=>k < v/\q v < q k),Q8 (C.deg (t v))):=by
  simp only[V,<-Xq]
  have m:∀ p∈Z9 r,(if q p.2 < q p.1 then Q8 (C.deg (update t k a p.1)*C.deg (update t k a p.2)) else 1)*(if q p.2 < q p.1 then Q8 (C.deg (t p.1)*C.deg (t p.2)) else 1)=(if p.2=k/\q k < q p.1 then Q8 (C.deg (t p.1)) else 1)*(if p.1=k/\q p.2 < q k then Q8 (C.deg (t p.2)) else 1):=by
   intro p hp;have j:p.1 < p.2:=(X3.1 hp).2
   by_cases h1:p.1=k
   ·have h2:p.2≠k:=ne_of_gt (h1 ▸ j);simp only[h1,h2,false_and,true_and,↓reduceIte,XR,Xm,X0 h2,l,zx]
    by_cases y:q p.2 < q k
    ·simp only[y,↓reduceIte,Zs];rw[XQ (Q8 (C.deg (t k)*C.deg (t p.2))),XO,Zf,XL]
    ·simp only[y,↓reduceIte,XL]
   ·by_cases h2:p.2=k
    ·simp only[h1,h2,false_and,true_and,↓reduceIte,XL,Xm,X0 h1,l,jk]
     by_cases y:q k < q p.1
     ·simp only[y,↓reduceIte,Zs];rw[XQ (Q8 (C.deg (t p.1)*C.deg (t k))),XO,Zf,XL]
     ·simp only[y,↓reduceIte,XL]
    ·simp only[h1,h2,false_and,↓reduceIte,XL,X0 h1,X0 h2]
     by_cases y:q p.2 < q p.1
     ·simp only[y,↓reduceIte,Zf]
     ·simp only[y,↓reduceIte,XL]
  rw[Xj rfl m,Xq];congr 1
  ·rw[<-qW]
   refine qz (fun p _=>p.1)
    (fun p hp=>by
     simp only[Z9,X3,VQ,true_and] at hp ⊢
     exact ⟨hp.2.1 ▸ hp.1.2,hp.2.2⟩)
    (fun p₁ w p₂ z o=>by
     simp only[X3] at w z
     exact Xr o (w.2.1.trans z.2.1.symm))
    (fun u hu=>by
     simp only[X3,VQ,true_and] at hu
     exact ⟨(u,k),by simp[Z9,hu.1,hu.2],rfl⟩)
    (fun _ _=>rfl)
  ·rw[<-qW]
   refine qz (fun p _=>p.2)
    (fun p hp=>by
     simp only[Z9,X3,VQ,true_and] at hp ⊢
     exact ⟨hp.2.1 ▸ hp.1.2,hp.2.2⟩)
    (fun p₁ w p₂ z o=>by
     simp only[X3] at w z
     exact Xr (w.2.1.trans z.2.1.symm) o)
    (fun v hv=>by
     simp only[X3,VQ,true_and] at hv
     exact ⟨(k,v),by simp[Z9,hv.1,hv.2],rfl⟩)
    (fun _ _=>rfl)
 have b:(∏ u∈univ.filter (fun u=>u < k/\q k < q u),Q8 (C.deg (t u)))*(∏ v∈univ.filter (fun v=>k < v/\q v < q k),Q8 (C.deg (t v)))*(∏ u∈univ.filter (· < k),Q8 (C.deg (t u)))=∏ u∈univ.filter (fun u=>q u < q k),Q8 (C.deg (t u)):=by
  have d:univ.filter (· < k)=univ.filter (fun u=>u < k/\q u < q k) ∪ univ.filter (fun u=>u < k/\q k < q u):=by
   ext u;simp only[X3,qq,VQ,true_and];constructor
   ·intro j;have n:q u≠q k:=fun h=>ne_of_lt j (q.injective h);rcases lt_or_gt_of_ne n with h1|h2
    ·exact Or.inl ⟨j,h1⟩
    ·exact Or.inr ⟨j,h2⟩
   ·rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
  have g:Disjoint (univ.filter (fun u=>u < k/\q u < q k)) (univ.filter (fun u=>u < k/\q k < q u)):=Finset.disjoint_filter.2 fun u _ h1 h2=>not_lt.2 (le_of_lt h1.2) h2.2
  have c:univ.filter (fun u=>q u < q k)=univ.filter (fun u=>u < k/\q u < q k) ∪ univ.filter (fun v=>k < v/\q v < q k):=by
   ext u;simp only[X3,qq,VQ,true_and];constructor
   ·intro j;have n:u≠k:=fun h=>qM (q k) (h ▸ j);rcases lt_or_gt_of_ne n with h1|h2
    ·exact Or.inl ⟨h1,j⟩
    ·exact Or.inr ⟨h2,j⟩
   ·rintro (⟨_,h⟩|⟨_,h⟩) <;> exact h
  have f:Disjoint (univ.filter (fun u=>u < k/\q u < q k)) (univ.filter (fun v=>k < v/\q v < q k)):=Finset.disjoint_filter.2 fun u _ h1 h2=>not_lt.2 (le_of_lt h1.1) h2.1;rw[d,c,ju g,ju f];set P1:=∏ u∈univ.filter (fun u=>u < k/\q k < q u),Q8 (C.deg (t u));set P2:=∏ v∈univ.filter (fun v=>k < v/\q v < q k),Q8 (C.deg (t v));set P3:=∏ u∈univ.filter (fun u=>u < k/\q u < q k),Q8 (C.deg (t u));have s:P1*P1=1:=(by simp only[P1,<-Xq,Zf,zO])
  calc P1*P2*(P3*P1)=(P1*P1)*(P3*P2):=by ring
    _=P3*P2:=by rw[s,XR]
 have x:V q t*V q t=1:=by
  simp only[V,<-Xq]
  refine qc fun p _=>by split_ifs <;> [exact Zf _;exact XL 1]
 rw[U4,U4]
 calc V q (update t k a)*∏ u∈univ.filter (· < k),Q8 (C.deg (t u))
     = V q t*(V q (update t k a)*V q t *
         ∏ u∈univ.filter (· < k),Q8 (C.deg (t u))):=by
       calc _=(V q t*V q t) *
             (V q (update t k a)*∏ u∈univ.filter (· < k),Q8 (C.deg (t u))):=by
               rw[x,XR]
         _=_:=by ring
   _=V q t*∏ u∈univ.filter (fun u=>q u < q k),Q8 (C.deg (t u)):=by
       rw[e,b]
lemma Wp {r:ℕ} {α M:Type*} [Fintype α][AddCommMonoid M] (t:Fin r->α) (k:Fin r) (F:(Fin r->α)->M) [∀ b:Fin r->α,Decidable (∀ u,u≠k->b u=t u)]:(∑ b:Fin r->α,if ∀ u,u≠k->b u=t u then F b else 0)=∑ x:α,F (update t k x):=by
 have q:(univ.image (update t k))⊆Finset.univ:=jl _;rw[<-j8 q]
 ·rw[Finset.sum_image]
  ·refine VR rfl fun x _=>?_
   rw[Xc (fun u hu=>X0 hu x t)]
  ·intro v _ j _ w
   have:=X4 w k
   simpa [Xm] using this
 ·intro b _ hb;rw[X1];intro z;apply hb;refine qA.2 ⟨b k,VQ _,?_⟩;funext u
  by_cases hu:u=k
  ·subst hu;simp[Xm]
  ·rw[X0 hu,z u hu]
def Q7.O (r:ℕ) (C:Q7 A):Q7 A where
 ι:=Fin r->C.ι
 deg t:=∑ k:Fin r,C.deg (t k)
 mat s t:=∑ k:Fin r,if ∀ u:Fin r,u≠k->s u=t u then Q8 (∑ u∈univ.filter (· < k),C.deg (t u))•C.mat (s k) (t k)
   else 0
 shape s t h:=by
  refine VT fun k _=>?_
  split_ifs with a
  ·have Hg:C.deg (t k)+1≠C.deg (s k):=by
    intro Hl;apply h;rw[<-XY _ _ (VQ k),<-XY _ (fun u=>C.deg (s u)) (VQ k)]
    have m:∑ u∈univ.erase k,C.deg (t u)=∑ u∈univ.erase k,C.deg (s u):=VR rfl fun u hu=>by rw[a u (qB.1 hu).1]
    omega
   rw[C.shape (s k) (t k) Hg,X8]
  ·rfl
 d_sq s t:=by
  simp_rw[Xk,Xd]
  rw[X9]
  have H4:(∑ x:Fin r,∑ y:Fin r->C.ι,∑ z:Fin r,(if ∀ u,u≠x->s u=y u then Q8 (∑ u∈univ.filter (· < x),C.deg (y u))•C.mat (s x) (y x) else 0)*(if ∀ u,u≠z->y u=t u then Q8 (∑ u∈univ.filter (· < z),C.deg (t u))•C.mat (y z) (t z) else 0))=∑ q:Fin r,∑ w:Fin r,∑ b:Fin r->C.ι,(if ∀ u,u≠q->s u=b u then Q8 (∑ u∈univ.filter (· < q),C.deg (b u))•C.mat (s q) (b q) else 0)*(if ∀ u,u≠w->b u=t u then Q8 (∑ u∈univ.filter (· < w),C.deg (t u))•C.mat (b w) (t w) else 0):=VR rfl fun q _=>X9
  rw[H4]
  let v:Fin r->Fin r->A:=fun q w=>∑ b:Fin r->C.ι,(if ∀ u,u≠q->s u=b u then Q8 (∑ u∈univ.filter (· < q),C.deg (b u))•C.mat (s q) (b q) else 0)*(if ∀ u,u≠w->b u=t u then Q8 (∑ u∈univ.filter (· < w),C.deg (t u))•C.mat (b w) (t w) else 0)
  change ∑ q:Fin r,∑ w:Fin r,v q w=0
  have H5:∀ q w:Fin r,v q w+v w q=0:=by
   intro q w
   by_cases f:q=w
   ·subst f
    have H6:v q q=0:=by
     simp only[v]
     have H8:(∑ b:Fin r->C.ι,(if ∀ u,u≠q->s u=b u then Q8 (∑ u∈univ.filter (· < q),C.deg (b u))•C.mat (s q) (b q) else 0)*(if ∀ u,u≠q->b u=t u then Q8 (∑ u∈univ.filter (· < q),C.deg (t u))•C.mat (b q) (t q) else 0))=∑ b:Fin r->C.ι,if ∀ u,u≠q->b u=t u then (if ∀ u,u≠q->s u=b u then (Q8 (∑ u∈univ.filter (· < q),C.deg (b u))•C.mat (s q) (b q))*(Q8 (∑ u∈univ.filter (· < q),C.deg (t u))•C.mat (b q) (t q)) else 0) else 0:=VR rfl fun b _=>by split_ifs <;> simp
     rw[H8,Wp t q]
     by_cases a:∀ u,u≠q->s u=t u
     ·have l:∀ x:C.ι,(if ∀ u,u≠q->s u=update t q x u then (Q8 (∑ u∈univ.filter (· < q),C.deg (update t q x u))•C.mat (s q) (update t q x q))*(Q8 (∑ u∈univ.filter (· < q),C.deg (t u))•C.mat (update t q x q) (t q)) else 0)=C.mat (s q) x*C.mat x (t q):=by
       intro x
       rw[Xc (fun u hu=>by rw[X0 hu];exact a u hu),
        Xm]
       have o:∑ u∈univ.filter (· < q),C.deg (update t q x u)=∑ u∈univ.filter (· < q),C.deg (t u):=VR rfl fun u hu=>by
         rw[X0 (ne_of_lt (X3.1 hu).2)]
       rw[o,VX,VX]
       have Ha:(algebraMap VP A (Q8 (∑ u∈univ.filter (· < q),C.deg (t u)))*C.mat (s q) x)*(algebraMap VP A (Q8 (∑ u∈univ.filter (· < q),C.deg (t u)))*C.mat x (t q))=algebraMap VP A (Q8 (∑ u∈univ.filter (· < q),C.deg (t u))*Q8 (∑ u∈univ.filter (· < q),C.deg (t u)))*(C.mat (s q) x*C.mat x (t q)):=(by rw[XI];ring)
       rw[Ha,Zf,qE,XR]
      simp_rw[l,C.d_sq]
     ·refine VT fun x _=>?_
      rw[X1];intro h1;apply a;intro u hu
      have:=h1 u hu;rwa [X0 hu] at this
    rw[H6,Xo]
   ·
    have d:∀(i j:Fin r) (p:i≠j),v i j=if ∀ u,u≠i->u≠j->s u=t u then (Q8 (∑ u∈univ.filter (· < i),C.deg (update t j (s j) u))*Q8 (∑ u∈univ.filter (· < j),C.deg (t u)))•(C.mat (s i) (t i)*C.mat (s j) (t j)) else 0:=by
     intro i j p;simp only[v];let b0:Fin r->C.ι:=update t j (s j);rw[VS b0]
     ·by_cases a:∀ u,u≠i->u≠j->s u=t u
      ·rw[Xc a]
       have H7:∀ u,u≠i->s u=b0 u:=fun u H2=>by
        dsimp only[b0]
        by_cases c:u=j
        ·subst c;simp
        ·rw[X0 c];exact a u H2 c
       have Hj:∀ u,u≠j->b0 u=t u:=fun u c=>X0 c _ _;rw[Xc H7,Xc Hj];have Hi:b0 i=t i:=X0 p _ _;have Hh:b0 j=s j:=Xm _ _ _;rw[Hi,Hh,VX,VX,VX,XI];ring
      ·rw[X1 a]
       have H9:¬ (∀ u,u≠i->s u=b0 u):=fun H7=>a fun u H2 c=>by
        have:=H7 u H2;dsimp only[b0] at this;rwa [X0 c] at this
       rw[X1 H9,X2]
     ·intro b _ Hd
      by_cases h1:∀ u,u≠i->s u=b u
      ·by_cases h2:∀ u,u≠j->b u=t u
       ·exfalso;apply Hd;funext u;dsimp only[b0]
        by_cases c:u=j
        ·subst c;rw[Xm];exact (h1 u p.symm).symm
        ·rw[X0 c];exact h2 u c
       ·rw[X1 h2,Xe]
      ·rw[X1 h1,X2]
     ·intro Hf;exact (Hf (VQ _)).elim
    rw[d q w f,d w q (q4 f)]
    by_cases a:∀ u,u≠q->u≠w->s u=t u
    ·have hall':∀ u,u≠w->u≠q->s u=t u:=fun u h1 h2=>a u h2 h1;rw[Xc a,Xc hall',XQ (C.mat (s w) (t w)),<-qY]
     by_cases Hc:C.deg (t w)+1=C.deg (s w)
     ·by_cases Hb:C.deg (t q)+1=C.deg (s q)
      ·
       have e:∀(i j:Fin r),i≠j->C.deg (t j)+1=C.deg (s j)->∑ u∈univ.filter (· < i),C.deg (update t j (s j) u)=(∑ u∈univ.filter (· < i),C.deg (t u))+if j < i then 1 else 0:=by
        intro i j p Hm
        by_cases H0:j < i
        ·rw[Xc H0]
         have n:j∈univ.filter (· < i):=X3.2 ⟨VQ _,H0⟩
         rw[<-XY _ _ n,<-XY _ (fun u=>C.deg (t u)) n,Xm]
         have m:∑ u∈(univ.filter (· < i)).erase j,C.deg (update t j (s j) u)=∑ u∈(univ.filter (· < i)).erase j,C.deg (t u):=VR rfl fun u hu=>by rw[X0 (qB.1 hu).1]
         rw[m];omega
        ·rw[X1 H0,Xo]
         refine VR rfl fun u hu=>?_
         have c:u≠j:=fun h=>H0 (h ▸ (X3.1 hu).2);rw[X0 c]
       rw[e q w f Hc,e w q (q4 f) Hb];rcases lt_or_gt_of_ne f with hlt|hgt
       ·rw[X1 (not_lt.2 (le_of_lt hlt)),Xc hlt,Xo,Zs,Y7]
        have g:Q8 (∑ u∈univ.filter (· < q),C.deg (t u))*Q8 (∑ u∈univ.filter (· < w),C.deg (t u))+Q8 (∑ u∈univ.filter (· < w),C.deg (t u))*(-1)*Q8 (∑ u∈univ.filter (· < q),C.deg (t u))=0:=by ring
        rw[g,j4]
       ·rw[Xc hgt,X1 (not_lt.2 (le_of_lt hgt)),Xo,Zs,Y7]
        have g:Q8 (∑ u∈univ.filter (· < q),C.deg (t u))*(-1)*Q8 (∑ u∈univ.filter (· < w),C.deg (t u))+Q8 (∑ u∈univ.filter (· < w),C.deg (t u))*Q8 (∑ u∈univ.filter (· < q),C.deg (t u))=0:=by ring
        rw[g,j4]
      ·rw[C.shape (s q) (t q) Hb,X2,X8]
     ·rw[C.shape (s w) (t w) Hc,Xe,X8]
    ·have hall':¬ ∀ u,u≠w->u≠q->s u=t u:=fun h=>a fun u h1 h2=>h u h2 h1;rw[X1 a,X1 hall',Xo]
  have Hk:(2:VP)•(∑ q:Fin r,∑ w:Fin r,v q w)=0:=by
   rw[two_smul]
   calc (∑ q,∑ w,v q w)+(∑ q,∑ w,v q w)
       = (∑ q,∑ w,v q w)+(∑ q,∑ w,v w q):=by congr 1;exact X9
     _=∑ q,∑ w,(v q w+v w q):=by simp_rw[<-Xf]
     _=0:=by simp[H5]
  have He:(2:VP)≠0:=by norm_num
  have H1:=VV (fun z:A=>((2:VP)⁻¹)•z) Hk;rw[Xl,qy He,Xu,X8] at H1;exact H1
def QU {C:Q7 A} {r:ℕ} (q:VJ (Fin r)):((Fin r->C.ι)->A)→ₗ[A] ((Fin r->C.ι)->A) where
 toFun F s:=V q (s∘q)•F (s∘q)
 map_add' F G:=by funext s;simp[ql]
 map_smul' c F:=by funext s;simp[VX,mul_left_comm]
lemma V0 {C:Q7 A} {r:ℕ} (q z:VJ (Fin r)) (F:(Fin r->C.ι)->A):QU (q*z) F=QU q (QU z F):=by
 funext s;simp only[QU,LinearMap.coe_mk,AddHom.coe_mk,Xl];have j:(s∘↑(q*z))∘z.symm=s∘q:=(by funext k;simp[Function.comp_apply]);have w:=Jc (C:=C) q z (s∘↑(q*z));rw[j] at w;change V (q*z) (s∘↑(q*z))•F (s∘↑(q*z))=(V q (s∘q)*V z (s∘↑(q*z)))•F (s∘↑(q*z));rw[w]
lemma Ub {C:Q7 A} {r:ℕ} (q:VJ (Fin r)) (F:(Fin r->C.ι)->A):QU q ((C.O r).Yz F)=(C.O r).Yz (QU q F):=by
 funext s;change V q (s∘q)•∑ t:Fin r->C.ι,(C.O r).mat (s∘q) t*F t=∑ t:Fin r->C.ι,(C.O r).mat s t*(V q (t∘q)•F (t∘q));simp only[Q7.O,Function.comp_apply,Xk,Xa]
 rw[X9];conv_rhs=>rw[X9,<-q7 q]
 refine VR rfl fun k _=>?_
 have hL:(∑ t:Fin r->C.ι,V q (s∘q)•((if ∀ u,u≠k->s (q u)=t u then Q8 (∑ u∈univ.filter (· < k),C.deg (t u))•C.mat (s (q k)) (t k) else 0)*F t))=∑ x:C.ι,(V q (s∘q)*Q8 (∑ u∈univ.filter (· < k),C.deg (s (q u))))•(C.mat (s (q k)) x*F (update (s∘q) k x)):=by
  have h1:(∑ t:Fin r->C.ι,V q (s∘q)•((if ∀ u,u≠k->s (q u)=t u then Q8 (∑ u∈univ.filter (· < k),C.deg (t u))•C.mat (s (q k)) (t k) else 0)*F t))=∑ t:Fin r->C.ι,if ∀ u,u≠k->t u=(s∘q) u then V q (s∘q)•((Q8 (∑ u∈univ.filter (· < k),C.deg (t u))•C.mat (s (q k)) (t k))*F t) else 0:=by
   refine VR rfl fun t _=>?_
   have z:(∀ u,u≠k->s (q u)=t u)<->(∀ u,u≠k->t u=(s∘q) u):=⟨fun h u hu=>(h u hu).symm,fun h u hu=>(h u hu).symm⟩
   by_cases h:∀ u,u≠k->t u=(s∘q) u
   ·rw[Xc (z.2 h),Xc h]
   ·rw[X1 (fun h'=>h (z.1 h')),X1 h,X2,X8]
  rw[h1,Wp (s∘q) k]
  refine VR rfl fun x _=>?_
  have v:∑ u∈univ.filter (· < k),C.deg (update (s∘q) k x u)=∑ u∈univ.filter (· < k),C.deg (s (q u)):=VR rfl fun u hu=>by
    rw[X0 (ne_of_lt (X3.1 hu).2)];rfl
  rw[Xm,v,VX,VX,VX,XI];ring
 have hR:(∑ t:Fin r->C.ι,(if ∀ u,u≠q k->s u=t u then Q8 (∑ u∈univ.filter (· < q k),C.deg (t u))•C.mat (s (q k)) (t (q k)) else 0)*(V q (t∘q)•F (t∘q)))=∑ x:C.ι,(Q8 (∑ u∈univ.filter (fun u=>q u < q k),C.deg (s (q u)))*V q (update (s∘q) k x))•(C.mat (s (q k)) x*F (update (s∘q) k x)):=by
  have h1:(∑ t:Fin r->C.ι,(if ∀ u,u≠q k->s u=t u then Q8 (∑ u∈univ.filter (· < q k),C.deg (t u))•C.mat (s (q k)) (t (q k)) else 0)*(V q (t∘q)•F (t∘q)))=∑ t:Fin r->C.ι,if ∀ u,u≠q k->t u=s u then (Q8 (∑ u∈univ.filter (· < q k),C.deg (t u))•C.mat (s (q k)) (t (q k)))*(V q (t∘q)•F (t∘q)) else 0:=by
   refine VR rfl fun t _=>?_
   have z:(∀ u,u≠q k->s u=t u)<->(∀ u,u≠q k->t u=s u):=⟨fun h u hu=>(h u hu).symm,fun h u hu=>(h u hu).symm⟩
   by_cases h:∀ u,u≠q k->t u=s u
   ·rw[Xc (z.2 h),Xc h]
   ·rw[X1 (fun h'=>h (z.1 h')),X1 h,X2]
  rw[h1,Wp s (q k)]
  refine VR rfl fun x _=>?_
  have c:update s (q k) x∘q=update (s∘q) k x:=by
   funext u
   by_cases hu:u=k
   ·subst hu;simp
   ·rw[Function.comp_apply,X0 (fun h=>hu (q.injective h)),X0 hu];rfl
  have v:∑ u∈univ.filter (· < q k),C.deg (update s (q k) x u)=∑ u∈univ.filter (fun u=>q u < q k),C.deg (s (q u)):=by
   have h1':∑ u∈univ.filter (· < q k),C.deg (update s (q k) x u)=∑ u∈univ.filter (· < q k),C.deg (s u):=VR rfl fun u hu=>by
     rw[X0 (ne_of_lt (X3.1 hu).2)]
   rw[h1'];symm
   refine Finset.sum_bij (fun u _=>q u)
    (fun u hu=>X3.2 ⟨VQ _,(X3.1 hu).2⟩)
    (fun g _ f _ e=>q.injective e)
    (fun w hw=>⟨q.symm w,X3.2 ⟨VQ _,by simpa using (X3.1 hw).2⟩,by simp⟩)
    (fun _ _=>rfl)
  rw[Xm,c,v,VX,VX,VX,XI];ring
 rw[hL,hR]
 refine VR rfl fun x _=>?_
 by_cases hd:C.deg x+1=C.deg (s (q k))
 ·have y:=KM q (update (s∘q) k x) k (s (q k))
   (by simp[Xm,hd])
  have j:update (update (s∘q) k x) k (s (q k))=s∘q:=by
   funext u;by_cases hu:u=k
   ·subst hu;simp
   ·simp[X0 hu]
  have b:∑ u∈univ.filter (· < k),C.deg (update (s∘q) k x u)=∑ u∈univ.filter (· < k),C.deg (s (q u)):=VR rfl fun u hu=>by
    rw[X0 (ne_of_lt (X3.1 hu).2)];rfl
  have a:∑ u∈univ.filter (fun u=>q u < q k),C.deg (update (s∘q) k x u)=∑ u∈univ.filter (fun u=>q u < q k),C.deg (s (q u)):=VR rfl fun u hu=>by
    have d:u≠k:=fun h=>qM (q k) (h ▸ (X3.1 hu).2);rw[X0 d];rfl
  rw[j,b,a] at y;rw[y,XQ]
 ·rw[C.shape (s (q k)) x hd,X2,X8,X8]
def Zn (C:Q7 A) (r:ℕ):((Fin r->C.ι)->A)→ₗ[A] ((Fin r->C.ι)->A) where
 toFun F:=(((factorial r:VP)⁻¹):VP)•∑ q:VJ (Fin r),QU (C:=C) q F
 map_add' F G:=by simp[Xf,ql]
 map_smul' c F:=by simp only[Xg,<-Xa,qN];funext s;simp[VX,mul_left_comm]
lemma YW (C:Q7 A) (r:ℕ) (F:(Fin r->C.ι)->A):Zn C r ((C.O r).Yz F)=(C.O r).Yz (Zn C r F):=by
 change (((factorial r:VP)⁻¹):VP)•∑ q:VJ (Fin r),QU q ((C.O r).Yz F)=(C.O r).Yz ((((factorial r:VP)⁻¹):VP)•∑ q:VJ (Fin r),QU q F)
 have z:∀(c:VP) (v:(Fin r->C.ι)->A),(C.O r).Yz (c•v)=c•(C.O r).Yz v:=fun c v=>by
  funext s;change ∑ t,(C.O r).mat s t*(c•v t)=c•∑ t,(C.O r).mat s t*v t;rw[Xa]
  refine VR rfl fun t _=>by simp only[VX];ring
 rw[z];congr 1
 exact (VR rfl fun q _=>Ub q F).trans
  (XC (C.O r).Yz (fun q:VJ (Fin r)=>QU (C:=C) q F) univ).symm
lemma JC (C:Q7 A) (r:ℕ) (z:VJ (Fin r)) (F:(Fin r->C.ι)->A):QU z (Zn C r F)=Zn C r F:=by
 change QU z ((((factorial r:VP)⁻¹):VP)•∑ w:VJ (Fin r),QU w F)=(((factorial r:VP)⁻¹):VP)•∑ w:VJ (Fin r),QU w F
 have q:∀(c:VP) (v:(Fin r->C.ι)->A),QU z (c•v)=c•QU z v:=fun c v=>by
  funext s;simp[QU,Xl]
 rw[q,XC];congr 1
 simp_rw[<-V0]
 exact q7 (Equiv.mulLeft z) (fun w=>QU w F)
lemma Wt (C:Q7 A) (r:ℕ) (F:(Fin r->C.ι)->A) (hF:∀ q:VJ (Fin r),QU q F=F):Zn C r F=F:=by
 change (((factorial r:VP)⁻¹):VP)•∑ q:VJ (Fin r),QU q F=F;simp only[hF,qd,XP,js,Xn];have z:(factorial r)•F=((factorial r:VP):VP)•F:=(by funext s;simp[VX]);rw[z,Xl,qy (Nat.cast_ne_zero.2 (qf r)),Xu]
def Q1 (r:ℕ) {C D:Q7 A} (f:Q0 C D):Q0 (C.O r) (D.O r) where
 Q3 s t:=∏ k:Fin r,f.Q3 (s k) (t k)
 QW s t h:=by
  by_contra d
  apply h;simp only[Q7.O]
  refine VR rfl fun k _=>?_
  by_contra hdk
  apply d;exact XF (VQ k) (f.QW (s k) (t k) hdk)
 comm s0 t0:=by
  let s:Fin r->D.ι:=s0;let t:Fin r->C.ι:=t0;change (∑ b:Fin r->C.ι,(∏ u:Fin r,f.Q3 (s u) (b u))*(C.O r).mat b t)=∑ b:Fin r->D.ι,(D.O r).mat s b*(∏ u:Fin r,f.Q3 (b u) (t u));simp only[Q7.O,Xd,Xk]
  rw[X9];conv_rhs=>rw[X9]
  refine VR rfl fun k _=>?_
  have hL:(∑ b:Fin r->C.ι,(∏ u:Fin r,f.Q3 (s u) (b u))*if ∀ u,u≠k->b u=t u then Q8 (∑ u∈univ.filter (· < k),C.deg (t u))•C.mat (b k) (t k) else 0)=Q8 (∑ u∈univ.filter (· < k),C.deg (t u))•((∏ u∈univ.erase k,f.Q3 (s u) (t u))*∑ x:C.ι,f.Q3 (s k) x*C.mat x (t k)):=by
   have h1:(∑ b:Fin r->C.ι,(∏ u:Fin r,f.Q3 (s u) (b u))*if ∀ u,u≠k->b u=t u then Q8 (∑ u∈univ.filter (· < k),C.deg (t u))•C.mat (b k) (t k) else 0)=∑ b:Fin r->C.ι,if ∀ u,u≠k->b u=t u then (∏ u:Fin r,f.Q3 (s u) (b u))*(Q8 (∑ u∈univ.filter (· < k),C.deg (t u))•C.mat (b k) (t k)) else 0:=VR rfl fun b _=>by split_ifs <;> simp
   rw[h1,Wp t k,Xd,Xa]
   refine VR rfl fun x _=>?_
   rw[<-qg _ _ (VQ k),Xm]
   have q:∏ u∈univ.erase k,f.Q3 (s u) (update t k x u)=∏ u∈univ.erase k,f.Q3 (s u) (t u):=Xj rfl fun u hu=>by rw[X0 (qB.1 hu).1]
   rw[q,VX,VX];ring
  have hR:(∑ b:Fin r->D.ι,(if ∀ u,u≠k->s u=b u then Q8 (∑ u∈univ.filter (· < k),D.deg (b u))•D.mat (s k) (b k) else 0)*(∏ u:Fin r,f.Q3 (b u) (t u)))=Q8 (∑ u∈univ.filter (· < k),D.deg (s u))•((∏ u∈univ.erase k,f.Q3 (s u) (t u))*∑ y:D.ι,D.mat (s k) y*f.Q3 y (t k)):=by
   have h1:(∑ b:Fin r->D.ι,(if ∀ u,u≠k->s u=b u then Q8 (∑ u∈univ.filter (· < k),D.deg (b u))•D.mat (s k) (b k) else 0)*(∏ u:Fin r,f.Q3 (b u) (t u)))=∑ b:Fin r->D.ι,if ∀ u,u≠k->b u=s u then (Q8 (∑ u∈univ.filter (· < k),D.deg (b u))•D.mat (s k) (b k))*(∏ u:Fin r,f.Q3 (b u) (t u)) else 0:=by
    refine VR rfl fun b _=>?_
    have a:(∀ u,u≠k->s u=b u)<->(∀ u,u≠k->b u=s u):=⟨fun h u hu=>(h u hu).symm,fun h u hu=>(h u hu).symm⟩
    by_cases h:∀ u,u≠k->b u=s u
    ·rw[Xc (a.2 h),Xc h]
    ·rw[X1 (fun h'=>h (a.1 h')),X1 h,X2]
   rw[h1,Wp s k,Xd,Xa]
   refine VR rfl fun y _=>?_
   rw[<-qg _ _ (VQ k),Xm]
   have q:∏ u∈univ.erase k,f.Q3 (update s k y u) (t u)=∏ u∈univ.erase k,f.Q3 (s u) (t u):=Xj rfl fun u hu=>by rw[X0 (qB.1 hu).1]
   have e:∑ u∈univ.filter (· < k),D.deg (update s k y u)=∑ u∈univ.filter (· < k),D.deg (s u):=VR rfl fun u hu=>by
     rw[X0 (ne_of_lt (X3.1 hu).2)]
   rw[q,e,VX,VX];ring
  have hL':(∑ b:Fin r->C.ι,(∏ u:Fin r,f.Q3 (s u) (b u))*(if ∀ u,u≠k->b u=t u then Q8 (∑ u∈univ.filter (· < k),C.deg (t u))•C.mat (b k) (t k) else 0))=Q8 (∑ u∈univ.filter (· < k),C.deg (t u))•((∏ u∈univ.erase k,f.Q3 (s u) (t u))*∑ x:C.ι,f.Q3 (s k) x*C.mat x (t k)):=by convert hL
  have hR':(∑ b:Fin r->D.ι,(if ∀ u,u≠k->s u=b u then Q8 (∑ u∈univ.filter (· < k),D.deg (b u))•D.mat (s k) (b k) else 0)*(∏ u:Fin r,f.Q3 (b u) (t u)))=Q8 (∑ u∈univ.filter (· < k),D.deg (s u))•((∏ u∈univ.erase k,f.Q3 (s u) (t u))*∑ y:D.ι,D.mat (s k) y*f.Q3 y (t k)):=by convert hR
  trans (Q8 (∑ u∈univ.filter (· < k),C.deg (t u))•((∏ u∈univ.erase k,f.Q3 (s u) (t u))*∑ x:C.ι,f.Q3 (s k) x*C.mat x (t k)))
  ·convert hL'
  trans (Q8 (∑ u∈univ.filter (· < k),D.deg (s u))•((∏ u∈univ.erase k,f.Q3 (s u) (t u))*∑ y:D.ι,D.mat (s k) y*f.Q3 y (t k)))
  ·rw[f.comm]
   by_cases w:∀ u∈univ.erase k,C.deg (t u)=D.deg (s u)
   ·have z:∑ u∈univ.filter (· < k),C.deg (t u)=∑ u∈univ.filter (· < k),D.deg (s u):=VR rfl fun u hu=>w u (qB.2 ⟨ne_of_lt (X3.1 hu).2,VQ _⟩)
    rw[z]
   ·push Not at w
    obtain ⟨v,c,d⟩:=w;have j:∏ u∈univ.erase k,f.Q3 (s u) (t u)=0:=XF c (f.QW (s v) (t v) d);rw[j,X2,X8,X8]
  ·convert hR'.symm
lemma YJ (r:ℕ) {C D:Q7 A} (f:Q0 C D) (q:VJ (Fin r)) (F:(Fin r->C.ι)->A):(Q1 r f).QK (QU q F)=QU q ((Q1 r f).QK F):=by
 funext s;simp only[Q0.QK,Q1,QU,LinearMap.coe_mk,AddHom.coe_mk,Xa]
 refine jO (arrowCongr q.symm (Equiv.refl C.ι)) _ _ fun t=>?_
 have b:t∘q=(arrowCongr q.symm (Equiv.refl C.ι)) t:=(by funext k;simp[arrowCongr])
 have y:∏ k:Fin r,f.Q3 (s k) (t k)=∏ k:Fin r,f.Q3 (s (q k)) ((arrowCongr q.symm (Equiv.refl C.ι)) t k):=by
  rw[<-Equiv.prod_comp q]
  refine Xj rfl fun k _=>by simp[arrowCongr]
 change (∏ k:Fin r,f.Q3 (s k) (t k))*V q (t∘q)•F (t∘q)=V q (s∘q)•((∏ k:Fin r,f.Q3 (s (q k)) ((arrowCongr q.symm (Equiv.refl C.ι)) t k))*F ((arrowCongr q.symm (Equiv.refl C.ι)) t));rw[b,y];set t':Fin r->C.ι:=(arrowCongr q.symm (Equiv.refl C.ι)) t
 by_cases z:∀ k:Fin r,C.deg (t' k)=D.deg (s (q k))
 ·have v:V q t'=V q (s∘q):=by
   simp only[V]
   refine Xj rfl fun p _=>by simp only[z p.1,z p.2];rfl
  rw[v,VX,VX];ring
 ·push Not at z
  obtain ⟨w,a⟩:=z;have j:∏ k:Fin r,f.Q3 (s (q k)) (t' k)=0:=XF (VQ w) (f.QW (s (q w)) (t' w) a);rw[j,X2,X2,X8]
lemma Wf (r:ℕ) (C:Q7 A):Q1 r (Q0.id C)=Q0.id (C.O r):=by
 cases C;simp only[Q1,Q0.id];congr 1;funext s t
 by_cases h:s=t
 ·subst h;simp
 ·rw[X1 h]
  have w:∃ k:Fin r,s k≠t k:=by
   by_contra hall;push Not at hall;exact h (funext hall)
  obtain ⟨z,q⟩:=w;exact XF (VQ z) (X1 q)
lemma Jo (r:ℕ) {C D E:Q7 A} (g:Q0 D E) (f:Q0 C D):Q1 r (g.comp f)=(Q1 r g).comp (Q1 r f):=by
 cases C;cases D;cases E;simp only[Q1,Q0.comp];congr 1;funext s t;rw[zq]
 refine VR rfl fun b _=>?_
 rw[Xq]
def JO (r:ℕ) {C D:Q7 A} (q z:Q0 C D) (H:Zx q z):Zx (Q1 r q) (Q1 r z) where
 Jg s t:=∑ k:Fin r,Q8 (∑ u∈univ.filter (· < k),D.deg (s u))•((∏ u∈univ.filter (· < k),q.Q3 (s u) (t u))*H.Jg (s k) (t k)*(∏ u∈univ.filter (k < ·),z.Q3 (s u) (t u)))
 QW s t h:=by
  refine VT fun k _=>?_
  by_cases h1:∀ u∈univ.filter (· < k),C.deg (t u)=D.deg (s u)
  ·by_cases h2:∀ u∈univ.filter (k < ·),C.deg (t u)=D.deg (s u)
   ·have Hw:D.deg (s k)+1≠C.deg (t k):=by
     intro Hz;apply h;simp only[Q7.O]
     have Hb:∀(g:Fin r->ℤ),∑ u:Fin r,g u=(∑ u∈univ.filter (· < k),g u)+g k+(∑ u∈univ.filter (k < ·),g u):=by
      intro g;rw[<-XY _ _ (VQ k)]
      have Hd:univ.erase k=univ.filter (· < k) ∪ univ.filter (k < ·):=(by ext u;simp only[qB,qq,X3,VQ,and_true,true_and,ne_iff_lt_or_gt])
      have Hl:Disjoint (univ.filter (· < k)) (univ.filter (k < ·)):=Finset.disjoint_filter.2 fun u _ p Hk=>lt_asymm p Hk
      rw[Hd,Finset.sum_union Hl];ring
     rw[Hb (fun u=>D.deg (s u)),Hb (fun u=>C.deg (t u))]
     have Hy:∑ u∈univ.filter (· < k),C.deg (t u)=∑ u∈univ.filter (· < k),D.deg (s u):=VR rfl h1
     have Hx:∑ u∈univ.filter (k < ·),C.deg (t u)=∑ u∈univ.filter (k < ·),D.deg (s u):=VR rfl h2
     omega
    rw[H.QW (s k) (t k) Hw,Xe,X2,X8]
   ·push Not at h2;obtain ⟨H0,v,d⟩:=h2
    rw[XF v (z.QW _ _ d),Xe,X8]
  ·push Not at h1;obtain ⟨H0,v,d⟩:=h1
   rw[XF v (q.QW _ _ d),X2,X2,X8]
 homotopy s0 t0:=by
  let s:Fin r->D.ι:=s0;let t:Fin r->C.ι:=t0
  change (∏ u:Fin r,q.Q3 (s u) (t u))-(∏ u:Fin r,z.Q3 (s u) (t u))=(∑ c:Fin r->D.ι,(D.O r).mat s c*∑ k:Fin r,Q8 (∑ u∈univ.filter (· < k),D.deg (c u))•((∏ u∈univ.filter (· < k),q.Q3 (c u) (t u))*H.Jg (c k) (t k)*(∏ u∈univ.filter (k < ·),z.Q3 (c u) (t u))))+(∑ c:Fin r->C.ι,(∑ k:Fin r,Q8 (∑ u∈univ.filter (· < k),D.deg (s u))•((∏ u∈univ.filter (· < k),q.Q3 (s u) (c u))*H.Jg (s k) (c k)*(∏ u∈univ.filter (k < ·),z.Q3 (s u) (c u))))*(C.O r).mat c t)
  have H1:(∏ u:Fin r,q.Q3 (s u) (t u))-(∏ u:Fin r,z.Q3 (s u) (t u))=∑ k:Fin r,(∏ u∈univ.filter (· < k),q.Q3 (s u) (t u))*(q.Q3 (s k) (t k)-z.Q3 (s k) (t k))*(∏ u∈univ.filter (k < ·),z.Q3 (s u) (t u)):=by
   have Hr:∀(n:ℕ) (a b:Fin n->A),(∏ u:Fin n,a u)-(∏ u:Fin n,b u)=∑ k:Fin n,(∏ u∈univ.filter (· < k),a u)*(a k-b k)*(∏ u∈univ.filter (k < ·),b u):=by
    intro n
    induction n with
    | zero=>intro a b;simp
    | succ n ih=>
     intro a b;rw[w6,w6,Fin.sum_univ_succ]
     have Hn:univ.filter (· < (0:Fin (n+1)))=∅:=(by ext u;simp)
     have Ho:∏ u∈univ.filter ((0:Fin (n+1)) < ·),b u=∏ u:Fin n,b u.succ:=by
      symm
      refine qz (fun u _=>u.succ)
       (fun u _=>X3.2 ⟨VQ _,zL u⟩)
       (fun _ _ _ _ h=>za _ h)
       (fun u hu=>by
        have Hq:(0:Fin (n+1)) < u:=(X3.1 hu).2
        exact ⟨u.pred (Fin.ne_of_gt Hq),VQ _,jP _ _⟩)
       (fun _ _=>rfl)
     have H7:∀ k:Fin n,∏ u∈univ.filter (· < k.succ),a u=a 0*∏ u∈univ.filter (· < k),a u.succ:=by
      intro k
      have Hm:(0:Fin (n+1))∈univ.filter (· < k.succ):=X3.2 ⟨VQ _,zL k⟩
      rw[<-qg _ _ Hm];congr 1;symm
      refine qz (fun u _=>u.succ)
       (fun u hu=>qB.2 ⟨Fin.succ_ne_zero u,X3.2 ⟨VQ _,zU.2 (X3.1 hu).2⟩⟩)
       (fun _ _ _ _ h=>za _ h)
       (fun u hu=>by
        have d:=(qB.1 hu).1;have p:=(X3.1 (qB.1 hu).2).2;refine ⟨u.pred d,X3.2 ⟨VQ _,?_⟩,jP _ _⟩
        rw[<-zU,jP];exact p)
       (fun _ _=>rfl)
     have H8:∀ k:Fin n,∏ u∈univ.filter (k.succ < ·),b u=∏ u∈univ.filter (k < ·),b u.succ:=by
      intro k;symm
      refine qz (fun u _=>u.succ)
       (fun u hu=>X3.2 ⟨VQ _,zU.2 (X3.1 hu).2⟩)
       (fun _ _ _ _ h=>za _ h)
       (fun u hu=>by
        have p:=(X3.1 hu).2;have d:u≠0:=Fin.ne_of_gt (lt_trans (zL k) p);refine ⟨u.pred d,X3.2 ⟨VQ _,?_⟩,jP _ _⟩
        rw[<-zU,jP];exact p)
       (fun _ _=>rfl)
     simp_rw[Hn,Finset.prod_empty,XR,Ho,H7,H8]
     have ih':=ih (fun u=>a u.succ) (fun u=>b u.succ)
     have H6:(∑ k:Fin n,a 0*(∏ u∈univ.filter (· < k),a u.succ)*(a k.succ-b k.succ)*∏ u∈univ.filter (k < ·),b u.succ)=a 0*∑ k:Fin n,(∏ u∈univ.filter (· < k),a u.succ)*(a k.succ-b k.succ)*∏ u∈univ.filter (k < ·),b u.succ:=by
      rw[Xd];exact VR rfl fun k _=>by ring
     rw[H6,<-ih'];ring
   exact Hr r (fun u=>q.Q3 (s u) (t u)) (fun u=>z.Q3 (s u) (t u))
  let w:Fin r->(Fin r->D.ι)->(Fin r->C.ι)->A:=fun k s' t'=>Q8 (∑ u∈univ.filter (· < k),D.deg (s' u))•((∏ u∈univ.filter (· < k),q.Q3 (s' u) (t' u))*H.Jg (s' k) (t' k)*(∏ u∈univ.filter (k < ·),z.Q3 (s' u) (t' u)))
  have He:(∑ c:Fin r->D.ι,(D.O r).mat s c*(∑ k:Fin r,w k c t))=∑ k:Fin r,∑ j:Fin r,∑ y:D.ι,(Q8 (∑ u∈univ.filter (· < j),D.deg (s u))•D.mat (s j) y)*w k (update s j y) t:=by
   simp only[Q7.O,Xk,Xd];rw[X9]
   trans (∑ k:Fin r,∑ j:Fin r,∑ c:Fin r->D.ι,(if ∀ u,u≠j->s u=c u then Q8 (∑ u∈univ.filter (· < j),D.deg (c u))•D.mat (s j) (c j) else 0)*w k c t)
   ·refine VR rfl fun k _=>?_
    rw[X9]
   refine VR rfl fun k _=>VR rfl fun j _=>?_
   have h1:(∑ c:Fin r->D.ι,(if ∀ u,u≠j->s u=c u then Q8 (∑ u∈univ.filter (· < j),D.deg (c u))•D.mat (s j) (c j) else 0)*w k c t)=∑ c:Fin r->D.ι,if ∀ u,u≠j->c u=s u then (Q8 (∑ u∈univ.filter (· < j),D.deg (c u))•D.mat (s j) (c j))*w k c t else 0:=by
    refine VR rfl fun c _=>?_
    have Hg:(∀ u,u≠j->s u=c u)<->(∀ u,u≠j->c u=s u):=⟨fun h u hu=>(h u hu).symm,fun h u hu=>(h u hu).symm⟩
    by_cases h:∀ u,u≠j->c u=s u
    ·rw[Xc (Hg.2 h),Xc h]
    ·rw[X1 (fun h'=>h (Hg.1 h')),X1 h,X2]
   rw[h1,Wp s j]
   refine VR rfl fun y _=>?_
   have Hp:∑ u∈univ.filter (· < j),D.deg (update s j y u)=∑ u∈univ.filter (· < j),D.deg (s u):=VR rfl fun u hu=>by rw[X0 (ne_of_lt (X3.1 hu).2)]
   rw[Hp,Xm]
  have Hf:(∑ c:Fin r->C.ι,(∑ k:Fin r,w k s c)*(C.O r).mat c t)=∑ k:Fin r,∑ j:Fin r,∑ x:C.ι,w k s (update t j x)*(Q8 (∑ u∈univ.filter (· < j),C.deg (t u))•C.mat x (t j)):=by
   simp only[Q7.O,Xk,Xd];rw[X9]
   trans (∑ j:Fin r,∑ k:Fin r,∑ c:Fin r->C.ι,w k s c*(if ∀ u,u≠j->c u=t u then Q8 (∑ u∈univ.filter (· < j),C.deg (t u))•C.mat (c j) (t j) else 0))
   ·refine VR rfl fun j _=>?_
    convert (X9 (s:=univ) (t:=univ) (f:=fun (c:Fin r->C.ι) (k:Fin r)=>w k s c*(if ∀ u,u≠j->c u=t u then Q8 (∑ u∈univ.filter (· < j),C.deg (t u))•C.mat (c j) (t j) else 0)))
   rw[X9]
   refine VR rfl fun k _=>VR rfl fun j _=>?_
   have h1:(∑ c:Fin r->C.ι,w k s c*(if ∀ u,u≠j->c u=t u then Q8 (∑ u∈univ.filter (· < j),C.deg (t u))•C.mat (c j) (t j) else 0))=∑ c:Fin r->C.ι,if ∀ u,u≠j->c u=t u then w k s c*(Q8 (∑ u∈univ.filter (· < j),C.deg (t u))•C.mat (c j) (t j)) else 0:=VR rfl fun c _=>by split_ifs <;> simp
   rw[h1,Wp t j]
   refine VR rfl fun x _=>by rw[Xm]
  change (∏ u:Fin r,q.Q3 (s u) (t u))-(∏ u:Fin r,z.Q3 (s u) (t u))=(∑ c:Fin r->D.ι,(D.O r).mat s c*(∑ k:Fin r,w k c t))+(∑ c:Fin r->C.ι,(∑ k:Fin r,w k s c)*(C.O r).mat c t);rw[He,Hf,<-Xf,H1]
  refine VR rfl fun k _=>?_
  rw[<-Xf];symm;rw[VS k]
  ·
   have hL:(∑ y:D.ι,(Q8 (∑ u∈univ.filter (· < k),D.deg (s u))•D.mat (s k) y)*w k (update s k y) t)=(∏ u∈univ.filter (· < k),q.Q3 (s u) (t u))*(∑ y:D.ι,D.mat (s k) y*H.Jg y (t k))*(∏ u∈univ.filter (k < ·),z.Q3 (s u) (t u)):=by
    rw[Xd,Xk]
    refine VR rfl fun y _=>?_
    simp only[w,Xm]
    have p:∑ u∈univ.filter (· < k),D.deg (update s k y u)=∑ u∈univ.filter (· < k),D.deg (s u):=VR rfl fun u hu=>by rw[X0 (ne_of_lt (X3.1 hu).2)]
    have m:∏ u∈univ.filter (· < k),q.Q3 (update s k y u) (t u)=∏ u∈univ.filter (· < k),q.Q3 (s u) (t u):=Xj rfl fun u hu=>by rw[X0 (ne_of_lt (X3.1 hu).2)]
    have l:∏ u∈univ.filter (k < ·),z.Q3 (update s k y u) (t u)=∏ u∈univ.filter (k < ·),z.Q3 (s u) (t u):=Xj rfl fun u hu=>by rw[X0 (ne_of_gt (X3.1 hu).2)]
    rw[p,m,l,VX,VX]
    have Hh:algebraMap VP A (Q8 (∑ u∈univ.filter (· < k),D.deg (s u)))*algebraMap VP A (Q8 (∑ u∈univ.filter (· < k),D.deg (s u)))=1:=(by rw[<-XI,Zf,qE])
    linear_combination (D.mat (s k) y*(∏ u∈univ.filter (· < k),q.Q3 (s u) (t u))*H.Jg y (t k)*(∏ u∈univ.filter (k < ·),z.Q3 (s u) (t u)))*Hh
   have hR:(∑ x:C.ι,w k s (update t k x)*(Q8 (∑ u∈univ.filter (· < k),C.deg (t u))•C.mat x (t k)))=(∏ u∈univ.filter (· < k),q.Q3 (s u) (t u))*(∑ x:C.ι,H.Jg (s k) x*C.mat x (t k))*(∏ u∈univ.filter (k < ·),z.Q3 (s u) (t u)):=by
    rw[Xd,Xk]
    refine VR rfl fun x _=>?_
    simp only[w,Xm]
    have m:∏ u∈univ.filter (· < k),q.Q3 (s u) (update t k x u)=∏ u∈univ.filter (· < k),q.Q3 (s u) (t u):=Xj rfl fun u hu=>by rw[X0 (ne_of_lt (X3.1 hu).2)]
    have l:∏ u∈univ.filter (k < ·),z.Q3 (s u) (update t k x u)=∏ u∈univ.filter (k < ·),z.Q3 (s u) (t u):=Xj rfl fun u hu=>by rw[X0 (ne_of_gt (X3.1 hu).2)]
    rw[m,l]
    by_cases o:∀ u∈univ.filter (· < k),C.deg (t u)=D.deg (s u)
    ·have Ha:∑ u∈univ.filter (· < k),C.deg (t u)=∑ u∈univ.filter (· < k),D.deg (s u):=VR rfl o
     rw[Ha,VX,VX]
     have Hh:algebraMap VP A (Q8 (∑ u∈univ.filter (· < k),D.deg (s u)))*algebraMap VP A (Q8 (∑ u∈univ.filter (· < k),D.deg (s u)))=1:=(by rw[<-XI,Zf,qE])
     linear_combination ((∏ u∈univ.filter (· < k),q.Q3 (s u) (t u))*H.Jg (s k) x*C.mat x (t k)*(∏ u∈univ.filter (k < ·),z.Q3 (s u) (t u)))*Hh
    ·push Not at o;obtain ⟨H0,v,d⟩:=o
     rw[XF v (q.QW _ _ d)];simp
   rw[hL,hR,H.homotopy (s k) (t k)];ring
  ·
   intro j _ d;rcases lt_or_gt_of_ne d with hjk|hkj
   ·
    have e:j∈univ.filter (· < k):=X3.2 ⟨VQ _,hjk⟩
    have hL:(∑ y:D.ι,(Q8 (∑ u∈univ.filter (· < j),D.deg (s u))•D.mat (s j) y)*w k (update s j y) t)=(Q8 (∑ u∈univ.filter (· < j),D.deg (s u))*Q8 ((∑ u∈univ.filter (· < k),D.deg (s u))-1))•((∏ u∈(univ.filter (· < k)).erase j,q.Q3 (s u) (t u))*(∑ y:D.ι,D.mat (s j) y*q.Q3 y (t j))*H.Jg (s k) (t k)*(∏ u∈univ.filter (k < ·),z.Q3 (s u) (t u))):=by
     rw[Xd,Xk,Xk,Xa]
     refine VR rfl fun y _=>?_
     simp only[w,X0 (ne_of_gt hjk)]
     have l:∏ u∈univ.filter (k < ·),z.Q3 (update s j y u) (t u)=∏ u∈univ.filter (k < ·),z.Q3 (s u) (t u):=Xj rfl fun u hu=>by
       rw[X0 (ne_of_gt (lt_trans hjk (X3.1 hu).2))]
     rw[l,<-qg _ _ e,Xm]
     have m:∏ u∈(univ.filter (· < k)).erase j,q.Q3 (update s j y u) (t u)=∏ u∈(univ.filter (· < k)).erase j,q.Q3 (s u) (t u):=Xj rfl fun u hu=>by rw[X0 (qB.1 hu).1]
     rw[m]
     by_cases Hv:D.deg y+1=D.deg (s j)
     ·have H5:∑ u∈univ.filter (· < k),D.deg (update s j y u)=(∑ u∈univ.filter (· < k),D.deg (s u))-1:=by
       rw[<-XY _ _ e,<-XY _ (fun u=>D.deg (s u)) e,Xm]
       have hr:∑ u∈(univ.filter (· < k)).erase j,D.deg (update s j y u)=∑ u∈(univ.filter (· < k)).erase j,D.deg (s u):=VR rfl fun u hu=>by rw[X0 (qB.1 hu).1]
       rw[hr];omega
      rw[H5,VX,VX,VX,XI];ring
     ·rw[D.shape (s j) y Hv,X8,X2,X2,Xe,X2,X2,X8]
    have hR:(∑ x:C.ι,w k s (update t j x)*(Q8 (∑ u∈univ.filter (· < j),C.deg (t u))•C.mat x (t j)))=(Q8 (∑ u∈univ.filter (· < k),D.deg (s u))*Q8 (∑ u∈univ.filter (· < j),C.deg (t u)))•((∏ u∈(univ.filter (· < k)).erase j,q.Q3 (s u) (t u))*(∑ x:C.ι,q.Q3 (s j) x*C.mat x (t j))*H.Jg (s k) (t k)*(∏ u∈univ.filter (k < ·),z.Q3 (s u) (t u))):=by
     rw[Xd,Xk,Xk,Xa]
     refine VR rfl fun x _=>?_
     simp only[w,X0 (ne_of_gt hjk)]
     have l:∏ u∈univ.filter (k < ·),z.Q3 (s u) (update t j x u)=∏ u∈univ.filter (k < ·),z.Q3 (s u) (t u):=Xj rfl fun u hu=>by
       rw[X0 (ne_of_gt (lt_trans hjk (X3.1 hu).2))]
     rw[l,<-qg _ _ e,Xm]
     have m:∏ u∈(univ.filter (· < k)).erase j,q.Q3 (s u) (update t j x u)=∏ u∈(univ.filter (· < k)).erase j,q.Q3 (s u) (t u):=Xj rfl fun u hu=>by rw[X0 (qB.1 hu).1]
     rw[m,VX,VX,VX,XI];ring
    rw[hL,hR,q.comm,<-qY]
    by_cases o:∀ u∈univ.filter (· < j),C.deg (t u)=D.deg (s u)
    ·have hs:∑ u∈univ.filter (· < j),C.deg (t u)=∑ u∈univ.filter (· < j),D.deg (s u):=VR rfl o
     rw[hs,V1,Y7]
     have h0:Q8 (∑ u∈univ.filter (· < j),D.deg (s u))*(Q8 (∑ u∈univ.filter (· < k),D.deg (s u))*-1)+Q8 (∑ u∈univ.filter (· < k),D.deg (s u))*Q8 (∑ u∈univ.filter (· < j),D.deg (s u))=0:=by ring
     rw[h0,j4]
    ·push Not at o;obtain ⟨H0,v,d⟩:=o
     have H2:H0∈(univ.filter (· < k)).erase j:=qB.2 ⟨ne_of_lt (X3.1 v).2,X3.2 ⟨VQ _,lt_trans (X3.1 v).2 hjk⟩⟩
     rw[XF H2 (q.QW _ _ d),X2,X2,X2,X8]
   ·
    have e:j∈univ.filter (k < ·):=X3.2 ⟨VQ _,hkj⟩
    have hL:(∑ y:D.ι,(Q8 (∑ u∈univ.filter (· < j),D.deg (s u))•D.mat (s j) y)*w k (update s j y) t)=(Q8 (∑ u∈univ.filter (· < j),D.deg (s u))*Q8 (∑ u∈univ.filter (· < k),D.deg (s u)))•((∏ u∈univ.filter (· < k),q.Q3 (s u) (t u))*H.Jg (s k) (t k)*((∏ u∈(univ.filter (k < ·)).erase j,z.Q3 (s u) (t u))*∑ y:D.ι,D.mat (s j) y*z.Q3 y (t j))):=by
     rw[Xd,Xd,Xa]
     refine VR rfl fun y _=>?_
     simp only[w,X0 (ne_of_lt hkj)]
     have H9:∑ u∈univ.filter (· < k),D.deg (update s j y u)=∑ u∈univ.filter (· < k),D.deg (s u):=VR rfl fun u hu=>by
       rw[X0 (ne_of_lt (lt_trans (X3.1 hu).2 hkj))]
     have m:∏ u∈univ.filter (· < k),q.Q3 (update s j y u) (t u)=∏ u∈univ.filter (· < k),q.Q3 (s u) (t u):=Xj rfl fun u hu=>by
       rw[X0 (ne_of_lt (lt_trans (X3.1 hu).2 hkj))]
     rw[H9,m,<-qg _ _ e,Xm]
     have l:∏ u∈(univ.filter (k < ·)).erase j,z.Q3 (update s j y u) (t u)=∏ u∈(univ.filter (k < ·)).erase j,z.Q3 (s u) (t u):=Xj rfl fun u hu=>by rw[X0 (qB.1 hu).1]
     rw[l,VX,VX,VX,XI];ring
    have hR:(∑ x:C.ι,w k s (update t j x)*(Q8 (∑ u∈univ.filter (· < j),C.deg (t u))•C.mat x (t j)))=(Q8 (∑ u∈univ.filter (· < k),D.deg (s u))*Q8 (∑ u∈univ.filter (· < j),C.deg (t u)))•((∏ u∈univ.filter (· < k),q.Q3 (s u) (t u))*H.Jg (s k) (t k)*((∏ u∈(univ.filter (k < ·)).erase j,z.Q3 (s u) (t u))*∑ x:C.ι,z.Q3 (s j) x*C.mat x (t j))):=by
     rw[Xd,Xd,Xa]
     refine VR rfl fun x _=>?_
     simp only[w,X0 (ne_of_lt hkj)]
     have m:∏ u∈univ.filter (· < k),q.Q3 (s u) (update t j x u)=∏ u∈univ.filter (· < k),q.Q3 (s u) (t u):=Xj rfl fun u hu=>by
       rw[X0 (ne_of_lt (lt_trans (X3.1 hu).2 hkj))]
     rw[m,<-qg _ _ e,Xm]
     have l:∏ u∈(univ.filter (k < ·)).erase j,z.Q3 (s u) (update t j x u)=∏ u∈(univ.filter (k < ·)).erase j,z.Q3 (s u) (t u):=Xj rfl fun u hu=>by rw[X0 (qB.1 hu).1]
     rw[l,VX,VX,VX,XI];ring
    rw[hL,hR,z.comm,<-qY]
    by_cases h1:∀ u∈univ.filter (· < k),C.deg (t u)=D.deg (s u)
    ·by_cases h2:∀ u∈(univ.filter (k < ·)).erase j,C.deg (t u)=D.deg (s u)
     ·by_cases Hj:D.deg (s k)+1=C.deg (t k)
      ·have H4:∑ u∈univ.filter (· < j),C.deg (t u)=(∑ u∈univ.filter (· < j),D.deg (s u))+1:=by
        have Hc:k∈univ.filter (· < j):=X3.2 ⟨VQ _,hkj⟩
        rw[<-XY _ _ Hc,<-XY _ (fun u=>D.deg (s u)) Hc]
        have Hi:∑ u∈(univ.filter (· < j)).erase k,C.deg (t u)=∑ u∈(univ.filter (· < j)).erase k,D.deg (s u):=by
         refine VR rfl fun u hu=>?_
         have Hs:=(qB.1 hu).1;have Ht:=(X3.1 (qB.1 hu).2).2;rcases lt_or_gt_of_ne Hs with p|Hk
         ·exact h1 u (X3.2 ⟨VQ _,p⟩)
         ·exact h2 u (qB.2 ⟨ne_of_lt Ht,X3.2 ⟨VQ _,Hk⟩⟩)
        rw[Hi];omega
       rw[H4,Zs,Y7]
       have h0:Q8 (∑ u∈univ.filter (· < j),D.deg (s u))*Q8 (∑ u∈univ.filter (· < k),D.deg (s u))+Q8 (∑ u∈univ.filter (· < k),D.deg (s u))*(Q8 (∑ u∈univ.filter (· < j),D.deg (s u))*-1)=0:=by ring
       rw[h0,j4]
      ·rw[H.QW (s k) (t k) Hj,Xe,X2,X8]
     ·push Not at h2;obtain ⟨H0,v,d⟩:=h2
      rw[XF v (z.QW _ _ d),X2,Xe,X8]
    ·push Not at h1;obtain ⟨H0,v,d⟩:=h1
     rw[XF v (q.QW _ _ d),X2,X2,X8]
  ·intro Hu;exact (Hu (VQ k)).elim
def Qt {C D:Q7 A} {r:ℕ} (x:Fin r->C.ι) (y:Fin r->D.ι):VP:=∏ p∈Z9 r,Q8 (C.deg (x p.2)*D.deg (y p.1))
def V6 (r:ℕ) (C D:Q7 A):Q0 ((C.O r).tensor (D.O r)) ((C.tensor D).O r) where
 Q3 s p:=if s=fun k=>(p.1 k,p.2 k) then algebraMap VP A (Qt p.1 p.2) else 0
 QW s p h:=by
  split_ifs with g
  ·exfalso;apply h;simp only[g,Q7.tensor,Q7.O,Xf]
  ·rfl
 comm s0 p0:=by
  let s:Fin r->C.ι×D.ι:=s0;let p:(Fin r->C.ι)×(Fin r->D.ι):=p0;let s1:Fin r->C.ι:=fun k=>(s k).1;let s2:Fin r->D.ι:=fun k=>(s k).2;let p':Fin r->C.ι×D.ι:=fun k=>(p.1 k,p.2 k);have H7:s=fun k=>(s1 k,s2 k):=funext fun k=>Prod.eta (s k)
  have H6:(∑ b:(Fin r->C.ι)×(Fin r->D.ι),(if s=fun k=>(b.1 k,b.2 k) then algebraMap VP A (Qt b.1 b.2) else 0)*((C.O r).tensor (D.O r)).mat b p)=Qt s1 s2•((C.O r).tensor (D.O r)).mat (s1,s2) p:=by
   rw[VS (s1,s2)]
   ·rw[Xc H7,VX];rfl
   ·intro b _ Ha;rw[X1];exact X2 _;intro g;apply Ha;apply Xr
    ·funext k;exact (VV Prod.fst (X4 g k)).symm
    ·funext k;exact (VV Prod.snd (X4 g k)).symm
   ·intro H9;exact (H9 (VQ _)).elim
  have H5:(∑ b:Fin r->C.ι×D.ι,((C.tensor D).O r).mat s b*(if b=p' then algebraMap VP A (Qt p.1 p.2) else 0))=Qt p.1 p.2•((C.tensor D).O r).mat s p':=by
   rw[VS p']
   ·rw[Xc rfl,VX,XQ]
   ·intro b _ Ha;rw[X1 Ha,Xe]
   ·intro H9;exact (H9 (VQ _)).elim
  trans (Qt s1 s2•((C.O r).tensor (D.O r)).mat (s1,s2) p)
  ·exact (VR rfl fun b _=>by congr 1;split_ifs <;> first|rfl|contradiction).trans H6
  trans (Qt p.1 p.2•((C.tensor D).O r).mat s p')
  swap
  ·exact ((VR rfl fun b _=>by congr 1;split_ifs <;> first|rfl|contradiction).trans H5).symm
  have d:∀(P:Prop) [Decidable P] (f:Fin r->A),(if P then ∑ k:Fin r,f k else 0)=∑ k:Fin r,if P then f k else 0:=(by intro P _ f;by_cases h:P <;> simp[h]);simp only[Q7.tensor,Q7.O,ql,Xa];rw[d,d,Xa,Xa,<-Xf]
  refine VR rfl fun k _=>?_
  simp only[smul_ite,X8]
  have w:(∀ u,u≠k->s u=p' u)<->((∀ u,u≠k->s1 u=p.1 u)/\(∀ u,u≠k->s2 u=p.2 u)):=by
   constructor
   ·intro h;exact ⟨fun u hu=>VV Prod.fst (h u hu),fun u hu=>VV Prod.snd (h u hu)⟩
   ·rintro ⟨h1,h2⟩ u hu;exact Xr (h1 u hu) (h2 u hu)
  have m:(if s2=p.2 then if ∀ u,u≠k->s1 u=p.1 u then Qt s1 s2•(Q8 (∑ u∈univ.filter (· < k),C.deg (p.1 u))•C.mat (s1 k) (p.1 k)) else 0 else 0)=(if ∀ u,u≠k->s u=p' u then if s2 k=p.2 k then Qt p.1 p.2•(Q8 (∑ u∈univ.filter (· < k),(C.deg (p.1 u)+D.deg (p.2 u)))•C.mat (s1 k) (p.1 k)) else 0 else 0):=by
   by_cases a:s2=p.2
   ·by_cases t:∀ u,u≠k->s1 u=p.1 u
    ·have z:∀ u,u≠k->s u=p' u:=w.2 ⟨t,fun u _=>X4 a u⟩;rw[Xc a,Xc t,Xc z,Xc (X4 a k),Xl,Xl]
     by_cases hd:C.deg (p.1 k)+1=C.deg (s1 k)
     ·congr 1
      have H1:s1=update p.1 k (s1 k):=by
       funext u;by_cases hu:u=k
       ·subst hu;simp
       ·rw[X0 hu,t u hu]
      have e:Qt s1 p.2=Qt p.1 p.2*Q8 (∑ u∈univ.filter (· < k),D.deg (p.2 u)):=by
       rw[H1,Qt,Qt,U4]
       have n:∏ q∈Z9 r,Q8 (C.deg (update p.1 k (s1 k) q.2)*D.deg (p.2 q.1))=(∏ q∈Z9 r,Q8 (C.deg (p.1 q.2)*D.deg (p.2 q.1)))*(∏ q∈Z9 r,if q.2=k then Q8 (D.deg (p.2 q.1)) else 1):=by
        rw[<-Xq]
        refine Xj rfl fun q _=>?_
        by_cases H2:q.2=k
        ·rw[Xc H2,H2,Xm,<-hd,zx,XR,Zs]
        ·rw[X1 H2,X0 H2,XL]
       rw[n];congr 1;rw[<-qW]
       refine qz (fun q _=>q.1)
        (fun q hq=>by
         simp only[Z9,X3,VQ,true_and] at hq ⊢
         exact hq.2 ▸ hq.1.2)
        (fun q₁ y q₂ j g=>by
         simp only[X3] at y j
         exact Xr g (y.2.trans j.2.symm))
        (fun u hu=>⟨(u,k),by
         simp only[Z9,X3,VQ,true_and] at hu ⊢
         exact ⟨⟨Finset.mem_product.2 ⟨VQ _,VQ _⟩,hu⟩,trivial⟩,rfl⟩)
        (fun _ _=>rfl)
      rw[a,e,Xf,Zs];ring
     ·rw[C.shape (s1 k) (p.1 k) hd,X8,X8]
    ·rw[Xc a,X1 t,X1 (fun h=>t (w.1 h).1)]
   ·rw[X1 a]
    by_cases z:∀ u,u≠k->s u=p' u
    ·rw[Xc z,X1];intro o;apply a;funext u
     by_cases hu:u=k
     ·exact hu ▸ o
     ·exact (w.1 z).2 u hu
    ·rw[X1 z]
  have l:(if s1=p.1 then if ∀ u,u≠k->s2 u=p.2 u then Qt s1 s2•(Q8 (∑ u:Fin r,C.deg (p.1 u))•(Q8 (∑ u∈univ.filter (· < k),D.deg (p.2 u))•D.mat (s2 k) (p.2 k))) else 0 else 0)=(if ∀ u,u≠k->s u=p' u then if s1 k=p.1 k then Qt p.1 p.2•(Q8 (∑ u∈univ.filter (· < k),(C.deg (p.1 u)+D.deg (p.2 u)))•(Q8 (C.deg (p.1 k))•D.mat (s2 k) (p.2 k))) else 0 else 0):=by
   by_cases c:s1=p.1
   ·by_cases o:∀ u,u≠k->s2 u=p.2 u
    ·have z:∀ u,u≠k->s u=p' u:=w.2 ⟨fun u _=>X4 c u,o⟩;rw[Xc c,Xc o,Xc z,Xc (X4 c k),Xl,Xl,Xl,Xl]
     by_cases hd:D.deg (p.2 k)+1=D.deg (s2 k)
     ·congr 1
      have H0:s2=update p.2 k (s2 k):=by
       funext u;by_cases hu:u=k
       ·subst hu;simp
       ·rw[X0 hu,o u hu]
      have e:Qt p.1 s2=Qt p.1 p.2*Q8 (∑ u∈univ.filter (k < ·),C.deg (p.1 u)):=by
       rw[H0,Qt,Qt,U4]
       have n:∏ q∈Z9 r,Q8 (C.deg (p.1 q.2)*D.deg (update p.2 k (s2 k) q.1))=(∏ q∈Z9 r,Q8 (C.deg (p.1 q.2)*D.deg (p.2 q.1)))*(∏ q∈Z9 r,if q.1=k then Q8 (C.deg (p.1 q.2)) else 1):=by
        rw[<-Xq]
        refine Xj rfl fun q _=>?_
        by_cases H4:q.1=k
        ·rw[Xc H4,H4,Xm,<-hd,jk,XL,Zs]
        ·rw[X1 H4,X0 H4,XL]
       rw[n];congr 1;rw[<-qW]
       refine qz (fun q _=>q.2)
        (fun q hq=>by
         simp only[Z9,X3,VQ,true_and] at hq ⊢
         exact hq.2 ▸ hq.1.2)
        (fun q₁ y q₂ j g=>by
         simp only[X3] at y j
         exact Xr (y.2.trans j.2.symm) g)
        (fun v hv=>⟨(k,v),by
         simp only[Z9,X3,VQ,true_and] at hv ⊢
         exact ⟨⟨Finset.mem_product.2 ⟨VQ _,VQ _⟩,hv⟩,trivial⟩,rfl⟩)
        (fun _ _=>rfl)
      have H8:∑ u:Fin r,C.deg (p.1 u)=(∑ u∈univ.filter (· < k),C.deg (p.1 u))+C.deg (p.1 k)+(∑ u∈univ.filter (k < ·),C.deg (p.1 u)):=by
       rw[<-XY _ _ (VQ k)]
       have x:univ.erase k=univ.filter (· < k) ∪ univ.filter (k < ·):=(by ext u;simp only[qB,qq,X3,VQ,and_true,true_and,ne_iff_lt_or_gt])
       have Hb:Disjoint (univ.filter (· < k)) (univ.filter (k < ·)):=Finset.disjoint_filter.2 fun u _ Hd He=>lt_asymm Hd He
       rw[x,Finset.sum_union Hb];ring
      rw[c,e,H8,Xf,Zs,Zs,Zs]
      have Hc:=Zf (∑ u∈univ.filter (k < ·),C.deg (p.1 u))
      linear_combination (Qt p.1 p.2*Q8 (∑ u∈univ.filter (· < k),C.deg (p.1 u))*Q8 (C.deg (p.1 k))*Q8 (∑ u∈univ.filter (· < k),D.deg (p.2 u)))*Hc
     ·rw[D.shape (s2 k) (p.2 k) hd,X8,X8]
    ·rw[Xc c,X1 o,X1 (fun h=>o (w.1 h).2)]
   ·rw[X1 c]
    by_cases z:∀ u,u≠k->s u=p' u
    ·rw[Xc z,X1];intro t;apply c;funext u
     by_cases hu:u=k
     ·exact hu ▸ t
     ·exact (w.1 z).1 u hu
    ·rw[X1 z]
  simp only[smul_ite,ql,X8,p',s1,s2] at m l ⊢;rw[m,l];split_ifs <;> simp_all
lemma UL {C D:Q7 A} {r:ℕ} (z:VJ (Fin r)) (x:Fin r->C.ι) (y:Fin r->D.ι):V (C:=C) z x*V (C:=D) z y*Qt (x∘z.symm) (y∘z.symm)=Qt x y*V (C:=C.tensor D) z (fun k=>(x k,y k)):=by
 let Φ:Fin r×Fin r->Fin r×Fin r:=fun p=>if z p.1 < z p.2 then (z p.1,z p.2) else (z p.2,z p.1)
 have hΦ_bij:Qt (x∘z.symm) (y∘z.symm)=∏ p∈Z9 r,Q8 (C.deg (x (z.symm (Φ p).2))*D.deg (y (z.symm (Φ p).1))):=by
  simp only[Qt,Function.comp_apply];symm;refine qz (fun p _=>Φ p) ?_ ?_ ?_ (fun _ _=>rfl)
  ·intro p hp;have j:z p.1≠z p.2:=fun h=>ne_of_lt (X3.1 hp).2 (z.injective h);dsimp only[Φ];split_ifs with h
   ·simp[Z9,h]
   ·simp[Z9,lt_of_le_of_ne (not_lt.1 h) j.symm]
  ·intro p₁ b p₂ a hΦeq;have h1:p₁.1 < p₁.2:=(X3.1 b).2;have h2:p₂.1 < p₂.2:=(X3.1 a).2;simp only[Φ] at hΦeq;split_ifs at hΦeq with c1 c2 c2
   ·exact Xr (z.injective (VV Prod.fst hΦeq)) (z.injective (VV Prod.snd hΦeq))
   ·exfalso;have ha:=z.injective (VV Prod.fst hΦeq);have hb:=z.injective (VV Prod.snd hΦeq);omega
   ·exfalso;have ha:=z.injective (VV Prod.fst hΦeq);have hb:=z.injective (VV Prod.snd hΦeq);omega
   ·exact Xr (z.injective (VV Prod.snd hΦeq)) (z.injective (VV Prod.fst hΦeq))
  ·intro q hq;have w:q.1 < q.2:=(X3.1 hq).2
   by_cases h:z.symm q.1 < z.symm q.2
   ·exact ⟨(z.symm q.1,z.symm q.2),by simp[Z9,h],by simp[Φ,w]⟩
   ·have j:z.symm q.1≠z.symm q.2:=fun e=>ne_of_lt w (z.symm.injective e)
    exact ⟨(z.symm q.2,z.symm q.1),by simp[Z9,lt_of_le_of_ne (not_lt.1 h) j.symm],
     by simp[Φ,not_lt.2 (le_of_lt w)]⟩
 rw[hΦ_bij];simp only[V,Qt,<-Xq]
 refine Xj rfl fun p hp=>?_
 have j:z p.1≠z p.2:=fun h=>ne_of_lt (X3.1 hp).2 (z.injective h);simp only[Φ,Q7.tensor]
 by_cases v:z p.1 < z p.2
 ·have c:¬ (z p.2 < z p.1):=not_lt.2 (le_of_lt v);simp only[v,c,↓reduceIte,XW,XR,XL]
 ·have hσ':z p.2 < z p.1:=lt_of_le_of_ne (not_lt.1 v) j.symm;simp only[v,hσ',↓reduceIte,XW];rw[<-Zs,<-Zs,<-Zs]
  have d:C.deg (x p.2)*D.deg (y p.1)+(C.deg (x p.1)+D.deg (y p.1))*(C.deg (x p.2)+D.deg (y p.2))=(C.deg (x p.1)*C.deg (x p.2)+D.deg (y p.1)*D.deg (y p.2)+C.deg (x p.1)*D.deg (y p.2))+2*(C.deg (x p.2)*D.deg (y p.1)):=by ring
  rw[d]
  conv_rhs=>rw[Zs,Yw,XL]
end GFreeCore
end
end M4a
end
section
namespace M1
section
def Qj.id (C:Zt):Qj C C where
 f _:=LinearMap.id
 comm _ _ _:=rfl
def Qj.comp {C D E:Zt} (g:Qj D E) (f:Qj C D):Qj C E where
 f i:=(g.f i).comp (f.f i)
 comm i j x:=by simp only[ja,f.comm,g.comm]
lemma Qj.isQis_comp {C D E:Zt} {g:Qj D E} {f:Qj C D} (hg:g.ZR) (hf:f.ZR):(g.comp f).ZR:=by
 refine ⟨?_,?_⟩
 ·intro i z hz;obtain ⟨y,hy,c,a⟩:=hg.1 i z hz;obtain ⟨x,hx,b,v⟩:=hf.1 i y hy;refine ⟨x,hx,c+g.f (i-1) b,?_⟩;rw[Xx,a,<-g.comm,v,qj];simp only[Qj.comp,ja]
  abel
 ·intro i x hx ⟨w,hw⟩
  have q:D.d i (i+1) (f.f i x)=0:=by rw[<-f.comm,hx,VZ]
  have j:∃ w',D.d (i-1) i w'=f.f i x:=hg.2 i (f.f i x) q ⟨w,hw⟩;exact hf.2 i x hx j
lemma Qj.isQis_of_comp_left {C D E:Zt} {g:Qj D E} {f:Qj C D} (a:(g.comp f).ZR) (hg:g.ZR):f.ZR:=by
 refine ⟨?_,?_⟩
 ·intro i y hy
  have j:E.d i (i+1) (g.f i y)=0:=by rw[<-g.comm,hy,VZ]
  obtain ⟨x,hx,w,hw⟩:=a.1 i (g.f i y) j;have q:D.d i (i+1) (y-f.f i x)=0:=(by rw[qj,hy,<-f.comm,hx,VZ,jT]);have v:E.d (i-1) i w=g.f i (y-f.f i x):=(by rw[qj];exact hw);obtain ⟨z,hz⟩:=hg.2 i (y-f.f i x) q ⟨w,v⟩;exact ⟨x,hx,z,hz⟩
 ·intro i x hx ⟨z,hz⟩;refine a.2 i x hx ⟨g.f (i-1) z,?_⟩;rw[<-g.comm,hz];rfl
lemma Qj.isQis_of_bijective {C D:Zt} (f:Qj C D) (q:∀ i,Bijective (f.f i)):f.ZR:=by
 refine ⟨?_,?_⟩
 ·intro i y hy;obtain ⟨x,hx⟩:=(q i).2 y;have j:C.d i (i+1) x=0:=(q (i+1)).1 (by rw[f.comm,hx,hy,VZ]);exact ⟨x,j,0,by rw[hx,q9,VZ]⟩
 ·intro i x _ ⟨z,hz⟩;obtain ⟨w,hw⟩:=(q (i-1)).2 z;refine ⟨w,(q i).1 ?_⟩;rw[f.comm,hw,hz]
lemma Qj.isQis_of_homotopyEquiv {C D:Zt} (f:Qj C D) (g:Qj D C) (hL:∀ i,C.obj i→ₗ[VP] C.obj (i-1)) (w:∀ i x,g.f i (f.f i x)-x=C.d (i-1) i (hL i x)+C.JM (by omega:i+1-1=i) (hL (i+1) (C.d i (i+1) x))) (hR:∀ i,D.obj i→ₗ[VP] D.obj (i-1)) (q:∀ i y,f.f i (g.f i y)-y=D.d (i-1) i (hR i y)+D.JM (by omega:i+1-1=i) (hR (i+1) (D.d i (i+1) y))):f.ZR:=by
 refine ⟨?_,?_⟩
 ·intro i y hy
  have j:C.d i (i+1) (g.f i y)=0:=by rw[<-g.comm,hy,VZ]
  refine ⟨g.f i y,j,-hR i y,?_⟩;have h:=q i y;rw[hy,VZ,VZ,Xo] at h;rw[qT,<-h];abel
 ·intro i x hx ⟨z,hz⟩;have h:=w i x;rw[hx,VZ,VZ,Xo] at h;refine ⟨g.f (i-1) z-hL i x,?_⟩;rw[qj,<-g.comm,hz,<-h];abel
end
end M1
namespace M4a
open M1 M3
section
open scoped Classical
section GFreeRetracts
variable {A:Type} [VO A][Algebra VP A]
lemma Q0.ext {C D:Q7 A} {f g:Q0 C D} (h:∀ b a,f.Q3 b a=g.Q3 b a):f=g:=by cases f;cases g;simp only[Q0.mk.injEq];funext b a;exact h b a
lemma Q0.comp_assoc {C D E F:Q7 A} (h:Q0 E F) (g:Q0 D E) (f:Q0 C D):(h.comp g).comp f=h.comp (g.comp f):=by
 apply Q0.ext;intro d a;simp only[Q0.comp,Xk,Xd];rw[X9]
 exact VR rfl fun c _=>VR rfl fun b _=>by ring
lemma Q0.id_comp {C D:Q7 A} (f:Q0 C D):(Q0.id D).comp f=f:=by apply Q0.ext;intro c a;simp[Q0.comp,Q0.id]
lemma Q0.comp_id {C D:Q7 A} (f:Q0 C D):f.comp (Q0.id C)=f:=by apply Q0.ext;intro c a;simp[Q0.comp,Q0.id]
lemma Q0.evalTot_comp {C D E:Q7 A} (g:Q0 D E) (f:Q0 C D) (v:C.ι->A):(g.comp f).QK v=g.QK (f.QK v):=by
 funext c;simp only[Q0.QK,Q0.comp,LinearMap.coe_mk,AddHom.coe_mk,Xk,Xd];rw[X9]
 exact VR rfl fun a _=>VR rfl fun b _=>by ring
lemma Q0.eval_id (C:Q7 A) (i:ℤ) (v:Zo C i->A):(Q0.id C).eval i v=v:=by
 funext b;simp only[Q0.eval,Q0.id,LinearMap.coe_mk,AddHom.coe_mk];rw[VS b]
 ·simp
 ·intro a _ z;rw[X1 (fun h=>z (VW h.symm)),X2]
 ·intro q;exact (q (VQ b)).elim
lemma Q0.eval_comp {C D E:Q7 A} (g:Q0 D E) (f:Q0 C D) (i:ℤ) (v:Zo C i->A):(g.comp f).eval i v=g.eval i (f.eval i v):=by
 funext c;simp only[Q0.eval,Q0.comp,LinearMap.coe_mk,AddHom.coe_mk,Xd,Xk]
 conv_rhs=>rw[X9]
 refine VR rfl fun a _=>?_
 have q:=YT D i (fun b=>g.Q3 c.1 b*(f.Q3 b a.1*v a)) (fun b z=>by
  rw[f.QW b a.1 (by rw[a.2];exact q4 z),X2,Xe])
 rw[q]
 exact VR rfl fun b _=>by ring
lemma Q0.evalTot_single {C D:Q7 A} (f:Q0 C D) (a:C.ι) (b:D.ι):f.QK (single (M:=fun _=>A) a 1) b=f.Q3 b a:=by
 change (∑ x:C.ι,f.Q3 b x*single (M:=fun _=>A) a 1 x)=f.Q3 b a;rw[VS a]
 ·simp
 ·intro x _ z;simp[Xv z]
 ·intro q;exact (q (VQ a)).elim
lemma Q7.dTot_single (C:Q7 A) (a b:C.ι):C.Yz (single (M:=fun _=>A) a 1) b=C.mat b a:=by
 change (∑ x:C.ι,C.mat b x*single (M:=fun _=>A) a 1 x)=C.mat b a;rw[VS a]
 ·simp
 ·intro x _ z;simp[Xv z]
 ·intro q;exact (q (VQ a)).elim
def Zx.zero {C D:Q7 A} (f:Q0 C D):Zx f f where
 Jg _ _:=0
 QW _ _ _:=rfl
 homotopy b a:=by simp
def Zx.eval {C D:Q7 A} {z q:Q0 C D} (H:Zx z q) (i j:ℤ):(Zo C i->A)→ₗ[A] (Zo D j->A) where
 toFun v b:=∑ a:Zo C i,H.Jg b.1 a.1*v a
 map_add' v w:=by funext b;simp[jk,Xf]
 map_smul' r v:=by funext b;simp[Xd,mul_left_comm]
lemma Zx.eval_eq {C D:Q7 A} {z q:Q0 C D} (H:Zx z q) (i:ℤ) (v:Zo C i->A):z.eval i v-q.eval i v=D.d (i-1) i (H.eval i (i-1) v)+H.eval (i+1) i (C.d i (i+1) v):=by
 funext b;simp only[Pi.sub_apply,qF,Q0.eval,Q7.d,Zx.eval,LinearMap.coe_mk,AddHom.coe_mk,Xd];rw[<-Xy,X9]
 conv_rhs=>arg 2;rw[X9]
 rw[<-Xf]
 refine VR rfl fun a _=>?_
 have h1:(∑ c:Zo D (i-1),D.mat b.1 c.1*(H.Jg c.1 a.1*v a))=(∑ c:D.ι,D.mat b.1 c*H.Jg c a.1)*v a:=by
  rw[<-YT D (i-1) (fun c=>D.mat b.1 c*H.Jg c a.1)]
  ·rw[Xk];exact VR rfl fun c _=>by ring
  ·intro c w;rw[H.QW c a.1 (by rw[a.2];omega),Xe]
 have h2:(∑ c:Zo C (i+1),H.Jg b.1 c.1*(C.mat c.1 a.1*v a))=(∑ c:C.ι,H.Jg b.1 c*C.mat c a.1)*v a:=by
  rw[<-YT C (i+1) (fun c=>H.Jg b.1 c*C.mat c a.1)]
  ·rw[Xk];exact VR rfl fun c _=>by ring
  ·intro c w;rw[C.shape c a.1 (by rw[a.2];omega),Xe]
 rw[h1,h2,<-jQ,H.homotopy b.1 a.1,zx]
def K8 (C:Q7 A) (p:Q0 C C) (n:ℤ):VL A (Zo C n->A) where
 carrier:={v|p.eval n v=v}
 add_mem' {v w} hv hw:=by change p.eval n (v+w)=v+w;rw[Xx,hv,hw]
 zero_mem':=by change p.eval n 0=0;rw[VZ]
 smul_mem' c {v} hv:=by change p.eval n (c•v)=c•v;rw[Xg,hv]
def QA (C:Q7 A) (p:Q0 C C):Zt where
 obj n:=K8 C p n
 d i j:=
  {toFun:=fun v=>⟨C.d i j v.1,by
    change p.eval j (C.d i j v.1)=C.d i j v.1
    rw[p.eval_comm,v.2]⟩
   map_add':=fun v w=>VW (Xx _ _ _)
   map_smul':=fun c v=>VW (by
    change C.d i j (c•v.1)=c•C.d i j v.1
    rw[<-algebraMap_smul A c,Xg,algebraMap_smul]) }
 shape i j h:=by ext v;exact X4 (C.d_shape h v.1) _
 d_sq i j k v:=VW (C.d_sq_deg i j k v.1)
def ZI {C D:Q7 A} {pC:Q0 C C} {pD:Q0 D D} (f:Q0 C D) (q:pD.comp f=f.comp pC):Qj (QA C pC) (QA D pD) where
 f i:=
  {toFun:=fun v=>⟨f.eval i v.1,by
    change pD.eval i (f.eval i v.1)=f.eval i v.1
    rw[<-Q0.eval_comp,q,Q0.eval_comp,v.2]⟩
   map_add':=fun v w=>VW (Xx _ _ _)
   map_smul':=fun c v=>VW (by
    change f.eval i (c•v.1)=c•f.eval i v.1
    rw[<-algebraMap_smul A c,Xg,algebraMap_smul]) }
 comm i j v:=VW (f.eval_comm i j v.1)
lemma Jm {C D:Q7 A}
  {pC:Q0 C C} {pD:Q0 D D}
  (l:pC.comp pC=pC) (k:pD.comp pD=pD)
  (e:Je C D)
  (q:pD.comp e.toMap=e.toMap.comp pC)
  (z:pC.comp e.invMap=e.invMap.comp pD):
  (ZI e.toMap q).ZR:=by
 let f:=ZI e.toMap q;let g:=ZI e.invMap z
 let hL:∀ i,(QA C pC).obj i→ₗ[VP] (QA C pC).obj (i-1):=fun i=>
  {toFun:=fun v=>⟨pC.eval (i-1) (e.leftH.eval i (i-1) v.1),by
    change pC.eval (i-1) (pC.eval (i-1) (e.leftH.eval i (i-1) v.1))=_
    rw[<-Q0.eval_comp,l]⟩
   map_add':=fun v w=>VW (by
    change pC.eval (i-1) (e.leftH.eval i (i-1) (v.1+w.1))=pC.eval (i-1) (e.leftH.eval i (i-1) v.1)+pC.eval (i-1) (e.leftH.eval i (i-1) w.1)
    rw[Xx,Xx])
   map_smul':=fun c v=>VW (by
    change pC.eval (i-1) (e.leftH.eval i (i-1) (c•v.1))=c•pC.eval (i-1) (e.leftH.eval i (i-1) v.1)
    rw[<-algebraMap_smul A c,Xg,Xg,algebraMap_smul]) }
 let hR:∀ i,(QA D pD).obj i→ₗ[VP] (QA D pD).obj (i-1):=fun i=>
  {toFun:=fun v=>⟨pD.eval (i-1) (e.rightH.eval i (i-1) v.1),by
    change pD.eval (i-1) (pD.eval (i-1) (e.rightH.eval i (i-1) v.1))=_
    rw[<-Q0.eval_comp,k]⟩
   map_add':=fun v w=>VW (by
    change pD.eval (i-1) (e.rightH.eval i (i-1) (v.1+w.1))=pD.eval (i-1) (e.rightH.eval i (i-1) v.1)+pD.eval (i-1) (e.rightH.eval i (i-1) w.1)
    rw[Xx,Xx])
   map_smul':=fun c v=>VW (by
    change pD.eval (i-1) (e.rightH.eval i (i-1) (c•v.1))=c•pD.eval (i-1) (e.rightH.eval i (i-1) v.1)
    rw[<-algebraMap_smul A c,Xg,Xg,algebraMap_smul]) }
 have y:∀(X:Q7 A) (pX:Q0 X X) {a b:ℤ} (h:a=b) (u:(QA X pX).obj a) (x:Zo X b),((QA X pX).JM h u).1 x=u.1 ⟨x.1,x.2.trans h.symm⟩:=(by intro X pX a b h u x;subst h;rfl)
 refine Qj.isQis_of_homotopyEquiv f g hL ?_ hR ?_
 ·intro i v;apply VW
  have h2:((QA C pC).JM (by omega:i+1-1=i) (hL (i+1) ((QA C pC).d i (i+1) v))).1=pC.eval i (e.leftH.eval (i+1) i (C.d i (i+1) v.1)):=by
   funext x;rw[y];change pC.eval (i+1-1) (e.leftH.eval (i+1) (i+1-1) (C.d i (i+1) v.1)) ⟨x.1,_⟩=pC.eval i (e.leftH.eval (i+1) i (C.d i (i+1) v.1)) x
   have hi:i+1-1=i:=by omega
   generalize_proofs hp1
   revert hp1;generalize i+1-1=j at *;subst hi;intro _;rfl
  change e.invMap.eval i (e.toMap.eval i v.1)-v.1=C.d (i-1) i (pC.eval (i-1) (e.leftH.eval i (i-1) v.1))+((QA C pC).JM (by omega:i+1-1=i)
    (hL (i+1) ((QA C pC).d i (i+1) v))).1
  rw[h2,<-pC.eval_comm,<-Xx,<-e.leftH.eval_eq i v.1,Q0.eval_id,qj,Q0.eval_comp,<-Q0.eval_comp pC e.invMap,z,Q0.eval_comp,<-Q0.eval_comp pD e.toMap,q,Q0.eval_comp,v.2]
 ·intro i v;apply VW
  have h2:((QA D pD).JM (by omega:i+1-1=i) (hR (i+1) ((QA D pD).d i (i+1) v))).1=pD.eval i (e.rightH.eval (i+1) i (D.d i (i+1) v.1)):=by
   funext x;rw[y];change pD.eval (i+1-1) (e.rightH.eval (i+1) (i+1-1) (D.d i (i+1) v.1)) ⟨x.1,_⟩=pD.eval i (e.rightH.eval (i+1) i (D.d i (i+1) v.1)) x
   have hi:i+1-1=i:=by omega
   generalize_proofs hp1
   revert hp1;generalize i+1-1=j at *;subst hi;intro _;rfl
  change e.toMap.eval i (e.invMap.eval i v.1)-v.1=D.d (i-1) i (pD.eval (i-1) (e.rightH.eval i (i-1) v.1))+((QA D pD).JM (by omega:i+1-1=i)
    (hR (i+1) ((QA D pD).d i (i+1) v))).1
  rw[h2,<-pD.eval_comm,<-Xx,<-e.rightH.eval_eq i v.1,Q0.eval_id,qj,Q0.eval_comp,<-Q0.eval_comp pD e.toMap,q,Q0.eval_comp,<-Q0.eval_comp pC e.invMap,z,Q0.eval_comp,v.2]
lemma W8 (C:Q7 A) (r:ℕ) (F:(Fin r->C.ι)->A) (x:Fin r->C.ι):Zn C r F x=((factorial r:VP)⁻¹)•∑ q:VJ (Fin r),V (C:=C) q (x∘q)•F (x∘q):=by simp only[Zn,LinearMap.coe_mk,AddHom.coe_mk,qi,q8,QU]
def W (C:Q7 A) (r:ℕ):Q0 (C.O r) (C.O r) where
 Q3 s t:=((factorial r:VP)⁻¹)•∑ q:VJ (Fin r),if s∘q=t then algebraMap VP A (V (C:=C) q t) else 0
 QW s t h:=by
  rw[Xa]
  refine VT fun q _=>?_
  split_ifs with heq
  ·exfalso;apply h;rw[<-heq];change (∑ k:Fin r,C.deg (s (q k)))=∑ k:Fin r,C.deg (s k);exact q7 q (fun k=>C.deg (s k))
  ·rw[X8]
 comm s t:=by
  have z:∀(F:(Fin r->C.ι)->A) (x:Fin r->C.ι),(∑ y:Fin r->C.ι,(((factorial r:VP)⁻¹)•∑ q:VJ (Fin r),if x∘q=y then algebraMap VP A (V (C:=C) q y) else 0)*F y)=Zn C r F x:=by
   intro F x;rw[W8];simp only[Xa,Xk];rw[X9]
   refine VR rfl fun q _=>?_
   rw[VS (x∘q)]
   ·simp[VX,XO]
   ·intro y _ v;rw[X1 (q4 v),X8,X2]
   ·intro j;exact (j (VQ _)).elim
  have hL:(∑ b:(C.O r).ι,(((factorial r:VP)⁻¹)•∑ q:VJ (Fin r),if s∘q=b then algebraMap VP A (V (C:=C) q b) else 0)*(C.O r).mat b t)=Zn C r ((C.O r).Yz (single (M:=fun _=>A) t 1)) s:=by
   rw[<-z ((C.O r).Yz (single (M:=fun _=>A) t 1)) s]
   refine VR rfl fun b _=>?_
   rw[Q7.dTot_single]
   congr 2;refine VR rfl fun q _=>by split_ifs <;> rfl
  have hR:(∑ b:(C.O r).ι,(C.O r).mat s b*(((factorial r:VP)⁻¹)•∑ q:VJ (Fin r),if b∘q=t then algebraMap VP A (V (C:=C) q t) else 0))=(C.O r).Yz (Zn C r (single (M:=fun _=>A) t 1)) s:=by
   change (∑ b:Fin r->C.ι,_)=∑ b:Fin r->C.ι,(C.O r).mat s b*Zn C r (single (M:=fun _=>A) t 1) b
   refine VR rfl fun b _=>?_
   congr 1;rw[<-z (single (M:=fun _=>A) t 1) b];let t':Fin r->C.ι:=t;rw[VS t']
   ·have w:single (M:=fun _=>A) t (1:A) t'=1:=jN t 1;erw[w];rw[XL];congr 1
    refine VR rfl fun q _=>by split_ifs <;> rfl
   ·intro y _ v;simp[t',Xv v]
   ·intro j;exact (j (VQ t')).elim
  exact (hL.trans (X4 (YW C r (single (M:=fun _=>A) t 1)) s)).trans hR.symm
lemma Zj (C:Q7 A) (r:ℕ) (F:(C.O r).ι->A):(W C r).QK F=Zn C r F:=by
 funext s;let s':Fin r->C.ι:=s;let F':(Fin r->C.ι)->A:=F;have hr:Zn C r F s=Zn C r F' s':=rfl;rw[hr,W8]
 have hL:(W C r).QK F s=∑ y:Fin r->C.ι,(((factorial r:VP)⁻¹)•∑ q:VJ (Fin r),if s'∘q=y then algebraMap VP A (V (C:=C) q y) else 0)*F' y:=by
  simp only[Q0.QK,W,LinearMap.coe_mk,AddHom.coe_mk]
  refine VR rfl fun y _=>?_
  congr 2;refine VR rfl fun q _=>by split_ifs <;> rfl
 rw[hL];simp only[Xa,Xk];rw[X9]
 refine VR rfl fun q _=>?_
 rw[VS (s'∘q)]
 ·simp[VX,XO]
 ·intro y _ w;rw[X1 (q4 w),X8,X2]
 ·intro z;exact (z (VQ _)).elim
lemma QZ (C:Q7 A) (r:ℕ):(W C r).comp (W C r)=W C r:=by apply Q0.ext;intro s t;rw[<-Q0.evalTot_single,Q0.evalTot_comp,Zj,Zj];have q:Zn C r (Zn C r (single (M:=fun _=>A) t 1)) s=Zn C r (single (M:=fun _=>A) t 1) s:=X4 (Wt C r _ (fun z=>JC C r z _)) s;exact q.trans ((X4 (Zj C r (single (M:=fun _=>A) t 1)).symm s).trans (Q0.evalTot_single (W C r) t s))
lemma Z8 (r:ℕ) {C D:Q7 A} (f:Q0 C D):(W D r).comp (Q1 r f)=(Q1 r f).comp (W C r):=by
 apply Q0.ext;intro s t;rw[<-Q0.evalTot_single,<-Q0.evalTot_single,Q0.evalTot_comp,Q0.evalTot_comp,Zj,Zj]
 have w:∀ F:(Fin r->C.ι)->A,Zn D r ((Q1 r f).QK F)=(Q1 r f).QK (Zn C r F):=by
  intro F;change (((factorial r:VP)⁻¹):VP)•∑ q,QU q ((Q1 r f).QK F)=(Q1 r f).QK ((((factorial r:VP)⁻¹):VP)•∑ q,QU q F)
  have z:∀(c:VP) (v:(Fin r->C.ι)->A),(Q1 r f).QK (c•v)=c•(Q1 r f).QK v:=fun c v=>by
   funext x;change ∑ y,(Q1 r f).Q3 x y*(c•v y)=c•∑ y,(Q1 r f).Q3 x y*v y
   rw[Xa];refine VR rfl fun y _=>by simp only[VX];ring
  rw[z];congr 1
  exact (VR rfl fun q _=>(YJ r f q F).symm).trans
   (XC (Q1 r f).QK (fun q:VJ (Fin r)=>QU (C:=C) q F) univ).symm
 exact X4 (w (single (M:=fun _=>A) t 1)) s
def Zu (C:Q7 A) (r:ℕ):Zt:=QA (C.O r) (W C r)
def Jl (r:ℕ) {C D:Q7 A} (f:Q0 C D):Qj (Zu C r) (Zu D r):=ZI (Q1 r f) (Z8 r f)
lemma ZX (r:ℕ) {C D:Q7 A} (e:Je C D):(Jl r e.toMap).ZR:=by
 let q:Je (C.O r) (D.O r):=
  {toMap:=Q1 r e.toMap
   invMap:=Q1 r e.invMap
   leftH:=by rw[<-Jo,<-Wf];exact JO r (e.invMap.comp e.toMap) (Q0.id C) e.leftH
   rightH:=by
    rw[<-Jo,<-Wf]
    exact JO r (e.toMap.comp e.invMap) (Q0.id D) e.rightH }
 exact Jm (QZ C r) (QZ D r)
  q (Z8 r e.toMap) (Z8 r e.invMap)
def Q0.Q9 (S:Q7 A) {w z:Q7 A} (f:Q0 w z):Q0 (S.hom w) (S.hom z) where
 Q3 q p:=if q.1=p.1 then f.Q3 q.2 p.2 else 0
 QW q p h:=by
  split_ifs with h1
  ·exact f.QW q.2 p.2 (by simp only[Q7.hom] at h;rw[h1] at h;omega)
  ·rfl
 comm r p:=by
  change (∑ b:S.ι×w.ι,(if r.1=b.1 then f.Q3 r.2 b.2 else 0)*(S.hom w).mat b p)=∑ b:S.ι×z.ι,(S.hom z).mat r b*(if b.1=p.1 then f.Q3 b.2 p.2 else 0)
  rw[Xb];conv_rhs=>rw[Xb]
  simp only[Q7.hom];rw[VS r.1]
  swap
  ·intro x _ v;exact VT fun y _=>by rw[X1 (q4 v),X2]
  swap
  ·intro j;exact (j (VQ _)).elim
  symm;rw[VS p.1]
  swap
  ·intro x _ v;exact VT fun y _=>by rw[X1 v,Xe]
  swap
  ·intro j;exact (j (VQ _)).elim
  simp only[↓reduceIte,ze,jQ,Xy];congr 1
  ·by_cases h1:r.1=p.1
   ·simp only[h1,↓reduceIte,f.comm]
   ·simp only[h1,↓reduceIte,Xe,X2,X5]
  ·rw[VS r.2,VS p.2]
   ·simp only[↓reduceIte]
    by_cases a:w.deg p.2=z.deg r.2
    ·rw[a];simp only[VX];ring
    ·rw[f.QW r.2 p.2 a];simp
   ·intro y _ v;simp[v]
   ·intro j;exact (j (VQ _)).elim
   ·intro y _ v;simp[q4 v]
   ·intro j;exact (j (VQ _)).elim
def Q0.Qi {w z:Q7 A} (f:Q0 w z) (D:Q7 A):Q0 (z.hom D) (w.hom D) where
 Q3 q p:=if q.2=p.2 then f.Q3 p.1 q.1 else 0
 QW q p h:=by
  split_ifs with h2
  ·exact f.QW p.1 q.1 (by simp only[Q7.hom] at h;rw[h2] at h;omega)
  ·rfl
 comm r p:=by
  change (∑ b:z.ι×D.ι,(if r.2=b.2 then f.Q3 b.1 r.1 else 0)*(z.hom D).mat b p)=∑ b:w.ι×D.ι,(w.hom D).mat r b*(if b.2=p.2 then f.Q3 p.1 b.1 else 0)
  rw[Xb];conv_rhs=>rw[Xb]
  rw[X9];conv_rhs=>rw[X9]
  simp only[Q7.hom];rw[VS r.2]
  swap
  ·intro y _ v;exact VT fun x _=>by rw[X1 (q4 v),X2]
  swap
  ·intro j;exact (j (VQ _)).elim
  symm;rw[VS p.2]
  swap
  ·intro y _ v;exact VT fun x _=>by rw[X1 v,Xe]
  swap
  ·intro j;exact (j (VQ _)).elim
  simp only[↓reduceIte,ze,jQ,Xy];congr 1
  ·rw[VS p.1,VS r.1]
   ·simp[XQ]
   ·intro x _ v;rw[X1 (q4 v),X2]
   ·intro j;exact (j (VQ _)).elim
   ·intro x _ v;rw[X1 v,Xe]
   ·intro j;exact (j (VQ _)).elim
  ·by_cases h2:r.2=p.2
   ·simp only[h2,↓reduceIte]
    have hL:(∑ x:w.ι,Q8 (D.deg p.2-w.deg x)•w.mat x r.1*f.Q3 p.1 x)=Q8 (D.deg p.2-z.deg p.1)•∑ x:w.ι,f.Q3 p.1 x*w.mat x r.1:=by
     rw[Xa]
     refine VR rfl fun x _=>?_
     by_cases a:w.deg x=z.deg p.1
     ·rw[a,VX,VX];ring
     ·rw[f.QW p.1 x a,Xe,X2,X8]
    have hR:(∑ x:z.ι,f.Q3 x r.1*(Q8 (D.deg p.2-z.deg p.1)•z.mat p.1 x))=Q8 (D.deg p.2-z.deg p.1)•∑ x:z.ι,z.mat p.1 x*f.Q3 x r.1:=by
     rw[Xa]
     refine VR rfl fun x _=>by simp only[VX];ring
    rw[hL,hR,f.comm]
   ·simp only[h2,↓reduceIte,Xe,X2,X5]
lemma Q0.homPost_id (S D:Q7 A):Q0.Q9 S (Q0.id D)=Q0.id (S.hom D):=by
 apply Q0.ext;intro q p
 by_cases h:q=p
 ·subst h;simp[Q0.Q9,Q0.id]
 ·simp only[Q0.Q9,Q0.id,X1 h];split_ifs with h1 h2
  ·exact (h (Xr h1 h2)).elim
  ·rfl
  ·rfl
lemma Q0.homPre_id (S D:Q7 A):Q0.Qi (Q0.id S) D=Q0.id (S.hom D):=by
 apply Q0.ext;intro q p
 by_cases h:q=p
 ·subst h;simp[Q0.Qi,Q0.id]
 ·simp only[Q0.Qi,Q0.id,X1 h];split_ifs with h1 h2
  ·exact (h (Xr h2.symm h1)).elim
  ·rfl
  ·rfl
lemma Q0.homPost_comp (S:Q7 A) {j z w:Q7 A} (g:Q0 z w) (f:Q0 j z):Q0.Q9 S (g.comp f)=(Q0.Q9 S g).comp (Q0.Q9 S f):=by
 apply Q0.ext;intro q p;change (if q.1=p.1 then ∑ y:z.ι,g.Q3 q.2 y*f.Q3 y p.2 else 0)=∑ b:S.ι×z.ι,(if q.1=b.1 then g.Q3 q.2 b.2 else 0)*(if b.1=p.1 then f.Q3 b.2 p.2 else 0);rw[Xb]
 by_cases h1:q.1=p.1
 ·rw[Xc h1,VS p.1]
  ·simp only[h1,↓reduceIte]
  ·intro x _ a;exact VT fun y _=>by rw[X1 a,Xe]
  ·intro v;exact (v (VQ _)).elim
 ·rw[X1 h1];symm
  refine VT fun x _=>VT fun y _=>?_
  by_cases h:x=p.1
  ·rw[X1 (by rw[h];exact h1),X2]
  ·rw[X1 h,Xe]
lemma Q0.homPre_comp {j z w:Q7 A} (g:Q0 z w) (f:Q0 j z) (D:Q7 A):Q0.Qi (g.comp f) D=(Q0.Qi f D).comp (Q0.Qi g D):=by
 apply Q0.ext;intro q p;change (if q.2=p.2 then ∑ x:z.ι,g.Q3 p.1 x*f.Q3 x q.1 else 0)=∑ b:z.ι×D.ι,(if q.2=b.2 then f.Q3 b.1 q.1 else 0)*(if b.2=p.2 then g.Q3 p.1 b.1 else 0);rw[Xb,X9]
 by_cases h2:q.2=p.2
 ·rw[Xc h2,VS p.2]
  ·simp only[h2,↓reduceIte];exact VR rfl fun x _=>XQ _ _
  ·intro y _ a;exact VT fun x _=>by rw[X1 a,Xe]
  ·intro v;exact (v (VQ _)).elim
 ·rw[X1 h2];symm
  refine VT fun y _=>VT fun x _=>?_
  by_cases h:y=p.2
  ·rw[X1 (by rw[h];exact h2),X2]
  ·rw[X1 h,Xe]
lemma Q0.homPost_comm_homPre {v j c a:Q7 A} (f:Q0 v j) (g:Q0 c a):(Q0.Q9 v g).comp (Q0.Qi f c)=(Q0.Qi f a).comp (Q0.Q9 j g):=by
 apply Q0.ext;intro q p;change (∑ b:v.ι×c.ι,(if q.1=b.1 then g.Q3 q.2 b.2 else 0)*(if b.2=p.2 then f.Q3 p.1 b.1 else 0))=∑ b:j.ι×a.ι,(if q.2=b.2 then f.Q3 b.1 q.1 else 0)*(if b.1=p.1 then g.Q3 b.2 p.2 else 0)
 rw[Xb];conv_rhs=>rw[Xb]
 rw[VS q.1]
 swap
 ·intro x _ w;exact VT fun y _=>by rw[X1 (q4 w),X2]
 swap
 ·intro z;exact (z (VQ _)).elim
 rw[VS p.2]
 swap
 ·intro y _ w;rw[X1 w,Xe]
 swap
 ·intro z;exact (z (VQ _)).elim
 symm;rw[VS p.1]
 swap
 ·intro x _ w;exact VT fun y _=>by rw[X1 w,Xe]
 swap
 ·intro z;exact (z (VQ _)).elim
 rw[VS q.2]
 ·simp[XQ]
 ·intro y _ w;rw[X1 (q4 w),X2]
 ·intro z;exact (z (VQ _)).elim
def Zx.Q9 (S:Q7 A) {w z:Q7 A} {e d:Q0 w z} (H:Zx e d):Zx (Q0.Q9 S e) (Q0.Q9 S d) where
 Jg q p:=if q.1=p.1 then H.Jg q.2 p.2 else 0
 QW q p h:=by
  split_ifs with h1
  ·exact H.QW q.2 p.2 (by simp only[Q7.hom] at h;rw[h1] at h;omega)
  ·rfl
 homotopy q p:=by
  change (if q.1=p.1 then e.Q3 q.2 p.2 else 0)-(if q.1=p.1 then d.Q3 q.2 p.2 else 0)=(∑ c:S.ι×z.ι,(S.hom z).mat q c*(if c.1=p.1 then H.Jg c.2 p.2 else 0))+(∑ c:S.ι×w.ι,(if q.1=c.1 then H.Jg q.2 c.2 else 0)*(S.hom w).mat c p)
  rw[Xb];conv_rhs=>arg 2;rw[Xb]
  simp only[Q7.hom]
  have h1:(∑ x:S.ι,∑ y:z.ι,((if q.1=x then z.mat q.2 y else 0)-if q.2=y then Q8 (z.deg y-S.deg x)•S.mat x q.1 else 0)*(if x=p.1 then H.Jg y p.2 else 0))=(if q.1=p.1 then ∑ y:z.ι,z.mat q.2 y*H.Jg y p.2 else 0)-Q8 (z.deg q.2-S.deg p.1)•(S.mat p.1 q.1*H.Jg q.2 p.2):=by
   rw[VS p.1]
   swap
   ·intro x _ a;exact VT fun y _=>by rw[X1 a,Xe]
   swap
   ·intro v;exact (v (VQ _)).elim
   simp only[↓reduceIte,jQ,Xy];congr 1
   ·by_cases b:q.1=p.1 <;> simp[b]
   ·rw[VS q.2]
    ·simp[VX,XO]
    ·intro y _ a;rw[X1 (q4 a),X2]
    ·intro v;exact (v (VQ _)).elim
  have h2:(∑ x:S.ι,∑ y:w.ι,(if q.1=x then H.Jg q.2 y else 0)*((if x=p.1 then w.mat y p.2 else 0)-if y=p.2 then Q8 (w.deg p.2-S.deg p.1)•S.mat p.1 x else 0))=(if q.1=p.1 then ∑ y:w.ι,H.Jg q.2 y*w.mat y p.2 else 0)-Q8 (w.deg p.2-S.deg p.1)•(S.mat p.1 q.1*H.Jg q.2 p.2):=by
   rw[VS q.1]
   swap
   ·intro x _ a;exact VT fun y _=>by rw[X1 (q4 a),X2]
   swap
   ·intro v;exact (v (VQ _)).elim
   simp only[↓reduceIte,ze,Xy];congr 1
   ·by_cases b:q.1=p.1 <;> simp[b]
   ·rw[VS p.2]
    ·simp only[↓reduceIte,VX];ring
    ·intro y _ a;rw[X1 a,Xe]
    ·intro v;exact (v (VQ _)).elim
  rw[h1,h2]
  have j:Q8 (z.deg q.2-S.deg p.1)•(S.mat p.1 q.1*H.Jg q.2 p.2)+Q8 (w.deg p.2-S.deg p.1)•(S.mat p.1 q.1*H.Jg q.2 p.2)=0:=by
   rw[<-qY]
   by_cases hd:z.deg q.2+1=w.deg p.2
   ·rw[show w.deg p.2-S.deg p.1=(z.deg q.2-S.deg p.1)+1 by omega,
     jU (Q8 (z.deg q.2-S.deg p.1)),Ye,j4]
   ·rw[H.QW q.2 p.2 hd,Xe,X8]
  by_cases b:q.1=p.1
  ·simp only[b,↓reduceIte,H.homotopy q.2 p.2] at j ⊢;linear_combination j
  ·simp only[b,↓reduceIte,q9];linear_combination j
def Zx.Qi {w z:Q7 A} {f e:Q0 w z} (H:Zx f e) (D:Q7 A):Zx (Q0.Qi f D) (Q0.Qi e D) where
 Jg q p:=if q.2=p.2 then Q8 (D.deg p.2-z.deg p.1)•H.Jg p.1 q.1 else 0
 QW q p h:=by
  split_ifs with h2
  ·rw[H.QW p.1 q.1 (by simp only[Q7.hom] at h;rw[h2] at h;omega),X8]
  ·rfl
 homotopy q p:=by
  change (if q.2=p.2 then f.Q3 p.1 q.1 else 0)-(if q.2=p.2 then e.Q3 p.1 q.1 else 0)=(∑ c:w.ι×D.ι,(w.hom D).mat q c*(if c.2=p.2 then Q8 (D.deg p.2-z.deg p.1)•H.Jg p.1 c.1 else 0))+(∑ c:z.ι×D.ι,(if q.2=c.2 then Q8 (D.deg c.2-z.deg c.1)•H.Jg c.1 q.1 else 0)*(z.hom D).mat c p);rw[Xb,X9]
  conv_rhs=>arg 2;rw[Xb,X9]
  simp only[Q7.hom]
  have h1:(∑ y:D.ι,∑ x:w.ι,((if q.1=x then D.mat q.2 y else 0)-if q.2=y then Q8 (D.deg y-w.deg x)•w.mat x q.1 else 0)*(if y=p.2 then Q8 (D.deg p.2-z.deg p.1)•H.Jg p.1 x else 0))=Q8 (D.deg p.2-z.deg p.1)•(D.mat q.2 p.2*H.Jg p.1 q.1)+(if q.2=p.2 then ∑ x:w.ι,H.Jg p.1 x*w.mat x q.1 else 0):=by
   rw[VS p.2]
   swap
   ·intro y _ d;exact VT fun x _=>by rw[X1 d,Xe]
   swap
   ·intro b;exact (b (VQ _)).elim
   simp only[↓reduceIte,jQ,Xy]
   have ha:(∑ x:w.ι,(if q.1=x then D.mat q.2 p.2 else 0)*(Q8 (D.deg p.2-z.deg p.1)•H.Jg p.1 x))=Q8 (D.deg p.2-z.deg p.1)•(D.mat q.2 p.2*H.Jg p.1 q.1):=by
    rw[VS q.1]
    ·simp[VX,mul_left_comm]
    ·intro x _ d;rw[X1 (q4 d),X2]
    ·intro b;exact (b (VQ _)).elim
   have hb:(∑ x:w.ι,(if q.2=p.2 then Q8 (D.deg p.2-w.deg x)•w.mat x q.1 else 0)*(Q8 (D.deg p.2-z.deg p.1)•H.Jg p.1 x))=-(if q.2=p.2 then ∑ x:w.ι,H.Jg p.1 x*w.mat x q.1 else 0):=by
    by_cases v:q.2=p.2
    ·simp only[v,↓reduceIte,<-q5]
     refine VR rfl fun x _=>?_
     by_cases hd:z.deg p.1+1=w.deg x
     ·have a:Q8 (D.deg p.2-w.deg x)*Q8 (D.deg p.2-z.deg p.1)=-1:=by
       rw[<-Zs,show D.deg p.2-w.deg x+(D.deg p.2-z.deg p.1)=2*(D.deg p.2-z.deg p.1)-1 by omega,V1,Yw,Y7,XR]
      simp only[VX]
      calc algebraMap VP A (Q8 (D.deg p.2-w.deg x))*w.mat x q.1 *
            (algebraMap VP A (Q8 (D.deg p.2-z.deg p.1))*H.Jg p.1 x)
          = algebraMap VP A (Q8 (D.deg p.2-w.deg x)*Q8 (D.deg p.2-z.deg p.1)) *
              (H.Jg p.1 x*w.mat x q.1):=by rw[XI];ring
        _=-(H.Jg p.1 x*w.mat x q.1):=by rw[a,qT,qE];ring
     ·rw[H.QW p.1 x hd,X8,Xe,X2,jL]
    ·simp[v]
   rw[ha,hb,sub_neg_eq_add]
  have h2:(∑ y:D.ι,∑ x:z.ι,(if q.2=y then Q8 (D.deg y-z.deg x)•H.Jg x q.1 else 0)*((if x=p.1 then D.mat y p.2 else 0)-if y=p.2 then Q8 (D.deg p.2-z.deg p.1)•z.mat p.1 x else 0))=Q8 (D.deg q.2-z.deg p.1)•(D.mat q.2 p.2*H.Jg p.1 q.1)+(if q.2=p.2 then ∑ x:z.ι,z.mat p.1 x*H.Jg x q.1 else 0):=by
   rw[VS q.2]
   swap
   ·intro y _ d;exact VT fun x _=>by rw[X1 (q4 d),X2]
   swap
   ·intro b;exact (b (VQ _)).elim
   simp only[↓reduceIte,ze,Xy]
   have ha:(∑ x:z.ι,(Q8 (D.deg q.2-z.deg x)•H.Jg x q.1)*(if x=p.1 then D.mat q.2 p.2 else 0))=Q8 (D.deg q.2-z.deg p.1)•(D.mat q.2 p.2*H.Jg p.1 q.1):=by
    rw[VS p.1]
    ·simp only[↓reduceIte,VX];ring
    ·intro x _ d;rw[X1 d,Xe]
    ·intro b;exact (b (VQ _)).elim
   have hb:(∑ x:z.ι,(Q8 (D.deg q.2-z.deg x)•H.Jg x q.1)*(if q.2=p.2 then Q8 (D.deg p.2-z.deg p.1)•z.mat p.1 x else 0))=-(if q.2=p.2 then ∑ x:z.ι,z.mat p.1 x*H.Jg x q.1 else 0):=by
    by_cases v:q.2=p.2
    ·simp only[v,↓reduceIte,<-q5]
     refine VR rfl fun x _=>?_
     by_cases hd:z.deg x+1=z.deg p.1
     ·have a:Q8 (D.deg p.2-z.deg x)*Q8 (D.deg p.2-z.deg p.1)=-1:=by
       rw[<-Zs,show D.deg p.2-z.deg x+(D.deg p.2-z.deg p.1)=2*(D.deg p.2-z.deg p.1)+1 by omega,Zs,Yw,Y7,XR]
      simp only[VX]
      calc algebraMap VP A (Q8 (D.deg p.2-z.deg x))*H.Jg x q.1 *
            (algebraMap VP A (Q8 (D.deg p.2-z.deg p.1))*z.mat p.1 x)
          = algebraMap VP A (Q8 (D.deg p.2-z.deg x)*Q8 (D.deg p.2-z.deg p.1)) *
              (z.mat p.1 x*H.Jg x q.1):=by rw[XI];ring
        _=-(z.mat p.1 x*H.Jg x q.1):=by rw[a,qT,qE];ring
     ·rw[z.shape p.1 x hd,X8,Xe,X2,jL]
    ·simp[v]
   rw[ha,hb,sub_neg_eq_add]
  rw[h1,h2]
  have j:Q8 (D.deg p.2-z.deg p.1)•(D.mat q.2 p.2*H.Jg p.1 q.1)+Q8 (D.deg q.2-z.deg p.1)•(D.mat q.2 p.2*H.Jg p.1 q.1)=0:=by
   rw[<-qY]
   by_cases hd:D.deg p.2+1=D.deg q.2
   ·rw[show D.deg q.2-z.deg p.1=(D.deg p.2-z.deg p.1)+1 by omega,
     jU (Q8 (D.deg p.2-z.deg p.1)),Ye,j4]
   ·rw[D.shape q.2 p.2 hd,X2,X8]
  by_cases v:q.2=p.2
  ·simp only[v,↓reduceIte,H.homotopy p.1 q.1] at j ⊢;linear_combination -j
  ·simp only[v,↓reduceIte,q9];linear_combination -j
def Qc (S:Q7 A) (z:ℕ) (D:Q7 A) (q:ℕ):Q0 ((S.O z).hom (D.O q)) ((S.O z).hom (D.O q)):=(Q0.Q9 (S.O z) (W D q)).comp
  (Q0.Qi (W S z) (D.O q))
lemma Zw (S:Q7 A) (z:ℕ) (D:Q7 A) (q:ℕ):(Qc S z D q).comp (Qc S z D q)=Qc S z D q:=by
 simp only[Qc]
 calc ((Q0.Q9 _ _).comp (Q0.Qi _ _)).comp ((Q0.Q9 _ _).comp (Q0.Qi _ _))
     = (Q0.Q9 _ _).comp ((Q0.Qi _ _).comp ((Q0.Q9 _ _).comp (Q0.Qi _ _))):=
       Q0.comp_assoc _ _ _
   _=(Q0.Q9 _ _).comp (((Q0.Qi _ _).comp (Q0.Q9 _ _)).comp (Q0.Qi _ _)):=by
       rw[Q0.comp_assoc]
   _=(Q0.Q9 _ _).comp (((Q0.Q9 _ _).comp (Q0.Qi _ _)).comp (Q0.Qi _ _)):=by
       rw[<-Q0.homPost_comm_homPre]
   _=((Q0.Q9 _ _).comp (Q0.Q9 _ _)).comp ((Q0.Qi _ _).comp (Q0.Qi _ _)):=by
       rw[Q0.comp_assoc (Q0.Q9 _ _),<-Q0.comp_assoc (Q0.Q9 _ _)]
   _=(Q0.Q9 _ ((W D q).comp (W D q))).comp
         (Q0.Qi ((W S z).comp (W S z)) _):=by
       rw[<-Q0.homPost_comp,<-Q0.homPre_comp]
   _=(Q0.Q9 _ (W D q)).comp (Q0.Qi (W S z) _):=by
       rw[QZ,QZ]
def Zh (S:Q7 A) (z:ℕ) (D:Q7 A) (q:ℕ):Zt:=QA ((S.O z).hom (D.O q)) (Qc S z D q)
lemma Wk (S:Q7 A) (z:ℕ) {j w:Q7 A} (q:ℕ) (f:Q0 j w):(Qc S z w q).comp (Q0.Q9 (S.O z) (Q1 q f))=(Q0.Q9 (S.O z) (Q1 q f)).comp (Qc S z j q):=by
 simp only[Qc]
 calc ((Q0.Q9 _ _).comp (Q0.Qi _ _)).comp (Q0.Q9 _ _)
     = (Q0.Q9 _ _).comp ((Q0.Qi _ _).comp (Q0.Q9 _ _)):=Q0.comp_assoc _ _ _
   _=(Q0.Q9 _ _).comp ((Q0.Q9 _ _).comp (Q0.Qi _ _)):=by
       rw[<-Q0.homPost_comm_homPre]
   _=((Q0.Q9 _ _).comp (Q0.Q9 _ _)).comp (Q0.Qi _ _):=(Q0.comp_assoc _ _ _).symm
   _=(Q0.Q9 _ ((W w q).comp (Q1 q f))).comp (Q0.Qi _ _):=by
       rw[<-Q0.homPost_comp]
   _=(Q0.Q9 _ ((Q1 q f).comp (W j q))).comp (Q0.Qi _ _):=by
       rw[Z8]
   _=((Q0.Q9 _ _).comp (Q0.Q9 _ _)).comp (Q0.Qi _ _):=by
       rw[Q0.homPost_comp]
   _=(Q0.Q9 _ _).comp ((Q0.Q9 _ _).comp (Q0.Qi _ _)):=Q0.comp_assoc _ _ _
lemma Wr {j w:Q7 A} (z:ℕ) (f:Q0 j w) (D:Q7 A) (q:ℕ):(Qc j z D q).comp (Q0.Qi (Q1 z f) (D.O q))=(Q0.Qi (Q1 z f) (D.O q)).comp (Qc w z D q):=by simp only[Qc,Q0.comp_assoc];rw[<-Q0.homPre_comp,<-Z8,Q0.homPre_comp,<-Q0.comp_assoc (Q0.Q9 _ _),Q0.homPost_comm_homPre,Q0.comp_assoc]
def YZ (S:Q7 A) (z:ℕ) {j w:Q7 A} (q:ℕ) (f:Q0 j w):Qj (Zh S z j q) (Zh S z w q):=ZI (Q0.Q9 (S.O z) (Q1 q f)) (Wk S z q f)
def Ww {j w:Q7 A} (z:ℕ) (f:Q0 j w) (D:Q7 A) (q:ℕ):Qj (Zh w z D q) (Zh j z D q):=ZI (Q0.Qi (Q1 z f) (D.O q)) (Wr z f D q)
lemma We (S:Q7 A) (z:ℕ) {j w:Q7 A} (q:ℕ) (e:Je j w):(YZ S z q e.toMap).ZR:=by
 let v:Je ((S.O z).hom (j.O q)) ((S.O z).hom (w.O q)):=
  {toMap:=Q0.Q9 (S.O z) (Q1 q e.toMap)
   invMap:=Q0.Q9 (S.O z) (Q1 q e.invMap)
   leftH:=by rw[<-Q0.homPost_comp,<-Q0.homPost_id,<-Jo,<-Wf];exact Zx.Q9 _ (JO q (e.invMap.comp e.toMap) (Q0.id j) e.leftH)
   rightH:=by
    rw[<-Q0.homPost_comp,<-Q0.homPost_id,<-Jo,<-Wf]
    exact Zx.Q9 _ (JO q (e.toMap.comp e.invMap) (Q0.id w) e.rightH) }
 exact Jm (Zw S z j q) (Zw S z w q)
  v (Wk S z q e.toMap) (Wk S z q e.invMap)
lemma Zz {j w:Q7 A} (q:ℕ) (e:Je j w) (D:Q7 A) (z:ℕ):(Ww q e.toMap D z).ZR:=by
 let v:Je ((w.O q).hom (D.O z)) ((j.O q).hom (D.O z)):=
  {toMap:=Q0.Qi (Q1 q e.toMap) (D.O z)
   invMap:=Q0.Qi (Q1 q e.invMap) (D.O z)
   leftH:=by rw[<-Q0.homPre_comp,<-Q0.homPre_id,<-Jo,<-Wf];exact Zx.Qi (JO q (e.toMap.comp e.invMap) (Q0.id w) e.rightH) _
   rightH:=by
    rw[<-Q0.homPre_comp,<-Q0.homPre_id,<-Jo,<-Wf]
    exact Zx.Qi (JO q (e.invMap.comp e.toMap) (Q0.id j) e.leftH) _ }
 exact Jm (Zw w q D z) (Zw j q D z)
  v (Wr q e.toMap D z) (Wr q e.invMap D z)
def Z0 (r:ℕ) {q z:Q7 A} (w:Q0 (q.tensor q) z):Q0 ((q.O r).tensor (q.O r)) (z.O r):=(Q1 r w).comp (V6 r q q)
def adjGMap (r:ℕ) {z d:Q7 A} (e:Q0 (z.tensor z) d):Q0 (z.O r) ((z.O r).hom (d.O r)) where
 Q3 q x₁:=(Z0 r e).Q3 q.2 (x₁,q.1)
 QW q x₁ h:=(Z0 r e).QW q.2 (x₁,q.1) (by
  simp only[Q7.tensor,Q7.hom] at h ⊢;omega)
 comm q x₁:=by
  let X:=z.O r;let Y:=d.O r;let v:=Z0 r e;have a:=v.comm q.2 (x₁,q.1);change (∑ b:X.ι×X.ι,v.Q3 q.2 b*(X.tensor X).mat b (x₁,q.1))=∑ y':Y.ι,Y.mat q.2 y'*v.Q3 y' (x₁,q.1) at a;rw[Xb] at a;simp only[Q7.tensor,jk,Xf] at a
  have h1:(∑ x:X.ι,∑ y:X.ι,v.Q3 q.2 (x,y)*if y=q.1 then X.mat x x₁ else 0)=∑ x:X.ι,v.Q3 q.2 (x,q.1)*X.mat x x₁:=by
   refine VR rfl fun x _=>?_
   rw[VS q.1]
   ·simp
   ·intro y _ j;rw[X1 j,Xe]
   ·intro w;exact (w (VQ _)).elim
  have h2:(∑ x:X.ι,∑ y:X.ι,v.Q3 q.2 (x,y)*if x=x₁ then Q8 (X.deg x₁)•X.mat y q.1 else 0)=∑ y:X.ι,Q8 (Y.deg q.2-X.deg y)•X.mat y q.1*v.Q3 q.2 (x₁,y):=by
   rw[VS x₁]
   swap
   ·intro x _ j;exact VT fun y _=>by rw[X1 j,Xe]
   swap
   ·intro w;exact (w (VQ _)).elim
   refine VR rfl fun y _=>?_
   rw[Xc rfl]
   by_cases hd:X.deg x₁+X.deg y=Y.deg q.2
   ·rw[show Y.deg q.2-X.deg y=X.deg x₁ by omega];simp only[VX];ring
   ·rw[v.QW q.2 (x₁,y) hd,X2,Xe]
  rw[h1,h2] at a;change (∑ b:X.ι,v.Q3 q.2 (b,q.1)*X.mat b x₁)=∑ c:X.ι×Y.ι,(X.hom Y).mat q c*v.Q3 c.2 (x₁,c.1);rw[Xb];simp only[Q7.hom,jQ,Xy]
  have g:(∑ x:X.ι,∑ y:Y.ι,(if q.1=x then Y.mat q.2 y else 0)*v.Q3 y (x₁,x))=∑ y:Y.ι,Y.mat q.2 y*v.Q3 y (x₁,q.1):=by
   rw[VS q.1]
   ·simp
   ·intro x _ j;exact VT fun y _=>by rw[X1 (q4 j),X2]
   ·intro w;exact (w (VQ _)).elim
  have f:(∑ x:X.ι,∑ y:Y.ι,(if q.2=y then Q8 (Y.deg y-X.deg x)•X.mat x q.1 else 0)*v.Q3 y (x₁,x))=∑ x:X.ι,Q8 (Y.deg q.2-X.deg x)•X.mat x q.1*v.Q3 q.2 (x₁,x):=by
   refine VR rfl fun x _=>?_
   rw[VS q.2]
   ·simp
   ·intro y _ j;rw[X1 (q4 j),X2]
   ·intro w;exact (w (VQ _)).elim
  rw[g,f];exact eq_sub_of_add_eq a
lemma JG (r:ℕ) {q j:Q7 A} (c:Q0 (q.tensor q) j) (y:Fin r->j.ι) (w z:Fin r->q.ι):(Z0 r c).Q3 y (w,z)=Qt w z•∏ k:Fin r,c.Q3 (y k) (w k,z k):=by
 simp only[Z0,Q0.comp,Q1,V6];let p0:((q.tensor q).O r).ι:=fun k=>(w k,z k);rw[VS p0]
 ·rw[Xc rfl,VX,XQ]
 ·intro b _ a;rw[X1 a,Xe]
 ·intro v;exact (v (VQ _)).elim
lemma Us (r:ℕ) {w j:Q7 A} (f:Q0 (w.tensor w) j) (b:VJ (Fin r)) (y:Fin r->j.ι) (z q:Fin r->w.ι):(V (C:=w) b z*V (C:=w) b q)•(Z0 r f).Q3 (y∘b.symm) (z∘b.symm,q∘b.symm)=V (C:=j) b y•(Z0 r f).Q3 y (z,q):=by
 rw[JG,JG,Xl,Xl,UL b z q]
 have d:(∏ k:Fin r,f.Q3 ((y∘b.symm) k) ((z∘b.symm) k,(q∘b.symm) k))=∏ k:Fin r,f.Q3 (y k) (z k,q k):=by
  rw[<-Equiv.prod_comp b]
  refine Xj rfl fun k _=>by simp[Function.comp_apply]
 rw[d]
 by_cases a:∀ k:Fin r,w.deg (z k)+w.deg (q k)=j.deg (y k)
 ·have c:V (C:=w.tensor w) b (fun k=>(z k,q k))=V (C:=j) b y:=by
   simp only[V,Q7.tensor]
   refine Xj rfl fun p _=>by simp only[a p.1,a p.2]
  rw[c,XQ]
 ·push Not at a
  obtain ⟨v,e⟩:=a;have h0:∏ k:Fin r,f.Q3 (y k) (z k,q k)=0:=XF (VQ v) (f.QW (y v) (z v,q v) e);rw[h0,X8,X8]
def adjDivGMap (r:ℕ) {q z:Q7 A} (w:Q0 (q.tensor q) z):Q0 (q.O r) ((q.O r).hom (z.O r)):=(Qc q r z r).comp (adjGMap r w)
lemma WM (r:ℕ) {j v:Q7 A} (f:Q0 (j.tensor j) v):(Qc j r v r).comp (adjGMap r f)=(Q0.Q9 (j.O r) (W v r)).comp ((adjGMap r f).comp (W j r)):=by
 apply Q0.ext;intro q a
 have h1:∀(q:(j.O r).ι×(v.O r).ι) (a:(j.O r).ι),((Qc j r v r).comp (adjGMap r f)).Q3 q a=(((factorial r:VP)⁻¹)*((factorial r:VP)⁻¹))•∑ w:VJ (Fin r),∑ z:VJ (Fin r),(V (C:=v) w (q.2∘w)*V (C:=j) z (q.1∘z))•(Z0 r f).Q3 (q.2∘w) (a,q.1∘z):=by
  intro q a;simp only[Qc,adjGMap,Q0.comp,Q0.Q9,Q0.Qi]
  have Hb:∀ c:((j.O r).hom (v.O r)).ι,(∑ b:((j.O r).hom (v.O r)).ι,(if q.1=b.1 then (W v r).Q3 q.2 b.2 else 0)*(if b.2=c.2 then (W j r).Q3 c.1 b.1 else 0))=(W v r).Q3 q.2 c.2*(W j r).Q3 c.1 q.1:=by
   intro c;have h1:(∑ b:((j.O r).hom (v.O r)).ι,(if q.1=b.1 then (W v r).Q3 q.2 b.2 else 0)*(if b.2=c.2 then (W j r).Q3 c.1 b.1 else 0))=∑ x:(j.O r).ι,∑ y:(v.O r).ι,(if q.1=x then (W v r).Q3 q.2 y else 0)*(if y=c.2 then (W j r).Q3 c.1 x else 0):=Xb _;rw[h1,VS q.1]
   ·rw[VS c.2];simp
    ·intro y _ e;rw[X1 e,Xe]
    ·intro d;exact (d (VQ _)).elim
   ·intro x _ e;exact VT fun y _=>by rw[X1 (q4 e),X2]
   ·intro d;exact (d (VQ _)).elim
  simp_rw[Hb]
  have o:(∑ c:((j.O r).hom (v.O r)).ι,((W v r).Q3 q.2 c.2*(W j r).Q3 c.1 q.1)*(Z0 r f).Q3 c.2 (a,c.1))=∑ x:(j.O r).ι,∑ y:(v.O r).ι,((W v r).Q3 q.2 y*(W j r).Q3 x q.1)*(Z0 r f).Q3 y (a,x):=Xb _;rw[o];simp only[W]
  have H1:∀(x:(j.O r).ι),(∑ y:(v.O r).ι,((((factorial r:VP)⁻¹)•∑ w:VJ (Fin r),if q.2∘w=y then algebraMap VP A (V (C:=v) w y) else 0)*(((factorial r:VP)⁻¹)•∑ z:VJ (Fin r),if x∘z=q.1 then algebraMap VP A (V (C:=j) z q.1) else 0))*(Z0 r f).Q3 y (a,x))=(((factorial r:VP)⁻¹)*((factorial r:VP)⁻¹))•∑ w:VJ (Fin r),∑ z:VJ (Fin r),if x∘z=q.1 then (V (C:=v) w (q.2∘w)*V (C:=j) z q.1)•(Z0 r f).Q3 (q.2∘w) (a,x)
      else 0:=by
   intro x
   have Ha:(∑ y:(v.O r).ι,((((factorial r:VP)⁻¹)•∑ w:VJ (Fin r),if q.2∘w=y then algebraMap VP A (V (C:=v) w y) else 0)*(((factorial r:VP)⁻¹)•∑ z:VJ (Fin r),if x∘z=q.1 then algebraMap VP A (V (C:=j) z q.1) else 0))*(Z0 r f).Q3 y (a,x))=∑ w:VJ (Fin r),∑ y:(v.O r).ι,(((factorial r:VP)⁻¹)•if q.2∘w=y then algebraMap VP A (V (C:=v) w y) else 0)*((((factorial r:VP)⁻¹)•∑ z:VJ (Fin r),if x∘z=q.1 then algebraMap VP A (V (C:=j) z q.1) else 0)*(Z0 r f).Q3 y (a,x)):=by
    calc _=∑ y:(v.O r).ι,∑ w:VJ (Fin r),
          (((factorial r:VP)⁻¹)•if q.2∘w=y then algebraMap VP A (V (C:=v) w y) else 0) *
          ((((factorial r:VP)⁻¹)•∑ z:VJ (Fin r),
            if x∘z=q.1 then algebraMap VP A (V (C:=j) z q.1) else 0) *
           (Z0 r f).Q3 y (a,x)):=by
          refine VR rfl fun y _=>?_
          rw[Xa,Xk,Xk]
          exact VR rfl fun w _=>by ring
      _=_:=X9
   rw[Ha];conv_rhs=>rw[Xa]
   refine VR rfl fun w _=>?_
   let g:(v.O r).ι:=q.2∘w;rw[VS g]
   ·have H7:(((factorial r:VP)⁻¹)•if q.2∘w=g then algebraMap VP A (V (C:=v) w g) else 0)*((((factorial r:VP)⁻¹)•∑ z:VJ (Fin r),if x∘z=q.1 then algebraMap VP A (V (C:=j) z q.1) else 0)*(Z0 r f).Q3 g (a,x))=∑ z:VJ (Fin r),(((factorial r:VP)⁻¹)*((factorial r:VP)⁻¹))•if x∘z=q.1 then (V (C:=v) w (q.2∘w)*V (C:=j) z q.1)•(Z0 r f).Q3 (q.2∘w) (a,x)
        else 0:=by
     rw[Xc rfl,Xa,Xk,Xd]
     refine VR rfl fun z _=>?_
     split_ifs with h
     ·simp only[g,VX,XI];ring
     ·simp
    convert H7.trans Xa.symm
   ·intro y _ e
    by_cases h:q.2∘w=y
    ·exact (e h.symm).elim
    ·rw[X1 h,X8,X2]
   ·intro d;exact (d (VQ _)).elim
  simp_rw[H1,<-Xa]
  congr 1;rw[X9]
  refine VR rfl fun w _=>?_
  rw[X9];rw[<-q7 (Equiv.inv (VJ (Fin r)))]
  refine VR rfl fun z _=>?_
  let H5:(j.O r).ι:=q.1∘z;rw[VS H5]
  ·have m:H5∘↑(z⁻¹)=q.1:=by
    funext k;change q.1 (z (z.symm k))=q.1 k;rw[qk]
   have H8:V (C:=j) z⁻¹ q.1=V (C:=j) z (q.1∘z):=by
    have h:=Jc (C:=j) z⁻¹ z (q.1∘z);rw[inv_mul_cancel,Wa] at h;have hcomp':(q.1∘z)∘z.symm=q.1:=m;rw[hcomp'] at h
    have t:V (C:=j) z (q.1∘z)*V (C:=j) z (q.1∘z)=1:=by
     simp only[V,<-Xq]
     exact qc fun p _=>by split_ifs <;> [exact Zf _;exact XL 1]
    have H6:=VV (·*V (C:=j) z (q.1∘z)) h
    rw[XR,XO,t,XL] at H6;exact H6.symm
   simp only[jS];rw[Xc m,H8]
  ·intro x _ e;rw[X1];intro H9;apply e;funext k
   have:=X4 H9 (z k)
   change x (z.symm (z k))=q.1 (z k) at this
   rwa [XW] at this
  ·intro d;exact (d (VQ _)).elim
 have h2:∀(q:(j.O r).ι×(v.O r).ι) (a:(j.O r).ι),((Q0.Q9 (j.O r) (W v r)).comp ((adjGMap r f).comp (W j r))).Q3 q a=(((factorial r:VP)⁻¹)*((factorial r:VP)⁻¹))•∑ w:VJ (Fin r),∑ z:VJ (Fin r),(V (C:=v) w (q.2∘w)*V (C:=j) z a)•(Z0 r f).Q3 (q.2∘w) (a∘z.symm,q.1):=by
  intro q a;simp only[Q0.comp,Q0.Q9,adjGMap];have o:(∑ b:((j.O r).hom (v.O r)).ι,(if q.1=b.1 then (W v r).Q3 q.2 b.2 else 0)*(∑ x:(j.O r).ι,(Z0 r f).Q3 b.2 (x,b.1)*(W j r).Q3 x a))=∑ x:(j.O r).ι,∑ y:(v.O r).ι,(if q.1=x then (W v r).Q3 q.2 y else 0)*(∑ x':Fin r->j.ι,(Z0 r f).Q3 y (x',x)*(W j r).Q3 x' a):=Xb _;rw[o,VS q.1]
  swap
  ·intro x _ e;exact VT fun y _=>by rw[X1 (q4 e),X2]
  swap
  ·intro d;exact (d (VQ _)).elim
  simp only[↓reduceIte]
  have H4:∀ y:(v.O r).ι,(∑ x':Fin r->j.ι,(Z0 r f).Q3 y (x',q.1)*(W j r).Q3 x' a)=((factorial r:VP)⁻¹)•∑ z:VJ (Fin r),V (C:=j) z a•(Z0 r f).Q3 y (a∘z.symm,q.1):=by
   intro y;simp only[W,Xa,Xd];rw[X9]
   refine VR rfl fun z _=>?_
   rw[VS (a∘z.symm)]
   ·have m:(a∘z.symm)∘z=a:=by
     funext k;change a (z.symm (z k))=a k;rw[XW]
    rw[Xc m];simp only[VX];ring
   ·intro x _ e;rw[X1];simp;intro H9;apply e;funext k;have:=X4 H9 (z.symm k);change x (z (z.symm k))=a (z.symm k) at this
    rwa [qk] at this
   ·intro d;exact (d (VQ _)).elim
  simp_rw[H4]
  have H2:(∑ y:(v.O r).ι,(W v r).Q3 q.2 y*(((factorial r:VP)⁻¹)•∑ z:VJ (Fin r),V (C:=j) z a•(Z0 r f).Q3 y (a∘z.symm,q.1)))=∑ w:VJ (Fin r),∑ y:(v.O r).ι,(((factorial r:VP)⁻¹)•if q.2∘w=y then algebraMap VP A (V (C:=v) w y) else 0)*(((factorial r:VP)⁻¹)•∑ z:VJ (Fin r),V (C:=j) z a•(Z0 r f).Q3 y (a∘z.symm,q.1)):=(by simp only[W,Xa,Xk];exact X9);rw[H2,Xa]
  refine VR rfl fun w _=>?_
  let g:(v.O r).ι:=q.2∘w;rw[VS g]
  ·simp only[g,↓reduceIte,Xa,Xd]
   refine VR rfl fun z _=>by simp only[VX,XI];ring
  ·intro y _ e
   by_cases h:q.2∘w=y
   ·exact (e h.symm).elim
   ·rw[X1 h,X8,X2]
  ·intro d;exact (d (VQ _)).elim
 rw[h1 q a,h2 q a];congr 1
 rw[X9];conv_rhs=>rw[X9]
 refine VR rfl fun z _=>?_
 symm;rw[<-q7 (Equiv.mulRight z⁻¹)]
 refine VR rfl fun w _=>?_
 have H0:=Us r f z (q.2∘w) a (q.1∘z);have n:(q.2∘w)∘z.symm=q.2∘↑(w*z⁻¹):=(by funext k;rfl);have s:(q.1∘z)∘z.symm=q.1:=(by funext k;change q.1 (z (z.symm k))=q.1 k;rw[qk]);rw[n,s] at H0;have l:=Jc (C:=v) (w*z⁻¹) z (q.2∘w);rw[XO,inv_mul_cancel,XL,n] at l
 have t:∀(C:Q7 A) (τ:VJ (Fin r)) (u:Fin r->C.ι),V (C:=C) τ u*V (C:=C) τ u=1:=fun C τ u=>by
  simp only[V,<-Xq]
  exact qc fun p _=>by split_ifs <;> [exact Zf _;exact XL 1]
 have hmul_sign':V (C:=v) (w*z⁻¹) (q.2∘↑(w*z⁻¹))=V (C:=v) w (q.2∘w)*V (C:=v) z (q.2∘w):=by
  have h:=VV (·*V (C:=v) z (q.2∘w)) l
  rw[XO,t,XL] at h;exact h.symm
 dsimp only[Equiv.mulRight]
 calc (V (C:=v) (w*z⁻¹) (q.2∘↑(w*z⁻¹))*V (C:=j) z a) •
       (Z0 r f).Q3 (q.2∘↑(w*z⁻¹)) (a∘z.symm,q.1)
     = (V (C:=v) w (q.2∘w)*V (C:=v) z (q.2∘w) *
         V (C:=j) z (q.1∘z)) •
         ((V (C:=j) z a*V (C:=j) z (q.1∘z)) •
           (Z0 r f).Q3 (q.2∘↑(w*z⁻¹)) (a∘z.symm,q.1)):=by
       rw[hmul_sign',Xl];congr 1
       linear_combination (V (C:=v) w (q.2∘w)*V (C:=v) z (q.2∘w) *
         V (C:=j) z a)*(-(t j z (q.1∘z)))
   _=(V (C:=v) w (q.2∘w)*V (C:=v) z (q.2∘w) *
         V (C:=j) z (q.1∘z)) •
         (V (C:=v) z (q.2∘w)•(Z0 r f).Q3 (q.2∘w) (a,q.1∘z)):=by
       rw[H0]
   _=(V (C:=v) w (q.2∘w)*V (C:=j) z (q.1∘z)) •
         (Z0 r f).Q3 (q.2∘w) (a,q.1∘z):=by
       rw[Xl];congr 1
       linear_combination (V (C:=v) w (q.2∘w)*V (C:=j) z (q.1∘z)) *
         (t v z (q.2∘w))
lemma KJ (r:ℕ) {q z:Q7 A} (w:Q0 (q.tensor q) z):(Qc q r z r).comp (adjDivGMap r w)=(adjDivGMap r w).comp (W q r):=by
 have j:(Qc q r z r).comp (Q0.Q9 (q.O r) (W z r))=Qc q r z r:=by
  simp only[Qc]
  calc ((Q0.Q9 _ _).comp (Q0.Qi _ _)).comp (Q0.Q9 _ _)
      = (Q0.Q9 _ _).comp ((Q0.Qi _ _).comp (Q0.Q9 _ _)):=Q0.comp_assoc _ _ _
    _=(Q0.Q9 _ _).comp ((Q0.Q9 _ _).comp (Q0.Qi _ _)):=by
        rw[<-Q0.homPost_comm_homPre]
    _=((Q0.Q9 _ _).comp (Q0.Q9 _ _)).comp (Q0.Qi _ _):=(Q0.comp_assoc _ _ _).symm
    _=(Q0.Q9 _ ((W z r).comp (W z r))).comp (Q0.Qi _ _):=by
        rw[<-Q0.homPost_comp]
    _=(Q0.Q9 _ (W z r)).comp (Q0.Qi _ _):=by rw[QZ]
 simp only[adjDivGMap]
 calc (Qc q r z r).comp ((Qc q r z r).comp (adjGMap r w))
     = ((Qc q r z r).comp (Qc q r z r)).comp (adjGMap r w):=(Q0.comp_assoc _ _ _).symm
   _=(Qc q r z r).comp (adjGMap r w):=by rw[Zw]
   _=(Q0.Q9 _ (W z r)).comp ((adjGMap r w).comp (W q r)):=WM r w
   _=(Q0.Q9 _ (W z r)).comp (((adjGMap r w).comp (W q r)).comp (W q r)):=by
       rw[Q0.comp_assoc (adjGMap r w),QZ]
   _=((Q0.Q9 _ (W z r)).comp ((adjGMap r w).comp (W q r))).comp (W q r):=
       (Q0.comp_assoc _ _ _).symm
   _=((Qc q r z r).comp (adjGMap r w)).comp (W q r):=by
       rw[<-WM r w]
def JT (r:ℕ) {q z:Q7 A} (w:Q0 (q.tensor q) z):Qj (Zu q r) (Zh q r z r):=ZI (adjDivGMap r w) (KJ r w)
end GFreeRetracts
end
end M4a
end
section
namespace M4c
open M1 M3 M4a
section
open scoped Classical
section ConcreteComplexes
variable {A:Type} [VO A][Algebra VP A]
def Qd (a:ℕ) {b:ℕ} (u:Fin (b+1)->A):Q7 A where
 ι:=Fin (a*b+b-1) ⊕ Fin (a*b+1)
 deg:=Sum.elim (fun _=>(-1:ℤ)) (fun _=>(0:ℤ))
 mat y x:=match y,x with
  | Sum.inr k,Sum.inl m=>Qw a u m k
  | _,_=>0
 shape y x h:=by cases y <;> cases x <;> simp at h ⊢
 d_sq z x:=by
  refine VT fun y _=>?_
  cases z <;> cases y <;> cases x <;> simp
def Qf {a b:ℕ} (ha:1<=a) (u:Fin (b+1)->A):Q7 A where
 ι:=(Fin (a*b+b-1) ⊕ Fin (a*b+1)) ⊕ Unit
 deg:=Sum.elim (Sum.elim (fun _=>(-1:ℤ)) (fun _=>(0:ℤ))) (fun _=>(1:ℤ))
 mat y x:=match y,x with
  | Sum.inl (Sum.inr k),Sum.inl (Sum.inl m)=>Qw a u m k
  | Sum.inr (),Sum.inl (Sum.inr k)=>Qo a u k
  | _,_=>0
 shape y x h:=by
  rcases y with (y|⟨⟩) <;> rcases x with (x|⟨⟩)
  ·cases y <;> cases x <;> simp at h ⊢
  ·cases y <;> simp at h ⊢
  ·cases x <;> simp at h ⊢
  ·simp at h ⊢
 d_sq z x:=by
  rcases z with (z|⟨⟩) <;> rcases x with (x|⟨⟩)
  ·refine VT fun y _=>?_
   rcases y with (y|⟨⟩)
   ·cases z <;> cases y <;> cases x <;> simp
   ·cases z <;> cases x <;> simp
  ·refine VT fun y _=>?_
   rcases y with (y|⟨⟩)
   ·cases z <;> cases y <;> simp
   ·cases z <;> simp
  ·cases x with
   | inl m=>
    rw[qI,qI];simp only[X5,XK,Xo,Xe];have hm:=X4 (YC ha u) m;simp only[Uz,LinearMap.coe_mk,AddHom.coe_mk,qr] at hm
    calc ∑ k:Fin (a*b+1),Qo a u k*Qw a u m k
        = ∑ k:Fin (a*b+1),Qw a u m k*Qo a u k:=
          VR rfl fun k _=>XQ _ _
      _=0:=hm
   | inr k=>
    refine VT fun y _=>?_
    rcases y with (y|⟨⟩)
    ·cases y <;> simp
    ·simp
  ·refine VT fun y _=>?_
   rcases y with (y|⟨⟩)
   ·cases y <;> simp
   ·simp
lemma Ju {M:Type*} [AddCommMonoid M] (a:ℕ) {b:ℕ} (u:Fin (b+1)->A) (f:(Qd a u).ι->M):(∑ x:(Qd a u).ι,f x)=(∑ m:Fin (a*b+b-1),f (Sum.inl m))+∑ k:Fin (a*b+1),f (Sum.inr k):=qI f
lemma WI {M:Type*} [AddCommMonoid M] {a b:ℕ} (ha:1<=a) (u:Fin (b+1)->A) (f:(Qf ha u).ι->M):(∑ x:(Qf ha u).ι,f x)=((∑ m:Fin (a*b+b-1),f (Sum.inl (Sum.inl m)))+(∑ k:Fin (a*b+1),f (Sum.inl (Sum.inr k))))+f (Sum.inr ()):=by
 let g:(Fin (a*b+b-1) ⊕ Fin (a*b+1)) ⊕ Unit->M:=f;have h1:(∑ x:(Fin (a*b+b-1) ⊕ Fin (a*b+1)) ⊕ Unit,g x)=((∑ m:Fin (a*b+b-1),g (Sum.inl (Sum.inl m)))+(∑ k:Fin (a*b+1),g (Sum.inl (Sum.inr k))))+g (Sum.inr ()):=(by rw[qI,qI,w1 (fun x:Unit=>g (Sum.inr x))]);exact h1
def Qz {a b:ℕ} (ha:1<=a) (u:Fin (b+1)->A) (y:(Qf ha u).ι) (p₁ p₂:(Qd a u).ι):A:=
 match y,p₁,p₂ with
 | Sum.inl (Sum.inl m),Sum.inl m₁,Sum.inr k₂=>if m=m₁ then Qo a u k₂ else 0
 | Sum.inl (Sum.inl m),Sum.inr k₁,Sum.inl m₂=>if m=m₂ then -Qo a u k₁ else 0
 | Sum.inl (Sum.inr k),Sum.inr k₁,Sum.inr k₂=>(if k=k₁ then Qo a u k₂ else 0)-(if k=k₂ then Qo a u k₁ else 0)
 | _,_,_=>0
def ZM {a b:ℕ} (ha:1<=a) (u:Fin (b+1)->A):Q0 ((Qd a u).tensor (Qd a u)) (Qf ha u) where
 Q3 y p:=Qz ha u y p.1 p.2
 QW y p h:=by
  rcases y with (y|⟨⟩) <;> rcases p with ⟨p₁,p₂⟩
  ·cases y <;> cases p₁ <;> cases p₂ <;> simp[Qz,Q7.tensor,Qd,Qf] at h ⊢
  ·cases p₁ <;> cases p₂ <;> simp[Qz,Q7.tensor,Qd,Qf] at h ⊢
 comm y p:=by
  rcases p with ⟨p₁,p₂⟩;dsimp only;have hL:(∑ q:((Qd a u).tensor (Qd a u)).ι,Qz ha u y q.1 q.2*((Qd a u).tensor (Qd a u)).mat q (p₁,p₂))=∑ q₁:(Qd a u).ι,∑ q₂:(Qd a u).ι,Qz ha u y q₁ q₂*((Qd a u).tensor (Qd a u)).mat (q₁,q₂) (p₁,p₂):=Xb _;change (∑ q:((Qd a u).tensor (Qd a u)).ι,Qz ha u y q.1 q.2*((Qd a u).tensor (Qd a u)).mat q (p₁,p₂))=∑ b:(Qf ha u).ι,(Qf ha u).mat y b*Qz ha u b p₁ p₂;rw[hL]
  have c:∀ m:Fin (a*b+b-1),∑ k:Fin (a*b+1),Qo a u k*Qw a u m k=0:=fun m=>by
   have hm:=X4 (YC ha u) m;simp only[Uz,LinearMap.coe_mk,AddHom.coe_mk,qr] at hm
   calc ∑ k:Fin (a*b+1),Qo a u k*Qw a u m k
       = ∑ k:Fin (a*b+1),Qw a u m k*Qo a u k:=
         VR rfl fun k _=>XQ _ _
     _=0:=hm
  rcases y with (y|u0)
  ·cases y with
   | inl m=>
    have d:(∑ b:(Qf ha u).ι,(Qf ha u).mat (Sum.inl (Sum.inl m)) b*Qz ha u b p₁ p₂)=0:=VT fun b _=>(by
      rcases b with (b|u1)
      ·cases b <;> simp[Qf]
      ·cases u1;simp[Qf])
    rw[d]
    cases p₁ with
    | inl m₁=>
     cases p₂ with
     | inl m₂=>
      rw[Ju]
      have hA:(∑ m':Fin (a*b+b-1),∑ q₂:(Qd a u).ι,Qz ha u (Sum.inl (Sum.inl m)) (Sum.inl m') q₂*((Qd a u).tensor (Qd a u)).mat (Sum.inl m',q₂) (Sum.inl m₁,Sum.inl m₂))=0:=by
       refine VT fun m' _=>?_
       rw[Ju];simp only[Qz,Q7.tensor,Qd,X2,X5,XK,Sum.elim_inl,V2,Y7,neg_smul,Xu]
       by_cases hm:m=m'
       ·by_cases s:m'=m₁
        ·simp only[hm,s,↓reduceIte,reduceCtorEq,XK,w7,q5,neg_eq_zero];exact c m₂
        ·simp[s]
       ·simp[hm]
      have hB:(∑ k':Fin (a*b+1),∑ q₂:(Qd a u).ι,Qz ha u (Sum.inl (Sum.inl m)) (Sum.inr k') q₂*((Qd a u).tensor (Qd a u)).mat (Sum.inr k',q₂) (Sum.inl m₁,Sum.inl m₂))=0:=by
       rw[X9,Ju];simp only[Qz,Q7.tensor,Qd,X2,X5,Xo]
       refine VT fun m' _=>?_
       by_cases hm:m=m'
       ·by_cases r:m'=m₂
        ·simp only[hm,r,↓reduceIte,reduceCtorEq,Xo,neg_mul,q5,neg_eq_zero];exact c m₁
        ·simp[r]
       ·simp[hm]
      rw[hA,hB,Xo]
     | inr w=>
      refine VT fun q₁ _=>VT fun q₂ _=>?_
      cases q₁ <;> cases q₂ <;> simp[Qz,Q7.tensor,Qd]
    | inr z=>
     cases p₂ with
     | inl m₂=>
      refine VT fun q₁ _=>VT fun q₂ _=>?_
      cases q₁ <;> cases q₂ <;> simp[Qz,Q7.tensor,Qd]
     | inr w=>
      refine VT fun q₁ _=>VT fun q₂ _=>?_
      cases q₁ <;> cases q₂ <;> simp[Qz,Q7.tensor,Qd]
   | inr k=>
    cases p₁ with
    | inl m₁=>
     cases p₂ with
     | inl m₂=>
      have e:(∑ q₁:(Qd a u).ι,∑ q₂:(Qd a u).ι,Qz ha u (Sum.inl (Sum.inr k)) q₁ q₂*((Qd a u).tensor (Qd a u)).mat (q₁,q₂) (Sum.inl m₁,Sum.inl m₂))=0:=by
       refine VT fun q₁ _=>VT fun q₂ _=>?_
       cases q₁ <;> cases q₂ <;> simp[Qz,Q7.tensor,Qd]
      have d:(∑ b:(Qf ha u).ι,(Qf ha u).mat (Sum.inl (Sum.inr k)) b*Qz ha u b (Sum.inl m₁) (Sum.inl m₂))=0:=by
       refine VT fun b _=>?_
       rcases b with (b|u1)
       ·cases b <;> simp[Qz,Qf]
       ·cases u1;simp[Qz,Qf]
      rw[e,d]
     | inr w=>
      rw[Ju]
      have o:(∑ m':Fin (a*b+b-1),∑ q₂:(Qd a u).ι,Qz ha u (Sum.inl (Sum.inr k)) (Sum.inl m') q₂*((Qd a u).tensor (Qd a u)).mat (Sum.inl m',q₂) (Sum.inl m₁,Sum.inr w))=0:=by
       refine VT fun m' _=>VT fun q₂ _=>?_
       cases q₂ <;> simp[Qz]
      rw[o,XK]
      have n:(∑ z:Fin (a*b+1),∑ q₂:(Qd a u).ι,Qz ha u (Sum.inl (Sum.inr k)) (Sum.inr z) q₂*((Qd a u).tensor (Qd a u)).mat (Sum.inr z,q₂) (Sum.inl m₁,Sum.inr w))=Qo a u w*Qw a u m₁ k:=by
       have f:∀ z:Fin (a*b+1),(∑ q₂:(Qd a u).ι,Qz ha u (Sum.inl (Sum.inr k)) (Sum.inr z) q₂*((Qd a u).tensor (Qd a u)).mat (Sum.inr z,q₂) (Sum.inl m₁,Sum.inr w))=((if k=z then Qo a u w else 0)-(if k=w then Qo a u z else 0))*Qw a u m₁ z:=by
        intro z;rw[Ju];simp only[Qz,X2,X5,XK];rw[VS w]
        ·simp[Q7.tensor,Qd]
        ·intro k' _ v;simp[Q7.tensor,Qd,v]
        ·intro j;exact (j (VQ _)).elim
       simp_rw[f,jQ,Xy]
       have l:(∑ z:Fin (a*b+1),(if k=z then Qo a u w else 0)*Qw a u m₁ z)=Qo a u w*Qw a u m₁ k:=by
        rw[VS k]
        ·simp
        ·intro z _ v;simp[q4 v]
        ·intro j;exact (j (VQ _)).elim
       have g:(∑ z:Fin (a*b+1),(if k=w then Qo a u z else 0)*Qw a u m₁ z)=0:=by
        by_cases hk:k=w
        ·simp only[hk,↓reduceIte,c m₁]
        ·simp[hk]
       rw[l,g,jT]
      have hR:(∑ b:(Qf ha u).ι,(Qf ha u).mat (Sum.inl (Sum.inr k)) b*Qz ha u b (Sum.inl m₁) (Sum.inr w))=Qo a u w*Qw a u m₁ k:=by
       rw[WI];simp only[Qf,Qz,X2,X5,Xo];rw[VS m₁]
       ·simp[XQ]
       ·intro m' _ v;simp[v]
       ·intro j;exact (j (VQ _)).elim
      rw[n,hR]
    | inr z=>
     cases p₂ with
     | inl m₂=>
      rw[Ju]
      have o:(∑ m':Fin (a*b+b-1),∑ q₂:(Qd a u).ι,Qz ha u (Sum.inl (Sum.inr k)) (Sum.inl m') q₂*((Qd a u).tensor (Qd a u)).mat (Sum.inl m',q₂) (Sum.inr z,Sum.inl m₂))=0:=by
       refine VT fun m' _=>VT fun q₂ _=>?_
       cases q₂ <;> simp[Qz]
      rw[o,XK]
      have n:(∑ k':Fin (a*b+1),∑ q₂:(Qd a u).ι,Qz ha u (Sum.inl (Sum.inr k)) (Sum.inr k') q₂*((Qd a u).tensor (Qd a u)).mat (Sum.inr k',q₂) (Sum.inr z,Sum.inl m₂))=-(Qo a u z*Qw a u m₂ k):=by
       rw[VS z]
       swap
       ·intro k' _ v
        refine VT fun q₂ _=>?_
        cases q₂ <;> simp[Qz,Q7.tensor,Qd,v]
       swap
       ·intro j;exact (j (VQ _)).elim
       rw[Ju];simp only[Qz,Q7.tensor,Qd,Sum.elim_inr,Wo,Xu,X2,X5,reduceCtorEq,↓reduceIte,XK,jQ,Xy]
       have l:(∑ w:Fin (a*b+1),(if k=z then Qo a u w else 0)*Qw a u m₂ w)=0:=by
        by_cases hk:k=z
        ·simp only[hk,↓reduceIte,c m₂]
        ·simp[hk]
       have g:(∑ w:Fin (a*b+1),(if k=w then Qo a u z else 0)*Qw a u m₂ w)=Qo a u z*Qw a u m₂ k:=by
        rw[VS k]
        ·simp
        ·intro w _ v;simp[q4 v]
        ·intro j;exact (j (VQ _)).elim
       rw[l,g,zero_sub]
      have hR:(∑ b:(Qf ha u).ι,(Qf ha u).mat (Sum.inl (Sum.inr k)) b*Qz ha u b (Sum.inr z) (Sum.inl m₂))=-(Qo a u z*Qw a u m₂ k):=by
       rw[WI];simp only[Qf,Qz,X2,X5,Xo];rw[VS m₂]
       ·simp[XQ]
       ·intro m' _ v;simp[v]
       ·intro j;exact (j (VQ _)).elim
      rw[n,hR]
     | inr w=>
      have e:(∑ q₁:(Qd a u).ι,∑ q₂:(Qd a u).ι,Qz ha u (Sum.inl (Sum.inr k)) q₁ q₂*((Qd a u).tensor (Qd a u)).mat (q₁,q₂) (Sum.inr z,Sum.inr w))=0:=by
       refine VT fun q₁ _=>VT fun q₂ _=>?_
       cases q₁ <;> cases q₂ <;> simp[Qz,Q7.tensor,Qd]
      have d:(∑ b:(Qf ha u).ι,(Qf ha u).mat (Sum.inl (Sum.inr k)) b*Qz ha u b (Sum.inr z) (Sum.inr w))=0:=by
       refine VT fun b _=>?_
       rcases b with (b|u1)
       ·cases b <;> simp[Qz,Qf]
       ·cases u1;simp[Qz,Qf]
      rw[e,d]
  ·cases u0
   have e:(∑ q₁:(Qd a u).ι,∑ q₂:(Qd a u).ι,Qz ha u (Sum.inr ()) q₁ q₂*((Qd a u).tensor (Qd a u)).mat (q₁,q₂) (p₁,p₂))=0:=by
    refine VT fun q₁ _=>VT fun q₂ _=>?_
    simp[Qz]
   rw[e];symm;rw[WI];simp only[Qf,Qz,X2,X5,XK,Xo]
   cases p₁ with
   | inl m₁=>cases p₂ <;> simp
   | inr z=>
    cases p₂ with
    | inl m₂=>simp
    | inr w=>
     simp only[ze,Xy]
     have h1:(∑ k:Fin (a*b+1),Qo a u k*if k=z then Qo a u w else 0)=Qo a u z*Qo a u w:=by
      rw[VS z];simp
      ·intro k _ v;simp[v]
      ·intro j;exact (j (VQ _)).elim
     have h2:(∑ k:Fin (a*b+1),Qo a u k*if k=w then Qo a u z else 0)=Qo a u w*Qo a u z:=by
      rw[VS w];simp
      ·intro k _ v;simp[v]
      ·intro j;exact (j (VQ _)).elim
     rw[h1,h2,XQ (Qo a u w),q9]
def Q5 (b:ℕ):Q7 A where
 ι:=Fin (b-1) ⊕ Unit
 deg:=Sum.elim (fun _=>(-1:ℤ)) (fun _=>(0:ℤ))
 mat _ _:=0
 shape _ _ _:=rfl
 d_sq _ _:=by simp
def QE (b:ℕ):Q7 A where
 ι:=Fin (b-1)
 deg _:=(-1:ℤ)
 mat _ _:=0
 shape _ _ _:=rfl
 d_sq _ _:=by simp
lemma W7 {M:Type*} [AddCommMonoid M] (b:ℕ) (f:(Q5 (A:=A) b).ι->M):(∑ x:(Q5 (A:=A) b).ι,f x)=(∑ j:Fin (b-1),f (Sum.inl j))+f (Sum.inr ()):=by
 let g:Fin (b-1) ⊕ Unit->M:=f;have h1:(∑ x:Fin (b-1) ⊕ Unit,g x)=(∑ j:Fin (b-1),g (Sum.inl j))+g (Sum.inr ()):=(by rw[qI,w1 (fun x:Unit=>g (Sum.inr x))]);exact h1
def QR (b:ℕ):Q0 ((Q5 (A:=A) b).tensor (Q5 (A:=A) b)) (QE (A:=A) b) where
 Q3 j p:=match p.1,p.2 with
  | Sum.inl j₁,Sum.inr ()=>if j=j₁ then 1 else 0
  | Sum.inr (),Sum.inl j₂=>if j=j₂ then -1 else 0
  | _,_=>0
 QW j p h:=by rcases p with ⟨p₁,p₂⟩;cases p₁ <;> cases p₂ <;> simp[Q7.tensor,Q5,QE] at h ⊢
 comm j p:=by simp[Q7.tensor,Q5,QE]
section LocalEquivs
variable {B:Type} [VO B][VK B][Algebra VP B]
def Jj {a b:ℕ} (u:Fin (b+1)->B) (e1:((Fin (b-1)->B)×(Fin (a*b)->B))≃ₗ[B] (Fin (a*b+b-1)->B)) (e0:((Fin (a*b)->B)×B)≃ₗ[B] (Fin (a*b+1)->B)) (s:∀ x y,YB a u (e1 (x,y))=e0 (y,0)) (r:∀ y z,Wy a u (e0 (y,z))=z):Je (Qd a u) (Q5 b):=by
 have l:∀ v:Fin (a*b+1)->B,(e0.symm v).2=Wy a u v:=fun v=>by
  have h:=r (e0.symm v).1 (e0.symm v).2;rw[zs,e0.apply_symm_apply] at h;exact h.symm
 have q:∀ w:Fin (a*b+b-1)->B,e0.symm (YB a u w)=((e1.symm w).2,0):=fun w=>by
  have h:=s (e1.symm w).1 (e1.symm w).2;rw[zs,e1.apply_symm_apply] at h;rw[h,e0.symm_apply_apply]
 let toMap:Q0 (Qd a u) (Q5 b):=
  {Q3:=fun y x=>match y,x with
    | Sum.inl j,Sum.inl m=>(e1.symm (single (M:=fun _=>B) m 1)).1 j
    | Sum.inr (),Sum.inr k=>Qo a u k
    | _,_=>0
   QW:=fun y x h=>by cases y <;> cases x <;> simp[Qd,Q5] at h ⊢
   comm:=fun y x=>by
    simp only[Q5,X2,X5]
    cases y with
    | inl j=>
     refine VT fun b' _=>?_
     cases b' <;> cases x <;> simp[Qd]
    | inr u0=>
     cases x with
     | inl m=>
      rw[Ju];simp only[Qd,X2,X5,XK]
      have:=Wy a u (YB a u (single (M:=fun _=>B) m 1))
      have h0:Wy a u (YB a u (single (M:=fun _=>B) m 1))=0:=(by rw[<-l,q]);simp only[Wy,YB,LinearMap.coe_mk,AddHom.coe_mk] at h0
      have H9:∀ k,(∑ m':Fin (a*b+b-1),Qw a u m' k*single (M:=fun _=>B) m 1 m')=Qw a u m k:=fun k=>by
       rw[VS m];simp
       ·intro m' _ g;simp[Xv g]
       ·intro f;exact (f (VQ _)).elim
      simp_rw[H9] at h0
      calc ∑ k:Fin (a*b+1),Qo a u k*Qw a u m k
          = ∑ k:Fin (a*b+1),Qw a u m k*Qo a u k:=
            VR rfl fun k _=>XQ _ _
        _=0:=h0
     | inr k=>
      refine VT fun b' _=>?_
      cases b' <;> simp[Qd] }
 let invMap:Q0 (Q5 b) (Qd a u):=
  {Q3:=fun y x=>match y,x with
    | Sum.inl m,Sum.inl j=>(e1 (single (M:=fun _=>B) j 1,0)) m
    | Sum.inr k,Sum.inr ()=>(e0 (0,1)) k
    | _,_=>0
   QW:=fun y x h=>by cases y <;> cases x <;> simp[Qd,Q5] at h ⊢
   comm:=fun y x=>by
    simp only[Q5,Xe,X5];symm
    cases y with
    | inl m=>
     refine VT fun b' _=>?_
     cases b' <;> cases x <;> simp[Qd]
    | inr k=>
     cases x with
     | inl j=>
      rw[Ju];simp only[Qd,X2,X5,Xo];have h0:=X4 (s (single (M:=fun _=>B) j 1) 0) k;change (YB a u (e1 (single (M:=fun _=>B) j 1,0))) k=(e0 0) k at h0;rw[VZ,qr] at h0;exact h0
     | inr u0=>
      refine VT fun b' _=>?_
      cases b' <;> simp[Qd] }
 have H0:∀(w:Fin (a*b+b-1)->B),w=∑ m:Fin (a*b+b-1),w m•single (M:=fun _=>B) m 1:=fun w=>by
  funext m';rw[q8,VS m']
  ·simp
  ·intro m _ g;simp[Xv (q4 g)]
  ·intro f;exact (f (VQ _)).elim
 have e:∀ {n:ℕ} (v:Fin n->B),v=∑ j:Fin n,v j•single (M:=fun _=>B) j 1:=fun v=>by
  funext j';rw[q8,VS j']
  ·simp
  ·intro j _ g;simp[Xv (q4 g)]
  ·intro f;exact (f (VQ _)).elim
 have H4:toMap.comp invMap=Q0.id (Q5 b):=by
  apply Q0.ext;intro y x
  cases y with
  | inl j=>
   cases x with
   | inl j'=>
    simp only[Q0.comp,Q0.id,toMap,invMap];rw[Ju];simp only[X2,X5,Xo]
    have H8:(∑ m:Fin (a*b+b-1),(e1.symm (single (M:=fun _=>B) m 1)).1 j*(e1 (single (M:=fun _=>B) j' 1,0)) m)=(e1.symm (e1 (single (M:=fun _=>B) j' 1,0))).1 j:=by
     conv_rhs=>rw[H0 (e1 (single (M:=fun _=>B) j' 1,0))]
     simp only[XC,Xg,jg,j5,q8,qi,XV];exact VR rfl fun m _=>XQ _ _
    rw[H8,e1.symm_apply_apply]
    by_cases h:j=j'
    ·subst h;simp[Q5]
    ·simp[Q5,h]
   | inr u0=>
    simp only[Q0.comp,Q0.id,toMap,invMap];rw[Ju];simp[Q5]
  | inr u0=>
   cases x with
   | inl j'=>
    simp only[Q0.comp,Q0.id,toMap,invMap];rw[Ju];simp[Q5]
   | inr u1=>
    simp only[Q0.comp,Q0.id,toMap,invMap];rw[Ju];simp only[X2,X5,XK];have h1:=r 0 1;simp only[Wy,LinearMap.coe_mk,AddHom.coe_mk] at h1
    calc ∑ k:Fin (a*b+1),Qo a u k*(e0 (0,1)) k
        = ∑ k:Fin (a*b+1),(e0 (0,1)) k*Qo a u k:=
          VR rfl fun k _=>XQ _ _
      _=1:=h1
      _=if (Sum.inr u0:(Q5 (A:=B) b).ι)=Sum.inr u1 then 1 else 0:=by cases u0;cases u1;simp
 let hA:(Qd a u).ι->(Qd a u).ι->B:=fun y x=>match y,x with
  | Sum.inl m,Sum.inr k=>-(e1 (0,(e0.symm (single (M:=fun _=>B) k 1)).1)) m
  | _,_=>0
 let leftH:Zx (invMap.comp toMap) (Q0.id (Qd a u)):=
  {Jg:=hA
   QW:=fun y x h=>by cases y <;> cases x <;> simp[hA,Qd] at h ⊢
   homotopy:=fun y x=>by
    cases y with
    | inl m=>
     cases x with
     | inl m'=>
      have H1:(invMap.comp toMap).Q3 (Sum.inl m) (Sum.inl m')=(e1 ((e1.symm (single (M:=fun _=>B) m' 1)).1,0)) m:=by
       simp only[Q0.comp,toMap,invMap];rw[W7];simp only[X2,Xo]
       have hv:((e1.symm (single (M:=fun _=>B) m' 1)).1,(0:Fin (a*b)->B))=∑ j:Fin (b-1),(e1.symm (single (M:=fun _=>B) m' 1)).1 j•(single (M:=fun _=>B) j 1,(0:Fin (a*b)->B)):=by
        apply Xr
        ·simp only[jg,j5];exact e _
        ·simp[zh]
       conv_rhs=>rw[hv,XC]
       simp only[Xg,q8,qi,XV];exact VR rfl fun j _=>XQ _ _
      have p:(∑ c:(Qd a u).ι,(Qd a u).mat (Sum.inl m) c*hA c (Sum.inl m'))=0:=VT fun c _=>(by cases c <;> simp[Qd])
      have o:(∑ c:(Qd a u).ι,hA (Sum.inl m) c*(Qd a u).mat c (Sum.inl m'))=-(e1 (0,(e1.symm (single (M:=fun _=>B) m' 1)).2)) m:=by
       rw[Ju];simp only[Qd,hA,X2,X5,XK,neg_mul,q5];congr 1
       have hphi_m':YB a u (single (M:=fun _=>B) m' 1)=fun k=>Qw a u m' k:=by
        funext k;simp only[YB,LinearMap.coe_mk,AddHom.coe_mk];rw[VS m'];simp
        ·intro t _ g;simp[Xv g]
        ·intro f;exact (f (VQ _)).elim
       have h1:(e1.symm (single (M:=fun _=>B) m' 1)).2=∑ k:Fin (a*b+1),Qw a u m' k•(e0.symm (single (M:=fun _=>B) k 1)).1:=(by have hp:=q (single (M:=fun _=>B) m' 1);have Hc:(e1.symm (single (M:=fun _=>B) m' 1)).2=(e0.symm (YB a u (single (M:=fun _=>B) m' 1))).1:=(VV Prod.fst hp).symm;rw[Hc,e (YB a u (single (M:=fun _=>B) m' 1))];simp only[hphi_m',XC,Xg,jg,j5]);rw[h1];have H5:((0:Fin (b-1)->B),∑ k:Fin (a*b+1),Qw a u m' k•(e0.symm (single (M:=fun _=>B) k 1)).1)=∑ k:Fin (a*b+1),Qw a u m' k•((0:Fin (b-1)->B),(e0.symm (single (M:=fun _=>B) k 1)).1):=(by apply Xr <;> simp[jg,zh]);rw[H5,XC];simp only[Xg,q8,qi,XV];exact VR rfl fun k _=>XQ _ _
      rw[H1,p,o,XK]
      have d:(e1 ((e1.symm (single (M:=fun _=>B) m' 1)).1,0)) m+(e1 (0,(e1.symm (single (M:=fun _=>B) m' 1)).2)) m=single (M:=fun _=>B) m' 1 m:=by
       rw[<-qF,<-Xx]
       have:((e1.symm (single (M:=fun _=>B) m' 1)).1,(0:Fin (a*b)->B))+(0,(e1.symm (single (M:=fun _=>B) m' 1)).2)=e1.symm (single (M:=fun _=>B) m' 1):=by apply Xr <;> simp
       rw[this,e1.apply_symm_apply]
      have H6:(Q0.id (Qd a u)).Q3 (Sum.inl m) (Sum.inl m')=single (M:=fun _=>B) m' 1 m:=by
       simp only[Q0.id]
       by_cases h:m=m'
       ·subst h;simp[Qd]
       ·simp[Qd,h]
      rw[H6];linear_combination d
     | inr k=>
      have H7:(invMap.comp toMap).Q3 (Sum.inl m) (Sum.inr k)=0:=(by simp only[Q0.comp,toMap,invMap];rw[W7];simp)
      have H2:(Q0.id (Qd a u)).Q3 (Sum.inl m) (Sum.inr k)=0:=by simp[Q0.id,Qd]
      have p:(∑ c:(Qd a u).ι,(Qd a u).mat (Sum.inl m) c*hA c (Sum.inr k))=0:=VT fun c _=>(by cases c <;> simp[Qd]);have o:(∑ c:(Qd a u).ι,hA (Sum.inl m) c*(Qd a u).mat c (Sum.inr k))=0:=VT fun c _=>(by cases c <;> simp[Qd]);rw[H7,H2,p,o,q9,Xo]
    | inr k=>
     cases x with
     | inl m=>
      have H7:(invMap.comp toMap).Q3 (Sum.inr k) (Sum.inl m)=0:=(by simp only[Q0.comp,toMap,invMap];rw[W7];simp)
      have H2:(Q0.id (Qd a u)).Q3 (Sum.inr k) (Sum.inl m)=0:=by simp[Q0.id,Qd]
      have p:(∑ c:(Qd a u).ι,(Qd a u).mat (Sum.inr k) c*hA c (Sum.inl m))=0:=VT fun c _=>(by cases c <;> simp[Qd,hA]);have o:(∑ c:(Qd a u).ι,hA (Sum.inr k) c*(Qd a u).mat c (Sum.inl m))=0:=VT fun c _=>(by cases c <;> simp[Qd,hA]);rw[H7,H2,p,o,q9,Xo]
     | inr k'=>
      have H1:(invMap.comp toMap).Q3 (Sum.inr k) (Sum.inr k')=(e0 (0,(e0.symm (single (M:=fun _=>B) k' 1)).2)) k:=by
       simp only[Q0.comp,toMap,invMap];rw[W7];simp only[X2,X5,XK]
       have Ha:Qo a u k'=(e0.symm (single (M:=fun _=>B) k' 1)).2:=by
        rw[l];simp only[Wy,LinearMap.coe_mk,AddHom.coe_mk];rw[VS k'];simp
        ·intro t _ g;simp[Xv g]
        ·intro f;exact (f (VQ _)).elim
       rw[Ha];have Hb:((0:Fin (a*b)->B),(e0.symm (single (M:=fun _=>B) k' 1)).2)=(e0.symm (single (M:=fun _=>B) k' 1)).2•((0:Fin (a*b)->B),(1:B)):=(by apply Xr <;> simp);rw[Hb,Xg,qi,XV,XQ]
      have o:(∑ c:(Qd a u).ι,hA (Sum.inr k) c*(Qd a u).mat c (Sum.inr k'))=0:=VT fun c _=>(by cases c <;> simp[Qd]);have p:(∑ c:(Qd a u).ι,(Qd a u).mat (Sum.inr k) c*hA c (Sum.inr k'))=-(e0 ((e0.symm (single (M:=fun _=>B) k' 1)).1,0)) k:=(by rw[Ju];simp only[Qd,hA,X2,X5,Xo,w7,q5];congr 1;exact X4 (s 0 (e0.symm (single (M:=fun _=>B) k' 1)).1) k);rw[H1,p,o,Xo]
      have d:(e0 (0,(e0.symm (single (M:=fun _=>B) k' 1)).2)) k+(e0 ((e0.symm (single (M:=fun _=>B) k' 1)).1,0)) k=single (M:=fun _=>B) k' 1 k:=by
       rw[<-qF,<-Xx]
       have:((0:Fin (a*b)->B),(e0.symm (single (M:=fun _=>B) k' 1)).2)+((e0.symm (single (M:=fun _=>B) k' 1)).1,0)=e0.symm (single (M:=fun _=>B) k' 1):=by apply Xr <;> simp
       rw[this,e0.apply_symm_apply]
      have H6:(Q0.id (Qd a u)).Q3 (Sum.inr k) (Sum.inr k')=single (M:=fun _=>B) k' 1 k:=by
       simp only[Q0.id]
       by_cases h:k=k'
       ·subst h;simp[Qd]
       ·simp[Qd,h]
      rw[H6]
      linear_combination d }
 exact
  {toMap:=toMap
   invMap:=invMap
   leftH:=leftH
   rightH:=H4 ▸ Zx.zero (Q0.id (Q5 b)) }
def JL {a b:ℕ} (ha:1<=a) (u:Fin (b+1)->B) (e1:((Fin (b-1)->B)×(Fin (a*b)->B))≃ₗ[B] (Fin (a*b+b-1)->B)) (e0:((Fin (a*b)->B)×B)≃ₗ[B] (Fin (a*b+1)->B)) (s:∀ x y,YB a u (e1 (x,y))=e0 (y,0)) (r:∀ y z,Wy a u (e0 (y,z))=z):Je (Qf ha u) (QE b):=by
 have H2:∀ v:Fin (a*b+1)->B,(e0.symm v).2=Wy a u v:=fun v=>by
  have h:=r (e0.symm v).1 (e0.symm v).2;rw[zs,e0.apply_symm_apply] at h;exact h.symm
 have p:∀ w:Fin (a*b+b-1)->B,e0.symm (YB a u w)=((e1.symm w).2,0):=fun w=>by
  have h:=s (e1.symm w).1 (e1.symm w).2;rw[zs,e1.apply_symm_apply] at h;rw[h,e0.symm_apply_apply]
 have q:∀ {n:ℕ} (v:Fin n->B),v=∑ j:Fin n,v j•single (M:=fun _=>B) j 1:=fun v=>by
  funext j';rw[q8,VS j']
  ·simp
  ·intro j _ H1;simp[Xv (q4 H1)]
  ·intro H0;exact (H0 (VQ _)).elim
 let toMap:Q0 (Qf ha u) (QE b):=
  {Q3:=fun j x=>match x with
    | Sum.inl (Sum.inl m)=>(e1.symm (single (M:=fun _=>B) m 1)).1 j
    | _=>0
   QW:=fun j x h=>by
    rcases x with (x|⟨⟩)
    ·cases x <;> simp[Qf,QE] at h ⊢
    ·simp[Qf,QE] at h ⊢
   comm:=fun j x=>by
    simp only[QE,X2,X5]
    refine VT fun b' _=>?_
    rcases b' with (b'|⟨⟩) <;> rcases x with (x|⟨⟩)
    ·cases b' <;> cases x <;> simp[Qf]
    ·cases b' <;> simp[Qf]
    ·cases x <;> simp[Qf]
    ·simp[Qf] }
 let invMap:Q0 (QE b) (Qf ha u):=
  {Q3:=fun y j=>match y with
    | Sum.inl (Sum.inl m)=>(e1 (single (M:=fun _=>B) j 1,0)) m
    | _=>0
   QW:=fun y j h=>by
    rcases y with (y|⟨⟩)
    ·cases y <;> simp[Qf,QE] at h ⊢
    ·simp[Qf,QE] at h ⊢
   comm:=fun y j=>by
    simp only[QE,Xe,X5];symm;rcases y with (y|⟨⟩)
    ·cases y with
     | inl m=>
      refine VT fun b' _=>?_
      rcases b' with (b'|⟨⟩)
      ·cases b' <;> simp[Qf]
      ·simp[Qf]
     | inr k=>
      rw[WI];simp only[Qf,X2,X5,Xo];let f:Fin (b-1):=j;have h0:=X4 (s (single (M:=fun _=>B) f 1) 0) k;change (YB a u (e1 (single (M:=fun _=>B) f 1,0))) k=(e0 0) k at h0;rw[VZ,qr] at h0;exact h0
    ·refine VT fun b' _=>?_
     rcases b' with (b'|⟨⟩)
     ·cases b' <;> simp[Qf]
     ·simp[Qf] }
 have H4:toMap.comp invMap=Q0.id (QE b):=by
  apply Q0.ext;intro j j';let f:Fin (b-1):=j;let j₀':Fin (b-1):=j';change (∑ x:(Qf ha u).ι,toMap.Q3 f x*invMap.Q3 x j₀')=if f=j₀' then 1 else 0;simp only[toMap,invMap];rw[WI];simp only[X2,X5,Xo]
  have H7:(∑ m:Fin (a*b+b-1),(e1.symm (single (M:=fun _=>B) m 1)).1 f*(e1 (single (M:=fun _=>B) j₀' 1,0)) m)=(e1.symm (e1 (single (M:=fun _=>B) j₀' 1,0))).1 f:=by
   conv_rhs=>rw[q (e1 (single (M:=fun _=>B) j₀' 1,0))]
   simp only[XC,Xg,jg,j5,q8,qi,XV];exact VR rfl fun m _=>XQ _ _
  rw[H7,e1.symm_apply_apply]
  by_cases h:f=j₀'
  ·subst h;simp[Pi.single_apply]
  ·simp[h]
 let hC:(Qf ha u).ι->(Qf ha u).ι->B:=fun y x=>match y,x with
  | Sum.inl (Sum.inl m),Sum.inl (Sum.inr k)=>-(e1 (0,(e0.symm (single (M:=fun _=>B) k 1)).1)) m
  | Sum.inl (Sum.inr k),Sum.inr ()=>-(e0 (0,1)) k
  | _,_=>0
 let leftH:Zx (invMap.comp toMap) (Q0.id (Qf ha u)):=
  {Jg:=hC
   QW:=fun y x h=>by
    rcases y with (y|u0) <;> rcases x with (x|u1)
    ·cases y <;> cases x <;> simp[hC,Qf] at h ⊢
    ·cases u1;cases y <;> simp[hC,Qf] at h ⊢
    ·cases u0;cases x <;> simp[hC,Qf] at h ⊢
    ·cases u0;cases u1;simp[hC,Qf] at h ⊢
   homotopy:=fun y x=>by
    rcases y with (y|u0) <;> rcases x with (x|u1)
    ·cases y with
     | inl m=>
      cases x with
      | inl m'=>
       have H8:(invMap.comp toMap).Q3 (Sum.inl (Sum.inl m)) (Sum.inl (Sum.inl m'))=(e1 ((e1.symm (single (M:=fun _=>B) m' 1)).1,0)) m:=by
        simp only[Q0.comp,toMap,invMap]
        have hv:((e1.symm (single (M:=fun _=>B) m' 1)).1,(0:Fin (a*b)->B))=∑ j:Fin (b-1),(e1.symm (single (M:=fun _=>B) m' 1)).1 j•(single (M:=fun _=>B) j 1,(0:Fin (a*b)->B)):=by
         apply Xr
         ·simp only[jg,j5];exact q _
         ·simp[zh]
        conv_rhs=>rw[hv,XC]
        simp only[Xg,q8,qi,XV];exact VR rfl fun j _=>XQ _ _
       have e:(∑ c:(Qf ha u).ι,(Qf ha u).mat (Sum.inl (Sum.inl m)) c*hC c (Sum.inl (Sum.inl m')))=0:=VT fun c _=>(by
         rcases c with (c|u2)
         ·cases c <;> simp[Qf]
         ·cases u2;simp[Qf])
       have d:(∑ c:(Qf ha u).ι,hC (Sum.inl (Sum.inl m)) c*(Qf ha u).mat c (Sum.inl (Sum.inl m')))=-(e1 (0,(e1.symm (single (M:=fun _=>B) m' 1)).2)) m:=by
        rw[WI];simp only[Qf,hC,X2,X5,XK,Xo,neg_mul,q5];congr 1
        have hphi_m':YB a u (single (M:=fun _=>B) m' 1)=fun k=>Qw a u m' k:=by
         funext k;simp only[YB,LinearMap.coe_mk,AddHom.coe_mk];rw[VS m'];simp
         ·intro t _ H1;simp[Xv H1]
         ·intro H0;exact (H0 (VQ _)).elim
        have h1:(e1.symm (single (M:=fun _=>B) m' 1)).2=∑ k:Fin (a*b+1),Qw a u m' k•(e0.symm (single (M:=fun _=>B) k 1)).1:=(by have Hb:(e1.symm (single (M:=fun _=>B) m' 1)).2=(e0.symm (YB a u (single (M:=fun _=>B) m' 1))).1:=(VV Prod.fst (p (single (M:=fun _=>B) m' 1))).symm;rw[Hb,q (YB a u (single (M:=fun _=>B) m' 1))];simp only[hphi_m',XC,Xg,jg,j5]);rw[h1];have H5:((0:Fin (b-1)->B),∑ k:Fin (a*b+1),Qw a u m' k•(e0.symm (single (M:=fun _=>B) k 1)).1)=∑ k:Fin (a*b+1),Qw a u m' k•((0:Fin (b-1)->B),(e0.symm (single (M:=fun _=>B) k 1)).1):=(by apply Xr <;> simp[jg,zh]);rw[H5,XC];simp only[Xg,q8,qi,XV];exact VR rfl fun k _=>XQ _ _
       rw[H8,e,d,XK]
       have g:(e1 ((e1.symm (single (M:=fun _=>B) m' 1)).1,0)) m+(e1 (0,(e1.symm (single (M:=fun _=>B) m' 1)).2)) m=single (M:=fun _=>B) m' 1 m:=by
        rw[<-qF,<-Xx]
        have:((e1.symm (single (M:=fun _=>B) m' 1)).1,(0:Fin (a*b)->B))+(0,(e1.symm (single (M:=fun _=>B) m' 1)).2)=e1.symm (single (M:=fun _=>B) m' 1):=by apply Xr <;> simp
        rw[this,e1.apply_symm_apply]
       have H6:(Q0.id (Qf ha u)).Q3 (Sum.inl (Sum.inl m)) (Sum.inl (Sum.inl m'))=single (M:=fun _=>B) m' 1 m:=by
        simp only[Q0.id]
        by_cases h:m=m'
        ·subst h;simp[Qf]
        ·simp[Qf,h]
       rw[H6];linear_combination g
      | inr k=>
       have l:(invMap.comp toMap).Q3 (Sum.inl (Sum.inl m)) (Sum.inl (Sum.inr k))=0:=(by simp[Q0.comp,toMap,invMap]);have o:(Q0.id (Qf ha u)).Q3 (Sum.inl (Sum.inl m)) (Sum.inl (Sum.inr k))=0:=(by simp[Q0.id,Qf])
       have e:(∑ c:(Qf ha u).ι,(Qf ha u).mat (Sum.inl (Sum.inl m)) c*hC c (Sum.inl (Sum.inr k)))=0:=VT fun c _=>(by
         rcases c with (c|u2)
         ·cases c <;> simp[Qf]
         ·cases u2;simp[Qf])
       have d:(∑ c:(Qf ha u).ι,hC (Sum.inl (Sum.inl m)) c*(Qf ha u).mat c (Sum.inl (Sum.inr k)))=0:=VT fun c _=>(by
         rcases c with (c|u2)
         ·cases c <;> simp[Qf,hC]
         ·cases u2;simp[Qf,hC])
       rw[l,o,e,d,q9,Xo]
     | inr k=>
      cases x with
      | inl m=>
       have l:(invMap.comp toMap).Q3 (Sum.inl (Sum.inr k)) (Sum.inl (Sum.inl m))=0:=(by simp[Q0.comp,toMap,invMap]);have o:(Q0.id (Qf ha u)).Q3 (Sum.inl (Sum.inr k)) (Sum.inl (Sum.inl m))=0:=(by simp[Q0.id,Qf])
       have e:(∑ c:(Qf ha u).ι,(Qf ha u).mat (Sum.inl (Sum.inr k)) c*hC c (Sum.inl (Sum.inl m)))=0:=VT fun c _=>(by
         rcases c with (c|u2)
         ·cases c <;> simp[Qf,hC]
         ·cases u2;simp[Qf,hC])
       have d:(∑ c:(Qf ha u).ι,hC (Sum.inl (Sum.inr k)) c*(Qf ha u).mat c (Sum.inl (Sum.inl m)))=0:=VT fun c _=>(by
         rcases c with (c|u2)
         ·cases c <;> simp[Qf,hC]
         ·cases u2;simp[Qf,hC])
       rw[l,o,e,d,q9,Xo]
      | inr k'=>
       have l:(invMap.comp toMap).Q3 (Sum.inl (Sum.inr k)) (Sum.inl (Sum.inr k'))=0:=(by simp[Q0.comp,toMap,invMap]);have e:(∑ c:(Qf ha u).ι,(Qf ha u).mat (Sum.inl (Sum.inr k)) c*hC c (Sum.inl (Sum.inr k')))=-(e0 ((e0.symm (single (M:=fun _=>B) k' 1)).1,0)) k:=(by rw[WI];simp only[Qf,hC,X2,X5,Xo,w7,q5];congr 1;exact X4 (s 0 (e0.symm (single (M:=fun _=>B) k' 1)).1) k)
       have d:(∑ c:(Qf ha u).ι,hC (Sum.inl (Sum.inr k)) c*(Qf ha u).mat c (Sum.inl (Sum.inr k')))=-(e0 (0,(e0.symm (single (M:=fun _=>B) k' 1)).2)) k:=by
        rw[WI];simp only[Qf,hC,X2,X5,XK]
        have H9:Qo a u k'=(e0.symm (single (M:=fun _=>B) k' 1)).2:=by
         rw[H2];simp only[Wy,LinearMap.coe_mk,AddHom.coe_mk];rw[VS k'];simp
         ·intro t _ H1;simp[Xv H1]
         ·intro H0;exact (H0 (VQ _)).elim
        rw[H9];have Ha:((0:Fin (a*b)->B),(e0.symm (single (M:=fun _=>B) k' 1)).2)=(e0.symm (single (M:=fun _=>B) k' 1)).2•((0:Fin (a*b)->B),(1:B)):=(by apply Xr <;> simp);rw[Ha,Xg,qi,XV];ring
       rw[l,e,d]
       have g:(e0 ((e0.symm (single (M:=fun _=>B) k' 1)).1,0)) k+(e0 (0,(e0.symm (single (M:=fun _=>B) k' 1)).2)) k=single (M:=fun _=>B) k' 1 k:=by
        rw[<-qF,<-Xx]
        have:((e0.symm (single (M:=fun _=>B) k' 1)).1,(0:B))+(0,(e0.symm (single (M:=fun _=>B) k' 1)).2)=e0.symm (single (M:=fun _=>B) k' 1):=by apply Xr <;> simp
        rw[this,e0.apply_symm_apply]
       have H6:(Q0.id (Qf ha u)).Q3 (Sum.inl (Sum.inr k)) (Sum.inl (Sum.inr k'))=single (M:=fun _=>B) k' 1 k:=by
        simp only[Q0.id]
        by_cases h:k=k'
        ·subst h;simp[Qf]
        ·simp[Qf,h]
       rw[H6];linear_combination g
    ·cases u1
     have l:(invMap.comp toMap).Q3 (Sum.inl y) (Sum.inr ())=0:=by simp[Q0.comp,toMap,invMap]
     have o:(Q0.id (Qf ha u)).Q3 (Sum.inl y) (Sum.inr ())=0:=by simp[Q0.id,Qf]
     have d:(∑ c:(Qf ha u).ι,hC (Sum.inl y) c*(Qf ha u).mat c (Sum.inr ()))=0:=VT fun c _=>(by
       rcases c with (c|u2)
       ·cases c <;> simp[Qf,hC]
       ·cases u2;simp[Qf,hC])
     have e:(∑ c:(Qf ha u).ι,(Qf ha u).mat (Sum.inl y) c*hC c (Sum.inr ()))=0:=VT fun c _=>(by
       rcases c with (c|u2)
       ·cases y <;> cases c <;> simp[Qf,hC]
       ·cases u2;cases y <;> simp[Qf,hC])
     rw[l,o,e,d,q9,Xo]
    ·cases u0
     have l:(invMap.comp toMap).Q3 (Sum.inr ()) (Sum.inl x)=0:=by simp[Q0.comp,toMap,invMap]
     have o:(Q0.id (Qf ha u)).Q3 (Sum.inr ()) (Sum.inl x)=0:=by simp[Q0.id,Qf]
     have d:(∑ c:(Qf ha u).ι,hC (Sum.inr ()) c*(Qf ha u).mat c (Sum.inl x))=0:=VT fun c _=>(by
       rcases c with (c|u2)
       ·cases c <;> simp[Qf,hC]
       ·cases u2;simp[Qf,hC])
     have e:(∑ c:(Qf ha u).ι,(Qf ha u).mat (Sum.inr ()) c*hC c (Sum.inl x))=0:=VT fun c _=>(by
       rcases c with (c|u2)
       ·cases x <;> cases c <;> simp[Qf,hC]
       ·cases u2;cases x <;> simp[Qf,hC])
     rw[l,o,e,d,q9,Xo]
    ·cases u0;cases u1
     have l:(invMap.comp toMap).Q3 (Sum.inr ()) (Sum.inr ())=0:=by simp[Q0.comp,toMap,invMap]
     have Hc:(Q0.id (Qf ha u)).Q3 (Sum.inr ()) (Sum.inr ())=1:=by simp[Q0.id,Qf]
     have d:(∑ c:(Qf ha u).ι,hC (Sum.inr ()) c*(Qf ha u).mat c (Sum.inr ()))=0:=VT fun c _=>(by
       rcases c with (c|u2)
       ·cases c <;> simp[Qf,hC]
       ·cases u2;simp[Qf,hC])
     have e:(∑ c:(Qf ha u).ι,(Qf ha u).mat (Sum.inr ()) c*hC c (Sum.inr ()))=-1:=by
      rw[WI];simp only[Qf,hC,X2,X5,XK,Xo,w7,q5];congr 1;have h1:=r 0 1;simp only[Wy,LinearMap.coe_mk,AddHom.coe_mk] at h1
      calc ∑ k:Fin (a*b+1),Qo a u k*(e0 (0,1)) k
          = ∑ k:Fin (a*b+1),(e0 (0,1)) k*Qo a u k:=
            VR rfl fun k _=>XQ _ _
        _=1:=h1
     rw[l,Hc,e,d];ring }
 exact
  {toMap:=toMap
   invMap:=invMap
   leftH:=leftH
   rightH:=H4 ▸ Zx.zero (Q0.id (QE b)) }
lemma KA {a b:ℕ} (ha:1<=a) (u:Fin (b+1)->B) (e1:((Fin (b-1)->B)×(Fin (a*b)->B))≃ₗ[B] (Fin (a*b+b-1)->B)) (e0:((Fin (a*b)->B)×B)≃ₗ[B] (Fin (a*b+1)->B)) (d:∀ x y,YB a u (e1 (x,y))=e0 (y,0)) (w:∀ y z,Wy a u (e0 (y,z))=z):(JL ha u e1 e0 d w).toMap.comp (ZM ha u)=(QR b).comp ((Jj u e1 e0 d w).toMap.tensor (Jj u e1 e0 d w).toMap):=by
 apply Q0.ext;intro j p;let v:Fin (b-1):=j;rcases p with ⟨p₁,p₂⟩;change (∑ c:(Qf ha u).ι,(JL ha u e1 e0 d w).toMap.Q3 v c*(ZM ha u).Q3 c (p₁,p₂))=∑ q:(Q5 b).ι×(Q5 b).ι,(QR b).Q3 v q*((Jj u e1 e0 d w).toMap.Q3 q.1 p₁*(Jj u e1 e0 d w).toMap.Q3 q.2 p₂);rw[WI,Xb]
 cases p₁ with
 | inl m₁=>
  cases p₂ with
  | inl m₂=>
   simp only[JL,Jj,ZM,Qz,QR,Xe,X5,Xo]
   symm;refine VT fun q₁ _=>VT fun q₂ _=>?_
   cases q₁ <;> cases q₂ <;> simp
  | inr k₂=>
   have hL:((∑ x:Fin (a*b+b-1),(JL ha u e1 e0 d w).toMap.Q3 v (Sum.inl (Sum.inl x))*(ZM ha u).Q3 (Sum.inl (Sum.inl x)) (Sum.inl m₁,Sum.inr k₂))+(∑ x:Fin (a*b+1),(JL ha u e1 e0 d w).toMap.Q3 v (Sum.inl (Sum.inr x))*(ZM ha u).Q3 (Sum.inl (Sum.inr x)) (Sum.inl m₁,Sum.inr k₂)))+(JL ha u e1 e0 d w).toMap.Q3 v (Sum.inr ())*(ZM ha u).Q3 (Sum.inr ()) (Sum.inl m₁,Sum.inr k₂)=(e1.symm (single (M:=fun _=>B) m₁ 1)).1 v*Qo a u k₂:=by
    simp only[JL,ZM,Qz,X2,X5,Xo];rw[VS m₁];simp
    ·intro m _ f;simp[f]
    ·intro e;exact (e (VQ _)).elim
   have hR:(∑ q₁:(Q5 b).ι,∑ q₂:(Q5 b).ι,(QR b).Q3 v (q₁,q₂)*((Jj u e1 e0 d w).toMap.Q3 q₁ (Sum.inl m₁)*(Jj u e1 e0 d w).toMap.Q3 q₂ (Sum.inr k₂)))=(e1.symm (single (M:=fun _=>B) m₁ 1)).1 v*Qo a u k₂:=by
    rw[W7];simp only[W7,Jj,QR,X2,Xe,X5,Xo,XK];rw[VS v]
    ·rw[Xc rfl,XR]
    ·intro j' _ f;split_ifs with h
     ·exact (f h.symm).elim
     ·simp
    ·intro e;exact (e (VQ _)).elim
   rw[hL,hR]
 | inr k₁=>
  cases p₂ with
  | inl m₂=>
   have hL:((∑ x:Fin (a*b+b-1),(JL ha u e1 e0 d w).toMap.Q3 v (Sum.inl (Sum.inl x))*(ZM ha u).Q3 (Sum.inl (Sum.inl x)) (Sum.inr k₁,Sum.inl m₂))+(∑ x:Fin (a*b+1),(JL ha u e1 e0 d w).toMap.Q3 v (Sum.inl (Sum.inr x))*(ZM ha u).Q3 (Sum.inl (Sum.inr x)) (Sum.inr k₁,Sum.inl m₂)))+(JL ha u e1 e0 d w).toMap.Q3 v (Sum.inr ())*(ZM ha u).Q3 (Sum.inr ()) (Sum.inr k₁,Sum.inl m₂)=-((e1.symm (single (M:=fun _=>B) m₂ 1)).1 v*Qo a u k₁):=by
    simp only[JL,ZM,Qz,X2,X5,Xo];rw[VS m₂]
    ·simp
    ·intro m _ f;simp[f]
    ·intro e;exact (e (VQ _)).elim
   have hR:(∑ q₁:(Q5 b).ι,∑ q₂:(Q5 b).ι,(QR b).Q3 v (q₁,q₂)*((Jj u e1 e0 d w).toMap.Q3 q₁ (Sum.inr k₁)*(Jj u e1 e0 d w).toMap.Q3 q₂ (Sum.inl m₂)))=-((e1.symm (single (M:=fun _=>B) m₂ 1)).1 v*Qo a u k₁):=by
    rw[W7];simp only[W7,Jj,QR,X2,Xe,X5,Xo,XK];rw[VS v]
    ·rw[Xc rfl];ring
    ·intro j' _ f;split_ifs with h
     ·exact (f h.symm).elim
     ·simp
    ·intro e;exact (e (VQ _)).elim
   rw[hL,hR]
  | inr k₂=>
   simp only[JL,Jj,ZM,Qz,QR,X2,Xe,X5,Xo]
   symm;refine VT fun q₁ _=>VT fun q₂ _=>?_
   cases q₁ <;> cases q₂ <;> simp
end LocalEquivs
end ConcreteComplexes
end
end M4c
end
section
namespace M42
open M1 M3 M4a M4c
section
open scoped Classical
section Ext0Bridge
variable {A:Type} [VO A][Algebra VP A]
def QO (C:Q7 A) (n:ℤ) (v:Zo C n->A):C.ι->A:=fun x=>if h:C.deg x=n then v ⟨x,h⟩ else 0
lemma W3 {C:Q7 A} {n:ℤ} (v:Zo C n->A) {x:C.ι} (h:C.deg x=n):QO C n v x=v ⟨x,h⟩:=X6 h
lemma Z4 {C:Q7 A} {n:ℤ} (v:Zo C n->A) {x:C.ι} (h:C.deg x≠n):QO C n v x=0:=X7 h
lemma Jd (C:Q7 A) (n:ℤ):Injective (QO (A:=A) C n):=by
 intro z q h;funext x;have hx:=X4 h x.1
 rwa [W3 z x.2,W3 q x.2] at hx
lemma Vp (C:Q7 A) (n:ℤ):QO (A:=A) C n 0=0:=by funext x;simp[QO]
lemma Vu {C:Q7 A} {n:ℤ} (v w:Zo C n->A):QO C n (v+w)=QO C n v+QO C n w:=by funext x;simp only[QO,qF];split_ifs <;> simp
lemma Vt {C:Q7 A} {n:ℤ} (v w:Zo C n->A):QO C n (v-w)=QO C n v-QO C n w:=by funext x;simp only[QO,Pi.sub_apply];split_ifs <;> simp
lemma Vq {C:Q7 A} {n:ℤ} (c:A) (v:Zo C n->A):QO C n (c•v)=c•QO C n v:=by funext x;simp only[QO,qi];split_ifs <;> simp
lemma UY {C:Q7 A} {n:ℤ} (c:VP) (v:Zo C n->A):QO C n (c•v)=c•QO C n v:=by funext x;simp only[QO,qi];split_ifs <;> simp
lemma Jk {C D:Q7 A} (f:Q0 C D) (n:ℤ) (v:Zo C n->A):QO D n (f.eval n v)=f.QK (QO C n v):=by
 funext y
 by_cases hy:D.deg y=n
 ·rw[W3 _ hy];simp only[Q0.eval,Q0.QK,LinearMap.coe_mk,AddHom.coe_mk];symm
  refine (YT C n (fun x=>f.Q3 y x*QO C n v x) fun x q=>?_).symm.trans ?_
  ·rw[Z4 v q,Xe]
  ·refine VR rfl fun x _=>?_
   rw[W3 v x.2]
 ·rw[Z4 _ hy];simp only[Q0.QK,LinearMap.coe_mk,AddHom.coe_mk];symm
  refine VT fun x _=>?_
  by_cases hx:C.deg x=n
  ·rw[f.QW y x (by omega),X2]
  ·rw[Z4 v hx,Xe]
lemma UD {C:Q7 A} {n:ℤ} (x:Zo C n) (c:A):QO C n (single x c)=single x.1 c:=by
 funext y
 by_cases hy:C.deg y=n
 ·rw[W3 _ hy]
  by_cases q:y=x.1
  ·subst q;simp
  ·have z:(⟨y,hy⟩:Zo C n)≠x:=fun h=>q (VV Subtype.val h);rw[Xv z,Xv q]
 ·rw[Z4 _ hy,Xv (fun h=>hy (by rw[h];exact x.2))]
lemma Jv {C:Q7 A} {r:ℕ} (q:VJ (Fin r)) (F:(Fin r->C.ι)->A) (s:Fin r->C.ι):QU (C:=C) q F s=V (C:=C) q (s∘q)•F (s∘q):=rfl
lemma Wj {C:Q7 A} {r:ℕ} {n:ℤ} (q:VJ (Fin r)) (v:Zo (C.O r) n->A) (s:Fin r->C.ι):QU (C:=C) q (QO (C.O r) n v) s=V (C:=C) q (s∘q)•QO (C.O r) n v (s∘q):=rfl
lemma Zb {C:Q7 A} {r:ℕ} (q:VJ (Fin r)) (u:Fin r->C.ι):V (C:=C) q u*V (C:=C) q u=1:=by
 simp only[V,<-Xq]
 exact qc fun p _=>by split_ifs <;> [exact Zf _;exact XL 1]
lemma Wz {C:Q7 A} {r:ℕ} (x:Fin r->C.ι) (q:VJ (Fin r)):(C.O r).deg (x∘q)=(C.O r).deg x:=q7 q (fun k=>C.deg (x k))
def JX {C:Q7 A} {p:Q0 C C} {n:ℤ} (c:A) (v:(QA C p).obj n):(QA C p).obj n:=⟨c•v.1,by change p.eval n (c•v.1)=c•v.1;rw[Xg,v.2]⟩
lemma WA {C D:Q7 A} {pC:Q0 C C} {pD:Q0 D D} (f:Q0 C D) (q:pD.comp f=f.comp pC) {n:ℤ} (c:A) (v:(QA C pC).obj n):(ZI f q).f n (JX c v)=JX c ((ZI f q).f n v):=VW (LinearMap.map_smul (f.eval n) c v.1)
lemma JE {C:Q7 A} {p:Q0 C C} {n:ℤ} (c:A) (v:(QA C p).obj n) (x:C.ι):QO C n (JX c v).1 x=c*QO C n v.1 x:=by change QO C n (c•v.1) x=c*QO C n v.1 x;rw[Vq,qi,XV]
lemma Wl {C:Q7 A} {p:Q0 C C} {n:ℤ}:QO C n (0:(QA C p).obj n).1=0:=Vp C n
lemma UC {C:Q7 A} {p:Q0 C C} {n:ℤ} (v w:(QA C p).obj n):QO C n (v+w).1=QO C n v.1+QO C n w.1:=Vu v.1 w.1
lemma UB {C:Q7 A} {p:Q0 C C} {n:ℤ} (v w:(QA C p).obj n):QO C n (v-w).1=QO C n v.1-QO C n w.1:=Vt v.1 w.1
lemma Yt {C:Q7 A} {p:Q0 C C} {n:ℤ} {ι:Type*} (S:Finset ι) (g:ι->(QA C p).obj n) (x:C.ι):QO C n (∑ i∈S,g i).1 x=∑ i∈S,QO C n (g i).1 x:=by
 induction S using cons_induction with
 | empty=>exact X4 (Wl (C:=C) (p:=p) (n:=n)) x
 | cons a s ha ih=>
  rw[XH,XH,UC,qF,ih]
end Ext0Bridge
section Naturality
variable {A:Type} [VO A][Algebra VP A]
lemma UJ (r:ℕ) {d j g n:Q7 A} (gA:Q0 d j) (gC:Q0 g n) (a:Q0 (d.tensor d) g) (v:Q0 (j.tensor j) n) (H0:gC.comp a=v.comp (gA.tensor gA)):(Q1 r gC).comp (Z0 r a)=(Z0 r v).comp ((Q1 r gA).tensor (Q1 r gA)):=by
 apply Q0.ext;intro y p;rcases p with ⟨w,z⟩
 have H4:((Q1 r gC).comp (Z0 r a)).Q3 y (w,z)=Qt (C:=d) w z•∏ k:Fin r,(gC.comp a).Q3 (y k) (w k,z k):=by
  change (∑ c:Fin r->g.ι,(Q1 r gC).Q3 y c*(Z0 r a).Q3 c (w,z))=_
  have hf:∀ c:Fin r->g.ι,(Q1 r gC).Q3 y c*(Z0 r a).Q3 c (w,z)=Qt (C:=d) w z•∏ k:Fin r,gC.Q3 (y k) (c k)*a.Q3 (c k) (w k,z k):=fun c=>by
   rw[JG r a c w z,qw];congr 1;change (∏ k:Fin r,gC.Q3 (y k) (c k))*(∏ k:Fin r,a.Q3 (c k) (w k,z k))=_;rw[<-Xq]
  simp_rw[hf,<-Xa]
  congr 1;have x:∀ k:Fin r,(gC.comp a).Q3 (y k) (w k,z k)=∑ c:g.ι,gC.Q3 (y k) c*a.Q3 c (w k,z k):=fun _=>rfl
  simp_rw[x]
  exact (zq (fun (k:Fin r) (c:g.ι)=>gC.Q3 (y k) c*a.Q3 c (w k,z k))).symm
 have H1:((Z0 r v).comp ((Q1 r gA).tensor (Q1 r gA))).Q3 y (w,z)=Qt (C:=d) w z•∏ k:Fin r,(v.comp (gA.tensor gA)).Q3 (y k) (w k,z k):=by
  change (∑ q:(Fin r->j.ι)×(Fin r->j.ι),(Z0 r v).Q3 y q*((Q1 r gA).Q3 q.1 w*(Q1 r gA).Q3 q.2 z))=_;rw[Xb]
  have o:∀(q₁ q₂:Fin r->j.ι),(Z0 r v).Q3 y (q₁,q₂)*((Q1 r gA).Q3 q₁ w*(Q1 r gA).Q3 q₂ z)=Qt (C:=d) w z•∏ k:Fin r,v.Q3 (y k) (q₁ k,q₂ k)*(gA.Q3 (q₁ k) (w k)*gA.Q3 (q₂ k) (z k)):=by
   intro q₁ q₂;rw[JG r v y q₁ q₂,qs]
   by_cases u:∀ k:Fin r,d.deg (w k)=j.deg (q₁ k)
   ·by_cases t:∀ k:Fin r,d.deg (z k)=j.deg (q₂ k)
    ·have H5:Qt (C:=j) q₁ q₂=Qt (C:=d) w z:=by
      simp only[Qt]
      exact Xj rfl fun p _=>by rw[<-u p.2,<-t p.1]
     rw[H5];congr 1;change (∏ k:Fin r,v.Q3 (y k) (q₁ k,q₂ k))*((∏ k:Fin r,gA.Q3 (q₁ k) (w k))*(∏ k:Fin r,gA.Q3 (q₂ k) (z k)))=_;rw[<-Xq,<-Xq]
    ·push Not at t;obtain ⟨b,f⟩:=t
     have hz:(Q1 r gA).Q3 q₂ z=0:=XF (VQ b) (gA.QW (q₂ b) (z b) f);have hz':∏ k:Fin r,v.Q3 (y k) (q₁ k,q₂ k)*(gA.Q3 (q₁ k) (w k)*gA.Q3 (q₂ k) (z k))=0:=XF (VQ b) (by rw[gA.QW (q₂ b) (z b) f,Xe,Xe]);rw[hz,Xe,Xe,X8,hz',X8]
   ·push Not at u;obtain ⟨b,f⟩:=u
    have hz:(Q1 r gA).Q3 q₁ w=0:=XF (VQ b) (gA.QW (q₁ b) (w b) f);have hz':∏ k:Fin r,v.Q3 (y k) (q₁ k,q₂ k)*(gA.Q3 (q₁ k) (w k)*gA.Q3 (q₂ k) (z k))=0:=XF (VQ b) (by rw[gA.QW (q₁ b) (w b) f,X2,Xe]);rw[hz,X2,Xe,X8,hz',X8]
  have s:(∑ q₁:Fin r->j.ι,∑ q₂:Fin r->j.ι,(Z0 r v).Q3 y (q₁,q₂)*((Q1 r gA).Q3 q₁ w*(Q1 r gA).Q3 q₂ z))=Qt (C:=d) w z•∑ q₁:Fin r->j.ι,∑ q₂:Fin r->j.ι,∏ k:Fin r,v.Q3 (y k) (q₁ k,q₂ k)*(gA.Q3 (q₁ k) (w k)*gA.Q3 (q₂ k) (z k)):=by
   rw[Xa]
   refine VR rfl fun q₁ _=>?_
   rw[Xa];exact VR rfl fun q₂ _=>o q₁ q₂
  refine s.trans ?_
  congr 1
  have l:(∏ k:Fin r,(v.comp (gA.tensor gA)).Q3 (y k) (w k,z k))=∑ q:Fin r->j.ι×j.ι,∏ k:Fin r,v.Q3 (y k) (q k)*(gA.Q3 (q k).1 (w k)*gA.Q3 (q k).2 (z k)):=by
   have m:∀ k:Fin r,(v.comp (gA.tensor gA)).Q3 (y k) (w k,z k)=∑ p:j.ι×j.ι,v.Q3 (y k) p*(gA.Q3 p.1 (w k)*gA.Q3 p.2 (z k)):=fun _=>rfl
   simp_rw[m]
   exact zq (fun (k:Fin r) (p:j.ι×j.ι)=>v.Q3 (y k) p*(gA.Q3 p.1 (w k)*gA.Q3 p.2 (z k)))
  rw[l];let e:(Fin r->j.ι)×(Fin r->j.ι)≃(Fin r->j.ι×j.ι):=(Equiv.arrowProdEquivProdArrow _ _ _).symm;let G:(Fin r->j.ι)×(Fin r->j.ι)->A:=fun q=>∏ k:Fin r,v.Q3 (y k) (q.1 k,q.2 k)*(gA.Q3 (q.1 k) (w k)*gA.Q3 (q.2 k) (z k));have h:(∑ q₁:Fin r->j.ι,∑ q₂:Fin r->j.ι,G (q₁,q₂))=∑ q:(Fin r->j.ι)×(Fin r->j.ι),G q:=(Xb G).symm;exact h.trans (jO e G _ (fun _=>rfl))
 have H2:Qt (C:=d) w z•∏ k:Fin r,(gC.comp a).Q3 (y k) (w k,z k)=Qt (C:=d) w z•∏ k:Fin r,(v.comp (gA.tensor gA)).Q3 (y k) (w k,z k):=(by rw[H0]);exact (H4.trans H2).trans H1.symm
lemma UR (r:ℕ) {f z g e:Q7 A} (gA:Q0 f z) (gC:Q0 g e) (j:Q0 (f.tensor f) g) (w:Q0 (z.tensor z) e) (m:gC.comp j=w.comp (gA.tensor gA)):(Q0.Q9 (f.O r) (Q1 r gC)).comp (adjGMap r j)=(Q0.Qi (Q1 r gA) (e.O r)).comp ((adjGMap r w).comp (Q1 r gA)):=by
 have n:=UJ r gA gC j w m;apply Q0.ext;intro q a;rcases q with ⟨v,y⟩
 have hL:((Q0.Q9 (f.O r) (Q1 r gC)).comp (adjGMap r j)).Q3 (v,y) a=((Q1 r gC).comp (Z0 r j)).Q3 y (a,v):=by
  simp only[Q0.comp,Q0.Q9,adjGMap];let fL:(f.O r).ι×(g.O r).ι->A:=fun b=>(if v=b.1 then (Q1 r gC).Q3 y b.2 else 0)*(Z0 r j).Q3 b.2 (a,b.1);change (∑ b:(f.O r).ι×(g.O r).ι,fL b)=_;rw[Xb,VS v]
  ·refine VR rfl fun c _=>?_;dsimp only[fL];rw[Xc rfl]
  ·intro x _ l;exact VT fun c _=>by dsimp only[fL];rw[X1 (q4 l),X2]
  ·intro k;exact (k (VQ _)).elim
 have hR:((Q0.Qi (Q1 r gA) (e.O r)).comp ((adjGMap r w).comp (Q1 r gA))).Q3 (v,y) a=((Z0 r w).comp ((Q1 r gA).tensor (Q1 r gA))).Q3 y (a,v):=by
  simp only[Q0.comp,Q0.Qi,adjGMap,Q0.tensor];let f1:(z.O r).ι×(e.O r).ι->A:=fun b=>(if y=b.2 then (Q1 r gA).Q3 b.1 v else 0)*(∑ c:(z.O r).ι,(Z0 r w).Q3 b.2 (c,b.1)*(Q1 r gA).Q3 c a);let f2:(z.O r).ι×(z.O r).ι->A:=fun q=>(Z0 r w).Q3 y q*((Q1 r gA).Q3 q.1 a*(Q1 r gA).Q3 q.2 v);change (∑ b:(z.O r).ι×(e.O r).ι,f1 b)=∑ q:(z.O r).ι×(z.O r).ι,f2 q;rw[Xb,Xb]
  have h:∀ x:(z.O r).ι,(∑ c:(e.O r).ι,f1 (x,c))=∑ d:(z.O r).ι,f2 (d,x):=by
   intro x;simp only[f1,f2];rw[VS y]
   ·rw[Xc rfl,Xd]
    refine VR rfl fun d _=>by ring
   ·intro c _ l;rw[X1 (q4 l),X2]
   ·intro k;exact (k (VQ _)).elim
  simp_rw[h]
  exact X9
 exact hL.trans (by rw[n];exact hR.symm)
lemma Uw (r:ℕ) {z y b q:Q7 A} (gA:Q0 z y) (gC:Q0 b q) (j:Q0 (z.tensor z) b) (w:Q0 (y.tensor y) q) (e:gC.comp j=w.comp (gA.tensor gA)):(YZ z r r gC).comp (JT r j)=(Ww r gA q r).comp ((JT r w).comp (Jl r gA)):=by
 have g:(Q0.Q9 (z.O r) (Q1 r gC)).comp (adjDivGMap r j)=(Q0.Qi (Q1 r gA) (q.O r)).comp ((adjDivGMap r w).comp (Q1 r gA)):=by
  have c:(Q0.Qi (Q1 r gA) (q.O r)).comp (Qc y r q r)=(Qc z r q r).comp (Q0.Qi (Q1 r gA) (q.O r)):=(Wr r gA q r).symm;have a:(Q0.Q9 (z.O r) (Q1 r gC)).comp (Qc z r b r)=(Qc z r q r).comp (Q0.Q9 (z.O r) (Q1 r gC)):=(Wk z r r gC).symm;simp only[adjDivGMap]
  calc (Q0.Q9 _ _).comp ((Qc z r b r).comp (adjGMap r j))
      = ((Q0.Q9 _ _).comp (Qc z r b r)).comp (adjGMap r j):=(Q0.comp_assoc _ _ _).symm
    _=((Qc z r q r).comp (Q0.Q9 _ _)).comp (adjGMap r j):=by rw[a]
    _=(Qc z r q r).comp ((Q0.Q9 _ _).comp (adjGMap r j)):=Q0.comp_assoc _ _ _
    _=(Qc z r q r).comp ((Q0.Qi _ _).comp ((adjGMap r w).comp (Q1 r gA))):=by
        rw[UR r gA gC j w e]
    _=((Qc z r q r).comp (Q0.Qi _ _)).comp ((adjGMap r w).comp (Q1 r gA)):=
        (Q0.comp_assoc _ _ _).symm
    _=((Q0.Qi _ _).comp (Qc y r q r)).comp ((adjGMap r w).comp (Q1 r gA)):=by
        rw[<-c]
    _=(Q0.Qi _ _).comp ((Qc y r q r).comp ((adjGMap r w).comp (Q1 r gA))):=
        Q0.comp_assoc _ _ _
    _=(Q0.Qi _ _).comp (((Qc y r q r).comp (adjGMap r w)).comp (Q1 r gA)):=by
        rw[Q0.comp_assoc (Qc y r q r)]
 have d:∀ {X Y:Zt} {u v:Qj X Y},(∀ n x,u.f n x=v.f n x)->u=v:=(by intro X Y u v h;cases u;cases v;simp only[Qj.mk.injEq];funext n;exact qK (h n));apply d;intro n v;apply VW;change ((Q0.Q9 (z.O r) (Q1 r gC)).eval n ((adjDivGMap r j).eval n v.1))=((Q0.Qi (Q1 r gA) (q.O r)).eval n ((adjDivGMap r w).eval n ((Q1 r gA).eval n v.1)));rw[<-Q0.eval_comp,<-Q0.eval_comp,<-Q0.eval_comp,g,Q0.comp_assoc]
end Naturality
section SplitCoords
variable {B:Type} [VO B][Algebra VP B]
def Jp {b r:ℕ} (x:Fin r->(Q5 (A:=B) b).ι):Finset (Fin (b-1)):=univ.filter fun j=>∃ t:Fin r,x t=Sum.inl j
def QI (b r:ℕ) (I:Finset (Fin (b-1))) (_hI:I.card<=r):Fin r->(Q5 (A:=B) b).ι:=fun t=>if ht:t.val < I.card then Sum.inl (I.orderEmbOfFin rfl ⟨t.val,ht⟩) else Sum.inr ()
lemma J8 {b r:ℕ} (I:Finset (Fin (b-1))) (hI:I.card<=r) {t:Fin r} (ht:t.val < I.card):QI (B:=B) b r I hI t=Sum.inl (I.orderEmbOfFin rfl ⟨t.val,ht⟩):=X6 ht
lemma QV {b r:ℕ} (I:Finset (Fin (b-1))) (hI:I.card<=r) {t:Fin r} (ht:¬t.val < I.card):QI (B:=B) b r I hI t=Sum.inr ():=X7 ht
lemma Vk {b r:ℕ} {I J:Finset (Fin (b-1))} {hI:I.card<=r} {hJ:J.card<=r} (h:I=J):QI (B:=B) b r I hI=QI (B:=B) b r J hJ:=by subst h;rfl
lemma Yc {b:ℕ} (j q:Fin (b-1)):(QR (A:=B) b).Q3 j (Sum.inl q,Sum.inr ())=if j=q then 1 else 0:=by
 by_cases h:j=q
 ·exact (Xc h).trans (Xc h).symm
 ·exact (X1 h).trans (X1 h).symm
lemma Yb {b:ℕ} (j q:Fin (b-1)):(QR (A:=B) b).Q3 j (Sum.inr (),Sum.inl q)=if j=q then -1 else 0:=by
 by_cases h:j=q
 ·exact (Xc h).trans (Xc h).symm
 ·exact (X1 h).trans (X1 h).symm
lemma Yd {b:ℕ} (j z q:Fin (b-1)):(QR (A:=B) b).Q3 j (Sum.inl z,Sum.inl q)=0:=rfl
lemma Ku {b:ℕ} (j:Fin (b-1)):(QR (A:=B) b).Q3 j (Sum.inr (),Sum.inr ())=0:=rfl
lemma YP (b r:ℕ) (I:Finset (Fin (b-1))) (hI:I.card<=r):((Q5 (A:=B) b).O r).deg (QI b r I hI)=-(I.card:ℤ):=by
 simp only[Q7.O,QI,Q5]
 have h1:(∑ t:Fin r,Sum.elim (fun _=>(-1:ℤ)) (fun _=>(0:ℤ)) (if ht:t.val < I.card then Sum.inl (I.orderEmbOfFin rfl ⟨t.val,ht⟩) else Sum.inr ()))=∑ t:Fin r,if t.val < I.card then (-1:ℤ) else 0:=by
  refine VR rfl fun t _=>?_
  split_ifs <;> rfl
 rw[h1,<-jt]
 have q:(univ.filter (fun t:Fin r=>t.val < I.card)).card=I.card:=by
  have z:univ.filter (fun t:Fin r=>t.val < I.card)=univ.map ⟨fun k:Fin I.card=>⟨k.val,lt_of_lt_of_le k.isLt hI⟩,fun a b h=>XS (by simpa using VV Fin.val h)⟩:=(by ext t;simp only[X3,VQ,true_and,qo];exact ⟨fun ht=>⟨⟨t.val,ht⟩,rfl⟩,fun ⟨k,hk⟩=>hk ▸ k.isLt⟩);rw[z,qZ,XP,Xn]
 simp[q]
lemma UV (b r:ℕ) (I:Finset (Fin (b-1))) (hI:I.card<=r):Jp (QI (B:=B) b r I hI)=I:=by
 ext j;rw[Jp,X3];constructor
 ·rintro ⟨_,t,ht⟩
  by_cases h:t.val < I.card
  ·rw[J8 I hI h] at ht;have hj:=qe ht;rw[<-hj];exact Xi I rfl _
  ·rw[QV I hI h] at ht;exact nomatch ht
 ·intro hj;refine ⟨VQ _,?_⟩;have q:j∈Set.range (I.orderEmbOfFin rfl):=(by rw[q3];exact hj);obtain ⟨k,hk⟩:=q;refine ⟨⟨k.val,lt_of_lt_of_le k.isLt hI⟩,?_⟩;rw[J8 I hI k.isLt];exact VV Sum.inl hk
lemma Wq {C:Q7 B} {r:ℕ} (x:Fin r->C.ι) {z q:Fin r} (l:z≠q) (v:x z=x q) (y:C.deg (x z)=-1):V (C:=C) (Equiv.swap z q) x=-1:=by
 wlog hlt:z < q generalizing z q
 ·rw[Equiv.swap_comm];exact this l.symm v.symm (v ▸ y) (lt_of_le_of_ne (le_of_not_gt hlt) l.symm)
 simp only[V];let S:Finset (Fin r×Fin r):=(Z9 r).filter fun p=>Equiv.swap z q p.2 < Equiv.swap z q p.1;have d:(∏ p∈Z9 r,if Equiv.swap z q p.2 < Equiv.swap z q p.1 then Q8 (C.deg (x p.1)*C.deg (x p.2)) else 1)=∏ p∈S,Q8 (C.deg (x p.1)*C.deg (x p.2)):=(qW _ _).symm;rw[d];let M:Finset (Fin r):=univ.filter fun k=>z < k/\k < q
 have hS:S=insert (z,q) (M.image (fun k=>(z,k)) ∪ M.image (fun k=>(k,q))):=by
  ext ⟨a,b⟩;simp only[S,M,Z9,X3,VQ,true_and,XN,qq,qA,zD];constructor
  ·rintro ⟨⟨_,hab⟩,hinv⟩
   by_cases o:a=z
   ·subst o
    by_cases j:b=q
    ·left;exact ⟨rfl,j⟩
    ·right;left;refine ⟨b,⟨hab,?_⟩,rfl,rfl⟩;rw[qn,XA (ne_of_gt hab) j] at hinv;exact hinv
   ·by_cases n:a=q
    ·subst n;rw[XJ,XA (ne_of_gt (lt_trans hlt hab)) (ne_of_gt hab)] at hinv;omega
    ·rw[XA o n] at hinv
     by_cases m:b=z
     ·subst m;rw[qn] at hinv;omega
     ·by_cases j:b=q
      ·subst j;rw[XJ] at hinv;right;right;exact ⟨a,⟨hinv,hab⟩,rfl,rfl⟩
      ·rw[XA m j] at hinv;omega
  ·rintro (⟨rfl,rfl⟩|⟨k,⟨h1,h2⟩,rfl,rfl⟩|⟨k,⟨h1,h2⟩,rfl,rfl⟩)
   ·rw[qn,XJ];exact ⟨⟨Finset.mem_product.2 ⟨VQ _,VQ _⟩,hlt⟩,hlt⟩
   ·rw[qn,XA (ne_of_gt h1) (ne_of_lt h2)];exact ⟨⟨Finset.mem_product.2 ⟨VQ _,VQ _⟩,h1⟩,h2⟩
   ·rw[XJ,XA (ne_of_gt h1) (ne_of_lt h2)];exact ⟨⟨Finset.mem_product.2 ⟨VQ _,VQ _⟩,h2⟩,h1⟩
 have w:(z,q)∉M.image (fun k=>(z,k)) ∪ M.image (fun k=>(k,q)):=(by simp only[M,qq,qA,X3,VQ,true_and,zD,not_or,not_exists,not_and];exact ⟨fun k hk h=>ne_of_lt hk.2 h,fun k hk h _=>ne_of_gt hk.1 h⟩)
 have e:Disjoint (M.image (fun k=>(z,k))) (M.image (fun k=>(k,q))):=by
  rw[z3];intro p g f;simp only[M,qA,X3,VQ,true_and] at g f;rcases g with ⟨t,⟨h1,_⟩,rfl⟩;rcases f with ⟨s,⟨h2,_⟩,heqp⟩
  have:=VV Prod.fst heqp;dsimp at this;omega
 rw[hS,Finset.prod_insert w,ju e];rw[w8 (fun a _ b _ h=>(Prod.mk.inj h).2),w8 (fun a _ b _ h=>(Prod.mk.inj h).1)];rw[<-Xq]
 have c:∏ k∈M,Q8 (C.deg (x z)*C.deg (x k))*Q8 (C.deg (x k)*C.deg (x q))=1:=qc fun k _=>by rw[<-v,XQ (C.deg (x k)),Zf]
 rw[c,XL,<-v,y];simp[Q8]
lemma ZD {b r:ℕ} {F:(Fin r->(Q5 (A:=B) b).ι)->B}
  (hF:∀ f:VJ (Fin r),QU (C:=Q5 b) f F=F)
  {x:Fin r->(Q5 (A:=B) b).ι} {z q:Fin r} {j:Fin (b-1)}
  (d:z≠q) (h1:x z=Sum.inl j) (h2:x q=Sum.inl j):F x=0:=by
 have w:=X4 (hF (Equiv.swap z q)) x;rw[Jv] at w
 have v:x∘↑(Equiv.swap z q)=x:=by
  funext t;simp only[Function.comp_apply]
  by_cases a:t=z
  ·subst a;rw[qn,h1,h2]
  ·by_cases y:t=q
   ·subst y;rw[XJ,h1,h2]
   ·rw[XA a y]
 rw[v] at w;have c:V (C:=Q5 (A:=B) b) (Equiv.swap z q) x=-1:=Wq x d (h1.trans h2.symm) (by simp[Q5,h1]);rw[c,neg_one_smul] at w
 have e:((2:VP)•F x)=0:=by
  have:(2:VP)=1+1:=by norm_num
  rw[this,qY,Xu];linear_combination -w
 have:=VV ((2:VP)⁻¹•·) e
 simpa [Xl] using this
lemma Jx {b r:ℕ} {F:(Fin r->(QE (A:=B) b).ι)->B}
  (hF:∀ h:VJ (Fin r),QU (C:=QE b) h F=F)
  {y:Fin r->(QE (A:=B) b).ι} (j:¬Injective y):F y=0:=by
 unfold Injective at j;push Not at j
 obtain ⟨z,q,v,f⟩:=j;have w:=X4 (hF (Equiv.swap z q)) y;rw[Jv] at w
 have a:y∘↑(Equiv.swap z q)=y:=by
  funext t;simp only[Function.comp_apply]
  by_cases d:t=z
  ·subst d;rw[qn,v]
  ·by_cases c:t=q
   ·subst c;rw[XJ,v]
   ·rw[XA d c]
 rw[a] at w;have e:V (C:=QE (A:=B) b) (Equiv.swap z q) y=-1:=Wq y f v rfl;rw[e,neg_one_smul] at w
 have g:((2:VP)•F y)=0:=by
  have:(2:VP)=1+1:=by norm_num
  rw[this,qY,Xu];linear_combination -w
 have:=VV ((2:VP)⁻¹•·) g
 simpa [Xl] using this
lemma ZE {C:Q7 B} {r:ℕ} {n:ℤ} (F:(Zu C r).obj n) (z:VJ (Fin r)):QU (C:=C) z (QO (C.O r) n F.1)=QO (C.O r) n F.1:=by
 have q:(W C r).QK (QO (C.O r) n F.1)=QO (C.O r) n F.1:=(by rw[<-Jk,F.2]);rw[<-q,Zj];exact JC C r z (QO (C.O r) n F.1)
lemma Zp {q w:Q7 B} {z j:ℕ} {n:ℤ} (G:(Zh q z w j).obj n):(∀ m:VJ (Fin z),∀(x:Fin z->q.ι) (y:Fin j->w.ι),V (C:=q) m (x∘m)•QO ((q.O z).hom (w.O j)) n G.1 (x∘m,y)=QO ((q.O z).hom (w.O j)) n G.1 (x,y)) ∧
  (∀ a:VJ (Fin j),∀(x:Fin z->q.ι) (y:Fin j->w.ι),V (C:=w) a (y∘a)•QO ((q.O z).hom (w.O j)) n G.1 (x,y∘a)=QO ((q.O z).hom (w.O j)) n G.1 (x,y)):=by
 set g:=QO ((q.O z).hom (w.O j)) n G.1;have e:(Qc q z w j).QK g=g:=(by rw[<-Jk,G.2])
 have r:(Q0.Q9 (q.O z) (W w j)).QK g=g:=by
  have hp:(Q0.Q9 (q.O z) (W w j)).comp (Qc q z w j)=Qc q z w j:=(by simp only[Qc,<-Q0.comp_assoc,<-Q0.homPost_comp,QZ])
  calc (Q0.Q9 _ _).QK g
      = (Q0.Q9 _ _).QK ((Qc q z w j).QK g):=by rw[e]
    _=((Q0.Q9 _ _).comp (Qc q z w j)).QK g:=(Q0.evalTot_comp _ _ _).symm
    _=g:=by rw[hp,e]
 have t:(Q0.Qi (W q z) (w.O j)).QK g=g:=by
  have hp:(Q0.Qi (W q z) (w.O j)).comp (Qc q z w j)=Qc q z w j:=by
   simp only[Qc]
   calc (Q0.Qi _ _).comp ((Q0.Q9 _ _).comp (Q0.Qi _ _))
       = ((Q0.Qi _ _).comp (Q0.Q9 _ _)).comp (Q0.Qi _ _):=(Q0.comp_assoc _ _ _).symm
     _=((Q0.Q9 _ _).comp (Q0.Qi _ _)).comp (Q0.Qi _ _):=by
         rw[<-Q0.homPost_comm_homPre]
     _=(Q0.Q9 _ _).comp ((Q0.Qi _ _).comp (Q0.Qi _ _)):=Q0.comp_assoc _ _ _
     _=(Q0.Q9 _ _).comp (Q0.Qi _ _):=by rw[<-Q0.homPre_comp,QZ]
  calc (Q0.Qi _ _).QK g
      = (Q0.Qi _ _).QK ((Qc q z w j).QK g):=by rw[e]
    _=((Q0.Qi _ _).comp (Qc q z w j)).QK g:=(Q0.evalTot_comp _ _ _).symm
    _=g:=by rw[hp,e]
 constructor
 ·intro m (x:(q.O z).ι) (y:(w.O j).ι)
  have b:∀ u:(q.O z).ι,(Q0.Qi (W q z) (w.O j)).QK g (u,y)=Zn q z (fun x':(q.O z).ι=>g (x',y)) u:=by
   intro u;simp only[Q0.QK,Q0.Qi,LinearMap.coe_mk,AddHom.coe_mk];let fP:(q.O z).ι×(w.O j).ι->B:=fun c=>(if y=c.2 then (W q z).Q3 c.1 u else 0)*g c;change (∑ c:(q.O z).ι×(w.O j).ι,fP c)=_;rw[Xb]
   have h2:(∑ x':(q.O z).ι,∑ y':(w.O j).ι,fP (x',y'))=∑ x':(q.O z).ι,(W q z).Q3 x' u*g (x',y):=by
    refine VR rfl fun x' _=>?_
    rw[VS y]
    ·dsimp only[fP];rw[Xc rfl]
    ·intro y' _ h;dsimp only[fP];rw[X1 (q4 h),X2]
    ·intro f;exact (f (VQ _)).elim
   rw[h2];let gy:(Fin z->q.ι)->B:=fun x'=>g (x',y);change (∑ x':(q.O z).ι,(W q z).Q3 x' u*gy x')=Zn q z gy u;rw[show Zn q z gy u=((factorial z:VP)⁻¹)•∑ a:VJ (Fin z),V (C:=q) a (u∘a)•gy (u∘a) from W8 q z gy u];simp only[W,Xa,Xk];rw[X9];rw[<-q7 (Equiv.inv (VJ (Fin z)))]
   refine VR rfl fun a _=>?_
   let s:(q.O z).ι:=u∘a;rw[VS s]
   ·have l:s∘↑(a⁻¹)=u:=by funext k;change u (a (a.symm k))=u k;simp
    have p:V (C:=q) a⁻¹ u=V (C:=q) a (u∘a):=by
     have hm:=Jc (C:=q) a⁻¹ a (u∘a);rw[inv_mul_cancel,Wa] at hm;have hc':(u∘a)∘a.symm=u:=l;rw[hc'] at hm
     have:=VV (·*V (C:=q) a (u∘a)) hm
     rw[XR,XO,Zb,XL] at this;exact this.symm
    simp only[jS];rw[Xc l,p,qs];simp only[VX];rfl
   ·intro x' _ h
    rw[X1];· simp
    intro H0;apply h;funext k
    have:=X4 H0 (a k)
    change x' (a.symm (a k))=u (a k) at this;rwa [XW] at this
   ·intro f;exact (f (VQ _)).elim
  have d:=X4 (JC q z m (fun x':(q.O z).ι=>g (x',y))) x;change V (C:=q) m (x∘m)•Zn q z (fun x':(q.O z).ι=>g (x',y)) (x∘m)=Zn q z (fun x':(q.O z).ι=>g (x',y)) x at d;rw[<-b (x∘m),<-b x,t] at d;exact d
 ·intro a (x:(q.O z).ι) (y:(w.O j).ι)
  have b:∀ v:(w.O j).ι,(Q0.Q9 (q.O z) (W w j)).QK g (x,v)=Zn w j (fun y':(w.O j).ι=>g (x,y')) v:=by
   intro v;simp only[Q0.QK,Q0.Q9,LinearMap.coe_mk,AddHom.coe_mk];let fQ:(q.O z).ι×(w.O j).ι->B:=fun c=>(if x=c.1 then (W w j).Q3 v c.2 else 0)*g c;change (∑ c:(q.O z).ι×(w.O j).ι,fQ c)=_;rw[Xb,VS x]
   ·have o:(∑ y':(w.O j).ι,fQ (x,y'))=∑ y':(w.O j).ι,(W w j).Q3 v y'*g (x,y'):=VR rfl fun y' _=>by dsimp only[fQ];rw[Xc rfl]
    rw[o];exact X4 (Zj w j (fun y':(w.O j).ι=>g (x,y'))) v
   ·intro x' _ h;exact VT fun y' _=>by dsimp only[fQ];rw[X1 (q4 h),X2]
   ·intro f;exact (f (VQ _)).elim
  have d:=X4 (JC w j a (fun y':(w.O j).ι=>g (x,y'))) y;change V (C:=w) a (y∘a)•Zn w j (fun y':(w.O j).ι=>g (x,y')) (y∘a)=Zn w j (fun y':(w.O j).ι=>g (x,y')) y at d;rw[<-b (y∘a),<-b y,r] at d;exact d
lemma JP {b r:ℕ} (x:Fin r->(Q5 (A:=B) b).ι)
  (s:∀ y v j,x y=Sum.inl j->x v=Sum.inl j->y=v):
  ∃(Hd:(Jp x).card<=r) (σ:VJ (Fin r)),x=QI b r (Jp x) Hd∘σ:=by
 let q:Finset (Fin r):=univ.filter fun t=>∃ j,x t=Sum.inl j;let w:Finset (Fin r):=univ.filter fun t=>x t=Sum.inr ()
 have H2:(Jp x).card=q.card:=by
  apply Finset.card_bij (fun j hj=>Classical.choose (X3.1 hj).2)
  ·intro j hj;simp only[q,X3,VQ,true_and];exact ⟨j,XU (X3.1 hj).2⟩
  ·intro Hn Hc Hm Hb l;have h1:=XU (X3.1 Hc).2;have h2:=XU (X3.1 Hb).2;rw[l] at h1;exact qe (h1.symm.trans h2)
  ·intro t ht;simp only[q,X3,VQ,true_and] at ht;obtain ⟨j,hj⟩:=ht;have H6:j∈Jp x:=X3.2 ⟨VQ _,⟨t,hj⟩⟩;exact ⟨j,H6,s _ _ j (XU (X3.1 H6).2) hj⟩
 have z:(Jp x).card<=r:=(by rw[H2];exact zg (qm _) (by simp));let e:Finset (Fin r):=univ.filter fun k=>k.val < (Jp x).card;let g:Finset (Fin r):=univ.filter fun k=>(Jp x).card<=k.val
 have He:e.card=(Jp x).card:=by
  have l:e=univ.map ⟨fun k:Fin (Jp x).card=>⟨k.val,lt_of_lt_of_le k.isLt z⟩,fun a b h=>XS (by simpa using VV Fin.val h)⟩:=(by ext k;simp only[e,X3,VQ,true_and,qo];exact ⟨fun hk=>⟨⟨k.val,hk⟩,rfl⟩,fun ⟨m,hm⟩=>hm ▸ m.isLt⟩);rw[l,qZ,XP,Xn]
 have Ha:Disjoint q w:=(by rw[z3];intro t h1 h2;simp only[q,w,X3,VQ,true_and] at h1 h2;obtain ⟨j,hj⟩:=h1;rw[hj] at h2;exact nomatch h2)
 have c:q ∪ w=Finset.univ:=by
  ext t;simp only[q,w,qq,X3,VQ,true_and,iff_true]
  cases H4:x t with
  | inl j=>left;exact ⟨j,rfl⟩
  | inr u=>cases u;right;rfl
 have H9:Disjoint e g:=(by rw[z3];intro k h1 h2;simp only[e,g,X3,VQ,true_and] at h1 h2;omega);have H5:e ∪ g=Finset.univ:=(by ext k;simp only[e,g,qq,X3,VQ,true_and,iff_true];omega);have p:w.card=g.card:=(by have h1:=jE Ha;have h2:=jE H9;rw[c,XP,Xn] at h1;rw[H5,XP,Xn] at h2;omega);have H1:Fintype.card {t // t∈w}=Fintype.card {k // k∈g}:=(by simp[zr,p]);let d:{t // t∈w}≃{k // k∈g}:=Fintype.equivOfCardEq H1
 let f:Fin r->Fin r:=fun t=>if ht:t∈q then
   let j:=Classical.choose (X3.1 ht).2;have hj:j∈Jp x:=X3.2 ⟨VQ _,⟨t,XU (X3.1 ht).2⟩⟩;let o:=(orderIsoOfFin (Jp x) rfl).symm ⟨j,hj⟩
   ⟨o.val,lt_of_lt_of_le o.isLt z⟩
  else (d ⟨t,(qq.1 (c.symm ▸ VQ t)).resolve_left ht⟩).1
 have H8:Injective f:=by
  intro y v l
  by_cases h1:y∈q
  ·by_cases h2:v∈q
   ·simp only[f,X6 h1,X6 h2] at l;have Hg:=VV Fin.val l;have H7:=(orderIsoOfFin (Jp x) rfl).symm.injective (XS Hg);have hj:Classical.choose (X3.1 h1).2=Classical.choose (X3.1 h2).2:=VV Subtype.val H7
    exact s y v _ (XU (X3.1 h1).2)
     (hj ▸ XU (X3.1 h2).2)
   ·have Hh:(f y).val < (Jp x).card:=by
     simp only[f,X6 h1];exact ((orderIsoOfFin (Jp x) rfl).symm _).isLt
    have Hp:(Jp x).card<=(f v).val:=(by simp only[f,X7 h2];exact (X3.1 (d _).2).2);rw[l] at Hh;omega
  ·by_cases h2:v∈q
   ·have Hj:(Jp x).card<=(f y).val:=by
     simp only[f,X7 h1];exact (X3.1 (d _).2).2
    have Ho:(f v).val < (Jp x).card:=(by simp only[f,X6 h2];exact ((orderIsoOfFin (Jp x) rfl).symm _).isLt);rw[l] at Hj;omega
   ·simp only[f,X7 h1,X7 h2] at l;exact VV Subtype.val (d.injective (VW l))
 let σ:VJ (Fin r):=ofBijective f (Finite.injective_iff_bijective.1 H8);refine ⟨z,σ,?_⟩;funext t;have Hf:σ t=f t:=rfl;change x t=QI b r (Jp x) z (σ t);rw[Hf]
 by_cases ht:t∈q
 ·let j:=Classical.choose (X3.1 ht).2;have H4:x t=Sum.inl j:=XU (X3.1 ht).2;have hj:j∈Jp x:=X3.2 ⟨VQ _,⟨t,H4⟩⟩;let o:=(orderIsoOfFin (Jp x) rfl).symm ⟨j,hj⟩
  have n:(f t).val=o.val:=by simp[f,X6 ht,o,j]
  have Hi:(f t).val < (Jp x).card:=n ▸ o.isLt;rw[J8 (Jp x) z Hi,H4];congr 1;have Hk:(⟨(f t).val,Hi⟩:Fin (Jp x).card)=o:=XS n;rw[Hk];exact (VV Subtype.val ((orderIsoOfFin (Jp x) rfl).apply_symm_apply ⟨j,hj⟩)).symm
 ·have H0:t∈w:=(qq.1 (c.symm ▸ VQ t)).resolve_left ht;have H4:x t=Sum.inr ():=(X3.1 H0).2;have Hl:(Jp x).card<=(f t).val:=(by simp only[f,X7 ht];exact (X3.1 (d _).2).2);rw[QV (Jp x) z (not_lt.2 Hl),H4]
lemma Yy {b r:ℕ} (I J:Finset (Fin (b-1))) (hI:I.card<=r) (hJ:J.card<=r):Zn (Q5 (A:=B) b) r (single (QI b r I hI) (1:B)) (QI b r J hJ)=if I=J then (((factorial (r-I.card):VP)/(factorial r:VP)):VP)•(1:B) else 0:=by
 rw[W8]
 by_cases H0:I=J
 ·subst H0;rw[Xc rfl];let H:Finset (VJ (Fin r)):=univ.filter fun q=>QI (B:=B) b r I hI∘q=QI b r I hI
  have H4:(∑ q:VJ (Fin r),V (C:=Q5 (A:=B) b) q (QI (B:=B) b r I hI∘q)•single (M:=fun _=>B) (QI (B:=B) b r I hI) (1:B) (QI (B:=B) b r I hI∘q))=(H.card:VP)•(1:B):=by
   have n:∀ q:VJ (Fin r),V (C:=Q5 (A:=B) b) q (QI (B:=B) b r I hI∘q)•single (M:=fun _=>B) (QI (B:=B) b r I hI) (1:B) (QI (B:=B) b r I hI∘q)=if q∈H then (1:B) else 0:=by
    intro q
    by_cases a:q∈H
    ·have v:QI (B:=B) b r I hI∘q=QI b r I hI:=(X3.1 a).2;rw[Xc a,v,jN]
     have m:∀ t:Fin r,t.val < I.card->q t=t:=by
      intro t ht;have z:=X4 v t;rw[Function.comp_apply,J8 I hI ht] at z
      by_cases y:(q t).val < I.card
      ·rw[J8 I hI y] at z;exact XS (by have:=VV Fin.val ((I.orderEmbOfFin rfl).injective (qe z));exact this)
      ·rw[QV I hI y] at z;exact nomatch z
     have o:V (C:=Q5 (A:=B) b) q (QI b r I hI)=1:=by
      simp only[V]
      refine qc fun p hp=>?_
      have c:p.1 < p.2:=(X3.1 hp).2;split_ifs with hinv
      ·have u:I.card<=p.2.val:=by
        by_contra hlt;push Not at hlt
        have H5:p.1.val < I.card:=lt_trans c hlt;rw[m p.1 H5,m p.2 hlt] at hinv;exact not_lt_of_gt c hinv
       have x:(Q5 (A:=B) b).deg (QI b r I hI p.2)=0:=(by rw[QV I hI (not_lt.2 u)];rfl);rw[x,Xe,Wo]
      ·rfl
     rw[o,Xu]
    ·have s:QI (B:=B) b r I hI∘q≠QI b r I hI:=fun h=>a (X3.2 ⟨VQ _,h⟩);rw[X1 a,Xv s,X8]
   simp_rw[n,Finset.sum_boole,jd,j7]
   rw[VX,XL,jV]
  have f:H.card=factorial (r-I.card):=by
   let e:{q:VJ (Fin r) // q∈H}≃VJ (Fin (r-I.card)):=
    {toFun:=fun ⟨q,a⟩=>
      have v:QI (B:=B) b r I hI∘q=QI b r I hI:=(X3.1 a).2;have w:∀ t:Fin r,I.card<=t.val->I.card<=(q t).val:=(by intro t ht;by_contra hlt;push Not at hlt;have z:=X4 v t;rw[Function.comp_apply,J8 I hI hlt,QV I hI (not_lt.2 ht)] at z;exact nomatch z)
      ofBijective (fun k:Fin (r-I.card)=>⟨(q ⟨I.card+k.val,by omega⟩).val-I.card,by
        have:=(q ⟨I.card+k.val,by omega⟩).isLt
        have u:=w ⟨I.card+k.val,by omega⟩ (by dsimp;omega)
        omega⟩)
       (Finite.injective_iff_bijective.1 fun l g h=>by
        have h1:=w ⟨I.card+l.val,by omega⟩ (by dsimp;omega);have h2:=w ⟨I.card+g.val,by omega⟩ (by dsimp;omega)
        have hv:(q ⟨I.card+l.val,by omega⟩).val=(q ⟨I.card+g.val,by omega⟩).val:=by
         have:=VV Fin.val h;dsimp at this;omega
        have:=q.injective (XS hv)
        exact XS (by have:=VV Fin.val this;dsimp at this;omega))
     invFun:=fun τ=>⟨ofBijective (fun t:Fin r=>if ht:t.val < I.card then t else ⟨I.card+(τ ⟨t.val-I.card,by omega⟩).val,by
         have:=(τ ⟨t.val-I.card,by omega⟩).isLt;omega⟩)
       (Finite.injective_iff_bijective.1 fun H2 H1 h=>by
        split_ifs at h with h1 h2 h2
        ·exact h
        ·have:=VV Fin.val h;dsimp at this;omega
        ·have:=VV Fin.val h;dsimp at this;omega
        ·have hv:(τ ⟨H2.val-I.card,by omega⟩).val=(τ ⟨H1.val-I.card,by omega⟩).val:=by
          have:=VV Fin.val h;dsimp at this;omega
         have:=τ.injective (XS hv)
         exact XS (by have:=VV Fin.val this;dsimp at this;omega)),
       X3.2 ⟨VQ _,by
        funext t;simp only[Function.comp_apply,jo]
        by_cases ht:t.val < I.card
        ·rw[X6 ht]
        ·rw[X7 ht,QV I hI ht,QV I hI (by dsimp;omega)]⟩⟩
     left_inv:=fun ⟨q,a⟩=>by
      apply VW;ext t;have v:QI (B:=B) b r I hI∘q=QI b r I hI:=(X3.1 a).2;simp only[jo];split_ifs with ht
      ·have z:=X4 v t;rw[Function.comp_apply,J8 I hI ht] at z
       by_cases y:(q t).val < I.card
       ·rw[J8 I hI y] at z;exact (VV Fin.val ((I.orderEmbOfFin rfl).injective (qe z))).symm
       ·rw[QV I hI y] at z;exact nomatch z
      ·have u:I.card<=(q t).val:=by
        by_contra hlt;push Not at hlt
        have z:=X4 v t;rw[Function.comp_apply,J8 I hI hlt,QV I hI ht] at z;exact nomatch z
       have d:(⟨I.card+(t.val-I.card),by omega⟩:Fin r)=t:=XS (by dsimp;omega);simp only[d];omega
     right_inv:=fun τ=>by
      ext k;simp only[jo];rw[X7 (by omega)];have d:(⟨I.card+k.val-I.card,by omega⟩:Fin (r-I.card))=k:=XS (by dsimp;omega)
      simp only[d];omega }
   have:=w2 e
   simpa [zr,js] using this
  rw[H4,f,Xl,div_eq_inv_mul]
 ·rw[X1 H0]
  have h0:(∑ q:VJ (Fin r),V (C:=Q5 (A:=B) b) q (QI (B:=B) b r J hJ∘q)•single (M:=fun _=>B) (QI (B:=B) b r I hI) (1:B) (QI (B:=B) b r J hJ∘q))=0:=by
   refine VT fun q _=>?_
   have s:QI (B:=B) b r J hJ∘q≠QI b r I hI:=by
    intro v;have hs:Jp (QI (B:=B) b r J hJ∘q)=Jp (QI (B:=B) b r J hJ):=(by ext j;rw[Jp,Jp,X3,X3];simp only[VQ,true_and,Function.comp_apply];exact ⟨fun ⟨t,ht⟩=>⟨q t,ht⟩,fun ⟨t,ht⟩=>⟨q.symm t,by simpa using ht⟩⟩);rw[v,UV,UV] at hs;exact H0 hs
   rw[Xv s,X8]
  rw[h0,X8]
def Y8 (b m:ℕ) {n:ℤ} (I:Finset (Fin (b-1))) (z:I.card<=m) (q:(I.card:ℤ)=-n):(Zu (Q5 (A:=B) b) m).obj n:=
 let xI:Zo ((Q5 (A:=B) b).O m) n:=⟨QI b m I z,by rw[YP,q,neg_neg]⟩;let sc:VP:=(factorial m:VP)/(factorial (m-I.card):VP)
 ⟨sc•(W (Q5 (A:=B) b) m).eval n (single xI (1:B)),by
  change (W _ m).eval n (sc•(W _ m).eval n _)=_
  rw[<-algebraMap_smul B sc,Xg,<-Q0.eval_comp,QZ]⟩
lemma Jz (b m:ℕ) {n:ℤ} (I J:Finset (Fin (b-1))) (w:I.card<=m) (z:J.card<=m) (q:(I.card:ℤ)=-n):QO ((Q5 (A:=B) b).O m) n (Y8 b m I w q).1 (QI b m J z)=if I=J then (1:B) else 0:=by
 simp only[Y8,UY,Jk,UD,Zj];change ((factorial m:VP)/(factorial (m-I.card):VP))•Zn (Q5 (A:=B) b) m (single (QI b m I w) (1:B)) (QI b m J z)=_;rw[Yy];split_ifs with hIJ
 ·subst hIJ;rw[Xl];have v:(factorial m:VP)≠0:=Nat.cast_ne_zero.2 (qf _);have j:(factorial (m-I.card):VP)≠0:=Nat.cast_ne_zero.2 (qf _)
  have h1:((factorial m:VP)/(factorial (m-I.card):VP))*((factorial (m-I.card):VP)/(factorial m:VP))=1:=by field_simp
  rw[h1,Xu]
 ·rw[X8]
def Qk (b:ℕ):Fin (b-1)->(QE (A:=B) b).ι:=fun j=>j
lemma J1 (b:ℕ) {n:ℤ} (F:(Zu (Q5 (A:=B) b) (b-1)).obj n)
  (I:Finset (Fin (b-1))) (hS:(I.card:ℤ)=-n):
  ∃(c:VP),c≠0 ∧
   QO (((Q5 (A:=B) b).O (b-1)).hom ((QE (A:=B) b).O (b-1))) n
    ((JT (b-1) (QR (A:=B) b)).f n F).1
    (QI b (b-1) Iᶜ ((qm _).trans_eq (Xn _)),Qk b) =
   c•QO ((Q5 (A:=B) b).O (b-1)) n F.1
    (QI b (b-1) I ((qm _).trans_eq (Xn _))):=by
 set f:=QO ((Q5 (A:=B) b).O (b-1)) n F.1;have z:Iᶜ.card<=b-1:=(qm _).trans_eq (Xn _);have l:I.card<=b-1:=(qm _).trans_eq (Xn _)
 have hB:I.card+Iᶜ.card=b-1:=by
  have:=jf I;simp only[Xn] at this;exact this
 have hD:(W (Q5 (A:=B) b) (b-1)).QK f=f:=(by rw[<-Jk,F.2])
 have hA:QO (((Q5 (A:=B) b).O (b-1)).hom ((QE (A:=B) b).O (b-1))) n
    ((JT (b-1) (QR (A:=B) b)).f n F).1 (QI b (b-1) Iᶜ z,Qk b) =
   ((factorial (b-1):VP)⁻¹)•∑ d:VJ (Fin (b-1)),V (C:=QE (A:=B) b) d (Qk b∘d)•∑ g:Fin (b-1)->(Q5 (A:=B) b).ι,(Z0 (b-1) (QR (A:=B) b)).Q3 (Qk b∘d) (g,QI b (b-1) Iᶜ z)*f g:=by
  change QO _ n ((adjDivGMap (b-1) (QR (A:=B) b)).eval n F.1) (QI b (b-1) Iᶜ z,Qk b)=_;rw[Jk,adjDivGMap,WM,Q0.evalTot_comp,Q0.evalTot_comp,hD];simp only[Q0.QK,Q0.Q9,adjGMap,LinearMap.coe_mk,AddHom.coe_mk];let Hg:((Q5 (A:=B) b).O (b-1)).ι:=QI b (b-1) Iᶜ z;let fH:((Q5 (A:=B) b).O (b-1)).ι×((QE (A:=B) b).O (b-1)).ι->B:=fun c=>(if Hg=c.1 then (W (QE (A:=B) b) (b-1)).Q3 (Qk b) c.2 else 0)*∑ a:((Q5 (A:=B) b).O (b-1)).ι,(Z0 (b-1) (QR (A:=B) b)).Q3 c.2 (a,c.1)*f a
  have h5:(∑ x:(((Q5 (A:=B) b).O (b-1)).hom ((QE (A:=B) b).O (b-1))).ι,(@ite B (QI (B:=B) b (b-1) Iᶜ z=x.1) (Classical.propDecidable _) ((W (QE (A:=B) b) (b-1)).Q3 (Qk b) x.2) 0)*∑ a:((Q5 (A:=B) b).O (b-1)).ι,(Z0 (b-1) (QR (A:=B) b)).Q3 x.2 (a,x.1)*f a)=∑ c:((Q5 (A:=B) b).O (b-1)).ι×((QE (A:=B) b).O (b-1)).ι,fH c:=VR rfl fun x _=>by
    dsimp only[fH,Hg];congr 1
    by_cases h:QI (B:=B) b (b-1) Iᶜ z=x.1
    ·exact (Xc h).trans (Xc h).symm
    ·exact (X1 h).trans (X1 h).symm
  refine h5.trans ?_
  rw[Xb,VS Hg]
  swap
  ·intro hT _ h9;exact VT fun y _=>by dsimp only[fH];rw[X1 (q4 h9),X2]
  swap
  ·intro h8;exact (h8 (VQ _)).elim
  have Hs:(∑ y:((QE (A:=B) b).O (b-1)).ι,fH (Hg,y))=∑ y:((QE (A:=B) b).O (b-1)).ι,(W (QE (A:=B) b) (b-1)).Q3 (Qk b) y*∑ a:((Q5 (A:=B) b).O (b-1)).ι,(Z0 (b-1) (QR (A:=B) b)).Q3 y (a,Hg)*f a:=VR rfl fun y _=>by dsimp only[fH];rw[Xc rfl]
  rw[Hs];have hM:=X4 (Zj (QE (A:=B) b) (b-1) (fun y=>∑ g:((Q5 (A:=B) b).O (b-1)).ι,(Z0 (b-1) (QR (A:=B) b)).Q3 y (g,Hg)*f g)) (Qk b);exact hM.trans (W8 (QE (A:=B) b) (b-1) _ (Qk b))
 let v:Finset (VJ (Fin (b-1))):=univ.filter fun d=>∀(t:Fin (b-1)) (ht:t.val < Iᶜ.card),d t=Iᶜ.orderEmbOfFin rfl ⟨t.val,ht⟩;let w (d:VJ (Fin (b-1))):Fin (b-1)->(Q5 (A:=B) b).ι:=fun t=>if t.val < Iᶜ.card then Sum.inr () else Sum.inl (d t)
 have Hv:∀ d:VJ (Fin (b-1)),(∑ g:Fin (b-1)->(Q5 (A:=B) b).ι,(Z0 (b-1) (QR (A:=B) b)).Q3 (Qk b∘d) (g,QI b (b-1) Iᶜ z)*f g)=if d∈v then (Qt (w d) (QI b (b-1) Iᶜ z)*((-1:VP)^Iᶜ.card))•f (w d)
   else 0:=by
  intro d
  by_cases H9:d∈v
  ·rw[Xc H9];have Hr:=(X3.1 H9).2;rw[VS (w d)]
   ·rw[JG]
    have h6:(∏ k:Fin (b-1),(QR (A:=B) b).Q3 ((Qk b∘d) k) (w d k,QI b (b-1) Iᶜ z k))=((-1:VP)^Iᶜ.card)•(1:B):=by
     have h4:∀ k:Fin (b-1),(QR (A:=B) b).Q3 ((Qk b∘d) k) (w d k,QI b (b-1) Iᶜ z k)=if k.val < Iᶜ.card then (-1:B) else 1:=by
      intro k
      by_cases hk:k.val < Iᶜ.card
      ·have Hn:w d k=Sum.inr ():=Xc hk;have H1:QI (B:=B) b (b-1) Iᶜ z k=Sum.inl (Iᶜ.orderEmbOfFin rfl ⟨k.val,hk⟩):=J8 Iᶜ z hk;rw[Function.comp_apply,Qk,Hn,H1,Yb,Xc (Hr k hk),Xc hk]
      ·have Hn:w d k=Sum.inl (d k):=X1 hk;have H1:QI (B:=B) b (b-1) Iᶜ z k=Sum.inr ():=QV Iᶜ z hk;rw[Function.comp_apply,Qk,Hn,H1,Yc,Xc rfl,X1 hk]
     simp_rw[h4,Finset.prod_ite,zO,XL,w9]
     have hQ:(univ.filter (fun k:Fin (b-1)=>k.val < Iᶜ.card)).card=Iᶜ.card:=by
      have H5:univ.filter (fun k:Fin (b-1)=>k.val < Iᶜ.card)=univ.map ⟨fun k:Fin Iᶜ.card=>⟨k.val,lt_of_lt_of_le k.isLt z⟩,fun a b h=>XS (by simpa using VV Fin.val h)⟩:=(by ext k;simp only[X3,VQ,true_and,qo];exact ⟨fun hk=>⟨⟨k.val,hk⟩,rfl⟩,fun ⟨m,hm⟩=>hm ▸ m.isLt⟩);rw[H5,qZ,XP,Xn]
     rw[hQ,VX,XL,zw,qT,qE]
    rw[h6,Xl,qs,XR]
   ·intro g _ h9;rw[JG]
    have hR:∃ k:Fin (b-1),g k≠w d k:=by
     by_contra hall;push Not at hall;exact h9 (funext hall)
    obtain ⟨k,hk⟩:=hR
    have h0:(QR (A:=B) b).Q3 ((Qk b∘d) k) (g k,QI b (b-1) Iᶜ z k)=0:=by
     by_cases H4:k.val < Iᶜ.card
     ·have Hb:w d k=Sum.inr ():=Xc H4;have H1:QI (B:=B) b (b-1) Iᶜ z k=Sum.inl (Iᶜ.orderEmbOfFin rfl ⟨k.val,H4⟩):=J8 Iᶜ z H4;rw[Function.comp_apply,Qk,H1];rw[Hb] at hk
      cases hx:g k with
      | inl j=>exact Yd _ _ _
      | inr u=>cases u;exact (hk hx).elim
     ·have Hb:w d k=Sum.inl (d k):=X1 H4;have H1:QI (B:=B) b (b-1) Iᶜ z k=Sum.inr ():=QV Iᶜ z H4;rw[Function.comp_apply,Qk,H1];rw[Hb] at hk
      cases hx:g k with
      | inl j=>
       rw[Yc,X1];intro H5;exact hk (by rw[hx,H5])
      | inr u=>cases u;exact Ku _
    rw[XF (VQ k) h0,X8,X2]
   ·intro h8;exact (h8 (VQ _)).elim
  ·rw[X1 H9];simp only[v,X3,VQ,true_and] at H9
   push Not at H9
   obtain ⟨H2,H6,Hi⟩:=H9
   refine VT fun g _=>?_
   rw[JG]
   have h0:(QR (A:=B) b).Q3 ((Qk b∘d) H2) (g H2,QI b (b-1) Iᶜ z H2)=0:=by
    have H1:QI (B:=B) b (b-1) Iᶜ z H2=Sum.inl (Iᶜ.orderEmbOfFin rfl ⟨H2.val,H6⟩):=J8 Iᶜ z H6;rw[Function.comp_apply,Qk,H1]
    cases g H2 with
    | inl j=>exact Yd _ _ _
    | inr u=>cases u;rw[Yb,X1 Hi]
   rw[XF (VQ H2) h0,X8,X2]
 let H7:Fin (b-1)->Fin (b-1):=fun t=>if ht:t.val < Iᶜ.card then Iᶜ.orderEmbOfFin rfl ⟨t.val,ht⟩
  else I.orderEmbOfFin rfl ⟨t.val-Iᶜ.card,by omega⟩
 have Hd:Injective H7:=by
  intro Hk Hj H5;simp only[H7] at H5;split_ifs at H5 with h1 h2 h2
  ·exact XS (by have:=VV Fin.val ((Iᶜ.orderEmbOfFin rfl).injective H5);exact this)
  ·have Hu:=Xi Iᶜ rfl ⟨Hk.val,h1⟩;have Ht:=Xi I rfl ⟨Hj.val-Iᶜ.card,by omega⟩;rw[H5] at Hu;exact ((Finset.mem_compl.1 Hu) Ht).elim
  ·have Hu:=Xi I rfl ⟨Hk.val-Iᶜ.card,by omega⟩;have Ht:=Xi Iᶜ rfl ⟨Hj.val,h2⟩;rw[<-H5] at Ht;exact ((Finset.mem_compl.1 Ht) Hu).elim
  ·have:=VV Fin.val ((I.orderEmbOfFin rfl).injective H5);dsimp at this
   exact XS (by omega)
 let q:VJ (Fin (b-1)):=ofBijective H7 (Finite.injective_iff_bijective.1 Hd)
 have H0:q∈v:=X3.2 ⟨VQ _,fun t ht=>by
  simp[q,H7,X6 ht]⟩
 have Hy:∀ d∈v,V (C:=QE (A:=B) b) d (Qk b∘d)•((Qt (w d) (QI b (b-1) Iᶜ z)*((-1:VP)^Iᶜ.card))•f (w d))=V (C:=QE (A:=B) b) q (Qk b∘q)•((Qt (w q) (QI b (b-1) Iᶜ z)*((-1:VP)^Iᶜ.card))•f (w q)):=by
  intro d H9;let o:VJ (Fin (b-1)):=q⁻¹*d
  have h3:d=q*o:=by simp[o]
  have e:∀ t:Fin (b-1),t.val < Iᶜ.card->o t=t:=(by intro t ht;have h1:=(X3.1 H9).2 t ht;have h2:=(X3.1 H0).2 t ht;change q.symm (d t)=t;rw[h1,<-h2,XW])
  have Hh:w d=w q∘o:=by
   funext t;change (if t.val < Iᶜ.card then (Sum.inr ():Fin (b-1) ⊕ Unit) else Sum.inl (d t))=(if (o t).val < Iᶜ.card then Sum.inr () else Sum.inl (q (o t)))
   by_cases ht:t.val < Iᶜ.card
   ·rw[Xc ht,e t ht,Xc ht]
   ·have Hz:¬(o t).val < Iᶜ.card:=fun H4=>ht ((o.injective (e (o t) H4)) ▸ H4);rw[X1 ht,X1 Hz];congr 1;change d t=q (q.symm (d t));simp
  have Hx:Qt (w d) (QI b (b-1) Iᶜ z)=Qt (w q) (QI b (b-1) Iᶜ z):=by
   simp only[Qt]
   refine Xj rfl fun p _=>?_
   have hd:(Q5 (A:=B) b).deg (w d p.2)=(Q5 (A:=B) b).deg (w q p.2):=(by simp only[w,Q5];split_ifs <;> rfl);rw[hd]
  have hO:V (C:=QE (A:=B) b) d (Qk b∘d)=V (C:=QE (A:=B) b) q (Qk b∘q)*V (C:=QE (A:=B) b) o (Qk b∘o):=by
   have hm:=Jc (C:=QE (A:=B) b) q o (Qk b∘(q*o))
   have r:∀(ρ:VJ (Fin (b-1))) (hF hE:Fin (b-1)->(QE (A:=B) b).ι),V (C:=QE (A:=B) b) ρ hF=V (C:=QE (A:=B) b) ρ hE:=fun _ _ _=>by
    simp only[V,QE]
   rw[h3,r (q*o) (Qk b∘⇑(q*o)) (Qk b∘(⇑q*⇑o)),hm,r q _ (Qk b∘q),r o _ (Qk b∘o)]
  have hP:V (C:=Q5 (A:=B) b) o (w q∘o)=V (C:=QE (A:=B) b) o (Qk b∘o):=by
   simp only[V]
   refine Xj rfl fun p hp=>?_
   have Ho:p.1 < p.2:=(X3.1 hp).2;split_ifs with hinv
   ·have hN:¬p.1.val < Iᶜ.card:=by
     intro h1
     have h7:¬p.2.val < Iᶜ.card:=fun h2=>by
      rw[e p.1 h1,e p.2 h2] at hinv;exact not_lt_of_gt Ho hinv
     have hU:Iᶜ.card<=(o p.2).val:=by
      by_contra H4;exact h7 ((o.injective (e (o p.2) (not_le.1 H4))) ▸ (not_le.1 H4))
     rw[e p.1 h1] at hinv;omega
    have h7:¬p.2.val < Iᶜ.card:=fun h2=>hN (lt_trans Ho h2);have hH:¬(o p.1).val < Iᶜ.card:=fun h=>hN ((o.injective (e (o p.1) h)) ▸ h);have hG:¬(o p.2).val < Iᶜ.card:=fun h=>h7 ((o.injective (e (o p.2) h)) ▸ h);simp[Function.comp_apply,w,Q5,QE,X1 hH,X1 hG]
   ·rfl
  have Hf:=X4 (ZE F o) (w q);rw[Wj] at Hf;rw[Hx,Hh,hO,Xl,Xl]
  calc (V (C:=QE (A:=B) b) q (Qk b∘q) *
          V (C:=QE (A:=B) b) o (Qk b∘o) *
          (Qt (w q) (QI b (b-1) Iᶜ z)*(-1:VP)^Iᶜ.card))•f (w q∘o)
      = (V (C:=QE (A:=B) b) q (Qk b∘q) *
          (Qt (w q) (QI b (b-1) Iᶜ z)*(-1:VP)^Iᶜ.card)) •
          (V (C:=Q5 (A:=B) b) o (w q∘o)•f (w q∘o)):=by
        rw[hP,Xl];congr 1;ring
    _=_:=by rw[Hf]
 let s:Fin (b-1)->Fin (b-1):=fun t=>if ht:t.val < Iᶜ.card then ⟨I.card+t.val,by omega⟩
  else ⟨t.val-Iᶜ.card,by omega⟩
 have Hm:Injective s:=by
  intro Hk Hj h;simp only[s] at h;split_ifs at h with h1 h2 h2
  ·exact XS (by have:=VV Fin.val h;dsimp at this;omega)
  ·have:=VV Fin.val h;dsimp at this;omega
  ·have:=VV Fin.val h;dsimp at this;omega
  ·exact XS (by have:=VV Fin.val h;dsimp at this;omega)
 let ρ:VJ (Fin (b-1)):=ofBijective s (Finite.injective_iff_bijective.1 Hm)
 have H8:w q=QI b (b-1) I l∘ρ:=by
  funext t;have hK:ρ t=s t:=rfl;have hJ:q t=H7 t:=rfl;change w q t=QI b (b-1) I l (ρ t);rw[hK]
  by_cases ht:t.val < Iᶜ.card
  ·have hL:w q t=Sum.inr ():=Xc ht;have Hl:s t=⟨I.card+t.val,by omega⟩:=X6 ht;rw[hL,Hl,QV I l (by dsimp;omega)]
  ·have hL:w q t=Sum.inl (q t):=X1 ht;have hI:H7 t=I.orderEmbOfFin rfl ⟨t.val-Iᶜ.card,by omega⟩:=X7 ht;have Hl:s t=⟨t.val-Iᶜ.card,by omega⟩:=X7 ht;rw[hL,hJ,hI,Hl,J8 I l (by dsimp;omega)]
 have Hq:=X4 (ZE F ρ) (QI b (b-1) I l);rw[Wj] at Hq
 have Hp:f (w q)=V (C:=Q5 (A:=B) b) ρ (QI b (b-1) I l∘ρ)•f (QI b (b-1) I l):=by
  rw[H8]
  calc f (QI b (b-1) I l∘ρ)=(1:VP)•f (QI b (b-1) I l∘ρ):=(Xu _ _).symm
    _=_:=by rw[<-Zb (C:=Q5 (A:=B) b) ρ (QI b (b-1) I l∘ρ),mul_smul,Hq]
 have Ha:0 < v.card:=Finset.card_pos.2 ⟨q,H0⟩;let c:VP:=((factorial (b-1):VP)⁻¹)*(v.card:VP)*V (C:=QE (A:=B) b) q (Qk b∘q)*Qt (w q) (QI b (b-1) Iᶜ z)*((-1:VP)^Iᶜ.card)*V (C:=Q5 (A:=B) b) ρ (QI b (b-1) I l∘ρ)
 have He:∀(C:Q7 B) (o:VJ (Fin (b-1))) (u:Fin (b-1)->C.ι),V (C:=C) o u≠0:=fun C o u=>by
  intro hz;have:=Zb (C:=C) o u;rw[hz,X2] at this;exact zero_ne_one this
 have Hw:Qt (w q) (QI b (b-1) Iᶜ z)≠0:=by
  simp only[Qt]
  exact Finset.prod_ne_zero_iff.2 fun p _=>by
   intro hz;have:=Zf ((Q5 (A:=B) b).deg (w q p.2)*(Q5 (A:=B) b).deg (QI b (b-1) Iᶜ z p.1));rw[hz,X2] at this;exact zero_ne_one this
 have hC:c≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 (qf (b-1)))) (Nat.cast_ne_zero.2 (qG Ha))) (He _ _ _)) Hw) (pow_ne_zero _ (by norm_num))) (He _ _ _);refine ⟨c,hC,?_⟩;rw[hA]
 simp_rw[Hv]
 have Hc:(∑ d:VJ (Fin (b-1)),V (C:=QE (A:=B) b) d (Qk b∘d)•if d∈v then (Qt (w d) (QI b (b-1) Iᶜ z)*(-1:VP)^Iᶜ.card)•f (w d) else 0)=∑ d∈v,V (C:=QE (A:=B) b) d (Qk b∘d)•((Qt (w d) (QI b (b-1) Iᶜ z)*(-1:VP)^Iᶜ.card)•f (w d)):=by
  have h1:∀ d:VJ (Fin (b-1)),V (C:=QE (A:=B) b) d (Qk b∘d)•(if d∈v then (Qt (w d) (QI b (b-1) Iᶜ z)*(-1:VP)^Iᶜ.card)•f (w d) else 0)=if d∈v then V (C:=QE (A:=B) b) d (Qk b∘d)•((Qt (w d) (QI b (b-1) Iᶜ z)*(-1:VP)^Iᶜ.card)•f (w d))
    else 0:=fun d=>by split_ifs <;> simp
  rw[VR rfl fun d _=>h1 d,w5,j7]
 rw[Hc,VR rfl Hy,qd,<-zM VP v.card,Hp];simp only[c,Xl];congr 1;ring
lemma Yv (b:ℕ) (n:ℤ):Bijective ((JT (b-1) (QR (A:=B) b)).f n):=by
 have g:∀ I:Finset (Fin (b-1)),I.card<=b-1:=fun I=>(qm I).trans_eq (Xn _)
 have Hd:∀ r o:(Zh (Q5 (A:=B) b) (b-1) (QE (A:=B) b) (b-1)).obj n,(∀(I:Finset (Fin (b-1))) (Hz:(I.card:ℤ)=-n),QO _ n r.1 (QI b (b-1) Iᶜ (g Iᶜ),Qk b)=QO _ n o.1 (QI b (b-1) Iᶜ (g Iᶜ),Qk b)) →
   r=o:=by
  intro r o H6;apply VW;apply Jd;funext ⟨x₂,y⟩;have l:=Zp r;have k:=Zp o
  by_cases m:((Q5 (A:=B) b).O (b-1) |>.hom ((QE (A:=B) b).O (b-1))).deg (x₂,y)=n
  ·by_cases hy:Injective y
   ·let y0:Fin (b-1)->Fin (b-1):=y;let τ:VJ (Fin (b-1)):=ofBijective y0 (Finite.injective_iff_bijective.1 hy);have Hp:y=Qk b∘τ:=rfl
    have Hm:∀(G:(Zh (Q5 (A:=B) b) (b-1) (QE (A:=B) b) (b-1)).obj n)
      (H1:∀ τ' (x':Fin (b-1)->(Q5 (A:=B) b).ι) (y':Fin (b-1)->(QE (A:=B) b).ι),V (C:=QE (A:=B) b) τ' (y'∘τ')•QO _ n G.1 (x',y'∘τ')=QO _ n G.1 (x',y')),
      QO _ n G.1 (x₂,y)=V (C:=QE (A:=B) b) τ (Qk b∘τ)•QO _ n G.1 (x₂,Qk b):=fun G H1=>by
     have h:=H1 τ x₂ (Qk b);rw[Hp]
     calc QO _ n G.1 (x₂,Qk b∘τ)=(1:VP)•_:=(Xu _ _).symm
       _=_:=by rw[<-Zb (C:=QE (A:=B) b) τ (Qk b∘τ),mul_smul,h]
    rw[Hm r l.2,Hm o k.2];congr 1
    by_cases H2:∃ t s j,x₂ t=Sum.inl j/\x₂ s=Sum.inl j/\t≠s
    ·obtain ⟨t,s,j,h1,h2,H5⟩:=H2;rw[ZD (F:=fun u=>QO _ n r.1 (u,Qk b)) (fun σ=>funext fun u=>l.1 σ u (Qk b)) H5 h1 h2,ZD (F:=fun u=>QO _ n o.1 (u,Qk b)) (fun σ=>funext fun u=>k.1 σ u (Qk b)) H5 h1 h2]
    ·push Not at H2
     obtain ⟨q,σ,Hf⟩:=JP x₂ H2;let J:=Jp x₂;let I:=Jᶜ;have Hx:Iᶜ=J:=compl_compl J
     have Hn:∀(G:(Zh (Q5 (A:=B) b) (b-1) (QE (A:=B) b) (b-1)).obj n)
       (H1:∀ σ' (x':Fin (b-1)->(Q5 (A:=B) b).ι) (y':Fin (b-1)->(QE (A:=B) b).ι),V (C:=Q5 (A:=B) b) σ' (x'∘σ')•QO _ n G.1 (x'∘σ',y')=QO _ n G.1 (x',y')),
       QO _ n G.1 (x₂,Qk b)=V (C:=Q5 (A:=B) b) σ (QI b (b-1) J q∘σ)•QO _ n G.1 (QI b (b-1) J q,Qk b):=fun G H1=>by
      have h:=H1 σ (QI b (b-1) J q) (Qk b)
      rw[Hf];calc QO _ n G.1 (QI b (b-1) J q∘σ,Qk b)=(1:VP)•_:=(Xu _ _).symm
       _=_:=by rw[<-Zb (C:=Q5 (A:=B) b) σ (QI b (b-1) J q∘σ),mul_smul,h]
     rw[Hn r l.1,Hn o k.1];congr 1;have Hl:((QE (A:=B) b).O (b-1)).deg y=-((b-1:ℕ):ℤ):=(by simp[Q7.O,QE]);have Ha:((Q5 (A:=B) b).O (b-1)).deg x₂=-(J.card:ℤ):=(by rw[Hf,Wz,YP])
     have Hb:(I.card:ℤ)=-n:=by
      simp only[Q7.hom] at m;rw[Hl,Ha] at m
      have h3:I.card+J.card=b-1:=by
       have:=jf J
       simp only[Xn] at this;change Jᶜ.card+J.card=b-1;omega
      omega
     have ha:=H6 I Hb;have Hq:QI (B:=B) b (b-1) Iᶜ (g Iᶜ)=QI b (b-1) J q:=Vk Hx
     rwa [Hq] at ha
   ·rw[Jx (F:=fun v=>QO _ n r.1 (x₂,v)) (fun τ=>funext fun v=>l.2 τ x₂ v) hy,Jx (F:=fun v=>QO _ n o.1 (x₂,v)) (fun τ=>funext fun v=>k.2 τ x₂ v) hy]
  ·rw[Z4 _ m,Z4 _ m]
 have He:∀ d a:(Zu (Q5 (A:=B) b) (b-1)).obj n,(∀(I:Finset (Fin (b-1))) (Hz:(I.card:ℤ)=-n),QO _ n d.1 (QI b (b-1) I (g I))=QO _ n a.1 (QI b (b-1) I (g I))) →
   d=a:=by
  intro d a H6;apply VW;apply Jd;funext x
  by_cases m:((Q5 (A:=B) b).O (b-1)).deg x=n
  ·by_cases H2:∃ t s j,x t=Sum.inl j/\x s=Sum.inl j/\t≠s
   ·obtain ⟨t,s,j,h1,h2,H5⟩:=H2;rw[ZD (ZE d) H5 h1 h2,ZD (ZE a) H5 h1 h2]
   ·push Not at H2
    obtain ⟨q,σ,hx⟩:=JP x H2;let I:=Jp x
    have Ho:∀ F:(Zu (Q5 (A:=B) b) (b-1)).obj n,QO _ n F.1 x=V (C:=Q5 (A:=B) b) σ (QI b (b-1) I q∘σ)•QO _ n F.1 (QI b (b-1) I q):=fun F=>by
     have h:=X4 (ZE F σ) (QI b (b-1) I q);rw[Wj] at h
     rw[hx];calc QO _ n F.1 (QI b (b-1) I q∘σ)=(1:VP)•_:=(Xu _ _).symm
      _=_:=by rw[<-Zb (C:=Q5 (A:=B) b) σ (QI b (b-1) I q∘σ),mul_smul,h]
    rw[Ho d,Ho a];congr 1;have Hb:(I.card:ℤ)=-n:=(by rw[hx,Wz,YP] at m;change ((Jp x).card:ℤ)=-n;omega);exact H6 I Hb
  ·rw[Z4 _ m,Z4 _ m]
 constructor
 ·intro d a Hy;apply He;intro I hI
  have Hg:QO _ n ((JT (b-1) (QR (A:=B) b)).f n (d-a)).1
    (QI b (b-1) Iᶜ (g Iᶜ),Qk b)=0:=by
   rw[qj,Hy,q9];exact X4 (Wl (C:=((Q5 (A:=B) b).O (b-1)).hom ((QE (A:=B) b).O (b-1))) (p:=Qc (Q5 (A:=B) b) (b-1) (QE (A:=B) b) (b-1)) (n:=n)) _
  obtain ⟨c,Hs,Hr⟩:=J1 b (d-a) I hI;rw[Hr] at Hg
  have h0:QO _ n (d-a).1 (QI b (b-1) I (g I))=0:=by
   have:=VV (c⁻¹•·) Hg
   simpa [Xl,qy Hs] using this
  have h0':QO ((Q5 (A:=B) b).O (b-1)) n d.1 (QI b (b-1) I (g I)) -
    QO ((Q5 (A:=B) b).O (b-1)) n a.1 (QI b (b-1) I (g I))=0:=by
   have Hu:=UB (C:=(Q5 (A:=B) b).O (b-1))
    (p:=W (Q5 (A:=B) b) (b-1)) (v:=d) (w:=a)
   exact (X4 Hu (QI b (b-1) I (g I))).symm.trans h0
  exact sub_eq_zero.1 h0'
 ·intro G;let Hj:Finset (Finset (Fin (b-1))):=univ.filter fun I=>(I.card:ℤ)=-n;let z (I:Finset (Fin (b-1))) (hI:(I.card:ℤ)=-n):(QA ((Q5 (A:=B) b).O (b-1)) (W (Q5 (A:=B) b) (b-1))).obj n:=Y8 b (b-1) I (g I) hI;let H4 (I:Finset (Fin (b-1))) (hI:(I.card:ℤ)=-n):VP:=Classical.choose (J1 b (z I hI) I hI);have Hh:∀ I hI,H4 I hI≠0:=fun I hI=>(XU (J1 b (z I hI) I hI)).1
  have Hi:∀ I hI,QO _ n ((JT (b-1) (QR (A:=B) b)).f n (z I hI)).1
     (QI b (b-1) Iᶜ (g Iᶜ),Qk b) =
    H4 I hI•(1:B):=fun I hI=>by
   have h:=(XU (J1 b (z I hI) I hI)).2
   exact h.trans (VV (H4 I hI•·) (by rw[Jz,Xc rfl]))
  have H7:∀(I J:Finset (Fin (b-1))) (hI:(I.card:ℤ)=-n) (hJ:(J.card:ℤ)=-n),I≠J->QO _ n ((JT (b-1) (QR (A:=B) b)).f n (z I hI)).1
     (QI b (b-1) Jᶜ (g Jᶜ),Qk b)=0:=by
   intro I J hI hJ H5;obtain ⟨c',_,Hw⟩:=J1 b (z I hI) J hJ;rw[Hw,Jz,X1 H5,X8]
  let H8 (I:Finset (Fin (b-1))):B:=QO _ n G.1 (QI b (b-1) Iᶜ (g Iᶜ),Qk b);let H9 (I:Finset (Fin (b-1))):(QA ((Q5 (A:=B) b).O (b-1)) (W (Q5 (A:=B) b) (b-1))).obj n:=if hI:(I.card:ℤ)=-n then JX ((H4 I hI)⁻¹•H8 I) (z I hI) else 0;let e (I:Finset (Fin (b-1))) (hI:(I.card:ℤ)=-n):(QA (((Q5 (A:=B) b).O (b-1)).hom ((QE (A:=B) b).O (b-1))) (Qc (Q5 (A:=B) b) (b-1) (QE (A:=B) b) (b-1))).obj n:=(JT (b-1) (QR (A:=B) b)).f n (z I hI)
  let H0 (I:Finset (Fin (b-1))):(QA (((Q5 (A:=B) b).O (b-1)).hom ((QE (A:=B) b).O (b-1))) (Qc (Q5 (A:=B) b) (b-1) (QE (A:=B) b) (b-1))).obj n:=if hI:(I.card:ℤ)=-n then JX ((H4 I hI)⁻¹•H8 I) (e I hI)
   else 0
  let Hk:(Zu (Q5 (A:=B) b) (b-1)).obj n:=∑ I∈Hj,H9 I;refine ⟨Hk,?_⟩;apply Hd;intro J hJ;have Ht:J∈Hj:=X3.2 ⟨VQ _,hJ⟩
  have Hc:(JT (b-1) (QR (A:=B) b)).f n Hk=∑ I∈Hj,H0 I:=by
   refine (XC ((JT (b-1) (QR (A:=B) b)).f n) H9 Hj).trans ?_
   refine VR rfl fun I _=>?_
   dsimp only[H9,H0,e]
   by_cases hI:(I.card:ℤ)=-n
   ·rw[X6 hI,X6 hI];exact WA _ _ _ _
   ·rw[X7 hI,X7 hI];exact VZ _
  rw[Hc]
  refine (Yt (C:=((Q5 (A:=B) b).O (b-1)).hom ((QE (A:=B) b).O (b-1))) (p:=Qc (Q5 (A:=B) b) (b-1) (QE (A:=B) b) (b-1)) Hj H0 _).trans ?_
  rw[VS J]
  ·dsimp only[H0];rw[X6 hJ]
   refine (JE _ _ _).trans ?_
   rw[show QO _ n (e J hJ).1 (QI b (b-1) Jᶜ (g Jᶜ),Qk b)=H4 J hJ•(1:B) from Hi J hJ];change ((H4 J hJ)⁻¹•H8 J)*(H4 J hJ•(1:B))=H8 J;rw[VX,VX,XL];have H1:algebraMap VP B (H4 J hJ)⁻¹*algebraMap VP B (H4 J hJ)=1:=(by rw[<-XI,qy (Hh J hJ),qE]);linear_combination H8 J*H1
  ·intro I _ H5;dsimp only[H0]
   by_cases hI:(I.card:ℤ)=-n
   ·rw[X6 hI]
    refine (JE _ _ _).trans ?_
    rw[show QO _ n (e I hI).1 (QI b (b-1) Jᶜ (g Jᶜ),Qk b)=0 from H7 I J hI hJ H5,Xe]
   ·rw[X7 hI];exact X4 (Wl (C:=((Q5 (A:=B) b).O (b-1)).hom ((QE (A:=B) b).O (b-1))) (p:=Qc (Q5 (A:=B) b) (b-1) (QE (A:=B) b) (b-1)) (n:=n)) _
  ·intro Hv;exact (Hv Ht).elim
lemma Uy [VK B] {a b:ℕ} (ha:1<=a) (y:ZL a b) (u:Fin (b+1)->B) (hu:∃ j,IsUnit (u j)):(JT (b-1) (ZM ha u)).ZR:=by obtain ⟨e1,e0,v,q⟩:=y B u hu;let z:=Jj u e1 e0 v q;let f:=JL ha u e1 e0 v q;have e:=KA ha u e1 e0 v q;have g:=Uw (b-1) z.toMap f.toMap (ZM ha u) (QR b) e;have h:(Jl (b-1) z.toMap).ZR:=ZX (b-1) z;have c:(YZ (Qd a u) (b-1) (b-1) f.toMap).ZR:=We (Qd a u) (b-1) (b-1) f;have d:(Ww (b-1) z.toMap (QE b) (b-1)).ZR:=Zz (b-1) z (QE b) (b-1);have w:(JT (b-1) (QR (A:=B) b)).ZR:=Qj.isQis_of_bijective _ (Yv b);have hR:((Ww (b-1) z.toMap (QE b) (b-1)).comp ((JT (b-1) (QR (A:=B) b)).comp (Jl (b-1) z.toMap))).ZR:=Qj.isQis_comp d (Qj.isQis_comp w h);rw[<-g] at hR;exact Qj.isQis_of_comp_left hR c
end SplitCoords
end
end M42
end
section
namespace M43
open M1 M3 M4a M4c M42
section
open scoped Classical
section DegreewiseQis
def ZP {C D:Zt} (f:Qj C D) (i:ℤ):Prop:=(∀ y:D.obj i,D.d i (i+1) y=0->∃ x:C.obj i,C.d i (i+1) x=0/\∃ w:D.obj (i-1),D.d (i-1) i w=y-f.f i x) ∧
 (∀ x:C.obj i,C.d i (i+1) x=0->(∃ w:D.obj (i-1),D.d (i-1) i w=f.f i x)->∃ v:C.obj (i-1),C.d (i-1) i v=x)
lemma J5 {C D:Zt} {f:Qj C D} (hf:f.ZR) (i:ℤ):ZP f i:=⟨hf.1 i,hf.2 i⟩
lemma Ko {C D:Zt} (f:Qj C D):f.ZR<->∀ i,ZP f i:=⟨fun hf i=>J5 hf i,fun h=>⟨fun i=>(h i).1,fun i=>(h i).2⟩⟩
lemma KB {C D E:Zt} {g:Qj D E} {f:Qj C D} {i:ℤ} (hg:ZP g i) (hf:ZP f i):ZP (g.comp f) i:=by
 refine ⟨?_,?_⟩
 ·intro z hz;obtain ⟨y,hy,b,v⟩:=hg.1 z hz;obtain ⟨x,hx,a,j⟩:=hf.1 y hy;refine ⟨x,hx,b+g.f (i-1) a,?_⟩;rw[Xx,v,<-g.comm,j,qj];simp only[Qj.comp,ja];abel
 ·intro x hx ⟨w,hw⟩
  have q:D.d i (i+1) (f.f i x)=0:=by rw[<-f.comm,hx,VZ]
  exact hf.2 x hx (hg.2 (f.f i x) q ⟨w,hw⟩)
lemma KZ {C D E:Zt} {g:Qj D E} {f:Qj C D} {i:ℤ} (a:ZP (g.comp f) i) (hg:ZP g i):ZP f i:=by
 refine ⟨?_,?_⟩
 ·intro y hy
  have j:E.d i (i+1) (g.f i y)=0:=by rw[<-g.comm,hy,VZ]
  obtain ⟨x,hx,w,hw⟩:=a.1 (g.f i y) j;have q:D.d i (i+1) (y-f.f i x)=0:=(by rw[qj,hy,<-f.comm,hx,VZ,jT])
  have v:E.d (i-1) i w=g.f i (y-f.f i x):=by rw[qj];exact hw
  obtain ⟨z,hz⟩:=hg.2 (y-f.f i x) q ⟨w,v⟩;exact ⟨x,hx,z,hz⟩
 ·intro x hx ⟨z,hz⟩;refine a.2 x hx ⟨g.f (i-1) z,?_⟩;rw[<-g.comm,hz];rfl
lemma KN {C D E:Zt} {g:Qj D E} {f:Qj C D} {i:ℤ} (j:ZP (g.comp f) i) (hf:ZP f i):ZP g i:=by
 refine ⟨?_,?_⟩
 ·intro z hz;obtain ⟨x,hx,w,hw⟩:=j.1 z hz;exact ⟨f.f i x,by rw[<-f.comm,hx,VZ],w,hw⟩
 ·intro y hy ⟨w,hw⟩;obtain ⟨x,hx,u,hu⟩:=hf.1 y hy;have q:E.d (i-1) i (w-g.f (i-1) u)=(g.comp f).f i x:=(by rw[qj,hw,<-g.comm,hu,qj];simp only[Qj.comp,ja];abel);obtain ⟨v,hv⟩:=j.2 x hx ⟨w-g.f (i-1) u,q⟩;refine ⟨u+f.f (i-1) v,?_⟩;rw[Xx,hu,<-f.comm,hv,jq]
lemma WO {C D:Zt} (f:Qj C D) (i:ℤ) (hC:∀ j k x,C.d j k x=0) (hD:∀ j k y,D.d j k y=0) (q:Bijective (f.f i)):ZP f i:=by
 refine ⟨fun y _=>?_,fun x _ ⟨w,hw⟩=>?_⟩
 ·obtain ⟨x,hx⟩:=q.2 y;exact ⟨x,hC _ _ _,0,by rw[hD,hx,q9]⟩
 ·rw[hD] at hw;have z:x=0:=q.1 (hw.symm.trans (VZ (f.f i)).symm);exact ⟨0,by rw[hC,z]⟩
lemma Ym {X Y:Zt} {u v:Qj X Y} (h:∀ n x,u.f n x=v.f n x):u=v:=by cases u;cases v;simp only[Qj.mk.injEq];funext n;exact qK (h n)
def snoc {q:Type*} {r:ℕ} (f:Fin r->q) (a:q):Fin (r+1)->q:=fun t=>lastCases a f t
lemma snoc_last {q:Type*} {r:ℕ} (f:Fin r->q) (a:q):snoc f a (last r)=a:=Fin.lastCases_last
lemma snoc_castSucc {q:Type*} {r:ℕ} (f:Fin r->q) (a:q) (k:Fin r):snoc f a k.castSucc=f k:=Fin.lastCases_castSucc k
end DegreewiseQis
section UnitAndAug
variable {A:Type} [VO A][Algebra VP A]
def Q4 (A:Type) [VO A][Algebra VP A] (d:ℤ):Q7 A where
 ι:=Unit
 deg _:=d
 mat _ _:=0
 shape _ _ _:=rfl
 d_sq _ _:=by simp
lemma KR {d:ℤ} (x y:(Q4 A d).ι):x=y:=XM (α:=Unit) x y
lemma KH (C:Q7 A):W C 1=Q0.id (C.O 1):=by
 apply Q0.ext;intro s t;simp only[W,Q0.id,Nat.factorial_one,Nat.cast_one,inv_one,Xu];have h1:∀ z:VJ (Fin 1),z=1:=fun z=>XM z 1;rw[VS (1:VJ (Fin 1))]
 ·have q:s∘(1:VJ (Fin 1))=s:=rfl;have v:V (C:=C) (1:VJ (Fin 1)) t=1:=Wa (C:=C) t;simp only[q,v,qE]
  by_cases h:s=t
  ·exact (Xc h).trans (Xc h).symm
  ·exact (X1 h).trans (X1 h).symm
 ·intro z _ j;exact (j (h1 z)).elim
 ·intro w;exact (w (VQ _)).elim
def Kb {a b:ℕ} (ha:1<=a) (u:Fin (b+1)->A):Q0 (Qd a u) (Q4 A 0) where
 Q3 _ x:=match x with
  | Sum.inl _=>0
  | Sum.inr k=>Qo a u k
 QW _ x h:=by cases x <;> simp[Qd,Q4] at h ⊢
 comm y x:=by
  cases y;simp only[Q4,X2,X5];rw[Ju]
  cases x with
  | inl m=>
   simp only[Qd,X2,X5,XK];have hm:=X4 (YC ha u) m;simp only[Uz,LinearMap.coe_mk,AddHom.coe_mk,qr] at hm
   calc ∑ k:Fin (a*b+1),Qo a u k*Qw a u m k
       = ∑ k:Fin (a*b+1),Qw a u m k*Qo a u k:=
         VR rfl fun k _=>XQ _ _
     _=0:=hm
  | inr k=>
   simp[Qd]
def Z7 (b:ℕ):Q0 (Q5 (A:=A) b) (Q4 A 0) where
 Q3 _ x:=match x with
  | Sum.inl _=>0
  | Sum.inr ()=>1
 QW _ x h:=by cases x <;> simp[Q5,Q4] at h ⊢
 comm _ _:=by simp[Q5,Q4]
lemma Kh {b:ℕ} (j:Fin (b-1)):(Z7 (A:=A) b).Q3 () (Sum.inl j)=0:=rfl
lemma Kg {b:ℕ}:(Z7 (A:=A) b).Q3 () (Sum.inr ())=1:=rfl
lemma WC {a b:ℕ} (ha:1<=a) (u:Fin (b+1)->A) (e1:((Fin (b-1)->A)×(Fin (a*b)->A))≃ₗ[A] (Fin (a*b+b-1)->A)) (e0:((Fin (a*b)->A)×A)≃ₗ[A] (Fin (a*b+1)->A)) (z:∀ v w,YB a u (e1 (v,w))=e0 (w,0)) (q:∀ w c,Wy a u (e0 (w,c))=c):(Z7 b).comp (Jj u e1 e0 z q).toMap=Kb ha u:=by
 apply Q0.ext;intro y x;cases y;simp only[Q0.comp];rw[W7]
 cases x with
 | inl m=>
  simp[Z7,Kb,Jj]
 | inr k=>
  simp[Z7,Kb,Jj]
end UnitAndAug
section Arrow1
variable {B:Type} [VO B][Algebra VP B]
lemma YM (b r:ℕ):Bijective ((Jl r (Z7 (A:=B) b)).f 0):=by
 have q:(∅:Finset (Fin (b-1))).card<=r:=zt r;let x0:(Q5 (A:=B) b).O r |>.ι:=QI b r ∅ q;have v:∀ t:Fin r,x0 t=Sum.inr ():=fun t=>QV ∅ q (Nat.not_lt_zero _);let u0:(Q4 B 0).O r |>.ι:=fun _=>()
 have h:((Q4 B 0).O r).deg u0=0:=by simp[Q7.O,Q4]
 have g:((Q5 (A:=B) b).O r).deg x0=0:=by
  have:=YP (B:=B) b r ∅ q;simpa using this
 have z:∀ x:((Q5 (A:=B) b).O r).ι,((Q5 (A:=B) b).O r).deg x=0->x=x0:=by
  intro x l;funext t;rw[v t]
  cases hxt:x t with
  | inr u=>cases u;rfl
  | inl j=>
   exfalso
   have H0:∀ k:Fin r,(Q5 (A:=B) b).deg (x k)<=0:=fun k=>by
    cases x k <;> simp[Q5]
   have s:(Q5 (A:=B) b).deg (x t) < 0:=by simp[Q5,hxt]
   have c:(∑ k:Fin r,(Q5 (A:=B) b).deg (x k)) < ∑ _k:Fin r,(0:ℤ):=Finset.sum_lt_sum (fun k _=>H0 k) ⟨t,VQ t,s⟩;simp only[X5] at c;change (∑ k:Fin r,(Q5 (A:=B) b).deg (x k))=0 at l;omega
 have w:∀ F:(Zu (Q5 (A:=B) b) r).obj 0,QO ((Q4 B 0).O r) 0 ((Jl r (Z7 (A:=B) b)).f 0 F).1 u0=QO ((Q5 (A:=B) b).O r) 0 F.1 x0:=by
  intro F;change QO _ 0 ((Q1 r (Z7 (A:=B) b)).eval 0 F.1) u0=_;rw[Jk];simp only[Q0.QK,LinearMap.coe_mk,AddHom.coe_mk];rw[VS x0]
  ·have e:(Q1 r (Z7 (A:=B) b)).Q3 u0 x0=1:=by
    change (∏ k:Fin r,(Z7 (A:=B) b).Q3 (u0 k) (x0 k))=1
    refine qc fun k _=>?_
    rw[v k];rfl
   rw[e,XR]
  ·intro x _ p;have d:((Q5 (A:=B) b).O r).deg x≠0:=fun hd=>p (z x hd);rw[Z4 _ d,Xe]
  ·intro o;exact (o (VQ _)).elim
 constructor
 ·intro n m H1;apply VW;apply Jd;funext x
  by_cases hd:((Q5 (A:=B) b).O r).deg x=0
  ·rw[z x hd,<-w n,<-w m,H1]
  ·rw[Z4 _ hd,Z4 _ hd]
 ·intro Y;have y:((∅:Finset (Fin (b-1))).card:ℤ)=-(0:ℤ):=rfl;let a:(Zu (Q5 (A:=B) b) r).obj 0:=Y8 b r ∅ q y;let F:(Zu (Q5 (A:=B) b) r).obj 0:=JX (QO ((Q4 B 0).O r) 0 Y.1 u0) a;refine ⟨F,?_⟩;apply VW;apply Jd;funext u;have hu:u=u0:=funext fun _=>KR _ _;rw[hu,w F]
  refine (JE _ _ _).trans ?_
  have hb:QO ((Q5 (A:=B) b).O r) 0 a.1 x0=1:=by
   change QO ((Q5 (A:=B) b).O r) 0
    (Y8 b r ∅ q y).1 (QI b r ∅ q)=1
   rw[Jz,Xc rfl]
  rw[hb,XL]
lemma Kd [VK B] {a b:ℕ} (ha:1<=a) (c:ZL a b) (r:ℕ) (u:Fin (b+1)->B) (hu:∃ j,IsUnit (u j)):ZP (Jl r (Kb ha u)) 0:=by
 obtain ⟨e1,e0,f,q⟩:=c B u hu;let e:=Jj u e1 e0 f q;have h:=WC ha u e1 e0 f q;have g:(Jl r (Z7 (A:=B) b)).comp (Jl r e.toMap)=Jl r (Kb ha u):=(by apply Ym;intro n v;apply VW;change (Q1 r (Z7 b)).eval n ((Q1 r e.toMap).eval n v.1)=(Q1 r (Kb ha u)).eval n v.1;rw[<-Q0.eval_comp,<-Jo,h]);have l:ZP (Jl r e.toMap) 0:=J5 (ZX r e) 0
 have z:∀ j k (v:(Zu (Q5 (A:=B) b) r).obj j),(Zu (Q5 (A:=B) b) r).d j k v=0:=by
  intro j k v;apply VW;funext x;change (∑ a:Zo ((Q5 (A:=B) b).O r) j,((Q5 (A:=B) b).O r).mat x.1 a.1*v.1 a)=0
  refine VT fun a _=>?_
  have hm:((Q5 (A:=B) b).O r).mat x.1 a.1=0:=by
   simp only[Q7.O]
   exact VT fun p _=>by split_ifs <;> simp[Q5]
  rw[hm,X2]
 have y:∀ j k (v:(Zu (Q4 B 0) r).obj j),(Zu (Q4 B 0) r).d j k v=0:=by
  intro j k v;apply VW;funext x;change (∑ a:Zo ((Q4 B 0).O r) j,((Q4 B 0).O r).mat x.1 a.1*v.1 a)=0
  refine VT fun a _=>?_
  have hm:((Q4 B 0).O r).mat x.1 a.1=0:=by
   simp only[Q7.O]
   exact VT fun p _=>by split_ifs <;> simp[Q4]
  rw[hm,X2]
 have w:ZP (Jl r (Z7 (A:=B) b)) 0:=WO _ 0 z y (YM b r);rw[<-g];exact KB w l
end Arrow1
section ContractionAndArrow2
variable {A:Type} [VO A][Algebra VP A]
def piRawGMap {C:Q7 A} (r:ℕ) (α:Q0 C (Q4 A 0)):Q0 (C.O (r+1)) (C.O r) where
 Q3 y x:=(if ∀ k:Fin r,y k=x k.castSucc then 1 else 0)*α.Q3 () (x (last r))
 QW y x h:=by
  split_ifs with b
  ·rw[XR]
   have d:C.deg (x (last r))≠0:=by
    intro h0;apply h;change (∑ k:Fin (r+1),C.deg (x k))=∑ k:Fin r,C.deg (y k);rw[jy,h0,Xo]
    exact VR rfl fun k _=>by rw[b k]
   exact α.QW () (x (last r)) d
  ·rw[X2]
 comm y x:=by
  let y':Fin r->C.ι:=y;let x':Fin (r+1)->C.ι:=x
  have hL:(∑ c:(C.O (r+1)).ι,((if ∀ k:Fin r,y' k=c k.castSucc then (1:A) else 0)*α.Q3 () (c (last r)))*(C.O (r+1)).mat c x')=∑ p:Fin r,Q8 (∑ q∈univ.filter (· < p),C.deg (x' q.castSucc))•((if ∀ q:Fin r,q≠p->y' q=x' q.castSucc then C.mat (y' p) (x' p.castSucc) else 0)*α.Q3 () (x' (last r))):=by
   have u:(∑ c:Fin (r+1)->C.ι,((if ∀ k:Fin r,y' k=c k.castSucc then (1:A) else 0)*α.Q3 () (c (last r)))*(C.O (r+1)).mat c x')=∑ a:C.ι,α.Q3 () a*(C.O (r+1)).mat (snoc y' a) x':=by
    let e:(Fin r->C.ι)×C.ι≃(Fin (r+1)->C.ι):=
     {toFun:=fun p=>snoc p.1 p.2
      invFun:=fun c=>(fun k=>c k.castSucc,c (last r))
      left_inv:=fun ⟨f,a⟩=>by
       apply Xr
       ·funext k;exact snoc_castSucc f a k
       ·exact snoc_last f a
      right_inv:=fun c=>by
       funext t;refine lastCases ?_ ?_ t
       ·exact snoc_last (fun k=>c k.castSucc) (c (last r))
       ·intro k;exact snoc_castSucc (fun k=>c k.castSucc) (c (last r)) k }
    have m:(∑ c:Fin (r+1)->C.ι,((if ∀ k:Fin r,y' k=c k.castSucc then (1:A) else 0)*α.Q3 () (c (last r)))*(C.O (r+1)).mat c x')=∑ p:(Fin r->C.ι)×C.ι,((if ∀ k:Fin r,y' k=(e p) k.castSucc then (1:A) else 0)*α.Q3 () ((e p) (last r)))*(C.O (r+1)).mat (e p) x':=jO e.symm _ _ (fun c=>by
      have H1:e (e.symm c)=c:=e.apply_symm_apply c
      rw[H1])
    rw[m,Xb,VS y']
    ·refine VR rfl fun a _=>?_
     have h1:∀ k:Fin r,y' k=snoc y' a k.castSucc:=fun k=>(snoc_castSucc y' a k).symm;have h2:snoc y' a (last r)=a:=snoc_last y' a;change ((if ∀ k:Fin r,y' k=snoc y' a k.castSucc then (1:A) else 0)*α.Q3 () (snoc y' a (last r)))*_=_;rw[Xc h1,XR,h2];rfl
    ·intro f _ v
     refine VT fun a _=>?_
     have j:¬∀ k:Fin r,y' k=snoc f a k.castSucc:=fun H0=>v (funext fun k=>((H0 k).trans (snoc_castSucc f a k)).symm);change ((if ∀ k:Fin r,y' k=snoc f a k.castSucc then (1:A) else 0)*_)*_=0;rw[X1 j,X2,X2]
    ·intro g;exact (g (VQ _)).elim
   refine u.trans ?_
   simp only[Q7.O,Xd];rw[X9,jy]
   have o:(∑ a:C.ι,α.Q3 () a*(if ∀ q:Fin (r+1),q≠last r->snoc y' a q=x' q then Q8 (∑ q∈univ.filter (· < last r),C.deg (x' q))•C.mat (snoc y' a (last r)) (x' (last r)) else 0))=0:=by
    have w:∀ a:C.ι,(∀ q:Fin (r+1),q≠last r->snoc y' a q=x' q)<->(∀ k:Fin r,y' k=x' k.castSucc):=fun a=>by
     constructor
     ·intro h k;rw[<-snoc_castSucc y' a k];exact h k.castSucc (jb k)
     ·intro h q hq;obtain ⟨k,rfl⟩:=Fin.exists_castSucc_eq.2 hq;rw[snoc_castSucc];exact h k
    by_cases z:∀ k:Fin r,y' k=x' k.castSucc
    ·have s:∀ a:C.ι,α.Q3 () a*(if ∀ q:Fin (r+1),q≠last r->snoc y' a q=x' q then Q8 (∑ q∈univ.filter (· < last r),C.deg (x' q))•C.mat (snoc y' a (last r)) (x' (last r)) else 0)=Q8 (∑ q∈univ.filter (· < last r),C.deg (x' q))•(α.Q3 () a*C.mat a (x' (last r))):=fun a=>by
      rw[Xc ((w a).2 z),snoc_last,qw]
     simp_rw[s,<-Xa]
     have n:=α.comm () (x' (last r));simp only[Q4,X2,X5] at n;rw[n,X8]
    ·refine VT fun a _=>?_
     rw[X1 (fun h=>z ((w a).1 h)),Xe]
   rw[o,Xo]
   refine VR rfl fun p _=>?_
   rw[VS (x' (last r))]
   ·have w:(∀ q:Fin (r+1),q≠p.castSucc->snoc y' (x' (last r)) q=x' q)<->(∀ q:Fin r,q≠p->y' q=x' q.castSucc):=by
     constructor
     ·intro h q hq;rw[<-snoc_castSucc y' (x' (last r)) q];exact h q.castSucc (fun b=>hq (Fin.castSucc_inj.1 b))
     ·intro h q hq
      revert hq
      refine lastCases ?_ ?_ q
      ·intro _;exact snoc_last _ _
      ·intro k hq;rw[snoc_castSucc];exact h k (fun b=>hq (VV Fin.castSucc b))
    have l:(∑ q∈univ.filter (· < p.castSucc),C.deg (x' q))=∑ q∈univ.filter (· < p),C.deg (x' q.castSucc):=by
     have b:univ.filter (· < p.castSucc)=(univ.filter (· < p)).map ⟨Fin.castSucc,Fin.castSucc_injective r⟩:=by
      ext q;simp only[X3,VQ,true_and,qo,zA];constructor
      ·intro hq;have v:q≠last r:=ne_of_lt (lt_of_lt_of_le hq (zu _));obtain ⟨k,rfl⟩:=Fin.exists_castSucc_eq.2 v;exact ⟨k,Fin.castSucc_lt_castSucc_iff.1 hq,rfl⟩
      ·rintro ⟨k,hk,rfl⟩;exact Fin.castSucc_lt_castSucc_iff.2 hk
     rw[b,jW];rfl
    rw[snoc_castSucc,l]
    by_cases z:∀ q:Fin r,q≠p->y' q=x' q.castSucc
    ·rw[Xc (w.2 z),Xc z,qw,XQ]
    ·rw[X1 (fun h=>z (w.1 h)),X1 z,Xe,X2,X8]
   ·intro a _ v
    have j:¬∀ q:Fin (r+1),q≠p.castSucc->snoc y' a q=x' q:=by
     intro h
     have:=h (last r) (jb p).symm
     rw[snoc_last] at this;exact v this
    rw[X1 j,Xe]
   ·intro g;exact (g (VQ _)).elim
  have hR:(∑ c:(C.O r).ι,(C.O r).mat y' c*((if ∀ k:Fin r,c k=x' k.castSucc then (1:A) else 0)*α.Q3 () (x' (last r))))=∑ p:Fin r,Q8 (∑ q∈univ.filter (· < p),C.deg (x' q.castSucc))•((if ∀ q:Fin r,q≠p->y' q=x' q.castSucc then C.mat (y' p) (x' p.castSucc) else 0)*α.Q3 () (x' (last r))):=by
   let x0:(C.O r).ι:=fun k=>x' k.castSucc;rw[VS x0]
   ·have h1:∀ k:Fin r,x0 k=x' k.castSucc:=fun _=>rfl;rw[Xc h1,XR];simp only[Q7.O,Xk]
    refine VR rfl fun p _=>?_
    by_cases z:∀ q:Fin r,q≠p->y' q=x' q.castSucc
    ·rw[Xc z,Xc z,qs]
    ·rw[X1 z,X1 z,X2,X8]
   ·intro c _ v;have j:¬∀ k:Fin r,c k=x' k.castSucc:=fun h=>v (funext h);rw[X1 j,X2,Xe]
   ·intro g;exact (g (VQ _)).elim
  have hL':(∑ c:(C.O (r+1)).ι,((if ∀ k:Fin r,y k=c k.castSucc then (1:A) else 0)*α.Q3 () (c (last r)))*(C.O (r+1)).mat c x)=∑ p:Fin r,Q8 (∑ q∈univ.filter (· < p),C.deg (x' q.castSucc))•((if ∀ q:Fin r,q≠p->y' q=x' q.castSucc then C.mat (y' p) (x' p.castSucc) else 0)*α.Q3 () (x' (last r))):=(VR rfl fun c _=>by
    congr 2;by_cases h:∀ k:Fin r,y' k=c k.castSucc
    ·exact (Xc h).trans (Xc h).symm
    ·exact (X1 h).trans (X1 h).symm).trans hL
  exact hL'.trans hR.symm
lemma Wi {C:Q7 A} (r:ℕ) (α:Q0 C (Q4 A 0)) (F:(Fin (r+1)->C.ι)->A) (y:Fin r->C.ι):(piRawGMap r α).QK F y=∑ a:C.ι,α.Q3 () a*F (snoc y a):=by
 simp only[Q0.QK,piRawGMap,LinearMap.coe_mk,AddHom.coe_mk]
 let e:(Fin r->C.ι)×C.ι≃(Fin (r+1)->C.ι):=
  {toFun:=fun p=>snoc p.1 p.2
   invFun:=fun c=>(fun k=>c k.castSucc,c (last r))
   left_inv:=fun ⟨f,a⟩=>Xr (funext fun k=>snoc_castSucc f a k) (snoc_last f a)
   right_inv:=fun c=>funext fun t=>lastCases (snoc_last (fun k=>c k.castSucc) (c (last r)))
    (fun k=>snoc_castSucc (fun k=>c k.castSucc) (c (last r)) k) t }
 have h1:(∑ x:(C.O (r+1)).ι,((if ∀ k:Fin r,y k=x k.castSucc then (1:A) else 0)*α.Q3 () (x (last r)))*F x)=∑ p:(Fin r->C.ι)×C.ι,((if ∀ k:Fin r,y k=(e p) k.castSucc then (1:A) else 0)*α.Q3 () ((e p) (last r)))*F (e p):=jO e.symm _ _ fun c=>by
   have j:e (e.symm c)=c:=e.apply_symm_apply c;rw[j]
 refine (VR rfl fun x _=>?_).trans (h1.trans ?_)
 ·congr 2;by_cases h:∀ k:Fin r,y k=x k.castSucc
  ·exact (Xc h).trans (Xc h).symm
  ·exact (X1 h).trans (X1 h).symm
 rw[Xb,VS y]
 ·refine VR rfl fun a _=>?_
  have hk:∀ k:Fin r,y k=(e (y,a)) k.castSucc:=fun k=>(snoc_castSucc y a k).symm;have hl:(e (y,a)) (last r)=a:=snoc_last y a;rw[Xc hk,XR,hl];rfl
 ·intro f _ w
  refine VT fun a _=>?_
  have q:¬∀ k:Fin r,y k=(e (f,a)) k.castSucc:=fun h=>w (funext fun k=>((h k).trans (snoc_castSucc f a k)).symm);rw[X1 q,X2,X2]
 ·intro z;exact (z (VQ _)).elim
def QT {r:ℕ} (q:VJ (Fin r)):VJ (Fin (r+1)) where
 toFun t:=lastCases (last r) (fun k=>(q k).castSucc) t
 invFun t:=lastCases (last r) (fun k=>(q.symm k).castSucc) t
 left_inv t:=lastCases (by simp) (fun k=>by simp) t
 right_inv t:=lastCases (by simp) (fun k=>by simp) t
lemma ZW {r:ℕ} (q:VJ (Fin r)) (k:Fin r):QT q k.castSucc=(q k).castSucc:=by simp[QT]
lemma JR {r:ℕ} (q:VJ (Fin r)):QT q (last r)=last r:=by simp[QT]
lemma Ya {C:Q7 A} {r:ℕ} (j:VJ (Fin r)) (x:Fin (r+1)->C.ι):V (C:=C) (QT j) x=V (C:=C) j (fun k=>x k.castSucc):=by
 simp only[V];have w:Injective (fun p:Fin r×Fin r=>(p.1.castSucc,p.2.castSucc)):=(by intro a b h;rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩;simp only[zD,Fin.castSucc_inj] at h;exact Xr h.1 h.2);let d:Fin r×Fin r ↪ Fin (r+1)×Fin (r+1):=⟨_,w⟩;have g:(Z9 r).map d⊆Z9 (r+1):=(by intro q hq;simp only[qo,Z9,X3] at hq ⊢;rcases hq with ⟨p,⟨_,hp⟩,rfl⟩;exact ⟨Finset.mem_product.2 ⟨VQ _,VQ _⟩,Fin.castSucc_lt_castSucc_iff.2 hp⟩);rw[<-Finset.prod_subset g]
 ·rw[Finset.prod_map]
  refine Xj rfl fun p _=>?_
  have h1:(QT j) (d p).2=(j p.2).castSucc:=ZW j p.2;have h2:(QT j) (d p).1=(j p.1).castSucc:=ZW j p.1;rw[h1,h2]
  by_cases h:j p.2 < j p.1
  ·rw[Xc (Fin.castSucc_lt_castSucc_iff.2 h),Xc h];rfl
  ·rw[X1 (fun h'=>h (Fin.castSucc_lt_castSucc_iff.1 h')),X1 h]
 ·intro q hq l;have z:q.1 < q.2:=(X3.1 hq).2
  have n:q.2=last r:=by
   by_contra hne2
   obtain ⟨e,v⟩:=Fin.exists_castSucc_eq.2 hne2;have m:q.1≠last r:=ne_of_lt (lt_of_lt_of_le z (zu _));obtain ⟨f,y⟩:=Fin.exists_castSucc_eq.2 m;apply l;simp only[qo,Z9,X3];refine ⟨(f,e),⟨Finset.mem_product.2 ⟨VQ _,VQ _⟩,?_⟩,?_⟩
   ·rw[<-y,<-v] at z;exact Fin.castSucc_lt_castSucc_iff.1 z
   ·exact Xr y v
  rw[n,JR];have c:¬last r < QT j q.1:=not_lt.2 (zu _);rw[X1 c]
lemma Kl {C:Q7 A} (r:ℕ) (α:Q0 C (Q4 A 0)) (q:VJ (Fin r)) (F:(Fin (r+1)->C.ι)->A):QU (C:=C) q ((piRawGMap r α).QK F)=(piRawGMap r α).QK (QU (C:=C) (QT q) F):=by
 funext y;change V (C:=C) q (y∘q)•(piRawGMap r α).QK F (y∘q)=(piRawGMap r α).QK (QU (C:=C) (QT q) F) y;rw[Wi,Wi,Xa]
 refine VR rfl fun a _=>?_
 have z:snoc y a∘↑(QT q)=snoc (y∘q) a:=by
  funext t;refine lastCases ?_ ?_ t
  ·simp[JR,snoc_last]
  ·intro k;simp[ZW,snoc_castSucc]
 rw[Jv,z,Ya]
 have w:(fun k:Fin r=>snoc (y∘q) a k.castSucc)=y∘q:=
  funext fun k=>snoc_castSucc (y∘q) a k
 rw[w,qw]
def piGMap {C:Q7 A} (r:ℕ) (α:Q0 C (Q4 A 0)):Q0 (C.O (r+1)) (C.O r):=(piRawGMap r α).comp (W C (r+1))
lemma Wu {C:Q7 A} (r:ℕ) (α:Q0 C (Q4 A 0)):(W C r).comp (piGMap r α)=(piGMap r α).comp (W C (r+1)):=by
 have hR:(piGMap r α).comp (W C (r+1))=piGMap r α:=(by simp only[piGMap,Q0.comp_assoc,QZ]);rw[hR];apply Q0.ext;intro s t;rw[<-Q0.evalTot_single,<-Q0.evalTot_single,Q0.evalTot_comp,Zj]
 have q:∀ z:VJ (Fin r),QU (C:=C) z ((piGMap r α).QK (single (M:=fun _=>A) t 1))=(piGMap r α).QK (single (M:=fun _=>A) t 1):=by
  intro z;simp only[piGMap,Q0.evalTot_comp,Zj];let t':Fin (r+1)->C.ι:=t
  exact (Kl r α z (Zn C (r+1) (single (M:=fun _=>A) t' 1))).trans
   (VV ((piRawGMap r α).QK) (JC C (r+1) (QT z) (single (M:=fun _=>A) t' 1)))
 exact X4 (Wt C r _ q) s
lemma KV (r:ℕ) {j w:Q7 A} (g:Q0 j w) (z:Q0 j (Q4 A 0)) (q:Q0 w (Q4 A 0)) (d:q.comp g=z):(piGMap r q).comp (Q1 (r+1) g)=(Q1 r g).comp (piGMap r z):=by
 have e:(piRawGMap r q).comp (Q1 (r+1) g)=(Q1 r g).comp (piRawGMap r z):=by
  apply Q0.ext;intro y x
  have hL:((piRawGMap r q).comp (Q1 (r+1) g)).Q3 y x=(∏ k:Fin r,g.Q3 (y k) (x k.castSucc))*(q.comp g).Q3 () (x (last r)):=by
   rw[<-Q0.evalTot_single,Q0.evalTot_comp]
   refine (Wi r q ((Q1 (r+1) g).QK (single (M:=fun _=>A) x 1)) y).trans ?_
   have v:∀ a:w.ι,q.Q3 () a*(Q1 (r+1) g).QK (single (M:=fun _=>A) x 1) (snoc y a)=(∏ k:Fin r,g.Q3 (y k) (x k.castSucc))*(q.Q3 () a*g.Q3 a (x (last r))):=fun a=>by
    have b:(Q1 (r+1) g).QK (single (M:=fun _=>A) x 1) (snoc y a)=(Q1 (r+1) g).Q3 (snoc y a) x:=Q0.evalTot_single (Q1 (r+1) g) x (snoc y a);rw[b];change q.Q3 () a*(∏ t:Fin (r+1),g.Q3 (snoc y a t) (x t))=_;rw[Fin.prod_univ_castSucc,show snoc (y:Fin r->w.ι) a (last r)=a from snoc_last _ _]
    have hp:(∏ k:Fin r,g.Q3 (snoc y a k.castSucc) (x k.castSucc))=∏ k:Fin r,g.Q3 (y k) (x k.castSucc):=Xj rfl fun k _=>by rw[show snoc (y:Fin r->w.ι) a k.castSucc=y k from snoc_castSucc _ _ _]
    rw[hp];ring
   simp_rw[v,<-Xd];rfl
  have hR:((Q1 r g).comp (piRawGMap r z)).Q3 y x=(∏ k:Fin r,g.Q3 (y k) (x k.castSucc))*z.Q3 () (x (last r)):=by
   simp only[Q0.comp,piRawGMap];let x0:(j.O r).ι:=fun k=>x k.castSucc;rw[VS x0]
   ·have h1:∀ k:Fin r,x0 k=x k.castSucc:=fun _=>rfl;rw[Xc h1,XR];rfl
   ·intro c _ m;have f:¬∀ k:Fin r,c k=x k.castSucc:=fun h=>m (funext h);rw[X1 f,X2,Xe]
   ·intro l;exact (l (VQ _)).elim
  rw[hL,d,<-hR]
 simp only[piGMap]
 calc ((piRawGMap r q).comp (W w (r+1))).comp (Q1 (r+1) g)
     = (piRawGMap r q).comp ((W w (r+1)).comp (Q1 (r+1) g)):=Q0.comp_assoc _ _ _
   _=(piRawGMap r q).comp ((Q1 (r+1) g).comp (W j (r+1))):=by
       rw[Z8]
   _=((piRawGMap r q).comp (Q1 (r+1) g)).comp (W j (r+1)):=(Q0.comp_assoc _ _ _).symm
   _=((Q1 r g).comp (piRawGMap r z)).comp (W j (r+1)):=by rw[e]
   _=(Q1 r g).comp ((piRawGMap r z).comp (W j (r+1))):=Q0.comp_assoc _ _ _
def Y0 {C:Q7 A} (r:ℕ) (α:Q0 C (Q4 A 0)):Qj (Zu C (r+1)) (Zu C r):=ZI (piGMap r α) (Wu r α)
lemma Ux (r:ℕ) {j w:Q7 A} (g:Q0 j w) (z:Q0 j (Q4 A 0)) (q:Q0 w (Q4 A 0)) (y:q.comp g=z):(Y0 r q).comp (Jl (r+1) g)=(Jl r g).comp (Y0 r z):=by apply Ym;intro n v;apply VW;change (piGMap r q).eval n ((Q1 (r+1) g).eval n v.1)=(Q1 r g).eval n ((piGMap r z).eval n v.1);rw[<-Q0.eval_comp,<-Q0.eval_comp,KV r g z q y]
lemma Y4 {b r:ℕ} {n:ℤ} (F:(Zu (Q5 (A:=A) b) (r+1)).obj n) (y:Fin r->(Q5 (A:=A) b).ι):QO ((Q5 (A:=A) b).O r) n ((Y0 r (Z7 (A:=A) b)).f n F).1 y=QO ((Q5 (A:=A) b).O (r+1)) n F.1 (snoc y (Sum.inr ())):=by
 change QO _ n ((piGMap r (Z7 b)).eval n F.1) y=_;rw[Jk,piGMap,Q0.evalTot_comp];have q:(W (Q5 (A:=A) b) (r+1)).QK (QO _ n F.1)=QO _ n F.1:=(by rw[<-Jk,F.2]);rw[q]
 refine (Wi r (Z7 (A:=A) b) (QO _ n F.1) y).trans ?_
 rw[W7];simp only[Kh,Kg,X2,X5,XK,XR]
lemma Yx {b r:ℕ} (I:Finset (Fin (b-1))) (hI:I.card<=r):snoc (QI (B:=A) b r I hI) (Sum.inr ():(Q5 (A:=A) b).ι)=QI (B:=A) b (r+1) I (XT hI):=by
 funext t;refine lastCases ?_ ?_ t
 ·refine (snoc_last (QI (B:=A) b r I hI) (Sum.inr ():(Q5 (A:=A) b).ι)).trans ?_
  exact (QV I (XT hI) (by simp;omega)).symm
 ·intro k
  refine (snoc_castSucc (QI (B:=A) b r I hI) (Sum.inr ():(Q5 (A:=A) b).ι) k).trans ?_
  by_cases hk:k.val < I.card
  ·rw[J8 I hI hk,J8 I (XT hI) hk];rfl
  ·rw[QV I hI hk,QV I (XT hI) hk]
lemma Km (b:ℕ) (n:ℤ):Bijective ((Y0 (b-1) (Z7 (A:=A) b)).f n):=by
 have c:∀ I:Finset (Fin (b-1)),I.card<=b-1:=fun I=>(qm I).trans_eq (Xn _)
 have d:∀(m:ℕ) (hm:b-1<=m) (a y:(Zu (Q5 (A:=A) b) m).obj n),(∀(I:Finset (Fin (b-1))) (H8:(I.card:ℤ)=-n),QO _ n a.1 (QI b m I (zg (c I) hm))=QO _ n y.1 (QI b m I (zg (c I) hm))) →
   a=y:=by
  intro m hm a y u;apply VW;apply Jd;funext x
  by_cases o:((Q5 (A:=A) b).O m).deg x=n
  ·by_cases l:∃ k g j,x k=Sum.inl j/\x g=Sum.inl j/\k≠g
   ·obtain ⟨k,g,j,h1,h2,t⟩:=l;rw[ZD (ZE a) t h1 h2,ZD (ZE y) t h1 h2]
   ·push Not at l
    obtain ⟨v,σ,hx⟩:=JP x l;let I:=Jp x
    have H0:∀ F:(Zu (Q5 (A:=A) b) m).obj n,QO _ n F.1 x=V (C:=Q5 (A:=A) b) σ (QI b m I v∘σ)•QO _ n F.1 (QI b m I v):=fun F=>by
     have h:=X4 (ZE F σ) (QI b m I v);rw[Wj] at h
     rw[hx];calc QO _ n F.1 (QI b m I v∘σ)=(1:VP)•_:=(Xu _ _).symm
      _=_:=by rw[<-Zb (C:=Q5 (A:=A) b) σ (QI b m I v∘σ),mul_smul,h]
    rw[H0 a,H0 y];congr 1;have H4:(I.card:ℤ)=-n:=(by rw[hx,Wz,YP] at o;change ((Jp x).card:ℤ)=-n;omega);exact u I H4
  ·rw[Z4 _ o,Z4 _ o]
 constructor
 ·intro a y H7;apply d (b-1+1) (Nat.le_succ _);intro I hI;have h1:=Y4 a (QI b (b-1) I (c I));have h2:=Y4 y (QI b (b-1) I (c I));rw[Yx] at h1 h2;rw[<-h1,<-h2,H7]
 ·intro G;let r:Finset (Finset (Fin (b-1))):=univ.filter fun I=>(I.card:ℤ)=-n;let z (I:Finset (Fin (b-1))) (hI:(I.card:ℤ)=-n):(QA ((Q5 (A:=A) b).O (b-1+1)) (W (Q5 (A:=A) b) (b-1+1))).obj n:=Y8 b (b-1+1) I (XT (c I)) hI;let H1 (I:Finset (Fin (b-1))):A:=QO _ n G.1 (QI b (b-1) I (c I));let e (I:Finset (Fin (b-1))):(QA ((Q5 (A:=A) b).O (b-1+1)) (W (Q5 (A:=A) b) (b-1+1))).obj n:=if hI:(I.card:ℤ)=-n then JX (H1 I) (z I hI) else 0;let q (I:Finset (Fin (b-1))) (hI:(I.card:ℤ)=-n):(QA ((Q5 (A:=A) b).O (b-1)) (W (Q5 (A:=A) b) (b-1))).obj n:=(Y0 (b-1) (Z7 (A:=A) b)).f n (z I hI);let w (I:Finset (Fin (b-1))):(QA ((Q5 (A:=A) b).O (b-1)) (W (Q5 (A:=A) b) (b-1))).obj n:=if hI:(I.card:ℤ)=-n then JX (H1 I) (q I hI) else 0;let s:(Zu (Q5 (A:=A) b) (b-1+1)).obj n:=∑ I∈r,e I;refine ⟨s,?_⟩;apply d (b-1) zG;intro J hJ;have H2:J∈r:=X3.2 ⟨VQ _,hJ⟩
  have H5:(Y0 (b-1) (Z7 (A:=A) b)).f n s=∑ I∈r,w I:=by
   refine (XC ((Y0 (b-1) (Z7 (A:=A) b)).f n) e r).trans ?_
   refine VR rfl fun I _=>?_
   dsimp only[e,w,q]
   by_cases hI:(I.card:ℤ)=-n
   ·rw[X6 hI,X6 hI];exact WA _ _ _ _
   ·rw[X7 hI,X7 hI];exact VZ _
  rw[H5]
  refine (Yt (C:=(Q5 (A:=A) b).O (b-1)) (p:=W (Q5 (A:=A) b) (b-1)) r w _).trans ?_
  rw[VS J]
  ·dsimp only[w];rw[X6 hJ]
   refine (JE _ _ _).trans ?_
   have h1:=Y4 (z J hJ) (QI b (b-1) J (c J));rw[Yx] at h1;have h2:QO _ n (q J hJ).1 (QI b (b-1) J (c J))=1:=h1.trans (by dsimp only[z];rw[Jz,Xc rfl]);rw[h2,XL]
  ·intro I _ t;dsimp only[w]
   by_cases hI:(I.card:ℤ)=-n
   ·rw[X6 hI]
    refine (JE _ _ _).trans ?_
    have h1:=Y4 (z I hI) (QI b (b-1) J (c J));rw[Yx] at h1;have h2:QO _ n (q I hI).1 (QI b (b-1) J (c J))=0:=h1.trans (by dsimp only[z];rw[Jz,X1 t]);rw[h2,Xe]
   ·rw[X7 hI];exact X4 (Wl (C:=(Q5 (A:=A) b).O (b-1)) (p:=W (Q5 (A:=A) b) (b-1)) (n:=n)) _
  ·intro H6;exact (H6 H2).elim
lemma Uo {B:Type} [VO B][Algebra VP B][VK B]
  {a b:ℕ} (ha:1<=a) (v:ZL a b)
  (u:Fin (b+1)->B) (hu:∃ j,IsUnit (u j)):
  (Y0 (b-1) (Kb ha u)).ZR:=by
 obtain ⟨e1,e0,y,q⟩:=v B u hu;let z:=Jj u e1 e0 y q;have c:=WC ha u e1 e0 y q;have e:=Ux (b-1) z.toMap (Kb ha u) (Z7 b) c;have f:(Jl (b-1+1) z.toMap).ZR:=ZX (b-1+1) z;have d:(Jl (b-1) z.toMap).ZR:=ZX (b-1) z;have w:(Y0 (b-1) (Z7 (A:=B) b)).ZR:=Qj.isQis_of_bijective _ (Km b);have hL:((Y0 (b-1) (Z7 (A:=B) b)).comp (Jl (b-1+1) z.toMap)).ZR:=Qj.isQis_comp w f;rw[e] at hL;exact Qj.isQis_of_comp_left hL d
end ContractionAndArrow2
section DualContractionAndArrow5
variable {A:Type} [VO A][Algebra VP A]
lemma WT (C:Q7 A) (r:ℕ) (d:ℤ):Qc C r (Q4 A d) 1=Q0.Qi (W C r) ((Q4 A d).O 1):=by simp only[Qc,KH,Q0.homPost_id,Q0.id_comp]
lemma KI {C:Q7 A} (r:ℕ) (α:Q0 C (Q4 A 0)) (d:ℤ):(Qc C (r+1) (Q4 A d) 1).comp (Q0.Qi (piGMap r α) ((Q4 A d).O 1))=(Q0.Qi (piGMap r α) ((Q4 A d).O 1)).comp (Qc C r (Q4 A d) 1):=by rw[WT,WT,<-Q0.homPre_comp,<-Q0.homPre_comp,Wu]
def W2 {C:Q7 A} (r:ℕ) (α:Q0 C (Q4 A 0)) (d:ℤ):Qj (Zh C r (Q4 A d) 1) (Zh C (r+1) (Q4 A d) 1):=ZI (Q0.Qi (piGMap r α) ((Q4 A d).O 1)) (KI r α d)
lemma Ut (r:ℕ) {j w:Q7 A} (g:Q0 j w) (z:Q0 j (Q4 A 0)) (q:Q0 w (Q4 A 0)) (d:ℤ) (y:q.comp g=z):(Ww (r+1) g (Q4 A d) 1).comp (W2 r q d)=(W2 r z d).comp (Ww r g (Q4 A d) 1):=by apply Ym;intro n v;apply VW;change (Q0.Qi (Q1 (r+1) g) _).eval n ((Q0.Qi (piGMap r q) _).eval n v.1)=(Q0.Qi (piGMap r z) _).eval n ((Q0.Qi (Q1 r g) _).eval n v.1);rw[<-Q0.eval_comp,<-Q0.eval_comp,<-Q0.homPre_comp,<-Q0.homPre_comp,KV r g z q y]
def Ze (d:ℤ):Fin 1->(Q4 A d).ι:=fun _=>()
lemma WS {b r:ℕ} {d n:ℤ} (G:(Zh (Q5 (A:=A) b) r (Q4 A d) 1).obj n)
  (I:Finset (Fin (b-1))) (l:I.card<=r):
  QO (((Q5 (A:=A) b).O (r+1)).hom ((Q4 A d).O 1)) n
   ((W2 r (Z7 (A:=A) b) d).f n G).1
   (QI b (r+1) I (XT l),Ze d) =
  (((r+1-I.card:ℕ):VP)/((r+1:ℕ):VP))•QO (((Q5 (A:=A) b).O r).hom ((Q4 A d).O 1)) n G.1
    (QI b r I l,Ze d):=by
 let x0:((Q5 (A:=A) b).O (r+1)).ι:=QI b (r+1) I (XT l);let y0:((Q5 (A:=A) b).O r).ι:=QI b r I l;have H0:x0=snoc y0 (Sum.inr ():(Q5 (A:=A) b).ι):=(Yx I l).symm;let g:=QO (((Q5 (A:=A) b).O r).hom ((Q4 A d).O 1)) n G.1;let H5:=(Zp G).1
 have hC:QO (((Q5 (A:=A) b).O (r+1)).hom ((Q4 A d).O 1)) n
   ((W2 r (Z7 (A:=A) b) d).f n G).1 (x0,Ze d) =
   ∑ y:((Q5 (A:=A) b).O r).ι,(piGMap r (Z7 (A:=A) b)).Q3 y x0*g (y,Ze d):=by
  change QO _ n ((Q0.Qi (piGMap r (Z7 (A:=A) b)) ((Q4 A d).O 1)).eval n G.1)
   (x0,Ze d)=_
  rw[Jk];simp only[Q0.QK,Q0.Qi,LinearMap.coe_mk,AddHom.coe_mk];let fP:((Q5 (A:=A) b).O r).ι×((Q4 A d).O 1).ι->A:=fun c=>(if (Ze d:((Q4 A d).O 1).ι)=c.2 then (piGMap r (Z7 (A:=A) b)).Q3 c.1 x0 else 0)*g c;have Hv:(∑ c:(((Q5 (A:=A) b).O r).hom ((Q4 A d).O 1)).ι,(@ite A ((Ze d:((Q4 A d).O 1).ι)=c.2) (Classical.propDecidable _) ((piGMap r (Z7 (A:=A) b)).Q3 c.1 x0) 0)*g c)=∑ c:((Q5 (A:=A) b).O r).ι×((Q4 A d).O 1).ι,fP c:=VR rfl fun c _=>rfl
  refine Hv.trans ?_
  rw[Xb]
  refine VR rfl fun y _=>?_
  refine (VS (Ze d:((Q4 A d).O 1).ι) (fun u _ Hy=>(Hy (funext fun _=>KR _ _)).elim) (fun Hx=>(Hx (VQ _)).elim)).trans ?_
  dsimp only[fP];rw[Xc rfl]
 have h6:∀ y:((Q5 (A:=A) b).O r).ι,(piGMap r (Z7 (A:=A) b)).Q3 y x0=((factorial (r+1):VP)⁻¹)•∑ q:VJ (Fin (r+1)),if snoc y (Sum.inr ():(Q5 (A:=A) b).ι)∘q=x0 then algebraMap VP A (V (C:=Q5 (A:=A) b) q x0) else 0:=fun y=>by
  rw[<-Q0.evalTot_single,piGMap,Q0.evalTot_comp]
  refine (Wi r (Z7 (A:=A) b) ((W (Q5 (A:=A) b) (r+1)).QK (single (M:=fun _=>A) x0 1)) y).trans ?_
  rw[W7];simp only[Kh,Kg,X2,X5,XK,XR]
  have Hw:(W (Q5 (A:=A) b) (r+1)).QK (single (M:=fun _=>A) x0 1)
    (snoc y (Sum.inr ():(Q5 (A:=A) b).ι)) =
    (W (Q5 (A:=A) b) (r+1)).Q3 (snoc y (Sum.inr ():(Q5 (A:=A) b).ι)) x0:=
   Q0.evalTot_single (W (Q5 (A:=A) b) (r+1)) x0 (snoc y (Sum.inr ():(Q5 (A:=A) b).ι))
  rw[Hw];simp only[W]
  congr 1;refine VR rfl fun q _=>by
   by_cases h:snoc y (Sum.inr ():(Q5 (A:=A) b).ι)∘q=x0
   ·exact (Xc h).trans (Xc h).symm
   ·exact (X1 h).trans (X1 h).symm
 rw[hC]
 simp_rw[h6,qs,Xk]
 rw[<-Xa,X9];let z:Finset (VJ (Fin (r+1))):=univ.filter fun q=>I.card<=(q.symm (last r)).val
 have Hn:∀ q:VJ (Fin (r+1)),(∑ y:((Q5 (A:=A) b).O r).ι,(if snoc y (Sum.inr ():(Q5 (A:=A) b).ι)∘q=x0 then algebraMap VP A (V (C:=Q5 (A:=A) b) q x0) else 0)*g (y,Ze d))=if q∈z then g (y0,Ze d) else 0:=by
  intro q
  by_cases H6:q∈z
  ·rw[Xc H6];have H4:I.card<=(q.symm (last r)).val:=(X3.1 H6).2;let Ha:((Q5 (A:=A) b).O r).ι:=fun k=>x0 (q.symm k.castSucc)
   have Hb:snoc Ha (Sum.inr ():(Q5 (A:=A) b).ι)∘q=x0:=by
    funext t;simp only[Function.comp_apply]
    by_cases H7:q t=last r
    ·rw[H7]
     refine (snoc_last Ha (Sum.inr ():(Q5 (A:=A) b).ι)).trans ?_
     have ht:t=q.symm (last r):=by rw[<-H7,XW]
     rw[ht];exact (QV I (XT l) (not_lt.2 H4)).symm
    ·obtain ⟨k,hk⟩:=Fin.exists_castSucc_eq.2 H7;rw[<-hk]
     refine (snoc_castSucc Ha (Sum.inr ():(Q5 (A:=A) b).ι) k).trans ?_
     dsimp only[Ha];rw[hk,XW]
   rw[VS Ha]
   ·rw[Xc Hb,<-VX];let t:=q.symm (last r);let j:VJ (Fin (r+1)):=Equiv.swap t (last r);have m:(q*j) (last r)=last r:=(by change q (Equiv.swap t (last r) (last r))=last r;rw[XJ];exact qk q _)
    have h0:∀ k:Fin r,(q*j) k.castSucc≠last r:=fun k o=>by
     have:=(q*j).injective (o.trans m.symm)
     exact jb k this
    let H2:Fin r->Fin r:=fun k=>⟨((q*j) k.castSucc).val,Fin.lt_last_iff_ne_last.2 (h0 k)⟩
    have Hf:Injective H2:=fun He Hd h=>by
     have hv:((q*j) He.castSucc).val=((q*j) Hd.castSucc).val:=by
      simpa [H2] using VV Fin.val h
     exact Fin.castSucc_inj.1 ((q*j).injective (XS hv))
    let w:VJ (Fin r):=ofBijective H2 (Finite.injective_iff_bijective.1 Hf)
    have x:q*j=QT w:=by
     ext u;refine lastCases ?_ ?_ u
     ·rw[m,JR]
     ·intro k;rw[ZW];rfl
    have H8:x0∘j=x0:=by
     funext u;have Hq:x0 t=Sum.inr ():=QV I (XT l) (not_lt.2 H4);have Hr:x0 (last r)=Sum.inr ():=QV I (XT l) (by simp;omega);change x0 (Equiv.swap t (last r) u)=x0 u
     by_cases h1:u=t
     ·subst h1;rw[qn,Hq,Hr]
     ·by_cases h2:u=last r
      ·subst h2;rw[XJ,Hq,Hr]
      ·rw[XA h1 h2]
    have Hl:V (C:=Q5 (A:=A) b) j x0=1:=by
     simp only[V]
     refine qc fun p hp=>?_
     have Hi:p.1 < p.2:=(X3.1 hp).2;split_ifs with H5
     ·have h7:(Q5 (A:=A) b).deg (x0 p.1)=0\/(Q5 (A:=A) b).deg (x0 p.2)=0:=by
       by_cases hA:p.2=last r
       ·right;dsimp only[x0];rw[hA,QV I (XT l) (by simp;omega)];rfl
       ·by_cases Hs:p.2=t
        ·right;dsimp only[x0];rw[Hs,QV I (XT l) (not_lt.2 H4)];rfl
        ·by_cases Ht:p.1=t
         ·left;dsimp only[x0];rw[Ht,QV I (XT l) (not_lt.2 H4)];rfl
         ·exfalso;have hB:p.1≠last r:=ne_of_lt (lt_of_lt_of_le Hi (zu _));dsimp only[j] at H5;rw[XA Hs hA,XA Ht hB] at H5;exact not_lt_of_gt Hi H5
      rcases h7 with h1|h2
      ·rw[h1,X2,Wo]
      ·rw[h2,Xe,Wo]
     ·rfl
    have Hm:V (C:=Q5 (A:=A) b) q x0=V (C:=Q5 (A:=A) b) w⁻¹ (y0∘↑(w⁻¹)):=by
     have hm:=Jc (C:=Q5 (A:=A) b) q j x0;have Hk:x0∘↑(j.symm)=x0:=(by have H1:j.symm=j:=zv t (last r);rw[H1];exact H8);rw[Hk,Hl,XL,x,Ya] at hm;have h8:(fun k:Fin r=>x0 k.castSucc)=y0:=(by funext k;rw[H0];exact snoc_castSucc y0 (Sum.inr ():(Q5 (A:=A) b).ι) k);rw[h8] at hm;have Hz:=Jc (C:=Q5 (A:=A) b) w w⁻¹ (y0∘↑(w⁻¹));rw[mul_inv_cancel,Wa] at Hz;have Ho:(y0∘↑(w⁻¹))∘↑((w⁻¹).symm)=y0:=(by funext k;change y0 (w⁻¹ (w k))=y0 k;simp);rw[Ho] at Hz
     have:=VV (·*V (C:=Q5 (A:=A) b) w⁻¹ (y0∘↑(w⁻¹))) Hz
     rw[XR,XO,Zb,XL] at this;exact hm.symm.trans this.symm
    have Hg:Ha=y0∘↑(w⁻¹):=by
     funext k;have h1:(QT w) (w⁻¹ k).castSucc=k.castSucc:=(by rw[ZW];simp);have h2:(q*j) (w⁻¹ k).castSucc=k.castSucc:=x.symm ▸ h1;have h3:j (w⁻¹ k).castSucc=q.symm k.castSucc:=(by rw[<-h2];change j _=q.symm (q (j _));simp);change x0 (q.symm k.castSucc)=y0 (w⁻¹ k);rw[<-h3,show x0 (j (w⁻¹ k).castSucc)=(x0∘j) (w⁻¹ k).castSucc from rfl,H8,H0];exact snoc_castSucc y0 (Sum.inr ():(Q5 (A:=A) b).ι) (w⁻¹ k)
    rw[Hm,Hg];exact H5 w⁻¹ y0 (Ze d)
   ·intro y _ Hy;have Hj:snoc y (Sum.inr ():(Q5 (A:=A) b).ι)∘q≠x0:=(by intro o;apply Hy;funext k;have h1:=X4 o (q.symm k.castSucc);simp only[Function.comp_apply,qk] at h1;exact (snoc_castSucc y (Sum.inr ():(Q5 (A:=A) b).ι) k).symm.trans h1);rw[X1 Hj,X2]
   ·intro Hx;exact (Hx (VQ _)).elim
  ·rw[X1 H6]
   have Hh:(q.symm (last r)).val < I.card:=not_le.1 (by
    simpa [z] using H6)
   refine VT fun y _=>?_
   have Hj:snoc y (Sum.inr ():(Q5 (A:=A) b).ι)∘q≠x0:=(by intro o;have h1:=X4 o (q.symm (last r));simp only[Function.comp_apply,qk] at h1;have h2:(Sum.inr ():(Q5 (A:=A) b).ι)=x0 (q.symm (last r)):=(snoc_last y (Sum.inr ():(Q5 (A:=A) b).ι)).symm.trans h1;have h3:x0 (q.symm (last r))=Sum.inl (I.orderEmbOfFin rfl ⟨(q.symm (last r)).val,Hh⟩):=J8 I (XT l) Hh;rw[h3] at h2;exact nomatch h2);rw[X1 Hj,X2]
 simp_rw[Hn]
 rw[w5,j7,qd,<-zM VP z.card,Xl]
 have h9:z.card=(r+1-I.card)*factorial r:=by
  let T:Finset (Fin (r+1)):=univ.filter fun t=>I.card<=t.val
  have Hp:T.card=r+1-I.card:=by
   have Hc:Injective (fun k:Fin (r+1-I.card)=>(⟨I.card+k.val,by have:=k.isLt;omega⟩:Fin (r+1))):=(by intro a b h;exact XS (by have:=VV Fin.val h;dsimp at this;omega));let hD:Fin (r+1-I.card) ↪ Fin (r+1):=⟨_,Hc⟩
   have o:T=univ.map hD:=by
    ext t;simp only[T,hD,X3,VQ,true_and,qo]
    exact ⟨fun ht=>⟨⟨t.val-I.card,by have:=t.isLt;omega⟩,XS (by dsimp;omega)⟩,
     fun ⟨k,hk⟩=>by rw[<-hk];dsimp;omega⟩
   rw[o,qZ,XP,Xn]
  let e:{q:VJ (Fin (r+1)) // q∈z}≃{t:Fin (r+1) // t∈T}×VJ (Fin r):=
   {toFun:=fun ⟨q,H6⟩=>
     let t:=q.symm (last r);let j:=Equiv.swap t (last r);have H9:(q*j) (last r)=last r:=(by change q (Equiv.swap t (last r) (last r))=last r;rw[XJ];exact qk q _);have h4:∀ k:Fin r,(q*j) k.castSucc≠last r:=fun k o=>jb k ((q*j).injective (o.trans H9.symm));let s:Fin r->Fin r:=fun k=>⟨((q*j) k.castSucc).val,Fin.lt_last_iff_ne_last.2 (h4 k)⟩
     let w:=ofBijective s
      (Finite.injective_iff_bijective.1 fun He Hd h=>by
       have hv:((q*j) He.castSucc).val=((q*j) Hd.castSucc).val:=by
        simpa [s] using VV Fin.val h
       exact Fin.castSucc_inj.1 ((q*j).injective (XS hv)))
     (⟨t,X3.2 ⟨VQ _,(X3.1 H6).2⟩⟩,w)
    invFun:=fun ⟨⟨t,ht⟩,w⟩=>⟨QT w*Equiv.swap t (last r),X3.2 ⟨VQ _,by
       have H1:(QT w*Equiv.swap t (last r)).symm (last r)=t:=(by change (Equiv.swap t (last r)).symm ((QT w).symm (last r))=t;have h1:(QT w).symm (last r)=last r:=(QT w).symm_apply_eq.2 (JR w).symm;rw[h1,zv,XJ])
       rw[H1];exact (X3.1 ht).2⟩⟩
    left_inv:=fun ⟨q,H6⟩=>by
     apply VW;ext u;dsimp only;let t:=q.symm (last r);let j:=Equiv.swap t (last r);have H9:(q*j) (last r)=last r:=(by change q (Equiv.swap t (last r) (last r))=last r;rw[XJ];exact qk q _);have h4:∀ k:Fin r,(q*j) k.castSucc≠last r:=fun k o=>jb k ((q*j).injective (o.trans H9.symm));let s:Fin r->Fin r:=fun k=>⟨((q*j) k.castSucc).val,Fin.lt_last_iff_ne_last.2 (h4 k)⟩
     have h5:∀(Hu:Bijective s) (v:Fin (r+1)),QT (ofBijective s Hu) v=(q*j) v:=fun Hu v=>lastCases (by rw[JR,H9]) (fun k=>by
       rw[ZW];rfl) v
     change (QT (ofBijective s _) (j u)).val=(q u).val;rw[h5 _ (j u)];change (q (j (j u))).val=(q u).val;rw[Equiv.swap_apply_self]
    right_inv:=fun ⟨⟨t,ht⟩,w⟩=>by
     have H1:(QT w*Equiv.swap t (last r)).symm (last r)=t:=(by change (Equiv.swap t (last r)).symm ((QT w).symm (last r))=t;have h1:(QT w).symm (last r)=last r:=(QT w).symm_apply_eq.2 (JR w).symm;rw[h1,zv,XJ]);apply Xr
     ·exact VW H1
     ·ext k;change (((QT w*Equiv.swap t (last r))*Equiv.swap ((QT w*Equiv.swap t (last r)).symm (last r)) (last r)) k.castSucc).val=(w k).val
      rw[H1,XO,Equiv.swap_mul_self,XL,ZW];rfl }
  have:=w2 e
  simpa [zr,Fintype.card_prod,js,Hp] using this
 congr 1;rw[h9,jK,Nat.factorial_succ,jK];have hr:(factorial r:VP)≠0:=Nat.cast_ne_zero.2 (qf r);have hE:((r+1:ℕ):VP)≠0:=Nat.cast_ne_zero.2 (zp r)
 field_simp
lemma YA {b:ℕ} (hb:2<=b) {n:ℤ} (hn:n < 0):Bijective ((W2 (b-2) (Z7 (A:=A) b) (-(b-1:ℤ))).f n):=by
 let d:ℤ:=-(b-1:ℤ);have Hr:∀ I:Finset (Fin (b-1)),I.card<=b-1:=fun I=>(qm I).trans_eq (Xn _)
 have t:∀(m:ℕ) (hm:∀ I:Finset (Fin (b-1)),(I.card:ℤ)=n-d->I.card<=m) (e a:(Zh (Q5 (A:=A) b) m (Q4 A d) 1).obj n),(∀(I:Finset (Fin (b-1))) (hI:(I.card:ℤ)=n-d),QO _ n e.1 (QI b m I (hm I hI),Ze d)=QO _ n a.1 (QI b m I (hm I hI),Ze d)) →
   e=a:=by
  intro m hm e a Hj;apply VW;apply Jd;funext ⟨x,u⟩;have hu:u=Ze d:=funext fun _=>KR _ _;rw[hu]
  by_cases H8:(((Q5 (A:=A) b).O m).hom ((Q4 A d).O 1)).deg (x,Ze d)=n
  ·have H1:=(Zp e).1;have H0:=(Zp a).1
   by_cases He:∃ Hb Ha j,x Hb=Sum.inl j/\x Ha=Sum.inl j/\Hb≠Ha
   ·obtain ⟨Hb,Ha,j,h1,h2,H9⟩:=He;rw[ZD (F:=fun v=>QO _ n e.1 (v,Ze d)) (fun σ=>funext fun v=>H1 σ v (Ze d)) H9 h1 h2,ZD (F:=fun v=>QO _ n a.1 (v,Ze d)) (fun σ=>funext fun v=>H0 σ v (Ze d)) H9 h1 h2]
   ·push Not at He
    obtain ⟨s,σ,hx⟩:=JP x He;let I:=Jp x
    have Hk:∀(G:(Zh (Q5 (A:=A) b) m (Q4 A d) 1).obj n)
      (H7:∀ σ' (x':Fin m->(Q5 (A:=A) b).ι) (y':Fin 1->(Q4 A d).ι),V (C:=Q5 (A:=A) b) σ' (x'∘σ')•QO _ n G.1 (x'∘σ',y')=QO _ n G.1 (x',y')),
      QO _ n G.1 (x,Ze d)=V (C:=Q5 (A:=A) b) σ (QI b m I s∘σ)•QO _ n G.1 (QI b m I s,Ze d):=fun G H7=>by
     have h:=H7 σ (QI b m I s) (Ze d)
     rw[hx];calc QO _ n G.1 (QI b m I s∘σ,Ze d)=(1:VP)•_:=(Xu _ _).symm
      _=_:=by rw[<-Zb (C:=Q5 (A:=A) b) σ (QI b m I s∘σ),mul_smul,h]
    rw[Hk e H1,Hk a H0];congr 1
    have Hp:(I.card:ℤ)=n-d:=by
     have Hm:((Q4 A d).O 1).deg (Ze d)=d:=by simp[Q7.O,Q4]
     have Hs:((Q5 (A:=A) b).O m).deg x=-(I.card:ℤ):=(by rw[hx,Wz,YP]);simp only[Q7.hom] at H8;rw[Hm,Hs] at H8;omega
    exact Hj I Hp
  ·rw[Z4 _ H8,Z4 _ H8]
 have q:∀ I:Finset (Fin (b-1)),(I.card:ℤ)=n-d->I.card<=b-2:=fun I hI=>by
  dsimp only[d] at hI;omega
 have g:∀ I:Finset (Fin (b-1)),(I.card:ℤ)=n-d->I.card<=b-2+1:=fun I hI=>XT (q I hI);constructor
 ·intro e a Ht;apply t (b-2) q;intro I hI;have h1:=WS e I (q I hI);have h2:=WS a I (q I hI);have hEq':QO _ n ((W2 (b-2) (Z7 (A:=A) b) d).f n e).1 (QI b (b-2+1) I (g I hI),Ze d)=QO _ n ((W2 (b-2) (Z7 (A:=A) b) d).f n a).1 (QI b (b-2+1) I (g I hI),Ze d):=(by rw[Ht]);rw[h1,h2] at hEq'
  have Hd:0 < b-2+1-I.card:=by have:=q I hI;omega
  have Hn:(((b-2+1-I.card:ℕ):VP)/((b-2+1:ℕ):VP))≠0:=div_ne_zero (Nat.cast_ne_zero.2 (qG Hd)) (Nat.cast_ne_zero.2 (zp _))
  have:=VV ((((b-2+1-I.card:ℕ):VP)/((b-2+1:ℕ):VP))⁻¹•·) hEq'
  rw[Xl,Xl,qy Hn,Xu,Xu] at this;exact this
 ·intro H;let Hg:Finset (Finset (Fin (b-1))):=univ.filter fun I=>(I.card:ℤ)=n-d
  have o:∀(I:Finset (Fin (b-1))) (hI:(I.card:ℤ)=n-d),(((Q5 (A:=A) b).O (b-2)).hom ((Q4 A d).O 1)).deg
     (QI b (b-2) I (q I hI),Ze d)=n:=fun I hI=>by
   simp only[Q7.hom,YP]
   have Hm:((Q4 A d).O 1).deg (Ze d)=d:=by simp[Q7.O,Q4]
   rw[Hm];omega
  let z (I:Finset (Fin (b-1))) (hI:(I.card:ℤ)=n-d):(QA (((Q5 (A:=A) b).O (b-2)).hom ((Q4 A d).O 1)) (Qc (Q5 (A:=A) b) (b-2) (Q4 A d) 1)).obj n:=
   let pI:Zo (((Q5 (A:=A) b).O (b-2)).hom ((Q4 A d).O 1)) n:=⟨(QI b (b-2) I (q I hI),Ze d),o I hI⟩;let sc:VP:=(factorial (b-2):VP)/(factorial (b-2 - I.card):VP)
   ⟨sc•(Qc (Q5 (A:=A) b) (b-2) (Q4 A d) 1).eval n (single pI (1:A)),by
    change (Qc _ _ _ _).eval n (sc•(Qc _ _ _ _).eval n _)=_
    rw[<-algebraMap_smul A sc,Xg,<-Q0.eval_comp,Zw]⟩
  have w:∀(I J:Finset (Fin (b-1))) (hI:(I.card:ℤ)=n-d) (hJ:(J.card:ℤ)=n-d),QO (((Q5 (A:=A) b).O (b-2)).hom ((Q4 A d).O 1)) n (z I hI).1
     (QI b (b-2) J (q J hJ),Ze d) =
    if I=J then (1:A) else 0:=by
   intro I J hI hJ;dsimp only[z];rw[UY]
   change ((factorial (b-2):VP)/(factorial (b-2 - I.card):VP))•QO (((Q5 (A:=A) b).O (b-2)).hom ((Q4 A d).O 1)) n
     ((Qc (Q5 (A:=A) b) (b-2) (Q4 A d) 1).eval n (single ⟨(QI b (b-2) I (q I hI),Ze d),o I hI⟩ (1:A)))
     (QI b (b-2) J (q J hJ),Ze d)=_
   rw[Jk,UD,WT]
   have H6:(Q0.Qi (W (Q5 (A:=A) b) (b-2)) ((Q4 A d).O 1)).QK
     (single (M:=fun _=>A) (QI b (b-2) I (q I hI),Ze d) (1:A))
     (QI b (b-2) J (q J hJ),Ze d) =
     Zn (Q5 (A:=A) b) (b-2) (single (QI b (b-2) I (q I hI)) (1:A))
      (QI b (b-2) J (q J hJ)):=by
    simp only[Q0.QK,Q0.Qi,LinearMap.coe_mk,AddHom.coe_mk];let Hc:(((Q5 (A:=A) b).O (b-2)).hom ((Q4 A d).O 1)).ι:=(QI b (b-2) I (q I hI),Ze d)
    refine (VS Hc (fun c _ H9=>by rw[Xv H9,Xe])
     (fun Hl=>(Hl (VQ _)).elim)).trans ?_
    have h1:(@ite A ((Ze d:((Q4 A d).O 1).ι)=Hc.2) (Classical.propDecidable _) ((W (Q5 (A:=A) b) (b-2)).Q3 Hc.1 (QI b (b-2) J (q J hJ))) 0)*single (M:=fun _=>A) Hc (1:A) Hc=(W (Q5 (A:=A) b) (b-2)).Q3 (QI b (b-2) I (q I hI)) (QI b (b-2) J (q J hJ)):=(by rw[Xc rfl,jN,XL])
    refine h1.trans ?_
    rw[W8];simp only[W];congr 1;rw[<-q7 (Equiv.inv (VJ (Fin (b-2))))]
    refine VR rfl fun σ _=>?_
    simp only[jS]
    by_cases r:QI (B:=A) b (b-2) I (q I hI)∘↑(σ⁻¹)=QI b (b-2) J (q J hJ)
    ·have hcomp':QI (B:=A) b (b-2) J (q J hJ)∘↑σ=QI b (b-2) I (q I hI):=by
      funext k;rw[<-r];simp
     rw[Xc r,hcomp',jN,VX,XL];congr 1;have hm:=Jc (C:=Q5 (A:=A) b) σ⁻¹ σ (QI b (b-2) I (q I hI));rw[inv_mul_cancel,Wa] at hm;have Hi:QI (B:=A) b (b-2) I (q I hI)∘↑(σ.symm)=QI b (b-2) J (q J hJ):=r;rw[Hi] at hm
     have:=VV (·*V (C:=Q5 (A:=A) b) σ (QI b (b-2) I (q I hI))) hm
     rw[XR,XO,Zb,XL] at this;exact this.symm
    ·have hcomp':QI (B:=A) b (b-2) J (q J hJ)∘↑σ≠QI b (b-2) I (q I hI):=by
      intro h;apply r;funext k;rw[<-h];simp
     rw[X1 r,Xv hcomp',X8]
   rw[H6,Yy];split_ifs with hIJ
   ·subst hIJ;rw[Xl];have Hv:(factorial (b-2):VP)≠0:=Nat.cast_ne_zero.2 (qf _);have Hu:(factorial (b-2 - I.card):VP)≠0:=Nat.cast_ne_zero.2 (qf _)
    have h1:((factorial (b-2):VP)/(factorial (b-2 - I.card):VP))*((factorial (b-2 - I.card):VP)/(factorial (b-2):VP))=1:=by field_simp
    rw[h1,Xu]
   ·rw[X8]
  let H4 (I:Finset (Fin (b-1))):VP:=((b-2+1-I.card:ℕ):VP)/((b-2+1:ℕ):VP)
  have Hf:∀(I:Finset (Fin (b-1))),(I.card:ℤ)=n-d->H4 I≠0:=fun I hI=>by
   have Hd:0 < b-2+1-I.card:=by have:=q I hI;omega
   exact div_ne_zero (Nat.cast_ne_zero.2 (qG Hd)) (Nat.cast_ne_zero.2 (zp _))
  let H2 (I:Finset (Fin (b-1))) (hI:(I.card:ℤ)=n-d):A:=QO _ n H.1 (QI b (b-2+1) I (g I hI),Ze d);let H5 (I:Finset (Fin (b-1))):(QA (((Q5 (A:=A) b).O (b-2)).hom ((Q4 A d).O 1)) (Qc (Q5 (A:=A) b) (b-2) (Q4 A d) 1)).obj n:=if hI:(I.card:ℤ)=n-d then JX ((H4 I)⁻¹•H2 I hI) (z I hI) else 0;let y (I:Finset (Fin (b-1))) (hI:(I.card:ℤ)=n-d):(QA (((Q5 (A:=A) b).O (b-2+1)).hom ((Q4 A d).O 1)) (Qc (Q5 (A:=A) b) (b-2+1) (Q4 A d) 1)).obj n:=(W2 (b-2) (Z7 (A:=A) b) d).f n (z I hI);let l (I:Finset (Fin (b-1))):(QA (((Q5 (A:=A) b).O (b-2+1)).hom ((Q4 A d).O 1)) (Qc (Q5 (A:=A) b) (b-2+1) (Q4 A d) 1)).obj n:=if hI:(I.card:ℤ)=n-d then JX ((H4 I)⁻¹•H2 I hI) (y I hI) else 0;let Hh:(Zh (Q5 (A:=A) b) (b-2) (Q4 A d) 1).obj n:=∑ I∈Hg,H5 I;refine ⟨Hh,?_⟩;apply t (b-2+1) g;intro J hJ;have Ho:J∈Hg:=X3.2 ⟨VQ _,hJ⟩
  have Hq:(W2 (b-2) (Z7 (A:=A) b) d).f n Hh=∑ I∈Hg,l I:=by
   refine (XC ((W2 (b-2) (Z7 (A:=A) b) d).f n) H5 Hg).trans ?_
   refine VR rfl fun I _=>?_
   dsimp only[H5,l,y]
   by_cases hI:(I.card:ℤ)=n-d
   ·rw[X6 hI,X6 hI];exact WA _ _ _ _
   ·rw[X7 hI,X7 hI];exact VZ _
  rw[Hq]
  refine (Yt (C:=((Q5 (A:=A) b).O (b-2+1)).hom ((Q4 A d).O 1)) (p:=Qc (Q5 (A:=A) b) (b-2+1) (Q4 A d) 1) Hg l _).trans ?_
  rw[VS J]
  ·dsimp only[l];rw[X6 hJ]
   refine (JE _ _ _).trans ?_
   have h1:=WS (z J hJ) J (q J hJ);have h2:QO _ n (y J hJ).1 (QI b (b-2+1) J (g J hJ),Ze d)=H4 J•(1:A):=h1.trans (by rw[w J J hJ hJ,Xc rfl]);rw[h2];change ((H4 J)⁻¹•H2 J hJ)*(H4 J•(1:A))=H2 J hJ;rw[VX,VX,XL];have H7:algebraMap VP A (H4 J)⁻¹*algebraMap VP A (H4 J)=1:=(by rw[<-XI,qy (Hf J hJ),qE]);linear_combination H2 J hJ*H7
  ·intro I _ H9;dsimp only[l]
   by_cases hI:(I.card:ℤ)=n-d
   ·rw[X6 hI]
    refine (JE _ _ _).trans ?_
    have h1:=WS (z I hI) J (q J hJ);have h2:QO _ n (y I hI).1 (QI b (b-2+1) J (g J hJ),Ze d)=0:=h1.trans (by rw[w I J hI hJ,X1 H9,X8]);rw[h2,Xe]
   ·rw[X7 hI];exact X4 (Wl (C:=((Q5 (A:=A) b).O (b-2+1)).hom ((Q4 A d).O 1)) (p:=Qc (Q5 (A:=A) b) (b-2+1) (Q4 A d) 1) (n:=n)) _
  ·intro Hl;exact (Hl Ho).elim
lemma Kp {B:Type} [VO B][Algebra VP B][VK B]
  {a b:ℕ} (ha:1<=a) (hb:2<=b) (e:ZL a b)
  (u:Fin (b+1)->B) (hu:∃ j,IsUnit (u j))
  {n:ℤ} (hn:n < 0):
  ZP (W2 (b-2) (Kb ha u) (-(b-1:ℤ))) n:=by
 let d:ℤ:=-(b-1:ℤ);obtain ⟨e1,e0,h,z⟩:=e B u hu;let w:=Jj u e1 e0 h z;have l:=WC ha u e1 e0 h z;have o:=Ut (b-2) w.toMap (Kb ha u) (Z7 b) d l;have f:ZP (Ww (b-2+1) w.toMap (Q4 B d) 1) n:=J5 (Zz (b-2+1) w (Q4 B d) 1) n;have g:ZP (Ww (b-2) w.toMap (Q4 B d) 1) n:=J5 (Zz (b-2) w (Q4 B d) 1) n
 have q:∀(m:ℕ) (j k:ℤ) (v:(Zh (Q5 (A:=B) b) m (Q4 B d) 1).obj j),(Zh (Q5 (A:=B) b) m (Q4 B d) 1).d j k v=0:=by
  intro m j k v;apply VW;funext p;change (∑ a:Zo (((Q5 (A:=B) b).O m).hom ((Q4 B d).O 1)) j,(((Q5 (A:=B) b).O m).hom ((Q4 B d).O 1)).mat p.1 a.1*v.1 a)=0
  refine VT fun a _=>?_
  have s:∀ x y,((Q5 (A:=B) b).O m).mat x y=0:=fun x y=>by
   simp only[Q7.O];exact VT fun t _=>by split_ifs <;> simp[Q5]
  have r:∀ x y,((Q4 B d).O 1).mat x y=0:=fun x y=>by
   simp only[Q7.O];exact VT fun t _=>by split_ifs <;> simp[Q4]
  have hm:(((Q5 (A:=B) b).O m).hom ((Q4 B d).O 1)).mat p.1 a.1=0:=(by simp only[Q7.hom,s,r];split_ifs <;> simp);rw[hm,X2]
 have c:ZP (W2 (b-2) (Z7 (A:=B) b) d) n:=WO _ n (q (b-2)) (q (b-2+1)) (YA hb hn);have hL:ZP ((Ww (b-2+1) w.toMap (Q4 B d) 1).comp (W2 (b-2) (Z7 (A:=B) b) d)) n:=KB f c;rw[o] at hL;exact KN hL g
lemma JH {a b:ℕ} (hb:2<=b) (u:Fin (b+1)->A) {n:ℤ} (hn:0<=n) (v:(Zh (Qd a u) (b-2) (Q4 A (-(b-1:ℤ))) 1).obj n):v=0:=by
 apply VW;funext ⟨⟨x,y⟩,hdeg⟩;exfalso;simp only[Q7.hom] at hdeg;have q:((Q4 A (-(b-1:ℤ))).O 1).deg y=-(b-1:ℤ):=(by simp[Q7.O,Q4])
 have z:-((b-2:ℕ):ℤ)<=((Qd a u).O (b-2)).deg x:=by
  have h1:∀ k:Fin (b-2),(-1:ℤ)<=(Qd a u).deg (x k):=fun k=>by
   cases x k <;> simp[Qd]
  have h2:=qx (s:=univ) (fun k _=>h1 k)
  simpa [Q7.O] using h2
 rw[q] at hdeg;omega
end DualContractionAndArrow5
end
end M43
end
section
namespace M4d
open MvPolynomial M1 M3 M4a M4c M42 M43
section
open scoped Classical
section PolyDivision
def Qe (b:ℕ):Fin (b+1)->Qu b:=fun j=>MvPolynomial.X j
lemma Ud (a b:ℕ):Qo a (Qe b) ⟨0,zi _⟩=(MvPolynomial.X (0:Fin (b+1)):Qu b)^a:=by simp only[Qo];rw[zb,Polynomial.eval_pow,<-zb,U2];simp[Qe]
lemma Ul {R:Type*} [VO R] (P Q:VN R) {m n:ℕ} (hm:P.natDegree<=m) (hn:Q.natDegree<=n):(P*Q).coeff (m+n)=P.coeff m*Q.coeff n:=by
 rw[zQ,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>P.coeff i*Q.coeff j)];rw[VS m]
 ·simp
 ·intro i hi z;rw[Finset.mem_range] at hi
  by_cases w:i < m
  ·rw[j6 (by omega:Q.natDegree < m+n-i),Xe]
  ·rw[j6 (by omega:P.natDegree < i),X2]
 ·intro q;exact (q (Finset.mem_range.2 (by omega))).elim
lemma Um (a b:ℕ):Qo a (Qe b) ⟨a*b,qO _⟩=(MvPolynomial.X (last b):Qu b)^a:=by
 simp only[Qo]
 induction a with
 | zero=>simp
 | succ k ih=>
  rw[Nat.succ_mul,jz,Ul _ _ (zg zy (zW k (WL (Qe b)))) (WL (Qe b)),ih,U2];simp[Qe,last];rw[jz]
lemma YV (a b:ℕ) (m:Fin (a*b+b-1)) (k:Fin (a*b+1)):Qy b (Qw a (Qe b) m k)=(2:VP)•Qw a (Qe b) m k:=by
 simp only[Qw,Qe];split_ifs with h
 ·rw[Xg,Uk,<-smul_eq_C_mul,smul_comm]
 ·rw[VZ,X8]
lemma JQ (a b:ℕ) (k:Fin (a*b+1)):Qy b (Qo a (Qe b) k)=(2:VP)^a•Qo a (Qe b) k:=by
 have q:∀ n:ℕ,Qy b (((QY (Qe b))^n).coeff k.val)=(2:VP)^n•((QY (Qe b))^n).coeff k.val:=by
  intro n
  have z:Polynomial.map (Qy b:Qu b→+*Qu b) ((QY (Qe b))^n)=Polynomial.C (C ((2:VP)^n))*(QY (Qe b))^n:=by
   rw[qU]
   have hg:Polynomial.map (Qy b:Qu b→+*Qu b) (QY (Qe b))=Polynomial.C (C (2:VP))*QY (Qe b):=by
    simp only[QY,z8,z9,zn,qU,zm,Xd]
    refine VR rfl fun j _=>?_
    change Polynomial.C (Qy b (X j))*Polynomial.X^j.val=_;rw[Uk,Polynomial.C_mul,XO];rfl
   rw[hg,qD,<-Polynomial.C_pow,<-zw]
  have hc:=VV (fun P:VN (Qu b)=>P.coeff k.val) z;rw[jX,qX,<-smul_eq_C_mul] at hc;exact hc
 exact q a
end PolyDivision
section MinorsAndVEta
variable {A:Type*} [VO A][Algebra VP A]
lemma Uh {a b:ℕ} (hb:2<=b) {S:Finset (Fin (a*b+b-1))} (hS:S.card=b-1):Sᶜ.card=a*b:=by have h:=jf S;simp only[Xn] at h;omega
def Vi {a b:ℕ} (hb:2<=b) (u:Fin (b+1)->A) (S:Finset (Fin (a*b+b-1))) (hS:S.card=b-1) (k:Fin (a*b+1)):Matrix (Fin (a*b)) (Fin (a*b)) A:=fun i j=>Qw a u (Sᶜ.orderEmbOfFin (Uh hb hS) i) (k.succAbove j)
def KX {a b:ℕ} (hb:2<=b) (u:Fin (b+1)->A) (S:Finset (Fin (a*b+b-1))) (hS:S.card=b-1) (k:Fin (a*b+1)):A:=(Vi hb u S hS k).det
structure ZK (a b:ℕ) (hb:2<=b) where
 v:{S:Finset (Fin (a*b+b-1)) // S.card=b-1}->Qu b
 hom:∀ S,(v S).IsHomogeneous ((b-1)*a)
 cramer:∀ S (k:Fin (a*b+1)),
  Qo a (Qe b) k*v S=(-1:Qu b)^k.val*KX hb (Qe b) S.1 S.2 k
 unit:∀ {B:Type} [VO B][Algebra VP B] (φ:Qu b→ₐ[VP] B)
  (e1:((Fin (b-1)->B)×(Fin (a*b)->B))≃ₗ[B] (Fin (a*b+b-1)->B))
  (e0:((Fin (a*b)->B)×B)≃ₗ[B] (Fin (a*b+1)->B)),
  (∀ x y,YB a (fun j=>φ (Qe b j)) (e1 (x,y))=e0 (y,0)) →
  (∀ y z,Wy a (fun j=>φ (Qe b j)) (e0 (y,z))=z) →
  IsUnit (∑ S:{S:Finset (Fin (a*b+b-1)) // S.card=b-1},
   (-1:B)^(∑ i∈S.1,i.val) *
    (Matrix.of fun i j:Fin (b-1)=>
     (e1.symm (single (M:=fun _=>B) (S.1.orderEmbOfFin S.2 i) 1)).1 j).det *
    φ (v S))
end MinorsAndVEta
section GlobalCocycle
def Y3 {N:ℕ} (S:Finset (Fin N)):VP:=(-1:VP)^(∑ j∈S,j.val)
lemma UW {N:ℕ} {T:Finset (Fin N)} {m:Fin N} (hm:m∉T):Y3 (insert m T)=(-1:VP)^m.val*Y3 T:=by simp only[Y3,Finset.sum_insert hm,qS]
lemma QF {r N:ℕ} {m:Fin r->Fin N} (hm:Injective m):(univ.image m).card=r:=by rw[Finset.card_image_of_injective _ hm,XP,Xn]
def Jb {r N:ℕ} (m:Fin r->Fin N) (hm:Injective m):VJ (Fin r):=
 let S:=univ.image m;let hS:S.card=r:=QF hm;let q:Fin r ≃o S:=S.orderIsoOfFin hS;let f:Fin r->Fin r:=fun t=>q.symm ⟨m t,jn m (VQ t)⟩
 ofBijective f (Finite.injective_iff_bijective.1 fun w z h=>by
  have h1:=q.symm.injective h
  exact hm (VV Subtype.val h1))
lemma Ji {r N:ℕ} (m:Fin r->Fin N) (hm:Injective m):(univ.image m).orderEmbOfFin (QF hm)∘Jb m hm=m:=by funext t;simp only[Function.comp_apply,Jb,jo];exact VV Subtype.val (((univ.image m).orderIsoOfFin (QF hm)).apply_symm_apply _)
lemma U8 {r N:ℕ} (m:Fin r->Fin N) (hm:Injective m) (q:VJ (Fin r)):Jb (m∘q) (hm.comp q.injective)=Jb m hm*q:=by
 have w:univ.image (m∘q)=univ.image m:=(by ext x;simp only[qA,VQ,true_and,Function.comp_apply];exact ⟨fun ⟨t,ht⟩=>⟨q t,ht⟩,fun ⟨t,ht⟩=>⟨q.symm t,by simpa using ht⟩⟩);have h1:=Ji (m∘q) (hm.comp q.injective);have h2:=Ji m hm;ext t
 have j:(univ.image m).orderEmbOfFin (QF hm) (Jb (m∘q) (hm.comp q.injective) t)=(univ.image m).orderEmbOfFin (QF hm) ((Jb m hm*q) t):=by
  have hL:(univ.image (m∘q)).orderEmbOfFin (QF (hm.comp q.injective)) (Jb (m∘q) (hm.comp q.injective) t)=m (q t):=X4 h1 t;have hR:(univ.image m).orderEmbOfFin (QF hm) (Jb m hm (q t))=m (q t):=X4 h2 (q t);have z:∀ x,(univ.image (m∘q)).orderEmbOfFin (QF (hm.comp q.injective)) x=(univ.image m).orderEmbOfFin (QF hm) x:=(by intro x;generalize_proofs hp1 hp2;revert hp1 hp2;rw[w];intro _ _;rfl);rw[<-z,hL,<-hR];rfl
 exact VV Fin.val (((univ.image m).orderEmbOfFin (QF hm)).injective j)
lemma J3 {A:Type} [VO A][Algebra VP A]
  {C:Q7 A} {r:ℕ} (v:VJ (Fin r)) (x:Fin r->C.ι)
  (z:∀ t:Fin r,C.deg (x t)=-1):
  V (C:=C) v x=((Equiv.Perm.sign v:ℤ):VP):=by
 have q:∀(c:VJ (Fin r)) (y:Fin r->C.ι),(∀ t,C.deg (y t)=-1)->V (C:=C) c y=V (C:=C) c x:=by
  intro c y hy;simp only[V]
  exact Xj rfl fun p _=>by simp[z,hy]
 let f:VJ (Fin r) →* VP:=
  {toFun:=fun c=>V (C:=C) c x
   map_one':=Wa (C:=C) x
   map_mul':=fun j w=>by
    rw[Jc (C:=C) j w x,q j (x∘↑(w.symm)) (fun t=>z _)] }
 change f v=((Equiv.Perm.sign v:ℤ):VP)
 induction v using Equiv.Perm.swap_induction_on with
 | one=>
  simp only[qE,Units.val_one,Int.cast_one]
 | swap_mul v a b hab ih=>
  rw[XI,XI,Equiv.Perm.sign_swap hab,Units.val_mul,Int.cast_mul,ih];congr 1;simp only[Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one];change V (C:=C) (Equiv.swap a b) x=(-1:VP);have d:V (C:=C) (Equiv.swap a b) (fun _=>x a)=-1:=Wq (fun _=>x a) hab rfl (z a);rw[<-q (Equiv.swap a b) (fun _=>x a) (fun _=>z a),d]
def QH {a b:ℕ} (ha:1<=a) (hb:2<=b) (vd:ZK a b hb) (y:Fin (b-1)->(Qf (A:=Qu b) ha (Qe b)).ι):Qu b:=if h:∃ m:Fin (b-1)->Fin (a*b+b-1),Injective m/\∀ t,y t=Sum.inl (Sum.inl (m t)) then
  let m:=Classical.choose h;let hm:=(XU h).1
  (((Equiv.Perm.sign (Jb m hm):ℤ):VP)*Y3 (univ.image m))•vd.v ⟨univ.image m,QF hm⟩
 else 0
lemma Ws {a b:ℕ} (ha:1<=a) (hb:2<=b) (vd:ZK a b hb) (m:Fin (b-1)->Fin (a*b+b-1)) (hm:Injective m):QH ha hb vd (fun t=>Sum.inl (Sum.inl (m t)))=(((Equiv.Perm.sign (Jb m hm):ℤ):VP)*Y3 (univ.image m))•vd.v ⟨univ.image m,QF hm⟩:=by
 let y:Fin (b-1)->(Qf (A:=Qu b) ha (Qe b)).ι:=fun t=>Sum.inl (Sum.inl (m t));have c:∃ m':Fin (b-1)->Fin (a*b+b-1),Injective m'/\∀ t,y t=Sum.inl (Sum.inl (m' t)):=⟨m,hm,fun _=>rfl⟩;change QH ha hb vd y=_;rw[QH,X6 c]
 have d:Classical.choose c=m:=by
  funext t
  have:=(XU c).2 t
  exact (qe (qe this)).symm
 have e:∀(q z:Fin (b-1)->Fin (a*b+b-1)) (j:Injective q) (w:Injective z),q=z->(((Equiv.Perm.sign (Jb q j):ℤ):VP)*Y3 (univ.image q))•vd.v ⟨univ.image q,QF j⟩=(((Equiv.Perm.sign (Jb z w):ℤ):VP)*Y3 (univ.image z))•vd.v ⟨univ.image z,QF w⟩:=(by rintro q _ j w rfl;rfl);exact e _ _ _ _ d
lemma QS {a b:ℕ} (ha:1<=a) (hb:2<=b) (vd:ZK a b hb) (y:Fin (b-1)->(Qf (A:=Qu b) ha (Qe b)).ι)
  (q:¬∃ m:Fin (b-1)->Fin (a*b+b-1),Injective m/\∀ t,y t=Sum.inl (Sum.inl (m t))):
  QH ha hb vd y=0:=X7 q
lemma YG {a b:ℕ} (ha:1<=a) (hb:2<=b) (vd:ZK a b hb) (y:Fin (b-1)->(Qf (A:=Qu b) ha (Qe b)).ι) (q:VJ (Fin (b-1))):QH ha hb vd (y∘q)=((Equiv.Perm.sign q:ℤ):VP)•QH ha hb vd y:=by
 by_cases h:∃ m:Fin (b-1)->Fin (a*b+b-1),Injective m/\∀ t,y t=Sum.inl (Sum.inl (m t))
 ·obtain ⟨m,hm,w⟩:=h;have hy:y=fun t=>Sum.inl (Sum.inl (m t)):=funext w
  have j:y∘q=fun t=>Sum.inl (Sum.inl ((m∘q) t)):=by rw[hy];rfl
  rw[j,hy,Ws ha hb vd m hm,Ws ha hb vd (m∘q) (hm.comp q.injective)];rw[U8 m hm q,XI,Units.val_mul,Int.cast_mul];have c:univ.image (m∘q)=univ.image m:=(by ext x;simp only[qA,VQ,true_and,Function.comp_apply];exact ⟨fun ⟨t,ht⟩=>⟨q t,ht⟩,fun ⟨t,ht⟩=>⟨q.symm t,by simpa using ht⟩⟩);have z:vd.v ⟨univ.image (m∘q),QF (hm.comp q.injective)⟩=vd.v ⟨univ.image m,QF hm⟩:=VV vd.v (VW c);rw[z,c,Xl];congr 1;ring
 ·have d:¬∃ m:Fin (b-1)->Fin (a*b+b-1),Injective m/\∀ t,(y∘q) t=Sum.inl (Sum.inl (m t)):=by
   rintro ⟨m,hm,w⟩;apply h;exact ⟨m∘q.symm,hm.comp q.symm.injective,fun t=>by simpa using w (q.symm t)⟩
  rw[QS ha hb vd _ h,QS ha hb vd _ d,X8]
lemma Uj {a b:ℕ} (ha:1<=a) (hb:2<=b) (vd:ZK a b hb) (y:Fin (b-1)->(Qf (A:=Qu b) ha (Qe b)).ι):Qy b (QH ha hb vd y)=(2:VP)^((b-1)*a)•QH ha hb vd y:=by
 by_cases h:∃ m:Fin (b-1)->Fin (a*b+b-1),Injective m/\∀ t,y t=Sum.inl (Sum.inl (m t))
 ·obtain ⟨m,hm,q⟩:=h;have hy:y=fun t=>Sum.inl (Sum.inl (m t)):=funext q;rw[hy,Ws ha hb vd m hm,Xg,(YY b ((b-1)*a) _).1 (vd.hom _),smul_comm]
 ·rw[QS ha hb vd _ h,VZ,X8]
lemma YR {N r:ℕ} (hr:1<=r) (T:Finset (Fin N)) (hT:T.card=r-1) (m:Fin N) (hm:m∉T):let f:Fin r->Fin N:=fun t=>if ht:t.val=0 then m else T.orderEmbOfFin hT ⟨t.val-1,by have:=t.isLt;omega⟩
  ∀(hf:Injective f),((Equiv.Perm.sign (Jb f hf):ℤ):VP)=(-1:VP)^(T.filter (· < m)).card:=by
 intro f hf;let S:=univ.image f
 have H4:S=insert m T:=by
  ext x;simp only[S,qA,VQ,true_and,XN];constructor
  ·rintro ⟨t,rfl⟩
   by_cases ht:t.val=0
   ·left;simp[f,X6 ht]
   ·right;simp only[f,X7 ht];exact Xi T hT _
  ·rintro (rfl|hx)
   ·exact ⟨⟨0,by omega⟩,by simp[f]⟩
   ·have c:x∈Set.range (T.orderEmbOfFin hT):=by rw[q3];exact hx
    obtain ⟨k,rfl⟩:=c;refine ⟨⟨k.val+1,by have:=k.isLt;omega⟩,?_⟩;simp[f]
 let l:ℕ:=(T.filter (· < m)).card
 have n:l < r:=by
  have:l<=T.card:=Finset.card_le_card (Finset.filter_subset _ _)
  omega
 let d:=Jb f hf;have j:∀ t:Fin r,S.orderEmbOfFin (QF hf) (d t)=f t:=fun t=>X4 (Ji f hf) t;have s:=J3 (C:=Q4 VP (-1)) d (fun _=>()) (fun _=>rfl);rw[<-s];simp only[V];let z:Finset (Fin r×Fin r):=(Z9 r).filter fun p=>d p.2 < d p.1
 have e:(∏ p∈Z9 r,if d p.2 < d p.1 then Q8 ((Q4 VP (-1)).deg ()*(Q4 VP (-1)).deg ()) else 1)=∏ _p∈z,(-1:VP):=by
  rw[<-qW]
  exact Xj rfl fun p _=>by simp[Q4,Q8]
 rw[e,w9];congr 1
 have q:∀ a b:Fin r,d b < d a<->f b < f a:=fun a b=>by
  rw[<-j a,<-j b];exact (S.orderEmbOfFin (QF hf)).lt_iff_lt.symm
 have w:∀ a b:Fin r,0 < a.val->a < b->f a < f b:=fun a b ha o=>by
  have g:b.val≠0:=by omega
  have h:a.val≠0:=by omega
  simp only[f,X7 h,X7 g];exact (T.orderEmbOfFin hT).strictMono (by exact Fin.mk_lt_mk.2 (by omega))
 apply Finset.card_bij (fun p _=>f p.2)
 ·intro p hp;simp only[z,Z9,X3] at hp;rcases hp with ⟨⟨_,o⟩,hinv⟩;rw[q] at hinv
  have h:p.1.val=0:=by
   by_contra hne
   exact not_lt_of_gt (w p.1 p.2 (qV hne) o) hinv
  have g:p.2.val≠0:=by omega
  have u:f p.1=m:=by simp[f,X6 h]
  rw[u] at hinv;refine X3.2 ⟨?_,hinv⟩;simp only[f,X7 g];exact Xi T hT _
 ·intro p₁ y p₂ v H0;simp only[z,Z9,X3] at y v
  have H2:p₁.1.val=0:=by
   by_contra hne
   exact not_lt_of_gt (w p₁.1 p₁.2 (qV hne) y.1.2) ((q _ _).1 y.2)
  have H1:p₂.1.val=0:=by
   by_contra hne
   exact not_lt_of_gt (w p₂.1 p₂.2 (qV hne) v.1.2) ((q _ _).1 v.2)
  exact Xr (XS (H2.trans H1.symm)) (hf H0)
 ·intro x hx;rw[X3] at hx
  have c:x∈Set.range (T.orderEmbOfFin hT):=by rw[q3];exact hx.1
  obtain ⟨k,rfl⟩:=c;let p:Fin r×Fin r:=(⟨0,by omega⟩,⟨k.val+1,by have:=k.isLt;omega⟩);refine ⟨p,?_,by simp[p,f]⟩;simp only[z,Z9,X3];refine ⟨⟨Finset.mem_product.2 ⟨VQ _,VQ _⟩,by simp[p,zB]⟩,(q _ _).2 ?_⟩
  simpa [p,f] using hx.2
lemma Kz {a b:ℕ} (ha:1<=a) (hb:2<=b) (vd:ZK a b hb):((Qf (A:=Qu b) ha (Qe b)).O (b-1)).Yz (QH ha hb vd)=0:=by
 let C:=Qf (A:=Qu b) ha (Qe b);let r:=b-1
 have hr:1<=r:=by omega
 have Hz:Zn C r (QH ha hb vd)=QH ha hb vd:=by
  apply Wt;intro σ;funext y;rw[Jv,YG ha hb vd y σ]
  by_cases h:∃ m:Fin r->Fin (a*b+b-1),Injective m/\∀ t,y t=Sum.inl (Sum.inl (m t))
  ·obtain ⟨m,hm,x8⟩:=h
   have x0:∀ t:Fin r,C.deg ((y∘σ) t)=-1:=fun t=>by
    rw[Function.comp_apply,x8 (σ t)];rfl
   rw[J3 σ (y∘σ) x0,Xl];have Ho:((Equiv.Perm.sign σ:ℤ):VP)*((Equiv.Perm.sign σ:ℤ):VP)=1:=(by rcases zX (Equiv.Perm.sign σ) with h1|h1 <;> simp[h1]);rw[Ho,Xu]
  ·rw[QS ha hb vd y h,X8,X8]
 have He:∀ σ:VJ (Fin r),QU (C:=C) σ ((C.O r).Yz (QH ha hb vd))=(C.O r).Yz (QH ha hb vd):=(by intro σ;rw[<-Hz,<-YW];exact JC C r σ _);funext z
 have h6:∀(k:Fin (a*b+1)) (T:Finset (Fin (a*b+b-1))) (hT:T.card=r-1),(C.O r).Yz (QH ha hb vd) (fun t:Fin r=>if ht:t.val=0 then Sum.inl (Sum.inr k) else Sum.inl (Sum.inl (T.orderEmbOfFin hT ⟨t.val-1,by have:=t.isLt;omega⟩)))=0:=by
  intro k T hT
  let z0:Fin r->C.ι:=fun t=>if ht:t.val=0 then Sum.inl (Sum.inr k)
   else Sum.inl (Sum.inl (T.orderEmbOfFin hT ⟨t.val-1,by have:=t.isLt;omega⟩))
  have s:z0 ⟨0,by omega⟩=Sum.inl (Sum.inr k):=X6 rfl
  have H2:∀(t:Fin r) (ht:t.val≠0),z0 t=Sum.inl (Sum.inl (T.orderEmbOfFin hT ⟨t.val-1,by have:=t.isLt;omega⟩)):=
   fun t ht=>X7 ht
  have w:Tᶜ.card=a*b+1:=(by have h:=jf T;simp only[Xn] at h;omega);let n (m:Fin (a*b+b-1)):Fin r->Fin (a*b+b-1):=fun t=>if ht:t.val=0 then m else T.orderEmbOfFin hT ⟨t.val-1,by have:=t.isLt;omega⟩;let l (m:Fin (a*b+b-1)):Fin r->C.ι:=fun t=>Sum.inl (Sum.inl (n m t))
  have H8:∀ m∈Tᶜ,Injective (n m):=by
   intro m hm y4 y3 o;have e:m∉T:=Finset.mem_compl.1 hm;dsimp only[n] at o;split_ifs at o with h1 h2 h2
   ·exact XS (h1.trans h2.symm)
   ·exact (e (o ▸ Xi T hT _)).elim
   ·exact (e (o.symm ▸ Xi T hT _)).elim
   ·have:=VV Fin.val ((T.orderEmbOfFin hT).injective o);dsimp at this
    exact XS (by omega)
  have Hn:(C.O r).Yz (QH ha hb vd) z0=Y3 T•∑ i:Fin (a*b+1),
     let m:=Tᶜ.orderEmbOfFin w i;let S:=insert m T;have hS:S.card=r:=(by rw[Xp (Finset.mem_compl.1 (Xi Tᶜ w i)),hT];omega)
     ((-1:VP)^i.val)•(Qw a (Qe b) m k*vd.v ⟨S,hS⟩):=by
   simp only[Q7.Yz,LinearMap.coe_mk,AddHom.coe_mk]
   have Hm:∀ y:Fin r->C.ι,(C.O r).mat z0 y*QH ha hb vd y=if ∃ m∈Tᶜ,y=l m then (C.O r).mat z0 y*QH ha hb vd y else 0:=by
    intro y;split_ifs with hex
    ·rfl
    ·by_cases hv:∃ f:Fin r->Fin (a*b+b-1),Injective f/\∀ t,y t=Sum.inl (Sum.inl (f t))
     ·obtain ⟨f,hf,Hc⟩:=hv
      have Hb:(C.O r).mat z0 y=0:=by
       simp only[Q7.O]
       refine VT fun p _=>?_
       split_ifs with hagree
       ·by_cases h4:p.val=0
        ·exfalso;apply hex
         have e:f p∉T:=by
          intro g
          have h3:f p∈Set.range (T.orderEmbOfFin hT):=by rw[q3];exact g
          obtain ⟨j,hj⟩:=h3;let t:Fin r:=⟨j.val+1,by have:=j.isLt;omega⟩
          have Hf:t≠p:=by intro h;have:=VV Fin.val h;dsimp[t] at this;omega
          have H4:=hagree t Hf;have hP:z0 t=Sum.inl (Sum.inl (T.orderEmbOfFin hT j)):=(by rw[H2 t (by dsimp[t];omega)];congr 2);rw[hP,Hc t] at H4;have x9:f t=f p:=(qe (qe H4)).symm.trans hj;exact Hf (hf x9)
         refine ⟨f p,Finset.mem_compl.2 e,?_⟩;funext t;rw[Hc t]
         by_cases Hy:t.val=0
         ·have Hf:t=p:=XS (Hy.trans h4.symm);rw[Hf];simp[l,n,X6 h4];rfl
         ·have Hf:t≠p:=fun h=>Hy (by rw[h];exact h4);have H4:=hagree t Hf;rw[Hc t,H2 t Hy] at H4;simp[l,n,X7 Hy,qe (qe H4)];rfl
        ·
         have hN:(⟨0,by omega⟩:Fin r)≠p:=fun h=>h4 (VV Fin.val h).symm;have H4:=hagree ⟨0,by omega⟩ hN;rw[Hc _,s] at H4;exact (Sum.inl_ne_inr (qe H4).symm).elim
       ·rfl
      rw[Hb,X2]
     ·rw[QS ha hb vd y hv,Xe]
   refine (VR rfl fun y _=>Hm y).trans ?_
   have Hj:Injective (fun i:Fin (a*b+1)=>l (Tᶜ.orderEmbOfFin w i)):=(by intro y6 y5 h;have h0:=X4 h ⟨0,by omega⟩;simp only[l,n] at h0;exact (Tᶜ.orderEmbOfFin w).injective (qe (qe h0)));let x2:Fin (a*b+1) ↪ (Fin r->C.ι):=⟨_,Hj⟩
   have Hi:univ.filter (fun y:Fin r->C.ι=>∃ m∈Tᶜ,y=l m)=univ.map x2:=by
    ext y;simp only[X3,VQ,true_and,qo,x2,zA];constructor
    ·rintro ⟨m,hm,rfl⟩
     have g:m∈Set.range (Tᶜ.orderEmbOfFin w):=by rw[q3];exact hm
     obtain ⟨i,rfl⟩:=g;exact ⟨i,rfl⟩
    ·rintro ⟨i,rfl⟩;exact ⟨_,Xi Tᶜ w i,rfl⟩
   change (∑ y:Fin r->C.ι,if ∃ m∈Tᶜ,y=l m then (C.O r).mat z0 y*QH ha hb vd y else 0)=_;rw[<-jt,Hi,jW,Xa]
   refine VR rfl fun i _=>?_
   let m:=Tᶜ.orderEmbOfFin w i;have H7:m∈Tᶜ:=Xi Tᶜ w i;have e:m∉T:=Finset.mem_compl.1 H7
   have Hh:(C.O r).mat z0 (l m)=Qw a (Qe b) m k:=by
    simp only[Q7.O];rw[VS (⟨0,by omega⟩:Fin r)]
    ·have H4:∀ q:Fin r,q≠⟨0,by omega⟩->z0 q=l m q:=fun q hq=>by
      have hR:q.val≠0:=fun h=>hq (XS h);rw[H2 q hR];simp only[l,n,X7 hR];rfl
     have hI:univ.filter (fun q:Fin r=>q < ⟨0,by omega⟩)=∅:=(by ext q;simp[zB]);rw[Xc H4,hI,Finset.sum_empty,Wo,Xu];rw[s];simp[l,n,C,Qf]
    ·intro p _ H6;have hN:(⟨0,by omega⟩:Fin r)≠p:=H6.symm
     have hU:¬∀ q:Fin r,q≠p->z0 q=l m q:=fun h=>by
      have h0:=h ⟨0,by omega⟩ hN;rw[s] at h0
      have x3:l m ⟨0,by omega⟩=Sum.inl (Sum.inl m):=by simp[l,n];rfl
      rw[x3] at h0;exact Sum.inl_ne_inr (qe h0).symm
     rw[X1 hU]
    ·intro x7;exact (x7 (VQ _)).elim
   have Hw:QH ha hb vd (l m)=(Y3 T*(-1:VP)^i.val)•vd.v ⟨insert m T,by rw[Xp e,hT];omega⟩:=by
    rw[show l m=fun t=>Sum.inl (Sum.inl (n m t)) from rfl,Ws ha hb vd (n m) (H8 m H7)]
    have hX:univ.image (n m)=insert m T:=by
     ext x;simp only[qA,VQ,true_and,XN];constructor
     ·rintro ⟨t,rfl⟩
      by_cases ht:t.val=0
      ·left;simp[n,X6 ht]
      ·right;simp only[n,X7 ht];exact Xi T hT _
     ·rintro (rfl|hx)
      ·exact ⟨⟨0,by omega⟩,by simp[n]⟩
      ·have g:x∈Set.range (T.orderEmbOfFin hT):=by rw[q3];exact hx
       obtain ⟨j,rfl⟩:=g;exact ⟨⟨j.val+1,by have:=j.isLt;omega⟩,by simp[n]⟩
    have Hp:=YR hr T hT m e (H8 m H7)
    have Hg:(T.filter (· < m)).card+i.val=m.val:=by
     have Hu:(Tᶜ.filter (· < m)).card=i.val:=by
      have y0:Tᶜ.filter (· < m)=(univ.filter (fun j:Fin (a*b+1)=>j < i)).map (Tᶜ.orderEmbOfFin w).toEmbedding:=by
       ext x;simp only[X3,qo,VQ,true_and,RelEmbedding.coe_toEmbedding];constructor
       ·rintro ⟨hxTc,hxm⟩
        have g:x∈Set.range (Tᶜ.orderEmbOfFin w):=by rw[q3];exact hxTc
        obtain ⟨j,rfl⟩:=g;exact ⟨j,(Tᶜ.orderEmbOfFin w).lt_iff_lt.1 hxm,rfl⟩
       ·rintro ⟨j,hji,rfl⟩;exact ⟨Xi Tᶜ w j,(Tᶜ.orderEmbOfFin w).strictMono hji⟩
      rw[y0,qZ]
      have hG:(univ.filter (fun j:Fin (a*b+1)=>j < i)).card=i.val:=by
       have Ht:univ.filter (fun j:Fin (a*b+1)=>j < i)=univ.map ⟨fun k:Fin i.val=>⟨k.val,lt_trans k.isLt i.isLt⟩,
          by intro u v h;exact XS (by have:=VV Fin.val h;exact this)⟩:=by
        ext j;simp only[X3,VQ,true_and,qo,zB];exact ⟨fun hj=>⟨⟨j.val,hj⟩,rfl⟩,fun ⟨k,hk⟩=>hk ▸ k.isLt⟩
       rw[Ht,qZ,XP,Xn]
      exact hG
     have hJ:Disjoint (T.filter (· < m)) (Tᶜ.filter (· < m)):=z3.2 fun x x5 x4=>(Finset.mem_compl.1 (X3.1 x4).1) (X3.1 x5).1
     have Hx:T.filter (· < m) ∪ Tᶜ.filter (· < m)=univ.filter (· < m):=by
      ext x;simp only[qq,X3,Finset.mem_compl,VQ,true_and]
      tauto
     have Hr:(univ.filter (· < m)).card=m.val:=by
      have Ht:univ.filter (· < m)=univ.map ⟨fun k:Fin m.val=>⟨k.val,lt_trans k.isLt m.isLt⟩,
         by intro u v h;exact XS (by have:=VV Fin.val h;exact this)⟩:=by
       ext j;simp only[X3,VQ,true_and,qo,zB];exact ⟨fun hj=>⟨⟨j.val,hj⟩,rfl⟩,fun ⟨k,hk⟩=>hk ▸ k.isLt⟩
      rw[Ht,qZ,XP,Xn]
     have x1:=jE hJ;rw[Hx,Hr,Hu] at x1;exact x1.symm
    have hC:vd.v ⟨univ.image (n m),QF (H8 m H7)⟩=vd.v ⟨insert m T,by rw[Xp e,hT];omega⟩:=VV vd.v (VW hX);rw[hC,Hp,hX,UW e];congr 1;rw[<-Hg,qS]
    have Ho:(-1:VP)^(T.filter (· < m)).card*(-1:VP)^(T.filter (· < m)).card=1:=(by rw[<-qD];norm_num)
    linear_combination (Y3 T*(-1:VP)^i.val)*Ho
   change (C.O r).mat z0 (l m)*QH ha hb vd (l m)=_;rw[Hh,Hw,qw,Xl]
  have Hs:∀(d:Fin (a*b+1)),d≠k->Qo a (Qe b) d≠0->(C.O r).Yz (QH ha hb vd) z0=0:=by
   intro d H6 h5;apply mul_left_cancel₀ h5;rw[Xe,Hn,qw,Xd]
   have hD:∀ i:Fin (a*b+1),Qo a (Qe b) d*(((-1:VP)^i.val)•(Qw a (Qe b) (Tᶜ.orderEmbOfFin w i) k*vd.v ⟨insert (Tᶜ.orderEmbOfFin w i) T,by rw[Xp (Finset.mem_compl.1 (Xi Tᶜ w i)),hT];omega⟩))=(-1:Qu b)^d.val*((-1:Qu b)^i.val*Qw a (Qe b) (Tᶜ.orderEmbOfFin w i) k*KX hb (Qe b) (insert (Tᶜ.orderEmbOfFin w i) T) (by rw[Xp (Finset.mem_compl.1 (Xi Tᶜ w i)),hT];omega) d):=by
    intro i;let S:=insert (Tᶜ.orderEmbOfFin w i) T;have hS:S.card=r:=(by rw[Xp (Finset.mem_compl.1 (Xi Tᶜ w i)),hT];omega);rw[qw,VX,zw,qT,qE];have x6:=vd.cramer ⟨S,hS⟩ d;change (-1:Qu b)^i.val*(Qo a (Qe b) d*(Qw a (Qe b) (Tᶜ.orderEmbOfFin w i) k*vd.v ⟨S,hS⟩))=(-1:Qu b)^d.val*((-1:Qu b)^i.val*Qw a (Qe b) (Tᶜ.orderEmbOfFin w i) k*KX hb (Qe b) S hS d)
    calc (-1:Qu b)^i.val*(Qo a (Qe b) d *
          (Qw a (Qe b) (Tᶜ.orderEmbOfFin w i) k*vd.v ⟨S,hS⟩))
        = (-1:Qu b)^i.val*Qw a (Qe b) (Tᶜ.orderEmbOfFin w i) k *
          (Qo a (Qe b) d*vd.v ⟨S,hS⟩):=by ring
      _=(-1:Qu b)^i.val*Qw a (Qe b) (Tᶜ.orderEmbOfFin w i) k *
          ((-1:Qu b)^d.val*KX hb (Qe b) S hS d):=by rw[x6]
      _=_:=by ring
   simp_rw[hD,<-Xd]
   let Q:Matrix (Fin (a*b+1)) (Fin (a*b+1)) (Qu b):=fun i c=>Fin.cases (Qw a (Qe b) (Tᶜ.orderEmbOfFin w i) k)
     (fun j=>Qw a (Qe b) (Tᶜ.orderEmbOfFin w i) (d.succAbove j)) c
   have h8:∀ i:Fin (a*b+1),Q.submatrix i.succAbove Fin.succ=Vi hb (Qe b) (insert (Tᶜ.orderEmbOfFin w i) T) (by rw[Xp (Finset.mem_compl.1 (Xi Tᶜ w i)),hT];omega) d:=by
    intro i;apply Matrix.ext;intro u j;change Qw a (Qe b) ((Tᶜ.orderEmbOfFin w) (i.succAbove u)) (d.succAbove j)=Qw a (Qe b) (((insert (Tᶜ.orderEmbOfFin w i) T)ᶜ.orderEmbOfFin _) u) (d.succAbove j);congr 1;let S:=insert (Tᶜ.orderEmbOfFin w i) T;have h7:Sᶜ=Tᶜ.erase (Tᶜ.orderEmbOfFin w i):=(by ext x;simp only[S,Finset.mem_compl,XN,qB,not_or]);have Hq:(Fin.succAboveOrderEmb i).trans (Tᶜ.orderEmbOfFin w)=Sᶜ.orderEmbOfFin (Uh hb (by rw[Xp (Finset.mem_compl.1 (Xi Tᶜ w i)),hT];omega)):=(by apply Finset.orderEmbOfFin_unique';intro x;change (Tᶜ.orderEmbOfFin w) (i.succAbove x)∈Sᶜ;rw[h7,qB];exact ⟨fun o=>(Fin.succAbove_ne i x) ((Tᶜ.orderEmbOfFin w).injective o),Xi Tᶜ w _⟩);exact X4 (VV DFunLike.coe Hq) u
   have hL:Q.det=∑ i:Fin (a*b+1),(-1:Qu b)^i.val*Qw a (Qe b) (Tᶜ.orderEmbOfFin w i) k*KX hb (Qe b) (insert (Tᶜ.orderEmbOfFin w i) T) (by rw[Xp (Finset.mem_compl.1 (Xi Tᶜ w i)),hT];omega) d:=by
    rw[Matrix.det_succ_column_zero Q]
    refine VR rfl fun i _=>?_
    rw[h8 i];rfl
   have y1:Q.det=0:=by
    obtain ⟨hO,hH⟩:=Fin.exists_succAbove_eq H6.symm
    exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero hO).symm (fun i=>by
     simp only[Q,Fin.cases_zero,Fin.cases_succ,hH])
   rw[<-hL,y1,Xe,X8]
  by_cases hW:k=⟨0,zi _⟩
  ·have H6:(⟨a*b,qO _⟩:Fin (a*b+1))≠k:=by
    rw[hW];intro h;have:=VV Fin.val h;dsimp at this
    have:0 < a*b:=Nat.mul_pos (by omega) (by omega);omega
   apply Hs ⟨a*b,qO _⟩ H6;rw[Um];exact pow_ne_zero a (zN _)
  ·apply Hs ⟨0,zi _⟩ (q4 hW);rw[Ud];exact pow_ne_zero a (zN _)
 by_cases Hv:∃(p:Fin r) (k:Fin (a*b+1)) (f:Fin r->Fin (a*b+b-1)),z p=Sum.inl (Sum.inr k)/\(∀ q≠p,z q=Sum.inl (Sum.inl (f q)))
 ·obtain ⟨p,k,f,hA,H9⟩:=Hv
  by_cases Hd:∃ q₁ q₂:Fin r,q₁≠p/\q₂≠p/\q₁≠q₂/\f q₁=f q₂
  ·
   obtain ⟨q₁,q₂,h9,hM,y2,Ha⟩:=Hd;have H0:=X4 (He (Equiv.swap q₁ q₂)) z;change V (C:=C) (Equiv.swap q₁ q₂) (z∘↑(Equiv.swap q₁ q₂))•(C.O r).Yz (QH ha hb vd) (z∘↑(Equiv.swap q₁ q₂))=(C.O r).Yz (QH ha hb vd) z at H0
   have hK:z∘↑(Equiv.swap q₁ q₂)=z:=by
    funext t;change z ((Equiv.swap q₁ q₂) t)=z t
    by_cases h1:t=q₁
    ·rw[h1,qn,H9 q₁ h9,H9 q₂ hM,Ha]
    ·by_cases h2:t=q₂
     ·rw[h2,XJ,H9 q₁ h9,H9 q₂ hM,Ha]
     ·rw[XA h1 h2]
   rw[hK] at H0;have Hp:V (C:=C) (Equiv.swap q₁ q₂) z=-1:=Wq z y2 (by rw[H9 q₁ h9,H9 q₂ hM,Ha]) (by simp[H9 q₁ h9,Qf]);rw[Hp,neg_one_smul] at H0
   have h2:((2:VP)•(C.O r).Yz (QH ha hb vd) z)=0:=by
    have:(2:VP)=1+1:=by norm_num
    rw[this,qY,Xu];linear_combination -H0
   have:=VV ((2:VP)⁻¹•·) h2
   simpa [Xl] using this
  ·
   push Not at Hd
   let T:Finset (Fin (a*b+b-1)):=(univ.erase p).image f
   have hT:T.card=r-1:=by
    rw[Finset.card_image_of_injOn,VY (VQ p),XP,Xn];intro q₁ hF q₂ hE o
    by_contra H6
    exact Hd q₁ q₂ (qB.1 hF).1 (qB.1 hE).1 H6 o
   let z0:Fin r->C.ι:=fun t=>if ht:t.val=0 then Sum.inl (Sum.inr k)
    else Sum.inl (Sum.inl (T.orderEmbOfFin hT ⟨t.val-1,by have:=t.isLt;omega⟩))
   let H5:Fin r->Fin r:=fun q=>if hq:q=p then ⟨0,by omega⟩
    else
     have g:f q∈T:=jn f (qB.2 ⟨hq,VQ q⟩);let H1:=(T.orderIsoOfFin hT).symm ⟨f q,g⟩
     ⟨H1.val+1,by have:=H1.isLt;omega⟩
   have Hl:Injective H5:=by
    intro q₁ q₂ o;simp only[H5] at o;split_ifs at o with h1 h2 h2
    ·exact h1.trans h2.symm
    ·have:=VV Fin.val o;dsimp at this;omega
    ·have:=VV Fin.val o;dsimp at this;omega
    ·have hv:=VV Fin.val o;dsimp at hv;have hY:(T.orderIsoOfFin hT).symm ⟨f q₁,_⟩=(T.orderIsoOfFin hT).symm ⟨f q₂,_⟩:=XS (by omega);have Ha:f q₁=f q₂:=VV Subtype.val ((T.orderIsoOfFin hT).symm.injective hY)
     by_contra H6;exact Hd q₁ q₂ h1 h2 H6 Ha
   let σ:VJ (Fin r):=ofBijective H5 (Finite.injective_iff_bijective.1 Hl)
   have hB:z=z0∘σ:=by
    funext q;change z q=z0 (H5 q)
    by_cases hq:q=p
    ·subst hq;have Hk:H5 q=⟨0,by omega⟩:=X6 rfl;have hQ:z0 ⟨0,by omega⟩=Sum.inl (Sum.inr k):=X6 rfl;rw[Hk,hA,hQ]
    ·have g:f q∈T:=jn f (qB.2 ⟨hq,VQ q⟩);let H1:=(T.orderIsoOfFin hT).symm ⟨f q,g⟩;have Hk:H5 q=⟨H1.val+1,by have:=H1.isLt;omega⟩:=X7 hq;rw[Hk,H9 q hq]
     have hV:(⟨H1.val+1,by have:=H1.isLt;omega⟩:Fin r).val≠0:=by dsimp;omega
     change Sum.inl (Sum.inl (f q))=if ht:(⟨H1.val+1,_⟩:Fin r).val=0 then _ else _;rw[X7 hV];congr 2;have hZ:(⟨H1.val+1-1,by have:=H1.isLt;omega⟩:Fin (r-1))=H1:=XS (by simp);rw[hZ];exact (VV Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨f q,g⟩)).symm
   have H0:=X4 (He σ) z0;change V (C:=C) σ (z0∘σ)•(C.O r).Yz (QH ha hb vd) (z0∘σ)=(C.O r).Yz (QH ha hb vd) z0 at H0;rw[<-hB,h6 k T hT] at H0;have Ho:V (C:=C) σ (z:Fin r->C.ι)*V (C:=C) σ (z:Fin r->C.ι)=1:=Zb (C:=C) σ (z:Fin r->C.ι)
   have:=VV (V (C:=C) σ (z:Fin r->C.ι)•·) H0
   rw[Xl,Ho,Xu,X8] at this;exact this
 ·
  simp only[Q7.Yz,LinearMap.coe_mk,AddHom.coe_mk]
  refine VT fun y _=>?_
  by_cases hv:∃ f:Fin r->Fin (a*b+b-1),Injective f/\∀ t,y t=Sum.inl (Sum.inl (f t))
  ·obtain ⟨f,_,Hc⟩:=hv
   have Hb:(C.O r).mat z y=0:=by
    simp only[Q7.O]
    refine VT fun p _=>?_
    split_ifs with hagree
    ·rw[Hc p];rcases hA:z p with (z'|⟨⟩)
     ·cases z' with
      | inl m'=>simp[C,Qf]
      | inr k=>
       exfalso;apply Hv;exact ⟨p,k,f,hA,fun q hq=>(hagree q hq).trans (Hc q)⟩
     ·simp[C,Qf]
    ·rfl
   rw[Hb,X2]
  ·rw[QS ha hb vd y hv,Xe]
def WZ {a b:ℕ} (ha:1<=a) (hb:2<=b) (vd:ZK a b hb):Q0 ((Q4 (Qu b) (-(b-1:ℤ))).O 1) ((Qf (A:=Qu b) ha (Qe b)).O (b-1)) where
 Q3 y _:=QH ha hb vd y
 QW y u h:=by
  by_cases q:∃ m:Fin (b-1)->Fin (a*b+b-1),Injective m/\∀ t,y t=Sum.inl (Sum.inl (m t))
  ·exfalso;apply h;obtain ⟨m,_,z⟩:=q;have j:((Q4 (Qu b) (-(b-1:ℤ))).O 1).deg u=-(b-1:ℤ):=(by simp[Q7.O,Q4])
   have w:((Qf (A:=Qu b) ha (Qe b)).O (b-1)).deg y=-((b-1:ℕ):ℤ):=by
    simp only[Q7.O]
    have:∀ t:Fin (b-1),(Qf (A:=Qu b) ha (Qe b)).deg (y t)=-1:=fun t=>by
     rw[z t];rfl
    simp[this]
   rw[j,w];omega
  ·exact QS ha hb vd y q
 comm y u:=by
  have hL:(∑ c:((Q4 (Qu b) (-(b-1:ℤ))).O 1).ι,QH ha hb vd y*((Q4 (Qu b) (-(b-1:ℤ))).O 1).mat c u)=0:=by
   refine VT fun c _=>?_
   have hm:((Q4 (Qu b) (-(b-1:ℤ))).O 1).mat c u=0:=by
    simp only[Q7.O];exact VT fun p _=>by split_ifs <;> simp[Q4]
   rw[hm,Xe]
  have hR:(∑ c:((Qf (A:=Qu b) ha (Qe b)).O (b-1)).ι,((Qf (A:=Qu b) ha (Qe b)).O (b-1)).mat y c*QH ha hb vd c)=0:=X4 (Kz ha hb vd) y;exact hL.trans hR.symm
lemma WW {a b:ℕ} (ha:1<=a) (hb:2<=b) (vd:ZK a b hb):(W (Qf (A:=Qu b) ha (Qe b)) (b-1)).comp (WZ ha hb vd)=(WZ ha hb vd).comp (W (Q4 (Qu b) (-(b-1:ℤ))) 1):=by
 rw[KH,Q0.comp_id];apply Q0.ext;intro y u;rw[<-Q0.evalTot_single,Q0.evalTot_comp,Zj];have d:(WZ ha hb vd).QK (single (M:=fun _=>Qu b) u 1)=QH ha hb vd:=(by funext z;rw[Q0.evalTot_single];rfl);rw[d]
 have w:∀ q:VJ (Fin (b-1)),QU (C:=Qf (A:=Qu b) ha (Qe b)) q (QH ha hb vd)=QH ha hb vd:=by
  intro q;funext z;rw[Jv,YG ha hb vd z q]
  by_cases h:∃ m:Fin (b-1)->Fin (a*b+b-1),Injective m/\∀ t,z t=Sum.inl (Sum.inl (m t))
  ·obtain ⟨m,_,c⟩:=h
   have j:∀ t:Fin (b-1),(Qf (A:=Qu b) ha (Qe b)).deg ((z∘q) t)=-1:=fun t=>by
    rw[Function.comp_apply,c (q t)];rfl
   rw[J3 q (z∘q) j,Xl];have v:((Equiv.Perm.sign q:ℤ):VP)*((Equiv.Perm.sign q:ℤ):VP)=1:=(by rcases zX (Equiv.Perm.sign q) with h1|h1 <;> simp[h1]);rw[v,Xu]
  ·rw[QS ha hb vd z h,X8,X8]
 exact X4 (Wt _ (b-1) (QH ha hb vd) w) y
def Z2 {B:Type} [VO B][Algebra VP B] {a b:ℕ} (q:M1.Qu b→ₐ[VP] B) (ha:1<=a) (hb:2<=b) (vd:ZK a b hb):Q0 ((Q4 B (-(b-1:ℤ))).O 1) ((Qf (A:=B) ha (fun j=>q (Qe b j))).O (b-1)) where
 Q3 y _:=q (QH ha hb vd y)
 QW y u h:=by have h0:QH ha hb vd y=0:=(WZ ha hb vd).QW y u h;rw[h0,VZ]
 comm y u:=by
  have hP:=VV q ((WZ ha hb vd).comm y u);simp only[XC,XI] at hP
  have v:∀(z c:Fin (b-1)->((Fin (a*b+b-1) ⊕ Fin (a*b+1)) ⊕ Unit)),q (((Qf (A:=M1.Qu b) ha (Qe b)).O (b-1)).mat z c)=((Qf (A:=B) ha (fun j=>q (Qe b j))).O (b-1)).mat z c:=by
   intro z c;simp only[Q7.O,XC]
   refine VR rfl fun p _=>?_
   split_ifs with h1 h2 h2
   ·rw[Xg];congr 1;rcases z p with (z'|⟨⟩) <;> rcases c p with (c'|⟨⟩)
    ·cases z' <;> cases c' <;> simp[Qf,Qw];split_ifs <;> simp[Xg]
    ·cases z' <;> simp[Qf]
    ·cases c' with
     | inl _=>simp[Qf]
     | inr k=>
      simp only[Qf];have d:Polynomial.map (q:M1.Qu b→+*B) ((QY (Qe b))^a)=(QY (fun j=>q (Qe b j)))^a:=(by rw[qU];congr 1;simp only[QY,z8,z9,zn,qU,zm];rfl);have hc:=VV (fun P:VN B=>P.coeff k.val) d;rw[jX] at hc;exact hc
    ·simp[Qf]
   ·exact (h2 h1).elim
   ·exact (h1 h2).elim
   ·exact VZ q
  have w:∀(c:Fin 1->Unit),q (((Q4 (M1.Qu b) (-(b-1:ℤ))).O 1).mat c u)=((Q4 B (-(b-1:ℤ))).O 1).mat c u:=fun c=>by
   simp only[Q7.O,XC]
   exact VR rfl fun p _=>by
    split_ifs with h1 h2 h2
    ·simp[Q4]
    ·exact (h2 h1).elim
    ·exact (h1 h2).elim
    ·exact VZ q
  have hL:(∑ x:((Q4 B (-(b-1:ℤ))).O 1).ι,q (QH ha hb vd y)*((Q4 B (-(b-1:ℤ))).O 1).mat x u)=∑ x:((Q4 (M1.Qu b) (-(b-1:ℤ))).O 1).ι,q ((WZ ha hb vd).Q3 y x)*q (((Q4 (M1.Qu b) (-(b-1:ℤ))).O 1).mat x u):=VR rfl fun x _=>by rw[w x];rfl
  have hR:(∑ x:((Qf (A:=B) ha (fun j=>q (Qe b j))).O (b-1)).ι,((Qf (A:=B) ha (fun j=>q (Qe b j))).O (b-1)).mat y x*q (QH ha hb vd x))=∑ x:((Qf (A:=M1.Qu b) ha (Qe b)).O (b-1)).ι,q (((Qf (A:=M1.Qu b) ha (Qe b)).O (b-1)).mat y x)*q ((WZ ha hb vd).Q3 x u):=VR rfl fun x _=>by rw[v y x];rfl
  exact hL.trans (hP.trans hR.symm)
lemma Wx {B:Type} [VO B][Algebra VP B] {a b:ℕ} (q:M1.Qu b→ₐ[VP] B) (ha:1<=a) (hb:2<=b) (vd:ZK a b hb):(W (Qf (A:=B) ha (fun j=>q (Qe b j))) (b-1)).comp (Z2 q ha hb vd)=(Z2 q ha hb vd).comp (W (Q4 B (-(b-1:ℤ))) 1):=by
 apply Q0.ext;intro y u;have hP:=VV q (X4 (X4 (VV Q0.Q3 (WW ha hb vd)) y) u);simp only[Q0.comp,XC,XI] at hP ⊢
 have w:∀(s t:Fin (b-1)->((Fin (a*b+b-1) ⊕ Fin (a*b+1)) ⊕ Unit)),q ((W (Qf (A:=M1.Qu b) ha (Qe b)) (b-1)).Q3 s t)=(W (Qf (A:=B) ha (fun j=>q (Qe b j))) (b-1)).Q3 s t:=fun s t=>by
  simp only[W,Xg,XC]
  congr 1;refine VR rfl fun v _=>?_
  split_ifs with h1 h2 h2
  ·simp[V,Qf]
  ·exact (h2 h1).elim
  ·exact (h1 h2).elim
  ·exact VZ q
 have z:∀(s t:Fin 1->Unit),q ((W (Q4 (M1.Qu b) (-(b-1:ℤ))) 1).Q3 s t)=(W (Q4 B (-(b-1:ℤ))) 1).Q3 s t:=fun s t=>by
  simp only[W,Xg,XC]
  congr 1;refine VR rfl fun v _=>?_
  split_ifs with h1 h2 h2
  ·simp[V,Q4]
  ·exact (h2 h1).elim
  ·exact (h1 h2).elim
  ·exact VZ q
 have hL:(∑ x:((Qf (A:=B) ha (fun j=>q (Qe b j))).O (b-1)).ι,(W (Qf (A:=B) ha (fun j=>q (Qe b j))) (b-1)).Q3 y x*(Z2 q ha hb vd).Q3 x u)=∑ x:((Qf (A:=M1.Qu b) ha (Qe b)).O (b-1)).ι,q ((W (Qf (A:=M1.Qu b) ha (Qe b)) (b-1)).Q3 y x)*q ((WZ ha hb vd).Q3 x u):=VR rfl fun x _=>by rw[w y x];rfl
 have hR:(∑ x:((Q4 B (-(b-1:ℤ))).O 1).ι,(Z2 q ha hb vd).Q3 y x*(W (Q4 B (-(b-1:ℤ))) 1).Q3 x u)=∑ x:((Q4 (M1.Qu b) (-(b-1:ℤ))).O 1).ι,q ((WZ ha hb vd).Q3 y x)*q ((W (Q4 (M1.Qu b) (-(b-1:ℤ))) 1).Q3 x u):=VR rfl fun x _=>by rw[z x u];rfl
 exact hL.trans (hP.trans hR.symm)
end GlobalCocycle
end
end M4d
end
section
namespace M4e
open M1 M3 M4a M4c M42 M43 M4d
section
open scoped Classical
section LocalUnit
variable {B:Type} [VO B][Algebra VP B]
def Ui {a b:ℕ} (q:M1.Qu b→ₐ[VP] B) (ha:1<=a) (hb:2<=b) (vd:ZK a b hb) (e1:((Fin (b-1)->B)×(Fin (a*b)->B))≃ₗ[B] (Fin (a*b+b-1)->B)):B:=∑ m:Fin (b-1)->Fin (a*b+b-1),(∏ t:Fin (b-1),(e1.symm (single (M:=fun _=>B) (m t) 1)).1 t)*q (QH ha hb vd (fun t=>Sum.inl (Sum.inl (m t))))
lemma UH {a b:ℕ} (k:M1.Qu b→ₐ[VP] B) (ha:1<=a) (hb:2<=b) (vd:ZK a b hb) (e1:((Fin (b-1)->B)×(Fin (a*b)->B))≃ₗ[B] (Fin (a*b+b-1)->B)) (e0:((Fin (a*b)->B)×B)≃ₗ[B] (Fin (a*b+1)->B)) (H0:∀ x y,YB a (fun j=>k (Qe b j)) (e1 (x,y))=e0 (y,0)) (l:∀ y z,Wy a (fun j=>k (Qe b j)) (e0 (y,z))=z):IsUnit (Ui k ha hb vd e1):=by
 let r:=b-1;let N:=a*b+b-1
 have H6:Ui k ha hb vd e1=∑ S:{S:Finset (Fin N) // S.card=r},(-1:B)^(∑ i∈S.1,i.val)*(Matrix.of fun i j:Fin r=>(e1.symm (single (M:=fun _=>B) (S.1.orderEmbOfFin S.2 i) 1)).1 j).det*k (vd.v S):=by
  let w:Finset (Fin r->Fin N):=univ.filter Injective
  have d:Ui k ha hb vd e1=∑ m∈w,(∏ t:Fin r,(e1.symm (single (M:=fun _=>B) (m t) 1)).1 t)*k (QH ha hb vd (fun t=>Sum.inl (Sum.inl (m t)))):=by
   rw[Ui,jt]
   refine VR rfl fun m _=>?_
   by_cases hm:Injective m
   ·rw[Xc hm]
   ·rw[X1 hm]
    have H2:¬∃ m':Fin r->Fin N,Injective m'/\∀ t,(Sum.inl (Sum.inl (m t)):(Qf (A:=M1.Qu b) ha (Qe b)).ι)=Sum.inl (Sum.inl (m' t)):=by
     rintro ⟨m',hm',s⟩;apply hm
     have:m=m':=funext fun t=>qe (qe (s t))
     rwa [this]
    rw[QS ha hb vd _ H2,VZ,Xe]
  let f:({S:Finset (Fin N) // S.card=r}×VJ (Fin r)) ↪ (Fin r->Fin N):=⟨fun p=>fun t=>p.1.1.orderEmbOfFin p.1.2 (p.2 t),by
    rintro ⟨S₁,σ₁⟩ ⟨S₂,σ₂⟩ s;have heq':∀ t:Fin r,S₁.1.orderEmbOfFin S₁.2 (σ₁ t)=S₂.1.orderEmbOfFin S₂.2 (σ₂ t):=fun t=>X4 s t
    have hS:S₁=S₂:=by
     apply VW;ext x
     have H4:∀(S:{S:Finset (Fin N) // S.card=r}) (h:VJ (Fin r)),x∈S.1<->∃ t:Fin r,S.1.orderEmbOfFin S.2 (h t)=x:=fun S h=>by
      constructor
      ·intro hx
       have g:x∈Set.range (S.1.orderEmbOfFin S.2):=by rw[q3];exact hx
       obtain ⟨i,rfl⟩:=g;exact ⟨h.symm i,by simp⟩
      ·rintro ⟨t,rfl⟩;exact Xi S.1 S.2 _
     rw[H4 S₁ σ₁,H4 S₂ σ₂];exact ⟨fun ⟨t,ht⟩=>⟨t,(heq' t).symm.trans ht⟩,fun ⟨t,ht⟩=>⟨t,(heq' t).trans ht⟩⟩
    subst hS
    have H5:σ₁=σ₂:=by ext t;exact VV Fin.val ((S₁.1.orderEmbOfFin S₁.2).injective (heq' t))
    subst H5;rfl⟩
  have c:w=univ.map f:=by
   ext m;simp only[w,X3,VQ,true_and,qo,f];constructor
   ·intro hm;exact ⟨⟨⟨univ.image m,QF hm⟩,Jb m hm⟩,Ji m hm⟩
   ·rintro ⟨⟨S,h⟩,rfl⟩;exact (S.1.orderEmbOfFin S.2).injective.comp h.injective
  rw[d,c,jW,Xb]
  refine VR rfl fun S _=>?_
  rw[Matrix.det_apply',Xd,Xk]
  refine VR rfl fun h _=>?_
  let m:Fin r->Fin N:=fun t=>S.1.orderEmbOfFin S.2 (h t);have q:Injective m:=(S.1.orderEmbOfFin S.2).injective.comp h.injective
  have e:univ.image m=S.1:=by
   ext x;simp only[qA,VQ,true_and,m];constructor
   ·rintro ⟨t,rfl⟩;exact Xi S.1 S.2 _
   ·intro hx
    have g:x∈Set.range (S.1.orderEmbOfFin S.2):=by rw[q3];exact hx
    obtain ⟨i,rfl⟩:=g;exact ⟨h.symm i,by simp⟩
  have n:Jb m q=h:=by
   ext t;have h1:=X4 (Ji m q) t
   have H1:(univ.image m).orderEmbOfFin (QF q) (Jb m q t)=S.1.orderEmbOfFin S.2 (Jb m q t):=by
    generalize_proofs hp1;revert hp1;rw[e];intro _;rfl
   dsimp only[Function.comp_apply] at h1;rw[H1] at h1;exact VV Fin.val ((S.1.orderEmbOfFin S.2).injective h1)
  have u:vd.v ⟨univ.image m,QF q⟩=vd.v S:=VV vd.v (VW e);change (∏ t:Fin r,(e1.symm (single (M:=fun _=>B) (m t) 1)).1 t)*k (QH ha hb vd (fun t=>Sum.inl (Sum.inl (m t))))=_;rw[Ws ha hb vd m q,n,u,e,Xg,VX,XI,map_intCast];have o:algebraMap VP B (Y3 S.1)=(-1:B)^(∑ i∈S.1,i.val):=(by simp only[Y3,zw,qT,qE]);rw[o];simp only[Matrix.of_apply];ring
 rw[H6];exact vd.unit k e1 e0 H0 l
end LocalUnit
section Arrow4
variable {B:Type} [VO B][Algebra VP B]
lemma U1 {a b:ℕ} (q:M1.Qu b→ₐ[VP] B) (ha:1<=a) (hb:2<=b) (vd:ZK a b hb):let u:=fun j=>q (Qe b j)
  (Qc (Qd a u) (b-1) (Qf (A:=B) ha u) (b-1)).comp
   (Q0.Q9 ((Qd a u).O (b-1)) (Z2 q ha hb vd)) =
  (Q0.Q9 ((Qd a u).O (b-1)) (Z2 q ha hb vd)).comp
   (Qc (Qd a u) (b-1) (Q4 B (-(b-1:ℤ))) 1):=by
 intro u;simp only[Qc]
 calc ((Q0.Q9 _ _).comp (Q0.Qi _ _)).comp (Q0.Q9 _ _)
     = (Q0.Q9 _ _).comp ((Q0.Qi _ _).comp (Q0.Q9 _ _)):=Q0.comp_assoc _ _ _
   _=(Q0.Q9 _ _).comp ((Q0.Q9 _ _).comp (Q0.Qi _ _)):=by
       rw[<-Q0.homPost_comm_homPre]
   _=((Q0.Q9 _ _).comp (Q0.Q9 _ _)).comp (Q0.Qi _ _):=(Q0.comp_assoc _ _ _).symm
   _=(Q0.Q9 _ ((W _ _).comp (Z2 q ha hb vd))).comp (Q0.Qi _ _):=by
       rw[<-Q0.homPost_comp]
   _=(Q0.Q9 _ ((Z2 q ha hb vd).comp (W _ 1))).comp (Q0.Qi _ _):=by
       rw[Wx q ha hb vd]
   _=((Q0.Q9 _ _).comp (Q0.Q9 _ _)).comp (Q0.Qi _ _):=by
       rw[Q0.homPost_comp]
   _=(Q0.Q9 _ _).comp ((Q0.Q9 _ _).comp (Q0.Qi _ _)):=Q0.comp_assoc _ _ _
def U7 {a b:ℕ} (q:M1.Qu b→ₐ[VP] B) (ha:1<=a) (hb:2<=b) (vd:ZK a b hb):let u:=fun j=>q (Qe b j)
  Qj (Zh (Qd a u) (b-1) (Q4 B (-(b-1:ℤ))) 1)
       (Zh (Qd a u) (b-1) (Qf (A:=B) ha u) (b-1)):=
 ZI (Q0.Q9 ((Qd a (fun j=>q (Qe b j))).O (b-1)) (Z2 q ha hb vd))
  (U1 q ha hb vd)
def Wv {a b:ℕ} (w:M1.Qu b→ₐ[VP] B) (ha:1<=a) (hb:2<=b) (vd:ZK a b hb) (e1:((Fin (b-1)->B)×(Fin (a*b)->B))≃ₗ[B] (Fin (a*b+b-1)->B)) (e0:((Fin (a*b)->B)×B)≃ₗ[B] (Fin (a*b+1)->B)) (d:∀ x y,YB a (fun j=>w (Qe b j)) (e1 (x,y))=e0 (y,0)) (v:∀ y z,Wy a (fun j=>w (Qe b j)) (e0 (y,z))=z):Qj (Zh (Q5 (A:=B) b) (b-1) (Q4 B (-(b-1:ℤ))) 1)
       (Zh (Q5 (A:=B) b) (b-1) (QE (A:=B) b) (b-1)):=
 let u:=fun j=>w (Qe b j);let e:=JL ha u e1 e0 d v;let g:Q0 ((Q4 B (-(b-1:ℤ))).O 1) ((QE (A:=B) b).O (b-1)):=(Q1 (b-1) e.toMap).comp (Z2 w ha hb vd)
 have q:(W (QE (A:=B) b) (b-1)).comp g=g.comp (W (Q4 B (-(b-1:ℤ))) 1):=by
  calc (W _ _).comp ((Q1 _ _).comp (Z2 w ha hb vd))
      = ((W _ _).comp (Q1 _ _)).comp (Z2 w ha hb vd):=(Q0.comp_assoc _ _ _).symm
    _=((Q1 _ _).comp (W _ _)).comp (Z2 w ha hb vd):=by
        rw[Z8]
    _=(Q1 _ _).comp ((W _ _).comp (Z2 w ha hb vd)):=Q0.comp_assoc _ _ _
    _=(Q1 _ _).comp ((Z2 w ha hb vd).comp (W _ 1)):=by
        rw[Wx w ha hb vd]
    _=g.comp (W _ 1):=(Q0.comp_assoc _ _ _).symm
 have c:(Qc (Q5 (A:=B) b) (b-1) (QE (A:=B) b) (b-1)).comp
   (Q0.Q9 ((Q5 (A:=B) b).O (b-1)) g) =
   (Q0.Q9 ((Q5 (A:=B) b).O (b-1)) g).comp
   (Qc (Q5 (A:=B) b) (b-1) (Q4 B (-(b-1:ℤ))) 1):=by
  simp only[Qc]
  calc ((Q0.Q9 _ _).comp (Q0.Qi _ _)).comp (Q0.Q9 _ _)
      = (Q0.Q9 _ _).comp ((Q0.Qi _ _).comp (Q0.Q9 _ _)):=Q0.comp_assoc _ _ _
    _=(Q0.Q9 _ _).comp ((Q0.Q9 _ _).comp (Q0.Qi _ _)):=by
        rw[<-Q0.homPost_comm_homPre]
    _=((Q0.Q9 _ _).comp (Q0.Q9 _ _)).comp (Q0.Qi _ _):=(Q0.comp_assoc _ _ _).symm
    _=(Q0.Q9 _ ((W _ _).comp g)).comp (Q0.Qi _ _):=by
        rw[<-Q0.homPost_comp]
    _=(Q0.Q9 _ (g.comp (W _ 1))).comp (Q0.Qi _ _):=by rw[q]
    _=((Q0.Q9 _ _).comp (Q0.Q9 _ _)).comp (Q0.Qi _ _):=by rw[Q0.homPost_comp]
    _=(Q0.Q9 _ _).comp ((Q0.Q9 _ _).comp (Q0.Qi _ _)):=Q0.comp_assoc _ _ _
 ZI (Q0.Q9 ((Q5 (A:=B) b).O (b-1)) g) c
lemma U9 {a b:ℕ} (v:M1.Qu b→ₐ[VP] B) (ha:1<=a) (hb:2<=b) (vd:ZK a b hb) (e1:((Fin (b-1)->B)×(Fin (a*b)->B))≃ₗ[B] (Fin (a*b+b-1)->B)) (e0:((Fin (a*b)->B)×B)≃ₗ[B] (Fin (a*b+1)->B)) (d:∀ x y,YB a (fun j=>v (Qe b j)) (e1 (x,y))=e0 (y,0)) (q:∀ y z,Wy a (fun j=>v (Qe b j)) (e0 (y,z))=z):let u:=fun j=>v (Qe b j)
  let w:=JL ha u e1 e0 d q
  ((Q1 (b-1) w.toMap).comp (Z2 v ha hb vd)).Q3 (Qk (B:=B) b) (Ze (A:=B) (-(b-1:ℤ)))=Ui v ha hb vd e1:=by
 intro u w;simp only[Q0.comp,Q1,Z2];let f:(Fin (b-1)->Fin (a*b+b-1)) ↪ ((Qf (A:=B) ha u).O (b-1)).ι:=⟨fun m t=>Sum.inl (Sum.inl (m t)),fun k g h=>funext fun t=>qe (qe (X4 h t))⟩
 have c:∀ y:((Qf (A:=B) ha u).O (b-1)).ι,(∏ t:Fin (b-1),w.toMap.Q3 (Qk (B:=B) b t) (y t))*v (QH ha hb vd y)=if y∈univ.map f then (∏ t:Fin (b-1),w.toMap.Q3 (Qk (B:=B) b t) (y t))*v (QH ha hb vd y)
   else 0:=by
  intro y
  by_cases hy:y∈univ.map f
  ·rw[Xc hy]
  ·rw[X1 hy];have e:¬∃ m:Fin (b-1)->Fin (a*b+b-1),Injective m/\∀ t,y t=Sum.inl (Sum.inl (m t)):=(by rintro ⟨m,_,hm⟩;apply hy;exact qo.2 ⟨m,VQ m,funext fun t=>(hm t).symm⟩);rw[QS ha hb vd y e,VZ,Xe]
 refine (VR rfl fun y _=>c y).trans ?_
 rw[<-jt,jd,j7,jW];rw[Ui]
 refine VR rfl fun m _=>?_
 rfl
lemma Ua {a b:ℕ} (φ:M1.Qu b→ₐ[VP] B) (ha:1<=a) (hb:2<=b) (vd:ZK a b hb) (e1:((Fin (b-1)->B)×(Fin (a*b)->B))≃ₗ[B] (Fin (a*b+b-1)->B)) (e0:((Fin (a*b)->B)×B)≃ₗ[B] (Fin (a*b+1)->B)) (m:∀ x y,YB a (fun j=>φ (Qe b j)) (e1 (x,y))=e0 (y,0)) (e:∀ y z,Wy a (fun j=>φ (Qe b j)) (e0 (y,z))=z) (n:ℤ):Bijective ((Wv φ ha hb vd e1 e0 m e).f n):=by
 let u:=fun j=>φ (Qe b j);let Ht:=JL ha u e1 e0 m e;let d:=Q5 (A:=B) b;let Hd:=QE (A:=B) b;let H5:=Q4 B (-(b-1:ℤ));let p:=(d.O (b-1)).hom (H5.O 1);let l:=(d.O (b-1)).hom (Hd.O (b-1));let g:=(Q1 (b-1) Ht.toMap).comp (Z2 φ ha hb vd);have Hc:IsUnit (Ui φ ha hb vd e1):=UH φ ha hb vd e1 e0 m e;obtain ⟨cU,Hp⟩:=Hc;let s:B:=↑cU⁻¹
 have H2:Ui φ ha hb vd e1*s=1:=by rw[<-Hp];exact Units.mul_inv cU
 have H1:s*Ui φ ha hb vd e1=1:=by rw[<-Hp];exact Units.inv_mul cU
 have o:∀(v:(Zh d (b-1) H5 1).obj n) (x:(d.O (b-1)).ι),QO l n ((Wv φ ha hb vd e1 e0 m e).f n v).1 (x,Qk (B:=B) b)=Ui φ ha hb vd e1*QO p n v.1 (x,Ze (A:=B) (-(b-1:ℤ))):=by
  intro v x;have h1:QO l n ((Wv φ ha hb vd e1 e0 m e).f n v).1 (x,Qk (B:=B) b)=(Q0.Q9 (d.O (b-1)) g).QK (QO p n v.1) (x,Qk (B:=B) b):=X4 (Jk (Q0.Q9 (d.O (b-1)) g) n v.1) (x,Qk (B:=B) b);rw[h1];simp only[Q0.QK,Q0.Q9,LinearMap.coe_mk,AddHom.coe_mk];let q0:p.ι:=(x,Ze (A:=B) (-(b-1:ℤ)));rw[VS q0]
  ·rw[Xc rfl,U9 φ ha hb vd e1 e0 m e]
  ·intro q _ H8
   by_cases hx:x=q.1
   ·exfalso;apply H8;exact Xr hx.symm (funext fun _=>XM (α:=Unit) _ _)
   ·rw[X1 hx,X2]
  ·intro H7;exact (H7 (VQ _)).elim
 constructor
 ·
  intro Hn Hm Hl;apply VW;apply Jd p n;funext q;have Hq:q.2=Ze (A:=B) (-(b-1:ℤ)):=funext fun _=>XM (α:=Unit) _ _;have Hf:=VV (fun w=>QO l n w.1 (q.1,Qk (B:=B) b)) Hl;rw[o Hn q.1,o Hm q.1] at Hf
  have Hg:=VV (s*·) Hf
  simp only[<-XO,H1,XR] at Hg;rw[show q=(q.1,Ze (A:=B) (-(b-1:ℤ))) from Xr rfl Hq];exact Hg
 ·
  intro w
  have Ha:∀(x:(d.O (b-1)).ι) (He:(H5.O 1).ι),p.deg (x,He)=l.deg (x,Qk (B:=B) b):=fun x He=>by
   simp only[p,l,Q7.hom,Q7.O,H5,Hd,Q4,QE,qd,XP,Xn,jp];omega
  let h:Zo p n->B:=fun q=>s*QO l n w.1 (q.1.1,Qk (B:=B) b)
  have H0:∀ q:p.ι,QO p n h q=s*QO l n w.1 (q.1,Qk (B:=B) b):=fun q=>by
   by_cases hq:p.deg q=n
   ·rw[W3 h hq]
   ·rw[Z4 h hq]
    have hq':l.deg (q.1,Qk (B:=B) b)≠n:=by rwa [<-Ha q.1 q.2]
    rw[Z4 w.1 hq',Xe]
  have k:(Qc d (b-1) H5 1).eval n h=h:=by
   apply Jd p n;rw[Jk,WT d (b-1) (-(b-1:ℤ))];funext q;rw[H0 q];simp only[Q0.QK,Q0.Qi,LinearMap.coe_mk,AddHom.coe_mk]
   have Hk:(∑ c:p.ι,(if q.2=c.2 then (W d (b-1)).Q3 c.1 q.1 else 0)*QO p n h c)=∑ x':(d.O (b-1)).ι,(W d (b-1)).Q3 x' q.1*(s*QO l n w.1 (x',Qk (B:=B) b)):=by
    change (∑ c:(d.O (b-1)).ι×(H5.O 1).ι,_)=_;rw[Xb]
    refine VR rfl fun x' _=>?_
    rw[VS q.2]
    ·rw[Xc rfl,H0 (x',q.2)]
    ·intro u' _ H8;exact (H8 (funext fun _=>XM (α:=Unit) _ _)).elim
    ·intro H7;exact (H7 (VQ _)).elim
   rw[Hk]
   have Hj:(∑ x':(d.O (b-1)).ι,(W d (b-1)).Q3 x' q.1*(s*QO l n w.1 (x',Qk (B:=B) b)))=s*∑ x':(d.O (b-1)).ι,(W d (b-1)).Q3 x' q.1*QO l n w.1 (x',Qk (B:=B) b):=by
    rw[Xd];refine VR rfl fun x' _=>by ring
   rw[Hj];congr 1;let fw:(Fin (b-1)->d.ι)->B:=fun x'=>QO l n w.1 (x',Qk (B:=B) b)
   have H4:(∑ x':(d.O (b-1)).ι,(W d (b-1)).Q3 x' q.1*fw x')=Zn d (b-1) fw q.1:=by
    rw[show Zn d (b-1) fw q.1=((factorial (b-1):VP)⁻¹)•∑ r:VJ (Fin (b-1)),V (C:=d) r (q.1∘r)•fw (q.1∘r) from W8 d (b-1) fw q.1];simp only[W,Xa,Xk];rw[X9,<-q7 (Equiv.inv (VJ (Fin (b-1))))]
    refine VR rfl fun r _=>?_
    let Ho:(d.O (b-1)).ι:=q.1∘r;rw[VS Ho]
    ·have Hb:Ho∘↑(r⁻¹)=q.1:=by funext t;change q.1 (r (r.symm t))=q.1 t;simp
     have Hi:V (C:=d) r⁻¹ q.1=V (C:=d) r (q.1∘r):=by
      have hm:=Jc (C:=d) r⁻¹ r (q.1∘r);rw[inv_mul_cancel,Wa] at hm;rw[show (q.1∘r)∘r.symm=q.1 from Hb] at hm
      have:=VV (·*V (C:=d) r (q.1∘r)) hm
      rw[XR,XO,Zb,XL] at this;exact this.symm
     simp only[jS];rw[Xc Hb,Hi,qs];simp only[VX];rfl
    ·intro x' _ H8
     rw[X1];· simp
     intro Hl;apply H8;funext t
     have:=X4 Hl (r t)
     change x' (r.symm (r t))=q.1 (r t) at this;rwa [XW] at this
    ·intro H7;exact (H7 (VQ _)).elim
   rw[H4]
   have H9:∀ σ:VJ (Fin (b-1)),QU (C:=d) σ fw=fw:=fun σ=>by
    funext x';rw[Jv];exact (Zp w).1 σ x' (Qk (B:=B) b)
   exact X4 (Wt d (b-1) fw H9) q.1
  refine ⟨⟨h,k⟩,?_⟩;apply VW;apply Jd l n;funext ⟨x,y⟩
  by_cases hy:Injective y
  ·
   let σ:VJ (Fin (b-1)):=ofBijective y (Finite.injective_iff_bijective.1 hy);have Hh:y=Qk (B:=B) b∘σ:=funext fun _=>rfl;have hL:=(Zp ((Wv φ ha hb vd e1 e0 m e).f n ⟨h,k⟩)).2 σ x (Qk (B:=B) b);have hR:=(Zp w).2 σ x (Qk (B:=B) b);rw[<-Hh] at hL hR;have H6:QO l n ((Wv φ ha hb vd e1 e0 m e).f n ⟨h,k⟩).1 (x,Qk (B:=B) b)=QO l n w.1 (x,Qk (B:=B) b):=(by rw[o ⟨h,k⟩ x,H0 (x,Ze (A:=B) (-(b-1:ℤ))),<-XO,H2,XR]);rw[H6,<-hR] at hL
   have:=VV (V (C:=Hd) σ y•·) hL
   simpa only [Xl,Zb (C:=Hd) σ y,Xu] using this
  ·
   have Hs:QO l n ((Wv φ ha hb vd e1 e0 m e).f n ⟨h,k⟩).1 (x,y)=0:=Jx (F:=fun y'=>QO l n ((Wv φ ha hb vd e1 e0 m e).f n ⟨h,k⟩).1 (x,y'))
     (fun r=>funext fun y'=>by
      rw[Jv]
      exact (Zp ((Wv φ ha hb vd e1 e0 m e).f n ⟨h,k⟩)).2 r x y')
     hy
   have Hr:QO l n w.1 (x,y)=0:=Jx (F:=fun y'=>QO l n w.1 (x,y'))
     (fun r=>funext fun y'=>by
      rw[Jv]
      exact (Zp w).2 r x y')
     hy
   rw[Hs,Hr]
lemma Un [VK B] {a b:ℕ} (ha:1<=a) (hb:2<=b) (h:ZL a b) (vd:ZK a b hb) (d:M1.Qu b→ₐ[VP] B) (m:∃ j:Fin (b+1),IsUnit (d (MvPolynomial.X j))):(U7 d ha hb vd).ZR:=by
 let u:=fun j=>d (Qe b j);obtain ⟨e1,e0,y,q⟩:=h B u m;let z:=Jj u e1 e0 y q;let w:=JL ha u e1 e0 y q;let fL:Qj (Zh (Qd a u) (b-1) (Q4 B (-(b-1:ℤ))) 1) (Zh (Q5 (A:=B) b) (b-1) (Q4 B (-(b-1:ℤ))) 1):=Ww (b-1) z.invMap (Q4 B (-(b-1:ℤ))) 1
 let fR:Qj (Zh (Qd a u) (b-1) (Qf (A:=B) ha u) (b-1))
          (Zh (Q5 (A:=B) b) (b-1) (QE (A:=B) b) (b-1)):=
  (Ww (b-1) z.invMap (QE (A:=B) b) (b-1)).comp
   (YZ (Qd a u) (b-1) (b-1) w.toMap)
 let c:Je (Q5 (A:=B) b) (Qd a u):=
  {toMap:=z.invMap,invMap:=z.toMap,leftH:=z.rightH,rightH:=z.leftH }
 have l:fL.ZR:=Zz (b-1) c (Q4 B (-(b-1:ℤ))) 1
 have k:fR.ZR:=Qj.isQis_comp
  (Zz (b-1) c (QE (A:=B) b) (b-1))
  (We (Qd a u) (b-1) (b-1) w)
 have g:(Wv d ha hb vd e1 e0 y q).ZR:=Qj.isQis_of_bijective _ (Ua d ha hb vd e1 e0 y q)
 have o:fR.comp (U7 d ha hb vd)=(Wv d ha hb vd e1 e0 y q).comp fL:=by
  apply Ym;intro n v;apply VW;apply Jd _ n
  have r:QO _ n ((fR.comp (U7 d ha hb vd)).f n v).1=((Q0.Qi (Q1 (b-1) z.invMap) ((QE (A:=B) b).O (b-1))).comp ((Q0.Q9 ((Qd a u).O (b-1)) (Q1 (b-1) w.toMap)).comp (Q0.Q9 ((Qd a u).O (b-1)) (Z2 d ha hb vd)))).QK (QO _ n v.1):=by
   rw[Q0.evalTot_comp,Q0.evalTot_comp]
   have h1:=Jk (Q0.Qi (Q1 (b-1) z.invMap) ((QE (A:=B) b).O (b-1))) n
    ((YZ (Qd a u) (b-1) (b-1) w.toMap).f n ((U7 d ha hb vd).f n v)).1
   have h2:=Jk (Q0.Q9 ((Qd a u).O (b-1)) (Q1 (b-1) w.toMap)) n
    ((U7 d ha hb vd).f n v).1
   have h3:=Jk (Q0.Q9 ((Qd a u).O (b-1)) (Z2 d ha hb vd)) n v.1;exact h1.trans (VV _ (h2.trans (VV _ h3)))
  have p:QO _ n (((Wv d ha hb vd e1 e0 y q).comp fL).f n v).1=((Q0.Q9 ((Q5 (A:=B) b).O (b-1)) ((Q1 (b-1) w.toMap).comp (Z2 d ha hb vd))).comp (Q0.Qi (Q1 (b-1) z.invMap) ((Q4 B (-(b-1:ℤ))).O 1))).QK
      (QO _ n v.1):=by
   rw[Q0.evalTot_comp];have h1:=Jk (Q0.Q9 ((Q5 (A:=B) b).O (b-1)) ((Q1 (b-1) w.toMap).comp (Z2 d ha hb vd))) n (fL.f n v).1;have h2:=Jk (Q0.Qi (Q1 (b-1) z.invMap) ((Q4 B (-(b-1:ℤ))).O 1)) n v.1;exact h1.trans (VV _ h2)
  rw[r,p]
  refine VV (fun F:Q0 _ _=>Q0.QK F (QO _ n v.1)) ?_
  calc (Q0.Qi (Q1 (b-1) z.invMap) _).comp
        ((Q0.Q9 _ (Q1 (b-1) w.toMap)).comp
         (Q0.Q9 _ (Z2 d ha hb vd)))
      = (Q0.Qi (Q1 (b-1) z.invMap) _).comp
        (Q0.Q9 _ ((Q1 (b-1) w.toMap).comp (Z2 d ha hb vd))):=by
          rw[<-Q0.homPost_comp]
    _=(Q0.Q9 _ ((Q1 (b-1) w.toMap).comp (Z2 d ha hb vd))).comp
        (Q0.Qi (Q1 (b-1) z.invMap) _):=(Q0.homPost_comm_homPre _ _).symm
 have e:(fR.comp (U7 d ha hb vd)).ZR:=(by rw[o];exact Qj.isQis_comp g l);exact Qj.isQis_of_comp_left e k
end Arrow4
end
end M4e
section
namespace M5a
open M1 M3 M4a M4c M42 M43 M4d M4e
section
open scoped Classical
lemma Z1.tot_isExact_of_rows {b:ℕ} (X:Z1 b) (g:∀ q:ℤ,X.RowExact q):X.tot.IsExact:=by
 intro n z hz
 have o:∀(r:ℕ) (hr:r<=b),∃ w:X.tot.obj (n-1),∀ p:Fin (b+1),b-r < p.val->(z-X.tot.d (n-1) n w) p=0:=by
  intro r
  induction r with
  | zero=>intro _;exact ⟨0,fun p hp=>by omega⟩
  | succ r ih=>
   intro hr;obtain ⟨w,hw⟩:=ih (by omega);let z':X.tot.obj n:=z-X.tot.d (n-1) n w;have hdz':X.tot.d n (n+1) z'=0:=(by change X.tot.d n (n+1) (z-X.tot.d (n-1) n w)=0;rw[qj,hz,X.tot.d_sq,q9]);let k:=b-r
   have Hc:1<=k:=by omega
   have Hb:k<=b:=by omega
   let pk:Fin (b+1):=⟨k,by omega⟩
   have H0:X.dh k (n-k) (k+1) (n-k) (z' pk)=0:=by
    by_cases H8:k=b
    ·have:=X.YI (k+1) (n-k) (by omega)
     exact XM _ _
    ·let c:Fin (b+1):=⟨k+1,by omega⟩;have j:X.tot.d n (n+1) z' c=0:=X4 hdz' c;rw[X.tot_d_apply rfl] at j;simp only[c,j9,X6 (by omega:0 < k+1)] at j;have h:z' c=0:=hw c (by simp[c,k])
     have H4:k+1-1=k:=by omega
     have t:X.dh (k+1-1) (n - ↑(k+1-1)) (k+1) (n+1 - ↑(k+1)) (z' ⟨k+1-1,by omega⟩)=X.dh k (n - ↑k) (k+1) (n+1 - ↑(k+1)) (z' pk):=by
      have H5:∀(m:ℕ) (hm:m < b+1) (Hd:m=k),X.dh m (n - ↑m) (k+1) (n+1 - ↑(k+1)) (z' ⟨m,hm⟩)=X.dh k (n - ↑k) (k+1) (n+1 - ↑(k+1)) (z' pk):=by rintro _ _ rfl;rfl
      exact H5 (k+1-1) (by omega) H4
     change ((-1:VP)^(k+1))•X.dv (k+1) (n - ↑(k+1)) (n+1 - ↑(k+1)) (z' c)+X.dh (k+1-1) (n - ↑(k+1-1)) (k+1) (n+1 - ↑(k+1)) (z' ⟨k+1-1,by omega⟩)=0 at j;rw[h,VZ,X8,XK,t] at j;have e:=VV (X.QJ (k+1) (show n+1 - ↑(k+1)=n - ↑k by omega)) j
     rwa [VZ,X.eqHomQ_dh] at e
   obtain ⟨u,hu⟩:=(g (n-k)).2 pk (by simp[pk];omega) (z' pk) H0
   let U:X.tot.obj (n-1):=fun p=>if hp:p.val=k-1 then hp ▸ X.QJ (k-1) (show n - ↑k=n-1 - ↑(k-1) by omega) u
    else 0
   refine ⟨w+U,fun p hp=>?_⟩;change z p-X.tot.d (n-1) n (w+U) p=0;rw[Xx,qF,<-sub_sub];change z' p-X.tot.d (n-1) n U p=0;rw[X.tot_d_apply (by omega)]
   by_cases H9:p.val=k
   ·have x:p=pk:=XS H9;subst x;rw[X6 (by simp[pk];omega)]
    have H1:U pk=0:=by simp[U,pk,X7 (by omega:k≠k-1)]
    have v:U ⟨pk.val-1,by omega⟩=X.QJ (k-1) (show n - ↑k=n-1 - ↑(k-1) by omega) u:=by simp[U,pk]
    rw[H1,VZ,X8,XK,v]
    change z' pk-X.dh (k-1) (n-1 - ↑(k-1)) k (n - ↑k)
      (X.QJ (k-1) (show n - ↑k=n-1 - ↑(k-1) by omega) u)=0
    rw[X.dh_eqHomQ,hu,q9]
   ·have Ha:b-r < p.val:=by omega
    have H2:z' p=0:=hw p Ha;rw[H2]
    have H7:U p=0:=by simp[U,X7 (by omega:p.val≠k-1)]
    rw[H7,VZ,X8,XK];split_ifs with hp_pos
    ·have v:U ⟨p.val-1,by omega⟩=0:=by
      simp[U,X7 (by omega:p.val-1≠k-1)]
     rw[v,VZ,q9]
    ·simp
 obtain ⟨w,hw⟩:=o b zG;refine ⟨w,?_⟩;let z':X.tot.obj n:=z-X.tot.d (n-1) n w;have a:∀ p:Fin (b+1),0 < p.val->z' p=0:=fun p hp=>hw p (by omega);have hdz':X.tot.d n (n+1) z'=0:=(by change X.tot.d n (n+1) (z-X.tot.d (n-1) n w)=0;rw[qj,hz,X.tot.d_sq,q9]);let p0:Fin (b+1):=⟨0,zi b⟩
 have s:z' p0=0:=by
  have H6:X.dh 0 (n - ↑(0:ℕ)) 1 (n - ↑(0:ℕ)) (z' p0)=0:=by
   by_cases He:b=0
   ·have:=X.YI 1 (n - ↑(0:ℕ)) (by omega);exact XM _ _
   ·let p1:Fin (b+1):=⟨1,by omega⟩;have y:X.tot.d n (n+1) z' p1=0:=X4 hdz' p1;rw[X.tot_d_apply rfl] at y;simp only[p1,j9,X6 (by omega:0 < 1)] at y;rw[a p1 (by simp[p1]),VZ,X8,XK] at y;have e:=VV (X.QJ 1 (show n+1 - ↑(1:ℕ)=n - ↑(0:ℕ) by omega)) y
    rwa [VZ,X.eqHomQ_dh] at e
  have l:X.dh 0 n 1 n (X.QJ 0 (by omega:n - ↑(0:ℕ)=n) (z' p0))=0:=by
   rw[X.dh_eqHomQ]
   have:=VV (X.QJ 1 (by omega:n - ↑(0:ℕ)=n)) H6
   rwa [VZ,X.eqHomQ_dh] at this
  have h0:=(g n).1 _ l
  have:=VV (X.QJ 0 (by omega:n=n - ↑(0:ℕ))) h0
  rwa [X.eqHomQ_trans,X.eqHomQ_refl,VZ] at this
 have f:z'=0:=funext fun p=>by
  by_cases hp:p.val=0
  ·exact (XS hp:p=p0) ▸ s
  ·exact a p (qV hp)
 exact (sub_eq_zero.1 f).symm
structure Z5 (b:ℕ) where
 Qa:Q7 (M1.Qu b)
 wt:Qa.ι->ℤ
 Yj:∀ c a,Qy b (Qa.mat c a)=(2:VP)^(wt c-wt a)•Qa.mat c a
structure Zv {b:ℕ} (C D:Z5 b) where
 Qb:Q0 C.Qa D.Qa
 Jy:∀ c a,Qy b (Qb.Q3 c a)=(2:VP)^(D.wt c-C.wt a)•Qb.Q3 c a
lemma Up {b:ℕ} {P Q:M1.Qu b} {z q:ℤ} (hP:Qy b P=(2:VP)^z•P) (hQ:Qy b Q=(2:VP)^q•Q):Qy b (P*Q)=(2:VP)^(z+q)•(P*Q):=by rw[XI,hP,hQ,smul_mul_smul_comm,<-zpow_add₀ (by norm_num:(2:VP)≠0)]
def Z5.shiftWt {b:ℕ} (C:Z5 b) (s:ℤ):Z5 b where
 Qa:=C.Qa
 wt i:=C.wt i+s
 Yj c a:=by
  have h:C.wt c+s-(C.wt a+s)=C.wt c-C.wt a:=by omega
  rw[h];exact C.Yj c a
def Z5.tensor {b:ℕ} (C D:Z5 b):Z5 b where
 Qa:=C.Qa.tensor D.Qa
 wt p:=C.wt p.1+D.wt p.2
 Yj q p:=by
  simp only[Q7.tensor,Xx]
  have h1:Qy b (if q.2=p.2 then C.Qa.mat q.1 p.1 else 0)=(2:VP)^(C.wt q.1+D.wt q.2-(C.wt p.1+D.wt p.2))•(if q.2=p.2 then C.Qa.mat q.1 p.1 else 0):=by
   split_ifs with h
   ·rw[h,show C.wt q.1+D.wt p.2-(C.wt p.1+D.wt p.2)=C.wt q.1-C.wt p.1 by omega];exact C.Yj q.1 p.1
   ·simp
  have h2:Qy b (if q.1=p.1 then Q8 (C.Qa.deg p.1)•D.Qa.mat q.2 p.2 else 0)=(2:VP)^(C.wt q.1+D.wt q.2-(C.wt p.1+D.wt p.2))•(if q.1=p.1 then Q8 (C.Qa.deg p.1)•D.Qa.mat q.2 p.2 else 0):=by
   split_ifs with h
   ·rw[h,Xg,D.Yj,smul_comm,show C.wt p.1+D.wt q.2-(C.wt p.1+D.wt p.2)=D.wt q.2-D.wt p.2 by omega]
   ·simp
  rw[h1,h2,<-ql]
def Z5.O {b:ℕ} (C:Z5 b) (r:ℕ):Z5 b where
 Qa:=C.Qa.O r
 wt x:=∑ t:Fin r,C.wt (x t)
 Yj y x:=by
  simp only[Q7.O,XC,Xa]
  refine VR rfl fun p _=>?_
  split_ifs with hagree
  ·rw[Xg,C.Yj,smul_comm];congr 2
   have q:(∑ t:Fin r,C.wt (y t))-(∑ t:Fin r,C.wt (x t))=C.wt (y p)-C.wt (x p):=by
    rw[<-Xy,VS p]
    ·intro t _ w;rw[hagree t w,q9]
    ·intro z;exact (z (VQ _)).elim
   rw[q]
  ·simp
def Z5.hom {b:ℕ} (C D:Z5 b):Z5 b where
 Qa:=C.Qa.hom D.Qa
 wt q:=D.wt q.2-C.wt q.1
 Yj q p:=by
  simp only[Q7.hom,qj]
  have h1:Qy b (if q.1=p.1 then D.Qa.mat q.2 p.2 else 0)=(2:VP)^(D.wt q.2-C.wt q.1-(D.wt p.2-C.wt p.1))•(if q.1=p.1 then D.Qa.mat q.2 p.2 else 0):=by
   split_ifs with h
   ·rw[h,show D.wt q.2-C.wt p.1-(D.wt p.2-C.wt p.1)=D.wt q.2-D.wt p.2 by omega];exact D.Yj q.2 p.2
   ·simp
  have h2:Qy b (if q.2=p.2 then Q8 (D.Qa.deg p.2-C.Qa.deg p.1)•C.Qa.mat p.1 q.1 else 0)=(2:VP)^(D.wt q.2-C.wt q.1-(D.wt p.2-C.wt p.1))•(if q.2=p.2 then Q8 (D.Qa.deg p.2-C.Qa.deg p.1)•C.Qa.mat p.1 q.1 else 0):=by
   split_ifs with h
   ·rw[h,Xg,C.Yj,smul_comm,show D.wt p.2-C.wt q.1-(D.wt p.2-C.wt p.1)=C.wt p.1-C.wt q.1 by omega]
   ·simp
  rw[h1,h2,<-smul_sub]
def Zv.id {b:ℕ} (C:Z5 b):Zv C C where
 Qb:=Q0.id C.Qa
 Jy c a:=by
  simp only[Q0.id];split_ifs with h
  ·subst h;simp
  ·simp
def Zv.comp {b:ℕ} {C D E:Z5 b} (g:Zv D E) (f:Zv C D):Zv C E where
 Qb:=g.Qb.comp f.Qb
 Jy c a:=by
  simp only[Q0.comp,XC,Xa]
  refine VR rfl fun x _=>?_
  rw[Up (g.Jy c x) (f.Jy x a)];congr 2;omega
def Zv.shiftWt {b:ℕ} {C D:Z5 b} (f:Zv C D) (s:ℤ):Zv (C.shiftWt s) (D.shiftWt s) where
 Qb:=f.Qb
 Jy c a:=by
  have h:D.wt c+s-(C.wt a+s)=D.wt c-C.wt a:=by omega
  change Qy b (f.Qb.Q3 c a)=(2:VP)^(D.wt c+s-(C.wt a+s))•f.Qb.Q3 c a;rw[h];exact f.Jy c a
def Zv.W {b:ℕ} (C:Z5 b) (r:ℕ):Zv (C.O r) (C.O r) where
 Qb:=M4a.W C.Qa r
 Jy y x:=by
  simp only[M4a.W,Xg,XC];rw[smul_comm];congr 1;rw[Xa]
  refine VR rfl fun z _=>?_
  split_ifs with hσ
  ·have q:(C.O r).wt y=(C.O r).wt x:=by
    simp only[Z5.O,<-hσ];exact (q7 z (fun t=>C.wt (y t))).symm
   rw[q,q9,zpow_zero,Xu,AlgEquiv.commutes]
  ·simp
def Zv.O {b:ℕ} {C D:Z5 b} (r:ℕ) (f:Zv C D):Zv (C.O r) (D.O r) where
 Qb:=Q1 r f.Qb
 Jy y x:=by
  simp only[Q1,Z5.O,map_prod]
  have q:∀(S:Finset (Fin r)),(∏ k∈S,Qy b (f.Qb.Q3 (y k) (x k)))=(2:VP)^(∑ k∈S,(D.wt (y k)-C.wt (x k)))•∏ k∈S,f.Qb.Q3 (y k) (x k):=by
   intro S
   induction S using cons_induction with
   | empty=>simp
   | cons a S ha ih=>
    rw[qu,qu,XH,ih,f.Jy,smul_mul_smul_comm,<-zpow_add₀ (by norm_num:(2:VP)≠0)]
  rw[q univ,Xy]
def Zv.Q9 {b:ℕ} (S:Z5 b) {w z:Z5 b} (g:Zv w z):Zv (S.hom w) (S.hom z) where
 Qb:=Q0.Q9 S.Qa g.Qb
 Jy q p:=by
  simp only[Q0.Q9,Z5.hom];split_ifs with h
  ·rw[h,g.Jy,show z.wt q.2-S.wt p.1-(w.wt p.2-S.wt p.1)=z.wt q.2-w.wt p.2 by omega]
  ·simp
def Zv.Qi {b:ℕ} {w z:Z5 b} (f:Zv w z) (D:Z5 b):Zv (z.hom D) (w.hom D) where
 Qb:=Q0.Qi f.Qb D.Qa
 Jy q p:=by
  simp only[Q0.Qi,Z5.hom];split_ifs with h
  ·rw[h,f.Jy,show D.wt p.2-w.wt q.1-(D.wt p.2-z.wt p.1)=z.wt p.1-w.wt q.1 by omega]
  ·simp
def Zv.Qc {b:ℕ} (S:Z5 b) (z:ℕ) (D:Z5 b) (q:ℕ):Zv ((S.O z).hom (D.O q)) ((S.O z).hom (D.O q)):=(Zv.Q9 (S.O z) (Zv.W D q)).comp
  (Zv.Qi (Zv.W S z) (D.O q))
abbrev Z5.J2 {b:ℕ} (C:Z5 b) (n:ℤ):Qn b:=W6 (fun i:Zo C.Qa n=>QB b (C.wt i.1))
lemma Zv.eval_smul_poly {b:ℕ} {C D:Z5 b} (f:Zv C D) (n:ℤ) (r:M1.Qu b) (v:Zo C.Qa n->M1.Qu b):f.Qb.eval n (r•v)=r•f.Qb.eval n v:=by
 funext c;change (∑ a:Zo C.Qa n,f.Qb.Q3 c.1 a.1*(r*v a))=r*∑ a:Zo C.Qa n,f.Qb.Q3 c.1 a.1*v a
 rw[Xd];refine VR rfl fun a _=>by ring
lemma Zv.eval_comm_τ {b:ℕ} {C D:Z5 b} (f:Zv C D) (n:ℤ) (v:Zo C.Qa n->M1.Qu b):f.Qb.eval n ((C.J2 n).τ v)=(D.J2 n).τ (f.Qb.eval n v):=by
 funext c;change (∑ a:Zo C.Qa n,f.Qb.Q3 c.1 a.1*((2:VP)^(-C.wt a.1)•Qy b (v a)))=(2:VP)^(-D.wt c.1)•Qy b (∑ a:Zo C.Qa n,f.Qb.Q3 c.1 a.1*v a);rw[XC,Xa]
 refine VR rfl fun a _=>?_
 rw[XI,f.Jy c.1 a.1,qs,qw,Xl,<-zpow_add₀ (by norm_num:(2:VP)≠0)];congr 2;omega
def ZF {b:ℕ} (C:Z5 b) (p:Zv C C) (hp:p.Qb.comp p.Qb=p.Qb) (n:ℤ):Qn b where
 carrier:=K8 C.Qa p.Qb n
 Yn:=inferInstance
 Vr:=
  {smul:=fun r v=>⟨r•v.1,by
    change p.Qb.eval n (r•v.1)=r•v.1
    rw[p.eval_smul_poly n r v.1,v.2]⟩
   one_smul:=fun v=>VW (Xu _ _)
   mul_smul:=fun r s v=>VW (mul_smul _ _ _)
   smul_zero:=fun r=>VW (X8 _)
   smul_add:=fun r j z=>VW (ql _ _ _)
   add_smul:=fun r s v=>VW (qY _ _ _)
   zero_smul:=fun v=>VW (j4 _ _) }
 Vs:=inferInstance
 Vh:=
  {smul_assoc:=fun c r v=>VW (smul_assoc c r v.1) }
 τ:=
  {toFun:=fun v=>⟨(C.J2 n).τ v.1,by
    change p.Qb.eval n ((C.J2 n).τ v.1)=(C.J2 n).τ v.1
    rw[p.eval_comm_τ n v.1,v.2]⟩
   invFun:=fun v=>⟨(C.J2 n).τ.symm v.1,by
    change p.Qb.eval n ((C.J2 n).τ.symm v.1)=(C.J2 n).τ.symm v.1;apply (C.J2 n).τ.injective;have a:(C.J2 n).τ ((C.J2 n).τ.symm v.1)=v.1:=(C.J2 n).τ.apply_symm_apply v.1
    rw[<-p.eval_comm_τ n ((C.J2 n).τ.symm v.1),a,v.2]⟩
   map_add':=fun j z=>VW (Xx _ _ _)
   map_smul':=fun c v=>VW (Xg _ _ _)
   left_inv:=fun v=>VW (j3 _ _)
   right_inv:=fun v=>VW (Xz _ _) }
 τ_smul:=fun r v=>VW ((C.J2 n).τ_smul r v.1)
 Wb:=fun v=>by
  obtain ⟨S,c,y,d⟩:=(C.J2 n).Wb v.1;let c':ℤ->(Zo C.Qa n->M1.Qu b):=fun k=>c k
  have q:∀ w,p.Qb.eval n (p.Qb.eval n w)=p.Qb.eval n w:=fun w=>by
   rw[<-Q0.eval_comp,hp]
  refine ⟨S,fun k=>⟨p.Qb.eval n (c' k),q (c' k)⟩,?_,?_⟩
  ·apply VW;rw[jr];change v.1=∑ k∈S,p.Qb.eval n (c' k);have h1:(∑ k∈S,p.Qb.eval n (c' k))=p.Qb.eval n (∑ k∈S,c' k):=(XC (p.Qb.eval n) c' S).symm;have hsum':v.1=∑ k∈S,c' k:=y;rw[h1,<-hsum',v.2]
  ·intro k hk;apply VW;change (C.J2 n).τ (p.Qb.eval n (c' k))=(2:VP)^k•p.Qb.eval n (c' k);have heig':(C.J2 n).τ (c' k)=(2:VP)^k•c' k:=d k hk;rw[<-p.eval_comm_τ n (c' k),heig',<-algebraMap_smul (M1.Qu b),Xg,algebraMap_smul]
def ZF.incl {b:ℕ} (C:Z5 b) (p:Zv C C) (hp:p.Qb.comp p.Qb=p.Qb) (n:ℤ):Q6 (ZF C p hp n) (C.J2 n) where
 QM:=
  {toFun:=fun v=>v.1
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl }
 comm_τ _:=rfl
def ZF.proj {b:ℕ} (C:Z5 b) (p:Zv C C) (hp:p.Qb.comp p.Qb=p.Qb) (n:ℤ):Q6 (C.J2 n) (ZF C p hp n) where
 QM:=
  {toFun:=fun v=>⟨p.Qb.eval n v,by
    let w:Zo C.Qa n->M1.Qu b:=v;change p.Qb.eval n (p.Qb.eval n w)=p.Qb.eval n w
    rw[<-Q0.eval_comp,hp]⟩
   map_add':=fun z q=>VW (Xx _ z q)
   map_smul':=fun r v=>VW (p.eval_smul_poly n r v) }
 comm_τ v:=VW (p.eval_comm_τ n v)
lemma ZF.proj_incl {b:ℕ} (C:Z5 b) (p:Zv C C) (hp:p.Qb.comp p.Qb=p.Qb) (n:ℤ) (v:(ZF C p hp n).carrier):(ZF.proj C p hp n).QM ((ZF.incl C p hp n).QM v)=v:=VW v.2
def ZH {b:ℕ} (C:Z5 b) (p:Zv C C) (hp:p.Qb.comp p.Qb=p.Qb):Qh b where
 obj n:=ZF C p hp n
 d i j:=
  {QM:=
    {toFun:=fun v=>(QA C.Qa p.Qb).d i j v
     map_add':=fun z q=>Xx _ z q
     map_smul':=fun r v=>by
      apply VW;funext c;change (∑ a:Zo C.Qa i,C.Qa.mat c.1 a.1*(r*v.1 a))=r*∑ a:Zo C.Qa i,C.Qa.mat c.1 a.1*v.1 a;rw[Xd]
      exact VR rfl fun a _=>by ring }
   comm_τ:=fun v=>by
    apply VW;funext c;change (∑ a:Zo C.Qa i,C.Qa.mat c.1 a.1*((2:VP)^(-C.wt a.1)•Qy b (v.1 a)))=(2:VP)^(-C.wt c.1)•Qy b (∑ a:Zo C.Qa i,C.Qa.mat c.1 a.1*v.1 a);rw[XC,Xa]
    refine VR rfl fun a _=>?_
    rw[XI,C.Yj c.1 a.1,qs,qw,Xl,<-zpow_add₀ (by norm_num:(2:VP)≠0)]
    congr 2;omega }
 shape i j h v:=by have hs:=(QA C.Qa p.Qb).shape i j h;exact VV (fun f=>f v) hs
 d_sq i j k v:=(QA C.Qa p.Qb).d_sq i j k v
def Wn {b:ℕ} {C D:Z5 b} {pC:Zv C C} {pD:Zv D D} (a:pC.Qb.comp pC.Qb=pC.Qb) (y:pD.Qb.comp pD.Qb=pD.Qb) (f:Zv C D) (q:pD.Qb.comp f.Qb=f.Qb.comp pC.Qb):QD (ZH C pC a) (ZH D pD y) where
 f n:=
  {QM:=
    {toFun:=fun v=>(ZI f.Qb q).f n v
     map_add':=fun w z=>Xx _ w z
     map_smul':=fun r v=>VW (f.eval_smul_poly n r v.1) }
   comm_τ:=fun v=>VW (f.eval_comm_τ n v.1) }
 comm i j v:=(ZI f.Qb q).comm i j v
lemma Kx {b:ℕ} {M N:Qn b} (i:Q6 M N) (r:Q6 N M) (w:∀ m,r.QM (i.QM m)=m) (hN:JI N):JI M:=by
 have q:∀(I:Finset (Fin (b+1))) (x:W0 (QQ I M)),Zc (Zl I r) (Zc (Zl I i) x)=x:=fun I x=>by
  apply VW;change (Zl I r).QM ((Zl I i).QM x.1)=x.1;refine induction_on (fun m s=>?_) x.1;rw[ZN,ZN,w]
 constructor
 ·intro x hx;have z:Zg N 0 (fun I=>Zc (Zl I.1 i) (x I))=0:=(by funext J;rw[<-ZV i 0 x J,hx,qr,VZ];rfl);have h0:=hN.1 _ z;funext I;rw[<-q I.1 (x I),X4 h0 I,qr,VZ];rfl
 ·intro p x hx;have z:Zg N (p+1) (fun I=>Zc (Zl I.1 i) (x I))=0:=(by funext K;rw[<-ZV i (p+1) x K,hx,qr,VZ];rfl);obtain ⟨y,hy⟩:=hN.2 p _ z;refine ⟨fun I=>Zc (Zl I.1 r) (y I),?_⟩;funext J;rw[<-ZV r p y J,hy];exact q J.1 (x J)
lemma YE {b:ℕ} {M N:Qn b} (i:Q6 M N) (r:Q6 N M) (j:∀ m,r.QM (i.QM m)=m) (hN:Injective (ZY N)):Injective (ZY M):=by
 intro z q v;have w:Zc i z=Zc i q:=(by apply hN;funext I;rw[<-Jw i z I,<-Jw i q I,v]);apply VW
 calc z.1=r.QM (i.QM z.1):=(j z.1).symm
   _=r.QM (i.QM q.1):=VV r.QM (VV Subtype.val w)
   _=q.1:=j q.1
lemma KG {b:ℕ} {M N:Qn b} (i:Q6 M N) (r:Q6 N M) (q:∀ m,r.QM (i.QM m)=m) (hN:∀ x,Zg N 0 x=0->∃ y,ZY N y=x):∀ x,Zg M 0 x=0->∃ y,ZY M y=x:=by
 intro x hx;have z:Zg N 0 (fun I=>Zc (Zl I.1 i) (x I))=0:=(by funext J;rw[<-ZV i 0 x J,hx,qr,VZ];rfl);obtain ⟨y,hy⟩:=hN _ z;refine ⟨Zc r y,?_⟩;funext I;rw[<-Jw r y I,hy];apply VW;change (Zl I.1 r).QM ((Zl I.1 i).QM (x I).1)=(x I).1;refine induction_on (fun m s=>?_) (x I).1;rw[ZN,ZN,q]
lemma WV {b:ℕ} (C:Z5 b) (p:Zv C C) (hp:p.Qb.comp p.Qb=p.Qb) (q:ℤ) (z:∀ i:Zo C.Qa q,-(b:ℤ)<=C.wt i.1/\C.wt i.1<=-1):JI ((ZH C p hp).obj q):=Kx (ZF.incl C p hp q) (ZF.proj C p hp q)
  (ZF.proj_incl C p hp q)
  (UK _ fun i=>Kw (z i).1 (z i).2)
lemma Kj {b:ℕ} (C:Z5 b) (p:Zv C C) (hp:p.Qb.comp p.Qb=p.Qb) (q:ℤ):Injective (ZY ((ZH C p hp).obj q)):=YE (ZF.incl C p hp q) (ZF.proj C p hp q)
  (ZF.proj_incl C p hp q)
  (U3 _ fun i=>WG (C.wt i.1))
lemma Ki {b:ℕ} (hb:1<=b) (C:Z5 b) (p:Zv C C) (hp:p.Qb.comp p.Qb=p.Qb) (q:ℤ):∀ x,Zg ((ZH C p hp).obj q) 0 x=0->∃ y,ZY ((ZH C p hp).obj q) y=x:=KG (ZF.incl C p hp q) (ZF.proj C p hp q)
  (ZF.proj_incl C p hp q)
  (UZ _ fun i=>KF hb (C.wt i.1))
def _root_.M1.Q6.id {b:ℕ} (M:Qn b):Q6 M M where
 QM:=LinearMap.id
 comm_τ _:=rfl
def _root_.M1.Q6.zero {b:ℕ} (M N:Qn b):Q6 M N where
 QM:=0
 comm_τ _:=by simp
def _root_.M1.Q6.comp {b:ℕ} {M N P:Qn b} (g:Q6 N P) (f:Q6 M N):Q6 M P where
 QM:=g.QM.comp f.QM
 comm_τ x:=by simp only[ja,f.comm_τ,g.comm_τ]
lemma Q6.comp_apply {b:ℕ} {M N P:Qn b} (g:Q6 N P) (f:Q6 M N) (x:M.carrier):(g.comp f).QM x=g.QM (f.QM x):=rfl
def Q2 {b:ℕ} {M N:Qn b} (h:M=N):Q6 M N:=h ▸ Q6.id M
lemma QC {b:ℕ} (M:Qn b) (x:M.carrier):(Q2 (rfl:M=M)).QM x=x:=rfl
lemma Qv {b:ℕ} {M N P:Qn b} (h1:M=N) (h2:N=P) (x:M.carrier):(Q2 h2).QM ((Q2 h1).QM x)=(Q2 (h1.trans h2)).QM x:=by subst h1;subst h2;rfl
def JA (b:ℕ):Qn b where
 carrier:=PUnit
 Yn:=inferInstance
 Vr:=inferInstance
 Vs:=inferInstance
 Vh:=inferInstance
 τ:=LinearEquiv.refl VP PUnit
 τ_smul _ _:=rfl
 Wb _:=⟨∅,fun _=>PUnit.unit,rfl,fun _ h=>(zY _ h).elim⟩
instance zeroWeight_subsingleton (b:ℕ):Subsingleton (JA b).carrier:=
 inferInstanceAs (Subsingleton PUnit)
def Qs {b:ℕ} {M N:Qn b} (f:Q6 M N):Qn b:=
 let K:VL (M1.Qu b) N.carrier:=range f.QM;have j:∀ y∈K,N.τ y∈K:=(by rintro _ ⟨m,rfl⟩;exact ⟨M.τ m,f.comm_τ m⟩);have z:∀ y∈K,N.τ.symm y∈K:=(by rintro _ ⟨m,rfl⟩;refine ⟨M.τ.symm m,?_⟩;apply N.τ.injective;rw[Xz,<-f.comm_τ,Xz]);let Kc:VL VP N.carrier:=K.restrictScalars VP;let d:(N.carrier⧸K)→ₗ[VP] (N.carrier⧸K):=Submodule.mapQ Kc Kc N.τ.toLinearMap (fun y hy=>j y hy);let w:(N.carrier⧸K)→ₗ[VP] (N.carrier⧸K):=Submodule.mapQ Kc Kc N.τ.symm.toLinearMap (fun y hy=>z y hy)
 {carrier:=N.carrier⧸K
  Yn:=inferInstance
  Vr:=inferInstance
  Vs:=inferInstance
  Vh:=inferInstance
  τ:=LinearEquiv.ofLinearMap d w
   (qK fun q=>Quotient.inductionOn' q fun y=>by
    change Submodule.Quotient.mk (N.τ (N.τ.symm y))=Submodule.Quotient.mk y
    rw[Xz])
   (qK fun q=>Quotient.inductionOn' q fun y=>by
    change Submodule.Quotient.mk (N.τ.symm (N.τ y))=Submodule.Quotient.mk y
    rw[j3])
  τ_smul:=fun r q=>Quotient.inductionOn' q fun y=>by
   change Submodule.Quotient.mk (N.τ (r•y))=Qy b r•Submodule.Quotient.mk (N.τ y);rw[N.τ_smul];rfl
  Wb:=fun q=>Quotient.inductionOn' q fun y=>by
   obtain ⟨S,c,v,a⟩:=N.Wb y;refine ⟨S,fun k=>Submodule.Quotient.mk (c k),?_,?_⟩
   ·conv_lhs=>rw[v]
    exact XC (Submodule.mkQ K) c S
   ·intro k hk;change Submodule.Quotient.mk (N.τ (c k))=(2:VP)^k•Submodule.Quotient.mk (c k)
    rw[a k hk];rfl }
def Qs.mk {b:ℕ} {M N:Qn b} (f:Q6 M N):Q6 N (Qs f) where
 QM:=Submodule.mkQ (range f.QM)
 comm_τ _:=rfl
def Qs.desc {b:ℕ} {M N P:Qn b} (f:Q6 M N) (g:Q6 N P) (z:∀ m,g.QM (f.QM m)=0):Q6 (Qs f) P where
 QM:=Submodule.liftQ (range f.QM) g.QM (by
  rintro _ ⟨m,rfl⟩;exact LinearMap.mem_ker.2 (z m))
 comm_τ q:=Quotient.inductionOn' q fun y=>g.comm_τ y
def J4 {b:ℕ} {M N:Qn b} (f:Q6 M N):Qn b:=
 let K:VL (M1.Qu b) M.carrier:=ker f.QM
 {carrier:=K
  Yn:=inferInstance
  Vr:=inferInstance
  Vs:=inferInstance
  Vh:=inferInstance
  τ:=
   {toFun:=fun x=>⟨M.τ x.1,by
     change f.QM (M.τ x.1)=0
     rw[f.comm_τ,LinearMap.mem_ker.1 x.2,VZ]⟩
    invFun:=fun x=>⟨M.τ.symm x.1,by
     change f.QM (M.τ.symm x.1)=0;apply N.τ.injective
     rw[VZ,<-f.comm_τ,Xz,LinearMap.mem_ker.1 x.2]⟩
    map_add':=fun _ _=>VW (Xx _ _ _)
    map_smul':=fun _ _=>VW (Xg _ _ _)
    left_inv:=fun _=>VW (j3 _ _)
    right_inv:=fun _=>VW (Xz _ _) }
  τ_smul:=fun r x=>VW (M.τ_smul r x.1)
  Wb:=fun x=>by
   obtain ⟨S,c,v,z⟩:=M.Wb x.1
   have w:∀ k∈S,f.QM (c k)=0:=by
    intro k hk;let l:List ℤ:=(S.erase k).toList
    have e:k∉l:=by simp[l]
    have q:=WF M.τ.toLinearMap N.τ.toLinearMap (f.QM.restrictScalars VP) f.comm_τ k l x.1;have a:f.QM x.1=0:=LinearMap.mem_ker.1 x.2;change f.QM (Zd M.τ.toLinearMap k l x.1)=Zd N.τ.toLinearMap k l (f.QM x.1) at q;rw[a,VZ] at q
    have y:Zd M.τ.toLinearMap k l x.1=c k:=by
     rw[v,XC,VS k]
     ·exact Wd _ k l e (z k hk)
     ·intro j hj g;exact WQ _ k j l (by simp[l,hj,g]) (z j hj)
     ·intro d;exact (d hk).elim
    rwa [y] at q
   refine ⟨S,fun k=>if hk:k∈S then ⟨c k,w k hk⟩ else 0,?_,?_⟩
   ·apply VW;rw[jr]
    conv_lhs=>rw[v]
    exact VR rfl fun k hk=>by rw[X6 hk]
   ·intro k hk;apply VW;simp only[X6 hk]
    exact z k hk }
def J4.incl {b:ℕ} {M N:Qn b} (f:Q6 M N):Q6 (J4 f) M where
 QM:=(ker f.QM).subtype
 comm_τ _:=rfl
def J4.lift {b:ℕ} {P M N:Qn b} (f:Q6 M N) (g:Q6 P M) (q:∀ p,f.QM (g.QM p)=0):Q6 P (J4 f) where
 QM:=
  {toFun:=fun p=>⟨g.QM p,LinearMap.mem_ker.2 (q p)⟩
   map_add':=fun _ _=>VW (Xx _ _ _)
   map_smul':=fun _ _=>VW (Xg _ _ _) }
 comm_τ p:=VW (g.comm_τ p)
def Kf {b:ℕ} (X:Qh b) (i:ℤ):Qn b:=if i<=0 then X.obj i
 else if i=1 then Qs (X.d (-1) 0)
 else JA b
lemma ZB {b:ℕ} (X:Qh b) {i:ℤ} (h:i<=0):Kf X i=X.obj i:=Xc h
lemma UE {b:ℕ} (X:Qh b):Kf X 1=Qs (X.d (-1) 0):=by simp only[Kf,show ¬(1:ℤ)<=0 by omega,↓reduceIte]
lemma ZJ {b:ℕ} (X:Qh b) {i:ℤ} (h:i=1):Kf X i=Qs (X.d (-1) 0):=by subst h;exact UE X
lemma Jh {b:ℕ} (X:Qh b) {i:ℤ} (h:i=0):Kf X i=X.obj 0:=by subst h;exact ZB X (le_refl 0)
lemma Vl {b:ℕ} (X:Qh b) {i:ℤ} (h:1 < i):Kf X i=JA b:=by simp only[Kf,X1 (by omega:¬i<=0),X1 (by omega:i≠1)]
def Za {b:ℕ} (X:Qh b):Qh b where
 obj:=Kf X
 d i j:=if h1:i<=0 then if h2:j<=0 then (Q2 (ZB X h2).symm).comp ((X.d i j).comp (Q2 (ZB X h1)))
   else if h3:i=0/\j=1 then (Q2 (ZJ X h3.2).symm).comp
     ((Qs.mk (X.d (-1) 0)).comp (Q2 (Jh X h3.1)))
   else Q6.zero _ _
  else Q6.zero _ _
 shape i j h x:=by
  by_cases h1:i<=0
  ·by_cases h2:j<=0
   ·rw[X6 h1,X6 h2,Q6.comp_apply,Q6.comp_apply,X.shape i j h,VZ]
   ·by_cases h3:i=0/\j=1
    ·omega
    ·rw[X6 h1,X7 h2,X7 h3];rfl
  ·rw[X7 h1];rfl
 d_sq i j k x:=by
  by_cases h1:i<=0
  ·by_cases h2:j<=0
   ·by_cases h3:k<=0
    ·simp only[X6 h1,X6 h2,X6 h3,Q6.comp_apply,Qv,QC,X.d_sq,VZ]
    ·by_cases q:j=0/\k=1
     ·rcases q with ⟨rfl,rfl⟩;simp only[X6 h1,X6 (le_refl (0:ℤ)),X7 h3,and_self,↓reduceDIte,Q6.comp_apply,Qv,QC]
      by_cases hi:i=-1
      ·subst hi;have h0:(Qs.mk (X.d (-1) 0)).QM ((X.d (-1) 0).QM ((Q2 (ZB X h1)).QM x))=0:=(qQ _).2 ⟨_,rfl⟩;rw[h0,VZ]
      ·rw[X.shape i 0 (by omega),VZ,VZ]
     ·simp only[X6 h1,X6 h2,X7 h3,X7 q];rfl
   ·simp only[X7 h2];rfl
  ·simp only[X7 h1];exact VZ _
lemma Qg {b:ℕ} (X:Qh b) {i:ℤ} (h:i<=0):(Za X).obj i=X.obj i:=ZB X h
lemma ZT {b:ℕ} (X:Qh b):(Za X).obj 1=Qs (X.d (-1) 0):=UE X
lemma YD {b:ℕ} (X:Qh b) {i:ℤ} (h:1 < i):(Za X).obj i=JA b:=Vl X h
lemma W1 {b:ℕ} (X:Qh b) {i j:ℤ} (h1:i<=0) (h2:j<=0):(Za X).d i j=(Q2 (Qg X h2).symm).comp ((X.d i j).comp (Q2 (Qg X h1))):=by change (if q:i<=0 then if h2':j<=0 then (Q2 (ZB X h2').symm).comp ((X.d i j).comp (Q2 (ZB X q))) else if h3':i=0/\j=1 then (Q2 (ZJ X h3'.2).symm).comp ((Qs.mk (X.d (-1) 0)).comp (Q2 (Jh X h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X6 h1,X6 h2];rfl
lemma Y1 {b:ℕ} (X:Qh b):(Za X).d 0 1=(Q2 (ZT X).symm).comp ((Qs.mk (X.d (-1) 0)).comp (Q2 (Qg X (le_refl 0)))):=by change (if q:(0:ℤ)<=0 then if h2':(1:ℤ)<=0 then (Q2 (ZB X h2').symm).comp ((X.d 0 1).comp (Q2 (ZB X q))) else if h3':(0:ℤ)=0/\(1:ℤ)=1 then (Q2 (ZJ X h3'.2).symm).comp ((Qs.mk (X.d (-1) 0)).comp (Q2 (Jh X h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X6 (le_refl (0:ℤ)),X7 (by omega),X6 (⟨rfl,rfl⟩:(0:ℤ)=0/\(1:ℤ)=1)];rfl
def YL {b:ℕ} {X Y:Qh b} (y:QD X Y):QD (Za X) (Za Y) where
 f i:=if h1:i<=0 then (Q2 (Qg Y h1).symm).comp ((y.f i).comp (Q2 (Qg X h1)))
  else if h2:i=1 then
   let v:Q6 (Qs (X.d (-1) 0)) (Qs (Y.d (-1) 0)):=Qs.desc (X.d (-1) 0) ((Qs.mk (Y.d (-1) 0)).comp (y.f 0))
     (fun m=>by
      change Submodule.Quotient.mk ((y.f 0).QM ((X.d (-1) 0).QM m))=0;rw[y.comm (-1) 0 m]
      exact (qQ _).2 ⟨(y.f (-1)).QM m,rfl⟩)
   (Q2 (ZJ Y h2).symm).comp (v.comp (Q2 (ZJ X h2)))
  else Q6.zero _ _
 comm i j x:=by
  by_cases h1:i<=0
  ·by_cases h2:j<=0
   ·rw[X6 h1,X6 h2,W1 X h1 h2,W1 Y h1 h2];simp only[Q6.comp_apply,Qv,QC,y.comm]
   ·by_cases h3:i=0/\j=1
    ·rcases h3 with ⟨rfl,rfl⟩;simp only[X6 h1,↓reduceDIte,Y1 X,Y1 Y,Q6.comp_apply,Qv,QC];rfl
    ·have w:(Za X).d i j=Q6.zero _ _:=by
      change (if q:i<=0 then if h2':j<=0 then (Q2 (ZB X h2').symm).comp ((X.d i j).comp (Q2 (ZB X q))) else if h3':i=0/\j=1 then (Q2 (ZJ X h3'.2).symm).comp ((Qs.mk (X.d (-1) 0)).comp (Q2 (Jh X h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X6 h1,X7 h2,X7 h3];rfl
     have z:(Za Y).d i j=Q6.zero _ _:=(by change (if q:i<=0 then if h2':j<=0 then (Q2 (ZB Y h2').symm).comp ((Y.d i j).comp (Q2 (ZB Y q))) else if h3':i=0/\j=1 then (Q2 (ZJ Y h3'.2).symm).comp ((Qs.mk (Y.d (-1) 0)).comp (Q2 (Jh Y h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X6 h1,X7 h2,X7 h3];rfl);rw[w,z];exact VZ _
  ·have w:(Za X).d i j=Q6.zero _ _:=by
    change (if q:i<=0 then if h2':j<=0 then (Q2 (ZB X h2').symm).comp ((X.d i j).comp (Q2 (ZB X q))) else if h3':i=0/\j=1 then (Q2 (ZJ X h3'.2).symm).comp ((Qs.mk (X.d (-1) 0)).comp (Q2 (Jh X h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X7 h1];rfl
   have z:(Za Y).d i j=Q6.zero _ _:=(by change (if q:i<=0 then if h2':j<=0 then (Q2 (ZB Y h2').symm).comp ((Y.d i j).comp (Q2 (ZB Y q))) else if h3':i=0/\j=1 then (Q2 (ZJ Y h3'.2).symm).comp ((Qs.mk (Y.d (-1) 0)).comp (Q2 (Jh Y h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X7 h1];rfl);rw[w,z];exact VZ _
lemma Vd {b:ℕ} {X Y:Qh b} (z:QD X Y) {i:ℤ} (h1:i<=0):(YL z).f i=(Q2 (Qg Y h1).symm).comp ((z.f i).comp (Q2 (Qg X h1))):=by change (if q:i<=0 then (Q2 (Qg Y q).symm).comp ((z.f i).comp (Q2 (Qg X q))) else if h2':i=1 then _ else Q6.zero _ _)=_;rw[X6 h1]
def Kr {b:ℕ} (Z:Qh b) (i:ℤ):Qn b:=if i < 0 then Z.obj i
 else if i=0 then J4 (Z.d 0 1)
 else JA b
lemma ZZ {b:ℕ} (Z:Qh b) {i:ℤ} (h:i < 0):Kr Z i=Z.obj i:=Xc h
lemma Ue {b:ℕ} (Z:Qh b):Kr Z 0=J4 (Z.d 0 1):=by simp only[Kr,qM,↓reduceIte]
lemma JB {b:ℕ} (Z:Qh b) {i:ℤ} (h:i=0):Kr Z i=J4 (Z.d 0 1):=by subst h;exact Ue Z
lemma Jt {b:ℕ} (Z:Qh b) {i:ℤ} (h:i=-1):Kr Z i=Z.obj (-1):=by subst h;exact ZZ Z (by omega)
def JK {b:ℕ} (Z:Qh b):Qh b where
 obj:=Kr Z
 d i j:=if h1:i < 0 then if h2:j < 0 then (Q2 (ZZ Z h2).symm).comp ((Z.d i j).comp (Q2 (ZZ Z h1)))
   else if h3:i=-1/\j=0 then (Q2 (JB Z h3.2).symm).comp
     ((J4.lift (Z.d 0 1) (Z.d (-1) 0) (fun m=>Z.d_sq (-1) 0 1 m)).comp (Q2 (Jt Z h3.1)))
   else Q6.zero _ _
  else Q6.zero _ _
 shape i j h x:=by
  by_cases h1:i < 0
  ·by_cases h2:j < 0
   ·rw[X6 h1,X6 h2,Q6.comp_apply,Q6.comp_apply,Z.shape i j h,VZ]
   ·by_cases h3:i=-1/\j=0
    ·omega
    ·rw[X6 h1,X7 h2,X7 h3];rfl
  ·rw[X7 h1];rfl
 d_sq i j k x:=by
  by_cases h1:i < 0
  ·by_cases h2:j < 0
   ·by_cases h3:k < 0
    ·simp only[X6 h1,X6 h2,X6 h3,Q6.comp_apply,Qv,QC,Z.d_sq,VZ]
    ·by_cases q:j=-1/\k=0
     ·rcases q with ⟨rfl,rfl⟩
      simp only[X6 h1,X6 (show (-1:ℤ) < 0 by omega),X7 h3,and_self,↓reduceDIte,
       Q6.comp_apply,Qv,QC]
      have h0:(J4.lift (Z.d 0 1) (Z.d (-1) 0) (fun m=>Z.d_sq (-1) 0 1 m)).QM ((Z.d i (-1)).QM ((Q2 (ZZ Z h1)).QM x))=0:=VW (Z.d_sq i (-1) 0 _);rw[h0,VZ]
     ·simp only[X6 h1,X6 h2,X7 h3,X7 q];rfl
   ·simp only[X7 h2];rfl
  ·simp only[X7 h1];exact VZ _
lemma Zi {b:ℕ} (Z:Qh b) {i:ℤ} (h:i < 0):(JK Z).obj i=Z.obj i:=ZZ Z h
lemma Yi {b:ℕ} (Z:Qh b):(JK Z).obj 0=J4 (Z.d 0 1):=Ue Z
lemma KT {b:ℕ} (Z:Qh b) {i:ℤ} (h:i=0):(JK Z).obj i=J4 (Z.d 0 1):=JB Z h
lemma Kk {b:ℕ} (Z:Qh b) {i j:ℤ} (h1:i < 0) (h2:j < 0):(JK Z).d i j=(Q2 (Zi Z h2).symm).comp ((Z.d i j).comp (Q2 (Zi Z h1))):=by change (if q:i < 0 then if h2':j < 0 then (Q2 (ZZ Z h2').symm).comp ((Z.d i j).comp (Q2 (ZZ Z q))) else if h3':i=-1/\j=0 then (Q2 (JB Z h3'.2).symm).comp ((J4.lift (Z.d 0 1) (Z.d (-1) 0) (fun m=>Z.d_sq (-1) 0 1 m)).comp (Q2 (Jt Z h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X6 h1,X6 h2];rfl
lemma KU {b:ℕ} (Z:Qh b):(JK Z).d (-1) 0=(Q2 (Yi Z).symm).comp ((J4.lift (Z.d 0 1) (Z.d (-1) 0) (fun m=>Z.d_sq (-1) 0 1 m)).comp (Q2 (Zi Z (show (-1:ℤ) < 0 by omega)))):=by
 change (if q:(-1:ℤ) < 0 then if h2':(0:ℤ) < 0 then (Q2 (ZZ Z h2').symm).comp ((Z.d (-1) 0).comp (Q2 (ZZ Z q))) else if h3':(-1:ℤ)=-1/\(0:ℤ)=0 then (Q2 (JB Z h3'.2).symm).comp ((J4.lift (Z.d 0 1) (Z.d (-1) 0) (fun m=>Z.d_sq (-1) 0 1 m)).comp (Q2 (Jt Z h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_
 rw[X6 (show (-1:ℤ) < 0 by omega),X7 (qM 0),
  X6 (⟨rfl,rfl⟩:(-1:ℤ)=-1/\(0:ℤ)=0)];rfl
def Yq {b:ℕ} {X Z:Qh b} (v:QD X Z) (y:Subsingleton (X.obj 1).carrier):QD X (JK Z) where
 f i:=if h1:i < 0 then (Q2 (Zi Z h1).symm).comp (v.f i)
  else if h2:i=0 then (Q2 (KT Z h2).symm).comp
    (J4.lift (Z.d 0 1) (v.f 0) (fun m=>by
     rw[<-v.comm 0 1 m,XM ((X.d 0 1).QM m) 0,VZ])
     |>.comp (Q2 (VV X.obj h2)))
  else Q6.zero _ _
 comm i j x:=by
  by_cases h1:i < 0
  ·by_cases h2:j < 0
   ·rw[X6 h1,X6 h2,Kk Z h1 h2];simp only[Q6.comp_apply,Qv,QC,v.comm]
   ·by_cases z:j=0
    ·subst z
     by_cases hi:i=-1
     ·subst hi;simp only[X6 h1,X7 h2,↓reduceDIte,KU Z,Q6.comp_apply,Qv,QC];congr 1;exact VW (v.comm (-1) 0 x)
     ·have q:(JK Z).d i 0=Q6.zero _ _:=by
       change (if w:i < 0 then if h2':(0:ℤ) < 0 then (Q2 (ZZ Z h2').symm).comp ((Z.d i 0).comp (Q2 (ZZ Z w))) else if h3':i=-1/\(0:ℤ)=0 then (Q2 (JB Z h3'.2).symm).comp ((J4.lift (Z.d 0 1) (Z.d (-1) 0) (fun m=>Z.d_sq (-1) 0 1 m)).comp (Q2 (Jt Z h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X6 h1,X7 h2,X7 (by omega)];rfl
      rw[q,X.shape i 0 (by omega) x,VZ];rfl
    ·have q:(JK Z).d i j=Q6.zero _ _:=by
      change (if w:i < 0 then if h2':j < 0 then (Q2 (ZZ Z h2').symm).comp ((Z.d i j).comp (Q2 (ZZ Z w))) else if h3':i=-1/\j=0 then (Q2 (JB Z h3'.2).symm).comp ((J4.lift (Z.d 0 1) (Z.d (-1) 0) (fun m=>Z.d_sq (-1) 0 1 m)).comp (Q2 (Jt Z h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X6 h1,X7 h2,X7 (by omega)];rfl
     rw[X7 h2,X7 z,q];rfl
  ·have q:(JK Z).d i j=Q6.zero _ _:=by
    change (if w:i < 0 then if h2':j < 0 then (Q2 (ZZ Z h2').symm).comp ((Z.d i j).comp (Q2 (ZZ Z w))) else if h3':i=-1/\j=0 then (Q2 (JB Z h3'.2).symm).comp ((J4.lift (Z.d 0 1) (Z.d (-1) 0) (fun m=>Z.d_sq (-1) 0 1 m)).comp (Q2 (Jt Z h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X7 h1];rfl
   by_cases hj:j < 0
   ·rw[q,X.shape i j (by omega) x,VZ];rfl
   ·by_cases z:j=0
    ·subst z;rw[q,X.shape i 0 (by omega) x,VZ];rfl
    ·rw[X7 hj,X7 z,q];rfl
lemma UU {b:ℕ} {X Z:Qh b} (q:QD X Z) (z:Subsingleton (X.obj 1).carrier) {i:ℤ} (h1:i < 0):(Yq q z).f i=(Q2 (Zi Z h1).symm).comp (q.f i):=by change (if w:i < 0 then (Q2 (Zi Z w).symm).comp (q.f i) else if h2':i=0 then _ else Q6.zero _ _)=_;rw[X6 h1]
def Jq {R:Type*} [VO R] (S:VM R) (M N:Type*) [AddCommGroup M][Module R M][AddCommGroup N][Module R N]:VG S (M×N)≃ₗ[R] (VG S M×VG S N):=
 let QM:VG S (M×N)→ₗ[R] (VG S M×VG S N):=(map S (fst R M N)).prod (map S (snd R M N));let j:(VG S M×VG S N)→ₗ[R] VG S (M×N):=(map S (LinearMap.inl R M N)).coprod (map S (LinearMap.inr R M N))
 LinearEquiv.ofLinearMap QM j
  (qK fun ⟨x,y⟩=>by
   refine induction_on (fun m w=>?_) x;refine induction_on (fun n q=>?_) y;apply Xr
   ·change map S (fst R M N)
      (map S (LinearMap.inl R M N) (mk m w)+map S (LinearMap.inr R M N) (mk n q))=mk m w
    rw[Xx,VU,VU,VU,VU];simp only[z5,z4,jI,Xh,Xo]
   ·change map S (snd R M N)
      (map S (LinearMap.inl R M N) (mk m w)+map S (LinearMap.inr R M N) (mk n q))=mk n q
    rw[Xx,VU,VU,VU,VU]
    simp only[z5,z4,jH,Xh,XK])
  (qK fun z=>by
   refine induction_on (fun p s=>?_) z
   change map S (LinearMap.inl R M N)
     (map S (fst R M N) (mk p s)) +
    map S (LinearMap.inr R M N)
     (map S (snd R M N) (mk p s))=mk p s
   rw[VU,VU,VU,VU,XB,Xw];refine ⟨1,?_⟩;simp only[Xu,XG,qH,jI,jH,z5,z4]
   apply Xr <;> simp[mul_smul])
abbrev Qp {b:ℕ} (S:VM (M1.Qu b)) (X:Qh b):Zt where
 obj i:=VG S (X.obj i).carrier
 add i:=inferInstance
 mod i:=inferInstance
 d i j:=(map S (X.d i j).QM).restrictScalars VP
 shape i j h:=qK fun x=>induction_on (fun m s=>by
  change map S (X.d i j).QM (mk m s)=0
  rw[VU,X.shape i j h m];exact Xh s) x
 d_sq i j k x:=induction_on (fun m s=>by
  change map S (X.d j k).QM
   (map S (X.d i j).QM (mk m s))=0
  rw[VU,VU,X.d_sq i j k m];exact Xh s) x
def Qq {b:ℕ} (S:VM (M1.Qu b)) {X Y:Qh b} (q:QD X Y):Qj (Qp S X) (Qp S Y) where
 f i:=(map S (q.f i).QM).restrictScalars VP
 comm i j x:=induction_on (fun m s=>by
  change map S (q.f j).QM (map S (X.d i j).QM (mk m s))=map S (Y.d i j).QM (map S (q.f i).QM (mk m s))
  rw[VU,VU,VU,VU,q.comm]) x
lemma Qr {b:ℕ} (S:VM (M1.Qu b))
  {M N P:Qn b} (g:Q6 N P) (f:Q6 M N) (x:VG S M.carrier):
  map S (g.comp f).QM x=map S g.QM (map S f.QM x):=by
 refine induction_on (fun m s=>?_) x;rw[VU,VU,VU];rfl
lemma Ka {b:ℕ} (S:VM (M1.Qu b)) (X:Qh b) {i j:ℤ} (h:i=j) (m:(X.obj i).carrier) (s:S):(Qp S X).JM h (mk m s)=mk ((Q2 (VV X.obj h)).QM m) s:=by subst h;rfl
lemma J0 {b:ℕ} (I:Finset (Fin (b+1))) {X Y:Qh b} (a:QD X Y) (k:∀(P:Ideal (M1.Qu b)) [P.IsPrime],Disjoint (powers (Qm I):Set (M1.Qu b)) (P:Set (M1.Qu b))->(Qq P.primeCompl a).ZR):(Ys I a).toCplxCHom.ZR:=by
  suffices hS:(Qq (powers (Qm I)) a).ZR by
    exact ⟨fun i y hy=>hS.1 i y hy,fun i x hx t=>hS.2 i x hx t⟩
  rw[Qj.isQis_iff_cone_isExact]
  intro i
  let R:=M1.Qu b
  have e:∀(S:VM R) {M:Type} [AddCommGroup M][Module R M] (m:M) (s:S),mk (-m) s=-mk m s:=fun S _ _ _ m s=>by
    rw[eq_neg_iff_add_eq_zero,XB,smul_neg,neg_add_cancel,Xh]
  let v:((X.obj (i+1)).carrier×(Y.obj i).carrier)→ₗ[R] ((X.obj (i+1+1)).carrier×(Y.obj (i+1)).carrier):=
    { toFun:=fun p=>(-(X.d (i+1) (i+1+1)).QM p.1,(a.f (i+1)).QM p.1+(Y.d i (i+1)).QM p.2)
      map_add':=fun p q=>Xr
        (by change -(X.d _ _).QM (p.1+q.1)=-(X.d _ _).QM p.1+-(X.d _ _).QM q.1
            rw[Xx,neg_add])
        (by change (a.f _).QM (p.1+q.1)+(Y.d _ _).QM (p.2+q.2) =
              ((a.f _).QM p.1+(Y.d _ _).QM p.2)+((a.f _).QM q.1+(Y.d _ _).QM q.2)
            rw[Xx,Xx];abel)
      map_smul':=fun r p=>Xr
        (by change -(X.d _ _).QM (r•p.1)=r•-(X.d _ _).QM p.1
            rw[Xg,smul_neg])
        (by change (a.f _).QM (r•p.1)+(Y.d _ _).QM (r•p.2) =
              r•((a.f _).QM p.1+(Y.d _ _).QM p.2)
            rw[Xg,Xg,ql]) }
  have c:i-1+1=i:=by omega
  let j:Q6 (X.obj (i-1+1)) (X.obj i):=Q2 (VV X.obj c)
  let eL:((X.obj (i-1+1)).carrier×(Y.obj (i-1)).carrier)→ₗ[R] ((X.obj (i+1)).carrier×(Y.obj i).carrier):=
    { toFun:=fun p=>(-(X.d (i-1+1) (i+1)).QM p.1,(a.f i).QM (j.QM p.1)+(Y.d (i-1) i).QM p.2)
      map_add':=fun p q=>Xr
        (by change -(X.d _ _).QM (p.1+q.1)=-(X.d _ _).QM p.1+-(X.d _ _).QM q.1
            rw[Xx,neg_add])
        (by change (a.f i).QM (j.QM (p.1+q.1))+(Y.d _ _).QM (p.2+q.2) =
              ((a.f i).QM (j.QM p.1)+(Y.d _ _).QM p.2) +
              ((a.f i).QM (j.QM q.1)+(Y.d _ _).QM q.2)
            rw[Xx,Xx,Xx];abel)
      map_smul':=fun r p=>Xr
        (by change -(X.d _ _).QM (r•p.1)=r•-(X.d _ _).QM p.1
            rw[Xg,smul_neg])
        (by change (a.f i).QM (j.QM (r•p.1))+(Y.d _ _).QM (r•p.2) =
              r•((a.f i).QM (j.QM p.1)+(Y.d _ _).QM p.2)
            rw[Xg,Xg,Xg,ql]) }
  have h:∀(S:VM R) (w:VG S ((X.obj (i-1+1)).carrier×(Y.obj (i-1)).carrier)),Jq S _ _ (map S eL w)=(Qq S a).cone.d (i-1) i (Jq S _ _ w):=by
    intro S w
    refine induction_on (fun p s=>?_) w
    rw[VU]
    change (map S (fst R _ _) (mk (eL p) s),map S (snd R _ _) (mk (eL p) s))=(Qq S a).cone.d (i-1) i
        (map S (fst R _ _) (mk p s),map S (snd R _ _) (mk p s))
    rw[(Qq S a).cone_d_apply c]
    simp only[VU,jI,jH]
    apply Xr
    · change mk (-(X.d (i-1+1) (i+1)).QM p.1) s=-map S (X.d (i-1+1) (i+1)).QM (mk p.1 s)
      rw[VU,e]
    · change mk ((a.f i).QM (j.QM p.1)+(Y.d (i-1) i).QM p.2) s=map S (a.f i).QM ((Qp S X).JM c (mk p.1 s))+map S (Y.d (i-1) i).QM (mk p.2 s)
      rw[Ka,VU,VU,XB,Xw]
      exact ⟨1,by simp only[Xu,XG,mul_smul,ql];rfl⟩
  have g:∀(S:VM R) (z:VG S ((X.obj (i+1)).carrier×(Y.obj i).carrier)),Jq S _ _ (map S v z)=(Qq S a).cone.d i (i+1) (Jq S _ _ z):=by
    intro S z
    refine induction_on (fun p s=>?_) z
    rw[VU]
    change (map S (fst R _ _) (mk (v p) s),map S (snd R _ _) (mk (v p) s))=(Qq S a).cone.d i (i+1)
        (map S (fst R _ _) (mk p s),map S (snd R _ _) (mk p s))
    rw[(Qq S a).cone_d_apply rfl]
    simp only[VU,jI,jH]
    apply Xr
    · change mk (-(X.d (i+1) (i+1+1)).QM p.1) s=-map S (X.d (i+1) (i+1+1)).QM (mk p.1 s)
      rw[VU,e]
    · change mk ((a.f (i+1)).QM p.1+(Y.d i (i+1)).QM p.2) s=map S (a.f (i+1)).QM (mk p.1 s)+map S (Y.d i (i+1)).QM (mk p.2 s)
      rw[VU,VU,XB,Xw]
      exact ⟨1,by simp[mul_smul,ql]⟩
  have l:=KC (powers (Qm I)) eL v (fun P _ o z hz=>by
    have H0:(Qq P.primeCompl a).cone.IsExact:=(Qj.isQis_iff_cone_isExact (Qq P.primeCompl a)).1 (k P o)
    have n:(Qq P.primeCompl a).cone.d i (i+1) (Jq P.primeCompl _ _ z)=0:=by
      rw[<-g P.primeCompl z,hz,VZ]
    obtain ⟨w',u⟩:=H0 i (Jq P.primeCompl _ _ z) n
    refine ⟨(Jq P.primeCompl _ _).symm w',(Jq P.primeCompl _ _).injective ?_⟩
    rw[h P.primeCompl,Xz,u])
  intro z hz
  have n:map (powers (Qm I)) v ((Jq (powers (Qm I)) _ _).symm z)=0:=by
    apply (Jq (powers (Qm I)) _ _).injective
    rw[g,Xz,VZ,hz]
  obtain ⟨w,hw⟩:=l _ n
  refine ⟨Jq (powers (Qm I)) _ _ w,?_⟩
  rw[<-h,hw,Xz]
lemma W9 {b:ℕ} (S:VM (M1.Qu b)) (X:Qh b) (n:ℤ) (hn:0<=n):(Qp S (Za X)).V9 n:=by
 intro z hz
 by_cases h0:n=0
 ·subst h0;refine induction_on (fun x s=>?_) z hz;intro c;have hdz':map S ((Za X).d 0 1).QM (mk x s)=0:=c;rw[VU,<-Xh s,Xw] at hdz';obtain ⟨t,ht⟩:=hdz';simp only[XG,X8,<-Xg] at ht
  have j:((Za X).d 0 1).QM ((t.1*s.1)•x)=0:=by rwa [mul_smul]
  rw[Y1 X,Q6.comp_apply,Q6.comp_apply] at j
  have y:(Qs.mk (X.d (-1) 0)).QM ((Q2 (Qg X (le_refl 0))).QM ((t.1*s.1)•x))=0:=by
   have:=VV (Q2 (ZT X)).QM j
   rw[Qv,QC,VZ] at this;exact this
  obtain ⟨w,hw⟩:=(qQ _).1 y;let w':((Za X).obj (-1)).carrier:=(Q2 (Qg X (show (-1:ℤ)<=0 by omega)).symm).QM w;refine ⟨mk w' (t*s*s),?_⟩;change map S ((Za X).d (-1) 0).QM (mk w' (t*s*s))=mk x s;rw[VU,Xw];refine ⟨1,?_⟩;simp only[Xu,XG,qH]
  have hd_w':((Za X).d (-1) 0).QM w'=(t.1*s.1)•x:=by
   rw[W1 X (show (-1:ℤ)<=0 by omega) (le_refl 0),
    Q6.comp_apply,Q6.comp_apply]
   dsimp only[w'];rw[Qv,QC,hw,Qv,QC]
  rw[hd_w',<-mul_smul];congr 1;ring
 ·by_cases h1:n=1
  ·subst h1;refine induction_on (fun q s=>?_) z;let q':(Qs (X.d (-1) 0)).carrier:=(Q2 (ZT X)).QM q;have hq:q=(Q2 (ZT X).symm).QM q':=(by dsimp only[q'];rw[Qv,QC]);obtain ⟨x,hx⟩:=zl (range (X.d (-1) 0).QM) q';let x':((Za X).obj (1-1)).carrier:=(Q2 (Qg X (le_refl (0:ℤ))).symm).QM x;refine ⟨mk x' s,?_⟩;change map S ((Za X).d (1-1) 1).QM (mk x' s)=mk q s;rw[VU];have hd_x':((Za X).d (1-1) 1).QM x'=q:=(by have e:((Za X).d (1-1) 1).QM x'=((Za X).d 0 1).QM x':=rfl;rw[e,Y1 X,Q6.comp_apply,Q6.comp_apply];dsimp only[x'];rw[Qv,QC];change (Q2 (ZT X).symm).QM (Submodule.Quotient.mk x)=q;rw[hx,<-hq]);rw[hd_x']
  ·have a:1 < n:=by omega
   have f:Subsingleton ((Za X).obj n).carrier:=(by have v:(Za X).obj n=JA b:=YD X a;rw[v];infer_instance);refine ⟨0,?_⟩;rw[VZ];refine induction_on (fun m s=>?_) z;rw[XM m 0,Xh]
lemma ZS {b:ℕ} (S:VM (M1.Qu b))
  {X Y:Qh b} (o:QD X Y)
  (H4:∀ n < 0,ZP (Qq S o) n):
  (Qq S (YL o)).ZR:=by
 rw[Ko];intro n
 by_cases hn:n < 0
 ·have h1:n-1<=0:=by omega
  have h2:n<=0:=by omega
  have h3:n+1<=0:=by omega
  have hq:=H4 n hn;let H6:=map S (Q2 (Qg X h1)).QM;let H5:=map S (Q2 (Qg X h1).symm).QM;let e:=map S (Q2 (Qg X h2)).QM;let c:=map S (Q2 (Qg X h2).symm).QM;let H0:=map S (Q2 (Qg Y h1)).QM;let t:=map S (Q2 (Qg Y h1).symm).QM;let l:=map S (Q2 (Qg Y h2)).QM;let r:=map S (Q2 (Qg Y h2).symm).QM;let u:=map S (Q2 (Qg Y h3)).QM;let H1:=map S (Q2 (Qg X h3)).QM;have q:∀ {M N:Qn b} (h:M=N) (v:VG S M.carrier),map S (Q2 h.symm).QM (map S (Q2 h).QM v)=v:=(by intro M N h v;subst h;refine induction_on (fun m s=>?_) v;rw[VU,VU];rfl);have a:∀ x,(Qp S (Za X)).d n (n+1) x=map S (Q2 (Qg X h3).symm).QM ((Qp S X).d n (n+1) (e x)):=(by intro x;change map S ((Za X).d n (n+1)).QM x=_;rw[W1 X h2 h3,Qr,Qr];rfl);have k:∀ w,(Qp S (Za X)).d (n-1) n w=c ((Qp S X).d (n-1) n (H6 w)):=(by intro w;change map S ((Za X).d (n-1) n).QM w=_;rw[W1 X h1 h2,Qr,Qr];rfl);have g:∀ y,(Qp S (Za Y)).d n (n+1) y=map S (Q2 (Qg Y h3).symm).QM ((Qp S Y).d n (n+1) (l y)):=(by intro y;change map S ((Za Y).d n (n+1)).QM y=_;rw[W1 Y h2 h3,Qr,Qr];rfl);have j:∀ z,(Qp S (Za Y)).d (n-1) n z=r ((Qp S Y).d (n-1) n (H0 z)):=(by intro z;change map S ((Za Y).d (n-1) n).QM z=_;rw[W1 Y h1 h2,Qr,Qr];rfl);have p:∀ x,(Qq S (YL o)).f n x=r ((Qq S o).f n (e x)):=(by intro x;change map S ((YL o).f n).QM x=_;rw[Vd o h2,Qr,Qr];rfl);constructor
  ·intro y hy;rw[g] at hy;have hy':(Qp S Y).d n (n+1) (l y)=0:=(by have h1':=VV u hy;have h0':u 0=0:=VZ u;rw[q (Qg Y h3).symm,h0'] at h1';exact h1');obtain ⟨x,hx,z,hz⟩:=hq.1 (l y) hy';refine ⟨c x,?_,t z,?_⟩
   ·change (Qp S (Za X)).d n (n+1) (c x)=0;rw[a,q (Qg X h2).symm,hx,VZ]
   ·change (Qp S (Za Y)).d (n-1) n (t z)=y-(Qq S (YL o)).f n (c x);rw[j,p,q (Qg Y h1).symm,q (Qg X h2).symm,hz,qj,q (Qg Y h2)]
  ·intro x hx ⟨z,hz⟩;rw[a] at hx;have hx':(Qp S X).d n (n+1) (e x)=0:=(by have h1':=VV H1 hx;have h0':H1 0=0:=VZ H1;rw[q (Qg X h3).symm,h0'] at h1';exact h1');rw[j,p] at hz
   have hz':(Qp S Y).d (n-1) n (H0 z)=(Qq S o).f n (e x):=by
    have:=VV l hz;rwa [q (Qg Y h2).symm,q (Qg Y h2).symm] at this
   obtain ⟨w,hw⟩:=hq.2 (e x) hx' ⟨H0 z,hz'⟩;refine ⟨H5 w,?_⟩;rw[k,q (Qg X h1).symm,hw,q (Qg X h2)]
 ·have H2:0<=n:=by omega
  constructor
  ·intro y hy;obtain ⟨z,hz⟩:=W9 S Y n H2 y hy;exact ⟨0,VZ _,z,by rw[VZ,jT,hz]⟩
  ·intro x hx _;exact W9 S X n H2 x hx
lemma JS {b:ℕ} (S:VM (M1.Qu b))
  {X Z:Qh b} (c:QD X Z) (a:Subsingleton (X.obj 1).carrier)
  (n:ℤ) (hn:n < 0) (hq:ZP (Qq S c) n):
  ZP (Qq S (Yq c a)) n:=by
 have h1:n-1 < 0:=by omega
 let p:=map S (Q2 (Zi Z h1)).QM;let k:=map S (Q2 (Zi Z h1).symm).QM;let o:=map S (Q2 (Zi Z hn)).QM;let g:=map S (Q2 (Zi Z hn).symm).QM;have q:∀ {M N:Qn b} (h:M=N) (v:VG S M.carrier),map S (Q2 h.symm).QM (map S (Q2 h).QM v)=v:=(by intro M N h v;subst h;refine induction_on (fun m s=>?_) v;rw[VU,VU];rfl);have w:∀ z,(Qp S (JK Z)).d (n-1) n z=g ((Qp S Z).d (n-1) n (p z)):=(by intro z;change map S ((JK Z).d (n-1) n).QM z=_;rw[Kk Z h1 hn,Qr,Qr];rfl);have e:∀ x,(Qq S (Yq c a)).f n x=g ((Qq S c).f n x):=(by intro x;change map S ((Yq c a).f n).QM x=_;rw[UU c a hn,Qr];rfl)
 have j:∀ y:(Qp S (JK Z)).obj n,(Qp S (JK Z)).d n (n+1) y=0->(Qp S Z).d n (n+1) (o y)=0:=by
  intro y hy
  by_cases r:n=-1
  ·subst r;let l:=map S (J4.incl (Z.d 0 1)).QM;have h0:map S ((JK Z).d (-1) 0).QM y=0:=hy;rw[KU Z,Qr,Qr] at h0;have h1':=VV (map S (Q2 (Yi Z)).QM) h0;rw[q (Yi Z).symm,VZ] at h1';have h2':=VV l h1';rw[VZ,<-Qr] at h2';exact h2'
  ·have h3:n+1 < 0:=by omega
   have h0:map S ((JK Z).d n (n+1)).QM y=0:=hy;rw[Kk Z hn h3,Qr,Qr] at h0;have h1':=VV (map S (Q2 (Zi Z h3)).QM) h0
   rwa [q (Zi Z h3).symm,VZ] at h1'
 constructor
 ·intro y hy;obtain ⟨x,hx,z,hz⟩:=hq.1 (o y) (j y hy);refine ⟨x,hx,k z,?_⟩;change (Qp S (JK Z)).d (n-1) n (k z)=y-(Qq S (Yq c a)).f n x;rw[w,e,q (Zi Z h1).symm,hz,qj,q (Zi Z hn)]
 ·intro x hx ⟨z,hz⟩;rw[w,e] at hz
  have hz':(Qp S Z).d (n-1) n (p z)=(Qq S c).f n x:=by
   have:=VV o hz;rwa [q (Zi Z hn).symm,q (Zi Z hn).symm] at this
  exact hq.2 x hx ⟨p z,hz'⟩
def Q7.map {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (q:A→ₐ[VP] B) (C:Q7 A):Q7 B where
 ι:=C.ι
 fin:=C.fin
 dec:=C.dec
 deg:=C.deg
 mat c a:=q (C.mat c a)
 shape c a h:=by rw[C.shape c a h,VZ]
 d_sq c a:=by
  have h:=VV q (C.d_sq c a)
  simpa only [XC,XI,VZ] using h
def Q0.map {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (q:A→ₐ[VP] B) {C D:Q7 A} (f:Q0 C D):Q0 (C.map q) (D.map q) where
 Q3 c a:=q (f.Q3 c a)
 QW c a h:=by rw[f.QW c a h,VZ]
 comm c a:=by have h:=VV q (f.comm c a);simp only[XC,XI] at h;exact h
lemma Q0.map_comp {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (q:A→ₐ[VP] B) {C D E:Q7 A} (g:Q0 D E) (f:Q0 C D):(g.comp f).map q=(g.map q).comp (f.map q):=by apply Q0.ext;intro c a;change q (∑ x:D.ι,g.Q3 c x*f.Q3 x a)=∑ x:D.ι,q (g.Q3 c x)*q (f.Q3 x a);simp only[XC,XI]
def JZ {b:ℕ} (S:VM (M1.Qu b)) (C:Z5 b) (p:Zv C C) (hp:p.Qb.comp p.Qb=p.Qb):let q:M1.Qu b→ₐ[VP] VI S:=IsScalarTower.toAlgHom VP (M1.Qu b) (VI S)
  Qj (Qp S (ZH C p hp))
       (QA (C.Qa.map q) (p.Qb.map q)):=by
 intro q
 let l:∀(n:ℤ) (v:K8 C.Qa p.Qb n) (s:S),K8 (C.Qa.map q) (p.Qb.map q) n:=fun n v s=>⟨fun c=>Localization.mk (v.1 c) s,by
   funext c;change (∑ a:Zo C.Qa n,q (p.Qb.Q3 c.1 a.1)*Localization.mk (v.1 a) s)=Localization.mk (v.1 c) s
   have m:∀ a:Zo C.Qa n,q (p.Qb.Q3 c.1 a.1)*Localization.mk (v.1 a) s=Localization.mk (p.Qb.Q3 c.1 a.1*v.1 a) s:=fun a=>by
    change Localization.mk (p.Qb.Q3 c.1 a.1) 1*Localization.mk (v.1 a) s=_;rw[jh,XR]
   simp_rw[m]
   have z:∀(T:Finset (Zo C.Qa n)) (g:Zo C.Qa n->M1.Qu b),∑ a∈T,Localization.mk (g a) s=Localization.mk (∑ a∈T,g a) s:=by
    intro T g
    induction T using cons_induction with
    | empty=>simp[jC]
    | cons a T ha ih=>
     rw[XH,XH,ih,ji,qb,qa];exact ⟨1,by simp;ring⟩
   rw[z]
   exact VV (fun r=>Localization.mk r s) (X4 v.2 c)⟩
 let o:∀ n:ℤ,VG S ((ZH C p hp).obj n).carrier->K8 (C.Qa.map q) (p.Qb.map q) n:=fun n x=>Quotient.liftOn' x (fun u=>l n u.1 u.2) (by
   rintro ⟨k,e⟩ ⟨h,w⟩ hrel;obtain ⟨t,ht⟩:=Xw.1 (jF hrel);apply VW;funext c;have hc:=X4 (VV Subtype.val ht) c;change t.1*(w.1*k.1 c)=t.1*(e.1*h.1 c) at hc;change Localization.mk (k.1 c) e=Localization.mk (h.1 c) w;rw[qb,qa]
   exact ⟨t,by linear_combination hc⟩)
 refine
  {f:=fun n=>
    {toFun:=o n
     map_add':=fun x y=>by
      refine induction_on₂ (fun k h e w=>?_) x y;apply VW;funext c;rw[XB];change Localization.mk (w.1*k.1 c+e.1*h.1 c) (e*w)=Localization.mk (k.1 c) e+Localization.mk (h.1 c) w;rw[ji,qb,qa];exact ⟨1,by simp only[zV,qH];ring⟩
     map_smul':=fun a x=>by
      refine induction_on (fun v s=>?_) x;apply VW;funext c;change (o n (a•mk v s)).1 c=a•Localization.mk (v.1 c) s;rw[<-algebraMap_smul (M1.Qu b) a,XZ,VX];change Localization.mk ((algebraMap VP (M1.Qu b) a)*v.1 c) s=Localization.mk (algebraMap VP (M1.Qu b) a) 1*Localization.mk (v.1 c) s
      rw[jh,XR] }
   comm:=fun i j x=>by
    refine induction_on (fun v s=>?_) x;apply VW;funext c;change (o j (map S ((ZH C p hp).d i j).QM (mk v s))).1 c=((QA (C.Qa.map q) (p.Qb.map q)).d i j (o i (mk v s))).1 c;rw[VU];change Localization.mk (∑ a:Zo C.Qa i,C.Qa.mat c.1 a.1*v.1 a) s=∑ a:Zo C.Qa i,q (C.Qa.mat c.1 a.1)*Localization.mk (v.1 a) s
    have m:∀ a:Zo C.Qa i,q (C.Qa.mat c.1 a.1)*Localization.mk (v.1 a) s=Localization.mk (C.Qa.mat c.1 a.1*v.1 a) s:=fun a=>by
     change Localization.mk (C.Qa.mat c.1 a.1) 1*Localization.mk (v.1 a) s=_;rw[jh,XR]
    simp_rw[m]
    have z:∀(T:Finset (Zo C.Qa i)) (g:Zo C.Qa i->M1.Qu b),∑ a∈T,Localization.mk (g a) s=Localization.mk (∑ a∈T,g a) s:=by
     intro T g
     induction T using cons_induction with
     | empty=>simp[jC]
     | cons a T ha ih=>
      rw[XH,XH,ih,ji,qb,qa];exact ⟨1,by simp;ring⟩
    exact (z univ _).symm }
lemma Y9 {b:ℕ} (S:VM (M1.Qu b)) (C:Z5 b) (p:Zv C C) (hp:p.Qb.comp p.Qb=p.Qb) (n:ℤ):Bijective ((JZ S C p hp).f n):=by
 let u:M1.Qu b→ₐ[VP] VI S:=IsScalarTower.toAlgHom VP (M1.Qu b) (VI S);constructor
 ·intro s r H0;refine induction_on₂ (fun y j e d=>?_) s r H0;intro h;have hc:∀ c:Zo C.Qa n,∃ t:S,t.1*(d.1*y.1 c)=t.1*(e.1*j.1 c):=(by intro c;have h1:Localization.mk (y.1 c) e=Localization.mk (j.1 c) d:=X4 (VV Subtype.val h) c;rw[qb,qa] at h1;obtain ⟨t,ht⟩:=h1;exact ⟨t,by linear_combination ht⟩)
  choose t ht using hc
  let T:S:=∏ c:Zo C.Qa n,t c;change mk y e=mk j d;rw[Xw];refine ⟨T,VW (funext fun c=>?_)⟩;change T.1*(d.1*y.1 c)=T.1*(e.1*j.1 c);have hT:T.1=(∏ c'∈univ.erase c,(t c').1)*(t c).1:=(by rw[zE,XQ,qg univ (fun c'=>(t c').1) (VQ c)]);rw[hT,XO,XO,ht c]
 ·intro w;have x:∀ c:Zo C.Qa n,∃(m:M1.Qu b) (z:S),Localization.mk m z=w.1 c:=fun c=>Localization.induction_on (w.1 c) fun p=>⟨p.1,p.2,rfl⟩
  choose m z hden using x
  let q:S:=∏ c:Zo C.Qa n,z c;let v0:Zo C.Qa n->M1.Qu b:=fun c=>(∏ c'∈univ.erase c,(z c').1)*m c
  have l:∀ c:Zo C.Qa n,Localization.mk (v0 c) q=w.1 c:=by
   intro c;rw[<-hden c,qb,qa];refine ⟨1,?_⟩;have hS:q.1=(z c).1*∏ c'∈univ.erase c,(z c').1:=(by rw[zE,<-qg univ (fun c'=>(z c').1) (VQ c)]);simp only[zV,XR,v0,hS];ring
  let v:((ZH C p hp).obj n).carrier:=⟨p.Qb.eval n v0,by
    change p.Qb.eval n (p.Qb.eval n v0)=p.Qb.eval n v0
    rw[<-Q0.eval_comp,hp]⟩
  refine ⟨mk v q,VW (funext fun c=>?_)⟩;change Localization.mk (∑ a:Zo C.Qa n,p.Qb.Q3 c.1 a.1*v0 a) q=w.1 c
  have k:∀(T:Finset (Zo C.Qa n)) (g:Zo C.Qa n->M1.Qu b),Localization.mk (∑ a∈T,g a) q=∑ a∈T,Localization.mk (g a) q:=by
   intro T g
   induction T using cons_induction with
   | empty=>simp[jC]
   | cons a T ha ih=>
    rw[XH,XH,<-ih,ji,qb,qa];exact ⟨1,by simp;ring⟩
  rw[k]
  have o:∀ a:Zo C.Qa n,Localization.mk (p.Qb.Q3 c.1 a.1*v0 a) q=u (p.Qb.Q3 c.1 a.1)*w.1 a:=fun a=>by
   rw[<-l a];change Localization.mk (p.Qb.Q3 c.1 a.1*v0 a) q=Localization.mk (p.Qb.Q3 c.1 a.1) 1*Localization.mk (v0 a) q;rw[jh,XR]
  simp_rw[o]
  exact X4 w.2 c
lemma KL {b:ℕ} (S:VM (M1.Qu b))
  {C D:Z5 b} {pC:Zv C C} {pD:Zv D D}
  (d:pC.Qb.comp pC.Qb=pC.Qb) (y:pD.Qb.comp pD.Qb=pD.Qb)
  (f:Zv C D) (w:pD.Qb.comp f.Qb=f.Qb.comp pC.Qb):
  let q:M1.Qu b→ₐ[VP] VI S:=IsScalarTower.toAlgHom VP (M1.Qu b) (VI S);have z:(pD.Qb.map q).comp (f.Qb.map q)=(f.Qb.map q).comp (pC.Qb.map q):=(by rw[<-Q0.map_comp,<-Q0.map_comp,w])
  (JZ S D pD y).comp (Qq S (Wn d y f w))=(ZI (f.Qb.map q) z).comp (JZ S C pC d):=by
 intro q z;apply Ym;intro n x;refine induction_on (fun v s=>?_) x;apply VW;funext c;change ((JZ S D pD y).f n (map S ((Wn d y f w).f n).QM (mk v s))).1 c=((ZI (f.Qb.map q) z).f n ((JZ S C pC d).f n (mk v s))).1 c;rw[VU];change Localization.mk (∑ a:Zo C.Qa n,f.Qb.Q3 c.1 a.1*v.1 a) s=∑ a:Zo C.Qa n,q (f.Qb.Q3 c.1 a.1)*Localization.mk (v.1 a) s
 have e:∀ a:Zo C.Qa n,q (f.Qb.Q3 c.1 a.1)*Localization.mk (v.1 a) s=Localization.mk (f.Qb.Q3 c.1 a.1*v.1 a) s:=fun a=>by
  change Localization.mk (f.Qb.Q3 c.1 a.1) 1*Localization.mk (v.1 a) s=_;rw[jh,XR]
 simp_rw[e]
 have j:∀(T:Finset (Zo C.Qa n)) (g:Zo C.Qa n->M1.Qu b),Localization.mk (∑ a∈T,g a) s=∑ a∈T,Localization.mk (g a) s:=by
  intro T g
  induction T using cons_induction with
  | empty=>simp[jC]
  | cons a T ha ih=>
   rw[XH,XH,<-ih,ji,qb,qa];exact ⟨1,by simp;ring⟩
 exact j univ _
lemma Zy {b:ℕ} (S:VM (M1.Qu b))
  {C D:Z5 b} {pC:Zv C C} {pD:Zv D D}
  (v:pC.Qb.comp pC.Qb=pC.Qb) (j:pD.Qb.comp pD.Qb=pD.Qb)
  (f:Zv C D) (q:pD.Qb.comp f.Qb=f.Qb.comp pC.Qb)
  (n:ℤ)
  (hq:let z:M1.Qu b→ₐ[VP] VI S:=IsScalarTower.toAlgHom VP (M1.Qu b) (VI S)
     have w:(pD.Qb.map z).comp (f.Qb.map z)=(f.Qb.map z).comp (pC.Qb.map z):=(by rw[<-Q0.map_comp,<-Q0.map_comp,q])
     ZP (ZI (f.Qb.map z) w) n):
  ZP (Qq S (Wn v j f q)) n:=by
 let z:M1.Qu b→ₐ[VP] VI S:=IsScalarTower.toAlgHom VP (M1.Qu b) (VI S);have w:(pD.Qb.map z).comp (f.Qb.map z)=(f.Qb.map z).comp (pC.Qb.map z):=(by rw[<-Q0.map_comp,<-Q0.map_comp,q]);have hL:ZP (JZ S C pC v) n:=J5 (Qj.isQis_of_bijective _ (Y9 S C pC v)) n;have hR:ZP (JZ S D pD j) n:=J5 (Qj.isQis_of_bijective _ (Y9 S D pD j)) n;have y:ZP ((JZ S D pD j).comp (Qq S (Wn v j f q))) n:=(by rw[KL S v j f q];exact KB hq hL);exact KZ y hR
end
end M5a
end
section
namespace M5b
section
open scoped Classical
open M1 M3 M4a M4c M42
open M43 M4d M4e M5a
def QG (a b:ℕ):Z5 b where
 Qa:=Qd a (Qe b)
 wt:=Sum.elim (fun _=>-1) (fun _=>0)
 Yj y x:=by
  cases y with
  | inl m=>simp[Qd]
  | inr k=>
   cases x with
   | inl m=>simpa [Qd,zpow_one] using YV a b m k
   | inr k'=>simp[Qd]
def YQ {a b:ℕ} (ha:1<=a):Z5 b where
 Qa:=Qf ha (Qe b)
 wt:=Sum.elim (Sum.elim (fun _=>-1) (fun _=>0)) (fun _=>(a:ℤ))
 Yj y x:=by
  rcases y with (y|⟨⟩)
  ·cases y with
   | inl m=>simp[Qf]
   | inr k=>
    rcases x with (x|⟨⟩)
    ·cases x with
     | inl m=>simpa [Qf,zpow_one] using YV a b m k
     | inr k'=>simp[Qf]
    ·simp[Qf]
  ·rcases x with (x|⟨⟩)
   ·cases x with
    | inl m=>simp[Qf]
    | inr k=>simpa [Qf,zpow_natCast] using JQ a b k
   ·simp[Qf]
def QP (b:ℕ) (d s:ℤ):Z5 b where
 Qa:=Q4 (M1.Qu b) d
 wt _:=s
 Yj _ _:=by simp[Q4]
def Yf {a b:ℕ} (ha:1<=a):Zv (QG a b) (QP b 0 (a:ℤ)) where
 Qb:=Kb ha (Qe b)
 Jy _ x:=by
  cases x with
  | inl m=>simp[Kb]
  | inr k=>simpa [Kb,QG,QP,zpow_natCast] using JQ a b k
def V3 {a b:ℕ} (ha:1<=a):Zv ((QG a b).tensor (QG a b)) ((YQ ha).shiftWt (a:ℤ)) where
 Qb:=ZM ha (Qe b)
 Jy y p:=by
  rcases p with ⟨p₁,p₂⟩;rcases y with (y|⟨⟩)
  ·cases y with
   | inl m=>
    cases p₁ with
    | inl m₁=>
     cases p₂ with
     | inl m₂=>simp[ZM,Qz]
     | inr k₂=>
      change Qy b (if m=m₁ then Qo a (Qe b) k₂ else 0)=(2:VP)^((-1+(a:ℤ))-(-1+0))•(if m=m₁ then Qo a (Qe b) k₂ else 0);rw[show (-1+(a:ℤ))-(-1+0)=(a:ℤ) by omega,zpow_natCast];split_ifs
      ·exact JQ a b k₂
      ·simp
    | inr k₁=>
     cases p₂ with
     | inl m₂=>
      change Qy b (if m=m₂ then -Qo a (Qe b) k₁ else 0)=(2:VP)^((-1+(a:ℤ))-(0+-1))•(if m=m₂ then -Qo a (Qe b) k₁ else 0);rw[show (-1+(a:ℤ))-(0+-1)=(a:ℤ) by omega,zpow_natCast];split_ifs
      ·rw[qT,JQ a b k₁,smul_neg]
      ·simp
     | inr k₂=>simp[ZM,Qz]
   | inr k=>
    cases p₁ with
    | inl m₁=>cases p₂ <;> simp[ZM,Qz]
    | inr k₁=>
     cases p₂ with
     | inl m₂=>simp[ZM,Qz]
     | inr k₂=>
      change Qy b ((if k=k₁ then Qo a (Qe b) k₂ else 0)-(if k=k₂ then Qo a (Qe b) k₁ else 0))=(2:VP)^((0+(a:ℤ))-(0+0))•((if k=k₁ then Qo a (Qe b) k₂ else 0)-(if k=k₂ then Qo a (Qe b) k₁ else 0));rw[show (0+(a:ℤ))-(0+0)=(a:ℤ) by omega,zpow_natCast,qj,smul_sub];congr 1
      ·split_ifs
       ·exact JQ a b k₂
       ·simp
      ·split_ifs
       ·exact JQ a b k₁
       ·simp
  ·simp[ZM,Qz]
def Zv.piRawGMap {b:ℕ} {C:Z5 b} {s:ℤ} (r:ℕ) (α:Zv C (QP b 0 s)):Zv (C.O (r+1)) ((C.O r).shiftWt s) where
 Qb:=M43.piRawGMap r α.Qb
 Jy y x:=by
  let u0:(QP b 0 s).Qa.ι:=();change Qy b ((if ∀ k:Fin r,y k=x k.castSucc then (1:M1.Qu b) else 0)*α.Qb.Q3 u0 (x (last r)))=(2:VP)^(((∑ k:Fin r,C.wt (y k))+s) - ∑ t:Fin (r+1),C.wt (x t))•((if ∀ k:Fin r,y k=x k.castSucc then (1:M1.Qu b) else 0)*α.Qb.Q3 u0 (x (last r)))
  by_cases h:∀ k:Fin r,y k=x k.castSucc
  ·rw[Xc h,XR,jy];have q:(∑ k:Fin r,C.wt (y k))=∑ k:Fin r,C.wt (x k.castSucc):=VR rfl fun k _=>VV C.wt (h k);rw[q,show (∑ k:Fin r,C.wt (x k.castSucc))+s-((∑ k:Fin r,C.wt (x k.castSucc))+C.wt (x (last r)))=s-C.wt (x (last r)) by omega];exact α.Jy u0 (x (last r))
  ·rw[X1 h,X2,VZ,X8]
def Zv.piGMap {b:ℕ} {C:Z5 b} {s:ℤ} (r:ℕ) (α:Zv C (QP b 0 s)):Zv (C.O (r+1)) ((C.O r).shiftWt s):=(Zv.piRawGMap r α).comp (Zv.W C (r+1))
def Zv.adjGMap {b:ℕ} {z w:Z5 b} (r:ℕ) (v:Zv (z.tensor z) w):Zv (z.O r) ((z.O r).hom (w.O r)) where
 Qb:=M4a.adjGMap r v.Qb
 Jy q x₁:=by
  let δ':Q0 (z.Qa.tensor z.Qa) w.Qa:=v.Qb;let q1:(z.Qa.O r).ι:=q.1;let q2:(w.Qa.O r).ι:=q.2;let x1:(z.Qa.O r).ι:=x₁;change Qy b ((Z0 r δ').Q3 q2 (x1,q1))=(2:VP)^(((∑ k:Fin r,w.wt (q2 k)) - ∑ k:Fin r,z.wt (q1 k)) - ∑ k:Fin r,z.wt (x1 k))•(Z0 r δ').Q3 q2 (x1,q1);rw[JG r δ' q2 x1 q1,Xg,map_prod]
  have j:∀(T:Finset (Fin r)),(∏ k∈T,Qy b (δ'.Q3 (q2 k) (x1 k,q1 k)))=(2:VP)^(∑ k∈T,(w.wt (q2 k)-(z.wt (x1 k)+z.wt (q1 k))))•∏ k∈T,δ'.Q3 (q2 k) (x1 k,q1 k):=by
   intro T
   induction T using cons_induction with
   | empty=>simp
   | cons t T ht ih=>
    rw[qu,qu,XH,ih,v.Jy (q2 t) (x1 t,q1 t),smul_mul_smul_comm,<-zpow_add₀ (by norm_num:(2:VP)≠0)];rfl
  rw[j univ,smul_comm];congr 2;rw[Xy,Xf];omega
def Zv.adjDivGMap {b:ℕ} {q z:Z5 b} (r:ℕ) (w:Zv (q.tensor q) z):Zv (q.O r) ((q.O r).hom (z.O r)):=(Zv.Qc q r z r).comp (Zv.adjGMap r w)
def U5 {a b:ℕ} (ha:1<=a) (hb:2<=b) (vd:ZK a b hb):Zv ((QP b (-((b:ℤ)-1)) (-((b:ℤ)-1))).O 1) (((YQ (b:=b) ha).shiftWt (a:ℤ)).O (b-1)) where
 Qb:=WZ ha hb vd
 Jy y u0:=by
  let y':Fin (b-1)->(Qf (A:=M1.Qu b) ha (Qe b)).ι:=y;change Qy b (QH ha hb vd y')=(2:VP)^((∑ t:Fin (b-1),((YQ (b:=b) ha).wt (y' t)+(a:ℤ))) - ∑ _:Fin 1,(-((b:ℤ)-1)))•QH ha hb vd y'
  by_cases h:∃ m:Fin (b-1)->Fin (a*b+b-1),Injective m/\∀ t,y' t=Sum.inl (Sum.inl (m t))
  ·obtain ⟨m,_,j⟩:=h
   have z:∀ t:Fin (b-1),(YQ (b:=b) ha).wt (y' t)=-1:=fun t=>by
    rw[j t];rfl
   have q:(∑ t:Fin (b-1),((YQ (b:=b) ha).wt (y' t)+(a:ℤ))) -
     (∑ _:Fin 1,(-((b:ℤ)-1)))=(((b-1)*a:ℕ):ℤ):=by
    simp_rw[z]
    simp only[qd,XP,Xn,jp,Nat.cast_one,XR,jK,Nat.cast_sub (by omega:1<=b)];ring
   rw[q,zpow_natCast];exact Uj ha hb vd y'
  ·have w:QH ha hb vd y'=0:=by unfold QH;exact X7 h
   rw[w,VZ,X8]
lemma Vc {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (q:A→ₐ[VP] B) {b:ℕ} (u:Fin (b+1)->A):(QY u).map q.toRingHom=QY (fun j=>q (u j)):=by simp only[QY,z8,z9,zn,qU,zm];rfl
lemma WB {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (q:A→ₐ[VP] B) (a:ℕ) {b:ℕ} (u:Fin (b+1)->A) (k:Fin (a*b+1)):q (Qo a u k)=Qo a (fun j=>q (u j)) k:=by rw[Qo,Qo,<-Vc q u,<-qU,jX];rfl
lemma Ug {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (q:A→ₐ[VP] B) (a:ℕ) {b:ℕ} (u:Fin (b+1)->A) (m:Fin (a*b+b-1)) (k:Fin (a*b+1)):q (Qw a u m k)=Qw a (fun j=>q (u j)) m k:=by
 unfold Qw
 split_ifs
 ·dsimp only;exact Xg q _ _
 ·exact VZ q
lemma Q7.eq_of_mat {B:Type} [VO B][Algebra VP B]
  {w:Type} [Fintype w][DecidableEq w] {j:w->ℤ}
  {z q:w->w->B} {s₁ s₂ d₁ d₂}
  (hm:∀ c a,z c a=q c a):
  (⟨w,j,z,s₁,d₁⟩:Q7 B)=⟨w,j,q,s₂,d₂⟩:=by
 have:z=q:=funext fun c=>funext fun a=>hm c a
 subst this;rfl
lemma ZU {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (q:A→ₐ[VP] B) (a:ℕ) {b:ℕ} (u:Fin (b+1)->A):(Qd a u).map q=Qd a (fun j=>q (u j)):=by apply Q7.eq_of_mat;intro c a';cases c <;> cases a' <;> simp[Qd,Ug]
lemma Kv {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (q:A→ₐ[VP] B) {a b:ℕ} (ha:1<=a) (u:Fin (b+1)->A):(Qf ha u).map q=Qf ha (fun j=>q (u j)):=by
 apply Q7.eq_of_mat;intro c a';rcases c with (c|⟨⟩) <;> rcases a' with (a'|⟨⟩)
 ·cases c <;> cases a' <;> simp[Qf,Ug]
 ·cases c <;> simp[Qf]
 ·cases a' <;> simp[Qf,WB]
 ·simp[Qf]
lemma Wg {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (q:A→ₐ[VP] B) (d:ℤ):(Q4 A d).map q=Q4 B d:=by apply Q7.eq_of_mat;intro _ _;simp[Q4]
lemma ZA {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (q:A→ₐ[VP] B) (C:Q7 A) (r:ℕ):(C.O r).map q=(C.map q).O r:=by
 apply Q7.eq_of_mat;intro y x;dsimp only[Q7.O];rw[XC]
 refine VR rfl fun p _=>?_
 split_ifs with h1 h2 h2
 ·rw[Xg];rfl
 ·exact (h2 h1).elim
 ·exact (h1 h2).elim
 ·exact VZ q
lemma Uu {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (z:A→ₐ[VP] B) (C D:Q7 A):(C.hom D).map z=(C.map z).hom (D.map z):=by
 apply Q7.eq_of_mat;intro q p
 change z ((if q.1=p.1 then D.mat q.2 p.2 else 0)-if q.2=p.2 then Q8 (D.deg p.2-C.deg p.1)•C.mat p.1 q.1 else 0)=(if q.1=p.1 then z (D.mat q.2 p.2) else 0) -
   if q.2=p.2 then Q8 (D.deg p.2-C.deg p.1)•z (C.mat p.1 q.1) else 0
 rw[qj];congr 1
 ·by_cases h:q.1=p.1
  ·rw[Xc h,Xc h]
  ·rw[X1 h,X1 h,VZ]
 ·by_cases h:q.2=p.2
  ·rw[Xc h,Xc h,Xg]
  ·rw[X1 h,X1 h,VZ]
lemma WK {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (q:A→ₐ[VP] B) (C:Q7 A) (r:ℕ) (c a':Fin r->C.ι):q ((W C r).Q3 c a')=(W (C.map q) r).Q3 c a':=by
 simp only[W,Xg,XC]
 congr 1;refine VR rfl fun σ _=>?_
 split_ifs with h1 h2 h2
 ·rw[AlgHom.commutes];rfl
 ·exact (h2 h1).elim
 ·exact (h1 h2).elim
 ·exact VZ q
lemma U0 {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (w:A→ₐ[VP] B) (S D:Q7 A) (z q:ℕ) (c a':(Fin z->S.ι)×(Fin q->D.ι)):w ((Qc S z D q).Q3 c a')=(Qc (S.map w) z (D.map w) q).Q3 c a':=by
 simp only[Qc,Q0.comp,Q0.Q9,Q0.Qi,XC,XI]
 refine VR rfl fun (x:(Fin z->S.ι)×(Fin q->D.ι)) _=>?_
 congr 1
 ·split_ifs with h1 h2 h2
  ·exact WK w D q c.2 x.2
  ·exact (h2 h1).elim
  ·exact (h1 h2).elim
  ·exact VZ w
 ·split_ifs with h1 h2 h2
  ·exact WK w S z a'.1 x.1
  ·exact (h2 h1).elim
  ·exact (h1 h2).elim
  ·exact VZ w
lemma J9 {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (q:A→ₐ[VP] B) (C:Q7 A) {C':Q7 B} (hC:C.map q=C') (r:ℕ):HEq ((W C r).map q).Q3 (W C' r).Q3:=by subst hC;exact heq_of_eq (funext fun c=>funext fun a'=>WK q C r c a')
lemma JD {A B:Type} [VO A][Algebra VP A][VO B][Algebra VP B] (w:A→ₐ[VP] B) (S D:Q7 A) {S' D':Q7 B} (hS:S.map w=S') (hD:D.map w=D') (z q:ℕ):HEq ((Qc S z D q).map w).Q3 (Qc S' z D' q).Q3:=by subst hS;subst hD;exact heq_of_eq (funext fun c=>funext fun a'=>U0 w S D z q c a')
lemma Jr {B:Type} [VO B][Algebra VP B]
  {f e d b:Q7 B} (hC:f=e) (hD:d=b)
  {y:Q0 f f} {v:Q0 e e}
  {j:Q0 d d} {w:Q0 b b}
  {z:Q0 f d} {q:Q0 e b}
  (h:j.comp z=z.comp y) (g:w.comp q=q.comp v)
  (l:HEq y.Q3 v.Q3)
  (k:HEq j.Q3 w.Q3)
  (hf:HEq z.Q3 q.Q3)
  (n:ℤ) (hq:ZP (ZI q g) n):
  ZP (ZI z h) n:=by
 subst hC;subst hD;have h1:y=v:=Q0.ext fun c a=>X4 (X4 (eq_of_heq l) c) a;have h2:j=w:=Q0.ext fun c a=>X4 (X4 (eq_of_heq k) c) a;have h3:z=q:=Q0.ext fun c a=>X4 (X4 (eq_of_heq hf) c) a;subst h1;subst h2;subst h3;exact hq
lemma ZC {b:ℕ} {I:Finset (Fin (b+1))} (hI:I.Nonempty) (P:Ideal (M1.Qu b)) [P.IsPrime] (y:Disjoint (powers (Qm I):Set (M1.Qu b)) (P:Set (M1.Qu b))):∃ j:Fin (b+1),IsUnit ((IsScalarTower.toAlgHom VP (M1.Qu b) (VI P.primeCompl)) (MvPolynomial.X j)):=by
 obtain ⟨j,hj⟩:=hI;refine ⟨j,?_⟩;have w:Qm I∉P:=fun v=>Set.disjoint_left.1 y (Submonoid.mem_powers (Qm I)) v;have z:(MvPolynomial.X j:M1.Qu b)∉P:=(by intro v;apply w;have a:(MvPolynomial.X j:M1.Qu b) ∣ Qm I:=Finset.dvd_prod_of_mem _ hj;obtain ⟨q,hq⟩:=a;rw[hq];exact P.mul_mem_right q v);exact IsLocalization.map_units (VI P.primeCompl) (⟨MvPolynomial.X j,z⟩:P.primeCompl)
lemma Zt.isExact_of_isQis_left {C D:Zt} {q:Qj C D} (hq:q.ZR) (hD:D.IsExact):C.IsExact:=by
 intro i x hx
 have w:D.d i (i+1) (q.f i x)=0:=by rw[<-q.comm,hx,VZ]
 obtain ⟨z,hz⟩:=hD i (q.f i x) w;exact hq.2 i x hx ⟨z,hz⟩
lemma Zt.isExact_of_isQis_right {C D:Zt} {q:Qj C D} (hq:q.ZR) (hC:C.IsExact):D.IsExact:=by intro i y hy;obtain ⟨x,hx,z,hz⟩:=hq.1 i y hy;obtain ⟨w,hw⟩:=hC i x hx;refine ⟨z+q.f (i-1) w,?_⟩;rw[Xx,hz,<-q.comm,hw];abel
section FiveArrowChain
private abbrev Zm (k:ℕ):ℤ:=-(((k+2:ℕ):ℤ)-1)
abbrev Z6 (a k:ℕ):Qh (k+2):=ZH ((QG a (k+2)).O (k+2))
  (Zv.W (QG a (k+2)) (k+2))
  (QZ _ _)
abbrev Vg (a k:ℕ):Qh (k+2):=ZH (((QG a (k+2)).O (k+1)).shiftWt (a:ℤ))
  ((Zv.W (QG a (k+2)) (k+1)).shiftWt (a:ℤ))
  (QZ _ _)
abbrev Vn {a k:ℕ} (ha:1<=a):Qh (k+2):=ZH
  ((((QG a (k+2)).O (k+1)).hom (((YQ (b:=k+2) ha).shiftWt (a:ℤ)).O (k+1))).shiftWt (a:ℤ))
  ((Zv.Qc (QG a (k+2)) (k+1) ((YQ (b:=k+2) ha).shiftWt (a:ℤ)) (k+1)).shiftWt (a:ℤ))
  (Zw _ _ _ _)
abbrev Vf (a k:ℕ):Qh (k+2):=ZH
  ((((QG a (k+2)).O (k+1)).hom ((QP (k+2) (Zm k) (Zm k)).O 1)).shiftWt (a:ℤ))
  ((Zv.Qc (QG a (k+2)) (k+1) (QP (k+2) (Zm k) (Zm k)) 1).shiftWt (a:ℤ))
  (Zw _ _ _ _)
def Ve (a k:ℕ):Zv (((((QG a (k+2)).O k).shiftWt (a:ℤ)).hom ((QP (k+2) (Zm k) (Zm k)).O 1)).shiftWt (a:ℤ)) (((((QG a (k+2)).O k).shiftWt (a:ℤ)).hom ((QP (k+2) (Zm k) (Zm k)).O 1)).shiftWt (a:ℤ)):=((Zv.Q9 (((QG a (k+2)).O k).shiftWt (a:ℤ)) (Zv.W (QP (k+2) (Zm k) (Zm k)) 1)).comp (Zv.Qi ((Zv.W (QG a (k+2)) k).shiftWt (a:ℤ)) ((QP (k+2) (Zm k) (Zm k)).O 1))).shiftWt (a:ℤ)
lemma UF (a k:ℕ):(Ve a k).Qb.comp (Ve a k).Qb=(Ve a k).Qb:=Zw (QG a (k+2)).Qa k (QP (k+2) (Zm k) (Zm k)).Qa 1
abbrev YF (a k:ℕ):Qh (k+2):=ZH
  (((((QG a (k+2)).O k).shiftWt (a:ℤ)).hom ((QP (k+2) (Zm k) (Zm k)).O 1)).shiftWt (a:ℤ))
  (Ve a k)
  (UF a k)
def J7 {a k:ℕ} (ha:1<=a):Q6 ((Z6 a k).obj 0) (QB (k+2) ((a*(k+2):ℕ):ℤ)) where
 QM:=
  {toFun:=fun v=>∑ x:Zo ((QG a (k+2)).O (k+2)).Qa 0,(∏ t:Fin (k+2),(Yf (b:=k+2) ha).Qb.Q3 () (x.1 t))*v.1 x
   map_add':=fun w z=>by
    change (∑ x:Zo ((QG a (k+2)).O (k+2)).Qa 0,(∏ t:Fin (k+2),(Yf (b:=k+2) ha).Qb.Q3 () (x.1 t))*(w.1 x+z.1 x))=(∑ x:Zo ((QG a (k+2)).O (k+2)).Qa 0,(∏ t:Fin (k+2),(Yf (b:=k+2) ha).Qb.Q3 () (x.1 t))*w.1 x)+(∑ x:Zo ((QG a (k+2)).O (k+2)).Qa 0,(∏ t:Fin (k+2),(Yf (b:=k+2) ha).Qb.Q3 () (x.1 t))*z.1 x);rw[<-Xf]
    exact VR rfl fun x _=>by ring
   map_smul':=fun r v=>by
    change (∑ x:Zo ((QG a (k+2)).O (k+2)).Qa 0,(∏ t:Fin (k+2),(Yf (b:=k+2) ha).Qb.Q3 () (x.1 t))*(r*v.1 x))=r*∑ x:Zo ((QG a (k+2)).O (k+2)).Qa 0,(∏ t:Fin (k+2),(Yf (b:=k+2) ha).Qb.Q3 () (x.1 t))*v.1 x;rw[Xd]
    exact VR rfl fun x _=>by ring }
 comm_τ v:=by
  change (∑ x:Zo ((QG a (k+2)).O (k+2)).Qa 0,(∏ t:Fin (k+2),(Yf (b:=k+2) ha).Qb.Q3 () (x.1 t))*((2:VP)^(-((QG a (k+2)).O (k+2)).wt x.1)•Qy (k+2) (v.1 x)))=(2:VP)^(-(((a*(k+2):ℕ):ℤ)))•Qy (k+2)
    (∑ x:Zo ((QG a (k+2)).O (k+2)).Qa 0,(∏ t:Fin (k+2),(Yf (b:=k+2) ha).Qb.Q3 () (x.1 t))*v.1 x)
  rw[XC,Xa]
  refine VR rfl fun x _=>?_
  have q:Qy (k+2) (∏ t:Fin (k+2),(Yf (b:=k+2) ha).Qb.Q3 () (x.1 t))=(2:VP)^((((a*(k+2):ℕ):ℤ))-((QG a (k+2)).O (k+2)).wt x.1)•(∏ t:Fin (k+2),(Yf (b:=k+2) ha).Qb.Q3 () (x.1 t)):=by
   have hw:=(Zv.O (k+2) (Yf (b:=k+2) ha)).Jy (fun _=>()) x.1;have j:((QP (k+2) 0 (a:ℤ)).O (k+2)).wt (fun _=>())=((a*(k+2):ℕ):ℤ):=(by simp[Z5.O,QP];ring);rw[j] at hw;exact hw
  rw[XI,q,qs,qw,Xl,<-zpow_add₀ (by norm_num:(2:VP)≠0)];congr 2;omega
lemma Wc {a k:ℕ} (ha:1<=a) (w:((Z6 a k).obj (-1)).carrier):(J7 (k:=k) ha).QM (((Z6 a k).d (-1) 0).QM w)=0:=by
 let g:=Q1 (k+2) (Yf (b:=k+2) ha).Qb;let u0:Zo ((QP (k+2) 0 (a:ℤ)).Qa.O (k+2)) 0:=⟨fun _=>(),by simp[Q7.O,QP,Q4]⟩;have q:=X4 (g.eval_comm (-1) 0 w.1) u0
 have z:((QP (k+2) 0 (a:ℤ)).Qa.O (k+2)).d (-1) 0 (g.eval (-1) w.1) u0=0:=by
  change (∑ a':Zo ((QP (k+2) 0 (a:ℤ)).Qa.O (k+2)) (-1),_)=0
  refine VT fun a' _=>?_
  exfalso;have:=a'.2;simp[Q7.O,QP,Q4] at this
 rw[z] at q;exact q
def UG {a k:ℕ} (_ha:1<=a) (i:ℤ):Qn (k+2):=if i<=0 then (Z6 a k).obj i
 else if i=1 then QB (k+2) ((a*(k+2):ℕ):ℤ)
 else JA (k+2)
lemma WH {a k:ℕ} (ha:1<=a) {i:ℤ} (h:i<=0):UG (k:=k) ha i=(Z6 a k).obj i:=Xc h
lemma V8 {a k:ℕ} (ha:1<=a):UG (k:=k) ha 1=QB (k+2) ((a*(k+2):ℕ):ℤ):=by simp only[UG,show ¬(1:ℤ)<=0 by omega,↓reduceIte]
lemma WE {a k:ℕ} (ha:1<=a) {i:ℤ} (h:i=1):UG (k:=k) ha i=QB (k+2) ((a*(k+2):ℕ):ℤ):=by subst h;exact V8 ha
lemma Y2 {a k:ℕ} (ha:1<=a) {i:ℤ} (h:i=0):UG (k:=k) ha i=(Z6 a k).obj 0:=by subst h;exact WH ha (le_refl 0)
lemma Vz {a k:ℕ} (ha:1<=a) {i:ℤ} (h:1 < i):UG (k:=k) ha i=JA (k+2):=by simp only[UG,X1 (by omega:¬i<=0),X1 (by omega:i≠1)]
def K0 {a k:ℕ} (ha:1<=a):Qh (k+2) where
 obj:=UG (k:=k) ha
 d i j:=if h1:i<=0 then if h2:j<=0 then (Q2 (WH (k:=k) ha h2).symm).comp (((Z6 a k).d i j).comp (Q2 (WH (k:=k) ha h1)))
   else if h3:i=0/\j=1 then (Q2 (WE (k:=k) ha h3.2).symm).comp
     ((J7 (k:=k) ha).comp (Q2 (Y2 (k:=k) ha h3.1)))
   else Q6.zero _ _
  else Q6.zero _ _
 shape i j h x:=by
  by_cases h1:i<=0
  ·by_cases h2:j<=0
   ·rw[X6 h1,X6 h2,Q6.comp_apply,Q6.comp_apply,(Z6 a k).shape i j h,VZ]
   ·by_cases h3:i=0/\j=1
    ·omega
    ·rw[X6 h1,X7 h2,X7 h3];rfl
  ·rw[X7 h1];rfl
 d_sq i j k' x:=by
  by_cases h1:i<=0
  ·by_cases h2:j<=0
   ·by_cases h3:k'<=0
    ·simp only[X6 h1,X6 h2,X6 h3,Q6.comp_apply,Qv,QC,(Z6 a k).d_sq,VZ]
    ·by_cases q:j=0/\k'=1
     ·rcases q with ⟨rfl,rfl⟩;simp only[X6 h1,X6 (le_refl (0:ℤ)),X7 h3,and_self,↓reduceDIte,Q6.comp_apply,Qv,QC]
      by_cases hi:i=-1
      ·subst hi;rw[Wc ha,VZ]
      ·rw[(Z6 a k).shape i 0 (by omega),VZ,VZ]
     ·simp only[X6 h1,X6 h2,X7 h3,X7 q];rfl
   ·simp only[X7 h2];rfl
  ·simp only[X7 h1];exact VZ _
lemma W5 {a k:ℕ} (ha:1<=a) {i:ℤ} (h:i<=0):(K0 (k:=k) ha).obj i=(Z6 a k).obj i:=WH (k:=k) ha h
lemma WD {a k:ℕ} (ha:1<=a):(K0 (k:=k) ha).obj 1=QB (k+2) ((a*(k+2):ℕ):ℤ):=V8 (k:=k) ha
lemma V7 {a k:ℕ} (ha:1<=a) {i:ℤ} (h:1 < i):(K0 (k:=k) ha).obj i=JA (k+2):=Vz (k:=k) ha h
lemma VA {a k:ℕ} (ha:1<=a) {i j:ℤ} (h1:i<=0) (h2:j<=0):(K0 (k:=k) ha).d i j=(Q2 (W5 (k:=k) ha h2).symm).comp (((Z6 a k).d i j).comp (Q2 (W5 (k:=k) ha h1))):=by change (if q:i<=0 then if h2':j<=0 then (Q2 (WH (k:=k) ha h2').symm).comp (((Z6 a k).d i j).comp (Q2 (WH (k:=k) ha q))) else if h3':i=0/\j=1 then (Q2 (WE (k:=k) ha h3'.2).symm).comp ((J7 (k:=k) ha).comp (Q2 (Y2 (k:=k) ha h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X6 h1,X6 h2];rfl
lemma Vo {a k:ℕ} (ha:1<=a):(K0 (k:=k) ha).d 0 1=(Q2 (WD (k:=k) ha).symm).comp ((J7 (k:=k) ha).comp (Q2 (W5 (k:=k) ha (le_refl 0)))):=by change (if q:(0:ℤ)<=0 then if h2':(1:ℤ)<=0 then (Q2 (WH (k:=k) ha h2').symm).comp (((Z6 a k).d 0 1).comp (Q2 (WH (k:=k) ha q))) else if h3':(0:ℤ)=0/\(1:ℤ)=1 then (Q2 (WE (k:=k) ha h3'.2).symm).comp ((J7 (k:=k) ha).comp (Q2 (Y2 (k:=k) ha h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X6 (le_refl (0:ℤ)),X7 (by omega),X6 (⟨rfl,rfl⟩:(0:ℤ)=0/\(1:ℤ)=1)];rfl
abbrev K1 (a k:ℕ):Qh (k+2):=Za (Z6 a k)
abbrev K2 (a k:ℕ):Qh (k+2):=Za (Vg a k)
abbrev K3 {a k:ℕ} (ha:1<=a):Qh (k+2):=Za (JK (Vn (k:=k) ha))
abbrev K4 (a k:ℕ):Qh (k+2):=Za (Vf a k)
abbrev K5 (a k:ℕ):Qh (k+2):=Za (YF a k)
def Vm {a k:ℕ} (ha:1<=a):QD (K1 a k) (K0 (k:=k) ha) where
 f i:=if h1:i<=0 then (Q2 (W5 (k:=k) ha h1).symm).comp (Q2 (Qg (Z6 a k) h1))
  else if h2:i=1 then (Q2 (WE (k:=k) ha h2).symm).comp
    ((Qs.desc ((Z6 a k).d (-1) 0) (J7 (k:=k) ha) (Wc (k:=k) ha)).comp (Q2 (ZJ (Z6 a k) h2)))
  else Q6.zero _ _
 comm i j x:=by
  by_cases h1:i<=0
  ·by_cases h2:j<=0
   ·rw[X6 h1,X6 h2,W1 (Z6 a k) h1 h2,VA (k:=k) ha h1 h2];simp only[Q6.comp_apply,Qv,QC]
   ·by_cases h3:i=0/\j=1
    ·rcases h3 with ⟨rfl,rfl⟩;simp only[X6 h1,↓reduceDIte,Y1 (Z6 a k),Vo (k:=k) ha,Q6.comp_apply,Qv];rfl
    ·have z:(K1 a k).d i j=Q6.zero _ _:=by
      change (if q:i<=0 then if h2':j<=0 then (Q2 (ZB _ h2').symm).comp (((Z6 a k).d i j).comp (Q2 (ZB _ q))) else if h3':i=0/\j=1 then (Q2 (ZJ _ h3'.2).symm).comp ((Qs.mk ((Z6 a k).d (-1) 0)).comp (Q2 (Jh _ h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X6 h1,X7 h2,X7 h3];rfl
     have w:(K0 (k:=k) ha).d i j=Q6.zero _ _:=(by change (if q:i<=0 then if h2':j<=0 then (Q2 (WH (k:=k) ha h2').symm).comp (((Z6 a k).d i j).comp (Q2 (WH (k:=k) ha q))) else if h3':i=0/\j=1 then (Q2 (WE (k:=k) ha h3'.2).symm).comp ((J7 (k:=k) ha).comp (Q2 (Y2 (k:=k) ha h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X6 h1,X7 h2,X7 h3];rfl);rw[z,w];exact VZ _
  ·have z:(K1 a k).d i j=Q6.zero _ _:=by
    change (if q:i<=0 then if h2':j<=0 then (Q2 (ZB _ h2').symm).comp (((Z6 a k).d i j).comp (Q2 (ZB _ q))) else if h3':i=0/\j=1 then (Q2 (ZJ _ h3'.2).symm).comp ((Qs.mk ((Z6 a k).d (-1) 0)).comp (Q2 (Jh _ h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X7 h1];rfl
   have w:(K0 (k:=k) ha).d i j=Q6.zero _ _:=(by change (if q:i<=0 then if h2':j<=0 then (Q2 (WH (k:=k) ha h2').symm).comp (((Z6 a k).d i j).comp (Q2 (WH (k:=k) ha q))) else if h3':i=0/\j=1 then (Q2 (WE (k:=k) ha h3'.2).symm).comp ((J7 (k:=k) ha).comp (Q2 (Y2 (k:=k) ha h3'.1))) else Q6.zero _ _ else Q6.zero _ _)=_;rw[X7 h1];rfl);rw[z,w];exact VZ _
def Vy {a k:ℕ} (ha:1<=a):QD (Z6 a k) (Vg a k):=Wn (QZ _ _) (QZ _ _)
  (Zv.piGMap (k+1) (Yf (b:=k+2) ha))
  (Wu (k+1) (Yf (b:=k+2) ha).Qb)
def VF {a k:ℕ} (ha:1<=a):QD (K1 a k) (K2 a k):=YL (Vy (k:=k) ha)
def Vx {a k:ℕ} (ha:1<=a):QD (Vg a k) (Vn (k:=k) ha):=Wn (QZ _ _) (Zw _ _ _ _)
  ((Zv.adjDivGMap (k+1) (V3 (b:=k+2) ha)).shiftWt (a:ℤ))
  (KJ (k+1) (V3 (b:=k+2) ha).Qb)
lemma YO (a k:ℕ):Subsingleton ((Vg a k).obj 1).carrier:=by
 refine ⟨fun z q=>VW (funext fun x=>?_)⟩;exfalso
 have w:((QG a (k+2)).Qa.O (k+1)).deg x.1<=0:=by
  have h1:∀ t:Fin (k+1),(QG a (k+2)).Qa.deg (x.1 t)<=0:=fun t=>by
   cases x.1 t <;> simp[QG,Qd]
  simpa [Q7.O] using qx (s:=univ) (fun t _=>h1 t)
 have hx:((QG a (k+2)).Qa.O (k+1)).deg x.1=1:=x.2;omega
def VE {a k:ℕ} (ha:1<=a):QD (K2 a k) (K3 (k:=k) ha):=YL (Yq (Vx (k:=k) ha) (YO a k))
lemma UT {a k:ℕ} (ha:1<=a) (vd:ZK a (k+2) (XE 2 k)):(Qc (QG a (k+2)).Qa (k+1) ((YQ (b:=k+2) ha).shiftWt (a:ℤ)).Qa (k+1)).comp
   (Q0.Q9 ((QG a (k+2)).Qa.O (k+1)) (U5 (b:=k+2) ha (XE 2 k) vd).Qb) =
  (Q0.Q9 ((QG a (k+2)).Qa.O (k+1)) (U5 (b:=k+2) ha (XE 2 k) vd).Qb).comp
   (Qc (QG a (k+2)).Qa (k+1) (QP (k+2) (Zm k) (Zm k)).Qa 1):=by
 let S:=(QG a (k+2)).Qa;let D1:=(QP (k+2) (Zm k) (Zm k)).Qa;let D2:=((YQ (b:=k+2) ha).shiftWt (a:ℤ)).Qa;let v:Q0 (D1.O 1) (D2.O (k+1)):=(U5 (b:=k+2) ha (XE 2 k) vd).Qb;have hv:(W D2 (k+1)).comp v=v.comp (W D1 1):=WW (b:=k+2) ha (XE 2 k) vd
 change ((Q0.Q9 (S.O (k+1)) (W D2 (k+1))).comp (Q0.Qi (W S (k+1)) (D2.O (k+1)))).comp (Q0.Q9 (S.O (k+1)) v)=(Q0.Q9 (S.O (k+1)) v).comp
   ((Q0.Q9 (S.O (k+1)) (W D1 1)).comp (Q0.Qi (W S (k+1)) (D1.O 1)))
 calc ((Q0.Q9 _ _).comp (Q0.Qi _ _)).comp (Q0.Q9 _ _)
     = (Q0.Q9 _ _).comp ((Q0.Qi _ _).comp (Q0.Q9 _ _)):=Q0.comp_assoc _ _ _
   _=(Q0.Q9 _ _).comp ((Q0.Q9 _ _).comp (Q0.Qi _ _)):=by
       rw[<-Q0.homPost_comm_homPre]
   _=((Q0.Q9 _ _).comp (Q0.Q9 _ _)).comp (Q0.Qi _ _):=(Q0.comp_assoc _ _ _).symm
   _=(Q0.Q9 _ ((W D2 (k+1)).comp v)).comp (Q0.Qi _ _):=by
       rw[<-Q0.homPost_comp]
   _=(Q0.Q9 _ (v.comp (W D1 1))).comp (Q0.Qi _ _):=by
       rw[hv]
   _=((Q0.Q9 _ _).comp (Q0.Q9 _ _)).comp (Q0.Qi _ _):=by
       rw[Q0.homPost_comp]
   _=(Q0.Q9 _ _).comp ((Q0.Q9 _ _).comp (Q0.Qi _ _)):=Q0.comp_assoc _ _ _
def Vw {a k:ℕ} (ha:1<=a) (vd:ZK a (k+2) (XE 2 k)):QD (Vf a k) (Vn (k:=k) ha):=Wn (Zw _ _ _ _) (Zw _ _ _ _)
  ((Zv.Q9 ((QG a (k+2)).O (k+1)) (U5 (b:=k+2) ha (XE 2 k) vd)).shiftWt (a:ℤ))
  (UT ha vd)
lemma YN (a k:ℕ):Subsingleton ((Vf a k).obj 1).carrier:=by
 refine ⟨fun j w=>VW (funext fun x=>?_)⟩;exfalso;have q:((QP (k+2) (Zm k) (Zm k)).Qa.O 1).deg x.1.2-((QG a (k+2)).Qa.O (k+1)).deg x.1.1=1:=x.2;have z:((QP (k+2) (Zm k) (Zm k)).Qa.O 1).deg x.1.2=Zm k:=(by simp[Q7.O,QP,Q4])
 have v:-((k+1:ℕ):ℤ)<=((QG a (k+2)).Qa.O (k+1)).deg x.1.1:=by
  have h1:∀ t:Fin (k+1),(-1:ℤ)<=(QG a (k+2)).Qa.deg (x.1.1 t):=fun t=>by
   cases x.1.1 t <;> simp[QG,Qd]
  simpa [Q7.O] using qx (s:=univ) (fun t _=>h1 t)
 rw[z] at q;dsimp only[Zm] at q;omega
def VD {a k:ℕ} (ha:1<=a) (vd:ZK a (k+2) (XE 2 k)):QD (K4 a k) (K3 (k:=k) ha):=YL (Yq (Vw (k:=k) ha vd) (YN a k))
def Vv {a k:ℕ} (ha:1<=a):QD (YF a k) (Vf a k):=Wn (UF a k) (Zw _ _ _ _)
  ((Zv.Qi (Zv.piGMap k (Yf (b:=k+2) ha)) ((QP (k+2) (Zm k) (Zm k)).O 1)).shiftWt (a:ℤ))
  (KI k (Yf (b:=k+2) ha).Qb (Zm k))
def VC {a k:ℕ} (ha:1<=a):QD (K5 a k) (K4 a k):=YL (Vv (k:=k) ha)
lemma KD (a k:ℕ):(Js (K5 a k)).tot.IsExact:=by
 apply M5a.Z1.tot_isExact_of_rows;intro q
 have e:JI ((K5 a k).obj q):=by
  by_cases hq:q < 0
  ·have z:(K5 a k).obj q=(YF a k).obj q:=Qg (YF a k) (le_of_lt hq);rw[z];apply WV;intro f;rcases f with ⟨⟨x,y⟩,_⟩
   change -((k+2:ℕ):ℤ)<=((∑ _:Fin 1,Zm k)-((∑ t:Fin k,(QG a (k+2)).wt (x t))+(a:ℤ)))+(a:ℤ) ∧
    ((∑ _:Fin 1,Zm k)-((∑ t:Fin k,(QG a (k+2)).wt (x t))+(a:ℤ)))+(a:ℤ)<=-1
   have l:-((k:ℕ):ℤ)<=∑ t:Fin k,(QG a (k+2)).wt (x t):=by
    have h1:∀ t:Fin k,(-1:ℤ)<=(QG a (k+2)).wt (x t):=fun t=>by
     cases x t <;> simp[QG]
    simpa using qx (s:=univ) (fun t _=>h1 t)
   have m:∑ t:Fin k,(QG a (k+2)).wt (x t)<=0:=by
    have h1:∀ t:Fin k,(QG a (k+2)).wt (x t)<=0:=fun t=>by
     cases x t <;> simp[QG]
    simpa using qx (s:=univ) (fun t _=>h1 t)
   simp only[qd,XP,Xn,Xu,Zm];omega
  ·by_cases h:q=0
   ·subst h;have z:(K5 a k).obj 0=(YF a k).obj 0:=Qg (YF a k) (le_refl 0);rw[z]
    have:Subsingleton ((YF a k).obj 0).carrier:=⟨fun j w=>by
     have h1:=JH (a:=a) (b:=k+2) (XE 2 k) (Qe (k+2)) (le_refl 0) j;have h2:=JH (a:=a) (b:=k+2) (XE 2 k) (Qe (k+2)) (le_refl 0) w
     exact h1.trans h2.symm⟩
    exact JU _
   ·by_cases g:q=1
    ·subst g;have z:(K5 a k).obj 1=Qs ((YF a k).d (-1) 0):=ZT (YF a k);rw[z]
     have h0:Subsingleton ((YF a k).obj 0).carrier:=⟨fun j w=>by
      have h1:=JH (a:=a) (b:=k+2) (XE 2 k) (Qe (k+2)) (le_refl 0) j;have h2:=JH (a:=a) (b:=k+2) (XE 2 k) (Qe (k+2)) (le_refl 0) w
      exact h1.trans h2.symm⟩
     have:Subsingleton (Qs ((YF a k).d (-1) 0)).carrier:=⟨fun q₁ q₂=>Quotient.inductionOn₂' q₁ q₂ fun c v=>VV Submodule.Quotient.mk (h0.elim c v)⟩
     exact JU _
    ·have z:(K5 a k).obj q=JA (k+2):=YD (YF a k) (by omega);rw[z];exact JU _
 exact Wm (K5 a k) q e
lemma UM {a k:ℕ} (ha:1<=a) (z:ZL a (k+2)):(Yu (VC (k:=k) ha)).tot.ZR:=by
 apply JN;intro I hI;apply J0;intro P _ v;apply ZS;intro n hn;apply Zy;let q:M1.Qu (k+2)→ₐ[VP] VI P.primeCompl:=IsScalarTower.toAlgHom VP (M1.Qu (k+2)) (VI P.primeCompl);have hu:∃ j:Fin (k+2+1),IsUnit (q (Qe (k+2) j)):=ZC hI P v
 have y:=Kp (B:=VI P.primeCompl) ha (XE 2 k) z
  (fun j=>q (Qe (k+2) j)) hu hn
 have hC:(((((QG a (k+2)).O k).shiftWt (a:ℤ)).hom ((QP (k+2) (Zm k) (Zm k)).O 1)).shiftWt (a:ℤ)).Qa.map q=((Qd a (fun j=>q (Qe (k+2) j))).O k).hom ((Q4 (VI P.primeCompl) (Zm k)).O 1):=(by change (((Qd a (Qe (k+2))).O k).hom ((Q4 (M1.Qu (k+2)) (Zm k)).O 1)).map q=_;rw[Uu,ZA,ZA,ZU,Wg]);have hD:((((QG a (k+2)).O (k+1)).hom ((QP (k+2) (Zm k) (Zm k)).O 1)).shiftWt (a:ℤ)).Qa.map q=((Qd a (fun j=>q (Qe (k+2) j))).O (k+1)).hom ((Q4 (VI P.primeCompl) (Zm k)).O 1):=(by change (((Qd a (Qe (k+2))).O (k+1)).hom ((Q4 (M1.Qu (k+2)) (Zm k)).O 1)).map q=_;rw[Uu,ZA,ZA,ZU,Wg]);refine Jr hC hD _ _ ?_ ?_ ?_ n y
 ·exact JD q (Qd a (Qe (k+2))) (Q4 (M1.Qu (k+2)) (Zm k))
   (ZU q a (Qe (k+2))) (Wg q (Zm k)) k 1
 ·exact JD q (Qd a (Qe (k+2))) (Q4 (M1.Qu (k+2)) (Zm k))
   (ZU q a (Qe (k+2))) (Wg q (Zm k)) (k+1) 1
 ·let w:=Fin (a*(k+2)+(k+2)-1) ⊕ Fin (a*(k+2)+1)
  refine heq_of_eq (funext fun (c:(Fin (k+1)->w)×(Fin 1->Unit))=>
   funext fun (a':(Fin k->w)×(Fin 1->Unit))=>?_)
  change q ((Q0.Qi (piGMap k (Kb ha (Qe (k+2)))) ((Q4 (M1.Qu (k+2)) (Zm k)).O 1)).Q3 c a')=(Q0.Qi (piGMap k (Kb ha (fun j=>q (Qe (k+2) j)))) ((Q4 (VI P.primeCompl) (Zm k)).O 1)).Q3 c a';simp only[Q0.Qi,piGMap,Q0.comp,piRawGMap];split_ifs with h1 h2 h2
  ·rw[XC]
   refine VR rfl fun (x:Fin (k+1)->w) _=>?_
   rw[XI];congr 1
   ·rw[XI];congr 1
    ·split_ifs with h3 h4 h4
     ·exact qE q
     ·exact (h4 h3).elim
     ·exact (h3 h4).elim
     ·exact VZ q
    ·cases x (last k) <;> simp[Kb,WB]
   ·exact X4 (X4 (eq_of_heq (J9 q (Qd a (Qe (k+2))) (ZU q a (Qe (k+2))) (k+1))) x) c.1
  ·exact (h2 h1).elim
  ·exact (h1 h2).elim
  ·exact VZ q
lemma UN {a k:ℕ} (ha:1<=a) (z:ZL a (k+2)) (vd:ZK a (k+2) (XE 2 k)):(Yu (VD (k:=k) ha vd)).tot.ZR:=by
 apply JN;intro I hI;apply J0;intro P _ v;apply ZS;intro n hn;apply JS _ _ _ n hn;apply Zy;let q:M1.Qu (k+2)→ₐ[VP] VI P.primeCompl:=IsScalarTower.toAlgHom VP (M1.Qu (k+2)) (VI P.primeCompl);have hu:∃ j:Fin (k+2+1),IsUnit (q (MvPolynomial.X j)):=ZC hI P v;have y:=J5 (Un (B:=VI P.primeCompl) ha (XE 2 k) z vd q hu) n;have hC:((((QG a (k+2)).O (k+1)).hom ((QP (k+2) (Zm k) (Zm k)).O 1)).shiftWt (a:ℤ)).Qa.map q=((Qd a (fun j=>q (Qe (k+2) j))).O (k+1)).hom ((Q4 (VI P.primeCompl) (Zm k)).O 1):=(by change (((Qd a (Qe (k+2))).O (k+1)).hom ((Q4 (M1.Qu (k+2)) (Zm k)).O 1)).map q=_;rw[Uu,ZA,ZA,ZU,Wg])
 have hD:((((QG a (k+2)).O (k+1)).hom (((YQ (b:=k+2) ha).shiftWt (a:ℤ)).O (k+1))).shiftWt (a:ℤ)).Qa.map q=((Qd a (fun j=>q (Qe (k+2) j))).O (k+1)).hom
    ((Qf ha (fun j=>q (Qe (k+2) j))).O (k+1)):=by
  change (((Qd a (Qe (k+2))).O (k+1)).hom ((Qf ha (Qe (k+2))).O (k+1))).map q=_;rw[Uu,ZA,ZA,ZU,Kv]
 refine Jr hC hD _ _ ?_ ?_ ?_ n y
 ·exact JD q (Qd a (Qe (k+2))) (Q4 (M1.Qu (k+2)) (Zm k))
   (ZU q a (Qe (k+2))) (Wg q (Zm k)) (k+1) 1
 ·exact JD q (Qd a (Qe (k+2))) (Qf ha (Qe (k+2)))
   (ZU q a (Qe (k+2))) (Kv q ha (Qe (k+2))) (k+1) (k+1)
 ·let w:=Fin (a*(k+2)+(k+2)-1) ⊕ Fin (a*(k+2)+1);let d:=w ⊕ Unit
  refine heq_of_eq (funext fun (c:(Fin (k+1)->w)×(Fin (k+1)->d))=>
   funext fun (a':(Fin (k+1)->w)×(Fin 1->Unit))=>?_)
  change q (if c.1=a'.1 then QH ha (XE 2 k) vd c.2 else 0)=if c.1=a'.1 then q (QH ha (XE 2 k) vd c.2) else 0
  by_cases h:c.1=a'.1
  ·rw[Xc h,Xc h]
  ·rw[X1 h,X1 h,VZ]
lemma UO {a k:ℕ} (ha:1<=a) (w:ZL a (k+2)):(Yu (VE (k:=k) ha)).tot.ZR:=by
 apply JN;intro I hI;apply J0;intro P _ e;apply ZS;intro n hn;apply JS _ _ _ n hn;apply Zy;let q:M1.Qu (k+2)→ₐ[VP] VI P.primeCompl:=IsScalarTower.toAlgHom VP (M1.Qu (k+2)) (VI P.primeCompl);have hu:∃ j:Fin (k+2+1),IsUnit (q (Qe (k+2) j)):=ZC hI P e
 have f:=J5
  (Uy (B:=VI P.primeCompl) ha w (fun j=>q (Qe (k+2) j)) hu) n
 have hC:(((QG a (k+2)).O (k+1)).shiftWt (a:ℤ)).Qa.map q=(Qd a (fun j=>q (Qe (k+2) j))).O (k+1):=(by change ((Qd a (Qe (k+2))).O (k+1)).map q=_;rw[ZA,ZU])
 have hD:((((QG a (k+2)).O (k+1)).hom (((YQ (b:=k+2) ha).shiftWt (a:ℤ)).O (k+1))).shiftWt (a:ℤ)).Qa.map q=((Qd a (fun j=>q (Qe (k+2) j))).O (k+1)).hom
    ((Qf ha (fun j=>q (Qe (k+2) j))).O (k+1)):=by
  change (((Qd a (Qe (k+2))).O (k+1)).hom ((Qf ha (Qe (k+2))).O (k+1))).map q=_;rw[Uu,ZA,ZA,ZU,Kv]
 refine Jr hC hD _ _ ?_ ?_ ?_ n f
 ·exact J9 q (Qd a (Qe (k+2))) (ZU q a (Qe (k+2))) (k+1)
 ·exact JD q (Qd a (Qe (k+2))) (Qf ha (Qe (k+2)))
   (ZU q a (Qe (k+2))) (Kv q ha (Qe (k+2))) (k+1) (k+1)
 ·let z:=Fin (a*(k+2)+(k+2)-1) ⊕ Fin (a*(k+2)+1);let d:=z ⊕ Unit
  refine heq_of_eq (funext fun (c:(Fin (k+1)->z)×(Fin (k+1)->d))=>
   funext fun (a':Fin (k+1)->z)=>?_)
  have v:∀(y:d) (p₁ p₂:z),q (Qz ha (Qe (k+2)) y p₁ p₂)=Qz ha (fun j=>q (Qe (k+2) j)) y p₁ p₂:=fun y p₁ p₂=>by
   rcases y with (y|⟨⟩)
   ·cases y with
    | inl m=>
     cases p₁ <;> cases p₂ <;> simp[Qz]
     ·split_ifs <;> simp[WB]
     ·split_ifs <;> simp[WB]
    | inr k'=>
     cases p₁ <;> cases p₂ <;> simp[Qz];congr 1 <;> (split_ifs <;> simp[WB])
   ·simp[Qz]
  change q ((adjDivGMap (k+1) (ZM ha (Qe (k+2)))).Q3 c a')=(adjDivGMap (k+1) (ZM ha (fun j=>q (Qe (k+2) j)))).Q3 c a';simp only[adjDivGMap,Q0.comp,XC,XI]
  refine VR rfl fun (x:(Fin (k+1)->z)×(Fin (k+1)->d)) _=>?_
  congr 1
  ·exact X4 (X4 (eq_of_heq (JD q (Qd a (Qe (k+2))) (Qf ha (Qe (k+2))) (ZU q a (Qe (k+2))) (Kv q ha (Qe (k+2))) (k+1) (k+1))) c) x
  ·have hL:=JG (k+1) (ZM ha (Qe (k+2))) x.2 a' x.1;have hR:=JG (k+1) (ZM ha (fun j=>q (Qe (k+2) j))) x.2 a' x.1;change q ((Z0 (k+1) (ZM ha (Qe (k+2)))).Q3 x.2 (a',x.1))=(Z0 (k+1) (ZM ha (fun j=>q (Qe (k+2) j)))).Q3 x.2 (a',x.1);rw[hL,hR,Xg,map_prod];congr 1;refine Xj rfl fun t _=>v _ _ _
lemma UP {a k:ℕ} (ha:1<=a) (z:ZL a (k+2)):(Yu (VF (k:=k) ha)).tot.ZR:=by
 apply JN;intro I hI;apply J0;intro P _ v;apply ZS;intro n _;apply Zy;let q:M1.Qu (k+2)→ₐ[VP] VI P.primeCompl:=IsScalarTower.toAlgHom VP (M1.Qu (k+2)) (VI P.primeCompl);have hu:∃ j:Fin (k+2+1),IsUnit (q (Qe (k+2) j)):=ZC hI P v
 have y:=J5
  (Uo (B:=VI P.primeCompl) ha z (fun j=>q (Qe (k+2) j)) hu) n
 have hC:((QG a (k+2)).O (k+2)).Qa.map q=(Qd a (fun j=>q (Qe (k+2) j))).O (k+2):=(by change ((Qd a (Qe (k+2))).O (k+2)).map q=_;rw[ZA,ZU]);have hD:(((QG a (k+2)).O (k+1)).shiftWt (a:ℤ)).Qa.map q=(Qd a (fun j=>q (Qe (k+2) j))).O (k+1):=(by change ((Qd a (Qe (k+2))).O (k+1)).map q=_;rw[ZA,ZU]);refine Jr hC hD _ _ ?_ ?_ ?_ n y
 ·exact J9 q (Qd a (Qe (k+2))) (ZU q a (Qe (k+2))) (k+2)
 ·exact J9 q (Qd a (Qe (k+2))) (ZU q a (Qe (k+2))) (k+1)
 ·let w:=Fin (a*(k+2)+(k+2)-1) ⊕ Fin (a*(k+2)+1)
  refine heq_of_eq (funext fun (c:Fin (k+1)->w)=>
   funext fun (a':Fin (k+2)->w)=>?_)
  change q ((piGMap (k+1) (Kb ha (Qe (k+2)))).Q3 c a')=(piGMap (k+1) (Kb ha (fun j=>q (Qe (k+2) j)))).Q3 c a';simp only[piGMap,Q0.comp,piRawGMap,XC,XI]
  refine VR rfl fun (x:Fin (k+2)->w) _=>?_
  congr 1
  ·congr 1
   ·split_ifs with h1 h2 h2
    ·exact qE q
    ·exact (h2 h1).elim
    ·exact (h1 h2).elim
    ·exact VZ q
   ·cases x (last (k+1)) <;> simp[Kb,WB]
  ·exact X4 (X4 (eq_of_heq (J9 q (Qd a (Qe (k+2))) (ZU q a (Qe (k+2))) (k+2))) x) a'
lemma UQ {a k:ℕ} (ha:1<=a) (Hm:ZL a (k+2)):(Yu (Vm (k:=k) ha)).tot.ZR:=by
 apply JN;intro I hI;apply J0;intro P _ Ht;let S:=P.primeCompl;let Hj:=VI S;let o:M1.Qu (k+2)→ₐ[VP] Hj:=IsScalarTower.toAlgHom VP (M1.Qu (k+2)) Hj;have hu:∃ j:Fin (k+2+1),IsUnit (o (Qe (k+2) j)):=ZC hI P Ht;apply Qj.isQis_of_bijective;intro n
 by_cases Hh:n<=0
 ·
  have hf:(Vm (k:=k) ha).f n=(Q2 (W5 (k:=k) ha Hh).symm).comp (Q2 (Qg (Z6 a k) Hh)):=(by change (if h1:n<=0 then (Q2 (W5 (k:=k) ha h1).symm).comp (Q2 (Qg (Z6 a k) h1)) else if h2:n=1 then _ else Q6.zero _ _)=_;rw[X6 Hh]);let g:Q6 ((K0 (k:=k) ha).obj n) ((K1 a k).obj n):=(Q2 (Qg (Z6 a k) Hh).symm).comp (Q2 (W5 (k:=k) ha Hh));refine Function.bijective_iff_has_inverse.2 ⟨map S g.QM,?_,?_⟩
  ·intro x;change map S g.QM (map S ((Vm (k:=k) ha).f n).QM x)=x;rw[hf];refine induction_on (fun m s=>?_) x;rw[VU,VU];simp only[g,Q6.comp_apply,Qv,QC]
  ·intro y;change map S ((Vm (k:=k) ha).f n).QM (map S g.QM y)=y;rw[hf];refine induction_on (fun m s=>?_) y;rw[VU,VU];simp only[g,Q6.comp_apply,Qv,QC]
 ·by_cases h7:n=1
  ·
   subst h7;let uP:Fin (k+2+1)->Hj:=fun j=>o (Qe (k+2) j);have H7:=Kd (B:=Hj) ha Hm (k+2) uP hu;have hC:((QG a (k+2)).O (k+2)).Qa.map o=(Qd a uP).O (k+2):=(by change ((Qd a (Qe (k+2))).O (k+2)).map o=_;rw[ZA,ZU]);have hU:((QP (k+2) 0 (a:ℤ)).O (k+2)).Qa.map o=(Q4 Hj 0).O (k+2):=(by change ((Q4 (M1.Qu (k+2)) 0).O (k+2)).map o=_;rw[ZA,Wg]);let p:=Zv.O (k+2) (Yf (b:=k+2) ha);have Hc:(Zv.W (QP (k+2) 0 (a:ℤ)) (k+2)).Qb.comp p.Qb=p.Qb.comp (Zv.W (QG a (k+2)) (k+2)).Qb:=Z8 (k+2) (Yf (b:=k+2) ha).Qb
   let h:=ZH ((QP (k+2) 0 (a:ℤ)).O (k+2))
    (Zv.W (QP (k+2) 0 (a:ℤ)) (k+2)) (QZ _ _)
   let e:QD (Z6 a k) h:=Wn (QZ _ _) (QZ _ _) p Hc
   have Ha:ZP (Qq S e) 0:=by
    apply Zy;refine Jr hC hU _ _ ?_ ?_ ?_ 0 H7
    ·exact J9 o (Qd a (Qe (k+2))) (ZU o a (Qe (k+2))) (k+2)
    ·exact J9 o (Q4 (M1.Qu (k+2)) 0) (Wg o 0) (k+2)
    ·let Hz:=Fin (a*(k+2)+(k+2)-1) ⊕ Fin (a*(k+2)+1)
     refine heq_of_eq (funext fun (c:Fin (k+2)->Unit)=>
      funext fun (a':Fin (k+2)->Hz)=>?_)
     change o (∏ t:Fin (k+2),(Kb ha (Qe (k+2))).Q3 (c t) (a' t))=∏ t:Fin (k+2),(Kb ha uP).Q3 (c t) (a' t);rw[map_prod]
     refine Xj rfl fun t _=>?_
     cases a' t <;> simp[Kb,WB,uP]
   let u0:Zo ((QP (k+2) 0 (a:ℤ)).O (k+2)).Qa 0:=⟨fun _=>(),by simp[Z5.O,Q7.O,QP,Q4]⟩
   let H9:(h.obj 0).carrier→ₗ[M1.Qu (k+2)] (QB (k+2) ((a*(k+2):ℕ):ℤ)).carrier:=
    {toFun:=fun v=>v.1 u0
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
   let H0:(QB (k+2) ((a*(k+2):ℕ):ℤ)).carrier→ₗ[M1.Qu (k+2)] (h.obj 0).carrier:=
    {toFun:=fun r=>⟨fun _=>r,by
      funext y;have Hw:∀(x:Zo ((QP (k+2) 0 (a:ℤ)).O (k+2)).Qa 0),x=u0:=fun x=>VW (funext fun _=>rfl);let r':M1.Qu (k+2):=r;change (∑ x:Zo ((QP (k+2) 0 (a:ℤ)).O (k+2)).Qa 0,(Zv.W (QP (k+2) 0 (a:ℤ)) (k+2)).Qb.Q3 y.1 x.1*r')=r';rw[VS u0]
      ·let y':Fin (k+2)->(Q4 (M1.Qu (k+2)) 0).ι:=y.1;let u0':Fin (k+2)->(Q4 (M1.Qu (k+2)) 0).ι:=u0.1;change (W (Q4 (M1.Qu (k+2)) 0) (k+2)).Q3 y' u0'*r'=r';simp only[W];trans (((factorial (k+2):VP)⁻¹•∑ _:VJ (Fin (k+2)),(1:M1.Qu (k+2)))*r')
       ·congr 2
        refine VR rfl fun σ _=>?_
        split_ifs with heq
        ·have h8:V (C:=Q4 (M1.Qu (k+2)) 0) σ u0'=1:=by
          simp[V,Q4,Wo]
         rw[h8,qE]
        ·exact (heq (funext fun _=>rfl)).elim
       simp only[qd,XP,js,Xn,XL,VX,eq_natCast];have hfac':algebraMap VP (M1.Qu (k+2)) (factorial (k+2):VP)⁻¹*(factorial (k+2):M1.Qu (k+2))=1:=(by rw[<-jV (algebraMap VP (M1.Qu (k+2))),<-XI,qy (Nat.cast_ne_zero.2 (qf (k+2))),qE]);linear_combination r'*hfac'
      ·intro x _ h6;exact (h6 (Hw x)).elim
      ·intro h5;exact (h5 (VQ _)).elim⟩
     map_add':=fun _ _=>VW (funext fun _=>rfl)
     map_smul':=fun _ _=>VW (funext fun _=>rfl) }
   have Ho:∀ r,H9 (H0 r)=r:=fun _=>rfl
   have Hn:∀ v,H0 (H9 v)=v:=fun v=>VW (funext fun x=>by
    have hx:x=u0:=VW (funext fun _=>rfl)
    rw[hx];rfl)
   have H2:∀ v,H9 ((e.f 0).QM v)=(J7 (k:=k) ha).QM v:=fun _=>rfl
   have H6:Surjective (map S (J7 (k:=k) ha).QM):=by
    intro y
    have Hl:(Qp S h).d 0 (0+1) (map S H0 y)=0:=by
     refine induction_on (fun r s=>?_) y;rw[VU];change map S (h.d 0 1).QM (mk (H0 r) s)=0;rw[VU]
     have h0:(h.d 0 1).QM (H0 r)=0:=VW (funext fun c=>by
      exfalso;have:=c.2;simp[Z5.O,Q7.O,QP,Q4] at this)
     rw[h0,Xh]
    obtain ⟨x,_,z,hz⟩:=Ha.1 (map S H0 y) Hl
    have h3:(Qp S h).d (0-1) 0 z=0:=by
     refine induction_on (fun v s=>?_) z;change map S (h.d (-1) 0).QM (mk v s)=0;rw[VU]
     have h0:v=0:=VW (funext fun c=>by
      exfalso;have:=c.2;simp[Z5.O,Q7.O,QP,Q4] at this)
     rw[h0,VZ,Xh]
    rw[h3] at hz;have Hy:map S H0 y=(Qq S e).f 0 x:=sub_eq_zero.1 hz.symm;refine ⟨x,?_⟩;have h1:=VV (map S H9) Hy.symm;have hL:map S H9 ((Qq S e).f 0 x)=map S (J7 (k:=k) ha).QM x:=(by refine induction_on (fun v s=>?_) x;change map S H9 (map S (e.f 0).QM (mk v s))=_;rw[VU,VU,VU,H2]);have hR:map S H9 (map S H0 y)=y:=(by refine induction_on (fun r s=>?_) y;rw[VU,VU,Ho]);rw[hL,hR] at h1;exact h1
   have Hb:∀ x,map S (J7 (k:=k) ha).QM x=0 →
     ∃ w,map S ((Z6 a k).d (-1) 0).QM w=x:=by
    intro x h4
    have Hr:(Qp S (Z6 a k)).d 0 (0+1) x=0:=by
     refine induction_on (fun v s=>?_) x;change map S ((Z6 a k).d 0 1).QM (mk v s)=0;rw[VU]
     have h0:((Z6 a k).d 0 1).QM v=0:=VW (funext fun c=>by
      exfalso
      have hB:((QG a (k+2)).Qa.O (k+2)).deg c.1<=0:=by
       have h1:∀ t:Fin (k+2),(QG a (k+2)).Qa.deg (c.1 t)<=0:=fun t=>by
        cases c.1 t <;> simp[QG,Qd]
       simpa [Q7.O] using qx (s:=univ) (fun t _=>h1 t)
      have hc:((QG a (k+2)).Qa.O (k+2)).deg c.1=1:=c.2
      omega)
     rw[h0,Xh]
    have hA:(Qq S e).f 0 x=0:=by
     have h1:map S H0 (map S (J7 (k:=k) ha).QM x)=(Qq S e).f 0 x:=(by refine induction_on (fun v s=>?_) x;change map S H0 (map S (J7 (k:=k) ha).QM (mk v s))=map S (e.f 0).QM (mk v s);rw[VU,VU,VU,<-H2,Hn]);rw[<-h1,h4,VZ]
    exact Ha.2 x Hr ⟨0,by rw[VZ,hA]⟩
   have h9:(Vm (k:=k) ha).f 1=(Q2 (WD (k:=k) ha).symm).comp
      ((Qs.desc ((Z6 a k).d (-1) 0) (J7 (k:=k) ha) (Wc (k:=k) ha)).comp (Q2 (ZT (Z6 a k)))):=by
    change (if h1:(1:ℤ)<=0 then absurd h1 (by omega) else if h2:(1:ℤ)=1 then
      (Q2 (WE (k:=k) ha h2).symm).comp
       ((Qs.desc ((Z6 a k).d (-1) 0) (J7 (k:=k) ha) (Wc (k:=k) ha)).comp (Q2 (ZJ (Z6 a k) h2)))
     else Q6.zero _ _)=_
    rw[X7 (by omega),X6 rfl];rfl
   have H4:Bijective (map S (Q2 (ZT (Z6 a k))).QM):=by
    refine Function.bijective_iff_has_inverse.2
     ⟨map S (Q2 (ZT (Z6 a k)).symm).QM,?_,?_⟩
    ·intro x;refine induction_on (fun m s=>?_) x;rw[VU,VU,Qv,QC]
    ·intro y;refine induction_on (fun m s=>?_) y;rw[VU,VU,Qv,QC]
   have H5:Bijective (map S (Q2 (WD (k:=k) ha).symm).QM):=by
    refine Function.bijective_iff_has_inverse.2
     ⟨map S (Q2 (WD (k:=k) ha)).QM,?_,?_⟩
    ·intro x;refine induction_on (fun m s=>?_) x;rw[VU,VU,Qv,QC]
    ·intro y;refine induction_on (fun m s=>?_) y;rw[VU,VU,Qv,QC]
   have H8:Bijective (map S (Qs.desc ((Z6 a k).d (-1) 0) (J7 (k:=k) ha) (Wc (k:=k) ha)).QM):=by
    let Hk:=Qs.mk ((Z6 a k).d (-1) 0);let desc:=Qs.desc ((Z6 a k).d (-1) 0) (J7 (k:=k) ha) (Wc (k:=k) ha)
    have l:∀ x,map S desc.QM (map S Hk.QM x)=map S (J7 (k:=k) ha).QM x:=fun x=>by
     refine induction_on (fun v s=>?_) x;rw[VU,VU,VU];rfl
    have u:Surjective (map S Hk.QM):=fun q=>by
     refine induction_on (fun m s=>?_) q;obtain ⟨v,hv⟩:=zl (range ((Z6 a k).d (-1) 0).QM) m;exact ⟨mk v s,by rw[VU];exact VV (fun z=>mk z s) hv⟩
    constructor
    ·intro q₁ q₂ hq;obtain ⟨Hq,rfl⟩:=u q₁;obtain ⟨Hp,rfl⟩:=u q₂;have H1:map S (J7 (k:=k) ha).QM (Hq-Hp)=0:=(by rw[qj,<-l,<-l,hq,q9]);obtain ⟨w,hw⟩:=Hb (Hq-Hp) H1;rw[<-sub_eq_zero,<-qj,<-hw];refine induction_on (fun m s=>?_) w;rw[VU,VU];have h0:Hk.QM (((Z6 a k).d (-1) 0).QM m)=0:=(qQ _).2 ⟨m,rfl⟩;rw[h0,Xh]
    ·intro y;obtain ⟨x,hx⟩:=H6 y;exact ⟨map S Hk.QM x,(l x).trans hx⟩
   have Hi:((Qq S (Vm (k:=k) ha)).f 1:_->_)=(map S (Q2 (WD (k:=k) ha).symm).QM)∘((map S (Qs.desc ((Z6 a k).d (-1) 0) (J7 (k:=k) ha) (Wc (k:=k) ha)).QM)∘(map S (Q2 (ZT (Z6 a k))).QM)):=(by funext x;change map S ((Vm (k:=k) ha).f 1).QM x=_;rw[h9,Qr,Qr];rfl);rw[Hi];exact H5.comp (H8.comp H4)
  ·
   have Hx:1 < n:=by omega
   have Hf:Subsingleton ((K1 a k).obj n).carrier:=(by have Hg:(K1 a k).obj n=JA (k+2):=YD (Z6 a k) Hx;rw[Hg];infer_instance);have H1:Subsingleton ((K0 (k:=k) ha).obj n).carrier:=(by have Hg:(K0 (k:=k) ha).obj n=JA (k+2):=V7 (k:=k) ha Hx;rw[Hg];infer_instance)
   have Hs:Subsingleton ((Qp S (K1 a k)).obj n):=⟨fun x y=>by
    refine induction_on₂ (fun He Hd Hv Hu=>?_) x y
    rw[Hf.elim He 0,Hf.elim Hd 0,Xh,Xh]⟩
   have H7:Subsingleton ((Qp S (K0 (k:=k) ha)).obj n):=⟨fun x y=>by
    refine induction_on₂ (fun He Hd Hv Hu=>?_) x y
    rw[H1.elim He 0,H1.elim Hd 0,Xh,Xh]⟩
   exact ⟨fun x y _=>Hs.elim x y,fun y=>⟨0,H7.elim _ y⟩⟩
lemma KE {a k:ℕ} (ha:1<=a) (q:ZL a (k+2)) (vd:ZK a (k+2) (XE 2 k)):(Js (K0 (k:=k) ha)).tot.IsExact:=by have h5:(Js (K5 a k)).tot.IsExact:=KD a k;have h4:(Js (K4 a k)).tot.IsExact:=Zt.isExact_of_isQis_right (UM ha q) h5;have h3:(Js (K3 (k:=k) ha)).tot.IsExact:=Zt.isExact_of_isQis_right (UN ha q vd) h4;have h2:(Js (K2 a k)).tot.IsExact:=Zt.isExact_of_isQis_left (UO ha q) h3;have h1:(Js (K1 a k)).tot.IsExact:=Zt.isExact_of_isQis_left (UP ha q) h2;exact Zt.isExact_of_isQis_right (UQ ha q) h1
lemma Ky {a k:ℕ} (ha:1<=a) (c:ZL a (k+2)) (vd:ZK a (k+2) (XE 2 k)):Bijective (Zc (J7 (k:=k) ha)):=by
 have e:Bijective (Zc ((K0 (k:=k) ha).d 0 1)):=by
  apply K7 (XE 1 (k+1)) (K0 (k:=k) ha)
  ·have h2:(K0 (k:=k) ha).obj 2=JA (k+2):=V7 (k:=k) ha (by omega);rw[h2];infer_instance
  ·intro q hq;have w:(K0 (k:=k) ha).obj q=(Z6 a k).obj q:=W5 (k:=k) ha (by omega);rw[w];apply WV;intro l;rcases l with ⟨x,hx⟩
   have z:((QG a (k+2)).O (k+2)).wt x=((QG a (k+2)).O (k+2)).Qa.deg x:=by
    simp only[Z5.O,Q7.O]
    refine VR rfl fun t _=>?_
    cases x t <;> simp[QG,Qd]
   rw[z,hx]
   have m:-((k+2:ℕ):ℤ)<=q:=by
    rw[<-hx]
    have h1:∀ t:Fin (k+2),(-1:ℤ)<=(QG a (k+2)).Qa.deg (x t):=fun t=>by
     cases x t <;> simp[QG,Qd]
    simpa [Z5.O,Q7.O] using qx (s:=univ) (fun t _=>h1 t)
   exact ⟨m,hq⟩
  ·have w:(K0 (k:=k) ha).obj 0=(Z6 a k).obj 0:=W5 (k:=k) ha (le_refl 0);rw[w];exact Kj _ _ _ 0
  ·have w:(K0 (k:=k) ha).obj 1=QB (k+2) ((a*(k+2):ℕ):ℤ):=WD (k:=k) ha;rw[w];exact WG _
  ·have w:(K0 (k:=k) ha).obj 0=(Z6 a k).obj 0:=W5 (k:=k) ha (le_refl 0);rw[w];exact Ki (XE 1 (k+1)) _ _ _ 0
  ·exact KE ha c vd
 let c0:=Zc (Q2 (W5 (a:=a) (k:=k) ha (le_refl 0)));let f:=Zc (Q2 (W5 (a:=a) (k:=k) ha (le_refl 0)).symm);let c1:=Zc (Q2 (WD (a:=a) (k:=k) ha));let h:=Zc (Q2 (WD (a:=a) (k:=k) ha).symm)
 have b:Bijective f:=Function.bijective_iff_has_inverse.2 ⟨c0,fun x=>VW (by simp only[c0,f,Zc];exact (Qv _ _ _).trans (QC _ _)),
  fun y=>VW (by simp only[c0,f,Zc];exact (Qv _ _ _).trans (QC _ _))⟩
 have j:Bijective c1:=Function.bijective_iff_has_inverse.2 ⟨h,fun x=>VW (by simp only[c1,h,Zc];exact (Qv _ _ _).trans (QC _ _)),
  fun y=>VW (by simp only[c1,h,Zc];exact (Qv _ _ _).trans (QC _ _))⟩
 have g:(Zc (J7 (k:=k) ha):_->_)=c1∘(Zc ((K0 (k:=k) ha).d 0 1))∘f:=by
  funext v;apply VW
  change (J7 (k:=k) ha).QM v.1=(Q2 (WD (k:=k) ha)).QM
    (((K0 (k:=k) ha).d 0 1).QM ((Q2 (W5 (k:=k) ha (le_refl 0)).symm).QM v.1))
  rw[Vo (k:=k) ha];simp only[Q6.comp_apply,Qv,QC]
 rw[g];exact j.comp (e.comp b)
end FiveArrowChain
lemma Zr (b:ℕ) (s:Fin (b+1)→₀ℕ) (c:VP):Qy b (MvPolynomial.monomial s c)=((2:VP)^(s.sum fun _ e=>e))•MvPolynomial.monomial s c:=by
 rw[MvPolynomial.monomial_eq,XI,<-jc,AlgEquiv.commutes,Finsupp.prod_fintype _ _ (fun _=>zf _),map_prod]
 have z:(∏ i:Fin (b+1),Qy b ((MvPolynomial.X i)^s i))=((2:VP)^(∑ i:Fin (b+1),s i))•∏ i:Fin (b+1),(MvPolynomial.X i:M1.Qu b)^s i:=by
  have q:∀(T:Finset (Fin (b+1))),(∏ i∈T,Qy b ((MvPolynomial.X i)^s i))=((2:VP)^(∑ i∈T,s i))•∏ i∈T,(MvPolynomial.X i:M1.Qu b)^s i:=by
   intro T
   induction T using cons_induction with
   | empty=>simp
   | cons i T hi ih=>
    rw[qu,qu,XH,ih,zw,Uk,qD,<-MvPolynomial.C_pow,<-jc,<-VX,smul_mul_smul_comm,qS]
  exact q univ
 rw[z,qw,q6 _ _ (fun _=>rfl),jc]
lemma JY (b d:ℕ) (f:M1.Qu b):(QB b (d:ℤ)).τ f=f<->f.IsHomogeneous d:=by
 have q:(QB b (d:ℤ)).τ f=f<->Qy b f=((2:VP)^d)•f:=by
  change (2:VP)^(-(d:ℤ))•Qy b f=f<->Qy b f=((2:VP)^d)•f;constructor
  ·intro h
   have h1:=VV (((2:VP)^(d:ℤ))•·) h
   rw[Xl,<-zpow_add₀ (by norm_num:(2:VP)≠0),add_neg_cancel,zpow_zero,Xu,
    zpow_natCast] at h1
   exact h1
  ·intro h
   rw[h,<-zpow_natCast,Xl,<-zpow_add₀ (by norm_num:(2:VP)≠0),neg_add_cancel,
    zpow_zero,Xu]
 rw[q]
 have z:∀(s:Fin (b+1)→₀ℕ),(Qy b f).coeff s=(2:VP)^(s.sum fun _ e=>e)*f.coeff s:=fun s=>by
  conv_lhs=>rw[f.as_sum,XC]
  rw[qt];rw[VS s]
  ·rw[Zr,qh,XD,Xc rfl,XV]
  ·intro t _ a;rw[Zr,qh,XD,X1 a,X8]
  ·intro y;rw[MvPolynomial.notMem_support_iff.1 y,MvPolynomial.monomial_zero,VZ,qP]
 constructor
 ·intro h s hs;have hc:=VV (MvPolynomial.coeff s) h;rw[z s,qh,XV] at hc;have v:(2:VP)^(s.sum fun _ e=>e)=(2:VP)^d:=mul_right_cancel₀ hs hc
  have j:(2:ℝ)^(s.sum fun _ e=>e)=(2:ℝ)^d:=by
   have:=VV norm v
   simpa [norm_pow] using this
  have c:(s.sum fun _ e=>e)=d:=(StrictMono.injective (pow_right_strictMono₀ (by norm_num:(1:ℝ) < 2))) j
  rwa [Jn]
 ·intro h;ext s;rw[z s,qh,XV]
  by_cases hs:f.coeff s=0
  ·rw[hs,Xe,Xe]
  ·have w:=h hs;rw[Jn] at w;rw[w]
lemma WU (b:ℕ) {f:M1.Qu b} (hf:f.IsHomogeneous 0):f=MvPolynomial.C (f.coeff 0):=by
 ext s;rw[zR];split_ifs with h0
 ·rw[<-h0]
 ·by_contra hne
  have q:=hf hne;rw[Jn] at q;apply h0;ext i;rw[w3]
  have z:∑ j:Fin (b+1),s j=0:=by simpa [q6] using q
  exact (jR ((zT (fun j _=>zt (s j)) (VQ i)).trans (le_of_eq z))).symm
def QX {n b:ℕ} (t:Fin b->Fin n):Fin n→₀ℕ:=∑ i:Fin b,Finsupp.single (t i) 1
lemma Ur {n b:ℕ} (t:Fin b->Fin n):(QX t).sum (fun _ e=>e)=b:=by
 rw[q6 _ _ (fun _=>rfl)];simp only[QX,jm,qJ];rw[X9]
 simp
lemma YS {n b:ℕ} (t:Fin b->Fin n) (q:VJ (Fin b)):QX (t∘q)=QX t:=by simp only[QX,Function.comp_apply];exact q7 q (fun i=>Finsupp.single (t i) 1)
lemma Yh {n b:ℕ} (z q:Fin b->Fin n):QX z=QX q<->∃ w:VJ (Fin b),z∘w=q:=by
 constructor
 ·intro h
  have v:∀ j:Fin n,(univ.filter (fun i:Fin b=>z i=j)).card=(univ.filter (fun i:Fin b=>q i=j)).card:=fun j=>by
   have hj:=Finsupp.ext_iff.1 h j
   simpa [QX,jm,qJ,Finset.sum_boole] using hj
  have y:∀ j:Fin n,Nonempty ({i:Fin b // q i=j}≃{i:Fin b // z i=j}):=fun j=>Fintype.card_eq.1 (by
    rw[zS,zS,v j])
  let e:∀ j:Fin n,{i:Fin b // q i=j}≃{i:Fin b // z i=j}:=fun j=>Classical.choice (y j)
  let w:VJ (Fin b):=
   {toFun:=fun i=>(e (q i) ⟨i,rfl⟩).1
    invFun:=fun i=>((e (z i)).symm ⟨i,rfl⟩).1
    left_inv:=fun i=>by
     dsimp only;have h1:z (e (q i) ⟨i,rfl⟩).1=q i:=(e (q i) ⟨i,rfl⟩).2;have h3:=VV Subtype.val ((e (q i)).symm_apply_apply ⟨i,rfl⟩);have h4:∀(j:Fin n) (hj:j=q i) (x:{u:Fin b // z u=j}),((e j).symm x).1=((e (q i)).symm ⟨x.1,hj ▸ x.2⟩).1:=(by rintro _ rfl _;rfl);rw[h4 _ h1 ⟨_,rfl⟩];exact h3
    right_inv:=fun i=>by
     dsimp only;have h1:q ((e (z i)).symm ⟨i,rfl⟩).1=z i:=((e (z i)).symm ⟨i,rfl⟩).2;have h3:=VV Subtype.val ((e (z i)).apply_symm_apply ⟨i,rfl⟩);have h4:∀(j:Fin n) (hj:j=z i) (x:{u:Fin b // q u=j}),(e j x).1=(e (z i) ⟨x.1,hj ▸ x.2⟩).1:=(by rintro _ rfl _;rfl);rw[h4 _ h1 ⟨_,rfl⟩]
     exact h3 }
  exact ⟨w,funext fun i=>(e (q i) ⟨i,rfl⟩).2⟩
 ·rintro ⟨w,rfl⟩;exact (YS z w).symm
lemma Kt {n:ℕ}:∀(b:ℕ) (s:Fin n→₀ℕ),s.sum (fun _ e=>e)=b->∃ t:Fin b->Fin n,QX t=s:=by
 intro b
 induction b with
 | zero=>
  intro s hs;refine ⟨Fin.elim0,?_⟩;ext i;simp only[QX,Finset.univ_eq_empty,Finset.sum_empty,w3]
  have v:∑ j:Fin n,s j=0:=by simpa [q6] using hs
  exact (jR ((zT (fun j _=>zt (s j)) (VQ i)).trans (le_of_eq v))).symm
 | succ b ih=>
  intro s hs;have a:s≠0:=(by intro h0;subst h0;simp at hs)
  obtain ⟨q,c⟩:∃ q:Fin n,0 < s q:=by
   by_contra hall;push Not at hall
   exact a (Finsupp.ext fun j=>jR (hall j))
  let s':Fin n→₀ℕ:=s-Finsupp.single q 1
  have z:s'.sum (fun _ e=>e)=b:=by
   have w:s=s'+Finsupp.single q 1:=by
    ext j;simp only[s',zk,jM,qJ];split_ifs with h
    ·subst h;omega
    ·omega
   have h1:s.sum (fun _ e=>e)=s'.sum (fun _ e=>e)+(Finsupp.single q 1).sum (fun _ e=>e):=by
    rw[q6 _ _ (fun _=>rfl),q6 _ _ (fun _=>rfl),q6 _ _ (fun _=>rfl),<-Xf]
    exact VR rfl fun j _=>by rw[w,zk]
   have h2:(Finsupp.single q 1).sum (fun _ e=>e)=1:=by simp
   omega
  obtain ⟨t',y⟩:=ih s' z;refine ⟨Fin.snoc t' q,?_⟩;rw[QX,jy];simp only[Fin.snoc_castSucc,Fin.snoc_last];change QX t'+Finsupp.single q 1=s;rw[y];ext j;simp only[s',zk,jM,qJ];split_ifs with h
  ·subst h;omega
  ·omega
lemma Wh {n b:ℕ} (t:Fin b->Fin n):(∏ i:Fin b,(MvPolynomial.X (t i):VH (Fin n) VP))=MvPolynomial.monomial (QX t) 1:=by
 have q:∀(T:Finset (Fin b)),(∏ i∈T,(MvPolynomial.X (t i):VH (Fin n) VP))=MvPolynomial.monomial (∑ i∈T,Finsupp.single (t i) 1) 1:=by
  intro T
  induction T using cons_induction with
  | empty=>simp[MvPolynomial.monomial_zero']
  | cons i T hi ih=>
   rw[qu,XH,ih,MvPolynomial.X,MvPolynomial.monomial_mul,XR]
 exact q univ
lemma KP {a k:ℕ} (ha:1<=a) (Ha:ZL a (k+2)) (vd:ZK a (k+2) (XE 2 k)):BijOn (K6 a (k+2)) (MvPolynomial.homogeneousSubmodule (Fin (a*(k+2)+1)) VP (k+2):Set _) (MvPolynomial.homogeneousSubmodule (Fin (k+2+1)) VP (a*(k+2)):Set _):=by
 let b:=k+2;let q:(Fin b->Fin (a*b+1))->Zo ((QG a b).O b).Qa 0:=fun t=>⟨fun i=>Sum.inr (t i),by simp[Z5.O,Q7.O,QG,Qd]⟩
 have H1:Injective q:=fun Hy Hx h=>funext fun i=>by
  have:=X4 (VV Subtype.val h) i
  exact zP this
 have d:Surjective q:=fun ⟨x,hx⟩=>by
  have Hq:∀ i:Fin b,∃ j:Fin (a*b+1),x i=Sum.inr j:=fun i=>by
   cases hxi:x i with
   | inr j=>exact ⟨j,rfl⟩
   | inl m=>
    exfalso
    have Hu:∀ t:Fin b,(Qd a (Qe b)).deg (x t)<=0:=fun t=>by
     cases x t <;> simp[Qd]
    have h3:∑ t:Fin b,(Qd a (Qe b)).deg (x t)<=-1:=by
     rw[<-XY univ _ (VQ i)]
     have h1:(Qd a (Qe b)).deg (x i)=-1:=by rw[hxi];rfl
     have h2:∑ t∈univ.erase i,(Qd a (Qe b)).deg (x t)<=0:=Finset.sum_nonpos fun t _=>Hu t;omega
    change (∑ t:Fin b,(Qd a (Qe b)).deg (x t))=0 at hx;omega
  choose t ht using Hq
  exact ⟨t,VW (funext fun i=>(ht i).symm)⟩
 let c:(Fin b->Fin (a*b+1))≃Zo ((QG a b).O b).Qa 0:=ofBijective q ⟨H1,d⟩
 have H4:∀(v:W0 ((Z6 a k).obj 0)) (t:Fin b->Fin (a*b+1)),v.1.1 (q t)=MvPolynomial.C ((v.1.1 (q t)).coeff 0):=fun v t=>by
  apply WU b;rw[<-JY b 0];have Ho:=X4 (VV Subtype.val v.2) (q t)
  have H6:((QG a b).O b).wt (q t).1=0:=by simp[Z5.O,q,QG]
  change (2:VP)^(-((QG a b).O b).wt (q t).1)•Qy b (v.1.1 (q t))=v.1.1 (q t) at Ho;change (2:VP)^(-(0:ℤ))•Qy b (v.1.1 (q t))=v.1.1 (q t)
  rwa [H6] at Ho
 have H7:∀(v:W0 ((Z6 a k).obj 0)) (t:Fin b->Fin (a*b+1)) (σ:VJ (Fin b)),(v.1.1 (q (t∘σ))).coeff 0=(v.1.1 (q t)).coeff 0:=fun v t σ=>by
  have Hh:∀(x:Fin b->(Qd a (Qe b)).ι) (τ:VJ (Fin b)),(∀ i,∃ j,x i=Sum.inr j)->V (C:=Qd a (Qe b)) τ x=1:=fun x τ hx=>by
   simp only[V]
   refine qc fun p _=>?_
   split_ifs
   ·obtain ⟨h0,Hj⟩:=hx p.1;obtain ⟨Hz,Hi⟩:=hx p.2;simp[Hj,Hi,Qd,Wo]
   ·rfl
  have H9:∀(u:Fin b->Fin (a*b+1)),v.1.1 (q u)=((factorial b:VP)⁻¹)•∑ τ:VJ (Fin b),v.1.1 (q (u∘τ)):=fun u=>by
   let g:(Fin b->Fin (a*b+1))->Fin b->(Qd a (Qe b)).ι:=fun t i=>Sum.inr (t i);have hu:=(X4 v.1.2 (q u)).symm;rw[hu];change (∑ x:Zo ((QG a b).O b).Qa 0,(Zv.W (QG a b) b).Qb.Q3 (q u).1 x.1*v.1.1 x)=_;rw[<-q7 c];change (∑ u':Fin b->Fin (a*b+1),(W (Qd a (Qe b)) b).Q3 (g u) (g u')*v.1.1 (q u'))=_;simp only[W,qs,<-Xa,Xk];rw[X9];congr 1
   refine VR rfl fun τ _=>?_
   rw[VS (u∘τ)]
   ·have h1:g u∘τ=g (u∘τ):=rfl;have h2:V (C:=Qd a (Qe b)) τ (g (u∘τ))=1:=Hh _ τ fun i=>⟨u (τ i),rfl⟩;rw[Xc h1,h2,qE,XR]
   ·intro u' _ H0;have hne':¬(g u∘τ=g u'):=fun h=>H0 (funext fun i=>zP (X4 h i).symm);rw[X1 hne',X2]
   ·intro Hg;exact (Hg (VQ _)).elim
  have H8:(∑ τ:VJ (Fin b),v.1.1 (q ((t∘σ)∘τ)))=∑ τ:VJ (Fin b),v.1.1 (q (t∘τ)):=q7 (Equiv.mulLeft σ) (fun τ=>v.1.1 (q (t∘τ)));have Hp:v.1.1 (q (t∘σ))=v.1.1 (q t):=(by rw[H9 (t∘σ),H9 t,H8]);rw[Hp]
 let z:W0 ((Z6 a k).obj 0)->VH (Fin (a*b+1)) VP:=fun v=>∑ t:Fin b->Fin (a*b+1),MvPolynomial.C ((v.1.1 (q t)).coeff 0)*∏ i:Fin b,MvPolynomial.X (t i)
 have l:∀ v,(z v).IsHomogeneous b:=fun v=>by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t _=>?_
  rw[Wh,zz,XL];intro s hs;rw[XD] at hs;split_ifs at hs with hst
  ·subst hst;rw[Jn];exact Ur t
  ·exact (hs rfl).elim
 have o:∀ v,K6 a b (z v)=(Zc (J7 (k:=k) ha) v).1:=fun v=>by
  change K6 a b (∑ t:Fin b->Fin (a*b+1),MvPolynomial.C ((v.1.1 (q t)).coeff 0)*∏ i:Fin b,MvPolynomial.X (t i))=∑ x:Zo ((QG a b).O b).Qa 0,(∏ i:Fin b,(Yf (b:=b) ha).Qb.Q3 () (x.1 i))*v.1.1 x;rw[XC,<-q7 c]
  refine VR rfl fun t _=>?_
  rw[XI,map_prod,K6,MvPolynomial.aeval_C,jc];simp only[MvPolynomial.aeval_X];rw[XQ,<-H4 v t];rfl
 let Hb (s:Fin (a*b+1)→₀ℕ):ℕ:=(univ.filter (fun t:Fin b->Fin (a*b+1)=>QX t=s)).card;have H5:∀ t:Fin b->Fin (a*b+1),0 < Hb (QX t):=fun t=>Finset.card_pos.2 ⟨t,X3.2 ⟨VQ t,rfl⟩⟩
 have n:∀(v:W0 ((Z6 a k).obj 0)) (t:Fin b->Fin (a*b+1)),(z v).coeff (QX t)=(Hb (QX t):VP)*(v.1.1 (q t)).coeff 0:=fun v t=>by
  simp only[z,qt]
  have Hf:∀ t':Fin b->Fin (a*b+1),(MvPolynomial.C ((v.1.1 (q t')).coeff 0)*∏ i:Fin b,MvPolynomial.X (t' i)).coeff (QX t)=if QX t'=QX t then (v.1.1 (q t)).coeff 0 else 0:=fun t'=>by
   rw[Wh,zz,XL,XD];split_ifs with Hk
   ·obtain ⟨σ,Ht⟩:=(Yh t t').1 Hk.symm;rw[<-Ht,H7 v t σ]
   ·rfl
  simp_rw[Hf]
  rw[<-jt,qd,jp]
 have f:∀ F:VH (Fin (a*b+1)) VP,F.IsHomogeneous b->∃ v:W0 ((Z6 a k).obj 0),z v=F:=fun F hF=>by
  let w:Zo ((QG a b).O b).Qa 0->M1.Qu b:=fun x=>
   let t:=c.symm x
   MvPolynomial.C (F.coeff (QX t)/(Hb (QX t):VP))
  have r:∀(t:Fin b->Fin (a*b+1)) (σ:VJ (Fin b)),w (q (t∘σ))=w (q t):=fun t σ=>by
   have h1:c.symm (q (t∘σ))=t∘σ:=c.symm_apply_apply (t∘σ);have h2:c.symm (q t)=t:=c.symm_apply_apply t;dsimp only[w];rw[h1,h2,YS]
  have H2:(Zv.W (QG a b) b).Qb.eval 0 w=w:=by
   let g:(Fin b->Fin (a*b+1))->Fin b->(Qd a (Qe b)).ι:=fun t i=>Sum.inr (t i);funext x;obtain ⟨t,rfl⟩:=d x;change (∑ y:Zo ((QG a b).O b).Qa 0,(Zv.W (QG a b) b).Qb.Q3 (q t).1 y.1*w y)=w (q t);rw[<-q7 c];change (∑ t':Fin b->Fin (a*b+1),(W (Qd a (Qe b)) b).Q3 (g t) (g t')*w (q t'))=w (q t);simp only[W,qs,<-Xa,Xk];rw[X9];trans ((factorial b:VP)⁻¹•∑ _:VJ (Fin b),w (q t))
   ·congr 1
    refine VR rfl fun τ _=>?_
    rw[VS (t∘τ)]
    ·split_ifs with h1
     ·have Hh:V (C:=Qd a (Qe b)) τ (g (t∘τ))=1:=by
       simp only[V]
       refine qc fun p _=>?_
       split_ifs
       ·simp[g,Qd,Wo]
       ·rfl
      rw[Hh,qE,XR,r t τ]
     ·exact (h1 rfl).elim
    ·intro t' _ H0;split_ifs with h1
     ·exact (H0 (funext fun i=>zP (X4 h1 i).symm)).elim
     ·exact X2 _
    ·intro Hg;exact (Hg (VQ _)).elim
   rw[qd,XP,js,Xn,jp,VX];have hfac':algebraMap VP (M1.Qu b) (factorial b:VP)⁻¹*(factorial b:M1.Qu b)=1:=(by rw[<-jV (algebraMap VP (M1.Qu b)),<-XI,qy (Nat.cast_ne_zero.2 (qf b)),qE]);linear_combination w (q t)*hfac'
  let v:W0 ((Z6 a k).obj 0):=⟨⟨w,H2⟩,by
    apply VW;funext x;obtain ⟨t,rfl⟩:=d x
    have H6:((QG a b).O b).wt (q t).1=0:=by simp[Z5.O,q,QG]
    change (2:VP)^(-((QG a b).O b).wt (q t).1)•Qy b (w (q t))=w (q t);rw[H6,jL,zpow_zero,Xu]
    exact AlgEquiv.commutes (Qy b) _⟩
  refine ⟨v,?_⟩;ext s
  by_cases hs:s.sum (fun _ e=>e)=b
  ·obtain ⟨t,rfl⟩:=Kt b s hs;rw[n v t];have hc:(v.1.1 (q t)).coeff 0=F.coeff (QX t)/(Hb (QX t):VP):=(by change (w (q t)).coeff 0=_;have h1:c.symm (q t)=t:=c.symm_apply_apply t;dsimp only[w];rw[h1,zR,Xc rfl]);rw[hc,mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (qG (H5 t)))]
  ·have Hw:(z v).coeff s=0:=by
    by_contra H0
    exact hs (by rw[<-Jn];exact l v H0)
   have Hv:F.coeff s=0:=by
    by_contra H0
    exact hs (by rw[<-Jn];exact hF H0)
   rw[Hw,Hv]
 have He:=Ky (a:=a) (k:=k) ha Ha vd;refine ⟨?_,?_,?_⟩
 ·intro F hF
  have:=YK a b b hF
  simpa [Nat.mul_comm] using this
 ·intro Hs Hn Hr Hm Hk;obtain ⟨Hd,rfl⟩:=f Hs Hn;obtain ⟨Hc,rfl⟩:=f Hr Hm;have hv:Zc (J7 (k:=k) ha) Hd=Zc (J7 (k:=k) ha) Hc:=(by apply VW;rw[<-o Hd,<-o Hc,Hk]);rw[He.1 hv]
 ·intro G hG;have Hl:(QB b ((a*b:ℕ):ℤ)).τ G=G:=(JY b (a*b) G).2 hG;obtain ⟨v,hv⟩:=He.2 ⟨G,Hl⟩;refine ⟨z v,l v,?_⟩;rw[o v,hv]
end
end M5b
end
theorem OMA.solution:OMA.R_mo_181518_R1.H3:=by
 intro a b ha hb;dsimp only;intro hsplit hv;obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le' hb;obtain ⟨v,hhom,hcram,hunit⟩:=hv
 let hsp:M3.ZL a (k+2):=fun B _ _ _ u hu=>by
  obtain ⟨e1,e0,h1,h2⟩:=hsplit B u hu;exact ⟨e1,e0,fun x y=>funext (h1 x y),h2⟩
 let vd:M4d.ZK a (k+2) hb:=⟨v,hhom,hcram,fun {B} _ _ φ e1 e0 hphi htheta=>hunit B φ e1 e0 ⟨fun x y k=>X4 (hphi x y) k,htheta⟩⟩;exact M5b.KP (a:=a) (k:=k) ha hsp vd
