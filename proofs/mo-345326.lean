import OMAStatements.S_mo_345326
namespace Mo345326
open OMA.S_mo_345326
open Finset (sum_congr sum_eq_single mem_univ sum_add_distrib sum_sub_distrib smul_sum sum_smul)
open Finset (mul_sum sum_mul mem_range sum_range_succ sum_range_succ' sum_comm sum_eq_zero)
open Finset (mem_filter sum_bij prod_bij sum_const prod_subset sum_subset subset_univ)
open Finset (sum_ite_eq sum_ite_eq' mul_prod_erase prod_ne_zero_iff card_range univ_eq_empty)
open Finset (prod_empty mem_biUnion card_ne_zero card_pos prod_mul_distrib sum_neg_distrib)
open Classical (choose_spec)
open Submodule (span_induction smul_induction_on mem_top smul_mem_smul subtype_apply mem_sup)
open Submodule (smul_mono liftQ restrictScalars)
open Submodule.Quotient (mk_surjective)
open Bialgebra (counitAlgHom counit_mul comul_mul)
open Coalgebra (rTensor_counit_comul lTensor_counit_comul)
open Module (finrank finBasis)
open Module.Basis (coord_apply repr_self ofVectorSpace)
open Module.Free (of_divisionRing)
open Module.End (mul_apply eigenspace mem_eigenspace_iff)
open Function (Injective Surjective Bijective)
open SetLike (val_smul)
open IsScalarTower (algebraMap_apply)
open AddSubmonoidClass (coe_finsetSum)
open AddSubgroupClass (coe_sub)
open ZeroMemClass (coe_zero)
open Finsupp (single_eq_same single_eq_of_ne single_apply finsetSum_apply)
open Finsupp (mem_span_range_iff_exists_finsupp sum_fintype)
open TensorProduct (tmul_add add_tmul smul_tmul tmul_smul tmul_zero zero_tmul rid_tmul lid_tmul)
open TensorProduct (map_tmul assoc_tmul assoc_symm_tmul)
open Algebra.TensorProduct (tmul_mul_tmul lift_tmul includeLeft includeRight)
open MvPolynomial (aeval_X algHom_ext eval₂_X eval₂_C eval₂_add eval₂_mul eval₂_monomial)
open Polynomial (aeval_def coeff_zero coeff_monomial finsetSum_coeff eval_eq_sum_range)
open Polynomial (aeval_eq_sum_range coeff_derivative natDegree natDegree_le_iff_coeff_eq_zero)
open Polynomial (coeff_eq_zero_of_natDegree_lt coeff_add coeff_sub coeff_smul coeff_C_mul)
open Polynomial (coeff_X_pow coeff_C coeff_X eval_add eval_mul eval_pow eval_C eval_X eval_smul)
open Polynomial (C_add C_mul leadingCoeff leadingCoeff_ne_zero derivative)
open Matrix (one_apply_ne one_apply_eq mulVec diagonal)
open LinearMap (congr_fun zero_comp comp_zero rTensor_tmul lTensor_tmul)
open Ideal (mul_mem_mul pow_le_pow_right pow_le_self exists_pow_inf_eq_pow_smul)
open Ideal.Quotient (mkₐ eq_zero_iff_mem mk_eq_mk_iff_sub_mem)
open Algebra (smul_def adjoin FiniteType algebraMap_eq_smul_one adjoin_induction subset_adjoin)
open Algebra (adjoin_le_iff ofId)
open LieAlgebra (HasTrivialRadical IsKilling radical)
open LieModule (toEnd)
open FaithfulSMul (algebraMap_injective)
open Fintype (sum_prod_type sum_option prod_sum_type card_fin)
open Nat (lt_succ_self lt_succ_of_le le_succ succ_ne_zero cast_injective cast_ne_zero cast_add)
open Nat (cast_mul cast_one cast_zero cast_succ zero_le strong_induction_on cast_smul_eq_nsmul)
open Set (mem_setOf_eq subset_insert mem_insert_of_mem)
open Subalgebra (algebraMap_mem inclusion)
open Derivation (leibniz_pow)
open Subtype (val_injective)
universe u
open scoped TensorProduct Matrix BigOperators
private lemma q01 {k:Type u} [Field k] [IsAlgClosed k]
   {L:Type u} [LieRing L] [LieAlgebra k L]
   {W:Type u} [AddCommGroup W] [Module k W] [Module.Finite k W] [Nontrivial W]
   [LieRingModule L W] [LieModule k L W] (hirr:∀ N : LieSubmodule k L W,N = ⊥ ∨ N = ⊤)
   (T:W →ₗ⁅k,L⁆ W) : ∃ c : k,T.toLinearMap=c•LinearMap.id:=by
 obtain ⟨c,hc⟩:=Module.End.exists_eigenvalue T.toLinearMap
 let K : LieSubmodule k L W :=
   { carrier:={w | T w=c•w}
     add_mem':= fun {a b} ha hb=>by
       change T (a+b)=c•(a+b);rw[map_add,ha,hb,smul_add]
     zero_mem':=by change T 0=c•0;simp
     smul_mem':= fun r {a} ha=>by
       change T (r• a)=c•(r• a);rw[map_smul,ha,smul_comm]
     lie_mem:= fun {x m} hm=>by
       change T ⁅x,m⁆ = c • ⁅x,m⁆;rw[T.map_lie,hm,lie_smul] }
 have hKne : K ≠ ⊥ := by
   obtain ⟨v,hv,hne⟩:=hc.exists_hasEigenvector
   intro hbot
   have hvK : v∈K:= mem_eigenspace_iff.mp hv
   rw[hbot] at hvK;exact hne hvK
 have hKtop : K = ⊤ := (hirr K).resolve_left hKne
 refine ⟨c,LinearMap.ext fun w => ?_⟩
 have hw : w∈K:=hKtop ▸ LieSubmodule.mem_top w
 exact hw
private lemma q02 {k:Type u} [Field k] [CharZero k]
   {K0:Type u} [LieRing K0] [LieAlgebra k K0]
   {W:Type u} [AddCommGroup W] [Module k W] [Module.Finite k W]
   [LieRingModule K0 W] [LieModule k K0 W] (hfaith:∀ x : K0,(∀ w : W,⁅x,w⁆ = 0)→ x=0)
   (htr:LieModule.traceForm k K0 W=0) : LieAlgebra.IsSolvable K0:=by
 let D1 : LieIdeal k K0:=LieAlgebra.derivedSeries k K0 1
 have hnil_mod : LieModule.IsNilpotent D1 W :=
   LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htr
 have hD1_nil : LieModule.IsNilpotent D1 D1:=by
   obtain ⟨r,hr⟩:=hnil_mod
   refine ⟨r,eq_bot_iff.mpr fun x hx => ?_⟩
   have hkill : ∀ (n:ℕ),∀ y∈LieModule.lowerCentralSeries ℤ D1 D1 n,
       ∀ (m:ℕ),∀ w∈LieModule.lowerCentralSeries ℤ D1 W m,
         ⁅y,w⁆ ∈ LieModule.lowerCentralSeries ℤ D1 W (n+ m+1):=by
     intro n;induction n with
     | zero =>
       intro y _ m w hw;rw[zero_add,LieModule.lowerCentralSeries_succ]
       exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) hw
     | succ n ihn =>
       intro y hy m w hw
       have hy' : y∈Submodule.span ℤ
           {z:D1 | ∃ a∈(⊤ : LieIdeal ℤ D1),
             ∃ b∈LieModule.lowerCentralSeries ℤ D1 D1 n,⁅a,b⁆ = z}:=by
         rw[← LieSubmodule.lieIdeal_oper_eq_linear_span']
         rwa[LieModule.lowerCentralSeries_succ] at hy
       refine span_induction
         (fun _ ⟨a,_,b,hb,heq⟩=>by
           subst heq;rw[lie_lie,show n+1+ m+1=(n+ m+1)+1 by omega]
           refine sub_mem
             (by rw[LieModule.lowerCentralSeries_succ]
                 exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (ihn b hb m w hw)) ?_
           have haw : ⁅a,w⁆ ∈ LieModule.lowerCentralSeries ℤ D1 W (m+1):=by
             rw[LieModule.lowerCentralSeries_succ]
             exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) hw
           have h2:=ihn b hb (m+1) ⁅a,w⁆ haw
           rwa[show n+(m+1)+1=(n+ m+1)+1 by omega] at h2)
         (by rw[zero_lie];exact zero_mem _)
         (fun a b _ _ ha hb=>by rw[add_lie];exact add_mem ha hb)
         (fun c a _ ha=>by rw[smul_lie];exact zsmul_mem ha c) hy'
   refine Subtype.ext (hfaith x.1 fun w => ?_)
   have hw:=hkill r x hx 0 w (LieSubmodule.mem_top w)
   rw[add_zero] at hw
   have hw0:=LieModule.antitone_lowerCentralSeries ℤ D1 W (le_succ r) hw
   rwa[hr] at hw0
 have hD1_solv : LieAlgebra.IsSolvable D1:=inferInstance
 rcases hD1_solv with ⟨n,hn⟩
 refine ⟨n+1,eq_bot_iff.mpr fun x hx => ?_⟩
 have hmem : ∀ (m:ℕ),∀ z∈LieAlgebra.derivedSeries ℤ K0 (m+1),
     ∃ y : D1,y∈LieAlgebra.derivedSeries ℤ D1 m∧y.1=z:=by
   intro m;induction m with
   | zero =>
     intro z hz
     have hz' : z∈Submodule.span ℤ
         {w:K0 | ∃ a∈(⊤ : LieIdeal ℤ K0),∃ b∈(⊤ : LieIdeal ℤ K0),⁅a,b⁆ = w}:=by
       rw[← LieSubmodule.lieIdeal_oper_eq_linear_span'];exact hz
     refine ⟨⟨z,span_induction
       (fun _ ⟨a,_,b,_,heq⟩=>heq ▸ LieSubmodule.lie_mem_lie
         (LieSubmodule.mem_top a) (LieSubmodule.mem_top b))
       (zero_mem D1) (fun _ _ _ _=>add_mem)
       (fun c _ _ ha=>zsmul_mem ha c) hz'⟩,LieSubmodule.mem_top _,rfl⟩
   | succ m ihm =>
     intro z hz
     have hz' : z∈Submodule.span ℤ
         {w:K0 | ∃ a∈LieAlgebra.derivedSeries ℤ K0 (m+1),
           ∃ b∈LieAlgebra.derivedSeries ℤ K0 (m+1),⁅a,b⁆ = w}:=by
       rw[← LieSubmodule.lieIdeal_oper_eq_linear_span']
       simpa[LieAlgebra.derivedSeries_def,LieAlgebra.derivedSeriesOfIdeal_succ] using hz
     refine span_induction
       (fun _ ⟨a,ha,b,hb,heq⟩=>by
         rcases ihm a ha with ⟨ya,hya,rfl⟩
         rcases ihm b hb with ⟨yb,hyb,rfl⟩
         refine ⟨⁅ya,yb⁆,?_,heq⟩
         rw[LieAlgebra.derivedSeries_def,LieAlgebra.derivedSeriesOfIdeal_succ]
         exact LieSubmodule.lie_mem_lie hya hyb)
       ⟨0,zero_mem _,rfl⟩
       (fun _ _ _ _ ⟨ya,hya,ea⟩ ⟨yb,hyb,eb⟩ =>
         ⟨ya+yb,add_mem hya hyb,by rw[← ea,← eb];rfl⟩)
       (fun c _ _ ⟨ya,hya,ea⟩ =>
         ⟨c•ya,zsmul_mem hya c,by rw[← ea];rfl⟩) hz'
 rcases hmem n x hx with ⟨y,hy,rfl⟩
 rw[hn] at hy;exact congrArg Subtype.val hy
private lemma q03 {k:Type u} [Field k] [IsAlgClosed k] [CharZero k]
   {L:Type u} [LieRing L] [LieAlgebra k L] [Module.Finite k L] [HasTrivialRadical k L]
   {V:Type u} [AddCommGroup V] [Module k V] [Module.Finite k V] [LieRingModule L V] [LieModule k L V]
   (W:LieSubmodule k L V) (hirr:∀ N : LieSubmodule k L W,N = ⊥ ∨ N = ⊤)
   (hWnt:∃ x : L,∃ w : W,⁅x,w⁆ ≠ 0) (htriv:∀ x : L,∀ v : V,⁅x,v⁆ ∈ W) :
   ∃ p : V →ₗ⁅k,L⁆ W,∀ w : W,p w.1=w:=by
 have : IsKilling k L:=inferInstance
 let I : LieIdeal k L :=
   { carrier:={x | ∀ w : W,⁅x,w⁆ = 0}
     add_mem':= fun ha hb w=>by rw[add_lie,ha w,hb w,add_zero]
     zero_mem':= fun w=>zero_lie w
     smul_mem':= fun c _ ha w=>by rw[smul_lie,ha w,smul_zero]
     lie_mem:= fun {x y} hy w=>by rw[lie_lie,hy w,hy ⁅x,w⁆,lie_zero,sub_self] }
 let B : LinearMap.BilinForm k L:=LieModule.traceForm k L L
 have hB_symm : B.IsSymm:=⟨fun x y=>LieModule.traceForm_comm k L L x y⟩
 let S : LieIdeal k L:=LieIdeal.killingCompl k L I
 have hmemS : ∀ x : L,x∈S↔∀ y∈I,B x y=0:=by
   intro x
   change x∈LinearMap.BilinForm.orthogonal B (I:Submodule k L)↔_
   simp only [LinearMap.BilinForm.mem_orthogonal_iff]
   exact forall₂_congr fun y _=>by rw[hB_symm.eq y x]
 have hIS : I ⊓ S = ⊥ := by
   let J : LieIdeal k L:=I ⊓ S
   have htr : LieModule.traceForm k J L=0:=by
     ext ⟨x,hx⟩ ⟨y,hy⟩
     change B x y=0
     exact (hmemS x).mp hx.2 y hy.1
   have hJ_solv : LieAlgebra.IsSolvable J :=
     q02
       (fun x hx=>by
         have hxc : x.1∈LieAlgebra.center k L:= fun y=>by
           rw[← lie_skew y x.1];change -⁅x,y⁆ = 0;rw[hx y,neg_zero]
         have hcz : LieAlgebra.center k L = ⊥ :=
           HasTrivialRadical.eq_bot_of_isSolvable (LieAlgebra.center k L)
         rw[hcz] at hxc;exact Subtype.ext hxc) htr
   exact HasTrivialRadical.eq_bot_of_isSolvable J
 have hB_nd : B.Nondegenerate:=by
   rw[LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
   have htop : LieIdeal.killingCompl k L (⊤ : LieIdeal k L) = ⊥ :=
     (inferInstance:IsKilling k L).killingCompl_top_eq_bot
   rw[eq_bot_iff];intro x hx
   have hx' : x∈LieIdeal.killingCompl k L (⊤ : LieIdeal k L):=by
     change x∈B.orthogonal ⊤
     rw[LinearMap.BilinForm.mem_orthogonal_iff]
     intro y _;rw[hB_symm.eq];exact congr_fun hx y
   rwa[htop] at hx'
 have hI_sup_S : (I:Submodule k L) ⊔ (S:Submodule k L) = ⊤ := by
   apply Submodule.eq_top_of_finrank_eq
   have h1:=LinearMap.BilinForm.finrank_orthogonal hB_nd (I:Submodule k L)
   have h2:=Submodule.finrank_sup_add_finrank_inf_eq (I:Submodule k L) (S:Submodule k L)
   have hsub : (S:Submodule k L)=B.orthogonal (I:Submodule k L):=rfl
   have h3 : ((I:Submodule k L) ⊓ (S:Submodule k L)) = ⊥ := by
     ext x;change x∈(I ⊓ S : LieIdeal k L)↔x=0;simp[hIS]
   have hle:=Submodule.finrank_le (I:Submodule k L)
   rw[← hsub] at h1;rw[h3,finrank_bot] at h2;omega
 have : Nontrivial S:=by
   rcases hWnt with ⟨x,w,hxw⟩
   rcases mem_sup.mp (hI_sup_S ▸ mem_top : x∈_) with ⟨a,ha,b,hb,rfl⟩
   have haw : ⁅a,w⁆ = 0:=ha w
   have hbw : b≠0:=by rintro rfl;rw[add_zero] at hxw;exact hxw haw
   exact ⟨⟨b,hb⟩,0,fun h=>hbw (congrArg Subtype.val h)⟩
 let BW : LinearMap.BilinForm k S:=LieModule.traceForm k S W
 have hBW_symm : BW.IsSymm:=⟨fun x y=>LieModule.traceForm_comm k S W x y⟩
 have hBW_inv : ∀ x y z : S,BW ⁅x,y⁆ z+BW y ⁅x,z⁆ = 0:=by
   intro x y z
   have h:=LieModule.traceForm_apply_lie_apply (R:=k) (L:=S) (M:=W) y x z
   have hsk : ⁅y,x⁆ = -⁅x,y⁆ := (lie_skew y x).symm
   rw[hsk,map_neg,LinearMap.neg_apply,neg_eq_iff_eq_neg] at h
   rw[h,neg_add_cancel]
 have hBW_nd : BW.Nondegenerate:=by
   rw[LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
   let K0 : LieIdeal k S :=
     { BW.ker with
       lie_mem:= fun {x y} hy=>by
         have hy' : BW y=0:=hy
         change BW ⁅x,y⁆ = 0;ext z
         have h:=hBW_inv x y z
         have hyz : BW y ⁅x,z⁆ = 0:=congr_fun hy' ⁅x,z⁆
         rw[hyz,add_zero] at h;exact h }
   have htrK0 : LieModule.traceForm k K0 W=0:=by
     ext ⟨x,hx⟩ ⟨y,_⟩
     exact congr_fun (LinearMap.mem_ker.mp hx) ⟨y,y.2⟩
   have hfaith : ∀ x : K0,(∀ w : W,⁅x,w⁆ = 0)→ x=0:=by
     intro ⟨⟨a,haS⟩,_⟩ ha
     have : a∈(I ⊓ S : LieIdeal k L):=⟨ha,haS⟩
     rw[hIS] at this;exact Subtype.ext (Subtype.ext this)
   have hK0_solv : LieAlgebra.IsSolvable K0 :=
     q02 hfaith htrK0
   let KL : LieIdeal k L :=
     { carrier:={x | ∃ y : S,y∈K0∧y.1=x}
       add_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;exact ⟨a+b,add_mem ha hb,rfl⟩
       zero_mem':=⟨0,zero_mem _,rfl⟩
       smul_mem':=by
         rintro c _ ⟨a,ha,rfl⟩;exact ⟨c• a,Submodule.smul_mem _ c ha,rfl⟩
       lie_mem:=by
         rintro x _ ⟨a,ha,rfl⟩
         rcases mem_sup.mp (hI_sup_S ▸ mem_top : x∈_) with
           ⟨u,hu,v,hv,rfl⟩
         have hua : ⁅u,a.1⁆ = 0:=by
           have : ⁅u,a.1⁆ ∈ (I ⊓ S : LieIdeal k L) :=
             ⟨by rw[← lie_skew u a.1];exact neg_mem (I.lie_mem hu),S.lie_mem a.2⟩
           rwa[hIS] at this
         rw[add_lie,hua,zero_add]
         exact ⟨⁅(⟨v,hv⟩ : S),a⁆,K0.lie_mem ha,rfl⟩ }
   let fKL : K0 →ₗ⁅k⁆ KL :=
     { toFun:= fun y=>⟨y.1.1,y.1,y.2,rfl⟩
       map_add':= fun _ _=>rfl
       map_smul':= fun _ _=>rfl
       map_lie':= fun {_ _}=>rfl }
   have hKL_solv : LieAlgebra.IsSolvable KL :=
     Surjective.lieAlgebra_isSolvable (f:= fKL)
       (by rintro ⟨_,y,hy,rfl⟩;exact ⟨⟨y,hy⟩,rfl⟩)
   have hKL_bot : KL = ⊥ := HasTrivialRadical.eq_bot_of_isSolvable KL
   rw[eq_bot_iff];intro y hy
   have : y.1∈KL:=⟨y,hy,rfl⟩
   rw[hKL_bot] at this;exact Subtype.ext this
 let d:= finrank k S
 have hd_pos : 0 < d:=Module.finrank_pos
 let e : Module.Basis (Fin d) k S:= finBasis k S
 let f : Module.Basis (Fin d) k S:=BW.dualBasis hBW_nd e
 let ρV : L→Module.End k V:= fun x=>toEnd k L V x
 have hρV_add : ∀ a b : L,ρV (a+b) = ρV a + ρV b:= fun a b=>by
   ext z;exact add_lie a b z
 have hρV_smul : ∀ (c:k) (a:L),ρV (c• a)=c • ρV a:= fun c a=>by
   ext z;exact smul_lie c a z
 have hρV_lie : ∀ a b : L,ρV ⁅a,b⁆ = ρV a * ρV b - ρV b * ρV a:= fun a b=>by
   ext z;exact lie_lie a b z
 let CV : Module.End k V:=∑ i : Fin d,ρV (e i).1 * ρV (f i).1
 have hCV_comm : ∀ x : L,CV * ρV x = ρV x*CV:=by
   intro x
   rcases mem_sup.mp (hI_sup_S ▸ mem_top : x∈_) with ⟨u,hu,v,hv,rfl⟩
   have hu_comm : CV * ρV u = ρV u*CV:=by
     have hus : ∀ s : S,ρV u * ρV s.1=0 ∧ ρV s.1 * ρV u=0:=by
       intro s
       have h1 : ρV u * ρV s.1=0:=by
         apply LinearMap.ext;intro z
         have hu' : ∀ w : W,⁅u,w⁆ = 0:=hu
         exact congrArg Subtype.val (hu' ⟨⁅s.1,z⁆,htriv s.1 z⟩)
       have hbr : ⁅u,s.1⁆ = 0:=by
         have : ⁅u,s.1⁆ ∈ (I ⊓ S : LieIdeal k L) :=
           ⟨by rw[← lie_skew u s.1];exact neg_mem (I.lie_mem hu),S.lie_mem s.2⟩
         rwa[hIS] at this
       have h2 : ρV s.1 * ρV u=0:=by
         have:=hρV_lie u s.1
         rw[hbr,show ρV 0=0 by ext z;exact zero_lie z,h1,zero_sub,eq_neg_iff_add_eq_zero,
           zero_add] at this
         exact this
       exact ⟨h1,h2⟩
     simp only [CV,sum_mul,mul_sum]
     refine sum_congr rfl fun i _ => ?_
     rw[mul_assoc,(hus (f i)).2,mul_zero,← mul_assoc,(hus (e i)).1,zero_mul]
   have hv_comm : CV * ρV v = ρV v*CV:=by
     let vs : S:=⟨v,hv⟩
     have ha : ∀ i j : Fin d,e.repr ⁅vs,e i⁆ j+ f.repr ⁅vs,f j⁆ i=0:=by
       intro i j
       have hBe : e.repr ⁅vs,e i⁆ j=BW ⁅vs,e i⁆ (f j):=by
         have h:=congrArg (fun z:S=>BW z (f j)) (e.sum_repr ⁅vs,e i⁆).symm
         rw[map_sum,LinearMap.sum_apply] at h
         have hterm : ∀ t : Fin d,BW (e.repr ⁅vs,e i⁆ t•e t) (f j) =
             if t=j then e.repr ⁅vs,e i⁆ t else 0:= fun t=>by
           rw[map_smul,LinearMap.smul_apply,smul_eq_mul,
             BW.apply_dualBasis_right hBW_nd hBW_symm e]
           split_ifs <;> simp
         simp_rw[hterm] at h;simpa using h.symm
       have hBf : f.repr ⁅vs,f j⁆ i=BW (e i) ⁅vs,f j⁆ := by
         have h:=congrArg (fun z:S=>BW (e i) z) (f.sum_repr ⁅vs,f j⁆).symm
         rw[map_sum] at h
         have hterm : ∀ t : Fin d,BW (e i) (f.repr ⁅vs,f j⁆ t• f t) =
             if t=i then f.repr ⁅vs,f j⁆ t else 0:= fun t=>by
           rw[map_smul,smul_eq_mul,BW.apply_dualBasis_right hBW_nd hBW_symm e]
           by_cases hti : t=i
           · subst hti;simp
           · rw[if_neg (Ne.symm hti),if_neg hti,mul_zero]
         simp_rw[hterm] at h;simpa using h.symm
       rw[hBe,hBf];exact hBW_inv vs (e i) (f j)
     suffices ρV v*CV - CV * ρV v=0 by exact (sub_eq_zero.mp this).symm
     simp only [CV,mul_sum,sum_mul,← sum_sub_distrib]
     have hsplit : ∀ i : Fin d,
         ρV v*(ρV (e i).1 * ρV (f i).1) - (ρV (e i).1 * ρV (f i).1) * ρV v =
         ρV (⁅vs,e i⁆ : S).1 * ρV (f i).1 + ρV (e i).1 * ρV (⁅vs,f i⁆ : S).1:=by
       intro i
       rw[show ρV (⁅vs,e i⁆ : S).1 = ρV v * ρV (e i).1 - ρV (e i).1 * ρV v from hρV_lie v _,
         show ρV (⁅vs,f i⁆ : S).1 = ρV v * ρV (f i).1 - ρV (f i).1 * ρV v from hρV_lie v _]
       noncomm_ring
     simp_rw[hsplit,sum_add_distrib]
     have hρV_sum : ∀ (g:Fin d→ k) (b:Fin d→S),
         ρV (∑ j : Fin d,g j•(b j).1)=∑ j : Fin d,g j • ρV (b j).1:=by
       intro g b
       have : ∀ T : Finset (Fin d),ρV (∑ j∈T,g j•(b j).1) =
           ∑ j∈T,g j • ρV (b j).1:=by
         intro T;induction T using Finset.induction_on with
         | empty=>ext z;simp[ρV]
         | @insert j T hj ihT =>
           rw[Finset.sum_insert hj,hρV_add,hρV_smul,ihT,Finset.sum_insert hj]
       exact this Finset.univ
     have hexp1 : ∑ i : Fin d,ρV (⁅vs,e i⁆ : S).1 * ρV (f i).1 =
         ∑ i : Fin d,∑ j : Fin d,e.repr ⁅vs,e i⁆ j•(ρV (e j).1 * ρV (f i).1):=by
       refine sum_congr rfl fun i _ => ?_
       have hs : (⁅vs,e i⁆ : S).1=∑ j : Fin d,e.repr ⁅vs,e i⁆ j•(e j).1:=by
         have:=congrArg Subtype.val (e.sum_repr ⁅vs,e i⁆).symm
         rwa[coe_finsetSum] at this
       rw[hs,hρV_sum,sum_mul];rfl
     have hexp2 : ∑ j : Fin d,ρV (e j).1 * ρV (⁅vs,f j⁆ : S).1 =
         ∑ i : Fin d,∑ j : Fin d,f.repr ⁅vs,f j⁆ i•(ρV (e j).1 * ρV (f i).1):=by
       rw[sum_comm]
       refine sum_congr rfl fun j _ => ?_
       have hs : (⁅vs,f j⁆ : S).1=∑ i : Fin d,f.repr ⁅vs,f j⁆ i•(f i).1:=by
         have:=congrArg Subtype.val (f.sum_repr ⁅vs,f j⁆).symm
         rwa[coe_finsetSum] at this
       rw[hs,hρV_sum,mul_sum];exact sum_congr rfl fun _ _=>mul_smul_comm _ _ _
     rw[hexp1,hexp2,← sum_add_distrib]
     refine sum_eq_zero fun i _ => ?_
     rw[← sum_add_distrib]
     refine sum_eq_zero fun j _ => ?_
     rw[← add_smul,ha i j,zero_smul]
   rw[hρV_add,mul_add,add_mul,hu_comm,hv_comm]
 have hCV_mem : ∀ v : V,CV v∈W:= fun v=>by
   simp only [CV,LinearMap.sum_apply,mul_apply]
   exact Submodule.sum_mem _ fun i _=>htriv (e i).1 _
 let CW : W →ₗ⁅k,L⁆ W :=
   { toFun:= fun w=>⟨CV w.1,hCV_mem w.1⟩
     map_add':= fun a b=>Subtype.ext (map_add CV a.1 b.1)
     map_smul':= fun c a=>Subtype.ext (map_smul CV c a.1)
     map_lie':= fun {x w}=>Subtype.ext (congr_fun (hCV_comm x) w.1) }
 have : Nontrivial W:=by
   rcases hWnt with ⟨_,w,hxw⟩;exact ⟨w,0,fun h=>hxw (by simp[h])⟩
 obtain ⟨c,hc⟩:=q01 hirr CW
 have htr : LinearMap.trace k W CW.toLinearMap=(d:k):=by
   have hCWeq : CW.toLinearMap =
       ∑ i : Fin d,(toEnd k S W (e i))*(toEnd k S W (f i)):=by
     ext w;simp[CW,CV,ρV]
   rw[hCWeq,map_sum]
   have hterm : ∀ i : Fin d,
       LinearMap.trace k W ((toEnd k S W (e i))*(toEnd k S W (f i)))=1 :=
     fun i=>by
       change BW (e i) (f i)=1
       simp[f,BW.apply_dualBasis_right hBW_nd hBW_symm e]
   simp[hterm,d]
 have hc_ne : c≠0:=by
   rintro rfl;simp only [zero_smul] at hc
   rw[hc,map_zero] at htr
   exact (cast_ne_zero.mpr hd_pos.ne') htr.symm
 refine ⟨{
   toFun:= fun v=>c⁻¹ • ⟨CV v,hCV_mem v⟩
   map_add':= fun a b=>Subtype.ext (by
     change c⁻¹ • CV (a+b)=c⁻¹ • CV a+c⁻¹ • CV b;rw[map_add,smul_add])
   map_smul':= fun r a=>Subtype.ext (by
     change c⁻¹ • CV (r• a)=r•c⁻¹ • CV a;rw[map_smul,smul_comm])
   map_lie':= fun {x v}=>by
     apply Subtype.ext
     change c⁻¹ • CV (ρV x v) = ⁅x,c⁻¹ • CV v⁆
     rw[← mul_apply,hCV_comm x,mul_apply,lie_smul];rfl },fun w => ?_⟩
 have hcw : CW w=c•w:=congrArg (fun g:W →ₗ[k] W=>g w) hc
 change c⁻¹ • CW w=w
 rw[hcw,inv_smul_smul₀ hc_ne]
private lemma q04 {k:Type u} [Field k] [IsAlgClosed k] [CharZero k]
   {L:Type u} [LieRing L] [LieAlgebra k L] [Module.Finite k L] [HasTrivialRadical k L] :
   ∀ (m:ℕ) {V:Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
     [LieRingModule L V] [LieModule k L V] (W:LieSubmodule k L V),finrank k W= m →
     (∀ x : L,∀ v : V,⁅x,v⁆ ∈ W)→∃ p : V →ₗ⁅k,L⁆ W,∀ w : W,p w.1=w:=by
 intro m
 induction m using strong_induction_on with
 | h m ih =>
   intro V _ _ _ _ _ W hdim htriv
   by_cases hW0 : m=0
   · have hbot : (W:Submodule k V) = ⊥ :=
       (Submodule.finrank_eq_zero).mp (hdim.trans hW0)
     refine ⟨0,fun w=>Subtype.ext ?_⟩
     have hw : w.1∈(W:Submodule k V):=w.2
     rw[hbot] at hw;exact hw.symm
   · by_cases hirr : ∀ N : LieSubmodule k L W,N = ⊥ ∨ N = ⊤
     · by_cases hWnt : ∃ x : L,∃ w : W,⁅x,w⁆ ≠ 0
       · exact q03 W hirr hWnt htriv
       · push Not at hWnt
         have hL_der : (⊤ : LieIdeal k L) = ⁅(⊤ : LieIdeal k L),(⊤ : LieIdeal k L)⁆ := by
           have : IsKilling k L:=inferInstance
           let D : LieIdeal k L := ⁅(⊤ : LieIdeal k L),(⊤ : LieIdeal k L)⁆
           let S : LieIdeal k L:=LieIdeal.killingCompl k L D
           have hDS : D ⊓ S = ⊥ := by
             let J : LieIdeal k L:=D ⊓ S
             have htr : LieModule.traceForm k J L=0:=by
               ext ⟨x,hx⟩ ⟨y,hy⟩
               have hmem : ∀ z∈D,LieModule.traceForm k L L z x=0 :=
                 LinearMap.BilinForm.mem_orthogonal_iff.mp hx.2
               change LieModule.traceForm k L L x y=0
               rw[LieModule.traceForm_comm];exact hmem y hy.1
             have hJ : LieAlgebra.IsSolvable J :=
               q02
                 (fun x hx=>by
                   have hxc : x.1∈LieAlgebra.center k L:= fun y=>by
                     rw[← lie_skew y x.1];change -⁅x,y⁆ = 0;rw[hx y,neg_zero]
                   rw[HasTrivialRadical.eq_bot_of_isSolvable
                     (LieAlgebra.center k L)] at hxc
                   exact Subtype.ext hxc) htr
             exact HasTrivialRadical.eq_bot_of_isSolvable J
           have hS_ab : IsLieAbelian S:=⟨fun a b=>by
             have : ⁅a.1,b.1⁆ ∈ D ⊓ S :=
               ⟨LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a.1) (LieSubmodule.mem_top b.1),
                 S.lie_mem b.2⟩
             rw[hDS] at this;exact Subtype.ext this⟩
           have hS_bot : S = ⊥ := HasTrivialRadical.eq_bot_of_isSolvable S
           have hB_nd : (LieModule.traceForm k L L).Nondegenerate:=by
             rw[LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot,eq_bot_iff]
             have htop:=(inferInstance:IsKilling k L).killingCompl_top_eq_bot
             intro x hx
             have hx' : x∈LieIdeal.killingCompl k L (⊤ : LieIdeal k L):=by
               change x∈(LieModule.traceForm k L L).orthogonal ⊤
               rw[LinearMap.BilinForm.mem_orthogonal_iff];intro y _
               rw[LieModule.traceForm_comm];exact congr_fun hx y
             rwa[htop] at hx'
           have hdimD:=LinearMap.BilinForm.finrank_orthogonal hB_nd (D:Submodule k L)
           have hS0 : finrank k
               ((LieModule.traceForm k L L).orthogonal (D:Submodule k L))=0:=by
             have hSb : (S:Submodule k L) = ⊥ := by
               ext x;change x∈S↔x=0;simp[hS_bot]
             change finrank k (S:Submodule k L)=0;rw[hSb,finrank_bot]
           have hle:=Submodule.finrank_le (D:Submodule k L)
           have hDtop : (D:Submodule k L) = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
           exact (LieSubmodule.toSubmodule_injective hDtop).symm
         have hV_triv : ∀ x : L,∀ v : V,⁅x,v⁆ = 0:=by
           intro x v
           have hx : x∈(⁅(⊤ : LieIdeal k L),(⊤ : LieIdeal k L)⁆ : LieIdeal k L) :=
             hL_der ▸ LieSubmodule.mem_top x
           have hmem : x∈Submodule.span k
               {z:L | ∃ a∈(⊤ : LieIdeal k L),∃ b∈(⊤ : LieIdeal k L),⁅a,b⁆ = z}:=by
             rw[← LieSubmodule.lieIdeal_oper_eq_linear_span'];exact hx
           refine span_induction
             (fun _ ⟨a,_,b,_,heq⟩=>by
               subst heq;rw[lie_lie]
               have h1 : ⁅a,(⟨⁅b,v⁆,htriv b v⟩ : W)⁆ = 0:=hWnt a _
               have h2 : ⁅b,(⟨⁅a,v⁆,htriv a v⟩ : W)⁆ = 0:=hWnt b _
               exact sub_eq_zero.mpr
                 ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm))
             (zero_lie v)
             (fun a b _ _ ha hb=>by rw[add_lie,ha,hb,add_zero])
             (fun c a _ ha=>by rw[smul_lie,ha,smul_zero]) hmem
         obtain ⟨q,hq⟩:=(W:Submodule k V).exists_isCompl
         let pr : V →ₗ[k] W:=Submodule.projectionOnto (W:Submodule k V) q hq
         have hpr_lie : ∀ (x:L) (v:V),pr ⁅x,v⁆ = ⁅x,pr v⁆ := fun x v=>by
           rw[hV_triv x v,map_zero]
           exact (Subtype.ext (hV_triv x (pr v).1)).symm
         exact ⟨{ pr with map_lie':=hpr_lie _ _ },
           fun w=>Submodule.projectionOnto_apply_left hq w⟩
     · push Not at hirr
       rcases hirr with ⟨N,hNbot,hNtop⟩
       let N' : LieSubmodule k L V :=
         { carrier:={v | ∃ h : v∈W,(⟨v,h⟩ : W)∈N}
           add_mem':=by rintro a b ⟨ha,haN⟩ ⟨hb,hbN⟩;exact ⟨add_mem ha hb,add_mem haN hbN⟩
           zero_mem':=⟨zero_mem W,zero_mem N⟩
           smul_mem':=by
             rintro c a ⟨ha,haN⟩
             exact ⟨Submodule.smul_mem _ c ha,Submodule.smul_mem _ c haN⟩
           lie_mem:=by rintro x a ⟨ha,haN⟩;exact ⟨W.lie_mem ha,N.lie_mem haN⟩ }
       have hN'_le : N'≤W:= fun _ ⟨h,_⟩=>h
       have hN_pos : 0 < finrank k N:=by
         refine Nat.pos_of_ne_zero fun h0=>hNbot ?_
         apply LieSubmodule.toSubmodule_injective
         exact Submodule.finrank_eq_zero.mp h0
       have hN_lt : finrank k N < m:=by
         refine lt_of_le_of_ne (hdim ▸ Submodule.finrank_le (N:Submodule k W)) fun heq=>hNtop ?_
         apply LieSubmodule.toSubmodule_injective
         exact Submodule.eq_top_of_finrank_eq (heq.trans hdim.symm)
       have hN'_dim : finrank k N'= finrank k N :=
         LinearEquiv.finrank_eq
           { toFun:= fun x=>⟨⟨x.1,x.2.1⟩,x.2.2⟩
             invFun:= fun y=>⟨y.1.1,y.1.2,y.2⟩
             left_inv:= fun _=>rfl,right_inv:= fun _=>rfl
             map_add':= fun _ _=>rfl,map_smul':= fun _ _=>rfl }
       let mkN' : V →ₗ⁅k,L⁆ V ⧸ N':=LieSubmodule.Quotient.mk' N'
       let WQ : LieSubmodule k L (V ⧸ N') :=
         { carrier:={q | ∃ w∈W,mkN' w=q}
           add_mem':=by
             rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
             exact ⟨a+b,add_mem ha hb,map_add mkN' a b⟩
           zero_mem':=⟨0,zero_mem W,map_zero mkN'⟩
           smul_mem':=by
             rintro c _ ⟨a,ha,rfl⟩
             exact ⟨c• a,Submodule.smul_mem _ c ha,map_smul mkN' c a⟩
           lie_mem:=by
             rintro x _ ⟨a,ha,rfl⟩
             exact ⟨⁅x,a⁆,W.lie_mem ha,mkN'.map_lie x a⟩ }
       have hWQ_dim : finrank k WQ < m:=by
         let gWQ : W →ₗ[k] WQ :=
           { toFun:= fun w=>⟨mkN' w.1,w.1,w.2,rfl⟩
             map_add':= fun a b=>Subtype.ext (map_add mkN' a.1 b.1)
             map_smul':= fun c a=>Subtype.ext (map_smul mkN' c a.1) }
         have hgWQ_ker : (N:Submodule k W)≤LinearMap.ker gWQ:= fun w hw =>
           Subtype.ext <| (LieSubmodule.Quotient.mk_eq_zero N').mpr ⟨w.2,hw⟩
         let qWQ : (W ⧸ (N:Submodule k W)) →ₗ[k] WQ :=
           liftQ (N:Submodule k W) gWQ hgWQ_ker
         have hqWQ_inj : Injective qWQ:= fun a b hab=>by
           obtain ⟨wa,rfl⟩:= mk_surjective _ a
           obtain ⟨wb,rfl⟩:= mk_surjective _ b
           rw[Submodule.Quotient.eq]
           have h1 : mkN' wa.1= mkN' wb.1:=congrArg Subtype.val hab
           have h2 : mkN' (wa.1 - wb.1)=0:=by rw[map_sub mkN',sub_eq_zero];exact h1
           exact ((LieSubmodule.Quotient.mk_eq_zero N').mp h2).2
         have hqWQ_surj : Surjective qWQ :=
           fun ⟨_,w,hw,hq⟩=>⟨Submodule.Quotient.mk ⟨w,hw⟩,Subtype.ext hq⟩
         have hfeq:=(LinearEquiv.ofBijective qWQ ⟨hqWQ_inj,hqWQ_surj⟩).finrank_eq
         have hadd:=Submodule.finrank_quotient_add_finrank (N:Submodule k W)
         have hNeq : finrank k (N:Submodule k W)= finrank k N:=rfl
         omega
       have hWQ_triv : ∀ x : L,∀ q : V ⧸ N',⁅x,q⁆ ∈ WQ:=by
         intro x q;obtain ⟨v,rfl⟩:= mk_surjective (N':Submodule k V) q
         exact ⟨⁅x,v⁆,htriv x v,mkN'.map_lie x v⟩
       obtain ⟨p1,hp1⟩:=ih (finrank k WQ) hWQ_dim WQ rfl hWQ_triv
       let K1 : LieSubmodule k L V:=(p1.comp mkN').ker
       have hN'_K1 : ∀ z∈N',z∈K1:= fun z hz=>by
         change p1 (mkN' z)=0
         rw[(LieSubmodule.Quotient.mk_eq_zero N').mpr hz,map_zero]
       let NK1 : LieSubmodule k L K1 :=
         { carrier:={z | z.1∈N'}
           add_mem':= fun {a b} ha hb=>add_mem (s:=N') ha hb
           zero_mem':=zero_mem N'
           smul_mem':= fun c {a} ha=>Submodule.smul_mem (N':Submodule k V) c ha
           lie_mem:= fun ha=>N'.lie_mem ha }
       have hNK1_dim : finrank k NK1= finrank k N:=by
         rw[← hN'_dim]
         exact LinearEquiv.finrank_eq
           { toFun:= fun z=>⟨z.1.1,z.2⟩
             invFun:= fun z=>⟨⟨z.1,hN'_K1 z.1 z.2⟩,z.2⟩
             left_inv:= fun _=>rfl,right_inv:= fun _=>rfl
             map_add':= fun _ _=>rfl,map_smul':= fun _ _=>rfl }
       have hNK1_triv : ∀ x : L,∀ z : K1,⁅x,z⁆ ∈ NK1:=by
         intro x z
         have hW : ⁅x,z.1⁆ ∈ W:=htriv x z.1
         have hK : ⁅x,z.1⁆ ∈ K1:=K1.lie_mem z.2
         change ⁅x,z.1⁆ ∈ N'
         have h0 : p1 (LieSubmodule.Quotient.mk (N:=N') ⁅x,z.1⁆)=0:=hK
         have h1:=hp1 ⟨LieSubmodule.Quotient.mk (N:=N') ⁅x,z.1⁆,⁅x,z.1⁆,hW,rfl⟩
         rw[h0] at h1
         exact (LieSubmodule.Quotient.mk_eq_zero N').mp (congrArg Subtype.val h1.symm)
       obtain ⟨p2,hp2⟩:=ih (finrank k NK1) (hNK1_dim.symm ▸ hN_lt) NK1 rfl hNK1_triv
       have hdecomp : ∀ v : V,∃ (w:W) (k1:K1),v=w.1+k1.1:= fun v=>by
         let q:=p1 (mkN' v)
         rcases q.2 with ⟨wv,hwv,hqw⟩
         refine ⟨⟨wv,hwv⟩,⟨v - wv,?_⟩,(add_sub_cancel wv v).symm⟩
         change p1 (mkN' (v - wv))=0
         rw[map_sub,map_sub,hqw,hp1 q,sub_self]
       let wOf : V→W:= fun v=>Classical.choose (hdecomp v)
       let kOf : V→K1:= fun v=>Classical.choose (choose_spec (hdecomp v))
       have hvk : ∀ v : V,v=(wOf v).1+(kOf v).1 :=
         fun v=>choose_spec (choose_spec (hdecomp v))
       let prFun : V→W:= fun v=>wOf v+⟨(p2 (kOf v)).1.1,hN'_le (p2 (kOf v)).2⟩
       have hpr_eq : ∀ (v:V) (w:W) (k1:K1),v=w.1+k1.1 →
           (prFun v).1=w.1+(p2 k1).1.1:=by
         intro v w k1 hv
         have hsub : (wOf v).1 - w.1=k1.1 - (kOf v).1:=by
           have h0:=congrArg (fun z:V=>z - w.1 - (kOf v).1) ((hvk v).symm.trans hv)
           have hL : (wOf v).1+(kOf v).1 - w.1 - (kOf v).1=(wOf v).1 - w.1:=by abel
           have hR : w.1+k1.1 - w.1 - (kOf v).1=k1.1 - (kOf v).1:=by abel
           exact hL.symm.trans (h0.trans hR)
         have hmemK : (wOf v).1 - w.1∈K1:=hsub.symm ▸ sub_mem k1.2 (kOf v).2
         have hmemW : (wOf v).1 - w.1∈W:=sub_mem (wOf v).2 w.2
         have hmemN : (wOf v).1 - w.1∈N':=by
           have h0 : p1 (mkN' ((wOf v).1 - w.1))=0:=hmemK
           have h1:=hp1 ⟨mkN' ((wOf v).1 - w.1),_,hmemW,rfl⟩
           rw[h0] at h1
           exact (LieSubmodule.Quotient.mk_eq_zero N').mp (congrArg Subtype.val h1.symm)
         let d : K1:=⟨k1.1 - (kOf v).1,sub_mem k1.2 (kOf v).2⟩
         have hd : (p2 d).1.1=(wOf v).1 - w.1:=by
           have hdN : k1.1 - (kOf v).1∈N':=hsub ▸ hmemN
           exact (congrArg (fun z:NK1=>z.1.1) (hp2 ⟨d,hdN⟩)).trans hsub.symm
         have hk : k1=kOf v+d:=Subtype.ext (add_sub_cancel _ _).symm
         have hp2k : (p2 k1).1.1=(p2 (kOf v)).1.1+((wOf v).1 - w.1):=by
           rw[hk,map_add];exact congrArg ((p2 (kOf v)).1.1 + ·) hd
         change (wOf v).1+(p2 (kOf v)).1.1=w.1+(p2 k1).1.1
         rw[hp2k];abel
       refine ⟨{ toFun:=prFun
                 map_add':= fun a b=>Subtype.ext <| by
                   have h:=hpr_eq (a+b) (wOf a+wOf b) (kOf a+kOf b) (by
                     conv_lhs=>rw[hvk a,hvk b]
                     change _=((wOf a).1+(wOf b).1)+((kOf a).1+(kOf b).1);abel)
                   rw[h,map_add]
                   change ((wOf a).1+(wOf b).1)+((p2 (kOf a)).1.1+(p2 (kOf b)).1.1) =
                     ((wOf a).1+(p2 (kOf a)).1.1)+((wOf b).1+(p2 (kOf b)).1.1)
                   abel
                 map_smul':= fun c a=>Subtype.ext <| by
                   have h:=hpr_eq (c• a) (c•wOf a) (c•kOf a) (by
                     conv_lhs=>rw[hvk a]
                     exact smul_add c (wOf a).1 (kOf a).1)
                   rw[h,map_smul]
                   exact (smul_add c (wOf a).1 (p2 (kOf a)).1.1).symm
                 map_lie':= fun {x a}=>Subtype.ext <| by
                   have h:=hpr_eq ⁅x,a⁆ ⁅x,wOf a⁆ ⁅x,kOf a⁆ (by
                     conv_lhs=>rw[hvk a]
                     exact lie_add x (wOf a).1 (kOf a).1)
                   rw[h,p2.map_lie]
                   exact (lie_add x (wOf a).1 (p2 (kOf a)).1.1).symm },
         fun w=>Subtype.ext <| by
           change (prFun w.1).1=w.1
           rw[hpr_eq w.1 w 0 (add_zero w.1).symm,map_zero];exact add_zero w.1⟩
theorem weyl_projection {k:Type u} [Field k] [IsAlgClosed k] [CharZero k]
   {L:Type u} [LieRing L] [LieAlgebra k L] [Module.Finite k L] [HasTrivialRadical k L]
   {V:Type u} [AddCommGroup V] [Module k V] [Module.Finite k V] [LieRingModule L V] [LieModule k L V]
   (W:LieSubmodule k L V) : ∃ p : V →ₗ⁅k,L⁆ W,∀ w : W,p w.1=w:=by
 by_cases hW : finrank k W=0
 · have hbot : (W:Submodule k V) = ⊥ := Submodule.finrank_eq_zero.mp hW
   refine ⟨0,fun w=>Subtype.ext ?_⟩
   have hw : w.1∈(W:Submodule k V):=w.2
   rw[hbot] at hw;exact hw.symm
 · let E : LieSubmodule k L (V →ₗ[k] W) :=
     { carrier:={f | ∃ c : k,∀ w : W,f w.1=c•w}
       add_mem':=by
         rintro f g ⟨cf,hf⟩ ⟨cg,hg⟩
         exact ⟨cf+cg,fun w=>by simp[hf w,hg w,add_smul]⟩
       zero_mem':=⟨0,fun w=>by simp⟩
       smul_mem':=by
         rintro r f ⟨cf,hf⟩
         exact ⟨r*cf,fun w=>by simp[hf w,mul_smul]⟩
       lie_mem:=by
         rintro x f ⟨cf,hf⟩
         refine ⟨0,fun w => ?_⟩
         change ⁅x,f w.1⁆ - f ⁅x,w.1⁆ = 0•w
         rw[show ⁅x,w.1⁆ = (⁅x,w⁆ : W).1 from rfl,hf w,hf ⁅x,w⁆,lie_smul,sub_self,
           zero_smul] }
   let E0 : LieSubmodule k L E :=
     { carrier:={f | ∀ w : W,f.1 w.1=0}
       add_mem':= fun hf hg w=>by simp[hf w,hg w]
       zero_mem':= fun _=>rfl
       smul_mem':= fun c _ hf w=>by simp[hf w]
       lie_mem:= fun {x f} hf w=>by
         change ⁅x,f.1 w.1⁆ - f.1 (⁅x,w⁆ : W).1=0
         rw[hf w,hf ⁅x,w⁆,lie_zero,sub_self] }
   have htriv : ∀ x : L,∀ f : E,⁅x,f⁆ ∈ E0:=by
     intro x f w
     rcases f.2 with ⟨cf,hf⟩
     change ⁅x,f.1 w.1⁆ - f.1 (⁅x,w⁆ : W).1=0
     rw[hf w,hf ⁅x,w⁆,lie_smul,sub_self]
   obtain ⟨π,hπ⟩:=q04 (finrank k E0) E0 rfl htriv
   obtain ⟨q,hq⟩:=(W:Submodule k V).exists_isCompl
   let f0 : E:=⟨Submodule.projectionOnto (W:Submodule k V) q hq,1,fun w=>by
     rw[one_smul];exact Submodule.projectionOnto_apply_left hq w⟩
   let p0 : E:= f0 - (π f0).1
   have hp0_lie : ∀ x : L,⁅x,p0⁆ = 0:=by
     intro x
     have h1 : ⁅x,p0⁆ = ⁅x,f0⁆ - (π ⁅x,f0⁆).1:=by
       simp only [p0,lie_sub,π.map_lie];rfl
     have h2:=congrArg Subtype.val (hπ ⟨⁅x,f0⁆,htriv x f0⟩)
     rw[h1,h2,sub_self]
   have hp0_map_lie : ∀ (x:L) (v:V),p0.1 ⁅x,v⁆ = ⁅x,p0.1 v⁆ := fun x v=>by
     have h' : ⁅x,p0.1 v⁆ - p0.1 ⁅x,v⁆ = 0 :=
       congrArg (fun g:V →ₗ[k] W=>g v) (congrArg Subtype.val (hp0_lie x))
     exact (sub_eq_zero.mp h').symm
   refine ⟨{ p0.1 with map_lie':=hp0_map_lie _ _ },fun w => ?_⟩
   change f0.1 w.1 - (π f0).1.1 w.1=w
   rw[(π f0).2 w,sub_zero]
   exact Submodule.projectionOnto_apply_left hq w
theorem reductive_lift_invariant {k:Type u} [Field k] [IsAlgClosed k] [CharZero k]
   {L:Type u} [LieRing L] [LieAlgebra k L] [Module.Finite k L]
   (S Z:LieIdeal k L) [HasTrivialRadical k S] (hsup:∀ x : L,∃ s∈S,∃ z∈Z,x=s+z)
   {M N:Type u} [AddCommGroup M] [Module k M] [Module.Finite k M]
   [LieRingModule L M] [LieModule k L M]
   [AddCommGroup N] [Module k N] [LieRingModule L N] [LieModule k L N]
   (hZ_diag:∀ z∈Z,∃ B : Finset k,(⨆ c∈B,eigenspace (toEnd k L M z) c) = ⊤)
   (hZ_cent:∀ z∈Z,∀ x : L,⁅z,x⁆ = 0)
   (π : M →ₗ⁅k,L⁆ N) (y:N) (hy:∃ m : M,π m=y) (hy_inv:∀ x : L,⁅x,y⁆ = 0) :
   ∃ m : M,π m=y∧∀ x : L,⁅x,m⁆ = 0:=by
 have hZ_proj : ∀ (r:ℕ) (zb:Fin r→L),(∀ i,zb i∈Z) →
     ∃ P : M →ₗ[k] M,
       (∀ m,∀ i,⁅zb i,P m⁆ = 0) ∧
       (∀ m,(∀ x : L,⁅x,π m⁆ = 0) → π (P m) = π m):=by
   intro r;induction r with
   | zero=>intro _ _;exact ⟨LinearMap.id,fun _ i=>Fin.elim0 i,fun _ _=>rfl⟩
   | succ r ihr =>
     intro zb hzb
     obtain ⟨P0,hP0_kill,hP0_pi⟩:=ihr (fun i=>zb i.succ) (fun i=>hzb i.succ)
     let z0:=zb 0
     have hz0 : z0∈Z:=hzb 0
     obtain ⟨B,hB⟩:=hZ_diag z0 hz0
     let T : Module.End k M:=toEnd k L M z0
     classical
     let B' : Finset k:=B.erase 0
     let Q : Polynomial k:=∏ c∈B',Polynomial.C (-c⁻¹)*(Polynomial.X - Polynomial.C c)
     let Q0 : M →ₗ[k] M:=Polynomial.aeval T Q
     have hQ_eval0 : Q.eval 0=1:=by
       simp only [Q,Polynomial.eval_prod,eval_mul,eval_C,
         Polynomial.eval_sub,eval_X,zero_sub,mul_neg,neg_mul,neg_neg]
       exact Finset.prod_eq_one fun c hc=>inv_mul_cancel₀ (Finset.ne_of_mem_erase hc)
     have hQ_evalc : ∀ c∈B',Q.eval c=0:= fun c hc=>by
       rw[Polynomial.eval_prod]
       exact Finset.prod_eq_zero hc (by simp)
     have hQ_eig : ∀ c∈B,∀ v∈eigenspace T c,T (Q0 v)=0:=by
       intro c hc v hv
       have hTv : T v=c• v:= mem_eigenspace_iff.mp hv
       have hpow : ∀ n : ℕ,(T ^ n) v=(c ^ n)• v:=by
         intro n;induction n with
         | zero=>simp
         | succ n ihn =>
           rw[pow_succ',mul_apply,ihn,map_smul,hTv,smul_smul,pow_succ]
       have hQv : Q0 v=(Q.eval c)• v:=by
         change (Polynomial.aeval T Q) v=_
         induction Q using Polynomial.induction_on' with
         | add p q hp hq=>simp[map_add,hp,hq,add_smul]
         | monomial n a =>
           rw[Polynomial.aeval_monomial,Polynomial.eval_monomial,mul_apply,
             hpow,Module.algebraMap_end_apply,smul_smul]
       rw[hQv,map_smul]
       by_cases hc0 : c=0
       · subst hc0;simp[hTv]
       · rw[hQ_evalc c (Finset.mem_erase.mpr ⟨hc0,hc⟩),zero_smul]
     have hQ_kill : ∀ v : M,T (Q0 v)=0:=by
       have hsup_mem : ∀ v∈(⨆ c∈B,eigenspace T c),T (Q0 v)=0:=by
         intro v hv
         refine Submodule.iSup_induction (fun c => ⨆ (_:c∈B),eigenspace T c)
           (motive:= fun w=>T (Q0 w)=0) hv (fun c w hw => ?_) (by simp)
           (fun a b ha hb=>by simp[ha,hb])
         by_cases hc : c∈B
         · rw[ciSup_pos hc] at hw;exact hQ_eig c hc w hw
         · rw[ciSup_neg hc] at hw;simp at hw;simp[hw]
       exact fun v=>hsup_mem v (hB ▸ mem_top)
     have hQ_comm : ∀ x : L,∀ v : M,Q0 ⁅x,v⁆ = ⁅x,Q0 v⁆ := by
       intro x v
       have hTx : ∀ w : M,T ⁅x,w⁆ = ⁅x,T w⁆ := fun w=>by
         change ⁅z0,⁅x,w⁆⁆ = ⁅x,⁅z0,w⁆⁆
         have:= leibniz_lie z0 x w
         rw[hZ_cent z0 hz0 x,zero_lie,zero_add] at this;exact this
       have hpow : ∀ n : ℕ,∀ w : M,(T ^ n) ⁅x,w⁆ = ⁅x,(T ^ n) w⁆ := by
         intro n;induction n with
         | zero=>simp
         | succ n ihn=>intro w;simp[pow_succ',ihn,hTx]
       change (Polynomial.aeval T Q) ⁅x,v⁆ = ⁅x,(Polynomial.aeval T Q) v⁆
       induction Q using Polynomial.induction_on' with
       | add p q hp hq=>simp[map_add,hp,hq,lie_add]
       | monomial n a =>
         rw[Polynomial.aeval_monomial,mul_apply,mul_apply,
           Module.algebraMap_end_apply,Module.algebraMap_end_apply,hpow,lie_smul]
     have hQ_pi : ∀ v : M,⁅z0,π v⁆ = 0 → π (Q0 v) = π v:=by
       intro v hv
       have hpow : ∀ n : ℕ,π ((T ^ n) v)=if n=0 then π v else 0:=by
         intro n;induction n with
         | zero=>simp
         | succ n ihn =>
           simp only [Nat.add_one_ne_zero,↓reduceIte,pow_succ',mul_apply]
           change π ⁅z0,(T ^ n) v⁆ = 0
           rw[π.map_lie,ihn]
           split_ifs <;> simp[hv]
       have : π (Q0 v)=Q.eval 0 • π v:=by
         change π ((Polynomial.aeval T Q) v)=_
         induction Q using Polynomial.induction_on' with
         | add p q hp hq=>simp[map_add,hp,hq,add_smul]
         | monomial n a =>
           rw[Polynomial.aeval_monomial,Polynomial.eval_monomial,mul_apply,
             Module.algebraMap_end_apply,map_smul,hpow]
           cases n <;> simp
       rw[this,hQ_eval0,one_smul]
     refine ⟨Q0.comp P0,fun m i => ?_,fun m hm => ?_⟩
     · cases i using Fin.cases with
       | zero=>exact hQ_kill (P0 m)
       | succ i=>rw[LinearMap.comp_apply,← hQ_comm,hP0_kill m i,map_zero]
     · rw[LinearMap.comp_apply,hQ_pi (P0 m) (by rw[hP0_pi m hm];exact hm z0),hP0_pi m hm]
 let dz:= finrank k Z
 let bz : Module.Basis (Fin dz) k Z:= finBasis k Z
 obtain ⟨PZ,hPZ_kill,hPZ_pi⟩:=hZ_proj dz (fun i=>(bz i).1) (fun i=>(bz i).2)
 rcases hy with ⟨m0,rfl⟩
 let m1 : M:=PZ m0
 have hm1_pi : π m1 = π m0:=hPZ_pi m0 hy_inv
 have hm1_Z : ∀ z∈Z,⁅z,m1⁆ = 0:=by
   intro z hz
   have hs : z=∑ i : Fin dz,bz.repr ⟨z,hz⟩ i•(bz i).1:=by
     have:=congrArg Subtype.val (bz.sum_repr ⟨z,hz⟩).symm
     rwa[coe_finsetSum] at this
   rw[hs,sum_lie];exact sum_eq_zero fun i _=>by rw[smul_lie,hPZ_kill m0 i,smul_zero]
 let MZ : LieSubmodule k S M :=
   { carrier:={m | ∀ z∈Z,⁅z,m⁆ = 0}
     add_mem':= fun ha hb z hz=>by rw[lie_add,ha z hz,hb z hz,add_zero]
     zero_mem':= fun _ _=>lie_zero _
     smul_mem':= fun c _ ha z hz=>by rw[lie_smul,ha z hz,smul_zero]
     lie_mem:= fun {s m} hm z hz=>by
       change ⁅z,⁅s.1,m⁆⁆ = 0
       have:= leibniz_lie z s.1 m
       rw[hZ_cent z hz s.1,zero_lie,zero_add,hm z hz,lie_zero] at this;exact this }
 let K : LieSubmodule k S MZ :=
   { carrier:={m | π m.1=0}
     add_mem':= fun {a b} ha hb=>by
       change π (a.1+b.1)=0;rw[map_add,show π a.1=0 from ha,show π b.1=0 from hb,add_zero]
     zero_mem':= map_zero π
     smul_mem':= fun c {a} ha=>by
       change π (c• a.1)=0;rw[map_smul,show π a.1=0 from ha,smul_zero]
     lie_mem:= fun {s m} hm=>by
       change π ⁅s.1,m.1⁆ = 0;rw[π.map_lie,show π m.1=0 from hm,lie_zero] }
 obtain ⟨pK,hpK⟩:=weyl_projection K
 let m1' : MZ:=⟨m1,hm1_Z⟩
 let m2 : MZ:= m1' - (pK m1').1
 refine ⟨m2.1,?_,fun x => ?_⟩
 · have hm2 : m2.1= m1 - (pK m1').1.1:=rfl
   have hk0 : π (pK m1').1.1=0:=(pK m1').2
   rw[hm2,map_sub,hk0,sub_zero,hm1_pi]
 · rcases hsup x with ⟨s,hs,z,hz,rfl⟩
   rw[add_lie,m2.2 z hz,add_zero]
   let sx : S:=⟨s,hs⟩
   have hsK : ⁅sx,m1'⁆ ∈ K:=by
     change π ⁅s,m1⁆ = 0;rw[π.map_lie,hm1_pi,hy_inv s]
   have : ⁅sx,m2⁆ = ⁅sx,m1'⁆ - (pK ⁅sx,m1'⁆).1:=by
     simp only [m2,lie_sub,pK.map_lie];rfl
   rw[congrArg Subtype.val (hpK ⟨⁅sx,m1'⁆,hsK⟩),sub_self] at this
   exact congrArg Subtype.val this
section HopfPoints
variable {k A:Type u} [CommRing k] [CommRing A] [HopfAlgebra k A]
noncomputable def ptMul (g h:A →ₐ[k] k) : A →ₐ[k] k :=
 (Algebra.TensorProduct.lift g h (fun _ _=>Commute.all _ _)).comp
   (Bialgebra.comulAlgHom k A)
noncomputable def ptOne (k A:Type u) [CommRing k] [CommRing A]
   [Bialgebra k A] : A →ₐ[k] k :=
 counitAlgHom k A
noncomputable def ptInv (g:A →ₐ[k] k) : A →ₐ[k] k :=
 g.comp (HopfAlgebra.antipodeAlgHom k A)
noncomputable def rightTrans (g:A →ₐ[k] k) : A →ₐ[k] A :=
 (Algebra.TensorProduct.lift (AlgHom.id k A) ((ofId k A).comp g)
   (fun _ _=>Commute.all _ _)).comp (Bialgebra.comulAlgHom k A)
noncomputable def leftTrans (g:A →ₐ[k] k) : A →ₐ[k] A :=
 (Algebra.TensorProduct.lift ((ofId k A).comp (ptInv g)) (AlgHom.id k A)
   (fun _ _=>Commute.all _ _)).comp (Bialgebra.comulAlgHom k A)
noncomputable def leftShift (g:A →ₐ[k] k) : A →ₐ[k] A :=
 (Algebra.TensorProduct.lift ((ofId k A).comp g) (AlgHom.id k A)
   (fun _ _=>Commute.all _ _)).comp (Bialgebra.comulAlgHom k A)
private lemma q05 (g h:A →ₐ[k] k) (a:A) :
   ptMul g h a=(Algebra.TensorProduct.lmul' k (S:=k)).toLinearMap
     (TensorProduct.map g.toLinearMap h.toLinearMap (Coalgebra.comul a)):=by
 have key : (Algebra.TensorProduct.lift g h (fun _ _=>Commute.all _ _)).toLinearMap =
     (Algebra.TensorProduct.lmul' k (S:=k)).toLinearMap ∘ₗ
       TensorProduct.map g.toLinearMap h.toLinearMap:=by
   apply TensorProduct.ext';intro u v;rfl
 exact congrArg (fun F:A ⊗[k] A →ₗ[k] k=>F (Coalgebra.comul a)) key
private lemma q06 (g h l:A →ₐ[k] k) :
   ptMul (ptMul g h) l=ptMul g (ptMul h l):=by
 apply AlgHom.ext;intro a
 rw[q05,q05]
 have hL : TensorProduct.map (ptMul g h).toLinearMap l.toLinearMap (Coalgebra.comul a) =
     (TensorProduct.map ((Algebra.TensorProduct.lmul' k (S:=k)).toLinearMap ∘ₗ
       TensorProduct.map g.toLinearMap h.toLinearMap) l.toLinearMap)
       (Coalgebra.comul.rTensor A (Coalgebra.comul a)):=by
   generalize (Coalgebra.comul (R:=k) a)=t
   induction t using TensorProduct.induction_on with
   | zero=>simp
   | tmul u v=>simp[q05]
   | add s t hs ht=>simp[hs,ht]
 have hR : TensorProduct.map g.toLinearMap (ptMul h l).toLinearMap (Coalgebra.comul a) =
     (TensorProduct.map g.toLinearMap ((Algebra.TensorProduct.lmul' k (S:=k)).toLinearMap ∘ₗ
       TensorProduct.map h.toLinearMap l.toLinearMap))
       (Coalgebra.comul.lTensor A (Coalgebra.comul a)):=by
   generalize (Coalgebra.comul (R:=k) a)=t
   induction t using TensorProduct.induction_on with
   | zero=>simp
   | tmul u v=>simp[q05]
   | add s t hs ht=>simp[hs,ht]
 rw[hL,hR,← Coalgebra.coassoc_apply a]
 generalize (Coalgebra.comul (R:=k)).rTensor A (Coalgebra.comul a)=t
 induction t using TensorProduct.induction_on with
 | zero=>simp
 | tmul x c =>
   induction x using TensorProduct.induction_on with
   | zero=>simp
   | tmul u v=>simp[mul_assoc]
   | add x y hx hy=>rw[add_tmul,map_add,map_add,map_add,map_add,map_add,hx,hy]
 | add x y hx hy=>rw[map_add,map_add,map_add,map_add,map_add,hx,hy]
private lemma q07 (g:A →ₐ[k] k) : ptMul (ptOne k A) g= g:=by
 apply AlgHom.ext;intro a
 have h1 : (Algebra.TensorProduct.lift (ptOne k A) g (fun _ _=>Commute.all _ _)).toLinearMap =
     (Algebra.TensorProduct.lift (AlgHom.id k k) g (fun _ _=>Commute.all _ _)).toLinearMap ∘ₗ
       (Coalgebra.counit (R:=k)).rTensor A:=by
   apply TensorProduct.ext';intro u v;rfl
 change (Algebra.TensorProduct.lift (ptOne k A) g (fun _ _=>Commute.all _ _)).toLinearMap
   (Coalgebra.comul a)= g a
 rw[h1,LinearMap.comp_apply,rTensor_counit_comul];simp
private lemma q08 (g:A →ₐ[k] k) : ptMul g (ptOne k A)= g:=by
 apply AlgHom.ext;intro a
 have h1 : (Algebra.TensorProduct.lift g (ptOne k A) (fun _ _=>Commute.all _ _)).toLinearMap =
     (Algebra.TensorProduct.lift g (AlgHom.id k k) (fun _ _=>Commute.all _ _)).toLinearMap ∘ₗ
       (Coalgebra.counit (R:=k)).lTensor A:=by
   apply TensorProduct.ext';intro u v;rfl
 change (Algebra.TensorProduct.lift g (ptOne k A) (fun _ _=>Commute.all _ _)).toLinearMap
   (Coalgebra.comul a)= g a
 rw[h1,LinearMap.comp_apply,lTensor_counit_comul];simp
private lemma q09 (g:A →ₐ[k] k) : ptMul (ptInv g) g=ptOne k A:=by
 apply AlgHom.ext;intro a
 have h:=congrArg g (HopfAlgebra.mul_antipode_rTensor_comul_apply (R:=k) a)
 have key : (Algebra.TensorProduct.lift (ptInv g) g (fun _ _=>Commute.all _ _)).toLinearMap =
     g.toLinearMap ∘ₗ LinearMap.mul' k A ∘ₗ (HopfAlgebra.antipode k).rTensor A:=by
   apply TensorProduct.ext';intro x y;simp[ptInv,HopfAlgebra.antipodeAlgHom]
 change (Algebra.TensorProduct.lift (ptInv g) g (fun _ _=>Commute.all _ _)).toLinearMap
   (Coalgebra.comul a)=Coalgebra.counit a
 rw[key,LinearMap.comp_apply,LinearMap.comp_apply]
 change g (LinearMap.mul' k A ((HopfAlgebra.antipode k).rTensor A (Coalgebra.comul a)))=_
 rw[h,AlgHom.commutes];rfl
structure Pt (k A:Type u) [CommRing k] [CommRing A] [HopfAlgebra k A] where
 hom : A →ₐ[k] k
private lemma Pt.ext_iff (g h:Pt k A) : g=h↔ g.hom=h.hom:=by
 cases g;cases h;simp
noncomputable instance : Group (Pt k A) where
 mul g h:=⟨ptMul g.hom h.hom⟩
 one:=⟨ptOne k A⟩
 inv g:=⟨ptInv g.hom⟩
 mul_assoc a b c:=(Pt.ext_iff _ _).mpr (q06 a.hom b.hom c.hom)
 one_mul a:=(Pt.ext_iff _ _).mpr (q07 a.hom)
 mul_one a:=(Pt.ext_iff _ _).mpr (q08 a.hom)
 inv_mul_cancel a:=(Pt.ext_iff _ _).mpr (q09 a.hom)
private lemma q10 (p:A →ₐ[k] k) : (rightTrans p).toLinearMap =
     (TensorProduct.rid k A).toLinearMap ∘ₗ p.toLinearMap.lTensor A ∘ₗ Coalgebra.comul:=by
 have key : (Algebra.TensorProduct.lift (AlgHom.id k A) ((ofId k A).comp p)
     (fun _ _=>Commute.all _ _)).toLinearMap =
     (TensorProduct.rid k A).toLinearMap ∘ₗ p.toLinearMap.lTensor A:=by
   apply TensorProduct.ext';intro u v
   simp[algebraMap_eq_smul_one]
 ext x;exact congrArg (fun F:A ⊗[k] A →ₗ[k] A=>F (Coalgebra.comul x)) key
private lemma q11 (p:A →ₐ[k] k) : (leftShift p).toLinearMap =
     (TensorProduct.lid k A).toLinearMap ∘ₗ p.toLinearMap.rTensor A ∘ₗ Coalgebra.comul:=by
 have key : (Algebra.TensorProduct.lift ((ofId k A).comp p) (AlgHom.id k A)
     (fun _ _=>Commute.all _ _)).toLinearMap =
     (TensorProduct.lid k A).toLinearMap ∘ₗ p.toLinearMap.rTensor A:=by
   apply TensorProduct.ext';intro u v
   simp[algebraMap_eq_smul_one]
 ext x;exact congrArg (fun F:A ⊗[k] A →ₗ[k] A=>F (Coalgebra.comul x)) key
private lemma q12 (x g:Pt k A) (a:A) :
   x.hom (rightTrans g.hom a)=(x* g).hom a:=by
 change (x.hom.toLinearMap ∘ₗ (rightTrans g.hom).toLinearMap) a=ptMul x.hom g.hom a
 rw[q10,q05]
 simp only [LinearMap.comp_apply]
 generalize (Coalgebra.comul (R:=k) a)=t
 induction t using TensorProduct.induction_on with
 | zero=>simp
 | tmul u v=>simp[mul_comm]
 | add s t hs ht=>rw[map_add,map_add,map_add,map_add,map_add,hs,ht]
private lemma q13 (x g:Pt k A) (a:A) :
   x.hom (leftShift g.hom a)=(g*x).hom a:=by
 change (x.hom.toLinearMap ∘ₗ (leftShift g.hom).toLinearMap) a=ptMul g.hom x.hom a
 rw[q11,q05]
 simp only [LinearMap.comp_apply]
 generalize (Coalgebra.comul (R:=k) a)=t
 induction t using TensorProduct.induction_on with
 | zero=>simp
 | tmul u v=>simp
 | add s t hs ht=>rw[map_add,map_add,map_add,map_add,map_add,hs,ht]
private lemma q14 (x g:Pt k A) (a:A) :
   x.hom (leftTrans g.hom a)=(g⁻¹ * x).hom a :=
 q13 x g⁻¹ a
private lemma q15 (g:Pt k A) (a:A) :
   Coalgebra.comul (rightTrans g.hom a)=(rightTrans g.hom).toLinearMap.lTensor A
     (Coalgebra.comul a):=by
 have hstep : Coalgebra.comul (R:=k) ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
     g.hom.toLinearMap.lTensor A =
   (TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ g.hom.toLinearMap.lTensor (A ⊗[k] A) ∘ₗ
     (Coalgebra.comul (R:=k)).rTensor A:=by
   apply TensorProduct.ext';intro u v;simp
 have key2 : (TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ g.hom.toLinearMap.lTensor (A ⊗[k] A) ∘ₗ
     (TensorProduct.assoc k A A A).symm.toLinearMap =
   ((TensorProduct.rid k A).toLinearMap ∘ₗ g.hom.toLinearMap.lTensor A).lTensor A:=by
   apply TensorProduct.ext';intro u w
   induction w using TensorProduct.induction_on with
   | zero=>simp
   | tmul x y=>simp
   | add s t hs ht=>rw[tmul_add,map_add,map_add,hs,ht]
 change Coalgebra.comul ((rightTrans g.hom).toLinearMap a)=_
 rw[q10]
 have h1:=congrArg (fun F=>F (Coalgebra.comul a)) hstep
 have h2:=congrArg (fun F=>F ((Coalgebra.comul (R:=k)).lTensor A (Coalgebra.comul a))) key2
 simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap] at h1 h2 ⊢
 exact h1.trans ((congrArg (fun z=>(TensorProduct.rid k (A ⊗[k] A))
   (g.hom.toLinearMap.lTensor (A ⊗[k] A) z))
   (Coalgebra.coassoc_symm_apply (R:=k) a).symm).trans
   (h2.trans (by rw[← LinearMap.comp_apply,← LinearMap.lTensor_comp];rfl)))
private lemma q16 (g h:Pt k A) :
   rightTrans (g*h).hom=(rightTrans g.hom).comp (rightTrans h.hom):=by
 apply AlgHom.ext;intro a
 change (rightTrans (g*h).hom).toLinearMap a =
   (rightTrans g.hom).toLinearMap (rightTrans h.hom a)
 rw[q10 (g*h).hom,q10 g.hom]
 simp only [LinearMap.comp_apply,q15]
 generalize (Coalgebra.comul (R:=k) a)=t
 induction t using TensorProduct.induction_on with
 | zero=>simp
 | tmul u v=>simp[q12 g h v]
 | add s t hs ht=>rw[map_add,map_add,map_add,map_add,map_add,hs,ht]
private lemma q17 : rightTrans (1:Pt k A).hom=AlgHom.id k A:=by
 apply AlgHom.ext;intro a
 change (rightTrans (1:Pt k A).hom).toLinearMap a= a
 rw[q10]
 change (TensorProduct.rid k A) ((Coalgebra.counit (R:=k)).lTensor A (Coalgebra.comul a))= a
 rw[lTensor_counit_comul];simp
private lemma q18 (g:Pt k A) :
   conjAction g.hom=(rightTrans g.hom).comp (leftTrans g.hom):=rfl
private lemma q19 (x g:Pt k A) (a:A) :
   x.hom (conjAction g.hom a)=(g⁻¹ * x* g).hom a:=by
 rw[q18,AlgHom.comp_apply,q12,q14,mul_assoc]
private lemma q20 (g:A →ₐ[k] k) (a:A) :
   counitAlgHom k A (conjAction g a)=counitAlgHom k A a:=by
 have h:=q19 (1:Pt k A) ⟨g⟩ a
 rw[mul_one,inv_mul_cancel] at h
 exact h
private lemma q21 (g:A →ₐ[k] k) {a:A} (ha:a∈ augSubmodule k A) :
   conjAction g a∈ augSubmodule k A:=by
 change counitAlgHom k A (conjAction g a)=0
 rw[q20];exact ha
private lemma q22 (g:A →ₐ[k] k) {a:A} (ha:a∈ augmentationIdeal k A ^ 2) :
   conjAction g a∈ augmentationIdeal k A ^ 2:=by
 have hle : (augmentationIdeal k A).map (conjAction g).toRingHom≤ augmentationIdeal k A:=by
   rw[Ideal.map_le_iff_le_comap];intro x hx;exact q21 g hx
 exact Ideal.pow_right_mono hle 2 (by rw[← Ideal.map_pow];exact Ideal.mem_map_of_mem _ ha)
noncomputable def conjIdeal (g:Pt k A) : augSubmodule k A →ₗ[k] augSubmodule k A :=
 (conjAction g.hom).toLinearMap.restrict (fun _ hx=>q21 g.hom hx)
noncomputable def conjCotangent (g:Pt k A) : CotangentSpace k A →ₗ[k] CotangentSpace k A :=
 Submodule.mapQ (augSqSubmodule k A) (augSqSubmodule k A) (conjIdeal g)
   (fun _ hx=>q22 g.hom hx)
end HopfPoints
section SmoothnessAndPoints
variable {k A:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
structure PtDer (k A:Type u) [CommRing k] [CommRing A] [Bialgebra k A] where
 toLinearMap : A →ₗ[k] k
 leibniz : ∀ a b : A,toLinearMap (a*b) =
   counitAlgHom k A a•toLinearMap b+counitAlgHom k A b•toLinearMap a
private lemma PtDer.map_one (D:PtDer k A) : D.toLinearMap 1=0:=by
 have h:=D.leibniz 1 1
 have h1 : counitAlgHom k A 1=1:=OneHomClass.map_one (counitAlgHom k A)
 rw[mul_one,h1,one_smul] at h
 have h2:=congrArg (· - D.toLinearMap 1) h
 simpa[sub_self] using h2.symm
private lemma PtDer.map_algebraMap (D:PtDer k A) (c:k) :
   D.toLinearMap (algebraMap k A c)=0:=by
 rw[algebraMap_eq_smul_one,map_smul,D.map_one,smul_zero]
private lemma PtDer.map_augSq (D:PtDer k A) {a:A} (ha:a∈ augmentationIdeal k A ^ 2) :
   D.toLinearMap a=0:=by
 rw[pow_two] at ha
 refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
 · change counitAlgHom k A x=0 at hx
   change counitAlgHom k A y=0 at hy
   rw[D.leibniz,hx,hy,zero_smul,zero_smul,add_zero]
 · rw[map_add,hx,hy,add_zero]
noncomputable def projAug (k A:Type u) [CommRing k] [CommRing A] [Bialgebra k A] :
   A →ₗ[k] augSubmodule k A where
 toFun a:=⟨a - algebraMap k A (counitAlgHom k A a),by
   change counitAlgHom k A _=0;rw[map_sub,AlgHom.commutes];exact sub_self _⟩
 map_add' a b:=Subtype.ext (by
   change a+b - algebraMap k A (counitAlgHom k A (a+b)) =
     (a - algebraMap k A (counitAlgHom k A a)) +
     (b - algebraMap k A (counitAlgHom k A b))
   rw[map_add,map_add];ring)
 map_smul' c a:=Subtype.ext (by
   change c• a - algebraMap k A (counitAlgHom k A (c• a)) =
     c•(a - algebraMap k A (counitAlgHom k A a))
   rw[map_smul,smul_sub,smul_eq_mul,smul_def,smul_def,map_mul])
noncomputable def ptDerOfDual (φ : Module.Dual k (CotangentSpace k A)) : PtDer k A where
 toLinearMap := φ ∘ₗ cotangentProj k A ∘ₗ projAug k A
 leibniz a b:=by
   set ε := counitAlgHom k A
   have hsq : (projAug k A a).1*(projAug k A b).1∈ augmentationIdeal k A ^ 2:=by
     rw[pow_two];exact mul_mem_mul (projAug k A a).2 (projAug k A b).2
   have hid : (projAug k A (a*b) - (ε a•projAug k A b + ε b•projAug k A a)).1 =
       (projAug k A a).1*(projAug k A b).1:=by
     change a*b - algebraMap k A (ε (a*b)) -
         (ε a•(b - algebraMap k A (ε b)) + ε b•(a - algebraMap k A (ε a))) =
       (a - algebraMap k A (ε a))*(b - algebraMap k A (ε b))
     simp only [map_mul,smul_def];ring
   have hq : cotangentProj k A (projAug k A (a*b)) =
       ε a•cotangentProj k A (projAug k A b) + ε b•cotangentProj k A (projAug k A a):=by
     apply sub_eq_zero.mp
     have hrw : cotangentProj k A (projAug k A (a*b) -
         (ε a•projAug k A b + ε b•projAug k A a)) =
       cotangentProj k A (projAug k A (a*b)) -
         (ε a•cotangentProj k A (projAug k A b) + ε b•cotangentProj k A (projAug k A a)):=by
       rw[map_sub,map_add,map_smul,map_smul]
     rw[← hrw]
     exact (Submodule.Quotient.mk_eq_zero (augSqSubmodule k A)).mpr
       (by change (projAug k A (a*b) - _).1∈ augmentationIdeal k A ^ 2;rwa[hid])
   simp only [LinearMap.comp_apply]
   rw[hq,map_add,map_smul,map_smul]
noncomputable def invDer (D:PtDer k A) : Derivation k A A where
 toLinearMap:=(TensorProduct.rid k A).toLinearMap ∘ₗ D.toLinearMap.lTensor A ∘ₗ Coalgebra.comul
 map_one_eq_zero':=by
   change ((TensorProduct.rid k A).toLinearMap ∘ₗ D.toLinearMap.lTensor A)
     (Coalgebra.comul (1:A))=0
   rw[show Coalgebra.comul (1:A)=(1:A) ⊗ₜ[k] (1:A) from map_one
     (Bialgebra.comulAlgHom k A)]
   simp[D.map_one]
 leibniz' a b:=by
   change ((TensorProduct.rid k A).toLinearMap ∘ₗ D.toLinearMap.lTensor A)
     (Bialgebra.comulAlgHom k A (a*b))=_
   rw[map_mul (Bialgebra.comulAlgHom k A)]
   change ((TensorProduct.rid k A).toLinearMap ∘ₗ D.toLinearMap.lTensor A)
     (Coalgebra.comul a*Coalgebra.comul b)=_
   have hε : ∀ t : A ⊗[k] A,
       (TensorProduct.rid k A) ((counitAlgHom k A).toLinearMap.lTensor A t) =
         (TensorProduct.rid k A) ((Coalgebra.counit (R:=k)).lTensor A t):= fun _=>rfl
   have ha:= lTensor_counit_comul (R:=k) a
   have hb:= lTensor_counit_comul (R:=k) b
   have key : ∀ s t : A ⊗[k] A,
       (TensorProduct.rid k A) (D.toLinearMap.lTensor A (s*t)) =
         (TensorProduct.rid k A) ((Coalgebra.counit (R:=k)).lTensor A s) *
           (TensorProduct.rid k A) (D.toLinearMap.lTensor A t) +
         (TensorProduct.rid k A) ((Coalgebra.counit (R:=k)).lTensor A t) *
           (TensorProduct.rid k A) (D.toLinearMap.lTensor A s):=by
     intro s t
     induction s using TensorProduct.induction_on with
     | zero=>simp
     | tmul u₁ v₁ =>
       induction t using TensorProduct.induction_on with
       | zero=>simp
       | tmul u₂ v₂ =>
         simp only [tmul_mul_tmul,lTensor_tmul,
           rid_tmul]
         rw[D.leibniz v₁ v₂]
         change (counitAlgHom k A v₁*D.toLinearMap v₂ +
             counitAlgHom k A v₂*D.toLinearMap v₁)•(u₁*u₂)=_
         rw[add_smul,smul_mul_smul_comm,smul_mul_smul_comm]
         have heq1 : counitAlgHom k A v₁=Coalgebra.counit (R:=k) v₁:=rfl
         have heq2 : counitAlgHom k A v₂=Coalgebra.counit (R:=k) v₂:=rfl
         rw[heq1,heq2];ring
       | add x y hx hy=>simp only [mul_add,add_mul,map_add,hx,hy];abel
     | add x y hx hy=>simp only [add_mul,mul_add,map_add,hx,hy];abel
   simpa[ha,hb,smul_eq_mul,add_comm] using key (Coalgebra.comul a) (Coalgebra.comul b)
private lemma q23 (D:PtDer k A) (a:A) :
   counitAlgHom k A (invDer D a)=D.toLinearMap a:=by
 have key : (counitAlgHom k A).toLinearMap ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
     D.toLinearMap.lTensor A =
   D.toLinearMap ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ
     (Coalgebra.counit (R:=k)).rTensor A:=by
   apply TensorProduct.ext';intro u v
   change counitAlgHom k A (D.toLinearMap v•u) =
     D.toLinearMap (Coalgebra.counit (R:=k) u• v)
   rw[map_smul,map_smul,smul_eq_mul,smul_eq_mul]
   exact mul_comm (D.toLinearMap v) (Coalgebra.counit (R:=k) u)
 have h:=congrArg (fun F:A ⊗[k] A →ₗ[k] k=>F (Coalgebra.comul a)) key
 simpa[invDer,rTensor_counit_comul] using h
private lemma q24 (D:PtDer k A) (a:A) :
   Coalgebra.comul (invDer D a)=(invDer D).toLinearMap.lTensor A (Coalgebra.comul a):=by
 have hstep : Coalgebra.comul (R:=k) ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
     D.toLinearMap.lTensor A =
   (TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ D.toLinearMap.lTensor (A ⊗[k] A) ∘ₗ
     (Coalgebra.comul (R:=k)).rTensor A:=by
   apply TensorProduct.ext';intro u v;simp
 have key2 : (TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ D.toLinearMap.lTensor (A ⊗[k] A) ∘ₗ
     (TensorProduct.assoc k A A A).symm.toLinearMap =
   ((TensorProduct.rid k A).toLinearMap ∘ₗ D.toLinearMap.lTensor A).lTensor A:=by
   apply TensorProduct.ext';intro u w
   induction w using TensorProduct.induction_on with
   | zero=>simp
   | tmul x y=>simp
   | add s t hs ht=>rw[tmul_add,map_add,map_add,hs,ht]
 have h1:=congrArg (fun F=>F (Coalgebra.comul a)) hstep
 have h2:=congrArg (fun F=>F ((Coalgebra.comul (R:=k)).lTensor A (Coalgebra.comul a))) key2
 simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap] at h1 h2
 change Coalgebra.comul ((TensorProduct.rid k A) (D.toLinearMap.lTensor A (Coalgebra.comul a)))=_
 exact h1.trans ((congrArg (fun z=>(TensorProduct.rid k (A ⊗[k] A))
   (D.toLinearMap.lTensor (A ⊗[k] A) z))
   (Coalgebra.coassoc_symm_apply (R:=k) a).symm).trans
   (h2.trans (by rw[← LinearMap.comp_apply,← LinearMap.lTensor_comp];rfl)))
noncomputable def iterDer {r:ℕ} (D:Fin r→Derivation k A A) :
   (Fin r →₀ ℕ)→(A →ₗ[k] A) :=
 fun α => Fin.foldr r (fun i acc=>((D i).toLinearMap ^ (α i)).comp acc) LinearMap.id
private lemma q25 : ∀ (m:ℕ) (D':Fin m→Derivation k A A),
   Fin.foldr m (fun i acc=>((D' i).toLinearMap ^ (0:ℕ)).comp acc) LinearMap.id=LinearMap.id
 | 0,_=>rfl | m+1,D'=>by
   rw[Fin.foldr_succ,pow_zero,q25 m (fun i=>D' i.succ)];rfl
private lemma q26 {r:ℕ} (D:Fin r→Derivation k A A) (a:A) :
   iterDer D 0 a= a :=
 congrArg (fun F:A →ₗ[k] A=>F a) (q25 r D)
private lemma q27 {r:ℕ} (D:Fin r→Derivation k A A) {α : Fin r →₀ ℕ}
   (hα : α ≠ 0) : iterDer D α 1=0:=by
 have hex : ∃ i,α i≠0:=by by_contra hall;push Not at hall;exact hα (Finsupp.ext hall)
 suffices ∀ (m:ℕ) (D':Fin m→Derivation k A A) (β : Fin m → ℕ),(∃ i,β i≠0) →
     Fin.foldr m (fun i acc=>((D' i).toLinearMap ^ (β i)).comp acc) LinearMap.id 1=0 from
   this r D (fun i => α i) hex
 intro m;induction m with
 | zero=>rintro _ _ ⟨i,_⟩;exact Fin.elim0 i
 | succ m ihm =>
   intro D' β ⟨i,hi⟩
   rw[Fin.foldr_succ,LinearMap.comp_apply]
   by_cases hr : ∃ j : Fin m,β j.succ≠0
   · rw[ihm (fun t=>D' t.succ) (fun t => β t.succ) hr,map_zero]
   · push Not at hr
     have h0 : β 0≠0:=by
       cases i using Fin.cases with
       | zero=>exact hi
       | succ j=>exact absurd (hr j) hi
     simp_rw[hr]
     rw[congrArg (fun F:A →ₗ[k] A=>F 1) (q25 m (fun t=>D' t.succ))]
     obtain ⟨t,ht⟩:=Nat.exists_eq_succ_of_ne_zero h0
     rw[ht,pow_succ,mul_apply]
     change ((D' 0).toLinearMap ^ t) (D' 0 1)=0
     rw[Derivation.map_one_eq_zero,map_zero]
private lemma q28 {k B:Type u} [CommRing k] [CommRing B] [Algebra k B]
   (d:Derivation k B B) (n:ℕ) (a b:B) : (d.toLinearMap ^ n) (a*b) =
     ∑ i∈Finset.range (n+1),
       (n.choose i : k)•((d.toLinearMap ^ i) a*(d.toLinearMap ^ (n - i)) b):=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw[pow_succ',mul_apply,ih,map_sum]
   simp_rw[map_smul]
   have hstep : ∀ i : ℕ,
       d.toLinearMap ((d.toLinearMap ^ i) a*(d.toLinearMap ^ (n - i)) b) =
         (d.toLinearMap ^ (i+1)) a*(d.toLinearMap ^ (n - i)) b +
         (d.toLinearMap ^ i) a*(d.toLinearMap ^ (n - i+1)) b:= fun i=>by
     change d ((d.toLinearMap ^ i) a*(d.toLinearMap ^ (n - i)) b)=_
     rw[d.leibniz,pow_succ',pow_succ',mul_apply,mul_apply]
     simp[smul_eq_mul,mul_comm ((d.toLinearMap ^ (n - i)) b),add_comm]
   simp_rw[hstep,smul_add,sum_add_distrib]
   rw[sum_range_succ,sum_range_succ',sum_range_succ,
     sum_range_succ']
   simp only [Nat.choose_self,Nat.choose_zero_right,Nat.sub_self,Nat.sub_zero,
     cast_one,one_smul]
   have hmid : ∑ i∈Finset.range n,
         (n.choose i : k)•((d.toLinearMap ^ (i+1)) a*(d.toLinearMap ^ (n - i)) b) +
       ∑ i∈Finset.range n,
         (n.choose (i+1) : k) •
           ((d.toLinearMap ^ (i+1)) a*(d.toLinearMap ^ (n - (i+1)+1)) b) =
       ∑ i∈Finset.range n,
         ((n+1).choose (i+1) : k) •
           ((d.toLinearMap ^ (i+1)) a*(d.toLinearMap ^ (n+1 - (i+1))) b):=by
     rw[← sum_add_distrib]
     refine sum_congr rfl fun i hi => ?_
     have hlt : i < n:= mem_range.mp hi
     rw[show n - (i+1)+1= n - i by omega,show n+1 - (i+1)= n - i by omega,
       ← add_smul,← cast_add,Nat.choose_succ_succ]
   rw[← hmid];abel
noncomputable def taylorHom [CharZero k] {r:ℕ} (D:Fin r→Derivation k A A) :
   A →ₐ[k] MvPowerSeries (Fin r) k where
 toFun a α := (∏ i : Fin r,((α i).factorial : k))⁻¹ *
   counitAlgHom k A (iterDer D α a)
 map_one':=by
   ext α
   change (∏ i : Fin r,((α i).factorial : k))⁻¹ *
     counitAlgHom k A (iterDer D α 1)=(MvPowerSeries.coeff α) 1
   by_cases hα : α = 0
   · subst hα;simp[q26,MvPowerSeries.coeff_zero_one]
   · rw[q27 D hα,map_zero,mul_zero,MvPowerSeries.coeff_one,if_neg hα]
 map_mul' a b:=by
   ext α
   let f : A→MvPowerSeries (Fin r) k:= fun z β =>
     (∏ i,((β i).factorial : k))⁻¹ * counitAlgHom k A (iterDer D β z)
   change (MvPowerSeries.coeff α) (f (a*b))=(MvPowerSeries.coeff α) (f a* f b)
   rw[MvPowerSeries.coeff_mul]
   simp only [MvPowerSeries.coeff_apply]
   have hiter : ∀ (m:ℕ) (D':Fin m→Derivation k A A) (β : Fin m → ℕ) (x y:A),
       (∏ i : Fin m,((β i).factorial : k))⁻¹ •
         Fin.foldr m (fun i acc=>((D' i).toLinearMap ^ (β i)).comp acc) LinearMap.id (x*y) =
       ∑ β₁∈Fintype.piFinset (fun i:Fin m=>Finset.range (β i+1)),
         ((∏ i,((β₁ i).factorial : k))⁻¹ •
           Fin.foldr m (fun i acc=>((D' i).toLinearMap ^ (β₁ i)).comp acc) LinearMap.id x) *
         ((∏ i,((β i - β₁ i).factorial : k))⁻¹ •
           Fin.foldr m (fun i acc=>((D' i).toLinearMap ^ (β i - β₁ i)).comp acc)
             LinearMap.id y):=by
     intro m;induction m with
     | zero=>intro D' β x y;simp
     | succ m ih =>
       intro D' β x y
       rw[Fin.foldr_succ,LinearMap.comp_apply,Fin.prod_univ_succ,mul_inv,mul_smul]
       have hsub:=ih (fun i=>D' i.succ) (fun i => β i.succ) x y
       rw[← map_smul,hsub,map_sum]
       simp_rw[q28,smul_sum]
       have hchoose : ∀ j∈Finset.range (β 0+1),
           (((β 0).factorial : k)⁻¹ * ((β 0).choose j : k)) =
             ((j.factorial : k)⁻¹ * ((β 0 - j).factorial : k)⁻¹):=by
         intro j hj
         have hle : j ≤ β 0:=Nat.lt_succ_iff.mp (mem_range.mp hj)
         have hf : ((β 0).factorial : k) =
             ((β 0).choose j : k)*(j.factorial : k)*((β 0 - j).factorial : k):=by
           exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
         have h1 : (j.factorial : k)≠0:=cast_ne_zero.mpr (Nat.factorial_ne_zero _)
         have h2 : ((β 0 - j).factorial : k)≠0:=cast_ne_zero.mpr (Nat.factorial_ne_zero _)
         have h3 : ((β 0).factorial : k)≠0:=cast_ne_zero.mpr (Nat.factorial_ne_zero _)
         field_simp [h1,h2,h3];linear_combination -hf
       trans (∑ β₁∈Fintype.piFinset (fun i:Fin m=>Finset.range (β i.succ+1)),
           ∑ j∈Finset.range (β 0+1),
             (((j.factorial : k)⁻¹ * ∏ i : Fin m,((β₁ i).factorial : k)⁻¹) •
               ((D' 0).toLinearMap ^ j)
                 (Fin.foldr m (fun i acc=>((D' i.succ).toLinearMap ^ (β₁ i)).comp acc)
                   LinearMap.id x)) *
             ((((β 0 - j).factorial : k)⁻¹ * ∏ i : Fin m,((β i.succ - β₁ i).factorial : k)⁻¹) •
               ((D' 0).toLinearMap ^ (β 0 - j))
                 (Fin.foldr m (fun i acc=>((D' i.succ).toLinearMap ^ (β i.succ - β₁ i)).comp acc)
                   LinearMap.id y)))
       · refine sum_congr rfl fun β₁ _=>sum_congr rfl fun j hj => ?_
         simp only [map_smul,smul_mul_smul_comm,Finset.prod_inv_distrib,← mul_smul]
         congr 1
         rw[← mul_assoc,hchoose j hj];ring
       · rw[sum_comm,← Finset.sum_product']
         refine sum_bij (fun (p:ℕ × (Fin m → ℕ)) _=>Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
         · rintro ⟨j,β₁⟩ hp
           simp only [Finset.mem_product,Fintype.mem_piFinset,mem_range] at hp ⊢
           intro i;cases i using Fin.cases with
           | zero=>exact hp.1
           | succ i=>exact hp.2 i
         · rintro ⟨j₁,β₁⟩ _ ⟨j₂,β₂⟩ _ h
           exact Prod.ext (congrFun h 0) (funext fun i=>congrFun h i.succ)
         · intro γ hγ
           refine ⟨⟨γ 0,fun i => γ i.succ⟩,?_,by ext i;cases i using Fin.cases <;> rfl⟩
           simp only [Finset.mem_product,Fintype.mem_piFinset,mem_range] at hγ ⊢
           exact ⟨hγ 0,fun i=>hγ i.succ⟩
         · rintro ⟨j,β₁⟩ _
           simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.foldr_succ,
             LinearMap.comp_apply,Finset.prod_inv_distrib,mul_inv]
   have hmain:=congrArg (counitAlgHom k A) (hiter r D (fun i => α i) a b)
   simp only [map_smul,map_sum,map_mul,smul_eq_mul] at hmain
   change _*counitAlgHom k A
       (Fin.foldr r (fun i acc=>((D i).toLinearMap ^ (α i)).comp acc) LinearMap.id (a*b))=_
   rw[hmain]
   refine sum_bij
     (fun (β₁ : Fin r → ℕ) _ =>
       (Finsupp.equivFunOnFinite.symm β₁,Finsupp.equivFunOnFinite.symm (fun i => α i - β₁ i)))
     ?_ ?_ ?_ ?_
   · intro β₁ hβ₁
     simp only [Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff] at hβ₁
     rw[Finset.HasAntidiagonal.mem_antidiagonal];ext i
     change β₁ i+(α i - β₁ i) = α i
     exact Nat.add_sub_of_le (hβ₁ i)
   · intro β₁ _ β₂ _ h
     ext i;exact congrArg (fun p=>p.1 i) h
   · rintro ⟨p₁,p₂⟩ hp
     rw[Finset.HasAntidiagonal.mem_antidiagonal] at hp
     refine ⟨fun i=>p₁ i,?_,?_⟩
     · simp only [Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]
       intro i;rw[← hp];exact Nat.le_add_right _ _
     · ext i <;> simp[Finsupp.equivFunOnFinite,← hp]
   · intro β₁ _;rfl
 map_zero':=by
   ext α
   change (∏ i,((α i).factorial : k))⁻¹ * counitAlgHom k A (iterDer D α 0)=0
   simp
 map_add' a b:=by
   ext α
   change _*counitAlgHom k A (iterDer D α (a+b)) =
     _*counitAlgHom k A (iterDer D α a) +
     _*counitAlgHom k A (iterDer D α b)
   rw[map_add,map_add,mul_add]
 commutes' c:=by
   ext α
   change (∏ i,((α i).factorial : k))⁻¹ *
       counitAlgHom k A (iterDer D α (algebraMap k A c)) =
     (MvPowerSeries.coeff α) (algebraMap k (MvPowerSeries (Fin r) k) c)
   rw[algebraMap_eq_smul_one,algebraMap_eq_smul_one,
     map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]
   by_cases hα : α = 0
   · subst hα;simp[q26,MvPowerSeries.coeff_zero_one]
   · rw[q27 D hα,map_zero,mul_zero,mul_zero,MvPowerSeries.coeff_one,
       if_neg hα,mul_zero]
private lemma q29 [CharZero k] [FiniteType k A] :
   ∃ (r:ℕ) (Ds:Fin r→PtDer k A),∀ a : A,taylorHom (fun i=>invDer (Ds i)) a=0 →
       ∃ s : A,s ∉ augmentationIdeal k A∧s* a=0:=by
 have hnoeth : IsNoetherianRing A:=FiniteType.isNoetherianRing k A
 have hfg : (augmentationIdeal k A).FG:=hnoeth.noetherian _
 have hfin : Module.Finite k (CotangentSpace k A):=by
   obtain ⟨S,hS⟩:=hfg
   have hmemS : ∀ x,x∈Ideal.span (S:Set A)→ x∈ augSubmodule k A:= fun x hx=>by
     change x∈ augmentationIdeal k A;rwa[← hS]
   let gen : S→ CotangentSpace k A:= fun s =>
     cotangentProj k A ⟨s.1,hmemS s.1 (Ideal.subset_span s.2)⟩
   refine Module.Finite.of_surjective (Finsupp.linearCombination k gen) fun q => ?_
   obtain ⟨⟨a,ha⟩,rfl⟩:= mk_surjective _ q
   have ha' : a∈Ideal.span (S:Set A):=hS.symm ▸ ha
   refine span_induction
     (p:= fun x hx=>∃ c : S →₀ k,
       Finsupp.linearCombination k gen c=cotangentProj k A ⟨x,hmemS x hx⟩)
     (fun x hx=>⟨Finsupp.single ⟨x,hx⟩ 1,by simp[gen]⟩)
     ⟨0,by simp;rfl⟩
     (fun x y _ _ ⟨cx,hcx⟩ ⟨cy,hcy⟩=>⟨cx+cy,by rw[map_add,hcx,hcy];rfl⟩)
     (fun r x hx ⟨cx,hcx⟩ => ?_) ha'
   set ε := counitAlgHom k A
   refine ⟨ε r•cx,?_⟩
   rw[map_smul,hcx,← map_smul,cotangentProj,Submodule.mkQ_apply,Submodule.mkQ_apply,
     Submodule.Quotient.eq]
   change ε r•x - r*x∈ augmentationIdeal k A ^ 2
   have hr0 : algebraMap k A (ε r) - r∈ augmentationIdeal k A:=by
     change ε (algebraMap k A (ε r) - r)=0;simp
   rw[show ε r•x - r*x=(algebraMap k A (ε r) - r)*x by rw[smul_def,sub_mul],
     pow_two]
   exact mul_mem_mul hr0 (hmemS x hx)
 let r:= finrank k (CotangentSpace k A)
 let bCot : Module.Basis (Fin r) k (CotangentSpace k A):= finBasis k _
 choose xRep hxRep using fun i : Fin r=>mk_surjective _ (bCot i)
 let Ds : Fin r→PtDer k A:= fun i=>ptDerOfDual (bCot.coord i)
 let D : Fin r→Derivation k A A:= fun i=>invDer (Ds i)
 refine ⟨r,Ds,?_⟩
 have hDx' : ∀ i j : Fin r,counitAlgHom k A (D i (xRep j).1) =
     if i=j then 1 else 0:=by
   intro i j;rw[q23]
   have h0 : counitAlgHom k A (xRep j).1=0:=(xRep j).2
   have hpr : projAug k A (xRep j).1=xRep j:=Subtype.ext (by
     change (xRep j).1 - algebraMap k A (counitAlgHom k A (xRep j).1)=(xRep j).1
     rw[h0,map_zero,sub_zero])
   change bCot.coord i (cotangentProj k A (projAug k A (xRep j).1))=_
   rw[hpr,show cotangentProj k A (xRep j)=bCot j from hxRep j,
     coord_apply,repr_self,single_apply]
   by_cases hij : i=j
   · subst hij;simp
   · rw[if_neg hij,if_neg (Ne.symm hij)]
 have hpow_gen : ∀ (n:ℕ) (a:A),a∈ augmentationIdeal k A ^ n →
     ∃ P : MvPolynomial (Fin r) k,
       (∀ β ∈ P.support,(β.sum fun _ e=>e)= n) ∧
       a - MvPolynomial.aeval (fun i=>(xRep i).1) P∈ augmentationIdeal k A ^ (n+1):=by
   intro n;induction n with
   | zero =>
     intro a _
     set c:=counitAlgHom k A a
     refine ⟨MvPolynomial.C c,?_,?_⟩
     · intro β hβ
       have hne : MvPolynomial.coeff β (MvPolynomial.C c)≠0:=MvPolynomial.mem_support_iff.mp hβ
       rw[MvPolynomial.coeff_C] at hne
       have hβ0 : β = 0:=by by_contra h;exact hne (if_neg (Ne.symm h))
       simp[hβ0]
     · rw[zero_add,pow_one,MvPolynomial.aeval_C]
       exact (projAug k A a).2
   | succ n ih =>
     have h1 : ∀ a∈ augmentationIdeal k A,
         ∃ c : Fin r→ k,a - ∑ i,c i•(xRep i).1∈ augmentationIdeal k A ^ 2:=by
       intro a ha
       let q:=cotangentProj k A ⟨a,ha⟩
       refine ⟨fun i=>bCot.repr q i,?_⟩
       have hq : q=∑ i,bCot.repr q i•cotangentProj k A (xRep i) :=
         (bCot.sum_repr q).symm.trans (sum_congr rfl fun i _ =>
           congrArg (bCot.repr q i • ·) (hxRep i).symm)
       have hz : cotangentProj k A (⟨a,ha⟩ - ∑ i,bCot.repr q i•xRep i)=0:=by
         rw[map_sub,map_sum];simp_rw[map_smul];exact sub_eq_zero.mpr hq
       have hz' : (⟨a,ha⟩ - ∑ i,bCot.repr q i•xRep i : augSubmodule k A).1 ∈
           augmentationIdeal k A ^ 2 :=
         (Submodule.Quotient.mk_eq_zero (augSqSubmodule k A)).mp hz
       have hcoe : (⟨a,ha⟩ - ∑ i,bCot.repr q i•xRep i : augSubmodule k A).1 =
           a - ∑ i,bCot.repr q i•(xRep i).1:=by
         change a - (∑ i,bCot.repr q i•xRep i).1=_
         rw[coe_finsetSum];rfl
       rwa[hcoe] at hz'
     intro a ha
     rw[pow_succ] at ha
     refine Submodule.mul_induction_on ha (fun u hu v hv => ?_) (fun u v ⟨Pu,hPu1,hPu2⟩
         ⟨Pv,hPv1,hPv2⟩ => ?_)
     · obtain ⟨Pu,hPu1,hPu2⟩:=ih u hu
       obtain ⟨c,hc⟩:=h1 v hv
       refine ⟨Pu*∑ i,MvPolynomial.C (c i)*MvPolynomial.X i,?_,?_⟩
       · intro β hβ
         rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hβ) with ⟨β₁,hβ₁,β₂,hβ₂,rfl⟩
         have h2' : (β₂.sum fun _ e=>e)=1:=by
           rcases mem_biUnion.mp (MvPolynomial.support_sum hβ₂) with ⟨i,_,hi⟩
           rw[MvPolynomial.C_mul'] at hi
           have hci : c i≠0:=by intro h0;simp[h0] at hi
           rw[MvPolynomial.support_smul_eq hci,MvPolynomial.support_X,Finset.mem_singleton] at hi
           simp[hi]
         rw[Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),hPu1 β₁ hβ₁,h2']
       · set su:=MvPolynomial.aeval (fun i=>(xRep i).1) Pu
         set sv:=∑ i,c i•(xRep i).1
         have hsu_mem : su∈ augmentationIdeal k A ^ n:=by
           have hsumP:=MvPolynomial.as_sum Pu
           change MvPolynomial.aeval (fun i=>(xRep i).1) Pu∈_
           rw[hsumP,map_sum]
           refine Ideal.sum_mem _ fun β hβ => ?_
           rw[MvPolynomial.aeval_monomial,← hPu1 β hβ,algebraMap_eq_smul_one,
             smul_mul_assoc,one_mul]
           rw[Finsupp.prod,Finsupp.sum]
           have hpr : ∀ (S:Finset (Fin r)),
               ∏ i∈S,(xRep i).1 ^ β i∈ augmentationIdeal k A ^ (∑ i∈S,β i):=by
             intro S;induction S using Finset.induction_on with
             | empty=>simp
             | @insert i S hi ihS =>
               rw[Finset.prod_insert hi,Finset.sum_insert hi,pow_add]
               exact mul_mem_mul (Ideal.pow_mem_pow (xRep i).2 _) ihS
           rw[smul_def];exact Ideal.mul_mem_left _ _ (hpr β.support)
         have heval : MvPolynomial.aeval (fun i=>(xRep i).1)
             (Pu*∑ i,MvPolynomial.C (c i)*MvPolynomial.X i)=su*sv:=by
           simp[su,sv,smul_def]
         rw[heval,show u* v - su*sv=(u - su)* v+su*(v - sv) by ring]
         refine Ideal.add_mem _ ?_ ?_
         · rw[pow_succ];exact mul_mem_mul hPu2 hv
         · rw[show n+1+1= n+2 from rfl,pow_add];exact mul_mem_mul hsu_mem hc
     · refine ⟨Pu+Pv,?_,?_⟩
       · intro β hβ
         rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with h | h
         · exact hPu1 β h
         · exact hPv1 β h
       · rw[map_add,show u+ v - (MvPolynomial.aeval _ Pu+MvPolynomial.aeval _ Pv) =
           (u - MvPolynomial.aeval _ Pu)+(v - MvPolynomial.aeval _ Pv) by ring]
         exact Ideal.add_mem _ hPu2 hPv2
 have htaylor_pow : ∀ (n:ℕ) (a:A),a∈ augmentationIdeal k A ^ n →
     ∀ α : Fin r →₀ ℕ,(α.sum fun _ e=>e) < n→(taylorHom D a) α = 0:=by
   intro n a ha α hα
   have hD_pow : ∀ (d:Derivation k A A) (m:ℕ) (x:A),
       x∈ augmentationIdeal k A ^ m→ d x∈ augmentationIdeal k A ^ (m - 1):=by
     intro d m;induction m with
     | zero=>simp
     | succ m ihm =>
       intro x hx;simp only [Nat.add_sub_cancel]
       cases m with
       | zero=>simp
       | succ m =>
         rw[pow_succ] at hx
         refine Submodule.mul_induction_on hx (fun u hu v hv => ?_) (fun u v hu hv => ?_)
         · rw[d.leibniz];refine Ideal.add_mem _ ?_ ?_
           · rw[smul_eq_mul];exact Ideal.mul_mem_right _ _ hu
           · rw[smul_eq_mul,mul_comm,pow_succ]
             exact mul_mem_mul (by simpa[Nat.add_sub_cancel] using ihm u hu) hv
         · rw[map_add];exact Ideal.add_mem _ hu hv
   have hiter_pow : ∀ (m:ℕ) (D':Fin m→Derivation k A A) (β : Fin m → ℕ) (t:ℕ) (x:A),
       x∈ augmentationIdeal k A ^ t →
       Fin.foldr m (fun i acc=>((D' i).toLinearMap ^ (β i)).comp acc) LinearMap.id x ∈
         augmentationIdeal k A ^ (t - ∑ i,β i):=by
     intro m;induction m with
     | zero=>intro D' β t x hx;simpa using hx
     | succ m ihm =>
       intro D' β t x hx
       rw[Fin.foldr_succ,LinearMap.comp_apply,Fin.sum_univ_succ,add_comm (β 0),← Nat.sub_sub]
       have h1:=ihm (fun i=>D' i.succ) (fun i => β i.succ) t x hx
       generalize t - ∑ i : Fin m,β i.succ=s at h1
       generalize β 0=e
       induction e generalizing s with
       | zero=>simpa using h1
       | succ e ihe =>
         rw[pow_succ',mul_apply,Nat.sub_succ]
         exact hD_pow (D' 0) _ _ (ihe s h1)
   have hmem:=hiter_pow r D (fun i => α i) n a ha
   have hsum : (α.sum fun _ e=>e)=∑ i : Fin r,α i :=
     sum_fintype _ _ (fun _=>rfl)
   have hpos : 1≤ n - ∑ i : Fin r,α i:=by omega
   have hI : counitAlgHom k A (iterDer D α a)=0:=by
     have : iterDer D α a∈ augmentationIdeal k A:=by
       rw[← pow_one (augmentationIdeal k A)];exact pow_le_pow_right hpos hmem
     exact this
   change _*counitAlgHom k A (iterDer D α a)=0
   rw[hI,mul_zero]
 have htaylor_x : ∀ (i:Fin r) (α : Fin r →₀ ℕ),
     (α.sum fun _ e=>e)≤1 →
     (MvPowerSeries.coeff α) (taylorHom D (xRep i).1) =
       (MvPowerSeries.coeff α) (MvPowerSeries.X i):=by
   intro i α hα
   by_cases h0 : (α.sum fun _ e=>e)=0
   · have hα0 : α = 0:=by
       ext j;have hsz : (∑ t : Fin r,α t)=0:=by
         rwa[← sum_fintype _ (fun _ e=>e) (fun _=>rfl)]
       exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f:= fun t => α t)
         (fun _ _=>zero_le _) (mem_univ j)).trans hsz.le)
     subst hα0
     have hi : counitAlgHom k A (xRep i).1=0:=(xRep i).2
     change _*counitAlgHom k A (iterDer D 0 (xRep i).1)=_
     rw[q26,hi,mul_zero,MvPowerSeries.coeff_zero_X]
   · have h1 : (α.sum fun _ e=>e)=1:=by omega
     have hex : ∃ j : Fin r,α = Finsupp.single j 1:=by
       have hsum : (∑ t : Fin r,α t)=1:=by
         rwa[← sum_fintype _ (fun _ e=>e) (fun _=>rfl)]
       obtain ⟨j,_,hj⟩:=Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ one_ne_zero)
       have hle : α j≤1:=hsum ▸ Finset.single_le_sum (f:= fun t => α t)
         (fun _ _=>zero_le _) (mem_univ j)
       have hj1 : α j=1:=by omega
       refine ⟨j,Finsupp.ext fun t => ?_⟩
       by_cases htj : t=j
       · subst htj;simp[hj1]
       · rw[single_eq_of_ne htj]
         have : α j + α t≤∑ s : Fin r,α s:=by
           rw[← Finset.sum_pair (Ne.symm htj)]
           exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
             (fun _ _ _=>zero_le _)
         omega
     rcases hex with ⟨j,rfl⟩
     have hiter1 : iterDer D (Finsupp.single j 1) (xRep i).1=D j (xRep i).1:=by
       have : ∀ (m:ℕ) (D':Fin m→Derivation k A A) (j:Fin m) (x:A),
           Fin.foldr m (fun t acc =>
             ((D' t).toLinearMap ^ (if t=j then 1 else 0)).comp acc) LinearMap.id x =
             D' j x:=by
         intro m;induction m with
         | zero=>intro _ j;exact Fin.elim0 j
         | succ m ihm =>
           intro D' j x;rw[Fin.foldr_succ,LinearMap.comp_apply]
           cases j using Fin.cases with
           | zero =>
             simp only [↓reduceIte,pow_one,Fin.succ_ne_zero]
             rw[congrArg (fun F:A →ₗ[k] A=>F x) (q25 m (fun t=>D' t.succ))];rfl
           | succ j =>
             have h0 : (0:Fin (m+1))≠j.succ:=(Fin.succ_ne_zero j).symm
             simp only [h0,↓reduceIte,pow_zero,Module.End.one_apply,Fin.succ_inj]
             exact ihm (fun t=>D' t.succ) j x
       have hf : ∀ t : Fin r,(Finsupp.single j (1:ℕ)) t= if t=j then 1 else 0:= fun t=>by
         rw[single_apply];by_cases h : t=j
         · rw[if_pos h.symm,if_pos h]
         · rw[if_neg (Ne.symm h),if_neg h]
       unfold iterDer;simp_rw[hf];exact this r D j (xRep i).1
     have hprod1 : (∏ t : Fin r,(((Finsupp.single j 1) t).factorial : k))=1:=by
       refine Finset.prod_eq_one fun t _ => ?_
       by_cases h : t=j <;> simp[h]
     change (∏ t : Fin r,(((Finsupp.single j 1) t).factorial : k))⁻¹ *
         counitAlgHom k A (iterDer D (Finsupp.single j 1) (xRep i).1)=_
     rw[hprod1,inv_one,one_mul,hiter1,hDx' j i,MvPowerSeries.coeff_X]
     split_ifs with h1 h2 h2
     · rfl
     · exfalso;exact h2 (by rw[h1])
     · exfalso;exact h1 (Finsupp.single_left_injective one_ne_zero h2)
     · rfl
 have hker_pow : ∀ (n:ℕ) (a:A),taylorHom D a=0→ a∈ augmentationIdeal k A ^ n:=by
   intro n;induction n with
   | zero=>simp
   | succ n ihn =>
     intro a ha
     obtain ⟨P,hP1,hP2⟩:=hpow_gen n a (ihn a ha)
     suffices hP0 : P=0 by simpa[hP0] using hP2
     ext α
     by_cases hα : α ∈ P.support
     · have hdeg:=hP1 α hα
       have hdiff : (MvPowerSeries.coeff α)
           (taylorHom D (a - MvPolynomial.aeval (fun i=>(xRep i).1) P))=0 :=
         htaylor_pow (n+1) _ hP2 α (by omega)
       rw[map_sub,ha,zero_sub,map_neg,neg_eq_zero] at hdiff
       have hmon : ∀ (β : Fin r →₀ ℕ),(β.sum fun _ e=>e)= n →
           (MvPowerSeries.coeff α)
             (taylorHom D (MvPolynomial.aeval (fun i=>(xRep i).1)
               (MvPolynomial.monomial β 1)))=if β = α then 1 else 0:=by
         intro β hβ
         rw[MvPolynomial.aeval_monomial,map_one,one_mul,map_finsuppProd]
         have hco : ∀ (S:Finset (Fin r)) (γ : Fin r →₀ ℕ),
             (γ.sum fun _ e=>e)=∑ i∈S,β i →
             (MvPowerSeries.coeff γ) (∏ i∈S,taylorHom D (xRep i).1 ^ β i) =
               (MvPowerSeries.coeff γ)
                 (∏ i∈S,(MvPowerSeries.X i : MvPowerSeries (Fin r) k) ^ β i):=by
           intro S;induction S using Finset.induction_on with
           | empty=>intro γ _;simp
           | @insert i S hi ihS =>
             intro γ hγ
             rw[Finset.sum_insert hi] at hγ
             rw[Finset.prod_insert hi,Finset.prod_insert hi]
             have hpow_i : ∀ (e:ℕ) (δ : Fin r →₀ ℕ),
                 (δ.sum fun _ c=>c)≤e →
                 (MvPowerSeries.coeff δ) (taylorHom D (xRep i).1 ^ e) =
                   (MvPowerSeries.coeff δ)
                     ((MvPowerSeries.X i : MvPowerSeries (Fin r) k) ^ e):=by
               intro e;induction e with
               | zero=>intro δ _;simp
               | succ e ihe =>
                 intro δ hδ
                 rw[pow_succ,pow_succ,MvPowerSeries.coeff_mul,MvPowerSeries.coeff_mul]
                 refine sum_congr rfl fun p hp => ?_
                 rw[Finset.HasAntidiagonal.mem_antidiagonal] at hp
                 have hsum_p : (p.1.sum fun _ c=>c)+(p.2.sum fun _ c=>c) =
                     (δ.sum fun _ c=>c):=by
                   rw[← hp,Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl)]
                 by_cases h1 : (p.1.sum fun _ c=>c) < e
                 · have h0a : (MvPowerSeries.coeff p.1) (taylorHom D (xRep i).1 ^ e)=0:=by
                     rw[← map_pow]
                     exact htaylor_pow e _ (Ideal.pow_mem_pow (xRep i).2 e) p.1 h1
                   have h0b : (MvPowerSeries.coeff p.1)
                       ((MvPowerSeries.X i : MvPowerSeries (Fin r) k) ^ e)=0:=by
                     rw[MvPowerSeries.X_pow_eq,MvPowerSeries.coeff_monomial]
                     split_ifs with heq
                     · rw[heq,Finsupp.sum_single_index rfl] at h1;omega
                     · rfl
                   rw[h0a,h0b,zero_mul,zero_mul]
                 · by_cases h1le : (p.1.sum fun _ c=>c)≤e
                   · rw[ihe p.1 h1le,htaylor_x i p.2 (by omega)]
                   · have hp2 : p.2=0:=by
                       have h20 : (p.2.sum fun _ c=>c)=0:=by omega
                       ext t;have hs : (∑ s,p.2 s)=0:=by
                         rwa[← sum_fintype _ (fun _ c=>c) (fun _=>rfl)]
                       exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f:= fun s=>p.2 s)
                         (fun _ _=>zero_le _) (mem_univ t)).trans hs.le)
                     rw[hp2,htaylor_x i 0 (by simp),MvPowerSeries.coeff_zero_X,mul_zero,
                       mul_zero]
             rw[MvPowerSeries.coeff_mul,MvPowerSeries.coeff_mul]
             refine sum_congr rfl fun p hp => ?_
             rw[Finset.HasAntidiagonal.mem_antidiagonal] at hp
             have hsp : (p.1.sum fun _ c=>c)+(p.2.sum fun _ c=>c) =
                 (γ.sum fun _ c=>c):=by
               rw[← hp,Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl)]
             by_cases h1 : (p.1.sum fun _ c=>c) < β i
             · have h0a : (MvPowerSeries.coeff p.1) (taylorHom D (xRep i).1 ^ β i)=0:=by
                 rw[← map_pow]
                 exact htaylor_pow (β i) _ (Ideal.pow_mem_pow (xRep i).2 _) p.1 h1
               have h0b : (MvPowerSeries.coeff p.1)
                   ((MvPowerSeries.X i : MvPowerSeries (Fin r) k) ^ β i)=0:=by
                 rw[MvPowerSeries.X_pow_eq,MvPowerSeries.coeff_monomial]
                 split_ifs with heq
                 · rw[heq,Finsupp.sum_single_index rfl] at h1;omega
                 · rfl
               rw[h0a,h0b,zero_mul,zero_mul]
             · by_cases h2 : (p.2.sum fun _ c=>c) < ∑ j∈S,β j
               · have hprodS : ∏ j∈S,(xRep j).1 ^ β j ∈
                     augmentationIdeal k A ^ (∑ j∈S,β j):=by
                   clear * -;induction S using Finset.induction_on with
                   | empty=>simp
                   | @insert j T hj ihT =>
                     rw[Finset.prod_insert hj,Finset.sum_insert hj,pow_add]
                     exact mul_mem_mul (Ideal.pow_mem_pow (xRep j).2 _) ihT
                 have h0a : (MvPowerSeries.coeff p.2)
                     (∏ j∈S,taylorHom D (xRep j).1 ^ β j)=0:=by
                   have hmp : (∏ j∈S,taylorHom D (xRep j).1 ^ β j) =
                       taylorHom D (∏ j∈S,(xRep j).1 ^ β j):=by
                     rw[map_prod];exact Finset.prod_congr rfl fun j _=>(map_pow _ _ _).symm
                   rw[hmp];exact htaylor_pow _ _ hprodS p.2 h2
                 have h0b : (MvPowerSeries.coeff p.2)
                     (∏ j∈S,(MvPowerSeries.X j : MvPowerSeries (Fin r) k) ^ β j)=0:=by
                   have hmonS : (∏ j∈S,(MvPowerSeries.X j : MvPowerSeries (Fin r) k) ^ β j) =
                       MvPowerSeries.monomial (∑ j∈S,Finsupp.single j (β j)) 1:=by
                     clear * -;induction S using Finset.induction_on with
                     | empty=>simp
                     | @insert j T hj ihT =>
                       rw[Finset.prod_insert hj,Finset.sum_insert hj,ihT,
                         MvPowerSeries.X_pow_eq,MvPowerSeries.monomial_mul_monomial,mul_one]
                   rw[hmonS,MvPowerSeries.coeff_monomial]
                   split_ifs with heq
                   · have hps : (p.2.sum fun _ c=>c)=∑ j∈S,β j:=by
                       rw[heq,sum_fintype _ (fun _ c=>c) (fun _=>rfl)]
                       simp_rw[finsetSum_apply,single_apply]
                       rw[sum_comm];simp
                     omega
                   · rfl
                 rw[h0a,h0b,mul_zero,mul_zero]
               · rw[hpow_i (β i) p.1 (by omega),ihS p.2 (by omega)]
         have hsup : (∑ i ∈ β.support,β i)= n:=hβ
         rw[Finsupp.prod]
         simp_rw[map_pow]
         rw[hco β.support α (hdeg.trans hsup.symm)]
         have hmonS : (∏ j ∈ β.support,
             (MvPowerSeries.X j : MvPowerSeries (Fin r) k) ^ β j) =
             MvPowerSeries.monomial β 1:=by
           have hgen : ∀ S : Finset (Fin r),
               (∏ j∈S,(MvPowerSeries.X j : MvPowerSeries (Fin r) k) ^ β j) =
               MvPowerSeries.monomial (∑ j∈S,Finsupp.single j (β j)) 1:=by
             intro S;induction S using Finset.induction_on with
             | empty=>simp
             | @insert j T hj ihT =>
               rw[Finset.prod_insert hj,Finset.sum_insert hj,ihT,MvPowerSeries.X_pow_eq,
                 MvPowerSeries.monomial_mul_monomial,mul_one]
           have hfeq : (∑ j ∈ β.support,Finsupp.single j (β j)) = β := by
             ext j;rw[finsetSum_apply]
             by_cases hj : j ∈ β.support
             · simp[single_apply,hj]
             · have hj0 : β j=0:=Finsupp.notMem_support_iff.mp hj
               simp[single_apply,hj,hj0]
           rw[hgen,hfeq]
         rw[hmonS,MvPowerSeries.coeff_monomial]
         by_cases hβα : β = α
         · subst hβα;simp
         · rw[if_neg hβα,if_neg (Ne.symm hβα)]
       have hPsum : MvPolynomial.aeval (fun i=>(xRep i).1) P =
           ∑ β ∈ P.support,P.coeff β •
             MvPolynomial.aeval (fun i=>(xRep i).1) (MvPolynomial.monomial β 1):=by
         have has:=MvPolynomial.as_sum P
         have h1:=congrArg (MvPolynomial.aeval (fun i=>(xRep i).1)) has
         rw[map_sum] at h1
         refine h1.trans (sum_congr rfl fun β _ => ?_)
         simp[MvPolynomial.aeval_monomial,smul_def]
       rw[hPsum,map_sum,map_sum] at hdiff
       simp only [map_smul,smul_eq_mul] at hdiff
       have hev2 : ∑ β ∈ P.support,P.coeff β * (if β = α then (1:k) else 0)=0:=by
         refine (sum_congr rfl fun β hβ => ?_).symm.trans hdiff
         rw[hmon β (hP1 β hβ)]
       simpa[hα] using hev2
     · exact Finsupp.notMem_support_iff.mp hα
 intro a ha
 obtain ⟨c,hc⟩:=exists_pow_inf_eq_pow_smul (augmentationIdeal k A)
   (Ideal.span ({a} : Set A))
 have h1 : a∈(augmentationIdeal k A ^ (c+1)•(⊤ : Ideal A)) ⊓ Ideal.span ({a} : Set A) :=
   ⟨by simpa using hker_pow (c+1) a ha,Ideal.subset_span rfl⟩
 rw[hc (c+1) (le_succ c),Nat.add_sub_cancel_left,pow_one] at h1
 let J : Submodule A A :=
   { carrier:={z:A | ∃ b∈ augmentationIdeal k A,b* a=z}
     add_mem':= fun ⟨b₁,hb₁,e₁⟩ ⟨b₂,hb₂,e₂⟩ =>
       ⟨b₁+b₂,Ideal.add_mem _ hb₁ hb₂,by rw[add_mul,e₁,e₂]⟩
     zero_mem':=⟨0,zero_mem _,zero_mul a⟩
     smul_mem':= fun r _ ⟨b,hb,e⟩ =>
       ⟨r*b,Ideal.mul_mem_left _ r hb,by rw[smul_eq_mul,mul_assoc,e]⟩ }
 have hle : augmentationIdeal k A •
     ((augmentationIdeal k A ^ c•(⊤ : Ideal A)) ⊓ Ideal.span ({a} : Set A))≤J :=
   Submodule.smul_le.mpr fun r hr x hx=>by
     rcases Ideal.mem_span_singleton.mp hx.2 with ⟨t,rfl⟩
     exact ⟨r*t,Ideal.mul_mem_right t _ hr,by rw[smul_eq_mul,mul_assoc,mul_comm t a]⟩
 rcases hle h1 with ⟨b,hb,hba⟩
 refine ⟨1 - b,fun h => ?_,by rw[sub_mul,one_mul,hba,sub_self]⟩
 have h1mem : counitAlgHom k A 1=0 :=
   show (1:A)∈ augmentationIdeal k A by simpa using Ideal.add_mem _ h hb
 exact one_ne_zero (by rwa[map_one] at h1mem)
private lemma q30 [IsAlgClosed k] {B:Type u} [CommRing B] [Algebra k B]
   [FiniteType k B] (m:Ideal B) [hm:m.IsMaximal] :
   ∃ g : B →ₐ[k] k,RingHom.ker g.toRingHom= m:=by
 obtain ⟨S,hS⟩:=(inferInstance:FiniteType k B).out
 let ψ : MvPolynomial S k →ₐ[k] B:=MvPolynomial.aeval Subtype.val
 have hψ : Surjective ψ := fun b=>by
   have hb : b∈ adjoin k (S:Set B):=hS.symm ▸ Algebra.mem_top
   rw[Algebra.adjoin_eq_range] at hb
   rcases hb with ⟨p,hp⟩
   exact ⟨p,hp⟩
 let J : Ideal (MvPolynomial S k):= m.comap ψ.toRingHom
 have hJmax : J.IsMaximal:=Ideal.comap_isMaximal_of_surjective ψ.toRingHom hψ
 obtain ⟨x,hx⟩:=MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hJmax
 have hker : RingHom.ker ψ ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom:=by
   intro p hp
   have hpJ : p∈J:=by change ψ p∈ m;rw[show ψ p=0 from hp];exact zero_mem m
   rw[hx,MvPolynomial.mem_vanishingIdeal_singleton_iff] at hpJ
   exact hpJ
 let qB : (MvPolynomial S k ⧸ RingHom.ker ψ) ≃ₐ[k] B :=
   Ideal.quotientKerAlgEquivOfSurjective hψ
 let fQ : (MvPolynomial S k ⧸ RingHom.ker ψ) →ₐ[k] k :=
   Ideal.Quotient.liftₐ (RingHom.ker ψ) (MvPolynomial.aeval x) hker
 let g : B →ₐ[k] k:= fQ.comp qB.symm.toAlgHom
 have hgψ : ∀ p,g (ψ p)=MvPolynomial.aeval x p:= fun p=>by
   have hq : qB (Ideal.Quotient.mk (RingHom.ker ψ) p) = ψ p:=rfl
   change fQ (qB.symm (ψ p))=_
   rw[← hq,AlgEquiv.symm_apply_apply];rfl
 refine ⟨g,le_antisymm ?_ ?_⟩
 · intro b hb;obtain ⟨p,rfl⟩:=hψ b
   have hp : MvPolynomial.aeval x p=0:=(hgψ p).symm.trans hb
   have hpJ : p∈J:=by
     rw[hx,MvPolynomial.mem_vanishingIdeal_singleton_iff];exact hp
   exact hpJ
 · intro b hb;obtain ⟨p,rfl⟩:=hψ b
   have hpJ : p∈J:=hb
   rw[hx,MvPolynomial.mem_vanishingIdeal_singleton_iff] at hpJ
   exact (hgψ p).trans hpJ
private lemma q31 [IsAlgClosed k] {B:Type u} [CommRing B] [Algebra k B]
   [FiniteType k B] [IsReduced B] {b:B} (hb:∀ g : B →ₐ[k] k,g b=0) : b=0:=by
 obtain ⟨S,hS⟩:=(inferInstance:FiniteType k B).out
 let ψ : MvPolynomial S k →ₐ[k] B:=MvPolynomial.aeval Subtype.val
 have hψ : Surjective ψ := fun z=>by
   have hz : z∈ adjoin k (S:Set B):=hS.symm ▸ Algebra.mem_top
   rw[Algebra.adjoin_eq_range] at hz;exact hz
 obtain ⟨p,rfl⟩:=hψ b
 have hp : p∈MvPolynomial.vanishingIdeal k
     (MvPolynomial.zeroLocus k (RingHom.ker ψ)):=by
   rw[MvPolynomial.mem_vanishingIdeal_iff]
   intro x hx
   have hker : RingHom.ker ψ ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom :=
     fun q hq=>(MvPolynomial.mem_zeroLocus_iff.mp hx) q hq
   let qB:=Ideal.quotientKerAlgEquivOfSurjective hψ
   let fQ:=Ideal.Quotient.liftₐ (RingHom.ker ψ) (MvPolynomial.aeval x) hker
   let g : B →ₐ[k] k:= fQ.comp qB.symm.toAlgHom
   have hgp : g (ψ p)=MvPolynomial.aeval x p:=by
     have hq : qB (Ideal.Quotient.mk (RingHom.ker ψ) p) = ψ p:=rfl
     change fQ (qB.symm (ψ p))=_;rw[← hq,AlgEquiv.symm_apply_apply];rfl
   exact hgp.symm.trans (hb g)
 rw[MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hp
 rcases hp with ⟨n,hn⟩
 have hbn : (ψ p) ^ n=0:=by rw[← map_pow];exact hn
 exact eq_zero_of_pow_eq_zero hbn
private lemma q32 [CharZero k] [FiniteType k A] :
   ∃ (r:ℕ) (f:A →ₐ[k] MvPowerSeries (Fin r) k),
     ∀ a : A,f a=0→∃ s : A,s ∉ augmentationIdeal k A∧s* a=0:=by
 obtain ⟨r,Ds,h⟩:=q29 (k:=k) (A:=A)
 exact ⟨r,taylorHom (fun i=>invDer (Ds i)),h⟩
private lemma q33 [IsAlgClosed k] [CharZero k] [FiniteType k A] :
   IsReduced A:=by
 obtain ⟨r,f,hf⟩:=q32 (k:=k) (A:=A)
 refine ⟨fun a ⟨n,han⟩ => ?_⟩
 let ann : Ideal A :=
   { carrier:={s:A | s* a=0}
     add_mem':= fun h1 h2=>by change _=0;rw[add_mul,h1,h2,add_zero]
     zero_mem':=zero_mul a
     smul_mem':= fun t _ h=>by change (t*_)* a=0;rw[mul_assoc,h,mul_zero] }
 have htop : ann = ⊤ := by
   by_contra hne
   obtain ⟨m,hm,hle⟩:=Ideal.exists_le_maximal ann hne
   obtain ⟨g,hg⟩:=q30 (k:=k) m
   have hfb : f (rightTrans g a)=0 :=
     eq_zero_of_pow_eq_zero (n:= n) (by rw[← map_pow,← map_pow,han,map_zero,map_zero])
   obtain ⟨s,hs,hsa⟩:=hf _ hfb
   let s' : A:=rightTrans (⟨g⟩ : Pt k A)⁻¹.hom s
   have hs'a : s'∈ ann:=by
     change rightTrans (⟨g⟩ : Pt k A)⁻¹.hom s* a=0
     have h0:=congrArg (rightTrans (⟨g⟩ : Pt k A)⁻¹.hom) hsa
     rw[map_mul,map_zero,← AlgHom.comp_apply,← q16,inv_mul_cancel,
       q17,AlgHom.id_apply] at h0
     exact h0
   have hgs' : g s'=counitAlgHom k A s:=by
     have:=q12 ⟨g⟩ (⟨g⟩ : Pt k A)⁻¹ s
     rw[mul_inv_cancel] at this;exact this
   have hs'm : g s'=0:=show s'∈RingHom.ker g.toRingHom from hg.symm ▸ hle hs'a
   exact hs (show counitAlgHom k A s=0 from hgs'.symm.trans hs'm)
 have h1 : (1:A)∈ ann:=htop ▸ mem_top
 exact (one_mul a).symm.trans h1
private lemma q34 [IsAlgClosed k] [CharZero k] [FiniteType k A]
   {a:A} (ha:∀ g : Pt k A,g.hom a=0) : a=0:=by
 have:=q33 (k:=k) (A:=A)
 exact q31 (k:=k) (fun g=>ha ⟨g⟩)
private lemma q35 [IsAlgClosed k] {C:Type u} [CommRing C] [IsDomain C]
   [Algebra k C] [FiniteType k C] : IsDomain (C ⊗[k] C):=by
 obtain ⟨m,hm⟩:=Ideal.exists_maximal C
 obtain ⟨g0,_⟩:=q30 (k:=k) m
 let ev0 : C ⊗[k] C →ₐ[k] k:=Algebra.TensorProduct.lift g0 g0 (fun _ _=>Commute.all _ _)
 have hnt : Nontrivial (C ⊗[k] C) :=
   ⟨1,0,fun h=>one_ne_zero (α := k) (by simpa using congrArg ev0 h)⟩
 let e:=ofVectorSpace k C
 let coeffC : (Module.Basis.ofVectorSpaceIndex k C)→(C ⊗[k] C →ₗ[k] C) :=
   fun i=>(TensorProduct.rid k C).toLinearMap ∘ₗ (e.coord i).lTensor C
 have hzero_of_coeff : ∀ z : C ⊗[k] C,(∀ i,coeffC i z=0)→ z=0:=by
   classical
   intro z hz
   have hexp : ∀ w : C ⊗[k] C,∃ S : Finset (Module.Basis.ofVectorSpaceIndex k C),
       w=∑ i∈S,coeffC i w ⊗ₜ[k] e i:= fun w=>by
     induction w using TensorProduct.induction_on with
     | zero=>exact ⟨∅,by simp⟩
     | tmul u v =>
       refine ⟨(e.repr v).support,?_⟩
       have hcv : ∀ i,coeffC i (u ⊗ₜ[k] v)=(e.repr v i)•u:= fun i=>by simp[coeffC]
       simp_rw[hcv,smul_tmul,← TensorProduct.tmul_sum]
       congr 1;exact (e.linearCombination_repr v).symm.trans (by
         simp[Finsupp.linearCombination_apply,Finsupp.sum])
     | add x y hx hy =>
       rcases hx with ⟨Sx,hSx⟩;rcases hy with ⟨Sy,hSy⟩
       refine ⟨Sx ∪ Sy,?_⟩
       have hcx : ∀ i ∉ Sx,coeffC i x=0:= fun i hi=>by
         rw[hSx,map_sum];refine sum_eq_zero fun j hj => ?_
         have hne : j≠i:= fun h=>hi (h ▸ hj)
         simp[coeffC,coord_apply,single_eq_of_ne (Ne.symm hne)]
       have hcy : ∀ i ∉ Sy,coeffC i y=0:= fun i hi=>by
         rw[hSy,map_sum];refine sum_eq_zero fun j hj => ?_
         have hne : j≠i:= fun h=>hi (h ▸ hj)
         simp[coeffC,coord_apply,single_eq_of_ne (Ne.symm hne)]
       simp_rw[map_add,add_tmul,sum_add_distrib]
       have hx' : ∑ i∈Sx ∪ Sy,coeffC i x ⊗ₜ[k] e i=x:=by
         rw[← sum_subset Finset.subset_union_left
           (fun i _ hi=>by rw[hcx i hi,zero_tmul]),← hSx]
       have hy' : ∑ i∈Sx ∪ Sy,coeffC i y ⊗ₜ[k] e i=y:=by
         rw[← sum_subset Finset.subset_union_right
           (fun i _ hi=>by rw[hcy i hi,zero_tmul]),← hSy]
       rw[hx',hy']
   rcases hexp z with ⟨S,hS⟩
   rw[hS];simp[hz]
 let evalL : (C →ₐ[k] k)→(C ⊗[k] C →ₐ[k] C):= fun g =>
   Algebra.TensorProduct.lift ((ofId k C).comp g) (AlgHom.id k C)
     (fun _ _=>Commute.all _ _)
 have hcoord_evalL : ∀ (g:C →ₐ[k] k) (z:C ⊗[k] C) (i),
     e.coord i (evalL g z)= g (coeffC i z):= fun g z i=>by
   induction z using TensorProduct.induction_on with
   | zero=>simp
   | tmul u v=>simp[evalL,coeffC,algebraMap_eq_smul_one,mul_comm]
   | add x y hx hy=>rw[map_add,map_add,map_add,map_add,hx,hy]
 have : NoZeroDivisors (C ⊗[k] C):=⟨fun {x y} hxy=>by
   by_cases hx : x=0
   · exact Or.inl hx
   · right;apply hzero_of_coeff;intro j
     have ⟨i₀,hi₀⟩ : ∃ i,coeffC i x≠0:=by
       by_contra h;push Not at h;exact hx (hzero_of_coeff x h)
     have hprod : coeffC i₀ x*coeffC j y=0:=by
       refine q31 (k:=k) fun g => ?_
       rw[map_mul]
       have h0 : evalL g x*evalL g y=0:=by rw[← map_mul,hxy,map_zero]
       rcases mul_eq_zero.mp h0 with hgx | hgy
       · rw[← hcoord_evalL,hgx,map_zero,zero_mul]
       · rw[← hcoord_evalL g y j,hgy,map_zero,mul_zero]
     exact (mul_eq_zero.mp hprod).resolve_left hi₀⟩
 exact NoZeroDivisors.to_isDomain _
def idCompIdeal (k A:Type u) [Field k] [CommRing A] [Bialgebra k A] : Ideal A where
 carrier:={a:A | ∃ s : A,s ∉ augmentationIdeal k A∧s* a=0}
 add_mem':= fun {a b} ⟨s₁,hs₁,e₁⟩ ⟨s₂,hs₂,e₂⟩ =>
   ⟨s₁*s₂,fun h=>by
     have : counitAlgHom k A s₁*counitAlgHom k A s₂=0:=by
       rw[← map_mul];exact h
     exact (mul_eq_zero.mp this).elim hs₁ hs₂,
     by
       have h1 : s₁*s₂* a=0:=by rw[mul_comm s₁ s₂,mul_assoc,e₁,mul_zero]
       have h2 : s₁*s₂*b=0:=by rw[mul_assoc,e₂,mul_zero]
       rw[mul_add,h1,h2,add_zero]⟩
 zero_mem':=⟨1,fun h=>one_ne_zero ((map_one (counitAlgHom k A)).symm.trans h),
   mul_zero 1⟩
 smul_mem':= fun r _ ⟨s,hs,e⟩ =>
   ⟨s,hs,by change s*(r*_)=0;rw[mul_left_comm,e,mul_zero]⟩
private lemma q36 [IsAlgClosed k] [CharZero k] [FiniteType k A] :
   (idCompIdeal k A).IsPrime∧idCompIdeal k A≤ augmentationIdeal k A ∧
   Ideal.IsHopfIdeal k (idCompIdeal k A):=by
 obtain ⟨r,f,hf⟩:=q32 (k:=k) (A:=A)
 have hker : idCompIdeal k A=RingHom.ker f.toRingHom:=by
   ext a;constructor
   · rintro ⟨s,hs,hsa⟩
     have h0 : f s* f a=0:=by rw[← map_mul,hsa,map_zero]
     have hfs : f s≠0:= fun h=>by
       rcases hf s h with ⟨t,ht,hts⟩
       have hε : counitAlgHom k A t*counitAlgHom k A s=0:=by
         rw[← map_mul,hts,map_zero]
       exact (mul_eq_zero.mp hε).elim ht hs
     exact (mul_eq_zero.mp h0).resolve_left hfs
   · intro ha;exact hf a ha
 have hprime : (idCompIdeal k A).IsPrime:=by
   have : IsDomain (MvPowerSeries (Fin r) k):=NoZeroDivisors.to_isDomain _
   rw[hker];exact RingHom.ker_isPrime f.toRingHom
 have hle : idCompIdeal k A≤ augmentationIdeal k A:= fun a ⟨s,hs,hsa⟩=>by
   change counitAlgHom k A a=0
   have hε : counitAlgHom k A s*counitAlgHom k A a=0:=by
     rw[← map_mul,hsa,map_zero]
   exact (mul_eq_zero.mp hε).resolve_left hs
 have hanti : ∀ ⦃a : A⦄,a∈idCompIdeal k A→HopfAlgebra.antipode k a∈idCompIdeal k A:=by
   rintro a ⟨s,hs,hsa⟩
   let S:=HopfAlgebra.antipodeAlgHom k A
   have hεS : counitAlgHom k A (S s)=counitAlgHom k A s:=by
     have h1 : (1:Pt k A)⁻¹ = 1:=inv_one
     exact congrArg (fun g:Pt k A=>g.hom s) h1
   refine ⟨S s,fun h=>hs ((show counitAlgHom k A s=0 from hεS.symm.trans h)),?_⟩
   change S s*S a=0;rw[← map_mul,hsa,map_zero]
 have hhopf : Ideal.IsHopfIdeal k (idCompIdeal k A):=by
   refine { map_mkQ_comul_eq_zero := ?_,
            counit_eq_zero:= fun {_} hx=>hle hx,
            antipode_mem:=hanti }
   let B0:=A ⧸ idCompIdeal k A
   have : (idCompIdeal k A).IsPrime:=hprime
   have : IsDomain B0:=Ideal.Quotient.isDomain (idCompIdeal k A)
   let π : A →ₐ[k] B0:= mkₐ k (idCompIdeal k A)
   have : FiniteType k B0 :=
     FiniteType.of_surjective π Ideal.Quotient.mk_surjective
   have : IsDomain (B0 ⊗[k] B0):=q35 (k:=k)
   let Φ : A →ₐ[k] B0 ⊗[k] B0 :=
     (Algebra.TensorProduct.map π π).comp (Bialgebra.comulAlgHom k A)
   let ε0 : B0 →ₐ[k] k:=Ideal.Quotient.liftₐ (idCompIdeal k A) (counitAlgHom k A) hle
   let ev0 : B0 ⊗[k] B0 →ₐ[k] k:=Algebra.TensorProduct.lift ε0 ε0 (fun _ _=>Commute.all _ _)
   have hevΦ : ∀ x : A,ev0 (Φ x)=counitAlgHom k A x:= fun x=>by
     have:=q07 (k:=k) (A:=A) (ptOne k A)
     have hx:=congrArg (fun g:A →ₐ[k] k=>g x) this
     have hkey : (ev0.comp (Algebra.TensorProduct.map π π)).toLinearMap =
         (Algebra.TensorProduct.lift (ptOne k A) (ptOne k A)
           (fun _ _=>Commute.all _ _)).toLinearMap:=by
       apply TensorProduct.ext';intro u v;rfl
     exact (congrArg (fun F:A ⊗[k] A →ₗ[k] k=>F (Coalgebra.comul x)) hkey).trans hx
   intro a ha
   rcases ha with ⟨s,hs,hsa⟩
   have h0 : Φ s * Φ a=0:=by rw[← map_mul,hsa,map_zero]
   have hΦs : Φ s≠0:= fun h=>hs (show counitAlgHom k A s=0 by
     rw[← hevΦ s,h,map_zero])
   exact (mul_eq_zero.mp h0).resolve_left hΦs
 exact ⟨hprime,hle,hhopf⟩
def idCompSubgroup (k A:Type u) [Field k] [IsAlgClosed k] [CharZero k]
   [CommRing A] [HopfAlgebra k A] [FiniteType k A] : Subgroup (Pt k A) where
 carrier:={g:Pt k A | idCompIdeal k A≤RingHom.ker g.hom.toRingHom}
 one_mem':=(q36 (k:=k) (A:=A)).2.1
 inv_mem':= fun {g} hg a ha =>
   hg ((q36 (k:=k) (A:=A)).2.2.antipode_mem ha)
 mul_mem':= fun {g h} hg hh a ha=>by
   have ⟨_,_,hhopf⟩:=q36 (k:=k) (A:=A)
   let π := mkₐ k (idCompIdeal k A)
   let g0 : (A ⧸ idCompIdeal k A) →ₐ[k] k:=Ideal.Quotient.liftₐ _ g.hom hg
   let h0 : (A ⧸ idCompIdeal k A) →ₐ[k] k:=Ideal.Quotient.liftₐ _ h.hom hh
   have hca : TensorProduct.map π.toLinearMap π.toLinearMap (Coalgebra.comul a)=0 :=
     hhopf.map_mkQ_comul_eq_zero ha
   have hkey : TensorProduct.map g.hom.toLinearMap h.hom.toLinearMap =
       TensorProduct.map g0.toLinearMap h0.toLinearMap ∘ₗ
         TensorProduct.map π.toLinearMap π.toLinearMap:=by
     apply TensorProduct.ext';intro u v;rfl
   change ptMul g.hom h.hom a=0
   rw[q05,hkey,LinearMap.comp_apply,hca,map_zero,map_zero]
private lemma q37 [IsAlgClosed k] [CharZero k]
   [FiniteType k A] : (idCompSubgroup k A).Normal∧∃ reps : Finset (Pt k A),reps.Nonempty ∧
     ∀ g : Pt k A,∃! r,r∈reps∧r⁻¹ * g∈idCompSubgroup k A:=by
 have hnorm : (idCompSubgroup k A).Normal:=⟨fun h hh g a ⟨s,hs,hsa⟩=>by
   change (g*h* g⁻¹).hom a=0
   have hev : h.hom (conjAction g⁻¹.hom a)=(g*h* g⁻¹).hom a:=by
     simpa using q19 h g⁻¹ a
   rw[← hev]
   refine hh ⟨conjAction g⁻¹.hom s,?_,by rw[← map_mul,hsa,map_zero]⟩
   intro hc;apply hs
   change counitAlgHom k A s=0
   rw[← q20 g⁻¹.hom s];exact hc⟩
 refine ⟨hnorm,?_⟩
 have : IsNoetherianRing A:=FiniteType.isNoetherianRing k A
 have hfin : (minimalPrimes A).Finite:= minimalPrimes.finite_of_isNoetherianRing A
 have hsame : ∀ (q:Ideal A),q∈ minimalPrimes A→∀ g₁ g₂ : Pt k A,
     q≤RingHom.ker g₁.hom.toRingHom→ q≤RingHom.ker g₂.hom.toRingHom →
     g₁⁻¹ * g₂∈idCompSubgroup k A:=by
   intro q hq g₁ g₂ hg₁ hg₂
   have hqp : q.IsPrime:=hq.1.1
   let φ : A →+* A:=(leftShift g₁⁻¹.hom).toRingHom
   let q' : Ideal A:=q.comap φ
   have hq'le : q'≤ augmentationIdeal k A:= fun x hx=>by
     have hx' : g₁.hom (leftShift g₁⁻¹.hom x)=0:=hg₁ hx
     rw[q13,inv_mul_cancel] at hx';exact hx'
   have hq'p : q'.IsPrime:=Ideal.IsPrime.comap φ
   have hp0_le : idCompIdeal k A≤q':= fun a ⟨s,hs,hsa⟩=>by
     have h0 : s* a∈q':=hsa.symm ▸ zero_mem q'
     exact (hq'p.mem_or_mem h0).resolve_left (fun hsq=>hs (hq'le hsq))
   intro a ha
   have haq : leftShift g₁⁻¹.hom a∈q:=hp0_le ha
   have h0 : g₂.hom (leftShift g₁⁻¹.hom a)=0:=hg₂ haq
   rwa[q13] at h0
 let mp : Finset (Ideal A):=hfin.toFinset
 have hcov : ∀ g : Pt k A,∃ q∈ mp,q≤RingHom.ker g.hom.toRingHom:= fun g=>by
   have : (RingHom.ker g.hom.toRingHom).IsPrime:=RingHom.ker_isPrime _
   obtain ⟨q,hq,hle⟩:=Ideal.exists_minimalPrimes_le (bot_le:⊥ ≤ RingHom.ker g.hom.toRingHom)
   exact ⟨q,hfin.mem_toFinset.mpr hq,hle⟩
 classical
 let raw : Finset (Pt k A):=insert 1 (mp.biUnion fun q =>
   if h : ∃ g : Pt k A,q≤RingHom.ker g.hom.toRingHom then {Classical.choose h} else ∅)
 have hraw_cov : ∀ g : Pt k A,∃ r∈raw,r⁻¹ * g∈idCompSubgroup k A:= fun g=>by
   obtain ⟨q,hq,hle⟩:=hcov g
   have hex : ∃ g' : Pt k A,q≤RingHom.ker g'.hom.toRingHom:=⟨g,hle⟩
   refine ⟨Classical.choose hex,Finset.mem_insert_of_mem
     (mem_biUnion.mpr ⟨q,hq,by rw[dif_pos hex];exact Finset.mem_singleton_self _⟩),
     hsame q (hfin.mem_toFinset.mp hq) _ g (choose_spec hex) hle⟩
 have hdedup : ∀ S : Finset (Pt k A),∃ T : Finset (Pt k A),T ⊆ S ∧
     (∀ r₁∈T,∀ r₂∈T,r₁⁻¹ * r₂∈idCompSubgroup k A→ r₁=r₂) ∧
     (∀ s∈S,∃ r∈T,r⁻¹ * s∈idCompSubgroup k A):=by
   intro S;induction S using Finset.induction_on with
   | empty=>exact ⟨∅,Finset.Subset.refl _,by simp,by simp⟩
   | @insert a S _ ih =>
     rcases ih with ⟨T,hTS,hdisj,hTcov⟩
     by_cases hex : ∃ r∈T,r⁻¹ * a∈idCompSubgroup k A
     · refine ⟨T,hTS.trans (Finset.subset_insert a S),hdisj,fun s hs => ?_⟩
       rcases Finset.mem_insert.mp hs with rfl | hs
       · exact hex
       · exact hTcov s hs
     · refine ⟨insert a T,Finset.insert_subset_insert a hTS,?_,?_⟩
       · intro r₁ hr₁ r₂ hr₂ h12
         rcases Finset.mem_insert.mp hr₁ with h1 | h1 <;>
           rcases Finset.mem_insert.mp hr₂ with h2 | h2
         · exact h1.trans h2.symm
         · exfalso;subst h1;refine hex ⟨r₂,h2,?_⟩
           simpa using (idCompSubgroup k A).inv_mem h12
         · exfalso;subst h2;exact hex ⟨r₁,h1,h12⟩
         · exact hdisj r₁ h1 r₂ h2 h12
       · intro s hs
         rcases Finset.mem_insert.mp hs with h1 | hs
         · subst h1
           exact ⟨s,Finset.mem_insert_self s T,by
             rw[inv_mul_cancel];exact (idCompSubgroup k A).one_mem⟩
         · rcases hTcov s hs with ⟨r,hr,hrs⟩
           exact ⟨r,Finset.mem_insert_of_mem hr,hrs⟩
 obtain ⟨reps,_,hdisj,hrcov⟩:=hdedup raw
 have hcov' : ∀ g : Pt k A,∃ r∈reps,r⁻¹ * g∈idCompSubgroup k A:= fun g=>by
   obtain ⟨s,hs,hsg⟩:=hraw_cov g
   obtain ⟨r,hr,hrs⟩:=hrcov s hs
   refine ⟨r,hr,?_⟩
   have:=(idCompSubgroup k A).mul_mem hrs hsg
   simpa[mul_assoc] using this
 refine ⟨reps,by obtain ⟨r,hr,_⟩:=hcov' 1;exact ⟨r,hr⟩,fun g => ?_⟩
 obtain ⟨r,hr,hrg⟩:=hcov' g
 refine ⟨r,⟨hr,hrg⟩,fun r' ⟨hr',hr'g⟩ => ?_⟩
 have hdiff : r'⁻¹ * r∈idCompSubgroup k A:=by
   have:=(idCompSubgroup k A).mul_mem hr'g ((idCompSubgroup k A).inv_mem hrg)
   simpa[mul_assoc] using this
 exact hdisj r' hr' r hr hdiff
end SmoothnessAndPoints
def HasGap {d m:ℕ} (blk:Fin d→Fin m) (w:ℕ) {R:Type u} [Zero R]
   (M:Matrix (Fin d) (Fin d) R) : Prop :=
 ∀ i j : Fin d,(blk j:ℕ) < (blk i:ℕ)+w→M i j=0
private lemma q38 {d m:ℕ} (blk:Fin d→Fin m) (w:ℕ) {R:Type u} [Zero R] :
   HasGap blk w (0:Matrix (Fin d) (Fin d) R):= fun _ _ _=>rfl
private lemma q39 {d m:ℕ} (blk:Fin d→Fin m) {R:Type u} [AddZeroClass R] [One R] :
   HasGap blk 0 (1:Matrix (Fin d) (Fin d) R):= fun i j hij =>
 one_apply_ne (fun h=>by subst h;omega)
private lemma q40 {d m:ℕ} (blk:Fin d→Fin m) {w:ℕ} {R:Type u} [AddZeroClass R]
   {M N:Matrix (Fin d) (Fin d) R} (hM:HasGap blk w M) (hN:HasGap blk w N) :
   HasGap blk w (M+N):= fun i j hij=>by
 change M i j+N i j=0;rw[hM i j hij,hN i j hij,add_zero]
private lemma q41 {d m:ℕ} (blk:Fin d→Fin m) {w:ℕ} {R:Type u} [AddGroup R]
   {M N:Matrix (Fin d) (Fin d) R} (hM:HasGap blk w M) (hN:HasGap blk w N) :
   HasGap blk w (M - N):= fun i j hij=>by
 change M i j - N i j=0;rw[hM i j hij,hN i j hij,sub_self]
private lemma q42 {d m:ℕ} (blk:Fin d→Fin m) {w:ℕ} {k R:Type u}
   [Semiring k] [AddCommMonoid R] [Module k R] (c:k)
   {M:Matrix (Fin d) (Fin d) R} (hM:HasGap blk w M) : HasGap blk w (c•M):= fun i j hij=>by
 change c•M i j=0;rw[hM i j hij,smul_zero]
private lemma q43 {d m:ℕ} (blk:Fin d→Fin m) {w₁ w₂:ℕ} (hw:w₁≤w₂)
   {R:Type u} [Zero R] {M:Matrix (Fin d) (Fin d) R} (hM:HasGap blk w₂ M) :
   HasGap blk w₁ M:= fun i j hij=>hM i j (by omega)
private lemma q44 {d m:ℕ} (blk:Fin d→Fin m) {w₁ w₂:ℕ} {R:Type u} [Semiring R]
   {M N:Matrix (Fin d) (Fin d) R} (hM:HasGap blk w₁ M) (hN:HasGap blk w₂ N) :
   HasGap blk (w₁+w₂) (M*N):= fun i j hij=>by
 rw[Matrix.mul_apply]
 refine sum_eq_zero fun l _ => ?_
 by_cases h1 : (blk l:ℕ) < (blk i:ℕ)+w₁
 · rw[hM i l h1,zero_mul]
 · rw[hN l j (by omega),mul_zero]
private lemma q45 {d m:ℕ} (blk:Fin d→Fin m) {w:ℕ} (hw:m≤w)
   {R:Type u} [Zero R] {M:Matrix (Fin d) (Fin d) R} (hM:HasGap blk w M) : M=0:=by
 ext i j;exact hM i j (lt_of_lt_of_le (blk j).2 (by omega))
private lemma q46 {d m:ℕ} (blk:Fin d→Fin m) {w:ℕ} {R:Type u} [Semiring R]
   {M:Matrix (Fin d) (Fin d) R} (hM:HasGap blk w M) (r:ℕ) : HasGap blk (r*w) (M ^ r):=by
 induction r with
 | zero=>simpa using q39 blk
 | succ r ih=>rw[pow_succ,Nat.succ_mul];exact q44 blk ih hM
private lemma q47 {d m:ℕ} (blk:Fin d→Fin m) {R:Type u} [Semiring R]
   {M:Matrix (Fin d) (Fin d) R} (hM:HasGap blk 1 M) : M ^ m=0 :=
 q45 blk (by simp) (q46 blk hM m)
noncomputable def truncExp (k:Type u) [Field k] {E:Type u} [Ring E] [Algebra k E]
   (K:ℕ) (x:E) : E :=
 ∑ r∈Finset.range K,((r.factorial : k)⁻¹)•x ^ r
noncomputable def truncLog (k:Type u) [Field k] {E:Type u} [Ring E] [Algebra k E]
   (K:ℕ) (x:E) : E :=
 ∑ r∈Finset.range (K - 1),((-1 : k) ^ r*((r+1 : ℕ) : k)⁻¹)•x ^ (r+1)
private lemma q48 {E:Type u} [MonoidWithZero E] {x:E} {K:ℕ}
   (hx:x ^ K=0) {n:ℕ} (hn:K≤ n) : x ^ n=0:=by
 rw[← Nat.add_sub_of_le hn,pow_add,hx,zero_mul]
private lemma q49 {k:Type u} [Field k] [CharZero k]
   {E:Type u} [Ring E] [Algebra k E] (K:ℕ) {x y:E}
   (hcomm:Commute x y) (hx:x ^ K=0) (hy:y ^ K=0) (hxy:(x+y) ^ K=0) :
   truncExp k K (x+y)=truncExp k K x*truncExp k K y:=by
 have hterm : ∀ r : ℕ,((r.factorial : k)⁻¹)•(x+y) ^ r =
     ∑ p∈Finset.HasAntidiagonal.antidiagonal r,
       (((p.1.factorial : k)⁻¹)•x ^ p.1)*(((p.2.factorial : k)⁻¹)•y ^ p.2):=by
   intro r
   rw[hcomm.add_pow,smul_sum,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   refine sum_congr rfl fun i hi => ?_
   have hle : i≤r:=Nat.lt_succ_iff.mp (mem_range.mp hi)
   have hch : ((r.factorial : k)⁻¹ * (r.choose i : k)) =
       ((i.factorial : k)⁻¹ * ((r - i).factorial : k)⁻¹):=by
     have hf : (r.factorial : k) =
         (r.choose i : k)*(i.factorial : k)*((r - i).factorial : k):=by
       exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
     have h1 : (i.factorial : k)≠0:=cast_ne_zero.mpr (Nat.factorial_ne_zero _)
     have h2 : ((r - i).factorial : k)≠0:=cast_ne_zero.mpr (Nat.factorial_ne_zero _)
     have h3 : (r.factorial : k)≠0:=cast_ne_zero.mpr (Nat.factorial_ne_zero _)
     field_simp [h1,h2,h3];linear_combination -hf
   have hcast : x ^ i*y ^ (r - i)*(r.choose i : E) =
       (r.choose i : k)•(x ^ i*y ^ (r - i)):=by
     rw[smul_def,map_natCast,(Nat.cast_commute (r.choose i) _).eq]
   rw[hcast,smul_smul,hch,smul_mul_smul_comm]
 have hL : truncExp k K (x+y)=truncExp k (2*K) (x+y):=by
   unfold truncExp
   refine (sum_subset (Finset.range_mono (Nat.le_mul_of_pos_left K two_pos))
     fun r _ hr => ?_)
   rw[q48 hxy (not_lt.mp (fun h=>hr (mem_range.mpr h))),smul_zero]
 rw[hL];unfold truncExp
 simp_rw[hterm]
 rw[sum_mul];simp_rw[mul_sum]
 let F : ℕ × ℕ→E:= fun p =>
   (((p.1.factorial : k)⁻¹)•x ^ p.1)*(((p.2.factorial : k)⁻¹)•y ^ p.2)
 change ∑ r∈Finset.range (2*K),∑ p∈Finset.HasAntidiagonal.antidiagonal r,F p =
   ∑ a∈Finset.range K,∑ b∈Finset.range K,F (a,b)
 rw[← Finset.sum_sigma (Finset.range (2*K)) Finset.HasAntidiagonal.antidiagonal (fun s=>F s.2),
   ← Finset.sum_product']
 let S₁:=((Finset.range (2*K)).sigma Finset.HasAntidiagonal.antidiagonal).filter
   (fun s=>s.2.1 < K∧s.2.2 < K)
 have hsub : ∑ s∈(Finset.range (2*K)).sigma Finset.HasAntidiagonal.antidiagonal,F s.2 =
     ∑ s∈S₁,F s.2:=by
   symm;refine sum_subset (Finset.filter_subset _ _) fun s hs hns => ?_
   have hnot : ¬(s.2.1 < K∧s.2.2 < K):= fun h=>hns (mem_filter.mpr ⟨hs,h⟩)
   by_cases h1 : s.2.1 < K
   · change _*(_•y ^ s.2.2)=0;rw[q48 hy (by omega),smul_zero,mul_zero]
   · change (_•x ^ s.2.1)*_=0;rw[q48 hx (by omega),smul_zero,zero_mul]
 change ∑ s∈(Finset.range (2*K)).sigma Finset.HasAntidiagonal.antidiagonal,F s.2 =
   ∑ p∈Finset.range K ×ˢ Finset.range K,F p
 rw[hsub]
 refine sum_bij (fun s _=>s.2)
   (fun s hs=>by
     have h:=(mem_filter.mp hs).2
     exact Finset.mem_product.mpr ⟨mem_range.mpr h.1,mem_range.mpr h.2⟩)
   (fun s₁ hs₁ s₂ hs₂ h=>by
     have e₁:=Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp (mem_filter.mp hs₁).1).2
     have e₂:=Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp (mem_filter.mp hs₂).1).2
     exact Sigma.ext (by rw[← e₁,← e₂,h]) (heq_of_eq h))
   (fun p hp=>by
     rcases Finset.mem_product.mp hp with ⟨h1,h2⟩
     have l1:= mem_range.mp h1;have l2:= mem_range.mp h2
     exact ⟨⟨p.1+p.2,p⟩,mem_filter.mpr ⟨Finset.mem_sigma.mpr
       ⟨mem_range.mpr (show p.1+p.2 < 2*K by omega),
         Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩,l1,l2⟩,rfl⟩)
   (fun _ _=>rfl)
private lemma q50 {k:Type u} [Field k] [CharZero k]
   {E:Type u} [Ring E] [Algebra k E] {K:ℕ} (hK:0 < K) {x:E} (hx:x ^ K=0) (r:ℕ) :
   truncExp k K ((r:k)•x)=(truncExp k K x) ^ r:=by
 induction r with
 | zero =>
   rcases Nat.exists_eq_succ_of_ne_zero hK.ne' with ⟨K',rfl⟩
   simp only [cast_zero,zero_smul,pow_zero,truncExp,sum_range_succ']
   rw[sum_eq_zero (fun i _=>by simp[pow_succ]),zero_add];simp
 | succ r ih =>
   have hpow : ∀ c : k,(c•x) ^ K=0:= fun c=>by rw[smul_pow,hx,smul_zero]
   rw[cast_succ,add_smul,one_smul,pow_succ,← ih]
   exact q49 (k:=k) K ((Commute.refl x).smul_left (r:k))
     (hpow _) hx (by
       have heq : (r:k)•x+x=((r:k)+1)•x:=by rw[add_smul,one_smul]
       rw[heq];exact hpow _)
private lemma q51 {k:Type u} [Field k]
   {E:Type u} [Ring E] [Algebra k E] (K:ℕ) (x:E) :
   ∃ y : E,truncLog k K x=x*y∧Commute x y:=by
 refine ⟨∑ r∈Finset.range (K - 1),((-1 : k) ^ r*((r+1 : ℕ) : k)⁻¹)•x ^ r,?_,?_⟩
 · unfold truncLog;rw[mul_sum]
   refine sum_congr rfl fun r _ => ?_
   rw[mul_smul_comm,pow_succ']
 · exact Commute.sum_right _ _ _ fun r _=>((Commute.refl x).pow_right r).smul_right _
private lemma q52 {k:Type u} [Field k]
   {E:Type u} [Ring E] [Algebra k E] (K:ℕ) {x:E} (hx:x ^ K=0) : (truncLog k K x) ^ K=0:=by
 obtain ⟨y,hy,hc⟩:=q51 (k:=k) K x
 rw[hy,hc.mul_pow,hx,zero_mul]
private lemma q53 {k:Type u} [Field k] [CharZero k]
   {E:Type u} [Ring E] [Algebra k E] {K:ℕ} (hK:0 < K) {x:E} (hx:x ^ K=0) :
   truncExp k K (truncLog k K x)=1+x:=by
 let d:=derivative (R:=k)
 let q : Polynomial k:=truncLog k K Polynomial.X
 have hd_pow : ∀ (p:Polynomial k) (r:ℕ),
     d (p ^ (r+1))=((r+1 : ℕ) : k)•(p ^ r*d p):= fun p r=>by
   have:=Polynomial.derivative_pow p (r+1)
   simpa[cast_smul_eq_nsmul,smul_def,mul_comm,mul_left_comm,mul_assoc] using this
 have hdq' : (1+Polynomial.X)*d q=1 - (-Polynomial.X) ^ (K - 1):=by
   have hdq0 : d q=∑ r∈Finset.range (K - 1),(-Polynomial.X) ^ r:=by
     unfold q truncLog;rw[map_sum]
     refine sum_congr rfl fun r _ => ?_
     have hr : ((r+1 : ℕ) : k)≠0:=cast_ne_zero.mpr (succ_ne_zero r)
     rw[map_smul,hd_pow,Polynomial.derivative_X,mul_one,smul_smul,mul_assoc,
       inv_mul_cancel₀ hr,mul_one,smul_def,map_pow,map_neg,map_one,← mul_pow,
       neg_one_mul]
   have hgeom : ∀ n : ℕ,(1+Polynomial.X : Polynomial k) *
       ∑ r∈Finset.range n,(-Polynomial.X) ^ r=1 - (-Polynomial.X) ^ n:= fun n=>by
     induction n with
     | zero=>simp
     | succ n ih=>rw[sum_range_succ,mul_add,ih,pow_succ];ring
   rw[hdq0,hgeom]
 have hXdvd_q : Polynomial.X ∣ q:=by
   unfold q truncLog
   exact Finset.dvd_sum fun r _=>by
     rw[smul_def,pow_succ'];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
 have hd_exp : d (truncExp k K q)=truncExp k (K - 1) q*d q:=by
   rcases Nat.exists_eq_succ_of_ne_zero hK.ne' with ⟨K',rfl⟩
   change d (truncExp k (K'+1) q)=truncExp k K' q*d q
   unfold truncExp
   rw[sum_range_succ',pow_zero,Nat.factorial_zero,cast_one,inv_one,one_smul,
     map_add,Polynomial.derivative_one,add_zero,map_sum,sum_mul]
   refine sum_congr rfl fun r _ => ?_
   have hr : ((r+1 : ℕ) : k)≠0:=cast_ne_zero.mpr (succ_ne_zero r)
   rw[map_smul,hd_pow,smul_smul,Nat.factorial_succ,cast_mul,mul_inv,mul_comm
     (((r+1 : ℕ) : k)⁻¹),mul_assoc,inv_mul_cancel₀ hr,mul_one,smul_mul_assoc]
 have hdiff_dvd : Polynomial.X ^ (K - 1) ∣ d (truncExp k K q - (1+Polynomial.X)):=by
   rcases Nat.exists_eq_succ_of_ne_zero hK.ne' with ⟨K',rfl⟩
   change (1+Polynomial.X)*d q=1 - (-Polynomial.X) ^ K' at hdq'
   change d (truncExp k (K'+1) q)=truncExp k K' q*d q at hd_exp
   change Polynomial.X ^ K' ∣ d (truncExp k (K'+1) q - (1+Polynomial.X))
   have h1 : (1+Polynomial.X)*d (truncExp k (K'+1) q - (1+Polynomial.X)) =
       truncExp k (K'+1) q - (1+Polynomial.X) -
         (1+Polynomial.X)*((((K'.factorial : k)⁻¹)•q ^ K')*d q) -
         truncExp k (K'+1) q*(-Polynomial.X) ^ K':=by
     have hexp_split : truncExp k K' q =
         truncExp k (K'+1) q - ((K'.factorial : k)⁻¹)•q ^ K':=by
       unfold truncExp;rw[sum_range_succ,add_sub_cancel_right]
     rw[map_sub,hd_exp,map_add,Polynomial.derivative_one,Polynomial.derivative_X,
       zero_add,hexp_split]
     linear_combination truncExp k (K'+1) q*hdq'
   have hdiv_term : Polynomial.X ^ K' ∣
       (1+Polynomial.X)*((((K'.factorial : k)⁻¹)•q ^ K')*d q) +
         truncExp k (K'+1) q*(-Polynomial.X) ^ K':=by
     refine dvd_add ?_ ?_
     · rw[smul_def]
       exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
         (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXdvd_q K') _) _) _
     · rw[neg_pow (Polynomial.X : Polynomial k),mul_comm ((-1 : Polynomial k) ^ K'),← mul_assoc]
       exact dvd_mul_of_dvd_left (dvd_mul_left (Polynomial.X ^ K' : Polynomial k) _) _
   have hind : ∀ m≤K'+1,Polynomial.X ^ m ∣ truncExp k (K'+1) q - (1+Polynomial.X):=by
     intro m;induction m with
     | zero=>intro _;simp
     | succ m ih =>
       intro hm
       set F:=truncExp k (K'+1) q - (1+Polynomial.X)
       have hFm : Polynomial.X ^ m ∣ F:=ih (by omega)
       have hXm_rhs : Polynomial.X ^ m ∣ (1+Polynomial.X)*d F:=by
         have : (1+Polynomial.X)*d F=F -
             ((1+Polynomial.X)*((((K'.factorial : k)⁻¹)•q ^ K')*d q) +
               truncExp k (K'+1) q*(-Polynomial.X) ^ K'):=by rw[h1];ring
         rw[this]
         exact dvd_sub hFm (dvd_trans (pow_dvd_pow Polynomial.X (by omega)) hdiv_term)
       have hXm_dF : Polynomial.X ^ m ∣ d F:=by
         rw[Polynomial.X_pow_dvd_iff] at hXm_rhs ⊢
         intro j hj;induction j using strong_induction_on with
         | h j ihj =>
           have hc:=hXm_rhs j hj
           cases j with
           | zero=>simpa using hc
           | succ j =>
             have hprev:=ihj j (lt_succ_self j) (by omega)
             rw[add_mul,one_mul,coeff_add,Polynomial.coeff_X_mul,hprev,
               add_zero] at hc
             exact hc
       rw[Polynomial.X_pow_dvd_iff] at hFm hXm_dF ⊢
       intro j hj
       cases j with
       | zero =>
         have hqev : Polynomial.eval 0 q=0:=by
           rw[← Polynomial.coeff_zero_eq_eval_zero];exact Polynomial.X_dvd_iff.mp hXdvd_q
         rw[Polynomial.coeff_zero_eq_eval_zero]
         simp only [F,Polynomial.eval_sub,eval_add,Polynomial.eval_one,
           eval_X,add_zero,truncExp,sum_range_succ',pow_zero,
           Nat.factorial_zero,cast_one,inv_one,one_smul,Polynomial.eval_finsetSum]
         have hz : ∑ r∈Finset.range K',
             Polynomial.eval 0 ((((r+1).factorial : k)⁻¹)•q ^ (r+1))=0 :=
           sum_eq_zero fun r _=>by simp[smul_def,pow_succ,hqev]
         rw[hz,zero_add,sub_self]
       | succ j =>
         have hd0:=hXm_dF j (by omega)
         rw[coeff_derivative] at hd0
         have hj1 : ((j:k)+1)≠0:=by exact_mod_cast succ_ne_zero j
         exact (mul_eq_zero.mp hd0).resolve_right hj1
   have hFK:=hind (K'+1) le_rfl
   rw[Polynomial.X_pow_dvd_iff] at hFK ⊢
   intro j hj
   rw[coeff_derivative,hFK (j+1) (by omega),zero_mul]
 have hXK_dvd : Polynomial.X ^ K ∣ truncExp k K q - (1+Polynomial.X):=by
   rw[Polynomial.X_pow_dvd_iff] at hdiff_dvd ⊢
   intro j hj
   cases j with
   | zero =>
     have hqev : Polynomial.eval 0 q=0:=by
       rw[← Polynomial.coeff_zero_eq_eval_zero];exact Polynomial.X_dvd_iff.mp hXdvd_q
     rw[Polynomial.coeff_zero_eq_eval_zero]
     rcases Nat.exists_eq_succ_of_ne_zero hK.ne' with ⟨K',rfl⟩
     simp only [Polynomial.eval_sub,eval_add,Polynomial.eval_one,
       eval_X,add_zero,truncExp,Polynomial.eval_finsetSum,
       sum_range_succ',pow_zero,Nat.factorial_zero,cast_one,inv_one,one_smul]
     have hz : ∑ r∈Finset.range K',
         Polynomial.eval 0 ((((r+1).factorial : k)⁻¹)•q ^ (r+1))=0 :=
       sum_eq_zero fun r _=>by simp[smul_def,pow_succ,hqev]
     rw[hz,zero_add,sub_self]
   | succ j =>
     have hd0:=hdiff_dvd j (by omega)
     rw[coeff_derivative] at hd0
     have hj1 : ((j:k)+1)≠0:=by exact_mod_cast succ_ne_zero j
     exact (mul_eq_zero.mp hd0).resolve_right hj1
 rcases hXK_dvd with ⟨r,hr⟩
 have hev:=congrArg (Polynomial.aeval x) hr
 simp only [map_sub,map_mul,map_pow,Polynomial.aeval_X,hx,zero_mul,map_add,map_one] at hev
 have hmap : Polynomial.aeval x (truncExp k K q) =
     truncExp k K (truncLog k K x):=by
   simp only [truncExp,q,truncLog,map_sum,map_smul,map_pow,Polynomial.aeval_X]
 rw[hmap] at hev;exact sub_eq_zero.mp hev
private lemma q54 {k R:Type u} [Field k] [CharZero k]
   [CommRing R] [Algebra k R] {p:Polynomial R}
   (hp:∀ r : ℕ,p.eval (algebraMap k R (r:k))=0) : p=0:=by
 classical
 ext n;rw[coeff_zero];by_contra hne
 let b:=ofVectorSpace k R
 obtain ⟨i,hi⟩ : ∃ i,b.coord i (p.coeff n)≠0:=by
   by_contra h;push Not at h;exact hne (b.repr.injective (by rw[map_zero];ext i;exact h i))
 let q : Polynomial k:=∑ m∈Finset.range (p.natDegree+1),
   Polynomial.monomial m (b.coord i (p.coeff m))
 have hqc : ∀ m,q.coeff m=b.coord i (p.coeff m):= fun m=>by
   simp only [q,finsetSum_coeff,coeff_monomial,sum_ite_eq',
     mem_range]
   split_ifs with h
   · rfl
   · rw[coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
 have hle : q.natDegree≤p.natDegree:= natDegree_le_iff_coeff_eq_zero.mpr fun m hm =>
   by rw[hqc,coeff_eq_zero_of_natDegree_lt hm,map_zero]
 have hqe : ∀ r : ℕ,q.eval (r:k)=0:= fun r=>by
   have h0:=congrArg (b.coord i) (hp r)
   rw[map_zero,eval_eq_sum_range,map_sum] at h0
   rw[Polynomial.eval_eq_sum_range' (lt_succ_of_le hle),← h0]
   refine sum_congr rfl fun m _ => ?_
   rw[hqc,← map_pow,← Algebra.commutes,← smul_def,map_smul,smul_eq_mul,mul_comm]
 have hq0:=q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
   ((Finset.range (q.natDegree+1)).image (Nat.cast : ℕ→ k))
   (fun x hx=>by rcases Finset.mem_image.mp hx with ⟨r,_,rfl⟩;exact hqe r)
   (by rw[Finset.card_image_of_injective _ cast_injective,card_range];omega)
 exact hi (by rw[← hqc n,hq0,coeff_zero])
def IsLocNilp {k B:Type u} [CommRing k] [CommRing B] [Algebra k B]
   (δ : Derivation k B B) : Prop :=
 ∀ b : B,∃ N : ℕ,(δ.toLinearMap ^ N) b=0
private lemma q55 {k B:Type u} [CommRing k] [CommRing B] [Algebra k B]
   (δ : Derivation k B B) {b:B} {N M:ℕ} (hN:(δ.toLinearMap ^ N) b=0) (hNM:N≤M) :
   (δ.toLinearMap ^ M) b=0:=by
 rw[← Nat.add_sub_of_le hNM,add_comm,pow_add,mul_apply,hN,map_zero]
private lemma q56 {k B:Type u} [CommRing k] [CommRing B] [Algebra k B]
   (δ : Derivation k B B) {S:Set B} (hS:adjoin k S = ⊤)
   (hnil:∀ s∈S,∃ N : ℕ,(δ.toLinearMap ^ N) s=0) : IsLocNilp δ := by
 let A0 : Subalgebra k B :=
   { carrier:={b:B | ∃ N : ℕ,(δ.toLinearMap ^ N) b=0}
     zero_mem':=⟨0,by simp⟩
     one_mem':=⟨1,by simp⟩
     add_mem':= fun ⟨N₁,h₁⟩ ⟨N₂,h₂⟩=>⟨max N₁ N₂,by
       rw[map_add,q55 δ h₁ (le_max_left _ _),
         q55 δ h₂ (le_max_right _ _),add_zero]⟩
     mul_mem':= fun {a b} ⟨N₁,h₁⟩ ⟨N₂,h₂⟩=>⟨N₁+N₂,by
       rw[q28]
       refine sum_eq_zero fun j _ => ?_
       by_cases hj : N₁≤j
       · rw[q55 δ h₁ hj,zero_mul,smul_zero]
       · rw[q55 δ h₂ (by omega),mul_zero,smul_zero]⟩
     algebraMap_mem':= fun c=>⟨1,by simp⟩ }
 have htop : A0 = ⊤ := top_unique (hS ▸ Algebra.adjoin_le hnil)
 intro b;exact (show b∈A0 from htop.symm ▸ Algebra.mem_top)
private lemma q57 {k B:Type u} [Field k] [CommRing B] [Algebra k B]
   (δ : Derivation k B B) (b:B) {N:ℕ} (hN:(δ.toLinearMap ^ N) b=0) {M:ℕ} (hNM:N≤M) :
   ∑ j∈Finset.range M,((j.factorial : k)⁻¹)•(δ.toLinearMap ^ j) b =
     ∑ j∈Finset.range N,((j.factorial : k)⁻¹)•(δ.toLinearMap ^ j) b:=by
 symm;refine sum_subset (Finset.range_mono hNM) fun j _ hj => ?_
 rw[q55 δ hN (not_lt.mp (mem_range.not.mp hj)),smul_zero]
noncomputable def expDer {k B:Type u} [Field k] [CharZero k] [CommRing B] [Algebra k B]
   (δ : Derivation k B B) (hδ : IsLocNilp δ) : B →ₐ[k] B:=by
 let f : B→B:= fun b =>
   ∑ j∈Finset.range (Classical.choose (hδ b)),((j.factorial : k)⁻¹)•(δ.toLinearMap ^ j) b
 have hf : ∀ (b:B) (M:ℕ),(δ.toLinearMap ^ M) b=0 →
     f b=∑ j∈Finset.range M,((j.factorial : k)⁻¹)•(δ.toLinearMap ^ j) b:=by
   intro b M hM
   let N:=Classical.choose (hδ b)
   have hN : (δ.toLinearMap ^ N) b=0:=choose_spec (hδ b)
   exact (q57 δ b hN (le_max_left N M)).symm.trans
     (q57 δ b hM (le_max_right N M))
 refine
   { toFun:= f
     map_one':=by rw[hf 1 1 (by simp)];simp
     map_zero':=by rw[hf 0 0 (by simp)];simp
     map_add':= fun a b=>by
       rcases hδ a with ⟨Na,hNa⟩;rcases hδ b with ⟨Nb,hNb⟩
       let M:= max Na Nb
       have ha : (δ.toLinearMap ^ M) a=0 :=
         q55 δ hNa (le_max_left Na Nb)
       have hb : (δ.toLinearMap ^ M) b=0 :=
         q55 δ hNb (le_max_right Na Nb)
       rw[hf a M ha,hf b M hb,hf (a+b) M (by rw[map_add,ha,hb,add_zero]),
         ← sum_add_distrib]
       exact sum_congr rfl fun j _=>by rw[map_add,smul_add]
     commutes':= fun c=>by rw[hf _ 1 (by simp)];simp
     map_mul':= fun a b=>by
       rcases hδ a with ⟨Na,hNa⟩;rcases hδ b with ⟨Nb,hNb⟩
       have hab : (δ.toLinearMap ^ (Na+Nb)) (a*b)=0:=by
         rw[q28]
         refine sum_eq_zero fun j _ => ?_
         by_cases hj : Na≤j
         · rw[q55 δ hNa hj,zero_mul,smul_zero]
         · rw[q55 δ hNb (by omega),mul_zero,smul_zero]
       rw[hf a Na hNa,hf b Nb hNb,hf (a*b) (Na+Nb) hab]
       have hch : ∀ (r j:ℕ),j≤r →
           ((r.factorial : k)⁻¹ * (r.choose j : k)) =
           ((j.factorial : k)⁻¹ * ((r - j).factorial : k)⁻¹):= fun r j hle=>by
         have hf' : (r.factorial : k) =
             (r.choose j : k)*(j.factorial : k)*((r - j).factorial : k):=by
           exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
         have h1 : (j.factorial : k)≠0:=cast_ne_zero.mpr (Nat.factorial_ne_zero _)
         have h2 : ((r - j).factorial : k)≠0:=cast_ne_zero.mpr (Nat.factorial_ne_zero _)
         have h3 : (r.factorial : k)≠0:=cast_ne_zero.mpr (Nat.factorial_ne_zero _)
         field_simp [h1,h2,h3];linear_combination -hf'
       have hterm : ∀ r : ℕ,((r.factorial : k)⁻¹)•(δ.toLinearMap ^ r) (a*b) =
           ∑ p∈Finset.HasAntidiagonal.antidiagonal r,
             (((p.1.factorial : k)⁻¹)•(δ.toLinearMap ^ p.1) a) *
             (((p.2.factorial : k)⁻¹)•(δ.toLinearMap ^ p.2) b):= fun r=>by
         rw[q28,smul_sum,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
         refine sum_congr rfl fun j hj => ?_
         rw[smul_smul,hch r j (Nat.lt_succ_iff.mp (mem_range.mp hj)),smul_mul_smul_comm]
       simp_rw[hterm]
       let F : ℕ × ℕ→B:= fun p =>
         (((p.1.factorial : k)⁻¹)•(δ.toLinearMap ^ p.1) a) *
         (((p.2.factorial : k)⁻¹)•(δ.toLinearMap ^ p.2) b)
       rw[sum_mul];simp_rw[mul_sum]
       change ∑ r∈Finset.range (Na+Nb),
           ∑ p∈Finset.HasAntidiagonal.antidiagonal r,F p =
         ∑ i∈Finset.range Na,∑ j∈Finset.range Nb,F (i,j)
       rw[← Finset.sum_sigma (Finset.range (Na+Nb)) Finset.HasAntidiagonal.antidiagonal
         (fun s=>F s.2),← Finset.sum_product']
       let S₁:=((Finset.range (Na+Nb)).sigma Finset.HasAntidiagonal.antidiagonal).filter
         (fun s=>s.2.1 < Na∧s.2.2 < Nb)
       have hsub : ∑ s∈(Finset.range (Na+Nb)).sigma Finset.HasAntidiagonal.antidiagonal,F s.2 =
           ∑ s∈S₁,F s.2:=by
         symm;refine sum_subset (Finset.filter_subset _ _) fun s hs hns => ?_
         have hnot : ¬(s.2.1 < Na∧s.2.2 < Nb):= fun h=>hns (mem_filter.mpr ⟨hs,h⟩)
         by_cases h1 : s.2.1 < Na
         · change _*(_•(δ.toLinearMap ^ s.2.2) b)=0
           rw[q55 δ hNb (by omega),smul_zero,mul_zero]
         · change (_•(δ.toLinearMap ^ s.2.1) a)*_=0
           rw[q55 δ hNa (by omega),smul_zero,zero_mul]
       change ∑ s∈(Finset.range (Na+Nb)).sigma Finset.HasAntidiagonal.antidiagonal,F s.2 =
         ∑ p∈Finset.range Na ×ˢ Finset.range Nb,F p
       rw[hsub]
       exact sum_bij (fun s _=>s.2)
         (fun s hs=>by
           have h:=(mem_filter.mp hs).2
           exact Finset.mem_product.mpr ⟨mem_range.mpr h.1,mem_range.mpr h.2⟩)
         (fun s₁ hs₁ s₂ hs₂ h=>by
           have e₁:=Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp (mem_filter.mp hs₁).1).2
           have e₂:=Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp (mem_filter.mp hs₂).1).2
           exact Sigma.ext (by rw[← e₁,← e₂,h]) (heq_of_eq h))
         (fun p hp=>by
           rcases Finset.mem_product.mp hp with ⟨h1,h2⟩
           have l1:= mem_range.mp h1;have l2:= mem_range.mp h2
           exact ⟨⟨p.1+p.2,p⟩,mem_filter.mpr ⟨Finset.mem_sigma.mpr
             ⟨mem_range.mpr (show p.1+p.2 < Na+Nb by omega),
               Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩,l1,l2⟩,rfl⟩)
         (fun _ _=>rfl) }
private lemma q58 {k B:Type u} [Field k] [CharZero k] [CommRing B] [Algebra k B]
   (δ : Derivation k B B) (hδ : IsLocNilp δ) (b:B) {M:ℕ} (hM:(δ.toLinearMap ^ M) b=0) :
   expDer δ hδ b=∑ j∈Finset.range M,((j.factorial : k)⁻¹)•(δ.toLinearMap ^ j) b:=by
 let N:=Classical.choose (hδ b)
 have hN : (δ.toLinearMap ^ N) b=0:=choose_spec (hδ b)
 exact (q57 δ b hN (le_max_left N M)).symm.trans
   (q57 δ b hM (le_max_right N M))
def kerSubalg {k B:Type u} [CommRing k] [CommRing B] [Algebra k B]
   (δ : Derivation k B B) : Subalgebra k B where
 carrier:={b:B | δ b=0}
 zero_mem':= map_zero δ
 one_mem' := δ.map_one_eq_zero
 add_mem':= fun ha hb=>by change δ (_+_)=0;rw[map_add,ha,hb,add_zero]
 mul_mem':= fun {a b} ha hb=>by
   change δ (a*b)=0;rw[δ.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
 algebraMap_mem' := δ.map_algebraMap
private lemma q59 {k B:Type u} [Field k] [CharZero k] [CommRing B] [Algebra k B]
   (δ : Derivation k B B) (hδ : IsLocNilp δ) {y:B} (hy:δ y=1) :
   Bijective (Polynomial.aeval (R:=kerSubalg δ) y):=by
 have hδ_ypow : ∀ n : ℕ,δ (y ^ (n+1))=((n+1 : ℕ) : k)•y ^ n:= fun n=>by
   induction n with
   | zero=>simp[hy]
   | succ n ih =>
     have hl : δ (y ^ (n+1)*y)=y ^ (n+1) * δ y+y * δ (y ^ (n+1)):=by
       simp[δ.leibniz,smul_eq_mul]
     rw[pow_succ,hl,ih,hy,mul_one,mul_smul_comm,← pow_succ',add_comm,
       cast_succ (n+1),add_smul,one_smul]
 let pderF : ℕ→ kerSubalg δ → Polynomial (kerSubalg δ):= fun n c =>
   if n=0 then 0 else Polynomial.monomial (n - 1) ((n:k)•c)
 let pder : Polynomial (kerSubalg δ)→Polynomial (kerSubalg δ):= fun p=>p.sum pderF
 have hδ_poly : ∀ p : Polynomial (kerSubalg δ),
     δ (Polynomial.aeval y p)=Polynomial.aeval y (pder p):= fun p=>by
   induction p using Polynomial.induction_on' with
   | add p q hp hq =>
     have hpa : pder (p+q)=pder p+pder q :=
       Polynomial.sum_add_index p q pderF
         (fun n=>by dsimp only [pderF];split_ifs <;> simp)
         (fun n a b=>by dsimp only [pderF];split_ifs <;> simp[smul_add])
     rw[map_add,map_add,hp,hq,hpa,map_add]
   | monomial n c =>
     have hpm : pder (Polynomial.monomial n c)=pderF n c :=
       @Polynomial.sum_monomial_index _ _ _ _ n c pderF
         (by dsimp only [pderF];split_ifs <;> simp)
     rw[Polynomial.aeval_monomial,hpm];dsimp only [pderF]
     have hc : δ c.1=0:=c.2
     change δ (c.1*y ^ n)=_
     cases n with
     | zero=>simp[hc]
     | succ n =>
       rw[if_neg (succ_ne_zero n),Nat.add_sub_cancel,Polynomial.aeval_monomial,
         δ.leibniz,hc,smul_zero,add_zero,hδ_ypow,smul_eq_mul,mul_smul_comm]
       change ((n+1 : ℕ) : k)•(c.1*y ^ n)=(((n+1 : ℕ) : k)•c.1)*y ^ n
       rw[smul_mul_assoc]
 constructor
 · intro p₁ p₂ heq
   suffices h0 : ∀ p : Polynomial (kerSubalg δ),Polynomial.aeval y p=0→ p=0 by
     exact sub_eq_zero.mp (h0 (p₁ - p₂) (by rw[map_sub,heq,sub_self]))
   intro p hp
   suffices hind : ∀ (n:ℕ) (q:Polynomial (kerSubalg δ)),q.natDegree < n →
       Polynomial.aeval y q=0→ q=0 from hind (p.natDegree+1) p (lt_succ_self _) hp
   intro n;induction n with
   | zero=>intro _ h;omega
   | succ n ih =>
     intro q hqn hq
     by_cases hn0 : n=0
     · have hqc : q=Polynomial.C (q.coeff 0) :=
         Polynomial.eq_C_of_natDegree_eq_zero (by omega)
       rw[hqc] at hq ⊢
       have hc0 : q.coeff 0=0:=Subtype.ext (by rw[Polynomial.aeval_C] at hq;exact hq)
       simp[hc0]
     let q' : Polynomial (kerSubalg δ):=pder q
     have hq'c : ∀ m : ℕ,q'.coeff m=((m+1 : ℕ) : k)•q.coeff (m+1):= fun m=>by
       simp only [q',pder,pderF,Polynomial.sum_def,finsetSum_coeff]
       rw[sum_eq_single (m+1)]
       · simp
       · intro j _ hj
         split_ifs with hj0
         · simp
         · rw[coeff_monomial,if_neg (by omega)]
       · intro hns;simp[Polynomial.notMem_support_iff.mp hns]
     have hq'_deg : q'.natDegree < n:=by
       by_cases hq'0 : q'=0
       · rw[hq'0,Polynomial.natDegree_zero];exact Nat.pos_of_ne_zero hn0
       · by_contra hge
         have hne:= leadingCoeff_ne_zero.mpr hq'0
         change q'.coeff q'.natDegree≠0 at hne
         have hlt : q.natDegree < q'.natDegree+1 :=
           lt_of_lt_of_le hqn (Nat.succ_le_succ (not_lt.mp hge))
         rw[hq'c,coeff_eq_zero_of_natDegree_lt hlt,smul_zero] at hne
         exact hne rfl
     have hq'_ev : Polynomial.aeval y q'=0:=by rw[← hδ_poly q,hq,map_zero]
     have hq'0 : q'=0:=ih q' hq'_deg hq'_ev
     have hq_const : ∀ m : ℕ,0 < m→ q.coeff m=0:= fun m hm=>by
       rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨m',rfl⟩
       have hc:=congrArg (fun r=>r.coeff m') hq'0
       rw[coeff_zero,hq'c] at hc
       have hm0 : ((m'+1 : ℕ) : k)≠0:=cast_ne_zero.mpr (succ_ne_zero m')
       have hc2:=congrArg (((m'+1 : ℕ) : k)⁻¹ • ·) hc.symm
       rw[inv_smul_smul₀ hm0,smul_zero] at hc2
       exact hc2.symm
     have hqc : q=Polynomial.C (q.coeff 0):=by
       ext m;cases m with
       | zero=>simp
       | succ m=>simp[hq_const (m+1) (Nat.succ_pos m)]
     rw[hqc] at hq ⊢
     have hc0 : q.coeff 0=0:=Subtype.ext (by
       have hq1 : Polynomial.aeval y (Polynomial.C (q.coeff 0))=0:=hq
       rw[Polynomial.aeval_C] at hq1;exact hq1)
     simp[hc0]
 · let pintF : ℕ→ kerSubalg δ → Polynomial (kerSubalg δ):= fun n c =>
     Polynomial.monomial (n+1) ((((n+1 : ℕ) : k)⁻¹)•c)
   let pint : Polynomial (kerSubalg δ)→Polynomial (kerSubalg δ):= fun q=>q.sum pintF
   have hsurj : ∀ (N:ℕ) (b:B),(δ.toLinearMap ^ N) b=0 →
       ∃ p : Polynomial (kerSubalg δ),Polynomial.aeval y p=b:=by
     intro N;induction N with
     | zero=>intro b hb;exact ⟨0,by simpa using hb.symm⟩
     | succ N ih =>
       intro b hb
       have hb' : (δ.toLinearMap ^ N) (δ b)=0:=by
         have : (δ.toLinearMap ^ (N+1)) b=(δ.toLinearMap ^ N) (δ b):=by
           rw[pow_succ,mul_apply];rfl
         exact this.symm.trans hb
       obtain ⟨q,hq⟩:=ih (δ b) hb'
       have hδP : δ (Polynomial.aeval y (pint q)) = δ b:=by
         rw[← hq];clear hq hb' hb
         induction q using Polynomial.induction_on' with
         | add q₁ q₂ h₁ h₂ =>
           have hPadd : pint (q₁+q₂)=pint q₁+pint q₂ :=
             Polynomial.sum_add_index q₁ q₂ pintF (fun _=>by simp[pintF])
               (fun _ _ _=>by simp[pintF,smul_add])
           rw[hPadd,map_add,map_add,h₁,h₂,map_add]
         | monomial n c =>
           have hPm : pint (Polynomial.monomial n c)=pintF n c :=
             @Polynomial.sum_monomial_index _ _ _ _ n c pintF (by simp[pintF])
           rw[hPm];dsimp only [pintF]
           rw[Polynomial.aeval_monomial,Polynomial.aeval_monomial]
           have hn : ((n+1 : ℕ) : k)≠0:=cast_ne_zero.mpr (succ_ne_zero n)
           have hc : δ c.1=0:=c.2
           have hl : δ (c.1*y ^ (n+1))=c.1 * δ (y ^ (n+1))+y ^ (n+1) * δ c.1:=by
             simp[δ.leibniz,smul_eq_mul]
           have hval : (algebraMap (kerSubalg δ) B (((n+1 : ℕ) : k)⁻¹ • c))*y ^ (n+1) =
               ((n+1 : ℕ) : k)⁻¹ • (c.1*y ^ (n+1)):=by
             change (((n+1 : ℕ) : k)⁻¹ • c.1)*y ^ (n+1)=_
             rw[smul_mul_assoc]
           rw[hval,δ.map_smul,hl,hc,mul_zero,add_zero,hδ_ypow,
             mul_smul_comm,smul_smul,inv_mul_cancel₀ hn,one_smul];rfl
       let c0 : kerSubalg δ := ⟨b - Polynomial.aeval y (pint q),by
         change δ (b - _)=0;rw[map_sub,hδP,sub_self]⟩
       refine ⟨pint q+Polynomial.C c0,?_⟩
       rw[map_add,Polynomial.aeval_C];change Polynomial.aeval y (pint q)+(b - _)=b;abel
   intro b;rcases hδ b with ⟨N,hN⟩;exact hsurj N b hN
private lemma q60 {k A:Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
   (I:Ideal A) {B₁ B₀:Subalgebra k A} (hB:B₀≤B₁) {s:ℕ} (y:Fin s→A) (hyI:∀ t,y t∈I)
   (hbij:∀ a : A,∃! p : MvPolynomial (Fin s) B₁,MvPolynomial.eval₂ (algebraMap B₁ A) y p= a)
   (δ : Derivation k B₁ B₁) (hδ : IsLocNilp δ) (hker:∀ b : B₁,δ b=0↔b.1∈B₀)
   (z:B₁) (hzI:z.1∈I) (hzδ : δ z=1) : ∃ y' : Fin (s+1)→A,(∀ t,y' t∈I) ∧
     ∀ a : A,∃! p : MvPolynomial (Fin (s+1)) B₀,MvPolynomial.eval₂ (algebraMap B₀ A) y' p= a:=by
 have hzbij:=q59 δ hδ hzδ
 let y' : Fin (s+1)→A:=Fin.cons z.1 y
 refine ⟨y',fun t=>Fin.cases hzI hyI t,?_⟩
 let iB : B₀ →+* B₁:=(inclusion hB).toRingHom
 let ψz : Polynomial B₀ →+* B₁:=Polynomial.eval₂RingHom iB z
 have hψz : Bijective ψz:=by
   let eqv : B₀ ≃+* kerSubalg δ :=
     { toFun:= fun r=>⟨⟨r.1,hB r.2⟩,(hker ⟨r.1,hB r.2⟩).mpr r.2⟩
       invFun:= fun r=>⟨r.1.1,(hker r.1).mp r.2⟩
       left_inv:= fun _=>rfl,right_inv:= fun _=>rfl
       map_mul':= fun _ _=>rfl,map_add':= fun _ _=>rfl }
   have hcomp : (Polynomial.aeval (R:=kerSubalg δ) z).toRingHom.comp
       (Polynomial.mapRingHom eqv.toRingHom) = ψz:=by
     apply Polynomial.ringHom_ext'
     · ext r;simp[ψz,iB];rfl
     · simp[ψz]
   have hcb : Bijective
       ((Polynomial.aeval (R:=kerSubalg δ) z).toRingHom.comp
         (Polynomial.mapRingHom eqv.toRingHom)) :=
     hzbij.comp (Polynomial.mapEquiv eqv).bijective
   rwa[hcomp] at hcb
 let eZ : Polynomial B₀ ≃+* B₁:=RingEquiv.ofBijective ψz hψz
 let ψy : MvPolynomial (Fin s) B₁ →+* A:=MvPolynomial.eval₂Hom (algebraMap B₁ A) y
 have hψy : Bijective ψy :=
   ⟨fun p₁ p₂ h=>(hbij (ψy p₂)).unique h rfl,fun a=>⟨_,(hbij a).exists.choose_spec⟩⟩
 let ψy' : MvPolynomial (Fin (s+1)) B₀ →+* A:=MvPolynomial.eval₂Hom (algebraMap B₀ A) y'
 let eq1 : MvPolynomial (Fin (s+1)) B₀ ≃+* Polynomial (MvPolynomial (Fin s) B₀) :=
   (MvPolynomial.finSuccEquiv B₀ s).toRingEquiv
 let to2 : Polynomial (MvPolynomial (Fin s) B₀) →+* MvPolynomial (Fin s) (Polynomial B₀) :=
   Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)
 let from2 : MvPolynomial (Fin s) (Polynomial B₀) →+* Polynomial (MvPolynomial (Fin s) B₀) :=
   MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (Polynomial.C.comp MvPolynomial.C) Polynomial.X)
     (fun j=>Polynomial.C (MvPolynomial.X j))
 have h2_lr : from2.comp to2=RingHom.id _:=by
   apply Polynomial.ringHom_ext'
   · apply MvPolynomial.ringHom_ext <;> intro x <;> simp[to2,from2]
   · simp[to2,from2]
 have h2_rl : to2.comp from2=RingHom.id _:=by
   apply MvPolynomial.ringHom_ext
   · intro p
     have hpc : (to2.comp from2).comp MvPolynomial.C=MvPolynomial.C:=by
       apply Polynomial.ringHom_ext'
       · ext r;simp[to2,from2]
       · simp[to2,from2]
     exact congrArg (fun F=>F p) hpc
   · intro j;simp[to2,from2]
 let eq2 : Polynomial (MvPolynomial (Fin s) B₀) ≃+* MvPolynomial (Fin s) (Polynomial B₀) :=
   RingEquiv.ofRingHom to2 from2 h2_rl h2_lr
 let eq3 : MvPolynomial (Fin s) (Polynomial B₀) ≃+* MvPolynomial (Fin s) B₁ :=
   MvPolynomial.mapEquiv (Fin s) eZ
 have heZ : ∀ p,eZ p = ψz p:= fun _=>rfl
 have hfac : ψy.comp (eq3.toRingHom.comp (eq2.toRingHom.comp eq1.toRingHom)) = ψy':=by
   apply MvPolynomial.ringHom_ext
   · intro r
     have h1 : eq1 (MvPolynomial.C r)=Polynomial.C (MvPolynomial.C r):=by
       have h0:=congrFun (congrArg DFunLike.coe
         (MvPolynomial.finSuccEquiv_comp_C_eq_C (R:=B₀) (n:=s))) r
       exact (congrArg (MvPolynomial.finSuccEquiv B₀ s) h0.symm).trans
         ((MvPolynomial.finSuccEquiv B₀ s).apply_symm_apply _)
     have h2 : eq2 (Polynomial.C (MvPolynomial.C r))=MvPolynomial.C (Polynomial.C r):=by
       change to2 (Polynomial.C (MvPolynomial.C r))=_;simp[to2]
     have h3 : eq3 (MvPolynomial.C (Polynomial.C r))=MvPolynomial.C (iB r):=by
       change MvPolynomial.map eZ.toRingHom (MvPolynomial.C (Polynomial.C r))=_
       rw[MvPolynomial.map_C];congr 1;simp[heZ,ψz]
     change ψy (eq3 (eq2 (eq1 (MvPolynomial.C r)))) = ψy' (MvPolynomial.C r)
     rw[h1,h2,h3];simp[ψy,ψy',iB]
   · intro i;cases i using Fin.cases with
     | zero =>
       have h1 : eq1 (MvPolynomial.X 0)=Polynomial.X :=
         MvPolynomial.finSuccEquiv_X_zero (R:=B₀) (n:=s)
       have h2 : eq2 Polynomial.X=MvPolynomial.C Polynomial.X:=by
         change to2 Polynomial.X=_;simp[to2]
       have h3 : eq3 (MvPolynomial.C Polynomial.X)=MvPolynomial.C z:=by
         change MvPolynomial.map eZ.toRingHom (MvPolynomial.C Polynomial.X)=_
         rw[MvPolynomial.map_C];congr 1;simp[heZ,ψz]
       change ψy (eq3 (eq2 (eq1 (MvPolynomial.X 0)))) = ψy' (MvPolynomial.X 0)
       rw[h1,h2,h3];simp[ψy,ψy',y']
     | succ j =>
       have h1 : eq1 (MvPolynomial.X j.succ)=Polynomial.C (MvPolynomial.X j) :=
         MvPolynomial.finSuccEquiv_X_succ (j:=j)
       have h2 : eq2 (Polynomial.C (MvPolynomial.X j))=MvPolynomial.X j:=by
         change to2 (Polynomial.C (MvPolynomial.X j))=_;simp[to2]
       have h3 : eq3 (MvPolynomial.X j)=MvPolynomial.X j:=by
         change MvPolynomial.map eZ.toRingHom (MvPolynomial.X j)=_;simp
       change ψy (eq3 (eq2 (eq1 (MvPolynomial.X j.succ)))) = ψy' (MvPolynomial.X j.succ)
       rw[h1,h2,h3];simp[ψy,ψy',y']
 have hbij' : Bijective ψy':=by
   rw[← hfac]
   exact hψy.comp (eq3.bijective.comp (eq2.bijective.comp eq1.bijective))
 intro a
 obtain ⟨p,hp⟩:=hbij'.2 a
 exact ⟨p,hp,fun q hq=>hbij'.1 (hq.trans hp.symm)⟩
private lemma q61 {k:Type u} [Field k] {X:Type u} {M:ℕ} (φ : Fin M→X→ k) :
   ∃ S : Finset X,∀ x : X,∃ c : S→ k,∀ i : Fin M,φ i x=∑ s : S,c s * φ i s.1:=by
 let ev : X→(Fin M→ k):= fun x i => φ i x
 let W : Submodule k (Fin M→ k):=Submodule.span k (Set.range ev)
 suffices h : ∀ (d:ℕ) (S:Finset X),
     finrank k W - finrank k (Submodule.span k (ev '' (S:Set X)))≤d →
     ∃ T : Finset X,Submodule.span k (ev '' (T:Set X))=W by
   classical
   obtain ⟨T,hT⟩:=h (finrank k W) ∅ (by simp)
   refine ⟨T,fun x => ?_⟩
   have hx : ev x∈Submodule.span k (Set.range fun s : T=>ev s.1):=by
     have hr : Set.range (fun s:T=>ev s.1)=ev '' (T:Set X):=by
       ext v;simp
     rw[hr,hT];exact Submodule.subset_span ⟨x,rfl⟩
   rw[mem_span_range_iff_exists_finsupp] at hx
   rcases hx with ⟨c,hc⟩
   refine ⟨fun s=>c s,fun i => ?_⟩
   have hc' : (∑ s : T,c s•ev s.1)=ev x:=by
     have hf:=sum_fintype c (fun i a=>a•ev i.1) (fun i=>zero_smul k (ev i.1))
     exact hf.symm.trans hc
   simpa using (congrFun hc' i).symm
 classical
 intro d;induction d with
 | zero =>
   intro S h0
   have hle : Submodule.span k (ev '' (S:Set X))≤W :=
     Submodule.span_mono (by rintro _ ⟨x,_,rfl⟩;exact ⟨x,rfl⟩)
   refine ⟨S,Submodule.eq_of_le_of_finrank_eq hle ?_⟩
   have hfm:=Submodule.finrank_mono hle
   omega
 | succ d ih =>
   intro S hd
   let WS:=Submodule.span k (ev '' (S:Set X))
   have hle : WS≤W:=Submodule.span_mono (by rintro _ ⟨x,_,rfl⟩;exact ⟨x,rfl⟩)
   by_cases hsub : ∀ x : X,ev x∈WS
   · exact ⟨S,le_antisymm hle (Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩;exact hsub x))⟩
   · push Not at hsub
     rcases hsub with ⟨x,hx⟩
     let S':=insert x S
     let WS':=Submodule.span k (ev '' (S':Set X))
     have hlt : WS < WS':= lt_of_le_of_ne
       (Submodule.span_mono (Set.image_mono (Finset.subset_insert x S)))
       (fun heq=>hx (heq ▸ Submodule.subset_span ⟨x,Finset.mem_insert_self x S,rfl⟩))
     have hfr : finrank k WS < finrank k WS':=Submodule.finrank_lt_finrank_of_lt hlt
     have hle' : WS'≤W:=Submodule.span_mono (by rintro _ ⟨y,_,rfl⟩;exact ⟨y,rfl⟩)
     have hfm' : finrank k WS'≤ finrank k W:=Submodule.finrank_mono hle'
     change finrank k W - finrank k WS≤d+1 at hd
     exact ih S' (show finrank k W - finrank k WS'≤d by omega)
private lemma q62 {k V:Type u} [Field k] [AddCommGroup V] [Module k V]
   [Module.Finite k V] {ι : Type u} (Λ : ι → Module.Dual k V) (ξ : Module.Dual k V)
   (hξ : ∀ v : V,(∀ i : ι,Λ i v=0) → ξ v=0) : ξ ∈ Submodule.span k (Set.range Λ):=by
 by_contra hnot
 let U : Submodule k (Module.Dual k V):=Submodule.span k (Set.range Λ)
 let U' : Submodule k (Module.Dual k V):=Submodule.span k {ξ}
 have hdisj : Disjoint U U':=by
   rw[Submodule.disjoint_def];intro f hfU hfU'
   rw[Submodule.mem_span_singleton] at hfU'
   rcases hfU' with ⟨c,rfl⟩
   by_cases hc : c=0
   · simp[hc]
   · exfalso;exact hnot (by simpa[inv_smul_smul₀ hc] using U.smul_mem c⁻¹ hfU)
 obtain ⟨C,hC⟩:=U.exists_isCompl
 let qξ : Module.Dual k V ⧸ U:=Submodule.Quotient.mk ξ
 have hq0 : qξ ≠ 0:= fun h=>hnot ((Submodule.Quotient.mk_eq_zero U).mp h)
 let Lq:=Submodule.span k ({qξ} : Set (Module.Dual k V ⧸ U))
 obtain ⟨Cq,hCq⟩:=Lq.exists_isCompl
 let prq:=Submodule.projectionOnto Lq Cq hCq
 have hcoord : ∀ z : Lq,∃ c : k,c•qξ = z.1 :=
   fun z=>Submodule.mem_span_singleton.mp z.2
 let g : (Module.Dual k V ⧸ U) →ₗ[k] k :=
   { toFun:= fun q=>Classical.choose (hcoord (prq q))
     map_add':= fun a b=>by
       have ha:=choose_spec (hcoord (prq a))
       have hb:=choose_spec (hcoord (prq b))
       have hab:=choose_spec (hcoord (prq (a+b)))
       have heq : (Classical.choose (hcoord (prq (a+b))))•qξ =
           (Classical.choose (hcoord (prq a))+Classical.choose (hcoord (prq b)))•qξ := by
         rw[add_smul,ha,hb,hab,map_add];rfl
       exact sub_eq_zero.mp
         ((smul_eq_zero.mp (by rw[sub_smul];exact sub_eq_zero.mpr heq)).resolve_right hq0)
     map_smul':= fun c a=>by
       have ha:=choose_spec (hcoord (prq a))
       have hca:=choose_spec (hcoord (prq (c• a)))
       have heq : (Classical.choose (hcoord (prq (c• a))))•qξ =
           (c*Classical.choose (hcoord (prq a)))•qξ := by
         rw[mul_smul,ha,hca,map_smul];rfl
       exact sub_eq_zero.mp
         ((smul_eq_zero.mp (by rw[sub_smul];exact sub_eq_zero.mpr heq)).resolve_right hq0) }
 let Φ : Module.Dual k (Module.Dual k V):= g.comp (Submodule.mkQ U)
 obtain ⟨v,hv⟩:=(Module.evalEquiv k V).surjective Φ
 have hv0 : ∀ i : ι,Λ i v=0:= fun i=>by
   change Module.evalEquiv k V v (Λ i)=0
   rw[hv];change g (Submodule.Quotient.mk (Λ i))=0
   rw[(Submodule.Quotient.mk_eq_zero U).mpr (Submodule.subset_span ⟨i,rfl⟩),map_zero]
 have hξv : Φ ξ ≠ 0:= fun h0=>by
   have h1:=choose_spec (hcoord (prq qξ))
   have h2 : (prq qξ).1=qξ := congrArg Subtype.val
     (Submodule.projectionOnto_apply_left hCq ⟨qξ,Submodule.mem_span_singleton_self qξ⟩)
   have hspec : (Φ ξ)•qξ = qξ := h1.trans h2
   rw[h0,zero_smul] at hspec;exact hq0 hspec.symm
 apply hξv
 have : Φ ξ = ξ v:=by rw[← hv];rfl
 rw[this,hξ v hv0]
private lemma q63 {k A:Type u} [Field k] [CommRing A] [Algebra k A]
   (I:Ideal A) (R₀:Subalgebra k A) [hnoeth:IsNoetherianRing R₀]
   {s:ℕ} (y:Fin s→A) (hyI:∀ t,y t∈I) (hbij:∀ a : A,∃! p : MvPolynomial (Fin s) R₀,
     MvPolynomial.eval₂ (algebraMap R₀ A) y p= a) (F₀:Submodule R₀ A) (hF₀:F₀.FG) (N:ℕ) :
   ∃ K : ℕ,2≤K∧∀ x : F₀,x.1∈I ^ K →
     x∈(I.comap (algebraMap R₀ A) ^ N)•(⊤ : Submodule R₀ F₀):=by
 let m₀ : Ideal R₀:=I.comap (algebraMap R₀ A)
 let ψ : MvPolynomial (Fin s) R₀ →ₐ[R₀] A:=MvPolynomial.aeval y
 have hψ_bij : Bijective ψ :=
   ⟨fun p₁ p₂ h=>(hbij (ψ p₂)).unique h rfl,fun a=>⟨_,(hbij a).exists.choose_spec⟩⟩
 let eqv : MvPolynomial (Fin s) R₀ ≃ₐ[R₀] A:=AlgEquiv.ofBijective ψ hψ_bij
 let J : Ideal (MvPolynomial (Fin s) R₀):=I.comap eqv.toRingHom
 have hJ_coeff : ∀ p : MvPolynomial (Fin s) R₀,p∈J→MvPolynomial.coeff 0 p∈ m₀:=by
   intro p hp
   change algebraMap R₀ A (MvPolynomial.coeff 0 p)∈I
   have hdiff : eqv p - algebraMap R₀ A (MvPolynomial.coeff 0 p)∈I:=by
     have hsum : eqv p=∑ α ∈ p.support,
         algebraMap R₀ A (MvPolynomial.coeff α p)*(α.prod fun t e=>y t ^ e):=by
       change MvPolynomial.aeval y p=_
       conv_lhs=>rw[MvPolynomial.as_sum p]
       rw[map_sum];exact sum_congr rfl fun α _=>MvPolynomial.aeval_monomial _ _ _
     by_cases h0 : (0:Fin s →₀ ℕ)∈p.support
     · rw[hsum,← Finset.add_sum_erase _ _ h0,Finsupp.prod_zero_index,mul_one,
         add_sub_cancel_left]
       refine Ideal.sum_mem I fun α hα => ?_
       have hne : α ≠ 0:=Finset.ne_of_mem_erase hα
       obtain ⟨t,ht⟩ : ∃ t,α t≠0:=by
         by_contra h;push Not at h;exact hne (Finsupp.ext h)
       have hmem : t ∈ α.support:=Finsupp.mem_support_iff.mpr ht
       rw[Finsupp.prod,← mul_prod_erase _ _ hmem]
       rcases Nat.exists_eq_succ_of_ne_zero ht with ⟨e',he'⟩
       rw[he',pow_succ]
       have : y t∈I:=hyI t
       refine Ideal.mul_mem_left I _ (Ideal.mul_mem_right _ I (Ideal.mul_mem_left I _ this))
     · rw[MvPolynomial.notMem_support_iff.mp h0,map_zero,sub_zero,hsum]
       refine Ideal.sum_mem I fun α hα => ?_
       have hne : α ≠ 0:= fun h=>h0 (h ▸ hα)
       obtain ⟨t,ht⟩ : ∃ t,α t≠0:=by
         by_contra h;push Not at h;exact hne (Finsupp.ext h)
       have hmem : t ∈ α.support:=Finsupp.mem_support_iff.mpr ht
       rw[Finsupp.prod,← mul_prod_erase _ _ hmem]
       rcases Nat.exists_eq_succ_of_ne_zero ht with ⟨e',he'⟩
       rw[he',pow_succ]
       exact Ideal.mul_mem_left I _ (Ideal.mul_mem_right _ I (Ideal.mul_mem_left I _ (hyI t)))
   have:=I.sub_mem hp hdiff
   simpa using this
 have hJ_pow : ∀ (q:ℕ) (p:MvPolynomial (Fin s) R₀),p∈J ^ q →
     ∀ α : Fin s →₀ ℕ,MvPolynomial.coeff α p∈ m₀ ^ (q - (α.sum fun _ e=>e)):=by
   intro q;induction q with
   | zero=>intro _ _ _;simp
   | succ q ih =>
     intro p hp
     rw[pow_succ] at hp
     refine Submodule.mul_induction_on hp (fun u hu v hv α => ?_)
       (fun u v hu hv α => by rw[MvPolynomial.coeff_add];exact Ideal.add_mem _ (hu α) (hv α))
     rw[MvPolynomial.coeff_mul]
     refine Ideal.sum_mem _ fun ab hab => ?_
     have heq : ab.1+ ab.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
     have hdeg : (ab.1.sum fun _ e=>e)+(ab.2.sum fun _ e=>e) =
         (α.sum fun _ e=>e):=by
       rw[← heq,Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl)]
     by_cases hb0 : ab.2=0
     · have ha : ab.1 = α := by rw[← heq,hb0,add_zero]
       rw[ha,hb0]
       by_cases hle : (α.sum fun _ e=>e)≤q
       · rw[show q+1 - (α.sum fun _ e=>e)=(q - (α.sum fun _ e=>e))+1 by omega,
           pow_succ]
         exact mul_mem_mul (ih u hu α) (hJ_coeff v hv)
       · rw[show q+1 - (α.sum fun _ e=>e)=0 by omega,pow_zero,Ideal.one_eq_top]
         exact mem_top
     · have hbpos : 0 < (ab.2.sum fun _ e=>e):=by
         obtain ⟨t,ht⟩ : ∃ t,ab.2 t≠0:=by
           by_contra h;push Not at h;exact hb0 (Finsupp.ext h)
         rw[sum_fintype _ _ (fun _=>rfl)]
         exact lt_of_lt_of_le (Nat.pos_of_ne_zero ht)
           (Finset.single_le_sum (f:= fun i=>ab.2 i) (fun _ _=>zero_le _)
             (mem_univ t))
       exact Ideal.mul_mem_right _ _
         (pow_le_pow_right (by omega) (ih u hu ab.1))
 obtain ⟨G,hG⟩:=hF₀
 let M₀ : ℕ:=G.sup fun g=>(eqv.symm g).totalDegree
 let PM : Submodule R₀ A :=
   { carrier:={a:A | ∀ α ∈ (eqv.symm a).support,(α.sum fun _ e=>e)≤M₀}
     zero_mem':=by simp
     add_mem':= fun {a b} ha hb α hα => by
       rw[map_add] at hα
       exact (Finset.mem_union.mp (MvPolynomial.support_add hα)).elim (ha α) (hb α)
     smul_mem':= fun r a ha α hα => by
       rw[map_smul] at hα
       exact ha α (MvPolynomial.support_smul hα) }
 have hF_le_PM : F₀≤PM:=by
   rw[← hG,Submodule.span_le]
   intro g hg α hα
   exact (MvPolynomial.le_totalDegree hα).trans
     (Finset.le_sup (f:= fun g=>(eqv.symm g).totalDegree) hg)
 let monSet : Finset (Fin s →₀ ℕ) :=
   ((Fintype.piFinset fun _ : Fin s=>Finset.range (M₀+1)).image
     Finsupp.equivFunOnFinite.symm).filter (fun α => (α.sum fun _ e=>e)≤M₀)
 have hmem_monSet : ∀ α : Fin s →₀ ℕ,(α.sum fun _ e=>e)≤M₀ → α ∈ monSet:= fun α hα => by
   refine mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun t => α t,?_,by ext t;rfl⟩,hα⟩
   simp only [Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]
   intro t
   have hs : (α.sum fun _ e=>e)=∑ i,α i:=sum_fintype _ _ (fun _=>rfl)
   exact (Finset.single_le_sum (f:= fun i => α i) (fun _ _=>zero_le _)
     (mem_univ t)).trans (hs ▸ hα)
 have hPM_fg : PM.FG:=by
   classical
   refine ⟨monSet.image (fun α => eqv (MvPolynomial.monomial α 1)),le_antisymm ?_ ?_⟩
   · rw[Submodule.span_le]
     intro a ha β hβ
     rcases Finset.mem_image.mp ha with ⟨α,hαm,rfl⟩
     rw[AlgEquiv.symm_apply_apply] at hβ
     rw[Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβ)]
     exact (mem_filter.mp hαm).2
   · intro a ha
     have hpa : a=∑ α ∈ (eqv.symm a).support,
         (MvPolynomial.coeff α (eqv.symm a))•eqv (MvPolynomial.monomial α 1):=by
       conv_lhs=>rw[← eqv.apply_symm_apply a,MvPolynomial.as_sum (eqv.symm a)]
       rw[map_sum];refine sum_congr rfl fun α _ => ?_
       have hm : MvPolynomial.monomial α (MvPolynomial.coeff α (eqv.symm a)) =
           (MvPolynomial.coeff α (eqv.symm a))•MvPolynomial.monomial α 1:=by
         ext β;simp[MvPolynomial.coeff_monomial]
       rw[hm,map_smul]
     rw[hpa]
     exact Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _
       (Submodule.subset_span (Finset.mem_image.mpr ⟨α,hmem_monSet α (ha α hα),rfl⟩))
 have : Module.Finite R₀ PM:=Module.Finite.iff_fg.mpr hPM_fg
 have : IsNoetherian R₀ PM:=inferInstance
 let F' : Submodule R₀ PM:=F₀.comap PM.subtype
 obtain ⟨c₁,hc₁⟩:=exists_pow_inf_eq_pow_smul m₀ F'
 let K : ℕ:= max 2 (N+c₁+M₀)
 refine ⟨K,le_max_left _ _,fun x hxK => ?_⟩
 have hxI : x.1∈I ^ (N+c₁+M₀):=pow_le_pow_right (le_max_right _ _) hxK
 have hpJ : eqv.symm x.1∈J ^ (N+c₁+M₀):=by
   have hle : (I.map eqv.symm.toRingHom)≤J:=by
     rw[Ideal.map_le_iff_le_comap];intro a ha
     change eqv (eqv.symm a)∈I;rwa[AlgEquiv.apply_symm_apply]
   exact Ideal.pow_right_mono hle _ (by rw[← Ideal.map_pow];exact Ideal.mem_map_of_mem _ hxI)
 let xP : PM:=⟨x.1,hF_le_PM x.2⟩
 have hxP_pow : xP∈(m₀ ^ (N+c₁))•(⊤ : Submodule R₀ PM):=by
   have hpx' : xP=∑ α ∈ (eqv.symm x.1).support.attach,
       (MvPolynomial.coeff α.1 (eqv.symm x.1)) •
         (⟨eqv (MvPolynomial.monomial α.1 1),fun β hβ => by
           rw[AlgEquiv.symm_apply_apply] at hβ
           rw[Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβ)]
           exact hF_le_PM x.2 α.1 α.2⟩ : PM):=by
     ext;simp only [coe_finsetSum,val_smul]
     rw[Finset.sum_attach (s:=(eqv.symm x.1).support)
       (f:= fun α => (MvPolynomial.coeff α (eqv.symm x.1))•eqv (MvPolynomial.monomial α 1))]
     conv_lhs=>rw[← eqv.apply_symm_apply x.1,MvPolynomial.as_sum (eqv.symm x.1)]
     rw[map_sum];refine sum_congr rfl fun α _ => ?_
     have hm : MvPolynomial.monomial α (MvPolynomial.coeff α (eqv.symm x.1)) =
         (MvPolynomial.coeff α (eqv.symm x.1))•MvPolynomial.monomial α 1:=by
       ext β;simp[MvPolynomial.coeff_monomial]
     rw[hm,map_smul]
   rw[hpx']
   refine Submodule.sum_mem _ fun α _ => ?_
   have hdeg : (α.1.sum fun _ e=>e)≤M₀:=hF_le_PM x.2 α.1 α.2
   have hcm : MvPolynomial.coeff α.1 (eqv.symm x.1)∈ m₀ ^ (N+c₁) :=
     pow_le_pow_right (by omega) (hJ_pow _ _ hpJ α.1)
   exact smul_mem_smul hcm mem_top
 have hmem : xP∈(m₀ ^ (N+c₁)•(⊤ : Submodule R₀ PM)) ⊓ F':=⟨hxP_pow,x.2⟩
 rw[hc₁ (N+c₁) (Nat.le_add_left c₁ N),Nat.add_sub_cancel_right] at hmem
 have hmem' : xP∈(m₀ ^ N)•F' :=
   smul_mono le_rfl inf_le_right hmem
 have hsub : ∀ z : PM,z∈(m₀ ^ N)•F' →
     ∃ y : F₀,y∈(m₀ ^ N)•(⊤ : Submodule R₀ F₀)∧y.1=z.1:= fun z hz =>
   smul_induction_on hz
     (fun r hr w hw=>⟨r•⟨w.1,hw⟩,smul_mem_smul hr mem_top,rfl⟩)
     (fun _ _ ⟨y₁,h₁,e₁⟩ ⟨y₂,h₂,e₂⟩ =>
       ⟨y₁+y₂,add_mem h₁ h₂,by change y₁.1+y₂.1=_;rw[e₁,e₂];rfl⟩)
 rcases hsub xP hmem' with ⟨y₀,hy₀,heq⟩
 rwa[show x=y₀ from Subtype.ext heq.symm]
private lemma q64 {k:Type u} [Field k] [IsAlgClosed k] [CharZero k]
   {L:Type u} [LieRing L] [LieAlgebra k L] [Module.Finite k L]
   (hder_of_ss:∀ (Q:Type u) [LieRing Q] [LieAlgebra k Q] [Module.Finite k Q]
     [HasTrivialRadical k Q],(⊤ : LieIdeal k Q) = ⁅(⊤ : LieIdeal k Q),(⊤ : LieIdeal k Q)⁆)
   {ι : Type u} (V:ι → Type u) [∀ i,AddCommGroup (V i)] [∀ i,Module k (V i)]
   [∀ i,Module.Finite k (V i)] [∀ i,LieRingModule L (V i)] [∀ i,LieModule k L (V i)]
   (T:∀ i,Set (LieSubmodule k L (V i)))
   (hirr:∀ i,∀ W∈T i,(W ≠ ⊥)∧∀ N : LieSubmodule k L W,N = ⊥ ∨ N = ⊤)
   (hspan:∀ i,sSup {U:Submodule k (V i) | ∃ W∈T i,(W:Submodule k (V i))=U} = ⊤)
   (hfaith:∀ x : L,(∀ i,∀ v : V i,⁅x,v⁆ = 0)→ x=0) :
   let Z : LieIdeal k L:=radical k L
   let S : LieIdeal k L := ⁅(⊤ : LieIdeal k L),(⊤ : LieIdeal k L)⁆
   (∀ z∈Z,∀ x : L,⁅z,x⁆ = 0) ∧
   (∀ i,∀ W∈T i,∀ z∈Z,∃ c : k,∀ w∈W,⁅z,w⁆ = c•w)∧HasTrivialRadical k S ∧
   (S:Submodule k L) ⊔ (Z:Submodule k L) = ⊤ := by
 intro Z S
 have hZ_solv : LieAlgebra.IsSolvable Z:=inferInstance
 have hscalar : ∀ i,∀ W∈T i,∃ χ : Z→ k,∀ (z:Z),∀ w∈W,⁅z.1,w⁆ = χ z•w:=by
   intro i W hW
   rcases hirr i W hW with ⟨hWne,hWirr⟩
   have hWnt : Nontrivial W:=by
     obtain ⟨w,hwW,hw0⟩ : ∃ w∈W,w≠0:=by
       by_contra h;push Not at h;apply hWne
       rw[eq_bot_iff];intro w hw;exact h w hw
     exact ⟨⟨w,hwW⟩,0,fun h=>hw0 (congrArg Subtype.val h)⟩
   obtain ⟨χ,hχ_nt⟩ :=
     LieModule.exists_nontrivial_weightSpace_of_isSolvable k Z W
   have ⟨w₀,hw₀_mem,hw₀_ne⟩ : ∃ w : W,(∀ z : Z,⁅z,w⁆ = χ z•w)∧w≠0:=by
     rcases exists_ne (0:LieModule.weightSpace W χ) with ⟨⟨w,hw⟩,hne⟩
     exact ⟨w,fun z=>(LieModule.mem_weightSpace (M:=W) χ w).mp hw z,
       fun h=>hne (Subtype.ext h)⟩
   have hχ_lie : ∀ (x:L) (z:Z),χ ⟨⁅x,z.1⁆,Z.lie_mem z.2⟩=0:=by
     intro x z
     let ρ : L→Module.End k W:=toEnd k L W
     let U : ℕ→Submodule k W:= fun n =>
       Submodule.span k ((fun r:ℕ=>(ρ x ^ r) w₀) '' (Finset.range n : Set ℕ))
     have htri : ∀ (r:ℕ) (y:Z),
         ρ y.1 ((ρ x ^ r) w₀) - χ y•(ρ x ^ r) w₀∈U r:=by
       intro r;induction r with
       | zero =>
         intro y;simp only [pow_zero,Module.End.one_apply]
         have : ρ y.1 w₀ = χ y•w₀:=hw₀_mem y
         rw[this,sub_self];exact zero_mem _
       | succ r ih =>
         intro y
         have hmono : U r≤U (r+1) :=
           Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr
             (Finset.range_mono (le_succ r))))
         have hxr_mem : (ρ x ^ r) w₀∈U (r+1) :=
           Submodule.subset_span ⟨r,mem_range.mpr (lt_succ_self r),rfl⟩
         have hx_map : ∀ u∈U r,ρ x u∈U (r+1):= fun u hu =>
           span_induction
             (by rintro _ ⟨s,hs,rfl⟩
                 have hlt : s < r:= mem_range.mp hs
                 refine Submodule.subset_span ⟨s+1,mem_range.mpr (by omega),?_⟩
                 change (ρ x ^ (s+1)) w₀ = ρ x ((ρ x ^ s) w₀)
                 rw[pow_succ',mul_apply])
             (by simp) (fun _ _ _ _ ha hb=>by rw[map_add];exact add_mem ha hb)
             (fun c _ _ ha=>by rw[map_smul];exact Submodule.smul_mem _ c ha) hu
         let y' : Z:=⟨⁅x,y.1⁆,Z.lie_mem y.2⟩
         have hid : ρ y.1 ((ρ x ^ (r+1)) w₀) - χ y•(ρ x ^ (r+1)) w₀ =
             ρ x (ρ y.1 ((ρ x ^ r) w₀) - χ y•(ρ x ^ r) w₀) -
             (ρ y'.1 ((ρ x ^ r) w₀) - χ y'•(ρ x ^ r) w₀) -
             χ y'•(ρ x ^ r) w₀:=by
           rw[pow_succ',mul_apply,map_sub,map_smul]
           have hbr : ρ y.1 (ρ x ((ρ x ^ r) w₀)) =
               ρ x (ρ y.1 ((ρ x ^ r) w₀)) - ρ y'.1 ((ρ x ^ r) w₀):=by
             change ⁅y.1,⁅x,_⁆⁆ = ⁅x,⁅y.1,_⁆⁆ - ⁅⁅x,y.1⁆,_⁆
             rw[lie_lie];abel
           rw[hbr];abel
         rw[hid]
         exact sub_mem (sub_mem (hx_map _ (ih y)) (hmono (ih y')))
           (Submodule.smul_mem _ _ hxr_mem)
     have hex_dep : ∃ m : ℕ,(ρ x ^ m) w₀∈U m:=by
       by_contra hall;push Not at hall
       let d:= finrank k W
       have hli_d : LinearIndependent k (fun i:Fin (d+1)=>(ρ x ^ (i:ℕ)) w₀):=by
         classical
         rw[linearIndependent_iff']
         intro s g hsum i hi;by_contra hgi
         let sne:=s.filter (fun j=>g j≠0)
         have hsne : sne.Nonempty:=⟨i,mem_filter.mpr ⟨hi,hgi⟩⟩
         let jm:=sne.max' hsne
         have hjm : jm∈sne:=Finset.max'_mem sne hsne
         have hgj : g jm≠0:=(mem_filter.mp hjm).2
         have hs0 : ∑ j∈sne,g j•(ρ x ^ (j:ℕ)) w₀=0:=by
           rw[← hsum]
           exact sum_subset (Finset.filter_subset _ s) fun j hjs hjn=>by
             have : g j=0:=by by_contra h;exact hjn (mem_filter.mpr ⟨hjs,h⟩)
             rw[this,zero_smul]
         have hsp : g jm•(ρ x ^ (jm:ℕ)) w₀ =
             -(∑ j∈sne.erase jm,g j•(ρ x ^ (j:ℕ)) w₀):=by
           have:=Finset.add_sum_erase sne (fun j=>g j•(ρ x ^ (j:ℕ)) w₀) hjm
           exact eq_neg_of_add_eq_zero_left (this.trans hs0)
         have h2:=congrArg ((g jm)⁻¹ • ·) hsp
         rw[inv_smul_smul₀ hgj,smul_neg] at h2
         refine hall jm (h2 ▸ neg_mem (Submodule.smul_mem _ (g jm)⁻¹
           (Submodule.sum_mem _ fun j hj => ?_)))
         have hlt : (j:ℕ) < (jm:ℕ):= lt_of_le_of_ne
           (Finset.le_max' sne j (Finset.mem_of_mem_erase hj))
           (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj))
         exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,mem_range.mpr hlt,rfl⟩)
       have hcard:=hli_d.fintype_card_le_finrank
       simp[d] at hcard
     classical
     let m:=Nat.find hex_dep
     have hm_mem : (ρ x ^ m) w₀∈U m:=Nat.find_spec hex_dep
     have hmpos : 0 < m:=Nat.pos_of_ne_zero fun h0 =>
       hw₀_ne (by rw[h0] at hm_mem;simpa[U] using hm_mem)
     have hli : LinearIndependent k (fun i:Fin m=>(ρ x ^ (i:ℕ)) w₀):=by
       rw[linearIndependent_iff']
       intro s g hsum i hi;by_contra hgi
       let sne:=s.filter (fun j=>g j≠0)
       have hsne : sne.Nonempty:=⟨i,mem_filter.mpr ⟨hi,hgi⟩⟩
       let jm:=sne.max' hsne
       have hjm : jm∈sne:=Finset.max'_mem sne hsne
       have hgj : g jm≠0:=(mem_filter.mp hjm).2
       have hs0 : ∑ j∈sne,g j•(ρ x ^ (j:ℕ)) w₀=0:=by
         rw[← hsum]
         exact sum_subset (Finset.filter_subset _ s) fun j hjs hjn=>by
           have : g j=0:=by by_contra h;exact hjn (mem_filter.mpr ⟨hjs,h⟩)
           rw[this,zero_smul]
       have hsp : g jm•(ρ x ^ (jm:ℕ)) w₀ =
           -(∑ j∈sne.erase jm,g j•(ρ x ^ (j:ℕ)) w₀) :=
         eq_neg_of_add_eq_zero_left
           ((Finset.add_sum_erase sne (fun j=>g j•(ρ x ^ (j:ℕ)) w₀) hjm).trans hs0)
       have h2:=congrArg ((g jm)⁻¹ • ·) hsp
       rw[inv_smul_smul₀ hgj,smul_neg] at h2
       refine Nat.find_min hex_dep jm.2 (h2 ▸ neg_mem (Submodule.smul_mem _ (g jm)⁻¹
         (Submodule.sum_mem _ fun j hj => ?_)))
       have hlt : (j:ℕ) < (jm:ℕ):= lt_of_le_of_ne
         (Finset.le_max' sne j (Finset.mem_of_mem_erase hj))
         (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj))
       exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,mem_range.mpr hlt,rfl⟩)
     have hU_x : ∀ u∈U m,ρ x u∈U m:= fun u hu =>
       span_induction
         (by rintro _ ⟨r,hr,rfl⟩
             have hlt : r < m:= mem_range.mp hr
             rw[← mul_apply,← pow_succ']
             by_cases hr1 : r+1 < m
             · exact Submodule.subset_span ⟨r+1,mem_range.mpr hr1,rfl⟩
             · rwa[show r+1= m by omega])
         (by simp) (fun _ _ _ _ ha hb=>by rw[map_add];exact add_mem ha hb)
         (fun c _ _ ha=>by rw[map_smul];exact Submodule.smul_mem _ c ha) hu
     have hU_Z : ∀ (y:Z),∀ u∈U m,ρ y.1 u∈U m:= fun y u hu =>
       span_induction
         (by rintro _ ⟨r,hr,rfl⟩
             have hlt : r < m:= mem_range.mp hr
             have h1 : ρ y.1 ((ρ x ^ r) w₀) - χ y•(ρ x ^ r) w₀∈U m :=
               Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr
                 (Finset.range_mono hlt.le))) (htri r y)
             have h2 : χ y•(ρ x ^ r) w₀∈U m :=
               Submodule.smul_mem _ _ (Submodule.subset_span ⟨r,hr,rfl⟩)
             simpa using add_mem h1 h2)
         (by simp) (fun _ _ _ _ ha hb=>by rw[map_add];exact add_mem ha hb)
         (fun c _ _ ha=>by rw[map_smul];exact Submodule.smul_mem _ c ha) hu
     let bVec : Fin m→U m:= fun j =>
       ⟨(ρ x ^ (j:ℕ)) w₀,Submodule.subset_span ⟨j,mem_range.mpr j.2,rfl⟩⟩
     have hb_li : LinearIndependent k bVec:=LinearIndependent.of_comp (U m).subtype hli
     have hb_span : ⊤ ≤ Submodule.span k (Set.range bVec):=by
       rintro ⟨u,hu⟩ _
       refine span_induction (p:= fun v _=>∀ hv : v∈U m,
           (⟨v,hv⟩ : U m)∈Submodule.span k (Set.range bVec))
         (by rintro _ ⟨r,hr,rfl⟩ hv
             exact Submodule.subset_span ⟨⟨r,mem_range.mp hr⟩,rfl⟩)
         (fun _=>zero_mem _)
         (fun a b ha hb iha ihb _=>add_mem (iha ha) (ihb hb))
         (fun c a ha iha _=>Submodule.smul_mem _ c (iha ha)) hu hu
     let bU : Module.Basis (Fin m) k (U m):=Module.Basis.mk hb_li hb_span
     let xU : Module.End k (U m):=(ρ x).restrict hU_x
     let yU : Z→Module.End k (U m):= fun y=>(ρ y.1).restrict (hU_Z y)
     have htr_y : ∀ y : Z,LinearMap.trace k (U m) (yU y)=(m:k) * χ y:= fun y=>by
       rw[LinearMap.trace_eq_matrix_trace k bU,Matrix.trace]
       have hdiag : ∀ j : Fin m,LinearMap.toMatrix bU bU (yU y) j j = χ y:= fun j=>by
         rw[LinearMap.toMatrix_apply]
         have hbj : bU j=bVec j:=Module.Basis.mk_apply hb_li hb_span j
         rw[hbj]
         have hsub : (yU y (bVec j) - χ y•bVec j).1∈U (j:ℕ):=htri j y
         have hvan : ∀ v∈U (j:ℕ),∃ hv : v∈U m,bU.repr ⟨v,hv⟩ j=0:= fun v hv =>
           span_induction
             (by rintro _ ⟨r,hr,rfl⟩
                 have hlt : r < (j:ℕ):= mem_range.mp hr
                 let l : Fin m:=⟨r,lt_trans hlt j.2⟩
                 refine ⟨(bVec l).2,?_⟩
                 have : (⟨(ρ x ^ r) w₀,(bVec l).2⟩ : U m)=bU l :=
                   (Module.Basis.mk_apply hb_li hb_span l).symm
                 rw[this,repr_self,
                   single_eq_of_ne (Fin.ne_of_val_ne hlt.ne.symm)])
             ⟨zero_mem _,by rw[show (⟨0,zero_mem _⟩ : U m)=0 from rfl,map_zero];rfl⟩
             (fun a b _ _ ⟨ha,ea⟩ ⟨hb,eb⟩=>⟨add_mem ha hb,by
               change bU.repr (⟨a,ha⟩+⟨b,hb⟩) j=0
               rw[map_add,Finsupp.add_apply,ea,eb,add_zero]⟩)
             (fun c a _ ⟨ha,ea⟩=>⟨Submodule.smul_mem _ c ha,by
               change bU.repr (c•⟨a,ha⟩) j=0
               rw[map_smul,Finsupp.smul_apply,ea,smul_zero]⟩) hv
         rcases hvan _ hsub with ⟨_,h0⟩
         have h0' : bU.repr (yU y (bVec j) - χ y•bVec j) j=0:=h0
         rw[← hbj,map_sub,map_smul,repr_self,Finsupp.sub_apply,
           Finsupp.smul_apply,single_eq_same,smul_eq_mul,mul_one] at h0'
         rw[← hbj];exact sub_eq_zero.mp h0'
       simp[Matrix.diag,hdiag]
     let xz : Z:=⟨⁅x,z.1⁆,Z.lie_mem z.2⟩
     have hcomm : yU xz=xU*yU z - yU z*xU:=by
       apply LinearMap.ext;intro u;apply Subtype.ext;exact lie_lie x z.1 u.1
     have htr0 : LinearMap.trace k (U m) (yU xz)=0:=by
       rw[hcomm,map_sub (LinearMap.trace k (U m)),LinearMap.trace_mul_comm k xU (yU z),
         sub_self]
     rw[htr_y xz] at htr0
     exact (mul_eq_zero.mp htr0).resolve_left (cast_ne_zero.mpr hmpos.ne')
   let Wχ : LieSubmodule k L W :=
     { carrier:={w:W | ∀ z : Z,⁅z,w⁆ = χ z•w}
       zero_mem':= fun _=>by simp
       add_mem':= fun ha hb z=>by rw[lie_add,ha z,hb z,smul_add]
       smul_mem':= fun c _ ha z=>by rw[lie_smul,ha z,smul_comm]
       lie_mem:= fun {x w} hw z=>by
         change ⁅z.1,⁅x,w⁆⁆ = χ z • ⁅x,w⁆
         have h1 : ⁅z.1,w⁆ = χ z•w:=hw z
         let xz : Z:=⟨⁅x,z.1⁆,Z.lie_mem z.2⟩
         have h2 : ⁅xz.1,w⁆ = 0:=by
           change ⁅xz,w⁆ = 0;rw[hw xz,hχ_lie x z,zero_smul]
         have h4 : ⁅z.1,⁅x,w⁆⁆ = ⁅x,⁅z.1,w⁆⁆ - ⁅xz.1,w⁆ := by
           change ⁅z.1,⁅x,w⁆⁆ = ⁅x,⁅z.1,w⁆⁆ - ⁅⁅x,z.1⁆,w⁆
           rw[lie_lie];abel
         rw[h4,h1,h2,sub_zero,lie_smul] }
   have hWχ_top : Wχ = ⊤ := (hWirr Wχ).resolve_left fun hb=>hw₀_ne <| by
     have : w₀∈Wχ := hw₀_mem;rwa[hb] at this
   refine ⟨χ,fun z w hw => ?_⟩
   have : (⟨w,hw⟩ : W)∈Wχ := hWχ_top.symm ▸ LieSubmodule.mem_top _
   exact congrArg Subtype.val (this z)
 have hkill : ∀ y : L,(∀ i,∀ W∈T i,∀ w∈W,⁅y,w⁆ = 0)→ y=0:= fun y hy =>
   hfaith y fun i v=>by
     let K : Submodule k (V i):=LinearMap.ker (toEnd k L (V i) y)
     have hle : sSup {U:Submodule k (V i) | ∃ W∈T i,(W:Submodule k (V i))=U}≤K :=
       sSup_le (by rintro _ ⟨W,hW,rfl⟩ w hw;exact hy i W hW w hw)
     exact hle ((hspan i).symm ▸ mem_top)
 have hZ_cent' : ∀ z∈Z,∀ x : L,⁅z,x⁆ = 0:= fun z hz x =>
   hkill ⁅z,x⁆ fun i W hW w hw=>by
     rcases hscalar i W hW with ⟨χ,hχ⟩
     rw[lie_lie,hχ ⟨z,hz⟩ ⁅x,w⁆ (W.lie_mem hw),hχ ⟨z,hz⟩ w hw,lie_smul,sub_self]
 have hSZ_bot : S ⊓ Z = ⊥ := by
   rw[eq_bot_iff];intro z ⟨hzS,hzZ⟩
   refine hkill z fun i W hWT w hw => ?_
   rcases hscalar i W hWT with ⟨χ,hχ⟩
   have htr0 : LinearMap.trace k W (toEnd k L W z)=0:=by
     have hsp : z∈Submodule.span k
         {y:L | ∃ a∈(⊤ : LieIdeal k L),∃ b∈(⊤ : LieIdeal k L),⁅a,b⁆ = y}:=by
       rw[← LieSubmodule.lieIdeal_oper_eq_linear_span'];exact hzS
     refine span_induction
       (fun _ ⟨a,_,b,_,heq⟩=>by
         subst heq
         have hbr : toEnd k L W ⁅a,b⁆ =
             toEnd k L W a*toEnd k L W b -
             toEnd k L W b*toEnd k L W a:=by
           apply LinearMap.ext;intro u;exact lie_lie a b u
         rw[hbr,LinearMap.map_sub,LinearMap.trace_mul_comm k,sub_self])
       (by simp) (fun a b _ _ ha hb=>by rw[map_add,map_add,ha,hb,add_zero])
       (fun c a _ ha=>by rw[map_smul,map_smul,ha,smul_zero]) hsp
   have hend : toEnd k L W z = χ ⟨z,hzZ⟩•LinearMap.id:=by
     ext u;exact hχ ⟨z,hzZ⟩ u.1 u.2
   rw[hend,map_smul,LinearMap.trace_id,smul_eq_mul,mul_comm] at htr0
   have hWpos : 0 < finrank k W:=Nat.pos_of_ne_zero fun h0 =>
     (hirr i W hWT).1 (LieSubmodule.toSubmodule_injective (Submodule.finrank_eq_zero.mp h0))
   have hχ0 : χ ⟨z,hzZ⟩=0 :=
     (mul_eq_zero.mp htr0).resolve_left (cast_ne_zero.mpr hWpos.ne')
   rw[hχ ⟨z,hzZ⟩ w hw,hχ0,zero_smul]
 have : Module.Finite k (L ⧸ Z) :=
   Module.Finite.of_surjective (LieSubmodule.Quotient.mk' Z).toLinearMap
     (mk_surjective _)
 have : HasTrivialRadical k (L ⧸ Z):=by
   let mkZ : L →ₗ⁅k,L⁆ L ⧸ Z:=LieSubmodule.Quotient.mk' Z
   have hmk_lie : ∀ a b : L,mkZ ⁅a,b⁆ = ⁅mkZ a,mkZ b⁆ := fun a b=>rfl
   refine ⟨eq_bot_iff.mpr fun q hq => ?_⟩
   let R:=radical k (L ⧸ Z)
   have hRs : LieAlgebra.IsSolvable R:=inferInstance
   let I : LieIdeal k L :=
     { carrier:={x:L | mkZ x∈R}
       zero_mem':=by change mkZ 0∈R;rw[map_zero];exact zero_mem R
       add_mem':= fun ha hb=>by change mkZ (_+_)∈R;rw[map_add];exact add_mem ha hb
       smul_mem':= fun c _ ha=>by
         change mkZ (c•_)∈R;rw[map_smul];exact Submodule.smul_mem _ c ha
       lie_mem:= fun {x _} ha=>by
         change mkZ ⁅x,_⁆ ∈ R;rw[hmk_lie];exact R.lie_mem ha }
   obtain ⟨n₁,hn₁⟩:=(LieAlgebra.isSolvable_iff k R).mp hRs
   obtain ⟨n₂,hn₂⟩:=(LieAlgebra.isSolvable_iff k Z).mp hZ_solv
   have hd1 : ∀ (m:ℕ),∀ x∈LieAlgebra.derivedSeries k I m,
       ∃ r∈LieAlgebra.derivedSeries k R m,r.1= mkZ x.1:=by
     intro m;induction m with
     | zero=>intro x _;exact ⟨⟨mkZ x.1,x.2⟩,LieSubmodule.mem_top _,rfl⟩
     | succ m ihm =>
       intro x hx
       have hsp : x∈Submodule.span k
           {w:I | ∃ a∈LieAlgebra.derivedSeries k I m,
             ∃ b∈LieAlgebra.derivedSeries k I m,⁅a,b⁆ = w}:=by
         rw[← LieSubmodule.lieIdeal_oper_eq_linear_span']
         simpa[LieAlgebra.derivedSeries_def,LieAlgebra.derivedSeriesOfIdeal_succ] using hx
       refine span_induction
         (fun _ ⟨a,ha,b,hb,heq⟩=>by
           subst heq
           rcases ihm a ha with ⟨ra,hra,ea⟩;rcases ihm b hb with ⟨rb,hrb,eb⟩
           refine ⟨⁅ra,rb⁆,?_,?_⟩
           · rw[LieAlgebra.derivedSeries_def,LieAlgebra.derivedSeriesOfIdeal_succ]
             exact LieSubmodule.lie_mem_lie hra hrb
           · change ⁅ra.1,rb.1⁆ = mkZ ⁅a.1,b.1⁆;rw[hmk_lie,← ea,← eb])
         ⟨0,zero_mem _,(map_zero mkZ).symm⟩
         (fun a b _ _ ⟨ra,ha,ea⟩ ⟨rb,hb,eb⟩ =>
           ⟨ra+rb,add_mem ha hb,by change ra.1+rb.1= mkZ (a.1+b.1);rw[map_add,ea,eb]⟩)
         (fun c a _ ⟨ra,ha,ea⟩ =>
           ⟨c•ra,Submodule.smul_mem _ c ha,
             by change c•ra.1= mkZ (c• a.1);rw[map_smul,ea]⟩) hsp
   have hdZ : ∀ x∈LieAlgebra.derivedSeries k I n₁,x.1∈Z:= fun x hx=>by
     rcases hd1 n₁ x hx with ⟨r,hr,er⟩
     rw[hn₁] at hr
     have h0 : mkZ x.1=0:=by rw[← er,show r=0 from hr];rfl
     exact (LieSubmodule.Quotient.mk_eq_zero Z).mp h0
   have hd2 : ∀ (m:ℕ),∀ x∈LieAlgebra.derivedSeries k I (n₁+ m),
       ∃ z : Z,z∈LieAlgebra.derivedSeries k Z m∧z.1=x.1:=by
     intro m;induction m with
     | zero=>intro x hx;exact ⟨⟨x.1,hdZ x hx⟩,LieSubmodule.mem_top _,rfl⟩
     | succ m ihm =>
       intro x hx
       have hsp : x∈Submodule.span k
           {w:I | ∃ a∈LieAlgebra.derivedSeries k I (n₁+ m),
             ∃ b∈LieAlgebra.derivedSeries k I (n₁+ m),⁅a,b⁆ = w}:=by
         rw[← LieSubmodule.lieIdeal_oper_eq_linear_span']
         have hx' : x∈LieAlgebra.derivedSeries k I ((n₁+ m)+1):=by
           rwa[Nat.add_succ] at hx
         simpa[LieAlgebra.derivedSeries_def,LieAlgebra.derivedSeriesOfIdeal_succ] using hx'
       refine span_induction
         (fun _ ⟨a,ha,b,hb,heq⟩=>by
           subst heq
           rcases ihm a ha with ⟨za,hza,ea⟩;rcases ihm b hb with ⟨zb,hzb,eb⟩
           refine ⟨⁅za,zb⁆,?_,by change ⁅za.1,zb.1⁆ = ⁅a.1,b.1⁆;rw[ea,eb]⟩
           rw[LieAlgebra.derivedSeries_def,LieAlgebra.derivedSeriesOfIdeal_succ]
           exact LieSubmodule.lie_mem_lie hza hzb)
         ⟨0,zero_mem _,rfl⟩
         (fun _ _ _ _ ⟨za,ha,ea⟩ ⟨zb,hb,eb⟩ =>
           ⟨za+zb,add_mem ha hb,by change za.1+zb.1=_+_;rw[ea,eb]⟩)
         (fun c _ _ ⟨za,ha,ea⟩ =>
           ⟨c•za,Submodule.smul_mem _ c ha,by change c•za.1=c•_;rw[ea]⟩) hsp
   have hIs : LieAlgebra.IsSolvable I :=
     (LieAlgebra.isSolvable_iff k I).mpr ⟨n₁+ n₂,eq_bot_iff.mpr fun x hx=>by
       rcases hd2 n₂ x hx with ⟨z,hz,ez⟩
       rw[hn₂] at hz;exact Subtype.ext (ez.symm.trans (congrArg Subtype.val hz))⟩
   have hIZ : I≤Z:= le_sSup hIs
   obtain ⟨x,rfl⟩:= mk_surjective (Z:Submodule k L) q
   have hxI : x∈I:=hq
   exact (LieSubmodule.Quotient.mk_eq_zero Z).mpr (hIZ hxI)
 have hQ_der:=hder_of_ss (L ⧸ Z)
 have hsup : (S:Submodule k L) ⊔ (Z:Submodule k L) = ⊤ := by
   rw[eq_top_iff];intro x _
   let mkZ : L →ₗ⁅k,L⁆ L ⧸ Z:=LieSubmodule.Quotient.mk' Z
   have hqx : mkZ x∈(⁅(⊤ : LieIdeal k (L ⧸ Z)),(⊤ : LieIdeal k (L ⧸ Z))⁆ :
       LieIdeal k (L ⧸ Z)):=hQ_der ▸ LieSubmodule.mem_top (mkZ x)
   have hsp : mkZ x∈Submodule.span k
       {q:L ⧸ Z | ∃ a∈(⊤ : LieIdeal k (L ⧸ Z)),
         ∃ b∈(⊤ : LieIdeal k (L ⧸ Z)),⁅a,b⁆ = q}:=by
     rw[← LieSubmodule.lieIdeal_oper_eq_linear_span'];exact hqx
   obtain ⟨s,hsS,hqs⟩ : ∃ s∈S,mkZ s= mkZ x :=
     span_induction
       (fun _ ⟨a,_,b,_,heq⟩=>by
         obtain ⟨la,rfl⟩:= mk_surjective (Z:Submodule k L) a
         obtain ⟨lb,rfl⟩:= mk_surjective (Z:Submodule k L) b
         exact ⟨⁅la,lb⁆,
           LieSubmodule.lie_mem_lie (LieSubmodule.mem_top la) (LieSubmodule.mem_top lb),
           heq⟩)
       ⟨0,zero_mem S,map_zero mkZ⟩
       (fun _ _ _ _ ⟨s₁,h₁,e₁⟩ ⟨s₂,h₂,e₂⟩ =>
         ⟨s₁+s₂,add_mem h₁ h₂,by rw[map_add,e₁,e₂]⟩)
       (fun c _ _ ⟨s₁,h₁,e₁⟩ =>
         ⟨c•s₁,Submodule.smul_mem _ c h₁,by rw[map_smul,e₁]⟩) hsp
   have h0 : mkZ (x - s)=0:=by rw[map_sub,hqs,sub_self]
   have hxz : x - s∈Z:=(LieSubmodule.Quotient.mk_eq_zero Z).mp h0
   exact mem_sup.mpr ⟨s,hsS,x - s,hxz,add_sub_cancel s x⟩
 have hS_ss : HasTrivialRadical k S:=by
   refine ⟨eq_bot_iff.mpr fun r hr => ?_⟩
   let R:=radical k S
   have hR_solv : LieAlgebra.IsSolvable R:=inferInstance
   let RL : LieIdeal k L :=
     { carrier:={x:L | ∃ s : S,s∈R∧s.1=x}
       zero_mem':=⟨0,zero_mem R,rfl⟩
       add_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;exact ⟨a+b,add_mem ha hb,rfl⟩
       smul_mem':=by
         rintro c _ ⟨a,ha,rfl⟩;exact ⟨c• a,Submodule.smul_mem _ c ha,rfl⟩
       lie_mem:=by
         rintro x _ ⟨a,ha,rfl⟩
         rcases mem_sup.mp (hsup.symm ▸ mem_top : x∈_) with
           ⟨s,hs,z,hz,rfl⟩
         rw[add_lie,hZ_cent' z hz a.1,add_zero]
         exact ⟨⁅(⟨s,hs⟩ : S),a⁆,R.lie_mem ha,rfl⟩ }
   let fR : R →ₗ⁅k⁆ RL :=
     { toFun:= fun y=>⟨y.1.1,y.1,y.2,rfl⟩
       map_add':= fun _ _=>rfl,map_smul':= fun _ _=>rfl,map_lie':= fun {_ _}=>rfl }
   have hRL_solv : LieAlgebra.IsSolvable RL :=
     Surjective.lieAlgebra_isSolvable (f:= fR)
       (by rintro ⟨_,y,hy,rfl⟩;exact ⟨⟨y,hy⟩,rfl⟩)
   have hRL_le : RL≤Z:= le_sSup hRL_solv
   have hrSZ : r.1∈S ⊓ Z:=⟨r.2,hRL_le ⟨r,hr,rfl⟩⟩
   rw[hSZ_bot] at hrSZ;exact Subtype.ext hrSZ
 exact ⟨hZ_cent',fun i W hW z hz=>by
   rcases hscalar i W hW with ⟨χ,hχ⟩;exact ⟨χ ⟨z,hz⟩,hχ ⟨z,hz⟩⟩,hS_ss,hsup⟩
private lemma q65 {K:Type u} [Field K] [CharZero K] (E:Subfield K) (d:E→K)
   (hd_add:∀ a b : E,d (a+b)=d a+d b) (hd_mul:∀ a b : E,d (a*b)= a.1*d b+b.1*d a)
   (w:K) (c₀:K) (hcase:(¬ IsAlgebraic E w) ∨ c₀=0) :
   ∃ d' : Subfield.closure (insert w (E:Set K))→K,(∀ a b,d' (a+b)=d' a+d' b) ∧
     (∀ a b,d' (a*b)= a.1*d' b+b.1*d' a) ∧
     (∀ a : E,d' ⟨a.1,Subfield.subset_closure (mem_insert_of_mem w a.2)⟩=d a) ∧
     (¬ IsAlgebraic E w→ d' ⟨w,Subfield.subset_closure (Set.mem_insert w _)⟩=c₀):=by
 have hd_zero : d 0=0:=by
   have:=hd_add 0 0;simpa using congrArg (· - d 0) this.symm
 have hd_one : d 1=0:=by
   have:=hd_mul 1 1;simp only [mul_one,Subfield.coe_one,one_mul] at this
   simpa using congrArg (· - d 1) this.symm
 let mapDF : ℕ→E→K:= fun n a=>d a*w ^ n
 let mapD : Polynomial E→K:= fun p=>p.sum mapDF
 have hmapD_add : ∀ p q,mapD (p+q)= mapD p+ mapD q:= fun p q =>
   Polynomial.sum_add_index p q mapDF (fun _=>by dsimp only [mapDF];rw[hd_zero,zero_mul])
     (fun _ a b=>by dsimp only [mapDF];rw[hd_add,add_mul])
 have hmapD_mon : ∀ (n:ℕ) (a:E),mapD (Polynomial.monomial n a)=d a*w ^ n:= fun n a =>
   @Polynomial.sum_monomial_index _ _ _ _ n a mapDF (by change d 0*w ^ n=0;rw[hd_zero,zero_mul])
 have hmapD_mul : ∀ p q : Polynomial E,
     mapD (p*q)=(Polynomial.aeval w p)* mapD q+(Polynomial.aeval w q)* mapD p:=by
   intro p q
   induction p using Polynomial.induction_on' with
   | add p₁ p₂ h₁ h₂ =>
     rw[add_mul,hmapD_add,hmapD_add,map_add,h₁,h₂];ring
   | monomial n a =>
     induction q using Polynomial.induction_on' with
     | add q₁ q₂ h₁ h₂ =>
       rw[mul_add,hmapD_add,hmapD_add,map_add,h₁,h₂];ring
     | monomial m b =>
       rw[Polynomial.monomial_mul_monomial,hmapD_mon,hmapD_mon,hmapD_mon,
         Polynomial.aeval_monomial,Polynomial.aeval_monomial,hd_mul,pow_add]
       change (a.1*d b+b.1*d a)*(w ^ n*w ^ m) =
         (a.1*w ^ n)*(d b*w ^ m)+(b.1*w ^ m)*(d a*w ^ n)
       ring
 let pD : K→Polynomial E→K:= fun c p =>
   mapD p+c*Polynomial.aeval w (derivative p)
 have hpD_add : ∀ c p q,pD c (p+q)=pD c p+pD c q:= fun c p q=>by
   simp only [pD,hmapD_add,map_add];ring
 have hpD_mul : ∀ c p q,pD c (p*q) =
     Polynomial.aeval w p*pD c q+Polynomial.aeval w q*pD c p:= fun c p q=>by
   simp only [pD,hmapD_mul,Polynomial.derivative_mul,map_add,map_mul];ring
 have hpD_C : ∀ c (a:E),pD c (Polynomial.C a)=d a:= fun c a=>by
   change mapD (Polynomial.C a)+c*Polynomial.aeval w (derivative (Polynomial.C a))=d a
   rw[Polynomial.derivative_C,map_zero,mul_zero,add_zero,← Polynomial.monomial_zero_left,
     hmapD_mon,pow_zero,mul_one]
 have hpD_X : ∀ c,pD c Polynomial.X=c:= fun c=>by
   change mapD Polynomial.X+c*Polynomial.aeval w (derivative (Polynomial.X : Polynomial E))=c
   rw[Polynomial.derivative_X,map_one,mul_one,← Polynomial.monomial_one_one_eq_X,
     hmapD_mon,hd_one,zero_mul,zero_add]
 let E':=Subfield.closure (insert w (E:Set K))
 let ev : Polynomial E →+* K:=(Polynomial.aeval w).toRingHom
 have hmemE' : ∀ p : Polynomial E,ev p∈E':= fun p =>
   Polynomial.induction_on' p (fun p₁ p₂ ha hb=>by rw[map_add];exact E'.add_mem ha hb)
     fun n a=>by
       change Polynomial.aeval w (Polynomial.monomial n a)∈E'
       rw[Polynomial.aeval_monomial]
       exact E'.mul_mem (Subfield.subset_closure (mem_insert_of_mem w a.2))
         (E'.pow_mem (Subfield.subset_closure (Set.mem_insert w _)) n)
 have hfrac : ∀ z : E',∃ p q : Polynomial E,ev q≠0∧z.1=ev p*(ev q)⁻¹ := by
   let F : Subfield K :=
     { carrier:={x:K | ∃ p q : Polynomial E,ev q≠0∧x=ev p*(ev q)⁻¹}
       zero_mem':=⟨0,1,by simp[ev],by simp[ev]⟩
       one_mem':=⟨1,1,by simp[ev],by simp[ev]⟩
       add_mem':=by
         rintro _ _ ⟨p₁,q₁,hq₁,rfl⟩ ⟨p₂,q₂,hq₂,rfl⟩
         refine ⟨p₁*q₂+p₂*q₁,q₁*q₂,by rw[map_mul];exact mul_ne_zero hq₁ hq₂,?_⟩
         simp only [map_add,map_mul];field_simp [hq₁,hq₂]
       neg_mem':=by
         rintro _ ⟨p,q,hq,rfl⟩;exact ⟨-p,q,hq,by simp⟩
       mul_mem':=by
         rintro _ _ ⟨p₁,q₁,hq₁,rfl⟩ ⟨p₂,q₂,hq₂,rfl⟩
         exact ⟨p₁*p₂,q₁*q₂,by rw[map_mul];exact mul_ne_zero hq₁ hq₂,
           by simp only [map_mul];field_simp [hq₁,hq₂]⟩
       inv_mem':=by
         rintro x ⟨p,q,hq,rfl⟩
         by_cases hp : ev p=0
         · exact ⟨0,1,by simp[ev],by rw[hp,zero_mul,inv_zero,map_zero,zero_mul]⟩
         · exact ⟨q,p,hp,by rw[mul_inv,inv_inv,mul_comm]⟩ }
   have hle : E'≤F:=Subfield.closure_le.mpr fun x hx=>by
     rcases Set.mem_insert_iff.mp hx with rfl | hxE
     · exact ⟨Polynomial.X,1,by rw[map_one];exact one_ne_zero,
         by rw[map_one,inv_one,mul_one];exact (Polynomial.aeval_X x).symm⟩
     · exact ⟨Polynomial.C ⟨x,hxE⟩,1,by rw[map_one];exact one_ne_zero,
         by rw[map_one,inv_one,mul_one];exact (Polynomial.aeval_C w (⟨x,hxE⟩ : E)).symm⟩
   intro z;exact hle z.2
 obtain ⟨c,hc_ker,hc_tr⟩ :
     ∃ c : K,(∀ p : Polynomial E,ev p=0→ pD c p=0)∧(¬ IsAlgebraic E w→ c=c₀):=by
   by_cases halg : IsAlgebraic E w
   · have hint : IsIntegral E w:=halg.isIntegral
     let P:= minpoly E w
     have hpos : 0 < P.natDegree:= minpoly.natDegree_pos hint
     have hP_dne : Polynomial.aeval w (derivative P)≠0:= fun h0=>by
       have hd_ne : derivative P≠0:= fun hd0=>by
         have hc:=congrArg (fun q=>q.coeff (P.natDegree - 1)) hd0
         rw[coeff_zero,coeff_derivative,
           Nat.sub_add_cancel hpos] at hc
         have h1 : P.leadingCoeff≠0:= leadingCoeff_ne_zero.mpr (minpoly.ne_zero hint)
         have h2 : ((P.natDegree - 1 : ℕ) : E)+1≠0:=by
           have : CharZero E :=
             ⟨fun a b h=>cast_injective (R:=K) (by simpa using congrArg Subtype.val h)⟩
           exact_mod_cast succ_ne_zero (P.natDegree - 1)
         exact mul_ne_zero h1 h2 hc
       have hdeg : (minpoly E w).natDegree≤(derivative P).natDegree :=
         Polynomial.natDegree_le_of_dvd (minpoly.dvd E w h0) hd_ne
       have hlt : (derivative P).natDegree < (minpoly E w).natDegree :=
         Polynomial.natDegree_derivative_lt hpos.ne'
       omega
     let c : K := -(mapD P)*(Polynomial.aeval w (derivative P))⁻¹
     have hpDP : pD c P=0:=by
       simp only [pD,c];field_simp [hP_dne];ring
     refine ⟨c,fun p hp => ?_,fun h=>absurd halg h⟩
     rcases minpoly.dvd E w hp with ⟨r,rfl⟩
     rw[hpD_mul,show Polynomial.aeval w P=0 from minpoly.aeval E w,hpDP,mul_zero,
       zero_mul,add_zero]
   · refine ⟨c₀,fun p hp => ?_,fun _=>rfl⟩
     have hp0 : p=0:=by by_contra hne;exact halg ⟨p,hne,hp⟩
     subst hp0;simp[pD,mapD]
 have hwd : ∀ p₁ q₁ p₂ q₂ : Polynomial E,ev q₁≠0→ ev q₂≠0 →
     ev p₁*(ev q₁)⁻¹ = ev p₂*(ev q₂)⁻¹ →
     (pD c p₁*ev q₁ - ev p₁*pD c q₁)*(ev q₁ ^ 2)⁻¹ =
     (pD c p₂*ev q₂ - ev p₂*pD c q₂)*(ev q₂ ^ 2)⁻¹ := by
   intro p₁ q₁ p₂ q₂ hq₁ hq₂ heq
   have hmul : ev p₁*ev q₂=ev p₂*ev q₁:=by
     have h0:=congrArg (fun z=>z*(ev q₁*ev q₂)) heq
     have hL : ev p₁*(ev q₁)⁻¹ * (ev q₁*ev q₂)=ev p₁*ev q₂:=by
       rw[← mul_assoc,mul_assoc (ev p₁),inv_mul_cancel₀ hq₁,mul_one]
     have hR : ev p₂*(ev q₂)⁻¹ * (ev q₁*ev q₂)=ev p₂*ev q₁:=by
       rw[mul_comm (ev q₁),← mul_assoc,mul_assoc (ev p₂),inv_mul_cancel₀ hq₂,mul_one]
     exact hL.symm.trans (h0.trans hR)
   have hsub : ev (p₁*q₂ - p₂*q₁)=0:=by
     rw[map_sub,map_mul,map_mul];exact sub_eq_zero.mpr hmul
   have hd0 : pD c (p₁*q₂)=pD c (p₂*q₁):=by
     have:=hc_ker _ hsub
     have h1 : pD c (p₁*q₂ - p₂*q₁)+pD c (p₂*q₁)=pD c (p₁*q₂):=by
       rw[← hpD_add,sub_add_cancel]
     rw[this,zero_add] at h1;exact h1.symm
   simp only [hpD_mul] at hd0
   have hd0' : ev p₁*pD c q₂+ev q₂*pD c p₁=ev p₂*pD c q₁+ev q₁*pD c p₂:=hd0
   have hq₁2 : ev q₁ ^ 2≠0:=pow_ne_zero 2 hq₁
   have hq₂2 : ev q₂ ^ 2≠0:=pow_ne_zero 2 hq₂
   field_simp [hq₁,hq₂,hq₁2,hq₂2]
   linear_combination ev q₁*ev q₂*hd0' - (ev q₁*pD c q₂+ev q₂*pD c q₁)*hmul
 let d' : E'→K:= fun z =>
   let p:=Classical.choose (hfrac z)
   let q:=Classical.choose (choose_spec (hfrac z))
   (pD c p*ev q - ev p*pD c q)*(ev q ^ 2)⁻¹
 have hd'_eq : ∀ (z:E') (p q:Polynomial E),ev q≠0→ z.1=ev p*(ev q)⁻¹ →
     d' z=(pD c p*ev q - ev p*pD c q)*(ev q ^ 2)⁻¹ := fun z p q hq hz=>by
   have hs:=choose_spec (choose_spec (hfrac z))
   exact hwd _ _ p q hs.1 hq (hs.2.symm.trans hz)
 have hd'_poly : ∀ (p:Polynomial E),d' ⟨ev p,hmemE' p⟩=pD c p:= fun p=>by
   have h1 : ev 1=1:= map_one ev
   have hd1 : pD c 1=0:=by rw[← map_one Polynomial.C,hpD_C,hd_one]
   rw[hd'_eq _ p 1 (by rw[h1];exact one_ne_zero) (by simp[h1]),h1,hd1];simp
 refine ⟨d',?_,?_,?_,?_⟩
 · intro a b
   obtain ⟨p₁,q₁,hq₁,ha⟩:=hfrac a
   obtain ⟨p₂,q₂,hq₂,hb⟩:=hfrac b
   have hq12 : ev (q₁*q₂)≠0:=by rw[map_mul];exact mul_ne_zero hq₁ hq₂
   have hab : (a+b).1=ev (p₁*q₂+p₂*q₁)*(ev (q₁*q₂))⁻¹ := by
     change a.1+b.1=_;rw[ha,hb,map_add,map_mul,map_mul,map_mul]
     field_simp [hq₁,hq₂]
   rw[hd'_eq a p₁ q₁ hq₁ ha,hd'_eq b p₂ q₂ hq₂ hb,hd'_eq (a+b) _ _ hq12 hab,
     hpD_add,hpD_mul,hpD_mul,hpD_mul]
   have hev_eq : ∀ p : Polynomial E,Polynomial.aeval w p=ev p:= fun _=>rfl
   simp only [hev_eq,map_add,map_mul]
   field_simp [hq₁,hq₂];ring
 · intro a b
   obtain ⟨p₁,q₁,hq₁,ha⟩:=hfrac a
   obtain ⟨p₂,q₂,hq₂,hb⟩:=hfrac b
   have hq12 : ev (q₁*q₂)≠0:=by rw[map_mul];exact mul_ne_zero hq₁ hq₂
   have hab : (a*b).1=ev (p₁*p₂)*(ev (q₁*q₂))⁻¹ := by
     change a.1*b.1=_;rw[ha,hb,map_mul,map_mul];field_simp [hq₁,hq₂]
   rw[hd'_eq a p₁ q₁ hq₁ ha,hd'_eq b p₂ q₂ hq₂ hb,hd'_eq (a*b) _ _ hq12 hab,
     hpD_mul,hpD_mul,ha,hb]
   have hev_eq : ∀ p : Polynomial E,Polynomial.aeval w p=ev p:= fun _=>rfl
   simp only [hev_eq,map_mul]
   field_simp [hq₁,hq₂];ring
 · intro a
   have h0:=hd'_poly (Polynomial.C a)
   have hca : (⟨ev (Polynomial.C a),hmemE' (Polynomial.C a)⟩ : E') =
       ⟨a.1,Subfield.subset_closure (mem_insert_of_mem w a.2)⟩ :=
     Subtype.ext (Polynomial.aeval_C w a)
   rw[hca,hpD_C] at h0;exact h0
 · intro hnot
   have h0:=hd'_poly Polynomial.X
   have hx : (⟨ev Polynomial.X,hmemE' Polynomial.X⟩ : E') =
       ⟨w,Subfield.subset_closure (Set.mem_insert w _)⟩ :=
     Subtype.ext (by simp[ev])
   rw[hx,hpD_X,hc_tr hnot] at h0;exact h0
private lemma q66 {k B:Type u} [Field k] [CharZero k]
   [CommRing B] [IsDomain B] [Algebra k B] [FiniteType k B] (B₁:Subalgebra k B)
   (hno:∀ D : Derivation k B (FractionRing B),(∀ b∈B₁,D b=0)→D=0) (b₀:B) :
   IsAlgebraic (Subfield.closure (algebraMap B (FractionRing B) '' (B₁:Set B)))
     (algebraMap B (FractionRing B) b₀):=by
 let K:=FractionRing B
 have : CharZero K :=
   ⟨fun a b h=>cast_injective (R:=k) <| (algebraMap_injective k B) <|
     (IsFractionRing.injective B K) (by simpa only [map_natCast] using h)⟩
 let E₁ : Subfield K:=Subfield.closure (algebraMap B K '' (B₁:Set B))
 by_contra hnot
 obtain ⟨d₀,hd₀_add,hd₀_mul,hd₀_E₁,hd₀_b₀⟩ :=
   q65 E₁ (fun _=>0) (fun _ _=>by simp) (fun _ _=>by simp)
     (algebraMap B K b₀) 1 (Or.inl hnot)
 obtain ⟨S,hS⟩:=(inferInstance:FiniteType k B).out
 have hext_list : ∀ (L:List B) (E:Subfield K) (d:E→K),
     (∀ a b,d (a+b)=d a+d b) →
     (∀ a b,d (a*b)= a.1*d b+b.1*d a) →
     ∃ (E':Subfield K) (hEE':E≤E') (d':E'→K),
       (∀ x∈L,algebraMap B K x∈E') ∧
       (∀ a b,d' (a+b)=d' a+d' b) ∧
       (∀ a b,d' (a*b)= a.1*d' b+b.1*d' a) ∧
       (∀ a : E,d' ⟨a.1,hEE' a.2⟩=d a):=by
   intro L;induction L with
   | nil =>
     intro E d ha hm;exact ⟨E,le_rfl,d,by simp,ha,hm,fun _=>rfl⟩
   | cons w L ih =>
     intro E d ha hm
     obtain ⟨d₁,ha₁,hm₁,hres₁,_⟩ :=
       q65 E d ha hm (algebraMap B K w) 0 (Or.inr rfl)
     let E₁':=Subfield.closure (insert (algebraMap B K w) (E:Set K))
     have hle₁ : E≤E₁':= fun x hx=>Subfield.subset_closure (mem_insert_of_mem _ hx)
     obtain ⟨E₂,hle₂,d₂,hmemL,ha₂,hm₂,hres₂⟩:=ih E₁' d₁ ha₁ hm₁
     refine ⟨E₂,hle₁.trans hle₂,d₂,?_,ha₂,hm₂,fun a=>(hres₂ ⟨a.1,hle₁ a.2⟩).trans (hres₁ a)⟩
     intro x hx;rcases List.mem_cons.mp hx with rfl | hxL
     · exact hle₂ (Subfield.subset_closure (Set.mem_insert _ _))
     · exact hmemL x hxL
 let E₀:=Subfield.closure (insert (algebraMap B K b₀) (E₁:Set K))
 obtain ⟨Ef,hE₀f,df,hSf,hdf_add,hdf_mul,hdf_res⟩ :=
   hext_list S.toList E₀ d₀ hd₀_add hd₀_mul
 have hE₁₀ : E₁≤E₀:= fun x hx=>Subfield.subset_closure (mem_insert_of_mem _ hx)
 have hB_in_Ef : ∀ b : B,algebraMap B K b∈Ef:=by
   let A0 : Subalgebra k B :=
     { carrier:={b:B | algebraMap B K b∈Ef}
       zero_mem':=by simp
       one_mem':=by simp
       add_mem':= fun ha hb=>by change _∈Ef;rw[map_add];exact Ef.add_mem ha hb
       mul_mem':= fun ha hb=>by change _∈Ef;rw[map_mul];exact Ef.mul_mem ha hb
       algebraMap_mem':= fun c=>hE₀f (hE₁₀ (Subfield.subset_closure
         ⟨algebraMap k B c,B₁.algebraMap_mem c,rfl⟩)) }
   have htop : A0 = ⊤ := top_unique (hS ▸ Algebra.adjoin_le fun s hs =>
     hSf s (Finset.mem_toList.mpr hs))
   intro b;exact (show b∈A0 from htop.symm ▸ Algebra.mem_top)
 have hdf_B₁ : ∀ b∈B₁,df ⟨algebraMap B K b,hB_in_Ef b⟩=0:= fun b hb=>by
   have hmem : algebraMap B K b∈E₁:=Subfield.subset_closure ⟨b,hb,rfl⟩
   exact (hdf_res ⟨_,hE₁₀ hmem⟩).trans (hd₀_E₁ ⟨_,hmem⟩)
 let D : Derivation k B K :=
   { toFun:= fun b=>df ⟨algebraMap B K b,hB_in_Ef b⟩
     map_add':= fun a b=>by
       have : (⟨algebraMap B K (a+b),hB_in_Ef (a+b)⟩ : Ef) =
           ⟨algebraMap B K a,hB_in_Ef a⟩+⟨algebraMap B K b,hB_in_Ef b⟩ :=
         Subtype.ext (map_add _ a b)
       rw[this,hdf_add]
     map_smul':= fun c a=>by
       have hc0 : df ⟨algebraMap B K (algebraMap k B c),hB_in_Ef _⟩=0 :=
         hdf_B₁ _ (B₁.algebraMap_mem c)
       have heq : (⟨algebraMap B K (c• a),hB_in_Ef (c• a)⟩ : Ef) =
           ⟨algebraMap B K (algebraMap k B c),hB_in_Ef _⟩*⟨algebraMap B K a,hB_in_Ef a⟩ :=
         Subtype.ext (show algebraMap B K (c• a) =
             algebraMap B K (algebraMap k B c)* algebraMap B K a by
           rw[smul_def,map_mul])
       exact (hdf_mul ⟨algebraMap B K (algebraMap k B c),hB_in_Ef _⟩
         ⟨algebraMap B K a,hB_in_Ef a⟩) |> fun hm=>by
         have : df ⟨algebraMap B K (c• a),hB_in_Ef (c• a)⟩ =
             df (⟨algebraMap B K (algebraMap k B c),hB_in_Ef _⟩ *
               ⟨algebraMap B K a,hB_in_Ef a⟩):=congrArg df heq
         rw[this,hm,hc0,mul_zero,add_zero,smul_def];rfl
     map_one_eq_zero':=hdf_B₁ 1 B₁.one_mem
     leibniz':= fun a b=>by
       have : (⟨algebraMap B K (a*b),hB_in_Ef (a*b)⟩ : Ef) =
           ⟨algebraMap B K a,hB_in_Ef a⟩*⟨algebraMap B K b,hB_in_Ef b⟩ :=
         Subtype.ext (map_mul _ a b)
       change df ⟨algebraMap B K (a*b),_⟩= a•df _+b•df _
       rw[this,hdf_mul];simp[smul_def] }
 have hD0 : D=0:=hno D hdf_B₁
 have hDb₀ : D b₀=1 :=
   (hdf_res ⟨algebraMap B K b₀,Subfield.subset_closure (Set.mem_insert _ _)⟩).trans
     (hd₀_b₀ hnot)
 rw[hD0] at hDb₀;exact one_ne_zero hDb₀.symm
private lemma q67 {k B:Type u} [Field k] [CharZero k]
   [CommRing B] [IsDomain B] [Algebra k B] (B₁:Subalgebra k B) (halg:∀ b : B,IsAlgebraic
     (Subfield.closure (algebraMap B (FractionRing B) '' (B₁:Set B)))
     (algebraMap B (FractionRing B) b)) (δ : Derivation k B B) (hδB₁ : ∀ b∈B₁,δ b=0) : δ = 0:=by
 classical
 let K:=FractionRing B
 have hinj : Injective (algebraMap B K):=IsFractionRing.injective B K
 have hsub : ∀ z∈Subring.closure (algebraMap B K '' (B₁:Set B)),∃ a∈B₁,algebraMap B K a=z :=
   fun z hz=>Subring.closure_induction (fun _ ⟨a,ha,e⟩=>⟨a,ha,e⟩)
     ⟨0,B₁.zero_mem,map_zero _⟩ ⟨1,B₁.one_mem,map_one _⟩
     (fun _ _ _ _ ⟨a,ha,ea⟩ ⟨c,hc,ec⟩=>⟨a+c,B₁.add_mem ha hc,by rw[map_add,ea,ec]⟩)
     (fun _ _ ⟨a,ha,ea⟩=>⟨-a,B₁.neg_mem ha,by rw[map_neg,ea]⟩)
     (fun _ _ _ _ ⟨a,ha,ea⟩ ⟨c,hc,ec⟩=>⟨a*c,B₁.mul_mem ha hc,by rw[map_mul,ea,ec]⟩) hz
 have hex : ∀ b : B,∃ n : ℕ,∃ p : Polynomial B,p≠0∧p.natDegree= n ∧
     (∀ i,p.coeff i∈B₁)∧Polynomial.aeval b p=0:= fun b=>by
   obtain ⟨q,hq0,hqb⟩:=halg b
   have hcd : ∀ i,∃ d∈B₁,d≠0∧∃ a∈B₁,
       (q.coeff i).1* algebraMap B K d= algebraMap B K a:= fun i=>by
     have hmc:=Subfield.mem_closure_iff.mp (q.coeff i).2
     obtain ⟨u,hu,v,hv,huv⟩:=hmc
     by_cases hv0 : v=0
     · exact ⟨1,B₁.one_mem,one_ne_zero,0,B₁.zero_mem,by rw[← huv,hv0];simp⟩
     obtain ⟨a,ha,ea⟩:=hsub u hu;obtain ⟨d,hd,ed⟩:=hsub v hv
     exact ⟨d,hd,fun h=>hv0 (by simp[← ed,h]),a,ha,
       by rw[← huv,ed,ea,div_mul_cancel₀ _ hv0]⟩
   choose d hd hd0 a ha had using hcd
   let S:=Finset.range (q.natDegree+1)
   let D : B:=∏ i∈S,d i
   have hD0 : D≠0:=prod_ne_zero_iff.mpr fun i _=>hd0 i
   let p : Polynomial B:=∑ i∈S,Polynomial.monomial i (a i*∏ j∈S.erase i,d j)
   have hpc : ∀ i,p.coeff i=if i∈S then a i*∏ j∈S.erase i,d j else 0:= fun i=>by
     simp[p,finsetSum_coeff,coeff_monomial]
   have hpe : ∀ i∈S,algebraMap B K (p.coeff i)=(q.coeff i).1* algebraMap B K D:= fun i hi=>by
     rw[hpc,if_pos hi,map_mul,← had i,mul_assoc,← map_mul,mul_prod_erase S d hi]
   have hp0 : p≠0:= fun h=>hq0 <| Polynomial.ext fun i=>Subtype.ext <| by
     by_cases hi : i∈S
     · have:=hpe i hi;rw[h,coeff_zero,map_zero] at this
       exact (mul_eq_zero.mp this.symm).resolve_right (fun h0=>hD0 (hinj (by simpa using h0)))
     · exact congrArg Subtype.val (coeff_eq_zero_of_natDegree_lt (by simp[S] at hi;omega))
   refine ⟨p.natDegree,p,hp0,rfl,fun i => ?_,hinj ?_⟩
   · rw[hpc];split_ifs with hi
     · exact B₁.mul_mem (ha i) (B₁.prod_mem fun j _=>hd j)
     · exact B₁.zero_mem
   · have hle : p.natDegree < q.natDegree+1:= lt_succ_of_le
       (natDegree_le_iff_coeff_eq_zero.mpr fun i hi=>by
         rw[hpc,if_neg (by simp[S];omega)])
     rw[map_zero,aeval_def,Polynomial.eval₂_eq_sum_range' (f:= algebraMap B B) hle,
       map_sum]
     have h0:=congrArg (fun x:K=>x* algebraMap B K D) hqb
     simp only [zero_mul] at h0;rw[← h0,aeval_eq_sum_range,sum_mul]
     refine sum_congr rfl fun i hi => ?_
     change algebraMap B K (p.coeff i*b ^ i)=(q.coeff i).1*(algebraMap B K b) ^ i*_
     rw[map_mul,hpe i hi,map_pow];ring
 ext b;change δ b=0
 let n:=Nat.find (hex b)
 obtain ⟨p,hp0,hpn,hpB,hpb⟩:=Nat.find_spec (hex b)
 change p.natDegree= n at hpn
 have hn1 : 1≤ n:=by
   by_contra h;rw[Polynomial.eq_C_of_natDegree_eq_zero (p:=p) (by omega)] at hpb hp0
   simp only [Polynomial.aeval_C,Algebra.algebraMap_self,RingHom.id_apply] at hpb
   exact hp0 (by simp[hpb])
 have hder : δ (Polynomial.aeval b p)=Polynomial.aeval b (derivative p) * δ b:=by
   rw[aeval_eq_sum_range,map_sum,Polynomial.derivative_apply,Polynomial.sum,
     map_sum,sum_mul]
   have hs : ∀ i,δ (p.coeff i•b ^ i) =
       Polynomial.aeval b (Polynomial.C (p.coeff i*(i:B))*Polynomial.X ^ (i - 1)) * δ b :=
     fun i=>by
       rw[smul_eq_mul,Derivation.leibniz,hδB₁ _ (hpB i),smul_zero,add_zero,
         leibniz_pow,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
         Algebra.algebraMap_self,RingHom.id_apply,nsmul_eq_mul];simp[smul_eq_mul];ring
   simp_rw[hs];symm;refine sum_subset (fun i hi=>mem_range.mpr
     (lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))) fun i _ hi => ?_
   rw[Polynomial.notMem_support_iff.mp hi,zero_mul,map_zero,zero_mul,map_zero,zero_mul]
 rw[hpb,map_zero] at hder
 refine (mul_eq_zero.mp hder.symm).resolve_left fun hd0 => ?_
 have hc0 : (n:B)≠0:= fun h=>(show n≠0 by omega) <| cast_injective (R:=k) <|
   algebraMap_injective k B (by simpa using h)
 have hdp0 : derivative p≠0:= fun h=>by
   have:=congrArg (fun r=>Polynomial.coeff r (n - 1)) h
   rw[coeff_zero,coeff_derivative,show n - 1+1= n by omega,
     show ((n - 1 : ℕ) : B)+1=(n:B) by
       rw[← cast_succ];exact congrArg Nat.cast (show n - 1+1= n by omega)] at this
   exact mul_ne_zero (by rw[← hpn];exact leadingCoeff_ne_zero.mpr hp0) hc0 this
 have hlt : (derivative p).natDegree < n:=by
   rw[← hpn];exact Polynomial.natDegree_derivative_lt (by omega)
 exact Nat.find_min (hex b) hlt ⟨_,hdp0,rfl,fun i=>by
   rw[coeff_derivative,← cast_succ]
   exact B₁.mul_mem (hpB _) (B₁.natCast_mem _),hd0⟩
private lemma q68 {k V:Type u} [Field k] [IsAlgClosed k]
   [AddCommGroup V] [Module k V] [Module.Finite k V] (T:Module.End k V) : let d:= finrank k V
   ∃ S : Finset k,⨆ c∈S,LinearMap.ker ((T - c•(1:Module.End k V)) ^ d) = ⊤ := by
 classical
 intro d;let b:= finBasis k V
 have hmem : ∀ i,b i ∈ ⨆ c : k,Module.End.maxGenEigenspace T c:= fun i=>by
   rw[Module.End.iSup_maxGenEigenspace_eq_top T];trivial
 have hfin : ∀ i,∃ S : Finset k,b i ∈ ⨆ c∈S,Module.End.maxGenEigenspace T c:= fun i =>
   Submodule.mem_iSup_iff_exists_finset.mp (hmem i)
 refine ⟨Finset.univ.biUnion fun i=>(hfin i).choose,top_unique ?_⟩
 rw[← b.span_eq,Submodule.span_le];rintro _ ⟨i,rfl⟩
 have hle : (⨆ c∈(hfin i).choose,Module.End.maxGenEigenspace T c) ≤
     ⨆ c∈Finset.univ.biUnion (fun j=>(hfin j).choose),
       LinearMap.ker ((T - c•(1:Module.End k V)) ^ d) :=
   iSup₂_mono' fun c hc=>⟨c,mem_biUnion.mpr ⟨i,mem_univ i,hc⟩,by
     rw[← Module.End.genEigenspace_nat,Module.End.maxGenEigenspace_eq_genEigenspace_finrank]⟩
 exact hle (hfin i).choose_spec
private lemma q69 {k W:Type u} [Field k] [AddCommGroup W] [Module k W]
   (f:Module.End k W) {S:Finset k} {v:k→W} {N:ℕ}
   (hv:∀ c∈S,((f - c•(1:Module.End k W)) ^ N) (v c)=0)
   (hsum:∑ c∈S,v c=0) : ∀ c∈S,v c=0:=by
 classical
 intro c hc
 by_cases hN0 : N=0
 · subst hN0;simpa using hv c hc
 let P : Polynomial k:=∏ a∈S.erase c,(Polynomial.X - Polynomial.C a) ^ N
 let Q : Polynomial k:=(Polynomial.X - Polynomial.C c) ^ N
 have hcop : IsCoprime P Q:=IsCoprime.prod_left fun a ha =>
   IsCoprime.pow (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
     (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase ha))))
 rcases hcop with ⟨u,w,huw⟩
 have hkill_other : ∀ a∈S.erase c,(Polynomial.aeval f P) (v a)=0:= fun a ha=>by
   rcases Finset.dvd_prod_of_mem (fun b=>(Polynomial.X - Polynomial.C b) ^ N) ha with ⟨r,hr⟩
   change (Polynomial.aeval f (∏ i∈S.erase c,(Polynomial.X - Polynomial.C i) ^ N)) (v a)=0
   rw[hr,mul_comm,map_mul,mul_apply]
   have hev : Polynomial.aeval f ((Polynomial.X - Polynomial.C a) ^ N)=(f - a•1) ^ N:=by
     rw[map_pow,map_sub,Polynomial.aeval_X,Polynomial.aeval_C];rfl
   rw[hev,hv a (Finset.mem_of_mem_erase ha),map_zero]
 have hPv : (Polynomial.aeval f P) (v c)=0:=by
   have h0:=congrArg (Polynomial.aeval f P) hsum
   rw[map_zero,map_sum,← Finset.add_sum_erase _ _ hc,
     sum_eq_zero hkill_other,add_zero] at h0
   exact h0
 have hQv : (Polynomial.aeval f Q) (v c)=0:=by
   have hev : Polynomial.aeval f Q=(f - c•1) ^ N:=by
     simp only [Q,map_pow,map_sub,Polynomial.aeval_X,Polynomial.aeval_C];rfl
   rw[hev,hv c hc]
 have h1:=congrArg (fun g:Module.End k W=>g (v c)) (congrArg (Polynomial.aeval f) huw)
 simp only [map_add,map_mul,map_one,LinearMap.add_apply,mul_apply,
   Module.End.one_apply,hPv,hQv,map_zero,add_zero] at h1
 exact h1.symm
private lemma q70 {k B:Type u} [CommRing k] [CommRing B] [Algebra k B]
   (δ : Derivation k B B) (c₁ c₂:k) (n:ℕ) (a b:B) :
   ((δ.toLinearMap - (c₁+c₂)•(1:Module.End k B)) ^ n) (a*b) =
     ∑ j∈Finset.range (n+1),(n.choose j : k) •
       ((((δ.toLinearMap - c₁•1) ^ j) a)*(((δ.toLinearMap - c₂•1) ^ (n - j)) b)):=by
 let L₁ : Module.End k B := δ.toLinearMap - c₁•1
 let L₂ : Module.End k B := δ.toLinearMap - c₂•1
 let L₁₂ : Module.End k B := δ.toLinearMap - (c₁+c₂)•1
 have hstep1 : ∀ x y : B,L₁₂ (x*y)=L₁ x*y+x*L₂ y:= fun x y=>by
   change δ (x*y) - (c₁+c₂)•(x*y)=(δ x - c₁•x)*y+x*(δ y - c₂•y)
   rw[δ.leibniz,smul_eq_mul,smul_eq_mul,add_smul,sub_mul,mul_sub,smul_mul_assoc,
     mul_smul_comm,mul_comm y (δ x)]
   abel
 change (L₁₂ ^ n) (a*b)=∑ j∈Finset.range (n+1),
   (n.choose j : k)•(((L₁ ^ j) a)*((L₂ ^ (n - j)) b))
 induction n with
 | zero=>simp
 | succ n ih =>
   rw[pow_succ',mul_apply,ih,map_sum]
   have hterm : ∀ j∈Finset.range (n+1),
       L₁₂ ((n.choose j : k)•(((L₁ ^ j) a)*((L₂ ^ (n - j)) b))) =
       (n.choose j : k)•(((L₁ ^ (j+1)) a)*((L₂ ^ (n - j)) b)) +
       (n.choose j : k)•(((L₁ ^ j) a)*((L₂ ^ (n+1 - j)) b)):= fun j hj=>by
     have hle : j≤ n:=Nat.lt_succ_iff.mp (mem_range.mp hj)
     rw[map_smul,hstep1,smul_add,← mul_apply,← pow_succ',
       ← mul_apply,← pow_succ',show n - j+1= n+1 - j by omega]
   rw[sum_congr rfl hterm,sum_add_distrib]
   conv_lhs=>arg 1;rw[sum_range_succ]
   conv_lhs=>arg 2;rw[sum_range_succ']
   conv_rhs=>rw[sum_range_succ,sum_range_succ']
   simp only [Nat.choose_self,Nat.sub_self,pow_zero,Module.End.one_apply,
     Nat.choose_zero_right,Nat.sub_zero,cast_one,one_smul]
   have hmid : ∑ x∈Finset.range n,
       ((n.choose x : k)•(((L₁ ^ (x+1)) a)*((L₂ ^ (n - x)) b)) +
        (n.choose (x+1) : k)•(((L₁ ^ (x+1)) a)*((L₂ ^ (n+1 - (x+1))) b))) =
     ∑ x∈Finset.range n,
       (((n+1).choose (x+1) : k) •
         (((L₁ ^ (x+1)) a)*((L₂ ^ (n+1 - (x+1))) b))) :=
     sum_congr rfl fun x _=>by
       rw[Nat.succ_sub_succ_eq_sub,← add_smul,← cast_add,Nat.choose_succ_succ]
   rw[← hmid,sum_add_distrib];abel
private lemma q71 {k B:Type u}
   [Field k] [IsAlgClosed k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B] (B₁:Subalgebra k B)
   (halg:∀ b : B,IsAlgebraic (Subfield.closure (algebraMap B (FractionRing B) '' (B₁:Set B)))
     (algebraMap B (FractionRing B) b)) (δ : Derivation k B B)
   (hloc:∀ b : B,∃ W : Submodule k B,Module.Finite k W∧b∈W∧∀ w∈W,δ w∈W)
   (hB₁_eig:B₁≤ adjoin k {b:B | ∃ c : k,δ b=c•b}) :
   ∀ b : B,∃ (S:Finset k) (v:k→B),(∀ c∈S,δ (v c)=c• v c)∧b=∑ c∈S,v c:=by
 classical
 let IsGen (c:k) (x:B) : Prop :=
   ∃ N : ℕ,((δ.toLinearMap - c•(1:Module.End k B)) ^ N) x=0
 have hgen_zero : ∀ c : k,IsGen c 0:= fun c =>
   ⟨0,by simp⟩
 have hgen_pow_le : ∀ {c:k} {x:B} {N M:ℕ},
     ((δ.toLinearMap - c•(1:Module.End k B)) ^ N) x=0 →
     N≤M→((δ.toLinearMap - c•(1:Module.End k B)) ^ M) x=0:= fun hN hle=>by
   rw[← Nat.add_sub_of_le hle,add_comm,pow_add,mul_apply,hN,map_zero]
 have hgen_add : ∀ {c:k} {x y:B},IsGen c x→IsGen c y→IsGen c (x+y) :=
   fun ⟨N₁,h₁⟩ ⟨N₂,h₂⟩=>⟨max N₁ N₂,by
     rw[map_add,hgen_pow_le h₁ (le_max_left _ _),hgen_pow_le h₂ (le_max_right _ _),add_zero]⟩
 have hgen_neg : ∀ {c:k} {x:B},IsGen c x→IsGen c (-x) :=
   fun ⟨N,h⟩=>⟨N,by rw[map_neg,h,neg_zero]⟩
 have hgen_smul : ∀ {c:k} (r:k) {x:B},IsGen c x→IsGen c (r•x):=by
   rintro c r x ⟨N,h⟩;exact ⟨N,by rw[map_smul,h,smul_zero]⟩
 have hgen_mul : ∀ {c₁ c₂:k} {x y:B},IsGen c₁ x→IsGen c₂ y→IsGen (c₁+c₂) (x*y) :=
   fun ⟨N₁,h₁⟩ ⟨N₂,h₂⟩=>⟨N₁+N₂,by
     rw[q70]
     refine sum_eq_zero fun j _ => ?_
     by_cases hj : N₁≤j
     · rw[hgen_pow_le h₁ hj,zero_mul,smul_zero]
     · rw[hgen_pow_le h₂ (by omega),mul_zero,smul_zero]⟩
 have hdecomp : ∀ b : B,∃ (S:Finset k) (v:k→B),
     (∀ c∈S,IsGen c (v c))∧b=∑ c∈S,v c:= fun b=>by
   obtain ⟨W,hWfin,hbW,hWinv⟩:=hloc b
   let TW : Module.End k W := δ.toLinearMap.restrict hWinv
   obtain ⟨S,hS⟩:=q68 TW
   let d:= finrank k W
   have hmem : (⟨b,hbW⟩ : W) ∈ ⨆ c∈S,LinearMap.ker ((TW - c•1) ^ d) :=
     hS.symm ▸ mem_top
   have hsup_sum : ∀ (T:Finset k) (w:W),
       w ∈ ⨆ c∈T,LinearMap.ker ((TW - c•1) ^ d) →
       ∃ u : k→W,(∀ c∈T,((TW - c•1) ^ d) (u c)=0)∧w=∑ c∈T,u c:=by
     intro T;induction T using Finset.induction_on with
     | empty=>intro w hw;simp at hw;exact ⟨fun _=>0,by simp,by simp[hw]⟩
     | @insert a T ha ih =>
       intro w hw
       rw[Finset.iSup_insert,mem_sup] at hw
       rcases hw with ⟨wa,hwa,wT,hwT,rfl⟩
       obtain ⟨u,hu,rfl⟩:=ih wT hwT
       refine ⟨fun c=>if c= a then wa else u c,fun c hc => ?_,?_⟩
       · rcases Finset.mem_insert.mp hc with hca | hcT
         · subst hca;simpa using hwa
         · dsimp only;rw[if_neg (show c≠ a from fun h=>ha (h ▸ hcT))];exact hu c hcT
       · rw[Finset.sum_insert ha,if_pos rfl]
         congr 1
         exact sum_congr rfl fun c hc =>
           (if_neg (show c≠ a from fun h=>ha (h ▸ hc))).symm
   obtain ⟨u,hu,hbu⟩:=hsup_sum S ⟨b,hbW⟩ hmem
   have hpow_coe : ∀ (c:k) (n:ℕ) (w:W),
       (((TW - c•1) ^ n) w).1=((δ.toLinearMap - c•(1:Module.End k B)) ^ n) w.1:=by
     intro c n;induction n with
     | zero=>intro _;rfl
     | succ n ihn =>
       intro w;rw[pow_succ',pow_succ',mul_apply,mul_apply,
         LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply]
       change δ (((TW - c•1) ^ n) w).1 - c•(((TW - c•1) ^ n) w).1=_
       rw[ihn];rfl
   exact ⟨S,fun c=>(u c).1,fun c hc=>⟨d,by rw[← hpow_coe,hu c hc];rfl⟩,
     by have h0:=congrArg Subtype.val hbu;rwa[coe_finsetSum] at h0⟩
 have huniq : ∀ (S₁ S₂:Finset k) (v₁ v₂:k→B),
     (∀ c∈S₁,IsGen c (v₁ c))→(∀ c∈S₂,IsGen c (v₂ c)) →
     ∑ c∈S₁,v₁ c=∑ c∈S₂,v₂ c →
     ∑ c∈S₁,c• v₁ c=∑ c∈S₂,c• v₂ c:=by
   intro S₁ S₂ v₁ v₂ h₁ h₂ heq
   let S:=S₁ ∪ S₂
   let u : k→B:= fun c=>(if c∈S₁ then v₁ c else 0) - (if c∈S₂ then v₂ c else 0)
   have hu_gen : ∀ c∈S,IsGen c (u c):= fun c _=>by
     dsimp only [u];rw[sub_eq_add_neg]
     refine hgen_add ?_ (hgen_neg ?_)
     · by_cases h : c∈S₁
       · rw[if_pos h];exact h₁ c h
       · rw[if_neg h];exact hgen_zero c
     · by_cases h : c∈S₂
       · rw[if_pos h];exact h₂ c h
       · rw[if_neg h];exact hgen_zero c
   let N : ℕ:=S.attach.sup (fun c=>Classical.choose (hu_gen c.1 c.2))
   have huN : ∀ c∈S,((δ.toLinearMap - c•1) ^ N) (u c)=0:= fun c hc =>
     hgen_pow_le (choose_spec (hu_gen c hc))
       (Finset.le_sup (f:= fun x : {x // x∈S}=>Classical.choose (hu_gen x.1 x.2))
         (Finset.mem_attach S ⟨c,hc⟩))
   have hsum0 : ∑ c∈S,u c=0:=by
     simp only [u,sum_sub_distrib]
     have e₁ : ∑ c∈S,(if c∈S₁ then v₁ c else 0)=∑ c∈S₁,v₁ c:=by
       rw[← sum_subset Finset.subset_union_left
         (fun c _ hc=>if_neg hc)]
       exact sum_congr rfl fun c hc=>if_pos hc
     have e₂ : ∑ c∈S,(if c∈S₂ then v₂ c else 0)=∑ c∈S₂,v₂ c:=by
       rw[← sum_subset Finset.subset_union_right
         (fun c _ hc=>if_neg hc)]
       exact sum_congr rfl fun c hc=>if_pos hc
     rw[e₁,e₂,heq,sub_self]
   have hu0:=q69 δ.toLinearMap huN hsum0
   have hcsum : ∑ c∈S,c•u c=0 :=
     sum_eq_zero fun c hc=>by rw[hu0 c hc,smul_zero]
   simp only [u,smul_sub,sum_sub_distrib,smul_ite,smul_zero] at hcsum
   have e₁ : ∑ c∈S,(if c∈S₁ then c• v₁ c else 0)=∑ c∈S₁,c• v₁ c:=by
     rw[← sum_subset Finset.subset_union_left (fun c _ hc=>if_neg hc)]
     exact sum_congr rfl fun c hc=>if_pos hc
   have e₂ : ∑ c∈S,(if c∈S₂ then c• v₂ c else 0)=∑ c∈S₂,c• v₂ c:=by
     rw[← sum_subset Finset.subset_union_right (fun c _ hc=>if_neg hc)]
     exact sum_congr rfl fun c hc=>if_pos hc
   rw[e₁,e₂] at hcsum;exact sub_eq_zero.mp hcsum
 let δsFun : B→B:= fun b =>
   let S:=Classical.choose (hdecomp b)
   let v:=Classical.choose (choose_spec (hdecomp b))
   ∑ c∈S,c• v c
 have hδs_eq : ∀ (b:B) (S:Finset k) (v:k→B),
     (∀ c∈S,IsGen c (v c))→ b=∑ c∈S,v c → δsFun b=∑ c∈S,c• v c :=
   fun b S v hv hb=>by
     have hs:=choose_spec (choose_spec (hdecomp b))
     exact huniq _ S _ v hs.1 hv (hs.2.symm.trans hb)
 have hδs_gen : ∀ (c:k) (x:B),IsGen c x → δsFun x=c•x:= fun c x hx=>by
   simpa using hδs_eq x {c} (fun _=>x) (by simpa using hx) (by simp)
 have hδs_add : ∀ a b : B,δsFun (a+b) = δsFun a + δsFun b:= fun a b=>by
   obtain ⟨S₁,v₁,h₁,rfl⟩:=hdecomp a;obtain ⟨S₂,v₂,h₂,rfl⟩:=hdecomp b
   rw[hδs_eq _ S₁ v₁ h₁ rfl,hδs_eq _ S₂ v₂ h₂ rfl]
   let S:=S₁ ∪ S₂
   let v : k→B:= fun c=>(if c∈S₁ then v₁ c else 0)+(if c∈S₂ then v₂ c else 0)
   have hv : ∀ c∈S,IsGen c (v c):= fun c _=>hgen_add
     (by by_cases h:c∈S₁ <;> [rw[if_pos h];rw[if_neg h]] <;> [exact h₁ c h;exact hgen_zero c])
     (by by_cases h:c∈S₂ <;> [rw[if_pos h];rw[if_neg h]] <;> [exact h₂ c h;exact hgen_zero c])
   have hsum : ∑ c∈S₁,v₁ c+∑ c∈S₂,v₂ c=∑ c∈S,v c:=by
     simp only [v,sum_add_distrib]
     congr 1
     · symm;rw[← sum_subset Finset.subset_union_left (fun c _ hc=>if_neg hc)]
       exact sum_congr rfl fun c hc=>if_pos hc
     · symm;rw[← sum_subset Finset.subset_union_right (fun c _ hc=>if_neg hc)]
       exact sum_congr rfl fun c hc=>if_pos hc
   rw[hδs_eq _ S v hv hsum]
   simp only [v,smul_add,sum_add_distrib,smul_ite,smul_zero]
   congr 1
   · rw[← sum_subset Finset.subset_union_left (fun c _ hc=>if_neg hc)]
     exact sum_congr rfl fun c hc=>if_pos hc
   · rw[← sum_subset Finset.subset_union_right (fun c _ hc=>if_neg hc)]
     exact sum_congr rfl fun c hc=>if_pos hc
 have hδs_smul : ∀ (r:k) (a:B),δsFun (r• a)=r • δsFun a:= fun r a=>by
   obtain ⟨S,v,hv,rfl⟩:=hdecomp a
   rw[hδs_eq _ S v hv rfl,
     hδs_eq _ S (fun c=>r• v c) (fun c hc=>hgen_smul r (hv c hc)) (smul_sum),
     smul_sum]
   exact sum_congr rfl fun c _=>smul_comm c r (v c)
 have hδs_mul : ∀ a b : B,δsFun (a*b)= a * δsFun b+b * δsFun a:= fun a b=>by
   obtain ⟨S₁,v₁,h₁,rfl⟩:=hdecomp a;obtain ⟨S₂,v₂,h₂,rfl⟩:=hdecomp b
   rw[hδs_eq _ S₁ v₁ h₁ rfl,hδs_eq _ S₂ v₂ h₂ rfl,sum_mul]
   simp_rw[mul_sum]
   have hlin : ∀ (T:Finset (k × k)) (f:k × k→B),
       δsFun (∑ p∈T,f p)=∑ p∈T,δsFun (f p):= fun T f=>by
     induction T using Finset.induction_on with
     | empty=>simpa using hδs_gen 0 0 (hgen_zero 0)
     | @insert p T hp ih=>rw[Finset.sum_insert hp,Finset.sum_insert hp,hδs_add,ih]
   rw[← Finset.sum_product',hlin,
     Finset.sum_product' S₁ S₂ (fun c₁ c₂ => δsFun (v₁ c₁* v₂ c₂))]
   have hstep : ∀ c₁∈S₁,∀ c₂∈S₂,
       δsFun (v₁ c₁* v₂ c₂)= v₁ c₁*(c₂• v₂ c₂)+ v₂ c₂*(c₁• v₁ c₁) :=
     fun c₁ hc₁ c₂ hc₂=>by
       rw[hδs_gen (c₁+c₂) _ (hgen_mul (h₁ c₁ hc₁) (h₂ c₂ hc₂)),add_smul,
         mul_smul_comm,mul_smul_comm,mul_comm (v₂ c₂) (v₁ c₁),add_comm]
   trans (∑ c₁∈S₁,∑ c₂∈S₂,(v₁ c₁*(c₂• v₂ c₂)+ v₂ c₂*(c₁• v₁ c₁)))
   · exact sum_congr rfl fun c₁ hc₁ =>
       sum_congr rfl fun c₂ hc₂=>hstep c₁ hc₁ c₂ hc₂
   · simp_rw[sum_add_distrib]
     have ea : ∑ c₁∈S₁,∑ c₂∈S₂,v₁ c₁*(c₂• v₂ c₂) =
         ∑ c₂∈S₂,(∑ c₁∈S₁,v₁ c₁)*(c₂• v₂ c₂):=by
       rw[sum_comm];exact sum_congr rfl fun _ _=>(sum_mul _ _ _).symm
     have eb : ∑ c₁∈S₁,∑ c₂∈S₂,v₂ c₂*(c₁• v₁ c₁) =
         ∑ c₁∈S₁,(∑ c₂∈S₂,v₂ c₂)*(c₁• v₁ c₁) :=
       sum_congr rfl fun _ _=>(sum_mul _ _ _).symm
     rw[ea,eb]
 let δn : Derivation k B B :=
   { toFun:= fun b => δ b - δsFun b
     map_add':= fun a b=>by rw[map_add,hδs_add];abel
     map_smul':= fun r a=>by
       change δ (r• a) - δsFun (r• a)=r•(δ a - δsFun a)
       rw[δ.map_smul,hδs_smul,smul_sub]
     map_one_eq_zero':=by
       have h1 : IsGen 0 1:=⟨1,by simp⟩
       change δ 1 - δsFun 1=0;rw[δ.map_one_eq_zero,hδs_gen 0 1 h1,zero_smul,sub_self]
     leibniz':= fun a b=>by
       change δ (a*b) - δsFun (a*b)= a•(δ b - δsFun b)+b•(δ a - δsFun a)
       rw[δ.leibniz,hδs_mul];simp only [smul_eq_mul];ring }
 have hδn_B₁ : ∀ b∈B₁,δn b=0:=by
   let K0 : Subalgebra k B :=
     { carrier:={b:B | δn b=0}
       zero_mem':= map_zero δn
       one_mem' := δn.map_one_eq_zero
       add_mem':= fun ha hb=>by change δn (_+_)=0;rw[map_add,ha,hb,add_zero]
       mul_mem':= fun ha hb=>by
         change δn (_*_)=0;rw[δn.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
       algebraMap_mem' := δn.map_algebraMap }
   have hle : B₁≤K0:=hB₁_eig.trans (Algebra.adjoin_le fun b ⟨c,hc⟩=>by
     have hg : IsGen c b:=⟨1,by simp[hc]⟩
     change δ b - δsFun b=0;rw[hc,hδs_gen c b hg,sub_self])
   intro b hb;exact hle hb
 have hδn0 : δn=0:=q67 B₁ halg δn hδn_B₁
 have hδ_eq : ∀ b : B,δ b = δsFun b:= fun b =>
   sub_eq_zero.mp (congrArg (fun D:Derivation k B B=>D b) hδn0)
 intro b
 obtain ⟨S,v,hv,hbv⟩:=hdecomp b
 refine ⟨S,v,fun c hc => ?_,hbv⟩
 rw[hδ_eq (v c),hδs_gen c (v c) (hv c hc)]
private lemma q72 {k V B:Type u} [Field k]
   [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup B] [Module k B]
   (T:Module.End k V) (δ : Module.End k B) (hdiag:∀ b : B,∃ (S:Finset k) (v:k→B),
     (∀ c∈S,δ (v c)=c• v c)∧b=∑ c∈S,v c)
   {p:ℕ} (ι : V →ₗ[k] (Fin p→B)) (hι_inj : Injective ι)
   (hι_int : ∀ (w:V) (i:Fin p),ι (T w) i = δ (ι w i)) :
   ∃ S : Finset k,⨆ c∈S,eigenspace T c = ⊤ := by
 classical
 have hpoly_kill : ∀ (S:Finset k) (v:k→B),
     (∀ c∈S,δ (v c)=c• v c) →
     (Polynomial.aeval δ (∏ c∈S,(Polynomial.X - Polynomial.C c))) (∑ c∈S,v c)=0:=by
   intro S v hv;rw[map_sum]
   refine sum_eq_zero fun c hc => ?_
   rcases Finset.dvd_prod_of_mem (fun a=>Polynomial.X - Polynomial.C a) hc with ⟨r,hr⟩
   rw[hr,mul_comm,map_mul,mul_apply,map_sub,Polynomial.aeval_X,
     Polynomial.aeval_C,LinearMap.sub_apply,Module.algebraMap_end_apply,hv c hc,sub_self,
     map_zero]
 have hinter_poly : ∀ (q:Polynomial k) (w:V) (i:Fin p),
     ι ((Polynomial.aeval T q) w) i=(Polynomial.aeval δ q) (ι w i):= fun q=>by
   induction q using Polynomial.induction_on' with
   | add q₁ q₂ h₁ h₂ =>
     intro w i;simp only [map_add,LinearMap.add_apply,Pi.add_apply,h₁,h₂]
   | monomial n a =>
     intro w i
     have hpow : ∀ m (u:V),ι ((T ^ m) u) i=(δ ^ m) (ι u i):= fun m=>by
       induction m with
       | zero=>intro _;rfl
       | succ m ihm =>
         intro u;rw[pow_succ',pow_succ',mul_apply,mul_apply,hι_int,ihm]
     simp only [Polynomial.aeval_monomial,Module.algebraMap_end_apply,mul_apply,
       map_smul,Pi.smul_apply,hpow]
 let d:= finrank k V
 let bV:= finBasis k V
 choose Sfn vfn hfn using fun (q:Fin d × Fin p)=>hdiag (ι (bV q.1) q.2)
 let S : Finset k:=Finset.univ.biUnion Sfn
 let P : Polynomial k:=∏ c∈S,(Polynomial.X - Polynomial.C c)
 have hPT : Polynomial.aeval T P=0:=by
   apply bV.ext;intro j
   apply hι_inj;rw[LinearMap.zero_apply,map_zero];ext i
   change ι ((Polynomial.aeval T P) (bV j)) i=0
   rw[hinter_poly]
   have hsub : Sfn (j,i) ⊆ S:=Finset.subset_biUnion_of_mem Sfn (mem_univ (j,i))
   have hdvd : (∏ c∈Sfn (j,i),(Polynomial.X - Polynomial.C c)) ∣ P :=
     Finset.prod_dvd_prod_of_subset _ _ _ hsub
   rcases hdvd with ⟨r,hr⟩
   rw[hr,mul_comm,map_mul,mul_apply,(hfn (j,i)).2,
     hpoly_kill _ _ (hfn (j,i)).1,map_zero]
 have hsqfree : ∀ (R:Finset k) (w:V),
     (Polynomial.aeval T (∏ c∈R,(Polynomial.X - Polynomial.C c))) w=0 →
     w ∈ ⨆ c∈R,eigenspace T c:=by
   intro R;induction R using Finset.induction_on with
   | empty=>intro w hw;simpa using hw
   | @insert a R ha ih =>
     intro w hw
     have hcop : IsCoprime (Polynomial.X - Polynomial.C a)
         (∏ c∈R,(Polynomial.X - Polynomial.C c)) :=
       IsCoprime.prod_right fun c hc=>Polynomial.isCoprime_X_sub_C_of_isUnit_sub
         (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h=>ha (h ▸ hc))))
     rcases hcop with ⟨u,v,huv⟩
     have hw_eq : w=(Polynomial.aeval T (u*(Polynomial.X - Polynomial.C a))) w +
         (Polynomial.aeval T (v*∏ c∈R,(Polynomial.X - Polynomial.C c))) w:=by
       rw[← LinearMap.add_apply,← map_add,huv,map_one,Module.End.one_apply]
     have h1 : (Polynomial.aeval T (u*(Polynomial.X - Polynomial.C a))) w ∈
         ⨆ c∈R,eigenspace T c:=ih _ (by
       rw[← mul_apply,← map_mul,
         show (∏ c∈R,(Polynomial.X - Polynomial.C c))*(u*(Polynomial.X - Polynomial.C a)) =
           u*∏ c∈insert a R,(Polynomial.X - Polynomial.C c) by
           rw[Finset.prod_insert ha];ring,
         map_mul,mul_apply,hw,map_zero])
     have h2 : (Polynomial.aeval T (v*∏ c∈R,(Polynomial.X - Polynomial.C c))) w ∈
         eigenspace T a:=by
       rw[mem_eigenspace_iff,← sub_eq_zero]
       have : (Polynomial.aeval T (Polynomial.X - Polynomial.C a))
           ((Polynomial.aeval T (v*∏ c∈R,(Polynomial.X - Polynomial.C c))) w)=0:=by
         rw[← mul_apply,← map_mul,
           show (Polynomial.X - Polynomial.C a)*(v*∏ c∈R,(Polynomial.X - Polynomial.C c)) =
             v*∏ c∈insert a R,(Polynomial.X - Polynomial.C c) by
             rw[Finset.prod_insert ha];ring,
           map_mul,mul_apply,hw,map_zero]
       simpa[map_sub,Polynomial.aeval_X,Polynomial.aeval_C,Module.algebraMap_end_apply]
         using this
     rw[hw_eq,Finset.iSup_insert]
     exact mem_sup.mpr ⟨_,h2,_,h1,add_comm _ _⟩
 refine ⟨S,eq_top_iff.mpr fun w _=>hsqfree S w (by rw[hPT];rfl)⟩
private lemma q73 {k V W:Type u} [Field k]
   [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {t:V ⊗[k] W}
   (h:∀ ψ : Module.Dual k W,(TensorProduct.rid k V) (ψ.lTensor V t)=0) : t=0:=by
 classical
 let b:=ofVectorSpace k W
 let e : V ⊗[k] W ≃ₗ[k] (Module.Basis.ofVectorSpaceIndex k W →₀ V) :=
   (TensorProduct.congr (LinearEquiv.refl k V) b.repr).trans
     ((TensorProduct.finsuppRight k k V k (Module.Basis.ofVectorSpaceIndex k W)).trans
       (Finsupp.mapRange.linearEquiv (TensorProduct.rid k V)))
 apply e.injective;rw[map_zero];ext i
 have hi : ∀ x : V ⊗[k] W,e x i=(TensorProduct.rid k V) ((b.coord i).lTensor V x):= fun x=>by
   induction x using TensorProduct.induction_on with
   | zero=>simp
   | tmul v w=>simp[e,coord_apply]
   | add x y hx hy=>simp[map_add,hx,hy]
 rw[hi t,h];rfl
private lemma q74 {k V W:Type u} [Field k]
   [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {t:V ⊗[k] W}
   (h:∀ ψ : Module.Dual k V,(TensorProduct.lid k W) (ψ.rTensor W t)=0) : t=0:=by
 apply (TensorProduct.comm k V W).injective;rw[map_zero]
 refine q73 fun ψ => ?_
 have heq : (TensorProduct.rid k W).toLinearMap ∘ₗ ψ.lTensor W ∘ₗ
     (TensorProduct.comm k V W).toLinearMap =
     (TensorProduct.lid k W).toLinearMap ∘ₗ ψ.rTensor W:=by
   apply TensorProduct.ext';intro v w;rfl
 exact congrArg (fun F=>F t) heq |>.trans (h ψ)
private lemma q75 {k A:Type u} [Field k] [CommRing A] [Algebra k A]
   (hsep:∀ a : A,(∀ g : A →ₐ[k] k,g a=0)→ a=0) {t:A ⊗[k] A} (ht:∀ g h : A →ₐ[k] k,
     Algebra.TensorProduct.lift g h (fun _ _=>Commute.all _ _) t=0) : t=0:=by
 refine q74 fun ψ => ?_
 apply hsep;intro h
 have h1 : ∀ g : A →ₐ[k] k,
     g ((TensorProduct.rid k A) (h.toLinearMap.lTensor A t))=0:= fun g=>by
   have heq : g.toLinearMap ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ h.toLinearMap.lTensor A =
       (Algebra.TensorProduct.lift g h (fun _ _=>Commute.all _ _)).toLinearMap:=by
     apply TensorProduct.ext';intro u v;simp[mul_comm]
   exact (congrArg (fun F=>F t) heq).trans (ht g h)
 have h2 : (TensorProduct.rid k A) (h.toLinearMap.lTensor A t)=0:=hsep _ h1
 have hsw : h.toLinearMap ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ ψ.rTensor A =
     ψ ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ h.toLinearMap.lTensor A:=by
   apply TensorProduct.ext';intro u v;simp[mul_comm]
 exact (congrArg (fun F=>F t) hsw).trans (by
   change ψ ((TensorProduct.rid k A) (h.toLinearMap.lTensor A t))=0;rw[h2,map_zero])
noncomputable def rSlice {k A:Type u} [CommRing k] [AddCommGroup A] [Module k A]
   [Coalgebra k A] (ψ : Module.Dual k A) : A →ₗ[k] A :=
 (TensorProduct.rid k A).toLinearMap ∘ₗ ψ.lTensor A ∘ₗ Coalgebra.comul
private lemma q76 {k A:Type u} [Field k] [AddCommGroup A] [Module k A]
   [Coalgebra k A] (a:A) : ∃ W : Submodule k A,Module.Finite k W∧ a∈W ∧
     ∀ w∈W,∀ ψ : Module.Dual k A,rSlice ψ w∈W:=by
 let f : Module.Dual k A →ₗ[k] A :=
   { toFun:= fun φ => rSlice φ a
     map_add':= fun φ₁ φ₂=>by
       change (TensorProduct.rid k A) ((φ₁ + φ₂).lTensor A (Coalgebra.comul a))=_
       rw[LinearMap.lTensor_add,LinearMap.add_apply,map_add];rfl
     map_smul':= fun c φ => by
       change (TensorProduct.rid k A) ((c • φ).lTensor A (Coalgebra.comul a))=_
       rw[LinearMap.lTensor_smul,LinearMap.smul_apply,map_smul];rfl }
 let W : Submodule k A:=LinearMap.range f
 have hfin : Module.Finite k W:=by
   obtain ⟨S,hS⟩ : ∃ S : Finset A,∀ φ : Module.Dual k A,
       (TensorProduct.rid k A) (φ.lTensor A (Coalgebra.comul a))∈Submodule.span k (S:Set A):=by
     classical
     refine TensorProduct.induction_on (Coalgebra.comul (R:=k) a)
       ⟨∅,fun _=>by simp⟩
       (fun u v=>⟨{u},fun φ => by
         simp only [lTensor_tmul,rid_tmul]
         exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩)
       (fun x y ⟨Sx,hx⟩ ⟨Sy,hy⟩=>⟨Sx ∪ Sy,fun φ => by
         rw[map_add,map_add]
         exact add_mem
           (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) (hx φ))
           (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) (hy φ))⟩)
   have hle : W≤Submodule.span k (S:Set A):=by rintro _ ⟨φ,rfl⟩;exact hS φ
   have : Module.Finite k (Submodule.span k (S:Set A)):=Module.Finite.span_of_finite k S.finite_toSet
   exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
 have haW : a∈W:=⟨Coalgebra.counit,by
   change (TensorProduct.rid k A) ((Coalgebra.counit (R:=k)).lTensor A (Coalgebra.comul a))= a
   rw[lTensor_counit_comul,rid_tmul,one_smul]⟩
 refine ⟨W,hfin,haW,?_⟩
 rintro _ ⟨φ,rfl⟩ ψ
 let φ' : Module.Dual k A :=
   (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map ψ φ ∘ₗ Coalgebra.comul
 refine ⟨φ',?_⟩
 change rSlice φ' a=rSlice ψ (rSlice φ a)
 let G : (A ⊗[k] A) ⊗[k] A →ₗ[k] A :=
   (TensorProduct.rid k A).toLinearMap ∘ₗ
     (TensorProduct.map ((TensorProduct.rid k A).toLinearMap ∘ₗ ψ.lTensor A) φ)
 have h1 : (TensorProduct.rid k A).toLinearMap ∘ₗ ψ.lTensor A ∘ₗ Coalgebra.comul ∘ₗ
     (TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A =
     G ∘ₗ Coalgebra.comul.rTensor A:=by
   apply TensorProduct.ext';intro u v
   change (TensorProduct.rid k A) (ψ.lTensor A (Coalgebra.comul (φ v•u))) =
     φ v•(TensorProduct.rid k A) (ψ.lTensor A (Coalgebra.comul u))
   rw[map_smul,map_smul,map_smul]
 have h2 : (TensorProduct.rid k A).toLinearMap ∘ₗ φ'.lTensor A =
     G ∘ₗ (TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ Coalgebra.comul.lTensor A:=by
   apply TensorProduct.ext';intro u v
   have htv : ∀ t : A ⊗[k] A,
       ((TensorProduct.lid k k) (TensorProduct.map ψ φ t))•u =
         G ((TensorProduct.assoc k A A A).symm (u ⊗ₜ[k] t)):= fun t=>by
     induction t using TensorProduct.induction_on with
     | zero=>simp
     | tmul v₁ v₂ =>
       change (ψ v₁ * φ v₂)•u = φ v₂•(ψ v₁•u)
       rw[← mul_smul,mul_comm]
     | add x y hx hy =>
       simp only [map_add,add_smul,tmul_add] at hx hy ⊢
       rw[hx,hy]
   exact htv (Coalgebra.comul v)
 have hkey : ((TensorProduct.rid k A).toLinearMap ∘ₗ ψ.lTensor A ∘ₗ Coalgebra.comul ∘ₗ
     (TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A) ∘ₗ Coalgebra.comul =
     ((TensorProduct.rid k A).toLinearMap ∘ₗ φ'.lTensor A) ∘ₗ Coalgebra.comul:=by
   rw[h1,h2]
   simp only [LinearMap.comp_assoc,← Coalgebra.coassoc_symm]
 exact (congrArg (fun F=>F a) hkey).symm
private lemma q77 {k A:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   [FiniteType k A] : ∃ (d:ℕ) (C Cinv:Matrix (Fin d) (Fin d) A),
     (∀ i j,Coalgebra.comul (R:=k) (C i j)=∑ l : Fin d,C i l ⊗ₜ[k] C l j) ∧
     (∀ i j,counitAlgHom k A (C i j)=(1:Matrix (Fin d) (Fin d) k) i j) ∧
     (∀ i j,Cinv i j=HopfAlgebra.antipode k (C i j))∧Cinv*C=1∧C*Cinv=1 ∧
     adjoin k (Set.range fun p : Fin d × Fin d=>C p.1 p.2) = ⊤ := by
 classical
 obtain ⟨S,hS⟩:=(inferInstance:FiniteType k A).out
 let Wf : A→Submodule k A:= fun s=>Classical.choose (q76 (k:=k) s)
 have hWf : ∀ s : A,Module.Finite k (Wf s)∧s∈Wf s ∧
     ∀ w∈Wf s,∀ ψ : Module.Dual k A,rSlice ψ w∈Wf s :=
   fun s=>choose_spec (q76 (k:=k) s)
 let V : Submodule k A := ⨆ s∈S,Wf s
 have hVfin : Module.Finite k V:=by
   have hle : ∀ T : Finset A,Module.Finite k (⨆ s∈T,Wf s : Submodule k A):= fun T=>by
     induction T using Finset.induction_on with
     | empty =>
       have hbot : (⨆ s∈(∅ : Finset A),Wf s : Submodule k A) = ⊥ := by simp
       rw[hbot];infer_instance
     | @insert a T _ ih =>
       rw[Finset.iSup_insert]
       have:=(hWf a).1
       exact Submodule.finiteDimensional_sup (Wf a) _
   exact hle S
 have hVinv : ∀ v∈V,∀ ψ : Module.Dual k A,rSlice ψ v∈V:= fun v hv ψ => by
   let V' : Submodule k A:=V.comap (rSlice ψ)
   have hle : V≤V':=iSup₂_le fun s hs w hw =>
     Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ((hWf s).2.2 w hw ψ))
   exact hle hv
 let d:= finrank k V
 let b : Module.Basis (Fin d) k V:= finBasis k V
 obtain ⟨Vc,hVc⟩:=V.exists_isCompl
 let prV : A →ₗ[k] V:=Submodule.projectionOnto V Vc hVc
 let ξ : Fin d→Module.Dual k A:= fun i=>(b.coord i).comp prV
 have hξb : ∀ i j : Fin d,ξ i (b j).1=if i=j then 1 else 0:= fun i j=>by
   change b.coord i (prV (b j).1)=_
   rw[Submodule.projectionOnto_apply_left hVc (b j),coord_apply,
     repr_self,single_apply]
   by_cases h : i=j <;> simp[h,eq_comm]
 have hVsum : ∀ v : V,v.1=∑ l : Fin d,ξ l v.1•(b l).1:= fun v=>by
   have hv:=(b.sum_repr v).symm
   have h0:=congrArg Subtype.val hv
   rw[coe_finsetSum] at h0
   refine h0.trans (sum_congr rfl fun l _ => ?_)
   have : ξ l v.1=b.repr v l:=by
     change b.coord l (prV v.1)=_;rw[Submodule.projectionOnto_apply_left hVc v];rfl
   rw[this];rfl
 let C : Matrix (Fin d) (Fin d) A:= fun i j =>
   (TensorProduct.lid k A) ((ξ i).rTensor A (Coalgebra.comul (b j).1))
 have hsw : ∀ (φ ψ : Module.Dual k A) (t:A ⊗[k] A),
     ψ ((TensorProduct.lid k A) (φ.rTensor A t)) =
       φ ((TensorProduct.rid k A) (ψ.lTensor A t)):= fun φ ψ t=>by
   induction t using TensorProduct.induction_on with
   | zero=>simp
   | tmul u v=>simp[mul_comm]
   | add x y hx hy=>simp[hx,hy]
 have hcb : ∀ j : Fin d,Coalgebra.comul (R:=k) (b j).1=∑ l : Fin d,(b l).1 ⊗ₜ[k] C l j:=by
   intro j;apply sub_eq_zero.mp
   refine q73 fun ψ => ?_
   rw[map_sub,map_sub,map_sum,map_sum]
   have hL : (TensorProduct.rid k A) (ψ.lTensor A (Coalgebra.comul (b j).1)) =
       ∑ l : Fin d,ξ l (rSlice ψ (b j).1)•(b l).1 :=
     hVsum ⟨rSlice ψ (b j).1,hVinv (b j).1 (b j).2 ψ⟩
   rw[hL];apply sub_eq_zero.mpr
   refine sum_congr rfl fun l _ => ?_
   simp only [lTensor_tmul,rid_tmul]
   congr 1;exact (hsw (ξ l) ψ (Coalgebra.comul (b j).1)).symm
 have hcomul : ∀ i j : Fin d,Coalgebra.comul (R:=k) (C i j) =
     ∑ l : Fin d,C i l ⊗ₜ[k] C l j:= fun i j=>by
   let F : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] A :=
     (TensorProduct.lid k (A ⊗[k] A)).toLinearMap ∘ₗ (ξ i).rTensor (A ⊗[k] A)
   have hco : (Coalgebra.comul (R:=k)).lTensor A (Coalgebra.comul (b j).1) =
       (TensorProduct.assoc k A A A)
         ((Coalgebra.comul (R:=k)).rTensor A (Coalgebra.comul (b j).1)) :=
     (Coalgebra.coassoc_apply (R:=k) (b j).1).symm
   have h1:=congrArg F hco
   rw[hcb j,map_sum,map_sum,map_sum,map_sum] at h1
   have hL : ∑ x : Fin d,F ((b x).1 ⊗ₜ[k] Coalgebra.comul (C x j)) =
       Coalgebra.comul (C i j):=by
     rw[sum_eq_single i]
     · simp[F,hξb]
     · intro x _ hx;simp[F,hξb,Ne.symm hx]
     · intro h;exact absurd (mem_univ i) h
   have hR : ∑ x : Fin d,F ((TensorProduct.assoc k A A A)
       (Coalgebra.comul (b x).1 ⊗ₜ[k] C x j))=∑ l : Fin d,C i l ⊗ₜ[k] C l j:=by
     refine sum_congr rfl fun l _ => ?_
     rw[hcb l,TensorProduct.sum_tmul,map_sum,map_sum,sum_eq_single i]
     · simp[F,hξb]
     · intro r _ hr;simp[F,hξb,Ne.symm hr]
     · intro h;exact absurd (mem_univ i) h
   simp only [lTensor_tmul,rTensor_tmul,map_sum] at h1
   exact hL.symm.trans (h1.trans hR)
 have hcounit : ∀ i j : Fin d,counitAlgHom k A (C i j) =
     (1:Matrix (Fin d) (Fin d) k) i j:= fun i j=>by
   have h0 : (TensorProduct.rid k A)
       ((Coalgebra.counit (R:=k)).lTensor A (Coalgebra.comul (b j).1))=(b j).1:=by
     rw[lTensor_counit_comul,rid_tmul,one_smul]
   rw[hcb j,map_sum,map_sum] at h0
   have h1:=congrArg (ξ i) h0
   rw[map_sum,hξb i j] at h1
   have hsum : ∑ x : Fin d,ξ i ((Coalgebra.counit (R:=k) (C x j))•(b x).1) =
       counitAlgHom k A (C i j):=by
     rw[sum_eq_single i]
     · simp[hξb]
     · intro x _ hx;simp[hξb,Ne.symm hx]
     · intro h;exact absurd (mem_univ i) h
   simp only [lTensor_tmul,rid_tmul] at h1
   rw[hsum] at h1
   rw[h1,Matrix.one_apply]
 let Cinv : Matrix (Fin d) (Fin d) A:= fun i j=>HopfAlgebra.antipode k (C i j)
 have hmulL : Cinv*C=1:=by
   ext i j;rw[Matrix.mul_apply,Matrix.one_apply]
   have h0:=congrArg (fun F:A →ₗ[k] A=>F (C i j))
     (HopfAlgebra.mul_antipode_rTensor_comul (R:=k) (A:=A))
   simp only [LinearMap.comp_apply,hcomul i j,map_sum,rTensor_tmul,
     LinearMap.mul'_apply] at h0
   refine h0.trans ?_
   change algebraMap k A (counitAlgHom k A (C i j))=_
   rw[hcounit i j,Matrix.one_apply];split_ifs <;> simp
 have hmulR : C*Cinv=1:=by
   ext i j;rw[Matrix.mul_apply,Matrix.one_apply]
   have h0:=congrArg (fun F:A →ₗ[k] A=>F (C i j))
     (HopfAlgebra.mul_antipode_lTensor_comul (R:=k) (A:=A))
   simp only [LinearMap.comp_apply,hcomul i j,map_sum,lTensor_tmul,
     LinearMap.mul'_apply] at h0
   refine h0.trans ?_
   change algebraMap k A (counitAlgHom k A (C i j))=_
   rw[hcounit i j,Matrix.one_apply];split_ifs <;> simp
 have hadj : adjoin k (Set.range fun p : Fin d × Fin d=>C p.1 p.2) = ⊤ := by
   let A0:= adjoin k (Set.range fun p : Fin d × Fin d=>C p.1 p.2)
   have hb_mem : ∀ j : Fin d,(b j).1∈A0:= fun j=>by
     have h0 : (TensorProduct.lid k A)
         ((Coalgebra.counit (R:=k)).rTensor A (Coalgebra.comul (b j).1))=(b j).1:=by
       rw[rTensor_counit_comul,lid_tmul,one_smul]
     rw[hcb j,map_sum,map_sum] at h0
     rw[← h0]
     exact Subalgebra.sum_mem A0 fun l _ =>
       Subalgebra.smul_mem A0 (subset_adjoin ⟨(l,j),rfl⟩) _
   refine top_unique (hS ▸ Algebra.adjoin_le fun s hs => ?_)
   have hsV : s∈V:=Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs (hWf s).2.1)
   rw[show s=(⟨s,hsV⟩ : V).1 from rfl,hVsum ⟨s,hsV⟩]
   exact Subalgebra.sum_mem A0 fun l _=>Subalgebra.smul_mem A0 (hb_mem l) _
 exact ⟨d,C,Cinv,hcomul,hcounit,fun _ _=>rfl,hmulL,hmulR,hadj⟩
private lemma q78 {k G:Type u} [Field k]
   {E:Type u} [AddCommGroup E] [Module k E] [Module.Finite k E] (τ : G→Module.End k E) :
   ∃ (m:ℕ) (blk:Fin (finrank k E)→Fin m) (e:Module.Basis (Fin (finrank k E)) k E),
     Surjective blk∧(∀ (g:G) (i j:Fin (finrank k E)),
       (blk j:ℕ) < (blk i:ℕ)→ e.coord i (τ g (e j))=0) ∧
     (∀ (a:Fin m) (U:Submodule k ({i:Fin (finrank k E) // blk i= a}→ k)),
       (∀ g : G,∀ v∈U,(fun i:{i // blk i= a} =>
           ∑ j : {j // blk j= a},e.coord i.1 (τ g (e j.1))* v j)∈U)→U = ⊥ ∨ U = ⊤):=by
 classical
 suffices h : ∀ (n:ℕ) (F:Type u) [AddCommGroup F] [Module k F] [Module.Finite k F],
     finrank k F= n→∀ (σ : G→Module.End k F),
     ∃ (m:ℕ) (blk:Fin (finrank k F)→Fin m)
       (e:Module.Basis (Fin (finrank k F)) k F),
       Surjective blk ∧
       (∀ (g:G) (i j:Fin (finrank k F)),
         (blk j:ℕ) < (blk i:ℕ)→ e.coord i (σ g (e j))=0) ∧
       (∀ (a:Fin m) (U:Submodule k ({i:Fin (finrank k F) // blk i= a}→ k)),
         (∀ g : G,∀ v∈U,
           (fun i:{i // blk i= a} =>
             ∑ j : {j // blk j= a},e.coord i.1 (σ g (e j.1))* v j)∈U) →
         U = ⊥ ∨ U = ⊤) from h _ E rfl τ
 intro n;induction n using strong_induction_on with
 | h n ih =>
   intro F _ _ _ hFn σ
   by_cases hn0 : n=0
   · refine ⟨0,fun i=>Fin.elim0 (Fin.cast (hFn.trans hn0) i),finBasis k F,
       fun a=>Fin.elim0 a,fun _ i=>Fin.elim0 (Fin.cast (hFn.trans hn0) i),
       fun a=>Fin.elim0 a⟩
   · have hpos : 0 < n:=Nat.pos_of_ne_zero hn0
     let P : ℕ→Prop:= fun r =>
       ∃ W : Submodule k F,(∀ g : G,∀ w∈W,σ g w∈W)∧ finrank k W=r+1
     have hPex : ∃ r,P r:=⟨n - 1,⊤,fun _ _ _=>mem_top,by
       rw[finrank_top,hFn,Nat.sub_add_cancel hpos]⟩
     let r₀:=Nat.find hPex
     obtain ⟨W,hWinv,hWfr⟩:=Nat.find_spec hPex
     have hW_simple : ∀ N : Submodule k F,N≤W→(∀ g,∀ x∈N,σ g x∈N) →
         N = ⊥ ∨ N=W:= fun N hNW hNinv=>by
       by_cases hN0 : finrank k N=0
       · exact Or.inl (Submodule.finrank_eq_zero.mp hN0)
       · right;apply Submodule.eq_of_le_of_finrank_eq hNW
         have hle:=Submodule.finrank_mono hNW
         have hge : r₀≤ finrank k N - 1 :=
           Nat.find_min' hPex ⟨N,hNinv,by omega⟩
         omega
     let nW:= finrank k W
     have hnW_pos : 0 < nW:=by change 0 < finrank k W;omega
     let Q:=F ⧸ W
     let nQ:= finrank k Q
     have hsum : nW+ nQ= finrank k F:=by
       simpa[add_comm] using Submodule.finrank_quotient_add_finrank W
     have hnQ_lt : nQ < n:=by omega
     let σQ : G→Module.End k Q:= fun g =>
       Submodule.mapQ W W (σ g) (fun x hx=>hWinv g x hx)
     obtain ⟨mQ,blkQ,eQ,hsurjQ,hgapQ,hsimpQ⟩:=ih nQ hnQ_lt Q rfl σQ
     let eW : Module.Basis (Fin nW) k W:= finBasis k W
     let uQ : Fin nQ→F:= fun t =>
       Classical.choose (mk_surjective W (eQ t))
     have huQ : ∀ t : Fin nQ,W.mkQ (uQ t)=eQ t:= fun t =>
       choose_spec (mk_surjective W (eQ t))
     let eqIdx : Fin (finrank k F) ≃ Fin nW ⊕ Fin nQ :=
       (finCongr hsum.symm).trans finSumFinEquiv.symm
     let v : Fin (finrank k F)→F:= fun i =>
       match eqIdx i with
       | Sum.inl s=>(eW s).1
       | Sum.inr t=>uQ t
     have hli : LinearIndependent k v:=by
       rw[Fintype.linearIndependent_iff];intro c hc
       have hmk:=congrArg W.mkQ hc
       rw[map_zero,map_sum] at hmk
       have hsumQ : ∑ t : Fin nQ,c (eqIdx.symm (Sum.inr t))•eQ t=0:=by
         rw[← hmk,← eqIdx.symm.sum_comp,Fintype.sum_sum_type]
         have h0 : ∑ s : Fin nW,W.mkQ (c (eqIdx.symm (Sum.inl s)) •
             v (eqIdx.symm (Sum.inl s)))=0 :=
           sum_eq_zero fun s _=>by
             simp only [v,Equiv.apply_symm_apply,map_smul]
             have hm0 : W.mkQ (eW s).1=0:=(Submodule.Quotient.mk_eq_zero W).mpr (eW s).2
             rw[hm0,smul_zero]
         rw[h0,zero_add]
         exact sum_congr rfl fun t _=>by
           simp only [v,Equiv.apply_symm_apply,map_smul,huQ]
       have hcQ : ∀ t : Fin nQ,c (eqIdx.symm (Sum.inr t))=0 :=
         Fintype.linearIndependent_iff.mp eQ.linearIndependent _ hsumQ
       have hsumW : ∑ s : Fin nW,c (eqIdx.symm (Sum.inl s))•eW s=0:=by
         apply Subtype.ext
         rw[coe_zero,coe_finsetSum]
         rw[← eqIdx.symm.sum_comp,Fintype.sum_sum_type] at hc
         have h0 : ∑ t : Fin nQ,c (eqIdx.symm (Sum.inr t)) •
             v (eqIdx.symm (Sum.inr t))=0 :=
           sum_eq_zero fun t _=>by rw[hcQ t,zero_smul]
         rw[h0,add_zero] at hc
         exact (sum_congr rfl fun s _=>by
           simp only [v,Equiv.apply_symm_apply];rfl).trans hc
       have hcW : ∀ s : Fin nW,c (eqIdx.symm (Sum.inl s))=0 :=
         Fintype.linearIndependent_iff.mp eW.linearIndependent _ hsumW
       intro i;rw[← eqIdx.symm_apply_apply i]
       cases eqIdx i with
       | inl s=>exact hcW s
       | inr t=>exact hcQ t
     let e : Module.Basis (Fin (finrank k F)) k F :=
       Module.Basis.mk hli (by
         have hle : Submodule.span k (Set.range v) ≤ ⊤ := le_top
         rw[Submodule.eq_of_le_of_finrank_eq hle
           (by rw[finrank_span_eq_card hli,card_fin,finrank_top])])
     have he : ∀ i,e i= v i:= fun i=>by simp[e]
     have hcoord_inr : ∀ (t:Fin nQ) (x:F),
         e.coord (eqIdx.symm (Sum.inr t)) x=eQ.coord t (W.mkQ x):= fun t x=>by
       conv_lhs=>rw[← e.sum_repr x]
       conv_rhs=>rw[← e.sum_repr x]
       simp only [map_sum,map_smul,coord_apply,repr_self]
       have h0 : ∑ s : Fin nW,(e.repr x (eqIdx.symm (Sum.inl s))) •
           eQ.repr (W.mkQ (e (eqIdx.symm (Sum.inl s)))) t=0 :=
         sum_eq_zero fun s _=>by
           rw[he];simp only [v,Equiv.apply_symm_apply]
           have hm0 : W.mkQ (eW s).1=0:=(Submodule.Quotient.mk_eq_zero W).mpr (eW s).2
           rw[hm0,map_zero,Finsupp.zero_apply,smul_zero]
       have h1 : ∑ t' : Fin nQ,(e.repr x (eqIdx.symm (Sum.inr t'))) •
           eQ.repr (W.mkQ (e (eqIdx.symm (Sum.inr t')))) t =
           e.repr x (eqIdx.symm (Sum.inr t)):=by
         rw[sum_eq_single t]
         · rw[he];simp[v,huQ]
         · intro t' _ ht';rw[he];simp[v,huQ,ht']
         · intro h;exact absurd (mem_univ t) h
       have hL : ∑ i,e.repr x i•(Finsupp.single i (1:k)) (eqIdx.symm (Sum.inr t)) =
           e.repr x (eqIdx.symm (Sum.inr t)):=by
         rw[sum_eq_single (eqIdx.symm (Sum.inr t))]
         · simp
         · intro i _ hi;simp[hi]
         · intro h;exact absurd (mem_univ _) h
       rw[hL,← eqIdx.symm.sum_comp,Fintype.sum_sum_type,h0,zero_add,h1]
     have hcoord_inl : ∀ (s:Fin nW) (w:W),
         e.coord (eqIdx.symm (Sum.inl s)) w.1=eW.coord s w:= fun s w=>by
       have hw:=(eW.sum_repr w).symm
       have hw' : w.1=∑ s' : Fin nW,eW.repr w s'•e (eqIdx.symm (Sum.inl s')):=by
         have h0:=congrArg Subtype.val hw
         rw[coe_finsetSum] at h0
         exact h0.trans (sum_congr rfl fun s' _=>by
           rw[he];simp only [v,Equiv.apply_symm_apply];rfl)
       rw[hw',map_sum,sum_eq_single s]
       · simp[coord_apply]
       · intro s' _ hs'
         have hne : eqIdx.symm (Sum.inl s')≠eqIdx.symm (Sum.inl s):= fun h =>
           hs' (Sum.inl.inj (eqIdx.symm.injective h))
         simp[coord_apply,hne]
       · intro h;exact absurd (mem_univ s) h
     let blk : Fin (finrank k F)→Fin (mQ+1):= fun i =>
       match eqIdx i with
       | Sum.inl _=>0
       | Sum.inr t=>(blkQ t).succ
     have hsurj : Surjective blk:= fun a=>by
       refine Fin.cases ?_ ?_ a
       · exact ⟨eqIdx.symm (Sum.inl ⟨0,hnW_pos⟩),by simp[blk]⟩
       · intro a'
         obtain ⟨t,rfl⟩:=hsurjQ a'
         exact ⟨eqIdx.symm (Sum.inr t),by simp[blk]⟩
     have hgap : ∀ (g:G) (i j:Fin (finrank k F)),
         (blk j:ℕ) < (blk i:ℕ)→ e.coord i (σ g (e j))=0:= fun g i j hij=>by
       rw[← eqIdx.symm_apply_apply i,← eqIdx.symm_apply_apply j] at hij ⊢
       cases hi : eqIdx i with
       | inl si =>
         rw[hi] at hij;simp[blk] at hij
       | inr ti =>
         cases hj : eqIdx j with
         | inl sj =>
           rw[hcoord_inr,he];simp only [v,Equiv.apply_symm_apply]
           have hm0 : W.mkQ (σ g (eW sj).1)=0 :=
             (Submodule.Quotient.mk_eq_zero W).mpr (hWinv g _ (eW sj).2)
           rw[hm0,map_zero]
         | inr tj =>
           rw[hi,hj] at hij
           simp only [blk,Equiv.apply_symm_apply,Fin.val_succ] at hij
           rw[hcoord_inr,he];simp only [v,Equiv.apply_symm_apply]
           have hmk : W.mkQ (σ g (uQ tj)) = σQ g (eQ tj):=by
             rw[← huQ tj];rfl
           rw[hmk];exact hgapQ g ti tj (by omega)
     refine ⟨mQ+1,blk,e,hsurj,hgap,?_⟩
     intro a;refine Fin.cases ?_ ?_ a
     ·
       intro U hU
       let inv0 : Fin nW→{i:Fin (finrank k F) // blk i=0} :=
         fun s=>⟨eqIdx.symm (Sum.inl s),by simp[blk]⟩
       have hinv0_bij : Bijective inv0 :=
         ⟨fun s₁ s₂ h=>Sum.inl.inj (eqIdx.symm.injective (congrArg Subtype.val h)),
          fun ⟨i,hi⟩=>by
            cases h : eqIdx i with
            | inl s=>exact ⟨s,Subtype.ext (by simp[inv0,← h])⟩
            | inr _=>exfalso;simp[blk,h] at hi⟩
       let eq0 : {i:Fin (finrank k F) // blk i=0} ≃ Fin nW :=
         (Equiv.ofBijective inv0 hinv0_bij).symm
       have heq0 : ∀ s,(eq0.symm s).1=eqIdx.symm (Sum.inl s):= fun _=>rfl
       let φ : ({i // blk i=0}→ k) ≃ₗ[k] W :=
         (LinearEquiv.funCongrLeft k k eq0.symm).trans
           ((Finsupp.linearEquivFunOnFinite k k (Fin nW)).symm.trans eW.repr.symm)
       have hφ : ∀ f : {i // blk i=0}→ k,φ f=∑ s : Fin nW,f (eq0.symm s)•eW s:=by
         intro f;simp only [φ,LinearEquiv.trans_apply,Module.Basis.repr_symm_apply]
         exact sum_fintype _ _ (fun _=>zero_smul _ _)
       let N : Submodule k F:=(U.map φ.toLinearMap).map W.subtype
       have hNW : N≤W:=by rintro _ ⟨w,_,rfl⟩;exact w.2
       have hNinv : ∀ g : G,∀ x∈N,σ g x∈N:=by
         rintro g _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
         let f' : {i // blk i=0}→ k:= fun i =>
           ∑ j : {j // blk j=0},e.coord i.1 (σ g (e j.1))* f j
         refine ⟨φ f',⟨f',hU g f hf,rfl⟩,?_⟩
         change (φ f').1 = σ g (φ f).1
         have hgw : σ g (φ f).1∈W:=hWinv g _ (φ f).2
         suffices hsuff : φ f'=(⟨σ g (φ f).1,hgw⟩ : W) from congrArg Subtype.val hsuff
         apply eW.repr.injective;ext s
         rw[hφ f',map_sum,finsetSum_apply,
           sum_eq_single s (fun s' _ hs'=>by simp[hs'])
             (fun h=>absurd (mem_univ s) h)]
         simp only [map_smul,repr_self,Finsupp.smul_apply,
           single_eq_same,smul_eq_mul,mul_one]
         change f' (eq0.symm s)=eW.coord s ⟨σ g (φ f).1,hgw⟩
         rw[← hcoord_inl s ⟨σ g (φ f).1,hgw⟩]
         change f' (eq0.symm s)=e.coord (eqIdx.symm (Sum.inl s)) (σ g (φ f).1)
         rw[hφ f,coe_finsetSum,map_sum,map_sum]
         dsimp only [f']
         rw[← eq0.symm.sum_comp]
         refine sum_congr rfl fun s' _ => ?_
         rw[heq0,he,val_smul,map_smul,map_smul,smul_eq_mul]
         simp only [v,heq0,Equiv.apply_symm_apply];ring
       rcases hW_simple N hNW hNinv with hbot | htop
       · left;rw[eq_bot_iff];intro f hf
         have h0 : (φ f).1∈N:=⟨φ f,⟨f,hf,rfl⟩,rfl⟩
         rw[hbot] at h0
         exact φ.injective (Subtype.ext (show (φ f).1=(φ 0).1 by rw[map_zero];exact h0))
       · right;rw[eq_top_iff];intro f _
         have hmem : (φ f).1∈N:=by rw[htop];exact (φ f).2
         obtain ⟨w,hw,heq⟩:=hmem
         obtain ⟨f',hf',rfl⟩:=hw
         have hff' : f= f' := φ.injective (Subtype.ext heq.symm)
         exact hff'.symm ▸ hf'
     ·
       intro a' U hU
       let invA : {t:Fin nQ // blkQ t= a'}→{i:Fin (finrank k F) // blk i= a'.succ} :=
         fun ⟨t,ht⟩=>⟨eqIdx.symm (Sum.inr t),by simp[blk,ht]⟩
       have hinvA_bij : Bijective invA :=
         ⟨fun ⟨t₁,_⟩ ⟨t₂,_⟩ h=>Subtype.ext
            (Sum.inr.inj (eqIdx.symm.injective (congrArg Subtype.val h))),
          fun ⟨i,hi⟩=>by
            cases h : eqIdx i with
            | inl _=>exfalso;simp only [blk,h] at hi;exact Fin.succ_ne_zero a' hi.symm
            | inr t =>
              refine ⟨⟨t,Fin.succ_inj.mp (by simpa[blk,h] using hi)⟩,
                Subtype.ext (by simp[invA,← h])⟩⟩
       let eqa : {i:Fin (finrank k F) // blk i= a'.succ} ≃
           {t:Fin nQ // blkQ t= a'}:=(Equiv.ofBijective invA hinvA_bij).symm
       let ψ : ({i // blk i= a'.succ}→ k) ≃ₗ[k] ({t:Fin nQ // blkQ t= a'}→ k) :=
         LinearEquiv.funCongrLeft k k eqa.symm
       have hmat : ∀ (g:G) (t₁ t₂:{t:Fin nQ // blkQ t= a'}),
           e.coord (eqa.symm t₁).1 (σ g (e (eqa.symm t₂).1)) =
             eQ.coord t₁.1 (σQ g (eQ t₂.1)):= fun g t₁ t₂=>by
         change e.coord (eqIdx.symm (Sum.inr t₁.1)) (σ g (e (eqIdx.symm (Sum.inr t₂.1))))=_
         rw[hcoord_inr,he];simp only [v,Equiv.apply_symm_apply]
         have : W.mkQ (σ g (uQ t₂.1)) = σQ g (eQ t₂.1):=by rw[← huQ t₂.1];rfl
         rw[this]
       let UQ : Submodule k ({t:Fin nQ // blkQ t= a'}→ k):=U.map ψ.toLinearMap
       have hUQ : ∀ g : G,∀ w∈UQ,
           (fun t₁:{t // blkQ t= a'} =>
             ∑ t₂ : {t // blkQ t= a'},eQ.coord t₁.1 (σQ g (eQ t₂.1))*w t₂)∈UQ:=by
         rintro g _ ⟨f,hf,rfl⟩
         refine ⟨_,hU g f hf,?_⟩
         ext t₁;change ∑ j,e.coord (eqa.symm t₁).1 (σ g (e j.1))* f j=_
         rw[← eqa.symm.sum_comp]
         exact sum_congr rfl fun t₂ _=>by rw[hmat];rfl
       rcases hsimpQ a' UQ hUQ with hbot | htop
       · left;rw[eq_bot_iff];intro f hf
         have : ψ f∈UQ:=⟨f,hf,rfl⟩
         rw[hbot] at this;exact ψ.injective (this.trans (map_zero ψ).symm)
       · right;rw[eq_top_iff];intro f _
         have : ψ f∈UQ:=htop.symm ▸ mem_top
         rcases this with ⟨f',hf',heq⟩
         rwa[← ψ.injective heq]
private lemma q79 {k A:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   [FiniteType k A] (hsep:∀ a : A,(∀ g : A →ₐ[k] k,g a=0)→ a=0) :
   ∃ (d m:ℕ) (blk:Fin d→Fin m) (C Cinv:Matrix (Fin d) (Fin d) A),Surjective blk ∧
     (∀ i j,Coalgebra.comul (R:=k) (C i j)=∑ l : Fin d,C i l ⊗ₜ[k] C l j) ∧
     (∀ i j,counitAlgHom k A (C i j)=(1:Matrix (Fin d) (Fin d) k) i j) ∧
     (∀ i j,Cinv i j=HopfAlgebra.antipode k (C i j))∧Cinv*C=1∧C*Cinv=1 ∧
     adjoin k (Set.range fun p : Fin d × Fin d=>C p.1 p.2) = ⊤ ∧
     HasGap blk 0 C∧HasGap blk 0 Cinv ∧
     (∀ (a:Fin m) (U:Submodule k ({i:Fin d // blk i= a}→ k)),(∀ g : A →ₐ[k] k,∀ v∈U,
         (fun i:{i // blk i= a}=>∑ j : {j // blk j= a},g (C i.1 j.1)* v j)∈U) →
       U = ⊥ ∨ U = ⊤):=by
 classical
 obtain ⟨d,C0,C0inv,hcom0,hcoun0,hinv0,hmulL0,hmulR0,hadj0⟩ :=
   q77 (k:=k) (A:=A)
 let τ : (A →ₐ[k] k)→Module.End k (Fin d→ k):= fun g =>
   Matrix.mulVecLin (C0.map g)
 have hfr : finrank k (Fin d→ k)=d:=Module.finrank_fin_fun k
 obtain ⟨m,blk',e',hsurj',hgap',hsimp'⟩:=q78 τ
 let eqd : Fin d ≃ Fin (finrank k (Fin d→ k)):= finCongr hfr.symm
 let blk : Fin d→Fin m:=blk' ∘ eqd
 let e : Module.Basis (Fin d) k (Fin d→ k):=e'.reindex eqd.symm
 have hcoord_e : ∀ i x,e.coord i x=e'.coord (eqd i) x:= fun i x=>by
   simp[e,coord_apply]
 have he_app : ∀ j,e j=e' (eqd j):= fun j=>by simp[e]
 let P : Matrix (Fin d) (Fin d) k:= fun i j=>e j i
 let Pinv : Matrix (Fin d) (Fin d) k:= fun i j=>e.coord i (Pi.single j 1)
 have hPinvP : Pinv*P=1:=by
   ext i j;rw[Matrix.mul_apply,Matrix.one_apply]
   have hej : e j=∑ l : Fin d,e j l•Pi.single l (1:k):=by
     ext r;simp[Pi.single_apply]
   have h0:=congrArg (e.coord i) hej
   rw[map_sum] at h0
   simp only [Pinv,P,map_smul,smul_eq_mul,mul_comm (e.coord i _)] at h0 ⊢
   rw[← h0,coord_apply,repr_self,single_apply]
   by_cases h : i=j <;> simp[h,eq_comm]
 have hPPinv : P*Pinv=1:= mul_eq_one_comm.mpr hPinvP
 let iA : k →+* A:= algebraMap k A
 let PA : Matrix (Fin d) (Fin d) A:=P.map iA
 let PinvA : Matrix (Fin d) (Fin d) A:=Pinv.map iA
 have hPA_L : PinvA*PA=1:=by
   rw[← Matrix.map_mul,hPinvP];ext i j;simp[Matrix.one_apply,apply_ite iA]
 have hPA_R : PA*PinvA=1:=by
   rw[← Matrix.map_mul,hPPinv];ext i j;simp[Matrix.one_apply,apply_ite iA]
 let C : Matrix (Fin d) (Fin d) A:=PinvA*C0*PA
 let Cinv : Matrix (Fin d) (Fin d) A:=PinvA*C0inv*PA
 have hmat_entry : ∀ (g:A →ₐ[k] k) (i j:Fin d),
     g (C i j)=e.coord i (τ g (e j)):= fun g i j=>by
   have hg : ∀ c : k,g (iA c)=c:= g.commutes
   simp only [C,PA,PinvA,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul,hg]
   have hτ : τ g (e j)=∑ r : Fin d,(∑ s : Fin d,g (C0 r s)*e j s)•Pi.single r 1:=by
     ext r;simp[τ,mulVec,dotProduct,Pi.single_apply]
   rw[hτ,map_sum]
   simp only [map_smul,smul_eq_mul,Pinv,P,sum_mul]
   rw[sum_comm]
   exact sum_congr rfl fun r _=>sum_congr rfl fun s _=>by ring
 have hcomul : ∀ i j,Coalgebra.comul (R:=k) (C i j)=∑ l : Fin d,C i l ⊗ₜ[k] C l j:=by
   intro i j
   have hCij' : ∀ a b,C a b=∑ r : Fin d,∑ s : Fin d,(Pinv a r*P s b)•C0 r s:=by
     intro a b
     simp only [C,PA,PinvA,Matrix.mul_apply,Matrix.map_apply,sum_mul,iA,
       smul_def,map_mul]
     rw[sum_comm]
     refine sum_congr rfl fun r _=>sum_congr rfl fun s _=>by ring
   have hRHS : ∑ l : Fin d,C i l ⊗ₜ[k] C l j =
       ∑ r : Fin d,∑ s : Fin d,∑ u : Fin d,
         (Pinv i r*P s j)•(C0 r u ⊗ₜ[k] C0 u s):=by
     simp_rw[hCij',TensorProduct.sum_tmul,TensorProduct.tmul_sum,TensorProduct.smul_tmul_smul]
     have hδ : ∀ u v : Fin d,∑ l : Fin d,P u l*Pinv l v=if u= v then 1 else 0:=by
       intro u v;have:=congrFun (congrFun hPPinv u) v
       simpa[Matrix.mul_apply,Matrix.one_apply] using this
     trans (∑ r : Fin d,∑ u : Fin d,∑ s : Fin d,∑ v : Fin d,
         (∑ l : Fin d,(Pinv i r*P u l)*(Pinv l v*P s j))•(C0 r u ⊗ₜ[k] C0 v s))
     · simp_rw[sum_smul]
       rw[sum_comm];refine sum_congr rfl fun r _ => ?_
       rw[sum_comm];refine sum_congr rfl fun u _ => ?_
       exact (sum_comm.trans (sum_congr rfl fun v _=>sum_comm)).trans
         sum_comm
     · refine sum_congr rfl fun r _ => ?_
       rw[sum_comm];refine sum_congr rfl fun s _ =>
         sum_congr rfl fun u _ => ?_
       rw[sum_eq_single u]
       · have heq : ∑ l : Fin d,Pinv i r*P u l*(Pinv l u*P s j) =
             (Pinv i r*P s j)*∑ l : Fin d,P u l*Pinv l u:=by
           rw[mul_sum];exact sum_congr rfl fun _ _=>by ring
         rw[heq,hδ u u,if_pos rfl,mul_one]
       · intro v _ hv
         have heq : ∑ l : Fin d,Pinv i r*P u l*(Pinv l v*P s j) =
             (Pinv i r*P s j)*∑ l : Fin d,P u l*Pinv l v:=by
           rw[mul_sum];exact sum_congr rfl fun _ _=>by ring
         rw[heq,hδ u v,if_neg (Ne.symm hv),mul_zero,zero_smul]
       · intro h;exact absurd (mem_univ u) h
   rw[hRHS,hCij' i j,map_sum]
   refine sum_congr rfl fun r _ => ?_
   rw[map_sum];refine sum_congr rfl fun s _ => ?_
   rw[map_smul,hcom0 r s,smul_sum]
 have hcounit : ∀ i j,counitAlgHom k A (C i j) =
     (1:Matrix (Fin d) (Fin d) k) i j:= fun i j=>by
   have h : C.map (counitAlgHom k A)=Pinv*1*P:=by
     have hε : ∀ c : k,counitAlgHom k A (iA c)=c :=
       (counitAlgHom k A).commutes
     ext a b
     simp only [C,PA,PinvA,Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul,hε,hcoun0]
   exact congrFun (congrFun (h.trans (by rw[mul_one,hPinvP])) i) j
 have hCinv : ∀ i j,Cinv i j=HopfAlgebra.antipode k (C i j):= fun i j=>by
   let S:=HopfAlgebra.antipodeAlgHom k A
   change Cinv i j=S (C i j)
   simp only [C,Cinv,PA,PinvA,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul,iA,
     AlgHom.commutes,hinv0]
   rfl
 have hmulL : Cinv*C=1:=by
   calc Cinv*C=PinvA*C0inv*(PA*PinvA)*C0*PA:=by simp[C,Cinv,Matrix.mul_assoc]
     _=PinvA*(C0inv*C0)*PA:=by rw[hPA_R,mul_one];simp[Matrix.mul_assoc]
     _=1:=by rw[hmulL0,mul_one,hPA_L]
 have hmulR : C*Cinv=1:=by
   calc C*Cinv=PinvA*C0*(PA*PinvA)*C0inv*PA:=by simp[C,Cinv,Matrix.mul_assoc]
     _=PinvA*(C0*C0inv)*PA:=by rw[hPA_R,mul_one];simp[Matrix.mul_assoc]
     _=1:=by rw[hmulR0,mul_one,hPA_L]
 have hadj : adjoin k (Set.range fun p : Fin d × Fin d=>C p.1 p.2) = ⊤ := by
   let A0:= adjoin k (Set.range fun p : Fin d × Fin d=>C p.1 p.2)
   have hC0_eq : PA*C*PinvA=C0:=by
     calc PA*C*PinvA=(PA*PinvA)*C0*(PA*PinvA):=by simp[C,Matrix.mul_assoc]
       _=C0:=by rw[hPA_R,one_mul,mul_one]
   refine top_unique (hadj0 ▸ Algebra.adjoin_le ?_)
   rintro _ ⟨⟨i,j⟩,rfl⟩
   rw[← hC0_eq];simp only [Matrix.mul_apply,PA,PinvA,Matrix.map_apply]
   exact Subalgebra.sum_mem A0 fun r _=>Subalgebra.mul_mem A0
     (Subalgebra.sum_mem A0 fun s _=>Subalgebra.mul_mem A0
       (A0.algebraMap_mem _) (subset_adjoin ⟨(s,r),rfl⟩))
     (A0.algebraMap_mem _)
 have hgapC : HasGap blk 0 C:= fun i j hij=>by
   apply hsep;intro g;rw[hmat_entry,hcoord_e,he_app]
   exact hgap' g (eqd i) (eqd j) (by simpa[blk] using hij)
 have hgapCinv : HasGap blk 0 Cinv:= fun i j hij=>by
   apply hsep;intro g
   let gInv : A →ₐ[k] k:= g.comp (HopfAlgebra.antipodeAlgHom k A)
   rw[hCinv];change gInv (C i j)=0;rw[hgapC i j hij,map_zero]
 have hsimp : ∀ (a:Fin m) (U:Submodule k ({i:Fin d // blk i= a}→ k)),
     (∀ g : A →ₐ[k] k,∀ v∈U,
       (fun i:{i // blk i= a} =>
         ∑ j : {j // blk j= a},g (C i.1 j.1)* v j)∈U) →
     U = ⊥ ∨ U = ⊤ := fun a U hU=>by
   let eqa : {i:Fin d // blk i= a} ≃ {i':Fin (finrank k (Fin d→ k)) // blk' i'= a} :=
     { toFun:= fun ⟨i,hi⟩=>⟨eqd i,hi⟩
       invFun:= fun ⟨i',hi'⟩=>⟨eqd.symm i',by simp[blk,hi']⟩
       left_inv:= fun ⟨i,_⟩=>by apply Subtype.ext;simp
       right_inv:= fun ⟨i',_⟩=>by apply Subtype.ext;simp }
   let ψ : ({i // blk i= a}→ k) ≃ₗ[k] ({i' // blk' i'= a}→ k) :=
     LinearEquiv.funCongrLeft k k eqa.symm
   rcases hsimp' a (U.map ψ.toLinearMap) (by
     rintro g _ ⟨v,hv,rfl⟩
     refine ⟨_,hU g v hv,?_⟩
     ext i';change ∑ j,g (C (eqa.symm i').1 j.1)* v j=_
     rw[← eqa.symm.sum_comp]
     refine sum_congr rfl fun j' _ => ?_
     rw[hmat_entry,hcoord_e,he_app];simp[eqa,ψ]) with hbot | htop
   · left;rw[eq_bot_iff];intro v hv
     have : ψ v∈U.map ψ.toLinearMap:=⟨v,hv,rfl⟩
     rw[hbot] at this;exact ψ.injective (this.trans (map_zero ψ).symm)
   · right;rw[eq_top_iff];intro v _
     have : ψ v∈U.map ψ.toLinearMap:=htop.symm ▸ mem_top
     rcases this with ⟨v',hv',heq⟩;rwa[← ψ.injective heq]
 exact ⟨d,m,blk,C,Cinv,hsurj'.comp eqd.surjective,hcomul,hcounit,hCinv,
   hmulL,hmulR,hadj,hgapC,hgapCinv,fun a U hU=>hsimp a U hU⟩
noncomputable def evOneMat {k:Type u} [CommRing k] {d:ℕ}
   (P:MvPolynomial (Fin d × Fin d) k) : k :=
 MvPolynomial.eval (fun p:Fin d × Fin d=>(1:Matrix (Fin d) (Fin d) k) p.1 p.2) P
noncomputable def dAtOneCoeff {k:Type u} [CommRing k] {d:ℕ}
   (P:MvPolynomial (Fin d × Fin d) k) (p:Fin d × Fin d) : k :=
 evOneMat (MvPolynomial.pderiv p P)
noncomputable def dAtOne {k:Type u} [CommRing k] {d:ℕ}
   (P:MvPolynomial (Fin d × Fin d) k) : Module.Dual k (Matrix (Fin d) (Fin d) k) where
 toFun X:=∑ p : Fin d × Fin d,dAtOneCoeff P p*X p.1 p.2
 map_add' X Y:=by simp only [Matrix.add_apply,mul_add,sum_add_distrib]
 map_smul' c X:=by
   simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
   exact sum_congr rfl fun _ _=>by ring
private lemma q80 {k:Type u} [CommRing k] {d:ℕ}
   (P Q:MvPolynomial (Fin d × Fin d) k) (X:Matrix (Fin d) (Fin d) k) :
   dAtOne (P*Q) X=evOneMat P*dAtOne Q X+evOneMat Q*dAtOne P X:=by
 simp only [dAtOne,dAtOneCoeff,evOneMat,LinearMap.coe_mk,AddHom.coe_mk,
   Derivation.leibniz,map_add,smul_eq_mul,map_mul,add_mul,sum_add_distrib,
   mul_sum]
 congr 1 <;> exact sum_congr rfl fun _ _=>by ring
private lemma q81 {k R:Type u} [CommRing k] [CommRing R] [Algebra k R]
   {d:ℕ} (J:Ideal R) (Y:Matrix (Fin d) (Fin d) R) (hY:∀ i j,Y i j∈J)
   (P:MvPolynomial (Fin d × Fin d) k) : MvPolynomial.aeval (fun p:Fin d × Fin d =>
       (1:Matrix (Fin d) (Fin d) R) p.1 p.2+Y p.1 p.2) P -
     (algebraMap k R (evOneMat P)+∑ p : Fin d × Fin d,dAtOneCoeff P p•Y p.1 p.2)∈J ^ 2:=by
 classical
 induction P using MvPolynomial.induction_on with
 | C c =>
   simp[evOneMat,dAtOneCoeff]
 | add P Q hP hQ =>
   have heq : MvPolynomial.aeval (fun p:Fin d × Fin d =>
         (1:Matrix (Fin d) (Fin d) R) p.1 p.2+Y p.1 p.2) (P+Q) -
       (algebraMap k R (evOneMat (P+Q)) +
         ∑ p : Fin d × Fin d,dAtOneCoeff (P+Q) p•Y p.1 p.2) =
     (MvPolynomial.aeval (fun p:Fin d × Fin d =>
         (1:Matrix (Fin d) (Fin d) R) p.1 p.2+Y p.1 p.2) P -
       (algebraMap k R (evOneMat P)+∑ p,dAtOneCoeff P p•Y p.1 p.2)) +
     (MvPolynomial.aeval (fun p:Fin d × Fin d =>
         (1:Matrix (Fin d) (Fin d) R) p.1 p.2+Y p.1 p.2) Q -
       (algebraMap k R (evOneMat Q)+∑ p,dAtOneCoeff Q p•Y p.1 p.2)):=by
     simp only [evOneMat,dAtOneCoeff,map_add,add_smul,sum_add_distrib];ring
   rw[heq];exact add_mem hP hQ
 | mul_X P q hP =>
   let f : Fin d × Fin d→R:= fun p=>(1:Matrix (Fin d) (Fin d) R) p.1 p.2+Y p.1 p.2
   let L : R:=∑ p : Fin d × Fin d,dAtOneCoeff P p•Y p.1 p.2
   let eP : R:= algebraMap k R (evOneMat P)
   let eq1 : k:=(1:Matrix (Fin d) (Fin d) k) q.1 q.2
   have heq1R : algebraMap k R eq1=(1:Matrix (Fin d) (Fin d) R) q.1 q.2:=by
     simp only [eq1,Matrix.one_apply];split_ifs <;> simp
   have hL_J : L∈J:=Submodule.sum_mem J fun p _=>by
     rw[smul_def];exact J.mul_mem_left _ (hY p.1 p.2)
   have hsum_pq : ∑ p : Fin d × Fin d,dAtOneCoeff (P*MvPolynomial.X q) p•Y p.1 p.2 =
       eP*Y q.1 q.2+ algebraMap k R eq1*L:=by
     have hpder : ∀ p : Fin d × Fin d,
         dAtOneCoeff (P*MvPolynomial.X q) p =
           evOneMat P*(if q=p then 1 else 0)+eq1*dAtOneCoeff P p:= fun p=>by
       simp only [dAtOneCoeff,evOneMat,Derivation.leibniz,MvPolynomial.pderiv_X,
         smul_eq_mul,map_add,map_mul,MvPolynomial.eval_X,eq1]
       have hs : (Pi.single p (1:MvPolynomial (Fin d × Fin d) k) :
           Fin d × Fin d→MvPolynomial (Fin d × Fin d) k) q=if q=p then 1 else 0 :=
         Pi.single_apply p (1:MvPolynomial (Fin d × Fin d) k) q
       rw[hs];split_ifs <;> simp[mul_comm]
     simp_rw[hpder,add_smul,sum_add_distrib]
     congr 1
     · rw[sum_eq_single q]
       · simp[eP,smul_def]
       · intro p _ hp;simp[Ne.symm hp]
       · intro h;exact absurd (mem_univ q) h
     · simp only [L,mul_sum,smul_def,map_mul,mul_assoc]
   have hev_pq : algebraMap k R (evOneMat (P*MvPolynomial.X q))=eP* algebraMap k R eq1:=by
     simp[evOneMat,eP,eq1]
   have hdiff : MvPolynomial.aeval f (P*MvPolynomial.X q) -
       (algebraMap k R (evOneMat (P*MvPolynomial.X q)) +
         ∑ p,dAtOneCoeff (P*MvPolynomial.X q) p•Y p.1 p.2) =
       (MvPolynomial.aeval f P - (eP+L))* f q+L*Y q.1 q.2:=by
     rw[map_mul,aeval_X,hev_pq,hsum_pq]
     dsimp only [f];rw[← heq1R];ring
   rw[hdiff]
   refine add_mem ((J ^ 2).mul_mem_right _ hP) ?_
   rw[pow_two];exact mul_mem_mul hL_J (hY q.1 q.2)
private lemma q82 {k R:Type u} [Field k] [CommRing R] [Algebra k R]
   {d K:ℕ} (hK:2≤K) (Y:Matrix (Fin d) (Fin d) R)
   (truncExp:Matrix (Fin d) (Fin d) (Polynomial R)→Matrix (Fin d) (Fin d) (Polynomial R))
   (htrunc:∀ M : Matrix (Fin d) (Fin d) (Polynomial R),
     truncExp M=∑ r∈Finset.range K,((r.factorial : k)⁻¹)•M ^ r)
   (P:MvPolynomial (Fin d × Fin d) k) : (MvPolynomial.aeval (fun p:Fin d × Fin d =>
       (truncExp ((Polynomial.X : Polynomial R)•Y.map Polynomial.C)) p.1 p.2) P).coeff 1 =
     ∑ p : Fin d × Fin d,dAtOneCoeff P p•Y p.1 p.2:=by
 let J : Ideal (Polynomial R):=Ideal.span {Polynomial.X}
 have hmemJ2 : ∀ q : Polynomial R,q∈J ^ 2→ q.coeff 1=0:= fun q hq=>by
   rw[Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hq
   exact (Polynomial.X_pow_dvd_iff.mp hq) 1 (by omega)
 let Z : Matrix (Fin d) (Fin d) (Polynomial R) :=
   truncExp ((Polynomial.X : Polynomial R)•Y.map Polynomial.C) - 1
 have hZ_J : ∀ i j,Z i j∈J:= fun i j=>by
   rcases Nat.exists_eq_add_of_le (show 1≤K by omega) with ⟨K',rfl⟩
   rw[show Z=∑ r∈Finset.range K',(((r+1).factorial : k)⁻¹) •
       ((Polynomial.X : Polynomial R)•Y.map Polynomial.C) ^ (r+1) by
     simp only [Z,htrunc,add_comm 1 K',sum_range_succ',pow_zero,Nat.factorial_zero,
       cast_one,inv_one,one_smul,add_sub_cancel_right],Matrix.sum_apply]
   refine Submodule.sum_mem J fun r _ => ?_
   have hsplit : (((Polynomial.X : Polynomial R)•Y.map Polynomial.C) ^ (r+1)) i j =
       Polynomial.X*(Polynomial.X ^ r*((Y.map Polynomial.C) ^ (r+1)) i j):=by
     have hp : ((Polynomial.X : Polynomial R)•Y.map Polynomial.C) ^ (r+1) =
         (Polynomial.X ^ (r+1) : Polynomial R)•(Y.map Polynomial.C) ^ (r+1) :=
       smul_pow _ _ _
     rw[hp,pow_succ,Matrix.smul_apply,smul_eq_mul];ring
   rw[Matrix.smul_apply]
   rw[hsplit,smul_def,← mul_assoc,mul_comm _ Polynomial.X,mul_assoc]
   exact Ideal.mem_span_singleton.mpr (dvd_mul_right Polynomial.X _)
 have hZ_c1 : ∀ i j,(Z i j).coeff 1=Y i j:= fun i j=>by
   rcases Nat.exists_eq_add_of_le hK with ⟨K',rfl⟩
   have hXY_pow : ∀ n : ℕ,((Polynomial.X : Polynomial R)•Y.map Polynomial.C) ^ n =
       (Polynomial.X ^ n : Polynomial R)•(Y.map Polynomial.C) ^ n:= fun n=>smul_pow _ _ _
   have hZeq : Z=(Polynomial.X : Polynomial R)•Y.map Polynomial.C +
       ∑ r∈Finset.range K',(((r+2).factorial : k)⁻¹) •
         ((Polynomial.X : Polynomial R)•Y.map Polynomial.C) ^ (r+2):=by
     rw[show 2+K'=(K'+1)+1 by omega] at htrunc
     dsimp only [Z];rw[htrunc,sum_range_succ',sum_range_succ']
     simp only [zero_add,pow_zero,Nat.factorial_zero,pow_one,Nat.factorial_one,
       cast_one,inv_one,one_smul]
     abel
   rw[hZeq,Matrix.add_apply,coeff_add,Matrix.smul_apply,Matrix.map_apply,
     smul_eq_mul,Polynomial.coeff_X_mul,Polynomial.coeff_C_zero,Matrix.sum_apply,
     finsetSum_coeff]
   have hrest : ∑ r∈Finset.range K',
       (((((r+2).factorial : k)⁻¹) •
         ((Polynomial.X : Polynomial R)•Y.map Polynomial.C) ^ (r+2)) i j).coeff 1=0 :=
     sum_eq_zero fun r _=>hmemJ2 _ (by
       rw[Matrix.smul_apply,Ideal.span_singleton_pow,Ideal.mem_span_singleton,hXY_pow,
         Matrix.smul_apply,smul_def,smul_eq_mul,
         show (Polynomial.X : Polynomial R) ^ (r+2) =
           Polynomial.X ^ 2*Polynomial.X ^ r by rw[← pow_add,add_comm]]
       refine ⟨algebraMap k (Polynomial R) (((r+2).factorial : k)⁻¹) *
         (Polynomial.X ^ r*((Y.map Polynomial.C) ^ (r+2)) i j),by ring⟩)
   rw[hrest,add_zero]
 have h1Z : ∀ p : Fin d × Fin d,
     (truncExp ((Polynomial.X : Polynomial R)•Y.map Polynomial.C)) p.1 p.2 =
       (1:Matrix (Fin d) (Fin d) (Polynomial R)) p.1 p.2+Z p.1 p.2 :=
   fun p=>by simp only [Z,Matrix.sub_apply,add_sub_cancel]
 have htay:=q81 (k:=k) J Z hZ_J P
 have heq_f : (fun p:Fin d × Fin d =>
     (1:Matrix (Fin d) (Fin d) (Polynomial R)) p.1 p.2+Z p.1 p.2) =
     (fun p:Fin d × Fin d =>
       (truncExp ((Polynomial.X : Polynomial R)•Y.map Polynomial.C)) p.1 p.2) :=
   funext fun p=>(h1Z p).symm
 rw[heq_f] at htay
 have hc0:=hmemJ2 _ htay
 rw[coeff_sub,coeff_add] at hc0
 have hev_c1 : (algebraMap k (Polynomial R) (evOneMat P)).coeff 1=0:=by
   rw[algebraMap_apply k R (Polynomial R),← Polynomial.C_eq_algebraMap,coeff_C];simp
 rw[hev_c1,zero_add,finsetSum_coeff] at hc0
 refine (sub_eq_zero.mp hc0).trans (sum_congr rfl fun p _ => ?_)
 rw[coeff_smul,hZ_c1]
section PtDerLie
variable {k B:Type u} [Field k] [CommRing B] [HopfAlgebra k B]
private lemma q83 {D₁ D₂:PtDer k B} (h:D₁.toLinearMap=D₂.toLinearMap) : D₁=D₂:=by
 cases D₁;cases D₂;congr
noncomputable instance : Zero (PtDer k B) :=
 ⟨⟨0,fun _ _=>by simp⟩⟩
noncomputable instance : Add (PtDer k B) :=
 ⟨fun D₁ D₂=>⟨D₁.toLinearMap+D₂.toLinearMap,fun a b=>by
   simp only [LinearMap.add_apply,D₁.leibniz,D₂.leibniz,smul_add];abel⟩⟩
noncomputable instance : Neg (PtDer k B) :=
 ⟨fun D=>⟨-D.toLinearMap,fun a b=>by
   simp only [LinearMap.neg_apply,D.leibniz,smul_neg];abel⟩⟩
noncomputable instance : Sub (PtDer k B) :=
 ⟨fun D₁ D₂=>D₁+(-D₂)⟩
noncomputable instance : SMul k (PtDer k B) :=
 ⟨fun c D=>⟨c•D.toLinearMap,fun a b=>by
   simp only [LinearMap.smul_apply,D.leibniz,smul_add,smul_comm c]⟩⟩
private lemma q84 (δ : Derivation k B B) (a b:B) :
   counitAlgHom k B (δ (a*b)) =
     counitAlgHom k B a•counitAlgHom k B (δ b) +
     counitAlgHom k B b•counitAlgHom k B (δ a):=by
 rw[δ.leibniz,map_add];simp[smul_eq_mul]
noncomputable instance : AddCommGroup (PtDer k B) where
 add_assoc _ _ _:=q83 (add_assoc _ _ _)
 zero_add _:=q83 (zero_add _)
 add_zero _:=q83 (add_zero _)
 neg_add_cancel _:=q83 (neg_add_cancel _)
 add_comm _ _:=q83 (add_comm _ _)
 sub_eq_add_neg _ _:=rfl
 nsmul:= nsmulRec
 zsmul:=zsmulRec
noncomputable instance : Module k (PtDer k B) where
 one_smul _:=q83 (one_smul _ _)
 mul_smul _ _ _:=q83 (mul_smul _ _ _)
 smul_zero _:=q83 (smul_zero _)
 smul_add _ _ _:=q83 (smul_add _ _ _)
 add_smul _ _ _:=q83 (add_smul _ _ _)
 zero_smul _:=q83 (zero_smul _ _)
noncomputable instance : Bracket (PtDer k B) (PtDer k B) :=
 ⟨fun D₁ D₂ =>
   { toLinearMap:=(counitAlgHom k B).toLinearMap ∘ₗ
       (⁅invDer D₁,invDer D₂⁆ : Derivation k B B).toLinearMap
     leibniz:=q84 ⁅invDer D₁,invDer D₂⁆ }⟩
private lemma q85 (D₁ D₂:PtDer k B) (b:B) : invDer D₁ (invDer D₂ b)=(TensorProduct.rid k B)
       (((counitAlgHom k B).toLinearMap ∘ₗ
         (invDer D₁).toLinearMap ∘ₗ (invDer D₂).toLinearMap).lTensor B (Coalgebra.comul b)):=by
 change (TensorProduct.rid k B) (D₁.toLinearMap.lTensor B (Coalgebra.comul (invDer D₂ b)))=_
 rw[q24 D₂ b]
 induction Coalgebra.comul (R:=k) b using TensorProduct.induction_on with
 | zero=>simp
 | tmul u v =>
   change D₁.toLinearMap (invDer D₂ v)•u =
     counitAlgHom k B (invDer D₁ (invDer D₂ v))•u
   rw[q23 D₁]
 | add x y hx hy=>simp only [map_add] at hx hy ⊢;rw[hx,hy]
private lemma q86 (D₁ D₂:PtDer k B) :
   invDer ⁅D₁,D₂⁆ = ⁅invDer D₁,invDer D₂⁆ := by
 ext b
 change (TensorProduct.rid k B)
   (((counitAlgHom k B).toLinearMap ∘ₗ
     ((invDer D₁).toLinearMap ∘ₗ (invDer D₂).toLinearMap -
      (invDer D₂).toLinearMap ∘ₗ (invDer D₁).toLinearMap)).lTensor B (Coalgebra.comul b)) =
   invDer D₁ (invDer D₂ b) - invDer D₂ (invDer D₁ b)
 rw[LinearMap.comp_sub,LinearMap.lTensor_sub,LinearMap.sub_apply,map_sub,
   ← q85,← q85]
private lemma q87 : Injective (invDer (k:=k) (A:=B)):= fun D₁ D₂ h =>
 q83 <| LinearMap.ext fun b=>by
   rw[← q23 D₁,← q23 D₂,h]
private lemma q88 (D₁ D₂:PtDer k B) : invDer (D₁+D₂)=invDer D₁+invDer D₂:=by
 ext b;change (TensorProduct.rid k B) ((D₁.toLinearMap+D₂.toLinearMap).lTensor B _)=_
 rw[LinearMap.lTensor_add,LinearMap.add_apply,map_add];rfl
private lemma q89 (c:k) (D:PtDer k B) : invDer (c•D)=c•invDer D:=by
 ext b;change (TensorProduct.rid k B) ((c•D.toLinearMap).lTensor B _)=_
 rw[LinearMap.lTensor_smul,LinearMap.smul_apply,map_smul];rfl
private lemma q90 : invDer (0:PtDer k B)=0:=by
 ext b;change (TensorProduct.rid k B) ((0:B →ₗ[k] k).lTensor B _)=0;simp
noncomputable instance : LieRing (PtDer k B) where
 add_lie _ _ _:=q87 (by simp only [q86,q88,add_lie])
 lie_add _ _ _:=q87 (by simp only [q86,q88,lie_add])
 lie_self _:=q87 (by rw[q86,lie_self,q90])
 leibniz_lie D₁ D₂ D₃:=q87 (by
   simp only [q86,q88]
   exact leibniz_lie (invDer D₁) (invDer D₂) (invDer D₃))
noncomputable instance : LieAlgebra k (PtDer k B) where
 lie_smul c D₁ D₂:=q87 (by
   rw[q86,q89,q89,q86]
   ext b;change invDer D₁ (c•invDer D₂ b) - c•invDer D₂ (invDer D₁ b) =
     c•(invDer D₁ (invDer D₂ b) - invDer D₂ (invDer D₁ b))
   rw[(invDer D₁).map_smul,smul_sub])
private lemma q91 [FiniteType k B] : Module.Finite k (PtDer k B):=by
 obtain ⟨S,hS⟩:=(inferInstance:FiniteType k B).out
 have h1 : ∀ D : PtDer k B,D.toLinearMap 1=0:= fun D=>by
   have h:=D.leibniz 1 1
   rw[mul_one,map_one (counitAlgHom k B),one_smul] at h
   simpa using congrArg (· - D.toLinearMap 1) h.symm
 let ev : PtDer k B →ₗ[k] (S→ k) :=
   { toFun:= fun D s=>D.toLinearMap s.1
     map_add':= fun _ _=>rfl
     map_smul':= fun _ _=>rfl }
 refine Module.Finite.of_injective ev fun D₁ D₂ heq=>q83 <| LinearMap.ext fun b => ?_
 let A0 : Subalgebra k B :=
   { carrier:={x:B | D₁.toLinearMap x=D₂.toLinearMap x}
     zero_mem':=by simp
     one_mem':=by change D₁.toLinearMap 1=D₂.toLinearMap 1;rw[h1,h1]
     add_mem':= fun ha hb=>by change D₁.toLinearMap _=_;rw[map_add,map_add,ha,hb]
     mul_mem':= fun ha hb=>by
       change D₁.toLinearMap _=_;rw[D₁.leibniz,D₂.leibniz,ha,hb]
     algebraMap_mem':= fun c=>by
       change D₁.toLinearMap _=_;simp[algebraMap_eq_smul_one,h1] }
 have htop : A0 = ⊤ := top_unique (hS ▸ Algebra.adjoin_le fun s hs=>congrFun heq ⟨s,hs⟩)
 exact (show b∈A0 from htop.symm ▸ Algebra.mem_top)
private lemma q92 {ι : Type*} [Fintype ι] {Θ : Matrix ι ι B}
   (hΘ : ∀ i j,Coalgebra.comul (R:=k) (Θ i j)=∑ s : ι,Θ i s ⊗ₜ[k] Θ s j)
   (D:PtDer k B) (i j:ι) : invDer D (Θ i j)=∑ s : ι,D.toLinearMap (Θ s j) • Θ i s:=by
 change (TensorProduct.rid k B) (D.toLinearMap.lTensor B (Coalgebra.comul (Θ i j)))=_
 rw[hΘ i j,map_sum,map_sum];simp
private lemma q93 {ι : Type*} [Fintype ι] {Θ : Matrix ι ι B}
   (hΘ : ∀ i j,Coalgebra.comul (R:=k) (Θ i j)=∑ s : ι,Θ i s ⊗ₜ[k] Θ s j) (D₁ D₂:PtDer k B) :
   Θ.map ⁅D₁,D₂⁆.toLinearMap = Θ.map D₁.toLinearMap * Θ.map D₂.toLinearMap -
     Θ.map D₂.toLinearMap * Θ.map D₁.toLinearMap:=by
 have hcomp : ∀ E₁ E₂ : PtDer k B,∀ i j : ι,
     counitAlgHom k B (invDer E₁ (invDer E₂ (Θ i j))) =
       (Θ.map E₁.toLinearMap * Θ.map E₂.toLinearMap) i j:= fun E₁ E₂ i j=>by
   rw[q92 hΘ E₂ i j,map_sum,map_sum,Matrix.mul_apply]
   refine sum_congr rfl fun s _ => ?_
   rw[(invDer E₁).map_smul,map_smul,q23 E₁,smul_eq_mul,mul_comm];rfl
 ext i j
 change counitAlgHom k B (invDer D₁ (invDer D₂ (Θ i j)) -
   invDer D₂ (invDer D₁ (Θ i j)))=_
 rw[map_sub,hcomp,hcomp,Matrix.sub_apply]
structure MatComod (k B:Type u) [Field k] [CommRing B] [Bialgebra k B]
   (ι : Type) [Fintype ι] [DecidableEq ι] where
 Θ : Matrix ι ι B
 comul_eq : ∀ i j,Coalgebra.comul (R:=k) (Θ i j)=∑ s : ι,Θ i s ⊗ₜ[k] Θ s j
 counit_eq : ∀ i j,counitAlgHom k B (Θ i j)=(1:Matrix ι ι k) i j
def ComodSpace {ι : Type} [Fintype ι] [DecidableEq ι] (_:MatComod k B ι) : Type u := ι → k
noncomputable instance {ι : Type} [Fintype ι] [DecidableEq ι] (C:MatComod k B ι) :
   AddCommGroup (ComodSpace C):=Pi.addCommGroup
noncomputable instance {ι : Type} [Fintype ι] [DecidableEq ι] (C:MatComod k B ι) :
   Module k (ComodSpace C):=Pi.module ι (fun _=>k) k
instance {ι : Type} [Fintype ι] [DecidableEq ι] (C:MatComod k B ι) :
   Module.Finite k (ComodSpace C):=Module.Finite.pi
noncomputable instance {ι : Type} [Fintype ι] [DecidableEq ι] (C:MatComod k B ι) :
   LieRingModule (PtDer k B) (ComodSpace C) where
 bracket D v:= mulVec (C.Θ.map D.toLinearMap) v
 add_lie D₁ D₂ v:=by
   change mulVec (C.Θ.map (D₁.toLinearMap+D₂.toLinearMap)) v=_
   have h : C.Θ.map (D₁.toLinearMap+D₂.toLinearMap) =
       C.Θ.map D₁.toLinearMap+C.Θ.map D₂.toLinearMap:=by ext;rfl
   exact congrFun (congrArg (fun M=>mulVec M v) h) |> fun _=>by
     rw[h];exact Matrix.add_mulVec _ _ v
 lie_add D v₁ v₂:=Matrix.mulVec_add _ v₁ v₂
 leibniz_lie D₁ D₂ v:=by
   let M₁:=C.Θ.map D₁.toLinearMap
   let M₂:=C.Θ.map D₂.toLinearMap
   have hbr : mulVec (C.Θ.map ⁅D₁,D₂⁆.toLinearMap) v =
       mulVec M₁ (mulVec M₂ v) - mulVec M₂ (mulVec M₁ v):=by
     have h1:=(congrArg (fun M=>mulVec M v) (q93 C.comul_eq D₁ D₂)).trans
       (Matrix.sub_mulVec (M₁*M₂) (M₂*M₁) v)
     exact h1.trans (congrArg₂ (· - ·) (Matrix.mulVec_mulVec v M₁ M₂).symm
       (Matrix.mulVec_mulVec v M₂ M₁).symm)
   exact (sub_add_cancel (mulVec M₁ (mulVec M₂ v))
     (mulVec M₂ (mulVec M₁ v))).symm.trans
     (congrArg (· + mulVec M₂ (mulVec M₁ v)) hbr.symm)
noncomputable instance {ι : Type} [Fintype ι] [DecidableEq ι] (C:MatComod k B ι) :
   LieModule k (PtDer k B) (ComodSpace C) where
 smul_lie c D v:=by
   have h : C.Θ.map (c•D.toLinearMap)=c•C.Θ.map D.toLinearMap:=by ext;rfl
   exact (congrArg (fun M:Matrix ι ι k=>mulVec M v) h).trans (Matrix.smul_mulVec _ _ _)
 lie_smul _ _ _:=Matrix.mulVec_smul _ _ _
private lemma q94 {ι : Type} [Fintype ι] [DecidableEq ι] (C:MatComod k B ι)
   (hsepB:∀ b : B,(∀ g : B →ₐ[k] k,g b=0)→ b=0) (htayB:∀ b : B,(∀ L : List (PtDer k B),
       counitAlgHom k B (L.foldr (fun D x=>invDer D x) b)=0)→ b=0)
   (U:Submodule k (ComodSpace C)) : (∀ g : B →ₐ[k] k,∀ v∈U,mulVec (C.Θ.map g) v∈U) ↔
   (∀ D : PtDer k B,∀ v∈U,(⁅D,v⁆ : ComodSpace C)∈U):=by
 have hmem_of_dual : ∀ w : ComodSpace C,
     (∀ ξ : Module.Dual k (ComodSpace C),(∀ u∈U,ξ u=0) → ξ w=0)→ w∈U:=by
   intro w hw;by_contra hnot
   obtain ⟨Uc,hUc⟩:=U.exists_isCompl
   let q : ComodSpace C ⧸ U:=U.mkQ w
   have hq0 : q≠0:= fun h=>hnot ((Submodule.Quotient.mk_eq_zero U).mp h)
   let bq:=ofVectorSpace k (ComodSpace C ⧸ U)
   have hex : ∃ idx,bq.coord idx q≠0:=by
     by_contra hall;push Not at hall;apply hq0
     apply bq.repr.injective;rw[map_zero];ext idx;exact hall idx
   rcases hex with ⟨idx,hidx⟩
   exact hidx (hw ((bq.coord idx).comp U.mkQ) fun u hu=>by
     simp[(Submodule.Quotient.mk_eq_zero U).mpr hu])
 have hξ_sum : ∀ (ξ : Module.Dual k (ComodSpace C)) (f:ComodSpace C),
     ξ f=∑ i : ι,f i * ξ (Pi.single i (1:k) : ComodSpace C):= fun ξ f=>by
   have hf : f=∑ i : ι,f i•(Pi.single i (1:k) : ComodSpace C) :=
     funext fun i=>by
       change f i=(∑ r : ι,f r•(Pi.single r (1:k) : ι → k)) i
       rw[Finset.sum_apply,sum_eq_single i
         (fun r _ hr=>by simp[Ne.symm hr])
         (fun h=>absurd (mem_univ i) h)];simp
   exact (congrArg ξ hf).trans ((map_sum ξ _ _).trans
     (sum_congr rfl fun i _ =>
       (ξ.map_smul (f i) (Pi.single i (1:k) : ComodSpace C)).trans (smul_eq_mul _ _)))
 constructor
 · intro hG D v hv
   refine hmem_of_dual _ fun ξ hξ => ?_
   let b : B:=∑ i : ι,∑ j : ι,(ξ (Pi.single i 1)* v j)•C.Θ i j
   have hb0 : b=0:=hsepB b fun g=>by
     simp only [b,map_sum,map_smul,smul_eq_mul]
     have h0 : ∑ i : ι,(∑ j : ι,g (C.Θ i j)* v j) * ξ (Pi.single i 1)=0 :=
       (hξ_sum ξ (mulVec (C.Θ.map g) v)).symm.trans (hξ _ (hG g v hv))
     rw[← h0];exact sum_congr rfl fun i _=>by
       rw[sum_mul];exact sum_congr rfl fun j _=>by ring
   have hDb:=congrArg D.toLinearMap hb0
   rw[map_zero] at hDb
   simp only [b,map_sum,map_smul,smul_eq_mul] at hDb
   rw[hξ_sum ξ ⁅D,v⁆,← hDb]
   exact sum_congr rfl fun i _=>by
     change (∑ j : ι,D.toLinearMap (C.Θ i j)* v j) * ξ (Pi.single i 1)=_
     rw[sum_mul];exact sum_congr rfl fun j _=>by ring
 · intro hL g v hv
   refine hmem_of_dual _ fun ξ hξ => ?_
   let matCoeff (w:ComodSpace C) : B :=
     ∑ i : ι,∑ j : ι,(ξ (Pi.single i 1)*w j)•C.Θ i j
   have hstep : ∀ (D:PtDer k B) (w:ComodSpace C),
       invDer D (matCoeff w)= matCoeff ⁅D,w⁆ := fun D w=>by
     simp only [matCoeff,map_sum,(invDer D).map_smul,q92 C.comul_eq,smul_sum,
       smul_smul]
     refine sum_congr rfl fun i _ => ?_
     rw[sum_comm]
     refine sum_congr rfl fun s _ => ?_
     rw[← sum_smul];congr 1
     change ∑ j : ι,ξ (Pi.single i 1)*w j*D.toLinearMap (C.Θ s j) =
       ξ (Pi.single i 1)*(mulVec (C.Θ.map D.toLinearMap) w) s
     simp only [mulVec,dotProduct,Matrix.map_apply,mul_sum]
     exact sum_congr rfl fun _ _=>by ring
   have hfold : ∀ (L:List (PtDer k B)) (w:ComodSpace C),w∈U →
       L.foldr (fun D x=>invDer D x) (matCoeff w) ∈
         {x:B | ∃ u∈U,x= matCoeff u}:=by
     intro L;induction L with
     | nil=>intro w hw;exact ⟨w,hw,rfl⟩
     | cons D L ih =>
       intro w hw
       rcases ih w hw with ⟨u,hu,heq⟩
       change invDer D (L.foldr _ _)∈_
       rw[heq,hstep D u];exact ⟨⁅D,u⁆,hL D u hu,rfl⟩
   have hcoun : ∀ u∈U,counitAlgHom k B (matCoeff u)=0:= fun u hu=>by
     simp only [matCoeff,map_sum,map_smul,C.counit_eq,Matrix.one_apply,smul_eq_mul]
     have h1 : ∑ i : ι,∑ j : ι,ξ (Pi.single i 1)*u j*(if i=j then (1:k) else 0) =
         ∑ i : ι,u i * ξ (Pi.single i 1) :=
       sum_congr rfl fun i _=>by
         rw[sum_eq_single i]
         · simp[mul_comm]
         · intro j _ hj;simp[Ne.symm hj]
         · intro h;exact absurd (mem_univ i) h
     rw[h1];exact (hξ_sum ξ u).symm.trans (hξ u hu)
   have hb0 : matCoeff v=0:=htayB (matCoeff v) fun L=>by
     rcases hfold L v hv with ⟨u,hu,heq⟩;rw[heq];exact hcoun u hu
   have hgv:=congrArg g hb0;rw[map_zero] at hgv
   simp only [matCoeff,map_sum,map_smul,smul_eq_mul] at hgv
   rw[hξ_sum ξ (mulVec (C.Θ.map g) v),← hgv]
   exact sum_congr rfl fun i _=>by
     change (∑ j : ι,g (C.Θ i j)* v j) * ξ (Pi.single i 1)=_
     rw[sum_mul];exact sum_congr rfl fun j _=>by ring
private lemma q95 {ι : Type} [Fintype ι] [DecidableEq ι] (C:MatComod k B ι)
   (htayB:∀ b : B,(∀ L : List (PtDer k B),
       counitAlgHom k B (L.foldr (fun D x=>invDer D x) b)=0)→ b=0)
   {v:ComodSpace C} (hv:∀ D : PtDer k B,(⁅D,v⁆ : ComodSpace C)=0)
   (g:B →ₐ[k] k) : mulVec (C.Θ.map g) v= v:=by
 ext i
 let b : B:=(∑ j : ι,v j•C.Θ i j) - algebraMap k B (v i)
 have hD : ∀ D : PtDer k B,invDer D b=0:= fun D=>by
   simp only [b,map_sub,Derivation.map_algebraMap,sub_zero,map_sum,(invDer D).map_smul,
     q92 C.comul_eq,smul_sum,smul_smul]
   rw[sum_comm]
   refine sum_eq_zero fun s _ => ?_
   rw[← sum_smul]
   have h0 : (⁅D,v⁆ : ComodSpace C) s=0:=by rw[hv D];rfl
   change (∑ j : ι,v j*D.toLinearMap (C.Θ s j))•C.Θ i s=0
   have heq : ∑ j : ι,v j*D.toLinearMap (C.Θ s j)=(⁅D,v⁆ : ComodSpace C) s:=by
     change _=(mulVec (C.Θ.map D.toLinearMap) v) s
     simp[mulVec,dotProduct,mul_comm]
   rw[heq,h0,zero_smul]
 have hb0 : b=0:=htayB b fun L=>by
   cases L with
   | nil =>
     simp only [List.foldr_nil,b,map_sub,AlgHom.commutes,map_sum,map_smul,C.counit_eq,
       Matrix.one_apply,smul_eq_mul]
     rw[sum_eq_single i (fun j _ hj=>by simp[Ne.symm hj])
       (fun h=>absurd (mem_univ i) h)]
     simp
   | cons D L =>
     have : ∀ M : List (PtDer k B),M.foldr (fun E x=>invDer E x) b=0 ∨
         M.foldr (fun E x=>invDer E x) b=b:= fun M=>by
       induction M with
       | nil=>exact Or.inr rfl
       | cons E M ih =>
         left;change invDer E _=0
         rcases ih with h | h <;> rw[h] <;> [exact map_zero _;exact hD E]
     change counitAlgHom k B (invDer D _)=0
     rcases this L with h | h <;> rw[h]
     · simp
     · rw[hD D,map_zero]
 have hg:=congrArg g hb0
 simp only [b,map_sub,map_sum,map_smul,AlgHom.commutes,smul_eq_mul,map_zero] at hg
 simpa[mulVec,dotProduct,mul_comm] using sub_eq_zero.mp hg
private lemma q96 {k G V:Type u} [Field k] [Group G]
   [AddCommGroup V] [Module k V] [Module.Finite k V] [Nontrivial V] (ρ : G →* (V →ₗ[k] V))
   (hsimple:∀ U : Submodule k V,(∀ g : G,∀ v∈U,ρ g v∈U)→U = ⊥ ∨ U = ⊤)
   (H:Subgroup G) (hH:H.Normal) : ∃ T : Set (Submodule k V),
     (∀ W∈T,W ≠ ⊥ ∧ (∀ h∈H,∀ w∈W,ρ h w∈W) ∧
       (∀ N : Submodule k V,N≤W→(∀ h∈H,∀ x∈N,ρ h x∈N)→N = ⊥ ∨ N=W))∧sSup T = ⊤ := by
 classical
 have hpos : 0 < finrank k V:=Module.finrank_pos
 let P : ℕ→Prop:= fun r =>
   ∃ W : Submodule k V,(∀ h∈H,∀ w∈W,ρ h w∈W)∧ finrank k W=r+1
 have hPex : ∃ r,P r:=⟨finrank k V - 1,⊤,fun _ _ _ _=>mem_top,
   by rw[finrank_top,Nat.sub_add_cancel hpos]⟩
 obtain ⟨W₀,hW₀_inv,hW₀_fr⟩:=Nat.find_spec hPex
 have hW₀_ne : W₀ ≠ ⊥ := fun h=>by rw[h,finrank_bot] at hW₀_fr;omega
 have hW₀_irr : ∀ N : Submodule k V,N≤W₀→(∀ h∈H,∀ x∈N,ρ h x∈N) →
     N = ⊥ ∨ N=W₀:= fun N hN hNinv=>by
   by_cases h0 : finrank k N=0
   · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
   · right;apply Submodule.eq_of_le_of_finrank_eq hN
     have:=Submodule.finrank_mono hN
     have:=Nat.find_min' hPex ⟨N,hNinv,show finrank k N=(finrank k N - 1)+1 by omega⟩
     omega
 let T : Set (Submodule k V):=Set.range fun g : G=>W₀.map (ρ g)
 have hpart1 : ∀ W∈T,W ≠ ⊥ ∧ (∀ h∈H,∀ w∈W,ρ h w∈W) ∧
     (∀ N : Submodule k V,N≤W→(∀ h∈H,∀ x∈N,ρ h x∈N)→N = ⊥ ∨ N=W):=by
   rintro _ ⟨g,rfl⟩
   have hlinv : ∀ x : V,ρ g⁻¹ (ρ g x)=x:= fun x=>by
     change (ρ g⁻¹ * ρ g) x=x;rw[← map_mul,inv_mul_cancel,map_one];rfl
   have hrinv : ∀ x : V,ρ g (ρ g⁻¹ x)=x:= fun x=>by
     change (ρ g * ρ g⁻¹) x=x;rw[← map_mul,mul_inv_cancel,map_one];rfl
   refine ⟨?_,?_,?_⟩
   · intro hbot;apply hW₀_ne;rw[eq_bot_iff];intro w hw
     have h0 : ρ g w=0:=(eq_bot_iff.mp hbot) ⟨w,hw,rfl⟩
     change w=0;rw[← hlinv w,h0,map_zero]
   · rintro h hh _ ⟨w,hw,rfl⟩
     have hconj : g⁻¹ * h* g∈H:=by
       have:=hH.conj_mem h hh g⁻¹;rwa[inv_inv] at this
     refine ⟨ρ (g⁻¹ * h* g) w,hW₀_inv _ hconj w hw,?_⟩
     change (ρ g * ρ (g⁻¹ * h* g)) w=(ρ h * ρ g) w
     rw[← map_mul,← map_mul];group
   · intro N hN hNinv
     let N' : Submodule k V:=N.map (ρ g⁻¹)
     have hN'le : N'≤W₀:=by
       rintro _ ⟨x,hx,rfl⟩;rcases hN hx with ⟨w,hw,rfl⟩;rwa[hlinv]
     have hN'inv : ∀ h∈H,∀ y∈N',ρ h y∈N':=by
       rintro h hh _ ⟨x,hx,rfl⟩
       refine ⟨ρ (g*h* g⁻¹) x,hNinv _ (hH.conj_mem h hh g) x hx,?_⟩
       change (ρ g⁻¹ * ρ (g*h* g⁻¹)) x=(ρ h * ρ g⁻¹) x
       rw[← map_mul,← map_mul];group
     rcases hW₀_irr N' hN'le hN'inv with hb | ht
     · left;rw[eq_bot_iff];intro x hx
       have h0 : ρ g⁻¹ x=0:=(eq_bot_iff.mp hb) ⟨x,hx,rfl⟩
       change x=0;rw[← hrinv x,h0,map_zero]
     · right;refine le_antisymm hN ?_
       rintro _ ⟨w,hw,rfl⟩
       have hw' : w∈N':=ht ▸ hw
       rcases hw' with ⟨x,hx,rfl⟩;rwa[hrinv]
 refine ⟨T,hpart1,?_⟩
 have hGinv : ∀ g : G,∀ v∈sSup T,ρ g v∈sSup T:= fun g v hv=>by
   have hle : sSup T≤(sSup T).comap (ρ g):=sSup_le fun W hW=>by
     rcases hW with ⟨g',rfl⟩
     rintro _ ⟨w,hw,rfl⟩
     have hmem : W₀.map (ρ (g* g'))∈T:=⟨g* g',rfl⟩
     exact le_sSup hmem ⟨w,hw,by rw[map_mul];rfl⟩
   exact hle hv
 rcases hsimple (sSup T) hGinv with hb | ht
 · exfalso;apply hW₀_ne
   have hle : W₀ ≤ sSup T:= fun w hw=>by
     have hm1 : W₀.map (ρ 1)∈T:=⟨1,rfl⟩
     exact le_sSup hm1 ⟨w,hw,by rw[map_one];rfl⟩
   exact eq_bot_iff.mpr (hle.trans (eq_bot_iff.mp hb))
 · exact ht
private lemma q97 {ι : Type} [Fintype ι] [DecidableEq ι]
   (C:MatComod k B ι) (Θinv : Matrix ι ι B) (hinvL:Θinv*C.Θ = 1) (hinvR:C.Θ * Θinv=1)
   (z:PtDer k B) (hspan:sSup {U:Submodule k (ComodSpace C) |
     ∃ c : k,∀ w∈U,(⁅z,w⁆ : ComodSpace C)=c•w} = ⊤) :
   (∀ i j : ι,C.Θ i j∈Submodule.span k {b:B | ∃ c : k,invDer z b=c•b}) ∧
   (∀ i j : ι,Θinv i j∈Submodule.span k {b:B | ∃ c : k,invDer z b=c•b}):=by
 let Eig : Submodule k B:=Submodule.span k {b:B | ∃ c : k,invDer z b=c•b}
 classical
 have hcol : ∀ (i:ι) (w:ComodSpace C),
     ∑ j : ι,w j•C.Θ i j∈Eig:= fun i w=>by
   let S0 : Submodule k (ComodSpace C) :=
     { carrier:={u | ∑ j : ι,u j•C.Θ i j∈Eig}
       zero_mem':=by
         change ∑ j : ι,(0:k)•C.Θ i j∈Eig;simp
       add_mem':= fun {a b} ha hb=>by
         change ∑ j : ι,(a j+b j)•C.Θ i j∈Eig
         simp only [add_smul,sum_add_distrib];exact add_mem ha hb
       smul_mem':= fun r u hu=>by
         change ∑ j : ι,(r*u j)•C.Θ i j∈Eig
         simp only [mul_smul,← smul_sum];exact Submodule.smul_mem Eig r hu }
   have hle : sSup {U:Submodule k (ComodSpace C) |
       ∃ c : k,∀ u∈U,(⁅z,u⁆ : ComodSpace C)=c•u}≤S0 :=
     sSup_le fun U ⟨c,hc⟩ u hu=>Submodule.subset_span ⟨c,by
       simp only [map_sum,(invDer z).map_smul,q92 C.comul_eq,smul_sum,
         smul_smul,smul_sum]
       rw[sum_comm]
       refine sum_congr rfl fun s _ => ?_
       rw[← sum_smul];congr 1
       have hcs:=congrFun (hc u hu) s
       change (mulVec (C.Θ.map z.toLinearMap) u) s=c*u s at hcs
       rw[← hcs];simp[mulVec,dotProduct,mul_comm]⟩
   exact hle (hspan.symm ▸ mem_top)
 have hΘ : ∀ i j : ι,C.Θ i j∈Eig:= fun i j=>by
   have h0:=hcol i (Pi.single j 1)
   have heq : ∑ r : ι,(Pi.single j (1:k) : ι → k) r•C.Θ i r=C.Θ i j:=by
     rw[sum_eq_single j (fun r _ hr=>by simp[hr])
       (fun h=>absurd (mem_univ j) h)]
     simp
   exact heq ▸ h0
 let Mz : Matrix ι ι k:=C.Θ.map z.toLinearMap
 have hinv_der : ∀ i j : ι,invDer z (Θinv i j) = - ∑ s : ι,Mz i s • Θinv s j:=by
   have hprod : Θinv.map (invDer z)*C.Θ + Θinv*(C.Θ.map (invDer z))=0:=by
     ext a b
     have h0:=congrArg (invDer z) (congrFun (congrFun hinvL a) b)
     have hr : invDer z ((1:Matrix ι ι B) a b)=0:=by
       rw[Matrix.one_apply];split_ifs <;> simp
     rw[hr,Matrix.mul_apply,map_sum] at h0
     simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,← sum_add_distrib]
     refine (sum_congr rfl fun s _ => ?_).trans h0
     rw[(invDer z).leibniz,smul_eq_mul,smul_eq_mul];ring
   have hCM : C.Θ.map (invDer z)=C.Θ * Mz.map (algebraMap k B):=by
     ext a b;simp[q92 C.comul_eq,Matrix.mul_apply,Mz,smul_def,mul_comm]
   rw[hCM,← Matrix.mul_assoc,hinvL,one_mul] at hprod
   have h1 : Θinv.map (invDer z)*C.Θ = -(Mz.map (algebraMap k B)) :=
     eq_neg_of_add_eq_zero_left hprod
   have h2:=congrArg (· * Θinv) h1
   rw[Matrix.mul_assoc,hinvR,mul_one,neg_mul] at h2
   intro i j
   have hij:=congrFun (congrFun h2 i) j
   simpa[Matrix.mul_apply,smul_def] using hij
 let T : Module.End k (ComodSpace C):=Matrix.mulVecLin Mz
 have hdual_eig : ∀ ξ : Module.Dual k (ComodSpace C),
     ξ ∈ Submodule.span k {η : Module.Dual k (ComodSpace C) |
       ∃ c : k,∀ v,η (T v)=c * η v}:=by
   let ES : Set (ComodSpace C):={u | ∃ c : k,T u=c•u}
   have hES_top : Submodule.span k ES = ⊤ := eq_top_iff.mpr fun v _=>by
     have hv : v∈sSup {U:Submodule k (ComodSpace C) |
         ∃ c : k,∀ u∈U,(⁅z,u⁆ : ComodSpace C)=c•u}:=hspan.symm ▸ mem_top
     have hle : sSup {U:Submodule k (ComodSpace C) |
         ∃ c : k,∀ u∈U,(⁅z,u⁆ : ComodSpace C)=c•u}≤Submodule.span k ES :=
       sSup_le fun U ⟨c,hc⟩ u hu=>Submodule.subset_span ⟨c,hc u hu⟩
     exact hle hv
   obtain ⟨J,hJsub,hJsp,hJli⟩:=exists_linearIndependent k ES
   let eb : Module.Basis J k (ComodSpace C) :=
     Module.Basis.mk hJli (by rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,hJsp,hES_top])
   have : Finite J:=Module.Finite.finite_basis eb
   let _ : Fintype J:=Fintype.ofFinite J
   intro ξ
   have hξ : ξ = ∑ t : J,ξ (eb t)•eb.coord t:=LinearMap.ext fun v=>by
     conv_lhs=>rw[← eb.sum_repr v]
     rw[map_sum,LinearMap.sum_apply]
     exact sum_congr rfl fun s _=>by
       rw[ξ.map_smul,LinearMap.smul_apply,coord_apply,smul_eq_mul,
         smul_eq_mul,mul_comm]
   rw[hξ]
   refine Submodule.sum_mem _ fun t _=>Submodule.smul_mem _ _ (Submodule.subset_span ?_)
   have hmem : ∀ s : J,∃ c : k,T (eb s)=c•eb s:= fun s=>by
     have hs : (s:ComodSpace C)∈ES:=hJsub s.2
     have heb : eb s=(s:ComodSpace C):=Module.Basis.mk_apply hJli _ s
     rw[heb];exact hs
   let cf : J→ k:= fun s=>Classical.choose (hmem s)
   have hcf : ∀ s : J,T (eb s)=cf s•eb s:= fun s=>choose_spec (hmem s)
   refine ⟨cf t,fun v => ?_⟩
   have hv_eq : v=∑ s : J,eb.repr v s•eb s:=(eb.sum_repr v).symm
   have hL : eb.coord t (T v)=∑ s : J,eb.repr v s*(cf s*if s=t then 1 else 0):=by
     conv_lhs=>rw[hv_eq,map_sum,map_sum]
     refine sum_congr rfl fun s _ => ?_
     rw[map_smul,hcf s,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
       coord_apply,repr_self,single_apply]
   have hR : cf t*eb.coord t v=∑ s : J,eb.repr v s*(cf s*if s=t then 1 else 0):=by
     rw[sum_eq_single t (fun s _ hs=>by rw[if_neg hs,mul_zero,mul_zero])
       (fun h=>absurd (mem_univ t) h),if_pos rfl,mul_one,mul_comm]
     rfl
   exact hL.trans hR.symm
 refine ⟨hΘ,fun i j => ?_⟩
 let e1 : ι → ComodSpace C:= fun r=>Pi.single r 1
 have hrow : ∀ ξ : Module.Dual k (ComodSpace C),
     ∑ r : ι,ξ (e1 r) • Θinv r j∈Eig:= fun ξ =>
   span_induction
     (fun η ⟨c,hc⟩=>Submodule.subset_span ⟨-c,by
       simp only [map_sum,(invDer z).map_smul,hinv_der,smul_neg,sum_neg_distrib,
         smul_sum,smul_smul]
       rw[sum_comm,← sum_neg_distrib]
       refine sum_congr rfl fun y _ => ?_
       rw[← sum_smul,neg_mul,neg_smul]
       refine congrArg (fun t:k => -(t • Θinv y j)) ?_
       have hTs : T (e1 y)=∑ r : ι,Mz r y•e1 r :=
         funext fun r=>by
           change (mulVec Mz (Pi.single y 1)) r =
             (∑ r' : ι,Mz r' y•(Pi.single r' (1:k) : ι → k)) r
           rw[Finset.sum_apply,sum_eq_single r
             (fun r' _ hr'=>by simp[Ne.symm hr'])
             (fun h=>absurd (mem_univ r) h)]
           simp[mulVec,dotProduct,Pi.single_apply]
       exact ((sum_congr rfl fun r _=>by
           rw[mul_comm,← smul_eq_mul,← η.map_smul]).trans
         (map_sum η _ _).symm).trans ((congrArg η hTs.symm).trans (hc (e1 y)))⟩)
     (by simp only [LinearMap.zero_apply,zero_smul,Finset.sum_const_zero,zero_mem])
     (fun a b _ _ ha hb=>by
       simp only [LinearMap.add_apply,add_smul,sum_add_distrib];exact add_mem ha hb)
     (fun r a _ ha=>by
       simp only [LinearMap.smul_apply,smul_eq_mul,mul_smul,← smul_sum]
       exact Submodule.smul_mem Eig r ha)
     (hdual_eig ξ)
 let piI : Module.Dual k (ComodSpace C) :=
   { toFun:= fun v=>v i,map_add':= fun _ _=>rfl,map_smul':= fun _ _=>rfl }
 have h0:=hrow piI
 have heq : ∑ r : ι,piI (e1 r) • Θinv r j = Θinv i j:=by
   rw[sum_eq_single i (fun r _ hr=>by
       change (Pi.single r (1:k) : ι → k) i • Θinv r j=0
       rw[Pi.single_eq_of_ne' hr,zero_smul])
     (fun h=>absurd (mem_univ i) h)]
   change (Pi.single i (1:k) : ι → k) i • Θinv i j = Θinv i j
   rw[Pi.single_eq_same,one_smul]
 rwa[heq] at h0
private lemma q98 [IsDomain B] [FiniteType k B]
   (hsepB:∀ b : B,(∀ g : B →ₐ[k] k,g b=0)→ b=0) (antiB:B →ₐ[k] B)
   (hanti_left:∀ (g:B →ₐ[k] k) (b:B),
     g ((TensorProduct.lid k B) ((g.comp antiB).toLinearMap.rTensor B (Coalgebra.comul b))) =
       counitAlgHom k B b) (hanti_right:∀ (g:B →ₐ[k] k) (b:B),
     (TensorProduct.lid k B) ((g.comp antiB).toLinearMap.rTensor B
       (Coalgebra.comul ((TensorProduct.lid k B) (g.toLinearMap.rTensor B (Coalgebra.comul b)))))=b)
   {m:ℕ} {ι : Fin m→Type*} [∀ a,Fintype (ι a)] (Θ : ∀ a : Fin m,Matrix (ι a) (ι a) B)
   (hΘ_comul : ∀ a i j,Coalgebra.comul (R:=k) (Θ a i j)=∑ s : ι a,Θ a i s ⊗ₜ[k] Θ a s j)
   (hfaith:∀ D : PtDer k B,(∀ a i j,D.toLinearMap (Θ a i j)=0)→D=0)
   (B₁:Subalgebra k B) (hΘ_mem : ∀ a i j,Θ a i j∈B₁)
   (Δ : Derivation k B (FractionRing B)) (hΔ : ∀ b∈B₁,Δ b=0) : Δ = 0:=by
 classical
 by_contra hne
 have hex : ∃ b₀ : B,Δ b₀≠0:=by
   by_contra hall;push Not at hall;exact hne (Derivation.ext hall)
 rcases hex with ⟨b₀,hb₀⟩
 obtain ⟨S₀,hS₀⟩:=(inferInstance:FiniteType k B).out
 let S : Finset B:=insert b₀ S₀
 let K:=FractionRing B
 let iK : B →+* K:= algebraMap B K
 have hinj : Injective iK:=IsFractionRing.injective B K
 have hsurj : ∀ s : B,∃ (num den:B),den≠0 ∧ Δ s*iK den=iK num:= fun s=>by
   obtain ⟨⟨num,den⟩,h⟩:=IsLocalization.surj (nonZeroDivisors B) (Δ s)
   exact ⟨num,den.1,nonZeroDivisors.ne_zero den.2,h⟩
 let num : B→B:= fun s=>Classical.choose (hsurj s)
 let den : B→B:= fun s=>Classical.choose (choose_spec (hsurj s))
 have hden_ne : ∀ s,den s≠0:= fun s=>(choose_spec (choose_spec (hsurj s))).1
 have hnd : ∀ s,Δ s*iK (den s)=iK (num s) :=
   fun s=>(choose_spec (choose_spec (hsurj s))).2
 have hnum_b₀ : num b₀≠0:= fun h0=>hb₀ <| by
   have h1:=hnd b₀;rw[h0,map_zero] at h1
   have hd : iK (den b₀)≠0:= fun e=>hden_ne b₀ (hinj (e.trans (map_zero iK).symm))
   exact (mul_eq_zero.mp h1).resolve_right hd
 let q : B:= num b₀*∏ s∈S,den s
 have hq_ne : q≠0:= mul_ne_zero hnum_b₀ (prod_ne_zero_iff.mpr fun s _=>hden_ne s)
 obtain ⟨g,hgq⟩ : ∃ g : B →ₐ[k] k,g q≠0:=by
   by_contra hall;push Not at hall;exact hq_ne (hsepB q hall)
 have hg_num : g (num b₀)≠0:= fun h=>hgq (by simp[q,h])
 have hg_den : ∀ s∈S,g (den s)≠0:= fun s hs h=>hgq <| by
   simp only [q,map_mul,map_prod]
   rw[Finset.prod_eq_zero hs h,mul_zero]
 let IsLoc (x:K) : Prop:=∃ a t : B,g t≠0∧x*iK t=iK a
 have hloc_all : ∀ b : B,IsLoc (Δ b):=by
   let A0 : Subalgebra k B :=
     { carrier:={b:B | IsLoc (Δ b)}
       zero_mem':=⟨0,1,by simp,by simp⟩
       one_mem':=⟨0,1,by simp,by simp⟩
       algebraMap_mem':= fun c=>⟨0,1,by simp,by simp⟩
       add_mem':= fun ⟨a₁,t₁,ht₁,e₁⟩ ⟨a₂,t₂,ht₂,e₂⟩ =>
         ⟨a₁*t₂+ a₂*t₁,t₁*t₂,by rw[map_mul];exact mul_ne_zero ht₁ ht₂,by
           rw[map_add,map_add,map_mul,map_mul,map_mul,add_mul,
             show Δ _*(iK t₁*iK t₂)=(Δ _*iK t₁)*iK t₂ by ring,e₁,
             show Δ _*(iK t₁*iK t₂)=(Δ _*iK t₂)*iK t₁ by ring,e₂]⟩
       mul_mem':= fun {x y} ⟨a₁,t₁,ht₁,e₁⟩ ⟨a₂,t₂,ht₂,e₂⟩ =>
         ⟨x* a₂*t₁+y* a₁*t₂,t₁*t₂,by rw[map_mul];exact mul_ne_zero ht₁ ht₂,by
           rw[Δ.leibniz,add_mul,smul_def,smul_def,map_add]
           simp only [map_mul,iK] at e₁ e₂ ⊢
           linear_combination algebraMap B K x* algebraMap B K t₁*e₂ +
             algebraMap B K y* algebraMap B K t₂*e₁⟩ }
   have htop : A0 = ⊤ := top_unique (hS₀ ▸ Algebra.adjoin_le fun s hs =>
     ⟨num s,den s,hg_den s (Finset.mem_insert_of_mem hs),hnd s⟩)
   intro b;exact (show b∈A0 from htop.symm ▸ Algebra.mem_top)
 let evΔ : B→ k:= fun b =>
   let a:=Classical.choose (hloc_all b)
   let t:=Classical.choose (choose_spec (hloc_all b))
   g a*(g t)⁻¹
 have hevΔ_eq : ∀ (b a t:B),g t≠0 → Δ b*iK t=iK a→ evΔ b= g a*(g t)⁻¹ := by
   intro b a t ht he
   let a₀:=Classical.choose (hloc_all b)
   let t₀:=Classical.choose (choose_spec (hloc_all b))
   have hs:=choose_spec (choose_spec (hloc_all b))
   have hmulK : iK (a₀*t)=iK (a*t₀):=by
     rw[map_mul,map_mul,← hs.2,← he];ring
   have hmulg:=congrArg g (hinj hmulK)
   rw[map_mul,map_mul] at hmulg
   have ht₀ : g t₀≠0:=hs.1
   change g a₀*(g t₀)⁻¹ = g a*(g t)⁻¹
   apply mul_right_cancel₀ ht₀
   rw[mul_assoc,inv_mul_cancel₀ ht₀,mul_one]
   apply mul_right_cancel₀ ht
   rw[hmulg]
   have : g a*(g t)⁻¹ * g t₀* g t= g a*((g t)⁻¹ * g t)* g t₀:=by ring
   rw[this,inv_mul_cancel₀ ht,mul_one]
 have hevΔ_zero : ∀ b : B,Δ b=0→ evΔ b=0:= fun b hb=>by
   simpa using hevΔ_eq b 0 1 (by simp) (by simp[hb])
 have hevΔ_add : ∀ x y : B,evΔ (x+y)=evΔ x+evΔ y:= fun x y=>by
   obtain ⟨a₁,t₁,ht₁,e₁⟩:=hloc_all x;obtain ⟨a₂,t₂,ht₂,e₂⟩:=hloc_all y
   rw[hevΔ_eq x a₁ t₁ ht₁ e₁,hevΔ_eq y a₂ t₂ ht₂ e₂,
     hevΔ_eq (x+y) (a₁*t₂+ a₂*t₁) (t₁*t₂) (by rw[map_mul];exact mul_ne_zero ht₁ ht₂)
       (by rw[map_add,map_add,map_mul,map_mul,map_mul];linear_combination iK t₂*e₁+iK t₁*e₂)]
   simp only [map_add,map_mul];field_simp [ht₁,ht₂]
 have hevΔ_smul : ∀ (c:k) (x:B),evΔ (c•x)=c*evΔ x:= fun c x=>by
   obtain ⟨a,t,ht,e⟩:=hloc_all x
   rw[hevΔ_eq x a t ht e,hevΔ_eq (c•x) (c• a) t ht (by
     rw[Δ.map_smul,smul_def,smul_def,map_mul,mul_assoc,e]
     rfl)]
   rw[map_smul,smul_eq_mul,mul_assoc]
 have hevΔ_mul : ∀ x y : B,evΔ (x*y)= g x*evΔ y+ g y*evΔ x:= fun x y=>by
   obtain ⟨a₁,t₁,ht₁,e₁⟩:=hloc_all x;obtain ⟨a₂,t₂,ht₂,e₂⟩:=hloc_all y
   rw[hevΔ_eq x a₁ t₁ ht₁ e₁,hevΔ_eq y a₂ t₂ ht₂ e₂,
     hevΔ_eq (x*y) (x* a₂*t₁+y* a₁*t₂) (t₁*t₂)
       (by rw[map_mul];exact mul_ne_zero ht₁ ht₂)
       (by rw[Δ.leibniz,smul_def,smul_def,map_add]
           simp only [map_mul,iK] at e₁ e₂ ⊢
           linear_combination algebraMap B K x* algebraMap B K t₁*e₂ +
             algebraMap B K y* algebraMap B K t₂*e₁)]
   simp only [map_add,map_mul];field_simp [ht₁,ht₂]
 let Lginv : B →ₐ[k] B :=
   (Algebra.TensorProduct.lid k B).toAlgHom.comp
     ((Algebra.TensorProduct.map (g.comp antiB) (AlgHom.id k B)).comp
       (Bialgebra.comulAlgHom k B))
 have hLg_lin : ∀ b : B,Lginv b =
     (TensorProduct.lid k B) ((g.comp antiB).toLinearMap.rTensor B (Coalgebra.comul b)):=by
   intro b
   have : Lginv.toLinearMap =
       (TensorProduct.lid k B).toLinearMap ∘ₗ (g.comp antiB).toLinearMap.rTensor B ∘ₗ
         Coalgebra.comul:=by
     ext x;change (TensorProduct.lid k B)
       (TensorProduct.map (g.comp antiB).toLinearMap LinearMap.id (Coalgebra.comul x))=_
     rfl
   exact congrArg (fun F=>F b) this
 let D' : PtDer k B :=
   { toLinearMap :=
       { toFun:= fun b=>evΔ (Lginv b)
         map_add':= fun x y=>by rw[map_add,hevΔ_add]
         map_smul':= fun c x=>by rw[map_smul,hevΔ_smul];rfl }
     leibniz:= fun x y=>by
       show evΔ (Lginv (x*y))=_
       rw[map_mul,hevΔ_mul,hLg_lin x,hLg_lin y,hanti_left g x,hanti_left g y];rfl }
 have hD'0 : D'=0:=hfaith D' fun a i j=>by
   show evΔ (Lginv (Θ a i j))=0
   rw[hLg_lin,hΘ_comul a i j,map_sum,map_sum]
   refine hevΔ_zero _ (hΔ _ (Subalgebra.sum_mem B₁ fun s _ => ?_))
   simp only [rTensor_tmul,lid_tmul]
   exact Subalgebra.smul_mem B₁ (hΘ_mem a s j) _
 let b₁ : B:=(TensorProduct.lid k B) (g.toLinearMap.rTensor B (Coalgebra.comul b₀))
 have hD'b₁ : evΔ (Lginv b₁)=0:=by
   have : D'.toLinearMap b₁=0:=by rw[hD'0];rfl
   exact this
 rw[hLg_lin b₁,hanti_right g b₀,
   hevΔ_eq b₀ (num b₀) (den b₀) (hg_den b₀ (Finset.mem_insert_self b₀ S₀)) (hnd b₀)] at hD'b₁
 exact mul_ne_zero hg_num (inv_ne_zero (hg_den b₀ (Finset.mem_insert_self b₀ S₀))) hD'b₁
private lemma q99 {k A:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   {d:ℕ} (C Cinv:Matrix (Fin d) (Fin d) A)
   (hadj:adjoin k (Set.range fun p : Fin d × Fin d=>C p.1 p.2) = ⊤)
   (conjA:(A →ₐ[k] k)→(A →ₐ[k] A)) (hconj_counit:∀ (g:A →ₐ[k] k) (a:A),
     counitAlgHom k A (conjA g a)=counitAlgHom k A a)
   (hconj_C:∀ (g:A →ₐ[k] k) (i j:Fin d),
     conjA g (C i j)=∑ r : Fin d,∑ s : Fin d,(g (Cinv i r)* g (C s j))•C r s)
   {rC:ℕ} (F:Fin rC→ augSubmodule k A) : ∃ (W₀:Submodule k (augSubmodule k A))
     (hinv:∀ (g:A →ₐ[k] k),∀ w∈W₀,(⟨conjA g w.1,by
         change counitAlgHom k A _=0
         rw[hconj_counit];exact w.2⟩ : augSubmodule k A)∈W₀),
     Module.Finite k W₀ ∧
     (∀ a : Fin rC,F a∈W₀) ∧
     (∀ {n:ℕ} (e:Module.Basis (Fin n) k W₀),
       ∃ ω : Matrix (Fin n) (Fin n) A,∀ (g:A →ₐ[k] k) (i j:Fin n),
         e.coord i ⟨⟨conjA g (e j).1.1,by
           change counitAlgHom k A _=0
           rw[hconj_counit];exact (e j).1.2⟩,
           hinv g (e j).1 (e j).2⟩= g (ω i j)):=by
 classical
 let gen : Option (Fin d × Fin d)→A
   | none=>1
   | some p=>C p.1 p.2
 let WD (D:ℕ) : Submodule k A :=
   Submodule.span k (Set.range fun f : Fin D→Option (Fin d × Fin d)=>∏ t : Fin D,gen (f t))
 have hWD_mono : ∀ {D₁ D₂:ℕ},D₁≤D₂→WD D₁≤WD D₂:= fun {D₁ D₂} hle =>
   Submodule.span_le.mpr (by
     rintro _ ⟨f,rfl⟩
     let f' : Fin D₂→Option (Fin d × Fin d):= fun t =>
       if h : (t:ℕ) < D₁ then f ⟨t.1,h⟩ else none
     have hsplit : ∏ t : Fin D₂,gen (f' t) =
         ∏ t∈Finset.univ.filter (fun t:Fin D₂=>(t:ℕ) < D₁),gen (f' t):=by
       symm;refine prod_subset (subset_univ _) fun t _ hnt => ?_
       have h : ¬ (t:ℕ) < D₁:= fun h=>hnt (mem_filter.mpr ⟨mem_univ t,h⟩)
       simp[f',h,gen]
     have hfeq : (∏ t : Fin D₂,gen (f' t))=∏ t : Fin D₁,gen (f t):=by
       rw[hsplit]
       exact prod_bij (fun (t:Fin D₂) ht=>(⟨t.1,(mem_filter.mp ht).2⟩ : Fin D₁))
         (fun _ _=>mem_univ _)
         (fun t₁ _ t₂ _ h=>Fin.ext (congrArg (fun z:Fin D₁=>z.1) h))
         (fun s _=>⟨⟨s.1,lt_of_lt_of_le s.2 hle⟩,
           mem_filter.mpr ⟨mem_univ _,s.2⟩,rfl⟩)
         (fun t ht=>by simp[f',(mem_filter.mp ht).2])
     exact Submodule.subset_span ⟨f',hfeq⟩)
 have hWD_mul : ∀ {D₁ D₂:ℕ} {x y:A},x∈WD D₁→ y∈WD D₂→ x*y∈WD (D₁+D₂):=by
   intro D₁ D₂ x y hx hy
   refine span_induction (p:= fun u _=>u*y∈WD (D₁+D₂))
     (fun u hu=>span_induction (p:= fun v _=>u* v∈WD (D₁+D₂))
       (fun v hv=>by
         rcases hu with ⟨f₁,hf₁⟩;rcases hv with ⟨f₂,hf₂⟩
         refine Submodule.subset_span ⟨Sum.elim f₁ f₂ ∘ finSumFinEquiv.symm,?_⟩
         dsimp only;rw[← hf₁,← hf₂,← finSumFinEquiv.prod_comp,prod_sum_type];simp)
       (by simp)
       (fun a b _ _ ha hb=>by rw[mul_add];exact add_mem ha hb)
       (fun c a _ ha=>by rw[mul_smul_comm];exact Submodule.smul_mem _ c ha) hy)
     (by simp)
     (fun a b _ _ ha hb=>by rw[add_mul];exact add_mem ha hb)
     (fun c a _ ha=>by rw[smul_mul_assoc];exact Submodule.smul_mem _ c ha) hx
 have hWD_exhaust : ∀ x : A,∃ D : ℕ,x∈WD D:=by
   let A0 : Subalgebra k A :=
     { carrier:={x:A | ∃ D : ℕ,x∈WD D}
       zero_mem':=⟨0,zero_mem _⟩
       one_mem':=⟨0,Submodule.subset_span ⟨Fin.elim0,by simp⟩⟩
       algebraMap_mem':= fun c=>⟨0,by
         rw[algebraMap_eq_smul_one]
         exact Submodule.smul_mem _ c (Submodule.subset_span ⟨Fin.elim0,by simp⟩)⟩
       add_mem':= fun ⟨D₁,h₁⟩ ⟨D₂,h₂⟩ =>
         ⟨max D₁ D₂,add_mem (hWD_mono (le_max_left _ _) h₁) (hWD_mono (le_max_right _ _) h₂)⟩
       mul_mem':= fun ⟨D₁,h₁⟩ ⟨D₂,h₂⟩=>⟨D₁+D₂,hWD_mul h₁ h₂⟩ }
   have htop : A0 = ⊤ := top_unique (hadj ▸ Algebra.adjoin_le (by
     rintro _ ⟨p,rfl⟩
     exact ⟨1,Submodule.subset_span ⟨fun _=>some p,by simp[gen]⟩⟩))
   intro x;exact (show x∈A0 from htop.symm ▸ Algebra.mem_top)
 let D : ℕ:=Finset.univ.sup (fun a:Fin rC=>Classical.choose (hWD_exhaust (F a).1))
 let Idx1:=Option ((Fin d × Fin d) × (Fin d × Fin d))
 let coeff1 : Option (Fin d × Fin d)→Idx1→A
   | none,none=>1
   | some p,some (r,s)=>if r.1=p.1∧s.2=p.2 then Cinv p.1 r.2*C s.1 p.2 else 0
   | _,_=>0
 let vec1 : Idx1→Option (Fin d × Fin d)
   | none=>none
   | some (r,s)=>some (r.2,s.1)
 have hgen1 : ∀ (g:A →ₐ[k] k) (o:Option (Fin d × Fin d)),
     conjA g (gen o)=∑ t : Idx1,g (coeff1 o t)• gen (vec1 t):= fun g o=>by
   cases o with
   | none =>
     rw[sum_option];simp[gen,coeff1,vec1]
   | some p =>
     rcases p with ⟨i,j⟩
     rw[sum_option]
     simp only [gen,coeff1,vec1,map_zero,zero_smul,zero_add,hconj_C g i j]
     rw[sum_prod_type,sum_prod_type]
     rw[sum_eq_single i (fun i' _ hi'=>sum_eq_zero fun _ _ =>
         sum_eq_zero fun _ _=>by simp[hi']) (fun h=>absurd (mem_univ i) h)]
     refine sum_congr rfl fun r _ => ?_
     rw[sum_prod_type]
     refine sum_congr rfl fun s _ => ?_
     rw[sum_eq_single j (fun j' _ hj'=>by simp[hj'])
       (fun h=>absurd (mem_univ j) h)]
     simp
 have hgenD : ∀ (g:A →ₐ[k] k) (f:Fin D→Option (Fin d × Fin d)),
     conjA g (∏ q : Fin D,gen (f q)) =
       ∑ T : Fin D→Idx1,g (∏ q : Fin D,coeff1 (f q) (T q)) •
         (∏ q : Fin D,gen (vec1 (T q))):= fun g f=>by
   simp only [map_prod,hgen1,Fintype.prod_sum]
   refine sum_congr rfl fun T _ => ?_
   simp only [smul_def,prod_mul_distrib,map_prod]
 have hWD_mat : ∀ x∈WD D,∃ α : (Fin D→Option (Fin d × Fin d))→A,
     ∀ g : A →ₐ[k] k,conjA g x =
       ∑ f' : Fin D→Option (Fin d × Fin d),g (α f')•(∏ q : Fin D,gen (f' q)):=by
   intro x hx
   refine span_induction
     (fun _ ⟨f,hf⟩ =>
       ⟨fun f'=>∑ T∈Finset.univ.filter (fun T:Fin D→Idx1=>(fun q=>vec1 (T q))= f'),
           ∏ q : Fin D,coeff1 (f q) (T q),
        fun g=>by
          rw[← hf,hgenD g f]
          simp only [map_sum,sum_smul]
          refine (Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.univ)
            (g:= fun (T:Fin D→Idx1)=>(fun q=>vec1 (T q)))
            (fun _ _=>mem_univ _)
            (fun T=>g (∏ q,coeff1 (f q) (T q))•∏ q,gen (vec1 (T q)))).symm.trans ?_
          exact sum_congr rfl fun f' _ =>
            sum_congr rfl fun T hT=>by
              have hTf : ∀ q,vec1 (T q)= f' q:=congrFun (mem_filter.mp hT).2
              simp_rw[hTf]⟩)
     ⟨fun _=>0,fun g=>by simp⟩
     (fun a b _ _ ⟨αa,ha⟩ ⟨αb,hb⟩=>⟨fun f' => αa f' + αb f',fun g=>by
       simp only [map_add,ha,hb,add_smul,sum_add_distrib]⟩)
     (fun c a _ ⟨αa,ha⟩=>⟨fun f'=>c • αa f',fun g=>by
       simp only [map_smul,ha,smul_sum,smul_assoc]⟩) hx
 let W₀ : Submodule k (augSubmodule k A):=(WD D).comap (augSubmodule k A).subtype
 have hW₀_fin : Module.Finite k W₀:=by
   have : Module.Finite k (WD D):=Module.Finite.span_of_finite k (Set.finite_range _)
   let ιW : W₀ →ₗ[k] WD D :=
     { toFun:= fun w=>⟨w.1.1,w.2⟩,map_add':= fun _ _=>rfl,map_smul':= fun _ _=>rfl }
   exact Module.Finite.of_injective ιW fun _ _ h =>
     Subtype.ext (Subtype.ext (congrArg (fun z:WD D=>z.1) h))
 have hF_mem : ∀ a : Fin rC,F a∈W₀:= fun a =>
   hWD_mono (Finset.le_sup (f:= fun b : Fin rC=>Classical.choose (hWD_exhaust (F b).1))
     (mem_univ a)) (choose_spec (hWD_exhaust (F a).1))
 have hW₀_inv : ∀ (g:A →ₐ[k] k),∀ w∈W₀,
     (⟨conjA g w.1,by
       change counitAlgHom k A _=0
       rw[hconj_counit];exact w.2⟩ : augSubmodule k A)∈W₀:= fun g w hw=>by
   rcases hWD_mat w.1 hw with ⟨α,hα⟩
   change conjA g w.1∈WD D;rw[hα g]
   exact Submodule.sum_mem (WD D) fun f' _ =>
     Submodule.smul_mem (WD D) _ (Submodule.subset_span ⟨f',rfl⟩)
 have h1_WD : (1:A)∈WD D:=Submodule.subset_span ⟨fun _=>none,by simp[gen]⟩
 let prW : (Fin D→Option (Fin d × Fin d))→W₀:= fun f' =>
   let x : A:=∏ q : Fin D,gen (f' q)
   let c : k:=counitAlgHom k A x
   have hxI : x - algebraMap k A c∈ augSubmodule k A:=by
     change counitAlgHom k A (x - algebraMap k A c)=0
     rw[map_sub,AlgHom.commutes];exact sub_self c
   have hxW : x - algebraMap k A c∈WD D :=
     sub_mem (Submodule.subset_span ⟨f',rfl⟩)
       (by rw[algebraMap_eq_smul_one];exact Submodule.smul_mem _ c h1_WD)
   ⟨⟨x - algebraMap k A c,hxI⟩,hxW⟩
 refine ⟨W₀,hW₀_inv,hW₀_fin,hF_mem,?_⟩
 intro n e
 let αj : Fin n→(Fin D→Option (Fin d × Fin d))→A:= fun j =>
   Classical.choose (hWD_mat (e j).1.1 (e j).2)
 have hαj : ∀ (j:Fin n) (g:A →ₐ[k] k),
     conjA g (e j).1.1 =
       ∑ f',g (αj j f')•(∏ q : Fin D,gen (f' q)) :=
   fun j=>choose_spec (hWD_mat (e j).1.1 (e j).2)
 refine ⟨fun i j=>∑ f',(e.coord i (prW f')) • αj j f',fun g i j => ?_⟩
 have hgw : (⟨⟨conjA g (e j).1.1,by
     change counitAlgHom k A _=0;rw[hconj_counit];exact (e j).1.2⟩,
     hW₀_inv g (e j).1 (e j).2⟩ : W₀)=∑ f',g (αj j f')•prW f':=by
   apply Subtype.ext;apply Subtype.ext
   rw[coe_finsetSum,coe_finsetSum]
   change conjA g (e j).1.1=∑ f',g (αj j f')•(prW f').1.1
   simp only [prW,smul_sub,sum_sub_distrib]
   have hε0 : ∑ f',g (αj j f') •
       algebraMap k A (counitAlgHom k A (∏ q,gen (f' q)))=0:=by
     have h0 : counitAlgHom k A (conjA g (e j).1.1)=0:=by
       rw[hconj_counit];exact (e j).1.2
     rw[hαj j g,map_sum] at h0
     simp only [map_smul,smul_eq_mul] at h0
     have hrw : ∑ f',g (αj j f') •
         algebraMap k A (counitAlgHom k A (∏ q,gen (f' q))) =
       algebraMap k A (∑ f',g (αj j f') *
         counitAlgHom k A (∏ q,gen (f' q))):=by
       simp only [map_sum,map_mul,smul_def]
     rw[hrw,h0,map_zero]
   rw[hε0,sub_zero,hαj j g]
 rw[hgw,map_sum,map_sum]
 exact sum_congr rfl fun f' _=>by
   rw[map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
end PtDerLie
noncomputable def convPow {k A:Type u} [CommRing k] [CommRing A] [Bialgebra k A] :
   ℕ→(A →ₐ[k] A)
 | 0=>(ofId k A).comp (counitAlgHom k A)
 | r+1 =>
   (Algebra.TensorProduct.lmul' k (S:=A)).comp
     ((Algebra.TensorProduct.map (convPow r) (AlgHom.id k A)).comp (Bialgebra.comulAlgHom k A))
private lemma q100 {k A:Type u} [CommRing k] [CommRing A] [Bialgebra k A]
   {d:ℕ} {C:Matrix (Fin d) (Fin d) A}
   (hcomul:∀ i j,Coalgebra.comul (R:=k) (C i j)=∑ l : Fin d,C i l ⊗ₜ[k] C l j)
   (hcounit:∀ i j,counitAlgHom k A (C i j)=(1:Matrix (Fin d) (Fin d) k) i j)
   (r:ℕ) : C.map (convPow (k:=k) r)=C ^ r:=by
 induction r with
 | zero =>
   ext i j;simp only [convPow,pow_zero,Matrix.map_apply,AlgHom.comp_apply,
     Algebra.ofId_apply,hcounit,Matrix.one_apply]
   split_ifs <;> simp
 | succ r ih =>
   ext i j
   change (Algebra.TensorProduct.lmul' k (S:=A))
     ((Algebra.TensorProduct.map (convPow r) (AlgHom.id k A)) (Coalgebra.comul (C i j))) =
     (C ^ (r+1)) i j
   rw[hcomul i j,pow_succ,Matrix.mul_apply,map_sum,map_sum,← ih]
   simp
private noncomputable abbrev q101 {k A:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   (R₀:Subalgebra k A) (π₀ : A →ₐ[k] R₀) (hπ₀ : ∀ r : R₀,π₀ r.1=r)
   (hanti:∀ r : R₀,HopfAlgebra.antipode k r.1∈R₀) (hcomul:∀ r : R₀,
     Algebra.TensorProduct.map R₀.val R₀.val
       (Algebra.TensorProduct.map π₀ π₀ (Coalgebra.comul (R:=k) r.1)) =
     Coalgebra.comul (R:=k) r.1) : HopfAlgebra k R₀:= let ι : R₀ →ₐ[k] A:=R₀.val
 let ι2 : R₀ ⊗[k] R₀ →ₐ[k] A ⊗[k] A:=Algebra.TensorProduct.map ι ι
 let π2 : A ⊗[k] A →ₐ[k] R₀ ⊗[k] R₀:=Algebra.TensorProduct.map π₀ π₀
 let Δ₀ : R₀ →ₐ[k] R₀ ⊗[k] R₀ := π2.comp ((Bialgebra.comulAlgHom k A).comp ι)
 let ε₀ : R₀ →ₐ[k] k:=(counitAlgHom k A).comp ι
 let S₀ : R₀ →ₗ[k] R₀ :=
   { toFun:= fun r=>⟨HopfAlgebra.antipode k r.1,hanti r⟩
     map_add':= fun a b=>Subtype.ext (map_add (HopfAlgebra.antipode k) a.1 b.1)
     map_smul':= fun c a=>Subtype.ext (map_smul (HopfAlgebra.antipode k) c a.1) }
 have hΔ : ∀ r : R₀,ι2 (Δ₀ r)=Coalgebra.comul (R:=k) r.1:=hcomul
 have hι3_inj : Injective (TensorProduct.map ι2.toLinearMap ι.toLinearMap):= fun x y h=>by
   let π3 : (A ⊗[k] A) ⊗[k] A →ₗ[k] (R₀ ⊗[k] R₀) ⊗[k] R₀ :=
     TensorProduct.map π2.toLinearMap π₀.toLinearMap
   have hc : ∀ z : (R₀ ⊗[k] R₀) ⊗[k] R₀,
       π3 (TensorProduct.map ι2.toLinearMap ι.toLinearMap z)=z:= fun z=>by
     induction z using TensorProduct.induction_on with
     | zero=>simp only [map_zero]
     | tmul t c =>
       induction t using TensorProduct.induction_on with
       | zero=>simp only [zero_tmul,map_zero]
       | tmul a b=>simp[π3,π2,ι2,ι,hπ₀]
       | add u v hu hv =>
         simp only [add_tmul,map_add] at hu hv ⊢;rw[hu,hv]
     | add u v hu hv=>simp only [map_add] at hu hv ⊢;rw[hu,hv]
   exact (hc x).symm.trans ((congrArg π3 h).trans (hc y))
 { comul := Δ₀.toLinearMap
   counit := ε₀.toLinearMap
   coassoc:=LinearMap.ext fun r=>(TensorProduct.assoc k R₀ R₀ R₀).symm.injective <| by
     rw[LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
     apply hι3_inj
     let ι3:=TensorProduct.map ι2.toLinearMap ι.toLinearMap
     have hL : ∀ t : R₀ ⊗[k] R₀,ι3 (Δ₀.toLinearMap.rTensor R₀ t) =
         (Coalgebra.comul (R:=k)).rTensor A (ι2 t):= fun t=>by
       induction t using TensorProduct.induction_on with
       | zero=>simp only [map_zero]
       | tmul a b =>
         change ι2 (Δ₀ a) ⊗ₜ[k] ι b=Coalgebra.comul (ι a) ⊗ₜ[k] ι b
         rw[hΔ a];rfl
       | add u v hu hv=>simp only [map_add] at hu hv ⊢;rw[hu,hv]
     let aR:=(TensorProduct.assoc k R₀ R₀ R₀).symm.toLinearMap
     let aA:=(TensorProduct.assoc k A A A).symm.toLinearMap
     have ht : ∀ (a:R₀) (t:R₀ ⊗[k] R₀),
         ι3 (aR (a ⊗ₜ[k] t))= aA (ι a ⊗ₜ[k] ι2 t):= fun a t=>by
       induction t using TensorProduct.induction_on with
       | zero=>simp only [tmul_zero,map_zero]
       | tmul _ _=>rfl
       | add u v hu hv =>
         simp only [tmul_add,map_add] at hu hv ⊢;rw[hu,hv]
     have hR : ∀ s : R₀ ⊗[k] R₀,
         ι3 (aR (Δ₀.toLinearMap.lTensor R₀ s)) =
         aA ((Coalgebra.comul (R:=k)).lTensor A (ι2 s)):= fun s=>by
       induction s using TensorProduct.induction_on with
       | zero=>simp only [map_zero]
       | tmul a b =>
         change ι3 (aR (a ⊗ₜ[k] Δ₀ b))= aA (ι a ⊗ₜ[k] Coalgebra.comul (ι b))
         rw[ht a (Δ₀ b),hΔ b];rfl
       | add u v hu hv=>simp only [map_add] at hu hv ⊢;rw[hu,hv]
     change ι3 (Δ₀.toLinearMap.rTensor R₀ (Δ₀ r)) =
       ι3 (aR (Δ₀.toLinearMap.lTensor R₀ (Δ₀ r)))
     rw[hL,hR,hΔ r];exact (Coalgebra.coassoc_symm_apply (R:=k) r.1).symm
   rTensor_counit_comp_comul:=LinearMap.ext fun r=>by
     apply (TensorProduct.lid k R₀).injective;apply Subtype.ext
     have hk : ∀ t : R₀ ⊗[k] R₀,
         ι ((TensorProduct.lid k R₀) (ε₀.toLinearMap.rTensor R₀ t)) =
           (TensorProduct.lid k A) ((Coalgebra.counit (R:=k)).rTensor A (ι2 t)):= fun t=>by
       induction t using TensorProduct.induction_on with
       | zero=>simp only [map_zero]
       | tmul _ _=>rfl
       | add u v hu hv=>simp only [map_add] at hu hv ⊢;rw[hu,hv]
     change ι ((TensorProduct.lid k R₀) (ε₀.toLinearMap.rTensor R₀ (Δ₀ r))) =
       ι ((TensorProduct.lid k R₀) (1 ⊗ₜ[k] r))
     rw[hk,hΔ r,rTensor_counit_comul (R:=k) (A:=A),
       lid_tmul,lid_tmul,one_smul,one_smul];rfl
   lTensor_counit_comp_comul:=LinearMap.ext fun r=>by
     apply (TensorProduct.rid k R₀).injective;apply Subtype.ext
     have hk : ∀ t : R₀ ⊗[k] R₀,
         ι ((TensorProduct.rid k R₀) (ε₀.toLinearMap.lTensor R₀ t)) =
           (TensorProduct.rid k A) ((Coalgebra.counit (R:=k)).lTensor A (ι2 t)):= fun t=>by
       induction t using TensorProduct.induction_on with
       | zero=>simp only [map_zero]
       | tmul _ _=>rfl
       | add u v hu hv=>simp only [map_add] at hu hv ⊢;rw[hu,hv]
     change ι ((TensorProduct.rid k R₀) (ε₀.toLinearMap.lTensor R₀ (Δ₀ r))) =
       ι ((TensorProduct.rid k R₀) (r ⊗ₜ[k] 1))
     rw[hk,hΔ r,lTensor_counit_comul (R:=k) (A:=A),
       rid_tmul,rid_tmul,one_smul,one_smul];rfl
   counit_one:= map_one ε₀
   mul_compr₂_counit:=LinearMap.ext₂ fun a b=>map_mul ε₀ a b
   comul_one:= map_one Δ₀
   mul_compr₂_comul:=LinearMap.ext₂ fun a b=>map_mul Δ₀ a b
   antipode:=S₀
   mul_antipode_rTensor_comul:=LinearMap.ext fun r=>Subtype.ext <| by
     have hk : ι.toLinearMap ∘ₗ LinearMap.mul' k R₀ ∘ₗ S₀.rTensor R₀ =
         LinearMap.mul' k A ∘ₗ (HopfAlgebra.antipode k).rTensor A ∘ₗ ι2.toLinearMap:=by
       apply TensorProduct.ext';intro a b;rfl
     change (ι.toLinearMap ∘ₗ LinearMap.mul' k R₀ ∘ₗ S₀.rTensor R₀) (Δ₀ r) =
       algebraMap k A (ε₀ r)
     rw[hk];simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,hΔ r]
     exact congrArg (fun F:A →ₗ[k] A=>F r.1)
       (HopfAlgebra.mul_antipode_rTensor_comul (R:=k) (A:=A))
   mul_antipode_lTensor_comul:=LinearMap.ext fun r=>Subtype.ext <| by
     have hk : ι.toLinearMap ∘ₗ LinearMap.mul' k R₀ ∘ₗ S₀.lTensor R₀ =
         LinearMap.mul' k A ∘ₗ (HopfAlgebra.antipode k).lTensor A ∘ₗ ι2.toLinearMap:=by
       apply TensorProduct.ext';intro a b;rfl
     change (ι.toLinearMap ∘ₗ LinearMap.mul' k R₀ ∘ₗ S₀.lTensor R₀) (Δ₀ r) =
       algebraMap k A (ε₀ r)
     rw[hk];simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,hΔ r]
     exact congrArg (fun F:A →ₗ[k] A=>F r.1)
       (HopfAlgebra.mul_antipode_lTensor_comul (R:=k) (A:=A)) }
private lemma q102 {R:Type u} {M₁ M₂:Type*} [CommRing R]
   [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
   (J:Ideal R) (f:M₁ →ₗ[R] M₂) {x:M₁} (hx:x∈J•(⊤ : Submodule R M₁)) :
   f x∈J•(⊤ : Submodule R M₂) :=
 smul_induction_on hx
   (fun r hr m _=>by rw[map_smul];exact smul_mem_smul hr mem_top)
   (fun _ _ ha hb=>by rw[map_add];exact add_mem ha hb)
private lemma q103 {R:Type u} {ι : Type*} {M:Type u} [CommRing R] [Fintype ι] [DecidableEq ι]
   [AddCommGroup M] [Module R M] (J:Ideal R) {v:ι → M}
   (hv:∀ i : ι,v i∈J•(⊤ : Submodule R M)) : v∈J•(⊤ : Submodule R (ι → M)):=by
 have heq : v=∑ i : ι,LinearMap.single R (fun _:ι => M) i (v i):=by
   ext i;simp[Pi.single_apply]
 rw[heq]
 exact Submodule.sum_mem _ fun i _ =>
   q102 J (LinearMap.single R (fun _:ι => M) i) (hv i)
private lemma q104 {k R₀ B:Type u} [Field k] [IsAlgClosed k] [CharZero k]
   [CommRing R₀] [HopfAlgebra k R₀] [CommRing B] [HopfAlgebra k B]
   (hsepB:∀ b : B,(∀ g : B →ₐ[k] k,g b=0)→ b=0) (htayB:∀ b : B,(∀ L : List (PtDer k B),
       counitAlgHom k B (L.foldr (fun D x=>invDer D x) b)=0)→ b=0)
   (H₀:Subgroup (Pt k R₀)) (hH₀_norm:H₀.Normal)
   {ι : Type} [Fintype ι] [DecidableEq ι] (CB:MatComod k B ι) [Nontrivial (ComodSpace CB)]
   (ρ : Pt k R₀ →* (ComodSpace CB →ₗ[k] ComodSpace CB))
   (hsimp:∀ U : Submodule k (ComodSpace CB),(∀ g₀ : Pt k R₀,∀ v∈U,ρ g₀ v∈U)→U = ⊥ ∨ U = ⊤)
   (hH₀_iff:∀ U : Submodule k (ComodSpace CB),(∀ h∈H₀,∀ v∈U,ρ h v∈U) ↔
     (∀ gB : B →ₐ[k] k,∀ v∈U,mulVec (CB.Θ.map gB) v∈U)) :
   ∃ T : Set (LieSubmodule k (PtDer k B) (ComodSpace CB)),
     (∀ W∈T,(W ≠ ⊥)∧∀ N : LieSubmodule k (PtDer k B) W,N = ⊥ ∨ N = ⊤) ∧
     sSup {U:Submodule k (ComodSpace CB) | ∃ W∈T,(W:Submodule k _)=U} = ⊤ := by
 obtain ⟨Tsub,hTsub,hTsup⟩:=q96 ρ hsimp H₀ hH₀_norm
 have hinv : ∀ U : Submodule k (ComodSpace CB),
     (∀ h∈H₀,∀ v∈U,ρ h v∈U) ↔
     (∀ D : PtDer k B,∀ v∈U,(⁅D,v⁆ : ComodSpace CB)∈U):= fun U =>
   (hH₀_iff U).trans (q94 CB hsepB htayB U)
 let mkL (U:Submodule k (ComodSpace CB))
     (hU:∀ D : PtDer k B,∀ v∈U,(⁅D,v⁆ : ComodSpace CB)∈U) :
     LieSubmodule k (PtDer k B) (ComodSpace CB) :=
   { U with lie_mem:= fun {D v} hv=>hU D v hv }
 let Ta : Set (LieSubmodule k (PtDer k B) (ComodSpace CB)) :=
   {L | (L:Submodule k (ComodSpace CB))∈Tsub}
 refine ⟨Ta,?_,?_⟩
 · intro W hW
   rcases hTsub (W:Submodule k _) hW with ⟨hne,_,hirr⟩
   refine ⟨fun hb=>hne (by rw[hb];rfl),fun N => ?_⟩
   let Nsub : Submodule k (ComodSpace CB) :=
     { carrier:={x:ComodSpace CB | ∃ hx : x∈W,(⟨x,hx⟩ : W)∈N}
       zero_mem':=⟨W.zero_mem,N.zero_mem⟩
       add_mem':= fun {a b} ⟨h₁,m₁⟩ ⟨h₂,m₂⟩=>⟨W.add_mem h₁ h₂,N.add_mem m₁ m₂⟩
       smul_mem':= fun c {a} ⟨h₁,m₁⟩=>⟨W.smul_mem c h₁,N.smul_mem c m₁⟩ }
   rcases hirr Nsub (fun _ ⟨hx,_⟩=>hx)
       ((hinv Nsub).mpr fun D _ ⟨hx,hm⟩=>⟨W.lie_mem hx,N.lie_mem hm⟩) with hb | ht
   · left;rw[eq_bot_iff];intro w hw
     have h0 : w.1∈Nsub:=⟨w.2,hw⟩
     rw[hb] at h0;exact Subtype.ext h0
   · right;rw[eq_top_iff];intro w _
     rcases (ht ▸ w.2 : w.1∈Nsub) with ⟨_,hmw⟩;exact hmw
 · have hset : {U:Submodule k (ComodSpace CB) | ∃ W∈Ta,(W:Submodule k _)=U}=Tsub:=by
     ext U;exact ⟨fun ⟨_,hW,e⟩=>e ▸ hW,
       fun hU=>⟨mkL U ((hinv U).mp (hTsub U hU).2.1),hU,rfl⟩⟩
   rw[hset];exact hTsup
private lemma q105 {k:Type u} [Field k] [IsAlgClosed k] [CharZero k]
   (Q:Type u) [LieRing Q] [LieAlgebra k Q] [Module.Finite k Q] [HasTrivialRadical k Q] :
   (⊤ : LieIdeal k Q) = ⁅(⊤ : LieIdeal k Q),(⊤ : LieIdeal k Q)⁆ := by
 let DQ : LieIdeal k Q := ⁅(⊤ : LieIdeal k Q),(⊤ : LieIdeal k Q)⁆
 obtain ⟨P,hPid⟩:=weyl_projection (k:=k) (L:=Q) (V:=Q) (DQ:LieSubmodule k Q Q)
 let CQ : LieIdeal k Q :=
   { (LinearMap.ker (P:Q →ₗ[k] DQ)) with
     lie_mem:= fun {x y} hy=>by
       have hy0 : P y=0:=hy;change P ⁅x,y⁆ = 0;rw[P.map_lie,hy0,lie_zero] }
 have : IsLieAbelian CQ:=⟨fun a b=>Subtype.ext <| by
   have h1 : ⁅a.1,b.1⁆ ∈ DQ :=
     LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a.1) (LieSubmodule.mem_top b.1)
   have h2 : P ⁅a.1,b.1⁆ = 0:=CQ.lie_mem b.2
   have h3:=congrArg Subtype.val (hPid ⟨⁅a.1,b.1⁆,h1⟩)
   rw[h2] at h3;exact h3.symm⟩
 have hCQ_solv : LieAlgebra.IsSolvable CQ:=inferInstance
 have hCQ_le : CQ≤radical k Q:= le_sSup hCQ_solv
 have hCQ_bot : CQ = ⊥ := eq_bot_iff.mpr
   (hCQ_le.trans (HasTrivialRadical.radical_eq_bot (R:=k) (L:=Q)).le)
 refine le_antisymm (fun x _ => ?_) le_top
 have hx : x - (P x).1∈CQ:=by
   change P (x - (P x).1)=0;rw[map_sub,hPid (P x),sub_self]
 rw[hCQ_bot] at hx;exact sub_eq_zero.mp hx ▸ (P x).2
private lemma q106 {k A R₀ B:Type u} [Field k] [CommRing A] [Algebra k A]
   [CommRing R₀] [Algebra k R₀] [CommRing B] [Algebra k B]
   {d m:ℕ} (blk:Fin d→Fin m) (P Q:Matrix (Fin d) (Fin d) A)
   (hPQ:P*Q=1) (hgapP:HasGap blk 0 P) (hgapQ:HasGap blk 0 Q)
   (valR:R₀ →ₐ[k] A) (hval_inj:Injective valR) (πB : R₀ →ₐ[k] B)
   (a:Fin m) (PR QR:Matrix {i:Fin d // blk i= a} {i:Fin d // blk i= a} R₀)
   (hPR:∀ i j,valR (PR i j)=P i.1 j.1) (hQR:∀ i j,valR (QR i j)=Q i.1 j.1) :
   PR.map πB*QR.map πB=1:=by
 ext i j
 simp only [Matrix.mul_apply,Matrix.map_apply,← map_mul,← map_sum]
 have hsum : valR (∑ l : {x:Fin d // blk x= a},PR i l*QR l j) =
     (1:Matrix (Fin d) (Fin d) A) i.1 j.1:=by
   rw[map_sum,← hPQ,Matrix.mul_apply];symm
   rw[← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l:Fin d=>blk l= a)]
   have h0 : ∑ l∈Finset.univ.filter (fun l:Fin d => ¬ blk l= a),P i.1 l*Q l j.1=0 :=
     sum_eq_zero fun l hl=>by
       have hne : blk l≠ a:=(mem_filter.mp hl).2
       rcases lt_or_gt_of_ne (fun e=>hne (Fin.ext e)) with hlt | hgt
       · rw[hgapP i.1 l (by rw[i.2];exact hlt),zero_mul]
       · rw[hgapQ l j.1 (by rw[j.2];exact hgt),mul_zero]
   rw[h0,add_zero]
   exact sum_bij (fun l hl=>⟨l,(mem_filter.mp hl).2⟩)
     (fun _ _=>mem_univ _) (fun _ _ _ _ h=>congrArg Subtype.val h)
     (fun l _=>⟨l.1,mem_filter.mpr ⟨mem_univ _,l.2⟩,rfl⟩)
     (fun l _=>by rw[map_mul,hPR,hQR])
 have hr : (∑ l,PR i l*QR l j)=if i=j then 1 else 0:=hval_inj <| by
   rw[hsum,Matrix.one_apply]
   by_cases h : i=j
   · subst h;simp
   · rw[if_neg (fun e=>h (Subtype.ext e)),if_neg h,map_zero]
 rw[hr];by_cases h : i=j <;> simp[Matrix.one_apply,h]
private lemma q107 {k B:Type u} [Field k] [IsAlgClosed k] [CharZero k]
   [CommRing B] [IsDomain B] [HopfAlgebra k B]
   {m:ℕ} {ι : Fin m→Type} [∀ a,Fintype (ι a)] [∀ a,DecidableEq (ι a)]
   (CB:∀ a : Fin m,MatComod k B (ι a)) (CBinv:∀ a : Fin m,Matrix (ι a) (ι a) B)
   (hCB_mulL:∀ a,CBinv a*(CB a).Θ = 1) (hCB_mulR:∀ a,(CB a).Θ * CBinv a=1)
   (Tfam:∀ a : Fin m,Set (LieSubmodule k (PtDer k B) (ComodSpace (CB a))))
   (hTsup:∀ a,sSup {U:Submodule k (ComodSpace (CB a)) | ∃ W∈Tfam a,(W:Submodule k _)=U} = ⊤)
   (B₁:Subalgebra k B) (hB₁:B₁= adjoin k
     ({b:B | ∃ (a:Fin m) (i j:ι a),(CB a).Θ i j=b} ∪
      {b:B | ∃ (a:Fin m) (i j:ι a),CBinv a i j=b})) (halg_B:∀ b : B,IsAlgebraic
     (Subfield.closure (algebraMap B (FractionRing B) '' (B₁:Set B)))
     (algebraMap B (FractionRing B) b)) (z:PtDer k B)
   (hscal:∀ (a:Fin m),∀ W∈Tfam a,∃ c : k,∀ w∈W,(⁅z,w⁆ : ComodSpace (CB a))=c•w) :
   ∀ b : B,∃ (Se:Finset k) (ve:k→B),
     (∀ c∈Se,invDer z (ve c)=c• ve c)∧b=∑ c∈Se,ve c:=by
 refine q71 B₁ halg_B (invDer z)
   (fun b=>by
     obtain ⟨W,hWf,hbW,hWi⟩:=q76 (k:=k) b
     exact ⟨W,hWf,hbW,fun w hw=>hWi w hw z.toLinearMap⟩) ?_
 rw[hB₁];refine Algebra.adjoin_le ?_
 have hboth : ∀ a : Fin m,
     (∀ i j : ι a,(CB a).Θ i j∈Submodule.span k {b:B | ∃ c : k,invDer z b=c•b}) ∧
     (∀ i j : ι a,CBinv a i j∈Submodule.span k {b:B | ∃ c : k,invDer z b=c•b}) :=
   fun a=>q97 (CB a) (CBinv a) (hCB_mulL a) (hCB_mulR a) z <| by
     rw[eq_top_iff,← hTsup a]
     refine sSup_le fun U ⟨W,hW,hWU⟩=>le_sSup ?_
     rcases hscal a W hW with ⟨c,hc⟩
     exact ⟨c,fun w hw=>hc w (show w∈(W:Submodule k _) from hWU.symm ▸ hw)⟩
 have hsp : Submodule.span k {b:B | ∃ c : k,invDer z b=c•b} ≤
     (adjoin k {b:B | ∃ c : k,invDer z b=c•b}).toSubmodule :=
   Submodule.span_le.mpr subset_adjoin
 rintro _ (⟨a,i,j,rfl⟩ | ⟨a,i,j,rfl⟩)
 · exact hsp ((hboth a).1 i j)
 · exact hsp ((hboth a).2 i j)
private lemma q108 {k:Type u} [Field k] [CharZero k]
   {G M:Type u} [Group G] [AddCommMonoid M] [Module k M] (ρ : G →* Module.End k M) (H:Subgroup G)
   (reps:Finset G)
   (hreps_uniq:∀ x : G,∃ r∈reps,r⁻¹ * x∈H∧∀ r'∈reps,r'⁻¹ * x∈H→ r'=r)
   (σ₀ : M) (hσ₀ : ∀ h∈H,ρ h σ₀ = σ₀) (g:G) : ρ g (((reps.card : k)⁻¹)•∑ r∈reps,ρ r σ₀) =
     ((reps.card : k)⁻¹)•∑ r∈reps,ρ r σ₀:=by
 rw[map_smul,map_sum];congr 1
 let rep (x:G) : G:=Classical.choose (hreps_uniq x)
 have hrep : ∀ x : G,rep x∈reps∧(rep x)⁻¹ * x∈H :=
   fun x=>⟨(choose_spec (hreps_uniq x)).1,(choose_spec (hreps_uniq x)).2.1⟩
 have hrep_u : ∀ (x r':G),r'∈reps→ r'⁻¹ * x∈H→ r'=rep x :=
   fun x r' hr' hm=>(choose_spec (hreps_uniq x)).2.2 r' hr' hm
 refine sum_bij (fun r _=>rep (g*r)) (fun r _=>(hrep (g*r)).1)
   (fun r₁ hr₁ r₂ hr₂ heq=>by
     have h1:=(hrep (g*r₁)).2;have h2:=(hrep (g*r₂)).2
     rw[heq] at h1
     have h12 : r₁⁻¹ * r₂∈H:=by
       have hm:=H.mul_mem (H.inv_mem h1) h2
       have hg : ((rep (g*r₂))⁻¹ * (g*r₁))⁻¹ * ((rep (g*r₂))⁻¹ * (g*r₂))=r₁⁻¹ * r₂:=by
         group
       rwa[hg] at hm
     exact (hrep_u r₂ r₁ hr₁ h12).trans
       (hrep_u r₂ r₂ hr₂ (by rw[inv_mul_cancel];exact H.one_mem)).symm)
   (fun r' hr'=>by
     have hr:=hrep (g⁻¹ * r')
     refine ⟨rep (g⁻¹ * r'),hr.1,(hrep_u (g*rep (g⁻¹ * r')) r' hr' ?_).symm⟩
     have hm : (g⁻¹ * r')⁻¹ * rep (g⁻¹ * r')∈H:=by
       have:=H.inv_mem hr.2;rwa[mul_inv_rev,inv_inv] at this
     have hg : r'⁻¹ * (g*rep (g⁻¹ * r'))=(g⁻¹ * r')⁻¹ * rep (g⁻¹ * r'):=by group
     rwa[hg])
   (fun r _=>by
     have hm:=(hrep (g*r)).2
     have heq : g*r=rep (g*r)*((rep (g*r))⁻¹ * (g*r)):=by group
     calc ρ g (ρ r σ₀) = ρ (g*r) σ₀:=by rw[map_mul];rfl
       _ = ρ (rep (g*r)) (ρ ((rep (g*r))⁻¹ * (g*r)) σ₀):=by
           conv_lhs=>rw[heq];rw[map_mul]
           rfl
       _ = ρ (rep (g*r)) σ₀:=by rw[hσ₀ _ hm])
private lemma q109 {k B W:Type u} [Field k] [CommRing B]
   [HopfAlgebra k B] [AddCommGroup W] [Module k W] {n:ℕ} (CM:MatComod k B (Fin n))
   (hsepB:∀ b : B,(∀ g : B →ₐ[k] k,g b=0)→ b=0)
   (πCM : ComodSpace CM →ₗ[k] W) (vU:ComodSpace CM)
   (hfix:∀ gB : B →ₐ[k] k,πCM (mulVec (CM.Θ.map gB) vU) = πCM vU)
   (D:PtDer k B) : πCM ⁅D,vU⁆ = 0:=by
 by_contra hne
 let bW:=ofVectorSpace k W
 obtain ⟨idx,hidx⟩ : ∃ idx,bW.coord idx (πCM ⁅D,vU⁆)≠0:=by
   by_contra hall;push Not at hall;apply hne
   apply bW.repr.injective;rw[map_zero];ext idx;exact hall idx
 let ξ : ComodSpace CM →ₗ[k] k:=(bW.coord idx).comp πCM
 have hexp : ∀ M : Matrix (Fin n) (Fin n) k,
     ξ (mulVec M vU)=∑ i : Fin n,∑ j : Fin n,ξ (Pi.single i 1)* vU j*M i j :=
   fun M=>by
     have hv : (mulVec M vU:ComodSpace CM) =
         ∑ i : Fin n,(∑ j : Fin n,M i j* vU j)•(Pi.single i (1:k) : ComodSpace CM) :=
       funext fun i=>by
         change (mulVec M vU) i =
           (∑ r : Fin n,(∑ j,M r j* vU j)•(Pi.single r (1:k) : Fin n→ k)) i
         rw[Finset.sum_apply,sum_eq_single i (fun r _ hr=>by simp[Ne.symm hr])
           (fun h=>absurd (mem_univ i) h)]
         simp[mulVec,dotProduct]
     refine (congrArg ξ hv).trans ((map_sum ξ _ _).trans (sum_congr rfl fun i _ => ?_))
     refine (ξ.map_smul _ _).trans ?_
     rw[smul_eq_mul,sum_mul];exact sum_congr rfl fun j _=>by ring
 let b : B:=(∑ i : Fin n,∑ j : Fin n,(ξ (Pi.single i 1)* vU j)•CM.Θ i j) -
   algebraMap k B (ξ vU)
 have hb0 : b=0:=hsepB b fun gB=>by
   simp only [b,map_sub,map_sum,map_smul,AlgHom.commutes,smul_eq_mul]
   exact sub_eq_zero.mpr ((hexp (CM.Θ.map gB)).symm.trans (congrArg (bW.coord idx) (hfix gB)))
 have h1 : D.toLinearMap 1=0:=by
   have h:=D.leibniz 1 1;rw[mul_one,map_one (counitAlgHom k B),one_smul] at h
   simpa using congrArg (· - D.toLinearMap 1) h.symm
 have hDb:=congrArg D.toLinearMap hb0
 rw[map_zero,map_sub,algebraMap_eq_smul_one,map_smul,h1,smul_zero,sub_zero] at hDb
 simp only [map_sum,map_smul,smul_eq_mul] at hDb
 exact hidx ((hexp (CM.Θ.map D.toLinearMap)).trans hDb)
private lemma q110 (k A:Type u) [Field k] [IsAlgClosed k] [CharZero k]
   [CommRing A] [HopfAlgebra k A]
   (R₀:Type u) [CommRing R₀] [HopfAlgebra k R₀] [FiniteType k R₀]
   (hcot_fin:Module.Finite k (CotangentSpace k A)) (W₀:Submodule k (augSubmodule k A))
   (hcCot_mul:∀ g h : Pt k A,conjCotangent (g*h)=(conjCotangent g).comp (conjCotangent h))
   (hcCot_one:conjCotangent (1:Pt k A)=LinearMap.id)
   (gAct:Pt k A→(CotangentSpace k A →ₗ[k] W₀) →ₗ[k] (CotangentSpace k A →ₗ[k] W₀))
   (hgAct_apply:∀ (g:Pt k A) (f:CotangentSpace k A →ₗ[k] W₀) (x:CotangentSpace k A),
     ((gAct g f x).1 : A)=conjAction g.hom ((f (conjCotangent g⁻¹ x)).1 : A))
   (M:Submodule k (CotangentSpace k A →ₗ[k] W₀))
   (σU_M : M) (dM:ℕ) (mB:Module.Basis (Fin dM) k M) (rM:Matrix (Fin dM) (Fin dM) R₀)
   (πM : M →ₗ[k] (CotangentSpace k A →ₗ[k] CotangentSpace k A)) (hπM_σU : πM σU_M=LinearMap.id)
   (hπM_apply : ∀ (x:M) (q:CotangentSpace k A),cotangentProj k A (W₀.subtype (x.1 q)) = πM x q)
   (resR₀:Pt k A →* Pt k R₀) (rAct:Pt k R₀ →* Module.End k M)
   (hresR₀_surj:Surjective resR₀)
   (hrM_comul:∀ a b,Coalgebra.comul (R:=k) (rM a b)=∑ l : Fin dM,rM a l ⊗ₜ[k] rM l b)
   (hrM_counit:∀ a b,counitAlgHom k R₀ (rM a b)=(1:Matrix (Fin dM) (Fin dM) k) a b)
   (hrAct_eq:∀ (g₀:Pt k R₀) (x:M),
     rAct g₀ x=∑ a : Fin dM,(∑ b : Fin dM,g₀.hom (rM a b)* mB.coord b x)• mB a)
   (hrAct_res:∀ (g:Pt k A) (x:M),(rAct (resR₀ g) x).1= gAct g x.1)
   (hπM_equiv : ∀ (g:Pt k A) (x:M),
     πM (rAct (resR₀ g) x)=(conjCotangent g).comp ((πM x).comp (conjCotangent g⁻¹)))
   (_hH0_norm:(idCompSubgroup k R₀).Normal) (reps:Finset (Pt k R₀)) (hreps_ne:reps.Nonempty)
   (hreps_uniq:∀ x : Pt k R₀,∃ r∈reps,r⁻¹ * x∈idCompSubgroup k R₀ ∧
     ∀ r'∈reps,r'⁻¹ * x∈idCompSubgroup k R₀→ r'=r)
   (B:Type u) [CommRing B] [HopfAlgebra k B] [Module.Finite k (PtDer k B)] (πB : R₀ →ₐ[k] B)
   (_hπB_ker : ∀ r : R₀,πB r=0↔r∈idCompIdeal k R₀)
   (hπB_comul : ∀ x : R₀,Coalgebra.comul (R:=k) (πB x) =
     Algebra.TensorProduct.map πB πB (Coalgebra.comul x))
   (hπB_counit : ∀ x : R₀,counitAlgHom k B (πB x)=counitAlgHom k R₀ x)
   (hlift_B:∀ (h:Pt k R₀),h∈idCompSubgroup k R₀→∃ gB : B →ₐ[k] k,gB.comp πB=h.hom)
   (hsepB:∀ b : B,(∀ g : B →ₐ[k] k,g b=0)→ b=0) (htayB:∀ b : B,(∀ L : List (PtDer k B),
     counitAlgHom k B (L.foldr (fun D x=>invDer D x) b)=0)→ b=0)
   (_hder_of_ss:∀ (Q:Type u) [LieRing Q] [LieAlgebra k Q] [Module.Finite k Q]
     [HasTrivialRadical k Q],(⊤ : LieIdeal k Q) = ⁅(⊤ : LieIdeal k Q),(⊤ : LieIdeal k Q)⁆)
   (hZ_cent:∀ z∈radical k (PtDer k B),∀ x : PtDer k B,⁅z,x⁆ = 0)
   (hS_ss:HasTrivialRadical k
     (⁅(⊤ : LieIdeal k (PtDer k B)),(⊤ : LieIdeal k (PtDer k B))⁆ : LieIdeal k (PtDer k B)))
   (hSZ_sup:(⁅(⊤ : LieIdeal k (PtDer k B)),(⊤ : LieIdeal k (PtDer k B))⁆ :
     LieIdeal k (PtDer k B)) ⊔ radical k (PtDer k B) = ⊤)
   (hZ_loc_diag:∀ z∈radical k (PtDer k B),∀ b : B,∃ (Se:Finset k) (ve:k→B),
     (∀ c∈Se,invDer z (ve c)=c• ve c)∧b=∑ c∈Se,ve c) :
   ∃ σ : CotangentSpace k A →ₗ[k] augSubmodule k A,IsConjugationSplitting σ := by
 have : Module.Finite k (CotangentSpace k A):=hcot_fin
 let Z : LieIdeal k (PtDer k B):=radical k (PtDer k B)
 let S : LieIdeal k (PtDer k B) := ⁅(⊤ : LieIdeal k (PtDer k B)),(⊤ : LieIdeal k (PtDer k B))⁆
 have : HasTrivialRadical k S:=hS_ss
 let CM : MatComod k B (Fin dM) :=
   { Θ := rM.map πB
     comul_eq:= fun i j=>by rw[Matrix.map_apply,hπB_comul,hrM_comul i j,map_sum];rfl
     counit_eq:= fun i j=>by rw[Matrix.map_apply,hπB_counit,hrM_counit i j] }
 let toM : ComodSpace CM →ₗ[k] M :=
   { toFun:= fun v=>∑ i : Fin dM,v i• mB i
     map_add':= fun u v=>by
       change ∑ i : Fin dM,(u i+ v i)• mB i=_
       simp only [add_smul,sum_add_distrib]
     map_smul':= fun c v=>by
       change ∑ i : Fin dM,(c* v i)• mB i=c•∑ i : Fin dM,v i• mB i
       simp only [mul_smul,← smul_sum] }
 have htoM_rAct : ∀ (gB:B →ₐ[k] k) (v:ComodSpace CM),
     toM (mulVec (CM.Θ.map gB) v)=rAct ⟨gB.comp πB⟩ (toM v):= fun gB v=>by
   rw[hrAct_eq]
   change ∑ i : Fin dM,(∑ j : Fin dM,gB (πB (rM i j))* v j)• mB i =
     ∑ a : Fin dM,(∑ b : Fin dM,gB (πB (rM a b))* mB.coord b (∑ l : Fin dM,v l• mB l))• mB a
   refine sum_congr rfl fun i _=>congrArg (· • mB i) ?_
   refine sum_congr rfl fun j _=>congrArg (gB (πB (rM i j)) * ·) ?_
   rw[map_sum,sum_eq_single j
     (fun l _ hl=>by
       rw[map_smul,coord_apply,repr_self,
         single_eq_of_ne (Ne.symm hl),smul_eq_mul,mul_zero])
     (fun h=>absurd (mem_univ j) h)]
   simp[coord_apply]
 let πCM : ComodSpace CM →ₗ[k] Module.End k (CotangentSpace k A) := πM.comp toM
 have hker_inv : ∀ D : PtDer k B,∀ v∈LinearMap.ker πCM,
     (⁅D,v⁆ : ComodSpace CM)∈LinearMap.ker πCM:=by
   rw[← q94 CM hsepB htayB (LinearMap.ker πCM)]
   intro gB v hv
   change πM (toM (mulVec (CM.Θ.map gB) v))=0
   obtain ⟨g,hg⟩:=hresR₀_surj ⟨gB.comp πB⟩
   rw[htoM_rAct,← hg,hπM_equiv,show πM (toM v)=0 from hv,zero_comp,
     comp_zero]
 let Klie : LieSubmodule k (PtDer k B) (ComodSpace CM) :=
   { LinearMap.ker πCM with lie_mem:= fun {D v} hv=>hker_inv D v hv }
 let qMap : ComodSpace CM →ₗ⁅k,PtDer k B⁆ (ComodSpace CM ⧸ Klie) :=
   LieSubmodule.Quotient.mk' Klie
 let vU : ComodSpace CM:= fun i=>mB.coord i σU_M
 have htoM_vU : toM vU = σU_M:= mB.sum_repr σU_M
 let yId : ComodSpace CM ⧸ Klie:=qMap vU
 have hyId_inv : ∀ D : PtDer k B,⁅D,yId⁆ = 0:= fun D=>by
   change qMap ⁅D,vU⁆ = 0
   refine (LieSubmodule.Quotient.mk_eq_zero Klie).mpr ?_
   have hgv_fix : ∀ gB : B →ₐ[k] k,πCM (mulVec (CM.Θ.map gB) vU) = πCM vU:= fun gB=>by
     change πM (toM (mulVec (CM.Θ.map gB) vU)) = πM (toM vU)
     obtain ⟨g,hg⟩:=hresR₀_surj ⟨gB.comp πB⟩
     rw[htoM_rAct,← hg,hπM_equiv,htoM_vU,hπM_σU]
     refine LinearMap.ext fun x => ?_
     change ((conjCotangent g).comp (conjCotangent g⁻¹)) x=x
     rw[← hcCot_mul,mul_inv_cancel,hcCot_one];rfl
   exact q109 CM hsepB πCM vU hgv_fix D
 have hZ_diag_CM : ∀ z∈Z,∃ Be : Finset k,
     (⨆ c∈Be,eigenspace
       (toEnd k (PtDer k B) (ComodSpace CM) z) c) = ⊤ := fun z hz=>by
   let ιM : ComodSpace CM →ₗ[k] (Fin dM→B) :=
     { toFun:= fun v i=>∑ j : Fin dM,v j•CM.Θ i j
       map_add':= fun u v=>funext fun i=>by
         change ∑ j : Fin dM,(u j+ v j)•CM.Θ i j =
           (∑ j : Fin dM,u j•CM.Θ i j)+(∑ j : Fin dM,v j•CM.Θ i j)
         simp only [add_smul,sum_add_distrib]
       map_smul':= fun c v=>funext fun i=>by
         change ∑ j : Fin dM,(c* v j)•CM.Θ i j=c•∑ j : Fin dM,v j•CM.Θ i j
         simp only [mul_smul,← smul_sum] }
   have hιM_inj : Injective ιM:= fun u v h=>funext fun i=>by
     have hev : ∀ w : ComodSpace CM,counitAlgHom k B (ιM w i)=w i:= fun w=>by
       change counitAlgHom k B (∑ j : Fin dM,w j•CM.Θ i j)=w i
       rw[map_sum,sum_eq_single i (fun j _ hj=>by
           rw[map_smul,CM.counit_eq,Matrix.one_apply,if_neg (Ne.symm hj),smul_zero])
         (fun hc=>absurd (mem_univ i) hc),
         map_smul,CM.counit_eq,Matrix.one_apply,if_pos rfl,smul_eq_mul,mul_one]
     have hi:=congrArg (counitAlgHom k B) (congrFun h i)
     rwa[hev u,hev v] at hi
   have hιM_int : ∀ (v:ComodSpace CM) (i:Fin dM),
       ιM ⁅z,v⁆ i=(invDer z).toLinearMap (ιM v i):= fun v i=>by
     symm
     change invDer z (∑ j : Fin dM,v j•CM.Θ i j) =
       ∑ l : Fin dM,(∑ j : Fin dM,z.toLinearMap (CM.Θ l j)* v j)•CM.Θ i l
     simp only [map_sum,(invDer z).map_smul,q92 CM.comul_eq,smul_sum,smul_smul]
     rw[sum_comm]
     refine sum_congr rfl fun l _ => ?_
     rw[← sum_smul];congr 1
     exact sum_congr rfl fun j _=>mul_comm _ _
   exact q72
     (toEnd k (PtDer k B) (ComodSpace CM) z) (invDer z).toLinearMap
     (hZ_loc_diag z hz) ιM hιM_inj hιM_int
 obtain ⟨v₀,hv₀_q,hv₀_lie⟩:=reductive_lift_invariant (k:=k) (L:=PtDer k B) S Z
   (fun D=>by
     have hD : D∈(S:Submodule k (PtDer k B)) ⊔ (Z:Submodule k (PtDer k B)):=by
       have ht : D∈((S ⊔ Z : LieIdeal k (PtDer k B)) : Submodule k (PtDer k B)):=by
         rw[hSZ_sup];trivial
       exact ht
     rcases mem_sup.mp hD with ⟨s,hs,z,hz,rfl⟩
     exact ⟨s,hs,z,hz,rfl⟩)
   hZ_diag_CM hZ_cent qMap yId ⟨vU,rfl⟩ hyId_inv
 let σ₀ : M:=toM v₀
 have hσ₀_sec : πM σ₀=LinearMap.id:=by
   have h0 : v₀ - vU∈LinearMap.ker πCM :=
     (LieSubmodule.Quotient.mk_eq_zero Klie).mp (by change qMap v₀ - qMap vU=0;simp[hv₀_q,yId])
   change πCM v₀=LinearMap.id
   rw[sub_eq_zero.mp (show πCM v₀ - πCM vU=0 by rw[← map_sub];exact h0)]
   change πM (toM vU)=LinearMap.id;rw[htoM_vU,hπM_σU]
 have hσ₀_H0 : ∀ h∈idCompSubgroup k R₀,rAct h σ₀ = σ₀:= fun h hh=>by
   obtain ⟨gB,hgB⟩:=hlift_B h hh
   have hfix:=q95 (k:=k) (B:=B) CM htayB hv₀_lie gB
   exact (congrArg (fun p:Pt k R₀=>rAct p σ₀)
     (by cases h;exact congrArg Pt.mk hgB)).symm.trans
     ((htoM_rAct gB v₀).symm.trans (congrArg toM hfix))
 have hcard_ne : (reps.card : k)≠0 :=
   cast_ne_zero.mpr (card_ne_zero.mpr hreps_ne)
 let σfin : M:=((reps.card : k)⁻¹)•∑ r∈reps,rAct r σ₀
 have hσfin_sec : πM σfin=LinearMap.id:=by
   simp only [σfin,map_smul,map_sum]
   have hterm : ∀ r∈reps,πM (rAct r σ₀)=LinearMap.id:= fun r _=>by
     obtain ⟨g,rfl⟩:=hresR₀_surj r
     rw[hπM_equiv,hσ₀_sec,LinearMap.id_comp,← hcCot_mul,mul_inv_cancel,hcCot_one]
   rw[sum_congr rfl hterm,sum_const,← cast_smul_eq_nsmul k,smul_smul,
     inv_mul_cancel₀ hcard_ne,one_smul]
 have hσfin_inv : ∀ g₀ : Pt k R₀,rAct g₀ σfin = σfin :=
   q108 rAct (idCompSubgroup k R₀) reps hreps_uniq σ₀ hσ₀_H0
 let σ : CotangentSpace k A →ₗ[k] augSubmodule k A:=W₀.subtype.comp σfin.1
 refine ⟨σ,fun x=>(hπM_apply σfin x).trans (congrFun (congrArg DFunLike.coe hσfin_sec) x),
   fun g v _ => ?_⟩
 let gp : Pt k A:=⟨g⟩
 have hfix : gAct gp σfin.1 = σfin.1:=by
   rw[← hrAct_res gp σfin,hσfin_inv (resR₀ gp)]
 have hx:=congrArg (fun f:CotangentSpace k A →ₗ[k] W₀ =>
   ((f (conjCotangent gp (cotangentProj k A v))).1 : A)) hfix
 rw[hgAct_apply] at hx
 have hcan : conjCotangent gp⁻¹ (conjCotangent gp (cotangentProj k A v))=cotangentProj k A v :=
   congr_fun ((hcCot_mul gp⁻¹ gp).symm.trans
     ((congrArg conjCotangent (inv_mul_cancel gp)).trans hcCot_one)) (cotangentProj k A v)
 rw[hcan] at hx;exact hx.symm
private lemma q111 (k A:Type u) [Field k] [IsAlgClosed k] [CharZero k]
   [CommRing A] [HopfAlgebra k A]
   {d m:ℕ} (blk:Fin d→Fin m) (hblk_surj:Surjective blk) (C Cinv:Matrix (Fin d) (Fin d) A)
   (hcomul:∀ i j,Coalgebra.comul (R:=k) (C i j)=∑ l : Fin d,C i l ⊗ₜ[k] C l j)
   (hcounit:∀ i j,counitAlgHom k A (C i j)=(1:Matrix (Fin d) (Fin d) k) i j)
   (hmulL:Cinv*C=1) (hmulR:C*Cinv=1) (hgapC:HasGap blk 0 C) (hgapCinv:HasGap blk 0 Cinv)
   (hsimple:∀ (a:Fin m) (U:Submodule k ({i:Fin d // blk i= a}→ k)),
     (∀ g : A →ₐ[k] k,∀ v∈U,(fun i=>∑ j,g (C i.1 j.1)* v j)∈U)→U = ⊥ ∨ U = ⊤)
   (hpt_mul_C:∀ g h : Pt k A,C.map (g*h).hom=C.map g.hom*C.map h.hom)
   (R₀:Subalgebra k A) (hR₀_ft:FiniteType k R₀)
   (π₀ : A →ₐ[k] R₀) (hπ₀_id : ∀ r : R₀,π₀ r.1=r)
   (hR₀_anti:∀ r : R₀,HopfAlgebra.antipode k r.1∈R₀) (hR₀_comul:∀ r : R₀,
     Algebra.TensorProduct.map R₀.val R₀.val
       (Algebra.TensorProduct.map π₀ π₀ (Coalgebra.comul (R:=k) r.1))=Coalgebra.comul (R:=k) r.1)
   (hC_diag:∀ i j : Fin d,blk i=blk j→C i j∈R₀)
   (hCinv_diag:∀ i j : Fin d,blk i=blk j→Cinv i j∈R₀)
   (hcot_fin:Module.Finite k (CotangentSpace k A)) (W₀:Submodule k (augSubmodule k A))
   (hcCot_mul:∀ g h : Pt k A,conjCotangent (g*h)=(conjCotangent g).comp (conjCotangent h))
   (hcCot_one:conjCotangent (1:Pt k A)=LinearMap.id)
   (gAct:Pt k A→(CotangentSpace k A →ₗ[k] W₀) →ₗ[k] (CotangentSpace k A →ₗ[k] W₀))
   (hgAct_apply:∀ (g:Pt k A) (f:CotangentSpace k A →ₗ[k] W₀) (x:CotangentSpace k A),
     ((gAct g f) x).1.1=conjAction g.hom (f (conjCotangent g⁻¹ x)).1.1)
   (M:Submodule k (CotangentSpace k A →ₗ[k] W₀))
   (σU_M : M) (dM:ℕ) (mB:Module.Basis (Fin dM) k M) (rM:Matrix (Fin dM) (Fin dM) R₀)
   (πM : M →ₗ[k] (CotangentSpace k A →ₗ[k] CotangentSpace k A)) (hπM_σU : πM σU_M=LinearMap.id)
   (hdata:let _ : HopfAlgebra k R₀:=q101 R₀ π₀ hπ₀_id hR₀_anti hR₀_comul
     ∃ (resR₀:Pt k A →* Pt k R₀) (rAct:Pt k R₀ →* Module.End k M),
       (∀ (g:Pt k A) (r:R₀),(resR₀ g).hom r= g.hom r.1)∧Surjective resR₀ ∧
       (∀ D : PtDer k R₀,
         (∀ (i j:Fin d) (h:blk i=blk j),D.toLinearMap ⟨C i j,hC_diag i j h⟩=0)→D=0) ∧
       (∀ a b,Coalgebra.comul (R:=k) (rM a b)=∑ l : Fin dM,rM a l ⊗ₜ[k] rM l b) ∧
       (∀ a b,counitAlgHom k R₀ (rM a b)=(1:Matrix (Fin dM) (Fin dM) k) a b) ∧
       (∀ (g₀:Pt k R₀) (x:M),
         rAct g₀ x=∑ a : Fin dM,(∑ b : Fin dM,g₀.hom (rM a b)* mB.coord b x)• mB a) ∧
       (∀ (g:Pt k A) (x:M),(rAct (resR₀ g) x).1= gAct g x.1)∧(∀ (g:Pt k A) (x:M),
         πM (rAct (resR₀ g) x)=(conjCotangent g).comp ((πM x).comp (conjCotangent g⁻¹))))
   (hπM_apply : ∀ (x:M) (q:CotangentSpace k A),cotangentProj k A (W₀.subtype (x.1 q)) = πM x q) :
   ∃ σ : CotangentSpace k A →ₗ[k] augSubmodule k A,IsConjugationSplitting σ := by
 classical
 let instHopfR₀ : HopfAlgebra k R₀:=q101 R₀ π₀ hπ₀_id hR₀_anti hR₀_comul
 obtain ⟨resR₀,rAct,hresR₀_apply,hresR₀_surj,hfaith_R₀,hrM_comul,hrM_counit,
   hrAct_eq,hrAct_res,hπM_equiv⟩:=hdata
 let ε : A →ₐ[k] k:=counitAlgHom k A
 let Mall:=CotangentSpace k A →ₗ[k] W₀
 have : Module.Finite k (CotangentSpace k A):=hcot_fin
 have : FiniteType k R₀:=hR₀_ft
 obtain ⟨hp0_prime,hp0_le,hp0_hopf⟩:=q36 (k:=k) (A:=R₀)
 have : (idCompIdeal k R₀).IsPrime:=hp0_prime
 have : Ideal.IsHopfIdeal k (idCompIdeal k R₀):=hp0_hopf
 let B:=R₀ ⧸ idCompIdeal k R₀
 have : IsDomain B:=Ideal.Quotient.isDomain (idCompIdeal k R₀)
 let πB : R₀ →ₐ[k] B:= mkₐ k (idCompIdeal k R₀)
 have hπB_surj : Surjective πB:=Ideal.Quotient.mk_surjective
 have : FiniteType k B:=FiniteType.of_surjective πB hπB_surj
 have hπB_comul : ∀ r : R₀,
     Coalgebra.comul (R:=k) (πB r)=TensorProduct.map πB.toLinearMap πB.toLinearMap
       (Coalgebra.comul (R:=k) r):= fun _=>rfl
 have hπB_counit : ∀ r : R₀,counitAlgHom k B (πB r) =
     counitAlgHom k R₀ r:= fun _=>rfl
 have hsepB : ∀ b : B,(∀ g : B →ₐ[k] k,g b=0)→ b=0 :=
   fun b h=>q34 (k:=k) (A:=B) (fun g=>h g.hom)
 have htayB : ∀ b : B,
     (∀ L : List (PtDer k B),
       counitAlgHom k B (L.foldr (fun D x=>invDer D x) b)=0)→ b=0:=by
   intro b hb
   have hiter_list : ∀ {r:ℕ} (Ds:Fin r→PtDer k B) (α : Fin r →₀ ℕ) (x:B),
       ∃ L : List (PtDer k B),
         iterDer (fun i=>invDer (Ds i)) α x=L.foldr (fun D y=>invDer D y) x:=by
     intro r;induction r with
     | zero=>intro _ _ x;exact ⟨[],rfl⟩
     | succ r ihr =>
       intro Ds α x
       let α' : Fin r →₀ ℕ:=Finsupp.equivFunOnFinite.symm (fun i:Fin r => α i.succ)
       obtain ⟨L₁,hL₁⟩:=ihr (fun i:Fin r=>Ds i.succ) α' x
       have hrep : ∀ (q:ℕ) (y:B),
           ((invDer (Ds 0)).toLinearMap ^ q) y =
             (List.replicate q (Ds 0)).foldr (fun D z=>invDer D z) y:= fun q y=>by
         induction q with
         | zero=>rfl
         | succ q ihq=>rw[pow_succ',mul_apply,ihq];rfl
       refine ⟨List.replicate (α 0) (Ds 0) ++ L₁,?_⟩
       have hfr : iterDer (fun i=>invDer (Ds i)) α x =
           ((invDer (Ds 0)).toLinearMap ^ (α 0))
             (iterDer (fun i:Fin r=>invDer (Ds i.succ)) α' x):=by
         simp only [iterDer,Fin.foldr_succ,LinearMap.comp_apply];congr 1
       rw[hfr]
       rw[hL₁,hrep,List.foldr_append]
   obtain ⟨r,Ds,hDs⟩:=q29 (k:=k) (A:=B)
   have hfb : taylorHom (fun i=>invDer (Ds i)) b=0:=by
     ext α;change _*counitAlgHom k B (iterDer _ α b)=0
     obtain ⟨L,hL⟩:=hiter_list Ds α b
     rw[hL,hb L,mul_zero]
   obtain ⟨s,hs,hsb⟩:=hDs b hfb
   have hs0 : s≠0:= fun h=>hs (by simp[h])
   exact (mul_eq_zero.mp hsb).resolve_left hs0
 let BlkIdx (a:Fin m):={i:Fin d // blk i= a}
 let CB (a:Fin m) : MatComod k B (BlkIdx a) :=
   { Θ := fun i j => πB ⟨C i.1 j.1,hC_diag i.1 j.1 (i.2.trans j.2.symm)⟩
     comul_eq:= fun i j=>by
       have hr : Coalgebra.comul (R:=k) (⟨C i.1 j.1,hC_diag i.1 j.1 (i.2.trans j.2.symm)⟩ : R₀) =
           ∑ l : BlkIdx a,
             (⟨C i.1 l.1,hC_diag i.1 l.1 (i.2.trans l.2.symm)⟩ : R₀) ⊗ₜ[k]
             (⟨C l.1 j.1,hC_diag l.1 j.1 (l.2.trans j.2.symm)⟩ : R₀):=by
         have hinj : Injective (Algebra.TensorProduct.map R₀.val R₀.val):= fun x y h=>by
           have hc : (Algebra.TensorProduct.map π₀ π₀).toLinearMap ∘ₗ
               (Algebra.TensorProduct.map R₀.val R₀.val).toLinearMap=LinearMap.id:=by
             apply TensorProduct.ext';intro u v;simp[hπ₀_id]
           exact (congrArg (fun F=>F x) hc).symm.trans
             ((congrArg (Algebra.TensorProduct.map π₀ π₀) h).trans (congrArg (fun F=>F y) hc))
         apply hinj
         change (Algebra.TensorProduct.map R₀.val R₀.val)
           (Algebra.TensorProduct.map π₀ π₀ (Coalgebra.comul (C i.1 j.1)))=_
         rw[hR₀_comul ⟨C i.1 j.1,hC_diag i.1 j.1 (i.2.trans j.2.symm)⟩,hcomul i.1 j.1,map_sum]
         have hsub : ∑ l : Fin d,C i.1 l ⊗ₜ[k] C l j.1 =
             ∑ l∈Finset.univ.filter (fun l:Fin d=>blk l= a),C i.1 l ⊗ₜ[k] C l j.1:=by
           symm;refine sum_subset (subset_univ _) fun l _ hnl => ?_
           have hne : (blk l:ℕ)≠(a:ℕ):= fun h =>
             hnl (mem_filter.mpr ⟨mem_univ l,Fin.ext h⟩)
           by_cases hlt : (blk l:ℕ) < (a:ℕ)
           · rw[hgapC i.1 l (by rw[i.2];exact hlt),zero_tmul]
           · rw[hgapC l j.1 (by rw[j.2];omega),tmul_zero]
         rw[hsub]
         exact sum_bij (fun l hl=>(⟨l,(mem_filter.mp hl).2⟩ : BlkIdx a))
           (fun _ _=>mem_univ _)
           (fun _ _ _ _ h=>congrArg Subtype.val h)
           (fun l _=>⟨l.1,mem_filter.mpr ⟨mem_univ _,l.2⟩,rfl⟩)
           (fun _ _=>rfl)
       rw[hπB_comul,hr,map_sum];rfl
     counit_eq:= fun i j=>by
       rw[hπB_counit];change ε (C i.1 j.1)=_
       rw[hcounit,Matrix.one_apply,Matrix.one_apply]
       by_cases h : i=j
       · subst h;simp
       · rw[if_neg (fun e=>h (Subtype.ext e)),if_neg h] }
 let CBinv (a:Fin m) : Matrix (BlkIdx a) (BlkIdx a) B :=
   fun i j => πB ⟨Cinv i.1 j.1,hCinv_diag i.1 j.1 (i.2.trans j.2.symm)⟩
 have hCB_mulL : ∀ a : Fin m,CBinv a*(CB a).Θ = 1:= fun a =>
   q106 blk Cinv C hmulL hgapCinv hgapC R₀.val val_injective πB a
     (fun i j=>⟨Cinv i.1 j.1,hCinv_diag _ _ (i.2.trans j.2.symm)⟩)
     (fun i j=>⟨C i.1 j.1,hC_diag _ _ (i.2.trans j.2.symm)⟩)
     (fun _ _=>rfl) (fun _ _=>rfl)
 have hCB_mulR : ∀ a : Fin m,(CB a).Θ * CBinv a=1:= fun a =>
   q106 blk C Cinv hmulR hgapC hgapCinv R₀.val val_injective πB a
     (fun i j=>⟨C i.1 j.1,hC_diag _ _ (i.2.trans j.2.symm)⟩)
     (fun i j=>⟨Cinv i.1 j.1,hCinv_diag _ _ (i.2.trans j.2.symm)⟩)
     (fun _ _=>rfl) (fun _ _=>rfl)
 have : Module.Finite k (PtDer k B):=q91 (k:=k) (B:=B)
 have hfaith_B : ∀ D : PtDer k B,
     (∀ (a:Fin m) (i j:BlkIdx a),D.toLinearMap ((CB a).Θ i j)=0)→D=0:= fun D hD=>by
   let DR : PtDer k R₀ :=
     { toLinearMap:=D.toLinearMap.comp πB.toLinearMap
       leibniz:= fun x y=>by
         change D.toLinearMap (πB (x*y))=_
         rw[map_mul,D.leibniz,hπB_counit,hπB_counit];rfl }
   have hDR0 : DR=0:=hfaith_R₀ DR fun i j hij =>
     hD (blk i) ⟨i,rfl⟩ ⟨j,hij.symm⟩
   refine q83 <| LinearMap.ext fun b => ?_
   obtain ⟨r,rfl⟩:=hπB_surj b
   exact congrArg (fun E:PtDer k R₀=>E.toLinearMap r) hDR0
 obtain ⟨hH0_norm,reps,hreps_ne,hreps_uniq⟩ :=
   q37 (k:=k) (A:=R₀)
 have hcliff_all : ∀ a : Fin m,∃ Ta : Set (LieSubmodule k (PtDer k B) (ComodSpace (CB a))),
     (∀ W∈Ta,W ≠ ⊥ ∧ ∀ N : LieSubmodule k (PtDer k B) W,N = ⊥ ∨ N = ⊤) ∧
     sSup {U:Submodule k (ComodSpace (CB a)) | ∃ W∈Ta,(W:Submodule k _)=U} = ⊤ := by
   intro a
   obtain ⟨i₀,hi₀⟩:=hblk_surj a
   have hnt : Nontrivial (ComodSpace (CB a)) :=
     ⟨Pi.single ⟨i₀,hi₀⟩ (1:k),0,fun h=>one_ne_zero (by
       have:=congrFun h ⟨i₀,hi₀⟩;rwa[Pi.single_eq_same] at this)⟩
   let CR (i j:BlkIdx a) : R₀:=⟨C i.1 j.1,hC_diag i.1 j.1 (i.2.trans j.2.symm)⟩
   let ρa : Pt k R₀ →* (ComodSpace (CB a) →ₗ[k] ComodSpace (CB a)) :=
     { toFun:= fun g₀=>Matrix.mulVecLin (Matrix.of fun i j=>g₀.hom (CR i j))
       map_one':=LinearMap.ext fun v=>funext fun i=>by
         change ∑ j : BlkIdx a,ε (C i.1 j.1)* v j= v i
         rw[sum_eq_single i
           (fun j _ hj=>by
             rw[hcounit,one_apply_ne (fun e=>hj (Subtype.ext e.symm)),zero_mul])
           (fun h=>absurd (mem_univ i) h),hcounit,one_apply_eq,one_mul]
       map_mul':= fun g₁ g₂=>by
         obtain ⟨g₁',rfl⟩:=hresR₀_surj g₁;obtain ⟨g₂',rfl⟩:=hresR₀_surj g₂
         rw[← map_mul];apply LinearMap.ext;intro v
         change mulVec (Matrix.of fun i j=>(resR₀ (g₁'* g₂')).hom (CR i j)) v =
           mulVec (Matrix.of fun i j=>(resR₀ g₁').hom (CR i j))
             (mulVec (Matrix.of fun i j=>(resR₀ g₂').hom (CR i j)) v)
         rw[Matrix.mulVec_mulVec];congr 1;ext i j
         simp only [Matrix.of_apply,Matrix.mul_apply,hresR₀_apply,CR]
         have hm:=congrFun (congrFun (hpt_mul_C g₁' g₂') i.1) j.1
         simp only [Matrix.map_apply,Matrix.mul_apply] at hm;rw[hm]
         have hsub : ∑ l : Fin d,g₁'.hom (C i.1 l)* g₂'.hom (C l j.1) =
             ∑ l∈Finset.univ.filter (fun l:Fin d=>blk l= a),
               g₁'.hom (C i.1 l)* g₂'.hom (C l j.1):=by
           symm;refine sum_subset (subset_univ _) fun l _ hnl => ?_
           have hne : (blk l:ℕ)≠(a:ℕ):= fun h =>
             hnl (mem_filter.mpr ⟨mem_univ l,Fin.ext h⟩)
           by_cases hlt : (blk l:ℕ) < (a:ℕ)
           · rw[hgapC i.1 l (by rw[i.2];exact hlt),map_zero,zero_mul]
           · rw[hgapC l j.1 (by rw[j.2];omega),map_zero,mul_zero]
         rw[hsub]
         exact sum_bij (fun l hl=>(⟨l,(mem_filter.mp hl).2⟩ : BlkIdx a))
           (fun _ _=>mem_univ _) (fun _ _ _ _ h=>congrArg Subtype.val h)
           (fun l _=>⟨l.1,mem_filter.mpr ⟨mem_univ _,l.2⟩,rfl⟩)
           (fun _ _=>rfl) }
   have hsimp_a : ∀ U : Submodule k (ComodSpace (CB a)),
       (∀ g₀ : Pt k R₀,∀ v∈U,ρa g₀ v∈U)→U = ⊥ ∨ U = ⊤ := fun U hU =>
     hsimple a U fun g v hv=>by
       have h0 : mulVec (Matrix.of fun i j=>(resR₀ ⟨g⟩).hom (CR i j)) v∈U :=
         hU (resR₀ ⟨g⟩) v hv
       have heq : mulVec (Matrix.of fun i j=>(resR₀ ⟨g⟩).hom (CR i j)) v =
           fun i=>∑ j,g (C i.1 j.1)* v j:= funext fun i=>by
         change ∑ j : BlkIdx a,(resR₀ ⟨g⟩).hom (CR i j)* v j=_
         exact sum_congr rfl fun j _=>congrArg (· * v j) (hresR₀_apply ⟨g⟩ (CR i j))
       rwa[heq] at h0
   refine q104 hsepB htayB (idCompSubgroup k R₀) hH0_norm (CB a) ρa hsimp_a
     fun U=>⟨fun hU gB => ?_,fun hU h hh => ?_⟩
   · have hh : (⟨gB.comp πB⟩ : Pt k R₀)∈idCompSubgroup k R₀:= fun x hx=>by
       change gB (Ideal.Quotient.mk (idCompIdeal k R₀) x)=0
       rw[(eq_zero_iff_mem).mpr hx,map_zero]
     exact hU ⟨gB.comp πB⟩ hh
   · let gB : B →ₐ[k] k:=Ideal.Quotient.liftₐ (idCompIdeal k R₀) h.hom hh
     intro v hv
     exact hU gB v hv
 have hder_of_ss : ∀ (Q:Type u) [LieRing Q] [LieAlgebra k Q] [Module.Finite k Q]
     [HasTrivialRadical k Q],
     (⊤ : LieIdeal k Q) = ⁅(⊤ : LieIdeal k Q),(⊤ : LieIdeal k Q)⁆ :=
   fun Q _ _ _ _=>q105 (k:=k) Q
 let Tfam : ∀ a : Fin m,Set (LieSubmodule k (PtDer k B) (ComodSpace (CB a))) :=
   fun a=>Classical.choose (hcliff_all a)
 obtain ⟨hZ_cent,hZ_scal,hS_ss,hSZ_sup⟩ :=
   q64 (k:=k) (L:=PtDer k B) hder_of_ss
     (ι := ULift.{u} (Fin m)) (fun a=>ComodSpace (CB a.down)) (fun a=>Tfam a.down)
     (fun a=>(choose_spec (hcliff_all a.down)).1)
     (fun a=>(choose_spec (hcliff_all a.down)).2)
     (fun D hD=>hfaith_B D fun a i j=>by
       have h0 : (∑ l : BlkIdx a,D.toLinearMap ((CB a).Θ i l) *
           (Pi.single j (1:k) : BlkIdx a→ k) l)=0 :=
         congrFun (hD ⟨a⟩ (Pi.single j 1)) i
       rw[sum_eq_single j (fun l _ hl=>by rw[Pi.single_eq_of_ne hl,mul_zero])
         (fun h=>absurd (mem_univ j) h),Pi.single_eq_same,mul_one] at h0
       exact h0)
 let Z : LieIdeal k (PtDer k B):=radical k (PtDer k B)
 let S : LieIdeal k (PtDer k B) := ⁅(⊤ : LieIdeal k (PtDer k B)),(⊤ : LieIdeal k (PtDer k B))⁆
 have : HasTrivialRadical k S:=hS_ss
 let B₁ : Subalgebra k B:= adjoin k
   ({b:B | ∃ (a:Fin m) (i j:BlkIdx a),(CB a).Θ i j=b} ∪
    {b:B | ∃ (a:Fin m) (i j:BlkIdx a),CBinv a i j=b})
 have hno_rel : ∀ Δ : Derivation k B (FractionRing B),(∀ b∈B₁,Δ b=0) → Δ = 0 :=
   q98 (k:=k) (B:=B) hsepB
     (HopfAlgebra.antipodeAlgHom k B)
     (fun g b=>by
       let gp : Pt k B:=⟨g⟩
       have h1 : (TensorProduct.lid k B)
           ((g.comp (HopfAlgebra.antipodeAlgHom k B)).toLinearMap.rTensor B
             (Coalgebra.comul b))= leftShift gp⁻¹.hom b :=
         congrArg (fun F=>F b) (q11 gp⁻¹.hom).symm
       rw[h1,q13 gp gp⁻¹ b,inv_mul_cancel];rfl)
     (fun g b=>by
       let gp : Pt k B:=⟨g⟩
       have hls : ∀ (p:Pt k B) (x:B),
           (TensorProduct.lid k B) (p.hom.toLinearMap.rTensor B (Coalgebra.comul x)) =
             leftShift p.hom x :=
         fun p x=>congrArg (fun F=>F x) (q11 p.hom).symm
       rw[hls gp b]
       refine (hls gp⁻¹ (leftShift gp.hom b)).trans (sub_eq_zero.mp ?_)
       exact hsepB _ fun xh=>by
         let xp : Pt k B:=⟨xh⟩
         change xp.hom (leftShift gp⁻¹.hom (leftShift gp.hom b) - b)=0
         rw[map_sub,q13,q13,← mul_assoc,mul_inv_cancel,one_mul,
           sub_self])
     (fun a=>(CB a).Θ) (fun a=>(CB a).comul_eq) hfaith_B B₁
     (fun a i j=>subset_adjoin (Or.inl ⟨a,i,j,rfl⟩))
 have halg_B : ∀ b : B,IsAlgebraic
     (Subfield.closure (algebraMap B (FractionRing B) '' (B₁:Set B)))
     (algebraMap B (FractionRing B) b) :=
   q66 (k:=k) (B:=B) B₁ hno_rel
 have hZ_loc_diag : ∀ z∈Z,∀ b : B,∃ (Se:Finset k) (ve:k→B),
     (∀ c∈Se,invDer z (ve c)=c• ve c)∧b=∑ c∈Se,ve c:= fun z hz =>
   q107 CB CBinv hCB_mulL hCB_mulR Tfam
     (fun a=>(choose_spec (hcliff_all a)).2) B₁ rfl halg_B z
     (fun a W hW=>hZ_scal ⟨a⟩ W hW z hz)
 exact @q110 k A _ _ _ _ _ R₀ _ instHopfR₀ hR₀_ft hcot_fin W₀ hcCot_mul hcCot_one gAct hgAct_apply M σU_M dM mB rM
   πM hπM_σU hπM_apply resR₀ rAct hresR₀_surj hrM_comul hrM_counit hrAct_eq hrAct_res hπM_equiv
   hH0_norm reps hreps_ne
   (fun x=>⟨Classical.choose (hreps_uniq x),
     (choose_spec (hreps_uniq x)).1.1,
     (choose_spec (hreps_uniq x)).1.2,
     fun r' hr' hm'=>(choose_spec (hreps_uniq x)).2 r' ⟨hr',hm'⟩⟩) B _ _ _ πB
   (fun _=>eq_zero_iff_mem) hπB_comul hπB_counit
   (fun (h:Pt k R₀) hh=>⟨Ideal.Quotient.liftₐ (idCompIdeal k R₀) h.hom (fun _ hr=>hh hr),AlgHom.ext fun _=>rfl⟩)
   hsepB htayB hder_of_ss hZ_cent hS_ss (LieSubmodule.toSubmodule_injective hSZ_sup) hZ_loc_diag
private noncomputable def q112 {k R:Type u} [Field k] [CommRing R] [HopfAlgebra k R]
   {M:Type u} [AddCommMonoid M] [Module k M] {d:ℕ} (mB:Module.Basis (Fin d) k M)
   (rM:Matrix (Fin d) (Fin d) R)
   (hcomul:∀ a b,Coalgebra.comul (R:=k) (rM a b)=∑ l : Fin d,rM a l ⊗ₜ[k] rM l b)
   (hcounit:∀ a b,counitAlgHom k R (rM a b)=(1:Matrix (Fin d) (Fin d) k) a b) :
   Pt k R →* Module.End k M where
 toFun g₀ :=
   { toFun:= fun x=>∑ i : Fin d,(∑ j : Fin d,g₀.hom (rM i j)* mB.coord j x)• mB i
     map_add':= fun _ _=>by simp only [map_add,mul_add,sum_add_distrib,add_smul]
     map_smul':= fun c x=>by
       rw[RingHom.id_apply,smul_sum]
       refine sum_congr rfl fun i _ => ?_
       rw[smul_smul];congr 1;rw[mul_sum]
       exact sum_congr rfl fun j _=>by rw[map_smul,smul_eq_mul];ring }
 map_one':= mB.ext fun j=>by
   have hcd : ∀ a b : Fin d,mB.coord a (mB b)=if b= a then 1 else 0:= fun a b=>by
     rw[coord_apply,repr_self,single_apply]
   change ∑ i : Fin d,(∑ l : Fin d,(1:Pt k R).hom (rM i l)* mB.coord l (mB j))• mB i= mB j
   have hsum : ∀ i,∑ l : Fin d,(1:Pt k R).hom (rM i l)* mB.coord l (mB j) =
       if i=j then 1 else 0:= fun i=>by
     rw[sum_eq_single j (fun l _ hl=>by rw[hcd l j,if_neg (Ne.symm hl),mul_zero])
       (fun h=>absurd (mem_univ j) h),hcd j j,if_pos rfl,mul_one]
     have:=hcounit i j;rwa[Matrix.one_apply] at this
   simp_rw[hsum]
   rw[sum_eq_single j (fun i _ hi=>by rw[if_neg hi,zero_smul])
     (fun h=>absurd (mem_univ j) h),if_pos rfl,one_smul]
 map_mul' g₁ g₂:= mB.ext fun j=>by
   have hcd : ∀ a b : Fin d,mB.coord a (mB b)=if b= a then 1 else 0:= fun a b=>by
     rw[coord_apply,repr_self,single_apply]
   have hmul : ∀ a b,(g₁* g₂).hom (rM a b)=∑ l : Fin d,g₁.hom (rM a l)* g₂.hom (rM l b) :=
     fun a b=>by
       change ptMul g₁.hom g₂.hom (rM a b)=_
       simp only [q05,hcomul a b,map_sum]
       exact sum_congr rfl fun _ _=>rfl
   have hcoord : ∀ (g₀:Pt k R) (v:M) (l:Fin d),
       mB.coord l (∑ i : Fin d,(∑ b : Fin d,g₀.hom (rM i b)* mB.coord b v)• mB i) =
         ∑ b : Fin d,g₀.hom (rM l b)* mB.coord b v:= fun g₀ v l=>by
     rw[map_sum,sum_eq_single l (fun i _ hi=>by
         rw[map_smul,hcd l i,if_neg hi,smul_zero]) (fun h=>absurd (mem_univ l) h),
       map_smul,hcd l l,if_pos rfl,smul_eq_mul,mul_one]
   change ∑ i : Fin d,(∑ x : Fin d,(g₁* g₂).hom (rM i x)* mB.coord x (mB j))• mB i =
     ∑ i : Fin d,(∑ l : Fin d,g₁.hom (rM i l)* mB.coord l _)• mB i
   refine sum_congr rfl fun i _=>congrArg (· • mB i) ?_
   rw[sum_eq_single j (fun x _ hx=>by rw[hcd x j,if_neg (Ne.symm hx),mul_zero])
       (fun h=>absurd (mem_univ j) h),hcd j j,if_pos rfl,mul_one,hmul i j]
   refine sum_congr rfl fun l _=>congrArg (g₁.hom (rM i l) * ·) ?_
   symm;change mB.coord l (∑ i : Fin d,_)=_
   rw[hcoord,sum_eq_single j (fun x _ hx=>by
       rw[hcd x j,if_neg (Ne.symm hx),mul_zero]) (fun h=>absurd (mem_univ j) h),
     hcd j j,if_pos rfl,mul_one]
private lemma q113 {k U V:Type u} [Field k]
   [AddCommGroup U] [Module k U] [Module.Finite k U] [AddCommGroup V] [Module k V] [Module.Finite k V]
   {ι : Type u} (g:ι → Module.End k (U →ₗ[k] V)) : ∃ (M:Submodule k (U →ₗ[k] V)),
     (∀ f,f∈M↔∀ i,g i f= f)∧Module.Finite k M∧Module.Free k M ∧
     ∃ pr : (U →ₗ[k] V) →ₗ[k] M,∀ x : M,pr x.1=x:=by
 have : Module.Free k U:=of_divisionRing k U
 have : Module.Finite k (U →ₗ[k] V):=Module.Finite.linearMap k k U V
 let M : Submodule k (U →ₗ[k] V) :=
   { carrier:={f | ∀ i,g i f= f}
     zero_mem':= fun i=>map_zero (g i)
     add_mem':= fun ha hb i=>by rw[map_add,ha i,hb i]
     smul_mem':= fun c _ ha i=>by rw[map_smul,ha i] }
 have hfin : Module.Finite k M:=inferInstance
 have hfree : Module.Free k M:=of_divisionRing k M
 obtain ⟨Mc,hMc⟩:=Submodule.exists_isCompl M
 exact ⟨M,fun _=>Iff.rfl,hfin,hfree,M.projectionOnto Mc hMc,
   fun x=>Submodule.projectionOnto_apply_left hMc x⟩
private lemma q114 {k A U V:Type u} [Field k] [CommRing A] [Algebra k A]
   [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] {G:Type u} (gHom:G→A →ₐ[k] k)
   {rC dW:ℕ} (bCot:Module.Basis (Fin rC) k U) (eW:Module.Basis (Fin dW) k V)
   (cW:G→V →ₗ[k] V) (cU:G→U →ₗ[k] U) (ω : Matrix (Fin dW) (Fin dW) A)
   (hω : ∀ (g:G) (i j:Fin dW),eW.coord i (cW g (eW j))= gHom g (ω i j))
   (η : Matrix (Fin rC) (Fin rC) A)
   (hη : ∀ (g:G) (i j:Fin rC),bCot.coord i (cU g (bCot j))= gHom g (η i j))
   (ξ : Module.Dual k (U →ₗ[k] V)) (f:U →ₗ[k] V) :
   ∃ a : A,∀ g : G,ξ ((cW g).comp (f.comp (cU g)))= gHom g a:=by
 let basF (p:Fin dW) (q:Fin rC) : U →ₗ[k] V :=
   { toFun:= fun x=>bCot.coord q x•eW p
     map_add':= fun x y=>by rw[map_add,add_smul]
     map_smul':= fun c x=>by rw[map_smul,RingHom.id_apply,smul_eq_mul,mul_smul] }
 refine ⟨∑ p : Fin dW,∑ q : Fin rC,ξ (basF p q) •
   (∑ p' : Fin dW,∑ q' : Fin rC,eW.coord p' (f (bCot q'))•(ω p p' * η q' q)),fun g => ?_⟩
 have hgf : (cW g).comp (f.comp (cU g))=∑ p : Fin dW,∑ q : Fin rC,
     (∑ p' : Fin dW,∑ q' : Fin rC,
       eW.coord p' (f (bCot q'))* gHom g (ω p p')* gHom g (η q' q))•basF p q :=
   bCot.ext fun q₀=>eW.repr.injective <| Finsupp.ext fun p₀=>by
     have hr : (eW.repr ((∑ p,∑ q,(∑ p',∑ q',
         eW.coord p' (f (bCot q'))* gHom g (ω p p')* gHom g (η q' q))•basF p q) (bCot q₀))) p₀ =
         ∑ p',∑ q',eW.coord p' (f (bCot q'))* gHom g (ω p₀ p')* gHom g (η q' q₀):=by
       have happ : ∀ (F:Fin dW→Fin rC→ k),
           (eW.repr ((∑ p,∑ q,F p q•basF p q) (bCot q₀))) p₀=F p₀ q₀:= fun F=>by
         have h1 : (∑ p,∑ q,F p q•basF p q) (bCot q₀) =
             ∑ p,∑ q,F p q•(bCot.coord q (bCot q₀)•eW p):=by
           let ev : (U →ₗ[k] V) →ₗ[k] V:=LinearMap.applyₗ (bCot q₀)
           change ev (∑ p,∑ q,F p q•basF p q)=_
           rw[map_sum];exact sum_congr rfl fun p _=>map_sum ev _ _
         rw[h1,map_sum,finsetSum_apply,
           sum_eq_single p₀ (fun p _ hp=>by
             rw[map_sum,finsetSum_apply]
             exact sum_eq_zero fun q _=>by
               rw[map_smul,map_smul,Finsupp.smul_apply,Finsupp.smul_apply,
                 repr_self,single_eq_of_ne (Ne.symm hp),smul_zero,smul_zero])
             (fun h=>absurd (mem_univ p₀) h),
           map_sum,finsetSum_apply,
           sum_eq_single q₀ (fun q _ hq=>by
             rw[map_smul,map_smul,coord_apply,repr_self,
               single_eq_of_ne hq,zero_smul,smul_zero,Finsupp.zero_apply])
             (fun h=>absurd (mem_univ q₀) h),
           map_smul,map_smul,coord_apply,repr_self,
           single_eq_same,one_smul,Finsupp.smul_apply,repr_self,
           single_eq_same,smul_eq_mul,mul_one]
       exact happ _
     rw[hr,sum_comm]
     have h1 : cU g (bCot q₀)=∑ q',gHom g (η q' q₀)•bCot q':=by
       conv_lhs=>rw[← bCot.sum_repr (cU g (bCot q₀))]
       exact sum_congr rfl fun q' _=>congrArg (· • bCot q') (hη g q' q₀)
     change eW.coord p₀ (cW g (f (cU g (bCot q₀))))=_
     rw[h1,map_sum,map_sum,map_sum]
     refine sum_congr rfl fun q' _ => ?_
     rw[map_smul,map_smul,map_smul,smul_eq_mul]
     have h2 : eW.coord p₀ (cW g (f (bCot q'))) =
         ∑ p',eW.coord p' (f (bCot q'))* gHom g (ω p₀ p'):=by
       conv_lhs=>rw[← eW.sum_repr (f (bCot q'))]
       rw[map_sum,map_sum]
       exact sum_congr rfl fun p' _=>by
         rw[map_smul,map_smul,smul_eq_mul];exact congrArg (_ * ·) (hω g p₀ p')
     rw[h2,mul_sum];exact sum_congr rfl fun p' _=>mul_comm _ _
 rw[hgf];simp only [map_sum,map_smul,map_mul,smul_eq_mul]
 exact sum_congr rfl fun p _=>sum_congr rfl fun q _=>by
   rw[sum_mul,mul_sum];refine sum_congr rfl fun p' _ => ?_
   rw[sum_mul,mul_sum];exact sum_congr rfl fun q' _=>by ring
private lemma q115 {k A:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   (hsepA:∀ a : A,(∀ g : A →ₐ[k] k,g a=0)→ a=0)
   (R₀:Subalgebra k A) (π₀ : A →ₐ[k] R₀) (hπ₀_id : ∀ r : R₀,π₀ r.1=r)
   (hR₀_anti:∀ r : R₀,HopfAlgebra.antipode k r.1∈R₀)
   (hR₀_comul:∀ r : R₀,Algebra.TensorProduct.map R₀.val R₀.val
     (Algebra.TensorProduct.map π₀ π₀ (Coalgebra.comul r.1))=Coalgebra.comul r.1)
   {d:ℕ} (rM:Matrix (Fin d) (Fin d) R₀) (hmul:∀ (g h:A →ₐ[k] k) (i j:Fin d),
     (ptMul g h) (rM i j).1=∑ l : Fin d,g (rM i l).1*h (rM l j).1) :
   let _ : HopfAlgebra k R₀:=q101 R₀ π₀ hπ₀_id hR₀_anti hR₀_comul
   ∀ i j : Fin d,Coalgebra.comul (R:=k) (rM i j)=∑ l : Fin d,rM i l ⊗ₜ[k] rM l j:=by
 intro _ i j
 let _ : HopfAlgebra k R₀:=q101 R₀ π₀ hπ₀_id hR₀_anti hR₀_comul
 have hinj : Injective (Algebra.TensorProduct.map R₀.val R₀.val):= fun x y h=>by
   have hc : (Algebra.TensorProduct.map π₀ π₀).toLinearMap ∘ₗ
       (Algebra.TensorProduct.map R₀.val R₀.val).toLinearMap=LinearMap.id :=
     TensorProduct.ext' fun a b=>by simp[hπ₀_id]
   exact (congrArg (fun F=>F x) hc).symm.trans
     ((congrArg (Algebra.TensorProduct.map π₀ π₀) h).trans (congrArg (fun F=>F y) hc))
 refine hinj ?_
 change (Algebra.TensorProduct.map R₀.val R₀.val)
   (Algebra.TensorProduct.map π₀ π₀ (Coalgebra.comul (rM i j).1)) =
   (Algebra.TensorProduct.map R₀.val R₀.val) (∑ l : Fin d,rM i l ⊗ₜ[k] rM l j)
 rw[hR₀_comul (rM i j),map_sum]
 apply sub_eq_zero.mp;refine q75 hsepA fun gh hh => ?_
 rw[map_sub,map_sum];apply sub_eq_zero.mpr
 exact hmul gh hh i j
private lemma q116 {k R M:Type u} [Field k] [CommRing R] [HopfAlgebra k R]
   [AddCommMonoid M] [Module k M] {d:ℕ} (mB:Module.Basis (Fin d) k M)
   (rM:Matrix (Fin d) (Fin d) R)
   (hc1:∀ a b,Coalgebra.comul (R:=k) (rM a b)=∑ l : Fin d,rM a l ⊗ₜ[k] rM l b)
   (hc2:∀ a b,counitAlgHom k R (rM a b)=(1:Matrix (Fin d) (Fin d) k) a b)
   (g₀:Pt k R) (f:M →ₗ[k] M) (hf:∀ i j : Fin d,mB.coord i (f (mB j))= g₀.hom (rM i j)) (x:M) :
   q112 mB rM hc1 hc2 g₀ x= f x:=by
 have hb : ∀ j : Fin d,q112 mB rM hc1 hc2 g₀ (mB j)= f (mB j):= fun j=>by
   change (∑ i : Fin d,(∑ l : Fin d,g₀.hom (rM i l)* mB.coord l (mB j))• mB i)= f (mB j)
   refine (sum_congr rfl fun i _=>congrArg (· • mB i) ?_).trans (mB.sum_repr (f (mB j)))
   rw[sum_eq_single j (fun l _ hl=>by
       rw[coord_apply,repr_self,
         single_eq_of_ne hl,mul_zero])
     (fun h=>absurd (mem_univ j) h),
     coord_apply,repr_self,single_eq_same,mul_one,← hf i j]
   rfl
 exact congr_fun (mB.ext hb) x
private lemma q117 {k A W Q:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   [AddCommGroup W] [Module k W] [AddCommGroup Q] [Module k Q]
   {rC dW:ℕ} (bQ:Module.Basis (Fin rC) k Q) (eW:Module.Basis (Fin dW) k W)
   (qW:W →ₗ[k] Q) (cW:Pt k A→W →ₗ[k] W) (cQ:Pt k A→Q →ₗ[k] Q)
   (hcq:∀ (g:Pt k A) (w:W),cQ g (qW w)=qW (cW g w))
   (sQ:Fin rC→W) (hsQ:∀ j,qW (sQ j)=bQ j) (ωW : Matrix (Fin dW) (Fin dW) A)
   (hωW : ∀ (g:Pt k A) (l r:Fin dW),eW.coord l (cW g (eW r))= g.hom (ωW l r)) :
   ∃ η : Matrix (Fin rC) (Fin rC) A,∀ (g:Pt k A) (i j:Fin rC),
     bQ.coord i (cQ g⁻¹ (bQ j))= g.hom (η i j):=by
 refine ⟨fun i j=>∑ l : Fin dW,(bQ.coord i (qW (eW l))) •
   HopfAlgebra.antipode k (∑ r : Fin dW,(eW.repr (sQ j) r) • ωW l r),fun g i j => ?_⟩
 have hcw : cW g⁻¹ (sQ j)=∑ l : Fin dW,
     (∑ r : Fin dW,eW.repr (sQ j) r* g⁻¹.hom (ωW l r))•eW l:=by
   apply eW.repr.injective;ext l
   conv_lhs=>rw[← eW.sum_repr (sQ j)]
   simp only [map_sum,map_smul,finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
   refine (sum_congr rfl fun r _=>congrArg (_ * ·) (hωW g⁻¹ l r)).trans ?_
   symm
   rw[sum_eq_single l (fun l' _ hl'=>by
     rw[repr_self,single_eq_of_ne (Ne.symm hl'),mul_zero])
     (fun h=>absurd (mem_univ l) h),
     repr_self,single_eq_same,mul_one]
 rw[← hsQ j,hcq g⁻¹,hcw,map_sum,map_sum]
 simp only [map_sum,map_smul,smul_eq_mul]
 refine sum_congr rfl fun l _ => ?_
 rw[mul_comm];congr 1
private lemma q118 {k A V:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   [AddCommMonoid V] [Module k V] (gAct:Pt k A→V →ₗ[k] V)
   (hmul:∀ g h,gAct (g*h)=(gAct g).comp (gAct h))
   (M:Submodule k V) (hinv:∀ g,∀ f∈M,gAct g f∈M)
   {dM:ℕ} (mB:Module.Basis (Fin dM) k M) (μA : Matrix (Fin dM) (Fin dM) A)
   (hμA : ∀ (g:Pt k A) (i j:Fin dM),
     mB.coord i ⟨gAct g (mB j).1,hinv g (mB j).1 (mB j).2⟩= g.hom (μA i j))
   (gh hh:A →ₐ[k] k) (i j:Fin dM) :
   ((⟨gh⟩ : Pt k A)*⟨hh⟩).hom (μA i j)=∑ l : Fin dM,gh (μA i l)*hh (μA l j):=by
 let g : Pt k A:=⟨gh⟩;let h : Pt k A:=⟨hh⟩
 rw[← hμA (g*h) i j]
 have h0 : (⟨gAct h (mB j).1,hinv _ _ (mB j).2⟩ : M) =
     ∑ l : Fin dM,h.hom (μA l j)• mB l:=by
   conv_lhs=>rw[← mB.sum_repr ⟨gAct h (mB j).1,hinv _ _ (mB j).2⟩]
   exact sum_congr rfl fun l _=>congrArg (· • mB l) (hμA h l j)
 have hj : gAct h (mB j).1=∑ l : Fin dM,h.hom (μA l j)•(mB l).1 :=
   (congrArg Subtype.val h0).trans (map_sum M.subtype _ _)
 have hgh : (⟨gAct (g*h) (mB j).1,hinv _ _ (mB j).2⟩ : M) =
     ∑ l : Fin dM,h.hom (μA l j)•⟨gAct g (mB l).1,hinv _ _ (mB l).2⟩:=by
   apply Subtype.ext;rw[coe_finsetSum]
   change (gAct (g*h)) (mB j).1=_
   rw[hmul,LinearMap.comp_apply,hj,map_sum]
   exact sum_congr rfl fun l _=>map_smul (gAct g) _ _
 rw[hgh,map_sum]
 exact sum_congr rfl fun l _=>by rw[map_smul,smul_eq_mul,hμA g i l,mul_comm]
private lemma q119 {k A:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   (hsepA:∀ a : A,(∀ g : A →ₐ[k] k,g a=0)→ a=0) : (∀ (g h:Pt k A) (a:A),
     conjAction (g*h).hom a=conjAction g.hom (conjAction h.hom a)) ∧
   (∀ a : A,conjAction (1:Pt k A).hom a= a) ∧
   (∀ g h : Pt k A,conjCotangent (g*h)=(conjCotangent g).comp (conjCotangent h)) ∧
   conjCotangent (1:Pt k A)=LinearMap.id:=by
 have hm : ∀ (g h:Pt k A) (a:A),
     conjAction (g*h).hom a=conjAction g.hom (conjAction h.hom a):= fun g h a =>
   sub_eq_zero.mp <| hsepA _ fun xh=>by
     let x : Pt k A:=⟨xh⟩
     change x.hom (conjAction (g*h).hom a - conjAction g.hom (conjAction h.hom a))=0
     rw[map_sub,q19,q19,q19]
     rw[show (g*h)⁻¹ * x*(g*h)=h⁻¹ * (g⁻¹ * x* g)*h by group,sub_self]
 have h1 : ∀ a : A,conjAction (1:Pt k A).hom a= a:= fun a =>
   sub_eq_zero.mp <| hsepA _ fun xh=>by
     let x : Pt k A:=⟨xh⟩
     change x.hom (conjAction (1:Pt k A).hom a - a)=0
     rw[map_sub,q19];simp
 refine ⟨hm,h1,fun g h=>LinearMap.ext fun x => ?_,LinearMap.ext fun x => ?_⟩
 · obtain ⟨v,rfl⟩:= mk_surjective _ x
   exact congrArg (cotangentProj k A) (Subtype.ext (hm g h v.1))
 · obtain ⟨v,rfl⟩:= mk_surjective _ x
   exact congrArg (cotangentProj k A) (Subtype.ext (h1 v.1))
private lemma q120 {k A V:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   [AddCommMonoid V] [Module k V] (gAct:Pt k A→V →ₗ[k] V) (hone:gAct 1=LinearMap.id)
   (M:Submodule k V) (hinv:∀ g,∀ f∈M,gAct g f∈M)
   {dM:ℕ} (mB:Module.Basis (Fin dM) k M) (μA : Matrix (Fin dM) (Fin dM) A)
   (hμA : ∀ (g:Pt k A) (i j:Fin dM),
     mB.coord i ⟨gAct g (mB j).1,hinv g (mB j).1 (mB j).2⟩= g.hom (μA i j))
   (i j:Fin dM) : (1:Pt k A).hom (μA i j)=(1:Matrix (Fin dM) (Fin dM) k) i j:=by
 rw[← hμA 1 i j,show (⟨gAct 1 (mB j).1,hinv 1 _ (mB j).2⟩ : M)= mB j from
   Subtype.ext (by change (gAct 1) (mB j).1=(mB j).1;rw[hone];rfl),
   coord_apply,repr_self,Matrix.one_apply]
 by_cases h : i=j
 · subst h;rw[single_eq_same,if_pos rfl]
 · rw[single_eq_of_ne h,if_neg h]
private lemma q121 {k A R V:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   [CommRing R] [HopfAlgebra k R] [AddCommMonoid V] [Module k V]
   (gAct:Pt k A→V →ₗ[k] V) (M:Submodule k V) (hinv:∀ g,∀ f∈M,gAct g f∈M)
   {dM:ℕ} (mB:Module.Basis (Fin dM) k M) (rM:Matrix (Fin dM) (Fin dM) R)
   (hc1:∀ i j,Coalgebra.comul (R:=k) (rM i j)=∑ l : Fin dM,rM i l ⊗ₜ[k] rM l j)
   (hc2:∀ i j,counitAlgHom k R (rM i j)=(1:Matrix (Fin dM) (Fin dM) k) i j)
   (resR:Pt k A →* Pt k R) (hres:∀ (g:Pt k A) (i j:Fin dM),
     mB.coord i ⟨gAct g (mB j).1,hinv g (mB j).1 (mB j).2⟩=(resR g).hom (rM i j)) :
   ∃ rAct : Pt k R →* Module.End k M,
     (∀ g₀ x,rAct g₀ x=∑ a : Fin dM,(∑ b : Fin dM,g₀.hom (rM a b)* mB.coord b x)• mB a) ∧
     (∀ (g:Pt k A) (x:M),(rAct (resR g) x).1= gAct g x.1) :=
 ⟨q112 mB rM hc1 hc2,fun _ _=>rfl,fun g x=>by
   let fg : M →ₗ[k] M :=
     { toFun:= fun y=>⟨gAct g y.1,hinv g y.1 y.2⟩
       map_add':= fun a b=>Subtype.ext (map_add (gAct g) a.1 b.1)
       map_smul':= fun c a=>Subtype.ext (map_smul (gAct g) c a.1) }
   exact congrArg Subtype.val (q116 mB rM hc1 hc2 (resR g) fg (hres g) x)⟩
private lemma q122 (k A:Type u) [Field k] [IsAlgClosed k] [CharZero k]
   [CommRing A] [HopfAlgebra k A] {d rC:ℕ} (C Cinv:Matrix (Fin d) (Fin d) A)
   (hsepA:∀ a : A,(∀ g : A →ₐ[k] k,g a=0)→ a=0)
   (hCinv:∀ i j,Cinv i j=HopfAlgebra.antipode k (C i j))
   (hadj:adjoin k (Set.range fun p : Fin d × Fin d=>C p.1 p.2) = ⊤)
   (hconj_C:∀ (g:Pt k A) (i j:Fin d),conjAction g.hom (C i j) =
     ∑ r : Fin d,∑ s : Fin d,(g⁻¹.hom (C i r)* g.hom (C s j))•C r s)
   (bCot:Module.Basis (Fin rC) k (CotangentSpace k A))
   (σU : CotangentSpace k A →ₗ[k] augSubmodule k A)
   (hσU_sec : ∀ x : CotangentSpace k A,cotangentProj k A (σU x)=x) :
   ∃ (W₀:Submodule k (augSubmodule k A)) (_:Module.Finite k W₀) (_:Module.Free k W₀)
     (gAct:Pt k A→(CotangentSpace k A →ₗ[k] W₀) →ₗ[k] (CotangentSpace k A →ₗ[k] W₀)),
     (∀ x,σU x∈W₀) ∧
     (∀ g h : Pt k A,conjCotangent (g*h)=(conjCotangent g).comp (conjCotangent h)) ∧
     conjCotangent (1:Pt k A)=LinearMap.id ∧
     (∀ g f x,(gAct g f x).1=conjIdeal g (f (conjCotangent g⁻¹ x)).1) ∧
     (∀ g h,gAct (g*h)=(gAct g).comp (gAct h))∧ gAct 1=LinearMap.id ∧
     (∀ (ξ : Module.Dual k (CotangentSpace k A →ₗ[k] W₀)) (f:CotangentSpace k A →ₗ[k] W₀),
       ∃ a : A,∀ g : Pt k A,ξ (gAct g f)= g.hom a):=by
 classical
 obtain ⟨W₀,hW₀_inv,hW₀_fin,hW₀_mem,hW₀_mat⟩ :=
   q99 (k:=k) (A:=A) C Cinv hadj conjAction q20
     (fun g i j=>(hconj_C ⟨g⟩ i j).trans (sum_congr rfl fun r _ =>
       sum_congr rfl fun l _=>by rw[hCinv];rfl))
     (fun a:Fin rC => σU (bCot a))
 have : Module.Finite k W₀:=hW₀_fin
 have hW₀_free : Module.Free k W₀:=of_divisionRing k W₀
 let cW (g:Pt k A) : W₀ →ₗ[k] W₀ :=
   { toFun:= fun w=>⟨conjIdeal g w.1,hW₀_inv g.hom w.1 w.2⟩
     map_add':= fun a b=>Subtype.ext (map_add (conjIdeal g) a.1 b.1)
     map_smul':= fun c a=>Subtype.ext (map_smul (conjIdeal g) c a.1) }
 obtain ⟨hconj_mul,hconj_one,hcCot_mul,hcCot_one⟩:=q119 hsepA
 have hcW_mul : ∀ g h : Pt k A,cW (g*h)=(cW g).comp (cW h):= fun g h =>
   LinearMap.ext fun w=>Subtype.ext (Subtype.ext (hconj_mul g h w.1.1))
 have hcW_one : cW 1=LinearMap.id :=
   LinearMap.ext fun w=>Subtype.ext (Subtype.ext (hconj_one w.1.1))
 let gAct (g:Pt k A) : (CotangentSpace k A →ₗ[k] W₀) →ₗ[k] (CotangentSpace k A →ₗ[k] W₀) :=
   { toFun:= fun f=>(cW g).comp (f.comp (conjCotangent g⁻¹))
     map_add':= fun f₁ f₂=>LinearMap.ext fun x=>map_add (cW g) (f₁ _) (f₂ _)
     map_smul':= fun c f=>LinearMap.ext fun x=>map_smul (cW g) c (f _) }
 let dW:= finrank k W₀
 let eW : Module.Basis (Fin dW) k W₀:= finBasis k W₀
 obtain ⟨ωW,hωW⟩:=hW₀_mat eW
 obtain ⟨ηCot,hηCot⟩:=q117 (W:=W₀) (Q:=CotangentSpace k A)
   bCot eW ((cotangentProj k A).comp W₀.subtype) cW conjCotangent (fun _ _=>rfl)
   (fun j=>⟨σU (bCot j),hW₀_mem j⟩) (fun j=>hσU_sec (bCot j)) ωW (fun g l r=>hωW g.hom l r)
 refine ⟨W₀,hW₀_fin,hW₀_free,gAct,fun x => ?_,hcCot_mul,hcCot_one,fun _ _ _=>rfl,
   fun g h=>LinearMap.ext fun f=>LinearMap.ext fun x=>by
     simp only [gAct,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,mul_inv_rev,
       hcW_mul,hcCot_mul],
   LinearMap.ext fun f=>LinearMap.ext fun x=>by
     simp only [gAct,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,inv_one,
       hcW_one,hcCot_one,LinearMap.id_apply],
   fun ξ f=>q114 (U:=CotangentSpace k A) (V:=W₀) Pt.hom bCot eW cW
     (fun g=>conjCotangent g⁻¹) ωW (fun g a b=>hωW g.hom a b) ηCot hηCot ξ f⟩
 rw[← bCot.sum_repr x,map_sum]
 exact Submodule.sum_mem W₀ fun a _=>by rw[map_smul];exact W₀.smul_mem _ (hW₀_mem a)
private lemma q123 {k A W:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   [AddCommGroup W] [Module k W] [Module.Finite k W] [Module.Finite k (CotangentSpace k A)]
   (unipGrp:Subgroup (Pt k A)) (hunip_norm:unipGrp.Normal)
   (hcCot_mul:∀ g h : Pt k A,conjCotangent (g*h)=(conjCotangent g).comp (conjCotangent h))
   (hcCot_one:conjCotangent (1:Pt k A)=LinearMap.id)
   (gAct:Pt k A→(CotangentSpace k A →ₗ[k] W) →ₗ[k] (CotangentSpace k A →ₗ[k] W))
   (hgAct_mul:∀ g h,gAct (g*h)=(gAct g).comp (gAct h)) (sU:CotangentSpace k A →ₗ[k] W)
   (hsU:∀ (u:unipGrp) (x:CotangentSpace k A),
     gAct u.1 sU x=sU (conjCotangent u.1 (conjCotangent u.1⁻¹ x))) :
   ∃ (M:Submodule k (CotangentSpace k A →ₗ[k] W)) (_:Module.Finite k M) (_:Module.Free k M)
     (prM:(CotangentSpace k A →ₗ[k] W) →ₗ[k] M) (σU_M : M),
     σU_M.1=sU∧(∀ x : M,prM x.1=x)∧(∀ f∈M,∀ u : unipGrp,gAct u.1 f= f) ∧
     (∀ g : Pt k A,∀ f∈M,gAct g f∈M):=by
 obtain ⟨M,hmem,hfin,hfree,prM,hprM⟩ :=
   q113 (k:=k) (U:=CotangentSpace k A) (V:=W) (fun u:unipGrp=>gAct u.1)
 refine ⟨M,hfin,hfree,prM,⟨sU,(hmem sU).mpr fun u=>LinearMap.ext fun x=>(hsU u x).trans
   (congrArg sU (congr_fun ((hcCot_mul u.1 u.1⁻¹).symm.trans
     ((congrArg conjCotangent (mul_inv_cancel u.1)).trans hcCot_one)) x))⟩,
   rfl,hprM,fun f hf=>(hmem f).mp hf,fun g f hf=>(hmem _).mpr fun u => ?_⟩
 let u' : Pt k A:= g⁻¹ * u.1* g
 have hu' : u'∈unipGrp:=by simpa[u',mul_assoc] using hunip_norm.conj_mem u.1 u.2 g⁻¹
 change ((gAct u.1).comp (gAct g)) f= gAct g f
 rw[← hgAct_mul,show u.1* g= g*u' by simp[u',mul_assoc],hgAct_mul,LinearMap.comp_apply,
   (hmem f).mp hf ⟨u',hu'⟩]
private lemma q124 {k A R₀ V:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   [CommRing R₀] [HopfAlgebra k R₀] [AddCommMonoid V] [Module k V]
   (unipGrp:Subgroup (Pt k A)) (gAct:Pt k A→V →ₗ[k] V)
   (hgAct_mul:∀ g h,gAct (g*h)=(gAct g).comp (gAct h)) (hgAct_one:gAct 1=LinearMap.id)
   (hlin_mat:∀ (ξ : Module.Dual k V) (f:V),∃ a : A,∀ g : Pt k A,ξ (gAct g f)= g.hom a)
   (M:Submodule k V) (prM:V →ₗ[k] M) (hprM:∀ x : M,prM x.1=x)
   (hM_fix:∀ f∈M,∀ u : unipGrp,gAct u.1 f= f) (hM_inv:∀ g : Pt k A,∀ f∈M,gAct g f∈M)
   {dM:ℕ} (mB:Module.Basis (Fin dM) k M) (resR₀:Pt k A →* Pt k R₀)
   (hlift_R₀:∀ a : A,(∀ (g:Pt k A) (u:unipGrp),(g*u.1).hom a= g.hom a) →
     ∃ r : R₀,∀ g : Pt k A,(resR₀ g).hom r= g.hom a)
   (hcomul_of_mul:∀ (rM:Matrix (Fin dM) (Fin dM) R₀),(∀ (g h:Pt k A) (i j:Fin dM),
       (resR₀ (g*h)).hom (rM i j)=∑ l : Fin dM,(resR₀ g).hom (rM i l)*(resR₀ h).hom (rM l j)) →
     ∀ i j,Coalgebra.comul (R:=k) (rM i j)=∑ l : Fin dM,rM i l ⊗ₜ[k] rM l j)
   (hcounit_R₀:∀ r : R₀,counitAlgHom k R₀ r=(resR₀ 1).hom r) :
   ∃ (rM:Matrix (Fin dM) (Fin dM) R₀) (rAct:Pt k R₀ →* Module.End k M),
     (∀ i j,Coalgebra.comul (R:=k) (rM i j)=∑ l : Fin dM,rM i l ⊗ₜ[k] rM l j) ∧
     (∀ i j,counitAlgHom k R₀ (rM i j)=(1:Matrix (Fin dM) (Fin dM) k) i j) ∧
     (∀ g₀ x,rAct g₀ x=∑ a : Fin dM,(∑ b : Fin dM,g₀.hom (rM a b)* mB.coord b x)• mB a) ∧
     (∀ (g:Pt k A) (x:M),(rAct (resR₀ g) x).1= gAct g x.1):=by
 let μA : Matrix (Fin dM) (Fin dM) A :=
   fun i j=>Classical.choose (hlin_mat ((mB.coord i).comp prM) (mB j).1)
 have hμA : ∀ (g:Pt k A) (i j:Fin dM),
     mB.coord i ⟨gAct g (mB j).1,hM_inv g (mB j).1 (mB j).2⟩= g.hom (μA i j) :=
   fun g i j=>(congrArg (mB.coord i) (hprM ⟨gAct g (mB j).1,hM_inv g (mB j).1 (mB j).2⟩).symm).trans
     (choose_spec (hlin_mat ((mB.coord i).comp prM) (mB j).1) g)
 have he : ∀ i j,∃ r : R₀,∀ g : Pt k A,(resR₀ g).hom r= g.hom (μA i j) :=
   fun i j=>hlift_R₀ (μA i j) fun g u=>by
     rw[← hμA (g*u.1) i j,← hμA g i j];congr 1;apply Subtype.ext
     change (gAct (g*u.1)) (mB j).1= gAct g (mB j).1
     rw[hgAct_mul,LinearMap.comp_apply,hM_fix (mB j).1 (mB j).2 u]
 let rM : Matrix (Fin dM) (Fin dM) R₀:= fun i j=>Classical.choose (he i j)
 have hrM : ∀ (g:Pt k A) (i j:Fin dM),(resR₀ g).hom (rM i j)= g.hom (μA i j) :=
   fun g i j=>choose_spec (he i j) g
 have hc1:=hcomul_of_mul rM fun g h i j=>(hrM (g*h) i j).trans
   ((q118 gAct hgAct_mul M hM_inv mB μA hμA g.hom h.hom i j).trans
     (sum_congr rfl fun l _=>by rw[hrM g i l,hrM h l j]))
 have hc2 : ∀ i j,counitAlgHom k R₀ (rM i j)=(1:Matrix (Fin dM) (Fin dM) k) i j :=
   fun i j=>(hcounit_R₀ _).trans ((hrM 1 i j).trans
     (q120 gAct hgAct_one M hM_inv mB μA hμA i j))
 obtain ⟨rAct,heq,hres⟩:=q121 gAct M hM_inv mB rM hc1 hc2 resR₀
   (fun g i j=>(hμA g i j).trans (hrM g i j).symm)
 exact ⟨rM,rAct,hc1,hc2,heq,hres⟩
private lemma q125 (k A R₀:Type u) [Field k] [IsAlgClosed k] [CharZero k]
   [CommRing A] [HopfAlgebra k A] [CommRing R₀] [HopfAlgebra k R₀]
   (unipGrp:Subgroup (Pt k A)) (hunip_norm:unipGrp.Normal)
   (W₀:Submodule k (augSubmodule k A)) [Module.Finite k W₀] [Module.Free k W₀]
   [Module.Finite k (CotangentSpace k A)]
   (hcCot_mul:∀ g h : Pt k A,conjCotangent (g*h)=(conjCotangent g).comp (conjCotangent h))
   (hcCot_one:conjCotangent (1:Pt k A)=LinearMap.id)
   (gAct:Pt k A→(CotangentSpace k A →ₗ[k] W₀) →ₗ[k] (CotangentSpace k A →ₗ[k] W₀))
   (hgAct_val:∀ g f x,(gAct g f x).1=conjIdeal g (f (conjCotangent g⁻¹ x)).1)
   (hgAct_mul:∀ g h,gAct (g*h)=(gAct g).comp (gAct h)) (hgAct_one:gAct 1=LinearMap.id)
   (hlin_mat:∀ (ξ : Module.Dual k (CotangentSpace k A →ₗ[k] W₀))
     (f:CotangentSpace k A →ₗ[k] W₀),∃ a : A,∀ g : Pt k A,ξ (gAct g f)= g.hom a)
   (σU : CotangentSpace k A →ₗ[k] augSubmodule k A) (hσU_in_W₀ : ∀ x,σU x∈W₀)
   (hσU_sec : ∀ x,cotangentProj k A (σU x)=x) (hσU_equiv : ∀ (u:unipGrp) (x:CotangentSpace k A),
     σU (conjCotangent u.1 x)=conjIdeal u.1 (σU x)) (resR₀:Pt k A →* Pt k R₀)
   (hlift_R₀:∀ a : A,(∀ (g:Pt k A) (u:unipGrp),(g*u.1).hom a= g.hom a) →
     ∃ r : R₀,∀ g : Pt k A,(resR₀ g).hom r= g.hom a)
   (hcomul_of_mul:∀ {dM:ℕ} (rM:Matrix (Fin dM) (Fin dM) R₀),(∀ (g h:Pt k A) (i j:Fin dM),
       (resR₀ (g*h)).hom (rM i j)=∑ l : Fin dM,(resR₀ g).hom (rM i l)*(resR₀ h).hom (rM l j)) →
     ∀ i j,Coalgebra.comul (R:=k) (rM i j)=∑ l : Fin dM,rM i l ⊗ₜ[k] rM l j)
   (hcounit_R₀:∀ r : R₀,counitAlgHom k R₀ r=(resR₀ 1).hom r) :
   ∃ (M:Submodule k (CotangentSpace k A →ₗ[k] W₀)) (σU_M : M) (dM:ℕ)
     (mB:Module.Basis (Fin dM) k M) (rM:Matrix (Fin dM) (Fin dM) R₀)
     (πM : M →ₗ[k] Module.End k (CotangentSpace k A)) (rAct:Pt k R₀ →* Module.End k M),
     πM σU_M=LinearMap.id∧(∀ x q,cotangentProj k A (W₀.subtype (x.1 q)) = πM x q) ∧
     (∀ i j,Coalgebra.comul (R:=k) (rM i j)=∑ l : Fin dM,rM i l ⊗ₜ[k] rM l j) ∧
     (∀ i j,counitAlgHom k R₀ (rM i j)=(1:Matrix (Fin dM) (Fin dM) k) i j) ∧
     (∀ g₀ x,rAct g₀ x=∑ a : Fin dM,(∑ b : Fin dM,g₀.hom (rM a b)* mB.coord b x)• mB a) ∧
     (∀ (g:Pt k A) (x:M),(rAct (resR₀ g) x).1= gAct g x.1)∧(∀ (g:Pt k A) (x:M),
       πM (rAct (resR₀ g) x)=(conjCotangent g).comp ((πM x).comp (conjCotangent g⁻¹))):=by
 classical
 let sU : CotangentSpace k A →ₗ[k] W₀ :=
   { toFun:= fun x=>⟨σU x,hσU_in_W₀ x⟩
     map_add':= fun x y=>Subtype.ext (map_add σU x y)
     map_smul':= fun c x=>Subtype.ext (map_smul σU c x) }
 obtain ⟨M,hM_fin,hM_free,prM,σU_M,hσU_M,hprM,hM_fix,hM_inv⟩ :=
   q123 (W:=W₀) unipGrp hunip_norm hcCot_mul hcCot_one gAct hgAct_mul sU
     (fun u x=>Subtype.ext ((hgAct_val u.1 sU x).trans (hσU_equiv u _).symm))
 have : Module.Finite k M:=hM_fin
 have : Module.Free k M:=hM_free
 let dM:= finrank k M
 let mB : Module.Basis (Fin dM) k M:= finBasis k M
 obtain ⟨rM,rAct,hrM_comul,hrM_counit,hrAct_eq,hrAct_res⟩ :=
   q124 (V:=CotangentSpace k A →ₗ[k] W₀) unipGrp gAct hgAct_mul hgAct_one hlin_mat
     M prM hprM hM_fix hM_inv mB resR₀ hlift_R₀ hcomul_of_mul hcounit_R₀
 let πM : M →ₗ[k] Module.End k (CotangentSpace k A) :=
   { toFun:= fun x=>(cotangentProj k A).comp (W₀.subtype.comp x.1)
     map_add':= fun _ _=>rfl,map_smul':= fun _ _=>rfl }
 refine ⟨M,σU_M,dM,mB,rM,πM,rAct,LinearMap.ext fun x=>by
     change cotangentProj k A (σU_M.1 x).1=x;rw[hσU_M];exact hσU_sec x,fun _ _=>rfl,
   hrM_comul,hrM_counit,hrAct_eq,hrAct_res,fun g x=>LinearMap.ext fun q => ?_⟩
 change cotangentProj k A (W₀.subtype ((rAct (resR₀ g) x).1 q))=_
 rw[hrAct_res];exact congrArg (cotangentProj k A) (hgAct_val g x.1 q)
private lemma q126 (k A:Type u) [Field k] [IsAlgClosed k] [CharZero k]
   [CommRing A] [HopfAlgebra k A]
   {d m:ℕ} (blk:Fin d→Fin m) (hblk_surj:Surjective blk) (C Cinv:Matrix (Fin d) (Fin d) A)
   (hsepA:∀ a : A,(∀ g : A →ₐ[k] k,g a=0)→ a=0)
   (hcomul:∀ i j,Coalgebra.comul (R:=k) (C i j)=∑ l : Fin d,C i l ⊗ₜ[k] C l j)
   (hcounit:∀ i j,counitAlgHom k A (C i j)=(1:Matrix (Fin d) (Fin d) k) i j)
   (hCinv:∀ i j,Cinv i j=HopfAlgebra.antipode k (C i j))
   (hmulL:Cinv*C=1) (hmulR:C*Cinv=1)
   (hadj:adjoin k (Set.range fun p : Fin d × Fin d=>C p.1 p.2) = ⊤)
   (hgapC:HasGap blk 0 C) (hgapCinv:HasGap blk 0 Cinv)
   (hsimple:∀ (a:Fin m) (U:Submodule k ({i:Fin d // blk i= a}→ k)),
     (∀ g : A →ₐ[k] k,∀ v∈U,(fun i=>∑ j,g (C i.1 j.1)* v j)∈U)→U = ⊥ ∨ U = ⊤)
   (hpt_mul_C:∀ g h : Pt k A,C.map (g*h).hom=C.map g.hom*C.map h.hom)
   (hconj_C:∀ (g:Pt k A) (i j:Fin d),conjAction g.hom (C i j) =
       ∑ r : Fin d,∑ s : Fin d,(g⁻¹.hom (C i r)* g.hom (C s j))•C r s)
   (unipGrp:Subgroup (Pt k A)) (hunip_norm:unipGrp.Normal)
   (R₀:Subalgebra k A) (hR₀_ft:FiniteType k R₀)
   (π₀ : A →ₐ[k] R₀) (hπ₀_id : ∀ r : R₀,π₀ r.1=r)
   (hmem_R₀_pt:∀ a : A,a∈R₀↔∀ (g:Pt k A) (u:unipGrp),(g*u.1).hom a= g.hom a)
   (hR₀_anti:∀ r : R₀,HopfAlgebra.antipode k r.1∈R₀) (hR₀_comul:∀ r : R₀,
     Algebra.TensorProduct.map R₀.val R₀.val
       (Algebra.TensorProduct.map π₀ π₀ (Coalgebra.comul (R:=k) r.1))=Coalgebra.comul (R:=k) r.1)
   (hC_diag:∀ i j : Fin d,blk i=blk j→C i j∈R₀)
   (hCinv_diag:∀ i j : Fin d,blk i=blk j→Cinv i j∈R₀) (hresdata :
     let _ : HopfAlgebra k R₀:=q101 R₀ π₀ hπ₀_id hR₀_anti hR₀_comul
      ∃ resR₀ : Pt k A →* Pt k R₀,
       (∀ (g:Pt k A) (r:R₀),(resR₀ g).hom r= g.hom r.1)∧Surjective resR₀ ∧
       (∀ D : PtDer k R₀,
         (∀ (i j:Fin d) (h:blk i=blk j),D.toLinearMap ⟨C i j,hC_diag i j h⟩=0)→D=0))
   (hcot_fin:Module.Finite k (CotangentSpace k A)) (σU : CotangentSpace k A →ₗ[k] augSubmodule k A)
   (hσU_sec : ∀ x : CotangentSpace k A,cotangentProj k A (σU x)=x)
   (hσU_equiv : ∀ (u:unipGrp) (x:CotangentSpace k A),
     σU (conjCotangent u.1 x)=conjIdeal u.1 (σU x)) :
   ∃ σ : CotangentSpace k A →ₗ[k] augSubmodule k A,IsConjugationSplitting σ := by
 classical
 let instHopfR₀ : HopfAlgebra k R₀:=q101 R₀ π₀ hπ₀_id hR₀_anti hR₀_comul
 let ε : A →ₐ[k] k:=counitAlgHom k A
 obtain ⟨resR₀,hresR₀_apply,hresR₀_surj,hfaith_R₀⟩:=hresdata
 have : Module.Finite k (CotangentSpace k A):=hcot_fin
 let rC:= finrank k (CotangentSpace k A)
 let bCot : Module.Basis (Fin rC) k (CotangentSpace k A):= finBasis k _
 obtain ⟨W₀,hW₀_fin,hW₀_free,gAct,hσU_in_W₀,hcCot_mul,hcCot_one,hgAct_val,
   hgAct_mul,hgAct_one,hlin_mat⟩ :=
   q122 k A C Cinv hsepA hCinv hadj hconj_C bCot σU hσU_sec
 have : Module.Finite k W₀:=hW₀_fin
 have : Module.Free k W₀:=hW₀_free
 obtain ⟨M,σU_M,dM,mB,rM,πM,rAct,hπM_σU,hπM_app,hrM_comul,hrM_counit,hrAct_eq,
   hrAct_res,hπM_equiv⟩ :=
   @q125 k A R₀ _ _ _ _ _ _ instHopfR₀ unipGrp hunip_norm W₀ hW₀_fin hW₀_free
     hcot_fin hcCot_mul hcCot_one gAct hgAct_val hgAct_mul hgAct_one hlin_mat σU hσU_in_W₀
     hσU_sec hσU_equiv resR₀
     (fun a ha=>⟨⟨a,(hmem_R₀_pt a).mpr ha⟩,fun g=>hresR₀_apply g _⟩)
     (fun rM hm=>q115 hsepA R₀ π₀ hπ₀_id hR₀_anti hR₀_comul rM fun gh hh i j=>by
       have h0:=hm ⟨gh⟩ ⟨hh⟩ i j;simp only [hresR₀_apply] at h0;exact h0)
     (fun r=>(hresR₀_apply 1 r).symm)
 exact q111 k A blk hblk_surj C Cinv hcomul hcounit hmulL hmulR hgapC hgapCinv hsimple
   hpt_mul_C R₀ hR₀_ft π₀ hπ₀_id hR₀_anti hR₀_comul hC_diag hCinv_diag hcot_fin W₀
   hcCot_mul hcCot_one gAct (fun g f x=>congrArg Subtype.val (hgAct_val g f x))
   M σU_M dM mB rM πM hπM_σU
   ⟨resR₀,rAct,hresR₀_apply,hresR₀_surj,hfaith_R₀,hrM_comul,hrM_counit,
     hrAct_eq,hrAct_res,hπM_equiv⟩ hπM_app
private lemma q127 {k A:Type u} [Field k] [CharZero k]
   [CommRing A] [HopfAlgebra k A] {d:ℕ} (C:Matrix (Fin d) (Fin d) A)
   (hpt_mulL:∀ g : Pt k A,C.map g⁻¹.hom*C.map g.hom=1)
   (hconj_mat:∀ g : Pt k A,C.map (conjAction g.hom) =
     (C.map g⁻¹.hom).map (algebraMap k A)*C*(C.map g.hom).map (algebraMap k A))
   (K:ℕ) (g:Pt k A) (a b:Fin d) : conjAction g.hom (truncLog k K (C - 1) a b) =
     ((C.map g⁻¹.hom).map (algebraMap k A)*truncLog k K (C - 1) *
       (C.map g.hom).map (algebraMap k A)) a b:=by
 let P₁ : Matrix (Fin d) (Fin d) A:=(C.map g⁻¹.hom).map (algebraMap k A)
 let P₂ : Matrix (Fin d) (Fin d) A:=(C.map g.hom).map (algebraMap k A)
 have hP12 : P₁*P₂=1:=by
   ext r s;simp only [P₁,P₂,Matrix.mul_apply,Matrix.map_apply,← map_mul,← map_sum]
   rw[show (∑ x,g⁻¹.hom (C r x)* g.hom (C x s))=(C.map g⁻¹.hom*C.map g.hom) r s by
     simp[Matrix.mul_apply],hpt_mulL g,Matrix.one_apply]
   by_cases h : r=s <;> simp[Matrix.one_apply,h]
 have hsub : (C - 1).map (conjAction g.hom)=P₁*(C - 1)*P₂:=by
   have h1 : (1:Matrix (Fin d) (Fin d) A).map (conjAction g.hom)=1:=by
     ext r s;simp only [Matrix.map_apply,Matrix.one_apply];split_ifs <;> simp
   have hcm : (C - 1).map (conjAction g.hom)=C.map (conjAction g.hom) - 1:=by
     ext r s;rw[Matrix.map_apply,Matrix.sub_apply,map_sub,Matrix.sub_apply,
       Matrix.map_apply];congr 1;by_cases h : r=s <;> simp[Matrix.one_apply,h]
   rw[hcm,hconj_mat g];change P₁*C*P₂ - 1=_
   rw[Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hP12]
 have hpow : ∀ n : ℕ,((C - 1) ^ (n+1)).map (conjAction g.hom)=P₁*(C - 1) ^ (n+1)*P₂:=by
   intro n;induction n with
   | zero=>simpa using hsub
   | succ n ih =>
     have hmul : ∀ X Y : Matrix (Fin d) (Fin d) A,
         (X*Y).map (conjAction g.hom)=X.map (conjAction g.hom)*Y.map (conjAction g.hom) :=
       fun X Y=>by ext r s;simp[Matrix.mul_apply]
     rw[pow_succ,hmul,ih,hsub]
     calc (P₁*(C - 1) ^ (n+1)*P₂)*(P₁*(C - 1)*P₂)
         = P₁*(C - 1) ^ (n+1)*(P₂*P₁)*(C - 1)*P₂:=by simp only [Matrix.mul_assoc]
       _=P₁*((C - 1) ^ (n+1)*(C - 1))*P₂:=by
           have hP21 : P₂*P₁=1:= mul_eq_one_comm.mpr hP12
           simp only [hP21,Matrix.mul_one,Matrix.mul_assoc]
       _=P₁*(C - 1) ^ (n+2)*P₂:=by rw[← pow_succ]
 unfold truncLog
 rw[Matrix.sum_apply,map_sum,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
 refine sum_congr rfl fun n _ => ?_
 simp only [Matrix.smul_apply,map_smul,Matrix.mul_smul,Matrix.smul_mul]
 exact congrArg (_ • ·) (congrFun (congrFun (hpow n) a) b)
private lemma q128 {k A:Type u} [Field k] [CharZero k]
   [CommRing A] [Algebra k A] {d:ℕ} (C:Matrix (Fin d) (Fin d) A) (I:Ideal A)
   (K:ℕ) (LK:Matrix (Fin d) (Fin d) A) (matLie:Submodule k (Matrix (Fin d) (Fin d) k))
   (hmatLie_mem:∀ X,X∈ matLie ↔
     ∀ P∈RingHom.ker (MvPolynomial.aeval (fun p:Fin d × Fin d=>C p.1 p.2)).toRingHom,
       dAtOne P X=0)
   (hrel:∀ P∈RingHom.ker (MvPolynomial.aeval (fun p:Fin d × Fin d=>C p.1 p.2)).toRingHom,
     ∑ p : Fin d × Fin d,(dAtOne P (Matrix.single p.1 p.2 (1:k)))•LK p.1 p.2∈I ^ K)
   (prLie:Matrix (Fin d) (Fin d) k →ₗ[k] matLie)
   (hprLie:∀ (X:Matrix (Fin d) (Fin d) k) (h:X∈ matLie),prLie X=⟨X,h⟩) (i j:Fin d) :
   LK i j - ∑ p : Fin d × Fin d,((prLie (Matrix.single p.1 p.2 (1:k))).1 i j)•LK p.1 p.2 ∈
     I ^ K:=by
 let IC : Ideal (MvPolynomial (Fin d × Fin d) k):=RingHom.ker (MvPolynomial.aeval (R:=k) (fun p:Fin d × Fin d=>C p.1 p.2)).toRingHom
 let ξ : Module.Dual k (Matrix (Fin d) (Fin d) k) :=
   { toFun:= fun X=>X i j - (prLie X).1 i j
     map_add':= fun X Y=>by
       rw[map_add];change (X i j+Y i j) - ((prLie X).1 i j+(prLie Y).1 i j)=_;ring
     map_smul':= fun c X=>by
       simp only [Matrix.smul_apply,map_smul,val_smul,smul_eq_mul,
         RingHom.id_apply,mul_sub] }
 have hξ : ξ ∈ Submodule.span k (Set.range fun P : IC=>dAtOne P.1) :=
   q62 _ ξ fun X hX=>by
     have hm : X∈ matLie:=(hmatLie_mem X).mpr fun P hP=>hX ⟨P,hP⟩
     change X i j - (prLie X).1 i j=0;rw[hprLie X hm,sub_self]
 have hpair : ∀ η ∈ Submodule.span k (Set.range fun P : IC=>dAtOne P.1),
     ∑ p : Fin d × Fin d,η (Matrix.single p.1 p.2 (1:k))•LK p.1 p.2∈I ^ K:= fun η hη =>
   span_induction (fun _ ⟨P,hP⟩=>hP ▸ hrel P.1 P.2)
     (by simp only [LinearMap.zero_apply,zero_smul,Finset.sum_const_zero];exact (I ^ K).zero_mem)
     (fun _ _ _ _ ha hb=>by
       simp only [LinearMap.add_apply,add_smul,sum_add_distrib];exact add_mem ha hb)
     (fun c _ _ ha=>by
       simp only [LinearMap.smul_apply,smul_eq_mul,mul_smul,← smul_sum]
       rw[smul_def];exact Ideal.mul_mem_left _ _ ha) hη
 have h0:=hpair ξ hξ
 have heq : ∑ p : Fin d × Fin d,ξ (Matrix.single p.1 p.2 (1:k))•LK p.1 p.2 =
     LK i j - ∑ p : Fin d × Fin d,((prLie (Matrix.single p.1 p.2 (1:k))).1 i j)•LK p.1 p.2:=by
   simp only [ξ,LinearMap.coe_mk,AddHom.coe_mk,sub_smul,sum_sub_distrib]
   congr 1
   rw[sum_eq_single (i,j) (fun p _ hp=>by
       rw[Matrix.single_apply,if_neg (fun h=>hp (Prod.ext h.1 h.2)),zero_smul])
     (fun h=>absurd (mem_univ (i,j)) h),
     Matrix.single_apply,if_pos ⟨rfl,rfl⟩,one_smul]
 rwa[heq] at h0
private lemma q129 {k A:Type u} [Field k] [CommRing A] [Algebra k A]
   {d:ℕ} (M₁ M₂:Matrix (Fin d) (Fin d) k) (h21:M₂*M₁=1) (L L':Matrix (Fin d) (Fin d) A)
   (hL':∀ a b,L' a b=(M₁.map (algebraMap k A)*L*M₂.map (algebraMap k A)) a b) (i j:Fin d) :
   ∑ r : Fin d,∑ l : Fin d,(M₂ i r*M₁ l j)•L' r l=L i j:=by
 let P₁:=M₁.map (algebraMap k A);let P₂:=M₂.map (algebraMap k A)
 have hP21 : P₂*P₁=1:=by
   ext x y;simp only [P₁,P₂,Matrix.mul_apply,Matrix.map_apply,← map_mul,← map_sum]
   rw[show (∑ z,M₂ x z*M₁ z y)=(M₂*M₁) x y from rfl,h21]
   by_cases h : x=y <;> simp[Matrix.one_apply,h]
 have hmat : P₂*L'*P₁=L:=by
   rw[show L'=P₁*L*P₂ from Matrix.ext hL']
   calc P₂*(P₁*L*P₂)*P₁=(P₂*P₁)*L*(P₂*P₁):=by simp only [Matrix.mul_assoc]
     _=L:=by rw[hP21,Matrix.one_mul,Matrix.mul_one]
 rw[← congrFun (congrFun hmat i) j]
 simp only [P₁,P₂,Matrix.mul_apply,Matrix.map_apply,sum_mul,smul_def,map_mul]
 rw[sum_comm]
 exact sum_congr rfl fun r _=>sum_congr rfl fun l _=>by ring
private lemma q130 {k A:Type u} [Field k] [CharZero k]
   [CommRing A] [HopfAlgebra k A] {d:ℕ} (C:Matrix (Fin d) (Fin d) A)
   (hcomul:∀ i j,Coalgebra.comul (R:=k) (C i j)=∑ l : Fin d,C i l ⊗ₜ[k] C l j)
   (hcounit:∀ i j,counitAlgHom k A (C i j)=(1:Matrix (Fin d) (Fin d) k) i j)
   (I:Ideal A) (hC1_pow_I:∀ (r:ℕ) (i j:Fin d),((C - 1) ^ r) i j∈I ^ r)
   (K:ℕ) (hK2:2≤K) (P:MvPolynomial (Fin d × Fin d) k)
   (hP:MvPolynomial.aeval (fun p:Fin d × Fin d=>C p.1 p.2) P=0) :
   ∑ p : Fin d × Fin d,dAtOneCoeff P p•(truncLog k K (C - 1)) p.1 p.2∈I ^ K:=by
 let LK:=truncLog k K (C - 1)
 let evC : MvPolynomial (Fin d × Fin d) k →ₐ[k] A :=
   MvPolynomial.aeval (fun p:Fin d × Fin d=>C p.1 p.2)
 let Q:=A ⧸ (I ^ K)
 let πK : A →ₐ[k] Q:= mkₐ k (I ^ K)
 let XQ : Matrix (Fin d) (Fin d) Q:=(C - 1).map πK
 have hXQ_pow : ∀ n : ℕ,XQ ^ n=((C - 1) ^ n).map πK:= fun n=>by
   induction n with
   | zero=>ext a b;simp[Matrix.one_apply,apply_ite πK]
   | succ n ihn=>rw[pow_succ,pow_succ,ihn];ext a b;simp[XQ,Matrix.mul_apply]
 have hXQ_nil : XQ ^ K=0:=by
   rw[hXQ_pow];ext a b
   exact (eq_zero_iff_mem).mpr (hC1_pow_I K a b)
 let YQ : Matrix (Fin d) (Fin d) Q:=truncLog k K XQ
 have hYQ_eq : YQ=LK.map πK:=by
   ext a b;simp only [YQ,LK,truncLog,Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,
     map_sum,map_smul,hXQ_pow]
 have hYQ_nil : YQ ^ K=0:=q52 K hXQ_nil
 have hexpYQ : truncExp k K YQ=C.map πK:=by
   rw[q53 (by omega) hXQ_nil]
   ext a b;simp[XQ,Matrix.one_apply,apply_ite πK]
 let q : Polynomial Q:=MvPolynomial.aeval (fun p:Fin d × Fin d =>
   (truncExp k K ((Polynomial.X : Polynomial Q)•YQ.map Polynomial.C)) p.1 p.2) P
 have hq_ev : ∀ r : ℕ,q.eval (algebraMap k Q (r:k))=0:= fun r=>by
   let evr : Polynomial Q →ₐ[Q] Q:=Polynomial.aeval (algebraMap k Q (r:k))
   let evrk : Polynomial Q →ₐ[k] Q :=
     { toRingHom:=evr.toRingHom
       commutes':= fun c=>by
         change evr (Polynomial.C (algebraMap k Q c))= algebraMap k Q c;simp[evr] }
   change evrk q=0
   have hcomp : evrk.comp (MvPolynomial.aeval (fun p:Fin d × Fin d =>
       (truncExp k K ((Polynomial.X : Polynomial Q)•YQ.map Polynomial.C)) p.1 p.2)) =
       (πK.comp (convPow r)).comp evC:=by
     apply algHom_ext;intro p
     simp only [AlgHom.comp_apply,aeval_X,evC]
     have hpow : ∀ n : ℕ,
         (((Polynomial.X : Polynomial Q)•YQ.map Polynomial.C) ^ n).map evrk =
           ((r:k)•YQ) ^ n:= fun n=>by
       induction n with
       | zero=>ext a b;simp[Matrix.one_apply,apply_ite evrk]
       | succ n ihn =>
         rw[pow_succ,pow_succ,← ihn];ext a b
         simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.smul_apply,map_sum,map_mul,
           smul_eq_mul]
         refine sum_congr rfl fun l _=>congrArg (_ * ·) ?_
         change evr Polynomial.X*evr (Polynomial.C (YQ l b))=(r:k)•YQ l b
         simp[evr,smul_def]
     have htr : evrk ((truncExp k K
         ((Polynomial.X : Polynomial Q)•YQ.map Polynomial.C)) p.1 p.2) =
         (truncExp k K ((r:k)•YQ)) p.1 p.2:=by
       simp only [truncExp,Matrix.sum_apply,Matrix.smul_apply,map_sum,map_smul]
       exact sum_congr rfl fun n _ =>
         congrArg (_ • ·) (congrFun (congrFun (hpow n) p.1) p.2)
     have hcr : ∀ n : ℕ,(C.map πK) ^ n=(C ^ n).map πK:= fun n=>by
       induction n with
       | zero=>ext a b;simp[Matrix.one_apply,apply_ite πK]
       | succ n ihn =>
         rw[pow_succ,pow_succ,ihn];ext a b
         simp only [Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul]
     rw[htr,q50 (by omega) hYQ_nil r,hexpYQ,hcr r,
       ← q100 hcomul hcounit r,Matrix.map_apply,Matrix.map_apply]
   exact (congrArg (fun F=>F P) hcomp).trans (by
     change πK ((convPow r) (evC P))=0;rw[show evC P=0 from hP,map_zero,map_zero])
 have hq0 : q=0:=q54 (k:=k) hq_ev
 have hc1:=q82 (k:=k) (R:=Q) hK2 YQ (truncExp k K) (fun _=>rfl) P
 change q.coeff 1=∑ p,dAtOneCoeff P p•YQ p.1 p.2 at hc1
 rw[hq0,coeff_zero,hYQ_eq] at hc1
 have hπ0 : πK (∑ p,dAtOneCoeff P p•LK p.1 p.2)=0:=by
   rw[map_sum];simp only [map_smul];exact hc1.symm
 exact (eq_zero_iff_mem).mp hπ0
private lemma q131 {k A:Type u} [Field k] [CommRing A] [Algebra k A]
   (R₀:Subalgebra k A) (F₀:Submodule R₀ A) (I:Ideal A)
   (hF:∀ w : F₀,w.1∈I) (m₀:Ideal R₀) (hm:∀ r∈ m₀,r.1∈I) {rC:ℕ}
   {δ : Fin rC→F₀} (hδ : δ ∈ m₀•(⊤ : Submodule R₀ (Fin rC→F₀))) (a:Fin rC) :
   (δ a).1∈I ^ 2 :=
 smul_induction_on (p:= fun z : F₀=>z.1∈I ^ 2)
   (q102 m₀ (LinearMap.proj (R:=R₀) (φ := fun _ : Fin rC=>F₀) a) hδ)
   (fun r hr w _=>by change r.1*w.1∈I ^ 2;rw[pow_two];exact mul_mem_mul (hm r hr) (hF w))
   (fun _ _ h₁ h₂=>add_mem h₁ h₂)
private lemma q132 {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M]
   {ι₁ : Type u} {ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (m₀:Ideal R)
   (Θ : (ι₂→M) →ₗ[R] (ι₁ → ι₂→M)) (c₀:ℕ)
   (hc₀:∀ n≥c₀,m₀ ^ n•(⊤ : Submodule R (ι₁ → ι₂→M)) ⊓ LinearMap.range Θ =
     m₀ ^ (n - c₀)•(m₀ ^ c₀ • ⊤ ⊓ LinearMap.range Θ))
   (σK : ι₂→M) (hcell:∀ s a,Θ σK s a∈(m₀ ^ (c₀+1))•(⊤ : Submodule R M)) :
   ∃ δ ∈ m₀•(⊤ : Submodule R (ι₂→M)),Θ δ = Θ σK:=by
 classical
 have h1 : Θ σK∈(m₀ ^ (c₀+1)•(⊤ : Submodule R (ι₁ → ι₂→M))) ⊓ LinearMap.range Θ :=
   ⟨q103 (m₀ ^ (c₀+1)) fun s =>
     q103 (m₀ ^ (c₀+1)) (hcell s),⟨σK,rfl⟩⟩
 rw[hc₀ (c₀+1) (le_succ c₀),Nat.add_sub_cancel_left,pow_one] at h1
 exact smul_induction_on (smul_mono le_rfl inf_le_right h1)
   (fun r hr _ ⟨η,hη⟩=>⟨r • η,smul_mem_smul hr mem_top,
     (Θ.map_smul r η).trans (congrArg (r • ·) hη)⟩)
   (fun _ _ ⟨δ₁,h₁,e₁⟩ ⟨δ₂,h₂,e₂⟩=>⟨δ₁ + δ₂,add_mem h₁ h₂,by rw[map_add,e₁,e₂]⟩)
private lemma q133 {k A:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   (R₀:Subalgebra k A) (F₀:Submodule R₀ A)
   (hF₀_le:∀ w : F₀,w.1∈ augmentationIdeal k A) (m₀:Ideal R₀)
   (hm₀_le:∀ r∈ m₀,r.1∈ augmentationIdeal k A) {rC:ℕ}
   (bCot:Module.Basis (Fin rC) k (CotangentSpace k A))
   (toLinF₀:(Fin rC→F₀)→ CotangentSpace k A →ₗ[k] F₀)
   (htoLinF₀_eq:∀ (σ : Fin rC→F₀) (x:CotangentSpace k A),
     toLinF₀ σ x=∑ b : Fin rC,(algebraMap k R₀ (bCot.coord b x)) • σ b)
   (unipGrp:Subgroup (Pt k A)) (conjF₀:unipGrp→F₀ →ₗ[R₀] F₀)
   (hconjF₀_val:∀ (u:unipGrp) (w:F₀),(conjF₀ u w).1=conjAction u.1.hom w.1)
   (uAct:unipGrp→(Fin rC→F₀) →ₗ[R₀] (Fin rC→F₀))
   (huAct_val:∀ (u:unipGrp) (σ : Fin rC→F₀) (a:Fin rC),
     uAct u σ a=conjF₀ u (toLinF₀ σ (conjCotangent u.1⁻¹ (bCot a)))) (uSet:Finset unipGrp)
   (huSet:∀ σ : Fin rC→F₀,(∀ u∈uSet,uAct u σ = σ)→∀ u : unipGrp,uAct u σ = σ)
   (Θ : (Fin rC→F₀) →ₗ[R₀] (uSet→Fin rC→F₀))
   (hΘ_apply : ∀ (σ : Fin rC→F₀) (s:uSet),Θ σ s=uAct s.1 σ - σ) (c₀:ℕ) (hc₀:∀ n≥c₀,
     m₀ ^ n•(⊤ : Submodule R₀ (uSet→Fin rC→F₀)) ⊓ LinearMap.range Θ =
       m₀ ^ (n - c₀)•(m₀ ^ c₀ • ⊤ ⊓ LinearMap.range Θ)) (σK : Fin rC→F₀)
   (hσK_sec : ∀ x : CotangentSpace k A,cotangentProj k A ⟨(toLinF₀ σK x).1,hF₀_le (toLinF₀ σK x)⟩=x)
   (hΘ_cell : ∀ (s:uSet) (a:Fin rC),Θ σK s a∈(m₀ ^ (c₀+1))•(⊤ : Submodule R₀ F₀)) :
   ∃ σU : CotangentSpace k A →ₗ[k] augSubmodule k A,
     (∀ x : CotangentSpace k A,cotangentProj k A (σU x)=x) ∧
     (∀ (u:unipGrp) (x:CotangentSpace k A),conjIdeal u.1 (σU (conjCotangent u.1⁻¹ x)) = σU x):=by
 classical
 let E:=Fin rC→F₀
 let I:= augmentationIdeal k A
 obtain ⟨δE,hδE_mem,hΘ_δE⟩:=q132 m₀ Θ c₀ hc₀ σK hΘ_cell
 let σU_E : E := σK - δE
 have hσU_inv : ∀ u : unipGrp,uAct u σU_E = σU_E :=
   huSet σU_E fun u hu=>by
     have h0 : Θ (σK - δE) ⟨u,hu⟩=0:=by rw[map_sub,hΘ_δE,sub_self];rfl
     rw[hΘ_apply] at h0;exact sub_eq_zero.mp h0
 have hδE_sq : ∀ a : Fin rC,(δE a).1∈I ^ 2 :=
   q131 R₀ F₀ I hF₀_le m₀ hm₀_le hδE_mem
 have hlin_b : ∀ a : Fin rC,toLinF₀ σU_E (bCot a) = σU_E a:= fun a=>by
   rw[htoLinF₀_eq,sum_eq_single a
     (fun b _ hb=>by rw[coord_apply,repr_self,
       single_eq_of_ne hb,map_zero,zero_smul])
     (fun h=>absurd (mem_univ a) h),
     coord_apply,repr_self,single_eq_same,map_one,one_smul]
 let σU : CotangentSpace k A →ₗ[k] augSubmodule k A :=
   { toFun:= fun x=>⟨(toLinF₀ σU_E x).1,hF₀_le (toLinF₀ σU_E x)⟩
     map_add':= fun x y=>Subtype.ext (by rw[map_add];rfl)
     map_smul':= fun c x=>Subtype.ext (by rw[map_smul];rfl) }
 refine ⟨σU,fun x => ?_,fun u => ?_⟩
 · have hdiff : (toLinF₀ σK x - toLinF₀ σU_E x).1∈I ^ 2:=by
     have he : toLinF₀ σK x - toLinF₀ σU_E x=toLinF₀ δE x:=by
       rw[htoLinF₀_eq,htoLinF₀_eq,htoLinF₀_eq,← sum_sub_distrib]
       refine sum_congr rfl fun b _ => ?_
       change _ - (algebraMap k R₀ (bCot.coord b x))•(σK b - δE b)=_
       rw[smul_sub,sub_sub_cancel]
     rw[he,htoLinF₀_eq,coe_finsetSum]
     exact Submodule.sum_mem _ fun b _=>(I ^ 2).mul_mem_left _ (hδE_sq b)
   have h0 : cotangentProj k A ⟨(toLinF₀ σK x).1,hF₀_le (toLinF₀ σK x)⟩ -
       cotangentProj k A (σU x)=0:=by
     rw[← map_sub];exact (Submodule.Quotient.mk_eq_zero (augSqSubmodule k A)).mpr hdiff
   rw[← sub_eq_zero.mp h0];exact hσK_sec x
 · suffices hb : ∀ a : Fin rC,
       conjIdeal u.1 (σU (conjCotangent u.1⁻¹ (bCot a))) = σU (bCot a) by
     intro x;conv_lhs=>rw[← bCot.sum_repr x]
     conv_rhs=>rw[← bCot.sum_repr x]
     simp only [map_sum,map_smul,hb]
   intro a;apply Subtype.ext
   have h1:=congrArg Subtype.val (congrFun (hσU_inv u) a)
   rw[huAct_val,hconjF₀_val] at h1
   exact h1.trans (congrArg Subtype.val (hlin_b a).symm)
private lemma q134 {k A:Type u} [Field k] [CommRing A] [Algebra k A]
   {d:ℕ} (φ : A →ₐ[k] A) (P Q:Matrix (Fin d) (Fin d) k) (hQP:Q*P=1)
   (LK MK:Matrix (Fin d) (Fin d) A)
   (hLKc:∀ a b,φ (LK a b)=(P.map (algebraMap k A)*LK*Q.map (algebraMap k A)) a b)
   (z:A) {i j:Fin d} (hz:z=∑ r : Fin d,∑ l : Fin d,(Q i r*P l j)•MK r l) :
   φ z - MK i j=(LK - MK) i j - ∑ r : Fin d,∑ l : Fin d,(Q i r*P l j) • φ ((LK - MK) r l):=by
 have hLK_inv : ∑ r : Fin d,∑ l : Fin d,(Q i r*P l j) • φ (LK r l)=LK i j :=
   q129 P Q hQP LK (LK.map φ) hLKc i j
 have hmap : φ z=∑ r : Fin d,∑ l : Fin d,(Q i r*P l j) • φ (MK r l):=by
   rw[hz,map_sum];refine sum_congr rfl fun r _ => ?_
   rw[map_sum];exact sum_congr rfl fun l _=>map_smul _ _ _
 have hsplit : ∑ r : Fin d,∑ l : Fin d,(Q i r*P l j) • φ (MK r l) =
     LK i j - ∑ r : Fin d,∑ l : Fin d,(Q i r*P l j) • φ ((LK - MK) r l):=by
   rw[← hLK_inv,← sum_sub_distrib];refine sum_congr rfl fun r _ => ?_
   rw[← sum_sub_distrib];refine sum_congr rfl fun l _ => ?_
   rw[← smul_sub,← map_sub,Matrix.sub_apply,sub_sub_cancel]
 rw[hmap,hsplit,Matrix.sub_apply];abel
private lemma q135 {k A:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   (R₀:Subalgebra k A) (F₀:Submodule R₀ A) (hF₀_le:∀ w : F₀,w.1∈ augmentationIdeal k A)
   {d:ℕ} (C LK MK:Matrix (Fin d) (Fin d) A) (K:ℕ) (hK2:2≤K)
   (hLK_mod_sq:∀ i j,LK i j - (projAug k A (C i j)).1∈(augmentationIdeal k A) ^ 2)
   (hRK_IK:∀ i j,(LK - MK) i j∈(augmentationIdeal k A) ^ K)
   (cotC:Fin d × Fin d→ CotangentSpace k A)
   (hcotC:∀ p,cotC p=cotangentProj k A (projAug k A (C p.1 p.2)))
   (hcot_span:Submodule.span k (Set.range cotC) = ⊤) (σK_fun : CotangentSpace k A →ₗ[k] F₀)
   (hσK_cotC : ∀ i j,(σK_fun (cotC (i,j))).1=MK i j) (x:CotangentSpace k A) :
   cotangentProj k A ⟨(σK_fun x).1,hF₀_le (σK_fun x)⟩=x:=by
 let prF₀ : F₀ →ₗ[k] CotangentSpace k A :=
   { toFun:= fun w=>cotangentProj k A ⟨w.1,hF₀_le w⟩
     map_add':= fun _ _=>by rw[← map_add];rfl
     map_smul':= fun c w=>by
       rw[RingHom.id_apply,← map_smul];apply congrArg (cotangentProj k A);apply Subtype.ext
       have hsc : (c•w : F₀)=(algebraMap k R₀ c)•w :=
         (IsScalarTower.algebraMap_smul R₀ c w).symm
       change (c•w : F₀).1=c•w.1
       rw[hsc,val_smul,smul_def,smul_def,
         ← algebraMap_apply k R₀ A] }
 have hgen : ∀ p : Fin d × Fin d,(prF₀.comp σK_fun) (cotC p)=cotC p:= fun ⟨i,j⟩=>by
   apply sub_eq_zero.mp;rw[LinearMap.comp_apply]
   change cotangentProj k A ⟨(σK_fun (cotC (i,j))).1,hF₀_le _⟩ - cotC (i,j)=0
   rw[hcotC (i,j),← map_sub]
   refine (Submodule.Quotient.mk_eq_zero (augSqSubmodule k A)).mpr ?_
   change (σK_fun _).1 - (projAug k A (C i j)).1∈(augmentationIdeal k A) ^ 2
   rw[← hcotC (i,j),hσK_cotC i j,show MK i j - (projAug k A (C i j)).1 =
     (LK i j - (projAug k A (C i j)).1) - (LK - MK) i j by rw[Matrix.sub_apply];abel]
   exact sub_mem (hLK_mod_sq i j) (pow_le_pow_right hK2 (hRK_IK i j))
 let fsec:=prF₀.comp σK_fun
 have hx : x∈Submodule.span k (Set.range cotC):=hcot_span.symm ▸ mem_top
 exact span_induction (p:= fun y _=>fsec y=y)
   (fun _ h=>by rcases h with ⟨p,rfl⟩;exact hgen p)
   (map_zero fsec) (fun _ _ _ _ ha hb=>by rw[map_add fsec,ha,hb])
   (fun c _ _ ha=>by rw[map_smul fsec,ha]) hx
private lemma q136 {k A:Type u} [Field k] [CharZero k]
   [CommRing A] [HopfAlgebra k A] {d:ℕ} (C:Matrix (Fin d) (Fin d) A)
   (hcomul:∀ i j,Coalgebra.comul (R:=k) (C i j)=∑ l : Fin d,C i l ⊗ₜ[k] C l j)
   (hcounit:∀ i j,counitAlgHom k A (C i j)=(1:Matrix (Fin d) (Fin d) k) i j)
   (matLie:Submodule k (Matrix (Fin d) (Fin d) k)) (hmatLie_mem:∀ X,X∈ matLie ↔
     ∀ P∈RingHom.ker (MvPolynomial.aeval (fun p:Fin d × Fin d=>C p.1 p.2)).toRingHom,
       dAtOne P X=0) (R₀:Subalgebra k A) (F₀:Submodule R₀ A) (K:ℕ) (hK2:2≤K)
   (hLK_F₀_in:∀ i j,(truncLog k K (C - 1)) i j∈ augmentationIdeal k A →
     (truncLog k K (C - 1)) i j∈F₀) : let I:= augmentationIdeal k A; let LK:=truncLog k K (C - 1)
   ∃ (prLie:Matrix (Fin d) (Fin d) k →ₗ[k] matLie) (MK:Matrix (Fin d) (Fin d) A),
     (∀ i j,LK i j∈F₀)∧(∀ i j,MK i j=∑ p : Fin d × Fin d,
       ((prLie (Matrix.single p.1 p.2 (1:k))).1 i j)•LK p.1 p.2) ∧
     (∀ i j,LK i j - (projAug k A (C i j)).1∈I ^ 2)∧(∀ i j,MK i j∈F₀) ∧
     (∀ i j,(LK - MK) i j∈F₀)∧(∀ i j,(LK - MK) i j∈I ^ K):=by
 classical
 intro I LK
 let ε : A →ₐ[k] k:=counitAlgHom k A
 have hC1_I : ∀ i j,(C - 1) i j∈I:= fun i j=>by
   change ε ((C - 1) i j)=0
   rw[Matrix.sub_apply,map_sub,hcounit,Matrix.one_apply,Matrix.one_apply]
   by_cases h : i=j <;> simp[h]
 have hC1_pow_I : ∀ (r:ℕ) (i j:Fin d),((C - 1) ^ r) i j∈I ^ r:= fun r=>by
   induction r with
   | zero=>intro i j;simp[pow_zero]
   | succ r ihr =>
     intro i j;rw[pow_succ,pow_succ,Matrix.mul_apply]
     exact Submodule.sum_mem _ fun l _=>mul_mem_mul (ihr i l) (hC1_I l j)
 have hLK_F₀ : ∀ i j,LK i j∈F₀:= fun i j=>hLK_F₀_in i j (by
   dsimp only [LK,truncLog];rw[Matrix.sum_apply]
   refine Submodule.sum_mem _ fun r _ => ?_
   rw[Matrix.smul_apply,smul_def]
   exact I.mul_mem_left _ (pow_le_self (succ_ne_zero r) (hC1_pow_I (r+1) i j)))
 have hLK_mod_sq : ∀ i j,LK i j - (projAug k A (C i j)).1∈I ^ 2:= fun i j=>by
   have hpr : (projAug k A (C i j)).1=(C - 1) i j:=by
     change C i j - algebraMap k A (ε (C i j))=C i j - (1:Matrix (Fin d) (Fin d) A) i j
     rw[hcounit,Matrix.one_apply,Matrix.one_apply];split_ifs <;> simp
   rw[hpr,show LK=(C - 1)+∑ r∈Finset.range (K - 2),
       ((-1 : k) ^ (r+1)*(((r+2 : ℕ) : k)⁻¹))•(C - 1) ^ (r+2) by
     dsimp only [LK,truncLog];rw[show K - 1=(K - 2)+1 by omega,sum_range_succ']
     simp only [pow_zero,Nat.zero_add,cast_one,inv_one,mul_one,pow_one,one_smul,
       add_comm _ (C - 1)],
     Matrix.add_apply,add_sub_cancel_left,Matrix.sum_apply]
   refine Submodule.sum_mem _ fun r _ => ?_
   rw[Matrix.smul_apply,smul_def]
   exact (I ^ 2).mul_mem_left _ (pow_le_pow_right (by omega) (hC1_pow_I (r+2) i j))
 obtain ⟨prLie,hprLie⟩:= matLie.subtype.exists_leftInverse_of_injective matLie.ker_subtype
 let MK : Matrix (Fin d) (Fin d) A:= fun i j =>
   ∑ p : Fin d × Fin d,((prLie (Matrix.single p.1 p.2 (1:k))).1 i j)•LK p.1 p.2
 have hMK_F₀ : ∀ i j,MK i j∈F₀:= fun i j=>Submodule.sum_mem F₀ fun p _=>by
   rw[smul_def];exact Submodule.smul_mem F₀ (algebraMap k R₀ _) (hLK_F₀ p.1 p.2)
 refine ⟨prLie,MK,hLK_F₀,fun _ _=>rfl,hLK_mod_sq,hMK_F₀,
   fun i j=>sub_mem (hLK_F₀ i j) (hMK_F₀ i j),
   q128 C I K LK matLie hmatLie_mem (fun P hP => ?_) prLie
     (fun X h=>congr_fun hprLie ⟨X,h⟩)⟩
 have h0:=q130 C hcomul hcounit I hC1_pow_I K hK2 P hP
 have heq : ∀ p : Fin d × Fin d,dAtOne P (Matrix.single p.1 p.2 (1:k))=dAtOneCoeff P p :=
   fun p=>by
     simp only [dAtOne,LinearMap.coe_mk,AddHom.coe_mk]
     rw[sum_eq_single p (fun q _ hq=>by
         rw[Matrix.single_apply,if_neg (fun h=>hq (Prod.ext h.1.symm h.2.symm)),mul_zero])
       (fun h=>absurd (mem_univ p) h),Matrix.single_apply,if_pos ⟨rfl,rfl⟩,mul_one]
 simpa only [heq] using h0
private lemma q137 {k A:Type u} [Field k] [CommRing A] [Algebra k A]
   (R₀:Subalgebra k A) (F₀:Submodule R₀ A) {d rL:ℕ}
   (MK:Matrix (Fin d) (Fin d) A) (eL:Fin rL→Matrix (Fin d) (Fin d) k)
   (αK : Fin rL→F₀) (hMK:∀ i j,MK i j=∑ t : Fin rL,eL t i j•(αK t).1)
   (ev:Fin rL→ k) (P Q:Matrix (Fin d) (Fin d) k) (i j:Fin d)
   (hcc:∀ t,ev t=∑ r : Fin d,∑ l : Fin d,Q i r*P l j*eL t r l) :
   (∑ t : Fin rL,(algebraMap k R₀ (ev t)) • αK t).1 =
     ∑ r : Fin d,∑ l : Fin d,(Q i r*P l j)•MK r l:=by
 rw[coe_finsetSum];simp_rw[hMK,smul_sum]
 refine (sum_congr rfl fun t _ => ?_).trans
   (sum_comm.trans (sum_congr rfl fun _ _=>sum_comm))
 rw[val_smul,smul_def,← algebraMap_apply k R₀ A,
   ← smul_def,hcc t,sum_smul]
 exact sum_congr rfl fun r _ =>
   sum_smul.trans (sum_congr rfl fun l _=>(smul_smul _ _ _).symm)
private lemma q138 {k A:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   (R₀:Subalgebra k A) (F₀:Submodule R₀ A) (J:Ideal R₀) {d rC:ℕ}
   (bCot:Module.Basis (Fin rC) k (CotangentSpace k A)) (cotC:Fin d × Fin d→ CotangentSpace k A)
   (γCot : Fin rC→Fin d × Fin d→ k) (hγ : ∀ a,bCot a=∑ p,γCot a p•cotC p)
   (unipGrp:Subgroup (Pt k A)) (conjF₀:unipGrp→F₀ →ₗ[R₀] F₀)
   (σK_fun : CotangentSpace k A →ₗ[k] F₀) (hpair:∀ (u:unipGrp) (i j:Fin d),
     conjF₀ u (σK_fun (conjCotangent u.1⁻¹ (cotC (i,j)))) - σK_fun (cotC (i,j)) ∈
       J•(⊤ : Submodule R₀ F₀)) (u:unipGrp) (a:Fin rC) :
   conjF₀ u (σK_fun (conjCotangent u.1⁻¹ (bCot a))) - σK_fun (bCot a)∈J•(⊤ : Submodule R₀ F₀):=by
 have hsc : ∀ (c:k) (w:F₀),(c•w : F₀)=(algebraMap k R₀ c)•w :=
   fun c w=>(IsScalarTower.algebraMap_smul R₀ c w).symm
 rw[hγ a,map_sum,map_sum,map_sum,map_sum,← sum_sub_distrib]
 refine Submodule.sum_mem _ fun p _ => ?_
 rw[map_smul,σK_fun.map_smul,σK_fun.map_smul,hsc,hsc,map_smul,
   show (algebraMap k R₀ (γCot a p))•conjF₀ u (σK_fun (conjCotangent u.1⁻¹ (cotC p))) -
     (algebraMap k R₀ (γCot a p)) • σK_fun (cotC p) =
     (algebraMap k R₀ (γCot a p)) •
       (conjF₀ u (σK_fun (conjCotangent u.1⁻¹ (cotC p))) - σK_fun (cotC p)) from
     (smul_sub _ _ _).symm]
 exact Submodule.smul_mem _ _ (hpair u p.1 p.2)
private lemma q139 {k A:Type u} [Field k] [CommRing A] [Algebra k A]
   (R₀:Subalgebra k A) (F₀:Submodule R₀ A) {d:ℕ} (φ : F₀ →ₗ[R₀] F₀) (w₀:F₀)
   (c:Fin d→Fin d→ k) (w:Fin d→Fin d→F₀) :
   (w₀ - ∑ r : Fin d,∑ l : Fin d,(algebraMap k R₀ (c r l)) • φ (w r l)).1 =
     w₀.1 - ∑ r : Fin d,∑ l : Fin d,c r l•(φ (w r l)).1:=by
 rw[coe_sub,coe_finsetSum];congr 1
 refine sum_congr rfl fun r _=>(coe_finsetSum _ _).trans
   (sum_congr rfl fun l _ => ?_)
 rw[val_smul,smul_def,← algebraMap_apply k R₀ A,← smul_def]
private lemma q154 {k A:Type u} [Field k] [CommRing A] [Algebra k A]
    (R₀:Subalgebra k A) (F₀:Submodule R₀ A) {d rL:ℕ}
    (matLie:Submodule k (Matrix (Fin d) (Fin d) k)) (eL:Module.Basis (Fin rL) k matLie)
    (prLie:Matrix (Fin d) (Fin d) k →ₗ[k] matLie) (LK MK:Matrix (Fin d) (Fin d) A)
    (hLK:∀ i j,LK i j∈F₀)
    (hMK:∀ i j,MK i j=∑ p : Fin d × Fin d,(prLie (Matrix.single p.1 p.2 (1:k))).1 i j•LK p.1 p.2)
    (i j:Fin d) :
    MK i j=∑ t : Fin rL,(eL t).1 i j•(∑ p : Fin d × Fin d,
      (algebraMap k R₀ (eL.coord t (prLie (Matrix.single p.1 p.2 (1:k)))))•
        (⟨LK p.1 p.2,hLK p.1 p.2⟩:F₀)).1 := by
 have hαv : ∀ t : Fin rL,(∑ p : Fin d × Fin d,
     (algebraMap k R₀ (eL.coord t (prLie (Matrix.single p.1 p.2 (1:k)))))•
       (⟨LK p.1 p.2,hLK p.1 p.2⟩:F₀)).1 = ∑ p : Fin d × Fin d,
     (eL.coord t (prLie (Matrix.single p.1 p.2 (1:k))))•LK p.1 p.2 := fun t=>by
   rw[coe_finsetSum];refine sum_congr rfl fun p _=>by rw[smul_def];rfl
 simp_rw[hMK,hαv,smul_sum,smul_smul];rw[sum_comm];refine sum_congr rfl fun p _=>?_
 rw[← sum_smul];congr 1
 have h0:=congrFun (congrFun (congrArg Subtype.val
   (eL.sum_repr (prLie (Matrix.single p.1 p.2 (1:k)))).symm) i) j
 rw[coe_finsetSum,Matrix.sum_apply] at h0
 exact h0.trans (sum_congr rfl fun t _=>by simp[Matrix.smul_apply,coord_apply,mul_comm])
private lemma q140 (k A:Type u) [Field k] [IsAlgClosed k] [CharZero k]
   [CommRing A] [HopfAlgebra k A] {d m:ℕ} (_blk:Fin d→Fin m) (C:Matrix (Fin d) (Fin d) A)
   (hcomul:∀ i j,Coalgebra.comul (R:=k) (C i j)=∑ l : Fin d,C i l ⊗ₜ[k] C l j)
   (hcounit:∀ i j,counitAlgHom k A (C i j)=(1:Matrix (Fin d) (Fin d) k) i j)
   (hpt_mulL:∀ g : Pt k A,C.map g⁻¹.hom*C.map g.hom=1)
   (hpt_mulR:∀ g : Pt k A,C.map g.hom*C.map g⁻¹.hom=1) (hconj_C:∀ (g:Pt k A) (i j:Fin d),
     conjAction g.hom (C i j)=∑ r : Fin d,∑ s : Fin d,(g⁻¹.hom (C i r)* g.hom (C s j))•C r s)
   (hconj_mat:∀ g : Pt k A,C.map (conjAction g.hom) =
     (C.map g⁻¹.hom).map (algebraMap k A)*C*(C.map g.hom).map (algebraMap k A))
   (matLie:Submodule k (Matrix (Fin d) (Fin d) k)) (hmatLie_mem:∀ X,X∈ matLie↔∀ P∈RingHom.ker
     (MvPolynomial.aeval (fun p:Fin d × Fin d=>C p.1 p.2) :
       MvPolynomial (Fin d × Fin d) k →ₐ[k] A).toRingHom,dAtOne P X=0)
   (derOf:matLie→PtDer k A) (hderOf_C:∀ X : matLie,C.map (derOf X).toLinearMap=X.1)
   (unipGrp:Subgroup (Pt k A)) (R₀:Subalgebra k A) [IsNoetherianRing R₀]
   (sSlice:ℕ) (ySlice:Fin sSlice→A)
   (hySliceI:∀ t : Fin sSlice,ySlice t∈ augmentationIdeal k A)
   (hSlice:∀ a : A,∃! p : MvPolynomial (Fin sSlice) R₀,
     MvPolynomial.eval₂ (algebraMap R₀ A) ySlice p= a)
   (F₀:Submodule R₀ A) (hF₀_le:∀ x : F₀,x.1∈ augmentationIdeal k A)
   (hLK_F₀_in:∀ (K:ℕ) (i j:Fin d),
     (truncLog k K (C - 1)) i j∈ augmentationIdeal k A→(truncLog k K (C - 1)) i j∈F₀)
   (hF₀_fg:F₀.FG) (hF₀_noeth:IsNoetherian R₀ F₀) (conjF₀:unipGrp→F₀ →ₗ[R₀] F₀)
   (hconjF₀_val:∀ u x,(conjF₀ u x).1=conjAction u.1.hom x.1)
   (hcot_span:Submodule.span k (Set.range fun p : Fin d × Fin d =>
     cotangentProj k A (projAug k A (C p.1 p.2))) = ⊤)
   (rC:ℕ) (bCot:Module.Basis (Fin rC) k (CotangentSpace k A)) (γCot : Fin rC→Fin d × Fin d→ k)
   (hγCot : ∀ a : Fin rC,bCot a=∑ p : Fin d × Fin d,
     γCot a p•cotangentProj k A (projAug k A (C p.1 p.2)))
   (uAct:unipGrp→(Fin rC→F₀) →ₗ[R₀] (Fin rC→F₀))
   (toLinF₀:(Fin rC→F₀)→ CotangentSpace k A →ₗ[k] F₀)
   (htoLinF₀_eq:∀ σ x,toLinF₀ σ x=∑ b : Fin rC,(algebraMap k R₀ (bCot.coord b x)) • σ b)
   (huAct_val:∀ u σ a,uAct u σ a=conjF₀ u (toLinF₀ σ (conjCotangent u.1⁻¹ (bCot a))))
   (uSet:Finset unipGrp) (huSet:∀ σ,(∀ u∈uSet,uAct u σ = σ)→∀ u : unipGrp,uAct u σ = σ)
   (Θ : (Fin rC→F₀) →ₗ[R₀] (uSet→Fin rC→F₀)) (hΘ_apply : ∀ σ s,Θ σ s=uAct s.1 σ - σ)
   (m₀:Ideal R₀) (hm₀_eq:m₀=(augmentationIdeal k A).comap (algebraMap R₀ A)) :
   ∃ σU : CotangentSpace k A →ₗ[k] augSubmodule k A,
     (∀ x : CotangentSpace k A,cotangentProj k A (σU x)=x) ∧
     (∀ (u:unipGrp) (x:CotangentSpace k A),conjIdeal u.1 (σU (conjCotangent u.1⁻¹ x)) = σU x):=by
 classical
 let I : Ideal A:= augmentationIdeal k A
 let ε : A →ₐ[k] k:=counitAlgHom k A
 let evC : MvPolynomial (Fin d × Fin d) k →ₐ[k] A :=
   MvPolynomial.aeval (fun p:Fin d × Fin d=>C p.1 p.2)
 let IC : Ideal (MvPolynomial (Fin d × Fin d) k):=RingHom.ker evC.toRingHom
 let cotC (p:Fin d × Fin d) : CotangentSpace k A:=cotangentProj k A (projAug k A (C p.1 p.2))
 let E : Type u:=Fin rC→F₀
 have : IsNoetherian R₀ F₀:=hF₀_noeth
 have : IsNoetherian R₀ F₀:=hF₀_noeth
 have hE_noeth : IsNoetherian R₀ E:=inferInstance
 obtain ⟨c₀,hc₀⟩:=exists_pow_inf_eq_pow_smul m₀ (LinearMap.range Θ)
 let N:=c₀+1
 obtain ⟨K,hK2,hKAR⟩:=q63 I R₀ ySlice hySliceI hSlice F₀ hF₀_fg N
 let LK : Matrix (Fin d) (Fin d) A:=truncLog k K (C - 1)
 obtain ⟨prLie,MK,hLK_F₀,hMK_def,hLK_mod_sq,_,hRK_F₀,hRK_IK⟩ :=
   q136 C hcomul hcounit matLie hmatLie_mem R₀ F₀ K hK2 (hLK_F₀_in K)
 let RK : Matrix (Fin d) (Fin d) A:=LK - MK
 have hRK_mN : ∀ i j,(⟨RK i j,hRK_F₀ i j⟩ : F₀)∈(m₀ ^ N)•(⊤ : Submodule R₀ F₀) :=
   fun i j=>hm₀_eq ▸ hKAR ⟨RK i j,hRK_F₀ i j⟩ (hRK_IK i j)
 have : Module.Finite k matLie:=inferInstance
 have : Module.Free k matLie:=of_divisionRing k matLie
 let rL:= finrank k matLie
 let eL : Module.Basis (Fin rL) k matLie:= finBasis k matLie
 let evCot (X:matLie) : Module.Dual k (CotangentSpace k A) :=
   liftQ (augSqSubmodule k A)
     ((derOf X).toLinearMap.comp (augSubmodule k A).subtype)
     (fun v hv=>(derOf X).map_augSq hv)
 let αK (t:Fin rL) : F₀:=∑ p : Fin d × Fin d,
   (algebraMap k R₀ (eL.coord t (prLie (Matrix.single p.1 p.2 (1:k)))))•⟨LK p.1 p.2,hLK_F₀ p.1 p.2⟩
 have hMK_sum : ∀ i j,MK i j=∑ t : Fin rL,(eL t).1 i j•(αK t).1 :=
   q154 R₀ F₀ matLie eL prLie LK MK hLK_F₀ hMK_def
 let σK_fun : CotangentSpace k A →ₗ[k] F₀ :=
   { toFun:= fun x=>∑ t : Fin rL,(algebraMap k R₀ (evCot (eL t) x)) • αK t
     map_add':= fun x y=>by simp only [map_add,add_smul,sum_add_distrib]
     map_smul':= fun c x=>by
       rw[smul_sum];refine sum_congr rfl fun t _=>Subtype.ext ?_
       simp only [map_smul,smul_eq_mul,RingHom.id_apply]
       change algebraMap k A (c*evCot (eL t) x)*(αK t).1 =
         c•(algebraMap k A (evCot (eL t) x)*(αK t).1)
       rw[smul_def,map_mul,mul_assoc] }
 let σK : E:= fun a => σK_fun (bCot a)
 have htoLin_σK : toLinF₀ σK = σK_fun:=bCot.ext fun a=>by
   rw[htoLinF₀_eq];simp only [σK,coord_apply,
     repr_self,single_apply]
   rw[sum_eq_single a (fun b _ hb=>by simp[Ne.symm hb])
     (fun h=>absurd (mem_univ a) h)];simp
 have hσK_cotC : ∀ i j,(σK_fun (cotC (i,j))).1=MK i j:= fun i j=>by
   rw[hMK_sum i j]
   change (∑ t : Fin rL,(algebraMap k R₀ (evCot (eL t) (cotC (i,j)))) • αK t).1=_
   rw[coe_finsetSum]
   refine sum_congr rfl fun t _ => ?_
   have hev : evCot (eL t) (cotC (i,j))=(eL t).1 i j:=by
     change (derOf (eL t)).toLinearMap (C i j - algebraMap k A (ε (C i j)))=(eL t).1 i j
     rw[map_sub,(derOf (eL t)).map_algebraMap,sub_zero]
     exact congrFun (congrFun (hderOf_C (eL t)) i) j
   rw[hev];change algebraMap k A _*_=_;rw[← smul_def]
 have hσK_sec : ∀ x : CotangentSpace k A,
     cotangentProj k A ⟨(σK_fun x).1,hF₀_le (σK_fun x)⟩=x :=
   q135 R₀ F₀ hF₀_le C LK MK K hK2 hLK_mod_sq hRK_IK cotC (fun _=>rfl)
     hcot_span σK_fun hσK_cotC
 have hLK_conj : ∀ u : unipGrp,∀ a b : Fin d,
     conjAction u.1.hom (LK a b) =
       ((C.map u.1⁻¹.hom).map (algebraMap k A)*LK *
         (C.map u.1.hom).map (algebraMap k A)) a b :=
   fun u=>q127 C hpt_mulL hconj_mat K u.1
 have hpair_mem : ∀ (u:unipGrp) (i j:Fin d),
     conjF₀ u (σK_fun (conjCotangent u.1⁻¹ (cotC (i,j)))) - σK_fun (cotC (i,j)) ∈
       (m₀ ^ N)•(⊤ : Submodule R₀ F₀):= fun u i j=>by
   have hdef : conjF₀ u (σK_fun (conjCotangent u.1⁻¹ (cotC (i,j)))) - σK_fun (cotC (i,j)) =
       ⟨RK i j,hRK_F₀ i j⟩ - ∑ r : Fin d,∑ l : Fin d,
         (algebraMap k R₀ (u.1.hom (C i r)*u.1⁻¹.hom (C l j))) •
           conjF₀ u ⟨RK r l,hRK_F₀ r l⟩:=by
     apply Subtype.ext
     rw[coe_sub,hconjF₀_val]
     have hcc : ∀ X : matLie,evCot X (conjCotangent u.1⁻¹ (cotC (i,j))) =
         ∑ r : Fin d,∑ l : Fin d,u.1.hom (C i r)*u.1⁻¹.hom (C l j)*X.1 r l:= fun X=>by
       change (derOf X).toLinearMap (conjAction u.1⁻¹.hom (C i j - algebraMap k A (ε (C i j))))=_
       rw[map_sub,AlgHom.commutes,map_sub,(derOf X).map_algebraMap,sub_zero,
         hconj_C u.1⁻¹ i j,inv_inv,map_sum]
       refine sum_congr rfl fun r _ => ?_
       rw[map_sum];refine sum_congr rfl fun l _ => ?_
       rw[map_smul,smul_eq_mul,show (derOf X).toLinearMap (C r l)=X.1 r l from
         congrFun (congrFun (hderOf_C X) r) l]
     have hLHS1 : (σK_fun (conjCotangent u.1⁻¹ (cotC (i,j)))).1 =
         ∑ r : Fin d,∑ l : Fin d,(u.1.hom (C i r)*u.1⁻¹.hom (C l j))•MK r l :=
       q137 R₀ F₀ MK (fun t=>(eL t).1) αK hMK_sum
         (fun t=>evCot (eL t) (conjCotangent u.1⁻¹ (cotC (i,j))))
         (C.map u.1⁻¹.hom) (C.map u.1.hom) i j (fun t=>hcc (eL t))
     have hLHS : conjAction u.1.hom (σK_fun (conjCotangent u.1⁻¹ (cotC (i,j)))).1 -
         (σK_fun (cotC (i,j))).1 =
         RK i j - ∑ r : Fin d,∑ l : Fin d,
           (u.1.hom (C i r)*u.1⁻¹.hom (C l j))•conjAction u.1.hom (RK r l):=by
       rw[hσK_cotC i j]
       exact q134 (conjAction u.1.hom) (C.map u.1⁻¹.hom) (C.map u.1.hom)
         (hpt_mulR u.1) LK MK (hLK_conj u) _ hLHS1
     exact hLHS.trans ((q139 R₀ F₀ (conjF₀ u) ⟨RK i j,hRK_F₀ i j⟩
       (fun r l=>u.1.hom (C i r)*u.1⁻¹.hom (C l j)) (fun r l=>⟨RK r l,hRK_F₀ r l⟩)).trans
       (by simp only [hconjF₀_val])).symm
   rw[hdef]
   exact sub_mem (hRK_mN i j) (Submodule.sum_mem _ fun r _=>Submodule.sum_mem _ fun l _ =>
     Submodule.smul_mem _ _ (q102 (m₀ ^ N) (conjF₀ u) (hRK_mN r l)))
 have hΘ_cell : ∀ (s:uSet) (a:Fin rC),Θ σK s a∈(m₀ ^ N)•(⊤ : Submodule R₀ F₀) :=
   fun s a=>by
     have h0 : Θ σK s a=conjF₀ s.1 (σK_fun (conjCotangent s.1.1⁻¹ (bCot a))) -
         σK_fun (bCot a):=by
       rw[hΘ_apply];change uAct s.1 σK a - σK a=_;rw[huAct_val,htoLin_σK]
     rw[h0]
     exact q138 R₀ F₀ (m₀ ^ N) bCot cotC γCot hγCot unipGrp conjF₀ σK_fun
       hpair_mem s.1 a
 exact q133 R₀ F₀ hF₀_le m₀ (fun _ hr=>by rw[hm₀_eq] at hr;exact hr)
   bCot toLinF₀ htoLinF₀_eq
   unipGrp conjF₀ hconjF₀_val uAct huAct_val uSet huSet Θ hΘ_apply c₀ hc₀ σK
   (fun x=>by simp only [htoLin_σK];exact hσK_sec x) hΘ_cell
private lemma q141 {k A:Type u} [Field k] [CommRing A] [Algebra k A]
   {G R₀:Type u} [One G] [CommRing R₀] [Algebra k R₀]
   {F₀:Type u} [AddCommGroup F₀] [Module k F₀] [Module R₀ F₀] [IsScalarTower k R₀ F₀]
   (valF:F₀ →ₗ[k] A) (hinj:Injective valF)
   {rC:ℕ} (uAct:G→(Fin rC→F₀) →ₗ[R₀] (Fin rC→F₀)) (huAct1:∀ σ,uAct 1 σ = σ)
   {J:Type} [Fintype J] (β : Fin rC→Fin rC→G→ k) (α : J→G→ k) (wt:F₀→J→A)
   (hexp:∀ (v:G) (σ : Fin rC→F₀) (a:Fin rC),
     valF (uAct v σ a)=∑ b : Fin rC,∑ T : J,(β a b v * α T v)•wt (σ b) T) :
   ∃ uSet : Finset G,∀ (σ : Fin rC→F₀),(∀ u∈uSet,uAct u σ = σ)→∀ u : G,uAct u σ = σ := by
 let Φ : (Fin rC × Fin rC × J)→G→ k:= fun ⟨a,b,T⟩ v =>
   β a b v * α T v - β a b 1 * α T 1
 let eqB:=Fintype.equivFin (Fin rC × Fin rC × J)
 obtain ⟨uSet,huSet⟩:=q61 (fun i => Φ (eqB.symm i))
 refine ⟨uSet,fun σ h0 u => ?_⟩
 obtain ⟨c,hc⟩:=huSet u
 have hdiff : ∀ (v:G) (a:Fin rC),valF (uAct v σ a - σ a) =
     ∑ b : Fin rC,∑ T : J,Φ (a,b,T) v•wt (σ b) T:= fun v a=>by
   rw[map_sub,← congrFun (huAct1 σ) a,hexp v σ a,hexp 1 σ a,← sum_sub_distrib]
   refine sum_congr rfl fun b _ => ?_
   rw[← sum_sub_distrib]
   exact sum_congr rfl fun T _=>(sub_smul _ _ _).symm
 funext a;apply hinj;apply sub_eq_zero.mp
 rw[← map_sub,hdiff u a]
 have h1 : ∑ b : Fin rC,∑ T : J,Φ (a,b,T) u•wt (σ b) T =
     ∑ b : Fin rC,∑ T : J,∑ s : uSet,c s • Φ (a,b,T) s.1•wt (σ b) T :=
   sum_congr rfl fun b _=>sum_congr rfl fun T _=>by
     have hcu : Φ (a,b,T) u=∑ s : uSet,c s * Φ (a,b,T) s.1:=by
       have h:=hc (eqB (a,b,T));rwa[Equiv.symm_apply_apply] at h
     rw[hcu,sum_smul]
     exact sum_congr rfl fun s _=>mul_smul (c s) _ _
 rw[h1,(sum_congr rfl fun _ _=>sum_comm).trans sum_comm]
 refine Eq.trans (b:=∑ s : uSet,c s• valF (uAct s.1 σ a - σ a))
   (sum_congr rfl fun s _ => ?_)
   (sum_eq_zero fun s _=>by
     have hs:=congrFun (h0 s.1 s.2) a;rw[hs,sub_self,map_zero,smul_zero])
 rw[hdiff s.1 a,smul_sum]
 exact sum_congr rfl fun b _=>(smul_sum).symm
private lemma q142 {k A:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   {ι : Type} [Fintype ι] (f:ι → A) (hadj:adjoin k (Set.range f) = ⊤) :
   Submodule.span k (Set.range fun p : ι => cotangentProj k A (projAug k A (f p))) = ⊤ ∧
   Module.Finite k (CotangentSpace k A):=by
 let cotF : ι → CotangentSpace k A:= fun p=>cotangentProj k A (projAug k A (f p))
 let S : Submodule k (CotangentSpace k A):=Submodule.span k (Set.range cotF)
 have hsp : S = ⊤ := by
   rw[eq_top_iff];rintro x _
   obtain ⟨v,rfl⟩:= mk_surjective _ x
   have hsub : ∀ a : A,cotangentProj k A (projAug k A a)∈S:= fun a=>by
     have ha : a∈ adjoin k (Set.range f):=hadj.symm ▸ Algebra.mem_top
     refine adjoin_induction (fun _ ⟨p,hp⟩=>hp ▸ Submodule.subset_span ⟨p,rfl⟩)
       (fun c=>by
         have h0 : projAug k A (algebraMap k A c)=0:=Subtype.ext (by simp[projAug])
         change cotangentProj k A (projAug k A (algebraMap k A c))∈S
         rw[h0,map_zero];exact S.zero_mem)
       (fun x y _ _ hx hy=>by
         have had : projAug k A (x+y)=projAug k A x+projAug k A y :=
           Subtype.ext (by change (x+y) - _=(x - _)+(y - _);rw[map_add,map_add];abel)
         change cotangentProj k A (projAug k A (x+y))∈S
         rw[had,map_add];exact S.add_mem hx hy)
       (fun x y _ _ hx hy=>by
         let ε := counitAlgHom k A
         have hdiff : (projAug k A (x*y) -
             (ε y•projAug k A x + ε x•projAug k A y)).1∈ augmentationIdeal k A ^ 2:=by
           have hid : (projAug k A (x*y) -
               (ε y•(projAug k A x) + ε x•(projAug k A y))).1 =
               (projAug k A x).1*(projAug k A y).1:=by
             change x*y - algebraMap k A (ε (x*y)) -
               (ε y•(x - algebraMap k A (ε x)) + ε x•(y - algebraMap k A (ε y))) =
               (x - algebraMap k A (ε x))*(y - algebraMap k A (ε y))
             simp only [map_mul,smul_def];ring
           rw[hid,sq];exact mul_mem_mul (projAug k A x).2 (projAug k A y).2
         have hq : cotangentProj k A (projAug k A (x*y)) =
             ε y•cotangentProj k A (projAug k A x) +
             ε x•cotangentProj k A (projAug k A y):=by
           apply sub_eq_zero.mp;rw[← (cotangentProj k A).map_smul,← (cotangentProj k A).map_smul,← map_add,← map_sub]
           exact (Submodule.Quotient.mk_eq_zero (augSqSubmodule k A)).mpr hdiff
         rw[hq];exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy)) ha
   have hv : projAug k A v.1= v:=Subtype.ext <| by
     have h0 : counitAlgHom k A v.1=0:= v.2
     change v.1 - algebraMap k A (counitAlgHom k A v.1)= v.1
     rw[h0,map_zero,sub_zero]
   rw[← hv];exact hsub v.1
 exact ⟨hsp,Module.Finite.of_surjective (Finsupp.linearCombination k cotF) (LinearMap.range_eq_top.mp (by rwa[Finsupp.range_linearCombination]))⟩
private lemma q143 {k A:Type u} [Field k] [CharZero k]
   [CommRing A] [Algebra k A] (R₀:Subalgebra k A)
   {d m:ℕ} (blk:Fin d→Fin m) (Ft:ℕ→Submodule R₀ A) (h1_F0:(1:A)∈Ft 0)
   (hFt_mono:∀ {t₁ t₂},t₁≤t₂→Ft t₁≤Ft t₂)
   (hFt_mul:∀ {t₁ t₂ a b},a∈Ft t₁→ b∈Ft t₂→ a*b∈Ft (t₁+t₂))
   (C:Matrix (Fin d) (Fin d) A) (hgapC:HasGap blk 0 C)
   (hC_in:∀ i j,C i j∈Ft ((blk j:ℕ) - (blk i:ℕ)))
   (K:ℕ) (i j:Fin d) : (truncLog k K (C - 1)) i j∈Ft m:=by
 let InFilt (M:Matrix (Fin d) (Fin d) A) : Prop :=
   HasGap blk 0 M∧∀ a b,M a b∈Ft ((blk b:ℕ) - (blk a:ℕ))
 have hF1 : InFilt 1:=⟨q39 blk,fun a b=>by
   rw[Matrix.one_apply];split_ifs
   · exact hFt_mono (zero_le _) h1_F0
   · exact (Ft _).zero_mem⟩
 have hFsub : InFilt (C - 1) :=
   ⟨q41 blk hgapC hF1.1,fun a b=>sub_mem (hC_in a b) (hF1.2 a b)⟩
 have hFmul : ∀ {M N},InFilt M→InFilt N→InFilt (M*N):= fun hM hN =>
   ⟨by simpa using q44 blk hM.1 hN.1,fun a b=>by
     rw[Matrix.mul_apply];refine Submodule.sum_mem _ fun l _ => ?_
     by_cases h1 : (blk l:ℕ) < (blk a:ℕ)
     · rw[hM.1 a l h1,zero_mul];exact (Ft _).zero_mem
     · by_cases h2 : (blk b:ℕ) < (blk l:ℕ)
       · rw[hN.1 l b h2,mul_zero];exact (Ft _).zero_mem
       · exact hFt_mono (by omega) (hFt_mul (hM.2 a l) (hN.2 l b))⟩
 have hFpow : ∀ r : ℕ,InFilt ((C - 1) ^ r):= fun r=>by
   induction r with
   | zero=>simpa using hF1
   | succ r ih=>rw[pow_succ];exact hFmul ih hFsub
 unfold truncLog;rw[Matrix.sum_apply]
 refine Submodule.sum_mem (Ft m) fun n _ => ?_
 rw[Matrix.smul_apply,← IsScalarTower.algebraMap_smul R₀]
 exact Submodule.smul_mem (Ft m) _
   (hFt_mono (by have:=(blk j).2;omega) ((hFpow (n+1)).2 i j))
private lemma q144 {k A:Type u} [Field k] [CommRing A] [Algebra k A]
   (R₀:Subalgebra k A) {α : Type} (g:α → A) (m:ℕ) (Ft:ℕ→Submodule R₀ A)
   (hFt:∀ t,Ft t=Submodule.span R₀ (Set.range fun f : Fin t → α => ∏ q,g (f q)))
   (hFt_mul:∀ {s t a b},a∈Ft s→ b∈Ft t→ a*b∈Ft (s+t))
   (φ : A →ₐ[k] A) (hfix:∀ r : R₀,φ r.1=r.1) (hg:∀ o : α,φ (g o)∈Ft 1) :
   ∀ a∈Ft m,φ a∈Ft m:=by
 have hprod : ∀ (t:ℕ) (f:Fin t → α),φ (∏ q,g (f q))∈Ft t:=by
   intro t;induction t with
   | zero =>
     intro _;rw[univ_eq_empty,prod_empty,map_one,hFt 0]
     exact Submodule.subset_span ⟨Fin.elim0,by simp⟩
   | succ t ih =>
     intro f;rw[Fin.prod_univ_succ,map_mul]
     have hm : φ (g (f 0)) * φ (∏ q : Fin t,g (f q.succ))∈Ft (1+t) :=
       hFt_mul (hg (f 0)) (ih (fun q=>f q.succ))
     rwa[Nat.add_comm 1 t] at hm
 intro a ha;rw[hFt m] at ha
 refine span_induction (fun _ ⟨f,hf⟩=>hf ▸ hprod m f)
   (by rw[map_zero];exact (Ft m).zero_mem)
   (fun _ _ _ _ hx hy=>by rw[map_add];exact add_mem hx hy)
   (fun r x _ hx => ?_) ha
 change φ (r.1*x)∈Ft m;rw[map_mul,hfix r]
 exact (Ft m).smul_mem r hx
private lemma q145 {k A:Type u} [Field k] [CommRing A] [Algebra k A]
   (R₀:Subalgebra k A) {α : Type} (g:Option α → A) (hg0:g none=1) : (∀ {t₁ t₂:ℕ},t₁≤t₂ →
     Submodule.span R₀ (Set.range fun f : Fin t₁→Option α => ∏ q,g (f q)) ≤
     Submodule.span R₀ (Set.range fun f : Fin t₂→Option α => ∏ q,g (f q))) ∧
   (∀ {t₁ t₂:ℕ} {a b:A},
     a∈Submodule.span R₀ (Set.range fun f : Fin t₁→Option α => ∏ q,g (f q)) →
     b∈Submodule.span R₀ (Set.range fun f : Fin t₂→Option α => ∏ q,g (f q)) →
     a*b∈Submodule.span R₀ (Set.range fun f : Fin (t₁+t₂)→Option α => ∏ q,g (f q))):=by
 refine ⟨fun {t₁ t₂} hle=>Submodule.span_le.mpr ?_,fun {t₁ t₂ a b} ha hb => ?_⟩
 · rintro _ ⟨f,rfl⟩
   let f' : Fin t₂→Option α := fun q=>if h : (q:ℕ) < t₁ then f ⟨q.1,h⟩ else none
   have hsplit : (∏ q : Fin t₂,g (f' q)) =
       ∏ q∈Finset.univ.filter (fun q:Fin t₂=>(q:ℕ) < t₁),g (f' q):=by
     symm;refine prod_subset (subset_univ _) fun q _ hnq => ?_
     have h : ¬ (q:ℕ) < t₁:= fun h=>hnq (mem_filter.mpr ⟨mem_univ q,h⟩)
     simp[f',h,hg0]
   refine Submodule.subset_span ⟨f',hsplit.trans <|
     prod_bij (fun (q:Fin t₂) hq=>(⟨q.1,(mem_filter.mp hq).2⟩ : Fin t₁))
       (fun _ _=>mem_univ _)
       (fun _ _ _ _ h=>Fin.ext (congrArg (fun z:Fin t₁=>z.1) h))
       (fun q _=>⟨⟨q.1,lt_of_lt_of_le q.2 hle⟩,
         mem_filter.mpr ⟨mem_univ _,q.2⟩,rfl⟩)
       (fun q hq=>by simp[f',(mem_filter.mp hq).2])⟩
 · refine span_induction (p:= fun u _=>u*b∈_)
     (fun u hu=>span_induction (p:= fun v _=>u* v∈_)
       (fun v hv=>by
         rcases hu with ⟨f₁,rfl⟩;rcases hv with ⟨f₂,rfl⟩
         refine Submodule.subset_span ⟨Sum.elim f₁ f₂ ∘ finSumFinEquiv.symm,?_⟩
         dsimp only
         rw[← finSumFinEquiv.prod_comp,prod_sum_type];simp)
       (by simp)
       (fun x y _ _ hx hy=>by rw[mul_add];exact add_mem hx hy)
       (fun r x _ hx=>by rw[mul_smul_comm];exact Submodule.smul_mem _ r hx) hb)
     (by simp)
     (fun x y _ _ hx hy=>by rw[add_mul];exact add_mem hx hy)
     (fun r x _ hx=>by rw[smul_mul_assoc];exact Submodule.smul_mem _ r hx) ha
private lemma q146 {k A:Type u} [Field k] [CommRing A] [Algebra k A]
   (R₀:Subalgebra k A) {G:Type u} {α J1 : Type} [Fintype J1]
   (g:α → A) (α1 : J1→G→ k) (z1:α → J1→A)
   (φ : G→A →ₐ[k] A) (hfix:∀ (u:G) (r:R₀),φ u r.1=r.1)
   (hg:∀ (u:G) (o:α),φ u (g o)=∑ t : J1,α1 t u•z1 o t) (m:ℕ) (w:A)
   (hw:w∈Submodule.span R₀ (Set.range fun f : Fin m → α => ∏ q,g (f q))) :
   ∃ wz : (Fin m→J1)→A,∀ u : G,φ u w=∑ T : Fin m→J1,(∏ q : Fin m,α1 (T q) u)•wz T:=by
 refine span_induction (fun _ ⟨f,hf⟩ => ?_)
   ⟨0,fun u=>by simp⟩
   (fun _ _ _ _ ⟨w₁,h₁⟩ ⟨w₂,h₂⟩=>⟨w₁+w₂,fun u=>by
     simp only [map_add,h₁ u,h₂ u,Pi.add_apply,smul_add,sum_add_distrib]⟩)
   (fun r x _ ⟨wx,hx⟩=>⟨fun T=>r.1*wx T,fun u=>by
     change φ u (r.1*x)=_;rw[map_mul,hfix u r,hx u,mul_sum]
     exact sum_congr rfl fun T _=>mul_smul_comm _ _ _⟩) hw
 refine ⟨fun T=>∏ q : Fin m,z1 (f q) (T q),fun u => ?_⟩
 rw[← hf,map_prod]
 simp_rw[hg u,Fintype.prod_sum,Finset.prod_smul]
private lemma q147 {R A:Type u} [CommRing R] [IsNoetherianRing R]
   [CommRing A] [Algebra R A] {ι : Type} [Fintype ι] (g:ι → A) (J:Submodule R A) :
   let F:=Submodule.span R (Set.range g)
   (F ⊓ J : Submodule R A).FG∧IsNoetherian R (F ⊓ J : Submodule R A):=by
 classical
 intro F
 have hfg : F.FG:=⟨Finset.univ.image g,by simp[F]⟩
 have hnoeth : IsNoetherian R F:=isNoetherian_of_fg_of_noetherian F hfg
 let F₀' : Submodule R F:=(F ⊓ J).comap F.subtype
 have hmap : F₀'.map F.subtype=F ⊓ J:=by
   ext a;simp only [F₀',Submodule.mem_map,Submodule.mem_comap,subtype_apply]
   exact ⟨fun ⟨x,hx,he⟩=>he ▸ hx,fun ha=>⟨⟨a,ha.1⟩,ha,rfl⟩⟩
 have hfg0 : (F ⊓ J).FG:=hmap ▸ (hnoeth.noetherian F₀').map F.subtype
 exact ⟨hfg0,isNoetherian_of_fg_of_noetherian (F ⊓ J) hfg0⟩
private lemma q148 {A:Type u} [CommRing A] {d m:ℕ} (blk:Fin d→Fin m)
   (C Cinv:Matrix (Fin d) (Fin d) A) (hmulL:Cinv*C=1) (hmulR:C*Cinv=1)
   (hgapC:HasGap blk 0 C) (hgapCinv:HasGap blk 0 Cinv) :
   let C₀ : Matrix (Fin d) (Fin d) A:= fun i j=>if blk i=blk j then C i j else 0
   let C₀inv : Matrix (Fin d) (Fin d) A:= fun i j=>if blk i=blk j then Cinv i j else 0
   C₀*C₀inv=1∧HasGap blk 1 (C₀inv*C - 1):=by
 intro C₀ C₀inv
 have h1 : C₀*C₀inv=1:=by
   ext i j
   by_cases hbij : blk i=blk j
   · suffices h : (C₀*C₀inv) i j=(C*Cinv) i j by
       rw[h,hmulR]
     rw[Matrix.mul_apply,Matrix.mul_apply]
     refine sum_congr rfl fun l _ => ?_
     dsimp only [C₀,C₀inv]
     by_cases h1 : blk i=blk l
     · rw[if_pos h1,if_pos (h1.symm.trans hbij)]
     · rw[if_neg h1,zero_mul];symm
       by_cases hlt : (blk l:ℕ) < (blk i:ℕ)
       · rw[hgapC i l hlt,zero_mul]
       · rw[hgapCinv l j (by
           have : (blk l:ℕ)≠(blk i:ℕ):= fun h=>h1 (Fin.ext h.symm)
           rw[← hbij];omega),mul_zero]
   · rw[one_apply_ne (fun h=>hbij (congrArg blk h)),Matrix.mul_apply]
     refine sum_eq_zero fun l _ => ?_
     dsimp only [C₀,C₀inv]
     by_cases h1 : blk i=blk l
     · rw[if_neg (show ¬ blk l=blk j from fun h=>hbij (h1.trans h)),mul_zero]
     · rw[if_neg h1,zero_mul]
 refine ⟨h1,fun i j hlt => ?_⟩
 rw[Matrix.sub_apply]
 by_cases hlt0 : (blk j:ℕ) < (blk i:ℕ)
 · rw[one_apply_ne (fun h=>by subst h;omega),sub_zero,Matrix.mul_apply]
   refine sum_eq_zero fun l _ => ?_
   dsimp only [C₀inv];split_ifs with hli
   · rw[hgapC l j (by rw[← hli];exact hlt0),mul_zero]
   · rw[zero_mul]
 · have hbij : blk i=blk j:=Fin.ext (by omega)
   suffices heq : (C₀inv*C) i j=(Cinv*C) i j by rw[heq,hmulL,sub_self]
   rw[Matrix.mul_apply,Matrix.mul_apply]
   refine sum_congr rfl fun l _ => ?_
   dsimp only [C₀inv]
   by_cases hli : blk i=blk l
   · rw[if_pos hli]
   · rw[if_neg hli,zero_mul];symm
     have hne : (blk l:ℕ)≠(blk i:ℕ):= fun h=>hli (Fin.ext h.symm)
     by_cases hlt' : (blk l:ℕ) < (blk i:ℕ)
     · rw[hgapCinv i l hlt',zero_mul]
     · rw[hgapC l j (by rw[← hbij];omega),mul_zero]
private lemma q149 {k A:Type u} [Field k] [CommRing A] [Algebra k A]
   {d:ℕ} (φ : A →ₐ[k] A) (C C₀ C₀inv:Matrix (Fin d) (Fin d) A) (hfac:C=C₀*(C₀inv*C))
   (hfix:∀ a b,φ (C₀inv a b)=C₀inv a b) (P Q:Matrix (Fin d) (Fin d) k)
   (hc:C.map φ = P.map (algebraMap k A)*C*Q.map (algebraMap k A)) : (C₀inv*C - 1).map φ =
     (C₀inv*P.map (algebraMap k A)*C₀)*(1+(C₀inv*C - 1))*Q.map (algebraMap k A) - 1:=by
 have h1 : (1:Matrix (Fin d) (Fin d) A).map φ = 1:=by
   ext a b;simp[Matrix.one_apply,apply_ite φ]
 have hs : (C₀inv*C - 1).map φ = (C₀inv*C).map φ - 1:=by
   ext a b;rw[Matrix.map_apply,Matrix.sub_apply,map_sub,Matrix.sub_apply,Matrix.map_apply,
     show φ ((1:Matrix (Fin d) (Fin d) A) a b)=_ from congrFun (congrFun h1 a) b]
 have hm : (C₀inv*C).map φ = C₀inv*C.map φ := by
   ext a b;simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul]
   exact sum_congr rfl fun l _=>by rw[hfix a l]
 rw[hs,hm,hc,add_sub_cancel]
 congr 1;conv_lhs=>arg 2;arg 1;arg 2;rw[hfac]
 simp only [Matrix.mul_assoc]
private lemma q150 {k A:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   (hsepA:∀ a : A,(∀ g : A →ₐ[k] k,g a=0)→ a=0)
   (R₀:Subalgebra k A) (unipGrp:Subgroup (Pt k A))
   (hfix:∀ (u:unipGrp) (r:R₀),conjAction u.1.hom r.1=r.1)
   {α J1 : Type} [Fintype J1] (genU:α → A) (α1 : J1→ unipGrp→ k) (z1:α → J1→A)
   (hgen:∀ (u:unipGrp) (o:α),conjAction u.1.hom (genU o)=∑ t : J1,α1 t u•z1 o t)
   (m rC:ℕ) (F₀:Submodule R₀ A)
   (hF₀_ft:∀ w : F₀,w.1∈Submodule.span R₀ (Set.range fun f : Fin m → α => ∏ q,genU (f q)))
   (bCot:Module.Basis (Fin rC) k (CotangentSpace k A)) (conjF₀:unipGrp→F₀ →ₗ[R₀] F₀)
   (hcval:∀ (u:unipGrp) (w:F₀),(conjF₀ u w).1=conjAction u.1.hom w.1)
   (uAct:unipGrp→(Fin rC→F₀) →ₗ[R₀] (Fin rC→F₀))
   (huAct:∀ (u:unipGrp) (σ : Fin rC→F₀) (a:Fin rC),uAct u σ a=∑ b : Fin rC,
       (algebraMap k R₀ (bCot.coord b (conjCotangent u.1⁻¹ (bCot a))))•conjF₀ u (σ b)) :
   ∃ uSet : Finset unipGrp,∀ σ : Fin rC→F₀,
     (∀ u∈uSet,uAct u σ - σ = 0)→∀ u : unipGrp,uAct u σ = σ := by
 classical
 have hFtm_exp:=q146 R₀ genU α1 z1 (fun u:unipGrp=>conjAction u.1.hom) hfix hgen m
 let valF : F₀ →ₗ[k] A :=
   { toFun:= fun w=>w.1,map_add':= fun _ _=>rfl
     map_smul':= fun c w=>by
       rw[RingHom.id_apply,show (c•w : F₀)=(algebraMap k R₀ c)•w from
         (IsScalarTower.algebraMap_smul R₀ c w).symm,val_smul,smul_def,
         smul_def,← algebraMap_apply k R₀ A] }
 have hc1 : ∀ x : A,conjAction (1:Pt k A).hom x=x:= fun x =>
   sub_eq_zero.mp <| hsepA _ fun g=>by
     rw[map_sub,show g (conjAction (1:Pt k A).hom x)=((1:Pt k A)⁻¹ * ⟨g⟩*1).hom x from
       q19 ⟨g⟩ (1:Pt k A) x];simp
 have huAct1 : ∀ σ : Fin rC→F₀,uAct 1 σ = σ := fun σ => funext fun a=>Subtype.ext <| by
   have hq1 : conjCotangent (1:Pt k A)⁻¹ (bCot a)=bCot a:=by
     rw[inv_one];obtain ⟨v,hv⟩:= mk_surjective _ (bCot a)
     rw[← hv];exact congrArg (cotangentProj k A) (Subtype.ext (hc1 v.1))
   rw[huAct,coe_finsetSum,Subgroup.coe_one,hq1,sum_eq_single a
     (fun b _ hb=>by rw[coord_apply,repr_self,
       single_eq_of_ne hb,map_zero,zero_smul,coe_zero])
     (fun h=>absurd (mem_univ a) h),
     coord_apply,repr_self,single_eq_same,map_one,one_smul,
     hcval];exact hc1 (σ a).1
 let wtF (w:F₀) (T:Fin m→J1) : A:=Classical.choose (hFtm_exp w.1 (hF₀_ft w)) T
 obtain ⟨uSet,hu⟩:=q141 valF val_injective uAct huAct1
   (fun a b (v:unipGrp)=>bCot.coord b (conjCotangent v.1⁻¹ (bCot a)))
   (fun T v=>∏ q : Fin m,α1 (T q) v) wtF (fun v σ a=>by
     change (uAct v σ a).1=_;rw[huAct,coe_finsetSum]
     refine sum_congr rfl fun b _ => ?_
     rw[val_smul,hcval,smul_def,← algebraMap_apply k R₀ A,
       ← smul_def,choose_spec (hFtm_exp (σ b).1 (hF₀_ft (σ b))) v,
       smul_sum]
     exact sum_congr rfl fun T _=>(mul_smul _ _ _).symm)
 exact ⟨uSet,fun σ h0=>hu σ fun u hm=>sub_eq_zero.mp (h0 u hm)⟩
private lemma q151 {k A:Type u} [Field k] [CommRing A] [HopfAlgebra k A]
   {d:ℕ} (C C₀inv:Matrix (Fin d) (Fin d) A) (unipGrp:Subgroup (Pt k A))
   (hconj_C:∀ (g:Pt k A) (i j:Fin d),conjAction g.hom (C i j) =
     ∑ r : Fin d,∑ s : Fin d,(g⁻¹.hom (C i r)* g.hom (C s j))•C r s)
   (hfix:∀ (u:unipGrp) (a b:Fin d),conjAction u.1.hom (C₀inv a b)=C₀inv a b) :
   let J1:=Option ((Fin d × Fin d) × (Fin d × Fin d))
   ∃ (α1 : J1→ unipGrp→ k) (z1:Option (Fin d × Fin d)→J1→A),
     ∀ (u:unipGrp) (o:Option (Fin d × Fin d)),
       conjAction u.1.hom (match o with | none=>1 | some p=>(C₀inv*C - 1) p.1 p.2) =
         ∑ t : J1,α1 t u•z1 o t:=by
 intro J1
 refine ⟨fun | none,_=>1 | some (p,q),u=>u.1⁻¹.hom (C p.1 p.2)*u.1.hom (C q.1 q.2),
   fun | none,none=>1 | some (i,j),none => -((1:Matrix (Fin d) (Fin d) A) i j)
       | some (i,j),some ((l,r),(s,j'))=>if j'=j then C₀inv i l*C r s else 0
       | none,some _=>0,fun u o => ?_⟩
 cases o with
 | none=>rw[sum_option];simp
 | some p =>
   rcases p with ⟨i,j⟩;rw[sum_option]
   dsimp only;rw[one_smul,Matrix.sub_apply,map_sub]
   rw[show conjAction u.1.hom ((1:Matrix (Fin d) (Fin d) A) i j) =
       (1:Matrix (Fin d) (Fin d) A) i j by
     rw[Matrix.one_apply];by_cases hij : i=j
     · rw[if_pos hij];exact map_one _
     · rw[if_neg hij];exact map_zero _,
     sub_eq_add_neg,add_comm _ (-_)];congr 1
   simp only [Matrix.mul_apply,map_sum,map_mul]
   simp_rw[hfix u i,hconj_C u.1,mul_sum,mul_smul_comm]
   rw[sum_prod_type,sum_prod_type]
   refine sum_congr rfl fun l _=>sum_congr rfl fun r _ => ?_
   rw[sum_prod_type];refine sum_congr rfl fun s _ => ?_
   rw[sum_eq_single j (fun j' _ hj'=>by simp[hj'])
     (fun h=>absurd (mem_univ j) h),if_pos rfl]
private lemma q152 (k A:Type u) [Field k] [IsAlgClosed k] [CharZero k]
   [CommRing A] [HopfAlgebra k A]
   {d m:ℕ} (_hm_pos:0 < m) (blk:Fin d→Fin m) (C Cinv:Matrix (Fin d) (Fin d) A)
   (hsepA:∀ a : A,(∀ g : A →ₐ[k] k,g a=0)→ a=0)
   (hcomul:∀ i j,Coalgebra.comul (R:=k) (C i j)=∑ l,C i l ⊗ₜ[k] C l j)
   (hcounit:∀ i j,counitAlgHom k A (C i j)=(1:Matrix (Fin d) (Fin d) k) i j)
   (hmulL:Cinv*C=1) (hmulR:C*Cinv=1)
   (hadj:adjoin k (Set.range fun p : Fin d × Fin d=>C p.1 p.2) = ⊤)
   (hgapC:HasGap blk 0 C) (hgapCinv:HasGap blk 0 Cinv)
   (hpt_mulL:∀ g : Pt k A,C.map g⁻¹.hom*C.map g.hom=1)
   (hpt_mulR:∀ g : Pt k A,C.map g.hom*C.map g⁻¹.hom=1)
   (hconj_C:∀ (g:Pt k A) (i j:Fin d),conjAction g.hom (C i j) =
     ∑ r,∑ s,(g⁻¹.hom (C i r)* g.hom (C s j))•C r s)
   (hconj_mat:∀ g : Pt k A,C.map (conjAction g.hom) =
     (C.map g⁻¹.hom).map (algebraMap k A)*C*(C.map g.hom).map (algebraMap k A))
   (matLie:Submodule k (Matrix (Fin d) (Fin d) k)) (hmatLie_mem:∀ X,X∈ matLie ↔
     ∀ P∈RingHom.ker (MvPolynomial.aeval (fun p:Fin d × Fin d=>C p.1 p.2)).toRingHom,
       dAtOne P X=0) (derOf:matLie→PtDer k A)
   (hderOf_C:∀ X : matLie,C.map (derOf X).toLinearMap=X.1) (unipGrp:Subgroup (Pt k A))
   (R₀:Subalgebra k A) (hR₀_noeth:IsNoetherianRing R₀)
   (sSlice:ℕ) (ySlice:Fin sSlice→A) (hySliceI:∀ t,ySlice t∈ augmentationIdeal k A)
   (hSlice:∀ a : A,∃! p : MvPolynomial (Fin sSlice) R₀,
     MvPolynomial.eval₂ (algebraMap R₀ A) ySlice p= a)
   (hR₀_conj_fix:∀ (u:unipGrp) (r:R₀),conjAction u.1.hom r.1=r.1)
   (hC_diag:∀ i j,blk i=blk j→C i j∈R₀) (hCinv_diag:∀ i j,blk i=blk j→Cinv i j∈R₀) :
   Module.Finite k (CotangentSpace k A)∧∃ σU : CotangentSpace k A →ₗ[k] augSubmodule k A,
     (∀ x,cotangentProj k A (σU x)=x)∧(∀ (u:unipGrp) (x:CotangentSpace k A),
       conjIdeal u.1 (σU (conjCotangent u.1⁻¹ x)) = σU x):=by
 have _:=hmulL;have _:=hgapCinv
 let I : Ideal A:= augmentationIdeal k A
 let ε : A →ₐ[k] k:=counitAlgHom k A
 have : IsNoetherianRing R₀:=hR₀_noeth
 let C₀ : Matrix (Fin d) (Fin d) A:= fun i j=>if blk i=blk j then C i j else 0
 let C₀inv : Matrix (Fin d) (Fin d) A:= fun i j=>if blk i=blk j then Cinv i j else 0
 have hC₀_R₀ : ∀ i j,C₀ i j∈R₀:= fun i j=>by
   dsimp only [C₀];split_ifs with h;exacts [hC_diag i j h,zero_mem R₀]
 have hC₀inv_R₀ : ∀ i j,C₀inv i j∈R₀:= fun i j=>by
   dsimp only [C₀inv];split_ifs with h;exacts [hCinv_diag i j h,zero_mem R₀]
 obtain ⟨hC₀_mulR,hCU_gap1⟩:=q148 blk C Cinv hmulL hmulR hgapC hgapCinv
 let CU : Matrix (Fin d) (Fin d) A:=C₀inv*C
 have hC_fac : C=C₀*CU:=by rw[← Matrix.mul_assoc,hC₀_mulR,one_mul]
 let genU : Option (Fin d × Fin d)→A
   | none=>1
   | some p=>(CU - 1) p.1 p.2
 let prodU (t:ℕ) (f:Fin t→Option (Fin d × Fin d)) : A:=∏ q : Fin t,genU (f q)
 let Ft (t:ℕ) : Submodule R₀ A:=Submodule.span R₀ (Set.range (prodU t))
 have hFt_mono : ∀ {t₁ t₂:ℕ},t₁≤t₂→Ft t₁≤Ft t₂ :=
   (q145 R₀ genU rfl).1
 have hFt_mul : ∀ {t₁ t₂:ℕ} {a b:A},a∈Ft t₁→ b∈Ft t₂→ a*b∈Ft (t₁+t₂) :=
   (q145 R₀ genU rfl).2
 have h1_F0 : (1:A)∈Ft 0:=Submodule.subset_span ⟨Fin.elim0,by simp[prodU]⟩
 have hR₀_F0 : ∀ a∈R₀,a∈Ft 0:= fun a ha=>by
   have h:=Submodule.smul_mem (Ft 0) (⟨a,ha⟩ : R₀) h1_F0
   change a*1∈Ft 0 at h;rwa[mul_one] at h
 let InFilt (M:Matrix (Fin d) (Fin d) A) : Prop :=
   HasGap blk 0 M∧∀ i j : Fin d,M i j∈Ft ((blk j:ℕ) - (blk i:ℕ))
 have hFilt_one : InFilt 1:=⟨q39 blk,fun i j=>by
   rw[Matrix.one_apply];split_ifs <;> [exact hFt_mono (zero_le _) h1_F0;exact zero_mem _]⟩
 have hFilt_add : ∀ {M N},InFilt M→InFilt N→InFilt (M+N) :=
   fun hM hN=>⟨q40 blk hM.1 hN.1,fun i j=>add_mem (hM.2 i j) (hN.2 i j)⟩
 have hFilt_sub : ∀ {M N},InFilt M→InFilt N→InFilt (M - N) :=
   fun hM hN=>⟨q41 blk hM.1 hN.1,fun i j=>sub_mem (hM.2 i j) (hN.2 i j)⟩
 have hFilt_smul : ∀ (c:k) {M},InFilt M→InFilt (c•M):= fun c {M} hM =>
   ⟨q42 blk c hM.1,fun i j=>by
     change c•M i j∈_
     have : c•M i j=(algebraMap k R₀ c)•M i j:=by rw[smul_def];rfl
     rw[this];exact Submodule.smul_mem _ _ (hM.2 i j)⟩
 have hFilt_mul : ∀ {M N},InFilt M→InFilt N→InFilt (M*N):= fun hM hN =>
   ⟨q44 blk hM.1 hN.1,fun i j=>by
     rw[Matrix.mul_apply]
     refine Submodule.sum_mem _ fun l _ => ?_
     by_cases h1 : (blk l:ℕ) < (blk i:ℕ)
     · rw[hM.1 i l h1,zero_mul];exact zero_mem _
     · by_cases h2 : (blk j:ℕ) < (blk l:ℕ)
       · rw[hN.1 l j h2,mul_zero];exact zero_mem _
       · have hadd : ((blk l:ℕ) - (blk i:ℕ))+((blk j:ℕ) - (blk l:ℕ)) =
             (blk j:ℕ) - (blk i:ℕ):=by omega
         rw[← hadd];exact hFt_mul (hM.2 i l) (hN.2 l j)⟩
 have hFilt_C : InFilt C:=by
   have hFC₀ : InFilt C₀:=⟨fun i j hij=>if_neg (fun h=>by rw[h] at hij;omega),
     fun i j=>hFt_mono (zero_le _) (hR₀_F0 _ (hC₀_R₀ i j))⟩
   have hFCU1 : InFilt (CU - 1):=⟨q43 blk (zero_le 1) hCU_gap1,fun i j=>by
     by_cases h : (blk j:ℕ) < (blk i:ℕ)+1
     · rw[hCU_gap1 i j h];exact zero_mem _
     · exact hFt_mono (show 1≤(blk j:ℕ) - (blk i:ℕ) by omega)
         (Submodule.subset_span ⟨fun _=>some (i,j),by simp[prodU,genU]⟩)⟩
   have hCU_eq : CU=1+(CU - 1):=by simp
   rw[hC_fac,hCU_eq];exact hFilt_mul hFC₀ (hFilt_add hFilt_one hFCU1)
 have hLK_in_Fm : ∀ (K:ℕ) (i j:Fin d),(truncLog k K (C - 1)) i j∈Ft m :=
   q143 R₀ blk Ft h1_F0 hFt_mono hFt_mul C hFilt_C.1 hFilt_C.2
 have hconj_R₀_smul : ∀ (u:unipGrp) (r:R₀) (a:A),
     conjAction u.1.hom (r• a)=r•conjAction u.1.hom a:= fun u r a=>by
   change conjAction u.1.hom (r.1* a)=r.1*conjAction u.1.hom a
   rw[map_mul,hR₀_conj_fix u r]
 have hconj_Ft1 : ∀ (u:unipGrp) (o:Option (Fin d × Fin d)),
     conjAction u.1.hom (genU o)∈Ft 1:= fun u o=>by
   cases o with
   | none=>simp only [genU,map_one];exact hFt_mono (zero_le 1) h1_F0
   | some p =>
     rcases p with ⟨i,j⟩
     have hCU_conj : (CU - 1).map (conjAction u.1.hom) =
         (C₀inv*(C.map u.1⁻¹.hom).map (algebraMap k A)*C₀)*(1+(CU - 1)) *
           (C.map u.1.hom).map (algebraMap k A) - 1 :=
       q149 (conjAction u.1.hom) C C₀ C₀inv hC_fac
         (fun a b=>hR₀_conj_fix u ⟨C₀inv a b,hC₀inv_R₀ a b⟩)
         (C.map u.1⁻¹.hom) (C.map u.1.hom) (hconj_mat u.1)
     let P₁:=C₀inv*(C.map u.1⁻¹.hom).map (algebraMap k A)*C₀
     have hP₁ : ∀ a b,P₁ a b∈R₀:= fun a b=>by
       simp only [P₁,Matrix.mul_apply,Matrix.map_apply]
       exact Subalgebra.sum_mem R₀ fun r _=>Subalgebra.mul_mem R₀
         (Subalgebra.sum_mem R₀ fun l _=>Subalgebra.mul_mem R₀
           (hC₀inv_R₀ a l) (R₀.algebraMap_mem _))
         (hC₀_R₀ r b)
     have h1F1 : ∀ a∈R₀,a∈Ft 1:= fun a ha=>hFt_mono (zero_le 1) (hR₀_F0 a ha)
     have hmid : ∀ a b,((1+(CU - 1)) a b)∈Ft 1:= fun a b=>add_mem
       (by rw[Matrix.one_apply];split_ifs <;> [exact h1F1 1 R₀.one_mem;exact zero_mem _])
       (Submodule.subset_span ⟨fun _=>some (a,b),by simp[prodU,genU]⟩)
     change ((CU - 1).map (conjAction u.1.hom)) i j∈Ft 1
     rw[hCU_conj]
     refine sub_mem ?_ (by
       rw[Matrix.one_apply];by_cases hij : i=j
       · rw[if_pos hij];exact h1F1 1 R₀.one_mem
       · rw[if_neg hij];exact zero_mem _)
     simp only [Matrix.mul_apply,Matrix.map_apply]
     refine Submodule.sum_mem _ fun s _ => ?_
     rw[mul_comm]
     refine Submodule.smul_mem (Ft 1) (algebraMap k R₀ (u.1.hom (C s j)))
       (Submodule.sum_mem _ fun r _ => ?_)
     exact Submodule.smul_mem (Ft 1) ⟨P₁ i r,hP₁ i r⟩ (hmid r s)
 have hconj_Ftm : ∀ (u:unipGrp),∀ a∈Ft m,conjAction u.1.hom a∈Ft m:= fun u =>
   q144 R₀ genU m Ft (fun _=>rfl) hFt_mul (conjAction u.1.hom)
     (hR₀_conj_fix u) (hconj_Ft1 u)
 let F₀ : Submodule R₀ A:=Ft m ⊓ (I.restrictScalars R₀)
 obtain ⟨hF₀_fg,hF₀_noeth⟩:=q147 (prodU m) (I.restrictScalars R₀)
 let conjF₀ (u:unipGrp) : F₀ →ₗ[R₀] F₀ :=
   { toFun:= fun x=>⟨conjAction u.1.hom x.1,hconj_Ftm u x.1 x.2.1,
       q21 u.1.hom x.2.2⟩
     map_add':= fun a b=>Subtype.ext (map_add _ a.1 b.1)
     map_smul':= fun r a=>Subtype.ext (hconj_R₀_smul u r a.1) }
 let cotC (p:Fin d × Fin d) : CotangentSpace k A:=cotangentProj k A (projAug k A (C p.1 p.2))
 obtain ⟨hcot_span,hcot_fin⟩ :=
   q142 (fun p:Fin d × Fin d=>C p.1 p.2) hadj
 have : Module.Finite k (CotangentSpace k A):=hcot_fin
 have : Module.Free k (CotangentSpace k A):=of_divisionRing k _
 let rC:= finrank k (CotangentSpace k A)
 let bCot : Module.Basis (Fin rC) k (CotangentSpace k A):= finBasis k _
 have hcot_decomp : ∀ a : Fin rC,∃ γ : Fin d × Fin d→ k,
     bCot a=∑ p : Fin d × Fin d,γ p•cotC p:= fun a=>by
   have hm : bCot a∈Submodule.span k (Set.range cotC):=hcot_span.symm ▸ mem_top
   rcases mem_span_range_iff_exists_finsupp.mp hm with ⟨c,hc⟩
   exact ⟨fun p=>c p,hc.symm.trans (sum_fintype c _ (fun _=>zero_smul _ _))⟩
 let γCot : Fin rC→Fin d × Fin d→ k:= fun a=>Classical.choose (hcot_decomp a)
 have hγCot : ∀ a : Fin rC,bCot a=∑ p : Fin d × Fin d,γCot a p•cotC p :=
   fun a=>choose_spec (hcot_decomp a)
 let E : Type u:=Fin rC→F₀
 have hE_noeth : IsNoetherian R₀ E:=inferInstance
 let βCot (a b:Fin rC) (u:unipGrp) : k:=bCot.coord b (conjCotangent u.1⁻¹ (bCot a))
 let uAct (u:unipGrp) : E →ₗ[R₀] E :=
   { toFun:= fun σ a=>∑ b : Fin rC,(algebraMap k R₀ (βCot a b u))•conjF₀ u (σ b)
     map_add':= fun σ₁ σ₂=>funext fun a=>by
       rw[Pi.add_apply,← sum_add_distrib];refine sum_congr rfl fun b _ => ?_
       rw[Pi.add_apply,map_add,smul_add]
     map_smul':= fun r σ => funext fun a=>by
       rw[RingHom.id_apply,Pi.smul_apply,smul_sum]
       refine sum_congr rfl fun b _ => ?_
       rw[Pi.smul_apply,map_smul,smul_comm] }
 let toLinF₀ (σ : E) : CotangentSpace k A →ₗ[k] F₀ :=
   { toFun:= fun x=>∑ b : Fin rC,(algebraMap k R₀ (bCot.coord b x)) • σ b
     map_add':= fun x y=>by simp only [map_add,add_smul,sum_add_distrib]
     map_smul':= fun c x=>by
       rw[smul_sum];refine sum_congr rfl fun b _=>Subtype.ext ?_
       simp only [map_smul,smul_eq_mul,RingHom.id_apply]
       change algebraMap k A (c*bCot.coord b x)*(σ b).1 =
         c•(algebraMap k A (bCot.coord b x)*(σ b).1)
       rw[smul_def,map_mul,mul_assoc] }
 have huAct_val : ∀ (u:unipGrp) (σ : E) (a:Fin rC),
     uAct u σ a=conjF₀ u (toLinF₀ σ (conjCotangent u.1⁻¹ (bCot a))):= fun u σ a=>by
   simp only [uAct,toLinF₀,βCot,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul]
 obtain ⟨uSet,huSet⟩ : ∃ uSet : Finset unipGrp,
     ∀ σ : E,(∀ u∈uSet,uAct u σ - σ = 0)→∀ u : unipGrp,uAct u σ = σ := by
   obtain ⟨α1,z1,hgenU_exp⟩:=q151 C C₀inv unipGrp hconj_C
     (fun u a b=>hR₀_conj_fix u ⟨C₀inv a b,hC₀inv_R₀ a b⟩)
   exact q150 hsepA R₀ unipGrp hR₀_conj_fix genU α1 z1 hgenU_exp m rC F₀
     (fun w=>w.2.1) bCot conjF₀ (fun _ _=>rfl) uAct (fun _ _ _=>rfl)
 let m₀ : Ideal R₀:=I.comap (algebraMap R₀ A)
 let Θ : E →ₗ[R₀] (uSet→E) :=
   { toFun:= fun σ s=>uAct s.1 σ - σ
     map_add':= fun σ₁ σ₂=>funext fun s=>by change uAct s.1 (σ₁ + σ₂) - (σ₁ + σ₂)=(uAct s.1 σ₁ - σ₁)+(uAct s.1 σ₂ - σ₂);rw[map_add];abel
     map_smul':= fun r σ => funext fun s=>funext fun a=>by
         have h:=congrFun (map_smul (uAct s.1) r σ) a
         change (uAct s.1 (r • σ)) a - r • σ a=r•((uAct s.1 σ) a - σ a)
         rw[h];exact (smul_sub r _ _).symm }
 have : IsNoetherianRing R₀:=hR₀_noeth
 exact ⟨hcot_fin,q140 k A blk C hcomul hcounit hpt_mulL hpt_mulR hconj_C hconj_mat
   matLie hmatLie_mem derOf hderOf_C unipGrp R₀ sSlice ySlice hySliceI hSlice F₀
   (fun x=>x.2.2) (fun K i j h=>⟨hLK_in_Fm K i j,h⟩) hF₀_fg hF₀_noeth conjF₀
   (fun _ _=>rfl) hcot_span rC bCot γCot hγCot uAct toLinF₀ (fun _ _=>rfl) huAct_val
   uSet (fun σ h=>huSet σ fun u hu=>sub_eq_zero.mpr (h u hu)) Θ (fun _ _=>rfl) m₀ rfl⟩
private lemma q153 (k A:Type u) [Field k] [CommRing A] [HopfAlgebra k A]
    (R₀:Subalgebra k A) (π₀:A →ₐ[k] R₀) (hπ₀_id:∀ r:R₀,π₀ r.1=r)
    (hR₀_anti:∀ r:R₀,HopfAlgebra.antipode k r.1∈R₀)
    (hR₀_comul:∀ r:R₀,Algebra.TensorProduct.map R₀.val R₀.val
      (Algebra.TensorProduct.map π₀ π₀ (Coalgebra.comul (R:=k) r.1))=Coalgebra.comul (R:=k) r.1) :
    let _ : HopfAlgebra k R₀:=q101 R₀ π₀ hπ₀_id hR₀_anti hR₀_comul
    ∃ resR₀ : Pt k A →* Pt k R₀,
      (∀ (g:Pt k A) (r:R₀),(resR₀ g).hom r= g.hom r.1) ∧ Surjective resR₀ ∧
      (∀ r:R₀,counitAlgHom k R₀ r=counitAlgHom k A r.1) := by
 intro
 refine ⟨{ toFun:= fun g=>⟨g.hom.comp R₀.val⟩
           map_one':=(Pt.ext_iff _ _).mpr (AlgHom.ext fun _=>rfl)
           map_mul':= fun g h=>(Pt.ext_iff _ _).mpr (AlgHom.ext fun r=>by
             let liftGH:=Algebra.TensorProduct.lift g.hom h.hom (fun _ _=>Commute.all _ _)
             have hk : ∀ t : R₀ ⊗[k] R₀,
                 Algebra.TensorProduct.lift (g.hom.comp R₀.val) (h.hom.comp R₀.val)
                   (fun _ _=>Commute.all _ _) t =
                 liftGH (Algebra.TensorProduct.map R₀.val R₀.val t):= fun t=>by
               induction t using TensorProduct.induction_on with
               | zero=>simp only [map_zero]
               | tmul _ _=>rfl
               | add _ _ hu hv=>simp only [map_add,hu,hv]
             exact (congrArg liftGH (hR₀_comul r)).symm.trans
               (hk (Algebra.TensorProduct.map π₀ π₀ (Coalgebra.comul r.1))).symm) },
   fun _ _=>rfl,fun g₀=>⟨⟨g₀.hom.comp π₀⟩,(Pt.ext_iff _ _).mpr (AlgHom.ext fun r=>
     congrArg g₀.hom (hπ₀_id r))⟩,fun _=>rfl⟩
private lemma mo345326_complete (k A:Type u) [Field k] [IsAlgClosed k] [CharZero k]
   [CommRing A] [HopfAlgebra k A] [FiniteType k A] :
   ∃ σ : CotangentSpace k A →ₗ[k] augSubmodule k A,IsConjugationSplitting σ := by
 classical
 have hsepA : ∀ a : A,(∀ g : A →ₐ[k] k,g a=0)→ a=0 :=
   fun a h=>q34 (k:=k) (A:=A) (fun g=>h g.hom)
 obtain ⟨d,m,blk,C,Cinv,hblk_surj,hcomul,hcounit,hCinv,hmulL,hmulR,hadj,
   hgapC,hgapCinv,hsimple⟩:=q79 (k:=k) (A:=A) hsepA
 by_cases hd0 : d=0
 · refine ⟨0,fun x => ?_,fun g v hv=>by simp⟩
   obtain ⟨⟨a,ha⟩,rfl⟩:= mk_surjective _ x
   have hmem : a∈(⊥ : Subalgebra k A):=by
     have hempty : (Set.range fun p : Fin d × Fin d=>C p.1 p.2) = ∅ := by
       subst hd0;ext z;simp
     rw[hempty,Algebra.adjoin_empty] at hadj
     exact hadj.symm ▸ Algebra.mem_top
   rcases Algebra.mem_bot.mp hmem with ⟨c,rfl⟩
   have hc0 : c=0:=by
     have : counitAlgHom k A (algebraMap k A c)=0:=ha
     rwa[AlgHom.commutes] at this
   subst hc0
   have h0 : (⟨algebraMap k A 0,ha⟩ : augSubmodule k A)=0:=Subtype.ext (map_zero _)
   rw[h0];simp
 have hd_pos : 0 < d:=Nat.pos_of_ne_zero hd0
 have hm_pos : 0 < m:=by
   rcases blk ⟨0,hd_pos⟩ with ⟨_,hm⟩;omega
 let I : Ideal A:= augmentationIdeal k A
 let ε : A →ₐ[k] k:=counitAlgHom k A
 have hpt_mul_C : ∀ (g h:Pt k A),C.map (g*h).hom=C.map g.hom*C.map h.hom:= fun g h=>by
   ext i j;change ptMul g.hom h.hom (C i j)=_
   simp[q05,hcomul i j,Matrix.mul_apply]
 have hpt_one_C : C.map (1:Pt k A).hom=1:=by
   ext i j;exact hcounit i j
 have hpt_inv_C : ∀ g : Pt k A,C.map g⁻¹.hom=Cinv.map g.hom:= fun g=>by
   ext i j;simp[hCinv];rfl
 have hpt_mulL : ∀ g : Pt k A,C.map g⁻¹.hom*C.map g.hom=1:= fun g=>by
   rw[← hpt_mul_C,inv_mul_cancel,hpt_one_C]
 have hpt_mulR : ∀ g : Pt k A,C.map g.hom*C.map g⁻¹.hom=1:= fun g=>by
   rw[← hpt_mul_C,mul_inv_cancel,hpt_one_C]
 have hpt_ext : ∀ {g h:Pt k A},C.map g.hom=C.map h.hom→ g=h:= fun {g h} heq=>by
   cases g with | mk gh=>cases h with | mk hh =>
   congr 1;apply AlgHom.ext;intro a
   have htop : AlgHom.equalizer gh hh = ⊤ := top_unique (hadj ▸ Algebra.adjoin_le (by
     rintro _ ⟨⟨i,j⟩,rfl⟩;exact congrFun (congrFun heq i) j))
   exact (show a∈AlgHom.equalizer gh hh from htop.symm ▸ Algebra.mem_top)
 have hpt_gap : ∀ g : Pt k A,HasGap blk 0 (C.map g.hom):= fun g i j hij=>by
   simp[hgapC i j hij]
 have hrTrans_C : ∀ (g:Pt k A) (i j:Fin d),
     rightTrans g.hom (C i j)=∑ l : Fin d,g.hom (C l j)•C i l:= fun g i j=>by
   change (Algebra.TensorProduct.lift (AlgHom.id k A) ((ofId k A).comp g.hom)
     (fun _ _=>Commute.all _ _)) (Coalgebra.comul (C i j))=_
   rw[hcomul i j,map_sum];refine sum_congr rfl fun l _ => ?_
   change C i l* algebraMap k A (g.hom (C l j))=_
   rw[smul_def,mul_comm]
 have hconj_C : ∀ (g:Pt k A) (i j:Fin d),
     conjAction g.hom (C i j) =
       ∑ r : Fin d,∑ s : Fin d,(g⁻¹.hom (C i r)* g.hom (C s j))•C r s:= fun g i j=>by
   have h1 : conjAction g.hom (C i j)=rightTrans g.hom (leftTrans g.hom (C i j)) :=
     congrArg (fun F=>F (C i j)) (q18 g)
   have hL : leftTrans g.hom (C i j)=∑ r : Fin d,g⁻¹.hom (C i r)•C r j:=by
     change (Algebra.TensorProduct.lift
       ((ofId k A).comp (g.hom.comp (HopfAlgebra.antipodeAlgHom k A)))
       (AlgHom.id k A) (fun _ _=>Commute.all _ _)) (Coalgebra.comul (C i j))=_
     rw[hcomul i j,map_sum]
     refine sum_congr rfl fun r _ => ?_
     change algebraMap k A (g⁻¹.hom (C i r))*C r j=_
     rw[smul_def]
   rw[h1,hL,map_sum]
   refine sum_congr rfl fun r _ => ?_
   rw[map_smul,hrTrans_C,smul_sum]
   exact sum_congr rfl fun s _=>smul_smul _ _ _
 have hconj_mat : ∀ g : Pt k A,
     C.map (conjAction g.hom) =
       (C.map g⁻¹.hom).map (algebraMap k A)*C*(C.map g.hom).map (algebraMap k A):=by
   intro g;ext i j
   simp only [Matrix.map_apply,hconj_C g i j,Matrix.mul_apply,sum_mul,
     smul_def,map_mul]
   rw[sum_comm]
   exact sum_congr rfl fun s _=>sum_congr rfl fun r _=>by ring
 let evC : MvPolynomial (Fin d × Fin d) k →ₐ[k] A :=
   MvPolynomial.aeval (fun p:Fin d × Fin d=>C p.1 p.2)
 have hevC_surj : Surjective evC:= fun a=>by
   have : a∈AlgHom.range evC:=by
     rw[MvPolynomial.aeval_range,hadj];exact Algebra.mem_top
   exact this
 have hε_evC : ∀ P,ε (evC P)=evOneMat P:= fun P=>by
   change (ε.comp evC) P=evOneMat P
   have hc : ε.comp evC=MvPolynomial.aeval (fun p:Fin d × Fin d =>
       (1:Matrix (Fin d) (Fin d) k) p.1 p.2):=by
     apply algHom_ext;intro p
     simp only [AlgHom.comp_apply,evC,aeval_X];exact hcounit p.1 p.2
   rw[hc];rfl
 let IC : Ideal (MvPolynomial (Fin d × Fin d) k):=RingHom.ker evC.toRingHom
 have hD_evC : ∀ (D:PtDer k A) (P:MvPolynomial (Fin d × Fin d) k),
     D.toLinearMap (evC P)=dAtOne P (C.map D.toLinearMap):= fun D P=>by
   induction P using MvPolynomial.induction_on with
   | C c =>
     simp only [evC,MvPolynomial.aeval_C,D.map_algebraMap,dAtOne,dAtOneCoeff,evOneMat,
       LinearMap.coe_mk,AddHom.coe_mk,MvPolynomial.pderiv_C,map_zero,zero_mul,
       Finset.sum_const_zero]
   | add P Q hP hQ=>simp only [map_add,hP,hQ,dAtOne,dAtOneCoeff,evOneMat,
       LinearMap.coe_mk,AddHom.coe_mk,add_mul,sum_add_distrib]
   | mul_X P q hP =>
     rw[map_mul,D.leibniz,hε_evC,hP,q80,smul_eq_mul,smul_eq_mul]
     have hXq : evC (MvPolynomial.X q)=C q.1 q.2:= aeval_X _ q
     have he1 : evOneMat (MvPolynomial.X q)=(1:Matrix (Fin d) (Fin d) k) q.1 q.2 :=
       MvPolynomial.eval_X q
     have hdX : dAtOne (MvPolynomial.X q) (C.map D.toLinearMap)=D.toLinearMap (C q.1 q.2):=by
       simp only [dAtOne,dAtOneCoeff,evOneMat,LinearMap.coe_mk,AddHom.coe_mk,
         MvPolynomial.pderiv_X,Matrix.map_apply]
       rw[sum_eq_single q
         (fun p _ hp=>by
           have hs : (Pi.single p (1:MvPolynomial (Fin d × Fin d) k) : Fin d × Fin d→MvPolynomial (Fin d × Fin d) k) q=0:=Pi.single_eq_of_ne' hp 1
           rw[hs,map_zero,zero_mul])
         (fun h=>absurd (mem_univ q) h)]
       simp
     rw[hXq,hcounit,he1,hdX]
 let matLie : Submodule k (Matrix (Fin d) (Fin d) k) :=
   { carrier:={X | ∀ P∈IC,dAtOne P X=0}
     zero_mem':= fun P _=>map_zero (dAtOne P)
     add_mem':= fun ha hb P hP=>by rw[map_add,ha P hP,hb P hP,add_zero]
     smul_mem':= fun c _ ha P hP=>by rw[map_smul,ha P hP,smul_zero] }
 have hD_in_lie : ∀ D : PtDer k A,C.map D.toLinearMap∈ matLie:= fun D P hP=>by
   rw[← hD_evC D P,show evC P=0 from hP,map_zero]
 have hD_of_lie : ∀ X : matLie,∃! D : PtDer k A,C.map D.toLinearMap=X.1:= fun X=>by
   have hwd : ∀ P Q,evC P=evC Q→ dAtOne P X.1=dAtOne Q X.1:= fun P Q h=>by
     have h0 : dAtOne (P - Q) X.1=0:=X.2 (P - Q) (by
       change evC (P - Q)=0;rw[map_sub,h,sub_self])
     have hsub : dAtOne (P - Q) X.1=dAtOne P X.1 - dAtOne Q X.1:=by
       simp only [dAtOne,dAtOneCoeff,evOneMat,LinearMap.coe_mk,AddHom.coe_mk,map_sub,
         sub_mul,sum_sub_distrib]
     exact sub_eq_zero.mp (hsub ▸ h0)
   let liftP : A→MvPolynomial (Fin d × Fin d) k:= fun a=>Classical.choose (hevC_surj a)
   have hliftP : ∀ a,evC (liftP a)= a:= fun a=>choose_spec (hevC_surj a)
   let DX : PtDer k A :=
     { toLinearMap :=
         { toFun:= fun a=>dAtOne (liftP a) X.1
           map_add':= fun a b=>by
             rw[hwd (liftP (a+b)) (liftP a+ liftP b)
               (by rw[map_add,hliftP,hliftP,hliftP])]
             simp[dAtOne,dAtOneCoeff,evOneMat,add_mul,sum_add_distrib]
           map_smul':= fun c a=>by
             rw[hwd (liftP (c• a)) (c• liftP a)
               (by rw[map_smul,hliftP,hliftP])]
             change dAtOne (c• liftP a) X.1=c*dAtOne (liftP a) X.1
             simp only [dAtOne,dAtOneCoeff,evOneMat,LinearMap.coe_mk,AddHom.coe_mk,mul_sum]
             refine sum_congr rfl fun p _ => ?_
             rw[(MvPolynomial.pderiv p).map_smul,MvPolynomial.smul_eval,mul_assoc] }
       leibniz:= fun a b=>by
         change dAtOne (liftP (a*b)) X.1 =
           ε a•dAtOne (liftP b) X.1 + ε b•dAtOne (liftP a) X.1
         rw[hwd (liftP (a*b)) (liftP a* liftP b) (by rw[map_mul,hliftP,hliftP,hliftP]),
           q80,← hε_evC (liftP a),← hε_evC (liftP b),hliftP,hliftP];rfl }
   have hDX_C : C.map DX.toLinearMap=X.1:=by
     ext i j;change dAtOne (liftP (C i j)) X.1=X.1 i j
     rw[hwd (liftP (C i j)) (MvPolynomial.X (i,j)) (by rw[hliftP];simp[evC])]
     simp only [dAtOne,dAtOneCoeff,evOneMat,LinearMap.coe_mk,AddHom.coe_mk,
       MvPolynomial.pderiv_X]
     rw[sum_eq_single (i,j)
       (fun p _ hp=>by
         have hs : (Pi.single p (1:MvPolynomial (Fin d × Fin d) k) : Fin d × Fin d→MvPolynomial (Fin d × Fin d) k) (i,j)=0:=Pi.single_eq_of_ne' hp 1
         rw[hs,map_zero,zero_mul])
       (fun h=>absurd (mem_univ (i,j)) h)]
     simp
   refine ⟨DX,hDX_C,fun D' hD'=>q83 <| LinearMap.ext fun a => ?_⟩
   obtain ⟨P,rfl⟩:=hevC_surj a
   rw[hD_evC D' P,hD_evC DX P,hD',hDX_C]
 let derOf (X:matLie) : PtDer k A:=Classical.choose (hD_of_lie X)
 have hderOf_C : ∀ X : matLie,C.map (derOf X).toLinearMap=X.1 :=
   fun X=>(choose_spec (hD_of_lie X)).1
 have hderOf_lin_add : ∀ X Y : matLie,derOf (X+Y)=derOf X+derOf Y:= fun X Y =>
   ((choose_spec (hD_of_lie (X+Y))).2 (derOf X+derOf Y) (by
     ext i j
     exact (congrArg₂ (· + ·) (congrFun (congrFun (hderOf_C X) i) j)
       (congrFun (congrFun (hderOf_C Y) i) j)))).symm
 have hderOf_lin_smul : ∀ (c:k) (X:matLie),derOf (c•X)=c•derOf X:= fun c X =>
   ((choose_spec (hD_of_lie (c•X))).2 (c•derOf X) (by
     ext i j;exact congrArg (c * ·) (congrFun (congrFun (hderOf_C X) i) j))).symm
 have hlie_gap : ∀ X∈ matLie,HasGap blk 0 X:= fun X hX i j hij=>by
   have h:=congrFun (congrFun (hderOf_C ⟨X,hX⟩) i) j
   rw[Matrix.map_apply,hgapC i j hij,map_zero] at h;exact h.symm
 have hlie_bracket : ∀ X Y : matLie,X.1*Y.1 - Y.1*X.1∈ matLie ∧
     derOf ⟨X.1*Y.1 - Y.1*X.1,by
       have hm:=q93 (k:=k) (B:=A) (ι := Fin d) (Θ := C) hcomul (derOf X) (derOf Y)
       rw[hderOf_C,hderOf_C] at hm
       rw[← hm];exact hD_in_lie ⁅derOf X,derOf Y⁆⟩ = ⁅derOf X,derOf Y⁆ := fun X Y=>by
   have hm:=q93 (k:=k) (B:=A) (ι := Fin d) (Θ := C) hcomul (derOf X) (derOf Y)
   rw[hderOf_C,hderOf_C] at hm
   have hmem : X.1*Y.1 - Y.1*X.1∈ matLie:=hm ▸ hD_in_lie ⁅derOf X,derOf Y⁆
   exact ⟨hmem,((choose_spec (hD_of_lie ⟨_,hmem⟩)).2 _ hm).symm⟩
 have hinv_C : ∀ (X:matLie),
     C.map (invDer (derOf X))=C*X.1.map (algebraMap k A):= fun X=>by
   ext i j
   rw[Matrix.map_apply,q92 (k:=k) (B:=A) (ι := Fin d) (Θ := C) hcomul,Matrix.mul_apply]
   refine sum_congr rfl fun l _ => ?_
   have hl : (derOf X).toLinearMap (C l j)=X.1 l j:=congrFun (congrFun (hderOf_C X) l) j
   rw[hl,smul_def,mul_comm];rfl
 have hinv_pow_C : ∀ (X:matLie) (n:ℕ) (i j:Fin d),
     ((invDer (derOf X)).toLinearMap ^ n) (C i j) =
       (C*(X.1 ^ n).map (algebraMap k A)) i j:= fun X n=>by
   induction n with
   | zero =>
     intro i j;simp only [pow_zero,Module.End.one_apply]
     have h1 : (1:Matrix (Fin d) (Fin d) k).map (algebraMap k A)=1:=by
       ext a b;simp[Matrix.one_apply,apply_ite (algebraMap k A)]
     rw[h1,mul_one]
   | succ n ih =>
     intro i j
     rw[pow_succ',mul_apply,ih,Matrix.mul_apply,map_sum]
     have hstep : ∀ l : Fin d,
         invDer (derOf X) (C i l* algebraMap k A ((X.1 ^ n) l j)) =
           (C*X.1.map (algebraMap k A)) i l* algebraMap k A ((X.1 ^ n) l j):= fun l=>by
       rw[mul_comm,← smul_def,(invDer (derOf X)).map_smul,smul_def,
         mul_comm,show invDer (derOf X) (C i l)=(C*X.1.map (algebraMap k A)) i l from
           congrFun (congrFun (hinv_C X) i) l]
     calc ∑ l : Fin d,invDer (derOf X) (C i l* algebraMap k A ((X.1 ^ n) l j))
         = ∑ l : Fin d,∑ r : Fin d,C i r *
             (algebraMap k A (X.1 r l)* algebraMap k A ((X.1 ^ n) l j)) :=
           sum_congr rfl fun l _=>by
             rw[hstep l,Matrix.mul_apply,sum_mul]
             exact sum_congr rfl fun r _=>by rw[Matrix.map_apply,mul_assoc]
       _=_:=by
           rw[sum_comm]
           rw[Matrix.mul_apply]
           refine sum_congr rfl fun r _ => ?_
           rw[← mul_sum,pow_succ',Matrix.map_apply,Matrix.mul_apply,map_sum]
           simp only [map_mul]
 have hinv_Cinv : ∀ (X:matLie),
     Cinv.map (invDer (derOf X)) = -(X.1.map (algebraMap k A)*Cinv):= fun X=>by
   let δ := invDer (derOf X)
   have h0 : Cinv.map δ * C+Cinv*C.map δ = 0:=by
     ext i j
     have hij:=congrArg δ (congrFun (congrFun hmulL i) j)
     have hr : δ ((1:Matrix (Fin d) (Fin d) A) i j)=0:=by
       rw[Matrix.one_apply];split_ifs <;> simp
     rw[hr,Matrix.mul_apply,map_sum] at hij
     simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,← sum_add_distrib]
     exact (sum_congr rfl fun l _=>by
       rw[δ.leibniz,smul_eq_mul,smul_eq_mul];ring).trans hij
   rw[hinv_C,← Matrix.mul_assoc,hmulL,one_mul] at h0
   have h1:=congrArg (· * Cinv) (eq_neg_of_add_eq_zero_left h0)
   rwa[Matrix.mul_assoc,hmulR,mul_one,neg_mul] at h1
 let unipLie : Submodule k (Matrix (Fin d) (Fin d) k) :=
   { carrier:={Y | Y∈ matLie∧HasGap blk 1 Y}
     zero_mem':=⟨zero_mem matLie,q38 blk 1⟩
     add_mem':= fun ha hb=>⟨add_mem ha.1 hb.1,q40 blk ha.2 hb.2⟩
     smul_mem':= fun c _ ha=>⟨matLie.smul_mem c ha.1,q42 blk c ha.2⟩ }
 let unipGrp : Subgroup (Pt k A) :=
   { carrier:={u:Pt k A | HasGap blk 1 (C.map u.hom - 1)}
     one_mem':=by
       change HasGap blk 1 (C.map (1:Pt k A).hom - 1)
       rw[hpt_one_C,sub_self];exact q38 blk 1
     mul_mem':= fun {u v} hu hv=>by
       change HasGap blk 1 (C.map (u* v).hom - 1)
       have hid : C.map (u* v).hom - 1 =
           (C.map u.hom - 1)*C.map v.hom+(C.map v.hom - 1):=by
         rw[hpt_mul_C,sub_mul,one_mul,sub_add_sub_cancel]
       rw[hid];exact q40 blk (q44 blk hu (hpt_gap v)) hv
     inv_mem':= fun {u} hu=>by
       change HasGap blk 1 (C.map u⁻¹.hom - 1)
       have hid : C.map u⁻¹.hom - 1 = -(C.map u⁻¹.hom*(C.map u.hom - 1)):=by
         rw[mul_sub,hpt_mulL,mul_one,neg_sub]
       rw[hid,← neg_one_smul k]
       exact q42 blk (-1 : k) (q44 blk (hpt_gap u⁻¹) hu) }
 have hunip_norm : unipGrp.Normal:=⟨fun u hu g=>by
   change HasGap blk 1 (C.map (g*u* g⁻¹).hom - 1)
   have hid : C.map (g*u* g⁻¹).hom - 1=C.map g.hom*(C.map u.hom - 1)*C.map g⁻¹.hom:=by
     rw[hpt_mul_C,hpt_mul_C,mul_sub,sub_mul,mul_one,hpt_mulR]
   rw[hid]
   exact q44 blk (q44 blk (hpt_gap g) hu) (hpt_gap g⁻¹)⟩
 have hunip_nilp : ∀ Y : unipLie,IsLocNilp (invDer (derOf ⟨Y.1,Y.2.1⟩)):= fun Y =>
   q56 _ hadj (by
     rintro _ ⟨⟨i,j⟩,rfl⟩
     refine ⟨m,?_⟩
     rw[hinv_pow_C,q47 blk Y.2.2]
     have h0 : (0:Matrix (Fin d) (Fin d) k).map (algebraMap k A)=0:=by ext;simp
     rw[h0,mul_zero];rfl)
 let expAuto (Y:unipLie) : A →ₐ[k] A:=expDer (invDer (derOf ⟨Y.1,Y.2.1⟩)) (hunip_nilp Y)
 let expPt (Y:unipLie) : Pt k A:=⟨ε.comp (expAuto Y)⟩
 have hexpAuto_C : ∀ (Y:unipLie),
     C.map (expAuto Y)=C*(truncExp k m Y.1).map (algebraMap k A):= fun Y=>by
   ext i j;rw[Matrix.map_apply]
   have hkill : ((invDer (derOf ⟨Y.1,Y.2.1⟩)).toLinearMap ^ m) (C i j)=0:=by
     rw[hinv_pow_C,q47 blk Y.2.2]
     have h0 : (0:Matrix (Fin d) (Fin d) k).map (algebraMap k A)=0:=by ext;simp
     rw[h0,mul_zero];rfl
   rw[q58 _ _ _ hkill]
   simp_rw[hinv_pow_C]
   rw[Matrix.mul_apply]
   simp only [truncExp,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
     smul_eq_mul,map_sum,map_mul,mul_sum]
   rw[sum_comm]
   refine sum_congr rfl fun r _ => ?_
   rw[Matrix.mul_apply,smul_sum]
   refine sum_congr rfl fun l _ => ?_
   rw[Matrix.map_apply,smul_def];ring
 have hexpPt_C : ∀ Y : unipLie,C.map (expPt Y).hom=truncExp k m Y.1:= fun Y=>by
   ext i j
   change ε ((expAuto Y) (C i j))=(truncExp k m Y.1) i j
   have hij:=congrArg ε (congrFun (congrFun (hexpAuto_C Y) i) j)
   rw[Matrix.map_apply,Matrix.mul_apply,map_sum] at hij
   refine hij.trans ?_
   have hterm : ∀ x : Fin d,ε (C i x*((truncExp k m Y.1).map (algebraMap k A)) x j) =
       if i=x then (truncExp k m Y.1) x j else 0:= fun x=>by
     rw[map_mul,hcounit i x,Matrix.map_apply,AlgHom.commutes,Matrix.one_apply]
     split_ifs <;> simp
   simp_rw[hterm];simp
 have hexp_rTrans : ∀ Y : unipLie,rightTrans (expPt Y).hom=expAuto Y:= fun Y=>by
   apply AlgHom.ext;intro a
   have htop : AlgHom.equalizer (rightTrans (expPt Y).hom) (expAuto Y) = ⊤ :=
     top_unique (hadj ▸ Algebra.adjoin_le (by
       rintro _ ⟨⟨i,j⟩,rfl⟩
       change rightTrans (expPt Y).hom (C i j)=(expAuto Y) (C i j)
       rw[hrTrans_C,show (expAuto Y) (C i j)=(C*(truncExp k m Y.1).map (algebraMap k A)) i j from congrFun (congrFun (hexpAuto_C Y) i) j,Matrix.mul_apply]
       refine sum_congr rfl fun l _ => ?_
       have hl:=congrFun (congrFun (hexpPt_C Y) l) j
       rw[Matrix.map_apply] at hl
       rw[hl,Matrix.map_apply,smul_def,mul_comm]))
   exact (show a∈AlgHom.equalizer _ _ from htop.symm ▸ Algebra.mem_top)
 have hexpPt_mem : ∀ Y : unipLie,expPt Y∈unipGrp:= fun Y=>by
   change HasGap blk 1 (C.map (expPt Y).hom - 1)
   rw[hexpPt_C]
   rcases Nat.exists_eq_succ_of_ne_zero hm_pos.ne' with ⟨m',hm'⟩
   rw[show truncExp k m Y.1 - 1 =
       ∑ l∈Finset.range m',(((l+1).factorial : k)⁻¹)•Y.1 ^ (l+1) by
     unfold truncExp;rw[hm',sum_range_succ',pow_zero,Nat.factorial_zero,
       cast_one,inv_one,one_smul,add_sub_cancel_right]]
   intro i j hij;simp only [Matrix.sum_apply,Matrix.smul_apply]
   exact sum_eq_zero fun r _=>by
     rw[q43 blk (show 1≤(r+1)*1 by omega) (q46 blk Y.2.2 (r+1)) i j hij,
       smul_zero]
 have hexpPt_surj : ∀ u : unipGrp,∃ Y : unipLie,expPt Y=u.1:= fun u=>by
   let M : Matrix (Fin d) (Fin d) k:=C.map u.1.hom - 1
   have hM_gap : HasGap blk 1 M:=u.2
   let Y : Matrix (Fin d) (Fin d) k:=truncLog k m M
   have hY_gap : HasGap blk 1 Y:= fun i j hij=>by
     unfold Y truncLog;simp only [Matrix.sum_apply,Matrix.smul_apply]
     exact sum_eq_zero fun r _=>by
       rw[q43 blk (show 1≤(r+1)*1 by omega)
         (q46 blk hM_gap (r+1)) i j hij,smul_zero]
   have hM_nil : M ^ m=0:=q47 blk hM_gap
   have hY_nil : Y ^ m=0:=q52 m hM_nil
   have hexpY : truncExp k m Y=C.map u.1.hom:=by
     rw[q53 hm_pos hM_nil];simp[M]
   have hpow_u : ∀ r : ℕ,C.map (u.1 ^ r).hom=(C.map u.1.hom) ^ r:= fun r=>by
     induction r with
     | zero=>simp[hpt_one_C]
     | succ r ih=>rw[pow_succ,pow_succ,hpt_mul_C,ih]
   have hY_lie : Y∈ matLie:= fun P hP=>by
     by_cases hm1 : m=1
     · have hY0 : Y=0:=by simpa[hm1] using hY_nil
       rw[hY0,map_zero]
     have hm2 : 2≤ m:=by omega
     let q : Polynomial k:=MvPolynomial.aeval (fun p:Fin d × Fin d =>
       (truncExp k m ((Polynomial.X : Polynomial k)•Y.map Polynomial.C)) p.1 p.2) P
     have hq_ev : ∀ r : ℕ,q.eval (algebraMap k k (r:k))=0:= fun r=>by
       let evr : Polynomial k →ₐ[k] k:=Polynomial.aeval (r:k)
       change evr q=0
       have hcomp : evr.comp (MvPolynomial.aeval (fun p:Fin d × Fin d =>
           (truncExp k m ((Polynomial.X : Polynomial k)•Y.map Polynomial.C)) p.1 p.2)) =
           (u.1 ^ r).hom.comp evC:=by
         apply algHom_ext;intro p
         simp only [AlgHom.comp_apply,aeval_X,evC]
         have htr : evr ((truncExp k m
             ((Polynomial.X : Polynomial k)•Y.map Polynomial.C)) p.1 p.2) =
             (truncExp k m ((r:k)•Y)) p.1 p.2:=by
           have hpow : ∀ n : ℕ,
               (((Polynomial.X : Polynomial k)•Y.map Polynomial.C) ^ n).map evr =
                 ((r:k)•Y) ^ n:= fun n=>by
             induction n with
             | zero=>ext a b;simp[Matrix.one_apply,apply_ite evr]
             | succ n ih =>
               rw[pow_succ,pow_succ,← ih]
               ext a b;simp only [Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul,
                 Matrix.smul_apply,smul_eq_mul,evr,Polynomial.aeval_X,Polynomial.aeval_C,
                 Algebra.algebraMap_self,RingHom.id_apply]
           simp only [truncExp,Matrix.sum_apply,Matrix.smul_apply,map_sum,map_smul]
           exact sum_congr rfl fun n _=>congrArg (_ • ·)
             (congrFun (congrFun (hpow n) p.1) p.2)
         rw[htr,q50 hm_pos hY_nil r,hexpY,← hpow_u r,Matrix.map_apply]
       exact (congrArg (fun F=>F P) hcomp).trans (by
         change (u.1 ^ r).hom (evC P)=0;rw[show evC P=0 from hP,map_zero])
     have hq0 : q=0:=q54 (k:=k) hq_ev
     have hc1:=q82 (k:=k) (R:=k) hm2 Y (truncExp k m)
       (fun _=>rfl) P
     change q.coeff 1=dAtOne P Y at hc1
     rw[hq0,coeff_zero] at hc1;exact hc1.symm
   exact ⟨⟨Y,hY_lie,hY_gap⟩,hpt_ext (by rw[hexpPt_C,hexpY])⟩
 let R₀ : Subalgebra k A :=
   { carrier:={a:A | ∀ u : unipGrp,rightTrans u.1.hom a= a}
     zero_mem':= fun _=>map_zero _
     one_mem':= fun _=>map_one _
     add_mem':= fun ha hb u=>by rw[map_add,ha u,hb u]
     mul_mem':= fun ha hb u=>by rw[map_mul,ha u,hb u]
     algebraMap_mem':= fun c _=>AlgHom.commutes _ c }
 have hmem_R₀_iff : ∀ a : A,a∈R₀ ↔
     ∀ Y : unipLie,invDer (derOf ⟨Y.1,Y.2.1⟩) a=0:= fun a=>by
   constructor
   · intro ha Y
     let δ := invDer (derOf ⟨Y.1,Y.2.1⟩)
     obtain ⟨M₀,hM₀⟩:=hunip_nilp Y a
     let M:= max M₀ 2
     have hM : (δ.toLinearMap ^ M) a=0 :=
       q55 δ hM₀ (le_max_left _ _)
     let q : Polynomial A:=∑ j∈Finset.range M,
       Polynomial.monomial j (((j.factorial : k)⁻¹)•(δ.toLinearMap ^ j) a) - Polynomial.C a
     have hq_ev : ∀ r : ℕ,q.eval (algebraMap k A (r:k))=0:= fun r=>by
       let rY : unipLie:=(r:k)•Y
       have hrδ : invDer (derOf ⟨rY.1,rY.2.1⟩)=(r:k) • δ := by
         have : (⟨rY.1,rY.2.1⟩ : matLie)=(r:k)•⟨Y.1,Y.2.1⟩:=rfl
         rw[this,hderOf_lin_smul,q89]
       have hrM : ((invDer (derOf ⟨rY.1,rY.2.1⟩)).toLinearMap ^ M) a=0:=by
         rw[hrδ];change (((r:k) • δ.toLinearMap) ^ M) a=0
         rw[smul_pow,LinearMap.smul_apply,hM,smul_zero]
       have hfix : expAuto rY a= a:=by
         rw[← hexp_rTrans rY];exact ha ⟨expPt rY,hexpPt_mem rY⟩
       rw[q58 _ _ _ hrM] at hfix
       simp only [q,Polynomial.eval_sub,eval_C,Polynomial.eval_finsetSum,
         Polynomial.eval_monomial]
       apply sub_eq_zero.mpr;conv_rhs=>rw[← hfix]
       refine sum_congr rfl fun j _ => ?_
       have hj : ((invDer (derOf ⟨rY.1,rY.2.1⟩)).toLinearMap ^ j) a =
           ((r:k) ^ j)•(δ.toLinearMap ^ j) a:=by
         rw[hrδ];change (((r:k) • δ.toLinearMap) ^ j) a=_;rw[smul_pow];rfl
       rw[hj,← map_pow,mul_comm,← smul_def,smul_comm]
     have hq0:=congrArg (fun p:Polynomial A=>p.coeff 1)
       (q54 (k:=k) hq_ev)
     simp only [q,coeff_zero,coeff_sub,Polynomial.coeff_C_of_ne_zero
       one_ne_zero,sub_zero,finsetSum_coeff,coeff_monomial] at hq0
     rw[sum_eq_single 1 (fun j _ hj=>if_neg hj)
       (fun h=>absurd (mem_range.mpr (show 1 < M by omega)) h)] at hq0
     simpa using hq0
   · intro hY u
     obtain ⟨Y,hYu⟩:=hexpPt_surj u
     rw[← hYu,hexp_rTrans]
     have h1 : ((invDer (derOf ⟨Y.1,Y.2.1⟩)).toLinearMap ^ 1) a=0:=by simpa using hY Y
     rw[q58 _ _ _ h1];simp
 let uGap (w:ℕ) : Submodule k (Matrix (Fin d) (Fin d) k) :=
   { carrier:={Y | Y∈ matLie∧HasGap blk (w+1) Y}
     zero_mem':=⟨zero_mem matLie,q38 blk _⟩
     add_mem':= fun ha hb=>⟨add_mem ha.1 hb.1,q40 blk ha.2 hb.2⟩
     smul_mem':= fun c _ ha=>⟨matLie.smul_mem c ha.1,q42 blk c ha.2⟩ }
 let invSub (V:Submodule k (Matrix (Fin d) (Fin d) k)) (hV:V≤unipLie) : Subalgebra k A :=
   { carrier:={a:A | ∀ Y : Matrix (Fin d) (Fin d) k,(hY:Y∈V) →
       invDer (derOf ⟨Y,(hV hY).1⟩) a=0}
     zero_mem':= fun _ _=>map_zero _
     one_mem':= fun _ _=>Derivation.map_one_eq_zero _
     add_mem':= fun ha hb Y hY=>by rw[map_add,ha Y hY,hb Y hY,add_zero]
     mul_mem':= fun ha hb Y hY=>by
       rw[Derivation.leibniz,ha Y hY,hb Y hY,smul_zero,smul_zero,add_zero]
     algebraMap_mem':= fun c _ _=>Derivation.map_algebraMap _ c }
 have huGap_le : ∀ w : ℕ,uGap w≤unipLie:= fun w _ h =>
   ⟨h.1,q43 blk (Nat.succ_pos w) h.2⟩
 have hslice_level : ∀ (w:ℕ) (kdim:ℕ) (V:Submodule k (Matrix (Fin d) (Fin d) k))
     (hVlow:uGap (w+1)≤V) (hVhi:V≤uGap w),
     finrank k (uGap w) - finrank k V≤kdim →
     (∃ (s:ℕ) (y:Fin s→A),(∀ t,y t∈I) ∧
       ∀ a : A,∃! p : MvPolynomial (Fin s) (invSub V (hVhi.trans (huGap_le w))),
         MvPolynomial.eval₂ (algebraMap _ A) y p= a) →
     ∃ (s:ℕ) (y:Fin s→A),(∀ t,y t∈I) ∧
       ∀ a : A,∃! p : MvPolynomial (Fin s) (invSub (uGap w) (huGap_le w)),
         MvPolynomial.eval₂ (algebraMap _ A) y p= a:=by
   intro w kdim;induction kdim with
   | zero =>
     intro V _ hVhi h0 hex
     have heq : V=uGap w:=Submodule.eq_of_le_of_finrank_eq hVhi
       (by have:=Submodule.finrank_mono hVhi;omega)
     subst heq;exact hex
   | succ kdim ihk =>
     intro V hVlow hVhi hk ⟨s,y,hyI,hbij⟩
     by_cases hsub : ∀ Z∈uGap w,Z∈V
     · have heq : V=uGap w:= le_antisymm hVhi hsub
       subst heq;exact ⟨s,y,hyI,hbij⟩
     push Not at hsub
     obtain ⟨Z,hZw,hZnV⟩:=hsub
     let W:=w+1
     have hW_pos : 0 < W:=Nat.succ_pos w
     let trW : Matrix (Fin d) (Fin d) k →ₗ[k] Matrix (Fin d) (Fin d) k :=
       { toFun:= fun X i j=>if (blk j:ℕ)=(blk i:ℕ)+W then X i j else 0
         map_add':= fun X Y=>by
           ext i j;change (if _ then X i j+Y i j else 0) =
             (if _ then X i j else 0)+(if _ then Y i j else 0)
           split_ifs <;> simp
         map_smul':= fun c X=>by
           ext i j;change (if _ then c*X i j else 0)=c*(if _ then X i j else 0)
           split_ifs <;> simp }
     let TV : Submodule k (Matrix (Fin d) (Fin d) k):=V.map trW
     have htrZ_not : trW Z ∉ TV:=by
       rintro ⟨Y,hYV,hYZ⟩
       apply hZnV
       have hdiff : Z - Y∈uGap (w+1):=⟨sub_mem hZw.1 (hVhi hYV).1,fun i j hij=>by
         by_cases hlt : (blk j:ℕ) < (blk i:ℕ)+W
         · change Z i j - Y i j=0
           rw[hZw.2 i j hlt,(hVhi hYV).2 i j hlt,sub_self]
         · have heq : (blk j:ℕ)=(blk i:ℕ)+W:=by omega
           have hc:=congrFun (congrFun hYZ i) j
           change (if (blk j:ℕ)=(blk i:ℕ)+W then Y i j else 0) =
             (if (blk j:ℕ)=(blk i:ℕ)+W then Z i j else 0) at hc
           rw[if_pos heq,if_pos heq] at hc
           change Z i j - Y i j=0
           exact sub_eq_zero.mpr hc.symm⟩
       exact (sub_add_cancel Z Y) ▸ add_mem (hVlow hdiff) hYV
     let qZ : Matrix (Fin d) (Fin d) k ⧸ TV:=TV.mkQ (trW Z)
     have hqZ_ne : qZ≠0:= fun h=>htrZ_not ((Submodule.Quotient.mk_eq_zero TV).mp h)
     let bQ:=ofVectorSpace k (Matrix (Fin d) (Fin d) k ⧸ TV)
     obtain ⟨idx,hidx⟩ : ∃ idx,bQ.coord idx qZ≠0:=by
       by_contra hall;push Not at hall;apply hqZ_ne
       apply bQ.repr.injective;rw[map_zero];ext idx;exact hall idx
     let φ : Module.Dual k (Matrix (Fin d) (Fin d) k) :=
       ((bQ.coord idx qZ)⁻¹)•((bQ.coord idx).comp TV.mkQ)
     have hφZ : φ (trW Z)=1:=inv_mul_cancel₀ hidx
     have hφV : ∀ Y∈V,φ (trW Y)=0:= fun Y hY=>by
       change (bQ.coord idx qZ)⁻¹ * bQ.coord idx (TV.mkQ (trW Y))=0
       have hm0 : TV.mkQ (trW Y)=0:=(Submodule.Quotient.mk_eq_zero TV).mpr ⟨Y,hY,rfl⟩
       rw[hm0,map_zero,mul_zero]
     let zElem (i j:Fin d) : A:=∑ l : Fin d,if blk l=blk i then Cinv i l*C l j else 0
     let z0 : A:=∑ i : Fin d,∑ j : Fin d,
       (if (blk j:ℕ)=(blk i:ℕ)+W then φ (Matrix.single i j 1) else 0)•zElem i j
     have hz0_I : z0∈I:=by
       change ε z0=0
       simp only [z0,zElem,map_sum,map_smul,smul_eq_mul]
       refine sum_eq_zero fun i _=>sum_eq_zero fun j _ => ?_
       split_ifs with hij
       · suffices h0 : ∑ x : Fin d,ε (if blk x=blk i then Cinv i x*C x j else 0)=0 by
           rw[h0,mul_zero]
         refine sum_eq_zero fun l _ => ?_
         split_ifs with hli
         · have hlj : l≠j:= fun h=>by subst h;rw[hli] at hij;omega
           rw[map_mul,hcounit l j,one_apply_ne hlj,mul_zero]
         · exact map_zero ε
       · simp
     have hz0_der : ∀ X : Matrix (Fin d) (Fin d) k,(hX:X∈uGap w) →
         invDer (derOf ⟨X,hX.1⟩) z0= algebraMap k A (φ (trW X)):= fun X hX=>by
       let δ := invDer (derOf ⟨X,hX.1⟩)
       have hze : ∀ i j : Fin d,(blk j:ℕ)=(blk i:ℕ)+W →
           δ (zElem i j)= algebraMap k A (X i j):= fun i j hij=>by
         have hCinv0 : ∀ l : Fin d,blk l=blk i → δ (Cinv i l)=0:= fun l hli=>by
           change (Cinv.map δ) i l=0
           rw[hinv_Cinv ⟨X,hX.1⟩,Matrix.neg_apply,Matrix.mul_apply,neg_eq_zero]
           refine sum_eq_zero fun r _ => ?_
           by_cases hr : (blk r:ℕ) < (blk i:ℕ)+W
           · change algebraMap k A (X i r)*Cinv r l=0;rw[hX.2 i r hr,map_zero,zero_mul]
           · rw[hgapCinv r l (by rw[hli];omega),mul_zero]
         have hC_step : ∀ l : Fin d,blk l=blk i →
             δ (C l j)=∑ r : Fin d,
               if blk r=blk i then C l r* algebraMap k A (X r j) else 0:= fun l hli=>by
           change (C.map δ) l j=_
           rw[hinv_C ⟨X,hX.1⟩,Matrix.mul_apply]
           refine sum_congr rfl fun r _ => ?_
           rw[Matrix.map_apply]
           by_cases hri : blk r=blk i
           · rw[if_pos hri]
           · rw[if_neg hri]
             have hne : (blk r:ℕ)≠(blk i:ℕ):= fun h=>hri (Fin.ext h)
             by_cases hlt : (blk r:ℕ) < (blk i:ℕ)
             · rw[hgapC l r (by rw[hli];exact hlt),zero_mul]
             · change C l r* algebraMap k A (X r j)=0;rw[hX.2 r j (by omega),map_zero,mul_zero]
         have hdiag_id : ∀ r : Fin d,blk r=blk i →
             (∑ l : Fin d,if blk l=blk i then Cinv i l*C l r else 0) =
               (1:Matrix (Fin d) (Fin d) A) i r:= fun r hri=>by
           rw[← hmulL,Matrix.mul_apply]
           refine sum_congr rfl fun l _ => ?_
           by_cases hli : blk l=blk i
           · rw[if_pos hli]
           · rw[if_neg hli]
             have hne : (blk l:ℕ)≠(blk i:ℕ):= fun h=>hli (Fin.ext h)
             by_cases hlt : (blk l:ℕ) < (blk i:ℕ)
             · rw[hgapCinv i l hlt,zero_mul]
             · rw[hgapC l r (by rw[hri];omega),mul_zero]
         dsimp only [zElem];rw[map_sum]
         have h1 : ∑ l : Fin d,δ (if blk l=blk i then Cinv i l*C l j else 0) =
             ∑ l : Fin d,∑ r : Fin d,
               (if blk l=blk i then Cinv i l*C l r else 0) *
               (if blk r=blk i then algebraMap k A (X r j) else 0) :=
           sum_congr rfl fun l _=>by
             by_cases hli : blk l=blk i
             · rw[if_pos hli,δ.leibniz,hCinv0 l hli,smul_zero,add_zero,smul_eq_mul,
                 hC_step l hli,mul_sum]
               exact sum_congr rfl fun r _=>by
                 by_cases hri : blk r=blk i <;> simp[hli,hri,mul_assoc]
             · simp[hli]
         rw[h1,sum_comm]
         simp_rw[← sum_mul]
         rw[sum_eq_single i]
         · rw[if_pos rfl,hdiag_id i rfl,one_apply_eq,one_mul]
         · intro r _ hri
           by_cases hrb : blk r=blk i
           · rw[if_pos hrb,hdiag_id r hrb,one_apply_ne (Ne.symm hri),zero_mul]
           · rw[if_neg hrb,mul_zero]
         · intro h;exact absurd (mem_univ i) h
       change δ z0=_
       have htrX : trW X=∑ i : Fin d,∑ j : Fin d,
           (if (blk j:ℕ)=(blk i:ℕ)+W then X i j else 0)•Matrix.single i j (1:k):=by
         ext a b
         change (if (blk b:ℕ)=(blk a:ℕ)+W then X a b else 0)=_
         simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.single,Matrix.of_apply,
           smul_eq_mul,mul_ite,mul_one,mul_zero]
         rw[sum_eq_single a (fun i _ hi=>sum_eq_zero fun j _ =>
             if_neg fun h=>hi h.1) (fun h=>absurd (mem_univ a) h),
           sum_eq_single b (fun j _ hj=>if_neg fun h=>hj h.2)
             (fun h=>absurd (mem_univ b) h),
           if_pos (And.intro rfl rfl)]
       rw[htrX,map_sum];simp_rw[map_sum,map_smul,smul_eq_mul]
       exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by
         by_cases hij : (blk j:ℕ)=(blk i:ℕ)+W
         · rw[if_pos hij,if_pos hij,δ.map_smul,hze i j hij,smul_def,map_mul,mul_comm]
         · simp[hij]
     let B₁:=invSub V (hVhi.trans (huGap_le w))
     let V' : Submodule k (Matrix (Fin d) (Fin d) k):=V ⊔ Submodule.span k {Z}
     have hV'hi : V'≤uGap w:=sup_le hVhi (Submodule.span_le.mpr (by simp[hZw]))
     have hV'low : uGap (w+1)≤V':=hVlow.trans le_sup_left
     let B₀:=invSub V' (hV'hi.trans (huGap_le w))
     have hB : B₀≤B₁:= fun a ha Y hY=>ha Y (Submodule.mem_sup_left hY)
     let δZ:=invDer (derOf ⟨Z,hZw.1⟩)
     have hδZ_pres : ∀ b : B₁,δZ b.1∈B₁:= fun b Y hY=>by
       let δY:=invDer (derOf ⟨Y,(hVhi hY).1⟩)
       have hcomm_mem : Y*Z - Z*Y∈uGap (w+1):=by
         have hbr:=(hlie_bracket ⟨Y,(hVhi hY).1⟩ ⟨Z,hZw.1⟩).1
         refine ⟨hbr,q41 blk ?_ ?_⟩
         · exact q43 blk (show w+1+1≤W+W by omega)
             (q44 blk (hVhi hY).2 hZw.2)
         · exact q43 blk (show w+1+1≤W+W by omega)
             (q44 blk hZw.2 (hVhi hY).2)
       have hbr_eq:=(hlie_bracket ⟨Y,(hVhi hY).1⟩ ⟨Z,hZw.1⟩).2
       have hbr_zero : (⁅δY,δZ⁆ : Derivation k A A) b.1=0:=by
         rw[← q86,← hbr_eq];exact b.2 _ (hVlow hcomm_mem)
       change δY (δZ b.1)=0
       have : δY (δZ b.1) - δZ (δY b.1)=0:=hbr_zero
       rw[b.2 Y hY,map_zero,sub_zero] at this;exact this
     let δB₁ : Derivation k B₁ B₁ :=
       { toFun:= fun b=>⟨δZ b.1,hδZ_pres b⟩
         map_add':= fun a b=>Subtype.ext (map_add δZ a.1 b.1)
         map_smul':= fun c a=>Subtype.ext (δZ.map_smul c a.1)
         map_one_eq_zero':=Subtype.ext δZ.map_one_eq_zero
         leibniz':= fun a b=>Subtype.ext (δZ.leibniz a.1 b.1) }
     have hδB₁_nilp : IsLocNilp δB₁:= fun b=>by
       obtain ⟨N,hN⟩:=hunip_nilp ⟨Z,huGap_le w hZw⟩ b.1
       refine ⟨N,Subtype.ext ?_⟩
       have hpow : ∀ n : ℕ,((δB₁.toLinearMap ^ n) b).1=(δZ.toLinearMap ^ n) b.1:= fun n=>by
         induction n with
         | zero=>rfl
         | succ n ihn =>
           rw[pow_succ',pow_succ',mul_apply,mul_apply]
           change δZ ((δB₁.toLinearMap ^ n) b).1=_;rw[ihn];rfl
       rw[hpow,hN];rfl
     have hδB₁_ker : ∀ b : B₁,δB₁ b=0↔b.1∈B₀:= fun b=>by
       constructor
       · intro hb X hX
         rcases mem_sup.mp hX with ⟨Y,hY,U,hU,rfl⟩
         rcases Submodule.mem_span_singleton.mp hU with ⟨c,rfl⟩
         have hlin : derOf ⟨Y+c•Z,(hV'hi hX).1⟩ =
             derOf ⟨Y,(hVhi hY).1⟩+c•derOf ⟨Z,hZw.1⟩:=by
           change derOf ((⟨Y,(hVhi hY).1⟩ : matLie)+c•⟨Z,hZw.1⟩)=_
           rw[hderOf_lin_add,hderOf_lin_smul]
         rw[hlin,q88,q89]
         change invDer (derOf ⟨Y,(hVhi hY).1⟩) b.1+c • δZ b.1=0
         rw[b.2 Y hY,show δZ b.1=0 from congrArg Subtype.val hb,smul_zero,add_zero]
       · intro hb;exact Subtype.ext (hb Z (Submodule.mem_sup_right (Submodule.mem_span_singleton_self Z)))
     let zB₁ : B₁:=⟨z0,fun Y hY=>by
       rw[hz0_der Y (hVhi hY),hφV Y hY,map_zero]⟩
     have hzB₁_δ : δB₁ zB₁=1:=Subtype.ext (by
       change δZ z0=1;rw[hz0_der Z hZw,hφZ,map_one])
     obtain ⟨y',hy'I,hbij'⟩ :=
       q60 I hB y hyI hbij δB₁ hδB₁_nilp hδB₁_ker zB₁ hz0_I hzB₁_δ
     have hlt : V < V':= lt_of_le_of_ne le_sup_left
       (fun h=>hZnV (h.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self Z)))
     have hfr_lt:=Submodule.finrank_lt_finrank_of_lt hlt
     have hfr_le:=Submodule.finrank_mono hV'hi
     exact ihk V' hV'low hV'hi (by omega) ⟨s+1,y',hy'I,hbij'⟩
 have hslice_all : ∀ j≤ m,∃ (s:ℕ) (y:Fin s→A),(∀ t,y t∈I) ∧
     ∀ a : A,∃! p : MvPolynomial (Fin s) (invSub (uGap (m - j)) (huGap_le (m - j))),
       MvPolynomial.eval₂ (algebraMap _ A) y p= a:=by
   intro j;induction j with
   | zero =>
     intro _
     simp only [Nat.sub_zero]
     refine ⟨0,Fin.elim0,fun t=>Fin.elim0 t,fun a => ?_⟩
     have ha_mem : a∈invSub (uGap m) (huGap_le m):= fun Y hY=>by
       have hY0 : Y=0:=by ext i l;exact hY.2 i l (by have:=(blk l).2;omega)
       have hD0 : derOf ⟨Y,hY.1⟩=0:=by
         subst hY0
         simpa using hderOf_lin_smul (0:k) (0:matLie)
       rw[hD0,q90];rfl
     refine ⟨MvPolynomial.C ⟨a,ha_mem⟩,by simp,fun q hq => ?_⟩
     have hqc : q=MvPolynomial.C (MvPolynomial.coeff 0 q):=by
       ext α;rw[show α = 0 from Subsingleton.elim α 0,MvPolynomial.coeff_C,if_pos rfl]
     rw[hqc] at hq ⊢;congr 1;apply Subtype.ext;simpa using hq
   | succ j ihj =>
     intro hj
     obtain ⟨s,y,hyI,hbij⟩:=ihj (by omega)
     have hsub_eq : m - j=(m - (j+1))+1:=by omega
     rw[hsub_eq] at hbij
     exact hslice_level (m - (j+1)) _ (uGap ((m - (j+1))+1)) le_rfl
       (fun Y hY=>⟨hY.1,q43 blk (by omega) hY.2⟩) le_rfl ⟨s,y,hyI,hbij⟩
 obtain ⟨sSlice,ySlice,hySliceI,hbij_raw⟩:=hslice_all m le_rfl
 have hR₀_eq_inv : invSub (uGap (m - m)) (huGap_le (m - m))=R₀:=by
   ext a;simp only [Nat.sub_self,hmem_R₀_iff]
   exact ⟨fun h Y=>h Y.1 Y.2,fun h Y hY=>h ⟨Y,hY⟩⟩
 have hSlice : ∀ a : A,∃! p : MvPolynomial (Fin sSlice) R₀,
     MvPolynomial.eval₂ (algebraMap R₀ A) ySlice p= a:=by
   rw[← hR₀_eq_inv];exact hbij_raw
 let evSlice : MvPolynomial (Fin sSlice) R₀ →+* A :=
   MvPolynomial.eval₂Hom (algebraMap R₀ A) ySlice
 have hevSlice_bij : Bijective evSlice :=
   ⟨fun p₁ p₂ h=>(hSlice (evSlice p₂)).unique h rfl,
    fun a=>⟨_,(hSlice a).exists.choose_spec⟩⟩
 let eqSlice : MvPolynomial (Fin sSlice) R₀ ≃+* A:=RingEquiv.ofBijective evSlice hevSlice_bij
 let constHom : MvPolynomial (Fin sSlice) R₀ →+* R₀:=MvPolynomial.eval₂Hom (RingHom.id R₀) 0
 let π₀ : A →ₐ[k] R₀ :=
   { toRingHom:=constHom.comp eqSlice.symm.toRingHom
     commutes':= fun c=>by
       have hsc : eqSlice.symm (algebraMap k A c)=MvPolynomial.C (algebraMap k R₀ c) :=
         eqSlice.injective (by rw[eqSlice.apply_symm_apply];simp[eqSlice,evSlice])
       change constHom (eqSlice.symm (algebraMap k A c))= algebraMap k R₀ c
       rw[hsc];simp[constHom] }
 have hπ₀_id : ∀ r : R₀,π₀ r.1=r:= fun r=>by
   have hsr : eqSlice.symm r.1=MvPolynomial.C r :=
     eqSlice.injective (by rw[eqSlice.apply_symm_apply];simp[eqSlice,evSlice])
   change constHom (eqSlice.symm r.1)=r;rw[hsr];simp[constHom]
 have hπ₀_counit : ∀ a : A,ε (π₀ a).1 = ε a:= fun a=>by
   obtain ⟨p,rfl⟩:=hevSlice_bij.2 a
   have hsp : eqSlice.symm (evSlice p)=p:=eqSlice.symm_apply_apply p
   change ε (constHom (eqSlice.symm (evSlice p))).1 = ε (evSlice p)
   rw[hsp]
   have h1 : ε.toRingHom.comp (R₀.val.toRingHom.comp constHom) = ε.toRingHom.comp evSlice:=by
     apply MvPolynomial.ringHom_ext
     · intro r;simp[constHom,evSlice]
     · intro t;simp only [RingHom.comp_apply,constHom,evSlice,MvPolynomial.eval₂Hom_X',
         Pi.zero_apply,map_zero]
       exact (show ε (ySlice t)=0 from hySliceI t).symm
   exact congrArg (fun F=>F p) h1
 have hR₀_ft : FiniteType k R₀ :=
   FiniteType.of_surjective π₀ (fun r=>⟨r.1,hπ₀_id r⟩)
 have hR₀_noeth : IsNoetherianRing R₀:=FiniteType.isNoetherianRing k R₀
 have hmem_R₀_pt : ∀ a : A,a∈R₀↔∀ (g:Pt k A) (u:unipGrp),
     (g*u.1).hom a= g.hom a:= fun a =>
   ⟨fun ha g u=>by rw[← q12 g u.1 a,ha u],
    fun h u=>sub_eq_zero.mp <| hsepA _ fun gh=>by
      let g : Pt k A:=⟨gh⟩
      change g.hom (rightTrans u.1.hom a - a)=0
      rw[map_sub,q12,h g u,sub_self]⟩
 have hR₀_anti : ∀ r : R₀,HopfAlgebra.antipode k r.1∈R₀:= fun r =>
   (hmem_R₀_pt _).mpr fun g u=>by
     let u' : Pt k A:= g*u.1⁻¹ * g⁻¹
     have hu' : u'∈unipGrp:=hunip_norm.conj_mem u.1⁻¹ (unipGrp.inv_mem u.2) g
     change (g*u.1)⁻¹.hom r.1= g⁻¹.hom r.1
     have hgrp : (g*u.1)⁻¹ = g⁻¹ * u':=by simp[u',mul_assoc]
     rw[hgrp];exact (hmem_R₀_pt r.1).mp r.2 g⁻¹ ⟨u',hu'⟩
 have hR₀_conj_fix : ∀ (u:unipGrp) (r:R₀),conjAction u.1.hom r.1=r.1:= fun u r =>
   sub_eq_zero.mp <| hsepA _ fun gh=>by
     let g : Pt k A:=⟨gh⟩
     change g.hom (conjAction u.1.hom r.1 - r.1)=0
     rw[map_sub,q19]
     let u' : Pt k A:=(g⁻¹ * u.1⁻¹ * g)*u.1
     have hu' : u'∈unipGrp:=unipGrp.mul_mem
       (by simpa[mul_assoc] using hunip_norm.conj_mem u.1⁻¹ (unipGrp.inv_mem u.2) g⁻¹) u.2
     have hgrp : u.1⁻¹ * g*u.1= g*u':=by simp[u',mul_assoc]
     rw[hgrp,(hmem_R₀_pt r.1).mp r.2 g ⟨u',hu'⟩,sub_self]
 have hR₀_comul : ∀ r : R₀,
     Algebra.TensorProduct.map R₀.val R₀.val
       (Algebra.TensorProduct.map π₀ π₀ (Coalgebra.comul (R:=k) r.1)) =
     Coalgebra.comul (R:=k) r.1:= fun r=>by
   let p : A →ₗ[k] A:=(R₀.val.comp π₀).toLinearMap
   have hp_fix : ∀ a : A,a∈R₀→ p a= a:= fun a ha =>
     congrArg Subtype.val (hπ₀_id ⟨a,ha⟩)
   let t : A ⊗[k] A:=Coalgebra.comul (R:=k) r.1
   have ht_right : ∀ u : unipGrp,(rightTrans u.1.hom).toLinearMap.lTensor A t=t:= fun u =>
     (q15 u.1 r.1).symm.trans (congrArg Coalgebra.comul (r.2 u))
   have ht_left : ∀ u : unipGrp,(rightTrans u.1.hom).toLinearMap.rTensor A t=t:= fun u=>by
     apply sub_eq_zero.mp
     refine q75 hsepA fun gh hh => ?_
     let g : Pt k A:=⟨gh⟩;let h : Pt k A:=⟨hh⟩
     let ev:=Algebra.TensorProduct.lift gh hh (fun _ _=>Commute.all _ _)
     rw[map_sub];apply sub_eq_zero.mpr
     have hk : ev.toLinearMap ∘ₗ (rightTrans u.1.hom).toLinearMap.rTensor A =
         (Algebra.TensorProduct.lift (g*u.1).hom h.hom
           (fun _ _=>Commute.all _ _)).toLinearMap:=by
       apply TensorProduct.ext';intro a b
       change gh (rightTrans u.1.hom a)*hh b=(g*u.1).hom a*h.hom b
       rw[q12 g u.1 a]
     exact (congrArg (fun F=>F t) hk).trans (by
       change ((g*u.1)*h).hom r.1=(g*h).hom r.1
       let u' : Pt k A:=h⁻¹ * u.1*h
       have hu' : u'∈unipGrp:=by
         have:=hunip_norm.conj_mem u.1 u.2 h⁻¹;simpa[u',mul_assoc] using this
       rw[show g*u.1*h=(g*h)*u' by simp[u',mul_assoc]]
       exact (hmem_R₀_pt r.1).mp r.2 (g*h) ⟨u',hu'⟩)
   have hp_left : p.rTensor A t=t:=by
     apply sub_eq_zero.mp;refine q73 fun ψ => ?_
     rw[map_sub,map_sub];apply sub_eq_zero.mpr
     have hsw : ∀ f : A →ₗ[k] A,
         (TensorProduct.rid k A).toLinearMap ∘ₗ ψ.lTensor A ∘ₗ f.rTensor A =
           f ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ ψ.lTensor A:= fun f=>by
       apply TensorProduct.ext';intro a b;simp
     change ((TensorProduct.rid k A).toLinearMap ∘ₗ ψ.lTensor A ∘ₗ p.rTensor A) t=_
     rw[hsw p,LinearMap.comp_apply]
     refine hp_fix _ fun u => ?_
     have h0:=congrArg ((TensorProduct.rid k A).toLinearMap ∘ₗ ψ.lTensor A) (ht_left u)
     exact (congrArg (fun F=>F t) (hsw (rightTrans u.1.hom).toLinearMap)).symm.trans h0
   have hp_right : p.lTensor A t=t:=by
     apply sub_eq_zero.mp;refine q74 fun ψ => ?_
     rw[map_sub,map_sub];apply sub_eq_zero.mpr
     have hsw : ∀ f : A →ₗ[k] A,
         (TensorProduct.lid k A).toLinearMap ∘ₗ ψ.rTensor A ∘ₗ f.lTensor A =
           f ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ ψ.rTensor A:= fun f=>by
       apply TensorProduct.ext';intro a b;simp
     change ((TensorProduct.lid k A).toLinearMap ∘ₗ ψ.rTensor A ∘ₗ p.lTensor A) t=_
     rw[hsw p,LinearMap.comp_apply]
     refine hp_fix _ fun u => ?_
     have h0:=congrArg ((TensorProduct.lid k A).toLinearMap ∘ₗ ψ.rTensor A) (ht_right u)
     exact (congrArg (fun F=>F t) (hsw (rightTrans u.1.hom).toLinearMap)).symm.trans h0
   have hcomp : ((Algebra.TensorProduct.map R₀.val R₀.val).comp
       (Algebra.TensorProduct.map π₀ π₀)).toLinearMap =
       p.rTensor A ∘ₗ p.lTensor A:=by
     apply TensorProduct.ext';intro a b;rfl
   change ((Algebra.TensorProduct.map R₀.val R₀.val).comp
     (Algebra.TensorProduct.map π₀ π₀)).toLinearMap t=t
   rw[hcomp,LinearMap.comp_apply,hp_right,hp_left]
 let instHopfR₀ : HopfAlgebra k R₀:=q101 R₀ π₀ hπ₀_id hR₀_anti hR₀_comul
 have hC_diag : ∀ i j : Fin d,blk i=blk j→C i j∈R₀:= fun i j hij u=>by
   rw[hrTrans_C,sum_eq_single j]
   · have hu0 : (C.map u.1.hom - 1) j j=0:=u.2 j j (by omega)
     have hu1 : u.1.hom (C j j)=1:=by
       simpa[one_apply_eq] using sub_eq_zero.mp hu0
     rw[hu1,one_smul]
   · intro l _ hlj
     by_cases hbl : blk l=blk j
     · have hu0 : (C.map u.1.hom - 1) l j=0:=u.2 l j (by rw[hbl];omega)
       have hu1 : u.1.hom (C l j)=0:=by
         simpa[one_apply_ne hlj] using sub_eq_zero.mp hu0
       rw[hu1,zero_smul]
     · have hne : (blk l:ℕ)≠(blk j:ℕ):= fun h=>hbl (Fin.ext h)
       by_cases hlt : (blk l:ℕ) < (blk j:ℕ)
       · rw[hgapC i l (by rw[hij];exact hlt),smul_zero]
       · have hu0 : (C.map u.1.hom - 1) l j=0:=u.2 l j (by omega)
         have hu1 : u.1.hom (C l j)=0:=by
           simpa[one_apply_ne hlj] using sub_eq_zero.mp hu0
         rw[hu1,zero_smul]
   · intro h;exact absurd (mem_univ j) h
 have hCinv_diag : ∀ i j : Fin d,blk i=blk j→Cinv i j∈R₀:= fun i j hij=>by
   rw[hCinv];exact hR₀_anti ⟨C i j,hC_diag i j hij⟩
 obtain ⟨resR₀,hresR₀_app,hresR₀_surj,hcounit_R₀⟩:=q153 k A R₀ π₀ hπ₀_id hR₀_anti hR₀_comul
 have hfaith_R₀ : ∀ D : PtDer k R₀,
     (∀ i j : Fin d,(h:blk i=blk j)→D.toLinearMap ⟨C i j,hC_diag i j h⟩=0)→D=0:=by
   intro D hD
   let DA : PtDer k A :=
     { toLinearMap:=D.toLinearMap.comp π₀.toLinearMap
       leibniz:= fun a b=>by
         change D.toLinearMap (π₀ (a*b)) = ε a•D.toLinearMap (π₀ b) + ε b•D.toLinearMap (π₀ a)
         rw[map_mul,D.leibniz,hcounit_R₀,hcounit_R₀,hπ₀_counit,hπ₀_counit] }
   have hDA_gap : HasGap blk 1 (C.map DA.toLinearMap):= fun i j hij=>by
     change D.toLinearMap (π₀ (C i j))=0
     by_cases hlt : (blk j:ℕ) < (blk i:ℕ)
     · rw[hgapC i j hlt,map_zero,map_zero]
     · have hbij : blk i=blk j:=Fin.ext (by omega)
       rw[hπ₀_id ⟨C i j,hC_diag i j hbij⟩];exact hD i j hbij
   let YA : unipLie:=⟨C.map DA.toLinearMap,hD_in_lie DA,hDA_gap⟩
   have hderYA : derOf ⟨YA.1,YA.2.1⟩=DA :=
     ((choose_spec (hD_of_lie ⟨YA.1,YA.2.1⟩)).2 DA rfl).symm
   suffices hall : ∀ r : R₀,D.toLinearMap r=0 by
     cases D with | mk f hf => have h0 : f=0:=DFunLike.ext f 0 hall;subst h0;rfl
   intro r
   have h0 : invDer DA r.1=0:=hderYA ▸ (hmem_R₀_iff r.1).mp r.2 YA
   have h1:=congrArg ε h0
   rw[q23,map_zero] at h1
   change D.toLinearMap (π₀ r.1)=0 at h1
   rwa[hπ₀_id r] at h1
 obtain ⟨hcot_fin,σU,hσU_sec,hσU_equiv⟩ :=
   q152 k A hm_pos blk C Cinv hsepA hcomul hcounit hmulL hmulR hadj hgapC hgapCinv
     hpt_mulL hpt_mulR hconj_C hconj_mat matLie (fun _=>Iff.rfl) derOf hderOf_C unipGrp
     R₀ hR₀_noeth sSlice ySlice hySliceI hSlice hR₀_conj_fix hC_diag hCinv_diag
 obtain ⟨_,_,hcCot_mul,hcCot_one⟩:=q119 hsepA
 exact q126 k A blk hblk_surj C Cinv hsepA hcomul hcounit hCinv hmulL hmulR hadj
   hgapC hgapCinv hsimple hpt_mul_C hconj_C unipGrp hunip_norm R₀ hR₀_ft π₀ hπ₀_id hmem_R₀_pt
   hR₀_anti hR₀_comul hC_diag hCinv_diag ⟨resR₀,hresR₀_app,hresR₀_surj,hfaith_R₀⟩
   hcot_fin σU hσU_sec fun u x=>by
     have h:=(hσU_equiv u (conjCotangent u.1 x)).symm
     have h2:=congr_fun ((hcCot_mul u.1⁻¹ u.1).symm.trans
       ((congrArg conjCotangent (inv_mul_cancel u.1)).trans hcCot_one)) x
     rw[LinearMap.comp_apply,LinearMap.id_apply] at h2;rwa[h2] at h
end Mo345326
theorem OMA.solution : type_of% @OMA.S_mo_345326.main :=
  fun k A _ _ _ _ _ _ => Mo345326.mo345326_complete k A
